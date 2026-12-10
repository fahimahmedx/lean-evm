// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

/// Differential test of the Lean EVM model against revm.
///
/// `lean-evm vectors-ops` / `vectors-contract` execute the formal model
/// (`LeanEVM/EVM/Exec.lean`) and write down what it says each call does. This test replays
/// the same bytecode and calldata on revm and requires the same success flag, return data
/// and logs. Storage is checked through the call sequences: later calls read what earlier
/// calls wrote.
///
/// Vector file format (one `0x…` hex field per line):
///   D  <code> <k> then k × (<slot> <value>)                          fresh deployment
///   C  <caller> <value> <calldata> <status ++ returndata> <logs>     one call
/// Logs are, per log: 1 byte topic count, topics, 4-byte big-endian data length, data.

interface VmC {
    struct Log {
        bytes32[] topics;
        bytes data;
        address emitter;
    }

    function readLine(string calldata path) external view returns (string memory);
    function closeFile(string calldata path) external;
    function parseBytes(string calldata hexStr) external pure returns (bytes memory);
    function etch(address target, bytes calldata code) external;
    function store(address target, bytes32 slot, bytes32 value) external;
    function prank(address msgSender) external;
    function deal(address who, uint256 newBalance) external;
    function recordLogs() external;
    function getRecordedLogs() external returns (Log[] memory entries);
}

contract ConformanceTest {
    VmC constant vm = VmC(address(uint160(uint256(keccak256("hevm cheat code")))));

    uint256 constant CALL_GAS = 3_000_000;

    function toStr(uint256 v) internal pure returns (string memory) {
        if (v == 0) return "0";
        uint256 digits;
        for (uint256 t = v; t != 0; t /= 10) digits++;
        bytes memory out = new bytes(digits);
        for (uint256 t = v; t != 0; t /= 10) out[--digits] = bytes1(uint8(48 + (t % 10)));
        return string(out);
    }

    function field(string memory path) internal view returns (bytes memory) {
        return vm.parseBytes(vm.readLine(path));
    }

    /// Protocol address that emits EIP-7708 ETH-transfer logs on Amsterdam.
    address constant SYSTEM_ADDRESS = 0xffffFFFfFFffffffffffffffFfFFFfffFFFfFFfE;

    /// Encode the logs emitted by `emitter` itself. EIP-7708 transfer logs come from the
    /// protocol, not from the callee's code, and are outside what the model describes.
    function encodeLogs(VmC.Log[] memory logs, address emitter) internal pure returns (bytes memory out) {
        for (uint256 i = 0; i < logs.length; i++) {
            if (logs[i].emitter == SYSTEM_ADDRESS) continue;
            require(logs[i].emitter == emitter, "log from unexpected emitter");
            out = abi.encodePacked(out, uint8(logs[i].topics.length));
            for (uint256 t = 0; t < logs[i].topics.length; t++) {
                out = abi.encodePacked(out, logs[i].topics[t]);
            }
            out = abi.encodePacked(out, uint32(logs[i].data.length), logs[i].data);
        }
    }

    /// Replay one vector file; returns the number of calls checked.
    function replay(string memory path) internal returns (uint256 calls) {
        address target;
        uint160 next = 0xC0DE0000;
        while (true) {
            // Everything allocated while handling one record is dead afterwards. Reset the
            // free-memory pointer each iteration so thousands of records do not exhaust gas
            // on memory expansion.
            uint256 freePtr;
            assembly {
                freePtr := mload(0x40)
            }
            string memory tag = vm.readLine(path);
            if (bytes(tag).length == 0) break;
            if (bytes(tag)[0] == "D") {
                bytes memory code = field(path);
                target = address(++next);
                vm.etch(target, code);
                uint256 k = uint256(bytes32(field(path)));
                for (uint256 i = 0; i < k; i++) {
                    bytes32 slot = bytes32(field(path));
                    bytes32 value = bytes32(field(path));
                    vm.store(target, slot, value);
                }
            } else {
                address caller = address(uint160(uint256(bytes32(field(path)))));
                uint256 value = uint256(bytes32(field(path)));
                bytes memory cd = field(path);
                bytes memory expected = field(path);
                bytes memory expectedLogs = field(path);

                vm.deal(caller, value);
                vm.recordLogs();
                vm.prank(caller);
                // An exceptional halt burns all the gas it was given, so cap each call.
                (bool ok, bytes memory ret) = target.call{value: value, gas: CALL_GAS}(cd);
                VmC.Log[] memory logs = vm.getRecordedLogs();

                bytes memory got = abi.encodePacked(ok ? bytes1(0x01) : bytes1(0x00), ret);
                require(
                    keccak256(got) == keccak256(expected),
                    string.concat("model/revm result mismatch at call ", toStr(calls), " of ", path)
                );
                // Foundry records logs as they are emitted, including from a frame that later
                // reverts, so logs are only comparable for calls that succeed.
                if (ok) {
                    require(
                        keccak256(encodeLogs(logs, target)) == keccak256(expectedLogs),
                        string.concat("model/revm log mismatch at call ", toStr(calls), " of ", path)
                    );
                }
                calls++;
            }
            assembly {
                mstore(0x40, freePtr)
            }
        }
        vm.closeFile(path);
    }

    /// Arithmetic, comparison, bitwise, Keccak, memory, storage, logs, control flow and
    /// JUMPDEST analysis, opcode by opcode.
    function testModelMatchesRevmOnOpcodes() external {
        require(replay("../../build/vectors/ops.txt") == 1271, "unexpected opcode vector count");
    }

    /// EIP-8024 DUPN / SWAPN / EXCHANGE, including forbidden immediates.
    function testModelMatchesRevmOnEip8024() external {
        require(replay("../../build/vectors/eip8024.txt") == 27, "unexpected EIP-8024 vector count");
    }

    function testModelMatchesRevmOnCounterCalls() external {
        require(replay("../../build/vectors/Counter.txt") == 400, "unexpected Counter vector count");
    }

    function testModelMatchesRevmOnERC20Calls() external {
        require(replay("../../build/vectors/ERC20.txt") == 600, "unexpected ERC20 vector count");
    }

    function testModelMatchesRevmOnAmmCalls() external {
        require(replay("../../build/vectors/Amm.txt") == 400, "unexpected Amm vector count");
    }
}
