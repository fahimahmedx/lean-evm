// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

import {SolCounter} from "../src/SolCounter.sol";
import {SolERC20} from "../src/SolERC20.sol";
import {SolAmm} from "../src/SolAmm.sol";

interface Vm {
    function readFile(string calldata path) external view returns (string memory);
    function parseBytes(string calldata hexStr) external pure returns (bytes memory);
    function prank(address msgSender) external;
    function deal(address who, uint256 newBalance) external;
    function recordLogs() external;
    struct Log {
        bytes32[] topics;
        bytes data;
        address emitter;
    }
    function getRecordedLogs() external returns (Log[] memory entries);
}

interface ICounter {
    function get() external view returns (uint256);
    function increment() external returns (uint256);
    function decrement() external returns (uint256);
    function add(uint256 delta) external returns (uint256);
    function set(uint256 val) external;
    function reset() external;
}

interface IERC20 {
    function name() external view returns (string memory);
    function symbol() external view returns (string memory);
    function decimals() external view returns (uint8);
    function totalSupply() external view returns (uint256);
    function balanceOf(address account) external view returns (uint256);
    function allowance(address owner, address spender) external view returns (uint256);
    function initialize(address owner, uint256 initialSupply) external returns (bool);
    function mint(address to, uint256 amount) external returns (bool);
    function transfer(address to, uint256 amount) external returns (bool);
    function approve(address spender, uint256 amount) external returns (bool);
    function transferFrom(address from, address to, uint256 amount) external returns (bool);
}

interface IAmm {
    function getReserves() external view returns (uint256, uint256);
    function totalShares() external view returns (uint256);
    function sharesOf(address lp) external view returns (uint256);
    function quoteAForB(uint256 amountIn) external view returns (uint256);
    function addLiquidity(uint256 amountA, uint256 amountB) external returns (uint256);
    function removeLiquidity(uint256 sharesToBurn) external returns (uint256, uint256);
    function swapAForB(uint256 amountIn, uint256 minOut) external returns (uint256);
    function swapBForA(uint256 amountIn, uint256 minOut) external returns (uint256);
}

contract LeanEVMTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    address constant ALICE = address(0xA11CE);
    address constant BOB   = address(0xB0B);
    address constant CAROL = address(0xCA501);

    function _deployHex(string memory path) internal returns (address deployed) {
        string memory hexStr = vm.readFile(path);
        bytes memory initcode = vm.parseBytes(hexStr);
        assembly {
            deployed := create(0, add(initcode, 0x20), mload(initcode))
        }
        require(deployed != address(0), "CREATE failed");
        require(deployed.code.length > 0, "empty runtime code");
    }

    function _expectRevertCode(address target, bytes memory data, uint256 expectedCode) internal {
        (bool ok, bytes memory ret) = target.call(data);
        require(!ok, "expected revert");
        require(ret.length == 32, "expected 32-byte revert code");
        uint256 code = abi.decode(ret, (uint256));
        require(code == expectedCode, "unexpected revert code");
    }

    // =========================================================================
    // 1. Counter Tests (Execution, Events, Reverts, Differential vs solc)
    // =========================================================================

    function testCounterEndToEnd() external {
        ICounter lean = ICounter(_deployHex("../../build/Counter.hex"));
        SolCounter sol = new SolCounter();

        require(lean.get() == 0 && sol.get() == 0, "initial get != 0");

        // Underflow on decrement from 0 -> reverts with 0x12
        _expectRevertCode(address(lean), abi.encodeWithSignature("decrement()"), 0x12);

        // increment() + CountChanged event check
        vm.recordLogs();
        uint256 r1 = lean.increment();
        Vm.Log[] memory logs = vm.getRecordedLogs();
        require(r1 == 1 && sol.increment() == 1, "inc 1");
        require(logs.length == 1, "expected 1 log");
        require(logs[0].topics[0] == keccak256("CountChanged(uint256)"), "topic mismatch");
        require(abi.decode(logs[0].data, (uint256)) == 1, "log data mismatch");

        // add(41) -> 42
        require(lean.add(41) == 42 && sol.add(41) == 42, "add 41");
        require(lean.get() == sol.get(), "get 42");

        // decrement() -> 41
        require(lean.decrement() == 41 && sol.decrement() == 41, "dec 41");

        // set(max) then overflow on increment -> reverts with 0x11
        lean.set(type(uint256).max);
        require(lean.get() == type(uint256).max, "set max");
        _expectRevertCode(address(lean), abi.encodeWithSignature("increment()"), 0x11);

        // reset() -> 0
        lean.reset();
        require(lean.get() == 0, "reset");

        // Non-payable guard (sending 1 wei) -> reverts with 0x02
        vm.deal(address(this), 1 ether);
        (bool okPay, bytes memory retPay) = address(lean).call{value: 1}(abi.encodeWithSignature("get()"));
        require(!okPay && abi.decode(retPay, (uint256)) == 0x02, "nonPayable");

        // Unknown selector -> reverts with 0xdead
        _expectRevertCode(address(lean), abi.encodeWithSignature("nonExistent()"), 0xdead);
    }

    // =========================================================================
    // 2. ERC-20 Tests (Metadata, Transfers, Allowances, Events, Differential)
    // =========================================================================

    function testERC20EndToEnd() external {
        IERC20 lean = IERC20(_deployHex("../../build/ERC20.hex"));
        SolERC20 sol = new SolERC20();

        // Zero-heap ABI string metadata
        require(keccak256(bytes(lean.name())) == keccak256(bytes(sol.name())), "name");
        require(keccak256(bytes(lean.symbol())) == keccak256(bytes(sol.symbol())), "symbol");
        require(lean.decimals() == 18 && sol.decimals() == 18, "decimals");

        // Front-running initialize() from non-deployer (BOB) MUST revert with errUnauthorized (0x21)
        vm.prank(BOB);
        _expectRevertCode(address(lean), abi.encodeWithSignature("initialize(address,uint256)", BOB, 1_000_000 ether), 0x21);

        // Deployer initializes once (transferring owner role to ALICE)
        require(lean.initialize(ALICE, 1_000_000 ether), "lean init");
        require(sol.initialize(ALICE, 1_000_000 ether), "sol init");
        require(lean.totalSupply() == sol.totalSupply(), "totalSupply");
        require(lean.balanceOf(ALICE) == sol.balanceOf(ALICE), "alice bal");

        // Double-init by new owner ALICE reverts with errAlreadyInit (0x22)
        vm.prank(ALICE);
        _expectRevertCode(address(lean), abi.encodeWithSignature("initialize(address,uint256)", BOB, 1), 0x22);

        // Unauthorized mint reverts with 0x21
        vm.prank(BOB);
        _expectRevertCode(address(lean), abi.encodeWithSignature("mint(address,uint256)", BOB, 100), 0x21);

        // Owner mint succeeds
        vm.prank(ALICE);
        require(lean.mint(BOB, 500 ether), "lean mint");
        vm.prank(ALICE);
        require(sol.mint(BOB, 500 ether), "sol mint");
        require(lean.totalSupply() == sol.totalSupply(), "supply after mint");
        require(lean.balanceOf(BOB) == sol.balanceOf(BOB), "bob bal after mint");

        // Transfer + Transfer LOG3 check
        vm.recordLogs();
        vm.prank(ALICE);
        require(lean.transfer(BOB, 250 ether), "lean transfer");
        Vm.Log[] memory tLogs = vm.getRecordedLogs();
        require(tLogs.length == 1, "Transfer log count");
        require(tLogs[0].topics.length == 3, "Transfer topics");
        require(tLogs[0].topics[0] == keccak256("Transfer(address,address,uint256)"), "Transfer topic0");
        require(address(uint160(uint256(tLogs[0].topics[1]))) == ALICE, "Transfer from");
        require(address(uint160(uint256(tLogs[0].topics[2]))) == BOB, "Transfer to");
        require(abi.decode(tLogs[0].data, (uint256)) == 250 ether, "Transfer value");

        vm.prank(ALICE);
        require(sol.transfer(BOB, 250 ether), "sol transfer");
        require(lean.balanceOf(ALICE) == sol.balanceOf(ALICE), "alice post-tx");
        require(lean.balanceOf(BOB) == sol.balanceOf(BOB), "bob post-tx");

        // Self-transfer preserves balance
        uint256 bobBefore = lean.balanceOf(BOB);
        vm.prank(BOB);
        require(lean.transfer(BOB, 100 ether), "self-transfer");
        require(lean.balanceOf(BOB) == bobBefore, "self-transfer balance changed");

        // Insufficient balance reverts with 0x23
        vm.prank(CAROL);
        _expectRevertCode(address(lean), abi.encodeWithSignature("transfer(address,uint256)", ALICE, 1), 0x23);

        // Zero address transfer reverts with 0x20
        vm.prank(ALICE);
        _expectRevertCode(address(lean), abi.encodeWithSignature("transfer(address,uint256)", address(0), 1), 0x20);

        // Approve + transferFrom (finite allowance)
        vm.prank(ALICE);
        require(lean.approve(CAROL, 100 ether), "lean approve");
        vm.prank(ALICE);
        require(sol.approve(CAROL, 100 ether), "sol approve");
        require(lean.allowance(ALICE, CAROL) == 100 ether, "allowance");

        vm.prank(CAROL);
        require(lean.transferFrom(ALICE, CAROL, 40 ether), "lean transferFrom");
        vm.prank(CAROL);
        require(sol.transferFrom(ALICE, CAROL, 40 ether), "sol transferFrom");
        require(lean.allowance(ALICE, CAROL) == 60 ether, "remaining allowance");
        require(lean.balanceOf(CAROL) == sol.balanceOf(CAROL), "carol bal");

        // Over-allowance reverts with 0x24
        vm.prank(CAROL);
        _expectRevertCode(
            address(lean),
            abi.encodeWithSignature("transferFrom(address,address,uint256)", ALICE, CAROL, 61 ether),
            0x24
        );

        // Infinite allowance (type(uint256).max) is not decremented
        vm.prank(ALICE);
        require(lean.approve(BOB, type(uint256).max), "inf approve");
        vm.prank(BOB);
        require(lean.transferFrom(ALICE, CAROL, 10 ether), "inf transferFrom");
        require(lean.allowance(ALICE, BOB) == type(uint256).max, "inf allowance preserved");
    }

    // =========================================================================
    // 3. Constant-Product AMM Tests (CLZ-seeded isqrt, Swaps, k-Monotonicity, Differential)
    // =========================================================================

    function testAmmEndToEnd() external {
        IAmm lean = IAmm(_deployHex("../../build/Amm.hex"));
        SolAmm sol = new SolAmm();

        // Initial liquidity exercises Base Denim EIP-7939 CLZ-seeded isqrt(1_000_000 * 4_000_000) = 2_000_000
        vm.prank(ALICE);
        uint256 sLean1 = lean.addLiquidity(1_000_000, 4_000_000);
        vm.prank(ALICE);
        uint256 sSol1 = sol.addLiquidity(1_000_000, 4_000_000);
        require(sLean1 == 2_000_000 && sLean1 == sSol1, "initial isqrt shares mismatch");

        (uint256 lA, uint256 lB) = lean.getReserves();
        (uint256 rA, uint256 rB) = sol.getReserves();
        require(lA == rA && lB == rB, "reserves after init");
        require(lean.sharesOf(ALICE) == sLean1 && lean.totalShares() == sLean1, "shares after init");

        // Subsequent proportional liquidity from BOB
        vm.prank(BOB);
        uint256 sLean2 = lean.addLiquidity(500_000, 2_000_000);
        vm.prank(BOB);
        uint256 sSol2 = sol.addLiquidity(500_000, 2_000_000);
        require(sLean2 == 1_000_000 && sLean2 == sSol2, "second LP shares mismatch");

        // Quote & Swap A -> B + k-monotonicity check + Swap LOG3 check
        uint256 kBefore = lA * lB;
        (lA, lB) = lean.getReserves();
        kBefore = lA * lB;

        uint256 qLean = lean.quoteAForB(150_000);
        uint256 qSol = sol.quoteAForB(150_000);
        require(qLean == qSol && qLean > 0, "quote mismatch");

        // Slippage protection reverts with 0x34
        vm.prank(CAROL);
        _expectRevertCode(
            address(lean),
            abi.encodeWithSignature("swapAForB(uint256,uint256)", 150_000, qLean + 1),
            0x34
        );

        vm.recordLogs();
        vm.prank(CAROL);
        uint256 outLean = lean.swapAForB(150_000, qLean);
        Vm.Log[] memory swapLogs = vm.getRecordedLogs();
        require(swapLogs.length == 1, "Swap log count");
        require(swapLogs[0].topics[0] == keccak256("Swap(address,uint256,uint256,uint256)"), "Swap topic0");

        vm.prank(CAROL);
        uint256 outSol = sol.swapAForB(150_000, qSol);
        require(outLean == outSol && outLean == qLean, "swapAForB out mismatch");

        (lA, lB) = lean.getReserves();
        (rA, rB) = sol.getReserves();
        require(lA == rA && lB == rB, "reserves after swapAForB");
        require(lA * lB >= kBefore, "k-monotonicity violated on swapAForB");

        // Swap B -> A back + k-monotonicity check
        uint256 kMid = lA * lB;
        vm.prank(CAROL);
        uint256 outALean = lean.swapBForA(400_000, 1);
        vm.prank(CAROL);
        uint256 outASol = sol.swapBForA(400_000, 1);
        require(outALean == outASol && outALean > 0, "swapBForA out mismatch");

        (lA, lB) = lean.getReserves();
        (rA, rB) = sol.getReserves();
        require(lA == rA && lB == rB, "reserves after swapBForA");
        require(lA * lB >= kMid, "k-monotonicity violated on swapBForA");

        // Remove liquidity (BOB burns all 1_000_000 shares)
        vm.prank(BOB);
        (uint256 burnALean, uint256 burnBLean) = lean.removeLiquidity(1_000_000);
        vm.prank(BOB);
        (uint256 burnASol, uint256 burnBSol) = sol.removeLiquidity(1_000_000);
        require(burnALean == burnASol && burnBLean == burnBSol, "removeLiquidity mismatch");
        require(lean.sharesOf(BOB) == 0, "bob shares after burn");

        // Removing more than owned reverts with 0x33
        vm.prank(BOB);
        _expectRevertCode(address(lean), abi.encodeWithSignature("removeLiquidity(uint256)", 1), 0x33);
    }

    // =========================================================================
    // 4. Gas Benchmark Suite (lean-evm certified vs solc 0.8.28 --optimize)
    // =========================================================================

    function testGasComparison() external {
        ICounter leanC = ICounter(_deployHex("../../build/Counter.hex"));
        SolCounter solC = new SolCounter();
        leanC.set(10);
        solC.set(10);

        uint256 g0 = gasleft();
        leanC.increment();
        uint256 leanCounterIncGas = g0 - gasleft();

        g0 = gasleft();
        solC.increment();
        uint256 solCounterIncGas = g0 - gasleft();

        IERC20 leanE = IERC20(_deployHex("../../build/ERC20.hex"));
        SolERC20 solE = new SolERC20();
        leanE.initialize(ALICE, 1000 ether);
        solE.initialize(ALICE, 1000 ether);
        vm.prank(ALICE);
        leanE.transfer(BOB, 1 ether);
        vm.prank(ALICE);
        solE.transfer(BOB, 1 ether);

        vm.prank(ALICE);
        g0 = gasleft();
        leanE.transfer(BOB, 50 ether);
        uint256 leanErc20TxGas = g0 - gasleft();

        vm.prank(ALICE);
        g0 = gasleft();
        solE.transfer(BOB, 50 ether);
        uint256 solErc20TxGas = g0 - gasleft();

        IAmm leanA = IAmm(_deployHex("../../build/Amm.hex"));
        SolAmm solA = new SolAmm();
        vm.prank(ALICE);
        leanA.addLiquidity(10_000_000, 10_000_000);
        vm.prank(ALICE);
        solA.addLiquidity(10_000_000, 10_000_000);

        vm.prank(CAROL);
        g0 = gasleft();
        leanA.swapAForB(100_000, 1);
        uint256 leanAmmSwapGas = g0 - gasleft();

        vm.prank(CAROL);
        g0 = gasleft();
        solA.swapAForB(100_000, 1);
        uint256 solAmmSwapGas = g0 - gasleft();

        // Sanity bounds verifying gas usage is finite and reasonable
        require(leanCounterIncGas > 0 && solCounterIncGas > 0, "counter gas");
        require(leanErc20TxGas > 0 && solErc20TxGas > 0, "erc20 gas");
        require(leanAmmSwapGas > 0 && solAmmSwapGas > 0, "amm gas");
    }
}
