// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

/// @notice Reference Solidity Counter for differential testing & gas benchmarking vs lean-evm.
contract SolCounter {
    uint256 private count;

    event CountChanged(uint256 newValue);

    function get() external view returns (uint256) {
        return count;
    }

    function increment() external returns (uint256) {
        uint256 next = count + 1;
        count = next;
        emit CountChanged(next);
        return next;
    }

    function decrement() external returns (uint256) {
        require(count >= 1, "underflow");
        uint256 next = count - 1;
        count = next;
        emit CountChanged(next);
        return next;
    }

    function add(uint256 delta) external returns (uint256) {
        uint256 next = count + delta;
        count = next;
        emit CountChanged(next);
        return next;
    }

    function set(uint256 val) external {
        count = val;
        emit CountChanged(val);
    }

    function reset() external {
        count = 0;
        emit CountChanged(0);
    }
}
