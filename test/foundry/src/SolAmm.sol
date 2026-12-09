// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

/// @notice Reference Solidity Constant-Product AMM (30 bps fee) for differential testing vs lean-evm.
contract SolAmm {
    uint256 private _reserveA;
    uint256 private _reserveB;
    uint256 private _totalShares;
    mapping(address => uint256) private _shares;

    event Mint(address indexed sender, uint256 indexed reserved, uint256 amountA, uint256 amountB);
    event Burn(address indexed sender, uint256 indexed reserved, uint256 amountA, uint256 amountB);
    event Swap(address indexed sender, uint256 indexed direction, uint256 amountIn, uint256 amountOut);

    function getReserves() external view returns (uint256, uint256) {
        return (_reserveA, _reserveB);
    }

    function totalShares() external view returns (uint256) {
        return _totalShares;
    }

    function sharesOf(address lp) external view returns (uint256) {
        return _shares[lp];
    }

    function quoteAForB(uint256 amountIn) external view returns (uint256) {
        return _computeSwapOut(amountIn, _reserveA, _reserveB);
    }

    function addLiquidity(uint256 amountA, uint256 amountB) external returns (uint256 minted) {
        require(amountA > 0 && amountB > 0, "zero");
        if (_totalShares == 0) {
            minted = _isqrt(amountA * amountB);
        } else {
            uint256 sA = (amountA * _totalShares) / _reserveA;
            uint256 sB = (amountB * _totalShares) / _reserveB;
            minted = sA < sB ? sA : sB;
        }
        require(minted > 0, "zero shares");
        _reserveA += amountA;
        _reserveB += amountB;
        _totalShares += minted;
        _shares[msg.sender] += minted;
        emit Mint(msg.sender, 0, amountA, amountB);
    }

    function removeLiquidity(uint256 burnShares) external returns (uint256 outA, uint256 outB) {
        require(burnShares > 0, "zero shares");
        require(_shares[msg.sender] >= burnShares, "insuff");
        require(_totalShares > 0, "empty");
        outA = (burnShares * _reserveA) / _totalShares;
        outB = (burnShares * _reserveB) / _totalShares;
        _shares[msg.sender] -= burnShares;
        _totalShares -= burnShares;
        _reserveA -= outA;
        _reserveB -= outB;
        emit Burn(msg.sender, 0, outA, outB);
    }

    function swapAForB(uint256 amountIn, uint256 minOut) external returns (uint256 out) {
        out = _computeSwapOut(amountIn, _reserveA, _reserveB);
        require(out >= minOut, "slippage");
        _reserveA += amountIn;
        _reserveB -= out;
        emit Swap(msg.sender, 0, amountIn, out);
    }

    function swapBForA(uint256 amountIn, uint256 minOut) external returns (uint256 out) {
        out = _computeSwapOut(amountIn, _reserveB, _reserveA);
        require(out >= minOut, "slippage");
        _reserveB += amountIn;
        _reserveA -= out;
        emit Swap(msg.sender, 1, amountIn, out);
    }

    function _computeSwapOut(uint256 amountIn, uint256 rIn, uint256 rOut) internal pure returns (uint256) {
        require(amountIn > 0 && rIn > 0 && rOut > 0, "invalid");
        uint256 inWithFee = amountIn * 997;
        return (inWithFee * rOut) / (rIn * 1000 + inWithFee);
    }

    function _isqrt(uint256 y) internal pure returns (uint256 z) {
        if (y > 3) {
            z = y;
            uint256 x = y / 2 + 1;
            while (x < z) {
                z = x;
                x = (y / x + x) / 2;
            }
        } else if (y != 0) {
            z = 1;
        }
    }
}
