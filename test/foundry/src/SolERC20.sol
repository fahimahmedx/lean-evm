// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

/// @notice Reference Solidity ERC-20 for differential testing & gas benchmarking vs lean-evm.
contract SolERC20 {
    uint256 private _totalSupply;
    mapping(address => uint256) private _balances;
    mapping(address => mapping(address => uint256)) private _allowances;
    address private _owner;
    bool private _initialized;

    constructor() {
        _owner = msg.sender;
    }

    event Transfer(address indexed from, address indexed to, uint256 value);
    event Approval(address indexed owner, address indexed spender, uint256 value);

    function name() external pure returns (string memory) {
        return "LeanToken";
    }

    function symbol() external pure returns (string memory) {
        return "LTKN";
    }

    function decimals() external pure returns (uint8) {
        return 18;
    }

    function totalSupply() external view returns (uint256) {
        return _totalSupply;
    }

    function balanceOf(address account) external view returns (uint256) {
        return _balances[account];
    }

    function allowance(address owner, address spender) external view returns (uint256) {
        return _allowances[owner][spender];
    }

    function initialize(address owner, uint256 initialSupply) external returns (bool) {
        require(_owner != address(0) && msg.sender == _owner, "unauth");
        require(!_initialized, "already init");
        require(owner != address(0), "zero addr");
        _initialized = true;
        _owner = owner;
        _totalSupply = initialSupply;
        _balances[owner] = initialSupply;
        emit Transfer(address(0), owner, initialSupply);
        return true;
    }

    function mint(address to, uint256 amount) external returns (bool) {
        require(msg.sender == _owner, "unauth");
        require(to != address(0), "zero addr");
        _totalSupply += amount;
        _balances[to] += amount;
        emit Transfer(address(0), to, amount);
        return true;
    }

    function transfer(address to, uint256 amount) external returns (bool) {
        _transfer(msg.sender, to, amount);
        return true;
    }

    function approve(address spender, uint256 amount) external returns (bool) {
        require(spender != address(0), "zero addr");
        _allowances[msg.sender][spender] = amount;
        emit Approval(msg.sender, spender, amount);
        return true;
    }

    function transferFrom(address from, address to, uint256 amount) external returns (bool) {
        uint256 cur = _allowances[from][msg.sender];
        if (cur != type(uint256).max) {
            require(cur >= amount, "allw");
            _allowances[from][msg.sender] = cur - amount;
        }
        _transfer(from, to, amount);
        return true;
    }

    function _transfer(address from, address to, uint256 amount) internal {
        require(from != address(0) && to != address(0), "zero addr");
        uint256 bal = _balances[from];
        require(bal >= amount, "bal");
        unchecked {
            _balances[from] = bal - amount;
        }
        _balances[to] += amount;
        emit Transfer(from, to, amount);
    }
}
