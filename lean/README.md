# Lean 4 形式化文件说明

文件：`PvsNPDraft.lean`（只依赖 Lean 核心库，不需要 Mathlib）。

## 已验证环境

Lean **v4.37.1**（commit `6be762c4573d467cf3159beda61a8e74cc269a36`）。

编译输出记录见 `BUILD_LOG.txt`。源文件中无 `sorry`、无 `admit`、无自定义 `axiom`；末尾 `#print axioms` 输出为：

- `selfReduction_finds_witness`：仅依赖 `propext`, `Classical.choice`, `Quot.sound`
- `exists_avoiding_extension_iff`：仅依赖 `propext`, `Quot.sound`
- `bmcsp_bridge_conditional`：不依赖任何公理

## 运行方法

在仓库根目录执行：

```bash
lean lean/PvsNPDraft.lean
# 如需生成 .olean：
lean -o PvsNPDraft.olean lean/PvsNPDraft.lean
```

## 形式化了什么、没有形式化什么

**已在 Lean 内核中完整证明：**

1. `selfReduction_finds_witness`：草稿中 SAT 判定器恢复满足赋值的核心不变量（用抽象谓词 `target` 表示目标可满足关系，`O` 表示前缀判定器；假设 `hO` 给出该判定器在每个前缀上正确对应可补全性）。如果目标可满足且每次查询正确，恢复出的完整字符串必然满足 `target`。
2. `exists_avoiding_extension_iff`：草稿第 5.1 节的投影避开判据——存在避开投影的扩展赋值，等价于存在一个在坐标集上不等于任何候选函数投影的向量。
3. `bmcsp_bridge_conditional`：条件桥接 `B-MCSP → NP 不在 P/poly → 非 P=NP`。

**没有证明的部分（明确作为结构体参数/假设处理）：**

`Bridge` 结构体中的 `MCSPSparseLowerBound`（即 B-MCSP）以及外部稀疏硬度放大定理都以**显式假设字段**出现，而不是伪造为 Lean 已证定理。Cook–Levin 定理本身也尚未在此文件内展开证明。因此本文件**不证明 P≠NP**，它形式化的是草稿中不依赖外部假设的那部分逻辑骨架。
