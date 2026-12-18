module

public import Mathlib
public import Cslib

/-!
# Learn —— 学习用练习文件

这是一份可以随意改动的练习骨架，用来熟悉 Mathlib 与 Cslib 的写法。

约定（Mathlib / Cslib 的模块风格）：

* 文件第一行必须是 `module`；
* 导入一律写成 `public import`；
* 定义和定理都放在 `@[expose] public section` 里，这样后续文件 `import` 本文件时
  才能看到它们。

本文件先示范一个最简单的确定自动机（`Cslib.Automata.DA`）：状态是自然数，
读入一个符号就把它加到状态上，于是「读前 `n` 个符号后的状态」就是这 `n` 个符号之和。
-/

@[expose] public section

open Cslib

/-! ## 一、Mathlib 小练习 -/

-- `#check` 只打印类型，不检查证明
#check @Nat.add_comm
#check @Finset.sum

-- 加法交换律：直接引用 Mathlib 里的定理
example (a b : ℕ) : a + b = b + a := Nat.add_comm a b

-- `2 + 2 = 4` 由内核计算即可，无需证明步骤
example : 2 + 2 = 4 := rfl

/-! ## 二、Cslib：定义自己的确定自动机

`Cslib.Automata.DA` 是一个结构体，它继承了「带标签的转移系统」`Cslib.FLTS`
（只有一个转移函数 `tr`），并额外要求一个初始状态 `start`。
-/

/-- 累加自动机：状态是当前累加和，读入符号 `x` 就加上 `x`。 -/
def accDA : Cslib.Automata.DA ℕ ℕ where
  tr s x := s + x
  start := 0

-- 看看这些 API 长什么样
#check @Cslib.Automata.DA.run
#check @Cslib.Automata.DA.run'
#check @Cslib.ωSequence.const

/-
`run` 是无限输入序列上的运行轨迹（一条无限状态序列），`run'` 是它的展开形式
（按时间递归）。Cslib 为这个递归定义配了两条 `simp` 引理：

* `DA.run_zero : da.run xs 0 = da.start`
* `DA.run_succ : da.run xs (n + 1) = da.tr (da.run xs n) (xs n)`

有了这两条，关于 `run` 的归纳证明只需要 `rw` 加 `rfl`。
-/

/-- 一直读入 `1`，读 `n` 个符号后的状态就是 `n`。 -/
theorem accDA_run_const_one (n : ℕ) :
    accDA.run (Cslib.ωSequence.const 1) n = n := by
  induction n with
  | zero => rw [Cslib.Automata.DA.run_zero]; rfl
  | succ n ih =>
    rw [Cslib.Automata.DA.run_succ, ih]
    rfl

/-- 一直读入 `0`，状态永远停在起点 `0`。 -/
theorem accDA_run_const_zero (n : ℕ) :
    accDA.run (Cslib.ωSequence.const 0) n = 0 := by
  induction n with
  | zero => rw [Cslib.Automata.DA.run_zero]; rfl
  | succ n ih =>
    rw [Cslib.Automata.DA.run_succ, ih]
    rfl

-- 具体算一下：读三个 `1` 之后状态是 3
example : accDA.run (Cslib.ωSequence.const 1) 3 = 3 := by
  rw [accDA_run_const_one]

/-! ## 三、留给自己练的地方 -/

/-- 练习：用上一条定理算 `n = 10` 的情形。 -/
example : accDA.run (Cslib.ωSequence.const 1) 10 = 10 := by
  rw [accDA_run_const_one]

/-- 练习：把状态改成「累加和的奇偶性」，看看能不能证出类似的结论。 -/
example (n : ℕ) : 0 + n = n := Nat.zero_add n
