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

example : (fun n : ℕ ↦ n + 1) 4 = 5 := rfl

example : (fun _ : ℤ ↦ 1) 0  = 1 := rfl

example : (fun x : ℤ ↦ (fun _ : ℤ ↦ x)) 1 0 = 1 := rfl

/-- 把上面那个「取第一个参数」的匿名函数起个名字 `K`：
`K` 是两个整数参数上的常量函数，永远返回第一个参数。 -/
def K : ℤ → ℤ → ℤ := (fun x : ℤ ↦ (fun _ : ℤ ↦ x))

-- `K 1` 是一个函数（预期返回 `1` 的常量函数），作用在 `0` 上就得到 `1`。
-- `rfl` 足够：β 规约把 `(K 1) 0` 直接算成 `1`。
#check @K
example : (K 1) 0 = 1 := rfl

example : K 8 (-1) = 8 := rfl

#check (@K 9)

def K' : ℤ → ℤ → ℤ := fun x y : ℤ ↦ x + y

#check @K'

example : (K' 2) 3 = 5 := rfl

/-! ## 四、不透明常量与隐式参数推断 -/

-- `opaque`：只公开类型，不公开定义体。内核知道它是 `ℤ`，但无法展开它，
-- 所以任何关于 `a`、`b`、`f`、`g` 的等式都不可能靠 `rfl` 算出来。
opaque a : ℤ
opaque b : ℤ
opaque f : ℤ → ℤ
opaque g : ℤ → ℤ → ℤ

-- 显式写参数类型：`x : ℤ`
#check fun x : ℤ ↦ g (f (g a x)) (g x b)
-- 省略参数类型：Lean 从 `g a x` 里 `a : ℤ` 与 `g : ℤ → ℤ → ℤ` 推断出 `x : ℤ`
#check fun x ↦ g (f (g a x)) (g x b)


#print Nat


theorem one_add_one:
  (1 : Nat) + 1 = 2 := by
    rfl

#print axioms one_add_one


def m: Nat := 1
#check m


#check Nat → Nat
#check Nat × Nat

#check Nat → Nat → Nat
#check Nat → Nat × Nat
#check Nat × Nat → Nat

#check Nat.succ
#check (1,2)
#check Nat.add

#check Nat
#check Nat → Nat
#check Type
#check Type 1
#check Type -> Type
#check Type 2 -> Type 5


#check List
#check Prod

def F.{u} : Type u → Type u := fun α ↦ α × α
#check F

example : F Nat = (Nat × Nat) := rfl

def G : Nat → Nat × Nat × Nat := fun n ↦ (n, n + 1, n+2)
#eval G 5


#check λ x : Nat ↦ x + 1

#check fun (α β γ : Type)(g: β → γ)(f: α → β)(x : α) ↦ g (f x)


def fractorial(n : Nat) : Nat :=
  if n = 0 then 1
  else n * fractorial (n - 1)

#eval fractorial 5

#check fractorial


def add(n : Nat)(m : Nat) : Nat := n + m
def times(n m : Nat) : Nat := n * m

#check add  -- Nat → Nat → Nat
#check times -- Nat → Nat → Nat
-- info: Learn.lean:197:0: add (n m : ℕ) : ℕ
-- info: Learn.lean:198:0: times (n m : ℕ) : ℕ

#check add 1 -- Nat → Nat

def length_of_list(l : List Nat) : Nat := l.length
#check length_of_list
-- info: Learn.lean:205:0: length_of_list (l : List ℕ) : ℕ


def sub(n : ℤ)(m : ℤ) : ℤ := n - m
-- ℤ → ℤ → ℤ

#eval sub 1 2


def sum_of_power(power: Nat → Nat)(n : Nat)(m : Nat) : Nat :=
  power n + power m
-- (Nat → Nat) → Nat → Nat → Nat

#check sum_of_power
-- info: Learn.lean:220:0: sum_of_power (power : ℕ → ℕ) (n m : ℕ) : ℕ

def apply_twice(f: Nat → Nat)(n : Nat) : Nat := f (f n)
#check apply_twice
-- info: Learn.lean:225:0: apply_twice (f : ℕ → ℕ) (n : ℕ) : ℕ

#eval apply_twice (λ x ↦ x + 10) 5

def compose(f: Nat → Nat)(g: Nat → Nat)(n : Nat) : Nat := f (g n)
#check compose
-- info: Learn.lean:231:0: compose (f g : ℕ → ℕ) (n : ℕ) : ℕ


def abs''(n : ℤ) : ℤ :=
  if n < 0 then -n else n
#eval abs'' (-5)

def sign(x: Int) :=
  if x < 0 then -1
  else if x = 0 then 0
  else 1

#eval sign (-5)
#eval sign 0
#eval sign 5

-- pattern match

def fact(n : Nat) : Nat :=
  match n with
  | 0 => 1
  | Nat.succ m => n * fact m

#eval fact 6

def fab (n: Nat): Nat :=
  match n with
  | 0 => 0
  | 1 => 1
  | k + 2 => fab (k) + fab (k + 1)

#eval fab 10


-- recursive definition

def sum(n : Nat) (m: Nat) : Nat :=
  match n with
  | 0 => m
  | Nat.succ k => sum k (m + 1)
-- k + 1 => sum k (m + 1)

#eval sum 5 10


def gcdNat (a b : Nat) : Nat :=
  match a with
  | 0 => b
  | n + 1 => gcdNat (b % (n + 1)) (n + 1)
termination_by a
decreasing_by
  exact Nat.mod_lt b (Nat.succ_pos n)

#eval gcdNat 12 18   -- 6
#eval gcdNat 18 12   -- 6
#eval gcdNat 17 5    -- 1

-- tail recursive definition

def factorial (n : Nat) : Nat :=
  let rec aux (n acc : Nat) : Nat :=
    match n with
    | 0 => acc
    | Nat.succ k => aux k (acc * (k + 1))
  aux n 1

#eval factorial 5  -- 120


namespace Foo
  def bar (n : Nat) : Nat :=
    match n with
    | 0 => 0
    | Nat.succ k => bar k + 1

  #eval bar 5  -- 5
end Foo

#eval Foo.bar 10  -- 10

end
