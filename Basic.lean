module

public import Mathlib

@[expose] public section

example (a b c : ℝ): a * b * c = b * (a * c) := by
-- rewrite(等量替换) a * b to(为) b * a
--  rw [mul_comm a b]
-- rewrite(等量替换) b * a * c to(为) b * a * c
--  rw [mul_assoc b a c]
-- 简写为：
-- rw [mul_comm a b, mul_assoc]
-- 或者交换（半）环
  ring


example (a b c d e f : ℝ) (h: a * b = c * d) (h': e = f): a * (b * e) = c * (d * f) := by
  -- rw [h']
  -- rw [← mul_assoc]
  -- rw [h]
  -- rw [mul_assoc]


  ring_nf -- 此处不能用ring
  rw [h]     -- 目标变成 c * d * e = c * d * f
  rw [h']    -- 目标变成 c * d * f = c * d * f，关闭

section
variable (a b : ℝ)

example : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  --ring
  rw [mul_add, add_mul, add_mul]
  rw [← add_assoc, add_assoc (a * a)]
  rw [mul_comm b a, ← two_mul]


example : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  -- trace_state
  rw [mul_add] --vscode中鼠标放行后可以看到LHS = RHS， 当然只看LHS
  -- trace_state --这个可以看上一步骤的结果
  rw [add_mul]
  -- trace_state
  rw [add_mul]
  -- trace_state
  rw [← add_assoc]
  -- trace_state
  rw [add_assoc (a * a)]
  -- trace_state
  rw [mul_comm b a]
  -- trace_state
  rw [← two_mul] -- 最后一步当然不用看了


example : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b :=
  calc
    _ = (a + b) * a + (a + b) * b := by rw [mul_add]
    _ = a * a + b * a + (a + b) * b := by rw [add_mul]
    _ = a * a + b * a + (a * b + b * b) := by rw [add_mul]
    _ = a * a + b * a + a * b + b * b := by rw [← add_assoc]
    _ = a * a + 2 * (a * b) + b * b := by rw [add_assoc (a * a), mul_comm b a, ← two_mul]


example : (a + b) * (a - b) = a ^ 2 - b ^ 2 :=
  calc
    _ = (a + b) * a - (a + b) * b := by rw [mul_sub]
    _ = a * a + b * a - (a + b) * b := by rw [add_mul]
    _ = a * a + b * a - (a * b + b * b) := by rw [add_mul]
    -- a - (b + c) → a - b - c（注意 sub_add 的方向是反的：a - b + c = a - (b - c)）
    _ = a * a + b * a - a * b - b * b := by rw [sub_add_eq_sub_sub]
    -- b * a = a * b，于是 (a*a + a*b) - a*b 消掉
    _ = a * a - b * b := by rw [mul_comm b a, add_sub_cancel_right]
    _ = a ^ 2 - b ^ 2 := by rw [sq, sq]

example : (a + b) * (a - b) = a ^ 2 - b ^ 2 := by ring

example :  a ^ 2 - b ^ 2 = (a + b) * (a - b) := by ring

example (a b c: ℝ) : (a + b + c) * (a^2 + b^2 + c^2 -a * b - b * c - c * a) = a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c := by
  ring

example (a b c: ℝ) : a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c = (a + b + c) * (a^2 + b^2 + c^2 -a * b - b * c - c * a)  := by
  ring

end


section
variable (R: Type*) [CommRing R]
variable (a b c d : R)

#check (add_assoc : ∀ a b c : R, a + b + c = a + (b + c))
#check (add_comm : ∀ a b : R, a + b = b + a)
#check (zero_add : ∀ a : R, 0 + a = a)
#check (neg_add_cancel : ∀ a : R, -a + a = 0)
#check (mul_assoc : ∀ a b c : R, a * b * c = a * (b * c))
#check (mul_one : ∀ a : R, a * 1 = a)

example : (a + b) * (c + d) = a * c + a * d + b * c + b * d := by ring

-- 代入 + 交换：`c = d*a + b`，`b = a*d`
-- 目标 `c = 2 * a * d` 里的 `2 * a * d` 是左结合 `(2 * a) * d`，最后一步别漏
example (hyp : c = d * a + b) (hyp' : b = a * d) : c = 2 * a * d := by
  rw [hyp]           -- c → d * a + b
  rw [hyp']          -- b → a * d
  rw [mul_comm d a]  -- d * a → a * d
  rw [← two_mul]     -- a * d + a * d → 2 * (a * d)
  rw [← mul_assoc]   -- 2 * (a * d) → 2 * a * d

-- 等价的一行写法（`rw` 可以一次给多个引理）
example (hyp : c = d * a + b) (hyp' : b = a * d) : c = 2 * a * d := by
  rw [hyp, hyp', mul_comm d a, ← two_mul, ← mul_assoc]

example (hyp : c = d * a + b) (hyp' : b = a * d) : c = 2 * a * d := by
  calc
    _ = d * a + b := by rw [hyp]
    _ = d * a + a * d := by rw [hyp']
    _ = a * d + a * d := by rw [mul_comm d a]
    _ = 2 * (a * d) := by rw [← two_mul]
    _ = 2 * a * d := by rw [← mul_assoc]

example (hyp : c = d * a + b) (hyp' : b = a * d) : c = 2 * a * d := by
  rw [hyp, hyp']
  ring_nf -- 目标变成 d * a + a * d = 2 * a * d

end


-- ⚠️ 名字别叫 `add_zero`：Mathlib 里已经有 `add_zero`（而且 `private` 也不能屏蔽
-- 已存在的公开声明，照样报 `a non-private declaration ... has already been declared`）。
-- 三种解法：起个新名 / 放进 namespace / 干脆用 `example`。
namespace MyRing
  variable {R : Type*} [Ring R]

  theorem my_add_zero (a : R) : a + 0 = a := by
    rw [add_comm, zero_add]

  theorem add_zero (a : R) : a + 0 = a := by
    rw [add_comm, zero_add]

  -- 只在本文件内可见，用 private 的新名字
  private theorem add_zero' (a : R) : a + 0 = a := by
    rw [add_comm, zero_add]

  example (a : R) : a + 0 = a := my_add_zero a
  example (a : R) : a + 0 = a := add_zero a
  example (a : R) : a + 0 = a := add_zero' a

  theorem add_neg_cancel (a : R) : a + -a = 0 := by
    rw [add_comm, neg_add_cancel]


  theorem neg_add_cancel_left (a b : R) : -a + (a + b) = b := by
    rw [← add_assoc, neg_add_cancel, zero_add]

  theorem neg_add_cancel_right (a b : R) : a + b + -b = a := by
    rw [add_assoc]
    rw [add_comm b (-b)]
    rw [neg_add_cancel]
    rw [add_zero]

-- 目标 `b = c`，把两边都还原成 `-a + (a + ·)` 的样子，再用 `h` 把 `a + b` 换成 `a + c`
theorem add_left_cancel (a b c : R) (h : a + b = a + c) : b = c := by
  rw [← neg_add_cancel_left a b]   -- 目标：-a + (a + b) = c
  rw [← neg_add_cancel_left a c]   -- 目标：-a + (a + b) = -a + (a + c)
  rw [h]                           -- 用 h 重写左边，两边相等，关闭

-- 另一种收尾：直接给等式，不用 rw [h]
theorem add_left_cancel' (a b c : R) (h : a + b = a + c) : b = c := by
  rw [← neg_add_cancel_left a b, ← neg_add_cancel_left a c]
  exact congrArg (fun x => -a + x) h

theorem add_right_cancel (a b c : R) :  a + b = c + b → a = c := by
  intro h
  rw [← neg_add_cancel_right a b] -- 目标：a + b + -b = c
  rw [← neg_add_cancel_right c b] -- 目标：a + b + -b = c + b + -b
  rw [h] -- c + b + -b = c + b + -b 全等

example (p q : Prop) : p → q → p := by
  intro hp hq
  exact hp


theorem mul_zero (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← mul_add]
    rw [add_zero]
    rw [add_zero]
  exact add_left_cancel (a * 0) (a * 0) 0 h

theorem zero_mul (a : R) : 0 * a = 0 := by
  have h : 0 * a + 0 * a = 0 * a + 0 := by
    rw [← add_mul]
    rw [zero_add]
    rw [add_zero]
  exact add_left_cancel (0 * a) (0 * a) 0 h

theorem neg_eq_of_add_eq_zero {a b: R} (h: a + b = 0) : -a = b := by
  have h' : a + -a = a + b := by
    rw [add_neg_cancel, h]
  exact add_left_cancel a (-a) b h'

theorem eq_neg_of_add_eq_zero {a b: R} (h: a + b = 0) : a = -b := by
  have h' : a + b = -b + b := by
    rw [h, neg_add_cancel]
  exact add_right_cancel a b (-b) h'

theorem neg_zero : (-0 : R) = 0 := by
  exact neg_eq_of_add_eq_zero (by rw [add_zero])

example : (-0 : R) = 0 := by
  exact neg_eq_of_add_eq_zero (a := 0) (b := 0) (by rw [add_zero])

example : (-0 : R) = 0 := by
  -- apply neg_eq_of_add_eq_zero
  apply @neg_eq_of_add_eq_zero R _ 0 0 -- _ 是 [Ring R] 实例，交给 Lean 推断；
  -- apply neg_eq_of_add_eq_zero (a := 0) (b := 0)
  rw [add_zero]

example (a b : ℝ) : a - b = a + -b := rfl
-- reflexivity
example (a b : ℝ) : a + -b = a - b := by rfl


end MyRing


/-! ## `Nat.sub 5 : ℕ → ℕ` —— 部分应用得到的函数

`Nat.sub : ℕ → ℕ → ℕ` 有两个参数，`Nat.sub 5` 把它部分应用到**第一个**参数上，
得到只差一个参数的函数 `fun x => 5 - x`。
注意方向：`Nat.sub 5 x = 5 - x`（5 是被减数），不是 `x - 5`。
`ℕ` 上的减法是**截断减法**：`5 - 7 = 0`。
-/

#check @Nat.sub       -- Nat.sub : ℕ → ℕ → ℕ
-- #print Nat.sub 会显示它是 brecOn 形式，源码是
--   | a, 0      => a
--   | a, succ b => pred (Nat.sub a b)   （递归在第二个参数上）
#check Nat.sub 5      -- Nat.sub 5 : ℕ → ℕ
#eval Nat.sub 5 3     -- 2
#eval Nat.sub 5 7     -- 0   （截断）
#eval Nat.sub 5 0     -- 5

/-- 定义 `5 - x` 这个函数的四种写法，定义上完全相等。 -/
-- A. lambda 显式写
def fA : ℕ → ℕ := fun x => 5 - x
-- B. 参数化写法（Lean 的语法糖，等价于 A）
def fB (x : ℕ) : ℕ := 5 - x
-- C. 直接把部分应用的结果当函数
def fC : ℕ → ℕ := Nat.sub 5
-- D. 不写类型，交给 Lean 推断
def fD := Nat.sub 5

#check fA   -- fA : ℕ → ℕ
#check fB   -- fB (x : ℕ) : ℕ
#check fC   -- fC : ℕ → ℕ
#check fD   -- fD : ℕ → ℕ
#eval fA 3  -- 2
#eval fB 3  -- 2
#eval fC 3  -- 2
#eval fD 3  -- 2
example : (fun x : ℕ => 5 - x) = Nat.sub 5 := rfl
example : fA = fC := rfl

-- 占位符写法（更短）
#check (5 - ·)         -- fun x => 5 - x : ℕ → ℕ
#eval (5 - ·) 3        -- 2
#eval (· - 5) 3        -- 0

-- 想要 `x - 5`（x 是被减数）：部分应用做不到（只能固定靠前的参数），
-- 要写 lambda，或者用 flip 调换参数顺序
def g : ℕ → ℕ := fun x => x - 5
#eval g 7              -- 2
def h : ℕ → ℕ := flip Nat.sub 5
#check h               -- h : ℕ → ℕ
#eval h 7              -- 2


end
