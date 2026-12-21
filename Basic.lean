module

public import Mathlib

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
