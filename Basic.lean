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
