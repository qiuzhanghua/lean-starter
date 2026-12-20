module

public import Mathlib

/-!
# 等腰三角形「三线合一」

设 `A B C` 是欧氏空间里的三角形，`AB = AC`，`M` 是 `BC` 的中点。则从顶点 `A` 出发

* 中线 `AM` 也是 **高**：`AM ⊥ BC`
* 中线 `AM` 也是 **角平分线**：`∠BAM = ∠MAC`

反过来，设 `D` 在直线 `BC` 上（`D = lineMap B C t`），且 `AB = AC`：

* 若 `AD ⊥ BC`，则 `D` 是 `BC` 中点；
* 若 `AD` 平分 `∠BAC`（且 `D ≠ A`），则 `D` 是 `BC` 中点。

也就是说「中、高、角平分」三者中任意一个都决定其余两个 —— 这就是「三线合一」。
-/

open EuclideanGeometry InnerProductGeometry
open scoped RealInnerProductSpace EuclideanGeometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {P : Type*} [MetricSpace P] [NormedAddTorsor V P]

noncomputable section

@[expose] public section

/-! ## 一、中线 ⟹ 高 -/

/-- `AB = AC`，`M` 为 `BC` 中点 ⟹ `AM ⊥ BC`。

证明：`A ∈ perpBisector B C`（因为 `AB = AC`），而 `perpBisector` 正是
「到 `B`、`C` 等距的点集」，其定义就是 `⟪c -ᵥ midpoint B C, C -ᵥ B⟫ = 0`。 -/
theorem isosceles_median_perp {A B C : P} (h : dist A B = dist A C) :
    ⟪A -ᵥ midpoint ℝ B C, C -ᵥ B⟫ = 0 := by
  rw [← AffineSubspace.mem_perpBisector_iff_inner_eq_zero]
  exact AffineSubspace.mem_perpBisector_iff_dist_eq.mpr h

/-! ## 二、中线 ⟹ 角平分线 -/

/-- `AB = AC`，`M` 为 `BC` 中点 ⟹ `AM` 平分 `∠BAC`。

证明是纯代数：记 `u = B -ᵥ A`，`v = C -ᵥ A`，`w = M -ᵥ A = ½u + ½v`。
`‖u‖ = ‖v‖`，并且 `⟪u, w⟫ = ½(‖u‖² + ⟪u,v⟫) = ⟪v, w⟫`，
所以两边夹角余弦相同。 -/
theorem isosceles_median_bisects {A B C : P} (h : dist A B = dist A C) :
    ∠ B A (midpoint ℝ B C) = ∠ (midpoint ℝ B C) A C := by
  set u : V := B -ᵥ A with hu
  set v : V := C -ᵥ A with hv
  set w : V := midpoint ℝ B C -ᵥ A with hw
  have hnorm : ‖u‖ = ‖v‖ := by
    have h1 : ‖u‖ = dist A B := by rw [hu, ← dist_eq_norm_vsub' V]
    have h2 : ‖v‖ = dist A C := by rw [hv, ← dist_eq_norm_vsub' V]
    rw [h1, h2, h]
  have hw' : w = (⅟2 : ℝ) • u + (⅟2 : ℝ) • v := by
    rw [hw, hu, hv, midpoint_vsub]
  have hinner : ⟪u, w⟫ = ⟪v, w⟫ := by
    rw [hw']
    simp only [inner_add_right, inner_smul_right]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm, real_inner_comm u v]
    ring
  simp only [EuclideanGeometry.angle]
  rw [InnerProductGeometry.angle_comm (midpoint ℝ B C -ᵥ A) (C -ᵥ A)]
  simp only [hu, hv, hw] at hnorm hinner ⊢
  show InnerProductGeometry.angle u w = InnerProductGeometry.angle v w
  unfold InnerProductGeometry.angle
  rw [hinner, hnorm]

/-! ## 三、逆命题：高 ⟹ 中 -/

/-- `AB = AC`，`D` 在直线 `BC` 上（`D = lineMap B C t`），且 `AD ⊥ BC`，则 `D` 是 `BC` 中点。

证明：把 `D -ᵥ A` 写作 `t • (C -ᵥ B) + (B -ᵥ A)`，垂直于 `BC` 给出
`t‖BC‖² + ⟪B -ᵥ A, C -ᵥ B⟫ = 0`，而由 `AB = AC` 可算出
`⟪B -ᵥ A, C -ᵥ B⟫ = -‖BC‖²/2`，于是 `t = 1/2`。 -/
theorem isosceles_perp_is_midpoint {A B C : P} (h : dist A B = dist A C) (hBC : B ≠ C) (t : ℝ)
    (hperp : ⟪A -ᵥ AffineMap.lineMap B C t, C -ᵥ B⟫ = 0) : t = 1 / 2 := by
  set a : V := B -ᵥ A with ha
  set b : V := C -ᵥ A with hb
  set e : V := C -ᵥ B with he
  have hnorm : ‖a‖ = ‖b‖ := by
    rw [ha, hb, ← dist_eq_norm_vsub' V, ← dist_eq_norm_vsub' V]; exact h
  have heb : e = b - a := by
    rw [he, ha, hb, ← vsub_sub_vsub_cancel_right C B A]
  have hD : AffineMap.lineMap B C t -ᵥ A = t • e + a := by
    rw [AffineMap.lineMap_apply, vadd_vsub_assoc, he, ha]
  have h2 : ⟪AffineMap.lineMap B C t -ᵥ A, e⟫ = 0 := by
    rw [← neg_vsub_eq_vsub_rev, inner_neg_left, hperp, neg_zero]
  rw [hD, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h2
  have h3 : ⟪a, e⟫ = -‖e‖ ^ 2 / 2 := by
    rw [heb, inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real]
    rw [real_inner_comm b a, hnorm]
    ring
  rw [h3] at h2
  have hnz : ‖e‖ ^ 2 ≠ 0 := by
    rw [he]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hBC.symm))
  have h4 : t * ‖e‖ ^ 2 = ‖e‖ ^ 2 / 2 := by linarith
  refine mul_right_cancel₀ hnz ?_
  linarith

/-! ## 四、逆命题：角平分线 ⟹ 中 -/

/-- `AB = AC`，`D` 在直线 `BC` 上，`AD` 平分 `∠BAC`（且 `D ≠ A`），则 `D` 是 `BC` 中点。 -/
theorem isosceles_bisect_is_midpoint {A B C : P} (h : dist A B = dist A C) (hBC : B ≠ C)
    (t : ℝ) (hangle : ∠ B A (AffineMap.lineMap B C t) = ∠ (AffineMap.lineMap B C t) A C)
    (hDA : AffineMap.lineMap B C t ≠ A) : t = 1 / 2 := by
  set a : V := B -ᵥ A with ha
  set b : V := C -ᵥ A with hb
  set e : V := C -ᵥ B with he
  set w : V := AffineMap.lineMap B C t -ᵥ A with hw
  have hnorm : ‖a‖ = ‖b‖ := by
    rw [ha, hb, ← dist_eq_norm_vsub' V, ← dist_eq_norm_vsub' V]; exact h
  have hAB : A ≠ B := by
    intro hAB'
    rw [hAB', dist_self] at h
    exact hBC (dist_eq_zero.mp h.symm)
  have ha0 : a ≠ 0 := by
    rw [ha]; exact vsub_ne_zero.mpr hAB.symm
  have hw0 : w ≠ 0 := by
    rw [hw]; exact vsub_ne_zero.mpr hDA
  have heb : e = b - a := by
    rw [he, ha, hb, ← vsub_sub_vsub_cancel_right C B A]
  have hw' : w = t • e + a := by
    rw [hw, ha, he, AffineMap.lineMap_apply, vadd_vsub_assoc]
  have h1 := hangle
  simp only [EuclideanGeometry.angle] at h1
  have hcos : ⟪a, w⟫ / (‖a‖ * ‖w‖) = ⟪w, b⟫ / (‖w‖ * ‖b‖) := by
    rw [← InnerProductGeometry.cos_angle a w, ← InnerProductGeometry.cos_angle w b]
    simp only [ha, hb, hw] at h1 ⊢
    rw [h1]
  have hLa : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha0
  have hLw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
  have hLb : ‖b‖ ≠ 0 := by rw [← hnorm]; exact hLa
  have hinner : ⟪a, w⟫ = ⟪w, b⟫ := by
    have hc := hcos
    field_simp at hc
    rw [hnorm] at hc
    refine mul_right_cancel₀ hLb ?_
    linarith
  have h3 : ⟪a, e⟫ = -‖e‖ ^ 2 / 2 := by
    rw [heb, inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real]
    rw [real_inner_comm b a, hnorm]
    ring
  have her : ⟪e, w⟫ = 0 := by
    have h2 : ⟪e, w⟫ = ⟪b, w⟫ - ⟪a, w⟫ := by rw [heb, inner_sub_left]
    rw [h2, ← real_inner_comm b w, ← hinner, sub_self]
  rw [hw', inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    ← real_inner_comm e a, h3] at her
  have h5 : ‖e‖ ^ 2 ≠ 0 := by
    rw [he]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hBC.symm))
  have h4 : t * ‖e‖ ^ 2 = ‖e‖ ^ 2 / 2 := by linarith
  refine mul_left_cancel₀ h5 ?_
  linarith

/-! ## 五、推论：三者互相决定 -/

/-- 高 ⟹ 角平分线 -/
theorem isosceles_perp_bisects {A B C : P} (h : dist A B = dist A C) (hBC : B ≠ C) (t : ℝ)
    (hperp : ⟪A -ᵥ AffineMap.lineMap B C t, C -ᵥ B⟫ = 0) :
    ∠ B A (AffineMap.lineMap B C t) = ∠ (AffineMap.lineMap B C t) A C := by
  have ht : t = 1 / 2 := isosceles_perp_is_midpoint h hBC t hperp
  have hD : AffineMap.lineMap B C t = midpoint ℝ B C := by
    rw [ht, one_div, midpoint, ← invOf_eq_inv]
  rw [hD]
  exact isosceles_median_bisects h

/-- 角平分线 ⟹ 高 -/
theorem isosceles_bisect_perp {A B C : P} (h : dist A B = dist A C) (hBC : B ≠ C) (t : ℝ)
    (hangle : ∠ B A (AffineMap.lineMap B C t) = ∠ (AffineMap.lineMap B C t) A C)
    (hDA : AffineMap.lineMap B C t ≠ A) :
    ⟪A -ᵥ AffineMap.lineMap B C t, C -ᵥ B⟫ = 0 := by
  have ht : t = 1 / 2 := isosceles_bisect_is_midpoint h hBC t hangle hDA
  have hD : AffineMap.lineMap B C t = midpoint ℝ B C := by
    rw [ht, one_div, midpoint, ← invOf_eq_inv]
  rw [hD]
  exact isosceles_median_perp h

/-! ## 六、打包成「三线合一」 -/

/-- **三线合一**：等腰三角形顶点的中线、高、角平分线互相重合。 -/
theorem isosceles_three_lines {A B C : P} (h : dist A B = dist A C) :
    (⟪A -ᵥ midpoint ℝ B C, C -ᵥ B⟫ = 0) ∧
    (∠ B A (midpoint ℝ B C) = ∠ (midpoint ℝ B C) A C) ∧
    (dist B (midpoint ℝ B C) = dist C (midpoint ℝ B C)) :=
  ⟨isosceles_median_perp h, isosceles_median_bisects h,
    dist_left_midpoint_eq_dist_right_midpoint B C⟩

end
