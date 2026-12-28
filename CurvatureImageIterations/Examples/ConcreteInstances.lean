import CurvatureImageIterations.Theorems.MainTheorem

/-!
# Concrete Non-Vacuity & Exact Ball Computations

This module verifies that all definitions, constants, exponents, and interfaces are consistent
and non-vacuous by computing every quantity explicitly on origin-centered Euclidean balls
`r • unitBall n` (`r > 0`) with `φ ≡ 1`:

* `polarBody_smul_unitBall`: `(r • B)° = r⁻¹ • B`.
* `blaschke_santalo_eq_ball`: `V(r • B) · V((r • B)°) = V(B)²` (equality in Blaschke–Santaló).
* `curvatureImageFn_ball`: Eq. (3.1) applied to `r • B` yields the exact constant reciprocal
  Gauss curvature `f_{r • B}(u) = r^{n-1}` for EVERY `p ∈ ℝ` (including `p = 0` and `p = -n`).
* `holder_jensen_eq_ball`: exact equality `ℬ_p^1(r • B) = n^n 𝒜_p^1(r • B)` in Eq. (3.5)
  for all `p ≠ 1` (both `p ≠ 0` and `p = 0`).
* `affine_isoperimetric_eq_ball`: exact equality `Ω(r • B)^{n+1} = n^{n+1} V(B)² V(r • B)^{n-1}`
  in the affine isoperimetric inequality.
* `ball_satisfies_assumption`: `r • B` satisfies all three cases of Assumption 3.1.
-/

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal
open Set Metric Filter MeasureTheory

namespace CurvatureImageIterations

noncomputable section

/-- Support function of `r • B` is constantly `r` on `𝕊ⁿ⁻¹`. -/
theorem supportOnSphere_smul_unitBall {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (u : Sphere n) :
    supportOnSphere (r • unitBall n) u = r := by
  rw [supportOnSphere_smul_body _ hr, supportOnSphere_unitBall, mul_one]

/-- Polar body of `r • B` is `r⁻¹ • B`. -/
theorem polarBody_smul_unitBall {n : ℕ} {r : ℝ} (hr : 0 < r) :
    polarBody (r • unitBall n) (hasOriginInInterior_smul hr (hasOriginInInterior_unitBall n)) =
      r⁻¹ • unitBall n := by
  ext y
  change y ∈ polarBody (r • unitBall n) (hasOriginInInterior_smul hr (hasOriginInInterior_unitBall n)) ↔
    y ∈ r⁻¹ • (unitBall n : Set (E n))
  rw [mem_polarBody_iff_supportFn_le_one, supportFn_smul_body _ hr.le, supportFn_unitBall, coe_unitBall]
  constructor
  · intro h
    refine ⟨r • y, ?_, by dsimp only; rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact h
  · rintro ⟨z, hz, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← mul_assoc,
      mul_inv_cancel₀ hr.ne', one_mul]
    exact hz

/-- Exact Blaschke–Santaló equality on origin-centered balls: `V(r • B) V((r • B)°) = V(B)²`. -/
theorem blaschke_santalo_eq_ball {n : ℕ} {r : ℝ} (hr : 0 < r) :
    vol (r • unitBall n) *
      vol (polarBody (r • unitBall n) (hasOriginInInterior_smul hr (hasOriginInInterior_unitBall n))) =
      (vol (unitBall n)) ^ 2 := by
  rw [polarBody_smul_unitBall hr, vol_smul_of_nonneg hr.le,
    vol_smul_of_nonneg (inv_pos.mpr hr).le, inv_pow]
  have hrn : r ^ n ≠ 0 := (pow_pos hr n).ne'
  calc r ^ n * vol (unitBall n) * ((r ^ n)⁻¹ * vol (unitBall n))
      = (r ^ n * (r ^ n)⁻¹) * (vol (unitBall n)) ^ 2 := by ring
    _ = (vol (unitBall n)) ^ 2 := by rw [mul_inv_cancel₀ hrn, one_mul]

/-- The `L_p` support integral of `r • B` with `φ ≡ 1`:
`∫_{𝕊ⁿ⁻¹} h_{r • B}^p dσ = n · V(B) · r^p`. -/
theorem lpSupportIntegral_ball {n : ℕ} (hn : 0 < n) (p : ℝ) {r : ℝ} (hr : 0 < r) :
    lpSupportIntegral p (PosContSphere.one n) (r • unitBall n) =
      (n : ℝ) * vol (unitBall n) * r ^ p := by
  unfold lpSupportIntegral
  have heq : (fun u : Sphere n => (supportOnSphere (r • unitBall n) u) ^ p / PosContSphere.one n u) =
      fun _ => r ^ p := by
    funext u; rw [supportOnSphere_smul_unitBall hr.le, PosContSphere.one_apply, div_one]
  rw [heq, integral_const, sphereMeasure_real_univ hn, smul_eq_mul]

/-- Formula (3.1) applied to `r • B` with `φ ≡ 1` produces the exact reciprocal Gauss curvature
`r^{n-1}` for EVERY `p ∈ ℝ`! -/
theorem curvatureImageFn_ball {n : ℕ} (hn : 0 < n) (p : ℝ) {r : ℝ} (hr : 0 < r) (u : Sphere n) :
    curvatureImageFn hn p (PosContSphere.one n) (r • unitBall n)
      (hasOriginInInterior_smul hr (hasOriginInInterior_unitBall n)) u = r ^ (n - 1) := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hVB : vol (unitBall n) ≠ 0 := (vol_unitBall_pos n).ne'
  simp only [curvatureImageFn, PosContSphere.coe_mk, lpSupportIntegral_ball hn p hr,
    vol_smul_of_nonneg hr.le, supportOnSphere_smul_unitBall hr.le, PosContSphere.one_apply, div_one]
  have hrp : r ^ p ≠ 0 := (Real.rpow_pos_of_pos hr p).ne'
  have hpow : r ^ n * r ^ (p - 1) / r ^ p = r ^ (n - 1) := by
    rw [← Real.rpow_natCast r n, ← Real.rpow_add hr, ← Real.rpow_sub hr,
      show (n : ℝ) + (p - 1) - p = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hn]; push_cast; ring,
      Real.rpow_natCast]
  calc r ^ n * vol (unitBall n) / (1 / (n : ℝ) * ((n : ℝ) * vol (unitBall n) * r ^ p)) * r ^ (p - 1)
      = (r ^ n * r ^ (p - 1) / r ^ p) *
          ((vol (unitBall n) / vol (unitBall n)) * ((n : ℝ) / (n : ℝ))) := by
        field_simp [hn0, hVB, hrp]
    _ = r ^ (n - 1) := by rw [hpow, div_self hVB, div_self hn0, mul_one, mul_one]

/-- Exact equality in Equation (3.5) (`holder_jensen_le` / `holder_ge`) on `r • B` with `φ ≡ 1`
and `f ≡ r^{n-1}` for EVERY `p ≠ 1` (both `p ≠ 0` and `p = 0`). -/
theorem holder_jensen_eq_ball {n : ℕ} (hn : 0 < n) {p : ℝ} (hp1 : p ≠ 1) {r : ℝ} (hr : 0 < r) :
    functionalB p (PosContSphere.one n) (r • unitBall n)
      (PosContSphere.const n (pow_pos hr (n - 1))) =
      (n : ℝ) ^ n * functionalA p (PosContSphere.one n) (r • unitBall n) := by
  have hball := hasOriginInInterior_smul hr (hasOriginInInterior_unitBall n)
  have hkid := key_identity hn hp1 (PosContSphere.one n) hball hball
  rw [div_self (vol_pos_of_hasOriginInInterior hball).ne', one_pow, mul_one] at hkid
  have hfn_eq : curvatureImageFn hn p (PosContSphere.one n) (r • unitBall n) hball =
      PosContSphere.const n (pow_pos hr (n - 1)) := by
    cases h1 : curvatureImageFn hn p (PosContSphere.one n) (r • unitBall n) hball with
    | mk g hc hpos =>
      congr 1
      funext u
      have := curvatureImageFn_ball hn p hr u
      rw [h1] at this
      exact this
  rw [hfn_eq] at hkid
  exact hkid

/-- Exact equality in the affine isoperimetric inequality on `r • B`:
`Ω(r • B)^{n+1} = n^{n+1} V(B)² V(r • B)^{n-1}`. -/
theorem affine_isoperimetric_eq_ball {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    (affineSurfaceArea (PosContSphere.const n (pow_pos hr (n - 1)))) ^ (n + 1) =
      (n : ℝ) ^ (n + 1) * (vol (unitBall n)) ^ 2 * (vol (r • unitBall n)) ^ (n - 1) := by
  have hball := hasOriginInInterior_smul hr (hasOriginInInterior_unitBall n)
  have himg := affineSurfaceArea_image_pow hn hball hball
  have hfn_eq : curvatureImageFn hn (-(n : ℝ)) (PosContSphere.one n) (r • unitBall n) hball =
      PosContSphere.const n (pow_pos hr (n - 1)) := by
    cases h1 : curvatureImageFn hn (-(n : ℝ)) (PosContSphere.one n) (r • unitBall n) hball with
    | mk g hc hpos =>
      congr 1
      funext u
      have := curvatureImageFn_ball hn (-(n : ℝ)) hr u
      rw [h1] at this
      exact this
  rw [hfn_eq] at himg
  rw [himg, show (vol (r • unitBall n)) ^ n =
    (vol (r • unitBall n)) ^ (n - 1) * vol (r • unitBall n) by
    cases n with
    | zero => omega
    | succ k => simp [pow_succ]]
  calc (n : ℝ) ^ (n + 1) * ((vol (r • unitBall n)) ^ (n - 1) * vol (r • unitBall n)) *
          vol (polarBody (r • unitBall n) hball)
      = (n : ℝ) ^ (n + 1) *
          (vol (r • unitBall n) * vol (polarBody (r • unitBall n) hball)) *
          (vol (r • unitBall n)) ^ (n - 1) := by ring
    _ = (n : ℝ) ^ (n + 1) * (vol (unitBall n)) ^ 2 * (vol (r • unitBall n)) ^ (n - 1) := by
        rw [blaschke_santalo_eq_ball hr]

/-- Every ball `r • B` (`r > 0`) is origin-symmetric and satisfies Assumption 3.1 for all
`-n ≤ p ≠ 1` with `φ ≡ 1`. -/
theorem ball_satisfies_assumption {n : ℕ} {p : ℝ} (hp_lo : -(n : ℝ) ≤ p) (hp1 : p ≠ 1)
    {r : ℝ} (hr : 0 < r) :
    CurvatureImageAssumption n p (PosContSphere.one n) (r • unitBall n) := by
  have hsym : IsOriginSymmetric (r • unitBall n) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, isOriginSymmetric_unitBall n x hx, smul_neg r x⟩
  have hint : HasOriginInInterior (r • unitBall n) :=
    hasOriginInInterior_smul hr (hasOriginInInterior_unitBall n)
  exact CurvatureImageAssumption.isotropic hp_lo hp1 rfl hint
    (satisfiesCentroidCond_of_even_symmetric p (PosContSphere.isEven_one n) hsym)

end

end CurvatureImageIterations
