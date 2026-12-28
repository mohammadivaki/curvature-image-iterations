import CurvatureImageIterations.Operators.AffineGeometry
import CurvatureImageIterations.PDE.MPFixedPointEllipsoid
import CurvatureImageIterations.PDE.BCDUniqueness

/-!
# Unconditional Main Theorems of Ivaki (2020)

This module instantiates every convex-geometric, analytic, and PDE interface of
`CurvatureImageIterations` with the unconditionally proved theorems from:
* `CurvatureImageIterations.ConvexGeometry.MixedVolumeBridge` (`mixedVolumeContext`, `surfaceArea`,
  `surfaceArea_cont`, `isoperimetric_ball_of_eq`, `urysohn_ineq`),
* `CurvatureImageIterations.ConvexGeometry.MinkowskiExistence` (`minkowski_existence`,
  `minkowski_existence_even`),
* `CurvatureImageIterations.ConvexGeometry.IsotropicEntropyAndOp` (`curvatureImageOp_non_even`,
  `curvatureImageOp_isotropic`, `curvatureImageEven`),
* `CurvatureImageIterations.ConvexGeometry.BlaschkeSantalo` (`blaschke_santalo`, `agn_theorem_9_2`),
* `CurvatureImageIterations.Operators.C0EstimatesAndContinuity` (`ivaki2016_c0_estimate_*`,
  `curvatureImage_continuous_*`, `curvatureImageEven_continuous`),
* `CurvatureImageIterations.Operators.AffineGeometry` (`santalo_sl_invariant`, `affine_equivariance`,
  `exists_minimalPosition`, `minimalPosition_C0_bounds`, `affineCurvatureContext`),
* `CurvatureImageIterations.PDE.CaffarelliSmoothness`
  (`isSmoothStrictlyConvex_and_gaussCurvature_of_lp_minkowski`),
* `CurvatureImageIterations.PDE.MPFixedPointEllipsoid` (`mp_fixed_point_ellipsoid`),
* `CurvatureImageIterations.PDE.BCDUniqueness` (`bcd_ball_uniqueness`).

## Main results

* `ivaki_theorem_1_1_part1_even` and `ivaki_theorem_1_1_part1_non_even` give the
  subsequential convergence of Theorem 1.1 (1).
* `ivaki_theorem_1_1_part2` uses `bcd_ball_uniqueness` to identify the limit in part (2).
* `ivaki_theorem_1_1_part3` uses the volume-product argument on p. 9 and the
  classification of fixed points in `mp_fixed_point_ellipsoid`.
* `ivaki_affine_isoperimetric_ineq`, `ivaki_affineSurfaceArea_le_image`,
  `ivaki_volume_product_iterate_step` and `ivaki_affine_iterate_volume_bounds`
  give the affine estimates in the introduction.
-/

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal
open Set Metric Filter MeasureTheory

namespace CurvatureImageIterations

noncomputable section

/-! ### Helper lemmas for the origin-symmetric even operator `curvatureImageEven` -/

private lemma iterate_curvatureImageEven_spec {n : ℕ} (hn2 : 2 ≤ n) (p : ℝ)
    {φ : PosContSphere n} (hφ_even : φ.IsEven) {K : ConvexBody (E n)}
    (hK_sym : IsOriginSymmetric K) (hK_int : HasOriginInInterior K) :
    ∀ i : ℕ, IsOriginSymmetric ((curvatureImageEven hn2 p hφ_even)^[i] K) ∧
      HasOriginInInterior ((curvatureImageEven hn2 p hφ_even)^[i] K) := by
  intro i
  induction i with
  | zero => exact ⟨hK_sym, hK_int⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hspec := curvatureImageEven_spec hn2 p hφ_even ih.1 ih.2
    exact ⟨hspec.1, hspec.2.1⟩

private lemma vol_curvatureImageEven_le {n : ℕ} (hn2 : 2 ≤ n) (p : ℝ)
    {φ : PosContSphere n} (hφ_even : φ.IsEven) {K : ConvexBody (E n)}
    (hK_sym : IsOriginSymmetric K) (hK_int : HasOriginInInterior K) :
    vol (curvatureImageEven hn2 p hφ_even K) ≤ vol K := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hspec := curvatureImageEven_spec hn2 p hφ_even hK_sym hK_int
  have hV1 : (mixedVolumeContext hn2).V₁ (curvatureImageEven hn2 p hφ_even K) K = vol K :=
    (mixedVolumeContext hn2).V₁_curvatureImage_self hn hK_int hspec.2.2.1
  have hmink := (mixedVolumeContext hn2).minkowski_ineq hspec.2.1 hK_int
  rw [hV1] at hmink
  have hVK : 0 < vol K := vol_pos_of_hasOriginInInterior hK_int
  have hKn : (vol K) ^ n = (vol K) ^ (n - 1) * vol K := by
    cases n with
    | zero => omega
    | succ k => simp [pow_succ]
  rw [hKn] at hmink
  have hpow_le := le_of_mul_le_mul_right hmink hVK
  have hn1 : 0 < n - 1 := Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by decide) hn2)
  exact le_of_pow_le_pow_left₀ hn1.ne' hVK.le hpow_le

private lemma vol_curvatureImageEven_eq_iff {n : ℕ} (hn2 : 2 ≤ n) {p : ℝ} (hp1 : p ≠ 1)
    {φ : PosContSphere n} (hφ_even : φ.IsEven) {K : ConvexBody (E n)}
    (hK_sym : IsOriginSymmetric K) (hK_int : HasOriginInInterior K) :
    vol (curvatureImageEven hn2 p hφ_even K) = vol K ↔ curvatureImageEven hn2 p hφ_even K = K := by
  constructor
  · intro heq
    have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
    have hspec := curvatureImageEven_spec hn2 p hφ_even hK_sym hK_int
    have hV1 : (mixedVolumeContext hn2).V₁ (curvatureImageEven hn2 p hφ_even K) K = vol K :=
      (mixedVolumeContext hn2).V₁_curvatureImage_self hn hK_int hspec.2.2.1
    have hMinkEq : ((mixedVolumeContext hn2).V₁ (curvatureImageEven hn2 p hφ_even K) K) ^ n =
        (vol (curvatureImageEven hn2 p hφ_even K)) ^ (n - 1) * vol K := by
      rw [hV1, heq]
      cases n with
      | zero => omega
      | succ k => simp [pow_succ]
    obtain ⟨c, hcpos, x₀, hx₀⟩ :=
      ((mixedVolumeContext hn2).minkowski_eq_iff hspec.2.1 hK_int).mp hMinkEq
    have hc1 : c = 1 := by
      have hvolK : vol K = c ^ n * vol (curvatureImageEven hn2 p hφ_even K) := by
        conv_lhs => rw [hx₀]
        rw [vol_translate, vol_smul_of_nonneg hcpos.le]
      have hVpos : 0 < vol (curvatureImageEven hn2 p hφ_even K) :=
        vol_pos_of_hasOriginInInterior hspec.2.1
      have hcn : c ^ n = 1 := mul_right_cancel₀ hVpos.ne' (by linarith)
      have h1 : c ^ n = 1 ^ n := by simpa using hcn
      exact le_antisymm
        (le_of_pow_le_pow_left₀ hn.ne' zero_le_one h1.le)
        (le_of_pow_le_pow_left₀ hn.ne' hcpos.le h1.ge)
    rw [hc1, one_smul] at hx₀
    have hcK : SatisfiesCentroidCond p φ K :=
      satisfiesCentroidCond_of_even_symmetric p hφ_even hK_sym
    have hx0_zero : x₀ = 0 := unique_translation_integral_zero hp1 φ.continuous φ.pos hspec.2.1
      (hx₀ ▸ hK_int) hspec.2.2.2 (hx₀ ▸ hcK)
    rw [hx0_zero, translate_zero] at hx₀
    exact hx₀.symm
  · intro heq; rw [heq]

private lemma functionalA_step_even {n : ℕ} (hn2 : 2 ≤ n) {p : ℝ} (hp : p < 1)
    {φ : PosContSphere n} (hφ_even : φ.IsEven) {K : ConvexBody (E n)}
    (hK_sym : IsOriginSymmetric K) (hK_int : HasOriginInInterior K) :
    functionalA p φ K ≤
      (vol (curvatureImageEven hn2 p hφ_even K) / vol K) ^ (n - 1) *
        functionalA p φ (curvatureImageEven hn2 p hφ_even K) ∧
    (vol (curvatureImageEven hn2 p hφ_even K) / vol K) ^ (n - 1) *
        functionalA p φ (curvatureImageEven hn2 p hφ_even K) ≤
      functionalA p φ (curvatureImageEven hn2 p hφ_even K) := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hspec := curvatureImageEven_spec hn2 p hφ_even hK_sym hK_int
  have hVK : 0 < vol K := vol_pos_of_hasOriginInInterior hK_int
  have hVimg : 0 < vol (curvatureImageEven hn2 p hφ_even K) :=
    vol_pos_of_hasOriginInInterior hspec.2.1
  have hkid := key_identity hn hp.ne φ hK_int hspec.2.1
  have hV1_img : ∫ u : Sphere n, supportOnSphere (translate (curvatureImageEven hn2 p hφ_even K) (-0)) u *
      curvatureImageFn hn p φ K hK_int u ∂(sphereMeasure n) =
      (n : ℝ) * vol (curvatureImageEven hn2 p hφ_even K) :=
    (mixedVolumeContext hn2).integral_support_mul_curvatureFn hn (x := 0) hspec.2.1 hspec.2.2.1
  have hhold := holder_jensen_le hn hp φ (x := 0) hspec.2.1 (curvatureImageFn hn p φ K hK_int) hV1_img
  rw [neg_zero, translate_zero, hkid] at hhold
  have hn_pos : 0 < (n : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hn) n
  have h1 : (vol K / vol (curvatureImageEven hn2 p hφ_even K)) ^ (n - 1) * functionalA p φ K ≤
      functionalA p φ (curvatureImageEven hn2 p hφ_even K) :=
    le_of_mul_le_mul_left (by linarith) hn_pos
  have hratio_pos : 0 < (vol (curvatureImageEven hn2 p hφ_even K) / vol K) ^ (n - 1) :=
    pow_pos (div_pos hVimg hVK) (n - 1)
  have hcancel : (vol (curvatureImageEven hn2 p hφ_even K) / vol K) ^ (n - 1) *
      (vol K / vol (curvatureImageEven hn2 p hφ_even K)) ^ (n - 1) = 1 := by
    rw [← mul_pow, div_mul_div_cancel₀ hVK.ne', div_self hVimg.ne', one_pow]
  have hpart1 : functionalA p φ K ≤
      (vol (curvatureImageEven hn2 p hφ_even K) / vol K) ^ (n - 1) *
        functionalA p φ (curvatureImageEven hn2 p hφ_even K) := by
    have hmul := mul_le_mul_of_nonneg_left h1 hratio_pos.le
    calc functionalA p φ K
        = ((vol (curvatureImageEven hn2 p hφ_even K) / vol K) ^ (n - 1) *
            (vol K / vol (curvatureImageEven hn2 p hφ_even K)) ^ (n - 1)) * functionalA p φ K := by
          rw [hcancel, one_mul]
      _ = (vol (curvatureImageEven hn2 p hφ_even K) / vol K) ^ (n - 1) *
            ((vol K / vol (curvatureImageEven hn2 p hφ_even K)) ^ (n - 1) * functionalA p φ K) := by ring
      _ ≤ (vol (curvatureImageEven hn2 p hφ_even K) / vol K) ^ (n - 1) *
            functionalA p φ (curvatureImageEven hn2 p hφ_even K) := hmul
  have hvol_le : vol (curvatureImageEven hn2 p hφ_even K) ≤ vol K :=
    vol_curvatureImageEven_le hn2 p hφ_even hK_sym hK_int
  have hratio_le1 : (vol (curvatureImageEven hn2 p hφ_even K) / vol K) ^ (n - 1) ≤ 1 :=
    pow_le_one₀ (div_nonneg hVimg.le hVK.le) ((div_le_one hVK).mpr hvol_le)
  have hpart2 : (vol (curvatureImageEven hn2 p hφ_even K) / vol K) ^ (n - 1) *
      functionalA p φ (curvatureImageEven hn2 p hφ_even K) ≤
      functionalA p φ (curvatureImageEven hn2 p hφ_even K) := by
    calc (vol (curvatureImageEven hn2 p hφ_even K) / vol K) ^ (n - 1) *
            functionalA p φ (curvatureImageEven hn2 p hφ_even K)
        ≤ 1 * functionalA p φ (curvatureImageEven hn2 p hφ_even K) :=
          mul_le_mul_of_nonneg_right hratio_le1 (functionalA_pos hn p φ hspec.2.1).le
      _ = functionalA p φ (curvatureImageEven hn2 p hφ_even K) := one_mul _
  exact ⟨hpart1, hpart2⟩

private lemma uniform_volume_bounds_even {n : ℕ} (hn2 : 2 ≤ n)
    {p : ℝ} (hp_lo : -(n : ℝ) < p) (hp_hi : p < 1)
    {φ : PosContSphere n} (hφ_even : φ.IsEven) {K : ConvexBody (E n)}
    (hK_sym : IsOriginSymmetric K) (hK_int : HasOriginInInterior K) :
    ∃ v₀ > 0, ∀ i : ℕ,
      v₀ ≤ vol ((curvatureImageEven hn2 p hφ_even)^[i] K) ∧
      vol ((curvatureImageEven hn2 p hφ_even)^[i] K) ≤ vol K := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2; linarith
  let Λ := curvatureImageEven hn2 p hφ_even
  have hiter := iterate_curvatureImageEven_spec hn2 p hφ_even hK_sym hK_int
  have hv_anti : Antitone (fun i => vol (Λ^[i] K)) := by
    refine antitone_nat_of_succ_le fun i => ?_
    rw [Function.iterate_succ_apply']
    exact vol_curvatureImageEven_le hn2 p hφ_even (hiter i).1 (hiter i).2
  have hv_upper : ∀ i, vol (Λ^[i] K) ≤ vol K := fun i => by
    simpa using hv_anti (Nat.zero_le i)
  -- Shift one step to `K₁ = Λ K ∈ ℱ_o`.
  have hK1_spec := curvatureImageEven_spec hn2 p hφ_even hK_sym hK_int
  let K₁ := Λ K
  let f₁ := curvatureImageFn hn p φ K hK_int
  have hiter1 := iterate_curvatureImageEven_spec hn2 p hφ_even hK1_spec.1 hK1_spec.2.1
  by_cases hp0 : p = 0
  · subst hp0
    obtain ⟨c_φ, hcφ_pos, hB0⟩ := functionalB_zero_le_of_blaschke_santalo hn φ
    have hγ_pos : 0 < zeroGamma φ := zeroGamma_pos hn φ
    let c₀ : ℝ := (zeroGamma φ / c_φ) ^ (1 / ((n : ℝ) - 1))
    have hc0_pos : 0 < c₀ := Real.rpow_pos_of_pos (div_pos hγ_pos hcφ_pos) _
    have hstep0 : ∀ {M : ConvexBody (E n)}, IsOriginSymmetric M → (hM_int : HasOriginInInterior M) →
        ∀ {f_M : PosContSphere n}, (mixedVolumeContext hn2).HasCurvatureFn M f_M →
        functionalOmega 0 φ f_M ≤ functionalOmega 0 φ (curvatureImageFn hn 0 φ M hM_int) := by
      intro M hM_sym hM_int f_M hfM
      have hMspec := curvatureImageEven_spec hn2 0 hφ_even hM_sym hM_int
      have hVM : 0 < vol M := vol_pos_of_hasOriginInInterior hM_int
      have hVimg : 0 < vol (Λ M) := vol_pos_of_hasOriginInInterior hMspec.2.1
      have hkid := key_identity hn (by norm_num : (0 : ℝ) ≠ 1) φ hM_int hMspec.2.1
      have hV1M := (mixedVolumeContext hn2).integral_support_mul_curvatureFn hn (x := 0) hM_int hfM
      have hhold := holder_jensen_le hn zero_lt_one φ (x := 0) hM_int f_M hV1M
      rw [neg_zero, translate_zero] at hhold
      have hB_le : (vol M / vol (Λ M)) ^ (n - 1) * functionalB 0 φ M f_M ≤
          functionalB 0 φ (Λ M) (curvatureImageFn hn 0 φ M hM_int) := by
        rw [hkid]
        have hmul := mul_le_mul_of_nonneg_left hhold (pow_nonneg (div_nonneg hVM.le hVimg.le) (n - 1))
        linarith
      rw [functionalB_zero_eq_gamma_mul_omega hn φ M f_M,
        functionalB_zero_eq_gamma_mul_omega hn φ (Λ M) _] at hB_le
      have hV_simp : (vol M / vol (Λ M)) ^ (n - 1) * (vol M) ^ (1 - (n : ℝ)) =
          (vol (Λ M)) ^ (1 - (n : ℝ)) := by
        have h1 : (vol M) ^ (1 - (n : ℝ)) = ((vol M) ^ (n - 1))⁻¹ := by
          rw [← Real.rpow_natCast (vol M) (n - 1), ← Real.rpow_neg hVM.le, Nat.cast_sub hn]
          push_cast; ring_nf
        have h2 : (vol (Λ M)) ^ (1 - (n : ℝ)) = ((vol (Λ M)) ^ (n - 1))⁻¹ := by
          rw [← Real.rpow_natCast (vol (Λ M)) (n - 1), ← Real.rpow_neg hVimg.le, Nat.cast_sub hn]
          push_cast; ring_nf
        rw [div_pow, h1, h2]
        field_simp [(pow_pos hVM (n - 1)).ne', (pow_pos hVimg (n - 1)).ne']
      have hL : (vol M / vol (Λ M)) ^ (n - 1) * ((vol M) ^ (1 - (n : ℝ)) * zeroGamma φ *
          functionalOmega 0 φ f_M) =
          ((vol (Λ M)) ^ (1 - (n : ℝ)) * zeroGamma φ) * functionalOmega 0 φ f_M := by
        calc _ = ((vol M / vol (Λ M)) ^ (n - 1) * (vol M) ^ (1 - (n : ℝ))) *
                  zeroGamma φ * functionalOmega 0 φ f_M := by ring
          _ = ((vol (Λ M)) ^ (1 - (n : ℝ)) * zeroGamma φ) * functionalOmega 0 φ f_M := by
              rw [hV_simp]
      rw [hL] at hB_le
      exact le_of_mul_le_mul_left hB_le (mul_pos (Real.rpow_pos_of_pos hVimg _) hγ_pos)
    have hex : ∀ j : ℕ, ∃ f_j : PosContSphere n,
        (mixedVolumeContext hn2).HasCurvatureFn (Λ^[j] K₁) f_j ∧
        functionalOmega 0 φ f₁ ≤ functionalOmega 0 φ f_j := by
      intro j
      induction j with
      | zero => exact ⟨f₁, hK1_spec.2.2.1, le_rfl⟩
      | succ k ih =>
        obtain ⟨f_k, hfk, hle_k⟩ := ih
        have hk := hiter1 k
        rw [Function.iterate_succ_apply']
        refine ⟨curvatureImageFn hn 0 φ (Λ^[k] K₁) hk.2,
          (curvatureImageEven_spec hn2 0 hφ_even hk.1 hk.2).2.2.1, ?_⟩
        exact hle_k.trans (hstep0 hk.1 hk.2 hfk)
    let v₁ : ℝ := c₀ * (functionalOmega 0 φ f₁) ^ (1 / ((n : ℝ) - 1))
    have hv1_pos : 0 < v₁ := mul_pos hc0_pos (Real.rpow_pos_of_pos (functionalOmega_pos hn 0 φ f₁) _)
    refine ⟨min (vol K) v₁, lt_min (vol_pos_of_hasOriginInInterior hK_int) hv1_pos, fun i => ⟨?_, hv_upper i⟩⟩
    cases i with
    | zero => simp
    | succ k =>
      rw [Function.iterate_succ_apply]
      obtain ⟨f_k, hfk, hOm_ge⟩ := hex k
      have hk := hiter1 k
      have hVk : 0 < vol (Λ^[k] K₁) := vol_pos_of_hasOriginInInterior hk.2
      obtain ⟨s, hs, hBS_k⟩ := blaschke_santalo hn2 (Λ^[k] K₁) hk.2
      have hV1_k := (mixedVolumeContext hn2).integral_support_mul_curvatureFn hn hs hfk
      have hBk : functionalB 0 φ (Λ^[k] K₁) f_k ≤ c_φ := hB0 hs f_k hV1_k hBS_k
      rw [functionalB_zero_eq_gamma_mul_omega hn φ (Λ^[k] K₁) f_k] at hBk
      have hcancel : (vol (Λ^[k] K₁)) ^ ((n : ℝ) - 1) * (vol (Λ^[k] K₁)) ^ (1 - (n : ℝ)) = 1 := by
        rw [← Real.rpow_add hVk]; ring_nf; exact Real.rpow_zero _
      have hmul := mul_le_mul_of_nonneg_left hBk (Real.rpow_nonneg hVk.le ((n : ℝ) - 1))
      have hOm_le : (zeroGamma φ / c_φ) * functionalOmega 0 φ f_k ≤ (vol (Λ^[k] K₁)) ^ ((n : ℝ) - 1) := by
        have h1 : zeroGamma φ * functionalOmega 0 φ f_k ≤ c_φ * (vol (Λ^[k] K₁)) ^ ((n : ℝ) - 1) := by
          calc zeroGamma φ * functionalOmega 0 φ f_k
              = ((vol (Λ^[k] K₁)) ^ ((n : ℝ) - 1) * (vol (Λ^[k] K₁)) ^ (1 - (n : ℝ))) *
                  (zeroGamma φ * functionalOmega 0 φ f_k) := by rw [hcancel, one_mul]
            _ = (vol (Λ^[k] K₁)) ^ ((n : ℝ) - 1) *
                  ((vol (Λ^[k] K₁)) ^ (1 - (n : ℝ)) * zeroGamma φ * functionalOmega 0 φ f_k) := by ring
            _ ≤ (vol (Λ^[k] K₁)) ^ ((n : ℝ) - 1) * c_φ := hmul
            _ = c_φ * (vol (Λ^[k] K₁)) ^ ((n : ℝ) - 1) := by ring
        rw [div_mul_eq_mul_div, div_le_iff₀ hcφ_pos]; linarith
      have hpow := Real.rpow_le_rpow
        (mul_nonneg (div_nonneg hγ_pos.le hcφ_pos.le) (functionalOmega_pos hn 0 φ f_k).le)
        hOm_le (div_nonneg zero_le_one hn1_pos.le)
      rw [Real.mul_rpow (div_nonneg hγ_pos.le hcφ_pos.le) (functionalOmega_pos hn 0 φ f_k).le,
        ← Real.rpow_mul hVk.le, mul_one_div_cancel hn1_pos.ne', Real.rpow_one] at hpow
      have hOm_pow := Real.rpow_le_rpow (functionalOmega_pos hn 0 φ f₁).le hOm_ge
        (div_nonneg zero_le_one hn1_pos.le)
      exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left hOm_pow hc0_pos.le).trans hpow)
  · obtain ⟨C, hCpos, hBle⟩ :=
      functionalB_le_const_ne_zero hn (mixedVolumeContext hn2) hp_hi hp0 φ
        (agn_theorem_9_2 hn2 hp_lo.le hp0)
    let c_p : ℝ := C ^ (-((n : ℝ) - 1)⁻¹)
    have hcp_pos : 0 < c_p := Real.rpow_pos_of_pos hCpos _
    have hstep_ne : ∀ {M : ConvexBody (E n)}, IsOriginSymmetric M → (hM_int : HasOriginInInterior M) →
        ∀ {f_M : PosContSphere n}, (mixedVolumeContext hn2).HasCurvatureFn M f_M →
        (functionalOmega p φ f_M) ^ ((n : ℝ) * (p - 1) / (p * ((n : ℝ) - 1))) ≤
          (functionalOmega p φ (curvatureImageFn hn p φ M hM_int)) ^
            ((n : ℝ) * (p - 1) / (p * ((n : ℝ) - 1))) := by
      intro M hM_sym hM_int f_M hfM
      have hMspec := curvatureImageEven_spec hn2 p hφ_even hM_sym hM_int
      have hVM : 0 < vol M := vol_pos_of_hasOriginInInterior hM_int
      have hVimg : 0 < vol (Λ M) := vol_pos_of_hasOriginInInterior hMspec.2.1
      have hkid := key_identity hn hp_hi.ne φ hM_int hMspec.2.1
      have hV1M := (mixedVolumeContext hn2).integral_support_mul_curvatureFn hn (x := 0) hM_int hfM
      have hhold := holder_jensen_le hn hp_hi φ (x := 0) hM_int f_M hV1M
      rw [neg_zero, translate_zero] at hhold
      have hB_le : (vol M / vol (Λ M)) ^ (n - 1) * functionalB p φ M f_M ≤
          functionalB p φ (Λ M) (curvatureImageFn hn p φ M hM_int) := by
        rw [hkid]
        have hmul := mul_le_mul_of_nonneg_left hhold (pow_nonneg (div_nonneg hVM.le hVimg.le) (n - 1))
        linarith
      simp only [functionalB, hp0, ↓reduceIte] at hB_le
      have hV_simp : (vol M / vol (Λ M)) ^ (n - 1) * (vol M) ^ (1 - (n : ℝ)) =
          (vol (Λ M)) ^ (1 - (n : ℝ)) := by
        have h1 : (vol M) ^ (1 - (n : ℝ)) = ((vol M) ^ (n - 1))⁻¹ := by
          rw [← Real.rpow_natCast (vol M) (n - 1), ← Real.rpow_neg hVM.le, Nat.cast_sub hn]
          push_cast; ring_nf
        have h2 : (vol (Λ M)) ^ (1 - (n : ℝ)) = ((vol (Λ M)) ^ (n - 1))⁻¹ := by
          rw [← Real.rpow_natCast (vol (Λ M)) (n - 1), ← Real.rpow_neg hVimg.le, Nat.cast_sub hn]
          push_cast; ring_nf
        rw [div_pow, h1, h2]
        field_simp [(pow_pos hVM (n - 1)).ne', (pow_pos hVimg (n - 1)).ne']
      rw [← mul_assoc, hV_simp] at hB_le
      have hOm_le : (functionalOmega p φ f_M) ^ ((n : ℝ) * (p - 1) / p) ≤
          (functionalOmega p φ (curvatureImageFn hn p φ M hM_int)) ^ ((n : ℝ) * (p - 1) / p) :=
        le_of_mul_le_mul_left hB_le (Real.rpow_pos_of_pos hVimg _)
      have hpow := Real.rpow_le_rpow
        (Real.rpow_nonneg (functionalOmega_pos hn p φ f_M).le _) hOm_le (inv_nonneg.mpr hn1_pos.le)
      rw [← Real.rpow_mul (functionalOmega_pos hn p φ f_M).le,
        ← Real.rpow_mul (functionalOmega_pos hn p φ _).le,
        show (n : ℝ) * (p - 1) / p * ((n : ℝ) - 1)⁻¹ = (n : ℝ) * (p - 1) / (p * ((n : ℝ) - 1)) by
          field_simp [hp0, hn1_pos.ne']] at hpow
      exact hpow
    have hex : ∀ j : ℕ, ∃ f_j : PosContSphere n,
        (mixedVolumeContext hn2).HasCurvatureFn (Λ^[j] K₁) f_j ∧
        (functionalOmega p φ f₁) ^ ((n : ℝ) * (p - 1) / (p * ((n : ℝ) - 1))) ≤
          (functionalOmega p φ f_j) ^ ((n : ℝ) * (p - 1) / (p * ((n : ℝ) - 1))) := by
      intro j
      induction j with
      | zero => exact ⟨f₁, hK1_spec.2.2.1, le_rfl⟩
      | succ k ih =>
        obtain ⟨f_k, hfk, hle_k⟩ := ih
        have hk := hiter1 k
        rw [Function.iterate_succ_apply']
        refine ⟨curvatureImageFn hn p φ (Λ^[k] K₁) hk.2,
          (curvatureImageEven_spec hn2 p hφ_even hk.1 hk.2).2.2.1, ?_⟩
        exact hle_k.trans (hstep_ne hk.1 hk.2 hfk)
    let v₁ : ℝ := c_p * (functionalOmega p φ f₁) ^ ((n : ℝ) * (p - 1) / (p * ((n : ℝ) - 1)))
    have hv1_pos : 0 < v₁ := mul_pos hcp_pos (Real.rpow_pos_of_pos (functionalOmega_pos hn p φ f₁) _)
    refine ⟨min (vol K) v₁, lt_min (vol_pos_of_hasOriginInInterior hK_int) hv1_pos, fun i => ⟨?_, hv_upper i⟩⟩
    cases i with
    | zero => simp
    | succ k =>
      rw [Function.iterate_succ_apply]
      obtain ⟨f_k, hfk, hOm_ge⟩ := hex k
      have hk := hiter1 k
      have hVk : 0 < vol (Λ^[k] K₁) := vol_pos_of_hasOriginInInterior hk.2
      have hBk : functionalB p φ (Λ^[k] K₁) f_k ≤ C := hBle hk.2 f_k hfk
      simp only [functionalB, hp0, ↓reduceIte] at hBk
      have hmul := mul_le_mul_of_nonneg_left hBk (Real.rpow_nonneg hVk.le ((n : ℝ) - 1))
      have hcancel : (vol (Λ^[k] K₁)) ^ ((n : ℝ) - 1) * (vol (Λ^[k] K₁)) ^ (1 - (n : ℝ)) = 1 := by
        rw [← Real.rpow_add hVk]; ring_nf; exact Real.rpow_zero _
      have hOm_le_CV : (functionalOmega p φ f_k) ^ ((n : ℝ) * (p - 1) / p) ≤
          C * (vol (Λ^[k] K₁)) ^ ((n : ℝ) - 1) := by
        calc (functionalOmega p φ f_k) ^ ((n : ℝ) * (p - 1) / p)
            = ((vol (Λ^[k] K₁)) ^ ((n : ℝ) - 1) * (vol (Λ^[k] K₁)) ^ (1 - (n : ℝ))) *
                (functionalOmega p φ f_k) ^ ((n : ℝ) * (p - 1) / p) := by rw [hcancel, one_mul]
          _ = (vol (Λ^[k] K₁)) ^ ((n : ℝ) - 1) *
                ((vol (Λ^[k] K₁)) ^ (1 - (n : ℝ)) * (functionalOmega p φ f_k) ^ ((n : ℝ) * (p - 1) / p)) := by ring
          _ ≤ (vol (Λ^[k] K₁)) ^ ((n : ℝ) - 1) * C := hmul
          _ = C * (vol (Λ^[k] K₁)) ^ ((n : ℝ) - 1) := by ring
      have hpow := Real.rpow_le_rpow
        (Real.rpow_nonneg (functionalOmega_pos hn p φ f_k).le _) hOm_le_CV (inv_nonneg.mpr hn1_pos.le)
      rw [← Real.rpow_mul (functionalOmega_pos hn p φ f_k).le,
        show (n : ℝ) * (p - 1) / p * ((n : ℝ) - 1)⁻¹ = (n : ℝ) * (p - 1) / (p * ((n : ℝ) - 1)) by
          field_simp [hp0, hn1_pos.ne'],
        Real.mul_rpow hCpos.le (Real.rpow_nonneg hVk.le _),
        ← Real.rpow_mul hVk.le, mul_inv_cancel₀ hn1_pos.ne', Real.rpow_one] at hpow
      have hlow : c_p * (functionalOmega p φ f_k) ^ ((n : ℝ) * (p - 1) / (p * ((n : ℝ) - 1))) ≤
          vol (Λ^[k] K₁) := by
        have hm := mul_le_mul_of_nonneg_left hpow hcp_pos.le
        have hCc : c_p * C ^ ((n : ℝ) - 1)⁻¹ = 1 := by
          simp only [c_p]; rw [← Real.rpow_add hCpos, neg_add_cancel, Real.rpow_zero]
        calc c_p * (functionalOmega p φ f_k) ^ ((n : ℝ) * (p - 1) / (p * ((n : ℝ) - 1)))
            ≤ c_p * (C ^ ((n : ℝ) - 1)⁻¹ * vol (Λ^[k] K₁)) := hm
          _ = (c_p * C ^ ((n : ℝ) - 1)⁻¹) * vol (Λ^[k] K₁) := by ring
          _ = vol (Λ^[k] K₁) := by rw [hCc, one_mul]
      exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left hOm_ge hcp_pos.le).trans hlow)

/-! ### Unconditional Theorem 1.1, Part (1) — Origin-symmetric even case -/

/-- **Unconditional Theorem 1.1 (1), origin-symmetric even case**:
if `n ≥ 2`, `-n < p < 1`, `φ ∈ C_e⁺(𝕊ⁿ⁻¹)`, and `K ∈ 𝒦_e ∩ 𝒦_o`, then a subsequence of
`{(Λ_p^φ)^i K}_i` converges in Hausdorff distance to a convex body `L ∈ 𝒦_e ∩ 𝒦_o` solving
`φ h_L^{1-p} f_L = c` (`c > 0`). -/
theorem ivaki_theorem_1_1_part1_even {n : ℕ} (hn2 : 2 ≤ n)
    {p : ℝ} (hp_lo : -(n : ℝ) < p) (hp_hi : p < 1)
    {φ : PosContSphere n} (hφ_even : φ.IsEven)
    {K : ConvexBody (E n)} (hK_sym : IsOriginSymmetric K) (hK_int : HasOriginInInterior K) :
    ∃ (ψ : ℕ → ℕ) (L : ConvexBody (E n)) (f_L : PosContSphere n) (c : ℝ),
      StrictMono ψ ∧
      IsOriginSymmetric L ∧
      HasOriginInInterior L ∧
      0 < c ∧
      Tendsto (fun j => (curvatureImageEven hn2 p hφ_even)^[ψ j] K) atTop (𝓝 L) ∧
      curvatureImageEven hn2 p hφ_even L = L ∧
      (mixedVolumeContext hn2).HasCurvatureFn L f_L ∧
      ∀ u : Sphere n, φ u * (supportOnSphere L u) ^ (1 - p) * f_L u = c := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2; linarith
  let Λ := curvatureImageEven hn2 p hφ_even
  have hiter := iterate_curvatureImageEven_spec hn2 p hφ_even hK_sym hK_int
  have hA_mono : Monotone (fun i => functionalA p φ (Λ^[i] K)) := by
    refine monotone_nat_of_le_succ fun i => ?_
    rw [Function.iterate_succ_apply']
    have h := functionalA_step_even hn2 hp_hi hφ_even (hiter i).1 (hiter i).2
    exact h.1.trans h.2
  obtain ⟨v₀, hv₀_pos, hv_bnds⟩ :=
    uniform_volume_bounds_even hn2 hp_lo hp_hi hφ_even hK_sym hK_int
  obtain ⟨a, b, ha, hab, hbounds⟩ :=
    ivaki2016_c0_estimate_even hn2 hp_lo hp_hi hφ_even hv₀_pos
      (vol_pos_of_hasOriginInInterior hK_int) (functionalA_pos hn p φ hK_int)
      (fun i => (hiter i).1) (fun i => (hiter i).2) hv_bnds
      (fun i => by simpa using hA_mono (Nat.zero_le i))
  -- Convergence of `𝒜_p^φ(Λ^i K)` and consecutive volume ratio `V(Λ^{i+1} K) / V(Λ^i K) → 1`.
  let aSeq : ℕ → ℝ := fun i => functionalA p φ (Λ^[i] K)
  let vSeq : ℕ → ℝ := fun i => vol (Λ^[i] K)
  have ha_bdd : BddAbove (Set.range aSeq) := by
    let U : ℝ := if p = 0 then vol K * a ^ (-(n : ℝ))
      else vol K * a ^ (-(n : ℝ)) * (invIntegral φ) ^ (-(n : ℝ) / p)
    refine ⟨U, ?_⟩
    rintro _ ⟨i, rfl⟩
    have hle := functionalA_le_of_supportOnSphere_ge hn p φ ha (fun u => (hbounds i u).1)
    have hVi : vol (Λ^[i] K) ≤ vol K := (hv_bnds i).2
    dsimp only [aSeq, U] at hle ⊢
    split_ifs at hle ⊢ with hp0
    · exact hle.trans (mul_le_mul_of_nonneg_right hVi (Real.rpow_nonneg ha.le _))
    · have hfac : 0 ≤ a ^ (-(n : ℝ)) * (invIntegral φ) ^ (-(n : ℝ) / p) :=
        mul_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg (invIntegral_pos hn φ).le _)
      have h1 : vol (Λ^[i] K) * a ^ (-(n : ℝ)) * (invIntegral φ) ^ (-(n : ℝ) / p) =
          vol (Λ^[i] K) * (a ^ (-(n : ℝ)) * (invIntegral φ) ^ (-(n : ℝ) / p)) := by ring
      have h2 : vol K * a ^ (-(n : ℝ)) * (invIntegral φ) ^ (-(n : ℝ) / p) =
          vol K * (a ^ (-(n : ℝ)) * (invIntegral φ) ^ (-(n : ℝ) / p)) := by ring
      rw [h1] at hle; rw [h2]
      exact hle.trans (mul_le_mul_of_nonneg_right hVi hfac)
  have hA_lim : Tendsto aSeq atTop (𝓝 (⨆ i, aSeq i)) := tendsto_atTop_ciSup hA_mono ha_bdd
  have hA_pos : 0 < ⨆ i, aSeq i :=
    (functionalA_pos hn p φ hK_int).trans_le (le_ciSup ha_bdd 0)
  have hratio_pow : Tendsto (fun i => (vSeq (i + 1) / vSeq i) ^ (n - 1)) atTop (𝓝 1) := by
    have hshift : Tendsto (fun i => aSeq (i + 1)) atTop (𝓝 (⨆ i, aSeq i)) :=
      hA_lim.comp (tendsto_add_atTop_nat 1)
    have hquot : Tendsto (fun i => aSeq i / aSeq (i + 1)) atTop (𝓝 1) := by
      have hdiv := hA_lim.div hshift hA_pos.ne'
      rw [div_self hA_pos.ne'] at hdiv; exact hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hquot tendsto_const_nhds (fun i => ?_) (fun i => ?_)
    · have hlem := (functionalA_step_even hn2 hp_hi hφ_even (hiter i).1 (hiter i).2).1
      change functionalA p φ (Λ^[i] K) ≤
        (vol (Λ (Λ^[i] K)) / vol (Λ^[i] K)) ^ (n - 1) * functionalA p φ (Λ (Λ^[i] K)) at hlem
      rw [show Λ (Λ^[i] K) = Λ^[i + 1] K from (Function.iterate_succ_apply' Λ i K).symm] at hlem
      exact (div_le_iff₀ (functionalA_pos hn p φ (hiter (i + 1)).2)).mpr hlem
    · have hVi : 0 < vSeq i := vol_pos_of_hasOriginInInterior (hiter i).2
      have hle : vSeq (i + 1) ≤ vSeq i := by
        dsimp only [vSeq]; rw [Function.iterate_succ_apply']
        exact vol_curvatureImageEven_le hn2 p hφ_even (hiter i).1 (hiter i).2
      exact pow_le_one₀ (div_nonneg (vol_nonneg _) hVi.le) ((div_le_one hVi).mpr hle)
  have hratio : Tendsto (fun i => vSeq (i + 1) / vSeq i) atTop (𝓝 1) := by
    have hcont : ContinuousAt (fun t : ℝ => t ^ (1 / ((n : ℝ) - 1))) 1 :=
      Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero)
    have ht := hcont.tendsto.comp hratio_pow
    rw [Real.one_rpow] at ht
    refine ht.congr fun i => ?_
    have hnonneg : 0 ≤ vSeq (i + 1) / vSeq i :=
      div_nonneg (vol_nonneg _) (vol_pos_of_hasOriginInInterior (hiter i).2).le
    dsimp only [Function.comp_def]
    rw [← Real.rpow_natCast (vSeq (i + 1) / vSeq i) (n - 1), ← Real.rpow_mul hnonneg,
      Nat.cast_sub hn]
    push_cast
    rw [mul_one_div_cancel hn1_pos.ne', Real.rpow_one]
  -- Extract a Hausdorff convergent subsequence via Blaschke selection.
  obtain ⟨ψ, L, hψ_mono, hLbounds, hlim⟩ := blaschke_selection ha hab hbounds
  have hL_int : HasOriginInInterior L :=
    hasOriginInInterior_of_pos_lower_bound ha fun u => (hLbounds u).1
  have hL_sym : IsOriginSymmetric L :=
    isOriginSymmetric_of_tendsto (fun j => (hiter (ψ j)).1) hlim
  have hL_spec := curvatureImageEven_spec hn2 p hφ_even hL_sym hL_int
  have hlim_succ : Tendsto (fun j => Λ^[ψ j + 1] K) atTop (𝓝 (Λ L)) := by
    have heq : (fun j => Λ^[ψ j + 1] K) = fun j => Λ (Λ^[ψ j] K) := by
      funext j; exact Function.iterate_succ_apply' Λ (ψ j) K
    rw [heq]
    exact curvatureImageEven_continuous hn2 hp_hi.ne hφ_even
      (fun j => (hiter (ψ j)).1) (fun j => (hiter (ψ j)).2) hL_int hlim
  have hVL : Tendsto (fun j => vol (Λ^[ψ j] K)) atTop (𝓝 (vol L)) :=
    tendsto_vol_of_tendsto hL_int hlim
  have hVLimg : Tendsto (fun j => vol (Λ^[ψ j + 1] K)) atTop (𝓝 (vol (Λ L))) :=
    tendsto_vol_of_tendsto hL_spec.2.1 hlim_succ
  have hratio_sub : Tendsto (fun j => vSeq (ψ j + 1) / vSeq (ψ j)) atTop (𝓝 1) :=
    hratio.comp hψ_mono.tendsto_atTop
  have hVL_eq_img : vol (Λ L) = vol L := by
    have hprod : Tendsto (fun j => (vSeq (ψ j + 1) / vSeq (ψ j)) * vSeq (ψ j))
        atTop (𝓝 (1 * vol L)) := hratio_sub.mul hVL
    have hEqSeq : (fun j => (vSeq (ψ j + 1) / vSeq (ψ j)) * vSeq (ψ j)) =
        fun j => vol (Λ^[ψ j + 1] K) := by
      funext j
      exact div_mul_cancel₀ _ (vol_pos_of_hasOriginInInterior (hiter (ψ j)).2).ne'
    rw [hEqSeq, one_mul] at hprod
    exact tendsto_nhds_unique hVLimg hprod
  have hfix : Λ L = L :=
    (vol_curvatureImageEven_eq_iff hn2 hp_hi.ne hφ_even hL_sym hL_int).mp hVL_eq_img
  let f_L : PosContSphere n := curvatureImageFn hn p φ L hL_int
  let c : ℝ := vol L / ((1 / (n : ℝ)) * lpSupportIntegral p φ L)
  have hcpos : 0 < c :=
    div_pos (vol_pos_of_hasOriginInInterior hL_int)
      (mul_pos (div_pos one_pos (Nat.cast_pos.mpr hn)) (lpSupportIntegral_pos hn p φ hL_int))
  refine ⟨ψ, L, f_L, c, hψ_mono, hL_sym, hL_int, hcpos, hlim, hfix, hfix ▸ hL_spec.2.2.1, fun u => ?_⟩
  have hu : 0 < supportOnSphere L u := supportOnSphere_pos_of_hasOriginInInterior hL_int u
  have hpow : (supportOnSphere L u) ^ (1 - p) * (supportOnSphere L u) ^ (p - 1) = 1 := by
    rw [← Real.rpow_add hu, show (1 - p) + (p - 1) = 0 by ring, Real.rpow_zero]
  simp only [f_L, curvatureImageFn, c]
  have hφ0 : φ u ≠ 0 := φ.ne_zero u
  calc φ u * (supportOnSphere L u) ^ (1 - p) *
          (vol L / (1 / (n : ℝ) * lpSupportIntegral p φ L) * ((supportOnSphere L u) ^ (p - 1) / φ u))
      = vol L / (1 / (n : ℝ) * lpSupportIntegral p φ L) *
          ((supportOnSphere L u) ^ (1 - p) * (supportOnSphere L u) ^ (p - 1)) * (φ u / φ u) := by ring
    _ = vol L / (1 / (n : ℝ) * lpSupportIntegral p φ L) := by
        rw [hpow, div_self hφ0, mul_one, mul_one]

/-! ### Unconditional Theorem 1.1, Part (1) — Non-even case (`-n < p ≤ -n + 1`) -/

/-- **Unconditional Theorem 1.1 (1), non-even case**:
if `n ≥ 2`, `-n < p ≤ -n + 1`, `φ ∈ C⁺(𝕊ⁿ⁻¹)`, and `K ∈ 𝒦_o` satisfies Assumption 3.1 (2), then a subsequence
of `{(Λ_p^φ)^i K}_i` converges in Hausdorff distance to a convex body `L ∈ 𝒦_o` solving
`φ h_L^{1-p} f_L = c` (`c > 0`). -/
theorem ivaki_theorem_1_1_part1_non_even {n : ℕ} (hn2 : 2 ≤ n)
    {p : ℝ} (hp_lo : -(n : ℝ) < p) (hp_hi : p ≤ -(n : ℝ) + 1)
    {φ : PosContSphere n}
    {K : ConvexBody (E n)} (hK_int : HasOriginInInterior K)
    (hc : SatisfiesCentroidCond p φ K) :
    ∃ (ψ : ℕ → ℕ) (L : ConvexBody (E n)) (f_L : PosContSphere n) (c : ℝ),
      StrictMono ψ ∧
      HasOriginInInterior L ∧
      0 < c ∧
      Tendsto (fun j => (curvatureImageOp_non_even hn2 hp_hi φ).op^[ψ j] K) atTop (𝓝 L) ∧
      (curvatureImageOp_non_even hn2 hp_hi φ).op L = L ∧
      (mixedVolumeContext hn2).HasCurvatureFn L f_L ∧
      ∀ u : Sphere n, φ u * (supportOnSphere L u) ^ (1 - p) * f_L u = c := by
  have hp0 : p ≠ 0 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2; linarith
  have hBound : if p = 0 then BlaschkeSantaloIneq n else AGNTheorem92 n p := by
    simp only [hp0, ↓reduceIte]
    exact agn_theorem_9_2 hn2 hp_lo.le hp0
  exact theorem_1_1_part1_non_even hn2 (mixedVolumeContext hn2) hp_lo hp_hi
    (curvatureImageOp_non_even hn2 hp_hi φ) hBound
    (curvatureImage_continuous_non_even hn2 hp_hi φ) hK_int hc
    (ivaki2016_c0_estimate_non_even hn2 hp_lo hp_hi φ hK_int hc)

/-! ### Unconditional Theorem 1.1, Part (2) — Full-Sequence Convergence to a Ball -/

/-- **Unconditional Theorem 1.1 (2)**:
if `n ≥ 2`, `-n < p < 1`, `φ ≡ 1`, and `K ∈ 𝒦_o` satisfies `∫ u h_K(u)^{p-1} dσ = 0`, then the
**full sequence** `{Λ_p^i K}_i` converges in Hausdorff distance to a unique origin-centered ball
`r₀ • B`. -/
theorem ivaki_theorem_1_1_part2 {n : ℕ} (hn2 : 2 ≤ n)
    {p : ℝ} (hp_lo : -(n : ℝ) < p) (hp_hi : p < 1)
    {K : ConvexBody (E n)} (hK_int : HasOriginInInterior K)
    (hc : SatisfiesCentroidCond p (PosContSphere.one n) K) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      Tendsto (fun i => (curvatureImageOp_isotropic hn2 hp_hi).op^[i] K)
        atTop (𝓝 (r₀ • unitBall n)) := by
  have hBound : if p = 0 then BlaschkeSantaloIneq n else AGNTheorem92 n p := by
    by_cases hp0 : p = 0
    · subst hp0; simpa using blaschke_santalo hn2
    · simp only [hp0, ↓reduceIte]; exact agn_theorem_9_2 hn2 hp_lo.le hp0
  exact theorem_1_1_part2 hn2 (mixedVolumeContext hn2) hp_lo hp_hi
    (curvatureImageOp_isotropic hn2 hp_hi) hBound
    (curvatureImage_continuous_isotropic hn2 hp_hi)
    (bcd_ball_uniqueness hn2 hp_lo hp_hi) hK_int hc
    (ivaki2016_c0_estimate_isotropic hn2 hp_lo hp_hi hK_int hc)

/-! ### Unconditional Theorem 1.1, Part (3) — Full-Sequence Affine Convergence to a Ball -/

/-- **Unconditional Theorem 1.1 (3)**:
if `n ≥ 2` and `K ∈ 𝒦_o` has its Santaló point at the origin, then there exist
volume-preserving linear maps `ℓ_i ∈ SL(n)` and `r₀ > 0` such that the **full sequence**
`{ℓ_i Λ^i K}_i` converges in Hausdorff distance to `r₀ • B`. -/
theorem ivaki_theorem_1_1_part3 {n : ℕ} (hn2 : 2 ≤ n)
    {K : ConvexBody (E n)} (hK : HasOriginInInterior K)
    (hc : SatisfiesCentroidCond (-(n : ℝ)) (PosContSphere.one n) K) :
    ∃ (ℓ : ℕ → (E n ≃ₗ[ℝ] E n)) (r₀ : ℝ),
      (∀ i, LinearMap.det (ℓ i : E n →ₗ[ℝ] E n) = 1) ∧
      0 < r₀ ∧
      Tendsto (fun i => linearImage (ℓ i : E n →ₗ[ℝ] E n)
          ((curvatureImageOp_non_even hn2 (p := -(n : ℝ)) (by linarith) (PosContSphere.one n)).op^[i] K))
        atTop (𝓝 (r₀ • unitBall n)) :=
  theorem_1_1_part3 hn2 (mixedVolumeContext hn2)
    (curvatureImageOp_non_even hn2 (p := -(n : ℝ)) (by linarith) (PosContSphere.one n))
    (blaschke_santalo hn2) (affineCurvatureContext hn2 (mp_fixed_point_ellipsoid hn2)) hK hc

/-- Theorem 1.1 (3) with the minimizing definition of the Santaló point on p. 5. -/
theorem ivaki_theorem_1_1_part3_of_santalo_zero {n : ℕ} (hn2 : 2 ≤ n)
    {K : ConvexBody (E n)} (hK : HasOriginInInterior K)
    (hs : ∀ x : E n, ∀ hx : x ∈ interior (K : Set (E n)),
      vol (polarBody K hK) ≤
        vol (polarBody (translate K (-x)) (hasOriginInInterior_translate_neg hx))) :
    ∃ (ℓ : ℕ → (E n ≃ₗ[ℝ] E n)) (r₀ : ℝ),
      (∀ i, LinearMap.det (ℓ i : E n →ₗ[ℝ] E n) = 1) ∧
      0 < r₀ ∧
      Tendsto (fun i => linearImage (ℓ i : E n →ₗ[ℝ] E n)
          ((curvatureImageOp_non_even hn2 (p := -(n : ℝ)) (by linarith) (PosContSphere.one n)).op^[i] K))
        atTop (𝓝 (r₀ • unitBall n)) :=
  ivaki_theorem_1_1_part3 hn2 hK ((santalo_zero_iff_centroid hn2 hK).mp hs)

/-! ### Unconditional Introduction `p = -n` Affine Estimates -/

/-- **Unconditional affine isoperimetric inequality**:
`Ω(L)^{n+1} ≤ n^{n+1} V(B)^2 V(L)^{n-1}` for every `L ∈ ℱ_o` (`2 ≤ n`). -/
theorem ivaki_affine_isoperimetric_ineq {n : ℕ} (hn2 : 2 ≤ n)
    {L : ConvexBody (E n)} (hL : HasOriginInInterior L)
    {f_L : PosContSphere n} (hfL : (mixedVolumeContext hn2).HasCurvatureFn L f_L) :
    (affineSurfaceArea f_L) ^ (n + 1) ≤
      (n : ℝ) ^ (n + 1) * (vol (unitBall n)) ^ 2 * (vol L) ^ (n - 1) :=
  affine_isoperimetric_ineq hn2 (mixedVolumeContext hn2) (blaschke_santalo hn2) hL hfL

/-- **Unconditional monotonicity of affine surface area**: `Ω(K) ≤ Ω(Λ K)`. -/
theorem ivaki_affineSurfaceArea_le_image {n : ℕ} (hn2 : 2 ≤ n)
    {K : ConvexBody (E n)} (hK : HasOriginInInterior K)
    (hc : SatisfiesCentroidCond (-(n : ℝ)) (PosContSphere.one n) K)
    {f_K : PosContSphere n} (hfK : (mixedVolumeContext hn2).HasCurvatureFn K f_K) :
    affineSurfaceArea f_K ≤
      affineSurfaceArea (curvatureImageFn (Nat.lt_of_lt_of_le (by decide) hn2)
        (-(n : ℝ)) (PosContSphere.one n) K hK) :=
  affineSurfaceArea_le_image hn2 (mixedVolumeContext hn2)
    (curvatureImageOp_non_even hn2 (p := -(n : ℝ)) (by linarith) (PosContSphere.one n))
    hK hc hfK

/-- **Unconditional volume-product monotonicity along `Λ^i K`**. -/
theorem ivaki_volume_product_iterate_step {n : ℕ} (hn2 : 2 ≤ n)
    {K : ConvexBody (E n)} (hK : HasOriginInInterior K)
    (hc : SatisfiesCentroidCond (-(n : ℝ)) (PosContSphere.one n) K) (i : ℕ) :
    let Λ := curvatureImageOp_non_even hn2 (p := -(n : ℝ)) (by linarith) (PosContSphere.one n)
    let hi := (iterate_hasOriginInInterior Λ hK hc i).1
    let hi1 := (iterate_hasOriginInInterior Λ hK hc (i + 1)).1
    vol (Λ.op^[i] K) * vol (polarBody (Λ.op^[i] K) hi) ≤
      (vol (Λ.op^[i + 1] K) / vol (Λ.op^[i] K)) ^ (n - 1) *
        (vol (Λ.op^[i + 1] K) * vol (polarBody (Λ.op^[i + 1] K) hi1)) :=
  volume_product_iterate_step hn2 (mixedVolumeContext hn2)
    (curvatureImageOp_non_even hn2 (p := -(n : ℝ)) (by linarith) (PosContSphere.one n))
    hK hc i

/-- **Unconditional inductive volume bounds along `Λ^i K`** for `K ∈ ℱ_o`. -/
theorem ivaki_affine_iterate_volume_bounds {n : ℕ} (hn2 : 2 ≤ n)
    {K : ConvexBody (E n)} (hK : HasOriginInInterior K)
    (hc : SatisfiesCentroidCond (-(n : ℝ)) (PosContSphere.one n) K)
    {f_K : PosContSphere n} (hfK : (mixedVolumeContext hn2).HasCurvatureFn K f_K) (i : ℕ) :
    let Λ := curvatureImageOp_non_even hn2 (p := -(n : ℝ)) (by linarith) (PosContSphere.one n)
    ((affineSurfaceArea f_K) ^ (n + 1) / ((n : ℝ) ^ (n + 1) * (vol (unitBall n)) ^ 2)) ^
        (1 / ((n : ℝ) - 1)) ≤ vol (Λ.op^[i] K) ∧
    vol (Λ.op^[i] K) ≤ vol K :=
  affine_iterate_volume_bounds hn2 (mixedVolumeContext hn2)
    (curvatureImageOp_non_even hn2 (p := -(n : ℝ)) (by linarith) (PosContSphere.one n))
    (blaschke_santalo hn2) hK hc hfK i

end

end CurvatureImageIterations
