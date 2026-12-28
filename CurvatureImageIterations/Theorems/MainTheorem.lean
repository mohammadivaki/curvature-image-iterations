import CurvatureImageIterations.Operators.CurvatureImage
import CurvatureImageIterations.ConvexGeometry.EntropyPoint

/-!
# Proof of Theorem 1.1 (Section 4: Passing to a Limit)

This module formalizes Section 4 and proves all three parts of **Theorem 1.1** of
Mohammad N. Ivaki's *Iterations of curvature images* (Mathematika 66 (2020), 640–648):

* `tendsto_functionalA_and_vol_ratio`: monotone convergence of `𝒜_p^φ((Λ_p^φ)^i K)` and
  convergence of consecutive volume ratios `V((Λ_p^φ)^{i+1} K) / V((Λ_p^φ)^i K) → 1`
  (lines 256–261).
* `subseq_limit_is_fixed_point`: any Hausdorff subsequential limit `L ∈ 𝒦_o` of `(Λ_p^φ)^i K`
  is a fixed point `Λ_p^φ L = L` solving `φ h_L^{1-p} f_L = const` (lines 262–274).
* `theorem_1_1_part1_even` and `theorem_1_1_part1_non_even`: **Theorem 1.1 (1)** (both the
  even origin-symmetric case `-n < p < 1` and the general case `-n < p ≤ -n + 1`).
* `theorem_1_1_part2`: **Theorem 1.1 (2)** — full-sequence Hausdorff convergence of `Λ_p^i K`
  to a unique origin-centered ball for `-n < p < 1` and `φ ≡ 1` (via [BCD]).
* `ellipsoid_minimalPosition_is_ball`: Mathlib-native proof that an origin-centered ellipsoid
  in minimal surface area position is an origin-centered ball (using an explicit `SL(n)`
  normalization + coordinate reflection when `det A < 0`).
* `tendsto_vol_ratio_of_volume_product`: the volume-product argument on p. 9 for `p = -n`.
* `theorem_1_1_part3`: **Theorem 1.1 (3)** — existence of `ℓ_i ∈ SL(n)` such that the full
  sequence `ℓ_i Λ^i K` converges in Hausdorff distance to an origin-centered ball (`p = -n`).
-/

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal
open Set Metric Filter MeasureTheory

namespace CurvatureImageIterations

noncomputable section

/-! ### External analytic / geometric inputs cited in Section 4 -/

/-- [Ivaki2016, Theorem 7.4]: given the monotonicity of `𝒜_p^φ` and uniform positive volume bounds
from Lemma 3.5, the iterates `(Λ_p^φ)^i K` satisfy uniform `C⁰` support-function bounds
`0 < a ≤ h_{(Λ_p^φ)^i K} ≤ b` (Eq. (4.1)). -/
def Ivaki2016C0Estimate {n : ℕ} {hn : 0 < n} {ctx : MixedVolumeContext n}
    {p : ℝ} {φ : PosContSphere n} (Λ : CurvatureImageOp hn ctx p φ)
    (K : ConvexBody (E n)) : Prop :=
  Monotone (fun i => functionalA p φ (Λ.op^[i] K)) →
  (∃ v₀ > 0, ∀ i : ℕ, v₀ ≤ vol (Λ.op^[i] K) ∧ vol (Λ.op^[i] K) ≤ vol K) →
  ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
    ∀ i (u : Sphere n), a ≤ supportOnSphere (Λ.op^[i] K) u ∧ supportOnSphere (Λ.op^[i] K) u ≤ b

/-- [Ivaki2016, Theorem 7.6]: Hausdorff continuity of `Λ_p^φ` on sequences in `𝒦_o` satisfying (3.2). -/
def CurvatureImageContinuous {n : ℕ} {hn : 0 < n} {ctx : MixedVolumeContext n}
    {p : ℝ} {φ : PosContSphere n} (Λ : CurvatureImageOp hn ctx p φ) : Prop :=
  ∀ {M : ℕ → ConvexBody (E n)} {L : ConvexBody (E n)},
    (∀ j, HasOriginInInterior (M j) ∧ SatisfiesCentroidCond p φ (M j)) →
    HasOriginInInterior L →
    Tendsto M atTop (𝓝 L) →
    Tendsto (fun j => Λ.op (M j)) atTop (𝓝 (Λ.op L))

/-- [BCD] (Brendle–Choi–Daskalopoulos, Acta Math. 2017): for `-n < p < 1`, every solution
`L ∈ ℱ_o` of `h_L^{1-p} f_L = c > 0` satisfying the centroid condition is an origin-centered ball. -/
def BCDBallUniqueness {n : ℕ} (ctx : MixedVolumeContext n) (p : ℝ) : Prop :=
  ∀ (L : ConvexBody (E n)) (f_L : PosContSphere n) (c : ℝ),
    HasOriginInInterior L →
    SatisfiesCentroidCond p (PosContSphere.one n) L →
    ctx.HasCurvatureFn L f_L →
    0 < c →
    (∀ u : Sphere n, (supportOnSphere L u) ^ (1 - p) * f_L u = c) →
    ∃ r : ℝ, 0 < r ∧ L = r • unitBall n

/-! ### Monotone convergence of `𝒜_p^φ`, volume convergence, and consecutive ratio → 1 -/

/-- Under a uniform lower support-function bound `a ≤ h_{(Λ_p^φ)^i K}`, the monotone sequence
`𝒜_p^φ((Λ_p^φ)^i K)` converges to a positive limit, the nonincreasing volume sequence
`V((Λ_p^φ)^i K)` converges to a positive limit `v_∞`, and `V((Λ_p^φ)^{i+1} K) / V((Λ_p^φ)^i K) → 1`. -/
theorem tendsto_functionalA_and_vol_ratio {n : ℕ} (hn2 : 2 ≤ n) (ctx : MixedVolumeContext n)
    {p : ℝ} (hp : p < 1) {φ : PosContSphere n}
    (Λ : CurvatureImageOp (Nat.lt_of_lt_of_le (by decide) hn2) ctx p φ)
    {K : ConvexBody (E n)} (hK : HasOriginInInterior K) (hc : SatisfiesCentroidCond p φ K)
    {a : ℝ} (ha : 0 < a)
    (hlow : ∀ i (u : Sphere n), a ≤ supportOnSphere (Λ.op^[i] K) u) :
    (∃ A > 0, Tendsto (fun i => functionalA p φ (Λ.op^[i] K)) atTop (𝓝 A)) ∧
    (∃ v_inf > 0, Tendsto (fun i => vol (Λ.op^[i] K)) atTop (𝓝 v_inf)) ∧
    Tendsto (fun i => vol (Λ.op^[i + 1] K) / vol (Λ.op^[i] K)) atTop (𝓝 1) := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2; linarith
  -- 1. Convergence of `a_i = 𝒜_p^φ((Λ_p^φ)^i K)` to `A > 0`.
  let aSeq : ℕ → ℝ := fun i => functionalA p φ (Λ.op^[i] K)
  have ha_mono : Monotone aSeq := functionalA_iterate_monotone hn2 ctx hp Λ hK hc
  have ha_bdd : BddAbove (Set.range aSeq) := by
    let U : ℝ := if p = 0 then vol K * a ^ (-(n : ℝ))
      else vol K * a ^ (-(n : ℝ)) * (invIntegral φ) ^ (-(n : ℝ) / p)
    refine ⟨U, ?_⟩
    rintro _ ⟨i, rfl⟩
    have hle := functionalA_le_of_supportOnSphere_ge hn p φ ha (hlow i)
    have hVi : vol (Λ.op^[i] K) ≤ vol K := vol_iterate_le_initial hn2 ctx Λ hK hc i
    dsimp only [aSeq, U] at hle ⊢
    split_ifs at hle ⊢ with hp0
    · exact hle.trans (mul_le_mul_of_nonneg_right hVi (Real.rpow_nonneg ha.le _))
    · have hfac : 0 ≤ a ^ (-(n : ℝ)) * (invIntegral φ) ^ (-(n : ℝ) / p) :=
        mul_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg (invIntegral_pos hn φ).le _)
      have h1 : vol (Λ.op^[i] K) * a ^ (-(n : ℝ)) * (invIntegral φ) ^ (-(n : ℝ) / p) =
          vol (Λ.op^[i] K) * (a ^ (-(n : ℝ)) * (invIntegral φ) ^ (-(n : ℝ) / p)) := by ring
      have h2 : vol K * a ^ (-(n : ℝ)) * (invIntegral φ) ^ (-(n : ℝ) / p) =
          vol K * (a ^ (-(n : ℝ)) * (invIntegral φ) ^ (-(n : ℝ) / p)) := by ring
      rw [h1] at hle; rw [h2]
      exact hle.trans (mul_le_mul_of_nonneg_right hVi hfac)
  have hA_lim : Tendsto aSeq atTop (𝓝 (⨆ i, aSeq i)) := tendsto_atTop_ciSup ha_mono ha_bdd
  have hA_pos : 0 < ⨆ i, aSeq i :=
    (functionalA_pos hn p φ hK).trans_le (le_ciSup ha_bdd 0)
  -- 2. Convergence of `v_i = V((Λ_p^φ)^i K)` to `v_inf > 0`.
  let vSeq : ℕ → ℝ := fun i => vol (Λ.op^[i] K)
  have hv_anti : Antitone vSeq := vol_iterate_antitone hn2 ctx Λ hK hc
  have hv_low : ∀ i, a ^ n * vol (unitBall n) ≤ vSeq i := by
    intro i
    have hsub : a • unitBall n ≤ Λ.op^[i] K := by
      rw [le_iff_supportOnSphere_le]
      intro u; rw [supportOnSphere_smul_body _ ha.le, supportOnSphere_unitBall, mul_one]
      exact hlow i u
    simpa [vSeq, vol_smul_of_nonneg ha.le] using vol_mono hsub
  have hv_bdd : BddBelow (Set.range vSeq) := ⟨a ^ n * vol (unitBall n), by
    rintro _ ⟨i, rfl⟩; exact hv_low i⟩
  have hv_lim : Tendsto vSeq atTop (𝓝 (⨅ i, vSeq i)) := tendsto_atTop_ciInf hv_anti hv_bdd
  have hv_pos : 0 < ⨅ i, vSeq i :=
    (mul_pos (pow_pos ha n) (vol_unitBall_pos n)).trans_le (le_ciInf hv_low)
  -- 3. Squeeze `(v_{i+1} / v_i)^{n-1} → 1` using `a_i / a_{i+1} → 1` (just as in lines 258–261).
  have hratio_pow : Tendsto (fun i => (vSeq (i + 1) / vSeq i) ^ (n - 1)) atTop (𝓝 1) := by
    have hshift : Tendsto (fun i => aSeq (i + 1)) atTop (𝓝 (⨆ i, aSeq i)) :=
      hA_lim.comp (tendsto_add_atTop_nat 1)
    have hquot : Tendsto (fun i => aSeq i / aSeq (i + 1)) atTop (𝓝 1) := by
      have hdiv := hA_lim.div hshift hA_pos.ne'
      rw [div_self hA_pos.ne'] at hdiv
      exact hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hquot tendsto_const_nhds (fun i => ?_) (fun i => ?_)
    · have hi := iterate_hasOriginInInterior Λ hK hc i
      have hi1 := iterate_hasOriginInInterior Λ hK hc (i + 1)
      have hlem := (lemma_3_3_part1 hn2 ctx hp Λ hi.1 hi.2).1
      rw [show Λ.op (Λ.op^[i] K) = Λ.op^[i + 1] K from (Function.iterate_succ_apply' Λ.op i K).symm] at hlem
      exact (div_le_iff₀ (functionalA_pos hn p φ hi1.1)).mpr hlem
    · have hi := iterate_hasOriginInInterior Λ hK hc i
      have hVi : 0 < vSeq i := vol_pos_of_hasOriginInInterior hi.1
      have hle : vSeq (i + 1) ≤ vSeq i := hv_anti (Nat.le_succ i)
      exact pow_le_one₀ (div_nonneg (vol_nonneg _) hVi.le) ((div_le_one hVi).mpr hle)
  have hratio : Tendsto (fun i => vSeq (i + 1) / vSeq i) atTop (𝓝 1) := by
    have hcont : ContinuousAt (fun t : ℝ => t ^ (1 / ((n : ℝ) - 1))) 1 :=
      Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero)
    have ht := hcont.tendsto.comp hratio_pow
    rw [Real.one_rpow] at ht
    refine ht.congr fun i => ?_
    have hi := iterate_hasOriginInInterior Λ hK hc i
    have hnonneg : 0 ≤ vSeq (i + 1) / vSeq i :=
      div_nonneg (vol_nonneg _) (vol_pos_of_hasOriginInInterior hi.1).le
    dsimp only [Function.comp_def]
    rw [← Real.rpow_natCast (vSeq (i + 1) / vSeq i) (n - 1), ← Real.rpow_mul hnonneg,
      Nat.cast_sub hn]
    push_cast
    rw [mul_one_div_cancel hn1_pos.ne', Real.rpow_one]
  exact ⟨⟨⨆ i, aSeq i, hA_pos, hA_lim⟩, ⟨⨅ i, vSeq i, hv_pos, hv_lim⟩, hratio⟩

/-- Every Hausdorff subsequential limit `L ∈ 𝒦_o` of `(Λ_p^φ)^i K` is a fixed point `Λ_p^φ L = L`
and solves the `L_p` Minkowski problem `φ h_L^{1-p} f_L = const` (lines 262–274). -/
theorem subseq_limit_is_fixed_point {n : ℕ} (hn2 : 2 ≤ n) (ctx : MixedVolumeContext n)
    {p : ℝ} (hp : p < 1) {φ : PosContSphere n}
    (Λ : CurvatureImageOp (Nat.lt_of_lt_of_le (by decide) hn2) ctx p φ)
    (hCont : CurvatureImageContinuous Λ)
    {K : ConvexBody (E n)} (hK : HasOriginInInterior K) (hc : SatisfiesCentroidCond p φ K)
    (hratio : Tendsto (fun i => vol (Λ.op^[i + 1] K) / vol (Λ.op^[i] K)) atTop (𝓝 1))
    {ψ : ℕ → ℕ} (hψ_mono : StrictMono ψ) {L : ConvexBody (E n)}
    (hL : HasOriginInInterior L)
    (hlim : Tendsto (fun j => Λ.op^[ψ j] K) atTop (𝓝 L)) :
    SatisfiesCentroidCond p φ L ∧
    Λ.op L = L ∧
    ∃ f_L : PosContSphere n, ∃ c > 0,
      ctx.HasCurvatureFn L f_L ∧
      ∀ u : Sphere n, φ u * (supportOnSphere L u) ^ (1 - p) * f_L u = c := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hcent_seq : ∀ j, SatisfiesCentroidCond p φ (Λ.op^[ψ j] K) :=
    fun j => (iterate_hasOriginInInterior Λ hK hc (ψ j)).2
  have hL_cent : SatisfiesCentroidCond p φ L :=
    satisfiesCentroidCond_of_tendsto p φ.continuous φ.pos hL hlim hcent_seq
  have hlim_succ : Tendsto (fun j => Λ.op^[ψ j + 1] K) atTop (𝓝 (Λ.op L)) := by
    have heq : (fun j => Λ.op^[ψ j + 1] K) = fun j => Λ.op (Λ.op^[ψ j] K) := by
      funext j; exact Function.iterate_succ_apply' Λ.op (ψ j) K
    rw [heq]
    exact hCont (fun j => iterate_hasOriginInInterior Λ hK hc (ψ j)) hL hlim
  have hVL : Tendsto (fun j => vol (Λ.op^[ψ j] K)) atTop (𝓝 (vol L)) :=
    tendsto_vol_of_tendsto hL hlim
  have hVLimg : Tendsto (fun j => vol (Λ.op^[ψ j + 1] K)) atTop (𝓝 (vol (Λ.op L))) :=
    tendsto_vol_of_tendsto (Λ.op_hasOriginInInterior hL hL_cent) hlim_succ
  have hratio_sub : Tendsto (fun j => vol (Λ.op^[ψ j + 1] K) / vol (Λ.op^[ψ j] K)) atTop (𝓝 1) :=
    hratio.comp hψ_mono.tendsto_atTop
  have hVL_eq_img : vol (Λ.op L) = vol L := by
    have hprod : Tendsto (fun j => (vol (Λ.op^[ψ j + 1] K) / vol (Λ.op^[ψ j] K)) * vol (Λ.op^[ψ j] K))
        atTop (𝓝 (1 * vol L)) := hratio_sub.mul hVL
    have hEqSeq : (fun j => (vol (Λ.op^[ψ j + 1] K) / vol (Λ.op^[ψ j] K)) * vol (Λ.op^[ψ j] K)) =
        fun j => vol (Λ.op^[ψ j + 1] K) := by
      funext j
      have hvpos : 0 < vol (Λ.op^[ψ j] K) :=
        vol_pos_of_hasOriginInInterior (iterate_hasOriginInInterior Λ hK hc (ψ j)).1
      exact div_mul_cancel₀ _ hvpos.ne'
    rw [hEqSeq, one_mul] at hprod
    exact tendsto_nhds_unique hVLimg hprod
  have hfix : Λ.op L = L :=
    (vol_curvatureImage_eq_iff hn2 ctx hp.ne Λ hL hL_cent).mp hVL_eq_img
  exact ⟨hL_cent, hfix, fixed_point_solves_lp_minkowski hn ctx Λ hL hL_cent hfix⟩

/-! ### Theorem 1.1, Part (1) -/

/-- **Theorem 1.1 (1), origin-symmetric even case**:
if `n ≥ 2`, `-n < p < 1`, `φ ∈ C_e⁺(𝕊ⁿ⁻¹)`, and `K ∈ 𝒦_e ∩ 𝒦_o`, then a subsequence of
`{(Λ_p^φ)^i K}_i` converges in the Hausdorff distance to a convex body `L ∈ 𝒦_e ∩ 𝒦_o` solving
`φ h_L^{1-p} f_L = const`. -/
theorem theorem_1_1_part1_even {n : ℕ} (hn2 : 2 ≤ n) (ctx : MixedVolumeContext n)
    {p : ℝ} (hp_lo : -(n : ℝ) < p) (hp_hi : p < 1)
    {φ : PosContSphere n} (hφ_even : φ.IsEven)
    (Λ : CurvatureImageOp (Nat.lt_of_lt_of_le (by decide) hn2) ctx p φ)
    (hBound : if p = 0 then BlaschkeSantaloIneq n else AGNTheorem92 n p)
    (hCont : CurvatureImageContinuous Λ)
    {K : ConvexBody (E n)} (hK_sym : IsOriginSymmetric K) (hK_int : HasOriginInInterior K)
    (hC0 : Ivaki2016C0Estimate Λ K) :
    ∃ (ψ : ℕ → ℕ) (L : ConvexBody (E n)) (f_L : PosContSphere n) (c : ℝ),
      StrictMono ψ ∧
      IsOriginSymmetric L ∧
      HasOriginInInterior L ∧
      0 < c ∧
      Tendsto (fun j => Λ.op^[ψ j] K) atTop (𝓝 L) ∧
      Λ.op L = L ∧
      ctx.HasCurvatureFn L f_L ∧
      ∀ u : Sphere n, φ u * (supportOnSphere L u) ^ (1 - p) * f_L u = c := by
  have _ := hp_lo
  have hc : SatisfiesCentroidCond p φ K := satisfiesCentroidCond_of_even_symmetric p hφ_even hK_sym
  obtain ⟨a, b, ha, hab, hbounds⟩ :=
    hC0 (functionalA_iterate_monotone hn2 ctx hp_hi Λ hK_int hc)
      (uniform_volume_bounds_general hn2 ctx hp_hi Λ hBound hK_int hc)
  have ⟨_, _, hratio⟩ := tendsto_functionalA_and_vol_ratio hn2 ctx hp_hi Λ hK_int hc ha
    fun i u => (hbounds i u).1
  obtain ⟨ψ, L, hψ_mono, hLbounds, hlim⟩ := blaschke_selection ha hab hbounds
  have hL_int : HasOriginInInterior L :=
    hasOriginInInterior_of_pos_lower_bound ha fun u => (hLbounds u).1
  have hL_sym : IsOriginSymmetric L :=
    isOriginSymmetric_of_tendsto
      (fun j => (iterate_isOriginSymmetric Λ hφ_even hK_sym hK_int (ψ j)).1) hlim
  obtain ⟨_, hfix, f_L, c, hcpos, hfL, hsol⟩ :=
    subseq_limit_is_fixed_point hn2 ctx hp_hi Λ hCont hK_int hc hratio hψ_mono hL_int hlim
  exact ⟨ψ, L, f_L, c, hψ_mono, hL_sym, hL_int, hcpos, hlim, hfix, hfL, hsol⟩

/-- **Theorem 1.1 (1), non-even case (`-n < p ≤ -n + 1`)**:
if `n ≥ 2`, `-n < p ≤ -n + 1`, `φ ∈ C⁺(𝕊ⁿ⁻¹)`, and `K ∈ 𝒦_o` satisfies (3.2), then a subsequence
of `{(Λ_p^φ)^i K}_i` converges in the Hausdorff distance to a convex body `L ∈ 𝒦_o` solving
`φ h_L^{1-p} f_L = const`. -/
theorem theorem_1_1_part1_non_even {n : ℕ} (hn2 : 2 ≤ n) (ctx : MixedVolumeContext n)
    {p : ℝ} (hp_lo : -(n : ℝ) < p) (hp_hi : p ≤ -(n : ℝ) + 1)
    {φ : PosContSphere n}
    (Λ : CurvatureImageOp (Nat.lt_of_lt_of_le (by decide) hn2) ctx p φ)
    (hBound : if p = 0 then BlaschkeSantaloIneq n else AGNTheorem92 n p)
    (hCont : CurvatureImageContinuous Λ)
    {K : ConvexBody (E n)} (hK_int : HasOriginInInterior K)
    (hc : SatisfiesCentroidCond p φ K)
    (hC0 : Ivaki2016C0Estimate Λ K) :
    ∃ (ψ : ℕ → ℕ) (L : ConvexBody (E n)) (f_L : PosContSphere n) (c : ℝ),
      StrictMono ψ ∧
      HasOriginInInterior L ∧
      0 < c ∧
      Tendsto (fun j => Λ.op^[ψ j] K) atTop (𝓝 L) ∧
      Λ.op L = L ∧
      ctx.HasCurvatureFn L f_L ∧
      ∀ u : Sphere n, φ u * (supportOnSphere L u) ^ (1 - p) * f_L u = c := by
  have _ := hp_lo
  have hp_lt1 : p < 1 := by
    have hn2' : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2
    linarith
  obtain ⟨a, b, ha, hab, hbounds⟩ :=
    hC0 (functionalA_iterate_monotone hn2 ctx hp_lt1 Λ hK_int hc)
      (uniform_volume_bounds_general hn2 ctx hp_lt1 Λ hBound hK_int hc)
  have ⟨_, _, hratio⟩ := tendsto_functionalA_and_vol_ratio hn2 ctx hp_lt1 Λ hK_int hc ha
    fun i u => (hbounds i u).1
  obtain ⟨ψ, L, hψ_mono, hLbounds, hlim⟩ := blaschke_selection ha hab hbounds
  have hL_int : HasOriginInInterior L :=
    hasOriginInInterior_of_pos_lower_bound ha fun u => (hLbounds u).1
  obtain ⟨_, hfix, f_L, c, hcpos, hfL, hsol⟩ :=
    subseq_limit_is_fixed_point hn2 ctx hp_lt1 Λ hCont hK_int hc hratio hψ_mono hL_int hlim
  exact ⟨ψ, L, f_L, c, hψ_mono, hL_int, hcpos, hlim, hfix, hfL, hsol⟩

/-! ### Theorem 1.1, Part (2) -/

/-- **Theorem 1.1 (2)**: if `n ≥ 2`, `-n < p < 1`, `φ ≡ 1`, and `K ∈ 𝒦_o` satisfies
`∫ u h_K(u)^{p-1} dσ = 0`, then the **full sequence** `{Λ_p^i K}_i` converges in the Hausdorff
distance to a unique origin-centered ball `r₀ • B`. -/
theorem theorem_1_1_part2 {n : ℕ} (hn2 : 2 ≤ n) (ctx : MixedVolumeContext n)
    {p : ℝ} (hp_lo : -(n : ℝ) < p) (hp_hi : p < 1)
    (Λ : CurvatureImageOp (Nat.lt_of_lt_of_le (by decide) hn2) ctx p (PosContSphere.one n))
    (hBound : if p = 0 then BlaschkeSantaloIneq n else AGNTheorem92 n p)
    (hCont : CurvatureImageContinuous Λ)
    (hBCD : BCDBallUniqueness ctx p)
    {K : ConvexBody (E n)} (hK_int : HasOriginInInterior K)
    (hc : SatisfiesCentroidCond p (PosContSphere.one n) K)
    (hC0 : Ivaki2016C0Estimate Λ K) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ Tendsto (fun i => Λ.op^[i] K) atTop (𝓝 (r₀ • unitBall n)) := by
  have _ := hp_lo
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨a, b, ha, hab, hbounds⟩ :=
    hC0 (functionalA_iterate_monotone hn2 ctx hp_hi Λ hK_int hc)
      (uniform_volume_bounds_general hn2 ctx hp_hi Λ hBound hK_int hc)
  obtain ⟨_, ⟨v_inf, hv_pos, hv_lim⟩, hratio⟩ :=
    tendsto_functionalA_and_vol_ratio hn2 ctx hp_hi Λ hK_int hc ha fun i u => (hbounds i u).1
  have hVB : 0 < vol (unitBall n) := vol_unitBall_pos n
  let r₀ : ℝ := (v_inf / vol (unitBall n)) ^ (1 / (n : ℝ))
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos (div_pos hv_pos hVB) _
  have hr₀_vol : vol (r₀ • unitBall n) = v_inf := by
    rw [vol_smul_of_nonneg hr₀_pos.le, ← Real.rpow_natCast r₀ n]
    simp only [r₀]
    rw [← Real.rpow_mul (div_nonneg hv_pos.le hVB.le), one_div_mul_cancel hn0.ne',
      Real.rpow_one, div_mul_cancel₀ v_inf hVB.ne']
  refine ⟨r₀, hr₀_pos, tendsto_of_subseq_tendsto_eq fun φ hφ_mono => ?_⟩
  -- Apply Blaschke selection to the subsequence `j ↦ Λ.op^[φ j] K`.
  obtain ⟨ψ, L, hψ_mono, hLbounds, hlim⟩ :=
    blaschke_selection ha hab (K := fun j => Λ.op^[φ j] K) (fun j u => hbounds (φ j) u)
  have hL_int : HasOriginInInterior L :=
    hasOriginInInterior_of_pos_lower_bound ha fun u => (hLbounds u).1
  have hcomp_mono : StrictMono (φ ∘ ψ) := hφ_mono.comp hψ_mono
  obtain ⟨hL_cent, _, f_L, c, hcpos, hfL, hsol⟩ :=
    subseq_limit_is_fixed_point hn2 ctx hp_hi Λ hCont hK_int hc hratio hcomp_mono hL_int hlim
  have hsol1 : ∀ u : Sphere n, (supportOnSphere L u) ^ (1 - p) * f_L u = c := fun u => by
    simpa [PosContSphere.one_apply] using hsol u
  obtain ⟨r, hrpos, hL_ball⟩ := hBCD L f_L c hL_int hL_cent hfL hcpos hsol1
  -- Show `r = r₀` by comparing volumes via `v_inf`.
  have hvol_L : vol L = v_inf :=
    tendsto_nhds_unique (tendsto_vol_of_tendsto hL_int hlim)
      (hv_lim.comp hcomp_mono.tendsto_atTop)
  have hr_eq : r = r₀ := by
    have h1 : r ^ n * vol (unitBall n) = r₀ ^ n * vol (unitBall n) := by
      have hL1 : vol L = r ^ n * vol (unitBall n) := by
        rw [hL_ball, vol_smul_of_nonneg hrpos.le]
      have hL2 : vol (r₀ • unitBall n) = r₀ ^ n * vol (unitBall n) :=
        vol_smul_of_nonneg hr₀_pos.le (unitBall n)
      linarith
    have h2 : r ^ n = r₀ ^ n := mul_right_cancel₀ hVB.ne' h1
    exact le_antisymm
      (le_of_pow_le_pow_left₀ hn.ne' hr₀_pos.le h2.le)
      (le_of_pow_le_pow_left₀ hn.ne' hrpos.le h2.ge)
  rw [hL_ball, hr_eq] at hlim
  exact ⟨ψ, hψ_mono, hlim⟩

/-! ### Theorem 1.1, Part (3): `p = -n` with `SL(n)` minimal-position normalizations -/

/-- A convex body `M` is in minimal surface area position with respect to `S` if
`S(M) ≤ S(T(M))` for every volume-preserving linear transformation `T ∈ SL(n)`. -/
def IsMinimalPosition {n : ℕ} (S : ConvexBody (E n) → ℝ) (M : ConvexBody (E n)) : Prop :=
  ∀ T : E n ≃ₗ[ℝ] E n, LinearMap.det (T : E n →ₗ[ℝ] E n) = 1 →
    S M ≤ S (linearImage (T : E n →ₗ[ℝ] E n) M)

/-- Minimal surface area position is preserved under Hausdorff limits in `𝒦_o`. -/
theorem isMinimalPosition_of_tendsto {n : ℕ} {S : ConvexBody (E n) → ℝ}
    (hS_cont : ∀ {M : ℕ → ConvexBody (E n)} {L : ConvexBody (E n)},
      HasOriginInInterior L → Tendsto M atTop (𝓝 L) → Tendsto (fun j => S (M j)) atTop (𝓝 (S L)))
    {M : ℕ → ConvexBody (E n)} {L : ConvexBody (E n)}
    (hL : HasOriginInInterior L)
    (hmin : ∀ j, IsMinimalPosition S (M j))
    (hlim : Tendsto M atTop (𝓝 L)) :
    IsMinimalPosition S L := by
  intro T hTdet
  have hT_lim : Tendsto (fun j => linearImage (T : E n →ₗ[ℝ] E n) (M j)) atTop
      (𝓝 (linearImage (T : E n →ₗ[ℝ] E n) L)) :=
    ((continuous_linearImage (T : E n →ₗ[ℝ] E n)).tendsto L).comp hlim
  have hTL_int : HasOriginInInterior (linearImage (T : E n →ₗ[ℝ] E n) L) :=
    hasOriginInInterior_linearImage hL
  exact le_of_tendsto_of_tendsto (hS_cont hL hlim) (hS_cont hTL_int hT_lim)
    (Eventually.of_forall fun j => hmin j T hTdet)

/-- Reflection across the first coordinate hyperplane in `ℝⁿ` (`n > 0`): an orthogonal
involution with determinant `-1` preserving `unitBall n`. -/
def firstCoordReflection {n : ℕ} (hn : 0 < n) : E n ≃ₗ[ℝ] E n :=
  let i0 : Fin n := ⟨0, hn⟩
  let f : E n →ₗ[ℝ] E n :=
    { toFun := fun x => WithLp.toLp 2 (fun i => if i = i0 then -x i else x i)
      map_add' := fun x y => by
        ext i; by_cases h : i = i0 <;> simp [h]; ring
      map_smul' := fun c x => by
        ext i; by_cases h : i = i0 <;> simp [h] }
  LinearEquiv.ofInvolutive f (fun x => by
    ext i; by_cases h : i = i0 <;> simp [f, h])

theorem firstCoordReflection_unitBall {n : ℕ} (hn : 0 < n) :
    linearImage (firstCoordReflection hn : E n →ₗ[ℝ] E n) (unitBall n) = unitBall n := by
  have hnorm : ∀ x : E n, ‖firstCoordReflection hn x‖ = ‖x‖ := by
    intro x
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖if i = ⟨0, hn⟩ then -x i else x i‖ ^ 2 = ‖x i‖ ^ 2
    by_cases h : i = ⟨0, hn⟩ <;> simp [h]
  ext y
  change y ∈ (firstCoordReflection hn) '' Metric.closedBall (0 : E n) 1 ↔
    y ∈ Metric.closedBall (0 : E n) 1
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    rwa [hnorm x]
  · intro hy
    refine ⟨firstCoordReflection hn y, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢
      rwa [hnorm y]
    · ext i
      change (if i = ⟨0, hn⟩ then -(if i = ⟨0, hn⟩ then -y i else y i)
        else (if i = ⟨0, hn⟩ then -y i else y i)) = y i
      by_cases h : i = ⟨0, hn⟩ <;> simp [h]

theorem firstCoordReflection_det {n : ℕ} (hn : 0 < n) :
    LinearMap.det (firstCoordReflection hn : E n →ₗ[ℝ] E n) = -1 := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  let i0 : Fin n := ⟨0, hn⟩
  have hdiag : LinearMap.toMatrix b b (firstCoordReflection hn : E n →ₗ[ℝ] E n) =
      Matrix.diagonal (fun i : Fin n => if i = i0 then (-1 : ℝ) else 1) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    simp only [b, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
    change (if i = i0 then -(EuclideanSpace.single j (1 : ℝ) : E n) i
      else (EuclideanSpace.single j (1 : ℝ) : E n) i) =
      if i = j then (if i = i0 then (-1 : ℝ) else 1) else 0
    by_cases hij : i = j
    · subst hij; by_cases hi : i = i0 <;> simp [hi]
    · by_cases hi : i = i0
      · subst hi; simp [hij]
      · simp [hi, hij]
  rw [hdiag, Matrix.det_diagonal]
  have hprod : ∏ i : Fin n, (if i = i0 then (-1 : ℝ) else 1) = -1 := by
    rw [Finset.prod_ite_eq' Finset.univ i0 (fun _ => (-1 : ℝ))]
    simp
  exact hprod

/-- An origin-centered ellipsoid `E = A(B)` (`A ∈ GL(n)`) that is in minimal surface area position
must be an origin-centered ball `r • B` (proved natively from the isoperimetric equality case). -/
theorem ellipsoid_minimalPosition_is_ball {n : ℕ} (hn : 0 < n)
    {S : ConvexBody (E n) → ℝ}
    (hisop : ∀ {M : ConvexBody (E n)} {r : ℝ}, 0 < r → HasOriginInInterior M →
      vol M = vol (r • unitBall n) → S M ≤ S (r • unitBall n) →
      ∃ x₀ : E n, M = translate (r • unitBall n) x₀)
    {A : E n ≃ₗ[ℝ] E n}
    (hmin : IsMinimalPosition S (linearImage (A : E n →ₗ[ℝ] E n) (unitBall n))) :
    ∃ r : ℝ, 0 < r ∧ linearImage (A : E n →ₗ[ℝ] E n) (unitBall n) = r • unitBall n := by
  let E_body := linearImage (A : E n →ₗ[ℝ] E n) (unitBall n)
  have hdet_ne : LinearMap.det (A : E n →ₗ[ℝ] E n) ≠ 0 := by
    intro h0
    have hcomp : LinearMap.det ((A : E n →ₗ[ℝ] E n).comp (A.symm : E n →ₗ[ℝ] E n)) = 1 := by
      have : (A : E n →ₗ[ℝ] E n).comp (A.symm : E n →ₗ[ℝ] E n) = LinearMap.id := by ext x; simp
      rw [this, LinearMap.det_id]
    rw [LinearMap.det_comp, h0, zero_mul] at hcomp
    exact zero_ne_one hcomp
  have habs_pos : 0 < |LinearMap.det (A : E n →ₗ[ℝ] E n)| := abs_pos.mpr hdet_ne
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let r : ℝ := |LinearMap.det (A : E n →ₗ[ℝ] E n)| ^ (1 / (n : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos habs_pos _
  have hr_pow : r ^ n = |LinearMap.det (A : E n →ₗ[ℝ] E n)| := by
    rw [← Real.rpow_natCast r n]
    simp only [r]
    rw [← Real.rpow_mul habs_pos.le, one_div_mul_cancel hn0.ne', Real.rpow_one]
  -- Construct `T ∈ SL(n)` mapping `E_body = A(B)` onto `r • B`.
  let R : E n ≃ₗ[ℝ] E n :=
    if 0 < LinearMap.det (A : E n →ₗ[ℝ] E n) then LinearEquiv.refl ℝ (E n)
    else firstCoordReflection hn
  have hR_det : LinearMap.det (R : E n →ₗ[ℝ] E n) =
      if 0 < LinearMap.det (A : E n →ₗ[ℝ] E n) then 1 else -1 := by
    dsimp only [R]
    split_ifs
    · exact LinearMap.det_id
    · exact firstCoordReflection_det hn
  have hR_ball : linearImage (R : E n →ₗ[ℝ] E n) (unitBall n) = unitBall n := by
    dsimp only [R]
    split_ifs
    · exact linearImage_id (unitBall n)
    · exact firstCoordReflection_unitBall hn
  let scaleEquiv : E n ≃ₗ[ℝ] E n :=
    LinearEquiv.ofLinearMap (r • LinearMap.id) (r⁻¹ • LinearMap.id)
      (by ext x; simp [smul_smul, mul_inv_cancel₀ hr_pos.ne'])
      (by ext x; simp [smul_smul, inv_mul_cancel₀ hr_pos.ne'])
  let T : E n ≃ₗ[ℝ] E n := A.symm.trans (R.trans scaleEquiv)
  have hT_det : LinearMap.det (T : E n →ₗ[ℝ] E n) = 1 := by
    change LinearMap.det ((scaleEquiv : E n →ₗ[ℝ] E n).comp
      ((R : E n →ₗ[ℝ] E n).comp (A.symm : E n →ₗ[ℝ] E n))) = 1
    rw [LinearMap.det_comp, LinearMap.det_comp]
    have hscale_det : LinearMap.det (scaleEquiv : E n →ₗ[ℝ] E n) = r ^ n := by
      change LinearMap.det (r • (LinearMap.id : E n →ₗ[ℝ] E n)) = r ^ n
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
    have hAinv_det : LinearMap.det (A.symm : E n →ₗ[ℝ] E n) =
        (LinearMap.det (A : E n →ₗ[ℝ] E n))⁻¹ := by
      have hcomp : LinearMap.det ((A : E n →ₗ[ℝ] E n).comp (A.symm : E n →ₗ[ℝ] E n)) = 1 := by
        have : (A : E n →ₗ[ℝ] E n).comp (A.symm : E n →ₗ[ℝ] E n) = LinearMap.id := by
          ext x; simp
        rw [this, LinearMap.det_id]
      rw [LinearMap.det_comp] at hcomp
      exact eq_inv_of_mul_eq_one_right hcomp
    rw [hscale_det, hr_pow, hR_det, hAinv_det]
    split_ifs with hpos
    · rw [abs_of_pos hpos, one_mul, mul_inv_cancel₀ hpos.ne']
    · have hneg : LinearMap.det (A : E n →ₗ[ℝ] E n) < 0 := lt_of_le_of_ne (not_lt.mp hpos) hdet_ne
      rw [abs_of_neg hneg]; field_simp [hdet_ne]
  have hTE : linearImage (T : E n →ₗ[ℝ] E n) E_body = r • unitBall n := by
    have h1 : linearImage (A.symm : E n →ₗ[ℝ] E n) E_body = unitBall n := by
      dsimp only [E_body]
      rw [← linearImage_comp]
      have : (A.symm : E n →ₗ[ℝ] E n).comp (A : E n →ₗ[ℝ] E n) = LinearMap.id := by
        ext x; simp
      rw [this, linearImage_id]
    have h2 : linearImage (T : E n →ₗ[ℝ] E n) E_body =
        linearImage (scaleEquiv : E n →ₗ[ℝ] E n)
          (linearImage (R : E n →ₗ[ℝ] E n) (linearImage (A.symm : E n →ₗ[ℝ] E n) E_body)) := by
      ext y; simp [T, linearImage, Set.image_image]
    rw [h2, h1, hR_ball]
    ext y
    change y ∈ (fun x : E n => r • x) '' (unitBall n : Set (E n)) ↔
      y ∈ r • (unitBall n : Set (E n))
    simp [Set.mem_smul_set]
  have hS_le : S E_body ≤ S (r • unitBall n) := by
    rw [← hTE]; exact hmin T hT_det
  have hV_eq : vol E_body = vol (r • unitBall n) := by
    rw [vol_linearImage, vol_smul_of_nonneg hr_pos.le, hr_pow]
  have hE_int : HasOriginInInterior E_body :=
    hasOriginInInterior_linearImage (hasOriginInInterior_unitBall n)
  obtain ⟨x₀, hx₀⟩ := hisop hr_pos hE_int hV_eq hS_le
  -- Since `E_body = A(B)` is origin-symmetric, the center `x₀` of the ball must be `0`.
  have hE_sym : IsOriginSymmetric E_body := by
    rintro y ⟨x, hx, rfl⟩
    exact ⟨-x, isOriginSymmetric_unitBall n x hx, map_neg A x⟩
  have hx0_zero : x₀ = 0 := by
    by_contra hx0
    have hx0_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx0
    let u₀ : Sphere n := ⟨‖x₀‖⁻¹ • x₀, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hx0_pos), inv_mul_cancel₀ hx0_pos.ne']⟩
    have hsym_eq := supportFn_neg_of_symmetric hE_sym u₀.1
    rw [hx₀, supportFn_translate, supportFn_translate, inner_neg_right,
      supportFn_smul_body _ hr_pos.le, supportFn_smul_body _ hr_pos.le,
      supportFn_unitBall, supportFn_unitBall, norm_neg] at hsym_eq
    have hinner : ⟪x₀, u₀.1⟫ = ‖x₀‖ := by
      simp only [u₀, real_inner_smul_right, real_inner_self_eq_norm_sq, sq]
      field_simp [hx0_pos.ne']
    linarith
  rw [hx0_zero, translate_zero] at hx₀
  exact ⟨r, hr_pos, hx₀⟩

/-- Classical affine convex-geometry inputs for **Theorem 1.1 (3)** (`p = -n, φ ≡ 1`):
Petty's minimal surface area position [Petty61], `SL(n)`-equivariance of `Λ` [Lutwak90, (7.12)],
continuity of `Λ` and surface area, isoperimetric equality case, and Marini–De Philippis [MP]. -/
structure AffineCurvatureContext {n : ℕ} (hn2 : 2 ≤ n) (ctx : MixedVolumeContext n)
    (Λ : CurvatureImageOp (Nat.lt_of_lt_of_le (by decide) hn2) ctx (-(n : ℝ)) (PosContSphere.one n)) where
  /-- Surface area functional `S(M)` on `ConvexBody (E n)`. -/
  surfaceArea : ConvexBody (E n) → ℝ
  /-- Surface area is continuous in the Hausdorff metric on `𝒦_o`. -/
  surfaceArea_cont : ∀ {M : ℕ → ConvexBody (E n)} {L : ConvexBody (E n)},
    HasOriginInInterior L → Tendsto M atTop (𝓝 L) →
    Tendsto (fun j => surfaceArea (M j)) atTop (𝓝 (surfaceArea L))
  /-- Isoperimetric equality case: a body with the same volume and no larger surface area
  than a ball `r • B` is a translate of `r • B`. -/
  isoperimetric_ball_of_eq : ∀ {M : ConvexBody (E n)} {r : ℝ},
    0 < r → HasOriginInInterior M →
    vol M = vol (r • unitBall n) → surfaceArea M ≤ surfaceArea (r • unitBall n) →
    ∃ x₀ : E n, M = translate (r • unitBall n) x₀
  /-- [Petty61] / [Thompson, Thm. 5.5.14]: every `M ∈ 𝒦_o` has a minimal surface area position
  `ℓ M` with `ℓ ∈ SL(n)`. -/
  exists_minimalPosition : ∀ M : ConvexBody (E n), HasOriginInInterior M →
    ∃ ℓ : E n ≃ₗ[ℝ] E n, LinearMap.det (ℓ : E n →ₗ[ℝ] E n) = 1 ∧
      IsMinimalPosition surfaceArea (linearImage (ℓ : E n →ₗ[ℝ] E n) M)
  /-- Uniform `C⁰` bounds for a sequence of minimal-position bodies with Santaló point at `0`
  and uniform positive volume bounds (yielding precompactness via `blaschke_selection`). -/
  minimalPosition_C0_bounds : ∀ {M : ℕ → ConvexBody (E n)} {v₀ V₀ : ℝ},
    0 < v₀ →
    (∀ i, HasOriginInInterior (M i)) →
    (∀ i, SatisfiesCentroidCond (-(n : ℝ)) (PosContSphere.one n) (M i)) →
    (∀ i, IsMinimalPosition surfaceArea (M i)) →
    (∀ i, v₀ ≤ vol (M i) ∧ vol (M i) ≤ V₀) →
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      ∀ i (u : Sphere n), a ≤ supportOnSphere (M i) u ∧ supportOnSphere (M i) u ≤ b
  /-- `SL(n)`-equivariance of the Santaló point (`s(ℓ M) = ℓ s(M)`): if `s(M) = 0`, then `s(ℓ M) = 0`. -/
  santalo_sl_invariant : ∀ {M : ConvexBody (E n)} {ℓ : E n ≃ₗ[ℝ] E n},
    HasOriginInInterior M → LinearMap.det (ℓ : E n →ₗ[ℝ] E n) = 1 →
    SatisfiesCentroidCond (-(n : ℝ)) (PosContSphere.one n) M →
    SatisfiesCentroidCond (-(n : ℝ)) (PosContSphere.one n) (linearImage (ℓ : E n →ₗ[ℝ] E n) M)
  /-- [Lutwak90, (7.12)]: `SL(n)`-equivariance of the curvature image operator `Λ(ℓ M) = ℓ (Λ M)`. -/
  affine_equivariance : ∀ {M : ConvexBody (E n)} {ℓ : E n ≃ₗ[ℝ] E n},
    HasOriginInInterior M → LinearMap.det (ℓ : E n →ₗ[ℝ] E n) = 1 →
    SatisfiesCentroidCond (-(n : ℝ)) (PosContSphere.one n) M →
    Λ.op (linearImage (ℓ : E n →ₗ[ℝ] E n) M) = linearImage (ℓ : E n →ₗ[ℝ] E n) (Λ.op M)
  /-- Hausdorff continuity of `Λ` on bodies in `𝒦_o` with Santaló point at `0`. -/
  cont_op : CurvatureImageContinuous Λ
  /-- [MP] (Marini–De Philippis, 2014): the only fixed points `Λ L = L` with Santaló point at `0`
  are origin-centered ellipsoids `A(B)` (`A ∈ GL(n)`). -/
  mp_fixed_point_ellipsoid : ∀ {L : ConvexBody (E n)},
    HasOriginInInterior L →
    SatisfiesCentroidCond (-(n : ℝ)) (PosContSphere.one n) L →
    Λ.op L = L →
    ∃ A : E n ≃ₗ[ℝ] E n, L = linearImage (A : E n →ₗ[ℝ] E n) (unitBall n)

/-- The Blaschke–Santaló bound at the origin when the Santaló point is zero. -/
theorem volume_product_le_of_santalo_zero {n : ℕ} (hn2 : 2 ≤ n)
    (hBS : BlaschkeSantaloIneq n) {K : ConvexBody (E n)} (hK : HasOriginInInterior K)
    (hc : SatisfiesCentroidCond (-(n : ℝ)) (PosContSphere.one n) K) :
    vol K * vol (polarBody K hK) ≤ vol (unitBall n) ^ 2 := by
  obtain ⟨s, hs, hbound⟩ := hBS K hK
  have hmin := (santalo_zero_iff_centroid hn2 hK).mpr hc s hs
  exact (mul_le_mul_of_nonneg_left hmin (vol_nonneg K)).trans hbound

/-- The volume products `Pᵢ = V(Λⁱ K) V((Λⁱ K)°)` increase to a positive finite limit.
Since `Pᵢ / Pᵢ₊₁ ≤ V(Λⁱ⁺¹ K) / V(Λⁱ K) ≤ 1`, the volume ratios tend to one. -/
theorem tendsto_vol_ratio_of_volume_product {n : ℕ} (hn2 : 2 ≤ n) (ctx : MixedVolumeContext n)
    (Λ : CurvatureImageOp (Nat.lt_of_lt_of_le (by decide) hn2) ctx (-(n : ℝ)) (PosContSphere.one n))
    (hBS : BlaschkeSantaloIneq n) {K : ConvexBody (E n)} (hK : HasOriginInInterior K)
    (hc : SatisfiesCentroidCond (-(n : ℝ)) (PosContSphere.one n) K) :
    Tendsto (fun i => vol (Λ.op^[i + 1] K) / vol (Λ.op^[i] K)) atTop (𝓝 1) := by
  let V : ℕ → ℝ := fun i => vol (Λ.op^[i] K)
  let P : ℕ → ℝ := fun i =>
    V i * vol (polarBody (Λ.op^[i] K) (iterate_hasOriginInInterior Λ hK hc i).1)
  have hV : ∀ i, 0 < V i := fun i =>
    vol_pos_of_hasOriginInInterior (iterate_hasOriginInInterior Λ hK hc i).1
  have hP : ∀ i, 0 < P i := fun i =>
    mul_pos (hV i) (vol_pos_of_hasOriginInInterior
      (hasOriginInInterior_polarBody (iterate_hasOriginInInterior Λ hK hc i).1))
  have hr : ∀ i, V (i + 1) / V i ≤ 1 := fun i =>
    (div_le_one (hV i)).mpr (vol_iterate_antitone hn2 ctx Λ hK hc (Nat.le_succ i))
  have hstep : ∀ i, P i / P (i + 1) ≤ V (i + 1) / V i := by
    intro i
    have hr₀ := (div_pos (hV (i + 1)) (hV i)).le
    calc
      P i / P (i + 1) ≤ (V (i + 1) / V i) ^ (n - 1) :=
        (div_le_iff₀ (hP (i + 1))).mpr (volume_product_iterate_step hn2 ctx Λ hK hc i)
      _ ≤ V (i + 1) / V i := by
        simpa only [pow_one] using pow_le_pow_of_le_one hr₀ (hr i) (show 1 ≤ n - 1 by omega)
  have hmono : Monotone P := monotone_nat_of_le_succ fun i =>
    (div_le_one (hP (i + 1))).mp ((hstep i).trans (hr i))
  have hbdd : BddAbove (Set.range P) := by
    refine ⟨vol (unitBall n) ^ 2, ?_⟩
    rintro _ ⟨i, rfl⟩
    have hi := iterate_hasOriginInInterior Λ hK hc i
    exact volume_product_le_of_santalo_zero hn2 hBS hi.1 hi.2
  have hlim := tendsto_atTop_ciSup hmono hbdd
  have hpos : 0 < ⨆ i, P i := (hP 0).trans_le (le_ciSup hbdd 0)
  have hquot := hlim.div (hlim.comp (tendsto_add_atTop_nat 1)) hpos.ne'
  rw [div_self hpos.ne'] at hquot
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hquot tendsto_const_nhds hstep hr

/-- **Theorem 1.1 (3)** (`p = -n, φ ≡ 1`): if `n ≥ 2` and `K ∈ 𝒦_o` has its Santaló point at the
origin, then there exists a sequence of volume-preserving linear transformations `ℓ_i ∈ SL(n)`
and a radius `r₀ > 0` such that the **full sequence** `{ℓ_i Λ^i K}_i` converges in the Hausdorff
distance to the origin-centered ball `r₀ • B`. -/
theorem theorem_1_1_part3 {n : ℕ} (hn2 : 2 ≤ n) (ctx : MixedVolumeContext n)
    (Λ : CurvatureImageOp (Nat.lt_of_lt_of_le (by decide) hn2) ctx (-(n : ℝ)) (PosContSphere.one n))
    (hBS : BlaschkeSantaloIneq n)
    (aff : AffineCurvatureContext hn2 ctx Λ)
    {K : ConvexBody (E n)} (hK : HasOriginInInterior K)
    (hc : SatisfiesCentroidCond (-(n : ℝ)) (PosContSphere.one n) K) :
    ∃ (ℓ : ℕ → (E n ≃ₗ[ℝ] E n)) (r₀ : ℝ),
      (∀ i, LinearMap.det (ℓ i : E n →ₗ[ℝ] E n) = 1) ∧
      0 < r₀ ∧
      Tendsto (fun i => linearImage (ℓ i : E n →ₗ[ℝ] E n) (Λ.op^[i] K))
        atTop (𝓝 (r₀ • unitBall n)) := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp_lt1 : -(n : ℝ) < 1 := by linarith
  have hp_ne0 : -(n : ℝ) ≠ 0 := neg_ne_zero.mpr hn0.ne'
  -- Step 1: Uniform positive volume bounds along `Λ^i K` (from Lemma 3.5 + Blaschke–Santaló).
  have hBound : if -(n : ℝ) = 0 then BlaschkeSantaloIneq n else AGNTheorem92 n (-(n : ℝ)) := by
    simp only [hp_ne0, ↓reduceIte]
    exact agn_neg_n_of_blaschke_santalo hn hBS
  obtain ⟨v₀, hv₀_pos, hv_bounds⟩ :=
    uniform_volume_bounds_general hn2 ctx hp_lt1 Λ hBound hK hc
  -- The infimum determines the radius of the limiting ball.
  let v_inf : ℝ := ⨅ i, vol (Λ.op^[i] K)
  have hv_inf_pos : 0 < v_inf := hv₀_pos.trans_le (le_ciInf fun i => (hv_bounds i).1)
  -- Step 2: Choose `ℓ_i ∈ SL(n)` putting `Λ^i K` in minimal surface area position (Petty [1961]).
  choose ℓ hℓ_det hℓ_min using fun i =>
    aff.exists_minimalPosition (Λ.op^[i] K) (iterate_hasOriginInInterior Λ hK hc i).1
  let M : ℕ → ConvexBody (E n) := fun i => linearImage (ℓ i : E n →ₗ[ℝ] E n) (Λ.op^[i] K)
  have hM_int : ∀ i, HasOriginInInterior (M i) := fun i =>
    hasOriginInInterior_linearImage (iterate_hasOriginInInterior Λ hK hc i).1
  have hM_cent : ∀ i, SatisfiesCentroidCond (-(n : ℝ)) (PosContSphere.one n) (M i) := fun i =>
    aff.santalo_sl_invariant (iterate_hasOriginInInterior Λ hK hc i).1 (hℓ_det i)
      (iterate_hasOriginInInterior Λ hK hc i).2
  have hM_vol : ∀ i, vol (M i) = vol (Λ.op^[i] K) := fun i =>
    vol_linearImage_of_det_eq_one (hℓ_det i) (Λ.op^[i] K)
  -- Step 3: Uniform `C⁰` bounds on `M i = ℓ_i Λ^i K` (for precompactness via Blaschke selection).
  obtain ⟨a, b, ha, hab, hM_bounds⟩ :=
    aff.minimalPosition_C0_bounds hv₀_pos hM_int hM_cent hℓ_min
      (fun i => by rw [hM_vol i]; exact hv_bounds i)
  -- Step 4: Unique target ball radius `r₀ = (v_inf / V(B))^{1/n}`.
  have hVB : 0 < vol (unitBall n) := vol_unitBall_pos n
  let r₀ : ℝ := (v_inf / vol (unitBall n)) ^ (1 / (n : ℝ))
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos (div_pos hv_inf_pos hVB) _
  have hr₀_pow : r₀ ^ n = v_inf / vol (unitBall n) := by
    rw [← Real.rpow_natCast r₀ n]
    simp only [r₀]
    rw [← Real.rpow_mul (div_nonneg hv_inf_pos.le hVB.le), one_div_mul_cancel hn0.ne',
      Real.rpow_one]
  refine ⟨ℓ, r₀, hℓ_det, hr₀_pos, tendsto_of_subseq_tendsto_eq fun φ hφ_mono => ?_⟩
  -- Extract a further convergent subsequence `M (φ (ψ k)) → L`.
  obtain ⟨ψ, L, hψ_mono, hLbounds, hlim⟩ :=
    blaschke_selection ha hab (K := fun j => M (φ j)) (fun j u => hM_bounds (φ j) u)
  have hL_int : HasOriginInInterior L :=
    hasOriginInInterior_of_pos_lower_bound ha fun u => (hLbounds u).1
  have hcomp_mono : StrictMono (φ ∘ ψ) := hφ_mono.comp hψ_mono
  -- Continuity of the Santaló point gives `s(L) = lim s(Mᵢ) = 0`.
  obtain ⟨sL, hsL, _, hsL_cent⟩ :=
    exists_entropyPoint_anisotropic hn2 (p := -(n : ℝ)) (by linarith) (PosContSphere.one n) ⟨0, hL_int⟩
  have hs_lim := tendsto_entropyPoint_anisotropic hn2 (p := -(n : ℝ)) (by linarith)
    (PosContSphere.one n) ⟨0, hL_int⟩ hlim (e := fun _ => 0)
    (fun k => hM_int (φ (ψ k)))
    (fun k => by simpa only [Function.comp_apply, neg_zero, translate_zero] using hM_cent (φ (ψ k))) hsL hsL_cent
  have hs_zero : sL = 0 := tendsto_nhds_unique hs_lim tendsto_const_nhds
  have hL_cent : SatisfiesCentroidCond (-(n : ℝ)) (PosContSphere.one n) L := by
    simpa only [hs_zero, neg_zero, translate_zero] using hsL_cent
  -- Continuity + `SL(n)`-equivariance: `ℓ_{i_k} Λ^{i_k+1} K = Λ(ℓ_{i_k} Λ^{i_k} K) → Λ L`.
  have hlim_img : Tendsto (fun k => Λ.op (M (φ (ψ k)))) atTop (𝓝 (Λ.op L)) :=
    aff.cont_op (fun k => ⟨hM_int (φ (ψ k)), hM_cent (φ (ψ k))⟩) hL_int hlim
  have heq_img : ∀ k, Λ.op (M (φ (ψ k))) =
      linearImage (ℓ (φ (ψ k)) : E n →ₗ[ℝ] E n) (Λ.op^[φ (ψ k) + 1] K) := by
    intro k
    have hi := iterate_hasOriginInInterior Λ hK hc (φ (ψ k))
    rw [Function.iterate_succ_apply']
    exact aff.affine_equivariance hi.1 (hℓ_det (φ (ψ k))) hi.2
  -- Apply the volume-product estimate along the same subsequence, with the same maps ℓᵢ.
  have hratio := tendsto_vol_ratio_of_volume_product hn2 ctx Λ hBS hK hc
  have hratio_sub : Tendsto (fun k => vol (Λ.op (M (φ (ψ k)))) / vol (M (φ (ψ k))))
      atTop (𝓝 1) := by
    refine (hratio.comp hcomp_mono.tendsto_atTop).congr fun k => ?_
    rw [heq_img k, vol_linearImage_of_det_eq_one (hℓ_det (φ (ψ k))), hM_vol]
    rfl
  have hbefore := tendsto_vol_of_tendsto hL_int hlim
  have hafter := tendsto_vol_of_tendsto (Λ.op_hasOriginInInterior hL_int hL_cent) hlim_img
  have hVL_pos := vol_pos_of_hasOriginInInterior hL_int
  have hVL_eq : vol (Λ.op L) = vol L :=
    (div_eq_one_iff_eq hVL_pos.ne').mp
      (tendsto_nhds_unique (hafter.div hbefore hVL_pos.ne') hratio_sub)
  -- Equality in (3.3) gives ΛL = L. By [22], L is an ellipsoid in minimal position.
  have hfix : Λ.op L = L :=
    (vol_curvatureImage_eq_iff hn2 ctx hp_lt1.ne Λ hL_int hL_cent).mp hVL_eq
  obtain ⟨A, hLA⟩ := aff.mp_fixed_point_ellipsoid hL_int hL_cent hfix
  have hL_min : IsMinimalPosition aff.surfaceArea L :=
    isMinimalPosition_of_tendsto aff.surfaceArea_cont hL_int (fun k => hℓ_min (φ (ψ k))) hlim
  rw [hLA] at hL_min
  obtain ⟨r, hrpos, hA_ball⟩ :=
    ellipsoid_minimalPosition_is_ball hn aff.isoperimetric_ball_of_eq hL_min
  have hL_ball : L = r • unitBall n := hLA.trans hA_ball
  -- As in part (2), monotonicity of the volumes gives the same radius for every limit.
  have hv_anti : Antitone (fun i => vol (Λ.op^[i] K)) := vol_iterate_antitone hn2 ctx Λ hK hc
  have hv_bdd : BddBelow (Set.range fun i => vol (Λ.op^[i] K)) :=
    ⟨v₀, by rintro _ ⟨i, rfl⟩; exact (hv_bounds i).1⟩
  have hv_lim : Tendsto (fun i => vol (Λ.op^[i] K)) atTop (𝓝 v_inf) :=
    tendsto_atTop_ciInf hv_anti hv_bdd
  have hVL : vol L = v_inf := by
    apply tendsto_nhds_unique hbefore
    exact (hv_lim.comp hcomp_mono.tendsto_atTop).congr fun k => (hM_vol (φ (ψ k))).symm
  have hr_eq : r = r₀ := by
    have h1 : r ^ n * vol (unitBall n) = r₀ ^ n * vol (unitBall n) := by
      have hL1 : vol L = r ^ n * vol (unitBall n) := by
        rw [hL_ball, vol_smul_of_nonneg hrpos.le]
      have hR1 : r₀ ^ n * vol (unitBall n) = v_inf := by
        rw [hr₀_pow, div_mul_cancel₀ v_inf hVB.ne']
      linarith
    have h2 : r ^ n = r₀ ^ n := mul_right_cancel₀ hVB.ne' h1
    exact le_antisymm
      (le_of_pow_le_pow_left₀ hn.ne' hr₀_pos.le h2.le)
      (le_of_pow_le_pow_left₀ hn.ne' hrpos.le h2.ge)
  rw [hL_ball, hr_eq] at hlim
  exact ⟨ψ, hψ_mono, hlim⟩

end

end CurvatureImageIterations
