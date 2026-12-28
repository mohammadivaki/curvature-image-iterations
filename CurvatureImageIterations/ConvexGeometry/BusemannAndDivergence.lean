import CurvatureImageIterations.ConvexGeometry.MinkowskiExistence
import PaperLib.Geometry.Symmetrization.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Orthogonal Sphere Invariance, Busemann's Theorem 1.12, and Critical Spherical Divergence

This module provides the geometric and measure-theoretic prerequisites for the existence and
interiority of entropy points (`EntropyPoint.lean`):

* `measurePreserving_sphere_of_linearIsometryEquiv`: every linear isometry equivalence on `ℝⁿ`
  preserves `sphereMeasure n`.
* `exists_supportingNormal_of_not_mem_interior`: supporting unit outer normal at any point
  outside the interior of a convex body with nonempty interior.
* `exists_outerNormal_inward_mem_interior` (**Busemann's Theorem 1.12**): at any boundary point
  `x₀ ∈ M \ int M` of a convex body with nonempty interior, there exist a unit outer normal
  `ν ∈ 𝕊ⁿ⁻¹` and `t₀ > 0` such that `x₀ - t • ν ∈ int M` for every `t ∈ (0, t₀)`.
* `lintegral_norm_sub_rpow_eq_top`: for `2 ≤ n` and any `u₀ ∈ 𝕊ⁿ⁻¹`,
  `∫⁻ u : 𝕊ⁿ⁻¹, (ENNReal.ofReal ‖u - u₀‖) ^ (-(n - 1 : ℝ)) ∂(sphereMeasure n) = ⊤`.
-/

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal
open Set Metric Filter MeasureTheory

namespace CurvatureImageIterations

noncomputable section

/-! ### Orthogonal invariance of `sphereMeasure n` -/

/-- Homeomorphism of `Sphere n` induced by a linear isometry equivalence `T : E n ≃ₗᵢ[ℝ] E n`. -/
def sphereHomeomorphOfLinearIsometryEquiv {n : ℕ} (T : E n ≃ₗᵢ[ℝ] E n) :
    Sphere n ≃ₜ Sphere n where
  toFun u := ⟨T u.1, by simp [mem_sphere_zero_iff_norm.mp u.2]⟩
  invFun u := ⟨T.symm u.1, by simp [mem_sphere_zero_iff_norm.mp u.2]⟩
  left_inv u := by ext; simp
  right_inv u := by ext; simp
  continuous_toFun := (T.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (T.symm.continuous.comp continuous_subtypeVal).subtype_mk _

/-- Every linear isometry equivalence `T : E n ≃ₗᵢ[ℝ] E n` preserves `sphereMeasure n`. -/
theorem measurePreserving_sphere_of_linearIsometryEquiv {n : ℕ} (T : E n ≃ₗᵢ[ℝ] E n) :
    MeasurePreserving (sphereHomeomorphOfLinearIsometryEquiv T) (sphereMeasure n) (sphereMeasure n) := by
  let e := sphereHomeomorphOfLinearIsometryEquiv T
  refine ⟨e.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply e.continuous.measurable hs, sphereMeasure,
    Measure.toSphere_apply' _ (e.continuous.measurable hs),
    Measure.toSphere_apply' _ hs]
  congr 1
  have hset : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (e ⁻¹' s)) =
      T ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_smul]
    constructor
    · rintro ⟨t, ht, _, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨t, ht, T u.1, ⟨e u, hu, rfl⟩, (map_smul T t u.1).symm⟩
    · rintro ⟨t, ht, _, ⟨u, hu, rfl⟩, hTx⟩
      refine ⟨t, ht, T.symm u.1, ⟨e.symm u, ?_, rfl⟩, ?_⟩
      · simpa [e, sphereHomeomorphOfLinearIsometryEquiv] using hu
      · apply T.injective
        rw [map_smul, T.apply_symm_apply, hTx]
  rw [hset]
  exact T.measurePreserving.measure_preimage_emb T.toHomeomorph.measurableEmbedding _

/-! ### Busemann's Theorem 1.12 (outer normal with inward segment in interior) -/

/-- Supporting unit normal at a point `x₀ ∉ interior M` of a convex body `M` with nonempty
interior: there exists `u₀ ∈ 𝕊ⁿ⁻¹` with `∀ y ∈ M, ⟪y - x₀, u₀⟫ ≤ 0` and
`∀ y ∈ interior M, ⟪y - x₀, u₀⟫ < 0`. -/
theorem exists_supportingNormal_of_not_mem_interior {n : ℕ} {M : ConvexBody (E n)}
    (hMint : (interior (M : Set (E n))).Nonempty) {x₀ : E n}
    (hx₀_not : x₀ ∉ interior (M : Set (E n))) :
    ∃ u₀ : Sphere n,
      (∀ y ∈ M, ⟪y - x₀, u₀.1⟫ ≤ 0) ∧
      (∀ y ∈ interior (M : Set (E n)), ⟪y - x₀, u₀.1⟫ < 0) := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point M.convex.interior isOpen_interior hx₀_not
  let v : E n := (InnerProductSpace.toDual ℝ (E n)).symm f
  have hv_apply : ∀ y : E n, ⟪v, y⟫ = f y := fun y => by simp [v]
  have hv_lt : ∀ y ∈ interior (M : Set (E n)), ⟪y - x₀, v⟫ < 0 := by
    intro y hy
    rw [inner_sub_left, real_inner_comm v y, real_inner_comm v x₀, hv_apply, hv_apply]
    linarith [hf y hy]
  obtain ⟨q, hq⟩ := hMint
  have hv_ne : v ≠ 0 := by
    intro h0
    have := hv_lt q hq
    simp [h0] at this
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let u₀ : Sphere n := ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']⟩
  have hu₀_lt : ∀ y ∈ interior (M : Set (E n)), ⟪y - x₀, u₀.1⟫ < 0 := by
    intro y hy
    change ⟪y - x₀, ‖v‖⁻¹ • v⟫ < 0
    rw [real_inner_smul_right]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hv_pos) (hv_lt y hy)
  have hu₀_le : ∀ y ∈ M, ⟪y - x₀, u₀.1⟫ ≤ 0 := by
    intro y hy
    have hcl : (M : Set (E n)) = closure (interior (M : Set (E n))) := by
      rw [M.convex.closure_interior_eq_closure_of_nonempty_interior ⟨q, hq⟩, M.isClosed.closure_eq]
    change y ∈ (M : Set (E n)) at hy
    rw [hcl] at hy
    have hclosed : IsClosed {z : E n | ⟪z - x₀, u₀.1⟫ ≤ 0} :=
      isClosed_le (Continuous.inner (𝕜 := ℝ) (continuous_id.sub continuous_const) continuous_const)
        continuous_const
    exact closure_minimal (fun z hz => (hu₀_lt z hz).le) hclosed hy
  exact ⟨u₀, hu₀_le, hu₀_lt⟩

/-- **Busemann's Theorem 1.12**: if `M` is a convex body with nonempty interior and
`x₀ ∈ M \ interior M`, then there exists an outer unit normal `ν ∈ 𝕊ⁿ⁻¹` at `x₀` and `t₀ > 0`
such that `∀ y ∈ M, ⟪y - x₀, ν⟫ ≤ 0`, `supportFn M ν = ⟪x₀, ν⟫`, and
`∀ t ∈ Set.Ioo 0 t₀, x₀ - t • ν ∈ interior M`. -/
theorem exists_outerNormal_inward_mem_interior {n : ℕ} {M : ConvexBody (E n)}
    (hMint : (interior (M : Set (E n))).Nonempty) {x₀ : E n}
    (hx₀ : x₀ ∈ M) (hx₀_not : x₀ ∉ interior (M : Set (E n))) :
    ∃ (ν : Sphere n) (t₀ : ℝ), 0 < t₀ ∧
      (∀ y ∈ M, ⟪y - x₀, ν.1⟫ ≤ 0) ∧
      supportFn M ν.1 = ⟪x₀, ν.1⟫ ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) t₀, x₀ - t • ν.1 ∈ interior (M : Set (E n)) := by
  obtain ⟨q, hq⟩ := hMint
  let C : Set (E n) := {z : E n | ∀ y ∈ M, ⟪y - x₀, z⟫ ≤ 0}
  have hC_zero : (0 : E n) ∈ C := fun _ _ => by simp
  have hC_conv : Convex ℝ C := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb _ y hy
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linarith [mul_nonpos_of_nonneg_of_nonpos ha (hz₁ y hy),
      mul_nonpos_of_nonneg_of_nonpos hb (hz₂ y hy)]
  have hC_closed : IsClosed C := by
    have heq : C = ⋂ y ∈ (M : Set (E n)), {z : E n | ⟪y - x₀, z⟫ ≤ 0} := by
      ext z; simp [C]
    rw [heq]
    exact isClosed_biInter fun y _ =>
      isClosed_le (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id) continuous_const
  have hC_cone : ∀ {z : E n} {c : ℝ}, z ∈ C → 0 ≤ c → c • z ∈ C := by
    intro z c hz hc y hy
    rw [real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos hc (hz y hy)
  let w : E n := x₀ - q
  obtain ⟨p, hp_mem, hp_min⟩ :=
    exists_norm_eq_iInf_of_complete_convex ⟨0, hC_zero⟩ hC_closed.isComplete hC_conv w
  have hp_var : ∀ z ∈ C, ⟪w - p, z - p⟫ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hC_conv hp_mem).mp hp_min
  have hd_polar : ∀ v ∈ C, ⟪w - p, v⟫ ≤ 0 := by
    intro v hv
    have hv2 : p + v ∈ C := by
      have hmid := hC_conv hp_mem hv (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have := hC_cone hmid (by norm_num : (0 : ℝ) ≤ 2)
      rwa [smul_add, smul_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
        one_smul, one_smul] at this
    have h := hp_var (p + v) hv2
    rwa [add_sub_cancel_left] at h
  have hp_ne : p ≠ 0 := by
    intro hp0
    obtain ⟨u₀, hu₀_le, hu₀_lt⟩ := exists_supportingNormal_of_not_mem_interior ⟨q, hq⟩ hx₀_not
    have h1 : ⟪w - p, u₀.1⟫ ≤ 0 := hd_polar u₀.1 hu₀_le
    rw [hp0, sub_zero] at h1
    have h2 : ⟪q - x₀, u₀.1⟫ < 0 := hu₀_lt q hq
    have hw_neg : w = -(q - x₀) := by simp [w]
    rw [hw_neg, inner_neg_left] at h1
    linarith
  let K₀ : Set (E n) := {z : E n | ∃ s : ℝ, 0 ≤ s ∧ ∃ y ∈ M, z = s • (y - x₀)}
  have hK₀_conv : Convex ℝ K₀ := by
    rintro _ ⟨s₁, hs₁, y₁, hy₁, rfl⟩ _ ⟨s₂, hs₂, y₂, hy₂, rfl⟩ a b ha hb _
    by_cases hsum : a * s₁ + b * s₂ = 0
    · have h1 : a * s₁ = 0 := by nlinarith [mul_nonneg ha hs₁, mul_nonneg hb hs₂]
      have h2 : b * s₂ = 0 := by nlinarith [mul_nonneg ha hs₁, mul_nonneg hb hs₂]
      refine ⟨0, le_rfl, x₀, hx₀, ?_⟩
      rw [smul_smul, smul_smul, h1, h2, zero_smul, zero_smul, add_zero, zero_smul]
    · have hsum_pos : 0 < a * s₁ + b * s₂ :=
        lt_of_le_of_ne (by positivity) (Ne.symm hsum)
      let t₁ : ℝ := (a * s₁) / (a * s₁ + b * s₂)
      let t₂ : ℝ := (b * s₂) / (a * s₁ + b * s₂)
      have ht₁ : 0 ≤ t₁ := div_nonneg (mul_nonneg ha hs₁) hsum_pos.le
      have ht₂ : 0 ≤ t₂ := div_nonneg (mul_nonneg hb hs₂) hsum_pos.le
      have ht12 : t₁ + t₂ = 1 := by
        dsimp [t₁, t₂]; rw [← add_div, div_self hsum_pos.ne']
      refine ⟨a * s₁ + b * s₂, hsum_pos.le, t₁ • y₁ + t₂ • y₂, M.convex hy₁ hy₂ ht₁ ht₂ ht12, ?_⟩
      rw [smul_smul, smul_smul]
      have hrew : (t₁ • y₁ + t₂ • y₂) - x₀ = t₁ • (y₁ - x₀) + t₂ • (y₂ - x₀) := by
        rw [smul_sub, smul_sub]
        have : t₁ • x₀ + t₂ • x₀ = x₀ := by rw [← add_smul, ht12, one_smul]
        calc (t₁ • y₁ + t₂ • y₂) - x₀ = (t₁ • y₁ + t₂ • y₂) - (t₁ • x₀ + t₂ • x₀) := by rw [this]
          _ = t₁ • y₁ - t₁ • x₀ + (t₂ • y₂ - t₂ • x₀) := by abel
      rw [hrew, smul_add, smul_smul, smul_smul]
      dsimp [t₁, t₂]
      rw [mul_div_cancel₀ _ hsum_pos.ne', mul_div_cancel₀ _ hsum_pos.ne']
  have hd_mem_cl : w - p ∈ closure K₀ := by
    by_contra hnot
    obtain ⟨f, c, hfc, hfd⟩ :=
      geometric_hahn_banach_closed_point hK₀_conv.closure isClosed_closure hnot
    let v : E n := (InnerProductSpace.toDual ℝ (E n)).symm f
    have hv_apply : ∀ z : E n, ⟪v, z⟫ = f z := fun z => by simp [v]
    have h0K : (0 : E n) ∈ closure K₀ := subset_closure ⟨0, le_rfl, x₀, hx₀, by simp⟩
    have hc_pos : 0 < c := by
      have := hfc 0 h0K; simpa using this
    have hv_mem_C : v ∈ C := by
      intro y hy
      by_contra hpos
      push Not at hpos
      have hpos' : 0 < f (y - x₀) := by rw [← hv_apply, real_inner_comm]; exact hpos
      let s : ℝ := (c + 1) / f (y - x₀)
      have hs : 0 ≤ s := div_nonneg (by linarith) hpos'.le
      have hmem : s • (y - x₀) ∈ closure K₀ := subset_closure ⟨s, hs, y, hy, rfl⟩
      have hlt := hfc (s • (y - x₀)) hmem
      rw [map_smul, smul_eq_mul] at hlt
      dsimp [s] at hlt
      rw [div_mul_cancel₀ _ hpos'.ne'] at hlt
      linarith
    have hle := hd_polar v hv_mem_C
    rw [real_inner_comm, hv_apply] at hle
    linarith
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq)
  obtain ⟨_, ⟨s, hs_nonneg, m, hm_mem, rfl⟩, hz_dist⟩ :=
    Metric.mem_closure_iff.mp hd_mem_cl (ρ / 2) (half_pos hρ_pos)
  have h1s_pos : 0 < 1 + s := by linarith
  have hin_ball : Metric.ball (x₀ - (1 + s)⁻¹ • p) (ρ / (2 * (1 + s))) ⊆ (M : Set (E n)) := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    let u_err : E n := (1 + s) • (y - (x₀ - (1 + s)⁻¹ • p))
    have hu_err_norm : ‖u_err‖ < ρ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg h1s_pos.le]
      have h1 := mul_lt_mul_of_pos_left hy h1s_pos
      have h2 : (1 + s) * (ρ / (2 * (1 + s))) = ρ / 2 := by field_simp [h1s_pos.ne']
      linarith
    let q' : E n := q + ((w - p) - s • (m - x₀)) + u_err
    have hq'_mem : q' ∈ M := by
      apply hρ_sub
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : q' - q = ((w - p) - s • (m - x₀)) + u_err := by simp [q', add_assoc]
      rw [hsub]
      calc ‖((w - p) - s • (m - x₀)) + u_err‖
          ≤ ‖(w - p) - s • (m - x₀)‖ + ‖u_err‖ := norm_add_le _ _
        _ < ρ / 2 + ρ / 2 := add_lt_add (by simpa [dist_eq_norm] using hz_dist) hu_err_norm
        _ = ρ := add_halves ρ
    have hy_comb : y = (1 + s)⁻¹ • q' + (s * (1 + s)⁻¹) • m := by
      have h1 : (1 + s) • y = q' + s • m := by
        have hcalc : u_err = (1 + s) • y - (1 + s) • x₀ + p := by
          dsimp [u_err]
          rw [smul_sub, smul_sub, smul_smul, mul_inv_cancel₀ h1s_pos.ne', one_smul]
          abel
        dsimp [q', w]
        rw [hcalc]
        module
      calc y = (1 + s)⁻¹ • ((1 + s) • y) := by
              rw [smul_smul, inv_mul_cancel₀ h1s_pos.ne', one_smul]
        _ = (1 + s)⁻¹ • (q' + s • m) := by rw [h1]
        _ = (1 + s)⁻¹ • q' + (s * (1 + s)⁻¹) • m := by
              rw [smul_add, smul_smul, mul_comm]
    rw [hy_comb]
    refine M.convex hq'_mem hm_mem (inv_nonneg.mpr h1s_pos.le)
      (mul_nonneg hs_nonneg (inv_nonneg.mpr h1s_pos.le)) ?_
    field_simp [h1s_pos.ne']
  have hx₀_inward : x₀ - (1 + s)⁻¹ • p ∈ interior (M : Set (E n)) :=
    mem_interior.mpr ⟨Metric.ball (x₀ - (1 + s)⁻¹ • p) (ρ / (2 * (1 + s))), hin_ball,
      Metric.isOpen_ball, Metric.mem_ball_self (by positivity)⟩
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp_ne
  let ν : Sphere n := ⟨‖p‖⁻¹ • p, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp_pos), inv_mul_cancel₀ hp_pos.ne']⟩
  let t₀ : ℝ := ‖p‖ / (1 + s)
  have ht₀_pos : 0 < t₀ := div_pos hp_pos h1s_pos
  have hν_le : ∀ y ∈ M, ⟪y - x₀, ν.1⟫ ≤ 0 := fun y hy => by
    change ⟪y - x₀, ‖p‖⁻¹ • p⟫ ≤ 0
    rw [real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hp_pos.le) (hp_mem y hy)
  have hν_supp : supportFn M ν.1 = ⟪x₀, ν.1⟫ := by
    refine le_antisymm ?_ (inner_le_supportFn hx₀ ν.1)
    rw [supportFn_le_iff]
    intro y hy
    have h := hν_le y hy
    rw [inner_sub_left] at h
    linarith
  refine ⟨ν, t₀, ht₀_pos, hν_le, hν_supp, fun t ht => ?_⟩
  have heq_t₀ : x₀ - t₀ • ν.1 = x₀ - (1 + s)⁻¹ • p := by
    change x₀ - (‖p‖ / (1 + s)) • (‖p‖⁻¹ • p) = x₀ - (1 + s)⁻¹ • p
    rw [smul_smul, show ‖p‖ / (1 + s) * ‖p‖⁻¹ = (1 + s)⁻¹ by field_simp [hp_pos.ne', h1s_pos.ne']]
  let θ : ℝ := t / t₀
  have hθ0 : 0 < θ := div_pos ht.1 ht₀_pos
  have hθ1 : θ < 1 := (div_lt_one ht₀_pos).mpr ht.2
  have hcomb : x₀ - t • ν.1 = (1 - θ) • x₀ + θ • (x₀ - (1 + s)⁻¹ • p) := by
    have h1 : θ • (x₀ - t₀ • ν.1) = θ • x₀ - t • ν.1 := by
      rw [smul_sub, smul_smul, div_mul_cancel₀ t ht₀_pos.ne']
    rw [← heq_t₀, h1]; module
  rw [hcomb]
  -- Convex combination of `x₀ ∈ M` and `x₀ - (1 + s)⁻¹ • p ∈ int M` lies in `int M`:
  -- translate and dilate an open ball around `x₀ - (1 + s)⁻¹ • p`.
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀_inward)
  refine mem_interior.mpr ⟨Metric.ball ((1 - θ) • x₀ + θ • (x₀ - (1 + s)⁻¹ • p)) (θ * r), ?_,
    Metric.isOpen_ball, Metric.mem_ball_self (mul_pos hθ0 hr_pos)⟩
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  let y' : E n := (x₀ - (1 + s)⁻¹ • p) + θ⁻¹ • (y - ((1 - θ) • x₀ + θ • (x₀ - (1 + s)⁻¹ • p)))
  have hy'_mem : y' ∈ M := by
    apply hr_sub
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hθ0.le)]
    have := mul_lt_mul_of_pos_left hy (inv_pos.mpr hθ0)
    rwa [← mul_assoc, inv_mul_cancel₀ hθ0.ne', one_mul] at this
  have hy_eq : y = (1 - θ) • x₀ + θ • y' := by
    dsimp [y']
    rw [smul_add, smul_smul, mul_inv_cancel₀ hθ0.ne', one_smul]
    abel
  rw [hy_eq]
  exact M.convex hx₀ hy'_mem (by linarith) hθ0.le (by ring)

/-! ### Divergence of the critical singular spherical integral (`2 ≤ n`) -/

private lemma lintegral_inv_Ioo_eq_top :
    ∫⁻ x in Set.Ioo (0 : ℝ) (1 / 4), ENNReal.ofReal x⁻¹ ∂volume = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun M => ?_
  let a : ℝ := (1 / 8 : ℝ) * Real.exp (-((M : ℝ) + 1))
  have ha_pos : 0 < a := mul_pos (by norm_num) (Real.exp_pos _)
  have ha_lt : a < 1 / 8 := by
    have hexp : Real.exp (-((M : ℝ) + 1)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [M.coe_nonneg])
    dsimp [a]; nlinarith
  have hsub : Set.Ioc a (1 / 8) ⊆ Set.Ioo (0 : ℝ) (1 / 4) := fun x hx =>
    ⟨ha_pos.trans hx.1, lt_of_le_of_lt hx.2 (by norm_num)⟩
  have hlog : ∫ x in a..(1 / 8 : ℝ), x⁻¹ = (M : ℝ) + 1 := by
    rw [integral_inv_of_pos ha_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    have hdiv : (1 / 8 : ℝ) / a = Real.exp ((M : ℝ) + 1) := by
      dsimp [a]
      rw [div_mul_eq_div_div, div_self (by norm_num : (1 / 8 : ℝ) ≠ 0),
        one_div, ← Real.exp_neg, neg_neg]
    rw [hdiv, Real.log_exp]
  have hint_eq : ∫ x in Set.Ioc a (1 / 8), x⁻¹ ∂volume = (M : ℝ) + 1 := by
    rw [← intervalIntegral.integral_of_le ha_lt.le, hlog]
  have hint_int : IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioc a (1 / 8)) volume :=
    (ContinuousOn.inv₀ continuousOn_id fun x (hx : x ∈ Set.Icc a (1 / 8)) =>
      (ha_pos.trans_le hx.1).ne').integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hofReal : ENNReal.ofReal ((M : ℝ) + 1) =
      ∫⁻ x in Set.Ioc a (1 / 8), ENNReal.ofReal x⁻¹ ∂volume := by
    rw [← hint_eq, ofReal_integral_eq_lintegral_ofReal hint_int]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact inv_nonneg.mpr (ha_pos.trans hx.1).le
  calc (M : ℝ≥0∞) = ENNReal.ofReal (M : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ ENNReal.ofReal ((M : ℝ) + 1) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = ∫⁻ x in Set.Ioc a (1 / 8), ENNReal.ofReal x⁻¹ ∂volume := hofReal
    _ ≤ ∫⁻ x in Set.Ioo (0 : ℝ) (1 / 4), ENNReal.ofReal x⁻¹ ∂volume :=
        lintegral_mono_set hsub

/-- For `2 ≤ n` and any `u₀ ∈ 𝕊ⁿ⁻¹`,
`∫⁻ u : 𝕊ⁿ⁻¹, (ENNReal.ofReal ‖u - u₀‖) ^ (-(n - 1 : ℝ)) ∂(sphereMeasure n) = ⊤`. -/
theorem lintegral_norm_sub_rpow_eq_top {n : ℕ} (hn2 : 2 ≤ n) (u₀ : Sphere n) :
    ∫⁻ u : Sphere n,
      (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ)) ∂(sphereMeasure n) = ⊤ := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hn1 : 1 ≤ n := le_trans (by decide) hn2
  have : Nontrivial (E n) := nontrivial_E_of_pos hn0
  have hu₀_norm : ‖u₀.1‖ = 1 := mem_sphere_zero_iff_norm.mp u₀.2
  -- Step 1: On `W = (ℝ ∙ u₀.1)ᗮ` (dimension `d = n - 1 ≥ 1`),
  -- `∫⁻ w in ball 0 (1/4), (ofReal ‖w‖)^{-d} = ⊤`.
  let W := (ℝ ∙ u₀.1)ᗮ
  have hfin_span : Module.finrank ℝ (ℝ ∙ u₀.1) = 1 := by
    rw [finrank_span_singleton (norm_ne_zero_iff.mp (by rw [hu₀_norm]; norm_num))]
  have hfin_W : Module.finrank ℝ W = n - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u₀.1)
    rw [hfin_span, finrank_euclideanSpace_fin] at hsum
    change Module.finrank ℝ (ℝ ∙ u₀.1)ᗮ = n - 1
    omega
  have hW_nontriv : Nontrivial W := by
    rw [← Module.finrank_pos_iff (R := ℝ), hfin_W]; omega
  have hW_inf : ∫⁻ w in Metric.ball (0 : W) (1 / 4),
      (ENNReal.ofReal ‖w‖) ^ (-((n - 1 : ℕ) : ℝ)) ∂(volume : Measure W) = ⊤ := by
    let eW := homeomorphUnitSphereProd W
    let hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure W)
    let F : Metric.sphere (0 : W) 1 × Set.Ioi (0 : ℝ) → ℝ≥0∞ :=
      fun p => Set.indicator {r : Set.Ioi (0 : ℝ) | r.1 < 1 / 4}
        (fun r => (ENNReal.ofReal r.1) ^ (-((n - 1 : ℕ) : ℝ))) p.2
    have hF_meas : Measurable F :=
      (((ENNReal.measurable_ofReal.comp continuous_subtypeVal.measurable).pow_const _).indicator
        (isOpen_lt continuous_subtypeVal continuous_const).measurableSet).comp measurable_snd
    -- Step 1a: Rewrite `∫⁻ w in ball 0 (1/4)` as `∫⁻ p, F p` via `homeomorphUnitSphereProd W`.
    have hball_eq : ∫⁻ w in Metric.ball (0 : W) (1 / 4),
        (ENNReal.ofReal ‖w‖) ^ (-((n - 1 : ℕ) : ℝ)) ∂(volume : Measure W) =
        ∫⁻ p, F p ∂((Measure.toSphere (volume : Measure W)).prod
          (Measure.volumeIoiPow (Module.finrank ℝ W - 1))) := by
      rw [← hmp.lintegral_comp_emb eW.measurableEmbedding F]
      have hcomp_eq : ∀ w : ({(0 : W)}ᶜ : Set W),
          F (eW w) = Set.indicator (Metric.ball (0 : W) (1 / 4))
            (fun x : W => (ENNReal.ofReal ‖x‖) ^ (-((n - 1 : ℕ) : ℝ))) w.1 := by
        intro w
        dsimp only [F]
        have h2 : (eW w).2.1 = ‖w.1‖ := homeomorphUnitSphereProd_apply_snd_coe W w
        by_cases hlt : ‖w.1‖ < 1 / 4
        · have hm1 : (eW w).2 ∈ {r : Set.Ioi (0 : ℝ) | r.1 < 1 / 4} := by
            change (eW w).2.1 < 1 / 4; rwa [h2]
          have hm2 : w.1 ∈ Metric.ball (0 : W) (1 / 4) := by
            simpa [Metric.mem_ball, dist_zero_right] using hlt
          rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, h2]
        · have hm1 : (eW w).2 ∉ {r : Set.Ioi (0 : ℝ) | r.1 < 1 / 4} := by
            change ¬ ((eW w).2.1 < 1 / 4); rwa [h2]
          have hm2 : w.1 ∉ Metric.ball (0 : W) (1 / 4) := by
            simpa [Metric.mem_ball, dist_zero_right] using hlt
          rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
      have hcongr_w : ∫⁻ w : ({(0 : W)}ᶜ : Set W), F (eW w) ∂(Measure.comap Subtype.val (volume : Measure W)) =
          ∫⁻ w : ({(0 : W)}ᶜ : Set W), Set.indicator (Metric.ball (0 : W) (1 / 4))
            (fun x : W => (ENNReal.ofReal ‖x‖) ^ (-((n - 1 : ℕ) : ℝ))) w.1
            ∂(Measure.comap Subtype.val (volume : Measure W)) := lintegral_congr hcomp_eq
      rw [hcongr_w, lintegral_subtype_comap (measurableSet_singleton (0 : W)).compl]
      have hdiff : ∫⁻ w in ({(0 : W)}ᶜ : Set W),
          Set.indicator (Metric.ball (0 : W) (1 / 4))
            (fun x : W => (ENNReal.ofReal ‖x‖) ^ (-((n - 1 : ℕ) : ℝ))) w ∂(volume : Measure W) =
          ∫⁻ w : W, Set.indicator (Metric.ball (0 : W) (1 / 4))
            (fun x : W => (ENNReal.ofReal ‖x‖) ^ (-((n - 1 : ℕ) : ℝ))) w ∂(volume : Measure W) := by
        have hae : (({(0 : W)}ᶜ : Set W) : Set W) =ᵐ[volume] Set.univ :=
          ae_eq_univ.mpr (by rw [compl_compl]; exact measure_singleton 0)
        rw [Measure.restrict_congr_set hae, Measure.restrict_univ]
      rw [hdiff, lintegral_indicator Metric.isOpen_ball.measurableSet]
    rw [hball_eq, lintegral_prod F hF_meas.aemeasurable]
    simp only [F, lintegral_const]
    -- Step 1b: Evaluate the radial integral `= ∫⁻ x in Ioo 0 (1/4), ofReal x⁻¹ = ⊤`.
    have hrad : ∫⁻ r : Set.Ioi (0 : ℝ),
        Set.indicator {r : Set.Ioi (0 : ℝ) | r.1 < 1 / 4}
          (fun r => (ENNReal.ofReal r.1) ^ (-((n - 1 : ℕ) : ℝ))) r
        ∂(Measure.volumeIoiPow (Module.finrank ℝ W - 1)) = ⊤ := by
      have hdens_meas : Measurable (fun r : Set.Ioi (0 : ℝ) =>
          ENNReal.ofReal (r.1 ^ (Module.finrank ℝ W - 1))) :=
        (continuous_subtypeVal.pow _).measurable.ennreal_ofReal
      have hfn_meas : Measurable (Set.indicator {r : Set.Ioi (0 : ℝ) | r.1 < 1 / 4}
          (fun r : Set.Ioi (0 : ℝ) => (ENNReal.ofReal r.1) ^ (-((n - 1 : ℕ) : ℝ)))) :=
        (continuous_subtypeVal.measurable.ennreal_ofReal.pow_const _).indicator
          (isOpen_lt continuous_subtypeVal continuous_const).measurableSet
      rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ hdens_meas hfn_meas]
      have hintegrand : ∀ r : Set.Ioi (0 : ℝ),
          ENNReal.ofReal (r.1 ^ (Module.finrank ℝ W - 1)) *
            Set.indicator {r : Set.Ioi (0 : ℝ) | r.1 < 1 / 4}
              (fun r => (ENNReal.ofReal r.1) ^ (-((n - 1 : ℕ) : ℝ))) r =
          Set.indicator (Set.Ioo (0 : ℝ) (1 / 4)) (fun x : ℝ => ENNReal.ofReal x⁻¹) r.1 := by
        intro r
        have hr : 0 < r.1 := r.2
        by_cases hlt : r.1 < 1 / 4
        · have hmem1 : r ∈ {r : Set.Ioi (0 : ℝ) | r.1 < 1 / 4} := hlt
          have hmem2 : r.1 ∈ Set.Ioo (0 : ℝ) (1 / 4) := ⟨hr, hlt⟩
          rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2,
            ENNReal.ofReal_rpow_of_pos hr, ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
          congr 1
          rw [← Real.rpow_natCast r.1 (Module.finrank ℝ W - 1), ← Real.rpow_add hr, hfin_W]
          have hexp : ((n - 1 - 1 : ℕ) : ℝ) + -((n - 1 : ℕ) : ℝ) = -1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ n - 1), Nat.cast_sub hn1]
            push_cast; ring
          rw [hexp, Real.rpow_neg_one]
        · have hmem1 : r ∉ {r : Set.Ioi (0 : ℝ) | r.1 < 1 / 4} := hlt
          have hmem2 : r.1 ∉ Set.Ioo (0 : ℝ) (1 / 4) := fun h => hlt h.2
          rw [Set.indicator_of_notMem hmem1, Set.indicator_of_notMem hmem2, mul_zero]
      have hcongr_r : ∫⁻ r : Set.Ioi (0 : ℝ),
            (fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ (Module.finrank ℝ W - 1))) r *
            Set.indicator {r : Set.Ioi (0 : ℝ) | r.1 < 1 / 4}
              (fun r => (ENNReal.ofReal r.1) ^ (-((n - 1 : ℕ) : ℝ))) r
            ∂(Measure.comap Subtype.val volume) =
          ∫⁻ r : Set.Ioi (0 : ℝ),
            Set.indicator (Set.Ioo (0 : ℝ) (1 / 4)) (fun x : ℝ => ENNReal.ofReal x⁻¹) r.1
            ∂(Measure.comap Subtype.val volume) := lintegral_congr hintegrand
      simp only [Pi.mul_apply]
      rw [hcongr_r, lintegral_subtype_comap measurableSet_Ioi, lintegral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_self_of_subset_left Set.Ioo_subset_Ioi_self]
      exact lintegral_inv_Ioo_eq_top
    rw [hrad]
    have hsph_pos : (Measure.toSphere (volume : Measure W)) Set.univ ≠ 0 := by
      have hball : 0 < (volume : Measure W) (Metric.ball (0 : W) 1) :=
        Metric.measure_ball_pos volume 0 zero_lt_one
      rw [Measure.toSphere_apply_univ]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hball.ne'
    exact ENNReal.top_mul hsph_pos
  -- Step 2: Integrate `H(y) = ‖‖y‖⁻¹ • y - u₀‖^{-(n-1)}` on the annulus `1/2 < ‖y‖ < 1`.
  let annE : Set (E n) := {y : E n | 1 / 2 < ‖y‖} ∩ {y : E n | ‖y‖ < 1}
  let H : E n → ℝ≥0∞ := fun y =>
    Set.indicator annE
      (fun y => (ENNReal.ofReal ‖‖y‖⁻¹ • y - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ))) y
  have hH_meas : Measurable H := by
    have hset : MeasurableSet annE :=
      (isOpen_lt continuous_const continuous_norm).measurableSet.inter
        (isOpen_lt continuous_norm continuous_const).measurableSet
    refine Measurable.indicator ?_ hset
    exact ((((continuous_norm.measurable.inv.smul measurable_id).sub measurable_const).norm).ennreal_ofReal).pow_const _
  -- Step 2a: Lower bound `∫⁻ y, H y ∂volume = ⊤` via `TauCeti.lintegral_eq_lintegral_lintegral_line`.
  have hH_top : ∫⁻ y : E n, H y ∂(volume : Measure (E n)) = ⊤ := by
    rw [TauCeti.lintegral_eq_lintegral_lintegral_line u₀.1 hu₀_norm hH_meas.aemeasurable]
    -- Restrict to `w ∈ ball 0 (1/4)` and `t ∈ Ioo (1/2) (3/4)`.
    let c₄ : ℝ≥0∞ := (ENNReal.ofReal 4) ^ (-((n - 1 : ℕ) : ℝ))
    have hc₄_pos : c₄ ≠ 0 := by
      dsimp [c₄]
      rw [ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)).ne'
    have hpt : ∀ w : W,
        Set.indicator (Metric.ball (0 : W) (1 / 4))
          (fun w : W => ENNReal.ofReal (1 / 4) * c₄ *
            (ENNReal.ofReal ‖w‖) ^ (-((n - 1 : ℕ) : ℝ))) w ≤
        ∫⁻ t : ℝ, H ((w : E n) + t • u₀.1) ∂volume := by
      intro w
      by_cases hw : w ∈ Metric.ball (0 : W) (1 / 4)
      · rw [Set.indicator_of_mem hw]
        have hw_norm : ‖(w : E n)‖ < 1 / 4 := by
          simpa [Metric.mem_ball, dist_zero_right] using hw
        have hworth : ⟪(w : E n), u₀.1⟫ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2
        have hstep : ∀ t ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4),
            c₄ * (ENNReal.ofReal ‖w‖) ^ (-((n - 1 : ℕ) : ℝ)) ≤ H ((w : E n) + t • u₀.1) := by
          intro t ht
          set y : E n := (w : E n) + t • u₀.1
          have hy_sq : ‖y‖ ^ 2 = ‖(w : E n)‖ ^ 2 + t ^ 2 := by
            rw [norm_add_sq_real, real_inner_smul_right, hworth, mul_zero, mul_zero, add_zero,
              norm_smul, Real.norm_of_nonneg (by linarith [ht.1]), hu₀_norm, mul_one]
          have hy_ge_t : t ≤ ‖y‖ := by
            have h1 : t ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖(w : E n)‖]
            nlinarith [norm_nonneg y, ht.1]
          have hy_gt_half : 1 / 2 < ‖y‖ := ht.1.trans_le hy_ge_t
          have hy_lt_one : ‖y‖ < 1 := by
            have h1 : ‖y‖ ^ 2 < 1 ^ 2 := by nlinarith [ht.1, ht.2, hw_norm, norm_nonneg (w : E n)]
            nlinarith [norm_nonneg y]
          have hy_le_add : ‖y‖ ≤ t + ‖(w : E n)‖ := by
            calc ‖y‖ ≤ ‖(w : E n)‖ + ‖t • u₀.1‖ := norm_add_le _ _
              _ = ‖(w : E n)‖ + t := by
                  rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.1]), hu₀_norm, mul_one]
              _ = t + ‖(w : E n)‖ := add_comm _ _
          have hdir : ‖‖y‖⁻¹ • y - u₀.1‖ ≤ 4 * ‖(w : E n)‖ := by
            have hy_pos : 0 < ‖y‖ := by linarith
            have hrew : ‖y‖⁻¹ • y - u₀.1 = ‖y‖⁻¹ • (y - ‖y‖ • u₀.1) := by
              rw [smul_sub, smul_smul, inv_mul_cancel₀ hy_pos.ne', one_smul]
            rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le)]
            have hnum : ‖y - ‖y‖ • u₀.1‖ ≤ 2 * ‖(w : E n)‖ := by
              have hsub : y - ‖y‖ • u₀.1 = (w : E n) + (t - ‖y‖) • u₀.1 := by
                dsimp [y]; rw [sub_smul]; abel
              rw [hsub]
              calc ‖(w : E n) + (t - ‖y‖) • u₀.1‖
                  ≤ ‖(w : E n)‖ + ‖(t - ‖y‖) • u₀.1‖ := norm_add_le _ _
                _ = ‖(w : E n)‖ + |t - ‖y‖| := by
                    rw [norm_smul, Real.norm_eq_abs, hu₀_norm, mul_one]
                _ ≤ ‖(w : E n)‖ + ‖(w : E n)‖ := by
                    have habs : |t - ‖y‖| ≤ ‖(w : E n)‖ := abs_le.mpr ⟨by linarith, by linarith⟩
                    linarith
                _ = 2 * ‖(w : E n)‖ := by ring
            have hinv : ‖y‖⁻¹ ≤ 2 := by
              rw [inv_le_comm₀ hy_pos (by norm_num : (0 : ℝ) < 2)]
              linarith
            calc ‖y‖⁻¹ * ‖y - ‖y‖ • u₀.1‖
                ≤ 2 * (2 * ‖(w : E n)‖) :=
                  mul_le_mul hinv hnum (norm_nonneg _) (by norm_num)
              _ = 4 * ‖(w : E n)‖ := by ring
          have hy_mem : y ∈ annE := ⟨hy_gt_half, hy_lt_one⟩
          dsimp only [H]
          rw [Set.indicator_of_mem hy_mem]
          have hmul : ENNReal.ofReal (4 * ‖(w : E n)‖) = ENNReal.ofReal 4 * ENNReal.ofReal ‖w‖ :=
            ENNReal.ofReal_mul (by norm_num)
          calc c₄ * (ENNReal.ofReal ‖w‖) ^ (-((n - 1 : ℕ) : ℝ))
              = (ENNReal.ofReal 4 * ENNReal.ofReal ‖w‖) ^ (-((n - 1 : ℕ) : ℝ)) := by
                rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
            _ = (ENNReal.ofReal (4 * ‖(w : E n)‖)) ^ (-((n - 1 : ℕ) : ℝ)) := by rw [← hmul]
            _ ≤ (ENNReal.ofReal ‖‖y‖⁻¹ • y - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ)) :=
                ENNReal.rpow_le_rpow_of_nonpos (ENNReal.ofReal_le_ofReal hdir)
                  (neg_nonpos.mpr (Nat.cast_nonneg _))
        calc ENNReal.ofReal (1 / 4) * c₄ * (ENNReal.ofReal ‖w‖) ^ (-((n - 1 : ℕ) : ℝ))
            = (c₄ * (ENNReal.ofReal ‖w‖) ^ (-((n - 1 : ℕ) : ℝ))) *
                volume (Set.Ioo (1 / 2 : ℝ) (3 / 4)) := by
              rw [Real.volume_Ioo, show (3 / 4 : ℝ) - 1 / 2 = 1 / 4 by norm_num]; ring
          _ = ∫⁻ _ in Set.Ioo (1 / 2 : ℝ) (3 / 4),
                c₄ * (ENNReal.ofReal ‖w‖) ^ (-((n - 1 : ℕ) : ℝ)) ∂volume :=
              (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ t in Set.Ioo (1 / 2 : ℝ) (3 / 4), H ((w : E n) + t • u₀.1) ∂volume :=
              setLIntegral_mono' measurableSet_Ioo hstep
          _ ≤ ∫⁻ t : ℝ, H ((w : E n) + t • u₀.1) ∂volume :=
              setLIntegral_le_lintegral _ _
      · rw [Set.indicator_of_notMem hw]; exact bot_le
    have hlow : ∫⁻ w : W, Set.indicator (Metric.ball (0 : W) (1 / 4))
          (fun w : W => ENNReal.ofReal (1 / 4) * c₄ *
            (ENNReal.ofReal ‖w‖) ^ (-((n - 1 : ℕ) : ℝ))) w ∂(volume : Measure W) = ⊤ := by
      rw [lintegral_indicator Metric.isOpen_ball.measurableSet,
        lintegral_const_mul _ (continuous_norm.measurable.ennreal_ofReal.pow_const _), hW_inf]
      exact ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hc₄_pos)
    exact top_unique (hlow ▸ lintegral_mono hpt)
  -- Step 2b: Factor `∫⁻ y, H y ∂volume = (∫⁻ u, ‖u - u₀‖^{-(n-1)} dσ) * (finite radial mass)`.
  let eE := homeomorphUnitSphereProd (E n)
  let hmpE := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure (E n))
  let annI : Set (Set.Ioi (0 : ℝ)) :=
    {r : Set.Ioi (0 : ℝ) | 1 / 2 < r.1} ∩ {r : Set.Ioi (0 : ℝ) | r.1 < 1}
  have hannI_meas : MeasurableSet annI :=
    (isOpen_lt continuous_const continuous_subtypeVal).measurableSet.inter
      (isOpen_lt continuous_subtypeVal continuous_const).measurableSet
  let G : Sphere n × Set.Ioi (0 : ℝ) → ℝ≥0∞ := fun p =>
    (ENNReal.ofReal ‖p.1.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ)) *
      Set.indicator annI (1 : Set.Ioi (0 : ℝ) → ℝ≥0∞) p.2
  have hG1_meas : Measurable (fun u : Sphere n =>
      (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ))) :=
    ((continuous_subtypeVal.sub continuous_const).norm.measurable.ennreal_ofReal).pow_const _
  have hG_meas : Measurable G :=
    (hG1_meas.comp measurable_fst).mul ((measurable_const.indicator hannI_meas).comp measurable_snd)
  have hH_factor : ∫⁻ y : E n, H y ∂(volume : Measure (E n)) =
      (∫⁻ u : Sphere n, (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ)) ∂(sphereMeasure n)) *
      Measure.volumeIoiPow (n - 1) annI := by
    have hcomp_eq : ∀ y : ({(0 : E n)}ᶜ : Set (E n)), G (eE y) = H y.1 := by
      intro y
      have h1 : (eE y).2.1 = ‖y.1‖ := homeomorphUnitSphereProd_apply_snd_coe (E n) y
      have h2 : ((eE y).1 : E n) = ‖y.1‖⁻¹ • y.1 := by
        simp [eE, homeomorphUnitSphereProd]
      dsimp only [G, H]
      by_cases hy : y.1 ∈ annE
      · have hr : (eE y).2 ∈ annI := by
          refine ⟨?_, ?_⟩
          · change 1 / 2 < (eE y).2.1; rw [h1]; exact hy.1
          · change (eE y).2.1 < 1; rw [h1]; exact hy.2
        rw [Set.indicator_of_mem hr, Set.indicator_of_mem hy, Pi.one_apply, mul_one, h2]
      · have hr : (eE y).2 ∉ annI := fun h => hy ⟨by
          change 1 / 2 < ‖y.1‖; rw [← h1]; exact h.1, by
          change ‖y.1‖ < 1; rw [← h1]; exact h.2⟩
        rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem hy, mul_zero]
    have hcompl : ∫⁻ y : E n, H y ∂(volume : Measure (E n)) =
        ∫⁻ y : ({(0 : E n)}ᶜ : Set (E n)), H y.1
          ∂(Measure.comap Subtype.val (volume : Measure (E n))) := by
      rw [lintegral_subtype_comap (measurableSet_singleton (0 : E n)).compl]
      have hae : (({(0 : E n)}ᶜ : Set (E n)) : Set (E n)) =ᵐ[volume] Set.univ :=
        ae_eq_univ.mpr (by rw [compl_compl]; exact measure_singleton 0)
      rw [Measure.restrict_congr_set hae, Measure.restrict_univ]
    rw [hcompl]
    simp_rw [← hcomp_eq]
    rw [hmpE.lintegral_comp_emb eE.measurableEmbedding G, finrank_euclideanSpace_fin,
      lintegral_prod G hG_meas.aemeasurable]
    have hinner : ∀ u : Sphere n,
        ∫⁻ r : Set.Ioi (0 : ℝ), G (u, r) ∂(Measure.volumeIoiPow (n - 1)) =
          (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ)) *
            Measure.volumeIoiPow (n - 1) annI := by
      intro u
      dsimp only [G]
      rw [lintegral_const_mul _ (measurable_one.indicator hannI_meas),
        lintegral_indicator_one hannI_meas]
    simp_rw [hinner]
    rw [lintegral_mul_const _ hG1_meas]
    rfl
  rw [hH_factor] at hH_top
  have hrad_ne_top : Measure.volumeIoiPow (n - 1) annI ≠ ⊤ := by
    have hsub : annI ⊆ Set.Iio (⟨1, Set.mem_Ioi.mpr zero_lt_one⟩ : Set.Ioi (0 : ℝ)) :=
      fun _ hr => hr.2
    refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
    rw [Measure.volumeIoiPow_apply_Iio]
    exact ENNReal.ofReal_ne_top
  rcases (ENNReal.mul_eq_top.mp hH_top) with ⟨_, h⟩ | ⟨h, _⟩
  · exact (hrad_ne_top h).elim
  · exact h

end

end CurvatureImageIterations
