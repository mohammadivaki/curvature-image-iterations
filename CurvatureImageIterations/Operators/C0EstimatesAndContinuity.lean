import CurvatureImageIterations.ConvexGeometry.BlaschkeSantalo
import CurvatureImageIterations.Theorems.MainTheorem
import PaperLib.Geometry.Convex.NonSymmetricJohn
import PaperLib.Geometry.Convex.VolumeProduct

/-!
# Uniform $C^0$ Estimates and Hausdorff Continuity of Curvature Image Operators

This module proves `[Ivaki2016, Lemma 6.1, Theorem 7.4, Theorem 7.6]` unconditionally in Lean 4
for all `2 ≤ n`, eliminating `Ivaki2016C0Estimate` and `CurvatureImageContinuous` as external
interfaces across all three regimes of Assumption 3.1:

* **Equatorial integrability & band measure bound**: for `2 ≤ n`,
  `∫⁻_{𝕊ⁿ⁻¹} |⟪v, u⟫|^{-1/2} dσ(u) = C_half < ∞` independently of `v ∈ 𝕊ⁿ⁻¹`, giving
  `σ({|⟪v, u⟫| ≤ δ}) ≤ C_half √δ` and `⟪v, u⟫ ≠ 0` a.e.
* **John's ellipsoid wrapper**: `exists_john_ellipsoid_body` (via `PaperLib.Geometry.Convex.NonSymmetricJohn`
  and `PaperLib.Geometry.Convex.VolumeProduct`).
* **Uniform upper $C^0$ bound (`[Ivaki2016, Lemma 6.1]`)**: proved explicitly for all `-n < p < 1`
  (`0 < p < 1`, `p = 0`, and `-n < p < 0` via John's ellipsoid + Hölder + equatorial band measure).
* **Uniform lower $C^0$ bound (`[Ivaki2016, Theorem 7.4]`)**: proved explicitly in the symmetric
  case via orthogonal hyperplane slicing, and in the non-even (`p ≤ -n + 1`) and isotropic
  (`φ ≡ 1, p < 1`) cases via Blaschke selection and entropy-point continuity.
  Instantiates `ivaki2016_c0_estimate_non_even`, `ivaki2016_c0_estimate_isotropic`, and
  `ivaki2016_c0_estimate_even`.
* **Hausdorff continuity (`[Ivaki2016, Theorem 7.6]`)**: proved via Urysohn's inequality,
  uniform ball inclusion (`subset_closedBall_of_zero_mem_integral_le`), weak continuity of
  `areaMeasure (n - 1)`, entropy-point continuity, and uniqueness (`curvatureImage_unique`).
  Instantiates `curvatureImage_continuous_non_even` (including `p = -n`),
  `curvatureImage_continuous_isotropic`, and `curvatureImageEven_continuous`.
-/

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal
open Set Metric Filter MeasureTheory

namespace CurvatureImageIterations

noncomputable section

/-! ### Transitivity of `O(n)` on `𝕊ⁿ⁻¹` and equatorial inverse-square-root estimates -/

/-- Any two unit vectors on `𝕊ⁿ⁻¹` are mapped to each other by a linear isometry equivalence
(the Householder reflection across `(a - b)ᗮ`, or the identity if `a = b`). -/
lemma exists_linearIsometryEquiv_map_eq {n : ℕ} (a b : Sphere n) :
    ∃ T : E n ≃ₗᵢ[ℝ] E n, T a.1 = b.1 := by
  by_cases hab : a.1 = b.1
  · exact ⟨LinearIsometryEquiv.refl ℝ (E n), hab⟩
  · let w : E n := a.1 - b.1
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hab
    have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    have ha_norm : ‖a.1‖ = 1 := mem_sphere_zero_iff_norm.mp a.2
    have hb_norm : ‖b.1‖ = 1 := mem_sphere_zero_iff_norm.mp b.2
    have hinner : 2 * ⟪w, a.1⟫ = ‖w‖ ^ 2 := by
      dsimp only [w]
      rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, ha_norm, hb_norm,
        real_inner_comm b.1 a.1]
      ring
    refine ⟨EuclideanGeometry.orthReflection w, ?_⟩
    rw [EuclideanGeometry.orthReflection_apply, hinner, div_self hw_sq_pos.ne', one_smul]
    dsimp only [w]; abel

/-- Canonical basepoint `e₀ = (1, 0, …, 0) ∈ 𝕊ⁿ⁻¹` for `0 < n`. -/
private def baseSpherePt {n : ℕ} (hn : 0 < n) : Sphere n :=
  ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp⟩

/-- The `ℝ≥0∞`-valued spherical integral `∫⁻_{𝕊ⁿ⁻¹} |⟪v, u⟫|^{-1/2} dσ(u)` is independent of
`v ∈ 𝕊ⁿ⁻¹` by orthogonal invariance of `sphereMeasure n`. -/
private lemma lintegral_abs_inner_rpow_neg_half_eq {n : ℕ} (hn : 0 < n) (v : Sphere n) :
    ∫⁻ u : Sphere n, (ENNReal.ofReal |⟪v.1, u.1⟫|) ^ (-(1 / 2 : ℝ)) ∂(sphereMeasure n) =
      ∫⁻ u : Sphere n, (ENNReal.ofReal |⟪(baseSpherePt hn).1, u.1⟫|) ^ (-(1 / 2 : ℝ))
        ∂(sphereMeasure n) := by
  obtain ⟨T, hT⟩ := exists_linearIsometryEquiv_map_eq (baseSpherePt hn) v
  let eT := sphereHomeomorphOfLinearIsometryEquiv T
  have hmp := measurePreserving_sphere_of_linearIsometryEquiv T
  have h1 := hmp.lintegral_comp_emb eT.measurableEmbedding
    (fun u : Sphere n => (ENNReal.ofReal |⟪v.1, u.1⟫|) ^ (-(1 / 2 : ℝ)))
  rw [← h1]
  refine lintegral_congr fun u => ?_
  have hinn : ⟪v.1, (eT u).1⟫ = ⟪(baseSpherePt hn).1, u.1⟫ := by
    change ⟪v.1, T u.1⟫ = ⟪(baseSpherePt hn).1, u.1⟫
    rw [← hT, T.inner_map_map]
  rw [hinn]

/-- For `2 ≤ n` and any `v ∈ 𝕊ⁿ⁻¹`, `∫⁻_{𝕊ⁿ⁻¹} |⟪v, u⟫|^{-1/2} dσ(u) < ⊤`. -/
private lemma lintegral_abs_inner_rpow_neg_half_lt_top {n : ℕ} (hn2 : 2 ≤ n) (v : Sphere n) :
    ∫⁻ u : Sphere n, (ENNReal.ofReal |⟪v.1, u.1⟫|) ^ (-(1 / 2 : ℝ)) ∂(sphereMeasure n) < ⊤ := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hv_norm : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  -- Integrate `H(y) = 1_{1/2 < ‖y‖ < 1} · |⟪v, ‖y‖⁻¹ • y⟫|^{-1/2}` over `E n` in two ways.
  let annE : Set (E n) := {y : E n | 1 / 2 < ‖y‖} ∩ {y : E n | ‖y‖ < 1}
  have hannE_meas : MeasurableSet annE :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  let H : E n → ℝ≥0∞ := fun y =>
    Set.indicator annE
      (fun y => (ENNReal.ofReal |⟪v.1, ‖y‖⁻¹ • y⟫|) ^ (-(1 / 2 : ℝ))) y
  have hH_meas : Measurable H := by
    refine Measurable.indicator ?_ hannE_meas
    have hinner : Measurable (fun y : E n => ⟪v.1, ‖y‖⁻¹ • y⟫) :=
      Continuous.measurable (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id) |>.comp
        (continuous_norm.measurable.inv.smul measurable_id)
    exact ((continuous_abs.measurable.comp hinner).ennreal_ofReal).pow_const _
  -- Step 1: Upper bound `∫⁻ y, H y ∂volume < ⊤` by orthogonal slicing along `v`.
  have hH_lt_top : ∫⁻ y : E n, H y ∂(volume : Measure (E n)) < ⊤ := by
    rw [TauCeti.lintegral_eq_lintegral_lintegral_line v.1 hv_norm hH_meas.aemeasurable]
    let W := (ℝ ∙ v.1)ᗮ
    -- 1D integral `∫⁻ t in (-1, 1), (ofReal |t|)^{-1/2} dt < ⊤`.
    have h1D_lt_top :
        ∫⁻ t in Set.Ioo (-1 : ℝ) 1, (ENNReal.ofReal |t|) ^ (-(1 / 2 : ℝ)) ∂volume < ⊤ := by
      have h01 : ∫⁻ t in Set.Ioo (0 : ℝ) 1, (ENNReal.ofReal |t|) ^ (-(1 / 2 : ℝ)) ∂volume < ⊤ := by
        have hint_ii : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 0 1 :=
          intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
        have hint_Ioc : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) volume :=
          hint_ii.1
        have hint_Ioo : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 1) volume :=
          hint_Ioc.mono_set Set.Ioo_subset_Ioc_self
        have hfin : ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) ∂volume < ⊤ := by
          have h1 := hint_Ioo.2
          rw [HasFiniteIntegral] at h1
          refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo fun t ht => ?_) h1
          have hnn : 0 ≤ t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ht.1.le _
          rw [Real.eNorm_of_nonneg hnn]
        refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_) hfin
        rw [abs_of_pos ht.1, ENNReal.ofReal_rpow_of_pos ht.1]
      have hneg01 : ∫⁻ t in Set.Ioo (-1 : ℝ) 0, (ENNReal.ofReal |t|) ^ (-(1 / 2 : ℝ)) ∂volume =
          ∫⁻ t in Set.Ioo (0 : ℝ) 1, (ENNReal.ofReal |t|) ^ (-(1 / 2 : ℝ)) ∂volume := by
        have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
        have hpre : Neg.neg ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (-1 : ℝ) 0 := by
          ext t; simp only [Set.mem_preimage, Set.mem_Ioo]
          constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        have h1 := setLIntegral_map (μ := (volume : Measure ℝ)) (s := Set.Ioo (0 : ℝ) 1)
          measurableSet_Ioo (f := fun t : ℝ => (ENNReal.ofReal |t|) ^ (-(1 / 2 : ℝ)))
          (continuous_abs.measurable.ennreal_ofReal.pow_const _) measurable_neg
        rw [hmp.map_eq, hpre] at h1
        rw [h1]
        exact setLIntegral_congr_fun measurableSet_Ioo fun t _ => by rw [abs_neg]
      have hsub : Set.Ioo (-1 : ℝ) 1 ⊆ (Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) 1) ∪ {(0 : ℝ)} := by
        intro t ht
        rcases lt_trichotomy t 0 with h | rfl | h
        · exact Or.inl (Or.inl ⟨ht.1, h⟩)
        · exact Or.inr rfl
        · exact Or.inl (Or.inr ⟨h, ht.2⟩)
      calc ∫⁻ t in Set.Ioo (-1 : ℝ) 1, (ENNReal.ofReal |t|) ^ (-(1 / 2 : ℝ)) ∂volume
          ≤ ∫⁻ t in (Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) 1) ∪ {(0 : ℝ)},
              (ENNReal.ofReal |t|) ^ (-(1 / 2 : ℝ)) ∂volume := lintegral_mono_set hsub
        _ ≤ (∫⁻ t in Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) 1,
              (ENNReal.ofReal |t|) ^ (-(1 / 2 : ℝ)) ∂volume) +
            (∫⁻ t in {(0 : ℝ)}, (ENNReal.ofReal |t|) ^ (-(1 / 2 : ℝ)) ∂volume) :=
              lintegral_union_le _ _ _
        _ ≤ (∫⁻ t in Set.Ioo (-1 : ℝ) 0, (ENNReal.ofReal |t|) ^ (-(1 / 2 : ℝ)) ∂volume) +
            (∫⁻ t in Set.Ioo (0 : ℝ) 1, (ENNReal.ofReal |t|) ^ (-(1 / 2 : ℝ)) ∂volume) + 0 := by
              have h0 : ∫⁻ t in {(0 : ℝ)}, (ENNReal.ofReal |t|) ^ (-(1 / 2 : ℝ)) ∂volume = 0 := by
                rw [Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure]
              rw [h0]
              exact add_le_add_left (lintegral_union_le _ _ _) _
        _ = (∫⁻ t in Set.Ioo (0 : ℝ) 1, (ENNReal.ofReal |t|) ^ (-(1 / 2 : ℝ)) ∂volume) +
            (∫⁻ t in Set.Ioo (0 : ℝ) 1, (ENNReal.ofReal |t|) ^ (-(1 / 2 : ℝ)) ∂volume) := by
              rw [add_zero, hneg01]
        _ < ⊤ := ENNReal.add_lt_top.mpr ⟨h01, h01⟩
    set I1D : ℝ≥0∞ := ∫⁻ t in Set.Ioo (-1 : ℝ) 1, (ENNReal.ofReal |t|) ^ (-(1 / 2 : ℝ)) ∂volume
    have hpt : ∀ w : W,
        ∫⁻ t : ℝ, H ((w : E n) + t • v.1) ∂volume ≤
          Set.indicator (Metric.ball (0 : W) 1) (fun _ => I1D) w := by
      intro w
      have hworth : ⟪(w : E n), v.1⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2
      by_cases hw : w ∈ Metric.ball (0 : W) 1
      · rw [Set.indicator_of_mem hw]
        calc ∫⁻ t : ℝ, H ((w : E n) + t • v.1) ∂volume
            ≤ ∫⁻ t : ℝ, Set.indicator (Set.Ioo (-1 : ℝ) 1)
                (fun t => (ENNReal.ofReal |t|) ^ (-(1 / 2 : ℝ))) t ∂volume := by
              refine lintegral_mono fun t => ?_
              dsimp only [H]
              by_cases hmem : (w : E n) + t • v.1 ∈ annE
              · rw [Set.indicator_of_mem hmem]
                have hgt : 1 / 2 < ‖(w : E n) + t • v.1‖ := hmem.1
                have hlt : ‖(w : E n) + t • v.1‖ < 1 := hmem.2
                have hsq : ‖(w : E n) + t • v.1‖ ^ 2 = ‖(w : E n)‖ ^ 2 + t ^ 2 := by
                  rw [norm_add_sq_real, real_inner_smul_right, hworth, mul_zero, mul_zero,
                    add_zero, norm_smul, Real.norm_eq_abs, hv_norm, mul_one, sq_abs]
                have ht_Ioo : t ∈ Set.Ioo (-1 : ℝ) 1 := by
                  have hlt1 : t ^ 2 < 1 := by
                    have h1 : ‖(w : E n) + t • v.1‖ ^ 2 < 1 := by
                      nlinarith [norm_nonneg ((w : E n) + t • v.1)]
                    nlinarith [sq_nonneg ‖(w : E n)‖]
                  exact ⟨by nlinarith, by nlinarith⟩
                rw [Set.indicator_of_mem ht_Ioo]
                have hinner : ⟪v.1, ‖(w : E n) + t • v.1‖⁻¹ • ((w : E n) + t • v.1)⟫ =
                    ‖(w : E n) + t • v.1‖⁻¹ * t := by
                  have hworth' : ⟪v.1, (w : E n)⟫ = 0 :=
                    Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
                  rw [real_inner_smul_right, inner_add_right, hworth', zero_add,
                    real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
                rw [hinner, abs_mul, abs_of_pos (inv_pos.mpr (by linarith : 0 < ‖(w : E n) + t • v.1‖))]
                have hge : |t| ≤ ‖(w : E n) + t • v.1‖⁻¹ * |t| := by
                  have hinv : 1 ≤ ‖(w : E n) + t • v.1‖⁻¹ :=
                    (one_le_inv₀ (by linarith)).mpr hlt.le
                  nlinarith [abs_nonneg t]
                exact ENNReal.rpow_le_rpow_of_nonpos (ENNReal.ofReal_le_ofReal hge) (by norm_num)
              · rw [Set.indicator_of_notMem hmem]; exact bot_le
          _ = I1D := lintegral_indicator measurableSet_Ioo _
      · rw [Set.indicator_of_notMem hw]
        have hzero : ∀ t : ℝ, H ((w : E n) + t • v.1) = 0 := fun t => by
          dsimp only [H]
          refine Set.indicator_of_notMem ?_ _
          intro hmem
          apply hw
          rw [Metric.mem_ball, dist_zero_right]
          have hlt : ‖(w : E n) + t • v.1‖ < 1 := hmem.2
          have hsq : ‖(w : E n) + t • v.1‖ ^ 2 = ‖(w : E n)‖ ^ 2 + t ^ 2 := by
            rw [norm_add_sq_real, real_inner_smul_right, hworth, mul_zero, mul_zero,
              add_zero, norm_smul, Real.norm_eq_abs, hv_norm, mul_one, sq_abs]
          have h1 : ‖(w : E n)‖ ^ 2 < 1 := by
            nlinarith [norm_nonneg ((w : E n) + t • v.1), sq_nonneg t]
          change ‖(w : E n)‖ < 1
          nlinarith [norm_nonneg (w : E n)]
        simp [hzero]
    calc ∫⁻ w : W, ∫⁻ t : ℝ, H ((w : E n) + t • v.1) ∂volume ∂(volume : Measure W)
        ≤ ∫⁻ w : W, Set.indicator (Metric.ball (0 : W) 1) (fun _ => I1D) w ∂(volume : Measure W) :=
          lintegral_mono hpt
      _ = I1D * (volume : Measure W) (Metric.ball (0 : W) 1) := by
          rw [lintegral_indicator Metric.isOpen_ball.measurableSet, setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top h1D_lt_top measure_ball_lt_top
  -- Step 2: Factor `∫⁻ y, H y ∂volume = (∫⁻ u, |⟪v, u⟫|^{-1/2} dσ) * volumeIoiPow (n - 1) annI`.
  let eE := homeomorphUnitSphereProd (E n)
  let hmpE := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure (E n))
  let annI : Set (Set.Ioi (0 : ℝ)) :=
    {r : Set.Ioi (0 : ℝ) | 1 / 2 < r.1} ∩ {r : Set.Ioi (0 : ℝ) | r.1 < 1}
  have hannI_meas : MeasurableSet annI :=
    (isOpen_lt continuous_const continuous_subtypeVal).measurableSet.inter
      (isOpen_lt continuous_subtypeVal continuous_const).measurableSet
  let G : Sphere n × Set.Ioi (0 : ℝ) → ℝ≥0∞ := fun p =>
    (ENNReal.ofReal |⟪v.1, p.1.1⟫|) ^ (-(1 / 2 : ℝ)) *
      Set.indicator annI (1 : Set.Ioi (0 : ℝ) → ℝ≥0∞) p.2
  have hG1_meas : Measurable (fun u : Sphere n =>
      (ENNReal.ofReal |⟪v.1, u.1⟫|) ^ (-(1 / 2 : ℝ))) :=
    (((Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal).abs).measurable.ennreal_ofReal).pow_const _
  have hG_meas : Measurable G :=
    (hG1_meas.comp measurable_fst).mul ((measurable_const.indicator hannI_meas).comp measurable_snd)
  have hH_factor : ∫⁻ y : E n, H y ∂(volume : Measure (E n)) =
      (∫⁻ u : Sphere n, (ENNReal.ofReal |⟪v.1, u.1⟫|) ^ (-(1 / 2 : ℝ)) ∂(sphereMeasure n)) *
      Measure.volumeIoiPow (n - 1) annI := by
    have hcomp_eq : ∀ y : ({(0 : E n)}ᶜ : Set (E n)), G (eE y) = H y.1 := by
      intro y
      have h1 : (eE y).2.1 = ‖y.1‖ := homeomorphUnitSphereProd_apply_snd_coe (E n) y
      have h2 : ((eE y).1 : E n) = ‖y.1‖⁻¹ • y.1 := by simp [eE, homeomorphUnitSphereProd]
      dsimp only [G, H]
      by_cases hy : y.1 ∈ annE
      · have hr : (eE y).2 ∈ annI := ⟨by change 1 / 2 < (eE y).2.1; rw [h1]; exact hy.1,
          by change (eE y).2.1 < 1; rw [h1]; exact hy.2⟩
        rw [Set.indicator_of_mem hr, Set.indicator_of_mem hy, Pi.one_apply, mul_one, h2]
      · have hr : (eE y).2 ∉ annI := fun h => hy ⟨by
          change 1 / 2 < ‖y.1‖; rw [← h1]; exact h.1, by
          change ‖y.1‖ < 1; rw [← h1]; exact h.2⟩
        rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem hy, mul_zero]
    have hcompl : ∫⁻ y : E n, H y ∂(volume : Measure (E n)) =
        ∫⁻ y : ({(0 : E n)}ᶜ : Set (E n)), H y.1
          ∂(Measure.comap Subtype.val (volume : Measure (E n))) := by
      rw [lintegral_subtype_comap (measurableSet_singleton (0 : E n)).compl]
      have : Nontrivial (E n) := nontrivial_E_of_pos hn
      have hae : (({(0 : E n)}ᶜ : Set (E n)) : Set (E n)) =ᵐ[volume] Set.univ :=
        ae_eq_univ.mpr (by rw [compl_compl]; exact measure_singleton 0)
      rw [Measure.restrict_congr_set hae, Measure.restrict_univ]
    rw [hcompl]
    simp_rw [← hcomp_eq]
    rw [hmpE.lintegral_comp_emb eE.measurableEmbedding G, finrank_euclideanSpace_fin,
      lintegral_prod G hG_meas.aemeasurable]
    have hinner : ∀ u : Sphere n,
        ∫⁻ r : Set.Ioi (0 : ℝ), G (u, r) ∂(Measure.volumeIoiPow (n - 1)) =
          (ENNReal.ofReal |⟪v.1, u.1⟫|) ^ (-(1 / 2 : ℝ)) *
            Measure.volumeIoiPow (n - 1) annI := fun u => by
      dsimp only [G]
      rw [lintegral_const_mul _ (measurable_one.indicator hannI_meas),
        lintegral_indicator_one hannI_meas]
    simp_rw [hinner]
    rw [lintegral_mul_const _ hG1_meas]
    rfl
  -- Step 3: `0 < Measure.volumeIoiPow (n - 1) annI`, so the spherical factor is `< ⊤`.
  have hrad_pos : 0 < Measure.volumeIoiPow (n - 1) annI := by
    rw [Measure.volumeIoiPow, withDensity_apply _ hannI_meas]
    have hlow : ∫⁻ r in annI, ENNReal.ofReal ((1 / 2 : ℝ) ^ (n - 1))
        ∂(Measure.comap Subtype.val volume) ≤
        ∫⁻ r in annI, ENNReal.ofReal (r.1 ^ (n - 1)) ∂(Measure.comap Subtype.val volume) :=
      setLIntegral_mono' hannI_meas fun r hr =>
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by norm_num) hr.1.le (n - 1))
    refine lt_of_lt_of_le ?_ hlow
    rw [setLIntegral_const, comap_subtypeVal_apply measurableSet_Ioi]
    have himg : (Subtype.val '' annI : Set ℝ) = Set.Ioo (1 / 2 : ℝ) 1 := by
      ext x; simp only [Set.mem_image, annI, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo]
      exact ⟨by rintro ⟨r, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩,
        fun ⟨h1, h2⟩ => ⟨⟨x, Set.mem_Ioi.mpr (by linarith)⟩, ⟨h1, h2⟩, rfl⟩⟩
    rw [himg, Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  rw [hH_factor] at hH_lt_top
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.top_mul hrad_pos.ne'] at hH_lt_top
  exact lt_irrefl ⊤ hH_lt_top

/-- Universal constant `C_half(n) = ∫_{𝕊ⁿ⁻¹} |⟪e₀, u⟫|^{-1/2} dσ(u) ∈ (0, ∞)` for `2 ≤ n`. -/
private def halfPowerSphereConst {n : ℕ} (hn2 : 2 ≤ n) : ℝ :=
  (∫⁻ u : Sphere n,
    (ENNReal.ofReal |⟪(baseSpherePt (Nat.lt_of_lt_of_le (by decide) hn2)).1, u.1⟫|) ^ (-(1 / 2 : ℝ))
    ∂(sphereMeasure n)).toReal

private lemma halfPowerSphereConst_pos {n : ℕ} (hn2 : 2 ≤ n) :
    0 < halfPowerSphereConst hn2 := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hlt := lintegral_abs_inner_rpow_neg_half_lt_top hn2 (baseSpherePt hn)
  have hge : (sphereMeasure n) Set.univ ≤
      ∫⁻ u : Sphere n, (ENNReal.ofReal |⟪(baseSpherePt hn).1, u.1⟫|) ^ (-(1 / 2 : ℝ))
        ∂(sphereMeasure n) := by
    calc (sphereMeasure n) Set.univ
        = ∫⁻ _ : Sphere n, (1 : ℝ≥0∞) ∂(sphereMeasure n) := by rw [lintegral_one]
      _ ≤ ∫⁻ u : Sphere n, (ENNReal.ofReal |⟪(baseSpherePt hn).1, u.1⟫|) ^ (-(1 / 2 : ℝ))
            ∂(sphereMeasure n) := lintegral_mono fun u => by
          have hle1 : |⟪(baseSpherePt hn).1, u.1⟫| ≤ 1 := by
            have := abs_real_inner_le_norm (baseSpherePt hn).1 u.1
            rwa [mem_sphere_zero_iff_norm.mp (baseSpherePt hn).2,
              mem_sphere_zero_iff_norm.mp u.2, mul_one] at this
          calc (1 : ℝ≥0∞) = (ENNReal.ofReal 1) ^ (-(1 / 2 : ℝ)) := by simp
            _ ≤ (ENNReal.ofReal |⟪(baseSpherePt hn).1, u.1⟫|) ^ (-(1 / 2 : ℝ)) :=
                ENNReal.rpow_le_rpow_of_nonpos (ENNReal.ofReal_le_ofReal hle1) (by norm_num)
  have hpos_univ : 0 < (sphereMeasure n) Set.univ := by
    have h := sphereMeasure_real_univ_pos hn
    rw [measureReal_def] at h
    exact ENNReal.toReal_pos_iff.mp h |>.1
  exact ENNReal.toReal_pos (hpos_univ.trans_le hge).ne' hlt.ne

/-- For every `v ∈ 𝕊ⁿ⁻¹`, `⟪v, u⟫ ≠ 0` for `σ`-almost every `u ∈ 𝕊ⁿ⁻¹`. -/
private lemma ae_inner_ne_zero_sphere {n : ℕ} (hn2 : 2 ≤ n) (v : Sphere n) :
    ∀ᵐ u ∂(sphereMeasure n), ⟪v.1, u.1⟫ ≠ 0 := by
  have hlt := lintegral_abs_inner_rpow_neg_half_lt_top hn2 v
  filter_upwards [ae_lt_top
    (((Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal).abs.measurable.ennreal_ofReal).pow_const _)
    hlt.ne] with u hu h0
  simp only [h0, abs_zero, ENNReal.ofReal_zero] at hu
  rw [ENNReal.zero_rpow_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)] at hu
  exact lt_irrefl ⊤ hu

/-- For every `v ∈ 𝕊ⁿ⁻¹` and `δ > 0`, the equatorial band `{|⟪v, u⟫| ≤ δ}` has spherical
measure at most `C_half(n) · √δ`. -/
private lemma sphereMeasure_real_abs_inner_le {n : ℕ} (hn2 : 2 ≤ n) (v : Sphere n)
    {δ : ℝ} (hδ : 0 < δ) :
    (sphereMeasure n).real {u : Sphere n | |⟪v.1, u.1⟫| ≤ δ} ≤
      halfPowerSphereConst hn2 * δ ^ (1 / 2 : ℝ) := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  let S : Set (Sphere n) := {u : Sphere n | |⟪v.1, u.1⟫| ≤ δ}
  have hS_meas : MeasurableSet S :=
    (isClosed_le (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal).abs
      continuous_const).measurableSet
  have hpt : ∀ u ∈ S, ENNReal.ofReal (δ ^ (-(1 / 2 : ℝ))) ≤
      (ENNReal.ofReal |⟪v.1, u.1⟫|) ^ (-(1 / 2 : ℝ)) := fun u hu => by
    rw [← ENNReal.ofReal_rpow_of_pos hδ]
    exact ENNReal.rpow_le_rpow_of_nonpos (ENNReal.ofReal_le_ofReal hu) (by norm_num)
  have hmarkov : ENNReal.ofReal (δ ^ (-(1 / 2 : ℝ))) * sphereMeasure n S ≤
      ∫⁻ u : Sphere n, (ENNReal.ofReal |⟪v.1, u.1⟫|) ^ (-(1 / 2 : ℝ)) ∂(sphereMeasure n) := by
    calc ENNReal.ofReal (δ ^ (-(1 / 2 : ℝ))) * sphereMeasure n S
        = ∫⁻ _ in S, ENNReal.ofReal (δ ^ (-(1 / 2 : ℝ))) ∂(sphereMeasure n) :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ u in S, (ENNReal.ofReal |⟪v.1, u.1⟫|) ^ (-(1 / 2 : ℝ)) ∂(sphereMeasure n) :=
          setLIntegral_mono' hS_meas hpt
      _ ≤ ∫⁻ u : Sphere n, (ENNReal.ofReal |⟪v.1, u.1⟫|) ^ (-(1 / 2 : ℝ)) ∂(sphereMeasure n) :=
          setLIntegral_le_lintegral _ _
  rw [lintegral_abs_inner_rpow_neg_half_eq hn v] at hmarkov
  have hlt := lintegral_abs_inner_rpow_neg_half_lt_top hn2 (baseSpherePt hn)
  have hreal := ENNReal.toReal_mono hlt.ne hmarkov
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hδ.le _)] at hreal
  change δ ^ (-(1 / 2 : ℝ)) * (sphereMeasure n).real S ≤ halfPowerSphereConst hn2 at hreal
  have hmul := mul_le_mul_of_nonneg_right hreal (Real.rpow_nonneg hδ.le (1 / 2 : ℝ))
  have hcancel : δ ^ (-(1 / 2 : ℝ)) * (sphereMeasure n).real S * δ ^ (1 / 2 : ℝ) =
      (sphereMeasure n).real S := by
    calc δ ^ (-(1 / 2 : ℝ)) * (sphereMeasure n).real S * δ ^ (1 / 2 : ℝ)
        = (δ ^ (-(1 / 2 : ℝ)) * δ ^ (1 / 2 : ℝ)) * (sphereMeasure n).real S := by ring
      _ = (sphereMeasure n).real S := by
          rw [← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero, one_mul]
  rwa [hcancel] at hmul

/-- Integrability and uniform integral bound for `u ↦ |⟪v, u⟫|^{-1/2}` on `𝕊ⁿ⁻¹`. -/
private lemma integrable_and_integral_abs_inner_rpow_neg_half {n : ℕ} (hn2 : 2 ≤ n) (v : Sphere n) :
    Integrable (fun u : Sphere n => |⟪v.1, u.1⟫| ^ (-(1 / 2 : ℝ))) (sphereMeasure n) ∧
    ∫ u : Sphere n, |⟪v.1, u.1⟫| ^ (-(1 / 2 : ℝ)) ∂(sphereMeasure n) ≤
      halfPowerSphereConst hn2 := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hmeas : AEStronglyMeasurable (fun u : Sphere n => |⟪v.1, u.1⟫| ^ (-(1 / 2 : ℝ)))
      (sphereMeasure n) :=
    ((Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal).abs.measurable.pow_const _).aestronglyMeasurable
  have hle_enn : ∫⁻ u : Sphere n, ENNReal.ofReal (|⟪v.1, u.1⟫| ^ (-(1 / 2 : ℝ))) ∂(sphereMeasure n) ≤
      ∫⁻ u : Sphere n, (ENNReal.ofReal |⟪v.1, u.1⟫|) ^ (-(1 / 2 : ℝ)) ∂(sphereMeasure n) := by
    refine lintegral_mono fun u => ?_
    by_cases h0 : ⟪v.1, u.1⟫ = 0
    · simp only [h0, abs_zero, Real.zero_rpow (by norm_num : -(1 / 2 : ℝ) ≠ 0),
        ENNReal.ofReal_zero]; exact bot_le
    · rw [ENNReal.ofReal_rpow_of_pos (abs_pos.mpr h0)]
  have hlt := lintegral_abs_inner_rpow_neg_half_lt_top hn2 v
  have hint : Integrable (fun u : Sphere n => |⟪v.1, u.1⟫| ^ (-(1 / 2 : ℝ))) (sphereMeasure n) := by
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt ?_ (hle_enn.trans_lt hlt)
    refine lintegral_mono fun u => ?_
    rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  refine ⟨hint, ?_⟩
  rw [lintegral_abs_inner_rpow_neg_half_eq hn v] at hle_enn
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun u => Real.rpow_nonneg (abs_nonneg _) _)] at hle_enn
  have hreal := ENNReal.toReal_mono
    (lintegral_abs_inner_rpow_neg_half_lt_top hn2 (baseSpherePt hn)).ne hle_enn
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun u => Real.rpow_nonneg (abs_nonneg _) _)] at hreal

/-! ### John's ellipsoid wrapper for `ConvexBody (E n)` -/

/-- Every `M ∈ 𝒦_o` (`0 < n`) admits a center `c ∈ int M` and an origin-centered ellipsoid
`E_body = T(B)` (`T ∈ GL(n)`) with `E_body ⊆ M - c ⊆ n • E_body` and
`V(E_body) · V(E_body°) = V(B)²`. -/
lemma exists_john_ellipsoid_body {n : ℕ} (hn : 0 < n) {M : ConvexBody (E n)}
    (hM : HasOriginInInterior M) :
    ∃ (c : E n) (T : E n ≃ₗ[ℝ] E n),
      let E_body := linearImage (T : E n →ₗ[ℝ] E n) (unitBall n)
      c ∈ interior (M : Set (E n)) ∧
      HasOriginInInterior E_body ∧
      IsOriginSymmetric E_body ∧
      E_body ≤ translate M (-c) ∧
      translate M (-c) ≤ (n : ℝ) • E_body ∧
      vol E_body * vol (polarBody E_body (hasOriginInInterior_linearImage (hasOriginInInterior_unitBall n))) =
        (vol (unitBall n)) ^ 2 := by
  have : Nontrivial (E n) := nontrivial_E_of_pos hn
  obtain ⟨e, hball, houter, _⟩ :=
    Convex.exists_affineEquiv_john_ellipsoid M.convex M.isCompact ⟨0, hM⟩
  rw [finrank_euclideanSpace_fin] at houter
  let c : E n := e.symm 0
  let T : E n ≃ₗ[ℝ] E n := e.symm.linear
  have he_symm : ∀ z : E n, e.symm z = T z + c := fun z => by
    have h1 := e.symm.map_vadd 0 z
    simp only [vadd_eq_add, add_zero] at h1
    exact h1
  let E_body : ConvexBody (E n) := linearImage (T : E n →ₗ[ℝ] E n) (unitBall n)
  have hE_int : HasOriginInInterior E_body :=
    hasOriginInInterior_linearImage (hasOriginInInterior_unitBall n)
  have hE_sym : IsOriginSymmetric E_body := by
    rintro y ⟨x, hx, rfl⟩
    exact ⟨-x, isOriginSymmetric_unitBall n x hx, map_neg T x⟩
  have hE_sub : E_body ≤ translate M (-c) := by
    rintro y ⟨x, hx, rfl⟩
    change T x ∈ translate M (-c)
    rw [mem_translate, sub_neg_eq_add]
    have hxB : x ∈ Metric.closedBall (0 : E n) 1 := hx
    obtain ⟨m, hmM, hmx⟩ := hball hxB
    have heq : T x + c = m := by rw [← he_symm x, ← hmx, e.symm_apply_apply]
    rwa [heq]
  have hc_int : c ∈ interior (M : Set (E n)) := by
    have himg : (translate M (-c) : Set (E n)) = (Homeomorph.addRight (-c)) '' (M : Set (E n)) := by
      ext z
      simp only [Set.mem_image, Homeomorph.coe_addRight, SetLike.mem_coe, mem_translate]
      exact ⟨fun hz => ⟨z - (-c), hz, sub_add_cancel _ _⟩,
        fun ⟨y, hy, h⟩ => by rw [← h, add_sub_cancel_right]; exact hy⟩
    have h0_int : (0 : E n) ∈ interior (translate M (-c) : Set (E n)) :=
      interior_mono hE_sub hE_int
    rw [himg, ← (Homeomorph.addRight (-c)).image_interior] at h0_int
    obtain ⟨z, hz, hz0⟩ := h0_int
    have hzc : z = c := by
      change z + (-c) = 0 at hz0
      calc z = (z + (-c)) + c := by abel
        _ = c := by rw [hz0, zero_add]
    rwa [← hzc]
  have hsub_nE : translate M (-c) ≤ (n : ℝ) • E_body := by
    intro y hy
    rw [mem_translate, sub_neg_eq_add] at hy
    have he_mem : e (y + c) ∈ Metric.closedBall (0 : E n) n := houter ⟨y + c, hy, rfl⟩
    have hy_eq : T (e (y + c)) = y := by
      have h1 := he_symm (e (y + c))
      rw [e.symm_apply_apply] at h1
      exact add_right_cancel h1.symm
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine ⟨(n : ℝ)⁻¹ • y, ?_, by dsimp only; rw [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]⟩
    refine ⟨(n : ℝ)⁻¹ • e (y + c), ?_, by
      change T ((n : ℝ)⁻¹ • e (y + c)) = (n : ℝ)⁻¹ • y
      rw [map_smul, hy_eq]⟩
    change (n : ℝ)⁻¹ • e (y + c) ∈ Metric.closedBall (0 : E n) 1
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), inv_mul_le_one₀ hn_pos]
    rwa [Metric.mem_closedBall, dist_zero_right] at he_mem
  have hprod : vol E_body * vol (polarBody E_body hE_int) = (vol (unitBall n)) ^ 2 := by
    have h1 := Convex.polarVolumeProduct_image_linearEquiv T (unitBall n : Set (E n))
    rw [Convex.polarVolumeProduct_def, Convex.polarVolumeProduct_def] at h1
    have hpolE : InnerProductSpace.oneSidedPolar ((T : E n → E n) '' (unitBall n : Set (E n))) =
        (polarBody E_body hE_int : Set (E n)) := by
      rw [polarBody_eq_paperLib,
        show (E_body.polarBody hE_int : Set (E n)) =
          InnerProductSpace.oneSidedPolar (E_body : Set (E n)) from
          ConvexBody.coe_polarBody E_body hE_int]
      rfl
    have hpolB : InnerProductSpace.oneSidedPolar (unitBall n : Set (E n)) = (unitBall n : Set (E n)) := by
      change InnerProductSpace.oneSidedPolar (Metric.closedBall (0 : E n) 1) =
        Metric.closedBall (0 : E n) 1
      rw [InnerProductSpace.oneSidedPolar_closedBall one_pos, inv_one]
    rw [hpolE, hpolB] at h1
    change vol E_body * vol (polarBody E_body hE_int) = vol (unitBall n) * vol (unitBall n) at h1
    rw [h1, sq]
  exact ⟨c, T, hc_int, hE_int, hE_sym, hE_sub, hsub_nE, hprod⟩

/-! ### Uniform upper $C^0$ support-function bounds (`[Ivaki2016, Lemma 6.1]`) -/

/-- Case `0 < p < 1`: uniform upper support-function bound from `vol M ≤ V₀` and
`A₀ ≤ functionalA p φ M`. -/
private lemma exists_upper_bound_pos_p {n : ℕ} (hn2 : 2 ≤ n) {p : ℝ} (hp0 : 0 < p)
    (φ : PosContSphere n) {V₀ A₀ : ℝ} (hV₀ : 0 < V₀) (hA₀ : 0 < A₀) :
    ∃ b > 0, ∀ {M : ConvexBody (E n)}, HasOriginInInterior M →
      vol M ≤ V₀ → A₀ ≤ functionalA p φ M →
      ∀ u : Sphere n, supportOnSphere M u ≤ b := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨_, Mφ, hmφ, hφ_bnds⟩ := φ.exists_bounds hn
  have hMφ : 0 < Mφ := hmφ.trans_le ((hφ_bnds (baseSpherePt hn)).1.trans (hφ_bnds (baseSpherePt hn)).2)
  -- Positive constant `c_p = ∫_{𝕊ⁿ⁻¹} max(⟪e₀, u⟫, 0)^p dσ > 0`.
  let e₀ := baseSpherePt hn
  let cp : ℝ := ∫ u : Sphere n, (max ⟪e₀.1, u.1⟫ 0) ^ p ∂(sphereMeasure n)
  have hcp_pos : 0 < cp := by
    let g : Sphere n → ℝ := fun u => (max ⟪e₀.1, u.1⟫ 0) ^ p
    have hg_cont : Continuous g :=
      ((Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal).max continuous_const).rpow_const
        fun _ => Or.inr hp0.le
    have hg_pos_e₀ : 0 < g e₀ := by
      dsimp only [g]
      have h1 : ⟪e₀.1, e₀.1⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp e₀.2, one_pow]
      rw [h1, max_eq_left zero_le_one, Real.one_rpow]; exact one_pos
    let U : Set (Sphere n) := {u : Sphere n | g e₀ / 2 < g u}
    have hU_open : IsOpen U := isOpen_lt continuous_const hg_cont
    have hU_ne : U.Nonempty := ⟨e₀, half_lt_self hg_pos_e₀⟩
    have hU_pos : 0 < (sphereMeasure n).real U :=
      ENNReal.toReal_pos (hU_open.measure_pos (sphereMeasure n) hU_ne).ne' (measure_ne_top _ _)
    have hlow : (g e₀ / 2) * (sphereMeasure n).real U ≤ cp := by
      calc (g e₀ / 2) * (sphereMeasure n).real U
          = ∫ u in U, (g e₀ / 2) ∂(sphereMeasure n) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ u in U, g u ∂(sphereMeasure n) :=
            setIntegral_mono_on (integrable_const _).integrableOn
              (integrable_of_continuous_sphere hg_cont).integrableOn hU_open.measurableSet
              fun u hu => le_of_lt hu
        _ ≤ ∫ u : Sphere n, g u ∂(sphereMeasure n) :=
            setIntegral_le_integral (integrable_of_continuous_sphere hg_cont)
              (Eventually.of_forall fun u => Real.rpow_nonneg (le_max_right _ _) p)
    exact (mul_pos (half_pos hg_pos_e₀) hU_pos).trans_le hlow
  let Imax : ℝ := Mφ * (A₀ / V₀) ^ (-p / (n : ℝ))
  let b : ℝ := (Imax / cp) ^ (1 / p)
  have hb_pos : 0 < b := Real.rpow_pos_of_pos
    (div_pos (mul_pos hMφ (Real.rpow_pos_of_pos (div_pos hA₀ hV₀) _)) hcp_pos) _
  refine ⟨b, hb_pos, fun {M} hM hVM hAM u => ?_⟩
  -- Bound `∫ h_M^p dσ ≤ Imax`.
  have hI_pos : 0 < lpSupportIntegral p φ M := lpSupportIntegral_pos hn p φ hM
  have hI_pow : A₀ / V₀ ≤ (lpSupportIntegral p φ M) ^ (-(n : ℝ) / p) := by
    simp only [functionalA, hp0.ne', ↓reduceIte] at hAM
    have h1 : A₀ ≤ V₀ * (lpSupportIntegral p φ M) ^ (-(n : ℝ) / p) :=
      hAM.trans (mul_le_mul_of_nonneg_right hVM (Real.rpow_nonneg hI_pos.le _))
    exact (div_le_iff₀ hV₀).mpr (by linarith)
  have hI_le : lpSupportIntegral p φ M ≤ (A₀ / V₀) ^ (-p / (n : ℝ)) := by
    have hpow := Real.rpow_le_rpow_of_nonpos (div_pos hA₀ hV₀) hI_pow
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp0.le) hn_pos.le)
    rw [← Real.rpow_mul hI_pos.le,
      show -(n : ℝ) / p * (-p / (n : ℝ)) = 1 by field_simp [hp0.ne', hn_pos.ne'],
      Real.rpow_one] at hpow
    exact hpow
  have hint_le : ∫ w : Sphere n, (supportOnSphere M w) ^ p ∂(sphereMeasure n) ≤ Imax := by
    have h1 : ∫ w : Sphere n, (supportOnSphere M w) ^ p ∂(sphereMeasure n) ≤
        Mφ * lpSupportIntegral p φ M := by
      rw [lpSupportIntegral, ← integral_const_mul]
      refine integral_mono
        (integrable_of_continuous_sphere ((continuous_supportOnSphere M).rpow_const fun _ => Or.inr hp0.le))
        (integrable_of_continuous_sphere (continuous_const.mul
          (((continuous_supportOnSphere M).rpow_const fun _ => Or.inr hp0.le).div φ.continuous φ.ne_zero)))
        fun w => ?_
      have hpos := Real.rpow_nonneg (supportOnSphere_pos_of_hasOriginInInterior hM w).le p
      rw [mul_div_assoc', le_div_iff₀ (φ.pos w), mul_comm Mφ]
      exact mul_le_mul_of_nonneg_left (hφ_bnds w).2 hpos
    exact h1.trans (mul_le_mul_of_nonneg_left hI_le hMφ.le)
  -- For any `x ∈ M`, `‖x‖ ≤ b`.
  rw [supportOnSphere, supportFn_le_iff]
  intro x hxM
  by_cases hx0 : x = 0
  · rw [hx0, inner_zero_left]; exact hb_pos.le
  · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let v : Sphere n := ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le),
        inv_mul_cancel₀ hxn.ne']⟩
    obtain ⟨T, hT⟩ := exists_linearIsometryEquiv_map_eq e₀ v
    let eT := sphereHomeomorphOfLinearIsometryEquiv T
    have hmp := measurePreserving_sphere_of_linearIsometryEquiv T
    have hrot : ∫ w : Sphere n, (max ⟪x, w.1⟫ 0) ^ p ∂(sphereMeasure n) = ‖x‖ ^ p * cp := by
      have hscale : (fun w : Sphere n => (max ⟪x, w.1⟫ 0) ^ p) =
          fun w => ‖x‖ ^ p * (max ⟪v.1, w.1⟫ 0) ^ p := by
        funext w
        have hx_eq : x = ‖x‖ • v.1 := by
          dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
        conv_lhs => rw [hx_eq, real_inner_smul_left]
        rw [← Real.mul_rpow hxn.le (le_max_right _ _), mul_max_of_nonneg _ _ hxn.le, mul_zero]
      rw [hscale, integral_const_mul]
      congr 1
      have h1 := hmp.integral_comp eT.measurableEmbedding
        (fun w : Sphere n => (max ⟪v.1, w.1⟫ 0) ^ p)
      rw [← h1]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp only
      have hinn : ⟪v.1, ((sphereHomeomorphOfLinearIsometryEquiv T) w).1⟫ = ⟪e₀.1, w.1⟫ := by
        change ⟪v.1, T w.1⟫ = ⟪e₀.1, w.1⟫; rw [← hT, T.inner_map_map]
      rw [hinn]
    have hpt : ∀ w : Sphere n, (max ⟪x, w.1⟫ 0) ^ p ≤ (supportOnSphere M w) ^ p := fun w =>
      Real.rpow_le_rpow (le_max_right _ _)
        (max_le (inner_le_supportFn hxM w.1) (supportOnSphere_pos_of_hasOriginInInterior hM w).le) hp0.le
    have hle_cp : ‖x‖ ^ p * cp ≤ Imax := by
      rw [← hrot]
      exact (integral_mono
        (integrable_of_continuous_sphere
          (((Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal).max continuous_const).rpow_const
            fun _ => Or.inr hp0.le))
        (integrable_of_continuous_sphere ((continuous_supportOnSphere M).rpow_const fun _ => Or.inr hp0.le))
        hpt).trans hint_le
    have hnorm_le : ‖x‖ ≤ b := by
      have h1 : ‖x‖ ^ p ≤ Imax / cp := (le_div_iff₀ hcp_pos).mpr hle_cp
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hxn.le p) h1 (div_nonneg zero_le_one hp0.le)
      rw [← Real.rpow_mul hxn.le, mul_one_div_cancel hp0.ne', Real.rpow_one] at h2
      exact h2
    calc ⟪x, u.1⟫ ≤ ‖x‖ * ‖u.1‖ := real_inner_le_norm x u.1
      _ = ‖x‖ := by rw [mem_sphere_zero_iff_norm.mp u.2, mul_one]
      _ ≤ b := hnorm_le

/-- Helper for `p = 0`: if `M ∈ 𝒦_o` contains `±x` (`x ≠ 0`) and
`∫ (φ u)⁻¹ log (h_M u) dσ ≤ Lmax`, then `‖x‖ ≤ exp((Lmax + (2 / mφ) · C_half) / invIntegral φ)`. -/
private lemma norm_le_of_mem_and_neg_mem_log_integral_le {n : ℕ} (hn2 : 2 ≤ n)
    (φ : PosContSphere n) {mφ : ℝ} (hmφ : 0 < mφ) (hφ_low : ∀ u, mφ ≤ φ u)
    {M : ConvexBody (E n)} (hM : HasOriginInInterior M)
    {Lmax : ℝ} (hL : ∫ u : Sphere n, (φ u)⁻¹ * Real.log (supportOnSphere M u) ∂(sphereMeasure n) ≤ Lmax)
    {x : E n} (hx : x ∈ M) (hnx : -x ∈ M) :
    ‖x‖ ≤ Real.exp ((Lmax + (2 / mφ) * halfPowerSphereConst hn2) / invIntegral φ) := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  by_cases hx0 : x = 0
  · rw [hx0, norm_zero]; exact (Real.exp_pos _).le
  · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let v : Sphere n := ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le),
        inv_mul_cancel₀ hxn.ne']⟩
    obtain ⟨hint_half, hbd_half⟩ := integrable_and_integral_abs_inner_rpow_neg_half hn2 v
    have hlog_ge : ∀ᵐ u ∂(sphereMeasure n),
        (φ u)⁻¹ * Real.log ‖x‖ - (2 / mφ) * |⟪v.1, u.1⟫| ^ (-(1 / 2 : ℝ)) ≤
          (φ u)⁻¹ * Real.log (supportOnSphere M u) := by
      filter_upwards [ae_inner_ne_zero_sphere hn2 v] with u hu
      have habs_pos : 0 < |⟪v.1, u.1⟫| := abs_pos.mpr hu
      have hsupp_ge : ‖x‖ * |⟪v.1, u.1⟫| ≤ supportOnSphere M u := by
        have hx_eq : x = ‖x‖ • v.1 := by
          dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
        have h1 : ‖x‖ * ⟪v.1, u.1⟫ ≤ supportOnSphere M u := by
          have := inner_le_supportFn hx u.1; rwa [hx_eq, real_inner_smul_left] at this
        have h2 : ‖x‖ * (-⟪v.1, u.1⟫) ≤ supportOnSphere M u := by
          have := inner_le_supportFn hnx u.1
          rw [hx_eq, ← neg_smul, real_inner_smul_left] at this
          change ‖x‖ * (-⟪v.1, u.1⟫) ≤ supportFn M u.1; linarith
        rcases le_total 0 ⟪v.1, u.1⟫ with h | h
        · rwa [abs_of_nonneg h]
        · rwa [abs_of_nonpos h]
      have hlog_mono : Real.log ‖x‖ + Real.log |⟪v.1, u.1⟫| ≤ Real.log (supportOnSphere M u) := by
        rw [← Real.log_mul hxn.ne' habs_pos.ne']
        exact Real.log_le_log (mul_pos hxn habs_pos) hsupp_ge
      -- Elementary bound: `log t ≥ -2 * t^{-1/2}` for all `t > 0`.
      have hlog_t : -2 * |⟪v.1, u.1⟫| ^ (-(1 / 2 : ℝ)) ≤ Real.log |⟪v.1, u.1⟫| := by
        have hsq : Real.log (|⟪v.1, u.1⟫| ^ (-(1 / 2 : ℝ))) ≤ |⟪v.1, u.1⟫| ^ (-(1 / 2 : ℝ)) - 1 :=
          Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos habs_pos _)
        rw [Real.log_rpow habs_pos] at hsq
        linarith
      have hinv_le : (φ u)⁻¹ ≤ 1 / mφ := by
        rw [one_div]; exact inv_anti₀ hmφ (hφ_low u)
      have hinv_pos : 0 < (φ u)⁻¹ := inv_pos.mpr (φ.pos u)
      have h1 : (φ u)⁻¹ * (Real.log ‖x‖ - 2 * |⟪v.1, u.1⟫| ^ (-(1 / 2 : ℝ))) ≤
          (φ u)⁻¹ * Real.log (supportOnSphere M u) :=
        mul_le_mul_of_nonneg_left (by linarith) hinv_pos.le
      have h2 : (φ u)⁻¹ * (2 * |⟪v.1, u.1⟫| ^ (-(1 / 2 : ℝ))) ≤
          (2 / mφ) * |⟪v.1, u.1⟫| ^ (-(1 / 2 : ℝ)) := by
        have hrnn := Real.rpow_nonneg habs_pos.le (-(1 / 2 : ℝ))
        calc (φ u)⁻¹ * (2 * |⟪v.1, u.1⟫| ^ (-(1 / 2 : ℝ)))
            ≤ (1 / mφ) * (2 * |⟪v.1, u.1⟫| ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_right hinv_le (mul_nonneg zero_le_two hrnn)
          _ = (2 / mφ) * |⟪v.1, u.1⟫| ^ (-(1 / 2 : ℝ)) := by ring
      linarith
    have hint1 : Integrable (fun u : Sphere n => (φ u)⁻¹ * Real.log ‖x‖) (sphereMeasure n) :=
      integrable_of_continuous_sphere ((φ.continuous.inv₀ φ.ne_zero).mul continuous_const)
    have hint2 : Integrable (fun u : Sphere n => (2 / mφ) * |⟪v.1, u.1⟫| ^ (-(1 / 2 : ℝ)))
        (sphereMeasure n) := hint_half.const_mul (2 / mφ)
    have hint_rhs : Integrable (fun u : Sphere n => (φ u)⁻¹ * Real.log (supportOnSphere M u))
        (sphereMeasure n) :=
      integrable_of_continuous_sphere ((φ.continuous.inv₀ φ.ne_zero).mul
        (Real.continuousOn_log.comp_continuous (continuous_supportOnSphere M) fun u =>
          (supportOnSphere_pos_of_hasOriginInInterior hM u).ne'))
    have hmono := integral_mono_ae (hint1.sub hint2) hint_rhs hlog_ge
    change ∫ u : Sphere n, ((φ u)⁻¹ * Real.log ‖x‖ - (2 / mφ) * |⟪v.1, u.1⟫| ^ (-(1 / 2 : ℝ)))
        ∂(sphereMeasure n) ≤ _ at hmono
    rw [integral_sub hint1 hint2, integral_mul_const, integral_const_mul] at hmono
    change invIntegral φ * Real.log ‖x‖ - (2 / mφ) * _ ≤ _ at hmono
    have hlog_le : Real.log ‖x‖ ≤ (Lmax + (2 / mφ) * halfPowerSphereConst hn2) / invIntegral φ := by
      rw [le_div_iff₀ (invIntegral_pos hn φ)]
      have hmul : (2 / mφ) * ∫ u : Sphere n, |⟪v.1, u.1⟫| ^ (-(1 / 2 : ℝ)) ∂(sphereMeasure n) ≤
          (2 / mφ) * halfPowerSphereConst hn2 :=
        mul_le_mul_of_nonneg_left hbd_half (by positivity)
      linarith
    calc ‖x‖ = Real.exp (Real.log ‖x‖) := (Real.exp_log hxn).symm
      _ ≤ Real.exp ((Lmax + (2 / mφ) * halfPowerSphereConst hn2) / invIntegral φ) :=
          Real.exp_le_exp.mpr hlog_le

/-- Case `p = 0`: uniform upper support-function bound for both symmetric bodies and isotropic
entropy-centered bodies (`φ ≡ 1`, `SatisfiesCentroidCond 0 1 M`). -/
private lemma exists_upper_bound_zero_p {n : ℕ} (hn2 : 2 ≤ n) (φ : PosContSphere n)
    {V₀ A₀ : ℝ} (hV₀ : 0 < V₀) (hA₀ : 0 < A₀) :
    ∃ b > 0, ∀ {M : ConvexBody (E n)}, HasOriginInInterior M →
      vol M ≤ V₀ → A₀ ≤ functionalA 0 φ M →
      (IsOriginSymmetric M ∨ (φ = PosContSphere.one n ∧ SatisfiesCentroidCond 0 φ M)) →
      ∀ u : Sphere n, supportOnSphere M u ≤ b := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨mφ, _, hmφ, hφ_bnds⟩ := φ.exists_bounds hn
  let Lmax : ℝ := -((invIntegral φ / (n : ℝ)) * Real.log (A₀ / V₀))
  let b : ℝ := 2 * Real.exp ((Lmax + (2 / mφ) * halfPowerSphereConst hn2) / invIntegral φ)
  have hb_pos : 0 < b := mul_pos two_pos (Real.exp_pos _)
  refine ⟨b, hb_pos, fun {M} hM hVM hAM hregime u => ?_⟩
  -- Convert `A₀ ≤ functionalA 0 φ M` into `∫ (φ u)⁻¹ log h_M ≤ Lmax`.
  have hL : ∫ w : Sphere n, (φ w)⁻¹ * Real.log (supportOnSphere M w) ∂(sphereMeasure n) ≤ Lmax := by
    have hlog_cont : Continuous (fun w : Sphere n => Real.log (supportOnSphere M w)) :=
      Real.continuousOn_log.comp_continuous (continuous_supportOnSphere M) fun w =>
        (supportOnSphere_pos_of_hasOriginInInterior hM w).ne'
    have hA_eq := functionalA_zero_eq_theta hn φ hM
    rw [hA_eq, integral_thetaMeasure hn φ hlog_cont] at hAM
    have hexp_ge : A₀ / V₀ ≤ Real.exp (-(n : ℝ) *
        ((∫ w : Sphere n, (φ w)⁻¹ * Real.log (supportOnSphere M w) ∂(sphereMeasure n)) /
          invIntegral φ)) :=
      (div_le_iff₀ hV₀).mpr (by
        have := hAM.trans (mul_le_mul_of_nonneg_right hVM (Real.exp_pos _).le)
        linarith)
    have hlog := Real.log_le_log (div_pos hA₀ hV₀) hexp_ge
    rw [Real.log_exp] at hlog
    dsimp only [Lmax]
    have hIpos := invIntegral_pos hn φ
    have h1 : Real.log (A₀ / V₀) * invIntegral φ ≤
        -(n : ℝ) * ∫ w : Sphere n, (φ w)⁻¹ * Real.log (supportOnSphere M w) ∂(sphereMeasure n) := by
      have := mul_le_mul_of_nonneg_right hlog hIpos.le
      rw [mul_div_assoc', div_mul_cancel₀ _ hIpos.ne'] at this
      exact this
    have h2 : (n : ℝ) * ∫ w : Sphere n, (φ w)⁻¹ * Real.log (supportOnSphere M w) ∂(sphereMeasure n) ≤
        -(invIntegral φ * Real.log (A₀ / V₀)) := by linarith
    have h3 := div_le_div_of_nonneg_right h2 hn_pos.le
    rw [mul_div_cancel_left₀ _ hn_pos.ne'] at h3
    linarith [show -(invIntegral φ * Real.log (A₀ / V₀)) / (n : ℝ) =
      -((invIntegral φ / (n : ℝ)) * Real.log (A₀ / V₀)) by ring]
  rw [supportOnSphere, supportFn_le_iff]
  intro x hxM
  have hnorm_le : ‖x‖ ≤ b := by
    rcases hregime with hsym | ⟨hφ1, hcent⟩
    · have h1 := norm_le_of_mem_and_neg_mem_log_integral_le hn2 φ hmφ (fun w => (hφ_bnds w).1)
        hM hL hxM (hsym x hxM)
      dsimp only [b]; linarith [Real.exp_pos ((Lmax + (2 / mφ) * halfPowerSphereConst hn2) / invIntegral φ)]
    · -- Isotropic `φ = 1`: `0` minimizes `logEnergy D M`, test `y = (1/2) • x ∈ interior M`!
      let y : E n := (1 / 2 : ℝ) • x
      have hy_int : y ∈ interior (M : Set (E n)) := by
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hM)
        refine mem_interior.mpr ⟨Metric.ball y (r / 2), ?_, Metric.isOpen_ball,
          Metric.mem_ball_self (half_pos hr_pos)⟩
        intro z hz
        rw [Metric.mem_ball, dist_eq_norm] at hz
        let w : E n := (2 : ℝ) • (z - y)
        have hw_ball : w ∈ Metric.ball (0 : E n) r := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg zero_le_two]
          linarith
        have hz_eq : z = (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • x := by dsimp [w, y]; module
        rw [hz_eq]
        exact M.convex (hr_sub hw_ball) hxM (by norm_num) (by norm_num) (by norm_num)
      obtain ⟨R_M, hR_pos, hR_M⟩ := M.isBounded.exists_pos_norm_le
      let D : ℝ := 2 * R_M + 1
      have hD_pos : 0 < D := by positivity
      have hD_bd : ∀ z ∈ M, ∀ w : Sphere n, supportOnSphere M w - ⟪z, w.1⟫ ≤ D := fun z hz w => by
        have hw1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
        have h1 : supportOnSphere M w ≤ R_M := by
          rw [supportOnSphere, supportFn_le_iff]
          intro q hq; exact (real_inner_le_norm q w.1).trans (by rw [hw1, mul_one]; exact hR_M q hq)
        have h2 : |⟪z, w.1⟫| ≤ R_M :=
          (abs_real_inner_le_norm z w.1).trans (by rw [hw1, mul_one]; exact hR_M z hz)
        dsimp only [D]; linarith [(abs_le.mp h2).1]
      obtain ⟨e, he_int, he_min, he_cent⟩ :=
        exists_entropyPoint_isotropic_zero hn2 ⟨0, hM⟩ hD_pos hD_bd
      have he_zero : e = 0 := by
        have hcent1 : SatisfiesCentroidCond 0 (PosContSphere.one n) M := by rwa [← hφ1]
        have htr : translate M (-e) = translate M (-e) := rfl
        have h0 := unique_translation_integral_zero (by norm_num : (0 : ℝ) ≠ 1)
          (PosContSphere.one n).continuous (PosContSphere.one n).pos
          hM (hasOriginInInterior_translate_neg he_int) hcent1 he_cent
        exact neg_eq_zero.mp h0
      rw [he_zero] at he_min
      have hle_logE := he_min y (interior_subset hy_int)
      rw [logEnergy_eq_ofReal_integral hM (hD_bd 0 (interior_subset hM)),
        logEnergy_eq_ofReal_integral hy_int (hD_bd y (interior_subset hy_int))] at hle_logE
      have hnn_y : 0 ≤ ∫ w : Sphere n, Real.log (D / (supportOnSphere M w - ⟪y, w.1⟫)) ∂(sphereMeasure n) :=
        integral_nonneg fun w => Real.log_nonneg ((one_le_div (supportOnSphere_sub_inner_pos hy_int w)).mpr
          (hD_bd y (interior_subset hy_int) w))
      have hreal := (ENNReal.ofReal_le_ofReal_iff hnn_y).mp hle_logE
      -- Split `log (D / h) = log D - log h` on both sides to deduce `∫ log h_{M-y} ≤ ∫ log h_M`.
      have hsplit (z : E n) (hz : z ∈ interior (M : Set (E n))) :
          ∫ w : Sphere n, Real.log (D / (supportOnSphere M w - ⟪z, w.1⟫)) ∂(sphereMeasure n) =
            (sphereMeasure n).real Set.univ * Real.log D -
              ∫ w : Sphere n, Real.log (supportOnSphere (translate M (-z)) w) ∂(sphereMeasure n) := by
        have hcongr : (fun w : Sphere n => Real.log (D / (supportOnSphere M w - ⟪z, w.1⟫))) =
            fun w => Real.log D - Real.log (supportOnSphere (translate M (-z)) w) := by
          funext w
          rw [supportOnSphere_sub_inner_eq_translate,
            Real.log_div hD_pos.ne' (supportOnSphere_pos_of_hasOriginInInterior (hasOriginInInterior_translate_neg hz) w).ne']
        have hlog_c : Continuous (fun w : Sphere n => Real.log (supportOnSphere (translate M (-z)) w)) :=
          Real.continuousOn_log.comp_continuous (continuous_supportOnSphere _) fun w =>
            (supportOnSphere_pos_of_hasOriginInInterior (hasOriginInInterior_translate_neg hz) w).ne'
        rw [hcongr, integral_sub (integrable_const _) (integrable_of_continuous_sphere hlog_c),
          integral_const, smul_eq_mul]
      rw [hsplit 0 hM, hsplit y hy_int, neg_zero, translate_zero] at hreal
      have hLy : ∫ w : Sphere n, (φ w)⁻¹ * Real.log (supportOnSphere (translate M (-y)) w) ∂(sphereMeasure n) ≤ Lmax := by
        have h1 : ∫ w : Sphere n, Real.log (supportOnSphere (translate M (-y)) w) ∂(sphereMeasure n) ≤
            ∫ w : Sphere n, Real.log (supportOnSphere M w) ∂(sphereMeasure n) := by linarith
        have h2 : ∫ w : Sphere n, (φ w)⁻¹ * Real.log (supportOnSphere (translate M (-y)) w) ∂(sphereMeasure n) =
            ∫ w : Sphere n, Real.log (supportOnSphere (translate M (-y)) w) ∂(sphereMeasure n) := by
          simp [hφ1]
        have h3 : ∫ w : Sphere n, (φ w)⁻¹ * Real.log (supportOnSphere M w) ∂(sphereMeasure n) =
            ∫ w : Sphere n, Real.log (supportOnSphere M w) ∂(sphereMeasure n) := by
          simp [hφ1]
        linarith
      have hy_mem : y ∈ translate M (-y) := by
        rw [mem_translate, sub_neg_eq_add]
        have : y + y = x := by dsimp [y]; module
        rwa [this]
      have hny_mem : -y ∈ translate M (-y) := by
        rw [mem_translate, sub_neg_eq_add, neg_add_cancel]
        exact interior_subset hM
      have hyn_le := norm_le_of_mem_and_neg_mem_log_integral_le hn2 φ hmφ (fun w => (hφ_bnds w).1)
        (hasOriginInInterior_translate_neg hy_int) hLy hy_mem hny_mem
      have hy_norm : ‖y‖ = ‖x‖ / 2 := by
        dsimp only [y]; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
      rw [hy_norm] at hyn_le
      dsimp only [b]; linarith
  calc ⟪x, u.1⟫ ≤ ‖x‖ * ‖u.1‖ := real_inner_le_norm x u.1
    _ = ‖x‖ := by rw [mem_sphere_zero_iff_norm.mp u.2, mul_one]
    _ ≤ b := hnorm_le

/-- Core zero-SVD Chou–Wang bound for `-n < p < 0`: any origin-symmetric body `E_body ∈ 𝒦_o`
with `∫ h_{E_body}^{-n} ≤ Jmax` and `Kmin ≤ ∫ h_{E_body}^p` has `‖z‖ ≤ R_max` for all `z ∈ E_body`. -/
private lemma norm_le_of_symmetric_neg_p_bounds {n : ℕ} (hn2 : 2 ≤ n) {p : ℝ}
    (hp_lo : -(n : ℝ) < p) (hp_neg : p < 0)
    {Jmax Kmin : ℝ} (hJmax : 0 < Jmax) (hKmin : 0 < Kmin) :
    ∃ R_max > 0, ∀ {E_body : ConvexBody (E n)},
      HasOriginInInterior E_body → IsOriginSymmetric E_body →
      (∫ u : Sphere n, (supportOnSphere E_body u) ^ (-(n : ℝ)) ∂(sphereMeasure n)) ≤ Jmax →
      Kmin ≤ ∫ u : Sphere n, (supportOnSphere E_body u) ^ p ∂(sphereMeasure n) →
      ∀ z ∈ E_body, ‖z‖ ≤ R_max := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnp_pos : 0 < (n : ℝ) + p := by linarith
  have hσ_pos : 0 < (sphereMeasure n).real Set.univ := sphereMeasure_real_univ_pos hn
  have hCh_pos : 0 < halfPowerSphereConst hn2 := halfPowerSphereConst_pos hn2
  -- Choose threshold `Mcut` so that `Mcut^p · σ(𝕊ⁿ⁻¹) = Kmin / 2`.
  let Mcut : ℝ := (Kmin / (2 * (sphereMeasure n).real Set.univ)) ^ (1 / p)
  have hMcut_pos : 0 < Mcut := Real.rpow_pos_of_pos (div_pos hKmin (mul_pos two_pos hσ_pos)) _
  have hMcut_pow : Mcut ^ p * (sphereMeasure n).real Set.univ = Kmin / 2 := by
    dsimp only [Mcut]
    rw [← Real.rpow_mul (div_nonneg hKmin.le (mul_pos two_pos hσ_pos).le),
      one_div_mul_cancel hp_neg.ne, Real.rpow_one]
    field_simp [hσ_pos.ne']
  let Q : ℝ := ((Kmin / 2) / Jmax ^ (-p / (n : ℝ))) ^ ((n : ℝ) / ((n : ℝ) + p))
  have hQ_pos : 0 < Q :=
    Real.rpow_pos_of_pos (div_pos (half_pos hKmin) (Real.rpow_pos_of_pos hJmax _)) _
  let R_max : ℝ := (halfPowerSphereConst hn2) ^ 2 * Mcut / Q ^ 2
  have hR_pos : 0 < R_max := div_pos (mul_pos (pow_pos hCh_pos 2) hMcut_pos) (pow_pos hQ_pos 2)
  refine ⟨R_max, hR_pos, fun {E_body} hE_int hE_sym hJ_le hK_ge z hzE => ?_⟩
  by_cases hz0 : z = 0
  · rw [hz0, norm_zero]; exact hR_pos.le
  · have hR : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    let v : Sphere n := ⟨‖z‖⁻¹ • z, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
        inv_mul_cancel₀ hR.ne']⟩
    -- Pointwise lower bound `supportOnSphere E_body u ≥ ‖z‖ * |⟪v, u⟫|`.
    have hsupp_ge : ∀ u : Sphere n, ‖z‖ * |⟪v.1, u.1⟫| ≤ supportOnSphere E_body u := fun u => by
      have hz_eq : z = ‖z‖ • v.1 := by
        dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
      have h1 : ‖z‖ * ⟪v.1, u.1⟫ ≤ supportOnSphere E_body u := by
        have := inner_le_supportFn hzE u.1; rwa [hz_eq, real_inner_smul_left] at this
      have h2 : ‖z‖ * (-⟪v.1, u.1⟫) ≤ supportOnSphere E_body u := by
        have := inner_le_supportFn (hE_sym z hzE) u.1
        rw [hz_eq, ← neg_smul, real_inner_smul_left] at this
        change ‖z‖ * (-⟪v.1, u.1⟫) ≤ supportFn E_body u.1; linarith
      rcases le_total 0 ⟪v.1, u.1⟫ with h | h
      · rwa [abs_of_nonneg h]
      · rwa [abs_of_nonpos h]
    -- Split `𝕊ⁿ⁻¹` into `A = {h_E ≤ Mcut}` and `Aᶜ = {Mcut < h_E}`.
    let A : Set (Sphere n) := {u : Sphere n | supportOnSphere E_body u ≤ Mcut}
    have hA_meas : MeasurableSet A := (isClosed_le (continuous_supportOnSphere E_body) continuous_const).measurableSet
    have hint_hp : Integrable (fun u : Sphere n => (supportOnSphere E_body u) ^ p) (sphereMeasure n) :=
      integrable_of_continuous_sphere ((continuous_supportOnSphere E_body).rpow_const fun u =>
        Or.inl (supportOnSphere_pos_of_hasOriginInInterior hE_int u).ne')
    have hsplit : ∫ u : Sphere n, (supportOnSphere E_body u) ^ p ∂(sphereMeasure n) =
        (∫ u in A, (supportOnSphere E_body u) ^ p ∂(sphereMeasure n)) +
        (∫ u in Aᶜ, (supportOnSphere E_body u) ^ p ∂(sphereMeasure n)) :=
      (integral_add_compl hA_meas hint_hp).symm
    -- Bound on `Aᶜ`: `∫_{Aᶜ} h_E^p ≤ Mcut^p · σ(𝕊ⁿ⁻¹) = Kmin / 2`.
    have hAc_le : ∫ u in Aᶜ, (supportOnSphere E_body u) ^ p ∂(sphereMeasure n) ≤ Kmin / 2 := by
      calc ∫ u in Aᶜ, (supportOnSphere E_body u) ^ p ∂(sphereMeasure n)
          ≤ ∫ _ in Aᶜ, Mcut ^ p ∂(sphereMeasure n) :=
            setIntegral_mono_on hint_hp.integrableOn (integrable_const _).integrableOn hA_meas.compl
              fun u hu => Real.rpow_le_rpow_of_nonpos hMcut_pos (le_of_lt (not_le.mp hu)) hp_neg.le
        _ = Mcut ^ p * (sphereMeasure n).real Aᶜ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ Mcut ^ p * (sphereMeasure n).real Set.univ :=
            mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _))
              (Real.rpow_nonneg hMcut_pos.le p)
        _ = Kmin / 2 := hMcut_pow
    -- Bound on `A` by Hölder's inequality (`r = -n/p`, `s = n/(n+p)`).
    let r : ℝ := -(n : ℝ) / p
    let s : ℝ := (n : ℝ) / ((n : ℝ) + p)
    have hr_gt1 : 1 < r := by
      dsimp only [r]; rw [lt_div_iff_of_neg hp_neg]; linarith
    have hs_gt1 : 1 < s := by
      dsimp only [s]; rw [one_lt_div hnp_pos]; linarith
    have hrs : r.HolderConjugate s := by
      rw [Real.holderConjugate_iff]
      refine ⟨hr_gt1, ?_⟩
      dsimp only [r, s]; field_simp [hp_neg.ne, hn_pos.ne', hnp_pos.ne']; ring
    have hA_le : ∫ u in A, (supportOnSphere E_body u) ^ p ∂(sphereMeasure n) ≤
        Jmax ^ (-p / (n : ℝ)) * ((sphereMeasure n).real A) ^ (((n : ℝ) + p) / (n : ℝ)) := by
      have hF_meas : AEMeasurable (fun u : Sphere n => ENNReal.ofReal ((supportOnSphere E_body u) ^ p))
          (sphereMeasure n) :=
        (ENNReal.continuous_ofReal.comp ((continuous_supportOnSphere E_body).rpow_const fun u =>
          Or.inl (supportOnSphere_pos_of_hasOriginInInterior hE_int u).ne')).measurable.aemeasurable
      have hG_meas : AEMeasurable (Set.indicator A (1 : Sphere n → ℝ≥0∞)) (sphereMeasure n) :=
        (measurable_const.indicator hA_meas).aemeasurable
      have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (sphereMeasure n) hrs hF_meas hG_meas
      have hLHS : ∫⁻ u : Sphere n,
            ENNReal.ofReal ((supportOnSphere E_body u) ^ p) * Set.indicator A (1 : Sphere n → ℝ≥0∞) u
            ∂(sphereMeasure n) =
          ENNReal.ofReal (∫ u in A, (supportOnSphere E_body u) ^ p ∂(sphereMeasure n)) := by
        have h1 : (fun u : Sphere n =>
            ENNReal.ofReal ((supportOnSphere E_body u) ^ p) * Set.indicator A (1 : Sphere n → ℝ≥0∞) u) =
            Set.indicator A (fun u => ENNReal.ofReal ((supportOnSphere E_body u) ^ p)) := by
          funext u; by_cases hu : u ∈ A <;> simp [hu]
        rw [h1, lintegral_indicator hA_meas,
          ← ofReal_integral_eq_lintegral_ofReal hint_hp.integrableOn
            (Eventually.of_forall fun u => Real.rpow_nonneg (supportOnSphere_pos_of_hasOriginInInterior hE_int u).le p)]
      have hR1 : (∫⁻ u : Sphere n, (ENNReal.ofReal ((supportOnSphere E_body u) ^ p)) ^ r ∂(sphereMeasure n)) ^ (1 / r) =
          ENNReal.ofReal ((∫ u : Sphere n, (supportOnSphere E_body u) ^ (-(n : ℝ)) ∂(sphereMeasure n)) ^ (-p / (n : ℝ))) := by
        have hint_n : Integrable (fun u : Sphere n => (supportOnSphere E_body u) ^ (-(n : ℝ))) (sphereMeasure n) :=
          integrable_of_continuous_sphere ((continuous_supportOnSphere E_body).rpow_const fun u =>
            Or.inl (supportOnSphere_pos_of_hasOriginInInterior hE_int u).ne')
        have h1 : ∫⁻ u : Sphere n, (ENNReal.ofReal ((supportOnSphere E_body u) ^ p)) ^ r ∂(sphereMeasure n) =
            ENNReal.ofReal (∫ u : Sphere n, (supportOnSphere E_body u) ^ (-(n : ℝ)) ∂(sphereMeasure n)) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint_n
            (Eventually.of_forall fun u => Real.rpow_nonneg (supportOnSphere_pos_of_hasOriginInInterior hE_int u).le _)]
          refine lintegral_congr fun u => ?_
          have hpos := supportOnSphere_pos_of_hasOriginInInterior hE_int u
          rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hpos p),
            ← Real.rpow_mul hpos.le,
            show p * r = -(n : ℝ) by dsimp only [r]; field_simp [hp_neg.ne]]
        rw [h1, show (1 : ℝ) / r = -p / (n : ℝ) by dsimp only [r]; field_simp [hp_neg.ne, hn_pos.ne'],
          ENNReal.ofReal_rpow_of_nonneg
            (integral_nonneg fun u => Real.rpow_nonneg (supportOnSphere_pos_of_hasOriginInInterior hE_int u).le _)
            (div_nonneg (neg_nonneg.mpr hp_neg.le) hn_pos.le)]
      have hR2 : (∫⁻ u : Sphere n, (Set.indicator A (1 : Sphere n → ℝ≥0∞) u) ^ s ∂(sphereMeasure n)) ^ (1 / s) =
          ENNReal.ofReal (((sphereMeasure n).real A) ^ (((n : ℝ) + p) / (n : ℝ))) := by
        have h1 : (fun u : Sphere n => (Set.indicator A (1 : Sphere n → ℝ≥0∞) u) ^ s) =
            Set.indicator A (1 : Sphere n → ℝ≥0∞) := by
          funext u
          by_cases hu : u ∈ A
          · simp [hu]
          · simp [hu, ENNReal.zero_rpow_of_pos (zero_lt_one.trans hs_gt1)]
        rw [h1, lintegral_indicator_one hA_meas,
          show (1 : ℝ) / s = ((n : ℝ) + p) / (n : ℝ) by dsimp only [s]; field_simp [hn_pos.ne', hnp_pos.ne'],
          ← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (div_nonneg hnp_pos.le hn_pos.le),
          measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      change ∫⁻ u : Sphere n,
          ENNReal.ofReal ((supportOnSphere E_body u) ^ p) * Set.indicator A (1 : Sphere n → ℝ≥0∞) u
          ∂(sphereMeasure n) ≤ _ at hH
      rw [hLHS, hR1, hR2, ← ENNReal.ofReal_mul (Real.rpow_nonneg
        (integral_nonneg fun u => Real.rpow_nonneg (supportOnSphere_pos_of_hasOriginInInterior hE_int u).le _) _)] at hH
      have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
        (Real.rpow_nonneg (integral_nonneg fun u => Real.rpow_nonneg (supportOnSphere_pos_of_hasOriginInInterior hE_int u).le _) _)
        (Real.rpow_nonneg measureReal_nonneg _))).mp hH
      exact hreal.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow
          (integral_nonneg fun u => Real.rpow_nonneg (supportOnSphere_pos_of_hasOriginInInterior hE_int u).le _)
          hJ_le (div_nonneg (neg_nonneg.mpr hp_neg.le) hn_pos.le))
        (Real.rpow_nonneg measureReal_nonneg _))
    -- Band inclusion `A ⊆ {|⟪v, u⟫| ≤ Mcut / ‖z‖}` gives `σ(A) ≤ C_half · (Mcut / ‖z‖)^{1/2}`.
    have hA_sub : A ⊆ {u : Sphere n | |⟪v.1, u.1⟫| ≤ Mcut / ‖z‖} := fun u hu => by
      change |⟪v.1, u.1⟫| ≤ Mcut / ‖z‖
      rw [le_div_iff₀ hR, mul_comm]; exact (hsupp_ge u).trans hu
    have hσA_le : (sphereMeasure n).real A ≤ halfPowerSphereConst hn2 * (Mcut / ‖z‖) ^ (1 / 2 : ℝ) :=
      (measureReal_mono hA_sub (measure_ne_top _ _)).trans
        (sphereMeasure_real_abs_inner_le hn2 v (div_pos hMcut_pos hR))
    -- Combine and solve explicitly for `‖z‖ ≤ R_max`.
    have hcomb : Kmin / 2 ≤ Jmax ^ (-p / (n : ℝ)) *
        (halfPowerSphereConst hn2 * (Mcut / ‖z‖) ^ (1 / 2 : ℝ)) ^ (((n : ℝ) + p) / (n : ℝ)) := by
      have h1 : Kmin / 2 ≤ ∫ u in A, (supportOnSphere E_body u) ^ p ∂(sphereMeasure n) := by
        linarith
      exact h1.trans (hA_le.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow measureReal_nonneg hσA_le (div_nonneg hnp_pos.le hn_pos.le))
        (Real.rpow_nonneg hJmax.le _)))
    have hQ_le : Q ≤ halfPowerSphereConst hn2 * (Mcut / ‖z‖) ^ (1 / 2 : ℝ) := by
      have hdiv : (Kmin / 2) / Jmax ^ (-p / (n : ℝ)) ≤
          (halfPowerSphereConst hn2 * (Mcut / ‖z‖) ^ (1 / 2 : ℝ)) ^ (((n : ℝ) + p) / (n : ℝ)) :=
        (div_le_iff₀ (Real.rpow_pos_of_pos hJmax _)).mpr (by linarith)
      have hpow := Real.rpow_le_rpow
        (div_nonneg (half_pos hKmin).le (Real.rpow_nonneg hJmax.le _))
        hdiv (div_nonneg hn_pos.le hnp_pos.le)
      rw [← Real.rpow_mul (mul_nonneg hCh_pos.le (Real.rpow_nonneg (div_pos hMcut_pos hR).le _)),
        show ((n : ℝ) + p) / (n : ℝ) * ((n : ℝ) / ((n : ℝ) + p)) = 1 by
          field_simp [hn_pos.ne', hnp_pos.ne'],
        Real.rpow_one] at hpow
      exact hpow
    have hsq : Q ^ 2 ≤ (halfPowerSphereConst hn2) ^ 2 * (Mcut / ‖z‖) := by
      have h1 := pow_le_pow_left₀ hQ_pos.le hQ_le 2
      rw [mul_pow, ← Real.rpow_natCast ((Mcut / ‖z‖) ^ (1 / 2 : ℝ)) 2,
        ← Real.rpow_mul (div_pos hMcut_pos hR).le,
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at h1
      exact h1
    have hmul : Q ^ 2 * ‖z‖ ≤ (halfPowerSphereConst hn2) ^ 2 * Mcut := by
      have := mul_le_mul_of_nonneg_right hsq hR.le
      rw [mul_assoc, div_mul_cancel₀ _ hR.ne'] at this
      exact this
    exact (le_div_iff₀ (pow_pos hQ_pos 2)).mpr (by linarith)

/-- Case `-n < p < 0`: uniform upper support-function bound across all three regimes
(via John's ellipsoid + `norm_le_of_symmetric_neg_p_bounds`). -/
private lemma exists_upper_bound_neg_p {n : ℕ} (hn2 : 2 ≤ n) {p : ℝ}
    (hp_lo : -(n : ℝ) < p) (hp_neg : p < 0) (φ : PosContSphere n)
    {v₀ V₀ A₀ : ℝ} (hv₀ : 0 < v₀) (hV₀ : 0 < V₀) (hA₀ : 0 < A₀) :
    ∃ b > 0, ∀ {M : ConvexBody (E n)}, HasOriginInInterior M →
      v₀ ≤ vol M → vol M ≤ V₀ → A₀ ≤ functionalA p φ M →
      (IsOriginSymmetric M ∨
        (SatisfiesCentroidCond p φ M ∧ (p ≤ -(n : ℝ) + 1 ∨ φ = PosContSphere.one n))) →
      ∀ u : Sphere n, supportOnSphere M u ≤ b := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨mφ, _, hmφ, hφ_bnds⟩ := φ.exists_bounds hn
  let Jmax : ℝ := (n : ℝ) ^ (n + 1) * (vol (unitBall n)) ^ 2 / v₀
  have hJmax : 0 < Jmax := div_pos (mul_pos (pow_pos hn_pos _) (pow_pos (vol_unitBall_pos n) 2)) hv₀
  let Kmin : ℝ := mφ * (A₀ / V₀) ^ (-p / (n : ℝ))
  have hKmin : 0 < Kmin := mul_pos hmφ (Real.rpow_pos_of_pos (div_pos hA₀ hV₀) _)
  obtain ⟨R_max, hR_pos, hR_bd⟩ :=
    norm_le_of_symmetric_neg_p_bounds hn2 hp_lo hp_neg hJmax hKmin
  let b : ℝ := 2 * (n : ℝ) * R_max
  have hb_pos : 0 < b := by positivity
  refine ⟨b, hb_pos, fun {M} hM hvM hVM hAM hregime u => ?_⟩
  -- Lower bound `Imin = (A₀ / V₀)^{-p/n} ≤ lpSupportIntegral p φ M`.
  have hI_pos : 0 < lpSupportIntegral p φ M := lpSupportIntegral_pos hn p φ hM
  have hI_ge : (A₀ / V₀) ^ (-p / (n : ℝ)) ≤ lpSupportIntegral p φ M := by
    simp only [functionalA, hp_neg.ne, ↓reduceIte] at hAM
    have h1 : A₀ / V₀ ≤ (lpSupportIntegral p φ M) ^ (-(n : ℝ) / p) :=
      (div_le_iff₀ hV₀).mpr (by
        have := hAM.trans (mul_le_mul_of_nonneg_right hVM (Real.rpow_nonneg hI_pos.le _)); linarith)
    have hpow := Real.rpow_le_rpow (div_pos hA₀ hV₀).le h1 (div_nonneg (neg_nonneg.mpr hp_neg.le) hn_pos.le)
    rw [← Real.rpow_mul hI_pos.le,
      show -(n : ℝ) / p * (-p / (n : ℝ)) = 1 by field_simp [hp_neg.ne, hn_pos.ne'],
      Real.rpow_one] at hpow
    exact hpow
  -- John's ellipsoid `E_body ≤ M - c ≤ n • E_body`.
  obtain ⟨c, T, hc_int, hE_int, hE_sym, hE_sub, hsub_nE, hprod⟩ :=
    exists_john_ellipsoid_body hn hM
  let E_body := linearImage (T : E n →ₗ[ℝ] E n) (unitBall n)
  -- `vol E_body ≥ v₀ / n^n`, so `∫ h_E^{-n} = n · vol(E°) = n · V(B)^2 / vol E ≤ Jmax`.
  have hvolE_ge : v₀ / (n : ℝ) ^ n ≤ vol E_body := by
    have h1 : vol M ≤ (n : ℝ) ^ n * vol E_body := by
      have h := vol_mono hsub_nE
      rwa [vol_translate, vol_smul_of_nonneg hn_pos.le] at h
    exact (div_le_iff₀ (pow_pos hn_pos n)).mpr (by linarith)
  have hvolE_pos : 0 < vol E_body := vol_pos_of_hasOriginInInterior hE_int
  have hJ_le : ∫ w : Sphere n, (supportOnSphere E_body w) ^ (-(n : ℝ)) ∂(sphereMeasure n) ≤ Jmax := by
    have hpol := vol_polarBody hn hE_int
    have hint_eq : ∫ w : Sphere n, (supportOnSphere E_body w) ^ (-(n : ℝ)) ∂(sphereMeasure n) =
        (n : ℝ) * vol (polarBody E_body hE_int) := by
      dsimp only [E_body]; rw [hpol]; field_simp [hn_pos.ne']
    rw [hint_eq]
    have hpol_eq : vol (polarBody E_body hE_int) = (vol (unitBall n)) ^ 2 / vol E_body :=
      eq_div_of_mul_eq hvolE_pos.ne' (by linarith)
    rw [hpol_eq, mul_div_assoc']
    have h1 : (n : ℝ) * (vol (unitBall n)) ^ 2 / vol E_body ≤
        (n : ℝ) * (vol (unitBall n)) ^ 2 / (v₀ / (n : ℝ) ^ n) :=
      div_le_div_of_nonneg_left (mul_nonneg hn_pos.le (sq_nonneg _))
        (div_pos hv₀ (pow_pos hn_pos n)) hvolE_ge
    refine h1.trans_eq ?_
    dsimp only [Jmax]; rw [pow_succ]; field_simp [hv₀.ne', (pow_pos hn_pos n).ne']; ring
  -- Lower bound `Kmin ≤ ∫ h_E^p dσ`.
  have hK_ge : Kmin ≤ ∫ w : Sphere n, (supportOnSphere E_body w) ^ p ∂(sphereMeasure n) := by
    have hI_le_E : lpSupportIntegral p φ M ≤
        (1 / mφ) * ∫ w : Sphere n, (supportOnSphere E_body w) ^ p ∂(sphereMeasure n) := by
      rcases hregime with hsym | ⟨hcent, hcase⟩
      · -- Symmetric `M`: averaging `E_body + c ⊆ M` and `E_body - c ⊆ M` gives `E_body ≤ M`!
        have hEM : E_body ≤ M := by
          intro y hyE
          have h1 : y + c ∈ M := by
            have := hE_sub hyE; rwa [mem_translate, sub_neg_eq_add] at this
          have h2 : y - c ∈ M := by
            have hny : -y + c ∈ M := by
              have := hE_sub (hE_sym y hyE)
              rwa [mem_translate, sub_neg_eq_add] at this
            have := hsym (-y + c) hny
            simpa [neg_add, sub_eq_add_neg, add_comm] using this
          have hmid : y = (1 / 2 : ℝ) • (y + c) + (1 / 2 : ℝ) • (y - c) := by module
          rw [hmid]; exact M.convex h1 h2 (by norm_num) (by norm_num) (by norm_num)
        rw [lpSupportIntegral, ← integral_const_mul]
        refine integral_mono
          (integrable_of_continuous_sphere (((continuous_supportOnSphere M).rpow_const fun w =>
            Or.inl (supportOnSphere_pos_of_hasOriginInInterior hM w).ne').div φ.continuous φ.ne_zero))
          (integrable_of_continuous_sphere (continuous_const.mul
            ((continuous_supportOnSphere E_body).rpow_const fun w =>
              Or.inl (supportOnSphere_pos_of_hasOriginInInterior hE_int w).ne')))
          fun w => ?_
        have hle_h : supportOnSphere E_body w ≤ supportOnSphere M w :=
          (le_iff_supportOnSphere_le.mp hEM) w
        have hpow_le := Real.rpow_le_rpow_of_nonpos
          (supportOnSphere_pos_of_hasOriginInInterior hE_int w) hle_h hp_neg.le
        rw [one_div_mul_eq_div]
        exact div_le_div₀ (Real.rpow_nonneg (supportOnSphere_pos_of_hasOriginInInterior hE_int w).le p)
          hpow_le hmφ (hφ_bnds w).1
      · -- Entropy-centered `M`: `0` minimizes `negEnergy p φ M`, so `I(M) ≤ I(M - c) ≤ (1/mφ) ∫ h_E^p`!
        have hmin0 : negEnergy p φ M 0 ≤ negEnergy p φ M c := by
          have hex : ∃ e ∈ interior (M : Set (E n)),
              (∀ y ∈ M, negEnergy p φ M e ≤ negEnergy p φ M y) ∧
              SatisfiesCentroidCond p φ (translate M (-e)) := by
            rcases hcase with hp_hi | hφ1
            · exact exists_entropyPoint_anisotropic hn2 hp_hi φ ⟨0, hM⟩
            · subst hφ1
              exact exists_entropyPoint_isotropic_neg hn2 hp_neg ⟨0, hM⟩
          obtain ⟨e, he_int, he_min, he_cent⟩ := hex
          have he_zero : e = 0 := by
            have h0 := unique_translation_integral_zero (by linarith : p ≠ 1)
              φ.continuous φ.pos hM (hasOriginInInterior_translate_neg he_int) hcent he_cent
            exact neg_eq_zero.mp h0
          rw [← he_zero]
          exact he_min c (interior_subset hc_int)
        rw [negEnergy_eq_ofReal_integral φ hM, negEnergy_eq_ofReal_integral φ hc_int] at hmin0
        have hnn_c : 0 ≤ ∫ w : Sphere n, (supportOnSphere M w - ⟪c, w.1⟫) ^ p / φ w ∂(sphereMeasure n) :=
          integral_nonneg fun w => div_nonneg
            (Real.rpow_nonneg (supportOnSphere_sub_inner_pos hc_int w).le p) (φ.nonneg w)
        have hreal := (ENNReal.ofReal_le_ofReal_iff hnn_c).mp hmin0
        have hM0 : ∫ w : Sphere n, (supportOnSphere M w - ⟪(0 : E n), w.1⟫) ^ p / φ w ∂(sphereMeasure n) =
            lpSupportIntegral p φ M := by
          simp [lpSupportIntegral, inner_zero_left]
        have hMc : ∫ w : Sphere n, (supportOnSphere M w - ⟪c, w.1⟫) ^ p / φ w ∂(sphereMeasure n) =
            lpSupportIntegral p φ (translate M (-c)) := by
          refine integral_congr_ae (Eventually.of_forall fun w => ?_)
          dsimp only; rw [supportOnSphere_sub_inner_eq_translate]
        rw [hM0, hMc] at hreal
        refine hreal.trans ?_
        rw [lpSupportIntegral, ← integral_const_mul]
        refine integral_mono
          (integrable_of_continuous_sphere (((continuous_supportOnSphere (translate M (-c))).rpow_const fun w =>
            Or.inl (supportOnSphere_pos_of_hasOriginInInterior (hasOriginInInterior_translate_neg hc_int) w).ne').div
            φ.continuous φ.ne_zero))
          (integrable_of_continuous_sphere (continuous_const.mul
            ((continuous_supportOnSphere E_body).rpow_const fun w =>
              Or.inl (supportOnSphere_pos_of_hasOriginInInterior hE_int w).ne')))
          fun w => ?_
        have hle_h : supportOnSphere E_body w ≤ supportOnSphere (translate M (-c)) w :=
          (le_iff_supportOnSphere_le.mp hE_sub) w
        have hpow_le := Real.rpow_le_rpow_of_nonpos
          (supportOnSphere_pos_of_hasOriginInInterior hE_int w) hle_h hp_neg.le
        rw [one_div_mul_eq_div]
        exact div_le_div₀ (Real.rpow_nonneg (supportOnSphere_pos_of_hasOriginInInterior hE_int w).le p)
          hpow_le hmφ (hφ_bnds w).1
    have hmul := mul_le_mul_of_nonneg_left (hI_ge.trans hI_le_E) hmφ.le
    rw [← mul_assoc, mul_one_div_cancel hmφ.ne', one_mul] at hmul
    exact hmul
  -- Deduce `‖z‖ ≤ R_max` for all `z ∈ E_body`, hence `‖x‖ ≤ 2 * n * R_max` for all `x ∈ M`.
  have hE_norm : ∀ z ∈ E_body, ‖z‖ ≤ R_max := hR_bd hE_int hE_sym hJ_le hK_ge
  have hc_norm : ‖c‖ ≤ (n : ℝ) * R_max := by
    have h0_mem : -c ∈ translate M (-c) := by
      rw [mem_translate, sub_neg_eq_add, neg_add_cancel]; exact interior_subset hM
    obtain ⟨z, hzE, hzc⟩ := hsub_nE h0_mem
    have : ‖c‖ = ‖(n : ℝ) • z‖ := by rw [← norm_neg, ← hzc]
    rw [this, norm_smul, Real.norm_of_nonneg hn_pos.le]
    exact mul_le_mul_of_nonneg_left (hE_norm z hzE) hn_pos.le
  rw [supportOnSphere, supportFn_le_iff]
  intro x hxM
  have hxc_mem : x - c ∈ translate M (-c) := by
    rw [mem_translate, sub_neg_eq_add, sub_add_cancel]; exact hxM
  obtain ⟨z, hzE, hzx⟩ := hsub_nE hxc_mem
  have hxc_norm : ‖x - c‖ ≤ (n : ℝ) * R_max := by
    rw [← hzx, norm_smul, Real.norm_of_nonneg hn_pos.le]
    exact mul_le_mul_of_nonneg_left (hE_norm z hzE) hn_pos.le
  have hx_norm : ‖x‖ ≤ b := by
    have htri : ‖x‖ ≤ ‖x - c‖ + ‖c‖ := by simpa using norm_add_le (x - c) c
    dsimp only [b]; linarith
  calc ⟪x, u.1⟫ ≤ ‖x‖ * ‖u.1‖ := real_inner_le_norm x u.1
    _ = ‖x‖ := by rw [mem_sphere_zero_iff_norm.mp u.2, mul_one]
    _ ≤ b := hx_norm

/-! ### Uniform lower $C^0$ support-function bounds (`[Ivaki2016, Theorem 7.4]`) -/

/-- Explicit positive lower support-function bound for any origin-symmetric body `M` with
`v₀ ≤ vol M` and `M ⊆ closedBall 0 b`. -/
private lemma exists_lower_bound_symmetric {n : ℕ} (hn2 : 2 ≤ n)
    {v₀ b : ℝ} (hv₀ : 0 < v₀) (hb : 0 < b) :
    ∃ a > 0, ∀ {M : ConvexBody (E n)}, IsOriginSymmetric M →
      v₀ ≤ vol M → (∀ u : Sphere n, supportOnSphere M u ≤ b) →
      ∀ u : Sphere n, a ≤ supportOnSphere M u := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  let e₀ := baseSpherePt hn
  let W₀ := (ℝ ∙ e₀.1)ᗮ
  let Vslice : ℝ := volume.real (Metric.closedBall (0 : W₀) b)
  let a : ℝ := v₀ / (2 * (Vslice + 1))
  have hVslice_nn : 0 ≤ Vslice := measureReal_nonneg
  have ha_pos : 0 < a := div_pos hv₀ (by positivity)
  refine ⟨a, ha_pos, fun {M} hM_sym hvM hMb u => ?_⟩
  have hu_norm : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hM_sub : (M : Set (E n)) ⊆ Metric.closedBall 0 b :=
    (subset_closedBall_iff_supportOnSphere_le hb.le).mpr hMb
  let h : ℝ := supportOnSphere M u
  have h0_mem : (0 : E n) ∈ M := by
    obtain ⟨x, hx⟩ := M.nonempty
    have hmid : (0 : E n) = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) := by module
    rw [hmid]; exact M.convex hx (hM_sym x hx) (by norm_num) (by norm_num) (by norm_num)
  have hh_nn : 0 ≤ h := by
    have := inner_le_supportFn h0_mem u.1; rwa [inner_zero_left] at this
  have hsep : (M : Set (E n)) = {y ∈ (M : Set (E n)) | ⟪u.1, y⟫ ∈ Set.Icc (-h) h} := by
    ext y
    refine ⟨fun hy => ⟨hy, ?_, ?_⟩, fun h => h.1⟩
    · have h1 := inner_le_supportFn (hM_sym y hy) u.1
      rw [inner_neg_left, real_inner_comm] at h1
      change -supportFn M u.1 ≤ ⟪u.1, y⟫; linarith
    · rw [real_inner_comm]; exact inner_le_supportFn hy u.1
  -- Slice volume along `uᗮ` is uniformly bounded by `Vslice` via orthogonal equivalence `T`.
  obtain ⟨T, hT⟩ := exists_linearIsometryEquiv_map_eq e₀ u
  let T_W : W₀ ≃ₗᵢ[ℝ] (ℝ ∙ u.1)ᗮ :=
    { toFun := fun w => ⟨T w.1, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by
        rw [← hT, T.inner_map_map]
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2)⟩
      invFun := fun z => ⟨T.symm z.1, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by
        rw [← T.inner_map_map, hT, T.apply_symm_apply]
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.2)⟩
      left_inv := fun w => by ext; simp
      right_inv := fun z => by ext; simp
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp
      norm_map' := fun w => T.norm_map w.1 }
  have hball_eq : (volume : Measure (ℝ ∙ u.1)ᗮ) (Metric.closedBall (0 : (ℝ ∙ u.1)ᗮ) b) =
      (volume : Measure W₀) (Metric.closedBall (0 : W₀) b) := by
    have hpre : T_W ⁻¹' Metric.closedBall (0 : (ℝ ∙ u.1)ᗮ) b = Metric.closedBall (0 : W₀) b := by
      ext w; simp [Metric.mem_closedBall, dist_zero_right]
    rw [← hpre, T_W.measurePreserving.measure_preimage Metric.isClosed_closedBall.measurableSet.nullMeasurableSet]
  have hvol_le : volume (M : Set (E n)) ≤
      (volume : Measure W₀) (Metric.closedBall (0 : W₀) b) * ENNReal.ofReal (2 * h) := by
    rw [hsep, TauCeti.volume_sep_inner_mem_eq_setLIntegral u.1 hu_norm
      M.isClosed.measurableSet.nullMeasurableSet measurableSet_Icc]
    calc ∫⁻ t in Set.Icc (-h) h, volume {y : (ℝ ∙ u.1)ᗮ | (y : E n) + t • u.1 ∈ M} ∂volume
        ≤ ∫⁻ _ in Set.Icc (-h) h, (volume : Measure W₀) (Metric.closedBall (0 : W₀) b) ∂volume := by
          refine setLIntegral_mono' measurableSet_Icc fun t _ => ?_
          rw [← hball_eq]
          refine measure_mono fun y hy => ?_
          rw [Metric.mem_closedBall, dist_zero_right]
          have horth : ⟪(y : E n), t • u.1⟫ = 0 := by
            rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2, mul_zero]
          have hsq : ‖(y : E n)‖ ^ 2 ≤ ‖(y : E n) + t • u.1‖ ^ 2 := by
            rw [norm_add_sq_real, horth]; nlinarith [sq_nonneg ‖t • u.1‖]
          have hyn : ‖y‖ ≤ ‖(y : E n) + t • u.1‖ := by
            change ‖(y : E n)‖ ≤ _; nlinarith [norm_nonneg (y : E n), norm_nonneg ((y : E n) + t • u.1)]
          have hmem := hM_sub hy
          rw [Metric.mem_closedBall, dist_zero_right] at hmem
          exact hyn.trans hmem
      _ = (volume : Measure W₀) (Metric.closedBall (0 : W₀) b) * volume (Set.Icc (-h) h) :=
          setLIntegral_const _ _
      _ = (volume : Measure W₀) (Metric.closedBall (0 : W₀) b) * ENNReal.ofReal (2 * h) := by
          rw [Real.volume_Icc, show h - -h = 2 * h by ring]
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top Metric.isBounded_closedBall.measure_lt_top.ne ENNReal.ofReal_ne_top) hvol_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at hreal
  change vol M ≤ Vslice * (2 * h) at hreal
  dsimp only [a]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Contradiction + Blaschke selection lower support-function bound for sequences whose
entropy point is at the origin (`p ≤ -n + 1` or isotropic `φ = 1, p < 1`). -/
theorem exists_lower_bound_of_entropy_origin {n : ℕ} (hn2 : 2 ≤ n)
    {p : ℝ} (hp_lt1 : p < 1) (φ : PosContSphere n)
    (hcase : p ≤ -(n : ℝ) + 1 ∨ φ = PosContSphere.one n)
    {M : ℕ → ConvexBody (E n)} {v₀ b : ℝ} (hv₀ : 0 < v₀) (hb : 0 < b)
    (hM_int : ∀ i, HasOriginInInterior (M i))
    (hM_cent : ∀ i, SatisfiesCentroidCond p φ (M i))
    (hM_vol : ∀ i, v₀ ≤ vol (M i))
    (hM_bdd : ∀ i (u : Sphere n), supportOnSphere (M i) u ≤ b) :
    ∃ a > 0, ∀ i (u : Sphere n), a ≤ supportOnSphere (M i) u := by
  by_contra hno
  push Not at hno
  choose iseq useq hsmall using fun k : ℕ => hno (1 / ((k : ℝ) + 1)) (by positivity)
  -- Extract a Hausdorff-convergent subsequence `M (iseq (ρ j)) → L` by Blaschke selection.
  have hcomp : IsCompact {K : ConvexBody (E n) | (K : Set (E n)) ⊆ Metric.closedBall (0 : E n) b} :=
    ConvexBody.isCompact_setOf_subset (isCompact_closedBall 0 b)
  obtain ⟨L, _, ρ, hρ_mono, hL_lim⟩ := hcomp.tendsto_subseq fun k =>
    (subset_closedBall_iff_supportOnSphere_le hb.le).mpr (hM_bdd (iseq k))
  -- `vol L ≥ v₀ > 0`, so `(interior L).Nonempty`.
  have hL_vol : v₀ ≤ vol L :=
    ge_of_tendsto (ConvexBody.continuous_volume_real.continuousAt.tendsto.comp hL_lim)
      (Eventually.of_forall fun j => hM_vol (iseq (ρ j)))
  have hL_int_ne : (interior (L : Set (E n))).Nonempty := by
    have hv : 0 < (volume : Measure (E n)) (L : Set (E n)) := pos_iff_ne_zero.mpr fun h0 => by
      have hpos : 0 < vol L := hv₀.trans_le hL_vol
      rw [vol, measureReal_def, h0, ENNReal.toReal_zero] at hpos
      exact lt_irrefl 0 hpos
    exact L.convex.addHaar_pos_iff_interior_nonempty.mp hv
  -- By continuity of entropy points, `0 = e(M (iseq (ρ j))) → e_L ∈ interior L`, so `0 ∈ interior L`!
  have h0_int_L : HasOriginInInterior L := by
    rcases hcase with hp_hi | hφ1
    · obtain ⟨eL, heL_int, _, heL_cent⟩ := exists_entropyPoint_anisotropic hn2 hp_hi φ hL_int_ne
      have hlim0 := tendsto_entropyPoint_anisotropic hn2 hp_hi φ hL_int_ne hL_lim
        (e := fun _ => (0 : E n)) (fun j => hM_int (iseq (ρ j)))
        (fun j => by simpa using hM_cent (iseq (ρ j))) heL_int heL_cent
      have h0e : (0 : E n) = eL := tendsto_nhds_unique tendsto_const_nhds hlim0
      exact (h0e ▸ heL_int : (0 : E n) ∈ interior (L : Set (E n)))
    · subst hφ1
      obtain ⟨eL, heL_int, heL_cent⟩ := exists_entropyPoint_isotropic hn2 hp_lt1 hL_int_ne
      have hlim0 := tendsto_entropyPoint_isotropic hn2 hp_lt1 hL_int_ne hL_lim
        (e := fun _ => (0 : E n)) (fun j => hM_int (iseq (ρ j)))
        (fun j => by simpa using hM_cent (iseq (ρ j))) heL_int heL_cent
      have h0e : (0 : E n) = eL := tendsto_nhds_unique tendsto_const_nhds hlim0
      exact (h0e ▸ heL_int : (0 : E n) ∈ interior (L : Set (E n)))
  -- Contradict `supportOnSphere (M (iseq (ρ j))) (useq (ρ j)) < 1 / (ρ j + 1) → 0`.
  obtain ⟨aL, _, haL_pos, hL_bnds⟩ := exists_bounds_supportOnSphere h0_int_L
  obtain ⟨N₁, hN₁⟩ := tendsto_iff_uniform_supportOnSphere.mp hL_lim (aL / 2) (half_pos haL_pos)
  obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (half_pos haL_pos)
  let j : ℕ := max N₁ N₂
  have hdiff := (abs_lt.mp (hN₁ j (le_max_left N₁ N₂) (useq (ρ j)))).1
  dsimp only [Function.comp_apply] at hdiff
  have hLu := (hL_bnds (useq (ρ j))).1
  have hsm := hsmall (ρ j)
  have hN2_le : N₂ ≤ ρ j := (le_max_right N₁ N₂).trans (hρ_mono.id_le j)
  have hinv_le : 1 / ((ρ j : ℝ) + 1) ≤ 1 / ((N₂ : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  linarith

/-! ### Unconditional instantiations of `Ivaki2016C0Estimate` (`[Ivaki2016, Theorem 7.4]`) -/

/-- **Unconditional `[Ivaki2016, Theorem 7.4]` — non-even case (`-n < p ≤ -n + 1`)**. -/
theorem ivaki2016_c0_estimate_non_even {n : ℕ} (hn2 : 2 ≤ n)
    {p : ℝ} (hp_lo : -(n : ℝ) < p) (hp_hi : p ≤ -(n : ℝ) + 1) (φ : PosContSphere n)
    {K : ConvexBody (E n)} (hK : HasOriginInInterior K) (hc : SatisfiesCentroidCond p φ K) :
    Ivaki2016C0Estimate (curvatureImageOp_non_even hn2 hp_hi φ) K := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hp_neg : p < 0 := by have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2; linarith
  have hp_lt1 : p < 1 := by linarith
  intro hA_mono ⟨v₀, hv₀, hv_bnds⟩
  let Λ := curvatureImageOp_non_even hn2 hp_hi φ
  have hM_inv := iterate_hasOriginInInterior Λ hK hc
  have hV₀ : 0 < vol K := vol_pos_of_hasOriginInInterior hK
  have hA₀ : 0 < functionalA p φ K := functionalA_pos hn p φ hK
  obtain ⟨b, hb_pos, hb_bd⟩ := exists_upper_bound_neg_p hn2 hp_lo hp_neg φ hv₀ hV₀ hA₀
  have hM_bdd : ∀ i (u : Sphere n), supportOnSphere (Λ.op^[i] K) u ≤ b := fun i u =>
    hb_bd (hM_inv i).1 (hv_bnds i).1 (hv_bnds i).2 (by simpa using hA_mono (Nat.zero_le i))
      (Or.inr ⟨(hM_inv i).2, Or.inl hp_hi⟩) u
  obtain ⟨a, ha_pos, ha_bd⟩ := exists_lower_bound_of_entropy_origin hn2 hp_lt1 φ (Or.inl hp_hi)
    hv₀ hb_pos (fun i => (hM_inv i).1) (fun i => (hM_inv i).2) (fun i => (hv_bnds i).1) hM_bdd
  exact ⟨a, b, ha_pos, (ha_bd 0 (baseSpherePt hn)).trans (hM_bdd 0 (baseSpherePt hn)),
    fun i u => ⟨ha_bd i u, hM_bdd i u⟩⟩

/-- **Unconditional `[Ivaki2016, Theorem 7.4]` — isotropic case (`-n < p < 1, φ ≡ 1`)**. -/
theorem ivaki2016_c0_estimate_isotropic {n : ℕ} (hn2 : 2 ≤ n)
    {p : ℝ} (hp_lo : -(n : ℝ) < p) (hp_hi : p < 1)
    {K : ConvexBody (E n)} (hK : HasOriginInInterior K)
    (hc : SatisfiesCentroidCond p (PosContSphere.one n) K) :
    Ivaki2016C0Estimate (curvatureImageOp_isotropic hn2 hp_hi) K := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  intro hA_mono ⟨v₀, hv₀, hv_bnds⟩
  let Λ := curvatureImageOp_isotropic hn2 hp_hi
  have hM_inv := iterate_hasOriginInInterior Λ hK hc
  have hV₀ : 0 < vol K := vol_pos_of_hasOriginInInterior hK
  have hA₀ : 0 < functionalA p (PosContSphere.one n) K := functionalA_pos hn p _ hK
  have hupper : ∃ b > 0, ∀ i (u : Sphere n), supportOnSphere (Λ.op^[i] K) u ≤ b := by
    rcases lt_trichotomy p 0 with hp_neg | rfl | hp_pos
    · obtain ⟨b, hb, hbd⟩ := exists_upper_bound_neg_p hn2 hp_lo hp_neg (PosContSphere.one n) hv₀ hV₀ hA₀
      exact ⟨b, hb, fun i u => hbd (hM_inv i).1 (hv_bnds i).1 (hv_bnds i).2
        (by simpa using hA_mono (Nat.zero_le i)) (Or.inr ⟨(hM_inv i).2, Or.inr rfl⟩) u⟩
    · obtain ⟨b, hb, hbd⟩ := exists_upper_bound_zero_p hn2 (PosContSphere.one n) hV₀ hA₀
      exact ⟨b, hb, fun i u => hbd (hM_inv i).1 (hv_bnds i).2
        (by simpa using hA_mono (Nat.zero_le i)) (Or.inr ⟨rfl, (hM_inv i).2⟩) u⟩
    · obtain ⟨b, hb, hbd⟩ := exists_upper_bound_pos_p hn2 hp_pos (PosContSphere.one n) hV₀ hA₀
      exact ⟨b, hb, fun i u => hbd (hM_inv i).1 (hv_bnds i).2
        (by simpa using hA_mono (Nat.zero_le i)) u⟩
  obtain ⟨b, hb_pos, hM_bdd⟩ := hupper
  obtain ⟨a, ha_pos, ha_bd⟩ := exists_lower_bound_of_entropy_origin hn2 hp_hi (PosContSphere.one n)
    (Or.inr rfl) hv₀ hb_pos (fun i => (hM_inv i).1) (fun i => (hM_inv i).2)
    (fun i => (hv_bnds i).1) hM_bdd
  exact ⟨a, b, ha_pos, (ha_bd 0 (baseSpherePt hn)).trans (hM_bdd 0 (baseSpherePt hn)),
    fun i u => ⟨ha_bd i u, hM_bdd i u⟩⟩

/-- **Unconditional `[Ivaki2016, Theorem 7.4]` — origin-symmetric even case (`-n < p < 1`)**. -/
theorem ivaki2016_c0_estimate_even {n : ℕ} (hn2 : 2 ≤ n)
    {p : ℝ} (hp_lo : -(n : ℝ) < p) (_hp_hi : p < 1)
    {φ : PosContSphere n} (hφ_even : φ.IsEven)
    {M : ℕ → ConvexBody (E n)} {v₀ V₀ A₀ : ℝ} (hv₀ : 0 < v₀) (hV₀ : 0 < V₀) (hA₀ : 0 < A₀)
    (hM_sym : ∀ i, IsOriginSymmetric (M i))
    (hM_int : ∀ i, HasOriginInInterior (M i))
    (hM_vol : ∀ i, v₀ ≤ vol (M i) ∧ vol (M i) ≤ V₀)
    (hM_A : ∀ i, A₀ ≤ functionalA p φ (M i)) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      ∀ i (u : Sphere n), a ≤ supportOnSphere (M i) u ∧ supportOnSphere (M i) u ≤ b := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have _ := hφ_even
  have hupper : ∃ b > 0, ∀ i (u : Sphere n), supportOnSphere (M i) u ≤ b := by
    rcases lt_trichotomy p 0 with hp_neg | rfl | hp_pos
    · obtain ⟨b, hb, hbd⟩ := exists_upper_bound_neg_p hn2 hp_lo hp_neg φ hv₀ hV₀ hA₀
      exact ⟨b, hb, fun i u => hbd (hM_int i) (hM_vol i).1 (hM_vol i).2 (hM_A i)
        (Or.inl (hM_sym i)) u⟩
    · obtain ⟨b, hb, hbd⟩ := exists_upper_bound_zero_p hn2 φ hV₀ hA₀
      exact ⟨b, hb, fun i u => hbd (hM_int i) (hM_vol i).2 (hM_A i) (Or.inl (hM_sym i)) u⟩
    · obtain ⟨b, hb, hbd⟩ := exists_upper_bound_pos_p hn2 hp_pos φ hV₀ hA₀
      exact ⟨b, hb, fun i u => hbd (hM_int i) (hM_vol i).2 (hM_A i) u⟩
  obtain ⟨b, hb_pos, hM_bdd⟩ := hupper
  obtain ⟨a, ha_pos, ha_bd⟩ := exists_lower_bound_symmetric hn2 hv₀ hb_pos
  exact ⟨a, b, ha_pos, (ha_bd (hM_sym 0) (hM_vol 0).1 (hM_bdd 0) (baseSpherePt hn)).trans
      (hM_bdd 0 (baseSpherePt hn)),
    fun i u => ⟨ha_bd (hM_sym i) (hM_vol i).1 (hM_bdd i) u, hM_bdd i u⟩⟩

/-! ### Hausdorff continuity of curvature image operators (`[Ivaki2016, Theorem 7.6]`) -/

/-- `W_{n-1}(K) = (1/n) ∫_{𝕊ⁿ⁻¹} h_K dσ` via `ConvexBody.areaMeasure_unitBall`. -/
private lemma quermassintegralMixed_sub_one_eq_integral {n : ℕ} (hn2 : 2 ≤ n)
    (K : ConvexBody (E n)) :
    ConvexBody.quermassintegralMixed (n - 1) K =
      (1 / (n : ℝ)) * ∫ u : Sphere n, supportOnSphere K u ∂(sphereMeasure n) := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn2
  have hn0 : n ≠ 0 := by omega
  have hmq_eq : ConvexBody.mixedQuermassintegral 0 (ConvexBody.closedUnitBall (E n)) K =
      ConvexBody.quermassintegralMixed (n - 1) K := by
    rw [ConvexBody.mixedQuermassintegral_def, ConvexBody.quermassintegralMixed_def]
    let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, hn1⟩ ⟨n - 1, by omega⟩
    rw [← ConvexBody.mixedVolume_comp_perm _ σ]
    congr 1; funext r
    simp only [Function.comp_apply]
    by_cases h0 : r = ⟨0, hn1⟩
    · subst h0
      rw [Equiv.swap_apply_left]
      have h2 : n - 1 + 0 + 1 = n := by omega
      simp [h2, hn0]
    · by_cases hlast : r = ⟨n - 1, by omega⟩
      · subst hlast
        rw [Equiv.swap_apply_right]
        have h1 : (0 : ℕ) + 0 + 1 < n := by omega
        have h2 : ¬ ((n - 1 : ℕ) + (n - 1) < n) := by omega
        simp [h1, h2]
      · rw [Equiv.swap_apply_of_ne_of_ne h0 hlast]
        have hr0 : r.val ≠ 0 := fun heq => h0 (Fin.ext heq)
        have hrlast : r.val ≠ n - 1 := fun heq => hlast (Fin.ext heq)
        have h1 : r.val + 0 + 1 < n := by omega
        have h2 : ¬ (r.val + (n - 1) < n) := by omega
        simp [h1, h2]
  rw [← hmq_eq, V₁_eq_inv_mul_integral_areaMeasure hn1, ConvexBody.areaMeasure_unitBall hn1 (n - 1)]
  rfl

/-- Core precompactness & curvature-function convergence lemma for `[Ivaki2016, Theorem 7.6]`:
if `M j → L ∈ 𝒦_o` and `N j ∈ 𝒦_o` has curvature function `f_j = curvatureImageFn ... (M j)`,
then eventually `v_low ≤ vol (N j)` and `N j ⊆ closedBall 0 R_hi`, and any Hausdorff
subsequential limit `Ñ` of `N` has nonempty interior and curvature function `f_L`. -/
private lemma curvatureImage_precompact_and_limit_curv {n : ℕ} (hn2 : 2 ≤ n)
    {p : ℝ} (φ : PosContSphere n)
    {M N : ℕ → ConvexBody (E n)} {L : ConvexBody (E n)}
    (hM_int : ∀ j, HasOriginInInterior (M j))
    (hL_int : HasOriginInInterior L)
    (hM_lim : Tendsto M atTop (𝓝 L))
    (hN_int : ∀ j, HasOriginInInterior (N j))
    (hN_curv : ∀ j, (mixedVolumeContext hn2).HasCurvatureFn (N j)
      (curvatureImageFn (Nat.lt_of_lt_of_le (by decide) hn2) p φ (M j) (hM_int j))) :
    (∃ (J₀ : ℕ) (v_low R_hi : ℝ), 0 < v_low ∧ 0 < R_hi ∧
      ∀ j ≥ J₀, v_low ≤ vol (N j) ∧ (N j : Set (E n)) ⊆ Metric.closedBall 0 R_hi) ∧
    (∀ {σ : ℕ → ℕ} {Nlim : ConvexBody (E n)}, StrictMono σ →
      Tendsto (fun k => N (σ k)) atTop (𝓝 Nlim) →
      (mixedVolumeContext hn2).HasCurvatureFn Nlim
        (curvatureImageFn (Nat.lt_of_lt_of_le (by decide) hn2) p φ L hL_int)) := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hn1 : 1 ≤ n := le_trans (by decide) hn2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2; linarith
  -- Uniform support-function bounds on `M j` for `j ≥ J₁`.
  obtain ⟨aL, bL, haL, hL_bnds⟩ := exists_bounds_supportOnSphere hL_int
  obtain ⟨J₁, hJ₁⟩ := tendsto_iff_uniform_supportOnSphere.mp hM_lim (aL / 2) (half_pos haL)
  have hM_bnds : ∀ j ≥ J₁, ∀ u : Sphere n,
      aL / 2 ≤ supportOnSphere (M j) u ∧ supportOnSphere (M j) u ≤ bL + aL / 2 := fun j hj u => by
    have hd := abs_lt.mp (hJ₁ j hj u)
    exact ⟨by linarith [(hL_bnds u).1], by linarith [(hL_bnds u).2]⟩
  -- `vol (M j) → vol L` and `lpSupportIntegral p φ (M j) → lpSupportIntegral p φ L`.
  have hvol_lim : Tendsto (fun j => vol (M j)) atTop (𝓝 (vol L)) :=
    tendsto_vol_of_tendsto hL_int hM_lim
  obtain ⟨mφ, Mφ, hmφ, hφ_bnds⟩ := φ.exists_bounds hn
  have hIp_lim : Tendsto (fun j => lpSupportIntegral p φ (M j)) atTop (𝓝 (lpSupportIntegral p φ L)) := by
    rw [← tendsto_add_atTop_iff_nat J₁]
    let C : ℝ := max ((aL / 2) ^ p) ((bL + aL / 2) ^ p) / mφ
    refine tendsto_integral_of_dominated_convergence (fun _ => C) ?_ (integrable_const C) ?_ ?_
    · intro k
      exact (((continuous_supportOnSphere (M (k + J₁))).rpow_const fun u =>
        Or.inl (supportOnSphere_pos_of_hasOriginInInterior (hM_int (k + J₁)) u).ne').div
        φ.continuous φ.ne_zero).aestronglyMeasurable
    · intro k
      refine Eventually.of_forall fun u => ?_
      have hbnd := hM_bnds (k + J₁) (Nat.le_add_left J₁ k) u
      have hpos := (half_pos haL).trans_le hbnd.1
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.rpow_nonneg hpos.le p) (φ.nonneg u))]
      have hpow_le : (supportOnSphere (M (k + J₁)) u) ^ p ≤ max ((aL / 2) ^ p) ((bL + aL / 2) ^ p) := by
        rcases le_total 0 p with hp0 | hp0
        · exact (Real.rpow_le_rpow hpos.le hbnd.2 hp0).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos (half_pos haL) hbnd.1 hp0).trans (le_max_left _ _)
      exact div_le_div₀ (le_max_of_le_left (Real.rpow_nonneg (half_pos haL).le p))
        hpow_le hmφ (hφ_bnds u).1
    · refine Eventually.of_forall fun u => ?_
      have hsupp : Tendsto (fun k => supportOnSphere (M (k + J₁)) u) atTop (𝓝 (supportOnSphere L u)) := by
        have h1 := hM_lim.comp (tendsto_add_atTop_nat J₁)
        rw [Metric.tendsto_atTop] at h1 ⊢
        intro ε hε; obtain ⟨N, hN⟩ := h1 ε hε
        exact ⟨N, fun k hk => by rw [Real.dist_eq]; exact (abs_supportOnSphere_sub_le_dist _ _ u).trans_lt (hN k hk)⟩
      exact ((Real.continuousAt_rpow_const _ p
        (Or.inl (supportOnSphere_pos_of_hasOriginInInterior hL_int u).ne')).tendsto.comp hsupp).div_const (φ u)
  -- Scaling constant `c_j → c_L > 0`.
  let cSeq : ℕ → ℝ := fun j => vol (M j) / ((1 / (n : ℝ)) * lpSupportIntegral p φ (M j))
  let cL : ℝ := vol L / ((1 / (n : ℝ)) * lpSupportIntegral p φ L)
  have hcL_pos : 0 < cL :=
    div_pos (vol_pos_of_hasOriginInInterior hL_int)
      (mul_pos (div_pos one_pos hn_pos) (lpSupportIntegral_pos hn p φ hL_int))
  have hc_lim : Tendsto cSeq atTop (𝓝 cL) :=
    hvol_lim.div (hIp_lim.const_mul _)
      (mul_pos (div_pos one_pos hn_pos) (lpSupportIntegral_pos hn p φ hL_int)).ne'
  obtain ⟨J₂, hJ₂⟩ := (Metric.tendsto_atTop.mp hc_lim) (cL / 2) (half_pos hcL_pos)
  obtain ⟨J₃, hJ₃⟩ := (Metric.tendsto_atTop.mp hvol_lim) 1 zero_lt_one
  let J₀ : ℕ := max J₁ (max J₂ J₃)
  have hMφ_pos : 0 < Mφ := hmφ.trans_le ((hφ_bnds (baseSpherePt hn)).1.trans (hφ_bnds (baseSpherePt hn)).2)
  let pmin : ℝ := min ((aL / 2) ^ (p - 1)) ((bL + aL / 2) ^ (p - 1))
  let pmax : ℝ := max ((aL / 2) ^ (p - 1)) ((bL + aL / 2) ^ (p - 1))
  have hpmin_pos : 0 < pmin := lt_min (Real.rpow_pos_of_pos (half_pos haL) _)
    (Real.rpow_pos_of_pos (by linarith [(hL_bnds (baseSpherePt hn)).1, (hL_bnds (baseSpherePt hn)).2]) _)
  let c₁ : ℝ := (cL / 2) * (pmin / Mφ)
  let c₂ : ℝ := (3 * cL / 2) * (pmax / mφ)
  have hc₁_pos : 0 < c₁ := mul_pos (half_pos hcL_pos) (div_pos hpmin_pos hMφ_pos)
  have hf_bnds : ∀ j ≥ J₀, ∀ u : Sphere n,
      c₁ ≤ curvatureImageFn hn p φ (M j) (hM_int j) u ∧
      curvatureImageFn hn p φ (M j) (hM_int j) u ≤ c₂ := fun j hj u => by
    have hj1 : J₁ ≤ j := (le_max_left _ _).trans hj
    have hj2 : J₂ ≤ j := ((le_max_left _ _).trans (le_max_right _ _)).trans hj
    have hcj := abs_lt.mp (by simpa [Real.dist_eq] using hJ₂ j hj2)
    have hmb := hM_bnds j hj1 u
    have hpos := (half_pos haL).trans_le hmb.1
    have hpow_lo : pmin ≤ (supportOnSphere (M j) u) ^ (p - 1) := by
      rcases le_total 0 (p - 1) with h0 | h0
      · exact (min_le_left _ _).trans (Real.rpow_le_rpow (half_pos haL).le hmb.1 h0)
      · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hpos hmb.2 h0)
    have hpow_hi : (supportOnSphere (M j) u) ^ (p - 1) ≤ pmax := by
      rcases le_total 0 (p - 1) with h0 | h0
      · exact (Real.rpow_le_rpow hpos.le hmb.2 h0).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (half_pos haL) hmb.1 h0).trans (le_max_left _ _)
    change c₁ ≤ cSeq j * ((supportOnSphere (M j) u) ^ (p - 1) / φ u) ∧
      cSeq j * ((supportOnSphere (M j) u) ^ (p - 1) / φ u) ≤ c₂
    refine ⟨?_, ?_⟩
    · exact mul_le_mul (by linarith)
        (div_le_div₀ (Real.rpow_nonneg hpos.le _) hpow_lo (φ.pos u) (hφ_bnds u).2)
        (div_nonneg hpmin_pos.le hMφ_pos.le) (by linarith)
    · exact mul_le_mul (by linarith)
        (div_le_div₀ (hpmin_pos.le.trans (hpow_lo.trans hpow_hi)) hpow_hi hmφ (hφ_bnds u).1)
        (div_nonneg (Real.rpow_nonneg hpos.le _) (φ.nonneg u)) (by linarith)
  constructor
  · -- Part 1: Uniform volume lower bound (Urysohn) and ball upper bound (`subset_closedBall_of_zero_mem_integral_le`).
    let v_low : ℝ := c₁ ^ ((n : ℝ) / ((n : ℝ) - 1)) * vol (unitBall n)
    have hv_low_pos : 0 < v_low := mul_pos (Real.rpow_pos_of_pos hc₁_pos _) (vol_unitBall_pos n)
    let V_hi : ℝ := vol L + 1
    have hV_hi_pos : 0 < V_hi := by linarith [vol_pos_of_hasOriginInInterior hL_int]
    let R_hi : ℝ := ((n : ℝ) * V_hi) / (c₁ * ConvexBody.unitBallVol (n - 1))
    have hR_hi_pos : 0 < R_hi :=
      div_pos (mul_pos hn_pos hV_hi_pos) (mul_pos hc₁_pos (ConvexBody.unitBallVol_pos (n - 1)))
    refine ⟨J₀, v_low, R_hi, hv_low_pos, hR_hi_pos, fun j hj => ?_⟩
    -- Volume upper bound `vol (N j) ≤ vol (M j) ≤ V_hi`.
    have hV_Nj_le : vol (N j) ≤ vol (M j) := by
      have hV1 : (mixedVolumeContext hn2).V₁ (N j) (M j) = vol (M j) :=
        (mixedVolumeContext hn2).V₁_curvatureImage_self hn (hM_int j) (hN_curv j)
      have hmink := (mixedVolumeContext hn2).minkowski_ineq (hN_int j) (hM_int j)
      rw [hV1] at hmink
      have hVM : 0 < vol (M j) := vol_pos_of_hasOriginInInterior (hM_int j)
      have hKn : (vol (M j)) ^ n = (vol (M j)) ^ (n - 1) * vol (M j) := by
        cases n with
        | zero => omega
        | succ k => simp [pow_succ]
      rw [hKn] at hmink
      have hpow_le := le_of_mul_le_mul_right hmink hVM
      exact le_of_pow_le_pow_left₀ (Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by decide) hn2)).ne'
        hVM.le hpow_le
    have hV_Mj_le : vol (M j) ≤ V_hi := by
      have hj3 : J₃ ≤ j := ((le_max_right _ _).trans (le_max_right _ _)).trans hj
      have hd := (abs_lt.mp (by simpa [Real.dist_eq] using hJ₃ j hj3)).2
      dsimp only [V_hi]; linarith
    have hNj_int_eq : ∫ u : Sphere n, supportOnSphere (N j) u *
        curvatureImageFn hn p φ (M j) (hM_int j) u ∂(sphereMeasure n) = (n : ℝ) * vol (N j) := by
      have h1 := (mixedVolumeContext hn2).integral_support_mul_curvatureFn hn (x := 0)
        (hN_int j) (hN_curv j)
      simpa using h1
    refine ⟨?_, ?_⟩
    · -- Urysohn lower volume bound: `v_low ≤ vol (N j)`.
      have hW_le : c₁ * ConvexBody.quermassintegralMixed (n - 1) (N j) ≤ vol (N j) := by
        rw [quermassintegralMixed_sub_one_eq_integral hn2 (N j)]
        have hmono : c₁ * ∫ u : Sphere n, supportOnSphere (N j) u ∂(sphereMeasure n) ≤
            (n : ℝ) * vol (N j) := by
          rw [← hNj_int_eq, ← integral_const_mul]
          refine integral_mono
            (integrable_of_continuous_sphere (continuous_const.mul (continuous_supportOnSphere (N j))))
            (integrable_of_continuous_sphere ((continuous_supportOnSphere (N j)).mul
              (curvatureImageFn hn p φ (M j) (hM_int j)).continuous))
            fun u => by
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_left (hf_bnds j hj u).1
                (supportOnSphere_pos_of_hasOriginInInterior (hN_int j) u).le
        have hdiv := div_le_div_of_nonneg_right hmono hn_pos.le
        rw [mul_div_cancel_left₀ _ hn_pos.ne'] at hdiv
        calc c₁ * ((1 / (n : ℝ)) * ∫ u, supportOnSphere (N j) u ∂(sphereMeasure n))
            = c₁ * (∫ u, supportOnSphere (N j) u ∂(sphereMeasure n)) / (n : ℝ) := by ring
          _ ≤ vol (N j) := hdiv
      have hVN_pos : 0 < vol (N j) := vol_pos_of_hasOriginInInterior (hN_int j)
      have hury := urysohn_ineq hn2 (N j)
      have hW_pow : (ConvexBody.quermassintegralMixed (n - 1) (N j)) ^ n ≤ (vol (N j) / c₁) ^ n := by
        have hW_nn : 0 ≤ ConvexBody.quermassintegralMixed (n - 1) (N j) := by
          rw [quermassintegralMixed_sub_one_eq_integral hn2 (N j)]
          exact mul_nonneg (div_nonneg zero_le_one hn_pos.le)
            (integral_nonneg fun u => (supportOnSphere_pos_of_hasOriginInInterior (hN_int j) u).le)
        exact pow_le_pow_left₀ hW_nn ((le_div_iff₀ hc₁_pos).mpr (by linarith)) n
      have hcomb := hury.trans hW_pow
      rw [div_pow, le_div_iff₀ (pow_pos hc₁_pos n)] at hcomb
      have hVn : (vol (N j)) ^ n = (vol (N j)) ^ (n - 1) * vol (N j) := by
        cases n with
        | zero => omega
        | succ k => simp [pow_succ]
      rw [hVn] at hcomb
      have hcancel : (vol (unitBall n)) ^ (n - 1) * c₁ ^ n ≤ (vol (N j)) ^ (n - 1) :=
        le_of_mul_le_mul_right (by linarith) hVN_pos
      have hpow := Real.rpow_le_rpow
        (mul_nonneg (pow_nonneg (vol_unitBall_pos n).le _) (pow_nonneg hc₁_pos.le _))
        hcancel (inv_nonneg.mpr hn1_pos.le)
      rw [Real.mul_rpow (pow_nonneg (vol_unitBall_pos n).le _) (pow_nonneg hc₁_pos.le _),
        ← Real.rpow_natCast (vol (unitBall n)) (n - 1), ← Real.rpow_natCast c₁ n,
        ← Real.rpow_natCast (vol (N j)) (n - 1),
        ← Real.rpow_mul (vol_unitBall_pos n).le, ← Real.rpow_mul hc₁_pos.le,
        ← Real.rpow_mul hVN_pos.le, Nat.cast_sub hn1] at hpow
      push_cast at hpow
      rw [mul_inv_cancel₀ hn1_pos.ne', Real.rpow_one, Real.rpow_one, ← div_eq_mul_inv] at hpow
      dsimp only [v_low]; linarith
    · -- Ball inclusion `N j ⊆ closedBall 0 R_hi`.
      exact subset_closedBall_of_zero_mem_integral_le hc₁_pos (fun u => (hf_bnds j hj u).1)
        (interior_subset (hN_int j))
        (by rw [hNj_int_eq]; exact mul_le_mul_of_nonneg_left (hV_Nj_le.trans hV_Mj_le) hn_pos.le)
  · -- Part 2: Weak continuity of `areaMeasure (n - 1)` + DCT gives `HasCurvatureFn Nlim f_L`.
    intro σ Nlim hσ_mono hN_lim Q hQ_int
    -- LHS: `V₁(N (σ k), Q) → V₁(Nlim, Q)`.
    have hLHS : Tendsto (fun k => (mixedVolumeContext hn2).V₁ (N (σ k)) Q) atTop
        (𝓝 ((mixedVolumeContext hn2).V₁ Nlim Q)) := by
      change Tendsto (fun k => ConvexBody.mixedQuermassintegral 0 (N (σ k)) Q) atTop
        (𝓝 (ConvexBody.mixedQuermassintegral 0 Nlim Q))
      simp_rw [V₁_eq_inv_mul_integral_areaMeasure hn1]
      exact (tendsto_integral_areaMeasure (continuous_supportOnSphere Q) hN_lim).const_mul _
    -- RHS: `(1/n) ∫ h_Q * f_{σ k} → (1/n) ∫ h_Q * f_L` via DCT.
    have hRHS : Tendsto (fun k => (1 / (n : ℝ)) * ∫ u : Sphere n,
          supportOnSphere Q u * curvatureImageFn hn p φ (M (σ k)) (hM_int (σ k)) u ∂(sphereMeasure n))
        atTop (𝓝 ((1 / (n : ℝ)) * ∫ u : Sphere n,
          supportOnSphere Q u * curvatureImageFn hn p φ L hL_int u ∂(sphereMeasure n))) := by
      refine Tendsto.const_mul _ ?_
      obtain ⟨_, bQ, _, hQ_bnds⟩ := exists_bounds_supportOnSphere hQ_int
      have hσ_ge : ∀ k, J₀ ≤ σ (k + J₀) := fun k => (Nat.le_add_left J₀ k).trans (hσ_mono.id_le _)
      rw [← tendsto_add_atTop_iff_nat J₀]
      refine tendsto_integral_of_dominated_convergence (fun _ => bQ * c₂) ?_ (integrable_const _) ?_ ?_
      · intro k
        exact ((continuous_supportOnSphere Q).mul
          (curvatureImageFn hn p φ (M (σ (k + J₀))) (hM_int (σ (k + J₀)))).continuous).aestronglyMeasurable
      · intro k
        refine Eventually.of_forall fun u => ?_
        have hQpos := (supportOnSphere_pos_of_hasOriginInInterior hQ_int u).le
        have hfpos := (curvatureImageFn hn p φ (M (σ (k + J₀))) (hM_int (σ (k + J₀)))).nonneg u
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hQpos hfpos)]
        exact mul_le_mul (hQ_bnds u).2 (hf_bnds (σ (k + J₀)) (hσ_ge k) u).2 hfpos (hQpos.trans (hQ_bnds u).2)
      · refine Eventually.of_forall fun u => ?_
        have hM_sub : Tendsto (fun k => M (σ (k + J₀))) atTop (𝓝 L) :=
          (hM_lim.comp hσ_mono.tendsto_atTop).comp (tendsto_add_atTop_nat J₀)
        have hc_sub : Tendsto (fun k => cSeq (σ (k + J₀))) atTop (𝓝 cL) :=
          (hc_lim.comp hσ_mono.tendsto_atTop).comp (tendsto_add_atTop_nat J₀)
        have hsupp : Tendsto (fun k => supportOnSphere (M (σ (k + J₀))) u) atTop
            (𝓝 (supportOnSphere L u)) := by
          rw [Metric.tendsto_atTop] at hM_sub ⊢
          intro ε hε; obtain ⟨N, hN⟩ := hM_sub ε hε
          exact ⟨N, fun k hk => by rw [Real.dist_eq]; exact (abs_supportOnSphere_sub_le_dist _ _ u).trans_lt (hN k hk)⟩
        have hpow : Tendsto (fun k => (supportOnSphere (M (σ (k + J₀))) u) ^ (p - 1)) atTop
            (𝓝 ((supportOnSphere L u) ^ (p - 1))) :=
          (Real.continuousAt_rpow_const _ (p - 1)
            (Or.inl (supportOnSphere_pos_of_hasOriginInInterior hL_int u).ne')).tendsto.comp hsupp
        exact (hc_sub.mul (hpow.div_const (φ u))).const_mul (supportOnSphere Q u)
    have heq : (fun k => (mixedVolumeContext hn2).V₁ (N (σ k)) Q) =
        fun k => (1 / (n : ℝ)) * ∫ u : Sphere n,
          supportOnSphere Q u * curvatureImageFn hn p φ (M (σ k)) (hM_int (σ k)) u ∂(sphereMeasure n) :=
      funext fun k => hN_curv (σ k) Q hQ_int
    rw [heq] at hLHS
    exact tendsto_nhds_unique hLHS hRHS

/-- **Unconditional `[Ivaki2016, Theorem 7.6]` — non-even case (`p ≤ -n + 1`, including `p = -n`)**. -/
theorem curvatureImage_continuous_non_even {n : ℕ} (hn2 : 2 ≤ n)
    {p : ℝ} (hp_hi : p ≤ -(n : ℝ) + 1) (φ : PosContSphere n) :
    CurvatureImageContinuous (curvatureImageOp_non_even hn2 hp_hi φ) := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hp1 : p ≠ 1 := by have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2; linarith
  let Λ := curvatureImageOp_non_even hn2 hp_hi φ
  intro M L hM hL_int hM_lim
  have hL_cent : SatisfiesCentroidCond p φ L :=
    satisfiesCentroidCond_of_tendsto p φ.continuous φ.pos hL_int hM_lim (fun j => (hM j).2)
  obtain ⟨⟨J₀, v_low, R_hi, hv_low, _, hpre⟩, hcurv_lim⟩ :=
    curvatureImage_precompact_and_limit_curv hn2 φ (M := M) (N := fun j => Λ.op (M j))
      (fun j => (hM j).1) hL_int hM_lim
      (fun j => Λ.op_hasOriginInInterior (hM j).1 (hM j).2)
      (fun j => Λ.op_hasCurvatureFn (hM j).1 (hM j).2)
  refine tendsto_of_subseq_tendsto_eq fun σ hσ_mono => ?_
  have hcomp := ConvexBody.isCompact_setOf_subset (isCompact_closedBall (0 : E n) R_hi)
  have hmem : ∀ k, (Λ.op (M (σ (k + J₀))) : Set (E n)) ⊆ Metric.closedBall 0 R_hi := fun k =>
    (hpre (σ (k + J₀)) ((Nat.le_add_left J₀ k).trans (hσ_mono.id_le _))).2
  obtain ⟨Nlim, _, τ₀, hτ₀_mono, hNlim_lim⟩ := hcomp.tendsto_subseq hmem
  let τ : ℕ → ℕ := fun k => τ₀ k + J₀
  have hτ_mono : StrictMono τ := fun a b hab => Nat.add_lt_add_right (hτ₀_mono hab) J₀
  have hρ_mono : StrictMono (σ ∘ τ) := hσ_mono.comp hτ_mono
  have hNlim_vol : v_low ≤ vol Nlim :=
    ge_of_tendsto (ConvexBody.continuous_volume_real.continuousAt.tendsto.comp hNlim_lim)
      (Eventually.of_forall fun k =>
        (hpre (σ (τ k)) ((Nat.le_add_left J₀ (τ₀ k)).trans (hσ_mono.id_le _))).1)
  have hNlim_int_ne : (interior (Nlim : Set (E n))).Nonempty := by
    have hv : 0 < (volume : Measure (E n)) (Nlim : Set (E n)) := pos_iff_ne_zero.mpr fun h0 => by
      have hpos : 0 < vol Nlim := hv_low.trans_le hNlim_vol
      rw [vol, measureReal_def, h0, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos
    exact Nlim.convex.addHaar_pos_iff_interior_nonempty.mp hv
  obtain ⟨eNlim, heNlim_int, _, heNlim_cent⟩ := exists_entropyPoint_anisotropic hn2 hp_hi φ hNlim_int_ne
  have h0_eq : (0 : E n) = eNlim := tendsto_nhds_unique tendsto_const_nhds
    (tendsto_entropyPoint_anisotropic hn2 hp_hi φ hNlim_int_ne hNlim_lim
      (e := fun _ => (0 : E n)) (fun k => Λ.op_hasOriginInInterior (hM (σ (τ k))).1 (hM (σ (τ k))).2)
      (fun k => by simpa using Λ.op_centroid (hM (σ (τ k))).1 (hM (σ (τ k))).2) heNlim_int heNlim_cent)
  have hNlim_int : HasOriginInInterior Nlim := (h0_eq ▸ heNlim_int : (0 : E n) ∈ interior (Nlim : Set (E n)))
  have hNlim_cent : SatisfiesCentroidCond p φ Nlim := by
    rw [← h0_eq, neg_zero, translate_zero] at heNlim_cent; exact heNlim_cent
  have hNlim_curv := hcurv_lim hρ_mono hNlim_lim
  have hNlim_eq : Nlim = Λ.op L :=
    curvatureImage_unique hn (mixedVolumeContext hn2) hp1 φ hL_int
      hNlim_int (Λ.op_hasOriginInInterior hL_int hL_cent)
      hNlim_curv (Λ.op_hasCurvatureFn hL_int hL_cent) hNlim_cent (Λ.op_centroid hL_int hL_cent)
  exact ⟨τ, hτ_mono, hNlim_eq ▸ hNlim_lim⟩

/-- **Unconditional `[Ivaki2016, Theorem 7.6]` — isotropic case (`p < 1, φ ≡ 1`)**. -/
theorem curvatureImage_continuous_isotropic {n : ℕ} (hn2 : 2 ≤ n)
    {p : ℝ} (hp_hi : p < 1) :
    CurvatureImageContinuous (curvatureImageOp_isotropic hn2 hp_hi) := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  let Λ := curvatureImageOp_isotropic hn2 hp_hi
  intro M L hM hL_int hM_lim
  have hL_cent : SatisfiesCentroidCond p (PosContSphere.one n) L :=
    satisfiesCentroidCond_of_tendsto p (PosContSphere.one n).continuous (PosContSphere.one n).pos
      hL_int hM_lim (fun j => (hM j).2)
  obtain ⟨⟨J₀, v_low, R_hi, hv_low, _, hpre⟩, hcurv_lim⟩ :=
    curvatureImage_precompact_and_limit_curv hn2 (PosContSphere.one n)
      (M := M) (N := fun j => Λ.op (M j))
      (fun j => (hM j).1) hL_int hM_lim
      (fun j => Λ.op_hasOriginInInterior (hM j).1 (hM j).2)
      (fun j => Λ.op_hasCurvatureFn (hM j).1 (hM j).2)
  refine tendsto_of_subseq_tendsto_eq fun σ hσ_mono => ?_
  have hcomp := ConvexBody.isCompact_setOf_subset (isCompact_closedBall (0 : E n) R_hi)
  have hmem : ∀ k, (Λ.op (M (σ (k + J₀))) : Set (E n)) ⊆ Metric.closedBall 0 R_hi := fun k =>
    (hpre (σ (k + J₀)) ((Nat.le_add_left J₀ k).trans (hσ_mono.id_le _))).2
  obtain ⟨Nlim, _, τ₀, hτ₀_mono, hNlim_lim⟩ := hcomp.tendsto_subseq hmem
  let τ : ℕ → ℕ := fun k => τ₀ k + J₀
  have hτ_mono : StrictMono τ := fun a b hab => Nat.add_lt_add_right (hτ₀_mono hab) J₀
  have hρ_mono : StrictMono (σ ∘ τ) := hσ_mono.comp hτ_mono
  have hNlim_vol : v_low ≤ vol Nlim :=
    ge_of_tendsto (ConvexBody.continuous_volume_real.continuousAt.tendsto.comp hNlim_lim)
      (Eventually.of_forall fun k =>
        (hpre (σ (τ k)) ((Nat.le_add_left J₀ (τ₀ k)).trans (hσ_mono.id_le _))).1)
  have hNlim_int_ne : (interior (Nlim : Set (E n))).Nonempty := by
    have hv : 0 < (volume : Measure (E n)) (Nlim : Set (E n)) := pos_iff_ne_zero.mpr fun h0 => by
      have hpos : 0 < vol Nlim := hv_low.trans_le hNlim_vol
      rw [vol, measureReal_def, h0, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos
    exact Nlim.convex.addHaar_pos_iff_interior_nonempty.mp hv
  obtain ⟨eNlim, heNlim_int, heNlim_cent⟩ := exists_entropyPoint_isotropic hn2 hp_hi hNlim_int_ne
  have h0_eq : (0 : E n) = eNlim := tendsto_nhds_unique tendsto_const_nhds
    (tendsto_entropyPoint_isotropic hn2 hp_hi hNlim_int_ne hNlim_lim
      (e := fun _ => (0 : E n)) (fun k => Λ.op_hasOriginInInterior (hM (σ (τ k))).1 (hM (σ (τ k))).2)
      (fun k => by simpa using Λ.op_centroid (hM (σ (τ k))).1 (hM (σ (τ k))).2) heNlim_int heNlim_cent)
  have hNlim_int : HasOriginInInterior Nlim := (h0_eq ▸ heNlim_int : (0 : E n) ∈ interior (Nlim : Set (E n)))
  have hNlim_cent : SatisfiesCentroidCond p (PosContSphere.one n) Nlim := by
    rw [← h0_eq, neg_zero, translate_zero] at heNlim_cent; exact heNlim_cent
  have hNlim_curv := hcurv_lim hρ_mono hNlim_lim
  have hNlim_eq : Nlim = Λ.op L :=
    curvatureImage_unique hn (mixedVolumeContext hn2) hp_hi.ne (PosContSphere.one n) hL_int
      hNlim_int (Λ.op_hasOriginInInterior hL_int hL_cent)
      hNlim_curv (Λ.op_hasCurvatureFn hL_int hL_cent) hNlim_cent (Λ.op_centroid hL_int hL_cent)
  exact ⟨τ, hτ_mono, hNlim_eq ▸ hNlim_lim⟩

/-- **Unconditional `[Ivaki2016, Theorem 7.6]` — origin-symmetric even case (`p ≠ 1, φ.IsEven`)**. -/
theorem curvatureImageEven_continuous {n : ℕ} (hn2 : 2 ≤ n)
    {p : ℝ} (hp1 : p ≠ 1) {φ : PosContSphere n} (hφ_even : φ.IsEven)
    {M : ℕ → ConvexBody (E n)} {L : ConvexBody (E n)}
    (hM_sym : ∀ j, IsOriginSymmetric (M j))
    (hM_int : ∀ j, HasOriginInInterior (M j))
    (hL_int : HasOriginInInterior L)
    (hM_lim : Tendsto M atTop (𝓝 L)) :
    Tendsto (fun j => curvatureImageEven hn2 p hφ_even (M j)) atTop
      (𝓝 (curvatureImageEven hn2 p hφ_even L)) := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hL_sym : IsOriginSymmetric L := isOriginSymmetric_of_tendsto hM_sym hM_lim
  let N : ℕ → ConvexBody (E n) := fun j => curvatureImageEven hn2 p hφ_even (M j)
  have hN_spec := fun j => curvatureImageEven_spec hn2 p hφ_even (hM_sym j) (hM_int j)
  have hNL_spec := curvatureImageEven_spec hn2 p hφ_even hL_sym hL_int
  obtain ⟨⟨J₀, v_low, R_hi, hv_low, _, hpre⟩, hcurv_lim⟩ :=
    curvatureImage_precompact_and_limit_curv hn2 φ (M := M) (N := N)
      hM_int hL_int hM_lim (fun j => (hN_spec j).2.1) (fun j => (hN_spec j).2.2.1)
  refine tendsto_of_subseq_tendsto_eq fun σ hσ_mono => ?_
  have hcomp := ConvexBody.isCompact_setOf_subset (isCompact_closedBall (0 : E n) R_hi)
  have hmem : ∀ k, (N (σ (k + J₀)) : Set (E n)) ⊆ Metric.closedBall 0 R_hi := fun k =>
    (hpre (σ (k + J₀)) ((Nat.le_add_left J₀ k).trans (hσ_mono.id_le _))).2
  obtain ⟨Nlim, _, τ₀, hτ₀_mono, hNlim_lim⟩ := hcomp.tendsto_subseq hmem
  let τ : ℕ → ℕ := fun k => τ₀ k + J₀
  have hτ_mono : StrictMono τ := fun a b hab => Nat.add_lt_add_right (hτ₀_mono hab) J₀
  have hρ_mono : StrictMono (σ ∘ τ) := hσ_mono.comp hτ_mono
  have hNlim_vol : v_low ≤ vol Nlim :=
    ge_of_tendsto (ConvexBody.continuous_volume_real.continuousAt.tendsto.comp hNlim_lim)
      (Eventually.of_forall fun k =>
        (hpre (σ (τ k)) ((Nat.le_add_left J₀ (τ₀ k)).trans (hσ_mono.id_le _))).1)
  have hNlim_int_ne : (interior (Nlim : Set (E n))).Nonempty := by
    have hv : 0 < (volume : Measure (E n)) (Nlim : Set (E n)) := pos_iff_ne_zero.mpr fun h0 => by
      have hpos : 0 < vol Nlim := hv_low.trans_le hNlim_vol
      rw [vol, measureReal_def, h0, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos
    exact Nlim.convex.addHaar_pos_iff_interior_nonempty.mp hv
  have hNlim_sym : IsOriginSymmetric Nlim :=
    isOriginSymmetric_of_tendsto (fun k => (hN_spec (σ (τ k))).1) hNlim_lim
  have hNlim_int : HasOriginInInterior Nlim := by
    obtain ⟨x, hx⟩ := hNlim_int_ne
    have hnx : -x ∈ interior (Nlim : Set (E n)) := by
      have hneg_eq : (Homeomorph.neg (E n)) '' (Nlim : Set (E n)) = (Nlim : Set (E n)) := by
        ext z; simp only [Set.mem_image, Homeomorph.coe_neg]
        exact ⟨by rintro ⟨y, hy, rfl⟩; exact hNlim_sym y hy, fun hz => ⟨-z, hNlim_sym z hz, neg_neg z⟩⟩
      rw [← hneg_eq, ← (Homeomorph.neg (E n)).image_interior]
      exact ⟨x, hx, rfl⟩
    have h0 : (0 : E n) = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) := by module
    rw [HasOriginInInterior, h0]
    exact Nlim.convex.interior hx hnx (by norm_num) (by norm_num) (by norm_num)
  have hNlim_cent : SatisfiesCentroidCond p φ Nlim :=
    satisfiesCentroidCond_of_even_symmetric p hφ_even hNlim_sym
  have hNlim_curv := hcurv_lim hρ_mono hNlim_lim
  have hNlim_eq : Nlim = curvatureImageEven hn2 p hφ_even L :=
    curvatureImage_unique hn (mixedVolumeContext hn2) hp1 φ hL_int
      hNlim_int hNL_spec.2.1 hNlim_curv hNL_spec.2.2.1 hNlim_cent hNL_spec.2.2.2
  exact ⟨τ, hτ_mono, hNlim_eq ▸ hNlim_lim⟩

end

end CurvatureImageIterations
