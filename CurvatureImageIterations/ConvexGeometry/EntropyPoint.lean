import CurvatureImageIterations.ConvexGeometry.BusemannAndDivergence
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Entropy Points, Continuity, and Unconditional `CurvatureImageOp`

This module proves [Ivaki2016, Lemma 3.1, Theorem 7.1] unconditionally for all `2 ≤ n` and
constructs the curvature image operator `CurvatureImageOp` unconditionally:

* First-order optimality (`satisfiesCentroidCond_of_isLocalExtremum_rpow`,
  `satisfiesCentroidCond_of_isLocalMin_log`): any interior local extremizer of the `p`-energy
  satisfies `SatisfiesCentroidCond p φ (translate M (-e))`.
* Strict midpoint uniqueness (`isUniqueMinimizer_negEnergy`, `isUniqueMinimizer_logEnergy`,
  `isUniqueMaximizer_posEnergy`): any interior critical point is the unique global extremizer
  of the corresponding energy functional on all of `M`.
* `exists_entropyPoint_anisotropic` (`-n ≤ p ≤ -n + 1`, arbitrary `φ ∈ C⁺(𝕊ⁿ⁻¹)`): existence of
  the unique interior entropy point `e_p^φ(M) ∈ int M` via critical boundary blow-up.
* `exists_entropyPoint_isotropic` (`-n ≤ p < 1`, `φ ≡ 1`): existence of the unique interior
  entropy point `e_p(M) ∈ int M` via Busemann's Theorem 1.12 and Guan–Ni hyperplane reflection.
* `tendsto_entropyPoint_anisotropic` and `tendsto_entropyPoint_isotropic` ([Ivaki2016, Thm. 7.1]):
  Hausdorff continuity of the entropy point map.
* Unconditional constructors `curvatureImageOp_non_even`, `curvatureImageOp_isotropic`, and
  `curvatureImageEven` (on origin-symmetric bodies for even `φ`).
-/

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal
open Set Metric Filter MeasureTheory

namespace CurvatureImageIterations

noncomputable section

/-! ### Helper: strict `lintegral` inequality from strict pointwise inequality on a positive-measure set -/

lemma lintegral_lt_of_le_of_lt_on {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ≥0∞} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_fin : ∫⁻ x, f x ∂μ ≠ ⊤)
    (hfg : ∀ x, f x ≤ g x)
    {U : Set α} (hU_pos : 0 < μ U) (hlt : ∀ x ∈ U, f x < g x) :
    ∫⁻ x, f x ∂μ < ∫⁻ x, g x ∂μ := by
  let d : α → ℝ≥0∞ := fun x => g x - f x
  have hd_meas : Measurable d := hg_meas.sub hf_meas
  have hsum : ∀ x, f x + d x = g x := fun x => add_tsub_cancel_of_le (hfg x)
  have hU_sub : U ⊆ Function.support d := fun x hx =>
    (tsub_pos_iff_lt.mpr (hlt x hx)).ne'
  have hd_pos : 0 < ∫⁻ x, d x ∂μ := by
    rw [lintegral_pos_iff_support hd_meas]
    exact hU_pos.trans_le (measure_mono hU_sub)
  have hadd : ∫⁻ x, g x ∂μ = (∫⁻ x, f x ∂μ) + (∫⁻ x, d x ∂μ) := by
    rw [← lintegral_add_left hf_meas]
    exact lintegral_congr fun x => (hsum x).symm
  rw [hadd]
  exact ENNReal.lt_add_right hf_fin hd_pos.ne'

/-! ### Energy functionals on a convex body `M` -/

/-- Extended-real `p`-energy functional for `p < 0`:
`ℰ_{p,φ}(M, x) = ∫⁻_{𝕊ⁿ⁻¹} (φ(u))⁻¹ (h_M(u) - ⟪x, u⟫)_+^p dσ(u) ∈ [0, ∞]`. -/
def negEnergy {n : ℕ} (p : ℝ) (φ : PosContSphere n) (M : ConvexBody (E n)) (x : E n) : ℝ≥0∞ :=
  ∫⁻ u : Sphere n,
    (ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere M u - ⟪x, u.1⟫)) ^ p
    ∂(sphereMeasure n)

/-- Extended-real shifted logarithmic energy for `p = 0` with upper bound parameter `D > 0`:
`ℰ_{0,D}(M, x) = ∫⁻_{𝕊ⁿ⁻¹} log(D / (h_M(u) - ⟪x, u⟫)) dσ(u) ∈ [0, ∞]`. -/
def logEnergy {n : ℕ} (D : ℝ) (M : ConvexBody (E n)) (x : E n) : ℝ≥0∞ :=
  ∫⁻ u : Sphere n,
    (if supportOnSphere M u - ⟪x, u.1⟫ ≤ 0 then (⊤ : ℝ≥0∞)
     else ENNReal.ofReal (Real.log (D / (supportOnSphere M u - ⟪x, u.1⟫))))
    ∂(sphereMeasure n)

/-- Real-valued `p`-energy functional for `0 < p < 1` (`φ ≡ 1`):
`F_p(M, x) = ∫_{𝕊ⁿ⁻¹} (h_M(u) - ⟪x, u⟫)^p dσ(u)`. -/
def posEnergy {n : ℕ} (p : ℝ) (M : ConvexBody (E n)) (x : E n) : ℝ :=
  ∫ u : Sphere n, (supportOnSphere M u - ⟪x, u.1⟫) ^ p ∂(sphereMeasure n)

lemma supportOnSphere_sub_inner_eq_translate {n : ℕ} (M : ConvexBody (E n)) (x : E n) (u : Sphere n) :
    supportOnSphere M u - ⟪x, u.1⟫ = supportOnSphere (translate M (-x)) u := by
  change supportFn M u.1 - ⟪x, u.1⟫ = supportFn (translate M (-x)) u.1
  rw [supportFn_translate, inner_neg_left]; ring

lemma supportOnSphere_sub_inner_nonneg {n : ℕ} {M : ConvexBody (E n)} {x : E n}
    (hx : x ∈ M) (u : Sphere n) : 0 ≤ supportOnSphere M u - ⟪x, u.1⟫ :=
  sub_nonneg.mpr (inner_le_supportFn hx u.1)

lemma supportOnSphere_sub_inner_pos {n : ℕ} {M : ConvexBody (E n)} {x : E n}
    (hx : x ∈ interior (M : Set (E n))) (u : Sphere n) :
    0 < supportOnSphere M u - ⟪x, u.1⟫ := by
  rw [supportOnSphere_sub_inner_eq_translate]
  exact supportOnSphere_pos_of_hasOriginInInterior (hasOriginInInterior_translate_neg hx) u

lemma negEnergy_eq_ofReal_integral {n : ℕ} {p : ℝ} (φ : PosContSphere n)
    {M : ConvexBody (E n)} {x : E n} (hx : x ∈ interior (M : Set (E n))) :
    negEnergy p φ M x =
      ENNReal.ofReal (∫ u : Sphere n,
        (supportOnSphere M u - ⟪x, u.1⟫) ^ p / φ u ∂(sphereMeasure n)) := by
  have hint : Integrable (fun u : Sphere n => (supportOnSphere M u - ⟪x, u.1⟫) ^ p / φ u)
      (sphereMeasure n) := by
    refine integrable_of_continuous_sphere ?_
    exact (((continuous_supportOnSphere M).sub
      (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal)).rpow_const fun u =>
        Or.inl (supportOnSphere_sub_inner_pos hx u).ne').div φ.continuous fun u => φ.ne_zero u
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun u => div_nonneg
      (Real.rpow_nonneg (supportOnSphere_sub_inner_pos hx u).le p) (φ.nonneg u))]
  refine lintegral_congr fun u => ?_
  have hpos := supportOnSphere_sub_inner_pos hx u
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (φ.nonneg u)),
    ENNReal.ofReal_inv_of_pos (φ.pos u), ← ENNReal.ofReal_rpow_of_pos hpos]

lemma negEnergy_lt_top {n : ℕ} {p : ℝ} (φ : PosContSphere n)
    {M : ConvexBody (E n)} {x : E n} (hx : x ∈ interior (M : Set (E n))) :
    negEnergy p φ M x < ⊤ := by
  rw [negEnergy_eq_ofReal_integral φ hx]; exact ENNReal.ofReal_lt_top

lemma logEnergy_eq_ofReal_integral {n : ℕ} {D : ℝ} {M : ConvexBody (E n)} {x : E n}
    (hx : x ∈ interior (M : Set (E n)))
    (hD : ∀ u : Sphere n, supportOnSphere M u - ⟪x, u.1⟫ ≤ D) :
    logEnergy D M x =
      ENNReal.ofReal (∫ u : Sphere n,
        Real.log (D / (supportOnSphere M u - ⟪x, u.1⟫)) ∂(sphereMeasure n)) := by
  have hDpos : ∀ u : Sphere n, 0 < D / (supportOnSphere M u - ⟪x, u.1⟫) := fun u =>
    div_pos ((supportOnSphere_sub_inner_pos hx u).trans_le (hD u))
      (supportOnSphere_sub_inner_pos hx u)
  have hge1 : ∀ u : Sphere n, 1 ≤ D / (supportOnSphere M u - ⟪x, u.1⟫) := fun u =>
    (one_le_div (supportOnSphere_sub_inner_pos hx u)).mpr (hD u)
  have hint : Integrable (fun u : Sphere n => Real.log (D / (supportOnSphere M u - ⟪x, u.1⟫)))
      (sphereMeasure n) := by
    refine integrable_of_continuous_sphere ?_
    refine Real.continuousOn_log.comp_continuous
      (continuous_const.div ((continuous_supportOnSphere M).sub
        (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal))
        fun u => (supportOnSphere_sub_inner_pos hx u).ne')
      fun u => (hDpos u).ne'
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun u => Real.log_nonneg (hge1 u))]
  refine lintegral_congr fun u => ?_
  have hpos := supportOnSphere_sub_inner_pos hx u
  simp only [not_le.mpr hpos, ↓reduceIte]

lemma logEnergy_lt_top {n : ℕ} {D : ℝ} {M : ConvexBody (E n)} {x : E n}
    (hx : x ∈ interior (M : Set (E n)))
    (hD : ∀ u : Sphere n, supportOnSphere M u - ⟪x, u.1⟫ ≤ D) :
    logEnergy D M x < ⊤ := by
  rw [logEnergy_eq_ofReal_integral hx hD]; exact ENNReal.ofReal_lt_top

/-! ### First-order optimality: interior local extremizer satisfies (3.2) -/

/-- If `e ∈ interior M` is a local minimizer or local maximizer of
`x ↦ ∫ (h_M(u) - ⟪x, u⟫)^p / φ(u) dσ` (`p ≠ 0`), then `translate M (-e)` satisfies (3.2). -/
theorem satisfiesCentroidCond_of_isLocalExtremum_rpow {n : ℕ} (hn : 0 < n)
    {p : ℝ} (hp0 : p ≠ 0) (φ : PosContSphere n)
    {M : ConvexBody (E n)} {e : E n} (he : e ∈ interior (M : Set (E n)))
    (hext : ∀ v : E n,
      IsLocalMin (fun t : ℝ => ∫ u : Sphere n,
        (supportOnSphere M u - ⟪e + t • v, u.1⟫) ^ p / φ u ∂(sphereMeasure n)) 0 ∨
      IsLocalMax (fun t : ℝ => ∫ u : Sphere n,
        (supportOnSphere M u - ⟪e + t • v, u.1⟫) ^ p / φ u ∂(sphereMeasure n)) 0) :
    SatisfiesCentroidCond p φ (translate M (-e)) := by
  let Me : ConvexBody (E n) := translate M (-e)
  have hMe : HasOriginInInterior Me := hasOriginInInterior_translate_neg he
  obtain ⟨a, b, ha_pos, hMe_bnds⟩ := exists_bounds_supportOnSphere hMe
  obtain ⟨m_φ, _, hmφ_pos, hφ_bnds⟩ := φ.exists_bounds hn
  have hderiv : ∀ v : E n,
      HasDerivAt (fun t : ℝ => ∫ u : Sphere n,
          (supportOnSphere M u - ⟪e + t • v, u.1⟫) ^ p / φ u ∂(sphereMeasure n))
        (-p * ⟪v, ∫ u : Sphere n,
          (φ u * (supportOnSphere Me u) ^ (1 - p))⁻¹ • u.1 ∂(sphereMeasure n)⟫) 0 := by
    intro v
    let δ : ℝ := a / (2 * (‖v‖ + 1))
    have hδ_pos : 0 < δ := div_pos ha_pos (by positivity)
    let F : ℝ → Sphere n → ℝ := fun t u =>
      (supportOnSphere Me u - t * ⟪v, u.1⟫) ^ p / φ u
    let F' : ℝ → Sphere n → ℝ := fun t u =>
      (-p * ⟪v, u.1⟫ * (supportOnSphere Me u - t * ⟪v, u.1⟫) ^ (p - 1)) / φ u
    have hFeq : ∀ t : ℝ, (fun u : Sphere n => (supportOnSphere M u - ⟪e + t • v, u.1⟫) ^ p / φ u) =
        F t := by
      intro t; funext u
      dsimp only [F]
      have hsub : supportOnSphere M u - ⟪e + t • v, u.1⟫ = supportOnSphere Me u - t * ⟪v, u.1⟫ := by
        rw [inner_add_left, real_inner_smul_left, ← supportOnSphere_sub_inner_eq_translate M e u]
        ring
      rw [hsub]
    have hpos_on : ∀ t ∈ Metric.ball (0 : ℝ) δ, ∀ u : Sphere n,
        a / 2 ≤ supportOnSphere Me u - t * ⟪v, u.1⟫ ∧
        supportOnSphere Me u - t * ⟪v, u.1⟫ ≤ b + a / 2 := by
      intro t ht u
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      have hinner : |t * ⟪v, u.1⟫| ≤ a / 2 := by
        rw [abs_mul]
        have h1 : |⟪v, u.1⟫| ≤ ‖v‖ := by
          simpa [hu1] using abs_real_inner_le_norm v u.1
        have h2 : |t| * ‖v‖ ≤ |t| * (‖v‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
        have h3 : |t| * (‖v‖ + 1) < a / 2 := by
          have := (lt_div_iff₀ (by positivity : 0 < 2 * (‖v‖ + 1))).mp ht
          linarith
        exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg t)).trans (h2.trans h3.le)
      have habs := abs_le.mp hinner
      exact ⟨by linarith [(hMe_bnds u).1], by linarith [(hMe_bnds u).2]⟩
    let C : ℝ := |p| * ‖v‖ * max ((a / 2) ^ (p - 1)) ((b + a / 2) ^ (p - 1)) / m_φ
    have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) (sphereMeasure n) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with t ht
      refine ((((continuous_supportOnSphere Me).sub
        (continuous_const.mul (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal))).rpow_const
        fun u => Or.inl ((half_pos ha_pos).trans_le (hpos_on t ht u).1).ne').div
        φ.continuous fun u => φ.ne_zero u).aestronglyMeasurable
    have hF_int : Integrable (F 0) (sphereMeasure n) := by
      refine integrable_of_continuous_sphere ?_
      exact (((continuous_supportOnSphere Me).sub
        (continuous_const.mul (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal))).rpow_const
        fun u => Or.inl ((half_pos ha_pos).trans_le (hpos_on 0 (Metric.mem_ball_self hδ_pos) u).1).ne').div
        φ.continuous fun u => φ.ne_zero u
    have hF'_meas : AEStronglyMeasurable (F' 0) (sphereMeasure n) := by
      refine ((((continuous_const.mul
        (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal)).mul
        (((continuous_supportOnSphere Me).sub
          (continuous_const.mul (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal))).rpow_const
          fun u => Or.inl ((half_pos ha_pos).trans_le (hpos_on 0 (Metric.mem_ball_self hδ_pos) u).1).ne'))).div
        φ.continuous fun u => φ.ne_zero u).aestronglyMeasurable
    have hbound : ∀ᵐ u ∂(sphereMeasure n), ∀ t ∈ Metric.ball (0 : ℝ) δ, ‖F' t u‖ ≤ C := by
      refine Eventually.of_forall fun u t ht => ?_
      have hb := hpos_on t ht u
      have hpos : 0 < supportOnSphere Me u - t * ⟪v, u.1⟫ := (half_pos ha_pos).trans_le hb.1
      have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      rw [Real.norm_eq_abs]
      dsimp only [F', C]
      rw [abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos (φ.pos u),
        abs_of_pos (Real.rpow_pos_of_pos hpos _)]
      have hrpow_le : (supportOnSphere Me u - t * ⟪v, u.1⟫) ^ (p - 1) ≤
          max ((a / 2) ^ (p - 1)) ((b + a / 2) ^ (p - 1)) := by
        rcases le_or_gt 0 (p - 1) with hp1 | hp1
        · exact (Real.rpow_le_rpow hpos.le hb.2 hp1).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos (half_pos ha_pos) hb.1 hp1.le).trans (le_max_left _ _)
      have hnum : |p| * |⟪v, u.1⟫| * (supportOnSphere Me u - t * ⟪v, u.1⟫) ^ (p - 1) ≤
          |p| * ‖v‖ * max ((a / 2) ^ (p - 1)) ((b + a / 2) ^ (p - 1)) := by
        have h1 : |⟪v, u.1⟫| ≤ ‖v‖ := by simpa [hu1] using abs_real_inner_le_norm v u.1
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg p)) hrpow_le
          (Real.rpow_nonneg hpos.le _) (mul_nonneg (abs_nonneg p) (norm_nonneg v))
      exact div_le_div₀ (mul_nonneg (mul_nonneg (abs_nonneg p) (norm_nonneg v))
          ((Real.rpow_nonneg (half_pos ha_pos).le _).trans (le_max_left _ _)))
        hnum hmφ_pos (hφ_bnds u).1
    have hdiff : ∀ᵐ u ∂(sphereMeasure n), ∀ t ∈ Metric.ball (0 : ℝ) δ,
        HasDerivAt (F · u) (F' t u) t := by
      refine Eventually.of_forall fun u t ht => ?_
      have hpos : 0 < supportOnSphere Me u - t * ⟪v, u.1⟫ :=
        (half_pos ha_pos).trans_le (hpos_on t ht u).1
      have hlin : HasDerivAt (fun s : ℝ => supportOnSphere Me u - s * ⟪v, u.1⟫) (-⟪v, u.1⟫) t := by
        have h1 := ((hasDerivAt_id t).mul_const ⟪v, u.1⟫).const_sub (supportOnSphere Me u)
        simpa only [id_eq, one_mul] using h1
      have hpow := hlin.rpow_const (p := p) (Or.inl hpos.ne')
      refine (hpow.div_const (φ u)).congr_deriv ?_
      dsimp only [F']; ring
    have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds (0 : ℝ) hδ_pos) hF_meas hF_int hF'_meas hbound
      (integrable_const C) hdiff).2
    have hfun_eq : (fun t : ℝ => ∫ u : Sphere n,
          (supportOnSphere M u - ⟪e + t • v, u.1⟫) ^ p / φ u ∂(sphereMeasure n)) =
        fun t : ℝ => ∫ u : Sphere n, F t u ∂(sphereMeasure n) := by
      funext t; rw [hFeq t]
    rw [hfun_eq]
    refine hres.congr_deriv ?_
    have hint_vec : Integrable (fun u : Sphere n =>
        (φ u * (supportOnSphere Me u) ^ (1 - p))⁻¹ • u.1) (sphereMeasure n) := by
      have : CompactSpace (Sphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
      exact (((φ.continuous.mul ((continuous_supportOnSphere Me).rpow_const fun u =>
        Or.inl (supportOnSphere_pos_of_hasOriginInInterior hMe u).ne')).inv₀ fun u =>
          mul_ne_zero (φ.ne_zero u)
            (Real.rpow_pos_of_pos (supportOnSphere_pos_of_hasOriginInInterior hMe u) _).ne').smul
        continuous_subtypeVal).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hclm := ContinuousLinearMap.integral_comp_comm (innerSL ℝ v) hint_vec
    change ∫ u : Sphere n, F' 0 u ∂(sphereMeasure n) =
      -p * innerSL ℝ v (∫ u : Sphere n, (φ u * (supportOnSphere Me u) ^ (1 - p))⁻¹ • u.1
        ∂(sphereMeasure n))
    rw [← hclm, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only [F']
    have hpos : 0 < supportOnSphere Me u := supportOnSphere_pos_of_hasOriginInInterior hMe u
    simp only [zero_mul, sub_zero, innerSL_apply_apply, real_inner_smul_right, mul_inv]
    rw [← Real.rpow_neg hpos.le, show -(1 - p) = p - 1 by ring]
    ring
  -- Evaluating `hderiv` at `v = I` gives `‖I‖^2 = 0`, hence `I = 0`.
  let I : E n := ∫ u : Sphere n,
    (φ u * (supportOnSphere Me u) ^ (1 - p))⁻¹ • u.1 ∂(sphereMeasure n)
  have hzero : -p * ⟪I, I⟫ = 0 := by
    rcases hext I with hmin | hmax
    · exact hmin.hasDerivAt_eq_zero (hderiv I)
    · exact hmax.hasDerivAt_eq_zero (hderiv I)
  have hinner0 : ⟪I, I⟫ = 0 := (mul_eq_zero.mp hzero).resolve_left (neg_ne_zero.mpr hp0)
  exact inner_self_eq_zero.mp hinner0

/-- If `e ∈ interior M` is a local minimizer of
`x ↦ ∫ -log(h_M(u) - ⟪x, u⟫) dσ` (`p = 0, φ ≡ 1`), then `translate M (-e)` satisfies (3.2). -/
theorem satisfiesCentroidCond_of_isLocalMin_log {n : ℕ}
    {M : ConvexBody (E n)} {e : E n} (he : e ∈ interior (M : Set (E n)))
    (hmin : ∀ v : E n,
      IsLocalMin (fun t : ℝ => ∫ u : Sphere n,
        -Real.log (supportOnSphere M u - ⟪e + t • v, u.1⟫) ∂(sphereMeasure n)) 0) :
    SatisfiesCentroidCond 0 (PosContSphere.one n) (translate M (-e)) := by
  let Me : ConvexBody (E n) := translate M (-e)
  have hMe : HasOriginInInterior Me := hasOriginInInterior_translate_neg he
  obtain ⟨a, _, ha_pos, hMe_bnds⟩ := exists_bounds_supportOnSphere hMe
  have hderiv : ∀ v : E n,
      HasDerivAt (fun t : ℝ => ∫ u : Sphere n,
          -Real.log (supportOnSphere M u - ⟪e + t • v, u.1⟫) ∂(sphereMeasure n))
        ⟪v, ∫ u : Sphere n,
          ((PosContSphere.one n) u * (supportOnSphere Me u) ^ (1 - (0 : ℝ)))⁻¹ • u.1
          ∂(sphereMeasure n)⟫ 0 := by
    intro v
    let δ : ℝ := a / (2 * (‖v‖ + 1))
    have hδ_pos : 0 < δ := div_pos ha_pos (by positivity)
    let F : ℝ → Sphere n → ℝ := fun t u => -Real.log (supportOnSphere Me u - t * ⟪v, u.1⟫)
    let F' : ℝ → Sphere n → ℝ := fun t u => ⟪v, u.1⟫ / (supportOnSphere Me u - t * ⟪v, u.1⟫)
    have hFeq : ∀ t : ℝ, (fun u : Sphere n => -Real.log (supportOnSphere M u - ⟪e + t • v, u.1⟫)) =
        F t := by
      intro t; funext u
      dsimp only [F]
      have hsub : supportOnSphere M u - ⟪e + t • v, u.1⟫ = supportOnSphere Me u - t * ⟪v, u.1⟫ := by
        rw [inner_add_left, real_inner_smul_left, ← supportOnSphere_sub_inner_eq_translate M e u]
        ring
      rw [hsub]
    have hpos_on : ∀ t ∈ Metric.ball (0 : ℝ) δ, ∀ u : Sphere n,
        a / 2 ≤ supportOnSphere Me u - t * ⟪v, u.1⟫ := by
      intro t ht u
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      have hinner : |t * ⟪v, u.1⟫| ≤ a / 2 := by
        rw [abs_mul]
        have h1 : |⟪v, u.1⟫| ≤ ‖v‖ := by simpa [hu1] using abs_real_inner_le_norm v u.1
        have h2 : |t| * ‖v‖ ≤ |t| * (‖v‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
        have h3 : |t| * (‖v‖ + 1) < a / 2 := by
          have := (lt_div_iff₀ (by positivity : 0 < 2 * (‖v‖ + 1))).mp ht
          linarith
        exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg t)).trans (h2.trans h3.le)
      linarith [(abs_le.mp hinner).2, (hMe_bnds u).1]
    let C : ℝ := ‖v‖ / (a / 2)
    have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) (sphereMeasure n) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with t ht
      refine (Real.continuousOn_log.comp_continuous
        ((continuous_supportOnSphere Me).sub
          (continuous_const.mul (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal)))
        fun u => ((half_pos ha_pos).trans_le (hpos_on t ht u)).ne').neg.aestronglyMeasurable
    have hF_int : Integrable (F 0) (sphereMeasure n) := by
      refine integrable_of_continuous_sphere ?_
      exact (Real.continuousOn_log.comp_continuous
        ((continuous_supportOnSphere Me).sub
          (continuous_const.mul (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal)))
        fun u => ((half_pos ha_pos).trans_le (hpos_on 0 (Metric.mem_ball_self hδ_pos) u)).ne').neg
    have hF'_meas : AEStronglyMeasurable (F' 0) (sphereMeasure n) := by
      exact ((Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal).div
        ((continuous_supportOnSphere Me).sub
          (continuous_const.mul (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal)))
        fun u => ((half_pos ha_pos).trans_le (hpos_on 0 (Metric.mem_ball_self hδ_pos) u)).ne').aestronglyMeasurable
    have hbound : ∀ᵐ u ∂(sphereMeasure n), ∀ t ∈ Metric.ball (0 : ℝ) δ, ‖F' t u‖ ≤ C := by
      refine Eventually.of_forall fun u t ht => ?_
      have hge := hpos_on t ht u
      have hpos : 0 < supportOnSphere Me u - t * ⟪v, u.1⟫ := (half_pos ha_pos).trans_le hge
      have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      rw [Real.norm_eq_abs]
      dsimp only [F', C]
      rw [abs_div, abs_of_pos hpos]
      exact div_le_div₀ (norm_nonneg v) (by simpa [hu1] using abs_real_inner_le_norm v u.1)
        (half_pos ha_pos) hge
    have hdiff : ∀ᵐ u ∂(sphereMeasure n), ∀ t ∈ Metric.ball (0 : ℝ) δ,
        HasDerivAt (F · u) (F' t u) t := by
      refine Eventually.of_forall fun u t ht => ?_
      have hpos : 0 < supportOnSphere Me u - t * ⟪v, u.1⟫ :=
        (half_pos ha_pos).trans_le (hpos_on t ht u)
      have hlin : HasDerivAt (fun s : ℝ => supportOnSphere Me u - s * ⟪v, u.1⟫) (-⟪v, u.1⟫) t := by
        have h1 := ((hasDerivAt_id t).mul_const ⟪v, u.1⟫).const_sub (supportOnSphere Me u)
        simpa only [id_eq, one_mul] using h1
      refine (hlin.log hpos.ne').neg.congr_deriv ?_
      dsimp only [F']; ring
    have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds (0 : ℝ) hδ_pos) hF_meas hF_int hF'_meas hbound
      (integrable_const C) hdiff).2
    have hfun_eq : (fun t : ℝ => ∫ u : Sphere n,
          -Real.log (supportOnSphere M u - ⟪e + t • v, u.1⟫) ∂(sphereMeasure n)) =
        fun t : ℝ => ∫ u : Sphere n, F t u ∂(sphereMeasure n) := by
      funext t; rw [hFeq t]
    rw [hfun_eq]
    refine hres.congr_deriv ?_
    have hint_vec : Integrable (fun u : Sphere n =>
        ((PosContSphere.one n) u * (supportOnSphere Me u) ^ (1 - (0 : ℝ)))⁻¹ • u.1)
        (sphereMeasure n) := by
      have : CompactSpace (Sphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
      exact ((((PosContSphere.one n).continuous.mul ((continuous_supportOnSphere Me).rpow_const fun u =>
        Or.inl (supportOnSphere_pos_of_hasOriginInInterior hMe u).ne')).inv₀ fun u =>
          mul_ne_zero ((PosContSphere.one n).ne_zero u)
            (Real.rpow_pos_of_pos (supportOnSphere_pos_of_hasOriginInInterior hMe u) _).ne').smul
        continuous_subtypeVal).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hclm := ContinuousLinearMap.integral_comp_comm (innerSL ℝ v) hint_vec
    change ∫ u : Sphere n, F' 0 u ∂(sphereMeasure n) =
      innerSL ℝ v (∫ u : Sphere n,
        ((PosContSphere.one n) u * (supportOnSphere Me u) ^ (1 - (0 : ℝ)))⁻¹ • u.1
        ∂(sphereMeasure n))
    rw [← hclm]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only [F']
    simp only [zero_mul, sub_zero, PosContSphere.one_apply, one_mul, Real.rpow_one,
      innerSL_apply_apply, real_inner_smul_right, div_eq_inv_mul, mul_comm]
  let I : E n := ∫ u : Sphere n,
    ((PosContSphere.one n) u * (supportOnSphere Me u) ^ (1 - (0 : ℝ)))⁻¹ • u.1 ∂(sphereMeasure n)
  have hzero : ⟪I, I⟫ = 0 := (hmin I).hasDerivAt_eq_zero (hderiv I)
  exact inner_self_eq_zero.mp hzero

/-! ### Lower semicontinuity and strict midpoint extremizer uniqueness -/

lemma lsc_negEnergy {n : ℕ} {p : ℝ} (φ : PosContSphere n)
    {M : ℕ → ConvexBody (E n)} {L : ConvexBody (E n)}
    {x : ℕ → E n} {q : E n}
    (hM : Tendsto M atTop (𝓝 L)) (hx : Tendsto x atTop (𝓝 q)) :
    negEnergy p φ L q ≤ liminf (fun k => negEnergy p φ (M k) (x k)) atTop := by
  have hmeas : ∀ k, Measurable (fun u : Sphere n =>
      (ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere (M k) u - ⟪x k, u.1⟫)) ^ p) :=
    fun k => (φ.continuous.measurable.ennreal_ofReal.inv).mul
      ((((continuous_supportOnSphere (M k)).sub
        (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal)).measurable.ennreal_ofReal).pow_const p)
  have hpt : ∀ u : Sphere n,
      Tendsto (fun k => (ENNReal.ofReal (φ u))⁻¹ *
          (ENNReal.ofReal (supportOnSphere (M k) u - ⟪x k, u.1⟫)) ^ p)
        atTop (𝓝 ((ENNReal.ofReal (φ u))⁻¹ *
          (ENNReal.ofReal (supportOnSphere L u - ⟪q, u.1⟫)) ^ p)) := by
    intro u
    have hsupp : Tendsto (fun k => supportOnSphere (M k) u) atTop (𝓝 (supportOnSphere L u)) := by
      rw [Metric.tendsto_atTop] at hM ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hM ε hε
      exact ⟨N, fun k hk => by
        rw [Real.dist_eq]; exact (abs_supportOnSphere_sub_le_dist _ _ u).trans_lt (hN k hk)⟩
    have hinner : Tendsto (fun k => ⟪x k, u.1⟫) atTop (𝓝 ⟪q, u.1⟫) :=
      ((Continuous.inner (𝕜 := ℝ) continuous_id continuous_const).tendsto q).comp hx
    have hsub := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hsupp.sub hinner)
    have hrpow := (ENNReal.continuous_rpow_const (y := p)).continuousAt.tendsto.comp hsub
    exact ENNReal.Tendsto.const_mul hrpow
      (Or.inr (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (φ.pos u)).ne'))
  calc negEnergy p φ L q
      = ∫⁻ u : Sphere n, liminf (fun k => (ENNReal.ofReal (φ u))⁻¹ *
          (ENNReal.ofReal (supportOnSphere (M k) u - ⟪x k, u.1⟫)) ^ p) atTop
          ∂(sphereMeasure n) := by
        refine lintegral_congr fun u => (hpt u).liminf_eq.symm
    _ ≤ liminf (fun k => negEnergy p φ (M k) (x k)) atTop :=
        lintegral_liminf_le hmeas

private lemma tendsto_logTerm {D : ℝ} (hD : 0 < D) {t : ℕ → ℝ} {t₀ : ℝ}
    (ht : Tendsto t atTop (𝓝 t₀)) (ht_nonneg : ∀ k, 0 ≤ t k) (_ht_le : ∀ k, t k ≤ D) :
    Tendsto (fun k => if t k ≤ 0 then (⊤ : ℝ≥0∞) else ENNReal.ofReal (Real.log (D / t k)))
      atTop (𝓝 (if t₀ ≤ 0 then (⊤ : ℝ≥0∞) else ENNReal.ofReal (Real.log (D / t₀)))) := by
  by_cases h0 : t₀ ≤ 0
  · have ht₀ : t₀ = 0 := le_antisymm h0 (ge_of_tendsto' ht ht_nonneg)
    simp only [h0, ↓reduceIte]
    rw [ENNReal.tendsto_nhds_top_iff_nnreal]
    intro M
    let ε : ℝ := D * Real.exp (-((M : ℝ) + 1))
    have hε_pos : 0 < ε := mul_pos hD (Real.exp_pos _)
    filter_upwards [Metric.tendsto_nhds.mp ht ε hε_pos] with k hk
    rw [ht₀, Real.dist_eq, sub_zero, abs_of_nonneg (ht_nonneg k)] at hk
    by_cases hk0 : t k ≤ 0
    · simp only [hk0, ↓reduceIte]; exact ENNReal.coe_lt_top
    · simp only [hk0, ↓reduceIte]
      have htk_pos : 0 < t k := lt_of_not_ge hk0
      have hdiv : Real.exp ((M : ℝ) + 1) < D / t k := by
        rw [lt_div_iff₀ htk_pos]
        calc Real.exp ((M : ℝ) + 1) * t k
            < Real.exp ((M : ℝ) + 1) * ε := mul_lt_mul_of_pos_left hk (Real.exp_pos _)
          _ = D := by
              dsimp [ε]; rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc,
                ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      have hlog : (M : ℝ) + 1 < Real.log (D / t k) := by
        rw [← Real.log_exp ((M : ℝ) + 1)]
        exact Real.log_lt_log (Real.exp_pos _) hdiv
      calc (M : ℝ≥0∞) = ENNReal.ofReal (M : ℝ) := ENNReal.ofReal_coe_nnreal.symm
        _ < ENNReal.ofReal (Real.log (D / t k)) :=
            ENNReal.ofReal_lt_ofReal_iff (by linarith [M.coe_nonneg]) |>.mpr (by linarith)
  · have ht₀_pos : 0 < t₀ := lt_of_not_ge h0
    simp only [h0, ↓reduceIte]
    have hev : ∀ᶠ k in atTop, 0 < t k := (tendsto_order.mp ht).1 0 ht₀_pos
    have hcont : Tendsto (fun k => ENNReal.ofReal (Real.log (D / t k))) atTop
        (𝓝 (ENNReal.ofReal (Real.log (D / t₀)))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((Real.continuousAt_log (div_pos hD ht₀_pos).ne').tendsto.comp
          (tendsto_const_nhds.div ht ht₀_pos.ne'))
    refine hcont.congr' ?_
    filter_upwards [hev] with k hk
    simp only [not_le.mpr hk, ↓reduceIte]

lemma lsc_logEnergy {n : ℕ} {D : ℝ} (hD : 0 < D)
    {M : ℕ → ConvexBody (E n)} {L : ConvexBody (E n)}
    {x : ℕ → E n} {q : E n}
    (hM : Tendsto M atTop (𝓝 L)) (hx : Tendsto x atTop (𝓝 q))
    (hxM : ∀ k, x k ∈ M k)
    (hDbdd : ∀ k (u : Sphere n), supportOnSphere (M k) u - ⟪x k, u.1⟫ ≤ D) :
    logEnergy D L q ≤ liminf (fun k => logEnergy D (M k) (x k)) atTop := by
  have hmeas : ∀ k, Measurable (fun u : Sphere n =>
      if supportOnSphere (M k) u - ⟪x k, u.1⟫ ≤ 0 then (⊤ : ℝ≥0∞)
      else ENNReal.ofReal (Real.log (D / (supportOnSphere (M k) u - ⟪x k, u.1⟫)))) := by
    intro k
    have hc : Continuous (fun u : Sphere n => supportOnSphere (M k) u - ⟪x k, u.1⟫) :=
      (continuous_supportOnSphere (M k)).sub
        (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal)
    refine Measurable.ite (isClosed_le hc continuous_const).measurableSet measurable_const ?_
    exact (Real.measurable_log.comp (measurable_const.div hc.measurable)).ennreal_ofReal
  have hpt : ∀ u : Sphere n,
      Tendsto (fun k => if supportOnSphere (M k) u - ⟪x k, u.1⟫ ≤ 0 then (⊤ : ℝ≥0∞)
          else ENNReal.ofReal (Real.log (D / (supportOnSphere (M k) u - ⟪x k, u.1⟫))))
        atTop (𝓝 (if supportOnSphere L u - ⟪q, u.1⟫ ≤ 0 then (⊤ : ℝ≥0∞)
          else ENNReal.ofReal (Real.log (D / (supportOnSphere L u - ⟪q, u.1⟫))))) := by
    intro u
    have hsupp : Tendsto (fun k => supportOnSphere (M k) u) atTop (𝓝 (supportOnSphere L u)) := by
      rw [Metric.tendsto_atTop] at hM ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hM ε hε
      exact ⟨N, fun k hk => by
        rw [Real.dist_eq]; exact (abs_supportOnSphere_sub_le_dist _ _ u).trans_lt (hN k hk)⟩
    have hinner : Tendsto (fun k => ⟪x k, u.1⟫) atTop (𝓝 ⟪q, u.1⟫) :=
      ((Continuous.inner (𝕜 := ℝ) continuous_id continuous_const).tendsto q).comp hx
    exact tendsto_logTerm hD (hsupp.sub hinner)
      (fun k => supportOnSphere_sub_inner_nonneg (hxM k) u) (fun k => hDbdd k u)
  calc logEnergy D L q
      = ∫⁻ u : Sphere n, liminf (fun k =>
          if supportOnSphere (M k) u - ⟪x k, u.1⟫ ≤ 0 then (⊤ : ℝ≥0∞)
          else ENNReal.ofReal (Real.log (D / (supportOnSphere (M k) u - ⟪x k, u.1⟫)))) atTop
          ∂(sphereMeasure n) := by
        refine lintegral_congr fun u => (hpt u).liminf_eq.symm
    _ ≤ liminf (fun k => logEnergy D (M k) (x k)) atTop :=
        lintegral_liminf_le hmeas

private lemma strictConvexOn_rpow_neg {p : ℝ} (hp : p < 0) :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ => t ^ p) := by
  have hcont : ContinuousOn (fun t : ℝ => t ^ p) (Set.Ioi (0 : ℝ)) :=
    fun t (ht : 0 < t) => (Real.continuousAt_rpow_const t p (Or.inl ht.ne')).continuousWithinAt
  have hderiv1 : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun x : ℝ => x ^ p) (p * t ^ (p - 1)) t :=
    fun t (ht : 0 < t) => by
      simpa using (hasDerivAt_id t).rpow_const (p := p) (Or.inl ht.ne')
  have hderiv2 : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (deriv fun x : ℝ => x ^ p) (p * (p - 1) * t ^ (p - 2)) t := by
    intro t ht
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    have heq : (deriv fun x : ℝ => x ^ p) =ᶠ[𝓝 t] fun x : ℝ => p * x ^ (p - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
      exact (hderiv1 x hx).deriv
    have hd : HasDerivAt (fun x : ℝ => p * x ^ (p - 1)) (p * ((p - 1) * t ^ (p - 1 - 1))) t :=
      (((hasDerivAt_id t).rpow_const (p := p - 1) (Or.inl ht_pos.ne')).congr_deriv (by simp)).const_mul p
    refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
    ring_nf
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi (0 : ℝ)) hcont fun t ht => ?_
  change 0 < deriv (deriv fun x : ℝ => x ^ p) t
  rw [(hderiv2 t ht).deriv]
  have hpp : 0 < p * (p - 1) := mul_pos_of_neg_of_neg hp (by linarith)
  exact mul_pos hpp (Real.rpow_pos_of_pos ht _)

/-- Strict midpoint decrease for `negEnergy` (`p < 0`): if `e ∈ interior M`, `q ∈ M`, `q ≠ e`,
and `negEnergy p φ M q ≤ negEnergy p φ M e`, then the midpoint `(1/2) • (e + q) ∈ interior M`
has strictly smaller `negEnergy` than `e`. -/
lemma negEnergy_midpoint_lt {n : ℕ} {p : ℝ} (hp : p < 0) (φ : PosContSphere n)
    {M : ConvexBody (E n)} {e q : E n}
    (he : e ∈ interior (M : Set (E n))) (hq : q ∈ M) (hne : q ≠ e)
    (hle : negEnergy p φ M q ≤ negEnergy p φ M e) :
    negEnergy p φ M ((1 / 2 : ℝ) • (e + q)) < negEnergy p φ M e := by
  let m : E n := (1 / 2 : ℝ) • (e + q)
  have hm_int : m ∈ interior (M : Set (E n)) := by
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp he)
    refine mem_interior.mpr ⟨Metric.ball m (r / 2), ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (half_pos hr_pos)⟩
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    let y' : E n := e + (2 : ℝ) • (y - m)
    have hy'_mem : y' ∈ M := by
      apply hr_sub
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have hy_eq : y = (1 / 2 : ℝ) • y' + (1 / 2 : ℝ) • q := by
      dsimp [y', m]; module
    rw [hy_eq]
    exact M.convex hy'_mem hq (by norm_num) (by norm_num) (by norm_num)
  have hsc := strictConvexOn_rpow_neg hp
  have hmid_val : ∀ u : Sphere n,
      supportOnSphere M u - ⟪m, u.1⟫ =
        (1 / 2 : ℝ) * (supportOnSphere M u - ⟪e, u.1⟫) +
        (1 / 2 : ℝ) * (supportOnSphere M u - ⟪q, u.1⟫) := fun u => by
    dsimp [m]; rw [real_inner_smul_left, inner_add_left]; ring
  have hpt_le : ∀ u : Sphere n,
      (ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere M u - ⟪m, u.1⟫)) ^ p ≤
      ((ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere M u - ⟪e, u.1⟫)) ^ p +
       (ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere M u - ⟪q, u.1⟫)) ^ p) / 2 := by
    intro u
    have ha : 0 < supportOnSphere M u - ⟪e, u.1⟫ := supportOnSphere_sub_inner_pos he u
    have hb : 0 ≤ supportOnSphere M u - ⟪q, u.1⟫ := supportOnSphere_sub_inner_nonneg hq u
    have hmc : 0 < supportOnSphere M u - ⟪m, u.1⟫ := supportOnSphere_sub_inner_pos hm_int u
    by_cases hb0 : supportOnSphere M u - ⟪q, u.1⟫ = 0
    · rw [hb0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg hp,
        ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top),
        add_top, ENNReal.top_div_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
      exact le_top
    · have hb_pos : 0 < supportOnSphere M u - ⟪q, u.1⟫ := lt_of_le_of_ne hb (Ne.symm hb0)
      set a := supportOnSphere M u - ⟪e, u.1⟫
      set b := supportOnSphere M u - ⟪q, u.1⟫
      have hconv : ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) ^ p ≤ (1 / 2 : ℝ) * a ^ p + (1 / 2 : ℝ) * b ^ p := by
        simpa only [smul_eq_mul] using hsc.convexOn.2 (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr hb_pos)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rw [← hmid_val u] at hconv
      have hreal : (supportOnSphere M u - ⟪m, u.1⟫) ^ p / φ u ≤
          (a ^ p / φ u + b ^ p / φ u) / 2 := by
        have h1 := div_le_div_of_nonneg_right hconv (φ.pos u).le
        linarith [show ((1 / 2 : ℝ) * a ^ p + (1 / 2 : ℝ) * b ^ p) / φ u =
            (a ^ p / φ u + b ^ p / φ u) / 2 by ring]
      have hle_enn := ENNReal.ofReal_le_ofReal hreal
      have hrw : ∀ t : ℝ, 0 < t →
          ENNReal.ofReal (t ^ p / φ u) = (ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal t) ^ p :=
        fun t ht => by
          rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (φ.nonneg u)),
            ENNReal.ofReal_inv_of_pos (φ.pos u), ← ENNReal.ofReal_rpow_of_pos ht]
      rw [hrw _ hmc, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
        ENNReal.ofReal_add (div_nonneg (Real.rpow_nonneg ha.le _) (φ.nonneg u))
          (div_nonneg (Real.rpow_nonneg hb_pos.le _) (φ.nonneg u)),
        hrw _ ha, hrw _ hb_pos, ENNReal.ofReal_ofNat] at hle_enn
      exact hle_enn
  -- Strict inequality at `u₀ = ‖q - e‖⁻¹ • (q - e)` and hence on an open neighborhood `U`.
  have hdiff_pos : 0 < ‖q - e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let u₀ : Sphere n := ⟨‖q - e‖⁻¹ • (q - e), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hdiff_pos), inv_mul_cancel₀ hdiff_pos.ne']⟩
  have hu₀_ne : supportOnSphere M u₀ - ⟪e, u₀.1⟫ ≠ supportOnSphere M u₀ - ⟪q, u₀.1⟫ := by
    intro heq
    have h1 : ⟪q - e, u₀.1⟫ = 0 := by rw [inner_sub_left]; linarith
    have h2 : ⟪q - e, u₀.1⟫ = ‖q - e‖ := by
      change ⟪q - e, ‖q - e‖⁻¹ • (q - e)⟫ = ‖q - e‖
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq]; field_simp [hdiff_pos.ne']
    linarith
  let U : Set (Sphere n) := {u : Sphere n | supportOnSphere M u - ⟪e, u.1⟫ ≠ supportOnSphere M u - ⟪q, u.1⟫}
  have hU_open : IsOpen U := isOpen_ne_fun
    ((continuous_supportOnSphere M).sub (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal))
    ((continuous_supportOnSphere M).sub (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal))
  have hU_pos : 0 < sphereMeasure n U := hU_open.measure_pos (sphereMeasure n) ⟨u₀, hu₀_ne⟩
  have hstrict_on_U : ∀ u ∈ U,
      (ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere M u - ⟪m, u.1⟫)) ^ p <
      ((ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere M u - ⟪e, u.1⟫)) ^ p +
       (ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere M u - ⟪q, u.1⟫)) ^ p) / 2 := by
    intro u hu
    have ha := supportOnSphere_sub_inner_pos he u
    have hb := supportOnSphere_sub_inner_nonneg hq u
    have hmc := supportOnSphere_sub_inner_pos hm_int u
    by_cases hb0 : supportOnSphere M u - ⟪q, u.1⟫ = 0
    · rw [hb0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg hp,
        ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top),
        add_top, ENNReal.top_div_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
      have hfin : (ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere M u - ⟪m, u.1⟫)) ^ p < ⊤ := by
        rw [ENNReal.ofReal_rpow_of_pos hmc]
        exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (φ.pos u)))
          ENNReal.ofReal_lt_top
      exact hfin
    · have hb_pos : 0 < supportOnSphere M u - ⟪q, u.1⟫ := lt_of_le_of_ne hb (Ne.symm hb0)
      set a := supportOnSphere M u - ⟪e, u.1⟫
      set b := supportOnSphere M u - ⟪q, u.1⟫
      have hconv : ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) ^ p < (1 / 2 : ℝ) * a ^ p + (1 / 2 : ℝ) * b ^ p := by
        simpa only [smul_eq_mul] using hsc.2 (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr hb_pos) hu
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      rw [← hmid_val u] at hconv
      have hreal : (supportOnSphere M u - ⟪m, u.1⟫) ^ p / φ u <
          (a ^ p / φ u + b ^ p / φ u) / 2 := by
        have h1 := div_lt_div_of_pos_right hconv (φ.pos u)
        linarith [show ((1 / 2 : ℝ) * a ^ p + (1 / 2 : ℝ) * b ^ p) / φ u =
            (a ^ p / φ u + b ^ p / φ u) / 2 by ring]
      have hlt_enn := (ENNReal.ofReal_lt_ofReal_iff (div_pos (add_pos
        (div_pos (Real.rpow_pos_of_pos ha _) (φ.pos u))
        (div_pos (Real.rpow_pos_of_pos hb_pos _) (φ.pos u))) (by norm_num))).mpr hreal
      have hrw : ∀ t : ℝ, 0 < t →
          ENNReal.ofReal (t ^ p / φ u) = (ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal t) ^ p :=
        fun t ht => by
          rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (φ.nonneg u)),
            ENNReal.ofReal_inv_of_pos (φ.pos u), ← ENNReal.ofReal_rpow_of_pos ht]
      rw [hrw _ hmc, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
        ENNReal.ofReal_add (div_nonneg (Real.rpow_nonneg ha.le _) (φ.nonneg u))
          (div_nonneg (Real.rpow_nonneg hb_pos.le _) (φ.nonneg u)),
        hrw _ ha, hrw _ hb_pos, ENNReal.ofReal_ofNat] at hlt_enn
      exact hlt_enn
  -- Integrate `hpt_le` with strict inequality on `U` (positive measure, finite LHS!).
  have hmeas_m : Measurable (fun u : Sphere n =>
      (ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere M u - ⟪m, u.1⟫)) ^ p) :=
    (φ.continuous.measurable.ennreal_ofReal.inv).mul
      ((((continuous_supportOnSphere M).sub
        (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal)).measurable.ennreal_ofReal).pow_const p)
  have hmeas_e : Measurable (fun u : Sphere n =>
      (ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere M u - ⟪e, u.1⟫)) ^ p) :=
    (φ.continuous.measurable.ennreal_ofReal.inv).mul
      ((((continuous_supportOnSphere M).sub
        (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal)).measurable.ennreal_ofReal).pow_const p)
  have hmeas_q : Measurable (fun u : Sphere n =>
      (ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere M u - ⟪q, u.1⟫)) ^ p) :=
    (φ.continuous.measurable.ennreal_ofReal.inv).mul
      ((((continuous_supportOnSphere M).sub
        (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal)).measurable.ennreal_ofReal).pow_const p)
  have hlt_avg : negEnergy p φ M m < (negEnergy p φ M e + negEnergy p φ M q) / 2 := by
    have hrhs_eq : (negEnergy p φ M e + negEnergy p φ M q) / 2 =
        ∫⁻ u : Sphere n, ((ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere M u - ⟪e, u.1⟫)) ^ p +
          (ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere M u - ⟪q, u.1⟫)) ^ p) / 2
          ∂(sphereMeasure n) := by
      have hmeas_sum : Measurable (fun u : Sphere n =>
          (ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere M u - ⟪e, u.1⟫)) ^ p +
          (ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere M u - ⟪q, u.1⟫)) ^ p) :=
        hmeas_e.add hmeas_q
      rw [negEnergy, negEnergy, ← lintegral_add_left hmeas_e,
        ENNReal.div_eq_inv_mul, ← lintegral_const_mul _ hmeas_sum]
      refine lintegral_congr fun u => ENNReal.div_eq_inv_mul.symm
    rw [hrhs_eq]
    refine lintegral_lt_of_le_of_lt_on hmeas_m ((hmeas_e.add hmeas_q).div_const 2)
      (negEnergy_lt_top φ hm_int).ne hpt_le hU_pos hstrict_on_U
  have havg_le : (negEnergy p φ M e + negEnergy p φ M q) / 2 ≤ negEnergy p φ M e := by
    calc (negEnergy p φ M e + negEnergy p φ M q) / 2
        ≤ (negEnergy p φ M e + negEnergy p φ M e) / 2 := by gcongr
      _ = (negEnergy p φ M e * 2) / 2 := by rw [← two_mul, mul_comm]
      _ = negEnergy p φ M e := ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)
  exact hlt_avg.trans_le havg_le

/-- Strict midpoint decrease for `logEnergy` (`p = 0`): if `e ∈ interior M`, `q ∈ M`, `q ≠ e`,
and `logEnergy D M q ≤ logEnergy D M e`, then the midpoint has strictly smaller `logEnergy`. -/
lemma logEnergy_midpoint_lt {n : ℕ} {D : ℝ} (hDpos : 0 < D)
    {M : ConvexBody (E n)} {e q : E n}
    (he : e ∈ interior (M : Set (E n))) (hq : q ∈ M) (hne : q ≠ e)
    (hDe : ∀ u : Sphere n, supportOnSphere M u - ⟪e, u.1⟫ ≤ D)
    (hDq : ∀ u : Sphere n, supportOnSphere M u - ⟪q, u.1⟫ ≤ D)
    (hle : logEnergy D M q ≤ logEnergy D M e) :
    logEnergy D M ((1 / 2 : ℝ) • (e + q)) < logEnergy D M e := by
  let m : E n := (1 / 2 : ℝ) • (e + q)
  have hm_int : m ∈ interior (M : Set (E n)) := by
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp he)
    refine mem_interior.mpr ⟨Metric.ball m (r / 2), ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (half_pos hr_pos)⟩
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    let y' : E n := e + (2 : ℝ) • (y - m)
    have hy'_mem : y' ∈ M := by
      apply hr_sub
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have hy_eq : y = (1 / 2 : ℝ) • y' + (1 / 2 : ℝ) • q := by dsimp [y', m]; module
    rw [hy_eq]
    exact M.convex hy'_mem hq (by norm_num) (by norm_num) (by norm_num)
  have hmid_val : ∀ u : Sphere n,
      supportOnSphere M u - ⟪m, u.1⟫ =
        ((supportOnSphere M u - ⟪e, u.1⟫) + (supportOnSphere M u - ⟪q, u.1⟫)) / 2 := fun u => by
    dsimp [m]; rw [real_inner_smul_left, inner_add_left]; ring
  have hDm : ∀ u : Sphere n, supportOnSphere M u - ⟪m, u.1⟫ ≤ D := fun u => by
    rw [hmid_val u]; linarith [hDe u, hDq u]
  let f : E n → Sphere n → ℝ≥0∞ := fun x u =>
    if supportOnSphere M u - ⟪x, u.1⟫ ≤ 0 then ⊤
    else ENNReal.ofReal (Real.log (D / (supportOnSphere M u - ⟪x, u.1⟫)))
  have hf_meas : ∀ x : E n, Measurable (f x) := fun x => by
    have hc : Continuous (fun u : Sphere n => supportOnSphere M u - ⟪x, u.1⟫) :=
      (continuous_supportOnSphere M).sub
        (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal)
    refine Measurable.ite (isClosed_le hc continuous_const).measurableSet measurable_const ?_
    exact (Real.measurable_log.comp (measurable_const.div hc.measurable)).ennreal_ofReal
  have hpt_le : ∀ u : Sphere n, f m u ≤ (f e u + f q u) / 2 := by
    intro u
    have ha := supportOnSphere_sub_inner_pos he u
    have hb := supportOnSphere_sub_inner_nonneg hq u
    have hmc := supportOnSphere_sub_inner_pos hm_int u
    dsimp only [f]
    simp only [not_le.mpr hmc, not_le.mpr ha, ↓reduceIte]
    by_cases hb0 : supportOnSphere M u - ⟪q, u.1⟫ ≤ 0
    · simp only [hb0, ↓reduceIte, add_top, ENNReal.top_div_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
      exact le_top
    · simp only [hb0, ↓reduceIte]
      have hb_pos : 0 < supportOnSphere M u - ⟪q, u.1⟫ := lt_of_not_ge hb0
      set a := supportOnSphere M u - ⟪e, u.1⟫
      set b := supportOnSphere M u - ⟪q, u.1⟫
      have hgm : a * b ≤ ((a + b) / 2) ^ 2 := by nlinarith [sq_nonneg (a - b)]
      have hdiv_le : (D / ((a + b) / 2)) ^ 2 ≤ (D / a) * (D / b) := by
        rw [div_pow, div_mul_div_comm, ← sq]
        exact div_le_div_of_nonneg_left (sq_nonneg D) (mul_pos ha hb_pos) hgm
      have hlog_le : Real.log (D / ((a + b) / 2)) ≤ (Real.log (D / a) + Real.log (D / b)) / 2 := by
        have h1 := Real.log_le_log (sq_pos_of_pos (div_pos hDpos (by linarith))) hdiv_le
        rw [Real.log_pow, Nat.cast_ofNat, Real.log_mul (div_pos hDpos ha).ne' (div_pos hDpos hb_pos).ne'] at h1
        linarith
      rw [hmid_val u]
      have h1 := ENNReal.ofReal_le_ofReal hlog_le
      have hlog_a : 0 ≤ Real.log (D / a) := Real.log_nonneg ((one_le_div ha).mpr (hDe u))
      have hlog_b : 0 ≤ Real.log (D / b) := Real.log_nonneg ((one_le_div hb_pos).mpr (hDq u))
      rwa [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
        ENNReal.ofReal_add hlog_a hlog_b, ENNReal.ofReal_ofNat] at h1
  have hdiff_pos : 0 < ‖q - e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let u₀ : Sphere n := ⟨‖q - e‖⁻¹ • (q - e), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hdiff_pos), inv_mul_cancel₀ hdiff_pos.ne']⟩
  have hu₀_ne : supportOnSphere M u₀ - ⟪e, u₀.1⟫ ≠ supportOnSphere M u₀ - ⟪q, u₀.1⟫ := by
    intro heq
    have h1 : ⟪q - e, u₀.1⟫ = 0 := by rw [inner_sub_left]; linarith
    have h2 : ⟪q - e, u₀.1⟫ = ‖q - e‖ := by
      change ⟪q - e, ‖q - e‖⁻¹ • (q - e)⟫ = ‖q - e‖
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq]; field_simp [hdiff_pos.ne']
    linarith
  let U : Set (Sphere n) := {u : Sphere n | supportOnSphere M u - ⟪e, u.1⟫ ≠ supportOnSphere M u - ⟪q, u.1⟫}
  have hU_open : IsOpen U := isOpen_ne_fun
    ((continuous_supportOnSphere M).sub (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal))
    ((continuous_supportOnSphere M).sub (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal))
  have hU_pos : 0 < sphereMeasure n U := hU_open.measure_pos (sphereMeasure n) ⟨u₀, hu₀_ne⟩
  have hstrict_on_U : ∀ u ∈ U, f m u < (f e u + f q u) / 2 := by
    intro u hu
    have ha := supportOnSphere_sub_inner_pos he u
    have hmc := supportOnSphere_sub_inner_pos hm_int u
    dsimp only [f]
    simp only [not_le.mpr hmc, not_le.mpr ha, ↓reduceIte]
    by_cases hb0 : supportOnSphere M u - ⟪q, u.1⟫ ≤ 0
    · simp only [hb0, ↓reduceIte, add_top, ENNReal.top_div_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
      exact ENNReal.ofReal_lt_top
    · simp only [hb0, ↓reduceIte]
      have hb_pos : 0 < supportOnSphere M u - ⟪q, u.1⟫ := lt_of_not_ge hb0
      set a := supportOnSphere M u - ⟪e, u.1⟫
      set b := supportOnSphere M u - ⟪q, u.1⟫
      have hgm : a * b < ((a + b) / 2) ^ 2 := by
        have hne_ab : a - b ≠ 0 := sub_ne_zero.mpr hu
        nlinarith [sq_pos_of_ne_zero hne_ab]
      have hdiv_lt : (D / ((a + b) / 2)) ^ 2 < (D / a) * (D / b) := by
        rw [div_pow, div_mul_div_comm, ← sq]
        exact div_lt_div_of_pos_left (sq_pos_of_pos hDpos) (mul_pos ha hb_pos) hgm
      have hlog_lt : Real.log (D / ((a + b) / 2)) < (Real.log (D / a) + Real.log (D / b)) / 2 := by
        have h1 := Real.log_lt_log (sq_pos_of_pos (div_pos hDpos (by linarith))) hdiv_lt
        rw [Real.log_pow, Nat.cast_ofNat, Real.log_mul (div_pos hDpos ha).ne' (div_pos hDpos hb_pos).ne'] at h1
        linarith
      rw [hmid_val u]
      have hlog_m : 0 ≤ Real.log (D / ((a + b) / 2)) :=
        Real.log_nonneg ((one_le_div (by linarith)).mpr (by rw [← hmid_val u]; exact hDm u))
      have hlog_a : 0 ≤ Real.log (D / a) := Real.log_nonneg ((one_le_div ha).mpr (hDe u))
      have hlog_b : 0 ≤ Real.log (D / b) := Real.log_nonneg ((one_le_div hb_pos).mpr (hDq u))
      have h1 := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlog_lt
      rwa [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
        ENNReal.ofReal_add hlog_a hlog_b, ENNReal.ofReal_ofNat] at h1
  have hlt_avg : logEnergy D M m < (logEnergy D M e + logEnergy D M q) / 2 := by
    have hrhs_eq : (logEnergy D M e + logEnergy D M q) / 2 =
        ∫⁻ u : Sphere n, (f e u + f q u) / 2 ∂(sphereMeasure n) := by
      have hf_sum : Measurable (fun u : Sphere n => f e u + f q u) := (hf_meas e).add (hf_meas q)
      change (∫⁻ u, f e u ∂(sphereMeasure n) + ∫⁻ u, f q u ∂(sphereMeasure n)) / 2 = _
      rw [← lintegral_add_left (hf_meas e),
        ENNReal.div_eq_inv_mul, ← lintegral_const_mul _ hf_sum]
      refine lintegral_congr fun u => ENNReal.div_eq_inv_mul.symm
    rw [hrhs_eq]
    exact lintegral_lt_of_le_of_lt_on (hf_meas m) (((hf_meas e).add (hf_meas q)).div_const 2)
      (logEnergy_lt_top hm_int hDm).ne hpt_le hU_pos hstrict_on_U
  have havg_le : (logEnergy D M e + logEnergy D M q) / 2 ≤ logEnergy D M e := by
    calc (logEnergy D M e + logEnergy D M q) / 2
        ≤ (logEnergy D M e + logEnergy D M e) / 2 := by gcongr
      _ = (logEnergy D M e * 2) / 2 := by rw [← two_mul, mul_comm]
      _ = logEnergy D M e := ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)
  exact hlt_avg.trans_le havg_le

/-- Strict midpoint increase for `posEnergy` (`0 < p < 1`): if `e ∈ interior M`, `q ∈ M`, `q ≠ e`,
and `posEnergy p M e ≤ posEnergy p M q`, then the midpoint has strictly larger `posEnergy`. -/
lemma posEnergy_midpoint_gt {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {M : ConvexBody (E n)} {e q : E n}
    (he : e ∈ interior (M : Set (E n))) (hq : q ∈ M) (hne : q ≠ e)
    (hle : posEnergy p M e ≤ posEnergy p M q) :
    posEnergy p M e < posEnergy p M ((1 / 2 : ℝ) • (e + q)) := by
  let m : E n := (1 / 2 : ℝ) • (e + q)
  have hsc := Real.strictConcaveOn_rpow hp0 hp1
  have hmid_val : ∀ u : Sphere n,
      supportOnSphere M u - ⟪m, u.1⟫ =
        (1 / 2 : ℝ) * (supportOnSphere M u - ⟪e, u.1⟫) +
        (1 / 2 : ℝ) * (supportOnSphere M u - ⟪q, u.1⟫) := fun u => by
    dsimp [m]; rw [real_inner_smul_left, inner_add_left]; ring
  let Dfn : Sphere n → ℝ := fun u =>
    (supportOnSphere M u - ⟪m, u.1⟫) ^ p -
      ((supportOnSphere M u - ⟪e, u.1⟫) ^ p + (supportOnSphere M u - ⟪q, u.1⟫) ^ p) / 2
  have hD_cont : Continuous Dfn := by
    have hcp : ∀ x : E n, Continuous (fun u : Sphere n => (supportOnSphere M u - ⟪x, u.1⟫) ^ p) :=
      fun x => ((continuous_supportOnSphere M).sub
        (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal)).rpow_const fun _ => Or.inr hp0.le
    exact (hcp m).sub (((hcp e).add (hcp q)).div_const 2)
  have hD_nn : ∀ u : Sphere n, 0 ≤ Dfn u := by
    intro u
    have ha := (supportOnSphere_sub_inner_pos he u).le
    have hb := supportOnSphere_sub_inner_nonneg hq u
    have hconv := hsc.concaveOn.2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconv
    rw [← hmid_val u] at hconv
    dsimp only [Dfn]; linarith
  have hdiff_pos : 0 < ‖q - e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let u₀ : Sphere n := ⟨‖q - e‖⁻¹ • (q - e), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hdiff_pos), inv_mul_cancel₀ hdiff_pos.ne']⟩
  have hu₀_ne : supportOnSphere M u₀ - ⟪e, u₀.1⟫ ≠ supportOnSphere M u₀ - ⟪q, u₀.1⟫ := by
    intro heq
    have h1 : ⟪q - e, u₀.1⟫ = 0 := by rw [inner_sub_left]; linarith
    have h2 : ⟪q - e, u₀.1⟫ = ‖q - e‖ := by
      change ⟪q - e, ‖q - e‖⁻¹ • (q - e)⟫ = ‖q - e‖
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq]; field_simp [hdiff_pos.ne']
    linarith
  have hDu₀_pos : 0 < Dfn u₀ := by
    have ha := (supportOnSphere_sub_inner_pos he u₀).le
    have hb := supportOnSphere_sub_inner_nonneg hq u₀
    have hconv := hsc.2 ha hb hu₀_ne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconv
    rw [← hmid_val u₀] at hconv
    dsimp only [Dfn]; linarith
  -- Continuous nonnegative function positive at `u₀` has strictly positive integral.
  let U : Set (Sphere n) := {u | Dfn u₀ / 2 < Dfn u}
  have hU_open : IsOpen U := isOpen_lt continuous_const hD_cont
  have hU_pos : 0 < (sphereMeasure n).real U := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (hU_open.measure_ne_zero (sphereMeasure n) ⟨u₀, half_lt_self hDu₀_pos⟩)
      (measure_ne_top _ _)
  have hD_int : Integrable Dfn (sphereMeasure n) := integrable_of_continuous_sphere hD_cont
  have hD_int_pos : 0 < ∫ u : Sphere n, Dfn u ∂(sphereMeasure n) := by
    have h1 : (Dfn u₀ / 2) * (sphereMeasure n).real U ≤ ∫ u in U, Dfn u ∂(sphereMeasure n) := by
      rw [show (Dfn u₀ / 2) * (sphereMeasure n).real U = ∫ _ in U, (Dfn u₀ / 2) ∂(sphereMeasure n) by
        rw [setIntegral_const, smul_eq_mul, mul_comm]]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
        hD_int.integrableOn hU_open.measurableSet fun u hu => le_of_lt hu
    have h2 : ∫ u in U, Dfn u ∂(sphereMeasure n) ≤ ∫ u : Sphere n, Dfn u ∂(sphereMeasure n) :=
      setIntegral_le_integral hD_int (Eventually.of_forall hD_nn)
    exact (mul_pos (half_pos hDu₀_pos) hU_pos).trans_le (h1.trans h2)
  have hint_fn : ∀ x : E n, Integrable (fun u : Sphere n => (supportOnSphere M u - ⟪x, u.1⟫) ^ p)
      (sphereMeasure n) := fun x =>
    integrable_of_continuous_sphere (((continuous_supportOnSphere M).sub
      (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal)).rpow_const fun _ => Or.inr hp0.le)
  have hsplit : ∫ u : Sphere n, Dfn u ∂(sphereMeasure n) =
      posEnergy p M m - (posEnergy p M e + posEnergy p M q) / 2 := by
    have havg_int : Integrable (fun u : Sphere n =>
        ((supportOnSphere M u - ⟪e, u.1⟫) ^ p + (supportOnSphere M u - ⟪q, u.1⟫) ^ p) / 2)
        (sphereMeasure n) := ((hint_fn e).add (hint_fn q)).div_const 2
    dsimp only [Dfn, posEnergy]
    rw [integral_sub (hint_fn m) havg_int, integral_div, integral_add (hint_fn e) (hint_fn q)]
  linarith

/-! ### Existence of anisotropic entropy points (`-n ≤ p ≤ -n + 1`, arbitrary `φ`) -/

/-- For `-n ≤ p ≤ -(n - 1)` (`2 ≤ n`), `negEnergy p φ M x = ⊤` at every boundary point
`x ∈ M \ interior M`. -/
theorem negEnergy_eq_top_of_not_mem_interior {n : ℕ} (hn2 : 2 ≤ n)
    {p : ℝ} (hp_hi : p ≤ -(n : ℝ) + 1) (φ : PosContSphere n)
    {M : ConvexBody (E n)} (hMint : (interior (M : Set (E n))).Nonempty)
    {x₀ : E n} (hx₀ : x₀ ∈ M) (hx₀_not : x₀ ∉ interior (M : Set (E n))) :
    negEnergy p φ M x₀ = ⊤ := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hn1 : 1 ≤ n := le_trans (by decide) hn2
  obtain ⟨u₀, hu₀_le, _⟩ := exists_supportingNormal_of_not_mem_interior hMint hx₀_not
  obtain ⟨_, M_φ, hmφ_pos, hφ_bnds⟩ := φ.exists_bounds hn0
  have hMφ_pos : 0 < M_φ := hmφ_pos.trans_le ((hφ_bnds u₀).1.trans (hφ_bnds u₀).2)
  let N : ConvexBody (E n) := translate M (-x₀)
  have hN_u0 : supportOnSphere N u₀ = 0 := by
    change supportFn (translate M (-x₀)) u₀.1 = 0
    rw [supportFn_translate, inner_neg_left]
    refine le_antisymm ?_ ?_
    · have h1 : supportFn M u₀.1 ≤ ⟪x₀, u₀.1⟫ := by
        rw [supportFn_le_iff]
        intro y hy
        have := hu₀_le y hy; rw [inner_sub_left] at this; linarith
      linarith
    · linarith [inner_le_supportFn hx₀ u₀.1]
  let R : ℝ := N.circumradius + 1
  have hR_pos : 0 < R := by linarith [N.circumradius_nonneg]
  have hlip : ∀ u : Sphere n, supportOnSphere M u - ⟪x₀, u.1⟫ ≤ R * ‖u.1 - u₀.1‖ := by
    intro u
    rw [supportOnSphere_sub_inner_eq_translate M x₀ u]
    have h1 := N.abs_innerSupportFun_sub_le_circumradius_mul_norm u.1 u₀.1
    change |supportOnSphere N u - supportOnSphere N u₀| ≤ N.circumradius * ‖u.1 - u₀.1‖ at h1
    rw [hN_u0, sub_zero, abs_of_nonneg (by
      rw [← supportOnSphere_sub_inner_eq_translate M x₀ u]
      exact supportOnSphere_sub_inner_nonneg hx₀ u)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp [R]; linarith) (norm_nonneg _))
  have hp_le_neg : p ≤ -((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn1, Nat.cast_one]; linarith
  have hp_neg : p ≤ 0 := hp_le_neg.trans (neg_nonpos.mpr (Nat.cast_nonneg _))
  -- Lower bound integrand on `S = {u | ‖u - u₀‖ ≤ 1}` by `c * ‖u - u₀‖^{-(n-1)}`.
  let c : ℝ≥0∞ := (ENNReal.ofReal M_φ)⁻¹ * (ENNReal.ofReal R) ^ p
  have hc_pos : c ≠ 0 := by
    dsimp [c]
    refine mul_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) ?_
    rw [ENNReal.ofReal_rpow_of_pos hR_pos]
    exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR_pos p)).ne'
  have hS_top : ∫⁻ u in {u : Sphere n | ‖u.1 - u₀.1‖ ≤ 1},
      (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ)) ∂(sphereMeasure n) = ⊤ := by
    -- On the complement `‖u - u₀‖ > 1`, the integrand is bounded by `1`, so its integral is finite!
    have htot := lintegral_norm_sub_rpow_eq_top hn2 u₀
    have hS_meas : MeasurableSet {u : Sphere n | ‖u.1 - u₀.1‖ ≤ 1} :=
      (isClosed_le (continuous_subtypeVal.sub continuous_const).norm continuous_const).measurableSet
    have hsplit : ∫⁻ u : Sphere n,
          (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ)) ∂(sphereMeasure n) =
        (∫⁻ u in {u : Sphere n | ‖u.1 - u₀.1‖ ≤ 1},
          (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ)) ∂(sphereMeasure n)) +
        (∫⁻ u in {u : Sphere n | ‖u.1 - u₀.1‖ ≤ 1}ᶜ,
          (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ)) ∂(sphereMeasure n)) := by
      rw [← lintegral_add_compl _ hS_meas]
    have hcompl_lt : ∫⁻ u in {u : Sphere n | ‖u.1 - u₀.1‖ ≤ 1}ᶜ,
        (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ)) ∂(sphereMeasure n) < ⊤ := by
      calc ∫⁻ u in {u : Sphere n | ‖u.1 - u₀.1‖ ≤ 1}ᶜ,
              (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ)) ∂(sphereMeasure n)
          ≤ ∫⁻ _ in {u : Sphere n | ‖u.1 - u₀.1‖ ≤ 1}ᶜ, (1 : ℝ≥0∞) ∂(sphereMeasure n) := by
            refine setLIntegral_mono' hS_meas.compl fun u hu => ?_
            have hgt : 1 < ‖u.1 - u₀.1‖ := lt_of_not_ge hu
            calc (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ))
                ≤ (ENNReal.ofReal 1) ^ (-((n - 1 : ℕ) : ℝ)) :=
                  ENNReal.rpow_le_rpow_of_nonpos (ENNReal.ofReal_le_ofReal hgt.le)
                    (neg_nonpos.mpr (Nat.cast_nonneg _))
              _ = 1 := by simp
        _ = sphereMeasure n {u : Sphere n | ‖u.1 - u₀.1‖ ≤ 1}ᶜ := setLIntegral_one _
        _ < ⊤ := measure_lt_top _ _
    rw [hsplit] at htot
    rcases ENNReal.add_eq_top.mp htot with h | h
    · exact h
    · exact (hcompl_lt.ne h).elim
  have hpt_S : ∀ u ∈ {u : Sphere n | ‖u.1 - u₀.1‖ ≤ 1},
      c * (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ)) ≤
      (ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere M u - ⟪x₀, u.1⟫)) ^ p := by
    intro u hu
    have hφ_le : (ENNReal.ofReal M_φ)⁻¹ ≤ (ENNReal.ofReal (φ u))⁻¹ :=
      ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (hφ_bnds u).2)
    have hpow1 : (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ)) ≤
        (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ p :=
      ENNReal.rpow_le_rpow_of_exponent_ge (by simpa using ENNReal.ofReal_le_ofReal hu) hp_le_neg
    have hpow2 : (ENNReal.ofReal R) ^ p * (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ p ≤
        (ENNReal.ofReal (supportOnSphere M u - ⟪x₀, u.1⟫)) ^ p := by
      rw [← ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
        ← ENNReal.ofReal_mul hR_pos.le]
      exact ENNReal.rpow_le_rpow_of_nonpos (ENNReal.ofReal_le_ofReal (hlip u)) hp_neg
    dsimp [c]
    calc (ENNReal.ofReal M_φ)⁻¹ * (ENNReal.ofReal R) ^ p *
            (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ))
        = (ENNReal.ofReal M_φ)⁻¹ * ((ENNReal.ofReal R) ^ p *
            (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ))) := by ring
      _ ≤ (ENNReal.ofReal (φ u))⁻¹ * ((ENNReal.ofReal R) ^ p *
            (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ p) := by gcongr
      _ ≤ (ENNReal.ofReal (φ u))⁻¹ * (ENNReal.ofReal (supportOnSphere M u - ⟪x₀, u.1⟫)) ^ p := by
          gcongr
  have hS_meas : MeasurableSet {u : Sphere n | ‖u.1 - u₀.1‖ ≤ 1} :=
    (isClosed_le (continuous_subtypeVal.sub continuous_const).norm continuous_const).measurableSet
  have hlow : ∫⁻ u in {u : Sphere n | ‖u.1 - u₀.1‖ ≤ 1},
        c * (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ)) ∂(sphereMeasure n) = ⊤ := by
    have hmS : Measurable (fun u : Sphere n =>
        (ENNReal.ofReal ‖u.1 - u₀.1‖) ^ (-((n - 1 : ℕ) : ℝ))) :=
      ((continuous_subtypeVal.sub continuous_const).norm.measurable.ennreal_ofReal).pow_const _
    rw [lintegral_const_mul _ hmS, hS_top]
    exact ENNReal.mul_top hc_pos
  exact top_unique (hlow ▸ (setLIntegral_mono' hS_meas hpt_S).trans (setLIntegral_le_lintegral _ _))

/-- **[Ivaki2016, Lemma 3.1 (anisotropic)]**: for `2 ≤ n`, `p ≤ -n + 1`, arbitrary
`φ ∈ C⁺(𝕊ⁿ⁻¹)`, and any convex body `M` with nonempty interior, there exists a point
`e ∈ interior M` minimizing `negEnergy p φ M` over `M` and satisfying
`SatisfiesCentroidCond p φ (translate M (-e))`. -/
theorem exists_entropyPoint_anisotropic {n : ℕ} (hn2 : 2 ≤ n)
    {p : ℝ} (hp_hi : p ≤ -(n : ℝ) + 1) (φ : PosContSphere n)
    {M : ConvexBody (E n)} (hMint : (interior (M : Set (E n))).Nonempty) :
    ∃ e ∈ interior (M : Set (E n)),
      (∀ x ∈ M, negEnergy p φ M e ≤ negEnergy p φ M x) ∧
      SatisfiesCentroidCond p φ (translate M (-e)) := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hp_neg : p < 0 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2; linarith
  obtain ⟨q₀, hq₀⟩ := hMint
  let m : ℝ≥0∞ := ⨅ x : M, negEnergy p φ M x.1
  have hm_lt_top : m < ⊤ :=
    (iInf_le (fun x : M => negEnergy p φ M x.1) ⟨q₀, interior_subset hq₀⟩).trans_lt
      (negEnergy_lt_top φ hq₀)
  -- Pick a minimizing sequence `x_k ∈ M` with `negEnergy p φ M (x k) → m`.
  have : Nonempty M := ⟨⟨q₀, interior_subset hq₀⟩⟩
  have hseq : ∀ k : ℕ, ∃ x ∈ M, negEnergy p φ M x ≤ m + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro k
    have hlt : m < m + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
      ENNReal.lt_add_right hm_lt_top.ne (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    obtain ⟨⟨x, hx⟩, hle⟩ := exists_lt_of_ciInf_lt hlt
    exact ⟨x, hx, hle.le⟩
  choose x hx_mem hx_le using hseq
  obtain ⟨e, he_mem, ψ, hψ_mono, he_lim⟩ := M.isCompact.tendsto_subseq hx_mem
  have htop : Tendsto (fun k : ℕ => m + ((ψ k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 m) := by
    have hinv : Tendsto (fun k : ℕ => ((ψ k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
      have hreal : Tendsto (fun k : ℕ => ((ψ k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).comp
          hψ_mono.tendsto_atTop
      have hcongr : (fun k : ℕ => ((ψ k + 1 : ℕ) : ℝ≥0∞)⁻¹) =
          fun k : ℕ => ENNReal.ofReal (((ψ k + 1 : ℕ) : ℝ)⁻¹) := by
        funext k
        rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
      rw [hcongr]
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    simpa only [add_zero] using tendsto_const_nhds.add hinv
  have he_min_val : negEnergy p φ M e ≤ m := by
    calc negEnergy p φ M e
        ≤ liminf (fun k => negEnergy p φ M (x (ψ k))) atTop :=
          lsc_negEnergy φ tendsto_const_nhds he_lim
      _ ≤ liminf (fun k => m + ((ψ k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop :=
          liminf_le_liminf (Eventually.of_forall fun k => hx_le (ψ k))
      _ = m := htop.liminf_eq
  have he_min : ∀ y ∈ M, negEnergy p φ M e ≤ negEnergy p φ M y := fun y hy =>
    he_min_val.trans (iInf_le (fun z : M => negEnergy p φ M z.1) ⟨y, hy⟩)
  -- Since `negEnergy p φ M e ≤ m < ⊤`, `e` cannot lie on `∂M`!
  have he_int : e ∈ interior (M : Set (E n)) := by
    by_contra he_not
    have htop_e := negEnergy_eq_top_of_not_mem_interior hn2 hp_hi φ ⟨q₀, hq₀⟩ he_mem he_not
    rw [htop_e] at he_min_val
    exact (lt_irrefl ⊤) (hm_lt_top.trans_le' he_min_val)
  -- First-order optimality at `e ∈ interior M`.
  have hcent : SatisfiesCentroidCond p φ (translate M (-e)) := by
    refine satisfiesCentroidCond_of_isLocalExtremum_rpow hn0 hp_neg.ne φ he_int fun v => Or.inl ?_
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp he_int)
    let δ : ℝ := r / (‖v‖ + 1)
    have hδ_pos : 0 < δ := div_pos hr_pos (by positivity)
    rw [IsLocalMin, IsMinFilter]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have het_int : e + t • v ∈ interior (M : Set (E n)) := by
      have hball : e + t • v ∈ Metric.ball e r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        have h1 : |t| * (‖v‖ + 1) < r := (lt_div_iff₀ (by positivity : 0 < ‖v‖ + 1)).mp ht
        have h2 : |t| * ‖v‖ ≤ |t| * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
        linarith
      exact interior_mono hr_sub (by rwa [Metric.isOpen_ball.interior_eq])
    have hle := he_min (e + t • v) (interior_subset het_int)
    rw [negEnergy_eq_ofReal_integral φ he_int, negEnergy_eq_ofReal_integral φ het_int] at hle
    have hnonneg : 0 ≤ ∫ u : Sphere n,
        (supportOnSphere M u - ⟪e + t • v, u.1⟫) ^ p / φ u ∂(sphereMeasure n) :=
      integral_nonneg fun u => div_nonneg
        (Real.rpow_nonneg (supportOnSphere_sub_inner_pos het_int u).le p) (φ.nonneg u)
    simpa only [zero_smul, add_zero] using (ENNReal.ofReal_le_ofReal_iff hnonneg).mp hle
  exact ⟨e, he_int, he_min, hcent⟩

/-- Any interior critical point `e ∈ interior M` (`SatisfiesCentroidCond p φ (translate M (-e))`)
with `p < 0` is the UNIQUE global minimizer of `negEnergy p φ M` on `M` (provided a minimizer
in `interior M` exists). -/
theorem eq_of_negEnergy_le_min {n : ℕ} {p : ℝ} (hp : p < 0) (φ : PosContSphere n)
    {M : ConvexBody (E n)} {e q : E n}
    (he : e ∈ interior (M : Set (E n)))
    (he_min : ∀ y ∈ M, negEnergy p φ M e ≤ negEnergy p φ M y)
    (hq : q ∈ M) (hle : negEnergy p φ M q ≤ negEnergy p φ M e) :
    q = e := by
  by_contra hne
  have hmid := negEnergy_midpoint_lt hp φ he hq hne hle
  have hm_mem : (1 / 2 : ℝ) • (e + q) ∈ M := by
    rw [smul_add]; exact M.convex (interior_subset he) hq (by norm_num) (by norm_num) (by norm_num)
  exact hmid.not_ge (he_min _ hm_mem)

/-- Generic Hausdorff continuity of entropy points for `p < 0` given an existence oracle
producing interior minimizers of `negEnergy p φ`. Used for both the anisotropic (`p ≤ -n + 1`)
and isotropic (`-n ≤ p < 0, φ ≡ 1`) regimes. -/
theorem tendsto_entropyPoint_neg_of_exists {n : ℕ} (hn2 : 2 ≤ n)
    {p : ℝ} (hp_neg : p < 0) (φ : PosContSphere n)
    (hexists : ∀ (K : ConvexBody (E n)), (interior (K : Set (E n))).Nonempty →
      ∃ e ∈ interior (K : Set (E n)),
        (∀ y ∈ K, negEnergy p φ K e ≤ negEnergy p φ K y) ∧
        SatisfiesCentroidCond p φ (translate K (-e)))
    {M : ℕ → ConvexBody (E n)} {L : ConvexBody (E n)}
    (hLint : (interior (L : Set (E n))).Nonempty)
    (hlim : Tendsto M atTop (𝓝 L))
    {e : ℕ → E n} (he_int : ∀ k, e k ∈ interior (M k : Set (E n)))
    (he_cent : ∀ k, SatisfiesCentroidCond p φ (translate (M k) (-e k)))
    {eL : E n} (heL_int : eL ∈ interior (L : Set (E n)))
    (heL_cent : SatisfiesCentroidCond p φ (translate L (-eL))) :
    Tendsto e atTop (𝓝 eL) := by
  have hp1 : p ≠ 1 := by linarith
  have he_min : ∀ k, ∀ y ∈ M k, negEnergy p φ (M k) (e k) ≤ negEnergy p φ (M k) y := by
    intro k
    obtain ⟨e', he'_int, he'_min, he'_cent⟩ := hexists (M k) ⟨e k, he_int k⟩
    have heq : e k = e' := by
      have htr : translate (translate (M k) (-e k)) (e k - e') = translate (M k) (-e') := by
        rw [translate_translate]; congr 1; abel
      have h0 := unique_translation_integral_zero hp1 φ.continuous φ.pos
        (hasOriginInInterior_translate_neg (he_int k))
        (htr ▸ hasOriginInInterior_translate_neg he'_int) (he_cent k) (htr ▸ he'_cent)
      exact sub_eq_zero.mp h0
    rw [heq]; exact he'_min
  have heL_min : ∀ y ∈ L, negEnergy p φ L eL ≤ negEnergy p φ L y := by
    obtain ⟨e', he'_int, he'_min, he'_cent⟩ := hexists L hLint
    have heq : eL = e' := by
      have htr : translate (translate L (-eL)) (eL - e') = translate L (-e') := by
        rw [translate_translate]; congr 1; abel
      have h0 := unique_translation_integral_zero hp1 φ.continuous φ.pos
        (hasOriginInInterior_translate_neg heL_int)
        (htr ▸ hasOriginInInterior_translate_neg he'_int) heL_cent (htr ▸ he'_cent)
      exact sub_eq_zero.mp h0
    rw [heq]; exact he'_min
  -- Uniform bound on `M k` (since `M k → L`).
  obtain ⟨R, hR_pos, hR_L⟩ := L.isBounded.exists_pos_norm_le
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim) 1 zero_lt_one
  have he_bdd : ∀ k, ‖e (k + N₀)‖ ≤ R + 1 := by
    intro k
    have hdist : dist (M (k + N₀)) L < 1 := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
    have hmem : e (k + N₀) ∈ M (k + N₀) := interior_subset (he_int (k + N₀))
    obtain ⟨y, hyL, hdy⟩ := exists_dist_lt_of_hausdorffDist_lt hmem hdist
      (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (M (k + N₀)).nonempty
        L.nonempty (M (k + N₀)).isBounded L.isBounded)
    calc ‖e (k + N₀)‖ ≤ ‖y‖ + ‖e (k + N₀) - y‖ := by
            simpa using norm_add_le y (e (k + N₀) - y)
      _ ≤ R + 1 := add_le_add (hR_L y hyL) (by rw [← dist_eq_norm]; exact hdy.le)
  -- Use `tendsto_of_subseq_tendsto_eq` on the shifted sequence `k ↦ e (k + N₀)`.
  suffices hshift : Tendsto (fun k => e (k + N₀)) atTop (𝓝 eL) by
    exact (tendsto_add_atTop_iff_nat N₀).mp hshift
  refine tendsto_of_subseq_tendsto_eq fun σ hσ_mono => ?_
  obtain ⟨q, _, τ, hτ_mono, hq_lim⟩ :=
    (isCompact_closedBall (0 : E n) (R + 1)).tendsto_subseq
      (fun k => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact he_bdd (σ k)))
  let ρ : ℕ → ℕ := fun j => σ (τ j) + N₀
  have hρ_mono : StrictMono ρ := fun a b hab =>
    Nat.add_lt_add_right (hσ_mono (hτ_mono hab)) N₀
  have hM_sub : Tendsto (fun j => M (ρ j)) atTop (𝓝 L) := hlim.comp hρ_mono.tendsto_atTop
  have hq_L : q ∈ L := by
    rw [← SetLike.mem_coe, ← L.isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hq_lim (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hM_sub (ε / 2) (half_pos hε)
    let j := max N₁ N₂
    have hmem : e (ρ j) ∈ M (ρ j) := interior_subset (he_int (ρ j))
    obtain ⟨y, hyL, hdy⟩ :=
      exists_dist_lt_of_hausdorffDist_lt hmem (hN₂ j (le_max_right N₁ N₂))
        (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (M (ρ j)).nonempty
          L.nonempty (M (ρ j)).isBounded L.isBounded)
    refine ⟨y, hyL, (dist_triangle q (e (ρ j)) y).trans_lt ?_⟩
    have hd1 : dist q (e (ρ j)) < ε / 2 := by
      rw [dist_comm]; exact hN₁ j (le_max_left N₁ N₂)
    linarith
  -- Eventually `eL ∈ interior (M (ρ j))` and `negEnergy p φ (M (ρ j)) eL → negEnergy p φ L eL`.
  obtain ⟨aL, _, haL_pos, hL_bnds⟩ :=
    exists_bounds_supportOnSphere (hasOriginInInterior_translate_neg heL_int)
  obtain ⟨N_in, hN_in⟩ := tendsto_iff_uniform_supportOnSphere.mp hM_sub (aL / 2) (half_pos haL_pos)
  have heL_in_M : ∀ j ≥ N_in, eL ∈ interior (M (ρ j) : Set (E n)) := by
    intro j hj
    have hlow : ∀ u : Sphere n, aL / 2 ≤ supportOnSphere (translate (M (ρ j)) (-eL)) u := by
      intro u
      rw [← supportOnSphere_sub_inner_eq_translate]
      have hd := abs_lt.mp (hN_in j hj u)
      have hLu : aL ≤ supportOnSphere L u - ⟪eL, u.1⟫ := by
        rw [supportOnSphere_sub_inner_eq_translate]; exact (hL_bnds u).1
      linarith
    have hint := hasOriginInInterior_of_pos_lower_bound (half_pos haL_pos) hlow
    have htr : translate (translate (M (ρ j)) (-eL)) eL = M (ρ j) := by
      rw [translate_translate, neg_add_cancel, translate_zero]
    have h1 := hasOriginInInterior_translate_neg (K := translate (M (ρ j)) (-eL)) (x := -eL)
    -- `0 ∈ interior (M - eL) ↔ eL ∈ interior M`:
    have himg : (translate (M (ρ j)) (-eL) : Set (E n)) =
        (Homeomorph.addRight (-eL)) '' (M (ρ j) : Set (E n)) := by
      ext z; simp [Homeomorph.addRight, mem_translate, sub_neg_eq_add, add_comm]
    change (0 : E n) ∈ interior (translate (M (ρ j)) (-eL) : Set (E n)) at hint
    rw [himg, ← (Homeomorph.addRight (-eL)).image_interior] at hint
    obtain ⟨z, hz, hz0⟩ := hint
    have hze : z = eL := by
      change z + (-eL) = 0 at hz0; exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hz0)
    rwa [← hze]
  have hlim_eL : Tendsto (fun j => negEnergy p φ (M (ρ j)) eL) atTop (𝓝 (negEnergy p φ L eL)) := by
    have hreal : Tendsto (fun j => ∫ u : Sphere n,
          (supportOnSphere (M (ρ (j + N_in))) u - ⟪eL, u.1⟫) ^ p / φ u ∂(sphereMeasure n))
        atTop (𝓝 (∫ u : Sphere n, (supportOnSphere L u - ⟪eL, u.1⟫) ^ p / φ u ∂(sphereMeasure n))) := by
      obtain ⟨mφ, _, hmφ_pos, hφ_bnds⟩ := φ.exists_bounds (Nat.lt_of_lt_of_le (by decide) hn2)
      let C : ℝ := (aL / 2) ^ p / mφ
      refine tendsto_integral_of_dominated_convergence (fun _ => C) ?_ (integrable_const C) ?_ ?_
      · intro j
        have hj := heL_in_M (j + N_in) (Nat.le_add_left N_in j)
        exact ((((continuous_supportOnSphere (M (ρ (j + N_in)))).sub
          (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal)).rpow_const fun u =>
            Or.inl (supportOnSphere_sub_inner_pos hj u).ne').div
          φ.continuous fun u => φ.ne_zero u).aestronglyMeasurable
      · intro j
        refine Eventually.of_forall fun u => ?_
        have hlow : aL / 2 ≤ supportOnSphere (M (ρ (j + N_in))) u - ⟪eL, u.1⟫ := by
          have hd := abs_lt.mp (hN_in (j + N_in) (Nat.le_add_left N_in j) u)
          have hLu : aL ≤ supportOnSphere L u - ⟪eL, u.1⟫ := by
            rw [supportOnSphere_sub_inner_eq_translate]; exact (hL_bnds u).1
          linarith
        have hpos : 0 < supportOnSphere (M (ρ (j + N_in))) u - ⟪eL, u.1⟫ :=
          (half_pos haL_pos).trans_le hlow
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.rpow_nonneg hpos.le _) (φ.nonneg u))]
        exact div_le_div₀ (Real.rpow_nonneg (half_pos haL_pos).le _)
          (Real.rpow_le_rpow_of_nonpos (half_pos haL_pos) hlow hp_neg.le) hmφ_pos (hφ_bnds u).1
      · refine Eventually.of_forall fun u => ?_
        have hsupp : Tendsto (fun j => supportOnSphere (M (ρ (j + N_in))) u) atTop
            (𝓝 (supportOnSphere L u)) := by
          have h1 := hM_sub.comp (tendsto_add_atTop_nat N_in)
          rw [Metric.tendsto_atTop] at h1 ⊢
          intro ε hε; obtain ⟨N, hN⟩ := h1 ε hε
          exact ⟨N, fun j hj => by
            rw [Real.dist_eq]; exact (abs_supportOnSphere_sub_le_dist _ _ u).trans_lt (hN j hj)⟩
        have hsub : Tendsto (fun j => supportOnSphere (M (ρ (j + N_in))) u - ⟪eL, u.1⟫) atTop
            (𝓝 (supportOnSphere L u - ⟪eL, u.1⟫)) := hsupp.sub tendsto_const_nhds
        exact ((Real.continuousAt_rpow_const _ p
          (Or.inl (supportOnSphere_sub_inner_pos heL_int u).ne')).tendsto.comp hsub).div_const (φ u)
    rw [← tendsto_add_atTop_iff_nat N_in]
    have hcongr : (fun j => negEnergy p φ (M (ρ (j + N_in))) eL) =
        fun j => ENNReal.ofReal (∫ u : Sphere n,
          (supportOnSphere (M (ρ (j + N_in))) u - ⟪eL, u.1⟫) ^ p / φ u ∂(sphereMeasure n)) := by
      funext j; exact negEnergy_eq_ofReal_integral φ (heL_in_M (j + N_in) (Nat.le_add_left N_in j))
    rw [hcongr, negEnergy_eq_ofReal_integral φ heL_int]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  -- Fatou + minimality of `e (ρ j)` gives `negEnergy p φ L q ≤ negEnergy p φ L eL`, hence `q = eL`!
  have hq_le : negEnergy p φ L q ≤ negEnergy p φ L eL := by
    calc negEnergy p φ L q
        ≤ liminf (fun j => negEnergy p φ (M (ρ j)) (e (ρ j))) atTop :=
          lsc_negEnergy φ hM_sub hq_lim
      _ ≤ liminf (fun j => negEnergy p φ (M (ρ j)) eL) atTop := by
          refine liminf_le_liminf ?_
          filter_upwards [eventually_ge_atTop N_in] with j hj
          exact he_min (ρ j) eL (interior_subset (heL_in_M j hj))
      _ = negEnergy p φ L eL := hlim_eL.liminf_eq
  have hq_eq : q = eL := eq_of_negEnergy_le_min hp_neg φ heL_int heL_min hq_L hq_le
  exact ⟨τ, hτ_mono, hq_eq ▸ hq_lim⟩

/-- **[Ivaki2016, Theorem 7.1 (anisotropic)]**: Hausdorff continuity of the entropy point for
`2 ≤ n`, `p ≤ -n + 1`, arbitrary `φ ∈ C⁺(𝕊ⁿ⁻¹)`. -/
theorem tendsto_entropyPoint_anisotropic {n : ℕ} (hn2 : 2 ≤ n)
    {p : ℝ} (hp_hi : p ≤ -(n : ℝ) + 1) (φ : PosContSphere n)
    {M : ℕ → ConvexBody (E n)} {L : ConvexBody (E n)}
    (hLint : (interior (L : Set (E n))).Nonempty)
    (hlim : Tendsto M atTop (𝓝 L))
    {e : ℕ → E n} (he_int : ∀ k, e k ∈ interior (M k : Set (E n)))
    (he_cent : ∀ k, SatisfiesCentroidCond p φ (translate (M k) (-e k)))
    {eL : E n} (heL_int : eL ∈ interior (L : Set (E n)))
    (heL_cent : SatisfiesCentroidCond p φ (translate L (-eL))) :
    Tendsto e atTop (𝓝 eL) :=
  tendsto_entropyPoint_neg_of_exists hn2
    (by have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2; linarith) φ
    (fun _ hK => exists_entropyPoint_anisotropic hn2 hp_hi φ hK)
    hLint hlim he_int he_cent heL_int heL_cent

/-! ### The Santaló point -/

/-- For `p = -n` and `φ = 1`, the energy at `x` equals `n V((M - x)°)`. -/
theorem negEnergy_neg_n_one {n : ℕ} (hn : 0 < n)
    {Q : ConvexBody (E n)} {x : E n} (hx : x ∈ interior (Q : Set (E n))) :
    negEnergy (-(n : ℝ)) (PosContSphere.one n) Q x =
      ENNReal.ofReal ((n : ℝ) *
        vol (polarBody (translate Q (-x)) (hasOriginInInterior_translate_neg hx))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [negEnergy_eq_ofReal_integral (PosContSphere.one n) hx, vol_polarBody hn (hasOriginInInterior_translate_neg hx)]
  congr 1
  have hcongr : ∫ u : Sphere n, (supportOnSphere Q u - ⟪x, u.1⟫) ^ (-(n : ℝ)) /
        (PosContSphere.one n) u ∂(sphereMeasure n) =
      ∫ u : Sphere n, (supportOnSphere (translate Q (-x)) u) ^ (-(n : ℝ)) ∂(sphereMeasure n) := by
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [PosContSphere.one_apply, div_one]
    rw [supportOnSphere_sub_inner_eq_translate]
  rw [hcongr]; field_simp [hn_pos.ne']

/-- Under the centering condition for `p = -n`, the Santaló point of `M` is the origin. -/
theorem negEnergy_min_at_zero {n : ℕ} (hn2 : 2 ≤ n) {M : ConvexBody (E n)}
    (hM : HasOriginInInterior M)
    (hc : SatisfiesCentroidCond (-(n : ℝ)) (PosContSphere.one n) M) :
    ∀ x ∈ M, negEnergy (-(n : ℝ)) (PosContSphere.one n) M 0 ≤
      negEnergy (-(n : ℝ)) (PosContSphere.one n) M x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  obtain ⟨sM, hsM_int, hsM_min, hsM_cent⟩ :=
    exists_entropyPoint_anisotropic hn2 (p := -(n : ℝ)) (by linarith) (PosContSphere.one n) ⟨0, hM⟩
  have hsM_zero : sM = 0 := by
    have h0 := unique_translation_integral_zero (by linarith : -(n : ℝ) ≠ 1)
      (PosContSphere.one n).continuous (PosContSphere.one n).pos
      hM (hasOriginInInterior_translate_neg hsM_int) hc hsM_cent
    exact neg_eq_zero.mp h0
  rw [hsM_zero] at hsM_min
  exact hsM_min

/-- The minimizing property on p. 5 is equivalent to the integral condition in Remark 3.3. -/
theorem santalo_zero_iff_centroid {n : ℕ} (hn2 : 2 ≤ n)
    {K : ConvexBody (E n)} (hK : HasOriginInInterior K) :
    (∀ x : E n, ∀ hx : x ∈ interior (K : Set (E n)),
      vol (polarBody K hK) ≤
        vol (polarBody (translate K (-x)) (hasOriginInInterior_translate_neg hx))) ↔
      SatisfiesCentroidCond (-(n : ℝ)) (PosContSphere.one n) K := by
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hzero : negEnergy (-(n : ℝ)) (PosContSphere.one n) K 0 =
      ENNReal.ofReal ((n : ℝ) * vol (polarBody K hK)) := by
    simpa only [neg_zero, translate_zero] using negEnergy_neg_n_one hn hK
  constructor
  · intro hmin
    obtain ⟨s, hs, hs_min, hs_cent⟩ :=
      exists_entropyPoint_anisotropic hn2 (p := -(n : ℝ)) (by linarith) (PosContSphere.one n) ⟨0, hK⟩
    have hs_zero : (0 : E n) = s := by
      apply eq_of_negEnergy_le_min (by linarith) (PosContSphere.one n) hs hs_min (interior_subset hK)
      rw [hzero, negEnergy_neg_n_one hn hs]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hmin s hs) hn_pos.le)
    simpa only [← hs_zero, neg_zero, translate_zero] using hs_cent
  · intro hc x hx
    have hmin := negEnergy_min_at_zero hn2 hK hc x (interior_subset hx)
    rw [hzero, negEnergy_neg_n_one hn hx] at hmin
    have hle := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hn_pos.le (vol_nonneg _))).mp hmin
    exact le_of_mul_le_mul_left hle hn_pos

end

end CurvatureImageIterations
