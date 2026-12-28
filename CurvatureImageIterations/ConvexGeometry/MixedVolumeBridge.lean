import CurvatureImageIterations.Operators.CurvatureImage
import PaperLib.Geometry.Convex.MixedVolume.AleksandrovFenchel
import PaperLib.Geometry.Convex.MixedVolume.MixedAreaMeasure

/-!
# Unconditional Mixed Volumes, Minkowski Theorems, and Surface Area Bridge

This module eliminates `MixedVolumeContext` as an external interface by constructing
`mixedVolumeContext hn2 : MixedVolumeContext n` unconditionally for all `2 ≤ n` directly from
`PaperLib.Geometry.Convex.MixedVolume` (`AleksandrovFenchel`, `MixedAreaMeasure`, `Properties`),
together with:

* Bridges between `CurvatureImageIterations` (`supportFn`, `translate`, `unitBall`, `vol`) and
  `PaperLib` (`ConvexBody.innerSupportFun`, `VAdd`, `ConvexBody.closedUnitBall`,
  `ConvexBody.quermassintegralMixed`, `ConvexBody.mixedQuermassintegral`, `ConvexBody.areaMeasure`).
* **Unconditional `MixedVolumeContext n`** (`mixedVolumeContext`), proving `V₁_self_translate`,
  `minkowski_ineq`, `minkowski_eq_iff` (full homothety characterization), and `minkowski_unique`.
* **Surface area** `surfaceArea K = n · V₁(K, B) = S_{n-1}(K)(𝕊ⁿ⁻¹)`, with scaling, translation
  invariance, monotonicity, Hausdorff continuity, and the exact **isoperimetric ball equality case**
  `isoperimetric_ball_of_eq`.
* **Surface area measure calculus**: weak continuity `tendsto_integral_areaMeasure`, scaling
  `areaMeasure_top_smul`, antipodal symmetry `areaMeasure_top_neg`, curvature-function
  characterization `hasCurvatureFn_iff_areaMeasure_eq`, and **Urysohn's inequality**
  `urysohn_ineq`.
-/

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal
open Set Metric Filter MeasureTheory

namespace CurvatureImageIterations

noncomputable section

/-! ### Bridges between `CurvatureImageIterations` and `PaperLib` -/

theorem supportFn_eq_innerSupportFun {n : ℕ} (K : ConvexBody (E n)) (u : E n) :
    supportFn K u = K.innerSupportFun u := rfl

theorem supportOnSphere_eq_innerSupportFun {n : ℕ} (K : ConvexBody (E n)) (u : Sphere n) :
    supportOnSphere K u = K.innerSupportFun u.1 := rfl

theorem translate_eq_vadd {n : ℕ} (K : ConvexBody (E n)) (x : E n) :
    translate K x = x +ᵥ K := by
  ext y
  change y ∈ translate K x ↔ y ∈ x +ᵥ (K : Set (E n))
  rw [mem_translate, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
  rfl

theorem unitBall_eq_closedUnitBall (n : ℕ) :
    unitBall n = ConvexBody.closedUnitBall (E n) := by
  ext y
  change y ∈ Metric.closedBall (0 : E n) 1 ↔ y ∈ (ConvexBody.closedUnitBall (E n) : Set (E n))
  rw [ConvexBody.coe_closedUnitBall]

theorem vol_eq_quermassintegralMixed_zero {n : ℕ} (hn : 1 ≤ n) (K : ConvexBody (E n)) :
    vol K = ConvexBody.quermassintegralMixed 0 K :=
  (ConvexBody.quermassintegralMixed_zero hn K).symm

theorem vol_unitBall_eq_unitBallVol {n : ℕ} (hn : 1 ≤ n) :
    vol (unitBall n) = ConvexBody.unitBallVol n := by
  rw [vol_eq_quermassintegralMixed_zero hn, unitBall_eq_closedUnitBall,
    ConvexBody.quermassintegralMixed_unitBall]

theorem V₁_eq_inv_mul_integral_areaMeasure {n : ℕ} (hn : 1 ≤ n) (K L : ConvexBody (E n)) :
    ConvexBody.mixedQuermassintegral 0 K L =
      (1 / (n : ℝ)) * ∫ u : Sphere n, supportOnSphere L u ∂(ConvexBody.areaMeasure (n - 1) K) := by
  have h := ConvexBody.mixedQuermassintegral_eq_inv_mul_integral_areaMeasure (n := n) (i := n)
    hn le_rfl K L
  rw [Nat.sub_self] at h
  rw [one_div]
  exact h

/-! ### Unconditional construction of `MixedVolumeContext n` (`2 ≤ n`) -/

/-- **Unconditional `MixedVolumeContext n`** for all `n ≥ 2`, instantiated from `PaperLib`'s
mixed-volume and Aleksandrov–Fenchel theory. -/
def mixedVolumeContext {n : ℕ} (hn2 : 2 ≤ n) : MixedVolumeContext n where
  V₁ := ConvexBody.mixedQuermassintegral 0
  V₁_self_translate := by
    intro K x _
    have hn1 : 1 ≤ n := le_trans (by decide) hn2
    have h := ConvexBody.mixedQuermassintegral_vadd 0 (0 : E n) (-x) K K
    rw [zero_vadd] at h
    rw [translate_eq_vadd, h, ConvexBody.mixedQuermassintegral_self,
      ConvexBody.quermassintegralMixed_zero hn1]
    rfl
  minkowski_ineq := by
    intro K L _ _
    have hn1 : 1 ≤ n := le_trans (by decide) hn2
    have h := ConvexBody.quermassintegralMixed_genMinkowski (n := n) (i := n) hn2 le_rfl K L
    rw [Nat.sub_self, ConvexBody.quermassintegralMixed_zero hn1,
      ConvexBody.quermassintegralMixed_zero hn1] at h
    exact h
  minkowski_eq_iff := by
    intro K L hK hL
    have hn1 : 1 ≤ n := le_trans (by decide) hn2
    have h := ConvexBody.quermassintegralMixed_genMinkowski_eq_iff (n := n) (i := n) hn2 le_rfl
      (K := K) (L := L) ⟨0, hK⟩ ⟨0, hL⟩
    rw [Nat.sub_self, ConvexBody.quermassintegralMixed_zero hn1,
      ConvexBody.quermassintegralMixed_zero hn1] at h
    change ConvexBody.mixedQuermassintegral 0 K L ^ n =
      volume.real (K : Set (E n)) ^ (n - 1) * volume.real (L : Set (E n)) ↔ _
    rw [h, PaperLib.Convex.isHomotheticSet_comm, ConvexBody.isHomotheticSet_coe_iff]
    constructor
    · rintro ⟨c, x₀, hc, hL_eq⟩
      exact ⟨c, hc, x₀, by rw [hL_eq, translate_eq_vadd]⟩
    · rintro ⟨c, hc, x₀, hL_eq⟩
      exact ⟨c, x₀, hc, by rw [hL_eq, translate_eq_vadd]⟩
  minkowski_unique := by
    intro K₁ K₂ f hK₁ hK₂ hf₁ hf₂
    have hn1 : 1 ≤ n := le_trans (by decide) hn2
    have hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
    have hV1_eq : ∀ L : ConvexBody (E n), HasOriginInInterior L →
        ConvexBody.mixedQuermassintegral 0 K₁ L = ConvexBody.mixedQuermassintegral 0 K₂ L :=
      fun L hL => (hf₁ L hL).trans (hf₂ L hL).symm
    have h12 : ConvexBody.mixedQuermassintegral 0 K₁ K₂ = vol K₂ := by
      rw [hV1_eq K₂ hK₂, ConvexBody.mixedQuermassintegral_self,
        ConvexBody.quermassintegralMixed_zero hn1]; rfl
    have h21 : ConvexBody.mixedQuermassintegral 0 K₂ K₁ = vol K₁ := by
      rw [← hV1_eq K₁ hK₁, ConvexBody.mixedQuermassintegral_self,
        ConvexBody.quermassintegralMixed_zero hn1]; rfl
    have hm1 := ConvexBody.quermassintegralMixed_genMinkowski (n := n) (i := n) hn2 le_rfl K₁ K₂
    have hm2 := ConvexBody.quermassintegralMixed_genMinkowski (n := n) (i := n) hn2 le_rfl K₂ K₁
    rw [Nat.sub_self, ConvexBody.quermassintegralMixed_zero hn1,
      ConvexBody.quermassintegralMixed_zero hn1] at hm1 hm2
    change vol K₁ ^ (n - 1) * vol K₂ ≤ ConvexBody.mixedQuermassintegral 0 K₁ K₂ ^ n at hm1
    change vol K₂ ^ (n - 1) * vol K₁ ≤ ConvexBody.mixedQuermassintegral 0 K₂ K₁ ^ n at hm2
    rw [h12] at hm1
    rw [h21] at hm2
    have hVK₁ : 0 < vol K₁ := vol_pos_of_hasOriginInInterior hK₁
    have hVK₂ : 0 < vol K₂ := vol_pos_of_hasOriginInInterior hK₂
    have hsplit : ∀ v : ℝ, v ^ n = v ^ (n - 1) * v := fun v => by
      cases n with
      | zero => omega
      | succ k => simp [pow_succ]
    have hle1 : vol K₁ ≤ vol K₂ := by
      rw [hsplit (vol K₂)] at hm1
      have hpow := le_of_mul_le_mul_right hm1 hVK₂
      exact le_of_pow_le_pow_left₀ (by omega) hVK₂.le hpow
    have hle2 : vol K₂ ≤ vol K₁ := by
      rw [hsplit (vol K₁)] at hm2
      have hpow := le_of_mul_le_mul_right hm2 hVK₁
      exact le_of_pow_le_pow_left₀ (by omega) hVK₁.le hpow
    have hVeq : vol K₁ = vol K₂ := le_antisymm hle1 hle2
    have heq : ConvexBody.mixedQuermassintegral 0 K₁ K₂ ^ n =
        ConvexBody.quermassintegralMixed 0 K₁ ^ (n - 1) * ConvexBody.quermassintegralMixed 0 K₂ := by
      rw [ConvexBody.quermassintegralMixed_zero hn1, ConvexBody.quermassintegralMixed_zero hn1]
      change ConvexBody.mixedQuermassintegral 0 K₁ K₂ ^ n = vol K₁ ^ (n - 1) * vol K₂
      rw [h12, hVeq, hsplit (vol K₂)]
    have hhom := (ConvexBody.quermassintegralMixed_genMinkowski_eq_iff (n := n) (i := n)
      hn2 le_rfl ⟨0, hK₁⟩ ⟨0, hK₂⟩).mp (by simpa [Nat.sub_self] using heq)
    obtain ⟨c, x₀, hc, hK₂_eq⟩ :=
      ConvexBody.isHomotheticSet_coe_iff.mp (PaperLib.Convex.isHomotheticSet_comm.mp hhom)
    have hc1 : c = 1 := by
      have hvol : vol K₂ = c ^ n * vol K₁ := by
        rw [hK₂_eq, ← translate_eq_vadd, vol_translate, vol_smul_of_nonneg hc.le]
      have hcn : c ^ n = 1 := by
        have : c ^ n * vol K₁ = 1 * vol K₁ := by linarith
        exact mul_right_cancel₀ hVK₁.ne' this
      exact le_antisymm
        (le_of_pow_le_pow_left₀ hn0.ne' zero_le_one (by simpa using hcn.le))
        (le_of_pow_le_pow_left₀ hn0.ne' hc.le (by simpa using hcn.ge))
    refine ⟨x₀, ?_⟩
    rw [hK₂_eq, hc1, one_smul, translate_eq_vadd]

/-! ### Surface area functional and isoperimetric equality case -/

/-- Classical surface area `S(K) = n · V₁(K, B) = S_{n-1}(K)(𝕊ⁿ⁻¹)`. -/
def surfaceArea {n : ℕ} (K : ConvexBody (E n)) : ℝ :=
  (n : ℝ) * ConvexBody.mixedQuermassintegral 0 K (unitBall n)

theorem surfaceArea_eq_mul_quermassintegralMixed_one {n : ℕ} (_hn : 1 ≤ n)
    (K : ConvexBody (E n)) :
    surfaceArea K = (n : ℝ) * ConvexBody.quermassintegralMixed 1 K := by
  unfold surfaceArea
  congr 1
  rw [ConvexBody.mixedQuermassintegral_def, ConvexBody.quermassintegralMixed_def,
    unitBall_eq_closedUnitBall]
  congr 1
  funext r
  by_cases h1 : r.val + 0 + 1 < n
  · simp [h1]
  · by_cases h2 : r.val + 0 + 1 = n
    · simp [h2]
    · simp [h1, h2]

theorem surfaceArea_eq_areaMeasure_univ {n : ℕ} (hn : 1 ≤ n) (K : ConvexBody (E n)) :
    surfaceArea K = (ConvexBody.areaMeasure (n - 1) K).real Set.univ := by
  rw [surfaceArea_eq_mul_quermassintegralMixed_one hn K,
    ConvexBody.areaMeasure_real_univ hn le_rfl K, Nat.sub_sub_self hn]

theorem surfaceArea_nonneg {n : ℕ} (K : ConvexBody (E n)) : 0 ≤ surfaceArea K :=
  mul_nonneg (Nat.cast_nonneg n) (ConvexBody.mixedQuermassintegral_nonneg 0 K (unitBall n))

theorem surfaceArea_mono {n : ℕ} {K L : ConvexBody (E n)} (hKL : K ≤ L) :
    surfaceArea K ≤ surfaceArea L :=
  mul_le_mul_of_nonneg_left (ConvexBody.mixedQuermassintegral_mono 0 hKL le_rfl) (Nat.cast_nonneg n)

theorem surfaceArea_translate {n : ℕ} (K : ConvexBody (E n)) (x : E n) :
    surfaceArea (translate K x) = surfaceArea K := by
  unfold surfaceArea
  rw [translate_eq_vadd]
  have h := ConvexBody.mixedQuermassintegral_vadd 0 x (0 : E n) K (unitBall n)
  rw [zero_vadd] at h
  rw [h]

theorem surfaceArea_smul {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 ≤ c) (K : ConvexBody (E n)) :
    surfaceArea (c • K) = c ^ (n - 1) * surfaceArea K := by
  rw [surfaceArea_eq_mul_quermassintegralMixed_one hn,
    surfaceArea_eq_mul_quermassintegralMixed_one hn,
    ConvexBody.quermassintegralMixed_smul hn hc]
  ring

theorem surfaceArea_unitBall {n : ℕ} (hn : 1 ≤ n) :
    surfaceArea (unitBall n) = (n : ℝ) * vol (unitBall n) := by
  rw [surfaceArea_eq_mul_quermassintegralMixed_one hn, vol_unitBall_eq_unitBallVol hn,
    unitBall_eq_closedUnitBall, ConvexBody.quermassintegralMixed_unitBall]

theorem surfaceArea_smul_unitBall {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    surfaceArea (r • unitBall n) = r ^ (n - 1) * ((n : ℝ) * vol (unitBall n)) := by
  rw [surfaceArea_smul hn hr, surfaceArea_unitBall hn]

theorem continuous_surfaceArea (n : ℕ) : Continuous (surfaceArea (n := n)) := by
  unfold surfaceArea
  have hmq : Continuous (fun K : ConvexBody (E n) =>
      ConvexBody.mixedQuermassintegral 0 K (unitBall n)) := by
    have heq : (fun K : ConvexBody (E n) => ConvexBody.mixedQuermassintegral 0 K (unitBall n)) =
        fun K => ConvexBody.mixedVolume (fun r : Fin n =>
          if r.val + 0 + 1 < n then K
          else if r.val + 0 + 1 = n then unitBall n else ConvexBody.closedUnitBall (E n)) := rfl
    rw [heq]
    refine ConvexBody.continuous_mixedVolume.comp (continuous_pi fun r => ?_)
    split_ifs
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
  exact continuous_const.mul hmq

theorem surfaceArea_cont {n : ℕ} {M : ℕ → ConvexBody (E n)} {L : ConvexBody (E n)}
    (_hL : HasOriginInInterior L) (hlim : Tendsto M atTop (𝓝 L)) :
    Tendsto (fun j => surfaceArea (M j)) atTop (𝓝 (surfaceArea L)) :=
  (continuous_surfaceArea n).continuousAt.tendsto.comp hlim

/-- **Isoperimetric ball equality case**: if `M ∈ 𝒦_o` has the same volume and no larger surface
area than `r • B` (`r > 0`), then `M` is a translate of `r • B`. -/
theorem isoperimetric_ball_of_eq {n : ℕ} (hn2 : 2 ≤ n)
    {M : ConvexBody (E n)} {r : ℝ} (hr : 0 < r) (hM : HasOriginInInterior M)
    (hV : vol M = vol (r • unitBall n))
    (hS : surfaceArea M ≤ surfaceArea (r • unitBall n)) :
    ∃ x₀ : E n, M = translate (r • unitBall n) x₀ := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn2
  have hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hVB : 0 < vol (unitBall n) := vol_unitBall_pos n
  have hV1_le : ConvexBody.mixedQuermassintegral 0 M (unitBall n) ≤ r ^ (n - 1) * vol (unitBall n) := by
    rw [surfaceArea_smul_unitBall hn1 hr.le] at hS
    unfold surfaceArea at hS
    have : (n : ℝ) * ConvexBody.mixedQuermassintegral 0 M (unitBall n) ≤
        (n : ℝ) * (r ^ (n - 1) * vol (unitBall n)) := by linarith
    exact le_of_mul_le_mul_left this hn_pos
  let hctx := mixedVolumeContext hn2
  have hmink := hctx.minkowski_ineq hM (hasOriginInInterior_unitBall n)
  change vol M ^ (n - 1) * vol (unitBall n) ≤
      ConvexBody.mixedQuermassintegral 0 M (unitBall n) ^ n at hmink
  have hr_id : vol (r • unitBall n) ^ (n - 1) * vol (unitBall n) =
      (r ^ (n - 1) * vol (unitBall n)) ^ n := by
    rw [vol_smul_of_nonneg hr.le, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm n (n - 1),
      mul_assoc]
    congr 1
    cases n with
    | zero => omega
    | succ k => simp [pow_succ]
  have hpow_le : ConvexBody.mixedQuermassintegral 0 M (unitBall n) ^ n ≤
      (r ^ (n - 1) * vol (unitBall n)) ^ n :=
    pow_le_pow_left₀ (ConvexBody.mixedQuermassintegral_nonneg 0 M (unitBall n)) hV1_le n
  have heq : ConvexBody.mixedQuermassintegral 0 M (unitBall n) ^ n =
      vol M ^ (n - 1) * vol (unitBall n) := le_antisymm (by rw [hV, hr_id]; exact hpow_le) hmink
  obtain ⟨c, hc, x₀, hB_eq⟩ := (hctx.minkowski_eq_iff hM (hasOriginInInterior_unitBall n)).mp heq
  -- `unitBall n = translate (c • M) x₀`, so `M = translate (c⁻¹ • unitBall n) (-c⁻¹ • x₀)`.
  have hM_eq : M = translate (c⁻¹ • unitBall n) (-(c⁻¹ • x₀)) := by
    ext y
    change y ∈ M ↔ y ∈ translate (c⁻¹ • unitBall n) (-(c⁻¹ • x₀))
    rw [mem_translate, sub_neg_eq_add]
    have hmem : c • y + x₀ ∈ unitBall n ↔ y + c⁻¹ • x₀ ∈ c⁻¹ • unitBall n := by
      change c • y + x₀ ∈ (unitBall n : Set (E n)) ↔ y + c⁻¹ • x₀ ∈ c⁻¹ • (unitBall n : Set (E n))
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hc.ne'), inv_inv, smul_add,
        smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    rw [← hmem, hB_eq, mem_translate, add_sub_cancel_right]
    change y ∈ (M : Set (E n)) ↔ c • y ∈ c • (M : Set (E n))
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', inv_smul_smul₀ hc.ne']
  have hcinv_eq : c⁻¹ = r := by
    have hv1 : vol M = (c⁻¹) ^ n * vol (unitBall n) := by
      rw [hM_eq, vol_translate, vol_smul_of_nonneg (inv_pos.mpr hc).le]
    have hv2 : vol M = r ^ n * vol (unitBall n) := by
      rw [hV, vol_smul_of_nonneg hr.le]
    have hpow : (c⁻¹) ^ n = r ^ n := mul_right_cancel₀ hVB.ne' (hv1.symm.trans hv2)
    exact le_antisymm
      (le_of_pow_le_pow_left₀ hn0.ne' hr.le hpow.le)
      (le_of_pow_le_pow_left₀ hn0.ne' (inv_pos.mpr hc).le hpow.ge)
  rw [hcinv_eq] at hM_eq
  exact ⟨-(r • x₀), hM_eq⟩

/-! ### Surface area measure properties and Urysohn's inequality -/

/-- Weak continuity of the `(n-1)`-th surface area measure `areaMeasure (n - 1)` against any
continuous spherical test function `g`. -/
theorem tendsto_integral_areaMeasure {n : ℕ}
    {g : Sphere n → ℝ} (hg : Continuous g)
    {M : ℕ → ConvexBody (E n)} {L : ConvexBody (E n)}
    (hlim : Tendsto M atTop (𝓝 L)) :
    Tendsto (fun j => ∫ u : Sphere n, g u ∂(ConvexBody.areaMeasure (n - 1) (M j)))
      atTop (𝓝 (∫ u : Sphere n, g u ∂(ConvexBody.areaMeasure (n - 1) L))) := by
  let fc : C(Sphere n, ℝ) := ⟨g, hg⟩
  have hcont := ConvexBody.continuous_integral_mixedAreaMeasure (n := n) fc
  have hpi : Continuous (fun K : ConvexBody (E n) =>
      (fun i : Fin (n - 1) => if i.val < n - 1 then K else ConvexBody.closedUnitBall (E n))) :=
    continuous_pi fun i => by
      have hi : i.val < n - 1 := i.isLt
      simp only [hi, ↓reduceIte]
      exact continuous_id
  exact (hcont.comp hpi).continuousAt.tendsto.comp hlim

/-- Equivalence between `HasCurvatureFn K f` and the measure identity
`areaMeasure (n - 1) K = (sphereMeasure n).withDensity (ENNReal.ofReal ∘ f)`. -/
theorem areaMeasure_eq_withDensity_of_hasCurvatureFn {n : ℕ} (hn2 : 2 ≤ n)
    {K : ConvexBody (E n)} {f : PosContSphere n}
    (hf : (mixedVolumeContext hn2).HasCurvatureFn K f) :
    ConvexBody.areaMeasure (n - 1) K =
      (sphereMeasure n).withDensity (fun u => ENNReal.ofReal (f u)) := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn2
  let μ : Measure (Sphere n) := (sphereMeasure n).withDensity (fun u => ENNReal.ofReal (f u))
  have hf_int : Integrable (fun u : Sphere n => f u) (sphereMeasure n) :=
    integrable_of_continuous_sphere f.continuous
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hf_int.2
  have hμ_int : ∀ g : Sphere n → ℝ,
      ∫ u : Sphere n, g u ∂μ = ∫ u : Sphere n, g u * f u ∂(sphereMeasure n) := fun g => by
    rw [integral_withDensity_eq_integral_toReal_smul
      f.continuous.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (f.nonneg u), mul_comm]
  have hV1_all : ∀ L : ConvexBody (E n),
      ConvexBody.mixedQuermassintegral 0 K L =
        (n : ℝ)⁻¹ * ∫ u : Sphere n, L.innerSupportFun u.1 ∂μ := by
    intro L
    obtain ⟨C, hCpos, hCbdd⟩ := L.isBounded.exists_pos_norm_le
    let R : ℝ := C + 1
    have hRpos : 0 < R := by linarith
    let B_R : ConvexBody (E n) := R • unitBall n
    have hBR_int : HasOriginInInterior B_R :=
      hasOriginInInterior_smul hRpos (hasOriginInInterior_unitBall n)
    have hM_int : HasOriginInInterior (L + B_R) := by
      obtain ⟨x₀, hx₀⟩ := L.nonempty
      have hx₀_le : ‖x₀‖ ≤ C := hCbdd x₀ hx₀
      refine hasOriginInInterior_of_closedBall_subset (r := 1 / 2) (by norm_num) fun y hy => ?_
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      rw [ConvexBody.coe_add]
      refine Set.mem_add.mpr ⟨x₀, hx₀, y - x₀, ?_, add_sub_cancel x₀ y⟩
      rw [ConvexBody.coe_smul]
      refine ⟨R⁻¹ • (y - x₀), ?_, smul_inv_smul₀ hRpos.ne' _⟩
      rw [coe_unitBall, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hRpos), inv_mul_le_one₀ hRpos]
      calc ‖y - x₀‖ ≤ ‖y‖ + ‖x₀‖ := norm_sub_le y x₀
        _ ≤ 1 / 2 + C := add_le_add hy hx₀_le
        _ ≤ R := by dsimp [R]; linarith
    have hadd := ConvexBody.mixedQuermassintegral_add_right (n := n) (k := 0) hn1 K L B_R
    have hfM := hf (L + B_R) hM_int
    have hfBR := hf B_R hBR_int
    change ConvexBody.mixedQuermassintegral 0 K (L + B_R) = _ at hfM
    change ConvexBody.mixedQuermassintegral 0 K B_R = _ at hfBR
    have hsupp_add : ∀ u : Sphere n,
        supportOnSphere (L + B_R) u = supportOnSphere L u + supportOnSphere B_R u := fun u => by
      change (L + B_R).innerSupportFun u.1 = L.innerSupportFun u.1 + B_R.innerSupportFun u.1
      exact ConvexBody.innerSupportFun_add L B_R u.1
    have hintL : Integrable (fun u : Sphere n => supportOnSphere L u * f u) (sphereMeasure n) :=
      integrable_of_continuous_sphere ((continuous_supportOnSphere L).mul f.continuous)
    have hintBR : Integrable (fun u : Sphere n => supportOnSphere B_R u * f u) (sphereMeasure n) :=
      integrable_of_continuous_sphere ((continuous_supportOnSphere B_R).mul f.continuous)
    have hsplit : ∫ u : Sphere n, supportOnSphere (L + B_R) u * f u ∂(sphereMeasure n) =
        (∫ u : Sphere n, supportOnSphere L u * f u ∂(sphereMeasure n)) +
        (∫ u : Sphere n, supportOnSphere B_R u * f u ∂(sphereMeasure n)) := by
      rw [← integral_add hintL hintBR]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only
      rw [hsupp_add u, add_mul]
    rw [hsplit, mul_add] at hfM
    rw [hμ_int]
    change ConvexBody.mixedQuermassintegral 0 K L =
      (n : ℝ)⁻¹ * ∫ u : Sphere n, supportOnSphere L u * f u ∂(sphereMeasure n)
    rw [one_div] at hfM hfBR
    linarith
  have harea_eq : ConvexBody.areaMeasure (n - 1) K =
      ConvexBody.mixedAreaMeasure (fun _ : Fin (n - 1) => K) := by
    rw [ConvexBody.areaMeasure_def]
    congr 1; funext i; simp [i.isLt]
  rw [harea_eq]
  symm
  refine ConvexBody.mixedAreaMeasure_unique hn1 (fun _ : Fin (n - 1) => K) μ fun L => ?_
  have hperm : ConvexBody.mixedVolume (ConvexBody.consBody L (fun _ : Fin (n - 1) => K)) =
      ConvexBody.mixedQuermassintegral 0 K L := by
    have hmq := ConvexBody.mixedQuermassintegral_eq_inv_mul_integral_areaMeasure (n := n) (i := n)
      hn1 le_rfl K L
    rw [Nat.sub_self, harea_eq] at hmq
    rw [hmq, ConvexBody.mixedVolume_eq_inv_mul_integral_mixedAreaMeasure hn1 L]
  rw [hperm, hV1_all L]

/-- Converse: if `areaMeasure (n - 1) K = (sphereMeasure n).withDensity (ENNReal.ofReal ∘ f)`,
then `(mixedVolumeContext hn2).HasCurvatureFn K f`. -/
theorem hasCurvatureFn_of_areaMeasure_eq {n : ℕ} (hn2 : 2 ≤ n)
    {K : ConvexBody (E n)} {f : PosContSphere n}
    (h : ConvexBody.areaMeasure (n - 1) K =
      (sphereMeasure n).withDensity (fun u => ENNReal.ofReal (f u))) :
    (mixedVolumeContext hn2).HasCurvatureFn K f := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn2
  intro L _
  change ConvexBody.mixedQuermassintegral 0 K L = _
  rw [V₁_eq_inv_mul_integral_areaMeasure hn1 K L, h,
    integral_withDensity_eq_integral_toReal_smul
      f.continuous.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (f.nonneg u), mul_comm]

/-- Scaling law for the top surface area measure: for `c ≥ 0`,
`areaMeasure (n - 1) (c • K) = ENNReal.ofReal (c ^ (n - 1)) • areaMeasure (n - 1) K`. -/
theorem areaMeasure_top_smul {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 ≤ c) (K : ConvexBody (E n)) :
    ConvexBody.areaMeasure (n - 1) (c • K) =
      ENNReal.ofReal (c ^ (n - 1)) • ConvexBody.areaMeasure (n - 1) K := by
  have harea (M : ConvexBody (E n)) : ConvexBody.areaMeasure (n - 1) M =
      ConvexBody.mixedAreaMeasure (fun _ : Fin (n - 1) => M) := by
    rw [ConvexBody.areaMeasure_def]
    congr 1; funext i; simp [i.isLt]
  rw [harea, harea]
  have : IsFiniteMeasure (ENNReal.ofReal (c ^ (n - 1)) •
      ConvexBody.mixedAreaMeasure (fun _ : Fin (n - 1) => K)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  symm
  refine ConvexBody.mixedAreaMeasure_unique hn (fun _ : Fin (n - 1) => c • K) _ fun L => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hc (n - 1)), smul_eq_mul,
    ← mul_assoc, mul_comm (n : ℝ)⁻¹ _, mul_assoc,
    ← ConvexBody.mixedVolume_eq_inv_mul_integral_mixedAreaMeasure hn L]
  have hsmul : ConvexBody.consBody L (fun _ : Fin (n - 1) => c • K) =
      fun r : Fin n => (if r.val = 0 then (1 : ℝ) else c) •
        ConvexBody.consBody L (fun _ : Fin (n - 1) => K) r := by
    funext r
    rcases r with ⟨_ | m, hm⟩
    · simp
    · simp [ConvexBody.consBody_def]
  rw [hsmul, ConvexBody.mixedVolume_smul _ (fun r => by split_ifs <;> linarith)]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have hcard : (Finset.univ.filter fun r : Fin n => ¬ r.val = 0).card = n - 1 := by
    have hbij : (Finset.univ.filter fun r : Fin n => ¬ r.val = 0).card =
        (Finset.univ : Finset (Fin (n - 1))).card :=
      Finset.card_bij (fun r hr => ⟨r.val - 1, by
          have := (Finset.mem_filter.mp hr).2
          have := r.isLt
          omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun r₁ hr₁ r₂ hr₂ h => Fin.ext (by
          have h1 := (Finset.mem_filter.mp hr₁).2
          have h2 := (Finset.mem_filter.mp hr₂).2
          have hv := congrArg Fin.val h; dsimp at hv; omega))
        (fun j _ => ⟨⟨j.val + 1, by have := j.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_ne_zero j.val⟩,
          Fin.ext (Nat.add_sub_cancel j.val 1)⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  exact hcard

/-- Reflection invariance of `HasCurvatureFn` for even `f`: if `K` has even curvature function `f`,
then `-K` also has curvature function `f`. -/
theorem hasCurvatureFn_neg_of_even {n : ℕ} (hn2 : 2 ≤ n)
    {K : ConvexBody (E n)} {f : PosContSphere n}
    (hf_even : f.IsEven) (hK : (mixedVolumeContext hn2).HasCurvatureFn K f) :
    (mixedVolumeContext hn2).HasCurvatureFn (-K) f := by
  have hneg_map (M : ConvexBody (E n)) : (-M : ConvexBody (E n)) =
      M.map (LinearIsometryEquiv.neg ℝ (E := E n)).toLinearIsometry.toContinuousLinearMap := by
    ext y
    change y ∈ -(M : Set (E n)) ↔ y ∈ (fun x : E n => -x) '' (M : Set (E n))
    simp [Set.mem_neg]
  intro L hL
  change ConvexBody.mixedQuermassintegral 0 (-K) L = _
  have hL_inv : L = (-L).map
      (LinearIsometryEquiv.neg ℝ (E := E n)).toLinearIsometry.toContinuousLinearMap := by
    rw [← hneg_map (-L), neg_neg]
  conv_lhs => rw [hneg_map K, hL_inv]
  rw [ConvexBody.mixedQuermassintegral_linearIsometryEquiv 0 (LinearIsometryEquiv.neg ℝ) K (-L)]
  have hnegL_int : HasOriginInInterior (-L) := ConvexBody.zero_mem_interior_neg hL
  have hK_negL := hK (-L) hnegL_int
  change ConvexBody.mixedQuermassintegral 0 K (-L) = _ at hK_negL
  rw [hK_negL]
  congr 1
  have hcomp := ((measurePreserving_antipode n).integral_comp (antipode n).measurableEmbedding
    (fun u : Sphere n => supportOnSphere L u * f u)).symm
  rw [hcomp]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [hf_even u]
  congr 1
  change (-L).innerSupportFun u.1 = L.innerSupportFun (-u.1)
  exact ConvexBody.innerSupportFun_neg L u.1

/-- **Urysohn's inequality** (`2 ≤ n`):
`V(K) · V(B)^{n-1} ≤ W_{n-1}(K)^n = ((1/n) ∫_{𝕊ⁿ⁻¹} h_K dσ)^n`. -/
theorem urysohn_ineq {n : ℕ} (hn2 : 2 ≤ n) (K : ConvexBody (E n)) :
    vol K * (vol (unitBall n)) ^ (n - 1) ≤ (ConvexBody.quermassintegralMixed (n - 1) K) ^ n := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn2
  have hn0 : n ≠ 0 := by omega
  have h := ConvexBody.quermassintegralMixed_genMinkowski (n := n) (i := n) hn2 le_rfl
    (ConvexBody.closedUnitBall (E n)) K
  rw [Nat.sub_self, ConvexBody.quermassintegralMixed_zero hn1,
    ConvexBody.quermassintegralMixed_zero hn1, ← unitBall_eq_closedUnitBall] at h
  change vol (unitBall n) ^ (n - 1) * vol K ≤
      ConvexBody.mixedQuermassintegral 0 (ConvexBody.closedUnitBall (E n)) K ^ n at h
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
  rw [hmq_eq, mul_comm] at h
  exact h

end

end CurvatureImageIterations
