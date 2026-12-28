import CurvatureImageIterations.ConvexGeometry.EntropyPoint

/-!
# Isotropic Entropy Points, Continuity, and Unconditional `CurvatureImageOp`

This module completes [Ivaki2016, Lemma 3.1, Theorem 7.1] for the isotropic regime (`φ ≡ 1`,
`-n ≤ p < 1`) via Busemann's Theorem 1.12 and Guan–Ni hyperplane reflection, and constructs the
curvature image operator `CurvatureImageOp` unconditionally for all regimes of Assumption 3.1:

* `exists_entropyPoint_isotropic` (`2 ≤ n`, `p < 1`, `φ ≡ 1`): existence and variational
  characterization of the unique interior entropy point `e_p(M) ∈ int M`.
* `tendsto_entropyPoint_isotropic` (`2 ≤ n`, `p < 1`, `φ ≡ 1`): Hausdorff continuity of the
  isotropic entropy point map ([Ivaki2016, Theorem 7.1]).
* `curvatureImageOp_non_even` (`2 ≤ n`, `p ≤ -n + 1`, arbitrary `φ`): unconditional
  `CurvatureImageOp`.
* `curvatureImageOp_isotropic` (`2 ≤ n`, `p < 1`, `φ ≡ 1`): unconditional `CurvatureImageOp`.
* `curvatureImageEven` (`2 ≤ n`, `p ≠ 1`, `φ.IsEven`): unconditional origin-symmetric curvature
  image operator on `𝒦_e ∩ 𝒦_o`.
-/

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal
open Set Metric Filter MeasureTheory

namespace CurvatureImageIterations

noncomputable section

/-! ### Shared Busemann + Guan–Ni reflection calculus on `𝕊ⁿ⁻¹` -/

private lemma lintegral_split_reflection {n : ℕ} (ν : Sphere n)
    {F : Sphere n → ℝ≥0∞} (hF : Measurable F) :
    let rS := sphereHomeomorphOfLinearIsometryEquiv (EuclideanGeometry.orthReflection ν.1)
    let Hpos : Set (Sphere n) := {u : Sphere n | 0 < ⟪u.1, ν.1⟫}
    let Heq : Set (Sphere n) := {u : Sphere n | ⟪u.1, ν.1⟫ = 0}
    ∫⁻ u : Sphere n, F u ∂(sphereMeasure n) =
      (∫⁻ u in Hpos, (F u + F (rS u)) ∂(sphereMeasure n)) +
      (∫⁻ u in Heq, F u ∂(sphereMeasure n)) := by
  intro rS Hpos Heq
  let Hneg : Set (Sphere n) := {u : Sphere n | ⟪u.1, ν.1⟫ < 0}
  have hHpos_m : MeasurableSet Hpos :=
    (isOpen_lt continuous_const (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const)).measurableSet
  have hHneg_m : MeasurableSet Hneg :=
    (isOpen_lt (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const) continuous_const).measurableSet
  have hHeq_m : MeasurableSet Heq :=
    (isClosed_eq (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const) continuous_const).measurableSet
  have huniv : (Set.univ : Set (Sphere n)) = (Hpos ∪ Hneg) ∪ Heq := by
    ext u; simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, Hpos, Hneg, Heq, true_iff]
    rcases lt_trichotomy ⟪u.1, ν.1⟫ 0 with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
  have hdisj1 : Disjoint Hpos Hneg := Set.disjoint_left.mpr fun u h1 h2 => by
    change 0 < ⟪u.1, ν.1⟫ at h1; change ⟪u.1, ν.1⟫ < 0 at h2; linarith
  have hdisj2 : Disjoint (Hpos ∪ Hneg) Heq := Set.disjoint_left.mpr fun u h1 h2 => by
    change ⟪u.1, ν.1⟫ = 0 at h2
    rcases h1 with h | h
    · change 0 < ⟪u.1, ν.1⟫ at h; linarith
    · change ⟪u.1, ν.1⟫ < 0 at h; linarith
  have hrS_inner : ∀ u : Sphere n, ⟪(rS u).1, ν.1⟫ = -⟪u.1, ν.1⟫ := fun u =>
    EuclideanGeometry.inner_orthReflection_self_left ν.1 u.1
  have hrS_pre : rS ⁻¹' Hpos = Hneg := by
    ext u; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Hpos, Hneg, hrS_inner]; constructor <;> intro h <;> linarith
  have hmp := measurePreserving_sphere_of_linearIsometryEquiv (EuclideanGeometry.orthReflection ν.1)
  have hneg_eq : ∫⁻ u in Hneg, F u ∂(sphereMeasure n) = ∫⁻ u in Hpos, F (rS u) ∂(sphereMeasure n) := by
    have hcomp' := hmp.setLIntegral_comp_preimage_emb rS.measurableEmbedding (F ∘ rS) Hpos
    rw [hrS_pre] at hcomp'
    have hinv : ∀ u : Sphere n, (F ∘ rS) (rS u) = F u := fun u => by
      change F (rS (rS u)) = F u
      congr 1; apply Subtype.ext; exact EuclideanGeometry.orthReflection_orthReflection ν.1 u.1
    have hcongr : (fun x : Sphere n => (F ∘ rS) (rS x)) = F := funext hinv
    change ∫⁻ x in Hneg, (F ∘ rS) (rS x) ∂(sphereMeasure n) = ∫⁻ y in Hpos, F (rS y) ∂(sphereMeasure n) at hcomp'
    rwa [hcongr] at hcomp'
  calc ∫⁻ u : Sphere n, F u ∂(sphereMeasure n)
      = ∫⁻ u in (Hpos ∪ Hneg) ∪ Heq, F u ∂(sphereMeasure n) := by rw [← huniv, Measure.restrict_univ]
    _ = (∫⁻ u in Hpos ∪ Hneg, F u ∂(sphereMeasure n)) + (∫⁻ u in Heq, F u ∂(sphereMeasure n)) :=
        lintegral_union hHeq_m hdisj2
    _ = (∫⁻ u in Hpos, F u ∂(sphereMeasure n)) + (∫⁻ u in Hneg, F u ∂(sphereMeasure n)) +
          (∫⁻ u in Heq, F u ∂(sphereMeasure n)) := by
        rw [lintegral_union hHneg_m hdisj1]
    _ = (∫⁻ u in Hpos, (F u + F (rS u)) ∂(sphereMeasure n)) +
          (∫⁻ u in Heq, F u ∂(sphereMeasure n)) := by
        rw [hneg_eq, lintegral_add_left hF]

private lemma integral_split_reflection {n : ℕ} (ν : Sphere n)
    {F : Sphere n → ℝ} (hF : Integrable F (sphereMeasure n)) :
    let rS := sphereHomeomorphOfLinearIsometryEquiv (EuclideanGeometry.orthReflection ν.1)
    let Hpos : Set (Sphere n) := {u : Sphere n | 0 < ⟪u.1, ν.1⟫}
    let Heq : Set (Sphere n) := {u : Sphere n | ⟪u.1, ν.1⟫ = 0}
    ∫ u : Sphere n, F u ∂(sphereMeasure n) =
      (∫ u in Hpos, (F u + F (rS u)) ∂(sphereMeasure n)) +
      (∫ u in Heq, F u ∂(sphereMeasure n)) := by
  intro rS Hpos Heq
  let Hneg : Set (Sphere n) := {u : Sphere n | ⟪u.1, ν.1⟫ < 0}
  have hHpos_m : MeasurableSet Hpos :=
    (isOpen_lt continuous_const (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const)).measurableSet
  have hHneg_m : MeasurableSet Hneg :=
    (isOpen_lt (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const) continuous_const).measurableSet
  have hHeq_m : MeasurableSet Heq :=
    (isClosed_eq (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const) continuous_const).measurableSet
  have huniv : (Set.univ : Set (Sphere n)) = (Hpos ∪ Hneg) ∪ Heq := by
    ext u; simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, Hpos, Hneg, Heq, true_iff]
    rcases lt_trichotomy ⟪u.1, ν.1⟫ 0 with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
  have hdisj1 : Disjoint Hpos Hneg := Set.disjoint_left.mpr fun u h1 h2 => by
    change 0 < ⟪u.1, ν.1⟫ at h1; change ⟪u.1, ν.1⟫ < 0 at h2; linarith
  have hdisj2 : Disjoint (Hpos ∪ Hneg) Heq := Set.disjoint_left.mpr fun u h1 h2 => by
    change ⟪u.1, ν.1⟫ = 0 at h2
    rcases h1 with h | h
    · change 0 < ⟪u.1, ν.1⟫ at h; linarith
    · change ⟪u.1, ν.1⟫ < 0 at h; linarith
  have hrS_inner : ∀ u : Sphere n, ⟪(rS u).1, ν.1⟫ = -⟪u.1, ν.1⟫ := fun u =>
    EuclideanGeometry.inner_orthReflection_self_left ν.1 u.1
  have hrS_pre : rS ⁻¹' Hpos = Hneg := by
    ext u; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Hpos, Hneg, hrS_inner]; constructor <;> intro h <;> linarith
  have hmp := measurePreserving_sphere_of_linearIsometryEquiv (EuclideanGeometry.orthReflection ν.1)
  have hFrS_int : Integrable (F ∘ rS) (sphereMeasure n) := hmp.integrable_comp_of_integrable hF
  have hneg_eq : ∫ u in Hneg, F u ∂(sphereMeasure n) = ∫ u in Hpos, F (rS u) ∂(sphereMeasure n) := by
    have hcomp' := hmp.setIntegral_preimage_emb rS.measurableEmbedding (F ∘ rS) Hpos
    rw [hrS_pre] at hcomp'
    have hinv : ∀ u : Sphere n, (F ∘ rS) (rS u) = F u := fun u => by
      change F (rS (rS u)) = F u
      congr 1; apply Subtype.ext; exact EuclideanGeometry.orthReflection_orthReflection ν.1 u.1
    have hcongr : (fun x : Sphere n => (F ∘ rS) (rS x)) = F := funext hinv
    change ∫ x in Hneg, (F ∘ rS) (rS x) ∂(sphereMeasure n) = ∫ y in Hpos, F (rS y) ∂(sphereMeasure n) at hcomp'
    rwa [hcongr] at hcomp'
  calc ∫ u : Sphere n, F u ∂(sphereMeasure n)
      = ∫ u in (Hpos ∪ Hneg) ∪ Heq, F u ∂(sphereMeasure n) := by rw [← huniv, Measure.restrict_univ]
    _ = (∫ u in Hpos ∪ Hneg, F u ∂(sphereMeasure n)) + (∫ u in Heq, F u ∂(sphereMeasure n)) :=
        setIntegral_union hdisj2 hHeq_m hF.integrableOn hF.integrableOn
    _ = (∫ u in Hpos, F u ∂(sphereMeasure n)) + (∫ u in Hneg, F u ∂(sphereMeasure n)) +
          (∫ u in Heq, F u ∂(sphereMeasure n)) := by
        rw [setIntegral_union hdisj1 hHneg_m hF.integrableOn hF.integrableOn]
    _ = (∫ u in Hpos, (F u + F (rS u)) ∂(sphereMeasure n)) +
          (∫ u in Heq, F u ∂(sphereMeasure n)) := by
        have hadd := integral_add (hF.integrableOn (s := Hpos)) (hFrS_int.integrableOn (s := Hpos))
        change ∫ u in Hpos, (F u + F (rS u)) ∂(sphereMeasure n) =
          (∫ u in Hpos, F u ∂(sphereMeasure n)) + (∫ u in Hpos, F (rS u) ∂(sphereMeasure n)) at hadd
        rw [hneg_eq, ← hadd]

private lemma busemann_reflection_props {n : ℕ} {N : ConvexBody (E n)}
    (h0 : (0 : E n) ∈ N) (h0_not : (0 : E n) ∉ interior (N : Set (E n)))
    (hNint : (interior (N : Set (E n))).Nonempty) :
    ∃ (ν : Sphere n) (t₀ : ℝ), 0 < t₀ ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) t₀, -(t • ν.1) ∈ interior (N : Set (E n))) ∧
      let rS := sphereHomeomorphOfLinearIsometryEquiv (EuclideanGeometry.orthReflection ν.1)
      let Hpos : Set (Sphere n) := {u : Sphere n | 0 < ⟪u.1, ν.1⟫}
      (∀ u ∈ Hpos, supportOnSphere N u ≤ supportOnSphere N (rS u)) ∧
      (∀ u ∈ Hpos, (t₀ / 2) * ⟪u.1, ν.1⟫ ≤ supportOnSphere N (rS u)) ∧
      ∃ U : Set (Sphere n), IsOpen U ∧ U ⊆ Hpos ∧ 0 < sphereMeasure n U ∧
        ∀ u ∈ U, supportOnSphere N u < supportOnSphere N (rS u) := by
  obtain ⟨ν, t₀, ht₀_pos, hν_le, hν_supp, hinward⟩ :=
    exists_outerNormal_inward_mem_interior hNint h0 h0_not
  have hν_le' : ∀ y ∈ N, ⟪y, ν.1⟫ ≤ 0 := fun y hy => by simpa using hν_le y hy
  have hν_supp' : supportOnSphere N ν = 0 := by
    change supportFn N ν.1 = 0; rw [hν_supp, inner_zero_left]
  have hinward' : ∀ t ∈ Set.Ioo (0 : ℝ) t₀, -(t • ν.1) ∈ interior (N : Set (E n)) := fun t ht => by
    simpa using hinward t ht
  let rS := sphereHomeomorphOfLinearIsometryEquiv (EuclideanGeometry.orthReflection ν.1)
  let Hpos : Set (Sphere n) := {u : Sphere n | 0 < ⟪u.1, ν.1⟫}
  have hν_norm : ‖ν.1‖ = 1 := mem_sphere_zero_iff_norm.mp ν.2
  have hle : ∀ u ∈ Hpos, supportOnSphere N u ≤ supportOnSphere N (rS u) := by
    intro u hu
    obtain ⟨x, hxN, hx_eq⟩ := exists_mem_supportFn_eq N u.1
    have hinner : ⟪x, (rS u).1⟫ = ⟪x, u.1⟫ - 2 * ⟪ν.1, u.1⟫ * ⟪x, ν.1⟫ := by
      change ⟪x, EuclideanGeometry.orthReflection ν.1 u.1⟫ = _
      rw [EuclideanGeometry.orthReflection_apply_of_norm_eq_one hν_norm, inner_sub_right,
        real_inner_smul_right]
    have hge : ⟪x, u.1⟫ ≤ ⟪x, (rS u).1⟫ := by
      rw [hinner]
      have hu' : 0 < ⟪u.1, ν.1⟫ := hu
      have h1 : 0 ≤ 2 * ⟪ν.1, u.1⟫ := by rw [real_inner_comm]; linarith
      have h2 : ⟪x, ν.1⟫ ≤ 0 := hν_le' x hxN
      nlinarith
    exact (hx_eq.symm.le.trans hge).trans (inner_le_supportFn hxN (rS u).1)
  have hb_ge : ∀ u ∈ Hpos, (t₀ / 2) * ⟪u.1, ν.1⟫ ≤ supportOnSphere N (rS u) := by
    intro u _
    have hmem : -((t₀ / 2) • ν.1) ∈ N :=
      interior_subset (hinward' (t₀ / 2) ⟨half_pos ht₀_pos, half_lt_self ht₀_pos⟩)
    have hinner : ⟪-((t₀ / 2) • ν.1), (rS u).1⟫ = (t₀ / 2) * ⟪u.1, ν.1⟫ := by
      rw [inner_neg_left, real_inner_smul_left]
      have h1 : ⟪ν.1, (rS u).1⟫ = -⟪ν.1, u.1⟫ :=
        EuclideanGeometry.inner_orthReflection_self_right ν.1 u.1
      rw [h1, real_inner_comm]; ring
    rw [← hinner]
    exact inner_le_supportFn hmem (rS u).1
  let U : Set (Sphere n) := Hpos ∩ {u : Sphere n | supportOnSphere N u < supportOnSphere N (rS u)}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const)).inter
      (isOpen_lt (continuous_supportOnSphere N) ((continuous_supportOnSphere N).comp rS.continuous))
  have hν_U : ν ∈ U := by
    have hν_Hpos : ν ∈ Hpos := by
      change 0 < ⟪ν.1, ν.1⟫; rw [real_inner_self_eq_norm_sq, hν_norm]; norm_num
    refine ⟨hν_Hpos, ?_⟩
    change supportOnSphere N ν < supportOnSphere N (rS ν)
    rw [hν_supp']
    have h1 := hb_ge ν hν_Hpos
    rw [real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one] at h1
    linarith [half_pos ht₀_pos]
  exact ⟨ν, t₀, ht₀_pos, hinward', hle, hb_ge, U, hU_open, Set.inter_subset_left,
    hU_open.measure_pos (sphereMeasure n) ⟨ν, hν_U⟩, fun _ hu => hu.2⟩

/-! ### Boundary exclusion in the isotropic case (`φ ≡ 1`, `p < 1`) -/

/-- For `p < 0` and `φ ≡ 1`, a minimizer `e ∈ M` of `negEnergy p 1 M` with finite value
cannot lie on `∂M`. -/
private lemma negEnergy_iso_not_min_at_boundary {n : ℕ} {p : ℝ} (hp : p < 0)
    {M : ConvexBody (E n)} (hMint : (interior (M : Set (E n))).Nonempty)
    {e : E n} (he_mem : e ∈ M) (he_not : e ∉ interior (M : Set (E n)))
    (he_fin : negEnergy p (PosContSphere.one n) M e < ⊤) :
    ∃ x ∈ interior (M : Set (E n)),
      negEnergy p (PosContSphere.one n) M x < negEnergy p (PosContSphere.one n) M e := by
  let N : ConvexBody (E n) := translate M (-e)
  have h0N : (0 : E n) ∈ N := by rw [mem_translate]; simpa using he_mem
  have h0_not : (0 : E n) ∉ interior (N : Set (E n)) := fun h0 => by
    have himg : (N : Set (E n)) = (Homeomorph.addRight (-e)) '' (M : Set (E n)) := by
      ext z; simp [N, Homeomorph.addRight, mem_translate, sub_neg_eq_add, add_comm]
    rw [himg, ← (Homeomorph.addRight (-e)).image_interior] at h0
    obtain ⟨z, hz, hze⟩ := h0
    have hzeq : z = e := by
      change z + (-e) = 0 at hze; exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hze)
    exact he_not (hzeq ▸ hz)
  have hNint : (interior (N : Set (E n))).Nonempty := by
    obtain ⟨q, hq⟩ := hMint
    refine ⟨q - e, ?_⟩
    have himg : (N : Set (E n)) = (Homeomorph.addRight (-e)) '' (M : Set (E n)) := by
      ext z; simp [N, Homeomorph.addRight, mem_translate, sub_neg_eq_add, add_comm]
    rw [himg, ← (Homeomorph.addRight (-e)).image_interior]
    exact ⟨q, hq, by simp [Homeomorph.addRight, sub_eq_add_neg]⟩
  obtain ⟨ν, t₀, ht₀_pos, hinward, hle, hb_ge, U, hU_open, hU_sub, hU_pos, hU_lt⟩ :=
    busemann_reflection_props h0N h0_not hNint
  let rS := sphereHomeomorphOfLinearIsometryEquiv (EuclideanGeometry.orthReflection ν.1)
  let Hpos : Set (Sphere n) := {u : Sphere n | 0 < ⟪u.1, ν.1⟫}
  let Heq : Set (Sphere n) := {u : Sphere n | ⟪u.1, ν.1⟫ = 0}
  have hHpos_m : MeasurableSet Hpos :=
    (isOpen_lt continuous_const (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const)).measurableSet
  -- Express `negEnergy p 1 M (e - s • ν.1)` via `N`.
  have hE_eq : ∀ s : ℝ, negEnergy p (PosContSphere.one n) M (e - s • ν.1) =
      ∫⁻ u : Sphere n, (ENNReal.ofReal (supportOnSphere N u + s * ⟪u.1, ν.1⟫)) ^ p
        ∂(sphereMeasure n) := by
    intro s
    unfold negEnergy
    refine lintegral_congr fun u => ?_
    simp only [PosContSphere.one_apply, ENNReal.ofReal_one, inv_one, one_mul]
    congr 2
    rw [inner_sub_left, real_inner_smul_left, ← supportOnSphere_sub_inner_eq_translate M e u,
      real_inner_comm ν.1 u.1]
    ring
  have hE0_eq : negEnergy p (PosContSphere.one n) M e =
      ∫⁻ u : Sphere n, (ENNReal.ofReal (supportOnSphere N u)) ^ p ∂(sphereMeasure n) := by
    simpa using hE_eq 0
  have hmeas0 : Measurable (fun u : Sphere n => (ENNReal.ofReal (supportOnSphere N u)) ^ p) :=
    ((continuous_supportOnSphere N).measurable.ennreal_ofReal).pow_const p
  have hsplit0 := lintegral_split_reflection ν hmeas0
  rw [hE0_eq, hsplit0] at he_fin
  have hHpos_fin : ∫⁻ u in Hpos, ((ENNReal.ofReal (supportOnSphere N u)) ^ p +
      (ENNReal.ofReal (supportOnSphere N (rS u))) ^ p) ∂(sphereMeasure n) < ⊤ :=
    lt_of_le_of_lt le_self_add he_fin
  have hHeq_fin : ∫⁻ u in Heq, (ENNReal.ofReal (supportOnSphere N u)) ^ p ∂(sphereMeasure n) < ⊤ :=
    lt_of_le_of_lt le_add_self he_fin
  have ha_fin : ∫⁻ u in Hpos, (ENNReal.ofReal (supportOnSphere N u)) ^ p ∂(sphereMeasure n) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun _ => le_self_add) hHpos_fin
  have hb_fin : ∫⁻ u in Hpos, (ENNReal.ofReal (supportOnSphere N (rS u))) ^ p ∂(sphereMeasure n) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun _ => le_add_self) hHpos_fin
  -- `supportOnSphere N u > 0` for `σ`-a.e. `u ∈ Hpos`.
  have ha_ae_pos : ∀ᵐ u ∂((sphereMeasure n).restrict Hpos), 0 < supportOnSphere N u := by
    have hfin := ae_lt_top hmeas0 ha_fin.ne
    filter_upwards [hfin] with u hu
    have hnn : 0 ≤ supportOnSphere N u := by
      have := inner_le_supportFn h0N u.1; rwa [inner_zero_left] at this
    refine lt_of_le_of_ne hnn (Ne.symm fun h0 => ?_)
    rw [h0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg hp] at hu
    exact lt_irrefl ⊤ hu
  -- `b^p` is Bochner-integrable on `Hpos`.
  have hb_int : IntegrableOn (fun u : Sphere n => (supportOnSphere N (rS u)) ^ p) Hpos (sphereMeasure n) := by
    have hmeas_b : AEStronglyMeasurable (fun u : Sphere n => (supportOnSphere N (rS u)) ^ p)
        ((sphereMeasure n).restrict Hpos) :=
      (((continuous_supportOnSphere N).comp rS.continuous).measurable.pow_const p).aestronglyMeasurable
    refine ⟨hmeas_b, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun u =>
      Real.rpow_nonneg (by have := inner_le_supportFn h0N (rS u).1; rwa [inner_zero_left] at this) p)]
    have hcongr : ∫⁻ u in Hpos, ENNReal.ofReal ((supportOnSphere N (rS u)) ^ p) ∂(sphereMeasure n) =
        ∫⁻ u in Hpos, (ENNReal.ofReal (supportOnSphere N (rS u))) ^ p ∂(sphereMeasure n) := by
      refine setLIntegral_congr_fun hHpos_m fun u hu => ?_
      have hbpos : 0 < supportOnSphere N (rS u) :=
        (mul_pos (half_pos ht₀_pos) hu).trans_le (hb_ge u hu)
      exact (ENNReal.ofReal_rpow_of_pos hbpos).symm
    rwa [hcongr]
  -- Define step sequence `s k = t₀ / (4 * (k + 1)) ∈ (0, t₀ / 4]`.
  let s : ℕ → ℝ := fun k => t₀ / (4 * ((k : ℝ) + 1))
  have hs_pos : ∀ k, 0 < s k := fun k => div_pos ht₀_pos (by positivity)
  have hs_le : ∀ k, s k ≤ t₀ / 4 := fun k => by
    dsimp [s]
    have h1 : (4 : ℝ) ≤ 4 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact div_le_div_of_nonneg_left ht₀_pos.le (by norm_num) h1
  have hs_lt : ∀ k, s k < t₀ := fun k => (hs_le k).trans_lt (by linarith)
  have hs_lim : Tendsto s atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : s = fun k : ℕ => (t₀ / 4) * ((k : ℝ) + 1)⁻¹ := by
      funext k; simp [s, div_eq_mul_inv]; ring
    rw [h2]; simpa using h1.const_mul (t₀ / 4)
  -- Step 1 (Term 2 — RHS): Dominated convergence on `Hpos` for `R k u = ((b - s_k c)^p - b^p) / s_k`.
  let Rfn : ℕ → Sphere n → ℝ := fun k u =>
    ((supportOnSphere N (rS u) - s k * ⟪u.1, ν.1⟫) ^ p - (supportOnSphere N (rS u)) ^ p) / s k
  let Rlim : Sphere n → ℝ := fun u => (-p) * ⟪u.1, ν.1⟫ * (supportOnSphere N (rS u)) ^ (p - 1)
  have hb_half : ∀ k, ∀ u ∈ Hpos, supportOnSphere N (rS u) / 2 ≤ supportOnSphere N (rS u) - s k * ⟪u.1, ν.1⟫ := by
    intro k u hu
    have h1 : s k * ⟪u.1, ν.1⟫ ≤ (t₀ / 4) * ⟪u.1, ν.1⟫ :=
      mul_le_mul_of_nonneg_right (hs_le k) hu.le
    have h2 : (t₀ / 2) * ⟪u.1, ν.1⟫ ≤ supportOnSphere N (rS u) := hb_ge u hu
    linarith
  have hR_bound : ∀ k, ∀ u ∈ Hpos,
      0 ≤ Rfn k u ∧ Rfn k u ≤ (2 ^ (1 - p) * (-p) * (2 / t₀)) * (supportOnSphere N (rS u)) ^ p := by
    intro k u hu
    set b := supportOnSphere N (rS u)
    set c := ⟪u.1, ν.1⟫
    have hc_pos : 0 < c := hu
    have hb_pos : 0 < b := (mul_pos (half_pos ht₀_pos) hc_pos).trans_le (hb_ge u hu)
    have hbm_pos : 0 < b - s k * c := (half_pos hb_pos).trans_le (hb_half k u hu)
    have hnonneg : 0 ≤ Rfn k u := by
      refine div_nonneg (sub_nonneg.mpr ?_) (hs_pos k).le
      exact Real.rpow_le_rpow_of_nonpos hbm_pos (by nlinarith [hs_pos k, hc_pos]) hp.le
    -- Apply MVT to `g(t) = (b - t * c)^p` on `[0, s k]`.
    have hdiff_g : ∀ t ∈ Set.Icc (0 : ℝ) (s k),
        HasDerivAt (fun x : ℝ => (b - x * c) ^ p) ((-p) * c * (b - t * c) ^ (p - 1)) t := by
      intro t ht
      have hbt : 0 < b - t * c := by
        have : t * c ≤ s k * c := mul_le_mul_of_nonneg_right ht.2 hc_pos.le
        linarith
      have hlin : HasDerivAt (fun x : ℝ => b - x * c) (-c) t := by
        have h1 := ((hasDerivAt_id t).mul_const c).const_sub b
        simpa only [id_eq, one_mul] using h1
      refine (hlin.rpow_const (Or.inl hbt.ne')).congr_deriv ?_; ring
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => (b - x * c) ^ p)
      (fun t => (-p) * c * (b - t * c) ^ (p - 1)) (hs_pos k)
      (fun t ht => (hdiff_g t ht).continuousAt.continuousWithinAt)
      (fun t ht => hdiff_g t (Set.Ioo_subset_Icc_self ht))
    simp only [zero_mul, sub_zero] at hξ_eq
    have hR_eq : Rfn k u = (-p) * c * (b - ξ * c) ^ (p - 1) := by
      dsimp only [Rfn]; rw [← hξ_eq]
    have hξ_ge : b / 2 ≤ b - ξ * c := by
      have : ξ * c ≤ s k * c := mul_le_mul_of_nonneg_right hξ_mem.2.le hc_pos.le
      linarith [hb_half k u hu]
    have hpow_le : (b - ξ * c) ^ (p - 1) ≤ (b / 2) ^ (p - 1) :=
      Real.rpow_le_rpow_of_nonpos (half_pos hb_pos) hξ_ge (by linarith)
    have h2pow : (b / 2) ^ (p - 1) = 2 ^ (1 - p) * b ^ (p - 1) := by
      rw [div_eq_mul_inv, Real.mul_rpow hb_pos.le (by norm_num), ← Real.rpow_neg_one (2 : ℝ),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ring_nf
    have hc_le : c ≤ (2 / t₀) * b := by
      have h := hb_ge u hu
      have h1 : t₀ * c ≤ 2 * b := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ ht₀_pos]; linarith
    have hbp : b * b ^ (p - 1) = b ^ p := by
      conv_lhs => arg 1; rw [← Real.rpow_one b]
      rw [← Real.rpow_add hb_pos, add_sub_cancel]
    refine ⟨hnonneg, ?_⟩
    rw [hR_eq]
    calc (-p) * c * (b - ξ * c) ^ (p - 1)
        ≤ (-p) * c * (2 ^ (1 - p) * b ^ (p - 1)) := by
          rw [← h2pow]; exact mul_le_mul_of_nonneg_left hpow_le (by nlinarith)
      _ = 2 ^ (1 - p) * (-p) * (c * b ^ (p - 1)) := by ring
      _ ≤ 2 ^ (1 - p) * (-p) * (((2 / t₀) * b) * b ^ (p - 1)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg hb_pos.le _))
            (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith))
      _ = (2 ^ (1 - p) * (-p) * (2 / t₀)) * (b * b ^ (p - 1)) := by ring
      _ = (2 ^ (1 - p) * (-p) * (2 / t₀)) * b ^ p := by rw [hbp]
  have hR_lim : Tendsto (fun k => ∫ u in Hpos, Rfn k u ∂(sphereMeasure n)) atTop
      (𝓝 (∫ u in Hpos, Rlim u ∂(sphereMeasure n))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun u => (2 ^ (1 - p) * (-p) * (2 / t₀)) * (supportOnSphere N (rS u)) ^ p) ?_
      (hb_int.const_mul _) ?_ ?_
    · intro k
      exact (((((continuous_supportOnSphere N).comp rS.continuous).sub
        (continuous_const.mul (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const))).measurable.pow_const p).sub
        (((continuous_supportOnSphere N).comp rS.continuous).measurable.pow_const p)).div_const (s k)
        |>.aestronglyMeasurable
    · intro k
      filter_upwards [ae_restrict_mem hHpos_m] with u hu
      have hb := hR_bound k u hu
      rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2
    · filter_upwards [ae_restrict_mem hHpos_m] with u hu
      set b := supportOnSphere N (rS u)
      set c := ⟪u.1, ν.1⟫
      have hb_pos : 0 < b := (mul_pos (half_pos ht₀_pos) hu).trans_le (hb_ge u hu)
      have hlin : HasDerivAt (fun x : ℝ => b - x * c) (-c) 0 := by
        have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const c).const_sub b
        simpa only [id_eq, one_mul] using h1
      have hdg : HasDerivAt (fun x : ℝ => (b - x * c) ^ p) (Rlim u) 0 := by
        have h1 := hlin.rpow_const (p := p) (Or.inl (by simpa using hb_pos.ne'))
        refine h1.congr_deriv ?_; dsimp [Rlim]; simp; ring
      have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hdg
      have hcomp := hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_lim
        (Eventually.of_forall fun k => (hs_pos k).ne'))
      refine hcomp.congr fun k => ?_
      change (s k)⁻¹ • ((b - (0 + s k) * c) ^ p - (b - 0 * c) ^ p) = ((b - s k * c) ^ p - b ^ p) / s k
      simp only [zero_add, zero_mul, sub_zero, smul_eq_mul, div_eq_inv_mul]
  -- Step 2 (Term 1 — LHS): Fatou's lemma on `Hpos` for `L k u = (a^p - (a + s_k c)^p) / s_k`.
  let Lfn : ℕ → Sphere n → ℝ≥0∞ := fun k u =>
    ((ENNReal.ofReal (supportOnSphere N u)) ^ p -
      (ENNReal.ofReal (supportOnSphere N u + s k * ⟪u.1, ν.1⟫)) ^ p) / ENNReal.ofReal (s k)
  let Llim : Sphere n → ℝ≥0∞ := fun u =>
    ENNReal.ofReal ((-p) * ⟪u.1, ν.1⟫) * (ENNReal.ofReal (supportOnSphere N u)) ^ (p - 1)
  have hL_meas : ∀ k, Measurable (Lfn k) := fun k =>
    (((continuous_supportOnSphere N).measurable.ennreal_ofReal.pow_const p).sub
      ((((continuous_supportOnSphere N).add (continuous_const.mul
        (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const))).measurable.ennreal_ofReal).pow_const p)).div_const _
  have hL_lim_ae : ∀ᵐ u ∂((sphereMeasure n).restrict Hpos),
      Tendsto (fun k => Lfn k u) atTop (𝓝 (Llim u)) := by
    filter_upwards [ae_restrict_mem hHpos_m, ha_ae_pos] with u hu ha_pos
    set a := supportOnSphere N u
    set c := ⟪u.1, ν.1⟫
    have hc_pos : 0 < c := hu
    have hlin : HasDerivAt (fun x : ℝ => a + x * c) c 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add a
      simpa only [id_eq, one_mul] using h1
    have hdg : HasDerivAt (fun x : ℝ => -(a + x * c) ^ p) ((-p) * c * a ^ (p - 1)) 0 := by
      have h1 := (hlin.rpow_const (p := p) (Or.inl (by simpa using ha_pos.ne'))).neg
      refine h1.congr_deriv ?_; simp only [zero_mul, add_zero]; ring
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hdg
    have hcomp := hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_lim
      (Eventually.of_forall fun k => (hs_pos k).ne'))
    have henn := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hcomp
    have hLlim_eq : ENNReal.ofReal ((-p) * c * a ^ (p - 1)) = Llim u := by
      dsimp only [Llim]
      change ENNReal.ofReal ((-p) * c * a ^ (p - 1)) = ENNReal.ofReal ((-p) * c) * ENNReal.ofReal a ^ (p - 1)
      rw [ENNReal.ofReal_mul (by nlinarith), ENNReal.ofReal_rpow_of_pos ha_pos]
    rw [hLlim_eq] at henn
    refine henn.congr fun k => ?_
    dsimp only [Function.comp_def, Lfn]
    change ENNReal.ofReal ((s k)⁻¹ • (-(a + (0 + s k) * c) ^ p - -(a + 0 * c) ^ p)) =
      (ENNReal.ofReal a ^ p - ENNReal.ofReal (a + s k * c) ^ p) / ENNReal.ofReal (s k)
    have hpos_ac : 0 < a + s k * c := by nlinarith [ha_pos, hs_pos k]
    rw [ENNReal.ofReal_rpow_of_pos ha_pos, ENNReal.ofReal_rpow_of_pos hpos_ac,
      ← ENNReal.ofReal_sub _ (Real.rpow_nonneg hpos_ac.le p),
      ← ENNReal.ofReal_div_of_pos (hs_pos k)]
    congr 1; simp only [zero_add, zero_mul, add_zero, smul_eq_mul, div_eq_inv_mul]; ring
  have hFatou : ∫⁻ u in Hpos, Llim u ∂(sphereMeasure n) ≤
      liminf (fun k => ∫⁻ u in Hpos, Lfn k u ∂(sphereMeasure n)) atTop := by
    calc ∫⁻ u in Hpos, Llim u ∂(sphereMeasure n)
        = ∫⁻ u in Hpos, liminf (fun k => Lfn k u) atTop ∂(sphereMeasure n) :=
          lintegral_congr_ae (hL_lim_ae.mono fun _ hu => hu.liminf_eq.symm)
      _ ≤ liminf (fun k => ∫⁻ u in Hpos, Lfn k u ∂(sphereMeasure n)) atTop :=
          lintegral_liminf_le hL_meas
  -- Step 3: Strict inequality `ofReal (∫_{Hpos} Rlim) < ∫⁻_{Hpos} Llim`.
  have hRlim_int : IntegrableOn Rlim Hpos (sphereMeasure n) := by
    have hmeas : AEStronglyMeasurable Rlim ((sphereMeasure n).restrict Hpos) :=
      ((continuous_const.mul (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const)).measurable.mul
        (((continuous_supportOnSphere N).comp rS.continuous).measurable.pow_const (p - 1))).aestronglyMeasurable
    refine (hb_int.const_mul ((-p) * (2 / t₀))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem hHpos_m] with u hu
    set b := supportOnSphere N (rS u)
    set c := ⟪u.1, ν.1⟫
    have hb_pos : 0 < b := (mul_pos (half_pos ht₀_pos) hu).trans_le (hb_ge u hu)
    have hc_le : c ≤ (2 / t₀) * b := by
      have h := hb_ge u hu
      rw [div_mul_eq_mul_div, le_div_iff₀ ht₀_pos]; linarith
    have hbp : b * b ^ (p - 1) = b ^ p := by
      conv_lhs => arg 1; rw [← Real.rpow_one b]
      rw [← Real.rpow_add hb_pos, add_sub_cancel]
    have hc_pos : 0 < c := hu
    dsimp only [Rlim]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by nlinarith) (Real.rpow_nonneg hb_pos.le _))]
    calc (-p) * c * b ^ (p - 1)
        ≤ (-p) * ((2 / t₀) * b) * b ^ (p - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le (by linarith))
            (Real.rpow_nonneg hb_pos.le _)
      _ = (-p) * (2 / t₀) * (b * b ^ (p - 1)) := by ring
      _ = (-p) * (2 / t₀) * b ^ p := by rw [hbp]
  have hstrict_lim : ENNReal.ofReal (∫ u in Hpos, Rlim u ∂(sphereMeasure n)) <
      ∫⁻ u in Hpos, Llim u ∂(sphereMeasure n) := by
    rw [ofReal_integral_eq_lintegral_ofReal hRlim_int (by
      filter_upwards [ae_restrict_mem hHpos_m] with u hu
      have hc_pos : 0 < ⟪u.1, ν.1⟫ := hu
      exact mul_nonneg (by nlinarith)
        (Real.rpow_nonneg ((mul_pos (half_pos ht₀_pos) hc_pos).trans_le (hb_ge u hu)).le _))]
    have hmeas_Rlim : Measurable (fun u : Sphere n => ENNReal.ofReal (Rlim u)) :=
      (((continuous_const.mul (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const)).measurable.mul
        (((continuous_supportOnSphere N).comp rS.continuous).measurable.pow_const (p - 1)))).ennreal_ofReal
    have hmeas_Llim : Measurable Llim :=
      ((continuous_const.mul (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const)).measurable.ennreal_ofReal).mul
        ((continuous_supportOnSphere N).measurable.ennreal_ofReal.pow_const (p - 1))
    have hfin_Rlim : ∫⁻ u in Hpos, ENNReal.ofReal (Rlim u) ∂(sphereMeasure n) ≠ ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hRlim_int (by
        filter_upwards [ae_restrict_mem hHpos_m] with u hu
        have hc_pos : 0 < ⟪u.1, ν.1⟫ := hu
        exact mul_nonneg (by nlinarith)
          (Real.rpow_nonneg ((mul_pos (half_pos ht₀_pos) hc_pos).trans_le (hb_ge u hu)).le _))]
      exact ENNReal.ofReal_ne_top
    have hRlim_le : ∀ u ∈ Hpos, ENNReal.ofReal (Rlim u) ≤ Llim u := by
      intro u hu
      set a := supportOnSphere N u
      set b := supportOnSphere N (rS u)
      set c := ⟪u.1, ν.1⟫
      have hc_pos : 0 < c := hu
      have hb_pos : 0 < b := (mul_pos (half_pos ht₀_pos) hc_pos).trans_le (hb_ge u hu)
      dsimp only [Rlim, Llim]
      change ENNReal.ofReal ((-p) * c * b ^ (p - 1)) ≤ ENNReal.ofReal ((-p) * c) * ENNReal.ofReal a ^ (p - 1)
      rw [ENNReal.ofReal_mul (by nlinarith), ← ENNReal.ofReal_rpow_of_pos hb_pos]
      exact mul_le_mul_of_nonneg_left
        (ENNReal.rpow_le_rpow_of_nonpos (ENNReal.ofReal_le_ofReal (hle u hu)) (by linarith)) zero_le
    have hRlim_lt_U : ∀ u ∈ U, ENNReal.ofReal (Rlim u) < Llim u := by
      intro u hu
      have hu_Hpos : u ∈ Hpos := hU_sub hu
      set a := supportOnSphere N u
      set b := supportOnSphere N (rS u)
      set c := ⟪u.1, ν.1⟫
      have hc_pos : 0 < c := hu_Hpos
      have hb_pos : 0 < b := (mul_pos (half_pos ht₀_pos) hc_pos).trans_le (hb_ge u hu_Hpos)
      have hpc_pos : 0 < (-p) * c := mul_pos (by linarith) hc_pos
      dsimp only [Rlim, Llim]
      change ENNReal.ofReal ((-p) * c * b ^ (p - 1)) < ENNReal.ofReal ((-p) * c) * ENNReal.ofReal a ^ (p - 1)
      rw [ENNReal.ofReal_mul hpc_pos.le, ← ENNReal.ofReal_rpow_of_pos hb_pos,
        mul_comm (ENNReal.ofReal ((-p) * c)), mul_comm (ENNReal.ofReal ((-p) * c))]
      refine ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr hpc_pos).ne' ENNReal.ofReal_ne_top ?_
      have hab : a < b := hU_lt u hu
      by_cases ha0 : a = 0
      · rw [ha0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith)]
        rw [ENNReal.ofReal_rpow_of_pos hb_pos]; exact ENNReal.ofReal_lt_top
      · have ha_pos : 0 < a :=
          lt_of_le_of_ne (by have := inner_le_supportFn h0N u.1; rwa [inner_zero_left] at this)
            (Ne.symm ha0)
        rw [ENNReal.ofReal_rpow_of_pos hb_pos, ENNReal.ofReal_rpow_of_pos ha_pos]
        exact (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos ha_pos _)).mpr
          (Real.rpow_lt_rpow_of_neg ha_pos hab (by linarith))
    let f1 : Sphere n → ℝ≥0∞ := Set.indicator Hpos (fun u => ENNReal.ofReal (Rlim u))
    let f2 : Sphere n → ℝ≥0∞ := Set.indicator Hpos Llim
    have hf1_eq : ∫⁻ u in Hpos, ENNReal.ofReal (Rlim u) ∂(sphereMeasure n) =
        ∫⁻ u, f1 u ∂(sphereMeasure n) := (lintegral_indicator hHpos_m _).symm
    have hf2_eq : ∫⁻ u in Hpos, Llim u ∂(sphereMeasure n) =
        ∫⁻ u, f2 u ∂(sphereMeasure n) := (lintegral_indicator hHpos_m _).symm
    rw [hf1_eq, hf2_eq]
    refine lintegral_lt_of_le_of_lt_on (hmeas_Rlim.indicator hHpos_m) (hmeas_Llim.indicator hHpos_m)
      (by rwa [← hf1_eq]) (fun u => ?_) hU_pos (fun u hu => ?_)
    · dsimp only [f1, f2]
      by_cases hu : u ∈ Hpos
      · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]; exact hRlim_le u hu
      · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu]
    · dsimp only [f1, f2]
      rw [Set.indicator_of_mem (hU_sub hu), Set.indicator_of_mem (hU_sub hu)]
      exact hRlim_lt_U u hu
  -- Step 4: Extract `k` with `ENNReal.ofReal (∫_{Hpos} Rfn k) < ∫⁻_{Hpos} Lfn k`,
  -- and deduce `negEnergy p 1 M (e - s k • ν) < negEnergy p 1 M e`!
  have hR_enn_lim : Tendsto (fun k => ENNReal.ofReal (∫ u in Hpos, Rfn k u ∂(sphereMeasure n)))
      atTop (𝓝 (ENNReal.ofReal (∫ u in Hpos, Rlim u ∂(sphereMeasure n)))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hR_lim
  obtain ⟨γ, hγ1, hγ2⟩ := exists_between (hstrict_lim.trans_le hFatou)
  have hev1 : ∀ᶠ k in atTop, ENNReal.ofReal (∫ u in Hpos, Rfn k u ∂(sphereMeasure n)) < γ :=
    (tendsto_order.mp hR_enn_lim).2 γ hγ1
  have hev2 : ∀ᶠ k in atTop, γ < ∫⁻ u in Hpos, Lfn k u ∂(sphereMeasure n) :=
    eventually_lt_of_lt_liminf hγ2
  obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
  have hstep_lt : ENNReal.ofReal (∫ u in Hpos, Rfn k u ∂(sphereMeasure n)) <
      ∫⁻ u in Hpos, Lfn k u ∂(sphereMeasure n) := hk1.trans hk2
  -- Multiply by `ENNReal.ofReal (s k)` and recombine the two half-spheres + equator!
  have hsk_pos : 0 < s k := hs_pos k
  have hsk_enn_ne0 : ENNReal.ofReal (s k) ≠ 0 := (ENNReal.ofReal_pos.mpr hsk_pos).ne'
  have hsk_enn_top : ENNReal.ofReal (s k) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmul_lt : ENNReal.ofReal (s k) * ENNReal.ofReal (∫ u in Hpos, Rfn k u ∂(sphereMeasure n)) <
      ENNReal.ofReal (s k) * ∫⁻ u in Hpos, Lfn k u ∂(sphereMeasure n) := by
    rw [mul_comm (ENNReal.ofReal (s k)), mul_comm (ENNReal.ofReal (s k))]
    exact ENNReal.mul_lt_mul_left hsk_enn_ne0 hsk_enn_top hstep_lt
  -- Evaluate LHS and RHS of `hmul_lt` as `lintegral`s of the actual energy differences on `Hpos`.
  have hR_int_k : IntegrableOn (Rfn k) Hpos (sphereMeasure n) :=
    (hb_int.const_mul (2 ^ (1 - p) * (-p) * (2 / t₀))).mono'
      ((((((continuous_supportOnSphere N).comp rS.continuous).sub
        (continuous_const.mul (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const))).measurable.pow_const p).sub
        (((continuous_supportOnSphere N).comp rS.continuous).measurable.pow_const p)).div_const (s k)
        |>.aestronglyMeasurable)
      (by
        filter_upwards [ae_restrict_mem hHpos_m] with u hu
        rw [Real.norm_eq_abs, abs_of_nonneg (hR_bound k u hu).1]; exact (hR_bound k u hu).2)
  have hlhs_eq : ENNReal.ofReal (s k) * ENNReal.ofReal (∫ u in Hpos, Rfn k u ∂(sphereMeasure n)) =
      ∫⁻ u in Hpos, ((ENNReal.ofReal (supportOnSphere N (rS u) - s k * ⟪u.1, ν.1⟫)) ^ p -
        (ENNReal.ofReal (supportOnSphere N (rS u))) ^ p) ∂(sphereMeasure n) := by
    have hRfn_m : Measurable (fun u : Sphere n => ENNReal.ofReal (Rfn k u)) :=
      (((((continuous_supportOnSphere N).comp rS.continuous).sub
        (continuous_const.mul (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const))).measurable.pow_const p).sub
        (((continuous_supportOnSphere N).comp rS.continuous).measurable.pow_const p)).div_const (s k) |>.ennreal_ofReal
    rw [ofReal_integral_eq_lintegral_ofReal hR_int_k
      (by filter_upwards [ae_restrict_mem hHpos_m] with u hu; exact (hR_bound k u hu).1),
      ← lintegral_const_mul _ hRfn_m]
    refine setLIntegral_congr_fun hHpos_m fun u hu => ?_
    set b := supportOnSphere N (rS u)
    set c := ⟪u.1, ν.1⟫
    have hb_pos : 0 < b := (mul_pos (half_pos ht₀_pos) hu).trans_le (hb_ge u hu)
    have hbm_pos : 0 < b - s k * c := (half_pos hb_pos).trans_le (hb_half k u hu)
    dsimp only [Rfn]
    rw [← ENNReal.ofReal_mul hsk_pos.le, mul_div_cancel₀ _ hsk_pos.ne',
      ENNReal.ofReal_sub _ (Real.rpow_nonneg hb_pos.le p),
      ENNReal.ofReal_rpow_of_pos hbm_pos, ENNReal.ofReal_rpow_of_pos hb_pos]
  have hrhs_eq : ENNReal.ofReal (s k) * ∫⁻ u in Hpos, Lfn k u ∂(sphereMeasure n) =
      ∫⁻ u in Hpos, ((ENNReal.ofReal (supportOnSphere N u)) ^ p -
        (ENNReal.ofReal (supportOnSphere N u + s k * ⟪u.1, ν.1⟫)) ^ p) ∂(sphereMeasure n) := by
    rw [← lintegral_const_mul _ (hL_meas k)]
    refine lintegral_congr fun u => ?_
    dsimp only [Lfn]
    rw [mul_comm, ENNReal.div_mul_cancel hsk_enn_ne0 hsk_enn_top]
  rw [hlhs_eq, hrhs_eq] at hmul_lt
  have hmeas_a_shift : Measurable (fun u : Sphere n =>
      (ENNReal.ofReal (supportOnSphere N u + s k * ⟪u.1, ν.1⟫)) ^ p) :=
    (((continuous_supportOnSphere N).add (continuous_const.mul
      (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const))).measurable.ennreal_ofReal).pow_const p
  have hmeas_b : Measurable (fun u : Sphere n => (ENNReal.ofReal (supportOnSphere N (rS u))) ^ p) :=
    (((continuous_supportOnSphere N).comp rS.continuous).measurable.ennreal_ofReal).pow_const p
  have hmeas_b_shift : Measurable (fun u : Sphere n =>
      (ENNReal.ofReal (supportOnSphere N (rS u) - s k * ⟪u.1, ν.1⟫)) ^ p) :=
    ((((continuous_supportOnSphere N).comp rS.continuous).sub (continuous_const.mul
      (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const))).measurable.ennreal_ofReal).pow_const p
  have ha_shift_fin : ∫⁻ u in Hpos,
      (ENNReal.ofReal (supportOnSphere N u + s k * ⟪u.1, ν.1⟫)) ^ p ∂(sphereMeasure n) < ⊤ := by
    refine lt_of_le_of_lt (setLIntegral_mono' hHpos_m fun u hu => ?_) ha_fin
    have hc_pos : 0 < ⟪u.1, ν.1⟫ := hu
    exact ENNReal.rpow_le_rpow_of_nonpos
      (ENNReal.ofReal_le_ofReal (by linarith [mul_pos hsk_pos hc_pos])) hp.le
  have hadd_fin : (∫⁻ u in Hpos, (ENNReal.ofReal (supportOnSphere N u + s k * ⟪u.1, ν.1⟫)) ^ p ∂(sphereMeasure n)) +
      (∫⁻ u in Hpos, (ENNReal.ofReal (supportOnSphere N (rS u))) ^ p ∂(sphereMeasure n)) +
      (∫⁻ u in Heq, (ENNReal.ofReal (supportOnSphere N u)) ^ p ∂(sphereMeasure n)) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ha_shift_fin.ne, hb_fin.ne⟩, hHeq_fin.ne⟩
  have hlt_total := ENNReal.add_lt_add_right hadd_fin hmul_lt
  have hsplit_sk := lintegral_split_reflection ν hmeas_a_shift
  have hHeq_same : ∫⁻ u in Heq, (ENNReal.ofReal (supportOnSphere N u + s k * ⟪u.1, ν.1⟫)) ^ p ∂(sphereMeasure n) =
      ∫⁻ u in Heq, (ENNReal.ofReal (supportOnSphere N u)) ^ p ∂(sphereMeasure n) := by
    refine setLIntegral_congr_fun
      (isClosed_eq (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const) continuous_const).measurableSet
      fun u hu => by
        change ⟪u.1, ν.1⟫ = 0 at hu; rw [hu, mul_zero, add_zero]
  have hHpos_lhs : ∫⁻ u in Hpos, ((ENNReal.ofReal (supportOnSphere N u + s k * ⟪u.1, ν.1⟫)) ^ p +
      (ENNReal.ofReal (supportOnSphere N (rS u) + s k * ⟪(rS u).1, ν.1⟫)) ^ p) ∂(sphereMeasure n) =
      (∫⁻ u in Hpos, ((ENNReal.ofReal (supportOnSphere N (rS u) - s k * ⟪u.1, ν.1⟫)) ^ p -
        (ENNReal.ofReal (supportOnSphere N (rS u))) ^ p) ∂(sphereMeasure n)) +
      (∫⁻ u in Hpos, (ENNReal.ofReal (supportOnSphere N u + s k * ⟪u.1, ν.1⟫)) ^ p ∂(sphereMeasure n)) +
      (∫⁻ u in Hpos, (ENNReal.ofReal (supportOnSphere N (rS u))) ^ p ∂(sphereMeasure n)) := by
    have hpt : ∀ u ∈ Hpos, (ENNReal.ofReal (supportOnSphere N (rS u) + s k * ⟪(rS u).1, ν.1⟫)) ^ p =
        ((ENNReal.ofReal (supportOnSphere N (rS u) - s k * ⟪u.1, ν.1⟫)) ^ p -
          (ENNReal.ofReal (supportOnSphere N (rS u))) ^ p) +
        (ENNReal.ofReal (supportOnSphere N (rS u))) ^ p := by
      intro u hu
      have hc_pos : 0 < ⟪u.1, ν.1⟫ := hu
      have hrefl : ⟪(rS u).1, ν.1⟫ = -⟪u.1, ν.1⟫ :=
        EuclideanGeometry.inner_orthReflection_self_left ν.1 u.1
      rw [hrefl, mul_neg, ← sub_eq_add_neg, tsub_add_cancel_of_le]
      exact ENNReal.rpow_le_rpow_of_nonpos
        (ENNReal.ofReal_le_ofReal (by linarith [mul_pos hsk_pos hc_pos])) hp.le
    have hmb : Measurable (fun u : Sphere n =>
        (ENNReal.ofReal (supportOnSphere N (rS u) - s k * ⟪u.1, ν.1⟫)) ^ p -
          (ENNReal.ofReal (supportOnSphere N (rS u))) ^ p) := hmeas_b_shift.sub hmeas_b
    rw [lintegral_add_left hmeas_a_shift, setLIntegral_congr_fun hHpos_m hpt, lintegral_add_left hmb]
    abel
  have hHpos_rhs : ∫⁻ u in Hpos, ((ENNReal.ofReal (supportOnSphere N u)) ^ p +
      (ENNReal.ofReal (supportOnSphere N (rS u))) ^ p) ∂(sphereMeasure n) =
      (∫⁻ u in Hpos, ((ENNReal.ofReal (supportOnSphere N u)) ^ p -
        (ENNReal.ofReal (supportOnSphere N u + s k * ⟪u.1, ν.1⟫)) ^ p) ∂(sphereMeasure n)) +
      (∫⁻ u in Hpos, (ENNReal.ofReal (supportOnSphere N u + s k * ⟪u.1, ν.1⟫)) ^ p ∂(sphereMeasure n)) +
      (∫⁻ u in Hpos, (ENNReal.ofReal (supportOnSphere N (rS u))) ^ p ∂(sphereMeasure n)) := by
    have hpt : ∀ u ∈ Hpos, (ENNReal.ofReal (supportOnSphere N u)) ^ p =
        ((ENNReal.ofReal (supportOnSphere N u)) ^ p -
          (ENNReal.ofReal (supportOnSphere N u + s k * ⟪u.1, ν.1⟫)) ^ p) +
        (ENNReal.ofReal (supportOnSphere N u + s k * ⟪u.1, ν.1⟫)) ^ p := by
      intro u hu
      have hc_pos : 0 < ⟪u.1, ν.1⟫ := hu
      rw [tsub_add_cancel_of_le]
      exact ENNReal.rpow_le_rpow_of_nonpos
        (ENNReal.ofReal_le_ofReal (by linarith [mul_pos hsk_pos hc_pos])) hp.le
    have hma : Measurable (fun u : Sphere n =>
        (ENNReal.ofReal (supportOnSphere N u)) ^ p -
          (ENNReal.ofReal (supportOnSphere N u + s k * ⟪u.1, ν.1⟫)) ^ p) := hmeas0.sub hmeas_a_shift
    rw [lintegral_add_left hmeas0, setLIntegral_congr_fun hHpos_m hpt, lintegral_add_left hma]
  -- Show `e - s k • ν.1 ∈ interior M`.
  have hx_int : e - s k • ν.1 ∈ interior (M : Set (E n)) := by
    have h1 := hinward (s k) ⟨hsk_pos, hs_lt k⟩
    have himg : (N : Set (E n)) = (Homeomorph.addRight (-e)) '' (M : Set (E n)) := by
      ext z; simp [N, Homeomorph.addRight, mem_translate, sub_neg_eq_add, add_comm]
    rw [himg, ← (Homeomorph.addRight (-e)).image_interior] at h1
    obtain ⟨z, hz, hze⟩ := h1
    have hzeq : z = e - s k • ν.1 := by
      change z + (-e) = -(s k • ν.1) at hze
      calc z = (z + (-e)) + e := by abel
        _ = -(s k • ν.1) + e := by rw [hze]
        _ = e - s k • ν.1 := by abel
    rwa [← hzeq]
  refine ⟨e - s k • ν.1, hx_int, ?_⟩
  rw [hE_eq (s k), hE0_eq, hsplit_sk, hsplit0, hHeq_same, hHpos_lhs, hHpos_rhs]
  simpa only [add_assoc] using hlt_total

/-- For `p = 0`, `φ ≡ 1`, and `D > 2 * M.circumradius`, a minimizer `e ∈ M` of `logEnergy D M`
with finite value cannot lie on `∂M`. -/
private lemma logEnergy_iso_not_min_at_boundary {n : ℕ} {D : ℝ}
    {M : ConvexBody (E n)} (hMint : (interior (M : Set (E n))).Nonempty)
    (hD : ∀ x ∈ M, ∀ u : Sphere n, supportOnSphere M u - ⟪x, u.1⟫ ≤ D)
    {e : E n} (he_mem : e ∈ M) (he_not : e ∉ interior (M : Set (E n)))
    (he_fin : logEnergy D M e < ⊤) :
    ∃ x ∈ interior (M : Set (E n)), logEnergy D M x < logEnergy D M e := by
  let N : ConvexBody (E n) := translate M (-e)
  have h0N : (0 : E n) ∈ N := by rw [mem_translate]; simpa using he_mem
  have h0_not : (0 : E n) ∉ interior (N : Set (E n)) := fun h0 => by
    have himg : (N : Set (E n)) = (Homeomorph.addRight (-e)) '' (M : Set (E n)) := by
      ext z; simp [N, Homeomorph.addRight, mem_translate, sub_neg_eq_add, add_comm]
    rw [himg, ← (Homeomorph.addRight (-e)).image_interior] at h0
    obtain ⟨z, hz, hze⟩ := h0
    have hzeq : z = e := by
      change z + (-e) = 0 at hze; exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hze)
    exact he_not (hzeq ▸ hz)
  have hNint : (interior (N : Set (E n))).Nonempty := by
    obtain ⟨q, hq⟩ := hMint
    refine ⟨q - e, ?_⟩
    have himg : (N : Set (E n)) = (Homeomorph.addRight (-e)) '' (M : Set (E n)) := by
      ext z; simp [N, Homeomorph.addRight, mem_translate, sub_neg_eq_add, add_comm]
    rw [himg, ← (Homeomorph.addRight (-e)).image_interior]
    exact ⟨q, hq, by simp [Homeomorph.addRight, sub_eq_add_neg]⟩
  obtain ⟨ν, t₀, ht₀_pos, hinward, hle, hb_ge, U, hU_open, hU_sub, hU_pos, hU_lt⟩ :=
    busemann_reflection_props h0N h0_not hNint
  let rS := sphereHomeomorphOfLinearIsometryEquiv (EuclideanGeometry.orthReflection ν.1)
  let Hpos : Set (Sphere n) := {u : Sphere n | 0 < ⟪u.1, ν.1⟫}
  let Heq : Set (Sphere n) := {u : Sphere n | ⟪u.1, ν.1⟫ = 0}
  have hHpos_m : MeasurableSet Hpos :=
    (isOpen_lt continuous_const (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const)).measurableSet
  have hDpos : 0 < D := by
    have h1 := hD e he_mem (rS ν)
    rw [supportOnSphere_sub_inner_eq_translate M e (rS ν)] at h1
    have hν_Hpos : ν ∈ Hpos := by
      change 0 < ⟪ν.1, ν.1⟫; rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp ν.2]; norm_num
    have h2 := hb_ge ν hν_Hpos
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp ν.2, one_pow, mul_one] at h2
    linarith [half_pos ht₀_pos]
  let logT : ℝ → ℝ≥0∞ := fun t => if t ≤ 0 then ⊤ else ENNReal.ofReal (Real.log (D / t))
  have hE_eq : ∀ s : ℝ, logEnergy D M (e - s • ν.1) =
      ∫⁻ u : Sphere n, logT (supportOnSphere N u + s * ⟪u.1, ν.1⟫) ∂(sphereMeasure n) := by
    intro s
    unfold logEnergy
    refine lintegral_congr fun u => ?_
    dsimp only [logT]
    have hsub : supportOnSphere M u - ⟪e - s • ν.1, u.1⟫ = supportOnSphere N u + s * ⟪u.1, ν.1⟫ := by
      rw [inner_sub_left, real_inner_smul_left, ← supportOnSphere_sub_inner_eq_translate M e u,
        real_inner_comm ν.1 u.1]; ring
    rw [hsub]
  have hE0_eq : logEnergy D M e = ∫⁻ u : Sphere n, logT (supportOnSphere N u) ∂(sphereMeasure n) := by
    simpa using hE_eq 0
  have hlogT_meas : ∀ g : Sphere n → ℝ, Continuous g → Measurable (fun u => logT (g u)) := fun g hg =>
    Measurable.ite (isClosed_le hg continuous_const).measurableSet measurable_const
      ((Real.measurable_log.comp (measurable_const.div hg.measurable)).ennreal_ofReal)
  have hmeas0 := hlogT_meas (supportOnSphere N) (continuous_supportOnSphere N)
  have hsplit0 := lintegral_split_reflection ν hmeas0
  rw [hE0_eq, hsplit0] at he_fin
  have ha_fin : ∫⁻ u in Hpos, logT (supportOnSphere N u) ∂(sphereMeasure n) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun _ => le_self_add) (lt_of_le_of_lt le_self_add he_fin)
  have hb_fin : ∫⁻ u in Hpos, logT (supportOnSphere N (rS u)) ∂(sphereMeasure n) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun _ => le_add_self) (lt_of_le_of_lt le_self_add he_fin)
  have hHeq_fin : ∫⁻ u in Heq, logT (supportOnSphere N u) ∂(sphereMeasure n) < ⊤ :=
    lt_of_le_of_lt le_add_self he_fin
  have ha_ae_pos : ∀ᵐ u ∂((sphereMeasure n).restrict Hpos), 0 < supportOnSphere N u := by
    filter_upwards [ae_lt_top hmeas0 ha_fin.ne] with u hu
    by_contra hle0; push Not at hle0
    dsimp only [logT] at hu; simp only [hle0, ↓reduceIte] at hu; exact lt_irrefl ⊤ hu
  let s : ℕ → ℝ := fun k => t₀ / (4 * ((k : ℝ) + 1))
  have hs_pos : ∀ k, 0 < s k := fun k => div_pos ht₀_pos (by positivity)
  have hs_le : ∀ k, s k ≤ t₀ / 4 := fun k =>
    div_le_div_of_nonneg_left ht₀_pos.le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hs_lt : ∀ k, s k < t₀ := fun k => (hs_le k).trans_lt (by linarith)
  have hs_lim : Tendsto s atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : s = fun k : ℕ => (t₀ / 4) * ((k : ℝ) + 1)⁻¹ := by funext k; simp [s, div_eq_mul_inv]; ring
    rw [h2]; simpa using h1.const_mul (t₀ / 4)
  have hb_half : ∀ k, ∀ u ∈ Hpos, supportOnSphere N (rS u) / 2 ≤ supportOnSphere N (rS u) - s k * ⟪u.1, ν.1⟫ :=
    fun k u hu => by
      have hc_pos : 0 < ⟪u.1, ν.1⟫ := hu
      linarith [mul_le_mul_of_nonneg_right (hs_le k) hc_pos.le, hb_ge u hu]
  -- Dominated convergence on Term 2 (`Rfn k u = log(b / (b - s_k c)) / s_k ≤ 4 / t₀`).
  let Rfn : ℕ → Sphere n → ℝ := fun k u =>
    Real.log (supportOnSphere N (rS u) / (supportOnSphere N (rS u) - s k * ⟪u.1, ν.1⟫)) / s k
  let Rlim : Sphere n → ℝ := fun u => ⟪u.1, ν.1⟫ / supportOnSphere N (rS u)
  have hR_bound : ∀ k, ∀ u ∈ Hpos, 0 ≤ Rfn k u ∧ Rfn k u ≤ 4 / t₀ := by
    intro k u hu
    set b := supportOnSphere N (rS u)
    set c := ⟪u.1, ν.1⟫
    have hc_pos : 0 < c := hu
    have hb_pos : 0 < b := (mul_pos (half_pos ht₀_pos) hc_pos).trans_le (hb_ge u hu)
    have hbm_pos : 0 < b - s k * c := (half_pos hb_pos).trans_le (hb_half k u hu)
    have hge1 : 1 ≤ b / (b - s k * c) := (one_le_div hbm_pos).mpr (by nlinarith [hs_pos k])
    refine ⟨div_nonneg (Real.log_nonneg hge1) (hs_pos k).le, ?_⟩
    -- `log(b / (b - s_k c)) = log(1 + s_k c / (b - s_k c)) ≤ s_k c / (b - s_k c) ≤ s_k c / (b / 2) ≤ (4 / t₀) s_k`!
    have hlog_le : Real.log (b / (b - s k * c)) ≤ (s k * c) / (b - s k * c) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hb_pos hbm_pos)
      have h2 : b / (b - s k * c) - 1 = (s k * c) / (b - s k * c) := by
        field_simp [hbm_pos.ne']; ring
      linarith
    have hstep1 : (s k * c) / (b - s k * c) / s k = c / (b - s k * c) := by
      field_simp [(hs_pos k).ne', hbm_pos.ne']
    have hstep2 : c / (b - s k * c) ≤ 4 / t₀ := by
      rw [div_le_div_iff₀ hbm_pos ht₀_pos]
      have h1 := hb_half k u hu
      have h2 := hb_ge u hu
      nlinarith
    calc Rfn k u ≤ (s k * c) / (b - s k * c) / s k :=
            div_le_div_of_nonneg_right hlog_le (hs_pos k).le
      _ = c / (b - s k * c) := hstep1
      _ ≤ 4 / t₀ := hstep2
  have hR_lim : Tendsto (fun k => ∫ u in Hpos, Rfn k u ∂(sphereMeasure n)) atTop
      (𝓝 (∫ u in Hpos, Rlim u ∂(sphereMeasure n))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 4 / t₀) ?_ (integrable_const _) ?_ ?_
    · intro k
      exact ((Real.measurable_log.comp (((continuous_supportOnSphere N).comp rS.continuous).measurable.div
        ((((continuous_supportOnSphere N).comp rS.continuous).sub
          (continuous_const.mul (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const))).measurable))).div_const
        (s k)).aestronglyMeasurable
    · intro k
      filter_upwards [ae_restrict_mem hHpos_m] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (hR_bound k u hu).1]; exact (hR_bound k u hu).2
    · filter_upwards [ae_restrict_mem hHpos_m] with u hu
      set b := supportOnSphere N (rS u)
      set c := ⟪u.1, ν.1⟫
      have hb_pos : 0 < b := (mul_pos (half_pos ht₀_pos) hu).trans_le (hb_ge u hu)
      have hlin : HasDerivAt (fun x : ℝ => b - x * c) (-c) 0 := by
        have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const c).const_sub b
        simpa only [id_eq, one_mul] using h1
      have hdg : HasDerivAt (fun x : ℝ => -Real.log (b - x * c)) (c / b) 0 := by
        refine (hlin.log (by simpa using hb_pos.ne')).neg.congr_deriv ?_; simp; ring
      have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hdg
      have hcomp := hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_lim
        (Eventually.of_forall fun k => (hs_pos k).ne'))
      refine hcomp.congr fun k => ?_
      have hbm_pos : 0 < b - s k * c := (half_pos hb_pos).trans_le (hb_half k u hu)
      change (s k)⁻¹ • (-Real.log (b - (0 + s k) * c) - -Real.log (b - 0 * c)) =
        Real.log (b / (b - s k * c)) / s k
      rw [Real.log_div hb_pos.ne' hbm_pos.ne']
      simp only [zero_add, zero_mul, sub_zero, smul_eq_mul, div_eq_inv_mul]; ring
  -- Fatou on Term 1 (`Lfn k u = (logT a - logT (a + s_k c)) / s_k`).
  let Lfn : ℕ → Sphere n → ℝ≥0∞ := fun k u =>
    (logT (supportOnSphere N u) - logT (supportOnSphere N u + s k * ⟪u.1, ν.1⟫)) / ENNReal.ofReal (s k)
  let Llim : Sphere n → ℝ≥0∞ := fun u =>
    ENNReal.ofReal ⟪u.1, ν.1⟫ / ENNReal.ofReal (supportOnSphere N u)
  have hL_meas : ∀ k, Measurable (Lfn k) := fun k =>
    (hmeas0.sub (hlogT_meas _ ((continuous_supportOnSphere N).add (continuous_const.mul
      (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const))))).div_const _
  have hL_lim_ae : ∀ᵐ u ∂((sphereMeasure n).restrict Hpos),
      Tendsto (fun k => Lfn k u) atTop (𝓝 (Llim u)) := by
    filter_upwards [ae_restrict_mem hHpos_m, ha_ae_pos] with u hu ha_pos
    set a := supportOnSphere N u
    set c := ⟪u.1, ν.1⟫
    have hlin : HasDerivAt (fun x : ℝ => a + x * c) c 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add a
      simpa only [id_eq, one_mul] using h1
    have hdg : HasDerivAt (fun x : ℝ => Real.log (a + x * c)) (c / a) 0 := by
      refine (hlin.log (by simpa using ha_pos.ne')).congr_deriv ?_; simp
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hdg
    have hcomp := hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_lim
      (Eventually.of_forall fun k => (hs_pos k).ne'))
    have henn := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hcomp
    have hLlim_eq : ENNReal.ofReal (c / a) = Llim u := by
      dsimp only [Llim]; exact ENNReal.ofReal_div_of_pos ha_pos
    rw [hLlim_eq] at henn
    refine henn.congr fun k => ?_
    have hc_pos : 0 < c := hu
    have hpos_ac : 0 < a + s k * c := by nlinarith [ha_pos, hs_pos k]
    have hx_mem : e - s k • ν.1 ∈ M := by
      have h1 : -(s k • ν.1) ∈ translate M (-e) := interior_subset (hinward (s k) ⟨hs_pos k, hs_lt k⟩)
      rw [mem_translate, sub_neg_eq_add] at h1
      simpa [sub_eq_add_neg, add_comm] using h1
    have hDa : a ≤ D := by
      have := hD e he_mem u; rwa [supportOnSphere_sub_inner_eq_translate M e u] at this
    have hDac : a + s k * c ≤ D := by
      have := hD (e - s k • ν.1) hx_mem u
      have hNe : a = supportOnSphere M u - ⟪e, u.1⟫ := (supportOnSphere_sub_inner_eq_translate M e u).symm
      have hsub : supportOnSphere M u - ⟪e - s k • ν.1, u.1⟫ = a + s k * c := by
        have hcomm : ⟪ν.1, u.1⟫ = c := (real_inner_comm ν.1 u.1).symm
        rw [inner_sub_left, real_inner_smul_left, hcomm, hNe]; ring
      linarith
    dsimp only [Function.comp_def, Lfn, logT]
    change ENNReal.ofReal ((s k)⁻¹ • (Real.log (a + (0 + s k) * c) - Real.log (a + 0 * c))) =
      ((if a ≤ 0 then ⊤ else ENNReal.ofReal (Real.log (D / a))) -
      (if a + s k * c ≤ 0 then ⊤ else ENNReal.ofReal (Real.log (D / (a + s k * c))))) / ENNReal.ofReal (s k)
    simp only [not_le.mpr ha_pos, not_le.mpr hpos_ac, ↓reduceIte]
    rw [← ENNReal.ofReal_sub _ (Real.log_nonneg ((one_le_div hpos_ac).mpr hDac)),
      ← ENNReal.ofReal_div_of_pos (hs_pos k)]
    congr 1
    rw [Real.log_div hDpos.ne' ha_pos.ne', Real.log_div hDpos.ne' hpos_ac.ne']
    simp only [zero_add, zero_mul, add_zero, smul_eq_mul, div_eq_inv_mul]; ring
  have hFatou : ∫⁻ u in Hpos, Llim u ∂(sphereMeasure n) ≤
      liminf (fun k => ∫⁻ u in Hpos, Lfn k u ∂(sphereMeasure n)) atTop := by
    calc ∫⁻ u in Hpos, Llim u ∂(sphereMeasure n)
        = ∫⁻ u in Hpos, liminf (fun k => Lfn k u) atTop ∂(sphereMeasure n) :=
          lintegral_congr_ae (hL_lim_ae.mono fun _ hu => hu.liminf_eq.symm)
      _ ≤ liminf (fun k => ∫⁻ u in Hpos, Lfn k u ∂(sphereMeasure n)) atTop :=
          lintegral_liminf_le hL_meas
  -- Strict inequality `ofReal (∫_{Hpos} Rlim) < ∫⁻_{Hpos} Llim`.
  have hRlim_int : IntegrableOn Rlim Hpos (sphereMeasure n) := by
    refine (integrable_const (2 / t₀)).mono'
      ((Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const).measurable.div
        ((continuous_supportOnSphere N).comp rS.continuous).measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hHpos_m] with u hu
    have hc_pos : 0 < ⟪u.1, ν.1⟫ := hu
    have hb_pos : 0 < supportOnSphere N (rS u) := (mul_pos (half_pos ht₀_pos) hc_pos).trans_le (hb_ge u hu)
    dsimp only [Rlim]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hc_pos.le hb_pos.le), div_le_div_iff₀ hb_pos ht₀_pos]
    linarith [hb_ge u hu]
  have hstrict_lim : ENNReal.ofReal (∫ u in Hpos, Rlim u ∂(sphereMeasure n)) <
      ∫⁻ u in Hpos, Llim u ∂(sphereMeasure n) := by
    rw [ofReal_integral_eq_lintegral_ofReal hRlim_int (by
      filter_upwards [ae_restrict_mem hHpos_m] with u hu
      exact div_nonneg hu.le ((mul_pos (half_pos ht₀_pos) hu).trans_le (hb_ge u hu)).le)]
    let f1 : Sphere n → ℝ≥0∞ := Set.indicator Hpos (fun u => ENNReal.ofReal (Rlim u))
    let f2 : Sphere n → ℝ≥0∞ := Set.indicator Hpos Llim
    have hf1_m : Measurable f1 :=
      (((Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const).measurable.div
        ((continuous_supportOnSphere N).comp rS.continuous).measurable).ennreal_ofReal).indicator hHpos_m
    have hf2_m : Measurable f2 :=
      (((Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const).measurable.ennreal_ofReal).div
        ((continuous_supportOnSphere N).measurable.ennreal_ofReal)).indicator hHpos_m
    have hf1_eq : ∫⁻ u in Hpos, ENNReal.ofReal (Rlim u) ∂(sphereMeasure n) =
        ∫⁻ u, f1 u ∂(sphereMeasure n) := (lintegral_indicator hHpos_m _).symm
    have hf2_eq : ∫⁻ u in Hpos, Llim u ∂(sphereMeasure n) =
        ∫⁻ u, f2 u ∂(sphereMeasure n) := (lintegral_indicator hHpos_m _).symm
    have hf1_fin : ∫⁻ u, f1 u ∂(sphereMeasure n) ≠ ⊤ := by
      rw [← hf1_eq, ← ofReal_integral_eq_lintegral_ofReal hRlim_int (by
        filter_upwards [ae_restrict_mem hHpos_m] with u hu
        exact div_nonneg hu.le ((mul_pos (half_pos ht₀_pos) hu).trans_le (hb_ge u hu)).le)]
      exact ENNReal.ofReal_ne_top
    rw [hf1_eq, hf2_eq]
    refine lintegral_lt_of_le_of_lt_on hf1_m hf2_m hf1_fin (fun u => ?_) hU_pos (fun u hu => ?_)
    · dsimp only [f1, f2]
      by_cases hu : u ∈ Hpos
      · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
        have hb_pos : 0 < supportOnSphere N (rS u) := (mul_pos (half_pos ht₀_pos) hu).trans_le (hb_ge u hu)
        dsimp only [Rlim, Llim]
        rw [ENNReal.ofReal_div_of_pos hb_pos]
        exact ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal (hle u hu)) _
      · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu]
    · dsimp only [f1, f2]
      have hu_Hpos : u ∈ Hpos := hU_sub hu
      have hc_pos : 0 < ⟪u.1, ν.1⟫ := hu_Hpos
      rw [Set.indicator_of_mem hu_Hpos, Set.indicator_of_mem hu_Hpos]
      have hb_pos : 0 < supportOnSphere N (rS u) := (mul_pos (half_pos ht₀_pos) hc_pos).trans_le (hb_ge u hu_Hpos)
      dsimp only [Rlim, Llim]
      rw [ENNReal.ofReal_div_of_pos hb_pos]
      by_cases ha0 : supportOnSphere N u = 0
      · rw [ha0, ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_pos.mpr hc_pos).ne']
        exact ENNReal.div_lt_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr hb_pos).ne'
      · have ha_pos : 0 < supportOnSphere N u :=
          lt_of_le_of_ne (by have := inner_le_supportFn h0N u.1; rwa [inner_zero_left] at this) (Ne.symm ha0)
        rw [← ENNReal.ofReal_div_of_pos hb_pos, ← ENNReal.ofReal_div_of_pos ha_pos]
        exact (ENNReal.ofReal_lt_ofReal_iff (div_pos hc_pos ha_pos)).mpr
          (div_lt_div_of_pos_left hc_pos ha_pos (hU_lt u hu))
  -- Extract `k` and recombine exactly as in the `p < 0` case!
  have hR_enn_lim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hR_lim
  obtain ⟨γ, hγ1, hγ2⟩ := exists_between (hstrict_lim.trans_le hFatou)
  obtain ⟨k, hk1, hk2⟩ := (((tendsto_order.mp hR_enn_lim).2 γ hγ1).and (eventually_lt_of_lt_liminf hγ2)).exists
  have hsk_pos : 0 < s k := hs_pos k
  have hmul_lt : ENNReal.ofReal (s k) * ENNReal.ofReal (∫ u in Hpos, Rfn k u ∂(sphereMeasure n)) <
      ENNReal.ofReal (s k) * ∫⁻ u in Hpos, Lfn k u ∂(sphereMeasure n) := by
    rw [mul_comm (ENNReal.ofReal (s k)), mul_comm (ENNReal.ofReal (s k))]
    exact ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr hsk_pos).ne' ENNReal.ofReal_ne_top (hk1.trans hk2)
  have hx_int : e - s k • ν.1 ∈ interior (M : Set (E n)) := by
    have h1 := hinward (s k) ⟨hsk_pos, hs_lt k⟩
    have himg : (N : Set (E n)) = (Homeomorph.addRight (-e)) '' (M : Set (E n)) := by
      ext z; simp [N, Homeomorph.addRight, mem_translate, sub_neg_eq_add, add_comm]
    rw [himg, ← (Homeomorph.addRight (-e)).image_interior] at h1
    obtain ⟨z, hz, hze⟩ := h1
    have hzeq : z = e - s k • ν.1 := by
      change z + (-e) = -(s k • ν.1) at hze
      calc z = (z + (-e)) + e := by abel
        _ = -(s k • ν.1) + e := by rw [hze]
        _ = e - s k • ν.1 := by abel
    rwa [← hzeq]
  have hR_int_k : IntegrableOn (Rfn k) Hpos (sphereMeasure n) :=
    (integrable_const (4 / t₀)).mono'
      ((Real.measurable_log.comp (((continuous_supportOnSphere N).comp rS.continuous).measurable.div
        ((((continuous_supportOnSphere N).comp rS.continuous).sub
          (continuous_const.mul (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const))).measurable))).div_const
        (s k)).aestronglyMeasurable
      (by
        filter_upwards [ae_restrict_mem hHpos_m] with u hu
        rw [Real.norm_eq_abs, abs_of_nonneg (hR_bound k u hu).1]; exact (hR_bound k u hu).2)
  have hlhs_eq : ENNReal.ofReal (s k) * ENNReal.ofReal (∫ u in Hpos, Rfn k u ∂(sphereMeasure n)) =
      ∫⁻ u in Hpos, (logT (supportOnSphere N (rS u) - s k * ⟪u.1, ν.1⟫) -
        logT (supportOnSphere N (rS u))) ∂(sphereMeasure n) := by
    have hRfn_m : Measurable (fun u : Sphere n => ENNReal.ofReal (Rfn k u)) :=
      (Real.measurable_log.comp (((continuous_supportOnSphere N).comp rS.continuous).measurable.div
        ((((continuous_supportOnSphere N).comp rS.continuous).sub
          (continuous_const.mul (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const))).measurable))).div_const
        (s k) |>.ennreal_ofReal
    rw [ofReal_integral_eq_lintegral_ofReal hR_int_k
      (by filter_upwards [ae_restrict_mem hHpos_m] with u hu; exact (hR_bound k u hu).1),
      ← lintegral_const_mul _ hRfn_m]
    refine setLIntegral_congr_fun hHpos_m fun u hu => ?_
    set b := supportOnSphere N (rS u)
    set c := ⟪u.1, ν.1⟫
    have hb_pos : 0 < b := (mul_pos (half_pos ht₀_pos) hu).trans_le (hb_ge u hu)
    have hbm_pos : 0 < b - s k * c := (half_pos hb_pos).trans_le (hb_half k u hu)
    have hDb : b ≤ D := by
      have := hD e he_mem (rS u); rwa [supportOnSphere_sub_inner_eq_translate M e (rS u)] at this
    dsimp only [Rfn, logT]
    change ENNReal.ofReal (s k) * ENNReal.ofReal (Real.log (b / (b - s k * c)) / s k) =
      (if b - s k * c ≤ 0 then ⊤ else ENNReal.ofReal (Real.log (D / (b - s k * c)))) -
      (if b ≤ 0 then ⊤ else ENNReal.ofReal (Real.log (D / b)))
    simp only [not_le.mpr hbm_pos, not_le.mpr hb_pos, ↓reduceIte]
    rw [← ENNReal.ofReal_mul hsk_pos.le, mul_div_cancel₀ _ hsk_pos.ne',
      ← ENNReal.ofReal_sub _ (Real.log_nonneg ((one_le_div hb_pos).mpr hDb))]
    congr 1
    rw [Real.log_div hb_pos.ne' hbm_pos.ne', Real.log_div hDpos.ne' hbm_pos.ne',
      Real.log_div hDpos.ne' hb_pos.ne']; ring
  have hrhs_eq : ENNReal.ofReal (s k) * ∫⁻ u in Hpos, Lfn k u ∂(sphereMeasure n) =
      ∫⁻ u in Hpos, (logT (supportOnSphere N u) -
        logT (supportOnSphere N u + s k * ⟪u.1, ν.1⟫)) ∂(sphereMeasure n) := by
    rw [← lintegral_const_mul _ (hL_meas k)]
    refine lintegral_congr fun u => ?_
    dsimp only [Lfn]
    rw [mul_comm, ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hsk_pos).ne' ENNReal.ofReal_ne_top]
  rw [hlhs_eq, hrhs_eq] at hmul_lt
  have hmeas_a_shift := hlogT_meas (fun u : Sphere n => supportOnSphere N u + s k * ⟪u.1, ν.1⟫)
    ((continuous_supportOnSphere N).add (continuous_const.mul
      (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const)))
  have hmeas_b := hlogT_meas (fun u : Sphere n => supportOnSphere N (rS u))
    ((continuous_supportOnSphere N).comp rS.continuous)
  have hmeas_b_shift := hlogT_meas (fun u : Sphere n => supportOnSphere N (rS u) - s k * ⟪u.1, ν.1⟫)
    (((continuous_supportOnSphere N).comp rS.continuous).sub
      (continuous_const.mul (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const)))
  have hlogT_anti : ∀ {x y : ℝ}, x ≤ y → logT y ≤ logT x := fun {x y} hxy => by
    dsimp only [logT]
    by_cases hx : x ≤ 0
    · simp only [hx, ↓reduceIte]; exact le_top
    · have hx_pos : 0 < x := lt_of_not_ge hx
      have hy_pos : 0 < y := hx_pos.trans_le hxy
      simp only [hx, not_le.mpr hy_pos, ↓reduceIte]
      exact ENNReal.ofReal_le_ofReal (Real.log_le_log (div_pos hDpos hy_pos)
        (div_le_div_of_nonneg_left hDpos.le hx_pos hxy))
  have ha_shift_fin : ∫⁻ u in Hpos, logT (supportOnSphere N u + s k * ⟪u.1, ν.1⟫) ∂(sphereMeasure n) < ⊤ :=
    lt_of_le_of_lt (setLIntegral_mono' hHpos_m fun u hu => by
      have hc_pos : 0 < ⟪u.1, ν.1⟫ := hu
      exact hlogT_anti (by linarith [mul_pos hsk_pos hc_pos])) ha_fin
  have hadd_fin : (∫⁻ u in Hpos, logT (supportOnSphere N u + s k * ⟪u.1, ν.1⟫) ∂(sphereMeasure n)) +
      (∫⁻ u in Hpos, logT (supportOnSphere N (rS u)) ∂(sphereMeasure n)) +
      (∫⁻ u in Heq, logT (supportOnSphere N u) ∂(sphereMeasure n)) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ha_shift_fin.ne, hb_fin.ne⟩, hHeq_fin.ne⟩
  have hlt_total := ENNReal.add_lt_add_right hadd_fin hmul_lt
  have hsplit_sk := lintegral_split_reflection ν hmeas_a_shift
  have hHeq_same : ∫⁻ u in Heq, logT (supportOnSphere N u + s k * ⟪u.1, ν.1⟫) ∂(sphereMeasure n) =
      ∫⁻ u in Heq, logT (supportOnSphere N u) ∂(sphereMeasure n) :=
    setLIntegral_congr_fun
      (isClosed_eq (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const) continuous_const).measurableSet
      fun u hu => by change ⟪u.1, ν.1⟫ = 0 at hu; rw [hu, mul_zero, add_zero]
  have hHpos_lhs : ∫⁻ u in Hpos, (logT (supportOnSphere N u + s k * ⟪u.1, ν.1⟫) +
      logT (supportOnSphere N (rS u) + s k * ⟪(rS u).1, ν.1⟫)) ∂(sphereMeasure n) =
      (∫⁻ u in Hpos, (logT (supportOnSphere N (rS u) - s k * ⟪u.1, ν.1⟫) -
        logT (supportOnSphere N (rS u))) ∂(sphereMeasure n)) +
      (∫⁻ u in Hpos, logT (supportOnSphere N u + s k * ⟪u.1, ν.1⟫) ∂(sphereMeasure n)) +
      (∫⁻ u in Hpos, logT (supportOnSphere N (rS u)) ∂(sphereMeasure n)) := by
    have hpt : ∀ u ∈ Hpos, logT (supportOnSphere N (rS u) + s k * ⟪(rS u).1, ν.1⟫) =
        (logT (supportOnSphere N (rS u) - s k * ⟪u.1, ν.1⟫) - logT (supportOnSphere N (rS u))) +
        logT (supportOnSphere N (rS u)) := fun u hu => by
      have hc_pos : 0 < ⟪u.1, ν.1⟫ := hu
      have hrefl : ⟪(rS u).1, ν.1⟫ = -⟪u.1, ν.1⟫ :=
        EuclideanGeometry.inner_orthReflection_self_left ν.1 u.1
      rw [hrefl, mul_neg, ← sub_eq_add_neg,
        tsub_add_cancel_of_le (hlogT_anti (by linarith [mul_pos hsk_pos hc_pos]))]
    have hmb : Measurable (fun u : Sphere n =>
        logT (supportOnSphere N (rS u) - s k * ⟪u.1, ν.1⟫) - logT (supportOnSphere N (rS u))) :=
      hmeas_b_shift.sub hmeas_b
    rw [lintegral_add_left hmeas_a_shift, setLIntegral_congr_fun hHpos_m hpt, lintegral_add_left hmb]
    abel
  have hHpos_rhs : ∫⁻ u in Hpos, (logT (supportOnSphere N u) +
      logT (supportOnSphere N (rS u))) ∂(sphereMeasure n) =
      (∫⁻ u in Hpos, (logT (supportOnSphere N u) -
        logT (supportOnSphere N u + s k * ⟪u.1, ν.1⟫)) ∂(sphereMeasure n)) +
      (∫⁻ u in Hpos, logT (supportOnSphere N u + s k * ⟪u.1, ν.1⟫) ∂(sphereMeasure n)) +
      (∫⁻ u in Hpos, logT (supportOnSphere N (rS u)) ∂(sphereMeasure n)) := by
    have hpt : ∀ u ∈ Hpos, logT (supportOnSphere N u) =
        (logT (supportOnSphere N u) - logT (supportOnSphere N u + s k * ⟪u.1, ν.1⟫)) +
        logT (supportOnSphere N u + s k * ⟪u.1, ν.1⟫) := fun u hu => by
      have hc_pos : 0 < ⟪u.1, ν.1⟫ := hu
      rw [tsub_add_cancel_of_le (hlogT_anti (by linarith [mul_pos hsk_pos hc_pos]))]
    have hma : Measurable (fun u : Sphere n =>
        logT (supportOnSphere N u) - logT (supportOnSphere N u + s k * ⟪u.1, ν.1⟫)) :=
      hmeas0.sub hmeas_a_shift
    rw [lintegral_add_left hmeas0, setLIntegral_congr_fun hHpos_m hpt, lintegral_add_left hma]
  refine ⟨e - s k • ν.1, hx_int, ?_⟩
  rw [hE_eq (s k), hE0_eq, hsplit_sk, hsplit0, hHeq_same, hHpos_lhs, hHpos_rhs]
  simpa only [add_assoc] using hlt_total

/-- For `0 < p < 1` and `φ ≡ 1`, a maximizer `e ∈ M` of `posEnergy p M` cannot lie on `∂M`. -/
private lemma posEnergy_iso_not_max_at_boundary {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {M : ConvexBody (E n)} (hMint : (interior (M : Set (E n))).Nonempty)
    {e : E n} (he_mem : e ∈ M) (he_not : e ∉ interior (M : Set (E n))) :
    ∃ x ∈ interior (M : Set (E n)), posEnergy p M e < posEnergy p M x := by
  let N : ConvexBody (E n) := translate M (-e)
  have h0N : (0 : E n) ∈ N := by rw [mem_translate]; simpa using he_mem
  have h0_not : (0 : E n) ∉ interior (N : Set (E n)) := fun h0 => by
    have himg : (N : Set (E n)) = (Homeomorph.addRight (-e)) '' (M : Set (E n)) := by
      ext z; simp [N, Homeomorph.addRight, mem_translate, sub_neg_eq_add, add_comm]
    rw [himg, ← (Homeomorph.addRight (-e)).image_interior] at h0
    obtain ⟨z, hz, hze⟩ := h0
    have hzeq : z = e := by
      change z + (-e) = 0 at hze; exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hze)
    exact he_not (hzeq ▸ hz)
  have hNint : (interior (N : Set (E n))).Nonempty := by
    obtain ⟨q, hq⟩ := hMint
    refine ⟨q - e, ?_⟩
    have himg : (N : Set (E n)) = (Homeomorph.addRight (-e)) '' (M : Set (E n)) := by
      ext z; simp [N, Homeomorph.addRight, mem_translate, sub_neg_eq_add, add_comm]
    rw [himg, ← (Homeomorph.addRight (-e)).image_interior]
    exact ⟨q, hq, by simp [Homeomorph.addRight, sub_eq_add_neg]⟩
  obtain ⟨ν, t₀, ht₀_pos, hinward, hle, hb_ge, U, hU_open, hU_sub, hU_pos, hU_lt⟩ :=
    busemann_reflection_props h0N h0_not hNint
  let rS := sphereHomeomorphOfLinearIsometryEquiv (EuclideanGeometry.orthReflection ν.1)
  let Hpos : Set (Sphere n) := {u : Sphere n | 0 < ⟪u.1, ν.1⟫}
  let Heq : Set (Sphere n) := {u : Sphere n | ⟪u.1, ν.1⟫ = 0}
  have hHpos_m : MeasurableSet Hpos :=
    (isOpen_lt continuous_const (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const)).measurableSet
  let D : ℝ := N.circumradius + 1
  have hD_pos : 0 < D := by linarith [N.circumradius_nonneg]
  have hb_le_D : ∀ u : Sphere n, supportOnSphere N u ≤ D := fun u => by
    have h1 : supportOnSphere N u ≤ N.circumradius := by
      rw [supportOnSphere, supportFn_le_iff]
      intro z hz
      calc ⟪z, u.1⟫ ≤ ‖z‖ * ‖u.1‖ := real_inner_le_norm z u.1
        _ = ‖z‖ := by rw [mem_sphere_zero_iff_norm.mp u.2, mul_one]
        _ ≤ N.circumradius := N.norm_le_circumradius hz
    dsimp [D]; linarith
  let s : ℕ → ℝ := fun k => t₀ / (4 * ((k : ℝ) + 1))
  have hs_pos : ∀ k, 0 < s k := fun k => div_pos ht₀_pos (by positivity)
  have hs_le : ∀ k, s k ≤ t₀ / 4 := fun k =>
    div_le_div_of_nonneg_left ht₀_pos.le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hs_lt : ∀ k, s k < t₀ := fun k => (hs_le k).trans_lt (by linarith)
  have hs_lim : Tendsto s atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : s = fun k : ℕ => (t₀ / 4) * ((k : ℝ) + 1)⁻¹ := by funext k; simp [s, div_eq_mul_inv]; ring
    rw [h2]; simpa using h1.const_mul (t₀ / 4)
  have hb_half : ∀ k, ∀ u ∈ Hpos, supportOnSphere N (rS u) / 2 ≤ supportOnSphere N (rS u) - s k * ⟪u.1, ν.1⟫ :=
    fun k u hu => by
      have hc_pos : 0 < ⟪u.1, ν.1⟫ := hu
      linarith [mul_le_mul_of_nonneg_right (hs_le k) hc_pos.le, hb_ge u hu]
  -- Dominated convergence on Term 2 (`Rfn k u = (b^p - (b - s_k c)^p) / s_k ≤ C`).
  let Rfn : ℕ → Sphere n → ℝ := fun k u =>
    ((supportOnSphere N (rS u)) ^ p - (supportOnSphere N (rS u) - s k * ⟪u.1, ν.1⟫) ^ p) / s k
  let Rlim : Sphere n → ℝ := fun u => p * ⟪u.1, ν.1⟫ * (supportOnSphere N (rS u)) ^ (p - 1)
  let C_dom : ℝ := 2 ^ (1 - p) * p * (2 / t₀) * D ^ p
  have hR_bound : ∀ k, ∀ u ∈ Hpos, 0 ≤ Rfn k u ∧ Rfn k u ≤ C_dom := by
    intro k u hu
    set b := supportOnSphere N (rS u)
    set c := ⟪u.1, ν.1⟫
    have hc_pos : 0 < c := hu
    have hb_pos : 0 < b := (mul_pos (half_pos ht₀_pos) hc_pos).trans_le (hb_ge u hu)
    have hbm_pos : 0 < b - s k * c := (half_pos hb_pos).trans_le (hb_half k u hu)
    have hnn : 0 ≤ Rfn k u := div_nonneg (sub_nonneg.mpr
      (Real.rpow_le_rpow hbm_pos.le (by nlinarith [hs_pos k]) hp0.le)) (hs_pos k).le
    have hdiff_g : ∀ t ∈ Set.Icc (0 : ℝ) (s k),
        HasDerivAt (fun x : ℝ => -(b - x * c) ^ p) (p * c * (b - t * c) ^ (p - 1)) t := by
      intro t ht
      have hbt : 0 < b - t * c := by linarith [mul_le_mul_of_nonneg_right ht.2 hc_pos.le]
      have hlin : HasDerivAt (fun x : ℝ => b - x * c) (-c) t := by
        have h1 := ((hasDerivAt_id t).mul_const c).const_sub b
        simpa only [id_eq, one_mul] using h1
      refine (hlin.rpow_const (Or.inl hbt.ne')).neg.congr_deriv ?_; ring
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => -(b - x * c) ^ p)
      (fun t => p * c * (b - t * c) ^ (p - 1)) (hs_pos k)
      (fun t ht => (hdiff_g t ht).continuousAt.continuousWithinAt)
      (fun t ht => hdiff_g t (Set.Ioo_subset_Icc_self ht))
    simp only [zero_mul, sub_zero, sub_neg_eq_add] at hξ_eq
    have hR_eq : Rfn k u = p * c * (b - ξ * c) ^ (p - 1) := by
      dsimp only [Rfn]
      calc (b ^ p - (b - s k * c) ^ p) / s k
          = (-(b - s k * c) ^ p + b ^ p) / s k := by ring
        _ = p * c * (b - ξ * c) ^ (p - 1) := hξ_eq.symm
    have hξ_ge : b / 2 ≤ b - ξ * c := by
      linarith [mul_le_mul_of_nonneg_right hξ_mem.2.le hc_pos.le, hb_half k u hu]
    have hpow_le : (b - ξ * c) ^ (p - 1) ≤ 2 ^ (1 - p) * b ^ (p - 1) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (half_pos hb_pos) hξ_ge (by linarith : p - 1 ≤ 0)
      have h2 : (b / 2) ^ (p - 1) = 2 ^ (1 - p) * b ^ (p - 1) := by
        rw [div_eq_mul_inv, Real.mul_rpow hb_pos.le (by norm_num), ← Real.rpow_neg_one (2 : ℝ),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
      linarith
    have hc_le : c ≤ (2 / t₀) * b := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ht₀_pos]; linarith [hb_ge u hu]
    have hbp : b * b ^ (p - 1) = b ^ p := by
      conv_lhs => arg 1; rw [← Real.rpow_one b]
      rw [← Real.rpow_add hb_pos, add_sub_cancel]
    refine ⟨hnn, ?_⟩
    rw [hR_eq]
    calc p * c * (b - ξ * c) ^ (p - 1)
        ≤ p * c * (2 ^ (1 - p) * b ^ (p - 1)) := mul_le_mul_of_nonneg_left hpow_le (mul_pos hp0 hc_pos).le
      _ = 2 ^ (1 - p) * p * (c * b ^ (p - 1)) := by ring
      _ ≤ 2 ^ (1 - p) * p * (((2 / t₀) * b) * b ^ (p - 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg hb_pos.le _))
            (by positivity)
      _ = 2 ^ (1 - p) * p * (2 / t₀) * (b * b ^ (p - 1)) := by ring
      _ = 2 ^ (1 - p) * p * (2 / t₀) * b ^ p := by rw [hbp]
      _ ≤ C_dom := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb_pos.le (hb_le_D (rS u)) hp0.le)
          (by positivity)
  have hR_lim : Tendsto (fun k => ∫ u in Hpos, Rfn k u ∂(sphereMeasure n)) atTop
      (𝓝 (∫ u in Hpos, Rlim u ∂(sphereMeasure n))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C_dom) ?_ (integrable_const _) ?_ ?_
    · intro k
      exact ((((continuous_supportOnSphere N).comp rS.continuous).measurable.pow_const p).sub
        ((((continuous_supportOnSphere N).comp rS.continuous).sub
          (continuous_const.mul (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const))).measurable.pow_const p)).div_const (s k)
        |>.aestronglyMeasurable
    · intro k
      filter_upwards [ae_restrict_mem hHpos_m] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (hR_bound k u hu).1]; exact (hR_bound k u hu).2
    · filter_upwards [ae_restrict_mem hHpos_m] with u hu
      set b := supportOnSphere N (rS u)
      set c := ⟪u.1, ν.1⟫
      have hb_pos : 0 < b := (mul_pos (half_pos ht₀_pos) hu).trans_le (hb_ge u hu)
      have hlin : HasDerivAt (fun x : ℝ => b - x * c) (-c) 0 := by
        have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const c).const_sub b
        simpa only [id_eq, one_mul] using h1
      have hdg : HasDerivAt (fun x : ℝ => -(b - x * c) ^ p) (Rlim u) 0 := by
        refine (hlin.rpow_const (Or.inl (by simpa using hb_pos.ne'))).neg.congr_deriv ?_
        dsimp [Rlim]; simp; ring
      have hcomp := (hasDerivAt_iff_tendsto_slope_zero.mp hdg).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_lim
          (Eventually.of_forall fun k => (hs_pos k).ne'))
      refine hcomp.congr fun k => ?_
      change (s k)⁻¹ • (-(b - (0 + s k) * c) ^ p - -(b - 0 * c) ^ p) = (b ^ p - (b - s k * c) ^ p) / s k
      simp only [zero_add, zero_mul, sub_zero, smul_eq_mul, div_eq_inv_mul]; ring
  -- Fatou on Term 1 (`Lfn k u = ENNReal.ofReal (((a + s_k c)^p - a^p) / s_k)`).
  let Lfn : ℕ → Sphere n → ℝ≥0∞ := fun k u =>
    ENNReal.ofReal (((supportOnSphere N u + s k * ⟪u.1, ν.1⟫) ^ p - (supportOnSphere N u) ^ p) / s k)
  let Llim : Sphere n → ℝ≥0∞ := fun u =>
    ENNReal.ofReal (p * ⟪u.1, ν.1⟫) * (ENNReal.ofReal (supportOnSphere N u)) ^ (p - 1)
  have hL_meas : ∀ k, Measurable (Lfn k) := fun k =>
    ((((((continuous_supportOnSphere N).add (continuous_const.mul
      (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const))).measurable.pow_const p).sub
      ((continuous_supportOnSphere N).measurable.pow_const p)).div_const (s k))).ennreal_ofReal
  have hL_lim_on : ∀ u ∈ Hpos, Tendsto (fun k => Lfn k u) atTop (𝓝 (Llim u)) := by
    intro u hu
    set a := supportOnSphere N u
    set c := ⟪u.1, ν.1⟫
    have hc_pos : 0 < c := hu
    have ha_nn : 0 ≤ a := by have := inner_le_supportFn h0N u.1; rwa [inner_zero_left] at this
    by_cases ha0 : a = 0
    · dsimp only [Lfn, Llim]
      change Tendsto (fun k => ENNReal.ofReal (((a + s k * c) ^ p - a ^ p) / s k)) atTop
        (𝓝 (ENNReal.ofReal (p * c) * ENNReal.ofReal a ^ (p - 1)))
      rw [ha0, Real.zero_rpow hp0.ne', ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith),
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mul_pos hp0 hc_pos)).ne']
      have heq : (fun k => ENNReal.ofReal (((0 + s k * c) ^ p - 0) / s k)) =
          fun k => ENNReal.ofReal (c ^ p) * (ENNReal.ofReal (s k)) ^ (p - 1) := by
        funext k
        rw [zero_add, sub_zero, Real.mul_rpow (hs_pos k).le hc_pos.le, mul_comm ((s k) ^ p),
          mul_div_assoc, ENNReal.ofReal_mul (Real.rpow_nonneg hc_pos.le p),
          ENNReal.ofReal_rpow_of_pos (hs_pos k)]
        congr 2
        rw [Real.rpow_sub (hs_pos k), Real.rpow_one]
      rw [heq]
      have h1 : Tendsto (fun k => (ENNReal.ofReal (s k)) ^ (p - 1)) atTop (𝓝 ⊤) := by
        have h0 := (ENNReal.continuous_rpow_const (y := p - 1)).continuousAt.tendsto.comp
          (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hs_lim)
        simpa [Function.comp_def, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith : p - 1 < 0)] using h0
      have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (c ^ p)) h1 (Or.inr ENNReal.ofReal_ne_top)
      rwa [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hc_pos p)).ne'] at h2
    · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
      have hlin : HasDerivAt (fun x : ℝ => a + x * c) c 0 := by
        have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add a
        simpa only [id_eq, one_mul] using h1
      have hdg : HasDerivAt (fun x : ℝ => (a + x * c) ^ p) (p * c * a ^ (p - 1)) 0 := by
        refine (hlin.rpow_const (Or.inl (by simpa using ha_pos.ne'))).congr_deriv ?_
        simp only [zero_mul, add_zero]; ring
      have hcomp := (hasDerivAt_iff_tendsto_slope_zero.mp hdg).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_lim
          (Eventually.of_forall fun k => (hs_pos k).ne'))
      have henn := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hcomp
      have hLlim_eq : ENNReal.ofReal (p * c * a ^ (p - 1)) = Llim u := by
        dsimp only [Llim]
        change ENNReal.ofReal (p * c * a ^ (p - 1)) = ENNReal.ofReal (p * c) * ENNReal.ofReal a ^ (p - 1)
        rw [ENNReal.ofReal_mul (mul_pos hp0 hc_pos).le, ENNReal.ofReal_rpow_of_pos ha_pos]
      rw [hLlim_eq] at henn
      refine henn.congr fun k => ?_
      change ENNReal.ofReal ((s k)⁻¹ • ((a + (0 + s k) * c) ^ p - (a + 0 * c) ^ p)) =
        ENNReal.ofReal (((a + s k * c) ^ p - a ^ p) / s k)
      congr 1
      simp only [zero_add, zero_mul, add_zero, smul_eq_mul, div_eq_inv_mul]
  have hFatou : ∫⁻ u in Hpos, Llim u ∂(sphereMeasure n) ≤
      liminf (fun k => ∫⁻ u in Hpos, Lfn k u ∂(sphereMeasure n)) atTop := by
    calc ∫⁻ u in Hpos, Llim u ∂(sphereMeasure n)
        = ∫⁻ u in Hpos, liminf (fun k => Lfn k u) atTop ∂(sphereMeasure n) :=
          setLIntegral_congr_fun hHpos_m fun u hu => (hL_lim_on u hu).liminf_eq.symm
      _ ≤ liminf (fun k => ∫⁻ u in Hpos, Lfn k u ∂(sphereMeasure n)) atTop :=
          lintegral_liminf_le hL_meas
  -- Strict inequality `ofReal (∫_{Hpos} Rlim) < ∫⁻_{Hpos} Llim`.
  have hRlim_int : IntegrableOn Rlim Hpos (sphereMeasure n) := by
    refine (integrable_const C_dom).mono'
      ((continuous_const.mul (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const)).measurable.mul
        (((continuous_supportOnSphere N).comp rS.continuous).measurable.pow_const (p - 1))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hHpos_m] with u hu
    have hc_pos : 0 < ⟪u.1, ν.1⟫ := hu
    set b := supportOnSphere N (rS u)
    have hb_pos : 0 < b := (mul_pos (half_pos ht₀_pos) hc_pos).trans_le (hb_ge u hu)
    have hc_le : ⟪u.1, ν.1⟫ ≤ (2 / t₀) * b := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ht₀_pos]; linarith [hb_ge u hu]
    have hbp : b * b ^ (p - 1) = b ^ p := by
      conv_lhs => arg 1; rw [← Real.rpow_one b]
      rw [← Real.rpow_add hb_pos, add_sub_cancel]
    have h2ge1 : (1 : ℝ) ≤ 2 ^ (1 - p) := Real.one_le_rpow (by norm_num) (by linarith)
    dsimp only [Rlim, C_dom]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_pos hp0 hc_pos).le (Real.rpow_nonneg hb_pos.le _))]
    calc p * ⟪u.1, ν.1⟫ * b ^ (p - 1)
        ≤ p * ((2 / t₀) * b) * b ^ (p - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le hp0.le) (by positivity)
      _ = 1 * p * (2 / t₀) * (b * b ^ (p - 1)) := by ring
      _ = 1 * p * (2 / t₀) * b ^ p := by rw [hbp]
      _ ≤ 2 ^ (1 - p) * p * (2 / t₀) * D ^ p := by
          gcongr
          exact hb_le_D (rS u)
  have hstrict_lim : ENNReal.ofReal (∫ u in Hpos, Rlim u ∂(sphereMeasure n)) <
      ∫⁻ u in Hpos, Llim u ∂(sphereMeasure n) := by
    rw [ofReal_integral_eq_lintegral_ofReal hRlim_int (by
      filter_upwards [ae_restrict_mem hHpos_m] with u hu
      have hc_pos : 0 < ⟪u.1, ν.1⟫ := hu
      have hb_pos : 0 < supportOnSphere N (rS u) := (mul_pos (half_pos ht₀_pos) hc_pos).trans_le (hb_ge u hu)
      dsimp only [Rlim]; exact mul_nonneg (mul_pos hp0 hc_pos).le (Real.rpow_nonneg hb_pos.le _))]
    let f1 : Sphere n → ℝ≥0∞ := Set.indicator Hpos (fun u => ENNReal.ofReal (Rlim u))
    let f2 : Sphere n → ℝ≥0∞ := Set.indicator Hpos Llim
    have hf1_m : Measurable f1 :=
      (((continuous_const.mul (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const)).measurable.mul
        (((continuous_supportOnSphere N).comp rS.continuous).measurable.pow_const (p - 1))).ennreal_ofReal).indicator hHpos_m
    have hf2_m : Measurable f2 :=
      (((continuous_const.mul (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const)).measurable.ennreal_ofReal).mul
        ((continuous_supportOnSphere N).measurable.ennreal_ofReal.pow_const (p - 1))).indicator hHpos_m
    have hf1_eq : ∫⁻ u in Hpos, ENNReal.ofReal (Rlim u) ∂(sphereMeasure n) =
        ∫⁻ u, f1 u ∂(sphereMeasure n) := (lintegral_indicator hHpos_m _).symm
    have hf2_eq : ∫⁻ u in Hpos, Llim u ∂(sphereMeasure n) =
        ∫⁻ u, f2 u ∂(sphereMeasure n) := (lintegral_indicator hHpos_m _).symm
    have hf1_fin : ∫⁻ u, f1 u ∂(sphereMeasure n) ≠ ⊤ := by
      rw [← hf1_eq, ← ofReal_integral_eq_lintegral_ofReal hRlim_int (by
        filter_upwards [ae_restrict_mem hHpos_m] with u hu
        have hc_pos : 0 < ⟪u.1, ν.1⟫ := hu
        have hb_pos : 0 < supportOnSphere N (rS u) := (mul_pos (half_pos ht₀_pos) hc_pos).trans_le (hb_ge u hu)
        dsimp only [Rlim]; exact mul_nonneg (mul_pos hp0 hc_pos).le (Real.rpow_nonneg hb_pos.le _))]
      exact ENNReal.ofReal_ne_top
    rw [hf1_eq, hf2_eq]
    refine lintegral_lt_of_le_of_lt_on hf1_m hf2_m hf1_fin (fun u => ?_) hU_pos (fun u hu => ?_)
    · dsimp only [f1, f2]
      by_cases hu : u ∈ Hpos
      · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
        have hc_pos : 0 < ⟪u.1, ν.1⟫ := hu
        have hb_pos : 0 < supportOnSphere N (rS u) := (mul_pos (half_pos ht₀_pos) hc_pos).trans_le (hb_ge u hu)
        dsimp only [Rlim, Llim]
        rw [ENNReal.ofReal_mul (mul_pos hp0 hc_pos).le, ← ENNReal.ofReal_rpow_of_pos hb_pos]
        exact mul_le_mul_of_nonneg_left
          (ENNReal.rpow_le_rpow_of_nonpos (ENNReal.ofReal_le_ofReal (hle u hu)) (by linarith)) zero_le
      · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu]
    · dsimp only [f1, f2]
      have hu_Hpos : u ∈ Hpos := hU_sub hu
      rw [Set.indicator_of_mem hu_Hpos, Set.indicator_of_mem hu_Hpos]
      have hc_pos : 0 < ⟪u.1, ν.1⟫ := hu_Hpos
      have hb_pos : 0 < supportOnSphere N (rS u) := (mul_pos (half_pos ht₀_pos) hc_pos).trans_le (hb_ge u hu_Hpos)
      dsimp only [Rlim, Llim]
      rw [ENNReal.ofReal_mul (mul_pos hp0 hc_pos).le, ← ENNReal.ofReal_rpow_of_pos hb_pos,
        mul_comm (ENNReal.ofReal (p * ⟪u.1, ν.1⟫)), mul_comm (ENNReal.ofReal (p * ⟪u.1, ν.1⟫))]
      refine ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr (mul_pos hp0 hc_pos)).ne'
        ENNReal.ofReal_ne_top ?_
      by_cases ha0 : supportOnSphere N u = 0
      · rw [ha0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith),
          ENNReal.ofReal_rpow_of_pos hb_pos]
        exact ENNReal.ofReal_lt_top
      · have ha_pos : 0 < supportOnSphere N u :=
          lt_of_le_of_ne (by have := inner_le_supportFn h0N u.1; rwa [inner_zero_left] at this) (Ne.symm ha0)
        rw [ENNReal.ofReal_rpow_of_pos hb_pos, ENNReal.ofReal_rpow_of_pos ha_pos]
        exact (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos ha_pos _)).mpr
          (Real.rpow_lt_rpow_of_neg ha_pos (hU_lt u hu) (by linarith))
  -- Extract `k` and conclude `posEnergy p M e < posEnergy p M (e - s k • ν)`.
  have hR_enn_lim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hR_lim
  obtain ⟨γ, hγ1, hγ2⟩ := exists_between (hstrict_lim.trans_le hFatou)
  obtain ⟨k, hk1, hk2⟩ := (((tendsto_order.mp hR_enn_lim).2 γ hγ1).and (eventually_lt_of_lt_liminf hγ2)).exists
  have hsk_pos : 0 < s k := hs_pos k
  have hx_int : e - s k • ν.1 ∈ interior (M : Set (E n)) := by
    have h1 := hinward (s k) ⟨hsk_pos, hs_lt k⟩
    have himg : (N : Set (E n)) = (Homeomorph.addRight (-e)) '' (M : Set (E n)) := by
      ext z; simp [N, Homeomorph.addRight, mem_translate, sub_neg_eq_add, add_comm]
    rw [himg, ← (Homeomorph.addRight (-e)).image_interior] at h1
    obtain ⟨z, hz, hze⟩ := h1
    have hzeq : z = e - s k • ν.1 := by
      change z + (-e) = -(s k • ν.1) at hze
      calc z = (z + (-e)) + e := by abel
        _ = -(s k • ν.1) + e := by rw [hze]
        _ = e - s k • ν.1 := by abel
    rwa [← hzeq]
  -- Convert `hk1.trans hk2` to a real integral inequality on `Hpos`.
  have hL_int_k : IntegrableOn (fun u => ((supportOnSphere N u + s k * ⟪u.1, ν.1⟫) ^ p -
      (supportOnSphere N u) ^ p) / s k) Hpos (sphereMeasure n) :=
    (integrable_of_continuous_sphere ((((continuous_supportOnSphere N).add
      (continuous_const.mul (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const))).rpow_const
        fun _ => Or.inr hp0.le).sub
      ((continuous_supportOnSphere N).rpow_const fun _ => Or.inr hp0.le) |>.div_const (s k))).integrableOn
  have hL_real_eq : ∫⁻ u in Hpos, Lfn k u ∂(sphereMeasure n) =
      ENNReal.ofReal (∫ u in Hpos, ((supportOnSphere N u + s k * ⟪u.1, ν.1⟫) ^ p -
        (supportOnSphere N u) ^ p) / s k ∂(sphereMeasure n)) :=
    (ofReal_integral_eq_lintegral_ofReal hL_int_k (by
      filter_upwards [ae_restrict_mem hHpos_m] with u hu
      have hc_pos : 0 < ⟪u.1, ν.1⟫ := hu
      have ha_nn : 0 ≤ supportOnSphere N u := by
        have := inner_le_supportFn h0N u.1; rwa [inner_zero_left] at this
      exact div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ha_nn
        (by linarith [mul_pos hsk_pos hc_pos]) hp0.le)) hsk_pos.le)).symm
  have hreal_lt : ∫ u in Hpos, Rfn k u ∂(sphereMeasure n) <
      ∫ u in Hpos, ((supportOnSphere N u + s k * ⟪u.1, ν.1⟫) ^ p -
        (supportOnSphere N u) ^ p) / s k ∂(sphereMeasure n) := by
    have h1 := hk1.trans hk2
    rw [hL_real_eq] at h1
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (integral_nonneg_of_ae (by
      filter_upwards [ae_restrict_mem hHpos_m] with u hu
      exact (hR_bound k u hu).1)) |>.mp h1
  -- Multiply by `s k > 0` and match with `posEnergy p M (e - s k • ν) - posEnergy p M e`!
  have hdiff_pos : 0 < ∫ u in Hpos,
      (((supportOnSphere N u + s k * ⟪u.1, ν.1⟫) ^ p +
        (supportOnSphere N (rS u) - s k * ⟪u.1, ν.1⟫) ^ p) -
       ((supportOnSphere N u) ^ p + (supportOnSphere N (rS u)) ^ p)) ∂(sphereMeasure n) := by
    have hR_int_k : IntegrableOn (Rfn k) Hpos (sphereMeasure n) :=
      (integrable_const C_dom).mono'
        (((((continuous_supportOnSphere N).comp rS.continuous).measurable.pow_const p).sub
          ((((continuous_supportOnSphere N).comp rS.continuous).sub
            (continuous_const.mul (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const))).measurable.pow_const p)).div_const (s k)).aestronglyMeasurable
        (by
          filter_upwards [ae_restrict_mem hHpos_m] with u hu
          rw [Real.norm_eq_abs, abs_of_nonneg (hR_bound k u hu).1]; exact (hR_bound k u hu).2)
    have hsub_pos : 0 < s k * ((∫ u in Hpos, ((supportOnSphere N u + s k * ⟪u.1, ν.1⟫) ^ p -
        (supportOnSphere N u) ^ p) / s k ∂(sphereMeasure n)) -
        (∫ u in Hpos, Rfn k u ∂(sphereMeasure n))) := mul_pos hsk_pos (sub_pos.mpr hreal_lt)
    rw [← integral_sub hL_int_k hR_int_k, ← integral_const_mul] at hsub_pos
    refine hsub_pos.trans_eq (integral_congr_ae (Eventually.of_forall fun u => ?_))
    dsimp only [Rfn]; field_simp [hsk_pos.ne']; ring
  -- Recombine via `integral_split_reflection`.
  have hint_e : Integrable (fun u : Sphere n => (supportOnSphere N u) ^ p) (sphereMeasure n) :=
    integrable_of_continuous_sphere ((continuous_supportOnSphere N).rpow_const fun _ => Or.inr hp0.le)
  have hint_sk : Integrable (fun u : Sphere n => (supportOnSphere N u + s k * ⟪u.1, ν.1⟫) ^ p)
      (sphereMeasure n) :=
    integrable_of_continuous_sphere (((continuous_supportOnSphere N).add
      (continuous_const.mul (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const))).rpow_const
        fun _ => Or.inr hp0.le)
  have hpos_e : posEnergy p M e = ∫ u : Sphere n, (supportOnSphere N u) ^ p ∂(sphereMeasure n) := by
    unfold posEnergy; refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only; rw [supportOnSphere_sub_inner_eq_translate M e u]
  have hpos_sk : posEnergy p M (e - s k • ν.1) =
      ∫ u : Sphere n, (supportOnSphere N u + s k * ⟪u.1, ν.1⟫) ^ p ∂(sphereMeasure n) := by
    unfold posEnergy; refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [inner_sub_left, real_inner_smul_left, ← supportOnSphere_sub_inner_eq_translate M e u,
      real_inner_comm ν.1 u.1]; ring_nf
  have hsplit_e := integral_split_reflection ν hint_e
  have hsplit_sk := integral_split_reflection ν hint_sk
  have hHeq_same : ∫ u in Heq, (supportOnSphere N u + s k * ⟪u.1, ν.1⟫) ^ p ∂(sphereMeasure n) =
      ∫ u in Heq, (supportOnSphere N u) ^ p ∂(sphereMeasure n) :=
    setIntegral_congr_fun
      (isClosed_eq (Continuous.inner (𝕜 := ℝ) continuous_subtypeVal continuous_const) continuous_const).measurableSet
      fun u hu => by change ⟪u.1, ν.1⟫ = 0 at hu; rw [hu, mul_zero, add_zero]
  have hHpos_sub :
      (∫ u in Hpos, ((supportOnSphere N u + s k * ⟪u.1, ν.1⟫) ^ p +
          (supportOnSphere N (rS u) + s k * ⟪(rS u).1, ν.1⟫) ^ p) ∂(sphereMeasure n)) -
      (∫ u in Hpos, ((supportOnSphere N u) ^ p + (supportOnSphere N (rS u)) ^ p) ∂(sphereMeasure n)) =
      ∫ u in Hpos, (((supportOnSphere N u + s k * ⟪u.1, ν.1⟫) ^ p +
          (supportOnSphere N (rS u) - s k * ⟪u.1, ν.1⟫) ^ p) -
        ((supportOnSphere N u) ^ p + (supportOnSphere N (rS u)) ^ p)) ∂(sphereMeasure n) := by
    have hmp := measurePreserving_sphere_of_linearIsometryEquiv (EuclideanGeometry.orthReflection ν.1)
    have hint_lhs : IntegrableOn (fun u => (supportOnSphere N u + s k * ⟪u.1, ν.1⟫) ^ p +
        (supportOnSphere N (rS u) + s k * ⟪(rS u).1, ν.1⟫) ^ p) Hpos (sphereMeasure n) :=
      hint_sk.integrableOn.add (hmp.integrable_comp_of_integrable hint_sk).integrableOn
    have hint_rhs : IntegrableOn (fun u => (supportOnSphere N u) ^ p +
        (supportOnSphere N (rS u)) ^ p) Hpos (sphereMeasure n) :=
      hint_e.integrableOn.add (hmp.integrable_comp_of_integrable hint_e).integrableOn
    rw [← integral_sub hint_lhs hint_rhs]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    have hrefl : ⟪(rS u).1, ν.1⟫ = -⟪u.1, ν.1⟫ :=
      EuclideanGeometry.inner_orthReflection_self_left ν.1 u.1
    rw [hrefl]; ring_nf
  refine ⟨e - s k • ν.1, hx_int, ?_⟩
  rw [hpos_e, hpos_sk, hsplit_e, hsplit_sk, hHeq_same]
  linarith

/-! ### Existence and continuity of isotropic entropy points (`-n ≤ p < 1`, `φ ≡ 1`) -/

/-- **[Ivaki2016, Lemma 3.1 (isotropic, `p < 0`)]**: for `2 ≤ n` and `p < 0`, every convex body
`M` with nonempty interior has a point `e ∈ interior M` minimizing `negEnergy p 1 M` on `M`
and satisfying `SatisfiesCentroidCond p 1 (translate M (-e))`. -/
theorem exists_entropyPoint_isotropic_neg {n : ℕ} (hn2 : 2 ≤ n) {p : ℝ} (hp : p < 0)
    {M : ConvexBody (E n)} (hMint : (interior (M : Set (E n))).Nonempty) :
    ∃ e ∈ interior (M : Set (E n)),
      (∀ x ∈ M, negEnergy p (PosContSphere.one n) M e ≤ negEnergy p (PosContSphere.one n) M x) ∧
      SatisfiesCentroidCond p (PosContSphere.one n) (translate M (-e)) := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  obtain ⟨q₀, hq₀⟩ := hMint
  let m : ℝ≥0∞ := ⨅ x : M, negEnergy p (PosContSphere.one n) M x.1
  have hm_lt_top : m < ⊤ :=
    (iInf_le (fun x : M => negEnergy p (PosContSphere.one n) M x.1) ⟨q₀, interior_subset hq₀⟩).trans_lt
      (negEnergy_lt_top (PosContSphere.one n) hq₀)
  have : Nonempty M := ⟨⟨q₀, interior_subset hq₀⟩⟩
  have hseq : ∀ k : ℕ, ∃ x ∈ M, negEnergy p (PosContSphere.one n) M x ≤ m + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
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
        funext k; rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
      rw [hcongr]
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    simpa only [add_zero] using tendsto_const_nhds.add hinv
  have he_min_val : negEnergy p (PosContSphere.one n) M e ≤ m := by
    calc negEnergy p (PosContSphere.one n) M e
        ≤ liminf (fun k => negEnergy p (PosContSphere.one n) M (x (ψ k))) atTop :=
          lsc_negEnergy (PosContSphere.one n) tendsto_const_nhds he_lim
      _ ≤ liminf (fun k => m + ((ψ k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop :=
          liminf_le_liminf (Eventually.of_forall fun k => hx_le (ψ k))
      _ = m := htop.liminf_eq
  have he_min : ∀ y ∈ M, negEnergy p (PosContSphere.one n) M e ≤ negEnergy p (PosContSphere.one n) M y :=
    fun y hy => he_min_val.trans (iInf_le (fun z : M => negEnergy p (PosContSphere.one n) M z.1) ⟨y, hy⟩)
  have he_int : e ∈ interior (M : Set (E n)) := by
    by_contra he_not
    obtain ⟨y, hy_int, hy_lt⟩ :=
      negEnergy_iso_not_min_at_boundary hp ⟨q₀, hq₀⟩ he_mem he_not (he_min_val.trans_lt hm_lt_top)
    exact hy_lt.not_ge (he_min y (interior_subset hy_int))
  have hcent : SatisfiesCentroidCond p (PosContSphere.one n) (translate M (-e)) := by
    refine satisfiesCentroidCond_of_isLocalExtremum_rpow hn0 hp.ne (PosContSphere.one n) he_int fun v => Or.inl ?_
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp he_int)
    let δ : ℝ := r / (‖v‖ + 1)
    rw [IsLocalMin, IsMinFilter]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hr_pos (by positivity) : 0 < δ)] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have het_int : e + t • v ∈ interior (M : Set (E n)) := by
      have hball : e + t • v ∈ Metric.ball e r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        have h1 : |t| * (‖v‖ + 1) < r := (lt_div_iff₀ (by positivity : 0 < ‖v‖ + 1)).mp ht
        have h2 : |t| * ‖v‖ ≤ |t| * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
        linarith
      exact interior_mono hr_sub (by rwa [Metric.isOpen_ball.interior_eq])
    have hle := he_min (e + t • v) (interior_subset het_int)
    rw [negEnergy_eq_ofReal_integral (PosContSphere.one n) he_int,
      negEnergy_eq_ofReal_integral (PosContSphere.one n) het_int] at hle
    have hnn : 0 ≤ ∫ u : Sphere n,
        (supportOnSphere M u - ⟪e + t • v, u.1⟫) ^ p / (PosContSphere.one n) u ∂(sphereMeasure n) :=
      integral_nonneg fun u => div_nonneg (Real.rpow_nonneg (supportOnSphere_sub_inner_pos het_int u).le p)
        ((PosContSphere.one n).nonneg u)
    simpa only [zero_smul, add_zero] using (ENNReal.ofReal_le_ofReal_iff hnn).mp hle
  exact ⟨e, he_int, he_min, hcent⟩

/-- **[Ivaki2016, Lemma 3.1 (isotropic, `p = 0`)]**: for `2 ≤ n` and any `D > 0` dominating
`h_M(u) - ⟪x, u⟫` on `M`, every convex body `M` with nonempty interior has `e ∈ interior M`
minimizing `logEnergy D M` on `M` and satisfying `SatisfiesCentroidCond 0 1 (translate M (-e))`. -/
theorem exists_entropyPoint_isotropic_zero {n : ℕ} (hn2 : 2 ≤ n)
    {M : ConvexBody (E n)} (hMint : (interior (M : Set (E n))).Nonempty)
    {D : ℝ} (hDpos : 0 < D)
    (hD : ∀ x ∈ M, ∀ u : Sphere n, supportOnSphere M u - ⟪x, u.1⟫ ≤ D) :
    ∃ e ∈ interior (M : Set (E n)),
      (∀ x ∈ M, logEnergy D M e ≤ logEnergy D M x) ∧
      SatisfiesCentroidCond 0 (PosContSphere.one n) (translate M (-e)) := by
  have _ := hn2
  obtain ⟨q₀, hq₀⟩ := hMint
  let m : ℝ≥0∞ := ⨅ x : M, logEnergy D M x.1
  have hm_lt_top : m < ⊤ :=
    (iInf_le (fun x : M => logEnergy D M x.1) ⟨q₀, interior_subset hq₀⟩).trans_lt
      (logEnergy_lt_top hq₀ (hD q₀ (interior_subset hq₀)))
  have : Nonempty M := ⟨⟨q₀, interior_subset hq₀⟩⟩
  have hseq : ∀ k : ℕ, ∃ x ∈ M, logEnergy D M x ≤ m + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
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
        funext k; rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
      rw [hcongr]
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    simpa only [add_zero] using tendsto_const_nhds.add hinv
  have he_min_val : logEnergy D M e ≤ m := by
    calc logEnergy D M e
        ≤ liminf (fun k => logEnergy D M (x (ψ k))) atTop :=
          lsc_logEnergy hDpos tendsto_const_nhds he_lim (fun k => hx_mem (ψ k))
            (fun k u => hD (x (ψ k)) (hx_mem (ψ k)) u)
      _ ≤ liminf (fun k => m + ((ψ k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop :=
          liminf_le_liminf (Eventually.of_forall fun k => hx_le (ψ k))
      _ = m := htop.liminf_eq
  have he_min : ∀ y ∈ M, logEnergy D M e ≤ logEnergy D M y :=
    fun y hy => he_min_val.trans (iInf_le (fun z : M => logEnergy D M z.1) ⟨y, hy⟩)
  have he_int : e ∈ interior (M : Set (E n)) := by
    by_contra he_not
    obtain ⟨y, hy_int, hy_lt⟩ :=
      logEnergy_iso_not_min_at_boundary ⟨q₀, hq₀⟩ hD he_mem he_not (he_min_val.trans_lt hm_lt_top)
    exact hy_lt.not_ge (he_min y (interior_subset hy_int))
  have hcent : SatisfiesCentroidCond 0 (PosContSphere.one n) (translate M (-e)) := by
    refine satisfiesCentroidCond_of_isLocalMin_log he_int fun v => ?_
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp he_int)
    let δ : ℝ := r / (‖v‖ + 1)
    rw [IsLocalMin, IsMinFilter]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hr_pos (by positivity) : 0 < δ)] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have het_int : e + t • v ∈ interior (M : Set (E n)) := by
      have hball : e + t • v ∈ Metric.ball e r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        have h1 : |t| * (‖v‖ + 1) < r := (lt_div_iff₀ (by positivity : 0 < ‖v‖ + 1)).mp ht
        have h2 : |t| * ‖v‖ ≤ |t| * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
        linarith
      exact interior_mono hr_sub (by rwa [Metric.isOpen_ball.interior_eq])
    have hle := he_min (e + t • v) (interior_subset het_int)
    rw [logEnergy_eq_ofReal_integral he_int (hD e (interior_subset he_int)),
      logEnergy_eq_ofReal_integral het_int (hD (e + t • v) (interior_subset het_int))] at hle
    have hnn : 0 ≤ ∫ u : Sphere n, Real.log (D / (supportOnSphere M u - ⟪e + t • v, u.1⟫)) ∂(sphereMeasure n) :=
      integral_nonneg fun u => Real.log_nonneg ((one_le_div (supportOnSphere_sub_inner_pos het_int u)).mpr
        (hD (e + t • v) (interior_subset het_int) u))
    have hreal := (ENNReal.ofReal_le_ofReal_iff hnn).mp hle
    have hsplit : ∀ y ∈ interior (M : Set (E n)),
        ∫ u : Sphere n, Real.log (D / (supportOnSphere M u - ⟪y, u.1⟫)) ∂(sphereMeasure n) =
        Real.log D * (sphereMeasure n).real Set.univ +
          ∫ u : Sphere n, -Real.log (supportOnSphere M u - ⟪y, u.1⟫) ∂(sphereMeasure n) := by
      intro y hy
      have h1 : Integrable (fun u : Sphere n => -Real.log (supportOnSphere M u - ⟪y, u.1⟫)) (sphereMeasure n) :=
        integrable_of_continuous_sphere (Real.continuousOn_log.comp_continuous
          ((continuous_supportOnSphere M).sub (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal))
          fun u => (supportOnSphere_sub_inner_pos hy u).ne').neg
      have hcongr : (fun u : Sphere n => Real.log (D / (supportOnSphere M u - ⟪y, u.1⟫))) =
          fun u => Real.log D + (-Real.log (supportOnSphere M u - ⟪y, u.1⟫)) := by
        funext u; rw [Real.log_div hDpos.ne' (supportOnSphere_sub_inner_pos hy u).ne']; ring
      rw [hcongr, integral_add (integrable_const _) h1, integral_const, smul_eq_mul, mul_comm]
    rw [hsplit e he_int, hsplit (e + t • v) het_int] at hreal
    simp only [zero_smul, add_zero]
    linarith
  exact ⟨e, he_int, he_min, hcent⟩

/-- **[Ivaki2016, Lemma 3.1 (isotropic, `0 < p < 1`)]**: for `2 ≤ n` and `0 < p < 1`, every
convex body `M` with nonempty interior has `e ∈ interior M` maximizing `posEnergy p M` on `M`
and satisfying `SatisfiesCentroidCond p 1 (translate M (-e))`. -/
theorem exists_entropyPoint_isotropic_pos {n : ℕ} (hn2 : 2 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {M : ConvexBody (E n)} (hMint : (interior (M : Set (E n))).Nonempty) :
    ∃ e ∈ interior (M : Set (E n)),
      (∀ x ∈ M, posEnergy p M x ≤ posEnergy p M e) ∧
      SatisfiesCentroidCond p (PosContSphere.one n) (translate M (-e)) := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hcont : ContinuousOn (posEnergy p M) (M : Set (E n)) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
    intro x q hlim
    let C : ℝ := (2 * M.circumradius + 1) ^ p
    refine tendsto_integral_of_dominated_convergence (fun _ => C) ?_ (integrable_const C) ?_ ?_
    · intro k
      exact (((continuous_supportOnSphere M).sub
        (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal)).rpow_const
          fun _ => Or.inr hp0.le).aestronglyMeasurable
    · intro k
      refine Eventually.of_forall fun u => ?_
      have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      have hnn : 0 ≤ supportOnSphere M u - ⟪(x k).1, u.1⟫ :=
        supportOnSphere_sub_inner_nonneg (x k).2 u
      have hM : supportOnSphere M u ≤ M.circumradius := by
        rw [supportOnSphere, supportFn_le_iff]
        intro z hz
        calc ⟪z, u.1⟫ ≤ ‖z‖ * ‖u.1‖ := real_inner_le_norm z u.1
          _ = ‖z‖ := by rw [hu1, mul_one]
          _ ≤ M.circumradius := M.norm_le_circumradius hz
      have hx : |⟪(x k).1, u.1⟫| ≤ M.circumradius := by
        calc |⟪(x k).1, u.1⟫| ≤ ‖(x k).1‖ * ‖u.1‖ := abs_real_inner_le_norm _ _
          _ = ‖(x k).1‖ := by rw [hu1, mul_one]
          _ ≤ M.circumradius := M.norm_le_circumradius (x k).2
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnn p)]
      exact Real.rpow_le_rpow hnn (by linarith [(abs_le.mp hx).1]) hp0.le
    · refine Eventually.of_forall fun u => ?_
      have hsub : Tendsto (fun k => supportOnSphere M u - ⟪(x k).1, u.1⟫) atTop
          (𝓝 (supportOnSphere M u - ⟪q.1, u.1⟫)) :=
        tendsto_const_nhds.sub
          (((Continuous.inner (𝕜 := ℝ) continuous_id continuous_const).tendsto q.1).comp
            (continuous_subtypeVal.continuousAt.tendsto.comp hlim))
      exact (Real.continuous_rpow_const hp0.le).continuousAt.tendsto.comp hsub
  obtain ⟨e, he_mem, he_max⟩ := M.isCompact.exists_isMaxOn M.nonempty hcont
  have he_int : e ∈ interior (M : Set (E n)) := by
    by_contra he_not
    obtain ⟨y, hy_int, hy_gt⟩ := posEnergy_iso_not_max_at_boundary hp0 hp1 hMint he_mem he_not
    exact hy_gt.not_ge (he_max (interior_subset hy_int))
  have hcent : SatisfiesCentroidCond p (PosContSphere.one n) (translate M (-e)) := by
    refine satisfiesCentroidCond_of_isLocalExtremum_rpow hn0 hp0.ne' (PosContSphere.one n) he_int fun v => Or.inr ?_
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp he_int)
    let δ : ℝ := r / (‖v‖ + 1)
    rw [IsLocalMax, IsMaxFilter]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hr_pos (by positivity) : 0 < δ)] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have het_mem : e + t • v ∈ M := by
      apply hr_sub
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have h1 : |t| * (‖v‖ + 1) < r := (lt_div_iff₀ (by positivity : 0 < ‖v‖ + 1)).mp ht
      have h2 : |t| * ‖v‖ ≤ |t| * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
      linarith
    have hle : posEnergy p M (e + t • v) ≤ posEnergy p M e := he_max het_mem
    change (∫ u : Sphere n, (supportOnSphere M u - ⟪e + t • v, u.1⟫) ^ p / (PosContSphere.one n) u ∂(sphereMeasure n)) ≤
      (∫ u : Sphere n, (supportOnSphere M u - ⟪e + (0 : ℝ) • v, u.1⟫) ^ p / (PosContSphere.one n) u ∂(sphereMeasure n))
    simpa only [posEnergy, PosContSphere.one_apply, div_one, zero_smul, add_zero] using hle
  exact ⟨e, he_int, he_max, hcent⟩

/-- **[Ivaki2016, Lemma 3.1 (isotropic)]**: unified existence of `e ∈ interior M` satisfying
`SatisfiesCentroidCond p (PosContSphere.one n) (translate M (-e))` for all `2 ≤ n` and `p < 1`. -/
theorem exists_entropyPoint_isotropic {n : ℕ} (hn2 : 2 ≤ n) {p : ℝ} (hp : p < 1)
    {M : ConvexBody (E n)} (hMint : (interior (M : Set (E n))).Nonempty) :
    ∃ e ∈ interior (M : Set (E n)),
      SatisfiesCentroidCond p (PosContSphere.one n) (translate M (-e)) := by
  rcases lt_trichotomy p 0 with hp_neg | rfl | hp_pos
  · obtain ⟨e, he, _, hc⟩ := exists_entropyPoint_isotropic_neg hn2 hp_neg hMint
    exact ⟨e, he, hc⟩
  · let D : ℝ := 2 * M.circumradius + 1
    have hDpos : 0 < D := by linarith [M.circumradius_nonneg]
    have hD : ∀ x ∈ M, ∀ u : Sphere n, supportOnSphere M u - ⟪x, u.1⟫ ≤ D := fun x hx u => by
      have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      have h1 : supportOnSphere M u ≤ M.circumradius := by
        rw [supportOnSphere, supportFn_le_iff]
        intro z hz
        calc ⟪z, u.1⟫ ≤ ‖z‖ * ‖u.1‖ := real_inner_le_norm z u.1
          _ = ‖z‖ := by rw [hu1, mul_one]
          _ ≤ M.circumradius := M.norm_le_circumradius hz
      have h2 : |⟪x, u.1⟫| ≤ M.circumradius := by
        calc |⟪x, u.1⟫| ≤ ‖x‖ * ‖u.1‖ := abs_real_inner_le_norm x u.1
          _ = ‖x‖ := by rw [hu1, mul_one]
          _ ≤ M.circumradius := M.norm_le_circumradius hx
      linarith [(abs_le.mp h2).1]
    obtain ⟨e, he, _, hc⟩ := exists_entropyPoint_isotropic_zero hn2 hMint hDpos hD
    exact ⟨e, he, hc⟩
  · obtain ⟨e, he, _, hc⟩ := exists_entropyPoint_isotropic_pos hn2 hp_pos hp hMint
    exact ⟨e, he, hc⟩

/-- **[Ivaki2016, Theorem 7.1 (isotropic)]**: Hausdorff continuity of the isotropic entropy point
for all `2 ≤ n` and `p < 1`. -/
theorem tendsto_entropyPoint_isotropic {n : ℕ} (hn2 : 2 ≤ n) {p : ℝ} (hp : p < 1)
    {M : ℕ → ConvexBody (E n)} {L : ConvexBody (E n)}
    (hLint : (interior (L : Set (E n))).Nonempty)
    (hlim : Tendsto M atTop (𝓝 L))
    {e : ℕ → E n} (he_int : ∀ k, e k ∈ interior (M k : Set (E n)))
    (he_cent : ∀ k, SatisfiesCentroidCond p (PosContSphere.one n) (translate (M k) (-e k)))
    {eL : E n} (heL_int : eL ∈ interior (L : Set (E n)))
    (heL_cent : SatisfiesCentroidCond p (PosContSphere.one n) (translate L (-eL))) :
    Tendsto e atTop (𝓝 eL) := by
  rcases lt_trichotomy p 0 with hp_neg | rfl | hp_pos
  · exact tendsto_entropyPoint_neg_of_exists hn2 hp_neg (PosContSphere.one n)
      (fun _ hK => exists_entropyPoint_isotropic_neg hn2 hp_neg hK)
      hLint hlim he_int he_cent heL_int heL_cent
  · -- Case `p = 0`: uniform `D = 2 * (R + 1) + 1`, Fatou + `logEnergy_midpoint_lt`.
    obtain ⟨R, hR_pos, hR_L⟩ := L.isBounded.exists_pos_norm_le
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim) 1 zero_lt_one
    have hM_bdd : ∀ k, ∀ y ∈ M (k + N₀), ‖y‖ ≤ R + 1 := by
      intro k y hy
      obtain ⟨z, hzL, hdz⟩ := exists_dist_lt_of_hausdorffDist_lt hy
        (hN₀ (k + N₀) (Nat.le_add_left N₀ k))
        (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
          (M (k + N₀)).nonempty L.nonempty (M (k + N₀)).isBounded L.isBounded)
      calc ‖y‖ ≤ ‖z‖ + ‖y - z‖ := by simpa using norm_add_le z (y - z)
        _ ≤ R + 1 := add_le_add (hR_L z hzL) (by rw [← dist_eq_norm]; exact hdz.le)
    let D : ℝ := 2 * (R + 1) + 1
    have hDpos : 0 < D := by linarith
    have hD_M : ∀ k, ∀ y ∈ M (k + N₀), ∀ u : Sphere n,
        supportOnSphere (M (k + N₀)) u - ⟪y, u.1⟫ ≤ D := by
      intro k y hy u
      have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      have h1 : supportOnSphere (M (k + N₀)) u ≤ R + 1 := by
        rw [supportOnSphere, supportFn_le_iff]
        intro z hz
        calc ⟪z, u.1⟫ ≤ ‖z‖ * ‖u.1‖ := real_inner_le_norm z u.1
          _ ≤ R + 1 := by rw [hu1, mul_one]; exact hM_bdd k z hz
      have h2 : |⟪y, u.1⟫| ≤ R + 1 := by
        calc |⟪y, u.1⟫| ≤ ‖y‖ * ‖u.1‖ := abs_real_inner_le_norm y u.1
          _ ≤ R + 1 := by rw [hu1, mul_one]; exact hM_bdd k y hy
      linarith [(abs_le.mp h2).1]
    have hD_L : ∀ y ∈ L, ∀ u : Sphere n, supportOnSphere L u - ⟪y, u.1⟫ ≤ D := by
      intro y hy u
      have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      have h1 : supportOnSphere L u ≤ R := by
        rw [supportOnSphere, supportFn_le_iff]
        intro z hz; exact (real_inner_le_norm z u.1).trans (by rw [hu1, mul_one]; exact hR_L z hz)
      have h2 : |⟪y, u.1⟫| ≤ R := (abs_real_inner_le_norm y u.1).trans (by rw [hu1, mul_one]; exact hR_L y hy)
      linarith [(abs_le.mp h2).1]
    have he_min : ∀ k, ∀ y ∈ M (k + N₀), logEnergy D (M (k + N₀)) (e (k + N₀)) ≤ logEnergy D (M (k + N₀)) y := by
      intro k
      obtain ⟨e', he'_int, he'_min, he'_cent⟩ :=
        exists_entropyPoint_isotropic_zero hn2 ⟨e (k + N₀), he_int (k + N₀)⟩ hDpos (hD_M k)
      have heq : e (k + N₀) = e' := by
        have htr : translate (translate (M (k + N₀)) (-e (k + N₀))) (e (k + N₀) - e') =
            translate (M (k + N₀)) (-e') := by rw [translate_translate]; congr 1; abel
        exact sub_eq_zero.mp (unique_translation_integral_zero (by norm_num : (0 : ℝ) ≠ 1)
          (PosContSphere.one n).continuous (PosContSphere.one n).pos
          (hasOriginInInterior_translate_neg (he_int (k + N₀)))
          (htr ▸ hasOriginInInterior_translate_neg he'_int) (he_cent (k + N₀)) (htr ▸ he'_cent))
      rw [heq]; exact he'_min
    have heL_min : ∀ y ∈ L, logEnergy D L eL ≤ logEnergy D L y := by
      obtain ⟨e', he'_int, he'_min, he'_cent⟩ :=
        exists_entropyPoint_isotropic_zero hn2 hLint hDpos hD_L
      have heq : eL = e' := by
        have htr : translate (translate L (-eL)) (eL - e') = translate L (-e') := by
          rw [translate_translate]; congr 1; abel
        exact sub_eq_zero.mp (unique_translation_integral_zero (by norm_num : (0 : ℝ) ≠ 1)
          (PosContSphere.one n).continuous (PosContSphere.one n).pos
          (hasOriginInInterior_translate_neg heL_int)
          (htr ▸ hasOriginInInterior_translate_neg he'_int) heL_cent (htr ▸ he'_cent))
      rw [heq]; exact he'_min
    suffices hshift : Tendsto (fun k => e (k + N₀)) atTop (𝓝 eL) by
      exact (tendsto_add_atTop_iff_nat N₀).mp hshift
    refine tendsto_of_subseq_tendsto_eq fun σ hσ_mono => ?_
    obtain ⟨q, _, τ, hτ_mono, hq_lim⟩ :=
      (isCompact_closedBall (0 : E n) (R + 1)).tendsto_subseq
        (fun k => Metric.mem_closedBall.mpr (by
          rw [dist_zero_right]; exact hM_bdd (σ k) (e (σ k + N₀)) (interior_subset (he_int (σ k + N₀)))))
    let ρ : ℕ → ℕ := fun j => σ (τ j) + N₀
    have hρ_mono : StrictMono ρ := fun a b hab => Nat.add_lt_add_right (hσ_mono (hτ_mono hab)) N₀
    have hM_sub : Tendsto (fun j => M (ρ j)) atTop (𝓝 L) := hlim.comp hρ_mono.tendsto_atTop
    have hq_L : q ∈ L := by
      rw [← SetLike.mem_coe, ← L.isClosed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hq_lim (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hM_sub (ε / 2) (half_pos hε)
      let j := max N₁ N₂
      obtain ⟨y, hyL, hdy⟩ := exists_dist_lt_of_hausdorffDist_lt
        (interior_subset (he_int (ρ j))) (hN₂ j (le_max_right N₁ N₂))
        (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
          (M (ρ j)).nonempty L.nonempty (M (ρ j)).isBounded L.isBounded)
      refine ⟨y, hyL, (dist_triangle q (e (ρ j)) y).trans_lt ?_⟩
      have hd1 : dist q (e (ρ j)) < ε / 2 := by rw [dist_comm]; exact hN₁ j (le_max_left N₁ N₂)
      linarith
    obtain ⟨aL, _, haL_pos, hL_bnds⟩ := exists_bounds_supportOnSphere (hasOriginInInterior_translate_neg heL_int)
    obtain ⟨N_in, hN_in⟩ := tendsto_iff_uniform_supportOnSphere.mp hM_sub (aL / 2) (half_pos haL_pos)
    have heL_in_M : ∀ j ≥ N_in, eL ∈ interior (M (ρ j) : Set (E n)) := by
      intro j hj
      have hlow : ∀ u : Sphere n, aL / 2 ≤ supportOnSphere (translate (M (ρ j)) (-eL)) u := fun u => by
        rw [← supportOnSphere_sub_inner_eq_translate]
        have hd := abs_lt.mp (hN_in j hj u)
        have hLu : aL ≤ supportOnSphere L u - ⟪eL, u.1⟫ := by
          rw [supportOnSphere_sub_inner_eq_translate]; exact (hL_bnds u).1
        linarith
      have hint := hasOriginInInterior_of_pos_lower_bound (half_pos haL_pos) hlow
      have himg : (translate (M (ρ j)) (-eL) : Set (E n)) =
          (Homeomorph.addRight (-eL)) '' (M (ρ j) : Set (E n)) := by
        ext z; simp [Homeomorph.addRight, mem_translate, sub_neg_eq_add, add_comm]
      change (0 : E n) ∈ interior (translate (M (ρ j)) (-eL) : Set (E n)) at hint
      rw [himg, ← (Homeomorph.addRight (-eL)).image_interior] at hint
      obtain ⟨z, hz, hz0⟩ := hint
      have hze : z = eL := by
        change z + (-eL) = 0 at hz0; exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hz0)
      rwa [← hze]
    have hlim_eL : Tendsto (fun j => logEnergy D (M (ρ j)) eL) atTop (𝓝 (logEnergy D L eL)) := by
      have hreal : Tendsto (fun j => ∫ u : Sphere n,
            Real.log (D / (supportOnSphere (M (ρ (j + N_in))) u - ⟪eL, u.1⟫)) ∂(sphereMeasure n))
          atTop (𝓝 (∫ u : Sphere n, Real.log (D / (supportOnSphere L u - ⟪eL, u.1⟫)) ∂(sphereMeasure n))) := by
        refine tendsto_integral_of_dominated_convergence (fun _ => Real.log (D / (aL / 2))) ?_
          (integrable_const _) ?_ ?_
        · intro j
          have hj := heL_in_M (j + N_in) (Nat.le_add_left N_in j)
          exact (Real.continuousOn_log.comp_continuous (continuous_const.div
            ((continuous_supportOnSphere (M (ρ (j + N_in)))).sub
              (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal))
            fun u => (supportOnSphere_sub_inner_pos hj u).ne')
            fun u => (div_pos hDpos (supportOnSphere_sub_inner_pos hj u)).ne').aestronglyMeasurable
        · intro j
          refine Eventually.of_forall fun u => ?_
          have hj := heL_in_M (j + N_in) (Nat.le_add_left N_in j)
          have hlow : aL / 2 ≤ supportOnSphere (M (ρ (j + N_in))) u - ⟪eL, u.1⟫ := by
            have hd := abs_lt.mp (hN_in (j + N_in) (Nat.le_add_left N_in j) u)
            have hLu : aL ≤ supportOnSphere L u - ⟪eL, u.1⟫ := by
              rw [supportOnSphere_sub_inner_eq_translate]; exact (hL_bnds u).1
            linarith
          have hpos : 0 < supportOnSphere (M (ρ (j + N_in))) u - ⟪eL, u.1⟫ := (half_pos haL_pos).trans_le hlow
          have hleD := hD_M (σ (τ (j + N_in))) eL (interior_subset hj) u
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ((one_le_div hpos).mpr hleD))]
          exact Real.log_le_log (div_pos hDpos hpos) (div_le_div_of_nonneg_left hDpos.le (half_pos haL_pos) hlow)
        · refine Eventually.of_forall fun u => ?_
          have hsupp : Tendsto (fun j => supportOnSphere (M (ρ (j + N_in))) u) atTop (𝓝 (supportOnSphere L u)) := by
            have h1 := hM_sub.comp (tendsto_add_atTop_nat N_in)
            rw [Metric.tendsto_atTop] at h1 ⊢
            intro ε hε; obtain ⟨N, hN⟩ := h1 ε hε
            exact ⟨N, fun j hj => by rw [Real.dist_eq]; exact (abs_supportOnSphere_sub_le_dist _ _ u).trans_lt (hN j hj)⟩
          exact (Real.continuousAt_log (div_pos hDpos (supportOnSphere_sub_inner_pos heL_int u)).ne').tendsto.comp
            (tendsto_const_nhds.div (hsupp.sub tendsto_const_nhds) (supportOnSphere_sub_inner_pos heL_int u).ne')
      rw [← tendsto_add_atTop_iff_nat N_in]
      have hcongr : (fun j => logEnergy D (M (ρ (j + N_in))) eL) = fun j =>
          ENNReal.ofReal (∫ u : Sphere n, Real.log (D / (supportOnSphere (M (ρ (j + N_in))) u - ⟪eL, u.1⟫)) ∂(sphereMeasure n)) := by
        funext j
        have hj := heL_in_M (j + N_in) (Nat.le_add_left N_in j)
        exact logEnergy_eq_ofReal_integral hj (hD_M (σ (τ (j + N_in))) eL (interior_subset hj))
      rw [hcongr, logEnergy_eq_ofReal_integral heL_int (hD_L eL (interior_subset heL_int))]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    have hq_le : logEnergy D L q ≤ logEnergy D L eL := by
      calc logEnergy D L q
          ≤ liminf (fun j => logEnergy D (M (ρ j)) (e (ρ j))) atTop :=
            lsc_logEnergy hDpos hM_sub hq_lim (fun j => interior_subset (he_int (ρ j)))
              (fun j u => hD_M (σ (τ j)) (e (ρ j)) (interior_subset (he_int (ρ j))) u)
        _ ≤ liminf (fun j => logEnergy D (M (ρ j)) eL) atTop := by
            refine liminf_le_liminf ?_
            filter_upwards [eventually_ge_atTop N_in] with j hj
            exact he_min (σ (τ j)) eL (interior_subset (heL_in_M j hj))
        _ = logEnergy D L eL := hlim_eL.liminf_eq
    have hq_eq : q = eL := by
      by_contra hne
      have hmid := logEnergy_midpoint_lt hDpos heL_int hq_L hne
        (hD_L eL (interior_subset heL_int)) (hD_L q hq_L) hq_le
      have hm_mem : (1 / 2 : ℝ) • (eL + q) ∈ L := by
        rw [smul_add]; exact L.convex (interior_subset heL_int) hq_L (by norm_num) (by norm_num) (by norm_num)
      exact hmid.not_ge (heL_min _ hm_mem)
    exact ⟨τ, hτ_mono, hq_eq ▸ hq_lim⟩
  · -- Case `0 < p < 1`: DCT on `posEnergy` + `posEnergy_midpoint_gt`.
    obtain ⟨R, hR_pos, hR_L⟩ := L.isBounded.exists_pos_norm_le
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim) 1 zero_lt_one
    have hM_bdd : ∀ k, ∀ y ∈ M (k + N₀), ‖y‖ ≤ R + 1 := by
      intro k y hy
      obtain ⟨z, hzL, hdz⟩ := exists_dist_lt_of_hausdorffDist_lt hy
        (hN₀ (k + N₀) (Nat.le_add_left N₀ k))
        (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
          (M (k + N₀)).nonempty L.nonempty (M (k + N₀)).isBounded L.isBounded)
      calc ‖y‖ ≤ ‖z‖ + ‖y - z‖ := by simpa using norm_add_le z (y - z)
        _ ≤ R + 1 := add_le_add (hR_L z hzL) (by rw [← dist_eq_norm]; exact hdz.le)
    have he_max : ∀ k, ∀ y ∈ M k, posEnergy p (M k) y ≤ posEnergy p (M k) (e k) := by
      intro k
      obtain ⟨e', he'_int, he'_max, he'_cent⟩ :=
        exists_entropyPoint_isotropic_pos hn2 hp_pos hp ⟨e k, he_int k⟩
      have heq : e k = e' := by
        have htr : translate (translate (M k) (-e k)) (e k - e') = translate (M k) (-e') := by
          rw [translate_translate]; congr 1; abel
        exact sub_eq_zero.mp (unique_translation_integral_zero hp.ne
          (PosContSphere.one n).continuous (PosContSphere.one n).pos
          (hasOriginInInterior_translate_neg (he_int k))
          (htr ▸ hasOriginInInterior_translate_neg he'_int) (he_cent k) (htr ▸ he'_cent))
      rw [heq]; exact he'_max
    have heL_max : ∀ y ∈ L, posEnergy p L y ≤ posEnergy p L eL := by
      obtain ⟨e', he'_int, he'_max, he'_cent⟩ := exists_entropyPoint_isotropic_pos hn2 hp_pos hp hLint
      have heq : eL = e' := by
        have htr : translate (translate L (-eL)) (eL - e') = translate L (-e') := by
          rw [translate_translate]; congr 1; abel
        exact sub_eq_zero.mp (unique_translation_integral_zero hp.ne
          (PosContSphere.one n).continuous (PosContSphere.one n).pos
          (hasOriginInInterior_translate_neg heL_int)
          (htr ▸ hasOriginInInterior_translate_neg he'_int) heL_cent (htr ▸ he'_cent))
      rw [heq]; exact he'_max
    suffices hshift : Tendsto (fun k => e (k + N₀)) atTop (𝓝 eL) by
      exact (tendsto_add_atTop_iff_nat N₀).mp hshift
    refine tendsto_of_subseq_tendsto_eq fun σ hσ_mono => ?_
    obtain ⟨q, _, τ, hτ_mono, hq_lim⟩ :=
      (isCompact_closedBall (0 : E n) (R + 1)).tendsto_subseq
        (fun k => Metric.mem_closedBall.mpr (by
          rw [dist_zero_right]; exact hM_bdd (σ k) (e (σ k + N₀)) (interior_subset (he_int (σ k + N₀)))))
    let ρ : ℕ → ℕ := fun j => σ (τ j) + N₀
    have hρ_mono : StrictMono ρ := fun a b hab => Nat.add_lt_add_right (hσ_mono (hτ_mono hab)) N₀
    have hM_sub : Tendsto (fun j => M (ρ j)) atTop (𝓝 L) := hlim.comp hρ_mono.tendsto_atTop
    have hq_L : q ∈ L := by
      rw [← SetLike.mem_coe, ← L.isClosed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hq_lim (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hM_sub (ε / 2) (half_pos hε)
      let j := max N₁ N₂
      obtain ⟨y, hyL, hdy⟩ := exists_dist_lt_of_hausdorffDist_lt
        (interior_subset (he_int (ρ j))) (hN₂ j (le_max_right N₁ N₂))
        (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
          (M (ρ j)).nonempty L.nonempty (M (ρ j)).isBounded L.isBounded)
      refine ⟨y, hyL, (dist_triangle q (e (ρ j)) y).trans_lt ?_⟩
      have hd1 : dist q (e (ρ j)) < ε / 2 := by rw [dist_comm]; exact hN₁ j (le_max_left N₁ N₂)
      linarith
    obtain ⟨aL, _, haL_pos, hL_bnds⟩ := exists_bounds_supportOnSphere (hasOriginInInterior_translate_neg heL_int)
    obtain ⟨N_in, hN_in⟩ := tendsto_iff_uniform_supportOnSphere.mp hM_sub (aL / 2) (half_pos haL_pos)
    have heL_in_M : ∀ j ≥ N_in, eL ∈ interior (M (ρ j) : Set (E n)) := by
      intro j hj
      have hlow : ∀ u : Sphere n, aL / 2 ≤ supportOnSphere (translate (M (ρ j)) (-eL)) u := fun u => by
        rw [← supportOnSphere_sub_inner_eq_translate]
        have hd := abs_lt.mp (hN_in j hj u)
        have hLu : aL ≤ supportOnSphere L u - ⟪eL, u.1⟫ := by
          rw [supportOnSphere_sub_inner_eq_translate]; exact (hL_bnds u).1
        linarith
      have hint := hasOriginInInterior_of_pos_lower_bound (half_pos haL_pos) hlow
      have himg : (translate (M (ρ j)) (-eL) : Set (E n)) =
          (Homeomorph.addRight (-eL)) '' (M (ρ j) : Set (E n)) := by
        ext z; simp [Homeomorph.addRight, mem_translate, sub_neg_eq_add, add_comm]
      change (0 : E n) ∈ interior (translate (M (ρ j)) (-eL) : Set (E n)) at hint
      rw [himg, ← (Homeomorph.addRight (-eL)).image_interior] at hint
      obtain ⟨z, hz, hz0⟩ := hint
      have hze : z = eL := by
        change z + (-eL) = 0 at hz0; exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hz0)
      rwa [← hze]
    -- Both `posEnergy p (M (ρ j)) (e (ρ j)) → posEnergy p L q` and `posEnergy p (M (ρ j)) eL → posEnergy p L eL`.
    have hpos_lim : ∀ (yseq : ℕ → E n) (ylim : E n),
        (∀ j, yseq j ∈ M (ρ (j + N_in))) → Tendsto yseq atTop (𝓝 ylim) →
        Tendsto (fun j => posEnergy p (M (ρ (j + N_in))) (yseq j)) atTop (𝓝 (posEnergy p L ylim)) := by
      intro yseq ylim hyM hylim
      let C : ℝ := (2 * (R + 1) + 1) ^ p
      refine tendsto_integral_of_dominated_convergence (fun _ => C) ?_ (integrable_const C) ?_ ?_
      · intro j
        exact (((continuous_supportOnSphere (M (ρ (j + N_in)))).sub
          (Continuous.inner (𝕜 := ℝ) continuous_const continuous_subtypeVal)).rpow_const
            fun _ => Or.inr hp_pos.le).aestronglyMeasurable
      · intro j
        refine Eventually.of_forall fun u => ?_
        have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
        have hnn : 0 ≤ supportOnSphere (M (ρ (j + N_in))) u - ⟪yseq j, u.1⟫ :=
          supportOnSphere_sub_inner_nonneg (hyM j) u
        have h1 : supportOnSphere (M (ρ (j + N_in))) u ≤ R + 1 := by
          rw [supportOnSphere, supportFn_le_iff]
          intro z hz; exact (real_inner_le_norm z u.1).trans
            (by rw [hu1, mul_one]; exact hM_bdd (σ (τ (j + N_in))) z hz)
        have h2 : |⟪yseq j, u.1⟫| ≤ R + 1 :=
          (abs_real_inner_le_norm _ _).trans
            (by rw [hu1, mul_one]; exact hM_bdd (σ (τ (j + N_in))) (yseq j) (hyM j))
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnn p)]
        exact Real.rpow_le_rpow hnn (by linarith [(abs_le.mp h2).1]) hp_pos.le
      · refine Eventually.of_forall fun u => ?_
        have hsupp : Tendsto (fun j => supportOnSphere (M (ρ (j + N_in))) u) atTop (𝓝 (supportOnSphere L u)) := by
          have h1 := hM_sub.comp (tendsto_add_atTop_nat N_in)
          rw [Metric.tendsto_atTop] at h1 ⊢
          intro ε hε; obtain ⟨N, hN⟩ := h1 ε hε
          exact ⟨N, fun j hj => by rw [Real.dist_eq]; exact (abs_supportOnSphere_sub_le_dist _ _ u).trans_lt (hN j hj)⟩
        have hinner : Tendsto (fun j => ⟪yseq j, u.1⟫) atTop (𝓝 ⟪ylim, u.1⟫) :=
          ((Continuous.inner (𝕜 := ℝ) continuous_id continuous_const).tendsto ylim).comp hylim
        exact (Real.continuous_rpow_const hp_pos.le).continuousAt.tendsto.comp (hsupp.sub hinner)
    have hlim1 := hpos_lim (fun j => e (ρ (j + N_in))) q
      (fun j => interior_subset (he_int (ρ (j + N_in)))) (hq_lim.comp (tendsto_add_atTop_nat N_in))
    have hlim2 := hpos_lim (fun _ => eL) eL
      (fun j => interior_subset (heL_in_M (j + N_in) (Nat.le_add_left N_in j))) tendsto_const_nhds
    have hq_ge : posEnergy p L eL ≤ posEnergy p L q :=
      le_of_tendsto_of_tendsto hlim2 hlim1 (Eventually.of_forall fun j =>
        he_max (ρ (j + N_in)) eL (interior_subset (heL_in_M (j + N_in) (Nat.le_add_left N_in j))))
    have hq_eq : q = eL := by
      by_contra hne
      have hmid := posEnergy_midpoint_gt hp_pos hp heL_int hq_L hne hq_ge
      have hm_mem : (1 / 2 : ℝ) • (eL + q) ∈ L := by
        rw [smul_add]; exact L.convex (interior_subset heL_int) hq_L (by norm_num) (by norm_num) (by norm_num)
      exact hmid.not_ge (heL_max _ hm_mem)
    exact ⟨τ, hτ_mono, hq_eq ▸ hq_lim⟩

/-! ### Unconditional construction of `CurvatureImageOp` for all regimes -/

/-- Helper: `curvatureImageFn hn p φ K hK` has vanishing centroid integral whenever `K`
satisfies `SatisfiesCentroidCond p φ K`. -/
lemma curvatureImageFn_centroid_zero {n : ℕ} (hn : 0 < n) {p : ℝ} {φ : PosContSphere n}
    {K : ConvexBody (E n)} (hK : HasOriginInInterior K) (hc : SatisfiesCentroidCond p φ K) :
    ∫ u : Sphere n, (curvatureImageFn hn p φ K hK u) • u.1 ∂(sphereMeasure n) = 0 := by
  let c : ℝ := vol K / ((1 / (n : ℝ)) * lpSupportIntegral p φ K)
  have heq : (fun u : Sphere n => (curvatureImageFn hn p φ K hK u) • u.1) =
      fun u => c • ((φ u * (supportOnSphere K u) ^ (1 - p))⁻¹ • u.1) := by
    funext u
    rw [smul_smul]
    congr 1
    dsimp only [curvatureImageFn, c]
    have hpos := supportOnSphere_pos_of_hasOriginInInterior hK u
    rw [mul_inv, ← Real.rpow_neg hpos.le, show -(1 - p) = p - 1 by ring]
    ring
  rw [heq, integral_smul, hc, smul_zero]

/-- Helper: translation preserves `HasCurvatureFn`. -/
lemma hasCurvatureFn_translate {n : ℕ} (hn2 : 2 ≤ n) {M : ConvexBody (E n)}
    {f : PosContSphere n} (hf : (mixedVolumeContext hn2).HasCurvatureFn M f) (x : E n) :
    (mixedVolumeContext hn2).HasCurvatureFn (translate M x) f := by
  intro L hL
  change ConvexBody.mixedQuermassintegral 0 (translate M x) L = _
  rw [translate_eq_vadd]
  have h := ConvexBody.mixedQuermassintegral_vadd 0 x (0 : E n) M L
  rw [zero_vadd] at h
  rw [h]
  exact hf L hL

/-- Helper: `curvatureImageFn` is even whenever `φ` is even and `K` is origin-symmetric. -/
lemma curvatureImageFn_isEven {n : ℕ} (hn : 0 < n) {p : ℝ} {φ : PosContSphere n}
    (hφ_even : φ.IsEven) {K : ConvexBody (E n)} (hK_sym : IsOriginSymmetric K)
    (hK_int : HasOriginInInterior K) :
    (curvatureImageFn hn p φ K hK_int).IsEven := by
  intro u
  dsimp only [curvatureImageFn]
  have hsupp : supportOnSphere K (antipode n u) = supportOnSphere K u :=
    supportFn_neg_of_symmetric hK_sym u.1
  rw [hsupp, hφ_even u]

/-- **Unconditional `CurvatureImageOp` for `-n ≤ p ≤ -n + 1` and arbitrary `φ ∈ C⁺(𝕊ⁿ⁻¹)`**
(`2 ≤ n`), constructed from `minkowski_existence` and `exists_entropyPoint_anisotropic`. -/
def curvatureImageOp_non_even {n : ℕ} (hn2 : 2 ≤ n) {p : ℝ} (hp_hi : p ≤ -(n : ℝ) + 1)
    (φ : PosContSphere n) :
    CurvatureImageOp (Nat.lt_of_lt_of_le (by decide) hn2) (mixedVolumeContext hn2) p φ := by
  classical
  let hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hp1 : p ≠ 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2; linarith
  have hex : ∀ (K : ConvexBody (E n)) (hK : HasOriginInInterior K), SatisfiesCentroidCond p φ K →
      ∃ M : ConvexBody (E n), HasOriginInInterior M ∧
        (mixedVolumeContext hn2).HasCurvatureFn M (curvatureImageFn hn p φ K hK) ∧
        SatisfiesCentroidCond p φ M := by
    intro K hK hc
    obtain ⟨M₀, hM₀_int, hM₀_curv⟩ :=
      minkowski_existence hn2 (curvatureImageFn hn p φ K hK)
        (curvatureImageFn_centroid_zero hn hK hc)
    obtain ⟨e, he_int, _, he_cent⟩ :=
      exists_entropyPoint_anisotropic hn2 hp_hi φ ⟨0, hM₀_int⟩
    exact ⟨translate M₀ (-e), hasOriginInInterior_translate_neg he_int,
      hasCurvatureFn_translate hn2 hM₀_curv (-e), he_cent⟩
  exact
    { op := fun K =>
        if h : HasOriginInInterior K ∧ SatisfiesCentroidCond p φ K then
          Classical.choose (hex K h.1 h.2)
        else unitBall n
      op_hasOriginInInterior := fun {K} hK hc => by
        simp only [hK, hc, and_self, ↓reduceDIte]
        exact (Classical.choose_spec (hex K hK hc)).1
      op_hasCurvatureFn := fun {K} hK hc => by
        simp only [hK, hc, and_self, ↓reduceDIte]
        exact (Classical.choose_spec (hex K hK hc)).2.1
      op_centroid := fun {K} hK hc => by
        simp only [hK, hc, and_self, ↓reduceDIte]
        exact (Classical.choose_spec (hex K hK hc)).2.2
      op_symmetric := fun hφ_even {K} hK_sym hK_int => by
        have hc := satisfiesCentroidCond_of_even_symmetric p hφ_even hK_sym
        simp only [hK_int, hc, and_self, ↓reduceDIte]
        let M := Classical.choose (hex K hK_int hc)
        have hM := Classical.choose_spec (hex K hK_int hc)
        obtain ⟨Msym, hMsym_sym, hMsym_int, hMsym_curv⟩ :=
          minkowski_existence_even hn2 (curvatureImageFn hn p φ K hK_int)
            (curvatureImageFn_isEven hn hφ_even hK_sym hK_int)
        have hMsym_cent := satisfiesCentroidCond_of_even_symmetric p hφ_even hMsym_sym
        have heq : M = Msym := curvatureImage_unique hn (mixedVolumeContext hn2) hp1 φ hK_int
          hM.1 hMsym_int hM.2.1 hMsym_curv hM.2.2 hMsym_cent
        change IsOriginSymmetric M; rw [heq]; exact hMsym_sym }

/-- **Unconditional `CurvatureImageOp` for the isotropic case (`2 ≤ n`, `p < 1`, `φ ≡ 1`)**,
constructed from `minkowski_existence` and `exists_entropyPoint_isotropic`. -/
def curvatureImageOp_isotropic {n : ℕ} (hn2 : 2 ≤ n) {p : ℝ} (hp : p < 1) :
    CurvatureImageOp (Nat.lt_of_lt_of_le (by decide) hn2) (mixedVolumeContext hn2) p
      (PosContSphere.one n) := by
  classical
  let hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hex : ∀ (K : ConvexBody (E n)) (hK : HasOriginInInterior K),
      SatisfiesCentroidCond p (PosContSphere.one n) K →
      ∃ M : ConvexBody (E n), HasOriginInInterior M ∧
        (mixedVolumeContext hn2).HasCurvatureFn M (curvatureImageFn hn p (PosContSphere.one n) K hK) ∧
        SatisfiesCentroidCond p (PosContSphere.one n) M := by
    intro K hK hc
    obtain ⟨M₀, hM₀_int, hM₀_curv⟩ :=
      minkowski_existence hn2 (curvatureImageFn hn p (PosContSphere.one n) K hK)
        (curvatureImageFn_centroid_zero hn hK hc)
    obtain ⟨e, he_int, he_cent⟩ :=
      exists_entropyPoint_isotropic hn2 hp ⟨0, hM₀_int⟩
    exact ⟨translate M₀ (-e), hasOriginInInterior_translate_neg he_int,
      hasCurvatureFn_translate hn2 hM₀_curv (-e), he_cent⟩
  exact
    { op := fun K =>
        if h : HasOriginInInterior K ∧ SatisfiesCentroidCond p (PosContSphere.one n) K then
          Classical.choose (hex K h.1 h.2)
        else unitBall n
      op_hasOriginInInterior := fun {K} hK hc => by
        simp only [hK, hc, and_self, ↓reduceDIte]
        exact (Classical.choose_spec (hex K hK hc)).1
      op_hasCurvatureFn := fun {K} hK hc => by
        simp only [hK, hc, and_self, ↓reduceDIte]
        exact (Classical.choose_spec (hex K hK hc)).2.1
      op_centroid := fun {K} hK hc => by
        simp only [hK, hc, and_self, ↓reduceDIte]
        exact (Classical.choose_spec (hex K hK hc)).2.2
      op_symmetric := fun hφ_even {K} hK_sym hK_int => by
        have hc := satisfiesCentroidCond_of_even_symmetric p hφ_even hK_sym
        simp only [hK_int, hc, and_self, ↓reduceDIte]
        let M := Classical.choose (hex K hK_int hc)
        have hM := Classical.choose_spec (hex K hK_int hc)
        obtain ⟨Msym, hMsym_sym, hMsym_int, hMsym_curv⟩ :=
          minkowski_existence_even hn2 (curvatureImageFn hn p (PosContSphere.one n) K hK_int)
            (curvatureImageFn_isEven hn hφ_even hK_sym hK_int)
        have hMsym_cent := satisfiesCentroidCond_of_even_symmetric p hφ_even hMsym_sym
        have heq : M = Msym := curvatureImage_unique hn (mixedVolumeContext hn2) hp.ne
          (PosContSphere.one n) hK_int hM.1 hMsym_int hM.2.1 hMsym_curv hM.2.2 hMsym_cent
        change IsOriginSymmetric M; rw [heq]; exact hMsym_sym }

/-- **Unconditional origin-symmetric curvature image operator** for `2 ≤ n`, `p ≠ 1`, and even
`φ ∈ C_e⁺(𝕊ⁿ⁻¹)`: maps `K ∈ 𝒦_e ∩ 𝒦_o` to the unique `M ∈ 𝒦_e ∩ 𝒦_o` solving Eq. (3.1),
directly via `minkowski_existence_even` (valid for ALL `p ≠ 1` without needing interior entropy
points of non-symmetric bodies). -/
def curvatureImageEven {n : ℕ} (hn2 : 2 ≤ n) (p : ℝ) {φ : PosContSphere n} (hφ_even : φ.IsEven)
    (K : ConvexBody (E n)) : ConvexBody (E n) := by
  classical
  exact if h : IsOriginSymmetric K ∧ HasOriginInInterior K then
    Classical.choose (minkowski_existence_even hn2
      (curvatureImageFn (Nat.lt_of_lt_of_le (by decide) hn2) p φ K h.2)
      (curvatureImageFn_isEven (Nat.lt_of_lt_of_le (by decide) hn2) hφ_even h.1 h.2))
  else unitBall n

theorem curvatureImageEven_spec {n : ℕ} (hn2 : 2 ≤ n) (p : ℝ) {φ : PosContSphere n}
    (hφ_even : φ.IsEven) {K : ConvexBody (E n)}
    (hK_sym : IsOriginSymmetric K) (hK_int : HasOriginInInterior K) :
    IsOriginSymmetric (curvatureImageEven hn2 p hφ_even K) ∧
    HasOriginInInterior (curvatureImageEven hn2 p hφ_even K) ∧
    (mixedVolumeContext hn2).HasCurvatureFn (curvatureImageEven hn2 p hφ_even K)
      (curvatureImageFn (Nat.lt_of_lt_of_le (by decide) hn2) p φ K hK_int) ∧
    SatisfiesCentroidCond p φ (curvatureImageEven hn2 p hφ_even K) := by
  have hspec := Classical.choose_spec (minkowski_existence_even hn2
    (curvatureImageFn (Nat.lt_of_lt_of_le (by decide) hn2) p φ K hK_int)
    (curvatureImageFn_isEven (Nat.lt_of_lt_of_le (by decide) hn2) hφ_even hK_sym hK_int))
  have heq : curvatureImageEven hn2 p hφ_even K =
      Classical.choose (minkowski_existence_even hn2
        (curvatureImageFn (Nat.lt_of_lt_of_le (by decide) hn2) p φ K hK_int)
        (curvatureImageFn_isEven (Nat.lt_of_lt_of_le (by decide) hn2) hφ_even hK_sym hK_int)) := by
    unfold curvatureImageEven
    simp only [hK_sym, hK_int, and_self, ↓reduceDIte]
  rw [heq]
  exact ⟨hspec.1, hspec.2.1, hspec.2.2, satisfiesCentroidCond_of_even_symmetric p hφ_even hspec.1⟩

end

end CurvatureImageIterations
