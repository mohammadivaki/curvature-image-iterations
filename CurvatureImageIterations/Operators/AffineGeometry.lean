import CurvatureImageIterations.Operators.C0EstimatesAndContinuity
import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# Affine Geometry of Curvature Images (`p = -n, φ ≡ 1`)

This module proves all geometric and analytic fields of `AffineCurvatureContext` unconditionally
for `2 ≤ n`, leaving only the published PDE rigidity theorem of Marini–De Philippis `[MP]`
(`MPFixedPointEllipsoid`) as an explicit theorem hypothesis:

* `santalo_sl_invariant`: `SL(n)`-invariance of the Santaló point (`s(ℓ M) = ℓ s(M)`).
* `integral_sphere_homog_sl`: spherical `SL(n)` homogeneous change-of-variables identity
  `∫ H₁(S u) H₂(u)^{-(n+1)} dσ = ∫ H₁(v) H₂(S⁻¹ v)^{-(n+1)} dσ`, proved via polar coordinates.
* `affine_equivariance`: `[Lutwak90, (7.12)]`, `Λ(ℓ M) = ℓ (Λ M)` for `ℓ ∈ SL(n)`.
* `two_mul_vol_le_width_mul_surfaceArea`: `2 V(K) ≤ (h_K(w) + h_K(-w)) S(K)` via Cauchy's
  projection formula and Cavalieri slicing.
* `surfaceArea_ellipsoid_ge_of_norm`: spectral lower bound
  `V(B) |det A|^{(n-2)/(n-1)} ‖A‖^{1/(n-1)} ≤ S(A(B))` via `LinearMap.IsSymmetric.eigenvectorBasis`.
* `exists_minimalPosition`: `[Petty61]` existence of a minimal surface area position `ℓ M`
  with `ℓ ∈ SL(n)`.
* `minimalPosition_C0_bounds`: uniform `C⁰` bounds for sequences in minimal surface area position
  with Santaló point at `0` and uniform positive volume bounds.
* `affineCurvatureContext`: complete construction of `AffineCurvatureContext` parameterized
  solely by `MPFixedPointEllipsoid hn2`.
-/

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal BigOperators Matrix
open Set Metric Filter MeasureTheory

namespace CurvatureImageIterations

noncomputable section

/-! ### Helper linear-algebra and measure-theoretic lemmas -/

private lemma det_adjoint_eq_det {n : ℕ} (A : E n →ₗ[ℝ] E n) :
    LinearMap.det (LinearMap.adjoint A) = LinearMap.det A := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b (LinearMap.adjoint A) = (LinearMap.toMatrix b b A)ᴴ :=
    LinearMap.toMatrix_adjoint (EuclideanSpace.basisFun (Fin n) ℝ)
      (EuclideanSpace.basisFun (Fin n) ℝ) A
  rw [hmat, Matrix.det_conjTranspose]
  simp

private lemma det_symm_eq_inv {n : ℕ} (T : E n ≃ₗ[ℝ] E n) :
    LinearMap.det (T.symm : E n →ₗ[ℝ] E n) = (LinearMap.det (T : E n →ₗ[ℝ] E n))⁻¹ := by
  have hmul : LinearMap.det (T : E n →ₗ[ℝ] E n) * LinearMap.det (T.symm : E n →ₗ[ℝ] E n) = 1 := by
    rw [← LinearMap.det_comp,
      show (T : E n →ₗ[ℝ] E n).comp (T.symm : E n →ₗ[ℝ] E n) = LinearMap.id by ext x; simp,
      LinearMap.det_id]
  exact eq_inv_of_mul_eq_one_right hmul

private lemma measurePreserving_of_abs_det_eq_one {n : ℕ} {S : E n ≃ₗ[ℝ] E n}
    (hdet : |LinearMap.det (S : E n →ₗ[ℝ] E n)| = 1) :
    MeasurePreserving S (volume : Measure (E n)) (volume : Measure (E n)) := by
  have hS_cont : Continuous S := S.toLinearMap.continuous_of_finiteDimensional
  refine ⟨hS_cont.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hS_cont.measurable hs]
  have hpre : S ⁻¹' s = (S.symm : E n →ₗ[ℝ] E n) '' s := by
    ext x; simp only [Set.mem_preimage, Set.mem_image, LinearEquiv.coe_toLinearMap]
    exact ⟨fun hx => ⟨S x, hx, S.symm_apply_apply x⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
  have hdet_symm : |LinearMap.det (S.symm : E n →ₗ[ℝ] E n)| = 1 := by
    rw [det_symm_eq_inv, abs_inv, hdet, inv_one]
  rw [hpre, Measure.addHaar_image_linearMap volume (S.symm : E n →ₗ[ℝ] E n) s, hdet_symm,
    ENNReal.ofReal_one, one_mul]

private lemma supportFn_linearImage {n : ℕ} (A : E n →ₗ[ℝ] E n) (Q : ConvexBody (E n)) (u : E n) :
    supportFn (linearImage A Q) u = supportFn Q (LinearMap.adjoint A u) := by
  rw [supportFn, supportFn]
  congr 1; ext t
  simp only [Set.mem_image, coe_linearImage]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, LinearMap.adjoint_inner_right A x u⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨A x, ⟨x, hx, rfl⟩, (LinearMap.adjoint_inner_right A x u).symm⟩

private lemma translate_linearImage {n : ℕ} (ℓ : E n ≃ₗ[ℝ] E n) (M : ConvexBody (E n)) (y : E n) :
    translate (linearImage (ℓ : E n →ₗ[ℝ] E n) M) (-(ℓ y)) =
      linearImage (ℓ : E n →ₗ[ℝ] E n) (translate M (-y)) := by
  apply ConvexBody.ext; ext z
  simp only [SetLike.mem_coe, mem_translate, coe_linearImage, Set.mem_image, sub_neg_eq_add]
  constructor
  · rintro ⟨x, hxM, hxz⟩
    refine ⟨x - y, ?_, ?_⟩
    · rw [sub_add_cancel]; exact hxM
    · change ℓ (x - y) = z
      rw [map_sub]; change ℓ x = z + ℓ y at hxz; rw [hxz, add_sub_cancel_right]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x + y, hx, by change ℓ (x + y) = ℓ x + ℓ y; exact map_add ℓ x y⟩

/-! ### `SL(n)`-invariance of the Santaló point -/

/-- **`SL(n)`-invariance of the Santaló point**: if `M ∈ 𝒦_o` has its Santaló point at `0`
and `ℓ ∈ SL(n)`, then `ℓ M` also has its Santaló point at `0`. -/
theorem santalo_sl_invariant {n : ℕ} (hn2 : 2 ≤ n)
    {M : ConvexBody (E n)} {ℓ : E n ≃ₗ[ℝ] E n}
    (hM : HasOriginInInterior M) (hdet : LinearMap.det (ℓ : E n →ₗ[ℝ] E n) = 1)
    (hc : SatisfiesCentroidCond (-(n : ℝ)) (PosContSphere.one n) M) :
    SatisfiesCentroidCond (-(n : ℝ)) (PosContSphere.one n)
      (linearImage (ℓ : E n →ₗ[ℝ] E n) M) := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hVpos : 0 < vol M := vol_pos_of_hasOriginInInterior hM
  let M' : ConvexBody (E n) := linearImage (ℓ : E n →ₗ[ℝ] E n) M
  have hM' : HasOriginInInterior M' := hasOriginInInterior_linearImage hM
  -- Step 1: `0` minimizes `negEnergy (-n) 1 M` over `M`.
  obtain ⟨sM, hsM_int, hsM_min, hsM_cent⟩ :=
    exists_entropyPoint_anisotropic hn2 (p := -(n : ℝ)) (by linarith) (PosContSphere.one n) ⟨0, hM⟩
  have hsM_zero : sM = 0 := by
    have h0 := unique_translation_integral_zero (by linarith : -(n : ℝ) ≠ 1)
      (PosContSphere.one n).continuous (PosContSphere.one n).pos
      hM (hasOriginInInterior_translate_neg hsM_int) hc hsM_cent
    exact neg_eq_zero.mp h0
  rw [hsM_zero] at hsM_min
  -- Step 2: For any `y ∈ int M`, `vol ((M' - ℓ y)°) = vol ((M - y)°)`.
  have hpol_eq : ∀ {y : E n} (hy : y ∈ interior (M : Set (E n)))
      (hy' : ℓ y ∈ interior (M' : Set (E n))),
      vol (polarBody (translate M' (-(ℓ y))) (hasOriginInInterior_translate_neg hy')) =
        vol (polarBody (translate M (-y)) (hasOriginInInterior_translate_neg hy)) := by
    intro y hy hy'
    have htr_eq : translate M' (-(ℓ y)) = linearImage (ℓ : E n →ₗ[ℝ] E n) (translate M (-y)) :=
      translate_linearImage ℓ M y
    have hprod := Convex.polarVolumeProduct_image_linearEquiv ℓ (translate M (-y) : Set (E n))
    rw [Convex.polarVolumeProduct_def, Convex.polarVolumeProduct_def] at hprod
    have hset_eq : (ℓ : E n → E n) '' (translate M (-y) : Set (E n)) =
        (translate M' (-(ℓ y)) : Set (E n)) := by
      rw [htr_eq]; rfl
    rw [hset_eq] at hprod
    have hpol1 : InnerProductSpace.oneSidedPolar (translate M' (-(ℓ y)) : Set (E n)) =
        (polarBody (translate M' (-(ℓ y))) (hasOriginInInterior_translate_neg hy') : Set (E n)) := by
      rw [polarBody_eq_paperLib,
        show ((translate M' (-(ℓ y))).polarBody (hasOriginInInterior_translate_neg hy') : Set (E n)) =
          InnerProductSpace.oneSidedPolar (translate M' (-(ℓ y)) : Set (E n)) from
          ConvexBody.coe_polarBody _ _]
    have hpol2 : InnerProductSpace.oneSidedPolar (translate M (-y) : Set (E n)) =
        (polarBody (translate M (-y)) (hasOriginInInterior_translate_neg hy) : Set (E n)) := by
      rw [polarBody_eq_paperLib,
        show ((translate M (-y)).polarBody (hasOriginInInterior_translate_neg hy) : Set (E n)) =
          InnerProductSpace.oneSidedPolar (translate M (-y) : Set (E n)) from
          ConvexBody.coe_polarBody _ _]
    rw [hpol1, hpol2] at hprod
    have hV1 : vol (translate M' (-(ℓ y))) = vol M := by
      rw [vol_translate, vol_linearImage_of_det_eq_one hdet]
    have hV2 : vol (translate M (-y)) = vol M := vol_translate M (-y)
    change vol (translate M' (-(ℓ y))) * vol (polarBody (translate M' (-(ℓ y))) _) =
      vol (translate M (-y)) * vol (polarBody (translate M (-y)) _) at hprod
    rw [hV1, hV2] at hprod
    exact mul_left_cancel₀ hVpos.ne' hprod
  -- Step 3: Compare `0` with the Santaló point `s'` of `M'`.
  obtain ⟨s', hs'_int, hs'_min, hs'_cent⟩ :=
    exists_entropyPoint_anisotropic hn2 (p := -(n : ℝ)) (by linarith) (PosContSphere.one n) ⟨0, hM'⟩
  let y : E n := ℓ.symm s'
  have hy_int : y ∈ interior (M : Set (E n)) := by
    have hLhomeo : (M' : Set (E n)) = (ℓ.toContinuousLinearEquiv.toHomeomorph) '' (M : Set (E n)) := rfl
    rw [hLhomeo, ← ℓ.toContinuousLinearEquiv.toHomeomorph.image_interior] at hs'_int
    obtain ⟨z, hz, hzs⟩ := hs'_int
    have hzy : z = y := by dsimp [y]; rw [← hzs]; exact (ℓ.symm_apply_apply z).symm
    rwa [← hzy]
  have hly : ℓ y = s' := ℓ.apply_symm_apply s'
  have hE_eq : ∀ {Q : ConvexBody (E n)} {x : E n} (hx : x ∈ interior (Q : Set (E n))),
      negEnergy (-(n : ℝ)) (PosContSphere.one n) Q x =
        ENNReal.ofReal ((n : ℝ) * vol (polarBody (translate Q (-x)) (hasOriginInInterior_translate_neg hx))) := by
    intro Q x hx
    rw [negEnergy_eq_ofReal_integral (PosContSphere.one n) hx, vol_polarBody hn (hasOriginInInterior_translate_neg hx)]
    congr 1
    have hcongr : ∫ u : Sphere n, (supportOnSphere Q u - ⟪x, u.1⟫) ^ (-(n : ℝ)) /
          (PosContSphere.one n) u ∂(sphereMeasure n) =
        ∫ u : Sphere n, (supportOnSphere (translate Q (-x)) u) ^ (-(n : ℝ)) ∂(sphereMeasure n) := by
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [PosContSphere.one_apply, div_one]
      rw [supportOnSphere_sub_inner_eq_translate]
    rw [hcongr]; field_simp [hn_pos.ne']
  have hE0_le : negEnergy (-(n : ℝ)) (PosContSphere.one n) M' 0 ≤
      negEnergy (-(n : ℝ)) (PosContSphere.one n) M' s' := by
    have hmin_y := hsM_min y (interior_subset hy_int)
    rw [hE_eq hM, hE_eq hy_int] at hmin_y
    rw [hE_eq hM', hE_eq hs'_int]
    have h0_eq : vol (polarBody (translate M' (-0)) (hasOriginInInterior_translate_neg hM')) =
        vol (polarBody (translate M (-0)) (hasOriginInInterior_translate_neg hM)) := by
      have hM'_0 : (0 : E n) ∈ interior (M' : Set (E n)) := hM'
      have h := hpol_eq hM (by simpa using hM'_0)
      simpa using h
    have hs'_eq : vol (polarBody (translate M' (-s')) (hasOriginInInterior_translate_neg hs'_int)) =
        vol (polarBody (translate M (-y)) (hasOriginInInterior_translate_neg hy_int)) := by
      have h := hpol_eq hy_int (by rwa [hly])
      simpa [hly] using h
    rw [h0_eq, hs'_eq]; exact hmin_y
  have h0_eq_s' : (0 : E n) = s' :=
    eq_of_negEnergy_le_min (by linarith) (PosContSphere.one n) hs'_int hs'_min
      (interior_subset hM') hE0_le
  rw [← h0_eq_s', neg_zero, translate_zero] at hs'_cent
  exact hs'_cent

/-! ### `SL(n)`-equivariance of `Λ` (`[Lutwak90, (7.12)]`) -/

/-- First mixed volume `V₁` is `SL(n)`-invariant: `V₁(ℓ A, L) = V₁(A, ℓ⁻¹ L)` for `ℓ ∈ SL(n)`. -/
private lemma V₁_linearImage_left {n : ℕ} (hn2 : 2 ≤ n)
    {ℓ : E n ≃ₗ[ℝ] E n} (hdet : LinearMap.det (ℓ : E n →ₗ[ℝ] E n) = 1)
    (A L : ConvexBody (E n)) :
    (mixedVolumeContext hn2).V₁ (linearImage (ℓ : E n →ₗ[ℝ] E n) A) L =
      (mixedVolumeContext hn2).V₁ A (linearImage (ℓ.symm : E n →ₗ[ℝ] E n) L) := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (by decide) hn2)
  have hmv_eq : ∀ K Q : ConvexBody (E n),
      ConvexBody.mixedQuermassintegral 0 K Q =
        ConvexBody.mixedVolume (fun r : Fin n => if r.val < n - 1 then K else Q) := by
    intro K Q
    rw [ConvexBody.mixedQuermassintegral_def]
    congr 1; funext r
    have hr : r.val < n := r.isLt
    by_cases h1 : r.val < n - 1
    · have hlt : r.val + 0 + 1 < n := by omega
      simp [h1, hlt]
    · have heq : r.val + 0 + 1 = n := by omega
      simp [h1, heq]
  have hd1 := ConvexBody.hasDerivWithinAt_volume_real_add_smul hn1
    (linearImage (ℓ : E n →ₗ[ℝ] E n) A) L
  have hd2 := ConvexBody.hasDerivWithinAt_volume_real_add_smul hn1
    A (linearImage (ℓ.symm : E n →ₗ[ℝ] E n) L)
  have hfun_eq : ∀ t : ℝ,
      (volume : Measure (E n)).real
        (((linearImage (ℓ : E n →ₗ[ℝ] E n) A + max t 0 • L : ConvexBody (E n)) : Set (E n))) =
      (volume : Measure (E n)).real
        (((A + max t 0 • linearImage (ℓ.symm : E n →ₗ[ℝ] E n) L : ConvexBody (E n)) : Set (E n))) := by
    intro t
    have hbody_eq : linearImage (ℓ : E n →ₗ[ℝ] E n) A + max t 0 • L =
        linearImage (ℓ : E n →ₗ[ℝ] E n) (A + max t 0 • linearImage (ℓ.symm : E n →ₗ[ℝ] E n) L) := by
      apply ConvexBody.ext; ext z
      simp only [ConvexBody.coe_add, ConvexBody.coe_smul, coe_linearImage, Set.mem_add,
        Set.mem_smul_set, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
        refine ⟨a + max t 0 • ℓ.symm y, ⟨a, ha, max t 0 • ℓ.symm y, ⟨ℓ.symm y, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩, ?_⟩
        change ℓ (a + max t 0 • ℓ.symm y) = ℓ a + max t 0 • y
        rw [map_add, map_smul, ℓ.apply_symm_apply]
      · rintro ⟨_, ⟨a, ha, _, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        refine ⟨ℓ a, ⟨a, ha, rfl⟩, max t 0 • y, ⟨y, hy, rfl⟩, ?_⟩
        change ℓ a + max t 0 • y = ℓ (a + max t 0 • ℓ.symm y)
        rw [map_add, map_smul, ℓ.apply_symm_apply]
    change vol (linearImage (ℓ : E n →ₗ[ℝ] E n) A + max t 0 • L) =
      vol (A + max t 0 • linearImage (ℓ.symm : E n →ₗ[ℝ] E n) L)
    rw [hbody_eq, vol_linearImage_of_det_eq_one hdet]
  have hd2' := hd2.congr (fun t _ => hfun_eq t) (hfun_eq 0)
  have heq_deriv := (hd1.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hd2'.derivWithin (uniqueDiffWithinAt_Ici 0))
  change ConvexBody.mixedQuermassintegral 0 (linearImage (ℓ : E n →ₗ[ℝ] E n) A) L =
    ConvexBody.mixedQuermassintegral 0 A (linearImage (ℓ.symm : E n →ₗ[ℝ] E n) L)
  rw [hmv_eq, hmv_eq]
  exact mul_left_cancel₀ hn_pos.ne' heq_deriv

/-- Polar-coordinate identity for a nonnegative 1-homogeneous integrand truncated by `H₂(x) ≤ 1`. -/
private lemma lintegral_homog_trunc_eq {n : ℕ} (hn : 0 < n)
    {H₁ H₂ : E n → ℝ}
    (hH₁_cont : Continuous H₁) (hH₁_nn : ∀ x, 0 ≤ H₁ x)
    (hH₁_hom : ∀ (r : ℝ) (x : E n), 0 ≤ r → H₁ (r • x) = r * H₁ x)
    (hH₂_cont : Continuous H₂) (hH₂_pos : ∀ u : Sphere n, 0 < H₂ u.1)
    (hH₂_hom : ∀ (r : ℝ) (x : E n), 0 ≤ r → H₂ (r • x) = r * H₂ x) :
    ∫⁻ x : E n, Set.indicator {x : E n | H₂ x ≤ 1} (fun x => ENNReal.ofReal (H₁ x)) x ∂volume =
      ENNReal.ofReal ((1 / ((n : ℝ) + 1)) *
        ∫ u : Sphere n, H₁ u.1 * (H₂ u.1) ^ (-(n : ℝ) - 1) ∂(sphereMeasure n)) := by
  have : Nontrivial (E n) := nontrivial_E_of_pos hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let eE := homeomorphUnitSphereProd (E n)
  let hmpE := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure (E n))
  let F : Sphere n × Set.Ioi (0 : ℝ) → ℝ≥0∞ := fun p =>
    Set.indicator {q : Sphere n × Set.Ioi (0 : ℝ) | q.2.1 * H₂ q.1.1 ≤ 1}
      (fun q => ENNReal.ofReal (q.2.1 * H₁ q.1.1)) p
  have hset_meas : MeasurableSet {q : Sphere n × Set.Ioi (0 : ℝ) | q.2.1 * H₂ q.1.1 ≤ 1} :=
    (isClosed_le ((continuous_subtypeVal.comp continuous_snd).mul
      (hH₂_cont.comp (continuous_subtypeVal.comp continuous_fst))) continuous_const).measurableSet
  have hF_meas : Measurable F :=
    (ENNReal.continuous_ofReal.comp ((continuous_subtypeVal.comp continuous_snd).mul
      (hH₁_cont.comp (continuous_subtypeVal.comp continuous_fst)))).measurable.indicator hset_meas
  have hcomp_eq : ∀ y : ({(0 : E n)}ᶜ : Set (E n)),
      F (eE y) = Set.indicator {x : E n | H₂ x ≤ 1} (fun x => ENNReal.ofReal (H₁ x)) y.1 := by
    intro y
    have hr_eq : (eE y).2.1 = ‖y.1‖ := homeomorphUnitSphereProd_apply_snd_coe (E n) y
    have hr_pos : 0 < ‖y.1‖ := norm_pos_iff.mpr y.2
    have hu_eq : ((eE y).1 : E n) = ‖y.1‖⁻¹ • y.1 := by simp [eE, homeomorphUnitSphereProd]
    have hy_eq : ‖y.1‖ • ((eE y).1 : E n) = y.1 := by
      rw [hu_eq, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    have hH1_y : (eE y).2.1 * H₁ ((eE y).1 : E n) = H₁ y.1 := by
      rw [hr_eq, ← hH₁_hom ‖y.1‖ _ hr_pos.le, hy_eq]
    have hH2_y : (eE y).2.1 * H₂ ((eE y).1 : E n) = H₂ y.1 := by
      rw [hr_eq, ← hH₂_hom ‖y.1‖ _ hr_pos.le, hy_eq]
    dsimp only [F]
    by_cases hle : H₂ y.1 ≤ 1
    · have hmem : eE y ∈ {q : Sphere n × Set.Ioi (0 : ℝ) | q.2.1 * H₂ q.1.1 ≤ 1} := by
        change (eE y).2.1 * H₂ ((eE y).1 : E n) ≤ 1; rwa [hH2_y]
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hle, hH1_y]
    · have hmem : eE y ∉ {q : Sphere n × Set.Ioi (0 : ℝ) | q.2.1 * H₂ q.1.1 ≤ 1} := by
        change ¬ ((eE y).2.1 * H₂ ((eE y).1 : E n) ≤ 1); rwa [hH2_y]
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hle]
  have hcompl : ∫⁻ x : E n, Set.indicator {x : E n | H₂ x ≤ 1} (fun x => ENNReal.ofReal (H₁ x)) x ∂volume =
      ∫⁻ y : ({(0 : E n)}ᶜ : Set (E n)),
        Set.indicator {x : E n | H₂ x ≤ 1} (fun x => ENNReal.ofReal (H₁ x)) y.1
        ∂(Measure.comap Subtype.val (volume : Measure (E n))) := by
    rw [lintegral_subtype_comap (measurableSet_singleton (0 : E n)).compl]
    have hae : (({(0 : E n)}ᶜ : Set (E n)) : Set (E n)) =ᵐ[volume] Set.univ :=
      ae_eq_univ.mpr (by rw [compl_compl]; exact measure_singleton 0)
    rw [Measure.restrict_congr_set hae, Measure.restrict_univ]
  rw [hcompl]
  simp_rw [← hcomp_eq]
  rw [hmpE.lintegral_comp_emb eE.measurableEmbedding F, finrank_euclideanSpace_fin,
    lintegral_prod F hF_meas.aemeasurable]
  -- Evaluate the inner radial integral for each `u ∈ Sphere n`.
  have hinner : ∀ u : Sphere n,
      ∫⁻ r : Set.Ioi (0 : ℝ), F (u, r) ∂(Measure.volumeIoiPow (n - 1)) =
        ENNReal.ofReal ((1 / ((n : ℝ) + 1)) * (H₁ u.1 * (H₂ u.1) ^ (-(n : ℝ) - 1))) := by
    intro u
    have ha : 0 < H₂ u.1 := hH₂_pos u
    let rmax : Set.Ioi (0 : ℝ) := ⟨(H₂ u.1)⁻¹, inv_pos.mpr ha⟩
    have hdens_meas : Measurable (fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ (n - 1))) :=
      (continuous_subtypeVal.pow (n - 1)).measurable.ennreal_ofReal
    have hFu_meas : Measurable (fun r : Set.Ioi (0 : ℝ) => F (u, r)) :=
      hF_meas.comp (measurable_const.prodMk measurable_id)
    rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ hdens_meas hFu_meas]
    have hcongr : ∀ r : Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r.1 ^ (n - 1)) * F (u, r) =
          ENNReal.ofReal (H₁ u.1) *
            Set.indicator (Set.Iic rmax) (fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ n)) r := by
      intro r
      have hr0 : 0 < r.1 := r.2
      dsimp only [F]
      have hiff : r.1 * H₂ u.1 ≤ 1 ↔ r ≤ rmax := by
        change r.1 * H₂ u.1 ≤ 1 ↔ r.1 ≤ (H₂ u.1)⁻¹
        rw [← le_div_iff₀ ha, one_div]
      by_cases hle : r ≤ rmax
      · have hmem : (u, r) ∈ {q : Sphere n × Set.Ioi (0 : ℝ) | q.2.1 * H₂ q.1.1 ≤ 1} := hiff.mpr hle
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hle,
          ← ENNReal.ofReal_mul (pow_nonneg hr0.le _), ← ENNReal.ofReal_mul (hH₁_nn u.1)]
        congr 1
        have hpow : r.1 ^ (n - 1) * r.1 = r.1 ^ n := by
          cases n with
          | zero => omega
          | succ k => simp [pow_succ]
        calc r.1 ^ (n - 1) * (r.1 * H₁ u.1) = H₁ u.1 * (r.1 ^ (n - 1) * r.1) := by ring
          _ = H₁ u.1 * r.1 ^ n := by rw [hpow]
      · have hmem : (u, r) ∉ {q : Sphere n × Set.Ioi (0 : ℝ) | q.2.1 * H₂ q.1.1 ≤ 1} := fun h => hle (hiff.mp h)
        rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hle, mul_zero, mul_zero]
    simp_rw [Pi.mul_apply, hcongr]
    have hmeas_ind : Measurable (Set.indicator (Set.Iic rmax)
        (fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ n))) :=
      (continuous_subtypeVal.pow n).measurable.ennreal_ofReal.indicator measurableSet_Iic
    rw [lintegral_const_mul _ hmeas_ind, lintegral_indicator measurableSet_Iic]
    have hvolPow : ∫⁻ r in Set.Iic rmax, ENNReal.ofReal (r.1 ^ n) ∂(Measure.comap Subtype.val volume) =
        Measure.volumeIoiPow n (Set.Iic rmax) := by
      rw [Measure.volumeIoiPow, withDensity_apply _ measurableSet_Iic]
    rw [hvolPow]
    have hIic_eq : Measure.volumeIoiPow n (Set.Iic rmax) = Measure.volumeIoiPow n (Set.Iio rmax) := by
      have hsing : Measure.volumeIoiPow n ({rmax} : Set (Set.Ioi (0 : ℝ))) = 0 := by
        rw [Measure.volumeIoiPow, withDensity_apply _ (measurableSet_singleton rmax)]
        have h0 : (Measure.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) volume) ({rmax} : Set (Set.Ioi (0 : ℝ))) = 0 := by
          rw [comap_subtypeVal_apply measurableSet_Ioi, Set.image_singleton, measure_singleton]
        rw [Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]
      rw [← Set.Iio_union_right]
      exact le_antisymm ((measure_union_le _ _).trans_eq (by rw [hsing, add_zero]))
        (measure_mono Set.subset_union_left)
    rw [hIic_eq, Measure.volumeIoiPow_apply_Iio, ← ENNReal.ofReal_mul (hH₁_nn u.1)]
    congr 1
    change H₁ u.1 * (((H₂ u.1)⁻¹) ^ (n + 1) / ((n : ℝ) + 1)) =
      1 / ((n : ℝ) + 1) * (H₁ u.1 * (H₂ u.1) ^ (-(n : ℝ) - 1))
    rw [inv_pow, ← Real.rpow_natCast (H₂ u.1) (n + 1), ← Real.rpow_neg ha.le]
    push_cast
    rw [show -((n : ℝ) + 1) = -(n : ℝ) - 1 by ring]
    ring
  simp_rw [hinner]
  have hcont : Continuous (fun u : Sphere n => (1 / ((n : ℝ) + 1)) * (H₁ u.1 * (H₂ u.1) ^ (-(n : ℝ) - 1))) :=
    continuous_const.mul ((hH₁_cont.comp continuous_subtypeVal).mul
      ((hH₂_cont.comp continuous_subtypeVal).rpow_const fun u => Or.inl (hH₂_pos u).ne'))
  change ∫⁻ u : Sphere n, ENNReal.ofReal ((1 / ((n : ℝ) + 1)) * (H₁ u.1 * (H₂ u.1) ^ (-(n : ℝ) - 1)))
      ∂(sphereMeasure n) = _
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_continuous_sphere hcont)
    (Eventually.of_forall fun u => mul_nonneg (by positivity)
      (mul_nonneg (hH₁_nn u.1) (Real.rpow_nonneg (hH₂_pos u).le _))),
    integral_const_mul]

/-- **Spherical `SL(n)` homogeneous change-of-variables identity**:
for `S ∈ GL(n)` with `|det S| = 1`, nonnegative continuous 1-homogeneous `H₁`, and positive
continuous 1-homogeneous `H₂`:
`∫_{𝕊ⁿ⁻¹} H₁(S u) H₂(u)^{-(n+1)} dσ = ∫_{𝕊ⁿ⁻¹} H₁(v) H₂(S⁻¹ v)^{-(n+1)} dσ`. -/
private lemma integral_sphere_homog_sl {n : ℕ} (hn : 0 < n)
    {S : E n ≃ₗ[ℝ] E n} (hdet : |LinearMap.det (S : E n →ₗ[ℝ] E n)| = 1)
    {H₁ H₂ : E n → ℝ}
    (hH₁_cont : Continuous H₁) (hH₁_nn : ∀ x, 0 ≤ H₁ x)
    (hH₁_hom : ∀ (r : ℝ) (x : E n), 0 ≤ r → H₁ (r • x) = r * H₁ x)
    (hH₂_cont : Continuous H₂) (hH₂_pos : ∀ u : Sphere n, 0 < H₂ u.1)
    (hH₂_hom : ∀ (r : ℝ) (x : E n), 0 ≤ r → H₂ (r • x) = r * H₂ x) :
    ∫ u : Sphere n, H₁ (S u.1) * (H₂ u.1) ^ (-(n : ℝ) - 1) ∂(sphereMeasure n) =
      ∫ v : Sphere n, H₁ v.1 * (H₂ (S.symm v.1)) ^ (-(n : ℝ) - 1) ∂(sphereMeasure n) := by
  have hH₂_pos_all : ∀ x : E n, x ≠ 0 → 0 < H₂ x := fun x hx => by
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : Sphere n := ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le),
        inv_mul_cancel₀ hxn.ne']⟩
    have hx_eq : x = ‖x‖ • u.1 := by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
    rw [hx_eq, hH₂_hom ‖x‖ u.1 hxn.le]
    exact mul_pos hxn (hH₂_pos u)
  have hS_cont : Continuous S := S.toLinearMap.continuous_of_finiteDimensional
  have hSinv_cont : Continuous S.symm := S.symm.toLinearMap.continuous_of_finiteDimensional
  have hLHS := lintegral_homog_trunc_eq hn (H₁ := fun x => H₁ (S x)) (H₂ := H₂)
    (hH₁_cont.comp hS_cont) (fun x => hH₁_nn (S x))
    (fun r x hr => by rw [map_smul, hH₁_hom r (S x) hr])
    hH₂_cont hH₂_pos hH₂_hom
  have hRHS := lintegral_homog_trunc_eq hn (H₁ := H₁) (H₂ := fun x => H₂ (S.symm x))
    hH₁_cont hH₁_nn hH₁_hom (hH₂_cont.comp hSinv_cont)
    (fun v => hH₂_pos_all (S.symm v.1) fun h0 => by
      have hv0 : v.1 = 0 := by simpa using congrArg S h0
      have := mem_sphere_zero_iff_norm.mp v.2; simp [hv0] at this)
    (fun r x hr => by rw [map_smul, hH₂_hom r (S.symm x) hr])
  -- Show the two `ℝⁿ` lintegrals coincide via `S`'s measure-preserving change of variables!
  have hmp := measurePreserving_of_abs_det_eq_one hdet
  have hvol_eq :
      ∫⁻ y : E n, Set.indicator {y : E n | H₂ y ≤ 1} (fun y => ENNReal.ofReal (H₁ (S y))) y ∂volume =
      ∫⁻ x : E n, Set.indicator {x : E n | H₂ (S.symm x) ≤ 1} (fun x => ENNReal.ofReal (H₁ x)) x ∂volume := by
    have h1 := hmp.lintegral_comp_emb S.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
      (Set.indicator {x : E n | H₂ (S.symm x) ≤ 1} (fun x => ENNReal.ofReal (H₁ x)))
    rw [← h1]
    refine lintegral_congr fun y => ?_
    by_cases hy : H₂ y ≤ 1
    · have hSy : S y ∈ {x : E n | H₂ (S.symm x) ≤ 1} := by change H₂ (S.symm (S y)) ≤ 1; simpa using hy
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hSy]
    · have hSy : S y ∉ {x : E n | H₂ (S.symm x) ≤ 1} := by change ¬ (H₂ (S.symm (S y)) ≤ 1); simpa using hy
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hSy]
  rw [hLHS, hRHS] at hvol_eq
  have hnn1 : 0 ≤ (1 / ((n : ℝ) + 1)) * ∫ u : Sphere n, H₁ (S u.1) * (H₂ u.1) ^ (-(n : ℝ) - 1) ∂(sphereMeasure n) :=
    mul_nonneg (by positivity) (integral_nonneg fun u =>
      mul_nonneg (hH₁_nn (S u.1)) (Real.rpow_nonneg (hH₂_pos u).le _))
  have hnn2 : 0 ≤ (1 / ((n : ℝ) + 1)) * ∫ v : Sphere n, H₁ v.1 * (H₂ (S.symm v.1)) ^ (-(n : ℝ) - 1) ∂(sphereMeasure n) :=
    mul_nonneg (by positivity) (integral_nonneg fun v =>
      mul_nonneg (hH₁_nn v.1) (Real.rpow_nonneg (hH₂_pos_all (S.symm v.1) fun h0 => by
        have hv0 : v.1 = 0 := by simpa using congrArg S h0
        have := mem_sphere_zero_iff_norm.mp v.2; simp [hv0] at this).le _))
  have hreal := (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp hvol_eq
  exact mul_left_cancel₀ (by positivity : (1 / ((n : ℝ) + 1)) ≠ 0) hreal

/-- **`[Lutwak90, (7.12)]` — `SL(n)`-equivariance of the affine curvature image operator `Λ`**
(`p = -n, φ ≡ 1`): `Λ(ℓ M) = ℓ (Λ M)` for every `ℓ ∈ SL(n)` and `M ∈ 𝒦_o` with Santaló point `0`. -/
theorem affine_equivariance {n : ℕ} (hn2 : 2 ≤ n)
    {M : ConvexBody (E n)} {ℓ : E n ≃ₗ[ℝ] E n}
    (hM : HasOriginInInterior M) (hdet : LinearMap.det (ℓ : E n →ₗ[ℝ] E n) = 1)
    (hc : SatisfiesCentroidCond (-(n : ℝ)) (PosContSphere.one n) M) :
    (curvatureImageOp_non_even hn2 (p := -(n : ℝ)) (by linarith) (PosContSphere.one n)).op
        (linearImage (ℓ : E n →ₗ[ℝ] E n) M) =
      linearImage (ℓ : E n →ₗ[ℝ] E n)
        ((curvatureImageOp_non_even hn2 (p := -(n : ℝ)) (by linarith) (PosContSphere.one n)).op M) := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let Λ := curvatureImageOp_non_even hn2 (p := -(n : ℝ)) (by linarith) (PosContSphere.one n)
  let M' : ConvexBody (E n) := linearImage (ℓ : E n →ₗ[ℝ] E n) M
  have hM' : HasOriginInInterior M' := hasOriginInInterior_linearImage hM
  have hc' : SatisfiesCentroidCond (-(n : ℝ)) (PosContSphere.one n) M' :=
    santalo_sl_invariant hn2 hM hdet hc
  let N : ConvexBody (E n) := Λ.op M
  let N' : ConvexBody (E n) := linearImage (ℓ : E n →ₗ[ℝ] E n) N
  have hN : HasOriginInInterior N := Λ.op_hasOriginInInterior hM hc
  have hN_cent : SatisfiesCentroidCond (-(n : ℝ)) (PosContSphere.one n) N := Λ.op_centroid hM hc
  have hN' : HasOriginInInterior N' := hasOriginInInterior_linearImage hN
  have hN'_cent : SatisfiesCentroidCond (-(n : ℝ)) (PosContSphere.one n) N' :=
    santalo_sl_invariant hn2 hN hdet hN_cent
  -- Prove `(mixedVolumeContext hn2).HasCurvatureFn N' (curvatureImageFn hn (-n) 1 M' hM')`.
  have hN'_curv : (mixedVolumeContext hn2).HasCurvatureFn N'
      (curvatureImageFn hn (-(n : ℝ)) (PosContSphere.one n) M' hM') := by
    -- First show `lpSupportIntegral (-n) 1 M' = lpSupportIntegral (-n) 1 M`.
    have hI_eq : lpSupportIntegral (-(n : ℝ)) (PosContSphere.one n) M' =
        lpSupportIntegral (-(n : ℝ)) (PosContSphere.one n) M := by
      have hprod := Convex.polarVolumeProduct_image_linearEquiv ℓ (M : Set (E n))
      rw [Convex.polarVolumeProduct_def, Convex.polarVolumeProduct_def] at hprod
      have hpol1 : InnerProductSpace.oneSidedPolar ((ℓ : E n → E n) '' (M : Set (E n))) =
          (polarBody M' hM' : Set (E n)) := by
        rw [polarBody_eq_paperLib,
          show (M'.polarBody hM' : Set (E n)) = InnerProductSpace.oneSidedPolar (M' : Set (E n)) from
            ConvexBody.coe_polarBody M' hM']
        rfl
      have hpol2 : InnerProductSpace.oneSidedPolar (M : Set (E n)) = (polarBody M hM : Set (E n)) := by
        rw [polarBody_eq_paperLib,
          show (M.polarBody hM : Set (E n)) = InnerProductSpace.oneSidedPolar (M : Set (E n)) from
            ConvexBody.coe_polarBody M hM]
      rw [hpol1, hpol2] at hprod
      change vol M' * vol (polarBody M' hM') = vol M * vol (polarBody M hM) at hprod
      rw [vol_linearImage_of_det_eq_one hdet] at hprod
      have hpol_vol := mul_left_cancel₀ (vol_pos_of_hasOriginInInterior hM).ne' hprod
      rw [vol_polarBody hn hM', vol_polarBody hn hM] at hpol_vol
      have hint := mul_left_cancel₀ (div_pos one_pos hn_pos).ne' hpol_vol
      simpa [lpSupportIntegral, PosContSphere.one_apply] using hint
    -- Let `S = (ℓ.symm)*`, so `S.symm = ℓ*` and `|det S| = 1`.
    let S : E n ≃ₗ[ℝ] E n := LinearEquiv.ofLinearMap
      (LinearMap.adjoint (ℓ.symm : E n →ₗ[ℝ] E n)) (LinearMap.adjoint (ℓ : E n →ₗ[ℝ] E n))
      (by
        rw [← LinearMap.adjoint_comp]
        have h : (ℓ : E n →ₗ[ℝ] E n).comp (ℓ.symm : E n →ₗ[ℝ] E n) = LinearMap.id := by ext x; simp
        rw [h, LinearMap.adjoint_id])
      (by
        rw [← LinearMap.adjoint_comp]
        have h : (ℓ.symm : E n →ₗ[ℝ] E n).comp (ℓ : E n →ₗ[ℝ] E n) = LinearMap.id := by ext x; simp
        rw [h, LinearMap.adjoint_id])
    have hdetS : |LinearMap.det (S : E n →ₗ[ℝ] E n)| = 1 := by
      change |LinearMap.det (LinearMap.adjoint (ℓ.symm : E n →ₗ[ℝ] E n))| = 1
      rw [det_adjoint_eq_det, det_symm_eq_inv, hdet, inv_one, abs_one]
    intro L hL
    rw [V₁_linearImage_left hn2 hdet N L]
    have hN_curv := Λ.op_hasCurvatureFn hM hc (linearImage (ℓ.symm : E n →ₗ[ℝ] E n) L)
      (hasOriginInInterior_linearImage hL)
    rw [hN_curv]
    congr 1
    let cM : ℝ := vol M / ((1 / (n : ℝ)) * lpSupportIntegral (-(n : ℝ)) (PosContSphere.one n) M)
    have hc_eq : vol M' / ((1 / (n : ℝ)) * lpSupportIntegral (-(n : ℝ)) (PosContSphere.one n) M') = cM := by
      dsimp only [cM, M']; rw [vol_linearImage_of_det_eq_one hdet, hI_eq]
    have hLHS_rew :
        ∫ u : Sphere n, supportOnSphere (linearImage (ℓ.symm : E n →ₗ[ℝ] E n) L) u *
            curvatureImageFn hn (-(n : ℝ)) (PosContSphere.one n) M hM u ∂(sphereMeasure n) =
        cM * ∫ u : Sphere n, supportFn L (S u.1) * (supportFn M u.1) ^ (-(n : ℝ) - 1) ∂(sphereMeasure n) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only [curvatureImageFn, cM]
      simp only [PosContSphere.one_apply, div_one]
      change supportFn (linearImage (ℓ.symm : E n →ₗ[ℝ] E n) L) u.1 *
          (cM * (supportFn M u.1) ^ (-(n : ℝ) - 1)) = _
      rw [supportFn_linearImage]
      change supportFn L (S u.1) * (cM * (supportFn M u.1) ^ (-(n : ℝ) - 1)) = _
      ring
    have hRHS_rew :
        ∫ v : Sphere n, supportOnSphere L v *
            curvatureImageFn hn (-(n : ℝ)) (PosContSphere.one n) M' hM' v ∂(sphereMeasure n) =
        cM * ∫ v : Sphere n, supportFn L v.1 * (supportFn M (S.symm v.1)) ^ (-(n : ℝ) - 1) ∂(sphereMeasure n) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      dsimp only [curvatureImageFn]
      simp only [PosContSphere.one_apply, div_one]
      rw [hc_eq]
      change supportFn L v.1 * (cM * (supportFn M' v.1) ^ (-(n : ℝ) - 1)) = _
      rw [supportFn_linearImage]
      change supportFn L v.1 * (cM * (supportFn M (S.symm v.1)) ^ (-(n : ℝ) - 1)) = _
      ring
    rw [hLHS_rew, hRHS_rew]
    congr 1
    exact integral_sphere_homog_sl hn hdetS
      (continuous_supportFn L) (fun x => by
        have := inner_le_supportFn (interior_subset hL) x; rwa [inner_zero_left] at this)
      (fun r x hr => supportFn_smul_vec L hr x)
      (continuous_supportFn M) (fun u => supportOnSphere_pos_of_hasOriginInInterior hM u)
      (fun r x hr => supportFn_smul_vec M hr x)
  exact curvatureImage_unique hn (mixedVolumeContext hn2) (by linarith : -(n : ℝ) ≠ 1)
    (PosContSphere.one n) hM' (Λ.op_hasOriginInInterior hM' hc') hN'
    (Λ.op_hasCurvatureFn hM' hc') hN'_curv (Λ.op_centroid hM' hc') hN'_cent

/-! ### Cauchy width–surface-area inequality and spectral ellipsoid surface area bound -/

/-- For any convex body `K` and any unit direction `w ∈ 𝕊ⁿ⁻¹`,
`2 · V(K) ≤ (h_K(w) + h_K(-w)) · S(K)`. -/
theorem two_mul_vol_le_width_mul_surfaceArea {n : ℕ} (hn2 : 2 ≤ n)
    (K : ConvexBody (E n)) {w : E n} (hw : ‖w‖ = 1) :
    2 * vol K ≤ (supportFn K w + supportFn K (-w)) * surfaceArea K := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn2
  let P := ConvexBody.orthHyperplaneProj hw
  -- Step 1: `2 * K.projVol P ≤ surfaceArea K` via Cauchy's projection formula!
  have h2proj_le : 2 * K.projVol P ≤ surfaceArea K := by
    have hcauchy := ConvexBody.cauchy_projection_formula K hw (ConvexBody.orthHyperplaneProj_apply_self hw)
    rw [← hcauchy]
    have hmq : ConvexBody.mixedVolume (fun r : Fin n => if r.val < n - 1 then K else ConvexBody.symmSegment w) =
        ConvexBody.mixedQuermassintegral 0 K (ConvexBody.symmSegment w) := by
      rw [ConvexBody.mixedQuermassintegral_def]
      congr 1; funext r
      have hr : r.val < n := r.isLt
      by_cases h1 : r.val < n - 1
      · have hlt : r.val + 0 + 1 < n := by omega
        simp [h1, hlt]
      · have heq : r.val + 0 + 1 = n := by omega
        simp [h1, heq]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (by decide) hn2)
    rw [hmq, V₁_eq_inv_mul_integral_areaMeasure hn1, surfaceArea_eq_areaMeasure_univ hn1,
      ← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul]
    calc ∫ u : Sphere n, supportOnSphere (ConvexBody.symmSegment w) u ∂(ConvexBody.areaMeasure (n - 1) K)
        ≤ ∫ _ : Sphere n, (1 : ℝ) ∂(ConvexBody.areaMeasure (n - 1) K) := by
          refine integral_mono ?_ (integrable_const (1 : ℝ)) fun u => ?_
          · have : CompactSpace (Sphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
            exact (continuous_supportOnSphere _).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          · change (ConvexBody.symmSegment w).innerSupportFun u.1 ≤ 1
            rw [ConvexBody.innerSupportFun_symmSegment]
            have := abs_real_inner_le_norm w u.1
            rwa [hw, mem_sphere_zero_iff_norm.mp u.2, mul_one] at this
      _ = (ConvexBody.areaMeasure (n - 1) K).real Set.univ := by rw [integral_const, smul_eq_mul, mul_one]
  -- Step 2: `vol K ≤ (h_K(w) + h_K(-w)) * K.projVol P` via Cavalieri line slicing!
  let W : Submodule ℝ (E n) := (ℝ ∙ w)ᗮ
  let shadow : Set W := {y : W | ∃ s : ℝ, (y : E n) + s • w ∈ (K : Set (E n))}
  have hrange : LinearMap.range P.val.toLinearMap = W := by
    ext x; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    exact ⟨by rintro ⟨y, rfl⟩; exact Submodule.starProjection_apply_mem W y,
      fun hx => ⟨x, Submodule.starProjection_eq_self_iff.mpr hx⟩⟩
  have hPstar : P.val = W.starProjection := rfl
  have hspan_proj (x : E n) : (ℝ ∙ w).starProjection x = ⟪w, x⟫ • w := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (Submodule.mem_span_singleton.mpr ⟨⟪w, x⟫, rfl⟩) ?_
    intro u hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [inner_sub_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hw, one_pow, mul_one, real_inner_comm x w]
    ring
  have hdecomp (x : E n) : P.val x + ⟪w, x⟫ • w = x := by
    have horth := Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ w) x
    rwa [← hPstar, hspan_proj, add_comm] at horth
  have hshadow_eq_proj : (Subtype.val '' shadow : Set (E n)) = P.val '' (K : Set (E n)) := by
    ext z; simp only [Set.mem_image, shadow, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, ⟨s, hs⟩, rfl⟩
      refine ⟨(y : E n) + s • w, hs, ?_⟩
      have hyP : P.val y.val = y.val := Submodule.starProjection_eq_self_iff.mpr y.property
      rw [map_add, map_smul, hyP, ConvexBody.orthHyperplaneProj_apply_self hw, smul_zero, add_zero]
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨P.val x, hrange ▸ ⟨x, rfl⟩⟩, ⟨⟪w, x⟫, by rwa [hdecomp x]⟩, rfl⟩
  have hshadow_comp : IsCompact shadow := by
    let projW : E n → W := fun x => ⟨W.starProjection x, Submodule.starProjection_apply_mem W x⟩
    have himg : shadow = projW '' (K : Set (E n)) := by
      ext y; constructor
      · intro hy
        have hy' : (y : E n) ∈ P.val '' (K : Set (E n)) := by rw [← hshadow_eq_proj]; exact ⟨y, hy, rfl⟩
        rcases hy' with ⟨x, hx, hxy⟩
        exact ⟨x, hx, Subtype.ext (by simpa [projW, hPstar] using hxy)⟩
      · rintro ⟨x, hx, rfl⟩
        have hmem : (P.val x : E n) ∈ Subtype.val '' shadow := by rw [hshadow_eq_proj]; exact ⟨x, hx, rfl⟩
        rcases hmem with ⟨u, hu, hueq⟩
        rwa [show projW x = u from Subtype.ext (by simpa [projW, hPstar] using hueq.symm)]
    rw [himg]; exact K.isCompact.image ((ContinuousLinearMap.continuous _).subtype_mk _)
  have hvol_shadow : (volume : Measure W).real shadow = K.projVol P := by
    rw [ConvexBody.projVol_def]
    let eW : LinearMap.range P.val.toLinearMap ≃ₗᵢ[ℝ] W := LinearIsometryEquiv.ofEq _ _ hrange
    have hpre : eW.toMeasurableEquiv ⁻¹' shadow =
        (Subtype.val ⁻¹' (P.val '' (K : Set (E n))) : Set (LinearMap.range P.val.toLinearMap)) := by
      ext y; simp only [Set.mem_preimage, LinearIsometryEquiv.coe_toMeasurableEquiv]
      constructor
      · intro hy
        have hmem : ((eW y : W) : E n) ∈ P.val '' (K : Set (E n)) := by
          rw [← hshadow_eq_proj]; exact ⟨eW y, hy, rfl⟩
        simpa [eW] using hmem
      · intro hy
        have hmem : (y : E n) ∈ Subtype.val '' shadow := by rw [hshadow_eq_proj]; exact hy
        rcases hmem with ⟨u, hu, hueq⟩
        rwa [show eW y = u from Subtype.ext hueq.symm]
    rw [← hpre, Measure.real, Measure.real,
      eW.measurePreserving.measure_preimage_equiv (f := eW.toMeasurableEquiv)]
  have hwidth_nn : 0 ≤ supportFn K w + supportFn K (-w) := by
    obtain ⟨x₀, hx₀⟩ := K.nonempty
    have h1 := inner_le_supportFn hx₀ w
    have h2 := inner_le_supportFn hx₀ (-w)
    rw [inner_neg_right] at h2; linarith
  have hvol_le_proj : vol K ≤ (supportFn K w + supportFn K (-w)) * K.projVol P := by
    have hline := TauCeti.volume_eq_lintegral_volume_lineSection w hw
      K.isClosed.measurableSet.nullMeasurableSet
    have hle_enn : volume (K : Set (E n)) ≤
        ENNReal.ofReal (supportFn K w + supportFn K (-w)) * (volume : Measure W) shadow := by
      rw [hline]
      calc ∫⁻ y : W, volume {s : ℝ | (y : E n) + s • w ∈ (K : Set (E n))} ∂volume
          ≤ ∫⁻ y : W, Set.indicator shadow
              (fun _ => ENNReal.ofReal (supportFn K w + supportFn K (-w))) y ∂volume := by
            refine lintegral_mono fun y => ?_
            by_cases hy : y ∈ shadow
            · rw [Set.indicator_of_mem hy]
              have hsub : {s : ℝ | (y : E n) + s • w ∈ (K : Set (E n))} ⊆
                  Set.Icc (-supportFn K (-w)) (supportFn K w) := by
                intro s hs
                have horth : ⟪(y : E n), w⟫ = 0 :=
                  Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2
                have h1 := inner_le_supportFn hs w
                have h2 := inner_le_supportFn hs (-w)
                rw [inner_add_left, horth, zero_add, real_inner_smul_left,
                  real_inner_self_eq_norm_sq, hw, one_pow, mul_one] at h1
                rw [inner_neg_right, inner_add_left, horth, zero_add, real_inner_smul_left,
                  real_inner_self_eq_norm_sq, hw, one_pow, mul_one] at h2
                exact ⟨by linarith, h1⟩
              refine (measure_mono hsub).trans_eq ?_
              rw [Real.volume_Icc, sub_neg_eq_add]
            · rw [Set.indicator_of_notMem hy]
              have hempty : {s : ℝ | (y : E n) + s • w ∈ (K : Set (E n))} = ∅ :=
                Set.not_nonempty_iff_eq_empty.mp hy
              rw [hempty, measure_empty]
        _ = ENNReal.ofReal (supportFn K w + supportFn K (-w)) * (volume : Measure W) shadow := by
            rw [lintegral_indicator hshadow_comp.isClosed.measurableSet, setLIntegral_const]
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hshadow_comp.measure_lt_top.ne) hle_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hwidth_nn] at hreal
    change vol K ≤ (supportFn K w + supportFn K (-w)) * (volume : Measure W).real shadow at hreal
    rwa [hvol_shadow] at hreal
  nlinarith

/-- **Spectral lower bound on the surface area of an ellipsoid `A(B)`**:
for `2 ≤ n` and any invertible `A : E n ≃ₗ[ℝ] E n`,
`V(B) · |det A|^{(n-2)/(n-1)} · ‖A‖_{op}^{1/(n-1)} ≤ S(A(B))`. -/
theorem surfaceArea_ellipsoid_ge_of_norm {n : ℕ} (hn2 : 2 ≤ n) (A : E n ≃ₗ[ℝ] E n) :
    vol (unitBall n) * |LinearMap.det (A : E n →ₗ[ℝ] E n)| ^ (((n : ℝ) - 2) / ((n : ℝ) - 1)) *
      ‖(A : E n →ₗ[ℝ] E n).toContinuousLinearMap‖ ^ (1 / ((n : ℝ) - 1)) ≤
    surfaceArea (linearImage (A : E n →ₗ[ℝ] E n) (unitBall n)) := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2; linarith
  have hfin : Module.finrank ℝ (E n) = n := finrank_euclideanSpace_fin
  -- Diagonalize the symmetric positive-definite operator `G = A ∘ A*`.
  let G : E n →ₗ[ℝ] E n := (A : E n →ₗ[ℝ] E n).comp (LinearMap.adjoint (A : E n →ₗ[ℝ] E n))
  have hG_symm : G.IsSymmetric := fun x y => by
    dsimp only [G, LinearMap.comp_apply]
    rw [← LinearMap.adjoint_inner_right (A : E n →ₗ[ℝ] E n), LinearMap.adjoint_inner_left]
  let b : OrthonormalBasis (Fin n) ℝ (E n) := hG_symm.eigenvectorBasis hfin
  let lam : Fin n → ℝ := hG_symm.eigenvalues hfin
  let sv : Fin n → ℝ := fun i => ‖LinearMap.adjoint (A : E n →ₗ[ℝ] E n) (b i)‖
  have hlam_eq : ∀ i : Fin n, lam i = (sv i) ^ 2 := fun i => by
    have heig := hG_symm.apply_eigenvectorBasis hfin i
    have hinner := congrArg (fun v => ⟪v, b i⟫) heig
    dsimp only [G, LinearMap.comp_apply] at hinner
    rw [← LinearMap.adjoint_inner_right (A : E n →ₗ[ℝ] E n), real_inner_self_eq_norm_sq,
      real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one] at hinner
    exact hinner.symm
  have hsv_pos : ∀ i : Fin n, 0 < sv i := fun i => by
    rw [norm_pos_iff]
    intro h0
    have hbi_ne : b i ≠ 0 := by intro h; have := b.orthonormal.1 i; simp [h] at this
    have hdetA : LinearMap.det (A : E n →ₗ[ℝ] E n) ≠ 0 := (LinearEquiv.isUnit_det' A).ne_zero
    have hdetAdj : LinearMap.det (LinearMap.adjoint (A : E n →ₗ[ℝ] E n)) ≠ 0 := by
      rwa [det_adjoint_eq_det]
    have hAadj_inj : Function.Injective (LinearMap.adjoint (A : E n →ₗ[ℝ] E n)) := by
      have hu : IsUnit (LinearMap.adjoint (A : E n →ₗ[ℝ] E n)) :=
        (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdetAdj)
      obtain ⟨u, hu_eq⟩ := hu
      intro x y hxy
      have := congrArg (fun v => (↑u⁻¹ : E n →ₗ[ℝ] E n) v) hxy
      have hcomp : (↑u⁻¹ : E n →ₗ[ℝ] E n).comp (LinearMap.adjoint (A : E n →ₗ[ℝ] E n)) = LinearMap.id := by
        rw [← hu_eq]; exact Units.inv_mul u
      simpa [← LinearMap.comp_apply, hcomp] using this
    exact hbi_ne (hAadj_inj (by rw [h0, map_zero]))
  -- Product of singular values equals `|det A|`.
  have hdet_prod : |LinearMap.det (A : E n →ₗ[ℝ] E n)| = ∏ i : Fin n, sv i := by
    have hdetG : LinearMap.det G = (LinearMap.det (A : E n →ₗ[ℝ] E n)) ^ 2 := by
      dsimp only [G]; rw [LinearMap.det_comp, det_adjoint_eq_det, sq]
    have hdetG_prod : LinearMap.det G = ∏ i : Fin n, lam i := by
      rw [← LinearMap.det_toMatrix b.toBasis, hG_symm.toMatrix_eigenvectorBasis hfin, Matrix.det_diagonal]
      rfl
    have hsq : |LinearMap.det (A : E n →ₗ[ℝ] E n)| ^ 2 = (∏ i : Fin n, sv i) ^ 2 := by
      rw [sq_abs, ← hdetG, hdetG_prod, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => hlam_eq i
    have hnn1 : 0 ≤ |LinearMap.det (A : E n →ₗ[ℝ] E n)| := abs_nonneg _
    have hnn2 : 0 ≤ ∏ i : Fin n, sv i := Finset.prod_nonneg fun i _ => (hsv_pos i).le
    nlinarith
  -- Pick `i_max` and `i_min` among the singular values.
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨imax, _, himax⟩ := Finset.exists_max_image Finset.univ sv huniv_ne
  obtain ⟨imin, _, himin⟩ := Finset.exists_min_image Finset.univ sv huniv_ne
  -- Operator norm bound: `‖A‖_op ≤ sv imax`.
  have hnorm_le : ‖(A : E n →ₗ[ℝ] E n).toContinuousLinearMap‖ ≤ sv imax := by
    have hAadj_le : ∀ y : E n, ‖LinearMap.adjoint (A : E n →ₗ[ℝ] E n) y‖ ≤ sv imax * ‖y‖ := by
      intro y
      have hsq : ‖LinearMap.adjoint (A : E n →ₗ[ℝ] E n) y‖ ^ 2 ≤ (sv imax * ‖y‖) ^ 2 := by
        have h1 : ‖LinearMap.adjoint (A : E n →ₗ[ℝ] E n) y‖ ^ 2 = ⟪G y, y⟫ := by
          dsimp only [G, LinearMap.comp_apply]
          rw [← LinearMap.adjoint_inner_right (A : E n →ₗ[ℝ] E n), real_inner_self_eq_norm_sq]
        rw [h1]
        have hsum_y : y = ∑ i : Fin n, (b.repr y i) • b i := (b.sum_repr y).symm
        have hGy : G y = ∑ i : Fin n, (lam i * b.repr y i) • b i := by
          conv_lhs => rw [hsum_y]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, hG_symm.apply_eigenvectorBasis hfin i, smul_smul, mul_comm]
          rfl
        have hinner_eq : ⟪G y, y⟫ = ∑ i : Fin n, lam i * (b.repr y i) ^ 2 := by
          rw [hGy, sum_inner]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [real_inner_smul_left, b.repr_apply_apply]
          ring
        have hnorm_y : ‖y‖ ^ 2 = ∑ i : Fin n, (b.repr y i) ^ 2 := by
          rw [← b.repr.norm_map y, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq_abs]
        rw [hinner_eq, mul_pow, hnorm_y, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hlam_eq i]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (hsv_pos i).le (himax i (Finset.mem_univ i)) 2) (sq_nonneg _)
      nlinarith [norm_nonneg (LinearMap.adjoint (A : E n →ₗ[ℝ] E n) y),
        mul_nonneg (hsv_pos imax).le (norm_nonneg y)]
    refine ContinuousLinearMap.opNorm_le_bound _ (hsv_pos imax).le fun x => ?_
    change ‖A x‖ ≤ sv imax * ‖x‖
    by_cases hAx : A x = 0
    · rw [hAx, norm_zero]; exact mul_nonneg (hsv_pos imax).le (norm_nonneg x)
    · have hAx_pos : 0 < ‖A x‖ := norm_pos_iff.mpr hAx
      have hsq : ‖A x‖ ^ 2 ≤ sv imax * ‖x‖ * ‖A x‖ := by
        rw [← real_inner_self_eq_norm_sq]
        change ⟪(A : E n →ₗ[ℝ] E n) x, A x⟫ ≤ _
        rw [← LinearMap.adjoint_inner_right (A : E n →ₗ[ℝ] E n)]
        calc ⟪x, LinearMap.adjoint (A : E n →ₗ[ℝ] E n) (A x)⟫
            ≤ ‖x‖ * ‖LinearMap.adjoint (A : E n →ₗ[ℝ] E n) (A x)‖ := real_inner_le_norm _ _
          _ ≤ ‖x‖ * (sv imax * ‖A x‖) := mul_le_mul_of_nonneg_left (hAadj_le (A x)) (norm_nonneg x)
          _ = sv imax * ‖x‖ * ‖A x‖ := by ring
      nlinarith
  -- Pigeonhole on singular values: `sv imax * sv imin ^ (n - 1) ≤ |det A|`.
  have hprod_ge : sv imax * (sv imin) ^ (n - 1) ≤ |LinearMap.det (A : E n →ₗ[ℝ] E n)| := by
    rw [hdet_prod, ← Finset.mul_prod_erase Finset.univ sv (Finset.mem_univ imax)]
    refine mul_le_mul_of_nonneg_left ?_ (hsv_pos imax).le
    have hcard : (Finset.univ.erase imax).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ imax), Finset.card_univ, Fintype.card_fin]
    have hprod_ind : ∀ s : Finset (Fin n), ∏ _ ∈ s, sv imin ≤ ∏ i ∈ s, sv i := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (himin a (Finset.mem_univ a)) ih
          (Finset.prod_nonneg fun _ _ => (hsv_pos imin).le) (hsv_pos a).le
    calc (sv imin) ^ (n - 1) = ∏ _ ∈ Finset.univ.erase imax, sv imin := by
          rw [Finset.prod_const, hcard]
      _ ≤ ∏ i ∈ Finset.univ.erase imax, sv i := hprod_ind _
  -- Apply `two_mul_vol_le_width_mul_surfaceArea` in direction `w = b imin`!
  let E_body := linearImage (A : E n →ₗ[ℝ] E n) (unitBall n)
  have hbi_norm : ‖b imin‖ = 1 := b.orthonormal.1 imin
  have hcauchy := two_mul_vol_le_width_mul_surfaceArea hn2 E_body hbi_norm
  have hsupp_pos : supportFn E_body (b imin) = sv imin := by
    dsimp only [E_body, sv]; rw [supportFn_linearImage, supportFn_unitBall]
  have hsupp_neg : supportFn E_body (-(b imin)) = sv imin := by
    dsimp only [E_body, sv]; rw [supportFn_linearImage, map_neg, supportFn_unitBall, norm_neg]
  rw [hsupp_pos, hsupp_neg] at hcauchy
  have hvol_E : vol E_body = |LinearMap.det (A : E n →ₗ[ℝ] E n)| * vol (unitBall n) :=
    vol_linearImage (A : E n →ₗ[ℝ] E n) (unitBall n)
  rw [hvol_E] at hcauchy
  have hvol_le : |LinearMap.det (A : E n →ₗ[ℝ] E n)| * vol (unitBall n) ≤ sv imin * surfaceArea E_body := by
    linarith
  have hdet_pos : 0 < |LinearMap.det (A : E n →ₗ[ℝ] E n)| :=
    abs_pos.mpr (LinearEquiv.isUnit_det' A).ne_zero
  -- Combine `sv imin ≤ (|det A| / sv imax)^{1/(n-1)}` with `|det A| * V(B) ≤ sv imin * S(E)`.
  have hsv_min_le : sv imin ≤
      (|LinearMap.det (A : E n →ₗ[ℝ] E n)| / sv imax) ^ (1 / ((n : ℝ) - 1)) := by
    have hdiv : (sv imin) ^ (n - 1) ≤ |LinearMap.det (A : E n →ₗ[ℝ] E n)| / sv imax :=
      (le_div_iff₀ (hsv_pos imax)).mpr (by linarith)
    have hpow := Real.rpow_le_rpow (pow_nonneg (hsv_pos imin).le _) hdiv (div_nonneg zero_le_one hn1_pos.le)
    rw [← Real.rpow_natCast (sv imin) (n - 1), ← Real.rpow_mul (hsv_pos imin).le, Nat.cast_sub hn] at hpow
    push_cast at hpow
    rwa [mul_one_div_cancel hn1_pos.ne', Real.rpow_one] at hpow
  have hS_ge_imax : vol (unitBall n) *
      |LinearMap.det (A : E n →ₗ[ℝ] E n)| ^ (((n : ℝ) - 2) / ((n : ℝ) - 1)) *
      (sv imax) ^ (1 / ((n : ℝ) - 1)) ≤ surfaceArea E_body := by
    have h1 : |LinearMap.det (A : E n →ₗ[ℝ] E n)| * vol (unitBall n) ≤
        (|LinearMap.det (A : E n →ₗ[ℝ] E n)| / sv imax) ^ (1 / ((n : ℝ) - 1)) * surfaceArea E_body :=
      hvol_le.trans (mul_le_mul_of_nonneg_right hsv_min_le (surfaceArea_nonneg E_body))
    rw [Real.div_rpow hdet_pos.le (hsv_pos imax).le] at h1
    have h2 : |LinearMap.det (A : E n →ₗ[ℝ] E n)| * vol (unitBall n) * (sv imax) ^ (1 / ((n : ℝ) - 1)) ≤
        |LinearMap.det (A : E n →ₗ[ℝ] E n)| ^ (1 / ((n : ℝ) - 1)) * surfaceArea E_body := by
      have hm := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (hsv_pos imax).le (1 / ((n : ℝ) - 1)))
      have hne : (sv imax) ^ (1 / ((n : ℝ) - 1)) ≠ 0 := (Real.rpow_pos_of_pos (hsv_pos imax) _).ne'
      calc |LinearMap.det (A : E n →ₗ[ℝ] E n)| * vol (unitBall n) * (sv imax) ^ (1 / ((n : ℝ) - 1))
          ≤ |LinearMap.det (A : E n →ₗ[ℝ] E n)| ^ (1 / ((n : ℝ) - 1)) / (sv imax) ^ (1 / ((n : ℝ) - 1)) *
              surfaceArea E_body * (sv imax) ^ (1 / ((n : ℝ) - 1)) := hm
        _ = |LinearMap.det (A : E n →ₗ[ℝ] E n)| ^ (1 / ((n : ℝ) - 1)) * surfaceArea E_body := by
            field_simp [hne]
    have hdet_split : |LinearMap.det (A : E n →ₗ[ℝ] E n)| =
        |LinearMap.det (A : E n →ₗ[ℝ] E n)| ^ (1 / ((n : ℝ) - 1)) *
        |LinearMap.det (A : E n →ₗ[ℝ] E n)| ^ (((n : ℝ) - 2) / ((n : ℝ) - 1)) := by
      rw [← Real.rpow_add hdet_pos,
        show 1 / ((n : ℝ) - 1) + ((n : ℝ) - 2) / ((n : ℝ) - 1) = 1 by field_simp [hn1_pos.ne']; ring,
        Real.rpow_one]
    have h3 : |LinearMap.det (A : E n →ₗ[ℝ] E n)| ^ (1 / ((n : ℝ) - 1)) *
        (vol (unitBall n) * |LinearMap.det (A : E n →ₗ[ℝ] E n)| ^ (((n : ℝ) - 2) / ((n : ℝ) - 1)) *
          (sv imax) ^ (1 / ((n : ℝ) - 1))) ≤
        |LinearMap.det (A : E n →ₗ[ℝ] E n)| ^ (1 / ((n : ℝ) - 1)) * surfaceArea E_body := by
      calc _ = (|LinearMap.det (A : E n →ₗ[ℝ] E n)| ^ (1 / ((n : ℝ) - 1)) *
                |LinearMap.det (A : E n →ₗ[ℝ] E n)| ^ (((n : ℝ) - 2) / ((n : ℝ) - 1))) *
                vol (unitBall n) * (sv imax) ^ (1 / ((n : ℝ) - 1)) := by ring
        _ = |LinearMap.det (A : E n →ₗ[ℝ] E n)| * vol (unitBall n) * (sv imax) ^ (1 / ((n : ℝ) - 1)) := by
              rw [← hdet_split]
        _ ≤ _ := h2
    exact le_of_mul_le_mul_left h3 (Real.rpow_pos_of_pos hdet_pos _)
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) hnorm_le (div_nonneg zero_le_one hn1_pos.le))
    (mul_nonneg (vol_unitBall_pos n).le (Real.rpow_nonneg hdet_pos.le _))).trans hS_ge_imax

/-! ### Existence of minimal surface area positions (`[Petty61]`) -/

/-- The map `T ↦ linearImage T M` is continuous from `E n →L[ℝ] E n` to `ConvexBody (E n)`. -/
private lemma continuous_linearImage_op {n : ℕ} (M : ConvexBody (E n)) :
    Continuous (fun T : E n →L[ℝ] E n => linearImage (T : E n →ₗ[ℝ] E n) M) := by
  obtain ⟨R, hR_pos, hR⟩ := M.isBounded.exists_pos_norm_le
  refine (LipschitzWith.of_dist_le_mul (K := ⟨R, hR_pos.le⟩) fun T₁ T₂ => ?_).continuous
  refine dist_le_of_abs_supportOnSphere_sub_le (mul_nonneg hR_pos.le dist_nonneg) fun u => ?_
  have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  rw [abs_le]
  have hhalf : ∀ S₁ S₂ : E n →L[ℝ] E n,
      supportOnSphere (linearImage (S₁ : E n →ₗ[ℝ] E n) M) u -
      supportOnSphere (linearImage (S₂ : E n →ₗ[ℝ] E n) M) u ≤ R * dist S₁ S₂ := by
    intro S₁ S₂
    obtain ⟨y, hy, hy_eq⟩ := exists_mem_supportFn_eq (linearImage (S₁ : E n →ₗ[ℝ] E n) M) u.1
    obtain ⟨x, hxM, rfl⟩ := hy
    have h2 : ⟪S₂ x, u.1⟫ ≤ supportFn (linearImage (S₂ : E n →ₗ[ℝ] E n) M) u.1 :=
      inner_le_supportFn (show S₂ x ∈ linearImage (S₂ : E n →ₗ[ℝ] E n) M from ⟨x, hxM, rfl⟩) u.1
    change supportFn (linearImage (S₁ : E n →ₗ[ℝ] E n) M) u.1 -
      supportFn (linearImage (S₂ : E n →ₗ[ℝ] E n) M) u.1 ≤ _
    rw [← hy_eq]
    calc ⟪S₁ x, u.1⟫ - supportFn (linearImage (S₂ : E n →ₗ[ℝ] E n) M) u.1
        ≤ ⟪S₁ x, u.1⟫ - ⟪S₂ x, u.1⟫ := by linarith
      _ = ⟪(S₁ - S₂) x, u.1⟫ := by rw [← inner_sub_left]; rfl
      _ ≤ ‖(S₁ - S₂) x‖ * ‖u.1‖ := real_inner_le_norm _ _
      _ ≤ (‖S₁ - S₂‖ * ‖x‖) * 1 := by rw [hu1]; exact mul_le_mul_of_nonneg_right ((S₁ - S₂).le_opNorm x) zero_le_one
      _ = ‖x‖ * dist S₁ S₂ := by rw [dist_eq_norm]; ring
      _ ≤ R * dist S₁ S₂ := mul_le_mul_of_nonneg_right (hR x hxM) dist_nonneg
  change -(R * dist T₁ T₂) ≤ _ ∧ _ ≤ R * dist T₁ T₂
  exact ⟨by have := hhalf T₂ T₁; rw [dist_comm] at this; linarith, hhalf T₁ T₂⟩

/-- **`[Petty61]` — Existence of minimal surface area position**: every `M ∈ 𝒦_o` (`2 ≤ n`)
admits `ℓ ∈ SL(n)` such that `ℓ M` is in minimal surface area position. -/
theorem exists_minimalPosition {n : ℕ} (hn2 : 2 ≤ n)
    (M : ConvexBody (E n)) (hM : HasOriginInInterior M) :
    ∃ ℓ : E n ≃ₗ[ℝ] E n, LinearMap.det (ℓ : E n →ₗ[ℝ] E n) = 1 ∧
      IsMinimalPosition surfaceArea (linearImage (ℓ : E n →ₗ[ℝ] E n) M) := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn2
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2; linarith
  have : ProperSpace (E n →L[ℝ] E n) := FiniteDimensional.proper ℝ _
  obtain ⟨r, hr_pos, hr_sub⟩ := closedBall_subset_of_hasOriginInInterior hM
  have hrB_le : r • unitBall n ≤ M := by
    rintro _ ⟨x, hx, rfl⟩
    refine hr_sub ?_
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr_pos.le]
    have hx1 : ‖x‖ ≤ 1 := by rwa [coe_unitBall, Metric.mem_closedBall, dist_zero_right] at hx
    nlinarith
  let fS : (E n →L[ℝ] E n) → ℝ := fun T => surfaceArea (linearImage (T : E n →ₗ[ℝ] E n) M)
  have hfS_cont : Continuous fS := (continuous_surfaceArea n).comp (continuous_linearImage_op M)
  let 𝒞 : Set (E n →L[ℝ] E n) :=
    {T : E n →L[ℝ] E n | LinearMap.det (T : E n →ₗ[ℝ] E n) = 1 ∧ fS T ≤ surfaceArea M}
  have h𝒞_closed : IsClosed 𝒞 :=
    (isClosed_eq ContinuousLinearMap.continuous_det continuous_const).inter
      (isClosed_le hfS_cont continuous_const)
  have hid_mem : ContinuousLinearMap.id ℝ (E n) ∈ 𝒞 :=
    ⟨ContinuousLinearMap.det_id, by dsimp [fS]; rw [linearImage_id]⟩
  -- Coercivity: every `T ∈ 𝒞` satisfies `‖T‖ ≤ (S(M) / (r^{n-1} V(B)))^{n-1}`.
  let Cnorm : ℝ := (surfaceArea M / (r ^ (n - 1) * vol (unitBall n))) ^ (n - 1)
  have h𝒞_bdd : Bornology.IsBounded 𝒞 := by
    refine Metric.isBounded_iff_subset_closedBall (0 : E n →L[ℝ] E n) |>.mpr ⟨Cnorm, fun T hT => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let A : E n ≃ₗ[ℝ] E n := LinearEquiv.ofIsUnitDet (v := b) (v' := b) (f := (T : E n →ₗ[ℝ] E n))
      (by rw [LinearMap.det_toMatrix b]; exact isUnit_iff_ne_zero.mpr (by rw [hT.1]; exact one_ne_zero))
    have hA_coe : (A : E n →ₗ[ℝ] E n) = (T : E n →ₗ[ℝ] E n) := LinearEquiv.coe_ofIsUnitDet _
    have hA_det : LinearMap.det (A : E n →ₗ[ℝ] E n) = 1 := by rw [hA_coe]; exact hT.1
    have hS_bound : r ^ (n - 1) * surfaceArea (linearImage (A : E n →ₗ[ℝ] E n) (unitBall n)) ≤
        surfaceArea M := by
      have hsub : r • linearImage (A : E n →ₗ[ℝ] E n) (unitBall n) ≤
          linearImage (A : E n →ₗ[ℝ] E n) M := by
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨r • x, hrB_le ⟨x, hx, rfl⟩, map_smul A r x⟩
      have h1 := surfaceArea_mono hsub
      rw [surfaceArea_smul hn1 hr_pos.le, hA_coe] at h1
      exact h1.trans hT.2
    have hspec := surfaceArea_ellipsoid_ge_of_norm hn2 A
    rw [hA_det, abs_one, Real.one_rpow, mul_one] at hspec
    have hT_eq : (A : E n →ₗ[ℝ] E n).toContinuousLinearMap = T := by
      apply ContinuousLinearMap.ext; intro x
      exact congrArg (fun f : E n →ₗ[ℝ] E n => f x) hA_coe
    rw [hT_eq] at hspec
    have hpow_le : ‖T‖ ^ (1 / ((n : ℝ) - 1)) ≤ surfaceArea M / (r ^ (n - 1) * vol (unitBall n)) := by
      rw [le_div_iff₀ (mul_pos (pow_pos hr_pos _) (vol_unitBall_pos n))]
      have hmul := mul_le_mul_of_nonneg_left hspec (pow_nonneg hr_pos.le (n - 1))
      linarith
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg T) _) hpow_le hn1_pos.le
    rw [← Real.rpow_mul (norm_nonneg T), one_div_mul_cancel hn1_pos.ne', Real.rpow_one,
      show ((n : ℝ) - 1) = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hn1]; push_cast; rfl,
      Real.rpow_natCast] at hrpow
    exact hrpow
  have h𝒞_comp : IsCompact 𝒞 := Metric.isCompact_of_isClosed_isBounded h𝒞_closed h𝒞_bdd
  obtain ⟨T₀, hT₀_mem, hT₀_min⟩ := h𝒞_comp.exists_isMinOn ⟨_, hid_mem⟩ hfS_cont.continuousOn
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let ℓ : E n ≃ₗ[ℝ] E n := LinearEquiv.ofIsUnitDet (v := b) (v' := b) (f := (T₀ : E n →ₗ[ℝ] E n))
    (by rw [LinearMap.det_toMatrix b]; exact isUnit_iff_ne_zero.mpr (by rw [hT₀_mem.1]; exact one_ne_zero))
  have hℓ_coe : (ℓ : E n →ₗ[ℝ] E n) = (T₀ : E n →ₗ[ℝ] E n) := LinearEquiv.coe_ofIsUnitDet _
  refine ⟨ℓ, by rw [hℓ_coe]; exact hT₀_mem.1, fun S hSdet => ?_⟩
  let Scomp : E n →L[ℝ] E n := ((S : E n →ₗ[ℝ] E n).comp (ℓ : E n →ₗ[ℝ] E n)).toContinuousLinearMap
  have hcomp_img : linearImage (S : E n →ₗ[ℝ] E n) (linearImage (ℓ : E n →ₗ[ℝ] E n) M) =
      linearImage (Scomp : E n →ₗ[ℝ] E n) M := by
    rw [← linearImage_comp]; rfl
  rw [hcomp_img]
  by_cases hle : fS Scomp ≤ surfaceArea M
  · have hmem : Scomp ∈ 𝒞 := ⟨by
      change LinearMap.det ((S : E n →ₗ[ℝ] E n).comp (ℓ : E n →ₗ[ℝ] E n)) = 1
      rw [LinearMap.det_comp, hSdet, hℓ_coe, hT₀_mem.1, mul_one], hle⟩
    have hmin := hT₀_min hmem
    dsimp only [fS] at hmin; rwa [hℓ_coe]
  · push Not at hle
    have h1 : surfaceArea (linearImage (ℓ : E n →ₗ[ℝ] E n) M) ≤ surfaceArea M := by
      rw [hℓ_coe]; exact hT₀_mem.2
    exact h1.trans hle.le

/-! ### Uniform `C⁰` bounds for minimal surface area positions -/

/-- Single-body diameter bound for a convex body in minimal surface area position with volume
in `[v₀, V₀]`. -/
private lemma supportOnSphere_le_of_minimalPosition_vol_bounds {n : ℕ} (hn2 : 2 ≤ n)
    {v₀ V₀ d_lo r_hi S_max R_E : ℝ}
    (hv₀ : 0 < v₀) (hd_lo : d_lo = v₀ / ((n : ℝ) ^ n * vol (unitBall n)))
    (hr_hi : r_hi = (V₀ / vol (unitBall n)) ^ (1 / (n : ℝ)))
    (hS_max : S_max = ((n : ℝ) * r_hi) ^ (n - 1) * ((n : ℝ) * vol (unitBall n)))
    (hR_E : R_E = (S_max / (vol (unitBall n) * d_lo ^ (((n : ℝ) - 2) / ((n : ℝ) - 1)))) ^ (n - 1))
    {M : ConvexBody (E n)} (hM_int : HasOriginInInterior M)
    (hM_min : IsMinimalPosition surfaceArea M)
    (hM_lo : v₀ ≤ vol M) (hM_hi : vol M ≤ V₀) (u : Sphere n) :
    supportOnSphere M u ≤ 2 * (n : ℝ) * R_E := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hn1 : 1 ≤ n := le_trans (by decide) hn2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2; linarith
  have hVB : 0 < vol (unitBall n) := vol_unitBall_pos n
  have hV₀ : 0 < V₀ := hv₀.trans_le (hM_lo.trans hM_hi)
  have hd_lo_pos : 0 < d_lo := by rw [hd_lo]; exact div_pos hv₀ (mul_pos (pow_pos hn_pos n) hVB)
  have hr_hi_pos : 0 < r_hi := by rw [hr_hi]; exact Real.rpow_pos_of_pos (div_pos hV₀ hVB) _
  have hS_max_pos : 0 < S_max := by
    rw [hS_max]; exact mul_pos (pow_pos (mul_pos hn_pos hr_hi_pos) _) (mul_pos hn_pos hVB)
  have hR_E_pos : 0 < R_E := by
    rw [hR_E]; exact pow_pos (div_pos hS_max_pos (mul_pos hVB (Real.rpow_pos_of_pos hd_lo_pos _))) _
  obtain ⟨c, A, _, _, _, hE_sub, hsub_nE, _⟩ := exists_john_ellipsoid_body hn hM_int
  let E_body := linearImage (A : E n →ₗ[ℝ] E n) (unitBall n)
  have hvolE_eq : vol E_body = |LinearMap.det (A : E n →ₗ[ℝ] E n)| * vol (unitBall n) :=
    vol_linearImage (A : E n →ₗ[ℝ] E n) (unitBall n)
  have hvolE_lo : v₀ / (n : ℝ) ^ n ≤ vol E_body := by
    have h1 := vol_mono hsub_nE
    rw [vol_translate, vol_smul_of_nonneg hn_pos.le] at h1
    exact (div_le_iff₀ (pow_pos hn_pos n)).mpr (by linarith)
  have hvolE_hi : vol E_body ≤ V₀ := by
    have h1 := vol_mono hE_sub; rw [vol_translate] at h1; exact h1.trans hM_hi
  have hdet_ne : LinearMap.det (A : E n →ₗ[ℝ] E n) ≠ 0 := (LinearEquiv.isUnit_det' A).ne_zero
  have habs_pos : 0 < |LinearMap.det (A : E n →ₗ[ℝ] E n)| := abs_pos.mpr hdet_ne
  have hdet_ge : d_lo ≤ |LinearMap.det (A : E n →ₗ[ℝ] E n)| := by
    rw [hd_lo, div_le_iff₀ (mul_pos (pow_pos hn_pos n) hVB)]
    have h1 : v₀ ≤ vol E_body * (n : ℝ) ^ n := (div_le_iff₀ (pow_pos hn_pos n)).mp hvolE_lo
    rw [hvolE_eq] at h1; linarith
  have hdet_le : |LinearMap.det (A : E n →ₗ[ℝ] E n)| ≤ V₀ / vol (unitBall n) :=
    (le_div_iff₀ hVB).mpr (by rw [← hvolE_eq]; exact hvolE_hi)
  -- Construct `T ∈ SL(n)` mapping `E_body` onto `r • B` (`r = |det A|^{1/n}`).
  let r : ℝ := |LinearMap.det (A : E n →ₗ[ℝ] E n)| ^ (1 / (n : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos habs_pos _
  have hr_le : r ≤ r_hi := by
    rw [hr_hi]; exact Real.rpow_le_rpow habs_pos.le hdet_le (div_nonneg zero_le_one hn_pos.le)
  have hr_pow : r ^ n = |LinearMap.det (A : E n →ₗ[ℝ] E n)| := by
    rw [← Real.rpow_natCast r n]
    dsimp only [r]; rw [← Real.rpow_mul habs_pos.le, one_div_mul_cancel hn_pos.ne', Real.rpow_one]
  let Refl : E n ≃ₗ[ℝ] E n :=
    if 0 < LinearMap.det (A : E n →ₗ[ℝ] E n) then LinearEquiv.refl ℝ (E n)
    else firstCoordReflection hn
  have hRefl_det : LinearMap.det (Refl : E n →ₗ[ℝ] E n) =
      if 0 < LinearMap.det (A : E n →ₗ[ℝ] E n) then 1 else -1 := by
    dsimp only [Refl]; split_ifs
    · exact LinearMap.det_id
    · exact firstCoordReflection_det hn
  have hRefl_ball : linearImage (Refl : E n →ₗ[ℝ] E n) (unitBall n) = unitBall n := by
    dsimp only [Refl]; split_ifs
    · exact linearImage_id (unitBall n)
    · exact firstCoordReflection_unitBall hn
  let scaleEquiv : E n ≃ₗ[ℝ] E n :=
    LinearEquiv.ofLinearMap (r • LinearMap.id) (r⁻¹ • LinearMap.id)
      (by ext x; simp [smul_smul, mul_inv_cancel₀ hr_pos.ne'])
      (by ext x; simp [smul_smul, inv_mul_cancel₀ hr_pos.ne'])
  let T : E n ≃ₗ[ℝ] E n := A.symm.trans (Refl.trans scaleEquiv)
  have hT_det : LinearMap.det (T : E n →ₗ[ℝ] E n) = 1 := by
    change LinearMap.det ((scaleEquiv : E n →ₗ[ℝ] E n).comp
      ((Refl : E n →ₗ[ℝ] E n).comp (A.symm : E n →ₗ[ℝ] E n))) = 1
    rw [LinearMap.det_comp, LinearMap.det_comp]
    have hscale_det : LinearMap.det (scaleEquiv : E n →ₗ[ℝ] E n) = r ^ n := by
      change LinearMap.det (r • (LinearMap.id : E n →ₗ[ℝ] E n)) = r ^ n
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
    rw [hscale_det, hr_pow, hRefl_det, det_symm_eq_inv]
    split_ifs with hpos
    · rw [abs_of_pos hpos, one_mul, mul_inv_cancel₀ hpos.ne']
    · have hneg : LinearMap.det (A : E n →ₗ[ℝ] E n) < 0 := lt_of_le_of_ne (not_lt.mp hpos) hdet_ne
      rw [abs_of_neg hneg]; field_simp [hdet_ne]
  have hTE : linearImage (T : E n →ₗ[ℝ] E n) E_body = r • unitBall n := by
    have h1 : linearImage (A.symm : E n →ₗ[ℝ] E n) E_body = unitBall n := by
      dsimp only [E_body]; rw [← linearImage_comp]
      have : (A.symm : E n →ₗ[ℝ] E n).comp (A : E n →ₗ[ℝ] E n) = LinearMap.id := by ext x; simp
      rw [this, linearImage_id]
    have h2 : linearImage (T : E n →ₗ[ℝ] E n) E_body =
        linearImage (scaleEquiv : E n →ₗ[ℝ] E n)
          (linearImage (Refl : E n →ₗ[ℝ] E n) (linearImage (A.symm : E n →ₗ[ℝ] E n) E_body)) := by
      ext y; simp [T, linearImage, Set.image_image]
    rw [h2, h1, hRefl_ball]
    ext y; change y ∈ (fun x : E n => r • x) '' (unitBall n : Set (E n)) ↔ y ∈ r • (unitBall n : Set (E n))
    simp [Set.mem_smul_set]
  have hSE_le : surfaceArea E_body ≤ S_max := by
    have h1 : surfaceArea E_body ≤ surfaceArea M := by
      rw [← surfaceArea_translate M (-c)]; exact surfaceArea_mono hE_sub
    have h2 : surfaceArea M ≤ surfaceArea (linearImage (T : E n →ₗ[ℝ] E n) M) :=
      hM_min T hT_det
    have h3 : surfaceArea (linearImage (T : E n →ₗ[ℝ] E n) M) =
        surfaceArea (linearImage (T : E n →ₗ[ℝ] E n) (translate M (-c))) := by
      rw [← translate_linearImage T M c, surfaceArea_translate]
    have hsub_ball : linearImage (T : E n →ₗ[ℝ] E n) (translate M (-c)) ≤ ((n : ℝ) * r) • unitBall n := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hzE, rfl⟩ := hsub_nE hx
      have hTz : T z ∈ r • unitBall n := by rw [← hTE]; exact ⟨z, hzE, rfl⟩
      obtain ⟨w, hwB, hwz⟩ := hTz
      refine ⟨w, hwB, ?_⟩
      change ((n : ℝ) * r) • w = T ((n : ℝ) • z)
      rw [map_smul, ← hwz, mul_smul]
    have h4 : surfaceArea (linearImage (T : E n →ₗ[ℝ] E n) (translate M (-c))) ≤
        surfaceArea (((n : ℝ) * r) • unitBall n) := surfaceArea_mono hsub_ball
    have h5 : surfaceArea (((n : ℝ) * r) • unitBall n) ≤ S_max := by
      rw [surfaceArea_smul_unitBall hn1 (mul_nonneg hn_pos.le hr_pos.le), hS_max]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg hn_pos.le hr_pos.le) (mul_le_mul_of_nonneg_left hr_le hn_pos.le) _)
        (mul_nonneg hn_pos.le hVB.le)
    linarith
  have hA_norm : ‖(A : E n →ₗ[ℝ] E n).toContinuousLinearMap‖ ≤ R_E := by
    have hspec := surfaceArea_ellipsoid_ge_of_norm hn2 A
    have hexp_nn : 0 ≤ ((n : ℝ) - 2) / ((n : ℝ) - 1) := by
      have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2
      exact div_nonneg (by linarith) hn1_pos.le
    have hdet_pow : d_lo ^ (((n : ℝ) - 2) / ((n : ℝ) - 1)) ≤
        |LinearMap.det (A : E n →ₗ[ℝ] E n)| ^ (((n : ℝ) - 2) / ((n : ℝ) - 1)) :=
      Real.rpow_le_rpow hd_lo_pos.le hdet_ge hexp_nn
    have hlow : vol (unitBall n) * d_lo ^ (((n : ℝ) - 2) / ((n : ℝ) - 1)) *
        ‖(A : E n →ₗ[ℝ] E n).toContinuousLinearMap‖ ^ (1 / ((n : ℝ) - 1)) ≤ S_max :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdet_pow hVB.le)
        (Real.rpow_nonneg (norm_nonneg _) _)).trans (hspec.trans hSE_le)
    have hdiv : ‖(A : E n →ₗ[ℝ] E n).toContinuousLinearMap‖ ^ (1 / ((n : ℝ) - 1)) ≤
        S_max / (vol (unitBall n) * d_lo ^ (((n : ℝ) - 2) / ((n : ℝ) - 1))) :=
      (le_div_iff₀ (mul_pos hVB (Real.rpow_pos_of_pos hd_lo_pos _))).mpr (by linarith)
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hdiv hn1_pos.le
    rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hn1_pos.ne', Real.rpow_one] at hrpow
    have hcast : (S_max / (vol (unitBall n) * d_lo ^ (((n : ℝ) - 2) / ((n : ℝ) - 1)))) ^ ((n : ℝ) - 1) = R_E := by
      rw [hR_E, ← Real.rpow_natCast, Nat.cast_sub hn1]; push_cast; rfl
    exact hrpow.trans_eq hcast
  have hE_norm : ∀ z ∈ E_body, ‖z‖ ≤ R_E := by
    rintro _ ⟨x, hx, rfl⟩
    have hx1 : ‖x‖ ≤ 1 := by rwa [coe_unitBall, Metric.mem_closedBall, dist_zero_right] at hx
    calc ‖A x‖ = ‖(A : E n →ₗ[ℝ] E n).toContinuousLinearMap x‖ := rfl
      _ ≤ ‖(A : E n →ₗ[ℝ] E n).toContinuousLinearMap‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ x
      _ ≤ R_E * 1 := mul_le_mul hA_norm hx1 (norm_nonneg x) hR_E_pos.le
      _ = R_E := mul_one _
  have hc_norm : ‖c‖ ≤ (n : ℝ) * R_E := by
    have h0_mem : -c ∈ translate M (-c) := by
      rw [mem_translate, sub_neg_eq_add, neg_add_cancel]; exact interior_subset hM_int
    obtain ⟨z, hzE, hzc⟩ := hsub_nE h0_mem
    have : ‖c‖ = ‖(n : ℝ) • z‖ := by rw [← norm_neg, ← hzc]
    rw [this, norm_smul, Real.norm_of_nonneg hn_pos.le]
    exact mul_le_mul_of_nonneg_left (hE_norm z hzE) hn_pos.le
  rw [supportOnSphere, supportFn_le_iff]
  intro x hxM
  have hxc_mem : x - c ∈ translate M (-c) := by
    rw [mem_translate, sub_neg_eq_add, sub_add_cancel]; exact hxM
  obtain ⟨z, hzE, hzx⟩ := hsub_nE hxc_mem
  have hxc_norm : ‖x - c‖ ≤ (n : ℝ) * R_E := by
    rw [← hzx, norm_smul, Real.norm_of_nonneg hn_pos.le]
    exact mul_le_mul_of_nonneg_left (hE_norm z hzE) hn_pos.le
  have hx_norm : ‖x‖ ≤ 2 * (n : ℝ) * R_E := by
    have htri : ‖x‖ ≤ ‖x - c‖ + ‖c‖ := by simpa using norm_add_le (x - c) c
    linarith
  calc ⟪x, u.1⟫ ≤ ‖x‖ * ‖u.1‖ := real_inner_le_norm x u.1
    _ = ‖x‖ := by rw [mem_sphere_zero_iff_norm.mp u.2, mul_one]
    _ ≤ 2 * (n : ℝ) * R_E := hx_norm

/-- Uniform `C⁰` support-function bounds for a sequence of convex bodies `M i ∈ 𝒦_o` in minimal
surface area position with Santaló point at `0` and uniform positive volume bounds. -/
theorem minimalPosition_C0_bounds {n : ℕ} (hn2 : 2 ≤ n)
    {M : ℕ → ConvexBody (E n)} {v₀ V₀ : ℝ} (hv₀ : 0 < v₀)
    (hM_int : ∀ i, HasOriginInInterior (M i))
    (hM_cent : ∀ i, SatisfiesCentroidCond (-(n : ℝ)) (PosContSphere.one n) (M i))
    (hM_min : ∀ i, IsMinimalPosition surfaceArea (M i))
    (hM_vol : ∀ i, v₀ ≤ vol (M i) ∧ vol (M i) ≤ V₀) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      ∀ i (u : Sphere n), a ≤ supportOnSphere (M i) u ∧ supportOnSphere (M i) u ≤ b := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hn2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hVB : 0 < vol (unitBall n) := vol_unitBall_pos n
  have hV₀ : 0 < V₀ := hv₀.trans_le ((hM_vol 0).1.trans (hM_vol 0).2)
  set d_lo : ℝ := v₀ / ((n : ℝ) ^ n * vol (unitBall n)) with hd_lo
  set r_hi : ℝ := (V₀ / vol (unitBall n)) ^ (1 / (n : ℝ)) with hr_hi
  set S_max : ℝ := ((n : ℝ) * r_hi) ^ (n - 1) * ((n : ℝ) * vol (unitBall n)) with hS_max
  set R_E : ℝ := (S_max / (vol (unitBall n) * d_lo ^ (((n : ℝ) - 2) / ((n : ℝ) - 1)))) ^ (n - 1) with hR_E
  have hd_lo_pos : 0 < d_lo := div_pos hv₀ (mul_pos (pow_pos hn_pos n) hVB)
  have hr_hi_pos : 0 < r_hi := Real.rpow_pos_of_pos (div_pos hV₀ hVB) _
  have hS_max_pos : 0 < S_max := mul_pos (pow_pos (mul_pos hn_pos hr_hi_pos) _) (mul_pos hn_pos hVB)
  have hR_E_pos : 0 < R_E := pow_pos (div_pos hS_max_pos (mul_pos hVB (Real.rpow_pos_of_pos hd_lo_pos _))) _
  set b : ℝ := 2 * (n : ℝ) * R_E
  have hb_pos : 0 < b := by positivity
  have hM_upper : ∀ i (u : Sphere n), supportOnSphere (M i) u ≤ b := fun i u =>
    supportOnSphere_le_of_minimalPosition_vol_bounds hn2 hv₀ hd_lo hr_hi hS_max hR_E
      (hM_int i) (hM_min i) (hM_vol i).1 (hM_vol i).2 u
  obtain ⟨a, ha_pos, hM_lower⟩ := exists_lower_bound_of_entropy_origin hn2 (p := -(n : ℝ))
    (by linarith) (PosContSphere.one n) (Or.inl (by linarith)) hv₀ hb_pos
    hM_int hM_cent (fun i => (hM_vol i).1) hM_upper
  let e₀ : Sphere n := ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp⟩
  exact ⟨a, b, ha_pos, (hM_lower 0 e₀).trans (hM_upper 0 e₀),
    fun i u => ⟨hM_lower i u, hM_upper i u⟩⟩

/-! ### Complete construction of `AffineCurvatureContext` parameterized solely by `[MP]` -/

/-- **[MP] (Marini–De Philippis, Kodai Math. J. 2014)**: the only fixed points `Λ L = L`
of the affine curvature image operator (`p = -n, φ ≡ 1`) with Santaló point at `0` are
origin-centered ellipsoids `A(B)` (`A ∈ GL(n)`). -/
def MPFixedPointEllipsoid {n : ℕ} (hn2 : 2 ≤ n) : Prop :=
  ∀ {L : ConvexBody (E n)},
    HasOriginInInterior L →
    SatisfiesCentroidCond (-(n : ℝ)) (PosContSphere.one n) L →
    (curvatureImageOp_non_even hn2 (p := -(n : ℝ)) (by linarith) (PosContSphere.one n)).op L = L →
    ∃ A : E n ≃ₗ[ℝ] E n, L = linearImage (A : E n →ₗ[ℝ] E n) (unitBall n)

/-- **Unconditional `AffineCurvatureContext`**, parameterized solely by `[MP]`
(`MPFixedPointEllipsoid hn2`): every geometric and analytic field is proved unconditionally. -/
def affineCurvatureContext {n : ℕ} (hn2 : 2 ≤ n) (hMP : MPFixedPointEllipsoid hn2) :
    AffineCurvatureContext hn2 (mixedVolumeContext hn2)
      (curvatureImageOp_non_even hn2 (p := -(n : ℝ)) (by linarith) (PosContSphere.one n)) where
  surfaceArea := surfaceArea
  surfaceArea_cont := surfaceArea_cont
  isoperimetric_ball_of_eq := isoperimetric_ball_of_eq hn2
  exists_minimalPosition := exists_minimalPosition hn2
  minimalPosition_C0_bounds := minimalPosition_C0_bounds hn2
  santalo_sl_invariant := santalo_sl_invariant hn2
  affine_equivariance := affine_equivariance hn2
  cont_op := curvatureImage_continuous_non_even hn2 (p := -(n : ℝ)) (by linarith) (PosContSphere.one n)
  mp_fixed_point_ellipsoid := hMP

end

end CurvatureImageIterations
