import CurvatureImageIterations

/-!
After the build, run `lake env lean Verify.lean` from the repository root.
Check every source module and declaration, including private declarations.
The reports below list axiom dependencies of selected results.
-/

open Lean

private def sourceModules : IO NameSet := do
  let mut modules : NameSet := {}
  unless ← System.FilePath.pathExists "CurvatureImageIterations.lean" do
    throw <| IO.userError "Run Verify.lean in the project directory."
  modules := modules.insert `CurvatureImageIterations
  for path in (← System.FilePath.walkDir "CurvatureImageIterations") do
    if path.extension == some "lean" then
      let stem := String.intercalate "." (path.withExtension "").components
      modules := modules.insert stem.toName
  return modules

private def isProjectModule (m : Name) : Bool :=
  (`CurvatureImageIterations).isPrefixOf m

private def standardAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

/- Lean generates runtime implementations for recursive definitions and for
   constructor indices. The audit checks their axiom dependencies too. -/
private def isRuntimeImpl (env : Environment) (ci : ConstantInfo) : Bool := Id.run do
  let .defnInfo d := ci | return false
  if let some p := Compiler.isUnsafeRecName? d.name then
    let some original := env.find? p | return false
    return ci.isPartial && !original.isUnsafe && !original.isPartial
  let .str p "_impl" := d.name | return false
  return ci.isUnsafe && (isCtorIdxCore? env p).isSome && Compiler.getImplementedBy? env p == some d.name &&
    d.value.getUsedConstants.contains `getObjTagNat

run_cmd do
  let env ← getEnv
  let sources ← sourceModules
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  let mut modules : Nat := 0
  let mut used : NameSet := {}
  for m in env.header.moduleNames do
    unless isProjectModule m do continue
    unless sources.contains m do throwError "Imported module {m} has no source"
    let some i := env.getModuleIdx? m | throwError "Missing module {m}"
    modules := modules + 1
    for ci in env.header.moduleData[i.toNat]!.constants do
      let n := ci.name
      if let .axiomInfo _ := ci then throwError "Project axiom {n}"
      if ci.isUnsafe || ci.isPartial then
        unless isRuntimeImpl env ci do throwError "Unsafe or partial declaration {n}"
        logInfo m!"Lean generated the runtime implementation {n}."
      if ci.type.hasSorry || (ci.value? true).any Expr.hasSorry then
        throwError "Incomplete declaration {n}"
      for ax in (← collectAxioms n) do
        unless standardAxioms.contains ax do throwError "Unexpected axiom {ax} in {n}"
        used := used.insert ax
      decls := decls + 1
      if ci.isTheorem then thms := thms + 1
  unless thms > 0 do throwError "No theorems found"
  logInfo m!"Checked {decls} declarations, including {thms} theorems, in {modules} modules."
  logInfo m!"Axioms used by the library: {used.toList}"
  for m in sources do
    unless (env.getModuleIdx? m).isSome do logError m!"Source module {m} was not imported"

open CurvatureImageIterations

-- Support functions & Hausdorff metric
#print axioms mem_iff_forall_inner_le_supportOnSphere
#print axioms abs_supportOnSphere_sub_le_dist
#print axioms dist_le_of_abs_supportOnSphere_sub_le
#print axioms tendsto_iff_uniform_supportOnSphere
#print axioms continuous_linearImage
#print axioms isOriginSymmetric_of_tendsto

-- Volume, Blaschke selection, polar volume, antipodal invariance, translation uniqueness
#print axioms tendsto_vol_of_tendsto
#print axioms blaschke_selection
#print axioms vol_polarBody
#print axioms measurePreserving_antipode
#print axioms satisfiesCentroidCond_of_even_symmetric
#print axioms unique_translation_integral_zero
#print axioms satisfiesCentroidCond_of_tendsto
#print axioms tendsto_of_subseq_tendsto_eq

-- Functionals, Eq. (3.4), Eq. (3.5), Introduction affine identities
#print axioms functionalA_smul
#print axioms key_identity
#print axioms affineSurfaceArea_image_pow
#print axioms holder_jensen_le
#print axioms holder_ge
#print axioms affineSurfaceArea_pow_le
#print axioms functionalA_le_of_supportOnSphere_ge
#print axioms exists_const_functionalA_le_one
#print axioms functionalB_zero_le_of_blaschke_santalo

-- Curvature image operator, Eq. (3.3), Lemma 3.5, affine estimates
#print axioms curvatureImage_unique
#print axioms vol_curvatureImage_le
#print axioms vol_curvatureImage_eq_iff
#print axioms fixed_point_solves_lp_minkowski
#print axioms lemma_3_3_part1
#print axioms lemma_3_3_part2_ne_zero
#print axioms lemma_3_3_part2_zero
#print axioms lemma_3_3_part3_ne_zero
#print axioms lemma_3_3_part3_zero
#print axioms uniform_volume_bounds_general
#print axioms affine_isoperimetric_ineq
#print axioms affineSurfaceArea_le_image
#print axioms volume_product_iterate_step
#print axioms affine_iterate_volume_bounds

-- Parameterized Theorem 1.1 (all parts) & minimal-position ellipsoid theorem
#print axioms tendsto_functionalA_and_vol_ratio
#print axioms subseq_limit_is_fixed_point
#print axioms theorem_1_1_part1_even
#print axioms theorem_1_1_part1_non_even
#print axioms theorem_1_1_part2
#print axioms firstCoordReflection_det
#print axioms ellipsoid_minimalPosition_is_ball
#print axioms volume_product_le_of_santalo_zero
#print axioms tendsto_vol_ratio_of_volume_product
#print axioms theorem_1_1_part3

-- Concrete ball computations & non-vacuity
#print axioms polarBody_smul_unitBall
#print axioms blaschke_santalo_eq_ball
#print axioms curvatureImageFn_ball
#print axioms holder_jensen_eq_ball
#print axioms affine_isoperimetric_eq_ball
#print axioms ball_satisfies_assumption

-- Foundational convex geometry: Mixed volumes, surface area, Urysohn, Minkowski existence
#print axioms mixedVolumeContext
#print axioms surfaceArea_cont
#print axioms isoperimetric_ball_of_eq
#print axioms tendsto_integral_areaMeasure
#print axioms areaMeasure_eq_withDensity_of_hasCurvatureFn
#print axioms hasCurvatureFn_of_areaMeasure_eq
#print axioms urysohn_ineq
#print axioms integral_max_inner_zero_toSphere
#print axioms minkowski_existence
#print axioms minkowski_existence_even

-- Busemann's theorem, boundary divergence, anisotropic & isotropic entropy points, operators
#print axioms measurePreserving_sphere_of_linearIsometryEquiv
#print axioms exists_outerNormal_inward_mem_interior
#print axioms lintegral_norm_sub_rpow_eq_top
#print axioms satisfiesCentroidCond_of_isLocalExtremum_rpow
#print axioms satisfiesCentroidCond_of_isLocalMin_log
#print axioms negEnergy_eq_top_of_not_mem_interior
#print axioms exists_entropyPoint_anisotropic
#print axioms tendsto_entropyPoint_anisotropic
#print axioms negEnergy_neg_n_one
#print axioms negEnergy_min_at_zero
#print axioms santalo_zero_iff_centroid
#print axioms exists_entropyPoint_isotropic
#print axioms tendsto_entropyPoint_isotropic
#print axioms curvatureImageOp_non_even
#print axioms curvatureImageOp_isotropic
#print axioms curvatureImageEven
#print axioms curvatureImageEven_spec

-- General Blaschke–Santaló & [AGN, Theorem 9.2]
#print axioms blaschke_santalo
#print axioms agn_theorem_9_2

-- [Ivaki2016, Thm. 7.4 & 7.6]: C⁰ estimates and Hausdorff continuity of curvature image operators
#print axioms exists_lower_bound_of_entropy_origin
#print axioms ivaki2016_c0_estimate_non_even
#print axioms ivaki2016_c0_estimate_isotropic
#print axioms ivaki2016_c0_estimate_even
#print axioms curvatureImage_continuous_non_even
#print axioms curvatureImage_continuous_isotropic
#print axioms curvatureImageEven_continuous

-- SL(n)-equivariance [Lutwak90], Petty minimal surface area position [Petty61], & C⁰ bounds
#print axioms santalo_sl_invariant
#print axioms affine_equivariance
#print axioms two_mul_vol_le_width_mul_surfaceArea
#print axioms surfaceArea_ellipsoid_ge_of_norm
#print axioms exists_minimalPosition
#print axioms minimalPosition_C0_bounds
#print axioms affineCurvatureContext

-- Gnomonic Monge–Ampère measure equation & Caffarelli C¹ / C¹·¹ / C^∞_+ regularity
#print axioms mongeAmpereMeasure_gnomonicSupportFn_eq
#print axioms mongeAmpereMeasure_gnomonicSupportFn_lp
#print axioms unique_outerNormal_of_hasCurvatureFn
#print axioms unique_supportPoint_of_hasCurvatureFn
#print axioms contDiff_one_gnomonicSupportFn
#print axioms exists_holderOnWith_gradient_gnomonicSupportFn
#print axioms exists_quad_upper_of_near_quadratic_mongeAmpere
#print axioms exists_global_lipschitz_grad_gnomonicSupportFn
#print axioms contDiff_infty_gnomonicSupportFn_lp
#print axioms isSmoothStrictlyConvex_and_gaussCurvature_of_lp_minkowski

-- Unconditional [MP] ellipsoid classification & [BCD] ball uniqueness (-n < p < 1, all n ≥ 2)
#print axioms mp_fixed_point_ellipsoid
#print axioms eq_smul_unitBall_of_tangential_grad_zero
#print axioms bcd_ball_uniqueness_unit_two
#print axioms eqOn_const_of_bcdOp_nonneg_of_isMaxOn_ball
#print axioms eq_const_of_bcdOp_nonneg
#print axioms exists_orth_diag_hessian
#print axioms log_det_hessian_derivs_at_zero
#print axioms bcdOp_bcdZ_at_northPole
#print axioms bcd_uniqueness_unit_le_half
#print axioms bcd_uniqueness_unit_gt_half
#print axioms bcd_ball_uniqueness

-- Theorem 1.1 and the affine estimates in the introduction
#print axioms ivaki_theorem_1_1_part1_even
#print axioms ivaki_theorem_1_1_part1_non_even
#print axioms ivaki_theorem_1_1_part2
#print axioms ivaki_theorem_1_1_part3
#print axioms ivaki_theorem_1_1_part3_of_santalo_zero
#print axioms ivaki_affine_isoperimetric_ineq
#print axioms ivaki_affineSurfaceArea_le_image
#print axioms ivaki_volume_product_iterate_step
#print axioms ivaki_affine_iterate_volume_bounds
