# Formalization of `arXiv:1911.04534v2`

> **Version formalized** · [arXiv:1911.04534v2](https://arxiv.org/abs/1911.04534v2) (16 March 2020). The theorem numbers, equation numbers and notes refer to that preprint.

Lean 4 (`v4.37.0`) formalization of *Iterations of curvature images* by Mohammad N. Ivaki.

[Architecture](#architecture) · [Source Correspondence](#source-correspondence) · [Formalization Notes](#formalization-notes) · [Build and Verification](#build-and-verification)

## Source & Attribution

- **Title** · *Iterations of curvature images*
- **Author** · Mohammad N. Ivaki
- **Source** · [arXiv:1911.04534v2](https://arxiv.org/abs/1911.04534v2) · *Mathematika* **66** (2020), 640–648 · [DOI 10.1112/mtk.12037](https://doi.org/10.1112/mtk.12037)
- **Source paper license** · The preprint carries the [arXiv distribution license](https://arxiv.org/licenses/nonexclusive-distrib/1.0/). The [journal article](https://londmathsoc.onlinelibrary.wiley.com/doi/10.1112/mtk.12037) carries the publisher’s copyright notice.
- **Adaptation** · The Lean proofs and this guide were prepared with AI assistance. The [formalization notes](#formalization-notes) explain where the Lean statements or proofs differ from the source.
- **Formalization license** · The repository specifies no separate license for the Lean code.

## Architecture

[CurvatureImageIterations.lean](CurvatureImageIterations.lean) imports the project. The statements and proofs use convex bodies, mixed volumes, area measures and Monge–Ampère regularity built on mathlib, PaperLib and TauCeti. The [project metadata](formalization.yaml) identifies the source version and lists the Lean declarations.

- [ConvexGeometry](CurvatureImageIterations/ConvexGeometry). Support functions, Hausdorff distance, Blaschke selection, mixed volumes, Minkowski existence, Busemann’s theorem, entropy points, Blaschke–Santaló and `[AGN, Thm. 9.2]`.
- [Functionals](CurvatureImageIterations/Functionals). The functionals $\mathcal A_p^\varphi$, $\mathcal B_p^\varphi$, $\Omega_p^\varphi$ and $\Omega$, Eq. (3.4), Hölder/Jensen Eq. (3.5) and the $p=0$ Blaschke–Santaló bound.
- [Operators](CurvatureImageIterations/Operators). Curvature image operators $\Lambda_p^\varphi$, Lemma 3.3, uniform $C^0$ estimates and Hausdorff continuity (`[Ivaki2016]`), $\mathrm{SL}(n)$-equivariance (`[Lutwak90]`) and minimal surface area position (`[Petty61]`).
- [PDE](CurvatureImageIterations/PDE). Gnomonic Monge–Ampère measure equation, Caffarelli strict convexity, $C^{1,\alpha}$, $C^{1,1}$, $C^{2,\alpha}$ and $C_+^\infty$ regularity, Marini–De Philippis ellipsoid classification (`[MP]`) and Brendle–Choi–Daskalopoulos ball uniqueness (`[BCD]`).
- [Theorems](CurvatureImageIterations/Theorems). Section 4 convergence arguments, minimal-position ellipsoid reduction and the unconditional proofs of Theorem 1.1 (1)–(3) and the Introduction affine estimates.
- [Examples](CurvatureImageIterations/Examples). Explicit Euclidean ball calculations and equality checks.

## Source Correspondence

The declarations below belong to the namespace `CurvatureImageIterations`. The numbering follows `arXiv:1911.04534v2`.

<details>
<summary>Main declarations and hypotheses</summary>

- [Theorem 1.1 (1), even case](CurvatureImageIterations/Theorems/UnconditionalMain.lean). Unconditional subsequential Hausdorff convergence of $\lbrace(\Lambda_p^\varphi)^i K\rbrace_i$ for $n\ge 2$, $-n<p<1$, even $\varphi\in C_e^+(\mathbb{S}^{n-1})$ and $K\in\mathcal K_e\cap\mathcal K_o$ to a fixed point solving $\varphi h_L^{1-p} f_L=c$. `ivaki_theorem_1_1_part1_even`.
- [Theorem 1.1 (1), non-even case](CurvatureImageIterations/Theorems/UnconditionalMain.lean). Unconditional subsequential Hausdorff convergence for $n\ge 2$, $-n<p\le -n+1$, $\varphi\in C^+(\mathbb{S}^{n-1})$ and $K\in\mathcal K_o$ satisfying Eq. (3.2). `ivaki_theorem_1_1_part1_non_even`.
- [Theorem 1.1 (2)](CurvatureImageIterations/Theorems/UnconditionalMain.lean). Unconditional full-sequence Hausdorff convergence of $\lbrace\Lambda_p^i K\rbrace_i$ to a unique origin-centered ball $r_0 B$ for $n\ge 2$, $-n<p<1$, $\varphi\equiv 1$ and $K\in\mathcal K_o$ satisfying Eq. (3.2), with no origin-symmetry assumption. `ivaki_theorem_1_1_part2`.
- [Theorem 1.1 (3)](CurvatureImageIterations/Theorems/UnconditionalMain.lean). Unconditional full-sequence $\mathrm{SL}(n)$-normalized Hausdorff convergence $\lbrace\ell_i \Lambda^i K\rbrace_i\to r_0 B$ for $p=-n$, $n\ge 2$ and $K\in\mathcal K_o$ with Santaló point at the origin. `ivaki_theorem_1_1_part3`.
- [Introduction affine estimates](CurvatureImageIterations/Theorems/UnconditionalMain.lean). Unconditional $p=-n$ affine isoperimetric inequality, monotonicity of affine surface area $\Omega(K)\le\Omega(\Lambda K)$, volume-product monotonicity along $\Lambda^i K$ and inductive volume bounds. `ivaki_affine_isoperimetric_ineq`, `ivaki_affineSurfaceArea_le_image`, `ivaki_volume_product_iterate_step`, `ivaki_affine_iterate_volume_bounds`.

</details>

<details>
<summary>§1–§2 · Convex bodies, mixed volumes, Minkowski existence and Blaschke–Santaló</summary>

- [Support functions and Hausdorff distance](CurvatureImageIterations/ConvexGeometry/SupportFunction.lean). Support function recovery $x\in K\iff \forall u\in\mathbb{S}^{n-1},\, \langle x,u\rangle\le h_K(u)$, Hausdorff distance isometry $d_H(K,L)=\sup_{\mathbb{S}^{n-1}}\lvert h_K-h_L\rvert$, continuity of linear images and stability of origin-symmetry. `mem_iff_forall_inner_le_supportOnSphere`, `abs_supportOnSphere_sub_le_dist`, `dist_le_of_abs_supportOnSphere_sub_le`, `tendsto_iff_uniform_supportOnSphere`, `continuous_linearImage`, `isOriginSymmetric_of_tendsto`.
- [Volume, polar bodies and Blaschke selection](CurvatureImageIterations/ConvexGeometry/VolumeAndBlaschke.lean). Hausdorff continuity of volume, Blaschke selection theorem, polar volume formula $V(K^\ast)=\frac{1}{n}\int_{\mathbb{S}^{n-1}}h_K^{-n}\,d\sigma$, antipodal invariance and translation uniqueness for Eq. (3.2). `tendsto_vol_of_tendsto`, `blaschke_selection`, `vol_polarBody`, `measurePreserving_antipode`, `unique_translation_integral_zero`, `satisfiesCentroidCond_of_tendsto`.
- [Mixed volumes, surface area and Urysohn](CurvatureImageIterations/ConvexGeometry/MixedVolumeBridge.lean). Instantiation of `MixedVolumeContext` (Minkowski mixed volume inequality, equality case and uniqueness), continuity of surface area, isoperimetric equality case, weak convergence of area measures and Urysohn’s inequality. `mixedVolumeContext`, `surfaceArea_cont`, `isoperimetric_ball_of_eq`, `tendsto_integral_areaMeasure`, `areaMeasure_eq_withDensity_of_hasCurvatureFn`, `urysohn_ineq`.
- [Minkowski existence theorem](CurvatureImageIterations/ConvexGeometry/MinkowskiExistence.lean). Existence of $K\in\mathcal K_o$ (and $K\in\mathcal K_e\cap\mathcal K_o$ for even $g$) with prescribed positive continuous curvature function $g$ satisfying $\int_{\mathbb{S}^{n-1}} u\,g(u)\,d\sigma=0$. `minkowski_existence`, `minkowski_existence_even`.
- [Blaschke–Santaló and `[AGN, Thm. 9.2]`](CurvatureImageIterations/ConvexGeometry/BlaschkeSantalo.lean). General (non-symmetric) Blaschke–Santaló inequality $V(L)V((L-s)^\ast)\le V(B)^2$ via Steiner symmetrization and `[AGN, Thm. 9.2]` ($\mathcal A_p^1(L-e)\le\mathcal A_p^1(B)$ for $-n\le p$, $p\ne 0$). `blaschke_santalo`, `agn_theorem_9_2`.

</details>

<details>
<summary>§3 · Functionals, entropy points, curvature image operators and Lemma 3.3</summary>

- [Busemann’s theorem and boundary divergence](CurvatureImageIterations/ConvexGeometry/BusemannAndDivergence.lean). Orthogonal invariance of $\sigma$, Busemann’s theorem on interior rays from supporting hyperplanes and boundary divergence of $h_{M-x}^p$ for $p\le -n+1$. `measurePreserving_sphere_of_linearIsometryEquiv`, `exists_outerNormal_inward_mem_interior`, `lintegral_norm_sub_rpow_eq_top`.
- [Entropy points and unconditional curvature image operators](CurvatureImageIterations/ConvexGeometry/EntropyPoint.lean). Existence, uniqueness and Hausdorff continuity of anisotropic ($p\le -n+1$) and isotropic ($p<1$) entropy points (`[Ivaki2016, Lem. 3.1]`), plus construction of $\Lambda_p^\varphi$ in all three regimes of Assumption 3.1. `exists_entropyPoint_anisotropic`, `tendsto_entropyPoint_anisotropic`, `exists_entropyPoint_isotropic`, `tendsto_entropyPoint_isotropic`, `curvatureImageOp_non_even`, `curvatureImageOp_isotropic`, `curvatureImageEven`. See also [IsotropicEntropyAndOp](CurvatureImageIterations/ConvexGeometry/IsotropicEntropyAndOp.lean).
- [Definition 3.2, Eq. (3.4) and Eq. (3.5)](CurvatureImageIterations/Functionals/HolderJensen.lean). Scale invariance of $\mathcal A_p^\varphi$, $\mathcal B_p^\varphi$, $\Omega_p^\varphi$ and $\Omega$, key identity Eq. (3.4), Hölder/Jensen Eq. (3.5) for all $p\ne 1$ and the $p=0$ Blaschke–Santaló bound. `functionalA`, `functionalB`, `functionalOmega`, `affineSurfaceArea`, `key_identity`, `holder_jensen_le`, `holder_ge`, `functionalB_zero_le_of_blaschke_santalo`.
- [Assumption 3.1, Eq. (3.3) and Lemma 3.3](CurvatureImageIterations/Operators/CurvatureImage.lean). Uniqueness of $\Lambda_p^\varphi$, volume monotonicity $V(\Lambda_p^\varphi K)\le V(K)$ with equality iff fixed point, fixed points solving Eq. (1.1) and Lemma 3.3 (parts 1–3). `curvatureImage_unique`, `vol_curvatureImage_le`, `vol_curvatureImage_eq_iff`, `fixed_point_solves_lp_minkowski`, `lemma_3_3_part1`, `lemma_3_3_part2_ne_zero`, `lemma_3_3_part2_zero`, `lemma_3_3_part3_ne_zero`, `lemma_3_3_part3_zero`, `uniform_volume_bounds_general`.
- [Uniform support estimates and continuity](CurvatureImageIterations/Operators/C0EstimatesAndContinuity.lean). Uniform $C^0$ bounds and Hausdorff continuity (`[Ivaki2016, Thm. 7.4 & 7.6]`) for all three regimes of Assumption 3.1. `exists_lower_bound_of_entropy_origin`, `ivaki2016_c0_estimate_non_even`, `ivaki2016_c0_estimate_isotropic`, `ivaki2016_c0_estimate_even`, `curvatureImage_continuous_non_even`, `curvatureImage_continuous_isotropic`, `curvatureImageEven_continuous`.

</details>

<details>
<summary>§4 · Convergence, minimal surface area position and concrete ball checks</summary>

- [SL(n)-equivariance and minimal surface area position](CurvatureImageIterations/Operators/AffineGeometry.lean). $\mathrm{SL}(n)$-invariance of the Santaló point, $\mathrm{SL}(n)$-equivariance $\Lambda(\ell M)=\ell(\Lambda M)$ (`[Lutwak90, (7.12)]`), Petty’s minimal surface area position (`[Petty61]`) and uniform $C^0$ bounds for minimal-position bodies. `santalo_sl_invariant`, `affine_equivariance`, `two_mul_vol_le_width_mul_surfaceArea`, `surfaceArea_ellipsoid_ge_of_norm`, `exists_minimalPosition`, `minimalPosition_C0_bounds`, `affineCurvatureContext`.
- [Section 4 convergence and minimal-position ellipsoids](CurvatureImageIterations/Theorems/MainTheorem.lean). Convergence of $\mathcal A_p^\varphi$ and consecutive volume ratios, fixed-point limit extraction, minimal-position ellipsoid characterization as a ball and modular versions of Theorem 1.1 (1)–(3). `tendsto_functionalA_and_vol_ratio`, `subseq_limit_is_fixed_point`, `ellipsoid_minimalPosition_is_ball`, `theorem_1_1_part1_even`, `theorem_1_1_part1_non_even`, `theorem_1_1_part2`, `theorem_1_1_part3`.
- [Concrete ball computations](CurvatureImageIterations/Examples/ConcreteInstances.lean). Explicit checks on $rB$: polar body $(rB)^\ast=r^{-1}B$, Blaschke–Santaló equality, formula (3.1) giving $f_{rB}\equiv r^{n-1}$ and equality in Eq. (3.5) and the affine isoperimetric inequality. `polarBody_smul_unitBall`, `blaschke_santalo_eq_ball`, `curvatureImageFn_ball`, `holder_jensen_eq_ball`, `affine_isoperimetric_eq_ball`, `ball_satisfies_assumption`.

</details>

<details>
<summary>Monge–Ampère regularity, `[MP]` ellipsoid classification and `[BCD]` ball uniqueness</summary>

- [Gnomonic Monge–Ampère measure equation](CurvatureImageIterations/PDE/GnomonicMongeAmpere.lean). Gnomonic charts on the hemispheres of $\mathbb{S}^m$ and the Aleksandrov Monge–Ampère measure equation $\mu_u = (1+\lVert y\rVert^2)^{-(m+2)/2} c\,u^{p-1}\,dy$ for solutions of $h_L^{1-p} f_L=c$. `mongeAmpereMeasure_gnomonicSupportFn_eq`, `mongeAmpereMeasure_gnomonicSupportFn_lp`.
- [Caffarelli strict convexity and first-order regularity](CurvatureImageIterations/PDE/CaffarelliStrictConvex.lean). Uniqueness of outer normals and support points, global $C^1$ differentiability, uniform compact sections and local $C^{1,\alpha}$ gradient bounds in gnomonic charts. `unique_outerNormal_of_hasCurvatureFn`, `unique_supportPoint_of_hasCurvatureFn`, `contDiff_one_gnomonicSupportFn`, `exists_holderOnWith_gradient_gnomonicSupportFn`.
- [Caffarelli higher regularity and smooth bootstrap](CurvatureImageIterations/PDE/CaffarelliSmoothness.lean). Interior quadratic upper barriers for near-quadratic Monge–Ampère equations, global $C^{1,1}$ (Lipschitz gradient) regularity and $C^{2,\alpha}$ Evans–Krylov / Schauder bootstrap yielding $C_+^\infty$ smoothness and the classical Gauss curvature equation $K_L = c^{-1} h_L^{1-p}$. `exists_quad_upper_of_near_quadratic_mongeAmpere`, `exists_global_lipschitz_grad_gnomonicSupportFn`, `contDiff_infty_gnomonicSupportFn_lp`, `isSmoothStrictlyConvex_and_gaussCurvature_of_lp_minkowski`. See also [CaffarelliC11](CurvatureImageIterations/PDE/CaffarelliC11.lean) and [GnomonicC11](CurvatureImageIterations/PDE/GnomonicC11.lean).
- [`[MP]` ellipsoid classification](CurvatureImageIterations/PDE/MPFixedPointEllipsoid.lean). Unconditional classification of $p=-n$ fixed points $h_L^{n+1} f_L=c$ as origin-centered ellipsoids for all $n\ge 2$ via Caffarelli $C_+^\infty$ regularity and Calabi–Jörgens–Pogorelov rigidity. `mp_fixed_point_ellipsoid`.
- [`[BCD]` ball uniqueness](CurvatureImageIterations/PDE/BCDUniqueness.lean). Unconditional Brendle–Choi–Daskalopoulos uniqueness for $h_L^{1-p} f_L=c$ ($-n<p<1$, all $n\ge 2$, no origin-symmetry assumption): planar uniqueness ($n=2$), elliptic operator and local/global strong maximum principles, auxiliary functions $Z$ and $W$, differential identity for $\mathcal L_{\alpha,\pm 2\alpha} Z$ and the uniqueness regimes $\frac{1}{m+2}<\alpha\le\frac{1}{2}$ and $\alpha>\frac{1}{2}$. `eq_smul_unitBall_of_tangential_grad_zero`, `bcd_ball_uniqueness_unit_two`, `eqOn_const_of_bcdOp_nonneg_of_isMaxOn_ball`, `eq_const_of_bcdOp_nonneg`, `bcdOp_bcdZ_at_northPole`, `bcd_uniqueness_unit_le_half`, `bcd_uniqueness_unit_gt_half`, `bcd_ball_uniqueness`. See also [BCDPlanar](CurvatureImageIterations/PDE/BCDPlanar.lean), [BCDOperator](CurvatureImageIterations/PDE/BCDOperator.lean) and [BCDFormula](CurvatureImageIterations/PDE/BCDFormula.lean).

</details>

## Formalization Notes

### 1. Subscript in Lemma 3.3 ($p = 0$)

In the proof of Lemma 3.3 ($p = 0$ case, §3), the intermediate Jensen estimate prints $h_{L^s}^n$ in the denominator of $\int_{\mathbb{S}^{n-1}}(\varphi h_{L^s}^n)^{-1}\,d\sigma$. Because the radial function of the polar body $L^s=(L-s)^\ast$ is $1/h_{L-s}$, the denominator coming from $\mathcal A_0^\varphi(L-s)$ is $h_{L-s}^n$, giving

$$
\frac{1}{n}\int_{\mathbb{S}^{n-1}} h_{L-s}^{-n}\,d\sigma = V(L^s)
$$

and the Blaschke–Santaló bound $V(L)V(L^s)\le V(B)^2$. The Lean proof `functionalB_zero_le_of_blaschke_santalo` uses $h_{L-s}$ and `vol_polarBody`.

### 2. Unconditional proofs of cited foundations

Every convex-geometric, analytic and PDE result cited in the paper—including `[Ivaki2016, Lem. 3.1, Thm. 7.4 & 7.6]`, general non-symmetric Blaschke–Santaló, `[AGN, Thm. 9.2]`, `[Lutwak90, (7.12)]`, `[Petty61]`, Caffarelli $C_+^\infty$ Monge–Ampère regularity, Marini–De Philippis ellipsoid classification (`[MP]`, $p=-n$) and Brendle–Choi–Daskalopoulos ball uniqueness (`[BCD]`, $-n<p<1$, all $n\ge 2$, without origin-symmetry)—is proved unconditionally in the library. [MainTheorem.lean](CurvatureImageIterations/Theorems/MainTheorem.lean) retains the modular parameterized versions of Theorem 1.1, and [UnconditionalMain.lean](CurvatureImageIterations/Theorems/UnconditionalMain.lean) discharges every hypothesis from the proved theorems.

## Build and Verification

With [elan](https://github.com/leanprover/elan) installed, run the following commands at the repository root.

1. `lake exe cache get`
2. `lake build CurvatureImageIterations`
3. `lake env lean Verify.lean`

The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean, mathlib, PaperLib and TauCeti. The 25 library modules, [CurvatureImageIterations.lean](CurvatureImageIterations.lean) and [Verify.lean](Verify.lean) contain 30,658 lines of Lean. The audit lists 120 declarations. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. The library contains no `sorry`, `admit` or custom axioms.
