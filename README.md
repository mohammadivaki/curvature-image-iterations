# Formalization of `arXiv:1911.04534v2`

> **Version formalized** · [arXiv:1911.04534v2](https://arxiv.org/abs/1911.04534v2) (16 March 2020). Numbering and page references follow this edition.

Lean 4 (`v4.37.0`) formalization of *Iterations of curvature images* by Mohammad N. Ivaki.

[Architecture](#architecture) · [Source Correspondence](#source-correspondence) · [Formalization Notes](#formalization-notes) · [Build and Verification](#build-and-verification)

## Source & Attribution

- **Title** · *Iterations of curvature images*
- **Author** · Mohammad N. Ivaki
- **Source** · [arXiv:1911.04534v2](https://arxiv.org/abs/1911.04534v2) · *Mathematika* **66** (2020), 640–648 · [DOI 10.1112/mtk.12037](https://doi.org/10.1112/mtk.12037)
- **Source paper license** · The preprint carries the [arXiv distribution license](https://arxiv.org/licenses/nonexclusive-distrib/1.0/). The [journal article](https://londmathsoc.onlinelibrary.wiley.com/doi/10.1112/mtk.12037) carries the publisher’s copyright notice.
- **Adaptation** · The Lean proofs and documentation were prepared with AI assistance. The [formalization notes](#formalization-notes) record two typographical corrections to the preprint.
- **Formalization license** · The repository specifies no separate license for the Lean code.

## Architecture

[CurvatureImageIterations.lean](CurvatureImageIterations.lean) imports the project. The proofs use mathlib, PaperLib and TauCeti. The [project metadata](formalization.yaml) lists the main declarations.

- [**ConvexGeometry**](CurvatureImageIterations/ConvexGeometry) · Support functions, mixed volumes, the Minkowski existence theorem, entropy points and the Blaschke–Santaló inequality.
- [**Functionals**](CurvatureImageIterations/Functionals) · The functionals in Definition 3.4 and the proofs of (3.4) and (3.5).
- [**Operators**](CurvatureImageIterations/Operators) · The curvature image, the equality case of (3.3), Lemma 3.5, support function estimates and minimal surface area position.
- [**PDE**](CurvatureImageIterations/PDE) · Regularity for the Monge–Ampère equation and the classification of fixed points used in Theorem 1.1 (2) and (3).
- [**Theorems**](CurvatureImageIterations/Theorems) · [MainTheorem](CurvatureImageIterations/Theorems/MainTheorem.lean) yields the convergence arguments in §4. [UnconditionalMain](CurvatureImageIterations/Theorems/UnconditionalMain.lean) proves the geometric and analytic results used in these arguments.
- [**Examples**](CurvatureImageIterations/Examples) · The curvature image of a ball and the equality cases for balls.

## Source Correspondence

The declarations belong to the namespace `CurvatureImageIterations`. The numbering follows arXiv v2.

<details>
<summary>Main declarations and hypotheses</summary>

Throughout, $n\geq 2$, the origin lies in the interior of $K$ and $\varphi$ is positive and continuous on $\mathbb{S}^{n-1}$.

- [Theorem 1.1 (1), even case](CurvatureImageIterations/Theorems/UnconditionalMain.lean) · Suppose that $-n\lt p\lt 1$, $\varphi$ is even and $K$ is origin-symmetric. A subsequence of the iterates converges in the Hausdorff distance to a fixed point $L$ satisfying $\varphi h_L^{1-p}f_L=c$. `ivaki_theorem_1_1_part1_even`.
- [Theorem 1.1 (1), general case](CurvatureImageIterations/Theorems/UnconditionalMain.lean) · The same conclusion holds for $-n\lt p\leq -n+1$ under the integral condition on $K$ in Assumption 3.1 (2). `ivaki_theorem_1_1_part1_non_even`.
- [Theorem 1.1 (2)](CurvatureImageIterations/Theorems/UnconditionalMain.lean) · Suppose that $-n\lt p\lt 1$, $\varphi\equiv 1$ and $K$ satisfies the integral condition in Assumption 3.1 (3). The sequence $\Lambda_p^i K$ converges in the Hausdorff distance to an origin-centered ball. `ivaki_theorem_1_1_part2`.
- [Theorem 1.1 (3)](CurvatureImageIterations/Theorems/UnconditionalMain.lean) · Let $p=-n$, $\varphi\equiv 1$ and $s(K)=0$. There exist $\ell_i\in\mathrm{SL}(n)$ and $r\gt 0$ such that $\ell_i\Lambda^i K\to rB$ in the Hausdorff distance. `ivaki_theorem_1_1_part3_of_santalo_zero` uses the minimizing property on p. 5. `ivaki_theorem_1_1_part3` uses the equivalent integral condition in Remark 3.3.
- [Affine estimates in the introduction](CurvatureImageIterations/Theorems/UnconditionalMain.lean) · The volume-product step assumes $s(K)=0$. The affine isoperimetric inequality assumes a positive continuous curvature function. Monotonicity of $\Omega$ and the explicit lower bound for $V(\Lambda^i K)$ in terms of $\Omega(K)$ use both hypotheses. `ivaki_volume_product_iterate_step`, `ivaki_affine_isoperimetric_ineq`, `ivaki_affineSurfaceArea_le_image`, `ivaki_affine_iterate_volume_bounds`.

</details>

<details>
<summary>§§1–2 · Convex bodies and mixed volumes</summary>

- [Support functions](CurvatureImageIterations/ConvexGeometry/SupportFunction.lean) · Hausdorff convergence is equivalent to uniform convergence of the support functions on the sphere. `tendsto_iff_uniform_supportOnSphere`.
- [Volume and polar bodies](CurvatureImageIterations/ConvexGeometry/VolumeAndBlaschke.lean) · Continuity of volume, the Blaschke selection theorem and the polar volume formula. `tendsto_vol_of_tendsto`, `blaschke_selection`, `vol_polarBody`.
- [Mixed volumes](CurvatureImageIterations/ConvexGeometry/MixedVolumeBridge.lean) · Minkowski’s inequality and its equality case, continuity of surface area and the equality case of the isoperimetric inequality. `mixedVolumeContext`, `surfaceArea_cont`, `isoperimetric_ball_of_eq`.
- [Minkowski’s existence theorem](CurvatureImageIterations/ConvexGeometry/MinkowskiExistence.lean) · A positive continuous function on the sphere with vanishing first moment is the curvature function of a convex body. For even data one may choose the body origin-symmetric. `minkowski_existence`, `minkowski_existence_even`.
- [Santaló point](CurvatureImageIterations/ConvexGeometry/EntropyPoint.lean) · The origin minimizes $V((K-x)^\ast)$ over $x\in\mathrm{int}\thinspace K$ if and only if $K$ satisfies the integral condition for $p=-n$ and $\varphi\equiv 1$. `santalo_zero_iff_centroid`.
- [Blaschke–Santaló inequality](CurvatureImageIterations/ConvexGeometry/BlaschkeSantalo.lean) · There exists $s\in\mathrm{int}\thinspace L$ such that

  <div align="center">

  $\displaystyle V(L)V((L-s)^\ast)\leq V(B)^2.$

  </div>

  The file also proves the estimate from [1, Theorem 9.2] used in Lemma 3.5 (3). `blaschke_santalo`, `agn_theorem_9_2`.

</details>

<details>
<summary>§3 · Curvature images and monotonicity</summary>

- [Assumption 3.1, Definition 3.2 and Remark 3.3](CurvatureImageIterations/Operators/CurvatureImage.lean) · Equation (3.1) prescribes the curvature function of $\Lambda_p^\varphi K$ and (3.2) fixes its translation. Equality holds in (3.3) precisely at fixed points. `curvatureImage_unique`, `vol_curvatureImage_le`, `vol_curvatureImage_eq_iff`.
- [Entropy points](CurvatureImageIterations/ConvexGeometry/EntropyPoint.lean) and [construction of the operator](CurvatureImageIterations/ConvexGeometry/IsotropicEntropyAndOp.lean) · The construction covers the cases in Theorem 1.1. For general $\varphi$ it uses $p\leq -n+1$, for $\varphi\equiv 1$ it uses $p\lt 1$, and for even data and origin-symmetric bodies it applies for $p\neq 1$. `curvatureImageOp_non_even`, `curvatureImageOp_isotropic`, `curvatureImageEven`.
- [Definition 3.4 and (3.4)–(3.5)](CurvatureImageIterations/Functionals/HolderJensen.lean) · Lean proves invariance of $\mathcal A_p^\varphi$ under dilations and relates $\mathcal B_p^\varphi(\Lambda_p^\varphi K)$ to $\mathcal A_p^\varphi(K)$ by (3.4). The proof of (3.5) uses the Hölder and Jensen inequalities. `functionalA_smul`, `key_identity`, `holder_jensen_le`, `holder_ge`.
- [Lemma 3.5](CurvatureImageIterations/Operators/CurvatureImage.lean) · Monotonicity and volume bounds for $p\lt 1$. The corresponding Lean declarations are `lemma_3_3_part1`, `lemma_3_3_part2_ne_zero`, `lemma_3_3_part2_zero`, `lemma_3_3_part3_ne_zero` and `lemma_3_3_part3_zero`. For general initial bodies, `uniform_volume_bounds_general` yields a positive lower bound for the volumes of the iterates.

</details>

<details>
<summary>§4 · Proof of Theorem 1.1</summary>

- [Parts (1) and (2)](CurvatureImageIterations/Theorems/MainTheorem.lean) · Lemma 3.5 and the [support function estimates](CurvatureImageIterations/Operators/C0EstimatesAndContinuity.lean) yield (4.1) for the cases of Theorem 1.1 with $-n\lt p\lt 1$. The consecutive volume ratios tend to one. By continuity and the equality case of (3.3), each subsequential limit is a fixed point. In part (2) the classification in [4] yields a ball, and monotonicity of the volumes determines its radius. `tendsto_functionalA_and_vol_ratio`, `subseq_limit_is_fixed_point`.
- [Part (3), minimal position](CurvatureImageIterations/Operators/AffineGeometry.lean) · Put $K_i=\Lambda^i K$. Following Petty [21], choose $\ell_i\in\mathrm{SL}(n)$ so that $\ell_i K_i$ has minimal surface area. The Santaló point remains at the origin. If $\ell_{i_j}K_{i_j}\to L$, continuity of the Santaló point yields $s(L)=0$. By [24, (7.12)] and continuity of $\Lambda$, we have $\ell_{i_j} K_{i_j+1}\to\Lambda L$. `exists_minimalPosition`, `santalo_sl_invariant`, `affine_equivariance`.
- [Part (3), volume product](CurvatureImageIterations/Theorems/MainTheorem.lean) · Put $P_i=V(K_i)V(K_i^\ast)$. By monotonicity and the Blaschke–Santaló inequality, $P_i$ converges to a positive limit. Since

  <div align="center">

  $\displaystyle \frac{P_i}{P_{i+1}}\leq \frac{V(K_{i+1})}{V(K_i)}\leq 1,$

  </div>

  we obtain $V(L)=V(\Lambda L)$. Thus (3.3) yields $\Lambda L=L$. By [22], $L$ is an ellipsoid. Minimal position implies that $L$ is a ball, and the radius is unique as in part (2). `tendsto_vol_ratio_of_volume_product`, `theorem_1_1_part3`.

</details>

<details>
<summary>Regularity and classification of fixed points</summary>

- [Gnomonic coordinates](CurvatureImageIterations/PDE/GnomonicMongeAmpere.lean) · Put $m=n-1$ and denote by $u$ the support function in a gnomonic chart. For $h_L^{1-p}f_L=c$, the Monge–Ampère measure of $u$ has density

  <div align="center">

  $\displaystyle c\thinspace u^{p-1}(1+\lVert y\rVert^2)^{-(m+1+p)/2}.$

  </div>

  `mongeAmpereMeasure_gnomonicSupportFn_lp`.
- [Strict convexity](CurvatureImageIterations/PDE/CaffarelliStrictConvex.lean), [second derivative estimates](CurvatureImageIterations/PDE/GnomonicC11.lean) and [smoothness](CurvatureImageIterations/PDE/CaffarelliSmoothness.lean). These results yield the regularity used in the classification of fixed points. `isSmoothStrictlyConvex_and_gaussCurvature_of_lp_minkowski`.
- [Classification](CurvatureImageIterations/PDE/BCDUniqueness.lean) for $-n\lt p\lt 1$ · The proof uses [Sturm comparison in the plane](CurvatureImageIterations/PDE/BCDPlanar.lean) and the maximum principle argument of Brendle, Choi and Daskalopoulos [4] in higher dimensions. `bcd_ball_uniqueness`.
- [Classification](CurvatureImageIterations/PDE/MPFixedPointEllipsoid.lean) for $p=-n$ · To obtain the conclusion of Marini and De Philippis [22], Lean proves that $F=h_L^2/2$ is twice continuously differentiable at the origin. Since $\nabla F$ is homogeneous of degree one, it is linear. Thus $L$ is an origin-centered ellipsoid. `mp_fixed_point_ellipsoid`.

</details>

## Formalization Notes

### 1. Surface area measure, p. 1

In the definition of $S_K$, $\mathcal H^n$ should read $\mathcal H^{n-1}$, since the measure is taken on $\partial K$.

### 2. Lemma 3.5 (3), p. 8

For $p=0$, the paper prints the denominator of the integrand in the Jensen estimate as $\varphi h_{L^s}^n$. It should read $\varphi h_{L-s}^n$, since the radial function of $L^s=(L-s)^\ast$ is $1/h_{L-s}$. The [proof](CurvatureImageIterations/Functionals/HolderJensen.lean) then proceeds by the Blaschke–Santaló inequality.

## Build and Verification

With [elan](https://github.com/leanprover/elan) installed, run the following commands at the repository root.

```sh
lake exe cache get
lake build CurvatureImageIterations
lake env lean Verify.lean
lake env lean --run Replay.lean
lake exe axioms --root CurvatureImageIterations
```

The [toolchain](lean-toolchain) selects Lean 4.37.0. The [manifest](lake-manifest.json) pins mathlib, PaperLib and TauCeti.

[Verify.lean](Verify.lean) checks all project declarations for incomplete proofs and unexpected axioms. It also lists the axiom dependencies of 126 declarations. The only axioms reported are `propext`, `Classical.choice` and `Quot.sound`. The library contains no `sorry`, `admit` or custom axioms.

[Replay.lean](Replay.lean) rechecks the project declarations in the Lean kernel over the external imports. The last command runs the separate axiom audit for the entire library.

<details>
<summary>Inspect the main results in Lean</summary>

```lean
import CurvatureImageIterations
open CurvatureImageIterations

#check ivaki_theorem_1_1_part1_even
#check ivaki_theorem_1_1_part1_non_even
#check ivaki_theorem_1_1_part2
#check ivaki_theorem_1_1_part3

#print axioms ivaki_theorem_1_1_part1_even
#print axioms ivaki_theorem_1_1_part1_non_even
#print axioms ivaki_theorem_1_1_part2
#print axioms ivaki_theorem_1_1_part3
```

</details>
