import CurvatureImageIterations.PDE.CaffarelliSmoothness
import CurvatureImageIterations.Theorems.MainTheorem

/-!
# Planar Brendle–Choi–Daskalopoulos Uniqueness (`n = 2`, `-2 < p < 1`) & Spherical Constancy

This module proves:
1. **`eq_smul_unitBall_of_tangential_grad_zero`**: if `L ∈ 𝒦_o` in `ℝ^{m+1}` (`1 ≤ m`) has `C²`
   support function on `ℝ^{m+1} \ {0}` whose gradient is radial at every `x ∈ 𝕊^m`
   (`∀ x ∈ 𝕊^m, ∀ v ⊥ x, ⟪∇ h_L x, v⟫ = 0`), then `L = r • unitBall (m + 1)` for some `r > 0`.
2. **`bcd_ball_uniqueness_unit_two`**: for `n = 2` and `-2 < p < 1`, every smooth strictly convex
   body `L ∈ 𝒦_o` solving `L.gaussCurvature u = (L.innerSupportFun u.1) ^ (1 - p)` on `𝕊¹` is the
   unit disk `unitBall 2`. The proof uses the exact 1D ODE `h'' + h = h^{p-1}` (`2π`-periodic), its
   first integral `E = (h')² + Φ_p(h)`, and two elementary Sturm comparison bounds
   (`π / 2 < b - a < π`) on every monotonic half-period `(a, b)`, yielding a direct 4-step
   contradiction `a₀ < a₁ < a₂ < a₃ < a₄ ≤ a₀ + 2π` with `a₄ - a₀ > 2π`.
-/

open scoped RealInnerProductSpace Pointwise Topology NNReal ContDiff Gradient
open Set Metric Filter InnerProductSpace

namespace CurvatureImageIterations

noncomputable section

/-! ### Section 1: Support-Function Equality & Constant Support Function on Connected `𝕊^m` -/

lemma eq_smul_unitBall_of_innerSupportFun_const {n : ℕ} {L : ConvexBody (E n)} {r : ℝ} (hr : 0 < r)
    (hconst : ∀ x : Sphere n, L.innerSupportFun x.1 = r) :
    L = r • unitBall n := by
  have hinner : ∀ u : E n, L.innerSupportFun u = (r • unitBall n).innerSupportFun u := fun u => by
    rw [← supportFn_eq_innerSupportFun (r • unitBall n), supportFn_smul_body _ hr.le,
      supportFn_unitBall]
    by_cases hu : u = 0
    · subst hu; simp [L.innerSupportFun_zero]
    · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let e : Sphere n := ⟨‖u‖⁻¹ • u, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hun.le),
          inv_mul_cancel₀ hun.ne']⟩
      have hu_eq : u = ‖u‖ • e.1 := by
        dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ hun.ne', one_smul]
      conv_lhs => rw [hu_eq]
      rw [L.innerSupportFun_smul_of_nonneg _ hun.le, hconst e]; ring
  apply ConvexBody.ext
  rw [ConvexBody.coe_eq_halfspaces L, ConvexBody.coe_eq_halfspaces (r • unitBall n)]
  ext x; simp [hinner]

/-- If `L ∈ 𝒦_o` (`1 ≤ m`) has `C²` support function on `ℝ^{m+1} \ {0}` and `⟪∇ h_L x, v⟫ = 0`
for every `x ∈ 𝕊^m` and every tangent vector `v ⊥ x`, then `h_L` is constant on `𝕊^m` and
`L = r • unitBall (m + 1)` for some `r > 0`. -/
theorem eq_smul_unitBall_of_tangential_grad_zero {m : ℕ} (hm : 1 ≤ m)
    {L : ConvexBody (E (m + 1))} (hL : HasOriginInInterior L)
    (hcd : ContDiffOn ℝ 2 L.innerSupportFun ({0}ᶜ : Set (E (m + 1))))
    (hgrad0 : ∀ x : Sphere (m + 1), ∀ v : E (m + 1), ⟪x.1, v⟫ = 0 →
      ⟪∇ L.innerSupportFun x.1, v⟫ = 0) :
    ∃ r : ℝ, 0 < r ∧ L = r • unitBall (m + 1) := by
  let x₀ : Sphere (m + 1) := ⟨northPoleVec m, by simp [northPoleVec]⟩
  set r : ℝ := L.innerSupportFun x₀.1
  have hr : 0 < r := by
    dsimp only [r]
    rw [← supportFn_eq_innerSupportFun]
    exact supportOnSphere_pos_of_hasOriginInInterior hL x₀
  -- Along any great circle `γ(t) = cos t • a + sin t • b` (`‖a‖ = ‖b‖ = 1`, `a ⊥ b`), `h_L ∘ γ` is constant.
  have hgreat : ∀ (a b : E (m + 1)), ‖a‖ = 1 → ‖b‖ = 1 → ⟪a, b⟫ = 0 → ∀ t : ℝ,
      L.innerSupportFun (Real.cos t • a + Real.sin t • b) = L.innerSupportFun a := by
    intro a b ha hb hab
    let γ : ℝ → E (m + 1) := fun t => Real.cos t • a + Real.sin t • b
    let γ' : ℝ → E (m + 1) := fun t => (-Real.sin t) • a + Real.cos t • b
    have hγ_norm : ∀ t, ‖γ t‖ = 1 := fun t => by
      have hsq : ‖γ t‖ ^ 2 = 1 := by
        dsimp only [γ]
        rw [norm_add_sq_real, norm_smul, norm_smul, ha, hb, mul_one, mul_one,
          real_inner_smul_left, real_inner_smul_right, hab, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs]
        have := Real.cos_sq_add_sin_sq t; linarith
      nlinarith [norm_nonneg (γ t)]
    have hγ_orth : ∀ t, ⟪γ t, γ' t⟫ = 0 := fun t => by
      have hba : ⟪b, a⟫ = 0 := by rw [real_inner_comm, hab]
      dsimp only [γ, γ']
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, ha, hb, hab, hba]
      ring
    have hγ_deriv : ∀ t, HasDerivAt γ (γ' t) t := fun t =>
      ((Real.hasDerivAt_cos t).smul_const a).add ((Real.hasDerivAt_sin t).smul_const b)
    have hcomp_deriv : ∀ t, HasDerivAt (fun s => L.innerSupportFun (γ s)) 0 t := fun t => by
      have hne : γ t ≠ 0 := norm_pos_iff.mp (by rw [hγ_norm t]; exact one_pos)
      have hdiff : DifferentiableAt ℝ L.innerSupportFun (γ t) :=
        (hcd.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hne)).differentiableAt (by norm_num)
      have hd := hdiff.hasGradientAt.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
      rw [toDual_apply_apply] at hd
      have h0 : ⟪∇ L.innerSupportFun (γ t), γ' t⟫ = 0 :=
        hgrad0 ⟨γ t, mem_sphere_zero_iff_norm.mpr (hγ_norm t)⟩ (γ' t) (hγ_orth t)
      rwa [h0] at hd
    intro t
    have hconst := is_const_of_deriv_eq_zero (fun s => (hcomp_deriv s).differentiableAt)
      (fun s => (hcomp_deriv s).deriv) t 0
    simpa [γ] using hconst
  -- Any `x ∈ Sphere (m + 1)` is connected to `x₀` by at most two great-circle arcs.
  have hconst : ∀ x : Sphere (m + 1), L.innerSupportFun x.1 = r := fun x => by
    have hx_norm : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    have hx₀_norm : ‖x₀.1‖ = 1 := mem_sphere_zero_iff_norm.mp x₀.2
    let e₁ : E (m + 1) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
    have he₁_orth : ⟪x₀.1, e₁⟫ = 0 := by
      have hne : (⟨0, by omega⟩ : Fin (m + 1)) ≠ Fin.last m := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      change ⟪northPoleVec m, EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)⟫ = 0
      rw [EuclideanSpace.inner_single_right, one_mul, northPoleVec]
      exact Pi.single_eq_of_ne hne 1
    by_cases hcol : x.1 - ⟪x₀.1, x.1⟫ • x₀.1 = 0
    · have hxeq : x.1 = ⟪x₀.1, x.1⟫ • x₀.1 := sub_eq_zero.mp hcol
      have hsq : ⟪x₀.1, x.1⟫ ^ 2 = 1 := by
        have := congrArg (fun z : E (m + 1) => ‖z‖ ^ 2) hxeq
        rw [hx_norm, norm_smul, hx₀_norm, Real.norm_eq_abs, mul_one, one_pow, sq_abs] at this
        linarith
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · rw [hxeq, h1, one_smul]
      · rw [hxeq, hm1, neg_one_smul]
        have h1 := hgreat x₀.1 e₁ hx₀_norm he₁_norm he₁_orth Real.pi
        simpa [Real.cos_pi, Real.sin_pi] using h1
    · set w : E (m + 1) := x.1 - ⟪x₀.1, x.1⟫ • x₀.1
      have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hcol
      set b : E (m + 1) := ‖w‖⁻¹ • w
      have hb_norm : ‖b‖ = 1 := by
        dsimp only [b]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn.le), inv_mul_cancel₀ hwn.ne']
      have hb_orth : ⟪x₀.1, b⟫ = 0 := by
        dsimp only [b, w]
        rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hx₀_norm, one_pow, mul_one, sub_self, mul_zero]
      have hw_sq : ‖w‖ ^ 2 = 1 - ⟪x₀.1, x.1⟫ ^ 2 := by
        dsimp only [w]
        rw [norm_sub_sq_real, hx_norm, norm_smul, hx₀_norm, mul_one, Real.norm_eq_abs, sq_abs,
          real_inner_smul_right, real_inner_comm x.1 x₀.1]; ring
      have hle1 : |⟪x₀.1, x.1⟫| ≤ 1 := by
        have := abs_real_inner_le_norm x₀.1 x.1; rw [hx₀_norm, hx_norm, mul_one] at this; exact this
      set t : ℝ := Real.arccos ⟪x₀.1, x.1⟫
      have hcos : Real.cos t = ⟪x₀.1, x.1⟫ := Real.cos_arccos (abs_le.mp hle1).1 (abs_le.mp hle1).2
      have hsin : Real.sin t = ‖w‖ := by
        rw [Real.sin_arccos, ← hw_sq, Real.sqrt_sq hwn.le]
      have hx_eq : Real.cos t • x₀.1 + Real.sin t • b = x.1 := by
        rw [hcos, hsin]
        dsimp only [b, w]
        rw [smul_smul, mul_inv_cancel₀ hwn.ne', one_smul]; abel
      rw [← hx_eq]
      exact hgreat x₀.1 b hx₀_norm hb_norm hb_orth t
  exact ⟨r, hr, eq_smul_unitBall_of_innerSupportFun_const hr hconst⟩

/-! ### Section 2: Planar Uniqueness (`n = 2`, `-2 < p < 1`) -/

section PlanarODE

/-- Sturm comparison bounds `π / 2 < b - a < π` on any maximal monotone interval `(a, b)` of a
positive `C^∞` solution of `h'' + h = h^{p-1}` (`-2 < p < 1`). -/
private lemma planar_sturm_bounds {p : ℝ} (hp_lo : -2 < p) (hp_hi : p < 1)
    {h : ℝ → ℝ} (hpos : ∀ θ, 0 < h θ)
    (hode : ∀ θ, deriv (deriv h) θ + h θ = (h θ) ^ (p - 1))
    (hd1 : ∀ θ, HasDerivAt h (deriv h θ) θ)
    (hd2 : ∀ θ, HasDerivAt (deriv h) (deriv (deriv h) θ) θ)
    (hd3 : ∀ θ, HasDerivAt (deriv (deriv h)) (deriv (deriv (deriv h)) θ) θ)
    (hode3 : ∀ θ, deriv (deriv (deriv h)) θ + deriv h θ = (p - 1) * (h θ) ^ (p - 2) * deriv h θ)
    {a b s : ℝ} (hab : a < b) (_hs : s = 1 ∨ s = -1)
    (hda : deriv h a = 0) (hdb : deriv h b = 0) (hsign : ∀ θ ∈ Ioo a b, 0 < s * deriv h θ) :
    Real.pi / 2 < b - a ∧ b - a < Real.pi := by
  -- Upper bound `b - a < π` via `u = s * h'` and `F(θ) = u'(θ) sin(θ - a) - u(θ) cos(θ - a)`.
  have hupper : b - a < Real.pi := by
    by_contra hge; push Not at hge
    let u : ℝ → ℝ := fun θ => s * deriv h θ
    let F : ℝ → ℝ := fun θ =>
      (s * deriv (deriv h) θ) * Real.sin (θ - a) - u θ * Real.cos (θ - a)
    have hFd : ∀ θ, HasDerivAt F
        (-((1 - p) * (h θ) ^ (p - 2) * u θ * Real.sin (θ - a))) θ := fun θ => by
      have hsin : HasDerivAt (fun t => Real.sin (t - a)) (Real.cos (θ - a)) θ :=
        (((hasDerivAt_id' θ).sub_const a).sin).congr_deriv (mul_one _)
      have hcos : HasDerivAt (fun t => Real.cos (t - a)) (-Real.sin (θ - a)) θ :=
        (((hasDerivAt_id' θ).sub_const a).cos).congr_deriv (by ring)
      have h1 : HasDerivAt (fun t => (s * deriv (deriv h) t) * Real.sin (t - a))
          ((s * deriv (deriv (deriv h)) θ) * Real.sin (θ - a) +
            (s * deriv (deriv h) θ) * Real.cos (θ - a)) θ :=
        ((hd3 θ).const_mul s).mul hsin
      have h2 : HasDerivAt (fun t => u t * Real.cos (t - a))
          ((s * deriv (deriv h) θ) * Real.cos (θ - a) +
            u θ * (-Real.sin (θ - a))) θ :=
        ((hd2 θ).const_mul s).mul hcos
      refine (h1.sub h2).congr_deriv ?_
      dsimp only [u]
      rw [show deriv (deriv (deriv h)) θ = (p - 1) * (h θ) ^ (p - 2) * deriv h θ - deriv h θ by
        linarith [hode3 θ]]
      ring
    have hanti : StrictAntiOn F (Icc a (a + Real.pi)) :=
      strictAntiOn_of_deriv_neg (convex_Icc a (a + Real.pi))
        (fun θ _ => (hFd θ).continuousAt.continuousWithinAt) fun θ hθ => by
          rw [interior_Icc] at hθ
          rw [(hFd θ).deriv]
          have hu_pos : 0 < u θ := hsign θ ⟨hθ.1, lt_of_lt_of_le hθ.2 (by linarith)⟩
          have hsin_pos : 0 < Real.sin (θ - a) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
          have hrp_pos : 0 < (h θ) ^ (p - 2) := Real.rpow_pos_of_pos (hpos θ) _
          have hprod : 0 < (1 - p) * (h θ) ^ (p - 2) * u θ * Real.sin (θ - a) :=
            mul_pos (mul_pos (mul_pos (by linarith) hrp_pos) hu_pos) hsin_pos
          linarith
    have hlt : F (a + Real.pi) < F a :=
      hanti (left_mem_Icc.mpr (by linarith [Real.pi_pos]))
        (right_mem_Icc.mpr (by linarith [Real.pi_pos])) (by linarith [Real.pi_pos])
    have hFa : F a = 0 := by simp [F, u, hda]
    have hFpi : F (a + Real.pi) = u (a + Real.pi) := by
      simp [F, add_sub_cancel_left, Real.sin_pi, Real.cos_pi]
    have hupi_nn : 0 ≤ u (a + Real.pi) := by
      rcases eq_or_lt_of_le (show a + Real.pi ≤ b by linarith) with heq | hlt'
      · rw [heq]; simp [u, hdb]
      · exact (hsign (a + Real.pi) ⟨by linarith [Real.pi_pos], hlt'⟩).le
    linarith
  -- Lower bound `π / 2 < b - a` via `w = s * h * h'` and `G(θ) = w'(θ) sin(2(θ-a)) - 2 w(θ) cos(2(θ-a))`.
  have hlower : Real.pi / 2 < b - a := by
    by_contra hle; push Not at hle
    let w : ℝ → ℝ := fun θ => s * (h θ * deriv h θ)
    let w' : ℝ → ℝ := fun θ => s * ((deriv h θ) ^ 2 + (h θ) ^ p - (h θ) ^ 2)
    have hwd : ∀ θ, HasDerivAt w (w' θ) θ := fun θ => by
      have h1 : HasDerivAt (fun t => h t * deriv h t)
          (deriv h θ * deriv h θ + h θ * deriv (deriv h) θ) θ := (hd1 θ).mul (hd2 θ)
      refine (h1.const_mul s).congr_deriv ?_
      have hpow : h θ * (h θ) ^ (p - 1) = (h θ) ^ p := by
        conv_lhs => lhs; rw [← Real.rpow_one (h θ)]
        rw [← Real.rpow_add (hpos θ), show 1 + (p - 1) = p by ring]
      dsimp only [w']
      rw [show deriv (deriv h) θ = (h θ) ^ (p - 1) - h θ by linarith [hode θ]]
      calc s * (deriv h θ * deriv h θ + h θ * (h θ ^ (p - 1) - h θ))
          = s * (deriv h θ ^ 2 + h θ * h θ ^ (p - 1) - h θ ^ 2) := by ring
        _ = s * (deriv h θ ^ 2 + h θ ^ p - h θ ^ 2) := by rw [hpow]
    have hwd2 : ∀ θ, HasDerivAt w' ((p + 2) * (h θ) ^ (p - 2) * w θ - 4 * w θ) θ := fun θ => by
      have h1 : HasDerivAt (fun t => (deriv h t) ^ 2) (2 * deriv h θ * deriv (deriv h) θ) θ := by
        rw [show (fun t => (deriv h t) ^ 2) = fun t => deriv h t * deriv h t from funext fun t => sq _]
        exact ((hd2 θ).mul (hd2 θ)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t => (h t) ^ p) (p * (h θ) ^ (p - 1) * deriv h θ) θ := by
        have hcomp := (Real.hasDerivAt_rpow_const (p := p) (Or.inl (hpos θ).ne')).comp θ (hd1 θ)
        exact hcomp
      have h3 : HasDerivAt (fun t => (h t) ^ 2) (2 * h θ * deriv h θ) θ := by
        rw [show (fun t => (h t) ^ 2) = fun t => h t * h t from funext fun t => sq _]
        exact ((hd1 θ).mul (hd1 θ)).congr_deriv (by ring)
      refine (((h1.add h2).sub h3).const_mul s).congr_deriv ?_
      have hpow2 : (h θ) ^ (p - 2) * h θ = (h θ) ^ (p - 1) := by
        conv_lhs => rhs; rw [← Real.rpow_one (h θ)]
        rw [← Real.rpow_add (hpos θ), show p - 2 + 1 = p - 1 by ring]
      dsimp only [w]
      rw [show deriv (deriv h) θ = (h θ) ^ (p - 1) - h θ by linarith [hode θ], ← hpow2]
      ring
    let G : ℝ → ℝ := fun θ =>
      w' θ * Real.sin (2 * (θ - a)) - 2 * w θ * Real.cos (2 * (θ - a))
    have hGd : ∀ θ, HasDerivAt G ((p + 2) * (h θ) ^ (p - 2) * w θ * Real.sin (2 * (θ - a))) θ := fun θ => by
      have harg : HasDerivAt (fun t => 2 * (t - a)) 2 θ :=
        (((hasDerivAt_id' θ).sub_const a).const_mul 2).congr_deriv (mul_one _)
      have h1 : HasDerivAt (fun t => w' t * Real.sin (2 * (t - a)))
          (((p + 2) * (h θ) ^ (p - 2) * w θ - 4 * w θ) * Real.sin (2 * (θ - a)) +
            w' θ * (Real.cos (2 * (θ - a)) * 2)) θ :=
        (hwd2 θ).mul harg.sin
      have h2 : HasDerivAt (fun t => 2 * w t * Real.cos (2 * (t - a)))
          ((2 * w' θ) * Real.cos (2 * (θ - a)) +
            (2 * w θ) * (-Real.sin (2 * (θ - a)) * 2)) θ :=
        ((hwd θ).const_mul 2).mul harg.cos
      exact (h1.sub h2).congr_deriv (by ring)
    have hmono : StrictMonoOn G (Icc a b) :=
      strictMonoOn_of_deriv_pos (convex_Icc a b)
        (fun θ _ => (hGd θ).continuousAt.continuousWithinAt) fun θ hθ => by
          rw [interior_Icc] at hθ
          rw [(hGd θ).deriv]
          have hw_pos : 0 < w θ := by
            have := mul_pos (hpos θ) (hsign θ hθ); dsimp only [w]; linarith
          have hsin_pos : 0 < Real.sin (2 * (θ - a)) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
          exact mul_pos (mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos (hpos θ) _)) hw_pos) hsin_pos
    have hlt : G a < G b := hmono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
    have hGa : G a = 0 := by simp [G, w, hda]
    have hwb : w b = 0 := by simp [w, hdb]
    have hGb : G b = w' b * Real.sin (2 * (b - a)) := by simp [G, hwb]
    have hwb'_np : w' b ≤ 0 := by
      have hslope : Tendsto (fun t => (s * deriv h t - s * deriv h b) / (t - b)) (𝓝[<] b)
          (𝓝 (s * deriv (deriv h) b)) := by
        have hd : Tendsto (slope (fun y => s * deriv h y) b) (𝓝[<] b) (𝓝 (s * deriv (deriv h) b)) :=
          (hasDerivAt_iff_tendsto_slope.mp ((hd2 b).const_mul s)).mono_left
            (nhdsWithin_mono b fun _ ht => ne_of_lt ht)
        exact hd.congr fun t => slope_def_field _ _ _
      have hnp : s * deriv (deriv h) b ≤ 0 := by
        refine le_of_tendsto hslope ?_
        filter_upwards [Ioo_mem_nhdsLT hab] with t ht
        rw [hdb, mul_zero, sub_zero]
        exact div_nonpos_of_nonneg_of_nonpos (hsign t ht).le (by linarith [ht.2])
      have hw'_eq : w' b = h b * (s * deriv (deriv h) b) := by
        have hpow : h b * (h b) ^ (p - 1) = (h b) ^ p := by
          conv_lhs => lhs; rw [← Real.rpow_one (h b)]
          rw [← Real.rpow_add (hpos b), show 1 + (p - 1) = p by ring]
        dsimp only [w']
        rw [hdb, show deriv (deriv h) b = (h b) ^ (p - 1) - h b by linarith [hode b]]
        calc s * (0 ^ 2 + h b ^ p - h b ^ 2)
            = s * (h b * h b ^ (p - 1) - h b ^ 2) := by rw [hpow]; ring
          _ = h b * (s * (h b ^ (p - 1) - h b)) := by ring
      rw [hw'_eq]
      exact mul_nonpos_of_nonneg_of_nonpos (hpos b).le hnp
    have hsin_nn : 0 ≤ Real.sin (2 * (b - a)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hGb_np : G b ≤ 0 := by rw [hGb]; exact mul_nonpos_of_nonpos_of_nonneg hwb'_np hsin_nn
    linarith
  exact ⟨hlower, hupper⟩

/-- Every positive `2π`-periodic `C^∞` solution of `h'' + h = h^{p-1}` with `-2 < p < 1` is
identically `1`. -/
private lemma eq_one_of_periodic_ode {p : ℝ} (hp_lo : -2 < p) (hp_hi : p < 1)
    {h : ℝ → ℝ} (hcd : ContDiff ℝ ∞ h) (hpos : ∀ θ, 0 < h θ)
    (hper : ∀ θ, h (θ + 2 * Real.pi) = h θ)
    (hode : ∀ θ, deriv (deriv h) θ + h θ = (h θ) ^ (p - 1)) :
    ∀ θ, h θ = 1 := by
  have hd1 : ∀ θ, HasDerivAt h (deriv h θ) θ := fun θ =>
    ((hcd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiable one_ne_zero θ).hasDerivAt
  have hcd_d1 : ContDiff ℝ ∞ (deriv h) := (contDiff_infty_iff_deriv.mp hcd).2
  have hd2 : ∀ θ, HasDerivAt (deriv h) (deriv (deriv h) θ) θ := fun θ =>
    ((hcd_d1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiable one_ne_zero θ).hasDerivAt
  have hcd_d2 : ContDiff ℝ ∞ (deriv (deriv h)) := (contDiff_infty_iff_deriv.mp hcd_d1).2
  have hd3 : ∀ θ, HasDerivAt (deriv (deriv h)) (deriv (deriv (deriv h)) θ) θ := fun θ =>
    ((hcd_d2.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiable one_ne_zero θ).hasDerivAt
  have hper_d1 : ∀ θ, deriv h (θ + 2 * Real.pi) = deriv h θ := fun θ => by
    rw [← deriv_comp_add_const h (2 * Real.pi) θ,
      show (fun s => h (s + 2 * Real.pi)) = h from funext hper]
  have hper_d2 : ∀ θ, deriv (deriv h) (θ + 2 * Real.pi) = deriv (deriv h) θ := fun θ => by
    rw [← deriv_comp_add_const (deriv h) (2 * Real.pi) θ,
      show (fun s => deriv h (s + 2 * Real.pi)) = deriv h from funext hper_d1]
  -- Third derivative identity: `h''' + h' = (p - 1) h^{p-2} h'`.
  have hode3 : ∀ θ, deriv (deriv (deriv h)) θ + deriv h θ =
      (p - 1) * (h θ) ^ (p - 2) * deriv h θ := fun θ => by
    have hL : HasDerivAt (fun s => deriv (deriv h) s + h s)
        (deriv (deriv (deriv h)) θ + deriv h θ) θ := (hd3 θ).add (hd1 θ)
    have hR : HasDerivAt (fun s => (h s) ^ (p - 1))
        ((p - 1) * (h θ) ^ (p - 2) * deriv h θ) θ := by
      have hcomp := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl (hpos θ).ne')).comp θ (hd1 θ)
      exact hcomp.congr_deriv (by rw [show p - 1 - 1 = p - 2 by ring])
    have heq : (fun s => deriv (deriv h) s + h s) = fun s => (h s) ^ (p - 1) := funext hode
    rw [heq] at hL; exact hL.unique hR
  -- First integral `E(θ) = (h' θ)² + Φ(h θ)` is constant, and `Φ(t) > Φ(1)` for `t > 0, t ≠ 1`.
  let Φ : ℝ → ℝ := fun t => if p = 0 then t ^ 2 - 2 * Real.log t else t ^ 2 - (2 / p) * t ^ p
  have hΦ_deriv : ∀ {t : ℝ}, 0 < t → HasDerivAt Φ (2 * t - 2 * t ^ (p - 1)) t := fun {t} ht => by
    dsimp only [Φ]
    split_ifs with hp0
    · subst hp0
      have h1 : HasDerivAt (fun s : ℝ => s ^ 2 - 2 * Real.log s) (2 * t - 2 * t⁻¹) t :=
        ((hasDerivAt_pow 2 t).congr_deriv (by ring)).sub ((Real.hasDerivAt_log ht.ne').const_mul 2)
      simpa [show (0 : ℝ) - 1 = -1 by norm_num, Real.rpow_neg_one] using h1
    · have h1 : HasDerivAt (fun s : ℝ => s ^ 2 - (2 / p) * s ^ p)
          (2 * t - (2 / p) * (p * t ^ (p - 1))) t :=
        ((hasDerivAt_pow 2 t).congr_deriv (by ring)).sub
          ((Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')).const_mul (2 / p))
      exact h1.congr_deriv (by field_simp [hp0])
  have hΦ_strict_min : ∀ {t : ℝ}, 0 < t → t ≠ 1 → Φ 1 < Φ t := fun {t} ht hne => by
    have hlt_pow : ∀ {s : ℝ}, 0 < s → s < 1 → s < s ^ (p - 1) := fun {s} hs hs1 => by
      have h1 : (1 : ℝ) < s ^ (p - 2) := by
        have : s ^ (2 - p) < 1 ^ (2 - p) := Real.rpow_lt_rpow hs.le hs1 (by linarith)
        rw [Real.one_rpow] at this
        rw [show p - 2 = -(2 - p) by ring, Real.rpow_neg hs.le]
        exact (one_lt_inv₀ (Real.rpow_pos_of_pos hs _)).mpr this
      calc s = s * 1 := (mul_one s).symm
        _ < s * s ^ (p - 2) := mul_lt_mul_of_pos_left h1 hs
        _ = s ^ (1 + (p - 2)) := by rw [Real.rpow_add hs, Real.rpow_one]
        _ = s ^ (p - 1) := by congr 1; ring
    have hgt_pow : ∀ {s : ℝ}, 1 < s → s ^ (p - 1) < s := fun {s} hs1 => by
      have hs : 0 < s := zero_lt_one.trans hs1
      have h1 : s ^ (p - 2) < 1 := by
        have : 1 ^ (2 - p) < s ^ (2 - p) := Real.rpow_lt_rpow zero_le_one hs1 (by linarith)
        rw [Real.one_rpow] at this
        rw [show p - 2 = -(2 - p) by ring, Real.rpow_neg hs.le]
        exact (inv_lt_one_iff₀.mpr (Or.inr this))
      calc s ^ (p - 1) = s ^ (1 + (p - 2)) := by congr 1; ring
        _ = s * s ^ (p - 2) := by rw [Real.rpow_add hs, Real.rpow_one]
        _ < s * 1 := mul_lt_mul_of_pos_left h1 hs
        _ = s := mul_one s
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hanti : StrictAntiOn Φ (Icc t 1) := strictAntiOn_of_deriv_neg (convex_Icc t 1)
        (fun s hs => (hΦ_deriv (ht.trans_le hs.1)).continuousAt.continuousWithinAt)
        fun s hs => by
          rw [interior_Icc] at hs
          rw [(hΦ_deriv (ht.trans hs.1)).deriv]; linarith [hlt_pow (ht.trans hs.1) hs.2]
      exact hanti (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
    · have hmono : StrictMonoOn Φ (Icc 1 t) := strictMonoOn_of_deriv_pos (convex_Icc 1 t)
        (fun s hs => (hΦ_deriv (zero_lt_one.trans_le hs.1)).continuousAt.continuousWithinAt)
        fun s hs => by
          rw [interior_Icc] at hs
          rw [(hΦ_deriv (zero_lt_one.trans hs.1)).deriv]; linarith [hgt_pow hs.1]
      exact hmono (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt
  let E : ℝ → ℝ := fun θ => (deriv h θ) ^ 2 + Φ (h θ)
  have hE_const : ∀ θ₁ θ₂, E θ₁ = E θ₂ := fun θ₁ θ₂ => by
    have hEd : ∀ θ, HasDerivAt E 0 θ := fun θ => by
      have h1 : HasDerivAt (fun s => (deriv h s) ^ 2) (2 * deriv h θ * deriv (deriv h) θ) θ := by
        rw [show (fun s => (deriv h s) ^ 2) = fun s => deriv h s * deriv h s from funext fun s => sq _]
        exact ((hd2 θ).mul (hd2 θ)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s => Φ (h s)) ((2 * h θ - 2 * (h θ) ^ (p - 1)) * deriv h θ) θ :=
        (hΦ_deriv (hpos θ)).comp θ (hd1 θ)
      refine (h1.add h2).congr_deriv ?_
      rw [show deriv (deriv h) θ = (h θ) ^ (p - 1) - h θ by linarith [hode θ]]; ring
    exact is_const_of_deriv_eq_zero (fun s => (hEd s).differentiableAt) (fun s => (hEd s).deriv) θ₁ θ₂
  have hsturm : ∀ {a b s : ℝ}, a < b → (s = 1 ∨ s = -1) →
      deriv h a = 0 → deriv h b = 0 → (∀ θ ∈ Ioo a b, 0 < s * deriv h θ) →
      Real.pi / 2 < b - a ∧ b - a < Real.pi := fun hab hs hda hdb hsign =>
    planar_sturm_bounds hp_lo hp_hi hpos hode hd1 hd2 hd3 hode3 hab hs hda hdb hsign
  -- Suppose for contradiction `h` is not identically `1`.
  by_contra hnot
  push Not at hnot
  obtain ⟨θ_bad, hθ_bad⟩ := hnot
  have hE_gt : ∀ θ, Φ 1 < E θ := fun θ => by
    rw [hE_const θ θ_bad]
    have := hΦ_strict_min (hpos θ_bad) hθ_bad
    dsimp only [E]; nlinarith [sq_nonneg (deriv h θ_bad)]
  have hcrit_ne1 : ∀ c, deriv h c = 0 → h c ≠ 1 := fun c hdc heq => by
    have := hE_gt c; dsimp only [E] at this; rw [hdc, heq] at this; linarith
  have hdd_sign : ∀ c, deriv h c = 0 →
      (h c < 1 → 0 < deriv (deriv h) c) ∧ (1 < h c → deriv (deriv h) c < 0) := fun c _ => by
    have h2 := hode c
    constructor
    · intro hlt
      have h1 : h c < (h c) ^ (p - 1) := by
        have hgt : (1 : ℝ) < (h c) ^ (p - 2) := by
          have : (h c) ^ (2 - p) < 1 ^ (2 - p) := Real.rpow_lt_rpow (hpos c).le hlt (by linarith)
          rw [Real.one_rpow] at this
          rw [show p - 2 = -(2 - p) by ring, Real.rpow_neg (hpos c).le]
          exact (one_lt_inv₀ (Real.rpow_pos_of_pos (hpos c) _)).mpr this
        calc h c = h c * 1 := (mul_one _).symm
          _ < h c * (h c) ^ (p - 2) := mul_lt_mul_of_pos_left hgt (hpos c)
          _ = (h c) ^ (1 + (p - 2)) := by rw [Real.rpow_add (hpos c), Real.rpow_one]
          _ = (h c) ^ (p - 1) := by congr 1; ring
      linarith
    · intro hgt
      have h1 : (h c) ^ (p - 1) < h c := by
        have hlt : (h c) ^ (p - 2) < 1 := by
          have : 1 ^ (2 - p) < (h c) ^ (2 - p) := Real.rpow_lt_rpow zero_le_one hgt (by linarith)
          rw [Real.one_rpow] at this
          rw [show p - 2 = -(2 - p) by ring, Real.rpow_neg (hpos c).le]
          exact inv_lt_one_iff₀.mpr (Or.inr this)
        calc (h c) ^ (p - 1) = (h c) ^ (1 + (p - 2)) := by congr 1; ring
          _ = h c * (h c) ^ (p - 2) := by rw [Real.rpow_add (hpos c), Real.rpow_one]
          _ < h c * 1 := mul_lt_mul_of_pos_left hlt (hpos c)
          _ = h c := mul_one _
      linarith
  -- Step 1: Global minimum `a₀` of `h` on `[0, 2π]` (hence on all of `ℝ` by `2π`-periodicity).
  obtain ⟨a₀, ha₀_mem, ha₀_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by linarith [Real.pi_pos]))
    (hcd.continuous.continuousOn (s := Icc 0 (2 * Real.pi)))
  have ha₀_glob : ∀ θ, h a₀ ≤ h θ := fun θ => by
    let k : ℤ := ⌊θ / (2 * Real.pi)⌋
    let θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have hθ'_mem : θ' ∈ Icc 0 (2 * Real.pi) := by
      have h2pi : 0 < 2 * Real.pi := by positivity
      constructor
      · have := Int.floor_le (θ / (2 * Real.pi))
        have := (le_div_iff₀ h2pi).mp this
        dsimp only [θ', k]; linarith
      · have := Int.lt_floor_add_one (θ / (2 * Real.pi))
        have := (div_lt_iff₀ h2pi).mp this
        dsimp only [θ', k]; linarith
    have hper_int : ∀ n : ℤ, ∀ x : ℝ, h (x + (n : ℝ) * (2 * Real.pi)) = h x := fun n => by
      induction n using Int.induction_on with
      | zero => intro x; simp
      | succ m ih =>
        intro x
        rw [show x + (((m : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (x + ((m : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi by push_cast; ring, hper, ih x]
      | pred m ih =>
        intro x
        have h1 := hper (x + ((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
        rw [show x + ((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
          x + ((-(m : ℤ) : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring] at h1
        rw [← h1]; exact ih x
    have hheq : h θ = h θ' := by
      rw [show θ = θ' + (k : ℝ) * (2 * Real.pi) by dsimp only [θ']; ring]
      exact hper_int k θ'
    rw [hheq]; exact ha₀_min hθ'_mem
  have hda₀ : deriv h a₀ = 0 :=
    IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall ha₀_glob)
  have hdda₀_pos : 0 < deriv (deriv h) a₀ := by
    rcases lt_or_gt_of_ne (hcrit_ne1 a₀ hda₀) with hlt | hgt
    · exact (hdd_sign a₀ hda₀).1 hlt
    · -- Impossible: if `h a₀ > 1`, then `h > 1` everywhere so `h'' < 0` everywhere, contradicting `2π`-periodicity.
      exfalso
      have hdd_neg : ∀ θ, deriv (deriv h) θ < 0 := fun θ => by
        have h1 : 1 < h θ := hgt.trans_le (ha₀_glob θ)
        have hode_t := hode θ
        have hpow : (h θ) ^ (p - 1) < h θ := by
          have hlt : (h θ) ^ (p - 2) < 1 := by
            have : 1 ^ (2 - p) < (h θ) ^ (2 - p) := Real.rpow_lt_rpow zero_le_one h1 (by linarith)
            rw [Real.one_rpow] at this
            rw [show p - 2 = -(2 - p) by ring, Real.rpow_neg (hpos θ).le]
            exact inv_lt_one_iff₀.mpr (Or.inr this)
          calc (h θ) ^ (p - 1) = (h θ) ^ (1 + (p - 2)) := by congr 1; ring
            _ = h θ * (h θ) ^ (p - 2) := by rw [Real.rpow_add (hpos θ), Real.rpow_one]
            _ < h θ * 1 := mul_lt_mul_of_pos_left hlt (hpos θ)
            _ = h θ := mul_one _
        linarith
      have hanti := strictAnti_of_deriv_neg (f := deriv h) hdd_neg
      have hlt := hanti (show a₀ < a₀ + 2 * Real.pi by linarith [Real.pi_pos])
      rw [hper_d1 a₀] at hlt; exact lt_irrefl _ hlt
  -- Helper: from any zero `c < a₀ + 2π` with `s * h''(c) > 0`, extract the next zero `d ∈ (c, a₀ + 2π]`
  -- with `s * h' > 0` on `(c, d)`, hence `π / 2 < d - c < π` and `s * h''(d) < 0`!
  have hnext_zero : ∀ {c s : ℝ}, c < a₀ + 2 * Real.pi → (s = 1 ∨ s = -1) →
      deriv h c = 0 → 0 < s * deriv (deriv h) c →
      ∃ d : ℝ, c < d ∧ d ≤ a₀ + 2 * Real.pi ∧ deriv h d = 0 ∧
        (Real.pi / 2 < d - c ∧ d - c < Real.pi) ∧ s * deriv (deriv h) d < 0 := by
    intro c s hc hs hdc hddc
    -- Since `s * h''(c) > 0` and `s * h'(c) = 0`, `s * h' > 0` on `(c, c + δ)`.
    have hslope : Tendsto (fun t => (s * deriv h t - s * deriv h c) / (t - c)) (𝓝[>] c)
        (𝓝 (s * deriv (deriv h) c)) := by
      have hd : Tendsto (slope (fun y => s * deriv h y) c) (𝓝[>] c) (𝓝 (s * deriv (deriv h) c)) :=
        (hasDerivAt_iff_tendsto_slope.mp ((hd2 c).const_mul s)).mono_left
          (nhdsWithin_mono c fun _ ht => ne_of_gt ht)
      exact hd.congr fun t => slope_def_field _ _ _
    have hev_pos : ∀ᶠ t in 𝓝[>] c, 0 < s * deriv h t := by
      filter_upwards [hslope.eventually (Ioi_mem_nhds hddc), self_mem_nhdsWithin] with t ht1 ht2
      rw [hdc, mul_zero, sub_zero] at ht1
      have := mul_pos ht1 (sub_pos.mpr ht2)
      rwa [div_mul_cancel₀ _ (sub_pos.mpr ht2).ne'] at this
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_pos
    obtain ⟨δ, hδ, hδ_pos⟩ := hev_pos
    let Zset : Set ℝ := {t | c < t ∧ s * deriv h t ≤ 0}
    have hZ_ne : Zset.Nonempty := ⟨a₀ + 2 * Real.pi, hc, by rw [hper_d1, hda₀, mul_zero]⟩
    have hZ_bdd : BddBelow Zset := ⟨c + min δ ((a₀ + 2 * Real.pi - c) / 2), fun t ht => by
      by_contra hlt; push Not at hlt
      have hpos_t : 0 < s * deriv h t := hδ_pos (by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
        linarith [min_le_left δ ((a₀ + 2 * Real.pi - c) / 2)]) ht.1
      linarith [ht.2]⟩
    set d : ℝ := sInf Zset
    have hcd_lt : c < d := by
      have hge := le_csInf hZ_ne hZ_bdd.some_mem
      have : c + min δ ((a₀ + 2 * Real.pi - c) / 2) ≤ d := le_csInf hZ_ne fun t ht => by
        by_contra hlt; push Not at hlt
        have hpos_t : 0 < s * deriv h t := hδ_pos (by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
          linarith [min_le_left δ ((a₀ + 2 * Real.pi - c) / 2)]) ht.1
        linarith [ht.2]
      linarith [lt_min hδ (half_pos (sub_pos.mpr hc))]
    have hd_le : d ≤ a₀ + 2 * Real.pi := csInf_le hZ_bdd ⟨hc, by rw [hper_d1, hda₀, mul_zero]⟩
    have hpos_Ioo : ∀ θ ∈ Ioo c d, 0 < s * deriv h θ := fun θ hθ => by
      by_contra hle; push Not at hle
      have := csInf_le hZ_bdd ⟨hθ.1, hle⟩
      linarith [hθ.2]
    have hdd_eq0 : deriv h d = 0 := by
      have hle0 : s * deriv h d ≤ 0 := by
        have hmem_cl : d ∈ closure Zset := csInf_mem_closure hZ_ne hZ_bdd
        have hcont : Continuous (fun t => s * deriv h t) := continuous_const.mul hcd_d1.continuous
        obtain ⟨seq, hsm, hsl⟩ := mem_closure_iff_seq_limit.mp hmem_cl
        exact le_of_tendsto (hcont.continuousAt.tendsto.comp hsl) (Eventually.of_forall fun k => (hsm k).2)
      have hge0 : 0 ≤ s * deriv h d := by
        have hcont : Continuous (fun t => s * deriv h t) := continuous_const.mul hcd_d1.continuous
        refine ge_of_tendsto (hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio d))) ?_
        filter_upwards [Ioo_mem_nhdsLT hcd_lt] with t ht
        exact (hpos_Ioo t ht).le
      have h0 : s * deriv h d = 0 := le_antisymm hle0 hge0
      have hsne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
      exact (mul_eq_zero.mp h0).resolve_left hsne
    have hbounds := hsturm hcd_lt hs hdc hdd_eq0 hpos_Ioo
    have hddd_neg : s * deriv (deriv h) d < 0 := by
      have hslope_d : Tendsto (fun t => (s * deriv h t - s * deriv h d) / (t - d)) (𝓝[<] d)
          (𝓝 (s * deriv (deriv h) d)) := by
        have hd : Tendsto (slope (fun y => s * deriv h y) d) (𝓝[<] d) (𝓝 (s * deriv (deriv h) d)) :=
          (hasDerivAt_iff_tendsto_slope.mp ((hd2 d).const_mul s)).mono_left
            (nhdsWithin_mono d fun _ ht => ne_of_lt ht)
        exact hd.congr fun t => slope_def_field _ _ _
      have hnp : s * deriv (deriv h) d ≤ 0 := by
        refine le_of_tendsto hslope_d ?_
        filter_upwards [Ioo_mem_nhdsLT hcd_lt] with t ht
        rw [hdd_eq0, mul_zero, sub_zero]
        exact div_nonpos_of_nonneg_of_nonpos (hpos_Ioo t ht).le (by linarith [ht.2])
      have hne0 : deriv (deriv h) d ≠ 0 := by
        rcases lt_or_gt_of_ne (hcrit_ne1 d hdd_eq0) with hlt | hgt
        · exact ((hdd_sign d hdd_eq0).1 hlt).ne'
        · exact ((hdd_sign d hdd_eq0).2 hgt).ne
      have hsne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
      exact lt_of_le_of_ne hnp (mul_ne_zero hsne hne0)
    exact ⟨d, hcd_lt, hd_le, hdd_eq0, hbounds, hddd_neg⟩
  -- Chain 4 half-periods `a₀ < a₁ < a₂ < a₃ < a₄ ≤ a₀ + 2π`: contradiction!
  obtain ⟨a₁, ha₀₁, _, hda₁, ⟨h1_lo, h1_hi⟩, hdda₁⟩ :=
    hnext_zero (show a₀ < a₀ + 2 * Real.pi by linarith [Real.pi_pos]) (Or.inl rfl) hda₀ (by linarith)
  have ha₁_lt : a₁ < a₀ + 2 * Real.pi := by linarith [Real.pi_pos]
  obtain ⟨a₂, ha₁₂, _, hda₂, ⟨h2_lo, h2_hi⟩, hdda₂⟩ :=
    hnext_zero ha₁_lt (Or.inr rfl) hda₁ (by linarith)
  have ha₂_lt : a₂ < a₀ + 2 * Real.pi := by linarith
  obtain ⟨a₃, ha₂₃, ha₃_le, hda₃, ⟨h3_lo, _⟩, hdda₃⟩ :=
    hnext_zero ha₂_lt (Or.inl rfl) hda₂ (by linarith)
  have ha₃_lt : a₃ < a₀ + 2 * Real.pi := by
    refine lt_of_le_of_ne ha₃_le fun heq => ?_
    rw [heq, hper_d2 a₀] at hdda₃; linarith
  obtain ⟨a₄, _, ha₄_le, _, ⟨h4_lo, _⟩, _⟩ :=
    hnext_zero ha₃_lt (Or.inr rfl) hda₃ (by linarith)
  linarith

set_option maxHeartbeats 600000 in
/-- **Planar Brendle–Choi–Daskalopoulos uniqueness (`n = 2`, `-2 < p < 1`)**:
every smooth strictly convex body `L ∈ 𝒦_o` in `ℝ²` satisfying
`L.gaussCurvature u = (L.innerSupportFun u.1) ^ (1 - p)` on `𝕊¹` equals `unitBall 2`. -/
theorem bcd_ball_uniqueness_unit_two {p : ℝ} (hp_lo : -2 < p) (hp_hi : p < 1)
    {L : ConvexBody (E 2)} (hL : HasOriginInInterior L)
    (hL_sm : L.IsSmoothStrictlyConvex)
    (hK_eq : ∀ u : Sphere 2, L.gaussCurvature u = (L.innerSupportFun u.1) ^ (1 - p)) :
    L = unitBall 2 := by
  let e : ℝ → E 2 := fun θ => WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
  let v : ℝ → E 2 := fun θ => WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]
  have he_norm : ∀ θ, ‖e θ‖ = 1 := fun θ => by
    have hsq : ‖e θ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [e, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (e θ)]
  have hv_norm : ∀ θ, ‖v θ‖ = 1 := fun θ => by
    have hsq : ‖v θ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [v, Real.norm_eq_abs, sq_abs, Real.sin_sq_add_cos_sq]
    nlinarith [norm_nonneg (v θ)]
  have hev_orth : ∀ θ, ⟪e θ, v θ⟫ = 0 := fun θ => by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e, v]; ring
  have he_cd : ContDiff ℝ ∞ e := by
    have heq : e = fun θ => Real.cos θ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        Real.sin θ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      funext θ; ext i; fin_cases i <;> simp [e]
    rw [heq]
    exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)
  have he_d : ∀ θ, HasDerivAt e (v θ) θ := fun θ => by
    have h1 : HasDerivAt (fun s => Real.cos s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        Real.sin s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        ((-Real.sin θ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          Real.cos θ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) θ :=
      ((Real.hasDerivAt_cos θ).smul_const _).add ((Real.hasDerivAt_sin θ).smul_const _)
    convert h1 using 1
    · funext s; ext i; fin_cases i <;> simp [e]
    · ext i; fin_cases i <;> simp [v]
  have hv_d : ∀ θ, HasDerivAt v (-(e θ)) θ := fun θ => by
    have h1 : HasDerivAt (fun s => (-Real.sin s) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        Real.cos s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        ((-Real.cos θ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (-Real.sin θ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) θ :=
      (((Real.hasDerivAt_sin θ).neg).smul_const _).add ((Real.hasDerivAt_cos θ).smul_const _)
    convert h1 using 1
    · funext s; ext i; fin_cases i <;> simp [v]
    · ext i; fin_cases i <;> simp [e]
  let h : ℝ → ℝ := fun θ => L.innerSupportFun (e θ)
  have hh_cd : ContDiff ℝ ∞ h := by
    rw [← contDiffOn_univ]
    exact hL_sm.contDiffOn.comp he_cd.contDiffOn fun θ _ =>
      norm_pos_iff.mp (by rw [he_norm θ]; exact one_pos)
  have hh_pos : ∀ θ, 0 < h θ := fun θ => by
    let u : Sphere 2 := ⟨e θ, mem_sphere_zero_iff_norm.mpr (he_norm θ)⟩
    change 0 < L.innerSupportFun u.1
    rw [← supportFn_eq_innerSupportFun]
    exact supportOnSphere_pos_of_hasOriginInInterior hL u
  have hh_per : ∀ θ, h (θ + 2 * Real.pi) = h θ := fun θ => by
    dsimp only [h]; congr 1; ext i; fin_cases i <;> simp [e, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hh_cd2 : ContDiffOn ℝ 2 L.innerSupportFun ({0}ᶜ : Set (E 2)) := hL_sm.isC2Plus.1
  have hh_d1 : ∀ θ, deriv h θ = ⟪∇ L.innerSupportFun (e θ), v θ⟫ := fun θ => by
    have hne : e θ ≠ 0 := norm_pos_iff.mp (by rw [he_norm θ]; exact one_pos)
    have hdiff : DifferentiableAt ℝ L.innerSupportFun (e θ) :=
      (hh_cd2.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hne)).differentiableAt (by norm_num)
    have hd := hdiff.hasGradientAt.hasFDerivAt.comp_hasDerivAt θ (he_d θ)
    rw [toDual_apply_apply] at hd
    exact hd.deriv
  have hh_d2 : ∀ θ, deriv (deriv h) θ + h θ = ⟪fderiv ℝ (∇ L.innerSupportFun) (e θ) (v θ), v θ⟫ := fun θ => by
    have hne : e θ ≠ 0 := norm_pos_iff.mp (by rw [he_norm θ]; exact one_pos)
    have hgr_diff : DifferentiableAt ℝ (∇ L.innerSupportFun) (e θ) := by
      have h1 : ContDiffOn ℝ 1 (∇ L.innerSupportFun) ({0}ᶜ : Set (E 2)) :=
        (toDual ℝ (E 2)).symm.contDiff.comp_contDiffOn
          (hh_cd2.fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl)
      exact (h1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hne)).differentiableAt one_ne_zero
    have hd : HasDerivAt (deriv h)
        (⟪∇ L.innerSupportFun (e θ), -(e θ)⟫ + ⟪fderiv ℝ (∇ L.innerSupportFun) (e θ) (v θ), v θ⟫) θ := by
      rw [show deriv h = fun s => ⟪∇ L.innerSupportFun (e s), v s⟫ from funext hh_d1]
      have hcomp : HasDerivAt (fun s => ∇ L.innerSupportFun (e s))
          (fderiv ℝ (∇ L.innerSupportFun) (e θ) (v θ)) θ :=
        hgr_diff.hasFDerivAt.comp_hasDerivAt θ (he_d θ)
      exact hcomp.inner ℝ (hv_d θ)
    have heuler : ⟪∇ L.innerSupportFun (e θ), e θ⟫ = h θ :=
      ConvexBody.inner_gradient_self_eq hh_cd2 (fun z _ ht => L.innerSupportFun_smul_of_nonneg z ht) hne
    rw [hd.deriv, inner_neg_right, heuler]; ring
  have hh_ode : ∀ θ, deriv (deriv h) θ + h θ = (h θ) ^ (p - 1) := fun θ => by
    let u : Sphere 2 := ⟨e θ, mem_sphere_zero_iff_norm.mpr (he_norm θ)⟩
    let v_sub : (ℝ ∙ u.1)ᗮ := ⟨v θ, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (hev_orth θ)⟩
    have hv_sub_norm : ‖v_sub‖ = 1 := hv_norm θ
    have hfin : Module.finrank ℝ (ℝ ∙ u.1)ᗮ = 1 := by
      have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u.1)
      have h2 : Module.finrank ℝ (ℝ ∙ u.1) = 1 :=
        finrank_span_singleton (norm_pos_iff.mp (by rw [he_norm θ]; exact one_pos))
      rw [finrank_euclideanSpace_fin, h2] at h1; omega
    have hb_ind : LinearIndependent ℝ (fun _ : Fin 1 => v_sub) := by
      rw [linearIndependent_unique_iff]
      intro h0; have := congrArg (‖·‖) h0; rw [hv_sub_norm, norm_zero] at this; norm_num at this
    let b : Module.Basis (Fin 1) ℝ (ℝ ∙ u.1)ᗮ :=
      Module.Basis.mk hb_ind (Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card hb_ind, Fintype.card_fin, hfin])).ge
    have hb0 : b 0 = v_sub := by simp [b, Module.Basis.mk_apply]
    let T := ConvexBody.tangentialHessian L.innerSupportFun u.1
    have hdet : LinearMap.det T = ⟪T v_sub, v_sub⟫ := by
      rw [← LinearMap.det_toMatrix b, Matrix.det_fin_one, LinearMap.toMatrix_apply, hb0]
      have hrepr : T v_sub = (b.repr (T v_sub) 0) • v_sub := by
        have := (b.sum_repr (T v_sub)).symm
        simpa [Fin.sum_univ_one, hb0] using this
      conv_rhs => rw [hrepr]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hv_sub_norm, one_pow, mul_one]
    have htang_eq : ⟪T v_sub, v_sub⟫ = ⟪fderiv ℝ (∇ L.innerSupportFun) (e θ) (v θ), v θ⟫ :=
      ConvexBody.inner_tangentialHessian_eq L.innerSupportFun u.1 v_sub v_sub
    rw [hh_d2 θ, ← htang_eq, ← hdet, hL_sm.isC2Plus.det_tangentialHessian_eq_inv_gaussCurvature u,
      hK_eq u, ← Real.rpow_neg (hh_pos θ).le, show -(1 - p) = p - 1 by ring]
  have hh_one : ∀ θ, h θ = 1 := eq_one_of_periodic_ode hp_lo hp_hi hh_cd hh_pos hh_per hh_ode
  have hconst : ∀ u : Sphere 2, L.innerSupportFun u.1 = 1 := fun u => by
    have hun : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hsq : u.1 0 ^ 2 + u.1 1 ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq u.1
      rw [hun, one_pow, Fin.sum_univ_two] at this
      simpa [Real.norm_eq_abs, sq_abs] using this.symm
    obtain ⟨θ, hcos, hsin⟩ : ∃ θ : ℝ, Real.cos θ = u.1 0 ∧ Real.sin θ = u.1 1 := by
      refine ⟨Complex.arg ⟨u.1 0, u.1 1⟩, ?_, ?_⟩
      · have hnorm_c : ‖(⟨u.1 0, u.1 1⟩ : ℂ)‖ = 1 := by
          rw [Complex.norm_def, Complex.normSq_mk, show u.1 0 * u.1 0 + u.1 1 * u.1 1 = 1 by linarith,
            Real.sqrt_one]
        simpa [hnorm_c] using Complex.cos_arg (x := ⟨u.1 0, u.1 1⟩) (by
          intro h0; rw [h0, norm_zero] at hnorm_c; norm_num at hnorm_c)
      · have hnorm_c : ‖(⟨u.1 0, u.1 1⟩ : ℂ)‖ = 1 := by
          rw [Complex.norm_def, Complex.normSq_mk, show u.1 0 * u.1 0 + u.1 1 * u.1 1 = 1 by linarith,
            Real.sqrt_one]
        simpa [hnorm_c] using Complex.sin_arg (x := ⟨u.1 0, u.1 1⟩)
    have hue : u.1 = e θ := by ext i; fin_cases i <;> simp [e, hcos, hsin]
    rw [hue]; exact hh_one θ
  simpa using eq_smul_unitBall_of_innerSupportFun_const one_pos hconst

end PlanarODE

end

end CurvatureImageIterations
