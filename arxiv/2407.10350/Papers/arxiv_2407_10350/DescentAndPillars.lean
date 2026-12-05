module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Csaba László, "A proximal-gradient
   inertial algorithm with Tikhonov regularization: strong convergence to the minimal norm
   solution", arXiv:2407.10350, https://arxiv.org/abs/2407.10350. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10350.Defs
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.StrongSmooth

/-!
# Modified Descent Inequalities, Tikhonov Splitting, and Lyapunov Pillar Lemmas

Descent and Beck–Teboulle proximal-gradient inequalities with negative gradient-difference slack,
Tikhonov-regularized smooth/composite objectives, the three algebraic and strong-convexity
pillar lemmas, and the
one-step Lyapunov energy inequality (`\eqref{energy}`).

## Main declarations

* `Papers.arxiv_2407_10350.descent_lemma`,
  `Papers.arxiv_2407_10350.grad_coercivity_bregman`,
  `Papers.arxiv_2407_10350.modified_descent_f3`,
  `Papers.arxiv_2407_10350.modified_descent_f4`: classical and modified gradient descent bounds
  with `‖∇g(y) - ∇g(x)‖^2` slack.
* `Papers.arxiv_2407_10350.modified_beck_teboulle_f5`,
  `Papers.arxiv_2407_10350.modified_beck_teboulle_f6`: extended Beck–Teboulle proximal-gradient
  three-point inequalities.
* `Papers.arxiv_2407_10350.tikhonovSmooth`, `Papers.arxiv_2407_10350.tikhonovGrad`,
  `Papers.arxiv_2407_10350.tikhonovObj`, `Papers.arxiv_2407_10350.convexOn_tikhonovSmooth`,
  `Papers.arxiv_2407_10350.strongConvexOn_tikhonovSmooth`,
  `Papers.arxiv_2407_10350.hasLipschitzGrad_tikhonovSmooth`,
  `Papers.arxiv_2407_10350.tikhonov_beck_teboulle_tf4`: Tikhonov-regularized composite
  objectives and `(TIREPROG-str)` three-point inequality.
* `Papers.arxiv_2407_10350.strongConvexOn_tikhonovObj`,
  `Papers.arxiv_2407_10350.tikhonovObj_sub_min_ge`,
  `Papers.arxiv_2407_10350.pillar_left_side_bound`,
  `Papers.arxiv_2407_10350.pillar_left_side_bound_of_mem_subdifferential`,
  `Papers.arxiv_2407_10350.pillar_left_side_no_eps`: strong-convexity quadratic growth and
  weighted telescoping inequalities for `F_k`.
* `Papers.arxiv_2407_10350.etaSeq`, `Papers.arxiv_2407_10350.etaSeq_succ_eq_reletan`,
  `Papers.arxiv_2407_10350.etaSeq_succ_eq_affine`,
  `Papers.arxiv_2407_10350.etaSeq_inner_identity`,
  `Papers.arxiv_2407_10350.etaSeq_no_eps_valid`: auxiliary extrapolated sequence `η_k`, affine
  representation, and inner-product identity.
* `Papers.arxiv_2407_10350.energyFunctional`,
  `Papers.arxiv_2407_10350.energyFunctional_succ_sub_le`: Lyapunov energy functional `E_k` and
  its one-step inequality.

## Source correspondence

*  (`proxgradtikhonovnew1.tex:859-861`): `descent_lemma`.
*  (`proxgradtikhonovnew1.tex:865-867`): `grad_coercivity_bregman`.
* , `\eqref{f3}`, `\eqref{f4}` (`proxgradtikhonovnew1.tex:870-878`):
  `modified_descent_f3`, `modified_descent_f4`.
* , `\eqref{f5}`, `\eqref{f6}` (`proxgradtikhonovnew1.tex:882-930`):
  `modified_beck_teboulle_f5`, `modified_beck_teboulle_f6`.
* , `\eqref{tf4}` (`proxgradtikhonovnew1.tex:315-338`):
  `tikhonovSmooth`, `tikhonovGrad`, `tikhonovObj`, `convexOn_tikhonovSmooth`,
  `strongConvexOn_tikhonovSmooth`, `hasLipschitzGrad_tikhonovSmooth`,
  `tikhonov_beck_teboulle_tf4`.
* , , `\eqref{leftsidenoeps}`
  (`proxgradtikhonovnew1.tex:946-1014`): `strongConvexOn_tikhonovObj`, `tikhonovObj_sub_min_ge`,
  `pillar_left_side_bound`, `pillar_left_side_bound_of_mem_subdifferential`,
  `pillar_left_side_no_eps`.
* , `\eqref{reletan}`, `\eqref{convcombetan}`, ,
  `\eqref{leftreldif}`,  (`proxgradtikhonovnew1.tex:1019-1094`):
  `etaSeq`, `etaSeq_succ_eq_reletan`, `etaSeq_succ_eq_affine`, `etaSeq_inner_identity`,
  `etaSeq_no_eps_valid`.
* `\eqref{energy}` (`proxgradtikhonovnew1.tex:367, 438-441`): `energyFunctional`,
  `energyFunctional_succ_sub_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2407_10350

/-! ### Modified descent and Beck–Teboulle proximal-gradient inequalities (Appendix A) -/

section ModifiedDescent

/-- **Descent Lemma**: for `g : H → ℝ` with `L_g`-Lipschitz gradient `gradG`,
`g x ≤ g y + ⟪gradG y, x - y⟫ + L_g / 2 * ‖y - x‖ ^ 2`. -/
theorem descent_lemma {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L_g : ℝ} {g : H → ℝ} {gradG : H → H}
    (hg : TauCeti.HasLipschitzGrad L_g g gradG) (x y : H) :
    g x ≤ g y + ⟪gradG y, x - y⟫ + L_g / 2 * ‖y - x‖ ^ 2 := by
  simpa only [norm_sub_rev x y] using hg.apply_le_add_inner_add_div_norm_sq y x

/-- **Gradient cocoercivity Bregman bound**: for convex `g` with
`L_g`-Lipschitz gradient (`0 < L_g`),
`1 / (2 * L_g) * ‖gradG y - gradG x‖ ^ 2 + ⟪gradG y, x - y⟫ + g y ≤ g x`. -/
theorem grad_coercivity_bregman {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L_g : ℝ} {g : H → ℝ} {gradG : H → H}
    (hL : 0 < L_g) (hconv : ConvexOn ℝ Set.univ g)
    (hg : TauCeti.HasLipschitzGrad L_g g gradG) (x y : H) :
    1 / (2 * L_g) * ‖gradG y - gradG x‖ ^ 2 + ⟪gradG y, x - y⟫ + g y ≤ g x := by
  have hb := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hL hconv hg.hasFDerivAt
    hg.apply_le_add_inner_add_div_norm_sq y x
  rw [norm_sub_rev (gradG x) (gradG y)] at hb
  linarith

/-- **Modified descent lemma, general stepsize** (, `\eqref{f3}`):
for `0 < L_g` and convex `L_g`-smooth `g`,
`g (y - s • gradG y) ≤ g x + ⟪gradG y, y - x⟫ + (L_g / 2 * s ^ 2 - s) * ‖gradG y‖ ^ 2 -`
`1 / (2 * L_g) * ‖gradG y - gradG x‖ ^ 2`. -/
theorem modified_descent_f3 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L_g : ℝ} (s : ℝ) {g : H → ℝ} {gradG : H → H}
    (hL : 0 < L_g) (hconv : ConvexOn ℝ Set.univ g)
    (hg : TauCeti.HasLipschitzGrad L_g g gradG) (x y : H) :
    g (y - s • gradG y) ≤ g x + ⟪gradG y, y - x⟫ +
      (L_g / 2 * s ^ 2 - s) * ‖gradG y‖ ^ 2 - 1 / (2 * L_g) * ‖gradG y - gradG x‖ ^ 2 := by
  have hd := descent_lemma hg (y - s • gradG y) y
  have hb := grad_coercivity_bregman hL hconv hg x y
  have hsub1 : (y - s • gradG y) - y = -(s • gradG y) := by abel
  have hsub2 : y - (y - s • gradG y) = s • gradG y := by abel
  have hin1 : ⟪gradG y, (y - s • gradG y) - y⟫ = -s * ‖gradG y‖ ^ 2 := by
    rw [hsub1, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hnorm : ‖y - (y - s • gradG y)‖ ^ 2 = s ^ 2 * ‖gradG y‖ ^ 2 := by
    rw [hsub2, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hin2 : ⟪gradG y, y - x⟫ = -⟪gradG y, x - y⟫ := by
    rw [show y - x = -(x - y) by abel, inner_neg_right]
  rw [hin1, hnorm] at hd
  linarith

/-- **Modified descent lemma, restricted stepsize** (, `\eqref{f4}`):
when `0 < s` and `s ≤ 1 / L_g`,
`g (y - s • gradG y) ≤ g x + ⟪gradG y, y - x⟫ - s / 2 * ‖gradG y‖ ^ 2 -`
`s / 2 * ‖gradG y - gradG x‖ ^ 2`. -/
theorem modified_descent_f4 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L_g s : ℝ} {g : H → ℝ} {gradG : H → H}
    (hL : 0 < L_g) (hconv : ConvexOn ℝ Set.univ g)
    (hg : TauCeti.HasLipschitzGrad L_g g gradG) (hs0 : 0 < s) (hsL : s ≤ 1 / L_g) (x y : H) :
    g (y - s • gradG y) ≤ g x + ⟪gradG y, y - x⟫ -
      s / 2 * ‖gradG y‖ ^ 2 - s / 2 * ‖gradG y - gradG x‖ ^ 2 := by
  have hf3 := modified_descent_f3 s hL hconv hg x y
  have hsL_mul : s * L_g ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right hsL hL.le
    rwa [one_div_mul_cancel hL.ne'] at hmul
  have hc1 : L_g / 2 * s ^ 2 - s ≤ -(s / 2) := by nlinarith
  have hc2 : s / 2 ≤ 1 / (2 * L_g) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h1 := mul_le_mul_of_nonneg_right hc1 (sq_nonneg ‖gradG y‖)
  have h2 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg ‖gradG y - gradG x‖)
  linarith

/-- **Extended Beck–Teboulle three-point inequality, general stepsize** (,
`\eqref{f5}`): for proper lsc convex `f`, convex `L_g`-smooth `g` (`0 < L_g`), `0 < s`, and
`f x ≠ ⊤`,
`(f + g)(prox_{s f}(y - s ∇g(y))) ≤ (f + g)(x) - (1 / s) ⟪y - prox_{s f}(y - s ∇g(y)), x - y⟫ +`
`(L_g / 2 - 1 / s) ‖prox_{s f}(y - s ∇g(y)) - y‖ ^ 2 - 1 / (2 L_g) ‖∇g(y) - ∇g(x)‖ ^ 2`. -/
theorem modified_beck_teboulle_f5 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {L_g s : ℝ} {f : H → EReal}
    {g : H → ℝ} {gradG : H → H} (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hL : 0 < L_g)
    (hg_conv : ConvexOn ℝ Set.univ g) (hg : TauCeti.HasLipschitzGrad L_g g gradG)
    (hs : 0 < s) {x : H} (hx : f x ≠ ⊤) (y : H) :
    TauCeti.compositeObj g f (TauCeti.proxGradStep gradG f (Real.toNNReal s) y) ≤
      TauCeti.compositeObj g f x -
        (1 / s) * ⟪y - TauCeti.proxGradStep gradG f (Real.toNNReal s) y, x - y⟫ +
        (L_g / 2 - 1 / s) * ‖TauCeti.proxGradStep gradG f (Real.toNNReal s) y - y‖ ^ 2 -
        1 / (2 * L_g) * ‖gradG y - gradG x‖ ^ 2 := by
  have hγ : 0 < Real.toNNReal s := Real.toNNReal_pos.2 hs
  have hγ_coe : (Real.toNNReal s : ℝ) = s := Real.coe_toNNReal s hs.le
  set p := TauCeti.proxGradStep gradG f (Real.toNNReal s) y
  have hd := descent_lemma hg p y
  rw [norm_sub_rev y p] at hd
  have hb := grad_coercivity_bregman hL hg_conv hg x y
  have hinner_g : ⟪gradG y, p - y⟫ - ⟪gradG y, x - y⟫ = ⟪gradG y, p - x⟫ := by
    rw [← inner_sub_right, show (p - y) - (x - y) = p - x by abel]
  have hgp : g p ≤ g x + ⟪gradG y, p - x⟫ + L_g / 2 * ‖p - y‖ ^ 2 -
      1 / (2 * L_g) * ‖gradG y - gradG x‖ ^ 2 := by linarith
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
    (TauCeti.gradMapping_sub_mem_subdifferential gradG hf_prop hf_lsc hf_conv hγ y) hx
  rw [innerₗ_apply_apply, TauCeti.gradMapping_of_pos gradG f hγ y, hγ_coe,
    inner_sub_right, real_inner_smul_right] at hsub
  change (f p).toReal + (s⁻¹ * ⟪x - p, y - p⟫ - ⟪x - p, gradG y⟫) ≤ (f x).toReal at hsub
  have hcomm_gx : ⟪x - p, gradG y⟫ = -⟪gradG y, p - x⟫ := by
    rw [real_inner_comm, show x - p = -(p - x) by abel, inner_neg_right]
  have hsplit_in : ⟪x - p, y - p⟫ = ⟪y - p, x - y⟫ + ‖p - y‖ ^ 2 := by
    rw [real_inner_comm, show x - p = (x - y) + (y - p) by abel, inner_add_right,
      real_inner_self_eq_norm_sq, norm_sub_rev y p]
  rw [hcomm_gx, hsplit_in] at hsub
  have hsub' : (f p).toReal ≤
      (f x).toReal - s⁻¹ * ⟪y - p, x - y⟫ - s⁻¹ * ‖p - y‖ ^ 2 - ⟪gradG y, p - x⟫ := by
    have hdist : s⁻¹ * (⟪y - p, x - y⟫ + ‖p - y‖ ^ 2) =
        s⁻¹ * ⟪y - p, x - y⟫ + s⁻¹ * ‖p - y‖ ^ 2 := by ring
    linarith
  have hdist2 : (L_g / 2 - s⁻¹) * ‖p - y‖ ^ 2 = L_g / 2 * ‖p - y‖ ^ 2 - s⁻¹ * ‖p - y‖ ^ 2 := by
    ring
  simp only [TauCeti.compositeObj_def]
  rw [one_div s, hdist2]
  linarith

/-- **Extended Beck–Teboulle three-point inequality, restricted stepsize** (,
`\eqref{f6}`): when `0 < s` and `s ≤ 1 / L_g`,
`(f + g)(prox_{s f}(y - s ∇g(y))) ≤ (f + g)(x) - (1 / s) ⟪y - prox_{s f}(y - s ∇g(y)), x - y⟫ -`
`1 / (2 s) ‖prox_{s f}(y - s ∇g(y)) - y‖ ^ 2 - s / 2 ‖∇g(y) - ∇g(x)‖ ^ 2`. -/
theorem modified_beck_teboulle_f6 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {L_g s : ℝ} {f : H → EReal}
    {g : H → ℝ} {gradG : H → H} (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hL : 0 < L_g)
    (hg_conv : ConvexOn ℝ Set.univ g) (hg : TauCeti.HasLipschitzGrad L_g g gradG)
    (hs0 : 0 < s) (hsL : s ≤ 1 / L_g) {x : H} (hx : f x ≠ ⊤) (y : H) :
    TauCeti.compositeObj g f (TauCeti.proxGradStep gradG f (Real.toNNReal s) y) ≤
      TauCeti.compositeObj g f x -
        (1 / s) * ⟪y - TauCeti.proxGradStep gradG f (Real.toNNReal s) y, x - y⟫ -
        1 / (2 * s) * ‖TauCeti.proxGradStep gradG f (Real.toNNReal s) y - y‖ ^ 2 -
        s / 2 * ‖gradG y - gradG x‖ ^ 2 := by
  have hf5 := modified_beck_teboulle_f5 hf_prop hf_lsc hf_conv hL hg_conv hg hs0 hx y
  have hsL_mul : s * L_g ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right hsL hL.le
    rwa [one_div_mul_cancel hL.ne'] at hmul
  have hc1 : L_g / 2 - 1 / s ≤ -(1 / (2 * s)) := by
    rw [sub_le_iff_le_add]
    have hdiv : L_g / 2 * (2 * s) ≤ (-(1 / (2 * s)) + 1 / s) * (2 * s) := by
      have h0 : L_g / 2 * (2 * s) = s * L_g := by ring
      have h1 : (-(1 / (2 * s)) + 1 / s) * (2 * s) =
          -(1 / (2 * s) * (2 * s)) + 1 / s * (2 * s) := by ring
      have h2 : 1 / (2 * s) * (2 * s) = 1 := one_div_mul_cancel (by positivity)
      have h3 : 1 / s * (2 * s) = 2 := by field_simp
      linarith
    exact le_of_mul_le_mul_right hdiv (by positivity : 0 < 2 * s)
  have hc2 : s / 2 ≤ 1 / (2 * L_g) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h1 := mul_le_mul_of_nonneg_right hc1
    (sq_nonneg ‖TauCeti.proxGradStep gradG f (Real.toNNReal s) y - y‖)
  have h2 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg ‖gradG y - gradG x‖)
  linarith

end ModifiedDescent

/-! ### Tikhonov-regularized smooth/composite objectives and `(TIREPROG-str)` inequality -/

section TikhonovRegularized

/-- Tikhonov-regularized smooth function `g_k(x) = g(x) + (ε_k / 2) * ‖x‖ ^ 2`. -/
@[expose] def tikhonovSmooth {H : Type*} [NormedAddCommGroup H] (g : H → ℝ) (ε : ℕ → ℝ) (k : ℕ)
    (x : H) : ℝ :=
  g x + ε k / 2 * ‖x‖ ^ 2

/-- Definitional unfolding of `tikhonovSmooth`. -/
theorem tikhonovSmooth_def {H : Type*} [NormedAddCommGroup H] (g : H → ℝ) (ε : ℕ → ℝ) (k : ℕ)
    (x : H) :
    tikhonovSmooth g ε k x = g x + ε k / 2 * ‖x‖ ^ 2 := rfl

/-- Gradient field of `tikhonovSmooth g ε k`: `∇g_k(x) = ∇g(x) + ε_k • x`. -/
@[expose] def tikhonovGrad {H : Type*} [AddCommGroup H] [Module ℝ H] (gradG : H → H) (ε : ℕ → ℝ)
    (k : ℕ) (x : H) : H :=
  gradG x + ε k • x

/-- Definitional unfolding of `tikhonovGrad`. -/
theorem tikhonovGrad_def {H : Type*} [AddCommGroup H] [Module ℝ H] (gradG : H → H) (ε : ℕ → ℝ)
    (k : ℕ) (x : H) :
    tikhonovGrad gradG ε k x = gradG x + ε k • x := rfl

/-- Tikhonov-regularized composite objective `F_k(x) = (f + g_k)(x)`. -/
@[expose] def tikhonovObj {H : Type*} [NormedAddCommGroup H] (g : H → ℝ) (f : H → EReal)
    (ε : ℕ → ℝ) (k : ℕ) (x : H) : ℝ :=
  TauCeti.compositeObj (tikhonovSmooth g ε k) f x

/-- Definitional unfolding of `tikhonovObj`. -/
theorem tikhonovObj_def {H : Type*} [NormedAddCommGroup H] (g : H → ℝ) (f : H → EReal)
    (ε : ℕ → ℝ) (k : ℕ) (x : H) :
    tikhonovObj g f ε k x = TauCeti.compositeObj (tikhonovSmooth g ε k) f x := rfl

/-- Convexity of `tikhonovSmooth g ε k` on `Set.univ` when `g` is convex and `0 ≤ ε k`. -/
theorem convexOn_tikhonovSmooth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g : H → ℝ} (hg : ConvexOn ℝ Set.univ g) {ε : ℕ → ℝ} {k : ℕ} (hε : 0 ≤ ε k) :
    ConvexOn ℝ Set.univ (tikhonovSmooth g ε k) := by
  have hq : ConvexOn ℝ Set.univ (fun x : H ↦ ε k / 2 * ‖x‖ ^ 2) :=
    (TauCeti.strongConvexOn_half_mul_norm_sq (ε k)).convexOn
      (fun r ↦ by simp only [Pi.zero_apply]; positivity)
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 := hg.2 (mem_univ x) (mem_univ y) ha hb hab
  have h2 := hq.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [tikhonovSmooth_def, smul_eq_mul] at h1 h2 ⊢
  linarith

/-- `ε_k`-strong convexity of `tikhonovSmooth g ε k` on `Set.univ` for convex `g`. -/
theorem strongConvexOn_tikhonovSmooth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g : H → ℝ} (hg : ConvexOn ℝ Set.univ g) (ε : ℕ → ℝ) (k : ℕ) :
    StrongConvexOn Set.univ (ε k) (tikhonovSmooth g ε k) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun x : H ↦ tikhonovSmooth g ε k x - ε k / 2 * ‖x‖ ^ 2) = g := by
    ext x
    simp [tikhonovSmooth_def]
  rwa [heq]

/-- `(L + ε_k)`-smoothness of `tikhonovSmooth g ε k` with gradient `tikhonovGrad gradG ε k`
when `g` is `L`-smooth with gradient `gradG` and `0 ≤ ε k`. -/
theorem hasLipschitzGrad_tikhonovSmooth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : ℝ} {g : H → ℝ} {gradG : H → H}
    (hg : TauCeti.HasLipschitzGrad L g gradG) {ε : ℕ → ℝ} {k : ℕ} (hε : 0 ≤ ε k) :
    TauCeti.HasLipschitzGrad (L + ε k) (tikhonovSmooth g ε k) (tikhonovGrad gradG ε k) := by
  refine ⟨add_nonneg hg.nonneg hε, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd := TauCeti.hasFDerivAt_sub_half_mul_norm_sq (m := -(ε k)) (hg.hasFDerivAt x)
    have hf_eq : (fun z : H ↦ g z - -(ε k) / 2 * ‖z‖ ^ 2) = tikhonovSmooth g ε k := by
      ext z
      simp only [tikhonovSmooth_def]
      ring
    have hg_eq : gradG x - -(ε k) • x = tikhonovGrad gradG ε k x := by
      simp only [tikhonovGrad_def, neg_smul, sub_neg_eq_add]
    rwa [hf_eq, hg_eq] at hd
  · have hsub : tikhonovGrad gradG ε k x - tikhonovGrad gradG ε k y =
        (gradG x - gradG y) + ε k • (x - y) := by
      simp only [tikhonovGrad_def, smul_sub]
      abel
    rw [hsub]
    calc ‖(gradG x - gradG y) + ε k • (x - y)‖
        ≤ ‖gradG x - gradG y‖ + ‖ε k • (x - y)‖ := norm_add_le _ _
      _ ≤ L * ‖x - y‖ + ε k * ‖x - y‖ := by
          gcongr
          · exact hg.lipschitz x y
          · rw [norm_smul, Real.norm_of_nonneg hε]
      _ = (L + ε k) * ‖x - y‖ := by ring

/-- Equivalence between `tireprogStepX` and `TauCeti.proxGradStep (tikhonovGrad gradG ε k)`. -/
theorem tireprogStepX_eq_proxGradStep_tikhonovGrad {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (gradG : H → H) (f : H → EReal) (s : ℝ) (ε : ℕ → ℝ) (k : ℕ) (y : H) :
    tireprogStepX gradG f s ε k y =
      TauCeti.proxGradStep (tikhonovGrad gradG ε k) f (Real.toNNReal s) y := rfl

/-- **Remark 2 (`\eqref{tf4}`)**: Tikhonov-regularized Beck–Teboulle three-point inequality for
`tireprogStepX` when `0 < L + ε k`, `0 ≤ ε k`, `0 < s`, `s ≤ 1 / (L + ε k)`, and `f x ≠ ⊤`. -/
theorem tikhonov_beck_teboulle_tf4 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {L s : ℝ} {f : H → EReal}
    {g : H → ℝ} {gradG : H → H} {ε : ℕ → ℝ} {k : ℕ}
    (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hLk : 0 < L + ε k) (hg_conv : ConvexOn ℝ Set.univ g)
    (hg : TauCeti.HasLipschitzGrad L g gradG)
    (hε : 0 ≤ ε k) (hs0 : 0 < s) (hsL : s ≤ 1 / (L + ε k))
    {x : H} (hx : f x ≠ ⊤) (y : H) :
    tikhonovObj g f ε k (tireprogStepX gradG f s ε k y) ≤
      tikhonovObj g f ε k x - (1 / s) * ⟪y - tireprogStepX gradG f s ε k y, x - y⟫ -
        1 / (2 * s) * ‖tireprogStepX gradG f s ε k y - y‖ ^ 2 -
        s / 2 * ‖tikhonovGrad gradG ε k y - tikhonovGrad gradG ε k x‖ ^ 2 := by
  simpa only [tikhonovObj_def, tireprogStepX_eq_proxGradStep_tikhonovGrad] using
    modified_beck_teboulle_f6 hf_prop hf_lsc hf_conv hLk (convexOn_tikhonovSmooth hg_conv hε)
      (hasLipschitzGrad_tikhonovSmooth hg hε) hs0 hsL hx y

end TikhonovRegularized

/-! ### Three pillars and Lyapunov energy inequality (Appendix B & Section 2) -/

section ThreePillars

/-- `tikhonovObj g f ε k` is `ε k`-strongly convex on `{w | f w ≠ ⊤}` whenever `f` is proper
with convex epigraph and `g` is convex on `Set.univ`. -/
theorem strongConvexOn_tikhonovObj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} {g : H → ℝ}
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hg_conv : ConvexOn ℝ Set.univ g) (ε : ℕ → ℝ) (k : ℕ) :
    StrongConvexOn {w | f w ≠ ⊤} (ε k) (tikhonovObj g f ε k) := by
  have hcomp := TauCeti.convexOn_compositeObj hg_conv hf_conv hf_prop.ne_bot
  rw [strongConvexOn_iff_convex]
  refine ⟨hcomp.1, ?_⟩
  have heq : (fun w : H ↦ tikhonovObj g f ε k w - ε k / 2 * ‖w‖ ^ 2) =
      TauCeti.compositeObj g f := by
    ext w
    simp only [tikhonovObj_def, tikhonovSmooth_def, TauCeti.compositeObj_def]
    ring
  rw [heq]
  exact hcomp.2

/-- Quadratic lower growth (`\eqref{fontos3}`) at a minimizer `xBar k` of `tikhonovObj g f ε k`
on `{w | f w ≠ ⊤}`. -/
theorem tikhonovObj_sub_min_ge {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} {g : H → ℝ} {ε : ℕ → ℝ} {k : ℕ}
    (hstrong : StrongConvexOn {w | f w ≠ ⊤} (ε k) (tikhonovObj g f ε k))
    {xBar : H} (hxBar_dom : f xBar ≠ ⊤)
    (hxBar_min : IsMinOn (tikhonovObj g f ε k) {w | f w ≠ ⊤} xBar)
    {w : H} (hw : f w ≠ ⊤) :
    ε k / 2 * ‖w - xBar‖ ^ 2 ≤ tikhonovObj g f ε k w - tikhonovObj g f ε k xBar := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (1 - t) * (ε k / 2 * ‖w - xBar‖ ^ 2) ≤
        tikhonovObj g f ε k w - tikhonovObj g f ε k xBar := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hconv := hstrong.2 hxBar_dom hw (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hmem : (1 - t) • xBar + t • w ∈ {u | f u ≠ ⊤} :=
      hstrong.1 hxBar_dom hw (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hmin_y : tikhonovObj g f ε k xBar ≤ tikhonovObj g f ε k ((1 - t) • xBar + t • w) :=
      hxBar_min hmem
    simp only [smul_eq_mul, norm_sub_rev xBar w] at hconv
    have hmul : t * ((1 - t) * (ε k / 2 * ‖w - xBar‖ ^ 2)) ≤
        t * (tikhonovObj g f ε k w - tikhonovObj g f ε k xBar) := by linarith
    exact le_of_mul_le_mul_left hmul ht.1
  have hlim : Tendsto (fun t : ℝ ↦ (1 - t) * (ε k / 2 * ‖w - xBar‖ ^ 2)) (𝓝[>] 0)
      (𝓝 ((1 - 0) * (ε k / 2 * ‖w - xBar‖ ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  simpa using le_of_tendsto hlim hev

private lemma tikhonovObj_sub_ge_of_supporting {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {g : H → ℝ} {ε : ℕ → ℝ} {k : ℕ}
    (hstrong : StrongConvexOn {w | f w ≠ ⊤} (ε k) (tikhonovObj g f ε k))
    {z zStar : H} (hz : f z ≠ ⊤)
    (hzStar : ∀ u : H, f u ≠ ⊤ → tikhonovObj g f ε k z + ⟪zStar, u - z⟫ ≤ tikhonovObj g f ε k u)
    {w : H} (hw : f w ≠ ⊤) :
    tikhonovObj g f ε k z + ⟪zStar, w - z⟫ + ε k / 2 * ‖w - z‖ ^ 2 ≤
      tikhonovObj g f ε k w := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ⟪zStar, w - z⟫ + (1 - t) * (ε k / 2 * ‖w - z‖ ^ 2) ≤
        tikhonovObj g f ε k w - tikhonovObj g f ε k z := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hconv := hstrong.2 hz hw (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hmem : (1 - t) • z + t • w ∈ {u | f u ≠ ⊤} :=
      hstrong.1 hz hw (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hsup := hzStar _ hmem
    have hdiff : ((1 - t) • z + t • w) - z = t • (w - z) := by module
    rw [hdiff, real_inner_smul_right] at hsup
    simp only [smul_eq_mul, norm_sub_rev z w] at hconv
    have hmul : t * (⟪zStar, w - z⟫ + (1 - t) * (ε k / 2 * ‖w - z‖ ^ 2)) ≤
        t * (tikhonovObj g f ε k w - tikhonovObj g f ε k z) := by linarith
    exact le_of_mul_le_mul_left hmul ht.1
  have hlim : Tendsto (fun t : ℝ ↦ ⟪zStar, w - z⟫ + (1 - t) * (ε k / 2 * ‖w - z‖ ^ 2))
      (𝓝[>] 0) (𝓝 (⟪zStar, w - z⟫ + (1 - 0) * (ε k / 2 * ‖w - z‖ ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  have hle := le_of_tendsto hlim hev
  linarith

/-- **Pillar Lemma 10**: weighted telescoping bound for `F_k` against a
supporting functional `zStar` at `z`. -/
theorem pillar_left_side_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} {g : H → ℝ} {ε p q : ℕ → ℝ} {xBar : ℕ → H}
    {k : ℕ} (hk : 1 ≤ k) (hf_prop : TauCeti.IsProper f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hg_conv : ConvexOn ℝ Set.univ g)
    (hε_anti : ε (k + 1) ≤ ε k) (hp : 0 ≤ p k) (hq : 0 ≤ q k)
    (hxBar_dom : ∀ m, 1 ≤ m → f (xBar m) ≠ ⊤)
    (hxBar_min : ∀ m, 1 ≤ m → IsMinOn (tikhonovObj g f ε m) {w | f w ≠ ⊤} (xBar m))
    {x y z zStar : H} (hz : f z ≠ ⊤)
    (hzStar : ∀ w : H, f w ≠ ⊤ → tikhonovObj g f ε k z + ⟪zStar, w - z⟫ ≤ tikhonovObj g f ε k w) :
    (p k + q k) * tikhonovObj g f ε k x - p k * tikhonovObj g f ε k y -
      q k * tikhonovObj g f ε k z ≥
      (p k + q k) * (tikhonovObj g f ε (k + 1) x - tikhonovObj g f ε (k + 1) (xBar (k + 1))) -
        (p (k - 1) + q (k - 1)) * (tikhonovObj g f ε k y - tikhonovObj g f ε k (xBar k)) +
        (p (k - 1) + q (k - 1) - p k) * (tikhonovObj g f ε k y - tikhonovObj g f ε k (xBar k)) +
        (p k + q k) * ((ε (k + 1) - ε k) / 2) * ‖xBar (k + 1)‖ ^ 2 +
        q k * ⟪zStar, xBar (k + 1) - z⟫ +
        p k * (ε k / 2) * ‖xBar (k + 1) - xBar k‖ ^ 2 +
        q k * (ε k / 2) * ‖xBar (k + 1) - z‖ ^ 2 := by
  have hstrong := strongConvexOn_tikhonovObj hf_prop hf_conv hg_conv ε k
  have hdiff_obj : ∀ u : H,
      tikhonovObj g f ε (k + 1) u =
        tikhonovObj g f ε k u + ((ε (k + 1) - ε k) / 2) * ‖u‖ ^ 2 := fun u ↦ by
    simp only [tikhonovObj_def, tikhonovSmooth_def, TauCeti.compositeObj_def]
    ring
  have hFx_le : tikhonovObj g f ε (k + 1) x ≤ tikhonovObj g f ε k x := by
    rw [hdiff_obj x]
    have hnonpos : ((ε (k + 1) - ε k) / 2) * ‖x‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hpq_x : (p k + q k) * tikhonovObj g f ε (k + 1) x ≤
      (p k + q k) * tikhonovObj g f ε k x :=
    mul_le_mul_of_nonneg_left hFx_le (add_nonneg hp hq)
  have hk1 : 1 ≤ k + 1 := by omega
  have hmin_step := tikhonovObj_sub_min_ge hstrong (hxBar_dom k hk) (hxBar_min k hk)
    (hxBar_dom (k + 1) hk1)
  have hsub_step := tikhonovObj_sub_ge_of_supporting hstrong hz hzStar (hxBar_dom (k + 1) hk1)
  have hp_mul : p k * (ε k / 2 * ‖xBar (k + 1) - xBar k‖ ^ 2) ≤
      p k * (tikhonovObj g f ε k (xBar (k + 1)) - tikhonovObj g f ε k (xBar k)) :=
    mul_le_mul_of_nonneg_left hmin_step hp
  have hq_mul : q k * (⟪zStar, xBar (k + 1) - z⟫ + ε k / 2 * ‖xBar (k + 1) - z‖ ^ 2) ≤
      q k * (tikhonovObj g f ε k (xBar (k + 1)) - tikhonovObj g f ε k z) :=
    mul_le_mul_of_nonneg_left (by linarith) hq
  rw [hdiff_obj (xBar (k + 1))]
  linarith

/-- **Pillar Lemma 10, subdifferential form**: weighted telescoping bound
for `zStar ∈ ∂F_k(z)`. -/
theorem pillar_left_side_bound_of_mem_subdifferential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {g : H → ℝ}
    {ε p q : ℕ → ℝ} {xBar : ℕ → H} {k : ℕ} (hk : 1 ≤ k)
    (hf_prop : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hg_conv : ConvexOn ℝ Set.univ g)
    (hε_anti : ε (k + 1) ≤ ε k) (hp : 0 ≤ p k) (hq : 0 ≤ q k)
    (hxBar_dom : ∀ m, 1 ≤ m → f (xBar m) ≠ ⊤)
    (hxBar_min : ∀ m, 1 ≤ m → IsMinOn (tikhonovObj g f ε m) {w | f w ≠ ⊤} (xBar m))
    {x y z zStar : H} (hz : f z ≠ ⊤)
    (hzStar : zStar ∈ TauCeti.subdifferential (innerₗ H)
      (fun w ↦ (tikhonovSmooth g ε k w : EReal) + f w) z) :
    (p k + q k) * tikhonovObj g f ε k x - p k * tikhonovObj g f ε k y -
      q k * tikhonovObj g f ε k z ≥
      (p k + q k) * (tikhonovObj g f ε (k + 1) x - tikhonovObj g f ε (k + 1) (xBar (k + 1))) -
        (p (k - 1) + q (k - 1)) * (tikhonovObj g f ε k y - tikhonovObj g f ε k (xBar k)) +
        (p (k - 1) + q (k - 1) - p k) * (tikhonovObj g f ε k y - tikhonovObj g f ε k (xBar k)) +
        (p k + q k) * ((ε (k + 1) - ε k) / 2) * ‖xBar (k + 1)‖ ^ 2 +
        q k * ⟪zStar, xBar (k + 1) - z⟫ +
        p k * (ε k / 2) * ‖xBar (k + 1) - xBar k‖ ^ 2 +
        q k * (ε k / 2) * ‖xBar (k + 1) - z‖ ^ 2 := by
  refine pillar_left_side_bound hk hf_prop hf_conv hg_conv hε_anti hp hq hxBar_dom hxBar_min hz
    fun w hw ↦ ?_
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hzStar
    (EReal.add_ne_top (EReal.coe_ne_top _) hw)
  rw [innerₗ_apply_apply] at hsub
  rw [real_inner_comm] at hsub
  have htoReal : ∀ u : H, f u ≠ ⊤ →
      ((tikhonovSmooth g ε k u : EReal) + f u).toReal = tikhonovObj g f ε k u := fun u hu ↦ by
    rw [← EReal.coe_toReal hu (hf_prop.ne_bot u), ← EReal.coe_add, EReal.toReal_coe,
      tikhonovObj_def, TauCeti.compositeObj_def]
  rwa [htoReal z hz, htoReal w hw] at hsub

/-- **Remark 3 (, `\eqref{leftsidenoeps}`)**: exact algebraic telescoping
identity when `ε ≡ 0`. -/
theorem pillar_left_side_no_eps {H : Type*} (F : H → ℝ) (p q : ℕ → ℝ) (x y : H) (mStar : ℝ)
    (k : ℕ) :
    (p k + q k) * F x - p k * F y - q k * mStar =
      (p k + q k) * (F x - mStar) -
        (p (k - 1) + q (k - 1)) * (F y - mStar) +
        (p (k - 1) + q (k - 1) - p k) * (F y - mStar) := by
  ring

/-- Auxiliary sequence `η_k = (t_{k-1}^2 / (t_k - 1)) • y_k - (t_{k-1}^2 / t_k) • x_k`. -/
@[expose] def etaSeq {H : Type*} [AddCommGroup H] [Module ℝ H] (t : ℕ → ℝ) (x y : ℕ → H)
    (k : ℕ) : H :=
  (t (k - 1) ^ 2 / (t k - 1)) • y k - (t (k - 1) ^ 2 / t k) • x k

/-- Definitional unfolding of `etaSeq`. -/
theorem etaSeq_def {H : Type*} [AddCommGroup H] [Module ℝ H] (t : ℕ → ℝ) (x y : ℕ → H)
    (k : ℕ) :
    etaSeq t x y k = (t (k - 1) ^ 2 / (t k - 1)) • y k - (t (k - 1) ^ 2 / t k) • x k := rfl

private lemma etaSeq_rhs_eq_affine {H : Type*} [AddCommGroup H] [Module ℝ H] {t : ℕ → ℝ}
    (x y : ℕ → H) {k : ℕ} (ht_prev : t (k - 1) ≠ 0) (ht_curr : t k ≠ 0)
    (ht_sub : t k - 1 ≠ 0) :
    ((t k ^ 2 - t k) / t (k - 1) ^ 2) • etaSeq t x y k + t k • (x (k + 1) - y k) =
      t k • x (k + 1) + (1 - t k) • x k := by
  rw [etaSeq_def, smul_sub, smul_sub, smul_smul, smul_smul]
  have hy_coeff : (t k ^ 2 - t k) / t (k - 1) ^ 2 * (t (k - 1) ^ 2 / (t k - 1)) - t k = 0 := by
    field_simp
    ring
  have hx_coeff : -((t k ^ 2 - t k) / t (k - 1) ^ 2 * (t (k - 1) ^ 2 / t k)) = 1 - t k := by
    field_simp
    ring
  calc ((t k ^ 2 - t k) / t (k - 1) ^ 2 * (t (k - 1) ^ 2 / (t k - 1))) • y k -
        ((t k ^ 2 - t k) / t (k - 1) ^ 2 * (t (k - 1) ^ 2 / t k)) • x k +
        (t k • x (k + 1) - t k • y k)
      = t k • x (k + 1) +
          (-((t k ^ 2 - t k) / t (k - 1) ^ 2 * (t (k - 1) ^ 2 / t k))) • x k +
          ((t k ^ 2 - t k) / t (k - 1) ^ 2 * (t (k - 1) ^ 2 / (t k - 1)) - t k) • y k := by
        module
    _ = t k • x (k + 1) + (1 - t k) • x k + (0 : ℝ) • y k := by rw [hy_coeff, hx_coeff]
    _ = t k • x (k + 1) + (1 - t k) • x k := by simp

private lemma etaSeq_lhs_eq_affine {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {t : ℕ → ℝ} {gradG : H → H} {f : H → EReal} {s : ℝ} {ε : ℕ → ℝ} {x y : ℕ → H}
    (ht : IsConditionT t) (hseq : IsTireprogSeq t gradG f s ε x y) (k : ℕ) :
    etaSeq t x y (k + 1) = t k • x (k + 1) + (1 - t k) • x k := by
  have ht_curr : t k ≠ 0 := ht.ne_zero k
  have ht_succ : t (k + 1) ≠ 0 := ht.ne_zero (k + 1)
  have ht_succ_sub : t (k + 1) - 1 ≠ 0 :=
    sub_ne_zero.2 (ht.one_lt (Nat.le_add_left 1 k)).ne'
  have hy1 : y (k + 1) = tireprogStepY t (x k) (x (k + 1)) (k + 1) := by
    simpa only [Nat.add_sub_cancel] using (hseq (k + 1) (Nat.le_add_left 1 k)).1
  rw [etaSeq_def, hy1, tireprogStepY_def]
  simp only [Nat.add_sub_cancel, smul_add, smul_sub, smul_smul]
  have hx1_coeff :
      t k ^ 2 / (t (k + 1) - 1) +
        t k ^ 2 / (t (k + 1) - 1) * ((t (k + 1) - 1) * (t k - 1) / t k ^ 2) -
        t k ^ 2 / (t (k + 1) - 1) * ((-t (k + 1) ^ 2 + t (k + 1) + t k ^ 2) /
          (t k ^ 2 * t (k + 1))) -
        t k ^ 2 / t (k + 1) = t k := by
    field_simp
    ring
  have hx0_coeff :
      -(t k ^ 2 / (t (k + 1) - 1) * ((t (k + 1) - 1) * (t k - 1) / t k ^ 2)) = 1 - t k := by
    field_simp
    ring
  calc (t k ^ 2 / (t (k + 1) - 1)) • x (k + 1) +
        ((t k ^ 2 / (t (k + 1) - 1) * ((t (k + 1) - 1) * (t k - 1) / t k ^ 2)) • x (k + 1) -
          (t k ^ 2 / (t (k + 1) - 1) * ((t (k + 1) - 1) * (t k - 1) / t k ^ 2)) • x k) -
        (t k ^ 2 / (t (k + 1) - 1) * ((-t (k + 1) ^ 2 + t (k + 1) + t k ^ 2) /
          (t k ^ 2 * t (k + 1)))) • x (k + 1) -
        (t k ^ 2 / t (k + 1)) • x (k + 1)
      = (t k ^ 2 / (t (k + 1) - 1) +
          t k ^ 2 / (t (k + 1) - 1) * ((t (k + 1) - 1) * (t k - 1) / t k ^ 2) -
          t k ^ 2 / (t (k + 1) - 1) * ((-t (k + 1) ^ 2 + t (k + 1) + t k ^ 2) /
            (t k ^ 2 * t (k + 1))) -
          t k ^ 2 / t (k + 1)) • x (k + 1) +
          (-(t k ^ 2 / (t (k + 1) - 1) * ((t (k + 1) - 1) * (t k - 1) / t k ^ 2))) • x k := by
        module
    _ = t k • x (k + 1) + (1 - t k) • x k := by rw [hx1_coeff, hx0_coeff]

/-- **Pillar Lemma 11, affine combination identity (, `\eqref{convcombetan}`)**:
for `k ≥ 1`, `etaSeq t x y (k + 1) = t k • x (k + 1) + (1 - t k) • x k`. -/
theorem etaSeq_succ_eq_affine {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {t : ℕ → ℝ} {gradG : H → H} {f : H → EReal} {s : ℝ} {ε : ℕ → ℝ} {x y : ℕ → H}
    (ht : IsConditionT t) (hseq : IsTireprogSeq t gradG f s ε x y) {k : ℕ} (_hk : 1 ≤ k) :
    etaSeq t x y (k + 1) = t k • x (k + 1) + (1 - t k) • x k :=
  etaSeq_lhs_eq_affine ht hseq k

/-- **Pillar Lemma 11, recursion (, `\eqref{reletan}`)**:
for `k ≥ 1`, `etaSeq t x y (k + 1) = ((t k ^ 2 - t k) / t (k - 1) ^ 2) • etaSeq t x y k +`
`t k • (x (k + 1) - y k)`. -/
theorem etaSeq_succ_eq_reletan {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {t : ℕ → ℝ} {gradG : H → H} {f : H → EReal} {s : ℝ} {ε : ℕ → ℝ} {x y : ℕ → H}
    (ht : IsConditionT t) (hseq : IsTireprogSeq t gradG f s ε x y) {k : ℕ} (hk : 1 ≤ k) :
    etaSeq t x y (k + 1) =
      ((t k ^ 2 - t k) / t (k - 1) ^ 2) • etaSeq t x y k + t k • (x (k + 1) - y k) := by
  have ht_prev : t (k - 1) ≠ 0 := ht.ne_zero (k - 1)
  have ht_curr : t k ≠ 0 := ht.ne_zero k
  have ht_sub : t k - 1 ≠ 0 := sub_ne_zero.2 (ht.one_lt hk).ne'
  rw [etaSeq_lhs_eq_affine ht hseq k, etaSeq_rhs_eq_affine x y ht_prev ht_curr ht_sub]

/-- **Pillar Lemma 12 (, `\eqref{leftreldif}`)**: exact inner-product
identity expressing the cross term in terms of `‖η_k - x^*‖^2` and `‖η_{k+1} - x^*‖^2`. -/
theorem etaSeq_inner_identity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {t : ℕ → ℝ} {gradG : H → H} {f : H → EReal} {s : ℝ} {ε : ℕ → ℝ} {x y : ℕ → H}
    (ht : IsConditionT t) (hseq : IsTireprogSeq t gradG f s ε x y) (xStar : H)
    {k : ℕ} (hk : 1 ≤ k) :
    ⟪y k - x (k + 1),
      (2 * t k ^ 2) • y k - (2 * (t k ^ 2 - t k)) • x k -
        (2 * t k) • xStar - (t k ^ 2) • (y k - x (k + 1))⟫ =
      ((t k ^ 2 - t k) / t (k - 1) ^ 2) * ‖etaSeq t x y k - xStar‖ ^ 2 -
        ‖etaSeq t x y (k + 1) - xStar‖ ^ 2 -
        ((t k ^ 2 - t k) / t (k - 1) ^ 2) *
          ((-t k ^ 2 + t k + t (k - 1) ^ 2) / t (k - 1) ^ 2) * ‖etaSeq t x y k‖ ^ 2 +
        ((-t k ^ 2 + t k + t (k - 1) ^ 2) / t (k - 1) ^ 2) * ‖xStar‖ ^ 2 := by
  have ht_prev : t (k - 1) ≠ 0 := ht.ne_zero (k - 1)
  have ht_curr : t k ≠ 0 := ht.ne_zero k
  have ht_sub : t k - 1 ≠ 0 := sub_ne_zero.2 (ht.one_lt hk).ne'
  set α := alphaSeq t k
  have h1α : 1 - α = (t k ^ 2 - t k) / t (k - 1) ^ 2 := ht.one_sub_alphaSeq_eq hk
  set η := etaSeq t x y k
  set d := y k - x (k + 1)
  have hη1 : etaSeq t x y (k + 1) = (1 - α) • η - t k • d := by
    have hrec := etaSeq_succ_eq_reletan ht hseq hk
    rw [← h1α, show x (k + 1) - y k = -d by dsimp only [d]; abel, smul_neg, ← sub_eq_add_neg]
      at hrec
    exact hrec
  have h2t : (2 * t k * (1 - α)) • η = (2 * t k ^ 2) • y k - (2 * (t k ^ 2 - t k)) • x k := by
    dsimp only [η]
    rw [h1α, etaSeq_def, smul_sub, smul_smul, smul_smul]
    have hc1 : 2 * t k * ((t k ^ 2 - t k) / t (k - 1) ^ 2) * (t (k - 1) ^ 2 / (t k - 1)) =
        2 * t k ^ 2 := by field_simp
    have hc2 : 2 * t k * ((t k ^ 2 - t k) / t (k - 1) ^ 2) * (t (k - 1) ^ 2 / t k) =
        2 * (t k ^ 2 - t k) := by field_simp
    rw [hc1, hc2]
  rw [← h1α, ← alphaSeq_def, hη1, ← h2t]
  have hnorm1 : ‖η - xStar‖ ^ 2 = ‖η‖ ^ 2 - 2 * ⟪η, xStar⟫ + ‖xStar‖ ^ 2 :=
    norm_sub_sq_real η xStar
  have hnorm2 : ‖((1 - α) • η - t k • d) - xStar‖ ^ 2 =
      (1 - α) ^ 2 * ‖η‖ ^ 2 + t k ^ 2 * ‖d‖ ^ 2 + ‖xStar‖ ^ 2 -
        2 * (1 - α) * t k * ⟪η, d⟫ - 2 * (1 - α) * ⟪η, xStar⟫ + 2 * t k * ⟪d, xStar⟫ := by
    rw [norm_sub_sq_real ((1 - α) • η - t k • d) xStar,
      norm_sub_sq_real ((1 - α) • η) (t k • d),
      inner_sub_left, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_left]
    ring
  have hinner_lhs : ⟪d, (2 * t k * (1 - α)) • η - (2 * t k) • xStar - (t k ^ 2) • d⟫ =
      2 * t k * (1 - α) * ⟪η, d⟫ - 2 * t k * ⟪d, xStar⟫ - t k ^ 2 * ‖d‖ ^ 2 := by
    rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm d η]
  rw [hnorm1, hnorm2, hinner_lhs]
  ring

/-- **Remark 4**: when `ε = 0`, `IsTireprogSeq t gradG f s 0 x y`
satisfies the exact same recursion, affine identity, and inner-product identity for `etaSeq`. -/
theorem etaSeq_no_eps_valid {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {t : ℕ → ℝ} {gradG : H → H} {f : H → EReal} {s : ℝ} {x y : ℕ → H}
    (ht : IsConditionT t) (hseq : IsTireprogSeq t gradG f s 0 x y) (xStar : H)
    {k : ℕ} (hk : 1 ≤ k) :
    etaSeq t x y (k + 1) =
        ((t k ^ 2 - t k) / t (k - 1) ^ 2) • etaSeq t x y k + t k • (x (k + 1) - y k) ∧
      etaSeq t x y (k + 1) = t k • x (k + 1) + (1 - t k) • x k ∧
      ⟪y k - x (k + 1),
        (2 * t k ^ 2) • y k - (2 * (t k ^ 2 - t k)) • x k -
          (2 * t k) • xStar - (t k ^ 2) • (y k - x (k + 1))⟫ =
        ((t k ^ 2 - t k) / t (k - 1) ^ 2) * ‖etaSeq t x y k - xStar‖ ^ 2 -
          ‖etaSeq t x y (k + 1) - xStar‖ ^ 2 -
          ((t k ^ 2 - t k) / t (k - 1) ^ 2) *
            ((-t k ^ 2 + t k + t (k - 1) ^ 2) / t (k - 1) ^ 2) * ‖etaSeq t x y k‖ ^ 2 +
          ((-t k ^ 2 + t k + t (k - 1) ^ 2) / t (k - 1) ^ 2) * ‖xStar‖ ^ 2 :=
  ⟨etaSeq_succ_eq_reletan ht hseq hk, etaSeq_succ_eq_affine ht hseq hk,
    etaSeq_inner_identity ht hseq xStar hk⟩

/-- Lyapunov energy functional
`E_k = 2 s t_{k-1}^2 (F_k(x_k) - F_k(xBar_k)) + ‖η_k - xStar‖^2`. -/
@[expose] def energyFunctional {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : H → ℝ) (f : H → EReal) (t ε : ℕ → ℝ) (s : ℝ) (x y xBar : ℕ → H) (xStar : H)
    (k : ℕ) : ℝ :=
  2 * s * t (k - 1) ^ 2 * (tikhonovObj g f ε k (x k) - tikhonovObj g f ε k (xBar k)) +
    ‖etaSeq t x y k - xStar‖ ^ 2

/-- Definitional unfolding of `energyFunctional`. -/
theorem energyFunctional_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : H → ℝ) (f : H → EReal) (t ε : ℕ → ℝ) (s : ℝ) (x y xBar : ℕ → H) (xStar : H)
    (k : ℕ) :
    energyFunctional g f t ε s x y xBar xStar k =
      2 * s * t (k - 1) ^ 2 * (tikhonovObj g f ε k (x k) - tikhonovObj g f ε k (xBar k)) +
        ‖etaSeq t x y k - xStar‖ ^ 2 := rfl

private lemma tikhonovObj_supporting_of_mem_argminComposite {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {g : H → ℝ} {f : H → EReal}
    (hf_prop : TauCeti.IsProper f) {xStar : H} (hxStar : xStar ∈ argminComposite g f)
    {ε : ℕ → ℝ} {k : ℕ} (hε : 0 ≤ ε k) {w : H} (hw : f w ≠ ⊤) :
    tikhonovObj g f ε k xStar + ⟪ε k • xStar, w - xStar⟫ ≤ tikhonovObj g f ε k w := by
  have hxStar_dom : f xStar ≠ ⊤ := ne_top_of_mem_argminComposite hf_prop hxStar
  have hmin := mem_argminComposite_iff.mp hxStar w
  rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hf_prop.ne_bot xStar) hxStar_dom,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (hf_prop.ne_bot w) hw,
    EReal.coe_le_coe_iff] at hmin
  have hquad : ‖w‖ ^ 2 - ‖xStar‖ ^ 2 - 2 * ⟪xStar, w - xStar⟫ = ‖w - xStar‖ ^ 2 := by
    have hexp := norm_sub_sq_real w xStar
    rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm w xStar]
    linarith
  have hnonneg : 0 ≤ ε k / 2 * ‖w - xStar‖ ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  simp only [tikhonovObj_def, tikhonovSmooth_def, TauCeti.compositeObj_def] at hmin ⊢
  rw [real_inner_smul_left]
  nlinarith

/-- **One-step Lyapunov energy inequality (`\eqref{energy}`)**:
for `1 ≤ k`, `0 < s ≤ 1 / (L + ε k)`, `0 ≤ ε (k + 1) ≤ ε k`, `xStar ∈ argminComposite g f`,
`f (x k) ≠ ⊤`, and `xBar m` minimizing `tikhonovObj g f ε m` on `{w | f w ≠ ⊤}`,
`E_{k+1} - E_k + α_k E_k ≤ α_k ‖x^*‖^2 + s t_k^2 (ε_k - ε_{k+1}) ‖xBar_{k+1}‖^2 +`
`s t_k ε_k (‖x^*‖^2 - ‖xBar_{k+1}‖^2)`. -/
theorem energyFunctional_succ_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {L s : ℝ} {f : H → EReal}
    {g : H → ℝ} {gradG : H → H} {t ε : ℕ → ℝ} {x y xBar : ℕ → H} {xStar : H} {k : ℕ}
    (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hLk : 0 < L + ε k) (hg_conv : ConvexOn ℝ Set.univ g)
    (hg : TauCeti.HasLipschitzGrad L g gradG)
    (ht : IsConditionT t) (hseq : IsTireprogSeq t gradG f s ε x y)
    (hk : 1 ≤ k) (hs0 : 0 < s) (hsL : s ≤ 1 / (L + ε k))
    (hε0 : 0 ≤ ε (k + 1)) (hε_anti : ε (k + 1) ≤ ε k)
    (hxStar : xStar ∈ argminComposite g f) (hxk : f (x k) ≠ ⊤)
    (hxBar_dom : ∀ m, 1 ≤ m → f (xBar m) ≠ ⊤)
    (hxBar_min : ∀ m, 1 ≤ m → IsMinOn (tikhonovObj g f ε m) {w | f w ≠ ⊤} (xBar m)) :
    energyFunctional g f t ε s x y xBar xStar (k + 1) -
      energyFunctional g f t ε s x y xBar xStar k +
      alphaSeq t k * energyFunctional g f t ε s x y xBar xStar k ≤
      alphaSeq t k * ‖xStar‖ ^ 2 +
        s * t k ^ 2 * (ε k - ε (k + 1)) * ‖xBar (k + 1)‖ ^ 2 +
        s * t k * ε k * (‖xStar‖ ^ 2 - ‖xBar (k + 1)‖ ^ 2) := by
  have hεk : 0 ≤ ε k := hε0.trans hε_anti
  have hxStar_dom : f xStar ≠ ⊤ := ne_top_of_mem_argminComposite hf_prop hxStar
  have hx1_eq : x (k + 1) = tireprogStepX gradG f s ε k (y k) := (hseq k hk).2
  set p : ℕ → ℝ := fun m ↦ 2 * s * (t m ^ 2 - t m)
  set q : ℕ → ℝ := fun m ↦ 2 * s * t m
  have hp_nonneg : 0 ≤ p k := mul_nonneg (by positivity) (ht.sq_sub_pos hk).le
  have hq_nonneg : 0 ≤ q k := mul_nonneg (by positivity) (ht.pos k).le
  have htf_xk := tikhonov_beck_teboulle_tf4 hf_prop hf_lsc hf_conv hLk hg_conv hg hεk
    hs0 hsL hxk (y k)
  have htf_xs := tikhonov_beck_teboulle_tf4 hf_prop hf_lsc hf_conv hLk hg_conv hg hεk
    hs0 hsL hxStar_dom (y k)
  rw [← hx1_eq] at htf_xk htf_xs
  have hcomb_tf :
      (p k + q k) * tikhonovObj g f ε k (x (k + 1)) -
        p k * tikhonovObj g f ε k (x k) - q k * tikhonovObj g f ε k xStar ≤
        -(s / 2) * p k * ‖tikhonovGrad gradG ε k (y k) - tikhonovGrad gradG ε k (x k)‖ ^ 2 -
          (s / 2) * q k * ‖tikhonovGrad gradG ε k (y k) - tikhonovGrad gradG ε k xStar‖ ^ 2 +
          ⟪y k - x (k + 1),
            (2 * t k ^ 2) • y k - (2 * (t k ^ 2 - t k)) • x k -
              (2 * t k) • xStar - (t k ^ 2) • (y k - x (k + 1))⟫ := by
    have hm1 := mul_le_mul_of_nonneg_left htf_xk hp_nonneg
    have hm2 := mul_le_mul_of_nonneg_left htf_xs hq_nonneg
    set d := y k - x (k + 1)
    have hs_ne : s ≠ 0 := hs0.ne'
    have hnorm_d : ‖x (k + 1) - y k‖ ^ 2 = ⟪d, d⟫ := by
      rw [norm_sub_rev (x (k + 1)) (y k), real_inner_self_eq_norm_sq]
    have hvec :
        -(2 * (t k ^ 2 - t k)) • (x k - y k) - (2 * t k) • (xStar - y k) - (t k ^ 2) • d =
          (2 * t k ^ 2) • y k - (2 * (t k ^ 2 - t k)) • x k -
            (2 * t k) • xStar - (t k ^ 2) • d := by
      module
    have hrhs :
        ⟪d, -(2 * (t k ^ 2 - t k)) • (x k - y k) - (2 * t k) • (xStar - y k) -
          (t k ^ 2) • d⟫ =
          -(2 * (t k ^ 2 - t k)) * ⟪d, x k - y k⟫ -
            (2 * t k) * ⟪d, xStar - y k⟫ - t k ^ 2 * ⟪d, d⟫ := by
      rw [inner_sub_right, inner_sub_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right]
    have hin_eq :
        p k * (-(1 / s) * ⟪d, x k - y k⟫ - 1 / (2 * s) * ‖x (k + 1) - y k‖ ^ 2) +
          q k * (-(1 / s) * ⟪d, xStar - y k⟫ - 1 / (2 * s) * ‖x (k + 1) - y k‖ ^ 2) =
          ⟪d, (2 * t k ^ 2) • y k - (2 * (t k ^ 2 - t k)) • x k -
            (2 * t k) • xStar - (t k ^ 2) • d⟫ := by
      rw [← hvec, hrhs, hnorm_d]
      dsimp only [p, q]
      field_simp
      ring
    dsimp only [p, q] at hm1 hm2 hin_eq ⊢
    linarith
  have hpil := pillar_left_side_bound (x := x (k + 1)) (y := x k) hk
    hf_prop hf_conv hg_conv hε_anti hp_nonneg hq_nonneg
    hxBar_dom hxBar_min hxStar_dom
    (fun w hw ↦ tikhonovObj_supporting_of_mem_argminComposite hf_prop hxStar hεk hw)
  have heta := etaSeq_inner_identity ht hseq xStar hk
  have ht_prev : t (k - 1) ≠ 0 := ht.ne_zero (k - 1)
  have hpq_curr : p k + q k = 2 * s * t k ^ 2 := by dsimp only [p, q]; ring
  have hpq_prev : p (k - 1) + q (k - 1) = 2 * s * t (k - 1) ^ 2 := by dsimp only [p, q]; ring
  have hpq_alpha : p (k - 1) + q (k - 1) - p k = 2 * s * t (k - 1) ^ 2 * alphaSeq t k := by
    dsimp only [p, q]
    rw [alphaSeq_def]
    field_simp
    ring
  have hdrop1 : 0 ≤ (s / 2) * p k *
      ‖tikhonovGrad gradG ε k (y k) - tikhonovGrad gradG ε k (x k)‖ ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) hp_nonneg) (sq_nonneg _)
  have hdrop2 : 0 ≤ (s / 2) * q k *
      ‖tikhonovGrad gradG ε k (y k) - tikhonovGrad gradG ε k xStar‖ ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) hq_nonneg) (sq_nonneg _)
  have hdrop3 : 0 ≤ p k * (ε k / 2) * ‖xBar (k + 1) - xBar k‖ ^ 2 :=
    mul_nonneg (mul_nonneg hp_nonneg (by positivity)) (sq_nonneg _)
  have hdrop4 : 0 ≤ ((t k ^ 2 - t k) / t (k - 1) ^ 2) *
      ((-t k ^ 2 + t k + t (k - 1) ^ 2) / t (k - 1) ^ 2) * ‖etaSeq t x y k‖ ^ 2 := by
    have hc1 : 0 ≤ (t k ^ 2 - t k) / t (k - 1) ^ 2 :=
      div_nonneg (ht.sq_sub_pos hk).le (sq_nonneg _)
    have hc2 : 0 ≤ (-t k ^ 2 + t k + t (k - 1) ^ 2) / t (k - 1) ^ 2 := by
      rw [← alphaSeq_def]
      exact (ht.alphaSeq_pos hk).le
    exact mul_nonneg (mul_nonneg hc1 hc2) (sq_nonneg _)
  have hstar_id :
      q k * ⟪ε k • xStar, xBar (k + 1) - xStar⟫ +
        q k * (ε k / 2) * ‖xBar (k + 1) - xStar‖ ^ 2 =
        -(s * t k * ε k * (‖xStar‖ ^ 2 - ‖xBar (k + 1)‖ ^ 2)) := by
    have hexp := norm_sub_sq_real (xBar (k + 1)) xStar
    rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_comm (xBar (k + 1)) xStar, hexp]
    dsimp only [q]
    ring
  have heps_id :
      2 * s * t k ^ 2 * ((ε (k + 1) - ε k) / 2) * ‖xBar (k + 1)‖ ^ 2 =
        -(s * t k ^ 2 * (ε k - ε (k + 1)) * ‖xBar (k + 1)‖ ^ 2) := by
    ring
  have hmul_E :
      alphaSeq t k *
          (2 * s * t (k - 1) ^ 2 * (tikhonovObj g f ε k (x k) - tikhonovObj g f ε k (xBar k)) +
            ‖etaSeq t x y k - xStar‖ ^ 2) =
        2 * s * t (k - 1) ^ 2 * alphaSeq t k *
          (tikhonovObj g f ε k (x k) - tikhonovObj g f ε k (xBar k)) +
          alphaSeq t k * ‖etaSeq t x y k - xStar‖ ^ 2 := by
    ring
  have h1α_norm :
      ‖etaSeq t x y k - xStar‖ ^ 2 - alphaSeq t k * ‖etaSeq t x y k - xStar‖ ^ 2 =
        ((t k ^ 2 - t k) / t (k - 1) ^ 2) * ‖etaSeq t x y k - xStar‖ ^ 2 := by
    calc ‖etaSeq t x y k - xStar‖ ^ 2 - alphaSeq t k * ‖etaSeq t x y k - xStar‖ ^ 2
        = (1 - alphaSeq t k) * ‖etaSeq t x y k - xStar‖ ^ 2 := by ring
      _ = ((t k ^ 2 - t k) / t (k - 1) ^ 2) * ‖etaSeq t x y k - xStar‖ ^ 2 := by
          rw [ht.one_sub_alphaSeq_eq hk]
  rw [← alphaSeq_def] at heta hdrop4
  rw [hpq_curr, neg_mul, neg_mul] at hcomb_tf
  rw [hpq_alpha, hpq_curr, hpq_prev] at hpil
  simp only [energyFunctional_def, Nat.add_sub_cancel]
  linarith

end ThreePillars

end Papers.arxiv_2407_10350
