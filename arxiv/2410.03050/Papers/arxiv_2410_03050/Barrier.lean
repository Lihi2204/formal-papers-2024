module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Romero, Damián Fernández, and Germán
   Ariel Torres, "Enhancing sharp augmented Lagrangian methods with smoothing techniques for
   nonlinear programming", arXiv:2410.03050 (v1), https://arxiv.org/abs/2410.03050. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Formalization license: Apache-2.0.
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03050.Defs

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Inverse-Barrier Smoothing and Failure of Unregularized Inexact Stationarity

Inverse-barrier-regularized smoothing $\hat{L}^s_{\lambda, r}$, its lower semicontinuity, $C^k$
smoothness, primal/smoothing/joint derivatives, convexity and unique minimizer in $t > 0$, and the
non-existence of inexact stationary points without barrier regularization on a scalar quadratic
equality-constrained problem under standard Lean axioms.

## Main declarations

- **Barrier smoothing & calculus**: `Papers.arxiv_2410_03050.barrierAugLag`,
  `Papers.arxiv_2410_03050.barrierAugLagReal`,
  `Papers.arxiv_2410_03050.lowerSemicontinuous_barrierAugLag`,
  `Papers.arxiv_2410_03050.contDiffOn_barrierAugLagReal`,
  `Papers.arxiv_2410_03050.gradient_barrierAugLagReal_fst`,
  `Papers.arxiv_2410_03050.deriv_barrierAugLagReal_snd`,
  `Papers.arxiv_2410_03050.hasGradientAt_barrierAugLagReal`,
  `Papers.arxiv_2410_03050.gradient_barrierAugLagReal`,
  `Papers.arxiv_2410_03050.norm_sq_gradient_barrierAugLagReal`,
  `Papers.arxiv_2410_03050.norm_smoothAugLagPrimalGrad_le_of_norm_gradient_barrierAugLagReal_le`,
  `Papers.arxiv_2410_03050.abs_deriv_barrierAugLagReal_le_of_norm_gradient_barrierAugLagReal_le`,
  `Papers.arxiv_2410_03050.convexOn_barrierAugLagReal_snd`,
  `Papers.arxiv_2410_03050.isMinOn_barrierAugLagReal_snd_iff`.
- **Scalar quadratic counterexample**:
  `Papers.arxiv_2410_03050.scalarQuadObj`, `Papers.arxiv_2410_03050.scalarIdCon`,
  `Papers.arxiv_2410_03050.isNLPStationaryWith_scalarQuad_zero`,
  `Papers.arxiv_2410_03050.scalarQuad_unique_solution`,
  `Papers.arxiv_2410_03050.scalarQuad_no_inexact_stationary_point`.

## Source correspondence

Corresponds to `paper_ROMERO.tex` (`arXiv:2410.03050v1`):
Section 3 (Example 1, Eqs. (8)–(10), and the smoothing-variable minimizer formula).
-/

public section

namespace Papers.arxiv_2410_03050

open Filter Optimization Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

section BarrierAugLag
variable {n m : ℕ}
local notation "Rn" => EuclideanSpace ℝ (Fin n)
local notation "Rm" => EuclideanSpace ℝ (Fin m)
local notation "PrimalSmooth" => WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)

/-- Inverse-barrier-regularized smoothing function
$\hat{L}^s_{\lambda, r}(x, t) = \tilde{L}_{\lambda, r}(x, t) + \frac{r}{2 t} s^2$ for $t > 0$,
and $\top$ for $t \le 0$. -/
noncomputable def barrierAugLag (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm) (r s : ℝ)
    (x : Rn) (t : ℝ) : EReal :=
  if 0 < t then smoothAugLag f h lam r x t + (((r / (2 * t)) * s ^ 2 : ℝ) : EReal) else ⊤

/-- Definitional unfolding of `barrierAugLag`. -/
theorem barrierAugLag_def (f : Rn → ℝ) (h : Rn → Rm) :
    barrierAugLag f h = fun lam r s x t ↦
      if 0 < t then smoothAugLag f h lam r x t + (((r / (2 * t)) * s ^ 2 : ℝ) : EReal)
      else ⊤ := by rfl

@[simp] theorem barrierAugLag_of_pos (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm)
    (r s : ℝ) (x : Rn) {t : ℝ} (ht : 0 < t) : barrierAugLag f h lam r s x t =
      smoothAugLag f h lam r x t + (((r / (2 * t)) * s ^ 2 : ℝ) : EReal) := by
  simp only [barrierAugLag, ht, ↓reduceIte]

@[simp] theorem barrierAugLag_of_nonpos (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm)
    (r s : ℝ) (x : Rn) {t : ℝ} (ht : t ≤ 0) : barrierAugLag f h lam r s x t = ⊤ := by
  simp only [barrierAugLag, ht.not_gt, ↓reduceIte]

@[simp] theorem barrierAugLag_ne_bot (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm)
    (r s : ℝ) (x : Rn) (t : ℝ) : barrierAugLag f h lam r s x t ≠ ⊥ := by
  by_cases ht : 0 < t
  · rw [barrierAugLag_of_pos f h lam r s x ht, smoothAugLag_of_pos f h lam r x ht, ← EReal.coe_add]
    exact EReal.coe_ne_bot _
  · rw [barrierAugLag_of_nonpos f h lam r s x (not_lt.1 ht)]; exact top_ne_bot

/-- Pointwise dominance $\tilde{L}_{\lambda, r}(x, t) \le \hat{L}^s_{\lambda, r}(x, t)$ when
$r \ge 0$. -/
theorem smoothAugLag_le_barrierAugLag (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm)
    {r : ℝ} (hr : 0 ≤ r) (s : ℝ) (x : Rn) (t : ℝ) :
    smoothAugLag f h lam r x t ≤ barrierAugLag f h lam r s x t := by
  by_cases ht : 0 < t
  · rw [barrierAugLag_of_pos f h lam r s x ht, smoothAugLag_of_pos f h lam r x ht,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hbar : 0 ≤ (r / (2 * t)) * s ^ 2 := by positivity
    linarith
  · rw [barrierAugLag_of_nonpos f h lam r s x (not_lt.1 ht)]; exact le_top

/-- Real-valued branch of $\hat{L}^s_{\lambda, r}$ on $t > 0$ over
`WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)`. -/
noncomputable def barrierAugLagReal (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm)
    (r s : ℝ) (z : PrimalSmooth) : ℝ := smoothAugLagReal f h lam r z + (r / (2 * z.ofLp.2)) * s ^ 2

/-- Definitional unfolding of `barrierAugLagReal`. -/
theorem barrierAugLagReal_def (f : Rn → ℝ) (h : Rn → Rm) :
    barrierAugLagReal f h = fun lam r s z ↦
      smoothAugLagReal f h lam r z + (r / (2 * z.ofLp.2)) * s ^ 2 := by rfl

@[simp, grind =] theorem barrierAugLagReal_apply (f : Rn → ℝ) (h : Rn → Rm)
    (lam : Rm) (r s : ℝ) (z : PrimalSmooth) :
    barrierAugLagReal f h lam r s z =
      smoothAugLagReal f h lam r z + (r / (2 * z.ofLp.2)) * s ^ 2 := by rfl

/-- On $t > 0$, `barrierAugLag` agrees with the coercion of `barrierAugLagReal`. -/
theorem barrierAugLag_eq_coe_barrierAugLagReal (f : Rn → ℝ) (h : Rn → Rm)
    (lam : Rm) (r s : ℝ) (x : Rn) {t : ℝ} (ht : 0 < t) :
    barrierAugLag f h lam r s x t =
      (barrierAugLagReal f h lam r s (WithLp.toLp 2 (x, t)) : EReal) := by
  simp [ht, EReal.coe_add]

private lemma exists_real_le_of_lt_top {b : EReal} (hb : b < ⊤) : ∃ B : ℝ, b ≤ (B : EReal) := by
  induction b with
  | bot => exact ⟨0, bot_le⟩ | coe r => exact ⟨r, le_rfl⟩
  | top => exact absurd hb (lt_irrefl _)

private lemma lowerSemicontinuous_barrierTerm {c : ℝ} (hc : 0 < c) :
    LowerSemicontinuous (fun t : ℝ ↦ if 0 < t then ((c / (2 * t) : ℝ) : EReal) else ⊤) := by
  intro t₀ b hb; rcases lt_trichotomy t₀ 0 with ht | rfl | ht
  · have hb' : b < ⊤ := by simpa [ht.not_gt] using hb
    filter_upwards [isOpen_Iio.mem_nhds ht] with t ht'; simpa [ht'.not_gt] using hb'
  · have hb' : b < ⊤ := by simpa using hb
    obtain ⟨B, hB⟩ := exists_real_le_of_lt_top hb'
    let M : ℝ := max 1 (B + 1); have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    filter_upwards [isOpen_Iio.mem_nhds (by positivity : (0 : ℝ) < c / (2 * M))] with t ht
    by_cases htpos : 0 < t
    · have hMc : M * (2 * (c / (2 * M))) = c := by field_simp
      have hmul : M * (2 * t) < c :=
        (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left ht two_pos) hM).trans_eq hMc
      have hdiv : M < c / (2 * t) := (lt_div_iff₀ (by positivity)).2 hmul
      have hreal : B < c / (2 * t) := by linarith [le_max_right (1 : ℝ) (B + 1)]
      simpa [htpos] using lt_of_le_of_lt hB (EReal.coe_lt_coe_iff.2 hreal)
    · simpa [htpos] using hb'
  · have hb' : b < ((c / (2 * t₀) : ℝ) : EReal) := by simpa [ht] using hb
    have hcont : ContinuousAt (fun t : ℝ ↦ ((c / (2 * t) : ℝ) : EReal)) t₀ :=
      continuous_coe_real_ereal.continuousAt.comp
        (continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by linarith))
    filter_upwards [isOpen_Ioi.mem_nhds ht, hcont (Ioi_mem_nhds hb')] with t ht' hbt
    have htpos : 0 < t := ht'; simpa [htpos] using hbt

/-- Lower semicontinuity of $\hat{L}^s_{\lambda, r}$ on $\mathbb{R}^n \times \mathbb{R}$ when
$f, h$ are continuous, $r > 0$, and $s \ne 0$. -/
theorem lowerSemicontinuous_barrierAugLag {f : Rn → ℝ} {h : Rn → Rm}
    (hf : Continuous f) (hh : Continuous h) (lam : Rm) {r s : ℝ} (hr : 0 < r) (hs : s ≠ 0) :
    LowerSemicontinuous (fun z : PrimalSmooth ↦ barrierAugLag f h lam r s z.ofLp.1 z.ofLp.2) := by
  let bTerm : PrimalSmooth → EReal :=
    fun z ↦ if 0 < z.ofLp.2 then (((r * s ^ 2) / (2 * z.ofLp.2) : ℝ) : EReal) else ⊤
  have hbTerm : LowerSemicontinuous bTerm :=
    (lowerSemicontinuous_barrierTerm (mul_pos hr (sq_pos_of_ne_zero hs))).comp
      (WithLp.sndL 2 ℝ Rn ℝ).continuous
  have hsum := (lowerSemicontinuous_smoothAugLag hf hh lam hr).add' hbTerm fun z ↦
    EReal.continuousAt_add (.inr (by dsimp only [bTerm]; split_ifs <;> simp))
      (.inl (smoothAugLag_ne_bot f h lam r _ _))
  have heq : (fun z ↦ smoothAugLag f h lam r z.ofLp.1 z.ofLp.2 + bTerm z) =
      fun z ↦ barrierAugLag f h lam r s z.ofLp.1 z.ofLp.2 := by
    ext z; dsimp only [bTerm]; split_ifs with hz
    · rw [barrierAugLag_of_pos f h lam r s _ hz]; congr 1; simp [div_mul_eq_mul_div]
    · rw [barrierAugLag_of_nonpos f h lam r s _ (not_lt.1 hz),
        EReal.add_top_of_ne_bot (smoothAugLag_ne_bot f h lam r _ _)]
  rwa [← heq]

/-- Smoothness ($C^k$) of `barrierAugLagReal` on $\{z \mid 0 < z.2\}$ whenever $f$ and $h$ are
$C^k$. -/
theorem contDiffOn_barrierAugLagReal {k : WithTop ℕ∞} {f : Rn → ℝ} {h : Rn → Rm}
    (hf : ContDiff ℝ k f) (hh : ContDiff ℝ k h) (lam : Rm) (r s : ℝ) :
    ContDiffOn ℝ k (barrierAugLagReal f h lam r s) {z : PrimalSmooth | 0 < z.ofLp.2} := by
  have h2 : ContDiff ℝ k (fun z : PrimalSmooth ↦ z.ofLp.2) := (WithLp.sndL 2 ℝ Rn ℝ).contDiff
  have hbar : ContDiffOn ℝ k (fun z : PrimalSmooth ↦ (r / (2 * z.ofLp.2)) * s ^ 2)
      {z | 0 < z.ofLp.2} :=
    (contDiffOn_const.div (contDiffOn_const.mul h2.contDiffOn) fun z hz ↦ by
      have hz' : 0 < z.ofLp.2 := hz; linarith).mul contDiffOn_const
  exact (contDiffOn_smoothAugLagReal hf hh lam r).add hbar

/-- The primal gradient of `barrierAugLagReal` equals `smoothAugLagPrimalGrad`. -/
theorem gradient_barrierAugLagReal_fst (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm)
    (r s : ℝ) (x : Rn) {t : ℝ} (_ht : 0 < t) :
    ∇ (fun y ↦ barrierAugLagReal f h lam r s (WithLp.toLp 2 (y, t))) x =
      smoothAugLagPrimalGrad f h lam r x t := by
  simp only [smoothAugLagPrimalGrad_apply, gradient, barrierAugLagReal_apply]
  congr 1; exact fderiv_add_const ((r / (2 * t)) * s ^ 2)

private lemma hasDerivAt_barrierAugLagReal_snd (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm)
    (r s : ℝ) (x : Rn) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ barrierAugLagReal f h lam r s (WithLp.toLp 2 (x, τ)))
      ((r / 2) * (1 - (‖h x‖ ^ 2 + s ^ 2) / t ^ 2)) t := by
  have hsnd := hasDerivAt_smoothAugLagReal_snd f h lam r x ht
  have hbar := (hasDerivAt_inv ht.ne').const_mul ((r / 2) * s ^ 2)
  have hfun : (fun τ ↦ barrierAugLagReal f h lam r s (WithLp.toLp 2 (x, τ))) =
      fun τ ↦ smoothAugLagReal f h lam r (WithLp.toLp 2 (x, τ)) + (r / 2) * s ^ 2 * τ⁻¹ :=
    funext fun τ ↦ by simp only [barrierAugLagReal_apply]; ring
  rw [hfun, show (r / 2) * (1 - (‖h x‖ ^ 2 + s ^ 2) / t ^ 2) =
    (r / 2) * (1 - ‖h x‖ ^ 2 / t ^ 2) + (r / 2) * s ^ 2 * (-(t ^ 2)⁻¹) by field_simp; ring]
  exact hsnd.fun_add hbar

/-- Partial derivative $\frac{\partial \hat{L}^s_{\lambda, r}}{\partial t}(x, t) =
\frac{r}{2}(1 - \frac{\|h(x)\|^2 + s^2}{t^2})$ for $t > 0$. -/
theorem deriv_barrierAugLagReal_snd (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm) (r s : ℝ)
    (x : Rn) {t : ℝ} (ht : 0 < t) :
    deriv (fun τ ↦ barrierAugLagReal f h lam r s (WithLp.toLp 2 (x, τ))) t =
      (r / 2) * (1 - (‖h x‖ ^ 2 + s ^ 2) / t ^ 2) :=
  (hasDerivAt_barrierAugLagReal_snd f h lam r s x ht).deriv

/-- Joint `HasGradientAt` of `barrierAugLagReal` at $(x, t)$ for $t > 0$. -/
theorem hasGradientAt_barrierAugLagReal {f : Rn → ℝ} {h : Rn → Rm} {x : Rn}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (lam : Rm) (r s : ℝ)
    {t : ℝ} (ht : 0 < t) : HasGradientAt (barrierAugLagReal f h lam r s)
      (WithLp.toLp 2 (smoothAugLagPrimalGrad f h lam r x t,
        (r / 2) * (1 - (‖h x‖ ^ 2 + s ^ 2) / t ^ 2))) (WithLp.toLp 2 (x, t)) := by
  let z₀ : PrimalSmooth := WithLp.toLp 2 (x, t); let sndL := WithLp.sndL 2 ℝ Rn ℝ
  have hsmooth := (hasGradientAt_smoothAugLagReal hf hh lam r ht).hasFDerivAt
  have hbar :=
    ((hasDerivAt_inv ht.ne').const_mul ((r / 2) * s ^ 2)).comp_hasFDerivAt z₀ sndL.hasFDerivAt
  have hfun : barrierAugLagReal f h lam r s =
      fun z ↦ smoothAugLagReal f h lam r z + ((fun y ↦ (r / 2) * s ^ 2 * y⁻¹) ∘ sndL) z :=
    funext fun z ↦ by
      simp only [barrierAugLagReal_apply, Function.comp_def]
      have hsz : sndL z = z.ofLp.2 := rfl; rw [hsz]; ring
  have hclm : InnerProductSpace.toDual ℝ PrimalSmooth
      (WithLp.toLp 2 (smoothAugLagPrimalGrad f h lam r x t,
        (r / 2) * (1 - (‖h x‖ ^ 2 + s ^ 2) / t ^ 2))) =
      InnerProductSpace.toDual ℝ PrimalSmooth
        (WithLp.toLp 2 (smoothAugLagPrimalGrad f h lam r x t, (r / 2) * (1 - ‖h x‖ ^ 2 / t ^ 2))) +
        (((r / 2) * s ^ 2 * -(t ^ 2)⁻¹) • sndL) := by
    ext w; simp only [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply, add_apply,
      smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    have hsw : sndL w = w.ofLp.2 := rfl; rw [hsw]; field_simp; ring
  rw [hasGradientAt_iff_hasFDerivAt, hfun, hclm]; exact hsmooth.fun_add hbar

/-- Joint gradient of `barrierAugLagReal` on `WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)` at
$(x, t)$ for $t > 0$. -/
theorem gradient_barrierAugLagReal {f : Rn → ℝ} {h : Rn → Rm} {x : Rn}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (lam : Rm) (r s : ℝ)
    {t : ℝ} (ht : 0 < t) :
    ∇ (barrierAugLagReal f h lam r s) (WithLp.toLp 2 (x, t)) =
      WithLp.toLp 2 (smoothAugLagPrimalGrad f h lam r x t,
        (r / 2) * (1 - (‖h x‖ ^ 2 + s ^ 2) / t ^ 2)) :=
  (hasGradientAt_barrierAugLagReal hf hh lam r s ht).gradient

/-- Squared Euclidean norm of the joint gradient of `barrierAugLagReal` at $(x, t)$ ($t > 0$). -/
theorem norm_sq_gradient_barrierAugLagReal {f : Rn → ℝ} {h : Rn → Rm} {x : Rn}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (lam : Rm) (r s : ℝ)
    {t : ℝ} (ht : 0 < t) :
    ‖∇ (barrierAugLagReal f h lam r s) (WithLp.toLp 2 (x, t))‖ ^ 2 =
      ‖smoothAugLagPrimalGrad f h lam r x t‖ ^ 2 +
        ((r / 2) * (1 - (‖h x‖ ^ 2 + s ^ 2) / t ^ 2)) ^ 2 := by
  rw [gradient_barrierAugLagReal hf hh lam r s ht, WithLp.prod_norm_sq_eq_of_L2]
  change ‖smoothAugLagPrimalGrad f h lam r x t‖ ^ 2 +
      ‖(r / 2) * (1 - (‖h x‖ ^ 2 + s ^ 2) / t ^ 2)‖ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs]

/-- Bound on the primal gradient norm from the joint gradient norm of `barrierAugLagReal`. -/
theorem norm_smoothAugLagPrimalGrad_le_of_norm_gradient_barrierAugLagReal_le
    {f : Rn → ℝ} {h : Rn → Rm} {x : Rn} (hf : DifferentiableAt ℝ f x)
    (hh : DifferentiableAt ℝ h x) (lam : Rm) (r s : ℝ) {t ε : ℝ} (ht : 0 < t)
    (hgrad : ‖∇ (barrierAugLagReal f h lam r s) (WithLp.toLp 2 (x, t))‖ ≤ ε) :
    ‖smoothAugLagPrimalGrad f h lam r x t‖ ≤ ε := by
  have h1 := norm_sq_gradient_barrierAugLagReal hf hh lam r s ht
  have h2 : 0 ≤ ((r / 2) * (1 - (‖h x‖ ^ 2 + s ^ 2) / t ^ 2)) ^ 2 := sq_nonneg _
  have h3 := pow_le_pow_left₀ (norm_nonneg _) hgrad 2
  exact le_of_sq_le_sq (by linarith) ((norm_nonneg _).trans hgrad)

/-- Bound on $|\frac{\partial \hat{L}^s_{\lambda, r}}{\partial t}(x, t)|$ from the joint gradient
norm of `barrierAugLagReal`. -/
theorem abs_deriv_barrierAugLagReal_le_of_norm_gradient_barrierAugLagReal_le
    {f : Rn → ℝ} {h : Rn → Rm} {x : Rn} (hf : DifferentiableAt ℝ f x)
    (hh : DifferentiableAt ℝ h x) (lam : Rm) (r s : ℝ) {t ε : ℝ} (ht : 0 < t)
    (hgrad : ‖∇ (barrierAugLagReal f h lam r s) (WithLp.toLp 2 (x, t))‖ ≤ ε) :
    |deriv (fun τ ↦ barrierAugLagReal f h lam r s (WithLp.toLp 2 (x, τ))) t| ≤ ε := by
  rw [deriv_barrierAugLagReal_snd f h lam r s x ht]
  have h1 := norm_sq_gradient_barrierAugLagReal hf hh lam r s ht
  have h2 : 0 ≤ ‖smoothAugLagPrimalGrad f h lam r x t‖ ^ 2 := sq_nonneg _
  have h3 := pow_le_pow_left₀ (norm_nonneg _) hgrad 2
  have hsq : ((r / 2) * (1 - (‖h x‖ ^ 2 + s ^ 2) / t ^ 2)) ^ 2 ≤ ε ^ 2 := by linarith
  rw [← sq_abs] at hsq; exact le_of_sq_le_sq hsq ((norm_nonneg _).trans hgrad)

/-- Convexity of $\tau \mapsto \hat{L}^s_{\lambda, r}(x, \tau)$ on $(0, \infty)$ for $r > 0$
and $s > 0$. -/
theorem convexOn_barrierAugLagReal_snd (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm)
    {r s : ℝ} (hr : 0 < r) (_hs : 0 < s) (x : Rn) :
    ConvexOn ℝ (Set.Ioi 0) (fun τ ↦ barrierAugLagReal f h lam r s (WithLp.toLp 2 (x, τ))) := by
  let g : ℝ → ℝ := fun τ ↦ barrierAugLagReal f h lam r s (WithLp.toLp 2 (x, τ))
  have hg_diff : DifferentiableOn ℝ g (Set.Ioi 0) := fun τ hτ ↦
    (hasDerivAt_barrierAugLagReal_snd f h lam r s x hτ).differentiableAt.differentiableWithinAt
  have hg'_deriv : ∀ τ ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (deriv g) (r * (‖h x‖ ^ 2 + s ^ 2) / τ ^ 3) τ := fun τ hτ ↦ by
    have heq : deriv g =ᶠ[𝓝 τ] fun u ↦ (r / 2) * (1 - (‖h x‖ ^ 2 + s ^ 2) * (u ^ 2)⁻¹) := by
      filter_upwards [isOpen_Ioi.mem_nhds hτ] with u hu
      simpa [g, div_eq_mul_inv] using deriv_barrierAugLagReal_snd f h lam r s x hu
    have hpow : HasDerivAt (fun u : ℝ ↦ (u ^ 2)⁻¹) (-((2 : ℝ) * τ) / (τ ^ 2) ^ 2) τ := by
      simpa using (hasDerivAt_pow 2 τ).fun_inv (pow_ne_zero 2 (ne_of_gt hτ))
    have h1 := ((hasDerivAt_const τ (1 : ℝ)).sub (hpow.const_mul (‖h x‖ ^ 2 + s ^ 2))).const_mul
      (r / 2)
    exact (show HasDerivAt (fun u ↦ (r / 2) * (1 - (‖h x‖ ^ 2 + s ^ 2) * (u ^ 2)⁻¹))
      (r * (‖h x‖ ^ 2 + s ^ 2) / τ ^ 3) τ by convert h1 using 1; field_simp; ring
      ).congr_of_eventuallyEq heq
  refine convexOn_of_deriv2_nonneg (convex_Ioi 0) hg_diff.continuousOn
    (by rw [interior_Ioi]; exact hg_diff) (by rw [interior_Ioi]; exact fun τ hτ ↦
      (hg'_deriv τ hτ).differentiableAt.differentiableWithinAt)
    (by rw [interior_Ioi]; intro τ hτ; have hτpos : 0 < τ := hτ
        change 0 ≤ deriv (deriv g) τ; rw [(hg'_deriv τ hτ).deriv]; positivity)

/-- Unique minimizer of $\tau \mapsto \hat{L}^s_{\lambda, r}(x, \tau)$ on $(0, \infty)$ for
$r > 0$ and $s > 0$: $t > 0$ is a minimizer on $(0, \infty)$ iff $t = \sqrt{\|h(x)\|^2 + s^2}$. -/
theorem isMinOn_barrierAugLagReal_snd_iff (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (x : Rn) (t : ℝ) :
    (0 < t ∧ IsMinOn (fun τ ↦ barrierAugLagReal f h lam r s (WithLp.toLp 2 (x, τ)))
      (Set.Ioi 0) t) ↔ t = Real.sqrt (‖h x‖ ^ 2 + s ^ 2) := by
  let tStar : ℝ := Real.sqrt (‖h x‖ ^ 2 + s ^ 2)
  have htStar_sq : tStar ^ 2 = ‖h x‖ ^ 2 + s ^ 2 := Real.sq_sqrt (by positivity)
  have htStar_pos : 0 < tStar := Real.sqrt_pos.2 (by positivity)
  have hdiff : ∀ {τ : ℝ}, τ ≠ 0 → barrierAugLagReal f h lam r s (WithLp.toLp 2 (x, τ)) -
      barrierAugLagReal f h lam r s (WithLp.toLp 2 (x, tStar)) =
      (r / (2 * τ)) * (τ - tStar) ^ 2 := fun {τ} hτ ↦ by
    simp only [barrierAugLagReal_apply, smoothAugLagReal_apply]
    calc (f x + ⟪lam, h x⟫_ℝ + r / (2 * τ) * ‖h x‖ ^ 2 + r / 2 * τ + r / (2 * τ) * s ^ 2) -
          (f x + ⟪lam, h x⟫_ℝ + r / (2 * tStar) * ‖h x‖ ^ 2 + r / 2 * tStar +
            r / (2 * tStar) * s ^ 2)
          = r / (2 * τ) * (‖h x‖ ^ 2 + s ^ 2) + r / 2 * τ -
              (r / (2 * tStar) * (‖h x‖ ^ 2 + s ^ 2) + r / 2 * tStar) := by ring
      _ = r / (2 * τ) * tStar ^ 2 + r / 2 * τ -
            (r / (2 * tStar) * tStar ^ 2 + r / 2 * tStar) := by rw [htStar_sq]
      _ = (r / (2 * τ)) * (τ - tStar) ^ 2 := by field_simp; ring
  refine ⟨fun ⟨ht, hmin⟩ ↦ ?_, ?_⟩
  · have hle : barrierAugLagReal f h lam r s (WithLp.toLp 2 (x, t)) ≤
        barrierAugLagReal f h lam r s (WithLp.toLp 2 (x, tStar)) := hmin htStar_pos
    have hsub : (r / (2 * t)) * (t - tStar) ^ 2 ≤ 0 := by rw [← hdiff ht.ne']; linarith
    have hsq : (t - tStar) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsub (by positivity)
    linarith [sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))]
  · rintro rfl; refine ⟨htStar_pos, fun τ hτ ↦ ?_⟩
    have hτpos : 0 < τ := hτ
    have hge : 0 ≤ (r / (2 * τ)) * (τ - tStar) ^ 2 := by positivity
    rw [← hdiff hτpos.ne'] at hge
    change barrierAugLagReal f h lam r s (WithLp.toLp 2 (x, tStar)) ≤ _; linarith

end BarrierAugLag

section ScalarQuadExample

/-- Scalar quadratic objective $f(x) = \frac{1}{2} x_0^2$ on $\mathbb{R}^1$. -/
noncomputable def scalarQuadObj (x : EuclideanSpace ℝ (Fin 1)) : ℝ := (1 / 2 : ℝ) * (x 0) ^ 2

/-- Identity equality constraint $h(x) = x$ on $\mathbb{R}^1$. -/
def scalarIdCon (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) := x

/-- Definitional unfolding of `scalarQuadObj`. -/
theorem scalarQuadObj_def :
    scalarQuadObj = fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (x 0) ^ 2 := by rfl

/-- Definitional unfolding of `scalarIdCon`. -/
theorem scalarIdCon_def : scalarIdCon = fun x : EuclideanSpace ℝ (Fin 1) ↦ x := by rfl

@[simp] theorem scalarQuadObj_apply (x : EuclideanSpace ℝ (Fin 1)) :
    scalarQuadObj x = (1 / 2 : ℝ) * (x 0) ^ 2 := by rfl

@[simp] theorem scalarIdCon_apply (x : EuclideanSpace ℝ (Fin 1)) : scalarIdCon x = x := by rfl

private lemma hasGradientAt_scalarQuadObj (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt scalarQuadObj x x := by
  have hp := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)
  have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) = scalarQuadObj := by
    ext y; simp [EuclideanSpace.real_norm_sq_eq]
  rw [← heq, hasGradientAt_iff_hasFDerivAt]; convert hp using 1; ext v; simp

private lemma differentiable_scalarQuadObj : Differentiable ℝ scalarQuadObj := fun x ↦
  (hasGradientAt_scalarQuadObj x).differentiableAt

private lemma differentiable_scalarIdCon : Differentiable ℝ scalarIdCon := differentiable_id

/-- The origin `0` with multiplier `0` is stationary for $\min \{ \frac{1}{2} x^2 \mid x = 0 \}$. -/
theorem isNLPStationaryWith_scalarQuad_zero :
    IsNLPStationaryWith scalarQuadObj scalarIdCon 0 0 := by
  rw [isNLPStationaryWith_iff_gradient (differentiable_scalarQuadObj 0)
    (differentiable_scalarIdCon 0) 0]
  simp [(hasGradientAt_scalarQuadObj 0).gradient]

/-- Uniqueness of the feasible point and KKT pair `(0, 0)` for
$\min \{ \frac{1}{2} x^2 \mid x = 0 \}$. -/
theorem scalarQuad_unique_solution (x lam : EuclideanSpace ℝ (Fin 1))
    (hstat : IsNLPStationaryWith scalarQuadObj scalarIdCon x lam) : x = 0 ∧ lam = 0 := by
  rw [isNLPStationaryWith_iff_gradient (differentiable_scalarQuadObj x)
    (differentiable_scalarIdCon x) lam] at hstat
  rcases hstat with ⟨hgrad, hx⟩
  have hcon : (fderiv ℝ scalarIdCon x).adjoint = ContinuousLinearMap.id ℝ _ := by
    change (fderiv ℝ (id : EuclideanSpace ℝ (Fin 1) → _) x).adjoint = _
    rw [fderiv_id]; exact ContinuousLinearMap.adjoint_id
  rw [(hasGradientAt_scalarQuadObj x).gradient, hcon, ContinuousLinearMap.id_apply] at hgrad
  have hx0 : x = 0 := hx; rw [hx0, zero_add] at hgrad; exact ⟨hx0, hgrad⟩

/-- Non-existence of inexact stationary points for `smoothAugLagReal` on
$\min \{ \frac{1}{2} x^2 \mid x = 0 \}$: whenever $c > 0$ and $\|\lambda\| + c \le r$, there exists
$\varepsilon_0 > 0$ such that for all $0 < \varepsilon \le \varepsilon_0$, no $(x, t)$ with $t > 0$
satisfies $\|\nabla \tilde{L}_{\lambda, r}(x, t)\| \le \varepsilon$. -/
theorem scalarQuad_no_inexact_stationary_point (lam : EuclideanSpace ℝ (Fin 1))
    {r c : ℝ} (hc : 0 < c) (hr : ‖lam‖ + c ≤ r) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ¬ ∃ (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ), 0 < t ∧
        ‖∇ (smoothAugLagReal scalarQuadObj scalarIdCon lam r) (WithLp.toLp 2 (x, t))‖ ≤ ε := by
  refine ⟨c / 4, by linarith, fun ε hε_pos hε_le ⟨x, t, ht, hgrad⟩ ↦ ?_⟩
  have hprimal := smoothAugLagPrimalGrad_eq (differentiable_scalarQuadObj x)
    (differentiable_scalarIdCon x) lam r ht
  have hcon : (fderiv ℝ scalarIdCon x).adjoint = ContinuousLinearMap.id ℝ _ := by
    change (fderiv ℝ (id : EuclideanSpace ℝ (Fin 1) → _) x).adjoint = _
    rw [fderiv_id]; exact ContinuousLinearMap.adjoint_id
  rw [(hasGradientAt_scalarQuadObj x).gradient, hcon, ContinuousLinearMap.id_apply] at hprimal
  have hlam_norm : |lam 0| = ‖lam‖ :=
    (sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _)).1 (by simp [EuclideanSpace.real_norm_sq_eq])
  have hprimal_sq : ‖smoothAugLagPrimalGrad scalarQuadObj scalarIdCon lam r x t‖ ^ 2 =
      ((1 + r / t) * x 0 + lam 0) ^ 2 := by
    rw [hprimal, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    simp only [scalarIdCon_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hcon_norm : ‖scalarIdCon x‖ ^ 2 = (x 0) ^ 2 := by
    simp [scalarIdCon, EuclideanSpace.real_norm_sq_eq]
  have htot_sq : ((1 + r / t) * x 0 + lam 0) ^ 2 +
      ((r / 2) * (1 - (x 0) ^ 2 / t ^ 2)) ^ 2 ≤ ε ^ 2 := by
    rw [← hprimal_sq, ← hcon_norm, ← norm_sq_gradient_smoothAugLagReal
      (differentiable_scalarQuadObj x) (differentiable_scalarIdCon x) lam r ht]
    exact pow_le_pow_left₀ (norm_nonneg _) hgrad 2
  have hg1_abs : |(1 + r / t) * x 0 + lam 0| ≤ ε :=
    le_of_sq_le_sq (by rw [sq_abs]; nlinarith [sq_nonneg ((r / 2) * (1 - (x 0) ^ 2 / t ^ 2))])
      hε_pos.le
  have hg2_abs : |(r / 2) * (1 - (x 0) ^ 2 / t ^ 2)| ≤ ε :=
    le_of_sq_le_sq (by rw [sq_abs]; nlinarith [sq_nonneg ((1 + r / t) * x 0 + lam 0)]) hε_pos.le
  have hrc : c ≤ r := by linarith [norm_nonneg lam]
  have hrpos : 0 < r := lt_of_lt_of_le hc hrc
  have h1_bound : (t + r) * |x 0| ≤ t * (r - c + ε) := by
    have htri : |(1 + r / t) * x 0| ≤ ε + |lam 0| := by
      rw [show (1 + r / t) * x 0 = ((1 + r / t) * x 0 + lam 0) + (-lam 0) by ring]
      exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add hg1_abs le_rfl)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + r / t)] at htri
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith [hlam_norm] : (1 + r / t) * |x 0| ≤ r - c + ε) ht.le
    linarith only [hmul, show t * ((1 + r / t) * |x 0|) = (t + r) * |x 0| by field_simp]
  have h1_sq : (t + r) ^ 2 * (x 0) ^ 2 ≤ t ^ 2 * (r - c + ε) ^ 2 := by
    have hsq := mul_self_le_mul_self (by positivity : 0 ≤ (t + r) * |x 0|) h1_bound
    have hl : ((t + r) * |x 0|) * ((t + r) * |x 0|) = (t + r) ^ 2 * (x 0) ^ 2 := by
      rw [show ((t + r) * |x 0|) * ((t + r) * |x 0|) = (t + r) ^ 2 * |x 0| ^ 2 by ring, sq_abs]
    linarith only [hsq, hl,
      show (t * (r - c + ε)) * (t * (r - c + ε)) = t ^ 2 * (r - c + ε) ^ 2 by ring]
  have h2_bound : (1 - 2 * ε / r) * t ^ 2 ≤ (x 0) ^ 2 := by
    have hle := (abs_le.1 hg2_abs).2; rw [mul_sub, mul_one] at hle
    have hdiv := div_le_div_of_nonneg_right
      (by linarith only [hle] : r / 2 - ε ≤ (r / 2) * ((x 0) ^ 2 / t ^ 2))
      (by positivity : 0 ≤ r / 2)
    rw [show (r / 2 - ε) / (r / 2) = 1 - 2 * ε / r by field_simp,
      show (r / 2) * ((x 0) ^ 2 / t ^ 2) / (r / 2) = (x 0) ^ 2 / t ^ 2 by field_simp] at hdiv
    have hmul := mul_le_mul_of_nonneg_right hdiv (sq_nonneg t)
    rwa [show ((x 0) ^ 2 / t ^ 2) * t ^ 2 = (x 0) ^ 2 by field_simp] at hmul
  have hcancel : (t + r) ^ 2 * (1 - 2 * ε / r) ≤ (r - c + ε) ^ 2 := by
    have hcomb := (mul_le_mul_of_nonneg_left h2_bound (sq_nonneg (t + r))).trans h1_sq
    rw [show (t + r) ^ 2 * ((1 - 2 * ε / r) * t ^ 2) =
      t ^ 2 * ((t + r) ^ 2 * (1 - 2 * ε / r)) by ring] at hcomb
    exact le_of_mul_le_mul_left hcomb (sq_pos_of_pos ht)
  have hfactor : 0 < 1 - 2 * ε / r := by
    rw [sub_pos, div_lt_one hrpos]; linarith only [hε_le, hc, hrc]
  have hstrict :=
    mul_lt_mul_of_pos_right (by nlinarith only [ht, hrpos] : r ^ 2 < (t + r) ^ 2) hfactor
  rw [show r ^ 2 * (1 - 2 * ε / r) = r ^ 2 - 2 * r * ε by field_simp] at hstrict
  have hprod_ge : c ^ 2 ≤ 2 * r * (c - 2 * ε) := by
    calc c ^ 2 = (2 * c) * (c / 2) := by ring
      _ ≤ (2 * r) * (c - 2 * ε) := mul_le_mul (by linarith only [hrc])
            (by linarith only [hε_le]) (by linarith only [hc]) (by linarith only [hrpos])
  have hsq_lt : (c - ε) ^ 2 < c ^ 2 := by nlinarith only [hc, hε_pos, hε_le]
  have hid : (r - c + ε) ^ 2 - (r ^ 2 - 2 * r * ε) = (c - ε) ^ 2 - 2 * r * (c - 2 * ε) := by ring
  linarith only [hcancel, hstrict, hprod_ge, hsq_lt, hid]

end ScalarQuadExample

end Papers.arxiv_2410_03050
