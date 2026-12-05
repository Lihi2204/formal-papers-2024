module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Locke, Dmitry E. Pelinovsky, "On
   smooth and peaked traveling waves in a local model for shallow water waves",
   arXiv:2406.06722, https://arxiv.org/abs/2406.06722. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06722.PhasePortrait
public import PaperLib.Analysis.ODE.Sturm

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Analysis.ODE.Gronwall

/-!
# Periodic Sturm–Liouville Quadratic Form, Oscillation Count, and Schur-Complement Inertia

Formalizes the periodic Sturm–Liouville spectral framework underlying Lemmas 5 and 6
(`lem-stab-1`, `lem-stab-2`, lines 630–776) of Spencer Locke and Dmitry E. Pelinovsky, *On smooth
and peaked traveling waves in a local model for shallow water waves* (`arXiv:2406.06722`).

## Main declarations
- `Papers.arxiv_2406_06722.slBilinearForm`, `Papers.arxiv_2406_06722.slQuadForm`,
  `Papers.arxiv_2406_06722.slBilinearForm_symm`,
  `Papers.arxiv_2406_06722.slBilinearForm_eq_integral_op`,
  `Papers.arxiv_2406_06722.slQuadForm_garding_lower`,
  `Papers.arxiv_2406_06722.slQuadForm_garding_upper`: periodic Sturm–Liouville bilinear and
  quadratic forms on $[-\pi, \pi]$, integration by parts, and Gårding coercivity bounds.
- `Papers.arxiv_2406_06722.evenPart`, `Papers.arxiv_2406_06722.oddPart`,
  `Papers.arxiv_2406_06722.l2Inner_evenPart_oddPart`,
  `Papers.arxiv_2406_06722.slBilinearForm_evenPart_oddPart`,
  `Papers.arxiv_2406_06722.slQuadForm_eq_evenPart_add_oddPart`: even–odd parity decomposition
  and orthogonality for symmetric coefficients $p, q$.
- `Papers.arxiv_2406_06722.picone_odd_sector`,
  `Papers.arxiv_2406_06722.odd_sector_spectral_gap`: Picone identity, kernel rigidity, and
  coercive spectral gap on the odd subspace orthogonal to $\phi_0$.
- `Papers.arxiv_2406_06722.even_sector_zero_not_eigenvalue`,
  `Papers.arxiv_2406_06722.even_sector_two_negative_eigenvalues_and_gap`: Prüfer phase count
  giving trivial even kernel, two negative even eigenvalues $\mu_0 < \mu_1 < 0$, and coercivity
  on $\{e_0, e_1\}^\perp$.
- `Papers.arxiv_2406_06722.sylvester_inertia_pos_det_neg_trace`,
  `Papers.arxiv_2406_06722.sylvester_inertia_zero_det_neg_trace`,
  `Papers.arxiv_2406_06722.sylvester_inertia_neg_det`: Sylvester $2 \times 2$ Schur-complement
  inertia trichotomy for two linear constraints on a form with Morse index $2$.

## Source correspondence
- `ToyModelBabenkoFin.tex` (`arXiv:2406.06722`):
  - `lin-operator` (line 637), `lem-stab-1` (line 651): `slBilinearForm`, `slQuadForm`,
    `picone_odd_sector`, `odd_sector_spectral_gap`, `even_sector_zero_not_eigenvalue`,
    `even_sector_two_negative_eigenvalues_and_gap`.
  - `function-space` (line 642), `lem-stab-2` (line 718), lines 768–775:
    `sylvester_inertia_pos_det_neg_trace`, `sylvester_inertia_zero_det_neg_trace`,
    `sylvester_inertia_neg_det`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2406_06722

open Set Filter MeasureTheory intervalIntegral
open scoped Topology

private lemma cont_int {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable f volume a b := hf.intervalIntegrable a b

private lemma contOn_int {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab

private lemma deriv_add_fun {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (x : ℝ) : deriv (fun t ↦ f t + g t) x = deriv f x + deriv g x :=
  ((hf x).hasDerivAt.add (hg x).hasDerivAt).deriv

private lemma deriv_sub_fun {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (x : ℝ) : deriv (fun t ↦ f t - g t) x = deriv f x - deriv g x :=
  ((hf x).hasDerivAt.sub (hg x).hasDerivAt).deriv

private lemma deriv_const_mul_fun {f : ℝ → ℝ} (hf : Differentiable ℝ f) (c x : ℝ) :
    deriv (fun t ↦ c * f t) x = c * deriv f x :=
  ((hf x).hasDerivAt.const_mul c).deriv

private lemma int_add {f g : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hab : a ≤ b) :
    ∫ x in a..b, (f x + g x) = (∫ x in a..b, f x) + (∫ x in a..b, g x) :=
  intervalIntegral.integral_add (contOn_int hab hf) (contOn_int hab hg)

private lemma int_sub {f g : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hab : a ≤ b) :
    ∫ x in a..b, (f x - g x) = (∫ x in a..b, f x) - (∫ x in a..b, g x) :=
  intervalIntegral.integral_sub (contOn_int hab hf) (contOn_int hab hg)

private lemma int_const_mul (c : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    ∫ x in a..b, c * f x = c * ∫ x in a..b, f x :=
  intervalIntegral.integral_const_mul c f

/-! ### Periodic Sturm–Liouville Bilinear Form, Integration by Parts, and Gårding Bounds -/

/-- Periodic Sturm–Liouville symmetric bilinear form
$\mathcal{B}_{p,q}(u, v) = \int_{-\pi}^{\pi} (p(x) u'(x) v'(x) + q(x) u(x) v(x))\,dx$. -/
@[expose] noncomputable def slBilinearForm (p q u v : ℝ → ℝ) : ℝ :=
  ∫ x in (-Real.pi)..Real.pi, (p x * deriv u x * deriv v x + q x * u x * v x)

/-- Definitional unfolding of `slBilinearForm`. -/
theorem slBilinearForm_def (p q u v : ℝ → ℝ) :
    slBilinearForm p q u v =
      ∫ x in (-Real.pi)..Real.pi, (p x * deriv u x * deriv v x + q x * u x * v x) := rfl

/-- Periodic Sturm–Liouville quadratic form $\mathcal{Q}_{p,q}(u) = \mathcal{B}_{p,q}(u, u)$. -/
@[expose] noncomputable def slQuadForm (p q u : ℝ → ℝ) : ℝ := slBilinearForm p q u u

/-- Definitional unfolding of `slQuadForm`. -/
theorem slQuadForm_def (p q u : ℝ → ℝ) : slQuadForm p q u = slBilinearForm p q u u := rfl

/-- Integral representation $\mathcal{Q}_{p,q}(u) = \int_{-\pi}^{\pi} (p u'^2 + q u^2)\,dx$. -/
theorem slQuadForm_eq_integral (p q u : ℝ → ℝ) :
    slQuadForm p q u = ∫ x in (-Real.pi)..Real.pi, (p x * deriv u x ^ 2 + q x * u x ^ 2) :=
  integral_congr fun _ _ ↦ by ring

/-- Symmetry of `slBilinearForm`. -/
theorem slBilinearForm_symm (p q u v : ℝ → ℝ) :
    slBilinearForm p q u v = slBilinearForm p q v u :=
  integral_congr fun _ _ ↦ by ring

/-- Half-period Sturm–Liouville bilinear form on $[0, \pi]$. -/
@[expose] noncomputable def halfBilinear (p q u v : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..Real.pi, (p x * deriv u x * deriv v x + q x * u x * v x)

private lemma slOn_add_left {p q u₁ u₂ v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hp : Continuous p) (hq : Continuous q)
    (hu₁ : ContDiff ℝ 1 u₁) (hu₂ : ContDiff ℝ 1 u₂) (hv : ContDiff ℝ 1 v) :
    ∫ x in a..b, (p x * deriv (fun t ↦ u₁ t + u₂ t) x * deriv v x + q x * (u₁ x + u₂ x) * v x) =
      (∫ x in a..b, (p x * deriv u₁ x * deriv v x + q x * u₁ x * v x)) +
        (∫ x in a..b, (p x * deriv u₂ x * deriv v x + q x * u₂ x * v x)) := by
  rw [← int_add (f := fun x ↦ p x * deriv u₁ x * deriv v x + q x * u₁ x * v x)
      (g := fun x ↦ p x * deriv u₂ x * deriv v x + q x * u₂ x * v x)
    (((hp.mul (hu₁.continuous_deriv le_rfl)).mul (hv.continuous_deriv le_rfl)).add
      ((hq.mul hu₁.continuous).mul hv.continuous)).continuousOn
    (((hp.mul (hu₂.continuous_deriv le_rfl)).mul (hv.continuous_deriv le_rfl)).add
      ((hq.mul hu₂.continuous).mul hv.continuous)).continuousOn hab]
  refine integral_congr fun x _ ↦ ?_
  rw [deriv_add_fun (hu₁.differentiable one_ne_zero) (hu₂.differentiable one_ne_zero) x]; ring

private lemma slOn_smul_left {p q u v : ℝ → ℝ} (a b : ℝ) (hu : ContDiff ℝ 1 u) (c : ℝ) :
    ∫ x in a..b, (p x * deriv (fun t ↦ c * u t) x * deriv v x + q x * (c * u x) * v x) =
      c * ∫ x in a..b, (p x * deriv u x * deriv v x + q x * u x * v x) := by
  rw [← int_const_mul]; refine integral_congr fun x _ ↦ ?_
  rw [deriv_const_mul_fun (hu.differentiable one_ne_zero) c x]; ring

/-- Left additivity of `slBilinearForm` for $C^1$ functions. -/
theorem slBilinearForm_add_left {p q u₁ u₂ v : ℝ → ℝ}
    (hp : Continuous p) (hq : Continuous q)
    (hu₁ : ContDiff ℝ 1 u₁) (hu₂ : ContDiff ℝ 1 u₂) (hv : ContDiff ℝ 1 v) :
    slBilinearForm p q (fun x ↦ u₁ x + u₂ x) v =
      slBilinearForm p q u₁ v + slBilinearForm p q u₂ v :=
  slOn_add_left (by linarith [Real.pi_pos]) hp hq hu₁ hu₂ hv

/-- Right additivity of `slBilinearForm` for $C^1$ functions. -/
theorem slBilinearForm_add_right {p q u v₁ v₂ : ℝ → ℝ}
    (hp : Continuous p) (hq : Continuous q)
    (hu : ContDiff ℝ 1 u) (hv₁ : ContDiff ℝ 1 v₁) (hv₂ : ContDiff ℝ 1 v₂) :
    slBilinearForm p q u (fun x ↦ v₁ x + v₂ x) =
      slBilinearForm p q u v₁ + slBilinearForm p q u v₂ := by
  rw [slBilinearForm_symm, slBilinearForm_add_left hp hq hv₁ hv₂ hu,
    slBilinearForm_symm p q v₁ u, slBilinearForm_symm p q v₂ u]

/-- Left scalar homogeneity of `slBilinearForm` for $C^1$ functions. -/
theorem slBilinearForm_smul_left {p q u v : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (c : ℝ) :
    slBilinearForm p q (fun x ↦ c * u x) v = c * slBilinearForm p q u v :=
  slOn_smul_left (-Real.pi) Real.pi hu c

/-- Right scalar homogeneity of `slBilinearForm` for $C^1$ functions. -/
theorem slBilinearForm_smul_right {p q u v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) (c : ℝ) :
    slBilinearForm p q u (fun x ↦ c * v x) = c * slBilinearForm p q u v := by
  rw [slBilinearForm_symm, slBilinearForm_smul_left hv c, slBilinearForm_symm]

/-- Quadratic expansion $\mathcal{Q}_{p,q}(u + v) = \mathcal{Q}_{p,q}(u) +
2\mathcal{B}_{p,q}(u, v) + \mathcal{Q}_{p,q}(v)$ for $C^1$ functions. -/
theorem slQuadForm_add {p q u v : ℝ → ℝ}
    (hp : Continuous p) (hq : Continuous q) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    slQuadForm p q (fun x ↦ u x + v x) =
      slQuadForm p q u + 2 * slBilinearForm p q u v + slQuadForm p q v := by
  rw [slQuadForm_def, slBilinearForm_add_left hp hq hu hv (hu.add hv),
    slBilinearForm_add_right hp hq hu hu hv, slBilinearForm_add_right hp hq hv hu hv,
    slBilinearForm_symm p q v u, slQuadForm_def, slQuadForm_def]; ring

/-- Quadratic scaling $\mathcal{Q}_{p,q}(c u) = c^2 \mathcal{Q}_{p,q}(u)$ for $C^1$ functions. -/
theorem slQuadForm_smul {p q u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (c : ℝ) :
    slQuadForm p q (fun x ↦ c * u x) = c ^ 2 * slQuadForm p q u := by
  rw [slQuadForm_def, slBilinearForm_smul_left hu c,
    slBilinearForm_smul_right hu c, slQuadForm_def]; ring

private lemma periodic_deriv_of_periodic {u : ℝ → ℝ} {T : ℝ}
    (hu_per : Function.Periodic u T) (x : ℝ) : deriv u (x + T) = deriv u x := by
  rw [← deriv_comp_add_const u T x, show (fun t ↦ u (t + T)) = u from funext hu_per]

private lemma ibp_sl_interval {p q u v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hp : ContDiff ℝ 1 p) (hq : Continuous q) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v)
    (hbd : p b * deriv u b * v b - p a * deriv u a * v a = 0) :
    ∫ x in a..b, (p x * deriv u x * deriv v x + q x * u x * v x) =
      ∫ x in a..b, (-deriv (fun t ↦ p t * deriv u t) x + q x * u x) * v x := by
  have hpu : ContDiff ℝ 1 (fun t ↦ p t * deriv u t) := hp.mul (contDiff_succ_iff_deriv.mp hu).2.2
  have hibp := integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (fun x _ ↦ (hpu.differentiable one_ne_zero x).hasDerivAt)
    (fun x _ ↦ (hv.differentiable one_ne_zero x).hasDerivAt)
    (cont_int (hpu.continuous_deriv le_rfl) a b) (cont_int (hv.continuous_deriv le_rfl) a b)
  rw [int_add (f := fun x ↦ p x * deriv u x * deriv v x) (g := fun x ↦ q x * u x * v x)
      ((hp.continuous.mul (hu.continuous_deriv (by norm_num))).mul
        (hv.continuous_deriv le_rfl)).continuousOn
      ((hq.mul hu.continuous).mul hv.continuous).continuousOn hab, hibp, hbd, zero_sub,
    ← intervalIntegral.integral_neg,
    ← int_add (f := fun x ↦ -(deriv (fun t ↦ p t * deriv u t) x * v x))
      (g := fun x ↦ q x * u x * v x)
      (((hpu.continuous_deriv le_rfl).mul hv.continuous).neg).continuousOn
      ((hq.mul hu.continuous).mul hv.continuous).continuousOn hab]
  exact integral_congr fun _ _ ↦ by ring

/-- Integration by parts for `slBilinearForm` on $2\pi$-periodic functions:
$\mathcal{B}_{p,q}(u, v) = \int_{-\pi}^{\pi} (-(p u')' + q u) v\,dx$. -/
theorem slBilinearForm_eq_integral_op {p q u v : ℝ → ℝ}
    (hp_per : Function.Periodic p (2 * Real.pi))
    (hu_per : Function.Periodic u (2 * Real.pi))
    (hv_per : Function.Periodic v (2 * Real.pi))
    (hp : ContDiff ℝ 1 p) (hq : Continuous q)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v) :
    slBilinearForm p q u v =
      ∫ x in (-Real.pi)..Real.pi, (-deriv (fun t ↦ p t * deriv u t) x + q x * u x) * v x := by
  rw [slBilinearForm_def]; refine ibp_sl_interval (by linarith [Real.pi_pos]) hp hq hu hv ?_
  have hpi : Real.pi = -Real.pi + 2 * Real.pi := by ring
  rw [hpi, hp_per (-Real.pi), periodic_deriv_of_periodic hu_per (-Real.pi), hv_per (-Real.pi)]
  have hpi2 : -(-Real.pi + 2 * Real.pi) = -Real.pi := by ring
  rw [hpi2, sub_self]

/-- Eigenfunction pairing identity: if $-(p u')' + q u = \mu u$, then
$\mathcal{B}_{p,q}(u, v) = \mu \int_{-\pi}^{\pi} u(x) v(x)\,dx$. -/
theorem slBilinearForm_eq_mul_of_eigen {p q u v : ℝ → ℝ} {μ : ℝ}
    (hp_per : Function.Periodic p (2 * Real.pi))
    (hu_per : Function.Periodic u (2 * Real.pi))
    (hv_per : Function.Periodic v (2 * Real.pi))
    (hp : ContDiff ℝ 1 p) (hq : Continuous q)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v)
    (heig : ∀ x, -deriv (fun t ↦ p t * deriv u t) x + q x * u x = μ * u x) :
    slBilinearForm p q u v = μ * ∫ x in (-Real.pi)..Real.pi, u x * v x := by
  rw [slBilinearForm_eq_integral_op hp_per hu_per hv_per hp hq hu hv, ← int_const_mul]
  exact integral_congr fun x _ ↦ by rw [heig x]; ring

/-- Gårding's lower coercivity bound: for $p(x) \ge p_{\min}$ and $|q(x)| \le q_{\max}$,
$p_{\min} \int_{-\pi}^{\pi} (u')^2\,dx - q_{\max} \int_{-\pi}^{\pi} u^2\,dx \le
\mathcal{Q}_{p,q}(u)$. -/
theorem slQuadForm_garding_lower {p q u : ℝ → ℝ} {p_min q_max : ℝ}
    (hp_cont : Continuous p) (hq_cont : Continuous q) (hu : ContDiff ℝ 1 u)
    (hp_low : ∀ x, p_min ≤ p x) (hq_bound : ∀ x, |q x| ≤ q_max) :
    p_min * (∫ x in (-Real.pi)..Real.pi, deriv u x ^ 2) -
        q_max * (∫ x in (-Real.pi)..Real.pi, u x ^ 2) ≤
      slQuadForm p q u := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [slQuadForm_eq_integral, ← int_const_mul, ← int_const_mul,
    ← int_sub (f := fun x ↦ p_min * deriv u x ^ 2) (g := fun x ↦ q_max * u x ^ 2)
      (continuous_const.mul ((hu.continuous_deriv le_rfl).pow 2)).continuousOn
      (continuous_const.mul (hu.continuous.pow 2)).continuousOn hpi]
  refine integral_mono_on hpi
    (contOn_int hpi ((continuous_const.mul ((hu.continuous_deriv le_rfl).pow 2)).sub
      (continuous_const.mul (hu.continuous.pow 2))).continuousOn)
    (contOn_int hpi ((hp_cont.mul ((hu.continuous_deriv le_rfl).pow 2)).add
      (hq_cont.mul (hu.continuous.pow 2))).continuousOn) fun x _ ↦ ?_
  have h1 := mul_le_mul_of_nonneg_right (hp_low x) (sq_nonneg (deriv u x))
  have h2 := mul_le_mul_of_nonneg_right
    (show -q_max ≤ q x by linarith [neg_abs_le (q x), hq_bound x]) (sq_nonneg (u x))
  linarith

/-- Gårding's upper bound: for $p(x) \le p_{\max}$ and $|q(x)| \le q_{\max}$,
$\mathcal{Q}_{p,q}(u) \le p_{\max} \int_{-\pi}^{\pi} (u')^2\,dx +
q_{\max} \int_{-\pi}^{\pi} u^2\,dx$. -/
theorem slQuadForm_garding_upper {p q u : ℝ → ℝ} {p_max q_max : ℝ}
    (hp_cont : Continuous p) (hq_cont : Continuous q) (hu : ContDiff ℝ 1 u)
    (hp_high : ∀ x, p x ≤ p_max) (hq_bound : ∀ x, |q x| ≤ q_max) :
    slQuadForm p q u ≤
      p_max * (∫ x in (-Real.pi)..Real.pi, deriv u x ^ 2) +
        q_max * (∫ x in (-Real.pi)..Real.pi, u x ^ 2) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [slQuadForm_eq_integral, ← int_const_mul, ← int_const_mul,
    ← int_add (f := fun x ↦ p_max * deriv u x ^ 2) (g := fun x ↦ q_max * u x ^ 2)
      (continuous_const.mul ((hu.continuous_deriv le_rfl).pow 2)).continuousOn
      (continuous_const.mul (hu.continuous.pow 2)).continuousOn hpi]
  refine integral_mono_on hpi
    (contOn_int hpi ((hp_cont.mul ((hu.continuous_deriv le_rfl).pow 2)).add
      (hq_cont.mul (hu.continuous.pow 2))).continuousOn)
    (contOn_int hpi ((continuous_const.mul ((hu.continuous_deriv le_rfl).pow 2)).add
      (continuous_const.mul (hu.continuous.pow 2))).continuousOn) fun x _ ↦ ?_
  have h1 := mul_le_mul_of_nonneg_right (hp_high x) (sq_nonneg (deriv u x))
  have h2 := mul_le_mul_of_nonneg_right ((le_abs_self (q x)).trans (hq_bound x)) (sq_nonneg (u x))
  linarith

/-! ### Even–Odd Parity Decomposition and Orthogonality -/

/-- Even part $f_{\mathrm{even}}(x) = \frac{1}{2}(f(x) + f(-x))$. -/
@[expose] noncomputable def evenPart (f : ℝ → ℝ) (x : ℝ) : ℝ := (f x + f (-x)) / 2

/-- Definitional unfolding of `evenPart`. -/
theorem evenPart_def (f : ℝ → ℝ) (x : ℝ) : evenPart f x = (f x + f (-x)) / 2 := rfl

/-- Odd part $f_{\mathrm{odd}}(x) = \frac{1}{2}(f(x) - f(-x))$. -/
@[expose] noncomputable def oddPart (f : ℝ → ℝ) (x : ℝ) : ℝ := (f x - f (-x)) / 2

/-- Definitional unfolding of `oddPart`. -/
theorem oddPart_def (f : ℝ → ℝ) (x : ℝ) : oddPart f x = (f x - f (-x)) / 2 := rfl

/-- Pointwise parity decomposition $f(x) = f_{\mathrm{even}}(x) + f_{\mathrm{odd}}(x)$. -/
theorem evenPart_add_oddPart (f : ℝ → ℝ) (x : ℝ) : evenPart f x + oddPart f x = f x := by
  simp only [evenPart_def, oddPart_def]; ring

/-- Symmetry of `evenPart`: $f_{\mathrm{even}}(-x) = f_{\mathrm{even}}(x)$. -/
theorem evenPart_neg (f : ℝ → ℝ) (x : ℝ) : evenPart f (-x) = evenPart f x := by
  simp only [evenPart_def, neg_neg]; ring

/-- Antisymmetry of `oddPart`: $f_{\mathrm{odd}}(-x) = -f_{\mathrm{odd}}(x)$. -/
theorem oddPart_neg (f : ℝ → ℝ) (x : ℝ) : oddPart f (-x) = -oddPart f x := by
  simp only [oddPart_def, neg_neg]; ring

/-- Periodicity of `evenPart` for a $T$-periodic function. -/
theorem evenPart_periodic {f : ℝ → ℝ} {T : ℝ} (hf : Function.Periodic f T) :
    Function.Periodic (evenPart f) T := fun x ↦ by
  simp only [evenPart_def, neg_add, hf x, show f (-x + -T) = f (-x) by
    simpa [sub_eq_add_neg] using (hf (-x - T)).symm]

/-- Periodicity of `oddPart` for a $T$-periodic function. -/
theorem oddPart_periodic {f : ℝ → ℝ} {T : ℝ} (hf : Function.Periodic f T) :
    Function.Periodic (oddPart f) T := fun x ↦ by
  simp only [oddPart_def, neg_add, hf x, show f (-x + -T) = f (-x) by
    simpa [sub_eq_add_neg] using (hf (-x - T)).symm]

/-- Derivative of `evenPart` equals `oddPart` of the derivative. -/
theorem deriv_evenPart {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x : ℝ) :
    deriv (evenPart f) x = oddPart (deriv f) x := by
  have hneg : HasDerivAt (fun t ↦ f (-t)) (-deriv f (-x)) x :=
    ((hf (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).congr_deriv (by ring)
  have hd : HasDerivAt ((f + fun t ↦ f (-t)) / 2) ((deriv f x + -deriv f (-x)) / 2) x :=
    ((hf x).hasDerivAt.add hneg).div_const 2
  rw [show evenPart f = (f + fun t ↦ f (-t)) / 2 from rfl, hd.deriv, oddPart_def]; ring

/-- Derivative of `oddPart` equals `evenPart` of the derivative. -/
theorem deriv_oddPart {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x : ℝ) :
    deriv (oddPart f) x = evenPart (deriv f) x := by
  have hneg : HasDerivAt (fun t ↦ f (-t)) (-deriv f (-x)) x :=
    ((hf (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).congr_deriv (by ring)
  have hd : HasDerivAt ((f - fun t ↦ f (-t)) / 2) ((deriv f x - -deriv f (-x)) / 2) x :=
    ((hf x).hasDerivAt.sub hneg).div_const 2
  rw [show oddPart f = (f - fun t ↦ f (-t)) / 2 from rfl, hd.deriv, evenPart_def]; ring

/-- Regularity preservation for `evenPart`. -/
theorem evenPart_contDiff {f : ℝ → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (evenPart f) := (hf.add (hf.comp contDiff_neg)).div_const 2

/-- Regularity preservation for `oddPart`. -/
theorem oddPart_contDiff {f : ℝ → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (oddPart f) := (hf.sub (hf.comp contDiff_neg)).div_const 2

/-- Vanishing of the symmetric integral $\int_{-\pi}^{\pi} g(x)\,dx$ for any odd function $g$. -/
theorem integral_neg_pi_pi_eq_zero_of_odd {g : ℝ → ℝ} (hg : ∀ x, g (-x) = -g x) :
    ∫ x in (-Real.pi)..Real.pi, g x = 0 := by
  have h1 : ∫ x in (-Real.pi)..Real.pi, g (-x) = ∫ x in (-Real.pi)..Real.pi, g x := by
    simp [integral_comp_neg g (a := -Real.pi) (b := Real.pi)]
  have h2 : ∫ x in (-Real.pi)..Real.pi, g (-x) = -(∫ x in (-Real.pi)..Real.pi, g x) := by
    simp_rw [hg]; exact intervalIntegral.integral_neg
  linarith

/-- Half-interval reduction $\int_{-\pi}^{\pi} g(x)\,dx = 2 \int_0^{\pi} g(x)\,dx$ for continuous
even functions $g$. -/
theorem integral_neg_pi_pi_eq_two_mul_of_even {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_even : ∀ x, g (-x) = g x) :
    ∫ x in (-Real.pi)..Real.pi, g x = 2 * ∫ x in (0 : ℝ)..Real.pi, g x := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (cont_int hg_cont (-Real.pi) 0) (cont_int hg_cont 0 Real.pi)
  have hneg : ∫ x in (-Real.pi)..0, g x = ∫ x in (0 : ℝ)..Real.pi, g x := by
    have hcomp := integral_comp_neg g (a := -Real.pi) (b := 0)
    simp only [neg_neg, neg_zero] at hcomp; simp_rw [hg_even] at hcomp; exact hcomp
  linarith

/-- $L^2(-\pi, \pi)$ orthogonality of even and odd parts:
$\int_{-\pi}^{\pi} u_{\mathrm{even}}(x) v_{\mathrm{odd}}(x)\,dx = 0$. -/
theorem l2Inner_evenPart_oddPart (u v : ℝ → ℝ) :
    ∫ x in (-Real.pi)..Real.pi, evenPart u x * oddPart v x = 0 :=
  integral_neg_pi_pi_eq_zero_of_odd fun x ↦ by rw [evenPart_neg, oddPart_neg]; ring

/-- $L^2(-\pi, \pi)$ Pythagoras identity
$\int_{-\pi}^{\pi} u^2\,dx = \int_{-\pi}^{\pi} u_{\mathrm{even}}^2\,dx +
\int_{-\pi}^{\pi} u_{\mathrm{odd}}^2\,dx$ for continuous $u$. -/
theorem l2NormSq_eq_evenPart_add_oddPart {u : ℝ → ℝ} (hu : Continuous u) :
    ∫ x in (-Real.pi)..Real.pi, u x ^ 2 =
      (∫ x in (-Real.pi)..Real.pi, evenPart u x ^ 2) +
        (∫ x in (-Real.pi)..Real.pi, oddPart u x ^ 2) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have he : Continuous (evenPart u) := (hu.add (hu.comp continuous_neg)).div_const 2
  have ho : Continuous (oddPart u) := (hu.sub (hu.comp continuous_neg)).div_const 2
  rw [integral_congr (g := fun x ↦
      evenPart u x ^ 2 + 2 * (evenPart u x * oddPart u x) + oddPart u x ^ 2)
      (fun x _ ↦ by
        calc u x ^ 2 = (evenPart u x + oddPart u x) ^ 2 := by rw [evenPart_add_oddPart]
          _ = _ := by ring),
    int_add (f := fun x ↦ evenPart u x ^ 2 + 2 * (evenPart u x * oddPart u x))
      (g := fun x ↦ oddPart u x ^ 2)
      ((he.pow 2).add (continuous_const.mul (he.mul ho))).continuousOn
      (ho.pow 2).continuousOn hpi,
    int_add (f := fun x ↦ evenPart u x ^ 2) (g := fun x ↦ 2 * (evenPart u x * oddPart u x))
      (he.pow 2).continuousOn (continuous_const.mul (he.mul ho)).continuousOn hpi,
    int_const_mul, l2Inner_evenPart_oddPart, mul_zero, add_zero]

/-- Sturm–Liouville orthogonality of even and odd sectors when $p$ and $q$ are even:
$\mathcal{B}_{p,q}(u_{\mathrm{even}}, v_{\mathrm{odd}}) = 0$. -/
theorem slBilinearForm_evenPart_oddPart {p q u v : ℝ → ℝ}
    (hp_even : ∀ x, p (-x) = p x) (hq_even : ∀ x, q (-x) = q x)
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    slBilinearForm p q (evenPart u) (oddPart v) = 0 :=
  integral_neg_pi_pi_eq_zero_of_odd fun x ↦ by
    rw [hp_even, hq_even, deriv_evenPart hu (-x), deriv_oddPart hv (-x),
      deriv_evenPart hu x, deriv_oddPart hv x,
      oddPart_neg, evenPart_neg, evenPart_neg, oddPart_neg]; ring

/-- Sturm–Liouville parity splitting $\mathcal{Q}_{p,q}(u) =
\mathcal{Q}_{p,q}(u_{\mathrm{even}}) + \mathcal{Q}_{p,q}(u_{\mathrm{odd}})$ for even $p, q$. -/
theorem slQuadForm_eq_evenPart_add_oddPart {p q u : ℝ → ℝ}
    (hp_even : ∀ x, p (-x) = p x) (hq_even : ∀ x, q (-x) = q x)
    (hp : Continuous p) (hq : Continuous q) (hu : ContDiff ℝ 1 u) :
    slQuadForm p q u = slQuadForm p q (evenPart u) + slQuadForm p q (oddPart u) := by
  have heq : slQuadForm p q u = slQuadForm p q (fun x ↦ evenPart u x + oddPart u x) := by
    congr 1; ext x; exact (evenPart_add_oddPart u x).symm
  rw [heq, slQuadForm_add hp hq (evenPart_contDiff hu) (oddPart_contDiff hu),
    slBilinearForm_evenPart_oddPart hp_even hq_even (hu.differentiable one_ne_zero)
      (hu.differentiable one_ne_zero)]; ring

/-! ### Shared Picone, Parity Extension, and Spectral Gap Helpers -/

private lemma eq_zero_at_zero_and_pi_of_odd_periodic {w : ℝ → ℝ}
    (hw_per : Function.Periodic w (2 * Real.pi)) (hw_odd : ∀ x, w (-x) = -w x) :
    w 0 = 0 ∧ w Real.pi = 0 := by
  refine ⟨by have h0 := hw_odd 0; simp only [neg_zero] at h0; linarith, ?_⟩
  have h1 := hw_per (-Real.pi); rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at h1
  have h2 := hw_odd Real.pi; linarith

/-- Derivative of an even $2\pi$-periodic differentiable function vanishes at $0$ and $\pi$. -/
lemma deriv_eq_zero_at_zero_and_pi_of_even_periodic {u : ℝ → ℝ}
    (hu_per : Function.Periodic u (2 * Real.pi)) (hu_even : ∀ x, u (-x) = u x)
    (hu_diff : Differentiable ℝ u) :
    deriv u 0 = 0 ∧ deriv u Real.pi = 0 := by
  have hev : evenPart u = u := funext fun x ↦ by simp [evenPart_def, hu_even x]
  have hd_odd : ∀ x, deriv u (-x) = -deriv u x := fun x ↦ by
    have h1 := deriv_evenPart hu_diff x; have h2 := deriv_evenPart hu_diff (-x)
    rw [hev] at h1 h2; rw [h1, h2, oddPart_neg]
  refine ⟨by have h0 := hd_odd 0; simp only [neg_zero] at h0; linarith, ?_⟩
  have hper := periodic_deriv_of_periodic hu_per (-Real.pi)
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hper
  have hneg := hd_odd Real.pi; linarith

/-- Two $2\pi$-periodic functions with the same parity agreeing on $[0, \pi]$ agree on
$\mathbb{R}$. -/
lemma parity_periodic_eq_on_univ_of_eq_on_Icc {u v : ℝ → ℝ} (s : ℝ) (hs : s ^ 2 = 1)
    (hu_per : Function.Periodic u (2 * Real.pi)) (hu_par : ∀ x, u (-x) = s * u x)
    (hv_per : Function.Periodic v (2 * Real.pi)) (hv_par : ∀ x, v (-x) = s * v x)
    (hIcc : ∀ x ∈ Icc 0 Real.pi, u x = v x) (x : ℝ) : u x = v x := by
  obtain ⟨hmem, z, hz⟩ := toIocMod_symm_Ioc Real.pi_pos x
  set y := toIocMod (by positivity : 0 < 2 * Real.pi) (-Real.pi) x
  rw [hz, hu_per.zsmul z y, hv_per.zsmul z y]
  rcases le_total 0 y with hy0 | hy0
  · exact hIcc y ⟨hy0, hmem.2⟩
  · have hxy := hIcc (-y) ⟨by linarith, by linarith [hmem.1]⟩
    calc u y = s ^ 2 * u y := by rw [hs, one_mul]
      _ = s * u (-y) := by rw [hu_par]; ring
      _ = s * v (-y) := by rw [hxy]
      _ = v y := by rw [hv_par, ← mul_assoc, ← sq, hs, one_mul]

/-- Convert a $C^2$ Sturm–Liouville equation $- (p u')' - q u = 0$ into
`ODE.IsSturmLiouvilleSolOn`. -/
lemma isSturmLiouvilleSolOn_of_c2 {p q u : ℝ → ℝ} {S : Set ℝ}
    (hp_pos : ∀ t ∈ S, 0 < p t) (hp : ContDiff ℝ 1 p) (hu : ContDiff ℝ 2 u)
    (heq : ∀ t ∈ S, -deriv (fun s ↦ p s * deriv u s) t - q t * u t = 0) :
    ODE.IsSturmLiouvilleSolOn p q u (fun t ↦ p t * deriv u t) S := by
  rw [ODE.isSturmLiouvilleSolOn_iff]; intro t ht
  have hpu : ContDiff ℝ 1 (fun s ↦ p s * deriv u s) :=
    hp.mul (contDiff_succ_iff_deriv.mp hu).2.2
  refine ⟨hp_pos t ht, ?_, ?_⟩
  · rw [mul_div_cancel_left₀ _ (hp_pos t ht).ne']
    exact (hu.differentiable (by norm_num) t).hasDerivAt.hasDerivWithinAt
  · have hder : deriv (fun s ↦ p s * deriv u s) t = -(q t * u t) := by linarith [heq t ht]
    rw [← hder]; exact (hpu.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt

private noncomputable def endpointQuotient (w φ : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  if x = a ∧ φ a = 0 then deriv w a / deriv φ a
  else if x = b ∧ φ b = 0 then deriv w b / deriv φ b
  else w x / φ x

private lemma endpointQuotient_eq_div_of_mem_Ioo {w φ : ℝ → ℝ} {a b x : ℝ}
    (hx : x ∈ Ioo a b) : endpointQuotient w φ a b x = w x / φ x := by
  simp [endpointQuotient, hx.1.ne', hx.2.ne]

private lemma tendsto_nhdsWithin_Icc_of_Ioo_side {f : ℝ → ℝ} {a b x₀ : ℝ} (hab : a < b)
    (hlim : Tendsto f (𝓝[Ioo a b] x₀) (𝓝 (f x₀)))
    (hside : ∀ x ∈ Icc a b, x ≠ x₀ → |x - x₀| < b - a → x ∈ Ioo a b) :
    Tendsto f (𝓝[Icc a b] x₀) (𝓝 (f x₀)) := by
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢; intro ε hε
  obtain ⟨δ, hδ, hδ_spec⟩ := hlim ε hε
  refine ⟨min δ (b - a), lt_min hδ (sub_pos.mpr hab), fun x hx hdist ↦ ?_⟩
  rcases eq_or_ne x x₀ with rfl | hne
  · simpa using hε
  · exact hδ_spec (hside x hx hne ((Real.dist_eq x x₀ ▸ hdist).trans_le (min_le_right _ _)))
      (hdist.trans_le (min_le_left _ _))

private lemma endpointQuotient_continuousWithinAt_end {w φ : ℝ → ℝ} {a b x₀ : ℝ} (hab : a < b)
    (hw : ContDiff ℝ 1 w) (hφ : ContDiff ℝ 1 φ) (hx₀ : x₀ = a ∨ x₀ = b)
    (hval : endpointQuotient w φ a b x₀ = deriv w x₀ / deriv φ x₀)
    (hdφ : deriv φ x₀ ≠ 0) (hw0 : w x₀ = 0) (hφ0 : φ x₀ = 0)
    (hside : ∀ x ∈ Icc a b, x ≠ x₀ → |x - x₀| < b - a → x ∈ Ioo a b) :
    ContinuousWithinAt (endpointQuotient w φ a b) (Icc a b) x₀ := by
  rw [ContinuousWithinAt]
  have hdiff : Ioo a b \ {x₀} = Ioo a b := by
    ext z; simp only [Set.mem_sdiff, mem_Ioo]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx₀.elim (fun e ↦ e ▸ h.1.ne') (fun e ↦ e ▸ h.2.ne)⟩⟩
  have hsw := hasDerivWithinAt_iff_tendsto_slope.mp
    ((hw.differentiable one_ne_zero x₀).hasDerivAt.hasDerivWithinAt (s := Ioo a b))
  have hsφ := hasDerivWithinAt_iff_tendsto_slope.mp
    ((hφ.differentiable one_ne_zero x₀).hasDerivAt.hasDerivWithinAt (s := Ioo a b))
  rw [hdiff] at hsw hsφ
  refine tendsto_nhdsWithin_Icc_of_Ioo_side hab
    (Tendsto.congr' (f₁ := fun t ↦ slope w x₀ t / slope φ x₀ t)
      (f₂ := endpointQuotient w φ a b)
      (by filter_upwards [self_mem_nhdsWithin] with t ht
          have hne : t - x₀ ≠ 0 :=
            sub_ne_zero.mpr (hx₀.elim (fun e ↦ e ▸ ht.1.ne') (fun e ↦ e ▸ ht.2.ne))
          have h1 : slope w x₀ t / slope φ x₀ t = w t / φ t := by
            simp only [slope_def_field, hw0, hφ0, sub_zero, div_eq_mul_inv, mul_inv, inv_inv]
            calc w t * (t - x₀)⁻¹ * ((φ t)⁻¹ * (t - x₀))
                = w t * (φ t)⁻¹ * ((t - x₀)⁻¹ * (t - x₀)) := by ring
              _ = w t * (φ t)⁻¹ := by rw [inv_mul_cancel₀ hne, mul_one]
          exact h1.trans (endpointQuotient_eq_div_of_mem_Ioo ht).symm)
      (hval.symm ▸ (hsw.div hsφ hdφ)))
    hside

private lemma continuousOn_endpointQuotient {w φ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw : ContDiff ℝ 1 w) (hφ : ContDiff ℝ 1 φ)
    (hφ_ioo : ∀ x ∈ Ioo a b, φ x ≠ 0)
    (hdφa : φ a = 0 → deriv φ a ≠ 0) (hdφb : φ b = 0 → deriv φ b ≠ 0)
    (hwa : φ a = 0 → w a = 0) (hwb : φ b = 0 → w b = 0) :
    ContinuousOn (endpointQuotient w φ a b) (Icc a b) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · by_cases hφa : φ a = 0
    · exact endpointQuotient_continuousWithinAt_end hab hw hφ (Or.inl rfl)
        (by simp [endpointQuotient, hφa]) (hdφa hφa) (hwa hφa) hφa
        fun z hz hne hd ↦ ⟨lt_of_le_of_ne hz.1 hne.symm, by linarith [(abs_lt.mp hd).2]⟩
    · refine ((hw.continuous.continuousAt.div
        hφ.continuous.continuousAt hφa).congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [isOpen_Iio.mem_nhds hab] with t htb; simp [endpointQuotient, hφa, htb.ne]
  · rcases eq_or_lt_of_le hx.2 with hxb_eq | hxb
    · subst hxb_eq
      by_cases hφb : φ x = 0
      · exact endpointQuotient_continuousWithinAt_end hab hw hφ (Or.inr rfl)
          (by simp [endpointQuotient, hab.ne', hφb]) (hdφb hφb) (hwb hφb) hφb
          fun z hz hne hd ↦ ⟨by linarith [(abs_lt.mp hd).1], lt_of_le_of_ne hz.2 hne⟩
      · refine ((hw.continuous.continuousAt.div
          hφ.continuous.continuousAt hφb).congr_of_eventuallyEq ?_).continuousWithinAt
        filter_upwards [isOpen_Ioi.mem_nhds hab] with t hta; simp [endpointQuotient, hφb, hta.ne']
    · refine ((hw.continuous.continuousAt.div hφ.continuous.continuousAt
        (hφ_ioo x ⟨hax, hxb⟩)).congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hax, hxb⟩] with t ht
      exact endpointQuotient_eq_div_of_mem_Ioo ht

private lemma ae_mem_Ioo_of_Ioc {a b : ℝ} : ∀ᵐ x ∂volume.restrict (Ioc a b), x ∈ Ioo a b := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton b))] with x hx hxb
  exact ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩

/-- Picone's identity on a subinterval `[a, b]` where `φ` is nonvanishing on `(a, b)`. -/
lemma picone_subinterval_identity {p q u φ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContDiff ℝ 1 p) (hq : Continuous q) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hu : ContDiff ℝ 1 u) (hφ : ContDiff ℝ 2 φ)
    (hφ_eq : ∀ x ∈ Icc a b, -deriv (fun t ↦ p t * deriv φ t) x + q x * φ x = 0)
    (hφ_ioo : ∀ x ∈ Ioo a b, φ x ≠ 0)
    (hbd_a : φ a = 0 → u a = 0) (hbd_b : φ b = 0 → u b = 0) :
    ∫ x in a..b, (p x * deriv u x ^ 2 + q x * u x ^ 2) =
      (if φ b = 0 then 0 else p b * deriv φ b * u b ^ 2 / φ b) -
        (if φ a = 0 then 0 else p a * deriv φ a * u a ^ 2 / φ a) +
        ∫ x in a..b, p x * φ x ^ 2 * deriv (fun t ↦ u t / φ t) x ^ 2 := by
  have hsol := isSturmLiouvilleSolOn_of_c2 (q := fun t ↦ -q t) hp_pos hp hφ
    (fun x hx ↦ by linarith [hφ_eq x hx])
  have hφ_ne : ∃ t ∈ Icc a b, φ t ≠ 0 :=
    ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, hφ_ioo _ ⟨by linarith, by linarith⟩⟩
  let ψ := endpointQuotient u φ a b
  have hψ_cont : ContinuousOn ψ (Icc a b) :=
    continuousOn_endpointQuotient hab hu (hφ.of_le (by norm_num)) hφ_ioo
      (fun h ↦ right_ne_zero_of_mul (ODE.quasiDeriv_ne_zero_of_eq_zero
        (u₁ := fun t ↦ p t * deriv φ t) hp.continuous.continuousOn hq.neg.continuousOn
        hsol hφ_ne (left_mem_Icc.2 hab.le) h))
      (fun h ↦ right_ne_zero_of_mul (ODE.quasiDeriv_ne_zero_of_eq_zero
        (u₁ := fun t ↦ p t * deriv φ t) hp.continuous.continuousOn hq.neg.continuousOn
        hsol hφ_ne (right_mem_Icc.2 hab.le) h))
      hbd_a hbd_b
  let B : ℝ → ℝ := fun x ↦ p x * deriv φ x * u x * ψ x
  have hB_cont : ContinuousOn B (Icc a b) :=
    (((hp.continuous.continuousOn.mul (hφ.continuous_deriv (by norm_num)).continuousOn).mul
      hu.continuous.continuousOn).mul hψ_cont)
  have hBa : B a = if φ a = 0 then 0 else p a * deriv φ a * u a ^ 2 / φ a := by
    by_cases hφa : φ a = 0
    · simp [B, hφa, hbd_a hφa]
    · simp only [B, ψ, endpointQuotient, hφa, hab.ne, true_and, false_and, ↓reduceIte,
        div_eq_mul_inv]; ring
  have hBb : B b = if φ b = 0 then 0 else p b * deriv φ b * u b ^ 2 / φ b := by
    by_cases hφb : φ b = 0
    · simp [B, hφb, hbd_b hφb]
    · simp only [B, ψ, endpointQuotient, hφb, hab.ne', true_and, false_and, ↓reduceIte,
        div_eq_mul_inv]; ring
  have hpφ : ContDiff ℝ 1 (fun t ↦ p t * deriv φ t) :=
    hp.mul (contDiff_succ_iff_deriv.mp hφ).2.2
  have hB_deriv : ∀ x ∈ Ioo a b,
      HasDerivAt B ((p x * deriv u x ^ 2 + q x * u x ^ 2) -
        p x * (deriv u x - ψ x * deriv φ x) ^ 2) x := fun x hx ↦ by
    have hφx : φ x ≠ 0 := hφ_ioo x hx
    have h1 : HasDerivAt (fun t ↦ p t * deriv φ t) (q x * φ x) x := by
      have hd := (hpφ.differentiable one_ne_zero x).hasDerivAt
      have heq0 := hφ_eq x (Ioo_subset_Icc_self hx)
      have : deriv (fun t ↦ p t * deriv φ t) x = q x * φ x := by linarith
      rwa [this] at hd
    have h2 : HasDerivAt (fun t ↦ u t ^ 2 / φ t)
        ((2 * u x * deriv u x * φ x - u x ^ 2 * deriv φ x) / φ x ^ 2) x :=
      (((hu.differentiable one_ne_zero x).hasDerivAt.pow 2).congr_deriv (by simp)).div
        (hφ.differentiable (by norm_num) x).hasDerivAt hφx
    refine ((h1.mul h2).congr_deriv ?_).congr_of_eventuallyEq ?_
    · dsimp [ψ]; rw [endpointQuotient_eq_div_of_mem_Ioo hx]; field_simp [hφx]; ring
    · filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      dsimp [B, ψ]; rw [endpointQuotient_eq_div_of_mem_Ioo ht]; ring
  have hg1_cont : ContinuousOn (fun x ↦ p x * deriv u x ^ 2 + q x * u x ^ 2) (Icc a b) :=
    ((hp.continuous.mul ((hu.continuous_deriv le_rfl).pow 2)).add
      (hq.mul (hu.continuous.pow 2))).continuousOn
  have hg2_cont : ContinuousOn (fun x ↦ p x * (deriv u x - ψ x * deriv φ x) ^ 2) (Icc a b) :=
    hp.continuous.continuousOn.mul
      (((hu.continuous_deriv le_rfl).continuousOn.sub
        (hψ_cont.mul (hφ.continuous_deriv (by norm_num)).continuousOn)).pow 2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hB_cont hB_deriv
    (contOn_int hab.le (hg1_cont.sub hg2_cont))
  rw [int_sub hg1_cont hg2_cont hab.le, hBa, hBb] at hftc
  have hcongr_rhs : ∫ x in a..b, p x * (deriv u x - ψ x * deriv φ x) ^ 2 =
      ∫ x in a..b, p x * φ x ^ 2 * deriv (fun t ↦ u t / φ t) x ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hab.le]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with x hxb hx_ioc
    have hx : x ∈ Ioo a b := ⟨hx_ioc.1, lt_of_le_of_ne hx_ioc.2 hxb⟩
    have hφx : φ x ≠ 0 := hφ_ioo x hx
    have hq_deriv : deriv (fun t ↦ u t / φ t) x =
        (deriv u x * φ x - u x * deriv φ x) / φ x ^ 2 :=
      ((hu.differentiable one_ne_zero x).hasDerivAt.div
        (hφ.differentiable (by norm_num) x).hasDerivAt hφx).deriv
    dsimp [ψ]; rw [endpointQuotient_eq_div_of_mem_Ioo hx, hq_deriv]; field_simp [hφx]
  linarith

/-- Discriminant inequality `b ^ 2 ≤ a * c` from a nonnegative real quadratic polynomial. -/
lemma cauchy_schwarz_of_quad_nonneg {a b c : ℝ} (hc : 0 ≤ c)
    (hquad : ∀ t : ℝ, 0 ≤ a - 2 * t * b + t ^ 2 * c) : b ^ 2 ≤ a * c := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · by_contra hne; push Not at hne; rw [mul_zero] at hne
    have hb : b ≠ 0 := sq_pos_iff.mp hne
    have hq := hquad ((a + 1) / (2 * b))
    rw [mul_zero, add_zero, show 2 * ((a + 1) / (2 * b)) * b = a + 1 by field_simp [hb]] at hq
    linarith
  · have h1 : 0 ≤ (a * c - b ^ 2) / c :=
      (hquad (b / c)).trans_eq (by field_simp [hc_pos.ne']; ring)
    linarith [((div_nonneg_iff.mp h1).resolve_right (fun h ↦ by linarith [h.2])).1]

private lemma integral_mul_sq_le_L2_sq {a b : ℝ} {f₁ f₂ : ℝ → ℝ} (hab : a ≤ b)
    (hf₁ : ContinuousOn f₁ (Icc a b)) (hf₂ : ContinuousOn f₂ (Icc a b)) :
    (∫ t in a..b, f₁ t * f₂ t) ^ 2 ≤
      (∫ t in a..b, f₁ t ^ 2) * (∫ t in a..b, f₂ t ^ 2) :=
  cauchy_schwarz_of_quad_nonneg (intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _)
    fun t ↦ by
      have hexp : ∫ s in a..b, (f₁ s - t * f₂ s) ^ 2 =
          (∫ s in a..b, f₁ s ^ 2) - 2 * t * (∫ s in a..b, f₁ s * f₂ s) +
            t ^ 2 * (∫ s in a..b, f₂ s ^ 2) := by
        have h1 : ContinuousOn (fun s ↦ f₁ s ^ 2) (Icc a b) := hf₁.pow 2
        have h2 : ContinuousOn (fun s ↦ 2 * t * (f₁ s * f₂ s)) (Icc a b) :=
          continuousOn_const.mul (hf₁.mul hf₂)
        have h3 : ContinuousOn (fun s ↦ t ^ 2 * f₂ s ^ 2) (Icc a b) :=
          continuousOn_const.mul (hf₂.pow 2)
        have heq : ∀ s, (f₁ s - t * f₂ s) ^ 2 =
            (f₁ s ^ 2 - 2 * t * (f₁ s * f₂ s)) + t ^ 2 * f₂ s ^ 2 := fun _ ↦ by ring
        simp_rw [heq]
        rw [intervalIntegral.integral_add (f := fun s ↦ f₁ s ^ 2 - 2 * t * (f₁ s * f₂ s))
            (g := fun s ↦ t ^ 2 * f₂ s ^ 2) ((h1.sub h2).intervalIntegrable_of_Icc hab)
            (h3.intervalIntegrable_of_Icc hab),
          intervalIntegral.integral_sub (f := fun s ↦ f₁ s ^ 2)
            (g := fun s ↦ 2 * t * (f₁ s * f₂ s)) (h1.intervalIntegrable_of_Icc hab)
            (h2.intervalIntegrable_of_Icc hab),
          int_const_mul, int_const_mul]
      rw [← hexp]; exact intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _

private lemma eq_zero_on_Icc_of_integral_eq_zero {a b : ℝ} {g : ℝ → ℝ} (hab : a < b)
    (hg_cont : ContinuousOn g (Icc a b)) (hg_nn : ∀ x ∈ Icc a b, 0 ≤ g x)
    (h0 : ∫ x in a..b, g x = 0) : ∀ x ∈ Icc a b, g x = 0 := fun x hx ↦ by
  by_contra hne
  have hpos := intervalIntegral.integral_pos hab hg_cont
    (fun y hy ↦ hg_nn y (Ioc_subset_Icc_self hy))
    ⟨x, hx, lt_of_le_of_ne (hg_nn x hx) (Ne.symm hne)⟩
  linarith

/-- Global existence of a `C²` solution to the inhomogeneous Sturm–Liouville IVP. -/
lemma ivp_inhom_sl_exists {p q f : ℝ → ℝ}
    (hp : ContDiff ℝ 1 p) (hq : Continuous q) (hf : Continuous f) (hp_pos : ∀ t, 0 < p t)
    (u₀ v₀ : ℝ) :
    ∃ y : ℝ → ℝ, ContDiff ℝ 2 y ∧ y 0 = u₀ ∧ p 0 * deriv y 0 = v₀ ∧
      ∀ x, -deriv (fun t ↦ p t * deriv y t) x + q x * y x = f x := by
  let M : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun t ↦
    ((p t)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (q t • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hM : Continuous M := continuous_clm_apply.mpr fun v ↦ by
    dsimp [M]; exact ((hp.continuous.inv₀ fun t ↦ (hp_pos t).ne').mul continuous_const).prodMk
      (hq.mul continuous_const)
  let W : ℝ → ℝ × ℝ := fun t ↦
    TauCeti.dysonSeriesLeft M t ((u₀, v₀) + ∫ s in (0 : ℝ)..t, TauCeti.dysonSeries (-M) s (0, -f s))
  have hW := TauCeti.hasDerivAt_dysonSeriesLeft_apply_add_integral hM
    (f := fun s ↦ ((0 : ℝ), -f s)) (continuous_const.prodMk hf.neg) (u₀, v₀)
  let y : ℝ → ℝ := fun t ↦ (W t).1; let z : ℝ → ℝ := fun t ↦ (W t).2
  have hy_der : ∀ t, HasDerivAt y (z t / p t) t := fun t ↦
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hW t)).congr_deriv
      (by change (M t (W t) + (0, -f t)).1 = (W t).2 / p t; simp [M, div_eq_inv_mul])
  have hz_der : ∀ t, HasDerivAt z (q t * y t - f t) t := fun t ↦
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hW t)).congr_deriv
      (by change (M t (W t) + (0, -f t)).2 = q t * (W t).1 - f t; simp [M]; ring)
  have hz_c1 : ContDiff ℝ 1 z := contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hz_der t).differentiableAt,
    by rw [show deriv z = fun t ↦ q t * y t - f t from funext fun t ↦ (hz_der t).deriv]
       exact (hq.mul (continuous_iff_continuousAt.mpr fun t ↦ (hy_der t).continuousAt)).sub hf⟩
  have hy_der_eq : deriv y = fun t ↦ z t / p t := funext fun t ↦ (hy_der t).deriv
  have hW0 : W 0 = (u₀, v₀) := by simp [W]
  have hy_c2 : ContDiff ℝ 2 y := by
    change ContDiff ℝ ((1 : ℕ) + 1) y
    exact contDiff_succ_iff_deriv.mpr ⟨fun t ↦ (hy_der t).differentiableAt, by simp,
      by rw [hy_der_eq]; exact hz_c1.div hp fun t ↦ (hp_pos t).ne'⟩
  refine ⟨y, hy_c2, congrArg Prod.fst hW0, ?_, fun x ↦ ?_⟩
  · rw [hy_der_eq, mul_div_cancel₀ _ (hp_pos 0).ne']; exact congrArg Prod.snd hW0
  · have hpz : (fun t ↦ p t * deriv y t) = z :=
      funext fun t ↦ by rw [hy_der_eq, mul_div_cancel₀ _ (hp_pos t).ne']
    rw [hpz, (hz_der x).deriv]; ring

/-- Symmetry of `halfBilinear`. -/
lemma halfBilinear_symm (p q u v : ℝ → ℝ) :
    halfBilinear p q u v = halfBilinear p q v u := integral_congr fun _ _ ↦ by ring

/-- Left additivity of `halfBilinear`. -/
lemma halfBilinear_add_left {p q u₁ u₂ v : ℝ → ℝ}
    (hp : Continuous p) (hq : Continuous q)
    (hu₁ : ContDiff ℝ 1 u₁) (hu₂ : ContDiff ℝ 1 u₂) (hv : ContDiff ℝ 1 v) :
    halfBilinear p q (fun x ↦ u₁ x + u₂ x) v = halfBilinear p q u₁ v + halfBilinear p q u₂ v :=
  slOn_add_left Real.pi_pos.le hp hq hu₁ hu₂ hv

/-- Right additivity of `halfBilinear`. -/
lemma halfBilinear_add_right {p q u v₁ v₂ : ℝ → ℝ}
    (hp : Continuous p) (hq : Continuous q)
    (hu : ContDiff ℝ 1 u) (hv₁ : ContDiff ℝ 1 v₁) (hv₂ : ContDiff ℝ 1 v₂) :
    halfBilinear p q u (fun x ↦ v₁ x + v₂ x) = halfBilinear p q u v₁ + halfBilinear p q u v₂ := by
  rw [halfBilinear_symm, halfBilinear_add_left hp hq hv₁ hv₂ hu,
    halfBilinear_symm p q v₁ u, halfBilinear_symm p q v₂ u]

/-- Left scalar multiplication of `halfBilinear`. -/
lemma halfBilinear_smul_left {p q u v : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (c : ℝ) :
    halfBilinear p q (fun x ↦ c * u x) v = c * halfBilinear p q u v := slOn_smul_left 0 Real.pi hu c

/-- Right scalar multiplication of `halfBilinear`. -/
lemma halfBilinear_smul_right {p q u v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) (c : ℝ) :
    halfBilinear p q u (fun x ↦ c * v x) = c * halfBilinear p q u v := by
  rw [halfBilinear_symm, halfBilinear_smul_left hv c, halfBilinear_symm]

private lemma halfBilinear_sub_smul_self {p q u v : ℝ → ℝ}
    (hp : Continuous p) (hq : Continuous q) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (t : ℝ) :
    halfBilinear p q (fun x ↦ u x - t * v x) (fun x ↦ u x - t * v x) =
      halfBilinear p q u u - 2 * t * halfBilinear p q u v + t ^ 2 * halfBilinear p q v v := by
  have hsub : ∀ a b c : ℝ → ℝ, ContDiff ℝ 1 a → ContDiff ℝ 1 b → ContDiff ℝ 1 c →
      halfBilinear p q (fun x ↦ a x - b x) c = halfBilinear p q a c - halfBilinear p q b c :=
    fun a b c ha hb hc ↦ by
      rw [show (fun x ↦ a x - b x) = fun x ↦ a x + (-1 : ℝ) * b x from funext fun _ ↦ by ring,
        halfBilinear_add_left hp hq ha (contDiff_const.mul hb) hc, halfBilinear_smul_left hb (-1)]
      ring
  have htv : ContDiff ℝ 1 (fun x ↦ t * v x) := contDiff_const.mul hv
  have h1 := hsub u (fun x ↦ t * v x) (fun x ↦ u x - t * v x) hu htv (hu.sub htv)
  have h2 := hsub u (fun x ↦ t * v x) u hu htv hu
  have h3 := hsub u (fun x ↦ t * v x) (fun x ↦ t * v x) hu htv htv
  rw [h1, halfBilinear_symm p q u (fun x ↦ u x - t * v x), h2,
    halfBilinear_symm p q (fun x ↦ t * v x) (fun x ↦ u x - t * v x), h3,
    halfBilinear_smul_left hv t, halfBilinear_smul_right hv t, halfBilinear_symm p q v u,
    halfBilinear_smul_left hv t, halfBilinear_smul_right hv t]; ring

/-- Eigenfunction evaluation of `halfBilinear` on $[0, \pi]$. -/
lemma halfBilinear_eq_mul_of_eigen {p q a b : ℝ → ℝ} {lam : ℝ}
    (hp : ContDiff ℝ 1 p) (hq : Continuous q) (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 1 b)
    (hbd : p Real.pi * deriv a Real.pi * b Real.pi - p 0 * deriv a 0 * b 0 = 0)
    (heig : ∀ x, -deriv (fun t ↦ p t * deriv a t) x + q x * a x = lam * a x) :
    halfBilinear p q a b = lam * ∫ x in (0 : ℝ)..Real.pi, a x * b x := by
  rw [halfBilinear, ibp_sl_interval Real.pi_pos.le hp hq ha hb hbd, ← int_const_mul]
  exact integral_congr fun x _ ↦ by rw [heig x]; ring

/-- For definite-parity functions and even coefficients, `slQuadForm` equals
$2 \cdot \mathrm{halfBilinear}$. -/
lemma slQuadForm_eq_two_mul_halfBilinear_of_parity {p q w : ℝ → ℝ} {s : ℝ}
    (hp_even : ∀ x, p (-x) = p x) (hq_even : ∀ x, q (-x) = q x)
    (hp : Continuous p) (hq : Continuous q) (hw : ContDiff ℝ 1 w)
    (hw_par : ∀ x, w (-x) = s * w x) (hs : s ^ 2 = 1) :
    slQuadForm p q w = 2 * halfBilinear p q w w := by
  have hdw_par : ∀ x, deriv w (-x) = -s * deriv w x := fun x ↦ by
    have h1 : deriv (fun t ↦ w (-t)) x = deriv w (-x) * -1 :=
      ((hw.differentiable one_ne_zero (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).deriv
    have h2 : deriv (fun t ↦ w (-t)) x = s * deriv w x := by
      rw [show (fun t ↦ w (-t)) = fun t ↦ s * w t from funext hw_par]
      exact deriv_const_mul_fun (hw.differentiable one_ne_zero) s x
    linarith
  rw [slQuadForm_eq_integral, halfBilinear, integral_congr (g := fun x ↦
    p x * deriv w x ^ 2 + q x * w x ^ 2) (fun _ _ ↦ by ring)]
  refine (integral_neg_pi_pi_eq_two_mul_of_even (g := fun x ↦ p x * deriv w x ^ 2 + q x * w x ^ 2)
    ((hp.mul ((hw.continuous_deriv le_rfl).pow 2)).add (hq.mul (hw.continuous.pow 2)))
    fun x ↦ by
      simp only [hp_even, hq_even, hw_par, hdw_par]
      calc p x * (-s * deriv w x) ^ 2 + q x * (s * w x) ^ 2
          = s ^ 2 * (p x * deriv w x ^ 2 + q x * w x ^ 2) := by ring
        _ = p x * deriv w x ^ 2 + q x * w x ^ 2 := by rw [hs, one_mul]).trans ?_
  exact congrArg (2 * ·) (integral_congr fun _ _ ↦ by ring)

/-- Upgrade a half-interval $L^2$ coercivity bound to a full-period $H^1$ coercivity bound. -/
lemma spectral_gap_from_half {p q w : ℝ → ℝ} {p_min q_max C s : ℝ}
    (hp : Continuous p) (hq : Continuous q) (hw : ContDiff ℝ 1 w)
    (hp_min : 0 < p_min) (hp_low : ∀ x, p_min ≤ p x) (hq_bound : ∀ x, |q x| ≤ q_max)
    (hC_pos : 0 < C) (hw_par : ∀ x, w (-x) = s * w x) (hs : s ^ 2 = 1)
    (hhalf_eq : slQuadForm p q w = 2 * halfBilinear p q w w)
    (hC_bound : ∫ x in (0 : ℝ)..Real.pi, w x ^ 2 ≤ C * halfBilinear p q w w) :
    (1 / (C + (1 + q_max * C) / p_min)) *
        ∫ x in (-Real.pi)..Real.pi, (w x ^ 2 + deriv w x ^ 2) ≤
      slQuadForm p q w := by
  have hq_nn : 0 ≤ q_max := (abs_nonneg (q 0)).trans (hq_bound 0)
  have hw_full : ∫ x in (-Real.pi)..Real.pi, w x ^ 2 ≤ C * slQuadForm p q w := by
    have h2 := integral_neg_pi_pi_eq_two_mul_of_even (g := fun x ↦ w x ^ 2) (hw.continuous.pow 2)
      fun x ↦ by
        calc w (-x) ^ 2 = (s * w x) ^ 2 := by rw [hw_par x]
          _ = s ^ 2 * w x ^ 2 := by ring
          _ = w x ^ 2 := by rw [hs, one_mul]
    calc ∫ x in (-Real.pi)..Real.pi, w x ^ 2 = 2 * ∫ x in (0 : ℝ)..Real.pi, w x ^ 2 := h2
      _ ≤ 2 * (C * halfBilinear p q w w) := by linarith
      _ = C * slQuadForm p q w := by rw [hhalf_eq]; ring
  have hgard := slQuadForm_garding_lower hp hq hw hp_low hq_bound
  have hdw_full : ∫ x in (-Real.pi)..Real.pi, deriv w x ^ 2 ≤
      ((1 + q_max * C) / p_min) * slQuadForm p q w := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp_min]; nlinarith
  have hsum : ∫ x in (-Real.pi)..Real.pi, (w x ^ 2 + deriv w x ^ 2) ≤
      (C + (1 + q_max * C) / p_min) * slQuadForm p q w := by
    rw [int_add (f := fun x ↦ w x ^ 2) (g := fun x ↦ deriv w x ^ 2)
      (hw.continuous.pow 2).continuousOn
      ((hw.continuous_deriv le_rfl).pow 2).continuousOn (by linarith [Real.pi_pos])]
    linarith
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]; linarith

/-- Compactness / Arzelà–Ascoli $L^2$ coercivity bound on the orthogonal complement of two
eigenfunctions. -/
lemma l2_bound_of_quad_nonneg_on_orth {p q e₀ e₁ : ℝ → ℝ} {p_min q_max μ₀ μ₁ : ℝ}
    (hp : ContDiff ℝ 1 p) (hq : Continuous q)
    (hp_min : 0 < p_min) (hp_low : ∀ x, p_min ≤ p x) (hq_bound : ∀ x, |q x| ≤ q_max)
    (BC : (ℝ → ℝ) → Prop)
    (hBC_smul : ∀ c u, BC u → BC (fun x ↦ c * u x))
    (hBC_sub : ∀ u v, BC u → BC v → BC (fun x ↦ u x - v x))
    (hBC_ibp : ∀ u v, ContDiff ℝ 2 u → ContDiff ℝ 1 v → BC u → BC v →
      p Real.pi * deriv u Real.pi * v Real.pi - p 0 * deriv u 0 * v 0 = 0)
    (he₀_c2 : ContDiff ℝ 2 e₀) (he₁_c2 : ContDiff ℝ 2 e₁)
    (he₀_BC : BC e₀) (he₁_BC : BC e₁)
    (he₀_eig : ∀ x, -deriv (fun t ↦ p t * deriv e₀ t) x + q x * e₀ x = μ₀ * e₀ x)
    (he₁_eig : ∀ x, -deriv (fun t ↦ p t * deriv e₁ t) x + q x * e₁ x = μ₁ * e₁ x)
    (he_orth : ∫ x in (0 : ℝ)..Real.pi, e₀ x * e₁ x = 0)
    (hpos_semi : ∀ u : ℝ → ℝ, ContDiff ℝ 1 u → BC u →
      (∫ x in (0 : ℝ)..Real.pi, u x * e₀ x = 0) →
      (∫ x in (0 : ℝ)..Real.pi, u x * e₁ x = 0) →
      0 ≤ halfBilinear p q u u)
    (hsolve : ∀ f : ℝ → ℝ, Continuous f →
      (∫ x in (0 : ℝ)..Real.pi, f x * e₀ x = 0) →
      (∫ x in (0 : ℝ)..Real.pi, f x * e₁ x = 0) →
      ∃ v : ℝ → ℝ, ContDiff ℝ 2 v ∧ BC v ∧
        ∀ x, -deriv (fun t ↦ p t * deriv v t) x + q x * v x = f x) :
    ∃ C > 0, ∀ w : ℝ → ℝ, ContDiff ℝ 1 w → BC w →
      (∫ x in (0 : ℝ)..Real.pi, w x * e₀ x = 0) →
      (∫ x in (0 : ℝ)..Real.pi, w x * e₁ x = 0) →
      ∫ x in (0 : ℝ)..Real.pi, w x ^ 2 ≤ C * halfBilinear p q w w := by
  have hq_nn : 0 ≤ q_max := (abs_nonneg (q 0)).trans (hq_bound 0)
  by_contra hno; push Not at hno
  choose w hw_c1 hw_BC hw_o0 hw_o1 hw_lt using fun n : ℕ ↦ hno (n + 1 : ℝ) (by positivity)
  have hI_pos : ∀ n, 0 < ∫ x in (0 : ℝ)..Real.pi, w n x ^ 2 := fun n ↦ by
    rcases eq_or_lt_of_le (intervalIntegral.integral_nonneg Real.pi_pos.le
        fun x _ ↦ sq_nonneg (w n x)) with h0 | hpos
    · exfalso
      have hw0 := eq_zero_on_Icc_of_integral_eq_zero Real.pi_pos
        ((hw_c1 n).continuous.pow 2).continuousOn (fun _ _ ↦ sq_nonneg _) h0.symm
      have hq0 : halfBilinear p q (w n) (w n) = 0 := by
        rw [halfBilinear, intervalIntegral.integral_of_le Real.pi_pos.le]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ae_mem_Ioo_of_Ioc (a := 0) (b := Real.pi)] with x hx
        have hwx := sq_eq_zero_iff.mp (hw0 x (Ioo_subset_Icc_self hx))
        have hev : w n =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := Filter.eventuallyEq_of_mem
          (isOpen_Ioo.mem_nhds hx) fun t ht ↦ sq_eq_zero_iff.mp (hw0 t (Ioo_subset_Icc_self ht))
        simp [hwx, hev.deriv_eq]
      have := hw_lt n; rw [← h0, hq0, mul_zero] at this; exact lt_irrefl 0 this
    · exact hpos
  let u : ℕ → ℝ → ℝ := fun n x ↦ (Real.sqrt (∫ t in (0 : ℝ)..Real.pi, w n t ^ 2))⁻¹ * w n x
  have hu_c1 : ∀ n, ContDiff ℝ 1 (u n) := fun n ↦ contDiff_const.mul (hw_c1 n)
  have hu_BC : ∀ n, BC (u n) := fun n ↦ hBC_smul _ _ (hw_BC n)
  have hu_o0 : ∀ n, ∫ x in (0 : ℝ)..Real.pi, u n x * e₀ x = 0 := fun n ↦ by
    rw [show (fun x ↦ u n x * e₀ x) = fun x ↦
      (Real.sqrt (∫ t in (0 : ℝ)..Real.pi, w n t ^ 2))⁻¹ * (w n x * e₀ x) from
      funext fun _ ↦ by dsimp [u]; ring, int_const_mul, hw_o0 n, mul_zero]
  have hu_o1 : ∀ n, ∫ x in (0 : ℝ)..Real.pi, u n x * e₁ x = 0 := fun n ↦ by
    rw [show (fun x ↦ u n x * e₁ x) = fun x ↦
      (Real.sqrt (∫ t in (0 : ℝ)..Real.pi, w n t ^ 2))⁻¹ * (w n x * e₁ x) from
      funext fun _ ↦ by dsimp [u]; ring, int_const_mul, hw_o1 n, mul_zero]
  have hu_norm : ∀ n, ∫ x in (0 : ℝ)..Real.pi, u n x ^ 2 = 1 := fun n ↦ by
    set I := ∫ t in (0 : ℝ)..Real.pi, w n t ^ 2
    rw [show (fun x ↦ u n x ^ 2) = fun x ↦ I⁻¹ * w n x ^ 2 from funext fun _ ↦ by
      dsimp [u]; rw [mul_pow, inv_pow, Real.sq_sqrt (hI_pos n).le],
      int_const_mul, inv_mul_cancel₀ (hI_pos n).ne']
  have hu_quad : ∀ n, halfBilinear p q (u n) (u n) < 1 / (n + 1 : ℝ) := fun n ↦ by
    rw [halfBilinear_smul_left (hw_c1 n), halfBilinear_smul_right (hw_c1 n), ← mul_assoc,
      ← sq, inv_pow, Real.sq_sqrt (hI_pos n).le, inv_mul_lt_iff₀ (hI_pos n), mul_comm,
      show (1 / (n + 1 : ℝ)) * (∫ x in (0 : ℝ)..Real.pi, w n x ^ 2) =
        (∫ x in (0 : ℝ)..Real.pi, w n x ^ 2) / (n + 1 : ℝ) by ring, lt_div_iff₀ (by positivity)]
    linarith [hw_lt n]
  set M := (1 + q_max) / p_min
  have hM_nn : 0 ≤ M := by positivity
  have hdu_bound : ∀ n, ∫ x in (0 : ℝ)..Real.pi, deriv (u n) x ^ 2 ≤ M := fun n ↦ by
    have hle1 : halfBilinear p q (u n) (u n) ≤ 1 :=
      (hu_quad n).le.trans
        (div_le_one (by positivity) |>.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    have hmono := intervalIntegral.integral_mono_on Real.pi_pos.le
      (f := fun x ↦ p_min * deriv (u n) x ^ 2 - q_max * u n x ^ 2)
      (g := fun x ↦ p x * deriv (u n) x ^ 2 + q x * u n x ^ 2)
      (cont_int ((((hu_c1 n).continuous_deriv le_rfl).pow 2).const_mul p_min |>.sub
        (((hu_c1 n).continuous.pow 2).const_mul q_max)) 0 Real.pi)
      (cont_int ((hp.continuous.mul (((hu_c1 n).continuous_deriv le_rfl).pow 2)).add
        (hq.mul ((hu_c1 n).continuous.pow 2))) 0 Real.pi) fun x _ ↦ by
      have ha := mul_le_mul_of_nonneg_right (hp_low x) (sq_nonneg (deriv (u n) x))
      have hb := mul_le_mul_of_nonneg_right
        (show -q_max ≤ q x by have := neg_abs_le (q x); linarith [hq_bound x]) (sq_nonneg (u n x))
      linarith
    rw [int_sub (f := fun x ↦ p_min * deriv (u n) x ^ 2) (g := fun x ↦ q_max * u n x ^ 2)
        (continuous_const.mul (((hu_c1 n).continuous_deriv le_rfl).pow 2)).continuousOn
        (continuous_const.mul ((hu_c1 n).continuous.pow 2)).continuousOn Real.pi_pos.le,
      int_const_mul, int_const_mul, hu_norm n] at hmono
    have hq_eq : ∫ x in (0 : ℝ)..Real.pi, (p x * deriv (u n) x ^ 2 + q x * u n x ^ 2) =
        halfBilinear p q (u n) (u n) := integral_congr fun _ _ ↦ by ring
    rw [le_div_iff₀ hp_min]; linarith
  have hholder : ∀ n x y, x ∈ Icc (0 : ℝ) Real.pi → y ∈ Icc (0 : ℝ) Real.pi →
      |u n y - u n x| ≤ Real.sqrt M * Real.sqrt |y - x| := fun n x y hx hy ↦ by
    wlog hxy : x ≤ y generalizing x y
    · rw [abs_sub_comm (u n y) (u n x), abs_sub_comm y x]
      exact this y x hy hx (le_of_not_ge hxy)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
      (hu_c1 n).continuous.continuousOn
      (fun t _ ↦ ((hu_c1 n).differentiable one_ne_zero t).hasDerivAt)
      (cont_int ((hu_c1 n).continuous_deriv le_rfl) x y)
    have hcs := integral_mul_sq_le_L2_sq (f₁ := fun _ ↦ (1 : ℝ)) hxy continuousOn_const
      ((hu_c1 n).continuous_deriv le_rfl).continuousOn
    have hcs1 : (u n y - u n x) ^ 2 ≤ (y - x) * ∫ t in x..y, deriv (u n) t ^ 2 := by
      simpa [hftc] using hcs
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    have hsub : ∫ t in x..y, deriv (u n) t ^ 2 ≤ M := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (cont_int (((hu_c1 n).continuous_deriv le_rfl).pow 2) 0 x)
        (cont_int (((hu_c1 n).continuous_deriv le_rfl).pow 2) x y)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (cont_int (((hu_c1 n).continuous_deriv le_rfl).pow 2) 0 y)
        (cont_int (((hu_c1 n).continuous_deriv le_rfl).pow 2) y Real.pi)
      simp only [Pi.pow_apply] at h1 h2
      have hp1 : 0 ≤ ∫ t in (0 : ℝ)..x, deriv (u n) t ^ 2 :=
        intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ sq_nonneg _
      have hp2 : 0 ≤ ∫ t in y..Real.pi, deriv (u n) t ^ 2 :=
        intervalIntegral.integral_nonneg hy.2 fun _ _ ↦ sq_nonneg _
      linarith [hdu_bound n]
    have hsq : |u n y - u n x| ^ 2 ≤ (Real.sqrt M * Real.sqrt (y - x)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hM_nn, Real.sq_sqrt (sub_nonneg.mpr hxy), sq_abs]
      exact hcs1.trans
        ((mul_le_mul_of_nonneg_left hsub (sub_nonneg.mpr hxy)).trans_eq (mul_comm _ _))
    have hprod_nn : 0 ≤ Real.sqrt M * Real.sqrt (y - x) := by positivity
    nlinarith [abs_nonneg (u n y - u n x)]
  set B_unif := 1 + Real.sqrt M * Real.sqrt Real.pi
  have hunif_bound : ∀ n, ∀ x ∈ Icc (0 : ℝ) Real.pi, |u n x| ≤ B_unif := fun n x hx ↦ by
    have hex0 : ∃ x₀ ∈ Icc (0 : ℝ) Real.pi, |u n x₀| ≤ 1 := by
      by_contra hall; push Not at hall
      have h1 := intervalIntegral.integral_mono_on Real.pi_pos.le
        (cont_int (f := fun _ ↦ (1 : ℝ)) continuous_const 0 Real.pi)
        (cont_int (f := fun t ↦ u n t ^ 2) ((hu_c1 n).continuous.pow 2) 0 Real.pi) fun t ht ↦ by
          have := hall t ht; change (1 : ℝ) ≤ u n t ^ 2; rw [← sq_abs]
          nlinarith [abs_nonneg (u n t)]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h1
      linarith [Real.two_le_pi, hu_norm n]
    obtain ⟨x₀, hx₀, _⟩ := hex0
    have habs_le : |x - x₀| ≤ Real.pi :=
      abs_le.mpr ⟨by linarith [hx.1, hx₀.2], by linarith [hx.2, hx₀.1]⟩
    have := abs_sub_abs_le_abs_sub (u n x) (u n x₀)
    have := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt habs_le) (Real.sqrt_nonneg M)
    dsimp [B_unif]; linarith [hholder n x₀ x hx₀ hx]
  let f_seq : ℕ → BoundedContinuousFunction (Icc (0 : ℝ) Real.pi) ℝ := fun n ↦
    ⟨⟨fun x ↦ u n x.1, (hu_c1 n).continuous.comp continuous_subtype_val⟩,
      ⟨2 * B_unif, fun x y ↦ by
        rw [Real.dist_eq]; calc |u n x.1 - u n y.1| ≤ |u n x.1| + |u n y.1| := abs_sub _ _
          _ ≤ 2 * B_unif := by linarith [hunif_bound n x.1 x.2, hunif_bound n y.1 y.2]⟩⟩
  have hcomp : IsCompact (closure (range f_seq)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Icc (-B_unif) B_unif) isCompact_Icc
      (range f_seq) (by rintro _ x ⟨n, rfl⟩; exact abs_le.mp (hunif_bound n x.1 x.2)) ?_
    intro x; rw [Metric.nhds_basis_ball.equicontinuousAt_iff Metric.uniformity_basis_dist]
    intro ε hε
    refine ⟨(ε / (Real.sqrt M + 1)) ^ 2, by positivity, ?_⟩
    rintro y hy ⟨f, hf⟩
    obtain ⟨n, hn⟩ := hf
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hy
    have hdist : dist (f x) (f y) < ε := by
      rw [← hn, Real.dist_eq]
      calc |u n x.1 - u n y.1| = |u n y.1 - u n x.1| := abs_sub_comm _ _
        _ ≤ Real.sqrt M * Real.sqrt |y.1 - x.1| := hholder n x.1 y.1 x.2 y.2
        _ ≤ Real.sqrt M * (ε / (Real.sqrt M + 1)) := mul_le_mul_of_nonneg_left
            (by rw [← Real.sqrt_sq (by positivity : 0 ≤ ε / (Real.sqrt M + 1))]
                exact Real.sqrt_le_sqrt hy.le) (Real.sqrt_nonneg M)
        _ < (Real.sqrt M + 1) * (ε / (Real.sqrt M + 1)) :=
            mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = ε := mul_div_cancel₀ _ (by positivity)
    exact hdist
  obtain ⟨w_lim, _, φ, hφ_mono, hφ_lim⟩ := hcomp.isSeqCompact fun n ↦ subset_closure ⟨n, rfl⟩
  let w_star : ℝ → ℝ := fun x ↦ w_lim ⟨max 0 (min Real.pi x),
    ⟨le_max_left _ _, max_le Real.pi_pos.le (min_le_left _ _)⟩⟩
  have hw_star_cont : Continuous w_star :=
    w_lim.continuous.comp ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk
      fun x ↦ ⟨le_max_left _ _, max_le Real.pi_pos.le (min_le_left _ _)⟩)
  have hw_star_eq : ∀ x (hx : x ∈ Icc (0 : ℝ) Real.pi), w_star x = w_lim ⟨x, hx⟩ := fun x hx ↦ by
    dsimp [w_star]
    exact congrArg w_lim (Subtype.ext (by simp [min_eq_right hx.2, max_eq_right hx.1]))
  have hdiff_sq_lim : Tendsto (fun n ↦ ∫ x in (0 : ℝ)..Real.pi, (u (φ n) x - w_star x) ^ 2)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hφ_lim ⊢; intro ε hε
    obtain ⟨N, hN⟩ := hφ_lim (Real.sqrt (ε / Real.pi)) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ ↦ sq_nonneg _)]
    have hpt := intervalIntegral.integral_mono_on Real.pi_pos.le
      (cont_int (f := fun x ↦ (u (φ n) x - w_star x) ^ 2)
        (((hu_c1 (φ n)).continuous.sub hw_star_cont).pow 2) 0 Real.pi)
      (cont_int (f := fun _ ↦ dist (f_seq (φ n)) w_lim ^ 2) continuous_const 0 Real.pi)
      fun x hx ↦ by
        rw [hw_star_eq x hx, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (BoundedContinuousFunction.dist_coe_le_dist (f := f_seq (φ n)) (g := w_lim) ⟨x, hx⟩) 2
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hpt
    have hsq : dist (f_seq (φ n)) w_lim ^ 2 < ε / Real.pi := by
      have h1 : dist (f_seq (φ n)) w_lim < Real.sqrt (ε / Real.pi) := hN n hn
      have h2 := pow_lt_pow_left₀ h1 dist_nonneg two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at h2
    calc ∫ x in (0 : ℝ)..Real.pi, (u (φ n) x - w_star x) ^ 2
        ≤ Real.pi * dist (f_seq (φ n)) w_lim ^ 2 := hpt
      _ < Real.pi * (ε / Real.pi) := mul_lt_mul_of_pos_left hsq Real.pi_pos
      _ = ε := mul_div_cancel₀ _ Real.pi_pos.ne'
  have hunif_tendsto : ∀ g : ℝ → ℝ, Continuous g →
      Tendsto (fun n ↦ ∫ x in (0 : ℝ)..Real.pi, u (φ n) x * g x) atTop
        (𝓝 (∫ x in (0 : ℝ)..Real.pi, w_star x * g x)) := fun g hg ↦ by
    set G2 := ∫ x in (0 : ℝ)..Real.pi, g x ^ 2
    have hG2_nn : 0 ≤ G2 := intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ ↦ sq_nonneg _
    rw [Metric.tendsto_atTop] at hdiff_sq_lim ⊢; intro ε hε
    obtain ⟨N, hN⟩ := hdiff_sq_lim (ε ^ 2 / (G2 + 1)) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, ← int_sub (f := fun x ↦ u (φ n) x * g x) (g := fun x ↦ w_star x * g x)
      ((hu_c1 (φ n)).continuous.mul hg).continuousOn
      (hw_star_cont.mul hg).continuousOn Real.pi_pos.le]
    have hcs := integral_mul_sq_le_L2_sq Real.pi_pos.le
      ((hu_c1 (φ n)).continuous.sub hw_star_cont).continuousOn hg.continuousOn
    rw [integral_congr (g := fun x ↦ u (φ n) x * g x - w_star x * g x)
      (fun _ _ ↦ by dsimp only [Pi.sub_apply]; ring)] at hcs
    have hd := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ ↦ sq_nonneg _)] at hd
    have hsq : |∫ x in (0 : ℝ)..Real.pi, (u (φ n) x * g x - w_star x * g x)| ^ 2 < ε ^ 2 := by
      rw [sq_abs]; calc (∫ x in (0 : ℝ)..Real.pi, (u (φ n) x * g x - w_star x * g x)) ^ 2
          ≤ (∫ x in (0 : ℝ)..Real.pi, (u (φ n) x - w_star x) ^ 2) * G2 := hcs
        _ ≤ (∫ x in (0 : ℝ)..Real.pi, (u (φ n) x - w_star x) ^ 2) * (G2 + 1) :=
            mul_le_mul_of_nonneg_left (by linarith)
              (intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ ↦ sq_nonneg _)
        _ < (ε ^ 2 / (G2 + 1)) * (G2 + 1) := mul_lt_mul_of_pos_right hd (by positivity)
        _ = ε ^ 2 := div_mul_cancel₀ _ (by positivity)
    nlinarith [abs_nonneg (∫ x in (0 : ℝ)..Real.pi, (u (φ n) x * g x - w_star x * g x))]
  have hw_star_o0 : ∫ x in (0 : ℝ)..Real.pi, w_star x * e₀ x = 0 :=
    tendsto_nhds_unique (hunif_tendsto e₀ he₀_c2.continuous)
      (by simp_rw [hu_o0]; exact tendsto_const_nhds)
  have hw_star_o1 : ∫ x in (0 : ℝ)..Real.pi, w_star x * e₁ x = 0 :=
    tendsto_nhds_unique (hunif_tendsto e₁ he₁_c2.continuous)
      (by simp_rw [hu_o1]; exact tendsto_const_nhds)
  have hw_star_norm : ∫ x in (0 : ℝ)..Real.pi, w_star x ^ 2 = 1 := by
    have h3 : Tendsto (fun n ↦ ∫ x in (0 : ℝ)..Real.pi, u (φ n) x ^ 2) atTop
        (𝓝 (2 * (∫ x in (0 : ℝ)..Real.pi, w_star x * w_star x) + 0 -
          ∫ x in (0 : ℝ)..Real.pi, w_star x ^ 2)) := by
      refine (((hunif_tendsto w_star hw_star_cont).const_mul 2 |>.add
        hdiff_sq_lim).sub_const _).congr
        fun n ↦ ?_
      have hexp : ∫ x in (0 : ℝ)..Real.pi, (u (φ n) x - w_star x) ^ 2 =
          (∫ x in (0 : ℝ)..Real.pi, u (φ n) x ^ 2) -
            2 * (∫ x in (0 : ℝ)..Real.pi, u (φ n) x * w_star x) +
            ∫ x in (0 : ℝ)..Real.pi, w_star x ^ 2 := by
        rw [integral_congr (g := fun x ↦ u (φ n) x ^ 2 - 2 * (u (φ n) x * w_star x) + w_star x ^ 2)
          (fun _ _ ↦ by ring),
          int_add (f := fun x ↦ u (φ n) x ^ 2 - 2 * (u (φ n) x * w_star x))
            (g := fun x ↦ w_star x ^ 2)
            (((hu_c1 (φ n)).continuous.pow 2).sub
              (continuous_const.mul ((hu_c1 (φ n)).continuous.mul hw_star_cont))).continuousOn
            (hw_star_cont.pow 2).continuousOn Real.pi_pos.le,
          int_sub (f := fun x ↦ u (φ n) x ^ 2) (g := fun x ↦ 2 * (u (φ n) x * w_star x))
            ((hu_c1 (φ n)).continuous.pow 2).continuousOn
            (continuous_const.mul ((hu_c1 (φ n)).continuous.mul hw_star_cont)).continuousOn
            Real.pi_pos.le, int_const_mul]
      linarith
    have heq1 := tendsto_nhds_unique h3 (by simp_rw [hu_norm]; exact tendsto_const_nhds)
    rw [integral_congr (g := fun x ↦ w_star x ^ 2) fun _ _ ↦ by ring] at heq1; linarith
  obtain ⟨v, hv_c2, hv_BC, hv_eq⟩ := hsolve w_star hw_star_cont hw_star_o0 hw_star_o1
  set D₀ := ∫ t in (0 : ℝ)..Real.pi, e₀ t ^ 2; set D₁ := ∫ t in (0 : ℝ)..Real.pi, e₁ t ^ 2
  set c₀ := if D₀ = 0 then 0 else (∫ t in (0 : ℝ)..Real.pi, v t * e₀ t) / D₀
  set c₁ := if D₁ = 0 then 0 else (∫ t in (0 : ℝ)..Real.pi, v t * e₁ t) / D₁
  let v_perp : ℝ → ℝ := fun x ↦ v x - c₀ * e₀ x - c₁ * e₁ x
  have hv_perp_c2 : ContDiff ℝ 2 v_perp :=
    (hv_c2.sub (contDiff_const.mul he₀_c2)).sub (contDiff_const.mul he₁_c2)
  have hv_perp_BC : BC v_perp :=
    hBC_sub _ _ (hBC_sub _ _ hv_BC (hBC_smul c₀ e₀ he₀_BC)) (hBC_smul c₁ e₁ he₁_BC)
  have horth_proj : ∀ (f : ℝ → ℝ) (hf : Continuous f) (D c : ℝ),
      D = ∫ t in (0 : ℝ)..Real.pi, f t ^ 2 →
      c = (if D = 0 then 0 else (∫ t in (0 : ℝ)..Real.pi, v t * f t) / D) →
      ∫ x in (0 : ℝ)..Real.pi, (v x - c * f x) * f x = 0 := fun f hf D c hD hc ↦ by
    rw [integral_congr (g := fun x ↦ v x * f x - c * f x ^ 2) (fun _ _ ↦ by ring),
      int_sub (f := fun x ↦ v x * f x) (g := fun x ↦ c * f x ^ 2)
        (hv_c2.continuous.mul hf).continuousOn
        (continuous_const.mul (hf.pow 2)).continuousOn Real.pi_pos.le, int_const_mul]
    by_cases hD0 : D = 0
    · have hf0 := eq_zero_on_Icc_of_integral_eq_zero Real.pi_pos
        (hf.pow 2).continuousOn (fun _ _ ↦ sq_nonneg _) (hD ▸ hD0)
      have hv0 : ∫ x in (0 : ℝ)..Real.pi, v x * f x = 0 := by
        rw [intervalIntegral.integral_of_le Real.pi_pos.le]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ae_mem_Ioo_of_Ioc (a := 0) (b := Real.pi)] with x hx
        simp [sq_eq_zero_iff.mp (hf0 x (Ioo_subset_Icc_self hx))]
      simp [hc, hD0, hv0]
    · rw [hc, ite_eq_right_iff.mpr fun h ↦ absurd h hD0, hD, div_mul_cancel₀ _ (hD ▸ hD0), sub_self]
  have hv_perp_o0 : ∫ x in (0 : ℝ)..Real.pi, v_perp x * e₀ x = 0 := by
    rw [integral_congr (g := fun x ↦ (v x - c₀ * e₀ x) * e₀ x - c₁ * (e₁ x * e₀ x))
        (fun _ _ ↦ by dsimp [v_perp]; ring),
      int_sub (f := fun x ↦ (v x - c₀ * e₀ x) * e₀ x) (g := fun x ↦ c₁ * (e₁ x * e₀ x))
        ((hv_c2.continuous.sub (continuous_const.mul he₀_c2.continuous)).mul
          he₀_c2.continuous).continuousOn
        (continuous_const.mul (he₁_c2.continuous.mul he₀_c2.continuous)).continuousOn
        Real.pi_pos.le,
      int_const_mul, show ∫ x in (0 : ℝ)..Real.pi, e₁ x * e₀ x = 0 by
        rw [integral_congr fun _ _ ↦ mul_comm _ _]; exact he_orth,
      horth_proj e₀ he₀_c2.continuous D₀ c₀ rfl rfl]; ring
  have hv_perp_o1 : ∫ x in (0 : ℝ)..Real.pi, v_perp x * e₁ x = 0 := by
    rw [integral_congr (g := fun x ↦ (v x - c₁ * e₁ x) * e₁ x - c₀ * (e₀ x * e₁ x))
        (fun _ _ ↦ by dsimp [v_perp]; ring),
      int_sub (f := fun x ↦ (v x - c₁ * e₁ x) * e₁ x) (g := fun x ↦ c₀ * (e₀ x * e₁ x))
        ((hv_c2.continuous.sub (continuous_const.mul he₁_c2.continuous)).mul
          he₁_c2.continuous).continuousOn
        (continuous_const.mul (he₀_c2.continuous.mul he₁_c2.continuous)).continuousOn
        Real.pi_pos.le,
      int_const_mul, he_orth, horth_proj e₁ he₁_c2.continuous D₁ c₁ rfl rfl]; ring
  let Lv : ℝ → ℝ := fun x ↦ -deriv (fun t ↦ p t * deriv v_perp t) x + q x * v_perp x
  have hLv_eq : ∀ x, Lv x = w_star x - c₀ * μ₀ * e₀ x - c₁ * μ₁ * e₁ x := fun x ↦ by
    have hder : (fun t ↦ p t * deriv v_perp t) = fun t ↦
        p t * deriv v t - c₀ * (p t * deriv e₀ t) - c₁ * (p t * deriv e₁ t) := funext fun t ↦ by
      have hd : deriv v_perp t = deriv v t - c₀ * deriv e₀ t - c₁ * deriv e₁ t :=
        (((hv_c2.differentiable (by norm_num) t).hasDerivAt.sub
          ((he₀_c2.differentiable (by norm_num) t).hasDerivAt.const_mul c₀)).sub
          ((he₁_c2.differentiable (by norm_num) t).hasDerivAt.const_mul c₁)).deriv
      dsimp [v_perp]; rw [hd]; ring
    have hpv : ContDiff ℝ 1 (fun t ↦ p t * deriv v t) :=
      hp.mul (contDiff_succ_iff_deriv.mp hv_c2).2.2
    have hpe0 : ContDiff ℝ 1 (fun t ↦ p t * deriv e₀ t) :=
      hp.mul (contDiff_succ_iff_deriv.mp he₀_c2).2.2
    have hpe1 : ContDiff ℝ 1 (fun t ↦ p t * deriv e₁ t) :=
      hp.mul (contDiff_succ_iff_deriv.mp he₁_c2).2.2
    have hd2 : deriv (fun t ↦ p t * deriv v_perp t) x =
        deriv (fun t ↦ p t * deriv v t) x - c₀ * deriv (fun t ↦ p t * deriv e₀ t) x -
          c₁ * deriv (fun t ↦ p t * deriv e₁ t) x := by
      have hd_at : HasDerivAt (fun t ↦ p t * deriv v t - c₀ * (p t * deriv e₀ t) -
          c₁ * (p t * deriv e₁ t)) (deriv (fun t ↦ p t * deriv v t) x -
            c₀ * deriv (fun t ↦ p t * deriv e₀ t) x -
            c₁ * deriv (fun t ↦ p t * deriv e₁ t) x) x :=
        ((hpv.differentiable one_ne_zero x).hasDerivAt.sub
          ((hpe0.differentiable one_ne_zero x).hasDerivAt.const_mul c₀)).sub
          ((hpe1.differentiable one_ne_zero x).hasDerivAt.const_mul c₁)
      rw [hder, hd_at.deriv]
    dsimp [Lv, v_perp]; rw [hd2]
    linear_combination hv_eq x - c₀ * he₀_eig x - c₁ * he₁_eig x
  have hLv_cont : Continuous Lv := by
    rw [show Lv = fun x ↦ w_star x - c₀ * μ₀ * e₀ x - c₁ * μ₁ * e₁ x from funext hLv_eq]
    exact (hw_star_cont.sub (continuous_const.mul he₀_c2.continuous)).sub
      (continuous_const.mul he₁_c2.continuous)
  have hB_cs : ∀ n, (∫ x in (0 : ℝ)..Real.pi, u (φ n) x * Lv x) ^ 2 ≤
      (1 / (φ n + 1 : ℝ)) * halfBilinear p q v_perp v_perp := fun n ↦ by
    set Buv := halfBilinear p q (u (φ n)) v_perp
    set Qu := halfBilinear p q (u (φ n)) (u (φ n))
    set Qv := halfBilinear p q v_perp v_perp
    have hBuv_eq : Buv = ∫ x in (0 : ℝ)..Real.pi, u (φ n) x * Lv x := by
      dsimp [Buv]; rw [halfBilinear_symm, halfBilinear, ibp_sl_interval Real.pi_pos.le hp hq
        hv_perp_c2 (hu_c1 (φ n))
        (hBC_ibp v_perp (u (φ n)) hv_perp_c2 (hu_c1 (φ n)) hv_perp_BC (hu_BC (φ n)))]
      exact integral_congr fun _ _ ↦ by dsimp [Lv]; ring
    have hQv_nn : 0 ≤ Qv := hpos_semi v_perp (hv_perp_c2.of_le (by norm_num)) hv_perp_BC
      hv_perp_o0 hv_perp_o1
    have hcs_disc : Buv ^ 2 ≤ Qu * Qv := cauchy_schwarz_of_quad_nonneg hQv_nn fun t ↦ by
      have hv1 : ContDiff ℝ 1 v_perp := hv_perp_c2.of_le (by norm_num)
      have hp_comb := hpos_semi (fun x ↦ u (φ n) x - t * v_perp x)
        ((hu_c1 (φ n)).sub (contDiff_const.mul hv1))
        (hBC_sub _ _ (hu_BC (φ n)) (hBC_smul t v_perp hv_perp_BC))
        (by rw [integral_congr (g := fun x ↦ u (φ n) x * e₀ x - t * (v_perp x * e₀ x))
              (fun _ _ ↦ by ring),
              int_sub (f := fun x ↦ u (φ n) x * e₀ x) (g := fun x ↦ t * (v_perp x * e₀ x))
                ((hu_c1 (φ n)).continuous.mul he₀_c2.continuous).continuousOn
                (continuous_const.mul (hv_perp_c2.continuous.mul he₀_c2.continuous)).continuousOn
                Real.pi_pos.le, int_const_mul, hu_o0 (φ n), hv_perp_o0]; ring)
        (by rw [integral_congr (g := fun x ↦ u (φ n) x * e₁ x - t * (v_perp x * e₁ x))
              (fun _ _ ↦ by ring),
              int_sub (f := fun x ↦ u (φ n) x * e₁ x) (g := fun x ↦ t * (v_perp x * e₁ x))
                ((hu_c1 (φ n)).continuous.mul he₁_c2.continuous).continuousOn
                (continuous_const.mul (hv_perp_c2.continuous.mul he₁_c2.continuous)).continuousOn
                Real.pi_pos.le, int_const_mul, hu_o1 (φ n), hv_perp_o1]; ring)
      rw [halfBilinear_sub_smul_self hp.continuous hq (hu_c1 (φ n)) hv1 t] at hp_comb; exact hp_comb
    rw [← hBuv_eq]; exact hcs_disc.trans (mul_le_mul_of_nonneg_right (hu_quad (φ n)).le hQv_nn)
  have hsq_le0 : (∫ x in (0 : ℝ)..Real.pi, w_star x * Lv x) ^ 2 ≤ 0 :=
    le_of_tendsto_of_tendsto ((hunif_tendsto Lv hLv_cont).pow 2)
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp
        hφ_mono.tendsto_atTop).mul_const (halfBilinear p q v_perp v_perp))
      (Eventually.of_forall hB_cs)
  have hval_1 : ∫ x in (0 : ℝ)..Real.pi, w_star x * Lv x = 1 := by
    rw [show (fun x ↦ w_star x * Lv x) = fun x ↦
      w_star x ^ 2 - c₀ * μ₀ * (w_star x * e₀ x) - c₁ * μ₁ * (w_star x * e₁ x) from
      funext fun x ↦ by
        rw [hLv_eq x]; ring,
      int_sub (f := fun x ↦ w_star x ^ 2 - c₀ * μ₀ * (w_star x * e₀ x))
        (g := fun x ↦ c₁ * μ₁ * (w_star x * e₁ x))
        ((hw_star_cont.pow 2).sub
          (continuous_const.mul (hw_star_cont.mul he₀_c2.continuous))).continuousOn
        (continuous_const.mul (hw_star_cont.mul he₁_c2.continuous)).continuousOn Real.pi_pos.le,
      int_sub (f := fun x ↦ w_star x ^ 2) (g := fun x ↦ c₀ * μ₀ * (w_star x * e₀ x))
        (hw_star_cont.pow 2).continuousOn
        (continuous_const.mul (hw_star_cont.mul he₀_c2.continuous)).continuousOn Real.pi_pos.le,
      int_const_mul, int_const_mul, hw_star_norm, hw_star_o0, hw_star_o1]; ring
  rw [hval_1] at hsq_le0; norm_num at hsq_le0

/-! ### Odd-Sector Picone Identity and Spectral Gap -/

/-- **Odd-sector Picone identity and kernel rigidity.** Given an odd $2\pi$-periodic $C^2$
solution $\phi_0$ of $-(p \phi_0')' + q \phi_0 = 0$ satisfying $\phi_0(x) < 0$ on $(0, \pi)$:
1. $\phi_0(0) = \phi_0(\pi) = 0$ and $\phi_0'(0) < 0 < \phi_0'(\pi)$;
2. For every odd $2\pi$-periodic $C^1$ function $w$,
   $\mathcal{Q}_{p,q}(w) = 2 \int_0^{\pi} p(x) \phi_0(x)^2 ((w/\phi_0)'(x))^2\,dx \ge 0$;
3. $\mathcal{Q}_{p,q}(w) = 0$ if and only if $w = c_0 \phi_0$ on $\mathbb{R}$ for some $c_0$. -/
theorem picone_odd_sector {p q φ₀ : ℝ → ℝ} {p_min : ℝ}
    (hp_per : Function.Periodic p (2 * Real.pi)) (hp_even : ∀ x, p (-x) = p x)
    (hq_even : ∀ x, q (-x) = q x)
    (hp : ContDiff ℝ 1 p) (hq : Continuous q)
    (hp_min : 0 < p_min) (hp_low : ∀ x, p_min ≤ p x)
    (hφ_per : Function.Periodic φ₀ (2 * Real.pi)) (hφ_odd : ∀ x, φ₀ (-x) = -φ₀ x)
    (hφ_c2 : ContDiff ℝ 2 φ₀)
    (hφ_eq : ∀ x, -deriv (fun t ↦ p t * deriv φ₀ t) x + q x * φ₀ x = 0)
    (hφ_neg : ∀ x ∈ Ioo 0 Real.pi, φ₀ x < 0) :
    (φ₀ 0 = 0 ∧ φ₀ Real.pi = 0 ∧ deriv φ₀ 0 < 0 ∧ 0 < deriv φ₀ Real.pi) ∧
      (∀ w : ℝ → ℝ, Function.Periodic w (2 * Real.pi) → (∀ x, w (-x) = -w x) →
        ContDiff ℝ 1 w →
        slQuadForm p q w =
          2 * ∫ x in (0 : ℝ)..Real.pi, p x * φ₀ x ^ 2 * deriv (fun t ↦ w t / φ₀ t) x ^ 2 ∧
          0 ≤ slQuadForm p q w ∧
          (slQuadForm p q w = 0 ↔ ∃ c₀ : ℝ, ∀ x, w x = c₀ * φ₀ x)) := by
  have hp_pos : ∀ x, 0 < p x := fun x ↦ lt_of_lt_of_le hp_min (hp_low x)
  obtain ⟨hφ0, hφpi⟩ := eq_zero_at_zero_and_pi_of_odd_periodic hφ_per hφ_odd
  have hsol := (isSturmLiouvilleSolOn_of_c2 (q := fun t ↦ -q t) (S := univ)
    (fun x _ ↦ hp_pos x) hp hφ_c2 (fun x _ ↦ by linarith [hφ_eq x])).mono
    (subset_univ (Icc 0 Real.pi))
  have hφ_ne : ∃ t ∈ Icc 0 Real.pi, φ₀ t ≠ 0 :=
    ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      (hφ_neg _ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne⟩
  have hdφ0_ne : deriv φ₀ 0 ≠ 0 := right_ne_zero_of_mul
    (ODE.quasiDeriv_ne_zero_of_eq_zero (u₁ := fun t ↦ p t * deriv φ₀ t)
      hp.continuous.continuousOn hq.neg.continuousOn hsol hφ_ne (left_mem_Icc.2 Real.pi_pos.le) hφ0)
  have hdφpi_ne : deriv φ₀ Real.pi ≠ 0 := right_ne_zero_of_mul
    (ODE.quasiDeriv_ne_zero_of_eq_zero (u₁ := fun t ↦ p t * deriv φ₀ t)
      hp.continuous.continuousOn hq.neg.continuousOn hsol hφ_ne
      (right_mem_Icc.2 Real.pi_pos.le) hφpi)
  have hdφ0_neg : deriv φ₀ 0 < 0 := lt_of_le_of_ne (le_of_tendsto_of_tendsto
    ((hφ_c2.differentiable (by norm_num) 0).hasDerivAt.tendsto_slope_zero_right)
    tendsto_const_nhds
    (by filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
        rw [zero_add, hφ0, sub_zero, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le) (hφ_neg t ht).le)) hdφ0_ne
  have hdφpi_pos : 0 < deriv φ₀ Real.pi :=
    lt_of_le_of_ne (le_of_tendsto_of_tendsto tendsto_const_nhds
    ((hφ_c2.differentiable (by norm_num) Real.pi).hasDerivAt.tendsto_slope_zero_left)
    (by filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr Real.pi_pos)] with t ht
        rw [hφpi, sub_zero, smul_eq_mul]
        exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht.2.le)
          (hφ_neg (Real.pi + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).le)) hdφpi_ne.symm
  refine ⟨⟨hφ0, hφpi, hdφ0_neg, hdφpi_pos⟩, fun w hw_per hw_odd hw_c1 ↦ ?_⟩
  obtain ⟨hw0, hwpi⟩ := eq_zero_at_zero_and_pi_of_odd_periodic hw_per hw_odd
  have hhalf := slQuadForm_eq_two_mul_halfBilinear_of_parity (s := -1) hp_even hq_even hp.continuous
    hq hw_c1 (fun x ↦ by rw [hw_odd x]; ring) (by norm_num)
  have hpic := picone_subinterval_identity Real.pi_pos hp hq (fun x _ ↦ hp_pos x) hw_c1 hφ_c2
    (fun x _ ↦ hφ_eq x) (fun x hx ↦ (hφ_neg x hx).ne) (fun _ ↦ hw0) (fun _ ↦ hwpi)
  simp only [hφ0, hφpi, ↓reduceIte, sub_zero, zero_add] at hpic
  have hformula : slQuadForm p q w =
      2 * ∫ x in (0 : ℝ)..Real.pi, p x * φ₀ x ^ 2 * deriv (fun t ↦ w t / φ₀ t) x ^ 2 := by
    rw [hhalf, halfBilinear,
      integral_congr (g := fun x ↦ p x * deriv w x ^ 2 + q x * w x ^ 2) (fun _ _ ↦ by ring), hpic]
  have hnonneg : 0 ≤ slQuadForm p q w := by
    rw [hformula]; exact mul_nonneg zero_le_two (intervalIntegral.integral_nonneg Real.pi_pos.le
      fun x _ ↦ mul_nonneg (mul_nonneg (hp_pos x).le (sq_nonneg _)) (sq_nonneg _))
  refine ⟨hformula, hnonneg, ⟨fun hzero ↦ ?_, ?_⟩⟩
  · let ψ := endpointQuotient w φ₀ 0 Real.pi
    have hψ_cont : ContinuousOn ψ (Icc 0 Real.pi) :=
      continuousOn_endpointQuotient Real.pi_pos hw_c1 (hφ_c2.of_le (by norm_num))
        (fun x hx ↦ (hφ_neg x hx).ne) (fun _ ↦ hdφ0_ne) (fun _ ↦ hdφpi_ne)
        (fun _ ↦ hw0) (fun _ ↦ hwpi)
    let g : ℝ → ℝ := fun x ↦ p x * (deriv w x - ψ x * deriv φ₀ x) ^ 2
    have hg_cont : ContinuousOn g (Icc 0 Real.pi) :=
      hp.continuous.continuousOn.mul
        (((hw_c1.continuous_deriv le_rfl).continuousOn.sub
          (hψ_cont.mul (hφ_c2.continuous_deriv (by norm_num)).continuousOn)).pow 2)
    have hg_int0 : ∫ x in (0 : ℝ)..Real.pi, g x = 0 := by
      have hcongr : ∫ x in (0 : ℝ)..Real.pi,
          p x * φ₀ x ^ 2 * deriv (fun t ↦ w t / φ₀ t) x ^ 2 = ∫ x in (0 : ℝ)..Real.pi, g x := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le Real.pi_pos.le]
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton Real.pi)] with x hxpi hx_ioc
        have hx : x ∈ Ioo 0 Real.pi := ⟨hx_ioc.1, lt_of_le_of_ne hx_ioc.2 hxpi⟩
        have hφx : φ₀ x ≠ 0 := (hφ_neg x hx).ne
        have hqd : deriv (fun t ↦ w t / φ₀ t) x =
            (deriv w x * φ₀ x - w x * deriv φ₀ x) / φ₀ x ^ 2 :=
          ((hw_c1.differentiable one_ne_zero x).hasDerivAt.div
            (hφ_c2.differentiable (by norm_num) x).hasDerivAt hφx).deriv
        dsimp [g, ψ]; rw [endpointQuotient_eq_div_of_mem_Ioo hx, hqd]; field_simp [hφx]
      linarith
    have hg_zero_icc := eq_zero_on_Icc_of_integral_eq_zero Real.pi_pos hg_cont
      (fun x _ ↦ mul_nonneg (hp_pos x).le (sq_nonneg _)) hg_int0
    have hψ_deriv_zero : ∀ x ∈ Ioo 0 Real.pi, deriv ψ x = 0 := fun x hx ↦ by
      have hφx : φ₀ x ≠ 0 := (hφ_neg x hx).ne
      have hsq0 := sq_eq_zero_iff.mp
        ((mul_eq_zero.mp (hg_zero_icc x (Ioo_subset_Icc_self hx))).resolve_left (hp_pos x).ne')
      have hd_quot := (hw_c1.differentiable one_ne_zero x).hasDerivAt.div
        (hφ_c2.differentiable (by norm_num) x).hasDerivAt hφx
      have hev : ψ =ᶠ[𝓝 x] fun t ↦ w t / φ₀ t := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
        exact endpointQuotient_eq_div_of_mem_Ioo ht
      dsimp [ψ] at hsq0; rw [endpointQuotient_eq_div_of_mem_Ioo hx] at hsq0
      rw [(hd_quot.congr_of_eventuallyEq hev).deriv]; field_simp [hφx] at hsq0 ⊢; linarith
    set c₀ := ψ (Real.pi / 2)
    have hmid : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
    have hψ_const_ioo : ∀ x ∈ Ioo 0 Real.pi, ψ x = c₀ := fun x hx ↦ by
      have h := (convex_Ioo 0 Real.pi).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f' := fun _ ↦ (0 : ℝ)) (fun t ht ↦ by
          have hdiff : DifferentiableAt ℝ ψ t :=
            ((hw_c1.differentiable one_ne_zero t).div
              (hφ_c2.differentiable (by norm_num) t) (hφ_neg t ht).ne).congr_of_eventuallyEq
              (by filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
                  exact endpointQuotient_eq_div_of_mem_Ioo hs)
          rw [← hψ_deriv_zero t ht]; exact hdiff.hasDerivAt.hasDerivWithinAt)
        (C := 0) (fun _ _ ↦ norm_zero.le) hx hmid
      rwa [zero_mul, norm_le_zero_iff, sub_eq_zero, eq_comm] at h
    have hψ_const_icc : ∀ x ∈ Icc 0 Real.pi, ψ x = c₀ :=
      EqOn.of_subset_closure hψ_const_ioo hψ_cont continuousOn_const
        Ioo_subset_Icc_self (closure_Ioo (ne_of_lt Real.pi_pos)).ge
    refine ⟨c₀, parity_periodic_eq_on_univ_of_eq_on_Icc (v := fun x ↦ c₀ * φ₀ x) (-1)
      (by norm_num) hw_per (fun x ↦ by rw [hw_odd x]; ring) (fun x ↦ by dsimp only; rw [hφ_per x])
      (fun x ↦ by rw [hφ_odd x]; ring) fun x hx ↦ ?_⟩
    rcases eq_or_lt_of_le hx.1 with rfl | h0x
    · simp [hw0, hφ0]
    · rcases eq_or_lt_of_le hx.2 with rfl | hxpi
      · simp [hwpi, hφpi]
      · have hψx := hψ_const_icc x hx; dsimp [ψ] at hψx
        rwa [endpointQuotient_eq_div_of_mem_Ioo ⟨h0x, hxpi⟩,
          div_eq_iff (hφ_neg x ⟨h0x, hxpi⟩).ne] at hψx
  · rintro ⟨c₀, hc₀⟩
    rw [show w = fun x ↦ c₀ * φ₀ x from funext hc₀,
      slQuadForm_smul (hφ_c2.of_le (by norm_num)) c₀, slQuadForm_def,
      slBilinearForm_eq_integral_op hp_per hφ_per hφ_per hp hq hφ_c2
        (hφ_c2.of_le (by norm_num))]
    simp_rw [hφ_eq]; simp

/-- **Odd-sector spectral gap.** Under the hypotheses of `picone_odd_sector` with
$|q(x)| \le q_{\max}$, there exists $\alpha_{\mathrm{odd}} > 0$ such that every odd $2\pi$-periodic
$C^1$ function $w$ orthogonal to $\phi_0$ on $[-\pi, \pi]$ satisfies
$\alpha_{\mathrm{odd}} \int_{-\pi}^{\pi} (w(x)^2 + w'(x)^2)\,dx \le \mathcal{Q}_{p,q}(w)$. -/
theorem odd_sector_spectral_gap {p q φ₀ : ℝ → ℝ} {p_min q_max : ℝ}
    (hp_per : Function.Periodic p (2 * Real.pi)) (hp_even : ∀ x, p (-x) = p x)
    (hq_even : ∀ x, q (-x) = q x)
    (hp : ContDiff ℝ 1 p) (hq : Continuous q)
    (hp_min : 0 < p_min) (hp_low : ∀ x, p_min ≤ p x) (hq_bound : ∀ x, |q x| ≤ q_max)
    (hφ_per : Function.Periodic φ₀ (2 * Real.pi)) (hφ_odd : ∀ x, φ₀ (-x) = -φ₀ x)
    (hφ_c2 : ContDiff ℝ 2 φ₀)
    (hφ_eq : ∀ x, -deriv (fun t ↦ p t * deriv φ₀ t) x + q x * φ₀ x = 0)
    (hφ_neg : ∀ x ∈ Ioo 0 Real.pi, φ₀ x < 0) :
    ∃ α_odd > 0, ∀ w : ℝ → ℝ, Function.Periodic w (2 * Real.pi) → (∀ x, w (-x) = -w x) →
      ContDiff ℝ 1 w → (∫ x in (-Real.pi)..Real.pi, w x * φ₀ x = 0) →
      α_odd * ∫ x in (-Real.pi)..Real.pi, (w x ^ 2 + deriv w x ^ 2) ≤ slQuadForm p q w := by
  have hp_pos : ∀ x, 0 < p x := fun x ↦ lt_of_lt_of_le hp_min (hp_low x)
  have hq_nn : 0 ≤ q_max := (abs_nonneg (q 0)).trans (hq_bound 0)
  obtain ⟨⟨hφ0, hφpi, _, hdφpi_pos⟩, _⟩ :=
    picone_odd_sector hp_per hp_even hq_even hp hq hp_min hp_low
      hφ_per hφ_odd hφ_c2 hφ_eq hφ_neg
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := l2_bound_of_quad_nonneg_on_orth (e₀ := φ₀) (e₁ := fun _ ↦ 0)
    (μ₀ := 0) (μ₁ := 0) hp hq hp_min hp_low hq_bound
    (fun u ↦ u 0 = 0 ∧ u Real.pi = 0)
    (fun c u hu ↦ ⟨by simp [hu.1], by simp [hu.2]⟩)
    (fun u v hu hv ↦ ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩)
    (fun u v _ _ _ hv ↦ by simp [hv.1, hv.2])
    hφ_c2 contDiff_const ⟨hφ0, hφpi⟩ ⟨rfl, rfl⟩
    (fun x ↦ by rw [hφ_eq x]; ring) (fun _ ↦ by simp) (by simp)
    (fun u hu hBC _ _ ↦ by
      have hp := picone_subinterval_identity Real.pi_pos hp hq (fun x _ ↦ hp_pos x) hu hφ_c2
        (fun x _ ↦ hφ_eq x) (fun x hx ↦ (hφ_neg x hx).ne) (fun _ ↦ hBC.1) (fun _ ↦ hBC.2)
      simp only [hφ0, hφpi, ↓reduceIte, sub_zero, zero_add] at hp
      rw [halfBilinear, integral_congr (g := fun x ↦ p x * deriv u x ^ 2 + q x * u x ^ 2)
        (fun _ _ ↦ by ring), hp]
      exact intervalIntegral.integral_nonneg Real.pi_pos.le fun x _ ↦
        mul_nonneg (mul_nonneg (hp_pos x).le (sq_nonneg _)) (sq_nonneg _))
    (fun f hf horth _ ↦ by
      obtain ⟨y, hy_c2, hy0, _, hy_eq⟩ := ivp_inhom_sl_exists hp hq hf hp_pos 0 0
      have hypi : y Real.pi = 0 := by
        have hpφ : ContDiff ℝ 1 (fun t ↦ p t * deriv φ₀ t) :=
          hp.mul (contDiff_succ_iff_deriv.mp hφ_c2).2.2
        have hibp1 := ibp_sl_interval Real.pi_pos.le hp hq hy_c2
          (hφ_c2.of_le (by norm_num) : ContDiff ℝ 1 φ₀) (by rw [hφ0, hφpi]; ring)
        have hibp2 := integral_mul_deriv_eq_deriv_mul (a := 0) (b := Real.pi)
          (fun x _ ↦ (hy_c2.differentiable (by norm_num) x).hasDerivAt)
          (fun x _ ↦ (hpφ.differentiable one_ne_zero x).hasDerivAt)
          (cont_int (hy_c2.continuous_deriv (by norm_num)) 0 Real.pi)
          (cont_int (hpφ.continuous_deriv le_rfl) 0 Real.pi)
        have h1 : ∫ x in (0 : ℝ)..Real.pi, y x * deriv (fun t ↦ p t * deriv φ₀ t) x =
            ∫ x in (0 : ℝ)..Real.pi, q x * y x * φ₀ x :=
          integral_congr fun x _ ↦ by
            have := hφ_eq x; have : deriv (fun t ↦ p t * deriv φ₀ t) x = q x * φ₀ x := by linarith
            rw [this]; ring
        have h2 : ∫ x in (0 : ℝ)..Real.pi, deriv y x * (p x * deriv φ₀ x) =
            ∫ x in (0 : ℝ)..Real.pi, p x * deriv y x * deriv φ₀ x :=
          integral_congr fun _ _ ↦ by ring
        have h3 :
            ∫ x in (0 : ℝ)..Real.pi, (-deriv (fun t ↦ p t * deriv y t) x + q x * y x) * φ₀ x =
              0 := by
          simp_rw [hy_eq]; exact horth
        rw [int_add (f := fun x ↦ p x * deriv y x * deriv φ₀ x)
          (g := fun x ↦ q x * y x * φ₀ x)
          ((hp.continuous.mul (hy_c2.continuous_deriv (by norm_num))).mul
            (hφ_c2.continuous_deriv (by norm_num))).continuousOn
          ((hq.mul hy_c2.continuous).mul hφ_c2.continuous).continuousOn Real.pi_pos.le] at hibp1
        rw [h1, h2, hy0, zero_mul, sub_zero] at hibp2
        have hprod0 : y Real.pi * (p Real.pi * deriv φ₀ Real.pi) = 0 := by linarith
        exact (mul_eq_zero.mp hprod0).resolve_right (mul_pos (hp_pos Real.pi) hdφpi_pos).ne'
      exact ⟨y, hy_c2, ⟨hy0, hypi⟩, hy_eq⟩)
  refine ⟨1 / (C₃ + (1 + q_max * C₃) / p_min), by positivity, fun w hw_per hw_odd hw_c1 horth ↦ ?_⟩
  obtain ⟨hw0, hwpi⟩ := eq_zero_at_zero_and_pi_of_odd_periodic hw_per hw_odd
  have horth_half : ∫ x in (0 : ℝ)..Real.pi, w x * φ₀ x = 0 := by
    have h2 := integral_neg_pi_pi_eq_two_mul_of_even
      (show Continuous (fun x ↦ w x * φ₀ x) from hw_c1.continuous.mul hφ_c2.continuous)
      fun x ↦ by rw [hw_odd x, hφ_odd x]; ring
    linarith
  exact spectral_gap_from_half (s := -1) hp.continuous hq hw_c1 hp_min hp_low hq_bound hC₃_pos
    (fun x ↦ by rw [hw_odd x]; ring) (by norm_num)
    (slQuadForm_eq_two_mul_halfBilinear_of_parity (s := -1) hp_even hq_even hp.continuous hq hw_c1
      (fun x ↦ by rw [hw_odd x]; ring) (by norm_num))
    (hC₃ w hw_c1 ⟨hw0, hwpi⟩ horth_half (by simp))


end Papers.arxiv_2406_06722
