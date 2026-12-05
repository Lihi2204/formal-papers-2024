module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junwen Qiu, Bohao Ma, Andre Milzarek,
   "Convergence of SGD with momentum in the nonconvex case: A time window-based analysis",
   arXiv:2405.16954, https://arxiv.org/abs/2405.16954. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.VariationalAnalysis.TwoSidedKL
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2405_16954.TimeWindow

import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
import TauCeti.Analysis.Calculus.Gradient

/-!
# Stochastic Process Model, Assumptions, and Merit Function (`arXiv:2405.16954`)

This module formalizes the stochastic gradient descent with momentum (`SGDM`) model, the standing
assumptions on stochastic errors, objective smoothness, and the Łojasiewicz inequality, the
auxiliary momentum sequence `z^k` and time-window diameter `d_k`, and the Lyapunov merit function
`ℳ(x, z)` from Junwen Qiu, Bohao Ma, and Andre Milzarek, *Convergence of SGD with momentum in the
nonconvex setting: A time window-based analysis*, `arXiv:2405.16954` (2024).

## Main declarations

* `Papers.arxiv_2405_16954.sgdmTilde`, `Papers.arxiv_2405_16954.sgdmGrad`,
  `Papers.arxiv_2405_16954.IsSGDMSeq`, `Papers.arxiv_2405_16954.IsSGDMProcess`:
  pathwise and adapted stochastic realizations of the `SGDM` recurrence (`algo:sgdm`).
* `Papers.arxiv_2405_16954.IsSGDMNoise`: martingale-difference noise and bounded conditional
  second moment assumption (`as:sgd`).
* `Papers.arxiv_2405_16954.critSet`, `Papers.arxiv_2405_16954.IsSmoothLowerBounded`:
  critical point set and lower-bounded `L`-Lipschitz-gradient assumption (`Assumption:1`).
* `Papers.arxiv_2405_16954.HasSmoothLojasiewiczAt`,
  `Papers.arxiv_2405_16954.HasLojasiewiczOnCrit`: Łojasiewicz inequality on `crit(f)`
  (`Assumption:2`) and equivalence bridge to `VariationalAnalysis.HasTwoSidedLojasiewiczAt`.
* `Papers.arxiv_2405_16954.auxZ`, `Papers.arxiv_2405_16954.meritFirst`,
  `Papers.arxiv_2405_16954.blockMaxNorm`, `Papers.arxiv_2405_16954.windowDiam`,
  `Papers.arxiv_2405_16954.canonicalWindow`: auxiliary iterate sequence `z^k`, repaired first
  merit argument, block diameter `d_k`, and canonical time-window length.
* `Papers.arxiv_2405_16954.meritZeta`, `Papers.arxiv_2405_16954.merit`,
  `Papers.arxiv_2405_16954.meritGrad`: merit function `ℳ(x, z) = f(z) + ζ‖z - x‖^2`, its
  gradient in `WithLp 2 (E × E)`, and gradient norm bounds (`grad-ineq`).

## Source correspondence

* `\label{algo:sgdm}` (`sgdm.tex`, lines 404–414):
  `sgdmTilde`, `sgdmGrad`, `IsSGDMSeq`, `IsSGDMProcess`.
* `\label{as:sgd}` (`sgdm.tex`, lines 415–417): `IsSGDMNoise`.
* `\label{Assumption:1}` (`sgdm.tex`, lines 421–423):
  `IsSmoothLowerBounded`.
* `\label{Assumption:2}` (`sgdm.tex`, lines 428–434):
  `HasSmoothLojasiewiczAt`, `HasLojasiewiczOnCrit`.
* `\label{def:z}`, `\label{def:d}`
  (`sgdm.tex`, lines 593–608): `auxZ`, `meritFirst`, `windowDiam`.
* `\label{def:merit}`, `\label{grad-ineq}` (`sgdm.tex`,
  lines 630–644, 668): `meritZeta`, `merit`, `meritGrad`, `canonicalWindow`, and norm inequalities.

## Formalization Notes

None in `merit` or `auxZ`; `meritFirst` supplies the `λ = 0` lagged anchor `x^{k-1}` used in
downstream descent repairs.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2405_16954

section SGDMTilde

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extrapolated evaluation point `x̃^k = x^k + ν(x^k - x^{k-1})` in `SGDM`. -/
def sgdmTilde (nu : ℝ) (x : ℕ → E) (k : ℕ) : E :=
  x k + nu • (x k - x (k - 1))

/-- Definitional unfolding of `sgdmTilde`. -/
lemma sgdmTilde_def (nu : ℝ) (x : ℕ → E) (k : ℕ) :
    sgdmTilde nu x k = x k + nu • (x k - x (k - 1)) := by
  rfl

/-- At `ν = 0`, `sgdmTilde 0 x k` simplifies to `x k`. -/
@[simp, grind =]
lemma sgdmTilde_zero (x : ℕ → E) (k : ℕ) : sgdmTilde 0 x k = x k := by
  simp [sgdmTilde_def]

end SGDMTilde

section SGDMProcess

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Noisy stochastic gradient `g^k = ∇f(x̃^k) - e^k` in `SGDM`. -/
def sgdmGrad (f : E → ℝ) (nu : ℝ) (x : ℕ → E) (k : ℕ) (e_k : E) : E :=
  gradient f (sgdmTilde nu x k) - e_k

/-- Definitional unfolding of `sgdmGrad`. -/
lemma sgdmGrad_def (f : E → ℝ) (nu : ℝ) (x : ℕ → E) (k : ℕ) (e_k : E) :
    sgdmGrad f nu x k e_k = gradient f (sgdmTilde nu x k) - e_k := by
  rfl

/-- Pathwise `SGDM` iterate recurrence (`algo:sgdm`): `x^1 = x^0` and
`x^{k+1} = x^k - α_k (∇f(x̃^k) - e^k) + λ(x^k - x^{k-1})` for all `k ≥ 1`. -/
def IsSGDMSeq (f : E → ℝ) (lam nu : ℝ) (α : ℕ → ℝ) (x e : ℕ → E) : Prop :=
  x 1 = x 0 ∧
    ∀ k ≥ 1, x (k + 1) = x k - α k • sgdmGrad f nu x k (e k) + lam • (x k - x (k - 1))

/-- Characterization of `IsSGDMSeq`. -/
@[simp, grind =]
lemma isSGDMSeq_iff {f : E → ℝ} {lam nu : ℝ} {α : ℕ → ℝ} {x e : ℕ → E} :
    IsSGDMSeq f lam nu α x e ↔
      x 1 = x 0 ∧
        ∀ k ≥ 1, x (k + 1) = x k - α k • sgdmGrad f nu x k (e k) + lam • (x k - x (k - 1)) := by
  rfl

lemma IsSGDMSeq.init {f : E → ℝ} {lam nu : ℝ} {α : ℕ → ℝ} {x e : ℕ → E}
    (hx : IsSGDMSeq f lam nu α x e) : x 1 = x 0 :=
  hx.1

lemma IsSGDMSeq.step {f : E → ℝ} {lam nu : ℝ} {α : ℕ → ℝ} {x e : ℕ → E}
    (hx : IsSGDMSeq f lam nu α x e) {k : ℕ} (hk : 1 ≤ k) :
    x (k + 1) = x k - α k • sgdmGrad f nu x k (e k) + lam • (x k - x (k - 1)) :=
  hx.2 k hk

/-- Stochastic `SGDM` process predicate: deterministic initialization `x^1 = x^0 = x₀`,
`ℱ`-adapted iterates, and pathwise `IsSGDMSeq` trajectories. -/
def IsSGDMProcess {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (f : E → ℝ) (lam nu : ℝ) (α : ℕ → ℝ) (x e : ℕ → Ω → E) : Prop :=
  (∃ x₀ : E, ∀ ω, x 0 ω = x₀ ∧ x 1 ω = x₀) ∧ StronglyAdapted ℱ x ∧
    ∀ ω, IsSGDMSeq f lam nu α (fun k ↦ x k ω) (fun k ↦ e k ω)

/-- Characterization of `IsSGDMProcess`. -/
@[simp, grind =]
lemma isSGDMProcess_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {f : E → ℝ} {lam nu : ℝ} {α : ℕ → ℝ} {x e : ℕ → Ω → E} :
    IsSGDMProcess ℱ f lam nu α x e ↔
      (∃ x₀ : E, ∀ ω, x 0 ω = x₀ ∧ x 1 ω = x₀) ∧ StronglyAdapted ℱ x ∧
        ∀ ω, IsSGDMSeq f lam nu α (fun k ↦ x k ω) (fun k ↦ e k ω) := by
  rfl

lemma IsSGDMProcess.exists_init {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {f : E → ℝ} {lam nu : ℝ} {α : ℕ → ℝ} {x e : ℕ → Ω → E}
    (hx : IsSGDMProcess ℱ f lam nu α x e) : ∃ x₀ : E, ∀ ω, x 0 ω = x₀ ∧ x 1 ω = x₀ :=
  hx.1

lemma IsSGDMProcess.stronglyAdapted {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {f : E → ℝ} {lam nu : ℝ} {α : ℕ → ℝ} {x e : ℕ → Ω → E}
    (hx : IsSGDMProcess ℱ f lam nu α x e) : StronglyAdapted ℱ x :=
  hx.2.1

lemma IsSGDMProcess.isSGDMSeq {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {f : E → ℝ} {lam nu : ℝ} {α : ℕ → ℝ} {x e : ℕ → Ω → E}
    (hx : IsSGDMProcess ℱ f lam nu α x e) (ω : Ω) :
    IsSGDMSeq f lam nu α (fun k ↦ x k ω) (fun k ↦ e k ω) :=
  hx.2.2 ω

end SGDMProcess

section SGDMNoise

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Stochastic error assumption: each noise `e^k` is `ℱ_{k+1}`-strongly measurable,
square-integrable (`MemLp (e k) 2 P`), satisfies `E[e^k | ℱ_k] = 0` a.s., and satisfies
`E[‖e^k‖^2 | ℱ_k] ≤ σ^2` a.s. -/
def IsSGDMNoise (e : ℕ → Ω → E) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (σ : ℝ) : Prop :=
  (∀ k, StronglyMeasurable[ℱ (k + 1)] (e k)) ∧ (∀ k, MemLp (e k) 2 P) ∧
    (∀ k, P[e k | ℱ k] =ᵐ[P] 0) ∧ (∀ k, P[fun ω ↦ ‖e k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ σ ^ 2)

/-- Characterization of `IsSGDMNoise`. -/
@[simp, grind =]
lemma isSGDMNoise_iff {e : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {σ : ℝ} :
    IsSGDMNoise e ℱ P σ ↔
      (∀ k, StronglyMeasurable[ℱ (k + 1)] (e k)) ∧ (∀ k, MemLp (e k) 2 P) ∧
        (∀ k, P[e k | ℱ k] =ᵐ[P] 0) ∧ (∀ k, P[fun ω ↦ ‖e k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ σ ^ 2) := by
  rfl

lemma IsSGDMNoise.stronglyMeasurable_succ {e : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    {σ : ℝ} (he : IsSGDMNoise e ℱ P σ) (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (e k) :=
  he.1 k

lemma IsSGDMNoise.memLp_two {e : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    {σ : ℝ} (he : IsSGDMNoise e ℱ P σ) (k : ℕ) : MemLp (e k) 2 P :=
  he.2.1 k

lemma IsSGDMNoise.condExp_eq_zero {e : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    {σ : ℝ} (he : IsSGDMNoise e ℱ P σ) (k : ℕ) : P[e k | ℱ k] =ᵐ[P] 0 :=
  he.2.2.1 k

lemma IsSGDMNoise.condExp_norm_sq_le {e : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    {σ : ℝ} (he : IsSGDMNoise e ℱ P σ) (k : ℕ) :
    P[fun ω ↦ ‖e k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ σ ^ 2 :=
  he.2.2.2 k

/-- Unconditional second-moment bound `∫ ‖e^k‖^2 dP ≤ σ^2` deduced from `IsSGDMNoise` on a
probability space. -/
theorem IsSGDMNoise.integral_norm_sq_le {e : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {σ : ℝ} (he : IsSGDMNoise e ℱ P σ) (k : ℕ) :
    ∫ ω, ‖e k ω‖ ^ 2 ∂P ≤ σ ^ 2 := by
  have hsq_int : Integrable (fun ω ↦ ‖e k ω‖ ^ 2) P :=
    (he.2.1 k).integrable_norm_pow (by norm_num)
  have hc_int : Integrable (fun _ : Ω ↦ σ ^ 2) P := integrable_const _
  have hcond_int : Integrable (P[fun ω ↦ ‖e k ω‖ ^ 2 | ℱ k]) P := integrable_condExp
  rw [← integral_condExp (ℱ.le k)]
  calc ∫ ω, P[fun ω' ↦ ‖e k ω'‖ ^ 2 | ℱ k] ω ∂P
      ≤ ∫ _ : Ω, σ ^ 2 ∂P := integral_mono_ae hcond_int hc_int (he.2.2.2 k)
    _ = σ ^ 2 := by simp

end SGDMNoise

section ObjectivesAndKL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Critical set `crit(f) = {x : E | gradient f x = 0}` for differentiable `f`. -/
def critSet (f : E → ℝ) : Set E :=
  {x : E | gradient f x = 0}

/-- Membership characterization for `critSet`. -/
@[simp, grind =]
lemma mem_critSet_iff {f : E → ℝ} {x : E} : x ∈ critSet f ↔ gradient f x = 0 := by
  rfl

/-- Lower-bounded `L`-smooth objective assumption: `L > 0`, `fLow ≤ f x` for all
`x : E`, and `TauCeti.HasLipschitzGrad L f (gradient f)`. -/
def IsSmoothLowerBounded (L fLow : ℝ) (f : E → ℝ) : Prop :=
  0 < L ∧ (∀ x : E, fLow ≤ f x) ∧ TauCeti.HasLipschitzGrad L f (gradient f)

/-- Characterization of `IsSmoothLowerBounded`. -/
@[simp, grind =]
lemma isSmoothLowerBounded_iff {L fLow : ℝ} {f : E → ℝ} :
    IsSmoothLowerBounded L fLow f ↔
      0 < L ∧ (∀ x : E, fLow ≤ f x) ∧ TauCeti.HasLipschitzGrad L f (gradient f) := by
  rfl

lemma IsSmoothLowerBounded.pos {L fLow : ℝ} {f : E → ℝ} (hf : IsSmoothLowerBounded L fLow f) :
    0 < L :=
  hf.1

lemma IsSmoothLowerBounded.le_apply {L fLow : ℝ} {f : E → ℝ} (hf : IsSmoothLowerBounded L fLow f)
    (x : E) : fLow ≤ f x :=
  hf.2.1 x

lemma IsSmoothLowerBounded.hasLipschitzGrad {L fLow : ℝ} {f : E → ℝ}
    (hf : IsSmoothLowerBounded L fLow f) : TauCeti.HasLipschitzGrad L f (gradient f) :=
  hf.2.2

/-- Difference bound `|f y₁ - f y₂| ≤ max ‖∇f y₁‖^2 ‖∇f y₂‖^2 / (2L) + L ‖y₁ - y₂‖^2` from
`L`-Lipschitz smoothness (`eq:prop-descent-use-later`). -/
theorem smooth_abs_sub_le {L fLow : ℝ} {f : E → ℝ}
    (hf : IsSmoothLowerBounded L fLow f) (y₁ y₂ : E) :
    |f y₁ - f y₂| ≤
      max (‖gradient f y₁‖ ^ 2) (‖gradient f y₂‖ ^ 2) / (2 * L) + L * ‖y₁ - y₂‖ ^ 2 := by
  have hL : 0 < L := hf.1
  have hs := hf.2.2
  have h1 : f y₂ - f y₁ ≤ ‖gradient f y₁‖ * ‖y₂ - y₁‖ + (L / 2) * ‖y₂ - y₁‖ ^ 2 := by
    have hdesc := hs.apply_le_add_inner_add_div_norm_sq y₁ y₂
    have hcs : ⟪gradient f y₁, y₂ - y₁⟫ ≤ ‖gradient f y₁‖ * ‖y₂ - y₁‖ :=
      real_inner_le_norm _ _
    linarith
  have h2 : f y₁ - f y₂ ≤ ‖gradient f y₂‖ * ‖y₁ - y₂‖ + (L / 2) * ‖y₁ - y₂‖ ^ 2 := by
    have hdesc := hs.apply_le_add_inner_add_div_norm_sq y₂ y₁
    have hcs : ⟪gradient f y₂, y₁ - y₂⟫ ≤ ‖gradient f y₂‖ * ‖y₁ - y₂‖ :=
      real_inner_le_norm _ _
    linarith
  have hnorm_symm : ‖y₂ - y₁‖ = ‖y₁ - y₂‖ := norm_sub_rev y₂ y₁
  have hmax :
      max ‖gradient f y₁‖ ‖gradient f y₂‖ * ‖y₁ - y₂‖ ≤
        max (‖gradient f y₁‖ ^ 2) (‖gradient f y₂‖ ^ 2) / (2 * L) + (L / 2) * ‖y₁ - y₂‖ ^ 2 := by
    have hsq_nonneg :
        0 ≤ (max ‖gradient f y₁‖ ‖gradient f y₂‖ - L * ‖y₁ - y₂‖) ^ 2 := sq_nonneg _
    have hmax_sq :
        max ‖gradient f y₁‖ ‖gradient f y₂‖ ^ 2 ≤
          max (‖gradient f y₁‖ ^ 2) (‖gradient f y₂‖ ^ 2) := by
      rcases le_total ‖gradient f y₁‖ ‖gradient f y₂‖ with h | h
      · rw [max_eq_right h]; exact le_max_right _ _
      · rw [max_eq_left h]; exact le_max_left _ _
    have hdiv :
        max ‖gradient f y₁‖ ‖gradient f y₂‖ * ‖y₁ - y₂‖ ≤
          max ‖gradient f y₁‖ ‖gradient f y₂‖ ^ 2 / (2 * L) + (L / 2) * ‖y₁ - y₂‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right (by linarith [hsq_nonneg] :
        2 * L * (max ‖gradient f y₁‖ ‖gradient f y₂‖ * ‖y₁ - y₂‖) ≤
          max ‖gradient f y₁‖ ‖gradient f y₂‖ ^ 2 + L ^ 2 * ‖y₁ - y₂‖ ^ 2)
        (inv_nonneg.mpr (mul_pos zero_lt_two hL).le)
      have hl :
          (2 * L * (max ‖gradient f y₁‖ ‖gradient f y₂‖ * ‖y₁ - y₂‖)) * (2 * L)⁻¹ =
            max ‖gradient f y₁‖ ‖gradient f y₂‖ * ‖y₁ - y₂‖ := by
        field_simp [hL.ne']
      have hr :
          (max ‖gradient f y₁‖ ‖gradient f y₂‖ ^ 2 + L ^ 2 * ‖y₁ - y₂‖ ^ 2) * (2 * L)⁻¹ =
            max ‖gradient f y₁‖ ‖gradient f y₂‖ ^ 2 / (2 * L) + (L / 2) * ‖y₁ - y₂‖ ^ 2 := by
        field_simp [hL.ne']
      linarith
    have hdiv2 :
        max ‖gradient f y₁‖ ‖gradient f y₂‖ ^ 2 / (2 * L) ≤
          max (‖gradient f y₁‖ ^ 2) (‖gradient f y₂‖ ^ 2) / (2 * L) :=
      div_le_div_of_nonneg_right hmax_sq (mul_pos zero_lt_two hL).le
    linarith
  have h1' : f y₂ - f y₁ ≤
      max ‖gradient f y₁‖ ‖gradient f y₂‖ * ‖y₁ - y₂‖ + (L / 2) * ‖y₁ - y₂‖ ^ 2 := by
    rw [← hnorm_symm]
    have hm := mul_le_mul_of_nonneg_right (le_max_left ‖gradient f y₁‖ ‖gradient f y₂‖)
      (norm_nonneg (y₂ - y₁))
    linarith
  have h2' : f y₁ - f y₂ ≤
      max ‖gradient f y₁‖ ‖gradient f y₂‖ * ‖y₁ - y₂‖ + (L / 2) * ‖y₁ - y₂‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right (le_max_right ‖gradient f y₁‖ ‖gradient f y₂‖)
      (norm_nonneg (y₁ - y₂))
    linarith
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Smooth Łojasiewicz inequality (`Assumption:2`) at `x₀` with exponent `θ ∈ [1/2, 1)`:
there exist a neighborhood `U ∈ 𝓝 x₀`, `η > 0`, and `c > 0` such that
`c * |f x - f x₀|^θ ≤ ‖∇f x‖` whenever `x ∈ U` and `0 < |f x - f x₀| < η`. -/
def HasSmoothLojasiewiczAt (f : E → ℝ) (x₀ : E) (θ : ℝ) : Prop :=
  θ ∈ Set.Ico (1 / 2 : ℝ) 1 ∧
    ∃ U ∈ 𝓝 x₀, ∃ η > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ x ∈ U, 0 < |f x - f x₀| → |f x - f x₀| < η → c * |f x - f x₀| ^ θ ≤ ‖gradient f x‖

/-- Characterization of `HasSmoothLojasiewiczAt`. -/
@[simp, grind =]
lemma hasSmoothLojasiewiczAt_iff {f : E → ℝ} {x₀ : E} {θ : ℝ} :
    HasSmoothLojasiewiczAt f x₀ θ ↔
      θ ∈ Set.Ico (1 / 2 : ℝ) 1 ∧
        ∃ U ∈ 𝓝 x₀, ∃ η > (0 : ℝ), ∃ c > (0 : ℝ),
          ∀ x ∈ U, 0 < |f x - f x₀| → |f x - f x₀| < η → c * |f x - f x₀| ^ θ ≤ ‖gradient f x‖ := by
  rfl

/-- Łojasiewicz condition on the critical set: `f` satisfies `HasSmoothLojasiewiczAt` at every
point `xStar ∈ critSet f` for some exponent `θ ∈ [1/2, 1)`. -/
def HasLojasiewiczOnCrit (f : E → ℝ) : Prop :=
  ∀ xStar ∈ critSet f, ∃ θ ∈ Set.Ico (1 / 2 : ℝ) 1, HasSmoothLojasiewiczAt f xStar θ

/-- Characterization of `HasLojasiewiczOnCrit`. -/
@[simp, grind =]
lemma hasLojasiewiczOnCrit_iff {f : E → ℝ} :
    HasLojasiewiczOnCrit f ↔
      ∀ xStar ∈ critSet f, ∃ θ ∈ Set.Ico (1 / 2 : ℝ) 1, HasSmoothLojasiewiczAt f xStar θ := by
  rfl

/-- Equivalence bridge between `HasSmoothLojasiewiczAt` and the canonical variational-analysis
`VariationalAnalysis.HasTwoSidedLojasiewiczAt` predicate for `C^1` functions. -/
theorem hasSmoothLojasiewiczAt_iff_hasTwoSidedLojasiewiczAt {f : E → ℝ}
    (hf : ContDiff ℝ 1 f) {x₀ : E} {θ : ℝ} (hθ : θ ∈ Set.Ico (1 / 2 : ℝ) 1) :
    HasSmoothLojasiewiczAt f x₀ θ ↔
      VariationalAnalysis.HasTwoSidedLojasiewiczAt (fun x ↦ (f x : EReal)) x₀ θ := by
  have hθ0 : θ ∈ Set.Ico (0 : ℝ) 1 := ⟨le_trans (by norm_num) hθ.1, hθ.2⟩
  rw [hasSmoothLojasiewiczAt_iff,
    VariationalAnalysis.hasTwoSidedLojasiewiczAt_iff_exists_rpow_le_norm]
  constructor
  · rintro ⟨_, U, hU, η, hη, c, hc, hkl⟩
    refine ⟨hθ0, EReal.coe_ne_bot _, EReal.coe_ne_top _, U, hU, η, hη, c, hc, ?_⟩
    intro y hy _ _ hpos hlt ξ hξ
    rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hf.contDiffAt,
      Set.mem_singleton_iff] at hξ
    rw [hξ, ← TauCeti.norm_gradient_eq_norm_fderiv]
    exact hkl y hy hpos hlt
  · rintro ⟨_, _, _, U, hU, η, hη, c, hc, hkl⟩
    refine ⟨hθ, U, hU, η, hη, c, hc, fun x hx hpos hlt ↦ ?_⟩
    have hmem : fderiv ℝ f x ∈ VariationalAnalysis.limitingSubdiff (fun y ↦ (f y : EReal)) x := by
      rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hf.contDiffAt]
      exact Set.mem_singleton _
    have hbound := hkl x hx (EReal.coe_ne_bot _) (EReal.coe_ne_top _) hpos hlt (fderiv ℝ f x) hmem
    simpa [TauCeti.norm_gradient_eq_norm_fderiv] using hbound

/-- Every `L`-Lipschitz-gradient function `f` is `C^1` (`ContDiff ℝ 1 f`). -/
theorem contDiff_one_of_hasLipschitzGrad {L : ℝ} {f : E → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) :
    ContDiff ℝ 1 f := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hf.hasFDerivAt x).differentiableAt, ?_⟩
  have hfd : fderiv ℝ f = fun x ↦ (InnerProductSpace.toDual ℝ E) (gradient f x) := by
    ext x v
    exact (hf.hasFDerivAt x).fderiv ▸ rfl
  rw [hfd]
  exact (InnerProductSpace.toDual ℝ E).continuous.comp hf.continuous_grad

end ObjectivesAndKL

section AuxZ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Auxiliary interpolation sequence `z^k = (1 / (1 - λ)) x^k - (λ / (1 - λ)) x^{k-1}`
(`def:z`). -/
def auxZ (lam : ℝ) (x : ℕ → E) (k : ℕ) : E :=
  (1 - lam)⁻¹ • x k - (lam / (1 - lam)) • x (k - 1)

/-- Definitional unfolding of `auxZ`. -/
lemma auxZ_def (lam : ℝ) (x : ℕ → E) (k : ℕ) :
    auxZ lam x k = (1 - lam)⁻¹ • x k - (lam / (1 - lam)) • x (k - 1) := by
  rfl

/-- When `λ = 0`, `auxZ 0 x k` simplifies to `x k`. -/
@[simp, grind =]
lemma auxZ_zero (x : ℕ → E) (k : ℕ) : auxZ 0 x k = x k := by
  simp [auxZ_def]

/-- At `k = 1`, when `x 1 = x 0` and `λ ≠ 1`, `auxZ lam x 1 = x 1`. -/
lemma auxZ_one_of_init {lam : ℝ} (hlam : lam ≠ 1) {x : ℕ → E} (hinit : x 1 = x 0) :
    auxZ lam x 1 = x 1 := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
  rw [auxZ_def, Nat.sub_self, ← hinit, ← sub_smul,
    show (1 - lam)⁻¹ - lam / (1 - lam) = 1 by field_simp [h1], one_smul]

/-- Fundamental identity `z^k - x^k = (λ / (1 - λ)) (x^k - x^{k-1})` (`eq:lem-iter-bound-z-x`). -/
lemma auxZ_sub_self {lam : ℝ} (hlam : lam ≠ 1) (x : ℕ → E) (k : ℕ) :
    auxZ lam x k - x k = (lam / (1 - lam)) • (x k - x (k - 1)) := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
  have hcoeff : (1 - lam)⁻¹ - 1 = lam / (1 - lam) := by
    field_simp [h1]
    ring
  rw [auxZ_def]
  calc (1 - lam)⁻¹ • x k - (lam / (1 - lam)) • x (k - 1) - x k
      = ((1 - lam)⁻¹ - 1) • x k - (lam / (1 - lam)) • x (k - 1) := by module
    _ = (lam / (1 - lam)) • (x k - x (k - 1)) := by
        rw [hcoeff]
        module

/-- Scaled identity `(1 - λ)(z^k - x^k) = λ(x^k - x^{k-1})`. -/
lemma one_sub_smul_auxZ_sub_self {lam : ℝ} (hlam : lam ≠ 1) (x : ℕ → E) (k : ℕ) :
    (1 - lam) • (auxZ lam x k - x k) = lam • (x k - x (k - 1)) := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
  rw [auxZ_sub_self hlam x k, smul_smul, mul_div_cancel₀ _ h1]

end AuxZ

section AuxZSGDM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- One-step `auxZ` recurrence for `IsSGDMSeq`:
`z^{k+1} = z^k - (α_k / (1 - λ)) g^k` (`eq:lem-iter-bound-z-x`). -/
lemma IsSGDMSeq.auxZ_succ {f : E → ℝ} {lam nu : ℝ} (hlam : lam ≠ 1) {α : ℕ → ℝ} {x e : ℕ → E}
    (hx : IsSGDMSeq f lam nu α x e) {k : ℕ} (hk : 1 ≤ k) :
    auxZ lam x (k + 1) = auxZ lam x k - (α k / (1 - lam)) • sgdmGrad f nu x k (e k) := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
  have hstep := hx.2 k hk
  rw [auxZ_def, Nat.add_sub_cancel, hstep, auxZ_def]
  have h1coeff : (1 - lam)⁻¹ + (1 - lam)⁻¹ * lam - lam / (1 - lam) = (1 - lam)⁻¹ := by
    field_simp [h1]
    ring
  have h2coeff : (1 - lam)⁻¹ * lam = lam / (1 - lam) := by ring
  have h3coeff : (1 - lam)⁻¹ * α k = α k / (1 - lam) := by ring
  calc (1 - lam)⁻¹ • (x k - α k • sgdmGrad f nu x k (e k) + lam • (x k - x (k - 1))) -
        (lam / (1 - lam)) • x k
      = ((1 - lam)⁻¹ + (1 - lam)⁻¹ * lam - lam / (1 - lam)) • x k -
          ((1 - lam)⁻¹ * lam) • x (k - 1) - ((1 - lam)⁻¹ * α k) • sgdmGrad f nu x k (e k) := by
          module
    _ = (1 - lam)⁻¹ • x k - (lam / (1 - lam)) • x (k - 1) -
          (α k / (1 - lam)) • sgdmGrad f nu x k (e k) := by
          rw [h1coeff, h2coeff, h3coeff]

/-- Multi-step `auxZ` telescoping for `IsSGDMSeq`: for `1 ≤ m ≤ ℓ`,
`(1 - λ)(z^ℓ - z^m) = -∑ i ∈ Finset.Ico m ℓ, α_i g^i` (`eq:recursion-z`). -/
lemma IsSGDMSeq.one_sub_smul_auxZ_sub {f : E → ℝ} {lam nu : ℝ} (hlam : lam ≠ 1)
    {α : ℕ → ℝ} {x e : ℕ → E} (hx : IsSGDMSeq f lam nu α x e)
    {m ℓ : ℕ} (hm : 1 ≤ m) (hmℓ : m ≤ ℓ) :
    (1 - lam) • (auxZ lam x ℓ - auxZ lam x m) =
      -∑ i ∈ Finset.Ico m ℓ, α i • sgdmGrad f nu x i (e i) := by
  have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
  induction ℓ, hmℓ using Nat.le_induction with
  | base => simp
  | succ j hmj ih =>
    have hj1 : 1 ≤ j := hm.trans hmj
    have hsucc := hx.auxZ_succ hlam hj1
    have hsplit : auxZ lam x (j + 1) - auxZ lam x m =
        (auxZ lam x j - auxZ lam x m) - (α j / (1 - lam)) • sgdmGrad f nu x j (e j) := by
      rw [hsucc]; abel
    rw [hsplit, smul_sub, ih, smul_smul, mul_div_cancel₀ _ h1, Finset.sum_Ico_succ_top hmj,
      neg_add_rev]
    abel

end AuxZSGDM

section BlockAndMeritBase

variable {E : Type*} [NormedAddCommGroup E]

/-- Block maximum norm `max_{ℓ ∈ (m, n]} ‖x^ℓ - x^m‖` (zero when `n ≤ m`). -/
def blockMaxNorm (x : ℕ → E) (m n : ℕ) : ℝ :=
  if h : (Finset.Ioc m n).Nonempty then (Finset.Ioc m n).sup' h fun ℓ ↦ ‖x ℓ - x m‖ else 0

/-- Expansion of `blockMaxNorm` when `m < n`. -/
lemma blockMaxNorm_of_lt (x : ℕ → E) {m n : ℕ} (hmn : m < n) :
    blockMaxNorm x m n =
      (Finset.Ioc m n).sup' (Finset.nonempty_Ioc.mpr hmn) fun ℓ ↦ ‖x ℓ - x m‖ := by
  simp [blockMaxNorm, Finset.nonempty_Ioc.mpr hmn]

/-- Nonnegativity of `blockMaxNorm`. -/
lemma blockMaxNorm_nonneg (x : ℕ → E) (m n : ℕ) : 0 ≤ blockMaxNorm x m n := by
  by_cases h : (Finset.Ioc m n).Nonempty
  · simp only [blockMaxNorm, h, ↓reduceDIte]
    exact (norm_nonneg _).trans (Finset.le_sup' (fun ℓ ↦ ‖x ℓ - x m‖) h.choose_spec)
  · simp [blockMaxNorm, h]

/-- Member bound: `‖x^ℓ - x^m‖ ≤ blockMaxNorm x m n` for `ℓ ∈ Finset.Ioc m n`. -/
lemma norm_sub_le_blockMaxNorm (x : ℕ → E) {m n ℓ : ℕ} (hℓ : ℓ ∈ Finset.Ioc m n) :
    ‖x ℓ - x m‖ ≤ blockMaxNorm x m n := by
  have hne : (Finset.Ioc m n).Nonempty := ⟨ℓ, hℓ⟩
  simp only [blockMaxNorm, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun j ↦ ‖x j - x m‖) hℓ

/-- Upper bound for `blockMaxNorm x m n` when `m < n`. -/
lemma blockMaxNorm_le (x : ℕ → E) {m n : ℕ} (hmn : m < n) {B : ℝ}
    (hB : ∀ ℓ ∈ Finset.Ioc m n, ‖x ℓ - x m‖ ≤ B) :
    blockMaxNorm x m n ≤ B := by
  rw [blockMaxNorm_of_lt x hmn]
  exact Finset.sup'_le _ _ hB

end BlockAndMeritBase

section WindowDiamAndMerit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Time-window diameter `d_k = max(max_{ℓ ∈ Γ_k} ‖x^ℓ - x^{γ_k}‖, max_{ℓ ∈ Γ_k} ‖z^ℓ - z^{γ_k}‖)`
(`def:d`). -/
def windowDiam (α : ℕ → ℝ) (T lam : ℝ) (x : ℕ → E) (k : ℕ) : ℝ :=
  max (blockMaxNorm x (windowIndex α T k) (windowIndex α T (k + 1)))
    (blockMaxNorm (auxZ lam x) (windowIndex α T k) (windowIndex α T (k + 1)))

/-- Definitional unfolding of `windowDiam`. -/
lemma windowDiam_def (α : ℕ → ℝ) (T lam : ℝ) (x : ℕ → E) (k : ℕ) :
    windowDiam α T lam x k =
      max (blockMaxNorm x (windowIndex α T k) (windowIndex α T (k + 1)))
        (blockMaxNorm (auxZ lam x) (windowIndex α T k) (windowIndex α T (k + 1))) := by
  rfl

/-- Nonnegativity of `windowDiam`. -/
lemma windowDiam_nonneg (α : ℕ → ℝ) (T lam : ℝ) (x : ℕ → E) (k : ℕ) :
    0 ≤ windowDiam α T lam x k :=
  le_max_of_le_left (blockMaxNorm_nonneg x _ _)

/-- Member bound on `x`: `‖x^ℓ - x^{γ_k}‖ ≤ d_k` for `ℓ ∈ windowSet α T k`. -/
lemma norm_sub_windowIndex_le_windowDiam (α : ℕ → ℝ) (T lam : ℝ) (x : ℕ → E) {k ℓ : ℕ}
    (hℓ : ℓ ∈ windowSet α T k) :
    ‖x ℓ - x (windowIndex α T k)‖ ≤ windowDiam α T lam x k := by
  rw [mem_windowSet_iff] at hℓ
  exact (norm_sub_le_blockMaxNorm x (Finset.mem_Ioc.mpr hℓ)).trans (le_max_left _ _)

/-- Member bound on `z`: `‖z^ℓ - z^{γ_k}‖ ≤ d_k` for `ℓ ∈ windowSet α T k`. -/
lemma norm_auxZ_sub_windowIndex_le_windowDiam (α : ℕ → ℝ) (T lam : ℝ) (x : ℕ → E) {k ℓ : ℕ}
    (hℓ : ℓ ∈ windowSet α T k) :
    ‖auxZ lam x ℓ - auxZ lam x (windowIndex α T k)‖ ≤ windowDiam α T lam x k := by
  rw [mem_windowSet_iff] at hℓ
  exact (norm_sub_le_blockMaxNorm (auxZ lam x) (Finset.mem_Ioc.mpr hℓ)).trans (le_max_right _ _)

end WindowDiamAndMerit

section MeritScalarAndGrad

/-- Merit weight parameter `ζ := 3L / (1 - λ)` (`def:merit`). -/
def meritZeta (L lam : ℝ) : ℝ :=
  3 * L / (1 - lam)

/-- Definitional unfolding of `meritZeta`. -/
lemma meritZeta_def (L lam : ℝ) : meritZeta L lam = 3 * L / (1 - lam) := by
  rfl

/-- Positivity of `meritZeta L lam` for `L > 0` and `lam < 1`. -/
lemma meritZeta_pos {L lam : ℝ} (hL : 0 < L) (hlam : lam < 1) : 0 < meritZeta L lam :=
  div_pos (mul_pos (by norm_num) hL) (sub_pos.mpr hlam)

section MeritReal

variable {E : Type*} [NormedAddCommGroup E]

/-- Lyapunov merit function `ℳ(x, z) = f(z) + ζ‖z - x‖^2` with `ζ = 3L / (1 - λ)` (`def:merit`). -/
def merit (f : E → ℝ) (L lam : ℝ) (x z : E) : ℝ :=
  f z + meritZeta L lam * ‖z - x‖ ^ 2

/-- Definitional unfolding of `merit`. -/
lemma merit_def (f : E → ℝ) (L lam : ℝ) (x z : E) :
    merit f L lam x z = f z + meritZeta L lam * ‖z - x‖ ^ 2 := by
  rfl

/-- On the diagonal `(x, x)`, `merit f L lam x x = f x`. -/
@[simp, grind =]
lemma merit_diag (f : E → ℝ) (L lam : ℝ) (x : E) : merit f L lam x x = f x := by
  simp [merit_def]

/-- Lower bound `fLow ≤ merit f L lam x z` when `0 < L`, `lam < 1`, and `∀ y, fLow ≤ f y`. -/
lemma merit_ge_of_lowerBounded {L fLow lam : ℝ} {f : E → ℝ} (hL : 0 < L) (hlam : lam < 1)
    (hlow : ∀ y : E, fLow ≤ f y) (x z : E) :
    fLow ≤ merit f L lam x z := by
  rw [merit_def]
  have hζ := (meritZeta_pos hL hlam).le
  have hterm : 0 ≤ meritZeta L lam * ‖z - x‖ ^ 2 := mul_nonneg hζ (sq_nonneg _)
  linarith [hlow z]

end MeritReal

section MeritGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Gradient vector `∇ℳ(x, z) = (2ζ(x - z), ∇f(z) + 2ζ(z - x))` in `WithLp 2 (E × E)`
(`def:merit`). -/
def meritGrad (f : E → ℝ) (L lam : ℝ) (x z : E) : WithLp 2 (E × E) :=
  WithLp.toLp 2
    ((2 * meritZeta L lam) • (x - z), gradient f z + (2 * meritZeta L lam) • (z - x))

/-- Definitional unfolding of `meritGrad`. -/
lemma meritGrad_def (f : E → ℝ) (L lam : ℝ) (x z : E) :
    meritGrad f L lam x z =
      WithLp.toLp 2
        ((2 * meritZeta L lam) • (x - z), gradient f z + (2 * meritZeta L lam) • (z - x)) := by
  rfl

/-- Norm squared of `meritGrad f L lam x z` in `WithLp 2 (E × E)`. -/
lemma norm_meritGrad_sq (f : E → ℝ) (L lam : ℝ) (x z : E) :
    ‖meritGrad f L lam x z‖ ^ 2 =
      4 * meritZeta L lam ^ 2 * ‖x - z‖ ^ 2 +
        ‖gradient f z + (2 * meritZeta L lam) • (z - x)‖ ^ 2 := by
  rw [meritGrad_def, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- First merit gradient bound `4ζ^2 ‖x - z‖^2 ≤ ‖∇ℳ(x, z)‖^2` (`grad-ineq`). -/
lemma four_meritZeta_sq_mul_norm_sq_le_norm_meritGrad_sq (f : E → ℝ) (L lam : ℝ) (x z : E) :
    4 * meritZeta L lam ^ 2 * ‖x - z‖ ^ 2 ≤ ‖meritGrad f L lam x z‖ ^ 2 := by
  rw [norm_meritGrad_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Second merit gradient bound `‖∇f(z)‖^2 ≤ 2‖∇ℳ(x, z)‖^2` (`grad-ineq`). -/
lemma norm_gradient_sq_le_two_mul_norm_meritGrad_sq (f : E → ℝ) (L lam : ℝ) (x z : E) :
    ‖gradient f z‖ ^ 2 ≤ 2 * ‖meritGrad f L lam x z‖ ^ 2 := by
  have htri : ‖gradient f z‖ ≤
      ‖gradient f z + (2 * meritZeta L lam) • (z - x)‖ + ‖(2 * meritZeta L lam) • (x - z)‖ := by
    have heq : gradient f z =
        (gradient f z + (2 * meritZeta L lam) • (z - x)) + (2 * meritZeta L lam) • (x - z) := by
      rw [add_assoc, ← smul_add]
      have hzx : (z - x) + (x - z) = 0 := by abel
      rw [hzx, smul_zero, add_zero]
    calc ‖gradient f z‖
        = ‖(gradient f z + (2 * meritZeta L lam) • (z - x)) + (2 * meritZeta L lam) • (x - z)‖ := by
          rw [← heq]
      _ ≤ _ := norm_add_le _ _
  have hsq : ‖gradient f z‖ ^ 2 ≤
      2 * (‖gradient f z + (2 * meritZeta L lam) • (z - x)‖ ^ 2 +
        ‖(2 * meritZeta L lam) • (x - z)‖ ^ 2) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖gradient f z + (2 * meritZeta L lam) • (z - x)‖ -
      ‖(2 * meritZeta L lam) • (x - z)‖)]
  rw [norm_meritGrad_sq]
  have hsmul : ‖(2 * meritZeta L lam) • (x - z)‖ ^ 2 = 4 * meritZeta L lam ^ 2 * ‖x - z‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  linarith [hsq, hsmul]

/-- Third merit gradient bound `‖∇ℳ(x, z)‖^2 ≤ 12ζ^2 ‖z - x‖^2 + 2‖∇f(z)‖^2` (`grad-ineq`). -/
lemma norm_meritGrad_sq_le (f : E → ℝ) (L lam : ℝ) (x z : E) :
    ‖meritGrad f L lam x z‖ ^ 2 ≤
      12 * meritZeta L lam ^ 2 * ‖z - x‖ ^ 2 + 2 * ‖gradient f z‖ ^ 2 := by
  have htri : ‖gradient f z + (2 * meritZeta L lam) • (z - x)‖ ≤
      ‖gradient f z‖ + ‖(2 * meritZeta L lam) • (z - x)‖ := norm_add_le _ _
  have hsq : ‖gradient f z + (2 * meritZeta L lam) • (z - x)‖ ^ 2 ≤
      2 * ‖gradient f z‖ ^ 2 + 2 * ‖(2 * meritZeta L lam) • (z - x)‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖gradient f z‖ - ‖(2 * meritZeta L lam) • (z - x)‖)]
  have hsmul : ‖(2 * meritZeta L lam) • (z - x)‖ ^ 2 = 4 * meritZeta L lam ^ 2 * ‖z - x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hsymm : ‖x - z‖ ^ 2 = ‖z - x‖ ^ 2 := by rw [norm_sub_rev]
  rw [norm_meritGrad_sq, hsymm]
  linarith [hsq, hsmul]

end MeritGrad

end MeritScalarAndGrad

section CanonicalWindowAndMeritAnchor

/-- Repaired first merit argument: `x k` when `lam ≠ 0`, and the lagged iterate `x (k - 1)` when
`lam = 0` so that `auxZ lam x k - meritFirst lam x k` captures `x k - x (k - 1)` across all
`lam ∈ [0, 1)`. -/
def meritFirst {E : Type*} (lam : ℝ) (x : ℕ → E) (k : ℕ) : E :=
  if lam = 0 then x (k - 1) else x k

/-- Definitional unfolding of `meritFirst`. -/
lemma meritFirst_def {E : Type*} (lam : ℝ) (x : ℕ → E) (k : ℕ) :
    meritFirst lam x k = if lam = 0 then x (k - 1) else x k := by
  rfl

/-- At `lam = 0`, `meritFirst 0 x k` equals `x (k - 1)`. -/
@[simp, grind =]
lemma meritFirst_zero {E : Type*} (x : ℕ → E) (k : ℕ) :
    meritFirst 0 x k = x (k - 1) := by
  simp [meritFirst]

/-- When `lam ≠ 0`, `meritFirst lam x k` equals `x k`. -/
lemma meritFirst_of_ne {E : Type*} {lam : ℝ} (hlam : lam ≠ 0) (x : ℕ → E) (k : ℕ) :
    meritFirst lam x k = x k :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hlam

/-- Canonical time-window length `(1 - lam) ^ 3 / (50 * L * (1 + 2 * nu) ^ 2)` used throughout the
global, iterate, and rate convergence analyses. -/
def canonicalWindow (L lam nu : ℝ) : ℝ :=
  (1 - lam) ^ 3 / (50 * L * (1 + 2 * nu) ^ 2)

/-- Definitional unfolding of `canonicalWindow`. -/
lemma canonicalWindow_def (L lam nu : ℝ) :
    canonicalWindow L lam nu = (1 - lam) ^ 3 / (50 * L * (1 + 2 * nu) ^ 2) := by
  rfl

/-- Positivity of `canonicalWindow L lam nu` for `0 < L`, `lam < 1`, and `0 ≤ nu`. -/
lemma canonicalWindow_pos {L lam nu : ℝ} (hL : 0 < L) (hlam : lam < 1) (hnu : 0 ≤ nu) :
    0 < canonicalWindow L lam nu := by
  rw [canonicalWindow_def]
  have h1 : 0 < 1 - lam := sub_pos.mpr hlam
  have h2 : 0 < 1 + 2 * nu := by linarith
  positivity

/-- `canonicalWindow L lam nu` belongs to the descent window interval
`Set.Ioc 0 ((1 - lam) ^ 3 / (50 * L * (1 + 2 * nu) ^ 2))`. -/
lemma canonicalWindow_mem_descentIoc {L lam nu : ℝ} (hL : 0 < L) (hlam : lam < 1) (hnu : 0 ≤ nu) :
    canonicalWindow L lam nu ∈
      Set.Ioc 0 ((1 - lam) ^ 3 / (50 * L * (1 + 2 * nu) ^ 2)) :=
  ⟨canonicalWindow_pos hL hlam hnu, by rw [canonicalWindow_def]⟩

/-- Any descent window `T ≤ (1 - lam) ^ 3 / (50 * L * (1 + 2 * nu) ^ 2)` also satisfies the
iterate-bound window condition `T ≤ (1 - lam) ^ 2 / (20 * L * (1 + 2 * nu))` when `0 ≤ lam < 1`,
`0 < L`, and `0 ≤ nu`. -/
lemma descentWindow_le_iterateWindow {L lam nu T : ℝ} (hL : 0 < L)
    (hlam : lam ∈ Set.Ico (0 : ℝ) 1) (hnu : 0 ≤ nu)
    (hT : T ≤ (1 - lam) ^ 3 / (50 * L * (1 + 2 * nu) ^ 2)) :
    T ≤ (1 - lam) ^ 2 / (20 * L * (1 + 2 * nu)) := by
  have h1lam_pos : 0 < 1 - lam := sub_pos.mpr hlam.2
  have h1lam_le1 : 1 - lam ≤ 1 := by linarith [hlam.1]
  have h1nu_ge1 : 1 ≤ 1 + 2 * nu := by linarith
  refine hT.trans ?_
  have hnum : (1 - lam) ^ 3 ≤ (1 - lam) ^ 2 := by
    nlinarith [sq_nonneg (1 - lam)]
  have hden : 20 * L * (1 + 2 * nu) ≤ 50 * L * (1 + 2 * nu) ^ 2 := by
    have hsq : 1 + 2 * nu ≤ (1 + 2 * nu) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsq hL.le]
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
    (div_le_div_of_nonneg_left (pow_nonneg h1lam_pos.le 2) (by positivity) hden)

end CanonicalWindowAndMeritAnchor

end Papers.arxiv_2405_16954
