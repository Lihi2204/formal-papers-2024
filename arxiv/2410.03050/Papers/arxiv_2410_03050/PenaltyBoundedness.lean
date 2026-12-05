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

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Papers.arxiv_2410_03050.PrimalStationarity
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-!
# Boundedness of Penalty Parameters Under LICQ and Second-Order Sufficiency

Boundedness of the penalty-parameter sequence $\{r_k\}$ for both the fixed-smoothing and
varying-smoothing inexact sharp augmented Lagrangian methods under standard Lean axioms, together
with standing-hypothesis bridges, Lagrange-multiplier uniqueness and convergence, a
first-principles primal-dual KKT error bound under LICQ and SSOSC, superlinear infeasibility decay
$\|h(x^{k+1})\| = o(\|h(x^k)\|)$, and concrete $\mathbb{R}^2$ executions.

## Main declarations

- **Standing hypotheses & bridges**: `IsInexactSmoothSeq`, `IsConvergentProjectedSeq`,
  `HasConstraintGradLICQ`, `hasConstraintGradLICQ_iff_injective_adjoint`,
  `hasConstraintGradLICQ_iff_hasLICQ`, `HasEqualitySSOSC`, `mem_activeKernel_equalityNLP_iff`,
  `hasEqualitySSOSC_iff`.
- **Multiplier uniqueness & convergence**: `eq_of_isNLPStationaryWith_of_licq`,
  `norm_grad_lagrangian_step_le`, `isBounded_lam_of_licq`,
  `existsUnique_multiplier_and_tendsto_of_licq`, `tendsto_lamBarSeq_of_licq`,
  `tendsto_lamBarSeq_of_hypotheses`,
  `exists_fixedSmoothSeq_not_tendsto_lamBar_without_stationarity`.
- **Primal-dual error bound & penalty boundedness**: `exists_kkt_primal_dual_error_bound`,
  `exists_seq_primal_dual_error_bound`, `varyingSmooth_t_succ_le_sqrt`, `tendsto_r_div_t_atTop`,
  `isLittleO_norm_h_succ`, `isBounded_r_of_hypotheses`, `fixedSmooth_isBounded_r_of_hypotheses`,
  `varyingSmooth_isBounded_r_of_hypotheses`, `exists_fixedSmoothSeq_joint_witness_fin2`,
  `exists_varyingSmoothSeq_joint_witness_fin2`, `exists_inexactSmoothSeq_joint_witness_fin2`.

## Source correspondence

Corresponds to `paper_ROMERO.tex` (`arXiv:2410.03050v1`),
Section 4 (`\label{boundingpenaltyparameter}`, lines 666–750):
- Standing hypotheses `(H1)`–`(H5)` (`\label{hip:1}`–`\label{hip:5}`, lines 670–676):
  `IsInexactSmoothSeq`, `IsConvergentProjectedSeq`, `nlpFeasibleSet`, `HasConstraintGradLICQ`,
  `HasEqualitySSOSC`, `multiplierBox`.
- Multiplier uniqueness (`\label{El multiplicador es único}`, lines 678–680) and convergence
  (`\label{gradL en (xnuevo, lambdanuevo) menor a epsilon}`, lines 682–713):
  `eq_of_isNLPStationaryWith_of_licq`, `norm_grad_lagrangian_step_le`, `isBounded_lam_of_licq`,
  `existsUnique_multiplier_and_tendsto_of_licq`, `tendsto_lamBarSeq_of_licq`.
- Primal-dual KKT error bound (`\label{acotación del paper de Damián y Solodov}`, lines 721–724)
  and penalty boundedness (`\label{norm de h(x(k+1)) debe ser o pequeño de h(xk)}`, lines 715–749):
  `exists_kkt_primal_dual_error_bound`, `exists_seq_primal_dual_error_bound`,
  `varyingSmooth_t_succ_le_sqrt`, `tendsto_r_div_t_atTop`, `isLittleO_norm_h_succ`,
  `isBounded_r_of_hypotheses`, `fixedSmooth_isBounded_r_of_hypotheses`,
  `varyingSmooth_isBounded_r_of_hypotheses`.

## Formalization Notes

In `paper_ROMERO.tex` (`arXiv:2410.03050v1`, lines 682–684), the
multiplier-convergence proposition lists `(H1)`, `(H2)`, `(H3)`, and `(H5)` while omitting `(H4)`,
which introduces $\bar{\lambda}$ as a Lagrange multiplier at $\bar{x}$ (used on line 708). Without
stationarity of $(\bar{x}, \bar{\lambda})$, an unrelated point in
$[\lambda_{\min}, \lambda_{\max}]^m$ need not equal $\lim_k \bar{\lambda}^k$
(`exists_fixedSmoothSeq_not_tendsto_lamBar_without_stationarity`); unconditional convergence under
`(H1)`–`(H3)` is given by `existsUnique_multiplier_and_tendsto_of_licq` and convergence to
$\bar{\lambda}$ under `IsNLPStationaryWith` by `tendsto_lamBarSeq_of_licq`.
-/

public section

namespace Papers.arxiv_2410_03050

open Asymptotics Filter Optimization Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

section HypothesesAndBridges
variable {n m : ℕ}
local notation "Rn" => EuclideanSpace ℝ (Fin n)
local notation "Rm" => EuclideanSpace ℝ (Fin m)

/-- Infinite sequence generated by either the fixed-smoothing or the varying-smoothing inexact
sharp augmented Lagrangian method. -/
def IsInexactSmoothSeq (f : Rn → ℝ) (h : Rn → Rm) (lamMin lamMax τ γ : ℝ)
    (ε s : ℕ → ℝ) (x : ℕ → Rn) (t r : ℕ → ℝ) (lam lamBar : ℕ → Rm) : Prop :=
  IsFixedSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBar ∨
    IsVaryingSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBar

/-- Definitional unfolding of `IsInexactSmoothSeq`. -/
theorem isInexactSmoothSeq_def (f : Rn → ℝ) (h : Rn → Rm) (lamMin lamMax τ γ : ℝ)
    (ε s : ℕ → ℝ) (x : ℕ → Rn) (t r : ℕ → ℝ) (lam lamBar : ℕ → Rm) :
    IsInexactSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBar =
      (IsFixedSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBar ∨
        IsVaryingSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBar) := by rfl

/-- Equivalence characterization of `IsInexactSmoothSeq`. -/
@[simp, grind =] theorem isInexactSmoothSeq_iff (f : Rn → ℝ) (h : Rn → Rm)
    (lamMin lamMax τ γ : ℝ) (ε s : ℕ → ℝ) (x : ℕ → Rn) (t r : ℕ → ℝ) (lam lamBar : ℕ → Rm) :
    IsInexactSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBar ↔
      IsFixedSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBar ∨
        IsVaryingSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBar := by rfl

/-- Primal convergence $x^k \to \bar{x}$ together with orthogonal multiplier-box projection
$\bar{\lambda}^{k+1} = P_{[\lambda_{\min}, \lambda_{\max}]^m}(\lambda^{k+1})$ for all $k$. -/
def IsConvergentProjectedSeq (lamMin lamMax : ℝ) (x : ℕ → Rn) (lam lamBarSeq : ℕ → Rm)
    (xBar : Rn) : Prop :=
  Tendsto x atTop (𝓝 xBar) ∧
    ∀ k, lamBarSeq (k + 1) = Metric.nearestPointProj (multiplierBox lamMin lamMax) (lam (k + 1))

/-- Definitional unfolding of `IsConvergentProjectedSeq`. -/
theorem isConvergentProjectedSeq_def (lamMin lamMax : ℝ) (x : ℕ → Rn)
    (lam lamBarSeq : ℕ → Rm) (xBar : Rn) :
    IsConvergentProjectedSeq lamMin lamMax x lam lamBarSeq xBar =
      (Tendsto x atTop (𝓝 xBar) ∧ ∀ k,
        lamBarSeq (k + 1) = Metric.nearestPointProj (multiplierBox lamMin lamMax) (lam (k + 1))) :=
  by rfl

/-- Equivalence characterization of `IsConvergentProjectedSeq`. -/
@[simp, grind =] theorem isConvergentProjectedSeq_iff (lamMin lamMax : ℝ) (x : ℕ → Rn)
    (lam lamBarSeq : ℕ → Rm) (xBar : Rn) :
    IsConvergentProjectedSeq lamMin lamMax x lam lamBarSeq xBar ↔
      Tendsto x atTop (𝓝 xBar) ∧ ∀ k,
        lamBarSeq (k + 1) = Metric.nearestPointProj (multiplierBox lamMin lamMax) (lam (k + 1)) :=
  by rfl

/-- Linear independence of the coordinate constraint gradients $\{\nabla h_i(\bar{x})\}_{i=1}^m$
in $\mathbb{R}^n$. -/
def HasConstraintGradLICQ (h : Rn → Rm) (xBar : Rn) : Prop :=
  LinearIndependent ℝ (fun i : Fin m ↦ ∇ (fun x ↦ h x i) xBar)

/-- Definitional unfolding of `HasConstraintGradLICQ`. -/
theorem hasConstraintGradLICQ_def (h : Rn → Rm) (xBar : Rn) :
    HasConstraintGradLICQ h xBar =
      LinearIndependent ℝ (fun i : Fin m ↦ ∇ (fun x ↦ h x i) xBar) := by rfl

/-- Equivalence characterization of `HasConstraintGradLICQ`. -/
@[simp, grind =] theorem hasConstraintGradLICQ_iff (h : Rn → Rm) (xBar : Rn) :
    HasConstraintGradLICQ h xBar ↔
      LinearIndependent ℝ (fun i : Fin m ↦ ∇ (fun x ↦ h x i) xBar) := by rfl

/-- At a differentiable point $\bar{x}$, linear independence of $\{\nabla h_i(\bar{x})\}_{i=1}^m$
is equivalent to injectivity of $(Dh(\bar{x}))^*$. -/
theorem hasConstraintGradLICQ_iff_injective_adjoint {h : Rn → Rm} {xBar : Rn}
    (hh : DifferentiableAt ℝ h xBar) :
    HasConstraintGradLICQ h xBar ↔ Function.Injective (fderiv ℝ h xBar).adjoint := by
  rw [hasConstraintGradLICQ_iff, Fintype.linearIndependent_iff, injective_iff_map_eq_zero]
  refine ⟨fun hli lam hzero ↦ PiLp.ext fun i ↦ ?_, fun hinj c hsum i ↦ ?_⟩
  · rw [adjoint_fderiv_eq_sum_gradient hh lam] at hzero; exact hli (fun j ↦ lam j) hzero i
  · have hadj : (fderiv ℝ h xBar).adjoint (WithLp.toLp 2 c) = 0 := by
      rw [adjoint_fderiv_eq_sum_gradient hh]; exact hsum
    exact congr_arg (fun w : Rm ↦ w i) (hinj (WithLp.toLp 2 c) hadj)

/-- Equivalence between `HasConstraintGradLICQ h xBar` and `NonlinearProgram.HasLICQ` on
`equalityNLP f h`. -/
theorem hasConstraintGradLICQ_iff_hasLICQ (f : Rn → ℝ) (h : Rn → Rm) (xBar : Rn) :
    HasConstraintGradLICQ h xBar ↔ (equalityNLP f h).HasLICQ xBar := by
  rw [hasConstraintGradLICQ_iff, (equalityNLP f h).hasLICQ_iff_gradient]
  let A := {j : Empty // (equalityNLP f h).ineqCon j xBar = 0}
  have : IsEmpty A := ⟨fun j ↦ isEmptyElim j.1⟩
  let e : Fin m ≃ Fin m ⊕ A := (Equiv.sumEmpty (Fin m) A).symm
  have hcomp : (Sum.elim (fun i : Fin m ↦ ∇ ((equalityNLP f h).eqCon i) xBar)
      (fun j : A ↦ ∇ ((equalityNLP f h).ineqCon j.1) xBar)) ∘ e =
      fun i : Fin m ↦ ∇ (fun x ↦ h x i) xBar := by ext i; simp [e, equalityNLP_eqCon]
  rw [← hcomp, linearIndependent_equiv e]

/-- Second-order sufficient optimality condition at $\bar{x}$ with Lagrange multiplier
$\bar{\lambda} \in \mathbb{R}^m$ for $\min \{f(x) \mid h(x) = 0\}$. -/
def HasEqualitySSOSC (f : Rn → ℝ) (h : Rn → Rm) (xBar : Rn) (lamBar : Rm) : Prop :=
  (equalityNLP f h).IsKKTPoint xBar (fun i ↦ -lamBar i) isEmptyElim ∧
    (equalityNLP f h).HasSSOSC xBar (fun i ↦ -lamBar i) isEmptyElim

/-- Definitional unfolding of `HasEqualitySSOSC`. -/
theorem hasEqualitySSOSC_def (f : Rn → ℝ) (h : Rn → Rm) (xBar : Rn) (lamBar : Rm) :
    HasEqualitySSOSC f h xBar lamBar =
      ((equalityNLP f h).IsKKTPoint xBar (fun i ↦ -lamBar i) isEmptyElim ∧
        (equalityNLP f h).HasSSOSC xBar (fun i ↦ -lamBar i) isEmptyElim) := by rfl

/-- Equivalence of `HasEqualitySSOSC` with `IsKKTPoint` and `HasSSOSC` on `equalityNLP f h`. -/
@[simp, grind =] theorem hasEqualitySSOSC_iff_kkt_ssosc (f : Rn → ℝ) (h : Rn → Rm)
    (xBar : Rn) (lamBar : Rm) :
    HasEqualitySSOSC f h xBar lamBar ↔
      (equalityNLP f h).IsKKTPoint xBar (fun i ↦ -lamBar i) isEmptyElim ∧
        (equalityNLP f h).HasSSOSC xBar (fun i ↦ -lamBar i) isEmptyElim := by rfl

/-- For a differentiable constraint map $h$, the active constraint kernel of `equalityNLP f h` at
$\bar{x}$ is $\ker Dh(\bar{x})$. -/
theorem mem_activeKernel_equalityNLP_iff (f : Rn → ℝ) {h : Rn → Rm} {xBar d : Rn}
    (hh : DifferentiableAt ℝ h xBar) :
    d ∈ (equalityNLP f h).activeKernel xBar ↔ fderiv ℝ h xBar d = 0 := by
  rw [NonlinearProgram.mem_activeKernel_iff]
  have hcoord : ∀ i : Fin m,
      fderiv ℝ ((equalityNLP f h).eqCon i) xBar d = (fderiv ℝ h xBar d) i := fun i ↦ by
    rw [equalityNLP_eqCon]
    exact DFunLike.congr_fun
      (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp xBar hh.hasFDerivAt).fderiv) d
  simp only [hcoord, IsEmpty.forall_iff, and_true]
  exact ⟨fun hd ↦ PiLp.ext fun i ↦ by simpa using hd i, fun hd i ↦ by simp [hd]⟩

/-- Explicit characterization of `HasEqualitySSOSC` via `IsNLPStationaryWith` and positive
definiteness of the second Fréchet derivative of `nlpLagrangian` on $\ker Dh(\bar{x})$. -/
theorem hasEqualitySSOSC_iff {f : Rn → ℝ} {h : Rn → Rm} {xBar : Rn}
    (hf : DifferentiableAt ℝ f xBar) (hh : DifferentiableAt ℝ h xBar) (lamBar : Rm) :
    HasEqualitySSOSC f h xBar lamBar ↔
      IsNLPStationaryWith f h xBar lamBar ∧
        ∀ d : Rn, fderiv ℝ h xBar d = 0 → d ≠ 0 →
          0 < fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ nlpLagrangian f h z lamBar) y) xBar d d := by
  rw [hasEqualitySSOSC_iff_kkt_ssosc, ← isNLPStationaryWith_iff_isKKTPoint hf hh lamBar,
    NonlinearProgram.hasSSOSC_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun d ↦ ?_
  rw [mem_activeKernel_equalityNLP_iff f hh, NonlinearProgram.lagrangianSecondDeriv_apply,
    show (fun z ↦ (equalityNLP f h).lagrangian z (fun i ↦ -lamBar i) isEmptyElim) =
      fun z ↦ nlpLagrangian f h z lamBar from funext fun z ↦ lagrangian_equalityNLP f h z lamBar]

end HypothesesAndBridges

section MultiplierConvergence
variable {n m : ℕ}
local notation "Rn" => EuclideanSpace ℝ (Fin n)
local notation "Rm" => EuclideanSpace ℝ (Fin m)

/-- Under linear independence of the constraint gradients at $\bar{x}$, the Lagrange multiplier
associated with $\bar{x}$ is unique. -/
theorem eq_of_isNLPStationaryWith_of_licq {f : Rn → ℝ} {h : Rn → Rm} {xBar : Rn}
    {lam₁ lam₂ : Rm} (hf : DifferentiableAt ℝ f xBar) (hh : DifferentiableAt ℝ h xBar)
    (hlicq : HasConstraintGradLICQ h xBar)
    (h₁ : IsNLPStationaryWith f h xBar lam₁) (h₂ : IsNLPStationaryWith f h xBar lam₂) :
    lam₁ = lam₂ := by
  rw [isNLPStationaryWith_iff_gradient hf hh] at h₁ h₂
  exact (hasConstraintGradLICQ_iff_injective_adjoint hh).1 hlicq
    (add_left_cancel (h₁.1.trans h₂.1.symm))

private lemma inexactSmoothSeq_common {f : Rn → ℝ} {h : Rn → Rm}
    {lamMin lamMax τ γ : ℝ} {ε s : ℕ → ℝ} {x : ℕ → Rn} {t r : ℕ → ℝ} {lam lamBarSeq : ℕ → Rm}
    (hseq : IsInexactSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBarSeq) :
    lamMin < lamMax ∧ 0 < τ ∧ τ < 1 ∧ 1 < γ ∧ 0 < r 0 ∧ Antitone ε ∧ Tendsto ε atTop (𝓝 0) ∧
      (∀ k, 0 < s k) ∧ Bornology.IsBounded (Set.range s) ∧
      (∀ k, lamBarSeq k ∈ multiplierBox lamMin lamMax) ∧ (∀ k, 0 < t (k + 1)) ∧
      (∀ k, lam (k + 1) = lamBarSeq k + (r k / t (k + 1)) • h (x (k + 1))) ∧
      (∀ k, r (k + 1) = if ‖h (x (k + 1))‖ ≤ τ * ‖h (x k)‖ then r k else γ * r k) := by
  rw [isInexactSmoothSeq_iff, isFixedSmoothSeq_def, isVaryingSmoothSeq_def] at hseq
  rcases hseq with
    ⟨hlu, hτ0, hτ1, hγ, _, hr0, hεa, hεt, hs0, hsb, hbox, ht, _, hlam, hr⟩ |
    ⟨hlu, hτ0, hτ1, hγ, _, hr0, hεa, hεt, hs0, hsb, hbox, ht, _, hlam, hr⟩
  · exact ⟨hlu, hτ0, hτ1, hγ, hr0, hεa, hεt, hs0, hsb, hbox, fun k ↦ by
      rw [ht k]; exact Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_pos (hs0 k))), hlam, hr⟩
  · exact ⟨hlu, hτ0, hτ1, hγ, hr0, hεa, hεt, hs0, hsb, hbox, ht, hlam, hr⟩

/-- At every iteration of either inexact smoothing algorithm, the primal Lagrangian gradient at
$(x^{k+1}, \lambda^{k+1})$ has norm at most $\varepsilon_k$. -/
theorem norm_grad_lagrangian_step_le {f : Rn → ℝ} {h : Rn → Rm}
    {lamMin lamMax τ γ : ℝ} {ε s : ℕ → ℝ} {x : ℕ → Rn} {t r : ℕ → ℝ}
    {lam lamBarSeq : ℕ → Rm} (hf : Differentiable ℝ f) (hh : Differentiable ℝ h)
    (hseq : IsInexactSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBarSeq) (k : ℕ) :
    ‖∇ f (x (k + 1)) + (fderiv ℝ h (x (k + 1))).adjoint (lam (k + 1))‖ ≤ ε k := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, htpos, hlam, _⟩ := inexactSmoothSeq_common hseq
  have hprimal :
      ‖smoothAugLagPrimalGrad f h (lamBarSeq k) (r k) (x (k + 1)) (t (k + 1))‖ ≤ ε k := by
    rw [isInexactSmoothSeq_iff, isFixedSmoothSeq_def, isVaryingSmoothSeq_def] at hseq
    rcases hseq with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hgrad, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, hgrad, _, _⟩
    · exact hgrad k
    · exact norm_smoothAugLagPrimalGrad_le_of_norm_gradient_barrierAugLagReal_le
        (hf (x (k + 1))) (hh (x (k + 1))) (lamBarSeq k) (r k) (s k) (htpos k) (hgrad k)
  rwa [smoothAugLagPrimalGrad_eq (hf (x (k + 1))) (hh (x (k + 1))) (lamBarSeq k) (r k) (htpos k),
    ← hlam k] at hprimal

private lemma continuous_gradient_of_contDiff {g : Rn → ℝ} (hg : ContDiff ℝ 1 g) :
    Continuous (fun x ↦ ∇ g x) :=
  (InnerProductSpace.toDual ℝ Rn).symm.continuous.comp (hg.continuous_fderiv one_ne_zero)

private lemma tendsto_adjoint_fderiv_apply {h : Rn → Rm} (hh : ContDiff ℝ 1 h)
    {y : ℕ → Rn} {xBar : Rn} {w : ℕ → Rm} {wBar : Rm}
    (hy : Tendsto y atTop (𝓝 xBar)) (hw : Tendsto w atTop (𝓝 wBar)) :
    Tendsto (fun k ↦ (fderiv ℝ h (y k)).adjoint (w k)) atTop
      (𝓝 ((fderiv ℝ h xBar).adjoint wBar)) :=
  isBoundedBilinearMap_apply.continuous.tendsto ((fderiv ℝ h xBar).adjoint, wBar) |>.comp
    (((ContinuousLinearMap.adjoint.continuous.comp
      (hh.continuous_fderiv one_ne_zero)).tendsto xBar |>.comp hy).prodMk_nhds hw)

private lemma exists_strictMono_of_forall_ge {P : ℕ → ℕ → Prop}
    (hex : ∀ (j N : ℕ), ∃ k ≥ N, P j k) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, P j (φ j) := by
  choose nextIdx hge hp using hex
  let φ : ℕ → ℕ := fun j ↦ Nat.recOn j (nextIdx 0 0) fun m prev ↦ nextIdx (m + 1) (prev + 1)
  exact ⟨φ, strictMono_nat_of_lt_succ fun j ↦ hge (j + 1) (φ j + 1),
    fun j ↦ Nat.casesOn j (hp 0 0) fun m ↦ hp (m + 1) (φ m + 1)⟩

/-- Under $C^1$ regularity, primal convergence, and LICQ at $\bar{x}$, the multiplier sequence
$\{\lambda^k\}$ generated by either inexact smoothing algorithm is bounded. -/
theorem isBounded_lam_of_licq {f : Rn → ℝ} {h : Rn → Rm}
    {lamMin lamMax τ γ : ℝ} {ε s : ℕ → ℝ} {x : ℕ → Rn} {t r : ℕ → ℝ}
    {lam lamBarSeq : ℕ → Rm} {xBar : Rn} (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h)
    (hseq : IsInexactSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBarSeq)
    (hconv : IsConvergentProjectedSeq lamMin lamMax x lam lamBarSeq xBar)
    (hlicq : HasConstraintGradLICQ h xBar) :
    Bornology.IsBounded (Set.range lam) := by
  have hsucc_bdd : Bornology.IsBounded (Set.range fun k ↦ lam (k + 1)) := by
    by_contra hunbdd
    obtain ⟨_, _, _, _, _, _, hε_tend, _, _, _, _, _, _⟩ := inexactSmoothSeq_common hseq
    obtain ⟨φ, hφ_mono, hφ_gt⟩ := exists_strictMono_of_forall_ge
      (P := fun j k ↦ (j + 1 : ℝ) < ‖lam (k + 1)‖) fun j N ↦ by
        by_contra! hle
        have hfin := ((Set.finite_lt_nat N).image fun k ↦ lam (k + 1)).isBounded
        have htail : Bornology.IsBounded ((fun k ↦ lam (k + 1)) '' Set.Ici N) :=
          isBounded_iff_forall_norm_le.2 ⟨j + 1, by rintro _ ⟨k, hk, rfl⟩; exact hle k hk⟩
        exact hunbdd ((hfin.union htail).subset fun y ⟨k, hk⟩ ↦
          (lt_or_ge k N).elim (fun h ↦ .inl ⟨k, h, hk⟩) (fun h ↦ .inr ⟨k, h, hk⟩))
    let u : ℕ → Rm := fun j ↦ ‖lam (φ j + 1)‖⁻¹ • lam (φ j + 1)
    obtain ⟨lamTilde, hTilde_mem, ψ, hψ_mono, hu_tend⟩ :=
      (isCompact_sphere (0 : Rm) 1).tendsto_subseq (x := u) fun j ↦ by
        simp [u, norm_smul, inv_mul_cancel₀ (by linarith [hφ_gt j] : ‖lam (φ j + 1)‖ ≠ 0)]
    let κ : ℕ → ℕ := fun j ↦ φ (ψ j)
    have hκ_mono : StrictMono κ := hφ_mono.comp hψ_mono
    have hinv_zero : Tendsto (fun j ↦ ‖lam (κ j + 1)‖⁻¹) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ inv_nonneg.2 (norm_nonneg _))
        (fun j ↦ by simpa [one_div] using inv_anti₀ (by positivity) (hφ_gt (ψ j)).le)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop)
    have hx_sub := ((tendsto_add_atTop_iff_nat 1).2 hconv.1).comp hκ_mono.tendsto_atTop
    have hgf_sub : Tendsto (fun j ↦ ‖lam (κ j + 1)‖⁻¹ • ∇ f (x (κ j + 1))) atTop (𝓝 0) := by
      simpa using hinv_zero.smul ((continuous_gradient_of_contDiff hf).tendsto xBar |>.comp hx_sub)
    have hlhs_tend : Tendsto (fun j ↦ ‖‖lam (κ j + 1)‖⁻¹ • ∇ f (x (κ j + 1)) +
        (fderiv ℝ h (x (κ j + 1))).adjoint (u (ψ j))‖) atTop
        (𝓝 ‖(fderiv ℝ h xBar).adjoint lamTilde‖) := by
      simpa using (hgf_sub.add (tendsto_adjoint_fderiv_apply hh hx_sub hu_tend)).norm
    have hrhs_zero : Tendsto (fun j ↦ ‖lam (κ j + 1)‖⁻¹ * ε (κ j)) atTop (𝓝 0) := by
      simpa using hinv_zero.mul (hε_tend.comp hκ_mono.tendsto_atTop)
    have hle_zero : ‖(fderiv ℝ h xBar).adjoint lamTilde‖ ≤ 0 :=
      le_of_tendsto_of_tendsto hlhs_tend hrhs_zero (Eventually.of_forall fun j ↦ by
        have hstep := norm_grad_lagrangian_step_le (hf.differentiable one_ne_zero)
          (hh.differentiable one_ne_zero) hseq (κ j)
        have hmul := mul_le_mul_of_nonneg_left hstep (inv_nonneg.2 (norm_nonneg (lam (κ j + 1))))
        have hpull : ‖‖lam (κ j + 1)‖⁻¹ • ∇ f (x (κ j + 1)) +
            (fderiv ℝ h (x (κ j + 1))).adjoint (u (ψ j))‖ = ‖lam (κ j + 1)‖⁻¹ *
            ‖∇ f (x (κ j + 1)) + (fderiv ℝ h (x (κ j + 1))).adjoint (lam (κ j + 1))‖ := by
          change ‖‖lam (κ j + 1)‖⁻¹ • ∇ f (x (κ j + 1)) +
            (fderiv ℝ h (x (κ j + 1))).adjoint (‖lam (κ j + 1)‖⁻¹ • lam (κ j + 1))‖ = _
          rw [map_smul, ← smul_add, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
        exact hpull.trans_le hmul)
    have hadj_eq : (fderiv ℝ h xBar).adjoint lamTilde = 0 :=
      norm_eq_zero.1 (le_antisymm hle_zero (norm_nonneg _))
    have hTilde_zero : lamTilde = 0 := (hasConstraintGradLICQ_iff_injective_adjoint
      (hh.differentiable one_ne_zero xBar)).1 hlicq (by rw [hadj_eq, map_zero])
    rw [Metric.mem_sphere, hTilde_zero, dist_self] at hTilde_mem; norm_num at hTilde_mem
  refine (hsucc_bdd.insert (lam 0)).subset ?_
  rintro _ ⟨_ | k, rfl⟩ <;> [exact Set.mem_insert _ _; exact Set.mem_insert_of_mem _ ⟨k, rfl⟩]

/-- Under primal convergence with multiplier-box projection, feasibility of $\bar{x}$, and LICQ,
there exists a unique Lagrange multiplier $\lambda^*$ at $\bar{x}$, $\lambda^k \to \lambda^*$, and
$\bar{\lambda}^k \to P_{[\lambda_{\min}, \lambda_{\max}]^m}(\lambda^*)$. -/
theorem existsUnique_multiplier_and_tendsto_of_licq {f : Rn → ℝ} {h : Rn → Rm}
    {lamMin lamMax τ γ : ℝ} {ε s : ℕ → ℝ} {x : ℕ → Rn} {t r : ℕ → ℝ}
    {lam lamBarSeq : ℕ → Rm} {xBar : Rn} (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h)
    (hseq : IsInexactSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBarSeq)
    (hconv : IsConvergentProjectedSeq lamMin lamMax x lam lamBarSeq xBar)
    (hfeas : xBar ∈ nlpFeasibleSet h) (hlicq : HasConstraintGradLICQ h xBar) :
    ∃ lamStar : Rm, IsNLPStationaryWith f h xBar lamStar ∧
      (∀ lam' : Rm, IsNLPStationaryWith f h xBar lam' → lam' = lamStar) ∧
      Tendsto lam atTop (𝓝 lamStar) ∧
      Tendsto lamBarSeq atTop
        (𝓝 (Metric.nearestPointProj (multiplierBox lamMin lamMax) lamStar)) := by
  obtain ⟨hlu, _, _, _, _, _, hε_tend, _, _, _, _, _, _⟩ := inexactSmoothSeq_common hseq
  have hdf := hf.differentiable one_ne_zero; have hdh := hh.differentiable one_ne_zero
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : Rm) |>.1
    (isBounded_lam_of_licq hf hh hseq hconv hlicq)
  have hball : ∀ k, lam (k + 1) ∈ Metric.closedBall (0 : Rm) R := fun k ↦ hR ⟨k + 1, rfl⟩
  have hcluster : ∀ (ψ : ℕ → ℕ) (lamHat : Rm), StrictMono ψ →
      Tendsto (fun j ↦ lam (ψ j + 1)) atTop (𝓝 lamHat) →
      IsNLPStationaryWith f h xBar lamHat := fun ψ lamHat hψ hlim ↦ by
    have hx_sub := ((tendsto_add_atTop_iff_nat 1).2 hconv.1).comp hψ.tendsto_atTop
    have hgrad_lim := (((continuous_gradient_of_contDiff hf).tendsto xBar |>.comp hx_sub).add
      (tendsto_adjoint_fderiv_apply hh hx_sub hlim)).norm
    have hle := le_of_tendsto_of_tendsto hgrad_lim (hε_tend.comp hψ.tendsto_atTop)
      (Eventually.of_forall fun j ↦ norm_grad_lagrangian_step_le hdf hdh hseq (ψ j))
    exact (isNLPStationaryWith_iff_gradient (hdf xBar) (hdh xBar) lamHat).2
      ⟨norm_eq_zero.1 (le_antisymm hle (norm_nonneg _)), mem_nlpFeasibleSet_iff h |>.1 hfeas⟩
  obtain ⟨lamStar, _, ψ₀, hψ₀, hlim₀⟩ := (isCompact_closedBall (0 : Rm) R).tendsto_subseq hball
  have hstatStar := hcluster ψ₀ lamStar hψ₀ hlim₀
  have huniq : ∀ lam' : Rm, IsNLPStationaryWith f h xBar lam' → lam' = lamStar := fun lam' h' ↦
    eq_of_isNLPStationaryWith_of_licq (hdf xBar) (hdh xBar) hlicq h' hstatStar
  have hlam_succ : Tendsto (fun k ↦ lam (k + 1)) atTop (𝓝 lamStar) := by
    by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨δ, _, hex⟩ := hnot
    obtain ⟨ψ₁, hψ₁, hd_ge⟩ := exists_strictMono_of_forall_ge
      (P := fun _ k ↦ δ ≤ dist (lam (k + 1)) lamStar) fun _ N ↦ hex N
    obtain ⟨lamHat, _, ψ₂, hψ₂, hlim₂⟩ :=
      (isCompact_closedBall (0 : Rm) R).tendsto_subseq fun j ↦ hball (ψ₁ j)
    rcases huniq lamHat (hcluster (ψ₁ ∘ ψ₂) lamHat (hψ₁.comp hψ₂) hlim₂) with rfl
    linarith [ge_of_tendsto (tendsto_iff_dist_tendsto_zero.1 hlim₂)
      (Eventually.of_forall fun j ↦ hd_ge (ψ₂ j))]
  have hproj_succ : Tendsto (fun k ↦ lamBarSeq (k + 1)) atTop
      (𝓝 (Metric.nearestPointProj (multiplierBox lamMin lamMax) lamStar)) :=
    ((continuous_nearestPointProj_multiplierBox (m := m) hlu.le).tendsto lamStar |>.comp
      hlam_succ).congr fun k ↦ (hconv.2 k).symm
  exact ⟨lamStar, hstatStar, huniq, (tendsto_add_atTop_iff_nat 1).1 hlam_succ,
    (tendsto_add_atTop_iff_nat 1).1 hproj_succ⟩

/-- Under primal convergence with multiplier-box projection, feasibility, LICQ, stationarity of
$(\bar{x}, \bar{\lambda})$, and $\bar{\lambda} \in [\lambda_{\min}, \lambda_{\max}]^m$, both
$\lambda^k$ and $\bar{\lambda}^k$ converge to $\bar{\lambda}$. -/
theorem tendsto_lamBarSeq_of_licq {f : Rn → ℝ} {h : Rn → Rm}
    {lamMin lamMax τ γ : ℝ} {ε s : ℕ → ℝ} {x : ℕ → Rn} {t r : ℕ → ℝ}
    {lam lamBarSeq : ℕ → Rm} {xBar : Rn} {lamBar : Rm}
    (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h)
    (hseq : IsInexactSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBarSeq)
    (hconv : IsConvergentProjectedSeq lamMin lamMax x lam lamBarSeq xBar)
    (hfeas : xBar ∈ nlpFeasibleSet h) (hlicq : HasConstraintGradLICQ h xBar)
    (hstat : IsNLPStationaryWith f h xBar lamBar)
    (hbox : lamBar ∈ multiplierBox lamMin lamMax) :
    Tendsto lam atTop (𝓝 lamBar) ∧ Tendsto lamBarSeq atTop (𝓝 lamBar) := by
  obtain ⟨hlu, _, _, _, _, _, _, _, _, _, _, _, _⟩ := inexactSmoothSeq_common hseq
  obtain ⟨lamStar, _, huniq, hlam, hlamBar⟩ :=
    existsUnique_multiplier_and_tendsto_of_licq hf hh hseq hconv hfeas hlicq
  rcases huniq lamBar hstat with rfl
  rw [nearestPointProj_multiplierBox_eq_self hlu.le hbox] at hlamBar
  exact ⟨hlam, hlamBar⟩

/-- Under standing Hypotheses `(H1)`–`(H5)` (including `HasEqualitySSOSC`), both $\lambda^k$ and
$\bar{\lambda}^k$ converge to $\bar{\lambda}$. -/
theorem tendsto_lamBarSeq_of_hypotheses {f : Rn → ℝ} {h : Rn → Rm}
    {lamMin lamMax τ γ : ℝ} {ε s : ℕ → ℝ} {x : ℕ → Rn} {t r : ℕ → ℝ}
    {lam lamBarSeq : ℕ → Rm} {xBar : Rn} {lamBar : Rm}
    (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h)
    (hseq : IsInexactSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBarSeq)
    (hconv : IsConvergentProjectedSeq lamMin lamMax x lam lamBarSeq xBar)
    (hfeas : xBar ∈ nlpFeasibleSet h) (hlicq : HasConstraintGradLICQ h xBar)
    (hssosc : HasEqualitySSOSC f h xBar lamBar)
    (hbox : lamBar ∈ multiplierBox lamMin lamMax) :
    Tendsto lam atTop (𝓝 lamBar) ∧ Tendsto lamBarSeq atTop (𝓝 lamBar) := by
  have hstat := ((hasEqualitySSOSC_iff (hf.differentiable one_ne_zero xBar)
    (hh.differentiable one_ne_zero xBar) lamBar).1 hssosc).1
  exact tendsto_lamBarSeq_of_licq hf hh hseq hconv hfeas hlicq hstat hbox

end MultiplierConvergence

section ErrorBoundAndBoundedness
variable {n m : ℕ}
local notation "Rn" => EuclideanSpace ℝ (Fin n)
local notation "Rm" => EuclideanSpace ℝ (Fin m)

/-- Local primal-dual KKT error bound at $(\bar{x}, \bar{\lambda})$ under $C^2$ regularity, LICQ,
and the second-order sufficient optimality condition: there exist $\delta > 0$ and $c > 0$ such
that $\|x - \bar{x}\| + \|\lambda - \bar{\lambda}\| \le c (\|\nabla_x L(x, \lambda)\| + \|h(x)\|)$
whenever $\|x - \bar{x}\| < \delta$ and $\|\lambda - \bar{\lambda}\| < \delta$. -/
theorem exists_kkt_primal_dual_error_bound {f : Rn → ℝ} {h : Rn → Rm}
    {xBar : Rn} {lamBar : Rm} (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h)
    (hlicq : HasConstraintGradLICQ h xBar) (hssosc : HasEqualitySSOSC f h xBar lamBar) :
    ∃ δ > 0, ∃ c > 0, ∀ (x : Rn) (lam : Rm),
      ‖x - xBar‖ < δ → ‖lam - lamBar‖ < δ →
      ‖x - xBar‖ + ‖lam - lamBar‖ ≤
        c * (‖∇ (fun y ↦ nlpLagrangian f h y lam) x‖ + ‖h x‖) := by
  have hdf := hf.differentiable two_ne_zero; have hdh := hh.differentiable two_ne_zero
  obtain ⟨hstat, hpd⟩ := (hasEqualitySSOSC_iff (hdf xBar) (hdh xBar) lamBar).1 hssosc
  rw [isNLPStationaryWith_iff] at hstat
  let Lbar : Rn → ℝ := fun y ↦ nlpLagrangian f h y lamBar
  have hLbar_cd : ContDiff ℝ 2 Lbar := by
    rw [show Lbar = fun y ↦ f y + ⟪lamBar, h y⟫_ℝ from funext fun y ↦ nlpLagrangian_apply f h y _]
    exact hf.add (contDiff_const.inner ℝ hh)
  let toDual := InnerProductSpace.toDual ℝ Rn
  let gL : Rn → Rn := fun x ↦ ∇ Lbar x
  have hgL_diff : DifferentiableAt ℝ gL xBar :=
    toDual.symm.toContinuousLinearMap.differentiableAt.comp xBar
      ((hLbar_cd.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  let H : Rn →L[ℝ] Rn := fderiv ℝ gL xBar
  have hH_inner : ∀ d v : Rn, ⟪H d, v⟫_ℝ = fderiv ℝ (fderiv ℝ Lbar) xBar d v := fun d v ↦ by
    have hfd : toDual.toContinuousLinearMap.comp H = fderiv ℝ (fderiv ℝ Lbar) xBar := by
      rw [← (toDual.toContinuousLinearMap.hasFDerivAt.comp xBar hgL_diff.hasFDerivAt).fderiv]
      exact congr_arg (fun ψ ↦ fderiv ℝ ψ xBar) (funext fun y ↦ toDual.apply_symm_apply _)
    exact DFunLike.congr_fun (DFunLike.congr_fun hfd d) v
  let zBar : Rn × Rm := (xBar, lamBar)
  let fstZ := ContinuousLinearMap.fst ℝ Rn Rm; let sndZ := ContinuousLinearMap.snd ℝ Rn Rm
  let Φ : Rn × Rm → Rn × Rm := fun z ↦ (∇ (fun y ↦ nlpLagrangian f h y z.2) z.1, h z.1)
  let K : Rn × Rm →L[ℝ] Rn × Rm :=
    (H.comp fstZ + ((fderiv ℝ h xBar).adjoint).comp sndZ).prod ((fderiv ℝ h xBar).comp fstZ)
  have hΦ_fderiv : HasFDerivAt Φ K zBar := by
    have hfst : HasFDerivAt (@Prod.fst Rn Rm) fstZ zBar := hasFDerivAt_fst
    have hsnd : HasFDerivAt (@Prod.snd Rn Rm) sndZ zBar := hasFDerivAt_snd
    have h1 : HasFDerivAt (fun z : Rn × Rm ↦ gL z.1) (H.comp fstZ) zBar :=
      show HasFDerivAt (gL ∘ Prod.fst) (H.comp fstZ) zBar from
        HasFDerivAt.comp zBar hgL_diff.hasFDerivAt hfst
    have hhi_grad : ∀ i : Fin m, DifferentiableAt ℝ (fun x ↦ ∇ (fun y ↦ h y i) x) xBar :=
      fun i ↦ toDual.symm.toContinuousLinearMap.differentiableAt.comp xBar
        (((((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hh).contDiffAt.fderiv_right
          (m := 1) (by norm_num))).differentiableAt one_ne_zero)
    have hterm : ∀ i : Fin m, HasFDerivAt
        (fun z : Rn × Rm ↦ (EuclideanSpace.proj (𝕜 := ℝ) i z.2 - lamBar i) •
          ∇ (fun y ↦ h y i) z.1)
        (((EuclideanSpace.proj (𝕜 := ℝ) i).comp sndZ).smulRight (∇ (fun y ↦ h y i) xBar)) zBar :=
      fun i ↦ by
        have hc : HasFDerivAt (fun z : Rn × Rm ↦ EuclideanSpace.proj (𝕜 := ℝ) i z.2 - lamBar i)
            ((EuclideanSpace.proj (𝕜 := ℝ) i).comp sndZ) zBar :=
          (HasFDerivAt.comp zBar (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt hsnd).sub_const
            (lamBar i)
        have hg_i := HasFDerivAt.comp zBar (hhi_grad i).hasFDerivAt hfst
        exact (hc.smul hg_i).congr_fderiv (by simp [zBar])
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun (i : Fin m) _ ↦ hterm i
    have hfst_eq : (fun z : Rn × Rm ↦ ∇ (fun y ↦ nlpLagrangian f h y z.2) z.1) =
        fun z : Rn × Rm ↦ gL z.1 + ∑ i : Fin m,
          (EuclideanSpace.proj (𝕜 := ℝ) i z.2 - lamBar i) • ∇ (fun y ↦ h y i) z.1 := by
      funext z
      have hdiff : (fderiv ℝ h z.1).adjoint z.2 - (fderiv ℝ h z.1).adjoint lamBar =
          ∑ i : Fin m, (EuclideanSpace.proj (𝕜 := ℝ) i z.2 - lamBar i) •
            ∇ (fun y ↦ h y i) z.1 := by
        rw [← map_sub, adjoint_fderiv_eq_sum_gradient (hdh z.1)]
        exact Finset.sum_congr rfl fun i _ ↦ by simp
      rw [gradient_nlpLagrangian (hdf z.1) (hdh z.1) z.2,
        show gL z.1 = ∇ f z.1 + (fderiv ℝ h z.1).adjoint lamBar from
          gradient_nlpLagrangian (hdf z.1) (hdh z.1) lamBar, ← hdiff]
      abel
    have hclm_eq : H.comp fstZ + (∑ i : Fin m,
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp sndZ).smulRight (∇ (fun y ↦ h y i) xBar)) =
        H.comp fstZ + ((fderiv ℝ h xBar).adjoint).comp sndZ :=
      ContinuousLinearMap.ext fun z ↦ by
        simp [fstZ, sndZ, adjoint_fderiv_eq_sum_gradient (hdh xBar) z.2]
    have hfst_fd : HasFDerivAt (fun z : Rn × Rm ↦ ∇ (fun y ↦ nlpLagrangian f h y z.2) z.1)
        (H.comp fstZ + ((fderiv ℝ h xBar).adjoint).comp sndZ) zBar := by
      rw [hfst_eq]; exact (h1.fun_add hsum).congr_fderiv hclm_eq
    exact hfst_fd.prodMk (HasFDerivAt.comp zBar (hdh xBar).hasFDerivAt hfst)
  have hΦ_zero : Φ zBar = 0 := Prod.ext hstat.1 hstat.2
  have hinj : Function.Injective K := by
    rw [injective_iff_map_eq_zero]; rintro ⟨d, u⟩ hzero
    have hpair : H d + (fderiv ℝ h xBar).adjoint u = 0 ∧ fderiv ℝ h xBar d = 0 :=
      Prod.mk_eq_zero.1 hzero
    rcases hpair with ⟨hdu, hd⟩
    have hd_zero : d = 0 := by
      by_contra hd_ne
      have hip : ⟪H d + (fderiv ℝ h xBar).adjoint u, d⟫_ℝ = 0 := by rw [hdu, inner_zero_left]
      rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left, hd, inner_zero_right, add_zero,
        hH_inner d d] at hip
      exact (hpd d hd hd_ne).ne' hip
    subst hd_zero; rw [map_zero, zero_add] at hdu
    have hu_zero : u = 0 := (hasConstraintGradLICQ_iff_injective_adjoint (hdh xBar)).1 hlicq
      (by rw [hdu, map_zero])
    subst hu_zero; rfl
  obtain ⟨C₀, hC₀_pos, hC₀_anti⟩ :=
    LinearMap.exists_antilipschitzWith K.toLinearMap (LinearMap.ker_eq_bot.2 hinj)
  have hC₀R : (0 : ℝ) < (C₀ : ℝ) := NNReal.coe_pos.2 hC₀_pos
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.1
    (isLittleO_iff.1 hΦ_fderiv.isLittleO (by positivity : (0 : ℝ) < (2 * (C₀ : ℝ))⁻¹))
  refine ⟨δ, hδ_pos, 4 * (C₀ : ℝ), by positivity, fun x lam hx hlam ↦ ?_⟩
  let z : Rn × Rm := (x, lam)
  have hmem : dist z zBar < δ := by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]; exact max_lt hx hlam
  have hrem := hball hmem; rw [hΦ_zero, sub_zero] at hrem
  have hanti : ‖z - zBar‖ ≤ (C₀ : ℝ) * ‖K (z - zBar)‖ := by
    have ha := hC₀_anti.le_mul_dist z zBar
    rwa [dist_eq_norm, dist_eq_norm, ← map_sub] at ha
  have hK_le : ‖K (z - zBar)‖ ≤ ‖Φ z‖ + ‖Φ z - K (z - zBar)‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le (Φ z) (Φ z - K (z - zBar))
  have hz_le : ‖z - zBar‖ ≤ 2 * (C₀ : ℝ) * ‖Φ z‖ := by
    have h1 := hanti.trans
      (mul_le_mul_of_nonneg_left (hK_le.trans (add_le_add le_rfl hrem)) hC₀R.le)
    have h2 : (C₀ : ℝ) * ((2 * (C₀ : ℝ))⁻¹ * ‖z - zBar‖) = (1 / 2 : ℝ) * ‖z - zBar‖ := by
      field_simp
    linarith
  have hsum_dom : ‖x - xBar‖ + ‖lam - lamBar‖ ≤ 2 * ‖z - zBar‖ := by
    have hz_norm : ‖z - zBar‖ = max ‖x - xBar‖ ‖lam - lamBar‖ := rfl
    rw [hz_norm]
    linarith [le_max_left ‖x - xBar‖ ‖lam - lamBar‖, le_max_right ‖x - xBar‖ ‖lam - lamBar‖]
  have hcod_le : ‖Φ z‖ ≤ ‖∇ (fun y ↦ nlpLagrangian f h y lam) x‖ + ‖h x‖ := by
    rw [Prod.norm_def (Φ z)]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  nlinarith

/-- Along any inexact smoothing execution satisfying primal convergence, LICQ, and the
second-order sufficient optimality condition with $r_k / t_{k+1} \to \infty$, the primal-dual
iterate error is eventually bounded by
$M (\varepsilon_k + \frac{t_{k+1}}{r_k} \|\bar{\lambda}^k - \bar{\lambda}\|)$. -/
theorem exists_seq_primal_dual_error_bound {f : Rn → ℝ} {h : Rn → Rm}
    {lamMin lamMax τ γ : ℝ} {ε s : ℕ → ℝ} {x : ℕ → Rn} {t r : ℕ → ℝ}
    {lam lamBarSeq : ℕ → Rm} {xBar : Rn} {lamBar : Rm}
    (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h)
    (hseq : IsInexactSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBarSeq)
    (hconv : IsConvergentProjectedSeq lamMin lamMax x lam lamBarSeq xBar)
    (hlicq : HasConstraintGradLICQ h xBar) (hssosc : HasEqualitySSOSC f h xBar lamBar)
    (hrt : Tendsto (fun k ↦ r k / t (k + 1)) atTop atTop) :
    ∃ M > 0, ∀ᶠ k in atTop,
      ‖x (k + 1) - xBar‖ + ‖lam (k + 1) - lamBar‖ ≤
        M * (ε k + (t (k + 1) / r k) * ‖lamBarSeq k - lamBar‖) := by
  obtain ⟨_, _, _, hγ, hr0, _, _, _, _, _, htpos, hlam_eq, hr_step⟩ := inexactSmoothSeq_common hseq
  obtain ⟨hrpos, _⟩ := penalty_pos_and_monotone h hγ hr0 hr_step
  have hdf := hf.differentiable two_ne_zero; have hdh := hh.differentiable two_ne_zero
  obtain ⟨hstat, _⟩ := (hasEqualitySSOSC_iff (hdf xBar) (hdh xBar) lamBar).1 hssosc
  have hfeas : xBar ∈ nlpFeasibleSet h :=
    (mem_nlpFeasibleSet_iff h).2 ((isNLPStationaryWith_iff f h xBar lamBar).1 hstat).2
  obtain ⟨lamStar, _, huniq, hlam_tend, _⟩ := existsUnique_multiplier_and_tendsto_of_licq
    (hf.of_le one_le_two) (hh.of_le one_le_two) hseq hconv hfeas hlicq
  rcases huniq lamBar hstat with rfl
  obtain ⟨δ, hδ_pos, c, hc_pos, herr⟩ := exists_kkt_primal_dual_error_bound hf hh hlicq hssosc
  have hx_ev := (((tendsto_add_atTop_iff_nat 1).2 hconv.1).eventually
    (Metric.ball_mem_nhds xBar hδ_pos)).mono fun k hk ↦ by simpa [dist_eq_norm] using hk
  have hlam_ev := (((tendsto_add_atTop_iff_nat 1).2 hlam_tend).eventually
    (Metric.ball_mem_nhds lamBar hδ_pos)).mono fun k hk ↦ by simpa [dist_eq_norm] using hk
  have htr_c_zero : Tendsto (fun k ↦ c * (t (k + 1) / r k)) atTop (𝓝 0) := by
    simpa using (hrt.inv_tendsto_atTop.congr fun k ↦ inv_div (r k) (t (k + 1))).const_mul c
  have htr_ev : ∀ᶠ k in atTop, c * (t (k + 1) / r k) ≤ 1 / 2 :=
    (htr_c_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ ↦ le_of_lt
  refine ⟨2 * c, by positivity,
    (hx_ev.and (hlam_ev.and htr_ev)).mono fun k ⟨hxk, hlamk, htrk⟩ ↦ ?_⟩
  have hk_err := herr (x (k + 1)) (lam (k + 1)) hxk hlamk
  have hg_le : ‖∇ (fun y ↦ nlpLagrangian f h y (lam (k + 1))) (x (k + 1))‖ ≤ ε k := by
    rw [gradient_nlpLagrangian (hdf (x (k + 1))) (hdh (x (k + 1))) (lam (k + 1))]
    exact norm_grad_lagrangian_step_le hdf hdh hseq k
  have hrk_pos : 0 < r k := (hrpos k).2; have htk_pos : 0 < t (k + 1) := htpos k
  have hh_eq : h (x (k + 1)) = (t (k + 1) / r k) • (lam (k + 1) - lamBarSeq k) := by
    rw [hlam_eq k, add_sub_cancel_left, smul_smul, div_mul_div_cancel₀ hrk_pos.ne',
      div_self htk_pos.ne', one_smul]
  have hh_le : ‖h (x (k + 1))‖ ≤ (t (k + 1) / r k) * ‖lam (k + 1) - lamBar‖ +
      (t (k + 1) / r k) * ‖lamBarSeq k - lamBar‖ := by
    rw [hh_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
    have htri : ‖lam (k + 1) - lamBarSeq k‖ ≤ ‖lam (k + 1) - lamBar‖ + ‖lamBarSeq k - lamBar‖ := by
      simpa [norm_sub_rev] using
        norm_sub_le_norm_sub_add_norm_sub (lam (k + 1)) lamBar (lamBarSeq k)
    nlinarith [div_pos htk_pos hrk_pos]
  nlinarith [mul_le_mul_of_nonneg_right htrk (norm_nonneg (lam (k + 1) - lamBar)),
    norm_nonneg (x (k + 1) - xBar)]

/-- Upper bound $t_{k+1} \le \sqrt{(\|h(x^{k+1})\|^2 + s_k^2) / (1 - 2 \varepsilon_k / r_k)}$
for the varying-smoothing inexact algorithm whenever $2 \varepsilon_k < r_k$. -/
theorem varyingSmooth_t_succ_le_sqrt {f : Rn → ℝ} {h : Rn → Rm}
    {lamMin lamMax τ γ : ℝ} {ε s : ℕ → ℝ} {x : ℕ → Rn} {t r : ℕ → ℝ}
    {lam lamBarSeq : ℕ → Rm} (hf : Differentiable ℝ f) (hh : Differentiable ℝ h)
    (hseq : IsVaryingSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBarSeq)
    {k : ℕ} (hεr : 2 * ε k < r k) :
    t (k + 1) ≤ Real.sqrt ((‖h (x (k + 1))‖ ^ 2 + (s k) ^ 2) / (1 - 2 * ε k / r k)) := by
  rw [isVaryingSmoothSeq_def] at hseq
  obtain ⟨_, _, _, hγ, _, hr0, _, _, _, _, _, htpos, hgrad, _, hr_step⟩ := hseq
  have hrk_pos : 0 < r k := (penalty_pos_and_monotone h hγ hr0 hr_step).1 k |>.2
  have htk_pos : 0 < t (k + 1) := htpos k
  have habs := abs_deriv_barrierAugLagReal_le_of_norm_gradient_barrierAugLagReal_le
    (hf (x (k + 1))) (hh (x (k + 1))) (lamBarSeq k) (r k) (s k) htk_pos (hgrad k)
  rw [deriv_barrierAugLagReal_snd f h (lamBarSeq k) (r k) (s k) (x (k + 1)) htk_pos] at habs
  have hle := (abs_le.1 habs).2
  have hdiv : 1 - 2 * ε k / r k ≤ (‖h (x (k + 1))‖ ^ 2 + (s k) ^ 2) / (t (k + 1)) ^ 2 := by
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < r k / 2)).2 (by linarith :
      (1 - (‖h (x (k + 1))‖ ^ 2 + (s k) ^ 2) / (t (k + 1)) ^ 2) * (r k / 2) ≤ ε k)
    have hrew : ε k / (r k / 2) = 2 * ε k / r k := by field_simp
    linarith
  have hden_pos : 0 < 1 - 2 * ε k / r k := by rw [sub_pos, div_lt_one hrk_pos]; exact hεr
  rw [← Real.sqrt_sq htk_pos.le]
  exact Real.sqrt_le_sqrt ((le_div_iff₀ hden_pos).2
    (by rw [mul_comm]; exact (le_div_iff₀ (sq_pos_of_pos htk_pos)).1 hdiv))

private lemma eventually_t_succ_le_linear {f : Rn → ℝ} {h : Rn → Rm}
    {lamMin lamMax τ γ : ℝ} {ε s : ℕ → ℝ} {x : ℕ → Rn} {t r : ℕ → ℝ}
    {lam lamBarSeq : ℕ → Rm} (hf : Differentiable ℝ f) (hh : Differentiable ℝ h)
    (hseq : IsInexactSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBarSeq) :
    ∀ᶠ k in atTop, t (k + 1) ≤ 2 * ‖h (x (k + 1))‖ + 2 * ‖h (x k)‖ + 2 * s k := by
  obtain ⟨_, _, _, hγ, hr0, _, hε_tend, hs_pos, _, _, _, _, hr_step⟩ := inexactSmoothSeq_common hseq
  obtain ⟨hrpos, _⟩ := penalty_pos_and_monotone h hγ hr0 hr_step
  rcases (isInexactSmoothSeq_iff f h lamMin lamMax τ γ ε s x t r lam lamBarSeq).1 hseq with
    hfix | hvar
  · rw [isFixedSmoothSeq_def] at hfix
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ht_eq, _, _, _⟩ := hfix
    refine Eventually.of_forall fun k ↦ ?_
    have hsk_pos := hs_pos k
    have hrt_le : t (k + 1) ≤ ‖h (x k)‖ + s k := by
      rw [ht_eq k]
      exact (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (h (x k))])).trans_eq
        (Real.sqrt_sq (by positivity))
    linarith [norm_nonneg (h (x (k + 1))), norm_nonneg (h (x k))]
  · have h2ε_zero : Tendsto (fun k ↦ 2 * ε k) atTop (𝓝 0) := by simpa using hε_tend.const_mul 2
    refine (h2ε_zero.eventually (Iio_mem_nhds (by positivity : 0 < r 0 / 2))).mono fun k hk ↦ ?_
    have hk' : 2 * ε k < r 0 / 2 := hk
    have hrk_ge : r 0 ≤ r k := (hrpos k).1; have hrk_pos : 0 < r k := (hrpos k).2
    have hsk_pos := hs_pos k
    have h1 := varyingSmooth_t_succ_le_sqrt hf hh hvar (by linarith)
    have hhalf : (1 / 2 : ℝ) ≤ 1 - 2 * ε k / r k := by
      linarith [(div_le_iff₀ hrk_pos).2 (by linarith : 2 * ε k ≤ 1 / 2 * r k)]
    have h2 : (‖h (x (k + 1))‖ ^ 2 + (s k) ^ 2) / (1 - 2 * ε k / r k) ≤
        (2 * (‖h (x (k + 1))‖ + s k)) ^ 2 :=
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hhalf).trans
        (by nlinarith [norm_nonneg (h (x (k + 1)))])
    have h3 : t (k + 1) ≤ 2 * (‖h (x (k + 1))‖ + s k) :=
      h1.trans ((Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (by positivity)))
    linarith [norm_nonneg (h (x k))]

/-- Under primal convergence to a feasible point $\bar{x}$ and $s_k = O(\|h(x^k)\|)$, the ratio
$r_k / t_{k+1}$ diverges to $+\infty$. -/
theorem tendsto_r_div_t_atTop {f : Rn → ℝ} {h : Rn → Rm}
    {lamMin lamMax τ γ : ℝ} {ε s : ℕ → ℝ} {x : ℕ → Rn} {t r : ℕ → ℝ}
    {lam lamBarSeq : ℕ → Rm} {xBar : Rn} (hf : Differentiable ℝ f) (hh : Differentiable ℝ h)
    (hseq : IsInexactSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBarSeq)
    (hconv : IsConvergentProjectedSeq lamMin lamMax x lam lamBarSeq xBar)
    (hfeas : xBar ∈ nlpFeasibleSet h) (hs_bigO : s =O[atTop] (fun k ↦ ‖h (x k)‖)) :
    Tendsto (fun k ↦ r k / t (k + 1)) atTop atTop := by
  obtain ⟨_, _, _, hγ, hr0, _, _, _, _, _, htpos, _, hr_step⟩ := inexactSmoothSeq_common hseq
  obtain ⟨hrpos, _⟩ := penalty_pos_and_monotone h hγ hr0 hr_step
  have hh_zero : Tendsto (fun k ↦ ‖h (x k)‖) atTop (𝓝 0) := by
    simpa [mem_nlpFeasibleSet_iff h |>.1 hfeas] using
      (hh.continuous.tendsto xBar |>.comp hconv.1).norm
  have hrhs_zero : Tendsto (fun k ↦ 2 * ‖h (x (k + 1))‖ + 2 * ‖h (x k)‖ + 2 * s k)
      atTop (𝓝 0) := by
    simpa using ((((tendsto_add_atTop_iff_nat 1).2 hh_zero).const_mul 2).add
      (hh_zero.const_mul 2)).add ((hs_bigO.trans_tendsto hh_zero).const_mul 2)
  have ht_zero : Tendsto (fun k ↦ t (k + 1)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_zero
      (Eventually.of_forall fun k ↦ (htpos k).le) (eventually_t_succ_le_linear hf hh hseq)
  have hinv_top : Tendsto (fun k ↦ (t (k + 1))⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨ht_zero, Eventually.of_forall htpos⟩)
  refine tendsto_atTop_mono (fun k ↦ ?_) (hinv_top.const_mul_atTop hr0)
  rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (hrpos k).1 (inv_nonneg.2 (htpos k).le)

/-- Under $C^2$ regularity, primal convergence with multiplier-box projection, feasibility, LICQ,
second-order sufficient optimality, $\bar{\lambda} \in [\lambda_{\min}, \lambda_{\max}]^m$,
$s_k = O(\|h(x^k)\|)$, and $\varepsilon_k = o(\|h(x^k)\|)$, the infeasibility norms decay
superlinearly: $\|h(x^{k+1})\| = o(\|h(x^k)\|)$. -/
theorem isLittleO_norm_h_succ {f : Rn → ℝ} {h : Rn → Rm}
    {lamMin lamMax τ γ : ℝ} {ε s : ℕ → ℝ} {x : ℕ → Rn} {t r : ℕ → ℝ}
    {lam lamBarSeq : ℕ → Rm} {xBar : Rn} {lamBar : Rm}
    (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h)
    (hseq : IsInexactSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBarSeq)
    (hconv : IsConvergentProjectedSeq lamMin lamMax x lam lamBarSeq xBar)
    (hfeas : xBar ∈ nlpFeasibleSet h) (hlicq : HasConstraintGradLICQ h xBar)
    (hssosc : HasEqualitySSOSC f h xBar lamBar) (hbox : lamBar ∈ multiplierBox lamMin lamMax)
    (hs_bigO : s =O[atTop] (fun k ↦ ‖h (x k)‖))
    (hε_littleO : ε =o[atTop] (fun k ↦ ‖h (x k)‖)) :
    (fun k ↦ ‖h (x (k + 1))‖) =o[atTop] (fun k ↦ ‖h (x k)‖) := by
  obtain ⟨_, _, _, hγ, hr0, hε_anti, hε_tend, hs_pos, _, _, htpos, _, hr_step⟩ :=
    inexactSmoothSeq_common hseq
  obtain ⟨hrpos, _⟩ := penalty_pos_and_monotone h hγ hr0 hr_step
  have hdf := hf.differentiable two_ne_zero; have hdh := hh.differentiable two_ne_zero
  obtain ⟨hstat, _⟩ := (hasEqualitySSOSC_iff (hdf xBar) (hdh xBar) lamBar).1 hssosc
  obtain ⟨M, hM_pos, herr⟩ := exists_seq_primal_dual_error_bound hf hh hseq hconv hlicq hssosc
    (tendsto_r_div_t_atTop hdf hdh hseq hconv hfeas hs_bigO)
  obtain ⟨_, hlamBar_tend⟩ := tendsto_lamBarSeq_of_licq
    (hf.of_le one_le_two) (hh.of_le one_le_two) hseq hconv hfeas hlicq hstat hbox
  let L : ℝ := ‖fderiv ℝ h xBar‖ + 1; have hL_pos : 0 < L := by positivity
  have hh_lip : ∀ᶠ k in atTop, ‖h (x (k + 1))‖ ≤ L * ‖x (k + 1) - xBar‖ := by
    refine (((tendsto_add_atTop_iff_nat 1).2 hconv.1).eventually
      (isLittleO_iff.1 (hdh xBar).hasFDerivAt.isLittleO one_pos)).mono fun k hk ↦ ?_
    rw [mem_nlpFeasibleSet_iff h |>.1 hfeas, sub_zero, one_mul] at hk
    have htri : ‖h (x (k + 1))‖ ≤ ‖h (x (k + 1)) - fderiv ℝ h xBar (x (k + 1) - xBar)‖ +
        ‖fderiv ℝ h xBar (x (k + 1) - xBar)‖ := by
      simpa using norm_le_norm_sub_add (h (x (k + 1))) (fderiv ℝ h xBar (x (k + 1) - xBar))
    have hop := ContinuousLinearMap.le_opNorm (fderiv ℝ h xBar) (x (k + 1) - xBar)
    change ‖h (x (k + 1))‖ ≤ (‖fderiv ℝ h xBar‖ + 1) * ‖x (k + 1) - xBar‖; nlinarith
  obtain ⟨Cs, hCs_pos, hCs_ev⟩ := hs_bigO.exists_pos
  have ht_bound_ev : ∀ᶠ k in atTop,
      t (k + 1) ≤ 2 * ‖h (x (k + 1))‖ + 2 * (1 + Cs) * ‖h (x k)‖ :=
    ((isBigOWith_iff.1 hCs_ev).and (eventually_t_succ_le_linear hdf hdh hseq)).mono
      fun k ⟨hsk, htk⟩ ↦ by
        have hsk' : s k ≤ Cs * ‖h (x k)‖ := by simpa [Real.norm_of_nonneg (hs_pos k).le] using hsk
        linarith
  let K : ℝ := L * M; have hK_pos : 0 < K := mul_pos hL_pos hM_pos
  let δSeq : ℕ → ℝ := fun k ↦ (r 0)⁻¹ * ‖lamBarSeq k - lamBar‖
  have hδ_zero : Tendsto δSeq atTop (𝓝 0) := by
    simpa [δSeq] using ((hlamBar_tend.sub_const lamBar).norm).const_mul (r 0)⁻¹
  refine isLittleO_iff.2 fun c hc_pos ↦ ?_
  have hε_ev := (isLittleO_iff.1 hε_littleO (by positivity : 0 < c / (4 * K))).mono fun k hk ↦ by
    simpa [Real.norm_of_nonneg (hε_anti.le_of_tendsto hε_tend k)] using hk
  have hδ1_ev := ((by simpa using hδ_zero.const_mul (2 * K) :
      Tendsto (fun k ↦ 2 * K * δSeq k) atTop (𝓝 0)).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ ↦ le_of_lt
  have hδ2_ev := ((by simpa using hδ_zero.const_mul (2 * K * (1 + Cs)) :
      Tendsto (fun k ↦ 2 * K * (1 + Cs) * δSeq k) atTop (𝓝 0)).eventually
      (Iio_mem_nhds (by positivity : 0 < c / 4))).mono fun _ ↦ le_of_lt
  filter_upwards [herr, hh_lip, ht_bound_ev, hε_ev, hδ1_ev, hδ2_ev] with
    k hk_err hk_lip hk_t hk_ε hk_δ1 hk_δ2
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]
  have htr_le : (t (k + 1) / r k) * ‖lamBarSeq k - lamBar‖ ≤ t (k + 1) * δSeq k := by
    change _ ≤ t (k + 1) * ((r 0)⁻¹ * ‖lamBarSeq k - lamBar‖); rw [div_eq_mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (inv_anti₀ hr0 (hrpos k).1) (norm_nonneg _)) (htpos k).le
  have hLM : ‖h (x (k + 1))‖ ≤ K * ε k + K * (t (k + 1) * δSeq k) := by
    have h1 := hk_lip.trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (norm_nonneg _)).trans hk_err) hL_pos.le)
    change _ ≤ L * M * ε k + L * M * _; nlinarith [mul_le_mul_of_nonneg_left htr_le hK_pos.le]
  have hKε : K * ε k ≤ (c / 4) * ‖h (x k)‖ := by
    have h1 := mul_le_mul_of_nonneg_left hk_ε hK_pos.le
    have h2 : K * (c / (4 * K) * ‖h (x k)‖) = (c / 4) * ‖h (x k)‖ := by field_simp
    linarith
  have hδ_nn : 0 ≤ δSeq k := mul_nonneg (inv_nonneg.2 hr0.le) (norm_nonneg _)
  linarith [mul_le_mul_of_nonneg_right hk_t (mul_nonneg hK_pos.le hδ_nn),
    mul_le_mul_of_nonneg_right hk_δ1 (norm_nonneg (h (x (k + 1)))),
    mul_le_mul_of_nonneg_right hk_δ2 (norm_nonneg (h (x k)))]

/-- Under $C^2$ regularity, primal convergence with multiplier-box projection, feasibility, LICQ,
second-order sufficient optimality, $\bar{\lambda} \in [\lambda_{\min}, \lambda_{\max}]^m$,
$s_k = O(\|h(x^k)\|)$, and $\varepsilon_k = o(\|h(x^k)\|)$, the penalty-parameter sequence
$\{r_k\}$ generated by either inexact smoothing algorithm is bounded. -/
theorem isBounded_r_of_hypotheses {f : Rn → ℝ} {h : Rn → Rm}
    {lamMin lamMax τ γ : ℝ} {ε s : ℕ → ℝ} {x : ℕ → Rn} {t r : ℕ → ℝ}
    {lam lamBarSeq : ℕ → Rm} {xBar : Rn} {lamBar : Rm}
    (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h)
    (hseq : IsInexactSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBarSeq)
    (hconv : IsConvergentProjectedSeq lamMin lamMax x lam lamBarSeq xBar)
    (hfeas : xBar ∈ nlpFeasibleSet h) (hlicq : HasConstraintGradLICQ h xBar)
    (hssosc : HasEqualitySSOSC f h xBar lamBar) (hbox : lamBar ∈ multiplierBox lamMin lamMax)
    (hs_bigO : s =O[atTop] (fun k ↦ ‖h (x k)‖))
    (hε_littleO : ε =o[atTop] (fun k ↦ ‖h (x k)‖)) :
    Bornology.IsBounded (Set.range r) := by
  obtain ⟨_, hτ_pos, _, hγ, hr0, _, _, _, _, _, _, _, hr_step⟩ := inexactSmoothSeq_common hseq
  have hlo := isLittleO_norm_h_succ hf hh hseq hconv hfeas hlicq hssosc hbox hs_bigO hε_littleO
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (isLittleO_iff.1 hlo hτ_pos)
  have hcontr : ∀ k ≥ k₀, ‖h (x (k + 1))‖ ≤ τ * ‖h (x k)‖ := fun k hk ↦ by
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using hk₀ k hk
  have hconst : ∀ d : ℕ, r (k₀ + d) = r k₀ := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, hr_step (k₀ + d),
        ite_eq_left_iff.2 fun hnot ↦ absurd (hcontr _ (Nat.le_add_right k₀ d)) hnot, ih]
  refine (isBounded_penalty_iff_eventually_const h hγ hr0 hr_step).2
    ⟨k₀, fun k hk ↦ ⟨?_, hcontr k hk⟩⟩
  simpa [Nat.add_sub_of_le hk] using hconst (k - k₀)

/-- Boundedness of the penalty-parameter sequence $\{r_k\}$ for the fixed-smoothing inexact sharp
augmented Lagrangian algorithm under the primal-dual regularity and error-tolerance hypotheses. -/
theorem fixedSmooth_isBounded_r_of_hypotheses {f : Rn → ℝ} {h : Rn → Rm}
    {lamMin lamMax τ γ : ℝ} {ε s : ℕ → ℝ} {x : ℕ → Rn} {t r : ℕ → ℝ}
    {lam lamBarSeq : ℕ → Rm} {xBar : Rn} {lamBar : Rm}
    (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h)
    (hseq : IsFixedSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBarSeq)
    (hconv : IsConvergentProjectedSeq lamMin lamMax x lam lamBarSeq xBar)
    (hfeas : xBar ∈ nlpFeasibleSet h) (hlicq : HasConstraintGradLICQ h xBar)
    (hssosc : HasEqualitySSOSC f h xBar lamBar) (hbox : lamBar ∈ multiplierBox lamMin lamMax)
    (hs_bigO : s =O[atTop] (fun k ↦ ‖h (x k)‖))
    (hε_littleO : ε =o[atTop] (fun k ↦ ‖h (x k)‖)) :
    Bornology.IsBounded (Set.range r) :=
  isBounded_r_of_hypotheses hf hh (.inl hseq) hconv hfeas hlicq hssosc hbox hs_bigO hε_littleO

/-- Boundedness of the penalty-parameter sequence $\{r_k\}$ for the varying-smoothing inexact
sharp augmented Lagrangian algorithm under the primal-dual regularity and error-tolerance
hypotheses. -/
theorem varyingSmooth_isBounded_r_of_hypotheses {f : Rn → ℝ} {h : Rn → Rm}
    {lamMin lamMax τ γ : ℝ} {ε s : ℕ → ℝ} {x : ℕ → Rn} {t r : ℕ → ℝ}
    {lam lamBarSeq : ℕ → Rm} {xBar : Rn} {lamBar : Rm}
    (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h)
    (hseq : IsVaryingSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBarSeq)
    (hconv : IsConvergentProjectedSeq lamMin lamMax x lam lamBarSeq xBar)
    (hfeas : xBar ∈ nlpFeasibleSet h) (hlicq : HasConstraintGradLICQ h xBar)
    (hssosc : HasEqualitySSOSC f h xBar lamBar) (hbox : lamBar ∈ multiplierBox lamMin lamMax)
    (hs_bigO : s =O[atTop] (fun k ↦ ‖h (x k)‖))
    (hε_littleO : ε =o[atTop] (fun k ↦ ‖h (x k)‖)) :
    Bornology.IsBounded (Set.range r) :=
  isBounded_r_of_hypotheses hf hh (.inr hseq) hconv hfeas hlicq hssosc hbox hs_bigO hε_littleO

end ErrorBoundAndBoundedness

section Fin2BenchmarkWitnesses

local notation "R2" => EuclideanSpace ℝ (Fin 2)
local notation "R1" => EuclideanSpace ℝ (Fin 1)

private noncomputable def e0R2 : R2 := EuclideanSpace.single 0 (1 : ℝ)
private noncomputable def e0R1 : R1 := EuclideanSpace.single 0 (1 : ℝ)
private noncomputable def benchObj (x : R2) : ℝ := (1 / 2 : ℝ) * ‖x‖ ^ 2
private noncomputable def benchLin : R2 →L[ℝ] R1 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight e0R1
private noncomputable def benchCon (x : R2) : R1 := benchLin x - e0R1

private lemma contDiff_benchObj : ContDiff ℝ 2 benchObj := contDiff_const.mul (contDiff_norm_sq ℝ)
private lemma contDiff_benchCon : ContDiff ℝ 2 benchCon := benchLin.contDiff.sub contDiff_const

private lemma hasGradientAt_benchObj (x : R2) : HasGradientAt benchObj x x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv
    (by ext v; simp)

private lemma adjoint_benchLin (lam : R1) : benchLin.adjoint lam = (lam 0) • e0R2 := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp [benchLin, e0R1, e0R2, PiLp.inner_apply, mul_comm]

private lemma benchCon_smul_e0R2 (a : ℝ) : benchCon ((1 + a) • e0R2) = a • e0R1 := by
  ext i; fin_cases i; simp [benchCon, benchLin, e0R2, e0R1]

private lemma bench_opt_at_e0R2 :
    e0R2 ∈ nlpFeasibleSet benchCon ∧ HasConstraintGradLICQ benchCon e0R2 ∧
      HasEqualitySSOSC benchObj benchCon e0R2 ((-1 : ℝ) • e0R1) ∧
      ((-1 : ℝ) • e0R1) ∈ multiplierBox (-2) 2 := by
  have hdf := contDiff_benchObj.differentiable two_ne_zero
  have hdh := contDiff_benchCon.differentiable two_ne_zero
  have hfc : ∀ x, fderiv ℝ benchCon x = benchLin := fun x ↦
    (benchLin.hasFDerivAt.sub_const e0R1).fderiv
  have hfeas : e0R2 ∈ nlpFeasibleSet benchCon :=
    (mem_nlpFeasibleSet_iff benchCon).2 (by simpa using benchCon_smul_e0R2 0)
  have hlicq : HasConstraintGradLICQ benchCon e0R2 := by
    rw [hasConstraintGradLICQ_iff_injective_adjoint (hdh e0R2), hfc, injective_iff_map_eq_zero]
    intro lam h0; rw [adjoint_benchLin] at h0
    ext i; fin_cases i; simpa [e0R2] using congr_arg (fun w : R2 ↦ w 0) h0
  have hstat : IsNLPStationaryWith benchObj benchCon e0R2 ((-1 : ℝ) • e0R1) := by
    rw [isNLPStationaryWith_iff_gradient (hdf e0R2) (hdh e0R2),
      (hasGradientAt_benchObj e0R2).gradient, hfc, adjoint_benchLin]
    exact ⟨by simp [e0R1], mem_nlpFeasibleSet_iff benchCon |>.1 hfeas⟩
  have hssosc : HasEqualitySSOSC benchObj benchCon e0R2 ((-1 : ℝ) • e0R1) := by
    rw [hasEqualitySSOSC_iff (hdf e0R2) (hdh e0R2)]; refine ⟨hstat, fun d _ hd_ne ↦ ?_⟩
    let lamBar : R1 := (-1 : ℝ) • e0R1
    let D := (InnerProductSpace.toDual ℝ R2).toLinearIsometry.toContinuousLinearMap
    have hf1 : ∀ y : R2, fderiv ℝ (fun z ↦ nlpLagrangian benchObj benchCon z lamBar) y =
        D y + (InnerProductSpace.toDual ℝ R1 lamBar).comp benchLin := fun y ↦ by
      rw [show (fun z ↦ nlpLagrangian benchObj benchCon z lamBar) =
          fun z ↦ benchObj z + ⟪lamBar, benchCon z⟫_ℝ from
        funext fun z ↦ nlpLagrangian_apply _ _ z lamBar]
      exact ((hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_benchObj y)).fun_add
        ((InnerProductSpace.toDual ℝ R1 lamBar).hasFDerivAt.comp y
          (benchLin.hasFDerivAt.sub_const e0R1))).fderiv
    have hf2 : fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ nlpLagrangian benchObj benchCon z lamBar) y)
        e0R2 = D := by simp only [hf1]; exact (D.hasFDerivAt.add_const _).fderiv
    rw [hf2]; change 0 < ⟪d, d⟫_ℝ
    rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.2 hd_ne)
  exact ⟨hfeas, hlicq, hssosc,
    mem_multiplierBox_iff.2 fun i ↦ by fin_cases i; simp [e0R1]; norm_num⟩

private lemma bench_seq_props {u t : ℕ → ℝ} (hu0 : u 0 = -1 / 2) (ht0 : t 0 = 1)
    (ht_in : ∀ k, 0 < t (k + 1) ∧ t (k + 1) < 1)
    (hu_rec : ∀ k, u (k + 1) = (t (k + 1) / (t (k + 1) + 1)) * u k) :
    let x : ℕ → R2 := fun k ↦ (1 + u k) • e0R2
    let s : ℕ → ℝ := fun k ↦ -u k
    let ε : ℕ → ℝ := fun k ↦ (u k) ^ 2
    let r : ℕ → ℝ := fun _ ↦ 1
    let lam : ℕ → R1 := fun k ↦ (-(1 + u k)) • e0R1
    (-2 : ℝ) < 2 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧
      0 < t 0 ∧ 0 < r 0 ∧ Antitone ε ∧ Tendsto ε atTop (𝓝 0) ∧
      (∀ k, 0 < s k) ∧ Bornology.IsBounded (Set.range s) ∧
      (∀ k, lam k ∈ multiplierBox (-2) 2) ∧
      (∀ k, smoothAugLagPrimalGrad benchObj benchCon (lam k) (r k) (x (k + 1)) (t (k + 1)) = 0) ∧
      (∀ k, lam (k + 1) = lam k + (r k / t (k + 1)) • benchCon (x (k + 1))) ∧
      (∀ k, r (k + 1) = if ‖benchCon (x (k + 1))‖ ≤ (1 / 2 : ℝ) * ‖benchCon (x k)‖
        then r k else 2 * r k) ∧
      IsConvergentProjectedSeq (-2) 2 x lam lam e0R2 ∧
      Tendsto lam atTop (𝓝 ((-1 : ℝ) • e0R1)) ∧ (∀ k, benchCon (x k) ≠ 0) ∧
      s =O[atTop] (fun k ↦ ‖benchCon (x k)‖) ∧ ε =o[atTop] (fun k ↦ ‖benchCon (x k)‖) := by
  intro x s ε r lam
  have hfac : ∀ k, 0 < t (k + 1) / (t (k + 1) + 1) ∧ t (k + 1) / (t (k + 1) + 1) < 1 / 2 :=
    fun k ↦ ⟨by have := (ht_in k).1; positivity,
      (div_lt_iff₀ (by linarith [(ht_in k).1])).2 (by linarith [(ht_in k).2])⟩
  have hub : ∀ k, -1 / 2 ≤ u k ∧ u k < 0 := fun k ↦ by
    induction k with
    | zero => rw [hu0]; constructor <;> norm_num
    | succ k ih =>
      rw [hu_rec k]; exact ⟨by nlinarith [(hfac k).1, (hfac k).2, ih.1, ih.2],
        mul_neg_of_pos_of_neg (hfac k).1 ih.2⟩
  have hs_step : ∀ k, s (k + 1) ≤ (1 / 2 : ℝ) * s k := fun k ↦ by
    change -u (k + 1) ≤ (1 / 2 : ℝ) * (-u k); rw [hu_rec k]; nlinarith [(hfac k).2, (hub k).2]
  have hs_pos : ∀ k, 0 < s k := fun k ↦ by change 0 < -u k; linarith [(hub k).2]
  have hs_anti : Antitone s := antitone_nat_of_succ_le fun k ↦ by linarith [hs_step k, hs_pos k]
  have hs_pow : ∀ k, s k ≤ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) := fun k ↦ by
    induction k with
    | zero => change -u 0 ≤ _; rw [hu0]; norm_num
    | succ k ih => linarith [hs_step k, show (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ)) =
        (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) by ring]
  have hs_zero : Tendsto s atTop (𝓝 0) := squeeze_zero (fun k ↦ (hs_pos k).le) hs_pow (by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_const (1 / 2 : ℝ))
  have hu_zero : Tendsto u atTop (𝓝 0) := by
    rw [show u = fun k ↦ -s k from funext fun k ↦ by simp [s]]; simpa using hs_zero.neg
  have hε_eq : ε = fun k ↦ (s k) ^ 2 := funext fun k ↦ by change (u k) ^ 2 = (-u k) ^ 2; ring
  have hε_anti : Antitone ε := fun i j hij ↦ by
    rw [hε_eq]; exact pow_le_pow_left₀ (hs_pos j).le (hs_anti hij) 2
  have hε_zero : Tendsto ε atTop (𝓝 0) := by rw [hε_eq]; simpa using hs_zero.pow 2
  have hs_bdd : Bornology.IsBounded (Set.range s) := isBounded_iff_forall_norm_le.2 ⟨1 / 2, by
    rintro _ ⟨k, rfl⟩; rw [Real.norm_of_nonneg (hs_pos k).le]
    change -u k ≤ _; linarith [(hub k).1]⟩
  have hbox_k : ∀ k, lam k ∈ multiplierBox (-2) 2 := fun k ↦ mem_multiplierBox_iff.2 fun i ↦ by
    fin_cases i; have hk := hub k; simp [lam, e0R1]; constructor <;> linarith
  have hcon_norm : ∀ k, ‖benchCon (x k)‖ = s k := fun k ↦ by
    change ‖benchCon ((1 + u k) • e0R2)‖ = -u k
    rw [benchCon_smul_e0R2, norm_smul, show ‖e0R1‖ = 1 by simp [e0R1], mul_one, Real.norm_eq_abs,
      abs_of_neg (hub k).2]
  have hlam_upd : ∀ k, lam (k + 1) = lam k + (r k / t (k + 1)) • benchCon (x (k + 1)) := fun k ↦ by
    change (-(1 + u (k + 1))) • e0R1 =
      (-(1 + u k)) • e0R1 + (1 / t (k + 1)) • benchCon ((1 + u (k + 1)) • e0R2)
    rw [benchCon_smul_e0R2, smul_smul, ← add_smul]; congr 1
    have htk : t (k + 1) ≠ 0 := (ht_in k).1.ne'
    have htk1 : t (k + 1) + 1 ≠ 0 := by linarith [(ht_in k).1]
    rw [hu_rec k]; field_simp; ring
  have hpgrad : ∀ k,
      smoothAugLagPrimalGrad benchObj benchCon (lam k) (r k) (x (k + 1)) (t (k + 1)) = 0 :=
    fun k ↦ by
      have hfc : fderiv ℝ benchCon (x (k + 1)) = benchLin :=
        (benchLin.hasFDerivAt.sub_const e0R1).fderiv
      rw [smoothAugLagPrimalGrad_eq (contDiff_benchObj.differentiable two_ne_zero _)
        (contDiff_benchCon.differentiable two_ne_zero _) (lam k) (r k) (ht_in k).1, ← hlam_upd k,
        (hasGradientAt_benchObj _).gradient, hfc, adjoint_benchLin]
      ext i; simp [x, lam, e0R1]; ring
  have hr_upd : ∀ k, r (k + 1) = if ‖benchCon (x (k + 1))‖ ≤ (1 / 2 : ℝ) * ‖benchCon (x k)‖
      then r k else 2 * r k := fun k ↦ by
    rw [hcon_norm (k + 1), hcon_norm k, ite_eq_left_iff.2 fun hnot ↦ absurd (hs_step k) hnot]
  have hconv : IsConvergentProjectedSeq (-2) 2 x lam lam e0R2 :=
    ⟨by simpa [x] using (by simpa using hu_zero.const_add 1 :
        Tendsto (fun k ↦ 1 + u k) atTop (𝓝 1)).smul_const e0R2,
      fun k ↦ (nearestPointProj_multiplierBox_eq_self (by norm_num) (hbox_k (k + 1))).symm⟩
  have hlam_tend : Tendsto lam atTop (𝓝 ((-1 : ℝ) • e0R1)) :=
    (by simpa using (hu_zero.const_add 1).neg :
      Tendsto (fun k ↦ -(1 + u k)) atTop (𝓝 (-1))).smul_const e0R1
  have hcon_ne : ∀ k, benchCon (x k) ≠ 0 := fun k h0 ↦ by
    have := hcon_norm k; rw [h0, norm_zero] at this; linarith [hs_pos k]
  have hs_bigO : s =O[atTop] (fun k ↦ ‖benchCon (x k)‖) := by
    simpa [hcon_norm] using isBigO_refl s atTop
  have hε_littleO : ε =o[atTop] (fun k ↦ ‖benchCon (x k)‖) := isLittleO_iff.2 fun c hc_pos ↦ by
    filter_upwards [hs_zero.eventually (Iio_mem_nhds hc_pos)] with k (hk : s k < c)
    rw [hε_eq, hcon_norm, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (hs_pos k).le]
    nlinarith [hs_pos k]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by linarith, by norm_num,
    hε_anti, hε_zero, hs_pos, hs_bdd, hbox_k, hpgrad, hlam_upd, hr_upd, hconv, hlam_tend,
    hcon_ne, hs_bigO, hε_littleO⟩

private noncomputable def uFixed : ℕ → ℝ
  | 0 => -1 / 2
  | k + 1 => (Real.sqrt (2 * (uFixed k) ^ 2) / (Real.sqrt (2 * (uFixed k) ^ 2) + 1)) * uFixed k

private noncomputable def tFixed : ℕ → ℝ
  | 0 => 1
  | k + 1 => Real.sqrt (2 * (uFixed k) ^ 2)

private lemma isFixedSmoothSeq_bench :
    let x : ℕ → R2 := fun k ↦ (1 + uFixed k) • e0R2
    let s : ℕ → ℝ := fun k ↦ -uFixed k
    let ε : ℕ → ℝ := fun k ↦ (uFixed k) ^ 2
    let r : ℕ → ℝ := fun _ ↦ 1
    let lam : ℕ → R1 := fun k ↦ (-(1 + uFixed k)) • e0R1
    IsFixedSmoothSeq benchObj benchCon (-2) 2 (1 / 2) 2 ε s x tFixed r lam lam ∧
      IsConvergentProjectedSeq (-2) 2 x lam lam e0R2 ∧
      Tendsto lam atTop (𝓝 ((-1 : ℝ) • e0R1)) ∧ (∀ k, benchCon (x k) ≠ 0) ∧
      s =O[atTop] (fun k ↦ ‖benchCon (x k)‖) ∧ ε =o[atTop] (fun k ↦ ‖benchCon (x k)‖) := by
  have hub : ∀ k, -1 / 2 ≤ uFixed k ∧ uFixed k < 0 := fun k ↦ by
    induction k with
    | zero => simp [uFixed]; norm_num
    | succ k ih =>
      have hpos : 0 < Real.sqrt (2 * (uFixed k) ^ 2) := Real.sqrt_pos.2 (by nlinarith [ih.2])
      have hfac1 : 0 < Real.sqrt (2 * (uFixed k) ^ 2) / (Real.sqrt (2 * (uFixed k) ^ 2) + 1) := by
        positivity
      have hfac2 : Real.sqrt (2 * (uFixed k) ^ 2) / (Real.sqrt (2 * (uFixed k) ^ 2) + 1) < 1 :=
        (div_lt_one (by linarith)).2 (by linarith)
      simp only [uFixed]; exact ⟨by nlinarith, mul_neg_of_pos_of_neg hfac1 ih.2⟩
  have ht_in : ∀ k, 0 < tFixed (k + 1) ∧ tFixed (k + 1) < 1 := fun k ↦ by
    simp only [tFixed]; have hk := hub k
    refine ⟨Real.sqrt_pos.2 (by nlinarith [hk.2]), ?_⟩
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith [hk.1, hk.2])
  obtain ⟨hlu, hτ0, hτ1, hγ, ht0, hr0, hεa, hε0, hs0, hsb, hboxk, hpgrad, hlamu, hru,
    hconv, hlam_tend, hcon_ne, hs_bigO, hε_lo⟩ :=
    bench_seq_props (u := uFixed) (t := tFixed) rfl rfl ht_in (fun _ ↦ rfl)
  refine ⟨?_, hconv, hlam_tend, hcon_ne, hs_bigO, hε_lo⟩
  rw [isFixedSmoothSeq_def]
  refine ⟨hlu, hτ0, hτ1, hγ, ht0, hr0, hεa, hε0, hs0, hsb, hboxk, fun k ↦ ?_,
    fun k ↦ by rw [hpgrad k, norm_zero]; exact sq_nonneg _, hlamu, hru⟩
  simp only [tFixed, benchCon_smul_e0R2, norm_smul, show ‖e0R1‖ = 1 by simp [e0R1], mul_one,
    Real.norm_eq_abs, sq_abs]; ring_nf

/-- Counterexample on $\mathbb{R}^2$ demonstrating that without stationarity of
$(\bar{x}, \bar{\lambda})$, a fixed-smoothing execution can satisfy primal convergence with
multiplier-box projection, feasibility, LICQ, and $\bar{\lambda} \in [\lambda_{\min},
\lambda_{\max}]^m$ while $\bar{\lambda}^k$ does not converge to $\bar{\lambda}$. -/
theorem exists_fixedSmoothSeq_not_tendsto_lamBar_without_stationarity :
    ∃ (f : R2 → ℝ) (h : R2 → R1) (lamMin lamMax τ γ : ℝ) (ε s : ℕ → ℝ) (x : ℕ → R2)
      (t r : ℕ → ℝ) (lam lamBarSeq : ℕ → R1) (xBar : R2) (lamWrong : R1),
      ContDiff ℝ 2 f ∧ ContDiff ℝ 2 h ∧
      IsFixedSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBarSeq ∧
      IsConvergentProjectedSeq lamMin lamMax x lam lamBarSeq xBar ∧
      xBar ∈ nlpFeasibleSet h ∧ HasConstraintGradLICQ h xBar ∧
      lamWrong ∈ multiplierBox lamMin lamMax ∧ ¬ Tendsto lamBarSeq atTop (𝓝 lamWrong) := by
  obtain ⟨hseq, hconv, hlam_tend, _, _, _⟩ := isFixedSmoothSeq_bench
  obtain ⟨hfeas, hlicq, _, _⟩ := bench_opt_at_e0R2
  let lamWrong : R1 := (1 : ℝ) • e0R1
  have hwrong_box : lamWrong ∈ multiplierBox (-2) 2 :=
    mem_multiplierBox_iff.2 fun i ↦ by fin_cases i; simp [lamWrong, e0R1]; norm_num
  refine ⟨benchObj, benchCon, -2, 2, 1 / 2, 2, _, _, _, tFixed, _, _, _, e0R2, lamWrong,
    contDiff_benchObj, contDiff_benchCon, hseq, hconv, hfeas, hlicq, hwrong_box, fun hbad ↦ ?_⟩
  have h0 : (-1 : ℝ) = 1 := by
    simpa [lamWrong, e0R1] using congr_arg (fun w : R1 ↦ w 0) (tendsto_nhds_unique hlam_tend hbad)
  norm_num at h0

/-- Joint non-vacuity witness on $\mathbb{R}^2$ ($n = 2, m = 1$) satisfying all hypotheses of
`fixedSmooth_isBounded_r_of_hypotheses` with strictly infeasible iterates $h(x^k) \ne 0$. -/
theorem exists_fixedSmoothSeq_joint_witness_fin2 :
    ∃ (f : R2 → ℝ) (h : R2 → R1) (lamMin lamMax τ γ : ℝ) (ε s : ℕ → ℝ) (x : ℕ → R2)
      (t r : ℕ → ℝ) (lam lamBarSeq : ℕ → R1) (xBar : R2) (lamBar : R1),
      ContDiff ℝ 2 f ∧ ContDiff ℝ 2 h ∧
      IsFixedSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBarSeq ∧
      IsConvergentProjectedSeq lamMin lamMax x lam lamBarSeq xBar ∧
      xBar ∈ nlpFeasibleSet h ∧ HasConstraintGradLICQ h xBar ∧
      HasEqualitySSOSC f h xBar lamBar ∧ lamBar ∈ multiplierBox lamMin lamMax ∧
      (∀ k, h (x k) ≠ 0) ∧ s =O[atTop] (fun k ↦ ‖h (x k)‖) ∧ ε =o[atTop] (fun k ↦ ‖h (x k)‖) ∧
      Bornology.IsBounded (Set.range r) := by
  obtain ⟨hseq, hconv, _, hcon_ne, hs_bigO, hε_lo⟩ := isFixedSmoothSeq_bench
  obtain ⟨hfeas, hlicq, hssosc, hbox⟩ := bench_opt_at_e0R2
  exact ⟨benchObj, benchCon, -2, 2, 1 / 2, 2, _, _, _, tFixed, _, _, _, e0R2, (-1 : ℝ) • e0R1,
    contDiff_benchObj, contDiff_benchCon, hseq, hconv, hfeas, hlicq, hssosc, hbox, hcon_ne,
    hs_bigO, hε_lo, fixedSmooth_isBounded_r_of_hypotheses contDiff_benchObj contDiff_benchCon
      hseq hconv hfeas hlicq hssosc hbox hs_bigO hε_lo⟩

private lemma exists_var_next {u : ℝ} (hu_low : -1 / 2 ≤ u) (hu_neg : u < 0) :
    ∃ v : ℝ, -1 / 2 ≤ v ∧ v < 0 ∧
      v = (Real.sqrt (v ^ 2 + (-u) ^ 2) / (Real.sqrt (v ^ 2 + (-u) ^ 2) + 1)) * u := by
  let ψ : ℝ → ℝ := fun v ↦ v * (1 + (Real.sqrt (v ^ 2 + (-u) ^ 2))⁻¹) - u
  have hrad_pos : ∀ v : ℝ, 0 < v ^ 2 + (-u) ^ 2 := fun v ↦ by nlinarith
  have hcont : ContinuousOn ψ (Set.Icc u 0) := Continuous.continuousOn
    ((continuous_id.mul (continuous_const.add
      ((Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const)).inv₀
        fun v ↦ (Real.sqrt_pos.2 (hrad_pos v)).ne'))).sub continuous_const)
  have hψu : ψ u < 0 := by
    change u * (1 + _) - u < 0
    linarith [mul_neg_of_neg_of_pos hu_neg (inv_pos.2 (Real.sqrt_pos.2 (hrad_pos u)))]
  obtain ⟨v, hv_mem, hv_eq⟩ :=
    intermediate_value_Icc hu_neg.le hcont ⟨hψu.le, by change 0 * _ - u ≥ 0; linarith⟩
  let tv := Real.sqrt (v ^ 2 + (-u) ^ 2); have htv_pos : 0 < tv := Real.sqrt_pos.2 (hrad_pos v)
  have hv_rel : v * (1 + tv⁻¹) = u := sub_eq_zero.1 hv_eq
  have hv_sol : v = (tv / (tv + 1)) * u := by
    have hne1 : tv ≠ 0 := htv_pos.ne'; have hne2 : tv + 1 ≠ 0 := by linarith
    have h1 : 1 + tv⁻¹ = (tv + 1) / tv := by field_simp
    rw [h1] at hv_rel; rw [← hv_rel]; field_simp
  exact ⟨v, hu_low.trans hv_mem.1,
    by rw [hv_sol]; exact mul_neg_of_pos_of_neg (by positivity) hu_neg, hv_sol⟩

private noncomputable def uVarPair : ℕ → {v : ℝ // -1 / 2 ≤ v ∧ v < 0}
  | 0 => ⟨-1 / 2, le_rfl, by norm_num⟩
  | k + 1 =>
      let h := exists_var_next (uVarPair k).2.1 (uVarPair k).2.2
      ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.1⟩

private noncomputable def uVar (k : ℕ) : ℝ := (uVarPair k).1

private noncomputable def tVar : ℕ → ℝ
  | 0 => 1
  | k + 1 => Real.sqrt ((uVar (k + 1)) ^ 2 + (-uVar k) ^ 2)

/-- Joint non-vacuity witness on $\mathbb{R}^2$ ($n = 2, m = 1$) satisfying all hypotheses of
`varyingSmooth_isBounded_r_of_hypotheses` with strictly infeasible iterates $h(x^k) \ne 0$. -/
theorem exists_varyingSmoothSeq_joint_witness_fin2 :
    ∃ (f : R2 → ℝ) (h : R2 → R1) (lamMin lamMax τ γ : ℝ) (ε s : ℕ → ℝ) (x : ℕ → R2)
      (t r : ℕ → ℝ) (lam lamBarSeq : ℕ → R1) (xBar : R2) (lamBar : R1),
      ContDiff ℝ 2 f ∧ ContDiff ℝ 2 h ∧
      IsVaryingSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBarSeq ∧
      IsConvergentProjectedSeq lamMin lamMax x lam lamBarSeq xBar ∧
      xBar ∈ nlpFeasibleSet h ∧ HasConstraintGradLICQ h xBar ∧
      HasEqualitySSOSC f h xBar lamBar ∧ lamBar ∈ multiplierBox lamMin lamMax ∧
      (∀ k, h (x k) ≠ 0) ∧ s =O[atTop] (fun k ↦ ‖h (x k)‖) ∧ ε =o[atTop] (fun k ↦ ‖h (x k)‖) ∧
      Bornology.IsBounded (Set.range r) := by
  have ht_in : ∀ k, 0 < tVar (k + 1) ∧ tVar (k + 1) < 1 := fun k ↦ by
    simp only [tVar]; have hk := (uVarPair k).2; have hk1 := (uVarPair (k + 1)).2
    have h1 : (uVar (k + 1)) ^ 2 ≤ 1 / 4 := by
      change ((uVarPair _).1) ^ 2 ≤ _; nlinarith [hk1.1, hk1.2]
    have h2 : (-uVar k) ^ 2 ≤ 1 / 4 := by change (-(uVarPair k).1) ^ 2 ≤ _; nlinarith [hk.1, hk.2]
    refine ⟨Real.sqrt_pos.2 (by change 0 < _ + (-(uVarPair k).1) ^ 2; nlinarith [hk.2]), ?_⟩
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hu_rec : ∀ k, uVar (k + 1) = (tVar (k + 1) / (tVar (k + 1) + 1)) * uVar k := fun k ↦
    (Classical.choose_spec (exists_var_next (uVarPair k).2.1 (uVarPair k).2.2)).2.2
  obtain ⟨hlu, hτ0, hτ1, hγ, ht0, hr0, hεa, hε0, hs0, hsb, hboxk, hpgrad, hlamu, hru,
    hconv, _, hcon_ne, hs_bigO, hε_lo⟩ := bench_seq_props rfl rfl ht_in hu_rec
  obtain ⟨hfeas, hlicq, hssosc, hbox⟩ := bench_opt_at_e0R2
  let x : ℕ → R2 := fun k ↦ (1 + uVar k) • e0R2
  let s : ℕ → ℝ := fun k ↦ -uVar k; let ε : ℕ → ℝ := fun k ↦ (uVar k) ^ 2
  let r : ℕ → ℝ := fun _ ↦ 1; let lam : ℕ → R1 := fun k ↦ (-(1 + uVar k)) • e0R1
  have hseq : IsVaryingSmoothSeq benchObj benchCon (-2) 2 (1 / 2) 2 ε s x tVar r lam lam := by
    rw [isVaryingSmoothSeq_def]
    refine ⟨hlu, hτ0, hτ1, hγ, ht0, hr0, hεa, hε0, hs0, hsb, hboxk, fun k ↦ (ht_in k).1,
      fun k ↦ ?_, hlamu, hru⟩
    have hdf := contDiff_benchObj.differentiable two_ne_zero
    have hdh := contDiff_benchCon.differentiable two_ne_zero
    have htsq : (tVar (k + 1)) ^ 2 = ‖benchCon (x (k + 1))‖ ^ 2 + (s k) ^ 2 := by
      simp only [tVar, x, s, benchCon_smul_e0R2, norm_smul, show ‖e0R1‖ = 1 by simp [e0R1],
        mul_one, Real.norm_eq_abs, sq_abs]
      exact Real.sq_sqrt (by positivity)
    have hnorm_sq := norm_sq_gradient_barrierAugLagReal (hdf (x (k + 1))) (hdh (x (k + 1)))
      (lam k) (r k) (s k) (ht_in k).1
    rw [hpgrad k, norm_zero, ← htsq, div_self (sq_pos_of_pos (ht_in k).1).ne', sub_self, mul_zero]
      at hnorm_sq
    have h0 : ‖∇ (barrierAugLagReal benchObj benchCon (lam k) (r k) (s k))
        (WithLp.toLp 2 (x (k + 1), tVar (k + 1)))‖ ^ 2 = 0 := by linarith [hnorm_sq]
    rw [sq_eq_zero_iff.1 h0]; exact sq_nonneg _
  exact ⟨benchObj, benchCon, -2, 2, 1 / 2, 2, ε, s, x, tVar, r, lam, lam, e0R2,
    (-1 : ℝ) • e0R1, contDiff_benchObj, contDiff_benchCon, hseq, hconv, hfeas, hlicq, hssosc,
    hbox, hcon_ne, hs_bigO, hε_lo, varyingSmooth_isBounded_r_of_hypotheses contDiff_benchObj
      contDiff_benchCon hseq hconv hfeas hlicq hssosc hbox hs_bigO hε_lo⟩

/-- Joint non-vacuity witness on $\mathbb{R}^2$ ($n = 2, m = 1$) instantiating `IsInexactSmoothSeq`
and all hypotheses of `isBounded_r_of_hypotheses` with strictly infeasible iterates
$h(x^k) \ne 0$. -/
theorem exists_inexactSmoothSeq_joint_witness_fin2 :
    ∃ (f : R2 → ℝ) (h : R2 → R1) (lamMin lamMax τ γ : ℝ) (ε s : ℕ → ℝ) (x : ℕ → R2)
      (t r : ℕ → ℝ) (lam lamBarSeq : ℕ → R1) (xBar : R2) (lamBar : R1),
      ContDiff ℝ 2 f ∧ ContDiff ℝ 2 h ∧
      IsInexactSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBarSeq ∧
      IsConvergentProjectedSeq lamMin lamMax x lam lamBarSeq xBar ∧
      xBar ∈ nlpFeasibleSet h ∧ HasConstraintGradLICQ h xBar ∧
      HasEqualitySSOSC f h xBar lamBar ∧ lamBar ∈ multiplierBox lamMin lamMax ∧
      (∀ k, h (x k) ≠ 0) ∧ s =O[atTop] (fun k ↦ ‖h (x k)‖) ∧ ε =o[atTop] (fun k ↦ ‖h (x k)‖) ∧
      Bornology.IsBounded (Set.range r) := by
  obtain ⟨f, h, lamMin, lamMax, τ, γ, ε, s, x, t, r, lam, lamBarSeq, xBar, lamBar,
    hf, hh, hseq, hconv, hfeas, hlicq, hssosc, hbox, hcon_ne, hs_bigO, hε_lo, hrbdd⟩ :=
    exists_fixedSmoothSeq_joint_witness_fin2
  exact ⟨f, h, lamMin, lamMax, τ, γ, ε, s, x, t, r, lam, lamBarSeq, xBar, lamBar,
    hf, hh, .inl hseq, hconv, hfeas, hlicq, hssosc, hbox, hcon_ne, hs_bigO, hε_lo, hrbdd⟩

end Fin2BenchmarkWitnesses

end Papers.arxiv_2410_03050
