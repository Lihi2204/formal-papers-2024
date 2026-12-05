module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Schuett, "Application of
   Stochastic Control Algorithms for the Improvement of the Electron Injection Efficiency of
   BESSY II", arXiv:2405.08824 (v1), https://arxiv.org/abs/2405.08824v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.Integral

/-!
# Finite-Horizon Markov Decision Processes and Reward Iteration

This module formalizes finite-horizon Markov decision models, trajectory spaces, measurable
decision rules and policies, policy-induced conditional trajectory kernels and path measures,
extended-real integration under the upper-reward integrability assumption `(A_N)`, policy value
and optimal value functions, and the reward iteration theorem from `arXiv:2405.08824v1`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_08824.FiniteHorizonMDP`: finite-horizon Markov decision model
  `(E, A, p, p₀, r, β, g)` with planning horizon `N : ℕ` and discount factor `β ∈ (0, 1]`.
* `Papers.arxiv_2405_08824.Trajectory`, `Papers.arxiv_2405_08824.stateProj`: canonical product
  trajectory space `E^{N+1}` and coordinate process `X_n`.
* `Papers.arxiv_2405_08824.DecisionRule`, `Papers.arxiv_2405_08824.Policy`: measurable
  state-to-action maps `f : E → A` and finite-horizon policy sequences `π = (f_0, …, f_{N-1})`.
* `Papers.arxiv_2405_08824.FiniteHorizonMDP.condPathKernel`,
  `Papers.arxiv_2405_08824.FiniteHorizonMDP.pathMeasure`,
  `Papers.arxiv_2405_08824.pathMeasure_unique`: policy-induced conditional trajectory kernels
  `ℙ_{n,x}^π`, initial path measure `ℙ_x^π`, one-step Markov property, and uniqueness.
* `Papers.arxiv_2405_08824.erealIntegral`,
  `Papers.arxiv_2405_08824.FiniteHorizonMDP.IsUpperRewardIntegrable`,
  `Papers.arxiv_2405_08824.FiniteHorizonMDP.policyValue`,
  `Papers.arxiv_2405_08824.FiniteHorizonMDP.valueFunction`,
  `Papers.arxiv_2405_08824.FiniteHorizonMDP.IsOptimalPolicy`: extended-real expectation,
  assumption `(A_N)`, expected policy reward `V_{n,π}`, value function `V_n`, and policy
  optimality.
* `Papers.arxiv_2405_08824.reward_iteration`, `Papers.arxiv_2405_08824.policyValue_last`,
  `Papers.arxiv_2405_08824.valueFunction_last`,
  `Papers.arxiv_2405_08824.reward_iteration_real`: backward reward iteration in `EReal` under
  `(A_N)` and in `ℝ` under bounded rewards.

## Source correspondence

* Section 2.1 (`main.tex` lines 228–314) of `arXiv:2405.08824v1`.
* Section 2.2 (`main.tex` lines 318–353) of `arXiv:2405.08824v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_08824

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Finite-Horizon Markov Decision Models -/

/-- A finite-horizon Markov decision model `(E, A, p, p₀, r, β, g)` with planning horizon `N`,
Markov transition kernel `p` from `E × A` to `E`, initial probability measure `p₀` on `E`,
measurable stage reward `r : E × A → ℝ`, discount factor `β ∈ (0, 1]`, and measurable terminal
reward `g : E → ℝ`. -/
structure FiniteHorizonMDP (E A : Type*) [MeasurableSpace E] [MeasurableSpace A] where
  /-- Planning horizon `N ∈ ℕ`. -/
  N : ℕ
  /-- Stochastic transition kernel from state-action pairs `E × A` to next states in `E`. -/
  p : Kernel (E × A) E
  /-- The transition kernel `p` is a Markov kernel. -/
  isMarkov_p : IsMarkovKernel p
  /-- Initial probability distribution on the state space `E`. -/
  p₀ : Measure E
  /-- The initial distribution `p₀` is a probability measure. -/
  isProb_p₀ : IsProbabilityMeasure p₀
  /-- One-step reward function `r : E × A → ℝ`. -/
  r : E × A → ℝ
  /-- Measurability of the one-step reward function `r`. -/
  measurable_r : Measurable r
  /-- Discount factor `β ∈ (0, 1]`. -/
  β : ℝ
  /-- Strict positivity `0 < β` of the discount factor. -/
  β_pos : 0 < β
  /-- Upper bound `β ≤ 1` on the discount factor. -/
  β_le_one : β ≤ 1
  /-- Terminal reward function `g : E → ℝ`. -/
  g : E → ℝ
  /-- Measurability of the terminal reward function `g`. -/
  measurable_g : Measurable g

section MDPBasic

variable {E A : Type*} [MeasurableSpace E] [MeasurableSpace A]

/-- Typeclass instance registering `M.p` as a Markov kernel. -/
instance instIsMarkovKernelP (M : FiniteHorizonMDP E A) : IsMarkovKernel M.p := M.isMarkov_p

/-- Typeclass instance registering `M.p₀` as a probability measure. -/
instance instIsProbabilityMeasureP₀ (M : FiniteHorizonMDP E A) : IsProbabilityMeasure M.p₀ :=
  M.isProb_p₀

/-- Nonnegativity of the discount factor `β`. -/
theorem FiniteHorizonMDP.β_nonneg (M : FiniteHorizonMDP E A) : 0 ≤ M.β := M.β_pos.le

/-- Nonnegativity of powers `β ^ k` of the discount factor. -/
theorem FiniteHorizonMDP.β_pow_nonneg (M : FiniteHorizonMDP E A) (k : ℕ) : 0 ≤ M.β ^ k :=
  pow_nonneg M.β_nonneg k

/-- Strict positivity of powers `β ^ k` of the discount factor. -/
theorem FiniteHorizonMDP.β_pow_pos (M : FiniteHorizonMDP E A) (k : ℕ) : 0 < M.β ^ k :=
  pow_pos M.β_pos k

/-- Each power `β ^ k` of the discount factor is at most `1`. -/
theorem FiniteHorizonMDP.β_pow_le_one (M : FiniteHorizonMDP E A) (k : ℕ) : M.β ^ k ≤ 1 :=
  pow_le_one₀ M.β_nonneg M.β_le_one

end MDPBasic

/-! ### Trajectory Space and Coordinate Process -/

/-- Canonical finite-horizon trajectory space `Ω = E^{N+1}`, equipped automatically with the
product measurable space `⨂_{n=0}^N 𝓔` when `E` carries a measurable space. -/
abbrev Trajectory (N : ℕ) (E : Type*) : Type _ := Fin (N + 1) → E

/-- Coordinate projection `X_n(ω) = ω_n` evaluating a trajectory at time step `n`. -/
def stateProj {N : ℕ} {E : Type*} (n : Fin (N + 1)) (ω : Trajectory N E) : E := ω n

theorem stateProj_def {N : ℕ} {E : Type*} (n : Fin (N + 1)) :
    stateProj (N := N) (E := E) n = fun ω ↦ ω n := by rfl

@[simp]
theorem stateProj_apply {N : ℕ} {E : Type*} (n : Fin (N + 1)) (ω : Trajectory N E) :
    stateProj n ω = ω n := by rfl

/-- Each coordinate map `X_n : Trajectory N E → E` is measurable with respect to the product
σ-algebra. -/
theorem measurable_stateProj {N : ℕ} {E : Type*} [MeasurableSpace E] (n : Fin (N + 1)) :
    Measurable (stateProj (N := N) (E := E) n) := by
  rw [stateProj_def]
  exact measurable_pi_apply n

/-! ### Decision Rules and Policies -/

/-- A measurable decision rule `f : E → A` mapping states to actions. -/
structure DecisionRule (E A : Type*) [MeasurableSpace E] [MeasurableSpace A] where
  /-- Underlying state-to-action map. -/
  toFun : E → A
  /-- Measurability of the underlying map. -/
  measurable_toFun : Measurable toFun

section Policies

variable {E A : Type*} [MeasurableSpace E] [MeasurableSpace A]

/-- Coercion of a `DecisionRule` to an ordinary function `E → A`. -/
instance instFunLikeDecisionRule : FunLike (DecisionRule E A) E A where
  coe f := f.toFun
  coe_injective f₁ f₂ h := by cases f₁; cases f₂; congr

@[ext]
theorem DecisionRule.ext {f₁ f₂ : DecisionRule E A} (h : ∀ x, f₁ x = f₂ x) : f₁ = f₂ :=
  DFunLike.ext f₁ f₂ h

@[simp]
theorem DecisionRule.toFun_eq_coe (f : DecisionRule E A) : f.toFun = ⇑f := by rfl

@[simp]
theorem DecisionRule.coe_mk (f : E → A) (hf : Measurable f) : ⇑(DecisionRule.mk f hf) = f := by
  rfl

@[simp]
theorem DecisionRule.mk_apply (f : E → A) (hf : Measurable f) (x : E) :
    (DecisionRule.mk f hf) x = f x := by rfl

/-- Every decision rule is measurable as a function `E → A`. -/
theorem DecisionRule.measurable (f : DecisionRule E A) : Measurable (⇑f) := f.measurable_toFun

/-- Constant decision rule mapping every state `x : E` to a fixed action `a : A`. -/
def DecisionRule.const (a : A) : DecisionRule E A := ⟨fun _ ↦ a, measurable_const⟩

theorem DecisionRule.const_def (a : A) : ⇑(DecisionRule.const (E := E) a) = fun _ ↦ a := by rfl

@[simp]
theorem DecisionRule.const_apply (a : A) (x : E) : DecisionRule.const (E := E) a x = a := by rfl

/-- When the action space `A` is nonempty, the type of measurable decision rules is nonempty. -/
instance instNonemptyDecisionRule [Nonempty A] : Nonempty (DecisionRule E A) :=
  ⟨DecisionRule.const (Classical.arbitrary A)⟩

end Policies

/-- A finite-horizon policy `π = (f_0, …, f_{N-1}) ∈ Ξ` assigning a measurable decision rule to
each decision epoch `0, …, N - 1`. -/
abbrev Policy (N : ℕ) (E A : Type*) [MeasurableSpace E] [MeasurableSpace A] : Type _ :=
  Fin N → DecisionRule E A

/-- Constant policy applying the fixed action `a : A` at every decision epoch. -/
def Policy.const (N : ℕ) {E A : Type*} [MeasurableSpace E] [MeasurableSpace A] (a : A) :
    Policy N E A := fun _ ↦ DecisionRule.const a

theorem Policy.const_def (N : ℕ) {E A : Type*} [MeasurableSpace E] [MeasurableSpace A] (a : A) :
    Policy.const (E := E) N a = fun _ ↦ DecisionRule.const a := by rfl

@[simp]
theorem Policy.const_apply (N : ℕ) {E A : Type*} [MeasurableSpace E] [MeasurableSpace A]
    (a : A) (n : Fin N) : Policy.const (E := E) N a n = DecisionRule.const a := by rfl

/-- When the action space `A` is nonempty, the set `Ξ` of all policies is nonempty. -/
instance instNonemptyPolicy {N : ℕ} {E A : Type*} [MeasurableSpace E] [MeasurableSpace A]
    [Nonempty A] : Nonempty (Policy N E A) :=
  ⟨Policy.const N (Classical.arbitrary A)⟩

/-! ### Policy-Induced Transition Kernels and Path Measures -/

section PathMeasures

variable {E A : Type*} [MeasurableSpace E] [MeasurableSpace A]

/-- One-step state transition kernel `B ↦ p(B | x, f(x))` induced by a decision rule `f`. -/
noncomputable def FiniteHorizonMDP.stepKernel (M : FiniteHorizonMDP E A)
    (f : DecisionRule E A) : Kernel E E :=
  M.p ∘ₖ Kernel.deterministic (fun x ↦ (x, f x)) (measurable_id.prodMk f.measurable)

theorem stepKernel_def (M : FiniteHorizonMDP E A) (f : DecisionRule E A) :
    M.stepKernel f =
      M.p ∘ₖ Kernel.deterministic (fun x ↦ (x, f x)) (measurable_id.prodMk f.measurable) := by
  rfl

/-- The one-step transition kernel under any decision rule is a Markov kernel. -/
instance instIsMarkovKernelStepKernel (M : FiniteHorizonMDP E A) (f : DecisionRule E A) :
    IsMarkovKernel (M.stepKernel f) := by
  rw [stepKernel_def]; infer_instance

@[simp]
theorem stepKernel_apply (M : FiniteHorizonMDP E A) (f : DecisionRule E A) (x : E) :
    M.stepKernel f x = M.p (x, f x) := by
  ext s hs
  rw [stepKernel_def, Kernel.comp_apply' _ _ _ hs,
    Kernel.lintegral_deterministic' _ (M.p.measurable_coe hs)]

/-- Lebesgue integration against `M.stepKernel f x` reduces to integration against
`M.p (x, f x)`. -/
theorem lintegral_stepKernel (M : FiniteHorizonMDP E A) (f : DecisionRule E A) (x : E)
    (h : E → ℝ≥0∞) : ∫⁻ y, h y ∂(M.stepKernel f x) = ∫⁻ y, h y ∂(M.p (x, f x)) := by
  rw [stepKernel_apply]

private def spliceTraj {N : ℕ} (n : ℕ) (q : E × Trajectory N E) : Trajectory N E :=
  fun i ↦ if (i : ℕ) ≤ n then q.1 else q.2 i

private lemma measurable_spliceTraj {N : ℕ} (n : ℕ) :
    Measurable (spliceTraj (E := E) (N := N) n) := by
  refine Measurable.of_eval fun (i : Fin (N + 1)) ↦ ?_
  dsimp only [spliceTraj]
  by_cases hi : (i : ℕ) ≤ n
  · simp only [hi, ↓reduceIte]; exact measurable_fst
  · simp only [hi, ↓reduceIte]; exact (measurable_pi_apply i).comp measurable_snd

private noncomputable def condPathKernelAux (M : FiniteHorizonMDP E A) (π : Policy M.N E A) :
    (n : ℕ) → n ≤ M.N → Kernel E (Trajectory M.N E)
  | n, _ =>
    if hlt : n < M.N then
      let next := condPathKernelAux M π (n + 1) (by omega)
      (Kernel.id ×ₖ (next ∘ₖ M.stepKernel (π ⟨n, hlt⟩))).map (spliceTraj n)
    else
      Kernel.deterministic (fun x (_ : Fin (M.N + 1)) ↦ x)
        (Measurable.of_eval fun _ ↦ measurable_id)
termination_by n _ => M.N - n

private lemma fin_backwards_induction {N : ℕ} (P : Fin (N + 1) → Prop)
    (h_last : P (Fin.last N)) (h_step : ∀ n : Fin N, P n.succ → P n.castSucc)
    (m : Fin (N + 1)) : P m := by
  suffices ∀ k (m : Fin (N + 1)), N - (m : ℕ) = k → P m from this (N - (m : ℕ)) m rfl
  intro k
  induction k with
  | zero =>
    intro m hm
    have hm_eq : m = Fin.last N := Fin.ext (by simp; omega)
    exact hm_eq ▸ h_last
  | succ k ih =>
    intro m hm
    let n : Fin N := ⟨(m : ℕ), by omega⟩
    have hm_eq : m = n.castSucc := Fin.ext rfl
    rw [hm_eq]
    exact h_step n (ih n.succ (by simp [n]; omega))

/-- Conditional trajectory kernel `ℙ_{n,x}^π` starting at epoch `n` in state `x`, fixing
coordinates `0, …, n` to `x` and evolving subsequent states `k + 1` via `M.stepKernel (π k)`. -/
noncomputable def FiniteHorizonMDP.condPathKernel (M : FiniteHorizonMDP E A)
    (π : Policy M.N E A) (n : Fin (M.N + 1)) : Kernel E (Trajectory M.N E) :=
  condPathKernelAux M π (n : ℕ) (Nat.le_of_lt_succ n.isLt)

/-- At the terminal horizon `N`, `condPathKernel` is the deterministic constant-trajectory
kernel. -/
theorem condPathKernel_last (M : FiniteHorizonMDP E A) (π : Policy M.N E A) :
    M.condPathKernel π (Fin.last M.N) =
      Kernel.deterministic (fun x (_ : Fin (M.N + 1)) ↦ x)
        (Measurable.of_eval fun _ ↦ measurable_id) := by
  simp [FiniteHorizonMDP.condPathKernel, condPathKernelAux]

@[simp]
theorem condPathKernel_last_apply (M : FiniteHorizonMDP E A) (π : Policy M.N E A) (x : E) :
    M.condPathKernel π (Fin.last M.N) x = Measure.dirac (fun _ ↦ x) := by
  rw [condPathKernel_last, Kernel.deterministic_apply]

/-- Recursive characterization of `condPathKernel` at `n.castSucc` in terms of `n.succ` and the
one-step transition kernel `M.stepKernel (π n)`. -/
theorem condPathKernel_castSucc (M : FiniteHorizonMDP E A) (π : Policy M.N E A) (n : Fin M.N) :
    M.condPathKernel π n.castSucc =
      (Kernel.id ×ₖ (M.condPathKernel π n.succ ∘ₖ M.stepKernel (π n))).map
        (fun q : E × Trajectory M.N E ↦
          fun i : Fin (M.N + 1) ↦ if (i : ℕ) ≤ (n : ℕ) then q.1 else q.2 i) := by
  simp only [FiniteHorizonMDP.condPathKernel, Fin.val_castSucc, Fin.val_succ]
  conv_lhs => rw [condPathKernelAux]
  simp only [n.isLt, ↓reduceDIte, Fin.eta]
  rfl

/-- Every conditional trajectory kernel `ℙ_{n,x}^π` is a Markov kernel. -/
instance instIsMarkovKernelCondPathKernel (M : FiniteHorizonMDP E A) (π : Policy M.N E A)
    (n : Fin (M.N + 1)) : IsMarkovKernel (M.condPathKernel π n) := by
  refine fin_backwards_induction (fun m ↦ IsMarkovKernel (M.condPathKernel π m)) ?_ ?_ n
  · rw [condPathKernel_last]; infer_instance
  · intro m ih
    rw [condPathKernel_castSucc]
    exact Kernel.IsMarkovKernel.map _ (measurable_spliceTraj (m : ℕ))

/-- Policy-induced trajectory probability measure `ℙ_x^π := ℙ_{0,x}^π` starting from initial
state `x` at time `0`. -/
noncomputable def FiniteHorizonMDP.pathMeasure (M : FiniteHorizonMDP E A) (π : Policy M.N E A)
    (x : E) : Measure (Trajectory M.N E) :=
  M.condPathKernel π 0 x

theorem pathMeasure_def (M : FiniteHorizonMDP E A) (π : Policy M.N E A) :
    M.pathMeasure π = fun x ↦ M.condPathKernel π 0 x := by rfl

theorem pathMeasure_apply (M : FiniteHorizonMDP E A) (π : Policy M.N E A) (x : E) :
    M.pathMeasure π x = M.condPathKernel π 0 x := by rfl

/-- For every policy `π` and initial state `x`, `ℙ_x^π` is a probability measure on `E^{N+1}`. -/
instance instIsProbabilityMeasurePathMeasure (M : FiniteHorizonMDP E A) (π : Policy M.N E A)
    (x : E) : IsProbabilityMeasure (M.pathMeasure π x) := by
  rw [pathMeasure_apply]; infer_instance

/-- Exact Lebesgue disintegration of `condPathKernel` at `n.castSucc` along one transition
step. -/
theorem lintegral_condPathKernel_castSucc (M : FiniteHorizonMDP E A) (π : Policy M.N E A)
    (n : Fin M.N) (x : E) {F : Trajectory M.N E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F ω ∂(M.condPathKernel π n.castSucc x) =
      ∫⁻ x', (∫⁻ ω, F (fun i ↦ if (i : ℕ) ≤ (n : ℕ) then x else ω i)
        ∂(M.condPathKernel π n.succ x')) ∂(M.p (x, π n x)) := by
  have hsm : Measurable (spliceTraj (E := E) (N := M.N) (n : ℕ)) := measurable_spliceTraj (n : ℕ)
  rw [condPathKernel_castSucc]
  change ∫⁻ ω, F ω ∂((Kernel.id ×ₖ (M.condPathKernel π n.succ ∘ₖ M.stepKernel (π n))).map
    (spliceTraj (n : ℕ)) x) = _
  rw [Kernel.lintegral_map _ hsm x hF,
    Kernel.lintegral_id_prod (f := fun q ↦ F (spliceTraj (n : ℕ) q)) (hF.comp hsm),
    Kernel.lintegral_comp _ _ x (g := fun ω ↦ F (spliceTraj (n : ℕ) (x, ω)))
      (hF.comp (hsm.comp (measurable_const.prodMk measurable_id))),
    stepKernel_apply]
  rfl

/-- Under `ℙ_{n,x}^π`, the coordinate `X_n` has law `δ_x`. -/
@[simp]
theorem map_stateProj_condPathKernel (M : FiniteHorizonMDP E A) (π : Policy M.N E A)
    (n : Fin (M.N + 1)) (x : E) :
    (M.condPathKernel π n x).map (stateProj n) = Measure.dirac x := by
  ext s hs
  rw [Measure.map_apply (measurable_stateProj n) hs, Measure.dirac_apply' x hs]
  refine fin_backwards_induction
    (fun m ↦ ∀ y : E, M.condPathKernel π m y (stateProj m ⁻¹' s) = s.indicator 1 y) ?_ ?_ n x
  · intro y
    rw [condPathKernel_last_apply, Measure.dirac_apply' _ (hs.preimage (measurable_stateProj _))]
    rfl
  · intro m _ y
    rw [← lintegral_indicator_one (hs.preimage (measurable_stateProj m.castSucc)),
      lintegral_condPathKernel_castSucc M π m y
        (measurable_one.indicator (hs.preimage (measurable_stateProj m.castSucc)))]
    have hind : ∀ ω : Trajectory M.N E,
        (stateProj m.castSucc ⁻¹' s).indicator (1 : Trajectory M.N E → ℝ≥0∞)
          (fun i ↦ if (i : ℕ) ≤ (m : ℕ) then y else ω i) = s.indicator 1 y := fun ω ↦ by
      classical
      rw [Set.indicator_apply, Set.indicator_apply]
      simp
    simp_rw [hind]
    simp

/-- Under `ℙ_x^π`, the initial state `X_0` has law `δ_x`. -/
@[simp]
theorem map_stateProj_zero_pathMeasure (M : FiniteHorizonMDP E A) (π : Policy M.N E A) (x : E) :
    (M.pathMeasure π x).map (stateProj 0) = Measure.dirac x := by
  rw [pathMeasure_apply]; exact map_stateProj_condPathKernel M π 0 x

/-- Suffix invariance of `condPathKernel`: `ℙ_{n,x}^π` depends only on the decision rules `π k`
for epochs `k ≥ n`. -/
theorem condPathKernel_congr_of_ge (M : FiniteHorizonMDP E A) {π₁ π₂ : Policy M.N E A}
    {n : Fin (M.N + 1)} (hπ : ∀ k : Fin M.N, (n : ℕ) ≤ (k : ℕ) → π₁ k = π₂ k) :
    M.condPathKernel π₁ n = M.condPathKernel π₂ n := by
  refine fin_backwards_induction
    (fun m ↦ (∀ k : Fin M.N, (m : ℕ) ≤ (k : ℕ) → π₁ k = π₂ k) →
      M.condPathKernel π₁ m = M.condPathKernel π₂ m) ?_ ?_ n hπ
  · intro _; rw [condPathKernel_last, condPathKernel_last]
  · intro m ih hπ'
    have hsucc := ih fun k hk ↦ hπ' k
      (by simp only [Fin.val_castSucc]; simp only [Fin.val_succ] at hk; omega)
    rw [condPathKernel_castSucc, condPathKernel_castSucc, hsucc, hπ' m (by simp)]

/-- One-step Chapman–Kolmogorov identity on `ℝ≥0∞`: for any measurable functional `F` depending
only on coordinates `≥ n + 1`, integrating against `ℙ_{n,x}^π` equals integrating `ℙ_{n+1,x'}^π`
against `p(dx' | x, π_n(x))`. -/
theorem lintegral_condPathKernel_castSucc_of_ge (M : FiniteHorizonMDP E A) (π : Policy M.N E A)
    (n : Fin M.N) (x : E) {F : Trajectory M.N E → ℝ≥0∞} (hF : Measurable F)
    (hdep : ∀ ω₁ ω₂ : Trajectory M.N E,
      (∀ i : Fin (M.N + 1), n.succ ≤ i → ω₁ i = ω₂ i) → F ω₁ = F ω₂) :
    ∫⁻ ω, F ω ∂(M.condPathKernel π n.castSucc x) =
      ∫⁻ x', (∫⁻ ω, F ω ∂(M.condPathKernel π n.succ x')) ∂(M.p (x, π n x)) := by
  rw [lintegral_condPathKernel_castSucc M π n x hF]
  congr with x'; congr with ω
  refine hdep _ ω fun i hi ↦ ?_
  have hnot : ¬ ((i : ℕ) ≤ (n : ℕ)) := by have : (n : ℕ) + 1 ≤ (i : ℕ) := hi; omega
  simp [hnot]

private lemma lintegral_condPathKernel_mul_of_le (M : FiniteHorizonMDP E A) (π : Policy M.N E A)
    (n : Fin M.N) {G : Trajectory M.N E → ℝ≥0∞} (hG : Measurable G)
    (hG_dep : ∀ ω₁ ω₂ : Trajectory M.N E,
      (∀ i : Fin (M.N + 1), n.succ ≤ i → ω₁ i = ω₂ i) → G ω₁ = G ω₂) :
    ∀ (m : Fin (M.N + 1)), (m : ℕ) ≤ (n : ℕ) → ∀ {H : Trajectory M.N E → ℝ≥0∞},
      Measurable H →
      (∀ ω₁ ω₂ : Trajectory M.N E,
        (∀ i : Fin (M.N + 1), (i : ℕ) ≤ (n : ℕ) → ω₁ i = ω₂ i) → H ω₁ = H ω₂) →
      ∀ x : E,
        ∫⁻ ω, H ω * G ω ∂(M.condPathKernel π m x) =
          ∫⁻ ω, H ω *
            (∫⁻ x', (∫⁻ ω', G ω' ∂(M.condPathKernel π n.succ x'))
              ∂(M.p (ω n.castSucc, π n (ω n.castSucc)))) ∂(M.condPathKernel π m x) := by
  let ϕ : E → ℝ≥0∞ := fun y ↦
    ∫⁻ x', (∫⁻ ω', G ω' ∂(M.condPathKernel π n.succ x')) ∂(M.stepKernel (π n) y)
  have hϕ_meas : Measurable ϕ :=
    (hG.lintegral_kernel (κ := M.condPathKernel π n.succ)).lintegral_kernel
      (κ := M.stepKernel (π n))
  have hϕ_eq : ∀ y, ϕ y =
      ∫⁻ x', (∫⁻ ω', G ω' ∂(M.condPathKernel π n.succ x')) ∂(M.p (y, π n y)) := fun y ↦ by
    simp [ϕ]
  suffices ∀ (d : ℕ) (m : Fin (M.N + 1)), (m : ℕ) ≤ (n : ℕ) → (n : ℕ) - (m : ℕ) = d →
      ∀ {H : Trajectory M.N E → ℝ≥0∞}, Measurable H →
        (∀ ω₁ ω₂ : Trajectory M.N E,
          (∀ i : Fin (M.N + 1), (i : ℕ) ≤ (n : ℕ) → ω₁ i = ω₂ i) → H ω₁ = H ω₂) →
        ∀ x : E,
          ∫⁻ ω, H ω * G ω ∂(M.condPathKernel π m x) =
            ∫⁻ ω, H ω * ϕ (ω n.castSucc) ∂(M.condPathKernel π m x) by
    intro m hm H hH hH_dep x
    simpa only [hϕ_eq] using this ((n : ℕ) - (m : ℕ)) m hm rfl hH hH_dep x
  intro d
  induction d with
  | zero =>
    intro m hm hd H hH hH_dep x
    have hm_eq : m = n.castSucc := Fin.ext (by simp; omega)
    subst hm_eq
    rw [lintegral_condPathKernel_castSucc M π n x (F := fun ω ↦ H ω * G ω) (hH.mul hG),
      lintegral_condPathKernel_castSucc M π n x (F := fun ω ↦ H ω * ϕ (ω n.castSucc))
        (hH.mul (hϕ_meas.comp (measurable_pi_apply n.castSucc)))]
    have hH_const : ∀ ω : Trajectory M.N E,
        H (fun i ↦ if (i : ℕ) ≤ (n : ℕ) then x else ω i) = H (fun _ ↦ x) :=
      fun ω ↦ hH_dep _ _ fun i hi ↦ by simp [hi]
    have hG_id : ∀ ω : Trajectory M.N E,
        G (fun i ↦ if (i : ℕ) ≤ (n : ℕ) then x else ω i) = G ω := fun ω ↦ by
      refine hG_dep _ ω fun i hi ↦ ?_
      have : ¬ ((i : ℕ) ≤ (n : ℕ)) := by have : (n : ℕ) + 1 ≤ (i : ℕ) := hi; omega
      simp [this]
    simp only [hH_const, hG_id, Fin.val_castSucc, le_refl, ↓reduceIte]
    have h1 : ∀ x', (∫⁻ ω, H (fun _ ↦ x) * G ω ∂(M.condPathKernel π n.succ x')) =
        H (fun _ ↦ x) * ∫⁻ ω, G ω ∂(M.condPathKernel π n.succ x') :=
      fun _ ↦ lintegral_const_mul _ hG
    simp_rw [h1]
    rw [lintegral_const_mul _ (hG.lintegral_kernel (κ := M.condPathKernel π n.succ))]
    simp [ϕ]
  | succ d ih =>
    intro m hm hd H hH hH_dep x
    let k : Fin M.N := ⟨(m : ℕ), by omega⟩
    have hk_lt : (k : ℕ) < (n : ℕ) := by dsimp [k]; omega
    have hm_eq : m = k.castSucc := Fin.ext rfl
    rw [hm_eq]
    have hsm : Measurable (spliceTraj (E := E) (N := M.N) (k : ℕ)) := measurable_spliceTraj (k : ℕ)
    rw [lintegral_condPathKernel_castSucc M π k x (F := fun ω ↦ H ω * G ω) (hH.mul hG),
      lintegral_condPathKernel_castSucc M π k x (F := fun ω ↦ H ω * ϕ (ω n.castSucc))
        (hH.mul (hϕ_meas.comp (measurable_pi_apply n.castSucc)))]
    congr with x'
    have hG_id : ∀ ω : Trajectory M.N E,
        G (fun i ↦ if (i : ℕ) ≤ (k : ℕ) then x else ω i) = G ω := fun ω ↦ by
      refine hG_dep _ ω fun i hi ↦ ?_
      have hni : (n : ℕ) + 1 ≤ (i : ℕ) := hi
      have : ¬ ((i : ℕ) ≤ (k : ℕ)) := by omega
      simp [this]
    have hn_not : ¬ ((n.castSucc : ℕ) ≤ (k : ℕ)) := by simp only [Fin.val_castSucc]; omega
    simp only [hG_id, hn_not, ↓reduceIte]
    let H' : Trajectory M.N E → ℝ≥0∞ := fun ω ↦ H (spliceTraj (k : ℕ) (x, ω))
    have hH'_meas : Measurable H' := hH.comp (hsm.comp (measurable_const.prodMk measurable_id))
    have hH'_dep : ∀ ω₁ ω₂ : Trajectory M.N E,
        (∀ i : Fin (M.N + 1), (i : ℕ) ≤ (n : ℕ) → ω₁ i = ω₂ i) → H' ω₁ = H' ω₂ :=
      fun ω₁ ω₂ h12 ↦ hH_dep _ _ fun i hi ↦ by
        by_cases hik : (i : ℕ) ≤ (k : ℕ) <;> simp [spliceTraj, hik, h12 i hi]
    exact ih k.succ (by simp [k]; omega) (by simp [k]; omega) hH'_meas hH'_dep x'

/-- One-step Markov transition law of `pathMeasure`: the joint probability of any measurable
prefix event up to time `n` and `X_{n+1} ∈ B` equals the integral over the prefix event of the
transition kernel `p(B | X_n, π_n(X_n))`. -/
theorem pathMeasure_inter_preimage_stateProj_succ (M : FiniteHorizonMDP E A)
    (π : Policy M.N E A) (x : E) (n : Fin M.N) {A_pref : Set (Fin ((n : ℕ) + 1) → E)}
    (hA_pref : MeasurableSet A_pref) {B : Set E} (hB : MeasurableSet B) :
    M.pathMeasure π x
        ({ω | (fun j : Fin ((n : ℕ) + 1) ↦ ω ⟨j.val, by omega⟩) ∈ A_pref} ∩
          stateProj n.succ ⁻¹' B) =
      ∫⁻ ω in {ω | (fun j : Fin ((n : ℕ) + 1) ↦ ω ⟨j.val, by omega⟩) ∈ A_pref},
        M.p (ω n.castSucc, π n (ω n.castSucc)) B ∂(M.pathMeasure π x) := by
  classical
  let proj : Trajectory M.N E → (Fin ((n : ℕ) + 1) → E) := fun ω j ↦ ω ⟨j.val, by omega⟩
  have hproj : Measurable proj :=
    Measurable.of_eval fun (j : Fin ((n : ℕ) + 1)) ↦
      measurable_pi_apply (⟨j.val, by omega⟩ : Fin (M.N + 1))
  let S : Set (Trajectory M.N E) := proj ⁻¹' A_pref
  have hS : MeasurableSet S := hA_pref.preimage hproj
  let T : Set (Trajectory M.N E) := stateProj n.succ ⁻¹' B
  have hT : MeasurableSet T := hB.preimage (measurable_stateProj n.succ)
  change M.pathMeasure π x (S ∩ T) =
    ∫⁻ ω in S, M.p (ω n.castSucc, π n (ω n.castSucc)) B ∂(M.pathMeasure π x)
  rw [← lintegral_indicator_one (hS.inter hT)]
  have hind_mul : (S ∩ T).indicator (1 : Trajectory M.N E → ℝ≥0∞) =
      fun ω ↦ S.indicator 1 ω * T.indicator 1 ω := by
    ext ω; by_cases hs : ω ∈ S <;> by_cases ht : ω ∈ T <;> simp [hs, ht]
  rw [hind_mul, pathMeasure_apply]
  have key := lintegral_condPathKernel_mul_of_le M π n (measurable_one.indicator hT)
    (fun ω₁ ω₂ h12 ↦ by
      have hsucc : stateProj n.succ ω₁ = stateProj n.succ ω₂ := by
        simp [h12 n.succ le_rfl]
      dsimp only [T]; rw [Set.indicator_apply, Set.indicator_apply]
      simp only [Set.mem_preimage, hsucc, Pi.one_apply])
    0 (Nat.zero_le _) (measurable_one.indicator hS)
    (fun ω₁ ω₂ h12 ↦ by
      have hp : proj ω₁ = proj ω₂ := funext fun j ↦ h12 ⟨j.val, by omega⟩ (by simp; omega)
      dsimp only [S]; rw [Set.indicator_apply, Set.indicator_apply]
      simp only [Set.mem_preimage, hp, Pi.one_apply]) x
  rw [key, ← lintegral_indicator hS]
  congr with ω
  have hinner : ∀ x' : E,
      (∫⁻ ω', T.indicator 1 ω' ∂(M.condPathKernel π n.succ x')) = B.indicator 1 x' := fun x' ↦ by
    rw [lintegral_indicator_one hT]
    have hval := congr_arg (fun ν : Measure E ↦ ν B)
      (map_stateProj_condPathKernel M π n.succ x')
    rw [Measure.map_apply (measurable_stateProj n.succ) hB, Measure.dirac_apply' x' hB] at hval
    exact hval
  simp_rw [hinner, lintegral_indicator_one hB]
  by_cases hω : ω ∈ S <;> simp [hω]

private def prefixSplitEquiv (m : ℕ) :
    (Fin (m + 1 + 1) → E) ≃ᵐ (Fin (m + 1) → E) × E where
  toEquiv :=
    { toFun := fun u ↦ (fun j ↦ u ⟨j.val, by omega⟩, u (Fin.last (m + 1)))
      invFun := fun p i ↦ if hi : (i : ℕ) < m + 1 then p.1 ⟨(i : ℕ), hi⟩ else p.2
      left_inv := fun u ↦ funext fun i ↦ by
        by_cases hi : (i : ℕ) < m + 1
        · simp [hi]
        · have hlast : i = Fin.last (m + 1) := Fin.ext (by simp; omega)
          simp [hlast]
      right_inv := fun ⟨v, y⟩ ↦ Prod.ext (funext fun j ↦ by simp [j.isLt]) (by simp) }
  measurable_toFun :=
    (Measurable.of_eval fun (j : Fin (m + 1)) ↦
      measurable_pi_apply (⟨j.val, by omega⟩ : Fin (m + 1 + 1))).prodMk
      (measurable_pi_apply (Fin.last (m + 1)))
  measurable_invFun := Measurable.of_eval fun (i : Fin (m + 1 + 1)) ↦ by
    by_cases hi : (i : ℕ) < m + 1
    · change Measurable (fun p : (Fin (m + 1) → E) × E ↦
        if h : (i : ℕ) < m + 1 then p.1 ⟨(i : ℕ), h⟩ else p.2)
      simp only [hi, ↓reduceDIte]
      exact (measurable_pi_apply (⟨(i : ℕ), hi⟩ : Fin (m + 1))).comp measurable_fst
    · change Measurable (fun p : (Fin (m + 1) → E) × E ↦
        if h : (i : ℕ) < m + 1 then p.1 ⟨(i : ℕ), h⟩ else p.2)
      simp only [hi, ↓reduceDIte]; exact measurable_snd

/-- Uniqueness of the policy-induced trajectory measure `ℙ_x^π`: any probability measure `μ` on
`Trajectory M.N E` with initial marginal `δ_x` at time `0` and satisfying the one-step Markov
transition identity for every epoch `n < N` equals `M.pathMeasure π x`. -/
theorem pathMeasure_unique (M : FiniteHorizonMDP E A) (π : Policy M.N E A) (x : E)
    (μ : Measure (Trajectory M.N E)) [IsProbabilityMeasure μ]
    (h0 : μ.map (stateProj 0) = Measure.dirac x)
    (hstep : ∀ (n : Fin M.N) {A_pref : Set (Fin ((n : ℕ) + 1) → E)},
      MeasurableSet A_pref → ∀ {B : Set E}, MeasurableSet B →
        μ ({ω | (fun j : Fin ((n : ℕ) + 1) ↦ ω ⟨j.val, by omega⟩) ∈ A_pref} ∩
            stateProj n.succ ⁻¹' B) =
          ∫⁻ ω in {ω | (fun j : Fin ((n : ℕ) + 1) ↦ ω ⟨j.val, by omega⟩) ∈ A_pref},
            M.p (ω n.castSucc, π n (ω n.castSucc)) B ∂μ) :
    μ = M.pathMeasure π x := by
  suffices ∀ (m : ℕ) (hm : m ≤ M.N),
      μ.map (fun ω (j : Fin (m + 1)) ↦ ω ⟨j.val, by omega⟩) =
        (M.pathMeasure π x).map (fun ω (j : Fin (m + 1)) ↦ ω ⟨j.val, by omega⟩) by
    have hN := this M.N le_rfl
    have hid : (fun ω : Trajectory M.N E ↦ fun j : Fin (M.N + 1) ↦ ω ⟨j.val, by omega⟩) = id := by
      ext ω j; rfl
    simpa [hid] using hN
  intro m
  induction m with
  | zero =>
    intro _
    let constFin1 : E → (Fin 1 → E) := fun y _ ↦ y
    have hc : Measurable constFin1 := Measurable.of_eval fun _ ↦ measurable_id
    have hcomp : constFin1 ∘ stateProj (N := M.N) 0 =
        fun ω : Trajectory M.N E ↦ fun j : Fin 1 ↦ ω ⟨j.val, by omega⟩ := by
      ext ω j
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj; rfl
    rw [← hcomp, ← Measure.map_map hc (measurable_stateProj 0),
      ← Measure.map_map hc (measurable_stateProj 0), h0, map_stateProj_zero_pathMeasure]
  | succ m ih =>
    intro hm
    let n : Fin M.N := ⟨m, hm⟩
    let proj_m : Trajectory M.N E → (Fin (m + 1) → E) := fun ω j ↦ ω ⟨j.val, by omega⟩
    let proj_s : Trajectory M.N E → (Fin (m + 1 + 1) → E) := fun ω j ↦ ω ⟨j.val, by omega⟩
    have hpm : Measurable proj_m := Measurable.of_eval fun (j : Fin (m + 1)) ↦
      measurable_pi_apply (⟨j.val, by omega⟩ : Fin (M.N + 1))
    have hps : Measurable proj_s := Measurable.of_eval fun (j : Fin (m + 1 + 1)) ↦
      measurable_pi_apply (⟨j.val, by omega⟩ : Fin (M.N + 1))
    let e := prefixSplitEquiv (E := E) m
    have : IsProbabilityMeasure ((μ.map proj_s).map e) :=
      (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr
        ((Measure.isProbabilityMeasure_map_iff hps.aemeasurable).mpr inferInstance)
    have heq_prod : (μ.map proj_s).map e = ((M.pathMeasure π x).map proj_s).map e := by
      refine Measure.ext_prod fun {A_pref} {B} hA_pref hB ↦ ?_
      have hev : (e ∘ proj_s) ⁻¹' (A_pref ×ˢ B) =
          {ω | (fun j : Fin ((n : ℕ) + 1) ↦ ω ⟨j.val, by omega⟩) ∈ A_pref} ∩
            stateProj n.succ ⁻¹' B := rfl
      rw [Measure.map_map e.measurable hps, Measure.map_map e.measurable hps,
        Measure.map_apply (e.measurable.comp hps) (hA_pref.prod hB),
        Measure.map_apply (e.measurable.comp hps) (hA_pref.prod hB),
        hev, hstep n hA_pref hB, pathMeasure_inter_preimage_stateProj_succ M π x n hA_pref hB]
      let g_step : (Fin (m + 1) → E) → ℝ≥0∞ := fun u ↦
        A_pref.indicator (fun v ↦ M.p (v (Fin.last m), π n (v (Fin.last m))) B) u
      have hg_step : Measurable g_step :=
        Measurable.indicator ((M.p.measurable_coe hB).comp
          ((measurable_pi_apply (Fin.last m)).prodMk
            ((π n).measurable.comp (measurable_pi_apply (Fin.last m))))) hA_pref
      have hrew : ∀ ν : Measure (Trajectory M.N E),
          (∫⁻ ω in {ω | proj_m ω ∈ A_pref},
            M.p (ω n.castSucc, π n (ω n.castSucc)) B ∂ν) =
            ∫⁻ u, g_step u ∂(ν.map proj_m) := fun ν ↦ by
        change (∫⁻ ω in proj_m ⁻¹' A_pref,
            M.p (ω n.castSucc, π n (ω n.castSucc)) B ∂ν) =
          ∫⁻ u, g_step u ∂(ν.map proj_m)
        rw [lintegral_map hg_step hpm, ← lintegral_indicator (hA_pref.preimage hpm)]
        rfl
      change (∫⁻ ω in {ω | proj_m ω ∈ A_pref},
          M.p (ω n.castSucc, π n (ω n.castSucc)) B ∂μ) =
        ∫⁻ ω in {ω | proj_m ω ∈ A_pref},
          M.p (ω n.castSucc, π n (ω n.castSucc)) B ∂(M.pathMeasure π x)
      rw [hrew μ, hrew (M.pathMeasure π x), ih (by omega)]
    have hsymm := congr_arg (Measure.map e.symm) heq_prod
    rw [Measure.map_map e.symm.measurable e.measurable,
      Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id,
      Measure.map_id] at hsymm
    exact hsymm

end PathMeasures

/-! ### Extended-Real Integration `erealIntegral` -/

section ERealIntegral

/-- Extended-real integral `∫ f dμ ∈ [-∞, ∞]` defined as the difference of the Lebesgue integrals
of the positive and negative parts `(f x).toENNReal` and `(-f x).toENNReal` (using Lean's
convention `⊤ - ⊤ = ⊥` outside the semi-integrable domain). -/
noncomputable def erealIntegral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → EReal) : EReal :=
  ((∫⁻ x, (f x).toENNReal ∂μ : ℝ≥0∞) : EReal) -
    ((∫⁻ x, (-f x).toENNReal ∂μ : ℝ≥0∞) : EReal)

theorem erealIntegral_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → EReal) :
    erealIntegral μ f =
      ((∫⁻ x, (f x).toENNReal ∂μ : ℝ≥0∞) : EReal) -
        ((∫⁻ x, (-f x).toENNReal ∂μ : ℝ≥0∞) : EReal) := by rfl

@[simp]
theorem erealIntegral_zero {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    erealIntegral μ (fun _ ↦ (0 : EReal)) = 0 := by
  simp [erealIntegral_def]

/-- Pointwise monotonicity of `erealIntegral` holds unconditionally for all functions
`f₁, f₂ : α → EReal`. -/
theorem erealIntegral_mono {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f₁ f₂ : α → EReal} (h : ∀ x, f₁ x ≤ f₂ x) :
    erealIntegral μ f₁ ≤ erealIntegral μ f₂ := by
  rw [erealIntegral_def, erealIntegral_def, sub_eq_add_neg, sub_eq_add_neg]
  refine add_le_add ?_ ?_
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (lintegral_mono fun x ↦ EReal.toENNReal_le_toENNReal (h x))
  · exact EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (lintegral_mono fun x ↦ EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (h x))))

/-- Almost-everywhere congruence for `erealIntegral`. -/
theorem erealIntegral_congr_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ : α → EReal} (h : f₁ =ᵐ[μ] f₂) :
    erealIntegral μ f₁ = erealIntegral μ f₂ := by
  rw [erealIntegral_def, erealIntegral_def]
  congr 2
  · exact lintegral_congr_ae (h.mono fun _ hx ↦ congr_arg EReal.toENNReal hx)
  · exact lintegral_congr_ae (h.mono fun _ hx ↦ congr_arg (fun z : EReal ↦ (-z).toENNReal) hx)

private lemma measurable_ereal_neg : Measurable (fun z : EReal ↦ -z) :=
  EReal.neg_strictAnti.antitone.measurable

/-- Integrating a measurable `EReal`-valued function against a kernel `κ` produces a measurable
`EReal`-valued function. -/
theorem measurable_erealIntegral_kernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) {f : β → EReal} (hf : Measurable f) :
    Measurable (fun a ↦ erealIntegral (κ a) f) := by
  simp only [erealIntegral_def, sub_eq_add_neg]
  exact ((hf.ereal_toENNReal.lintegral_kernel (κ := κ)).coe_ereal_ennreal).add
    (measurable_ereal_neg.comp
      (((measurable_ereal_neg.comp hf).ereal_toENNReal.lintegral_kernel
        (κ := κ)).coe_ereal_ennreal))

private lemma coe_ennreal_eq_coe_toReal {u : ℝ≥0∞} (hu : u ≠ ⊤) :
    (u : EReal) = (u.toReal : EReal) := by
  cases u with
  | top => exact absurd rfl hu
  | coe _ => rfl

private lemma ofReal_max_zero (t : ℝ) : ENNReal.ofReal (max t 0) = ENNReal.ofReal t := by
  rcases le_total 0 t with ht | ht <;> simp [ht, ENNReal.ofReal_of_nonpos]

private lemma ereal_coe_ennreal_sub_le (a b : ℝ≥0∞) :
    (a : EReal) - (b : EReal) ≤ (a : EReal) := by
  rw [sub_eq_add_neg]
  conv_rhs => rw [← add_zero (a : EReal)]
  exact add_le_add le_rfl (EReal.neg_le_zero.mpr (EReal.coe_ennreal_nonneg b))

/-- On Bochner-integrable real-valued functions, `erealIntegral` agrees with the coerced Bochner
integral. -/
theorem erealIntegral_coe_of_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : Integrable g μ) :
    erealIntegral μ (fun x ↦ (g x : EReal)) = ((∫ x, g x ∂μ : ℝ) : EReal) := by
  rw [erealIntegral_def, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg, EReal.coe_sub]
  have hpos_eq : (fun x ↦ (g x : EReal).toENNReal) = fun x ↦ ENNReal.ofReal (g x) := by ext; rfl
  have hneg_eq : (fun x ↦ (-(g x : EReal)).toENNReal) = fun x ↦ ENNReal.ofReal (-g x) := by
    ext x; rw [← EReal.coe_neg, EReal.real_coe_toENNReal]
  rw [hpos_eq, hneg_eq]
  have hpos_fin : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≠ ⊤ :=
    ((lintegral_ofReal_le_lintegral_eNorm g).trans_lt hg.2).ne
  have hneg_fin : (∫⁻ x, ENNReal.ofReal (-g x) ∂μ) ≠ ⊤ :=
    ((lintegral_ofReal_le_lintegral_eNorm (-g)).trans_lt hg.neg.2).ne
  rw [coe_ennreal_eq_coe_toReal hpos_fin, coe_ennreal_eq_coe_toReal hneg_fin]

/-- Integrating any measurable `EReal`-valued function against `Measure.dirac x` recovers `f x`
(without requiring `MeasurableSingletonClass α`). -/
theorem erealIntegral_dirac {α : Type*} [MeasurableSpace α] (x : α) {f : α → EReal}
    (hf : Measurable f) : erealIntegral (Measure.dirac x) f = f x := by
  have h1 : Measurable (fun y ↦ (f y).toENNReal) := hf.ereal_toENNReal
  have h2 : Measurable (fun y ↦ (-f y).toENNReal) := (measurable_ereal_neg.comp hf).ereal_toENNReal
  rw [erealIntegral_def, lintegral_dirac' x h1, lintegral_dirac' x h2]
  cases hfx : f x with
  | bot => simp
  | top => simp
  | coe r =>
    rw [← EReal.coe_neg, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal,
      coe_ennreal_eq_coe_toReal ENNReal.ofReal_ne_top,
      coe_ennreal_eq_coe_toReal ENNReal.ofReal_ne_top, ← EReal.coe_sub]
    congr 1
    rcases le_total 0 r with hr | hr
    · simp [ENNReal.toReal_ofReal hr, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hr)]
    · simp [ENNReal.ofReal_of_nonpos hr, ENNReal.toReal_ofReal (neg_nonneg.mpr hr)]

private lemma add_neg_toENNReal_sub_eq {a b : ℝ≥0∞} (ha : a ≠ ⊤) :
    a + (-((a : EReal) - (b : EReal))).toENNReal =
      b + ((a : EReal) - (b : EReal)).toENNReal := by
  by_cases hb : b = ⊤
  · subst hb; simp [EReal.sub_top]
  · rw [coe_ennreal_eq_coe_toReal ha, coe_ennreal_eq_coe_toReal hb, ← EReal.coe_sub,
      ← EReal.coe_neg, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal]
    rcases le_total b.toReal a.toReal with hba | hab
    · have hnonpos : -(a.toReal - b.toReal) ≤ 0 := by linarith
      rw [ENNReal.ofReal_of_nonpos hnonpos, add_zero,
        ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha,
        ENNReal.ofReal_toReal hb, add_tsub_cancel_of_le ((ENNReal.toReal_le_toReal hb ha).mp hba)]
    · have hnonpos : a.toReal - b.toReal ≤ 0 := sub_nonpos.mpr hab
      have hneg_eq : -(a.toReal - b.toReal) = b.toReal - a.toReal := by ring
      rw [ENNReal.ofReal_of_nonpos hnonpos, add_zero, hneg_eq,
        ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hb,
        ENNReal.ofReal_toReal ha, add_tsub_cancel_of_le ((ENNReal.toReal_le_toReal ha hb).mp hab)]

private lemma ereal_sub_eq_of_add_eq {a₁ b₁ a₂ b₂ : ℝ≥0∞} (ha₁ : a₁ ≠ ⊤) (ha₂ : a₂ ≠ ⊤)
    (h : a₁ + b₂ = b₁ + a₂) :
    (a₁ : EReal) - (b₁ : EReal) = (a₂ : EReal) - (b₂ : EReal) := by
  by_cases hb₁ : b₁ = ⊤
  · subst hb₁
    have hb₂ : b₂ = ⊤ := (ENNReal.add_eq_top.mp (by simpa using h)).resolve_left ha₁
    subst hb₂; simp [EReal.sub_top]
  · by_cases hb₂ : b₂ = ⊤
    · subst hb₂
      exact absurd ((ENNReal.add_eq_top.mp (by simpa using h.symm)).resolve_right ha₂) hb₁
    · rw [coe_ennreal_eq_coe_toReal ha₁, coe_ennreal_eq_coe_toReal hb₁,
        coe_ennreal_eq_coe_toReal ha₂, coe_ennreal_eq_coe_toReal hb₂,
        ← EReal.coe_sub, ← EReal.coe_sub]
      congr 1
      have hreal := congr_arg ENNReal.toReal h
      rw [ENNReal.toReal_add ha₁ hb₂, ENNReal.toReal_add hb₁ ha₂] at hreal
      linarith

/-- Pulling an additive real constant `c` out of `erealIntegral` on a probability space when the
positive part of `g` has finite Lebesgue integral. -/
theorem erealIntegral_const_add {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (c : ℝ) {g : α → ℝ} (hg : Measurable g)
    (hfin : (∫⁻ x, ENNReal.ofReal (max (g x) 0) ∂μ) < ⊤) :
    erealIntegral μ (fun x ↦ ((c + g x : ℝ) : EReal)) =
      (c : EReal) + erealIntegral μ (fun x ↦ (g x : EReal)) := by
  simp_rw [ofReal_max_zero] at hfin
  let Ig_pos : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (g x) ∂μ
  let Ig_neg : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (-g x) ∂μ
  let Icg_pos : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (c + g x) ∂μ
  let Icg_neg : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (-(c + g x)) ∂μ
  have hIcg_pos_lt : Icg_pos < ⊤ := by
    have hle : Icg_pos ≤ ENNReal.ofReal c + Ig_pos := by
      calc
        Icg_pos ≤ ∫⁻ x, (ENNReal.ofReal c + ENNReal.ofReal (g x)) ∂μ :=
          lintegral_mono fun _ ↦ ENNReal.ofReal_add_le
        _ = ENNReal.ofReal c + Ig_pos := by
          rw [lintegral_add_left measurable_const]; simp [Ig_pos]
    exact hle.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hfin⟩)
  have hpt : ∀ x, ENNReal.ofReal (c + g x) + (ENNReal.ofReal (-c) + ENNReal.ofReal (-g x)) =
      ENNReal.ofReal (-(c + g x)) + (ENNReal.ofReal c + ENNReal.ofReal (g x)) := fun x ↦ by
    have hdiff : ∀ t : ℝ, max t 0 - max (-t) 0 = t := fun t ↦ by
      rcases le_total 0 t with ht | ht <;> simp [ht, neg_nonpos.mpr, neg_nonneg.mpr]
    have hreal : max (c + g x) 0 + (max (-c) 0 + max (-g x) 0) =
        max (-(c + g x)) 0 + (max c 0 + max (g x) 0) := by
      linarith [hdiff (c + g x), hdiff c, hdiff (g x)]
    have hnn := congr_arg ENNReal.ofReal hreal
    have h0 : ∀ t : ℝ, 0 ≤ max t 0 := fun t ↦ le_max_right t 0
    rw [ENNReal.ofReal_add (h0 _) (add_nonneg (h0 _) (h0 _)),
      ENNReal.ofReal_add (h0 _) (h0 _),
      ENNReal.ofReal_add (h0 _) (add_nonneg (h0 _) (h0 _)),
      ENNReal.ofReal_add (h0 _) (h0 _)] at hnn
    simpa only [ofReal_max_zero] using hnn
  have hint := congr_arg (fun h : α → ℝ≥0∞ ↦ ∫⁻ x, h x ∂μ) (funext hpt)
  have hm1 : Measurable (fun x ↦ ENNReal.ofReal (c + g x)) := (hg.const_add c).ennreal_ofReal
  have hm2 : Measurable (fun x ↦ ENNReal.ofReal (-(c + g x))) :=
    (measurable_neg.comp (hg.const_add c)).ennreal_ofReal
  rw [lintegral_add_left hm1, lintegral_add_left measurable_const,
    lintegral_add_left hm2, lintegral_add_left measurable_const] at hint
  simp only [lintegral_const, measure_univ, mul_one] at hint
  have hsub : (Icg_pos : EReal) - (Icg_neg : EReal) =
      ((ENNReal.ofReal c + Ig_pos : ℝ≥0∞) : EReal) -
        ((ENNReal.ofReal (-c) + Ig_neg : ℝ≥0∞) : EReal) :=
    ereal_sub_eq_of_add_eq hIcg_pos_lt.ne
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hfin⟩).ne hint
  have hrew : erealIntegral μ (fun x ↦ ((c + g x : ℝ) : EReal)) =
      (Icg_pos : EReal) - (Icg_neg : EReal) := by
    simp only [erealIntegral_def, Icg_pos, Icg_neg, ← EReal.coe_neg, EReal.real_coe_toENNReal]
  have hrew_g : erealIntegral μ (fun x ↦ (g x : EReal)) = (Ig_pos : EReal) - (Ig_neg : EReal) := by
    simp only [erealIntegral_def, Ig_pos, Ig_neg, ← EReal.coe_neg, EReal.real_coe_toENNReal]
  rw [hrew, hsub, hrew_g]
  by_cases hneg_top : Ig_neg = ⊤
  · rw [hneg_top, add_top]; simp
  · rw [coe_ennreal_eq_coe_toReal (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hfin⟩).ne,
      coe_ennreal_eq_coe_toReal (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hneg_top⟩),
      coe_ennreal_eq_coe_toReal hfin.ne, coe_ennreal_eq_coe_toReal hneg_top,
      ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add]
    congr 1
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hfin.ne,
      ENNReal.toReal_add ENNReal.ofReal_ne_top hneg_top]
    have hc_diff :
        ENNReal.toReal (ENNReal.ofReal c) - ENNReal.toReal (ENNReal.ofReal (-c)) = c := by
      rcases le_total 0 c with hc | hc
      · simp [ENNReal.toReal_ofReal hc, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hc)]
      · simp [ENNReal.ofReal_of_nonpos hc, ENNReal.toReal_ofReal (neg_nonneg.mpr hc)]
    linarith

end ERealIntegral

/-! ### Assumption `(A_N)`, Policy Value, and Value Function -/

section PolicyReward

variable {E A : Type*} [MeasurableSpace E] [MeasurableSpace A]

/-- Positive part `r^+(x, a) = max(r(x, a), 0)` of the stage reward. -/
def FiniteHorizonMDP.posReward (M : FiniteHorizonMDP E A) (xa : E × A) : ℝ := max (M.r xa) 0

theorem posReward_def (M : FiniteHorizonMDP E A) : M.posReward = fun xa ↦ max (M.r xa) 0 := by rfl

@[simp]
theorem posReward_apply (M : FiniteHorizonMDP E A) (xa : E × A) :
    M.posReward xa = max (M.r xa) 0 := by rfl

/-- Measurability of `r^+`. -/
theorem measurable_posReward (M : FiniteHorizonMDP E A) : Measurable M.posReward := by
  rw [posReward_def]; exact M.measurable_r.max measurable_const

/-- Nonnegativity `0 ≤ r^+(x, a)`. -/
theorem posReward_nonneg (M : FiniteHorizonMDP E A) (xa : E × A) : 0 ≤ M.posReward xa := by
  rw [posReward_apply]; exact le_max_right _ _

/-- Pointwise dominance `r(x, a) ≤ r^+(x, a)`. -/
theorem le_posReward (M : FiniteHorizonMDP E A) (xa : E × A) : M.r xa ≤ M.posReward xa := by
  rw [posReward_apply]; exact le_max_left _ _

/-- Positive part `g^+(x) = max(g(x), 0)` of the terminal reward. -/
def FiniteHorizonMDP.posTerminal (M : FiniteHorizonMDP E A) (x : E) : ℝ := max (M.g x) 0

theorem posTerminal_def (M : FiniteHorizonMDP E A) : M.posTerminal = fun x ↦ max (M.g x) 0 := by
  rfl

@[simp]
theorem posTerminal_apply (M : FiniteHorizonMDP E A) (x : E) :
    M.posTerminal x = max (M.g x) 0 := by rfl

/-- Measurability of `g^+`. -/
theorem measurable_posTerminal (M : FiniteHorizonMDP E A) : Measurable M.posTerminal := by
  rw [posTerminal_def]; exact M.measurable_g.max measurable_const

/-- Nonnegativity `0 ≤ g^+(x)`. -/
theorem posTerminal_nonneg (M : FiniteHorizonMDP E A) (x : E) : 0 ≤ M.posTerminal x := by
  rw [posTerminal_apply]; exact le_max_right _ _

/-- Pointwise dominance `g(x) ≤ g^+(x)`. -/
theorem le_posTerminal (M : FiniteHorizonMDP E A) (x : E) : M.g x ≤ M.posTerminal x := by
  rw [posTerminal_apply]; exact le_max_left _ _

/-- Cumulative discounted return `∑_{k=n}^{N-1} β^k r(X_k, f_k(X_k)) + β^N g(X_N)` along a
trajectory `ω` starting from epoch `n`. -/
def FiniteHorizonMDP.totalReturn (M : FiniteHorizonMDP E A) (π : Policy M.N E A)
    (n : Fin (M.N + 1)) (ω : Trajectory M.N E) : ℝ :=
  (∑ k : Fin M.N,
      if (n : ℕ) ≤ (k : ℕ) then M.β ^ (k : ℕ) * M.r (ω k.castSucc, π k (ω k.castSucc)) else 0) +
    M.β ^ M.N * M.g (ω (Fin.last M.N))

theorem totalReturn_def (M : FiniteHorizonMDP E A) (π : Policy M.N E A) (n : Fin (M.N + 1)) :
    M.totalReturn π n = fun ω ↦
      (∑ k : Fin M.N,
          if (n : ℕ) ≤ (k : ℕ) then
            M.β ^ (k : ℕ) * M.r (ω k.castSucc, π k (ω k.castSucc))
          else 0) +
        M.β ^ M.N * M.g (ω (Fin.last M.N)) := by rfl

theorem totalReturn_apply (M : FiniteHorizonMDP E A) (π : Policy M.N E A) (n : Fin (M.N + 1))
    (ω : Trajectory M.N E) :
    M.totalReturn π n ω =
      (∑ k : Fin M.N,
          if (n : ℕ) ≤ (k : ℕ) then
            M.β ^ (k : ℕ) * M.r (ω k.castSucc, π k (ω k.castSucc))
          else 0) +
        M.β ^ M.N * M.g (ω (Fin.last M.N)) := by rfl

/-- Cumulative discounted positive-part return
`∑_{k=n}^{N-1} β^k r^+(X_k, f_k(X_k)) + β^N g^+(X_N)` along a trajectory `ω` from epoch `n`. -/
def FiniteHorizonMDP.posTotalReturn (M : FiniteHorizonMDP E A) (π : Policy M.N E A)
    (n : Fin (M.N + 1)) (ω : Trajectory M.N E) : ℝ :=
  (∑ k : Fin M.N,
      if (n : ℕ) ≤ (k : ℕ) then
        M.β ^ (k : ℕ) * M.posReward (ω k.castSucc, π k (ω k.castSucc))
      else 0) +
    M.β ^ M.N * M.posTerminal (ω (Fin.last M.N))

theorem posTotalReturn_def (M : FiniteHorizonMDP E A) (π : Policy M.N E A) (n : Fin (M.N + 1)) :
    M.posTotalReturn π n = fun ω ↦
      (∑ k : Fin M.N,
          if (n : ℕ) ≤ (k : ℕ) then
            M.β ^ (k : ℕ) * M.posReward (ω k.castSucc, π k (ω k.castSucc))
          else 0) +
        M.β ^ M.N * M.posTerminal (ω (Fin.last M.N)) := by rfl

theorem posTotalReturn_apply (M : FiniteHorizonMDP E A) (π : Policy M.N E A) (n : Fin (M.N + 1))
    (ω : Trajectory M.N E) :
    M.posTotalReturn π n ω =
      (∑ k : Fin M.N,
          if (n : ℕ) ≤ (k : ℕ) then
            M.β ^ (k : ℕ) * M.posReward (ω k.castSucc, π k (ω k.castSucc))
          else 0) +
        M.β ^ M.N * M.posTerminal (ω (Fin.last M.N)) := by rfl

/-- Measurability of the cumulative discounted return `totalReturn`. -/
theorem measurable_totalReturn (M : FiniteHorizonMDP E A) (π : Policy M.N E A)
    (n : Fin (M.N + 1)) : Measurable (M.totalReturn π n) := by
  rw [totalReturn_def]
  refine (Finset.measurable_sum Finset.univ fun k _ ↦ ?_).add
    (measurable_const.mul (M.measurable_g.comp (measurable_pi_apply (Fin.last M.N))))
  by_cases hnk : (n : ℕ) ≤ (k : ℕ)
  · simp only [hnk, ↓reduceIte]
    exact measurable_const.mul (M.measurable_r.comp
      ((measurable_pi_apply k.castSucc).prodMk
        ((π k).measurable.comp (measurable_pi_apply k.castSucc))))
  · simp [hnk, measurable_const]

/-- Measurability of the cumulative positive-part return `posTotalReturn`. -/
theorem measurable_posTotalReturn (M : FiniteHorizonMDP E A) (π : Policy M.N E A)
    (n : Fin (M.N + 1)) : Measurable (M.posTotalReturn π n) := by
  rw [posTotalReturn_def]
  refine (Finset.measurable_sum Finset.univ fun k _ ↦ ?_).add
    (measurable_const.mul ((measurable_posTerminal M).comp (measurable_pi_apply (Fin.last M.N))))
  by_cases hnk : (n : ℕ) ≤ (k : ℕ)
  · simp only [hnk, ↓reduceIte]
    exact measurable_const.mul ((measurable_posReward M).comp
      ((measurable_pi_apply k.castSucc).prodMk
        ((π k).measurable.comp (measurable_pi_apply k.castSucc))))
  · simp [hnk, measurable_const]

/-- Pointwise nonnegativity `0 ≤ posTotalReturn`. -/
theorem posTotalReturn_nonneg (M : FiniteHorizonMDP E A) (π : Policy M.N E A)
    (n : Fin (M.N + 1)) (ω : Trajectory M.N E) : 0 ≤ M.posTotalReturn π n ω := by
  rw [posTotalReturn_apply]
  refine add_nonneg (Finset.sum_nonneg fun k _ ↦ ?_)
    (mul_nonneg (M.β_pow_nonneg M.N) (posTerminal_nonneg M _))
  split_ifs
  · exact mul_nonneg (M.β_pow_nonneg (k : ℕ)) (posReward_nonneg M _)
  · exact le_rfl

/-- The cumulative return is bounded above by the cumulative positive-part return. -/
theorem totalReturn_le_posTotalReturn (M : FiniteHorizonMDP E A) (π : Policy M.N E A)
    (n : Fin (M.N + 1)) (ω : Trajectory M.N E) :
    M.totalReturn π n ω ≤ M.posTotalReturn π n ω := by
  rw [totalReturn_apply, posTotalReturn_apply]
  refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_)
    (mul_le_mul_of_nonneg_left (le_posTerminal M _) (M.β_pow_nonneg M.N))
  split_ifs
  · exact mul_le_mul_of_nonneg_left (le_posReward M _) (M.β_pow_nonneg (k : ℕ))
  · exact le_rfl

/-- At the terminal horizon `N`, `totalReturn` reduces to `β^N g(X_N)`. -/
@[simp]
theorem totalReturn_last (M : FiniteHorizonMDP E A) (π : Policy M.N E A)
    (ω : Trajectory M.N E) :
    M.totalReturn π (Fin.last M.N) ω = M.β ^ M.N * M.g (ω (Fin.last M.N)) := by
  rw [totalReturn_apply]
  have hsum : (∑ k : Fin M.N,
      if (Fin.last M.N : ℕ) ≤ (k : ℕ) then
        M.β ^ (k : ℕ) * M.r (ω k.castSucc, π k (ω k.castSucc))
      else 0) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      simp [Nat.not_le.mpr k.isLt]
  rw [hsum, zero_add]

/-- Suffix invariance of `totalReturn`: only decision rules at epochs `k ≥ n` enter the sum. -/
theorem totalReturn_congr_of_ge (M : FiniteHorizonMDP E A) {π₁ π₂ : Policy M.N E A}
    {n : Fin (M.N + 1)} (hπ : ∀ k : Fin M.N, (n : ℕ) ≤ (k : ℕ) → π₁ k = π₂ k)
    (ω : Trajectory M.N E) :
    M.totalReturn π₁ n ω = M.totalReturn π₂ n ω := by
  rw [totalReturn_apply, totalReturn_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hnk : (n : ℕ) ≤ (k : ℕ) <;> simp [hnk, hπ k]

/-- Upper-reward integrability assumption `(A_N)`: for every epoch `n ∈ {0, …, N}` and state
`x ∈ E`, the supremum over all policies of the expected positive-part cumulative discounted
return is finite. -/
def FiniteHorizonMDP.IsUpperRewardIntegrable (M : FiniteHorizonMDP E A) : Prop :=
  ∀ (n : Fin (M.N + 1)) (x : E),
    (⨆ π : Policy M.N E A,
      ∫⁻ ω, ENNReal.ofReal (M.posTotalReturn π n ω) ∂(M.condPathKernel π n x)) < ⊤

theorem isUpperRewardIntegrable_def (M : FiniteHorizonMDP E A) :
    M.IsUpperRewardIntegrable =
      ∀ (n : Fin (M.N + 1)) (x : E),
        (⨆ π : Policy M.N E A,
          ∫⁻ ω, ENNReal.ofReal (M.posTotalReturn π n ω) ∂(M.condPathKernel π n x)) < ⊤ := by rfl

@[simp]
theorem isUpperRewardIntegrable_iff (M : FiniteHorizonMDP E A) :
    M.IsUpperRewardIntegrable ↔
      ∀ (n : Fin (M.N + 1)) (x : E),
        (⨆ π : Policy M.N E A,
          ∫⁻ ω, ENNReal.ofReal (M.posTotalReturn π n ω) ∂(M.condPathKernel π n x)) < ⊤ := by rfl

/-- If the stage reward `r` and terminal reward `g` are bounded above by real constants, then
assumption `(A_N)` holds unconditionally. -/
theorem isUpperRewardIntegrable_of_boundedAbove (M : FiniteHorizonMDP E A)
    (h : ∃ C_r C_g : ℝ, (∀ xa, M.r xa ≤ C_r) ∧ (∀ x, M.g x ≤ C_g)) :
    M.IsUpperRewardIntegrable := by
  rcases h with ⟨C_r, C_g, hCr, hCg⟩
  rw [isUpperRewardIntegrable_iff]
  let B : ℝ := (∑ k : Fin M.N, M.β ^ (k : ℕ) * max C_r 0) + M.β ^ M.N * max C_g 0
  intro n x
  refine lt_of_le_of_lt (b := ENNReal.ofReal B) (iSup_le fun π ↦ ?_) ENNReal.ofReal_lt_top
  calc
    (∫⁻ ω, ENNReal.ofReal (M.posTotalReturn π n ω) ∂(M.condPathKernel π n x))
      ≤ ∫⁻ _, ENNReal.ofReal B ∂(M.condPathKernel π n x) := by
        refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_
        rw [posTotalReturn_apply]
        refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_)
          (mul_le_mul_of_nonneg_left (by rw [posTerminal_apply]; exact max_le_max_right 0 (hCg _))
            (M.β_pow_nonneg M.N))
        split_ifs
        · rw [posReward_apply]
          exact mul_le_mul_of_nonneg_left (max_le_max_right 0 (hCr _)) (M.β_pow_nonneg (k : ℕ))
        · exact mul_nonneg (M.β_pow_nonneg (k : ℕ)) (le_max_right C_r 0)
    _ = ENNReal.ofReal B := by simp

/-- Expected total discounted reward `V_{n,π}(x) ∈ [-∞, ∞)` starting at epoch `n` in state `x`
under policy `π`. -/
noncomputable def FiniteHorizonMDP.policyValue (M : FiniteHorizonMDP E A) (π : Policy M.N E A)
    (n : Fin (M.N + 1)) (x : E) : EReal :=
  erealIntegral (M.condPathKernel π n x) (fun ω ↦ (M.totalReturn π n ω : EReal))

theorem policyValue_def (M : FiniteHorizonMDP E A) (π : Policy M.N E A) (n : Fin (M.N + 1)) :
    M.policyValue π n = fun x ↦
      erealIntegral (M.condPathKernel π n x) (fun ω ↦ (M.totalReturn π n ω : EReal)) := by rfl

theorem policyValue_apply (M : FiniteHorizonMDP E A) (π : Policy M.N E A) (n : Fin (M.N + 1))
    (x : E) :
    M.policyValue π n x =
      erealIntegral (M.condPathKernel π n x) (fun ω ↦ (M.totalReturn π n ω : EReal)) := by rfl

private lemma lintegral_posPart_totalReturn_le (M : FiniteHorizonMDP E A) (π : Policy M.N E A)
    (n : Fin (M.N + 1)) (x : E) :
    (∫⁻ ω, (M.totalReturn π n ω : EReal).toENNReal ∂(M.condPathKernel π n x)) ≤
      ∫⁻ ω, ENNReal.ofReal (M.posTotalReturn π n ω) ∂(M.condPathKernel π n x) :=
  lintegral_mono fun ω ↦ by
    rw [EReal.real_coe_toENNReal]
    exact ENNReal.ofReal_le_ofReal (totalReturn_le_posTotalReturn M π n ω)

/-- Under assumption `(A_N)`, `V_{n,π}(x) < ⊤` for every policy `π`, epoch `n`, and state `x`. -/
theorem policyValue_lt_top (M : FiniteHorizonMDP E A) (hA : M.IsUpperRewardIntegrable)
    (π : Policy M.N E A) (n : Fin (M.N + 1)) (x : E) :
    M.policyValue π n x < ⊤ := by
  rw [policyValue_apply, erealIntegral_def]
  have hpos_lt : (∫⁻ ω, (M.totalReturn π n ω : EReal).toENNReal ∂(M.condPathKernel π n x)) < ⊤ :=
    (lintegral_posPart_totalReturn_le M π n x).trans_lt <|
      (le_iSup (fun π' : Policy M.N E A ↦
        ∫⁻ ω, ENNReal.ofReal (M.posTotalReturn π' n ω) ∂(M.condPathKernel π' n x)) π).trans_lt
        (isUpperRewardIntegrable_iff M |>.mp hA n x)
  exact (ereal_coe_ennreal_sub_le _ _).trans_lt (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hpos_lt)

/-- For every policy `π` and epoch `n`, `V_{n,π} : E → EReal` is measurable. -/
theorem measurable_policyValue (M : FiniteHorizonMDP E A) (π : Policy M.N E A)
    (n : Fin (M.N + 1)) : Measurable (M.policyValue π n) := by
  rw [policyValue_def]
  exact measurable_erealIntegral_kernel (M.condPathKernel π n)
    (measurable_totalReturn M π n).coe_real_ereal

/-- Suffix invariance of `policyValue`: `V_{n,π}` depends only on decision rules `π k` for
epochs `k ≥ n`. -/
theorem policyValue_congr_of_ge (M : FiniteHorizonMDP E A) {π₁ π₂ : Policy M.N E A}
    {n : Fin (M.N + 1)} (hπ : ∀ k : Fin M.N, (n : ℕ) ≤ (k : ℕ) → π₁ k = π₂ k) (x : E) :
    M.policyValue π₁ n x = M.policyValue π₂ n x := by
  simp only [policyValue_apply, condPathKernel_congr_of_ge M hπ,
    totalReturn_congr_of_ge M hπ]

/-- Maximal expected discounted reward (value function) `V_n(x) = sup_{π ∈ Ξ} V_{n,π}(x)` starting
at epoch `n` in state `x`. -/
noncomputable def FiniteHorizonMDP.valueFunction (M : FiniteHorizonMDP E A) (n : Fin (M.N + 1))
    (x : E) : EReal :=
  ⨆ π : Policy M.N E A, M.policyValue π n x

theorem valueFunction_def (M : FiniteHorizonMDP E A) (n : Fin (M.N + 1)) :
    M.valueFunction n = fun x ↦ ⨆ π : Policy M.N E A, M.policyValue π n x := by rfl

theorem valueFunction_apply (M : FiniteHorizonMDP E A) (n : Fin (M.N + 1)) (x : E) :
    M.valueFunction n x = ⨆ π : Policy M.N E A, M.policyValue π n x := by rfl

/-- Every policy value `V_{n,π}(x)` is bounded above by the value function `V_n(x)`. -/
theorem policyValue_le_valueFunction (M : FiniteHorizonMDP E A) (π : Policy M.N E A)
    (n : Fin (M.N + 1)) (x : E) :
    M.policyValue π n x ≤ M.valueFunction n x := by
  rw [valueFunction_apply]
  exact le_iSup (fun π' : Policy M.N E A ↦ M.policyValue π' n x) π

/-- Under assumption `(A_N)`, the value function satisfies `V_n(x) < ⊤` for all `n` and `x`. -/
theorem valueFunction_lt_top (M : FiniteHorizonMDP E A) (hA : M.IsUpperRewardIntegrable)
    (n : Fin (M.N + 1)) (x : E) :
    M.valueFunction n x < ⊤ := by
  rw [valueFunction_apply]
  let U : ℝ≥0∞ := ⨆ π : Policy M.N E A,
    ∫⁻ ω, ENNReal.ofReal (M.posTotalReturn π n ω) ∂(M.condPathKernel π n x)
  have hU : (U : EReal) < ⊤ :=
    EReal.coe_ennreal_lt_coe_ennreal_iff.mpr (isUpperRewardIntegrable_iff M |>.mp hA n x)
  refine lt_of_le_of_lt (b := (U : EReal)) (iSup_le fun π ↦ ?_) hU
  rw [policyValue_apply, erealIntegral_def]
  refine (ereal_coe_ennreal_sub_le _ _).trans (EReal.coe_ennreal_le_coe_ennreal_iff.mpr ?_)
  exact (lintegral_posPart_totalReturn_le M π n x).trans
    (le_iSup (fun π' : Policy M.N E A ↦
      ∫⁻ ω, ENNReal.ofReal (M.posTotalReturn π' n ω) ∂(M.condPathKernel π' n x)) π)

/-- A policy `π` is optimal if `V_{0,π}(x) = V_0(x)` for every initial state `x ∈ E`. -/
def FiniteHorizonMDP.IsOptimalPolicy (M : FiniteHorizonMDP E A) (π : Policy M.N E A) : Prop :=
  ∀ x : E, M.policyValue π 0 x = M.valueFunction 0 x

theorem isOptimalPolicy_def (M : FiniteHorizonMDP E A) :
    M.IsOptimalPolicy = fun π ↦ ∀ x : E, M.policyValue π 0 x = M.valueFunction 0 x := by rfl

@[simp]
theorem isOptimalPolicy_iff (M : FiniteHorizonMDP E A) (π : Policy M.N E A) :
    M.IsOptimalPolicy π ↔ ∀ x : E, M.policyValue π 0 x = M.valueFunction 0 x := by rfl

/-- Real-valued expected policy return via Bochner integration against `ℙ_{n,x}^π`. -/
noncomputable def FiniteHorizonMDP.policyValueReal (M : FiniteHorizonMDP E A)
    (π : Policy M.N E A) (n : Fin (M.N + 1)) (x : E) : ℝ :=
  ∫ ω, M.totalReturn π n ω ∂(M.condPathKernel π n x)

theorem policyValueReal_def (M : FiniteHorizonMDP E A) (π : Policy M.N E A)
    (n : Fin (M.N + 1)) :
    M.policyValueReal π n = fun x ↦ ∫ ω, M.totalReturn π n ω ∂(M.condPathKernel π n x) := by rfl

theorem policyValueReal_apply (M : FiniteHorizonMDP E A) (π : Policy M.N E A)
    (n : Fin (M.N + 1)) (x : E) :
    M.policyValueReal π n x = ∫ ω, M.totalReturn π n ω ∂(M.condPathKernel π n x) := by rfl

private lemma norm_totalReturn_le (M : FiniteHorizonMDP E A) {C : ℝ}
    (hr : ∀ xa, |M.r xa| ≤ C) (hg : ∀ y, |M.g y| ≤ C)
    (π : Policy M.N E A) (n : Fin (M.N + 1)) (ω : Trajectory M.N E) :
    ‖M.totalReturn π n ω‖ ≤
      (∑ k : Fin M.N, M.β ^ (k : ℕ) * max C 0) + M.β ^ M.N * max C 0 := by
  rw [Real.norm_eq_abs, totalReturn_apply]
  refine (abs_add_le _ _).trans
    ((add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl).trans (add_le_add ?_ ?_))
  · refine Finset.sum_le_sum fun k _ ↦ ?_
    split_ifs
    · rw [abs_mul, abs_of_nonneg (M.β_pow_nonneg (k : ℕ))]
      exact mul_le_mul_of_nonneg_left ((hr _).trans (le_max_left C 0)) (M.β_pow_nonneg (k : ℕ))
    · simp only [abs_zero]
      exact mul_nonneg (M.β_pow_nonneg (k : ℕ)) (le_max_right C 0)
  · rw [abs_mul, abs_of_nonneg (M.β_pow_nonneg M.N)]
    exact mul_le_mul_of_nonneg_left ((hg _).trans (le_max_left C 0)) (M.β_pow_nonneg M.N)

private lemma integrable_totalReturn_of_bounded (M : FiniteHorizonMDP E A)
    (h : ∃ C : ℝ, (∀ xa, |M.r xa| ≤ C) ∧ (∀ y, |M.g y| ≤ C))
    (π : Policy M.N E A) (n : Fin (M.N + 1)) (x : E) :
    Integrable (M.totalReturn π n) (M.condPathKernel π n x) := by
  rcases h with ⟨C, hr, hg⟩
  exact ⟨(measurable_totalReturn M π n).aestronglyMeasurable,
    .of_bounded (Filter.Eventually.of_forall fun ω ↦ norm_totalReturn_le M hr hg π n ω)⟩

/-- When `r` and `g` are bounded in absolute value, the real-valued Bochner policy value coerces
to `M.policyValue π n x`. -/
theorem coe_policyValueReal_of_bounded (M : FiniteHorizonMDP E A)
    (h : ∃ C : ℝ, (∀ xa, |M.r xa| ≤ C) ∧ (∀ y, |M.g y| ≤ C))
    (π : Policy M.N E A) (n : Fin (M.N + 1)) (x : E) :
    (M.policyValueReal π n x : EReal) = M.policyValue π n x := by
  rw [policyValueReal_apply, policyValue_apply,
    erealIntegral_coe_of_integrable (integrable_totalReturn_of_bounded M h π n x)]

end PolicyReward

/-! ### Reward Iteration -/

section RewardIteration

variable {E A : Type*} [MeasurableSpace E] [MeasurableSpace A]

private lemma totalReturn_spliceTraj (M : FiniteHorizonMDP E A) (π : Policy M.N E A)
    (n : Fin M.N) (x : E) (ω : Trajectory M.N E) :
    M.totalReturn π n.castSucc (fun i ↦ if (i : ℕ) ≤ (n : ℕ) then x else ω i) =
      M.β ^ (n : ℕ) * M.r (x, π n x) + M.totalReturn π n.succ ω := by
  rw [totalReturn_apply, totalReturn_apply, ← add_assoc]
  congr 1
  · have hsplit : ∀ k : Fin M.N,
        (if (n.castSucc : ℕ) ≤ (k : ℕ) then
          M.β ^ (k : ℕ) * M.r ((if (k.castSucc : ℕ) ≤ (n : ℕ) then x else ω k.castSucc),
            π k (if (k.castSucc : ℕ) ≤ (n : ℕ) then x else ω k.castSucc))
        else 0) =
        (if k = n then M.β ^ (n : ℕ) * M.r (x, π n x) else 0) +
        (if (n.succ : ℕ) ≤ (k : ℕ) then
          M.β ^ (k : ℕ) * M.r (ω k.castSucc, π k (ω k.castSucc))
        else 0) := fun k ↦ by
      by_cases hkn : k = n
      · subst hkn; simp
      · have hval_ne : (k : ℕ) ≠ (n : ℕ) := fun hv ↦ hkn (Fin.ext hv)
        by_cases hlt : (k : ℕ) < (n : ℕ)
        · have h1 : ¬ ((n.castSucc : ℕ) ≤ (k : ℕ)) := by simp only [Fin.val_castSucc]; omega
          have h2 : ¬ ((n.succ : ℕ) ≤ (k : ℕ)) := by simp only [Fin.val_succ]; omega
          simp only [hkn, h1, h2, ↓reduceIte, add_zero]
        · have h1 : (n.castSucc : ℕ) ≤ (k : ℕ) := by simp only [Fin.val_castSucc]; omega
          have h2 : ¬ ((k.castSucc : ℕ) ≤ (n : ℕ)) := by simp only [Fin.val_castSucc]; omega
          have h3 : (n.succ : ℕ) ≤ (k : ℕ) := by simp only [Fin.val_succ]; omega
          simp only [hkn, h1, h2, h3, ↓reduceIte, zero_add]
    simp_rw [hsplit]
    simp [Finset.sum_add_distrib]
  · have hlast : ¬ ((Fin.last M.N : ℕ) ≤ (n : ℕ)) := by simp [Nat.not_le.mpr n.isLt]
    simp only [hlast, ↓reduceIte]

private lemma posTotalReturn_succ_le_spliceTraj (M : FiniteHorizonMDP E A) (π : Policy M.N E A)
    (n : Fin M.N) (x : E) (ω : Trajectory M.N E) :
    M.posTotalReturn π n.succ ω ≤
      M.posTotalReturn π n.castSucc (fun i ↦ if (i : ℕ) ≤ (n : ℕ) then x else ω i) := by
  rw [posTotalReturn_apply, posTotalReturn_apply]
  refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) ?_
  · by_cases hsk : (n.succ : ℕ) ≤ (k : ℕ)
    · have h1 : (n.castSucc : ℕ) ≤ (k : ℕ) := by
        simp only [Fin.val_castSucc]; simp only [Fin.val_succ] at hsk; omega
      have h2 : ¬ ((k.castSucc : ℕ) ≤ (n : ℕ)) := by
        simp only [Fin.val_castSucc]; simp only [Fin.val_succ] at hsk; omega
      simp only [hsk, h1, h2, ↓reduceIte, le_rfl]
    · simp only [hsk, ↓reduceIte]
      by_cases h1 : (n.castSucc : ℕ) ≤ (k : ℕ)
      · simp only [h1, ↓reduceIte]
        exact mul_nonneg (M.β_pow_nonneg (k : ℕ)) (posReward_nonneg M _)
      · simp only [h1, ↓reduceIte, le_rfl]
  · have hlast : ¬ ((Fin.last M.N : ℕ) ≤ (n : ℕ)) := by simp [Nat.not_le.mpr n.isLt]
    simp only [hlast, ↓reduceIte, le_rfl]

/-- Terminal boundary condition for policy evaluation: `V_{N,π}(x) = β^N g(x)` for all `x ∈ E`. -/
theorem policyValue_last (M : FiniteHorizonMDP E A) (π : Policy M.N E A) (x : E) :
    M.policyValue π (Fin.last M.N) x = ((M.β ^ M.N * M.g x : ℝ) : EReal) := by
  rw [policyValue_apply, condPathKernel_last_apply,
    erealIntegral_dirac _ (measurable_totalReturn M π (Fin.last M.N)).coe_real_ereal,
    totalReturn_last]

/-- Terminal boundary condition for the value function when `A` is nonempty:
`V_N(x) = β^N g(x)` for all `x ∈ E`. -/
theorem valueFunction_last [Nonempty A] (M : FiniteHorizonMDP E A) (x : E) :
    M.valueFunction (Fin.last M.N) x = ((M.β ^ M.N * M.g x : ℝ) : EReal) := by
  simp [valueFunction_apply, policyValue_last]

/-- Backward reward iteration in `EReal` under assumption `(A_N)`: for any policy `π`, epoch
`n ∈ {0, …, N - 1}`, and state `x ∈ E`,
`V_{n,π}(x) = β^n r(x, f_n(x)) + ∫_E V_{n+1,π}(x') p(dx' | x, f_n(x))`. -/
theorem reward_iteration (M : FiniteHorizonMDP E A) (hA : M.IsUpperRewardIntegrable)
    (π : Policy M.N E A) (n : Fin M.N) (x : E) :
    M.policyValue π n.castSucc x =
      ((M.β ^ (n : ℕ) * M.r (x, π n x) : ℝ) : EReal) +
        erealIntegral (M.p (x, π n x)) (M.policyValue π n.succ) := by
  let c : ℝ := M.β ^ (n : ℕ) * M.r (x, π n x)
  let Z : Trajectory M.N E → ℝ := M.totalReturn π n.succ
  have hZ : Measurable Z := measurable_totalReturn M π n.succ
  let μ_next : Measure (Trajectory M.N E) :=
    (M.condPathKernel π n.succ ∘ₖ M.stepKernel (π n)) x
  have : IsProbabilityMeasure μ_next := by dsimp [μ_next]; infer_instance
  have hdisint : M.policyValue π n.castSucc x =
      erealIntegral μ_next (fun ω ↦ ((c + Z ω : ℝ) : EReal)) := by
    rw [policyValue_apply, erealIntegral_def, erealIntegral_def]
    have h1 : Measurable (fun ω ↦ (M.totalReturn π n.castSucc ω : EReal).toENNReal) :=
      (measurable_totalReturn M π n.castSucc).coe_real_ereal.ereal_toENNReal
    have h2 : Measurable (fun ω ↦ ((c + Z ω : ℝ) : EReal).toENNReal) :=
      (measurable_const.add hZ).coe_real_ereal.ereal_toENNReal
    have h3 : Measurable (fun ω ↦ (-(M.totalReturn π n.castSucc ω : EReal)).toENNReal) :=
      (measurable_ereal_neg.comp
        (measurable_totalReturn M π n.castSucc).coe_real_ereal).ereal_toENNReal
    have h4 : Measurable (fun ω ↦ (-((c + Z ω : ℝ) : EReal)).toENNReal) :=
      (measurable_ereal_neg.comp (measurable_const.add hZ).coe_real_ereal).ereal_toENNReal
    have hpos : (∫⁻ ω, (M.totalReturn π n.castSucc ω : EReal).toENNReal
          ∂(M.condPathKernel π n.castSucc x)) =
        ∫⁻ ω, ((c + Z ω : ℝ) : EReal).toENNReal ∂μ_next := by
      rw [lintegral_condPathKernel_castSucc M π n x h1]
      simp_rw [totalReturn_spliceTraj M π n x]
      rw [← stepKernel_apply]
      exact (Kernel.lintegral_comp (M.condPathKernel π n.succ) (M.stepKernel (π n)) x h2).symm
    have hneg : (∫⁻ ω, (-(M.totalReturn π n.castSucc ω : EReal)).toENNReal
          ∂(M.condPathKernel π n.castSucc x)) =
        ∫⁻ ω, (-((c + Z ω : ℝ) : EReal)).toENNReal ∂μ_next := by
      rw [lintegral_condPathKernel_castSucc M π n x h3]
      simp_rw [totalReturn_spliceTraj M π n x]
      rw [← stepKernel_apply]
      exact (Kernel.lintegral_comp (M.condPathKernel π n.succ) (M.stepKernel (π n)) x h4).symm
    rw [hpos, hneg]
  have hZ_pos_fin : (∫⁻ ω, ENNReal.ofReal (max (Z ω) 0) ∂μ_next) < ⊤ := by
    have hle1 : (∫⁻ ω, ENNReal.ofReal (max (Z ω) 0) ∂μ_next) ≤
        ∫⁻ ω, ENNReal.ofReal (M.posTotalReturn π n.succ ω) ∂μ_next :=
      lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
        (max_le (totalReturn_le_posTotalReturn M π n.succ ω) (posTotalReturn_nonneg M π n.succ ω))
    have hle2 : (∫⁻ ω, ENNReal.ofReal (M.posTotalReturn π n.succ ω) ∂μ_next) ≤
        ∫⁻ ω, ENNReal.ofReal (M.posTotalReturn π n.castSucc ω)
          ∂(M.condPathKernel π n.castSucc x) := by
      rw [lintegral_condPathKernel_castSucc M π n x
        (measurable_posTotalReturn M π n.castSucc).ennreal_ofReal,
        Kernel.lintegral_comp _ _ x (measurable_posTotalReturn M π n.succ).ennreal_ofReal,
        stepKernel_apply]
      exact lintegral_mono fun _ ↦ lintegral_mono fun ω ↦
        ENNReal.ofReal_le_ofReal (posTotalReturn_succ_le_spliceTraj M π n x ω)
    exact (hle1.trans hle2).trans_lt <|
      (le_iSup (fun π' : Policy M.N E A ↦
        ∫⁻ ω, ENNReal.ofReal (M.posTotalReturn π' n.castSucc ω)
          ∂(M.condPathKernel π' n.castSucc x)) π).trans_lt
        (isUpperRewardIntegrable_iff M |>.mp hA n.castSucc x)
  rw [hdisint, erealIntegral_const_add μ_next c hZ hZ_pos_fin]
  congr 1
  let ν : Measure E := M.p (x, π n x)
  let a : E → ℝ≥0∞ := fun x' ↦ ∫⁻ ω, ENNReal.ofReal (Z ω) ∂(M.condPathKernel π n.succ x')
  let b : E → ℝ≥0∞ := fun x' ↦ ∫⁻ ω, ENNReal.ofReal (-Z ω) ∂(M.condPathKernel π n.succ x')
  let V : E → EReal := M.policyValue π n.succ
  have ha_meas : Measurable a := hZ.ennreal_ofReal.lintegral_kernel (κ := M.condPathKernel π n.succ)
  have hb_meas : Measurable b :=
    hZ.neg.ennreal_ofReal.lintegral_kernel (κ := M.condPathKernel π n.succ)
  have ha_fin : ∀ x' : E, a x' ≠ ⊤ := fun x' ↦
    ((lintegral_posPart_totalReturn_le M π n.succ x').trans_lt <|
      (le_iSup (fun π' : Policy M.N E A ↦
        ∫⁻ ω, ENNReal.ofReal (M.posTotalReturn π' n.succ ω) ∂(M.condPathKernel π' n.succ x'))
        π).trans_lt (isUpperRewardIntegrable_iff M |>.mp hA n.succ x')).ne
  have hA_eq : (∫⁻ ω, (Z ω : EReal).toENNReal ∂μ_next) = ∫⁻ x', a x' ∂ν := by
    simp only [EReal.real_coe_toENNReal, μ_next, a, ν]
    rw [Kernel.lintegral_comp _ _ x (g := fun ω ↦ ENNReal.ofReal (Z ω)) hZ.ennreal_ofReal,
      stepKernel_apply]
  have hB_eq : (∫⁻ ω, (-(Z ω : EReal)).toENNReal ∂μ_next) = ∫⁻ x', b x' ∂ν := by
    have hneg : (fun ω ↦ (-(Z ω : EReal)).toENNReal) = fun ω ↦ ENNReal.ofReal (-Z ω) := by
      ext ω; rw [← EReal.coe_neg, EReal.real_coe_toENNReal]
    simp only [hneg, μ_next, b, ν]
    rw [Kernel.lintegral_comp _ _ x (g := fun ω ↦ ENNReal.ofReal (-Z ω)) hZ.neg.ennreal_ofReal,
      stepKernel_apply]
  have hA_fin : (∫⁻ x', a x' ∂ν) < ⊤ := by
    rw [← hA_eq]
    simp_rw [ofReal_max_zero] at hZ_pos_fin
    simpa only [EReal.real_coe_toENNReal] using hZ_pos_fin
  have hV_eq : ∀ x', V x' = (a x' : EReal) - (b x' : EReal) := fun x' ↦ by
    simp only [V, policyValue_apply, erealIntegral_def, a, b, Z, ← EReal.coe_neg,
      EReal.real_coe_toENNReal]
  have hpt : ∀ x', a x' + (-V x').toENNReal = b x' + (V x').toENNReal := fun x' ↦ by
    rw [hV_eq x']; exact add_neg_toENNReal_sub_eq (ha_fin x')
  have hV_pos_fin : (∫⁻ x', (V x').toENNReal ∂ν) < ⊤ := by
    refine (lintegral_mono fun x' ↦ ?_).trans_lt hA_fin
    calc
      (V x').toENNReal = ((a x' : EReal) - (b x' : EReal)).toENNReal := by rw [hV_eq]
      _ ≤ (a x' : EReal).toENNReal := EReal.toENNReal_le_toENNReal (ereal_coe_ennreal_sub_le _ _)
      _ = a x' := EReal.toENNReal_coe
  have hint := congr_arg (fun h : E → ℝ≥0∞ ↦ ∫⁻ x', h x' ∂ν) (funext hpt)
  rw [lintegral_add_left ha_meas, lintegral_add_left hb_meas] at hint
  rw [erealIntegral_def, hA_eq, hB_eq, erealIntegral_def]
  exact ereal_sub_eq_of_add_eq hA_fin.ne hV_pos_fin.ne hint

/-- Terminal boundary condition for the real-valued Bochner policy value:
`policyValueReal π N x = β^N g(x)`. -/
theorem policyValueReal_last (M : FiniteHorizonMDP E A) (π : Policy M.N E A) (x : E) :
    M.policyValueReal π (Fin.last M.N) x = M.β ^ M.N * M.g x := by
  rw [policyValueReal_apply, condPathKernel_last,
    Kernel.integral_deterministic' _ (measurable_totalReturn M π (Fin.last M.N)).stronglyMeasurable,
    totalReturn_last]

/-- Real-valued backward reward iteration when the stage and terminal rewards are bounded in
absolute value. -/
theorem reward_iteration_real (M : FiniteHorizonMDP E A)
    (h : ∃ C : ℝ, (∀ xa, |M.r xa| ≤ C) ∧ (∀ y, |M.g y| ≤ C))
    (π : Policy M.N E A) (n : Fin M.N) (x : E) :
    M.policyValueReal π n.castSucc x =
      M.β ^ (n : ℕ) * M.r (x, π n x) +
        ∫ x', M.policyValueReal π n.succ x' ∂(M.p (x, π n x)) := by
  have hA : M.IsUpperRewardIntegrable := by
    rcases h with ⟨C, hr, hg⟩
    exact isUpperRewardIntegrable_of_boundedAbove M
      ⟨C, C, fun xa ↦ (le_abs_self _).trans (hr xa), fun y ↦ (le_abs_self _).trans (hg y)⟩
  have hint_V : Integrable (M.policyValueReal π n.succ) (M.p (x, π n x)) := by
    have hmeas : Measurable (M.policyValueReal π n.succ) := by
      have heq : M.policyValueReal π n.succ = fun x' ↦ (M.policyValue π n.succ x').toReal := by
        ext x'; rw [← coe_policyValueReal_of_bounded M h π n.succ x', EReal.toReal_coe]
      rw [heq]; exact (measurable_policyValue M π n.succ).ereal_toReal
    rcases h with ⟨C, hr, hg⟩
    let B : ℝ := (∑ k : Fin M.N, M.β ^ (k : ℕ) * max C 0) + M.β ^ M.N * max C 0
    refine ⟨hmeas.aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := B) (Filter.Eventually.of_forall fun x' ↦ ?_)⟩
    rw [policyValueReal_apply]
    calc
      ‖∫ ω, M.totalReturn π n.succ ω ∂(M.condPathKernel π n.succ x')‖
        ≤ ∫ ω, ‖M.totalReturn π n.succ ω‖ ∂(M.condPathKernel π n.succ x') :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _, B ∂(M.condPathKernel π n.succ x') :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const B)
            (Filter.Eventually.of_forall fun ω ↦ norm_totalReturn_le M hr hg π n.succ ω)
      _ = B := by simp
  apply EReal.coe_injective
  rw [coe_policyValueReal_of_bounded M h π n.castSucc x, EReal.coe_add,
    ← erealIntegral_coe_of_integrable hint_V]
  have hcoe_eq : (fun x' ↦ (M.policyValueReal π n.succ x' : EReal)) = M.policyValue π n.succ := by
    ext x'; exact coe_policyValueReal_of_bounded M h π n.succ x'
  rw [hcoe_eq, reward_iteration M hA π n x]

end RewardIteration

end Papers.arxiv_2405_08824
