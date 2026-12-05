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

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Papers.arxiv_2405_08824.MarkovDecisionProcess

/-!
# Bellman Optimality, Structure Theorem, and Action-Value Functions

This module formalizes the one-step Bellman action-value functional, the Bellman optimality
operator and Bellman equation, measurable action maximizers, the verification theorem, the
structure assumption `(SA_N)` together with a finite-action bounded-above instantiation and a
concrete multi-step continuous-state (`E = ℝ`) control model, the structure theorem and backward
induction recursion, and policy and optimal action-value (`Q`) functions together with the
`Q`-Bellman optimality equation from `arXiv:2405.08824v1`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_08824.FiniteHorizonMDP.bellmanActionValue`,
  `Papers.arxiv_2405_08824.FiniteHorizonMDP.bellmanOp`,
  `Papers.arxiv_2405_08824.FiniteHorizonMDP.IsBellmanSolution`,
  `Papers.arxiv_2405_08824.FiniteHorizonMDP.IsBellmanMaximizer`: Bellman action-value functional,
  Bellman operator, measurable Bellman solutions, and measurable `argmax` decision rules.
* `Papers.arxiv_2405_08824.verification_le`,
  `Papers.arxiv_2405_08824.verification_eq_and_optimal`: verification theorem under `(A_N)`.
* `Papers.arxiv_2405_08824.FiniteHorizonMDP.StructureAssumption`,
  `Papers.arxiv_2405_08824.structureAssumption_of_finite_boundedAbove`,
  `Papers.arxiv_2405_08824.dampedQuadraticMDP`: structure assumption `(SA_N)`, finite-action
  upper-bounded reward sufficiency, and a continuous-state (`E = ℝ`, `N = 2`) MDP witness.
* `Papers.arxiv_2405_08824.FiniteHorizonMDP.backwardInductionVal`,
  `Papers.arxiv_2405_08824.backwardInductionVal_eq_valueFunction`,
  `Papers.arxiv_2405_08824.valueFunction_isBellmanSolution`,
  `Papers.arxiv_2405_08824.exists_optimalPolicy_of_structureAssumption`: backward induction and
  the structure theorem under `(A_N)` and `(SA_N)`.
* `Papers.arxiv_2405_08824.Policy.modify`,
  `Papers.arxiv_2405_08824.FiniteHorizonMDP.policyQ`,
  `Papers.arxiv_2405_08824.FiniteHorizonMDP.optimalQ`,
  `Papers.arxiv_2405_08824.iSup_optimalQ_eq_valueFunction`,
  `Papers.arxiv_2405_08824.optimalQ_bellman`: modified policies `π_{n,a}`, policy and optimal
  `Q`-functions, state-value recovery, and the `Q`-Bellman equation.

## Source correspondence

* Section 2.2 (`main.tex` lines 355–544) of
  `arXiv:2405.08824v1`.

## Formalization Notes

* In `main.tex` line 512, the terminal step initializes `V_N = g`
  rather than `V_N = β^N g`; for `β ∈ (0, 1)` and `g ≢ 0`, `V_N = g` disagrees with the reward
  definition, verification theorem, and structure theorem (`backwardInductionVal_last` uses `β^N g`;
  counterexample in `backwardInduction_terminal_vs_g_counterexample`).
-/

public section

namespace Papers.arxiv_2405_08824

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private lemma fin_backwards_induction {N : ℕ} (P : Fin (N + 1) → Prop)
    (h_last : P (Fin.last N)) (h_step : ∀ n : Fin N, P n.succ → P n.castSucc)
    (m : Fin (N + 1)) : P m := by
  suffices ∀ k (m : Fin (N + 1)), N - (m : ℕ) = k → P m from this (N - (m : ℕ)) m rfl
  intro k
  induction k with
  | zero => intro m hm; exact (Fin.ext (by simp; omega) : m = Fin.last N) ▸ h_last
  | succ k ih =>
    intro m hm; let n : Fin N := ⟨(m : ℕ), by omega⟩
    exact (Fin.ext rfl : m = n.castSucc) ▸ h_step n (ih n.succ (by simp [n]; omega))

/-! ### Bellman Action-Value Functional, Bellman Operator, and Bellman Equation -/

section BellmanOperator

variable {E A : Type*} [MeasurableSpace E] [MeasurableSpace A]

/-- One-step Bellman action-value functional `β^n r(x, a) + ∫_E v(x') p(dx' | x, a)` in `EReal`
at epoch `n`, state `x`, and action `a` for continuation value `v : E → EReal`. -/
noncomputable def FiniteHorizonMDP.bellmanActionValue (M : FiniteHorizonMDP E A)
    (v : E → EReal) (n : Fin M.N) (x : E) (a : A) : EReal :=
  ((M.β ^ (n : ℕ) * M.r (x, a) : ℝ) : EReal) + erealIntegral (M.p (x, a)) v

theorem bellmanActionValue_def (M : FiniteHorizonMDP E A) (v : E → EReal) (n : Fin M.N) :
    M.bellmanActionValue v n = fun x a ↦
      ((M.β ^ (n : ℕ) * M.r (x, a) : ℝ) : EReal) + erealIntegral (M.p (x, a)) v := by rfl

@[simp]
theorem bellmanActionValue_apply (M : FiniteHorizonMDP E A) (v : E → EReal) (n : Fin M.N)
    (x : E) (a : A) :
    M.bellmanActionValue v n x a =
      ((M.β ^ (n : ℕ) * M.r (x, a) : ℝ) : EReal) + erealIntegral (M.p (x, a)) v := by rfl

/-- Pointwise monotonicity of `bellmanActionValue` in the continuation function `v`. -/
theorem bellmanActionValue_mono (M : FiniteHorizonMDP E A) {v₁ v₂ : E → EReal}
    (h : ∀ x', v₁ x' ≤ v₂ x') (n : Fin M.N) (x : E) (a : A) :
    M.bellmanActionValue v₁ n x a ≤ M.bellmanActionValue v₂ n x a := by
  rw [bellmanActionValue_apply, bellmanActionValue_apply]
  exact add_le_add le_rfl (erealIntegral_mono (M.p (x, a)) h)

/-- Joint measurability of `(x, a) ↦ M.bellmanActionValue v n x a` on `E × A` when `v` is
measurable. -/
theorem measurable_bellmanActionValue (M : FiniteHorizonMDP E A) {v : E → EReal}
    (hv : Measurable v) (n : Fin M.N) :
    Measurable (fun xa : E × A ↦ M.bellmanActionValue v n xa.1 xa.2) := by
  simp only [bellmanActionValue_apply, Prod.mk.eta]
  exact ((measurable_const.mul M.measurable_r).coe_real_ereal).add
    (measurable_erealIntegral_kernel M.p hv)

/-- Measurability of `x ↦ M.bellmanActionValue v n x (f x)` along a measurable decision rule `f`. -/
theorem measurable_bellmanActionValue_decisionRule (M : FiniteHorizonMDP E A) {v : E → EReal}
    (hv : Measurable v) (n : Fin M.N) (f : DecisionRule E A) :
    Measurable (fun x : E ↦ M.bellmanActionValue v n x (f x)) :=
  (measurable_bellmanActionValue M hv n).comp (measurable_id.prodMk f.measurable)

/-- Measurability of `x ↦ M.bellmanActionValue v n x a` for a fixed action `a ∈ A`. -/
theorem measurable_bellmanActionValue_const (M : FiniteHorizonMDP E A) {v : E → EReal}
    (hv : Measurable v) (n : Fin M.N) (a : A) :
    Measurable (fun x : E ↦ M.bellmanActionValue v n x a) :=
  (measurable_bellmanActionValue M hv n).comp (measurable_id.prodMk measurable_const)

/-- Reformulation of backward reward iteration in terms of `bellmanActionValue`. -/
theorem reward_iteration_eq_bellmanActionValue (M : FiniteHorizonMDP E A)
    (hA : M.IsUpperRewardIntegrable) (π : Policy M.N E A) (n : Fin M.N) (x : E) :
    M.policyValue π n.castSucc x =
      M.bellmanActionValue (M.policyValue π n.succ) n x (π n x) := by
  rw [bellmanActionValue_apply, reward_iteration M hA π n x]

/-- One-step Bellman optimality operator
`(bellmanOp v n)(x) = sup_{a ∈ A} {β^n r(x, a) + ∫_E v(x') p(dx' | x, a)}`. -/
noncomputable def FiniteHorizonMDP.bellmanOp (M : FiniteHorizonMDP E A)
    (v : E → EReal) (n : Fin M.N) (x : E) : EReal :=
  ⨆ a : A, M.bellmanActionValue v n x a

theorem bellmanOp_def (M : FiniteHorizonMDP E A) (v : E → EReal) (n : Fin M.N) :
    M.bellmanOp v n = fun x ↦ ⨆ a : A, M.bellmanActionValue v n x a := by rfl

@[simp]
theorem bellmanOp_apply (M : FiniteHorizonMDP E A) (v : E → EReal) (n : Fin M.N) (x : E) :
    M.bellmanOp v n x = ⨆ a : A, M.bellmanActionValue v n x a := by rfl

/-- Every action value `M.bellmanActionValue v n x a` is bounded above by `M.bellmanOp v n x`. -/
theorem le_bellmanOp (M : FiniteHorizonMDP E A) (v : E → EReal) (n : Fin M.N) (x : E) (a : A) :
    M.bellmanActionValue v n x a ≤ M.bellmanOp v n x := by
  rw [bellmanOp_apply]; exact le_iSup (fun a' : A ↦ M.bellmanActionValue v n x a') a

/-- Pointwise monotonicity of `bellmanOp` in the continuation function `v`. -/
theorem bellmanOp_mono (M : FiniteHorizonMDP E A) {v₁ v₂ : E → EReal}
    (h : ∀ x', v₁ x' ≤ v₂ x') (n : Fin M.N) (x : E) :
    M.bellmanOp v₁ n x ≤ M.bellmanOp v₂ n x := by
  rw [bellmanOp_apply, bellmanOp_apply]
  exact iSup_mono fun a ↦ bellmanActionValue_mono M h n x a

/-- Measurable solution of the finite-horizon Bellman equation: each `v_n` is measurable,
`v_N(x) = β^N g(x)`, and `v_n(x) = (bellmanOp v_{n+1} n)(x)` for all `n < N` and `x ∈ E`. -/
def FiniteHorizonMDP.IsBellmanSolution (M : FiniteHorizonMDP E A)
    (v : Fin (M.N + 1) → E → EReal) : Prop :=
  (∀ n, Measurable (v n)) ∧
    (∀ x, v (Fin.last M.N) x = ((M.β ^ M.N * M.g x : ℝ) : EReal)) ∧
    (∀ (n : Fin M.N) (x : E), v n.castSucc x = M.bellmanOp (v n.succ) n x)

theorem isBellmanSolution_def (M : FiniteHorizonMDP E A) :
    M.IsBellmanSolution = fun v ↦
      (∀ n, Measurable (v n)) ∧
        (∀ x, v (Fin.last M.N) x = ((M.β ^ M.N * M.g x : ℝ) : EReal)) ∧
        (∀ (n : Fin M.N) (x : E), v n.castSucc x = M.bellmanOp (v n.succ) n x) := by rfl

@[simp]
theorem isBellmanSolution_iff (M : FiniteHorizonMDP E A) (v : Fin (M.N + 1) → E → EReal) :
    M.IsBellmanSolution v ↔
      (∀ n, Measurable (v n)) ∧
        (∀ x, v (Fin.last M.N) x = ((M.β ^ M.N * M.g x : ℝ) : EReal)) ∧
        (∀ (n : Fin M.N) (x : E), v n.castSucc x = M.bellmanOp (v n.succ) n x) := by rfl

/-- A measurable decision rule `f` is a Bellman maximizer at epoch `n` for continuation value `v`
if `f(x)` maximizes `a ↦ M.bellmanActionValue v n x a` at every state `x ∈ E`. -/
def FiniteHorizonMDP.IsBellmanMaximizer (M : FiniteHorizonMDP E A)
    (v : E → EReal) (n : Fin M.N) (f : DecisionRule E A) : Prop :=
  ∀ (x : E) (a : A), M.bellmanActionValue v n x a ≤ M.bellmanActionValue v n x (f x)

theorem isBellmanMaximizer_def (M : FiniteHorizonMDP E A) (v : E → EReal) (n : Fin M.N) :
    M.IsBellmanMaximizer v n = fun f ↦
      ∀ (x : E) (a : A), M.bellmanActionValue v n x a ≤ M.bellmanActionValue v n x (f x) := by rfl

@[simp]
theorem isBellmanMaximizer_iff (M : FiniteHorizonMDP E A) (v : E → EReal) (n : Fin M.N)
    (f : DecisionRule E A) :
    M.IsBellmanMaximizer v n f ↔
      ∀ (x : E) (a : A), M.bellmanActionValue v n x a ≤ M.bellmanActionValue v n x (f x) := by rfl

/-- Evaluating `bellmanActionValue` along a Bellman maximizer `f` attains `bellmanOp`. -/
theorem bellmanActionValue_eq_bellmanOp_of_isBellmanMaximizer (M : FiniteHorizonMDP E A)
    {v : E → EReal} {n : Fin M.N} {f : DecisionRule E A}
    (hf : M.IsBellmanMaximizer v n f) (x : E) :
    M.bellmanActionValue v n x (f x) = M.bellmanOp v n x := by
  refine le_antisymm (le_bellmanOp M v n x (f x)) ?_
  rw [bellmanOp_apply, isBellmanMaximizer_iff] at *
  exact iSup_le fun a ↦ hf x a

end BellmanOperator

/-! ### Verification Theorem -/

section VerificationTheorem

variable {E A : Type*} [MeasurableSpace E] [MeasurableSpace A]

/-- First part of the verification theorem: under `(A_N)`, every measurable solution `v` of the
Bellman equation dominates the value function `V_n` pointwise at all epochs `n ∈ {0, …, N}`. -/
theorem verification_le (M : FiniteHorizonMDP E A) (hA : M.IsUpperRewardIntegrable)
    {v : Fin (M.N + 1) → E → EReal} (hv : M.IsBellmanSolution v)
    (n : Fin (M.N + 1)) (x : E) :
    M.valueFunction n x ≤ v n x := by
  rcases (isBellmanSolution_iff M v).mp hv with ⟨_, hv_last, hv_step⟩
  refine fin_backwards_induction (fun m ↦ ∀ y : E, M.valueFunction m y ≤ v m y) ?_ ?_ n x
  · intro y; rw [valueFunction_apply, hv_last y]
    exact iSup_le fun π ↦ (policyValue_last M π y).le
  · intro m ih y; rw [valueFunction_apply, hv_step m y]
    refine iSup_le fun π ↦ ?_
    calc
      M.policyValue π m.castSucc y
        = M.bellmanActionValue (M.policyValue π m.succ) m y (π m y) :=
          reward_iteration_eq_bellmanActionValue M hA π m y
      _ ≤ M.bellmanActionValue (M.valueFunction m.succ) m y (π m y) :=
          bellmanActionValue_mono M (fun x' ↦ policyValue_le_valueFunction M π m.succ x') m y _
      _ ≤ M.bellmanActionValue (v m.succ) m y (π m y) :=
          bellmanActionValue_mono M ih m y (π m y)
      _ ≤ M.bellmanOp (v m.succ) m y := le_bellmanOp M (v m.succ) m y (π m y)

/-- Second part of the verification theorem: under `(A_N)`, if `v` solves the Bellman equation
and `πStar = (f_0^*, …, f_{N-1}^*)` consists of measurable Bellman maximizers for `v_{n+1}` at
every epoch `n < N`, then `V_{n, πStar} = v_n = V_n` for all `n` and `πStar` is optimal. -/
theorem verification_eq_and_optimal (M : FiniteHorizonMDP E A)
    (hA : M.IsUpperRewardIntegrable) {v : Fin (M.N + 1) → E → EReal}
    (hv : M.IsBellmanSolution v) {πStar : Policy M.N E A}
    (hmax : ∀ n : Fin M.N, M.IsBellmanMaximizer (v n.succ) n (πStar n)) :
    (∀ n x, M.policyValue πStar n x = v n x) ∧
      (∀ n x, M.valueFunction n x = v n x) ∧
      M.IsOptimalPolicy πStar := by
  rcases (isBellmanSolution_iff M v).mp hv with ⟨_, hv_last, hv_step⟩
  have hpol_eq : ∀ (n : Fin (M.N + 1)) (x : E), M.policyValue πStar n x = v n x := by
    refine fin_backwards_induction (fun m ↦ ∀ y : E, M.policyValue πStar m y = v m y) ?_ ?_
    · intro y; rw [policyValue_last, hv_last]
    · intro m ih y
      rw [reward_iteration_eq_bellmanActionValue M hA πStar m y, funext ih,
        bellmanActionValue_eq_bellmanOp_of_isBellmanMaximizer M (hmax m) y, ← hv_step m y]
  have hval_eq : ∀ (n : Fin (M.N + 1)) (x : E), M.valueFunction n x = v n x := fun n x ↦
    le_antisymm (verification_le M hA hv n x)
      ((hpol_eq n x).symm.trans_le (policyValue_le_valueFunction M πStar n x))
  exact ⟨hpol_eq, hval_eq,
    (isOptimalPolicy_iff M πStar).mpr fun x ↦ (hpol_eq 0 x).trans (hval_eq 0 x).symm⟩

end VerificationTheorem

/-! ### Structure Assumption `(SA_N)` and Finite-Action Instantiation -/

section StructureAssumption

variable {E A : Type*} [MeasurableSpace E] [MeasurableSpace A]

/-- Structure assumption `(SA_N)`: existence of sets `𝕄_n ⊆ {v : E → [-∞, ∞) | v measurable}` for
`n ∈ {0, …, N}` containing `x ↦ β^N g(x)` at `n = N`, closed backward under `bellmanOp`, and
admitting measurable Bellman maximizers at every epoch. -/
def FiniteHorizonMDP.StructureAssumption (M : FiniteHorizonMDP E A) : Prop :=
  ∃ 𝕄 : Fin (M.N + 1) → Set (E → EReal),
    (∀ n v, v ∈ 𝕄 n → Measurable v ∧ ∀ x, v x < ⊤) ∧
      ((fun x ↦ ((M.β ^ M.N * M.g x : ℝ) : EReal)) ∈ 𝕄 (Fin.last M.N)) ∧
      (∀ (n : Fin M.N) {v}, v ∈ 𝕄 n.succ → M.bellmanOp v n ∈ 𝕄 n.castSucc) ∧
      (∀ (n : Fin M.N) {v}, v ∈ 𝕄 n.succ → ∃ f : DecisionRule E A, M.IsBellmanMaximizer v n f)

theorem structureAssumption_def (M : FiniteHorizonMDP E A) :
    M.StructureAssumption =
      ∃ 𝕄 : Fin (M.N + 1) → Set (E → EReal),
        (∀ n v, v ∈ 𝕄 n → Measurable v ∧ ∀ x, v x < ⊤) ∧
          ((fun x ↦ ((M.β ^ M.N * M.g x : ℝ) : EReal)) ∈ 𝕄 (Fin.last M.N)) ∧
          (∀ (n : Fin M.N) {v}, v ∈ 𝕄 n.succ → M.bellmanOp v n ∈ 𝕄 n.castSucc) ∧
          (∀ (n : Fin M.N) {v}, v ∈ 𝕄 n.succ →
            ∃ f : DecisionRule E A, M.IsBellmanMaximizer v n f) := by rfl

@[simp]
theorem structureAssumption_iff (M : FiniteHorizonMDP E A) :
    M.StructureAssumption ↔
      ∃ 𝕄 : Fin (M.N + 1) → Set (E → EReal),
        (∀ n v, v ∈ 𝕄 n → Measurable v ∧ ∀ x, v x < ⊤) ∧
          ((fun x ↦ ((M.β ^ M.N * M.g x : ℝ) : EReal)) ∈ 𝕄 (Fin.last M.N)) ∧
          (∀ (n : Fin M.N) {v}, v ∈ 𝕄 n.succ → M.bellmanOp v n ∈ 𝕄 n.castSucc) ∧
          (∀ (n : Fin M.N) {v}, v ∈ 𝕄 n.succ →
            ∃ f : DecisionRule E A, M.IsBellmanMaximizer v n f) := by rfl

private lemma exists_measurable_maximizer_of_finite [Finite A] [Nonempty A]
    {F : A → E → EReal} (hF : ∀ a, Measurable (F a)) :
    ∃ f : DecisionRule E A, ∀ (x : E) (a : A), F a x ≤ F (f x) x := by
  classical
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hk : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ e a₀)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  suffices ∀ (j : ℕ) (vals : Fin (j + 1) → A),
      ∃ f : E → A, Measurable f ∧ Measurable (fun x ↦ F (f x) x) ∧
        ∀ (i : Fin (j + 1)) (x : E), F (vals i) x ≤ F (f x) x by
    obtain ⟨f, hf, _, hmax⟩ := this m e.symm
    exact ⟨⟨f, hf⟩, fun x a ↦ by simpa using hmax (e a) x⟩
  intro j
  induction j with
  | zero =>
    intro vals
    refine ⟨fun _ ↦ vals 0, measurable_const, hF (vals 0), fun i x ↦ ?_⟩
    exact (Fin.ext (by omega) : i = 0) ▸ le_rfl
  | succ j ih =>
    intro vals
    obtain ⟨prev, hprev_m, hFprev_m, hprev_max⟩ := ih (fun i ↦ vals i.castSucc)
    let cand := vals (Fin.last (j + 1))
    let S : Set E := {x | F (prev x) x ≤ F cand x}
    have hS : MeasurableSet S := measurableSet_le hFprev_m (hF cand)
    let f : E → A := fun x ↦ if x ∈ S then cand else prev x
    have hFf_eq : (fun x ↦ F (f x) x) = fun x ↦ if x ∈ S then F cand x else F (prev x) x := by
      ext x; dsimp [f]; split_ifs <;> rfl
    refine ⟨f, Measurable.ite hS measurable_const hprev_m,
      hFf_eq ▸ Measurable.ite hS (hF cand) hFprev_m, fun i x ↦ ?_⟩
    refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
    · dsimp [f, cand, S]; split_ifs with hx; exacts [le_rfl, le_of_not_ge hx]
    · have hle := hprev_max i₀ x
      dsimp [f, S]; split_ifs with hx; exacts [hle.trans hx, hle]

/-- Whenever the action space `A` is finite and nonempty and the stage and terminal rewards `r`
and `g` are bounded above by real constants, the structure assumption `(SA_N)` holds via the class
of measurable functions bounded above by real constants. -/
theorem structureAssumption_of_finite_boundedAbove [Finite A] [Nonempty A]
    (M : FiniteHorizonMDP E A)
    (h : ∃ C_r C_g : ℝ, (∀ xa, M.r xa ≤ C_r) ∧ (∀ x, M.g x ≤ C_g)) :
    M.StructureAssumption := by
  rcases h with ⟨C_r, C_g, hCr, hCg⟩
  rw [structureAssumption_iff]
  let 𝕄 : Fin (M.N + 1) → Set (E → EReal) :=
    fun _ ↦ {v | Measurable v ∧ ∃ B : ℝ, ∀ x, v x ≤ (B : EReal)}
  have hmax_aux : ∀ (n : Fin M.N) {v : E → EReal}, Measurable v →
      ∃ f : DecisionRule E A, M.IsBellmanMaximizer v n f := fun n {v} hv ↦ by
    obtain ⟨f, hf⟩ := exists_measurable_maximizer_of_finite fun a ↦
      measurable_bellmanActionValue_const M hv n a
    exact ⟨f, (isBellmanMaximizer_iff M v n f).mpr hf⟩
  refine ⟨𝕄, fun _ _ ⟨hv, B, hB⟩ ↦ ⟨hv, fun x ↦ (hB x).trans_lt (EReal.coe_lt_top B)⟩, ?_, ?_,
    fun n _ ⟨hv, _⟩ ↦ hmax_aux n hv⟩
  · refine ⟨(measurable_const.mul M.measurable_g).coe_real_ereal, M.β ^ M.N * C_g, fun x ↦ ?_⟩
    exact EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left (hCg x) (M.β_pow_nonneg M.N))
  · intro n v ⟨hv, B, hB⟩
    obtain ⟨f, hf⟩ := hmax_aux n hv
    have hop_eq : M.bellmanOp v n = fun x ↦ M.bellmanActionValue v n x (f x) :=
      funext fun x ↦ (bellmanActionValue_eq_bellmanOp_of_isBellmanMaximizer M hf x).symm
    refine ⟨hop_eq ▸ measurable_bellmanActionValue_decisionRule M hv n f,
      M.β ^ (n : ℕ) * C_r + B, fun x ↦ ?_⟩
    rw [bellmanOp_apply]
    refine iSup_le fun a ↦ ?_
    rw [bellmanActionValue_apply, EReal.coe_add]
    have hconst_int : erealIntegral (M.p (x, a)) (fun _ ↦ (B : EReal)) = (B : EReal) := by
      rw [erealIntegral_coe_of_integrable (integrable_const B)]; simp
    exact add_le_add
      (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left (hCr (x, a)) (M.β_pow_nonneg (n : ℕ))))
      ((erealIntegral_mono (M.p (x, a)) hB).trans hconst_int.le)

end StructureAssumption

/-! ### Backward Induction and the Structure Theorem -/

section StructureTheorem

variable {E A : Type*} [MeasurableSpace E] [MeasurableSpace A]

private noncomputable def backwardInductionValAux (M : FiniteHorizonMDP E A) :
    (n : ℕ) → n ≤ M.N → E → EReal
  | n, _ =>
    if hlt : n < M.N then
      M.bellmanOp (backwardInductionValAux M (n + 1) (by omega)) ⟨n, hlt⟩
    else
      fun x ↦ ((M.β ^ M.N * M.g x : ℝ) : EReal)
termination_by n _ => M.N - n

/-- Value sequence `(V_n)_{n=0}^N` produced by backward induction from `V_N(x) = β^N g(x)` via
`V_n(x) = (bellmanOp V_{n+1} n)(x)` for `n = N - 1, …, 0`. -/
noncomputable def FiniteHorizonMDP.backwardInductionVal (M : FiniteHorizonMDP E A)
    (n : Fin (M.N + 1)) (x : E) : EReal :=
  backwardInductionValAux M (n : ℕ) (Nat.le_of_lt_succ n.isLt) x

@[simp]
theorem backwardInductionVal_last (M : FiniteHorizonMDP E A) (x : E) :
    M.backwardInductionVal (Fin.last M.N) x = ((M.β ^ M.N * M.g x : ℝ) : EReal) := by
  simp [FiniteHorizonMDP.backwardInductionVal, backwardInductionValAux]

@[simp]
theorem backwardInductionVal_castSucc (M : FiniteHorizonMDP E A) (n : Fin M.N) (x : E) :
    M.backwardInductionVal n.castSucc x =
      M.bellmanOp (M.backwardInductionVal n.succ) n x := by
  simp only [FiniteHorizonMDP.backwardInductionVal, Fin.val_castSucc]
  conv_lhs => rw [backwardInductionValAux]
  simp only [n.isLt, ↓reduceDIte, Fin.eta]
  rfl

private lemma backwardInductionVal_sol_and_maximizer (M : FiniteHorizonMDP E A)
    (hSA : M.StructureAssumption) :
    M.IsBellmanSolution M.backwardInductionVal ∧
      ∃ πStar : Policy M.N E A,
        ∀ n : Fin M.N, M.IsBellmanMaximizer (M.backwardInductionVal n.succ) n (πStar n) := by
  classical
  rcases (structureAssumption_iff M).mp hSA with ⟨𝕄, hM_mem, hM_last, hM_op, hM_max⟩
  have hmem : ∀ n : Fin (M.N + 1), M.backwardInductionVal n ∈ 𝕄 n :=
    fin_backwards_induction (fun m ↦ M.backwardInductionVal m ∈ 𝕄 m)
      (funext (backwardInductionVal_last M) ▸ hM_last)
      fun m ih ↦ funext (backwardInductionVal_castSucc M m) ▸ hM_op m ih
  exact ⟨(isBellmanSolution_iff M M.backwardInductionVal).mpr
      ⟨fun n ↦ (hM_mem n _ (hmem n)).1, backwardInductionVal_last M,
        backwardInductionVal_castSucc M⟩,
    ⟨fun n ↦ (hM_max n (hmem n.succ)).choose, fun n ↦ (hM_max n (hmem n.succ)).choose_spec⟩⟩

/-- Under `(SA_N)`, `M.backwardInductionVal` is a measurable solution of the Bellman equation. -/
theorem backwardInductionVal_isBellmanSolution (M : FiniteHorizonMDP E A)
    (hSA : M.StructureAssumption) :
    M.IsBellmanSolution M.backwardInductionVal :=
  (backwardInductionVal_sol_and_maximizer M hSA).1

/-- Correctness of backward induction: under `(A_N)` and `(SA_N)`, `M.backwardInductionVal n`
coincides with the optimal value function `M.valueFunction n` for all `n` and `x`. -/
theorem backwardInductionVal_eq_valueFunction (M : FiniteHorizonMDP E A)
    (hA : M.IsUpperRewardIntegrable) (hSA : M.StructureAssumption)
    (n : Fin (M.N + 1)) (x : E) :
    M.backwardInductionVal n x = M.valueFunction n x := by
  obtain ⟨hsol, πStar, hmax⟩ := backwardInductionVal_sol_and_maximizer M hSA
  exact ((verification_eq_and_optimal M hA hsol hmax).2.1 n x).symm

/-- First part of the structure theorem: under `(A_N)` and `(SA_N)`, the optimal value functions
`(V_n)_{n=0}^N` form a measurable solution of the Bellman equation. -/
theorem valueFunction_isBellmanSolution (M : FiniteHorizonMDP E A)
    (hA : M.IsUpperRewardIntegrable) (hSA : M.StructureAssumption) :
    M.IsBellmanSolution M.valueFunction :=
  (funext fun n ↦ funext (backwardInductionVal_eq_valueFunction M hA hSA n)) ▸
    backwardInductionVal_isBellmanSolution M hSA

/-- Under `(A_N)` and `(SA_N)`, every optimal value function `V_n : E → EReal` is measurable. -/
theorem measurable_valueFunction (M : FiniteHorizonMDP E A)
    (hA : M.IsUpperRewardIntegrable) (hSA : M.StructureAssumption) (n : Fin (M.N + 1)) :
    Measurable (M.valueFunction n) :=
  ((isBellmanSolution_iff M M.valueFunction).mp (valueFunction_isBellmanSolution M hA hSA)).1 n

/-- Second part of the structure theorem: under `(A_N)` and `(SA_N)`, there exists an optimal
policy `πStar = (f_0^*, …, f_{N-1}^*)` whose decision rule `f_n^*` at each epoch `n < N` is a
measurable Bellman maximizer for `V_{n+1}` and satisfies `V_{n, πStar} = V_n` at all epochs. -/
theorem exists_optimalPolicy_of_structureAssumption (M : FiniteHorizonMDP E A)
    (hA : M.IsUpperRewardIntegrable) (hSA : M.StructureAssumption) :
    ∃ πStar : Policy M.N E A,
      (∀ n : Fin M.N, M.IsBellmanMaximizer (M.valueFunction n.succ) n (πStar n)) ∧
        (∀ n x, M.policyValue πStar n x = M.valueFunction n x) ∧
        M.IsOptimalPolicy πStar := by
  obtain ⟨hsol, πStar, hmax⟩ := backwardInductionVal_sol_and_maximizer M hSA
  have hver := verification_eq_and_optimal M hA hsol hmax
  have heq : M.backwardInductionVal = M.valueFunction :=
    funext fun n ↦ funext fun x ↦ (hver.2.1 n x).symm
  exact ⟨πStar, fun n ↦ by simpa only [heq] using hmax n,
    fun n x ↦ (hver.1 n x).trans (hver.2.1 n x).symm, hver.2.2⟩

end StructureTheorem

/-! ### Concrete Continuous-State Multi-Step MDP Witness -/

section ConcreteWitness

/-- Non-degenerate 2-step continuous-state (`E = ℝ`) control MDP with binary steering actions
`A = Bool`, state-and-action dependent damped drift `x' = x / 2 ± 1`, discount factor `β = 1 / 2`,
and unbounded-below quadratic tracking rewards `r(x, a) = -x^2 - (1/4)·1_{a=true}` and
`g(x) = -x^2`. -/
noncomputable def dampedQuadraticMDP : FiniteHorizonMDP ℝ Bool where
  N := 2
  p := Kernel.deterministic
    (fun xa : ℝ × Bool ↦ xa.1 / 2 + if xa.2 then (1 : ℝ) else -1)
    ((measurable_fst.div_const 2).add
      (Measurable.ite ((MeasurableSet.singleton true).preimage measurable_snd)
        measurable_const measurable_const))
  isMarkov_p := inferInstance
  p₀ := Measure.dirac (0 : ℝ)
  isProb_p₀ := inferInstance
  r := fun xa ↦ -(xa.1 ^ 2) - if xa.2 then (1 / 4 : ℝ) else 0
  measurable_r := (measurable_fst.pow_const 2).neg.sub
    (Measurable.ite ((MeasurableSet.singleton true).preimage measurable_snd)
      measurable_const measurable_const)
  β := 1 / 2
  β_pos := by norm_num
  β_le_one := by norm_num
  g := fun x ↦ -(x ^ 2)
  measurable_g := (measurable_id.pow_const 2).neg

/-- `dampedQuadraticMDP` satisfies both `(A_N)` and `(SA_N)` on `E = ℝ` with horizon `N = 2`,
and therefore its value function solves the Bellman equation and admits an optimal policy. -/
theorem dampedQuadraticMDP_satisfies_assumptions_and_has_optimalPolicy :
    dampedQuadraticMDP.N = 2 ∧
      dampedQuadraticMDP.IsUpperRewardIntegrable ∧
      dampedQuadraticMDP.StructureAssumption ∧
      dampedQuadraticMDP.IsBellmanSolution dampedQuadraticMDP.valueFunction ∧
      ∃ πStar : Policy dampedQuadraticMDP.N ℝ Bool, dampedQuadraticMDP.IsOptimalPolicy πStar := by
  have hbnd : ∃ C_r C_g : ℝ,
      (∀ xa, dampedQuadraticMDP.r xa ≤ C_r) ∧ (∀ x, dampedQuadraticMDP.g x ≤ C_g) := by
    refine ⟨0, 0, fun xa ↦ ?_, fun x ↦ ?_⟩
    · dsimp [dampedQuadraticMDP]; have := sq_nonneg xa.1; split_ifs <;> linarith
    · dsimp [dampedQuadraticMDP]; linarith [sq_nonneg x]
  have hA := isUpperRewardIntegrable_of_boundedAbove dampedQuadraticMDP hbnd
  have hSA := structureAssumption_of_finite_boundedAbove dampedQuadraticMDP hbnd
  obtain ⟨πStar, _, _, hopt⟩ :=
    exists_optimalPolicy_of_structureAssumption dampedQuadraticMDP hA hSA
  exact ⟨rfl, hA, hSA, valueFunction_isBellmanSolution dampedQuadraticMDP hA hSA, πStar, hopt⟩

end ConcreteWitness

/-! ### Action-Value (`Q`) Functions and the `Q`-Bellman Equation -/

section QFunctions

variable {E A : Type*} [MeasurableSpace E] [MeasurableSpace A]

/-- Modified policy `π_{n,a} = (f_0, …, f_{n-1}, x ↦ a, f_{n+1}, …, f_{N-1})` replacing the
decision rule at epoch `n` by the constant action `a` while leaving all other epochs unchanged. -/
def Policy.modify {N : ℕ} (π : Policy N E A) (n : Fin N) (a : A) : Policy N E A :=
  fun k ↦ if k = n then DecisionRule.const a else π k

theorem Policy.modify_def {N : ℕ} (π : Policy N E A) (n : Fin N) (a : A) :
    π.modify n a = fun k ↦ if k = n then DecisionRule.const a else π k := by rfl

@[simp]
theorem Policy.modify_self {N : ℕ} (π : Policy N E A) (n : Fin N) (a : A) :
    π.modify n a n = DecisionRule.const a := by simp [Policy.modify_def]

@[simp]
theorem Policy.modify_ne {N : ℕ} (π : Policy N E A) (n : Fin N) (a : A) {k : Fin N} (h : k ≠ n) :
    π.modify n a k = π k := by simp [Policy.modify_def, h]

/-- Policy action-value function (`Q`-function) `Q^π(n, x, a)`: equals `V_{n, π_{n,a}}(x)` for
decision epochs `n < N`, and equals the discounted terminal reward `β^N g(x)` at `n = N`. -/
noncomputable def FiniteHorizonMDP.policyQ (M : FiniteHorizonMDP E A) (π : Policy M.N E A)
    (n : Fin (M.N + 1)) (x : E) (a : A) : EReal :=
  if h : (n : ℕ) < M.N then
    M.policyValue (π.modify ⟨(n : ℕ), h⟩ a) n x
  else
    ((M.β ^ M.N * M.g x : ℝ) : EReal)

theorem policyQ_def (M : FiniteHorizonMDP E A) (π : Policy M.N E A) (n : Fin (M.N + 1)) :
    M.policyQ π n = fun x a ↦
      if h : (n : ℕ) < M.N then M.policyValue (π.modify ⟨(n : ℕ), h⟩ a) n x
      else ((M.β ^ M.N * M.g x : ℝ) : EReal) := by rfl

@[simp]
theorem policyQ_last (M : FiniteHorizonMDP E A) (π : Policy M.N E A) (x : E) (a : A) :
    M.policyQ π (Fin.last M.N) x a = ((M.β ^ M.N * M.g x : ℝ) : EReal) := by
  simp [FiniteHorizonMDP.policyQ]

@[simp]
theorem policyQ_castSucc (M : FiniteHorizonMDP E A) (π : Policy M.N E A) (n : Fin M.N)
    (x : E) (a : A) :
    M.policyQ π n.castSucc x a = M.policyValue (π.modify n a) n.castSucc x := by
  simp [FiniteHorizonMDP.policyQ, n.isLt]

/-- Under `(A_N)`, every policy `Q`-value satisfies `Q^π(n, x, a) < ⊤`. -/
theorem policyQ_lt_top (M : FiniteHorizonMDP E A) (hA : M.IsUpperRewardIntegrable)
    (π : Policy M.N E A) (n : Fin (M.N + 1)) (x : E) (a : A) :
    M.policyQ π n x a < ⊤ :=
  Fin.lastCases (by rw [policyQ_last]; exact EReal.coe_lt_top _)
    (fun m ↦ by rw [policyQ_castSucc]; exact policyValue_lt_top M hA (π.modify m a) m.castSucc x) n

/-- For any policy `π`, epoch `n`, and fixed action `a`, `x ↦ Q^π(n, x, a)` is measurable. -/
theorem measurable_policyQ_const (M : FiniteHorizonMDP E A) (π : Policy M.N E A)
    (n : Fin (M.N + 1)) (a : A) :
    Measurable (fun x : E ↦ M.policyQ π n x a) :=
  Fin.lastCases
    (by simp_rw [policyQ_last]; exact (M.measurable_g.const_mul (M.β ^ M.N)).coe_real_ereal)
    (fun m ↦ by simpa only [policyQ_castSucc] using measurable_policyValue M (π.modify m a) _) n

/-- One-step Bellman representation of `Q^π`: under `(A_N)`, for every `n < N`, `x ∈ E`, and
`a ∈ A`, `Q^π(n, x, a) = β^n r(x, a) + ∫_E V_{n+1, π}(x') p(dx' | x, a)`. -/
theorem policyQ_castSucc_eq_bellmanActionValue (M : FiniteHorizonMDP E A)
    (hA : M.IsUpperRewardIntegrable) (π : Policy M.N E A) (n : Fin M.N) (x : E) (a : A) :
    M.policyQ π n.castSucc x a = M.bellmanActionValue (M.policyValue π n.succ) n x a := by
  rw [policyQ_castSucc, reward_iteration M hA (π.modify n a) n x, Policy.modify_self,
    DecisionRule.const_apply, bellmanActionValue_apply]
  congr 1; refine congr_arg (erealIntegral _) (funext fun x' ↦ policyValue_congr_of_ge M ?_ x')
  exact fun k hk ↦ Policy.modify_ne π n a fun hkn ↦ by subst hkn; simp at hk

/-- Joint measurability of `(x, a) ↦ Q^π(n, x, a)` on `E × A` under `(A_N)`. -/
theorem measurable_policyQ (M : FiniteHorizonMDP E A) (hA : M.IsUpperRewardIntegrable)
    (π : Policy M.N E A) (n : Fin (M.N + 1)) :
    Measurable (fun xa : E × A ↦ M.policyQ π n xa.1 xa.2) := by
  refine Fin.lastCases (by simp_rw [policyQ_last]; exact
    ((M.measurable_g.comp measurable_fst).const_mul (M.β ^ M.N)).coe_real_ereal) (fun m ↦ ?_) n
  exact (funext fun xa : E × A ↦ policyQ_castSucc_eq_bellmanActionValue M hA π m xa.1 xa.2) ▸
    measurable_bellmanActionValue M (measurable_policyValue M π m.succ) m

private lemma policyValue_castSucc_congr (M : FiniteHorizonMDP E A)
    {π₁ π₂ : Policy M.N E A} {n : Fin M.N} {x : E} (hx : π₁ n x = π₂ n x)
    (hsucc : ∀ k : Fin M.N, (n.succ : ℕ) ≤ (k : ℕ) → π₁ k = π₂ k) :
    M.policyValue π₁ n.castSucc x = M.policyValue π₂ n.castSucc x := by
  have hret : ∀ ω : Trajectory M.N E,
      M.totalReturn π₁ n.castSucc (fun i ↦ if (i : ℕ) ≤ (n : ℕ) then x else ω i) =
        M.totalReturn π₂ n.castSucc (fun i ↦ if (i : ℕ) ≤ (n : ℕ) then x else ω i) := fun ω ↦ by
    rw [totalReturn_apply, totalReturn_apply]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hnk : (n.castSucc : ℕ) ≤ (k : ℕ)
    · simp only [hnk, ↓reduceIte]
      by_cases hkn : k = n
      · subst hkn; simp [hx]
      · have hne : (k : ℕ) ≠ (n : ℕ) := fun hv ↦ hkn (Fin.ext hv)
        rw [hsucc k (by simp only [Fin.val_castSucc] at hnk; simp only [Fin.val_succ]; omega)]
    · simp only [hnk, ↓reduceIte]
  have hpart : ∀ {φ : ℝ → ℝ≥0∞}, Measurable φ →
      (∫⁻ ω, φ (M.totalReturn π₁ n.castSucc ω) ∂(M.condPathKernel π₁ n.castSucc x)) =
        ∫⁻ ω, φ (M.totalReturn π₂ n.castSucc ω) ∂(M.condPathKernel π₂ n.castSucc x) :=
    fun {φ} hφ ↦ by
      rw [lintegral_condPathKernel_castSucc M π₁ n x (F := fun ω ↦ φ (M.totalReturn π₁ _ ω))
          (hφ.comp (measurable_totalReturn M π₁ _)),
        lintegral_condPathKernel_castSucc M π₂ n x (F := fun ω ↦ φ (M.totalReturn π₂ _ ω))
          (hφ.comp (measurable_totalReturn M π₂ _)),
        hx, condPathKernel_congr_of_ge M hsucc]
      simp_rw [hret]
  rw [policyValue_apply, policyValue_apply, erealIntegral_def, erealIntegral_def]; congr 2
  · exact hpart measurable_coe_real_ereal.ereal_toENNReal
  · exact hpart (EReal.neg_strictAnti.antitone.measurable.comp
      measurable_coe_real_ereal).ereal_toENNReal

/-- Consistency of `Q^π` and `V_{n,π}`: evaluating `Q^π` at `π_n(x)` recovers `V_{n,π}(x)`. -/
theorem policyQ_self_eq_policyValue (M : FiniteHorizonMDP E A) (π : Policy M.N E A)
    (n : Fin M.N) (x : E) :
    M.policyQ π n.castSucc x (π n x) = M.policyValue π n.castSucc x := by
  rw [policyQ_castSucc]
  exact policyValue_castSucc_congr M (by simp) fun k hk ↦
    Policy.modify_ne π n (π n x) fun hkn ↦ by subst hkn; simp at hk

/-- Optimal action-value function (`Q`-function) `Q(n, x, a) = sup_{π ∈ Ξ} Q^π(n, x, a)`. -/
noncomputable def FiniteHorizonMDP.optimalQ (M : FiniteHorizonMDP E A)
    (n : Fin (M.N + 1)) (x : E) (a : A) : EReal :=
  ⨆ π : Policy M.N E A, M.policyQ π n x a

theorem optimalQ_def (M : FiniteHorizonMDP E A) (n : Fin (M.N + 1)) :
    M.optimalQ n = fun x a ↦ ⨆ π : Policy M.N E A, M.policyQ π n x a := by rfl

@[simp]
theorem optimalQ_apply (M : FiniteHorizonMDP E A) (n : Fin (M.N + 1)) (x : E) (a : A) :
    M.optimalQ n x a = ⨆ π : Policy M.N E A, M.policyQ π n x a := by rfl

/-- Every policy action-value `Q^π(n, x, a)` is at most `Q(n, x, a)`. -/
theorem policyQ_le_optimalQ (M : FiniteHorizonMDP E A) (π : Policy M.N E A)
    (n : Fin (M.N + 1)) (x : E) (a : A) :
    M.policyQ π n x a ≤ M.optimalQ n x a := by
  rw [optimalQ_apply]; exact le_iSup (fun π' : Policy M.N E A ↦ M.policyQ π' n x a) π

/-- Terminal boundary condition for `optimalQ` when `A` is nonempty: `Q(N, x, a) = β^N g(x)`. -/
theorem optimalQ_last [Nonempty A] (M : FiniteHorizonMDP E A) (x : E) (a : A) :
    M.optimalQ (Fin.last M.N) x a = ((M.β ^ M.N * M.g x : ℝ) : EReal) := by simp [optimalQ_apply]

/-- Under `(A_N)`, `Q(n, x, a) < ⊤` for all `n`, `x`, and `a`. -/
theorem optimalQ_lt_top (M : FiniteHorizonMDP E A) (hA : M.IsUpperRewardIntegrable)
    (n : Fin (M.N + 1)) (x : E) (a : A) :
    M.optimalQ n x a < ⊤ := by
  rw [optimalQ_apply]
  refine Fin.lastCases
    (lt_of_le_of_lt (iSup_le fun π ↦ (policyQ_last M π x a).le) (EReal.coe_lt_top _))
    (fun m ↦ lt_of_le_of_lt (iSup_le fun π ↦ ?_) (valueFunction_lt_top M hA m.castSucc x)) n
  rw [policyQ_castSucc]; exact policyValue_le_valueFunction M (π.modify m a) m.castSucc x

/-- Taking `sup_{a ∈ A} Q(n, x, a)` recovers the optimal value function `V_n(x)`. -/
theorem iSup_optimalQ_eq_valueFunction [Nonempty A] (M : FiniteHorizonMDP E A)
    (n : Fin (M.N + 1)) (x : E) :
    (⨆ a : A, M.optimalQ n x a) = M.valueFunction n x := by
  refine Fin.lastCases (by simp [valueFunction_last]) (fun m ↦ le_antisymm ?_ ?_) n
  · refine iSup_le fun a ↦ ?_
    rw [optimalQ_apply]; refine iSup_le fun π ↦ ?_
    rw [policyQ_castSucc]; exact policyValue_le_valueFunction M (π.modify m a) m.castSucc x
  · rw [valueFunction_apply]
    exact iSup_le fun π ↦ (policyQ_self_eq_policyValue M π m x).symm.trans_le
      ((policyQ_le_optimalQ M π m.castSucc x (π m x)).trans
        (le_iSup (fun a : A ↦ M.optimalQ m.castSucc x a) (π m x)))

/-- Unconditional Bellman upper bound for `optimalQ` under `(A_N)`. -/
theorem optimalQ_le_bellman (M : FiniteHorizonMDP E A) (hA : M.IsUpperRewardIntegrable)
    (n : Fin M.N) (x : E) (a : A) :
    M.optimalQ n.castSucc x a ≤
      ((M.β ^ (n : ℕ) * M.r (x, a) : ℝ) : EReal) +
        erealIntegral (M.p (x, a)) (fun x' ↦ ⨆ a' : A, M.optimalQ n.succ x' a') := by
  have : Nonempty A := ⟨a⟩
  rw [funext (iSup_optimalQ_eq_valueFunction M n.succ), optimalQ_apply]
  refine iSup_le fun π ↦ ?_
  rw [policyQ_castSucc_eq_bellmanActionValue M hA π n x a, bellmanActionValue_apply]
  exact add_le_add le_rfl
    (erealIntegral_mono (M.p (x, a)) fun x' ↦ policyValue_le_valueFunction M π n.succ x')

/-- `Q`-Bellman optimality equation: under `(A_N)` and `(SA_N)`, for every epoch `n < N`, state
`x ∈ E`, and action `a ∈ A`,
`Q(n, x, a) = β^n r(x, a) + ∫_E (sup_{a' ∈ A} Q(n + 1, x', a')) p(dx' | x, a)`. -/
theorem optimalQ_bellman (M : FiniteHorizonMDP E A) (hA : M.IsUpperRewardIntegrable)
    (hSA : M.StructureAssumption) (n : Fin M.N) (x : E) (a : A) :
    M.optimalQ n.castSucc x a =
      ((M.β ^ (n : ℕ) * M.r (x, a) : ℝ) : EReal) +
        erealIntegral (M.p (x, a)) (fun x' ↦ ⨆ a' : A, M.optimalQ n.succ x' a') := by
  have : Nonempty A := ⟨a⟩
  refine le_antisymm (optimalQ_le_bellman M hA n x a) ?_
  obtain ⟨πStar, _, hpol_eq, _⟩ := exists_optimalPolicy_of_structureAssumption M hA hSA
  have hval : M.valueFunction n.succ = fun x' ↦ ⨆ a' : A, M.optimalQ n.succ x' a' :=
    funext fun x' ↦ (iSup_optimalQ_eq_valueFunction M n.succ x').symm
  calc
    ((M.β ^ (n : ℕ) * M.r (x, a) : ℝ) : EReal) +
        erealIntegral (M.p (x, a)) (fun x' ↦ ⨆ a' : A, M.optimalQ n.succ x' a')
      = M.bellmanActionValue (M.policyValue πStar n.succ) n x a := by
        rw [bellmanActionValue_apply, funext (hpol_eq n.succ), hval]
    _ = M.policyQ πStar n.castSucc x a :=
        (policyQ_castSucc_eq_bellmanActionValue M hA πStar n x a).symm
    _ ≤ M.optimalQ n.castSucc x a := policyQ_le_optimalQ M πStar n.castSucc x a

/-- Under `(A_N)` and `(SA_N)`, `Q(n, x, a)` equals `M.bellmanActionValue (V_{n+1}) n x a`. -/
theorem optimalQ_eq_bellmanActionValue_valueFunction (M : FiniteHorizonMDP E A)
    (hA : M.IsUpperRewardIntegrable) (hSA : M.StructureAssumption)
    (n : Fin M.N) (x : E) (a : A) :
    M.optimalQ n.castSucc x a = M.bellmanActionValue (M.valueFunction n.succ) n x a := by
  have : Nonempty A := ⟨a⟩
  rw [optimalQ_bellman M hA hSA n x a, bellmanActionValue_apply,
    funext (iSup_optimalQ_eq_valueFunction M n.succ)]

/-- Any policy `πStar` whose decision rules greedily maximize `a ↦ Q(n, x, a)` at every epoch
`n < N` is an optimal policy under `(A_N)` and `(SA_N)`. -/
theorem isOptimalPolicy_of_optimalQ_maximizer (M : FiniteHorizonMDP E A)
    (hA : M.IsUpperRewardIntegrable) (hSA : M.StructureAssumption) {πStar : Policy M.N E A}
    (hmax : ∀ (n : Fin M.N) (x : E) (a : A),
      M.optimalQ n.castSucc x a ≤ M.optimalQ n.castSucc x (πStar n x)) :
    M.IsOptimalPolicy πStar := by
  have hbell_max : ∀ n : Fin M.N, M.IsBellmanMaximizer (M.valueFunction n.succ) n (πStar n) :=
    fun n ↦ (isBellmanMaximizer_iff M _ n (πStar n)).mpr fun x a ↦ by
      rw [← optimalQ_eq_bellmanActionValue_valueFunction M hA hSA n x a,
        ← optimalQ_eq_bellmanActionValue_valueFunction M hA hSA n x (πStar n x)]
      exact hmax n x a
  exact (verification_eq_and_optimal M hA
    (valueFunction_isBellmanSolution M hA hSA) hbell_max).2.2

/-- Counterexample to the literal `V_N = g` initialization in `\label{alg:backward_induction}`
(`main.tex` line 512) under `(A_N)` and `(SA_N)`: for `N = 1`, `β = 1 / 2`, and `g ≡ 1`, the
true terminal optimal value `V_1(x) = β^1 g(x) = 1 / 2` differs from `g(x) = 1`. -/
theorem backwardInduction_terminal_vs_g_counterexample :
    ∃ (M : FiniteHorizonMDP ℝ Unit), M.IsUpperRewardIntegrable ∧ M.StructureAssumption ∧
      ∀ x : ℝ, M.valueFunction (Fin.last M.N) x ≠ (M.g x : EReal) := by
  refine ⟨{
    N := 1
    p := Kernel.deterministic (fun q : ℝ × Unit ↦ q.1) measurable_fst
    isMarkov_p := inferInstance
    p₀ := Measure.dirac 0
    isProb_p₀ := inferInstance
    r := fun _ ↦ 0
    measurable_r := measurable_const
    β := 1 / 2
    β_pos := by norm_num
    β_le_one := by norm_num
    g := fun _ ↦ 1
    measurable_g := measurable_const }, ?_, ?_, ?_⟩
  · exact isUpperRewardIntegrable_of_boundedAbove _ ⟨0, 1, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  · exact structureAssumption_of_finite_boundedAbove _ ⟨0, 1, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  · intro x; rw [valueFunction_last]; norm_num

end QFunctions

end Papers.arxiv_2405_08824
