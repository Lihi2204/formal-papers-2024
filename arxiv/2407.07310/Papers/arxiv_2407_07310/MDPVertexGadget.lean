module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayanth Bhargav, Mahsa Ghasemi, Shreyas
   Sundaram, "Optimal Sensor and Actuator Selection for Factored Markov Decision Processes:
   Complexity, Approximability and Algorithms", arXiv:2407.07310 (v3),
   https://arxiv.org/abs/2407.07310. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2407_07310.FactoredMDP
public import Papers.arxiv_2407_07310.UnobservedSafety
public import Papers.arxiv_2407_07310.UnobservedSlackBounds
public import Papers.arxiv_2407_07310.ProductUnobservedBounds

import Mathlib.Tactic.FinCases

/-!
# Four-State Gadget MDP and 4-Bit One-Hot Encoding (`Examples 1–4`, `Section 3.1`)

Formalizes the four-state building-block MDP $\bar{\mathcal{M}}$ of `Example 1` and
$\tilde{\mathcal{M}}$ of `Example 2` (reused in `Theorems 1–2` and `Examples 3–4`) from
`arXiv:2407.07310v3`:

* `GadgetVertex`: four-element state space $\{A, B, C, D\}$, safe subset `IsSafe` ($\{A, B\}$),
  and 4-bit one-hot encoding `bitVec` ($A = 1000, B = 0100, C = 0010, D = 0001$).
* `fourBitC`, `fourBitFinsetOr`, `fourBitAnd`, `fourBitFinsetAnd`, `maskedOrC`: bitwise Boolean
  operations defining $\tilde{s}_i = (\bigvee_{j} s_j) \wedge (0010)$ (`Section 3.1 (line 339)`)
  and `Equation (6)` (`eq:greedy_value` at line 638).
* `halfAB`, `gadgetTransition`, `gadgetTransitionSelfLoop`, `gadgetReward`: initial distribution
  $b_0 = [0.5, 0.5, 0, 0]$, transition kernels $\mathcal{T}_0, \mathcal{T}_1, \mathcal{T}_2$ (and
  identity default variant $\mathcal{T}_0 = I_4$), and reward function $r(s, a)$.
* `gadgetOptValue`, `optValue_gadgetTransition`, `optValue_gadgetTransitionSelfLoop`, and
  `gadget_gamble_hyps`: exact Bellman optimal value vector $[R/(1-\gamma), R/(1-\gamma),
  R/(1-\gamma), -(1+\delta)R/(1-\gamma)]$ and de-gambling hypotheses on $\{A, B\}$.

## Main declarations

* `Papers.arxiv_2407_07310.GadgetVertex`
* `Papers.arxiv_2407_07310.GadgetVertex.IsSafe`
* `Papers.arxiv_2407_07310.GadgetVertex.bitVec`
* `Papers.arxiv_2407_07310.maskedOrC`
* `Papers.arxiv_2407_07310.halfAB`
* `Papers.arxiv_2407_07310.gadgetTransition`
* `Papers.arxiv_2407_07310.gadgetTransitionSelfLoop`
* `Papers.arxiv_2407_07310.gadgetReward`
* `Papers.arxiv_2407_07310.gadgetOptValue`
* `Papers.arxiv_2407_07310.optValue_gadgetTransition`
* `Papers.arxiv_2407_07310.optValue_gadgetTransitionSelfLoop`
* `Papers.arxiv_2407_07310.gadget_gamble_hyps`

## Source correspondence

* `main.tex` (`arXiv:2407.07310v3`, Section 3.1 and Appendices B–C):
  `Example 1`, `Example 2`, 4-bit one-hot encoding (`line 328`), `Section 3.1 (line 339)`, and
  `Equation (6)` (`eq:greedy_value` at line 638).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_07310

open scoped BigOperators ENNReal NNReal Topology
open Filter ProbabilityTheory

/-! ### Four-State Carrier and 4-Bit One-Hot Encoding -/

/-- State space $\mathcal{S} = \{A, B, C, D\}$ of the gadget MDPs $\bar{\mathcal{M}}$ and
$\tilde{\mathcal{M}}$ (`Examples 1–4`). -/
inductive GadgetVertex
  | A
  | B
  | C
  | D
  deriving DecidableEq, Repr, Inhabited

instance : Fintype GadgetVertex :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun i ↦ match i with | 0 => .A | 1 => .B | 2 => .C | 3 => .D
      invFun := fun s ↦ match s with | .A => 0 | .B => 1 | .C => 2 | .D => 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun s ↦ by cases s <;> rfl }

lemma univ_gadgetVertex :
    (Finset.univ : Finset GadgetVertex) = {.A, .B, .C, .D} := by
  ext s
  cases s <;> simp

namespace GadgetVertex

/-- Safe unrevealed states $\{A, B\} \subseteq \mathcal{S}$. -/
def IsSafe : GadgetVertex → Prop
  | .A => True
  | .B => True
  | .C => False
  | .D => False

instance : DecidablePred IsSafe := fun s ↦
  match s with
  | .A => instDecidableTrue
  | .B => instDecidableTrue
  | .C => instDecidableFalse
  | .D => instDecidableFalse

@[simp] lemma isSafe_A : IsSafe .A := trivial
@[simp] lemma isSafe_B : IsSafe .B := trivial
@[simp] lemma not_isSafe_C : ¬ IsSafe .C := fun h ↦ h
@[simp] lemma not_isSafe_D : ¬ IsSafe .D := fun h ↦ h

lemma isSafe_iff_ne_CD (s : GadgetVertex) : s.IsSafe ↔ s ≠ .C ∧ s ≠ .D := by
  cases s <;> simp

lemma not_isSafe_iff_eq_CD (s : GadgetVertex) : ¬ s.IsSafe ↔ s = .C ∨ s = .D := by
  cases s <;> simp

/-- Four-bit one-hot encoding of `GadgetVertex`:
`A = 1000`, `B = 0100`, `C = 0010`, `D = 0001` (`main.tex` line 328). -/
def bitVec (s : GadgetVertex) (b : Fin 4) : Bool :=
  match s, b with
  | .A, 0 => true
  | .B, 1 => true
  | .C, 2 => true
  | .D, 3 => true
  | _, _ => false

@[simp, grind =]
lemma bitVec_two_iff (s : GadgetVertex) : s.bitVec 2 = true ↔ s = .C := by
  cases s <;> decide

end GadgetVertex

/-- Target bit pattern `0010` representing state `C`. -/
def fourBitC : Fin 4 → Bool := GadgetVertex.C.bitVec

/-- Componentwise bitwise Boolean OR over a finite family of 4-bit strings (`main.tex` fn. 1). -/
def fourBitFinsetOr {ι : Type*} (S : Finset ι) (f : ι → Fin 4 → Bool) : Fin 4 → Bool :=
  fun b ↦ decide (∃ x ∈ S, f x b = true)

/-- Componentwise bitwise Boolean AND of two 4-bit strings (`main.tex` fn. 2). -/
def fourBitAnd (u v : Fin 4 → Bool) : Fin 4 → Bool :=
  fun b ↦ u b && v b

/-- Componentwise bitwise Boolean AND over a finite family of 4-bit strings. -/
def fourBitFinsetAnd {ι : Type*} (S : Finset ι) (f : ι → Fin 4 → Bool) : Fin 4 → Bool :=
  fun b ↦ decide (∀ x ∈ S, f x b = true)

/-- Masked bitwise disjunction $\tilde{s} = (\bigvee_{j \in S} s_j) \wedge (0010)$
(`Section 3.1 (line 339)`). -/
def maskedOrC {ι : Type*} (S : Finset ι) (s : ι → GadgetVertex) : Fin 4 → Bool :=
  fourBitAnd (fourBitFinsetOr S fun j ↦ (s j).bitVec) fourBitC

@[simp]
lemma maskedOrC_apply_two {ι : Type*} (S : Finset ι) (s : ι → GadgetVertex) :
    maskedOrC S s 2 = decide (∃ j ∈ S, s j = .C) := by
  simp [maskedOrC, fourBitAnd, fourBitFinsetOr, fourBitC, GadgetVertex.bitVec_two_iff]

@[simp, grind =]
lemma maskedOrC_eq_fourBitC_iff {ι : Type*} (S : Finset ι) (s : ι → GadgetVertex) :
    maskedOrC S s = fourBitC ↔ ∃ j ∈ S, s j = .C := by
  constructor
  · intro h
    have h2 : maskedOrC S s 2 = fourBitC 2 := congrFun h 2
    rw [maskedOrC_apply_two] at h2
    exact decide_eq_true_eq.mp h2
  · intro h
    ext b
    fin_cases b <;> dsimp only
    · simp [maskedOrC, fourBitAnd, fourBitC, GadgetVertex.bitVec]
    · simp [maskedOrC, fourBitAnd, fourBitC, GadgetVertex.bitVec]
    · change maskedOrC S s 2 = fourBitC 2
      rw [maskedOrC_apply_two]
      exact decide_eq_true h
    · simp [maskedOrC, fourBitAnd, fourBitC, GadgetVertex.bitVec]

lemma finsetAnd_maskedOrC_eq_fourBitC_iff {κ ι : Type*} (T : Finset κ) (hT : T.Nonempty)
    (cov : κ → Finset ι) (s : ι → GadgetVertex) :
    fourBitFinsetAnd T (fun i ↦ maskedOrC (cov i) s) = fourBitC ↔
      ∀ i ∈ T, ∃ j ∈ cov i, s j = .C := by
  constructor
  · intro h i hi
    have h2 : fourBitFinsetAnd T (fun k ↦ maskedOrC (cov k) s) 2 = fourBitC 2 := congrFun h 2
    simp only [fourBitFinsetAnd, fourBitC, GadgetVertex.bitVec, decide_eq_true_eq] at h2
    have hi2 := h2 i hi
    rw [maskedOrC_apply_two, decide_eq_true_eq] at hi2
    exact hi2
  · intro h
    ext b
    fin_cases b <;> dsimp only
    · obtain ⟨i₀, hi₀⟩ := hT
      have hf : ¬ ∀ i ∈ T, maskedOrC (cov i) s 0 = true := fun hall ↦ by
        have h0 := hall i₀ hi₀
        simp [maskedOrC, fourBitAnd, fourBitC, GadgetVertex.bitVec] at h0
      simp [fourBitFinsetAnd, fourBitC, GadgetVertex.bitVec, hf]
    · obtain ⟨i₀, hi₀⟩ := hT
      have hf : ¬ ∀ i ∈ T, maskedOrC (cov i) s 1 = true := fun hall ↦ by
        have h1 := hall i₀ hi₀
        simp [maskedOrC, fourBitAnd, fourBitC, GadgetVertex.bitVec] at h1
      simp [fourBitFinsetAnd, fourBitC, GadgetVertex.bitVec, hf]
    · change fourBitFinsetAnd T (fun i ↦ maskedOrC (cov i) s) 2 = fourBitC 2
      simp only [fourBitFinsetAnd, fourBitC, GadgetVertex.bitVec, maskedOrC_apply_two,
        decide_eq_true_eq]
      exact h
    · obtain ⟨i₀, hi₀⟩ := hT
      have hf : ¬ ∀ i ∈ T, maskedOrC (cov i) s 3 = true := fun hall ↦ by
        have h3 := hall i₀ hi₀
        simp [maskedOrC, fourBitAnd, fourBitC, GadgetVertex.bitVec] at h3
      simp [fourBitFinsetAnd, fourBitC, GadgetVertex.bitVec, hf]

/-! ### Initial Distribution, Transition Kernels, Reward Function, and Bellman Solution -/

/-- Uniform initial distribution $b_0 = [0.5, 0.5, 0, 0]$ over $\{A, B, C, D\}$. -/
noncomputable def halfAB : PMF GadgetVertex :=
  let f : GadgetVertex → ℝ≥0∞ := fun s ↦ match s with
    | .A => 1 / 2
    | .B => 1 / 2
    | .C => 0
    | .D => 0
  ⟨f, by
    have htot : (∑ s : GadgetVertex, f s) = 1 := by
      rw [univ_gadgetVertex]
      simp [f, ENNReal.inv_two_add_inv_two]
    exact Eq.subst (motive := fun x ↦ HasSum f x) htot (hasSum_fintype f)⟩

@[simp, grind =] lemma halfAB_apply_A : halfAB .A = 1 / 2 := rfl
@[simp, grind =] lemma halfAB_apply_B : halfAB .B = 1 / 2 := rfl
@[simp, grind =] lemma halfAB_apply_C : halfAB .C = 0 := rfl
@[simp, grind =] lemma halfAB_apply_D : halfAB .D = 0 := rfl

@[grind =]
lemma toReal_halfAB_apply_A : (halfAB .A).toReal = 1 / 2 := by
  rw [halfAB_apply_A]
  simp

@[grind =]
lemma toReal_halfAB_apply_B : (halfAB .B).toReal = 1 / 2 := by
  rw [halfAB_apply_B]
  simp

@[simp, grind =]
lemma toReal_halfAB_apply_C : (halfAB .C).toReal = 0 := by
  rw [halfAB_apply_C]
  simp

@[simp, grind =]
lemma toReal_halfAB_apply_D : (halfAB .D).toReal = 0 := by
  rw [halfAB_apply_D]
  simp

@[grind =]
lemma mem_support_halfAB_iff (s : GadgetVertex) : s ∈ halfAB.support ↔ s.IsSafe := by
  cases s <;> simp [PMF.mem_support_iff]

/-- Transition kernel $\mathcal{T}(s' \mid s, a)$ for `Example 1` and `Example 2`:
- `a = 0`: `A, B ↦ halfAB`, `C ↦ C`, `D ↦ D` ($\mathcal{T}_0$);
- `a = 1`: `A ↦ C`, `B ↦ D`, `C ↦ C`, `D ↦ D` ($\mathcal{T}_1$);
- `a = 2`: `A ↦ D`, `B ↦ C`, `C ↦ C`, `D ↦ D` ($\mathcal{T}_2$). -/
noncomputable def gadgetTransition : GadgetVertex → Fin 3 → PMF GadgetVertex
  | .A, 0 => halfAB
  | .B, 0 => halfAB
  | .C, 0 => PMF.pure .C
  | .D, 0 => PMF.pure .D
  | .A, 1 => PMF.pure .C
  | .B, 1 => PMF.pure .D
  | .C, 1 => PMF.pure .C
  | .D, 1 => PMF.pure .D
  | .A, 2 => PMF.pure .D
  | .B, 2 => PMF.pure .C
  | .C, 2 => PMF.pure .C
  | .D, 2 => PMF.pure .D

@[simp, grind =] lemma gadgetTransition_A_zero : gadgetTransition .A 0 = halfAB := rfl
@[simp, grind =] lemma gadgetTransition_B_zero : gadgetTransition .B 0 = halfAB := rfl
@[simp, grind =] lemma gadgetTransition_A_one : gadgetTransition .A 1 = PMF.pure .C := rfl
@[simp, grind =] lemma gadgetTransition_B_one : gadgetTransition .B 1 = PMF.pure .D := rfl
@[simp, grind =] lemma gadgetTransition_A_two : gadgetTransition .A 2 = PMF.pure .D := rfl
@[simp, grind =] lemma gadgetTransition_B_two : gadgetTransition .B 2 = PMF.pure .C := rfl

/-- Variant transition kernel $\tilde{\mathcal{T}}$ for `Example 2` where default action `a = 0` is
the exact identity self-loop $\mathcal{T}_0 = I_4$ (`IsSelfLoopDefault`), while `a ∈ {1, 2}`
matches `gadgetTransition`. -/
noncomputable def gadgetTransitionSelfLoop : GadgetVertex → Fin 3 → PMF GadgetVertex
  | s, 0 => PMF.pure s
  | s, 1 => gadgetTransition s 1
  | s, 2 => gadgetTransition s 2

@[simp, grind =]
lemma gadgetTransitionSelfLoop_zero (s : GadgetVertex) :
    gadgetTransitionSelfLoop s 0 = PMF.pure s := rfl

@[simp, grind =]
lemma gadgetTransitionSelfLoop_one (s : GadgetVertex) :
    gadgetTransitionSelfLoop s 1 = gadgetTransition s 1 := rfl

@[simp, grind =]
lemma gadgetTransitionSelfLoop_two (s : GadgetVertex) :
    gadgetTransitionSelfLoop s 2 = gadgetTransition s 2 := rfl

@[simp, grind =]
lemma halfAB_bind_gadgetTransition_zero :
    halfAB.bind (fun s ↦ gadgetTransition s 0) = halfAB := by
  ext s'
  rw [PMF.bind_apply, tsum_fintype, univ_gadgetVertex]
  have hmul : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  cases s' <;> simp [gadgetTransition, hmul]

@[grind =]
lemma halfAB_bind_gadgetTransitionSelfLoop_zero :
    halfAB.bind (fun s ↦ gadgetTransitionSelfLoop s 0) = halfAB := by
  simp [gadgetTransitionSelfLoop, PMF.bind_pure]

@[simp, grind =]
lemma gadgetTransition_C_closed (a : Fin 3) : gadgetTransition .C a = PMF.pure .C := by
  fin_cases a <;> rfl

@[simp, grind =]
lemma gadgetTransition_D_closed (a : Fin 3) : gadgetTransition .D a = PMF.pure .D := by
  fin_cases a <;> rfl

@[simp, grind =]
lemma gadgetTransitionSelfLoop_C_closed (a : Fin 3) :
    gadgetTransitionSelfLoop .C a = PMF.pure .C := by
  fin_cases a <;> rfl

@[simp, grind =]
lemma gadgetTransitionSelfLoop_D_closed (a : Fin 3) :
    gadgetTransitionSelfLoop .D a = PMF.pure .D := by
  fin_cases a <;> rfl

/-- Single-MDP reward function $r(s, a)$ of `Example 1` (`main.tex` lines 267–269):
- `r(A, 0) = 0`, `r(B, 0) = 0`
- `r(A, 1) = R`, `r(B, 1) = -(1 + δ) * R`
- `r(A, 2) = -(1 + δ) * R`, `r(B, 2) = R`
- `r(C, ·) = R`, `r(D, ·) = -(1 + δ) * R`. -/
def gadgetReward (R δ : ℝ) : GadgetVertex → Fin 3 → ℝ
  | .A, 0 => 0
  | .B, 0 => 0
  | .C, 0 => R
  | .D, 0 => -(1 + δ) * R
  | .A, 1 => R
  | .B, 1 => -(1 + δ) * R
  | .C, 1 => R
  | .D, 1 => -(1 + δ) * R
  | .A, 2 => -(1 + δ) * R
  | .B, 2 => R
  | .C, 2 => R
  | .D, 2 => -(1 + δ) * R

@[simp, grind =] lemma gadgetReward_A_zero (R δ : ℝ) : gadgetReward R δ .A 0 = 0 := rfl
@[simp, grind =] lemma gadgetReward_B_zero (R δ : ℝ) : gadgetReward R δ .B 0 = 0 := rfl
@[simp, grind =] lemma gadgetReward_A_one (R δ : ℝ) : gadgetReward R δ .A 1 = R := rfl
@[simp, grind =] lemma gadgetReward_B_one (R δ : ℝ) : gadgetReward R δ .B 1 = -(1 + δ) * R := rfl
@[simp, grind =] lemma gadgetReward_A_two (R δ : ℝ) : gadgetReward R δ .A 2 = -(1 + δ) * R := rfl
@[simp, grind =] lemma gadgetReward_B_two (R δ : ℝ) : gadgetReward R δ .B 2 = R := rfl

lemma gadgetReward_safe_zero (R δ : ℝ) {s : GadgetVertex} (hs : s.IsSafe) :
    gadgetReward R δ s 0 = 0 := by
  cases s <;> simp at hs ⊢

@[simp, grind =]
lemma gadgetReward_C (R δ : ℝ) (a : Fin 3) : gadgetReward R δ .C a = R := by
  fin_cases a <;> rfl

@[simp, grind =]
lemma gadgetReward_D (R δ : ℝ) (a : Fin 3) : gadgetReward R δ .D a = -(1 + δ) * R := by
  fin_cases a <;> rfl

/-- Closed-form optimal state value vector for `gadgetReward R δ` under both `gadgetTransition`
and `gadgetTransitionSelfLoop`: `V*(A) = V*(B) = V*(C) = R / (1 - γ)` and
`V*(D) = -(1 + δ) * R / (1 - γ)`. -/
noncomputable def gadgetOptValue (R δ γ : ℝ) : GadgetVertex → ℝ
  | .A => R / (1 - γ)
  | .B => R / (1 - γ)
  | .C => R / (1 - γ)
  | .D => -((1 + δ) * R) / (1 - γ)

@[simp, grind =] lemma gadgetOptValue_A (R δ γ : ℝ) : gadgetOptValue R δ γ .A = R / (1 - γ) := rfl
@[simp, grind =] lemma gadgetOptValue_B (R δ γ : ℝ) : gadgetOptValue R δ γ .B = R / (1 - γ) := rfl
@[simp, grind =] lemma gadgetOptValue_C (R δ γ : ℝ) : gadgetOptValue R δ γ .C = R / (1 - γ) := rfl
@[simp, grind =]
lemma gadgetOptValue_D (R δ γ : ℝ) : gadgetOptValue R δ γ .D = -((1 + δ) * R) / (1 - γ) := rfl

/-- Optimal greedy deterministic policy on `GadgetVertex`:
action `1` at `A`, action `2` at `B`, and action `0` at `C` and `D`. -/
def gadgetGreedyPolicy : GadgetVertex → Fin 3
  | .A => 1
  | .B => 2
  | .C => 0
  | .D => 0

private lemma gadgetOptValue_bellmanActionVal_le
    {R δ γ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (P : GadgetVertex → Fin 3 → PMF GadgetVertex)
    (hC : ∀ a, P .C a = PMF.pure .C) (hD : ∀ a, P .D a = PMF.pure .D)
    (hP_AB0 : ∀ s : GadgetVertex, s.IsSafe →
      ∑ s' : GadgetVertex, (P s 0 s').toReal * gadgetOptValue R δ γ s' ≤ R / (1 - γ))
    (hP_A1 : P .A 1 = PMF.pure .C) (hP_A2 : P .A 2 = PMF.pure .D)
    (hP_B1 : P .B 1 = PMF.pure .D) (hP_B2 : P .B 2 = PMF.pure .C)
    (s : GadgetVertex) (a : Fin 3) :
    bellmanActionVal P (gadgetReward R δ) γ (gadgetOptValue R δ γ) s a ≤
      gadgetOptValue R δ γ s := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hRdiv : 0 ≤ R / (1 - γ) := div_nonneg hR h1γ.le
  have hneg : -((1 + δ) * R) / (1 - γ) ≤ R / (1 - γ) := by
    rw [div_le_div_iff_of_pos_right h1γ]
    nlinarith
  have hstepC : R + γ * (R / (1 - γ)) = R / (1 - γ) := by
    field_simp
    ring
  have hstepD : -(1 + δ) * R + γ * (-((1 + δ) * R) / (1 - γ)) = -((1 + δ) * R) / (1 - γ) := by
    field_simp
    ring
  have hsumC : (∑ s' : GadgetVertex, (PMF.pure GadgetVertex.C s').toReal *
      gadgetOptValue R δ γ s') = R / (1 - γ) := by
    rw [Finset.sum_eq_single GadgetVertex.C]
    · simp [gadgetOptValue]
    · intro b _ hb; simp [PMF.pure_apply, hb]
    · intro hb; exact absurd (Finset.mem_univ GadgetVertex.C) hb
  have hsumD : (∑ s' : GadgetVertex, (PMF.pure GadgetVertex.D s').toReal *
      gadgetOptValue R δ γ s') = -((1 + δ) * R) / (1 - γ) := by
    rw [Finset.sum_eq_single GadgetVertex.D]
    · simp [gadgetOptValue]
    · intro b _ hb; simp [PMF.pure_apply, hb]
    · intro hb; exact absurd (Finset.mem_univ GadgetVertex.D) hb
  rw [bellmanActionVal_def]
  cases s with
  | A =>
    fin_cases a
    · have h0 := hP_AB0 .A trivial
      have hrew : gadgetReward R δ .A 0 = 0 := rfl
      have hval : gadgetOptValue R δ γ .A = R / (1 - γ) := rfl
      change gadgetReward R δ .A 0 +
        γ * (∑ s' : GadgetVertex, (P .A 0 s').toReal * gadgetOptValue R δ γ s') ≤
        gadgetOptValue R δ γ .A
      rw [hrew, hval]
      nlinarith
    · change gadgetReward R δ .A 1 +
        γ * (∑ s' : GadgetVertex, (P .A 1 s').toReal * gadgetOptValue R δ γ s') ≤
        gadgetOptValue R δ γ .A
      rw [hP_A1, hsumC]
      simp only [gadgetReward, gadgetOptValue]
      linarith
    · change gadgetReward R δ .A 2 +
        γ * (∑ s' : GadgetVertex, (P .A 2 s').toReal * gadgetOptValue R δ γ s') ≤
        gadgetOptValue R δ γ .A
      rw [hP_A2, hsumD]
      simp only [gadgetReward, gadgetOptValue]
      nlinarith
  | B =>
    fin_cases a
    · have h0 := hP_AB0 .B trivial
      have hrew : gadgetReward R δ .B 0 = 0 := rfl
      have hval : gadgetOptValue R δ γ .B = R / (1 - γ) := rfl
      change gadgetReward R δ .B 0 +
        γ * (∑ s' : GadgetVertex, (P .B 0 s').toReal * gadgetOptValue R δ γ s') ≤
        gadgetOptValue R δ γ .B
      rw [hrew, hval]
      nlinarith
    · change gadgetReward R δ .B 1 +
        γ * (∑ s' : GadgetVertex, (P .B 1 s').toReal * gadgetOptValue R δ γ s') ≤
        gadgetOptValue R δ γ .B
      rw [hP_B1, hsumD]
      simp only [gadgetReward, gadgetOptValue]
      nlinarith
    · change gadgetReward R δ .B 2 +
        γ * (∑ s' : GadgetVertex, (P .B 2 s').toReal * gadgetOptValue R δ γ s') ≤
        gadgetOptValue R δ γ .B
      rw [hP_B2, hsumC]
      simp only [gadgetReward, gadgetOptValue]
      linarith
  | C =>
    rw [gadgetReward_C, hC a, hsumC]
    simp only [gadgetOptValue, hstepC, le_rfl]
  | D =>
    rw [gadgetReward_D, hD a, hsumD]
    simp only [gadgetOptValue, hstepD, le_rfl]

/-- Exact closed-form optimal Bellman value vector for `gadgetTransition`. -/
theorem optValue_gadgetTransition {R δ γ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ProbabilityTheory.optValue gadgetTransition (gadgetReward R δ) hγ₀ hγ₁ =
      gadgetOptValue R δ γ := by
  refine (optValue_unique gadgetTransition (gadgetReward R δ) hγ₀ hγ₁ ?_).symm
  refine le_antisymm ?_ (fun s ↦ ?_)
  · rw [optBellmanOp_le_iff]
    intro u a
    refine gadgetOptValue_bellmanActionVal_le hR hδ hγ₀ hγ₁ gadgetTransition
      gadgetTransition_C_closed gadgetTransition_D_closed ?_ rfl rfl rfl rfl u a
    intro s₀ hs₀
    have hP0 : gadgetTransition s₀ 0 = halfAB := by
      cases s₀ <;> simp at hs₀ ⊢
    rw [hP0, univ_gadgetVertex]
    simp [gadgetOptValue]
    ring_nf
    exact le_rfl
  · refine le_trans ?_ (bellmanActionVal_le_optBellmanOp _ _ _ _ s (gadgetGreedyPolicy s))
    rw [bellmanActionVal_def]
    have h1γ : (1 - γ : ℝ) ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
    cases s with
    | A =>
      simp only [gadgetGreedyPolicy, gadgetTransition, gadgetReward, gadgetOptValue]
      rw [Finset.sum_eq_single GadgetVertex.C]
      · simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul]
        field_simp; linarith
      · intro b _ hb; simp [PMF.pure_apply, hb]
      · intro hb; exact absurd (Finset.mem_univ GadgetVertex.C) hb
    | B =>
      simp only [gadgetGreedyPolicy, gadgetTransition, gadgetReward, gadgetOptValue]
      rw [Finset.sum_eq_single GadgetVertex.C]
      · simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul]
        field_simp; linarith
      · intro b _ hb; simp [PMF.pure_apply, hb]
      · intro hb; exact absurd (Finset.mem_univ GadgetVertex.C) hb
    | C =>
      simp only [gadgetGreedyPolicy, gadgetTransition, gadgetReward, gadgetOptValue]
      rw [Finset.sum_eq_single GadgetVertex.C]
      · simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul]
        field_simp; linarith
      · intro b _ hb; simp [PMF.pure_apply, hb]
      · intro hb; exact absurd (Finset.mem_univ GadgetVertex.C) hb
    | D =>
      simp only [gadgetGreedyPolicy, gadgetTransition, gadgetReward, gadgetOptValue]
      rw [Finset.sum_eq_single GadgetVertex.D]
      · simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul]
        field_simp; linarith
      · intro b _ hb; simp [PMF.pure_apply, hb]
      · intro hb; exact absurd (Finset.mem_univ GadgetVertex.D) hb

/-- Exact closed-form optimal Bellman value vector for `gadgetTransitionSelfLoop`. -/
theorem optValue_gadgetTransitionSelfLoop {R δ γ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ProbabilityTheory.optValue gadgetTransitionSelfLoop (gadgetReward R δ) hγ₀ hγ₁ =
      gadgetOptValue R δ γ := by
  refine (optValue_unique gadgetTransitionSelfLoop (gadgetReward R δ) hγ₀ hγ₁ ?_).symm
  refine le_antisymm ?_ (fun s ↦ ?_)
  · rw [optBellmanOp_le_iff]
    intro u a
    refine gadgetOptValue_bellmanActionVal_le hR hδ hγ₀ hγ₁ gadgetTransitionSelfLoop
      gadgetTransitionSelfLoop_C_closed gadgetTransitionSelfLoop_D_closed ?_
      rfl rfl rfl rfl u a
    intro s₀ hs₀
    simp only [gadgetTransitionSelfLoop]
    rw [Finset.sum_eq_single s₀]
    · cases s₀ <;> simp at hs₀ ⊢
    · intro b _ hb; simp [PMF.pure_apply, hb]
    · intro hb; exact absurd (Finset.mem_univ s₀) hb
  · refine le_trans ?_ (bellmanActionVal_le_optBellmanOp _ _ _ _ s (gadgetGreedyPolicy s))
    rw [bellmanActionVal_def]
    have h1γ : (1 - γ : ℝ) ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
    cases s with
    | A =>
      simp only [gadgetGreedyPolicy, gadgetTransitionSelfLoop, gadgetTransition,
        gadgetReward, gadgetOptValue]
      rw [Finset.sum_eq_single GadgetVertex.C]
      · simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul]
        field_simp; linarith
      · intro b _ hb; simp [PMF.pure_apply, hb]
      · intro hb; exact absurd (Finset.mem_univ GadgetVertex.C) hb
    | B =>
      simp only [gadgetGreedyPolicy, gadgetTransitionSelfLoop, gadgetTransition,
        gadgetReward, gadgetOptValue]
      rw [Finset.sum_eq_single GadgetVertex.C]
      · simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul]
        field_simp; linarith
      · intro b _ hb; simp [PMF.pure_apply, hb]
      · intro hb; exact absurd (Finset.mem_univ GadgetVertex.C) hb
    | C =>
      simp only [gadgetGreedyPolicy, gadgetTransitionSelfLoop, gadgetReward, gadgetOptValue]
      rw [Finset.sum_eq_single GadgetVertex.C]
      · simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul]
        field_simp; linarith
      · intro b _ hb; simp [PMF.pure_apply, hb]
      · intro hb; exact absurd (Finset.mem_univ GadgetVertex.C) hb
    | D =>
      simp only [gadgetGreedyPolicy, gadgetTransitionSelfLoop, gadgetReward, gadgetOptValue]
      rw [Finset.sum_eq_single GadgetVertex.D]
      · simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul]
        field_simp; linarith
      · intro b _ hb; simp [PMF.pure_apply, hb]
      · intro hb; exact absurd (Finset.mem_univ GadgetVertex.D) hb

/-- Gambling symmetry hypotheses on `GadgetVertex` for
`evalPolicyReturn_le_of_unobserved_with_slack`, `unobserved_safe_always_of_policyReturn_eq`,
and `evalPolicyReturn_le_of_unobserved_pi`. -/
lemma gadget_gamble_hyps (R δ : ℝ) :
    ∀ a₁ : Fin 3, a₁ ≠ 0 →
      ∃ goodSet badSet : Finset GadgetVertex,
        Disjoint goodSet badSet ∧
        (∀ s₁ ∈ halfAB.support, s₁ ∈ goodSet ∨ s₁ ∈ badSet) ∧
        (∑ s₁ ∈ goodSet, (halfAB s₁).toReal = 1 / 2) ∧
        (∑ s₁ ∈ badSet, (halfAB s₁).toReal = 1 / 2) ∧
        (∀ s₁ ∈ goodSet, (∀ s₁' ∈ (gadgetTransition s₁ a₁).support, s₁' = GadgetVertex.C) ∧
          gadgetReward R δ s₁ a₁ ≤ R) ∧
        (∀ s₁ ∈ badSet, (∀ s₁' ∈ (gadgetTransition s₁ a₁).support, s₁' = GadgetVertex.D) ∧
          gadgetReward R δ s₁ a₁ ≤ -(1 + δ) * R) := by
  intro a₁ ha₁
  fin_cases a₁
  · exact absurd rfl ha₁
  · refine ⟨{GadgetVertex.A}, {GadgetVertex.B}, by decide,
      fun s hs ↦ by cases s <;> simp at hs ⊢, by simp, by simp, ?_, ?_⟩
    · intro s hs
      obtain rfl : s = GadgetVertex.A := Finset.mem_singleton.mp hs
      refine ⟨fun s' hs' ↦ by simpa [gadgetTransition] using hs', by simp [gadgetReward]⟩
    · intro s hs
      obtain rfl : s = GadgetVertex.B := Finset.mem_singleton.mp hs
      refine ⟨fun s' hs' ↦ by simpa [gadgetTransition] using hs', by simp [gadgetReward]⟩
  · refine ⟨{GadgetVertex.B}, {GadgetVertex.A}, by decide,
      fun s hs ↦ by cases s <;> simp at hs ⊢, by simp, by simp, ?_, ?_⟩
    · intro s hs
      obtain rfl : s = GadgetVertex.B := Finset.mem_singleton.mp hs
      refine ⟨fun s' hs' ↦ by simpa [gadgetTransition] using hs', by simp [gadgetReward]⟩
    · intro s hs
      obtain rfl : s = GadgetVertex.A := Finset.mem_singleton.mp hs
      refine ⟨fun s' hs' ↦ by simpa [gadgetTransition] using hs', by simp [gadgetReward]⟩

end Papers.arxiv_2407_07310
