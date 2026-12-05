module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Lhomme, Nicolas Catusse, Nadia
   Brauner, "Computational bounds on randomized algorithms for online bin stretching",
   arXiv:2405.19071 (v1), https://arxiv.org/abs/2405.19071. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
public import Papers.arxiv_2405_19071.Framework
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequence-Form Linear Programming for Online Randomized Algorithms

This module formalizes under standard Lean axioms the sequence-form game-theoretic and
linear-programming method of Lhomme, Catusse, and Brauner (`arXiv:2405.19071v1`) for computing
exact equilibria on finite request-answer games and sound lower bounds on randomized online
algorithms, together with the analysis of the Skiing vs. Hot Chocolate game.

## Main declarations

* `Papers.arxiv_2405_19071.IsSequenceFlow`, `Papers.arxiv_2405_19071.IsAdversaryDist`,
  `Papers.arxiv_2405_19071.seqExpectedPayoff`, `Papers.arxiv_2405_19071.advBestResponseVal`,
  `Papers.arxiv_2405_19071.exists_pure_bestResponse`,
  `Papers.arxiv_2405_19071.sSup_seqExpectedPayoff_eq_advBestResponseVal`,
  `Papers.arxiv_2405_19071.sSup_seqExpectedPayoff_eq_sInf_scalarDual`:
  sequence-form flow polyhedron, adversary simplex, bilinear expected payoff, pure-strategy best
  response `Pi.single j 1`, and scalar LP dualization `min {u | ∀ j, (Cᵀ *ᵥ x) j ≤ u}`.
* `Papers.arxiv_2405_19071.IsSeqLPPrimalFeasible`,
  `Papers.arxiv_2405_19071.IsSeqLPPrimalOptimal`,
  `Papers.arxiv_2405_19071.IsSeqLPDualFeasible`,
  `Papers.arxiv_2405_19071.IsSeqLPDualOptimal`,
  `Papers.arxiv_2405_19071.isSeqLPPrimalOptimal_iff_minimax`,
  `Papers.arxiv_2405_19071.seqLP_weak_duality`,
  `Papers.arxiv_2405_19071.seqLP_strong_duality_of_feasible`,
  `Papers.arxiv_2405_19071.seqLP_strong_duality_of_bddBelow`,
  `Papers.arxiv_2405_19071.seqGame_minimax_eq_maximin_real_of_eq`,
  `Papers.arxiv_2405_19071.seqGame_minimax_eq_maximin_of_flow_bounded`:
  sequence-form primal and dual LPs, minimax-to-LP equivalence, weak and strong LP duality,
  Nash saddle-point equilibrium, and minimax-equals-maximin theorems.
* `Papers.arxiv_2405_19071.SeqVar`, `Papers.arxiv_2405_19071.seqFlowMatrix`,
  `Papers.arxiv_2405_19071.seqFlowRhs`, `Papers.arxiv_2405_19071.seqPayoffMatrix`,
  `Papers.arxiv_2405_19071.BehavioralOnlineAlg.toSeqFlow`,
  `Papers.arxiv_2405_19071.algOfSeqFlow`,
  `Papers.arxiv_2405_19071.RequestAnswerGame.randGameValue_restrict_eq_seqLP`,
  `Papers.arxiv_2405_19071.RequestAnswerGame.seqLP_le_randGameValue`:
  realization-plan bijection between `BehavioralOnlineAlg` and non-negative sequence flows on
  finite subsets, game-value equivalence on `G.restrict S`, and sound lower bounds on
  `G.randGameValue`.
* `Papers.arxiv_2405_19071.skiingDetPayoff`, `Papers.arxiv_2405_19071.skiingDetMinimax_eq_two`,
  `Papers.arxiv_2405_19071.skiingFlowMatrix`, `Papers.arxiv_2405_19071.skiingPayoffMatrix`,
  `Papers.arxiv_2405_19071.skiingOptimalFlow`, `Papers.arxiv_2405_19071.skiingOptimalAdv`,
  `Papers.arxiv_2405_19071.skiingOptimalDualPotential`,
  `Papers.arxiv_2405_19071.skiing_isSeqLPPrimalOptimal`,
  `Papers.arxiv_2405_19071.skiing_minimax_eq_neg_twelve_div_twenty_five`:
  Skiing vs. Hot Chocolate deterministic minimax value `2` and optimal randomized LP value
  `-12 / 25` (`= -0.48`, with `x_7 = 0` and `x_9 = 0`).

## Source correspondence

* Section 3 (`source_2.tex`, lines 238–246, 391–407, 584–588, 606–633, 641): sequence-form LP
  formulation, realization-plan flow constraints, adversary deterministic best response and scalar
  dualization, strong LP duality, and finite-subset lower bounds on `RequestAnswerGame`.
* Section 3, Examples 3.1–3.4 and Figures 3–4 (`source_2.tex`, lines 250–389, 409–582, 589–605,
  634–638): Skiing vs. Hot Chocolate deterministic game tree (`v = 2`) and randomized sequence-form
  LP (`u = -12 / 25 = -0.48`, with `x_7 = 0` and `x_9 = 0`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_19071

open MeasureTheory
open scoped Matrix

/-! ### Sequence-Form Zero-Sum Games, Best Responses, and LP Duality -/

section SequenceFormLP
variable {ιM ιN ιK : Type*}

/-- Algorithm sequence-form flow polyhedron `{x | E *ᵥ x = e ∧ 0 ≤ x}`. -/
def IsSequenceFlow [Fintype ιN] (E : Matrix ιM ιN ℝ) (e : ιM → ℝ) (x : ιN → ℝ) : Prop :=
  E *ᵥ x = e ∧ 0 ≤ x
theorem isSequenceFlow_def [Fintype ιN] (E : Matrix ιM ιN ℝ) (e : ιM → ℝ) (x : ιN → ℝ) :
    IsSequenceFlow E e x = (E *ᵥ x = e ∧ 0 ≤ x) := rfl
@[simp, grind =] theorem isSequenceFlow_iff [Fintype ιN] {E : Matrix ιM ιN ℝ} {e : ιM → ℝ}
    {x : ιN → ℝ} : IsSequenceFlow E e x ↔ E *ᵥ x = e ∧ 0 ≤ x := Iff.rfl
theorem IsSequenceFlow.mulVec_eq [Fintype ιN] {E : Matrix ιM ιN ℝ} {e : ιM → ℝ} {x : ιN → ℝ}
    (hx : IsSequenceFlow E e x) : E *ᵥ x = e := hx.1
theorem IsSequenceFlow.nonneg [Fintype ιN] {E : Matrix ιM ιN ℝ} {e : ιM → ℝ} {x : ιN → ℝ}
    (hx : IsSequenceFlow E e x) (i : ιN) : 0 ≤ x i := hx.2 i

/-- Adversary mixed-strategy probability simplex `{y | ∑ j, y j = 1 ∧ 0 ≤ y}`. -/
def IsAdversaryDist [Fintype ιK] (y : ιK → ℝ) : Prop := (∑ j, y j = 1) ∧ 0 ≤ y
theorem isAdversaryDist_def [Fintype ιK] (y : ιK → ℝ) :
    IsAdversaryDist y = ((∑ j, y j = 1) ∧ 0 ≤ y) := rfl
@[simp, grind =] theorem isAdversaryDist_iff [Fintype ιK] {y : ιK → ℝ} :
    IsAdversaryDist y ↔ (∑ j, y j = 1) ∧ 0 ≤ y := Iff.rfl
theorem IsAdversaryDist.sum_eq_one [Fintype ιK] {y : ιK → ℝ} (hy : IsAdversaryDist y) :
    ∑ j, y j = 1 := hy.1
theorem IsAdversaryDist.nonneg [Fintype ιK] {y : ιK → ℝ} (hy : IsAdversaryDist y) (j : ιK) :
    0 ≤ y j := hy.2 j

/-- Every deterministic pure adversary choice `Pi.single j 1` lies in the adversary simplex. -/
theorem isAdversaryDist_single [Fintype ιK] [DecidableEq ιK] (j : ιK) :
    IsAdversaryDist (Pi.single j (1 : ℝ)) :=
  ⟨by simp, fun j' ↦ by by_cases h : j' = j <;> simp [h]⟩

/-- Bilinear sequence-form expected payoff `x ⬝ᵥ (C *ᵥ y)`. -/
def seqExpectedPayoff [Fintype ιN] [Fintype ιK]
    (C : Matrix ιN ιK ℝ) (x : ιN → ℝ) (y : ιK → ℝ) : ℝ := dotProduct x (C *ᵥ y)
theorem seqExpectedPayoff_def [Fintype ιN] [Fintype ιK] (C : Matrix ιN ιK ℝ) (x : ιN → ℝ)
    (y : ιK → ℝ) : seqExpectedPayoff C x y = dotProduct x (C *ᵥ y) := rfl
@[simp, grind =] theorem seqExpectedPayoff_apply [Fintype ιN] [Fintype ιK] (C : Matrix ιN ιK ℝ)
    (x : ιN → ℝ) (y : ιK → ℝ) : seqExpectedPayoff C x y = x ⬝ᵥ (C *ᵥ y) := rfl

/-- Transpose identity rewriting `seqExpectedPayoff C x y` as `(Cᵀ *ᵥ x) ⬝ᵥ y`. -/
theorem seqExpectedPayoff_eq_transpose_mulVec_dotProduct [Fintype ιN] [Fintype ιK]
    (C : Matrix ιN ιK ℝ) (x : ιN → ℝ) (y : ιK → ℝ) :
    seqExpectedPayoff C x y = (Cᵀ *ᵥ x) ⬝ᵥ y := by
  rw [seqExpectedPayoff_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- Against a pure adversary strategy `Pi.single j 1`, `seqExpectedPayoff` equals `(Cᵀ *ᵥ x) j`. -/
@[grind =] theorem seqExpectedPayoff_single [Fintype ιN] [Fintype ιK] [DecidableEq ιK]
    (C : Matrix ιN ιK ℝ) (x : ιN → ℝ) (j : ιK) :
    seqExpectedPayoff C x (Pi.single j (1 : ℝ)) = (Cᵀ *ᵥ x) j := by
  rw [seqExpectedPayoff_eq_transpose_mulVec_dotProduct]; simp

private theorem seqExpectedPayoff_le_of_forall_le [Fintype ιN] [Fintype ιK]
    {C : Matrix ιN ιK ℝ} {x : ιN → ℝ} {y : ιK → ℝ} {u : ℝ}
    (hy : IsAdversaryDist y) (hu : ∀ j : ιK, (Cᵀ *ᵥ x) j ≤ u) : seqExpectedPayoff C x y ≤ u := by
  rw [seqExpectedPayoff_eq_transpose_mulVec_dotProduct, dotProduct]
  calc ∑ j : ιK, (Cᵀ *ᵥ x) j * y j ≤ ∑ j : ιK, u * y j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hu j) (hy.nonneg j)
    _ = u * ∑ j : ιK, y j := (Finset.mul_sum _ _ _).symm
    _ = u := by rw [hy.sum_eq_one, mul_one]

/-- Worst-case pure adversary payoff `max_j (Cᵀ *ᵥ x)_j` for a given algorithm flow `x`. -/
noncomputable def advBestResponseVal [Fintype ιN] [Fintype ιK] [Nonempty ιK]
    (C : Matrix ιN ιK ℝ) (x : ιN → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (Cᵀ *ᵥ x) j)
theorem advBestResponseVal_def [Fintype ιN] [Fintype ιK] [Nonempty ιK] (C : Matrix ιN ιK ℝ)
    (x : ιN → ℝ) :
    advBestResponseVal C x = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (Cᵀ *ᵥ x) j) := rfl
theorem le_advBestResponseVal [Fintype ιN] [Fintype ιK] [Nonempty ιK]
    (C : Matrix ιN ιK ℝ) (x : ιN → ℝ) (j : ιK) : (Cᵀ *ᵥ x) j ≤ advBestResponseVal C x :=
  Finset.le_sup' (fun j' ↦ (Cᵀ *ᵥ x) j') (Finset.mem_univ j)
@[simp, grind =] theorem advBestResponseVal_le_iff [Fintype ιN] [Fintype ιK] [Nonempty ιK]
    {C : Matrix ιN ιK ℝ} {x : ιN → ℝ} {u : ℝ} :
    advBestResponseVal C x ≤ u ↔ ∀ j : ιK, (Cᵀ *ᵥ x) j ≤ u := by
  rw [advBestResponseVal_def, Finset.sup'_le_iff]; simp

/-- No mixed adversary distribution exceeds the pure-strategy maximum `advBestResponseVal C x`. -/
theorem seqExpectedPayoff_le_advBestResponseVal [Fintype ιN] [Fintype ιK] [Nonempty ιK]
    (C : Matrix ιN ιK ℝ) (x : ιN → ℝ) {y : ιK → ℝ} (hy : IsAdversaryDist y) :
    seqExpectedPayoff C x y ≤ advBestResponseVal C x :=
  seqExpectedPayoff_le_of_forall_le hy (le_advBestResponseVal C x)

/-- Attainment of the adversary's best response at a deterministic pure choice `Pi.single j 1`. -/
theorem exists_pure_bestResponse [Fintype ιN] [Fintype ιK] [Nonempty ιK] [DecidableEq ιK]
    (C : Matrix ιN ιK ℝ) (x : ιN → ℝ) :
    ∃ j : ιK, IsAdversaryDist (Pi.single j (1 : ℝ)) ∧
      seqExpectedPayoff C x (Pi.single j (1 : ℝ)) = advBestResponseVal C x ∧
      ∀ y : ιK → ℝ, IsAdversaryDist y →
        seqExpectedPayoff C x y ≤ seqExpectedPayoff C x (Pi.single j (1 : ℝ)) := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j' : ιK ↦ (Cᵀ *ᵥ x) j')
  refine ⟨j, isAdversaryDist_single j, by rw [seqExpectedPayoff_single, advBestResponseVal_def, hj],
    fun y hy ↦ ?_⟩
  rw [seqExpectedPayoff_single, ← hj, ← advBestResponseVal_def]
  exact seqExpectedPayoff_le_advBestResponseVal C x hy

/-- `advBestResponseVal C x` is the greatest element of `{seqExpectedPayoff C x y | y ∈ Δ}`. -/
theorem isGreatest_seqExpectedPayoff_adversaryDist [Fintype ιN] [Fintype ιK] [Nonempty ιK]
    (C : Matrix ιN ιK ℝ) (x : ιN → ℝ) :
    IsGreatest ((seqExpectedPayoff C x) '' {y : ιK → ℝ | IsAdversaryDist y})
      (advBestResponseVal C x) := by
  classical
  obtain ⟨j, hjDist, hjEq, _⟩ := exists_pure_bestResponse C x
  exact ⟨⟨Pi.single j 1, hjDist, hjEq⟩, by
    rintro _ ⟨y, hy, rfl⟩; exact seqExpectedPayoff_le_advBestResponseVal C x hy⟩

/-- Supremum characterization of the adversary's best response over the simplex. -/
theorem sSup_seqExpectedPayoff_eq_advBestResponseVal [Fintype ιN] [Fintype ιK] [Nonempty ιK]
    (C : Matrix ιN ιK ℝ) (x : ιN → ℝ) :
    sSup ((seqExpectedPayoff C x) '' {y : ιK → ℝ | IsAdversaryDist y}) = advBestResponseVal C x :=
  (isGreatest_seqExpectedPayoff_adversaryDist C x).csSup_eq

/-- `advBestResponseVal C x` is the least element of `{u : ℝ | ∀ j, (Cᵀ *ᵥ x) j ≤ u}`. -/
theorem isLeast_scalarDual_advBestResponseVal [Fintype ιN] [Fintype ιK] [Nonempty ιK]
    (C : Matrix ιN ιK ℝ) (x : ιN → ℝ) :
    IsLeast {u : ℝ | ∀ j : ιK, (Cᵀ *ᵥ x) j ≤ u} (advBestResponseVal C x) :=
  ⟨le_advBestResponseVal C x, fun _ hu ↦ advBestResponseVal_le_iff.mpr hu⟩

/-- Infimum characterization of the scalar dual problem `min {u : ℝ | ∀ j, (Cᵀ *ᵥ x) j ≤ u}`. -/
theorem sInf_scalarDual_eq_advBestResponseVal [Fintype ιN] [Fintype ιK] [Nonempty ιK]
    (C : Matrix ιN ιK ℝ) (x : ιN → ℝ) :
    sInf {u : ℝ | ∀ j : ιK, (Cᵀ *ᵥ x) j ≤ u} = advBestResponseVal C x :=
  (isLeast_scalarDual_advBestResponseVal C x).csInf_eq

/-- Strong duality between the adversary's simplex maximization and its scalar LP dualization. -/
theorem sSup_seqExpectedPayoff_eq_sInf_scalarDual [Fintype ιN] [Fintype ιK] [Nonempty ιK]
    (C : Matrix ιN ιK ℝ) (x : ιN → ℝ) :
    sSup ((seqExpectedPayoff C x) '' {y : ιK → ℝ | IsAdversaryDist y}) =
      sInf {u : ℝ | ∀ j : ιK, (Cᵀ *ᵥ x) j ≤ u} := by
  rw [sSup_seqExpectedPayoff_eq_advBestResponseVal, sInf_scalarDual_eq_advBestResponseVal]

/-- Primal feasibility for the sequence-form LP: `E *ᵥ x = e`, `∀ j, (Cᵀ *ᵥ x) j ≤ u`, `0 ≤ x`. -/
def IsSeqLPPrimalFeasible [Fintype ιN]
    (E : Matrix ιM ιN ℝ) (e : ιM → ℝ) (C : Matrix ιN ιK ℝ) (u : ℝ) (x : ιN → ℝ) : Prop :=
  E *ᵥ x = e ∧ (∀ j : ιK, (Cᵀ *ᵥ x) j ≤ u) ∧ 0 ≤ x
theorem isSeqLPPrimalFeasible_def [Fintype ιN]
    (E : Matrix ιM ιN ℝ) (e : ιM → ℝ) (C : Matrix ιN ιK ℝ) (u : ℝ) (x : ιN → ℝ) :
    IsSeqLPPrimalFeasible E e C u x = (E *ᵥ x = e ∧ (∀ j : ιK, (Cᵀ *ᵥ x) j ≤ u) ∧ 0 ≤ x) := rfl
@[simp, grind =] theorem isSeqLPPrimalFeasible_iff [Fintype ιN]
    {E : Matrix ιM ιN ℝ} {e : ιM → ℝ} {C : Matrix ιN ιK ℝ} {u : ℝ} {x : ιN → ℝ} :
    IsSeqLPPrimalFeasible E e C u x ↔ E *ᵥ x = e ∧ (∀ j : ιK, (Cᵀ *ᵥ x) j ≤ u) ∧ 0 ≤ x := Iff.rfl
theorem IsSeqLPPrimalFeasible.isSequenceFlow [Fintype ιN]
    {E : Matrix ιM ιN ℝ} {e : ιM → ℝ} {C : Matrix ιN ιK ℝ} {u : ℝ} {x : ιN → ℝ}
    (h : IsSeqLPPrimalFeasible E e C u x) : IsSequenceFlow E e x := ⟨h.1, h.2.2⟩
theorem IsSeqLPPrimalFeasible.le_bound [Fintype ιN]
    {E : Matrix ιM ιN ℝ} {e : ιM → ℝ} {C : Matrix ιN ιK ℝ} {u : ℝ} {x : ιN → ℝ}
    (h : IsSeqLPPrimalFeasible E e C u x) (j : ιK) : (Cᵀ *ᵥ x) j ≤ u := h.2.1 j
theorem IsSequenceFlow.isSeqLPPrimalFeasible_advBestResponseVal
    [Fintype ιN] [Fintype ιK] [Nonempty ιK]
    {E : Matrix ιM ιN ℝ} {e : ιM → ℝ} (C : Matrix ιN ιK ℝ) {x : ιN → ℝ}
    (hx : IsSequenceFlow E e x) : IsSeqLPPrimalFeasible E e C (advBestResponseVal C x) x :=
  ⟨hx.1, le_advBestResponseVal C x, hx.2⟩

/-- Primal optimality for the sequence-form LP: `(u, x)` is primal feasible and minimizes `u`. -/
def IsSeqLPPrimalOptimal [Fintype ιN]
    (E : Matrix ιM ιN ℝ) (e : ιM → ℝ) (C : Matrix ιN ιK ℝ) (u : ℝ) (x : ιN → ℝ) : Prop :=
  IsSeqLPPrimalFeasible E e C u x ∧
    ∀ (u' : ℝ) (x' : ιN → ℝ), IsSeqLPPrimalFeasible E e C u' x' → u ≤ u'
theorem isSeqLPPrimalOptimal_def [Fintype ιN]
    (E : Matrix ιM ιN ℝ) (e : ιM → ℝ) (C : Matrix ιN ιK ℝ) (u : ℝ) (x : ιN → ℝ) :
    IsSeqLPPrimalOptimal E e C u x = (IsSeqLPPrimalFeasible E e C u x ∧
      ∀ (u' : ℝ) (x' : ιN → ℝ), IsSeqLPPrimalFeasible E e C u' x' → u ≤ u') := rfl
@[simp, grind =] theorem isSeqLPPrimalOptimal_iff [Fintype ιN]
    {E : Matrix ιM ιN ℝ} {e : ιM → ℝ} {C : Matrix ιN ιK ℝ} {u : ℝ} {x : ιN → ℝ} :
    IsSeqLPPrimalOptimal E e C u x ↔ IsSeqLPPrimalFeasible E e C u x ∧
      ∀ (u' : ℝ) (x' : ιN → ℝ), IsSeqLPPrimalFeasible E e C u' x' → u ≤ u' := Iff.rfl

/-- Dual feasibility for the sequence-form LP: `IsAdversaryDist y ∧ Eᵀ *ᵥ v ≤ C *ᵥ y`. -/
def IsSeqLPDualFeasible [Fintype ιM] [Fintype ιK]
    (E : Matrix ιM ιN ℝ) (C : Matrix ιN ιK ℝ) (y : ιK → ℝ) (v : ιM → ℝ) : Prop :=
  IsAdversaryDist y ∧ Eᵀ *ᵥ v ≤ C *ᵥ y
theorem isSeqLPDualFeasible_def [Fintype ιM] [Fintype ιK]
    (E : Matrix ιM ιN ℝ) (C : Matrix ιN ιK ℝ) (y : ιK → ℝ) (v : ιM → ℝ) :
    IsSeqLPDualFeasible E C y v = (IsAdversaryDist y ∧ Eᵀ *ᵥ v ≤ C *ᵥ y) := rfl
@[simp, grind =] theorem isSeqLPDualFeasible_iff [Fintype ιM] [Fintype ιK]
    {E : Matrix ιM ιN ℝ} {C : Matrix ιN ιK ℝ} {y : ιK → ℝ} {v : ιM → ℝ} :
    IsSeqLPDualFeasible E C y v ↔ IsAdversaryDist y ∧ Eᵀ *ᵥ v ≤ C *ᵥ y := Iff.rfl

/-- Dual optimality for the sequence-form LP: `(y, v)` is dual feasible and maximizes `e ⬝ᵥ v`. -/
def IsSeqLPDualOptimal [Fintype ιM] [Fintype ιK]
    (E : Matrix ιM ιN ℝ) (e : ιM → ℝ) (C : Matrix ιN ιK ℝ) (y : ιK → ℝ) (v : ιM → ℝ) : Prop :=
  IsSeqLPDualFeasible E C y v ∧
    ∀ (y' : ιK → ℝ) (v' : ιM → ℝ), IsSeqLPDualFeasible E C y' v' → e ⬝ᵥ v' ≤ e ⬝ᵥ v
theorem isSeqLPDualOptimal_def [Fintype ιM] [Fintype ιK]
    (E : Matrix ιM ιN ℝ) (e : ιM → ℝ) (C : Matrix ιN ιK ℝ) (y : ιK → ℝ) (v : ιM → ℝ) :
    IsSeqLPDualOptimal E e C y v = (IsSeqLPDualFeasible E C y v ∧
      ∀ (y' : ιK → ℝ) (v' : ιM → ℝ), IsSeqLPDualFeasible E C y' v' → e ⬝ᵥ v' ≤ e ⬝ᵥ v) := rfl
@[simp, grind =] theorem isSeqLPDualOptimal_iff [Fintype ιM] [Fintype ιK]
    {E : Matrix ιM ιN ℝ} {e : ιM → ℝ} {C : Matrix ιN ιK ℝ} {y : ιK → ℝ} {v : ιM → ℝ} :
    IsSeqLPDualOptimal E e C y v ↔ IsSeqLPDualFeasible E C y v ∧
      ∀ (y' : ιK → ℝ) (v' : ιM → ℝ), IsSeqLPDualFeasible E C y' v' → e ⬝ᵥ v' ≤ e ⬝ᵥ v := Iff.rfl

/-- Minimax-to-LP reduction: `(u, x)` is primal optimal for the sequence-form LP if and only if `x`
is a feasible sequence flow minimizing `sup_{y ∈ Δ} xᵀ C y` with worst-case value `u`. -/
theorem isSeqLPPrimalOptimal_iff_minimax [Fintype ιN] [Fintype ιK] [Nonempty ιK]
    {E : Matrix ιM ιN ℝ} {e : ιM → ℝ} {C : Matrix ιN ιK ℝ} {u : ℝ} {x : ιN → ℝ} :
    IsSeqLPPrimalOptimal E e C u x ↔
      IsSequenceFlow E e x ∧
        u = sSup ((seqExpectedPayoff C x) '' {y : ιK → ℝ | IsAdversaryDist y}) ∧
        ∀ x' : ιN → ℝ, IsSequenceFlow E e x' →
          sSup ((seqExpectedPayoff C x) '' {y : ιK → ℝ | IsAdversaryDist y}) ≤
            sSup ((seqExpectedPayoff C x') '' {y : ιK → ℝ | IsAdversaryDist y}) := by
  simp only [sSup_seqExpectedPayoff_eq_advBestResponseVal]; constructor
  · rintro ⟨hfeas, hopt⟩
    have hx : IsSequenceFlow E e x := hfeas.isSequenceFlow
    have hu_eq : u = advBestResponseVal C x := le_antisymm
      (hopt (advBestResponseVal C x) x (hx.isSeqLPPrimalFeasible_advBestResponseVal C))
      (advBestResponseVal_le_iff.mpr hfeas.le_bound)
    refine ⟨hx, hu_eq, fun x' hx' ↦ ?_⟩; rw [← hu_eq]
    exact hopt (advBestResponseVal C x') x' (hx'.isSeqLPPrimalFeasible_advBestResponseVal C)
  · rintro ⟨hx, rfl, hmin⟩
    exact ⟨hx.isSeqLPPrimalFeasible_advBestResponseVal C, fun u' x' hfeas' ↦
      (hmin x' hfeas'.isSequenceFlow).trans (advBestResponseVal_le_iff.mpr hfeas'.le_bound)⟩

/-- Dual inequality `e ⬝ᵥ v ≤ seqExpectedPayoff C x y` for any feasible flow `x` and `(y, v)`
satisfying `Eᵀ *ᵥ v ≤ C *ᵥ y`. -/
theorem dotProduct_le_seqExpectedPayoff_of_le [Fintype ιM] [Fintype ιN] [Fintype ιK]
    {E : Matrix ιM ιN ℝ} {e : ιM → ℝ} {C : Matrix ιN ιK ℝ}
    {x : ιN → ℝ} {y : ιK → ℝ} {v : ιM → ℝ}
    (hx : IsSequenceFlow E e x) (hv : Eᵀ *ᵥ v ≤ C *ᵥ y) : e ⬝ᵥ v ≤ seqExpectedPayoff C x y := by
  have hle := LinearProgramming.weak_duality (A := E) (b := e) (c := C *ᵥ y) hx hv
  rwa [dotProduct_comm (C *ᵥ y) x] at hle

/-- **Sequence-form weak LP duality**: for any primal feasible `(u, x)` and dual feasible `(y, v)`,
`e ⬝ᵥ v ≤ u`. -/
theorem seqLP_weak_duality [Fintype ιM] [Fintype ιN] [Fintype ιK]
    {E : Matrix ιM ιN ℝ} {e : ιM → ℝ} {C : Matrix ιN ιK ℝ}
    {u : ℝ} {x : ιN → ℝ} {y : ιK → ℝ} {v : ιM → ℝ}
    (hp : IsSeqLPPrimalFeasible E e C u x) (hd : IsSeqLPDualFeasible E C y v) : e ⬝ᵥ v ≤ u :=
  (dotProduct_le_seqExpectedPayoff_of_le hp.isSequenceFlow hd.2).trans
    (seqExpectedPayoff_le_of_forall_le hd.1 hp.le_bound)

/-- Zero-gap primal and dual optimality certificate and Nash saddle-point property. -/
theorem isSeqLPPrimalOptimal_and_dualOptimal_of_eq [Fintype ιM] [Fintype ιN] [Fintype ιK]
    {E : Matrix ιM ιN ℝ} {e : ιM → ℝ} {C : Matrix ιN ιK ℝ}
    {u : ℝ} {x : ιN → ℝ} {y : ιK → ℝ} {v : ιM → ℝ}
    (hp : IsSeqLPPrimalFeasible E e C u x) (hd : IsSeqLPDualFeasible E C y v) (heq : u = e ⬝ᵥ v) :
    IsSeqLPPrimalOptimal E e C u x ∧ IsSeqLPDualOptimal E e C y v ∧
      seqExpectedPayoff C x y = u ∧
      ∀ (x' : ιN → ℝ) (y' : ιK → ℝ), IsSequenceFlow E e x' → IsAdversaryDist y' →
        seqExpectedPayoff C x y' ≤ seqExpectedPayoff C x y ∧
          seqExpectedPayoff C x y ≤ seqExpectedPayoff C x' y := by
  have hpOpt : IsSeqLPPrimalOptimal E e C u x :=
    ⟨hp, fun _ _ hp' ↦ heq.trans_le (seqLP_weak_duality hp' hd)⟩
  have hdOpt : IsSeqLPDualOptimal E e C y v :=
    ⟨hd, fun _ _ hd' ↦ (seqLP_weak_duality hp hd').trans_eq heq⟩
  have hxy_eq : seqExpectedPayoff C x y = u := le_antisymm
    (seqExpectedPayoff_le_of_forall_le hd.1 hp.le_bound)
    (heq.trans_le (dotProduct_le_seqExpectedPayoff_of_le hp.isSequenceFlow hd.2))
  refine ⟨hpOpt, hdOpt, hxy_eq, fun x' y' hx' hy' ↦ ?_⟩; rw [hxy_eq]
  exact ⟨seqExpectedPayoff_le_of_forall_le hy' hp.le_bound,
    heq.trans_le (dotProduct_le_seqExpectedPayoff_of_le hx' hd.2)⟩

/-! #### Reduction of Sequence-Form LP to Unrestricted-Variable Inequality LP -/

private abbrev SeqRowIdx (ιM ιN ιK : Type*) : Type _ := (ιM ⊕ ιM) ⊕ ιK ⊕ ιN
private abbrev SeqColIdx (ιN : Type*) : Type _ := Unit ⊕ ιN
private def seqUnresMatrix [DecidableEq ιN] (E : Matrix ιM ιN ℝ) (C : Matrix ιN ιK ℝ) :
    Matrix (SeqRowIdx ιM ιN ιK) (SeqColIdx ιN) ℝ :=
  Matrix.of fun r col ↦ match r, col with
    | .inl (.inl _), .inl () => 0 | .inl (.inl i), .inr l => E i l
    | .inl (.inr _), .inl () => 0 | .inl (.inr i), .inr l => -E i l
    | .inr (.inl _), .inl () => 1 | .inr (.inl j), .inr l => -C l j
    | .inr (.inr _), .inl () => 0 | .inr (.inr l'), .inr l => if l' = l then 1 else 0
private def seqUnresRhs (e : ιM → ℝ) : SeqRowIdx ιM ιN ιK → ℝ :=
  Sum.elim (Sum.elim e (-e)) (Sum.elim 0 0)
private def seqUnresCost : SeqColIdx ιN → ℝ := Sum.elim (fun _ ↦ 1) 0
private theorem seqUnresCost_dotProduct [Fintype ιN] (z : SeqColIdx ιN → ℝ) :
    seqUnresCost ⬝ᵥ z = z (.inl ()) := by simp [seqUnresCost, dotProduct, Fintype.sum_sum_type]

private theorem isUnrestrictedPrimal_seqUnres_iff [Fintype ιN] [DecidableEq ιN]
    {E : Matrix ιM ιN ℝ} {e : ιM → ℝ} {C : Matrix ιN ιK ℝ} {z : SeqColIdx ιN → ℝ} :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible
        (seqUnresMatrix (ιK := ιK) E C) (seqUnresRhs e) z ↔
      IsSeqLPPrimalFeasible E e C (z (.inl ())) (fun l ↦ z (.inr l)) := by
  rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff, isSeqLPPrimalFeasible_iff]
  constructor
  · intro hz; refine ⟨funext fun i ↦ le_antisymm ?_ ?_, fun j ↦ ?_, fun l ↦ ?_⟩
    · have h := hz (.inl (.inr i))
      simp only [seqUnresMatrix, seqUnresRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fintype.sum_unique, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, zero_mul,
        neg_mul, zero_add, Finset.sum_neg_distrib] at h
      have hEx : (E *ᵥ fun l ↦ z (.inr l)) i = ∑ l : ιN, E i l * z (.inr l) := rfl; linarith
    · simpa [seqUnresMatrix, seqUnresRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        using hz (.inl (.inl i))
    · have h := hz (.inr (.inl j))
      simp only [seqUnresMatrix, seqUnresRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fintype.sum_unique, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl, Pi.zero_apply, one_mul,
        neg_mul, Finset.sum_neg_distrib] at h
      have hCx : (Cᵀ *ᵥ fun l ↦ z (.inr l)) j = ∑ l : ιN, C l j * z (.inr l) := rfl; linarith
    · simpa [seqUnresMatrix, seqUnresRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        using hz (.inr (.inr l))
  · rintro ⟨hEx, hCu, hx0⟩ ((i | i) | (j | l))
    · simpa [seqUnresMatrix, seqUnresRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        using (congrFun hEx i).ge
    · simpa [seqUnresMatrix, seqUnresRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        neg_mul, Finset.sum_neg_distrib] using neg_le_neg (congrFun hEx i).le
    · have hj := hCu j
      simp only [seqUnresMatrix, seqUnresRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fintype.sum_unique, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl, Pi.zero_apply, one_mul,
        neg_mul, Finset.sum_neg_distrib]
      have hCx : (Cᵀ *ᵥ fun l ↦ z (.inr l)) j = ∑ l : ιN, C l j * z (.inr l) := rfl; linarith
    · simpa [seqUnresMatrix, seqUnresRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        using hx0 l

private theorem seqUnres_to_dual [Fintype ιM] [Fintype ιN] [Fintype ιK] [DecidableEq ιN]
    {E : Matrix ιM ιN ℝ} {e : ιM → ℝ} {C : Matrix ιN ιK ℝ} {w : SeqRowIdx ιM ιN ιK → ℝ}
    (hw : LinearProgramming.IsUnrestrictedIneqDualFeasible (seqUnresMatrix E C) seqUnresCost w) :
    IsSeqLPDualFeasible E C (fun j ↦ w (.inr (.inl j)))
      (fun i ↦ w (.inl (.inl i)) - w (.inl (.inr i))) ∧
      seqUnresRhs e ⬝ᵥ w = e ⬝ᵥ fun i ↦ w (.inl (.inl i)) - w (.inl (.inr i)) := by
  let y : ιK → ℝ := fun j ↦ w (.inr (.inl j))
  let v : ιM → ℝ := fun i ↦ w (.inl (.inl i)) - w (.inl (.inr i))
  have hsum : ∑ j : ιK, y j = 1 := by
    simpa [seqUnresMatrix, seqUnresCost, y, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
      congrFun hw.transpose_mulVec_eq (.inl ())
  have hle : Eᵀ *ᵥ v ≤ C *ᵥ y := fun l ↦ by
    have hl := congrFun hw.transpose_mulVec_eq (.inr l)
    simp only [seqUnresMatrix, seqUnresCost, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inr, Pi.zero_apply, neg_mul, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_neg_distrib] at hl
    have hEv : (Eᵀ *ᵥ v) l = (∑ i : ιM, E i l * w (.inl (.inl i))) -
        ∑ i : ιM, E i l * w (.inl (.inr i)) := by
      simp [v, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    have hCy : (C *ᵥ y) l = ∑ j : ιK, C l j * w (.inr (.inl j)) := rfl
    linarith [hw.nonneg (.inr (.inr l))]
  refine ⟨⟨⟨hsum, fun j ↦ hw.nonneg (.inr (.inl j))⟩, hle⟩, ?_⟩
  rw [show seqUnresRhs e ⬝ᵥ w = (∑ i : ιM, e i * w (.inl (.inl i))) -
      ∑ i : ιM, e i * w (.inl (.inr i)) by
    simp [seqUnresRhs, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]]
  simp [dotProduct, mul_sub, Finset.sum_sub_distrib]

/-- **Sequence-form strong LP duality (from boundedness below)**: whenever a feasible sequence flow
`x₀` exists and `u` is bounded below, primal optimal `(u*, x*)` and dual optimal `(y*, v*)` exist
with `u* = e ⬝ᵥ v*`. -/
theorem seqLP_strong_duality_of_bddBelow [Fintype ιM] [Fintype ιN] [Fintype ιK] [Nonempty ιK]
    {E : Matrix ιM ιN ℝ} {e : ιM → ℝ} {C : Matrix ιN ιK ℝ}
    (hFlow : ∃ x₀ : ιN → ℝ, IsSequenceFlow E e x₀)
    (hBdd : BddBelow {u : ℝ | ∃ x : ιN → ℝ, IsSeqLPPrimalFeasible E e C u x}) :
    ∃ (u : ℝ) (x : ιN → ℝ) (y : ιK → ℝ) (v : ιM → ℝ),
      IsSeqLPPrimalOptimal E e C u x ∧ IsSeqLPDualOptimal E e C y v ∧ u = e ⬝ᵥ v := by
  classical
  obtain ⟨x₀, hx₀⟩ := hFlow; obtain ⟨δ, hδ⟩ := hBdd
  have hP : ∃ z, LinearProgramming.IsUnrestrictedIneqPrimalFeasible
      (seqUnresMatrix (ιK := ιK) E C) (seqUnresRhs e) z :=
    ⟨Sum.elim (fun _ ↦ advBestResponseVal C x₀) x₀,
      isUnrestrictedPrimal_seqUnres_iff.mpr (hx₀.isSeqLPPrimalFeasible_advBestResponseVal C)⟩
  have hBdd' : BddBelow ((seqUnresCost ⬝ᵥ ·) '' {z |
      LinearProgramming.IsUnrestrictedIneqPrimalFeasible
        (seqUnresMatrix (ιK := ιK) E C) (seqUnresRhs e) z}) :=
    ⟨δ, by rintro _ ⟨z, hz, rfl⟩; change δ ≤ seqUnresCost ⬝ᵥ z; rw [seqUnresCost_dotProduct]
           exact hδ ⟨fun l ↦ z (.inr l), isUnrestrictedPrimal_seqUnres_iff.mp hz⟩⟩
  obtain ⟨z, w, hz, hw, hEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_bddBelow hP hBdd'
  have hpFeas := isUnrestrictedPrimal_seqUnres_iff.mp hz.isUnrestrictedIneqPrimalFeasible
  obtain ⟨hdFeas, hwRhs⟩ := seqUnres_to_dual (e := e) hw.isUnrestrictedIneqDualFeasible
  rw [seqUnresCost_dotProduct, hwRhs] at hEq
  obtain ⟨hpOpt, hdOpt, -, -⟩ := isSeqLPPrimalOptimal_and_dualOptimal_of_eq hpFeas hdFeas hEq
  exact ⟨z (.inl ()), fun l ↦ z (.inr l), _, _, hpOpt, hdOpt, hEq⟩

/-- **Sequence-form strong LP duality (from feasibility)**. -/
theorem seqLP_strong_duality_of_feasible [Fintype ιM] [Fintype ιN] [Fintype ιK] [Nonempty ιK]
    {E : Matrix ιM ιN ℝ} {e : ιM → ℝ} {C : Matrix ιN ιK ℝ}
    (hFlow : ∃ x₀ : ιN → ℝ, IsSequenceFlow E e x₀)
    (hDual : ∃ (y₀ : ιK → ℝ) (v₀ : ιM → ℝ), IsSeqLPDualFeasible E C y₀ v₀) :
    ∃ (u : ℝ) (x : ιN → ℝ) (y : ιK → ℝ) (v : ιM → ℝ),
      IsSeqLPPrimalOptimal E e C u x ∧ IsSeqLPDualOptimal E e C y v ∧ u = e ⬝ᵥ v := by
  obtain ⟨y₀, v₀, hd₀⟩ := hDual
  exact seqLP_strong_duality_of_bddBelow hFlow ⟨e ⬝ᵥ v₀, fun _ ⟨_, hp⟩ ↦ seqLP_weak_duality hp hd₀⟩
private theorem neg_sum_abs_mul_le_dotProduct [Fintype ιN] {c x : ιN → ℝ} {B : ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hxB : ∀ i, x i ≤ B) : -(∑ i : ιN, |c i| * B) ≤ c ⬝ᵥ x := by
  rw [dotProduct, ← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
  exact (neg_le_neg (mul_le_mul_of_nonneg_left (hxB i) (abs_nonneg _))).trans
    (by rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_abs_le (c i)) (hx0 i))

/-- Coordinatewise boundedness above of `IsSequenceFlow E e` implies boundedness below of `u`. -/
theorem bddBelow_seqLP_of_flow_bounded [Fintype ιN] [Nonempty ιK]
    {E : Matrix ιM ιN ℝ} {e : ιM → ℝ} (C : Matrix ιN ιK ℝ) {B : ℝ}
    (hUpper : ∀ x : ιN → ℝ, IsSequenceFlow E e x → ∀ i : ιN, x i ≤ B) :
    BddBelow {u : ℝ | ∃ x : ιN → ℝ, IsSeqLPPrimalFeasible E e C u x} := by
  let j₀ : ιK := Classical.arbitrary ιK
  exact ⟨-(∑ i : ιN, |C i j₀| * B), fun _ ⟨x, hx⟩ ↦
    (neg_sum_abs_mul_le_dotProduct hx.isSequenceFlow.nonneg (hUpper x hx.isSequenceFlow)).trans
      (hx.le_bound j₀)⟩

/-- **Sequence-form strong LP duality for bounded flow polytopes**. -/
theorem seqLP_strong_duality_of_flow_bounded [Fintype ιM] [Fintype ιN] [Fintype ιK] [Nonempty ιK]
    {E : Matrix ιM ιN ℝ} {e : ιM → ℝ} (C : Matrix ιN ιK ℝ) {B : ℝ}
    (hFlow : ∃ x₀ : ιN → ℝ, IsSequenceFlow E e x₀)
    (hUpper : ∀ x : ιN → ℝ, IsSequenceFlow E e x → ∀ i : ιN, x i ≤ B) :
    ∃ (u : ℝ) (x : ιN → ℝ) (y : ιK → ℝ) (v : ιM → ℝ),
      IsSeqLPPrimalOptimal E e C u x ∧ IsSeqLPDualOptimal E e C y v ∧ u = e ⬝ᵥ v :=
  seqLP_strong_duality_of_bddBelow hFlow (bddBelow_seqLP_of_flow_bounded C hUpper)

/-- **Minimax-equals-maximin theorem (from zero-gap pair)**. -/
theorem seqGame_minimax_eq_maximin_real_of_eq [Fintype ιM] [Fintype ιN] [Fintype ιK] [Nonempty ιK]
    {E : Matrix ιM ιN ℝ} {e : ιM → ℝ} {C : Matrix ιN ιK ℝ}
    {u : ℝ} {x : ιN → ℝ} {y : ιK → ℝ} {v : ιM → ℝ}
    (hp : IsSeqLPPrimalFeasible E e C u x) (hd : IsSeqLPDualFeasible E C y v) (heq : u = e ⬝ᵥ v) :
    sInf ((fun x' : ιN → ℝ ↦
        sSup ((seqExpectedPayoff C x') '' {y' : ιK → ℝ | IsAdversaryDist y'})) ''
      {x' : ιN → ℝ | IsSequenceFlow E e x'}) = u ∧
    sSup ((fun y' : ιK → ℝ ↦
        sInf ((fun x' : ιN → ℝ ↦ seqExpectedPayoff C x' y') ''
          {x' : ιN → ℝ | IsSequenceFlow E e x'})) ''
      {y' : ιK → ℝ | IsAdversaryDist y' ∧ BddBelow ((fun x' : ιN → ℝ ↦ seqExpectedPayoff C x' y') ''
        {x' : ιN → ℝ | IsSequenceFlow E e x'})}) = u := by
  obtain ⟨hpOpt, -, hxy, hsaddle⟩ := isSeqLPPrimalOptimal_and_dualOptimal_of_eq hp hd heq
  obtain ⟨hxFlow, huSup, hminSup⟩ := isSeqLPPrimalOptimal_iff_minimax.mp hpOpt
  have hMinimax : IsLeast ((fun x' : ιN → ℝ ↦
      sSup ((seqExpectedPayoff C x') '' {y' : ιK → ℝ | IsAdversaryDist y'})) ''
        {x' : ιN → ℝ | IsSequenceFlow E e x'}) u :=
    ⟨⟨x, hxFlow, huSup.symm⟩, by rintro _ ⟨x', hx', rfl⟩; rw [huSup]; exact hminSup x' hx'⟩
  have hInfAtY : IsLeast ((fun x' : ιN → ℝ ↦ seqExpectedPayoff C x' y) ''
      {x' : ιN → ℝ | IsSequenceFlow E e x'}) u :=
    ⟨⟨x, hxFlow, hxy⟩, by rintro _ ⟨x', hx', rfl⟩; rw [← hxy]; exact (hsaddle x' y hx' hd.1).2⟩
  have hMaximin : IsGreatest ((fun y' : ιK → ℝ ↦
      sInf ((fun x' : ιN → ℝ ↦ seqExpectedPayoff C x' y') ''
        {x' : ιN → ℝ | IsSequenceFlow E e x'})) ''
      {y' : ιK → ℝ | IsAdversaryDist y' ∧ BddBelow ((fun x' : ιN → ℝ ↦ seqExpectedPayoff C x' y') ''
        {x' : ιN → ℝ | IsSequenceFlow E e x'})}) u :=
    ⟨⟨y, ⟨hd.1, hInfAtY.bddBelow⟩, hInfAtY.csInf_eq⟩, by
      rintro _ ⟨y', ⟨hy', hBddY'⟩, rfl⟩
      refine (csInf_le hBddY' ⟨x, hxFlow, rfl⟩).trans ?_
      rw [← hxy]; exact (hsaddle x y' hxFlow hy').1⟩
  exact ⟨hMinimax.csInf_eq, hMaximin.csSup_eq⟩

/-- **Minimax-equals-maximin theorem on bounded flow polytopes**. -/
theorem seqGame_minimax_eq_maximin_of_flow_bounded
    [Fintype ιM] [Fintype ιN] [Fintype ιK] [Nonempty ιK]
    {E : Matrix ιM ιN ℝ} {e : ιM → ℝ} (C : Matrix ιN ιK ℝ) {B : ℝ}
    (hFlow : ∃ x₀ : ιN → ℝ, IsSequenceFlow E e x₀)
    (hUpper : ∀ x : ιN → ℝ, IsSequenceFlow E e x → ∀ i : ιN, x i ≤ B) :
    ∃ (u : ℝ) (x : ιN → ℝ) (y : ιK → ℝ) (v : ιM → ℝ),
      IsSeqLPPrimalOptimal E e C u x ∧ IsSeqLPDualOptimal E e C y v ∧ u = e ⬝ᵥ v ∧
      sInf ((fun x' : ιN → ℝ ↦
          sSup ((seqExpectedPayoff C x') '' {y' : ιK → ℝ | IsAdversaryDist y'})) ''
        {x' : ιN → ℝ | IsSequenceFlow E e x'}) = u ∧
      sSup ((fun y' : ιK → ℝ ↦
          sInf ((fun x' : ιN → ℝ ↦ seqExpectedPayoff C x' y') ''
            {x' : ιN → ℝ | IsSequenceFlow E e x'})) ''
        {y' : ιK → ℝ | IsAdversaryDist y'}) = u := by
  obtain ⟨u, x, y, v, hpOpt, hdOpt, heq⟩ := seqLP_strong_duality_of_flow_bounded C hFlow hUpper
  obtain ⟨hMinimax, hMaximinG⟩ := seqGame_minimax_eq_maximin_real_of_eq hpOpt.1 hdOpt.1 heq
  have hSetEq : {y' : ιK → ℝ | IsAdversaryDist y' ∧
      BddBelow ((fun x' : ιN → ℝ ↦ seqExpectedPayoff C x' y') ''
        {x' : ιN → ℝ | IsSequenceFlow E e x'})} = {y' : ιK → ℝ | IsAdversaryDist y'} := by
    ext y'; refine ⟨fun h ↦ h.1, fun hy' ↦ ⟨hy', ⟨-(∑ i : ιN, |(C *ᵥ y') i| * B), ?_⟩⟩⟩
    rintro _ ⟨x', hx', rfl⟩
    change -(∑ i : ιN, |(C *ᵥ y') i| * B) ≤ seqExpectedPayoff C x' y'
    rw [seqExpectedPayoff_def, dotProduct_comm]
    exact neg_sum_abs_mul_le_dotProduct hx'.nonneg (hUpper x' hx')
  rw [hSetEq] at hMaximinG; exact ⟨u, x, y, v, hpOpt, hdOpt, heq, hMinimax, hMaximinG⟩

end SequenceFormLP

/-! ### Exact Realization-Plan Bridge to Finite `RequestAnswerGame` -/

section RealizationPlanBridge
section SeqDefs
variable {Req : Type*} [DecidableEq Req]
/-- Finite set of non-empty request prefixes appearing among instances of `S`. -/
def nonemptyPrefixes (S : Finset (List Req)) : Finset (List Req) :=
  (S.biUnion fun I ↦ I.inits.toFinset).filter (· ≠ [])
@[simp, grind =] theorem mem_nonemptyPrefixes {S : Finset (List Req)} {pref : List Req} :
    pref ∈ nonemptyPrefixes S ↔ (∃ I ∈ S, pref <+: I) ∧ pref ≠ [] := by
  simp [nonemptyPrefixes, List.mem_inits]
theorem mem_nonemptyPrefixes_of_mem {S : Finset (List Req)} {I : List Req}
    (hI : I ∈ S) (hne : I ≠ []) : I ∈ nonemptyPrefixes S :=
  mem_nonemptyPrefixes.mpr ⟨⟨I, hI, List.prefix_refl I⟩, hne⟩
theorem mem_nonemptyPrefixes_of_prefix {S : Finset (List Req)} {p₁ p₂ : List Req}
    (hp₂ : p₂ ∈ nonemptyPrefixes S) (hp : p₁ <+: p₂) (hne : p₁ ≠ []) :
    p₁ ∈ nonemptyPrefixes S := by
  obtain ⟨⟨I, hI, hp₂I⟩, -⟩ := mem_nonemptyPrefixes.mp hp₂
  exact mem_nonemptyPrefixes.mpr ⟨⟨I, hI, hp.trans hp₂I⟩, hne⟩
/-- Finite set of all decision lists of length `n`. -/
def decLists (Dec : Type*) [Fintype Dec] [DecidableEq Dec] (n : ℕ) : Finset (List Dec) :=
  (Finset.univ : Finset (Fin n → Dec)).image List.ofFn
/-- Finite set of sequence-form variable indices `(pref, decs)` over `S`. -/
def seqVarFinset (S : Finset (List Req)) (Dec : Type*) [Fintype Dec] [DecidableEq Dec] :
    Finset (List Req × List Dec) :=
  (nonemptyPrefixes S).biUnion fun pref ↦ (decLists Dec pref.length).image fun decs ↦ (pref, decs)
/-- Sequence-form variable index subtype for a finite subset `S` of request sequences. -/
abbrev SeqVar (S : Finset (List Req)) (Dec : Type*) [Fintype Dec] [DecidableEq Dec] : Type _ :=
  {p : List Req × List Dec // p ∈ seqVarFinset S Dec}
/-- Finite set of length-1 root request prefixes `[r]` appearing in `S`. -/
def seqRootFinset (S : Finset (List Req)) : Finset (List Req) :=
  (nonemptyPrefixes S).filter fun pref ↦ pref.length = 1
@[simp, grind =] theorem mem_seqRootFinset {S : Finset (List Req)} {pref : List Req} :
    pref ∈ seqRootFinset S ↔ pref ∈ nonemptyPrefixes S ∧ pref.length = 1 := Finset.mem_filter
/-- Finite set of continuation transitions `((pref, decs), r)` in `S`. -/
def seqContFinset (S : Finset (List Req)) (Dec : Type*) [Fintype Dec] [DecidableEq Dec] :
    Finset ((List Req × List Dec) × Req) :=
  ((seqVarFinset S Dec) ×ˢ (S.biUnion List.toFinset)).filter fun q ↦
    q.1.1 ++ [q.2] ∈ nonemptyPrefixes S
/-- Row index type of `seqFlowMatrix`: root sum-to-1 equations and continuation flow equations. -/
abbrev SeqFlowRow (S : Finset (List Req)) (Dec : Type*) [Fintype Dec] [DecidableEq Dec] : Type _ :=
  {pref : List Req // pref ∈ seqRootFinset S} ⊕
    {q : (List Req × List Dec) × Req // q ∈ seqContFinset S Dec}
/-- Sequence-form flow constraint matrix `E` over a finite instance subset `S`. -/
def seqFlowMatrix (S : Finset (List Req)) (Dec : Type*) [Fintype Dec] [DecidableEq Dec] :
    Matrix (SeqFlowRow S Dec) (SeqVar S Dec) ℝ :=
  Matrix.of fun row v ↦ match row with
    | .inl root => if v.1.1 = root.1 then 1 else 0
    | .inr cont =>
      if v.1.1 = cont.1.1.1 ++ [cont.1.2] ∧ v.1.2.take cont.1.1.1.length = cont.1.1.2 then 1
      else if v.1 = cont.1.1 then -1 else 0
/-- Right-hand side vector `e` of `seqFlowMatrix` (`1` on root rows, `0` on continuation rows). -/
def seqFlowRhs (S : Finset (List Req)) (Dec : Type*) [Fintype Dec] [DecidableEq Dec] :
    SeqFlowRow S Dec → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
end SeqDefs
section SeqMatrix
variable {Req Dec : Type*} [DecidableEq Req] [Fintype Dec] [DecidableEq Dec]
@[simp, grind =] theorem mem_decLists {n : ℕ} {decs : List Dec} :
    decs ∈ decLists Dec n ↔ decs.length = n := by
  constructor
  · rw [decLists, Finset.mem_image]; rintro ⟨D, -, rfl⟩; exact List.length_ofFn
  · intro hlen; rw [decLists, Finset.mem_image]
    refine ⟨fun k ↦ decs[k.1]'(by omega), Finset.mem_univ _, ?_⟩
    apply List.ext_getElem <;> simp [hlen]
@[simp, grind =] theorem mem_seqVarFinset {S : Finset (List Req)} {p : List Req × List Dec} :
    p ∈ seqVarFinset S Dec ↔ p.1 ∈ nonemptyPrefixes S ∧ p.2.length = p.1.length := by
  rcases p with ⟨pref, decs⟩; simp [seqVarFinset]
/-- Constructor for `SeqVar S Dec` from a non-empty prefix and matching-length decision list. -/
def mkSeqVar {S : Finset (List Req)} (pref : List Req) (decs : List Dec)
    (hp : pref ∈ nonemptyPrefixes S) (hlen : decs.length = pref.length) : SeqVar S Dec :=
  ⟨(pref, decs), mem_seqVarFinset.mpr ⟨hp, hlen⟩⟩
private theorem seqVar_induction {S : Finset (List Req)} (P : SeqVar S Dec → Prop)
    (hroot : ∀ (r : Req) (d : Dec) (hr : [r] ∈ nonemptyPrefixes S), P (mkSeqVar [r] [d] hr rfl))
    (hstep : ∀ (pref : List Req) (decs : List Dec) (r : Req) (d : Dec)
      (hp : pref ∈ nonemptyPrefixes S) (hlen : decs.length = pref.length)
      (hpr : pref ++ [r] ∈ nonemptyPrefixes S),
      P (mkSeqVar pref decs hp hlen) →
        P (mkSeqVar (pref ++ [r]) (decs ++ [d]) hpr (by simp [hlen])))
    (v : SeqVar S Dec) : P v := by
  have hind : ∀ (n : ℕ) (w : SeqVar S Dec), w.1.1.length = n → P w := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro w hw; obtain ⟨w_hp, w_hlen⟩ := mem_seqVarFinset.mp w.2
      have hw_ne : w.1.1 ≠ [] := (mem_nonemptyPrefixes.mp w_hp).2
      have hdecs_ne : w.1.2 ≠ [] := fun hnil ↦ hw_ne (List.eq_nil_of_length_eq_zero
        (by rw [← w_hlen, hnil]; rfl))
      let pref := w.1.1.dropLast; let r := w.1.1.getLast hw_ne
      let decs := w.1.2.dropLast; let d := w.1.2.getLast hdecs_ne
      have hpref_eq : pref ++ [r] = w.1.1 := List.dropLast_append_getLast hw_ne
      have hdecs_eq : decs ++ [d] = w.1.2 := List.dropLast_append_getLast hdecs_ne
      have hdecs_len : decs.length = pref.length := by simp [decs, pref, w_hlen]
      by_cases hnil : pref = []
      · have hd0 : decs = [] := by simpa [hnil] using hdecs_len
        have hw1 : w.1.1 = [r] := by simpa [hnil] using hpref_eq.symm
        have hw2 : w.1.2 = [d] := by simpa [hd0] using hdecs_eq.symm
        have hr : [r] ∈ nonemptyPrefixes S := hw1 ▸ w_hp
        rw [show w = mkSeqVar [r] [d] hr rfl from Subtype.ext (Prod.ext hw1 hw2)]
        exact hroot r d hr
      · have hp : pref ∈ nonemptyPrefixes S :=
          mem_nonemptyPrefixes_of_prefix w_hp ⟨[r], hpref_eq⟩ hnil
        have hpr : pref ++ [r] ∈ nonemptyPrefixes S := hpref_eq.symm ▸ w_hp
        have hlt : pref.length < n := by rw [← hw, ← hpref_eq, List.length_append]; simp
        rw [show w = mkSeqVar (pref ++ [r]) (decs ++ [d]) hpr (by simp [hdecs_len]) from
          Subtype.ext (Prod.ext hpref_eq.symm hdecs_eq.symm)]
        exact hstep pref decs r d hp hdecs_len hpr (ih pref.length hlt _ rfl)
  exact hind v.1.1.length v rfl
@[simp, grind =] theorem mem_seqContFinset {S : Finset (List Req)}
    {q : (List Req × List Dec) × Req} :
    q ∈ seqContFinset S Dec ↔ q.1.1 ∈ nonemptyPrefixes S ∧ q.1.2.length = q.1.1.length ∧
      q.1.1 ++ [q.2] ∈ nonemptyPrefixes S := by
  rcases q with ⟨⟨pref, decs⟩, r⟩
  simp only [seqContFinset, Finset.mem_filter, Finset.mem_product, mem_seqVarFinset,
    Finset.mem_biUnion, List.mem_toFinset]
  refine ⟨fun ⟨⟨hvar, _⟩, hpr⟩ ↦ ⟨hvar.1, hvar.2, hpr⟩, fun ⟨hp, hlen, hpr⟩ ↦ ?_⟩
  obtain ⟨⟨I, hI, rest, rfl⟩, -⟩ := mem_nonemptyPrefixes.mp hpr
  exact ⟨⟨⟨hp, hlen⟩, ⟨(pref ++ [r]) ++ rest, hI, by simp⟩⟩, hpr⟩
/-- Sequence-form payoff matrix `C` placing `G.payoff I decs` at `(I, decs)` and `0` elsewhere. -/
def seqPayoffMatrix (G : RequestAnswerGame Req Dec) (S : Finset (List Req)) :
    Matrix (SeqVar S Dec) S ℝ :=
  Matrix.of fun v I ↦ if v.1.1 = I.1 then G.payoff I.1 v.1.2 else 0

private theorem seqFlowMatrix_mulVec_root {S : Finset (List Req)} (x : SeqVar S Dec → ℝ)
    {r : Req} (hr : [r] ∈ nonemptyPrefixes S) :
    (seqFlowMatrix S Dec *ᵥ x) (.inl ⟨[r], mem_seqRootFinset.mpr ⟨hr, rfl⟩⟩) =
      ∑ d : Dec, x (mkSeqVar [r] [d] hr rfl) := by
  let f : Dec → SeqVar S Dec := fun d ↦ mkSeqVar [r] [d] hr rfl
  have hf_inj : Function.Injective f := fun _ _ h ↦
    List.singleton_injective (congrArg (fun v : SeqVar S Dec ↦ v.1.2) h)
  have hfilter : Finset.univ.filter (fun v : SeqVar S Dec ↦ v.1.1 = [r]) = Finset.univ.image f := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun hv1 ↦ ?_, by rintro ⟨d, rfl⟩; rfl⟩
    have hvlen : v.1.2.length = 1 := by simpa [hv1] using (mem_seqVarFinset.mp v.2).2
    rcases v with ⟨⟨pref, _ | ⟨d, _ | _⟩⟩, _⟩ <;> dsimp at hv1 hvlen <;> simp at hvlen
    subst hv1; exact ⟨d, rfl⟩
  simp only [seqFlowMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, hfilter, Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h)]

private theorem seqFlowMatrix_mulVec_cont {S : Finset (List Req)} (x : SeqVar S Dec → ℝ)
    {pref : List Req} {decs : List Dec} {r : Req}
    (hp : pref ∈ nonemptyPrefixes S) (hlen : decs.length = pref.length)
    (hpr : pref ++ [r] ∈ nonemptyPrefixes S) :
    (seqFlowMatrix S Dec *ᵥ x) (.inr ⟨((pref, decs), r), mem_seqContFinset.mpr ⟨hp, hlen, hpr⟩⟩) =
      (∑ d : Dec, x (mkSeqVar (pref ++ [r]) (decs ++ [d]) hpr (by simp [hlen]))) -
        x (mkSeqVar pref decs hp hlen) := by
  let f : Dec → SeqVar S Dec := fun d ↦ mkSeqVar (pref ++ [r]) (decs ++ [d]) hpr (by simp [hlen])
  have hf_inj : Function.Injective f := fun _ _ h ↦
    List.singleton_injective ((List.append_right_inj decs).mp
      (congrArg (fun v : SeqVar S Dec ↦ v.1.2) h))
  have hsplit : ∀ v : SeqVar S Dec,
      (if v.1.1 = pref ++ [r] ∧ v.1.2.take pref.length = decs then (1 : ℝ)
       else if v.1 = (pref, decs) then -1 else 0) * x v =
        (if v.1.1 = pref ++ [r] ∧ v.1.2.take pref.length = decs then x v else 0) -
          (if v.1 = (pref, decs) then x v else 0) := fun v ↦ by
    by_cases h1 : v.1.1 = pref ++ [r] ∧ v.1.2.take pref.length = decs
    · have h2 : v.1 ≠ (pref, decs) := fun hEq ↦ by
        have hl : v.1.1.length = pref.length := by rw [hEq]
        rw [h1.1, List.length_append] at hl; simp at hl
      simp [h1, h2]
    · by_cases h2 : v.1 = (pref, decs) <;> simp [h1, h2]
  have hfilter1 : Finset.univ.filter
      (fun v : SeqVar S Dec ↦ v.1.1 = pref ++ [r] ∧ v.1.2.take pref.length = decs) =
        Finset.univ.image f := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun ⟨hv1, hvtake⟩ ↦ ?_, by rintro ⟨d, rfl⟩; exact ⟨rfl, List.take_left' hlen⟩⟩
    have hvlen : v.1.2.length = pref.length + 1 := by simpa [hv1] using (mem_seqVarFinset.mp v.2).2
    have hdrop_len : (v.1.2.drop pref.length).length = 1 := by simp [hvlen]
    obtain ⟨d, hd⟩ : ∃ d : Dec, v.1.2.drop pref.length = [d] := by
      rcases hdl : v.1.2.drop pref.length with _ | ⟨d, _ | _⟩ <;> simp [hdl] at hdrop_len
      exact ⟨d, rfl⟩
    refine ⟨d, Subtype.ext (Prod.ext hv1.symm ?_)⟩
    have happ := (List.take_append_drop pref.length v.1.2).symm
    rw [hvtake, hd] at happ; exact happ.symm
  have hsum2 : (∑ v : SeqVar S Dec, if v.1 = (pref, decs) then x v else 0) =
      x (mkSeqVar pref decs hp hlen) := by
    rw [Finset.sum_eq_single (mkSeqVar pref decs hp hlen)]
    · simp [mkSeqVar]
    · intro v _ hvne
      have hne' : v.1 ≠ (pref, decs) := fun hEq ↦ hvne (Subtype.ext hEq); simp [hne']
    · intro habs; exact False.elim (habs (Finset.mem_univ _))
  simp only [seqFlowMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply]; simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, hfilter1,
    Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h), hsum2]

/-- Characterization of `IsSequenceFlow (seqFlowMatrix S Dec) (seqFlowRhs S Dec) x` by root
normalization, continuation flow conservation, and non-negativity. -/
theorem isSequenceFlow_seqFlowMatrix_iff {S : Finset (List Req)} {x : SeqVar S Dec → ℝ} :
    IsSequenceFlow (seqFlowMatrix S Dec) (seqFlowRhs S Dec) x ↔
      (∀ (r : Req) (hr : [r] ∈ nonemptyPrefixes S),
        ∑ d : Dec, x (mkSeqVar [r] [d] hr rfl) = 1) ∧
      (∀ (pref : List Req) (decs : List Dec) (r : Req)
        (hp : pref ∈ nonemptyPrefixes S) (hlen : decs.length = pref.length)
        (hpr : pref ++ [r] ∈ nonemptyPrefixes S),
        ∑ d : Dec, x (mkSeqVar (pref ++ [r]) (decs ++ [d]) hpr (by simp [hlen])) =
          x (mkSeqVar pref decs hp hlen)) ∧ 0 ≤ x := by
  rw [isSequenceFlow_iff]
  refine ⟨fun ⟨hEx, hx0⟩ ↦ ⟨?_, ?_, hx0⟩, fun ⟨hroot, hcont, hx0⟩ ↦ ⟨funext fun row ↦ ?_, hx0⟩⟩
  · intro r hr; have h := congrFun hEx (.inl ⟨[r], mem_seqRootFinset.mpr ⟨hr, rfl⟩⟩)
    rwa [seqFlowMatrix_mulVec_root x hr, seqFlowRhs, Sum.elim_inl] at h
  · intro pref decs r hp hlen hpr
    have h := congrFun hEx (.inr ⟨((pref, decs), r), mem_seqContFinset.mpr ⟨hp, hlen, hpr⟩⟩)
    rw [seqFlowMatrix_mulVec_cont x hp hlen hpr, seqFlowRhs, Sum.elim_inr] at h
    exact sub_eq_zero.mp h
  · rcases row with ⟨_ | ⟨r, _ | _⟩, hpref⟩ | ⟨⟨⟨pref, decs⟩, r⟩, hq⟩
    · simp [mem_seqRootFinset] at hpref
    · obtain ⟨hp, _⟩ := mem_seqRootFinset.mp hpref
      rw [seqFlowMatrix_mulVec_root x hp, seqFlowRhs, Sum.elim_inl]; exact hroot r hp
    · simp [mem_seqRootFinset] at hpref
    · obtain ⟨hp, hlen, hpr⟩ := mem_seqContFinset.mp hq
      rw [seqFlowMatrix_mulVec_cont x hp hlen hpr, seqFlowRhs, Sum.elim_inr]
      exact sub_eq_zero.mpr (hcont pref decs r hp hlen hpr)

/-- Terminal linear payoff formula: for every non-empty `I ∈ S`, `((seqPayoffMatrix G S)ᵀ *ᵥ x)` at
`I` equals `∑_{D : Fin I.length → Dec} G.payoff I (List.ofFn D) * x(I, List.ofFn D)`. -/
theorem seqPayoffMatrix_transpose_mulVec_apply (G : RequestAnswerGame Req Dec)
    {S : Finset (List Req)} (x : SeqVar S Dec → ℝ) {I : List Req} (hI : I ∈ S) (hne : I ≠ []) :
    ((seqPayoffMatrix G S)ᵀ *ᵥ x) ⟨I, hI⟩ =
      ∑ D : Fin I.length → Dec, G.payoff I (List.ofFn D) *
        x (mkSeqVar I (List.ofFn D) (mem_nonemptyPrefixes_of_mem hI hne) List.length_ofFn) := by
  have hIp : I ∈ nonemptyPrefixes S := mem_nonemptyPrefixes_of_mem hI hne
  let f : (Fin I.length → Dec) → SeqVar S Dec :=
    fun D ↦ mkSeqVar I (List.ofFn D) hIp List.length_ofFn
  have hf_inj : Function.Injective f := fun _ _ h ↦
    List.ofFn_injective (congrArg (fun v : SeqVar S Dec ↦ v.1.2) h)
  have hfilter : Finset.univ.filter (fun v : SeqVar S Dec ↦ v.1.1 = I) = Finset.univ.image f := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun hv1 ↦ ?_, by rintro ⟨D, rfl⟩; rfl⟩
    have hvlen : v.1.2.length = I.length := by simpa [hv1] using (mem_seqVarFinset.mp v.2).2
    refine ⟨fun k ↦ v.1.2[k.1]'(by omega), Subtype.ext (Prod.ext hv1.symm ?_)⟩
    change List.ofFn (fun k : Fin I.length ↦ v.1.2[k.1]'(by omega)) = v.1.2
    apply List.ext_getElem <;> simp [hvlen]
  simp only [seqPayoffMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
    ite_mul, zero_mul]
  rw [← Finset.sum_filter, hfilter, Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h)]; rfl

/-- Every feasible sequence flow on `S` takes values in `[0, 1]`. -/
theorem seqFlow_le_one {S : Finset (List Req)} {x : SeqVar S Dec → ℝ}
    (hx : IsSequenceFlow (seqFlowMatrix S Dec) (seqFlowRhs S Dec) x) (v : SeqVar S Dec) :
    x v ≤ 1 := by
  obtain ⟨hroot, hcont, hx0⟩ := isSequenceFlow_seqFlowMatrix_iff.mp hx
  refine seqVar_induction (fun w ↦ x w ≤ 1)
    (fun r d hr ↦ ?_) (fun pref decs r d hp hlen hpr ih ↦ ?_) v
  · rw [← hroot r hr]
    exact Finset.single_le_sum (f := fun d' ↦ x (mkSeqVar [r] [d'] hr rfl))
      (fun _ _ ↦ hx0 _) (Finset.mem_univ d)
  · refine le_trans ?_ ih; rw [← hcont pref decs r hp hlen hpr]
    exact Finset.single_le_sum
      (f := fun d' ↦ x (mkSeqVar (pref ++ [r]) (decs ++ [d']) hpr (by simp [hlen])))
      (fun _ _ ↦ hx0 _) (Finset.mem_univ d)

end SeqMatrix

/-! #### Forward Bridge: Behavioral Online Algorithm to Sequence-Form Flow -/

private theorem prod_fin_eq_prod_mul_last {M : Type*} [CommMonoid M] {a b : ℕ}
    (hab : a = b + 1) (f : Fin a → M) :
    (∏ k : Fin a, f k) = (∏ k : Fin b, f ⟨k.1, by omega⟩) * f ⟨b, by omega⟩ := by
  subst hab; exact Fin.prod_univ_castSucc f

namespace BehavioralOnlineAlg
variable {Req Dec : Type*} [MeasurableSpace Req] [MeasurableSpace Dec]

/-- Realization-plan path weight `∏_{k < |pref|} p_{k, (pref|_{0..k}, decs|_{0..k-1}), decs_k}` of
a behavioral online algorithm `A` along `(pref, decs)` (and `0` if lengths differ). -/
noncomputable def realizationWeight (A : BehavioralOnlineAlg Req Dec)
    (pref : List Req) (decs : List Dec) : ℝ :=
  if hlen : decs.length = pref.length then
    ∏ k : Fin pref.length, A.stepProb k.1 (stepHistoryAt pref decs hlen k) (decs[k.1]'(by omega))
  else 0
theorem realizationWeight_def (A : BehavioralOnlineAlg Req Dec)
    (pref : List Req) (decs : List Dec) :
    A.realizationWeight pref decs = if hlen : decs.length = pref.length then
      ∏ k : Fin pref.length, A.stepProb k.1 (stepHistoryAt pref decs hlen k) (decs[k.1]'(by omega))
    else 0 := rfl
theorem realizationWeight_nonneg (A : BehavioralOnlineAlg Req Dec)
    (pref : List Req) (decs : List Dec) : 0 ≤ A.realizationWeight pref decs := by
  rw [realizationWeight_def]; split_ifs
  · exact Finset.prod_nonneg fun _ _ ↦ A.stepProb_nonneg _ _ _
  · exact le_rfl
@[simp, grind =] theorem realizationWeight_nil (A : BehavioralOnlineAlg Req Dec) :
    A.realizationWeight [] [] = 1 := by simp [realizationWeight_def]
theorem realizationWeight_ofFn (A : BehavioralOnlineAlg Req Dec)
    (I : List Req) (D : Fin I.length → Dec) :
    A.realizationWeight I (List.ofFn D) =
      ∏ k : Fin I.length, A.stepProb k.1 (stepHistoryOfFn I D k) (D k) := by
  rw [realizationWeight_def, dite_eq_left List.length_ofFn]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp

/-- Multiplicative one-step recursion of `realizationWeight` upon appending `(r, d)`. -/
theorem realizationWeight_append_singleton (A : BehavioralOnlineAlg Req Dec)
    (pref : List Req) (decs : List Dec) (hlen : decs.length = pref.length) (r : Req) (d : Dec) :
    A.realizationWeight (pref ++ [r]) (decs ++ [d]) =
      A.realizationWeight pref decs * A.stepProb pref.length
        (stepHistoryAt (pref ++ [r]) (decs ++ [d]) (by simp [hlen]) ⟨pref.length, by simp⟩) d := by
  have hlen' : (decs ++ [d]).length = (pref ++ [r]).length := by simp [hlen]
  rw [realizationWeight_def, dite_eq_left hlen', realizationWeight_def, dite_eq_left hlen,
    prod_fin_eq_prod_mul_last (by simp : (pref ++ [r]).length = pref.length + 1)]
  congr 1
  · refine Finset.prod_congr rfl fun k _ ↦ ?_; have hklt : k.1 < pref.length := k.2
    have hhist : stepHistoryAt (pref ++ [r]) (decs ++ [d]) hlen' ⟨k.1, by simp⟩ =
        stepHistoryAt pref decs hlen k := by
      refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
      · have hj : j.1 < pref.length := by have := j.2; dsimp at this; omega
        exact List.getElem_append_left hj
      · have hj : j.1 < decs.length := by have := j.2; dsimp at this; omega
        exact List.getElem_append_left hj
    have hd_get : (decs ++ [d])[k.1]'(by simp [hlen]) = decs[k.1]'(by omega) :=
      List.getElem_append_left (by omega)
    rw [hhist, hd_get]
  · have hd_last : (decs ++ [d])[pref.length]'(by simp [hlen]) = d := by
      rw [List.getElem_append_right hlen.le]; simp [hlen]
    rw [hd_last]

/-- Sequence-form realization-plan vector `x_A : SeqVar S Dec → ℝ` induced by `A`. -/
noncomputable def toSeqFlow [DecidableEq Req] [Fintype Dec] [DecidableEq Dec]
    (A : BehavioralOnlineAlg Req Dec) (S : Finset (List Req)) : SeqVar S Dec → ℝ :=
  fun v ↦ A.realizationWeight v.1.1 v.1.2
@[simp, grind =] theorem toSeqFlow_apply [DecidableEq Req] [Fintype Dec] [DecidableEq Dec]
    (A : BehavioralOnlineAlg Req Dec) (S : Finset (List Req)) (v : SeqVar S Dec) :
    A.toSeqFlow S v = A.realizationWeight v.1.1 v.1.2 := rfl

/-- Every behavioral online algorithm `A` induces a valid sequence flow on `S`. -/
theorem toSeqFlow_isSequenceFlow [DecidableEq Req] [Fintype Dec] [DecidableEq Dec]
    [MeasurableSingletonClass Dec]
    (A : BehavioralOnlineAlg Req Dec) (S : Finset (List Req)) :
    IsSequenceFlow (seqFlowMatrix S Dec) (seqFlowRhs S Dec) (A.toSeqFlow S) := by
  rw [isSequenceFlow_seqFlowMatrix_iff]
  refine ⟨?_, ?_, fun _ ↦ A.realizationWeight_nonneg _ _⟩
  · intro r hr
    have hstep : ∀ d : Dec, A.toSeqFlow S (mkSeqVar [r] [d] hr rfl) =
        A.stepProb 0 (mkReqPrefix [] r, Fin.elim0) d := fun d ↦ by
      have h := A.realizationWeight_append_singleton [] [] rfl r d
      simp only [List.nil_append, List.length_nil, realizationWeight_nil, one_mul] at h
      rw [toSeqFlow_apply, mkSeqVar, h]; congr 1
      refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ Fin.elim0 j); fin_cases j; rfl
    simp_rw [hstep]; exact A.sum_stepProb_eq_one 0 _
  · intro pref decs r hp hlen hpr
    have hstep : ∀ d : Dec,
        A.toSeqFlow S (mkSeqVar (pref ++ [r]) (decs ++ [d]) hpr (by simp [hlen])) =
          A.realizationWeight pref decs *
            A.stepProb pref.length (mkReqPrefix pref r, fun j ↦ decs[j.1]'(by omega)) d :=
      fun d ↦ by
        rw [toSeqFlow_apply, mkSeqVar, A.realizationWeight_append_singleton pref decs hlen r d]
        congr 2; refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
        · have hj_bound : j.1 < pref.length + 1 := j.2
          change (pref ++ [r])[j.1]'(by omega) = if hj : j.1 < pref.length then pref[j.1] else r
          by_cases hj : j.1 < pref.length
          · rw [dite_eq_left hj, List.getElem_append_left hj]
          · rw [dite_eq_right hj, List.getElem_append_right (Nat.not_lt.mp hj)]
            simp [show j.1 - pref.length = 0 by omega]
        · have hj : j.1 < decs.length := by have := j.2; dsimp at this; omega
          have hj' : j.1 < (decs ++ [d]).length := lt_trans hj (by simp)
          change (decs ++ [d])[j.1]'hj' = decs[j.1]'hj; exact List.getElem_append_left hj
    simp_rw [hstep]; rw [← Finset.mul_sum, A.sum_stepProb_eq_one]; simp [toSeqFlow_apply, mkSeqVar]

end BehavioralOnlineAlg

section ForwardGamePayoff
variable {Req Dec : Type*} [MeasurableSpace Req] [MeasurableSpace Dec]
  [DecidableEq Req] [Fintype Dec] [DecidableEq Dec] [MeasurableSingletonClass Dec]

/-- For every non-empty `I ∈ S`, `G.expectedPayoff A I` equals the terminal linear form
`((seqPayoffMatrix G S)ᵀ *ᵥ A.toSeqFlow S) ⟨I, hI⟩`. -/
theorem RequestAnswerGame.expectedPayoff_eq_seqPayoffMatrix_mulVec
    (G : RequestAnswerGame Req Dec) (A : BehavioralOnlineAlg Req Dec)
    {S : Finset (List Req)} {I : List Req} (hI : I ∈ S) (hne : I ≠ []) :
    G.expectedPayoff A I = ((seqPayoffMatrix G S)ᵀ *ᵥ A.toSeqFlow S) ⟨I, hI⟩ := by
  rw [seqPayoffMatrix_transpose_mulVec_apply G (A.toSeqFlow S) hI hne,
    G.expectedPayoff_eq_sum_prod A I]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [BehavioralOnlineAlg.toSeqFlow_apply, mkSeqVar, A.realizationWeight_ofFn I D, mul_comm]

/-- For every behavioral online algorithm `A`, the restricted randomized worst-case payoff on `S`
equals `advBestResponseVal (seqPayoffMatrix G S) (A.toSeqFlow S)`. -/
theorem RequestAnswerGame.randWorstCase_restrict_eq_advBestResponseVal
    (G : RequestAnswerGame Req Dec) (A : BehavioralOnlineAlg Req Dec)
    {S : Finset (List Req)} (hS : S.Nonempty) (hne : ∀ I ∈ S, I ≠ []) :
    let _ : Nonempty S := hS.to_subtype
    (G.restrict (S : Set (List Req))).randWorstCase A =
      advBestResponseVal (seqPayoffMatrix G S) (A.toSeqFlow S) := by
  let _ : Nonempty S := hS.to_subtype
  obtain ⟨⟨I₀, hI₀⟩, -, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun I : S ↦ ((seqPayoffMatrix G S)ᵀ *ᵥ A.toSeqFlow S) I)
  have hGreatest : IsGreatest
      ((fun I ↦ (G.restrict (S : Set (List Req))).expectedPayoff A I) '' (S : Set (List Req)))
      (advBestResponseVal (seqPayoffMatrix G S) (A.toSeqFlow S)) := by
    refine ⟨⟨I₀, hI₀, ?_⟩, ?_⟩
    · dsimp only; rw [RequestAnswerGame.expectedPayoff_restrict,
        G.expectedPayoff_eq_seqPayoffMatrix_mulVec A hI₀ (hne I₀ hI₀), advBestResponseVal_def, hmax]
    · rintro _ ⟨I, hI, rfl⟩; dsimp only; rw [RequestAnswerGame.expectedPayoff_restrict,
        G.expectedPayoff_eq_seqPayoffMatrix_mulVec A hI (hne I hI)]
      exact le_advBestResponseVal (seqPayoffMatrix G S) (A.toSeqFlow S) ⟨I, hI⟩
  exact hGreatest.csSup_eq

end ForwardGamePayoff

/-! #### Converse Bridge: Sequence-Form Flow to Behavioral Online Algorithm -/

/-- Stepwise conditional probability weight `p(pref, decs, r, d)` induced by `x`. -/
noncomputable def seqCondStepWeight {Req Dec : Type*}
    [DecidableEq Req] [Fintype Dec] [DecidableEq Dec]
    (S : Finset (List Req)) (x : SeqVar S Dec → ℝ)
    (q : (List Req × List Dec) × Req) (d : Dec) : ℝ :=
  if hlen : q.1.2.length = q.1.1.length then
    if hpr : q.1.1 ++ [q.2] ∈ nonemptyPrefixes S then
      if hnil : q.1.1 = [] then x (mkSeqVar [q.2] [d] (by simpa [hnil] using hpr) rfl)
      else
        let hp : q.1.1 ∈ nonemptyPrefixes S := mem_nonemptyPrefixes_of_prefix hpr ⟨[q.2], rfl⟩ hnil
        let denom := x (mkSeqVar q.1.1 q.1.2 hp hlen)
        if 0 < denom then
          x (mkSeqVar (q.1.1 ++ [q.2]) (q.1.2 ++ [d]) hpr (by simp [hlen])) / denom
        else (1 : ℝ) / (Fintype.card Dec : ℝ)
    else (1 : ℝ) / (Fintype.card Dec : ℝ)
  else (1 : ℝ) / (Fintype.card Dec : ℝ)

private theorem seqCondStepWeight_nonneg_and_sum_eq_one {Req Dec : Type*}
    [DecidableEq Req] [Fintype Dec] [DecidableEq Dec] [Nonempty Dec]
    {S : Finset (List Req)} {x : SeqVar S Dec → ℝ}
    (hx : IsSequenceFlow (seqFlowMatrix S Dec) (seqFlowRhs S Dec) x)
    (q : (List Req × List Dec) × Req) :
    (∀ d : Dec, 0 ≤ seqCondStepWeight S x q d) ∧ ∑ d : Dec, seqCondStepWeight S x q d = 1 := by
  obtain ⟨hroot, hcont, hx0⟩ := isSequenceFlow_seqFlowMatrix_iff.mp hx
  have hunif : (∀ _ : Dec, 0 ≤ (1 : ℝ) / (Fintype.card Dec : ℝ)) ∧
      ∑ _ : Dec, (1 : ℝ) / (Fintype.card Dec : ℝ) = 1 := by
    refine ⟨fun _ ↦ by positivity, ?_⟩
    have hc : (Fintype.card Dec : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hc]
  dsimp [seqCondStepWeight]; split_ifs with hlen hpr hnil hpos
  · exact ⟨fun _ ↦ hx0 _, hroot q.2 (by simpa [hnil] using hpr)⟩
  · have hp : q.1.1 ∈ nonemptyPrefixes S := mem_nonemptyPrefixes_of_prefix hpr ⟨[q.2], rfl⟩ hnil
    exact ⟨fun _ ↦ div_nonneg (hx0 _) hpos.le,
      by rw [← Finset.sum_div, hcont q.1.1 q.1.2 q.2 hp hlen hpr, div_self hpos.ne']⟩
  all_goals exact hunif

private theorem measurableSet_historyTriple_eq {Req Dec : Type*}
    [MeasurableSpace Req] [MeasurableSpace Dec]
    [MeasurableSingletonClass Req] [MeasurableSingletonClass Dec]
    (i : ℕ) (q : (List Req × List Dec) × Req) :
    MeasurableSet {h : StepHistory Req Dec i | ((h.prevReqs, h.prevDecs), h.currReq) = q} := by
  rcases q with ⟨⟨pref, decs⟩, r⟩; by_cases hlen : pref.length = i ∧ decs.length = i
  · have hEq : {h : StepHistory Req Dec i | ((h.prevReqs, h.prevDecs), h.currReq) =
          ((pref, decs), r)} =
        (⋂ j : Fin i, {h : StepHistory Req Dec i | h.1 j.castSucc = pref[j.1]'(by omega)}) ∩
        (⋂ j : Fin i, {h : StepHistory Req Dec i | h.2 j = decs[j.1]'(by omega)}) ∩
        {h : StepHistory Req Dec i | h.1 (Fin.last i) = r} := by
      ext h; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Prod.mk.injEq]
      refine ⟨fun ⟨⟨hp, hd⟩, hr⟩ ↦ ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, hr⟩,
        fun ⟨⟨hp, hd⟩, hr⟩ ↦ ⟨⟨?_, ?_⟩, hr⟩⟩
      · simpa [StepHistory.prevReqs_def] using
          (show h.prevReqs[j.1]'(by simp) = pref[j.1]'(by omega) by simp [hp])
      · simpa [StepHistory.prevDecs_def] using
          (show h.prevDecs[j.1]'(by simp) = decs[j.1]'(by omega) by simp [hd])
      · rw [StepHistory.prevReqs_def]; apply List.ext_getElem; · simp [hlen.1]
        · intro k hk₁ _; simp only [List.getElem_ofFn]; exact hp ⟨k, by simpa using hk₁⟩
      · rw [StepHistory.prevDecs_def]; apply List.ext_getElem; · simp [hlen.2]
        · intro k hk₁ _; simp only [List.getElem_ofFn]; exact hd ⟨k, by simpa using hk₁⟩
    rw [hEq]
    refine ((MeasurableSet.iInter fun j ↦ ?_).inter (MeasurableSet.iInter fun j ↦ ?_)).inter ?_
    · exact ((measurable_pi_apply j.castSucc).comp measurable_fst) (measurableSet_singleton _)
    · exact ((measurable_pi_apply j).comp measurable_snd) (measurableSet_singleton _)
    · exact ((measurable_pi_apply (Fin.last i)).comp measurable_fst) (measurableSet_singleton _)
  · have hEmpty : {h : StepHistory Req Dec i | ((h.prevReqs, h.prevDecs), h.currReq) =
        ((pref, decs), r)} = ∅ := by
      ext h; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Prod.mk.injEq]
      rintro ⟨⟨hp, hd⟩, -⟩; exact hlen ⟨by rw [← hp, StepHistory.prevReqs_length],
        by rw [← hd, StepHistory.prevDecs_length]⟩
    rw [hEmpty]; exact MeasurableSet.empty

private theorem triple_stepHistoryAt_append {Req Dec : Type*}
    (pref : List Req) (decs : List Dec) (hlen : decs.length = pref.length) (r : Req) (d : Dec) :
    (((stepHistoryAt (pref ++ [r]) (decs ++ [d]) (by simp [hlen]) ⟨pref.length, by simp⟩).prevReqs,
      (stepHistoryAt (pref ++ [r]) (decs ++ [d]) (by simp [hlen]) ⟨pref.length, by simp⟩).prevDecs),
     (stepHistoryAt (pref ++ [r]) (decs ++ [d]) (by simp [hlen]) ⟨pref.length, by simp⟩).currReq) =
      ((pref, decs), r) := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · rw [StepHistory.prevReqs_def]; apply List.ext_getElem; · simp
    · intro k _ hk₂; dsimp at hk₂; rw [List.getElem_ofFn]
      have hk' : k < (pref ++ [r]).length := by rw [List.length_append]; simp; omega
      change (pref ++ [r])[k]'hk' = pref[k]'hk₂; exact List.getElem_append_left hk₂
  · rw [StepHistory.prevDecs_def]; apply List.ext_getElem; · simp [hlen]
    · intro k _ hk₂; dsimp at hk₂; rw [List.getElem_ofFn]
      have hk' : k < (decs ++ [d]).length := by rw [List.length_append]; simp; omega
      change (decs ++ [d])[k]'hk' = decs[k]'hk₂; exact List.getElem_append_left hk₂
  · rw [StepHistory.currReq_def]; change (pref ++ [r])[pref.length]'(by simp) = r
    rw [List.getElem_append_right le_rfl]; simp

section ConverseBridge
variable {Req Dec : Type*} [MeasurableSpace Req] [MeasurableSpace Dec]
  [MeasurableSingletonClass Req] [MeasurableSingletonClass Dec]
  [DecidableEq Req] [Fintype Dec] [DecidableEq Dec]

private theorem measurable_seqCondStepWeight
    (S : Finset (List Req)) (x : SeqVar S Dec → ℝ) (i : ℕ) (d : Dec) :
    Measurable (fun h : StepHistory Req Dec i ↦
      seqCondStepWeight S x ((h.prevReqs, h.prevDecs), h.currReq) d) := by
  let F : Finset ((List Req × List Dec) × Req) :=
    (((nonemptyPrefixes S).image List.dropLast) ×ˢ (decLists Dec i)) ×ˢ (S.biUnion List.toFinset)
  let c₀ : ℝ := (1 : ℝ) / (Fintype.card Dec : ℝ)
  have hout : ∀ h : StepHistory Req Dec i, ((h.prevReqs, h.prevDecs), h.currReq) ∉ F →
      seqCondStepWeight S x ((h.prevReqs, h.prevDecs), h.currReq) d = c₀ := by
    intro h hnot; have hnot_pr : h.prevReqs ++ [h.currReq] ∉ nonemptyPrefixes S := fun hpr ↦ by
      apply hnot; simp only [F, Finset.mem_product, Finset.mem_image, mem_decLists,
        Finset.mem_biUnion, List.mem_toFinset]
      obtain ⟨⟨I, hI, rest, hIeq⟩, -⟩ := mem_nonemptyPrefixes.mp hpr
      exact ⟨⟨⟨h.prevReqs ++ [h.currReq], hpr, List.dropLast_concat⟩, h.prevDecs_length⟩,
        ⟨I, hI, by rw [← hIeq]; simp⟩⟩
    by_cases hlen : h.prevDecs.length = h.prevReqs.length <;>
      simp [seqCondStepWeight, hlen, hnot_pr, c₀]
  have hfun : (fun h : StepHistory Req Dec i ↦
        seqCondStepWeight S x ((h.prevReqs, h.prevDecs), h.currReq) d) =
      fun h ↦ c₀ + ∑ q ∈ F,
        ({h' : StepHistory Req Dec i | ((h'.prevReqs, h'.prevDecs), h'.currReq) = q}).indicator
          (fun _ ↦ seqCondStepWeight S x q d - c₀) h := by
    funext h; by_cases hmem : ((h.prevReqs, h.prevDecs), h.currReq) ∈ F
    · rw [Finset.sum_eq_single ((h.prevReqs, h.prevDecs), h.currReq)]
      · simp [Set.indicator_of_mem]
      · intro q _ hne; exact Set.indicator_of_notMem (by simp [hne.symm]) _
      · intro habs; exact False.elim (habs hmem)
    · rw [Finset.sum_eq_zero]
      · rw [add_zero]; exact hout h hmem
      · intro q hq
        have hne : ((h.prevReqs, h.prevDecs), h.currReq) ≠ q := fun hEq ↦ hmem (hEq ▸ hq)
        exact Set.indicator_of_notMem (by simp [hne]) _
  rw [hfun]; exact measurable_const.add (Finset.measurable_sum F fun q _ ↦
    measurable_const.indicator (measurableSet_historyTriple_eq i q))

variable [Nonempty Dec]

/-- Behavioral online algorithm reconstructed from `x : SeqVar S Dec → ℝ` by conditional
categorical sampling on `SamplePoint` via `Fintype.equivFin Dec`. -/
noncomputable def algOfSeqFlow (S : Finset (List Req)) (x : SeqVar S Dec → ℝ) :
    BehavioralOnlineAlg Req Dec :=
  let m := Fintype.card Dec; let _ : NeZero m := ⟨Fintype.card_ne_zero⟩
  let eDec : Dec ≃ Fin m := Fintype.equivFin Dec
  { step := fun _ p ↦ eDec.symm (sampleFin m
      (fun j ↦ seqCondStepWeight S x ((p.1.prevReqs, p.1.prevDecs), p.1.currReq) (eDec.symm j)) p.2)
    measurable_step := fun i ↦ by
      exact (measurable_of_finite eDec.symm).comp (measurable_sampleFin_joint _
        (fun j ↦ measurable_seqCondStepWeight S x i (eDec.symm j))) }

/-- Step probability of `algOfSeqFlow S x` equals `seqCondStepWeight` whenever `x` is feasible. -/
theorem algOfSeqFlow_stepProb {S : Finset (List Req)} {x : SeqVar S Dec → ℝ}
    (hx : IsSequenceFlow (seqFlowMatrix S Dec) (seqFlowRhs S Dec) x)
    (i : ℕ) (h : StepHistory Req Dec i) (d : Dec) :
    (algOfSeqFlow S x).stepProb i h d =
      seqCondStepWeight S x ((h.prevReqs, h.prevDecs), h.currReq) d := by
  let m := Fintype.card Dec; let _ : NeZero m := ⟨Fintype.card_ne_zero⟩
  let eDec : Dec ≃ Fin m := Fintype.equivFin Dec
  let p : Fin m → ℝ :=
    fun j ↦ seqCondStepWeight S x ((h.prevReqs, h.prevDecs), h.currReq) (eDec.symm j)
  obtain ⟨hp0, hp1⟩ :=
    seqCondStepWeight_nonneg_and_sum_eq_one hx ((h.prevReqs, h.prevDecs), h.currReq)
  have hp_sum : ∑ j : Fin m, p j = 1 := by
    simpa [p] using (Equiv.sum_comp eDec.symm
      (fun d' ↦ seqCondStepWeight S x ((h.prevReqs, h.prevDecs), h.currReq) d')).trans hp1
  have hset : {ω : SamplePoint | (algOfSeqFlow S x).step i (h, ω) = d} =
      {ω : SamplePoint | sampleFin m p ω = eDec d} := by ext ω; exact eDec.symm_apply_eq
  rw [BehavioralOnlineAlg.stepProb_def, hset,
    samplePointMeasure_real_sampleFin p (fun _ ↦ hp0 _) hp_sum (eDec d)]; simp [p]

/-- **Exact realization-plan recovery**: for every feasible sequence flow `x`, `(algOfSeqFlow S
x).toSeqFlow S = x`. -/
@[grind =] theorem algOfSeqFlow_toSeqFlow {S : Finset (List Req)} {x : SeqVar S Dec → ℝ}
    (hx : IsSequenceFlow (seqFlowMatrix S Dec) (seqFlowRhs S Dec) x) :
    (algOfSeqFlow S x).toSeqFlow S = x := by
  obtain ⟨_, hcont, hx0⟩ := isSequenceFlow_seqFlowMatrix_iff.mp hx; ext v
  refine seqVar_induction (fun w ↦ (algOfSeqFlow S x).toSeqFlow S w = x w)
    (fun r d hr ↦ ?_) (fun pref decs r d hp hlen hpr ih ↦ ?_) v
  · rw [BehavioralOnlineAlg.toSeqFlow_apply,
      show (mkSeqVar [r] [d] hr rfl).1 = ([] ++ [r], [] ++ [d]) from rfl,
      (algOfSeqFlow S x).realizationWeight_append_singleton [] [] rfl r d,
      BehavioralOnlineAlg.realizationWeight_nil, one_mul, algOfSeqFlow_stepProb hx,
      triple_stepHistoryAt_append ([] : List Req) ([] : List Dec) rfl r d]
    simp [seqCondStepWeight, hr]
  · rw [BehavioralOnlineAlg.toSeqFlow_apply,
      show (mkSeqVar pref decs hp hlen).1 = (pref, decs) from rfl] at ih
    rw [BehavioralOnlineAlg.toSeqFlow_apply,
      show (mkSeqVar (pref ++ [r]) (decs ++ [d]) hpr (by simp [hlen])).1 =
        (pref ++ [r], decs ++ [d]) from rfl,
      (algOfSeqFlow S x).realizationWeight_append_singleton pref decs hlen r d, ih,
      algOfSeqFlow_stepProb hx, triple_stepHistoryAt_append pref decs hlen r d]
    have hne : pref ≠ [] := (mem_nonemptyPrefixes.mp hp).2
    dsimp [seqCondStepWeight]; rw [dite_eq_left hlen, dite_eq_left hpr, dite_eq_right hne]
    by_cases hpos : 0 < x (mkSeqVar pref decs hp hlen)
    · rw [ite_eq_left hpos, mul_div_cancel₀ _ hpos.ne']
    · rw [ite_eq_right hpos]
      have hzero : x (mkSeqVar pref decs hp hlen) = 0 := le_antisymm (not_lt.mp hpos) (hx0 _)
      have hsum0 : ∑ d' : Dec,
          x (mkSeqVar (pref ++ [r]) (decs ++ [d']) hpr (by simp [hlen])) = 0 :=
        (hcont pref decs r hp hlen hpr).trans hzero
      have hd0 : x (mkSeqVar (pref ++ [r]) (decs ++ [d]) hpr (by simp [hlen])) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (f := fun d' ↦ x (mkSeqVar (pref ++ [r]) (decs ++ [d']) hpr (by simp [hlen])))
          fun _ _ ↦ hx0 _).mp hsum0 d (Finset.mem_univ d)
      rw [hzero, zero_mul, hd0]

/-- Expected payoff of `algOfSeqFlow S x` on any non-empty `I ∈ S` equals the terminal linear
combination `∑_D G.payoff I (List.ofFn D) * x(I, List.ofFn D)`. -/
theorem RequestAnswerGame.expectedPayoff_algOfSeqFlow_eq
    (G : RequestAnswerGame Req Dec) {S : Finset (List Req)} {x : SeqVar S Dec → ℝ}
    (hx : IsSequenceFlow (seqFlowMatrix S Dec) (seqFlowRhs S Dec) x)
    {I : List Req} (hI : I ∈ S) (hne : I ≠ []) :
    G.expectedPayoff (algOfSeqFlow S x) I =
      ∑ D : Fin I.length → Dec, G.payoff I (List.ofFn D) *
        x (mkSeqVar I (List.ofFn D) (mem_nonemptyPrefixes_of_mem hI hne) List.length_ofFn) := by
  rw [G.expectedPayoff_eq_seqPayoffMatrix_mulVec (algOfSeqFlow S x) hI hne,
    algOfSeqFlow_toSeqFlow hx, seqPayoffMatrix_transpose_mulVec_apply G x hI hne]

end ConverseBridge

section GameValueBridge
variable {Req Dec : Type*} [MeasurableSpace Req] [MeasurableSpace Dec]
  [DecidableEq Req] [Fintype Dec] [DecidableEq Dec] [Nonempty Dec] [MeasurableSingletonClass Dec]

/-- Existence of primal optimal `(u*, x*)` and dual optimal `(y*, v*)` for the sequence-form LP of
a finite non-empty subset `S`. -/
theorem RequestAnswerGame.exists_seqLPOptimal_of_finset
    (G : RequestAnswerGame Req Dec) {S : Finset (List Req)} (hS : S.Nonempty) :
    let _ : Nonempty S := hS.to_subtype
    ∃ (u : ℝ) (x : SeqVar S Dec → ℝ) (y : S → ℝ) (v : SeqFlowRow S Dec → ℝ),
      IsSeqLPPrimalOptimal (seqFlowMatrix S Dec) (seqFlowRhs S Dec) (seqPayoffMatrix G S) u x ∧
      IsSeqLPDualOptimal (seqFlowMatrix S Dec) (seqFlowRhs S Dec) (seqPayoffMatrix G S) y v ∧
      u = seqFlowRhs S Dec ⬝ᵥ v := by
  let _ : Nonempty S := hS.to_subtype
  let A₀ : BehavioralOnlineAlg Req Dec :=
    ⟨fun _ _ ↦ Classical.arbitrary Dec, fun _ ↦ measurable_const⟩
  exact seqLP_strong_duality_of_flow_bounded (seqPayoffMatrix G S)
    ⟨A₀.toSeqFlow S, A₀.toSeqFlow_isSequenceFlow S⟩ (fun _ hx v ↦ seqFlow_le_one hx v)

/-- **Exact game-value equivalence on finite subsets**: `(G.restrict S).randGameValue` equals the
minimum objective value of the sequence-form LP over `S`, attained by `algOfSeqFlow S x*`. -/
theorem RequestAnswerGame.randGameValue_restrict_eq_seqLP [MeasurableSingletonClass Req]
    (G : RequestAnswerGame Req Dec) {S : Finset (List Req)}
    (hS : S.Nonempty) (hne : ∀ I ∈ S, I ≠ []) :
    let _ : Nonempty S := hS.to_subtype
    ∃ (u : ℝ) (x : SeqVar S Dec → ℝ),
      IsSeqLPPrimalOptimal (seqFlowMatrix S Dec) (seqFlowRhs S Dec) (seqPayoffMatrix G S) u x ∧
      (G.restrict (S : Set (List Req))).randWorstCase (algOfSeqFlow S x) = u ∧
      (G.restrict (S : Set (List Req))).randGameValue = u ∧
      sInf {u' : ℝ | ∃ x', IsSeqLPPrimalFeasible (seqFlowMatrix S Dec) (seqFlowRhs S Dec)
        (seqPayoffMatrix G S) u' x'} = u := by
  let _ : Nonempty S := hS.to_subtype
  obtain ⟨u, x, -, -, hpOpt, -, -⟩ := G.exists_seqLPOptimal_of_finset hS
  obtain ⟨hxFlow, huSup, _⟩ := isSeqLPPrimalOptimal_iff_minimax.mp hpOpt
  rw [sSup_seqExpectedPayoff_eq_advBestResponseVal] at huSup
  have hAttain : (G.restrict (S : Set (List Req))).randWorstCase (algOfSeqFlow S x) = u := by
    rw [G.randWorstCase_restrict_eq_advBestResponseVal (algOfSeqFlow S x) hS hne,
      algOfSeqFlow_toSeqFlow hxFlow, ← huSup]
  have hLeastGame : IsLeast (Set.range (G.restrict (S : Set (List Req))).randWorstCase) u :=
    ⟨⟨algOfSeqFlow S x, hAttain⟩, by
      rintro _ ⟨A, rfl⟩; rw [G.randWorstCase_restrict_eq_advBestResponseVal A hS hne]
      exact hpOpt.2 _ (A.toSeqFlow S)
        ((A.toSeqFlow_isSequenceFlow S).isSeqLPPrimalFeasible_advBestResponseVal _)⟩
  have hLeastLP : IsLeast {u' : ℝ | ∃ x', IsSeqLPPrimalFeasible (seqFlowMatrix S Dec)
      (seqFlowRhs S Dec) (seqPayoffMatrix G S) u' x'} u :=
    ⟨⟨x, hpOpt.1⟩, fun _ ⟨x', hx'⟩ ↦ hpOpt.2 _ x' hx'⟩
  exact ⟨u, x, hpOpt, hAttain, hLeastGame.csInf_eq, hLeastLP.csInf_eq⟩

/-- **Sound sequence-form LP lower bound on `G.randGameValue`**: when `(S : Set (List Req)) ⊆
G.instances` and expected payoffs of `G` are bounded above, the sequence-form LP optimal value on
`S` is a sound lower bound on `G.randGameValue`. -/
theorem RequestAnswerGame.seqLP_le_randGameValue
    (G : RequestAnswerGame Req Dec) {S : Finset (List Req)}
    (hS : S.Nonempty) (hne : ∀ I ∈ S, I ≠ []) (hsub : (S : Set (List Req)) ⊆ G.instances)
    (hbdd : ∀ A : BehavioralOnlineAlg Req Dec,
      BddAbove ((fun I ↦ G.expectedPayoff A I) '' G.instances)) :
    let _ : Nonempty S := hS.to_subtype
    ∃ (u : ℝ) (x : SeqVar S Dec → ℝ) (y : S → ℝ) (v : SeqFlowRow S Dec → ℝ),
      IsSeqLPPrimalOptimal (seqFlowMatrix S Dec) (seqFlowRhs S Dec) (seqPayoffMatrix G S) u x ∧
      IsSeqLPDualOptimal (seqFlowMatrix S Dec) (seqFlowRhs S Dec) (seqPayoffMatrix G S) y v ∧
      u = seqFlowRhs S Dec ⬝ᵥ v ∧ u ≤ G.randGameValue := by
  let _ : Nonempty S := hS.to_subtype
  obtain ⟨u, x, y, v, hpOpt, hdOpt, heq⟩ := G.exists_seqLPOptimal_of_finset hS
  refine ⟨u, x, y, v, hpOpt, hdOpt, heq, ?_⟩
  let A₀ : BehavioralOnlineAlg Req Dec :=
    ⟨fun _ _ ↦ Classical.arbitrary Dec, fun _ ↦ measurable_const⟩
  refine le_csInf ⟨G.randWorstCase A₀, A₀, rfl⟩ ?_; rintro _ ⟨A, rfl⟩
  have hle_S : u ≤ (G.restrict (S : Set (List Req))).randWorstCase A := by
    rw [G.randWorstCase_restrict_eq_advBestResponseVal A hS hne]
    exact hpOpt.2 _ (A.toSeqFlow S)
      ((A.toSeqFlow_isSequenceFlow S).isSeqLPPrimalFeasible_advBestResponseVal _)
  exact hle_S.trans (G.randWorstCase_restrict_le (Finset.coe_nonempty.mpr hS) hsub A (hbdd A))

end GameValueBridge
end RealizationPlanBridge

/-! ### Skiing vs. Hot Chocolate Game: Deterministic Tree and Randomized Sequence-Form LP -/

section SkiingGame

/-- Pure deterministic strategy `(d₁, d₂_S, d₂_C)` (`true` = Skiing, `false` = Hot Chocolate). -/
abbrev SkiPureStrategy : Type := Bool × Bool × Bool
/-- Two-day weather sequence `(w₁, w₂)` (`true` = Snow, `false` = Clear). -/
abbrev SkiWeatherSeq : Type := Bool × Bool

/-- Day-1 unhappiness cost in the Skiing vs. Hot Chocolate game. -/
def skiingDay1Cost (d₁ w₁ : Bool) : ℝ := match d₁, w₁ with
  | true, true => 1 | true, false => -2 | false, true => -1 | false, false => 1
/-- Day-2 unhappiness cost in the Skiing game (including `-3` fresh-snow bonus). -/
def skiingDay2Cost (w₁ d₂ w₂ : Bool) : ℝ := match d₂, w₂ with
  | true, true => 1 | true, false => if w₁ then -3 else -2 | false, true => -1 | false, false => 1
/-- Total two-day unhappiness payoff of deterministic strategy `s` against weather sequence `w`. -/
def skiingDetPayoff (s : SkiPureStrategy) (w : SkiWeatherSeq) : ℝ :=
  skiingDay1Cost s.1 w.1 + skiingDay2Cost w.1 (if w.1 then s.2.1 else s.2.2) w.2
/-- Worst-case deterministic payoff `max_w skiingDetPayoff s w` of pure strategy `s`. -/
noncomputable def skiingDetWorstCase (s : SkiPureStrategy) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (skiingDetPayoff s)
/-- Deterministic minimax value `min_s max_w skiingDetPayoff s w` of the Skiing game tree. -/
noncomputable def skiingDetMinimaxValue : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty skiingDetWorstCase

/-- Every one of the 8 pure algorithm strategies in the Skiing game has worst-case payoff `2`. -/
theorem skiingDetWorstCase_eq_two (s : SkiPureStrategy) : skiingDetWorstCase s = 2 := by
  rcases s with ⟨d₁, d₂S, d₂C⟩; refine le_antisymm ?_ ?_
  · rw [skiingDetWorstCase, Finset.sup'_le_iff]; rintro ⟨w₁, w₂⟩ _
    cases d₁ <;> cases d₂S <;> cases d₂C <;> cases w₁ <;> cases w₂ <;>
      norm_num [skiingDetPayoff, skiingDay1Cost, skiingDay2Cost]
  · let w₀ : SkiWeatherSeq := if d₁ then (true, d₂S) else (false, d₂C)
    refine le_trans ?_ (Finset.le_sup' (skiingDetPayoff (d₁, d₂S, d₂C)) (Finset.mem_univ w₀))
    dsimp [w₀]; cases d₁ <;> cases d₂S <;> cases d₂C <;>
      norm_num [skiingDetPayoff, skiingDay1Cost, skiingDay2Cost]

/-- The deterministic minimax value of the Skiing vs. Hot Chocolate game is `2`. -/
@[simp, grind =] theorem skiingDetMinimax_eq_two : skiingDetMinimaxValue = 2 := by
  rw [skiingDetMinimaxValue]; simp [skiingDetWorstCase_eq_two]

/-- The `5 × 10` sequence-form flow constraint matrix `E` of the Skiing vs. Hot Chocolate game. -/
def skiingFlowMatrix : Matrix (Fin 5) (Fin 10) ℝ :=
  Matrix.of ![![1, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![-1, 1, 1, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 0, 0, 1, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 1, 1, 0, 0],
    ![0, 0, 0, 0, 0, -1, 0, 0, 1, 1]]
/-- Right-hand side vector `e = (1, 0, 0, 0, 0)ᵀ` for `skiingFlowMatrix`. -/
def skiingFlowRhs : Fin 5 → ℝ := ![1, 0, 0, 0, 0]
/-- The `10 × 4` sequence-form payoff matrix `C` of the Skiing vs. Hot Chocolate game. -/
def skiingPayoffMatrix : Matrix (Fin 10) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, 0, 0], ![2, -2, 0, 0], ![0, 2, 0, 0], ![0, 0, -1, -4], ![0, 0, -3, -1],
    ![0, 0, 0, 0], ![0, -4, 0, 0], ![-2, 0, 0, 0], ![0, 0, 2, -1], ![0, 0, 0, 2]]

/-- Embedding of pure strategies `s : SkiPureStrategy` as `{0, 1}` flows in `Fin 10 → ℝ`. -/
def skiingPureFlow (s : SkiPureStrategy) : Fin 10 → ℝ :=
  if s.1 then
    ![1, if s.2.1 then 1 else 0, if s.2.1 then 0 else 1,
      if s.2.2 then 1 else 0, if s.2.2 then 0 else 1, 0, 0, 0, 0, 0]
  else
    ![0, 0, 0, 0, 0, 1, if s.2.1 then 1 else 0, if s.2.1 then 0 else 1,
      if s.2.2 then 1 else 0, if s.2.2 then 0 else 1]

/-- Enumeration of weather sequences `((S, S), (S, C), (C, S), (C, C))` by `Fin 4`. -/
def skiingWeatherIdx (w : SkiWeatherSeq) : Fin 4 := match w with
  | (true, true) => 0 | (true, false) => 1 | (false, true) => 2 | (false, false) => 3

/-- Every deterministic pure strategy embeds into a valid sequence flow of `skiingFlowMatrix`. -/
theorem skiingPureFlow_isSequenceFlow (s : SkiPureStrategy) :
    IsSequenceFlow skiingFlowMatrix skiingFlowRhs (skiingPureFlow s) := by
  rcases s with ⟨d₁, d₂S, d₂C⟩; refine ⟨funext fun i ↦ ?_, fun j ↦ ?_⟩
  · cases d₁ <;> cases d₂S <;> cases d₂C <;> fin_cases i <;>
      norm_num [skiingFlowMatrix, skiingFlowRhs, skiingPureFlow, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ]
  · cases d₁ <;> cases d₂S <;> cases d₂C <;> fin_cases j <;> norm_num [skiingPureFlow]

/-- Consistency between the deterministic game tree `skiingDetPayoff` and `skiingPayoffMatrix`. -/
theorem skiingPayoffMatrix_pure_eq (s : SkiPureStrategy) (w : SkiWeatherSeq) :
    (skiingPayoffMatrixᵀ *ᵥ skiingPureFlow s) (skiingWeatherIdx w) = skiingDetPayoff s w := by
  rcases s with ⟨d₁, d₂S, d₂C⟩; rcases w with ⟨w₁, w₂⟩
  cases d₁ <;> cases d₂S <;> cases d₂C <;> cases w₁ <;> cases w₂ <;>
    norm_num [skiingPayoffMatrix, skiingPureFlow, skiingWeatherIdx, skiingDetPayoff,
      skiingDay1Cost, skiingDay2Cost, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- Optimal randomized sequence-form flow `x*` of the Skiing vs. Hot Chocolate game. -/
noncomputable def skiingOptimalFlow : Fin 10 → ℝ :=
  ![32 / 75, 1 / 3, 7 / 75, 2 / 5, 2 / 75, 43 / 75, 0, 43 / 75, 0, 43 / 75]
/-- In `skiingOptimalFlow`, 0-indexed coordinates `6` and `8` (`x_7` and `x_9`) vanish. -/
theorem skiingOptimalFlow_zero_coords :
    skiingOptimalFlow 6 = 0 ∧ skiingOptimalFlow 8 = 0 := ⟨rfl, rfl⟩
/-- Optimal adversary weather distribution `y* = (2/5, 1/5, 6/25, 4/25)ᵀ`. -/
noncomputable def skiingOptimalAdv : Fin 4 → ℝ := ![2 / 5, 1 / 5, 6 / 25, 4 / 25]
/-- Optimal dual flow potential `v* = (-12/25, 2/5, -22/25, -4/5, 8/25)ᵀ`. -/
noncomputable def skiingOptimalDualPotential : Fin 5 → ℝ :=
  ![-12 / 25, 2 / 5, -22 / 25, -4 / 5, 8 / 25]

/-- Primal feasibility of `(-12 / 25, skiingOptimalFlow)` for the Skiing sequence-form LP. -/
theorem skiing_isSeqLPPrimalFeasible :
    IsSeqLPPrimalFeasible skiingFlowMatrix skiingFlowRhs skiingPayoffMatrix
      (-12 / 25) skiingOptimalFlow := by
  refine ⟨funext fun i ↦ ?_, fun j ↦ ?_, fun l ↦ ?_⟩
  · fin_cases i <;> norm_num [skiingFlowMatrix, skiingFlowRhs, skiingOptimalFlow, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ]
  · fin_cases j <;> norm_num [skiingPayoffMatrix, skiingOptimalFlow, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ]
  · fin_cases l <;> norm_num [skiingOptimalFlow]

/-- Dual feasibility of `(skiingOptimalAdv, skiingOptimalDualPotential)` for the Skiing LP. -/
theorem skiing_isSeqLPDualFeasible :
    IsSeqLPDualFeasible skiingFlowMatrix skiingPayoffMatrix
      skiingOptimalAdv skiingOptimalDualPotential := by
  refine ⟨⟨by norm_num [skiingOptimalAdv, Fin.sum_univ_succ],
    fun j ↦ by fin_cases j <;> norm_num [skiingOptimalAdv]⟩, fun l ↦ ?_⟩
  fin_cases l <;> norm_num [skiingFlowMatrix, skiingPayoffMatrix, skiingOptimalAdv,
    skiingOptimalDualPotential, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- Dual objective value `skiingFlowRhs ⬝ᵥ skiingOptimalDualPotential = -12 / 25`. -/
@[simp, grind =] theorem skiing_dualObj_eq :
    skiingFlowRhs ⬝ᵥ skiingOptimalDualPotential = -12 / 25 := by
  norm_num [skiingFlowRhs, skiingOptimalDualPotential, dotProduct, Fin.sum_univ_succ]

/-- **Exact primal LP optimality** of `(-12 / 25, skiingOptimalFlow)` for the Skiing game. -/
theorem skiing_isSeqLPPrimalOptimal :
    IsSeqLPPrimalOptimal skiingFlowMatrix skiingFlowRhs skiingPayoffMatrix
      (-12 / 25) skiingOptimalFlow :=
  (isSeqLPPrimalOptimal_and_dualOptimal_of_eq skiing_isSeqLPPrimalFeasible
    skiing_isSeqLPDualFeasible skiing_dualObj_eq.symm).1

/-- **Exact dual LP optimality** of `(skiingOptimalAdv, skiingOptimalDualPotential)`. -/
theorem skiing_isSeqLPDualOptimal :
    IsSeqLPDualOptimal skiingFlowMatrix skiingFlowRhs skiingPayoffMatrix
      skiingOptimalAdv skiingOptimalDualPotential :=
  (isSeqLPPrimalOptimal_and_dualOptimal_of_eq skiing_isSeqLPPrimalFeasible
    skiing_isSeqLPDualFeasible skiing_dualObj_eq.symm).2.1

/-- Every feasible sequence flow of the Skiing game is bounded above by `1`. -/
theorem skiing_flow_le_one {x : Fin 10 → ℝ}
    (hx : IsSequenceFlow skiingFlowMatrix skiingFlowRhs x) (i : Fin 10) : x i ≤ 1 := by
  have hrow := fun r : Fin 5 ↦ congrFun hx.mulVec_eq r
  have h0 := hrow 0; have h1 := hrow 1; have h2 := hrow 2; have h3 := hrow 3; have h4 := hrow 4
  norm_num [skiingFlowMatrix, skiingFlowRhs, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    at h0 h1 h2 h3 h4
  have hx0 := hx.nonneg 0; have hx1 := hx.nonneg 1; have hx2 := hx.nonneg 2
  have hx3 := hx.nonneg 3; have hx4 := hx.nonneg 4; have hx5 := hx.nonneg 5
  have hx6 := hx.nonneg 6; have hx7 := hx.nonneg 7; have hx8 := hx.nonneg 8
  have hx9 := hx.nonneg 9
  fin_cases i <;> norm_num <;> linarith

/-- **Exact minimax and maximin value `-12 / 25` (`= -0.48`)** of the randomized Skiing vs. Hot
Chocolate game, strictly improving upon the deterministic minimax value `2`. -/
theorem skiing_minimax_eq_neg_twelve_div_twenty_five :
    sInf ((fun x : Fin 10 → ℝ ↦
        sSup ((seqExpectedPayoff skiingPayoffMatrix x) '' {y : Fin 4 → ℝ | IsAdversaryDist y})) ''
      {x : Fin 10 → ℝ | IsSequenceFlow skiingFlowMatrix skiingFlowRhs x}) = -12 / 25 ∧
    sSup ((fun y : Fin 4 → ℝ ↦
        sInf ((fun x : Fin 10 → ℝ ↦ seqExpectedPayoff skiingPayoffMatrix x y) ''
          {x : Fin 10 → ℝ | IsSequenceFlow skiingFlowMatrix skiingFlowRhs x})) ''
      {y : Fin 4 → ℝ | IsAdversaryDist y}) = -12 / 25 := by
  obtain ⟨u, _, _, _, hpOpt, _, _, hMinimax, hMaximin⟩ :=
    seqGame_minimax_eq_maximin_of_flow_bounded skiingPayoffMatrix
      ⟨skiingOptimalFlow, skiing_isSeqLPPrimalFeasible.isSequenceFlow⟩
      (fun _ hx i ↦ skiing_flow_le_one hx i)
  have hu : u = -12 / 25 := le_antisymm
    (hpOpt.2 (-12 / 25) skiingOptimalFlow skiing_isSeqLPPrimalFeasible)
    (skiing_isSeqLPPrimalOptimal.2 u _ hpOpt.1)
  rw [hu] at hMinimax hMaximin; exact ⟨hMinimax, hMaximin⟩

end SkiingGame

end Papers.arxiv_2405_19071
