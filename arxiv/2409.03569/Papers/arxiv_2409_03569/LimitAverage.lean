module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Chalupa, Thomas A. Henzinger, Nicolas
   Mazzocchi, N. Ege Saraç, "QuAK: Quantitative Automata Kit", arXiv:2409.03569,
   https://arxiv.org/abs/2409.03569. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03569.KarpBellmanFord
public import Papers.arxiv_2409_03569.OmegaRegular

import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.Nat.Sqrt

/-!
# Constant-Function Reduction for Limit Average Automata

This module formalizes Section 3.2.2 (`ssec:constant`, `main.tex:681-738`) of
*QuAK: Quantitative Automata Kit* (`arXiv:2409.03569`): the 5-step reduction of the constant-
function problem for `LimInfAvg` and `LimSupAvg` automata to universality w.r.t. `1` of a
`LimInf` (co-Büchi) automaton `C`.

## Main definitions

* `QuantAutomaton.constCheckA1`, `constCheckA2`, `constCheckA3`, `constCheckB`, `constCheckC`:
  the five stages `A₁, A₂, A₃, B, C` of the reduction (`main.tex:691-707`).

## Main results

* `eval_constCheckA1_valLimInfAvg`, `eval_constCheckA1_valLimSupAvg` (`main.tex:694`).
* `evalInf_constCheckA2_valLimSupAvg`, `evalInf_constCheckA2_valLimInfAvg` (`main.tex:697`).
* `evalInf_constCheckA3_valLimSupAvg`, `evalInf_constCheckA3_valLimInfAvg`, and
  `constCheckA3_weights_nonneg` (`main.tex:698-700`).
* `eval_constCheckB_valLimInfAvg`, `eval_constCheckB_valLimSupAvg`, and
  `constCheckB_weights_nonpos` (`main.tex:701-704`).
* `eval_constCheckC_lt_one_of_eval_B_lt_zero` (`main.tex:726-727`).
* `exists_nonpositive_B_C_lt_one_and_B_eq_zero`: concrete witness that the pointwise converse
  `C(w) < 1 → B(w) < 0` fails (`main.tex:728`).
* `no_long_ones_run_of_eval_valLimInf_lt_one`: exact `x + y · n` consecutive weight-1 pumping
  lemma on lasso words (`main.tex:731-734`).
* `isConstant_valLimInfAvg_iff_universal_constCheckC` and
  `isConstant_valLimSupAvg_iff_universal_constCheckC`: `A` is constant iff `C` is universal
  w.r.t. `1` (`main.tex:725, 737`).
-/

public section

namespace Papers.arxiv_2409_03569

open Cslib Filter
open scoped BigOperators

namespace QuantAutomaton

variable {α Q : Type*}

/-! ### The five stages `A₁, A₂, A₃, B, C` (`main.tex:691-707`) -/

/-- Stage 1 (`main.tex:692`): shift all transition weights of `A` by `-⊤_A`. -/
noncomputable def constCheckA1 [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) : QuantAutomaton α Q :=
  A.shiftWeights (-A.maxReachableCycleMean)

/-- Stage 2 (`main.tex:695`): negate all transition weights of `A₁` (resolved by `evalInf` with
the dual value function). -/
noncomputable def constCheckA2 [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) : QuantAutomaton α Q :=
  (A.constCheckA1).negWeights

/-- Stage 3 (`main.tex:698`): remove negative transition weights of `A₂` via Johnson's potential
from `Cslib.Algorithms.Lean.BellmanFord`. -/
noncomputable def constCheckA3 [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) : QuantAutomaton α Q := by
  classical
  exact (A.constCheckA2).reweight fun q _ x q' ↦
    if A.Reachable q then x + A.johnsonPotential q - A.johnsonPotential q' else 0

/-- Stage 4 (`main.tex:701`): negate all transition weights of `A₃`, returning to `sup`-resolving
limit-average semantics with non-positive weights. -/
noncomputable def constCheckB [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) : QuantAutomaton α Q :=
  (A.constCheckA3).negWeights

/-- Stage 5 (`main.tex:705-706`): map `0`-weight transitions of `B` to `1` and negative-weight
transitions of `B` to `0`, interpreted as a `LimInf` (co-Büchi) automaton. -/
noncomputable def constCheckC [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) : QuantAutomaton α Q :=
  (A.constCheckB).mapWeights fun x ↦ if x = 0 then 1 else 0

/-! ### Stage semantics and weight-sign invariants (`main.tex:694-704`) -/

/-- Stage 1 equation for `LimInfAvg`: `A₁(w) = A(w) - ⊤_A` (`main.tex:694`). -/
theorem eval_constCheckA1_valLimInfAvg [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) (w : ωSequence α) :
    (A.constCheckA1).eval valLimInfAvg w = A.eval valLimInfAvg w - A.topVal valLimInfAvg := by
  rw [constCheckA1, A.eval_shiftWeights valBounded_valLimInfAvg (-A.maxReachableCycleMean)
    (fun v hv ↦ valLimInfAvg_add_const v hv (-A.maxReachableCycleMean)) w,
    A.topVal_valLimInfAvg_eq_maxReachableCycleMean]
  push_cast
  ring

/-- Stage 1 equation for `LimSupAvg`: `A₁(w) = A(w) - ⊤_A` (`main.tex:694`). -/
theorem eval_constCheckA1_valLimSupAvg [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) (w : ωSequence α) :
    (A.constCheckA1).eval valLimSupAvg w = A.eval valLimSupAvg w - A.topVal valLimSupAvg := by
  rw [constCheckA1, A.eval_shiftWeights valBounded_valLimSupAvg (-A.maxReachableCycleMean)
    (fun v hv ↦ valLimSupAvg_add_const v hv (-A.maxReachableCycleMean)) w,
    A.topVal_valLimSupAvg_eq_maxReachableCycleMean]
  push_cast
  ring

/-- Stage 2 equation for `LimInfAvg` → dual `LimSupAvg`: `A₂(w) = -A₁(w)` (`main.tex:697`). -/
theorem evalInf_constCheckA2_valLimSupAvg [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) (w : ωSequence α) :
    (A.constCheckA2).evalInf valLimSupAvg w = -(A.constCheckA1).eval valLimInfAvg w :=
  (A.constCheckA1).evalInf_negWeights valBounded_valLimInfAvg
    (fun v hv ↦ valLimSupAvg_neg v hv) w

/-- Stage 2 equation for `LimSupAvg` → dual `LimInfAvg`: `A₂(w) = -A₁(w)` (`main.tex:697`). -/
theorem evalInf_constCheckA2_valLimInfAvg [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) (w : ωSequence α) :
    (A.constCheckA2).evalInf valLimInfAvg w = -(A.constCheckA1).eval valLimSupAvg w :=
  (A.constCheckA1).evalInf_negWeights valBounded_valLimSupAvg
    (fun v hv ↦ valLimInfAvg_neg v hv) w

/-- Every transition weight of `A₃` is non-negative (`main.tex:698`). -/
theorem constCheckA3_weights_nonneg [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) {q q' : Q} {a : α} {y : ℚ}
    (h : (y, q') ∈ (A.constCheckA3).delta q a) : 0 ≤ y := by
  classical
  obtain ⟨z, hz, hy⟩ := (mem_reweight_delta A.constCheckA2 _).mp h
  rw [← hy]
  split_ifs with hreach
  · obtain ⟨u, hu, hzu⟩ := (mem_negWeights_delta A.constCheckA1).mp hz
    obtain ⟨x, hx, hxu⟩ := (mem_shiftWeights_delta A (-A.maxReachableCycleMean)).mp hu
    have hineq := A.johnsonPotential_edge_ineq hreach hx
    have hz_eq : z = A.maxReachableCycleMean - x := by linarith
    linarith
  · exact le_rfl

private lemma constCheckA3_telescoping [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) {val : ValFunc} (hb : ValBounded val)
    (htel : ∀ {v₁ v₂ h : ℕ → ℚ} {m₁ M₁ m₂ M₂ mh Mh : ℚ},
      SeqBounded v₁ m₁ M₁ → SeqBounded v₂ m₂ M₂ → SeqBounded h mh Mh →
      (∀ i, v₂ i = v₁ i + (h (i + 1) - h i)) → val v₂ = val v₁)
    (w : ωSequence α) :
    (A.constCheckA3).evalInf val w = (A.constCheckA2).evalInf val w := by
  classical
  have hreach_A₂ : ∀ (ρ : (A.constCheckA2).Run w) (i : ℕ), A.Reachable (ρ.states i) := by
    intro ρ i
    obtain ⟨r, _⟩ := ρ.exists_extractFinRun 0 i
    have hst0 : ρ.states 0 = A.init := by
      simpa [constCheckA2, constCheckA1] using ρ.start
    have hlift : ∀ {q₁ q₂ : Q} {u : List α}, FinRun A.constCheckA2 q₁ u q₂ →
        Nonempty (FinRun A q₁ u q₂) := by
      intro q₁ q₂ u r₀
      induction r₀ with
      | nil q₀ => exact ⟨.nil q₀⟩
      | @cons qa qb qc a' u' z hz _ ih =>
        obtain ⟨rA⟩ := ih
        obtain ⟨u', hu', _⟩ := (mem_negWeights_delta A.constCheckA1).mp hz
        obtain ⟨x, hx, _⟩ := (mem_shiftWeights_delta A (-A.maxReachableCycleMean)).mp hu'
        exact ⟨.cons x hx rA⟩
    obtain ⟨rA⟩ := hlift (r.cast hst0 rfl (by simp : ρ.states (0 + i) = ρ.states i))
    exact reachable_iff.mpr (canReach_iff.mpr ⟨_, ⟨rA⟩⟩)
  let hvals : Finset ℚ := (Finset.univ : Finset Q).image fun q ↦ -A.johnsonPotential q
  have hh_ne : hvals.Nonempty :=
    ⟨-A.johnsonPotential A.init, Finset.mem_image.mpr ⟨A.init, Finset.mem_univ _, rfl⟩⟩
  apply le_antisymm
  · refine (A.constCheckA2).le_evalInf_of_forall_run fun ρ₂ ↦ ?_
    let ρ₃ : (A.constCheckA3).Run w := {
      states := ρ₂.states
      weights := fun i ↦
        ρ₂.weights i + A.johnsonPotential (ρ₂.states i) - A.johnsonPotential (ρ₂.states (i + 1))
      start := by simpa [constCheckA3] using ρ₂.start
      step := fun i ↦ by
        refine (mem_reweight_delta A.constCheckA2 _).mpr ⟨ρ₂.weights i, ρ₂.step i, ?_⟩
        simp only [hreach_A₂ ρ₂ i, ↓reduceIte]
    }
    have hh_bdd : SeqBounded (fun i ↦ -A.johnsonPotential (ρ₂.states i))
        (hvals.min' hh_ne) (hvals.max' hh_ne) := seqBounded_iff.mpr fun i ↦
      ⟨Finset.min'_le hvals _ (Finset.mem_image.mpr ⟨ρ₂.states i, Finset.mem_univ _, rfl⟩),
       Finset.le_max' hvals _ (Finset.mem_image.mpr ⟨ρ₂.states i, Finset.mem_univ _, rfl⟩)⟩
    have hveq : val ρ₃.weights = val ρ₂.weights :=
      htel ((A.constCheckA2).run_seqBounded ρ₂) ((A.constCheckA3).run_seqBounded ρ₃) hh_bdd
        fun i ↦ by simp only [ρ₃]; ring
    rw [← hveq]
    exact (A.constCheckA3).evalInf_le_of_run hb ρ₃
  · refine (A.constCheckA3).le_evalInf_of_forall_run fun ρ₃ ↦ ?_
    have hstep : ∀ i, ∃ x, (x, ρ₃.states (i + 1)) ∈ (A.constCheckA2).delta (ρ₃.states i) (w i) ∧
        (if A.Reachable (ρ₃.states i)
          then x + A.johnsonPotential (ρ₃.states i) - A.johnsonPotential (ρ₃.states (i + 1))
          else 0) = ρ₃.weights i := fun i ↦
      (mem_reweight_delta A.constCheckA2 _).mp (ρ₃.step i)
    let ρ₂ : (A.constCheckA2).Run w := {
      states := ρ₃.states
      weights := fun i ↦ (hstep i).choose
      start := by simpa [constCheckA3] using ρ₃.start
      step := fun i ↦ (hstep i).choose_spec.1
    }
    have hh_bdd : SeqBounded (fun i ↦ -A.johnsonPotential (ρ₃.states i))
        (hvals.min' hh_ne) (hvals.max' hh_ne) := seqBounded_iff.mpr fun i ↦
      ⟨Finset.min'_le hvals _ (Finset.mem_image.mpr ⟨ρ₃.states i, Finset.mem_univ _, rfl⟩),
       Finset.le_max' hvals _ (Finset.mem_image.mpr ⟨ρ₃.states i, Finset.mem_univ _, rfl⟩)⟩
    have hveq : val ρ₃.weights = val ρ₂.weights :=
      htel ((A.constCheckA2).run_seqBounded ρ₂) ((A.constCheckA3).run_seqBounded ρ₃) hh_bdd
        fun i ↦ by
          have hr : A.Reachable (ρ₃.states i) := hreach_A₂ ρ₂ i
          have hw : (if A.Reachable (ρ₃.states i) then ρ₂.weights i +
              A.johnsonPotential (ρ₃.states i) - A.johnsonPotential (ρ₃.states (i + 1))
              else 0) = ρ₃.weights i := (hstep i).choose_spec.2
          rw [ite_eq_left_of_eq_true _ _ (eq_true hr)] at hw
          exact hw.symm.trans (by ring)
    rw [hveq]
    exact (A.constCheckA2).evalInf_le_of_run hb ρ₂

/-- Stage 3 equation for `LimSupAvg`: `A₃(w) = A₂(w)` (`main.tex:700`). -/
theorem evalInf_constCheckA3_valLimSupAvg [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) (w : ωSequence α) :
    (A.constCheckA3).evalInf valLimSupAvg w = (A.constCheckA2).evalInf valLimSupAvg w :=
  A.constCheckA3_telescoping valBounded_valLimSupAvg
    (fun h1 h2 hh ht ↦ valLimSupAvg_eq_of_telescoping h1 h2 hh ht) w

/-- Stage 3 equation for `LimInfAvg`: `A₃(w) = A₂(w)` (`main.tex:700`). -/
theorem evalInf_constCheckA3_valLimInfAvg [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) (w : ωSequence α) :
    (A.constCheckA3).evalInf valLimInfAvg w = (A.constCheckA2).evalInf valLimInfAvg w :=
  A.constCheckA3_telescoping valBounded_valLimInfAvg
    (fun h1 h2 hh ht ↦ valLimInfAvg_eq_of_telescoping h1 h2 hh ht) w

/-- Every transition weight of `B` is non-positive (`main.tex:704`). -/
theorem constCheckB_weights_nonpos [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) {q q' : Q} {a : α} {y : ℚ}
    (h : (y, q') ∈ (A.constCheckB).delta q a) : y ≤ 0 := by
  obtain ⟨x, hx, rfl⟩ := (mem_negWeights_delta A.constCheckA3).mp h
  exact neg_nonpos.mpr (A.constCheckA3_weights_nonneg hx)

/-- Stage 4 equation for `LimInfAvg`: `B(w) = -A₃(w) = A(w) - ⊤_A` (`main.tex:703`). -/
theorem eval_constCheckB_valLimInfAvg [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) (w : ωSequence α) :
    (A.constCheckB).eval valLimInfAvg w = A.eval valLimInfAvg w - A.topVal valLimInfAvg := by
  have h1 : (A.constCheckB).eval valLimInfAvg w = -(A.constCheckA3).evalInf valLimSupAvg w :=
    (A.constCheckA3).eval_negWeights_eq_neg_evalInf valBounded_valLimSupAvg
      (fun v hv ↦ valLimInfAvg_neg v hv) w
  rw [h1, A.evalInf_constCheckA3_valLimSupAvg w, A.evalInf_constCheckA2_valLimSupAvg w, neg_neg,
    A.eval_constCheckA1_valLimInfAvg w]

/-- Stage 4 equation for `LimSupAvg`: `B(w) = -A₃(w) = A(w) - ⊤_A` (`main.tex:703`). -/
theorem eval_constCheckB_valLimSupAvg [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) (w : ωSequence α) :
    (A.constCheckB).eval valLimSupAvg w = A.eval valLimSupAvg w - A.topVal valLimSupAvg := by
  have h1 : (A.constCheckB).eval valLimSupAvg w = -(A.constCheckA3).evalInf valLimInfAvg w :=
    (A.constCheckA3).eval_negWeights_eq_neg_evalInf valBounded_valLimInfAvg
      (fun v hv ↦ valLimSupAvg_neg v hv) w
  rw [h1, A.evalInf_constCheckA3_valLimInfAvg w, A.evalInf_constCheckA2_valLimInfAvg w, neg_neg,
    A.eval_constCheckA1_valLimSupAvg w]

lemma topVal_constCheckB_valLimInfAvg [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) : (A.constCheckB).topVal valLimInfAvg = 0 := by
  apply le_antisymm
  · refine (A.constCheckB).topVal_le_of_forall_eval fun w ↦ ?_
    rw [A.eval_constCheckB_valLimInfAvg w]
    linarith [A.eval_le_topVal valBounded_valLimInfAvg w]
  · obtain ⟨u, v, hv, hinf, _⟩ := A.exists_lasso_eval_eq_maxReachableCycleMean
    have h0 : (A.constCheckB).eval valLimInfAvg (lasso u v hv) = 0 := by
      rw [A.eval_constCheckB_valLimInfAvg, hinf, A.topVal_valLimInfAvg_eq_maxReachableCycleMean]
      ring
    rw [← h0]
    exact (A.constCheckB).eval_le_topVal valBounded_valLimInfAvg (lasso u v hv)

lemma topVal_constCheckB_valLimSupAvg [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) : (A.constCheckB).topVal valLimSupAvg = 0 := by
  apply le_antisymm
  · refine (A.constCheckB).topVal_le_of_forall_eval fun w ↦ ?_
    rw [A.eval_constCheckB_valLimSupAvg w]
    linarith [A.eval_le_topVal valBounded_valLimSupAvg w]
  · obtain ⟨u, v, hv, _, hsup⟩ := A.exists_lasso_eval_eq_maxReachableCycleMean
    have h0 : (A.constCheckB).eval valLimSupAvg (lasso u v hv) = 0 := by
      rw [A.eval_constCheckB_valLimSupAvg, hsup, A.topVal_valLimSupAvg_eq_maxReachableCycleMean]
      ring
    rw [← h0]
    exact (A.constCheckB).eval_le_topVal valBounded_valLimSupAvg (lasso u v hv)

/-- `A` is constant under `LimInfAvg` iff `B` is constant under `LimInfAvg` (`main.tex:724`). -/
theorem isConstant_valLimInfAvg_iff_constCheckB [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) :
    A.IsConstant valLimInfAvg ↔ (A.constCheckB).IsConstant valLimInfAvg := by
  rw [isConstant_iff, isConstant_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c - A.topVal valLimInfAvg, fun w ↦ by rw [A.eval_constCheckB_valLimInfAvg, hc w]⟩
  · rintro ⟨c, hc⟩
    exact ⟨c + A.topVal valLimInfAvg, fun w ↦ by
      have := hc w; rw [A.eval_constCheckB_valLimInfAvg] at this; linarith⟩

/-- `A` is constant under `LimSupAvg` iff `B` is constant under `LimSupAvg` (`main.tex:724`). -/
theorem isConstant_valLimSupAvg_iff_constCheckB [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) :
    A.IsConstant valLimSupAvg ↔ (A.constCheckB).IsConstant valLimSupAvg := by
  rw [isConstant_iff, isConstant_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c - A.topVal valLimSupAvg, fun w ↦ by rw [A.eval_constCheckB_valLimSupAvg, hc w]⟩
  · rintro ⟨c, hc⟩
    exact ⟨c + A.topVal valLimSupAvg, fun w ↦ by
      have := hc w; rw [A.eval_constCheckB_valLimSupAvg] at this; linarith⟩

/-! ### Forward implication (`main.tex:726-727`) and non-converse witness (`main.tex:728`) -/

/-- Forward implication (`main.tex:726-727`): for any automaton `B` and its `0/1` `LimInf`
projection `C = B.mapWeights (if · = 0 then 1 else 0)`, if `B(u) < 0` (under either `LimInfAvg`
or `LimSupAvg`) then `C(u) < 1`. -/
theorem eval_constCheckC_lt_one_of_eval_B_lt_zero [Finite Q] [Finite α] [Nonempty α]
    (B : QuantAutomaton α Q) (u : ωSequence α)
    (hB : B.eval valLimInfAvg u < 0 ∨ B.eval valLimSupAvg u < 0) :
    (B.mapWeights fun x ↦ if x = 0 then 1 else 0).eval valLimInf u < 1 := by
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite α
  let C := B.mapWeights fun x ↦ if x = 0 then 1 else 0
  by_contra hge
  push Not at hge
  obtain ⟨ρC, y, _, hρCeq, huCeq⟩ :=
    C.eval_attained_of_val_mem_weights valLimInf C.valLimInf_run_mem_weights u
  have hy1 : (1 : ℝ) ≤ valLimInf ρC.weights := by rwa [huCeq, ← hρCeq] at hge
  have hev1 : ∀ᶠ i in atTop, (1 : ℝ) ≤ (ρC.weights i : ℝ) :=
    (le_valLimInf_iff_of_finite_range (C.run_weights_mem ρC) 1).mp hy1
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev1
  have hstepB : ∀ i, ∃ x, (x, ρC.states (i + 1)) ∈ B.delta (ρC.states i) (u i) ∧
      (if x = 0 then (1 : ℚ) else 0) = ρC.weights i := fun i ↦
    (mem_mapWeights_delta B _).mp (ρC.step i)
  let ρB : B.Run u := {
    states := ρC.states
    weights := fun i ↦ (hstepB i).choose
    start := by simpa [C] using ρC.start
    step := fun i ↦ (hstepB i).choose_spec.1
  }
  have hzero : ∀ i ≥ N, ρB.weights i = 0 := fun i hi ↦ by
    have h1 : (1 : ℚ) ≤ ρC.weights i := by exact_mod_cast hN i hi
    have hif := (hstepB i).choose_spec.2
    by_contra hne
    change (hstepB i).choose ≠ 0 at hne
    simp only [hne, ↓reduceIte] at hif
    linarith
  have hshift_zero : (fun i ↦ ρB.weights (i + N)) = fun _ ↦ 0 :=
    funext fun i ↦ hzero (i + N) (Nat.le_add_left N i)
  have hinf0 : valLimInfAvg ρB.weights = 0 := by
    have hpi := isPrefixIndep_iff.mp isPrefixIndep_valLimInfAvg ρB.weights B.minWeight B.maxWeight
      (B.run_seqBounded ρB) N
    rw [← hpi, hshift_zero, valLimInfAvg_const]
    norm_num
  have hsup0 : valLimSupAvg ρB.weights = 0 := by
    have hpi := isPrefixIndep_iff.mp isPrefixIndep_valLimSupAvg ρB.weights B.minWeight B.maxWeight
      (B.run_seqBounded ρB) N
    rw [← hpi, hshift_zero, valLimSupAvg_const]
    norm_num
  rcases hB with hlt | hlt
  · exact not_le.mpr hlt (hinf0 ▸ B.le_eval_of_run valBounded_valLimInfAvg ρB)
  · exact not_le.mpr hlt (hsup0 ▸ B.le_eval_of_run valBounded_valLimSupAvg ρB)

/-- Concrete witness for the remark at `main.tex:728`: the pointwise converse `C(w) < 1 → B(w) < 0`
fails — there exists a non-positive deterministic automaton `B` and a word `w` such that `C(w) = 0
< 1` while `B(w) = 0` under both `LimInfAvg` and `LimSupAvg` (taking `w` to visit `-1` at square
indices `k^2`). -/
theorem exists_nonpositive_B_C_lt_one_and_B_eq_zero :
    ∃ (B : QuantAutomaton Bool Unit) (w : ωSequence Bool),
      (∀ q a x q', (x, q') ∈ B.delta q a → x ≤ 0) ∧
      (B.mapWeights fun x ↦ if x = 0 then 1 else 0).eval valLimInf w < 1 ∧
      B.eval valLimInfAvg w = 0 ∧ B.eval valLimSupAvg w = 0 := by
  let B : QuantAutomaton Bool Unit := {
    init := ()
    delta _ a := {(if a then (-1 : ℚ) else 0, ())}
    total _ _ := Finset.singleton_nonempty _
  }
  let w : ωSequence Bool := ωSequence.mk fun n ↦ decide (Nat.sqrt n * Nat.sqrt n = n)
  have hdetB : B.IsDeterministic := isDeterministic_iff.mpr fun _ _ ↦ Finset.card_singleton _
  have hnonpos : ∀ q a x q', (x, q') ∈ B.delta q a → x ≤ 0 := by
    intro q a x q' h
    simp only [B, Finset.mem_singleton, Prod.mk.injEq] at h
    rw [h.1]
    cases a <;> norm_num
  let C := B.mapWeights fun x ↦ if x = 0 then 1 else 0
  have hdetC : C.IsDeterministic := isDeterministic_iff.mpr fun q a ↦ by
    have hdelta : C.delta q a = {(if (if a then (-1 : ℚ) else 0) = 0 then 1 else 0, ())} := by
      ext ⟨y, r⟩
      rw [mem_mapWeights_delta]
      simp only [B, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨x, ⟨rfl, _⟩, rfl⟩; exact ⟨rfl, trivial⟩
      · rintro ⟨rfl, _⟩; exact ⟨_, ⟨rfl, trivial⟩, rfl⟩
    rw [hdelta, Finset.card_singleton]
  let ρB : B.Run w := {
    states := fun _ ↦ ()
    weights := fun n ↦ if w n then -1 else 0
    start := rfl
    step := fun i ↦ by simp [B]
  }
  let ρC : C.Run w := {
    states := fun _ ↦ ()
    weights := fun n ↦ if w n then 0 else 1
    start := by simp [C]
    step := fun i ↦ by
      rw [mem_mapWeights_delta]
      refine ⟨if w i then -1 else 0, by simp [B], ?_⟩
      cases w i <;> norm_num
  }
  have hC_lt : C.eval valLimInf w < 1 := by
    rw [eval_eq_of_isDeterministic hdetC valLimInf ρC]
    have hle0 : valLimInf ρC.weights ≤ 0 := by
      refine valLimInf_le_of_frequently_le (C.run_seqBounded ρC) ?_
      rw [Filter.frequently_atTop]
      intro N
      refine ⟨N * N, Nat.le_mul_self N, ?_⟩
      have hsq : w (N * N) = true := by
        change decide (Nat.sqrt (N * N) * Nat.sqrt (N * N) = N * N) = true
        rw [Nat.sqrt_eq]
        simp
      have hρCw : ρC.weights (N * N) = 0 := by dsimp only [ρC]; simp [hsq]
      rw [hρCw]
      norm_num
    linarith
  -- Show `partialAvg ρB.weights` tends to `0`, so both `LimInfAvg` and `LimSupAvg` equal `0`.
  have htend : Tendsto (partialAvg ρB.weights) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
    have hMpos : 0 < M := by
      by_contra h0
      have hMeq : M = 0 := by omega
      rw [hMeq] at hM
      have hpos : (0 : ℝ) < 2 / ε := div_pos (by norm_num) hε
      linarith [Nat.cast_zero (R := ℝ)]
    refine ⟨M * M, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    -- Count how many indices `i ∈ range (n + 1)` satisfy `w i = true`.
    let sqs : Finset ℕ := (Finset.range (n + 1)).filter fun i ↦ w i = true
    have hcard_le : sqs.card ≤ Nat.sqrt n + 1 := by
      have hinj : Set.InjOn Nat.sqrt (sqs : Set ℕ) := by
        intro a ha b hb heq
        have hwa : Nat.sqrt a * Nat.sqrt a = a :=
          of_decide_eq_true (Finset.mem_filter.mp ha).2
        have hwb : Nat.sqrt b * Nat.sqrt b = b :=
          of_decide_eq_true (Finset.mem_filter.mp hb).2
        rw [← hwa, ← hwb, heq]
      have himg : sqs.image Nat.sqrt ⊆ Finset.range (Nat.sqrt n + 1) := by
        intro k hk
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
        have hle_n : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sqrt_le_sqrt hle_n))
      calc sqs.card = (sqs.image Nat.sqrt).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (Nat.sqrt n + 1)).card := Finset.card_le_card himg
        _ = Nat.sqrt n + 1 := Finset.card_range _
    have hsum_eq : ∑ i ∈ Finset.range (n + 1), (ρB.weights i : ℝ) = -(sqs.card : ℝ) := by
      have hterm : ∀ i, (ρB.weights i : ℝ) = if w i = true then (-1 : ℝ) else 0 := fun i ↦ by
        dsimp only [ρB]
        split_ifs <;> norm_num
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, mul_neg_one]
      rfl
    have hpa : partialAvg ρB.weights n = -((sqs.card : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      rw [partialAvg_eq_div, hsum_eq, neg_div]
    rw [hpa, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hpos.le)]
    set s := Nat.sqrt n
    have hsM : M ≤ s := by
      have := Nat.sqrt_le_sqrt hn
      rwa [Nat.sqrt_eq] at this
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hMpos hsM)
    have hsq_le : (s : ℝ) * (s : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      have hnat : s * s ≤ n + 1 := (Nat.sqrt_le n).trans (Nat.le_succ n)
      exact_mod_cast hnat
    have hnum_le : (sqs.card : ℝ) ≤ 2 * (s : ℝ) := by
      have h1 : (sqs.card : ℝ) ≤ (s : ℝ) + 1 := by exact_mod_cast hcard_le
      have h1s : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (lt_of_lt_of_le hMpos hsM)
      linarith
    have hdiv_le : (sqs.card : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 2 / (s : ℝ) := by
      rw [div_le_div_iff₀ hpos hs_pos]
      calc (sqs.card : ℝ) * (s : ℝ) ≤ (2 * (s : ℝ)) * (s : ℝ) :=
            mul_le_mul_of_nonneg_right hnum_le hs_pos.le
        _ = 2 * ((s : ℝ) * (s : ℝ)) := by ring
        _ ≤ 2 * ((n + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hsq_le (by norm_num)
    have h2s_lt : 2 / (s : ℝ) < ε := by
      have hM_le_s : (M : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hsM
      have h2ε : 2 / ε < (s : ℝ) := hM.trans_le hM_le_s
      rw [div_lt_iff₀ hε] at h2ε
      rw [div_lt_iff₀ hs_pos]
      linarith
    exact hdiv_le.trans_lt h2s_lt
  refine ⟨B, w, hnonpos, hC_lt, ?_, ?_⟩
  · rw [eval_eq_of_isDeterministic hdetB valLimInfAvg ρB]
    exact valLimInfAvg_eq_of_tendsto htend
  · rw [eval_eq_of_isDeterministic hdetB valLimSupAvg ρB]
    exact valLimSupAvg_eq_of_tendsto htend

/-! ### Exact `x + y · n` pumping lemma and uniform negative bound (`main.tex:729-737`) -/

/-- Exact `x + y · n` consecutive weight-1 pumping lemma (`main.tex:731-734`): if `C` is a
`LimInf` automaton on a lasso word `w = w₁ w₂^ω` with `C(w) < 1`, then no run of `C` on `w` can
visit weights `≥ 1` for `|w₁| + |w₂| · |Q|` consecutive transitions. -/
theorem no_long_ones_run_of_eval_valLimInf_lt_one [Fintype Q] [Finite α] [Nonempty α]
    (C : QuantAutomaton α Q) (w₁ w₂ : List α) (hw₂ : w₂ ≠ [])
    (hC : C.eval valLimInf (lasso w₁ w₂ hw₂) < 1) (ρ : C.Run (lasso w₁ w₂ hw₂)) (k : ℕ) :
    ∃ i : ℕ, k ≤ i ∧ i < k + (w₁.length + w₂.length * Fintype.card Q) ∧ ρ.weights i < 1 := by
  have := Fintype.ofFinite α
  by_contra hnone
  push Not at hnone
  let x := w₁.length
  let y := w₂.length
  have hy : 0 < y := List.length_pos_iff.mpr hw₂
  let n := Fintype.card Q
  let a := max k x
  have hka : k ≤ a := le_max_left k x
  have hxa : x ≤ a := le_max_right k x
  have hcard : Fintype.card Q < Fintype.card (Fin (n + 1)) := by simp [n]
  obtain ⟨j₁, j₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun j : Fin (n + 1) ↦ ρ.states (a + j.1 * y)) hcard
  obtain ⟨p₁, p₂, hp_lt, hp₂_le, hst_eq⟩ :
      ∃ p₁ p₂ : ℕ, p₁ < p₂ ∧ p₂ ≤ n ∧ ρ.states (a + p₁ * y) = ρ.states (a + p₂ * y) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact ⟨j₁.1, j₂.1, h, Nat.le_of_lt_succ j₂.2, heq⟩
    · exact ⟨j₂.1, j₁.1, h, Nat.le_of_lt_succ j₁.2, heq.symm⟩
  let P := a + p₁ * y
  let L := (p₂ - p₁) * y
  have hL_pos : 0 < L := Nat.mul_pos (Nat.sub_pos_of_lt hp_lt) hy
  have hPL : P + L = a + p₂ * y := by
    have : p₁ * y + (p₂ - p₁) * y = p₂ * y := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hp_lt.le]
    omega
  -- Extract prefix run `[0, P)` and periodic cycle run `[P, P + L)` from `ρ`.
  let w := lasso w₁ w₂ hw₂
  obtain ⟨r_pre, _⟩ := ρ.exists_extractFinRun 0 P
  obtain ⟨r_cyc, hr_cyc⟩ := ρ.exists_extractFinRun P L
  let u_pre := w.extract 0 (0 + P)
  let v_cyc := w.extract P (P + L)
  have hv_ne : v_cyc ≠ [] := by
    intro hnil
    have : v_cyc.length = 0 := by simp [hnil]
    simp only [v_cyc, ωSequence.length_extract] at this
    omega
  let hr_pre' : FinRun C C.init u_pre (ρ.states P) := r_pre.cast ρ.start rfl (by simp)
  let hr_cyc' : FinRun C (ρ.states P) v_cyc (ρ.states P) :=
    r_cyc.cast rfl rfl (by rw [hPL]; exact hst_eq.symm)
  -- Show `lasso u_pre v_cyc hv_ne = w` using `lasso_periodic_mul` (since `x ≤ a ≤ P` and `y ∣ L`).
  have hlasso_eq : lasso u_pre v_cyc hv_ne = w := by
    ext i
    have hu_len : u_pre.length = P := by simp [u_pre, ωSequence.length_extract]
    have hv_len : v_cyc.length = L := by simp [v_cyc, ωSequence.length_extract]
    by_cases hi : i < P
    · rw [lasso_apply_lt _ _ _ (by omega)]
      have hi' : i < 0 + P - 0 := by omega
      simpa [u_pre] using ωSequence.get_extract (xs := w) hi'
    · push Not at hi
      rw [lasso_apply_ge _ _ _ (by omega), periodicWord_apply]
      have hmod_lt : (i - P) % L < P + L - P := by simpa using Nat.mod_lt (i - P) hL_pos
      have hget : v_cyc[(i - u_pre.length) % v_cyc.length]'(Nat.mod_lt _
          (List.length_pos_iff.mpr hv_ne)) = w (P + (i - P) % L) := by
        simp only [v_cyc, hu_len, hv_len]
        exact ωSequence.get_extract (xs := w) hmod_lt
      rw [hget]
      have hdiv := Nat.div_add_mod (i - P) L
      have hi_eq : i = (P + (i - P) % L) + ((i - P) / L * (p₂ - p₁)) * y := by
        have hLmul : ((i - P) / L * (p₂ - p₁)) * y = L * ((i - P) / L) := by
          simp only [L]; ring
        rw [hLmul]
        omega
      have hge_x : w₁.length ≤ P + (i - P) % L := by omega
      conv_rhs => rw [hi_eq]
      exact (lasso_periodic_mul w₁ w₂ hw₂ hge_x ((i - P) / L * (p₂ - p₁))).symm
  -- Build a run `ρ'` of `C` on `w` whose weights from index `P` onward are all `≥ 1`.
  let ρ_raw : C.Run (lasso u_pre v_cyc hv_ne) :=
    FinRun.chainLasso hv_ne (fun _ ↦ ρ.states P) hr_pre' (fun _ ↦ hr_cyc')
  let ρ' : C.Run w := hlasso_eq ▸ ρ_raw
  have hge1 : ∀ i ≥ P, (1 : ℚ) ≤ ρ'.weights i := fun i hi ↦ by
    have hcast : ∀ {w' : ωSequence α} (hw : lasso u_pre v_cyc hv_ne = w')
        (ρ₀ : C.Run (lasso u_pre v_cyc hv_ne)), (hw ▸ ρ₀).weights i = ρ₀.weights i := by
      rintro _ rfl _; rfl
    rw [hcast hlasso_eq ρ_raw]
    have hu_len : u_pre.length = P := by simp [u_pre, ωSequence.length_extract]
    have hv_len : v_cyc.length = L := by simp [v_cyc, ωSequence.length_extract]
    let q_idx := (i - P) / L
    let r_idx := (i - P) % L
    have hr_lt : r_idx < v_cyc.length := by rw [hv_len]; exact Nat.mod_lt _ hL_pos
    have hi_decomp : i = u_pre.length + (q_idx * v_cyc.length + r_idx) := by
      have hdiv := Nat.div_add_mod (i - P) L
      rw [hu_len, hv_len]
      have : q_idx * L + r_idx = i - P := by
        change ((i - P) / L) * L + (i - P) % L = i - P
        rw [mul_comm]; exact hdiv
      omega
    rw [hi_decomp, FinRun.chainLasso_weights_period hv_ne (fun _ ↦ ρ.states P) hr_pre'
      (fun _ ↦ hr_cyc') q_idx r_idx hr_lt]
    have hget_cyc : hr_cyc'.weights[r_idx]'(by rw [hr_cyc'.length_weights]; exact hr_lt) =
        ρ.weights (P + r_idx) := by
      have hlt_L : r_idx < L := Nat.mod_lt _ hL_pos
      have h1 : hr_cyc'.weights[r_idx]'(by rw [hr_cyc'.length_weights]; exact hr_lt) =
          (List.ofFn (fun t : Fin L ↦ ρ.weights (P + t.1)))[r_idx]'(by simp [hlt_L]) := by
        simp only [hr_cyc', FinRun.weights_cast, hr_cyc]
      rw [h1, List.getElem_ofFn]
    rw [hget_cyc]
    have hlt_L : r_idx < L := Nat.mod_lt _ hL_pos
    have hlo : k ≤ P + r_idx := by omega
    have hhi : P + r_idx < k + (w₁.length + w₂.length * Fintype.card Q) := by
      have h1 : P + r_idx < a + p₂ * y := by omega
      have h2 : a ≤ k + x := max_le (Nat.le_add_right k x) (Nat.le_add_left x k)
      have h3 : p₂ * y ≤ n * y := Nat.mul_le_mul_right y hp₂_le
      have h4 : n * y = w₂.length * Fintype.card Q := Nat.mul_comm n y
      change P + r_idx < k + (x + w₂.length * Fintype.card Q)
      omega
    exact hnone (P + r_idx) hlo hhi
  have hval1 : (1 : ℝ) ≤ valLimInf ρ'.weights := by
    rw [le_valLimInf_iff_of_finite_range (C.run_weights_mem ρ'), Filter.eventually_atTop]
    exact ⟨P, fun i hi ↦ by exact_mod_cast hge1 i hi⟩
  exact not_le.mpr hC (hval1.trans (C.le_eval_of_run valBounded_valLimInf ρ'))

/-- Backward implication (`main.tex:729-736`): if `C = constCheckC A` is not universal w.r.t. `1`,
then there exists a lasso word `w` with `(constCheckB A).eval valLimSupAvg w < 0` (and hence
`(constCheckB A).eval valLimInfAvg w < 0`). -/
theorem exists_word_constCheckB_lt_zero_of_not_universal_C [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) (hnot : ¬ (A.constCheckC).IsUniversal valLimInf 1) :
    ∃ w : ωSequence α, (A.constCheckB).eval valLimSupAvg w < 0 := by
  classical
  obtain ⟨w₁, w₂, hw₂, hC_lt⟩ :=
    (A.constCheckC).exists_lasso_of_not_universal_valLimInf 1 hnot
  rw [Rat.cast_one] at hC_lt
  let B := A.constCheckB
  let C := A.constCheckC
  let w := lasso w₁ w₂ hw₂
  -- `B.weights` must contain a strictly negative weight (otherwise every edge of `C` has weight 1).
  let NegW : Finset ℚ := B.weights.filter (· < 0)
  have hNegW_ne : NegW.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    obtain ⟨ρB⟩ := B.run_nonempty w
    have hzero : ∀ i, ρB.weights i = 0 := fun i ↦ by
      have hle : ρB.weights i ≤ 0 := A.constCheckB_weights_nonpos (ρB.step i)
      by_contra hne
      have hlt : ρB.weights i < 0 := lt_of_le_of_ne hle hne
      have hmem : ρB.weights i ∈ NegW :=
        Finset.mem_filter.mpr ⟨B.run_weights_mem ρB i, hlt⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty _ hmem
    let ρC : C.Run w := {
      states := ρB.states
      weights := fun _ ↦ 1
      start := by simpa [C, constCheckC, B] using ρB.start
      step := fun i ↦ (mem_mapWeights_delta B _).mpr
        ⟨ρB.weights i, ρB.step i, by simp [hzero i]⟩
    }
    have h1 : (1 : ℝ) ≤ C.eval valLimInf w := by
      have hw1 : valLimInf ρC.weights = 1 := by
        have : ρC.weights = fun _ ↦ (1 : ℚ) := rfl
        rw [this, valLimInf_const]; norm_num
      rw [← hw1]
      exact C.le_eval_of_run valBounded_valLimInf ρC
    exact not_le.mpr hC_lt h1
  let δ : ℚ := NegW.max' hNegW_ne
  have hδ_neg : δ < 0 := (Finset.mem_filter.mp (Finset.max'_mem NegW hNegW_ne)).2
  have hδ_bound : ∀ x ∈ B.weights, x < 0 → x ≤ δ := fun x hx hlt ↦
    Finset.le_max' NegW x (Finset.mem_filter.mpr ⟨hx, hlt⟩)
  let M : ℕ := w₁.length + w₂.length * Fintype.card Q
  have hM_pos : 0 < M := by
    have hQ : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr A.nonempty_state
    have hy : 0 < w₂.length := List.length_pos_iff.mpr hw₂
    have hmul : 0 < w₂.length * Fintype.card Q := Nat.mul_pos hy hQ
    omega
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hδR : (δ : ℝ) < 0 := by exact_mod_cast hδ_neg
  -- Every run of `B` on `w` has `valLimSupAvg ≤ δ / (2 * M) < 0` (uniformly in `ρB`!).
  have hbound : B.eval valLimSupAvg w ≤ (δ : ℝ) / (2 * (M : ℝ)) := by
    refine B.eval_le_of_forall_run fun ρB ↦ ?_
    let ρC : C.Run w := {
      states := ρB.states
      weights := fun i ↦ if ρB.weights i = 0 then 1 else 0
      start := by simpa [C, constCheckC, B] using ρB.start
      step := fun i ↦ (mem_mapWeights_delta B _).mpr ⟨ρB.weights i, ρB.step i, rfl⟩
    }
    -- In every window `[b * M, (b + 1) * M)`, some index hits a weight `≤ δ`, and all others `≤ 0`.
    have hblock_sum : ∀ b : ℕ,
        ∑ j ∈ Finset.range M, (ρB.weights (b * M + j) : ℝ) ≤ (δ : ℝ) := by
      intro b
      obtain ⟨i, hlo, hhi, hlt1⟩ := C.no_long_ones_run_of_eval_valLimInf_lt_one w₁ w₂ hw₂ hC_lt
        ρC (b * M)
      have hne0 : ρB.weights i ≠ 0 := by
        intro h0
        change (if ρB.weights i = 0 then (1 : ℚ) else 0) < 1 at hlt1
        simp [h0] at hlt1
      have hi_le : (ρB.weights i : ℝ) ≤ (δ : ℝ) := Rat.cast_le.mpr
        (hδ_bound (ρB.weights i) (B.run_weights_mem ρB i)
          (lt_of_le_of_ne (A.constCheckB_weights_nonpos (ρB.step i)) hne0))
      let j₀ := i - b * M
      have hj₀ : j₀ ∈ Finset.range M := Finset.mem_range.mpr (by omega)
      have hij : b * M + j₀ = i := Nat.add_sub_of_le hlo
      have hall_nonpos : ∀ j ∈ Finset.range M, (ρB.weights (b * M + j) : ℝ) ≤ 0 := fun j _ ↦
        Rat.cast_nonpos.mpr (A.constCheckB_weights_nonpos (ρB.step _))
      have hsplit := Finset.add_sum_erase (Finset.range M)
        (fun j ↦ (ρB.weights (b * M + j) : ℝ)) hj₀
      have herase_le : ∑ j ∈ (Finset.range M).erase j₀, (ρB.weights (b * M + j) : ℝ) ≤ 0 :=
        Finset.sum_nonpos fun j hj ↦ hall_nonpos j (Finset.mem_of_mem_erase hj)
      rw [← hsplit, hij]
      linarith
    have hprefix_blocks : ∀ q : ℕ,
        ∑ i ∈ Finset.range (q * M), (ρB.weights i : ℝ) ≤ (q : ℝ) * (δ : ℝ) := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        have hmul : (q + 1) * M = q * M + M := by ring
        rw [hmul, Finset.sum_range_add]
        push_cast
        linarith [hblock_sum q]
    refine valLimSupAvg_le_of_eventually_partialAvg_le (B.run_seqBounded ρB) ?_
    rw [Filter.eventually_atTop]
    refine ⟨M, fun n hn ↦ ?_⟩
    let q := (n + 1) / M
    let r := (n + 1) % M
    have hq_ge1 : 1 ≤ q := (Nat.le_div_iff_mul_le hM_pos).mpr (by omega)
    have hdiv : q * M + r = n + 1 := by
      change ((n + 1) / M) * M + (n + 1) % M = n + 1
      rw [mul_comm]; exact Nat.div_add_mod (n + 1) M
    have hr_lt : r < M := Nat.mod_lt (n + 1) hM_pos
    have hsum_le : ∑ i ∈ Finset.range (n + 1), (ρB.weights i : ℝ) ≤ (q : ℝ) * (δ : ℝ) := by
      rw [← hdiv, Finset.sum_range_add]
      have hrem_le : ∑ i ∈ Finset.range r, (ρB.weights (q * M + i) : ℝ) ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦
          Rat.cast_nonpos.mpr (A.constCheckB_weights_nonpos (ρB.step _))
      linarith [hprefix_blocks q]
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hn_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * (q : ℝ) * (M : ℝ) := by
      have hnat : n + 1 ≤ 2 * q * M := by
        have h1 : r ≤ M := hr_lt.le
        have h2 : M ≤ q * M := Nat.le_mul_of_pos_left M hq_ge1
        linarith
      exact_mod_cast hnat
    -- Since `δ < 0` and `n + 1 ≤ 2 q M`, `(q * δ) / (n + 1) ≤ δ / (2 M)`.
    rw [partialAvg_eq_div]
    calc (∑ i ∈ Finset.range (n + 1), (ρB.weights i : ℝ)) / ((n + 1 : ℕ) : ℝ)
        ≤ ((q : ℝ) * (δ : ℝ)) / ((n + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hsum_le hpos.le
      _ ≤ (δ : ℝ) / (2 * (M : ℝ)) := by
          rw [div_le_div_iff₀ hpos (by positivity)]
          have hqpos : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
          nlinarith
  exact ⟨w, hbound.trans_lt (div_neg_of_neg_of_pos hδR (by positivity))⟩

/-! ### Main constant-function reduction theorems (`main.tex:725, 737`) -/

/-- Main Theorem (`main.tex:725, 737`): a `LimInfAvg` automaton `A` defines a constant function
iff the derived `LimInf` (co-Büchi) automaton `constCheckC A` is universal with respect to `1`. -/
theorem isConstant_valLimInfAvg_iff_universal_constCheckC [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) :
    A.IsConstant valLimInfAvg ↔ (A.constCheckC).IsUniversal valLimInf 1 := by
  rw [A.isConstant_valLimInfAvg_iff_constCheckB]
  constructor
  · intro hconst
    rw [(A.constCheckB).isConstant_iff_forall_topVal_le valBounded_valLimInfAvg,
      A.topVal_constCheckB_valLimInfAvg] at hconst
    by_contra hnot
    obtain ⟨w, hw_sup⟩ := A.exists_word_constCheckB_lt_zero_of_not_universal_C hnot
    have hinf_le : (A.constCheckB).eval valLimInfAvg w ≤ (A.constCheckB).eval valLimSupAvg w :=
      (A.constCheckB).eval_le_of_forall_run fun ρ ↦
        (valLimInfAvg_le_valLimSupAvg ((A.constCheckB).run_seqBounded ρ)).trans
          ((A.constCheckB).le_eval_of_run valBounded_valLimSupAvg ρ)
    linarith [hconst w]
  · intro huniv
    rw [(A.constCheckB).isConstant_iff_forall_topVal_le valBounded_valLimInfAvg,
      A.topVal_constCheckB_valLimInfAvg]
    intro w
    by_contra hlt
    push Not at hlt
    have hC_lt := eval_constCheckC_lt_one_of_eval_B_lt_zero A.constCheckB w (Or.inl hlt)
    have hge1 : (1 : ℝ) ≤ (A.constCheckC).eval valLimInf w := by
      simpa using (isUniversal_iff.mp huniv) w
    exact not_le.mpr hC_lt hge1

/-- Main Theorem (`main.tex:725, 737`): a `LimSupAvg` automaton `A` defines a constant function
iff the derived `LimInf` (co-Büchi) automaton `constCheckC A` is universal with respect to `1`. -/
theorem isConstant_valLimSupAvg_iff_universal_constCheckC [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) :
    A.IsConstant valLimSupAvg ↔ (A.constCheckC).IsUniversal valLimInf 1 := by
  rw [A.isConstant_valLimSupAvg_iff_constCheckB]
  constructor
  · intro hconst
    rw [(A.constCheckB).isConstant_iff_forall_topVal_le valBounded_valLimSupAvg,
      A.topVal_constCheckB_valLimSupAvg] at hconst
    by_contra hnot
    obtain ⟨w, hw_sup⟩ := A.exists_word_constCheckB_lt_zero_of_not_universal_C hnot
    linarith [hconst w]
  · intro huniv
    rw [(A.constCheckB).isConstant_iff_forall_topVal_le valBounded_valLimSupAvg,
      A.topVal_constCheckB_valLimSupAvg]
    intro w
    by_contra hlt
    push Not at hlt
    have hC_lt := eval_constCheckC_lt_one_of_eval_B_lt_zero A.constCheckB w (Or.inr hlt)
    have hge1 : (1 : ℝ) ≤ (A.constCheckC).eval valLimInf w := by
      simpa using (isUniversal_iff.mp huniv) w
    exact not_le.mpr hC_lt hge1

/-- Corollary: a quantitative automaton defines a constant function under `LimInfAvg` iff it
defines a constant function under `LimSupAvg`. -/
theorem isConstant_valLimInfAvg_iff_isConstant_valLimSupAvg [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) :
    A.IsConstant valLimInfAvg ↔ A.IsConstant valLimSupAvg := by
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite α
  rw [A.isConstant_valLimInfAvg_iff_universal_constCheckC,
    A.isConstant_valLimSupAvg_iff_universal_constCheckC]

end QuantAutomaton

end Papers.arxiv_2409_03569
