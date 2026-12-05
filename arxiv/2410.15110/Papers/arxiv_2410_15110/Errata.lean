module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioni Mexi, Felipe Serrano, Timo Berthold,
   Ambros Gleixner, Jakob Nordström, "Cut-based Conflict Analysis in Mixed Integer
   Programming", arXiv:2410.15110 (v2), https://arxiv.org/abs/2410.15110. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15110.MixedBinarySoundness
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Verified Source Discrepancy Counterexamples and Non-Vacuity Witness

This module formalizes genuine-carrier counterexamples demonstrating the exact boundary conditions
needed for five source claims in `arXiv:2410.15110v2` (`README.md#formalization-notes`), together
with an end-to-end
non-vacuous execution of `reduceMixedBinary_sound` on the repaired Algorithm 3 witness trace:

1. `errata_relaxable_top_counterexample` (`preliminaries.tex:139-144`): at `maxAct = ⊤`, relaxing a
   non-relaxable variable (`0 < a_0 ∧ u_0^ρ < u_0`) still preserves `maxAct = ⊤`; finite residual
   maximal activity `resMaxAct C ρ j < ⊤` (`isRelaxable_iff_maxAct_relax_eq`) is necessary.
2. `errata_coefTight_neg_slack_counterexample` (`preliminaries.tex:212-224`, Definition 1 /
   `eq:ct`): when `coefTightSlack < 0`, `min(a_j, b̃) < 0` flips positive coefficients to negative,
   yielding an inequality violated by feasible binary points; `0 ≤ coefTightSlack` is necessary
   (`coefTight_satisfies`).
3. `errata_reduceMixed_residual_cont_counterexample` (`mixedbinary.tex:157-170`, Algorithm 3 /
   `algo:ReduceMixed`): checking `nr(C_reason, ρ_{p̃,q̃}) ≠ ∅` only at `ρ_{p̃,q̃}` can exit early
   with a residual continuous variable non-relaxable at `ρ_{p̂,q̂}`; post-loop `weakenCont` repairs
   Algorithm 3, verified concretely in `err3_reduceMixedBinary_sound_witness`.
4. `errata_reduceMixed_twoSided_counterexample` (`mixedbinary.tex:157-170`, Algorithm 3 /
   `algo:ReduceMixed`): without opposite-sign / bound-direction filtering in `contReasonPreds`,
   `reduceMixedBinaryRaw` picks a same-sign continuous tightening under two-sided continuous
   bounds, yielding a feasible resolvent with the conflict constraint; repaired `reduceMixedBinary`
   produces an infeasible resolvent.
5. `errata_reduceSAT_empty_P_counterexample` (`conflicts01.tex:339-356`, Algorithm 2 /
   `algo:ReduceSAT`): when `activeUpperVars ρPre r = ∅` and `0 < C.rhs < 1`, the literal empty
   loop `reduceSATRaw ... []` skips coefficient tightening and leaves `resolve C Cconfl r`
   feasible; base-case `coefTightBin` repairs `reduceSAT` (`reduceSAT_valid_and_infeasible`).

## Main declarations

- `Papers.«arxiv-2410.15110».errata_relaxable_top_counterexample`.
- `Papers.«arxiv-2410.15110».errata_coefTight_neg_slack_counterexample`.
- `Papers.«arxiv-2410.15110».err3Cont1`, `Papers.«arxiv-2410.15110».err3Cont2`,
  `Papers.«arxiv-2410.15110».err3Reason`, `Papers.«arxiv-2410.15110».err3StateOf`,
  `Papers.«arxiv-2410.15110».err3Conflict`.
- `Papers.«arxiv-2410.15110».errata_reduceMixed_residual_cont_counterexample`,
  `Papers.«arxiv-2410.15110».err3_reduceMixedBinary_sound_witness`.
- `Papers.«arxiv-2410.15110».reduceMixedBinaryRaw`,
  `Papers.«arxiv-2410.15110».errata_reduceMixed_twoSided_counterexample`.
- `Papers.«arxiv-2410.15110».reduceSATRaw`,
  `Papers.«arxiv-2410.15110».errata_reduceSAT_empty_P_counterexample`.

## Source correspondence

Compiled source in `arXiv:2410.15110v2`:

- `chapters/preliminaries.tex` (lines 139–144): `errata_relaxable_top_counterexample`.
- `chapters/preliminaries.tex` (`\label{def:CoefTight}`, lines 212–224):
  `errata_coefTight_neg_slack_counterexample`.
- `chapters/mixedbinary.tex` (`\label{algo:ReduceMixed}`, lines 157–170):
  `errata_reduceMixed_residual_cont_counterexample`, `err3_reduceMixedBinary_sound_witness`,
  `errata_reduceMixed_twoSided_counterexample`.
- `chapters/conflicts01.tex` (`\label{algo:ReduceSAT}`, lines 339–356):
  `errata_reduceSAT_empty_P_counterexample`.
-/

public section

namespace Papers.arxiv_2410_15110

open scoped Matrix
open BoxProjection Optimization

private lemma sum_ereal_ne_bot_err {α : Type*} (s : Finset α) {f : α → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a t)
    have hft := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    generalize f a = x at hfa ⊢; generalize (∑ i ∈ t, f i) = y at hft ⊢
    induction x using EReal.rec with
    | bot => exact False.elim (hfa rfl)
    | coe _ =>
      induction y using EReal.rec with
      | bot => exact False.elim (hft rfl)
      | coe _ => rw [← EReal.coe_add]; exact EReal.coe_ne_bot _
      | top => rw [EReal.coe_add_top]; exact top_ne_bot
    | top => rw [EReal.top_add_of_ne_bot hft]; exact top_ne_bot

private lemma resMaxAct_ne_bot_err {n : Type*} [Fintype n] (C : LinearConstraint n)
    {ρ : NodeState n} (hbox : IsExtendedBox ρ.ℓ ρ.u) (r : n) : resMaxAct C ρ r ≠ ⊥ := by
  rw [resMaxAct_def]; refine sum_ereal_ne_bot_err _ fun j _ ↦ ?_
  rcases isExtendedBox_iff.mp hbox j with ⟨hlu, hl, hu⟩; exact termMaxAct_ne_bot (C.a j) hlu hl hu

private lemma isFeasible_of_satisfies_err {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρ : NodeState n} (hbox : IsExtendedBox ρ.ℓ ρ.u) {x : n → ℝ}
    (hx : x ∈ ρ.localBox) (hsat : C.Satisfies x) : IsFeasible C ρ := by
  by_contra h
  exact (isInfeasible_iff_forall_not_satisfies hbox).mp (not_isFeasible_iff.mp h) x hx hsat

/-- Errata counterexample for the relaxability characterization at `maxAct = ⊤`
(`preliminaries.tex:139-144`): for `C : x₀ + x₁ ≥ 0` on `[0, 1] × [0, ∞)` at local box
`[0, 0] × [0, ∞)`, relaxing coordinate `0` preserves `maxAct = ⊤`, yet `¬ IsRelaxable C ℓG uG ρ 0`
under the sign-and-bound condition (`0 < C.a 0 ∧ ρ.u 0 = 0 ≠ 1 = uG 0`). -/
theorem errata_relaxable_top_counterexample :
    let C : LinearConstraint (Fin 2) := ⟨![1, 1], 0⟩
    let ℓG : Fin 2 → EReal := ![0, 0]
    let uG : Fin 2 → EReal := ![1, ⊤]
    let ρ : NodeState (Fin 2) := NodeState.ofBounds ![0, 0] ![0, ⊤]
    IsExtendedBox ℓG uG ∧ IsExtendedBox ρ.ℓ ρ.u ∧ (NodeState.ofBounds ℓG uG).Tightens ρ ∧
    maxAct C ρ = ⊤ ∧ maxAct C (ρ.relaxCoord ℓG uG 0) = maxAct C ρ ∧
    ¬ IsRelaxable C ℓG uG ρ 0 := by
  intro C ℓG uG ρ
  have h1b : (1 : EReal) ≠ ⊥ := EReal.coe_one ▸ EReal.coe_ne_bot 1
  have hboxG : IsExtendedBox ℓG uG :=
    isExtendedBox_iff.mpr fun j ↦ by fin_cases j <;> simp [ℓG, uG, h1b]
  have hboxρ : IsExtendedBox ρ.ℓ ρ.u := isExtendedBox_iff.mpr fun j ↦ by fin_cases j <;> simp [ρ]
  have htight : (NodeState.ofBounds ℓG uG).Tightens ρ := by
    rw [NodeState.tightens_iff]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> (fin_cases j <;> simp [ℓG, uG, ρ])
  have hmaxρ : maxAct C ρ = ⊤ := by
    rw [maxAct_eq_term_add_resMaxAct C ρ 1, termMaxAct_of_pos (by simp [C]) (by simp [ρ]),
      show ρ.u 1 = ⊤ by simp [ρ], EReal.mul_top_of_pos (by simp [C]),
      EReal.top_add_of_ne_bot (resMaxAct_ne_bot_err C hboxρ 1)]
  have hmax_rel : maxAct C (ρ.relaxCoord ℓG uG 0) = ⊤ := by
    have hbox' : IsExtendedBox (ρ.relaxCoord ℓG uG 0).ℓ (ρ.relaxCoord ℓG uG 0).u := by
      rw [isExtendedBox_iff]; intro j; fin_cases j
      · simp [NodeState.relaxCoord_ℓ_self, NodeState.relaxCoord_u_self, ℓG, uG, h1b]
      · simp [ρ]
    rw [maxAct_eq_term_add_resMaxAct C (ρ.relaxCoord ℓG uG 0) 1,
      NodeState.relaxCoord_ℓ_of_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
      NodeState.relaxCoord_u_of_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
      termMaxAct_of_pos (by simp [C]) (by simp [ρ]), show ρ.u 1 = ⊤ by simp [ρ],
      EReal.mul_top_of_pos (by simp [C]), EReal.top_add_of_ne_bot (resMaxAct_ne_bot_err C hbox' 1)]
  refine ⟨hboxG, hboxρ, htight, hmaxρ, hmax_rel.trans hmaxρ.symm, fun hrel ↦ ?_⟩
  rcases isRelaxable_iff.mp hrel with h0 | ⟨_, hu⟩ | ⟨hneg, _⟩
  · simp [C] at h0
  · simp [ρ, uG] at hu
  · simp [C] at hneg; linarith

/-- Errata counterexample for Definition 1 (`preliminaries.tex:212-224`) when
`coefTightSlack < 0`: on `{0, 1}²`, `C : x₀ + x₁ ≥ -1` has positive coefficients and is satisfied
by `x = (1, 1)`, yet `coefTight Finset.univ 0 1 C` equals `-x₀ - x₁ ≥ -1`, which `x` violates. -/
theorem errata_coefTight_neg_slack_counterexample :
    let C : LinearConstraint (Fin 2) := ⟨![1, 1], -1⟩
    let ℓG : Fin 2 → EReal := fun _ ↦ 0
    let uG : Fin 2 → EReal := fun _ ↦ 1
    let x : Fin 2 → ℝ := ![1, 1]
    IsExtendedBox ℓG uG ∧ IsBinaryVec x ∧ x ∈ boundBox ℓG uG ∩ intPoints (Fin 2) ∧
    0 < C.a 0 ∧ 0 < C.a 1 ∧ C.Satisfies x ∧ ¬ (coefTight Finset.univ ℓG uG C).Satisfies x := by
  intro C ℓG uG x
  have h1b : (1 : EReal) ≠ ⊥ := EReal.coe_one ▸ EReal.coe_ne_bot 1
  refine ⟨isExtendedBox_iff.mpr fun _ ↦ by simp [ℓG, uG, h1b],
    isBinaryVec_iff.mpr fun j ↦ by fin_cases j <;> simp [x, isBinary_iff],
    ⟨mem_boundBox_iff.mpr fun j ↦ by fin_cases j <;> simp [x, ℓG, uG],
      mem_intPoints_iff.mpr fun j ↦ ⟨1, by fin_cases j <;> simp [x]⟩⟩,
    by simp [C], by simp [C],
    by simp [LinearConstraint.satisfies_iff, dotProduct, C, x]; norm_num, ?_⟩
  rw [coefTight_univ_zero_one_eq_coefTightBin (fun j ↦ by fin_cases j <;> simp [C]),
    LinearConstraint.satisfies_iff]
  simp [dotProduct, C, x]

/-- Continuous reason `C_cont1 : -x₁ - 2 y₁ + y₂ ≥ -99/100` for Algorithm 3's errata witness. -/
noncomputable def err3Cont1 : LinearConstraint (Fin 4) := ⟨![0, -1, -2, 1], -99 / 100⟩
/-- Continuous reason `C_cont2 : -x₁ - 2 y₂ ≥ -2` for Algorithm 3's errata witness. -/
noncomputable def err3Cont2 : LinearConstraint (Fin 4) := ⟨![0, -1, 0, -2], -2⟩
/-- Propagating reason `C_reason : x₀ + 2 y₁ ≥ 1` for Algorithm 3's errata witness. -/
def err3Reason : LinearConstraint (Fin 4) := ⟨![1, 0, 2, 0], 1⟩
/-- Conflict constraint `-x₀ ≥ 0` infeasible after `x₀ = 1` propagation in `err3StateOf`. -/
def err3Conflict : LinearConstraint (Fin 4) := ⟨![-1, 0, 0, 0], 0⟩

lemma err3Cont1_def : err3Cont1 = ⟨![0, -1, -2, 1], -99 / 100⟩ := by rfl
lemma err3Cont2_def : err3Cont2 = ⟨![0, -1, 0, -2], -2⟩ := by rfl
lemma err3Reason_def : err3Reason = ⟨![1, 0, 2, 0], 1⟩ := by rfl
lemma err3Conflict_def : err3Conflict = ⟨![-1, 0, 0, 0], 0⟩ := by rfl

/-- Four-state trace `ρ₀ → ρ₁ → ρ₂ → ρ₃` at `toLex (1, 0..3)` for Algorithm 3's errata witness. -/
noncomputable def err3StateOf (i : StateIndex) : NodeState (Fin 4) :=
  if i = toLex (1, 0) then { ℓ := ![0, 1, 0, 0], u := ![1, 1, 1, 1], varidx := some 1 }
  else if i = toLex (1, 1) then
    { ℓ := ![0, 1, 0, 0], u := ![1, 1, ((99 / 200 : ℝ) : EReal), 1],
      varidx := some 2, reason := some err3Cont1 }
  else if i = toLex (1, 2) then
    { ℓ := ![0, 1, 0, 0], u := ![1, 1, ((99 / 200 : ℝ) : EReal), ((1 / 2 : ℝ) : EReal)],
      varidx := some 3, reason := some err3Cont2 }
  else
    { ℓ := ![1, 1, 0, 0], u := ![1, 1, ((99 / 200 : ℝ) : EReal), ((1 / 2 : ℝ) : EReal)],
      varidx := some 0, reason := some err3Reason }

lemma err3StateOf_def (i : StateIndex) : err3StateOf i =
    if i = toLex (1, 0) then { ℓ := ![0, 1, 0, 0], u := ![1, 1, 1, 1], varidx := some 1 }
    else if i = toLex (1, 1) then
      { ℓ := ![0, 1, 0, 0], u := ![1, 1, ((99 / 200 : ℝ) : EReal), 1],
        varidx := some 2, reason := some err3Cont1 }
    else if i = toLex (1, 2) then
      { ℓ := ![0, 1, 0, 0], u := ![1, 1, ((99 / 200 : ℝ) : EReal), ((1 / 2 : ℝ) : EReal)],
        varidx := some 3, reason := some err3Cont2 }
    else
      { ℓ := ![1, 1, 0, 0], u := ![1, 1, ((99 / 200 : ℝ) : EReal), ((1 / 2 : ℝ) : EReal)],
        varidx := some 0, reason := some err3Reason } := by rfl

private lemma err3_state_eqs :
    err3StateOf (toLex (1, 0)) =
      { ℓ := ![0, 1, 0, 0], u := ![1, 1, 1, 1], varidx := some 1 } ∧
    err3StateOf (toLex (1, 1)) =
      { ℓ := ![0, 1, 0, 0], u := ![1, 1, ((99 / 200 : ℝ) : EReal), 1],
        varidx := some 2, reason := some err3Cont1 } ∧
    err3StateOf (toLex (1, 2)) =
      { ℓ := ![0, 1, 0, 0], u := ![1, 1, ((99 / 200 : ℝ) : EReal), ((1 / 2 : ℝ) : EReal)],
        varidx := some 3, reason := some err3Cont2 } ∧
    err3StateOf (toLex (1, 3)) =
      { ℓ := ![1, 1, 0, 0], u := ![1, 1, ((99 / 200 : ℝ) : EReal), ((1 / 2 : ℝ) : EReal)],
        varidx := some 0, reason := some err3Reason } := by
  refine ⟨by simp [err3StateOf], by simp [err3StateOf, show toLex (1, 1) ≠ toLex (1, 0) by decide],
    by simp [err3StateOf, show toLex (1, 2) ≠ toLex (1, 0) by decide,
      show toLex (1, 2) ≠ toLex (1, 1) by decide],
    by simp [err3StateOf, show toLex (1, 3) ≠ toLex (1, 0) by decide,
      show toLex (1, 3) ≠ toLex (1, 1) by decide,
      show toLex (1, 3) ≠ toLex (1, 2) by decide]⟩

private lemma err3_boxes :
    IsExtendedBox (err3StateOf (toLex (1, 0))).ℓ (err3StateOf (toLex (1, 0))).u ∧
    IsExtendedBox (err3StateOf (toLex (1, 1))).ℓ (err3StateOf (toLex (1, 1))).u ∧
    IsExtendedBox (err3StateOf (toLex (1, 2))).ℓ (err3StateOf (toLex (1, 2))).u ∧
    IsExtendedBox (err3StateOf (toLex (1, 3))).ℓ (err3StateOf (toLex (1, 3))).u := by
  rcases err3_state_eqs with ⟨hs0, hs1, hs2, hs3⟩
  have h01 : (0 : EReal) ≤ 1 := le_of_lt (by norm_num : (0 : EReal) < 1)
  have h1b : (1 : EReal) ≠ ⊥ := EReal.coe_one ▸ EReal.coe_ne_bot 1
  have h1t : (1 : EReal) ≠ ⊤ := EReal.coe_one ▸ EReal.coe_ne_top 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hs0, isExtendedBox_iff]; intro j; fin_cases j <;> simp [h01, h1b, h1t]
  · rw [hs1, isExtendedBox_iff]; intro j; fin_cases j
    · simp [h01, h1b]
    · simp [h1b, h1t]
    · exact ⟨EReal.coe_le_coe_iff.mpr (by norm_num), EReal.coe_ne_top 0, EReal.coe_ne_bot _⟩
    · simp [h01, h1b]
  · rw [hs2, isExtendedBox_iff]; intro j; fin_cases j
    · simp [h01, h1b]
    · simp [h1b, h1t]
    · exact ⟨EReal.coe_le_coe_iff.mpr (by norm_num), EReal.coe_ne_top 0, EReal.coe_ne_bot _⟩
    · exact ⟨EReal.coe_le_coe_iff.mpr (by norm_num), EReal.coe_ne_top 0, EReal.coe_ne_bot _⟩
  · rw [hs3, isExtendedBox_iff]; intro j; fin_cases j
    · simp [h1b, h1t]
    · simp [h1b, h1t]
    · exact ⟨EReal.coe_le_coe_iff.mpr (by norm_num), EReal.coe_ne_top 0, EReal.coe_ne_bot _⟩
    · exact ⟨EReal.coe_le_coe_iff.mpr (by norm_num), EReal.coe_ne_top 0, EReal.coe_ne_bot _⟩

private lemma err3_prop0 :
    PropagatesStep ({0, 1} : Set (Fin 4)) err3Reason
      (err3StateOf (toLex (1, 2))) (err3StateOf (toLex (1, 3))) 0 := by
  let I : Set (Fin 4) := {0, 1}
  rcases err3_state_eqs with ⟨_, _, hs2, hs3⟩
  rcases err3_boxes with ⟨_, _, hbox2, hbox3⟩
  have hfeasR : IsFeasible err3Reason (err3StateOf (toLex (1, 2))) :=
    isFeasible_of_satisfies_err hbox2 (x := ![1, 1, 0, 1 / 2])
      (by rw [NodeState.mem_localBox_iff]; intro j
          fin_cases j <;> (rw [hs2]; dsimp; constructor; all_goals norm_cast)
          all_goals norm_num)
      (by simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_four, err3Reason])
  have hresR : resMaxAct err3Reason (err3StateOf (toLex (1, 2))) 0 =
      ((99 / 100 : ℝ) : EReal) := by
    rw [resMaxAct_eq_sum_erase, (by decide : Finset.univ.erase (0 : Fin 4) = {1, 2, 3})]
    simp only [Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
    rw [show err3Reason.a 1 = 0 by simp [err3Reason],
      show err3Reason.a 3 = 0 by simp [err3Reason], termMaxAct_zero, termMaxAct_zero,
      termMaxAct_of_pos (by simp [err3Reason]) (by rw [hs2]; norm_cast; norm_num),
      show err3Reason.a 2 = 2 by simp [err3Reason],
      show (err3StateOf (toLex (1, 2))).u 2 = ((99 / 200 : ℝ) : EReal) by simp [hs2],
      ← EReal.coe_mul, zero_add, add_zero]
    norm_num
  have hpbR : propBound err3Reason (err3StateOf (toLex (1, 2))) 0 = 1 / 100 := by
    rw [propBound_def, hresR, EReal.toReal_coe, show err3Reason.rhs = 1 by simp [err3Reason],
      show err3Reason.a 0 = 1 by simp [err3Reason]]; norm_num
  have hdl : deducedLower I err3Reason (err3StateOf (toLex (1, 2))) 0 = 1 := by
    rw [deducedLower_of_mem _ _ (by simp [I]), hpbR]
    exact_mod_cast (Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩ : ⌈(1 / 100 : ℝ)⌉ = 1)
  refine propagatesStep_iff.mpr ⟨hbox2, hbox3, hfeasR, by rw [hresR]; exact EReal.coe_lt_top _,
    fun j hj ↦ ?_, Or.inl ⟨by simp [err3Reason], ?_⟩⟩
  · fin_cases j
    · exact False.elim (hj rfl)
    · rw [hs2, hs3]; exact ⟨rfl, rfl⟩
    · rw [hs2, hs3]; exact ⟨rfl, rfl⟩
    · rw [hs2, hs3]; exact ⟨rfl, rfl⟩
  · rw [hdl]; exact ⟨by simp [hs2], by simp [hs3], by simp [hs2, hs3]⟩

private lemma err3_prop1 :
    PropagatesStep ({0, 1} : Set (Fin 4)) err3Cont1
      (err3StateOf (toLex (1, 0))) (err3StateOf (toLex (1, 1))) 2 := by
  let I : Set (Fin 4) := {0, 1}
  rcases err3_state_eqs with ⟨hs0, hs1, _, _⟩
  rcases err3_boxes with ⟨hbox0, hbox1, _, _⟩
  have hfeas1 : IsFeasible err3Cont1 (err3StateOf (toLex (1, 0))) :=
    isFeasible_of_satisfies_err hbox0 (x := ![1, 1, 0, 1])
      (by rw [NodeState.mem_localBox_iff]; intro j
          fin_cases j <;> (rw [hs0]; dsimp; constructor; all_goals norm_cast))
      (by simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_four, err3Cont1]; norm_num)
  have hres1 : resMaxAct err3Cont1 (err3StateOf (toLex (1, 0))) 2 = 0 := by
    rw [resMaxAct_eq_sum_erase, (by decide : Finset.univ.erase (2 : Fin 4) = {0, 1, 3})]
    simp only [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4))),
      Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3)]
    rw [show err3Cont1.a 0 = 0 by simp [err3Cont1], termMaxAct_zero,
      termMaxAct_of_neg (by simp [err3Cont1]) (by simp [hs0]),
      termMaxAct_of_pos (by simp [err3Cont1]) (by simp [hs0]), hs0]
    simp only [err3Cont1, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val,
      mul_one, zero_add]
    norm_cast
  have hpb1 : propBound err3Cont1 (err3StateOf (toLex (1, 0))) 2 = 99 / 200 := by
    rw [propBound_def, hres1, EReal.toReal_zero,
      show err3Cont1.rhs = -99 / 100 by simp [err3Cont1],
      show err3Cont1.a 2 = -2 by simp [err3Cont1]]; norm_num
  have hdu1 : deducedUpper I err3Cont1 (err3StateOf (toLex (1, 0))) 2 = 99 / 200 := by
    rw [deducedUpper_of_notMem _ _ (by simp [I]), hpb1]
  refine propagatesStep_iff.mpr ⟨hbox0, hbox1, hfeas1, by rw [hres1]; exact EReal.coe_lt_top _,
    fun j hj ↦ ?_, Or.inr ⟨by simp [err3Cont1], ?_⟩⟩
  · fin_cases j
    · rw [hs0, hs1]; exact ⟨rfl, rfl⟩
    · rw [hs0, hs1]; exact ⟨rfl, rfl⟩
    · exact False.elim (hj rfl)
    · rw [hs0, hs1]; exact ⟨rfl, rfl⟩
  · rw [hdu1]; exact ⟨by rw [hs0]; dsimp; norm_cast; norm_num, by simp [hs1], by simp [hs0, hs1]⟩

private lemma err3_prop2 :
    PropagatesStep ({0, 1} : Set (Fin 4)) err3Cont2
      (err3StateOf (toLex (1, 1))) (err3StateOf (toLex (1, 2))) 3 := by
  let I : Set (Fin 4) := {0, 1}
  rcases err3_state_eqs with ⟨_, hs1, hs2, _⟩
  rcases err3_boxes with ⟨_, hbox1, hbox2, _⟩
  have hfeas2 : IsFeasible err3Cont2 (err3StateOf (toLex (1, 1))) :=
    isFeasible_of_satisfies_err hbox1 (x := ![1, 1, 0, 1 / 2])
      (by rw [NodeState.mem_localBox_iff]; intro j
          fin_cases j <;> (rw [hs1]; dsimp; constructor; all_goals norm_cast)
          all_goals norm_num)
      (by simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_four, err3Cont2]; norm_num)
  have hres2 : resMaxAct err3Cont2 (err3StateOf (toLex (1, 1))) 3 = ((-1 : ℝ) : EReal) := by
    rw [resMaxAct_eq_sum_erase, (by decide : Finset.univ.erase (3 : Fin 4) = {0, 1, 2})]
    simp only [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
      Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]
    rw [show err3Cont2.a 0 = 0 by simp [err3Cont2],
      show err3Cont2.a 2 = 0 by simp [err3Cont2], termMaxAct_zero, termMaxAct_zero,
      termMaxAct_of_neg (by simp [err3Cont2]) (by simp [hs1]), hs1]
    simp [err3Cont2]
  have hpb2 : propBound err3Cont2 (err3StateOf (toLex (1, 1))) 3 = 1 / 2 := by
    rw [propBound_def, hres2, EReal.toReal_coe, show err3Cont2.rhs = -2 by simp [err3Cont2],
      show err3Cont2.a 3 = -2 by simp [err3Cont2]]; norm_num
  have hdu2 : deducedUpper I err3Cont2 (err3StateOf (toLex (1, 1))) 3 = 1 / 2 := by
    rw [deducedUpper_of_notMem _ _ (by simp [I]), hpb2]
  refine propagatesStep_iff.mpr ⟨hbox1, hbox2, hfeas2, by rw [hres2]; exact EReal.coe_lt_top _,
    fun j hj ↦ ?_, Or.inr ⟨by simp [err3Cont2], ?_⟩⟩
  · fin_cases j
    · rw [hs1, hs2]; exact ⟨rfl, rfl⟩
    · rw [hs1, hs2]; exact ⟨rfl, rfl⟩
    · rw [hs1, hs2]; exact ⟨rfl, rfl⟩
    · exact False.elim (hj rfl)
  · rw [hdu2]; exact ⟨by rw [hs1]; dsimp; norm_cast; norm_num, by simp [hs2], by simp [hs1, hs2]⟩

private lemma err3_tightens_edges :
    (err3StateOf (toLex (1, 0))).Tightens (err3StateOf (toLex (1, 1))) ∧
    (err3StateOf (toLex (1, 1))).Tightens (err3StateOf (toLex (1, 2))) ∧
    (err3StateOf (toLex (1, 0))).Tightens (err3StateOf (toLex (1, 2))) := by
  rcases err3_state_eqs with ⟨hs0, hs1, hs2, _⟩
  refine ⟨NodeState.tightens_iff.mpr ⟨fun j ↦ ?_, fun j ↦ ?_⟩,
    NodeState.tightens_iff.mpr ⟨fun j ↦ ?_, fun j ↦ ?_⟩,
    NodeState.tightens_iff.mpr ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩
  · fin_cases j <;> simp [hs0, hs1]
  · fin_cases j
    · simp [hs0, hs1]
    · simp [hs0, hs1]
    · rw [hs0, hs1]; dsimp; norm_cast; norm_num
    · simp [hs0, hs1]
  · fin_cases j <;> simp [hs1, hs2]
  · fin_cases j
    · simp [hs1, hs2]
    · simp [hs1, hs2]
    · simp [hs1, hs2]
    · rw [hs1, hs2]; dsimp; norm_cast; norm_num
  · fin_cases j <;> simp [hs0, hs2]
  · fin_cases j
    · simp [hs0, hs2]
    · simp [hs0, hs2]
    · rw [hs0, hs2]; dsimp; norm_cast; norm_num
    · rw [hs0, hs2]; dsimp; norm_cast; norm_num

/-- Errata counterexample for Algorithm 3's loop-exit test (`mixedbinary.tex:157-170`) and
verification of the `weakenCont` repair: `reduceMixedContLoop` resolves `y₁` (`2`) at `toLex (1, 1)`
into `C_agg := resolve err3Reason err3Cont1 2` where `nonRelaxableContVars` at `toLex (1, 1)` is `∅`
and exits, even though `y₂` (`3`) is non-relaxable at `toLex (1, 2)` and `toLex (1, 3)`
(`C_agg.a 3 = 2`); post-loop `weakenCont` eliminates `y₂` and still deduces `x₀ ≥ 1`. -/
theorem errata_reduceMixed_residual_cont_counterexample :
    let I : Set (Fin 4) := {0, 1}
    let ℓG : Fin 4 → EReal := fun _ ↦ 0
    let uG : Fin 4 → EReal := fun _ ↦ 1
    let C_agg : LinearConstraint (Fin 4) := resolve err3Reason err3Cont1 2
    let states : Finset StateIndex := {toLex (1, 0), toLex (1, 1), toLex (1, 2), toLex (1, 3)}
    (![1, 1, 0, (1 / 2 : ℝ)] ∈
      err3Cont1.halfspace ∩ err3Cont2.halfspace ∩ err3Reason.halfspace ∩ boundBox ℓG uG ∩
        mixedIntPoints I) ∧
    reduceMixedContLoop I ℓG uG states err3StateOf (err3StateOf (toLex (1, 2))) (toLex (1, 3))
      err3Reason = .reducedReason C_agg ∧
    nonRelaxableContVars I C_agg ℓG uG (err3StateOf (toLex (1, 1))) = ∅ ∧
    3 ∈ nonRelaxableContVars I C_agg ℓG uG (err3StateOf (toLex (1, 2))) ∧
    3 ∈ nonRelaxableContVars I C_agg ℓG uG (err3StateOf (toLex (1, 3))) ∧
    C_agg.a 3 = 2 ∧
    deducedLower I (weakenCont I ℓG uG C_agg) (err3StateOf (toLex (1, 2))) 0 = 1 := by
  intro I ℓG uG C_agg states
  rcases err3_state_eqs with ⟨hs0, hs1, hs2, hs3⟩
  rcases err3_boxes with ⟨_, _, hbox₂, _⟩
  have hwit_feas : (![1, 1, 0, (1 / 2 : ℝ)] : Fin 4 → ℝ) ∈
      err3Cont1.halfspace ∩ err3Cont2.halfspace ∩ err3Reason.halfspace ∩ boundBox ℓG uG ∩
        mixedIntPoints I := by
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_four, err3Cont1]; norm_num
    · simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_four, err3Cont2]; norm_num
    · simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_four, err3Reason]
    · refine mem_boundBox_iff.mpr fun j ↦ ?_
      fin_cases j
      · simp [ℓG, uG]
      · simp [ℓG, uG]
      · simp [ℓG, uG]
      · simp only [ℓG, uG]; constructor <;> norm_cast <;> norm_num
    · exact mem_mixedIntPoints_iff.mpr fun j hj ↦ by rcases hj with rfl | rfl <;> exact ⟨1, by simp⟩
  have hnr_pos : ∀ (C : LinearConstraint (Fin 4)) (ρ : NodeState (Fin 4)) (c : Fin 4),
      c ∉ I → 0 < C.a c → ρ.u c ≠ 1 → c ∈ nonRelaxableContVars I C ℓG uG ρ := by
    intro C ρ c hcI hpos huc
    refine mem_nonRelaxableContVars_iff.mpr ⟨hcI, isNonRelaxable_iff.mpr fun h ↦ ?_⟩
    rcases isRelaxable_iff.mp h with h0 | ⟨_, hu⟩ | ⟨hneg, _⟩
    · linarith
    · exact huc hu
    · linarith
  have h2_nr1 := hnr_pos err3Reason (err3StateOf (toLex (1, 1))) 2 (by simp [I])
    (by simp [err3Reason]) (by rw [hs1]; norm_cast; norm_num)
  have h2_nr3 := hnr_pos err3Reason (err3StateOf (toLex (1, 3))) 2 (by simp [I])
    (by simp [err3Reason]) (by rw [hs3]; norm_cast; norm_num)
  have hS_eq :
      contReasonPreds I ℓG uG states err3StateOf (toLex (1, 3)) err3Reason = {toLex (1, 1)} := by
    ext i; rw [mem_contReasonPreds_iff, Finset.mem_singleton]; constructor
    · rintro ⟨hi_st, hi_lt, c, hc_nr, hc_var, hc_reas⟩
      simp only [states, Finset.mem_insert, Finset.mem_singleton] at hi_st
      rcases hi_st with rfl | rfl | rfl | rfl
      · rw [hs0] at hc_reas; simp at hc_reas
      · rfl
      · have hc3 : c = 3 := Option.some.inj (by rw [hs2] at hc_var; exact hc_var.symm)
        subst hc3
        exact False.elim ((isNonRelaxable_iff.mp (mem_nonRelaxableContVars_iff.mp hc_nr).2)
          (isRelaxable_iff.mpr (Or.inl (by simp [err3Reason]))))
      · exact False.elim (lt_irrefl _ hi_lt)
    · rintro rfl
      exact ⟨by simp [states],
        lt_of_le_of_ne ((lexLe_iff 1 1 1 3).mpr (Or.inr ⟨rfl, by omega⟩)) (by decide),
        2, h2_nr1, by rw [hs1], err3Cont1, by rw [hs1], by simp [err3Reason_def, err3Cont1_def]⟩
  have hC_agg_eq : C_agg = ⟨![2, -2, 0, 2], 1 / 50⟩ := by
    ext j
    · fin_cases j <;> simp [C_agg, err3Reason, err3Cont1]
    · simp [C_agg, err3Reason, err3Cont1]; norm_num
  have hfeas_agg : ¬ IsInfeasible C_agg (err3StateOf (toLex (1, 2))) := by
    rw [← not_isFeasible_iff, not_not]
    refine isFeasible_of_satisfies_err hbox₂ (x := ![1, 1, 0, (1 / 2 : ℝ)]) ?_
      (by simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_four, hC_agg_eq]; norm_num)
    rw [NodeState.mem_localBox_iff]; intro j
    fin_cases j <;> (rw [hs2]; dsimp; constructor; all_goals norm_cast)
    all_goals norm_num
  have hnr_i1 : nonRelaxableContVars I C_agg ℓG uG (err3StateOf (toLex (1, 1))) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
    rcases mem_nonRelaxableContVars_iff.mp hj with ⟨hjI, hnrj⟩
    refine (isNonRelaxable_iff.mp hnrj) (isRelaxable_iff.mpr ?_)
    fin_cases j
    · exact False.elim (hjI (by simp [I]))
    · exact False.elim (hjI (by simp [I]))
    · exact Or.inl (by simp [hC_agg_eq])
    · exact Or.inr (Or.inl ⟨by simp [hC_agg_eq], by simp [hs1, uG]⟩)
  have hloop :
      reduceMixedContLoop I ℓG uG states err3StateOf (err3StateOf (toLex (1, 2))) (toLex (1, 3))
        err3Reason = .reducedReason C_agg := by
    have hnr3 :
        (nonRelaxableContVars I err3Reason ℓG uG (err3StateOf (toLex (1, 3)))).Nonempty :=
      ⟨2, h2_nr3⟩
    have hS_ne :
        (contReasonPreds I ℓG uG states err3StateOf (toLex (1, 3)) err3Reason).Nonempty :=
      hS_eq ▸ Finset.singleton_nonempty (toLex (1, 1))
    have hmax :
        (contReasonPreds I ℓG uG states err3StateOf (toLex (1, 3)) err3Reason).max' hS_ne =
          toLex (1, 1) := by
      simp [hS_eq]
    rw [reduceMixedContLoop_def, (by decide : states.card = 4), reduceMixedContSteps_succ,
      dite_eq_left_of_eq_true (eq_true hnr3), dite_eq_left_of_eq_true (eq_true hS_ne)]
    dsimp only
    rw [hmax, show (err3StateOf (toLex (1, 1))).varidx = some 2 by rw [hs1], Option.getD_some,
      show (err3StateOf (toLex (1, 1))).reason = some err3Cont1 by rw [hs1], Option.getD_some,
      ite_eq_right_of_eq_false _ _ (eq_false hfeas_agg), reduceMixedContSteps_succ,
      dite_eq_right_of_eq_false (eq_false (by rw [hnr_i1]; exact Finset.not_nonempty_empty))]
  have hded_bin : deducedLower I (weakenCont I ℓG uG C_agg) (err3StateOf (toLex (1, 2))) 0 = 1 := by
    let C_bin := weakenCont I ℓG uG C_agg
    have hflt : Finset.univ.filter (· ∉ I) = ({2, 3} : Finset (Fin 4)) := by
      ext j; fin_cases j <;> simp [I]
    have hbin_rhs : C_bin.rhs = -99 / 50 := by
      rw [weakenCont_rhs, hflt, Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3),
        show termMaxAct (C_agg.a 2) (ℓG 2) (uG 2) = 0 by simp [hC_agg_eq],
        termMaxAct_of_pos (by simp [hC_agg_eq]) (by simp [ℓG, uG]), EReal.toReal_zero, zero_add]
      simp [hC_agg_eq, uG]; norm_num
    have hres_bin : resMaxAct C_bin (err3StateOf (toLex (1, 2))) 0 = ((-2 : ℝ) : EReal) := by
      rw [resMaxAct_eq_sum_erase, (by decide : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3})]
      simp only [Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
        Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
      have ht1 :
          termMaxAct (C_bin.a 1) ((err3StateOf (toLex (1, 2))).ℓ 1)
              ((err3StateOf (toLex (1, 2))).u 1) = ((-2 : ℝ) : EReal) := by
        rw [show C_bin.a 1 = -2 by simp [C_bin, I, hC_agg_eq],
          termMaxAct_of_neg (by norm_num) (by simp [hs2])]; simp [hs2]
      rw [ht1, show termMaxAct (C_bin.a 2) _ _ = 0 by simp [C_bin, I],
        show termMaxAct (C_bin.a 3) _ _ = 0 by simp [C_bin, I]]; simp
    rw [deducedLower_of_mem _ _ (by simp [I]), propBound_def, hres_bin, hbin_rhs,
      show C_bin.a 0 = 2 by simp [C_bin, I, hC_agg_eq], EReal.toReal_coe]
    exact_mod_cast
      (Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩ : ⌈((-99 / 50 : ℝ) - -2) / 2⌉ = 1)
  exact ⟨hwit_feas, hloop, hnr_i1,
    hnr_pos C_agg (err3StateOf (toLex (1, 2))) 3 (by simp [I]) (by simp [hC_agg_eq])
      (by rw [hs2]; norm_cast; norm_num),
    hnr_pos C_agg (err3StateOf (toLex (1, 3))) 3 (by simp [I]) (by simp [hC_agg_eq])
      (by rw [hs3]; norm_cast; norm_num),
    by simp [hC_agg_eq], hded_bin⟩

/-- Non-vacuity witness for `reduceMixedBinary_sound`: all hypotheses of `reduceMixedBinary_sound`
hold jointly on the four-state mixed-binary trace `err3StateOf` (`Fin 4`), returning a pure-binary
reduced constraint `C_red` whose resolution with `err3Conflict` (`-x₀ ≥ 0`) is infeasible at the
predecessor state `err3StateOf (toLex (1, 2))`. -/
theorem err3_reduceMixedBinary_sound_witness :
    let I : Set (Fin 4) := {0, 1}
    let ℓG : Fin 4 → EReal := fun _ ↦ 0
    let uG : Fin 4 → EReal := fun _ ↦ 1
    let states : Finset StateIndex := {toLex (1, 0), toLex (1, 1), toLex (1, 2), toLex (1, 3)}
    let X : Set (Fin 4 → ℝ) :=
      err3Cont1.halfspace ∩ err3Cont2.halfspace ∩ err3Reason.halfspace ∩ boundBox ℓG uG ∩
        mixedIntPoints I
    ∃ C_red : LinearConstraint (Fin 4),
      reduceMixedBinary I ℓG uG states err3StateOf (err3StateOf (toLex (1, 2))) (toLex (1, 3))
        err3Reason 0 = .reducedReason C_red ∧
      (∀ x ∈ X, C_red.Satisfies x) ∧
      (∀ j ∉ I, C_red.a j = 0) ∧
      IsFeasible err3Conflict (err3StateOf (toLex (1, 2))) ∧
      IsInfeasible err3Conflict (err3StateOf (toLex (1, 3))) ∧
      IsInfeasible (resolve err3Conflict C_red 0) (err3StateOf (toLex (1, 2))) := by
  intro I ℓG uG states X
  let predIdx : StateIndex → StateIndex := fun i ↦
    if i = toLex (1, 1) then toLex (1, 0) else toLex (1, 1)
  rcases err3_state_eqs with ⟨hs0, hs1, hs2, hs3⟩
  rcases err3_boxes with ⟨hbox0, hbox1, hbox2, _⟩
  rcases err3_tightens_edges with ⟨ht01, ht12, ht02⟩
  have h01 : (0 : EReal) ≤ 1 := le_of_lt (by norm_num : (0 : EReal) < 1)
  have h1b : (1 : EReal) ≠ ⊥ := EReal.coe_one ▸ EReal.coe_ne_bot 1
  have hboxG : IsExtendedBox ℓG uG := isExtendedBox_iff.mpr fun _ ↦ by simp [ℓG, uG, h01, h1b]
  have hlt01 : toLex (1, 0) < toLex (1, 1) :=
    lt_of_le_of_ne ((lexLe_iff 1 0 1 1).mpr (Or.inr ⟨rfl, by omega⟩)) (by decide)
  have hlt12 : toLex (1, 1) < toLex (1, 2) :=
    lt_of_le_of_ne ((lexLe_iff 1 1 1 2).mpr (Or.inr ⟨rfl, by omega⟩)) (by decide)
  have hlt23 : toLex (1, 2) < toLex (1, 3) :=
    lt_of_le_of_ne ((lexLe_iff 1 2 1 3).mpr (Or.inr ⟨rfl, by omega⟩)) (by decide)
  have hState_box : ∀ i ∈ states, i < toLex (1, 3) →
      (NodeState.ofBounds ℓG uG).Tightens (err3StateOf i) ∧
        IsExtendedBox (err3StateOf i).ℓ (err3StateOf i).u := by
    intro i hi hlt
    simp only [states, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact ⟨NodeState.tightens_iff.mpr ⟨fun j ↦ by fin_cases j <;> simp [hs0, ℓG, h01],
        fun j ↦ by fin_cases j <;> simp [hs0, uG]⟩, hbox0⟩
    · refine ⟨NodeState.tightens_iff.mpr ⟨fun j ↦ by fin_cases j <;> simp [hs1, ℓG, h01],
        fun j ↦ by fin_cases j <;> [simp [hs1, uG]; simp [hs1, uG];
          (rw [hs1, NodeState.ofBounds_u]; dsimp [uG];
           rw [← EReal.coe_one, EReal.coe_le_coe_iff]; norm_num);
          simp [hs1, uG]]⟩, hbox1⟩
    · refine ⟨NodeState.tightens_iff.mpr ⟨fun j ↦ by fin_cases j <;> simp [hs2, ℓG, h01],
        fun j ↦ by fin_cases j <;> [simp [hs2, uG]; simp [hs2, uG];
          (rw [hs2, NodeState.ofBounds_u]; dsimp [uG];
           rw [← EReal.coe_one, EReal.coe_le_coe_iff]; norm_num);
          (rw [hs2, NodeState.ofBounds_u]; dsimp [uG];
           rw [← EReal.coe_one, EReal.coe_le_coe_iff]; norm_num)]⟩, hbox2⟩
    · exact False.elim (lt_irrefl _ hlt)
  have ht_refl : ∀ ρ : NodeState (Fin 4), ρ.Tightens ρ := fun _ ↦
    NodeState.tightens_iff.mpr ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  have hTrace_tight : ∀ i ∈ states, ∀ j ∈ states, i ≤ j → j < toLex (1, 3) →
      (err3StateOf i).Tightens (err3StateOf j) := by
    intro i hi j hj hij hlt
    simp only [states, Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
    · exact ht_refl _
    · exact ht01
    · exact ht02
    · exact False.elim (lt_irrefl _ hlt)
    · exact False.elim (not_lt_of_ge hij hlt01)
    · exact ht_refl _
    · exact ht12
    · exact False.elim (lt_irrefl _ hlt)
    · exact False.elim (not_lt_of_ge hij (lt_trans hlt01 hlt12))
    · exact False.elim (not_lt_of_ge hij hlt12)
    · exact ht_refl _
    · exact False.elim (lt_irrefl _ hlt)
    · exact False.elim (not_lt_of_ge hij (lt_trans hlt01 (lt_trans hlt12 hlt23)))
    · exact False.elim (not_lt_of_ge hij (lt_trans hlt12 hlt23))
    · exact False.elim (not_lt_of_ge hij hlt23)
    · exact False.elim (lt_irrefl _ hlt)
  have hsound := reduceMixedBinary_sound (I := I) (ℓG := ℓG) (uG := uG) hboxG
    (states := states) (stateOf := err3StateOf) (predIdx := predIdx)
    (ρHatPre := err3StateOf (toLex (1, 2))) (idxHat := toLex (1, 3))
    (C_reason := err3Reason) (r := 0) (by simp [I])
    (fun j hj ↦ by rcases hj with rfl | rfl <;> simp [hs2]) err3_prop0 (X := X)
    (fun _ hx ↦ hx.1.2)
    (fun x hx j hj ↦ (mem_mixedIntPoints_iff.mp hx.2 j hj).elim fun z hz ↦ by
      rcases (mem_boundBox_iff.mp hx.1.2) j with ⟨hl, hu⟩
      have h0z : (0 : ℝ) ≤ z := hz ▸ EReal.coe_le_coe_iff.mp (by simpa [ℓG] using hl)
      have hz1 : (z : ℝ) ≤ 1 := hz ▸ EReal.coe_le_coe_iff.mp (by simpa [uG] using hu)
      have hzi : 0 ≤ z ∧ z ≤ 1 := ⟨by exact_mod_cast h0z, by exact_mod_cast hz1⟩
      rw [isBinary_iff, ← hz]; rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> simp)
    (fun _ hx ↦ LinearConstraint.mem_halfspace_iff.mp hx.1.1.2)
    (fun i hi C_cont hreas _ hx ↦ by
      simp only [states, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · simp [hs0] at hreas
      · simp only [hs1, Option.some.injEq] at hreas; subst hreas
        exact LinearConstraint.mem_halfspace_iff.mp hx.1.1.1.1
      · simp only [hs2, Option.some.injEq] at hreas; subst hreas
        exact LinearConstraint.mem_halfspace_iff.mp hx.1.1.1.2
      · simp only [hs3, Option.some.injEq] at hreas; subst hreas
        exact LinearConstraint.mem_halfspace_iff.mp hx.1.1.2)
    hState_box hTrace_tight
    (fun i hi _ ↦ hTrace_tight i hi (toLex (1, 2)) (by simp [states])
      (by simp only [states, Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl | rfl
          · exact le_of_lt (lt_trans hlt01 hlt12)
          · exact le_of_lt hlt12
          · exact le_rfl
          · exact False.elim (lt_irrefl _ (by assumption))) hlt23)
    (fun i hi hlt c C_cont hcI hvar hreas ↦ by
      simp only [states, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · simp [hs0] at hreas
      · simp only [hs1, Option.some.injEq] at hvar hreas; subst hvar; subst hreas
        dsimp only [predIdx, I]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        exact ⟨by simp [states], hlt01, err3_prop1⟩
      · simp only [hs2, Option.some.injEq] at hvar hreas; subst hvar; subst hreas
        have hne : toLex (1, 2) ≠ toLex (1, 1) := ne_of_gt hlt12
        dsimp only [predIdx, I]; rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
        exact ⟨by simp [states], hlt12, err3_prop2⟩
      · exact False.elim (lt_irrefl _ hlt))
    (fun i hi hlt c hcI hdiff ↦ by
      simp only [states, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exfalso; fin_cases c <;> simp [I, hs0, ℓG] at hcI hdiff
      · exfalso; fin_cases c <;> simp [I, hs1, ℓG] at hcI hdiff
      · exfalso; fin_cases c <;> simp [I, hs2, ℓG] at hcI hdiff
      · exact False.elim (lt_irrefl _ hlt))
    (fun i hi hlt c hcI hdiff ↦ by
      simp only [states, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exfalso; fin_cases c <;> simp [I, hs0, uG] at hcI hdiff
      · have hc2 : c = 2 := by fin_cases c <;> simp [I, hs1, uG] at hcI hdiff ⊢
        subst hc2
        exact ⟨toLex (1, 1), by simp [states], le_rfl, by simp [hs1],
          ⟨err3Cont1, by simp [hs1], by simp [err3Cont1_def]⟩, rfl⟩
      · fin_cases c
        · exact False.elim (hcI (by simp [I]))
        · exact False.elim (hcI (by simp [I]))
        · exact ⟨toLex (1, 1), by simp [states], le_of_lt hlt12, by simp [hs1],
            ⟨err3Cont1, by simp [hs1], by simp [err3Cont1_def]⟩, by simp [hs1, hs2]⟩
        · exact ⟨toLex (1, 2), by simp [states], le_rfl, by simp [hs2],
            ⟨err3Cont2, by simp [hs2], by simp [err3Cont2_def]⟩, rfl⟩
      · exact False.elim (lt_irrefl _ hlt))
    (fun c hcI hdiff ↦ by exfalso; fin_cases c <;> simp [I, hs2, ℓG] at hcI hdiff)
    (fun c hcI hdiff ↦ by
      fin_cases c
      · exact False.elim (hcI (by simp [I]))
      · exact False.elim (hcI (by simp [I]))
      · exact ⟨toLex (1, 1), by simp [states], lt_trans hlt12 hlt23, by simp [hs1],
          ⟨err3Cont1, by simp [hs1], by simp [err3Cont1_def]⟩, by simp [hs1, hs2]⟩
      · exact ⟨toLex (1, 2), by simp [states], hlt23, by simp [hs2],
          ⟨err3Cont2, by simp [hs2], by simp [err3Cont2_def]⟩, rfl⟩)
  have hwitX := (errata_reduceMixed_residual_cont_counterexample).1
  have hconfl_feas : IsFeasible err3Conflict (err3StateOf (toLex (1, 2))) :=
    isFeasible_of_satisfies_err hbox2 (x := ![0, 1, 0, 1 / 2])
      (by rw [NodeState.mem_localBox_iff]; intro j
          fin_cases j <;> (rw [hs2]; dsimp; constructor; all_goals norm_cast)
          all_goals norm_num)
      (by simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_four, err3Conflict])
  have hconfl_inf : IsInfeasible err3Conflict (err3StateOf (toLex (1, 3))) := by
    rw [isInfeasible_iff, maxAct_def, Fin.sum_univ_four, hs3]
    simp only [err3Conflict, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, termMaxAct_zero, add_zero]
    rw [termMaxAct_of_neg (by norm_num : (-1 : ℝ) < 0) (by norm_num : (1 : EReal) ≤ 1)]
    norm_cast
  cases hres : reduceMixedBinary I ℓG uG states err3StateOf (err3StateOf (toLex (1, 2)))
      (toLex (1, 3)) err3Reason 0 with
  | earlyConflict C' =>
    exfalso
    have hinfC' := hsound.2.1 C' hres
    have hsatC' : C'.Satisfies ![1, 1, 0, (1 / 2 : ℝ)] := by
      have h1 := hsound.1 ![1, 1, 0, (1 / 2 : ℝ)] hwitX
      rw [hres, ReduceMixedResult.constraint_earlyConflict] at h1; exact h1
    refine (isInfeasible_iff_forall_not_satisfies hbox2).mp hinfC' ![1, 1, 0, (1 / 2 : ℝ)] ?_ hsatC'
    rw [NodeState.mem_localBox_iff]; intro j
    fin_cases j <;> (rw [hs2]; dsimp; constructor; all_goals norm_cast)
    all_goals norm_num
  | reducedReason C_red =>
    have hvalid : ∀ x ∈ X, C_red.Satisfies x := fun x hx ↦ by
      have h1 := hsound.1 x hx
      rw [hres, ReduceMixedResult.constraint_reducedReason] at h1; exact h1
    rcases hsound.2.2 C_red hres with ⟨hsupp, hinf_res⟩
    exact ⟨C_red, rfl, hvalid, hsupp, hconfl_feas, hconfl_inf, hinf_res hconfl_feas hconfl_inf⟩

/-- Sign-blind continuous reason selection in Algorithm 3 (`\label{algo:ReduceMixed}`,
`mixedbinary.tex:159`), matching only `(stateOf i).varidx = some c` without checking bound-change
direction or opposite coefficient sign `C.a c * C_cont.a c < 0`. -/
noncomputable def contReasonPredsRaw {n : Type*} [Fintype n] (I : Set n)
    (ℓG uG : n → EReal) (states : Finset StateIndex) (stateOf : StateIndex → NodeState n)
    (idx : StateIndex) (C : LinearConstraint n) : Finset StateIndex := by
  classical
  exact states.filter fun i ↦ i < idx ∧ ∃ c ∈ nonRelaxableContVars I C ℓG uG (stateOf i),
    (stateOf i).varidx = some c

@[simp] lemma mem_contReasonPredsRaw_iff {n : Type*} [Fintype n] {I : Set n}
    {ℓG uG : n → EReal} {states : Finset StateIndex} {stateOf : StateIndex → NodeState n}
    {idx i : StateIndex} {C : LinearConstraint n} :
    i ∈ contReasonPredsRaw I ℓG uG states stateOf idx C ↔
      i ∈ states ∧ i < idx ∧ ∃ c ∈ nonRelaxableContVars I C ℓG uG (stateOf i),
        (stateOf i).varidx = some c := by
  classical simp [contReasonPredsRaw]

private noncomputable def chooseContVar {n : Type*} {s : Finset n} (h : s.Nonempty) : n :=
  h.choose

/-- Bounded fuel recursion using `contReasonPredsRaw` (Erratum 4 baseline). -/
noncomputable def reduceMixedContStepsRaw {n : Type*} [Fintype n] (fuel : ℕ) (I : Set n)
    (ℓG uG : n → EReal) (states : Finset StateIndex) (stateOf : StateIndex → NodeState n)
    (ρHatPre : NodeState n) (idx : StateIndex) (C : LinearConstraint n) : ReduceMixedResult n :=
  match fuel with
  | 0 => .reducedReason C
  | k + 1 =>
    if hnr : (nonRelaxableContVars I C ℓG uG (stateOf idx)).Nonempty then
      let S := contReasonPredsRaw I ℓG uG states stateOf idx C
      if hS : S.Nonempty then
        let idx' := S.max' hS
        let c := ((stateOf idx').varidx).getD (chooseContVar hnr)
        let C_cont := ((stateOf idx').reason).getD C
        let C' := resolve C C_cont c
        @ite _ (IsInfeasible C' ρHatPre) (Classical.propDecidable _) (.earlyConflict C')
          (reduceMixedContStepsRaw k I ℓG uG states stateOf ρHatPre idx' C')
      else .reducedReason C
    else .reducedReason C

/-- Raw continuous-elimination loop using `contReasonPredsRaw`. -/
noncomputable def reduceMixedContLoopRaw {n : Type*} [Fintype n] (I : Set n)
    (ℓG uG : n → EReal) (states : Finset StateIndex) (stateOf : StateIndex → NodeState n)
    (ρHatPre : NodeState n) (idxHat : StateIndex) (C_reason : LinearConstraint n) :
    ReduceMixedResult n :=
  reduceMixedContStepsRaw states.card I ℓG uG states stateOf ρHatPre idxHat C_reason

/-- Raw continuous-to-binary reduction using `reduceMixedContLoopRaw`. -/
noncomputable def reduceMixedContRaw {n : Type*} [Fintype n] (I : Set n)
    (ℓG uG : n → EReal) (states : Finset StateIndex) (stateOf : StateIndex → NodeState n)
    (ρHatPre : NodeState n) (idxHat : StateIndex) (C_reason : LinearConstraint n) :
    ReduceMixedResult n :=
  match reduceMixedContLoopRaw I ℓG uG states stateOf ρHatPre idxHat C_reason with
  | .earlyConflict C' => .earlyConflict C'
  | .reducedReason C' => .reducedReason (weakenCont I ℓG uG C')

/-- Raw mixed-binary reduction of Algorithm 3 using `contReasonPredsRaw`. -/
noncomputable def reduceMixedBinaryRaw {n : Type*} [Fintype n] (I : Set n)
    (ℓG uG : n → EReal) (states : Finset StateIndex) (stateOf : StateIndex → NodeState n)
    (ρHatPre : NodeState n) (idxHat : StateIndex) (C_reason : LinearConstraint n) (r : n) :
    ReduceMixedResult n :=
  match reduceMixedContRaw I ℓG uG states stateOf ρHatPre idxHat C_reason with
  | .earlyConflict C' => .earlyConflict C'
  | .reducedReason C_bin =>
    @ite _ (IsTightProp I C_bin ρHatPre r) (Classical.propDecidable _)
      (.reducedReason C_bin) (.reducedReason (cMIRReduceMixed I C_bin ρHatPre r))

private lemma tightens_refl_e4 {n : Type*} (ρ : NodeState n) : ρ.Tightens ρ :=
  NodeState.tightens_iff.mpr ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩

private lemma tightens_trans_e4 {n : Type*} {ρ₁ ρ₂ ρ₃ : NodeState n}
    (h12 : ρ₁.Tightens ρ₂) (h23 : ρ₂.Tightens ρ₃) : ρ₁.Tightens ρ₃ :=
  NodeState.tightens_iff.mpr
    ⟨fun j ↦ le_trans ((NodeState.tightens_iff.mp h12).1 j) ((NodeState.tightens_iff.mp h23).1 j),
     fun j ↦ le_trans ((NodeState.tightens_iff.mp h23).2 j) ((NodeState.tightens_iff.mp h12).2 j)⟩

private lemma reduceMixedContStepsRaw_step {n : Type*} [Fintype n] (k : ℕ) (I : Set n)
    (ℓG uG : n → EReal) (states : Finset StateIndex) (stateOf : StateIndex → NodeState n)
    (ρHatPre : NodeState n) (idx idx' : StateIndex) (C C_cont : LinearConstraint n) (c : n)
    (hnr : (nonRelaxableContVars I C ℓG uG (stateOf idx)).Nonempty)
    (hS : (contReasonPredsRaw I ℓG uG states stateOf idx C).Nonempty)
    (hmax : (contReasonPredsRaw I ℓG uG states stateOf idx C).max' hS = idx')
    (hvar : (stateOf idx').varidx = some c) (hreas : (stateOf idx').reason = some C_cont)
    (hfeas : ¬ IsInfeasible (resolve C C_cont c) ρHatPre) :
    reduceMixedContStepsRaw (k + 1) I ℓG uG states stateOf ρHatPre idx C =
      reduceMixedContStepsRaw k I ℓG uG states stateOf ρHatPre idx' (resolve C C_cont c) := by
  conv_lhs => unfold reduceMixedContStepsRaw
  rw [dite_eq_left_of_eq_true (eq_true hnr)]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hS)]
  rw [hmax, hvar, Option.getD_some, hreas, Option.getD_some]
  exact ite_eq_right_of_eq_false _ _ (eq_false hfeas)

private lemma reduceMixedContStepsRaw_stop_nr {n : Type*} [Fintype n] (k : ℕ) (I : Set n)
    (ℓG uG : n → EReal) (states : Finset StateIndex) (stateOf : StateIndex → NodeState n)
    (ρHatPre : NodeState n) (idx : StateIndex) (C : LinearConstraint n)
    (hnr : nonRelaxableContVars I C ℓG uG (stateOf idx) = ∅) :
    reduceMixedContStepsRaw (k + 1) I ℓG uG states stateOf ρHatPre idx C =
      .reducedReason C := by
  unfold reduceMixedContStepsRaw
  exact dite_eq_right_of_eq_false
    (eq_false (by rw [hnr]; exact Finset.not_nonempty_empty))

/-- Errata counterexample for sign-blind continuous selection in Algorithm 3 (`mixedbinary.tex:159`,
`\label{algo:ReduceMixed}`): on `Fin 4` (`I = {0, 1, 2}`, continuous `y = 3 ∈ [-10, 1]`), `C₁`
(`-x₁ - y ≥ -1`) narrows `u(y) := 0` and `C₂` (`-5 x₂ + y ≥ -5`) narrows `ℓ(y) := -5` before
`C_reason` (`2 x₀ + y ≥ 1`) propagates `x₀ ≥ 1` against `C_confl` (`-x₀ ≥ 0`). Without
opposite-sign filtering (`contReasonPredsRaw`), `reduceMixedBinaryRaw` picks the same-sign `C₂`
first and leaves `resolve C_confl ⟨![2, -2, -5, 0], -6⟩ 0` feasible, whereas repaired
`reduceMixedBinary` yields an infeasible resolvent. -/
theorem errata_reduceMixed_twoSided_counterexample :
    let I : Set (Fin 4) := {0, 1, 2}
    let ℓG : Fin 4 → EReal := ![0, 0, 0, ((-10 : ℝ) : EReal)]
    let uG : Fin 4 → EReal := ![1, 1, 1, 1]
    let C₁ : LinearConstraint (Fin 4) := ⟨![0, -1, 0, -1], -1⟩
    let C₂ : LinearConstraint (Fin 4) := ⟨![0, 0, -5, 1], -5⟩
    let C_reason : LinearConstraint (Fin 4) := ⟨![2, 0, 0, 1], 1⟩
    let C_confl : LinearConstraint (Fin 4) := ⟨![-1, 0, 0, 0], 0⟩
    let s0 : NodeState (Fin 4) :=
      { ℓ := ![0, 1, 0, ((-10 : ℝ) : EReal)], u := ![1, 1, 1, 1], varidx := some 1 }
    let s1 : NodeState (Fin 4) :=
      { ℓ := ![0, 1, 0, ((-10 : ℝ) : EReal)], u := ![1, 1, 1, 0],
        varidx := some 3, reason := some C₁ }
    let s2 : NodeState (Fin 4) :=
      { ℓ := ![0, 1, 0, ((-5 : ℝ) : EReal)], u := ![1, 1, 1, 0],
        varidx := some 3, reason := some C₂ }
    let s3 : NodeState (Fin 4) :=
      { ℓ := ![1, 1, 0, ((-5 : ℝ) : EReal)], u := ![1, 1, 1, 0],
        varidx := some 0, reason := some C_reason }
    let states : Finset StateIndex := {toLex (1, 0), toLex (1, 1), toLex (1, 2), toLex (1, 3)}
    let stateOf : StateIndex → NodeState (Fin 4) := fun i ↦
      if i = toLex (1, 0) then s0 else if i = toLex (1, 1) then s1
      else if i = toLex (1, 2) then s2 else s3
    let X : Set (Fin 4 → ℝ) :=
      C₁.halfspace ∩ C₂.halfspace ∩ C_reason.halfspace ∩ boundBox ℓG uG ∩ mixedIntPoints I
    PropagatesStep I C₁ s0 s1 3 ∧ PropagatesStep I C₂ s1 s2 3 ∧
    PropagatesStep I C_reason s2 s3 0 ∧ s2.ℓ 3 ≠ ℓG 3 ∧ s2.u 3 ≠ uG 3 ∧
    IsFeasible C_confl s2 ∧ IsInfeasible C_confl s3 ∧
    reduceMixedBinaryRaw I ℓG uG states stateOf s2 (toLex (1, 3)) C_reason 0 =
      .reducedReason ⟨![2, -2, -5, 0], -6⟩ ∧
    IsFeasible (resolve C_confl ⟨![2, -2, -5, 0], -6⟩ 0) s2 ∧
    ∃ C_red : LinearConstraint (Fin 4),
      reduceMixedBinary I ℓG uG states stateOf s2 (toLex (1, 3)) C_reason 0 =
        .reducedReason C_red ∧
      (∀ x ∈ X, C_red.Satisfies x) ∧ (∀ j ∉ I, C_red.a j = 0) ∧
      IsInfeasible (resolve C_confl C_red 0) s2 := by
  intro I ℓG uG C₁ C₂ C_reason C_confl s0 s1 s2 s3 states stateOf X
  have h01 : (0 : EReal) ≤ 1 := by simp
  have h1b : (1 : EReal) ≠ ⊥ := EReal.coe_one ▸ EReal.coe_ne_bot 1
  have h1t : (1 : EReal) ≠ ⊤ := EReal.coe_one ▸ EReal.coe_ne_top 1
  have hm10_0 : ((-10 : ℝ) : EReal) ≤ 0 := EReal.coe_le_coe_iff.mpr (by norm_num)
  have hm10_1 : ((-10 : ℝ) : EReal) ≤ 1 := by
    rw [← EReal.coe_one, EReal.coe_le_coe_iff]; norm_num
  have hboxG : IsExtendedBox ℓG uG := by
    rw [isExtendedBox_iff]; intro j; fin_cases j <;>
      [simp [ℓG, uG, h01, h1b]; simp [ℓG, uG, h01, h1b]; simp [ℓG, uG, h01, h1b];
       (change ((-10 : ℝ) : EReal) ≤ 1 ∧ ((-10 : ℝ) : EReal) ≠ ⊤ ∧ (1 : EReal) ≠ ⊥
        exact ⟨hm10_1, EReal.coe_ne_top _, h1b⟩)]
  have hbox0 : IsExtendedBox s0.ℓ s0.u := by
    rw [isExtendedBox_iff]; intro j; fin_cases j <;>
      [simp [s0, h01, h1b]; simp [s0, h1b, h1t]; simp [s0, h01, h1b];
       (change ((-10 : ℝ) : EReal) ≤ 1 ∧ ((-10 : ℝ) : EReal) ≠ ⊤ ∧ (1 : EReal) ≠ ⊥
        exact ⟨hm10_1, EReal.coe_ne_top _, h1b⟩)]
  have hbox1 : IsExtendedBox s1.ℓ s1.u := by
    rw [isExtendedBox_iff]; intro j; fin_cases j <;> simp [s1, h01, h1b, h1t]
  have hbox2 : IsExtendedBox s2.ℓ s2.u := by
    rw [isExtendedBox_iff]; intro j; fin_cases j <;> simp [s2, h01, h1b, h1t]
  have hbox3 : IsExtendedBox s3.ℓ s3.u := by
    rw [isExtendedBox_iff]; intro j; fin_cases j <;> simp [s3, h01, h1b, h1t]
  have hG0 : (NodeState.ofBounds ℓG uG).Tightens s0 :=
    NodeState.tightens_iff.mpr ⟨fun j ↦ by fin_cases j <;> simp [ℓG, s0, h01],
      fun j ↦ by fin_cases j <;> simp [uG, s0]⟩
  have ht01 : s0.Tightens s1 := NodeState.tightens_iff.mpr
    ⟨fun j ↦ by fin_cases j <;> simp [s0, s1], fun j ↦ by fin_cases j <;> simp [s0, s1, h01]⟩
  have ht12 : s1.Tightens s2 := NodeState.tightens_iff.mpr
    ⟨fun j ↦ by fin_cases j <;> [simp [s1, s2]; simp [s1, s2]; simp [s1, s2];
       (simp [s1, s2]; norm_num)],
     fun j ↦ by fin_cases j <;> simp [s1, s2]⟩
  have hprop1 : PropagatesStep I C₁ s0 s1 3 := by
    have hfeas : IsFeasible C₁ s0 :=
      isFeasible_of_satisfies_err hbox0 (x := ![0, 1, 0, -1])
        (NodeState.mem_localBox_iff.mpr fun j ↦ by
          fin_cases j <;> [simp [s0, h01]; simp [s0]; simp [s0, h01];
            (change ((-10 : ℝ) : EReal) ≤ ((-1 : ℝ) : EReal) ∧ ((-1 : ℝ) : EReal) ≤ 1
             exact ⟨EReal.coe_le_coe_iff.mpr (by norm_num),
               by rw [← EReal.coe_one, EReal.coe_le_coe_iff]; norm_num⟩)])
        (by simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_four, C₁])
    have hres : resMaxAct C₁ s0 3 = ((-1 : ℝ) : EReal) := by
      rw [resMaxAct_eq_sum_erase, (by decide : Finset.univ.erase (3 : Fin 4) = {0, 1, 2})]
      simp only [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
        Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]
      rw [show C₁.a 0 = 0 by simp [C₁], show C₁.a 2 = 0 by simp [C₁], termMaxAct_zero,
        termMaxAct_zero, termMaxAct_of_neg (by simp [C₁]) (by simp [s0])]
      simp [C₁, s0]
    have hpb : propBound C₁ s0 3 = 0 := by
      rw [propBound_def, hres, EReal.toReal_coe]; simp [C₁]
    have hdu : deducedUpper I C₁ s0 3 = 0 := by
      rw [deducedUpper_of_notMem _ _ (by simp [I]), hpb]
    refine propagatesStep_iff.mpr ⟨hbox0, hbox1, hfeas, hres ▸ EReal.coe_lt_top _,
      fun j hj ↦ by fin_cases j <;>
        [simp [s0, s1]; simp [s0, s1]; simp [s0, s1]; exact False.elim (hj rfl)],
      Or.inr ⟨by simp [C₁], by rw [hdu]; simp [s0], by rw [hdu]; simp [s1], by simp [s0, s1]⟩⟩
  have hprop2 : PropagatesStep I C₂ s1 s2 3 := by
    have hfeas : IsFeasible C₂ s1 :=
      isFeasible_of_satisfies_err hbox1 (x := ![0, 1, 0, 0])
        (NodeState.mem_localBox_iff.mpr fun j ↦ by
          fin_cases j <;> [simp [s1, h01]; simp [s1]; simp [s1, h01]; simp [s1]])
        (by simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_four, C₂])
    have hres : resMaxAct C₂ s1 3 = 0 := by
      rw [resMaxAct_eq_sum_erase, (by decide : Finset.univ.erase (3 : Fin 4) = {0, 1, 2})]
      simp only [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
        Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]
      rw [show C₂.a 0 = 0 by simp [C₂], show C₂.a 1 = 0 by simp [C₂], termMaxAct_zero,
        termMaxAct_zero, termMaxAct_of_neg (by simp [C₂]) (by simp [s1, h01])]
      simp [C₂, s1]
    have hpb : propBound C₂ s1 3 = -5 := by
      rw [propBound_def, hres, EReal.toReal_zero]; simp [C₂]
    have hdl : deducedLower I C₂ s1 3 = ((-5 : ℝ) : EReal) := by
      rw [deducedLower_of_notMem _ _ (by simp [I]), hpb]
    refine propagatesStep_iff.mpr ⟨hbox1, hbox2, hfeas, hres ▸ EReal.zero_lt_top,
      fun j hj ↦ by fin_cases j <;>
        [simp [s1, s2]; simp [s1, s2]; simp [s1, s2]; exact False.elim (hj rfl)],
      Or.inl ⟨by simp [C₂], by rw [hdl]; simp [s1]; norm_cast,
        by rw [hdl]; simp [s2], by simp [s1, s2]⟩⟩
  have hpropR : PropagatesStep I C_reason s2 s3 0 := by
    have hfeas : IsFeasible C_reason s2 :=
      isFeasible_of_satisfies_err hbox2 (x := ![1, 1, 0, 0])
        (NodeState.mem_localBox_iff.mpr fun j ↦ by
          fin_cases j <;> [simp [s2, h01]; simp [s2]; simp [s2, h01]; simp [s2]])
        (by simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_four, C_reason])
    have hres : resMaxAct C_reason s2 0 = 0 := by
      rw [resMaxAct_eq_sum_erase, (by decide : Finset.univ.erase (0 : Fin 4) = {1, 2, 3})]
      simp only [Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
        Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
      rw [show C_reason.a 1 = 0 by simp [C_reason], show C_reason.a 2 = 0 by simp [C_reason],
        termMaxAct_zero, termMaxAct_zero, termMaxAct_of_pos (by simp [C_reason]) (by simp [s2])]
      simp [C_reason, s2]
    have hpb : propBound C_reason s2 0 = 1 / 2 := by
      rw [propBound_def, hres, EReal.toReal_zero]; simp [C_reason]
    have hdl : deducedLower I C_reason s2 0 = 1 := by
      rw [deducedLower_of_mem _ _ (by simp [I]), hpb]
      exact_mod_cast (Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩ : ⌈(1 / 2 : ℝ)⌉ = 1)
    refine propagatesStep_iff.mpr ⟨hbox2, hbox3, hfeas, hres ▸ EReal.zero_lt_top,
      fun j hj ↦ by fin_cases j <;>
        [exact False.elim (hj rfl); simp [s2, s3]; simp [s2, s3]; simp [s2, s3]],
      Or.inl ⟨by simp [C_reason], by rw [hdl]; simp [s2], by rw [hdl]; simp [s3],
        by simp [s2, s3]⟩⟩
  have hState : stateOf (toLex (1, 0)) = s0 ∧ stateOf (toLex (1, 1)) = s1 ∧
      stateOf (toLex (1, 2)) = s2 ∧ stateOf (toLex (1, 3)) = s3 :=
    ⟨by simp [stateOf],
     by simp [stateOf, show toLex (1, 1) ≠ toLex (1, 0) by decide],
     by simp [stateOf, show toLex (1, 2) ≠ toLex (1, 0) by decide,
       show toLex (1, 2) ≠ toLex (1, 1) by decide],
     by simp [stateOf, show toLex (1, 3) ≠ toLex (1, 0) by decide,
       show toLex (1, 3) ≠ toLex (1, 1) by decide,
       show toLex (1, 3) ≠ toLex (1, 2) by decide]⟩
  have hconfl_feas : IsFeasible C_confl s2 :=
    isFeasible_of_satisfies_err hbox2 (x := ![0, 1, 0, 0])
      (NodeState.mem_localBox_iff.mpr fun j ↦ by
        fin_cases j <;> [simp [s2, h01]; simp [s2]; simp [s2, h01]; simp [s2]])
      (by simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_four, C_confl])
  have hconfl_inf : IsInfeasible C_confl s3 := by
    rw [isInfeasible_iff, maxAct_def, Fin.sum_univ_four]
    simp only [C_confl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      termMaxAct_zero, add_zero]
    rw [termMaxAct_of_neg (by norm_num : (-1 : ℝ) < 0) (by simp [s3])]
    simp [s3]
  have hnr_pos : ∀ (C : LinearConstraint (Fin 4)) (ρ : NodeState (Fin 4)),
      0 < C.a 3 → ρ.u 3 ≠ 1 → 3 ∈ nonRelaxableContVars I C ℓG uG ρ := fun C ρ hpos hu ↦
    mem_nonRelaxableContVars_iff.mpr ⟨by simp [I], isNonRelaxable_iff.mpr fun hrel ↦ by
      rcases isRelaxable_iff.mp hrel with h0 | ⟨_, hu'⟩ | ⟨hneg, _⟩
      · linarith
      · exact hu hu'
      · linarith⟩
  let C_agg1 : LinearConstraint (Fin 4) := resolve C_reason C₂ 3
  let C_agg2 : LinearConstraint (Fin 4) := resolve C_agg1 C₁ 3
  have hagg1_eq : C_agg1 = ⟨![2, 0, -5, 2], -4⟩ := by
    ext j; · fin_cases j <;> simp [C_agg1, C_reason, C₂]; norm_num
    · simp [C_agg1, C_reason, C₂]; norm_num
  have hagg2_eq : C_agg2 = ⟨![2, -2, -5, 0], -6⟩ := by
    ext j; · fin_cases j <;> simp [C_agg2, hagg1_eq, C₁]
    · simp [C_agg2, hagg1_eq, C₁]; norm_num
  have hraw : reduceMixedBinaryRaw I ℓG uG states stateOf s2 (toLex (1, 3)) C_reason 0 =
      .reducedReason ⟨![2, -2, -5, 0], -6⟩ := by
    have hS3 : contReasonPredsRaw I ℓG uG states stateOf (toLex (1, 3)) C_reason =
        {toLex (1, 1), toLex (1, 2)} := by
      ext i; simp only [mem_contReasonPredsRaw_iff, states, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hi_st, hi_lt, c, hc_nr, hc_var⟩
        rcases hi_st with rfl | rfl | rfl | rfl
        · have hc1 : c = 1 := Option.some.inj (by rw [hState.1] at hc_var; exact hc_var.symm)
          subst hc1; exact False.elim ((mem_nonRelaxableContVars_iff.mp hc_nr).1 (by simp [I]))
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim (lt_irrefl _ hi_lt)
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), by decide, 3,
            hnr_pos C_reason s1 (by simp [C_reason]) (by simp [s1]) |> (hState.2.1 ▸ ·),
            by simp [hState.2.1, s1]⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by decide, 3,
            hnr_pos C_reason s2 (by simp [C_reason]) (by simp [s2]) |> (hState.2.2.1 ▸ ·),
            by simp [hState.2.2.1, s2]⟩
    have hS2 : contReasonPredsRaw I ℓG uG states stateOf (toLex (1, 2)) C_agg1 =
        {toLex (1, 1)} := by
      ext i; simp only [mem_contReasonPredsRaw_iff, states, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hi_st, hi_lt, c, hc_nr, hc_var⟩
        rcases hi_st with rfl | rfl | rfl | rfl
        · have hc1 : c = 1 := Option.some.inj (by rw [hState.1] at hc_var; exact hc_var.symm)
          subst hc1; exact False.elim ((mem_nonRelaxableContVars_iff.mp hc_nr).1 (by simp [I]))
        · rfl
        · exact False.elim (lt_irrefl _ hi_lt)
        · exact False.elim (not_lt_of_ge (by decide : toLex (1, 2) ≤ toLex (1, 3)) hi_lt)
      · rintro rfl
        exact ⟨Or.inr (Or.inl rfl), by decide, 3,
          hnr_pos C_agg1 s1 (by simp [hagg1_eq]) (by simp [s1]) |> (hState.2.1 ▸ ·),
          by simp [hState.2.1, s1]⟩
    have hnr3 : (nonRelaxableContVars I C_reason ℓG uG (stateOf (toLex (1, 3)))).Nonempty :=
      ⟨3, hnr_pos C_reason s3 (by simp [C_reason]) (by simp [s3]) |> (hState.2.2.2 ▸ ·)⟩
    have hnr2 : (nonRelaxableContVars I C_agg1 ℓG uG (stateOf (toLex (1, 2)))).Nonempty :=
      ⟨3, hnr_pos C_agg1 s2 (by simp [hagg1_eq]) (by simp [s2]) |> (hState.2.2.1 ▸ ·)⟩
    have hnr1 : nonRelaxableContVars I C_agg2 ℓG uG (stateOf (toLex (1, 1))) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
      rcases mem_nonRelaxableContVars_iff.mp hj with ⟨hjI, hnrj⟩
      have hj3 : j = 3 := by fin_cases j <;> simp [I] at hjI ⊢
      subst hj3
      exact (isNonRelaxable_iff.mp hnrj) (isRelaxable_iff.mpr (Or.inl (by simp [hagg2_eq])))
    have hS3_ne :
        (contReasonPredsRaw I ℓG uG states stateOf (toLex (1, 3)) C_reason).Nonempty :=
      hS3 ▸ Finset.insert_nonempty _ _
    have hS2_ne :
        (contReasonPredsRaw I ℓG uG states stateOf (toLex (1, 2)) C_agg1).Nonempty :=
      hS2 ▸ Finset.singleton_nonempty _
    have hmax3 :
        (contReasonPredsRaw I ℓG uG states stateOf (toLex (1, 3)) C_reason).max' hS3_ne =
          toLex (1, 2) := by
      rw [Finset.max'_eq_iff]; simp only [hS3, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨Or.inr trivial, fun y hy ↦ by rcases hy with rfl | rfl <;> decide⟩
    have hmax2 :
        (contReasonPredsRaw I ℓG uG states stateOf (toLex (1, 2)) C_agg1).max' hS2_ne =
          toLex (1, 1) := by
      simp [hS2]
    have hfeas1 : ¬ IsInfeasible C_agg1 s2 := fun hinf ↦
      (isInfeasible_iff_forall_not_satisfies hbox2).mp hinf ![1, 1, 0, 0]
        (NodeState.mem_localBox_iff.mpr fun j ↦ by
          fin_cases j <;> [simp [s2, h01]; simp [s2]; simp [s2, h01]; simp [s2]])
        (by simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_four, hagg1_eq]
            norm_num)
    have hfeas2 : ¬ IsInfeasible C_agg2 s2 := fun hinf ↦
      (isInfeasible_iff_forall_not_satisfies hbox2).mp hinf ![1, 1, 0, 0]
        (NodeState.mem_localBox_iff.mpr fun j ↦ by
          fin_cases j <;> [simp [s2, h01]; simp [s2]; simp [s2, h01]; simp [s2]])
        (by simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_four, hagg2_eq])
    have hloop_raw :
        reduceMixedContLoopRaw I ℓG uG states stateOf s2 (toLex (1, 3)) C_reason =
          .reducedReason C_agg2 := by
      dsimp only [reduceMixedContLoopRaw]
      rw [show states.card = 4 by decide,
        reduceMixedContStepsRaw_step 3 I ℓG uG states stateOf s2 (toLex (1, 3)) (toLex (1, 2))
          C_reason C₂ 3 hnr3 hS3_ne hmax3 (by simp [hState.2.2.1, s2]) (by simp [hState.2.2.1, s2])
          hfeas1,
        reduceMixedContStepsRaw_step 2 I ℓG uG states stateOf s2 (toLex (1, 2)) (toLex (1, 1))
          C_agg1 C₁ 3 hnr2 hS2_ne hmax2 (by simp [hState.2.1, s1]) (by simp [hState.2.1, s1])
          hfeas2,
        reduceMixedContStepsRaw_stop_nr 1 I ℓG uG states stateOf s2 (toLex (1, 1)) C_agg2 hnr1]
    have hweak : weakenCont I ℓG uG C_agg2 = C_agg2 := by
      let : DecidablePred (· ∈ I) := Classical.decPred _
      have hflt : Finset.univ.filter (· ∉ I) = ({3} : Finset (Fin 4)) := by
        ext j; fin_cases j <;> simp [I]
      ext j
      · by_cases hj : j ∈ I
        · rw [weakenCont_a_of_mem ℓG uG C_agg2 hj]
        · have hj3 : j = 3 := by fin_cases j <;> simp [I] at hj ⊢
          subst hj3; rw [weakenCont_a_of_notMem ℓG uG C_agg2 hj]; simp [hagg2_eq]
      · rw [weakenCont_rhs, hflt, Finset.sum_singleton, show C_agg2.a 3 = 0 by simp [hagg2_eq],
          termMaxAct_zero, EReal.toReal_zero, sub_zero]
    have htight : IsTightProp I C_agg2 s2 0 := by
      have hres : resMaxAct C_agg2 s2 0 = ((-2 : ℝ) : EReal) := by
        rw [resMaxAct_eq_sum_erase, (by decide : Finset.univ.erase (0 : Fin 4) = {1, 2, 3})]
        simp only [Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
          Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
        rw [show C_agg2.a 3 = 0 by simp [hagg2_eq], termMaxAct_zero,
          termMaxAct_of_neg (by simp [hagg2_eq]) (by simp [s2]),
          termMaxAct_of_neg (by simp [hagg2_eq]) (by simp [s2])]
        simp [hagg2_eq, s2]
      have hpb : propBound C_agg2 s2 0 = (-2 : ℤ) := by
        rw [propBound_def, hres, EReal.toReal_coe]; simp [hagg2_eq]; norm_num
      exact isTightProp_iff.mpr (Or.inr ⟨-2, hpb.symm⟩)
    dsimp only [reduceMixedBinaryRaw, reduceMixedContRaw]
    rw [hloop_raw]
    dsimp only
    rw [hweak, ite_eq_left_of_eq_true _ _ (eq_true htight), hagg2_eq]
  have hraw_feas : IsFeasible (resolve C_confl ⟨![2, -2, -5, 0], -6⟩ 0) s2 :=
    isFeasible_of_satisfies_err hbox2 (x := ![0, 1, 0, 0])
      (NodeState.mem_localBox_iff.mpr fun j ↦ by
        fin_cases j <;> [simp [s2, h01]; simp [s2]; simp [s2, h01]; simp [s2]])
      (by simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_four, C_confl]; norm_num)
  have hlt01 : toLex (1, 0) < toLex (1, 1) := by decide
  have hlt12 : toLex (1, 1) < toLex (1, 2) := by decide
  have hlt23 : toLex (1, 2) < toLex (1, 3) := by decide
  have hsound := reduceMixedBinary_sound (I := I) (ℓG := ℓG) (uG := uG) hboxG
    (states := states) (stateOf := stateOf)
    (predIdx := fun i ↦ if i = toLex (1, 1) then toLex (1, 0) else toLex (1, 1))
    (ρHatPre := s2) (idxHat := toLex (1, 3)) (C_reason := C_reason) (r := 0)
    (by simp [I]) (fun j hj ↦ by rcases hj with rfl | rfl | rfl <;> simp [s2])
    (hState.2.2.2 ▸ hpropR) (X := X) (fun _ hx ↦ hx.1.2)
    (fun x hx j hj ↦ (mem_mixedIntPoints_iff.mp hx.2 j hj).elim fun z hz ↦ by
      rcases (mem_boundBox_iff.mp hx.1.2) j with ⟨hl, hu⟩
      have h0z : (0 : ℝ) ≤ z := hz ▸ EReal.coe_le_coe_iff.mp
        (by rcases hj with rfl | rfl | rfl <;> simpa [ℓG] using hl)
      have hz1 : (z : ℝ) ≤ 1 := hz ▸ EReal.coe_le_coe_iff.mp
        (by rcases hj with rfl | rfl | rfl <;> simpa [uG] using hu)
      have hzi : (0 : ℤ) ≤ z ∧ z ≤ 1 := ⟨by exact_mod_cast h0z, by exact_mod_cast hz1⟩
      rw [isBinary_iff, ← hz]; rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> simp)
    (fun _ hx ↦ LinearConstraint.mem_halfspace_iff.mp hx.1.1.2)
    (fun i hi C_c hreas _ hx ↦ by
      simp only [states, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · simp [hState, s0] at hreas
      · simp only [hState, s1, Option.some.injEq] at hreas; subst hreas
        exact LinearConstraint.mem_halfspace_iff.mp hx.1.1.1.1
      · simp only [hState, s2, Option.some.injEq] at hreas; subst hreas
        exact LinearConstraint.mem_halfspace_iff.mp hx.1.1.1.2
      · simp only [hState, s3, Option.some.injEq] at hreas; subst hreas
        exact LinearConstraint.mem_halfspace_iff.mp hx.1.1.2)
    (fun i hi hlt ↦ by
      simp only [states, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact ⟨by rw [hState.1]; exact hG0, hState.1 ▸ hbox0⟩
      · exact ⟨by rw [hState.2.1]; exact tightens_trans_e4 hG0 ht01, hState.2.1 ▸ hbox1⟩
      · exact ⟨by rw [hState.2.2.1]; exact tightens_trans_e4 hG0 (tightens_trans_e4 ht01 ht12),
          hState.2.2.1 ▸ hbox2⟩
      · exact False.elim (lt_irrefl _ hlt))
    (fun i hi j hj hij hlt ↦ by
      simp only [states, Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
        first | exact False.elim (lt_irrefl _ hlt) | exact absurd hij (by decide) |
          (rw [hState.1]; exact tightens_refl_e4 _) |
          (rw [hState.2.1]; exact tightens_refl_e4 _) |
          (rw [hState.2.2.1]; exact tightens_refl_e4 _) |
          (rw [hState.1, hState.2.1]; exact ht01) |
          (rw [hState.2.1, hState.2.2.1]; exact ht12) |
          (rw [hState.1, hState.2.2.1]; exact tightens_trans_e4 ht01 ht12))
    (fun i hi hlt ↦ by
      simp only [states, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · rw [hState.1]; exact tightens_trans_e4 ht01 ht12
      · rw [hState.2.1]; exact ht12
      · rw [hState.2.2.1]; exact tightens_refl_e4 _
      · exact False.elim (lt_irrefl _ hlt))
    (fun i hi hlt c C_c hcI hvar hreas ↦ by
      simp only [states, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · have hc : c = 1 := by simpa [hState, s0] using hvar.symm
        subst hc; exact False.elim (hcI (by simp [I]))
      · simp only [hState, s1, Option.some.injEq] at hvar hreas; subst hvar; subst hreas
        exact ⟨by simp [states], hlt01,
          by rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), hState.1, hState.2.1]; exact hprop1⟩
      · simp only [hState, s2, Option.some.injEq] at hvar hreas; subst hvar; subst hreas
        have hne : toLex (1, 2) ≠ toLex (1, 1) := by decide
        exact ⟨by simp [states, hne],
          by rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]; exact hlt12,
          by rw [ite_eq_right_of_eq_false _ _ (eq_false hne), hState.2.1, hState.2.2.1]
             exact hprop2⟩
      · exact False.elim (lt_irrefl _ hlt))
    (fun i hi hlt c hcI hdiff ↦ by
      simp only [states, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exfalso; fin_cases c <;> simp [I, hState, s0, ℓG] at hcI hdiff
      · exfalso; fin_cases c <;> simp [I, hState, s1, ℓG] at hcI hdiff
      · have hc3 : c = 3 := by fin_cases c <;> simp [I, hState, s2, ℓG] at hcI hdiff ⊢
        subst hc3; exact ⟨toLex (1, 2), by simp [states], le_rfl, by simp [hState, s2],
          ⟨C₂, by simp [hState, s2], by simp [C₂]⟩, rfl⟩
      · exact False.elim (lt_irrefl _ hlt))
    (fun i hi hlt c hcI hdiff ↦ by
      simp only [states, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exfalso; fin_cases c <;> simp [I, hState, s0, uG] at hcI hdiff
      · have hc3 : c = 3 := by fin_cases c <;> simp [I, hState, s1, uG] at hcI hdiff ⊢
        subst hc3; exact ⟨toLex (1, 1), by simp [states], le_rfl, by simp [hState, s1],
          ⟨C₁, by simp [hState, s1], by simp [C₁]⟩, rfl⟩
      · have hc3 : c = 3 := by fin_cases c <;> simp [I, hState, s2, uG] at hcI hdiff ⊢
        subst hc3; exact ⟨toLex (1, 1), by simp [states], le_of_lt hlt12, by simp [hState, s1],
          ⟨C₁, by simp [hState, s1], by simp [C₁]⟩, by simp [hState, s1, s2]⟩
      · exact False.elim (lt_irrefl _ hlt))
    (fun c hcI hdiff ↦ by
      have hc3 : c = 3 := by fin_cases c <;> simp [I, s2, ℓG] at hcI hdiff ⊢
      subst hc3; exact ⟨toLex (1, 2), by simp [states], hlt23, by simp [hState, s2],
        ⟨C₂, by simp [hState, s2], by simp [C₂]⟩, rfl⟩)
    (fun c hcI hdiff ↦ by
      have hc3 : c = 3 := by fin_cases c <;> simp [I, s2, uG] at hcI hdiff ⊢
      subst hc3; exact ⟨toLex (1, 1), by simp [states], lt_trans hlt12 hlt23, by simp [hState, s1],
        ⟨C₁, by simp [hState, s1], by simp [C₁]⟩, by simp [hState, s1, s2]⟩)
  have hwit_loc : (![1, 1, 0, 0] : Fin 4 → ℝ) ∈ s2.localBox := by
    rw [NodeState.mem_localBox_iff]; intro j
    fin_cases j <;> [simp [s2, h01]; simp [s2]; simp [s2, h01]; simp [s2]]
  have hwitX : (![1, 1, 0, 0] : Fin 4 → ℝ) ∈ X := by
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_four, C₁]
    · simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_four, C₂]
    · simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_four, C_reason]
    · rw [mem_boundBox_iff]; intro j
      fin_cases j <;> [simp [ℓG, uG, h01]; simp [ℓG, uG, h01]; simp [ℓG, uG, h01];
        exact ⟨hm10_0, h01⟩]
    · exact mem_mixedIntPoints_iff.mpr fun j hj ↦ by
        rcases hj with rfl | rfl | rfl <;>
          [exact ⟨1, by simp⟩; exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]
  have hs2_diffℓ : s2.ℓ 3 ≠ ℓG 3 := by
    simp only [s2, ℓG, Matrix.cons_val, ne_eq, EReal.coe_eq_coe_iff]; norm_num
  have hs2_diffu : s2.u 3 ≠ uG 3 := by simp [s2, uG]
  refine ⟨hprop1, hprop2, hpropR, hs2_diffℓ, hs2_diffu, hconfl_feas, hconfl_inf, hraw,
    hraw_feas, ?_⟩
  cases hres : reduceMixedBinary I ℓG uG states stateOf s2 (toLex (1, 3)) C_reason 0 with
  | earlyConflict C' =>
    exfalso
    have hinfC' := hsound.2.1 C' hres
    have hsatC' : C'.Satisfies ![1, 1, 0, 0] := by
      have h1 := hsound.1 ![1, 1, 0, 0] hwitX
      rw [hres, ReduceMixedResult.constraint_earlyConflict] at h1; exact h1
    exact (isInfeasible_iff_forall_not_satisfies hbox2).mp hinfC' ![1, 1, 0, 0] hwit_loc hsatC'
  | reducedReason C_red =>
    rcases hsound.2.2 C_red hres with ⟨hsupp, hinf_res⟩
    exact ⟨C_red, rfl, fun x hx ↦ by
      have h1 := hsound.1 x hx; rw [hres, ReduceMixedResult.constraint_reducedReason] at h1
      exact h1, hsupp, hinf_res hconfl_feas (hState.2.2.2 ▸ hconfl_inf)⟩

/-- Literal `while`-loop version of Algorithm 2 (`\label{algo:ReduceSAT}`,
`conflicts01.tex:339-356`) without coefficient tightening in the empty-schedule base case `L = []`.
-/
noncomputable def reduceSATRaw {n : Type*} [Fintype n] (Cconfl Creason : LinearConstraint n)
    (ρ : NodeState n) (r : n) : List n → LinearConstraint n
  | [] => Creason
  | s :: L => @ite (LinearConstraint n) (IsFeasible (resolve Creason Cconfl r) ρ)
      (Classical.propDecidable _) (reduceSATRaw Cconfl (reduceCTStep Creason s) ρ r L) Creason

/-- Errata counterexample for Algorithm 2's empty-`P` base case (`\label{algo:ReduceSAT}`,
`conflicts01.tex:339-356`): on `Fin 1` with `C : x₀ ≥ 1/2` (`0 < C.rhs < 1`), `ρPre = [0, 1]`,
`ρPost = [1, 1]`, and `Cconfl : -20 x₀ ≥ -10`, `ReasonForm C ρPre ρPost 0` holds and
`activeUpperVars ρPre 0 = ∅`. The literal loop `reduceSATRaw ... []` returns `C` un-tightened,
leaving `resolve C Cconfl 0` feasible, whereas repaired `reduceSAT` tightens `C.a 0` to `1/2` and
makes the resolvent infeasible (`reduceSAT_valid_and_infeasible`). -/
theorem errata_reduceSAT_empty_P_counterexample :
    let C : LinearConstraint (Fin 1) := ⟨![1], 1 / 2⟩
    let Cconfl : LinearConstraint (Fin 1) := ⟨![-20], -10⟩
    let ρPre : NodeState (Fin 1) := NodeState.ofBounds ![0] ![1]
    let ρPost : NodeState (Fin 1) := NodeState.ofBounds ![1] ![1]
    ReasonForm C ρPre ρPost 0 ∧ activeUpperVars ρPre 0 = ∅ ∧
    IsFeasible Cconfl ρPre ∧ IsInfeasible Cconfl ρPost ∧
    reduceSATRaw Cconfl C ρPre 0 [] = C ∧
    IsFeasible (resolve (reduceSATRaw Cconfl C ρPre 0 []) Cconfl 0) ρPre ∧
    IsInfeasible (resolve (reduceSAT Cconfl C ρPre 0 []) Cconfl 0) ρPre := by
  intro C Cconfl ρPre ρPost
  have h01 : (0 : EReal) ≤ 1 := by simp
  have h1b : (1 : EReal) ≠ ⊥ := EReal.coe_one ▸ EReal.coe_ne_bot 1
  have h1t : (1 : EReal) ≠ ⊤ := EReal.coe_one ▸ EReal.coe_ne_top 1
  have hboxPre : IsExtendedBox ρPre.ℓ ρPre.u := by
    rw [isExtendedBox_iff]; intro j; fin_cases j; simp [ρPre, h01, h1b]
  have hboxPost : IsExtendedBox ρPost.ℓ ρPost.u := by
    rw [isExtendedBox_iff]; intro j; fin_cases j; simp [ρPost, h1b, h1t]
  have hfeasC : IsFeasible C ρPre :=
    isFeasible_of_satisfies_err hboxPre (x := ![1])
      (NodeState.mem_localBox_iff.mpr fun j ↦ by fin_cases j; simp [ρPre, h01])
      (by simp [LinearConstraint.satisfies_iff, dotProduct, C]; norm_num)
  have hresC : resMaxAct C ρPre 0 = 0 := by
    rw [resMaxAct_eq_sum_erase, (by decide : Finset.univ.erase (0 : Fin 1) = ∅)]; simp
  have hpb : propBound C ρPre 0 = 1 / 2 := by
    rw [propBound_def, hresC, EReal.toReal_zero]; simp [C]
  have hdl : deducedLower Set.univ C ρPre 0 = 1 := by
    rw [deducedLower_of_mem _ _ (Set.mem_univ 0), hpb]
    exact_mod_cast (Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩ : ⌈(1 / 2 : ℝ)⌉ = 1)
  have hprop : PropagatesStep Set.univ C ρPre ρPost 0 :=
    propagatesStep_iff.mpr ⟨hboxPre, hboxPost, hfeasC, hresC ▸ EReal.zero_lt_top,
      fun j hj ↦ by fin_cases j; exact False.elim (hj rfl),
      Or.inl ⟨by simp [C], by rw [hdl]; simp [ρPre], by rw [hdl]; simp [ρPost],
        by simp [ρPre, ρPost]⟩⟩
  have hntight : ¬ IsTightProp Set.univ C ρPre 0 := by
    rw [isTightProp_iff, hpb]; rintro (h | ⟨z, hz⟩)
    · exact h (Set.mem_univ 0)
    · have hz0 : (0 : ℤ) < z := by exact_mod_cast (show (0 : ℝ) < z by linarith)
      have hz1 : z < (1 : ℤ) := by exact_mod_cast (show (z : ℝ) < 1 by linarith)
      omega
  have hrf : ReasonForm C ρPre ρPost 0 := reasonForm_iff.mpr
    ⟨fun j ↦ by fin_cases j; simp [ρPre], by simp [ρPre], by simp [ρPre], by simp [C],
     fun j hj ↦ by fin_cases j; exact False.elim (hj rfl), hprop, hntight⟩
  have hP : activeUpperVars ρPre 0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
    fin_cases j; exact (mem_activeUpperVars_iff.mp hj).1 rfl
  have hfeasCf : IsFeasible Cconfl ρPre :=
    isFeasible_of_satisfies_err hboxPre (x := ![0])
      (NodeState.mem_localBox_iff.mpr fun j ↦ by fin_cases j; simp [ρPre, h01])
      (by simp [LinearConstraint.satisfies_iff, dotProduct, Cconfl])
  have hinfCf : IsInfeasible Cconfl ρPost := by
    rw [isInfeasible_iff, maxAct_def, Fin.sum_univ_one]
    have hℓ1 : ρPost.ℓ 0 = 1 := by simp [ρPost]
    have hu1 : ρPost.u 0 = 1 := by simp [ρPost]
    rw [hℓ1, hu1, termMaxAct_of_neg (by simp [Cconfl]) le_rfl]
    simp [Cconfl]; norm_num
  have hraw_feas : IsFeasible (resolve (reduceSATRaw Cconfl C ρPre 0 []) Cconfl 0) ρPre :=
    isFeasible_of_satisfies_err hboxPre (x := ![0])
      (NodeState.mem_localBox_iff.mpr fun j ↦ by fin_cases j; simp [ρPre, h01])
      (by simp [reduceSATRaw, LinearConstraint.satisfies_iff, dotProduct, C, Cconfl]; norm_num)
  have hrep_inf := (reduceSAT_valid_and_infeasible (Cconfl := Cconfl) hrf List.nodup_nil
    fun _ hm ↦ False.elim (List.not_mem_nil hm)).2.2
    (fun s ↦ by rw [hP]; exact ⟨fun hm ↦ False.elim (List.not_mem_nil hm),
      fun hm ↦ False.elim (Finset.notMem_empty s hm)⟩)
    hfeasCf hinfCf
  exact ⟨hrf, hP, hfeasCf, hinfCf, rfl, hraw_feas, hrep_inf⟩

end Papers.arxiv_2410_15110
