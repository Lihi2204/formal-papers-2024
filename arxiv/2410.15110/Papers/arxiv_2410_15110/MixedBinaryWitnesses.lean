module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioni Mexi, Felipe Serrano, Timo Berthold,
   Ambros Gleixner, Jakob Nordström, "Cut-based Conflict Analysis in Mixed Integer
   Programming", arXiv:2410.15110 (v2), https://arxiv.org/abs/2410.15110. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15110.MixedBinarySoundness
public import Papers.arxiv_2410_15110.MixedBinaryExamples
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Vacuity Witnesses for Mixed-Binary Soundness

This module instantiates `reduceMixedBinary_sound` (`MixedBinarySoundness.lean`) concretely on:

1. Example 2/3 (`chapters/mixedbinary.tex:16-33, 177-186` of `arXiv:2410.15110v2`), where
   continuous variable `y₂ ∈ [-1, 1]` undergoes two-sided bound tightenings (`ex2C4` sets
   `u(y₂) := 0` and `ex2C5` sets `ℓ(y₂) := 0`), confirming `reduceMixedBinary_sound` requires no
   one-sided bound hypothesis (`ex3_reduceMixedBinary_sound_witness`).
2. A half-infinite continuous MIP (`y, z ∈ [0, +∞)`, `uG 1 = uG 2 = ⊤`), confirming
   `reduceMixedBinary_sound` requires no finite-continuous-bound restriction
   (`unboundedCont_reduceMixedBinary_sound_witness`).

## Main declarations

- `Papers.«arxiv-2410.15110».ex3Seq`, `Papers.«arxiv-2410.15110».ex3Seq_def`.
- `Papers.«arxiv-2410.15110».ex3_reduceMixedBinary_sound_witness`,
  `Papers.«arxiv-2410.15110».unboundedCont_reduceMixedBinary_sound_witness`.

## Source correspondence

Compiled source in `chapters/mixedbinary.tex`
(`arXiv:2410.15110v2`):

- Examples 2–3 (lines 16–33, 177–186): `ex3Seq`, `ex3_reduceMixedBinary_sound_witness`.
- Definition of MIP (`chapters/preliminaries.tex`, lines 25–26) and Algorithm 3
  (`\label{algo:ReduceMixed}`): `unboundedCont_reduceMixedBinary_sound_witness`.
-/

public section

namespace Papers.arxiv_2410_15110

open scoped Matrix
open BoxProjection Optimization

private lemma tightens_refl_w {n : Type*} (ρ : NodeState n) : ρ.Tightens ρ :=
  NodeState.tightens_iff.mpr ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩

private lemma tightens_trans_w {n : Type*} {ρ₁ ρ₂ ρ₃ : NodeState n}
    (h12 : ρ₁.Tightens ρ₂) (h23 : ρ₂.Tightens ρ₃) : ρ₁.Tightens ρ₃ :=
  NodeState.tightens_iff.mpr
    ⟨fun j ↦ le_trans ((NodeState.tightens_iff.mp h12).1 j) ((NodeState.tightens_iff.mp h23).1 j),
     fun j ↦ le_trans ((NodeState.tightens_iff.mp h23).2 j) ((NodeState.tightens_iff.mp h12).2 j)⟩

private lemma tightens_seq_w {n : Type*} (seq : ℕ → NodeState n) (N : ℕ)
    (hstep : ∀ k, k < N → (seq k).Tightens (seq (k + 1))) :
    ∀ a b, a ≤ b → b ≤ N → (seq a).Tightens (seq b) := by
  intro a b hab hbN
  induction b with
  | zero => rw [Nat.le_zero.mp hab]; exact tightens_refl_w _
  | succ k ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact tightens_refl_w _
    · exact tightens_trans_w (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hbN))
        (hstep k (Nat.lt_of_succ_le hbN))

private lemma isFeasible_of_sat_w {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρ : NodeState n} (hbox : IsExtendedBox ρ.ℓ ρ.u) {x : n → ℝ}
    (hx : x ∈ ρ.localBox) (hsat : C.Satisfies x) : IsFeasible C ρ := by
  by_contra h
  exact (isInfeasible_iff_forall_not_satisfies hbox).mp (not_isFeasible_iff.mp h) x hx hsat

private lemma propagatesStep_congr_bounds_w {n : Type*} [Fintype n] {I : Set n}
    {C : LinearConstraint n} {ρ₁ ρ₁' ρ₂ ρ₂' : NodeState n} {r : n}
    (h1ℓ : ρ₁'.ℓ = ρ₁.ℓ) (h1u : ρ₁'.u = ρ₁.u) (h2ℓ : ρ₂'.ℓ = ρ₂.ℓ) (h2u : ρ₂'.u = ρ₂.u)
    (hprop : PropagatesStep I C ρ₁ ρ₂ r) : PropagatesStep I C ρ₁' ρ₂' r := by
  rcases propagatesStep_iff.mp hprop with ⟨hbox1, hbox2, hfeas, hres, hother, hdir⟩
  have hrm : resMaxAct C ρ₁' r = resMaxAct C ρ₁ r := by simp [resMaxAct_def, h1ℓ, h1u]
  have hm : maxAct C ρ₁' = maxAct C ρ₁ := by simp [maxAct_def, h1ℓ, h1u]
  have hpb : propBound C ρ₁' r = propBound C ρ₁ r := by simp [propBound_def, hrm]
  have hdl : deducedLower I C ρ₁' r = deducedLower I C ρ₁ r := by
    by_cases hr : r ∈ I <;> simp [hr, deducedLower_of_mem, deducedLower_of_notMem, hpb]
  have hdu : deducedUpper I C ρ₁' r = deducedUpper I C ρ₁ r := by
    by_cases hr : r ∈ I <;> simp [hr, deducedUpper_of_mem, deducedUpper_of_notMem, hpb]
  refine propagatesStep_iff.mpr ⟨by simpa [h1ℓ, h1u] using hbox1, by simpa [h2ℓ, h2u] using hbox2,
    by rw [isFeasible_iff, hm]; exact isFeasible_iff.mp hfeas, by rw [hrm]; exact hres,
    fun j hj ↦ by simpa [h1ℓ, h1u, h2ℓ, h2u] using hother j hj, ?_⟩
  rcases hdir with ⟨ha, hlt, hℓ, hu⟩ | ⟨ha, hlt, hu, hℓ⟩
  · exact Or.inl ⟨ha, by rw [hdl]; simpa [h1ℓ] using hlt, by rw [hdl]; simpa [h2ℓ] using hℓ,
      by simpa [h1u, h2u] using hu⟩
  · exact Or.inr ⟨ha, by rw [hdu]; simpa [h1u] using hlt, by rw [hdu]; simpa [h2u] using hu,
      by simpa [h1ℓ, h2ℓ] using hℓ⟩

/-- Six-state propagation trace `s₀ → s₁ → s₂ → s₃ → s₄ → s₅` formalizing Example 2/3
(`mixedbinary.tex:29-33`). -/
noncomputable def ex3Seq (k : ℕ) : NodeState (Fin 5) :=
  if k = 0 then
    { ℓ := ![0, 0, 0, 0, ((-1 : ℝ) : EReal)], u := ![1, 0, 1, 1, 1], varidx := some 1 }
  else if k = 1 then
    { ℓ := ![0, 0, 0, 0, ((-1 : ℝ) : EReal)], u := ![1, 0, 1, 1, 0],
      varidx := some 4, reason := some ex2C4 }
  else if k = 2 then
    { ℓ := ![0, 0, 0, 0, ((-1 : ℝ) : EReal)], u := ![1, 0, 0, 1, 0],
      varidx := some 2, reason := some ex2C5 }
  else if k = 3 then
    { ℓ := ![0, 0, 0, 0, 0], u := ![1, 0, 0, 1, 0], varidx := some 4, reason := some ex2C5 }
  else if k = 4 then
    { ℓ := ex2LocalPre.ℓ, u := ex2LocalPre.u, varidx := some 3, reason := some ex2C1 }
  else
    { ℓ := ex2LocalPost.ℓ, u := ex2LocalPost.u, varidx := some 0, reason := some ex2C2 }

lemma ex3Seq_def (k : ℕ) : ex3Seq k =
    if k = 0 then
      { ℓ := ![0, 0, 0, 0, ((-1 : ℝ) : EReal)], u := ![1, 0, 1, 1, 1], varidx := some 1 }
    else if k = 1 then
      { ℓ := ![0, 0, 0, 0, ((-1 : ℝ) : EReal)], u := ![1, 0, 1, 1, 0],
        varidx := some 4, reason := some ex2C4 }
    else if k = 2 then
      { ℓ := ![0, 0, 0, 0, ((-1 : ℝ) : EReal)], u := ![1, 0, 0, 1, 0],
        varidx := some 2, reason := some ex2C5 }
    else if k = 3 then
      { ℓ := ![0, 0, 0, 0, 0], u := ![1, 0, 0, 1, 0], varidx := some 4, reason := some ex2C5 }
    else if k = 4 then
      { ℓ := ex2LocalPre.ℓ, u := ex2LocalPre.u, varidx := some 3, reason := some ex2C1 }
    else
      { ℓ := ex2LocalPost.ℓ, u := ex2LocalPost.u, varidx := some 0, reason := some ex2C2 } := by
  rfl

private lemma ex3Seq_boxes : ∀ k ≤ 5, IsExtendedBox (ex3Seq k).ℓ (ex3Seq k).u := by
  have h01 : (0 : EReal) ≤ 1 := by simp
  have h1b : (1 : EReal) ≠ ⊥ := EReal.coe_one ▸ EReal.coe_ne_bot 1
  have h1t : (1 : EReal) ≠ ⊤ := EReal.coe_one ▸ EReal.coe_ne_top 1
  have hm11 : ((-1 : ℝ) : EReal) ≤ 1 := by
    rw [← EReal.coe_one, EReal.coe_le_coe_iff]; norm_num
  have h34_0 : (0 : EReal) ≤ ((3 / 4 : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (by norm_num)
  have h34b : ((3 / 4 : ℝ) : EReal) ≠ ⊥ := EReal.coe_ne_bot _
  intro k hk; interval_cases k
  · rw [isExtendedBox_iff]; intro j; fin_cases j <;>
      [simp [ex3Seq_def, h01, h1b]; simp [ex3Seq_def]; simp [ex3Seq_def, h01, h1b];
       simp [ex3Seq_def, h01, h1b];
       (rw [ex3Seq_def]
        change ((-1 : ℝ) : EReal) ≤ 1 ∧ ((-1 : ℝ) : EReal) ≠ ⊤ ∧ (1 : EReal) ≠ ⊥
        exact ⟨hm11, EReal.coe_ne_top _, h1b⟩)]
  · rw [isExtendedBox_iff]; intro j; fin_cases j <;> simp [ex3Seq_def, h01, h1b]
  · rw [isExtendedBox_iff]; intro j; fin_cases j <;> simp [ex3Seq_def, h01, h1b]
  · rw [isExtendedBox_iff]; intro j; fin_cases j <;> simp [ex3Seq_def, h01, h1b]
  · rw [isExtendedBox_iff]; intro j; fin_cases j <;>
      simp [ex3Seq_def, ex2LocalPre_def, h01, h1b, h34_0, h34b]
  · rw [isExtendedBox_iff]; intro j; fin_cases j <;>
      simp [ex3Seq_def, ex2LocalPost_def, h1b, h1t, h34_0, h34b]

private lemma ex3Seq_step_tightens : ∀ k, k < 4 → (ex3Seq k).Tightens (ex3Seq (k + 1)) := by
  have h01 : (0 : EReal) ≤ 1 := le_of_lt (by norm_num : (0 : EReal) < 1)
  have h34_1 : ((3 / 4 : ℝ) : EReal) ≤ 1 := EReal.coe_le_coe_iff.mpr (by norm_num)
  intro k hk; interval_cases k <;> refine NodeState.tightens_iff.mpr ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;>
    fin_cases j <;> simp [ex3Seq_def, ex2LocalPre_def, h01, h34_1]

private lemma ex3Seq_props :
    PropagatesStep ex2BinVars ex2C4 (ex3Seq 0) (ex3Seq 1) 4 ∧
    PropagatesStep ex2BinVars ex2C5 (ex3Seq 2) (ex3Seq 3) 4 ∧
    PropagatesStep ex2BinVars ex2C1 (ex3Seq 3) (ex3Seq 4) 3 ∧
    PropagatesStep ex2BinVars ex2C2 (ex3Seq 4) (ex3Seq 5) 0 := by
  have hex2 := ex2_propagation_and_naive_resolution
  have hsat4 : ex2C4.Satisfies ![1, 0, 0, 0, 0] := by
    simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_five, ex2C4_def]
  have hsat5 : ex2C5.Satisfies ![1, 0, 0, 0, 0] := by
    simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_five, ex2C5_def]
  have hsat1 : ex2C1.Satisfies ![1, 0, 0, 0, 0] := by
    simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_five, ex2C1_def]; norm_num
  have h10000_box : ∀ k ≤ 3, (![1, 0, 0, 0, 0] : Fin 5 → ℝ) ∈ (ex3Seq k).localBox := by
    intro k hk; rw [NodeState.mem_localBox_iff]; intro j
    interval_cases k <;> fin_cases j <;> simp [ex3Seq_def]
  have hres4 : resMaxAct ex2C4 (ex3Seq 0) 4 = 0 := by
    rw [resMaxAct_eq_sum_erase]
    exact Finset.sum_eq_zero fun j hj ↦ by
      fin_cases j
      · simp [ex3Seq_def, ex2C4_def]
      · simp [ex3Seq_def, ex2C4_def, termMaxAct_of_neg]
      · simp [ex3Seq_def, ex2C4_def]
      · simp [ex3Seq_def, ex2C4_def]
      · exact False.elim ((Finset.ne_of_mem_erase hj) rfl)
  have hdu4 : deducedUpper ex2BinVars ex2C4 (ex3Seq 0) 4 = 0 := by
    rw [deducedUpper_of_notMem _ _ (by simp), propBound_def, hres4, EReal.toReal_zero]
    simp [ex2C4_def]
  have hres5 : resMaxAct ex2C5 (ex3Seq 2) 4 = 0 := by
    rw [resMaxAct_eq_sum_erase]
    exact Finset.sum_eq_zero fun j hj ↦ by
      fin_cases j
      · simp [ex3Seq_def, ex2C5_def]
      · simp [ex3Seq_def, ex2C5_def]
      · simp [ex3Seq_def, ex2C5_def, termMaxAct_of_neg]
      · simp [ex3Seq_def, ex2C5_def]
      · exact False.elim ((Finset.ne_of_mem_erase hj) rfl)
  have hdl5 : deducedLower ex2BinVars ex2C5 (ex3Seq 2) 4 = 0 := by
    rw [deducedLower_of_notMem _ _ (by simp), propBound_def, hres5, EReal.toReal_zero]
    simp [ex2C5_def]
  have hres1 : resMaxAct ex2C1 (ex3Seq 3) 3 = 0 := by
    rw [resMaxAct_eq_sum_erase]
    exact Finset.sum_eq_zero fun j hj ↦ by
      fin_cases j
      · simp [ex3Seq_def, ex2C1_def, termMaxAct_of_neg]
      · simp [ex3Seq_def, ex2C1_def]
      · simp [ex3Seq_def, ex2C1_def]
      · exact False.elim ((Finset.ne_of_mem_erase hj) rfl)
      · simp [ex3Seq_def, ex2C1_def, termMaxAct_of_neg]
  have hdu1 : deducedUpper ex2BinVars ex2C1 (ex3Seq 3) 3 = ((3 / 4 : ℝ) : EReal) := by
    rw [deducedUpper_of_notMem _ _ (by simp), propBound_def, hres1, EReal.toReal_zero]
    simp [ex2C1_def]
  have h5ℓ : (ex3Seq 5).ℓ = ex2LocalPost.ℓ := by simp [ex3Seq_def]
  have h5u : (ex3Seq 5).u = ex2LocalPost.u := by simp [ex3Seq_def]
  have h4ℓ : (ex3Seq 4).ℓ = ex2LocalPre.ℓ := by simp [ex3Seq_def]
  have h4u : (ex3Seq 4).u = ex2LocalPre.u := by simp [ex3Seq_def]
  refine ⟨propagatesStep_iff.mpr ⟨ex3Seq_boxes 0 (by omega), ex3Seq_boxes 1 (by omega),
      isFeasible_of_sat_w (ex3Seq_boxes 0 (by omega)) (h10000_box 0 (by omega)) hsat4,
      hres4 ▸ EReal.zero_lt_top, fun j hj ↦ by
        fin_cases j <;> [simp [ex3Seq_def]; simp [ex3Seq_def]; simp [ex3Seq_def];
          simp [ex3Seq_def]; exact False.elim (hj rfl)],
      Or.inr ⟨by simp [ex2C4_def], by rw [hdu4]; simp [ex3Seq_def],
        by rw [hdu4]; simp [ex3Seq_def], by simp [ex3Seq_def]⟩⟩,
    propagatesStep_iff.mpr ⟨ex3Seq_boxes 2 (by omega), ex3Seq_boxes 3 (by omega),
      isFeasible_of_sat_w (ex3Seq_boxes 2 (by omega)) (h10000_box 2 (by omega)) hsat5,
      hres5 ▸ EReal.zero_lt_top, fun j hj ↦ by
        fin_cases j <;> [simp [ex3Seq_def]; simp [ex3Seq_def]; simp [ex3Seq_def];
          simp [ex3Seq_def]; exact False.elim (hj rfl)],
      Or.inl ⟨by simp [ex2C5_def], by rw [hdl5]; simp [ex3Seq_def],
        by rw [hdl5]; simp [ex3Seq_def], by simp [ex3Seq_def]⟩⟩,
    propagatesStep_iff.mpr ⟨ex3Seq_boxes 3 (by omega), ex3Seq_boxes 4 (by omega),
      isFeasible_of_sat_w (ex3Seq_boxes 3 (by omega)) (h10000_box 3 (by omega)) hsat1,
      hres1 ▸ EReal.zero_lt_top, fun j hj ↦ by
        fin_cases j <;> [simp [ex3Seq_def, ex2LocalPre_def]; simp [ex3Seq_def, ex2LocalPre_def];
          simp [ex3Seq_def, ex2LocalPre_def]; exact False.elim (hj rfl);
          simp [ex3Seq_def, ex2LocalPre_def]],
      Or.inr ⟨by simp [ex2C1_def],
        by rw [hdu1]; simp [ex3Seq_def]; norm_cast; norm_num,
        by rw [hdu1]; simp [ex3Seq_def, ex2LocalPre_def],
        by simp [ex3Seq_def, ex2LocalPre_def]⟩⟩,
    propagatesStep_congr_bounds_w h4ℓ h4u h5ℓ h5u hex2.2.2.2.2.2.1⟩

/-- Non-vacuity witness instantiating `reduceMixedBinary_sound` directly on Example 2/3
(`mixedbinary.tex:16-33, 177-186`): continuous variable `y₂ ∈ [-1, 1]` undergoes two-sided
tightenings (`ex2C4` sets `u(y₂) := 0`, `ex2C5` sets `ℓ(y₂) := 0`), yet `reduceMixedBinary_sound`
applies without one-sided or finite-bound hypotheses to eliminate `y₁, y₂` and yield a pure-binary
reduced constraint whose resolvent with `ex2C3` is infeasible in `ex2LocalPre`. -/
theorem ex3_reduceMixedBinary_sound_witness :
    let states : Finset StateIndex :=
      {toLex (1, 0), toLex (1, 1), toLex (1, 2), toLex (1, 3), toLex (1, 4), toLex (1, 5)}
    let stateOf : StateIndex → NodeState (Fin 5) := fun i ↦ ex3Seq (ofLex i).2
    let X : Set (Fin 5 → ℝ) :=
      ex2C1.halfspace ∩ ex2C2.halfspace ∩ ex2C4.halfspace ∩ ex2C5.halfspace ∩
        boundBox ex2ℓG ex2uG ∩ mixedIntPoints ex2BinVars
    ∃ C_red : LinearConstraint (Fin 5),
      reduceMixedBinary ex2BinVars ex2ℓG ex2uG states stateOf ex2LocalPre (toLex (1, 5))
        ex2C2 0 = .reducedReason C_red ∧
      (∀ x ∈ X, C_red.Satisfies x) ∧
      (∀ j ∉ ex2BinVars, C_red.a j = 0) ∧
      IsFeasible ex2C3 ex2LocalPre ∧
      IsInfeasible ex2C3 ex2LocalPost ∧
      IsInfeasible (resolve ex2C3 C_red 0) ex2LocalPre := by
  intro states stateOf X
  let predIdx : StateIndex → StateIndex := fun i ↦
    if i = toLex (1, 4) then toLex (1, 3) else if i = toLex (1, 3) then toLex (1, 2)
    else toLex (1, 0)
  have h01 : (0 : EReal) ≤ 1 := by simp
  have h1b : (1 : EReal) ≠ ⊥ := EReal.coe_one ▸ EReal.coe_ne_bot 1
  have hm11 : ((-1 : ℝ) : EReal) ≤ 1 := by
    rw [← EReal.coe_one, EReal.coe_le_coe_iff]; norm_num
  have hboxG : IsExtendedBox ex2ℓG ex2uG := by
    rw [isExtendedBox_iff]; intro j; fin_cases j <;>
      [simp [ex2ℓG_def, ex2uG_def, h01, h1b]; simp [ex2ℓG_def, ex2uG_def, h01, h1b];
       simp [ex2ℓG_def, ex2uG_def, h01, h1b]; simp [ex2ℓG_def, ex2uG_def, h01, h1b];
       (rw [ex2ℓG_def, ex2uG_def]
        change ((-1 : ℝ) : EReal) ≤ 1 ∧ ((-1 : ℝ) : EReal) ≠ ⊤ ∧ (1 : EReal) ≠ ⊥
        exact ⟨hm11, EReal.coe_ne_top _, h1b⟩)]
  have hlt_5 : ∀ i ∈ states, i < toLex (1, 5) → (ofLex i).2 ≤ 4 := by
    intro i hi hlt
    simp only [states, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hlt ⊢
  have h0G : (NodeState.ofBounds ex2ℓG ex2uG).Tightens (ex3Seq 0) :=
    NodeState.tightens_iff.mpr ⟨fun k ↦ by fin_cases k <;> simp [ex3Seq_def, ex2ℓG_def],
      fun k ↦ by fin_cases k <;> simp [ex3Seq_def, ex2uG_def]⟩
  have h4ℓ : ex2LocalPre.ℓ = (ex3Seq 4).ℓ := by simp [ex3Seq_def]
  have h4u : ex2LocalPre.u = (ex3Seq 4).u := by simp [ex3Seq_def]
  have h5ℓ : (stateOf (toLex (1, 5))).ℓ = (ex3Seq 5).ℓ := rfl
  have h5u : (stateOf (toLex (1, 5))).u = (ex3Seq 5).u := rfl
  have h5Postℓ : ex2LocalPost.ℓ = (stateOf (toLex (1, 5))).ℓ := by simp [stateOf, ex3Seq_def]
  have h5Postu : ex2LocalPost.u = (stateOf (toLex (1, 5))).u := by simp [stateOf, ex3Seq_def]
  have h4Pre : (ex3Seq 4).Tightens ex2LocalPre :=
    NodeState.tightens_iff.mpr ⟨fun j ↦ by simp [ex3Seq_def], fun j ↦ by simp [ex3Seq_def]⟩
  have hState_box : ∀ i ∈ states, i < toLex (1, 5) →
      (NodeState.ofBounds ex2ℓG ex2uG).Tightens (stateOf i) ∧
        IsExtendedBox (stateOf i).ℓ (stateOf i).u := fun i hi hlt ↦
    ⟨tightens_trans_w h0G (tightens_seq_w ex3Seq 4 ex3Seq_step_tightens 0 (ofLex i).2
        (Nat.zero_le _) (hlt_5 i hi hlt)),
     ex3Seq_boxes _ (le_trans (hlt_5 i hi hlt) (by omega))⟩
  have hTrace_tight : ∀ i ∈ states, ∀ j ∈ states, i ≤ j → j < toLex (1, 5) →
      (stateOf i).Tightens (stateOf j) := fun i hi j hj hij hlt ↦
    tightens_seq_w ex3Seq 4 ex3Seq_step_tightens _ _
      (by simp only [states, Finset.mem_insert, Finset.mem_singleton] at hi hj
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
            rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact le_rfl | exact absurd hij (by decide) | exact absurd hlt (by decide) |
              norm_num)
      (hlt_5 j hj hlt)
  have hTrace_pre : ∀ i ∈ states, i < toLex (1, 5) → (stateOf i).Tightens ex2LocalPre :=
    fun i hi hlt ↦
      tightens_trans_w (tightens_seq_w ex3Seq 4 ex3Seq_step_tightens _ 4 (hlt_5 i hi hlt) le_rfl)
        h4Pre
  have hprop5 : PropagatesStep ex2BinVars ex2C2 ex2LocalPre (stateOf (toLex (1, 5))) 0 :=
    propagatesStep_congr_bounds_w h4ℓ h4u h5ℓ h5u ex3Seq_props.2.2.2
  have hsound := reduceMixedBinary_sound (I := ex2BinVars) (ℓG := ex2ℓG) (uG := ex2uG) hboxG
    (states := states) (stateOf := stateOf) (predIdx := predIdx)
    (ρHatPre := ex2LocalPre) (idxHat := toLex (1, 5)) (C_reason := ex2C2) (r := 0)
    (by simp) (fun j hj ↦ by rcases mem_ex2BinVars_iff.mp hj with rfl | rfl | rfl <;>
      simp [ex2LocalPre_def]) hprop5 (X := X) (fun _ hx ↦ hx.1.2)
    (fun x hx j hj ↦ (mem_mixedIntPoints_iff.mp hx.2 j hj).elim fun z hz ↦ by
      rcases (mem_boundBox_iff.mp hx.1.2) j with ⟨hl, hu⟩
      have h0z : (0 : ℝ) ≤ z := hz ▸ EReal.coe_le_coe_iff.mp
        (by rcases mem_ex2BinVars_iff.mp hj with rfl | rfl | rfl <;> simpa [ex2ℓG_def] using hl)
      have hz1 : (z : ℝ) ≤ 1 := hz ▸ EReal.coe_le_coe_iff.mp
        (by rcases mem_ex2BinVars_iff.mp hj with rfl | rfl | rfl <;> simpa [ex2uG_def] using hu)
      have hzi : (0 : ℤ) ≤ z ∧ z ≤ 1 := ⟨by exact_mod_cast h0z, by exact_mod_cast hz1⟩
      rw [isBinary_iff, ← hz]; rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> simp)
    (fun _ hx ↦ LinearConstraint.mem_halfspace_iff.mp hx.1.1.1.1.2)
    (fun i hi C_cont hreas _ hx ↦ by
      simp only [states, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; revert hreas; simp [stateOf, ex3Seq_def]
      · have hC : C_cont = ex2C4 := by simpa [stateOf, ex3Seq_def] using hreas.symm
        subst hC; exact LinearConstraint.mem_halfspace_iff.mp hx.1.1.1.2
      · have hC : C_cont = ex2C5 := by simpa [stateOf, ex3Seq_def] using hreas.symm
        subst hC; exact LinearConstraint.mem_halfspace_iff.mp hx.1.1.2
      · have hC : C_cont = ex2C5 := by simpa [stateOf, ex3Seq_def] using hreas.symm
        subst hC; exact LinearConstraint.mem_halfspace_iff.mp hx.1.1.2
      · have hC : C_cont = ex2C1 := by simpa [stateOf, ex3Seq_def] using hreas.symm
        subst hC; exact LinearConstraint.mem_halfspace_iff.mp hx.1.1.1.1.1
      · have hC : C_cont = ex2C2 := by simpa [stateOf, ex3Seq_def] using hreas.symm
        subst hC; exact LinearConstraint.mem_halfspace_iff.mp hx.1.1.1.1.2)
    hState_box hTrace_tight hTrace_pre
    (fun i hi hlt c C_cont hcI hvar hreas ↦ by
      simp only [states, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; revert hreas; simp [stateOf, ex3Seq_def]
      · have hc : c = 4 := by simpa [stateOf, ex3Seq_def] using hvar.symm
        have hC : C_cont = ex2C4 := by simpa [stateOf, ex3Seq_def] using hreas.symm
        subst hc; subst hC
        refine ⟨by simp [states, predIdx], by dsimp only [predIdx]; decide, ?_⟩
        simpa [stateOf, predIdx, ex3Seq_def] using ex3Seq_props.1
      · have hc : c = 2 := by simpa [stateOf, ex3Seq_def] using hvar.symm
        subst hc; exact False.elim (hcI (by simp))
      · have hc : c = 4 := by simpa [stateOf, ex3Seq_def] using hvar.symm
        have hC : C_cont = ex2C5 := by simpa [stateOf, ex3Seq_def] using hreas.symm
        subst hc; subst hC
        refine ⟨by simp [states, predIdx], by dsimp only [predIdx]; decide, ?_⟩
        simpa [stateOf, predIdx, ex3Seq_def] using ex3Seq_props.2.1
      · have hc : c = 3 := by simpa [stateOf, ex3Seq_def] using hvar.symm
        have hC : C_cont = ex2C1 := by simpa [stateOf, ex3Seq_def] using hreas.symm
        subst hc; subst hC
        refine ⟨by simp [states, predIdx], by dsimp only [predIdx]; decide, ?_⟩
        simpa [stateOf, predIdx, ex3Seq_def] using ex3Seq_props.2.2.1
      · exact False.elim (lt_irrefl _ hlt))
    (fun i hi hlt c hcI hdiff ↦ by
      simp only [states, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; fin_cases c <;> simp [stateOf, ex3Seq_def, ex2ℓG_def] at hcI hdiff
      · exfalso; fin_cases c <;> simp [stateOf, ex3Seq_def, ex2ℓG_def] at hcI hdiff
      · exfalso; fin_cases c <;> simp [stateOf, ex3Seq_def, ex2ℓG_def] at hcI hdiff
      · have hc4 : c = 4 := by
          fin_cases c <;> simp [stateOf, ex3Seq_def, ex2ℓG_def] at hcI hdiff ⊢
        subst hc4; exact ⟨toLex (1, 3), by simp [states], le_rfl, rfl,
          ⟨ex2C5, rfl, by simp [ex2C5_def]⟩, rfl⟩
      · have hc4 : c = 4 := by
          fin_cases c <;>
            simp [stateOf, ex3Seq_def, ex2ℓG_def, ex2LocalPre_def] at hcI hdiff ⊢
        subst hc4; exact ⟨toLex (1, 3), by simp [states], by decide, rfl,
          ⟨ex2C5, rfl, by simp [ex2C5_def]⟩, by simp [stateOf, ex3Seq_def, ex2LocalPre_def]⟩
      · exact False.elim (lt_irrefl _ hlt))
    (fun i hi hlt c hcI hdiff ↦ by
      simp only [states, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; fin_cases c <;> simp [stateOf, ex3Seq_def, ex2uG_def] at hcI hdiff
      · have hc4 : c = 4 := by
          fin_cases c <;> simp [stateOf, ex3Seq_def, ex2uG_def] at hcI hdiff ⊢
        subst hc4; exact ⟨toLex (1, 1), by simp [states], le_rfl, rfl,
          ⟨ex2C4, rfl, by simp [ex2C4_def]⟩, rfl⟩
      · have hc4 : c = 4 := by
          fin_cases c <;> simp [stateOf, ex3Seq_def, ex2uG_def] at hcI hdiff ⊢
        subst hc4; exact ⟨toLex (1, 1), by simp [states], by decide, rfl,
          ⟨ex2C4, rfl, by simp [ex2C4_def]⟩, rfl⟩
      · have hc4 : c = 4 := by
          fin_cases c <;> simp [stateOf, ex3Seq_def, ex2uG_def] at hcI hdiff ⊢
        subst hc4; exact ⟨toLex (1, 1), by simp [states], by decide, rfl,
          ⟨ex2C4, rfl, by simp [ex2C4_def]⟩, rfl⟩
      · fin_cases c
        · exact False.elim (hcI (by simp))
        · exact False.elim (hcI (by simp))
        · exact False.elim (hcI (by simp))
        · exact ⟨toLex (1, 4), by simp [states], le_rfl, rfl,
            ⟨ex2C1, rfl, by simp [ex2C1_def]⟩, rfl⟩
        · exact ⟨toLex (1, 1), by simp [states], by decide, rfl,
            ⟨ex2C4, rfl, by simp [ex2C4_def]⟩, by simp [stateOf, ex3Seq_def, ex2LocalPre_def]⟩
      · exact False.elim (lt_irrefl _ hlt))
    (fun c hcI hdiff ↦ by
      have hc4 : c = 4 := by fin_cases c <;> simp [ex2LocalPre_def, ex2ℓG_def] at hcI hdiff ⊢
      subst hc4; exact ⟨toLex (1, 3), by simp [states], by decide, rfl,
        ⟨ex2C5, rfl, by simp [ex2C5_def]⟩, by simp [stateOf, ex3Seq_def, ex2LocalPre_def]⟩)
    (fun c hcI hdiff ↦ by
      fin_cases c
      · exact False.elim (hcI (by simp))
      · exact False.elim (hcI (by simp))
      · exact False.elim (hcI (by simp))
      · exact ⟨toLex (1, 4), by simp [states], by decide, rfl,
          ⟨ex2C1, rfl, by simp [ex2C1_def]⟩, by simp [stateOf, ex3Seq_def, ex2LocalPre_def]⟩
      · exact ⟨toLex (1, 1), by simp [states], by decide, rfl,
          ⟨ex2C4, rfl, by simp [ex2C4_def]⟩, by simp [stateOf, ex3Seq_def, ex2LocalPre_def]⟩)
  have hbox_pre : IsExtendedBox ex2LocalPre.ℓ ex2LocalPre.u :=
    h4ℓ.symm ▸ h4u.symm ▸ ex3Seq_boxes 4 (by omega)
  have hwit_loc : (![1, 0, 0, 0, 0] : Fin 5 → ℝ) ∈ ex2LocalPre.localBox := by
    rw [NodeState.mem_localBox_iff]; intro j; fin_cases j <;> simp [ex2LocalPre_def];
      norm_cast; norm_num
  have hwitX : (![1, 0, 0, 0, 0] : Fin 5 → ℝ) ∈ X := by
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_five, ex2C1_def]; norm_num
    · simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_five, ex2C2_def]; norm_num
    · simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_five, ex2C4_def]
    · simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_five, ex2C5_def]
    · rw [mem_boundBox_iff]; intro j; fin_cases j <;> simp [ex2ℓG_def, ex2uG_def, h01]
    · exact mem_mixedIntPoints_iff.mpr fun j hj ↦ by
        rcases mem_ex2BinVars_iff.mp hj with rfl | rfl | rfl <;>
          [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩; exact ⟨0, by simp⟩]
  have hconfl_feas : IsFeasible ex2C3 ex2LocalPre :=
    isFeasible_of_sat_w hbox_pre (x := ![0, 0, 0, 0, 0])
      (by rw [NodeState.mem_localBox_iff]; intro j; fin_cases j <;> simp [ex2LocalPre_def];
            norm_cast; norm_num)
      (by simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_five, ex2C3_def])
  have hconfl_inf : IsInfeasible ex2C3 ex2LocalPost :=
    ex2_propagation_and_naive_resolution.2.2.2.2.2.2.2.1
  have hconfl_inf5 : IsInfeasible ex2C3 (stateOf (toLex (1, 5))) := by
    rw [isInfeasible_iff, maxAct_def, h5Postℓ.symm, h5Postu.symm, ← maxAct_def]
    exact isInfeasible_iff.mp hconfl_inf
  cases hres : reduceMixedBinary ex2BinVars ex2ℓG ex2uG states stateOf ex2LocalPre
      (toLex (1, 5)) ex2C2 0 with
  | earlyConflict C' =>
    exfalso
    have hinfC' := hsound.2.1 C' hres
    have hsatC' : C'.Satisfies ![1, 0, 0, 0, 0] := by
      have h1 := hsound.1 ![1, 0, 0, 0, 0] hwitX
      rw [hres, ReduceMixedResult.constraint_earlyConflict] at h1; exact h1
    exact (isInfeasible_iff_forall_not_satisfies hbox_pre).mp hinfC'
      ![1, 0, 0, 0, 0] hwit_loc hsatC'
  | reducedReason C_red =>
    rcases hsound.2.2 C_red hres with ⟨hsupp, hinf_res⟩
    exact ⟨C_red, rfl, fun x hx ↦ by
      have h1 := hsound.1 x hx; rw [hres, ReduceMixedResult.constraint_reducedReason] at h1
      exact h1, hsupp, hconfl_feas, hconfl_inf, hinf_res hconfl_feas hconfl_inf5⟩

/-- Non-vacuity witness instantiating `reduceMixedBinary_sound` on a half-infinite continuous MIP
(`y, z ∈ [0, +∞)`, `uG 1 = uG 2 = ⊤`): continuous variable `y` (`1`) is eliminated via `C_cont`
(`-2 y - z ≥ -1`), while `-z` (`2`) remains relaxable at `ℓG 2 = 0` and is weakened over `[0, +∞)`
via `termMaxAct (-4) 0 ⊤ = 0 < ⊤`, demonstrating that `reduceMixedBinary_sound` requires no
finite-continuous-bound restriction `hContFin`. -/
theorem unboundedCont_reduceMixedBinary_sound_witness :
    let I : Set (Fin 3) := {0}
    let ℓG : Fin 3 → EReal := ![0, 0, 0]
    let uG : Fin 3 → EReal := ![1, ⊤, ⊤]
    let C_cont : LinearConstraint (Fin 3) := ⟨![0, -2, -1], -1⟩
    let C_reason : LinearConstraint (Fin 3) := ⟨![2, 2, -1], 2⟩
    let C_confl : LinearConstraint (Fin 3) := ⟨![-1, 0, 0], 0⟩
    let s0 : NodeState (Fin 3) := { ℓ := ![0, 0, 0], u := ![1, ⊤, ⊤] }
    let s1 : NodeState (Fin 3) :=
      { ℓ := ![0, 0, 0], u := ![1, ((1 / 2 : ℝ) : EReal), ⊤],
        varidx := some 1, reason := some C_cont }
    let s2 : NodeState (Fin 3) :=
      { ℓ := ![1, 0, 0], u := ![1, ((1 / 2 : ℝ) : EReal), ⊤],
        varidx := some 0, reason := some C_reason }
    let states : Finset StateIndex := {toLex (1, 0), toLex (1, 1), toLex (1, 2)}
    let stateOf : StateIndex → NodeState (Fin 3) := fun i ↦
      if i = toLex (1, 0) then s0 else if i = toLex (1, 1) then s1 else s2
    let X : Set (Fin 3 → ℝ) :=
      C_cont.halfspace ∩ C_reason.halfspace ∩ boundBox ℓG uG ∩ mixedIntPoints I
    uG 1 = ⊤ ∧ uG 2 = ⊤ ∧
    ∃ C_red : LinearConstraint (Fin 3),
      reduceMixedBinary I ℓG uG states stateOf s1 (toLex (1, 2)) C_reason 0 =
        .reducedReason C_red ∧
      (∀ x ∈ X, C_red.Satisfies x) ∧ (∀ j ∉ I, C_red.a j = 0) ∧
      IsFeasible C_confl s1 ∧ IsInfeasible C_confl s2 ∧
      IsInfeasible (resolve C_confl C_red 0) s1 := by
  intro I ℓG uG C_cont C_reason C_confl s0 s1 s2 states stateOf X
  have h01 : (0 : EReal) ≤ 1 := by simp
  have h1b : (1 : EReal) ≠ ⊥ := EReal.coe_one ▸ EReal.coe_ne_bot 1
  have h1t : (1 : EReal) ≠ ⊤ := EReal.coe_one ▸ EReal.coe_ne_top 1
  have hboxG : IsExtendedBox ℓG uG := by
    rw [isExtendedBox_iff]; intro j; fin_cases j <;> simp [ℓG, uG, h01, h1b]
  have hbox0 : IsExtendedBox s0.ℓ s0.u := hboxG
  have hbox1 : IsExtendedBox s1.ℓ s1.u := by
    rw [isExtendedBox_iff]; intro j; fin_cases j <;> simp [s1, h01, h1b]
  have hbox2 : IsExtendedBox s2.ℓ s2.u := by
    rw [isExtendedBox_iff]; intro j; fin_cases j <;> simp [s2, h1b, h1t]
  have hG0 : (NodeState.ofBounds ℓG uG).Tightens s0 :=
    NodeState.tightens_iff.mpr ⟨fun j ↦ by fin_cases j <;> simp [ℓG, s0],
      fun j ↦ by fin_cases j <;> simp [uG, s0]⟩
  have ht01 : s0.Tightens s1 := NodeState.tightens_iff.mpr
    ⟨fun j ↦ by fin_cases j <;> simp [s0, s1], fun j ↦ by fin_cases j <;> simp [s0, s1]⟩
  have hG1 : (NodeState.ofBounds ℓG uG).Tightens s1 := tightens_trans_w hG0 ht01
  have hpropC : PropagatesStep I C_cont s0 s1 1 := by
    have hfeas : IsFeasible C_cont s0 :=
      isFeasible_of_sat_w hbox0 (x := ![0, 0, 0])
        (NodeState.mem_localBox_iff.mpr fun j ↦ by fin_cases j <;> simp [s0, h01])
        (by simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_three, C_cont])
    have hres : resMaxAct C_cont s0 1 = 0 := by
      rw [resMaxAct_eq_sum_erase, (by decide : Finset.univ.erase (1 : Fin 3) = {0, 2}),
        Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
      simp [C_cont, s0, termMaxAct_of_neg]
    have hpb : propBound C_cont s0 1 = 1 / 2 := by
      rw [propBound_def, hres, EReal.toReal_zero]; simp [C_cont]
    have hdu : deducedUpper I C_cont s0 1 = ((1 / 2 : ℝ) : EReal) := by
      rw [deducedUpper_of_notMem _ _ (by simp [I]), hpb]
    refine propagatesStep_iff.mpr ⟨hbox0, hbox1, hfeas, by rw [hres]; exact EReal.zero_lt_top,
      fun j hj ↦ by fin_cases j <;> [simp [s0, s1]; exact False.elim (hj rfl); simp [s0, s1]],
      Or.inr ⟨by simp [C_cont], by rw [hdu]; simp [s0], by rw [hdu]; simp [s1], by simp [s0, s1]⟩⟩
  have hpropR : PropagatesStep I C_reason s1 s2 0 := by
    have hfeas : IsFeasible C_reason s1 :=
      isFeasible_of_sat_w hbox1 (x := ![1, 0, 0])
        (NodeState.mem_localBox_iff.mpr fun j ↦ by fin_cases j <;> simp [s1, h01])
        (by simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_three, C_reason])
    have hres : resMaxAct C_reason s1 0 = 1 := by
      rw [resMaxAct_eq_sum_erase, (by decide : Finset.univ.erase (0 : Fin 3) = {1, 2}),
        Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
      rw [termMaxAct_of_pos (by simp [C_reason]) (by simp [s1]),
        termMaxAct_of_neg (by simp [C_reason]) (by simp [s1])]
      simp [C_reason, s1, ← EReal.coe_mul]
    have hpb : propBound C_reason s1 0 = 1 / 2 := by
      rw [propBound_def, hres, EReal.toReal_one]; simp [C_reason]; norm_num
    have hdl : deducedLower I C_reason s1 0 = 1 := by
      rw [deducedLower_of_mem _ _ (by simp [I]), hpb]
      exact_mod_cast (Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩ : ⌈(1 / 2 : ℝ)⌉ = 1)
    refine propagatesStep_iff.mpr ⟨hbox1, hbox2, hfeas, by rw [hres]; exact EReal.coe_lt_top 1,
      fun j hj ↦ by fin_cases j <;> [exact False.elim (hj rfl); simp [s1, s2]; simp [s1, s2]],
      Or.inl ⟨by simp [C_reason], by rw [hdl]; simp [s1], by rw [hdl]; simp [s2],
        by simp [s1, s2]⟩⟩
  have hState : stateOf (toLex (1, 0)) = s0 ∧ stateOf (toLex (1, 1)) = s1 ∧
      stateOf (toLex (1, 2)) = s2 :=
    ⟨by simp [stateOf], by simp [stateOf, show toLex (1, 1) ≠ toLex (1, 0) by decide],
     by simp [stateOf, show toLex (1, 2) ≠ toLex (1, 0) by decide,
       show toLex (1, 2) ≠ toLex (1, 1) by decide]⟩
  have hlt01 : toLex (1, 0) < toLex (1, 1) := by decide
  have hlt12 : toLex (1, 1) < toLex (1, 2) := by decide
  have hsound := reduceMixedBinary_sound (I := I) (ℓG := ℓG) (uG := uG) hboxG
    (states := states) (stateOf := stateOf) (predIdx := fun _ ↦ toLex (1, 0))
    (ρHatPre := s1) (idxHat := toLex (1, 2)) (C_reason := C_reason) (r := 0)
    (by simp [I]) (fun j hj ↦ by rw [Set.mem_singleton_iff.mp hj]; simp [s1])
    (hState.2.2 ▸ hpropR) (X := X) (fun _ hx ↦ hx.1.2)
    (fun x hx j hj ↦ (mem_mixedIntPoints_iff.mp hx.2 j hj).elim fun z hz ↦ by
      rcases Set.mem_singleton_iff.mp hj with rfl
      rcases (mem_boundBox_iff.mp hx.1.2) 0 with ⟨hl, hu⟩
      have h0z : (0 : ℝ) ≤ z := hz ▸ EReal.coe_le_coe_iff.mp (by simpa [ℓG] using hl)
      have hz1 : (z : ℝ) ≤ 1 := hz ▸ EReal.coe_le_coe_iff.mp (by simpa [uG] using hu)
      have hzi : (0 : ℤ) ≤ z ∧ z ≤ 1 := ⟨by exact_mod_cast h0z, by exact_mod_cast hz1⟩
      rw [isBinary_iff, ← hz]; rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> simp)
    (fun _ hx ↦ LinearConstraint.mem_halfspace_iff.mp hx.1.1.2)
    (fun i hi C_c hreas _ hx ↦ by
      simp only [states, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · simp [hState, s0] at hreas
      · simp only [hState, s1, Option.some.injEq] at hreas; subst hreas
        exact LinearConstraint.mem_halfspace_iff.mp hx.1.1.1
      · simp only [hState, s2, Option.some.injEq] at hreas; subst hreas
        exact LinearConstraint.mem_halfspace_iff.mp hx.1.1.2)
    (fun i hi hlt ↦ by
      simp only [states, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact ⟨by rw [hState.1]; exact hG0, hState.1 ▸ hbox0⟩
      · exact ⟨by rw [hState.2.1]; exact hG1, hState.2.1 ▸ hbox1⟩
      · exact False.elim (lt_irrefl _ hlt))
    (fun i hi j hj hij hlt ↦ by
      simp only [states, Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
        first | exact False.elim (lt_irrefl _ hlt) | exact absurd hij (by decide) |
          (rw [hState.1]; exact tightens_refl_w _) |
          (rw [hState.2.1]; exact tightens_refl_w _) |
          (rw [hState.1, hState.2.1]; exact ht01))
    (fun i hi hlt ↦ by
      simp only [states, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · rw [hState.1]; exact ht01
      · rw [hState.2.1]; exact tightens_refl_w _
      · exact False.elim (lt_irrefl _ hlt))
    (fun i hi hlt c C_c hcI hvar hreas ↦ by
      simp only [states, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · simp [hState, s0] at hvar
      · simp only [hState, s1, Option.some.injEq] at hvar hreas; subst hvar; subst hreas
        exact ⟨by simp [states], hlt01, by rw [hState.1, hState.2.1]; exact hpropC⟩
      · exact False.elim (lt_irrefl _ hlt))
    (fun i hi hlt c hcI hdiff ↦ by
      simp only [states, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exfalso; fin_cases c <;> simp [hState, s0, ℓG] at hcI hdiff
      · exfalso; fin_cases c <;> simp [hState, s1, ℓG] at hcI hdiff
      · exact False.elim (lt_irrefl _ hlt))
    (fun i hi hlt c hcI hdiff ↦ by
      simp only [states, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exfalso; fin_cases c <;> simp [hState, s0, uG] at hcI hdiff
      · have hc1 : c = 1 := by fin_cases c <;> simp [hState, s1, uG] at hcI hdiff ⊢
        subst hc1; exact ⟨toLex (1, 1), by simp [states], le_rfl, by simp [hState, s1],
          ⟨C_cont, by simp [hState, s1], by simp [C_cont]⟩, rfl⟩
      · exact False.elim (lt_irrefl _ hlt))
    (fun c hcI hdiff ↦ by exfalso; fin_cases c <;> simp [s1, ℓG] at hcI hdiff)
    (fun c hcI hdiff ↦ by
      have hc1 : c = 1 := by fin_cases c <;> simp [s1, uG] at hcI hdiff ⊢
      subst hc1; exact ⟨toLex (1, 1), by simp [states], hlt12, by simp [hState, s1],
        ⟨C_cont, by simp [hState, s1], by simp [C_cont]⟩, rfl⟩)
  have hwit_loc : (![1, 0, 0] : Fin 3 → ℝ) ∈ s1.localBox := by
    rw [NodeState.mem_localBox_iff]; intro j; fin_cases j <;> simp [s1, h01]
  have hwitX : (![1, 0, 0] : Fin 3 → ℝ) ∈ X := by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_three, C_cont]
    · simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_three, C_reason]
    · rw [mem_boundBox_iff]; intro j; fin_cases j <;> simp [ℓG, uG, h01]
    · exact mem_mixedIntPoints_iff.mpr fun j hj ↦
        ⟨1, by rw [Set.mem_singleton_iff.mp hj]; simp⟩
  have hconfl_feas : IsFeasible C_confl s1 :=
    isFeasible_of_sat_w hbox1 (x := ![0, 0, 0])
      (NodeState.mem_localBox_iff.mpr fun j ↦ by fin_cases j <;> simp [s1, h01])
      (by simp [LinearConstraint.satisfies_iff, dotProduct, Fin.sum_univ_three, C_confl])
  have hconfl_inf : IsInfeasible C_confl s2 := by
    rw [isInfeasible_iff, maxAct_def, Fin.sum_univ_three]
    simp only [C_confl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      termMaxAct_zero, add_zero]
    rw [termMaxAct_of_neg (by norm_num : (-1 : ℝ) < 0) (by simp [s2])]
    simp [s2]
  refine ⟨rfl, rfl, ?_⟩
  cases hres : reduceMixedBinary I ℓG uG states stateOf s1 (toLex (1, 2)) C_reason 0 with
  | earlyConflict C' =>
    exfalso
    have hinfC' := hsound.2.1 C' hres
    have hsatC' : C'.Satisfies ![1, 0, 0] := by
      have h1 := hsound.1 ![1, 0, 0] hwitX
      rw [hres, ReduceMixedResult.constraint_earlyConflict] at h1; exact h1
    exact (isInfeasible_iff_forall_not_satisfies hbox1).mp hinfC' ![1, 0, 0] hwit_loc hsatC'
  | reducedReason C_red =>
    rcases hsound.2.2 C_red hres with ⟨hsupp, hinf_res⟩
    exact ⟨C_red, rfl, fun x hx ↦ by
      have h1 := hsound.1 x hx; rw [hres, ReduceMixedResult.constraint_reducedReason] at h1
      exact h1, hsupp, hconfl_feas, hconfl_inf, hinf_res hconfl_feas (hState.2.2 ▸ hconfl_inf)⟩

end Papers.arxiv_2410_15110
