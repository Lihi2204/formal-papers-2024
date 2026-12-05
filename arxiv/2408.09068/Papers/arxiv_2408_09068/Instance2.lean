module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angus Gaudry, Vicky Mak-Hau, "A Rapid
   Algorithm for Beam Illumination Patterns and Hopping Time Plan", arXiv:2408.09068,
   https://arxiv.org/abs/2408.09068. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09068.DP2Splitting

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Numerical Experiment Test Instance 2 (`INS2`)

Formalization of the 15-beam satellite beam-hopping benchmark instance (`INS2`) from Gaudry and
Mak-Hau (`arXiv:2408.09068v1`, `ijcai22.tex`) under standard Lean
axioms, covering the integer beam demand profile, the adjacent-beam interference graph and an
explicit proper 3-coloring, DP2 binary-layer diagnostics, optimal unconstrained 6-pattern
schedules for the fixed-length and flexible-length super-frame models (including monotone
dwell-time symmetry elimination), unconstrained DP2 8-pattern schedules, and concrete
interference-free cardinality-bounded DP2 schedules.

## Main declarations

- **Demand profile, interference graph, and 3-coloring**:
  `Papers.arxiv_2408_09068.ins2Demands`, `Papers.arxiv_2408_09068.ins2Demands_def`,
  `Papers.arxiv_2408_09068.ins2Demands_apply`, `Papers.arxiv_2408_09068.ins2AdjBool`,
  `Papers.arxiv_2408_09068.ins2AdjBool_def`, `Papers.arxiv_2408_09068.ins2AdjBool_symm`,
  `Papers.arxiv_2408_09068.ins2AdjBool_self`, `Papers.arxiv_2408_09068.ins2Graph`,
  `Papers.arxiv_2408_09068.ins2Graph_adj`, `Papers.arxiv_2408_09068.ins2Coloring`,
  `Papers.arxiv_2408_09068.ins2Coloring_apply`,
  `Papers.arxiv_2408_09068.ins2Graph_colorable_three`.
- **DP2 layer diagnostics and schedule feasibility**:
  `Papers.arxiv_2408_09068.ins2_distinctDemandCount`,
  `Papers.arxiv_2408_09068.ins2_dp2MaxDemand`, `Papers.arxiv_2408_09068.ins2_dp2NumBits`,
  `Papers.arxiv_2408_09068.ins2_dp2ActiveBits`,
  `Papers.arxiv_2408_09068.ins2_dp2ActiveBits_card`,
  `Papers.arxiv_2408_09068.ins2_six_pattern_form2`,
  `Papers.arxiv_2408_09068.ins2_six_pattern_form3`,
  `Papers.arxiv_2408_09068.ins2_six_pattern_form3_monotone`,
  `Papers.arxiv_2408_09068.ins2_dp2_unconstrained_form2`,
  `Papers.arxiv_2408_09068.ins2_dp2_unconstrained_form3`,
  `Papers.arxiv_2408_09068.ins2_dp2_setting3_feasible`.

## Source correspondence

Anchored to `ijcai22.tex` (Section 5 and Appendix A,
lines 550–726):

- Appendix A (`Test Instance 2`, lines 697–726): `ins2Demands`, `ins2AdjBool`, `ins2Graph`,
  `ins2Coloring`, `ins2Graph_colorable_three`.
- Section 5 (`\label{Sec:results}`, lines 550–586, 652):
  `ins2_distinctDemandCount`, `ins2_dp2MaxDemand`, `ins2_dp2NumBits`, `ins2_dp2ActiveBits`,
  `ins2_dp2ActiveBits_card`, `ins2_six_pattern_form2`, `ins2_six_pattern_form3`,
  `ins2_six_pattern_form3_monotone`, `ins2_dp2_unconstrained_form2`,
  `ins2_dp2_unconstrained_form3`, `ins2_dp2_setting3_feasible`.

## Formalization Notes

Formalization notes for Section 5 and Appendix A (`ijcai22.tex`,
lines 550–726):

- Line 652 states that DP2 uses eight patterns on `INS2` for Settings 1 and 2 and describes this
  as matching the exact optimal value, whereas Table 1 (`\label{T:mathmodels}`, line 577) lists
  optimal objective `6` for Formulation 3 and F3S under Setting 2 on `INS2` (witnessed explicitly
  by `ins2_six_pattern_form2`, `ins2_six_pattern_form3`, and `ins2_six_pattern_form3_monotone`).
- Section 5 and Appendix A omit the numerical `Nmax` bound used in Setting 3;
  `ins2_dp2_setting3_feasible` instantiates the DP2 Setting-3 construction on `ins2Graph` with
  `Nmax = 4` (`25` patterns).
-/

public section

namespace Papers.arxiv_2408_09068

/-! ### 1. Finite-pattern unconstrained feasibility helpers -/

section Helpers

private lemma isForm2Feasible_bot_of_patterns {nP nB : ℕ}
    (D : Fin nB → ℕ) (M : ℕ) (w : Fin nP → ℕ) (pat : Fin nP → Fin nB → Bool)
    (hw_pos : ∀ p, 1 ≤ w p) (hw_le : ∀ p, w p ≤ M)
    (hsum : ∀ b, ∑ p : Fin nP, (if pat p b then w p else 0) = D b) :
    ∃ (z : Fin nP → ℕ → ℝ) (y : Fin nP → ℕ → Fin nB → ℝ),
      IsForm2Feasible (⊥ : SimpleGraph (Fin nB)) (sharpWeightSet M)
        (fun b ↦ (D b : ℝ)) z y ∧
      fixedSFObj (sharpWeightSet M) z = (nP : ℝ) := by
  classical
  let z : Fin nP → ℕ → ℝ := fun p h ↦ if h = w p then 1 else 0
  let y : Fin nP → ℕ → Fin nB → ℝ := fun p h b ↦ if h = w p ∧ pat p b = true then 1 else 0
  have hw_mem : ∀ p, w p ∈ sharpWeightSet M := fun p ↦
    (mem_sharpWeightSet_iff M (w p)).mpr ⟨hw_pos p, hw_le p⟩
  have hobj : fixedSFObj (sharpWeightSet M) z = (nP : ℝ) := by
    rw [fixedSFObj_def]
    have hp : ∀ p : Fin nP, ∑ h ∈ sharpWeightSet M, z p h = 1 := fun p ↦ by
      dsimp [z]; rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hnot ↦ absurd (hw_mem p) hnot]
    simp_rw [hp]; simp
  refine ⟨z, y, ?_, hobj⟩
  rw [isForm2Feasible_iff]
  refine ⟨fun p h _ ↦ Optimization.isBinary_ite _, fun p h b _ ↦ Optimization.isBinary_ite _,
    ?_, fun b ↦ ?_⟩
  · rw [isForm1Core_iff]
    refine ⟨fun p h b _ ↦ ?_, fun p ↦ ?_, fun p h b b' _ hadj ↦ ?_⟩
    · dsimp [z, y]; split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd h1.1 h2
      · exact zero_le_one
      · exact le_rfl
    · dsimp [z]; rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hnot ↦ absurd (hw_mem p) hnot]
    · exact False.elim ((SimpleGraph.bot_adj b b').mp hadj)
  · have hp : ∀ p : Fin nP, ∑ h ∈ sharpWeightSet M, (h : ℝ) * y p h b =
        ((if pat p b then w p else 0 : ℕ) : ℝ) := fun p ↦ by
      dsimp [y]; rw [Finset.sum_eq_single (w p)]
      · by_cases hb : pat p b = true <;> simp [hb]
      · intro h _ hne; simp [hne]
      · intro hnot; exact absurd (hw_mem p) hnot
    simp_rw [hp, ← Nat.cast_sum, hsum b]

private lemma isForm3UnboundedCardFeasible_bot_of_patterns {nP nB : ℕ}
    (D : Fin nB → ℕ) (M : ℕ) (w : Fin nP → ℕ) (pat : Fin nP → Fin nB → Bool)
    (hw_le : ∀ p, w p ≤ M)
    (hsum : ∀ b, ∑ p : Fin nP, (if pat p b then w p else 0) = D b) :
    IsForm3UnboundedCardFeasible (⊥ : SimpleGraph (Fin nB))
      (fun b ↦ (D b : ℝ)) (M : ℝ)
      (fun _ ↦ 1) (fun p b ↦ if pat p b then 1 else 0)
      (fun p ↦ (w p : ℝ)) (fun p b ↦ if pat p b then (w p : ℝ) else 0) ∧
    flexSFObj (fun _ : Fin nP ↦ (1 : ℝ)) = (nP : ℝ) := by
  refine ⟨?_, by rw [flexSFObj_def]; simp⟩
  rw [isForm3UnboundedCardFeasible_iff]
  refine ⟨fun _ ↦ Optimization.isBinary_one, fun p b ↦ Optimization.isBinary_ite _,
    fun _ ↦ Nat.cast_nonneg _, fun p b ↦ ?_, ?_⟩
  · split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]
  · rw [isForm3Core_iff]
    refine ⟨fun p b ↦ ?_, fun p b ↦ ?_, fun b ↦ ?_, fun p b ↦ ?_, fun p b ↦ ?_,
      fun p b b' hadj ↦ ?_⟩
    · split_ifs <;> norm_num
    · split_ifs with hb
      · rw [mul_one]
        have hle : w p ≤ D b := by
          calc
            w p = (if pat p b then w p else 0) :=
              (ite_eq_left_iff.mpr fun hnot ↦ absurd hb hnot).symm
            _ ≤ ∑ p' : Fin nP, (if pat p' b then w p' else 0) :=
              Finset.single_le_sum (f := fun p' ↦ if pat p' b then w p' else 0)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
            _ = D b := hsum b
        exact_mod_cast hle
      · rw [mul_zero]
    · have hp : ∀ p : Fin nP, (if pat p b then (w p : ℝ) else 0) =
          ((if pat p b then w p else 0 : ℕ) : ℝ) := fun p ↦ by
        split_ifs <;> [rfl; exact Nat.cast_zero.symm]
      simp_rw [hp, ← Nat.cast_sum, hsum b]
    · split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) (w p), Nat.cast_nonneg (α := ℝ) M]
    · split_ifs
      · linarith
      · have hwM : (w p : ℝ) ≤ (M : ℝ) := by exact_mod_cast hw_le p
        linarith
    · exact False.elim ((SimpleGraph.bot_adj b b').mp hadj)

end Helpers

/-! ### 2. Demand profile, interference graph, and proper 3-coloring -/

section GraphAndDemands

/-- Integer beam demand profile `[20, 94, 89, 109, 63, 156, 70, 93, 86, 50, 132, 101, 28, 31, 39]`
on `15` beams. -/
def ins2Demands (b : Fin 15) : ℕ :=
  match b.1 with
  | 0 => 20 | 1 => 94 | 2 => 89 | 3 => 109 | 4 => 63
  | 5 => 156 | 6 => 70 | 7 => 93 | 8 => 86 | 9 => 50
  | 10 => 132 | 11 => 101 | 12 => 28 | 13 => 31 | _ => 39

/-- Definitional expansion of `ins2Demands` as a function on `Fin 15`. -/
lemma ins2Demands_def :
    ins2Demands = fun b : Fin 15 ↦
      match b.1 with
      | 0 => 20 | 1 => 94 | 2 => 89 | 3 => 109 | 4 => 63
      | 5 => 156 | 6 => 70 | 7 => 93 | 8 => 86 | 9 => 50
      | 10 => 132 | 11 => 101 | 12 => 28 | 13 => 31 | _ => 39 := by rfl

/-- Pointwise evaluation of `ins2Demands`. -/
@[simp, grind =]
lemma ins2Demands_apply (b : Fin 15) :
    ins2Demands b =
      match b.1 with
      | 0 => 20 | 1 => 94 | 2 => 89 | 3 => 109 | 4 => 63
      | 5 => 156 | 6 => 70 | 7 => 93 | 8 => 86 | 9 => 50
      | 10 => 132 | 11 => 101 | 12 => 28 | 13 => 31 | _ => 39 := by rfl

/-- Symmetric Boolean adjacency indicator on `Fin 15` for the 15-beam adjacent-beam interference
graph (0-indexed). -/
def ins2AdjBool (u v : Fin 15) : Bool :=
  let a := min u.1 v.1
  let b := max u.1 v.1
  (a == 0 && (b == 1 || b == 5 || b == 6)) ||
  (a == 1 && (b == 2 || b == 6 || b == 7)) ||
  (a == 2 && (b == 3 || b == 7 || b == 8)) ||
  (a == 3 && (b == 4 || b == 8 || b == 9)) ||
  (a == 4 && b == 9) ||
  (a == 5 && (b == 6 || b == 10)) ||
  (a == 6 && (b == 7 || b == 10 || b == 11)) ||
  (a == 7 && (b == 8 || b == 11 || b == 12)) ||
  (a == 8 && (b == 9 || b == 12 || b == 13)) ||
  (a == 9 && (b == 13 || b == 14)) ||
  (a == 10 && b == 11) ||
  (a == 11 && b == 12) ||
  (a == 12 && b == 13) ||
  (a == 13 && b == 14)

/-- Definitional expansion of `ins2AdjBool` at a pair of vertices `(u, v)`. -/
lemma ins2AdjBool_def (u v : Fin 15) :
    ins2AdjBool u v =
      (let a := min u.1 v.1
      let b := max u.1 v.1
      (a == 0 && (b == 1 || b == 5 || b == 6)) ||
      (a == 1 && (b == 2 || b == 6 || b == 7)) ||
      (a == 2 && (b == 3 || b == 7 || b == 8)) ||
      (a == 3 && (b == 4 || b == 8 || b == 9)) ||
      (a == 4 && b == 9) ||
      (a == 5 && (b == 6 || b == 10)) ||
      (a == 6 && (b == 7 || b == 10 || b == 11)) ||
      (a == 7 && (b == 8 || b == 11 || b == 12)) ||
      (a == 8 && (b == 9 || b == 12 || b == 13)) ||
      (a == 9 && (b == 13 || b == 14)) ||
      (a == 10 && b == 11) ||
      (a == 11 && b == 12) ||
      (a == 12 && b == 13) ||
      (a == 13 && b == 14)) := by rfl

/-- Symmetry of the Boolean adjacency indicator `ins2AdjBool`. -/
lemma ins2AdjBool_symm (u v : Fin 15) : ins2AdjBool u v = ins2AdjBool v u := by
  revert u v; decide

/-- Irreflexivity of the Boolean adjacency indicator `ins2AdjBool`. -/
@[simp, grind =]
lemma ins2AdjBool_self (u : Fin 15) : ins2AdjBool u u = false := by
  revert u; decide

/-- Adjacent-beam interference graph on `Fin 15` induced by `ins2AdjBool`. -/
def ins2Graph : SimpleGraph (Fin 15) where
  Adj u v := ins2AdjBool u v = true
  symm := ⟨fun u v huv ↦ by rw [ins2AdjBool_symm]; exact huv⟩
  loopless := ⟨fun u hu ↦ by simp at hu⟩

/-- Adjacency in `ins2Graph` is given by `ins2AdjBool u v = true`. -/
@[simp, grind =]
lemma ins2Graph_adj (u v : Fin 15) : ins2Graph.Adj u v ↔ ins2AdjBool u v = true := by
  rfl

/-- Explicit proper 3-coloring `[0, 1, 2, 0, 1, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1]` of `ins2Graph`. -/
def ins2Coloring : ins2Graph.Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk
    (fun b : Fin 15 ↦
      match b.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 1
      | 5 => 1 | 6 => 2 | 7 => 0 | 8 => 1 | 9 => 2
      | 10 => 0 | 11 => 1 | 12 => 2 | 13 => 0 | _ => 1)
    (fun {u v} hadj ↦ by
      have hvalid : ∀ a b : Fin 15, ins2AdjBool a b = true →
          (match a.1 with
            | 0 => (0 : Fin 3) | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 1
            | 5 => 1 | 6 => 2 | 7 => 0 | 8 => 1 | 9 => 2
            | 10 => 0 | 11 => 1 | 12 => 2 | 13 => 0 | _ => 1) ≠
          (match b.1 with
            | 0 => (0 : Fin 3) | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 1
            | 5 => 1 | 6 => 2 | 7 => 0 | 8 => 1 | 9 => 2
            | 10 => 0 | 11 => 1 | 12 => 2 | 13 => 0 | _ => 1) := by decide
      exact hvalid u v ((ins2Graph_adj u v).mp hadj))

/-- Pointwise evaluation of the proper 3-coloring `ins2Coloring`. -/
@[simp, grind =]
lemma ins2Coloring_apply (b : Fin 15) :
    ins2Coloring b =
      match b.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 1
      | 5 => 1 | 6 => 2 | 7 => 0 | 8 => 1 | 9 => 2
      | 10 => 0 | 11 => 1 | 12 => 2 | 13 => 0 | _ => 1 := by rfl

/-- The 15-beam interference graph `ins2Graph` is 3-colorable. -/
theorem ins2Graph_colorable_three : ins2Graph.Colorable 3 := by
  exact ⟨ins2Coloring⟩

end GraphAndDemands

/-! ### 3. Binary-layer diagnostics and feasible schedules -/

section Schedules

/-- All `15` beam demands in `ins2Demands` are distinct. -/
theorem ins2_distinctDemandCount : distinctDemandCount ins2Demands = 15 := by
  rw [distinctDemandCount_def]; decide

/-- The maximum beam demand of `ins2Demands` is `156`. -/
theorem ins2_dp2MaxDemand : dp2MaxDemand ins2Demands = 156 := by
  rw [dp2MaxDemand_def]; decide

/-- The greedy power-of-two decomposition uses `8` binary layers on `ins2Demands`. -/
theorem ins2_dp2NumBits : dp2NumBits ins2Demands = 8 := by
  rw [dp2NumBits_def, ins2_dp2MaxDemand]; decide

/-- All `8` binary layers `0, ..., 7` are active in `dp2ActiveBits ins2Demands`. -/
theorem ins2_dp2ActiveBits : dp2ActiveBits ins2Demands = Finset.range 8 := by
  ext j
  rw [mem_dp2ActiveBits_iff, ins2_dp2NumBits, Finset.mem_range]
  refine ⟨fun ⟨hj, _⟩ ↦ hj, fun hj ↦ ⟨hj, ?_⟩⟩
  have htest : ∀ b : Fin 15,
      dp2Pattern ins2Demands j b = if (ins2Demands b).testBit j then 1 else 0 :=
    dp2Pattern_eq_testBit ins2Demands (by rw [ins2_dp2NumBits]; exact hj)
  simp_rw [htest]
  have hbit : ∀ k : Fin 8, ∃ b : Fin 15, (if (ins2Demands b).testBit k.1 then 1 else 0) = 1 := by
    decide
  exact hbit ⟨j, hj⟩

/-- `dp2ActiveBits ins2Demands` has cardinality `8`. -/
theorem ins2_dp2ActiveBits_card : (dp2ActiveBits ins2Demands).card = 8 := by
  rw [ins2_dp2ActiveBits, Finset.card_range]

private def ins2SixWeights (p : Fin 6) : ℕ :=
  match p.1 with
  | 0 => 8 | 1 => 20 | 2 => 23 | 3 => 24 | 4 => 31 | _ => 50

private def ins2SixMask (p : Fin 6) (b : Fin 15) : Bool :=
  match p.1 with
  | 0 => b.1 == 2 || b.1 == 3 || b.1 == 4 || b.1 == 5 || b.1 == 8 || b.1 == 10 ||
      b.1 == 11 || b.1 == 12 || b.1 == 14
  | 1 => b.1 == 0 || b.1 == 1 || b.1 == 3 || b.1 == 5 || b.1 == 6 || b.1 == 7 ||
      b.1 == 10 || b.1 == 11 || b.1 == 12
  | 2 => b.1 == 5 || b.1 == 7 || b.1 == 8 || b.1 == 10 || b.1 == 11
  | 3 => b.1 == 1 || b.1 == 4 || b.1 == 5 || b.1 == 8
  | 4 => b.1 == 2 || b.1 == 3 || b.1 == 4 || b.1 == 5 || b.1 == 8 || b.1 == 10 ||
      b.1 == 13 || b.1 == 14
  | _ => b.1 == 1 || b.1 == 2 || b.1 == 3 || b.1 == 5 || b.1 == 6 || b.1 == 7 ||
      b.1 == 9 || b.1 == 10 || b.1 == 11

/-- Explicit 6-pattern feasible solution with integer weights `[8, 20, 23, 24, 31, 50]` for the
linearized fixed-length super-frame binary integer program (`IsForm2Feasible`) on `ins2Demands`
without interference or cardinality constraints (`G = ⊥`). -/
theorem ins2_six_pattern_form2 :
    ∃ (z : Fin 6 → ℕ → ℝ) (y : Fin 6 → ℕ → Fin 15 → ℝ),
      IsForm2Feasible (⊥ : SimpleGraph (Fin 15)) (sharpWeightSet 156)
        (fun b ↦ (ins2Demands b : ℝ)) z y ∧
      fixedSFObj (sharpWeightSet 156) z = 6 := by
  exact isForm2Feasible_bot_of_patterns ins2Demands 156 ins2SixWeights ins2SixMask
    (by decide) (by decide) (by decide)

/-- Explicit 6-pattern feasible solution with dwell times `[8, 20, 23, 24, 31, 50]` for the
unbounded-cardinality flexible-length super-frame mixed-integer linear program
(`IsForm3UnboundedCardFeasible`) on `ins2Demands` without interference constraints (`G = ⊥`). -/
theorem ins2_six_pattern_form3 :
    ∃ (z : Fin 6 → ℝ) (y : Fin 6 → Fin 15 → ℝ) (T : Fin 6 → ℝ) (x : Fin 6 → Fin 15 → ℝ),
      IsForm3UnboundedCardFeasible (⊥ : SimpleGraph (Fin 15))
        (fun b ↦ (ins2Demands b : ℝ)) 156 z y T x ∧
      flexSFObj z = 6 := by
  obtain ⟨hfeas, hobj⟩ := isForm3UnboundedCardFeasible_bot_of_patterns ins2Demands 156
    ins2SixWeights ins2SixMask (by decide) (by decide)
  exact ⟨_, _, _, _, hfeas, by norm_num at hobj; exact hobj⟩

/-- Explicit 6-pattern feasible solution with nondecreasing dwell times `[8, 20, 23, 24, 31, 50]`
satisfying monotone dwell-time symmetry elimination (`IsMonotoneDwell`) for the
unbounded-cardinality flexible-length super-frame mixed-integer linear program on `ins2Demands`
without interference constraints (`G = ⊥`). -/
theorem ins2_six_pattern_form3_monotone :
    ∃ (z : Fin 6 → ℝ) (y : Fin 6 → Fin 15 → ℝ) (T : Fin 6 → ℝ) (x : Fin 6 → Fin 15 → ℝ),
      IsForm3UnboundedCardFeasible (⊥ : SimpleGraph (Fin 15))
        (fun b ↦ (ins2Demands b : ℝ)) 156 z y T x ∧
      IsMonotoneDwell T ∧
      flexSFObj z = 6 := by
  obtain ⟨hfeas, hobj⟩ := isForm3UnboundedCardFeasible_bot_of_patterns ins2Demands 156
    ins2SixWeights ins2SixMask (by decide) (by decide)
  have hmono : IsMonotoneDwell (fun p : Fin 6 ↦ (ins2SixWeights p : ℝ)) := by
    rw [isMonotoneDwell_iff_monotone]
    have hm : Monotone ins2SixWeights := by decide
    exact fun i j hij ↦ Nat.cast_le.mpr (hm hij)
  exact ⟨_, _, _, _, hfeas, hmono, by norm_num at hobj; exact hobj⟩

/-- Unconstrained power-of-two decomposition schedule feasible for the linearized fixed-length
super-frame binary integer program (`IsForm2Feasible`) on `ins2Demands` (`G = ⊥`), achieving
objective value `8`. -/
theorem ins2_dp2_unconstrained_form2 :
    ∃ (z : Fin 8 → ℕ → ℝ) (y : Fin 8 → ℕ → Fin 15 → ℝ),
      IsForm2Feasible (⊥ : SimpleGraph (Fin 15)) (sharpWeightSet 156)
        (fun b ↦ (ins2Demands b : ℝ)) z y ∧
      fixedSFObj (sharpWeightSet 156) z = 8 := by
  have h := dp2_isForm2Feasible_bot_sharp ins2Demands
  rw [ins2_dp2ActiveBits_card, ins2_dp2MaxDemand] at h
  rcases h with ⟨z, y, hfeas, hobj, _⟩
  exact ⟨z, y, hfeas, by norm_num at hobj; exact hobj⟩

/-- Unconstrained power-of-two decomposition schedule feasible for the unbounded-cardinality
flexible-length super-frame mixed-integer linear program (`IsForm3UnboundedCardFeasible`) on
`ins2Demands` (`G = ⊥`), achieving objective value `8`. -/
theorem ins2_dp2_unconstrained_form3 :
    ∃ (z : Fin 8 → ℝ) (y : Fin 8 → Fin 15 → ℝ) (T : Fin 8 → ℝ) (x : Fin 8 → Fin 15 → ℝ),
      IsForm3UnboundedCardFeasible (⊥ : SimpleGraph (Fin 15))
        (fun b ↦ (ins2Demands b : ℝ)) 156 z y T x ∧
      flexSFObj z = 8 := by
  have h := dp2_isForm3UnboundedCardFeasible_bot ins2Demands
  rw [ins2_dp2ActiveBits_card, ins2_dp2MaxDemand] at h
  rcases h with ⟨z, y, T, x, hfeas, hobj, _⟩
  exact ⟨z, y, T, x, hfeas, by norm_num at hobj; exact hobj⟩

/-- Color- and cardinality-split power-of-two decomposition schedule feasible for the full
flexible-length super-frame mixed-integer linear program (`IsForm3Feasible`) on `ins2Graph` and
`ins2Demands` with simultaneous-beam limit `Nmax = 4`, producing `25` independent
bounded-cardinality patterns. -/
theorem ins2_dp2_setting3_feasible :
    ∃ (z : Fin 25 → ℝ) (y : Fin 25 → Fin 15 → ℝ) (T : Fin 25 → ℝ) (x : Fin 25 → Fin 15 → ℝ),
      IsForm3Feasible ins2Graph (fun b ↦ (ins2Demands b : ℝ)) 156 4 z y T x ∧
      flexSFObj z = 25 := by
  classical
  let P := Σ (j : {j // j ∈ dp2ActiveBits ins2Demands}) (i : Fin 3),
    Fin (((colorSplit ins2Coloring (dp2LayerSet ins2Demands j.1) i).card + 4 - 1) / 4)
  let layerCount : ℕ → ℕ := fun j ↦
    ∑ i : Fin 3, (((Finset.univ.filter (fun b : Fin 15 ↦
      (ins2Demands b).testBit j = true ∧ ins2Coloring b = i)).card + 4 - 1) / 4)
  have hcard : Fintype.card P = 25 := by
    rw [card_dp2SplitPatterns_eq ins2Demands ins2Coloring ins2_dp2ActiveBits]
    change ∑ j : Fin 8, layerCount j.1 = 25
    have hlo : layerCount 0 + layerCount 1 + layerCount 2 + layerCount 3 = 14 := by decide
    have hhi : layerCount 4 + layerCount 5 + layerCount 6 + layerCount 7 = 11 := by decide
    rw [Fin.sum_univ_eight]
    change layerCount 0 + layerCount 1 + layerCount 2 + layerCount 3 +
      layerCount 4 + layerCount 5 + layerCount 6 + layerCount 7 = 25
    omega
  obtain ⟨z, y, T, x, hfeas, hobj, _⟩ :=
    dp2_isForm3Feasible_of_coloring ins2Demands ins2Coloring (Nmax := 4) (by decide)
  rw [ins2_dp2MaxDemand] at hfeas
  let e : P ≃ Fin 25 := (Fintype.equivFin P).trans (finCongr hcard)
  obtain ⟨hfeas', hobj'⟩ := isForm3Feasible_of_equiv hfeas e
  refine ⟨_, _, _, _, hfeas', ?_⟩
  rw [hobj', hobj, hcard]
  norm_num

end Schedules

end Papers.arxiv_2408_09068
