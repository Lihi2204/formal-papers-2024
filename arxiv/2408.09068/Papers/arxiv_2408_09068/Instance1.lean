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
# Finite-Pattern Feasibility Constructors and Test Instance 1 (`INS1`)

Reusable finite-pattern schedule constructors for fixed-length and flexible-length super-frame
formulations together with the complete `10`-beam benchmark instance `INS1` from Gaudry and
Mak-Hau (`arXiv:2408.09068v1`, `ijcai22.tex`), verified under
standard Lean axioms. Covers the demand profile, adjacent-beam interference graph, explicit proper
3-coloring, DP2 bit-layer diagnostics, unconstrained 5-pattern and DP2 6-pattern schedules,
Setting-3 (`Nmax = 3`) 8-pattern optimal schedules for Formulations 2 and 3 (with monotone dwell
times), and Setting-3 DP2 15-pattern schedules.

## Main declarations

- **Shared finite-pattern feasibility constructors**:
  `Papers.arxiv_2408_09068.isForm2CardFeasible_of_patterns`,
  `Papers.arxiv_2408_09068.isForm2Feasible_bot_of_patterns`,
  `Papers.arxiv_2408_09068.isForm3Feasible_explicit_of_patterns`,
  `Papers.arxiv_2408_09068.isForm3Feasible_of_patterns`,
  `Papers.arxiv_2408_09068.isForm3Feasible_monotone_of_patterns`,
  `Papers.arxiv_2408_09068.isForm3UnboundedCardFeasible_bot_of_patterns`.
- **Test Instance 1 (`INS1`) data and coloring**:
  `Papers.arxiv_2408_09068.ins1Demands`, `Papers.arxiv_2408_09068.ins1AdjBool`,
  `Papers.arxiv_2408_09068.ins1Graph`, `Papers.arxiv_2408_09068.ins1Coloring`,
  `Papers.arxiv_2408_09068.ins1Graph_colorable_three`.
- **Test Instance 1 (`INS1`) DP2 diagnostics and schedules**:
  `Papers.arxiv_2408_09068.ins1_distinctDemandCount`,
  `Papers.arxiv_2408_09068.ins1_dp2MaxDemand`, `Papers.arxiv_2408_09068.ins1_dp2NumBits`,
  `Papers.arxiv_2408_09068.ins1_dp2ActiveBits`,
  `Papers.arxiv_2408_09068.ins1_dp2ActiveBits_card`,
  `Papers.arxiv_2408_09068.ins1_five_pattern_form2`,
  `Papers.arxiv_2408_09068.ins1_five_pattern_form3`,
  `Papers.arxiv_2408_09068.ins1_five_pattern_form3_monotone`,
  `Papers.arxiv_2408_09068.ins1_eight_pattern_setting3_form2`,
  `Papers.arxiv_2408_09068.ins1_eight_pattern_setting3_form3`,
  `Papers.arxiv_2408_09068.ins1_dp2_unconstrained_form2`,
  `Papers.arxiv_2408_09068.ins1_dp2_unconstrained_form3`,
  `Papers.arxiv_2408_09068.ins1_dp2_setting3_card`,
  `Papers.arxiv_2408_09068.ins1_dp2_setting3_form2`,
  `Papers.arxiv_2408_09068.ins1_dp2_setting3_feasible`.

## Source correspondence

Anchored to `ijcai22.tex` (Section 5 and Appendix A,
lines 550–695):

- Appendix A (`Test Instance 1`, lines 673–695): `ins1Demands`, `ins1AdjBool`, `ins1Graph`,
  `ins1Coloring`, `ins1Graph_colorable_three`.
- `\label{Sec:results}`, `\label{T:mathmodels}` (lines 550–586, 652):
  `ins1_distinctDemandCount`, `ins1_dp2MaxDemand`, `ins1_dp2NumBits`, `ins1_dp2ActiveBits`,
  `ins1_dp2ActiveBits_card`, `ins1_five_pattern_form2`, `ins1_five_pattern_form3`,
  `ins1_five_pattern_form3_monotone` (Table 1 Settings 1–2 optimal value `5`, lines 571 and 575),
  `ins1_eight_pattern_setting3_form2`, `ins1_eight_pattern_setting3_form3` (Table 1 Setting 3
  optimal value `8` for F2, F3, and F3S, line 579), `ins1_dp2_unconstrained_form2`,
  `ins1_dp2_unconstrained_form3` (line 652), `ins1_dp2_setting3_card`,
  `ins1_dp2_setting3_form2`, `ins1_dp2_setting3_feasible`.

## Formalization Notes

Formalization notes for Section 5 and Appendix A (`ijcai22.tex`,
lines 550–695):

- Lines 557 and 652 report `INS1` as having `max D_b = 39`, whereas Appendix A (lines 678–681)
  gives `Demands = [20, 56, 30, 28, 15, 2, 39, 10, 38, 29]`, whose actual maximum is `56`
  (`ins1_dp2MaxDemand`); because `Nat.log 2 39 = Nat.log 2 56 = 5`, the DP2 layer count
  `ins1_dp2NumBits = 6` is unaffected.
- Section 5 and Appendix A omit the numerical `Nmax` bound used in Setting 3; setting `Nmax = 3`
  matches the Table 1 Setting-3 optimal objective value `8` (`ins1_eight_pattern_setting3_form2`,
  `ins1_eight_pattern_setting3_form3`) and yields `15` patterns under the raw DP2 color-and-card
  splitting heuristic (`ins1_dp2_setting3_feasible`).
-/

public section

namespace Papers.arxiv_2408_09068

/-! ### 1. Shared finite-pattern feasibility constructors -/

section PatternConstructors

/-- Constructs a feasible solution to the cardinality-constrained linearized fixed-length
super-frame BILP (`IsForm2CardFeasible`) over `sharpWeightSet M` with objective `nP` from `nP`
Boolean beam patterns `pat` and positive integer weights `w` bounded by `M` whose weighted
pattern incidences sum to `D`, pairwise avoid edges of `G`, and each illuminate at most `Nmax`
beams. -/
theorem isForm2CardFeasible_of_patterns {nP nB : ℕ}
    (G : SimpleGraph (Fin nB)) (D : Fin nB → ℕ) (M Nmax : ℕ)
    (w : Fin nP → ℕ) (pat : Fin nP → Fin nB → Bool)
    (hw_pos : ∀ p, 1 ≤ w p) (hw_le : ∀ p, w p ≤ M)
    (hsum : ∀ b, ∑ p : Fin nP, (if pat p b then w p else 0) = D b)
    (hadj : ∀ p b b', G.Adj b b' → ¬ (pat p b = true ∧ pat p b' = true))
    (hcard : ∀ p, (Finset.univ.filter (fun b ↦ pat p b = true)).card ≤ Nmax) :
    ∃ (z : Fin nP → ℕ → ℝ) (y : Fin nP → ℕ → Fin nB → ℝ),
      IsForm2CardFeasible G (sharpWeightSet M) (fun b ↦ (D b : ℝ)) Nmax z y ∧
      fixedSFObj (sharpWeightSet M) z = (nP : ℝ) := by
  classical
  let z : Fin nP → ℕ → ℝ := fun p h ↦ if h = w p then 1 else 0
  let y : Fin nP → ℕ → Fin nB → ℝ := fun p h b ↦ if h = w p ∧ pat p b = true then 1 else 0
  have hw_mem : ∀ p, w p ∈ sharpWeightSet M := fun p ↦
    (mem_sharpWeightSet_iff M (w p)).mpr ⟨hw_pos p, hw_le p⟩
  have hy_sum : ∀ (p : Fin nP) (f : ℕ → ℝ) (b : Fin nB),
      ∑ h ∈ sharpWeightSet M, f h * y p h b =
        if pat p b = true then f (w p) else 0 := fun p f b ↦ by
    dsimp [y]; rw [Finset.sum_eq_single (w p)]
    · by_cases hb : pat p b = true <;> simp [hb]
    · intro h _ hne; simp [hne]
    · intro hnot; exact absurd (hw_mem p) hnot
  have hobj : fixedSFObj (sharpWeightSet M) z = (nP : ℝ) := by
    rw [fixedSFObj_def]
    have hp : ∀ p : Fin nP, ∑ h ∈ sharpWeightSet M, z p h = 1 := fun p ↦ by
      dsimp [z]; rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hnot ↦ absurd (hw_mem p) hnot]
    simp_rw [hp]; simp
  refine ⟨z, y, ?_, hobj⟩
  rw [isForm2CardFeasible_iff, isForm2Feasible_iff]
  refine ⟨⟨fun p h _ ↦ Optimization.isBinary_ite _, fun p h b _ ↦ Optimization.isBinary_ite _,
    ?_, fun b ↦ ?_⟩, fun p ↦ ?_⟩
  · rw [isForm1Core_iff]
    refine ⟨fun p h b _ ↦ ?_, fun p ↦ ?_, fun p h b b' _ hadj_bb' ↦ ?_⟩
    · dsimp [z, y]; split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd h1.1 h2
      · exact zero_le_one
      · exact le_rfl
    · dsimp [z]; rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
    · dsimp [y]; split_ifs with h1 h2
      · exact absurd ⟨h1.2, h2.2⟩ (hadj p b b' hadj_bb')
      all_goals norm_num
  · have hp : ∀ p : Fin nP, ∑ h ∈ sharpWeightSet M, (h : ℝ) * y p h b =
        ((if pat p b then w p else 0 : ℕ) : ℝ) := fun p ↦ by
      rw [hy_sum p (fun h ↦ (h : ℝ)) b]; by_cases hb : pat p b = true <;> simp [hb]
    simp_rw [hp, ← Nat.cast_sum, hsum b]
  · have h1 : ∀ b : Fin nB, ∑ h ∈ sharpWeightSet M, y p h b =
        if pat p b = true then (1 : ℝ) else 0 := fun b ↦ by simpa using hy_sum p (fun _ ↦ 1) b
    simp_rw [h1]; rw [Finset.sum_boole]; exact_mod_cast hcard p

/-- Constructs an unconstrained feasible solution to the linearized fixed-length super-frame BILP
(`IsForm2Feasible`) over the empty interference graph `⊥` and weight set `sharpWeightSet M` with
objective `nP` from `nP` Boolean beam patterns `pat` and positive integer weights `w ≤ M` summing
beamwise to `D`. -/
theorem isForm2Feasible_bot_of_patterns {nP nB : ℕ}
    (D : Fin nB → ℕ) (M : ℕ) (w : Fin nP → ℕ) (pat : Fin nP → Fin nB → Bool)
    (hw_pos : ∀ p, 1 ≤ w p) (hw_le : ∀ p, w p ≤ M)
    (hsum : ∀ b, ∑ p : Fin nP, (if pat p b then w p else 0) = D b) :
    ∃ (z : Fin nP → ℕ → ℝ) (y : Fin nP → ℕ → Fin nB → ℝ),
      IsForm2Feasible (⊥ : SimpleGraph (Fin nB)) (sharpWeightSet M)
        (fun b ↦ (D b : ℝ)) z y ∧
      fixedSFObj (sharpWeightSet M) z = (nP : ℝ) := by
  obtain ⟨z, y, hfeas, hobj⟩ :=
    isForm2CardFeasible_of_patterns (⊥ : SimpleGraph (Fin nB)) D M nB w pat hw_pos hw_le hsum
      (fun _ b b' hadj ↦ False.elim ((SimpleGraph.bot_adj b b').mp hadj))
      (fun _ ↦ (Finset.card_filter_le _ _).trans_eq (by simp))
  exact ⟨z, y, hfeas.isForm2Feasible, hobj⟩

/-- Explicit witness construction for the full flexible-length super-frame MILP
(`IsForm3Feasible`) with Big-M bound `M`, simultaneous-beam limit `Nmax`, and objective `nP` from
`nP` Boolean beam patterns `pat` and integer dwell times `w ≤ M` summing beamwise to `D`,
pairwise avoiding edges of `G`, and each illuminating at most `Nmax` beams. -/
theorem isForm3Feasible_explicit_of_patterns {nP nB : ℕ}
    (G : SimpleGraph (Fin nB)) (D : Fin nB → ℕ) (M Nmax : ℕ)
    (w : Fin nP → ℕ) (pat : Fin nP → Fin nB → Bool)
    (hw_le : ∀ p, w p ≤ M)
    (hsum : ∀ b, ∑ p : Fin nP, (if pat p b then w p else 0) = D b)
    (hadj : ∀ p b b', G.Adj b b' → ¬ (pat p b = true ∧ pat p b' = true))
    (hcard : ∀ p, (Finset.univ.filter (fun b ↦ pat p b = true)).card ≤ Nmax) :
    IsForm3Feasible G (fun b ↦ (D b : ℝ)) (M : ℝ) Nmax
      (fun _ ↦ 1) (fun p b ↦ if pat p b = true then 1 else 0)
      (fun p ↦ (w p : ℝ)) (fun p b ↦ if pat p b = true then (w p : ℝ) else 0) ∧
    flexSFObj (fun _ : Fin nP ↦ (1 : ℝ)) = (nP : ℝ) := by
  classical
  refine ⟨?_, by rw [flexSFObj_def]; simp⟩
  rw [isForm3Feasible_iff, isForm3UnboundedCardFeasible_iff, isForm3Core_iff]
  refine ⟨⟨fun _ ↦ Optimization.isBinary_one, fun p b ↦ Optimization.isBinary_ite _,
    fun _ ↦ Nat.cast_nonneg _, fun p b ↦ ?_,
    ⟨fun p b ↦ ?_, fun p b ↦ ?_, fun b ↦ ?_, fun p b ↦ ?_, fun p b ↦ ?_,
      fun p b b' hadj_bb' ↦ ?_⟩⟩, fun p ↦ ?_⟩
  · split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]
  · split_ifs <;> norm_num
  · split_ifs with hb
    · rw [mul_one]
      have hle : w p ≤ D b := calc
        w p = (if pat p b then w p else 0) := by simp [hb]
        _ ≤ ∑ p' : Fin nP, (if pat p' b then w p' else 0) :=
          Finset.single_le_sum (f := fun p' ↦ if pat p' b then w p' else 0)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
        _ = D b := hsum b
      exact_mod_cast hle
    · rw [mul_zero]
  · have hp : ∀ p : Fin nP,
        (if pat p b = true then (w p : ℝ) else 0) = ((if pat p b then w p else 0 : ℕ) : ℝ) :=
      fun p ↦ by cases pat p b <;> simp
    simp_rw [hp, ← Nat.cast_sum, hsum b]
  · split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) (w p), Nat.cast_nonneg (α := ℝ) M]
  · split_ifs
    · linarith
    · have hwM : (w p : ℝ) ≤ (M : ℝ) := by exact_mod_cast hw_le p
      linarith
  · split_ifs with hb hb'
    · exact absurd ⟨hb, hb'⟩ (hadj p b b' hadj_bb')
    all_goals norm_num
  · rw [Finset.sum_boole]; exact_mod_cast hcard p

/-- Constructs a full feasible solution to the flexible-length super-frame MILP
(`IsForm3Feasible`) with Big-M bound `M`, simultaneous-beam limit `Nmax`, and objective `nP` from
`nP` Boolean beam patterns `pat` and integer dwell times `w ≤ M` summing beamwise to `D`,
pairwise avoiding edges of `G`, and each illuminating at most `Nmax` beams. -/
theorem isForm3Feasible_of_patterns {nP nB : ℕ}
    (G : SimpleGraph (Fin nB)) (D : Fin nB → ℕ) (M Nmax : ℕ)
    (w : Fin nP → ℕ) (pat : Fin nP → Fin nB → Bool)
    (hw_le : ∀ p, w p ≤ M)
    (hsum : ∀ b, ∑ p : Fin nP, (if pat p b then w p else 0) = D b)
    (hadj : ∀ p b b', G.Adj b b' → ¬ (pat p b = true ∧ pat p b' = true))
    (hcard : ∀ p, (Finset.univ.filter (fun b ↦ pat p b = true)).card ≤ Nmax) :
    ∃ (z : Fin nP → ℝ) (y : Fin nP → Fin nB → ℝ) (T : Fin nP → ℝ) (x : Fin nP → Fin nB → ℝ),
      IsForm3Feasible G (fun b ↦ (D b : ℝ)) (M : ℝ) Nmax z y T x ∧
      flexSFObj z = (nP : ℝ) := by
  obtain ⟨hfeas, hobj⟩ :=
    isForm3Feasible_explicit_of_patterns G D M Nmax w pat hw_le hsum hadj hcard
  exact ⟨_, _, _, _, hfeas, hobj⟩

/-- Constructs a full feasible solution to the flexible-length super-frame MILP
(`IsForm3Feasible`) satisfying symmetry-elimination dwell-time monotonicity (`IsMonotoneDwell T`)
and objective `nP` whenever the integer pattern dwell weights `w` are nondecreasing. -/
theorem isForm3Feasible_monotone_of_patterns {nP nB : ℕ}
    (G : SimpleGraph (Fin nB)) (D : Fin nB → ℕ) (M Nmax : ℕ)
    (w : Fin nP → ℕ) (pat : Fin nP → Fin nB → Bool)
    (hw_le : ∀ p, w p ≤ M)
    (hsum : ∀ b, ∑ p : Fin nP, (if pat p b then w p else 0) = D b)
    (hadj : ∀ p b b', G.Adj b b' → ¬ (pat p b = true ∧ pat p b' = true))
    (hcard : ∀ p, (Finset.univ.filter (fun b ↦ pat p b = true)).card ≤ Nmax)
    (hmono : ∀ i : Fin (nP - 1),
      w ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le nP 1)⟩ ≤
        w ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) :
    ∃ (z : Fin nP → ℝ) (y : Fin nP → Fin nB → ℝ) (T : Fin nP → ℝ) (x : Fin nP → Fin nB → ℝ),
      IsForm3Feasible G (fun b ↦ (D b : ℝ)) (M : ℝ) Nmax z y T x ∧
      flexSFObj z = (nP : ℝ) ∧
      IsMonotoneDwell T := by
  obtain ⟨hfeas, hobj⟩ :=
    isForm3Feasible_explicit_of_patterns G D M Nmax w pat hw_le hsum hadj hcard
  refine ⟨_, _, _, _, hfeas, hobj, ?_⟩
  rw [isMonotoneDwell_iff]; intro i; exact_mod_cast hmono i

/-- Constructs an unbounded-cardinality feasible solution to the flexible-length super-frame MILP
(`IsForm3UnboundedCardFeasible`) over the empty interference graph `⊥` with Big-M bound `M` and
objective `nP` from `nP` Boolean beam patterns `pat` and integer dwell times `w ≤ M` summing
beamwise to `D`. -/
theorem isForm3UnboundedCardFeasible_bot_of_patterns {nP nB : ℕ}
    (D : Fin nB → ℕ) (M : ℕ) (w : Fin nP → ℕ) (pat : Fin nP → Fin nB → Bool)
    (hw_le : ∀ p, w p ≤ M)
    (hsum : ∀ b, ∑ p : Fin nP, (if pat p b then w p else 0) = D b) :
    ∃ (z : Fin nP → ℝ) (y : Fin nP → Fin nB → ℝ) (T : Fin nP → ℝ) (x : Fin nP → Fin nB → ℝ),
      IsForm3UnboundedCardFeasible (⊥ : SimpleGraph (Fin nB))
        (fun b ↦ (D b : ℝ)) (M : ℝ) z y T x ∧
      flexSFObj z = (nP : ℝ) := by
  obtain ⟨z, y, T, x, hfeas, hobj⟩ :=
    isForm3Feasible_of_patterns (⊥ : SimpleGraph (Fin nB)) D M nB w pat hw_le hsum
      (fun _ b b' hadj ↦ False.elim ((SimpleGraph.bot_adj b b').mp hadj))
      (fun _ ↦ (Finset.card_filter_le _ _).trans_eq (by simp))
  exact ⟨z, y, T, x, hfeas.isForm3UnboundedCardFeasible, hobj⟩

end PatternConstructors

/-! ### 2. Test Instance 1 (`INS1`) -/

section Instance1

/-- Integer beam demand vector `[20, 56, 30, 28, 15, 2, 39, 10, 38, 29]` for the `10`-beam
benchmark instance. -/
def ins1Demands (b : Fin 10) : ℕ :=
  match b.1 with
  | 0 => 20 | 1 => 56 | 2 => 30 | 3 => 28 | 4 => 15
  | 5 => 2 | 6 => 39 | 7 => 10 | 8 => 38 | _ => 29

/-- Definitional expansion of `ins1Demands` as a function on `Fin 10`. -/
lemma ins1Demands_def :
    ins1Demands = fun b : Fin 10 ↦
      match b.1 with
      | 0 => 20 | 1 => 56 | 2 => 30 | 3 => 28 | 4 => 15
      | 5 => 2 | 6 => 39 | 7 => 10 | 8 => 38 | _ => 29 := by rfl

/-- Pointwise evaluation of `ins1Demands`. -/
@[simp, grind =] lemma ins1Demands_apply (b : Fin 10) :
    ins1Demands b =
      match b.1 with
      | 0 => 20 | 1 => 56 | 2 => 30 | 3 => 28 | 4 => 15
      | 5 => 2 | 6 => 39 | 7 => 10 | 8 => 38 | _ => 29 := by rfl

/-- Symmetric Boolean adjacency indicator for the `10`-beam adjacent-beam interference graph
(0-indexed). -/
def ins1AdjBool (u v : Fin 10) : Bool :=
  let a := min u.1 v.1
  let b := max u.1 v.1
  (a == 0 && (b == 1 || b == 3 || b == 4)) ||
  (a == 1 && (b == 2 || b == 4 || b == 5)) ||
  (a == 2 && (b == 5 || b == 6)) ||
  (a == 3 && (b == 4 || b == 7)) ||
  (a == 4 && (b == 5 || b == 7 || b == 8)) ||
  (a == 5 && (b == 6 || b == 8 || b == 9)) ||
  (a == 6 && b == 9) || (a == 7 && b == 8) || (a == 8 && b == 9)

/-- Definitional equality for `ins1AdjBool`. -/
lemma ins1AdjBool_def (u v : Fin 10) :
    ins1AdjBool u v =
      (let a := min u.1 v.1
      let b := max u.1 v.1
      (a == 0 && (b == 1 || b == 3 || b == 4)) ||
      (a == 1 && (b == 2 || b == 4 || b == 5)) ||
      (a == 2 && (b == 5 || b == 6)) ||
      (a == 3 && (b == 4 || b == 7)) ||
      (a == 4 && (b == 5 || b == 7 || b == 8)) ||
      (a == 5 && (b == 6 || b == 8 || b == 9)) ||
      (a == 6 && b == 9) || (a == 7 && b == 8) || (a == 8 && b == 9)) := by rfl

/-- Symmetry of the Boolean adjacency indicator `ins1AdjBool`. -/
lemma ins1AdjBool_symm (u v : Fin 10) : ins1AdjBool u v = ins1AdjBool v u := by
  have h : ∀ a b : Fin 10, ins1AdjBool a b = ins1AdjBool b a := by decide
  exact h u v

/-- Irreflexivity of the Boolean adjacency indicator `ins1AdjBool`. -/
@[simp, grind =] lemma ins1AdjBool_self (u : Fin 10) : ins1AdjBool u u = false := by
  have h : ∀ a : Fin 10, ins1AdjBool a a = false := by decide
  exact h u

/-- Adjacent-beam interference graph on `Fin 10` induced by `ins1AdjBool`. -/
def ins1Graph : SimpleGraph (Fin 10) where
  Adj u v := ins1AdjBool u v = true
  symm := ⟨fun u v huv ↦ by rw [ins1AdjBool_symm]; exact huv⟩
  loopless := ⟨fun u hu ↦ by simp at hu⟩

/-- Adjacency characterization for `ins1Graph` in terms of `ins1AdjBool`. -/
@[simp, grind =] lemma ins1Graph_adj (u v : Fin 10) :
    ins1Graph.Adj u v ↔ ins1AdjBool u v = true :=
  Iff.rfl

/-- Decidability of adjacency in `ins1Graph` via `ins1AdjBool`. -/
instance instDecidableRelIns1GraphAdj : DecidableRel ins1Graph.Adj :=
  fun u v ↦ decidable_of_iff (ins1AdjBool u v = true) (ins1Graph_adj u v).symm

/-- Explicit proper 3-coloring `[0, 1, 2, 1, 2, 0, 1, 0, 1, 2]` of `ins1Graph`. -/
def ins1Coloring : ins1Graph.Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk
    (fun b : Fin 10 ↦
      match b.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2
      | 5 => 0 | 6 => 1 | 7 => 0 | 8 => 1 | _ => 2)
    (fun {u v} hadj ↦ by
      have hvalid : ∀ a b : Fin 10, ins1AdjBool a b = true →
          (match a.1 with
            | 0 => (0 : Fin 3) | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2
            | 5 => 0 | 6 => 1 | 7 => 0 | 8 => 1 | _ => 2) ≠
          (match b.1 with
            | 0 => (0 : Fin 3) | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2
            | 5 => 0 | 6 => 1 | 7 => 0 | 8 => 1 | _ => 2) := by decide
      exact hvalid u v ((ins1Graph_adj u v).mp hadj))

/-- Pointwise evaluation of `ins1Coloring`. -/
@[simp, grind =] lemma ins1Coloring_apply (b : Fin 10) :
    ins1Coloring b =
      match b.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2
      | 5 => 0 | 6 => 1 | 7 => 0 | 8 => 1 | _ => 2 := by rfl

/-- The `10`-beam interference graph `ins1Graph` is 3-colorable. -/
theorem ins1Graph_colorable_three : ins1Graph.Colorable 3 := ⟨ins1Coloring⟩

/-- All `10` beam demands in `ins1Demands` are distinct. -/
theorem ins1_distinctDemandCount : distinctDemandCount ins1Demands = 10 := by
  rw [distinctDemandCount_def]; decide

/-- The maximum beam demand of `ins1Demands` equals `56`. -/
theorem ins1_dp2MaxDemand : dp2MaxDemand ins1Demands = 56 := by
  rw [dp2MaxDemand_def]; decide

/-- The greedy power-of-two decomposition uses `6` binary layers on `ins1Demands`. -/
theorem ins1_dp2NumBits : dp2NumBits ins1Demands = 6 := by
  rw [dp2NumBits_def, ins1_dp2MaxDemand]; decide

/-- All `6` binary layers `0, ..., 5` are active in `dp2ActiveBits ins1Demands`. -/
theorem ins1_dp2ActiveBits : dp2ActiveBits ins1Demands = Finset.range 6 := by
  ext j
  rw [mem_dp2ActiveBits_iff, ins1_dp2NumBits, Finset.mem_range]
  refine ⟨fun ⟨hj, _⟩ ↦ hj, fun hj ↦ ⟨hj, ?_⟩⟩
  have htest : ∀ b : Fin 10,
      dp2Pattern ins1Demands j b = if (ins1Demands b).testBit j then 1 else 0 :=
    dp2Pattern_eq_testBit ins1Demands (by rw [ins1_dp2NumBits]; exact hj)
  simp_rw [htest]
  have hbit : ∀ k : Fin 6, ∃ b : Fin 10, (if (ins1Demands b).testBit k.1 then 1 else 0) = 1 := by
    decide
  exact hbit ⟨j, hj⟩

/-- `dp2ActiveBits ins1Demands` has cardinality `6`. -/
theorem ins1_dp2ActiveBits_card : (dp2ActiveBits ins1Demands).card = 6 := by
  rw [ins1_dp2ActiveBits, Finset.card_range]

private def ins1FiveWeights (p : Fin 5) : ℕ :=
  match p.1 with | 0 => 2 | 1 => 3 | 2 => 10 | 3 => 15 | _ => 26

private def ins1FiveMask (p : Fin 5) (b : Fin 10) : Bool :=
  match p.1 with
  | 0 => b.1 == 0 || b.1 == 1 || b.1 == 2 || b.1 == 3 || b.1 == 5 || b.1 == 8
  | 1 => b.1 == 0 || b.1 == 1 || b.1 == 2 || b.1 == 6 || b.1 == 9
  | 2 => b.1 == 1 || b.1 == 2 || b.1 == 6 || b.1 == 7 || b.1 == 8
  | 3 => b.1 == 0 || b.1 == 1 || b.1 == 2 || b.1 == 4
  | _ => b.1 == 1 || b.1 == 3 || b.1 == 6 || b.1 == 8 || b.1 == 9

/-- Explicit `5`-pattern feasible schedule with weights `[2, 3, 10, 15, 26]` for the linearized
fixed-length super-frame BILP (`IsForm2Feasible`) on `ins1Demands` over the empty interference
graph `⊥`. -/
theorem ins1_five_pattern_form2 :
    ∃ (z : Fin 5 → ℕ → ℝ) (y : Fin 5 → ℕ → Fin 10 → ℝ),
      IsForm2Feasible (⊥ : SimpleGraph (Fin 10)) (sharpWeightSet 56)
        (fun b ↦ (ins1Demands b : ℝ)) z y ∧
      fixedSFObj (sharpWeightSet 56) z = 5 :=
  isForm2Feasible_bot_of_patterns ins1Demands 56 ins1FiveWeights ins1FiveMask
    (by decide) (by decide) (by decide)

/-- Explicit `5`-pattern feasible schedule with dwell times `[2, 3, 10, 15, 26]` for the
unbounded-cardinality flexible-length super-frame MILP (`IsForm3UnboundedCardFeasible`) on
`ins1Demands` over the empty interference graph `⊥`. -/
theorem ins1_five_pattern_form3 :
    ∃ (z : Fin 5 → ℝ) (y : Fin 5 → Fin 10 → ℝ) (T : Fin 5 → ℝ) (x : Fin 5 → Fin 10 → ℝ),
      IsForm3UnboundedCardFeasible (⊥ : SimpleGraph (Fin 10))
        (fun b ↦ (ins1Demands b : ℝ)) 56 z y T x ∧
      flexSFObj z = 5 :=
  isForm3UnboundedCardFeasible_bot_of_patterns ins1Demands 56 ins1FiveWeights
    ins1FiveMask (by decide) (by decide)

/-- Explicit `5`-pattern feasible schedule with monotone dwell times `[2, 3, 10, 15, 26]` for the
unbounded-cardinality flexible-length super-frame MILP (`IsForm3UnboundedCardFeasible` and
`IsMonotoneDwell`) on `ins1Demands` over the empty interference graph `⊥`. -/
theorem ins1_five_pattern_form3_monotone :
    ∃ (z : Fin 5 → ℝ) (y : Fin 5 → Fin 10 → ℝ) (T : Fin 5 → ℝ) (x : Fin 5 → Fin 10 → ℝ),
      IsForm3UnboundedCardFeasible (⊥ : SimpleGraph (Fin 10))
        (fun b ↦ (ins1Demands b : ℝ)) 56 z y T x ∧
      flexSFObj z = 5 ∧
      IsMonotoneDwell T := by
  obtain ⟨z, y, T, x, hfeas, hobj, hmono⟩ :=
    isForm3Feasible_monotone_of_patterns (⊥ : SimpleGraph (Fin 10)) ins1Demands 56 10
      ins1FiveWeights ins1FiveMask (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨z, y, T, x, hfeas.isForm3UnboundedCardFeasible, hobj, hmono⟩

private def ins1EightWeights (p : Fin 8) : ℕ :=
  match p.1 with
  | 0 => 2 | 1 => 10 | 2 => 10 | 3 => 13 | 4 => 14 | 5 => 15 | 6 => 15 | _ => 29

private def ins1EightMask (p : Fin 8) (b : Fin 10) : Bool :=
  match p.1 with
  | 0 => b.1 == 5
  | 1 => b.1 == 0 || b.1 == 6 || b.1 == 7
  | 2 => b.1 == 0 || b.1 == 8
  | 3 => b.1 == 1 || b.1 == 3 || b.1 == 8
  | 4 => b.1 == 1 || b.1 == 9
  | 5 => b.1 == 2 || b.1 == 3 || b.1 == 8
  | 6 => b.1 == 2 || b.1 == 4 || b.1 == 9
  | _ => b.1 == 1 || b.1 == 6

/-- Explicit `8`-pattern feasible schedule with weights `[2, 10, 10, 13, 14, 15, 15, 29]` for the
cardinality-constrained linearized fixed-length super-frame BILP (`IsForm2CardFeasible`) on
`ins1Graph` and `ins1Demands` under simultaneous-beam cardinality bound `Nmax = 3`. -/
theorem ins1_eight_pattern_setting3_form2 :
    ∃ (z : Fin 8 → ℕ → ℝ) (y : Fin 8 → ℕ → Fin 10 → ℝ),
      IsForm2CardFeasible ins1Graph (sharpWeightSet 56)
        (fun b ↦ (ins1Demands b : ℝ)) 3 z y ∧
      fixedSFObj (sharpWeightSet 56) z = 8 :=
  isForm2CardFeasible_of_patterns ins1Graph ins1Demands 56 3 ins1EightWeights ins1EightMask
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Explicit `8`-pattern feasible schedule with monotone dwell times
`[2, 10, 10, 13, 14, 15, 15, 29]` for the full flexible-length super-frame MILP
(`IsForm3Feasible` and `IsMonotoneDwell`) on `ins1Graph` and `ins1Demands` under simultaneous-beam
cardinality bound `Nmax = 3`. -/
theorem ins1_eight_pattern_setting3_form3 :
    ∃ (z : Fin 8 → ℝ) (y : Fin 8 → Fin 10 → ℝ) (T : Fin 8 → ℝ) (x : Fin 8 → Fin 10 → ℝ),
      IsForm3Feasible ins1Graph (fun b ↦ (ins1Demands b : ℝ)) 56 3 z y T x ∧
      flexSFObj z = 8 ∧
      IsMonotoneDwell T :=
  isForm3Feasible_monotone_of_patterns ins1Graph ins1Demands 56 3 ins1EightWeights ins1EightMask
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Unconstrained greedy power-of-two feasible schedule for the linearized fixed-length
super-frame BILP (`IsForm2Feasible`) on `ins1Demands` over `⊥`, achieving objective `6`. -/
theorem ins1_dp2_unconstrained_form2 :
    ∃ (z : Fin 6 → ℕ → ℝ) (y : Fin 6 → ℕ → Fin 10 → ℝ),
      IsForm2Feasible (⊥ : SimpleGraph (Fin 10)) (sharpWeightSet 56)
        (fun b ↦ (ins1Demands b : ℝ)) z y ∧
      fixedSFObj (sharpWeightSet 56) z = 6 := by
  have h := dp2_isForm2Feasible_bot_sharp ins1Demands
  rw [ins1_dp2ActiveBits_card, ins1_dp2MaxDemand] at h
  rcases h with ⟨z, y, hfeas, hobj, _⟩
  exact ⟨z, y, hfeas, by norm_num at hobj; exact hobj⟩

/-- Unconstrained greedy power-of-two feasible schedule for the flexible-length super-frame MILP
(`IsForm3UnboundedCardFeasible`) on `ins1Demands` over `⊥`, achieving objective `6`. -/
theorem ins1_dp2_unconstrained_form3 :
    ∃ (z : Fin 6 → ℝ) (y : Fin 6 → Fin 10 → ℝ) (T : Fin 6 → ℝ) (x : Fin 6 → Fin 10 → ℝ),
      IsForm3UnboundedCardFeasible (⊥ : SimpleGraph (Fin 10))
        (fun b ↦ (ins1Demands b : ℝ)) 56 z y T x ∧
      flexSFObj z = 6 := by
  have h := dp2_isForm3UnboundedCardFeasible_bot ins1Demands
  rw [ins1_dp2ActiveBits_card, ins1_dp2MaxDemand] at h
  rcases h with ⟨z, y, T, x, hfeas, hobj, _⟩
  exact ⟨z, y, T, x, hfeas, by norm_num at hobj; exact hobj⟩

/-- Color-and-cardinality splitting of the `6` active binary layers of `ins1Demands` under
`ins1Coloring` and simultaneous-beam limit `Nmax = 3` produces `15` pattern slices. -/
theorem ins1_dp2_setting3_card :
    Fintype.card (Σ (j : {j // j ∈ dp2ActiveBits ins1Demands}) (i : Fin 3),
      Fin (((colorSplit ins1Coloring (dp2LayerSet ins1Demands j.1) i).card + 3 - 1) / 3)) =
      15 := by
  rw [card_dp2SplitPatterns_eq ins1Demands ins1Coloring ins1_dp2ActiveBits]
  decide

/-- Concrete `15`-pattern greedy power-of-two color-and-cardinality split feasible schedule for
the cardinality-constrained linearized fixed-length super-frame BILP (`IsForm2CardFeasible`) on
`ins1Graph` with `Nmax = 3`. -/
theorem ins1_dp2_setting3_form2 :
    ∃ (z : Fin 15 → ℕ → ℝ) (y : Fin 15 → ℕ → Fin 10 → ℝ),
      IsForm2CardFeasible ins1Graph (sharpWeightSet 56)
        (fun b ↦ (ins1Demands b : ℝ)) 3 z y ∧
      fixedSFObj (sharpWeightSet 56) z = 15 := by
  classical
  let P := Σ (j : {j // j ∈ dp2ActiveBits ins1Demands}) (i : Fin 3),
    Fin (((colorSplit ins1Coloring (dp2LayerSet ins1Demands j.1) i).card + 3 - 1) / 3)
  obtain ⟨z, y, hfeas, hobj, _⟩ :=
    dp2_isForm2CardFeasible_of_coloring ins1Demands ins1Coloring (Nmax := 3) (by decide)
  rw [ins1_dp2MaxDemand] at hfeas hobj
  let e : P ≃ Fin 15 := (Fintype.equivFin P).trans (finCongr ins1_dp2_setting3_card)
  obtain ⟨hfeas', hobj'⟩ := isForm2CardFeasible_of_equiv hfeas e
  refine ⟨_, _, hfeas', ?_⟩
  rw [hobj', hobj, ins1_dp2_setting3_card]
  norm_num

/-- Concrete `15`-pattern greedy power-of-two color-and-cardinality split feasible schedule for
the full flexible-length super-frame MILP (`IsForm3Feasible`) on `ins1Graph` with `Nmax = 3`. -/
theorem ins1_dp2_setting3_feasible :
    ∃ (z : Fin 15 → ℝ) (y : Fin 15 → Fin 10 → ℝ) (T : Fin 15 → ℝ) (x : Fin 15 → Fin 10 → ℝ),
      IsForm3Feasible ins1Graph (fun b ↦ (ins1Demands b : ℝ)) 56 3 z y T x ∧
      flexSFObj z = 15 := by
  classical
  let P := Σ (j : {j // j ∈ dp2ActiveBits ins1Demands}) (i : Fin 3),
    Fin (((colorSplit ins1Coloring (dp2LayerSet ins1Demands j.1) i).card + 3 - 1) / 3)
  obtain ⟨z, y, T, x, hfeas, hobj, _⟩ :=
    dp2_isForm3Feasible_of_coloring ins1Demands ins1Coloring (Nmax := 3) (by decide)
  rw [ins1_dp2MaxDemand] at hfeas
  let e : P ≃ Fin 15 := (Fintype.equivFin P).trans (finCongr ins1_dp2_setting3_card)
  obtain ⟨hfeas', hobj'⟩ := isForm3Feasible_of_equiv hfeas e
  refine ⟨_, _, _, _, hfeas', ?_⟩
  rw [hobj', hobj, ins1_dp2_setting3_card]
  norm_num

end Instance1

end Papers.arxiv_2408_09068
