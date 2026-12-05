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

public import Papers.arxiv_2408_09068.Defs
public import Papers.arxiv_2408_09068.Form3Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Structural Bridges and Equivalence Transport for Beam Hopping Formulations

Proportional single-beam schedule feasibility, post-optimization load-scaled weight rescaling,
fixed-to-flexible super-frame model embeddings, and pattern-index equivalence transport for the
satellite beam-hopping time plan optimization models of Gaudry and Mak-Hau (`arXiv:2408.09068v1`,
`ijcai22.tex`), building on `Papers.arxiv_2408_09068.Defs` and
`Papers.arxiv_2408_09068.Form3Defs` under standard Lean axioms.

## Main declarations

- **Trivial proportional single-beam schedules**:
  `Papers.arxiv_2408_09068.trivialFlex_isForm3Feasible_of_embedding`,
  `Papers.arxiv_2408_09068.trivialFlex_isForm3Feasible`.
- **Formulations 1–3 bridges and post-optimization load scaling**:
  `Papers.arxiv_2408_09068.form2_method2_satisfies_form1_demand`,
  `Papers.arxiv_2408_09068.IsForm2Feasible.to_isForm3UnboundedCardFeasible`,
  `Papers.arxiv_2408_09068.IsForm2CardFeasible.to_isForm3Feasible`,
  `Papers.arxiv_2408_09068.IsForm2CardFeasible.to_isForm1Feasible`.
- **Pattern-index equivalence transport**:
  `Papers.arxiv_2408_09068.isForm1Feasible_of_equiv`,
  `Papers.arxiv_2408_09068.isForm2CardFeasible_of_equiv`,
  `Papers.arxiv_2408_09068.isForm3Feasible_of_equiv`.

## Source correspondence

Anchored to `ijcai22.tex` (Sections 2 and 3, lines 174–455):

- `\label{sec2}` (lines 174–181): `trivialFlex_isForm3Feasible_of_embedding`,
  `trivialFlex_isForm3Feasible`.
- `\label{Model1}`, and `\label{Model3}` (lines 320–455):
  `form2_method2_satisfies_form1_demand` (Method 2 post-optimization scaling, lines 376–378),
  `IsForm2Feasible.to_isForm3UnboundedCardFeasible`,
  `IsForm2CardFeasible.to_isForm3Feasible`,
  `IsForm2CardFeasible.to_isForm1Feasible`.
- Pattern-index transport across finite pattern labelings: `isForm1Feasible_of_equiv`,
  `isForm2CardFeasible_of_equiv`, `isForm3Feasible_of_equiv`.

## Formalization Notes

Formalization notes for the formulation bridges in `ijcai22.tex`
(lines 174–455):

- Translating Formulation 2 (`IsForm2Feasible` / `IsForm2CardFeasible`) into Formulation 3
  (`IsForm3UnboundedCardFeasible` / `IsForm3Feasible`) for arbitrary candidate weight sets `H`
  requires Big-`M` nonnegativity `0 ≤ M` together with `∀ h ∈ H, h ≤ M` (automatic whenever `H`
  is nonempty).
- In Method 2 post-optimization load scaling (`IsForm2CardFeasible.to_isForm1Feasible`), an
  active pattern with zero pattern load (`patternLoad H y p = 0`) contributes zero demand and
  drops out of the scaled weight set `sharpWeightSet (Nmax * M)`, giving
  `fixedSFObj (sharpWeightSet (Nmax * M)) z' ≤ fixedSFObj H z` in general and equality whenever
  every active pattern illuminates at least one beam.
-/

public section

namespace Papers.arxiv_2408_09068

/-! ### 1. Proportional single-beam flexible-length schedule -/

section TrivialSchedule

/-- Given an injective assignment `e : B ↪ P` of beams to patterns, the proportional single-beam
schedule `trivialFlexDwell Rhat TH` is feasible for the flexible-length super-frame MILP
(`IsForm3Feasible`) with active-pattern count equal to `Fintype.card B`. -/
theorem trivialFlex_isForm3Feasible_of_embedding {P B : Type*} [Fintype P] [Fintype B]
    (G : SimpleGraph B) (e : B ↪ P) {Rhat : B → ℝ} {TH M : ℝ} {Nmax : ℕ}
    (hR : ∀ b, 0 ≤ Rhat b) (hTH : 0 ≤ TH) (hsum : 0 < ∑ b : B, Rhat b)
    (hNmax : 1 ≤ Nmax) (hM : ∀ b, trivialFlexDwell Rhat TH b ≤ M) :
    ∃ (z : P → ℝ) (y : P → B → ℝ) (T : P → ℝ) (x : P → B → ℝ),
      IsForm3Feasible G (trivialFlexDwell Rhat TH) M Nmax z y T x ∧
        flexSFObj z = (Fintype.card B : ℝ) := by
  classical
  have hneB : Nonempty B := by
    by_contra hempty
    have : IsEmpty B := not_nonempty_iff.mp hempty
    simp at hsum
  obtain ⟨b₀⟩ := hneB
  have hD_nonneg : ∀ b, 0 ≤ trivialFlexDwell Rhat TH b := fun b ↦
    trivialFlexDwell_nonneg (hR b) hTH hsum.le
  have hM0 : 0 ≤ M := (hD_nonneg b₀).trans (hM b₀)
  let z : P → ℝ := fun p ↦ if ∃ b, e b = p then 1 else 0
  let y : P → B → ℝ := fun p b ↦ if e b = p then 1 else 0
  let T : P → ℝ := fun p ↦ ∑ b : B, if e b = p then trivialFlexDwell Rhat TH b else 0
  let x : P → B → ℝ := fun p b ↦ if e b = p then trivialFlexDwell Rhat TH b else 0
  have hT_eq : ∀ b, T (e b) = trivialFlexDwell Rhat TH b := fun b ↦ by
    dsimp [T]
    rw [Finset.sum_eq_single b (fun b' _ hb' ↦ by simp [e.injective.ne hb'])
      (fun hb ↦ absurd (Finset.mem_univ b) hb)]
    simp
  have hT_le_M : ∀ p, T p ≤ M := fun p ↦ by
    by_cases hp : ∃ b, e b = p
    · obtain ⟨b, rfl⟩ := hp; exact (hT_eq b).symm ▸ hM b
    · have hT0 : T p = 0 := Finset.sum_eq_zero fun b _ ↦ by
        simp [show e b ≠ p from fun h ↦ hp ⟨b, h⟩]
      exact hT0.symm ▸ hM0
  refine ⟨z, y, T, x, ?_, ?_⟩
  · rw [isForm3Feasible_iff, isForm3UnboundedCardFeasible_iff, isForm3Core_iff]
    refine ⟨⟨fun p ↦ Optimization.isBinary_ite _, fun p b ↦ Optimization.isBinary_ite _,
      fun p ↦ Finset.sum_nonneg fun b _ ↦ by split_ifs <;> [exact hD_nonneg b; exact le_rfl],
      fun p b ↦ by dsimp [x]; split_ifs <;> [exact hD_nonneg b; exact le_rfl],
      ⟨fun p b ↦ ?_, fun p b ↦ ?_, fun b ↦ ?_, fun p b ↦ ?_, fun p b ↦ ?_,
        fun p b b' hadj ↦ ?_⟩⟩, fun p ↦ ?_⟩
    · dsimp [y, z]; split_ifs with h1 h2
      · exact le_rfl
      · exact absurd ⟨b, h1⟩ h2
      · exact zero_le_one
      · exact le_rfl
    · dsimp [x, y]; split_ifs <;> [rw [mul_one]; rw [mul_zero]]
    · dsimp [x]; simp [eq_comm]
    · dsimp [x, y]; split_ifs with h1
      · subst h1; rw [hT_eq b, trivialFlexDwell_apply]; linarith
      · have hT0 : 0 ≤ T p := Finset.sum_nonneg fun b' _ ↦ by
          split_ifs <;> [exact hD_nonneg b'; exact le_rfl]
        linarith
    · dsimp [x, y]; split_ifs with h1
      · subst h1; rw [hT_eq b, trivialFlexDwell_apply]; linarith
      · linarith [hT_le_M p]
    · dsimp [y]; have hne : e b ≠ e b' := e.injective.ne (G.ne_of_adj hadj)
      split_ifs with h1 h2
      · exact absurd (h1.trans h2.symm) hne
      all_goals norm_num
    · have hsum_le : ∑ b : B, y p b ≤ 1 := by
        by_cases hp : ∃ b, e b = p
        · obtain ⟨b, rfl⟩ := hp; dsimp [y]
          rw [Finset.sum_eq_single b (fun b' _ hb' ↦ by simp [e.injective.ne hb'])
            (fun hb ↦ absurd (Finset.mem_univ b) hb)]
          simp
        · dsimp [y]
          have hz : ∑ b : B, (if e b = p then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun b _ ↦ by simp [show e b ≠ p from fun h ↦ hp ⟨b, h⟩]
          exact hz.symm ▸ zero_le_one
      exact hsum_le.trans (by exact_mod_cast hNmax)
  · rw [flexSFObj_def]
    have hcongr : (∑ p : P, z p) =
        ∑ p : P, (if p ∈ Finset.univ.image e then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun p _ ↦ by dsimp [z]; simp [Finset.mem_image]
    rw [hcongr, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_image_of_injective _ e.injective, Finset.card_univ]

/-- Whenever `Fintype.card B ≤ Fintype.card P`, the proportional single-beam schedule
`trivialFlexDwell Rhat TH` is feasible for the flexible-length super-frame MILP
(`IsForm3Feasible`) with active-pattern count equal to `Fintype.card B`. -/
theorem trivialFlex_isForm3Feasible {P B : Type*} [Fintype P] [Fintype B]
    (G : SimpleGraph B) (hcard : Fintype.card B ≤ Fintype.card P)
    {Rhat : B → ℝ} {TH M : ℝ} {Nmax : ℕ}
    (hR : ∀ b, 0 ≤ Rhat b) (hTH : 0 ≤ TH) (hsum : 0 < ∑ b : B, Rhat b)
    (hNmax : 1 ≤ Nmax) (hM : ∀ b, trivialFlexDwell Rhat TH b ≤ M) :
    ∃ (z : P → ℝ) (y : P → B → ℝ) (T : P → ℝ) (x : P → B → ℝ),
      IsForm3Feasible G (trivialFlexDwell Rhat TH) M Nmax z y T x ∧
        flexSFObj z = (Fintype.card B : ℝ) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact trivialFlex_isForm3Feasible_of_embedding G e hR hTH hsum hNmax hM

end TrivialSchedule

/-! ### 2. Bridges between fixed- and flexible-length formulations -/

section FormulationBridges

/-- Load-scaled weight rescaling: multiplying each pattern `p`'s weight `h` by the pattern load
`patternLoad H y p` in a feasible solution to the linearized fixed-length super-frame BILP
satisfies the power-normalized nonlinear demand constraint of the fixed-length super-frame
nonlinear BILP. -/
theorem form2_method2_satisfies_form1_demand {P B : Type*} [Fintype P] [Fintype B]
    {G : SimpleGraph B} {H : Finset ℕ} {D : B → ℝ} {z : P → ℕ → ℝ} {y : P → ℕ → B → ℝ}
    (h : IsForm2Feasible G H D z y) :
    ∀ b, ∑ p : P,
      (∑ h' ∈ H, (h' : ℝ) * patternLoad H y p * y p h' b) /
        (∑ b'' : B, ∑ h' ∈ H, y p h' b'') = D b := by
  rw [isForm2Feasible_iff] at h
  rcases h with ⟨_, hybin, _, hdem⟩
  intro b
  rw [← hdem b]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sum_beam_eq_patternLoad]
  by_cases hload : patternLoad H y p = 0
  · rw [hload, div_zero]; symm
    refine Finset.sum_eq_zero fun h' hh' ↦ ?_
    have hy0 : y p h' b = 0 :=
      eq_zero_of_patternLoad_eq_zero (fun h'' b' hh'' ↦ (hybin p h'' b' hh'').nonneg)
        hload hh' b
    rw [hy0, mul_zero]
  · have hnum :
        ∑ h' ∈ H, (h' : ℝ) * patternLoad H y p * y p h' b =
          patternLoad H y p * ∑ h' ∈ H, (h' : ℝ) * y p h' b := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun h' _ ↦ by rw [mul_assoc, mul_left_comm]
    rw [hnum, mul_div_cancel_left₀ _ hload]

private lemma form2_pattern_dichotomy {P B : Type*} [Fintype P]
    {G : SimpleGraph B} {H : Finset ℕ} {D : B → ℝ} {z : P → ℕ → ℝ} {y : P → ℕ → B → ℝ}
    (h : IsForm2Feasible G H D z y) (p : P) :
    (∀ h' ∈ H, z p h' = 0) ∨
      ∃ h₀ ∈ H, z p h₀ = 1 ∧ ∀ h' ∈ H, h' ≠ h₀ → z p h' = 0 := by
  classical
  rw [isForm2Feasible_iff, isForm1Core_iff] at h
  rcases h with ⟨hzbin, _, ⟨_, hsum_le, _⟩, _⟩
  let S : Finset ℕ := H.filter (fun h' ↦ z p h' = 1)
  have hsum_card : ∑ h' ∈ H, z p h' = (S.card : ℝ) := by
    have hcongr : ∑ h' ∈ H, z p h' = ∑ h' ∈ H, (if h' ∈ S then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun h' hh' ↦ ?_
      by_cases h1 : z p h' = 1
      · simp [S, hh', h1]
      · simp [S, (hzbin p h' hh').eq_zero_of_ne_one h1]
    rw [hcongr, Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard_le : S.card ≤ 1 := by
    have hle : (S.card : ℝ) ≤ 1 := hsum_card ▸ hsum_le p
    exact_mod_cast hle
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_le with h0 | h1
  · left; intro h' hh'
    have hnot : h' ∉ S := by rw [Finset.card_eq_zero.mp h0]; exact Finset.notMem_empty h'
    exact (hzbin p h' hh').eq_zero_of_ne_one fun hz1 ↦ hnot (Finset.mem_filter.mpr ⟨hh', hz1⟩)
  · right; obtain ⟨h₀, hS⟩ := Finset.card_eq_one.mp h1
    have hh₀S : h₀ ∈ S := hS ▸ Finset.mem_singleton_self h₀
    refine ⟨h₀, (Finset.mem_filter.mp hh₀S).1, (Finset.mem_filter.mp hh₀S).2,
      fun h' hh' hne ↦ ?_⟩
    have hnot : h' ∉ S := by rw [hS]; exact Finset.mem_singleton.not.mpr hne
    exact (hzbin p h' hh').eq_zero_of_ne_one fun hz1 ↦ hnot (Finset.mem_filter.mpr ⟨hh', hz1⟩)

private lemma form2_to_form3UnboundedCard_explicit {P B : Type*} [Fintype P]
    {G : SimpleGraph B} {H : Finset ℕ} {D : B → ℝ} {M : ℝ}
    {z : P → ℕ → ℝ} {y : P → ℕ → B → ℝ} (h : IsForm2Feasible G H D z y)
    (hM0 : 0 ≤ M) (hM : ∀ h' ∈ H, (h' : ℝ) ≤ M) :
    IsForm3UnboundedCardFeasible G D M
      (fun p ↦ ∑ h' ∈ H, z p h') (fun p b ↦ ∑ h' ∈ H, y p h' b)
      (fun p ↦ ∑ h' ∈ H, (h' : ℝ) * z p h') (fun p b ↦ ∑ h' ∈ H, (h' : ℝ) * y p h' b) := by
  have h2 := h
  rw [isForm2Feasible_iff, isForm1Core_iff] at h2
  rcases h2 with ⟨hzbin, hybin, ⟨hyz, _, hadj_le⟩, hdem⟩
  have hy_zero_of_z : ∀ p h' b, h' ∈ H → z p h' = 0 → y p h' b = 0 := fun p h' b hh' hz0 ↦
    le_antisymm (hz0 ▸ hyz p h' b hh') (hybin p h' b hh').nonneg
  have hsum_reduce : ∀ p, (∀ h' ∈ H, z p h' = 0) →
      (∑ h' ∈ H, z p h' = 0) ∧ (∀ b, ∑ h' ∈ H, y p h' b = 0) ∧
        (∑ h' ∈ H, (h' : ℝ) * z p h' = 0) ∧ (∀ b, ∑ h' ∈ H, (h' : ℝ) * y p h' b = 0) :=
    fun p hz0 ↦
      ⟨Finset.sum_eq_zero fun h' hh' ↦ hz0 h' hh',
       fun b ↦ Finset.sum_eq_zero fun h' hh' ↦ hy_zero_of_z p h' b hh' (hz0 h' hh'),
       Finset.sum_eq_zero fun h' hh' ↦ by rw [hz0 h' hh', mul_zero],
       fun b ↦ Finset.sum_eq_zero fun h' hh' ↦ by
         rw [hy_zero_of_z p h' b hh' (hz0 h' hh'), mul_zero]⟩
  have hsum_single : ∀ p h₀, h₀ ∈ H → z p h₀ = 1 → (∀ h' ∈ H, h' ≠ h₀ → z p h' = 0) →
      (∑ h' ∈ H, z p h' = 1) ∧ (∀ b, ∑ h' ∈ H, y p h' b = y p h₀ b) ∧
        (∑ h' ∈ H, (h' : ℝ) * z p h' = (h₀ : ℝ)) ∧
        (∀ b, ∑ h' ∈ H, (h' : ℝ) * y p h' b = (h₀ : ℝ) * y p h₀ b) :=
    fun p h₀ hh₀ hz1 hother ↦
      ⟨by rw [Finset.sum_eq_single h₀ (fun h' hh' hne ↦ hother h' hh' hne)
          (fun hnot ↦ absurd hh₀ hnot), hz1],
       fun b ↦ Finset.sum_eq_single h₀
         (fun h' hh' hne ↦ hy_zero_of_z p h' b hh' (hother h' hh' hne))
         (fun hnot ↦ absurd hh₀ hnot),
       by rw [Finset.sum_eq_single h₀
          (fun h' hh' hne ↦ by rw [hother h' hh' hne, mul_zero])
          (fun hnot ↦ absurd hh₀ hnot), hz1, mul_one],
       fun b ↦ Finset.sum_eq_single h₀
         (fun h' hh' hne ↦ by rw [hy_zero_of_z p h' b hh' (hother h' hh' hne), mul_zero])
         (fun hnot ↦ absurd hh₀ hnot)⟩
  rw [isForm3UnboundedCardFeasible_iff, isForm3Core_iff]
  refine ⟨fun p ↦ ?_, fun p b ↦ ?_, fun p ↦ ?_, fun p b ↦ ?_,
    ⟨fun p b ↦ ?_, fun p b ↦ ?_, fun b ↦ ?_, fun p b ↦ ?_, fun p b ↦ ?_,
      fun p b b' hadj ↦ ?_⟩⟩
  · rcases form2_pattern_dichotomy h p with hz0 | ⟨h₀, hh₀, hz1, hother⟩
    · rw [(hsum_reduce p hz0).1]; exact Optimization.isBinary_zero
    · rw [(hsum_single p h₀ hh₀ hz1 hother).1]; exact Optimization.isBinary_one
  · rcases form2_pattern_dichotomy h p with hz0 | ⟨h₀, hh₀, hz1, hother⟩
    · rw [(hsum_reduce p hz0).2.1 b]; exact Optimization.isBinary_zero
    · rw [(hsum_single p h₀ hh₀ hz1 hother).2.1 b]; exact hybin p h₀ b hh₀
  · exact Finset.sum_nonneg fun h' hh' ↦
      mul_nonneg (Nat.cast_nonneg h') (hzbin p h' hh').nonneg
  · exact Finset.sum_nonneg fun h' hh' ↦
      mul_nonneg (Nat.cast_nonneg h') (hybin p h' b hh').nonneg
  · exact Finset.sum_le_sum fun h' hh' ↦ hyz p h' b hh'
  · rcases form2_pattern_dichotomy h p with hz0 | ⟨h₀, hh₀, hz1, hother⟩
    · rw [(hsum_reduce p hz0).2.2.2 b, (hsum_reduce p hz0).2.1 b, mul_zero]
    · obtain ⟨_, hy_eq, _, hx_eq⟩ := hsum_single p h₀ hh₀ hz1 hother
      rw [hx_eq b, hy_eq b]
      rcases hybin p h₀ b hh₀ with hy0 | hy1
      · rw [hy0, mul_zero, mul_zero]
      · rw [hy1, mul_one, mul_one, ← hdem b]
        have hinner : (h₀ : ℝ) ≤ ∑ h' ∈ H, (h' : ℝ) * y p h' b := by
          have hterm : (h₀ : ℝ) * y p h₀ b = (h₀ : ℝ) := by rw [hy1, mul_one]
          rw [← hterm]
          exact Finset.single_le_sum (fun h' hh' ↦ mul_nonneg (Nat.cast_nonneg h')
            (hybin p h' b hh').nonneg) hh₀
        exact hinner.trans (Finset.single_le_sum
          (fun p' _ ↦ Finset.sum_nonneg fun h' hh' ↦
            mul_nonneg (Nat.cast_nonneg h') (hybin p' h' b hh').nonneg) (Finset.mem_univ p))
  · exact hdem b
  · rcases form2_pattern_dichotomy h p with hz0 | ⟨h₀, hh₀, hz1, hother⟩
    · obtain ⟨_, hy_eq, hT_eq, hx_eq⟩ := hsum_reduce p hz0
      rw [hx_eq b, hy_eq b, hT_eq]; linarith
    · obtain ⟨_, hy_eq, hT_eq, hx_eq⟩ := hsum_single p h₀ hh₀ hz1 hother
      rw [hx_eq b, hy_eq b, hT_eq]
      rcases hybin p h₀ b hh₀ with hy0 | hy1
      · rw [hy0]; linarith [Nat.cast_nonneg (α := ℝ) h₀]
      · rw [hy1]; linarith
  · rcases form2_pattern_dichotomy h p with hz0 | ⟨h₀, hh₀, hz1, hother⟩
    · obtain ⟨_, hy_eq, hT_eq, hx_eq⟩ := hsum_reduce p hz0
      rw [hx_eq b, hy_eq b, hT_eq]; linarith
    · obtain ⟨_, hy_eq, hT_eq, hx_eq⟩ := hsum_single p h₀ hh₀ hz1 hother
      rw [hx_eq b, hy_eq b, hT_eq]
      rcases hybin p h₀ b hh₀ with hy0 | hy1
      · rw [hy0]; linarith [hM h₀ hh₀]
      · rw [hy1]; linarith
  · rcases form2_pattern_dichotomy h p with hz0 | ⟨h₀, hh₀, hz1, hother⟩
    · rw [(hsum_reduce p hz0).2.1 b, (hsum_reduce p hz0).2.1 b']; linarith
    · rw [(hsum_single p h₀ hh₀ hz1 hother).2.1 b,
        (hsum_single p h₀ hh₀ hz1 hother).2.1 b']
      exact hadj_le p h₀ b b' hh₀ hadj

/-- Every feasible solution to the linearized fixed-length super-frame BILP lifts to an
unbounded-cardinality flexible-length super-frame MILP solution with identical active-pattern
count `flexSFObj z' = fixedSFObj H z`, provided `0 ≤ M` and every candidate weight in `H` is at
most `M`. -/
theorem IsForm2Feasible.to_isForm3UnboundedCardFeasible {P B : Type*} [Fintype P]
    {G : SimpleGraph B} {H : Finset ℕ} {D : B → ℝ} {M : ℝ}
    {z : P → ℕ → ℝ} {y : P → ℕ → B → ℝ} (h : IsForm2Feasible G H D z y)
    (hM0 : 0 ≤ M) (hM : ∀ h' ∈ H, (h' : ℝ) ≤ M) :
    ∃ (z' : P → ℝ) (y' : P → B → ℝ) (T' : P → ℝ) (x' : P → B → ℝ),
      IsForm3UnboundedCardFeasible G D M z' y' T' x' ∧
        flexSFObj z' = fixedSFObj H z :=
  ⟨fun p ↦ ∑ h' ∈ H, z p h', fun p b ↦ ∑ h' ∈ H, y p h' b,
   fun p ↦ ∑ h' ∈ H, (h' : ℝ) * z p h', fun p b ↦ ∑ h' ∈ H, (h' : ℝ) * y p h' b,
   form2_to_form3UnboundedCard_explicit h hM0 hM, by rw [flexSFObj_def, fixedSFObj_def]⟩

/-- Every cardinality-constrained feasible solution to the linearized fixed-length super-frame
BILP (`IsForm2CardFeasible`) lifts to a full flexible-length super-frame MILP solution
(`IsForm3Feasible`) with the same cardinality bound `Nmax` and identical objective
`flexSFObj z' = fixedSFObj H z`. -/
theorem IsForm2CardFeasible.to_isForm3Feasible {P B : Type*} [Fintype P] [Fintype B]
    {G : SimpleGraph B} {H : Finset ℕ} {D : B → ℝ} {M : ℝ} {Nmax : ℕ}
    {z : P → ℕ → ℝ} {y : P → ℕ → B → ℝ} (h : IsForm2CardFeasible G H D Nmax z y)
    (hM0 : 0 ≤ M) (hM : ∀ h' ∈ H, (h' : ℝ) ≤ M) :
    ∃ (z' : P → ℝ) (y' : P → B → ℝ) (T' : P → ℝ) (x' : P → B → ℝ),
      IsForm3Feasible G D M Nmax z' y' T' x' ∧
        flexSFObj z' = fixedSFObj H z := by
  refine ⟨fun p ↦ ∑ h' ∈ H, z p h', fun p b ↦ ∑ h' ∈ H, y p h' b,
    fun p ↦ ∑ h' ∈ H, (h' : ℝ) * z p h', fun p b ↦ ∑ h' ∈ H, (h' : ℝ) * y p h' b, ?_,
    by rw [flexSFObj_def, fixedSFObj_def]⟩
  rw [isForm3Feasible_iff]
  refine ⟨form2_to_form3UnboundedCard_explicit h.isForm2Feasible hM0 hM, fun p ↦ ?_⟩
  exact ((isForm2CardFeasible_iff G H D Nmax z y).mp h).2 p

/-- Every cardinality-constrained feasible solution to the linearized fixed-length super-frame
BILP (`IsForm2CardFeasible`) over a weight set `H` with `∀ h ∈ H, 1 ≤ h ∧ h ≤ M` lifts via
load-scaled weight rescaling to a full fixed-length super-frame nonlinear BILP solution
(`IsForm1Feasible`) over `sharpWeightSet (Nmax * M)` with
`fixedSFObj (sharpWeightSet (Nmax * M)) z' ≤ fixedSFObj H z` (with equality whenever every
active pattern illuminates at least one beam). -/
theorem IsForm2CardFeasible.to_isForm1Feasible {P B : Type*} [Fintype P] [Fintype B]
    {G : SimpleGraph B} {H : Finset ℕ} {D : B → ℝ} {M Nmax : ℕ}
    {z : P → ℕ → ℝ} {y : P → ℕ → B → ℝ} (h : IsForm2CardFeasible G H D Nmax z y)
    (hH_pos : ∀ h' ∈ H, 1 ≤ h') (hH_le : ∀ h' ∈ H, h' ≤ M) :
    ∃ (z' : P → ℕ → ℝ) (y' : P → ℕ → B → ℝ),
      IsForm1Feasible G (sharpWeightSet (Nmax * M)) D Nmax z' y' ∧
        fixedSFObj (sharpWeightSet (Nmax * M)) z' ≤ fixedSFObj H z ∧
        ((∀ p h', h' ∈ H → z p h' = 1 → 0 < patternLoad H y p) →
          fixedSFObj (sharpWeightSet (Nmax * M)) z' = fixedSFObj H z) := by
  classical
  have h2 := h.isForm2Feasible
  rw [isForm2Feasible_iff, isForm1Core_iff] at h2
  rcases h2 with ⟨hzbin, hybin, ⟨hyz, _, hadj_le⟩, hdem⟩
  let H' : Finset ℕ := sharpWeightSet (Nmax * M)
  let activeW : P → ℕ := fun p ↦ ∑ h' ∈ H, if z p h' = 1 then h' else 0
  let loadNat : P → ℕ := fun p ↦ ∑ b : B, ∑ h' ∈ H, if y p h' b = 1 then 1 else 0
  let scaledW : P → ℕ := fun p ↦ activeW p * loadNat p
  let z' : P → ℕ → ℝ := fun p h' ↦ if h' = scaledW p then 1 else 0
  let y' : P → ℕ → B → ℝ :=
    fun p h' b ↦ if h' = scaledW p ∧ y p (activeW p) b = 1 then 1 else 0
  have hload_real : ∀ p, (loadNat p : ℝ) = patternLoad H y p := fun p ↦ by
    rw [patternLoad_apply, Finset.sum_comm]
    dsimp [loadNat]
    push_cast
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun h' hh' ↦ ?_
    rcases hybin p h' b hh' with hy0 | hy1 <;> [rw [hy0]; rw [hy1]] <;> simp
  have hload_le : ∀ p, loadNat p ≤ Nmax := fun p ↦ by
    have hle : (loadNat p : ℝ) ≤ (Nmax : ℝ) := by rw [hload_real p]; exact h.patternLoad_le p
    exact_mod_cast hle
  have hy_zero_of_z : ∀ p h' b, h' ∈ H → z p h' = 0 → y p h' b = 0 := fun p h' b hh' hz0 ↦
    le_antisymm (hz0 ▸ hyz p h' b hh') (hybin p h' b hh').nonneg
  have hactive_zero : ∀ p, (∀ h' ∈ H, z p h' = 0) →
      activeW p = 0 ∧ ∑ h' ∈ H, z p h' = 0 ∧ ∀ b, ∑ h' ∈ H, (h' : ℝ) * y p h' b = 0 := by
    intro p hz0
    refine ⟨Finset.sum_eq_zero fun h' hh' ↦ by simp [hz0 h' hh'],
      Finset.sum_eq_zero fun h' hh' ↦ hz0 h' hh', fun b ↦ Finset.sum_eq_zero fun h' hh' ↦ ?_⟩
    rw [hy_zero_of_z p h' b hh' (hz0 h' hh'), mul_zero]
  have hactive_single : ∀ p h₀, h₀ ∈ H → z p h₀ = 1 → (∀ h' ∈ H, h' ≠ h₀ → z p h' = 0) →
      activeW p = h₀ ∧ ∑ h' ∈ H, z p h' = 1 ∧
        ∀ b, ∑ h' ∈ H, (h' : ℝ) * y p h' b = (h₀ : ℝ) * y p h₀ b := by
    intro p h₀ hh₀ hz1 hother
    refine ⟨?_, ?_, fun b ↦ ?_⟩
    · dsimp [activeW]
      rw [Finset.sum_eq_single h₀ (fun h' hh' hne ↦ by simp [hother h' hh' hne])
        (fun hnot ↦ absurd hh₀ hnot)]
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd hz1 hnot
    · rw [Finset.sum_eq_single h₀ (fun h' hh' hne ↦ hother h' hh' hne)
        (fun hnot ↦ absurd hh₀ hnot), hz1]
    · rw [Finset.sum_eq_single h₀ (fun h' hh' hne ↦ by
        rw [hy_zero_of_z p h' b hh' (hother h' hh' hne), mul_zero])
        (fun hnot ↦ absurd hh₀ hnot)]
  have hscaled_mem : ∀ p, 0 < scaledW p →
      scaledW p ∈ H' ∧ activeW p ∈ H ∧ z p (activeW p) = 1 ∧ 0 < loadNat p := by
    intro p hs
    have ha_pos : 0 < activeW p := Nat.pos_of_mul_pos_right hs
    have hl_pos : 0 < loadNat p := Nat.pos_of_mul_pos_left hs
    rcases form2_pattern_dichotomy h.isForm2Feasible p with hz0 | ⟨h₀, hh₀, hz1, hother⟩
    · exact absurd (hactive_zero p hz0).1 ha_pos.ne'
    · obtain ⟨ha_eq, _, _⟩ := hactive_single p h₀ hh₀ hz1 hother
      have hmem : scaledW p ∈ H' := (mem_sharpWeightSet_iff (Nmax * M) (scaledW p)).mpr
        ⟨hs, by
          rw [← Nat.mul_comm M Nmax]
          exact Nat.mul_le_mul (ha_eq ▸ hH_le h₀ hh₀) (hload_le p)⟩
      exact ⟨hmem, ha_eq ▸ hh₀, ha_eq ▸ hz1, hl_pos⟩
  have hz'_sum0 : ∀ p, scaledW p = 0 → ∑ h' ∈ H', z' p h' = 0 := fun p hs0 ↦
    Finset.sum_eq_zero fun h' hh' ↦ by
      have hh1 := ((mem_sharpWeightSet_iff (Nmax * M) h').mp hh').1
      dsimp [z']; exact ite_eq_right_iff.mpr (by omega)
  have hy'_beam_eq : ∀ p, 0 < scaledW p → ∀ b,
      ∑ h' ∈ H', y' p h' b = ∑ h' ∈ H, (if y p h' b = 1 then (1 : ℝ) else 0) := by
    intro p hs b
    obtain ⟨hmem, _⟩ := hscaled_mem p hs
    rw [Finset.sum_eq_single (scaledW p) (fun h' _ hne ↦ by dsimp [y']; simp [hne])
      (fun hnot ↦ absurd hmem hnot)]
    rcases form2_pattern_dichotomy h.isForm2Feasible p with hz0 | ⟨h₀, hh₀, hz1, hother⟩
    · exact absurd (hactive_zero p hz0).1 (Nat.pos_of_mul_pos_right hs).ne'
    · obtain ⟨ha_eq, _, _⟩ := hactive_single p h₀ hh₀ hz1 hother
      rw [Finset.sum_eq_single h₀ (fun h'' hh'' hne ↦ by
        simp [hy_zero_of_z p h'' b hh'' (hother h'' hh'' hne)])
        (fun hnot ↦ absurd hh₀ hnot), ← ha_eq]
      simp [y']
  refine ⟨z', y', ?_, ?_, ?_⟩
  · rw [isForm1Feasible_iff, isForm1Core_iff]
    refine ⟨fun p h' _ ↦ Optimization.isBinary_ite _,
      fun p h' b _ ↦ Optimization.isBinary_ite _,
      ⟨fun p h' b _ ↦ ?_, fun p ↦ ?_, fun p h' b b' hh' hadj ↦ ?_⟩, fun b ↦ ?_, fun p ↦ ?_⟩
    · dsimp [z', y']; split_ifs with h1 h2 h2 <;> [exact le_rfl; exact absurd h1.1 h2;
        exact zero_le_one; exact le_rfl]
    · by_cases hs : 0 < scaledW p
      · obtain ⟨hmem, _⟩ := hscaled_mem p hs; dsimp [z']
        rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hnot ↦ absurd hmem hnot]
      · rw [hz'_sum0 p (Nat.eq_zero_of_not_pos hs)]; exact zero_le_one
    · have hh1 := ((mem_sharpWeightSet_iff (Nmax * M) h').mp hh').1
      by_cases hs : 0 < scaledW p
      · obtain ⟨_, haH, _, _⟩ := hscaled_mem p hs; dsimp [y']; split_ifs with hb hb'
        · exfalso; have hbad := hadj_le p (activeW p) b b' haH hadj
          rw [hb.2, hb'.2] at hbad; norm_num at hbad
        all_goals norm_num
      · have hs0 : scaledW p = 0 := Nat.eq_zero_of_not_pos hs
        dsimp [y']; split_ifs with h1 h2 <;> [omega; omega; omega; norm_num]
    · rw [form1DemandLHS_apply, ← hdem b]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hs : 0 < scaledW p
      · obtain ⟨hmem, _, _, hl_pos⟩ := hscaled_mem p hs
        have hnum : ∑ h' ∈ H', (h' : ℝ) * y' p h' b =
            (scaledW p : ℝ) * (if y p (activeW p) b = 1 then 1 else 0) := by
          rw [Finset.sum_eq_single (scaledW p)]
          · simp [y']
          · intro h' _ hne; dsimp [y']; simp [hne]
          · intro hnot; exact absurd hmem hnot
        have hden : ∑ b'' : B, ∑ h' ∈ H', y' p h' b'' = (loadNat p : ℝ) := by
          dsimp [loadNat]; push_cast
          exact Finset.sum_congr rfl fun b'' _ ↦ hy'_beam_eq p hs b''
        have hl_ne : (loadNat p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl_pos.ne'
        rw [hnum, hden]
        rcases form2_pattern_dichotomy h.isForm2Feasible p with
          hz0 | ⟨h₀, hh₀, hz1, hother⟩
        · exact absurd (hactive_zero p hz0).1 (Nat.pos_of_mul_pos_right hs).ne'
        · obtain ⟨ha_eq, _, hsum_y⟩ := hactive_single p h₀ hh₀ hz1 hother
          rw [hsum_y b]; dsimp [scaledW]
          rw [ha_eq, Nat.cast_mul, mul_assoc, mul_comm (loadNat p : ℝ) _, ← mul_assoc,
            mul_div_cancel_right₀ _ hl_ne]
          rcases hybin p h₀ b hh₀ with hy0 | hy1 <;> [rw [hy0]; rw [hy1]] <;> simp
      · have hs0 : scaledW p = 0 := Nat.eq_zero_of_not_pos hs
        have hnum0 : ∑ h' ∈ H', (h' : ℝ) * y' p h' b = 0 := Finset.sum_eq_zero fun h' hh' ↦ by
          have hh1 := ((mem_sharpWeightSet_iff (Nmax * M) h').mp hh').1
          dsimp [y']; rw [ite_eq_right_iff.mpr (fun hpair ↦ by omega), mul_zero]
        rw [hnum0, zero_div]; symm
        rcases form2_pattern_dichotomy h.isForm2Feasible p with
          hz0 | ⟨h₀, hh₀, hz1, hother⟩
        · exact (hactive_zero p hz0).2.2 b
        · obtain ⟨ha_eq, _, hsum_y⟩ := hactive_single p h₀ hh₀ hz1 hother
          have h₀_pos : 0 < h₀ := hH_pos h₀ hh₀
          have hl0 : loadNat p = 0 := by
            have : h₀ * loadNat p = 0 := by simpa [scaledW, ha_eq] using hs0
            exact (Nat.mul_eq_zero.mp this).resolve_left h₀_pos.ne'
          have hload0 : patternLoad H y p = 0 := by
            rw [← hload_real p, hl0, Nat.cast_zero]
          have hy0 : y p h₀ b = 0 := eq_zero_of_patternLoad_eq_zero
            (fun h'' b' hh'' ↦ (hybin p h'' b' hh'').nonneg) hload0 hh₀ b
          rw [hsum_y b, hy0, mul_zero]
    · by_cases hs : 0 < scaledW p
      · have hsum_le : ∑ b : B, ∑ h' ∈ H', y' p h' b ≤ (loadNat p : ℝ) := by
          dsimp [loadNat]; push_cast
          exact Finset.sum_le_sum fun b _ ↦ (hy'_beam_eq p hs b).le
        exact hsum_le.trans (by exact_mod_cast hload_le p)
      · have hs0 : scaledW p = 0 := Nat.eq_zero_of_not_pos hs
        have hsum0 : ∑ b : B, ∑ h' ∈ H', y' p h' b = 0 := Finset.sum_eq_zero fun b _ ↦
          Finset.sum_eq_zero fun h' hh' ↦ by
            have hh1 := ((mem_sharpWeightSet_iff (Nmax * M) h').mp hh').1
            dsimp [y']; exact ite_eq_right_iff.mpr (fun hpair ↦ by omega)
        rw [hsum0]; exact Nat.cast_nonneg Nmax
  · rw [fixedSFObj_def, fixedSFObj_def]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    by_cases hs : 0 < scaledW p
    · obtain ⟨hmem, _⟩ := hscaled_mem p hs
      rcases form2_pattern_dichotomy h.isForm2Feasible p with
        hz0 | ⟨h₀, hh₀, hz1', hother⟩
      · exact absurd (hactive_zero p hz0).1 (Nat.pos_of_mul_pos_right hs).ne'
      · obtain ⟨_, hz_sum, _⟩ := hactive_single p h₀ hh₀ hz1' hother
        dsimp [z']
        rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hnot ↦ absurd hmem hnot, hz_sum]
    · rw [hz'_sum0 p (Nat.eq_zero_of_not_pos hs)]
      exact Finset.sum_nonneg fun h' hh' ↦ (hzbin p h' hh').nonneg
  · intro hpos
    rw [fixedSFObj_def, fixedSFObj_def]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases form2_pattern_dichotomy h.isForm2Feasible p with hz0 | ⟨h₀, hh₀, hz1, hother⟩
    · obtain ⟨ha_eq, hz_sum, _⟩ := hactive_zero p hz0
      rw [hz'_sum0 p (by simp [scaledW, ha_eq]), hz_sum]
    · obtain ⟨ha_eq, hz_sum, _⟩ := hactive_single p h₀ hh₀ hz1 hother
      have hl_pos : 0 < loadNat p := by
        have hreal : (0 : ℝ) < (loadNat p : ℝ) := (hload_real p).symm ▸ hpos p h₀ hh₀ hz1
        exact_mod_cast hreal
      have hs_pos : 0 < scaledW p := by
        dsimp [scaledW]; rw [ha_eq]; exact Nat.mul_pos (hH_pos h₀ hh₀) hl_pos
      obtain ⟨hmem, _⟩ := hscaled_mem p hs_pos
      dsimp [z']
      rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hnot ↦ absurd hmem hnot, hz_sum]

end FormulationBridges

/-! ### 3. Pattern-index equivalence transport -/

section PatternEquivTransport

/-- Transporting a feasible solution to the fixed-length super-frame nonlinear BILP across a
pattern-index equivalence `e : P ≃ Q` preserves `IsForm1Feasible` and the active-pattern
objective `fixedSFObj`. -/
theorem isForm1Feasible_of_equiv {P Q B : Type*} [Fintype P] [Fintype Q] [Fintype B]
    {G : SimpleGraph B} {H : Finset ℕ} {D : B → ℝ} {Nmax : ℕ}
    {z : P → ℕ → ℝ} {y : P → ℕ → B → ℝ}
    (h : IsForm1Feasible G H D Nmax z y) (e : P ≃ Q) :
    IsForm1Feasible G H D Nmax (fun q ↦ z (e.symm q)) (fun q h' b ↦ y (e.symm q) h' b) ∧
      fixedSFObj H (fun q ↦ z (e.symm q)) = fixedSFObj H z := by
  rw [isForm1Feasible_iff, isForm1Core_iff] at h ⊢
  rcases h with ⟨hz, hy, ⟨hyz, hz1, hadj⟩, hdem, hcb⟩
  refine ⟨⟨fun q ↦ hz (e.symm q), fun q ↦ hy (e.symm q),
    ⟨fun q ↦ hyz (e.symm q), fun q ↦ hz1 (e.symm q),
      fun q ↦ hadj (e.symm q)⟩, fun b ↦ ?_, fun q ↦ hcb (e.symm q)⟩, ?_⟩
  · simp_rw [form1DemandLHS_apply] at hdem ⊢
    rw [Equiv.sum_comp e.symm (fun p ↦
      (∑ h' ∈ H, (h' : ℝ) * y p h' b) / (∑ b'' : B, ∑ h' ∈ H, y p h' b''))]
    exact hdem b
  · rw [fixedSFObj_def, fixedSFObj_def]
    exact Equiv.sum_comp e.symm (fun p ↦ ∑ h' ∈ H, z p h')

/-- Transporting a cardinality-constrained feasible solution to the linearized fixed-length
super-frame BILP across a pattern-index equivalence `e : P ≃ Q` preserves
`IsForm2CardFeasible` and the active-pattern objective `fixedSFObj`. -/
theorem isForm2CardFeasible_of_equiv {P Q B : Type*} [Fintype P] [Fintype Q] [Fintype B]
    {G : SimpleGraph B} {H : Finset ℕ} {D : B → ℝ} {Nmax : ℕ}
    {z : P → ℕ → ℝ} {y : P → ℕ → B → ℝ}
    (h : IsForm2CardFeasible G H D Nmax z y) (e : P ≃ Q) :
    IsForm2CardFeasible G H D Nmax (fun q ↦ z (e.symm q)) (fun q h' b ↦ y (e.symm q) h' b) ∧
      fixedSFObj H (fun q ↦ z (e.symm q)) = fixedSFObj H z := by
  rw [isForm2CardFeasible_iff, isForm2Feasible_iff, isForm1Core_iff] at h ⊢
  rcases h with ⟨⟨hz, hy, ⟨hyz, hz1, hadj⟩, hsum⟩, hcard⟩
  refine ⟨⟨⟨fun q ↦ hz (e.symm q), fun q ↦ hy (e.symm q),
    ⟨fun q h' b hh ↦ hyz (e.symm q) h' b hh, fun q ↦ hz1 (e.symm q),
      fun q h' b b' hh hb ↦ hadj (e.symm q) h' b b' hh hb⟩, fun b ↦ ?_⟩,
    fun q ↦ hcard (e.symm q)⟩, ?_⟩
  · rw [Equiv.sum_comp e.symm (fun p ↦ ∑ h' ∈ H, (h' : ℝ) * y p h' b)]; exact hsum b
  · rw [fixedSFObj_def, fixedSFObj_def]; exact Equiv.sum_comp e.symm (fun p ↦ ∑ h' ∈ H, z p h')

/-- Transporting a full feasible solution to the flexible-length super-frame MILP across a
pattern-index equivalence `e : P ≃ Q` preserves `IsForm3Feasible` and the active-pattern
objective `flexSFObj`. -/
theorem isForm3Feasible_of_equiv {P Q B : Type*} [Fintype P] [Fintype Q] [Fintype B]
    {G : SimpleGraph B} {D : B → ℝ} {M : ℝ} {Nmax : ℕ}
    {z : P → ℝ} {y : P → B → ℝ} {T : P → ℝ} {x : P → B → ℝ}
    (h : IsForm3Feasible G D M Nmax z y T x) (e : P ≃ Q) :
    IsForm3Feasible G D M Nmax (fun q ↦ z (e.symm q)) (fun q b ↦ y (e.symm q) b)
      (fun q ↦ T (e.symm q)) (fun q b ↦ x (e.symm q) b) ∧
      flexSFObj (fun q ↦ z (e.symm q)) = flexSFObj z := by
  rw [isForm3Feasible_iff, isForm3UnboundedCardFeasible_iff, isForm3Core_iff] at h ⊢
  rcases h with ⟨⟨hz, hy, hT, hx, ⟨hyz, hxy, hsum, hxT1, hxT2, hadj⟩⟩, hcard⟩
  refine ⟨⟨⟨fun q ↦ hz (e.symm q), fun q b ↦ hy (e.symm q) b, fun q ↦ hT (e.symm q),
    fun q b ↦ hx (e.symm q) b, ⟨fun q b ↦ hyz (e.symm q) b, fun q b ↦ hxy (e.symm q) b,
    fun b ↦ ?_, fun q b ↦ hxT1 (e.symm q) b, fun q b ↦ hxT2 (e.symm q) b,
    fun q b b' hb ↦ hadj (e.symm q) b b' hb⟩⟩, fun q ↦ hcard (e.symm q)⟩, ?_⟩
  · rw [Equiv.sum_comp e.symm (fun p ↦ x p b)]; exact hsum b
  · rw [flexSFObj_def, flexSFObj_def]; exact Equiv.sum_comp e.symm z

end PatternEquivTransport

end Papers.arxiv_2408_09068
