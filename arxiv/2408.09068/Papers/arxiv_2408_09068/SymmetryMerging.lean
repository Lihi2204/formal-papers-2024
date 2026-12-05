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

public import Papers.arxiv_2408_09068.Form3Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith

/-!
# Symmetry Elimination and Pattern Merging for Beam Hopping

Permutation invariance, monotone dwell-time symmetry elimination, duplicate-pattern merging,
and active-pattern distinctness at optimality for the flexible-length super-frame MILP of
Gaudry and Mak-Hau (`arXiv:2408.09068v1`, `ijcai22.tex`), building on
`Papers.arxiv_2408_09068.Form3Defs` under standard Lean axioms.

## Main declarations

- **Symmetry elimination**: `Papers.arxiv_2408_09068.flexSFObj_comp_perm`,
  `Papers.arxiv_2408_09068.IsForm3UnboundedCardFeasible.comp_perm`,
  `Papers.arxiv_2408_09068.IsForm3Feasible.comp_perm`,
  `Papers.arxiv_2408_09068.IsForm3UnboundedCardFeasible.exists_perm_isMonotoneDwell`,
  `Papers.arxiv_2408_09068.IsForm3Feasible.exists_perm_isMonotoneDwell`.
- **Pattern merging and distinctness at optimality**:
  `Papers.arxiv_2408_09068.IsForm3UnboundedCardFeasible.mergePatterns`,
  `Papers.arxiv_2408_09068.IsForm3UnboundedCardFeasible.mergePatterns_eq_add`,
  `Papers.arxiv_2408_09068.IsForm3Feasible.mergePatterns`,
  `Papers.arxiv_2408_09068.IsForm3Feasible.mergePatterns_eq_add`,
  `Papers.arxiv_2408_09068.IsForm3UnboundedCardFeasible.pairwise_ne_pattern_of_isMin`,
  `Papers.arxiv_2408_09068.IsForm3Feasible.pairwise_ne_pattern_of_isMin`.

## Source correspondence

Anchored to `ijcai22.tex`:
- `\label{M2:symmetryElimination}` (lines 501–505): `flexSFObj_comp_perm`, `comp_perm`, and
  `exists_perm_isMonotoneDwell`.
- Pattern merging and active-pattern distinctness remarks (lines 498 and 545): `mergePatterns`,
  `mergePatterns_eq_add`, and `pairwise_ne_pattern_of_isMin`.

## Formalization Notes

In lines 498 and 545 of `ijcai22.tex`, combining active patterns
`p₁ ≠ p₂` with `∀ b, y p₁ b = y p₂ b` using dwell time `T p₁ + T p₂` requires `T p₁ + T p₂ ≤ M`,
which follows from `∀ b, D b ≤ M` whenever `∃ b, y p₁ b = 1`; if `∀ b, y p₁ b = 0`, setting the
merged dwell time to `0` preserves Big-M feasibility.
-/

public section

namespace Papers.arxiv_2408_09068

/-! ### 1. Symmetry elimination -/

section SymmetryElimination

/-- Permuting patterns preserves the flexible-length super-frame MILP objective
`flexSFObj`. -/
theorem flexSFObj_comp_perm {P : Type*} [Fintype P] (z : P → ℝ) (σ : Equiv.Perm P) :
    flexSFObj (z ∘ σ) = flexSFObj z := by
  rw [flexSFObj_def, flexSFObj_def]
  exact Equiv.sum_comp σ z

/-- Permuting patterns preserves unbounded-cardinality flexible-length super-frame MILP
feasibility. -/
theorem IsForm3UnboundedCardFeasible.comp_perm {P B : Type*} [Fintype P]
    {G : SimpleGraph B} {D : B → ℝ} {M : ℝ}
    {z : P → ℝ} {y : P → B → ℝ} {T : P → ℝ} {x : P → B → ℝ}
    (h : IsForm3UnboundedCardFeasible G D M z y T x) (σ : Equiv.Perm P) :
    IsForm3UnboundedCardFeasible G D M (z ∘ σ) (y ∘ σ) (T ∘ σ) (x ∘ σ) := by
  rw [isForm3UnboundedCardFeasible_iff, isForm3Core_iff] at h ⊢
  rcases h with ⟨hz, hy, hT, hx, ⟨hyz, hxy, hdem, hdt1, hdt2, hadj⟩⟩
  refine ⟨fun p ↦ hz (σ p), fun p b ↦ hy (σ p) b, fun p ↦ hT (σ p), fun p b ↦ hx (σ p) b,
    ⟨fun p b ↦ hyz (σ p) b, fun p b ↦ hxy (σ p) b, fun b ↦ ?_,
     fun p b ↦ hdt1 (σ p) b, fun p b ↦ hdt2 (σ p) b,
     fun p b b' hbb' ↦ hadj (σ p) b b' hbb'⟩⟩
  calc
    ∑ p : P, (x ∘ σ) p b = ∑ p : P, x p b := Equiv.sum_comp σ (fun p ↦ x p b)
    _ = D b := hdem b

/-- Permuting patterns preserves full cardinality-constrained flexible-length super-frame MILP
feasibility. -/
theorem IsForm3Feasible.comp_perm {P B : Type*} [Fintype P] [Fintype B]
    {G : SimpleGraph B} {D : B → ℝ} {M : ℝ} {Nmax : ℕ}
    {z : P → ℝ} {y : P → B → ℝ} {T : P → ℝ} {x : P → B → ℝ}
    (h : IsForm3Feasible G D M Nmax z y T x) (σ : Equiv.Perm P) :
    IsForm3Feasible G D M Nmax (z ∘ σ) (y ∘ σ) (T ∘ σ) (x ∘ σ) := by
  rw [isForm3Feasible_iff] at h ⊢
  exact ⟨h.1.comp_perm σ, fun p ↦ h.2 (σ p)⟩

/-- Symmetry elimination for the unbounded-cardinality flexible-length super-frame MILP: any
feasible solution over `Fin m` admits a pattern permutation preserving feasibility and `flexSFObj`
while ordering dwell times nondecreasingly (`IsMonotoneDwell (T ∘ σ)`). -/
theorem IsForm3UnboundedCardFeasible.exists_perm_isMonotoneDwell {m : ℕ} {B : Type*}
    {G : SimpleGraph B} {D : B → ℝ} {M : ℝ}
    {z : Fin m → ℝ} {y : Fin m → B → ℝ} {T : Fin m → ℝ} {x : Fin m → B → ℝ}
    (h : IsForm3UnboundedCardFeasible G D M z y T x) :
    ∃ σ : Equiv.Perm (Fin m),
      IsForm3UnboundedCardFeasible G D M (z ∘ σ) (y ∘ σ) (T ∘ σ) (x ∘ σ) ∧
        flexSFObj (z ∘ σ) = flexSFObj z ∧ IsMonotoneDwell (T ∘ σ) :=
  ⟨Tuple.sort T, h.comp_perm _, flexSFObj_comp_perm z _,
    (isMonotoneDwell_iff_monotone (T ∘ Tuple.sort T)).mpr (Tuple.monotone_sort T)⟩

/-- Symmetry elimination for the full cardinality-constrained flexible-length super-frame MILP:
any feasible solution over `Fin m` admits a pattern permutation preserving feasibility and
`flexSFObj` while achieving `IsMonotoneDwell (T ∘ σ)`. -/
theorem IsForm3Feasible.exists_perm_isMonotoneDwell {m : ℕ} {B : Type*} [Fintype B]
    {G : SimpleGraph B} {D : B → ℝ} {M : ℝ} {Nmax : ℕ}
    {z : Fin m → ℝ} {y : Fin m → B → ℝ} {T : Fin m → ℝ} {x : Fin m → B → ℝ}
    (h : IsForm3Feasible G D M Nmax z y T x) :
    ∃ σ : Equiv.Perm (Fin m),
      IsForm3Feasible G D M Nmax (z ∘ σ) (y ∘ σ) (T ∘ σ) (x ∘ σ) ∧
        flexSFObj (z ∘ σ) = flexSFObj z ∧ IsMonotoneDwell (T ∘ σ) :=
  ⟨Tuple.sort T, h.comp_perm _, flexSFObj_comp_perm z _,
    (isMonotoneDwell_iff_monotone (T ∘ Tuple.sort T)).mpr (Tuple.monotone_sort T)⟩

end SymmetryElimination

/-! ### 2. Pattern merging and distinctness at optimality -/

section PatternMerging

private lemma sum_mergePatterns_eq {P : Type*} [Fintype P] [DecidableEq P]
    {p₁ p₂ : P} (hp : p₁ ≠ p₂) (f : P → ℝ) :
    ∑ p : P, (if p = p₂ then 0 else if p = p₁ then f p₁ + f p₂ else f p) = ∑ p : P, f p := by
  have h1 : ∀ p : P, (if p = p₂ then (0 : ℝ) else if p = p₁ then f p₁ + f p₂ else f p) =
      f p + (if p = p₁ then f p₂ else 0) - (if p = p₂ then f p₂ else 0) := fun p ↦ by
    by_cases hp2 : p = p₂
    · subst hp2; simp [hp.symm]
    · by_cases hp1 : p = p₁
      · subst hp1; simp [hp2]
      · simp [hp1, hp2]
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp

private lemma mergePatterns_unbounded_core {P B : Type*} [Fintype P] [DecidableEq P]
    {G : SimpleGraph B} {D : B → ℝ} {M : ℝ}
    {z : P → ℝ} {y : P → B → ℝ} {T : P → ℝ} {x : P → B → ℝ}
    (h : IsForm3UnboundedCardFeasible G D M z y T x)
    {p₁ p₂ : P} (hp : p₁ ≠ p₂) (hz₁ : z p₁ = 1) (hz₂ : z p₂ = 1)
    (hy : ∀ b, y p₁ b = y p₂ b) (hD : ∀ b, D b ≤ M)
    [Decidable (∃ b, y p₁ b = 1)] :
    IsForm3UnboundedCardFeasible G D M
        (fun p ↦ if p = p₂ then 0 else if p = p₁ then 1 else z p)
        (fun p b ↦ if p = p₂ then 0 else y p b)
        (fun p ↦ if p = p₂ then 0 else
          if p = p₁ then (if ∃ b, y p₁ b = 1 then T p₁ + T p₂ else 0) else T p)
        (fun p b ↦ if p = p₂ then 0 else if p = p₁ then x p₁ b + x p₂ b else x p b) ∧
      flexSFObj (fun p ↦ if p = p₂ then 0 else if p = p₁ then 1 else z p) =
        flexSFObj z - 1 := by
  have h0 := h
  rw [isForm3UnboundedCardFeasible_iff, isForm3Core_iff] at h ⊢
  rcases h with ⟨hzbin, hybin, hTnonneg, hxnonneg, ⟨hyz, hxy, hdem, hdt1, hdt2, hadj⟩⟩
  have hpair_le_D : ∀ b, x p₁ b + x p₂ b ≤ D b := fun b ↦ by
    rw [← hdem b]
    have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {p₁, p₂})
      fun p _ _ ↦ hxnonneg p b
    rwa [Finset.sum_pair hp] at hsum2
  have hD_nonneg : ∀ b, 0 ≤ D b := h0.isForm3LPFeasible.demand_nonneg
  have hx0 : ∀ {b}, y p₁ b = 0 → x p₁ b = 0 ∧ x p₂ b = 0 := fun {b} hy0 ↦
    ⟨h0.eq_zero_of_eq_zero hy0, h0.eq_zero_of_eq_zero ((hy b).symm.trans hy0)⟩
  have hx1 : ∀ {b}, y p₁ b = 1 → x p₁ b = T p₁ ∧ x p₂ b = T p₂ := fun {b} hy1 ↦
    ⟨h0.eq_dwell_of_eq_one hy1, h0.eq_dwell_of_eq_one ((hy b).symm.trans hy1)⟩
  have hTsum_le_M : (∃ b, y p₁ b = 1) → T p₁ + T p₂ ≤ M := fun ⟨b₀, hb₀⟩ ↦ by
    obtain ⟨h1, h2⟩ := hx1 hb₀
    linarith [hpair_le_D b₀, hD b₀]
  refine ⟨⟨fun p ↦ ?_, fun p b ↦ ?_, fun p ↦ ?_, fun p b ↦ ?_,
    ⟨fun p b ↦ ?_, fun p b ↦ ?_, fun b ↦ ?_, fun p b ↦ ?_, fun p b ↦ ?_,
      fun p b b' hbb' ↦ ?_⟩⟩, ?_⟩
  · split_ifs <;> [exact Optimization.isBinary_zero;
      exact Optimization.isBinary_one; exact hzbin p]
  · split_ifs <;> [exact Optimization.isBinary_zero; exact hybin p b]
  · split_ifs <;> [exact le_rfl; exact add_nonneg (hTnonneg p₁) (hTnonneg p₂);
      exact le_rfl; exact hTnonneg p]
  · split_ifs <;> [exact le_rfl; exact add_nonneg (hxnonneg p₁ b) (hxnonneg p₂ b);
      exact hxnonneg p b]
  · split_ifs <;> [exact le_rfl; exact (hybin p b).le_one; exact hyz p b]
  · split_ifs with hp2 hp1
    · simp
    · rw [hp1]
      rcases hybin p₁ b with hy0 | hy1
      · rw [(hx0 hy0).1, (hx0 hy0).2, hy0, mul_zero, add_zero]
      · rw [hy1, mul_one]; exact hpair_le_D b
    · exact hxy p b
  · rw [sum_mergePatterns_eq hp (fun p ↦ x p b)]; exact hdem b
  · have hM0 : 0 ≤ M := (hD_nonneg b).trans (hD b)
    split_ifs with hp2 hp1 hex
    · linarith
    · rw [hp1]
      rcases hybin p₁ b with hy0 | hy1
      · rw [(hx0 hy0).1, (hx0 hy0).2, hy0]; linarith [hTnonneg p₁, hTnonneg p₂]
      · rw [(hx1 hy1).1, (hx1 hy1).2, hy1]; linarith
    · rw [hp1]
      rcases hybin p₁ b with hy0 | hy1
      · rw [(hx0 hy0).1, (hx0 hy0).2, hy0]; linarith
      · exact absurd ⟨b, hy1⟩ hex
    · exact hdt1 p b
  · have hM0 : 0 ≤ M := (hD_nonneg b).trans (hD b)
    split_ifs with hp2 hp1 hex
    · linarith
    · rw [hp1]
      rcases hybin p₁ b with hy0 | hy1
      · rw [(hx0 hy0).1, (hx0 hy0).2, hy0]; linarith [hTsum_le_M hex]
      · rw [(hx1 hy1).1, (hx1 hy1).2, hy1]; linarith
    · rw [hp1]
      rcases hybin p₁ b with hy0 | hy1
      · rw [(hx0 hy0).1, (hx0 hy0).2, hy0]; linarith
      · exact absurd ⟨b, hy1⟩ hex
    · exact hdt2 p b
  · split_ifs <;> [norm_num; exact hadj p b b' hbb']
  · rw [flexSFObj_def, flexSFObj_def]
    have hcongr : ∀ p : P, (if p = p₂ then 0 else if p = p₁ then 1 else z p) =
        z p - (if p = p₂ then 1 else 0) := fun p ↦ by
      split_ifs with hp2 hp1 <;> [simp [hp2, hz₂]; simp [hp1, hz₁]; simp]
    simp_rw [hcongr, Finset.sum_sub_distrib]
    simp

private lemma mergePatterns_card_le {P B : Type*} [DecidableEq P] [Fintype B]
    {y : P → B → ℝ} {Nmax : ℕ} (h : ∀ p, ∑ b : B, y p b ≤ (Nmax : ℝ)) (p₂ p : P) :
    ∑ b : B, (if p = p₂ then 0 else y p b) ≤ (Nmax : ℝ) := by
  split_ifs <;> [simp [Nat.cast_nonneg Nmax]; exact h p]

/-- Pattern merging for the unbounded-cardinality flexible-length super-frame MILP: two distinct
active patterns `p₁ ≠ p₂` (`z p₁ = 1`, `z p₂ = 1`) illuminating the exact same set of beams
(`∀ b, y p₁ b = y p₂ b`) can be merged into `p₁` while zeroing `p₂`, preserving feasibility and
reducing `flexSFObj` by `1`. -/
theorem IsForm3UnboundedCardFeasible.mergePatterns {P B : Type*} [Fintype P]
    {G : SimpleGraph B} {D : B → ℝ} {M : ℝ}
    {z : P → ℝ} {y : P → B → ℝ} {T : P → ℝ} {x : P → B → ℝ}
    (h : IsForm3UnboundedCardFeasible G D M z y T x)
    {p₁ p₂ : P} (hp : p₁ ≠ p₂) (hz₁ : z p₁ = 1) (hz₂ : z p₂ = 1)
    (hy : ∀ b, y p₁ b = y p₂ b) (hD : ∀ b, D b ≤ M) :
    ∃ (z' : P → ℝ) (y' : P → B → ℝ) (T' : P → ℝ) (x' : P → B → ℝ),
      IsForm3UnboundedCardFeasible G D M z' y' T' x' ∧
        flexSFObj z' = flexSFObj z - 1 := by
  classical
  exact ⟨_, _, _, _, mergePatterns_unbounded_core h hp hz₁ hz₂ hy hD⟩

/-- Explicit-witness pattern merging for the unbounded-cardinality flexible-length super-frame
MILP when `p₁` illuminates at least one beam (`∃ b, y p₁ b = 1`): merging `p₁ ≠ p₂` updates `T'`
at `p₁` to `T p₁ + T p₂`, deactivates `p₂`, and preserves all other patterns. -/
theorem IsForm3UnboundedCardFeasible.mergePatterns_eq_add {P B : Type*} [Fintype P]
    {G : SimpleGraph B} {D : B → ℝ} {M : ℝ}
    {z : P → ℝ} {y : P → B → ℝ} {T : P → ℝ} {x : P → B → ℝ}
    (h : IsForm3UnboundedCardFeasible G D M z y T x)
    {p₁ p₂ : P} (hp : p₁ ≠ p₂) (hz₁ : z p₁ = 1) (hz₂ : z p₂ = 1)
    (hy : ∀ b, y p₁ b = y p₂ b) (hD : ∀ b, D b ≤ M) (hb : ∃ b, y p₁ b = 1) :
    ∃ (z' : P → ℝ) (y' : P → B → ℝ) (T' : P → ℝ) (x' : P → B → ℝ),
      IsForm3UnboundedCardFeasible G D M z' y' T' x' ∧
        flexSFObj z' = flexSFObj z - 1 ∧ z' p₁ = 1 ∧ z' p₂ = 0 ∧
        (∀ b, y' p₁ b = y p₁ b) ∧ (∀ b, y' p₂ b = 0) ∧
        T' p₁ = T p₁ + T p₂ ∧ T' p₂ = 0 ∧
        (∀ p, p ≠ p₁ → p ≠ p₂ → z' p = z p ∧ y' p = y p ∧ T' p = T p ∧ x' p = x p) := by
  classical
  obtain ⟨hcore, hobj⟩ := mergePatterns_unbounded_core h hp hz₁ hz₂ hy hD
  refine ⟨_, _, _, _, hcore, hobj, by simp [hp], by simp, fun b ↦ by simp [hp],
    fun b ↦ by simp, by simp [hp, hb], by simp, fun p hp1 hp2 ↦ ?_⟩
  exact ⟨by simp [hp1, hp2], funext fun b ↦ by simp [hp2],
    by simp [hp1, hp2], funext fun b ↦ by simp [hp1, hp2]⟩

/-- Pattern merging for the full cardinality-constrained flexible-length super-frame MILP:
merging two identical active patterns `p₁ ≠ p₂` preserves the cardinality bound `Nmax` and
reduces `flexSFObj` by `1`. -/
theorem IsForm3Feasible.mergePatterns {P B : Type*} [Fintype P] [Fintype B]
    {G : SimpleGraph B} {D : B → ℝ} {M : ℝ} {Nmax : ℕ}
    {z : P → ℝ} {y : P → B → ℝ} {T : P → ℝ} {x : P → B → ℝ}
    (h : IsForm3Feasible G D M Nmax z y T x)
    {p₁ p₂ : P} (hp : p₁ ≠ p₂) (hz₁ : z p₁ = 1) (hz₂ : z p₂ = 1)
    (hy : ∀ b, y p₁ b = y p₂ b) (hD : ∀ b, D b ≤ M) :
    ∃ (z' : P → ℝ) (y' : P → B → ℝ) (T' : P → ℝ) (x' : P → B → ℝ),
      IsForm3Feasible G D M Nmax z' y' T' x' ∧
        flexSFObj z' = flexSFObj z - 1 := by
  classical
  rw [isForm3Feasible_iff] at h
  obtain ⟨hcore, hobj⟩ := mergePatterns_unbounded_core h.1 hp hz₁ hz₂ hy hD
  exact ⟨_, _, _, _, (isForm3Feasible_iff _ _ _ _ _ _ _ _).mpr
    ⟨hcore, mergePatterns_card_le h.2 p₂⟩, hobj⟩

/-- Explicit-witness pattern merging for the full cardinality-constrained flexible-length
super-frame MILP when `p₁` illuminates at least one beam (`∃ b, y p₁ b = 1`): merging `p₁ ≠ p₂`
updates `T'` at `p₁` to `T p₁ + T p₂`, deactivates `p₂`, and preserves all other patterns. -/
theorem IsForm3Feasible.mergePatterns_eq_add {P B : Type*} [Fintype P] [Fintype B]
    {G : SimpleGraph B} {D : B → ℝ} {M : ℝ} {Nmax : ℕ}
    {z : P → ℝ} {y : P → B → ℝ} {T : P → ℝ} {x : P → B → ℝ}
    (h : IsForm3Feasible G D M Nmax z y T x)
    {p₁ p₂ : P} (hp : p₁ ≠ p₂) (hz₁ : z p₁ = 1) (hz₂ : z p₂ = 1)
    (hy : ∀ b, y p₁ b = y p₂ b) (hD : ∀ b, D b ≤ M) (hb : ∃ b, y p₁ b = 1) :
    ∃ (z' : P → ℝ) (y' : P → B → ℝ) (T' : P → ℝ) (x' : P → B → ℝ),
      IsForm3Feasible G D M Nmax z' y' T' x' ∧
        flexSFObj z' = flexSFObj z - 1 ∧ z' p₁ = 1 ∧ z' p₂ = 0 ∧
        (∀ b, y' p₁ b = y p₁ b) ∧ (∀ b, y' p₂ b = 0) ∧
        T' p₁ = T p₁ + T p₂ ∧ T' p₂ = 0 ∧
        (∀ p, p ≠ p₁ → p ≠ p₂ → z' p = z p ∧ y' p = y p ∧ T' p = T p ∧ x' p = x p) := by
  classical
  rw [isForm3Feasible_iff] at h
  obtain ⟨hcore, hobj⟩ := mergePatterns_unbounded_core h.1 hp hz₁ hz₂ hy hD
  refine ⟨_, _, _, _, (isForm3Feasible_iff _ _ _ _ _ _ _ _).mpr
    ⟨hcore, mergePatterns_card_le h.2 p₂⟩, hobj, by simp [hp], by simp,
    fun b ↦ by simp [hp], fun b ↦ by simp, by simp [hp, hb], by simp, fun p hp1 hp2 ↦ ?_⟩
  exact ⟨by simp [hp1, hp2], funext fun b ↦ by simp [hp2],
    by simp [hp1, hp2], funext fun b ↦ by simp [hp1, hp2]⟩

/-- Distinctness of active patterns at optimality for the unbounded-cardinality flexible-length
super-frame MILP: in any feasible solution minimizing `flexSFObj z`, any two distinct active
patterns (`z p₁ = 1`, `z p₂ = 1`) differ on at least one beam. -/
theorem IsForm3UnboundedCardFeasible.pairwise_ne_pattern_of_isMin {P B : Type*} [Fintype P]
    {G : SimpleGraph B} {D : B → ℝ} {M : ℝ}
    {z : P → ℝ} {y : P → B → ℝ} {T : P → ℝ} {x : P → B → ℝ}
    (h : IsForm3UnboundedCardFeasible G D M z y T x)
    (hmin : ∀ (z' : P → ℝ) (y' : P → B → ℝ) (T' : P → ℝ) (x' : P → B → ℝ),
      IsForm3UnboundedCardFeasible G D M z' y' T' x' → flexSFObj z ≤ flexSFObj z')
    (hD : ∀ b, D b ≤ M) {p₁ p₂ : P} (hp : p₁ ≠ p₂) (hz₁ : z p₁ = 1) (hz₂ : z p₂ = 1) :
    ∃ b, y p₁ b ≠ y p₂ b := by
  by_contra hcon
  push Not at hcon
  obtain ⟨z', y', T', x', hfeas, hobj⟩ := h.mergePatterns hp hz₁ hz₂ hcon hD
  have hle := hmin z' y' T' x' hfeas
  linarith

/-- Distinctness of active patterns at optimality for the full cardinality-constrained
flexible-length super-frame MILP: in any feasible solution minimizing `flexSFObj z`, any two
distinct active patterns (`z p₁ = 1`, `z p₂ = 1`) differ on at least one beam. -/
theorem IsForm3Feasible.pairwise_ne_pattern_of_isMin {P B : Type*} [Fintype P] [Fintype B]
    {G : SimpleGraph B} {D : B → ℝ} {M : ℝ} {Nmax : ℕ}
    {z : P → ℝ} {y : P → B → ℝ} {T : P → ℝ} {x : P → B → ℝ}
    (h : IsForm3Feasible G D M Nmax z y T x)
    (hmin : ∀ (z' : P → ℝ) (y' : P → B → ℝ) (T' : P → ℝ) (x' : P → B → ℝ),
      IsForm3Feasible G D M Nmax z' y' T' x' → flexSFObj z ≤ flexSFObj z')
    (hD : ∀ b, D b ≤ M) {p₁ p₂ : P} (hp : p₁ ≠ p₂) (hz₁ : z p₁ = 1) (hz₂ : z p₂ = 1) :
    ∃ b, y p₁ b ≠ y p₂ b := by
  by_contra hcon
  push Not at hcon
  obtain ⟨z', y', T', x', hfeas, hobj⟩ := h.mergePatterns hp hz₁ hz₂ hcon hD
  have hle := hmin z' y' T' x' hfeas
  linarith

end PatternMerging

end Papers.arxiv_2408_09068
