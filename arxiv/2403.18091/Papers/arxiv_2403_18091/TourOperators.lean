module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah K. Schaumann, Abhishake Kundu, Juan
   C. Pina-Pardo, Matthias Winkenbach, Ricardo A. Gatica, Stephan M. Wagner, Timothy I. Matis,
   "The flying sidekick traveling salesman problem with multiple drops: A simple and effective
   heuristic approach", arXiv:2403.18091 (v1), https://arxiv.org/abs/2403.18091. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs

/-!
# TSP Tour Neighborhood Operators (`1-p`, `2-p`, and `2-opt`)

Formalization of the three quadratic local search neighborhood operators used by the Multi-Drop
Shortest Path Problem-Based Heuristic (MD-SPP-H) of Schaumann et al. (`arXiv:2403.18091v1`) to
explore the customer tour space `Equiv.Perm (Fin n)`: one-point relocate (`1-p`), two-point swap
(`2-p`), and 2-opt segment reversal (`2-opt`).

## Main declarations

- **One-point relocate operator (`1-p`)**:
  - `Papers.«arxiv-2403.18091».relocateIndexPerm`,
    `Papers.«arxiv-2403.18091».onePointRelocate`,
    `Papers.«arxiv-2403.18091».onePointNeighborhood`: relocation of customer at position `a` to
    position `b`, inversion, `n ^ 2` bound (`card_onePointNeighborhood_le`), and quadratic
    asymptotic bound (`isBigO_card_onePointNeighborhood`).
- **Two-point swap operator (`2-p`)**:
  - `Papers.«arxiv-2403.18091».twoPointSwap`,
    `Papers.«arxiv-2403.18091».twoPointNeighborhood`: swap of tour positions `a` and `b`,
    involutivity, adjacent agreement with `onePointRelocate`, `n ^ 2` bound, and exact
    `n.choose 2 + 1` cardinality (`card_twoPointNeighborhood_eq_choose_add_one`).
- **2-opt segment-reversal operator (`2-opt`)**:
  - `Papers.«arxiv-2403.18091».segmentReversePerm`,
    `Papers.«arxiv-2403.18091».twoOptReverse`,
    `Papers.«arxiv-2403.18091».twoOptNeighborhood`: contiguous segment reversal on
    `[min a b, max a b]`, involutivity, agreement with `twoPointSwap` on intervals of length at
    most `1`, and `n ^ 2` / `n.choose 2 + 1` bounds (`isBigO_card_twoPointNeighborhood`,
    `isBigO_card_twoOptNeighborhood`).

## Source correspondence

- `\label{sec:4.3}` (`02_Mainmatter/3_Heuristic.tex`, line 237):
  `relocateIndexPerm`, `onePointRelocate`, `onePointNeighborhood`, `twoPointSwap`,
  `twoPointNeighborhood`, `segmentReversePerm`, `twoOptReverse`, `twoOptNeighborhood`,
  `isBigO_card_onePointNeighborhood`, `isBigO_card_twoPointNeighborhood`,
  `isBigO_card_twoOptNeighborhood`.

-/

@[expose] public section

namespace Papers.arxiv_2403_18091

open Asymptotics

/-! ### Private Combinatorial Helpers -/

private def strictUpperPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun ab ↦ ab.1 < ab.2

private lemma card_strictUpperPairs (n : ℕ) : (strictUpperPairs n).card = n.choose 2 := by
  have hbij : (strictUpperPairs n).card =
      ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
    refine Finset.card_bij (fun ab _ ↦ ({ab.1, ab.2} : Finset (Fin n))) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hab
      simp only [strictUpperPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hab
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hab.ne⟩
    · rintro ⟨a₁, b₁⟩ hab₁ ⟨a₂, b₂⟩ hab₂ heq
      simp only [strictUpperPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hab₁ hab₂
      have h1 : a₁ ∈ ({a₂, b₂} : Finset (Fin n)) := heq ▸ by simp
      have h2 : b₁ ∈ ({a₂, b₂} : Finset (Fin n)) := heq ▸ by simp
      have h3 : a₂ ∈ ({a₁, b₁} : Finset (Fin n)) := heq.symm ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
      simp only [Fin.lt_def] at hab₁ hab₂
      have hfst : a₁ = a₂ := by
        rcases h1 with rfl | rfl
        · rfl
        · rcases h3 with rfl | rfl <;> omega
      subst hfst
      have hsnd : b₁ = b₂ := by
        rcases h2 with rfl | rfl
        · omega
        · rfl
      exact Prod.ext rfl hsnd
    · intro s hs
      rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2 with ⟨x, y, hxy, rfl⟩
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact ⟨(x, y), by simp [strictUpperPairs, hlt], rfl⟩
      · exact ⟨(y, x), by simp [strictUpperPairs, hgt], Finset.pair_comm y x⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_pair_image_le_sq {n : ℕ} {α : Type*} [DecidableEq α]
    (F : Fin n × Fin n → α) :
    ((Finset.univ : Finset (Fin n × Fin n)).image F).card ≤ n ^ 2 := by
  calc
    ((Finset.univ : Finset (Fin n × Fin n)).image F).card
      ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_image_le
    _ = n ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]

private lemma card_symm_pair_image_le_choose_add_one {n : ℕ} {α : Type*} [DecidableEq α]
    (σ : α) (F : Fin n → Fin n → α)
    (hdiag : ∀ a : Fin n, F a a = σ) (hcomm : ∀ a b : Fin n, F a b = F b a) :
    ((Finset.univ : Finset (Fin n × Fin n)).image fun ab ↦ F ab.1 ab.2).card ≤
      n.choose 2 + 1 := by
  have hsub : ((Finset.univ : Finset (Fin n × Fin n)).image fun ab ↦ F ab.1 ab.2) ⊆
      insert σ ((strictUpperPairs n).image fun ab ↦ F ab.1 ab.2) := by
    intro τ hτ
    rcases Finset.mem_image.mp hτ with ⟨⟨a, b⟩, _, rfl⟩
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨(a, b), by simp [strictUpperPairs, hab], rfl⟩)
    · dsimp only
      rw [hdiag a]
      exact Finset.mem_insert_self σ _
    · dsimp only
      rw [hcomm a b]
      exact Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨(b, a), by simp [strictUpperPairs, hba], rfl⟩)
  calc
    ((Finset.univ : Finset (Fin n × Fin n)).image fun ab ↦ F ab.1 ab.2).card
      ≤ (insert σ ((strictUpperPairs n).image fun ab ↦ F ab.1 ab.2)).card :=
        Finset.card_le_card hsub
    _ ≤ ((strictUpperPairs n).image fun ab ↦ F ab.1 ab.2).card + 1 := Finset.card_insert_le _ _
    _ ≤ (strictUpperPairs n).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ = n.choose 2 + 1 := by rw [card_strictUpperPairs]

/-! ### One-Point Relocate Operator (`1-p`) -/

section OnePointRelocate

/-- Index permutation on `Fin n` that places the element from position `a` at target position `b`
while shifting intermediate positions by `1` (`[a, b)` shifts up by `1` when `a ≤ b`, and `(b, a]`
shifts down by `1` when `b < a`). -/
def relocateIndexPerm {n : ℕ} (a b : Fin n) : Equiv.Perm (Fin n) where
  toFun p :=
    if p = b then a
    else if h : a ≤ p ∧ p < b then ⟨p.val + 1, Nat.lt_of_le_of_lt h.2 b.isLt⟩
    else if b < p ∧ p ≤ a then ⟨p.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.isLt⟩
    else p
  invFun p :=
    if p = a then b
    else if h : b ≤ p ∧ p < a then ⟨p.val + 1, Nat.lt_of_le_of_lt h.2 a.isLt⟩
    else if a < p ∧ p ≤ b then ⟨p.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.isLt⟩
    else p
  left_inv p := by
    rcases eq_or_ne p b with rfl | hpb
    · simp
    · dsimp only
      split_ifs <;> simp only [Fin.ext_iff, Fin.le_def, Fin.lt_def] at * <;> omega
  right_inv p := by
    rcases eq_or_ne p a with rfl | hpa
    · simp
    · dsimp only
      split_ifs <;> simp only [Fin.ext_iff, Fin.le_def, Fin.lt_def] at * <;> omega

@[simp, grind =]
theorem relocateIndexPerm_symm {n : ℕ} (a b : Fin n) :
    (relocateIndexPerm a b).symm = relocateIndexPerm b a := rfl

@[simp, grind =]
theorem relocateIndexPerm_apply_target {n : ℕ} (a b : Fin n) :
    relocateIndexPerm a b b = a := by
  simp [relocateIndexPerm]

/-- Positions strictly below `min a b` are fixed by `relocateIndexPerm a b`. -/
theorem relocateIndexPerm_apply_of_lt_min {n : ℕ} {a b p : Fin n} (hp : p < min a b) :
    relocateIndexPerm a b p = p := by
  have hpa : p < a := lt_of_lt_of_le hp (min_le_left a b)
  have hpb : p < b := lt_of_lt_of_le hp (min_le_right a b)
  dsimp only [relocateIndexPerm, Equiv.coe_fn_mk]
  split_ifs <;> simp only [Fin.ext_iff, Fin.le_def, Fin.lt_def] at * <;> omega

/-- Positions strictly above `max a b` are fixed by `relocateIndexPerm a b`. -/
theorem relocateIndexPerm_apply_of_max_lt {n : ℕ} {a b p : Fin n} (hp : max a b < p) :
    relocateIndexPerm a b p = p := by
  have hap : a < p := lt_of_le_of_lt (le_max_left a b) hp
  have hbp : b < p := lt_of_le_of_lt (le_max_right a b) hp
  dsimp only [relocateIndexPerm, Equiv.coe_fn_mk]
  split_ifs <;> simp only [Fin.ext_iff, Fin.le_def, Fin.lt_def] at * <;> omega

/-- Forward relocation shift on `[a, b)`. -/
theorem relocateIndexPerm_apply_of_ge_of_lt {n : ℕ} {a b p : Fin n}
    (hap : a ≤ p) (hpb : p < b) :
    relocateIndexPerm a b p = ⟨p.val + 1, Nat.lt_of_le_of_lt hpb b.isLt⟩ := by
  dsimp only [relocateIndexPerm, Equiv.coe_fn_mk]
  split_ifs <;> simp only [Fin.ext_iff, Fin.le_def, Fin.lt_def] at * <;> omega

/-- Backward relocation shift on `(b, a]`. -/
theorem relocateIndexPerm_apply_of_gt_of_le {n : ℕ} {a b p : Fin n}
    (hbp : b < p) (hpa : p ≤ a) :
    relocateIndexPerm a b p = ⟨p.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.isLt⟩ := by
  dsimp only [relocateIndexPerm, Equiv.coe_fn_mk]
  split_ifs <;> simp only [Fin.ext_iff, Fin.le_def, Fin.lt_def] at * <;> omega

@[simp, grind =]
theorem relocateIndexPerm_self {n : ℕ} (a : Fin n) : relocateIndexPerm a a = 1 := by
  refine Equiv.ext fun p ↦ ?_
  rcases lt_trichotomy p a with hp | rfl | hp
  · rw [relocateIndexPerm_apply_of_lt_min (by simp [hp]), Equiv.Perm.one_apply]
  · rw [relocateIndexPerm_apply_target, Equiv.Perm.one_apply]
  · rw [relocateIndexPerm_apply_of_max_lt (by simp [hp]), Equiv.Perm.one_apply]

@[simp, grind =]
theorem relocateIndexPerm_trans_symm {n : ℕ} (a b : Fin n) :
    (relocateIndexPerm a b).trans (relocateIndexPerm b a) = 1 :=
  Equiv.self_trans_symm (relocateIndexPerm a b)

@[simp, grind =]
theorem relocateIndexPerm_apply_symm_apply {n : ℕ} (a b p : Fin n) :
    relocateIndexPerm a b (relocateIndexPerm b a p) = p :=
  (relocateIndexPerm a b).apply_symm_apply p

/-- One-point relocate operator (`1-p`) on a customer tour `σ : Equiv.Perm (Fin n)`, relocating the
customer at tour position `a` into tour position `b` and shifting intermediate customers. -/
def onePointRelocate {n : ℕ} (a b : Fin n) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  (relocateIndexPerm a b).trans σ

theorem onePointRelocate_def {n : ℕ} (a b : Fin n) (σ : Equiv.Perm (Fin n)) :
    onePointRelocate a b σ = (relocateIndexPerm a b).trans σ := rfl

theorem onePointRelocate_apply {n : ℕ} (a b : Fin n) (σ : Equiv.Perm (Fin n)) (p : Fin n) :
    onePointRelocate a b σ p = σ (relocateIndexPerm a b p) := rfl

@[simp, grind =]
theorem onePointRelocate_apply_target {n : ℕ} (a b : Fin n) (σ : Equiv.Perm (Fin n)) :
    onePointRelocate a b σ b = σ a := by
  simp [onePointRelocate_apply]

@[simp, grind =]
theorem onePointRelocate_self {n : ℕ} (a : Fin n) (σ : Equiv.Perm (Fin n)) :
    onePointRelocate a a σ = σ :=
  Equiv.ext fun p ↦ by simp [onePointRelocate_apply]

@[simp, grind =]
theorem onePointRelocate_inv {n : ℕ} (a b : Fin n) (σ : Equiv.Perm (Fin n)) :
    onePointRelocate b a (onePointRelocate a b σ) = σ :=
  Equiv.ext fun p ↦ by simp [onePointRelocate_apply]

/-- Positions strictly below `min a b` remain unchanged under `onePointRelocate a b`. -/
theorem onePointRelocate_apply_of_lt_min {n : ℕ} {a b p : Fin n} (hp : p < min a b)
    (σ : Equiv.Perm (Fin n)) : onePointRelocate a b σ p = σ p := by
  rw [onePointRelocate_apply, relocateIndexPerm_apply_of_lt_min hp]

/-- Positions strictly above `max a b` remain unchanged under `onePointRelocate a b`. -/
theorem onePointRelocate_apply_of_max_lt {n : ℕ} {a b p : Fin n} (hp : max a b < p)
    (σ : Equiv.Perm (Fin n)) : onePointRelocate a b σ p = σ p := by
  rw [onePointRelocate_apply, relocateIndexPerm_apply_of_max_lt hp]

/-- Forward shift evaluation for `onePointRelocate a b σ` on `[a, b)`. -/
theorem onePointRelocate_apply_of_ge_of_lt {n : ℕ} {a b p : Fin n}
    (hap : a ≤ p) (hpb : p < b) (σ : Equiv.Perm (Fin n)) :
    onePointRelocate a b σ p = σ ⟨p.val + 1, Nat.lt_of_le_of_lt hpb b.isLt⟩ := by
  rw [onePointRelocate_apply, relocateIndexPerm_apply_of_ge_of_lt hap hpb]

/-- Backward shift evaluation for `onePointRelocate a b σ` on `(b, a]`. -/
theorem onePointRelocate_apply_of_gt_of_le {n : ℕ} {a b p : Fin n}
    (hbp : b < p) (hpa : p ≤ a) (σ : Equiv.Perm (Fin n)) :
    onePointRelocate a b σ p = σ ⟨p.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.isLt⟩ := by
  rw [onePointRelocate_apply, relocateIndexPerm_apply_of_gt_of_le hbp hpa]

/-- Finite neighborhood of customer tours reachable from `σ` by a single one-point relocate (`1-p`)
move across all source-target position pairs `(a, b) : Fin n × Fin n`. -/
def onePointNeighborhood {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  (Finset.univ : Finset (Fin n × Fin n)).image fun ab ↦ onePointRelocate ab.1 ab.2 σ

theorem onePointNeighborhood_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    onePointNeighborhood σ =
      (Finset.univ : Finset (Fin n × Fin n)).image fun ab ↦ onePointRelocate ab.1 ab.2 σ := rfl

@[simp, grind =]
theorem mem_onePointNeighborhood_iff {n : ℕ} {σ τ : Equiv.Perm (Fin n)} :
    τ ∈ onePointNeighborhood σ ↔ ∃ a b : Fin n, onePointRelocate a b σ = τ := by
  simp [onePointNeighborhood_def]

/-- Every `onePointRelocate a b σ` belongs to `onePointNeighborhood σ`. -/
theorem onePointRelocate_mem_onePointNeighborhood {n : ℕ} (a b : Fin n)
    (σ : Equiv.Perm (Fin n)) : onePointRelocate a b σ ∈ onePointNeighborhood σ :=
  mem_onePointNeighborhood_iff.mpr ⟨a, b, rfl⟩

/-- Any tour on `n ≥ 1` customers belongs to its own one-point relocate neighborhood via a trivial
self-relocation `a = b`. -/
theorem self_mem_onePointNeighborhood {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    σ ∈ onePointNeighborhood σ :=
  mem_onePointNeighborhood_iff.mpr ⟨⟨0, hn⟩, ⟨0, hn⟩, onePointRelocate_self _ σ⟩

/-- Symmetry of the one-point relocate neighborhood relation: `σ` is a `1-p` neighbor of `τ` if and
only if `τ` is a `1-p` neighbor of `σ`. -/
theorem symm_mem_onePointNeighborhood_iff {n : ℕ} {σ τ : Equiv.Perm (Fin n)} :
    σ ∈ onePointNeighborhood τ ↔ τ ∈ onePointNeighborhood σ := by
  simp only [mem_onePointNeighborhood_iff]
  exact ⟨fun ⟨a, b, h⟩ ↦ ⟨b, a, h ▸ onePointRelocate_inv a b τ⟩,
    fun ⟨a, b, h⟩ ↦ ⟨b, a, h ▸ onePointRelocate_inv a b σ⟩⟩

/-- The one-point relocate neighborhood of any tour on `n` customers contains at most `n ^ 2`
tours. -/
theorem card_onePointNeighborhood_le {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (onePointNeighborhood σ).card ≤ n ^ 2 :=
  card_pair_image_le_sq fun ab ↦ onePointRelocate ab.1 ab.2 σ

/-- For any family of customer tours `σ n : Equiv.Perm (Fin n)`, the cardinality of
`onePointNeighborhood (σ n)` is `O(n ^ 2)`. -/
theorem isBigO_card_onePointNeighborhood (σ : ∀ n : ℕ, Equiv.Perm (Fin n)) :
    (fun n : ℕ ↦ ((onePointNeighborhood (σ n)).card : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  rw [isBigO_iff]
  refine ⟨1, Filter.Eventually.of_forall fun n ↦ ?_⟩
  have hle : ((onePointNeighborhood (σ n)).card : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast card_onePointNeighborhood_le (σ n)
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  exact hle

end OnePointRelocate

/-! ### Two-Point Swap Operator (`2-p`) -/

section TwoPointSwap

/-- Two-point swap operator (`2-p`) on a customer tour `σ : Equiv.Perm (Fin n)`, exchanging the
customers at tour positions `a` and `b`. -/
def twoPointSwap {n : ℕ} (a b : Fin n) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  (Equiv.swap a b).trans σ

theorem twoPointSwap_def {n : ℕ} (a b : Fin n) (σ : Equiv.Perm (Fin n)) :
    twoPointSwap a b σ = (Equiv.swap a b).trans σ := rfl

theorem twoPointSwap_apply {n : ℕ} (a b : Fin n) (σ : Equiv.Perm (Fin n)) (p : Fin n) :
    twoPointSwap a b σ p = σ (Equiv.swap a b p) := rfl

@[simp, grind =]
theorem twoPointSwap_apply_left {n : ℕ} (a b : Fin n) (σ : Equiv.Perm (Fin n)) :
    twoPointSwap a b σ a = σ b := by simp [twoPointSwap_apply]

@[simp, grind =]
theorem twoPointSwap_apply_right {n : ℕ} (a b : Fin n) (σ : Equiv.Perm (Fin n)) :
    twoPointSwap a b σ b = σ a := by simp [twoPointSwap_apply]

/-- Positions distinct from both `a` and `b` are fixed by `twoPointSwap a b`. -/
theorem twoPointSwap_apply_of_ne {n : ℕ} {a b p : Fin n} (hpa : p ≠ a) (hpb : p ≠ b)
    (σ : Equiv.Perm (Fin n)) : twoPointSwap a b σ p = σ p := by
  rw [twoPointSwap_apply, Equiv.swap_apply_of_ne_of_ne hpa hpb]

@[simp, grind =]
theorem twoPointSwap_self {n : ℕ} (a : Fin n) (σ : Equiv.Perm (Fin n)) :
    twoPointSwap a a σ = σ :=
  Equiv.ext fun p ↦ by simp [twoPointSwap_apply]

/-- Symmetry of `twoPointSwap` in its swapped indices. -/
theorem twoPointSwap_comm {n : ℕ} (a b : Fin n) (σ : Equiv.Perm (Fin n)) :
    twoPointSwap a b σ = twoPointSwap b a σ := by
  rw [twoPointSwap_def, twoPointSwap_def, Equiv.swap_comm]

@[simp, grind =]
theorem twoPointSwap_involutive {n : ℕ} (a b : Fin n) (σ : Equiv.Perm (Fin n)) :
    twoPointSwap a b (twoPointSwap a b σ) = σ :=
  Equiv.ext fun p ↦ by simp [twoPointSwap_apply]

@[simp, grind =]
theorem twoPointSwap_involutive_comm {n : ℕ} (a b : Fin n) (σ : Equiv.Perm (Fin n)) :
    twoPointSwap b a (twoPointSwap a b σ) = σ := by
  rw [twoPointSwap_comm b a, twoPointSwap_involutive]

/-- Relocating position `a` to the immediately succeeding position `b` (`b.val = a.val + 1`)
coincides with the transposition `Equiv.swap a b`. -/
theorem relocateIndexPerm_eq_swap_of_succ {n : ℕ} {a b : Fin n} (hab : b.val = a.val + 1) :
    relocateIndexPerm a b = Equiv.swap a b := by
  refine Equiv.ext fun p ↦ ?_
  rcases eq_or_ne p a with rfl | hpa
  · have hab_lt : p < b := by rw [Fin.lt_def]; omega
    rw [relocateIndexPerm_apply_of_ge_of_lt le_rfl hab_lt, Equiv.swap_apply_left]
    exact Fin.ext hab.symm
  · rcases eq_or_ne p b with rfl | hpb
    · rw [relocateIndexPerm_apply_target, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne hpa hpb]
      have hpv_ne_b : p.val ≠ b.val := Fin.val_ne_of_ne hpb
      rcases lt_or_gt_of_ne hpa with hlt | hgt
      · exact relocateIndexPerm_apply_of_lt_min (lt_min hlt (by rw [Fin.lt_def] at hlt ⊢; omega))
      · exact relocateIndexPerm_apply_of_max_lt (max_lt hgt (by rw [Fin.lt_def] at hgt ⊢; omega))

/-- One-point relocation from `a` to the adjacent position `b` (`b.val = a.val + 1`) agrees with
the two-point swap `twoPointSwap a b`. -/
theorem onePointRelocate_eq_twoPointSwap_of_succ {n : ℕ} {a b : Fin n}
    (hab : b.val = a.val + 1) (σ : Equiv.Perm (Fin n)) :
    onePointRelocate a b σ = twoPointSwap a b σ := by
  rw [onePointRelocate_def, twoPointSwap_def, relocateIndexPerm_eq_swap_of_succ hab]

/-- Finite neighborhood of customer tours reachable from `σ` by a single two-point swap (`2-p`). -/
def twoPointNeighborhood {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  (Finset.univ : Finset (Fin n × Fin n)).image fun ab ↦ twoPointSwap ab.1 ab.2 σ

theorem twoPointNeighborhood_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    twoPointNeighborhood σ =
      (Finset.univ : Finset (Fin n × Fin n)).image fun ab ↦ twoPointSwap ab.1 ab.2 σ := rfl

@[simp, grind =]
theorem mem_twoPointNeighborhood_iff {n : ℕ} {σ τ : Equiv.Perm (Fin n)} :
    τ ∈ twoPointNeighborhood σ ↔ ∃ a b : Fin n, twoPointSwap a b σ = τ := by
  simp [twoPointNeighborhood_def]

/-- Every `twoPointSwap a b σ` belongs to `twoPointNeighborhood σ`. -/
theorem twoPointSwap_mem_twoPointNeighborhood {n : ℕ} (a b : Fin n) (σ : Equiv.Perm (Fin n)) :
    twoPointSwap a b σ ∈ twoPointNeighborhood σ :=
  mem_twoPointNeighborhood_iff.mpr ⟨a, b, rfl⟩

/-- Any tour on `n ≥ 1` customers belongs to its own `2-p` neighborhood. -/
theorem self_mem_twoPointNeighborhood {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    σ ∈ twoPointNeighborhood σ :=
  mem_twoPointNeighborhood_iff.mpr ⟨⟨0, hn⟩, ⟨0, hn⟩, twoPointSwap_self _ σ⟩

/-- Quadratic `n ^ 2` upper bound on the cardinality of `twoPointNeighborhood σ`. -/
theorem card_twoPointNeighborhood_le_sq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (twoPointNeighborhood σ).card ≤ n ^ 2 :=
  card_pair_image_le_sq fun ab ↦ twoPointSwap ab.1 ab.2 σ

/-- Sharp unordered-pair upper bound on `twoPointNeighborhood σ`: at most `n.choose 2` distinct
non-trivial transpositions plus the unswapped tour `σ`. -/
theorem card_twoPointNeighborhood_le_choose_add_one {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (twoPointNeighborhood σ).card ≤ n.choose 2 + 1 :=
  card_symm_pair_image_le_choose_add_one σ (fun a b ↦ twoPointSwap a b σ)
    (fun a ↦ twoPointSwap_self a σ) (fun a b ↦ twoPointSwap_comm a b σ)

/-- Exact cardinality of `twoPointNeighborhood σ` for `1 ≤ n`: every unordered pair of distinct
positions determines a distinct swap neighbor, together with `σ` itself. -/
theorem card_twoPointNeighborhood_eq_choose_add_one {n : ℕ} (hn : 1 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    (twoPointNeighborhood σ).card = n.choose 2 + 1 := by
  have heq : twoPointNeighborhood σ =
      insert σ ((strictUpperPairs n).image fun ab ↦ twoPointSwap ab.1 ab.2 σ) := by
    ext τ
    simp only [mem_twoPointNeighborhood_iff, Finset.mem_insert, Finset.mem_image,
      strictUpperPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, b, rfl⟩
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact Or.inr ⟨(a, b), hab, rfl⟩
      · exact Or.inl (twoPointSwap_self a σ)
      · exact Or.inr ⟨(b, a), hba, (twoPointSwap_comm a b σ).symm⟩
    · rintro (hτ | ⟨⟨a, b⟩, _, rfl⟩)
      · rw [hτ]; exact ⟨⟨0, hn⟩, ⟨0, hn⟩, twoPointSwap_self _ σ⟩
      · exact ⟨a, b, rfl⟩
  have hnotmem : σ ∉ (strictUpperPairs n).image fun ab ↦ twoPointSwap ab.1 ab.2 σ := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨⟨a, b⟩, hab, heq_σ⟩
    simp only [strictUpperPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hab
    have hval := DFunLike.congr_fun heq_σ a
    rw [twoPointSwap_apply_left] at hval
    exact hab.ne (σ.injective hval).symm
  have hinj : Set.InjOn (fun ab : Fin n × Fin n ↦ twoPointSwap ab.1 ab.2 σ)
      (strictUpperPairs n : Set (Fin n × Fin n)) := by
    intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hswap
    simp only [Finset.mem_coe, strictUpperPairs, Finset.mem_filter, Finset.mem_univ,
      true_and] at h₁ h₂
    have hperm : Equiv.swap a₁ b₁ = Equiv.swap a₂ b₂ :=
      Equiv.ext fun p ↦ σ.injective (DFunLike.congr_fun hswap p)
    have hm₁ : Equiv.swap a₂ b₂ a₁ = b₁ := by rw [← hperm, Equiv.swap_apply_left]
    have hm₂ : Equiv.swap a₁ b₁ a₂ = b₂ := by rw [hperm, Equiv.swap_apply_left]
    have ha₁_mem : a₁ = a₂ ∨ a₁ = b₂ := by
      by_contra hne; push Not at hne
      rw [Equiv.swap_apply_of_ne_of_ne hne.1 hne.2] at hm₁; exact h₁.ne hm₁
    have ha₂_mem : a₂ = a₁ ∨ a₂ = b₁ := by
      by_contra hne; push Not at hne
      rw [Equiv.swap_apply_of_ne_of_ne hne.1 hne.2] at hm₂; exact h₂.ne hm₂
    simp only [Fin.lt_def] at h₁ h₂
    have hfst : a₁ = a₂ := by
      rcases ha₁_mem with rfl | rfl
      · rfl
      · rcases ha₂_mem with rfl | rfl <;> omega
    subst hfst
    rw [Equiv.swap_apply_left] at hm₁
    exact Prod.ext rfl hm₁.symm
  rw [heq, Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injOn hinj,
    card_strictUpperPairs]

/-- For any family of customer tours `σ n : Equiv.Perm (Fin n)`, the cardinality of
`twoPointNeighborhood (σ n)` is `O(n ^ 2)`. -/
theorem isBigO_card_twoPointNeighborhood (σ : ∀ n : ℕ, Equiv.Perm (Fin n)) :
    (fun n : ℕ ↦ ((twoPointNeighborhood (σ n)).card : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  rw [isBigO_iff]
  refine ⟨1, Filter.Eventually.of_forall fun n ↦ ?_⟩
  have hle : ((twoPointNeighborhood (σ n)).card : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast card_twoPointNeighborhood_le_sq (σ n)
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  exact hle

end TwoPointSwap

/-! ### 2-Opt Segment-Reversal Operator (`2-opt`) -/

section TwoOptReverse

/-- Self-inverse permutation on `Fin n` reversing the contiguous interval `[min a b, max a b]`
via `p ↦ (min a b) + (max a b) - p` and fixing all positions outside `[min a b, max a b]`. -/
def segmentReversePerm {n : ℕ} (a b : Fin n) : Equiv.Perm (Fin n) where
  toFun p :=
    if h : min a b ≤ p ∧ p ≤ max a b then
      ⟨(min a b).val + (max a b).val - p.val, by
        have := (max a b).isLt; simp only [Fin.le_def] at h; omega⟩
    else p
  invFun p :=
    if h : min a b ≤ p ∧ p ≤ max a b then
      ⟨(min a b).val + (max a b).val - p.val, by
        have := (max a b).isLt; simp only [Fin.le_def] at h; omega⟩
    else p
  left_inv p := by
    dsimp only
    split_ifs <;> simp only [Fin.ext_iff, Fin.le_def] at * <;> omega
  right_inv p := by
    dsimp only
    split_ifs <;> simp only [Fin.ext_iff, Fin.le_def] at * <;> omega

@[simp, grind =]
theorem segmentReversePerm_symm {n : ℕ} (a b : Fin n) :
    (segmentReversePerm a b).symm = segmentReversePerm a b := rfl

@[simp, grind =]
theorem segmentReversePerm_involutive {n : ℕ} (a b p : Fin n) :
    segmentReversePerm a b (segmentReversePerm a b p) = p :=
  (segmentReversePerm a b).left_inv p

@[simp, grind =]
theorem segmentReversePerm_trans_self {n : ℕ} (a b : Fin n) :
    (segmentReversePerm a b).trans (segmentReversePerm a b) = 1 :=
  Equiv.self_trans_symm (segmentReversePerm a b)

/-- Interior evaluation of `segmentReversePerm a b` on `[min a b, max a b]`. -/
theorem segmentReversePerm_apply_of_mem {n : ℕ} {a b p : Fin n}
    (hmin : min a b ≤ p) (hmax : p ≤ max a b) :
    segmentReversePerm a b p =
      ⟨(min a b).val + (max a b).val - p.val, by
        have := (max a b).isLt; simp only [Fin.le_def] at hmin hmax; omega⟩ := by
  dsimp only [segmentReversePerm, Equiv.coe_fn_mk]
  split_ifs <;> simp only [Fin.ext_iff, Fin.le_def] at *; omega

/-- Positions strictly below `min a b` are fixed by `segmentReversePerm a b`. -/
theorem segmentReversePerm_apply_of_lt_min {n : ℕ} {a b p : Fin n} (hp : p < min a b) :
    segmentReversePerm a b p = p := by
  dsimp only [segmentReversePerm, Equiv.coe_fn_mk]
  split_ifs <;> simp only [Fin.ext_iff, Fin.le_def, Fin.lt_def] at *; omega

/-- Positions strictly above `max a b` are fixed by `segmentReversePerm a b`. -/
theorem segmentReversePerm_apply_of_max_lt {n : ℕ} {a b p : Fin n} (hp : max a b < p) :
    segmentReversePerm a b p = p := by
  dsimp only [segmentReversePerm, Equiv.coe_fn_mk]
  split_ifs <;> simp only [Fin.ext_iff, Fin.le_def, Fin.lt_def] at *; omega

/-- Symmetry of `segmentReversePerm` in its endpoint indices. -/
theorem segmentReversePerm_comm {n : ℕ} (a b : Fin n) :
    segmentReversePerm a b = segmentReversePerm b a := by
  refine Equiv.ext fun p ↦ ?_
  dsimp only [segmentReversePerm, Equiv.coe_fn_mk]
  simp only [min_comm a b, max_comm a b]

@[simp, grind =]
theorem segmentReversePerm_apply_left {n : ℕ} (a b : Fin n) :
    segmentReversePerm a b a = b := by
  rw [segmentReversePerm_apply_of_mem (min_le_left a b) (le_max_left a b)]
  ext
  rcases le_total a b with hab | hba
  · simp [min_eq_left hab, max_eq_right hab]
  · simp [min_eq_right hba, max_eq_left hba]

@[simp, grind =]
theorem segmentReversePerm_apply_right {n : ℕ} (a b : Fin n) :
    segmentReversePerm a b b = a := by
  rw [segmentReversePerm_comm, segmentReversePerm_apply_left]

@[simp, grind =]
theorem segmentReversePerm_self {n : ℕ} (a : Fin n) : segmentReversePerm a a = 1 := by
  refine Equiv.ext fun p ↦ ?_
  rcases lt_trichotomy p a with hp | rfl | hp
  · rw [segmentReversePerm_apply_of_lt_min (by simp [hp]), Equiv.Perm.one_apply]
  · rw [segmentReversePerm_apply_left, Equiv.Perm.one_apply]
  · rw [segmentReversePerm_apply_of_max_lt (by simp [hp]), Equiv.Perm.one_apply]

/-- When `a` and `b` are equal or adjacent (`(max a b).val ≤ (min a b).val + 1`), reversing the
segment `[min a b, max a b]` coincides with `Equiv.swap a b`. -/
theorem segmentReversePerm_eq_swap_of_max_le_min_add_one {n : ℕ} {a b : Fin n}
    (hab : (max a b).val ≤ (min a b).val + 1) :
    segmentReversePerm a b = Equiv.swap a b := by
  refine Equiv.ext fun p ↦ ?_
  rcases eq_or_ne p a with rfl | hpa
  · rw [segmentReversePerm_apply_left, Equiv.swap_apply_left]
  · rcases eq_or_ne p b with rfl | hpb
    · rw [segmentReversePerm_apply_right, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne hpa hpb]
      have hp_ne_min : p.val ≠ (min a b).val := by
        rcases min_choice a b with h | h <;> rw [h]
        · exact Fin.val_ne_of_ne hpa
        · exact Fin.val_ne_of_ne hpb
      rcases lt_or_gt_of_ne (Fin.ne_of_val_ne hp_ne_min) with hlt | hgt
      · exact segmentReversePerm_apply_of_lt_min hlt
      · have hp_ne_max : p.val ≠ (max a b).val := by
          rcases max_choice a b with h | h <;> rw [h]
          · exact Fin.val_ne_of_ne hpa
          · exact Fin.val_ne_of_ne hpb
        exact segmentReversePerm_apply_of_max_lt (by rw [Fin.lt_def] at hgt ⊢; omega)

/-- 2-opt segment-reversal operator (`2-opt`) on a customer tour `σ : Equiv.Perm (Fin n)`,
reversing the contiguous tour subsequence between positions `min a b` and `max a b`. -/
def twoOptReverse {n : ℕ} (a b : Fin n) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  (segmentReversePerm a b).trans σ

theorem twoOptReverse_def {n : ℕ} (a b : Fin n) (σ : Equiv.Perm (Fin n)) :
    twoOptReverse a b σ = (segmentReversePerm a b).trans σ := rfl

theorem twoOptReverse_apply {n : ℕ} (a b : Fin n) (σ : Equiv.Perm (Fin n)) (p : Fin n) :
    twoOptReverse a b σ p = σ (segmentReversePerm a b p) := rfl

@[simp, grind =]
theorem twoOptReverse_self {n : ℕ} (a : Fin n) (σ : Equiv.Perm (Fin n)) :
    twoOptReverse a a σ = σ :=
  Equiv.ext fun p ↦ by simp [twoOptReverse_apply]

/-- Symmetry of `twoOptReverse` in its segment endpoints. -/
theorem twoOptReverse_comm {n : ℕ} (a b : Fin n) (σ : Equiv.Perm (Fin n)) :
    twoOptReverse a b σ = twoOptReverse b a σ := by
  rw [twoOptReverse_def, twoOptReverse_def, segmentReversePerm_comm]

@[simp, grind =]
theorem twoOptReverse_involutive {n : ℕ} (a b : Fin n) (σ : Equiv.Perm (Fin n)) :
    twoOptReverse a b (twoOptReverse a b σ) = σ :=
  Equiv.ext fun p ↦ by simp [twoOptReverse_apply]

@[simp, grind =]
theorem twoOptReverse_involutive_comm {n : ℕ} (a b : Fin n) (σ : Equiv.Perm (Fin n)) :
    twoOptReverse b a (twoOptReverse a b σ) = σ := by
  rw [twoOptReverse_comm b a, twoOptReverse_involutive]

@[simp, grind =]
theorem twoOptReverse_apply_left {n : ℕ} (a b : Fin n) (σ : Equiv.Perm (Fin n)) :
    twoOptReverse a b σ a = σ b := by simp [twoOptReverse_apply]

@[simp, grind =]
theorem twoOptReverse_apply_right {n : ℕ} (a b : Fin n) (σ : Equiv.Perm (Fin n)) :
    twoOptReverse a b σ b = σ a := by simp [twoOptReverse_apply]

/-- Interior evaluation of `twoOptReverse a b σ` on `[min a b, max a b]`. -/
theorem twoOptReverse_apply_of_mem {n : ℕ} {a b p : Fin n}
    (hmin : min a b ≤ p) (hmax : p ≤ max a b) (σ : Equiv.Perm (Fin n)) :
    twoOptReverse a b σ p =
      σ ⟨(min a b).val + (max a b).val - p.val, by
        have := (max a b).isLt; simp only [Fin.le_def] at hmin hmax; omega⟩ := by
  rw [twoOptReverse_apply, segmentReversePerm_apply_of_mem hmin hmax]

/-- Positions strictly below `min a b` remain unchanged under `twoOptReverse a b`. -/
theorem twoOptReverse_apply_of_lt_min {n : ℕ} {a b p : Fin n} (hp : p < min a b)
    (σ : Equiv.Perm (Fin n)) : twoOptReverse a b σ p = σ p := by
  rw [twoOptReverse_apply, segmentReversePerm_apply_of_lt_min hp]

/-- Positions strictly above `max a b` remain unchanged under `twoOptReverse a b`. -/
theorem twoOptReverse_apply_of_max_lt {n : ℕ} {a b p : Fin n} (hp : max a b < p)
    (σ : Equiv.Perm (Fin n)) : twoOptReverse a b σ p = σ p := by
  rw [twoOptReverse_apply, segmentReversePerm_apply_of_max_lt hp]

/-- A 2-opt segment reversal on an interval of length at most `1`
(`(max a b).val ≤ (min a b).val + 1`) coincides with `twoPointSwap a b`. -/
theorem twoOptReverse_eq_twoPointSwap_of_max_le_min_add_one {n : ℕ} {a b : Fin n}
    (hab : (max a b).val ≤ (min a b).val + 1) (σ : Equiv.Perm (Fin n)) :
    twoOptReverse a b σ = twoPointSwap a b σ := by
  rw [twoOptReverse_def, twoPointSwap_def, segmentReversePerm_eq_swap_of_max_le_min_add_one hab]

/-- Finite neighborhood of customer tours reachable from `σ` by a single 2-opt segment reversal. -/
def twoOptNeighborhood {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  (Finset.univ : Finset (Fin n × Fin n)).image fun ab ↦ twoOptReverse ab.1 ab.2 σ

theorem twoOptNeighborhood_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    twoOptNeighborhood σ =
      (Finset.univ : Finset (Fin n × Fin n)).image fun ab ↦ twoOptReverse ab.1 ab.2 σ := rfl

@[simp, grind =]
theorem mem_twoOptNeighborhood_iff {n : ℕ} {σ τ : Equiv.Perm (Fin n)} :
    τ ∈ twoOptNeighborhood σ ↔ ∃ a b : Fin n, twoOptReverse a b σ = τ := by
  simp [twoOptNeighborhood_def]

/-- Every `twoOptReverse a b σ` belongs to `twoOptNeighborhood σ`. -/
theorem twoOptReverse_mem_twoOptNeighborhood {n : ℕ} (a b : Fin n) (σ : Equiv.Perm (Fin n)) :
    twoOptReverse a b σ ∈ twoOptNeighborhood σ :=
  mem_twoOptNeighborhood_iff.mpr ⟨a, b, rfl⟩

/-- Any tour on `n ≥ 1` customers belongs to its own `2-opt` neighborhood. -/
theorem self_mem_twoOptNeighborhood {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    σ ∈ twoOptNeighborhood σ :=
  mem_twoOptNeighborhood_iff.mpr ⟨⟨0, hn⟩, ⟨0, hn⟩, twoOptReverse_self _ σ⟩

/-- Quadratic `n ^ 2` upper bound on the cardinality of `twoOptNeighborhood σ`. -/
theorem card_twoOptNeighborhood_le_sq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (twoOptNeighborhood σ).card ≤ n ^ 2 :=
  card_pair_image_le_sq fun ab ↦ twoOptReverse ab.1 ab.2 σ

/-- Unordered-pair upper bound on `twoOptNeighborhood σ`: at most `n.choose 2 + 1` distinct
tours. -/
theorem card_twoOptNeighborhood_le_choose_add_one {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (twoOptNeighborhood σ).card ≤ n.choose 2 + 1 :=
  card_symm_pair_image_le_choose_add_one σ (fun a b ↦ twoOptReverse a b σ)
    (fun a ↦ twoOptReverse_self a σ) (fun a b ↦ twoOptReverse_comm a b σ)

/-- For any family of customer tours `σ n : Equiv.Perm (Fin n)`, the cardinality of
`twoOptNeighborhood (σ n)` is `O(n ^ 2)`. -/
theorem isBigO_card_twoOptNeighborhood (σ : ∀ n : ℕ, Equiv.Perm (Fin n)) :
    (fun n : ℕ ↦ ((twoOptNeighborhood (σ n)).card : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  rw [isBigO_iff]
  refine ⟨1, Filter.Eventually.of_forall fun n ↦ ?_⟩
  have hle : ((twoOptNeighborhood (σ n)).card : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast card_twoOptNeighborhood_le_sq (σ n)
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  exact hle

end TwoOptReverse

end Papers.arxiv_2403_18091
