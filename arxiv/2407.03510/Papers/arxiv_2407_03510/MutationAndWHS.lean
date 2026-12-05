module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Kuznetsov, Nikolay Poluyanenko,
   Emanuele Frontoni, Marco Arnesano, Oleksii Smirnov, "Evolutionary Approach to S-box
   Generation: Optimizing Nonlinear Substitutions in Symmetric Ciphers", arXiv:2407.03510,
   https://arxiv.org/abs/2407.03510. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2407_03510.CryptographicProperties

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Search Space, Crossover, Swap Mutation, Fisher-Yates Uniformity, and WHS Landscape

Formalizes the combinatorial, probabilistic, and analytic theory behind the evolutionary S-box
search of `arXiv:2407.03510` (Sections 1, 3.3, 4.1, 4.2, and 4.3, `paper.md:27, 191-202, 242,
248-271`), reusing `CslibFrontier.Probability.PMF.Uniform`.

## Main definitions

- `Papers.arxiv_2407_03510.twoPointCrossover`: two-point segment-exchange crossover
  (`paper.md:191-199`).
- `Papers.arxiv_2407_03510.applySwapSeq`: iterated application of a list of swap mutations.
- `Papers.arxiv_2407_03510.fisherYatesPMF`, `Papers.arxiv_2407_03510.fisherYatesSBoxPMF`:
  probabilistic Fisher-Yates permutation generator (`paper.md:242`).

## Main results

- `Papers.arxiv_2407_03510.card_bijective_sbox` and
  `Papers.arxiv_2407_03510.card_bijective_sbox_eight_bounds`: the space of bijective `n × n`
  S-boxes has cardinality `(2 ^ n)!`, with `10 ^ 506 < (2 ^ 8)! < 10 ^ 507` (`paper.md:27`).
- `Papers.arxiv_2407_03510.bijective_twoPointCrossover_fst_iff` and
  `Papers.arxiv_2407_03510.twoPointCrossover_not_always_bijective`: exact bijectivity
  criterion and counterexample for naive two-point segment splicing (`paper.md:191-199`).
- `Papers.arxiv_2407_03510.swapMutate_bijective_iff`,
  `Papers.arxiv_2407_03510.swapMutate_isBalanced_iff`, and
  `Papers.arxiv_2407_03510.exists_swapSeq_eq_of_bijective`: swap mutations preserve
  bijectivity and balancedness and act transitively on all bijective `n × n` S-boxes
  (`paper.md:248-257`).
- `Papers.arxiv_2407_03510.walshHadamard_swapMutate_sub`,
  `Papers.arxiv_2407_03510.walshHadamard_swapMutate_sub_mem`, and
  `Papers.arxiv_2407_03510.abs_nonlinearity_swapMutate_sub_le`: exact factored Walsh-Hadamard
  swap-delta identity showing `ΔWHT ∈ {-4, 0, 4}` and `|NL(S') - NL(S)| ≤ 2`.
- `Papers.arxiv_2407_03510.fisherYatesPMF_eq_uniform` and
  `Papers.arxiv_2407_03510.fisherYatesSBoxPMF_eq_uniform`: Fisher-Yates initialization
  generates the exact uniform distribution over all `(2 ^ n)!` bijective S-boxes (`paper.md:242`).
- `Papers.arxiv_2407_03510.whsObjective_zero_two`,
  `Papers.arxiv_2407_03510.nonlinearity_ge_of_whsObjective`,
  `Papers.arxiv_2407_03510.whsObjective_le_parseval_bound`,
  `Papers.arxiv_2407_03510.whsObjective_ge_bent_bound`,
  `Papers.arxiv_2407_03510.whsObjective_ge_balanced_bound`,
  `Papers.arxiv_2407_03510.tendsto_whsObjective_rpow_inv`,
  `Papers.arxiv_2407_03510.whsObjective_symm`, and
  `Papers.arxiv_2407_03510.whsObjective_swap_indices`: complete analytic theory of the WHS
  objective function (`paper.md:258-271`).
-/

public section

namespace Papers.arxiv_2407_03510

open Finset Filter Topology

/-! ### 1. Search Space Cardinality (`paper.md:27`) -/

/-- The search space of bijective `n × n` S-boxes has cardinality `(2 ^ n)!` (`paper.md:27`). -/
theorem card_bijective_sbox (n : ℕ) :
    Fintype.card (Equiv.Perm (Fin n → ZMod 2)) = (2 ^ n).factorial := by
  rw [Fintype.card_perm, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- For `8 × 8` S-boxes, `(2 ^ 8)!` lies strictly between `10 ^ 506` and `10 ^ 507`
(`paper.md:27`: "estimated at `2^8!` (approximately `10^506`)"). -/
theorem card_bijective_sbox_eight_bounds :
    10 ^ 506 < Fintype.card (Equiv.Perm (Fin 8 → ZMod 2)) ∧
      Fintype.card (Equiv.Perm (Fin 8 → ZMod 2)) < 10 ^ 507 := by
  rw [card_bijective_sbox]
  have hfac : (2 ^ 8).factorial =
      (∏ k ∈ Finset.Ico 1 65, k) * (∏ k ∈ Finset.Ico 65 129, k) *
        (∏ k ∈ Finset.Ico 129 193, k) * (∏ k ∈ Finset.Ico 193 257, k) := by
    have h1 := Finset.prod_Ico_id_eq_factorial 256
    rw [show 2 ^ 8 = 256 by decide, ← h1]
    rw [Finset.prod_Ico_consecutive (f := fun k : ℕ ↦ k)
        (by decide : 1 ≤ 65) (by decide : 65 ≤ 129),
      Finset.prod_Ico_consecutive (f := fun k : ℕ ↦ k)
        (by decide : 1 ≤ 129) (by decide : 129 ≤ 193),
      Finset.prod_Ico_consecutive (f := fun k : ℕ ↦ k)
        (by decide : 1 ≤ 193) (by decide : 193 ≤ 257)]
  have hp1_lo : 1268 * 10 ^ 86 < ∏ k ∈ Finset.Ico 1 65, k := by decide
  have hp1_hi : ∏ k ∈ Finset.Ico 1 65, k < 1269 * 10 ^ 86 := by decide
  have hp2_lo : 3039 * 10 ^ 123 < ∏ k ∈ Finset.Ico 65 129, k := by decide
  have hp2_hi : ∏ k ∈ Finset.Ico 65 129, k < 3040 * 10 ^ 123 := by decide
  have hp3_lo : 9205 * 10 ^ 137 < ∏ k ∈ Finset.Ico 129 193, k := by decide
  have hp3_hi : ∏ k ∈ Finset.Ico 129 193, k < 9206 * 10 ^ 137 := by decide
  have hp4_lo : 2416 * 10 ^ 147 < ∏ k ∈ Finset.Ico 193 257, k := by decide
  have hp4_hi : ∏ k ∈ Finset.Ico 193 257, k < 2417 * 10 ^ 147 := by decide
  have h10_506 : 10 ^ 506 = 10 ^ 13 * (10 ^ 86 * 10 ^ 123 * 10 ^ 137 * 10 ^ 147) := by
    simp only [← pow_add]
  have h10_507 : 10 ^ 507 = 10 ^ 14 * (10 ^ 86 * 10 ^ 123 * 10 ^ 137 * 10 ^ 147) := by
    simp only [← pow_add]
  have hlo_coeff : 10 ^ 13 ≤ 1268 * 3039 * 9205 * 2416 := by decide
  have hhi_coeff : 1269 * 3040 * 9206 * 2417 ≤ 10 ^ 14 := by decide
  rw [hfac]
  constructor
  · have hmul_lo :
        (1268 * 10 ^ 86) * (3039 * 10 ^ 123) * (9205 * 10 ^ 137) * (2416 * 10 ^ 147) <
          (∏ k ∈ Finset.Ico 1 65, k) * (∏ k ∈ Finset.Ico 65 129, k) *
            (∏ k ∈ Finset.Ico 129 193, k) * (∏ k ∈ Finset.Ico 193 257, k) := by
      gcongr
    have hlhs :
        (1268 * 10 ^ 86) * (3039 * 10 ^ 123) * (9205 * 10 ^ 137) * (2416 * 10 ^ 147) =
          (1268 * 3039 * 9205 * 2416) * (10 ^ 86 * 10 ^ 123 * 10 ^ 137 * 10 ^ 147) := by ring
    rw [h10_506]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hlo_coeff) (hlhs ▸ hmul_lo)
  · have hmul_hi :
        (∏ k ∈ Finset.Ico 1 65, k) * (∏ k ∈ Finset.Ico 65 129, k) *
            (∏ k ∈ Finset.Ico 129 193, k) * (∏ k ∈ Finset.Ico 193 257, k) <
          (1269 * 10 ^ 86) * (3040 * 10 ^ 123) * (9206 * 10 ^ 137) * (2417 * 10 ^ 147) := by
      gcongr
    have hrhs :
        (1269 * 10 ^ 86) * (3040 * 10 ^ 123) * (9206 * 10 ^ 137) * (2417 * 10 ^ 147) =
          (1269 * 3040 * 9206 * 2417) * (10 ^ 86 * 10 ^ 123 * 10 ^ 137 * 10 ^ 147) := by ring
    rw [h10_507]
    exact lt_of_lt_of_le (hrhs ▸ hmul_hi) (Nat.mul_le_mul_right _ hhi_coeff)

/-! ### 2. Two-Point Segment Crossover (`paper.md:191-199`) -/

/-- Two-point segment crossover exchanging entries in the index window `[k, l)` between two parent
tables `P₁, P₂ : Fin N → α` (`paper.md:191-199`). -/
def twoPointCrossover {α : Type*} {N : ℕ} (P₁ P₂ : Fin N → α) (k l : ℕ) :
    (Fin N → α) × (Fin N → α) :=
  (fun i ↦ if k ≤ i.val ∧ i.val < l then P₂ i else P₁ i,
   fun i ↦ if k ≤ i.val ∧ i.val < l then P₁ i else P₂ i)

/-- Exact evaluation of the first offspring of `twoPointCrossover`. -/
@[simp]
theorem twoPointCrossover_fst_apply {α : Type*} {N : ℕ} (P₁ P₂ : Fin N → α) (k l : ℕ)
    (i : Fin N) :
    (twoPointCrossover P₁ P₂ k l).1 i = if k ≤ i.val ∧ i.val < l then P₂ i else P₁ i := by rfl

/-- Exact evaluation of the second offspring of `twoPointCrossover`. -/
@[simp]
theorem twoPointCrossover_snd_apply {α : Type*} {N : ℕ} (P₁ P₂ : Fin N → α) (k l : ℕ)
    (i : Fin N) :
    (twoPointCrossover P₁ P₂ k l).2 i = if k ≤ i.val ∧ i.val < l then P₁ i else P₂ i := by rfl

/-- Exact characterization of when naive two-point segment splicing (`paper.md:191-199`) preserves
bijectivity: for bijective parents `P₁, P₂ : Fin N → α`, the first offspring is bijective if and
only if `P₁` and `P₂` have identical image sets on the spliced segment `[k, l)`. -/
theorem bijective_twoPointCrossover_fst_iff {α : Type*} [DecidableEq α] {N : ℕ}
    {P₁ P₂ : Fin N → α} (h₁ : Function.Bijective P₁) (h₂ : Function.Bijective P₂) (k l : ℕ) :
    Function.Bijective (twoPointCrossover P₁ P₂ k l).1 ↔
      (Finset.univ.filter fun i : Fin N ↦ k ≤ i.val ∧ i.val < l).image P₁ =
        (Finset.univ.filter fun i : Fin N ↦ k ≤ i.val ∧ i.val < l).image P₂ := by
  let I : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ k ≤ i.val ∧ i.val < l
  have hfin : Fintype α := Fintype.ofEquiv (Fin N) (Equiv.ofBijective P₁ h₁)
  constructor
  · intro hbij
    have hsub : I.image P₂ ⊆ I.image P₁ := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, hiI, rfl⟩
      obtain ⟨j, hj⟩ := h₁.surjective (P₂ i)
      have hjI : j ∈ I := by
        by_contra hjNotI
        have hi_cond : k ≤ i.val ∧ i.val < l := (Finset.mem_filter.mp hiI).2
        have hj_cond : ¬ (k ≤ j.val ∧ j.val < l) := fun hc ↦
          hjNotI (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hc⟩)
        have hEq : (twoPointCrossover P₁ P₂ k l).1 i = (twoPointCrossover P₁ P₂ k l).1 j := by
          rw [twoPointCrossover_fst_apply, twoPointCrossover_fst_apply,
            ite_eq_left hi_cond, ite_eq_right hj_cond]
          exact hj.symm
        have hij : i = j := hbij.injective hEq
        exact hjNotI (hij ▸ hiI)
      exact Finset.mem_image.mpr ⟨j, hjI, hj⟩
    have hcard : (I.image P₂).card = (I.image P₁).card := by
      rw [Finset.card_image_of_injective I h₂.injective,
        Finset.card_image_of_injective I h₁.injective]
    exact (Finset.eq_of_subset_of_card_le hsub hcard.ge).symm
  · intro himg
    have hsurj : Function.Surjective (twoPointCrossover P₁ P₂ k l).1 := by
      intro y
      obtain ⟨j, rfl⟩ := h₁.surjective y
      by_cases hj : k ≤ j.val ∧ j.val < l
      · have hmem : P₁ j ∈ I.image P₂ := by
          rw [← himg]
          exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩
        rcases Finset.mem_image.mp hmem with ⟨i, hiI, hiEq⟩
        refine ⟨i, ?_⟩
        rw [twoPointCrossover_fst_apply, ite_eq_left (Finset.mem_filter.mp hiI).2, hiEq]
      · refine ⟨j, ?_⟩
        rw [twoPointCrossover_fst_apply, ite_eq_right hj]
    have hcard_eq : Fintype.card (Fin N) = Fintype.card α :=
      Fintype.card_congr (Equiv.ofBijective P₁ h₁)
    have hinj : Function.Injective (twoPointCrossover P₁ P₂ k l).1 :=
      (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard_eq⟩ |>.injective
    exact ⟨hinj, hsurj⟩

/-- Concrete counterexample showing naive two-point segment exchange does not automatically
preserve bijectivity (`P₁ = id`, `P₂ = swap 0 1` on `Fin 4` with `[k, l) = [1, 2)`). -/
theorem twoPointCrossover_not_always_bijective :
    ∃ (P₁ P₂ : Fin 4 → Fin 4),
      Function.Bijective P₁ ∧ Function.Bijective P₂ ∧
        ¬ Function.Bijective (twoPointCrossover P₁ P₂ 1 2).1 := by
  refine ⟨id, Equiv.swap (0 : Fin 4) 1, Function.bijective_id, (Equiv.swap (0 : Fin 4) 1).bijective,
    fun hbij ↦ ?_⟩
  have h01 : (twoPointCrossover (id : Fin 4 → Fin 4) (Equiv.swap (0 : Fin 4) 1) 1 2).1 0 =
      (twoPointCrossover (id : Fin 4 → Fin 4) (Equiv.swap (0 : Fin 4) 1) 1 2).1 1 := by
    decide
  have h0eq1 : (0 : Fin 4) = 1 := hbij.injective h01
  exact (by decide : (0 : Fin 4) ≠ 1) h0eq1

/-! ### 3. Swap Mutation Invariants, Transitivity, and Exact Walsh-Hadamard Delta -/

/-- Applying `swapMutate S i j` twice with the same indices restores `S`. -/
@[simp]
theorem swapMutate_involutive {n m : ℕ} (S : SBox n m) (i j : Fin n → ZMod 2) :
    swapMutate (swapMutate S i j) i j = S := by
  ext x k
  simp [swapMutate_eq_comp]

/-- `swapMutate S i j` is symmetric in `i` and `j`. -/
theorem swapMutate_comm {n m : ℕ} (S : SBox n m) (i j : Fin n → ZMod 2) :
    swapMutate S i j = swapMutate S j i := by
  rw [swapMutate_eq_comp, swapMutate_eq_comp, Equiv.swap_comm]

/-- Swapping an index with itself leaves `S` unchanged. -/
@[simp]
theorem swapMutate_self {n m : ℕ} (S : SBox n m) (i : Fin n → ZMod 2) :
    swapMutate S i i = S := by
  rw [swapMutate_eq_comp, Equiv.swap_self]
  rfl

/-- Swap mutation preserves bijectivity (`paper.md:248-257`). -/
theorem swapMutate_bijective_iff {n : ℕ} (S : SBox n n) (i j : Fin n → ZMod 2) :
    Function.Bijective (swapMutate S i j) ↔ Function.Bijective S := by
  rw [swapMutate_eq_comp]
  exact ⟨fun h ↦ by
      have hcomp := h.comp (Equiv.swap i j).bijective
      have hid : (S ∘ Equiv.swap i j) ∘ Equiv.swap i j = S := by
        ext x k; simp
      rwa [hid] at hcomp,
    fun h ↦ h.comp (Equiv.swap i j).bijective⟩

/-- Swap mutation preserves balancedness for arbitrary `n × m` S-boxes. -/
theorem swapMutate_isBalanced_iff {n m : ℕ} (S : SBox n m) (i j : Fin n → ZMod 2) :
    IsBalanced (swapMutate S i j) ↔ IsBalanced S := by
  have hcard : ∀ y : Fin m → ZMod 2,
      (Finset.univ.filter fun x ↦ swapMutate S i j x = y).card =
        (Finset.univ.filter fun x ↦ S x = y).card := by
    intro y
    refine Finset.card_bij (fun x _ ↦ Equiv.swap i j x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapMutate_eq_comp,
        Function.comp_apply] at hx ⊢
      exact hx
    · intro x₁ _ x₂ _ h
      exact (Equiv.swap i j).injective h
    · intro x hx
      refine ⟨Equiv.swap i j x, ?_, Equiv.swap_apply_self i j x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapMutate_eq_comp,
        Function.comp_apply, Equiv.swap_apply_self] at hx ⊢
      exact hx
  simp only [isBalanced_iff, hcard]

/-- Iterated application of a sequence of swap mutations. -/
def applySwapSeq {n m : ℕ} (S : SBox n m) :
    List ((Fin n → ZMod 2) × (Fin n → ZMod 2)) → SBox n m
  | [] => S
  | (i, j) :: rest => applySwapSeq (swapMutate S i j) rest

/-- `applySwapSeq` on the empty list returns `S`. -/
@[simp]
theorem applySwapSeq_nil {n m : ℕ} (S : SBox n m) : applySwapSeq S [] = S := by rfl

/-- `applySwapSeq` on a cons list applies the head swap then the tail. -/
@[simp]
theorem applySwapSeq_cons {n m : ℕ} (S : SBox n m) (p : (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (rest : List ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :
    applySwapSeq S (p :: rest) = applySwapSeq (swapMutate S p.1 p.2) rest := by rfl

/-- `applySwapSeq` distributes over list concatenation. -/
theorem applySwapSeq_append {n m : ℕ} (S : SBox n m)
    (l₁ l₂ : List ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :
    applySwapSeq S (l₁ ++ l₂) = applySwapSeq (applySwapSeq S l₁) l₂ := by
  induction l₁ generalizing S with
  | nil => simp
  | cons p rest ih => simp [ih]

/-- Transitivity / connectedness of the swap-mutation neighborhood graph on all bijective `n × n`
S-boxes: any bijective `S₂` is reachable from any bijective `S₁` via a finite sequence of swap
mutations. -/
theorem exists_swapSeq_eq_of_bijective {n : ℕ} {S₁ S₂ : SBox n n}
    (h₁ : Function.Bijective S₁) (h₂ : Function.Bijective S₂) :
    ∃ swaps : List ((Fin n → ZMod 2) × (Fin n → ZMod 2)), applySwapSeq S₁ swaps = S₂ := by
  let e : Equiv.Perm (Fin n → ZMod 2) :=
    (Equiv.ofBijective S₂ h₂).trans (Equiv.ofBijective S₁ h₁).symm
  have hcomp : S₁ ∘ e = S₂ := by
    ext x k
    change S₁ ((Equiv.ofBijective S₁ h₁).symm (Equiv.ofBijective S₂ h₂ x)) k = S₂ x k
    have hinv := (Equiv.ofBijective S₁ h₁).apply_symm_apply (S₂ x)
    exact congrFun hinv k
  suffices ∀ (π : Equiv.Perm (Fin n → ZMod 2)),
      ∃ swaps : List ((Fin n → ZMod 2) × (Fin n → ZMod 2)), applySwapSeq S₁ swaps = S₁ ∘ π by
    obtain ⟨swaps, hswaps⟩ := this e
    exact ⟨swaps, hswaps.trans hcomp⟩
  intro π
  induction π using Equiv.Perm.swap_induction_on' with
  | one =>
    exact ⟨[], by rfl⟩
  | mul_swap f x y _ ih =>
    obtain ⟨swaps, hswaps⟩ := ih
    refine ⟨swaps ++ [(x, y)], ?_⟩
    rw [applySwapSeq_append, hswaps, applySwapSeq_cons, applySwapSeq_nil, swapMutate_eq_comp]
    rfl

/-- **Exact Walsh-Hadamard Swap-Delta Identity**: swapping entries `i` and `j` of an S-box shifts
every Walsh-Hadamard coefficient `WHT_S(b, a)` by the exact factored product
`((-1)^{b · S(j)} - (-1)^{b · S(i)}) * ((-1)^{a · i} - (-1)^{a · j})`. -/
theorem walshHadamard_swapMutate_sub {n m : ℕ} (S : SBox n m) (i j : Fin n → ZMod 2)
    (b : Fin m → ZMod 2) (a : Fin n → ZMod 2) :
    walshHadamard (swapMutate S i j) b a - walshHadamard S b a =
      ((-1 : ℤ) ^ (b ⬝ᵥ S j).val - (-1 : ℤ) ^ (b ⬝ᵥ S i).val) *
        ((-1 : ℤ) ^ (a ⬝ᵥ i).val - (-1 : ℤ) ^ (a ⬝ᵥ j).val) := by
  have hpow_add : ∀ u v : ZMod 2,
      (-1 : ℤ) ^ (u + v).val = (-1 : ℤ) ^ u.val * (-1 : ℤ) ^ v.val := fun u v ↦ by
    rcases zmod2_eq_zero_or_one u with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one v with rfl | rfl <;> decide
  by_cases hij : i = j
  · subst hij
    simp
  · rw [walshHadamard_eq_sum, walshHadamard_eq_sum, ← Finset.sum_sub_distrib]
    have hsub :
        ∑ x : Fin n → ZMod 2,
            ((-1 : ℤ) ^ (b ⬝ᵥ swapMutate S i j x + a ⬝ᵥ x).val -
              (-1 : ℤ) ^ (b ⬝ᵥ S x + a ⬝ᵥ x).val) =
          ∑ x ∈ ({i, j} : Finset (Fin n → ZMod 2)),
            ((-1 : ℤ) ^ (b ⬝ᵥ swapMutate S i j x + a ⬝ᵥ x).val -
              (-1 : ℤ) ^ (b ⬝ᵥ S x + a ⬝ᵥ x).val) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [swapMutate_apply_of_ne S hx.1 hx.2, sub_self]
    rw [hsub, Finset.sum_pair hij, swapMutate_apply_left, swapMutate_apply_right,
      hpow_add, hpow_add, hpow_add, hpow_add]
    ring

/-- Every Walsh-Hadamard coefficient changes by `-4`, `0`, or `4` under a single swap mutation. -/
theorem walshHadamard_swapMutate_sub_mem {n m : ℕ} (S : SBox n m) (i j : Fin n → ZMod 2)
    (b : Fin m → ZMod 2) (a : Fin n → ZMod 2) :
    walshHadamard (swapMutate S i j) b a - walshHadamard S b a = -4 ∨
      walshHadamard (swapMutate S i j) b a - walshHadamard S b a = 0 ∨
      walshHadamard (swapMutate S i j) b a - walshHadamard S b a = 4 := by
  rw [walshHadamard_swapMutate_sub]
  rcases zmod2_eq_zero_or_one (b ⬝ᵥ S j) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (b ⬝ᵥ S i) with h2 | h2 <;>
    rcases zmod2_eq_zero_or_one (a ⬝ᵥ i) with h3 | h3 <;>
    rcases zmod2_eq_zero_or_one (a ⬝ᵥ j) with h4 | h4 <;>
    rw [h1, h2, h3, h4] <;> decide

/-- A single swap mutation changes each Walsh-Hadamard coefficient by at most `4`. -/
theorem abs_walshHadamard_swapMutate_sub_le {n m : ℕ} (S : SBox n m) (i j : Fin n → ZMod 2)
    (b : Fin m → ZMod 2) (a : Fin n → ZMod 2) :
    |walshHadamard (swapMutate S i j) b a - walshHadamard S b a| ≤ 4 := by
  rcases walshHadamard_swapMutate_sub_mem S i j b a with h | h | h <;> rw [h] <;> decide

/-- **Swap-Mutation Nonlinearity Lipschitz Bound**: a single swap mutation can change the S-box
nonlinearity `NL(S)` by at most `2`. -/
theorem abs_nonlinearity_swapMutate_sub_le {n m : ℕ} (S : SBox n m) (i j : Fin n → ZMod 2) :
    |nonlinearity (swapMutate S i j) - nonlinearity S| ≤ 2 := by
  have hmax_le : ∀ (T : SBox n m),
      maxAbsWalsh (swapMutate T i j) ≤ maxAbsWalsh T + 4 := by
    intro T
    rw [maxAbsWalsh_le_iff]
    intro b hb a
    have hdelta := abs_walshHadamard_swapMutate_sub_le T i j b a
    have htri : |walshHadamard (swapMutate T i j) b a| ≤ |walshHadamard T b a| + 4 := by
      have h1 := abs_sub_abs_le_abs_sub (walshHadamard (swapMutate T i j) b a) (walshHadamard T b a)
      linarith
    have hnat : ((walshHadamard (swapMutate T i j) b a).natAbs : ℤ) ≤
        ((walshHadamard T b a).natAbs : ℤ) + 4 := by
      simpa [Int.natCast_natAbs] using htri
    have hleT : (walshHadamard T b a).natAbs ≤ maxAbsWalsh T :=
      walshHadamard_natAbs_le_maxAbsWalsh T hb a
    omega
  have h1 : (maxAbsWalsh (swapMutate S i j) : ℝ) ≤ (maxAbsWalsh S : ℝ) + 4 := by
    exact_mod_cast hmax_le S
  have h2 : (maxAbsWalsh S : ℝ) ≤ (maxAbsWalsh (swapMutate S i j) : ℝ) + 4 := by
    have h := hmax_le (swapMutate S i j)
    rw [swapMutate_involutive] at h
    exact_mod_cast h
  rw [nonlinearity_eq_sub, nonlinearity_eq_sub, abs_le]
  constructor <;> linarith

/-! ### 4. Fisher-Yates Shuffle Uniformity (`paper.md:242`) -/

/-- Probabilistic Fisher-Yates shuffle on `Fin N`, inductively drawing a uniform swap position
`j ∈ Fin (k + 1)` and composing with an independently shuffled permutation on `Fin k`
(`paper.md:242`). -/
noncomputable def fisherYatesPMF : (N : ℕ) → PMF (Equiv.Perm (Fin N))
  | 0 => PMF.pure 1
  | k + 1 =>
      (Cslib.Probability.PMF.uniformOfFintype (Fin (k + 1))).bind fun j ↦
        (fisherYatesPMF k).map fun π ↦ Equiv.Perm.decomposeFin.symm (j, π)

/-- Pushing forward a uniform PMF along an equivalence gives the uniform PMF on the target. -/
private theorem uniformOfFintype_map_equiv_aux {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (e : α ≃ β) :
    (Cslib.Probability.PMF.uniformOfFintype α).map e =
      Cslib.Probability.PMF.uniformOfFintype β := by
  ext b
  rw [PMF.map_apply, Cslib.Probability.PMF.uniformOfFintype_apply,
    tsum_eq_single (e.symm b) (fun a ha ↦ by
      have hne : b ≠ e a := fun h ↦ ha (e.symm_apply_eq.mpr h).symm
      simp [hne])]
  simp [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_congr e]

/-- **Fisher-Yates Uniformity Theorem (`paper.md:242`)**: `fisherYatesPMF N` equals the exact
uniform distribution `Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin N))`. -/
theorem fisherYatesPMF_eq_uniform (N : ℕ) :
    fisherYatesPMF N = Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin N)) := by
  induction N with
  | zero =>
    ext σ
    have hσ : σ = 1 := Subsingleton.elim σ 1
    subst hσ
    simp [fisherYatesPMF, Cslib.Probability.PMF.uniformOfFintype]
  | succ k ih =>
    change ((Cslib.Probability.PMF.uniformOfFintype (Fin (k + 1))).bind fun j ↦
      (fisherYatesPMF k).map fun π ↦ Equiv.Perm.decomposeFin.symm (j, π)) = _
    rw [ih, Cslib.Probability.PMF.uniformOfFintype_bind_map]
    exact uniformOfFintype_map_equiv_aux Equiv.Perm.decomposeFin.symm

/-- Fisher-Yates initialization on bijective `n × n` S-boxes, transported along the canonical
enumeration `Fin (2 ^ n) ≃ (Fin n → ZMod 2)` (`paper.md:242`). -/
noncomputable def fisherYatesSBoxPMF (n : ℕ) : PMF (Equiv.Perm (Fin n → ZMod 2)) :=
  (fisherYatesPMF (2 ^ n)).map
    (Equiv.permCongr
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin])).symm)

/-- Fisher-Yates initialization generates the exact uniform distribution over all `(2 ^ n)!`
bijective `n × n` S-boxes (`paper.md:242`). -/
theorem fisherYatesSBoxPMF_eq_uniform (n : ℕ) :
    fisherYatesSBoxPMF n =
      Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n → ZMod 2)) := by
  rw [fisherYatesSBoxPMF, fisherYatesPMF_eq_uniform]
  exact uniformOfFintype_map_equiv_aux _

/-! ### 5. WHS Objective Function Analysis (`paper.md:258-271`) -/

/-- The WHS objective function is always nonnegative. -/
theorem whsObjective_nonneg {n m : ℕ} (S : SBox n m) (X R : ℝ) :
    0 ≤ whsObjective S X R := by
  rw [whsObjective_eq_sum]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) R

/-- **Parseval Constancy at `(X = 0, R = 2)`**: `WHS(S; 0, 2) = (2^m - 1) * 2^{2n}` is independent
of the S-box `S`, explaining why `R > 2` (such as `R = 12` in `paper.md:270`) is required to
distinguish S-boxes by nonlinearity. -/
theorem whsObjective_zero_two {n m : ℕ} (S : SBox n m) :
    whsObjective S 0 2 = ((2 ^ m - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * n) := by
  rw [whsObjective_eq_sum]
  have hinner : ∀ b : Fin m → ZMod 2,
      ∑ a : Fin n → ZMod 2, |(|(walshHadamard S b a : ℝ)| - 0)| ^ (2 : ℝ) = (2 : ℝ) ^ (2 * n) := by
    intro b
    have hterm : ∀ a : Fin n → ZMod 2,
        |(|(walshHadamard S b a : ℝ)| - 0)| ^ (2 : ℝ) = (walshHadamard S b a : ℝ) ^ 2 := by
      intro a
      rw [sub_zero, abs_abs, show (2 : ℝ) = (2 : ℕ) from by norm_num, Real.rpow_natCast, sq_abs]
    simp_rw [hterm]
    exact sum_walshHadamard_sq_real S b
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]

/-- The `R`-th power of `maxAbsWalsh S` is bounded above by `WHS(S; 0, R)` for `1 ≤ m`. -/
theorem maxAbsWalsh_rpow_le_whsObjective {n m : ℕ} (hm : 1 ≤ m) (S : SBox n m) (R : ℝ) :
    (maxAbsWalsh S : ℝ) ^ R ≤ whsObjective S 0 R := by
  obtain ⟨b, hb, a, hmax⟩ := exists_walshHadamard_natAbs_eq_maxAbsWalsh hm S
  rw [whsObjective_eq_sum]
  have hb_mem : b ∈ Finset.univ.erase (0 : Fin m → ZMod 2) :=
    Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩
  have hsingle_b :
      ∑ a' : Fin n → ZMod 2, |(|(walshHadamard S b a' : ℝ)| - 0)| ^ R ≤
        ∑ b' ∈ Finset.univ.erase (0 : Fin m → ZMod 2),
          ∑ a' : Fin n → ZMod 2, |(|(walshHadamard S b' a' : ℝ)| - 0)| ^ R :=
    Finset.single_le_sum
      (f := fun b' ↦ ∑ a' : Fin n → ZMod 2, |(|(walshHadamard S b' a' : ℝ)| - 0)| ^ R)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) R)
      hb_mem
  have hsingle_a :
      |(|(walshHadamard S b a : ℝ)| - 0)| ^ R ≤
        ∑ a' : Fin n → ZMod 2, |(|(walshHadamard S b a' : ℝ)| - 0)| ^ R :=
    Finset.single_le_sum
      (f := fun a' ↦ |(|(walshHadamard S b a' : ℝ)| - 0)| ^ R)
      (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) R)
      (Finset.mem_univ a)
  have hterm : |(|(walshHadamard S b a : ℝ)| - 0)| ^ R = (maxAbsWalsh S : ℝ) ^ R := by
    rw [sub_zero, abs_abs, ← hmax]
    have hnat : |(walshHadamard S b a : ℝ)| = ((walshHadamard S b a).natAbs : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [hnat]
  exact hterm ▸ hsingle_a.trans hsingle_b

/-- Quantitative nonlinearity lower bound in terms of the WHS cost function (`R > 0`):
minimizing `WHS(S; 0, R)` directly drives `NL(S)` upward. -/
theorem nonlinearity_ge_of_whsObjective {n m : ℕ} (hm : 1 ≤ m) (S : SBox n m) {R : ℝ}
    (hR : 0 < R) :
    (2 : ℝ) ^ (n - 1) - (whsObjective S 0 R) ^ (1 / R) / 2 ≤ nonlinearity S := by
  have h1 := maxAbsWalsh_rpow_le_whsObjective hm S R
  have hinv_pos : 0 ≤ 1 / R := by positivity
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) R) h1 hinv_pos
  rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hR.ne', Real.rpow_one] at h2
  rw [nonlinearity_eq_sub]
  linarith

/-- Parseval-sharpened upper bound on `WHS(S; 0, R)` for `R ≥ 2`:
`WHS(S; 0, R) ≤ M(S)^{R - 2} * (2^m - 1) * 2^{2n}`. -/
theorem whsObjective_le_parseval_bound {n m : ℕ} (S : SBox n m) {R : ℝ} (hR : 2 ≤ R) :
    whsObjective S 0 R ≤
      (maxAbsWalsh S : ℝ) ^ (R - 2) * ((2 ^ m - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * n) := by
  rw [whsObjective_eq_sum]
  have hinner : ∀ b ∈ Finset.univ.erase (0 : Fin m → ZMod 2),
      ∑ a : Fin n → ZMod 2, |(|(walshHadamard S b a : ℝ)| - 0)| ^ R ≤
        (maxAbsWalsh S : ℝ) ^ (R - 2) * (2 : ℝ) ^ (2 * n) := by
    intro b hb
    have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
    rw [← sum_walshHadamard_sq_real S b, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [sub_zero, abs_abs]
    by_cases hW : (walshHadamard S b a : ℝ) = 0
    · rw [hW, abs_zero, Real.zero_rpow (by linarith), zero_pow (by decide), mul_zero]
    · have habs_pos : 0 < |(walshHadamard S b a : ℝ)| := abs_pos.mpr hW
      have hsplit : |(walshHadamard S b a : ℝ)| ^ R =
          |(walshHadamard S b a : ℝ)| ^ (R - 2) * (walshHadamard S b a : ℝ) ^ 2 := by
        rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_add habs_pos]
        congr 1
        norm_num
      rw [hsplit]
      have hleM : |(walshHadamard S b a : ℝ)| ≤ (maxAbsWalsh S : ℝ) := by
        have hnat := walshHadamard_natAbs_le_maxAbsWalsh S hb0 a
        have hcast : ((walshHadamard S b a).natAbs : ℝ) ≤ (maxAbsWalsh S : ℝ) := by
          exact_mod_cast hnat
        rwa [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs] at hcast
      have hpow_le : |(walshHadamard S b a : ℝ)| ^ (R - 2) ≤ (maxAbsWalsh S : ℝ) ^ (R - 2) :=
        Real.rpow_le_rpow habs_pos.le hleM (by linarith)
      exact mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)
  calc
    ∑ b ∈ Finset.univ.erase (0 : Fin m → ZMod 2),
        ∑ a : Fin n → ZMod 2, |(|(walshHadamard S b a : ℝ)| - 0)| ^ R
        ≤ ∑ _b ∈ Finset.univ.erase (0 : Fin m → ZMod 2),
            (maxAbsWalsh S : ℝ) ^ (R - 2) * (2 : ℝ) ^ (2 * n) := Finset.sum_le_sum hinner
    _ = ((2 ^ m - 1 : ℕ) : ℝ) * ((maxAbsWalsh S : ℝ) ^ (R - 2) * (2 : ℝ) ^ (2 * n)) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
    _ = (maxAbsWalsh S : ℝ) ^ (R - 2) * ((2 ^ m - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * n) := by ring

/-- **Global Bent Lower Bound for WHS (`R ≥ 2`)**: by Parseval's identity and convexity of
`t ↦ t^{R/2}`, every `n × m` S-box satisfies
`(2^m - 1) * 2^{n * (1 + R / 2)} ≤ WHS(S; 0, R)`. -/
theorem whsObjective_ge_bent_bound {n m : ℕ} (S : SBox n m) {R : ℝ} (hR : 2 ≤ R) :
    ((2 ^ m - 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (1 + R / 2)) ≤ whsObjective S 0 R := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ (R / 2)) :=
    convexOn_rpow (by linarith)
  have hinner : ∀ b : Fin m → ZMod 2,
      (2 : ℝ) ^ ((n : ℝ) * (1 + R / 2)) ≤
        ∑ a : Fin n → ZMod 2, |(|(walshHadamard S b a : ℝ)| - 0)| ^ R := by
    intro b
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hw_sum : ∑ _a : Fin n → ZMod 2, ((2 : ℝ) ^ n)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ h2pos.ne']
    have hjensen := hconv.map_sum_le (t := Finset.univ)
      (w := fun _ : Fin n → ZMod 2 ↦ ((2 : ℝ) ^ n)⁻¹)
      (p := fun a : Fin n → ZMod 2 ↦ (walshHadamard S b a : ℝ) ^ 2)
      (fun _ _ ↦ inv_nonneg.mpr h2pos.le) hw_sum (fun _ _ ↦ sq_nonneg _)
    have hlhs :
        (∑ a : Fin n → ZMod 2, ((2 : ℝ) ^ n)⁻¹ • (walshHadamard S b a : ℝ) ^ 2) = (2 : ℝ) ^ n := by
      simp only [smul_eq_mul]
      rw [← Finset.mul_sum, sum_walshHadamard_sq_real S b, two_mul, pow_add,
        inv_mul_cancel_left₀ h2pos.ne']
    have hrhs :
        (∑ a : Fin n → ZMod 2, ((2 : ℝ) ^ n)⁻¹ • ((walshHadamard S b a : ℝ) ^ 2) ^ (R / 2)) =
          ((2 : ℝ) ^ n)⁻¹ * ∑ a : Fin n → ZMod 2, |(|(walshHadamard S b a : ℝ)| - 0)| ^ R := by
      simp only [smul_eq_mul]
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [sub_zero, abs_abs, ← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      congr 1
      ring
    rw [hlhs, hrhs] at hjensen
    have hmul := mul_le_mul_of_nonneg_left hjensen h2pos.le
    rw [mul_inv_cancel_left₀ h2pos.ne'] at hmul
    have hpow_eq : (2 : ℝ) ^ n * ((2 : ℝ) ^ n) ^ (R / 2) = (2 : ℝ) ^ ((n : ℝ) * (1 + R / 2)) := by
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    rwa [hpow_eq] at hmul
  rw [whsObjective_eq_sum]
  calc
    ((2 ^ m - 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (1 + R / 2))
        = ∑ _b ∈ Finset.univ.erase (0 : Fin m → ZMod 2), (2 : ℝ) ^ ((n : ℝ) * (1 + R / 2)) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ b ∈ Finset.univ.erase (0 : Fin m → ZMod 2),
          ∑ a : Fin n → ZMod 2, |(|(walshHadamard S b a : ℝ)| - 0)| ^ R :=
        Finset.sum_le_sum fun b _ ↦ hinner b

/-- **Sharper Balanced Lower Bound for WHS (`1 ≤ n, 2 ≤ R`)**: because `WHT_S(b, 0) = 0` for
balanced S-boxes, the Parseval mass is concentrated on only `2^n - 1` nonzero input masks,
yielding a strictly stronger lower bound than the bent bound. -/
theorem whsObjective_ge_balanced_bound {n m : ℕ} (hn : 1 ≤ n) {S : SBox n m}
    (hbal : IsBalanced S) {R : ℝ} (hR : 2 ≤ R) :
    ((2 ^ m - 1 : ℕ) : ℝ) * ((2 ^ n - 1 : ℕ) : ℝ) *
        ((2 : ℝ) ^ (2 * n) / ((2 ^ n - 1 : ℕ) : ℝ)) ^ (R / 2) ≤ whsObjective S 0 R := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ (R / 2)) :=
    convexOn_rpow (by linarith)
  have h2n_gt : 1 < 2 ^ n := one_lt_pow₀ (by decide : 1 < 2) (by omega)
  have hNpos : (0 : ℝ) < ((2 ^ n - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt h2n_gt
  have hinner : ∀ b ∈ Finset.univ.erase (0 : Fin m → ZMod 2),
      ((2 ^ n - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * n) / ((2 ^ n - 1 : ℕ) : ℝ)) ^ (R / 2) ≤
        ∑ a : Fin n → ZMod 2, |(|(walshHadamard S b a : ℝ)| - 0)| ^ R := by
    intro b hb
    have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
    have hW0 : walshHadamard S b 0 = 0 := (isBalanced_iff_walshHadamard_zero S).mp hbal b hb0
    have hcard_er : (Finset.univ.erase (0 : Fin n → ZMod 2)).card = 2 ^ n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
        ZMod.card, Fintype.card_fin]
    have hsum_sq :
        ∑ a ∈ Finset.univ.erase (0 : Fin n → ZMod 2), (walshHadamard S b a : ℝ) ^ 2 =
          (2 : ℝ) ^ (2 * n) := by
      have h := Finset.add_sum_erase Finset.univ
        (fun a : Fin n → ZMod 2 ↦ (walshHadamard S b a : ℝ) ^ 2) (Finset.mem_univ 0)
      rw [hW0, Int.cast_zero, zero_pow (by decide), zero_add] at h
      exact h.trans (sum_walshHadamard_sq_real S b)
    have hw_sum : ∑ _a ∈ Finset.univ.erase (0 : Fin n → ZMod 2), (((2 ^ n - 1 : ℕ) : ℝ))⁻¹ = 1 := by
      rw [Finset.sum_const, hcard_er, nsmul_eq_mul, mul_inv_cancel₀ hNpos.ne']
    have hjensen := hconv.map_sum_le (t := Finset.univ.erase (0 : Fin n → ZMod 2))
      (w := fun _ : Fin n → ZMod 2 ↦ (((2 ^ n - 1 : ℕ) : ℝ))⁻¹)
      (p := fun a : Fin n → ZMod 2 ↦ (walshHadamard S b a : ℝ) ^ 2)
      (fun _ _ ↦ inv_nonneg.mpr hNpos.le) hw_sum (fun _ _ ↦ sq_nonneg _)
    have hlhs :
        (∑ a ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
            (((2 ^ n - 1 : ℕ) : ℝ))⁻¹ • (walshHadamard S b a : ℝ) ^ 2) =
          (2 : ℝ) ^ (2 * n) / ((2 ^ n - 1 : ℕ) : ℝ) := by
      simp only [smul_eq_mul]
      rw [← Finset.mul_sum, hsum_sq, inv_mul_eq_div]
    have hrhs :
        (∑ a ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
            (((2 ^ n - 1 : ℕ) : ℝ))⁻¹ • ((walshHadamard S b a : ℝ) ^ 2) ^ (R / 2)) =
          (((2 ^ n - 1 : ℕ) : ℝ))⁻¹ *
            ∑ a ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
              |(|(walshHadamard S b a : ℝ)| - 0)| ^ R := by
      simp only [smul_eq_mul]
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [sub_zero, abs_abs, ← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      congr 1
      ring
    rw [hlhs, hrhs] at hjensen
    have hmul := mul_le_mul_of_nonneg_left hjensen hNpos.le
    rw [mul_inv_cancel_left₀ hNpos.ne'] at hmul
    refine hmul.trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) R)
  rw [whsObjective_eq_sum]
  calc
    ((2 ^ m - 1 : ℕ) : ℝ) * ((2 ^ n - 1 : ℕ) : ℝ) *
        ((2 : ℝ) ^ (2 * n) / ((2 ^ n - 1 : ℕ) : ℝ)) ^ (R / 2)
        = ∑ _b ∈ Finset.univ.erase (0 : Fin m → ZMod 2),
            ((2 ^ n - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * n) / ((2 ^ n - 1 : ℕ) : ℝ)) ^ (R / 2) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    _ ≤ ∑ b ∈ Finset.univ.erase (0 : Fin m → ZMod 2),
          ∑ a : Fin n → ZMod 2, |(|(walshHadamard S b a : ℝ)| - 0)| ^ R :=
        Finset.sum_le_sum hinner

/-- **Asymptotic `ℓ^R → ℓ^∞` Convergence of WHS**: as `R → ∞`, `(WHS(S; 0, R)) ^ (1 / R)`
converges to `maxAbsWalsh S = 2^n - 2 * NL(S)`. -/
theorem tendsto_whsObjective_rpow_inv {n m : ℕ} (hm : 1 ≤ m) (S : SBox n m) :
    Tendsto (fun R : ℝ ↦ (whsObjective S 0 R) ^ (1 / R)) atTop (𝓝 (maxAbsWalsh S : ℝ)) := by
  let C : ℝ := ((2 ^ m - 1 : ℕ) : ℝ) * (2 : ℝ) ^ n
  have h2m_gt : 1 < 2 ^ m := one_lt_pow₀ (by decide : 1 < 2) (by omega)
  have hCpos : 0 < C := by
    have h1 : (0 : ℝ) < ((2 ^ m - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h2m_gt
    positivity
  have hupper_lim : Tendsto (fun R : ℝ ↦ C ^ (1 / R) * (maxAbsWalsh S : ℝ)) atTop
      (𝓝 (maxAbsWalsh S : ℝ)) := by
    have hinv : Tendsto (fun R : ℝ ↦ 1 / R) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hpow : Tendsto (fun R : ℝ ↦ C ^ (1 / R)) atTop (𝓝 (C ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hCpos.ne').tendsto.comp hinv
    simpa [Real.rpow_zero, one_mul] using hpow.mul tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hRpos : 0 < R := by linarith
    have h1 := maxAbsWalsh_rpow_le_whsObjective hm S R
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) R) h1
      (by positivity : 0 ≤ 1 / R)
    rwa [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hRpos.ne', Real.rpow_one] at h2
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hRpos : 0 < R := by linarith
    have hWle : whsObjective S 0 R ≤ C * (maxAbsWalsh S : ℝ) ^ R := by
      rw [whsObjective_eq_sum]
      calc
        ∑ b ∈ Finset.univ.erase (0 : Fin m → ZMod 2),
            ∑ a : Fin n → ZMod 2, |(|(walshHadamard S b a : ℝ)| - 0)| ^ R
            ≤ ∑ _b ∈ Finset.univ.erase (0 : Fin m → ZMod 2),
                ∑ _a : Fin n → ZMod 2, (maxAbsWalsh S : ℝ) ^ R := by
              refine Finset.sum_le_sum fun b hb ↦ Finset.sum_le_sum fun a _ ↦ ?_
              have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
              rw [sub_zero, abs_abs]
              have hleM : |(walshHadamard S b a : ℝ)| ≤ (maxAbsWalsh S : ℝ) := by
                have hcast : ((walshHadamard S b a).natAbs : ℝ) ≤ (maxAbsWalsh S : ℝ) := by
                  exact_mod_cast walshHadamard_natAbs_le_maxAbsWalsh S hb0 a
                rwa [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs] at hcast
              exact Real.rpow_le_rpow (abs_nonneg _) hleM hRpos.le
        _ = C * (maxAbsWalsh S : ℝ) ^ R := by
              simp only [C, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_pow, Nat.cast_ofNat]
              ring
    have hpow := Real.rpow_le_rpow (whsObjective_nonneg S 0 R) hWle (by positivity : 0 ≤ 1 / R)
    rw [Real.mul_rpow hCpos.le (Real.rpow_nonneg (Nat.cast_nonneg _) R),
      ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hRpos.ne', Real.rpow_one] at hpow
    exact hpow

/-- For any bijective `n × n` S-box, summing `||WHT[b, a]| - X|^R` over `b ≠ 0, a` equals summing
over `a ≠ 0, b` (confirming the two index conventions in `paper.md:262, 266-267` agree on
bijective S-boxes). -/
theorem whsObjective_swap_indices {n : ℕ} {S : SBox n n} (hbij : Function.Bijective S)
    (X R : ℝ) :
    whsObjective S X R =
      ∑ a ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
        ∑ b : Fin n → ZMod 2, |(|(walshHadamard S b a : ℝ)| - X)| ^ R := by
  have hbal : IsBalanced S := (isBalanced_iff_bijective S).mpr hbij
  have hW_b0 : ∀ b : Fin n → ZMod 2, b ≠ 0 → walshHadamard S b 0 = 0 :=
    (isBalanced_iff_walshHadamard_zero S).mp hbal
  have hW_0a : ∀ a : Fin n → ZMod 2, a ≠ 0 → walshHadamard S 0 a = 0 := by
    intro a ha
    have hbal_id : IsBalanced (id : SBox n n) :=
      (isBalanced_iff_bijective id).mpr Function.bijective_id
    have h0 := (isBalanced_iff_walshHadamard_zero (id : SBox n n)).mp hbal_id a ha
    rw [walshHadamard_eq_sum] at h0 ⊢
    refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans h0
    simp
  rw [whsObjective_eq_sum]
  have hlhs :
      ∑ b ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
          ∑ a : Fin n → ZMod 2, |(|(walshHadamard S b a : ℝ)| - X)| ^ R =
        ((2 ^ n - 1 : ℕ) : ℝ) * |(-X)| ^ R +
          ∑ b ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
            ∑ a ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
              |(|(walshHadamard S b a : ℝ)| - X)| ^ R := by
    have hsplit : ∀ b ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
        ∑ a : Fin n → ZMod 2, |(|(walshHadamard S b a : ℝ)| - X)| ^ R =
          |(-X)| ^ R +
            ∑ a ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
              |(|(walshHadamard S b a : ℝ)| - X)| ^ R := by
      intro b hb
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n → ZMod 2)),
        hW_b0 b (Finset.mem_erase.mp hb).1]
      simp
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin, nsmul_eq_mul]
  have hrhs :
      ∑ a ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
          ∑ b : Fin n → ZMod 2, |(|(walshHadamard S b a : ℝ)| - X)| ^ R =
        ((2 ^ n - 1 : ℕ) : ℝ) * |(-X)| ^ R +
          ∑ a ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
            ∑ b ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
              |(|(walshHadamard S b a : ℝ)| - X)| ^ R := by
    have hsplit : ∀ a ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
        ∑ b : Fin n → ZMod 2, |(|(walshHadamard S b a : ℝ)| - X)| ^ R =
          |(-X)| ^ R +
            ∑ b ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
              |(|(walshHadamard S b a : ℝ)| - X)| ^ R := by
      intro a ha
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n → ZMod 2)),
        hW_0a a (Finset.mem_erase.mp ha).1]
      simp
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin, nsmul_eq_mul]
  rw [hlhs, hrhs, Finset.sum_comm]

/-- For any bijective `n × n` S-box, the WHS objective function is invariant under inversion. -/
theorem whsObjective_symm {n : ℕ} (e : Equiv.Perm (Fin n → ZMod 2)) (X R : ℝ) :
    whsObjective (fun x ↦ e.symm x) X R = whsObjective (fun x ↦ e x) X R := by
  rw [whsObjective_swap_indices e.bijective X R, whsObjective_eq_sum]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [walshHadamard_symm]

end Papers.arxiv_2407_03510

end
