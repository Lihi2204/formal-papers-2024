module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayok Chakravarty, Dhruv Mubayi, "Combining
   the theorems of Tur\'an and de Bruijn-Erd\H os", arXiv:2411.14634,
   https://arxiv.org/abs/2411.14634. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Papers.arxiv_2411_14634.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Key Degree, Neighborhood, and Counting Bounds (Lemma 1)

This module formalizes the inductive hypothesis structure for the main theorems together with
all five parts of Lemma 1 of Chakravarty and Mubayi.

## Main declarations
* `Papers.arxiv_2411_14634.IndHyp`: the joint inductive hypothesis at level `s` with threshold
  `n₀`, bundling the lower bound of Theorem 1 and the strict lower bound of Theorem 2 (`s ≥ 3`).
* `Papers.arxiv_2411_14634.lemma_bounds_1`: $m \ge a_1(d - 1) + 1$.
* `Papers.arxiv_2411_14634.lemma_bounds_2`: inductive lower bound when $|Q| > n(s-2)/(s-1)$.
* `Papers.arxiv_2411_14634.lemma_bounds_3`: lower bound from $s$ pairwise disjoint subsets
  of $s$ distinct lines via the $(s-2)$-nd elementary symmetric polynomial.
* `Papers.arxiv_2411_14634.lemma_bounds_4`: lower bound on $\sum_{i=1}^m \binom{a_i}{2}$.
* `Papers.arxiv_2411_14634.lemma_bounds_5`: restriction of the minimum degree $d$ on $A_1$ to
  $\{q, q + 1\}$ whenever $a_1 \ge (1 - \delta)\sqrt{n}$ and $m \le (n-1)/(s-1) + s - 1$.

## Source correspondence
* Inductive hypothesis (`scover.tex`, lines 149–163): `IndHyp`.
* Lemma 1 (`\label{bounds}`, `scover.tex`, lines 195–265): `lemma_bounds_1` through
  `lemma_bounds_5`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2411_14634

universe u

/-- Joint inductive hypothesis at level `s` with threshold `n₀`:
1. Every `s`-cover `L` on `n ≥ n₀` points with max line size `≤ (n - 1)/(s - 1)` satisfies
   `|L| ≥ (n - 1)/(s - 1) + s - 1`.
2. If `s ≥ 3` and every line has size `≤ (n - 1)/(s - 1) - 1`, then
   `|L| > (n - 1)/(s - 1) + s - 1`. -/
def IndHyp (s n₀ : ℕ) : Prop :=
  (∀ {V : Type u} [DecidableEq V] {n : ℕ}, n₀ ≤ n →
    ∀ {X : Finset V}, X.card = n →
    ∀ {L : Finset (Finset V)}, IsSCover s X L →
    (∀ A ∈ L, (A.card : ℝ) ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1)) →
    ((n : ℝ) - 1) / ((s : ℝ) - 1) + ((s : ℝ) - 1) ≤ (L.card : ℝ)) ∧
  (3 ≤ s → ∀ {V : Type u} [DecidableEq V] {n : ℕ}, n₀ ≤ n →
    ∀ {X : Finset V}, X.card = n →
    ∀ {L : Finset (Finset V)}, IsSCover s X L →
    (∀ A ∈ L, (A.card : ℝ) ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1) - 1) →
    ((n : ℝ) - 1) / ((s : ℝ) - 1) + ((s : ℝ) - 1) < (L.card : ℝ))

section Bounds

variable {V : Type u} [DecidableEq V]

/-- **Lemma 1, part 1**: if every point `w ∈ A₁` (`A₁ ∈ L`) has degree at
least `d`, then `|L| ≥ |A₁| * (d - 1) + 1`. -/
theorem lemma_bounds_1 {L : Finset (Finset V)}
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    {A₁ : Finset V} (hA₁ : A₁ ∈ L) {d : ℕ} (hd : ∀ w ∈ A₁, d ≤ lineDegree L w) :
    A₁.card * (d - 1) + 1 ≤ L.card := by
  let S : Finset (Finset V) := A₁.biUnion fun w ↦ (lineNbhd L w).erase A₁
  have hS_sub : insert A₁ S ⊆ L := by
    intro B hB
    rcases Finset.mem_insert.mp hB with rfl | hB
    · exact hA₁
    · rcases Finset.mem_biUnion.mp hB with ⟨w, _, hw⟩
      exact (mem_lineNbhd.mp (Finset.mem_of_mem_erase hw)).1
  have hA₁_not_S : A₁ ∉ S := by
    intro hmem
    rcases Finset.mem_biUnion.mp hmem with ⟨w, _, hw⟩
    exact (Finset.ne_of_mem_erase hw) rfl
  have hS_card : S.card = ∑ w ∈ A₁, ((lineNbhd L w).erase A₁).card :=
    Finset.card_biUnion (pairwiseDisjoint_lineNbhd_erase hlin hA₁)
  have hsum_ge : A₁.card * (d - 1) ≤ ∑ w ∈ A₁, ((lineNbhd L w).erase A₁).card := by
    calc A₁.card * (d - 1) = ∑ _ ∈ A₁, (d - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ w ∈ A₁, ((lineNbhd L w).erase A₁).card := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          rw [Finset.card_erase_of_mem (mem_lineNbhd.mpr ⟨hA₁, hw⟩)]
          exact Nat.sub_le_sub_right (hd w hw) 1
  calc A₁.card * (d - 1) + 1
      ≤ S.card + 1 := by omega
    _ = (insert A₁ S).card := (Finset.card_insert_of_notMem hA₁_not_S).symm
    _ ≤ L.card := Finset.card_le_card hS_sub

/-- **Lemma 1, part 2**: assuming `IndHyp (s - 1) n₀`, if `Q` is the set of
points outside all lines through `v ∈ X` (`d = lineDegree L v ≥ 1`) and `|Q| > n(s - 2)/(s - 1)`,
then `|L| ≥ (|Q| - 1)/(s - 2) + s - 2 + d`. -/
theorem lemma_bounds_2 {s n₀ n : ℕ} (hs : 3 ≤ s) (hind : IndHyp.{u} (s - 1) n₀)
    (hn_large : max (2 * n₀) 3 ≤ n)
    {X : Finset V} (hn : X.card = n) {L : Finset (Finset V)} (hL : IsSCover s X L)
    (hmax : ∀ A ∈ L, (A.card : ℝ) ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1))
    {v : V} (hvX : v ∈ X) (hdeg_pos : 1 ≤ lineDegree L v)
    (hQ : ((s : ℝ) - 2) / ((s : ℝ) - 1) * (n : ℝ) <
      ((X \ (lineNbhd L v).biUnion id).card : ℝ)) :
    (((X \ (lineNbhd L v).biUnion id).card : ℝ) - 1) / ((s : ℝ) - 2) +
        ((s : ℝ) - 2) + (lineDegree L v : ℝ) ≤ (L.card : ℝ) := by
  let Q : Finset V := X \ (lineNbhd L v).biUnion id
  have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have hs2_pos : (0 : ℝ) < (s : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  -- Integer consequence of `|Q| > n(s - 2)/(s - 1)`: `(n - 1)/(s - 1) ≤ (|Q| - 1)/(s - 2)`.
  have hQ_int : n * (s - 2) + 1 ≤ Q.card * (s - 1) := by
    have hmul : ((s : ℝ) - 2) * (n : ℝ) < (Q.card : ℝ) * ((s : ℝ) - 1) := by
      have h1 := (div_lt_iff₀ hs1_pos).mp (by
        calc ((s : ℝ) - 2) * (n : ℝ) / ((s : ℝ) - 1)
            = ((s : ℝ) - 2) / ((s : ℝ) - 1) * (n : ℝ) := by ring
          _ < (Q.card : ℝ) := hQ)
      exact h1
    have hmul_nat : n * (s - 2) < Q.card * (s - 1) := by
      have hcast : ((n * (s - 2) : ℕ) : ℝ) < ((Q.card * (s - 1) : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub (by omega : 2 ≤ s), Nat.cast_sub (by omega : 1 ≤ s)]
        nlinarith
      exact_mod_cast hcast
    omega
  have hQ_ge_one : 1 ≤ Q.card := by
    by_contra h0
    have hq0 : Q.card = 0 := by omega
    rw [hq0] at hQ_int
    have : 3 ≤ n := le_trans (le_max_right _ _) hn_large
    have : 1 ≤ s - 2 := by omega
    nlinarith
  have hQ_large : n₀ ≤ Q.card := by
    have h1 : n ≤ 2 * Q.card := by
      have hsub_le : n * 1 ≤ n * (s - 2) := Nat.mul_le_mul_left n (by omega)
      have hmul_le : Q.card * (s - 1) ≤ 2 * Q.card * (s - 2) := by
        calc Q.card * (s - 1) ≤ Q.card * (2 * (s - 2)) :=
              Nat.mul_le_mul_left _ (by omega)
          _ = 2 * Q.card * (s - 2) := by ring
      have hpos : 0 < s - 2 := by omega
      exact Nat.le_of_mul_le_mul_right (by omega : n * (s - 2) ≤ 2 * Q.card * (s - 2)) hpos
    have : 2 * n₀ ≤ n := le_trans (le_max_left _ _) hn_large
    omega
  have hmax_Q : ((n : ℝ) - 1) / ((s : ℝ) - 1) ≤ ((Q.card : ℝ) - 1) / ((s : ℝ) - 2) := by
    rw [div_le_div_iff₀ hs1_pos hs2_pos]
    have hcast : (((n - 1) * (s - 2) : ℕ) : ℝ) ≤ (((Q.card - 1) * (s - 1) : ℕ) : ℝ) := by
      exact_mod_cast (show (n - 1) * (s - 2) ≤ (Q.card - 1) * (s - 1) by
        zify [show 1 ≤ n by omega, show 2 ≤ s by omega, hQ_ge_one, show 1 ≤ s by omega] at hQ_int
        zify [show 1 ≤ n by omega, show 2 ≤ s by omega, hQ_ge_one, show 1 ≤ s by omega]
        nlinarith)
    push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ s by omega),
      Nat.cast_sub hQ_ge_one, Nat.cast_sub (show 1 ≤ s by omega)] at hcast
    exact hcast
  -- Every `(s - 1)`-subset of `Q` has a covered pair because adding `v` forms an `s`-set.
  have hcov_Q : ∀ S ⊆ Q, S.card = s - 1 → ∃ A ∈ L, 2 ≤ (S ∩ A).card := by
    intro S hSQ hScard
    have hv_not_S : v ∉ S := by
      intro hvS
      have hvQ := hSQ hvS
      simp only [Q, Finset.mem_sdiff, Finset.mem_biUnion, id_eq, mem_lineNbhd, not_exists,
        not_and] at hvQ
      obtain ⟨A, hA⟩ := Finset.card_pos.mp hdeg_pos
      have hA' := mem_lineNbhd.mp hA
      exact hvQ.2 A ⟨hA'.1, hA'.2⟩ hA'.2
    have hsub : insert v S ⊆ X := Finset.insert_subset hvX (hSQ.trans Finset.sdiff_subset)
    have hcard : (insert v S).card = s := by
      rw [Finset.card_insert_of_notMem hv_not_S, hScard]
      omega
    obtain ⟨A, hAL, h2⟩ := hL.2.2 (insert v S) hsub hcard
    have hv_not_A : v ∉ A := by
      intro hvA
      obtain ⟨x, hxS, y, hyS, hxy, hxA, hyA⟩ := two_le_card_inter_iff.mp h2
      have hne_v : x ≠ v ∨ y ≠ v := by
        by_cases hxv : x = v
        · right; intro hyv; exact hxy (hxv.trans hyv.symm)
        · left; exact hxv
      rcases hne_v with hxv | hyv
      · have hxQ := hSQ (by simp [Finset.mem_insert] at hxS; exact hxS.resolve_left hxv)
        simp only [Q, Finset.mem_sdiff, Finset.mem_biUnion, id_eq, mem_lineNbhd, not_exists,
          not_and] at hxQ
        exact hxQ.2 A ⟨hAL, hvA⟩ hxA
      · have hyQ := hSQ (by simp [Finset.mem_insert] at hyS; exact hyS.resolve_left hyv)
        simp only [Q, Finset.mem_sdiff, Finset.mem_biUnion, id_eq, mem_lineNbhd, not_exists,
          not_and] at hyQ
        exact hyQ.2 A ⟨hAL, hvA⟩ hyA
    have heq_inter : insert v S ∩ A = S ∩ A := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hzS, hzA⟩
        · exact absurd hzA hv_not_A
        · exact ⟨hzS, hzA⟩
      · rintro ⟨hzS, hzA⟩
        exact ⟨Or.inr hzS, hzA⟩
    rw [heq_inter] at h2
    exact ⟨A, hAL, h2⟩
  have hscov_Q : IsSCover (s - 1) Q (restrictCover L Q) :=
    isSCover_restrictCover hL.2.1 hcov_Q
  have hmax_restrict : ∀ B ∈ restrictCover L Q,
      (B.card : ℝ) ≤ ((Q.card : ℝ) - 1) / (((s - 1 : ℕ) : ℝ) - 1) := by
    intro B hB
    rcases (mem_restrictCover.mp hB).1 with ⟨A, hAL, rfl⟩
    have hleA : ((A ∩ Q).card : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    have hs_sub : (((s - 1 : ℕ) : ℝ) - 1) = (s : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
      ring
    rw [hs_sub]
    exact hleA.trans ((hmax A hAL).trans hmax_Q)
  have hind_Q := hind.1 hQ_large rfl hscov_Q hmax_restrict
  have hs_sub : (((s - 1 : ℕ) : ℝ) - 1) = (s : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
    ring
  rw [hs_sub] at hind_Q
  have hdisj_nbhd : ∀ A ∈ lineNbhd L v, Disjoint A Q := by
    intro A hA
    rw [Finset.disjoint_left]
    intro x hxA hxQ
    simp only [Q, Finset.mem_sdiff, Finset.mem_biUnion, id_eq] at hxQ
    exact hxQ.2 ⟨A, hA, hxA⟩
  have hcard_le := restrictCover_card_add_le hL.2.1 (Finset.filter_subset _ _) hdisj_nbhd
  have hcard_real : ((restrictCover L Q).card : ℝ) + (lineDegree L v : ℝ) ≤ (L.card : ℝ) := by
    exact_mod_cast hcard_le
  linarith

/-- **Lemma 1, part 3**: given `s` distinct lines `ι 0, ..., ι (s - 1) ∈ L`
and pairwise disjoint subsets `A' k ⊆ ι k` (`Disjoint (A' k) (ι j)` for `j ≠ k`), the size of `L`
is at least `(∏ k, |A' k|) / e_{s-2}(|A' 0|, ..., |A' (s-1)|)`. -/
theorem lemma_bounds_3 {s : ℕ} {X : Finset V} {L : Finset (Finset V)}
    (hL : IsSCover s X L)
    (ι : Fin s → Finset V) (hι_mem : ∀ k, ι k ∈ L)
    (A' : Fin s → Finset V)
    (hA'_sub : ∀ k, A' k ⊆ ι k)
    (hA'_disj : ∀ k j, k ≠ j → Disjoint (A' k) (ι j)) :
    (∏ k : Fin s, ((A' k).card : ℝ)) ≤
      (L.card : ℝ) *
        ((Finset.univ.val.map fun k : Fin s ↦ ((A' k).card : ℝ)).esymm (s - 2)) := by
  classical
  let T := ∀ k : Fin s, A' k
  have hdisj_A' : ∀ k j, k ≠ j → Disjoint (A' k) (A' j) := by
    intro k j hkj
    exact Disjoint.mono_right (hA'_sub j) (hA'_disj k j hkj)
  -- Every tuple `t : T` defines an `s`-subset of `X`, hence has a pair covered by some `A ∈ L`.
  have hcov_tuple :
      ∀ t : T, ∃ A ∈ L, 2 ≤ (Finset.univ.filter fun k : Fin s ↦ (t k).1 ∈ A).card := by
    intro t
    have hinj_t : Function.Injective fun k : Fin s ↦ (t k).1 := by
      intro k₁ k₂ heq
      by_contra hne
      have hdisj := hdisj_A' k₁ k₂ hne
      rw [Finset.disjoint_left] at hdisj
      have heq' : (t k₁).1 = (t k₂).1 := heq
      exact hdisj (t k₁).2 (heq' ▸ (t k₂).2)
    let S : Finset V := Finset.univ.image fun k : Fin s ↦ (t k).1
    have hSX : S ⊆ X := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact hL.1 (ι k) (hι_mem k) (hA'_sub k (t k).2)
    have hScard : S.card = s := by
      rw [Finset.card_image_of_injective _ hinj_t, Finset.card_fin]
    obtain ⟨A, hAL, h2⟩ := hL.2.2 S hSX hScard
    refine ⟨A, hAL, ?_⟩
    have hsub_img : S ∩ A ⊆ (Finset.univ.filter fun k : Fin s ↦ (t k).1 ∈ A).image
        fun k : Fin s ↦ (t k).1 := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxS, hxA⟩
      rcases Finset.mem_image.mp hxS with ⟨k, _, rfl⟩
      exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hxA⟩, rfl⟩
    calc 2 ≤ (S ∩ A).card := h2
      _ ≤ ((Finset.univ.filter fun k : Fin s ↦ (t k).1 ∈ A).image
          fun k : Fin s ↦ (t k).1).card := Finset.card_le_card hsub_img
      _ = (Finset.univ.filter fun k : Fin s ↦ (t k).1 ∈ A).card :=
          Finset.card_image_of_injective _ hinj_t
  -- For any `A ∈ L`, the set of tuples `t : T` with at least `2` coordinates in `A` has size
  -- at most `e_{s-2}(|A' 0|, ..., |A' (s-1)|)`.
  let covSet : Finset V → Finset T := fun A ↦
    Finset.univ.filter fun t : T ↦ 2 ≤ (Finset.univ.filter fun k : Fin s ↦ (t k).1 ∈ A).card
  have hcovSet_card : ∀ A ∈ L,
      (covSet A).card ≤ (Finset.univ.val.map fun k : Fin s ↦ (A' k).card).esymm (s - 2) := by
    intro A hAL
    by_cases hA_img : ∃ j : Fin s, ι j = A
    · -- If `A = ι j`, then `A` is disjoint from `A' k` for all `k ≠ j`, so `covSet A = ∅`.
      rcases hA_img with ⟨j, rfl⟩
      have hempty : covSet (ι j) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro t ht
        have h2 := (Finset.mem_filter.mp ht).2
        have hsub_j : (Finset.univ.filter fun k : Fin s ↦ (t k).1 ∈ ι j) ⊆ {j} := by
          intro k hk
          rw [Finset.mem_singleton]
          by_contra hkj
          have hdisj := hA'_disj k j hkj
          rw [Finset.disjoint_left] at hdisj
          exact hdisj (t k).2 (Finset.mem_filter.mp hk).2
        have hle1 : (Finset.univ.filter fun k : Fin s ↦ (t k).1 ∈ ι j).card ≤ 1 :=
          (Finset.card_le_card hsub_j).trans (by simp)
        omega
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    · -- Otherwise `A ≠ ι k` for all `k`, so `(A ∩ A' k).card ≤ 1` for every `k : Fin s`.
      have hAne : ∀ k : Fin s, A ≠ ι k := fun k h ↦ hA_img ⟨k, h.symm⟩
      have hinter1 : ∀ k : Fin s, (A ∩ A' k).card ≤ 1 := by
        intro k
        calc (A ∩ A' k).card ≤ (A ∩ ι k).card :=
              Finset.card_le_card (Finset.inter_subset_inter_left (hA'_sub k))
          _ ≤ 1 := hL.2.1 A hAL (ι k) (hι_mem k) (hAne k)
      -- Each `t ∈ covSet A` has at least `2` coordinates in `A`, hence misses `A` on some subset
      -- `U ⊆ univ` of size `s - 2`.
      rw [Finset.esymm_map_val]
      let fiber : Finset (Fin s) → Finset T := fun U ↦
        Finset.univ.filter fun t : T ↦ ∀ k ∈ Finset.univ \ U, (t k).1 ∈ A
      have hsub_biUnion : covSet A ⊆ (Finset.univ.powersetCard (s - 2)).biUnion fiber := by
        intro t ht
        have h2 := (Finset.mem_filter.mp ht).2
        let hit : Finset (Fin s) := Finset.univ.filter fun k : Fin s ↦ (t k).1 ∈ A
        obtain ⟨P, hP_sub, hP_card⟩ := Finset.exists_subset_card_eq h2
        rw [Finset.mem_biUnion]
        refine ⟨Finset.univ \ P, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, hP_card]
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ t, fun k hk ↦ ?_⟩
          rw [Finset.mem_sdiff, Finset.mem_sdiff, not_and, Classical.not_not] at hk
          have hkP : k ∈ P := hk.2 hk.1
          exact (Finset.mem_filter.mp (hP_sub hkP)).2
      have hfiber_card : ∀ U ∈ Finset.univ.powersetCard (s - 2),
          (fiber U).card ≤ ∏ k ∈ U, (A' k).card := by
        intro U _
        -- Inject `fiber U` into `∀ k : U, A' k.1` since outside `U` the coordinate in `A' k`
        -- is uniquely determined.
        let proj : T → ∀ k : U, A' k.1 := fun t k ↦ t k.1
        have hinj_proj : (fiber U : Set T).InjOn proj := by
          intro t₁ ht₁ t₂ ht₂ hproj
          funext k
          by_cases hkU : k ∈ U
          · exact congrFun hproj ⟨k, hkU⟩
          · have hk_diff : k ∈ Finset.univ \ U :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hkU⟩
            have hm₁ : (t₁ k).1 ∈ A ∩ A' k :=
              Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ht₁).2 k hk_diff, (t₁ k).2⟩
            have hm₂ : (t₂ k).1 ∈ A ∩ A' k :=
              Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ht₂).2 k hk_diff, (t₂ k).2⟩
            have h1 := Finset.card_le_one.mp (hinter1 k) (t₁ k).1 hm₁ (t₂ k).1 hm₂
            exact Subtype.ext h1
        calc (fiber U).card = ((fiber U).image proj).card :=
              (Finset.card_image_of_injOn hinj_proj).symm
          _ ≤ Fintype.card (∀ k : U, A' k.1) := by
              simpa using Finset.card_le_univ ((fiber U).image proj)
          _ = ∏ k : U, (A' k.1).card := by simp [Fintype.card_pi]
          _ = ∏ k ∈ U, (A' k).card := Finset.prod_coe_sort U (fun k ↦ (A' k).card)
      calc (covSet A).card ≤ ((Finset.univ.powersetCard (s - 2)).biUnion fiber).card :=
            Finset.card_le_card hsub_biUnion
        _ ≤ ∑ U ∈ Finset.univ.powersetCard (s - 2), (fiber U).card := Finset.card_biUnion_le
        _ ≤ ∑ U ∈ Finset.univ.powersetCard (s - 2), ∏ k ∈ U, (A' k).card :=
            Finset.sum_le_sum hfiber_card
  have huniv_eq : (Finset.univ : Finset T) = L.biUnion covSet := by
    ext t
    simp only [Finset.mem_univ, true_iff, Finset.mem_biUnion, covSet, Finset.mem_filter]
    rcases hcov_tuple t with ⟨A, hAL, h2⟩
    exact ⟨A, hAL, trivial, h2⟩
  have htot : Fintype.card T ≤
      L.card * (Finset.univ.val.map fun k : Fin s ↦ (A' k).card).esymm (s - 2) := by
    calc Fintype.card T = (Finset.univ : Finset T).card := (Finset.card_univ).symm
      _ = (L.biUnion covSet).card := by rw [huniv_eq]
      _ ≤ ∑ A ∈ L, (covSet A).card := Finset.card_biUnion_le
      _ ≤ ∑ A ∈ L, (Finset.univ.val.map fun k : Fin s ↦ (A' k).card).esymm (s - 2) :=
          Finset.sum_le_sum hcovSet_card
      _ = L.card * (Finset.univ.val.map fun k : Fin s ↦ (A' k).card).esymm (s - 2) := by
          rw [Finset.sum_const, smul_eq_mul]
  have htot_real : ((Fintype.card T : ℕ) : ℝ) ≤
      ((L.card * (Finset.univ.val.map fun k : Fin s ↦ (A' k).card).esymm (s - 2) : ℕ) : ℝ) := by
    exact_mod_cast htot
  have hcardT : Fintype.card T = ∏ k : Fin s, (A' k).card := by
    simp [T, Fintype.card_pi]
  rw [hcardT, Finset.esymm_map_val] at htot_real
  rw [Finset.esymm_map_val]
  push_cast at htot_real
  exact htot_real

/-- **Lemma 1, part 4**: lower bound on
$\sum_{A \in \mathcal{L}} \binom{|A|}{2}$. -/
theorem lemma_bounds_4 {s n : ℕ} (hs : 2 ≤ s) {X : Finset V} (hn : X.card = n)
    {L : Finset (Finset V)} (hL : IsSCover s X L) :
    (n : ℝ) ^ 2 / (2 * ((s : ℝ) - 1)) - (n : ℝ) / 2 ≤
      ∑ A ∈ L, ((A.card.choose 2 : ℕ) : ℝ) :=
  sum_choose_two_ge hs hn hL

/-- **Lemma 1, part 5**: if $a_1 \ge (1 - \delta)\sqrt{n}$ and
$n - 1 + (s - 1)(s - 2) = (s - 1) a_1 q + r$ with $0 \le r < (s - 1)a_1$, then for $n$ large
any $d = \min_{w \in A_1} d(w) \notin \{q, q + 1\}$ forces $|L| > (n - 1)/(s - 1) + s - 1$. -/
theorem lemma_bounds_5 {s n₀ n : ℕ} (hs : 3 ≤ s) (hind : IndHyp.{u} (s - 1) n₀)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hn_large : max (2 * n₀) 3 ≤ n)
    (hsqrt_large : 2 * (s : ℝ) < (1 - δ) * Real.sqrt n)
    {X : Finset V} (hn : X.card = n) {L : Finset (Finset V)} (hL : IsSCover s X L)
    (hmax : ∀ A ∈ L, (A.card : ℝ) ≤ ((n : ℝ) - 1) / ((s : ℝ) - 1))
    {A₁ : Finset V} (hA₁ : A₁ ∈ L) (hA₁_max : ∀ A ∈ L, A.card ≤ A₁.card)
    (ha₁_ge : (1 - δ) * Real.sqrt n ≤ (A₁.card : ℝ))
    {v : V} (hvA₁ : v ∈ A₁)
    (hd_min : ∀ w ∈ A₁, lineDegree L v ≤ lineDegree L w)
    {q r : ℕ} (hqr : (n - 1) + (s - 1) * (s - 2) = ((s - 1) * A₁.card) * q + r)
    (hr : r < (s - 1) * A₁.card)
    (hd_ne_q : lineDegree L v ≠ q) (hd_ne_q1 : lineDegree L v ≠ q + 1) :
    ((n : ℝ) - 1) / ((s : ℝ) - 1) + ((s : ℝ) - 1) < (L.card : ℝ) := by
  let d := lineDegree L v
  have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have hs2_pos : (0 : ℝ) < (s : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have ha₁_gt_2s : 2 * (s : ℝ) < (A₁.card : ℝ) := lt_of_lt_of_le hsqrt_large ha₁_ge
  have ha₁_pos : 0 < A₁.card := by
    have : (0 : ℝ) < (A₁.card : ℝ) := by
      have : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      linarith
    exact_mod_cast this
  have hn1 : 1 ≤ n := by
    have := le_trans (le_max_right _ _) hn_large
    omega
  have hqr_real : ((n : ℝ) - 1) + ((s : ℝ) - 1) * ((s : ℝ) - 2) =
      ((s : ℝ) - 1) * (A₁.card : ℝ) * (q : ℝ) + (r : ℝ) := by
    have hcast : (((n - 1) + (s - 1) * (s - 2) : ℕ) : ℝ) =
        ((((s - 1) * A₁.card) * q + r : ℕ) : ℝ) := by exact_mod_cast hqr
    push_cast [Nat.cast_sub hn1, Nat.cast_sub (by omega : 1 ≤ s),
      Nat.cast_sub (by omega : 2 ≤ s)] at hcast
    exact hcast
  have hr_real : (r : ℝ) < ((s : ℝ) - 1) * (A₁.card : ℝ) := by
    have hcast : ((r : ℕ) : ℝ) < (((s - 1) * A₁.card : ℕ) : ℝ) := by exact_mod_cast hr
    push_cast [Nat.cast_sub (by omega : 1 ≤ s)] at hcast
    exact hcast
  by_cases hd_ge : q + 2 ≤ d
  · -- Case `d ≥ q + 2`: apply part 1.
    have hb1 := lemma_bounds_1 hL.2.1 hA₁ hd_min
    have h1 : A₁.card * (q + 1) + 1 ≤ L.card :=
      le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega : q + 1 ≤ d - 1)) 1) hb1
    have h1_real : (A₁.card : ℝ) * ((q : ℝ) + 1) + 1 ≤ (L.card : ℝ) := by exact_mod_cast h1
    have h_alg : ((s : ℝ) - 1) * ((A₁.card : ℝ) * ((q : ℝ) + 1) + 1) =
        ((n : ℝ) - 1) + ((s : ℝ) - 1) * ((s : ℝ) - 1) +
          ((s : ℝ) - 1) * (A₁.card : ℝ) - (r : ℝ) := by
      linarith
    have h_gt : ((n : ℝ) - 1) + ((s : ℝ) - 1) * ((s : ℝ) - 1) <
        ((s : ℝ) - 1) * ((A₁.card : ℝ) * ((q : ℝ) + 1) + 1) := by
      linarith
    rw [div_add', div_lt_iff₀ hs1_pos]
    · nlinarith
    · exact ne_of_gt hs1_pos
  · -- Case `d ≤ q - 1`: lower-bound `|Q|` and apply part 2.
    have hd_le : d ≤ q - 1 := by omega
    have hq1 : 1 ≤ q := by omega
    let P : Finset V := (lineNbhd L v).biUnion id
    let Q : Finset V := X \ P
    have hA₁_nbhd : A₁ ∈ lineNbhd L v := mem_lineNbhd.mpr ⟨hA₁, hvA₁⟩
    -- Every `A ∈ lineNbhd L v` contains `v`, and `A₁` has size `≤ A₁.card`, while the other
    -- `d - 1` sets in `lineNbhd L v` have at most `A₁.card - 1` points besides `v`.
    have hP_card : P.card ≤ 1 + d * (A₁.card - 1) := by
      have hdecomp : P ⊆ insert v ((lineNbhd L v).biUnion fun A ↦ A.erase v) := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨A, hA, hxA⟩
        by_cases hxv : x = v
        · exact Finset.mem_insert.mpr (Or.inl hxv)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr
            ⟨A, hA, Finset.mem_erase.mpr ⟨hxv, hxA⟩⟩))
      calc P.card ≤ (insert v ((lineNbhd L v).biUnion fun A ↦ A.erase v)).card :=
            Finset.card_le_card hdecomp
        _ ≤ ((lineNbhd L v).biUnion fun A ↦ A.erase v).card + 1 := Finset.card_insert_le _ _
        _ ≤ (∑ A ∈ lineNbhd L v, (A.erase v).card) + 1 :=
            Nat.add_le_add_right Finset.card_biUnion_le 1
        _ ≤ (∑ _ ∈ lineNbhd L v, (A₁.card - 1)) + 1 := by
            refine Nat.add_le_add_right (Finset.sum_le_sum fun A hA ↦ ?_) 1
            have hAL := (mem_lineNbhd.mp hA).1
            have hvA := (mem_lineNbhd.mp hA).2
            rw [Finset.card_erase_of_mem hvA]
            exact Nat.sub_le_sub_right (hA₁_max A hAL) 1
        _ = 1 + d * (A₁.card - 1) := by
            rw [Finset.sum_const, smul_eq_mul, add_comm]
            rfl
    have hQ_ge_nat : n ≤ Q.card + 1 + d * (A₁.card - 1) := by
      have hQP : Q.card + P.card = n := by
        rw [← hn]
        exact Finset.card_sdiff_add_card_eq_card (by
          intro x hx
          rcases Finset.mem_biUnion.mp hx with ⟨A, hA, hxA⟩
          exact hL.1 A (mem_lineNbhd.mp hA).1 hxA)
      omega
    have hQ_ge_real : (n : ℝ) - (d : ℝ) * ((A₁.card : ℝ) - 1) - 1 ≤ (Q.card : ℝ) := by
      have hcast : (n : ℝ) ≤ (Q.card : ℝ) + 1 + ((d * (A₁.card - 1) : ℕ) : ℝ) := by
        exact_mod_cast hQ_ge_nat
      push_cast [Nat.cast_sub ha₁_pos] at hcast
      linarith
    have hd_real : (d : ℝ) ≤ (q : ℝ) - 1 := by
      have hcast : (d : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast hd_le
      rw [Nat.cast_sub hq1, Nat.cast_one] at hcast
      exact hcast
    have ha₁_sub_nonneg : (0 : ℝ) ≤ (A₁.card : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (A₁.card : ℝ) := by exact_mod_cast ha₁_pos
      linarith
    have hQ_lower : ((s : ℝ) - 2) / ((s : ℝ) - 1) * (n : ℝ) + (s : ℝ) < (Q.card : ℝ) := by
      have hmul_d : (d : ℝ) * ((A₁.card : ℝ) - 1) ≤ ((q : ℝ) - 1) * ((A₁.card : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right hd_real ha₁_sub_nonneg
      have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have h_s1_step : ((s : ℝ) - 1) * ((Q.card : ℝ) -
          (((s : ℝ) - 2) / ((s : ℝ) - 1) * (n : ℝ) + (s : ℝ))) > 0 := by
        have h_ident : ((s : ℝ) - 1) * ((n : ℝ) - ((q : ℝ) - 1) * ((A₁.card : ℝ) - 1) - 1 -
            (((s : ℝ) - 2) / ((s : ℝ) - 1) * (n : ℝ) + (s : ℝ))) =
            ((s : ℝ) - 1) * ((q : ℝ) + ((A₁.card : ℝ) - 2 * (s : ℝ))) + (r : ℝ) + 1 := by
          have hdiv : ((s : ℝ) - 1) * (((s : ℝ) - 2) / ((s : ℝ) - 1) * (n : ℝ)) =
              ((s : ℝ) - 2) * (n : ℝ) := by
            calc ((s : ℝ) - 1) * (((s : ℝ) - 2) / ((s : ℝ) - 1) * (n : ℝ))
                = ((s : ℝ) - 2) * (n : ℝ) * (((s : ℝ) - 1) / ((s : ℝ) - 1)) := by ring
              _ = ((s : ℝ) - 2) * (n : ℝ) := by rw [div_self (ne_of_gt hs1_pos), mul_one]
          nlinarith [hqr_real, hdiv]
        have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        nlinarith
      nlinarith
    have hQ_cond : ((s : ℝ) - 2) / ((s : ℝ) - 1) * (n : ℝ) < (Q.card : ℝ) := by
      have : (0 : ℝ) < (s : ℝ) := by positivity
      linarith
    have hb2 := lemma_bounds_2 hs hind hn_large hn hL hmax (hL.1 A₁ hA₁ hvA₁)
      (Finset.card_pos.mpr ⟨A₁, hA₁_nbhd⟩) hQ_cond
    have hd_nonneg : (0 : ℝ) ≤ (lineDegree L v : ℝ) := Nat.cast_nonneg _
    rw [div_add', div_lt_iff₀ hs1_pos]
    · have hb2' : (((Q.card : ℝ) - 1) + ((s : ℝ) - 2) * ((s : ℝ) - 2)) / ((s : ℝ) - 2) ≤
          (L.card : ℝ) := by
        rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hs2_pos)]
        linarith
      rw [div_le_iff₀ hs2_pos] at hb2'
      nlinarith
    · exact ne_of_gt hs1_pos

end Bounds

end Papers.arxiv_2411_14634
