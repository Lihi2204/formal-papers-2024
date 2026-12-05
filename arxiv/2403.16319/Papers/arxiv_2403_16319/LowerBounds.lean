module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, "Erasure codes and Tur\'an
   hypercube problems", arXiv:2403.16319, https://arxiv.org/abs/2403.16319. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16319.Basic
public import Papers.arxiv_2403_16319.Augmentations

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bounds for Positive-Density Erasure List-Decodable Codes

This module formalizes the lower bounds on the positive-density erasure list-decodability
function `L(d)` (`posDensityListBound d`) from Noga Alon, *Erasure list-decodable codes and
Turán hypercube problems* (`arXiv:2403.16319`, Sections 1.3 and 2.3), proved in Lean with
standard axioms:

1. **Partition functional `g(d)` and multipartite hypergraphs**: `partiteProdSum`,
   `partiteHypergraph`, its exact edge count `card_edges_partiteHypergraph`, the exponential upper
   bound `partiteProdSum_le_two_pow`, and the maximum `partiteProdMax` over partitions of `d`
   into `k + 1` nonnegative parts (`k ≥ 1`).
2. **Hypercube-augmentation lower bound**: `partiteProdMax_le_posDensityListBound` shows
   `g(d) ≤ L(d)` for every `d ≥ 2` by embedding an `r`-augmentation of `partiteHypergraph k a`
   into any positive-density code of sufficiently large length `n` and placing it inside a
   `d`-dimensional subcube.
3. **Exact evaluations of `g(d)`**: reduction of positive partitions to parts in `{1, 2, 3}`,
   cubic product bounds for partitions with a zero part, exact evaluations of `g(d)` for
   `2 ≤ d ≤ 10` (`partiteProdMax_two` through `partiteProdMax_ten`), and the exact asymptotic
   evaluation `partiteProdMax_of_three_dvd_of_ge` (`g(d) = d * 3 ^ ((d - 6) / 3)` for `3 ∣ d`
   and `60 ≤ d`).
4. **Explicit lower bounds on `L(d)`**: lower bounds for `2 ≤ d ≤ 10`, for `3 ∣ d` with `6 ≤ d`
   (`mul_three_pow_le_posDensityListBound_of_dvd`), and for `d ≡ 1, 2 (mod 3)`
   (`posDensityListBound_mod_three_eq_one`, `posDensityListBound_mod_three_eq_two`).

## Main declarations

- `Papers.«arxiv-2403.16319».partiteProdSum`
- `Papers.«arxiv-2403.16319».partiteHypergraph`
- `Papers.«arxiv-2403.16319».card_edges_partiteHypergraph`
- `Papers.«arxiv-2403.16319».partiteProdMax`
- `Papers.«arxiv-2403.16319».exists_subcube_card_ge_partiteProdMax`
- `Papers.«arxiv-2403.16319».partiteProdMax_le_posDensityListBound`
- `Papers.«arxiv-2403.16319».partiteProdMax_two` .. `Papers.«arxiv-2403.16319».partiteProdMax_ten`
- `Papers.«arxiv-2403.16319».partiteProdMax_of_three_dvd_of_ge`
- `Papers.«arxiv-2403.16319».two_le_posDensityListBound_two` ..
  `Papers.«arxiv-2403.16319».eighty_le_posDensityListBound_ten`
- `Papers.«arxiv-2403.16319».exists_five_subcube_eight_of_card_ge`
- `Papers.«arxiv-2403.16319».mul_three_pow_le_posDensityListBound_of_dvd`
- `Papers.«arxiv-2403.16319».posDensityListBound_mod_three_eq_one`
- `Papers.«arxiv-2403.16319».posDensityListBound_mod_three_eq_two`

## Source correspondence

- `main.tex`:
  - Section 1.3 (`Codes of positive density`, `\label{p12}`):
    `eight_le_posDensityListBound_five`, `twelve_le_posDensityListBound_six`,
    `twenty_le_posDensityListBound_seven`, `thirtyTwo_le_posDensityListBound_eight`,
    `fortyEight_le_posDensityListBound_nine`, `eighty_le_posDensityListBound_ten`,
    `mul_three_pow_le_posDensityListBound_of_dvd`, `posDensityListBound_mod_three_eq_one`,
    `posDensityListBound_mod_three_eq_two`.
  - Section 2.3 (`List Erasure Codes`, `\label{l22}`):
    `partiteProdSum`, `partiteHypergraph`, `card_edges_partiteHypergraph`, `partiteProdMax`,
    `exists_subcube_card_ge_partiteProdMax`, `partiteProdMax_le_posDensityListBound`,
    `partiteProdMax_two` .. `partiteProdMax_ten`, `partiteProdMax_of_three_dvd_of_ge`.
  - Section 3 (`Concluding remarks`, lines 802–807): `exists_five_subcube_eight_of_card_ge`.
-/

@[expose] public section

namespace Papers.arxiv_2403_16319

open Finset

/-! ### 1. Partition functional `g(d)` and multipartite hypergraphs -/

section PartitionFunctional

/-- The sum of leave-one-out products `∑ i, ∏ j ≠ i, a j` over a `(k + 1)`-tuple of natural
numbers `a : Fin (k + 1) → ℕ`. -/
def partiteProdSum (k : ℕ) (a : Fin (k + 1) → ℕ) : ℕ :=
  ∑ i : Fin (k + 1), ∏ j ∈ Finset.univ.erase i, a j

/-- Definitional unfolding of `partiteProdSum`. -/
lemma partiteProdSum_def (k : ℕ) (a : Fin (k + 1) → ℕ) :
    partiteProdSum k a = ∑ i : Fin (k + 1), ∏ j ∈ Finset.univ.erase i, a j := rfl

/-- The complete `(k + 1)`-partite `k`-uniform hypergraph with part sizes `a 0, ..., a k`, whose
edges are `k`-element sets containing at most one vertex from each part. -/
def partiteHypergraph (k : ℕ) (a : Fin (k + 1) → ℕ) :
    TauCeti.UniformHypergraph k (Σ i : Fin (k + 1), Fin (a i)) where
  edges := (Finset.univ.powersetCard k).filter
    fun e ↦ ∀ u ∈ e, ∀ v ∈ e, u ≠ v → u.1 ≠ v.1
  edge_card _ he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

/-- Definitional edge-set unfolding of `partiteHypergraph`. -/
lemma edges_partiteHypergraph (k : ℕ) (a : Fin (k + 1) → ℕ) :
    (partiteHypergraph k a).edges = (Finset.univ.powersetCard k).filter
      fun e ↦ ∀ u ∈ e, ∀ v ∈ e, u ≠ v → u.1 ≠ v.1 := rfl

/-- Membership characterization for edges of `partiteHypergraph k a`. -/
@[simp, grind =]
theorem mem_edges_partiteHypergraph_iff {k : ℕ} {a : Fin (k + 1) → ℕ}
    {e : Finset (Σ i : Fin (k + 1), Fin (a i))} :
    e ∈ (partiteHypergraph k a).edges ↔
      e.card = k ∧ ∀ u ∈ e, ∀ v ∈ e, u ≠ v → u.1 ≠ v.1 := by
  simp [edges_partiteHypergraph, Finset.mem_powersetCard]

private lemma sigma_fst_eq_cast {α : Type*} {β : α → Type*} {x : Σ a, β a} {i : α}
    (h : x.1 = i) : (⟨i, h ▸ x.2⟩ : Σ a, β a) = x := by
  rcases x with ⟨j, y⟩
  dsimp only at h
  subst h
  rfl

/-- The number of edges of `partiteHypergraph k a` equals `partiteProdSum k a`, including when
some parts have size `0` or when `k` exceeds the total number of vertices. -/
theorem card_edges_partiteHypergraph (k : ℕ) (a : Fin (k + 1) → ℕ) :
    #(partiteHypergraph k a).edges = partiteProdSum k a := by
  classical
  let T := Σ i : Fin (k + 1), (j : ↥(Finset.univ.erase i)) → Fin (a j.1)
  have hT_card : Fintype.card T = partiteProdSum k a := by
    rw [Fintype.card_sigma, partiteProdSum_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact Finset.prod_coe_sort (Finset.univ.erase i) a
  let edgeOf : T → Finset (Σ i : Fin (k + 1), Fin (a i)) := fun p ↦
    (Finset.univ : Finset ↥(Finset.univ.erase p.1)).image (fun j ↦ ⟨j.1, p.2 j⟩)
  have hedgeOf_fst : ∀ p : T, (edgeOf p).image Sigma.fst = Finset.univ.erase p.1 := by
    intro p
    ext i
    simp only [edgeOf, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨x, ⟨j, rfl⟩, rfl⟩
      exact ⟨(Finset.mem_erase.mp j.2).1, trivial⟩
    · rintro ⟨hi, _⟩
      exact ⟨⟨i, p.2 ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩⟩,
        ⟨⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩, rfl⟩, rfl⟩
  have hcard_bij : #(Finset.univ : Finset T) = #(partiteHypergraph k a).edges := by
    refine Finset.card_bij (fun p _ ↦ edgeOf p) ?_ ?_ ?_
    · intro p _
      rw [mem_edges_partiteHypergraph_iff]
      refine ⟨?_, ?_⟩
      · have hinj : Function.Injective
            (fun j : ↥(Finset.univ.erase p.1) ↦ (⟨j.1, p.2 j⟩ : Σ i, Fin (a i))) := by
          intro j₁ j₂ h
          exact Subtype.ext (congrArg Sigma.fst h)
        dsimp only [edgeOf]
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe,
          Finset.card_erase_of_mem (Finset.mem_univ p.1), Finset.card_univ, Fintype.card_fin]
        omega
      · intro u hu v hv huv
        simp only [edgeOf, Finset.mem_image, Finset.mem_univ, true_and] at hu hv
        rcases hu with ⟨j₁, rfl⟩
        rcases hv with ⟨j₂, rfl⟩
        intro hfst
        exact huv (by
          have hj : j₁ = j₂ := Subtype.ext hfst
          subst hj
          rfl)
    · rintro ⟨i₁, f₁⟩ _ ⟨i₂, f₂⟩ _ hEq
      have hfst : Finset.univ.erase i₁ = Finset.univ.erase i₂ := by
        calc Finset.univ.erase i₁ = (edgeOf ⟨i₁, f₁⟩).image Sigma.fst :=
              (hedgeOf_fst ⟨i₁, f₁⟩).symm
          _ = (edgeOf ⟨i₂, f₂⟩).image Sigma.fst := by rw [hEq]
          _ = Finset.univ.erase i₂ := hedgeOf_fst ⟨i₂, f₂⟩
      have hi : i₁ = i₂ := by
        by_contra hne
        have hmem : i₁ ∈ Finset.univ.erase i₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩
        rw [← hfst] at hmem
        exact (Finset.mem_erase.mp hmem).1 rfl
      subst hi
      congr 1
      funext j
      have hmem : (⟨j.1, f₁ j⟩ : Σ i, Fin (a i)) ∈ edgeOf ⟨i₁, f₂⟩ := by
        rw [← hEq]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      simp only [edgeOf, Finset.mem_image, Finset.mem_univ, true_and] at hmem
      rcases hmem with ⟨j', hj'⟩
      have hjj' : j' = j := Subtype.ext (congrArg Sigma.fst hj')
      subst hjj'
      exact (eq_of_heq (Sigma.ext_iff.mp hj').2).symm
    · intro e he
      rw [mem_edges_partiteHypergraph_iff] at he
      rcases he with ⟨he_card, hrain⟩
      have hinj : Set.InjOn Sigma.fst (e : Set (Σ i : Fin (k + 1), Fin (a i))) := by
        intro u hu v hv huv
        by_contra hne
        exact hrain u hu v hv hne huv
      have himg_card : (e.image Sigma.fst).card = k := by
        rw [Finset.card_image_of_injOn hinj, he_card]
      have hsdiff_card : (Finset.univ \ e.image Sigma.fst).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          himg_card]
        omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hsdiff_card
      have himg_eq : e.image Sigma.fst = Finset.univ.erase i₀ := by
        ext i
        rw [Finset.mem_erase]
        have hi_iff : i ∈ Finset.univ \ e.image Sigma.fst ↔ i = i₀ := by
          rw [hi₀, Finset.mem_singleton]
        constructor
        · intro hi
          refine ⟨fun h ↦ ?_, Finset.mem_univ i⟩
          have hmem : i ∈ Finset.univ \ e.image Sigma.fst := hi_iff.mpr h
          exact (Finset.mem_sdiff.mp hmem).2 hi
        · rintro ⟨hne, _⟩
          by_contra hnot
          have hmem : i ∈ Finset.univ \ e.image Sigma.fst :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩
          exact hne (hi_iff.mp hmem)
      have hex : ∀ j : ↥(Finset.univ.erase i₀), ∃ u ∈ e, u.1 = j.1 := fun j ↦ by
        have hj : j.1 ∈ e.image Sigma.fst := himg_eq.symm ▸ j.2
        exact Finset.mem_image.mp hj
      let u : ↥(Finset.univ.erase i₀) → Σ i : Fin (k + 1), Fin (a i) :=
        fun j ↦ Classical.choose (hex j)
      have hu_mem : ∀ j, u j ∈ e := fun j ↦ (Classical.choose_spec (hex j)).1
      have hu_fst : ∀ j, (u j).1 = j.1 := fun j ↦ (Classical.choose_spec (hex j)).2
      let f : (j : ↥(Finset.univ.erase i₀)) → Fin (a j.1) :=
        fun j ↦ hu_fst j ▸ (u j).2
      refine ⟨⟨i₀, f⟩, Finset.mem_univ _, ?_⟩
      ext v
      simp only [edgeOf, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩
        have hEq : (⟨j.1, f j⟩ : Σ i, Fin (a i)) = u j := sigma_fst_eq_cast (hu_fst j)
        rw [hEq]
        exact hu_mem j
      · intro hv
        have hv_mem : v.1 ∈ Finset.univ.erase i₀ := himg_eq ▸ Finset.mem_image_of_mem Sigma.fst hv
        let j : ↥(Finset.univ.erase i₀) := ⟨v.1, hv_mem⟩
        refine ⟨j, ?_⟩
        have hEq : (⟨j.1, f j⟩ : Σ i, Fin (a i)) = u j := sigma_fst_eq_cast (hu_fst j)
        rw [hEq]
        exact hinj (hu_mem j) hv (hu_fst j)
  rw [← hcard_bij, Finset.card_univ, hT_card]

/-- Exponential upper bound `partiteProdSum k a ≤ 2 ^ (∑ i, a i)`. -/
theorem partiteProdSum_le_two_pow (k : ℕ) (a : Fin (k + 1) → ℕ) :
    partiteProdSum k a ≤ 2 ^ (∑ i, a i) := by
  rw [← card_edges_partiteHypergraph]
  have hle := (partiteHypergraph k a).card_edges_le
  have hcard : Fintype.card (Σ i : Fin (k + 1), Fin (a i)) = ∑ i, a i := by
    simp [Fintype.card_sigma]
  rw [hcard] at hle
  set n := ∑ i, a i
  rcases le_or_gt k n with hkn | hnk
  · have hsum : n.choose k ≤ ∑ j ∈ Finset.range (n + 1), n.choose j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
    rw [Nat.sum_range_choose] at hsum
    exact hle.trans hsum
  · rw [Nat.choose_eq_zero_of_lt hnk] at hle
    exact hle.trans (Nat.zero_le _)

/-- The maximum `g(d)` of `partiteProdSum k a` over all `k ≥ 1` and all `(k + 1)`-partitions
`a` of `d` into nonnegative integers. -/
noncomputable def partiteProdMax (d : ℕ) : ℕ :=
  sSup {m | ∃ k ≥ 1, ∃ a : Fin (k + 1) → ℕ, (∑ i, a i) = d ∧ partiteProdSum k a = m}

/-- Definitional unfolding of `partiteProdMax`. -/
lemma partiteProdMax_def (d : ℕ) :
    partiteProdMax d =
      sSup {m | ∃ k ≥ 1, ∃ a : Fin (k + 1) → ℕ, (∑ i, a i) = d ∧ partiteProdSum k a = m} := rfl

private lemma partiteProdSet_bddAbove (d : ℕ) :
    BddAbove {m | ∃ k ≥ 1, ∃ a : Fin (k + 1) → ℕ, (∑ i, a i) = d ∧ partiteProdSum k a = m} := by
  refine ⟨2 ^ d, ?_⟩
  rintro m ⟨k, _, a, hsum, rfl⟩
  rw [← hsum]
  exact partiteProdSum_le_two_pow k a

private lemma partiteProdSet_nonempty (d : ℕ) :
    {m | ∃ k ≥ 1, ∃ a : Fin (k + 1) → ℕ, (∑ i, a i) = d ∧ partiteProdSum k a = m}.Nonempty := by
  let a : Fin 2 → ℕ := fun i ↦ if i = 0 then d else 0
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  refine ⟨d, 1, le_rfl, a, ?_, ?_⟩
  · simp [a]
  · rw [partiteProdSum_def, Fin.sum_univ_two, he0, he1]
    simp [a]

/-- Every `(k + 1)`-partition of `d` with `k ≥ 1` satisfies `partiteProdSum k a ≤ partiteProdMax d`.
-/
theorem partiteProdSum_le_partiteProdMax {d k : ℕ} (hk : 1 ≤ k) (a : Fin (k + 1) → ℕ)
    (hsum : (∑ i, a i) = d) : partiteProdSum k a ≤ partiteProdMax d :=
  le_csSup (partiteProdSet_bddAbove d) ⟨k, hk, a, hsum, rfl⟩

/-- The maximum `partiteProdMax d` is attained by some `k ≥ 1` and partition `a` of `d`. -/
theorem exists_eq_partiteProdMax (d : ℕ) :
    ∃ k ≥ 1, ∃ a : Fin (k + 1) → ℕ, (∑ i, a i) = d ∧ partiteProdSum k a = partiteProdMax d :=
  Nat.sSup_mem (partiteProdSet_nonempty d) (partiteProdSet_bddAbove d)

/-- Trivial lower bound `d ≤ partiteProdMax d`. -/
theorem le_partiteProdMax (d : ℕ) : d ≤ partiteProdMax d := by
  let a : Fin 2 → ℕ := fun i ↦ if i = 0 then d else 0
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  have hsum : (∑ i, a i) = d := by simp [a]
  have hprod : partiteProdSum 1 a = d := by
    rw [partiteProdSum_def, Fin.sum_univ_two, he0, he1]
    simp [a]
  exact (le_of_eq hprod.symm).trans (partiteProdSum_le_partiteProdMax (k := 1) le_rfl a hsum)

end PartitionFunctional

/-! ### 2. Lower bound `g(d) ≤ L(d)` via hypercube augmentations -/

section AugmentationLowerBound

/-- For every `d` and `ε > 0`, for all sufficiently large `n`, any binary code `C ⊆ {0, 1}^n` of
cardinality at least `ε * 2^n` contains at least `g(d)` vertices in some `d`-dimensional subcube.
-/
theorem exists_subcube_card_ge_partiteProdMax {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ C : Finset (Fin n → Bool),
      ε * (2 : ℝ) ^ n ≤ (C.card : ℝ) →
      ∃ c : Subcube (Fin n), c.dim = d ∧ partiteProdMax d ≤ (C.filter (· ∈ c.verts)).card := by
  classical
  obtain ⟨k, _, a, hsum, hmax⟩ := exists_eq_partiteProdMax d
  let H := partiteHypergraph k a
  have hpart : ∀ e ∈ H.edges, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → u.1 ≠ v.1 :=
    fun e he ↦ (mem_edges_partiteHypergraph_iff.mp he).2
  obtain ⟨n₀, hn₀⟩ := exists_augmentation_embeds_of_card_ge H Sigma.fst hpart hε
  refine ⟨n₀, fun n hn C hcard ↦ ?_⟩
  obtain ⟨r, hkr, f, hf⟩ := hn₀ n hn C hcard
  obtain ⟨c, hcdim, hccard⟩ := augmentation_embeds_subcube_le hkr C f hf
  have hdim : c.dim = d := by
    rw [hcdim, Fintype.card_sigma]
    simpa [Fintype.card_fin] using hsum
  have h_edges : #H.edges = partiteProdMax d := by
    rw [card_edges_partiteHypergraph, hmax]
  exact ⟨c, hdim, h_edges ▸ hccard⟩

/-- For every `d ≥ 2`, `partiteProdMax d ≤ posDensityListBound d`. -/
theorem partiteProdMax_le_posDensityListBound {d : ℕ} (hd : 2 ≤ d) :
    partiteProdMax d ≤ posDensityListBound d := by
  classical
  obtain ⟨ε, hε, hC⟩ := hasPosDensityCode_posDensityListBound d
  obtain ⟨n₀, hn₀⟩ := exists_subcube_card_ge_partiteProdMax (d := d) hε
  obtain ⟨C, hdec, hcard⟩ := hC n₀
  obtain ⟨c, hcdim, hccard⟩ := hn₀ n₀ le_rfl C hcard
  have hc_pos : 0 < (C.filter (· ∈ c.verts)).card := by
    have h2 : 2 ≤ (C.filter (· ∈ c.verts)).card :=
      hd.trans ((le_partiteProdMax d).trans hccard)
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hc_pos
  rw [Finset.mem_filter] at hw
  have hcfin : c.IsFiniteDim := Subcube.isFiniteDim_of_finite c
  let I : Finset (Fin n₀) := hcfin.freeFinset
  have hI_card : I.card = d := hcfin.card_freeFinset.trans hcdim
  have hc_eq : Subcube.ofVertexFinset w I = c :=
    Subcube.ofVertexFinset_mem_verts_freeFinset hw.2 hcfin
  have hfilt : C.filter (· ∈ c.verts) = C.filter (fun u ↦ ∀ j, j ∉ I → u j = w j) := by
    ext u
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ ↦ ?_
    rw [← hc_eq, Subcube.mem_verts_ofVertexFinset_iff]
  have hsub_le : (C.filter (· ∈ c.verts)).card ≤ posDensityListBound d := by
    rw [hfilt]
    exact hdec w hw.1 I hI_card
  exact hccard.trans hsub_le

end AugmentationLowerBound

/-! ### 3. Optimization of `partiteProdSum` and exact evaluations of `g(d)` -/

section Optimization

private lemma partiteProdSum_eq_prod_erase_of_eq_zero {k : ℕ} {a : Fin (k + 1) → ℕ}
    {i₀ : Fin (k + 1)} (hi₀ : a i₀ = 0) :
    partiteProdSum k a = ∏ j ∈ Finset.univ.erase i₀, a j := by
  rw [partiteProdSum_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hzero : ∑ i ∈ Finset.univ.erase i₀, ∏ j ∈ Finset.univ.erase i, a j = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi₀_mem : i₀ ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1.symm, Finset.mem_univ i₀⟩
    exact Finset.prod_eq_zero hi₀_mem hi₀
  omega

private lemma cube_le_three_pow (m : ℕ) : m ^ 3 ≤ 3 ^ m := by
  rcases Nat.lt_or_ge m 3 with hm | hm
  · interval_cases m <;> decide
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    clear hm
    induction k with
    | zero => decide
    | succ k ih =>
      have hstep : (k + 1 + 3) ^ 3 ≤ 3 * (k + 3) ^ 3 := by
        calc (k + 1 + 3) ^ 3 = k ^ 3 + 12 * k ^ 2 + 48 * k + 64 := by ring
          _ ≤ 3 * k ^ 3 + 27 * k ^ 2 + 81 * k + 81 := by omega
          _ = 3 * (k + 3) ^ 3 := by ring
      calc (k + 1 + 3) ^ 3 ≤ 3 * (k + 3) ^ 3 := hstep
        _ ≤ 3 * 3 ^ (k + 3) := Nat.mul_le_mul_left 3 ih
        _ = 3 ^ ((k + 3) + 1) := (pow_succ' 3 (k + 3)).symm
        _ = 3 ^ (k + 1 + 3) := by ring_nf

private lemma partiteProdSum_cube_le_three_pow_of_eq_zero {k d : ℕ} {a : Fin (k + 1) → ℕ}
    (hsum : (∑ i, a i) = d) {i₀ : Fin (k + 1)} (hi₀ : a i₀ = 0) :
    (partiteProdSum k a) ^ 3 ≤ 3 ^ d := by
  rw [partiteProdSum_eq_prod_erase_of_eq_zero hi₀, ← Finset.prod_pow]
  calc ∏ j ∈ Finset.univ.erase i₀, (a j) ^ 3
      ≤ ∏ j ∈ Finset.univ.erase i₀, 3 ^ (a j) :=
        Finset.prod_le_prod fun j _ ↦ cube_le_three_pow (a j)
    _ = 3 ^ (∑ j ∈ Finset.univ.erase i₀, a j) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ 3 ^ d := by
      refine Nat.pow_le_pow_right (by decide) ?_
      rw [← hsum]
      exact Finset.sum_le_sum_of_subset (Finset.erase_subset i₀ Finset.univ)

private def prodEraseSum (m : ℕ) (a : Fin m → ℕ) : ℕ :=
  ∑ i : Fin m, ∏ j ∈ Finset.univ.erase i, a j

private lemma prodEraseSum_comp_equiv {m : ℕ} (a : Fin m → ℕ) (e : Fin m ≃ Fin m) :
    prodEraseSum m (a ∘ e) = prodEraseSum m a := by
  dsimp only [prodEraseSum]
  refine Eq.trans ?_ (Equiv.sum_comp e (fun i ↦ ∏ j ∈ Finset.univ.erase i, a j))
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.prod_bij (fun j _ ↦ e j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_erase] at hj ⊢
    exact ⟨fun h ↦ hj.1 (e.injective h), Finset.mem_univ _⟩
  · intro j₁ _ j₂ _ h
    exact e.injective h
  · intro j' hj'
    rw [Finset.mem_erase] at hj'
    refine ⟨e.symm j', Finset.mem_erase.mpr ⟨fun h ↦ hj'.1 ?_, Finset.mem_univ _⟩,
      e.apply_symm_apply j'⟩
    rw [← h, e.apply_symm_apply]
  · intro j _
    rfl

private lemma prodEraseSum_cons (m x : ℕ) (c : Fin m → ℕ) :
    prodEraseSum (m + 1) (Fin.cons x c) = (∏ j : Fin m, c j) + x * prodEraseSum m c := by
  dsimp only [prodEraseSum]
  rw [Fin.sum_univ_succ]
  congr 1
  · symm
    refine Finset.prod_bij (fun j _ ↦ j.succ) ?_ ?_ ?_ ?_
    · intro j _
      exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, Finset.mem_univ _⟩
    · intro j₁ _ j₂ _ h
      exact Fin.succ_injective m h
    · intro i hi
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      exact ⟨i.pred hi0, Finset.mem_univ _, Fin.succ_pred i hi0⟩
    · intro j _
      simp
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h0 : (0 : Fin (m + 1)) ∈ Finset.univ.erase i.succ :=
      Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero i).symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ h0, Fin.cons_zero]
    congr 1
    symm
    refine Finset.prod_bij (fun j _ ↦ j.succ) ?_ ?_ ?_ ?_
    · intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j,
        Finset.mem_erase.mpr ⟨fun h ↦ hji (Fin.succ_injective m h), Finset.mem_univ _⟩⟩
    · intro j₁ _ j₂ _ h
      exact Fin.succ_injective m h
    · intro j' hj'
      have hj'0 : j' ≠ 0 := (Finset.mem_erase.mp hj').1
      have hj'i : j' ≠ i.succ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj').2).1
      refine ⟨j'.pred hj'0, Finset.mem_erase.mpr ⟨fun h ↦ hj'i ?_, Finset.mem_univ _⟩,
        Fin.succ_pred j' hj'0⟩
      rw [← h, Fin.succ_pred]
    · intro j _
      simp

private lemma partiteProdSum_split_cons (k y : ℕ) (hy : 2 ≤ y) (c : Fin k → ℕ) :
    partiteProdSum k (Fin.cons (2 + y) c) ≤ partiteProdSum (k + 1) (Fin.cons 2 (Fin.cons y c)) := by
  have h1 : partiteProdSum k (Fin.cons (2 + y) c) =
      (∏ j : Fin k, c j) + (2 + y) * prodEraseSum k c :=
    prodEraseSum_cons k (2 + y) c
  have h2 : partiteProdSum (k + 1) (Fin.cons 2 (Fin.cons y c)) =
      (∏ j : Fin (k + 1), Fin.cons y c j) + 2 * prodEraseSum (k + 1) (Fin.cons y c) :=
    prodEraseSum_cons (k + 1) 2 (Fin.cons y c)
  rw [h1, h2, Fin.prod_univ_succ, Fin.cons_zero, prodEraseSum_cons]
  simp only [Fin.cons_succ]
  have h1y : 1 ≤ 2 + y := by omega
  have h2y : 2 + y ≤ 2 * y := by omega
  calc (∏ j : Fin k, c j) + (2 + y) * prodEraseSum k c
      = 1 * (∏ j : Fin k, c j) + (2 + y) * prodEraseSum k c := by ring
    _ ≤ (2 + y) * (∏ j : Fin k, c j) + (2 * y) * prodEraseSum k c := by gcongr
    _ = y * (∏ j : Fin k, c j) + 2 * ((∏ j : Fin k, c j) + y * prodEraseSum k c) := by ring

private lemma exists_one_two_three_ge_of_pos :
    ∀ (N k : ℕ), 1 ≤ k → ∀ (a : Fin (k + 1) → ℕ),
      (∀ i, 1 ≤ a i) → (∑ i, (a i - 3)) = N →
      ∃ k' ≥ 1, ∃ b : Fin (k' + 1) → ℕ,
        (∀ i, 1 ≤ b i ∧ b i ≤ 3) ∧ (∑ i, b i) = (∑ i, a i) ∧
        partiteProdSum k a ≤ partiteProdSum k' b := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro k hk a hpos hN
    by_cases hle3 : ∀ i, a i ≤ 3
    · exact ⟨k, hk, a, fun i ↦ ⟨hpos i, hle3 i⟩, rfl, le_rfl⟩
    · push Not at hle3
      obtain ⟨i₀, hi₀⟩ := hle3
      let e : Fin (k + 1) ≃ Fin (k + 1) := Equiv.swap 0 i₀
      let a' : Fin (k + 1) → ℕ := a ∘ e
      have ha'0 : 4 ≤ a' 0 := by
        simp only [a', e, Function.comp_apply, Equiv.swap_apply_left]
        omega
      let y : ℕ := a' 0 - 2
      have hy : 2 ≤ y := by omega
      have ha'0_eq : a' 0 = 2 + y := by omega
      let c : Fin k → ℕ := fun j ↦ a' j.succ
      let b : Fin (k + 2) → ℕ := Fin.cons 2 (Fin.cons y c)
      have ha'_eq : a' = Fin.cons (2 + y) c := by
        rw [← ha'0_eq]
        exact (Fin.cons_self_tail a').symm
      have hb_pos : ∀ i, 1 ≤ b i := by
        intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [b]
        · refine Fin.cases ?_ (fun l ↦ ?_) j
          · simp [b]; omega
          · simp only [b, Fin.cons_succ]
            exact hpos (e l.succ)
      have hb_sum : (∑ i, b i) = ∑ i, a i := by
        have hsum_a' : (∑ i, a' i) = ∑ i, a i := Equiv.sum_comp e a
        rw [← hsum_a', ha'_eq]
        simp only [b, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        omega
      have hb_pot : (∑ i, (b i - 3)) < N := by
        have hN_a' : (∑ i, (a' i - 3)) = N := (Equiv.sum_comp e (fun i ↦ a i - 3)).trans hN
        rw [← hN_a', ha'_eq]
        simp only [b, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        omega
      have hprod_le : partiteProdSum k a ≤ partiteProdSum (k + 1) b := by
        have hperm : partiteProdSum k a' = partiteProdSum k a := prodEraseSum_comp_equiv a e
        rw [← hperm, ha'_eq]
        exact partiteProdSum_split_cons k y hy c
      obtain ⟨k', hk', b', hb'13, hb'sum, hb'prod⟩ :=
        ih (∑ i, (b i - 3)) hb_pot (k + 1) (by omega) b hb_pos rfl
      exact ⟨k', hk', b', hb'13, hb'sum.trans hb_sum, hprod_le.trans hb'prod⟩

private lemma six_mul_partiteProdSum_of_le_three {k : ℕ} {a : Fin (k + 1) → ℕ}
    (ha : ∀ i, 1 ≤ a i ∧ a i ≤ 3) :
    let u := #(Finset.univ.filter fun i ↦ a i = 1)
    let t := #(Finset.univ.filter fun i ↦ a i = 2)
    let s := #(Finset.univ.filter fun i ↦ a i = 3)
    u + t + s = k + 1 ∧ u + 2 * t + 3 * s = ∑ i, a i ∧
      6 * partiteProdSum k a = (6 * u + 3 * t + 2 * s) * 2 ^ t * 3 ^ s := by
  let U := Finset.univ.filter fun i : Fin (k + 1) ↦ a i = 1
  let T := Finset.univ.filter fun i : Fin (k + 1) ↦ a i = 2
  let S := Finset.univ.filter fun i : Fin (k + 1) ↦ a i = 3
  have hUT : Disjoint U T := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    rw [Finset.mem_filter] at h1 h2; omega
  have hUS : Disjoint U S := Finset.disjoint_left.mpr fun i h1 h3 ↦ by
    rw [Finset.mem_filter] at h1 h3; omega
  have hTS : Disjoint T S := Finset.disjoint_left.mpr fun i h2 h3 ↦ by
    rw [Finset.mem_filter] at h2 h3; omega
  have hUTS : Disjoint (U ∪ T) S := Finset.disjoint_union_left.mpr ⟨hUS, hTS⟩
  have huniv : U ∪ T ∪ S = Finset.univ := by
    ext i
    simp only [U, T, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hi := ha i
    omega
  have hcard : #U + #T + #S = k + 1 := by
    rw [← Finset.card_union_of_disjoint hUT, ← Finset.card_union_of_disjoint hUTS, huniv,
      Finset.card_univ, Fintype.card_fin]
  have hsum : #U + 2 * #T + 3 * #S = ∑ i, a i := by
    have hU_sum : ∑ i ∈ U, a i = #U := by
      have : ∑ i ∈ U, a i = ∑ _i ∈ U, 1 :=
        Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
      simp [this]
    have hT_sum : ∑ i ∈ T, a i = 2 * #T := by
      have : ∑ i ∈ T, a i = ∑ _i ∈ T, 2 :=
        Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
      simp [this, mul_comm]
    have hS_sum : ∑ i ∈ S, a i = 3 * #S := by
      have : ∑ i ∈ S, a i = ∑ _i ∈ S, 3 :=
        Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
      simp [this, mul_comm]
    rw [← huniv, Finset.sum_union hUTS, Finset.sum_union hUT, hU_sum, hT_sum, hS_sum]
  have hprod_univ : ∏ i : Fin (k + 1), a i = 2 ^ #T * 3 ^ #S := by
    have hU_prod : ∏ i ∈ U, a i = 1 := by
      have : ∏ i ∈ U, a i = ∏ _i ∈ U, 1 :=
        Finset.prod_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
      simp [this]
    have hT_prod : ∏ i ∈ T, a i = 2 ^ #T := by
      have : ∏ i ∈ T, a i = ∏ _i ∈ T, 2 :=
        Finset.prod_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
      simp [this]
    have hS_prod : ∏ i ∈ S, a i = 3 ^ #S := by
      have : ∏ i ∈ S, a i = ∏ _i ∈ S, 3 :=
        Finset.prod_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
      simp [this]
    rw [← huniv, Finset.prod_union hUTS, Finset.prod_union hUT,
      hU_prod, hT_prod, hS_prod, one_mul]
  refine ⟨hcard, hsum, ?_⟩
  rw [partiteProdSum_def, Finset.mul_sum]
  nth_rw 1 [← huniv]
  rw [Finset.sum_union hUTS, Finset.sum_union hUT]
  have hterm : ∀ i : Fin (k + 1), a i * (∏ j ∈ Finset.univ.erase i, a j) = 2 ^ #T * 3 ^ #S := by
    intro i
    rw [Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i), hprod_univ]
  have hU_mul : ∑ i ∈ U, 6 * ∏ j ∈ Finset.univ.erase i, a j = (6 * #U) * (2 ^ #T * 3 ^ #S) := by
    have hcon : ∑ i ∈ U, 6 * ∏ j ∈ Finset.univ.erase i, a j = ∑ _i ∈ U, 6 * (2 ^ #T * 3 ^ #S) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : a i = 1 := (Finset.mem_filter.mp hi).2
      have ht := hterm i
      rw [hi1, one_mul] at ht
      rw [ht]
    rw [hcon, Finset.sum_const, smul_eq_mul]
    ring
  have hT_mul : ∑ i ∈ T, 6 * ∏ j ∈ Finset.univ.erase i, a j = (3 * #T) * (2 ^ #T * 3 ^ #S) := by
    have hcon : ∑ i ∈ T, 6 * ∏ j ∈ Finset.univ.erase i, a j = ∑ _i ∈ T, 3 * (2 ^ #T * 3 ^ #S) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi2 : a i = 2 := (Finset.mem_filter.mp hi).2
      have ht := hterm i
      rw [hi2] at ht
      calc 6 * ∏ j ∈ Finset.univ.erase i, a j
          = 3 * (2 * ∏ j ∈ Finset.univ.erase i, a j) := by ring
        _ = 3 * (2 ^ #T * 3 ^ #S) := by rw [ht]
    rw [hcon, Finset.sum_const, smul_eq_mul]
    ring
  have hS_mul : ∑ i ∈ S, 6 * ∏ j ∈ Finset.univ.erase i, a j = (2 * #S) * (2 ^ #T * 3 ^ #S) := by
    have hcon : ∑ i ∈ S, 6 * ∏ j ∈ Finset.univ.erase i, a j = ∑ _i ∈ S, 2 * (2 ^ #T * 3 ^ #S) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi3 : a i = 3 := (Finset.mem_filter.mp hi).2
      have ht := hterm i
      rw [hi3] at ht
      calc 6 * ∏ j ∈ Finset.univ.erase i, a j
          = 2 * (3 * ∏ j ∈ Finset.univ.erase i, a j) := by ring
        _ = 2 * (2 ^ #T * 3 ^ #S) := by rw [ht]
    rw [hcon, Finset.sum_const, smul_eq_mul]
    ring
  rw [hU_mul, hT_mul, hS_mul]
  ring

private lemma le_of_cube_le_three_pow {d target m : ℕ} (hm : m ^ 3 ≤ 3 ^ d)
    (hcut : 3 ^ d < (target + 1) ^ 3) : m ≤ target := by
  by_contra hlt
  have h1 : target + 1 ≤ m := Nat.lt_of_not_ge hlt
  have h2 : (target + 1) ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left h1 3
  omega

private lemma partiteProdMax_le_of_small {d target : ℕ} (hd : d ≤ 10)
    (hcut : 3 ^ d < (target + 1) ^ 3)
    (hpos : ∀ u : Fin 11, ∀ t : Fin 6, ∀ s : Fin 4,
      u.1 + 2 * t.1 + 3 * s.1 = d → 2 ≤ u.1 + t.1 + s.1 →
      (6 * u.1 + 3 * t.1 + 2 * s.1) * 2 ^ t.1 * 3 ^ s.1 ≤ 6 * target) :
    partiteProdMax d ≤ target := by
  obtain ⟨k, hk, a, hsum, hmax⟩ := exists_eq_partiteProdMax d
  rw [← hmax]
  by_cases hall : ∀ i, 1 ≤ a i
  · obtain ⟨k', hk', b, hb13, hbsum, hbprod⟩ :=
      exists_one_two_three_ge_of_pos (∑ i, (a i - 3)) k hk a hall rfl
    have hbsumd : (∑ i, b i) = d := hbsum.trans hsum
    obtain ⟨hcard, hsumUTS, h6⟩ := six_mul_partiteProdSum_of_le_three hb13
    set u := #(Finset.univ.filter fun i ↦ b i = 1)
    set t := #(Finset.univ.filter fun i ↦ b i = 2)
    set s := #(Finset.univ.filter fun i ↦ b i = 3)
    have hu11 : u < 11 := by omega
    have ht6 : t < 6 := by omega
    have hs4 : s < 4 := by omega
    have h2 : 2 ≤ u + t + s := by omega
    have hbound := hpos ⟨u, hu11⟩ ⟨t, ht6⟩ ⟨s, hs4⟩ (hsumUTS.trans hbsumd) h2
    have h6le : 6 * partiteProdSum k' b ≤ 6 * target := by
      dsimp only at hbound
      omega
    exact hbprod.trans (by omega)
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hi₀0 : a i₀ = 0 := by omega
    exact le_of_cube_le_three_pow (partiteProdSum_cube_le_three_pow_of_eq_zero hsum hi₀0) hcut

/-- Exact evaluation `g(2) = 2`. -/
theorem partiteProdMax_two : partiteProdMax 2 = 2 := by
  apply le_antisymm
  · exact partiteProdMax_le_of_small (by omega) (by decide) (by decide)
  · let a : Fin 2 → ℕ := ![2, 0]
    have hsum : (∑ i, a i) = 2 := by decide
    have hprod : partiteProdSum 1 a = 2 := by decide
    exact (le_of_eq hprod.symm).trans (partiteProdSum_le_partiteProdMax (k := 1) le_rfl a hsum)

/-- Exact evaluation `g(3) = 3`. -/
theorem partiteProdMax_three : partiteProdMax 3 = 3 := by
  apply le_antisymm
  · exact partiteProdMax_le_of_small (by omega) (by decide) (by decide)
  · let a : Fin 2 → ℕ := ![3, 0]
    have hsum : (∑ i, a i) = 3 := by decide
    have hprod : partiteProdSum 1 a = 3 := by decide
    exact (le_of_eq hprod.symm).trans (partiteProdSum_le_partiteProdMax (k := 1) le_rfl a hsum)

/-- Exact evaluation `g(4) = 5`. -/
theorem partiteProdMax_four : partiteProdMax 4 = 5 := by
  apply le_antisymm
  · exact partiteProdMax_le_of_small (by omega) (by decide) (by decide)
  · let a : Fin 3 → ℕ := ![2, 1, 1]
    have hsum : (∑ i, a i) = 4 := by decide
    have hprod : partiteProdSum 2 a = 5 := by decide
    exact (le_of_eq hprod.symm).trans (partiteProdSum_le_partiteProdMax (k := 2) (by omega) a hsum)

/-- Exact evaluation `g(5) = 8`. -/
theorem partiteProdMax_five : partiteProdMax 5 = 8 := by
  apply le_antisymm
  · exact partiteProdMax_le_of_small (by omega) (by decide) (by decide)
  · let a : Fin 3 → ℕ := ![2, 2, 1]
    have hsum : (∑ i, a i) = 5 := by decide
    have hprod : partiteProdSum 2 a = 8 := by decide
    exact (le_of_eq hprod.symm).trans (partiteProdSum_le_partiteProdMax (k := 2) (by omega) a hsum)

/-- Exact evaluation `g(6) = 12`. -/
theorem partiteProdMax_six : partiteProdMax 6 = 12 := by
  apply le_antisymm
  · exact partiteProdMax_le_of_small (by omega) (by decide) (by decide)
  · let a : Fin 3 → ℕ := ![2, 2, 2]
    have hsum : (∑ i, a i) = 6 := by decide
    have hprod : partiteProdSum 2 a = 12 := by decide
    exact (le_of_eq hprod.symm).trans (partiteProdSum_le_partiteProdMax (k := 2) (by omega) a hsum)

/-- Exact evaluation `g(7) = 20`. -/
theorem partiteProdMax_seven : partiteProdMax 7 = 20 := by
  apply le_antisymm
  · exact partiteProdMax_le_of_small (by omega) (by decide) (by decide)
  · let a : Fin 4 → ℕ := ![2, 2, 2, 1]
    have hsum : (∑ i, a i) = 7 := by decide
    have hprod : partiteProdSum 3 a = 20 := by decide
    exact (le_of_eq hprod.symm).trans (partiteProdSum_le_partiteProdMax (k := 3) (by omega) a hsum)

/-- Exact evaluation `g(8) = 32`. -/
theorem partiteProdMax_eight : partiteProdMax 8 = 32 := by
  apply le_antisymm
  · exact partiteProdMax_le_of_small (by omega) (by decide) (by decide)
  · let a : Fin 4 → ℕ := ![2, 2, 2, 2]
    have hsum : (∑ i, a i) = 8 := by decide
    have hprod : partiteProdSum 3 a = 32 := by decide
    exact (le_of_eq hprod.symm).trans (partiteProdSum_le_partiteProdMax (k := 3) (by omega) a hsum)

/-- Exact evaluation `g(9) = 48`. -/
theorem partiteProdMax_nine : partiteProdMax 9 = 48 := by
  apply le_antisymm
  · exact partiteProdMax_le_of_small (by omega) (by decide) (by decide)
  · let a : Fin 5 → ℕ := ![2, 2, 2, 2, 1]
    have hsum : (∑ i, a i) = 9 := by decide
    have hprod : partiteProdSum 4 a = 48 := by decide
    exact (le_of_eq hprod.symm).trans (partiteProdSum_le_partiteProdMax (k := 4) (by omega) a hsum)

/-- Exact evaluation `g(10) = 80`. -/
theorem partiteProdMax_ten : partiteProdMax 10 = 80 := by
  apply le_antisymm
  · exact partiteProdMax_le_of_small (by omega) (by decide) (by decide)
  · let a : Fin 5 → ℕ := ![2, 2, 2, 2, 2]
    have hsum : (∑ i, a i) = 10 := by decide
    have hprod : partiteProdSum 4 a = 80 := by decide
    exact (le_of_eq hprod.symm).trans (partiteProdSum_le_partiteProdMax (k := 4) (by omega) a hsum)

private lemma triple_bound_three_mul_small {m u t s : ℕ} (hm : 20 ≤ m) (hu : u ≤ 1)
    (ht : t ≤ 2) (hsum : u + 2 * t + 3 * s = 3 * m) :
    (6 * u + 3 * t + 2 * s) * 2 ^ t * 3 ^ s ≤ 2 * m * 3 ^ m := by
  interval_cases u <;> interval_cases t
  · have hs : s = m := by omega
    subst hs
    norm_num
  · omega
  · omega
  · omega
  · have hs : s = m - 1 := by omega
    have hm1 : 1 ≤ m := by omega
    have hpow : 3 ^ m = 3 * 3 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    rw [hs, hpow]
    have hlin : (6 * 1 + 3 * 1 + 2 * (m - 1)) * 2 ^ 1 ≤ 2 * m * 3 := by omega
    calc (6 * 1 + 3 * 1 + 2 * (m - 1)) * 2 ^ 1 * 3 ^ (m - 1)
        ≤ (2 * m * 3) * 3 ^ (m - 1) := Nat.mul_le_mul_right _ hlin
      _ = 2 * m * (3 * 3 ^ (m - 1)) := by ring
  · omega

private lemma triple_bound_three_mul_elim_t {m u t s : ℕ} (hm : 20 ≤ m) (hu : u ≤ 1)
    (hsum : u + 2 * t + 3 * s = 3 * m) :
    (6 * u + 3 * t + 2 * s) * 2 ^ t * 3 ^ s ≤ 2 * m * 3 ^ m := by
  induction t using Nat.strong_induction_on generalizing s with
  | ind t ih =>
    by_cases ht : t ≤ 2
    · exact triple_bound_three_mul_small hm hu ht hsum
    · have ht3 : 3 ≤ t := by omega
      have h3A : 3 * (6 * u + 3 * t + 2 * s) = 6 * m + 16 * u + 5 * t := by omega
      have hA : 45 ≤ 6 * u + 3 * t + 2 * s := by omega
      have hstep_coeff :
          8 * (6 * u + 3 * t + 2 * s) ≤ 9 * (6 * u + 3 * (t - 3) + 2 * (s + 2)) := by omega
      have hpow2 : 2 ^ t = 8 * 2 ^ (t - 3) := by
        conv_lhs => rw [show t = (t - 3) + 3 by omega, pow_add]
        ring
      have hpow3 : 3 ^ (s + 2) = 9 * 3 ^ s := by rw [pow_add]; ring
      have hstep :
          (6 * u + 3 * t + 2 * s) * 2 ^ t * 3 ^ s ≤
            (6 * u + 3 * (t - 3) + 2 * (s + 2)) * 2 ^ (t - 3) * 3 ^ (s + 2) := by
        calc (6 * u + 3 * t + 2 * s) * 2 ^ t * 3 ^ s
            = (8 * (6 * u + 3 * t + 2 * s)) * 2 ^ (t - 3) * 3 ^ s := by rw [hpow2]; ring
          _ ≤ (9 * (6 * u + 3 * (t - 3) + 2 * (s + 2))) * 2 ^ (t - 3) * 3 ^ s := by
              gcongr
          _ = (6 * u + 3 * (t - 3) + 2 * (s + 2)) * 2 ^ (t - 3) * 3 ^ (s + 2) := by
              rw [hpow3]; ring
      exact hstep.trans (ih (t - 3) (by omega) (by omega))

private lemma triple_bound_three_mul {m u t s : ℕ} (hm : 20 ≤ m)
    (hsum : u + 2 * t + 3 * s = 3 * m) :
    (6 * u + 3 * t + 2 * s) * 2 ^ t * 3 ^ s ≤ 2 * m * 3 ^ m := by
  induction u using Nat.strong_induction_on generalizing t with
  | ind u ih =>
    by_cases hu : u ≤ 1
    · exact triple_bound_three_mul_elim_t hm hu hsum
    · have hu2 : 2 ≤ u := by omega
      have h3A : 3 * (6 * u + 3 * t + 2 * s) = 6 * m + 16 * u + 5 * t := by omega
      have hA : 18 ≤ 6 * u + 3 * t + 2 * s := by omega
      have hstep_coeff :
          6 * u + 3 * t + 2 * s ≤ 2 * (6 * (u - 2) + 3 * (t + 1) + 2 * s) := by omega
      have hpow2 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ']
      have hstep :
          (6 * u + 3 * t + 2 * s) * 2 ^ t * 3 ^ s ≤
            (6 * (u - 2) + 3 * (t + 1) + 2 * s) * 2 ^ (t + 1) * 3 ^ s := by
        calc (6 * u + 3 * t + 2 * s) * 2 ^ t * 3 ^ s
            ≤ (2 * (6 * (u - 2) + 3 * (t + 1) + 2 * s)) * 2 ^ t * 3 ^ s := by gcongr
          _ = (6 * (u - 2) + 3 * (t + 1) + 2 * s) * 2 ^ (t + 1) * 3 ^ s := by
              rw [hpow2]; ring
      exact hstep.trans (ih (u - 2) (by omega) (by omega))

private lemma mul_three_pow_le_partiteProdMax_of_dvd {d : ℕ} (hd : 6 ≤ d) (h3 : 3 ∣ d) :
    d * 3 ^ ((d - 6) / 3) ≤ partiteProdMax d := by
  obtain ⟨m, rfl⟩ := h3
  have hm2 : 2 ≤ m := by omega
  let k : ℕ := m - 1
  have hk : 1 ≤ k := by omega
  have hk1 : k + 1 = m := by omega
  let a : Fin (k + 1) → ℕ := fun _ ↦ 3
  have hsum : (∑ i, a i) = 3 * m := by
    simp [a, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hk1]
    ring
  have hprod : partiteProdSum k a = (3 * m) * 3 ^ ((3 * m - 6) / 3) := by
    rw [partiteProdSum_def]
    have hconst : ∀ i : Fin (k + 1), ∏ j ∈ Finset.univ.erase i, a j = 3 ^ k := fun i ↦ by
      simp [a, Finset.prod_const, Finset.card_erase_of_mem, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl fun i _ ↦ hconst i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, hk1]
    have hdiv : (3 * m - 6) / 3 = m - 2 := by omega
    have hk_eq : k = (m - 2) + 1 := by omega
    rw [hdiv, hk_eq, pow_succ']
    ring
  exact hprod ▸ partiteProdSum_le_partiteProdMax hk a hsum

/-- Exact evaluation `g(d) = d * 3 ^ ((d - 6) / 3)` for every `d ≥ 60` divisible by `3`. -/
theorem partiteProdMax_of_three_dvd_of_ge {d : ℕ} (hd : 60 ≤ d) (h3 : 3 ∣ d) :
    partiteProdMax d = d * 3 ^ ((d - 6) / 3) := by
  apply le_antisymm
  · obtain ⟨k, hk, a, hsum, hmax⟩ := exists_eq_partiteProdMax d
    rw [← hmax]
    obtain ⟨m, rfl⟩ := h3
    have hm20 : 20 ≤ m := by omega
    have htarget : 3 * m * 3 ^ ((3 * m - 6) / 3) = m * 3 ^ (m - 1) := by
      have hdiv : (3 * m - 6) / 3 = m - 2 := by omega
      have hpow : 3 ^ (m - 1) = 3 * 3 ^ (m - 2) := by
        conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
      rw [hdiv, hpow]
      ring
    rw [htarget]
    by_cases hall : ∀ i, 1 ≤ a i
    · obtain ⟨k', hk', b, hb13, hbsum, hbprod⟩ :=
        exists_one_two_three_ge_of_pos (∑ i, (a i - 3)) k hk a hall rfl
      have hbsumd : (∑ i, b i) = 3 * m := hbsum.trans hsum
      obtain ⟨_, hsumUTS, h6⟩ := six_mul_partiteProdSum_of_le_three hb13
      have hbound := triple_bound_three_mul hm20 (hsumUTS.trans hbsumd)
      have hpow3 : 3 ^ m = 3 * 3 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      rw [hpow3] at hbound
      have h6le : 6 * partiteProdSum k' b ≤ 6 * (m * 3 ^ (m - 1)) := by
        calc 6 * partiteProdSum k' b ≤ 2 * m * (3 * 3 ^ (m - 1)) := h6 ▸ hbound
          _ = 6 * (m * 3 ^ (m - 1)) := by ring
      exact hbprod.trans (by omega)
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have hcube := partiteProdSum_cube_le_three_pow_of_eq_zero hsum (by omega : a i₀ = 0)
      have hpow_le : 3 ^ (3 * m) ≤ (m * 3 ^ (m - 1)) ^ 3 := by
        have h3m : 3 ^ m ≤ m * 3 ^ (m - 1) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
          exact Nat.mul_le_mul_right _ (by omega)
        calc 3 ^ (3 * m) = (3 ^ m) ^ 3 := by rw [mul_comm, pow_mul]
          _ ≤ (m * 3 ^ (m - 1)) ^ 3 := Nat.pow_le_pow_left h3m 3
      have hle_cube : (partiteProdSum k a) ^ 3 ≤ (m * 3 ^ (m - 1)) ^ 3 := hcube.trans hpow_le
      by_contra hgt
      have hlt : m * 3 ^ (m - 1) < partiteProdSum k a := Nat.lt_of_not_ge hgt
      have hcube_lt : (m * 3 ^ (m - 1)) ^ 3 < (partiteProdSum k a) ^ 3 :=
        Nat.pow_lt_pow_left hlt (by decide : 3 ≠ 0)
      omega
  · exact mul_three_pow_le_partiteProdMax_of_dvd (by omega) h3

end Optimization

/-! ### 4. Lower bounds on `L(d)` for small and general `d` -/

section LowerBoundCorollaries

/-- Lower bound `2 ≤ L(2)`. -/
theorem two_le_posDensityListBound_two : 2 ≤ posDensityListBound 2 :=
  (le_of_eq partiteProdMax_two.symm).trans (partiteProdMax_le_posDensityListBound (by omega))

/-- Lower bound `3 ≤ L(3)`. -/
theorem three_le_posDensityListBound_three : 3 ≤ posDensityListBound 3 :=
  (le_of_eq partiteProdMax_three.symm).trans (partiteProdMax_le_posDensityListBound (by omega))

/-- Lower bound `5 ≤ L(4)`. -/
theorem five_le_posDensityListBound_four : 5 ≤ posDensityListBound 4 :=
  (le_of_eq partiteProdMax_four.symm).trans (partiteProdMax_le_posDensityListBound (by omega))

/-- Lower bound `8 ≤ L(5)`. -/
theorem eight_le_posDensityListBound_five : 8 ≤ posDensityListBound 5 :=
  (le_of_eq partiteProdMax_five.symm).trans (partiteProdMax_le_posDensityListBound (by omega))

/-- For every `ε > 0`, for all sufficiently large `n`, any binary code `C ⊆ {0, 1}^n` of
cardinality at least `ε * 2^n` contains at least `8` vertices in some `5`-dimensional subcube. -/
theorem exists_five_subcube_eight_of_card_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ C : Finset (Fin n → Bool),
      ε * (2 : ℝ) ^ n ≤ (C.card : ℝ) →
      ∃ c : Subcube (Fin n), c.dim = 5 ∧ 8 ≤ (C.filter (· ∈ c.verts)).card := by
  obtain ⟨n₀, hn₀⟩ := exists_subcube_card_ge_partiteProdMax (d := 5) hε
  exact ⟨n₀, fun n hn C hcard ↦ by
    obtain ⟨c, hdim, hle⟩ := hn₀ n hn C hcard
    exact ⟨c, hdim, partiteProdMax_five ▸ hle⟩⟩

/-- Lower bound `12 ≤ L(6)`. -/
theorem twelve_le_posDensityListBound_six : 12 ≤ posDensityListBound 6 :=
  (le_of_eq partiteProdMax_six.symm).trans (partiteProdMax_le_posDensityListBound (by omega))

/-- Lower bound `20 ≤ L(7)`. -/
theorem twenty_le_posDensityListBound_seven : 20 ≤ posDensityListBound 7 :=
  (le_of_eq partiteProdMax_seven.symm).trans (partiteProdMax_le_posDensityListBound (by omega))

/-- Lower bound `32 ≤ L(8)`. -/
theorem thirtyTwo_le_posDensityListBound_eight : 32 ≤ posDensityListBound 8 :=
  (le_of_eq partiteProdMax_eight.symm).trans (partiteProdMax_le_posDensityListBound (by omega))

/-- Lower bound `48 ≤ L(9)`. -/
theorem fortyEight_le_posDensityListBound_nine : 48 ≤ posDensityListBound 9 :=
  (le_of_eq partiteProdMax_nine.symm).trans (partiteProdMax_le_posDensityListBound (by omega))

/-- Lower bound `80 ≤ L(10)`. -/
theorem eighty_le_posDensityListBound_ten : 80 ≤ posDensityListBound 10 :=
  (le_of_eq partiteProdMax_ten.symm).trans (partiteProdMax_le_posDensityListBound (by omega))

/-- Lower bound `d * 3 ^ ((d - 6) / 3) ≤ L(d)` for every `d ≥ 6` divisible by `3`. -/
theorem mul_three_pow_le_posDensityListBound_of_dvd {d : ℕ} (hd : 6 ≤ d) (h3 : 3 ∣ d) :
    d * 3 ^ ((d - 6) / 3) ≤ posDensityListBound d :=
  (mul_three_pow_le_partiteProdMax_of_dvd hd h3).trans
    (partiteProdMax_le_posDensityListBound (by omega))

/-- Lower bound `4 * (k + 3) * 3 ^ (k - 1) ≤ L(3 * k + 4)` for `k ≥ 1`, realized by a partition
into two parts of size `2` and `k` parts of size `3`. -/
theorem posDensityListBound_mod_three_eq_one {k : ℕ} (hk : 1 ≤ k) :
    4 * (k + 3) * 3 ^ (k - 1) ≤ posDensityListBound (3 * k + 4) := by
  let a : Fin (k + 2) → ℕ := Fin.cons 2 (Fin.cons 2 (fun _ : Fin k ↦ 3))
  have ha13 : ∀ i, 1 ≤ a i ∧ a i ≤ 3 := fun i ↦ by
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun _ ↦ ?_) j) i
    · simp [a]
    · simp [a]
    · simp [a]
  have hsum : (∑ i, a i) = 3 * k + 4 := by
    simp [a, Fin.sum_univ_succ, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    omega
  have hU : #(Finset.univ.filter fun i : Fin (k + 2) ↦ a i = 1) = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun _ ↦ ?_) j) i
    · simp [a]
    · simp [a]
    · simp [a]
  have hT : #(Finset.univ.filter fun i : Fin (k + 2) ↦ a i = 2) = 2 := by
    have hfilt : (Finset.univ.filter fun i : Fin (k + 2) ↦ a i = 2) = {0, Fin.succ 0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun l ↦ ?_) j) i
      · simp [a]
      · simp [a]
      · simp only [a, Fin.cons_succ]
        constructor
        · intro h
          omega
        · rintro (h | h)
          · exact absurd h (Fin.succ_ne_zero _)
          · exact absurd (Fin.succ_injective _ h) (Fin.succ_ne_zero l)
    rw [hfilt, Finset.card_pair (Fin.succ_ne_zero 0).symm]
  have hS : #(Finset.univ.filter fun i : Fin (k + 2) ↦ a i = 3) = k := by
    have hcard_uts := (six_mul_partiteProdSum_of_le_three ha13).1
    change #(Finset.univ.filter fun i : Fin (k + 2) ↦ a i = 1) +
      #(Finset.univ.filter fun i : Fin (k + 2) ↦ a i = 2) +
      #(Finset.univ.filter fun i : Fin (k + 2) ↦ a i = 3) = (k + 1) + 1 at hcard_uts
    omega
  have h6 := (six_mul_partiteProdSum_of_le_three ha13).2.2
  rw [hU, hT, hS] at h6
  have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  rw [hpow] at h6
  have hprod_eq : partiteProdSum (k + 1) a = 4 * (k + 3) * 3 ^ (k - 1) := by
    have h6' : 6 * partiteProdSum (k + 1) a = 6 * (4 * (k + 3) * 3 ^ (k - 1)) := by
      calc 6 * partiteProdSum (k + 1) a
          = (6 * 0 + 3 * 2 + 2 * k) * 2 ^ 2 * (3 * 3 ^ (k - 1)) := h6
        _ = 6 * (4 * (k + 3) * 3 ^ (k - 1)) := by ring
    omega
  have hmax := hprod_eq ▸ partiteProdSum_le_partiteProdMax (k := k + 1) (by omega) a hsum
  exact hmax.trans (partiteProdMax_le_posDensityListBound (by omega))

/-- Lower bound `(2 * k + 3) * 3 ^ (k - 1) ≤ L(3 * k + 2)` for `k ≥ 1`, realized by a partition
into one part of size `2` and `k` parts of size `3`. -/
theorem posDensityListBound_mod_three_eq_two {k : ℕ} (hk : 1 ≤ k) :
    (2 * k + 3) * 3 ^ (k - 1) ≤ posDensityListBound (3 * k + 2) := by
  let a : Fin (k + 1) → ℕ := Fin.cons 2 (fun _ : Fin k ↦ 3)
  have ha13 : ∀ i, 1 ≤ a i ∧ a i ≤ 3 := fun i ↦ by
    refine Fin.cases ?_ (fun _ ↦ ?_) i
    · simp [a]
    · simp [a]
  have hsum : (∑ i, a i) = 3 * k + 2 := by
    simp [a, Fin.sum_univ_succ, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    omega
  have hU : #(Finset.univ.filter fun i : Fin (k + 1) ↦ a i = 1) = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    refine Fin.cases ?_ (fun _ ↦ ?_) i
    · simp [a]
    · simp [a]
  have hT : #(Finset.univ.filter fun i : Fin (k + 1) ↦ a i = 2) = 1 := by
    have hfilt : (Finset.univ.filter fun i : Fin (k + 1) ↦ a i = 2) = {0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine Fin.cases (by simp [a]) (fun l ↦ ?_) i
      simp [a, Fin.succ_ne_zero l]
    rw [hfilt, Finset.card_singleton]
  have hS : #(Finset.univ.filter fun i : Fin (k + 1) ↦ a i = 3) = k := by
    have hcard_uts := (six_mul_partiteProdSum_of_le_three ha13).1
    omega
  have h6 := (six_mul_partiteProdSum_of_le_three ha13).2.2
  rw [hU, hT, hS] at h6
  have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  rw [hpow] at h6
  have hprod_eq : partiteProdSum k a = (2 * k + 3) * 3 ^ (k - 1) := by
    have h6' : 6 * partiteProdSum k a = 6 * ((2 * k + 3) * 3 ^ (k - 1)) := by
      calc 6 * partiteProdSum k a
          = (6 * 0 + 3 * 1 + 2 * k) * 2 ^ 1 * (3 * 3 ^ (k - 1)) := h6
        _ = 6 * ((2 * k + 3) * 3 ^ (k - 1)) := by ring
    omega
  have hmax := hprod_eq ▸ partiteProdSum_le_partiteProdMax hk a hsum
  exact hmax.trans (partiteProdMax_le_posDensityListBound (by omega))

end LowerBoundCorollaries

end Papers.arxiv_2403_16319
