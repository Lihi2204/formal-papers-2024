module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Eichhorn, Samir Khan, Johan
   Ugander, Christina Lee Yu, "Low-order outcomes and clustered designs: combining design and
   analysis for causal inference under network interference", arXiv:2405.07979 (v1),
   https://arxiv.org/abs/2405.07979. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07979.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Literature Outcome Model Reparametrizations (Section 2.1, Remark 1)

Reparametrization of standard network-interference outcome models from the causal inference
literature into the low-order monomial basis (`2_model.tex:44-71`):

1. Linear-in-treated-neighbors (`holtz2020reducing` / `gui2015network`): `β = 1`.
2. Incoming-edge pairwise interactions (`deng2024unbiased`): `β = 2`.
3. Labeled neighborhood motif combinations (`shankar2024b` / `yuan2021causal`): order `β` equal
   to maximum motif size.
4. Sharpness check (`not_hasLowOrderInteractions_one_quadraticNeighborCount`): nonlinear
   functions `Γ(# treated neighbors)` such as `Γ(k) = k^2` have nonzero quadratic interaction
   coefficients (`β = 2`, not `β = 1`), whereas affine `Γ` has `β = 1`.

## Main declarations

* `Papers.arxiv_2405_07979.hasLowOrderInteractions_one_linearNeighborModel`
* `Papers.arxiv_2405_07979.hasLowOrderInteractions_one_affineNeighborCount`
* `Papers.arxiv_2405_07979.not_hasLowOrderInteractions_one_quadraticNeighborCount`
* `Papers.arxiv_2405_07979.hasLowOrderInteractions_two_edgeInteractionModel`
* `Papers.arxiv_2405_07979.hasLowOrderInteractions_motifModel`

## Source correspondence

* `2_model.tex` (`arXiv:2405.07979v1`): Remark 1
  (`2_model.tex:44-71`).

## Formalization Notes

In `2_model.tex:56`, `Y_i(z) = α_i + δ_i z_i + Γ(# of treated neighbors)` with an arbitrary
function `Γ` is described as having order `β = 1`; for nonlinear `Γ` (`Γ(k) = k^2` on two
neighbors, `not_hasLowOrderInteractions_one_quadraticNeighborCount`), `c_{0, {1, 2}} = 2 ≠ 0`,
whereas affine `Γ(k) = a_i + b_i k` has `β = 1`
(`hasLowOrderInteractions_one_affineNeighborCount`). In `2_model.tex:60-68`, when the
incoming-edge sum ranges over all `j ∈ N_i` including `j = i`, `c_{i, {i}}` equals
`(∑_{j ∈ N_i} γ_{j,i}) + δ_{i,i} + ζ_{i,i}` (reducing to `∑_{j ∈ N_i} γ_{j,i}` when
`δ_{i,i} = ζ_{i,i} = 0`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2405_07979

open scoped Finset

section LiteratureModels

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Linear-in-treated-neighbors outcome model `α_i + δ z_i + (γ / d_i) ∑_{j ∈ N_i \ {i}} z_j`
has neighborhood interference and `β = 1` low-order interactions (`2_model.tex:46-55`). -/
theorem hasLowOrderInteractions_one_linearNeighborModel (G : Digraph V) [DecidableRel G.Adj]
    (hloop : ∀ i, G.Adj i i) (α : V → ℝ) (δ γ : ℝ) :
    let Y : V → (V → Bool) → ℝ := fun i z ↦
      α i + δ * treatInd (z i) +
        γ / (#(inNbhd G i) : ℝ) * ∑ j ∈ inNbhd G i \ {i}, treatInd (z j)
    HasNeighborhoodInterference G Y ∧ HasLowOrderInteractions G Y 1 ∧
      ∀ i, monomialCoeff G Y i ∅ = α i ∧ monomialCoeff G Y i {i} = δ ∧
        ∀ j ∈ inNbhd G i, j ≠ i → monomialCoeff G Y i {j} = γ / (#(inNbhd G i) : ℝ) := by
  intro Y
  have hNI : HasNeighborhoodInterference G Y := by
    rw [hasNeighborhoodInterference_iff]
    intro i z z' hzz'
    dsimp [Y]
    rw [hzz' i (mem_inNbhd_iff.mpr (hloop i))]
    congr 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hzz' j (Finset.mem_sdiff.mp hj).1]
  let c : V → Finset V → ℝ := fun i S ↦
    if S = ∅ then α i
    else if S = {i} then δ
    else if ∃ j ∈ inNbhd G i, j ≠ i ∧ S = {j} then γ / (#(inNbhd G i) : ℝ)
    else 0
  have hsum : ∀ i z, Y i z = ∑ S ∈ (inNbhd G i).powerset, c i S * ∏ j ∈ S, treatInd (z j) := by
    intro i z
    have hi : i ∈ inNbhd G i := mem_inNbhd_iff.mpr (hloop i)
    have hsplit : (inNbhd G i).powerset =
        insert ∅ (insert {i} (((inNbhd G i \ {i}).map ⟨singleton, Finset.singleton_injective⟩) ∪
          ((inNbhd G i).powerset.filter fun S ↦ 1 < #S))) := by
      ext S
      simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_union, Finset.mem_map,
        Finset.mem_sdiff, Finset.mem_singleton, Function.Embedding.coeFn_mk, Finset.mem_filter]
      constructor
      · intro hS
        rcases Nat.lt_trichotomy #S 1 with h0 | h1 | hgt
        · left; exact Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h0)
        · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
          by_cases hji : j = i
          · right; left; rw [hji]
          · right; right; left; exact ⟨j, ⟨hS (Finset.mem_singleton_self j), hji⟩, rfl⟩
        · right; right; right; exact ⟨hS, hgt⟩
      · rintro (rfl | rfl | ⟨j, ⟨hj, _⟩, rfl⟩ | ⟨hS, _⟩)
        · exact Finset.empty_subset _
        · exact Finset.singleton_subset_iff.mpr hi
        · exact Finset.singleton_subset_iff.mpr hj
        · exact hS
    rw [hsplit, Finset.sum_insert, Finset.sum_insert, Finset.sum_union]
    · have hhigh : ∑ S ∈ (inNbhd G i).powerset.filter (fun S ↦ 1 < #S),
          c i S * (∏ j ∈ S, treatInd (z j)) = 0 := by
        refine Finset.sum_eq_zero fun S hS ↦ ?_
        have hgt : 1 < #S := (Finset.mem_filter.mp hS).2
        have hc0 : c i S = 0 := by
          dsimp [c]
          split_ifs with h1 h2 h3
          · subst h1; simp at hgt
          · subst h2; simp at hgt
          · rcases h3 with ⟨j, _, _, rfl⟩; simp at hgt
          · rfl
        rw [hc0, zero_mul]
      have hmap : ∑ S ∈ (inNbhd G i \ {i}).map ⟨singleton, Finset.singleton_injective⟩,
          c i S * (∏ j ∈ S, treatInd (z j)) =
          γ / (#(inNbhd G i) : ℝ) * ∑ j ∈ inNbhd G i \ {i}, treatInd (z j) := by
        rw [Finset.sum_map, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        obtain ⟨hji, hjne⟩ := Finset.mem_sdiff.mp hj
        rw [Finset.mem_singleton] at hjne
        have hex : ∃ j' ∈ inNbhd G i, j' ≠ i ∧ ({j} : Finset V) = {j'} := ⟨j, hji, hjne, rfl⟩
        have hc1 : c i {j} = γ / (#(inNbhd G i) : ℝ) := by
          simp only [c, Finset.singleton_ne_empty, Finset.singleton_injective.ne hjne, hex,
            ↓reduceIte]
        simp [hc1]
      have hc_emp : c i ∅ = α i := by simp [c]
      have hc_self : c i {i} = δ := by simp [c]
      rw [hhigh, add_zero, hmap, hc_emp, hc_self]
      simp [Y, add_assoc]
    · rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_map.mp hS1 with ⟨j, _, rfl⟩
      have hgt := (Finset.mem_filter.mp hS2).2
      simp at hgt
    · simp only [Finset.mem_union, Finset.mem_map, Finset.mem_sdiff, Finset.mem_singleton,
        Function.Embedding.coeFn_mk, Finset.mem_filter, not_or]
      refine ⟨?_, by simp⟩
      rintro ⟨j, ⟨_, hjne⟩, hEq⟩
      exact hjne (Finset.singleton_injective hEq)
    · simp
  refine ⟨hNI, ?_, ?_⟩
  · rw [hasLowOrderInteractions_iff]
    intro i S hS hgt
    rw [monomialCoeff_eq_of_outcome_eq_sum (hsum i) hS]
    dsimp [c]
    split_ifs with h1 h2 h3
    · subst h1; simp at hgt
    · subst h2; simp at hgt
    · rcases h3 with ⟨j, _, _, rfl⟩; simp at hgt
    · rfl
  · intro i
    have hi : {i} ⊆ inNbhd G i :=
      Finset.singleton_subset_iff.mpr (mem_inNbhd_iff.mpr (hloop i))
    refine ⟨?_, ?_, ?_⟩
    · rw [monomialCoeff_eq_of_outcome_eq_sum (hsum i) (Finset.empty_subset _)]; simp [c]
    · rw [monomialCoeff_eq_of_outcome_eq_sum (hsum i) hi]; simp [c]
    · intro j hj hjne
      rw [monomialCoeff_eq_of_outcome_eq_sum (hsum i) (Finset.singleton_subset_iff.mpr hj)]
      have hex : ∃ j' ∈ inNbhd G i, j' ≠ i ∧ ({j} : Finset V) = {j'} := ⟨j, hj, hjne, rfl⟩
      simp only [c, Finset.singleton_ne_empty, Finset.singleton_injective.ne hjne, hex,
        ↓reduceIte]

/-- Affine-in-treated-neighbor-count model `Y_i(z) = α_i + δ_i z_i + (a_i + b_i · # treated)`
satisfies `HasNeighborhoodInterference` and `HasLowOrderInteractions G Y 1` (`2_model.tex:56`). -/
theorem hasLowOrderInteractions_one_affineNeighborCount (G : Digraph V) [DecidableRel G.Adj]
    (hloop : ∀ i, G.Adj i i) (α δ a b : V → ℝ) :
    let Y : V → (V → Bool) → ℝ := fun i z ↦
      α i + δ i * treatInd (z i) + (a i + b i * ∑ j ∈ inNbhd G i \ {i}, treatInd (z j))
    HasNeighborhoodInterference G Y ∧ HasLowOrderInteractions G Y 1 := by
  intro Y
  have hNI : HasNeighborhoodInterference G Y := by
    rw [hasNeighborhoodInterference_iff]
    intro i z z' hzz'
    dsimp [Y]
    rw [hzz' i (mem_inNbhd_iff.mpr (hloop i))]
    congr 3
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hzz' j (Finset.mem_sdiff.mp hj).1]
  refine ⟨hNI, hasLowOrderInteractions_iff.mpr fun i S hS hgt ↦ ?_⟩
  let c : Finset V → ℝ := fun T ↦
    if T = ∅ then α i + a i
    else if T = {i} then δ i
    else if ∃ j ∈ inNbhd G i, j ≠ i ∧ T = {j} then b i
    else 0
  have hsum : ∀ z, Y i z = ∑ T ∈ (inNbhd G i).powerset, c T * ∏ j ∈ T, treatInd (z j) := by
    intro z
    have hi : i ∈ inNbhd G i := mem_inNbhd_iff.mpr (hloop i)
    have hsplit : (inNbhd G i).powerset =
        insert ∅ (insert {i} (((inNbhd G i \ {i}).map ⟨singleton, Finset.singleton_injective⟩) ∪
          ((inNbhd G i).powerset.filter fun T ↦ 1 < #T))) := by
      ext T
      simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_union, Finset.mem_map,
        Finset.mem_sdiff, Finset.mem_singleton, Function.Embedding.coeFn_mk, Finset.mem_filter]
      constructor
      · intro hT
        rcases Nat.lt_trichotomy #T 1 with h0 | h1 | hgt'
        · left; exact Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h0)
        · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
          by_cases hji : j = i
          · right; left; rw [hji]
          · right; right; left; exact ⟨j, ⟨hT (Finset.mem_singleton_self j), hji⟩, rfl⟩
        · right; right; right; exact ⟨hT, hgt'⟩
      · rintro (rfl | rfl | ⟨j, ⟨hj, _⟩, rfl⟩ | ⟨hT, _⟩)
        · exact Finset.empty_subset _
        · exact Finset.singleton_subset_iff.mpr hi
        · exact Finset.singleton_subset_iff.mpr hj
        · exact hT
    rw [hsplit, Finset.sum_insert, Finset.sum_insert, Finset.sum_union]
    · have hhigh : ∑ T ∈ (inNbhd G i).powerset.filter (fun T ↦ 1 < #T),
          c T * (∏ j ∈ T, treatInd (z j)) = 0 := by
        refine Finset.sum_eq_zero fun T hT ↦ ?_
        have hgt' : 1 < #T := (Finset.mem_filter.mp hT).2
        have hc0 : c T = 0 := by
          dsimp [c]
          split_ifs with h1 h2 h3
          · subst h1; simp at hgt'
          · subst h2; simp at hgt'
          · rcases h3 with ⟨j, _, _, rfl⟩; simp at hgt'
          · rfl
        rw [hc0, zero_mul]
      have hmap : ∑ T ∈ (inNbhd G i \ {i}).map ⟨singleton, Finset.singleton_injective⟩,
          c T * (∏ j ∈ T, treatInd (z j)) =
          b i * ∑ j ∈ inNbhd G i \ {i}, treatInd (z j) := by
        rw [Finset.sum_map, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        obtain ⟨hji, hjne⟩ := Finset.mem_sdiff.mp hj
        rw [Finset.mem_singleton] at hjne
        have hex : ∃ j' ∈ inNbhd G i, j' ≠ i ∧ ({j} : Finset V) = {j'} := ⟨j, hji, hjne, rfl⟩
        have hc1 : c {j} = b i := by
          simp only [c, Finset.singleton_ne_empty, Finset.singleton_injective.ne hjne, hex,
            ↓reduceIte]
        simp [hc1]
      have hc_emp : c ∅ = α i + a i := by simp [c]
      have hc_self : c {i} = δ i := by simp [c]
      rw [hhigh, add_zero, hmap, hc_emp, hc_self]
      simp only [Y, Finset.prod_empty, mul_one, Finset.prod_singleton]
      ring
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_map.mp hT1 with ⟨j, _, rfl⟩
      have hgt' := (Finset.mem_filter.mp hT2).2
      simp at hgt'
    · simp only [Finset.mem_union, Finset.mem_map, Finset.mem_sdiff, Finset.mem_singleton,
        Function.Embedding.coeFn_mk, Finset.mem_filter, not_or]
      refine ⟨?_, by simp⟩
      rintro ⟨j, ⟨_, hjne⟩, hEq⟩
      exact hjne (Finset.singleton_injective hEq)
    · simp
  rw [monomialCoeff_eq_of_outcome_eq_sum hsum hS]
  dsimp [c]
  split_ifs with h1 h2 h3
  · subst h1; simp at hgt
  · subst h2; simp at hgt
  · rcases h3 with ⟨j, _, _, rfl⟩; simp at hgt
  · rfl

/-- Incoming-edge pairwise interaction model `∑_{j ∈ N_i} (α_{j,i} + δ_{j,i} z_j + γ_{j,i} z_i +
ζ_{j,i} z_i z_j)` (`2_model.tex:58-68`) satisfies neighborhood interference and `β = 2`
low-order interactions, with `c_{i, {i}} = (∑_{j ∈ N_i} γ_{j,i}) + δ_{i,i} + ζ_{i,i}`. -/
theorem hasLowOrderInteractions_two_edgeInteractionModel (G : Digraph V) [DecidableRel G.Adj]
    (hloop : ∀ i, G.Adj i i) (α δ γ ζ : V → V → ℝ) :
    let Y : V → (V → Bool) → ℝ := fun i z ↦
      ∑ j ∈ inNbhd G i, (α j i + δ j i * treatInd (z j) + γ j i * treatInd (z i) +
        ζ j i * (treatInd (z i) * treatInd (z j)))
    HasNeighborhoodInterference G Y ∧ HasLowOrderInteractions G Y 2 ∧
      ∀ i, monomialCoeff G Y i ∅ = ∑ j ∈ inNbhd G i, α j i ∧
        monomialCoeff G Y i {i} = (∑ j ∈ inNbhd G i, γ j i) + δ i i + ζ i i ∧
        ∀ j ∈ inNbhd G i, j ≠ i →
          monomialCoeff G Y i {j} = δ j i ∧ monomialCoeff G Y i {i, j} = ζ j i := by
  intro Y
  have hNI : HasNeighborhoodInterference G Y := by
    rw [hasNeighborhoodInterference_iff]
    intro i z z' hzz'
    dsimp [Y]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hzz' j hj, hzz' i (mem_inNbhd_iff.mpr (hloop i))]
  let c : V → Finset V → ℝ := fun i S ↦
    if S = ∅ then ∑ j ∈ inNbhd G i, α j i
    else if S = {i} then (∑ j ∈ inNbhd G i, γ j i) + δ i i + ζ i i
    else ∑ j ∈ inNbhd G i \ {i},
      ((if S = {j} then δ j i else 0) + (if S = {i, j} then ζ j i else 0))
  have hsum : ∀ i z, Y i z = ∑ S ∈ (inNbhd G i).powerset, c i S * ∏ j ∈ S, treatInd (z j) := by
    intro i z
    have hi : i ∈ inNbhd G i := mem_inNbhd_iff.mpr (hloop i)
    have h1 : ({i} : Finset V) ∈ (inNbhd G i).powerset :=
      Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hi)
    have h0 : (∅ : Finset V) ∈ (inNbhd G i).powerset :=
      Finset.mem_powerset.mpr (Finset.empty_subset _)
    have hS : ∑ S ∈ (inNbhd G i).powerset, c i S * (∏ k ∈ S, treatInd (z k)) =
        c i ∅ * 1 + c i {i} * treatInd (z i) +
          ∑ S ∈ ((inNbhd G i).powerset \ {∅}) \ {{i}},
            c i S * (∏ k ∈ S, treatInd (z k)) := by
      rw [← Finset.add_sum_erase _ _ h0]
      have h1' : ({i} : Finset V) ∈ (inNbhd G i).powerset.erase ∅ :=
        Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty i, h1⟩
      rw [← Finset.add_sum_erase _ _ h1']
      simp only [Finset.prod_empty, Finset.prod_singleton, add_assoc,
        Finset.sdiff_singleton_eq_erase]
    rw [hS]
    have hrest : ∑ S ∈ ((inNbhd G i).powerset \ {∅}) \ {{i}},
        c i S * (∏ k ∈ S, treatInd (z k)) =
        ∑ j ∈ inNbhd G i \ {i},
          (δ j i * treatInd (z j) + ζ j i * (treatInd (z i) * treatInd (z j))) := by
      have hexp : ∀ S ∈ ((inNbhd G i).powerset \ {∅}) \ {{i}},
          c i S * (∏ k ∈ S, treatInd (z k)) =
          ∑ j ∈ inNbhd G i \ {i},
            ((if S = {j} then δ j i else 0) + (if S = {i, j} then ζ j i else 0)) *
              (∏ k ∈ S, treatInd (z k)) := by
        intro S hSmem
        simp only [Finset.mem_sdiff, Finset.mem_singleton] at hSmem
        have hcS : c i S = ∑ j ∈ inNbhd G i \ {i},
            ((if S = {j} then δ j i else 0) + (if S = {i, j} then ζ j i else 0)) := by
          simp only [c, hSmem.1.2, hSmem.2, ↓reduceIte]
        rw [hcS, Finset.sum_mul]
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨hji, hjne⟩ := Finset.mem_sdiff.mp hj
      rw [Finset.mem_singleton] at hjne
      have hj_mem : ({j} : Finset V) ∈ ((inNbhd G i).powerset \ {∅}) \ {{i}} := by
        simp [hji, Finset.singleton_injective.ne hjne]
      have hij_mem : ({i, j} : Finset V) ∈ ((inNbhd G i).powerset \ {∅}) \ {{i}} := by
        simp only [Finset.mem_sdiff, Finset.mem_powerset, Finset.mem_singleton]
        refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hji⟩,
          Finset.insert_ne_empty _ _⟩, ?_⟩
        intro hEq
        have : j ∈ ({i} : Finset V) :=
          hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
        exact hjne (Finset.mem_singleton.mp this)
      simp_rw [add_mul]
      rw [Finset.sum_add_distrib, Finset.sum_eq_single {j}, Finset.sum_eq_single {i, j}]
      · simp [Finset.prod_pair (Ne.symm hjne)]
      · intro S _ hSne; simp [hSne]
      · intro h; exact False.elim (h hij_mem)
      · intro S _ hSne; simp [hSne]
      · intro h; exact False.elim (h hj_mem)
    rw [hrest]
    have hc0 : c i ∅ = ∑ j ∈ inNbhd G i, α j i := by simp [c]
    have hc1 : c i {i} = (∑ j ∈ inNbhd G i, γ j i) + δ i i + ζ i i := by simp [c]
    rw [hc0, hc1]
    have hsplit_nbhd : ∑ j ∈ inNbhd G i,
        (α j i + δ j i * treatInd (z j) + γ j i * treatInd (z i) +
          ζ j i * (treatInd (z i) * treatInd (z j))) =
        (α i i + δ i i * treatInd (z i) + γ i i * treatInd (z i) +
          ζ i i * (treatInd (z i) * treatInd (z i))) +
        ∑ j ∈ inNbhd G i \ {i},
          (α j i + δ j i * treatInd (z j) + γ j i * treatInd (z i) +
            ζ j i * (treatInd (z i) * treatInd (z j))) := by
      rw [Finset.sdiff_singleton_eq_erase, ← Finset.add_sum_erase _ _ hi]
    dsimp [Y]
    rw [hsplit_nbhd, treatInd_mul_self]
    have hα : ∑ j ∈ inNbhd G i, α j i = α i i + ∑ j ∈ inNbhd G i \ {i}, α j i := by
      rw [Finset.sdiff_singleton_eq_erase, ← Finset.add_sum_erase _ _ hi]
    have hγ : ∑ j ∈ inNbhd G i, γ j i = γ i i + ∑ j ∈ inNbhd G i \ {i}, γ j i := by
      rw [Finset.sdiff_singleton_eq_erase, ← Finset.add_sum_erase _ _ hi]
    rw [hα, hγ]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  refine ⟨hNI, ?_, ?_⟩
  · rw [hasLowOrderInteractions_iff]
    intro i S hS hgt
    rw [monomialCoeff_eq_of_outcome_eq_sum (hsum i) hS]
    have hne0 : S ≠ ∅ := by rintro rfl; simp at hgt
    have hne1 : S ≠ {i} := by rintro rfl; simp at hgt
    simp only [c, hne0, hne1, ↓reduceIte, Finset.sum_add_distrib]
    have h1 : (∑ j ∈ inNbhd G i \ {i}, if S = {j} then δ j i else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hnej : S ≠ {j} := by rintro rfl; simp at hgt
      simp [hnej]
    have h2 : (∑ j ∈ inNbhd G i \ {i}, if S = {i, j} then ζ j i else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : S ≠ {i, j} := by
        rintro rfl
        have hle : #({i, j} : Finset V) ≤ 2 := Finset.card_insert_le i {j}
        omega
      simp [hne]
    rw [h1, h2, add_zero]
  · intro i
    have hi : i ∈ inNbhd G i := mem_inNbhd_iff.mpr (hloop i)
    refine ⟨?_, ?_, ?_⟩
    · rw [monomialCoeff_eq_of_outcome_eq_sum (hsum i) (Finset.empty_subset _)]; simp [c]
    · rw [monomialCoeff_eq_of_outcome_eq_sum (hsum i) (Finset.singleton_subset_iff.mpr hi)]
      simp [c]
    · intro j hj hjne
      have hjmem : j ∈ inNbhd G i \ {i} :=
        Finset.mem_sdiff.mpr ⟨hj, Finset.notMem_singleton.mpr hjne⟩
      have hij_sub : ({i, j} : Finset V) ⊆ inNbhd G i :=
        Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj⟩
      constructor
      · rw [monomialCoeff_eq_of_outcome_eq_sum (hsum i) (Finset.singleton_subset_iff.mpr hj)]
        simp only [c, Finset.singleton_ne_empty, ↓reduceIte,
          Finset.singleton_injective.ne hjne, Finset.sum_add_distrib]
        have hs1 : (∑ x ∈ inNbhd G i \ {i}, if ({j} : Finset V) = {x} then δ x i else 0) =
            δ j i := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro x _ hxj; simp [Finset.singleton_injective.ne (Ne.symm hxj)]
          · intro h; exact False.elim (h hjmem)
        have hs2 : (∑ x ∈ inNbhd G i \ {i}, if ({j} : Finset V) = {i, x} then ζ x i else 0) =
            0 := by
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          have hne : ({j} : Finset V) ≠ {i, x} := by
            intro hEq
            have : i ∈ ({j} : Finset V) := hEq.symm ▸ Finset.mem_insert_self i {x}
            exact hjne (Finset.mem_singleton.mp this).symm
          simp [hne]
        rw [hs1, hs2, add_zero]
      · rw [monomialCoeff_eq_of_outcome_eq_sum (hsum i) hij_sub]
        have hij_ne_i : ({i, j} : Finset V) ≠ {i} := by
          intro hEq
          have : j ∈ ({i} : Finset V) :=
            hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
          exact hjne (Finset.mem_singleton.mp this)
        simp only [c, Finset.insert_ne_empty, hij_ne_i, ↓reduceIte, Finset.sum_add_distrib]
        have hs1 : (∑ x ∈ inNbhd G i \ {i}, if ({i, j} : Finset V) = {x} then δ x i else 0) =
            0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hxi : x ≠ i := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hx).2
          have hne : ({i, j} : Finset V) ≠ {x} := by
            intro hEq
            have : i ∈ ({x} : Finset V) := hEq ▸ Finset.mem_insert_self i {j}
            exact hxi (Finset.mem_singleton.mp this).symm
          simp [hne]
        have hs2 : (∑ x ∈ inNbhd G i \ {i}, if ({i, j} : Finset V) = {i, x} then ζ x i else 0) =
            ζ j i := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro x hx hxj
            have hxi : x ≠ i := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hx).2
            have hne : ({i, j} : Finset V) ≠ {i, x} := by
              intro hEq
              have hxmem : x ∈ ({i, j} : Finset V) :=
                hEq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
              rcases Finset.mem_insert.mp hxmem with hxi' | hxj'
              · exact hxi hxi'
              · exact hxj (Finset.mem_singleton.mp hxj')
            simp [hne]
          · intro h; exact False.elim (h hjmem)
        rw [hs1, hs2, zero_add]

/-- Any outcome model expressed as a weighted linear combination of labeled-motif indicators on
subsets `M ⊆ N_i` of size at most `β` satisfies `HasNeighborhoodInterference` and
`HasLowOrderInteractions G Y β` (`2_model.tex:70`). -/
theorem hasLowOrderInteractions_motifModel (G : Digraph V) [DecidableRel G.Adj] (β : ℕ)
    (w : V → Finset V → Finset V → ℝ) :
    let Y : V → (V → Bool) → ℝ := fun i z ↦
      ∑ M ∈ (inNbhd G i).powersetCardLe β, ∑ A ∈ M.powerset,
        w i M A * (∏ j ∈ A, treatInd (z j)) * (∏ j ∈ M \ A, (1 - treatInd (z j)))
    HasNeighborhoodInterference G Y ∧ HasLowOrderInteractions G Y β := by
  intro Y
  have hNI : HasNeighborhoodInterference G Y := by
    rw [hasNeighborhoodInterference_iff]
    intro i z z' hzz'
    dsimp [Y]
    refine Finset.sum_congr rfl fun M hM ↦ Finset.sum_congr rfl fun A hA ↦ ?_
    have hMN : M ⊆ inNbhd G i := (Finset.mem_powersetCardLe.mp hM).1
    have hAN : A ⊆ inNbhd G i := (Finset.mem_powerset.mp hA).trans hMN
    have hp1 : (∏ j ∈ A, treatInd (z j)) = ∏ j ∈ A, treatInd (z' j) :=
      Finset.prod_congr rfl fun j hj ↦ by rw [hzz' j (hAN hj)]
    have hp2 : (∏ j ∈ M \ A, (1 - treatInd (z j))) = ∏ j ∈ M \ A, (1 - treatInd (z' j)) :=
      Finset.prod_congr rfl fun j hj ↦ by rw [hzz' j (hMN (Finset.mem_sdiff.mp hj).1)]
    rw [hp1, hp2]
  refine ⟨hNI, hasLowOrderInteractions_iff.mpr fun i S hSN hgt ↦ ?_⟩
  rw [monomialCoeff_of_subset Y i hSN]
  simp only [exposureCoeff_apply, Y, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun M hM ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun A hA ↦ ?_
  have hMcard : #M ≤ β := (Finset.mem_powersetCardLe.mp hM).2
  have hSM : ¬ S ⊆ M := fun hsub ↦ not_le_of_gt hgt ((Finset.card_le_card hsub).trans hMcard)
  obtain ⟨u, huS, huM⟩ := Finset.not_subset.mp hSM
  have huA : u ∉ A := fun h ↦ huM (Finset.mem_powerset.mp hA h)
  have hpart : S.powerset = (S \ {u}).powerset ∪ (S \ {u}).powerset.image (insert u) := by
    ext T
    simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hTS
      by_cases huT : u ∈ T
      · right
        refine ⟨T \ {u}, Finset.sdiff_subset_sdiff hTS (Finset.Subset.refl _), ?_⟩
        simpa [Finset.sdiff_singleton_eq_erase] using Finset.insert_erase huT
      · left
        exact fun x hx ↦ Finset.mem_sdiff.mpr
          ⟨hTS hx, Finset.notMem_singleton.mpr fun h ↦ huT (h ▸ hx)⟩
    · rintro (hsub | ⟨T₀, hsub, rfl⟩)
      · exact hsub.trans Finset.sdiff_subset
      · exact Finset.insert_subset_iff.mpr ⟨huS, hsub.trans Finset.sdiff_subset⟩
  have hdisj : Disjoint (S \ {u}).powerset ((S \ {u}).powerset.image (insert u)) := by
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    rcases Finset.mem_image.mp hT2 with ⟨T₀, _, rfl⟩
    exact Finset.notMem_singleton.mp
      (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self u T₀))).2 rfl
  have hinj : ∀ T₁ ∈ (S \ {u}).powerset, ∀ T₂ ∈ (S \ {u}).powerset,
      insert u T₁ = insert u T₂ → T₁ = T₂ := by
    intro T₁ hT₁ T₂ hT₂ hEq
    have hu₁ : u ∉ T₁ :=
      fun h ↦ Finset.notMem_singleton.mp (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT₁ h)).2 rfl
    have hu₂ : u ∉ T₂ :=
      fun h ↦ Finset.notMem_singleton.mp (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT₂ h)).2 rfl
    calc
      T₁ = (insert u T₁).erase u := (Finset.erase_insert hu₁).symm
      _ = (insert u T₂).erase u := by rw [hEq]
      _ = T₂ := Finset.erase_insert hu₂
  rw [hpart, Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun T hT ↦ ?_
  have huT : u ∉ T :=
    fun h ↦ Finset.notMem_singleton.mp (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT h)).2 rfl
  have hpA : (∏ j ∈ A, treatInd (subsetTreat (insert u T) j)) =
      ∏ j ∈ A, treatInd (subsetTreat T j) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hju : j ≠ u := fun h ↦ huA (h ▸ hj)
    simp [hju]
  have hpM : (∏ j ∈ M \ A, (1 - treatInd (subsetTreat (insert u T) j))) =
      ∏ j ∈ M \ A, (1 - treatInd (subsetTreat T j)) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hju : j ≠ u := fun h ↦ huM (h ▸ (Finset.mem_sdiff.mp hj).1)
    simp [hju]
  have hcard : #(S \ T) = #(S \ insert u T) + 1 := by
    have hEq : S \ T = insert u (S \ insert u T) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨hxS, hxT⟩
        by_cases hxu : x = u
        · left; exact hxu
        · right; exact ⟨hxS, not_or.mpr ⟨hxu, hxT⟩⟩
      · rintro (rfl | ⟨hxS, hx⟩)
        · exact ⟨huS, huT⟩
        · exact ⟨hxS, (not_or.mp hx).2⟩
    rw [hEq, Finset.card_insert_of_notMem]
    simp
  rw [hpA, hpM, hcard, pow_succ]
  ring

end LiteratureModels

/-- Counterexample to the nonlinear-`Γ` remark in `2_model.tex:56`: on `Fin 3` with `G = ⊤`,
`Y_i(z) = (# treated neighbors)^2` (`Γ(k) = k^2`) satisfies neighborhood interference but has
`c_{0, {1, 2}} = 2 ≠ 0`, so it does not satisfy `HasLowOrderInteractions G Y 1`. -/
theorem not_hasLowOrderInteractions_one_quadraticNeighborCount :
    let Y : Fin 3 → (Fin 3 → Bool) → ℝ := fun i z ↦
      (∑ j ∈ inNbhd (⊤ : Digraph (Fin 3)) i \ {i}, treatInd (z j)) ^ 2
    HasNeighborhoodInterference (⊤ : Digraph (Fin 3)) Y ∧
      monomialCoeff (⊤ : Digraph (Fin 3)) Y 0 {1, 2} = 2 ∧
      ¬ HasLowOrderInteractions (⊤ : Digraph (Fin 3)) Y 1 := by
  intro Y
  have hNI : HasNeighborhoodInterference (⊤ : Digraph (Fin 3)) Y := by
    rw [hasNeighborhoodInterference_iff]
    intro i z z' hzz'
    dsimp [Y]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hzz' j (Finset.mem_sdiff.mp hj).1]
  have htop0 : inNbhd (⊤ : Digraph (Fin 3)) 0 = Finset.univ := by ext x; simp
  have hsub : ({1, 2} : Finset (Fin 3)) ⊆ inNbhd (⊤ : Digraph (Fin 3)) 0 := by
    rw [htop0]; exact Finset.subset_univ _
  have hpow : ({1, 2} : Finset (Fin 3)).powerset = {∅, {1}, {2}, {1, 2}} := by decide
  have hnb : inNbhd (⊤ : Digraph (Fin 3)) 0 \ {0} = {1, 2} := by
    rw [htop0]; decide
  have hexp : ∀ T : Finset (Fin 3),
      exposureCoeff Y 0 T = (treatInd (decide (1 ∈ T)) + treatInd (decide (2 ∈ T))) ^ 2 := by
    intro T
    rw [exposureCoeff_apply]
    dsimp [Y]
    rw [hnb, Finset.sum_pair (by decide)]
    simp
  have hcoeff : monomialCoeff (⊤ : Digraph (Fin 3)) Y 0 {1, 2} = 2 := by
    rw [monomialCoeff_of_subset Y 0 hsub, hpow]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hc0 : #(({1, 2} : Finset (Fin 3)) \ ∅) = 2 := by decide
    have hc1 : #(({1, 2} : Finset (Fin 3)) \ {1}) = 1 := by decide
    have hc2 : #(({1, 2} : Finset (Fin 3)) \ {2}) = 1 := by decide
    have hc12 : #(({1, 2} : Finset (Fin 3)) \ {1, 2}) = 0 := by decide
    rw [hc0, hc1, hc2, hc12, hexp ∅, hexp {1}, hexp {2}, hexp {1, 2}]
    have hd01 : (1 : Fin 3) ∉ (∅ : Finset (Fin 3)) := by decide
    have hd02 : (2 : Fin 3) ∉ (∅ : Finset (Fin 3)) := by decide
    have hd11 : (1 : Fin 3) ∈ ({1} : Finset (Fin 3)) := by decide
    have hd12 : (2 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
    have hd21 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
    have hd22 : (2 : Fin 3) ∈ ({2} : Finset (Fin 3)) := by decide
    have hd31 : (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) := by decide
    have hd32 : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) := by decide
    simp only [hd01, hd02, hd11, hd12, hd21, hd22, hd31, hd32, decide_false, decide_true,
      treatInd_false, treatInd_true]
    norm_num
  refine ⟨hNI, hcoeff, fun hLow ↦ ?_⟩
  have hgt : 1 < #({1, 2} : Finset (Fin 3)) := by decide
  have h0 := hasLowOrderInteractions_iff.mp hLow 0 {1, 2} hsub hgt
  linarith

end Papers.arxiv_2405_07979
