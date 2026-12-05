module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liao Qianfen, Liu Weijun, "Generalized
   Cayley graphs and perfect code", arXiv:2401.11180, https://arxiv.org/abs/2401.11180. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GeneralizedCayley
public import PaperLib.Combinatorics.TotalDomination.PerfectCode
public import Mathlib.GroupTheory.Complement
public import Papers.arxiv_2401_11180.SubsetPerfectCode

/-!
# Total Perfect Codes in Generalized Cayley Graphs

Formalization of Section 3 (total perfect codes, subgroup total perfect codes, conjugation and
automorphism stability, and non-invariance witness) of Liao Qianfen and Liu Weijun,
*Generalized Cayley graphs and perfect code* (`arXiv:2401.11180`), over canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers, using only standard Lean axioms.

## Main declarations

- **Subset characterizations**: `isTotalPerfectCode_genCayley_iff_partition`,
  `isTotalPerfectCode_genCayley_tfae_of_finite`,
  `isTotalPerfectCode_genCayley_tfae_of_finite_nonempty`.
- **Subgroup transversals**: `isTotalPerfectCode_subgroup_iff`,
  `isSubgroupTotalPerfectCode_iff_exists_isComplement`,
  `isComplement_right_iff_left_inv_subgroup`, `isComplement_map_right_iff_left_inv`,
  `isTotalPerfectCode_subgroup_iff_left_inv`.
- **Conjugation and automorphism stability**:
  `isGenCayleySubset_and_isTotalPerfectCode_inv_conj_of_mem_fixedSubgroup`,
  `IsSubgroupTotalPerfectCode.inv_conj_of_mem_fixedSubgroup`,
  `isGenCayleySubset_and_isTotalPerfectCode_aut`, `IsSubgroupTotalPerfectCode.map_aut`,
  `isGenCayleySubset_and_isTotalPerfectCode_conj_inv_conj`,
  `IsSubgroupTotalPerfectCode.map_aut_inv_conj`.
- **Non-invariance witness**: `zmodTwoProdSwapAut`,
  `zmodTwoProd_totalPerfectCode_nonInvariant_witness`,
  `exists_isSubgroupTotalPerfectCode_map_ne`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.11180`, Section 3):
- `main.tex:515-527`: subset partition and finite TFAE characterizations.
- `main.tex:529-538`: subgroup total perfect code right/left transversal equivalences.
- `main.tex:540`: stability under fixed-point conjugation and group automorphisms.
- `main.tex:541`: non-invariance witness on `Multiplicative (ZMod 2 × ZMod 2)`.

## Formalization notes

1. Condition `(iii)` of the Section 3 proposition (`main.tex:524`) states
   `(\alpha(X^{-1})\alpha(X))\cap(SS^{-1})=\emptyset`, which fails whenever `X` and `S` are
   nonempty because `1` lies in both factors. The repaired characterization replaces `= \emptyset`
   with `\subseteq \{1\}` (and `= \{1\}` when `X` and `S` are nonempty).
2. Section 3 (`main.tex:540`) transfers the conjugation-and-automorphism proposition
   (`main.tex:280-283`) to subgroup total perfect codes, inheriting its omitted conjugation of the
   image subgroup by `g⁻¹`. The repaired statement concludes that `g⁻¹ H^β g` (rather than `H^β`)
   is a total perfect code of `GC(G, g⁻¹ S^β g, β * α * β⁻¹)`.
-/

public section

namespace Papers.arxiv_2401_11180

open Pointwise SimpleGraph

/-! ### 1. Pointwise Helpers -/

section PointwiseHelpers

variable {G : Type*} [Group G]

private lemma mem_alpha_mul_singleton_iff (α : MulAut G) (X : Set G) (s v : G) :
    v ∈ (α '' X) * {s} ↔ ∃ x ∈ X, α x * s = v := by
  simp only [Set.mem_mul, Set.mem_image, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, rfl, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨α x, ⟨x, hx, rfl⟩, s, rfl, rfl⟩

private lemma alpha_mul_singleton_eq_image (α : MulAut G) (X : Set G) (s : G) :
    (α '' X) * {s} = (fun x ↦ α x * s) '' X := by
  ext v
  rw [mem_alpha_mul_singleton_iff, Set.mem_image]

private lemma card_alpha_mul_singleton (α : MulAut G) (X : Set G) (s : G) :
    Nat.card ((α '' X) * ({s} : Set G)) = Nat.card X := by
  rw [alpha_mul_singleton_eq_image]
  refine Nat.card_congr (Equiv.Set.imageOfInjOn (fun x ↦ α x * s) X ?_).symm
  intro x _ y _ hxy
  exact α.injective (mul_right_cancel hxy)

private lemma mem_alpha_inv_mul_alpha_iff (α : MulAut G) (X : Set G) (z : G) :
    z ∈ (α '' X⁻¹) * (α '' X) ↔ ∃ x₁ ∈ X, ∃ x₂ ∈ X, (α x₁)⁻¹ * α x₂ = z := by
  simp only [Set.mem_mul, Set.mem_image, Set.mem_inv]
  constructor
  · rintro ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨x₂, hx₂, rfl⟩, rfl⟩
    refine ⟨y₁⁻¹, hy₁, x₂, hx₂, ?_⟩
    rw [map_inv, inv_inv]
  · rintro ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    refine ⟨α x₁⁻¹, ⟨x₁⁻¹, by simpa using hx₁, rfl⟩, α x₂, ⟨x₂, hx₂, rfl⟩, ?_⟩
    rw [map_inv]

private lemma mem_mul_inv_iff (S : Set G) (z : G) :
    z ∈ S * S⁻¹ ↔ ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ * s₂⁻¹ = z := by
  simp only [Set.mem_mul, Set.mem_inv]
  constructor
  · rintro ⟨s₁, hs₁, y, hy, rfl⟩
    exact ⟨s₁, hs₁, y⁻¹, hy, by rw [inv_inv]⟩
  · rintro ⟨s₁, hs₁, s₂, hs₂, rfl⟩
    exact ⟨s₁, hs₁, s₂⁻¹, by simpa using hs₂, rfl⟩

private lemma ncard_iUnion_eq_of_partition {α : MulAut G} [Finite G] {S X : Set G}
    (hdisjS : S.PairwiseDisjoint (fun s ↦ (α '' X) * {s})) :
    (⋃ s ∈ S, (α '' X) * {s}).ncard = Nat.card X * S.ncard := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let SF : Finset G := S.toFinset
  have hSF : (SF : Set G) = S := Set.coe_toFinset S
  have hU_coe : (⋃ s ∈ S, (α '' X) * {s}) =
      ((SF.biUnion fun s ↦ ((α '' X) * {s}).toFinset : Finset G) : Set G) := by
    ext v
    simp [SF]
  rw [hU_coe, Set.ncard_coe_finset, Finset.card_biUnion]
  · have hconst : ∀ s ∈ SF, ((α '' X) * ({s} : Set G)).toFinset.card = Nat.card X :=
        fun s _ ↦ by
      rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, card_alpha_mul_singleton]
    have hSFcard : SF.card = S.ncard := by rw [← Set.ncard_coe_finset SF, hSF]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hSFcard, mul_comm]
  · intro s hs t ht hne
    dsimp only [Function.onFun]
    rw [← Finset.disjoint_coe, Set.coe_toFinset, Set.coe_toFinset]
    exact hdisjS (hSF ▸ Finset.mem_coe.mpr hs) (hSF ▸ Finset.mem_coe.mpr ht) hne

end PointwiseHelpers

/-! ### 2. Subset Total Perfect Code Characterizations -/

section SubsetTotalPerfectCode

variable {G : Type*} [Group G]

/-- Partition characterization of total perfect codes in generalized Cayley graphs over arbitrary
groups: `X` is a total perfect code of `genCayley S α` if and only if the translates
`(α '' X) * {s}` (`s ∈ S`) are pairwise disjoint and cover `G`. -/
theorem isTotalPerfectCode_genCayley_iff_partition {α : MulAut G} (hα : α ^ 2 = 1) {S : Set G}
    (hs : MulAut.IsGenCayleySubset α S) (X : Set G) :
    (genCayley S α).IsTotalPerfectCode X ↔
      S.PairwiseDisjoint (fun s ↦ (α '' X) * {s}) ∧ (⋃ s ∈ S, (α '' X) * {s}) = Set.univ := by
  have hAtMost := (atMostOneAdj_tfae hα hs X).out 1 2
  have hCov : ∀ v : G, (v ∈ ⋃ s ∈ S, (α '' X) * {s}) ↔ ∃ x ∈ X, (genCayley S α).Adj v x := by
    intro v
    simp only [Set.mem_iUnion, mem_alpha_mul_singleton_iff]
    constructor
    · rintro ⟨s, hs0, x, hx, hvx⟩
      refine ⟨x, hx, ?_⟩
      rw [adj_comm, genCayley_adj_iff_exists_mul_of_isGenCayleySubset hα hs]
      exact ⟨s, hs0, hvx.symm⟩
    · rintro ⟨x, hx, hadj⟩
      rw [adj_comm, genCayley_adj_iff_exists_mul_of_isGenCayleySubset hα hs] at hadj
      obtain ⟨s, hs0, hvs⟩ := hadj
      exact ⟨s, hs0, x, hx, hvs.symm⟩
  rw [isTotalPerfectCode_iff]
  constructor
  · intro hTPC
    refine ⟨hAtMost.mp fun g x₁ hx₁ x₂ hx₂ h₁ h₂ ↦ ?_, Set.eq_univ_iff_forall.mpr fun v ↦ ?_⟩
    · obtain ⟨c, -, hcuniq⟩ := hTPC g
      exact (hcuniq x₁ ⟨hx₁, h₁⟩).trans (hcuniq x₂ ⟨hx₂, h₂⟩).symm
    · obtain ⟨x, ⟨hx, hadj⟩, -⟩ := hTPC v
      exact (hCov v).mpr ⟨x, hx, hadj⟩
  · rintro ⟨hdisj, huniv⟩ v
    have hv : v ∈ ⋃ s ∈ S, (α '' X) * {s} := huniv ▸ Set.mem_univ v
    obtain ⟨x, hx, hadj⟩ := (hCov v).mp hv
    refine ⟨x, ⟨hx, hadj⟩, fun y ⟨hy, hyadj⟩ ↦ ?_⟩
    exact hAtMost.mpr hdisj v y hy x hx hyadj hadj

/-- Finite-group equivalence characterizing total perfect codes in `genCayley S α` by partition
of `G` into `(α '' X) * {s}` (`s ∈ S`) and by cardinality plus
`((α '' X⁻¹) * (α '' X)) ∩ (S * S⁻¹) ⊆ {1}`. -/
theorem isTotalPerfectCode_genCayley_tfae_of_finite [Finite G] {α : MulAut G} (hα : α ^ 2 = 1)
    {S : Set G} (hs : MulAut.IsGenCayleySubset α S) (X : Set G) :
    List.TFAE
      [ (genCayley S α).IsTotalPerfectCode X,
        S.PairwiseDisjoint (fun s ↦ (α '' X) * {s}) ∧ (⋃ s ∈ S, (α '' X) * {s}) = Set.univ,
        Nat.card G = Nat.card X * S.ncard ∧ ((α '' X⁻¹) * (α '' X)) ∩ (S * S⁻¹) ⊆ {1} ] := by
  have h12 := isTotalPerfectCode_genCayley_iff_partition hα hs X
  have hDis := (atMostOneAdj_tfae hα hs X).out 2 3
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 → 3 := by
    rintro ⟨hdisjS, huniv⟩
    have hcard : Nat.card G = Nat.card X * S.ncard := by
      rw [← Set.ncard_univ (α := G), ← huniv, ncard_iUnion_eq_of_partition hdisjS]
    exact ⟨hcard, hDis.mp hdisjS⟩
  tfae_have 3 → 2 := by
    rintro ⟨hcard, hsub_one⟩
    have hdisjS : S.PairwiseDisjoint (fun s ↦ (α '' X) * {s}) := hDis.mpr hsub_one
    refine ⟨hdisjS, ?_⟩
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    rw [ncard_iUnion_eq_of_partition hdisjS, Set.ncard_univ, hcard]
  tfae_finish

/-- Finite-group equivalence for nonempty `X` and `S`, strengthening the intersection condition to
`((α '' X⁻¹) * (α '' X)) ∩ (S * S⁻¹) = {1}`. -/
theorem isTotalPerfectCode_genCayley_tfae_of_finite_nonempty [Finite G] {α : MulAut G}
    (hα : α ^ 2 = 1) {S : Set G} (hs : MulAut.IsGenCayleySubset α S) {X : Set G}
    (hX : X.Nonempty) (hS : S.Nonempty) :
    List.TFAE
      [ (genCayley S α).IsTotalPerfectCode X,
        S.PairwiseDisjoint (fun s ↦ (α '' X) * {s}) ∧ (⋃ s ∈ S, (α '' X) * {s}) = Set.univ,
        Nat.card G = Nat.card X * S.ncard ∧ ((α '' X⁻¹) * (α '' X)) ∩ (S * S⁻¹) = {1} ] := by
  have hBase := isTotalPerfectCode_genCayley_tfae_of_finite hα hs X
  have hsub : (1 : G) ∈ ((α '' X⁻¹) * (α '' X)) ∩ (S * S⁻¹) := by
    obtain ⟨x, hx⟩ := hX
    obtain ⟨s, hs0⟩ := hS
    exact ⟨(mem_alpha_inv_mul_alpha_iff α X 1).mpr ⟨x, hx, x, hx, inv_mul_cancel _⟩,
      (mem_mul_inv_iff S 1).mpr ⟨s, hs0, s, hs0, mul_inv_cancel _⟩⟩
  have heq :
      (((α '' X⁻¹) * (α '' X)) ∩ (S * S⁻¹) ⊆ {1}) ↔
        (((α '' X⁻¹) * (α '' X)) ∩ (S * S⁻¹) = {1}) :=
    ⟨fun h ↦ Set.Subset.antisymm h (Set.singleton_subset_iff.mpr hsub), fun h ↦ h.subset⟩
  tfae_have 1 ↔ 2 := hBase.out 1 2
  tfae_have 1 ↔ 3 := (hBase.out 1 3).trans (and_congr_right fun _ ↦ heq)
  tfae_finish

end SubsetTotalPerfectCode

/-! ### 3. Subgroup Total Perfect Codes and Transversals -/

section SubgroupTotalPerfectCode

variable {G : Type*} [Group G]

/-- A subgroup `H ≤ G` is a total perfect code of `genCayley S α` (for `α ^ 2 = 1` and
`IsGenCayleySubset α S`) if and only if `S` is a right transversal of `α(H)` in `G`, expressed via
`Subgroup.IsComplement ((H.map (α : G →* G) : Subgroup G) : Set G) S`. -/
theorem isTotalPerfectCode_subgroup_iff {α : MulAut G} (hα : α ^ 2 = 1) {S : Set G}
    (hs : MulAut.IsGenCayleySubset α S) (H : Subgroup G) :
    (genCayley S α).IsTotalPerfectCode (H : Set G) ↔
      Subgroup.IsComplement ((H.map (α : G →* G) : Subgroup G) : Set G) S := by
  let K : Subgroup G := H.map (α : G →* G)
  have hKcoe : (K : Set G) = (α : G → G) '' (H : Set G) := by
    simp [K]
  rw [isTotalPerfectCode_genCayley_iff_partition hα hs (H : Set G), ← hKcoe,
    Subgroup.isComplement_iff_existsUnique_mul_inv_mem]
  constructor
  · rintro ⟨hdisj, huniv⟩ g
    have hg : g ∈ ⋃ s ∈ S, (K : Set G) * {s} := huniv ▸ Set.mem_univ g
    simp only [Set.mem_iUnion, Set.mem_mul, Set.mem_singleton_iff] at hg
    obtain ⟨s, hs0, k, hk, t, ht, hEq⟩ := hg
    rw [ht] at hEq
    have hgs : g * s⁻¹ ∈ K := by
      rw [← hEq, mul_inv_cancel_right]
      exact hk
    refine ⟨⟨s, hs0⟩, hgs, fun ⟨s', hs'⟩ hgs' ↦ Subtype.ext ?_⟩
    by_contra hne
    have hmem1 : g ∈ (K : Set G) * {s'} :=
      Set.mem_mul.mpr ⟨g * s'⁻¹, hgs', s', rfl, inv_mul_cancel_right g s'⟩
    have hmem2 : g ∈ (K : Set G) * {s} :=
      Set.mem_mul.mpr ⟨g * s⁻¹, hgs, s, rfl, inv_mul_cancel_right g s⟩
    exact Set.disjoint_left.mp (hdisj hs' hs0 hne) hmem1 hmem2
  · intro hcomp
    refine ⟨fun s₁ hs₁ s₂ hs₂ hne ↦ Set.disjoint_left.mpr fun g hg₁ hg₂ ↦ ?_,
      Set.eq_univ_iff_forall.mpr fun g ↦ ?_⟩
    · obtain ⟨k₁, hk₁, t₁, ht₁, hEq₁⟩ := Set.mem_mul.mp hg₁
      obtain ⟨k₂, hk₂, t₂, ht₂, hEq₂⟩ := Set.mem_mul.mp hg₂
      rw [Set.mem_singleton_iff] at ht₁ ht₂
      subst t₁ t₂
      have hg1 : g * s₁⁻¹ ∈ K := by rw [← hEq₁, mul_inv_cancel_right]; exact hk₁
      have hg2 : g * s₂⁻¹ ∈ K := by rw [← hEq₂, mul_inv_cancel_right]; exact hk₂
      have hs_eq : (⟨s₁, hs₁⟩ : S) = ⟨s₂, hs₂⟩ := (hcomp g).unique hg1 hg2
      exact hne (congrArg Subtype.val hs_eq)
    · obtain ⟨⟨s, hs0⟩, hgs, -⟩ := hcomp g
      exact Set.mem_iUnion₂.mpr ⟨s, hs0, Set.mem_mul.mpr
        ⟨g * s⁻¹, hgs, s, rfl, inv_mul_cancel_right g s⟩⟩

/-- Existence of a generalized Cayley subset making a subgroup `H ≤ G` a total perfect code is
equivalent to existence of an `α`-generalized Cayley subset `S` forming a right transversal of
`α(H)`. -/
theorem isSubgroupTotalPerfectCode_iff_exists_isComplement {α : MulAut G} (hα : α ^ 2 = 1)
    {H : Subgroup G} :
    IsSubgroupTotalPerfectCode α H ↔
      ∃ S : Set G, MulAut.IsGenCayleySubset α S ∧
        Subgroup.IsComplement ((H.map (α : G →* G) : Subgroup G) : Set G) S := by
  simp only [isSubgroupTotalPerfectCode_iff]
  exact exists_congr fun S ↦ and_congr_right fun hs ↦ isTotalPerfectCode_subgroup_iff hα hs H

/-- For any subgroup `K ≤ G` and subset `S ⊆ G`, `S` is a right transversal of `K` if and only if
`S⁻¹` is a left transversal of `K`. -/
theorem isComplement_right_iff_left_inv_subgroup (K : Subgroup G) (S : Set G) :
    Subgroup.IsComplement (K : Set G) S ↔ Subgroup.IsComplement S⁻¹ (K : Set G) := by
  rw [Subgroup.isComplement_iff_existsUnique_mul_inv_mem,
    Subgroup.isComplement_iff_existsUnique_inv_mul_mem]
  constructor
  · intro h g
    obtain ⟨⟨s, hs⟩, hgs, huniq⟩ := h g⁻¹
    have hmem : (s⁻¹ : G)⁻¹ * g ∈ K := by
      have hinv := K.inv_mem hgs
      simpa [mul_inv_rev] using hinv
    refine ⟨⟨s⁻¹, by simpa using hs⟩, hmem, fun ⟨t, ht⟩ htg ↦ ?_⟩
    have hgt : g⁻¹ * (t⁻¹)⁻¹ ∈ K := by
      have hinv := K.inv_mem htg
      simpa [mul_inv_rev] using hinv
    have ht_eq : (⟨t⁻¹, by simpa using ht⟩ : S) = ⟨s, hs⟩ :=
      huniq ⟨t⁻¹, by simpa using ht⟩ hgt
    ext
    exact (inv_inv t).symm.trans (congrArg Inv.inv (congrArg Subtype.val ht_eq))
  · intro h g
    obtain ⟨⟨t, ht⟩, htg, huniq⟩ := h g⁻¹
    have hmem : g * (t⁻¹)⁻¹ ∈ K := by
      have hinv := K.inv_mem htg
      simpa [mul_inv_rev] using hinv
    refine ⟨⟨t⁻¹, by simpa using ht⟩, hmem, fun ⟨s, hs⟩ hgs ↦ ?_⟩
    have hsg : (s⁻¹ : G)⁻¹ * g⁻¹ ∈ K := by
      have hinv := K.inv_mem hgs
      simpa [mul_inv_rev] using hinv
    have hs_eq : (⟨s⁻¹, by simpa using hs⟩ : (S⁻¹ : Set G)) = ⟨t, ht⟩ :=
      huniq ⟨s⁻¹, by simpa using hs⟩ hsg
    ext
    exact (inv_inv s).symm.trans (congrArg Inv.inv (congrArg Subtype.val hs_eq))

/-- Specialization of `isComplement_right_iff_left_inv_subgroup` to the image subgroup
`H.map (α : G →* G)`: `S` is a right transversal of `α(H)` iff `S⁻¹` is a left transversal of
`α(H)`. -/
theorem isComplement_map_right_iff_left_inv (α : MulAut G) (H : Subgroup G) (S : Set G) :
    Subgroup.IsComplement ((H.map (α : G →* G) : Subgroup G) : Set G) S ↔
      Subgroup.IsComplement S⁻¹ ((H.map (α : G →* G) : Subgroup G) : Set G) :=
  isComplement_right_iff_left_inv_subgroup (H.map (α : G →* G)) S

/-- A subgroup `H ≤ G` is a total perfect code of `genCayley S α` if and only if `S⁻¹` is a left
transversal of `α(H)` in `G`. -/
theorem isTotalPerfectCode_subgroup_iff_left_inv {α : MulAut G} (hα : α ^ 2 = 1) {S : Set G}
    (hs : MulAut.IsGenCayleySubset α S) (H : Subgroup G) :
    (genCayley S α).IsTotalPerfectCode (H : Set G) ↔
      Subgroup.IsComplement S⁻¹ ((H.map (α : G →* G) : Subgroup G) : Set G) :=
  (isTotalPerfectCode_subgroup_iff hα hs H).trans (isComplement_map_right_iff_left_inv α H S)

end SubgroupTotalPerfectCode

/-! ### 4. Stability Under Conjugation and Automorphisms -/

section Stability

variable {G : Type*} [Group G]

/-- Conjugating a total perfect code `H` and connection set `S` by `g⁻¹` for an element
`g ∈ TauCeti.fixedSubgroup (α : G →* G)` produces an `α`-generalized Cayley subset and a subgroup
total perfect code `g⁻¹ H g` of `genCayley ((MulAut.conj g⁻¹ : G → G) '' S) α`. -/
theorem isGenCayleySubset_and_isTotalPerfectCode_inv_conj_of_mem_fixedSubgroup
    {α : MulAut G} {S : Set G} (hs : MulAut.IsGenCayleySubset α S) {H : Subgroup G}
    (hH : (genCayley S α).IsTotalPerfectCode (H : Set G)) {g : G}
    (hg : g ∈ TauCeti.fixedSubgroup (α : G →* G)) :
    MulAut.IsGenCayleySubset α ((MulAut.conj g⁻¹ : G → G) '' S) ∧
      (genCayley ((MulAut.conj g⁻¹ : G → G) '' S) α).IsTotalPerfectCode
        ((H.map (MulAut.conj g⁻¹ : G →* G) : Subgroup G) : Set G) := by
  have hginv : g⁻¹ ∈ TauCeti.fixedSubgroup (α : G →* G) :=
    (TauCeti.fixedSubgroup (α : G →* G)).inv_mem hg
  have hs' : MulAut.IsGenCayleySubset α ((MulAut.conj g⁻¹ : G → G) '' S) :=
    hs.conj_of_mem_fixedSubgroup hginv
  let e : genCayley S α ≃g genCayley ((MulAut.conj g⁻¹ : G → G) '' S) α :=
    (genCayleyMulRightIso S α hg).comp (genCayleyMulLeftIso S α hginv)
  have himg : e '' (H : Set G) = ((H.map (MulAut.conj g⁻¹ : G →* G) : Subgroup G) : Set G) := by
    rw [Subgroup.coe_map]
    refine Set.image_congr fun y _ ↦ ?_
    simp [e, mul_assoc]
  exact ⟨hs', himg ▸ e.isTotalPerfectCode_image_iff.mpr hH⟩

/-- Subgroup total perfect codes are preserved under conjugation by `g⁻¹` for any element `g`
fixed by `α`. -/
theorem IsSubgroupTotalPerfectCode.inv_conj_of_mem_fixedSubgroup {α : MulAut G} {H : Subgroup G}
    (hH : IsSubgroupTotalPerfectCode α H) {g : G}
    (hg : g ∈ TauCeti.fixedSubgroup (α : G →* G)) :
    IsSubgroupTotalPerfectCode α (H.map (MulAut.conj g⁻¹ : G →* G)) := by
  obtain ⟨S, hs, hTPC⟩ := isSubgroupTotalPerfectCode_iff.mp hH
  obtain ⟨hs', hTPC'⟩ :=
    isGenCayleySubset_and_isTotalPerfectCode_inv_conj_of_mem_fixedSubgroup hs hTPC hg
  exact isSubgroupTotalPerfectCode_iff.mpr ⟨_, hs', hTPC'⟩

/-- Applying an automorphism `β : MulAut G` transports a subgroup total perfect code `H` of
`genCayley S α` to `H.map (β : G →* G)` in `genCayley ((β : G → G) '' S) (β * α * β⁻¹)`. -/
theorem isGenCayleySubset_and_isTotalPerfectCode_aut {α : MulAut G} {S : Set G}
    (hs : MulAut.IsGenCayleySubset α S) {H : Subgroup G}
    (hH : (genCayley S α).IsTotalPerfectCode (H : Set G)) (β : MulAut G) :
    MulAut.IsGenCayleySubset (β * α * β⁻¹) ((β : G → G) '' S) ∧
      (genCayley ((β : G → G) '' S) (β * α * β⁻¹)).IsTotalPerfectCode
        ((H.map (β : G →* G) : Subgroup G) : Set G) := by
  have hs' : MulAut.IsGenCayleySubset (β * α * β⁻¹) ((β : G → G) '' S) := hs.image_conj β
  let e : genCayley S α ≃g genCayley ((β : G → G) '' S) (β * α * β⁻¹) := genCayleyAutIso S α β
  have himg : e '' (H : Set G) = ((H.map (β : G →* G) : Subgroup G) : Set G) := by
    rw [Subgroup.coe_map]
    refine Set.image_congr fun y _ ↦ ?_
    simp [e]
  exact ⟨hs', himg ▸ e.isTotalPerfectCode_image_iff.mpr hH⟩

/-- Subgroup total perfect codes are preserved under arbitrary automorphisms `β : MulAut G`,
updating the defining automorphism to `β * α * β⁻¹`. -/
theorem IsSubgroupTotalPerfectCode.map_aut {α : MulAut G} {H : Subgroup G}
    (hH : IsSubgroupTotalPerfectCode α H) (β : MulAut G) :
    IsSubgroupTotalPerfectCode (β * α * β⁻¹) (H.map (β : G →* G)) := by
  obtain ⟨S, hs, hTPC⟩ := isSubgroupTotalPerfectCode_iff.mp hH
  obtain ⟨hs', hTPC'⟩ := isGenCayleySubset_and_isTotalPerfectCode_aut hs hTPC β
  exact isSubgroupTotalPerfectCode_iff.mpr ⟨_, hs', hTPC'⟩

/-- Combined automorphism and fixed-point conjugation stability: for `β : MulAut G` and
`g ∈ TauCeti.fixedSubgroup ((β * α * β⁻¹ : MulAut G) : G →* G)`, if `H` is a total perfect code of
`genCayley S α`, then `g⁻¹ H^β g` is a total perfect code of
`genCayley (g⁻¹ (β '' S) g) (β * α * β⁻¹)`. -/
theorem isGenCayleySubset_and_isTotalPerfectCode_conj_inv_conj {α : MulAut G} {S : Set G}
    (hs : MulAut.IsGenCayleySubset α S) {H : Subgroup G}
    (hH : (genCayley S α).IsTotalPerfectCode (H : Set G)) (β : MulAut G) {g : G}
    (hg : g ∈ TauCeti.fixedSubgroup ((β * α * β⁻¹ : MulAut G) : G →* G)) :
    MulAut.IsGenCayleySubset (β * α * β⁻¹) ((MulAut.conj g⁻¹ : G → G) '' ((β : G → G) '' S)) ∧
      (genCayley ((MulAut.conj g⁻¹ : G → G) '' ((β : G → G) '' S))
        (β * α * β⁻¹)).IsTotalPerfectCode
        (((H.map (β : G →* G)).map (MulAut.conj g⁻¹ : G →* G) : Subgroup G) : Set G) := by
  obtain ⟨hs₁, hTPC₁⟩ := isGenCayleySubset_and_isTotalPerfectCode_aut hs hH β
  exact isGenCayleySubset_and_isTotalPerfectCode_inv_conj_of_mem_fixedSubgroup hs₁ hTPC₁ hg

/-- Subgroup total perfect codes are preserved under `β : MulAut G` followed by conjugation by
`g⁻¹` for `g` fixed by `β * α * β⁻¹`. -/
theorem IsSubgroupTotalPerfectCode.map_aut_inv_conj {α : MulAut G} {H : Subgroup G}
    (hH : IsSubgroupTotalPerfectCode α H) (β : MulAut G) {g : G}
    (hg : g ∈ TauCeti.fixedSubgroup ((β * α * β⁻¹ : MulAut G) : G →* G)) :
    IsSubgroupTotalPerfectCode (β * α * β⁻¹)
      ((H.map (β : G →* G)).map (MulAut.conj g⁻¹ : G →* G)) :=
  (hH.map_aut β).inv_conj_of_mem_fixedSubgroup hg

end Stability

/-! ### 5. Non-Invariance Witness for Subgroup Total Perfect Codes -/

section NonInvarianceWitness

/-- Coordinate-swap automorphism `(x, y) ↦ (y, x)` on `Multiplicative (ZMod 2 × ZMod 2)`. -/
@[expose] def zmodTwoProdSwapAut : MulAut (Multiplicative (ZMod 2 × ZMod 2)) where
  toFun g := Multiplicative.ofAdd ((Multiplicative.toAdd g).2, (Multiplicative.toAdd g).1)
  invFun g := Multiplicative.ofAdd ((Multiplicative.toAdd g).2, (Multiplicative.toAdd g).1)
  left_inv g := by apply Multiplicative.toAdd.injective; ext <;> rfl
  right_inv g := by apply Multiplicative.toAdd.injective; ext <;> rfl
  map_mul' g h := by apply Multiplicative.toAdd.injective; ext <;> rfl

@[simp, grind =]
theorem zmodTwoProdSwapAut_apply (g : Multiplicative (ZMod 2 × ZMod 2)) :
    zmodTwoProdSwapAut g =
      Multiplicative.ofAdd ((Multiplicative.toAdd g).2, (Multiplicative.toAdd g).1) :=
  rfl

/-- Definitional unfolding of `zmodTwoProdSwapAut`. -/
theorem zmodTwoProdSwapAut_def :
    zmodTwoProdSwapAut =
      { toFun := fun g ↦
          Multiplicative.ofAdd ((Multiplicative.toAdd g).2, (Multiplicative.toAdd g).1)
        invFun := fun g ↦
          Multiplicative.ofAdd ((Multiplicative.toAdd g).2, (Multiplicative.toAdd g).1)
        left_inv := zmodTwoProdSwapAut.left_inv
        right_inv := zmodTwoProdSwapAut.right_inv
        map_mul' := zmodTwoProdSwapAut.map_mul' } :=
  DFunLike.ext' (funext zmodTwoProdSwapAut_apply)

/-- Concrete witness showing that a subgroup `H` can be a total perfect code of `genCayley S α`
(for an involution `α ≠ 1`) without satisfying `H.map (α : G →* G) = H`. -/
theorem zmodTwoProd_totalPerfectCode_nonInvariant_witness :
    let α : MulAut (Multiplicative (ZMod 2 × ZMod 2)) := zmodTwoProdSwapAut
    let H : Subgroup (Multiplicative (ZMod 2 × ZMod 2)) :=
      Subgroup.closure {Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))}
    let S : Set (Multiplicative (ZMod 2 × ZMod 2)) :=
      {Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)),
        Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2))}
    α ^ 2 = 1 ∧ α ≠ 1 ∧ MulAut.IsGenCayleySubset α S ∧
      (genCayley S α).IsTotalPerfectCode (H : Set (Multiplicative (ZMod 2 × ZMod 2))) ∧
      IsSubgroupTotalPerfectCode α H ∧
      H.map (α : Multiplicative (ZMod 2 × ZMod 2) →* Multiplicative (ZMod 2 × ZMod 2)) ≠ H := by
  intro α H S
  have hα : α ^ 2 = 1 := MulAut.sq_eq_one_iff_forall.mpr fun g ↦ by
    obtain ⟨⟨x, y⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
    simp [α]
  have hα_ne : α ≠ 1 := by
    intro h
    have h0 := congrArg (fun f : MulAut (Multiplicative (ZMod 2 × ZMod 2)) ↦
      Multiplicative.toAdd (f (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))))) h
    simp only [α, zmodTwoProdSwapAut_apply, toAdd_ofAdd, MulAut.one_apply] at h0
    revert h0
    decide
  have hs : MulAut.IsGenCayleySubset α S := by
    rw [MulAut.isGenCayleySubset_iff_of_sq_eq_one hα]
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro x hx ⟨g, rfl⟩
      obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
      simp only [α, zmodTwoProdSwapAut_apply] at hx
      fin_cases a <;> fin_cases b <;> rcases hx with hx | hx <;> revert hx <;> decide
    · rintro x (rfl | rfl)
      · exact Or.inr (by simp only [α, zmodTwoProdSwapAut_apply, toAdd_ofAdd]; decide)
      · exact Or.inl (by simp only [α, zmodTwoProdSwapAut_apply, toAdd_ofAdd]; decide)
  have hmemH : ∀ g : Multiplicative (ZMod 2 × ZMod 2),
      g ∈ H ↔ g = Multiplicative.ofAdd ((0 : ZMod 2), (0 : ZMod 2)) ∨
        g = Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)) := by
    intro g
    constructor
    · intro hg
      induction hg using Subgroup.closure_induction with
      | mem x hx => exact Or.inr (Set.mem_singleton_iff.mp hx)
      | one => exact Or.inl rfl
      | mul x y _ _ hx hy =>
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact Or.inl (by decide)
        · exact Or.inr (by decide)
        · exact Or.inr (by decide)
        · exact Or.inl (by decide)
      | inv x _ hx =>
        rcases hx with rfl | rfl
        · exact Or.inl (by decide)
        · exact Or.inr (by decide)
    · rintro (rfl | rfl)
      · exact H.one_mem
      · exact Subgroup.subset_closure rfl
  have hTPC :
      (genCayley S α).IsTotalPerfectCode (H : Set (Multiplicative (ZMod 2 × ZMod 2))) := by
    rw [isTotalPerfectCode_iff]
    intro v
    obtain ⟨⟨x, y⟩, rfl⟩ := Multiplicative.ofAdd.surjective v
    have hadj_iff : ∀ u w : Multiplicative (ZMod 2 × ZMod 2),
        (genCayley S α).Adj u w ↔ (α u)⁻¹ * w ∈ S :=
      genCayley_adj_of_isGenCayleySubset hα hs
    have hsolve (u c₀ c₁ : Multiplicative (ZMod 2 × ZMod 2)) (hc₀ : c₀ ∈ H)
        (hadj0 : (α u)⁻¹ * c₀ ∈ S) (hnadj1 : (α u)⁻¹ * c₁ ∉ S)
        (hcases : ∀ c ∈ H, c = c₀ ∨ c = c₁) :
        ∃! c, c ∈ H ∧ (genCayley S α).Adj u c :=
      ⟨c₀, ⟨hc₀, (hadj_iff u c₀).mpr hadj0⟩, fun c ⟨hc, hc_adj⟩ ↦
        (hcases c hc).elim id fun hc1 ↦
          False.elim (hnadj1 (hc1 ▸ (hadj_iff u c).mp hc_adj))⟩
    fin_cases x <;> fin_cases y
    · exact hsolve _ (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)))
        (Multiplicative.ofAdd ((0 : ZMod 2), (0 : ZMod 2))) ((hmemH _).mpr (Or.inr rfl))
        (Or.inl (by simp only [α, zmodTwoProdSwapAut_apply, toAdd_ofAdd]; decide))
        (by simp only [α, zmodTwoProdSwapAut_apply, toAdd_ofAdd]; decide)
        fun c hc ↦ ((hmemH c).mp hc).symm
    · exact hsolve _ (Multiplicative.ofAdd ((0 : ZMod 2), (0 : ZMod 2)))
        (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))) ((hmemH _).mpr (Or.inl rfl))
        (Or.inl (by simp only [α, zmodTwoProdSwapAut_apply, toAdd_ofAdd]; decide))
        (by simp only [α, zmodTwoProdSwapAut_apply, toAdd_ofAdd]; decide)
        fun c hc ↦ (hmemH c).mp hc
    · exact hsolve _ (Multiplicative.ofAdd ((0 : ZMod 2), (0 : ZMod 2)))
        (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))) ((hmemH _).mpr (Or.inl rfl))
        (Or.inr (by simp only [α, zmodTwoProdSwapAut_apply, toAdd_ofAdd]; decide))
        (by simp only [α, zmodTwoProdSwapAut_apply, toAdd_ofAdd]; decide)
        fun c hc ↦ (hmemH c).mp hc
    · exact hsolve _ (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)))
        (Multiplicative.ofAdd ((0 : ZMod 2), (0 : ZMod 2))) ((hmemH _).mpr (Or.inr rfl))
        (Or.inr (by simp only [α, zmodTwoProdSwapAut_apply, toAdd_ofAdd]; decide))
        (by simp only [α, zmodTwoProdSwapAut_apply, toAdd_ofAdd]; decide)
        fun c hc ↦ ((hmemH c).mp hc).symm
  have hSTPC : IsSubgroupTotalPerfectCode α H :=
    isSubgroupTotalPerfectCode_iff.mpr ⟨S, hs, hTPC⟩
  have hmap_ne :
      H.map (α : Multiplicative (ZMod 2 × ZMod 2) →* Multiplicative (ZMod 2 × ZMod 2)) ≠ H := by
    intro heq
    have hmem : Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2)) ∈
        H.map (α : Multiplicative (ZMod 2 × ZMod 2) →* Multiplicative (ZMod 2 × ZMod 2)) :=
      ⟨Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)), Subgroup.subset_closure rfl, by
        simp [α]⟩
    rw [heq, hmemH] at hmem
    rcases hmem with h | h <;> revert h <;> decide
  exact ⟨hα, hα_ne, hs, hTPC, hSTPC, hmap_ne⟩

/-- There exists a finite group `G`, an involutory automorphism `α : MulAut G`, and a subgroup
total perfect code `H ≤ G` with respect to `α` such that `H.map (α : G →* G) ≠ H`. -/
theorem exists_isSubgroupTotalPerfectCode_map_ne :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (α : MulAut G) (H : Subgroup G),
      α ^ 2 = 1 ∧ IsSubgroupTotalPerfectCode α H ∧ H.map (α : G →* G) ≠ H := by
  obtain ⟨hα, -, -, -, hSTPC, hne⟩ := zmodTwoProd_totalPerfectCode_nonInvariant_witness
  exact ⟨Multiplicative (ZMod 2 × ZMod 2), inferInstance, inferInstance,
    zmodTwoProdSwapAut, Subgroup.closure {Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))},
    hα, hSTPC, hne⟩

end NonInvarianceWitness

end Papers.arxiv_2401_11180
