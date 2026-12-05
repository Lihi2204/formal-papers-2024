module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vsevolod F. Lev, "Quotient sets in
   nonabelian groups", arXiv:2404.06887, https://arxiv.org/abs/2404.06887. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Dihedral Self-Inverse Double-Coset Counterexample and Subgroup Rigidity

This module develops the reusable group-theoretic and additive-combinatorial properties of the
reflection subgroup $H = \{r(0), \mathrm{sr}(0)\}$ and the four-element two-coset witness
$A_n = \{r(0), \mathrm{sr}(0), \mathrm{sr}(1), r(-1)\} = H \cup \mathrm{sr}(1) H$ in
`DihedralGroup n` (covering finite dihedral groups such as $D_8 = \mathrm{DihedralGroup}\, 4$
and the infinite dihedral group $D_\infty = \mathrm{DihedralGroup}\, 0$, where `ZMod 0` is
$\mathbb{Z}$), together with finite-subgroup and normalizer rigidity in `DihedralGroup 0` and
`DihedralGroup 4`.

## Main declarations

* `DihedralGroup.reflectionSubgroup`, `DihedralGroup.reflectionSubgroup_def`,
  `DihedralGroup.mem_reflectionSubgroup_iff`, `DihedralGroup.finite_reflectionSubgroup`,
  `DihedralGroup.ncard_reflectionSubgroup`: the order-two reflection subgroup
  $H = \{r(0), \mathrm{sr}(0)\} \le \mathrm{DihedralGroup}\, n$.
* `DihedralGroup.selfInvQuotientSet`, `DihedralGroup.selfInvQuotientSet_def`,
  `DihedralGroup.mem_selfInvQuotientSet_iff`,
  `DihedralGroup.selfInvQuotientSet_eq_union_leftCoset`,
  `DihedralGroup.finite_selfInvQuotientSet`, `DihedralGroup.ncard_selfInvQuotientSet`:
  the four-element witness $A_n = \{r(0), \mathrm{sr}(0), \mathrm{sr}(1), r(-1)\} =
  H \cup \mathrm{sr}(1) H$.
* `DihedralGroup.sr_one_sq_mem_reflectionSubgroup`,
  `DihedralGroup.sr_one_notMem_normalizer_reflectionSubgroup`,
  `DihedralGroup.doubleCoset_sr_one_reflectionSubgroup`,
  `DihedralGroup.ncard_doubleCoset_sr_one_reflectionSubgroup`,
  `DihedralGroup.doubleCoset_sr_one_eq_inv`: self-inverse double-coset structure of
  $H \cdot \mathrm{sr}(1) \cdot H = \{r(1), r(-1), \mathrm{sr}(1), \mathrm{sr}(-1)\}$ outside the
  normalizer $N(H)$.
* `DihedralGroup.inv_mul_self_selfInvQuotientSet`,
  `DihedralGroup.ncard_inv_mul_self_selfInvQuotientSet`,
  `DihedralGroup.not_exists_subgroup_coe_eq_inv_mul_self_selfInvQuotientSet`: explicit six-element
  quotient set $A_n^{-1} A_n = \{r(0), \mathrm{sr}(0), r(1), r(-1), \mathrm{sr}(1),
  \mathrm{sr}(-1)\}$ and proof that it is not a subgroup whenever $(2 : \mathrm{ZMod}\, n) \ne 0$
  and $(3 : \mathrm{ZMod}\, n) \ne 0$.
* `DihedralGroup.ncard_le_two_of_finite_subgroup_zero`,
  `DihedralGroup.exists_eq_pair_sr_of_ncard_eq_two_zero`,
  `DihedralGroup.normalizer_eq_self_of_ncard_eq_two_zero`: classification and self-normalizing
  rigidity of finite subgroups of $D_\infty = \mathrm{DihedralGroup}\, 0$.
* `DihedralGroup.sq_mem_of_ncard_eq_two_of_subset_selfInvQuotientSet_four`: every normalizer
  element of an order-two subgroup $K \subseteq A_4^{-1} A_4$ in $D_8 = \mathrm{DihedralGroup}\, 4$
  has its square in $K$.

## Source correspondence

* `main.tex`, `\label{l:NH}` (lines 329–353):
  `DihedralGroup.reflectionSubgroup`, `DihedralGroup.selfInvQuotientSet`,
  `DihedralGroup.selfInvQuotientSet_eq_union_leftCoset`, `DihedralGroup.ncard_selfInvQuotientSet`,
  `DihedralGroup.sr_one_sq_mem_reflectionSubgroup`,
  `DihedralGroup.sr_one_notMem_normalizer_reflectionSubgroup`,
  `DihedralGroup.doubleCoset_sr_one_reflectionSubgroup`,
  `DihedralGroup.ncard_doubleCoset_sr_one_reflectionSubgroup`,
  `DihedralGroup.doubleCoset_sr_one_eq_inv`, `DihedralGroup.inv_mul_self_selfInvQuotientSet`,
  `DihedralGroup.ncard_inv_mul_self_selfInvQuotientSet`,
  `DihedralGroup.not_exists_subgroup_coe_eq_inv_mul_self_selfInvQuotientSet`.
* `main.tex`, `\label{t:main}` (lines 121–134):
  `DihedralGroup.sq_mem_of_ncard_eq_two_of_subset_selfInvQuotientSet_four`,
  `DihedralGroup.ncard_le_two_of_finite_subgroup_zero`,
  `DihedralGroup.exists_eq_pair_sr_of_ncard_eq_two_zero`,
  `DihedralGroup.normalizer_eq_self_of_ncard_eq_two_zero`.
* `main.tex`, `\label{j:main}` (lines 554–564):
  `DihedralGroup.ncard_le_two_of_finite_subgroup_zero`,
  `DihedralGroup.exists_eq_pair_sr_of_ncard_eq_two_zero`,
  `DihedralGroup.normalizer_eq_self_of_ncard_eq_two_zero`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2404_06887

namespace DihedralGroup

open _root_.DihedralGroup

/-! ### 1. The reflection subgroup `{r 0, sr 0}` -/

/-- The order-two reflection subgroup `{r 0, sr 0}` of `DihedralGroup n`. -/
def reflectionSubgroup (n : ℕ) : Subgroup (DihedralGroup n) where
  carrier := {x | x = r 0 ∨ x = sr 0}
  one_mem' := Or.inl rfl
  mul_mem' := by rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp
  inv_mem' := by rintro _ (rfl | rfl) <;> simp

/-- Explicit two-element carrier description of `DihedralGroup.reflectionSubgroup`. -/
theorem reflectionSubgroup_def (n : ℕ) :
    (reflectionSubgroup n : Set (DihedralGroup n)) = {r 0, sr 0} := by
  ext x
  simp [reflectionSubgroup]

@[simp, grind =]
theorem mem_reflectionSubgroup_iff {n : ℕ} {x : DihedralGroup n} :
    x ∈ reflectionSubgroup n ↔ x = r 0 ∨ x = sr 0 := by
  rfl

/-- The carrier set of `DihedralGroup.reflectionSubgroup n` is finite for every `n : ℕ`. -/
theorem finite_reflectionSubgroup (n : ℕ) :
    (reflectionSubgroup n : Set (DihedralGroup n)).Finite := by
  rw [reflectionSubgroup_def]
  exact (Set.finite_singleton (sr 0)).insert (r 0)

/-- `DihedralGroup.reflectionSubgroup n` has cardinality `2` for every `n : ℕ`. -/
@[simp]
theorem ncard_reflectionSubgroup (n : ℕ) :
    (reflectionSubgroup n : Set (DihedralGroup n)).ncard = 2 := by
  rw [reflectionSubgroup_def]
  exact Set.ncard_pair (by rintro ⟨⟩)

/-! ### 2. The four-element self-inverse double-coset witness -/

private lemma one_ne_zero_of_two_ne_zero {n : ℕ} (h2 : (2 : ZMod n) ≠ 0) :
    (1 : ZMod n) ≠ 0 := by
  intro h1
  apply h2
  rw [← one_add_one_eq_two, h1, add_zero]

private lemma neg_one_ne_zero_of_two_ne_zero {n : ℕ} (h2 : (2 : ZMod n) ≠ 0) :
    (-1 : ZMod n) ≠ 0 :=
  neg_ne_zero.mpr (one_ne_zero_of_two_ne_zero h2)

private lemma one_ne_neg_one_of_two_ne_zero {n : ℕ} (h2 : (2 : ZMod n) ≠ 0) :
    (1 : ZMod n) ≠ -1 := by
  intro h
  apply h2
  have hsum : (1 : ZMod n) + 1 = -1 + 1 := congrArg (· + 1) h
  rwa [one_add_one_eq_two, neg_add_cancel] at hsum

private lemma ncard_quadruple {α : Type*} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Set α).ncard = 4 := by
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac, had]),
    Set.ncard_insert_of_notMem (by simp [hbc, hbd]),
    Set.ncard_pair hcd]

private lemma mem_inv_mul_self_iff {G : Type*} [Group G] {S : Set G} {x : G} :
    x ∈ S⁻¹ * S ↔ ∃ a ∈ S, ∃ b ∈ S, a⁻¹ * b = x := by
  rw [Set.mem_mul]
  constructor
  · rintro ⟨u, hu, b, hb, rfl⟩
    exact ⟨u⁻¹, Set.mem_inv.mp hu, b, hb, by simp⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a⁻¹, by simpa using ha, b, hb, rfl⟩

/-- The four-element subset `{r 0, sr 0, sr 1, r (-1)}` of `DihedralGroup n`, equal to the union of
`reflectionSubgroup n` and its left coset `sr 1 • reflectionSubgroup n`. -/
def selfInvQuotientSet (n : ℕ) : Set (DihedralGroup n) :=
  {r 0, sr 0, sr 1, r (-1)}

/-- Definitional expansion of `DihedralGroup.selfInvQuotientSet`. -/
theorem selfInvQuotientSet_def (n : ℕ) :
    selfInvQuotientSet n = {r 0, sr 0, sr 1, r (-1)} := by
  rfl

@[simp, grind =]
theorem mem_selfInvQuotientSet_iff {n : ℕ} {x : DihedralGroup n} :
    x ∈ selfInvQuotientSet n ↔ x = r 0 ∨ x = sr 0 ∨ x = sr 1 ∨ x = r (-1) := by
  simp [selfInvQuotientSet]

/-- `selfInvQuotientSet n` is the union of `reflectionSubgroup n` and its left coset
`(sr 1) • reflectionSubgroup n`. -/
theorem selfInvQuotientSet_eq_union_leftCoset (n : ℕ) :
    selfInvQuotientSet n =
      (reflectionSubgroup n : Set (DihedralGroup n)) ∪
        (sr 1 : DihedralGroup n) • (reflectionSubgroup n : Set (DihedralGroup n)) := by
  ext x
  rw [mem_selfInvQuotientSet_iff, Set.mem_union, SetLike.mem_coe, mem_reflectionSubgroup_iff,
    Set.mem_smul_set]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨r 0, mem_reflectionSubgroup_iff.mpr (Or.inl rfl), by simp [smul_eq_mul]⟩
    · exact Or.inr ⟨sr 0, mem_reflectionSubgroup_iff.mpr (Or.inr rfl), by simp [smul_eq_mul]⟩
  · rintro ((rfl | rfl) | ⟨y, hy, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · rcases mem_reflectionSubgroup_iff.mp hy with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl (by simp [smul_eq_mul])))
      · exact Or.inr (Or.inr (Or.inr (by simp [smul_eq_mul])))

/-- `DihedralGroup.selfInvQuotientSet n` is finite for every `n : ℕ`. -/
theorem finite_selfInvQuotientSet (n : ℕ) : (selfInvQuotientSet n).Finite := by
  rw [selfInvQuotientSet_def]
  exact (((Set.finite_singleton (r (-1))).insert (sr 1)).insert (sr 0)).insert (r 0)

/-- Whenever `(2 : ZMod n) ≠ 0`, `DihedralGroup.selfInvQuotientSet n` has cardinality `4`. -/
theorem ncard_selfInvQuotientSet {n : ℕ} (h2 : (2 : ZMod n) ≠ 0) :
    (selfInvQuotientSet n).ncard = 4 := by
  rw [selfInvQuotientSet_def]
  exact ncard_quadruple (by rintro ⟨⟩) (by rintro ⟨⟩)
    (fun h ↦ neg_one_ne_zero_of_two_ne_zero h2 (r.inj h).symm)
    (fun h ↦ one_ne_zero_of_two_ne_zero h2 (sr.inj h).symm)
    (by rintro ⟨⟩) (by rintro ⟨⟩)

/-- The square `(sr 1) ^ 2` lies in `DihedralGroup.reflectionSubgroup n` for every `n : ℕ`. -/
theorem sr_one_sq_mem_reflectionSubgroup (n : ℕ) :
    (sr 1 : DihedralGroup n) ^ 2 ∈ reflectionSubgroup n := by
  rw [sq, sr_mul_sr, sub_self, mem_reflectionSubgroup_iff]
  exact Or.inl rfl

/-- Whenever `(2 : ZMod n) ≠ 0`, the reflection `sr 1` does not normalize `reflectionSubgroup n`. -/
theorem sr_one_notMem_normalizer_reflectionSubgroup {n : ℕ} (h2 : (2 : ZMod n) ≠ 0) :
    sr 1 ∉ Subgroup.normalizer (reflectionSubgroup n : Set (DihedralGroup n)) := by
  intro hnorm
  have hconj : sr 1 * sr 0 * (sr 1)⁻¹ ∈ reflectionSubgroup n :=
    (Subgroup.mem_normalizer_iff.mp hnorm (sr 0)).mp (mem_reflectionSubgroup_iff.mpr (Or.inr rfl))
  rw [inv_sr, sr_mul_sr, zero_sub, r_mul_sr, sub_neg_eq_add, one_add_one_eq_two,
    mem_reflectionSubgroup_iff] at hconj
  rcases hconj with h | h
  · cases h
  · exact h2 (sr.inj h)

/-- Explicit description of the `(reflectionSubgroup n, reflectionSubgroup n)` double coset of
`sr 1` in `DihedralGroup n`. -/
theorem doubleCoset_sr_one_reflectionSubgroup (n : ℕ) :
    DoubleCoset.doubleCoset (sr 1)
      (reflectionSubgroup n : Set (DihedralGroup n)) (reflectionSubgroup n) =
      {r 1, r (-1), sr 1, sr (-1)} := by
  ext x
  rw [DoubleCoset.mem_doubleCoset]
  simp only [SetLike.mem_coe, mem_reflectionSubgroup_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, rfl | rfl, b, rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨sr 0, Or.inr rfl, r 0, Or.inl rfl, by simp⟩
    · exact ⟨r 0, Or.inl rfl, sr 0, Or.inr rfl, by simp⟩
    · exact ⟨r 0, Or.inl rfl, r 0, Or.inl rfl, by simp⟩
    · exact ⟨sr 0, Or.inr rfl, sr 0, Or.inr rfl, by simp⟩

/-- Whenever `(2 : ZMod n) ≠ 0`, the double coset of `sr 1` with respect to `reflectionSubgroup n`
has cardinality `4`. -/
theorem ncard_doubleCoset_sr_one_reflectionSubgroup {n : ℕ} (h2 : (2 : ZMod n) ≠ 0) :
    (DoubleCoset.doubleCoset (sr 1)
      (reflectionSubgroup n : Set (DihedralGroup n)) (reflectionSubgroup n)).ncard = 4 := by
  have h1 : (1 : ZMod n) ≠ -1 := one_ne_neg_one_of_two_ne_zero h2
  rw [doubleCoset_sr_one_reflectionSubgroup]
  exact ncard_quadruple (fun h ↦ h1 (r.inj h)) (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩)
    (by rintro ⟨⟩) (fun h ↦ h1 (sr.inj h))

/-- The `(reflectionSubgroup n, reflectionSubgroup n)` double coset of `sr 1` equals that of
`(sr 1)⁻¹`. -/
theorem doubleCoset_sr_one_eq_inv (n : ℕ) :
    DoubleCoset.doubleCoset (sr 1)
      (reflectionSubgroup n : Set (DihedralGroup n)) (reflectionSubgroup n) =
      DoubleCoset.doubleCoset (sr 1)⁻¹
        (reflectionSubgroup n : Set (DihedralGroup n)) (reflectionSubgroup n) := by
  rw [inv_sr]

/-- Explicit six-element formula for the quotient set `(selfInvQuotientSet n)⁻¹ *
(selfInvQuotientSet n)`. -/
theorem inv_mul_self_selfInvQuotientSet (n : ℕ) :
    (selfInvQuotientSet n)⁻¹ * (selfInvQuotientSet n) =
      {r 0, sr 0, r 1, r (-1), sr 1, sr (-1)} := by
  ext x
  rw [mem_inv_mul_self_iff]
  simp only [mem_selfInvQuotientSet_iff]
  constructor
  · rintro ⟨a, rfl | rfl | rfl | rfl, b, rfl | rfl | rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨r 0, Or.inl rfl, r 0, Or.inl rfl, by simp⟩
    · exact ⟨r 0, Or.inl rfl, sr 0, Or.inr (Or.inl rfl), by simp⟩
    · exact ⟨sr 0, Or.inr (Or.inl rfl), sr 1, Or.inr (Or.inr (Or.inl rfl)), by simp⟩
    · exact ⟨r 0, Or.inl rfl, r (-1), Or.inr (Or.inr (Or.inr rfl)), by simp⟩
    · exact ⟨r 0, Or.inl rfl, sr 1, Or.inr (Or.inr (Or.inl rfl)), by simp⟩
    · exact ⟨sr 0, Or.inr (Or.inl rfl), r (-1), Or.inr (Or.inr (Or.inr rfl)), by simp⟩

/-- Whenever `(2 : ZMod n) ≠ 0`, the quotient set
`(selfInvQuotientSet n)⁻¹ * (selfInvQuotientSet n)` has cardinality `6`. -/
theorem ncard_inv_mul_self_selfInvQuotientSet {n : ℕ} (h2 : (2 : ZMod n) ≠ 0) :
    ((selfInvQuotientSet n)⁻¹ * (selfInvQuotientSet n)).ncard = 6 := by
  have h10 : (1 : ZMod n) ≠ 0 := one_ne_zero_of_two_ne_zero h2
  have hm10 : (-1 : ZMod n) ≠ 0 := neg_one_ne_zero_of_two_ne_zero h2
  have h1m1 : (1 : ZMod n) ≠ -1 := one_ne_neg_one_of_two_ne_zero h2
  have hquad : ({r 1, r (-1), sr 1, sr (-1)} : Set (DihedralGroup n)).ncard = 4 :=
    ncard_quadruple (fun h ↦ h1m1 (r.inj h)) (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩)
      (by rintro ⟨⟩) (fun h ↦ h1m1 (sr.inj h))
  have hsr0 :
      (sr 0 : DihedralGroup n) ∉ ({r 1, r (-1), sr 1, sr (-1)} : Set (DihedralGroup n)) := by
    simp [h10.symm, hm10.symm]
  have hr0 :
      (r 0 : DihedralGroup n) ∉ ({sr 0, r 1, r (-1), sr 1, sr (-1)} : Set (DihedralGroup n)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, r.injEq, reduceCtorEq, false_or, or_false]
    rintro (h | h)
    · exact h10 h.symm
    · exact hm10 h.symm
  rw [inv_mul_self_selfInvQuotientSet, Set.ncard_insert_of_notMem hr0,
    Set.ncard_insert_of_notMem hsr0, hquad]

/-- Whenever `(2 : ZMod n) ≠ 0` and `(3 : ZMod n) ≠ 0`, the quotient set
`(selfInvQuotientSet n)⁻¹ * (selfInvQuotientSet n)` is not the carrier of any subgroup of
`DihedralGroup n`. -/
theorem not_exists_subgroup_coe_eq_inv_mul_self_selfInvQuotientSet {n : ℕ}
    (h2 : (2 : ZMod n) ≠ 0) (h3 : (3 : ZMod n) ≠ 0) :
    ¬ ∃ K : Subgroup (DihedralGroup n),
      (K : Set (DihedralGroup n)) = (selfInvQuotientSet n)⁻¹ * (selfInvQuotientSet n) := by
  rintro ⟨K, hK⟩
  have hQ := inv_mul_self_selfInvQuotientSet n
  have hr1 : (r 1 : DihedralGroup n) ∈ K := by
    rw [← SetLike.mem_coe, hK, hQ]
    simp
  have hr2 : (r 2 : DihedralGroup n) ∈ (K : Set (DihedralGroup n)) := by
    have hm : r 1 * r 1 ∈ K := K.mul_mem hr1 hr1
    rwa [r_mul_r, one_add_one_eq_two] at hm
  rw [hK, hQ] at hr2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, r.injEq, reduceCtorEq, false_or,
    or_false] at hr2
  rcases hr2 with h20 | h21 | h2m1
  · exact h2 h20
  · apply one_ne_zero_of_two_ne_zero h2
    have hsub : (1 : ZMod n) + 1 - 1 = 1 - 1 := by rw [one_add_one_eq_two, h21]
    simpa using hsub
  · apply h3
    have hadd : (2 : ZMod n) + 1 = -1 + 1 := congrArg (· + 1) h2m1
    rw [neg_add_cancel] at hadd
    norm_num at hadd
    exact hadd

/-! ### 3. Finite subgroup and normalizer rigidity in `DihedralGroup 0` -/

private lemma eq_zero_of_r_mem_of_finite_zero {K : Subgroup (DihedralGroup 0)}
    (hK : (K : Set (DihedralGroup 0)).Finite) {m : ZMod 0} (hm : r m ∈ K) : m = 0 := by
  by_contra hm0
  let f : ℤ → DihedralGroup 0 := fun k ↦ (r m) ^ k
  have hrange : Set.range f ⊆ (K : Set (DihedralGroup 0)) := by
    rintro _ ⟨k, rfl⟩
    exact K.zpow_mem hm k
  have hinj : Function.Injective f := by
    intro k₁ k₂ hk
    simp only [f, r_zpow, r.injEq] at hk
    exact Int.cast_injective (mul_left_cancel₀ hm0 hk)
  exact Set.infinite_range_of_injective hinj (hK.subset hrange)

private lemma eq_of_sr_mem_of_finite_zero {K : Subgroup (DihedralGroup 0)}
    (hK : (K : Set (DihedralGroup 0)).Finite) {k l : ZMod 0} (hk : sr k ∈ K) (hl : sr l ∈ K) :
    k = l := by
  have hprod : r (l - k) ∈ K := by simpa [sr_mul_sr] using K.mul_mem hk hl
  exact (sub_eq_zero.mp (eq_zero_of_r_mem_of_finite_zero hK hprod)).symm

/-- Every finite subgroup of the infinite dihedral group `DihedralGroup 0` has cardinality at most
`2`. -/
theorem ncard_le_two_of_finite_subgroup_zero {K : Subgroup (DihedralGroup 0)}
    (hK : (K : Set (DihedralGroup 0)).Finite) :
    (K : Set (DihedralGroup 0)).ncard ≤ 2 := by
  by_cases hsr : ∃ k : ZMod 0, sr k ∈ K
  · obtain ⟨k, hk⟩ := hsr
    have hsub : (K : Set (DihedralGroup 0)) ⊆ {r 0, sr k} := by
      rintro (m | m) hm
      · rw [eq_zero_of_r_mem_of_finite_zero hK hm]
        exact Set.mem_insert _ _
      · rw [eq_of_sr_mem_of_finite_zero hK hm hk]
        exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    exact (Set.ncard_le_ncard hsub).trans_eq (Set.ncard_pair (by rintro ⟨⟩))
  · push Not at hsr
    have hsub : (K : Set (DihedralGroup 0)) ⊆ {r 0} := by
      rintro (m | m) hm
      · rw [eq_zero_of_r_mem_of_finite_zero hK hm]
        exact Set.mem_singleton _
      · exact False.elim (hsr m hm)
    exact ((Set.ncard_le_ncard hsub).trans_eq (Set.ncard_singleton _)).trans (by lia)

/-- Every finite subgroup of `DihedralGroup 0` of cardinality `2` has carrier `{r 0, sr k}` for
some `k : ZMod 0`. -/
theorem exists_eq_pair_sr_of_ncard_eq_two_zero {K : Subgroup (DihedralGroup 0)}
    (hK : (K : Set (DihedralGroup 0)).Finite) (hc : (K : Set (DihedralGroup 0)).ncard = 2) :
    ∃ k : ZMod 0, (K : Set (DihedralGroup 0)) = {r 0, sr k} := by
  obtain ⟨x, hx, hx_ne⟩ :=
    Set.exists_ne_of_one_lt_ncard (by lia : 1 < (K : Set (DihedralGroup 0)).ncard) (r 0)
  rcases x with m | k
  · exact False.elim (hx_ne (congrArg r (eq_zero_of_r_mem_of_finite_zero hK hx)))
  · refine ⟨k, Set.Subset.antisymm ?_ ?_⟩
    · rintro (m | l) hl
      · rw [eq_zero_of_r_mem_of_finite_zero hK hl]
        exact Set.mem_insert _ _
      · rw [eq_of_sr_mem_of_finite_zero hK hl hx]
        exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · rintro y (rfl | rfl)
      · exact K.one_mem
      · exact hx

/-- Every finite subgroup of `DihedralGroup 0` of cardinality `2` equals its own normalizer. -/
theorem normalizer_eq_self_of_ncard_eq_two_zero {K : Subgroup (DihedralGroup 0)}
    (hK : (K : Set (DihedralGroup 0)).Finite) (hc : (K : Set (DihedralGroup 0)).ncard = 2) :
    Subgroup.normalizer (K : Set (DihedralGroup 0)) = K := by
  refine le_antisymm ?_ Subgroup.le_normalizer
  obtain ⟨k, hkK⟩ := exists_eq_pair_sr_of_ncard_eq_two_zero hK hc
  have hsrk : sr k ∈ K := by
    rw [← SetLike.mem_coe, hkK]
    exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  rintro (m | m) hg
  · have hconj : r m * sr k * (r m)⁻¹ ∈ (K : Set (DihedralGroup 0)) :=
      (Subgroup.mem_normalizer_iff.mp hg (sr k)).mp hsrk
    rw [hkK, inv_r, r_mul_sr, sr_mul_r] at hconj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, sr.injEq,
      false_or] at hconj
    have h2m : (2 : ZMod 0) * m = 0 := by
      calc (2 : ZMod 0) * m = k - (k - m + -m) := by ring
        _ = k - k := by rw [hconj]
        _ = 0 := sub_self k
    have hm0 : m = 0 := (mul_eq_zero.mp h2m).resolve_left two_ne_zero
    rw [hm0]
    exact K.one_mem
  · have hconj : sr m * sr k * (sr m)⁻¹ ∈ (K : Set (DihedralGroup 0)) :=
      (Subgroup.mem_normalizer_iff.mp hg (sr k)).mp hsrk
    rw [hkK, inv_sr, sr_mul_sr, r_mul_sr] at hconj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, sr.injEq,
      false_or] at hconj
    have h2mk : (2 : ZMod 0) * (m - k) = 0 := by
      calc (2 : ZMod 0) * (m - k) = (m - (k - m)) - k := by ring
        _ = k - k := by rw [hconj]
        _ = 0 := sub_self k
    have hmk : m = k := sub_eq_zero.mp ((mul_eq_zero.mp h2mk).resolve_left two_ne_zero)
    rwa [hmk]

/-! ### 4. Normalizer square property in `DihedralGroup 4` -/

/-- For any subgroup `K` of `DihedralGroup 4` of cardinality `2` contained in
`(selfInvQuotientSet 4)⁻¹ * (selfInvQuotientSet 4)`, every element `z` in the normalizer of `K`
satisfies `z ^ 2 ∈ K`. -/
theorem sq_mem_of_ncard_eq_two_of_subset_selfInvQuotientSet_four {K : Subgroup (DihedralGroup 4)}
    (hc : (K : Set (DihedralGroup 4)).ncard = 2)
    (hsub : (K : Set (DihedralGroup 4)) ⊆ (selfInvQuotientSet 4)⁻¹ * (selfInvQuotientSet 4))
    {z : DihedralGroup 4} (hz : z ∈ Subgroup.normalizer (K : Set (DihedralGroup 4))) :
    z ^ 2 ∈ K := by
  obtain ⟨x, hxK, hx_ne⟩ :=
    Set.exists_ne_of_one_lt_ncard (by lia : 1 < (K : Set (DihedralGroup 4)).ncard) (r 0)
  have hKeq : (K : Set (DihedralGroup 4)) = {r 0, x} := by
    symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.finite_of_ncard_pos (by lia))
    · rintro y (rfl | rfl)
      · exact K.one_mem
      · exact hxK
    · rw [hc, Set.ncard_pair hx_ne.symm]
  have hxx : x * x = r 0 := by
    have hmem : x * x ∈ (K : Set (DihedralGroup 4)) := K.mul_mem hxK hxK
    rw [hKeq, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h0 | hself
    · exact h0
    · exact False.elim (hx_ne (mul_left_cancel (hself.trans (mul_one x).symm)))
  have hxsr : ∃ k : ZMod 4, x = sr k := by
    have hxQ := hsub hxK
    rw [inv_mul_self_selfInvQuotientSet] at hxQ
    have h2 : (2 : ZMod 4) ≠ 0 := by decide
    rcases hxQ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim (hx_ne rfl)
    · exact ⟨0, rfl⟩
    · rw [r_mul_r, one_add_one_eq_two] at hxx
      exact False.elim (h2 (r.inj hxx))
    · rw [r_mul_r] at hxx
      have hm2 : (-1 : ZMod 4) + -1 = 0 := r.inj hxx
      have h2' : (2 : ZMod 4) = 0 := by
        have hn : -((-1 : ZMod 4) + -1) = -0 := congrArg Neg.neg hm2
        simpa [one_add_one_eq_two] using hn
      exact False.elim (h2 h2')
    · exact ⟨1, rfl⟩
    · exact ⟨-1, rfl⟩
  obtain ⟨k, rfl⟩ := hxsr
  rcases z with m | m
  · have hconj : r m * sr k * (r m)⁻¹ ∈ (K : Set (DihedralGroup 4)) :=
      (Subgroup.mem_normalizer_iff.mp hz (sr k)).mp hxK
    rw [hKeq, inv_r, r_mul_sr, sr_mul_r] at hconj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, sr.injEq,
      false_or] at hconj
    have h2m : (2 : ZMod 4) * m = 0 := by
      have hsub' : k - (2 * m) = k := by
        convert hconj using 1
        ring
      exact sub_eq_self.mp hsub'
    rw [sq, r_mul_r, ← two_mul, h2m]
    exact K.one_mem
  · rw [sq, sr_mul_sr, sub_self]
    exact K.one_mem

end DihedralGroup

end Papers.arxiv_2404_06887
