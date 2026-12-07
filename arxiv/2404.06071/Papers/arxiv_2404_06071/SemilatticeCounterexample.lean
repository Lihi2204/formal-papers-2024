module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guram Bezhanishvili, James Madden, M.
   Andrew Moshier, Marcus Tressl, Joanne Walters-Wayland, "Subfitness in distributive
   (semi)lattices", arXiv:2404.06071, https://arxiv.org/abs/2404.06071, DOI:
   https://doi.org/10.1007/s00233-025-10506-5. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Order.Semilattice.Distributive
public import PaperLib.Order.Semilattice.InjectiveHull

/-!
# Non-Directedness of Subfit Elements in Distributive Semilattices

This module constructs the bounded distributive meet-semilattice `MeetSemilatticeA` of finite and
cofinite subsets of `ℕ` whose meet-subfit elements fail to form an order filter, together with its
order-dual bounded distributive join-semilattice `JoinSemilatticeDual` whose join-subfit elements
fail to form an order ideal. This resolves in the negative the question raised by James Madden at
BLAST 2022 of whether the join-subfit elements of an arbitrary distributive join-semilattice form
an ideal.

## Main declarations

- **Powerset families and carrier classification** (`namespace Order.SubfitCounterexample`):
  `finGeThree`, `finZero`, `finOne`, `finZeroOne`, `finOneTwo`, `cofinZeroOneTwo`,
  `finZeroOneTwo`, `traceZeroOneTwo`, `carrierA`, `mem_carrierA_iff_finite_or_cofin`,
  `mem_carrierA_iff_rule`, `disjoint_carrierA_finZeroOneTwo`, `empty_mem_carrierA`,
  `univ_mem_carrierA`, `inter_mem_carrierA`.
- **Generated bounded sublattice** (`namespace Order.SubfitCounterexample`):
  `envelopeSublatticeB`, `coe_envelopeSublatticeB`, `coe_envelopeSublatticeB_diff_carrierA`,
  `not_isMeetSubfit_envelopeSublatticeB`.
- **Bundled meet-semilattice and principal upsets** (`namespace Order.SubfitCounterexample`):
  `MeetSemilatticeA`, `elemA`, `elemB`, `elemC`, `elemZeroOne`, `elemA_le_iff_coe_mem`,
  `image_coe_Ici_elemA`, `elemB_le_iff_coe_mem`, `image_coe_Ici_elemB`.
- **Meet-subfitness, cone lattices, and distributivity** (`namespace Order.SubfitCounterexample`):
  `isMeetSubfitElem_elemA`, `isMeetSubfitElem_elemB`, `not_isMeetSubfit_meetSemilatticeA`,
  `not_isMeetSubfitElem_bot`, `not_isMeetSubfitElem_elemA_inf_elemB`,
  `union_mem_carrierA_of_elemA_le`, `supIciElemA`, `distribLatticeIciElemA`,
  `instIsDistribInfIciElemB`, `not_exists_isLUB_elemZeroOne_elemC`,
  `not_exists_isLUB_Ici_elemB`, `instIsDistribInfMeetSemilatticeA`.
- **Negative solution to Madden's question**:
  `Order.SubfitCounterexample.not_isPFilter_setOf_isMeetSubfitElem`,
  `Order.SubfitCounterexample.JoinSemilatticeDual`,
  `Order.SubfitCounterexample.not_isIdeal_setOf_isJoinSubfitElem_joinSemilatticeDual`,
  `Order.SubfitCounterexample.not_isJoinSubfit_distribEnvelope_joinSemilatticeDual`,
  `Order.exists_bounded_isDistribSup_not_isIdeal_isJoinSubfitElem`,
  `Order.exists_bounded_isDistribInf_not_isPFilter_isMeetSubfitElem`.

## Source correspondence

- `subfit.tex` (Section 3,
  lines 466–752, and Abstract / Section 1 lines 263–265, 329–331):
  - Powerset families $\mathcal{F}, \mathcal{F}_0, \mathcal{F}_1, \mathcal{F}_{01},
    \mathcal{F}_{12}, \mathcal{C}_{012}, \mathcal{F}_{012}, A_{012}, A$ (lines 474–490, 662–666):
    `finGeThree`, `finZero`, `finOne`, `finZeroOne`, `finOneTwo`, `cofinZeroOneTwo`,
    `finZeroOneTwo`, `traceZeroOneTwo`, `carrierA`, `mem_carrierA_iff_finite_or_cofin`,
    `disjoint_carrierA_finZeroOneTwo`, `MeetSemilatticeA`, `elemA`, `elemB`, `elemC`,
    `elemZeroOne`.
  - Generated sublattice $B$ and $B \setminus A = \mathcal{F}_{012}$ (lines 488–489, 668–669):
    `envelopeSublatticeB`, `coe_envelopeSublatticeB`, `coe_envelopeSublatticeB_diff_carrierA`,
    `not_isMeetSubfit_envelopeSublatticeB`.
  - Principal upsets ${\uparrow}a$ and ${\uparrow}b$ (lines 673–676):
    `elemA_le_iff_coe_mem`, `image_coe_Ici_elemA`, `elemB_le_iff_coe_mem`, `image_coe_Ici_elemB`.
  - Claim 1 (lines 678–684): `isMeetSubfitElem_elemA`.
  - Claim 2 (lines 686–690): `isMeetSubfitElem_elemB`.
  - Claim 3 (lines 692–697): `not_isMeetSubfit_meetSemilatticeA`,
    `not_isMeetSubfitElem_bot`, `not_isMeetSubfitElem_elemA_inf_elemB`.
  - Claim 4 (lines 699–703): `union_mem_carrierA_of_elemA_le`, `supIciElemA`,
    `distribLatticeIciElemA`.
  - Claim 5 (lines 706–724): `instIsDistribInfIciElemB`, `not_exists_isLUB_Ici_elemB`,
    `not_exists_isLUB_elemZeroOne_elemC`.
  - Claim 6 (lines 731–748): `instIsDistribInfMeetSemilatticeA`.
  - Negative solution to Madden's question (lines 263–265, 329–331, 469–472):
    `not_isPFilter_setOf_isMeetSubfitElem`, `JoinSemilatticeDual`,
    `not_isIdeal_setOf_isJoinSubfitElem_joinSemilatticeDual`,
    `Order.exists_bounded_isDistribSup_not_isIdeal_isJoinSubfitElem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_06071

open PaperLib

namespace Order
namespace SubfitCounterexample

/-! ### Concrete powerset families and finite/cofinite classification -/

/-- The family `ℱ` of finite subsets of `{n : ℕ | 3 ≤ n}`. -/
@[expose] def finGeThree : Set (Set ℕ) := {F : Set ℕ | F.Finite ∧ ∀ n ∈ F, 3 ≤ n}
/-- Unfolding equation for `Order.SubfitCounterexample.finGeThree`. -/
theorem finGeThree_def : finGeThree = {F : Set ℕ | F.Finite ∧ ∀ n ∈ F, 3 ≤ n} := rfl
@[simp, grind =] theorem mem_finGeThree_iff {F : Set ℕ} :
    F ∈ finGeThree ↔ F.Finite ∧ ∀ n ∈ F, 3 ≤ n := Iff.rfl

/-- The family `ℱ₀ = {F ∪ {0} | F ∈ finGeThree}`. -/
@[expose] def finZero : Set (Set ℕ) := {S : Set ℕ | ∃ F ∈ finGeThree, S = F ∪ {0}}
/-- Unfolding equation for `Order.SubfitCounterexample.finZero`. -/
theorem finZero_def : finZero = {S : Set ℕ | ∃ F ∈ finGeThree, S = F ∪ {0}} := rfl
@[simp, grind =] theorem mem_finZero_iff {S : Set ℕ} :
    S ∈ finZero ↔ ∃ F ∈ finGeThree, S = F ∪ {0} := Iff.rfl

/-- The family `ℱ₁ = {F ∪ {1} | F ∈ finGeThree}`. -/
@[expose] def finOne : Set (Set ℕ) := {S : Set ℕ | ∃ F ∈ finGeThree, S = F ∪ {1}}
/-- Unfolding equation for `Order.SubfitCounterexample.finOne`. -/
theorem finOne_def : finOne = {S : Set ℕ | ∃ F ∈ finGeThree, S = F ∪ {1}} := rfl
@[simp, grind =] theorem mem_finOne_iff {S : Set ℕ} :
    S ∈ finOne ↔ ∃ F ∈ finGeThree, S = F ∪ {1} := Iff.rfl

/-- The family `ℱ₀₁ = {F ∪ {0, 1} | F ∈ finGeThree}`. -/
@[expose] def finZeroOne : Set (Set ℕ) := {S : Set ℕ | ∃ F ∈ finGeThree, S = F ∪ {0, 1}}
/-- Unfolding equation for `Order.SubfitCounterexample.finZeroOne`. -/
theorem finZeroOne_def : finZeroOne = {S : Set ℕ | ∃ F ∈ finGeThree, S = F ∪ {0, 1}} := rfl
@[simp, grind =] theorem mem_finZeroOne_iff {S : Set ℕ} :
    S ∈ finZeroOne ↔ ∃ F ∈ finGeThree, S = F ∪ {0, 1} := Iff.rfl

/-- The family `ℱ₁₂ = {F ∪ {1, 2} | F ∈ finGeThree}`. -/
@[expose] def finOneTwo : Set (Set ℕ) := {S : Set ℕ | ∃ F ∈ finGeThree, S = F ∪ {1, 2}}
/-- Unfolding equation for `Order.SubfitCounterexample.finOneTwo`. -/
theorem finOneTwo_def : finOneTwo = {S : Set ℕ | ∃ F ∈ finGeThree, S = F ∪ {1, 2}} := rfl
@[simp, grind =] theorem mem_finOneTwo_iff {S : Set ℕ} :
    S ∈ finOneTwo ↔ ∃ F ∈ finGeThree, S = F ∪ {1, 2} := Iff.rfl

/-- The family `𝒞₀₁₂` of cofinite subsets of `ℕ` containing `{0, 1, 2}`. -/
@[expose] def cofinZeroOneTwo : Set (Set ℕ) := {C : Set ℕ | Cᶜ.Finite ∧ ({0, 1, 2} : Set ℕ) ⊆ C}
/-- Unfolding equation for `Order.SubfitCounterexample.cofinZeroOneTwo`. -/
theorem cofinZeroOneTwo_def :
    cofinZeroOneTwo = {C : Set ℕ | Cᶜ.Finite ∧ ({0, 1, 2} : Set ℕ) ⊆ C} := rfl
@[simp, grind =] theorem mem_cofinZeroOneTwo_iff {C : Set ℕ} :
    C ∈ cofinZeroOneTwo ↔ Cᶜ.Finite ∧ ({0, 1, 2} : Set ℕ) ⊆ C := Iff.rfl

/-- The missing finite family `ℱ₀₁₂ = {F ∪ {0, 1, 2} | F ∈ finGeThree}` outside `carrierA`. -/
@[expose] def finZeroOneTwo : Set (Set ℕ) := {S : Set ℕ | ∃ F ∈ finGeThree, S = F ∪ {0, 1, 2}}
/-- Unfolding equation for `Order.SubfitCounterexample.finZeroOneTwo`. -/
theorem finZeroOneTwo_def :
    finZeroOneTwo = {S : Set ℕ | ∃ F ∈ finGeThree, S = F ∪ {0, 1, 2}} := rfl
@[simp, grind =] theorem mem_finZeroOneTwo_iff {S : Set ℕ} :
    S ∈ finZeroOneTwo ↔ ∃ F ∈ finGeThree, S = F ∪ {0, 1, 2} := Iff.rfl

/-- Allowed intersection traces `A₀₁₂ = {∅, {0}, {1}, {0, 1}, {1, 2}}` on `{0, 1, 2}` for finite
members of `carrierA`. -/
@[expose] def traceZeroOneTwo : Set (Set ℕ) := {∅, {0}, {1}, {0, 1}, {1, 2}}
/-- Unfolding equation for `Order.SubfitCounterexample.traceZeroOneTwo`. -/
theorem traceZeroOneTwo_def : traceZeroOneTwo = {∅, {0}, {1}, {0, 1}, {1, 2}} := rfl
@[simp, grind =] theorem mem_traceZeroOneTwo_iff {T : Set ℕ} :
    T ∈ traceZeroOneTwo ↔ T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = {0, 1} ∨ T = {1, 2} := by
  simp [traceZeroOneTwo_def]

/-- The powerset family `A = ℱ ∪ ℱ₀ ∪ ℱ₁ ∪ ℱ₀₁ ∪ ℱ₁₂ ∪ 𝒞₀₁₂` forming the underlying set of
`MeetSemilatticeA`. -/
@[expose] def carrierA : Set (Set ℕ) :=
  finGeThree ∪ finZero ∪ finOne ∪ finZeroOne ∪ finOneTwo ∪ cofinZeroOneTwo
/-- Unfolding equation for `Order.SubfitCounterexample.carrierA`. -/
theorem carrierA_def :
    carrierA = finGeThree ∪ finZero ∪ finOne ∪ finZeroOne ∪ finOneTwo ∪ cofinZeroOneTwo := rfl
@[grind =] theorem mem_carrierA_iff {E : Set ℕ} :
    E ∈ carrierA ↔
      E ∈ finGeThree ∨ E ∈ finZero ∨ E ∈ finOne ∨ E ∈ finZeroOne ∨ E ∈ finOneTwo ∨
        E ∈ cofinZeroOneTwo := by
  simp only [carrierA_def, Set.mem_union]; tauto

private lemma finite_zero_one_two : ({0, 1, 2} : Set ℕ).Finite := by simp

private lemma infinite_Ici_three : (Set.Ici 3 : Set ℕ).Infinite := fun hfin ↦ by
  have huniv : ({0, 1, 2} ∪ Set.Ici 3 : Set ℕ) = Set.univ := by
    ext n
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Ici, Set.mem_univ,
      iff_true]
    omega
  exact Set.infinite_univ (huniv ▸ finite_zero_one_two.union hfin)

private lemma exists_finGeThree_union_eq_iff {T : Set ℕ} (hT : T ⊆ {0, 1, 2}) {E : Set ℕ} :
    (∃ F ∈ finGeThree, E = F ∪ T) ↔ E.Finite ∧ E ∩ {0, 1, 2} = T := by
  refine ⟨?_, fun ⟨hfin, htrace⟩ ↦ ?_⟩
  · rintro ⟨F, ⟨hFfin, hFge⟩, rfl⟩
    refine ⟨hFfin.union (finite_zero_one_two.subset hT), Set.ext fun n ↦ ?_⟩
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hnFT, _⟩ ↦ hnFT.elim (fun hnF ↦ by have := hFge n hnF; omega) id, fun hnT ↦
      ⟨Or.inr hnT, by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hT hnT⟩⟩
  · refine ⟨E \ {0, 1, 2}, ⟨hfin.sdiff, fun n hn ↦ ?_⟩,
      htrace ▸ (Set.sdiff_union_inter E {0, 1, 2}).symm⟩
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    omega

private lemma mem_finGeThree_iff_trace {E : Set ℕ} :
    E ∈ finGeThree ↔ E.Finite ∧ E ∩ {0, 1, 2} = ∅ := by
  simpa only [Set.union_empty, exists_eq_right'] using
    exists_finGeThree_union_eq_iff (Set.empty_subset {0, 1, 2}) (E := E)

private lemma mem_finZero_iff_trace {E : Set ℕ} :
    E ∈ finZero ↔ E.Finite ∧ E ∩ {0, 1, 2} = {0} :=
  exists_finGeThree_union_eq_iff (by intro n hn; simp only [Set.mem_singleton_iff] at hn; simp [hn])

private lemma mem_finOne_iff_trace {E : Set ℕ} :
    E ∈ finOne ↔ E.Finite ∧ E ∩ {0, 1, 2} = {1} :=
  exists_finGeThree_union_eq_iff (by intro n hn; simp only [Set.mem_singleton_iff] at hn; simp [hn])

private lemma mem_finZeroOne_iff_trace {E : Set ℕ} :
    E ∈ finZeroOne ↔ E.Finite ∧ E ∩ {0, 1, 2} = {0, 1} :=
  exists_finGeThree_union_eq_iff (by
    intro n hn; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn ⊢; omega)

private lemma mem_finOneTwo_iff_trace {E : Set ℕ} :
    E ∈ finOneTwo ↔ E.Finite ∧ E ∩ {0, 1, 2} = {1, 2} :=
  exists_finGeThree_union_eq_iff (by
    intro n hn; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn ⊢; omega)

private lemma mem_finZeroOneTwo_iff_trace {E : Set ℕ} :
    E ∈ finZeroOneTwo ↔ E.Finite ∧ E ∩ {0, 1, 2} = {0, 1, 2} :=
  exists_finGeThree_union_eq_iff Set.Subset.rfl

private lemma not_finite_of_mem_cofinZeroOneTwo {C : Set ℕ} (hC : C ∈ cofinZeroOneTwo) :
    ¬ C.Finite := fun hfin ↦
  Set.infinite_univ (Set.union_compl_self C ▸ hfin.union hC.1)

private lemma eq_of_mem_zero_one_two {S T : Set ℕ} (hS : S ⊆ {0, 1, 2}) (hT : T ⊆ {0, 1, 2})
    (h0 : 0 ∈ S ↔ 0 ∈ T) (h1 : 1 ∈ S ↔ 1 ∈ T) (h2 : 2 ∈ S ↔ 2 ∈ T) : S = T :=
  Set.ext fun n ↦ ⟨fun hn ↦ by rcases hS hn with rfl | rfl | rfl <;> tauto,
    fun hn ↦ by rcases hT hn with rfl | rfl | rfl <;> tauto⟩

private lemma inter_zero_one_two_mem_traceZeroOneTwo_iff {E : Set ℕ} :
    E ∩ {0, 1, 2} ∈ traceZeroOneTwo ↔ (2 ∈ E → 1 ∈ E ∧ 0 ∉ E) := by
  rw [mem_traceZeroOneTwo_iff]
  refine ⟨fun h h2 ↦ ?_, fun h ↦ ?_⟩
  · have h2' : 2 ∈ E ∩ ({0, 1, 2} : Set ℕ) := ⟨h2, by simp⟩
    rcases h with h0 | h0 | h1 | h01 | h12
    · rw [h0] at h2'; exact False.elim h2'
    · rw [h0] at h2'; simp at h2'
    · rw [h1] at h2'; simp at h2'
    · rw [h01] at h2'; simp at h2'
    · exact ⟨(show 1 ∈ E ∩ ({0, 1, 2} : Set ℕ) by rw [h12]; simp).1,
        fun h0E ↦ (show 0 ∉ E ∩ ({0, 1, 2} : Set ℕ) by rw [h12]; simp) ⟨h0E, by simp⟩⟩
  · by_cases h2 : 2 ∈ E
    · obtain ⟨h1, h0⟩ := h h2
      exact Or.inr (Or.inr (Or.inr (Or.inr (eq_of_mem_zero_one_two Set.inter_subset_right
        (by intro n hn; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn ⊢; omega)
        (by simp [h0]) (by simp [h1]) (by simp [h2])))))
    · by_cases h0 : 0 ∈ E <;> by_cases h1 : 1 ∈ E
      · exact Or.inr (Or.inr (Or.inr (Or.inl (eq_of_mem_zero_one_two Set.inter_subset_right
          (by intro n hn; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn ⊢; omega)
          (by simp [h0]) (by simp [h1]) (by simp [h2])))))
      · exact Or.inr (Or.inl (eq_of_mem_zero_one_two Set.inter_subset_right
          (by intro n hn; simp only [Set.mem_singleton_iff] at hn; simp [hn])
          (by simp [h0]) (by simp [h1]) (by simp [h2])))
      · exact Or.inr (Or.inr (Or.inl (eq_of_mem_zero_one_two Set.inter_subset_right
          (by intro n hn; simp only [Set.mem_singleton_iff] at hn; simp [hn])
          (by simp [h0]) (by simp [h1]) (by simp [h2]))))
      · exact Or.inl (eq_of_mem_zero_one_two Set.inter_subset_right (Set.empty_subset _)
          (by simp [h0]) (by simp [h1]) (by simp [h2]))

/-- Finite/cofinite classification of `carrierA`: a subset `E : Set ℕ` belongs to `carrierA` if and
only if either `E` is finite with `E ∩ {0, 1, 2} ∈ traceZeroOneTwo`, or `E ∈ cofinZeroOneTwo`. -/
theorem mem_carrierA_iff_finite_or_cofin {E : Set ℕ} :
    E ∈ carrierA ↔ (E.Finite ∧ E ∩ {0, 1, 2} ∈ traceZeroOneTwo) ∨ E ∈ cofinZeroOneTwo := by
  rw [mem_carrierA_iff, mem_finGeThree_iff_trace, mem_finZero_iff_trace, mem_finOne_iff_trace,
    mem_finZeroOne_iff_trace, mem_finOneTwo_iff_trace, mem_traceZeroOneTwo_iff]
  tauto

/-- Implication-form classification of `carrierA`: a subset `E : Set ℕ` belongs to `carrierA` if
and only if either `E` is finite and satisfies `2 ∈ E → 1 ∈ E ∧ 0 ∉ E`, or
`E ∈ cofinZeroOneTwo`. -/
theorem mem_carrierA_iff_rule {E : Set ℕ} :
    E ∈ carrierA ↔ (E.Finite ∧ (2 ∈ E → 1 ∈ E ∧ 0 ∉ E)) ∨ E ∈ cofinZeroOneTwo := by
  rw [mem_carrierA_iff_finite_or_cofin, inter_zero_one_two_mem_traceZeroOneTwo_iff]

private lemma one_mem_of_two_mem_of_mem_carrierA {E : Set ℕ} (hE : E ∈ carrierA) (h2 : 2 ∈ E) :
    1 ∈ E := by
  rcases mem_carrierA_iff_rule.mp hE with ⟨_, hrule⟩ | hcofin
  · exact (hrule h2).1
  · exact hcofin.2 (by simp)

/-- `carrierA` and `finZeroOneTwo` are disjoint in `Set (Set ℕ)`. -/
theorem disjoint_carrierA_finZeroOneTwo : Disjoint carrierA finZeroOneTwo := by
  rw [Set.disjoint_left]
  intro E hA h012
  obtain ⟨hfin, htrace⟩ := mem_finZeroOneTwo_iff_trace.mp h012
  rcases mem_carrierA_iff_rule.mp hA with ⟨_, hrule⟩ | hcofin
  · have h0 : 0 ∈ E := (show 0 ∈ E ∩ ({0, 1, 2} : Set ℕ) by rw [htrace]; simp).1
    have h2 : 2 ∈ E := (show 2 ∈ E ∩ ({0, 1, 2} : Set ℕ) by rw [htrace]; simp).1
    exact (hrule h2).2 h0
  · exact not_finite_of_mem_cofinZeroOneTwo hcofin hfin

private lemma subset_of_mem_traceZeroOneTwo {S : Set ℕ} (hS : S ∈ traceZeroOneTwo) :
    S ⊆ {0, 1, 2} := by
  rcases mem_traceZeroOneTwo_iff.mp hS with rfl | rfl | rfl | rfl | rfl <;>
    intro n hn <;> simp only [Set.mem_empty_iff_false, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hn ⊢ <;> omega

/-- `traceZeroOneTwo` is closed under binary intersection. -/
theorem inter_mem_traceZeroOneTwo {S T : Set ℕ}
    (hS : S ∈ traceZeroOneTwo) (hT : T ∈ traceZeroOneTwo) : S ∩ T ∈ traceZeroOneTwo := by
  have hSsub := subset_of_mem_traceZeroOneTwo hS
  have hTsub := subset_of_mem_traceZeroOneTwo hT
  rw [← Set.inter_eq_self_of_subset_left hSsub] at hS
  rw [← Set.inter_eq_self_of_subset_left hTsub] at hT
  have hSno := inter_zero_one_two_mem_traceZeroOneTwo_iff.mp hS
  have hTno := inter_zero_one_two_mem_traceZeroOneTwo_iff.mp hT
  rw [← Set.inter_eq_self_of_subset_left (Set.inter_subset_left.trans hSsub),
    inter_zero_one_two_mem_traceZeroOneTwo_iff]
  exact fun ⟨h2S, h2T⟩ ↦ ⟨⟨(hSno h2S).1, (hTno h2T).1⟩, fun ⟨h0S, _⟩ ↦ (hSno h2S).2 h0S⟩

/-- The empty set `∅` belongs to `carrierA`. -/
@[simp] theorem empty_mem_carrierA : (∅ : Set ℕ) ∈ carrierA :=
  mem_carrierA_iff_rule.mpr (Or.inl ⟨Set.finite_empty, fun h ↦ False.elim h⟩)

/-- The full set `Set.univ` belongs to `carrierA`. -/
@[simp] theorem univ_mem_carrierA : (Set.univ : Set ℕ) ∈ carrierA :=
  mem_carrierA_iff_rule.mpr (Or.inr ⟨by simp, Set.subset_univ _⟩)

/-- `carrierA` is closed under binary intersection. -/
theorem inter_mem_carrierA {x y : Set ℕ} (hx : x ∈ carrierA) (hy : y ∈ carrierA) :
    x ∩ y ∈ carrierA := by
  rw [mem_carrierA_iff_rule] at hx hy ⊢
  rcases hx with ⟨hxfin, hxrule⟩ | hxcofin
  · refine Or.inl ⟨hxfin.subset Set.inter_subset_left, fun ⟨h2x, h2y⟩ ↦ ?_⟩
    have h1y : 1 ∈ y := one_mem_of_two_mem_of_mem_carrierA (mem_carrierA_iff_rule.mpr hy) h2y
    exact ⟨⟨(hxrule h2x).1, h1y⟩, fun ⟨h0x, _⟩ ↦ (hxrule h2x).2 h0x⟩
  · rcases hy with ⟨hyfin, hyrule⟩ | hycofin
    · exact Or.inl ⟨hyfin.subset Set.inter_subset_right, fun ⟨_, h2y⟩ ↦
        ⟨⟨hxcofin.2 (by simp), (hyrule h2y).1⟩, fun ⟨_, h0y⟩ ↦ (hyrule h2y).2 h0y⟩⟩
    · refine Or.inr ⟨?_, Set.subset_inter hxcofin.2 hycofin.2⟩
      rw [Set.compl_inter]
      exact hxcofin.1.union hycofin.1

private lemma union_mem_cofinZeroOneTwo_left {C V : Set ℕ} (hC : C ∈ cofinZeroOneTwo) :
    C ∪ V ∈ cofinZeroOneTwo :=
  ⟨by rw [Set.compl_union]; exact hC.1.subset Set.inter_subset_left,
    hC.2.trans Set.subset_union_left⟩

/-! ### Generated bounded sublattice `envelopeSublatticeB` -/

/-- The bounded sublattice `B` of `Set ℕ` generated by `carrierA`. -/
@[expose] def envelopeSublatticeB : BoundedSublattice (Set ℕ) :=
  BoundedSublattice.closure carrierA

/-- Unfolding equation for `Order.SubfitCounterexample.envelopeSublatticeB`. -/
theorem envelopeSublatticeB_def :
    envelopeSublatticeB = BoundedSublattice.closure carrierA := rfl

private lemma mem_carrierA_union_finZeroOneTwo_iff {E : Set ℕ} :
    E ∈ carrierA ∪ finZeroOneTwo ↔ (E.Finite ∧ (2 ∈ E → 1 ∈ E)) ∨ E ∈ cofinZeroOneTwo := by
  rw [Set.mem_union, mem_carrierA_iff_rule, mem_finZeroOneTwo_iff_trace]
  refine ⟨?_, ?_⟩
  · rintro ((⟨hfin, hrule⟩ | hcofin) | ⟨hfin, htrace⟩)
    · exact Or.inl ⟨hfin, fun h2 ↦ (hrule h2).1⟩
    · exact Or.inr hcofin
    · exact Or.inl ⟨hfin, fun _ ↦ (show 1 ∈ E ∩ ({0, 1, 2} : Set ℕ) by rw [htrace]; simp).1⟩
  · rintro (⟨hfin, h21⟩ | hcofin)
    · by_cases h2 : 2 ∈ E
      · by_cases h0 : 0 ∈ E
        · exact Or.inr ⟨hfin, eq_of_mem_zero_one_two Set.inter_subset_right Set.Subset.rfl
            (by simp [h0]) (by simp [h21 h2]) (by simp [h2])⟩
        · exact Or.inl (Or.inl ⟨hfin, fun h2' ↦ ⟨h21 h2', h0⟩⟩)
      · exact Or.inl (Or.inl ⟨hfin, fun h2' ↦ False.elim (h2 h2')⟩)
    · exact Or.inl (Or.inr hcofin)

/-- The underlying set of `envelopeSublatticeB` equals `carrierA ∪ finZeroOneTwo`. -/
theorem coe_envelopeSublatticeB :
    (envelopeSublatticeB : Set (Set ℕ)) = carrierA ∪ finZeroOneTwo := by
  let S : BoundedSublattice (Set ℕ) :=
    { carrier := carrierA ∪ finZeroOneTwo
      supClosed' := fun x hx y hy ↦ by
        rw [mem_carrierA_union_finZeroOneTwo_iff] at hx hy ⊢
        rcases hx with ⟨hxfin, hx21⟩ | hxcofin
        · exact hy.elim (fun ⟨hyfin, hy21⟩ ↦ Or.inl ⟨hxfin.union hyfin,
              fun h ↦ h.elim (Or.inl ∘ hx21) (Or.inr ∘ hy21)⟩)
            (fun hycofin ↦ Set.union_comm x y ▸ Or.inr (union_mem_cofinZeroOneTwo_left hycofin))
        · exact Or.inr (union_mem_cofinZeroOneTwo_left hxcofin)
      infClosed' := fun x hx y hy ↦ by
        rw [mem_carrierA_union_finZeroOneTwo_iff] at hx hy ⊢
        rcases hx with ⟨hxfin, hx21⟩ | hxcofin
        · exact Or.inl ⟨hxfin.subset Set.inter_subset_left, fun ⟨h2x, h2y⟩ ↦
            ⟨hx21 h2x, hy.elim (fun h ↦ h.2 h2y) (fun h ↦ h.2 (by simp))⟩⟩
        · exact hy.elim (fun ⟨hyfin, hy21⟩ ↦ Or.inl ⟨hyfin.subset Set.inter_subset_right,
              fun ⟨_, h2y⟩ ↦ ⟨hxcofin.2 (by simp), hy21 h2y⟩⟩)
            (fun hycofin ↦ Or.inr ⟨Set.compl_inter x y ▸ hxcofin.1.union hycofin.1,
              Set.subset_inter hxcofin.2 hycofin.2⟩)
      bot_mem' := Or.inl empty_mem_carrierA
      top_mem' := Or.inl univ_mem_carrierA }
  refine Set.Subset.antisymm (envelopeSublatticeB_def ▸
    BoundedSublattice.closure_le (S := S).mpr Set.subset_union_left) ?_
  rintro E (hA | ⟨F, hF, rfl⟩)
  · exact BoundedSublattice.subset_closure carrierA hA
  · have hF0 : F ∪ {0} ∈ carrierA := mem_carrierA_iff.mpr (Or.inr (Or.inl ⟨F, hF, rfl⟩))
    have h12 : ({1, 2} : Set ℕ) ∈ carrierA := mem_carrierA_iff_rule.mpr (Or.inl ⟨by simp, by simp⟩)
    have heq : F ∪ {0, 1, 2} = (F ∪ {0}) ∪ {1, 2} := by
      ext n; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [heq, envelopeSublatticeB_def]
    exact (BoundedSublattice.closure carrierA).sup_mem
      (BoundedSublattice.subset_closure carrierA hF0)
      (BoundedSublattice.subset_closure carrierA h12)

@[simp, grind =] theorem mem_envelopeSublatticeB_iff {E : Set ℕ} :
    E ∈ envelopeSublatticeB ↔ E ∈ carrierA ∨ E ∈ finZeroOneTwo := by
  rw [← SetLike.mem_coe, coe_envelopeSublatticeB, Set.mem_union]

/-- The set difference `(envelopeSublatticeB : Set (Set ℕ)) \ carrierA` equals `finZeroOneTwo`. -/
theorem coe_envelopeSublatticeB_diff_carrierA :
    (envelopeSublatticeB : Set (Set ℕ)) \ carrierA = finZeroOneTwo := by
  rw [coe_envelopeSublatticeB]; ext E; simp only [Set.mem_sdiff, Set.mem_union]
  exact ⟨fun ⟨h, hnA⟩ ↦ h.resolve_left hnA,
    fun h ↦ ⟨Or.inr h, Set.disjoint_right.mp disjoint_carrierA_finZeroOneTwo h⟩⟩

/-- The bounded distributive lattice `↥envelopeSublatticeB` generated by `carrierA` in `Set ℕ` is
not meet-subfit. -/
theorem not_isMeetSubfit_envelopeSublatticeB : ¬ Order.IsMeetSubfit ↥envelopeSublatticeB := by
  intro hsub
  let u : ↥envelopeSublatticeB := ⟨{1}, mem_envelopeSublatticeB_iff.mpr
    (Or.inl (mem_carrierA_iff_rule.mpr (Or.inl ⟨Set.finite_singleton 1, by simp⟩)))⟩
  let v : ↥envelopeSublatticeB := ⟨{1, 2}, mem_envelopeSublatticeB_iff.mpr
    (Or.inl (mem_carrierA_iff_rule.mpr (Or.inl ⟨by simp, by simp⟩)))⟩
  have hle : v ≤ u :=
    Order.IsMeetSubfit.le_of_forall_inf_eq_bot (a := v) (b := u) fun z hz ↦ by
      have hz' : ({1} : Set ℕ) ∩ (z : Set ℕ) = ∅ := congr_arg Subtype.val hz
      have h1z : 1 ∉ (z : Set ℕ) := fun h1 ↦ by
        have hmem : 1 ∈ ({1} : Set ℕ) ∩ (z : Set ℕ) := ⟨rfl, h1⟩; rw [hz'] at hmem; exact hmem
      have h2z : 2 ∉ (z : Set ℕ) := fun h2 ↦
        (mem_carrierA_union_finZeroOneTwo_iff.mp (coe_envelopeSublatticeB ▸ z.2)).elim
          (fun ⟨_, h21⟩ ↦ h1z (h21 h2)) (fun hc ↦ h1z (hc.2 (by simp)))
      refine Subtype.ext (Set.ext fun n ↦ ?_)
      change n ∈ ({1, 2} : Set ℕ) ∩ (z : Set ℕ) ↔ n ∈ (∅ : Set ℕ)
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl | rfl, hnz⟩ <;> [exact h1z hnz; exact h2z hnz]
  exact absurd (Set.mem_singleton_iff.mp (hle (Set.mem_insert_of_mem 1 rfl))) (by decide)

/-! ### Bundled meet-semilattice `MeetSemilatticeA`, distinguished elements, and upsets -/

/-- Bundled bounded meet-semilattice whose carrier is `carrierA ⊆ Set ℕ`, ordered by inclusion with
binary meet given by set intersection. -/
@[ext]
structure MeetSemilatticeA where
  /-- Underlying subset of `ℕ`. -/
  val : Set ℕ
  /-- Membership of `val` in `Order.SubfitCounterexample.carrierA`. -/
  property : val ∈ carrierA

namespace MeetSemilatticeA

/-- `SetLike` structure viewing each element of `MeetSemilatticeA` as a subset of `ℕ`. -/
instance instSetLike : SetLike MeetSemilatticeA ℕ where
  coe := val
  coe_injective _ _ := MeetSemilatticeA.ext

@[simp, grind =] theorem val_eq_coe (x : MeetSemilatticeA) : x.val = (x : Set ℕ) := rfl
@[simp, grind =] theorem coe_mk (s : Set ℕ) (hs : s ∈ carrierA) :
    ((⟨s, hs⟩ : MeetSemilatticeA) : Set ℕ) = s := rfl
@[simp, grind =] theorem mem_mk {s : Set ℕ} {hs : s ∈ carrierA} {n : ℕ} :
    n ∈ (⟨s, hs⟩ : MeetSemilatticeA) ↔ n ∈ s := Iff.rfl

/-- Every element of `MeetSemilatticeA` coerces to a member of `carrierA`. -/
theorem coe_mem_carrierA (x : MeetSemilatticeA) : (x : Set ℕ) ∈ carrierA := x.property

/-- Meet-semilattice structure on `MeetSemilatticeA` ordered by inclusion with `(x ⊓ y)` given by
set intersection. -/
instance instSemilatticeInf : SemilatticeInf MeetSemilatticeA where
  __ := PartialOrder.ofSetLike MeetSemilatticeA
  inf x y := ⟨(x : Set ℕ) ∩ (y : Set ℕ), inter_mem_carrierA x.property y.property⟩
  inf_le_left _ _ _ := And.left
  inf_le_right _ _ _ := And.right
  le_inf _ _ _ h₁ h₂ _ hn := ⟨h₁ hn, h₂ hn⟩

/-- Bounded order structure on `MeetSemilatticeA` with `⊥ = ∅` and `⊤ = Set.univ`. -/
instance instBoundedOrder : BoundedOrder MeetSemilatticeA where
  bot := ⟨∅, empty_mem_carrierA⟩
  bot_le _ _ := False.elim
  top := ⟨Set.univ, univ_mem_carrierA⟩
  le_top _ _ _ := trivial

/-- Default inhabited instance on `MeetSemilatticeA` given by `⊥`. -/
instance instInhabited : Inhabited MeetSemilatticeA := ⟨⊥⟩

@[simp, norm_cast, grind =] theorem coe_inf (x y : MeetSemilatticeA) :
    ((x ⊓ y : MeetSemilatticeA) : Set ℕ) = (x : Set ℕ) ∩ (y : Set ℕ) := rfl
@[simp, grind =] theorem mem_inf_iff {x y : MeetSemilatticeA} {n : ℕ} :
    n ∈ x ⊓ y ↔ n ∈ x ∧ n ∈ y := Iff.rfl
@[simp, norm_cast, grind =] theorem coe_bot : ((⊥ : MeetSemilatticeA) : Set ℕ) = ∅ := rfl
@[simp] theorem notMem_bot (n : ℕ) : n ∉ (⊥ : MeetSemilatticeA) := id
@[simp, norm_cast, grind =] theorem coe_top : ((⊤ : MeetSemilatticeA) : Set ℕ) = Set.univ := rfl
@[simp] theorem mem_top (n : ℕ) : n ∈ (⊤ : MeetSemilatticeA) := trivial

/-- `MeetSemilatticeA` is nontrivial (`⊥ ≠ ⊤`). -/
instance instNontrivial : Nontrivial MeetSemilatticeA :=
  ⟨⟨⊥, ⊤, fun h ↦ notMem_bot 0 (h ▸ mem_top 0)⟩⟩

end MeetSemilatticeA

/-- Distinguished singleton element `a = {0}` of `MeetSemilatticeA`. -/
@[expose] def elemA : MeetSemilatticeA :=
  ⟨{0}, mem_carrierA_iff_rule.mpr (Or.inl ⟨Set.finite_singleton 0, by simp⟩)⟩
/-- Unfolding equation for `Order.SubfitCounterexample.elemA`. -/
theorem elemA_def :
    elemA = ⟨{0}, mem_carrierA_iff_rule.mpr (Or.inl ⟨Set.finite_singleton 0, by simp⟩)⟩ := rfl
@[simp, norm_cast, grind =] theorem coe_elemA : (elemA : Set ℕ) = {0} := rfl
@[simp, grind =] theorem mem_elemA_iff {n : ℕ} : n ∈ elemA ↔ n = 0 := Set.mem_singleton_iff

/-- Distinguished singleton element `b = {1}` of `MeetSemilatticeA`. -/
@[expose] def elemB : MeetSemilatticeA :=
  ⟨{1}, mem_carrierA_iff_rule.mpr (Or.inl ⟨Set.finite_singleton 1, by simp⟩)⟩
/-- Unfolding equation for `Order.SubfitCounterexample.elemB`. -/
theorem elemB_def :
    elemB = ⟨{1}, mem_carrierA_iff_rule.mpr (Or.inl ⟨Set.finite_singleton 1, by simp⟩)⟩ := rfl
@[simp, norm_cast, grind =] theorem coe_elemB : (elemB : Set ℕ) = {1} := rfl
@[simp, grind =] theorem mem_elemB_iff {n : ℕ} : n ∈ elemB ↔ n = 1 := Set.mem_singleton_iff

/-- Distinguished two-element subset `c = {1, 2}` of `MeetSemilatticeA`. -/
@[expose] def elemC : MeetSemilatticeA :=
  ⟨{1, 2}, mem_carrierA_iff_rule.mpr (Or.inl ⟨by simp, by simp⟩)⟩
/-- Unfolding equation for `Order.SubfitCounterexample.elemC`. -/
theorem elemC_def :
    elemC = ⟨{1, 2}, mem_carrierA_iff_rule.mpr (Or.inl ⟨by simp, by simp⟩)⟩ := rfl
@[simp, norm_cast, grind =] theorem coe_elemC : (elemC : Set ℕ) = {1, 2} := rfl
@[simp, grind =] theorem mem_elemC_iff {n : ℕ} : n ∈ elemC ↔ n = 1 ∨ n = 2 := by
  simp [← SetLike.mem_coe]

/-- Distinguished two-element subset `{0, 1}` of `MeetSemilatticeA`. -/
@[expose] def elemZeroOne : MeetSemilatticeA :=
  ⟨{0, 1}, mem_carrierA_iff_rule.mpr (Or.inl ⟨by simp, by simp⟩)⟩
/-- Unfolding equation for `Order.SubfitCounterexample.elemZeroOne`. -/
theorem elemZeroOne_def :
    elemZeroOne = ⟨{0, 1}, mem_carrierA_iff_rule.mpr (Or.inl ⟨by simp, by simp⟩)⟩ := rfl
@[simp, norm_cast, grind =] theorem coe_elemZeroOne : (elemZeroOne : Set ℕ) = {0, 1} := rfl
@[simp, grind =] theorem mem_elemZeroOne_iff {n : ℕ} : n ∈ elemZeroOne ↔ n = 0 ∨ n = 1 := by
  simp [← SetLike.mem_coe]

@[simp, grind =] theorem elemA_inf_elemB : elemA ⊓ elemB = ⊥ := SetLike.ext fun _ ↦ by simp; omega
@[simp, grind =] theorem elemB_inf_elemA : elemB ⊓ elemA = ⊥ := by rw [inf_comm, elemA_inf_elemB]
@[simp, grind =] theorem elemA_inf_elemC : elemA ⊓ elemC = ⊥ := SetLike.ext fun _ ↦ by simp; omega
@[simp, grind =] theorem elemB_inf_elemC : elemB ⊓ elemC = elemB :=
  SetLike.ext fun _ ↦ by simp; omega
@[simp, grind =] theorem elemZeroOne_inf_elemC : elemZeroOne ⊓ elemC = elemB :=
  SetLike.ext fun _ ↦ by simp; omega

/-- `elemA ≤ elemZeroOne` in `MeetSemilatticeA`. -/
theorem elemA_le_elemZeroOne : elemA ≤ elemZeroOne := fun _ hn ↦
  mem_elemZeroOne_iff.mpr (Or.inl (mem_elemA_iff.mp hn))
/-- `elemB ≤ elemZeroOne` in `MeetSemilatticeA`. -/
theorem elemB_le_elemZeroOne : elemB ≤ elemZeroOne := fun _ hn ↦
  mem_elemZeroOne_iff.mpr (Or.inr (mem_elemB_iff.mp hn))
/-- `elemB ≤ elemC` in `MeetSemilatticeA`. -/
theorem elemB_le_elemC : elemB ≤ elemC := fun _ hn ↦
  mem_elemC_iff.mpr (Or.inl (mem_elemB_iff.mp hn))
/-- `¬ elemC ≤ elemB` in `MeetSemilatticeA`. -/
theorem not_elemC_le_elemB : ¬ elemC ≤ elemB := fun h ↦
  absurd (mem_elemB_iff.mp (h (mem_elemC_iff.mpr (Or.inr rfl)))) (by decide)

/-- Characterization of the principal upset `{x : MeetSemilatticeA | elemA ≤ x}` by membership of
the underlying set in `finZero ∪ finZeroOne ∪ cofinZeroOneTwo`. -/
theorem elemA_le_iff_coe_mem {x : MeetSemilatticeA} :
    elemA ≤ x ↔ (x : Set ℕ) ∈ finZero ∪ finZeroOne ∪ cofinZeroOneTwo := by
  rw [← SetLike.coe_subset_coe, coe_elemA, Set.singleton_subset_iff]
  refine ⟨fun h0 ↦ ?_, fun hmem ↦ ?_⟩
  · rcases mem_carrierA_iff.mp x.coe_mem_carrierA with hF | hF0 | hF1 | hF01 | hF12 | hcofin
    · exact False.elim (by have := hF.2 0 h0; omega)
    · exact Or.inl (Or.inl hF0)
    · exact False.elim ((show 0 ∉ (x : Set ℕ) ∩ {0, 1, 2} by
        rw [(mem_finOne_iff_trace.mp hF1).2]; simp) ⟨h0, by simp⟩)
    · exact Or.inl (Or.inr hF01)
    · exact False.elim ((show 0 ∉ (x : Set ℕ) ∩ {0, 1, 2} by
        rw [(mem_finOneTwo_iff_trace.mp hF12).2]; simp) ⟨h0, by simp⟩)
    · exact Or.inr hcofin
  · rcases hmem with (⟨F, _, hxeq⟩ | ⟨F, _, hxeq⟩) | hcofin
    · rw [hxeq]; simp
    · rw [hxeq]; simp
    · exact hcofin.2 (by simp)

/-- The underlying sets of `{x : MeetSemilatticeA | elemA ≤ x}` are precisely
`finZero ∪ finZeroOne ∪ cofinZeroOneTwo`. -/
theorem image_coe_Ici_elemA :
    ((↑) : MeetSemilatticeA → Set ℕ) '' {x : MeetSemilatticeA | elemA ≤ x} =
      finZero ∪ finZeroOne ∪ cofinZeroOneTwo := by
  ext S; simp only [Set.mem_image]
  refine ⟨by rintro ⟨x, hx, rfl⟩; exact elemA_le_iff_coe_mem.mp hx, fun hS ↦ ?_⟩
  have hSA : S ∈ carrierA := by
    rcases hS with (h0 | h01) | hcofin
    · exact mem_carrierA_iff.mpr (Or.inr (Or.inl h0))
    · exact mem_carrierA_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl h01))))
    · exact mem_carrierA_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hcofin)))))
  exact ⟨⟨S, hSA⟩, elemA_le_iff_coe_mem.mpr hS, rfl⟩

/-- Characterization of the principal upset `{x : MeetSemilatticeA | elemB ≤ x}` by membership of
the underlying set in `finOne ∪ finZeroOne ∪ finOneTwo ∪ cofinZeroOneTwo`. -/
theorem elemB_le_iff_coe_mem {x : MeetSemilatticeA} :
    elemB ≤ x ↔ (x : Set ℕ) ∈ finOne ∪ finZeroOne ∪ finOneTwo ∪ cofinZeroOneTwo := by
  rw [← SetLike.coe_subset_coe, coe_elemB, Set.singleton_subset_iff]
  refine ⟨fun h1 ↦ ?_, fun hmem ↦ ?_⟩
  · rcases mem_carrierA_iff.mp x.coe_mem_carrierA with hF | hF0 | hF1 | hF01 | hF12 | hcofin
    · exact False.elim (by have := hF.2 1 h1; omega)
    · exact False.elim ((show 1 ∉ (x : Set ℕ) ∩ {0, 1, 2} by
        rw [(mem_finZero_iff_trace.mp hF0).2]; simp) ⟨h1, by simp⟩)
    · exact Or.inl (Or.inl (Or.inl hF1))
    · exact Or.inl (Or.inl (Or.inr hF01))
    · exact Or.inl (Or.inr hF12)
    · exact Or.inr hcofin
  · rcases hmem with ((⟨F, _, hxeq⟩ | ⟨F, _, hxeq⟩) | ⟨F, _, hxeq⟩) | hcofin
    · rw [hxeq]; simp
    · rw [hxeq]; simp
    · rw [hxeq]; simp
    · exact hcofin.2 (by simp)

/-- The underlying sets of `{x : MeetSemilatticeA | elemB ≤ x}` are precisely
`finOne ∪ finZeroOne ∪ finOneTwo ∪ cofinZeroOneTwo`. -/
theorem image_coe_Ici_elemB :
    ((↑) : MeetSemilatticeA → Set ℕ) '' {x : MeetSemilatticeA | elemB ≤ x} =
      finOne ∪ finZeroOne ∪ finOneTwo ∪ cofinZeroOneTwo := by
  ext S; simp only [Set.mem_image]
  refine ⟨by rintro ⟨x, hx, rfl⟩; exact elemB_le_iff_coe_mem.mp hx, fun hS ↦ ?_⟩
  have hSA : S ∈ carrierA := by
    rcases hS with ((h1 | h01) | h12) | hcofin
    · exact mem_carrierA_iff.mpr (Or.inr (Or.inr (Or.inl h1)))
    · exact mem_carrierA_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl h01))))
    · exact mem_carrierA_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h12)))))
    · exact mem_carrierA_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hcofin)))))
  exact ⟨⟨S, hSA⟩, elemB_le_iff_coe_mem.mpr hS, rfl⟩

/-! ### Meet-subfitness of `elemA` and `elemB` and non-meet-subfitness of `MeetSemilatticeA` -/

private lemma exists_sep_singleton {a u v : MeetSemilatticeA} {k₀ n : ℕ}
    (ha : (a : Set ℕ) = {k₀}) (hu : a ≤ u) (hv : a ≤ v) (hnv : n ∈ v) (hnu : n ∉ u)
    (hZ : ({k₀, n} : Set ℕ) ∈ carrierA) :
    ∃ z ≥ a, u ⊓ z = a ∧ a < v ⊓ z := by
  have hk₀u : k₀ ∈ (u : Set ℕ) := hu (by rw [← SetLike.mem_coe, ha]; rfl)
  have hnk₀ : n ≠ k₀ := fun h ↦ hnu (h ▸ hk₀u)
  let z : MeetSemilatticeA := ⟨{k₀, n}, hZ⟩
  have haz : a ≤ z := fun k hk ↦ by
    have hk' : k = k₀ := by rwa [← SetLike.mem_coe, ha, Set.mem_singleton_iff] at hk
    exact Set.mem_insert_iff.mpr (Or.inl hk')
  refine ⟨z, haz, SetLike.ext fun k ↦ ?_, lt_of_le_of_ne (le_inf hv haz) fun heq ↦ ?_⟩
  · change k ∈ (u : Set ℕ) ∧ k ∈ ({k₀, n} : Set ℕ) ↔ k ∈ (a : Set ℕ)
    rw [ha]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hku, hkn⟩ ↦ hkn.resolve_right fun h ↦ hnu (h ▸ hku),
      by rintro rfl; exact ⟨hk₀u, Or.inl rfl⟩⟩
  · have hnvz : n ∈ ((v ⊓ z : MeetSemilatticeA) : Set ℕ) := ⟨hnv, Set.mem_insert_of_mem k₀ rfl⟩
    rw [← heq, ha, Set.mem_singleton_iff] at hnvz
    exact hnk₀ hnvz

private lemma pair_zero_mem_carrierA {n : ℕ} (hn2 : n ≠ 2) : ({0, n} : Set ℕ) ∈ carrierA :=
  mem_carrierA_iff_rule.mpr <| Or.inl ⟨by simp, fun h2 ↦
    (Set.mem_insert_iff.mp h2).elim (by omega) fun h2n ↦
      False.elim (hn2 (Set.mem_singleton_iff.mp h2n).symm)⟩

/-- The element `elemA = {0}` is a meet-subfit element of `MeetSemilatticeA`. -/
theorem isMeetSubfitElem_elemA : Order.IsMeetSubfitElem elemA := by
  rw [Order.isMeetSubfitElem_iff]
  intro u v hu hv hvu
  rw [← SetLike.coe_subset_coe, Set.not_subset] at hvu
  obtain ⟨n, hnv, hnu⟩ := hvu
  by_cases hn2 : n = 2
  · subst hn2
    have h0v : 0 ∈ (v : Set ℕ) := hv (mem_elemA_iff.mpr rfl)
    have hv_cofin : (v : Set ℕ) ∈ cofinZeroOneTwo :=
      (mem_carrierA_iff_rule.mp v.coe_mem_carrierA).resolve_left fun ⟨_, hr⟩ ↦ (hr hnv).2 h0v
    have hu_fin : (u : Set ℕ).Finite :=
      ((mem_carrierA_iff_rule.mp u.coe_mem_carrierA).resolve_right fun hc ↦ hnu (hc.2 (by simp))).1
    obtain ⟨m, hm3, hmuv⟩ := (infinite_Ici_three.sdiff (hv_cofin.1.union hu_fin)).nonempty
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hmuv
    have hm_ge : 3 ≤ m := hm3
    exact exists_sep_singleton coe_elemA hu hv hmuv.1 hmuv.2 (pair_zero_mem_carrierA (by omega))
  · exact exists_sep_singleton coe_elemA hu hv hnv hnu (pair_zero_mem_carrierA hn2)

/-- The element `elemB = {1}` is a meet-subfit element of `MeetSemilatticeA`. -/
theorem isMeetSubfitElem_elemB : Order.IsMeetSubfitElem elemB := by
  rw [Order.isMeetSubfitElem_iff]
  intro u v hu hv hvu
  rw [← SetLike.coe_subset_coe, Set.not_subset] at hvu
  obtain ⟨n, hnv, hnu⟩ := hvu
  refine exists_sep_singleton coe_elemB hu hv hnv hnu
    (mem_carrierA_iff_rule.mpr <| Or.inl ⟨by simp, fun h2 ↦ ⟨Set.mem_insert 1 {n}, ?_⟩⟩)
  rcases Set.mem_insert_iff.mp h2 with h21 | h2n
  · omega
  · have hn2 : 2 = n := Set.mem_singleton_iff.mp h2n; subst hn2; simp

/-- `MeetSemilatticeA` is not meet-subfit: no element meets `elemB = {1}` in `⊥` without also
meeting `elemC = {1, 2}` in `⊥`. -/
theorem not_isMeetSubfit_meetSemilatticeA : ¬ Order.IsMeetSubfit MeetSemilatticeA := by
  intro hsub
  refine not_elemC_le_elemB <|
    Order.IsMeetSubfit.le_of_forall_inf_eq_bot (a := elemC) (b := elemB) fun z hz ↦ ?_
  have h1z : (1 : ℕ) ∉ z := fun h1 ↦ by
    have hmem : (1 : ℕ) ∈ elemB ⊓ z := ⟨mem_elemB_iff.mpr rfl, h1⟩
    rw [hz] at hmem
    exact MeetSemilatticeA.notMem_bot 1 hmem
  have h2z : (2 : ℕ) ∉ z := fun h2 ↦
    h1z (one_mem_of_two_mem_of_mem_carrierA z.coe_mem_carrierA h2)
  refine SetLike.ext fun n ↦ ?_
  simp only [MeetSemilatticeA.mem_inf_iff, mem_elemC_iff, MeetSemilatticeA.notMem_bot, iff_false]
  rintro ⟨rfl | rfl, hnz⟩ <;> [exact h1z hnz; exact h2z hnz]

/-- The bottom element `⊥` of `MeetSemilatticeA` is not a meet-subfit element. -/
theorem not_isMeetSubfitElem_bot : ¬ Order.IsMeetSubfitElem (⊥ : MeetSemilatticeA) := by
  rw [Order.isMeetSubfitElem_bot_iff]; exact not_isMeetSubfit_meetSemilatticeA

/-- Although `elemA` and `elemB` are both meet-subfit elements of `MeetSemilatticeA`, their meet
`elemA ⊓ elemB = ⊥` is not meet-subfit. -/
theorem not_isMeetSubfitElem_elemA_inf_elemB : ¬ Order.IsMeetSubfitElem (elemA ⊓ elemB) := by
  rw [elemA_inf_elemB]; exact not_isMeetSubfitElem_bot

/-! ### Distributive lattice structure on `Set.Ici elemA` -/

/-- The principal upset `{x : MeetSemilatticeA | elemA ≤ x}` is closed under set union in
`Set ℕ`. -/
theorem union_mem_carrierA_of_elemA_le {x y : MeetSemilatticeA}
    (hx : elemA ≤ x) (hy : elemA ≤ y) : (x : Set ℕ) ∪ (y : Set ℕ) ∈ carrierA := by
  have h0x : 0 ∈ (x : Set ℕ) := hx (mem_elemA_iff.mpr rfl)
  have h0y : 0 ∈ (y : Set ℕ) := hy (mem_elemA_iff.mpr rfl)
  rcases mem_carrierA_iff_rule.mp x.coe_mem_carrierA with ⟨hxfin, hxrule⟩ | hxcofin
  · rcases mem_carrierA_iff_rule.mp y.coe_mem_carrierA with ⟨hyfin, hyrule⟩ | hycofin
    · exact mem_carrierA_iff_rule.mpr (Or.inl ⟨hxfin.union hyfin,
        fun h2 ↦ h2.elim (fun h ↦ False.elim ((hxrule h).2 h0x))
          (fun h ↦ False.elim ((hyrule h).2 h0y))⟩)
    · exact Set.union_comm (x : Set ℕ) (y : Set ℕ) ▸
        mem_carrierA_iff_rule.mpr (Or.inr (union_mem_cofinZeroOneTwo_left hycofin))
  · exact mem_carrierA_iff_rule.mpr (Or.inr (union_mem_cofinZeroOneTwo_left hxcofin))

/-- Binary join operation on `Set.Ici elemA` induced by set union in `Set ℕ`. -/
@[expose] def supIciElemA (x y : Set.Ici elemA) : Set.Ici elemA :=
  ⟨⟨(x.1 : Set ℕ) ∪ (y.1 : Set ℕ), union_mem_carrierA_of_elemA_le x.2 y.2⟩,
    fun _ hn ↦ Or.inl (x.2 hn)⟩
/-- Unfolding equation for `Order.SubfitCounterexample.supIciElemA`. -/
theorem supIciElemA_def (x y : Set.Ici elemA) :
    supIciElemA x y =
      ⟨⟨(x.1 : Set ℕ) ∪ (y.1 : Set ℕ), union_mem_carrierA_of_elemA_le x.2 y.2⟩,
        fun _ hn ↦ Or.inl (x.2 hn)⟩ := rfl
@[simp, grind =] theorem coe_supIciElemA (x y : Set.Ici elemA) :
    (((supIciElemA x y : Set.Ici elemA) : MeetSemilatticeA) : Set ℕ) =
      (x.1 : Set ℕ) ∪ (y.1 : Set ℕ) := rfl

/-- Distributive lattice structure on the principal upset `Set.Ici elemA` whose binary join is
set union and whose underlying `SemilatticeInf` and `PartialOrder` coincide definitionally with
`Set.Ici elemA`. -/
@[expose, reducible] def distribLatticeIciElemA : DistribLattice (Set.Ici elemA) :=
  let lat : Lattice (Set.Ici elemA) :=
    { (inferInstance : SemilatticeInf (Set.Ici elemA)) with
      sup := supIciElemA
      le_sup_left := fun _ _ _ hn ↦ Or.inl hn
      le_sup_right := fun _ _ _ hn ↦ Or.inr hn
      sup_le := fun _ _ _ hxz hyz _ hn ↦ hn.elim (fun h ↦ hxz h) (fun h ↦ hyz h) }
  { lat with
    le_sup_inf := fun x y z ↦
      (le_sup_inf : ((x.1 : Set ℕ) ∪ (y.1 : Set ℕ)) ∩ ((x.1 : Set ℕ) ∪ (z.1 : Set ℕ)) ⊆
        (x.1 : Set ℕ) ∪ ((y.1 : Set ℕ) ∩ (z.1 : Set ℕ))) }

/-- The `SemilatticeInf` projection of `distribLatticeIciElemA` agrees definitionally with the
ambient `SemilatticeInf (Set.Ici elemA)`. -/
theorem distribLatticeIciElemA_toSemilatticeInf :
    distribLatticeIciElemA.toLattice.toSemilatticeInf =
      (inferInstance : SemilatticeInf (Set.Ici elemA)) := rfl

/-- The `PartialOrder` projection of `distribLatticeIciElemA` agrees definitionally with the
ambient `PartialOrder (Set.Ici elemA)`. -/
theorem distribLatticeIciElemA_toPartialOrder :
    distribLatticeIciElemA.toLattice.toSemilatticeInf.toPartialOrder =
      (inferInstance : PartialOrder (Set.Ici elemA)) := rfl

/-! ### Meet-distributivity of `Set.Ici elemB` and `MeetSemilatticeA` -/

private lemma union_mem_carrierA_of_not_conflict {U V : Set ℕ} (hU : U ∈ carrierA)
    (hV : V ∈ carrierA)
    (hno : ¬ (U.Finite ∧ V.Finite ∧ ((0 ∈ U ∧ 2 ∈ V) ∨ (2 ∈ U ∧ 0 ∈ V)))) :
    U ∪ V ∈ carrierA := by
  rcases mem_carrierA_iff_rule.mp hU with ⟨hUfin, hUrule⟩ | hUcofin
  · rcases mem_carrierA_iff_rule.mp hV with ⟨hVfin, hVrule⟩ | hVcofin
    · refine mem_carrierA_iff_rule.mpr (Or.inl ⟨hUfin.union hVfin, fun h2 ↦ ?_⟩)
      rcases h2 with h2U | h2V
      · exact ⟨Or.inl (hUrule h2U).1, fun h0 ↦ h0.elim (hUrule h2U).2
          fun h0V ↦ hno ⟨hUfin, hVfin, Or.inr ⟨h2U, h0V⟩⟩⟩
      · exact ⟨Or.inr (hVrule h2V).1, fun h0 ↦ h0.elim
          (fun h0U ↦ hno ⟨hUfin, hVfin, Or.inl ⟨h0U, h2V⟩⟩) (hVrule h2V).2⟩
    · exact Set.union_comm U V ▸
        mem_carrierA_iff_rule.mpr (Or.inr (union_mem_cofinZeroOneTwo_left hVcofin))
  · exact mem_carrierA_iff_rule.mpr (Or.inr (union_mem_cofinZeroOneTwo_left hUcofin))

private lemma exists_carrierA_interp_of_bad_left {X Y Z : Set ℕ}
    (hX : X ∈ carrierA) (hY : Y ∈ carrierA) (hZ : Z ∈ carrierA) (hXYZ : X ∩ Y ⊆ Z)
    (hXZ_not : X ∪ Z ∉ carrierA) :
    ∃ X' ∈ carrierA, ∃ Y' ∈ carrierA, X ⊆ X' ∧ Y ⊆ Y' ∧ X' ∩ Y' = Z := by
  have hbad : X.Finite ∧ Z.Finite ∧ ((0 ∈ X ∧ 2 ∈ Z) ∨ (2 ∈ X ∧ 0 ∈ Z)) := by
    by_contra hno
    exact hXZ_not (union_mem_carrierA_of_not_conflict hX hZ hno)
  obtain ⟨hXfin, hZfin, h02⟩ := hbad
  have hXrule : 2 ∈ X → 1 ∈ X ∧ 0 ∉ X :=
    (mem_carrierA_iff_rule.mp hX).resolve_right
      (fun hc ↦ not_finite_of_mem_cofinZeroOneTwo hc hXfin) |>.2
  have hZrule : 2 ∈ Z → 1 ∈ Z ∧ 0 ∉ Z :=
    (mem_carrierA_iff_rule.mp hZ).resolve_right
      (fun hc ↦ not_finite_of_mem_cofinZeroOneTwo hc hZfin) |>.2
  have hY_not_cofin : Y ∉ cofinZeroOneTwo := fun hyc ↦ by
    rcases h02 with ⟨h0X, h2Z⟩ | ⟨h2X, h0Z⟩
    · exact (hZrule h2Z).2 (hXYZ ⟨h0X, hyc.2 (by simp)⟩)
    · exact (hZrule (hXYZ ⟨h2X, hyc.2 (by simp)⟩)).2 h0Z
  have hYfin : Y.Finite := ((mem_carrierA_iff_rule.mp hY).resolve_right hY_not_cofin).1
  let X' : Set ℕ := {0, 1, 2} ∪ ({n : ℕ | 3 ≤ n} \ Y) ∪ X ∪ Z
  let Y' : Set ℕ := Y ∪ Z
  have hX'_mem : X' ∈ carrierA := by
    refine mem_carrierA_iff_rule.mpr (Or.inr ⟨hYfin.subset fun n hn ↦ ?_,
      fun _ hn ↦ Or.inl (Or.inl (Or.inl hn))⟩)
    change n ∉ X' at hn
    by_contra hnY
    exact hn (if hn3 : 3 ≤ n then Or.inl (Or.inl (Or.inr ⟨hn3, hnY⟩))
      else Or.inl (Or.inl (Or.inl (by simp; omega))))
  have hY'_mem : Y' ∈ carrierA := by
    refine mem_carrierA_iff_rule.mpr (Or.inl ⟨hYfin.union hZfin, fun h2YZ ↦ ?_⟩)
    rcases h02 with ⟨h0X, h2Z⟩ | ⟨h2X, h0Z⟩
    · have h0notZ : 0 ∉ Z := (hZrule h2Z).2
      exact ⟨Or.inr (hZrule h2Z).1,
        fun h0 ↦ h0.elim (fun h0Y ↦ h0notZ (hXYZ ⟨h0X, h0Y⟩)) h0notZ⟩
    · have h2notZ : 2 ∉ Z := fun h2Z ↦ (hZrule h2Z).2 h0Z
      exact False.elim (h2YZ.elim (fun h2Y ↦ h2notZ (hXYZ ⟨h2X, h2Y⟩)) h2notZ)
  have h012_sub : ({0, 1, 2} : Set ℕ) ∩ Y' ⊆ Z := by
    rintro k ⟨hk012, hkY | hkZ⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk012
      rcases h02 with ⟨h0X, h2Z⟩ | ⟨h2X, h0Z⟩
      · rcases hk012 with rfl | rfl | rfl <;>
          [exact hXYZ ⟨h0X, hkY⟩; exact (hZrule h2Z).1; exact h2Z]
      · rcases hk012 with rfl | rfl | rfl <;>
          [exact h0Z; exact hXYZ ⟨(hXrule h2X).1, hkY⟩; exact hXYZ ⟨h2X, hkY⟩]
    · exact hkZ
  refine ⟨X', hX'_mem, Y', hY'_mem, fun _ hn ↦ Or.inl (Or.inr hn), Set.subset_union_left,
    Set.Subset.antisymm ?_ (Set.subset_inter Set.subset_union_right Set.subset_union_right)⟩
  rintro n ⟨((hn012 | hn_diff) | hnX) | hnZ, hnYZ⟩
  · exact h012_sub ⟨hn012, hnYZ⟩
  · exact hnYZ.resolve_left hn_diff.2
  · exact hnYZ.elim (fun hnY ↦ hXYZ ⟨hnX, hnY⟩) id
  · exact hnZ

private lemma exists_mem_carrierA_subset_and_inter_eq {X Y Z : Set ℕ}
    (hX : X ∈ carrierA) (hY : Y ∈ carrierA) (hZ : Z ∈ carrierA) (hXYZ : X ∩ Y ⊆ Z) :
    ∃ X' ∈ carrierA, ∃ Y' ∈ carrierA, X ⊆ X' ∧ Y ⊆ Y' ∧ X' ∩ Y' = Z := by
  by_cases hXZ : X ∪ Z ∈ carrierA
  · by_cases hYZ : Y ∪ Z ∈ carrierA
    · refine ⟨X ∪ Z, hXZ, Y ∪ Z, hYZ, Set.subset_union_left, Set.subset_union_left, ?_⟩
      rw [← Set.inter_union_distrib_right, Set.union_eq_right.mpr hXYZ]
    · obtain ⟨Y', hY', X', hX', hYY', hXX', heq⟩ :=
        exists_carrierA_interp_of_bad_left hY hX hZ (Set.inter_comm Y X ▸ hXYZ) hYZ
      exact ⟨X', hX', Y', hY', hXX', hYY', Set.inter_comm X' Y' ▸ heq⟩
  · exact exists_carrierA_interp_of_bad_left hX hY hZ hXYZ hXZ

/-- The principal upset `Set.Ici elemB` in `MeetSemilatticeA` is a distributive
meet-semilattice. -/
instance instIsDistribInfIciElemB : Order.IsDistribInf (Set.Ici elemB) where
  exists_inf_eq_of_inf_le x y z h := by
    obtain ⟨X', hX', Y', hY', hXX', hYY', heq⟩ :=
      exists_mem_carrierA_subset_and_inter_eq x.1.property y.1.property z.1.property h
    refine ⟨⟨⟨X', hX'⟩, fun _ hn ↦ hXX' (x.2 hn)⟩, ⟨⟨Y', hY'⟩, fun _ hn ↦ hYY' (y.2 hn)⟩,
      hXX', hYY', Subtype.ext (MeetSemilatticeA.ext heq.symm)⟩

/-- `elemZeroOne = {0, 1}` and `elemC = {1, 2}` have no least upper bound in
`MeetSemilatticeA`, showing that `MeetSemilatticeA` is not a lattice. -/
theorem not_exists_isLUB_elemZeroOne_elemC :
    ¬ ∃ z : MeetSemilatticeA, IsLUB {elemZeroOne, elemC} z := by
  rintro ⟨z, hz⟩
  have h01z : elemZeroOne ≤ z := hz.1 (Set.mem_insert elemZeroOne {elemC})
  have hcz : elemC ≤ z := hz.1 (Set.mem_insert_of_mem elemZeroOne rfl)
  have h0z : 0 ∈ (z : Set ℕ) := h01z (mem_elemZeroOne_iff.mpr (Or.inl rfl))
  have h1z : 1 ∈ (z : Set ℕ) := h01z (mem_elemZeroOne_iff.mpr (Or.inr rfl))
  have h2z : 2 ∈ (z : Set ℕ) := hcz (mem_elemC_iff.mpr (Or.inr rfl))
  have hzcofin : (z : Set ℕ) ∈ cofinZeroOneTwo :=
    (mem_carrierA_iff_rule.mp z.coe_mem_carrierA).resolve_left fun ⟨_, hr⟩ ↦ (hr h2z).2 h0z
  obtain ⟨m, hm3, hmz⟩ := (infinite_Ici_three.sdiff hzcofin.1).nonempty
  simp only [Set.mem_compl_iff, not_not] at hmz
  have hm_ge : 3 ≤ m := hm3
  have hz'_mem : (z : Set ℕ) \ {m} ∈ carrierA := by
    refine mem_carrierA_iff_rule.mpr (Or.inr ⟨?_, fun k hk ↦ ?_⟩)
    · have hcompl : ((z : Set ℕ) \ {m})ᶜ = (z : Set ℕ)ᶜ ∪ {m} := by
        ext k; simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
        tauto
      exact hcompl ▸ hzcofin.1.union (Set.finite_singleton m)
    · rcases hk with rfl | rfl | rfl <;>
        exact ⟨by first | exact h0z | exact h1z | exact h2z, by simp; omega⟩
  let z' : MeetSemilatticeA := ⟨(z : Set ℕ) \ {m}, hz'_mem⟩
  have hub : z' ∈ upperBounds {elemZeroOne, elemC} := by
    rintro w (rfl | rfl) k hk
    · rcases mem_elemZeroOne_iff.mp hk with rfl | rfl <;>
        exact ⟨by first | exact h0z | exact h1z, by simp; omega⟩
    · rcases mem_elemC_iff.mp hk with rfl | rfl <;>
        exact ⟨by first | exact h1z | exact h2z, by simp; omega⟩
  exact (hz.2 hub hmz).2 rfl

/-- The elements `⟨elemZeroOne, elemB_le_elemZeroOne⟩` and `⟨elemC, elemB_le_elemC⟩` in
`Set.Ici elemB` admit no least upper bound in `Set.Ici elemB`. -/
theorem not_exists_isLUB_Ici_elemB :
    ¬ ∃ z : Set.Ici elemB,
        IsLUB ({⟨elemZeroOne, elemB_le_elemZeroOne⟩, ⟨elemC, elemB_le_elemC⟩} :
          Set (Set.Ici elemB)) z := by
  rintro ⟨z, hz⟩
  refine not_exists_isLUB_elemZeroOne_elemC ⟨z.1, ?_, fun w hw ↦ ?_⟩
  · rintro u (rfl | rfl)
    · exact hz.1 (Set.mem_insert _ _)
    · exact hz.1 (Set.mem_insert_of_mem _ rfl)
  · have hbw : elemB ≤ w := elemB_le_elemC.trans (hw (Set.mem_insert_of_mem _ rfl))
    have hw_ub : (⟨w, hbw⟩ : Set.Ici elemB) ∈
        upperBounds {⟨elemZeroOne, elemB_le_elemZeroOne⟩, ⟨elemC, elemB_le_elemC⟩} := by
      rintro ⟨u, _⟩ (h1 | h2)
      · cases h1; exact hw (Set.mem_insert _ _)
      · cases Set.mem_singleton_iff.mp h2; exact hw (Set.mem_insert_of_mem _ rfl)
    exact hz.2 hw_ub

/-- `MeetSemilatticeA` is a distributive meet-semilattice (`Order.IsDistribInf`). -/
instance instIsDistribInfMeetSemilatticeA : Order.IsDistribInf MeetSemilatticeA where
  exists_inf_eq_of_inf_le x y z h := by
    obtain ⟨X', hX', Y', hY', hXX', hYY', heq⟩ :=
      exists_mem_carrierA_subset_and_inter_eq x.property y.property z.property h
    exact ⟨⟨X', hX'⟩, ⟨Y', hY'⟩, hXX', hYY', MeetSemilatticeA.ext heq.symm⟩

/-! ### Main negative solution theorems -/

/-- In the bounded distributive meet-semilattice `MeetSemilatticeA`, the set of meet-subfit
elements is not codirected (`¬ DirectedOn (· ≥ ·)`). -/
theorem not_directedOn_ge_setOf_isMeetSubfitElem :
    ¬ DirectedOn (· ≥ ·) {x : MeetSemilatticeA | Order.IsMeetSubfitElem x} := by
  intro hdir
  obtain ⟨z, hz, hza, hzb⟩ :=
    hdir elemA isMeetSubfitElem_elemA elemB isMeetSubfitElem_elemB
  have hzbot : z = ⊥ := le_bot_iff.mp (elemA_inf_elemB ▸ le_inf hza hzb)
  exact not_isMeetSubfitElem_bot (hzbot ▸ hz)

/-- In the bounded distributive meet-semilattice `MeetSemilatticeA`, the set of meet-subfit
elements does not form an order filter (`¬ Order.IsPFilter`). -/
theorem not_isPFilter_setOf_isMeetSubfitElem :
    ¬ Order.IsPFilter {x : MeetSemilatticeA | Order.IsMeetSubfitElem x} := fun h ↦ by
  obtain ⟨z, hz, haz, hbz⟩ := h.Directed (OrderDual.toDual elemA) isMeetSubfitElem_elemA
    (OrderDual.toDual elemB) isMeetSubfitElem_elemB
  exact not_directedOn_ge_setOf_isMeetSubfitElem fun _ _ _ _ ↦
    False.elim (not_isMeetSubfitElem_bot
      ((le_bot_iff.mp (elemA_inf_elemB ▸ le_inf haz hbz)) ▸ hz))

/-- Order-dual bounded distributive join-semilattice `MeetSemilatticeAᵒᵈ`, whose join-subfit
elements fail to form an order ideal. -/
abbrev JoinSemilatticeDual : Type := MeetSemilatticeAᵒᵈ
/-- Unfolding equation for `Order.SubfitCounterexample.JoinSemilatticeDual`. -/
theorem joinSemilatticeDual_def : JoinSemilatticeDual = MeetSemilatticeAᵒᵈ := rfl

/-- First join-subfit element `OrderDual.toDual elemA` of `JoinSemilatticeDual`. -/
@[expose] def dualElemA : JoinSemilatticeDual := OrderDual.toDual elemA
/-- Unfolding equation for `Order.SubfitCounterexample.dualElemA`. -/
theorem dualElemA_def : dualElemA = OrderDual.toDual elemA := rfl

/-- Second join-subfit element `OrderDual.toDual elemB` of `JoinSemilatticeDual`. -/
@[expose] def dualElemB : JoinSemilatticeDual := OrderDual.toDual elemB
/-- Unfolding equation for `Order.SubfitCounterexample.dualElemB`. -/
theorem dualElemB_def : dualElemB = OrderDual.toDual elemB := rfl

@[simp, grind =] theorem dualElemA_sup_dualElemB :
    dualElemA ⊔ dualElemB = (⊤ : JoinSemilatticeDual) :=
  congr_arg OrderDual.toDual elemA_inf_elemB

/-- `dualElemA` is a join-subfit element of `JoinSemilatticeDual`. -/
theorem isJoinSubfitElem_dualElemA : Order.IsJoinSubfitElem dualElemA :=
  Order.isJoinSubfitElem_toDual_iff.mpr isMeetSubfitElem_elemA

/-- `dualElemB` is a join-subfit element of `JoinSemilatticeDual`. -/
theorem isJoinSubfitElem_dualElemB : Order.IsJoinSubfitElem dualElemB :=
  Order.isJoinSubfitElem_toDual_iff.mpr isMeetSubfitElem_elemB

/-- `JoinSemilatticeDual` is not join-subfit. -/
theorem not_isJoinSubfit_joinSemilatticeDual : ¬ Order.IsJoinSubfit JoinSemilatticeDual := by
  rw [Order.isJoinSubfit_orderDual_iff]; exact not_isMeetSubfit_meetSemilatticeA

/-- The top element `⊤` of `JoinSemilatticeDual` is not a join-subfit element. -/
theorem not_isJoinSubfitElem_top_joinSemilatticeDual :
    ¬ Order.IsJoinSubfitElem (⊤ : JoinSemilatticeDual) := by
  rw [Order.isJoinSubfitElem_top_iff]; exact not_isJoinSubfit_joinSemilatticeDual

/-- Although `dualElemA` and `dualElemB` are join-subfit elements of `JoinSemilatticeDual`, their
join `dualElemA ⊔ dualElemB = ⊤` is not join-subfit. -/
theorem not_isJoinSubfitElem_dualElemA_sup_dualElemB :
    ¬ Order.IsJoinSubfitElem (dualElemA ⊔ dualElemB) := by
  rw [dualElemA_sup_dualElemB]; exact not_isJoinSubfitElem_top_joinSemilatticeDual

/-- In the bounded distributive join-semilattice `JoinSemilatticeDual`, the set of join-subfit
elements does not form an order ideal (`¬ Order.IsIdeal`). -/
theorem not_isIdeal_setOf_isJoinSubfitElem_joinSemilatticeDual :
    ¬ Order.IsIdeal {x : JoinSemilatticeDual | Order.IsJoinSubfitElem x} := by
  intro hI
  obtain ⟨z, hz, haz, hbz⟩ :=
    hI.Directed dualElemA isJoinSubfitElem_dualElemA dualElemB isJoinSubfitElem_dualElemB
  have hztop : z = (⊤ : JoinSemilatticeDual) :=
    top_unique (dualElemA_sup_dualElemB ▸ sup_le haz hbz)
  exact not_isJoinSubfitElem_top_joinSemilatticeDual (hztop ▸ hz)

/-- The distributive lattice envelope `Order.DistribEnvelope JoinSemilatticeDual` is also not
join-subfit. -/
theorem not_isJoinSubfit_distribEnvelope_joinSemilatticeDual :
    ¬ Order.IsJoinSubfit (Order.DistribEnvelope JoinSemilatticeDual) := by
  rw [Order.isJoinSubfit_distribEnvelope_iff]; exact not_isJoinSubfit_joinSemilatticeDual

end SubfitCounterexample

/-- Negative solution to Madden's question for distributive join-semilattices: there exists a
bounded distributive join-semilattice `A` whose join-subfit elements do not form an order ideal. -/
theorem exists_bounded_isDistribSup_not_isIdeal_isJoinSubfitElem :
    ∃ (A : Type) (_ : SemilatticeSup A) (_ : BoundedOrder A),
      Order.IsDistribSup A ∧ ¬ Order.IsIdeal {a : A | Order.IsJoinSubfitElem a} :=
  ⟨SubfitCounterexample.JoinSemilatticeDual, inferInstance, inferInstance, inferInstance,
    SubfitCounterexample.not_isIdeal_setOf_isJoinSubfitElem_joinSemilatticeDual⟩

/-- Order-dual negative solution for distributive meet-semilattices: there exists a bounded
distributive meet-semilattice `A` whose meet-subfit elements do not form an order filter. -/
theorem exists_bounded_isDistribInf_not_isPFilter_isMeetSubfitElem :
    ∃ (A : Type) (_ : SemilatticeInf A) (_ : BoundedOrder A),
      Order.IsDistribInf A ∧ ¬ Order.IsPFilter {a : A | Order.IsMeetSubfitElem a} :=
  ⟨SubfitCounterexample.MeetSemilatticeA, inferInstance, inferInstance, inferInstance,
    SubfitCounterexample.not_isPFilter_setOf_isMeetSubfitElem⟩

end Order

end Papers.arxiv_2404_06071

