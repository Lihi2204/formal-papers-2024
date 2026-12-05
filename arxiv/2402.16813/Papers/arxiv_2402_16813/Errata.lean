module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Can Dalkiran and Murad Özkoç, "On
   e*-topological Rings", arXiv:2402.16813 (2024-02-26), https://arxiv.org/abs/2402.16813.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.TransferInstance
public import Papers.arxiv_2402_16813.AdditiveResults
public import Papers.arxiv_2402_16813.Examples
public import Papers.arxiv_2402_16813.MultiplicativeResults

import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Errata Counterexamples and Sharp Repairs for On e*-Topological Rings

This module formalizes counterexamples on genuine carriers and sharp repaired theorems for three
statement discrepancies in Can Dalkiran and Murad Özkoç, *On $e^*$-topological Rings*
(`arXiv:2402.16813`, 2024-02-26):

1. **Corollary 3.9 (`main.tex:293–299`)**:
   - The unamended assertions state $\mathrm{int}(\overline{\mathrm{int}(-A)}) \subseteq -A$ and
     $\mathrm{int}(\overline{\mathrm{int}(x + A)}) \subseteq x + A$ for closed subsets $A$ of an
     $e^*$-topological ring. Because $e^*$-closedness characterizes
     $\mathrm{int}(\overline{\delta\text{-}\mathrm{int}(F)}) \subseteq F$ rather than
     $\mathrm{int}(\overline{\mathrm{int}(F)}) \subseteq F$, these inclusions fail when
     $\delta\text{-}\mathrm{int}$ is replaced by $\mathrm{int}$.
   - `Papers.arxiv_2402_16813.not_cor39_part_b_twoMulZModFour` refutes part (b) on
     `Papers.arxiv_2402_16813.TwoMulZModFour` with $A = \{1, 2, 3\}$ and $x = 1$.
   - `Papers.arxiv_2402_16813.ShiftedTwoMulZModFour` (on
     `Papers.arxiv_2402_16813.shiftedFin4ChainTopology`,
     with open sets $\emptyset, \{1\}, \{1, 2\}, \mathrm{univ}$) is a four-element non-unital
     commutative $e^*$-topological ring on which
     `Papers.arxiv_2402_16813.not_cor39_part_a_shiftedTwoMulZModFour` refutes part (a) with
     $A = \{0, 2, 3\}$.
   - Sharp repairs replace the inner $\mathrm{int}$ by $\delta\text{-}\mathrm{int}$:
     `Papers.arxiv_2402_16813.IsEStarTopologicalRing.interior_closure_deltaInterior_neg_subset` and
     `IsEStarTopologicalRing.interior_closure_deltaInterior_singleton_add_subset_of_isClosed`.
2. **Theorem 4.5(b) (`main.tex:408`, proof `443`)**:
   - The unamended statement asserts $\mathrm{int}(rA) \subseteq r \cdot e^*\text{-}\mathrm{int}(A)$
     for every $r \in R$, whereas the proof infers $V \subseteq A$ from $rV \subseteq rA$, which
     requires left-cancellation by $r$.
   - `Papers.arxiv_2402_16813.DiscreteReal` (`WithTopology ℝ ⊥`) yields the commutative unital
     topological ring $\mathbb{R} \times \mathrm{DiscreteReal}$, on which
     `Papers.arxiv_2402_16813.not_thm45_part_b_prod_real_discrete` refutes the unamended inclusion
     for $r = (1, 0)$ and $A = \{(x, y) \mid x = y\}$.
   - Sharp repairs supply injectivity of left multiplication by $r$
     (`interior_singleton_mul_subset_singleton_mul_eStarInterior_of_injective`)
     or the stronger unital hypothesis `IsUnit r`
     (`interior_singleton_mul_subset_singleton_mul_eStarInterior_of_isUnit`).
3. **Theorem 4.5(c) (`main.tex:410`, proof `448`)**:
   - The statement writes $r \cdot \mathrm{int}(A) \subseteq e^*\text{-}\mathrm{int}(A)$ for units
     $r \in R^*$, omitting the factor $r$ on the right-hand side (the proof establishes
     $e^*\text{-}\mathrm{int}(rA)$).
   - `Papers.arxiv_2402_16813.not_thm45_part_c_real` refutes the statement as written on Euclidean
     $\mathbb{R}$ with $r = 2$ and $A = (0, 1)$.
   - `singleton_mul_interior_subset_eStarInterior_singleton_mul_of_isUnit` (in
     `Papers.arxiv_2402_16813.IsEStarTopologicalRing`) formalizes the intended inclusion
     $\{r\} \cdot \mathrm{int}(A) \subseteq e^*\text{-}\mathrm{int}(\{r\} \cdot A)$.

## Main declarations

- `Papers.arxiv_2402_16813.not_cor39_part_b_twoMulZModFour`: counterexample to unamended Corollary
  3.9(b) on `TwoMulZModFour`.
- `Papers.arxiv_2402_16813.shiftedFin4ChainTopology`,
  `Papers.arxiv_2402_16813.ShiftedTwoMulZModFour`: shifted four-point chain $e^*$-topological ring.
- `Papers.arxiv_2402_16813.not_cor39_part_a_shiftedTwoMulZModFour`: counterexample to unamended
  Corollary 3.9(a) on `ShiftedTwoMulZModFour`.
- `Papers.arxiv_2402_16813.IsEStarTopologicalRing.interior_closure_deltaInterior_neg_subset`,
  `IsEStarTopologicalRing.interior_closure_deltaInterior_singleton_add_subset_of_isClosed`:
  sharp repaired Corollary 3.9(a)–(b).
- `Papers.arxiv_2402_16813.DiscreteReal`: $\mathbb{R}$ equipped with the discrete topology and its
  commutative topological ring structure.
- `Papers.arxiv_2402_16813.not_thm45_part_b_prod_real_discrete`: counterexample to unamended
  Theorem 4.5(b) on `ℝ × DiscreteReal`.
- `IsEStarTopologicalRing.interior_singleton_mul_subset_singleton_mul_eStarInterior_of_injective`,
  `IsEStarTopologicalRing.interior_singleton_mul_subset_singleton_mul_eStarInterior_of_isUnit`:
  sharp repaired Theorem 4.5(b).
- `Papers.arxiv_2402_16813.not_thm45_part_c_real`: counterexample to unamended Theorem 4.5(c) on
  Euclidean $\mathbb{R}$.
- `IsEStarTopologicalRing.singleton_mul_interior_subset_eStarInterior_singleton_mul_of_isUnit`:
  sharp repaired Theorem 4.5(c).

## Source correspondence

- Source file: `main.tex` (`arXiv:2402.16813`, 2024-02-26).
- Section 3 (Corollary 3.9, L293–299):
  `Papers.arxiv_2402_16813.not_cor39_part_b_twoMulZModFour`,
  `Papers.arxiv_2402_16813.not_cor39_part_a_shiftedTwoMulZModFour`,
  `Papers.arxiv_2402_16813.IsEStarTopologicalRing.interior_closure_deltaInterior_neg_subset`,
  `IsEStarTopologicalRing.interior_closure_deltaInterior_singleton_add_subset_of_isClosed`.
- Section 4 (Theorem 4.5, part (b), L408 & L442–444):
  `Papers.arxiv_2402_16813.not_thm45_part_b_prod_real_discrete`,
  `IsEStarTopologicalRing.interior_singleton_mul_subset_singleton_mul_eStarInterior_of_injective`,
  `IsEStarTopologicalRing.interior_singleton_mul_subset_singleton_mul_eStarInterior_of_isUnit`.
- Section 4 (Theorem 4.5, part (c), L410 & L446–449):
  `Papers.arxiv_2402_16813.not_thm45_part_c_real`,
  `IsEStarTopologicalRing.singleton_mul_interior_subset_eStarInterior_singleton_mul_of_isUnit`.
-/

@[expose] public section

namespace Papers.arxiv_2402_16813

open Set TopologicalSpace
open scoped Pointwise

section Corollary39Counterexamples

private lemma twoMulZModFour_ne_zero_one : (0 : TwoMulZModFour) ≠ 1 := by
  intro h; exact absurd (congrArg TwoMulZModFour.toFin h) (by decide)

private lemma twoMulZModFour_ne_zero_two : (0 : TwoMulZModFour) ≠ 2 := by
  intro h; exact absurd (congrArg TwoMulZModFour.toFin h) (by decide)

private lemma twoMulZModFour_ne_zero_three : (0 : TwoMulZModFour) ≠ 3 := by
  intro h; exact absurd (congrArg TwoMulZModFour.toFin h) (by decide)

private lemma twoMulZModFour_ne_one_two : (1 : TwoMulZModFour) ≠ 2 := by
  intro h; exact absurd (congrArg TwoMulZModFour.toFin h) (by decide)

private lemma twoMulZModFour_ne_one_three : (1 : TwoMulZModFour) ≠ 3 := by
  intro h; exact absurd (congrArg TwoMulZModFour.toFin h) (by decide)

private lemma closure_singleton_zero_twoMulZModFour :
    closure ({0} : Set TwoMulZModFour) = Set.univ := by
  rcases isClosed_twoMulZModFour_iff.mp (isClosed_closure :
      IsClosed (closure ({0} : Set TwoMulZModFour))) with h | h | h | h
  · exact False.elim (by
      have h0 : (0 : TwoMulZModFour) ∈ closure ({0} : Set TwoMulZModFour) := subset_closure rfl
      rw [h] at h0
      exact h0)
  · have h0 : (0 : TwoMulZModFour) ∈ ({2, 3} : Set TwoMulZModFour) := h ▸ subset_closure rfl
    rcases h0 with h02 | h03
    · exact False.elim (twoMulZModFour_ne_zero_two h02)
    · exact False.elim (twoMulZModFour_ne_zero_three h03)
  · have h0 : (0 : TwoMulZModFour) ∈ ({1, 2, 3} : Set TwoMulZModFour) := h ▸ subset_closure rfl
    rcases h0 with h01 | h02 | h03
    · exact False.elim (twoMulZModFour_ne_zero_one h01)
    · exact False.elim (twoMulZModFour_ne_zero_two h02)
    · exact False.elim (twoMulZModFour_ne_zero_three h03)
  · exact h

/-- In `TwoMulZModFour`, `A = {1, 2, 3}` is closed while `{1} + A = {0, 2, 3}` has interior
containing `{0}`, whose closure is `Set.univ`, so
`interior (closure (interior ({1} + A))) = Set.univ ⊈ {1} + A`. -/
theorem not_cor39_part_b_twoMulZModFour :
    IsClosed ({1, 2, 3} : Set TwoMulZModFour) ∧
      ¬ interior (closure (interior ({(1 : TwoMulZModFour)} +
          ({1, 2, 3} : Set TwoMulZModFour)))) ⊆
        {(1 : TwoMulZModFour)} + ({1, 2, 3} : Set TwoMulZModFour) := by
  refine ⟨isClosed_twoMulZModFour_iff.mpr (Or.inr (Or.inr (Or.inl rfl))), fun hsub ↦ ?_⟩
  have hsum :
      ({(1 : TwoMulZModFour)} + ({1, 2, 3} : Set TwoMulZModFour) : Set TwoMulZModFour) =
        {0, 2, 3} := by
    ext y
    rw [Set.singleton_add]
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, rfl | rfl | rfl, rfl⟩
      · exact Or.inr (Or.inl (TwoMulZModFour.ext (by decide)))
      · exact Or.inr (Or.inr (TwoMulZModFour.ext (by decide)))
      · exact Or.inl (TwoMulZModFour.ext (by decide))
    · rintro (rfl | rfl | rfl)
      · exact ⟨3, Or.inr (Or.inr rfl), TwoMulZModFour.ext (by decide)⟩
      · exact ⟨1, Or.inl rfl, TwoMulZModFour.ext (by decide)⟩
      · exact ⟨2, Or.inr (Or.inl rfl), TwoMulZModFour.ext (by decide)⟩
  have h0_open : IsOpen ({0} : Set TwoMulZModFour) :=
    isOpen_twoMulZModFour_iff.mpr (Or.inr (Or.inl rfl))
  have h0_int : ({0} : Set TwoMulZModFour) ⊆ interior ({0, 2, 3} : Set TwoMulZModFour) :=
    interior_maximal (Set.singleton_subset_iff.mpr (Or.inl rfl)) h0_open
  have hcl : closure (interior ({0, 2, 3} : Set TwoMulZModFour)) = Set.univ := by
    refine Subset.antisymm (subset_univ _) ?_
    rw [← closure_singleton_zero_twoMulZModFour]
    exact closure_mono h0_int
  rw [hsum, hcl, interior_univ] at hsub
  rcases hsub (Set.mem_univ (1 : TwoMulZModFour)) with h10 | h12 | h13
  · exact twoMulZModFour_ne_zero_one h10.symm
  · exact twoMulZModFour_ne_one_two h12
  · exact twoMulZModFour_ne_one_three h13

private lemma shiftedFin4Chain_mem_iff {U : Set (Fin 4)} :
    (U = ∅ ∨ U = {1} ∨ U = {1, 2} ∨ U = Set.univ) ↔
      ((2 : Fin 4) ∈ U → (1 : Fin 4) ∈ U) ∧
      ((3 : Fin 4) ∈ U → (2 : Fin 4) ∈ U ∧ (0 : Fin 4) ∈ U) ∧
      ((0 : Fin 4) ∈ U → (3 : Fin 4) ∈ U) := by
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨False.elim, False.elim, False.elim⟩
    · simp
    · simp
    · simp
  · rintro ⟨h21, h320, h03⟩
    by_cases h3 : (3 : Fin 4) ∈ U
    · have h2 : (2 : Fin 4) ∈ U := (h320 h3).1
      have h0 : (0 : Fin 4) ∈ U := (h320 h3).2
      have h1 : (1 : Fin 4) ∈ U := h21 h2
      refine Or.inr (Or.inr (Or.inr ?_))
      ext x
      fin_cases x <;> simp [h0, h1, h2, h3]
    · have h0 : (0 : Fin 4) ∉ U := fun h ↦ h3 (h03 h)
      by_cases h2 : (2 : Fin 4) ∈ U
      · have h1 : (1 : Fin 4) ∈ U := h21 h2
        refine Or.inr (Or.inr (Or.inl ?_))
        ext x
        fin_cases x <;> simp [h0, h1, h2, h3]
      · by_cases h1 : (1 : Fin 4) ∈ U
        · refine Or.inr (Or.inl ?_)
          ext x
          fin_cases x <;> simp [h0, h1, h2, h3]
        · refine Or.inl ?_
          ext x
          fin_cases x <;> simp [h0, h1, h2, h3]

/-- The shifted four-point chain topology on `Fin 4` whose open subsets are
`∅`, `{1}`, `{1, 2}`, and `Set.univ`. -/
@[instance_reducible]
def shiftedFin4ChainTopology : TopologicalSpace (Fin 4) where
  IsOpen U := U = ∅ ∨ U = {1} ∨ U = {1, 2} ∨ U = Set.univ
  isOpen_univ := Or.inr (Or.inr (Or.inr rfl))
  isOpen_inter U V hU hV := by
    rw [shiftedFin4Chain_mem_iff] at hU hV ⊢
    exact ⟨fun h ↦ ⟨hU.1 h.1, hV.1 h.2⟩,
      fun h ↦ ⟨⟨(hU.2.1 h.1).1, (hV.2.1 h.2).1⟩, ⟨(hU.2.1 h.1).2, (hV.2.1 h.2).2⟩⟩,
      fun h ↦ ⟨hU.2.2 h.1, hV.2.2 h.2⟩⟩
  isOpen_sUnion S hS := by
    rw [shiftedFin4Chain_mem_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨U, hUS, h2U⟩
      exact ⟨U, hUS, (shiftedFin4Chain_mem_iff.mp (hS U hUS)).1 h2U⟩
    · rintro ⟨U, hUS, h3U⟩
      have h := (shiftedFin4Chain_mem_iff.mp (hS U hUS)).2.1 h3U
      exact ⟨⟨U, hUS, h.1⟩, ⟨U, hUS, h.2⟩⟩
    · rintro ⟨U, hUS, h0U⟩
      exact ⟨U, hUS, (shiftedFin4Chain_mem_iff.mp (hS U hUS)).2.2 h0U⟩

/-- Explicit equational unfolding of `IsOpen` for
`Papers.arxiv_2402_16813.shiftedFin4ChainTopology`. -/
lemma shiftedFin4ChainTopology_def (U : Set (Fin 4)) :
    shiftedFin4ChainTopology.IsOpen U = (U = ∅ ∨ U = {1} ∨ U = {1, 2} ∨ U = Set.univ) :=
  rfl

/-- A subset $U \subseteq \mathrm{Fin}\,4$ is open in `shiftedFin4ChainTopology` if and only if
$U \in \{\emptyset, \{1\}, \{1, 2\}, \mathrm{univ}\}$. -/
@[grind =]
lemma isOpen_shiftedFin4ChainTopology_iff {U : Set (Fin 4)} :
    @IsOpen (Fin 4) shiftedFin4ChainTopology U ↔
      U = ∅ ∨ U = {1} ∨ U = {1, 2} ∨ U = Set.univ :=
  Iff.rfl

/-- The four-element non-unital commutative ring $\{0, 1, 2, 3\} \cong \mathbb{Z}/4\mathbb{Z}$
with addition modulo $4$, multiplication $(x, y) \mapsto 2xy \pmod 4$, and the shifted chain
topology $\{\emptyset, \{1\}, \{1, 2\}, \{0, 1, 2, 3\}\}$. -/
def ShiftedTwoMulZModFour : Type := WithTopology (Fin 4) shiftedFin4ChainTopology

namespace ShiftedTwoMulZModFour

/-- Underlying element of `Fin 4` of an element of `ShiftedTwoMulZModFour`. -/
def toFin (x : ShiftedTwoMulZModFour) : Fin 4 := WithTopology.ofTopology x

/-- Constructor from `Fin 4` into `ShiftedTwoMulZModFour`. -/
def ofFin (x : Fin 4) : ShiftedTwoMulZModFour :=
  WithTopology.toTopology shiftedFin4ChainTopology x

/-- Definitional unfolding of `ShiftedTwoMulZModFour.toFin`. -/
lemma toFin_def (x : ShiftedTwoMulZModFour) : toFin x = WithTopology.ofTopology x := rfl

/-- Definitional unfolding of `ShiftedTwoMulZModFour.ofFin`. -/
lemma ofFin_def (x : Fin 4) :
    ofFin x = WithTopology.toTopology shiftedFin4ChainTopology x := rfl

/-- Left inverse cancellation for `toFin ∘ ofFin`. -/
@[simp, grind =]
lemma toFin_ofFin (x : Fin 4) : toFin (ofFin x) = x := rfl

/-- Right inverse cancellation for `ofFin ∘ toFin`. -/
@[simp, grind =]
lemma ofFin_toFin (x : ShiftedTwoMulZModFour) : ofFin (toFin x) = x := rfl

/-- Injectivity of `ShiftedTwoMulZModFour.toFin`. -/
lemma toFin_injective : Function.Injective toFin :=
  WithTopology.ofTopology_injective shiftedFin4ChainTopology

/-- Surjectivity of `ShiftedTwoMulZModFour.toFin`. -/
lemma toFin_surjective : Function.Surjective toFin :=
  WithTopology.ofTopology_surjective shiftedFin4ChainTopology

/-- Injectivity of `ShiftedTwoMulZModFour.ofFin`. -/
lemma ofFin_injective : Function.Injective ofFin :=
  WithTopology.toTopology_injective shiftedFin4ChainTopology

/-- Surjectivity of `ShiftedTwoMulZModFour.ofFin`. -/
lemma ofFin_surjective : Function.Surjective ofFin :=
  WithTopology.toTopology_surjective shiftedFin4ChainTopology

/-- Extensionality of elements in `ShiftedTwoMulZModFour` via `toFin`. -/
@[ext]
lemma ext {x y : ShiftedTwoMulZModFour} (h : toFin x = toFin y) : x = y :=
  toFin_injective h

/-- Equivalence between `ShiftedTwoMulZModFour` and `Fin 4`. -/
def equivFin : ShiftedTwoMulZModFour ≃ Fin 4 where
  toFun := toFin
  invFun := ofFin
  left_inv := ofFin_toFin
  right_inv := toFin_ofFin

/-- Forward application of `ShiftedTwoMulZModFour.equivFin`. -/
@[simp]
lemma equivFin_apply (x : ShiftedTwoMulZModFour) : equivFin x = toFin x := rfl

/-- Inverse application of `ShiftedTwoMulZModFour.equivFin`. -/
@[simp]
lemma equivFin_symm_apply (x : Fin 4) : equivFin.symm x = ofFin x := rfl

/-- Equivalence between `ShiftedTwoMulZModFour` and `TwoMulZModFour`. -/
def equivTwoMulZModFour : ShiftedTwoMulZModFour ≃ TwoMulZModFour where
  toFun x := TwoMulZModFour.ofFin (toFin x)
  invFun y := ofFin (TwoMulZModFour.toFin y)
  left_inv x := by simp
  right_inv y := by simp

/-- Forward application of `ShiftedTwoMulZModFour.equivTwoMulZModFour`. -/
@[simp]
lemma equivTwoMulZModFour_apply (x : ShiftedTwoMulZModFour) :
    equivTwoMulZModFour x = TwoMulZModFour.ofFin (toFin x) := rfl

/-- Inverse application of `ShiftedTwoMulZModFour.equivTwoMulZModFour`. -/
@[simp]
lemma equivTwoMulZModFour_symm_apply (y : TwoMulZModFour) :
    equivTwoMulZModFour.symm y = ofFin (TwoMulZModFour.toFin y) := rfl

/-- Shifted chain topology on `ShiftedTwoMulZModFour` transferred from
`shiftedFin4ChainTopology`. -/
instance instTopologicalSpace : TopologicalSpace ShiftedTwoMulZModFour :=
  inferInstanceAs (TopologicalSpace (WithTopology (Fin 4) shiftedFin4ChainTopology))

/-- Fintype instance on `ShiftedTwoMulZModFour`. -/
instance instFintype : Fintype ShiftedTwoMulZModFour :=
  inferInstanceAs (Fintype (WithTopology (Fin 4) shiftedFin4ChainTopology))

/-- Decidable equality on `ShiftedTwoMulZModFour`. -/
instance instDecidableEq : DecidableEq ShiftedTwoMulZModFour :=
  inferInstanceAs (DecidableEq (WithTopology (Fin 4) shiftedFin4ChainTopology))

/-- Natural-number literal `1` on `ShiftedTwoMulZModFour`. -/
instance instOfNatOne : OfNat ShiftedTwoMulZModFour 1 := ⟨ofFin 1⟩

/-- Natural-number literal `2` on `ShiftedTwoMulZModFour`. -/
instance instOfNatTwo : OfNat ShiftedTwoMulZModFour 2 := ⟨ofFin 2⟩

/-- Natural-number literal `3` on `ShiftedTwoMulZModFour`. -/
instance instOfNatThree : OfNat ShiftedTwoMulZModFour 3 := ⟨ofFin 3⟩

/-- Non-unital commutative ring structure on `ShiftedTwoMulZModFour` transferred from
`TwoMulZModFour`. -/
instance instNonUnitalCommRing : NonUnitalCommRing ShiftedTwoMulZModFour :=
  equivTwoMulZModFour.nonUnitalCommRing

/-- Preservation of `0` under `ShiftedTwoMulZModFour.toFin`. -/
@[simp, grind =]
lemma toFin_zero : toFin (0 : ShiftedTwoMulZModFour) = 0 := by
  have h : (0 : ShiftedTwoMulZModFour) = equivTwoMulZModFour.symm 0 := rfl
  rw [h, equivTwoMulZModFour_symm_apply, toFin_ofFin, TwoMulZModFour.toFin_zero]

/-- Preservation of `1` under `ShiftedTwoMulZModFour.toFin`. -/
@[simp, grind =]
lemma toFin_one : toFin (1 : ShiftedTwoMulZModFour) = 1 := rfl

/-- Preservation of `2` under `ShiftedTwoMulZModFour.toFin`. -/
@[simp, grind =]
lemma toFin_two : toFin (2 : ShiftedTwoMulZModFour) = 2 := rfl

/-- Preservation of `3` under `ShiftedTwoMulZModFour.toFin`. -/
@[simp, grind =]
lemma toFin_three : toFin (3 : ShiftedTwoMulZModFour) = 3 := rfl

/-- Additivity of `ShiftedTwoMulZModFour.toFin`. -/
@[simp, grind =]
lemma toFin_add (x y : ShiftedTwoMulZModFour) : toFin (x + y) = toFin x + toFin y := by
  have h : x + y = equivTwoMulZModFour.symm (equivTwoMulZModFour x + equivTwoMulZModFour y) := rfl
  rw [h, equivTwoMulZModFour_symm_apply, toFin_ofFin, TwoMulZModFour.toFin_add,
    equivTwoMulZModFour_apply, equivTwoMulZModFour_apply, TwoMulZModFour.toFin_ofFin,
    TwoMulZModFour.toFin_ofFin]

/-- Negation preservation for `ShiftedTwoMulZModFour.toFin`. -/
@[simp, grind =]
lemma toFin_neg (x : ShiftedTwoMulZModFour) : toFin (-x) = -toFin x := by
  have h : -x = equivTwoMulZModFour.symm (-equivTwoMulZModFour x) := rfl
  rw [h, equivTwoMulZModFour_symm_apply, toFin_ofFin, TwoMulZModFour.toFin_neg,
    equivTwoMulZModFour_apply, TwoMulZModFour.toFin_ofFin]

/-- Subtraction preservation for `ShiftedTwoMulZModFour.toFin`. -/
@[simp, grind =]
lemma toFin_sub (x y : ShiftedTwoMulZModFour) : toFin (x - y) = toFin x - toFin y := by
  have h : x - y = equivTwoMulZModFour.symm (equivTwoMulZModFour x - equivTwoMulZModFour y) := rfl
  rw [h, equivTwoMulZModFour_symm_apply, toFin_ofFin, TwoMulZModFour.toFin_sub,
    equivTwoMulZModFour_apply, equivTwoMulZModFour_apply, TwoMulZModFour.toFin_ofFin,
    TwoMulZModFour.toFin_ofFin]

/-- Multiplicative image under `ShiftedTwoMulZModFour.toFin`. -/
@[simp, grind =]
lemma toFin_mul (x y : ShiftedTwoMulZModFour) :
    toFin (x * y) = (2 : Fin 4) * toFin x * toFin y := by
  have h : x * y = equivTwoMulZModFour.symm (equivTwoMulZModFour x * equivTwoMulZModFour y) := rfl
  rw [h, equivTwoMulZModFour_symm_apply, toFin_ofFin, TwoMulZModFour.toFin_mul,
    equivTwoMulZModFour_apply, equivTwoMulZModFour_apply, TwoMulZModFour.toFin_ofFin,
    TwoMulZModFour.toFin_ofFin]

/-- Nontriviality of `ShiftedTwoMulZModFour` ($0 \ne 1$). -/
instance instNontrivial : Nontrivial ShiftedTwoMulZModFour :=
  ⟨⟨0, 1, fun h ↦ by
    have h01 : (0 : Fin 4) = 1 := by simpa using congrArg toFin h
    exact absurd h01 (by decide)⟩⟩

/-- Every element of `ShiftedTwoMulZModFour` is `0`, `1`, `2`, or `3`. -/
lemma eq_cases (x : ShiftedTwoMulZModFour) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  have hx : toFin x = 0 ∨ toFin x = 1 ∨ toFin x = 2 ∨ toFin x = 3 := by
    generalize ha : toFin x = a
    fin_cases a <;> simp
  rcases hx with h | h | h | h
  · exact Or.inl (ext (by simpa using h))
  · exact Or.inr (Or.inl (ext h))
  · exact Or.inr (Or.inr (Or.inl (ext h)))
  · exact Or.inr (Or.inr (Or.inr (ext h)))

end ShiftedTwoMulZModFour

private lemma shiftedTwoMulZModFour_ne_zero_one : (0 : ShiftedTwoMulZModFour) ≠ 1 := by
  intro h
  have h01 : (0 : Fin 4) = 1 := by simpa using congrArg ShiftedTwoMulZModFour.toFin h
  exact absurd h01 (by decide)

private lemma shiftedTwoMulZModFour_ne_zero_two : (0 : ShiftedTwoMulZModFour) ≠ 2 := by
  intro h
  have h02 : (0 : Fin 4) = 2 := by simpa using congrArg ShiftedTwoMulZModFour.toFin h
  exact absurd h02 (by decide)

private lemma shiftedTwoMulZModFour_ne_zero_three : (0 : ShiftedTwoMulZModFour) ≠ 3 := by
  intro h
  have h03 : (0 : Fin 4) = 3 := by simpa using congrArg ShiftedTwoMulZModFour.toFin h
  exact absurd h03 (by decide)

private lemma shiftedTwoMulZModFour_ne_one_two : (1 : ShiftedTwoMulZModFour) ≠ 2 := by
  intro h; exact absurd (congrArg ShiftedTwoMulZModFour.toFin h) (by decide)

private lemma shiftedTwoMulZModFour_ne_one_three : (1 : ShiftedTwoMulZModFour) ≠ 3 := by
  intro h; exact absurd (congrArg ShiftedTwoMulZModFour.toFin h) (by decide)

private lemma shiftedTwoMulZModFour_ne_two_three : (2 : ShiftedTwoMulZModFour) ≠ 3 := by
  intro h; exact absurd (congrArg ShiftedTwoMulZModFour.toFin h) (by decide)

/-- A subset of `ShiftedTwoMulZModFour` is open if and only if it is one of
`∅`, `{1}`, `{1, 2}`, or `Set.univ`. -/
@[grind =]
theorem isOpen_shiftedTwoMulZModFour_iff {s : Set ShiftedTwoMulZModFour} :
    IsOpen s ↔ s = ∅ ∨ s = {1} ∨ s = {1, 2} ∨ s = Set.univ := by
  let s' : Set (WithTopology (Fin 4) shiftedFin4ChainTopology) := s
  have hopen : IsOpen s ↔ IsOpen s' := Iff.rfl
  rw [hopen, WithTopology.isOpen_iff, isOpen_shiftedFin4ChainTopology_iff]
  have hpre : ∀ t : Set (Fin 4),
      (WithTopology.toTopology shiftedFin4ChainTopology ⁻¹' s' = t) ↔
      s = ShiftedTwoMulZModFour.ofFin '' t := by
    intro t
    constructor
    · intro h
      ext x
      have hx : x ∈ s ↔ ShiftedTwoMulZModFour.toFin x ∈ t := by
        rw [← h]
        rfl
      rw [hx]
      constructor
      · intro hxt
        exact ⟨ShiftedTwoMulZModFour.toFin x, hxt, ShiftedTwoMulZModFour.ofFin_toFin x⟩
      · rintro ⟨a, hat, rfl⟩
        simpa only [ShiftedTwoMulZModFour.toFin_ofFin] using hat
    · rintro rfl
      ext a
      simp only [s']
      constructor
      · rintro ⟨b, hb, hba⟩
        have hab : b = a := ShiftedTwoMulZModFour.ofFin_injective hba
        exact hab ▸ hb
      · intro ha
        exact ⟨a, ha, rfl⟩
  rw [hpre ∅, hpre {1}, hpre {1, 2}, hpre Set.univ]
  have himg_empty : ShiftedTwoMulZModFour.ofFin '' (∅ : Set (Fin 4)) = ∅ := image_empty _
  have himg_one : ShiftedTwoMulZModFour.ofFin '' ({1} : Set (Fin 4)) = {1} := by
    ext x; simp [ShiftedTwoMulZModFour.ext_iff]
  have himg_one_two : ShiftedTwoMulZModFour.ofFin '' ({1, 2} : Set (Fin 4)) = {1, 2} := by
    ext x; simp [ShiftedTwoMulZModFour.ext_iff]
  have himg_univ : ShiftedTwoMulZModFour.ofFin '' (Set.univ : Set (Fin 4)) = Set.univ :=
    ShiftedTwoMulZModFour.ofFin_surjective.range_eq ▸ image_univ
  rw [himg_empty, himg_one, himg_one_two, himg_univ]

/-- A subset of `ShiftedTwoMulZModFour` is closed if and only if it is one of
`∅`, `{0, 3}`, `{0, 2, 3}`, or `Set.univ`. -/
@[grind =]
theorem isClosed_shiftedTwoMulZModFour_iff {s : Set ShiftedTwoMulZModFour} :
    IsClosed s ↔ s = ∅ ∨ s = {0, 3} ∨ s = {0, 2, 3} ∨ s = Set.univ := by
  rw [← isOpen_compl_iff, isOpen_shiftedTwoMulZModFour_iff]
  have h1c : (sᶜ = ({1} : Set ShiftedTwoMulZModFour)) ↔ s = {0, 2, 3} := by
    rw [← compl_inj_iff, compl_compl]
    constructor <;> intro h <;> rw [h] <;> ext x <;>
      rcases ShiftedTwoMulZModFour.eq_cases x with rfl | rfl | rfl | rfl <;>
      simp [shiftedTwoMulZModFour_ne_zero_one, shiftedTwoMulZModFour_ne_one_two,
        shiftedTwoMulZModFour_ne_one_three, shiftedTwoMulZModFour_ne_zero_one.symm,
        shiftedTwoMulZModFour_ne_one_two.symm, shiftedTwoMulZModFour_ne_one_three.symm]
  have h12c : (sᶜ = ({1, 2} : Set ShiftedTwoMulZModFour)) ↔ s = {0, 3} := by
    rw [← compl_inj_iff, compl_compl]
    constructor <;> intro h <;> rw [h] <;> ext x <;>
      rcases ShiftedTwoMulZModFour.eq_cases x with rfl | rfl | rfl | rfl <;>
      simp [shiftedTwoMulZModFour_ne_zero_one, shiftedTwoMulZModFour_ne_zero_two,
        shiftedTwoMulZModFour_ne_one_two, shiftedTwoMulZModFour_ne_one_three,
        shiftedTwoMulZModFour_ne_two_three, shiftedTwoMulZModFour_ne_zero_one.symm,
        shiftedTwoMulZModFour_ne_zero_two.symm, shiftedTwoMulZModFour_ne_one_three.symm,
        shiftedTwoMulZModFour_ne_two_three.symm]
  rw [compl_empty_iff, h1c, h12c, compl_univ_iff]
  tauto

private lemma closure_eq_univ_of_one_mem_shifted {s : Set ShiftedTwoMulZModFour}
    (h1s : (1 : ShiftedTwoMulZModFour) ∈ s) : closure s = Set.univ := by
  rcases isClosed_shiftedTwoMulZModFour_iff.mp (isClosed_closure : IsClosed (closure s)) with
    h | h | h | h
  · exact False.elim (by
      have h1 : (1 : ShiftedTwoMulZModFour) ∈ closure s := subset_closure h1s
      rw [h] at h1
      exact h1)
  · have h1 : (1 : ShiftedTwoMulZModFour) ∈ ({0, 3} : Set ShiftedTwoMulZModFour) :=
      h ▸ subset_closure h1s
    rcases h1 with h10 | h13
    · exact False.elim (shiftedTwoMulZModFour_ne_zero_one h10.symm)
    · exact False.elim (shiftedTwoMulZModFour_ne_one_three h13)
  · have h1 : (1 : ShiftedTwoMulZModFour) ∈ ({0, 2, 3} : Set ShiftedTwoMulZModFour) :=
      h ▸ subset_closure h1s
    rcases h1 with h10 | h12 | h13
    · exact False.elim (shiftedTwoMulZModFour_ne_zero_one h10.symm)
    · exact False.elim (shiftedTwoMulZModFour_ne_one_two h12)
    · exact False.elim (shiftedTwoMulZModFour_ne_one_three h13)
  · exact h

private lemma eq_empty_or_univ_of_isRegularOpen_shifted
    {U : Set ShiftedTwoMulZModFour} (hU : IsRegularOpen U) :
    U = ∅ ∨ U = Set.univ := by
  rcases isOpen_shiftedTwoMulZModFour_iff.mp hU.isOpen with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · have hcl : closure ({1} : Set ShiftedTwoMulZModFour) = Set.univ :=
      closure_eq_univ_of_one_mem_shifted
        (rfl : (1 : ShiftedTwoMulZModFour) ∈ ({1} : Set ShiftedTwoMulZModFour))
    have hint := hU.interior_closure
    rw [hcl, interior_univ] at hint
    have h0 : (0 : ShiftedTwoMulZModFour) ∈ ({1} : Set ShiftedTwoMulZModFour) :=
      hint ▸ Set.mem_univ 0
    exact False.elim (shiftedTwoMulZModFour_ne_zero_one h0)
  · have hcl : closure ({1, 2} : Set ShiftedTwoMulZModFour) = Set.univ :=
      closure_eq_univ_of_one_mem_shifted
        (Or.inl rfl : (1 : ShiftedTwoMulZModFour) ∈ ({1, 2} : Set ShiftedTwoMulZModFour))
    have hint := hU.interior_closure
    rw [hcl, interior_univ] at hint
    have h0 : (0 : ShiftedTwoMulZModFour) ∈ ({1, 2} : Set ShiftedTwoMulZModFour) :=
      hint ▸ Set.mem_univ 0
    rcases h0 with h01 | h02
    · exact False.elim (shiftedTwoMulZModFour_ne_zero_one h01)
    · exact False.elim (shiftedTwoMulZModFour_ne_zero_two h02)
  · exact Or.inr rfl

/-- Every subset of `ShiftedTwoMulZModFour` is $e^*$-open. -/
theorem isEStarOpen_shiftedTwoMulZModFour (s : Set ShiftedTwoMulZModFour) : IsEStarOpen s := by
  rcases eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
  · exact isEStarOpen_empty
  · have hdc : deltaClosure s = Set.univ := by
      refine eq_univ_iff_forall.mpr fun y ↦
        mem_deltaClosure_iff_forall_isRegularOpen.mpr fun U hU hyU ↦ ?_
      rcases eq_empty_or_univ_of_isRegularOpen_shifted hU with rfl | rfl
      · exact False.elim hyU
      · exact ⟨x, Set.mem_univ x, hx⟩
    rw [isEStarOpen_iff, hdc, interior_univ, closure_univ]
    exact subset_univ s

/-- The ring `ShiftedTwoMulZModFour` is an $e^*$-topological ring. -/
theorem isEStarTopologicalRing_shiftedTwoMulZModFour :
    IsEStarTopologicalRing ShiftedTwoMulZModFour := by
  rw [isEStarTopologicalRing_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x y W _ hxy
    refine ⟨{x}, {y}, isEStarOpen_shiftedTwoMulZModFour _, rfl,
      isEStarOpen_shiftedTwoMulZModFour _, rfl, ?_⟩
    simpa only [Set.singleton_add_singleton, Set.singleton_subset_iff] using hxy
  · intro x V _ hx
    refine ⟨{x}, isEStarOpen_shiftedTwoMulZModFour _, rfl, ?_⟩
    simpa only [Set.neg_singleton, Set.singleton_subset_iff] using hx
  · intro x y W _ hxy
    refine ⟨{x}, {y}, isEStarOpen_shiftedTwoMulZModFour _, rfl,
      isEStarOpen_shiftedTwoMulZModFour _, rfl, ?_⟩
    simpa only [Set.singleton_mul_singleton, Set.singleton_subset_iff] using hxy

/-- In `ShiftedTwoMulZModFour`, `A = {0, 2, 3}` is closed while `-A = {0, 1, 2}` has interior
containing `{1, 2}`, whose closure is `Set.univ`, so
`interior (closure (interior (-A))) = Set.univ ⊈ -A`. -/
theorem not_cor39_part_a_shiftedTwoMulZModFour :
    IsClosed ({0, 2, 3} : Set ShiftedTwoMulZModFour) ∧
      ¬ interior (closure (interior (-({0, 2, 3} : Set ShiftedTwoMulZModFour)))) ⊆
        -({0, 2, 3} : Set ShiftedTwoMulZModFour) := by
  refine ⟨isClosed_shiftedTwoMulZModFour_iff.mpr (Or.inr (Or.inr (Or.inl rfl))), fun hsub ↦ ?_⟩
  have hneg : (-({0, 2, 3} : Set ShiftedTwoMulZModFour)) = {0, 1, 2} := by
    ext y
    rcases ShiftedTwoMulZModFour.eq_cases y with rfl | rfl | rfl | rfl <;>
      simp only [Set.mem_neg, Set.mem_insert_iff, Set.mem_singleton_iff,
        ShiftedTwoMulZModFour.ext_iff, ShiftedTwoMulZModFour.toFin_neg,
        ShiftedTwoMulZModFour.toFin_zero, ShiftedTwoMulZModFour.toFin_one,
        ShiftedTwoMulZModFour.toFin_two, ShiftedTwoMulZModFour.toFin_three] <;>
      decide
  have h12_open : IsOpen ({1, 2} : Set ShiftedTwoMulZModFour) :=
    isOpen_shiftedTwoMulZModFour_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have h12_int :
      ({1, 2} : Set ShiftedTwoMulZModFour) ⊆ interior ({0, 1, 2} : Set ShiftedTwoMulZModFour) :=
    interior_maximal (fun x hx ↦ Or.inr hx) h12_open
  have hcl : closure (interior ({0, 1, 2} : Set ShiftedTwoMulZModFour)) = Set.univ := by
    refine Subset.antisymm (subset_univ _) ?_
    have h1_int :
        ({1} : Set ShiftedTwoMulZModFour) ⊆ interior ({0, 1, 2} : Set ShiftedTwoMulZModFour) :=
      (Set.singleton_subset_iff.mpr (Or.inl rfl)).trans h12_int
    rw [← closure_eq_univ_of_one_mem_shifted (s := ({1} : Set ShiftedTwoMulZModFour)) rfl]
    exact closure_mono h1_int
  rw [hneg, hcl, interior_univ] at hsub
  rcases hsub (Set.mem_univ (3 : ShiftedTwoMulZModFour)) with h30 | h31 | h32
  · exact shiftedTwoMulZModFour_ne_zero_three h30.symm
  · exact shiftedTwoMulZModFour_ne_one_three h31.symm
  · exact shiftedTwoMulZModFour_ne_two_three h32.symm

end Corollary39Counterexamples

section Corollary39Repairs

namespace IsEStarTopologicalRing

variable {R : Type*} [TopologicalSpace R] [NonUnitalNonAssocRing R] [IsEStarTopologicalRing R]

/-- If $A \subseteq R$ is closed in an $e^*$-topological ring, then
$\mathrm{int}(\overline{\delta\text{-}\mathrm{int}(-A)}) \subseteq -A$. -/
theorem interior_closure_deltaInterior_neg_subset {A : Set R} (hA : IsClosed A) :
    interior (closure (deltaInterior (-A))) ⊆ -A := by
  simpa only [hA.closure_eq] using
    (interior_closure_deltaInterior_neg_subset_closure (R := R) (A := A))

/-- If $A \subseteq R$ is closed in an $e^*$-topological ring, then
$\mathrm{int}(\overline{\delta\text{-}\mathrm{int}(\{x\} + A)}) \subseteq \{x\} + A$ for
every $x \in R$. -/
theorem interior_closure_deltaInterior_singleton_add_subset_of_isClosed (x : R) {A : Set R}
    (hA : IsClosed A) :
    interior (closure (deltaInterior ({x} + A))) ⊆ {x} + A := by
  simpa only [hA.closure_eq] using
    (interior_closure_deltaInterior_singleton_add_subset (R := R) (x := x) (A := A))

end IsEStarTopologicalRing

end Corollary39Repairs

section Theorem45PartB

/-- The real numbers equipped with the discrete topology. -/
def DiscreteReal : Type := WithTopology ℝ ⊥

namespace DiscreteReal

/-- Underlying real number of an element of `DiscreteReal`. -/
def toReal (x : DiscreteReal) : ℝ := WithTopology.ofTopology x

/-- Constructor from `ℝ` into `DiscreteReal`. -/
def ofReal (x : ℝ) : DiscreteReal := WithTopology.toTopology ⊥ x

/-- Definitional unfolding of `DiscreteReal.toReal`. -/
lemma toReal_def (x : DiscreteReal) : toReal x = WithTopology.ofTopology x := rfl

/-- Definitional unfolding of `DiscreteReal.ofReal`. -/
lemma ofReal_def (x : ℝ) : ofReal x = WithTopology.toTopology ⊥ x := rfl

/-- Left inverse cancellation for `toReal ∘ ofReal`. -/
@[simp, grind =]
lemma toReal_ofReal (x : ℝ) : toReal (ofReal x) = x := rfl

/-- Right inverse cancellation for `ofReal ∘ toReal`. -/
@[simp, grind =]
lemma ofReal_toReal (x : DiscreteReal) : ofReal (toReal x) = x := rfl

/-- Injectivity of `DiscreteReal.toReal`. -/
lemma toReal_injective : Function.Injective toReal :=
  WithTopology.ofTopology_injective ⊥

/-- Surjectivity of `DiscreteReal.toReal`. -/
lemma toReal_surjective : Function.Surjective toReal :=
  WithTopology.ofTopology_surjective ⊥

/-- Injectivity of `DiscreteReal.ofReal`. -/
lemma ofReal_injective : Function.Injective ofReal :=
  WithTopology.toTopology_injective ⊥

/-- Surjectivity of `DiscreteReal.ofReal`. -/
lemma ofReal_surjective : Function.Surjective ofReal :=
  WithTopology.toTopology_surjective ⊥

/-- Extensionality of elements in `DiscreteReal` via `toReal`. -/
@[ext]
lemma ext {x y : DiscreteReal} (h : toReal x = toReal y) : x = y :=
  toReal_injective h

/-- Equivalence between `DiscreteReal` and `ℝ`. -/
def equivReal : DiscreteReal ≃ ℝ where
  toFun := toReal
  invFun := ofReal
  left_inv := ofReal_toReal
  right_inv := toReal_ofReal

/-- Forward application of `DiscreteReal.equivReal`. -/
@[simp]
lemma equivReal_apply (x : DiscreteReal) : equivReal x = toReal x := rfl

/-- Inverse application of `DiscreteReal.equivReal`. -/
@[simp]
lemma equivReal_symm_apply (x : ℝ) : equivReal.symm x = ofReal x := rfl

/-- Discrete topology on `DiscreteReal`. -/
instance instTopologicalSpace : TopologicalSpace DiscreteReal :=
  inferInstanceAs (TopologicalSpace (WithTopology ℝ ⊥))

/-- `DiscreteReal` carries the discrete topology. -/
instance instDiscreteTopology : DiscreteTopology DiscreteReal :=
  inferInstanceAs (DiscreteTopology (WithDiscreteTopology ℝ))

/-- Commutative unital ring structure on `DiscreteReal` transferred from `ℝ`. -/
noncomputable instance instCommRing : CommRing DiscreteReal :=
  equivReal.commRing

/-- Ring equivalence between `DiscreteReal` and `ℝ`. -/
noncomputable def ringEquivReal : DiscreteReal ≃+* ℝ :=
  equivReal.ringEquiv

/-- Forward application of `DiscreteReal.ringEquivReal`. -/
@[simp]
lemma ringEquivReal_apply (x : DiscreteReal) : ringEquivReal x = toReal x := rfl

/-- Inverse application of `DiscreteReal.ringEquivReal`. -/
@[simp]
lemma ringEquivReal_symm_apply (x : ℝ) : ringEquivReal.symm x = ofReal x := rfl

/-- Preservation of `0` under `DiscreteReal.toReal`. -/
@[simp, grind =]
lemma toReal_zero : toReal (0 : DiscreteReal) = 0 :=
  ringEquivReal.map_zero

/-- Preservation of `1` under `DiscreteReal.toReal`. -/
@[simp, grind =]
lemma toReal_one : toReal (1 : DiscreteReal) = 1 :=
  ringEquivReal.map_one

/-- Additivity of `DiscreteReal.toReal`. -/
@[simp, grind =]
lemma toReal_add (x y : DiscreteReal) : toReal (x + y) = toReal x + toReal y :=
  ringEquivReal.map_add x y

/-- Negation preservation for `DiscreteReal.toReal`. -/
@[simp, grind =]
lemma toReal_neg (x : DiscreteReal) : toReal (-x) = -toReal x :=
  ringEquivReal.map_neg x

/-- Subtraction preservation for `DiscreteReal.toReal`. -/
@[simp, grind =]
lemma toReal_sub (x y : DiscreteReal) : toReal (x - y) = toReal x - toReal y :=
  ringEquivReal.map_sub x y

/-- Multiplicative preservation for `DiscreteReal.toReal`. -/
@[simp, grind =]
lemma toReal_mul (x y : DiscreteReal) : toReal (x * y) = toReal x * toReal y :=
  ringEquivReal.map_mul x y

/-- `DiscreteReal` is a topological ring. -/
instance instIsTopologicalRing : IsTopologicalRing DiscreteReal where
  continuous_add := continuous_of_discreteTopology
  continuous_mul := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

end DiscreteReal

/-- The commutative unital topological ring `ℝ × DiscreteReal` is an $e^*$-topological ring,
yet for $r = (1, 0)$ and $A = \{(x, y) \mid x = y\}$, the product $\{r\} \cdot A =
\mathbb{R} \times \{0\}$ is open while $e^*\text{-}\mathrm{int}(A) = \emptyset$. -/
theorem not_thm45_part_b_prod_real_discrete :
    IsEStarTopologicalRing (ℝ × DiscreteReal) ∧
      ¬ interior ({((1 : ℝ), DiscreteReal.ofReal 0)} *
          {p : ℝ × DiscreteReal | p.1 = DiscreteReal.toReal p.2}) ⊆
        {((1 : ℝ), DiscreteReal.ofReal 0)} *
          eStarInterior {p : ℝ × DiscreteReal | p.1 = DiscreteReal.toReal p.2} := by
  refine ⟨isEStarTopologicalRing_of_isTopologicalRing, fun hsub ↦ ?_⟩
  let r : ℝ × DiscreteReal := (1, DiscreteReal.ofReal 0)
  let A : Set (ℝ × DiscreteReal) := {p : ℝ × DiscreteReal | p.1 = DiscreteReal.toReal p.2}
  have hmul_eq : ({r} : Set (ℝ × DiscreteReal)) * A = Set.univ ×ˢ {DiscreteReal.ofReal 0} := by
    ext ⟨x, y⟩
    simp only [Set.singleton_mul, Set.mem_image, Set.mem_prod, Set.mem_univ,
      Set.mem_singleton_iff, true_and]
    constructor
    · rintro ⟨⟨a, b⟩, _, hxy⟩
      have hy : r.2 * b = y := congrArg Prod.snd hxy
      apply DiscreteReal.ext
      rw [← hy]
      change DiscreteReal.toReal (DiscreteReal.ofReal 0 * b) = 0
      simp
    · rintro rfl
      refine ⟨(x, DiscreteReal.ofReal x), ?_, ?_⟩
      · change x = DiscreteReal.toReal (DiscreteReal.ofReal x)
        simp
      · ext
        · change (1 : ℝ) * x = x
          exact one_mul x
        · change DiscreteReal.toReal (DiscreteReal.ofReal 0 * DiscreteReal.ofReal x) =
            DiscreteReal.toReal (DiscreteReal.ofReal 0)
          simp
  have hmul_open : IsOpen (({r} : Set (ℝ × DiscreteReal)) * A) := by
    rw [hmul_eq]
    exact isOpen_univ.prod (isOpen_discrete _)
  have hdc : deltaClosure A = A := by
    refine Subset.antisymm (fun ⟨x, y⟩ hp ↦ ?_) subset_deltaClosure
    by_contra hxyA
    have hxne : x ≠ DiscreteReal.toReal y := hxyA
    let t : ℝ := DiscreteReal.toReal y
    let d : ℝ := |x - t|
    have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hxne)
    have hU1 : IsRegularOpen (Set.Ioo (x - d) (x + d)) := isRegularOpen_Ioo (by linarith)
    have hU2 : IsRegularOpen ({y} : Set DiscreteReal) := (isClopen_discrete {y}).isRegularOpen
    have hprod_reg : IsRegularOpen (Set.Ioo (x - d) (x + d) ×ˢ ({y} : Set DiscreteReal)) := by
      rw [isRegularOpen_iff, closure_prod_eq, interior_prod_eq,
        hU1.interior_closure, hU2.interior_closure]
    have hmem : (x, y) ∈ Set.Ioo (x - d) (x + d) ×ˢ ({y} : Set DiscreteReal) :=
      ⟨⟨by linarith, by linarith⟩, rfl⟩
    obtain ⟨⟨a, b⟩, ⟨⟨ha1, ha2⟩, hby⟩, haA⟩ :=
      mem_deltaClosure_iff_forall_isRegularOpen.mp hp _ hprod_reg hmem
    have hby' : b = y := hby
    have haA' : a = DiscreteReal.toReal b := haA
    rw [hby'] at haA'
    have ht1 : x - d < t := by simpa only [t, haA'] using ha1
    have ht2 : t < x + d := by simpa only [t, haA'] using ha2
    have hlt : |t - x| < d := abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [abs_sub_comm] at hlt
    exact lt_irrefl d hlt
  have hint_empty : interior A = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun ⟨x, y⟩ hp ↦ ?_
    obtain ⟨U1, U2, hU1, _, hxU1, hyU2, hUsub⟩ := isOpen_prod_iff.mp isOpen_interior x y hp
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU1 x hxU1
    have hmem1 : (x + ε / 2, y) ∈ U1 ×ˢ U2 := by
      refine ⟨hball ?_, hyU2⟩
      rw [Metric.mem_ball, Real.dist_eq]
      simp only [add_sub_cancel_left]
      rw [abs_of_pos (half_pos hε)]
      linarith
    have hmem2 : (x, y) ∈ U1 ×ˢ U2 := ⟨hxU1, hyU2⟩
    have h1A : (x + ε / 2, y) ∈ A := interior_subset (hUsub hmem1)
    have h2A : (x, y) ∈ A := interior_subset (hUsub hmem2)
    have h1' : x + ε / 2 = DiscreteReal.toReal y := h1A
    have h2' : x = DiscreteReal.toReal y := h2A
    linarith
  have heint_empty : eStarInterior A = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
    have hstep : eStarInterior A ⊆ closure (interior (deltaClosure A)) :=
      (isEStarOpen_iff.mp isEStarOpen_eStarInterior).trans
        (closure_mono (interior_mono (deltaClosure_mono eStarInterior_subset)))
    rw [hdc, hint_empty, closure_empty] at hstep
    exact hstep hp
  have hmem_lhs :
      ((0 : ℝ), DiscreteReal.ofReal 0) ∈ interior (({r} : Set (ℝ × DiscreteReal)) * A) := by
    rw [hmul_open.interior_eq, hmul_eq]
    exact ⟨Set.mem_univ 0, rfl⟩
  have h_rhs : ({r} : Set (ℝ × DiscreteReal)) * eStarInterior A = ∅ := by
    rw [heint_empty, Set.mul_empty]
  have h_contra := hsub hmem_lhs
  change ((0 : ℝ), DiscreteReal.ofReal 0) ∈
    ({r} : Set (ℝ × DiscreteReal)) * eStarInterior A at h_contra
  rw [h_rhs] at h_contra
  exact h_contra

namespace IsEStarTopologicalRing

/-- In an $e^*$-topological ring $(R, +, \cdot)$ (not necessarily unital or associative), if
left multiplication `(r * ·)` is injective, then
$\mathrm{int}(\{r\} \cdot A) \subseteq \{r\} \cdot e^*\text{-}\mathrm{int}(A)$ for every
$A \subseteq R$. -/
theorem interior_singleton_mul_subset_singleton_mul_eStarInterior_of_injective
    {R : Type*} [TopologicalSpace R] [NonUnitalNonAssocRing R] [IsEStarTopologicalRing R]
    {r : R} {A : Set R} (hr : Function.Injective (r * ·)) :
    interior ({r} * A) ⊆ {r} * eStarInterior A := by
  intro x hx
  have hmem := interior_subset hx
  rw [Set.singleton_mul] at hmem
  obtain ⟨y, hyA, rfl⟩ := hmem
  obtain ⟨U, V, _, hrU, hV, hyV, hUV⟩ :=
    IsEStarTopologicalRing.exists_eStarOpen_mul r y (interior ({r} * A)) isOpen_interior hx
  rw [Set.singleton_mul]
  refine ⟨y, mem_eStarInterior_iff.mpr ⟨V, hV, hyV, fun v hv ↦ ?_⟩, rfl⟩
  have hvmem := interior_subset (hUV (Set.mul_mem_mul hrU hv))
  rw [Set.singleton_mul] at hvmem
  obtain ⟨a, haA, hva⟩ := hvmem
  exact hr hva.symm ▸ haA

/-- In a unital $e^*$-topological ring,
$\mathrm{int}(\{r\} \cdot A) \subseteq \{r\} \cdot e^*\text{-}\mathrm{int}(A)$ for every unit
$r \in R$ and every $A \subseteq R$. -/
theorem interior_singleton_mul_subset_singleton_mul_eStarInterior_of_isUnit
    {R : Type*} [TopologicalSpace R] [Ring R] [IsEStarTopologicalRing R]
    {r : R} {A : Set R} (hr : IsUnit r) :
    interior ({r} * A) ⊆ {r} * eStarInterior A :=
  interior_singleton_mul_subset_singleton_mul_eStarInterior_of_injective hr.mul_right_injective

end IsEStarTopologicalRing

end Theorem45PartB

section Theorem45PartC

/-- On Euclidean $\mathbb{R}$, $2$ is a unit and
$3/2 \in \{2\} \cdot \mathrm{int}((0, 1))$ while $3/2 \notin e^*\text{-}\mathrm{int}((0, 1))$. -/
theorem not_thm45_part_c_real :
    IsUnit (2 : ℝ) ∧
      ¬ {(2 : ℝ)} * interior (Set.Ioo (0 : ℝ) 1) ⊆ eStarInterior (Set.Ioo (0 : ℝ) 1) := by
  refine ⟨isUnit_iff_ne_zero.mpr two_ne_zero, fun hsub ↦ ?_⟩
  have hmem : (3 / 2 : ℝ) ∈ {(2 : ℝ)} * interior (Set.Ioo (0 : ℝ) 1) := by
    rw [Set.singleton_mul, isOpen_Ioo.interior_eq]
    refine ⟨3 / 4, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hIoo : (3 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := eStarInterior_subset (hsub hmem)
  linarith [hIoo.2]

namespace IsEStarTopologicalRing

/-- In a unital $e^*$-topological ring, for any unit $r \in R$ and any subset $A \subseteq R$,
$\{r\} \cdot \mathrm{int}(A) \subseteq e^*\text{-}\mathrm{int}(\{r\} \cdot A)$. -/
theorem singleton_mul_interior_subset_eStarInterior_singleton_mul_of_isUnit
    {R : Type*} [TopologicalSpace R] [Ring R] [IsEStarTopologicalRing R]
    {r : R} {A : Set R} (hr : IsUnit r) :
    {r} * interior A ⊆ eStarInterior ({r} * A) :=
  eStarInterior_maximal (Set.mul_subset_mul_left interior_subset)
    (isEStarOpen_singleton_mul_of_isUnit isOpen_interior hr)

end IsEStarTopologicalRing

end Theorem45PartC

end Papers.arxiv_2402_16813
