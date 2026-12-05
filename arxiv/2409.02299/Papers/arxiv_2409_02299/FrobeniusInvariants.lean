module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Marín-Aragón, R. Tapia-Ramos,
   "C-semigroups with its induced order", arXiv:2409.02299 (v1),
   https://arxiv.org/abs/2409.02299.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finsupp.MonomialOrder
public import Papers.arxiv_2409_02299.ConeSemigroup

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.Data.Finsupp.MonomialOrder.Refinement
import TauCeti.Data.Finsupp.MonomialOrder.Weight

/-!
# Pseudo-Frobenius Set, Apéry Set, and Term-Order Frobenius Elements of $\mathcal{C}$-Semigroups

This module formalizes the pseudo-Frobenius set $\mathrm{PF}(S)$, the Apéry set
$\mathrm{Ap}(S, b)$, and the set $F(S)$ of term-order Frobenius elements of a
$\mathcal{C}$-semigroup $S \subseteq \mathcal{C} \subseteq \mathbb{N}^p$, together with their
comparison inclusions with the induced-order Frobenius set $\mathfrak{F}(S)$ and concrete
two-dimensional separating examples, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_02299.pseudoFrobeniusSet`,
  `Papers.arxiv_2409_02299.frobeniusSet_subset_pseudoFrobeniusSet`,
  `Papers.arxiv_2409_02299.IsCSemigroup.frobeniusSet_subset_pseudoFrobeniusSet`: pseudo-Frobenius
  elements $\mathrm{PF}(S) = \{a \in \mathcal{H}(S) \mid a + (S \setminus \{0\}) \subseteq S\}$
  and the inclusion $\mathfrak{F}(S) \subseteq \mathrm{PF}(S)$.
- `Papers.arxiv_2409_02299.exampleOneSemigroup`,
  `Papers.arxiv_2409_02299.frobeniusSet_ssubset_pseudoFrobeniusSet_exampleOne`,
  `Papers.arxiv_2409_02299.minimalGenerators_exampleOneSemigroup`,
  `Papers.arxiv_2409_02299.cEmbeddingDimension_exampleOneSemigroup`: the $\mathcal{C}$-semigroup
  $\mathcal{C} \setminus \{(1, 1), (2, 2)\}$ in the cone spanned by $(1, 0)$ and $(1, 1)$,
  witnessing $\mathfrak{F}(S) = \{(2, 2)\} \subsetneq \{(1, 1), (2, 2)\} = \mathrm{PF}(S)$ and
  $\mathrm{msg}(S) = \{(1, 0), (2, 1), (3, 2), (3, 3), (4, 4), (5, 5)\}$ with $e(S) = 6$.
- `Papers.arxiv_2409_02299.cAperySet`,
  `Papers.arxiv_2409_02299.IsCSemigroup.ncard_cAperySet_le_ncard_gapSet`,
  `Papers.arxiv_2409_02299.IsCSemigroup.frobeniusSet_subset_cAperySet_sub`: the Apéry set
  $\mathrm{Ap}(S, b) = \{a \in S \mid a - b \in \mathcal{H}(S)\}$, its finiteness and cardinality
  bound $|\mathrm{Ap}(S, b)| \leq |\mathcal{H}(S)|$, and the inclusion
  $\mathfrak{F}(S) \subseteq \mathrm{Ap}(S, b) - b$ for every $b \in S \setminus \{0\}$.
- `Papers.arxiv_2409_02299.termFrobeniusSet`,
  `Papers.arxiv_2409_02299.termFrobeniusSet_subset_frobeniusSet`,
  `Papers.arxiv_2409_02299.IsCSemigroup.termFrobeniusSet_subset_frobeniusSet`,
  `Papers.arxiv_2409_02299.IsCSemigroup.mem_termFrobeniusSet_iff_exists_pos_weight`: term-order
  Frobenius elements $F(S)$ via `MonomialOrder (Fin p)`, positive-weight hyperplane
  characterization, and the inclusion $F(S) \subseteq \mathfrak{F}(S)$.
- `Papers.arxiv_2409_02299.exampleTwoSemigroup`,
  `Papers.arxiv_2409_02299.frobeniusSet_exampleTwoSemigroup`,
  `Papers.arxiv_2409_02299.termFrobeniusSet_exampleTwoSemigroup`,
  `Papers.arxiv_2409_02299.termFrobeniusSet_ssubset_frobeniusSet_exampleTwo`: concrete
  two-dimensional $\mathcal{C}$-semigroup witnessing $F(S) \subsetneq \mathfrak{F}(S)$.

## Source correspondence

Corresponds to `template.tex` (`arXiv:2409.02299v1`), Section 2
(`S:preliminares`, lines 117--175):
- Pseudo-Frobenius set $\mathrm{PF}(S)$ and Lemma 1 (lines 117--127):
  `pseudoFrobeniusSet`, `frobeniusSet_subset_pseudoFrobeniusSet`,
  `IsCSemigroup.frobeniusSet_subset_pseudoFrobeniusSet`.
- Example 1 (lines 131--133): `exampleOneSemigroup`, `frobeniusSet_exampleOneSemigroup`,
  `pseudoFrobeniusSet_exampleOneSemigroup`, `frobeniusSet_ssubset_pseudoFrobeniusSet_exampleOne`.
- Definition 2 and Lemma 2 (lines 135--150): `cAperySet`, `mem_cAperySet_iff_sub_mem`,
  `IsCSemigroup.finite_cAperySet`, `IsCSemigroup.ncard_cAperySet_le_ncard_gapSet`,
  `cAperySet_sub_subset_gapSet`, `add_mem_cAperySet_of_mem_frobeniusSet`,
  `IsCSemigroup.frobeniusSet_subset_cAperySet_sub`.
- Term-order Frobenius set $F(S)$, Example 2 (`e:fnotf`), and Proposition 3 (lines 152--175):
  `termFrobeniusSet`, `termFrobeniusSet_subset_frobeniusSet`,
  `IsCSemigroup.termFrobeniusSet_subset_frobeniusSet`, `exampleTwoSemigroup`,
  `termFrobeniusSet_ssubset_frobeniusSet_exampleTwo`,
  `termFrobeniusSet_ne_frobeniusSet_exampleTwo`.

## Formalization Notes

In `template.tex` (`arXiv:2409.02299v1`), Example 2 (`e:fnotf`,
line 155), for the cone $\mathcal{C}$ spanned by $(1, 0)$ and $(1, 1)$ and
$S = \mathcal{C} \setminus \{(1, 0), (1, 1), (2, 0), (2, 2), (3, 0), (3, 1), (4, 0)\}$, the text
writes $(3, 0) \in \mathfrak{F}(S)$ and $(3, 0) \notin F(S)$. Because $(4, 0) \in \mathcal{H}(S)$
and $(4, 0) - (3, 0) = (1, 0) \in \mathcal{C}$, the gap $(3, 0)$ is not maximal in
$\mathcal{H}(S)$ with respect to $\leq_{\mathcal{C}}$ (`notMem_frobeniusSet_exampleTwo_three_zero`).
Instead, $\mathfrak{F}(S) = \{(2, 2), (3, 1), (4, 0)\}$ (`frobeniusSet_exampleTwoSemigroup`) and
$F(S) = \{(2, 2), (4, 0)\}$ (`termFrobeniusSet_exampleTwoSemigroup`), so $(3, 1)$ belongs to
$\mathfrak{F}(S) \setminus F(S)$ (`mem_frobeniusSet_exampleTwo_three_one`,
`notMem_termFrobeniusSet_exampleTwo_three_one`) and confirms the intended strict inclusion
$F(S) \subsetneq \mathfrak{F}(S)$ (`termFrobeniusSet_ssubset_frobeniusSet_exampleTwo`).
-/

@[expose] public section

namespace Papers.arxiv_2409_02299

/-! ### Coordinate Helpers -/

private lemma fin2_eq_iff {x : Fin 2 → ℕ} {c₀ c₁ : ℕ} :
    x = ![c₀, c₁] ↔ x 0 = c₀ ∧ x 1 = c₁ := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h₀, h₁⟩; ext i; fin_cases i <;> simp [h₀, h₁]

private lemma fin2_ne_iff {x : Fin 2 → ℕ} {c₀ c₁ : ℕ} :
    x ≠ ![c₀, c₁] ↔ ¬ (x 0 = c₀ ∧ x 1 = c₁) :=
  not_congr fin2_eq_iff

private lemma fin2_eq_zero_iff {x : Fin 2 → ℕ} :
    x = 0 ↔ x 0 = 0 ∧ x 1 = 0 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h₀, h₁⟩; ext i; fin_cases i <;> simp [h₀, h₁]

private lemma fin2_ne_zero_iff {x : Fin 2 → ℕ} :
    x ≠ 0 ↔ ¬ (x 0 = 0 ∧ x 1 = 0) :=
  not_congr fin2_eq_zero_iff

private lemma equivFunOnFinite_symm_add {p : ℕ} (x y : Fin p → ℕ) :
    Finsupp.equivFunOnFinite.symm (x + y) =
      Finsupp.equivFunOnFinite.symm x + Finsupp.equivFunOnFinite.symm y := by
  ext i; simp

private lemma equivFunOnFinite_symm_eq_zero_iff {p : ℕ} {x : Fin p → ℕ} :
    Finsupp.equivFunOnFinite.symm x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by subst h; ext i; simp⟩
  simpa using congrArg (fun f : Fin p →₀ ℕ ↦ f i) h

/-! ### Pseudo-Frobenius Set $\mathrm{PF}(S)$ and $\mathfrak{F}(S) \subseteq \mathrm{PF}(S)$ -/

section PseudoFrobenius

/-- The pseudo-Frobenius set $\mathrm{PF}(S)$ of an additive submonoid `S` relative to an ambient
cone `C`, consisting of all gaps `a ∈ gapSet C S` such that `a + s ∈ S` for every nonzero
`s ∈ S`. -/
def pseudoFrobeniusSet {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) : Set (Fin p → ℕ) :=
  {a ∈ gapSet C S | ∀ s ∈ S, s ≠ 0 → a + s ∈ S}

lemma pseudoFrobeniusSet_def {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) :
    pseudoFrobeniusSet C S = {a ∈ gapSet C S | ∀ s ∈ S, s ≠ 0 → a + s ∈ S} := rfl

@[simp, grind =]
lemma mem_pseudoFrobeniusSet_iff {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)} {a : Fin p → ℕ} :
    a ∈ pseudoFrobeniusSet C S ↔ a ∈ gapSet C S ∧ ∀ s ∈ S, s ≠ 0 → a + s ∈ S := Iff.rfl

/-- Every pseudo-Frobenius element of `S` in `C` belongs to `gapSet C S`. -/
theorem pseudoFrobeniusSet_subset_gapSet {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) :
    pseudoFrobeniusSet C S ⊆ gapSet C S := fun _ ha ↦ ha.1

/-- For any `C`-semigroup `S`, the pseudo-Frobenius set `pseudoFrobeniusSet C S` is finite. -/
theorem IsCSemigroup.finite_pseudoFrobeniusSet {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) : (pseudoFrobeniusSet C S).Finite :=
  hS.finite_gapSet.subset (pseudoFrobeniusSet_subset_gapSet C S)

@[simp]
theorem pseudoFrobeniusSet_self {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) :
    pseudoFrobeniusSet C C = ∅ :=
  Set.eq_empty_of_subset (pseudoFrobeniusSet_subset_gapSet C C) (gapSet_self C)

/-- For any additive submonoid `S ≤ C` in `Fin p → ℕ`, every Frobenius element of `S` relative to
`C` is a pseudo-Frobenius element of `S` relative to `C`. -/
theorem frobeniusSet_subset_pseudoFrobeniusSet {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hSC : S ≤ C) : frobeniusSet C S ⊆ pseudoFrobeniusSet C S := by
  intro f hf
  obtain ⟨hfgap, hfmax⟩ := mem_frobeniusSet_iff.mp hf
  refine mem_pseudoFrobeniusSet_iff.mpr ⟨hfgap, fun s hsS hs0 ↦ ?_⟩
  by_contra hfs
  have hfs_gap : f + s ∈ gapSet C S :=
    mem_gapSet_iff.mpr ⟨C.add_mem (mem_gapSet_iff.mp hfgap).1 (hSC hsS), hfs⟩
  have hfs_eq : f + s = f := hfmax (f + s) hfs_gap (semigroupLE_iff.mpr ⟨s, hSC hsS, rfl⟩)
  refine hs0 (funext fun i ↦ ?_)
  have hi : f i + s i = f i := congrFun hfs_eq i
  change s i = 0
  omega

/-- For every `C`-semigroup `S`, the Frobenius set $\mathfrak{F}(S)$ is contained in the
pseudo-Frobenius set $\mathrm{PF}(S)$. -/
theorem IsCSemigroup.frobeniusSet_subset_pseudoFrobeniusSet {p : ℕ}
    {C S : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup C S) :
    frobeniusSet C S ⊆ pseudoFrobeniusSet C S :=
  Papers.arxiv_2409_02299.frobeniusSet_subset_pseudoFrobeniusSet hS.le

/-- Without the inclusion `S ≤ C`, the set `frobeniusSet C S` need not be contained in
`pseudoFrobeniusSet C S`. -/
theorem exists_not_frobeniusSet_subset_pseudoFrobeniusSet :
    ∃ C S : AddSubmonoid (Fin 2 → ℕ), ¬ (frobeniusSet C S ⊆ pseudoFrobeniusSet C S) := by
  let C : AddSubmonoid (Fin 2 → ℕ) :=
    { carrier := {x : Fin 2 → ℕ | x 1 = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb ↦ by
        have ha' : a 1 = 0 := ha
        have hb' : b 1 = 0 := hb
        change a 1 + b 1 = 0
        omega }
  let S : AddSubmonoid (Fin 2 → ℕ) :=
    { carrier := {x : Fin 2 → ℕ | x 0 ≠ 1}
      zero_mem' := by decide
      add_mem' := fun {a b} ha hb ↦ by
        have ha' : a 0 ≠ 1 := ha
        have hb' : b 0 ≠ 1 := hb
        change a 0 + b 0 ≠ 1
        omega }
  refine ⟨C, S, fun hsub ↦ ?_⟩
  have hgap : gapSet C S = {![1, 0]} := by
    ext x
    rw [mem_gapSet_iff, Set.mem_singleton_iff, fin2_eq_iff]
    change (x 1 = 0 ∧ ¬ x 0 ≠ 1) ↔ x 0 = 1 ∧ x 1 = 0
    omega
  have hfrob : (![1, 0] : Fin 2 → ℕ) ∈ frobeniusSet C S := by
    rw [mem_frobeniusSet_iff, hgap]
    exact ⟨Set.mem_singleton _, fun y hy _ ↦ Set.mem_singleton_iff.mp hy⟩
  have hpf := mem_pseudoFrobeniusSet_iff.mp (hsub hfrob)
  have hsS : (![0, 1] : Fin 2 → ℕ) ∈ S := by
    change (![0, 1] : Fin 2 → ℕ) 0 ≠ 1
    simp
  have hs0 : (![0, 1] : Fin 2 → ℕ) ≠ 0 := by rw [fin2_ne_zero_iff]; simp
  have hsum : (![1, 0] : Fin 2 → ℕ) + (![0, 1] : Fin 2 → ℕ) ∈ S := hpf.2 ![0, 1] hsS hs0
  have h11 : (![1, 0] : Fin 2 → ℕ) + (![0, 1] : Fin 2 → ℕ) = ![1, 1] := by rw [fin2_eq_iff]; simp
  rw [h11] at hsum
  have hsum0 : (![1, 1] : Fin 2 → ℕ) 0 ≠ 1 := hsum
  simp at hsum0

end PseudoFrobenius

/-! ### Two-Dimensional Separating Semigroup for $\mathfrak{F}(S) \subsetneq \mathrm{PF}(S)$ -/

section ExampleOne

private lemma exampleOne_zero_mem :
    (0 : Fin 2 → ℕ) ∈ {x : Fin 2 → ℕ | x ∈ diagCone ∧ x ≠ ![1, 1] ∧ x ≠ ![2, 2]} := by
  refine ⟨diagCone.zero_mem, ?_, ?_⟩ <;> rw [fin2_ne_iff] <;> simp

private lemma exampleOne_add_mem {a b : Fin 2 → ℕ}
    (ha : a ∈ {x : Fin 2 → ℕ | x ∈ diagCone ∧ x ≠ ![1, 1] ∧ x ≠ ![2, 2]})
    (hb : b ∈ {x : Fin 2 → ℕ | x ∈ diagCone ∧ x ≠ ![1, 1] ∧ x ≠ ![2, 2]}) :
    a + b ∈ {x : Fin 2 → ℕ | x ∈ diagCone ∧ x ≠ ![1, 1] ∧ x ≠ ![2, 2]} := by
  obtain ⟨haC, ha11, ha22⟩ := ha
  obtain ⟨hbC, hb11, hb22⟩ := hb
  have ha_le : a 1 ≤ a 0 := mem_diagCone_iff.mp haC
  have hb_le : b 1 ≤ b 0 := mem_diagCone_iff.mp hbC
  rw [fin2_ne_iff] at ha11 ha22 hb11 hb22
  refine ⟨diagCone.add_mem haC hbC, ?_, ?_⟩ <;>
  · rw [fin2_ne_iff]
    simp only [Pi.add_apply]
    omega

/-- The additive submonoid $S = \mathcal{C} \setminus \{(1, 1), (2, 2)\}$ of `diagCone` in
`Fin 2 → ℕ`. -/
def exampleOneSemigroup : AddSubmonoid (Fin 2 → ℕ) where
  carrier := {x : Fin 2 → ℕ | x ∈ diagCone ∧ x ≠ ![1, 1] ∧ x ≠ ![2, 2]}
  zero_mem' := by exact exampleOne_zero_mem
  add_mem' ha hb := by exact exampleOne_add_mem ha hb

lemma exampleOneSemigroup_def :
    exampleOneSemigroup =
      { carrier := {x : Fin 2 → ℕ | x ∈ diagCone ∧ x ≠ ![1, 1] ∧ x ≠ ![2, 2]}
        zero_mem' := by exact exampleOne_zero_mem
        add_mem' := fun ha hb ↦ by exact exampleOne_add_mem ha hb } := rfl

@[simp, grind =]
lemma mem_exampleOneSemigroup_iff {x : Fin 2 → ℕ} :
    x ∈ exampleOneSemigroup ↔ x ∈ diagCone ∧ x ≠ ![1, 1] ∧ x ≠ ![2, 2] := Iff.rfl

/-- The gap set of `exampleOneSemigroup` inside `diagCone` is `{![1, 1], ![2, 2]}`. -/
theorem gapSet_exampleOneSemigroup :
    gapSet diagCone exampleOneSemigroup = {![1, 1], ![2, 2]} := by
  ext x
  rw [mem_gapSet_iff, mem_exampleOneSemigroup_iff, mem_diagCone_iff, fin2_ne_iff, fin2_ne_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff, fin2_eq_iff, fin2_eq_iff]
  omega

/-- `exampleOneSemigroup` is a `diagCone`-semigroup. -/
theorem isCSemigroup_exampleOneSemigroup : IsCSemigroup diagCone exampleOneSemigroup := by
  refine isCSemigroup_of_finite_gapSet isIntegerPolyhedralCone_diagCone
    (fun _ hx ↦ (mem_exampleOneSemigroup_iff.mp hx).1) ?_
  rw [gapSet_exampleOneSemigroup]
  exact ((Set.finite_singleton ![2, 2]).insert ![1, 1])

/-- The Frobenius set of `exampleOneSemigroup` relative to `diagCone` is `{![2, 2]}`. -/
theorem frobeniusSet_exampleOneSemigroup :
    frobeniusSet diagCone exampleOneSemigroup = {![2, 2]} := by
  ext x
  rw [mem_frobeniusSet_iff, gapSet_exampleOneSemigroup, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hxgap, hmax⟩
    rcases hxgap with rfl | h22
    · exfalso
      have h22_mem : (![2, 2] : Fin 2 → ℕ) ∈ ({![1, 1], ![2, 2]} : Set (Fin 2 → ℕ)) :=
        Set.mem_insert_of_mem _ rfl
      have hle : SemigroupLE diagCone ![1, 1] ![2, 2] :=
        semigroupLE_iff.mpr ⟨![1, 1], by simp, by rw [fin2_eq_iff]; simp⟩
      have heq := hmax ![2, 2] h22_mem hle
      rw [fin2_eq_iff] at heq
      norm_num at heq
    · exact Set.mem_singleton_iff.mp h22
  · rintro rfl
    refine ⟨Set.mem_insert_of_mem _ rfl, fun y hy hle ↦ ?_⟩
    obtain ⟨c, _, hc⟩ := semigroupLE_iff.mp hle
    have hc0 : 2 + c 0 = y 0 := by simpa using congrFun hc 0
    rcases hy with rfl | hy22
    · simp only [Matrix.cons_val_zero] at hc0
      omega
    · exact Set.mem_singleton_iff.mp hy22

/-- The pseudo-Frobenius set of `exampleOneSemigroup` relative to `diagCone` is
`{![1, 1], ![2, 2]}`. -/
theorem pseudoFrobeniusSet_exampleOneSemigroup :
    pseudoFrobeniusSet diagCone exampleOneSemigroup = {![1, 1], ![2, 2]} := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [← gapSet_exampleOneSemigroup]
    exact pseudoFrobeniusSet_subset_gapSet diagCone exampleOneSemigroup
  · intro a ha
    rw [mem_pseudoFrobeniusSet_iff, gapSet_exampleOneSemigroup]
    refine ⟨ha, fun s hs hs0 ↦ ?_⟩
    obtain ⟨hsC, hs11, hs22⟩ := mem_exampleOneSemigroup_iff.mp hs
    rw [mem_diagCone_iff] at hsC
    rw [fin2_ne_iff] at hs11 hs22
    rw [fin2_ne_zero_iff] at hs0
    rw [mem_exampleOneSemigroup_iff, mem_diagCone_iff, fin2_ne_iff, fin2_ne_iff]
    rcases ha with rfl | ha22
    · simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      omega
    · rw [Set.mem_singleton_iff.mp ha22]
      simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      omega

/-- The vector `(1, 1)` belongs to `pseudoFrobeniusSet diagCone exampleOneSemigroup`. -/
theorem mem_pseudoFrobeniusSet_exampleOne_one_one :
    ![1, 1] ∈ pseudoFrobeniusSet diagCone exampleOneSemigroup := by
  rw [pseudoFrobeniusSet_exampleOneSemigroup]
  exact Set.mem_insert _ _

/-- The vector `(1, 1)` does not belong to `frobeniusSet diagCone exampleOneSemigroup`. -/
theorem notMem_frobeniusSet_exampleOne_one_one :
    ![1, 1] ∉ frobeniusSet diagCone exampleOneSemigroup := by
  rw [frobeniusSet_exampleOneSemigroup, Set.mem_singleton_iff, fin2_eq_iff]
  norm_num

/-- Strict inclusion $\mathfrak{F}(S) \subsetneq \mathrm{PF}(S)$ witnessed by
`exampleOneSemigroup`. -/
theorem frobeniusSet_ssubset_pseudoFrobeniusSet_exampleOne :
    frobeniusSet diagCone exampleOneSemigroup ⊂
      pseudoFrobeniusSet diagCone exampleOneSemigroup :=
  ⟨isCSemigroup_exampleOneSemigroup.frobeniusSet_subset_pseudoFrobeniusSet,
    fun h ↦ notMem_frobeniusSet_exampleOne_one_one (h mem_pseudoFrobeniusSet_exampleOne_one_one)⟩

/-- The minimal system of generators of `exampleOneSemigroup` is
`{![1, 0], ![2, 1], ![3, 2], ![3, 3], ![4, 4], ![5, 5]}`. -/
theorem minimalGenerators_exampleOneSemigroup :
    minimalGenerators exampleOneSemigroup =
      {![1, 0], ![2, 1], ![3, 2], ![3, 3], ![4, 4], ![5, 5]} := by
  ext x
  rw [mem_minimalGenerators_iff]
  constructor
  · rintro ⟨hxS, hx0, hxirr⟩
    obtain ⟨hxC, hx11, hx22⟩ := mem_exampleOneSemigroup_iff.mp hxS
    rw [mem_diagCone_iff] at hxC
    rw [fin2_ne_iff] at hx11 hx22
    rw [fin2_ne_zero_iff] at hx0
    by_contra hxnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, fin2_eq_iff] at hxnot
    by_cases hd2 : x 1 + 2 ≤ x 0
    · let y : Fin 2 → ℕ := ![1, 0]
      let z : Fin 2 → ℕ := ![x 0 - 1, x 1]
      have hyS : y ∈ exampleOneSemigroup := by simp [y, mem_exampleOneSemigroup_iff]
      have hzS : z ∈ exampleOneSemigroup := by
        rw [mem_exampleOneSemigroup_iff, mem_diagCone_iff, fin2_ne_iff, fin2_ne_iff]
        simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
      have hyz : y + z = x := by ext i; fin_cases i <;> simp [y, z]; omega
      rcases hxirr y hyS z hzS hyz with hy0 | hz0
      · rw [fin2_eq_zero_iff] at hy0; simp [y] at hy0
      · rw [fin2_eq_zero_iff] at hz0
        simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one] at hz0; omega
    · have h3 : 3 ≤ x 1 := by omega
      let y : Fin 2 → ℕ := ![3, 3]
      let z : Fin 2 → ℕ := ![x 0 - 3, x 1 - 3]
      have hyS : y ∈ exampleOneSemigroup := by simp [y, mem_exampleOneSemigroup_iff]
      have hzS : z ∈ exampleOneSemigroup := by
        rw [mem_exampleOneSemigroup_iff, mem_diagCone_iff, fin2_ne_iff, fin2_ne_iff]
        simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
      have hyz : y + z = x := by ext i; fin_cases i <;> simp [y, z] <;> omega
      rcases hxirr y hyS z hzS hyz with hy0 | hz0
      · rw [fin2_eq_zero_iff] at hy0; simp [y] at hy0
      · rw [fin2_eq_zero_iff] at hz0
        simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one] at hz0; omega
  · intro hx
    have hx_coord :
        (x 0 = 1 ∧ x 1 = 0) ∨ (x 0 = 2 ∧ x 1 = 1) ∨ (x 0 = 3 ∧ x 1 = 2) ∨
          (x 0 = 3 ∧ x 1 = 3) ∨ (x 0 = 4 ∧ x 1 = 4) ∨ (x 0 = 5 ∧ x 1 = 5) := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, fin2_eq_iff] using hx
    refine ⟨?_, ?_, fun y hy z hz hyz ↦ ?_⟩
    · rw [mem_exampleOneSemigroup_iff, mem_diagCone_iff, fin2_ne_iff, fin2_ne_iff]
      omega
    · rw [fin2_ne_zero_iff]
      omega
    · obtain ⟨hyC, hy11, hy22⟩ := mem_exampleOneSemigroup_iff.mp hy
      obtain ⟨hzC, hz11, hz22⟩ := mem_exampleOneSemigroup_iff.mp hz
      rw [mem_diagCone_iff] at hyC hzC
      rw [fin2_ne_iff] at hy11 hy22 hz11 hz22
      have h0 : y 0 + z 0 = x 0 := congrFun hyz 0
      have h1 : y 1 + z 1 = x 1 := congrFun hyz 1
      rw [fin2_eq_zero_iff, fin2_eq_zero_iff]
      omega

/-- The embedding dimension of `exampleOneSemigroup` is `6`. -/
theorem cEmbeddingDimension_exampleOneSemigroup :
    cEmbeddingDimension exampleOneSemigroup = 6 := by
  rw [cEmbeddingDimension_def, minimalGenerators_exampleOneSemigroup]
  rw [Set.ncard_insert_of_notMem (by simp),
    Set.ncard_insert_of_notMem (by simp),
    Set.ncard_insert_of_notMem (by simp),
    Set.ncard_insert_of_notMem (by simp),
    Set.ncard_insert_of_notMem (by simp),
    Set.ncard_singleton]

end ExampleOne

/-! ### Apéry Set $\mathrm{Ap}(S, b)$ and $\mathfrak{F}(S) \subseteq \mathrm{Ap}(S, b) - b$ -/

section AperySet

/-- The Apéry set $\mathrm{Ap}(S, b)$ of an additive submonoid `S` relative to an ambient cone `C`
and an element `b : Fin p → ℕ`, consisting of all `a ∈ S` of the form `h + b` for some
`h ∈ gapSet C S`. -/
def cAperySet {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) (b : Fin p → ℕ) : Set (Fin p → ℕ) :=
  {a ∈ (S : Set (Fin p → ℕ)) | ∃ h ∈ gapSet C S, h + b = a}

lemma cAperySet_def {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) (b : Fin p → ℕ) :
    cAperySet C S b = {a ∈ (S : Set (Fin p → ℕ)) | ∃ h ∈ gapSet C S, h + b = a} := rfl

@[simp, grind =]
lemma mem_cAperySet_iff {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)} {b a : Fin p → ℕ} :
    a ∈ cAperySet C S b ↔ a ∈ S ∧ ∃ h ∈ gapSet C S, h + b = a := Iff.rfl

@[simp]
theorem cAperySet_self {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) (b : Fin p → ℕ) :
    cAperySet C C b = ∅ := by
  ext a; simp

/-- Integer-coordinate difference characterization of `cAperySet C S b`: an element `a` belongs to
`cAperySet C S b` if and only if `a ∈ S` and `natToInt p a - natToInt p b` lies in the image of
`gapSet C S` under `natToInt p`. -/
theorem mem_cAperySet_iff_sub_mem {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {b a : Fin p → ℕ} :
    a ∈ cAperySet C S b ↔
      a ∈ S ∧ natToInt p a - natToInt p b ∈ natToInt p '' gapSet C S := by
  rw [mem_cAperySet_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h, hh, by rw [map_add, add_sub_cancel_right]⟩
  · rintro ⟨h, hh, hsub⟩
    refine ⟨h, hh, natToInt_injective p ?_⟩
    rw [map_add, hsub, sub_add_cancel]

/-- Every element of `cAperySet C S b` has the form `h + b` for some `h ∈ gapSet C S`. -/
theorem cAperySet_subset_image_add {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) (b : Fin p → ℕ) :
    cAperySet C S b ⊆ (· + b) '' gapSet C S :=
  fun _ ⟨_, h, hh, hsum⟩ ↦ ⟨h, hh, hsum⟩

/-- For any `C`-semigroup `S` and `b : Fin p → ℕ`, the Apéry set `cAperySet C S b` is finite. -/
theorem IsCSemigroup.finite_cAperySet {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) (b : Fin p → ℕ) : (cAperySet C S b).Finite :=
  (hS.finite_gapSet.image (· + b)).subset (cAperySet_subset_image_add C S b)

/-- For any `C`-semigroup `S` and `b : Fin p → ℕ`, the cardinality of `cAperySet C S b` is at most
the cardinality of `gapSet C S`. -/
theorem IsCSemigroup.ncard_cAperySet_le_ncard_gapSet {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) (b : Fin p → ℕ) :
    (cAperySet C S b).ncard ≤ (gapSet C S).ncard :=
  (Set.ncard_le_ncard (cAperySet_subset_image_add C S b) (hS.finite_gapSet.image (· + b))).trans
    (Set.ncard_image_le hS.finite_gapSet)

/-- Subtracting `natToInt p b` in `Fin p → ℤ` maps `cAperySet C S b` into the integer-coordinate
image of `gapSet C S`. -/
theorem cAperySet_sub_subset_gapSet {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) (b : Fin p → ℕ) :
    (fun x ↦ x - natToInt p b) '' (natToInt p '' cAperySet C S b) ⊆
      natToInt p '' gapSet C S := by
  rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  exact (mem_cAperySet_iff_sub_mem.mp ha).2

/-- For any additive submonoid `S ≤ C`, Frobenius element `f ∈ frobeniusSet C S`, and nonzero
`b ∈ S`, the sum `f + b` belongs to `cAperySet C S b`. -/
theorem add_mem_cAperySet_of_mem_frobeniusSet {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {f b : Fin p → ℕ} (hSC : S ≤ C) (hf : f ∈ frobeniusSet C S) (hb : b ∈ S) (hb0 : b ≠ 0) :
    f + b ∈ cAperySet C S b :=
  ⟨(frobeniusSet_subset_pseudoFrobeniusSet hSC hf).2 b hb hb0, f,
    frobeniusSet_subset_gapSet C S hf, rfl⟩

/-- For any `C`-semigroup `S`, Frobenius element `f ∈ frobeniusSet C S`, and nonzero `b ∈ S`, the
sum `f + b` belongs to `cAperySet C S b`. -/
theorem IsCSemigroup.add_mem_cAperySet_of_mem_frobeniusSet {p : ℕ}
    {C S : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup C S) {f b : Fin p → ℕ}
    (hf : f ∈ frobeniusSet C S) (hb : b ∈ S) (hb0 : b ≠ 0) :
    f + b ∈ cAperySet C S b :=
  Papers.arxiv_2409_02299.add_mem_cAperySet_of_mem_frobeniusSet hS.le hf hb hb0

/-- For any `C`-semigroup `S` and nonzero `b ∈ S`, the integer-coordinate image of
`frobeniusSet C S` is contained in `cAperySet C S b - b`. -/
theorem IsCSemigroup.frobeniusSet_subset_cAperySet_sub {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) {b : Fin p → ℕ} (hb : b ∈ S) (hb0 : b ≠ 0) :
    natToInt p '' frobeniusSet C S ⊆
      (fun x ↦ x - natToInt p b) '' (natToInt p '' cAperySet C S b) := by
  rintro _ ⟨f, hf, rfl⟩
  refine ⟨natToInt p (f + b),
    ⟨f + b, hS.add_mem_cAperySet_of_mem_frobeniusSet hf hb hb0, rfl⟩, ?_⟩
  dsimp only
  rw [map_add, add_sub_cancel_right]

/-- Concrete benchmark: for `exampleOneSemigroup` and `b = ![1, 0]`, the Apéry set is
`{![2, 1], ![3, 2]}`. -/
theorem cAperySet_exampleOneSemigroup_one_zero :
    cAperySet diagCone exampleOneSemigroup ![1, 0] = {![2, 1], ![3, 2]} := by
  ext a
  rw [mem_cAperySet_iff, gapSet_exampleOneSemigroup]
  constructor
  · rintro ⟨_, h, hh, rfl⟩
    rcases hh with rfl | hh22
    · exact Set.mem_insert_iff.mpr (Or.inl (by rw [fin2_eq_iff]; simp))
    · rw [Set.mem_singleton_iff.mp hh22]
      exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (by rw [fin2_eq_iff]; simp)))
  · intro ha
    rcases ha with rfl | ha32
    · refine ⟨by simp [mem_exampleOneSemigroup_iff], ![1, 1],
        Set.mem_insert _ _, by rw [fin2_eq_iff]; simp⟩
    · rw [Set.mem_singleton_iff.mp ha32]
      refine ⟨by simp [mem_exampleOneSemigroup_iff], ![2, 2],
        Set.mem_insert_of_mem _ rfl, by rw [fin2_eq_iff]; simp⟩

end AperySet

/-! ### Term-Order Frobenius Elements $F(S)$ and Inclusion $F(S) \subseteq \mathfrak{F}(S)$ -/

section TermFrobenius

private structure PulledSyn (p : ℕ) : Type where
  ofFinsupp ::
  toFinsupp : Fin p →₀ ℕ

private def pulledSynEquiv (p : ℕ) : PulledSyn p ≃ (Fin p →₀ ℕ) where
  toFun := PulledSyn.toFinsupp
  invFun := PulledSyn.ofFinsupp
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def toTypeZeroMonomialOrder {p : ℕ} (m : MonomialOrder (Fin p)) :
    MonomialOrder.{0, 0} (Fin p) := by
  let φ : PulledSyn p ≃ m.syn := (pulledSynEquiv p).trans m.toSyn.toEquiv
  let _ : AddCommMonoid (PulledSyn p) := (pulledSynEquiv p).addCommMonoid
  let _ : LinearOrder (PulledSyn p) := LinearOrder.lift' φ φ.injective
  have hadd : ∀ x y : PulledSyn p, φ (x + y) = φ x + φ y := fun x y ↦
    m.toSyn.map_add x.toFinsupp y.toFinsupp
  let _ : IsOrderedAddMonoid (PulledSyn p) :=
    { add_le_add_left := fun a b hab c ↦ by
        have hab' : φ a ≤ φ b := hab
        change φ (a + c) ≤ φ (b + c)
        rw [hadd, hadd]
        exact add_le_add_left hab' (φ c) }
  let _ : WellFoundedLT (PulledSyn p) := StrictMono.wellFoundedLT (f := φ) fun _ _ h ↦ h
  exact
    { syn := PulledSyn p
      toSyn :=
        { toFun := PulledSyn.ofFinsupp
          invFun := PulledSyn.toFinsupp
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl }
      toSyn_monotone := fun _ _ hab ↦ m.toSyn_monotone hab }

private lemma toTypeZeroMonomialOrder_le_iff {p : ℕ} (m : MonomialOrder (Fin p))
    {a b : Fin p →₀ ℕ} :
    (toTypeZeroMonomialOrder m).toSyn a ≤ (toTypeZeroMonomialOrder m).toSyn b ↔
      m.toSyn a ≤ m.toSyn b := Iff.rfl

/-- The set $F(S)$ of term-order Frobenius elements of `S` relative to `C`, consisting of all gaps
`f ∈ gapSet C S` that maximize some `MonomialOrder (Fin p)` over `gapSet C S`. -/
def termFrobeniusSet {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) : Set (Fin p → ℕ) :=
  {f ∈ gapSet C S | ∃ m : MonomialOrder.{0, 0} (Fin p),
    ∀ h ∈ gapSet C S,
      m.toSyn (Finsupp.equivFunOnFinite.symm h) ≤ m.toSyn (Finsupp.equivFunOnFinite.symm f)}

lemma termFrobeniusSet_def {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) :
    termFrobeniusSet C S =
      {f ∈ gapSet C S | ∃ m : MonomialOrder.{0, 0} (Fin p),
        ∀ h ∈ gapSet C S,
          m.toSyn (Finsupp.equivFunOnFinite.symm h) ≤
            m.toSyn (Finsupp.equivFunOnFinite.symm f)} := rfl

@[simp, grind =]
lemma mem_termFrobeniusSet_iff {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)} {f : Fin p → ℕ} :
    f ∈ termFrobeniusSet C S ↔
      f ∈ gapSet C S ∧ ∃ m : MonomialOrder.{0, 0} (Fin p),
        ∀ h ∈ gapSet C S,
          m.toSyn (Finsupp.equivFunOnFinite.symm h) ≤
            m.toSyn (Finsupp.equivFunOnFinite.symm f) := Iff.rfl

/-- Universe-polymorphic membership introduction for `termFrobeniusSet`: any `MonomialOrder (Fin p)`
whose synonym type lives in an arbitrary universe witnesses membership in `termFrobeniusSet C S`. -/
theorem mem_termFrobeniusSet_of_monomialOrder {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {f : Fin p → ℕ} (hf : f ∈ gapSet C S) (m : MonomialOrder (Fin p))
    (hmax : ∀ h ∈ gapSet C S,
      m.toSyn (Finsupp.equivFunOnFinite.symm h) ≤ m.toSyn (Finsupp.equivFunOnFinite.symm f)) :
    f ∈ termFrobeniusSet C S :=
  ⟨hf, toTypeZeroMonomialOrder m, fun h hh ↦ (toTypeZeroMonomialOrder_le_iff m).mpr (hmax h hh)⟩

/-- Every term-order Frobenius element of `S` in `C` belongs to `gapSet C S`. -/
theorem termFrobeniusSet_subset_gapSet {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) :
    termFrobeniusSet C S ⊆ gapSet C S := fun _ hf ↦ hf.1

/-- For any `C`-semigroup `S`, the set `termFrobeniusSet C S` is finite. -/
theorem IsCSemigroup.finite_termFrobeniusSet {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) : (termFrobeniusSet C S).Finite :=
  hS.finite_gapSet.subset (termFrobeniusSet_subset_gapSet C S)

@[simp]
theorem termFrobeniusSet_self {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) :
    termFrobeniusSet C C = ∅ :=
  Set.eq_empty_of_subset (termFrobeniusSet_subset_gapSet C C) (gapSet_self C)

/-- Positive-weight hyperplane characterization of `termFrobeniusSet` for a `C`-semigroup: a gap
`f ∈ gapSet C S` belongs to `termFrobeniusSet C S` if and only if there exists a strictly positive
integral weight vector `w : Fin p → ℕ` strictly maximized at `f` over `gapSet C S`. -/
theorem IsCSemigroup.mem_termFrobeniusSet_iff_exists_pos_weight {p : ℕ}
    {C S : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup C S) {f : Fin p → ℕ} :
    f ∈ termFrobeniusSet C S ↔
      f ∈ gapSet C S ∧ ∃ w : Fin p → ℕ, (∀ i, 0 < w i) ∧
        ∀ h ∈ gapSet C S, h ≠ f → ∑ i, h i * w i < ∑ i, f i * w i := by
  constructor
  · rintro ⟨hfgap, m, hmax⟩
    let T : Set (Fin p → ℕ) := {h ∈ gapSet C S | h ≠ f}
    have hT_fin : T.Finite := hS.finite_gapSet.subset fun _ hh ↦ hh.1
    let _ : Finite T := hT_fin.to_subtype
    have hlt : ∀ x : T,
        m.toSyn (Finsupp.equivFunOnFinite.symm x.1) <
          m.toSyn (Finsupp.equivFunOnFinite.symm f) := by
      intro x
      refine lt_of_le_of_ne (hmax x.1 x.2.1) fun heq ↦ ?_
      exact x.2.2 (Finsupp.equivFunOnFinite.symm.injective (m.toSyn.injective heq))
    obtain ⟨w, hw_pos, hw_lt⟩ := m.exists_pos_weight_lt
      (a := fun x : T ↦ Finsupp.equivFunOnFinite.symm x.1)
      (b := fun _ : T ↦ Finsupp.equivFunOnFinite.symm f) hlt
    refine ⟨hfgap, w, hw_pos, fun h hh hne ↦ ?_⟩
    simpa [Finsupp.weight_eq_sum] using hw_lt ⟨h, hh, hne⟩
  · rintro ⟨hfgap, w, -, hw_lt⟩
    let m : MonomialOrder.{0, 0} (Fin p) :=
      (MonomialOrder.lex : MonomialOrder.{0, 0} (Fin p)).weightRefinement w
    refine ⟨hfgap, m, fun h hh ↦ ?_⟩
    by_cases hne : h = f
    · subst hne; exact le_rfl
    · refine le_of_lt (MonomialOrder.weightRefinement_lt_of_weight_lt _ w ?_)
      simpa [Finsupp.weight_eq_sum] using hw_lt h hh hne

/-- For all additive submonoids `C` and `S` of `Fin p → ℕ`, every term-order Frobenius element in
`termFrobeniusSet C S` belongs to `frobeniusSet C S`. -/
theorem termFrobeniusSet_subset_frobeniusSet {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) :
    termFrobeniusSet C S ⊆ frobeniusSet C S := by
  rintro f ⟨hfgap, m, hmax⟩
  refine mem_frobeniusSet_iff.mpr ⟨hfgap, fun y hy hle ↦ ?_⟩
  obtain ⟨c, _, rfl⟩ := semigroupLE_iff.mp hle
  have hy_le :
      m.toSyn (Finsupp.equivFunOnFinite.symm f) + m.toSyn (Finsupp.equivFunOnFinite.symm c) ≤
        m.toSyn (Finsupp.equivFunOnFinite.symm f) + 0 := by
    rw [add_zero, ← map_add, ← equivFunOnFinite_symm_add]
    exact hmax (f + c) hy
  have hc_le : m.toSyn (Finsupp.equivFunOnFinite.symm c) ≤ 0 := le_of_add_le_add_left hy_le
  have hc_syn_zero : m.toSyn (Finsupp.equivFunOnFinite.symm c) = 0 := m.eq_zero_iff.mpr hc_le
  have hc_zero : c = 0 :=
    equivFunOnFinite_symm_eq_zero_iff.mp
      ((m.toSyn_eq_zero_iff (Finsupp.equivFunOnFinite.symm c)).mp hc_syn_zero)
  rw [hc_zero, add_zero]

/-- For every `C`-semigroup `S`, the term-order Frobenius set $F(S)$ is contained in the
induced-order Frobenius set $\mathfrak{F}(S)$. -/
theorem IsCSemigroup.termFrobeniusSet_subset_frobeniusSet {p : ℕ}
    {C S : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup C S) :
    termFrobeniusSet C S ⊆ frobeniusSet C S := by
  intro f hf
  obtain ⟨hfgap, w, -, hw_lt⟩ := hS.mem_termFrobeniusSet_iff_exists_pos_weight.mp hf
  refine mem_frobeniusSet_iff.mpr ⟨hfgap, fun y hy hle ↦ ?_⟩
  obtain ⟨c, _, rfl⟩ := semigroupLE_iff.mp hle
  by_contra hne
  have hlt : ∑ i, (f i + c i) * w i < ∑ i, f i * w i := hw_lt (f + c) hy hne
  have hle_sum : ∑ i, f i * w i ≤ ∑ i, (f i + c i) * w i :=
    Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right (w i) (Nat.le_add_right (f i) (c i))
  omega

end TermFrobenius

/-! ### Two-Dimensional Separating Semigroup for $F(S) \subsetneq \mathfrak{F}(S)$ -/

section ExampleTwo

/-- The seven-element gap set `{(1, 0), (1, 1), (2, 0), (2, 2), (3, 0), (3, 1), (4, 0)}` inside
`diagCone`. -/
def exampleTwoGaps : Set (Fin 2 → ℕ) :=
  {![1, 0], ![1, 1], ![2, 0], ![2, 2], ![3, 0], ![3, 1], ![4, 0]}

lemma exampleTwoGaps_def :
    exampleTwoGaps = {![1, 0], ![1, 1], ![2, 0], ![2, 2], ![3, 0], ![3, 1], ![4, 0]} := rfl

@[simp, grind =]
lemma mem_exampleTwoGaps_iff {x : Fin 2 → ℕ} :
    x ∈ exampleTwoGaps ↔
      x = ![1, 0] ∨ x = ![1, 1] ∨ x = ![2, 0] ∨ x = ![2, 2] ∨ x = ![3, 0] ∨
        x = ![3, 1] ∨ x = ![4, 0] := by
  simp [exampleTwoGaps]

private lemma mem_exampleTwoGaps_coord_iff {x : Fin 2 → ℕ} :
    x ∈ exampleTwoGaps ↔
      (x 0 = 1 ∧ x 1 = 0) ∨ (x 0 = 1 ∧ x 1 = 1) ∨ (x 0 = 2 ∧ x 1 = 0) ∨
        (x 0 = 2 ∧ x 1 = 2) ∨ (x 0 = 3 ∧ x 1 = 0) ∨ (x 0 = 3 ∧ x 1 = 1) ∨
        (x 0 = 4 ∧ x 1 = 0) := by
  simp only [mem_exampleTwoGaps_iff, fin2_eq_iff]

private lemma exampleTwo_zero_mem :
    (0 : Fin 2 → ℕ) ∈ {x : Fin 2 → ℕ | x ∈ diagCone ∧ x ∉ exampleTwoGaps} :=
  ⟨diagCone.zero_mem, by rw [mem_exampleTwoGaps_coord_iff]; simp⟩

private lemma exampleTwo_add_mem {a b : Fin 2 → ℕ}
    (ha : a ∈ {x : Fin 2 → ℕ | x ∈ diagCone ∧ x ∉ exampleTwoGaps})
    (hb : b ∈ {x : Fin 2 → ℕ | x ∈ diagCone ∧ x ∉ exampleTwoGaps}) :
    a + b ∈ {x : Fin 2 → ℕ | x ∈ diagCone ∧ x ∉ exampleTwoGaps} := by
  obtain ⟨haC, hag⟩ := ha
  obtain ⟨hbC, hbg⟩ := hb
  have ha_le : a 1 ≤ a 0 := mem_diagCone_iff.mp haC
  have hb_le : b 1 ≤ b 0 := mem_diagCone_iff.mp hbC
  rw [mem_exampleTwoGaps_coord_iff] at hag hbg
  refine ⟨diagCone.add_mem haC hbC, ?_⟩
  rw [mem_exampleTwoGaps_coord_iff]
  simp only [Pi.add_apply]
  omega

/-- The additive submonoid $S = \mathcal{C} \setminus \mathrm{exampleTwoGaps}$ of `diagCone` in
`Fin 2 → ℕ`. -/
def exampleTwoSemigroup : AddSubmonoid (Fin 2 → ℕ) where
  carrier := {x : Fin 2 → ℕ | x ∈ diagCone ∧ x ∉ exampleTwoGaps}
  zero_mem' := by exact exampleTwo_zero_mem
  add_mem' ha hb := by exact exampleTwo_add_mem ha hb

lemma exampleTwoSemigroup_def :
    exampleTwoSemigroup =
      { carrier := {x : Fin 2 → ℕ | x ∈ diagCone ∧ x ∉ exampleTwoGaps}
        zero_mem' := by exact exampleTwo_zero_mem
        add_mem' := fun ha hb ↦ by exact exampleTwo_add_mem ha hb } := rfl

@[simp, grind =]
lemma mem_exampleTwoSemigroup_iff {x : Fin 2 → ℕ} :
    x ∈ exampleTwoSemigroup ↔ x ∈ diagCone ∧ x ∉ exampleTwoGaps := Iff.rfl

/-- The gap set of `exampleTwoSemigroup` inside `diagCone` is `exampleTwoGaps`. -/
theorem gapSet_exampleTwoSemigroup :
    gapSet diagCone exampleTwoSemigroup = exampleTwoGaps := by
  ext x
  rw [mem_gapSet_iff, mem_exampleTwoSemigroup_iff, mem_diagCone_iff, mem_exampleTwoGaps_coord_iff]
  omega

/-- `exampleTwoSemigroup` is a `diagCone`-semigroup. -/
theorem isCSemigroup_exampleTwoSemigroup : IsCSemigroup diagCone exampleTwoSemigroup := by
  refine isCSemigroup_of_finite_gapSet isIntegerPolyhedralCone_diagCone
    (fun _ hx ↦ (mem_exampleTwoSemigroup_iff.mp hx).1) ?_
  rw [gapSet_exampleTwoSemigroup, exampleTwoGaps_def]
  exact (((((((Set.finite_singleton ![4, 0]).insert ![3, 1]).insert ![3, 0]).insert ![2, 2]).insert
    ![2, 0]).insert ![1, 1]).insert ![1, 0])

/-- The Frobenius set of `exampleTwoSemigroup` relative to `diagCone` is
`{![2, 2], ![3, 1], ![4, 0]}`. -/
theorem frobeniusSet_exampleTwoSemigroup :
    frobeniusSet diagCone exampleTwoSemigroup = {![2, 2], ![3, 1], ![4, 0]} := by
  ext x
  rw [mem_frobeniusSet_iff, gapSet_exampleTwoSemigroup]
  constructor
  · rintro ⟨hxgap, hmax⟩
    rw [mem_exampleTwoGaps_iff] at hxgap
    rcases hxgap with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      have heq := hmax ![4, 0] (by simp)
        (semigroupLE_iff.mpr ⟨![3, 0], by simp, by rw [fin2_eq_iff]; simp⟩)
      rw [fin2_eq_iff] at heq; norm_num at heq
    · exfalso
      have heq := hmax ![2, 2] (by simp)
        (semigroupLE_iff.mpr ⟨![1, 1], by simp, by rw [fin2_eq_iff]; simp⟩)
      rw [fin2_eq_iff] at heq; norm_num at heq
    · exfalso
      have heq := hmax ![4, 0] (by simp)
        (semigroupLE_iff.mpr ⟨![2, 0], by simp, by rw [fin2_eq_iff]; simp⟩)
      rw [fin2_eq_iff] at heq; norm_num at heq
    · simp
    · exfalso
      have heq := hmax ![4, 0] (by simp)
        (semigroupLE_iff.mpr ⟨![1, 0], by simp, by rw [fin2_eq_iff]; simp⟩)
      rw [fin2_eq_iff] at heq; norm_num at heq
    · simp
    · simp
  · intro hx
    have hx_cases : x = ![2, 2] ∨ x = ![3, 1] ∨ x = ![4, 0] := by simpa using hx
    refine ⟨?_, fun y hy hle ↦ ?_⟩
    · rcases hx_cases with rfl | rfl | rfl <;> simp
    · obtain ⟨c, hcC, hsum⟩ := semigroupLE_iff.mp hle
      have hc_le : c 1 ≤ c 0 := mem_diagCone_iff.mp hcC
      have h0 : x 0 + c 0 = y 0 := congrFun hsum 0
      have h1 : x 1 + c 1 = y 1 := congrFun hsum 1
      rw [mem_exampleTwoGaps_coord_iff] at hy
      have hx_coord : (x 0 = 2 ∧ x 1 = 2) ∨ (x 0 = 3 ∧ x 1 = 1) ∨ (x 0 = 4 ∧ x 1 = 0) := by
        simpa only [fin2_eq_iff] using hx_cases
      ext i
      fin_cases i <;> simp <;> omega

/-- The gap `(3, 0)` does not belong to `frobeniusSet diagCone exampleTwoSemigroup`, because
`(4, 0)` is a gap of `exampleTwoSemigroup` satisfying `SemigroupLE diagCone ![3, 0] ![4, 0]`. -/
theorem notMem_frobeniusSet_exampleTwo_three_zero :
    ![3, 0] ∉ frobeniusSet diagCone exampleTwoSemigroup := by
  intro h30
  obtain ⟨-, hmax⟩ := mem_frobeniusSet_iff.mp h30
  have h40_gap : (![4, 0] : Fin 2 → ℕ) ∈ gapSet diagCone exampleTwoSemigroup := by
    rw [gapSet_exampleTwoSemigroup]; simp
  have hle : SemigroupLE diagCone ![3, 0] ![4, 0] :=
    semigroupLE_iff.mpr ⟨![1, 0], by simp, by rw [fin2_eq_iff]; simp⟩
  have heq : (![4, 0] : Fin 2 → ℕ) = ![3, 0] := hmax ![4, 0] h40_gap hle
  rw [fin2_eq_iff] at heq; norm_num at heq

/-- The gap `(3, 1)` belongs to `frobeniusSet diagCone exampleTwoSemigroup`. -/
theorem mem_frobeniusSet_exampleTwo_three_one :
    ![3, 1] ∈ frobeniusSet diagCone exampleTwoSemigroup := by
  rw [frobeniusSet_exampleTwoSemigroup]; simp

/-- The gap `(3, 1)` does not belong to `termFrobeniusSet diagCone exampleTwoSemigroup`, because
`(2, 2) + (4, 0) = (3, 1) + (3, 1)` prevents `(3, 1)` from maximizing any additive total order on
`gapSet diagCone exampleTwoSemigroup`. -/
theorem notMem_termFrobeniusSet_exampleTwo_three_one :
    ![3, 1] ∉ termFrobeniusSet diagCone exampleTwoSemigroup := by
  rintro ⟨-, m, hmax⟩
  let e : (Fin 2 → ℕ) ≃ (Fin 2 →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  have h22_gap : (![2, 2] : Fin 2 → ℕ) ∈ gapSet diagCone exampleTwoSemigroup := by
    rw [gapSet_exampleTwoSemigroup]; simp
  have h40_gap : (![4, 0] : Fin 2 → ℕ) ∈ gapSet diagCone exampleTwoSemigroup := by
    rw [gapSet_exampleTwoSemigroup]; simp
  have h22_lt : m.toSyn (e ![2, 2]) < m.toSyn (e ![3, 1]) := by
    refine lt_of_le_of_ne (hmax ![2, 2] h22_gap) fun heq ↦ ?_
    have hvec : (![2, 2] : Fin 2 → ℕ) = ![3, 1] := e.injective (m.toSyn.injective heq)
    rw [fin2_eq_iff] at hvec; norm_num at hvec
  have h40_le : m.toSyn (e ![4, 0]) ≤ m.toSyn (e ![3, 1]) := hmax ![4, 0] h40_gap
  have hsum_lt :
      m.toSyn (e ![2, 2]) + m.toSyn (e ![4, 0]) <
        m.toSyn (e ![3, 1]) + m.toSyn (e ![3, 1]) :=
    add_lt_add_of_lt_of_le h22_lt h40_le
  have hsum_eq : (![2, 2] : Fin 2 → ℕ) + ![4, 0] = ![3, 1] + ![3, 1] := by
    ext i; fin_cases i <;> rfl
  rw [← map_add, ← equivFunOnFinite_symm_add, hsum_eq, equivFunOnFinite_symm_add, map_add]
    at hsum_lt
  exact lt_irrefl _ hsum_lt

/-- The gap `(2, 2)` belongs to `termFrobeniusSet diagCone exampleTwoSemigroup`, witnessed by a
monomial order comparing the second coordinate first. -/
theorem mem_termFrobeniusSet_exampleTwo_two_two :
    ![2, 2] ∈ termFrobeniusSet diagCone exampleTwoSemigroup := by
  let m : MonomialOrder.{0, 0} (Fin 2) :=
    (MonomialOrder.lex : MonomialOrder.{0, 0} (Fin 2)).weightRefinement (Pi.single 1 1)
  have hgap : (![2, 2] : Fin 2 → ℕ) ∈ gapSet diagCone exampleTwoSemigroup := by
    rw [gapSet_exampleTwoSemigroup]; simp
  refine ⟨hgap, m, fun h hh ↦ ?_⟩
  rw [gapSet_exampleTwoSemigroup, mem_exampleTwoGaps_iff] at hh
  by_cases hne : h = ![2, 2]
  · subst hne; exact le_rfl
  · refine le_of_lt (MonomialOrder.weightRefinement_lt_of_weight_lt _ (Pi.single 1 1) ?_)
    rw [Finsupp.weight_single_one_apply, Finsupp.weight_single_one_apply]
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | simp

/-- The gap `(4, 0)` belongs to `termFrobeniusSet diagCone exampleTwoSemigroup`, witnessed by a
monomial order comparing the first coordinate first. -/
theorem mem_termFrobeniusSet_exampleTwo_four_zero :
    ![4, 0] ∈ termFrobeniusSet diagCone exampleTwoSemigroup := by
  let m : MonomialOrder.{0, 0} (Fin 2) :=
    (MonomialOrder.lex : MonomialOrder.{0, 0} (Fin 2)).weightRefinement (Pi.single 0 1)
  have hgap : (![4, 0] : Fin 2 → ℕ) ∈ gapSet diagCone exampleTwoSemigroup := by
    rw [gapSet_exampleTwoSemigroup]; simp
  refine ⟨hgap, m, fun h hh ↦ ?_⟩
  rw [gapSet_exampleTwoSemigroup, mem_exampleTwoGaps_iff] at hh
  by_cases hne : h = ![4, 0]
  · subst hne; exact le_rfl
  · refine le_of_lt (MonomialOrder.weightRefinement_lt_of_weight_lt _ (Pi.single 0 1) ?_)
    rw [Finsupp.weight_single_one_apply, Finsupp.weight_single_one_apply]
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | simp

/-- Exact evaluation of `termFrobeniusSet` on `exampleTwoSemigroup`:
`termFrobeniusSet diagCone exampleTwoSemigroup = {![2, 2], ![4, 0]}`. -/
theorem termFrobeniusSet_exampleTwoSemigroup :
    termFrobeniusSet diagCone exampleTwoSemigroup = {![2, 2], ![4, 0]} := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    have hxf : x ∈ frobeniusSet diagCone exampleTwoSemigroup :=
      termFrobeniusSet_subset_frobeniusSet diagCone exampleTwoSemigroup hx
    rw [frobeniusSet_exampleTwoSemigroup] at hxf
    rcases hxf with rfl | rfl | h40
    · exact Set.mem_insert _ _
    · exact (notMem_termFrobeniusSet_exampleTwo_three_one hx).elim
    · exact Set.mem_insert_of_mem _ h40
  · intro x hx
    rcases hx with rfl | h40
    · exact mem_termFrobeniusSet_exampleTwo_two_two
    · exact Set.mem_singleton_iff.mp h40 ▸ mem_termFrobeniusSet_exampleTwo_four_zero

/-- Strict inclusion $F(S) \subsetneq \mathfrak{F}(S)$ witnessed by `exampleTwoSemigroup`. -/
theorem termFrobeniusSet_ssubset_frobeniusSet_exampleTwo :
    termFrobeniusSet diagCone exampleTwoSemigroup ⊂
      frobeniusSet diagCone exampleTwoSemigroup :=
  ⟨isCSemigroup_exampleTwoSemigroup.termFrobeniusSet_subset_frobeniusSet,
    fun h ↦ notMem_termFrobeniusSet_exampleTwo_three_one (h mem_frobeniusSet_exampleTwo_three_one)⟩

/-- Inequality $F(S) \neq \mathfrak{F}(S)$ witnessed by `exampleTwoSemigroup`. -/
theorem termFrobeniusSet_ne_frobeniusSet_exampleTwo :
    termFrobeniusSet diagCone exampleTwoSemigroup ≠
      frobeniusSet diagCone exampleTwoSemigroup :=
  termFrobeniusSet_ssubset_frobeniusSet_exampleTwo.ne

end ExampleTwo

end Papers.arxiv_2409_02299
