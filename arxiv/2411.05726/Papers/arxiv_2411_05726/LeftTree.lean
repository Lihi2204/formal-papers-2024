module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Testart, "Generating trees growing
   on the left for pattern-avoiding inversion sequences", arXiv:2411.05726,
   https://arxiv.org/abs/2411.05726, DOI: https://doi.org/10.46298/dmtcs.14716. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05726.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic.FinCases

/-!
# Generating Trees for Inversion Sequences Growing on the Left

Formalization of the generating-tree framework and the left-growing generating tree for all
inversion sequences from Section 2 of Benjamin Testart, *Generating trees growing on the left for
pattern-avoiding inversion sequences* (`arXiv:2411.05726`, DMTCS 27:1, 2025), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Succession rules and generating trees**:
   A succession rule `SuccessionRule L` consists of a root axiom label and a child-label multiset
   production map. `levelMultiset Ω n` computes the multiset of labels at depth `n`, and
   `IsGeneratingTree Ω Obj root parent label` specifies a graded family of finite sets realizing
   `Ω` without assuming decidable equality on `Obj`. We prove equivalence with the finset-filter
   formulation when `[∀ n, DecidableEq (Obj n)]`, and deduce `isGeneratingTree_map_univ` and
   `isGeneratingTree_card_label`.
2. **Left-growing parent and child maps**:
   The parent map `leftParent` deletes the leading `0` and decrements every positive entry by `1`.
   For `Z ⊆ zeros σ`, `leftChild σ Z hZ` increments every positive entry and every zero in `Z`,
   and prepends `0`. We establish the inverse relation `leftParent_leftChild`, injectivity
   `leftChild_inj`, the parent-child decomposition equivalence `leftParentChildEquiv`, and the
   $2^{|\mathrm{Zeros}(\sigma)|}$ child count `card_leftChildren_eq`.
3. **The succession rule `Ω_Left` and Section 2 examples**:
   We define `omegaLeft`, prove `card_zeros_leftChild` and `isGeneratingTree_omegaLeft`, and
   verify the concrete examples from Section 2 (`(0,1,1,3,0,2,5)` children, Figure `GT_left`
   levels `0`–`3`, and `(0,0,2,1)` having parent `(0,1,0)`).

## Main declarations

- `Papers.arxiv_2411_05726.SuccessionRule`, `Papers.arxiv_2411_05726.levelMultiset`,
  `Papers.arxiv_2411_05726.IsGeneratingTree`,
  `Papers.arxiv_2411_05726.isGeneratingTree_iff_filter`,
  `Papers.arxiv_2411_05726.isGeneratingTree_map_univ`,
  `Papers.arxiv_2411_05726.isGeneratingTree_card_label`: succession rules and generating trees.
- `Papers.arxiv_2411_05726.leftParent`, `Papers.arxiv_2411_05726.leftChild`,
  `Papers.arxiv_2411_05726.leftParent_leftChild`, `Papers.arxiv_2411_05726.leftChild_inj`,
  `Papers.arxiv_2411_05726.leftParentChildEquiv`,
  `Papers.arxiv_2411_05726.card_leftChildren_eq`: left-growing parent and child operations.
- `Papers.arxiv_2411_05726.omegaLeft`, `Papers.arxiv_2411_05726.card_zeros_leftChild`,
  `Papers.arxiv_2411_05726.isGeneratingTree_omegaLeft`: succession rule $\Omega_{\mathrm{Left}}$.
- `Papers.arxiv_2411_05726.example_seq_0113025_children`,
  `Papers.arxiv_2411_05726.example_GT_left_levels`,
  `Papers.arxiv_2411_05726.example_leftParent_0021`: Section 2 and Figure `GT_left` examples.

## Source correspondence

Corresponds to `main.tex` (Section 2, lines 91–138) and
`GT_left.tex`:
- Section 2 (succession rules and generating trees): `SuccessionRule`, `levelMultiset`,
  `IsGeneratingTree`, `isGeneratingTree_iff_filter`, `isGeneratingTree_map_univ`,
  `isGeneratingTree_card_label`.
- Section 2 (`\child` and `2^{|\Zeros(\sigma)|}` children): `leftParent`, `leftChild`,
  `leftParent_leftChild`, `leftChild_inj`, `leftParentChildEquiv`, `card_leftChildren_eq`.
- Section 2, `(0,1,1,3,0,2,5)` children: `example_seq_0113025_children`.
- Section 2 (`\Omega_{\text{Left}}`) and Figure `\ref{GT_left}` (`GT_left.tex`): `omegaLeft`,
  `card_zeros_leftChild`, `isGeneratingTree_omegaLeft`, `example_GT_left_levels`.
- Section 2, `(0,0,2,1)` parent `(0,1,0)`: `example_leftParent_0021`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_05726

open Finset

/-! ### 1. Succession rules and generating trees -/

section SuccessionRules

/-- A succession rule `Ω` on a label type `L`, given by an axiom `axiomLabel : L` for the root
and a multiset `children ℓ : Multiset L` of child labels for each label `ℓ`. -/
structure SuccessionRule (L : Type*) where
  /-- The label of the root node. -/
  axiomLabel : L
  /-- The multiset of child labels produced by a node of label `ℓ`. -/
  children : L → Multiset L

/-- The multiset of labels at depth `n` generated by a succession rule `Ω`. -/
def levelMultiset {L : Type*} (Ω : SuccessionRule L) : ℕ → Multiset L
  | 0 => {Ω.axiomLabel}
  | n + 1 => (levelMultiset Ω n).bind Ω.children

/-- The level-`0` multiset of `Ω` is the singleton `{Ω.axiomLabel}`. -/
@[simp]
theorem levelMultiset_zero {L : Type*} (Ω : SuccessionRule L) :
    levelMultiset Ω 0 = {Ω.axiomLabel} := by rfl

/-- The level-`(n + 1)` multiset of `Ω` binds `Ω.children` over level `n`. -/
@[simp]
theorem levelMultiset_succ {L : Type*} (Ω : SuccessionRule L) (n : ℕ) :
    levelMultiset Ω (n + 1) = (levelMultiset Ω n).bind Ω.children := by rfl

/-- A graded family of finite sets `Obj n` with a `parent : Obj (n + 1) → Obj n` map and label
function `label : Obj n → L` is isomorphic as a generating tree to the succession rule `Ω`. -/
def IsGeneratingTree {L : Type*} [DecidableEq L] (Ω : SuccessionRule L) (Obj : ℕ → Type*)
    (root : Obj 0) (parent : ∀ {n : ℕ}, Obj (n + 1) → Obj n)
    (label : ∀ {n : ℕ}, Obj n → L) : Prop :=
  (∀ x : Obj 0, x = root) ∧
    label root = Ω.axiomLabel ∧
    ∀ {n : ℕ} (x : Obj n) (ℓ : L),
      Nat.card {y : Obj (n + 1) // parent y = x ∧ label y = ℓ} =
        (Ω.children (label x)).count ℓ

/-- Definitional characterization of `IsGeneratingTree`. -/
theorem isGeneratingTree_iff {L : Type*} [DecidableEq L] (Ω : SuccessionRule L)
    (Obj : ℕ → Type*) (root : Obj 0)
    (parent : ∀ {n : ℕ}, Obj (n + 1) → Obj n) (label : ∀ {n : ℕ}, Obj n → L) :
    IsGeneratingTree Ω Obj root parent label ↔
      (∀ x : Obj 0, x = root) ∧
        label root = Ω.axiomLabel ∧
        ∀ {n : ℕ} (x : Obj n) (ℓ : L),
          Nat.card {y : Obj (n + 1) // parent y = x ∧ label y = ℓ} =
            (Ω.children (label x)).count ℓ := by
  rfl

/-- When each level `Obj n` has decidable equality, `IsGeneratingTree` is equivalent to the
multiset of child labels over each fiber `parent y = x` equaling `Ω.children (label x)`. -/
theorem isGeneratingTree_iff_filter {L : Type*} [DecidableEq L] (Ω : SuccessionRule L)
    (Obj : ℕ → Type*) [∀ n, Fintype (Obj n)] [∀ n, DecidableEq (Obj n)] (root : Obj 0)
    (parent : ∀ {n : ℕ}, Obj (n + 1) → Obj n) (label : ∀ {n : ℕ}, Obj n → L) :
    IsGeneratingTree Ω Obj root parent label ↔
      (∀ x : Obj 0, x = root) ∧
        label root = Ω.axiomLabel ∧
        ∀ {n : ℕ} (x : Obj n),
          ((Finset.univ.filter fun y : Obj (n + 1) ↦ parent y = x).val.map label) =
            Ω.children (label x) := by
  rw [isGeneratingTree_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hcount : ∀ {n : ℕ} (x : Obj n) (ℓ : L),
      (((Finset.univ.filter fun y : Obj (n + 1) ↦ parent y = x).val.map label).count ℓ) =
        Nat.card {y : Obj (n + 1) // parent y = x ∧ label y = ℓ} := by
    intro n x ℓ
    let s : Finset (Obj (n + 1)) :=
      Finset.univ.filter fun y : Obj (n + 1) ↦ parent y = x ∧ label y = ℓ
    have hsub : Nat.card {y : Obj (n + 1) // parent y = x ∧ label y = ℓ} = s.card :=
      Nat.subtype_card s fun y ↦ by simp [s]
    have hfilt :
        ((Finset.univ.filter fun y : Obj (n + 1) ↦ parent y = x).val.filter
          fun y ↦ ℓ = label y) = s.val := by
      rw [← Finset.filter_val]
      congr 1
      ext y
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun _ ↦ eq_comm
    rw [Multiset.count_map, hfilt, hsub, Finset.card_def]
  constructor
  · intro h n x
    ext ℓ
    rw [hcount x ℓ]
    exact h x ℓ
  · intro h n x ℓ
    rw [← hcount x ℓ, h x]

/-- In any generating tree described by `Ω`, the multiset of labels at level `n` equals
`levelMultiset Ω n`. -/
theorem isGeneratingTree_map_univ {L : Type*} [DecidableEq L] {Ω : SuccessionRule L}
    {Obj : ℕ → Type*} [∀ n, Fintype (Obj n)] {root : Obj 0}
    {parent : ∀ {n : ℕ}, Obj (n + 1) → Obj n} {label : ∀ {n : ℕ}, Obj n → L}
    (h : IsGeneratingTree Ω Obj root parent label) (n : ℕ) :
    ((Finset.univ : Finset (Obj n)).val.map label) = levelMultiset Ω n := by
  classical
  obtain ⟨huniq, hroot, hstep⟩ := (isGeneratingTree_iff_filter Ω Obj root parent label).mp h
  induction n with
  | zero =>
    have huniv : (Finset.univ : Finset (Obj 0)) = {root} := by
      ext x; simp [huniq x]
    rw [huniv, Finset.singleton_val, Multiset.map_singleton, hroot, levelMultiset_zero]
  | succ n ih =>
    have hpart : (Finset.univ : Finset (Obj (n + 1))) =
        Finset.univ.biUnion
          (fun x : Obj n ↦ Finset.univ.filter fun y : Obj (n + 1) ↦ parent y = x) := by
      ext y; simp
    have hdisj : ((Finset.univ : Finset (Obj n)) : Set (Obj n)).PairwiseDisjoint
        (fun x : Obj n ↦ Finset.univ.filter fun y : Obj (n + 1) ↦ parent y = x) := by
      intro x1 _ x2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rw [Finset.mem_filter] at hy1 hy2
      exact hne (hy1.2.symm.trans hy2.2)
    rw [hpart, ← Finset.disjiUnion_eq_biUnion _ _ hdisj, Finset.disjiUnion_val,
      Multiset.map_bind, levelMultiset_succ, ← ih, Multiset.bind_map]
    exact Multiset.bind_congr fun x _ ↦ hstep x

/-- The number of objects at level `n` with label `ℓ` equals `(levelMultiset Ω n).count ℓ`. -/
theorem isGeneratingTree_card_label {L : Type*} [DecidableEq L] {Ω : SuccessionRule L}
    {Obj : ℕ → Type*} [∀ n, Fintype (Obj n)] {root : Obj 0}
    {parent : ∀ {n : ℕ}, Obj (n + 1) → Obj n} {label : ∀ {n : ℕ}, Obj n → L}
    (h : IsGeneratingTree Ω Obj root parent label) (n : ℕ) (ℓ : L) :
    (Finset.univ.filter fun x : Obj n ↦ label x = ℓ).card = (levelMultiset Ω n).count ℓ := by
  have hm := congrArg (Multiset.count ℓ) (isGeneratingTree_map_univ h n)
  rw [Multiset.count_map, ← Finset.filter_val] at hm
  have hfilt : (Finset.univ.filter fun x : Obj n ↦ ℓ = label x) =
      Finset.univ.filter fun x : Obj n ↦ label x = ℓ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact eq_comm
  rw [← Finset.card_def, hfilt] at hm
  exact hm

end SuccessionRules

/-! ### 2. Left-growing parent and child maps -/

section LeftParentChild

/-- The parent of a nonempty inversion sequence `σ : InversionSeq (n + 1)` in the generating
tree growing on the left: delete the leftmost entry (which is `0`) and subtract `1` from all
positive entries. -/
def leftParent {n : ℕ} (σ : InversionSeq (n + 1)) : InversionSeq n :=
  fun i ↦ ⟨(σ i.succ).val - 1, by
    have hi := (σ i.succ).isLt
    simp only [Fin.val_succ] at hi
    omega⟩

/-- Underlying natural-number entry `(leftParent σ i).val = (σ i.succ).val - 1`. -/
@[simp, grind =]
theorem val_leftParent {n : ℕ} (σ : InversionSeq (n + 1)) (i : Fin n) :
    (leftParent σ i).val = (σ i.succ).val - 1 := by rfl

/-- The child of `σ : InversionSeq n` corresponding to a subset `Z ⊆ zeros σ`: add `1` to all
positive entries and to zeros in `Z`, and prepend `0` on the left. -/
def leftChild {n : ℕ} (σ : InversionSeq n) (Z : Finset (Fin n)) (hZ : Z ⊆ zeros σ) :
    InversionSeq (n + 1) :=
  Fin.cases ⟨0, Nat.zero_lt_succ 0⟩ fun i ↦
    ⟨(σ i).val + (if 0 < (σ i).val then 1 else 0) + (if i ∈ Z then 1 else 0), by
      have hi := (σ i).isLt
      simp only [Fin.val_succ]
      by_cases hpos : 0 < (σ i).val <;> by_cases hmem : i ∈ Z
      · have hz0 : (σ i).val = 0 := mem_zeros.mp (hZ hmem)
        omega
      · simp [hpos, hmem]
        omega
      · have hz0 : (σ i).val = 0 := mem_zeros.mp (hZ hmem)
        simp [hmem, hz0]
      · simp [hpos, hmem]⟩

/-- The leftmost entry of `leftChild σ Z hZ` is `0`. -/
theorem leftChild_zero {n : ℕ} (σ : InversionSeq n) (Z : Finset (Fin n)) (hZ : Z ⊆ zeros σ) :
    (leftChild σ Z hZ 0).val = 0 := by rfl

/-- Value of `leftChild σ Z hZ` at shifted position `i.succ`. -/
@[simp]
theorem leftChild_succ {n : ℕ} (σ : InversionSeq n) (Z : Finset (Fin n)) (hZ : Z ⊆ zeros σ)
    (i : Fin n) :
    (leftChild σ Z hZ i.succ).val =
      (σ i).val + (if 0 < (σ i).val then 1 else 0) + (if i ∈ Z then 1 else 0) := by rfl

/-- `leftParent` is a left inverse to `leftChild σ Z hZ`. -/
@[simp]
theorem leftParent_leftChild {n : ℕ} (σ : InversionSeq n) (Z : Finset (Fin n))
    (hZ : Z ⊆ zeros σ) : leftParent (leftChild σ Z hZ) = σ := by
  ext i
  rw [val_leftParent, leftChild_succ]
  by_cases hpos : 0 < (σ i).val <;> by_cases hmem : i ∈ Z
  · have hz0 : (σ i).val = 0 := mem_zeros.mp (hZ hmem)
    omega
  · simp [hpos, hmem]
  · have hz0 : (σ i).val = 0 := mem_zeros.mp (hZ hmem)
    simp [hmem, hz0]
  · simp [hpos, hmem]
    omega

/-- `leftChild σ` is injective on subsets `Z ⊆ zeros σ`. -/
theorem leftChild_inj {n : ℕ} (σ : InversionSeq n) {Z₁ Z₂ : Finset (Fin n)}
    (hZ₁ : Z₁ ⊆ zeros σ) (hZ₂ : Z₂ ⊆ zeros σ)
    (heq : leftChild σ Z₁ hZ₁ = leftChild σ Z₂ hZ₂) : Z₁ = Z₂ := by
  ext i
  have hval := congrArg (fun τ : InversionSeq (n + 1) ↦ (τ i.succ).val) heq
  simp only [leftChild_succ] at hval
  by_cases hi1 : i ∈ Z₁ <;> by_cases hi2 : i ∈ Z₂ <;> simp_all

/-- Every `τ : InversionSeq (n + 1)` equals `leftChild (leftParent τ) Z hZ` for a unique subset
`Z ⊆ zeros (leftParent τ)`, namely `{i : Fin n | (τ i.succ).val = 1}`. -/
def leftParentChildEquiv (n : ℕ) :
    (Σ σ : InversionSeq n, { Z : Finset (Fin n) // Z ⊆ zeros σ }) ≃ InversionSeq (n + 1) where
  toFun p := leftChild p.1 p.2.1 p.2.2
  invFun τ :=
    ⟨leftParent τ,
      ⟨Finset.univ.filter fun i : Fin n ↦ (τ i.succ).val = 1, fun i hi ↦ by
        rw [Finset.mem_filter] at hi
        rw [mem_zeros, val_leftParent, hi.2]⟩⟩
  left_inv p := by
    rcases p with ⟨σ, ⟨Z, hZ⟩⟩
    have h1 : leftParent (leftChild σ Z hZ) = σ := leftParent_leftChild σ Z hZ
    have h2 : (Finset.univ.filter fun i : Fin n ↦ (leftChild σ Z hZ i.succ).val = 1) = Z := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, leftChild_succ]
      by_cases hi : i ∈ Z
      · have hz0 : (σ i).val = 0 := mem_zeros.mp (hZ hi)
        simp [hi, hz0]
      · simp only [hi, ↓reduceIte, add_zero, iff_false]
        split_ifs with hpos <;> omega
    refine Sigma.ext h1 (Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp only; rw [h1]) |>.mpr h2)
  right_inv τ := by
    ext j
    cases j using Fin.cases with
    | zero => simp [val_zero_eq_zero]
    | succ i =>
      simp only [leftChild_succ, val_leftParent, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h0 : (τ i.succ).val = 0
      · simp [h0]
      · by_cases h1 : (τ i.succ).val = 1
        · simp [h1]
        · have hge2 : 2 ≤ (τ i.succ).val := by omega
          have hsub : 0 < (τ i.succ).val - 1 := by omega
          simp [h1, hsub]
          omega

/-- Forward application of `leftParentChildEquiv`. -/
@[simp]
theorem leftParentChildEquiv_apply {n : ℕ}
    (p : Σ σ : InversionSeq n, { Z : Finset (Fin n) // Z ⊆ zeros σ }) :
    leftParentChildEquiv n p = leftChild p.1 p.2.1 p.2.2 := by rfl

/-- Inverse application of `leftParentChildEquiv`. -/
@[simp]
theorem leftParentChildEquiv_symm_apply {n : ℕ} (τ : InversionSeq (n + 1)) :
    (leftParentChildEquiv n).symm τ =
      ⟨leftParent τ,
        ⟨Finset.univ.filter fun i : Fin n ↦ (τ i.succ).val = 1, fun i hi ↦ by
          rw [Finset.mem_filter] at hi
          rw [mem_zeros, val_leftParent, hi.2]⟩⟩ := by rfl

/-- Each inversion sequence `σ` has `2 ^ (zeros σ).card` children in the left-growing tree. -/
theorem card_leftChildren_eq {n : ℕ} (σ : InversionSeq n) :
    Fintype.card { Z : Finset (Fin n) // Z ⊆ zeros σ } = 2 ^ (zeros σ).card := by
  have heq : Fintype.card { Z : Finset (Fin n) // Z ⊆ zeros σ } = (zeros σ).powerset.card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun Z ↦ ⟨Z.1, Finset.mem_powerset.mpr Z.2⟩
        invFun := fun Z ↦ ⟨Z.1, Finset.mem_powerset.mp Z.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [heq, Finset.card_powerset]

end LeftParentChild

/-! ### 3. The succession rule `Ω_Left` -/

section OmegaLeft

/-- The succession rule `Ω_Left` for all inversion sequences growing on the left:
`(0)` at the root, and `(k) ⇝ (i + 1) ^ choose k i` for `i ∈ [0, k]`. -/
def omegaLeft : SuccessionRule ℕ where
  axiomLabel := 0
  children k :=
    (Finset.range (k + 1)).val.bind fun i ↦ Multiset.replicate (Nat.choose k i) (i + 1)

/-- Definitional unfolding of `omegaLeft`. -/
theorem omegaLeft_def :
    omegaLeft =
      { axiomLabel := 0
        children := fun k ↦
          (Finset.range (k + 1)).val.bind fun i ↦ Multiset.replicate (Nat.choose k i) (i + 1) } :=
  by rfl

/-- Root label of `omegaLeft`. -/
@[simp]
theorem omegaLeft_axiomLabel : omegaLeft.axiomLabel = 0 := by rfl

/-- Production multiset of `omegaLeft` at label `k`. -/
@[simp]
theorem omegaLeft_children (k : ℕ) :
    omegaLeft.children k =
      (Finset.range (k + 1)).val.bind fun i ↦ Multiset.replicate (Nat.choose k i) (i + 1) := by
  rfl

/-- Number of zeros in `leftChild σ Z hZ` equals `(zeros σ).card - Z.card + 1`. -/
theorem card_zeros_leftChild {n : ℕ} (σ : InversionSeq n) (Z : Finset (Fin n))
    (hZ : Z ⊆ zeros σ) :
    (zeros (leftChild σ Z hZ)).card = (zeros σ).card - Z.card + 1 := by
  have hmap : zeros (leftChild σ Z hZ) =
      insert 0 ((zeros σ \ Z).image Fin.succ) := by
    ext j
    cases j using Fin.cases with
    | zero => simp [val_zero_eq_zero]
    | succ i =>
      simp only [mem_zeros, leftChild_succ, Finset.mem_insert, Fin.succ_ne_zero, false_or,
        Finset.mem_image, Fin.succ_inj, exists_eq_right, Finset.mem_sdiff]
      constructor
      · intro h0
        have hi0 : (σ i).val = 0 := by split_ifs at h0; omega
        have hnotZ : i ∉ Z := by intro hmem; simp [hi0, hmem] at h0
        exact ⟨hi0, hnotZ⟩
      · rintro ⟨hi0, hnotZ⟩
        simp [hi0, hnotZ]
  rw [hmap, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (Fin.succ_injective n), Finset.card_sdiff_of_subset hZ]

/-- The generating tree of all inversion sequences growing on the left is described by
`omegaLeft` via the label `σ ↦ (zeros σ).card`. -/
theorem isGeneratingTree_omegaLeft :
    IsGeneratingTree omegaLeft InversionSeq emptySeq
      (fun σ ↦ leftParent σ) (fun σ ↦ (zeros σ).card) := by
  classical
  rw [isGeneratingTree_iff_filter]
  refine ⟨fun σ ↦ eq_emptySeq σ, by simp, fun {n} σ ↦ ?_⟩
  let P := (zeros σ).powerset
  have hfib : (Finset.univ.filter fun τ : InversionSeq (n + 1) ↦ leftParent τ = σ) =
      P.attach.image (fun Z ↦ leftChild σ Z.1 (Finset.mem_powerset.mp Z.2)) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, P, Finset.mem_powerset]
    constructor
    · rintro rfl
      refine ⟨Finset.univ.filter (fun i : Fin n ↦ (τ i.succ).val = 1), fun i hi ↦ ?_,
        (leftParentChildEquiv n).right_inv τ⟩
      rw [Finset.mem_filter] at hi
      rw [mem_zeros, val_leftParent, hi.2]
    · rintro ⟨Z, hZ, rfl⟩
      exact leftParent_leftChild σ Z hZ
  have hinj : Set.InjOn
      (fun Z : { Z : Finset (Fin n) // Z ∈ P } ↦
        leftChild σ Z.1 (Finset.mem_powerset.mp Z.2))
      (P.attach : Set { Z : Finset (Fin n) // Z ∈ P }) := by
    intro Z₁ _ Z₂ _ heq
    exact Subtype.ext (leftChild_inj σ _ _ heq)
  rw [hfib, Finset.image_val_of_injOn hinj, Multiset.map_map]
  simp only [Function.comp_def, card_zeros_leftChild]
  have hpow : P.attach.val.map (fun Z ↦ (zeros σ).card - Z.1.card + 1) =
      P.val.map (fun Z ↦ (zeros σ).card - Z.card + 1) := by
    have hm := congrArg (Multiset.map (fun Z : Finset (Fin n) ↦ (zeros σ).card - Z.card + 1))
      (congrArg Finset.val (Finset.attach_map_val (s := P)))
    simpa [Finset.map_val, Multiset.map_map] using hm
  rw [hpow, omegaLeft_children]
  have hpart : P = (Finset.range ((zeros σ).card + 1)).biUnion
      (fun i ↦ P.filter (fun Z ↦ (zeros σ).card - Z.card = i)) := by
    ext Z
    simp only [P, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hZ
      have hle := Finset.card_le_card hZ
      exact ⟨(zeros σ).card - Z.card, by omega, hZ, rfl⟩
    · rintro ⟨_, _, hZ, _⟩; exact hZ
  have hdisj : (Finset.range ((zeros σ).card + 1) : Set ℕ).PairwiseDisjoint
      (fun i ↦ P.filter (fun Z ↦ (zeros σ).card - Z.card = i)) := by
    intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro Z h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  rw [hpart, ← Finset.disjiUnion_eq_biUnion _ _ hdisj, Finset.disjiUnion_val, Multiset.map_bind]
  refine Multiset.bind_congr fun i hi ↦ ?_
  have hi_le : i ≤ (zeros σ).card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hconst : (P.filter (fun Z ↦ (zeros σ).card - Z.card = i)).val.map
      (fun Z ↦ (zeros σ).card - Z.card + 1) =
      Multiset.replicate (P.filter (fun Z ↦ (zeros σ).card - Z.card = i)).card (i + 1) := by
    trans (P.filter (fun Z ↦ (zeros σ).card - Z.card = i)).val.map (fun _ ↦ i + 1)
    · refine Multiset.map_congr rfl fun Z hZ ↦ ?_
      rw [(Finset.mem_filter.mp (Finset.mem_val.mp hZ)).2]
    · simp only [Multiset.map_const', Finset.card_def]
  rw [hconst]
  congr 1
  have hfilt : P.filter (fun Z ↦ (zeros σ).card - Z.card = i) =
      (zeros σ).powersetCard ((zeros σ).card - i) := by
    ext Z
    simp only [P, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hZ, hsub⟩
      have hle := Finset.card_le_card hZ
      exact ⟨hZ, by omega⟩
    · rintro ⟨hZ, hcard⟩
      exact ⟨hZ, by omega⟩
  rw [hfilt, Finset.card_powersetCard, Nat.choose_symm hi_le]

end OmegaLeft

/-! ### 4. Concrete witnesses and `GT_left` verification -/

section Examples

/-- The inversion sequence `(0,1,1,3,0,2,5)` has `0`-based zero positions `{0, 4}` and four
left-growing children corresponding to subsets of `{0, 4}`. -/
theorem example_seq_0113025_children :
    let σ : InversionSeq 7 := ofTuple ![0, 1, 1, 3, 0, 2, 5] (by decide)
    zeros σ = {0, 4} ∧
      leftChild σ ∅ (Finset.empty_subset _) = ofTuple ![0, 0, 2, 2, 4, 0, 3, 6] (by decide) ∧
      leftChild σ {0} (by decide) = ofTuple ![0, 1, 2, 2, 4, 0, 3, 6] (by decide) ∧
      leftChild σ {4} (by decide) = ofTuple ![0, 0, 2, 2, 4, 1, 3, 6] (by decide) ∧
      leftChild σ {0, 4} (by decide) = ofTuple ![0, 1, 2, 2, 4, 1, 3, 6] (by decide) := by
  intro σ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> decide
  · ext i
    fin_cases i <;> rfl
  · ext i
    fin_cases i <;> rfl
  · ext i
    fin_cases i <;> rfl
  · ext i
    fin_cases i <;> rfl

/-- Verification of levels `0`–`3` of `levelMultiset omegaLeft` (with level-`3` counts one `3`,
three `2`s, two `1`s) together with all parent-child and label relations depicted in `GT_left`. -/
theorem example_GT_left_levels :
    levelMultiset omegaLeft 0 = {0} ∧
      levelMultiset omegaLeft 1 = {1} ∧
      levelMultiset omegaLeft 2 = {2, 1} ∧
      levelMultiset omegaLeft 3 = {3, 2, 2, 1, 2, 1} ∧
      (levelMultiset omegaLeft 3).count 3 = 1 ∧
      (levelMultiset omegaLeft 3).count 2 = 3 ∧
      (levelMultiset omegaLeft 3).count 1 = 2 ∧
      let s0 : InversionSeq 1 := ofTuple ![0] (by decide)
      let s00 : InversionSeq 2 := ofTuple ![0, 0] (by decide)
      let s01 : InversionSeq 2 := ofTuple ![0, 1] (by decide)
      let s000 : InversionSeq 3 := ofTuple ![0, 0, 0] (by decide)
      let s010 : InversionSeq 3 := ofTuple ![0, 1, 0] (by decide)
      let s001 : InversionSeq 3 := ofTuple ![0, 0, 1] (by decide)
      let s011 : InversionSeq 3 := ofTuple ![0, 1, 1] (by decide)
      let s002 : InversionSeq 3 := ofTuple ![0, 0, 2] (by decide)
      let s012 : InversionSeq 3 := ofTuple ![0, 1, 2] (by decide)
      (zeros emptySeq).card = 0 ∧
        leftParent s0 = emptySeq ∧ (zeros s0).card = 1 ∧
        leftParent s00 = s0 ∧ (zeros s00).card = 2 ∧
        leftParent s01 = s0 ∧ (zeros s01).card = 1 ∧
        leftParent s000 = s00 ∧ (zeros s000).card = 3 ∧
        leftParent s010 = s00 ∧ (zeros s010).card = 2 ∧
        leftParent s001 = s00 ∧ (zeros s001).card = 2 ∧
        leftParent s011 = s00 ∧ (zeros s011).card = 1 ∧
        leftParent s002 = s01 ∧ (zeros s002).card = 2 ∧
        leftParent s012 = s01 ∧ (zeros s012).card = 1 := by
  have hL0 : levelMultiset omegaLeft 0 = {0} := by simp
  have hc0 : omegaLeft.children 0 = {1} := by
    rw [omegaLeft_children]
    decide
  have hL1 : levelMultiset omegaLeft 1 = {1} := by
    rw [levelMultiset_succ, hL0, Multiset.singleton_bind, hc0]
  have hc1 : omegaLeft.children 1 = {2, 1} := by
    rw [omegaLeft_children]
    decide
  have hL2 : levelMultiset omegaLeft 2 = {2, 1} := by
    rw [levelMultiset_succ, hL1, Multiset.singleton_bind, hc1]
  have hL3 : levelMultiset omegaLeft 3 = {3, 2, 2, 1, 2, 1} := by
    rw [levelMultiset_succ, hL2]
    decide
  refine ⟨hL0, hL1, hL2, hL3, ?_, ?_, ?_, ?_⟩
  · rw [hL3]; decide
  · rw [hL3]; decide
  · rw [hL3]; decide
  · intro s0 s00 s01 s000 s010 s001 s011 s002 s012
    refine ⟨by simp, ?_, by decide, ?_, by decide, ?_, by decide, ?_, by decide,
      ?_, by decide, ?_, by decide, ?_, by decide, ?_, by decide, ?_, by decide⟩ <;>
      · ext i; fin_cases i <;> rfl

/-- The sequence `(0,0,2,1)` avoids `010`, while its left-growing parent `(0,1,0)` contains
`010`. -/
theorem example_leftParent_0021 :
    let τ : InversionSeq 4 := ofTuple ![0, 0, 2, 1] (by decide)
    let σ : InversionSeq 3 := ofTuple ![0, 1, 0] (by decide)
    leftParent τ = σ ∧ Avoids τ pat010 ∧ HasOccurrence σ pat010 := by
  intro τ σ
  refine ⟨?_, example_seq_0021_010.1, example_seq_0021_010.2⟩
  ext i
  fin_cases i <;> rfl

end Examples

end Papers.arxiv_2411_05726
