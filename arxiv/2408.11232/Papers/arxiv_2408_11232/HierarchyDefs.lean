module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher and Sofia Zotova,
   "Large sum-free sets in finite vector spaces I", arXiv:2408.11232 (v1),
   https://arxiv.org/abs/2408.11232. Original paper copyright (c) 2024 Christian Reiher and
   Sofia Zotova, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.MaximalSumFree
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Prod

import Mathlib.Algebra.Field.ZMod

/-!
# Higher-Order Sum-Free Hierarchy and Structured Sets in Finite Prime Vector Spaces

This module formalizes the foundational definitions, coordinate decompositions, residue-interval
constructions, and structural non-covering properties from Christian Reiher and Sofia Zotova,
*Large sum-free sets in finite vector spaces I* (`arXiv:2408.11232v1`):

1. **Automorphism isomorphism and coordinate-splitting linear equivalences**:
   We define subset isomorphism `Set.IsAddAutIso` and sub-isomorphism `Set.IsAddAutSubiso` up to
   group automorphisms `G ≃+ G`, establish equivalence, cardinality, and sum-freeness transport,
   bridge `G ≃+ G` to `V ≃ₗ[ZMod n] V` over any `ZMod n`-module (`AddEquiv.toZModLinearEquiv`,
   `Set.isAddAutIso_iff_exists_linearEquiv`, `Set.isAddAutSubiso_iff_exists_linearEquiv`), and
   construct `ZMod.headTailLinearEquiv` and `ZMod.splitFinLinearEquiv` on `Fin n → ZMod p`.
2. **Higher-order sum-free hierarchy**:
   For any additive commutative group `G`, we recursively define `sumFreeHierarchy G k`,
   `sumFreeHierarchyCard G k`, and `extremalSumFreeHierarchy G k`, and prove finiteness,
   attainment when nonempty, non-membership of `∅` for `1 ≤ k`, the vanishing criterion
   `sumFreeHierarchyCard G k = 0 ↔ sumFreeHierarchy G k = ∅` for `1 ≤ k`, strict decrease across
   nonempty levels, maximality of level-zero extremals, and `AddEquiv` invariance.
3. **Residue intervals, middle cuboids, and structured sets**:
   We define `ZMod.iccSet p a b` and `ZMod.middleCuboid p n`, compute their cardinalities,
   negations, and sum-freeness, and formalize `ZMod.canonicalVeryStructured`,
   `Set.IsVeryStructured`, and `Set.IsStructured`. For primes `p ≥ 11` with `p % 3 = 2`
   (`p = 6 * m - 1`, `2 ≤ m`), we establish the `n = 1` characterization, prove that structured
   sets are sum-free of size `(p - 2) / 3 * p ^ (n - 1)`, and prove that no structured subset of
   `Fin n → ZMod p` is isomorphic to a subset of `ZMod.middleCuboid p n`.

## Main declarations (in `namespace Papers.arxiv_2408_11232`)

- `Set.IsAddAutIso`, `Set.IsAddAutSubiso`, `Set.isAddAutSubiso_iff_exists_superset`,
  `AddEquiv.toZModLinearEquiv`, `Set.isAddAutIso_iff_exists_linearEquiv`,
  `Set.isAddAutSubiso_iff_exists_linearEquiv`, `ZMod.headTailLinearEquiv`,
  `ZMod.splitFinLinearEquiv`: subset isomorphism up to automorphisms, `ZMod n`-linear bridge, and
  coordinate-splitting linear equivalences.
- `sumFreeHierarchy`, `sumFreeHierarchyCard`, `extremalSumFreeHierarchy`,
  `finite_image_ncard_sumFreeHierarchy`, `bddAbove_image_ncard_sumFreeHierarchy`,
  `sumFreeHierarchy_zero_nonempty`, `exists_mem_extremalSumFreeHierarchy`,
  `extremalSumFreeHierarchy_nonempty_iff`, `empty_notMem_sumFreeHierarchy`,
  `sumFreeHierarchyCard_eq_zero_iff_eq_empty`, `le_sumFreeHierarchyCard`,
  `sumFreeHierarchyCard_le_of_forall`, `sumFreeHierarchyCard_succ_lt`,
  `sumFreeHierarchyCard_lt_pred`, `AddEquiv.mem_sumFreeHierarchy_image_iff`,
  `AddEquiv.sumFreeHierarchyCard_eq`, `AddEquiv.mem_extremalSumFreeHierarchy_image_iff`:
  higher-order sum-free hierarchy and extremal API.
- `Nat.exists_eq_six_mul_sub_one`, `Nat.eq_six_mul_div_sub_one`, `ZMod.iccSet`,
  `ZMod.mem_iccSet_iff_val`, `ZMod.ncard_iccSet`, `ZMod.neg_iccSet`,
  `ZMod.isSumFree_iccSet_of_bounds`, `ZMod.isSumFree_iccSet_middle`, `ZMod.middleCuboid`,
  `ZMod.ncard_middleCuboid`, `ZMod.isSumFree_middleCuboid`: modular residue intervals and the
  middle-third cuboid.
- `ZMod.canonicalVeryStructured`, `Set.IsVeryStructured`, `Set.IsStructured`,
  `Set.IsVeryStructured.isStructured`, `Set.IsStructured.cylinder`,
  `Set.isStructured_fin_one_iff`, `Set.IsStructured.ncard_eq`,
  `Set.IsStructured.ncard_eq_of_eq_six_mul_sub_one`, `Set.IsStructured.isSumFree`,
  `Set.IsStructured.not_isAddAutSubiso_middleCuboid`,
  `Set.IsStructured.not_exists_isAddAutIso_middleCuboid_superset`: very structured and structured
  subsets of `Fin n → ZMod p`, cardinality, sum-freeness, and non-covering by middle cuboids.

## Source correspondence

Formalizes the definitions and structural properties of `main.tex`
(`arXiv:2408.11232v1`): automorphism isomorphism (Section 1, p. 3), Definition 1.2, Definition
1.3 (`\label{dfn:0117}`, pp. 3–4), and the unlabelled Section 3
non-covering lemma (`\label{sec:3}`, p. 7).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_11232

open scoped Finset Pointwise

/-! ### 1. Automorphism isomorphism and coordinate-splitting linear equivalences -/

namespace AddEquiv

section ZModLinear

variable (n : ℕ) {V W : Type*} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod n) V] [Module (ZMod n) W]

/-- Every additive isomorphism between `ZMod n`-modules is automatically `ZMod n`-linear. -/
def toZModLinearEquiv (e : V ≃+ W) : V ≃ₗ[ZMod n] W :=
  { e with map_smul' := ZMod.map_smul e }

theorem toZModLinearEquiv_def (e : V ≃+ W) :
    toZModLinearEquiv n e = { e with map_smul' := ZMod.map_smul e } := rfl

@[simp, grind =]
theorem toZModLinearEquiv_apply (e : V ≃+ W) (x : V) : toZModLinearEquiv n e x = e x := rfl

@[simp, grind =]
theorem toZModLinearEquiv_symm (e : V ≃+ W) :
    (toZModLinearEquiv n e).symm = toZModLinearEquiv n e.symm := rfl

theorem coe_toZModLinearEquiv (e : V ≃+ W) : ⇑(toZModLinearEquiv n e) = e := rfl

end ZModLinear

end AddEquiv

namespace Set

section AddGroup

variable {G : Type*} [AddGroup G]

/-- Two subsets `A, B` of an additive group `G` are *isomorphic up to automorphisms*
(`Set.IsAddAutIso`) if some group automorphism `e : G ≃+ G` maps `A` onto `B`. -/
def IsAddAutIso (A B : Set G) : Prop := ∃ e : G ≃+ G, e '' A = B

theorem isAddAutIso_def (A B : Set G) : IsAddAutIso A B = (∃ e : G ≃+ G, e '' A = B) := rfl

@[simp, grind =]
theorem isAddAutIso_iff {A B : Set G} : IsAddAutIso A B ↔ ∃ e : G ≃+ G, e '' A = B := Iff.rfl

/-- Reflexivity of subset isomorphism up to group automorphisms. -/
theorem IsAddAutIso.refl (A : Set G) : IsAddAutIso A A := ⟨AddEquiv.refl G, Set.image_id A⟩

/-- Symmetry of subset isomorphism up to group automorphisms. -/
theorem IsAddAutIso.symm {A B : Set G} (h : IsAddAutIso A B) : IsAddAutIso B A := by
  obtain ⟨e, rfl⟩ := h; exact ⟨e.symm, e.toEquiv.symm_image_image A⟩

/-- Transitivity of subset isomorphism up to group automorphisms. -/
theorem IsAddAutIso.trans {A B C : Set G} (h₁ : IsAddAutIso A B) (h₂ : IsAddAutIso B C) :
    IsAddAutIso A C := by
  obtain ⟨e₁, rfl⟩ := h₁; obtain ⟨e₂, rfl⟩ := h₂; exact ⟨e₁.trans e₂, by ext y; simp⟩

/-- Subsets isomorphic up to an automorphism of `G` have equal `Set.ncard`. -/
theorem IsAddAutIso.ncard_eq {A B : Set G} (h : IsAddAutIso A B) : A.ncard = B.ncard := by
  obtain ⟨e, rfl⟩ := h; exact (Set.ncard_image_of_injective A e.injective).symm

/-- Subset isomorphism up to group automorphisms preserves sum-freeness. -/
theorem IsAddAutIso.isSumFree_iff {A B : Set G} (h : IsAddAutIso A B) :
    A.IsSumFree ↔ B.IsSumFree := by
  obtain ⟨e, rfl⟩ := h; exact e.isSumFree_image_iff.symm

/-- Subset isomorphism up to group automorphisms preserves nonemptiness. -/
theorem IsAddAutIso.nonempty_iff {A B : Set G} (h : IsAddAutIso A B) :
    A.Nonempty ↔ B.Nonempty := by
  obtain ⟨e, rfl⟩ := h; exact Set.image_nonempty.symm

/-- A subset `A ⊆ G` is *isomorphic to a subset of* `B` (`Set.IsAddAutSubiso`) if some group
automorphism `e : G ≃+ G` maps `A` into `B`. -/
def IsAddAutSubiso (A B : Set G) : Prop := ∃ e : G ≃+ G, e '' A ⊆ B

theorem isAddAutSubiso_def (A B : Set G) : IsAddAutSubiso A B = (∃ e : G ≃+ G, e '' A ⊆ B) := rfl

@[simp, grind =]
theorem isAddAutSubiso_iff {A B : Set G} : IsAddAutSubiso A B ↔ ∃ e : G ≃+ G, e '' A ⊆ B :=
  Iff.rfl

/-- `A` is isomorphic to a subset of `B` if and only if `A` is contained in some subset `B'`
isomorphic to `B`. -/
theorem isAddAutSubiso_iff_exists_superset {A B : Set G} :
    IsAddAutSubiso A B ↔ ∃ B' : Set G, IsAddAutIso B' B ∧ A ⊆ B' :=
  ⟨fun ⟨e, he⟩ ↦ ⟨e.symm '' B, ⟨e, by ext x; simp⟩,
    fun a ha ↦ ⟨e a, he ⟨a, ha, rfl⟩, e.symm_apply_apply a⟩⟩,
   fun ⟨_, ⟨e, hB'⟩, hAB'⟩ ↦ ⟨e, hB' ▸ Set.image_mono hAB'⟩⟩

/-- Every automorphism isomorphism induces a sub-isomorphism. -/
theorem IsAddAutIso.isAddAutSubiso {A B : Set G} (h : IsAddAutIso A B) : IsAddAutSubiso A B := by
  obtain ⟨e, rfl⟩ := h; exact ⟨e, Set.Subset.rfl⟩

/-- Reflexivity of `Set.IsAddAutSubiso`. -/
theorem IsAddAutSubiso.refl (A : Set G) : IsAddAutSubiso A A :=
  IsAddAutIso.isAddAutSubiso (IsAddAutIso.refl A)

/-- Subset inclusion induces `Set.IsAddAutSubiso` via the identity automorphism. -/
theorem IsAddAutSubiso.of_subset {A B : Set G} (h : A ⊆ B) : IsAddAutSubiso A B :=
  ⟨AddEquiv.refl G, by simpa using h⟩

/-- Transitivity of `Set.IsAddAutSubiso`. -/
theorem IsAddAutSubiso.trans {A B C : Set G} (h₁ : IsAddAutSubiso A B)
    (h₂ : IsAddAutSubiso B C) : IsAddAutSubiso A C := by
  obtain ⟨e₁, he₁⟩ := h₁; obtain ⟨e₂, he₂⟩ := h₂
  have himg : (e₁.trans e₂) '' A = e₂ '' (e₁ '' A) := by ext y; simp
  exact ⟨e₁.trans e₂, himg ▸ (Set.image_mono he₁).trans he₂⟩

/-- Left invariance of `Set.IsAddAutSubiso` under `Set.IsAddAutIso`. -/
theorem IsAddAutIso.isAddAutSubiso_iff_left {A A' B : Set G} (h : IsAddAutIso A A') :
    IsAddAutSubiso A B ↔ IsAddAutSubiso A' B :=
  ⟨fun hAB ↦ IsAddAutSubiso.trans (IsAddAutIso.isAddAutSubiso (IsAddAutIso.symm h)) hAB,
   fun hA'B ↦ IsAddAutSubiso.trans (IsAddAutIso.isAddAutSubiso h) hA'B⟩

/-- Right invariance of `Set.IsAddAutSubiso` under `Set.IsAddAutIso`. -/
theorem IsAddAutIso.isAddAutSubiso_iff_right {A B B' : Set G} (h : IsAddAutIso B B') :
    IsAddAutSubiso A B ↔ IsAddAutSubiso A B' :=
  ⟨fun hAB ↦ IsAddAutSubiso.trans hAB (IsAddAutIso.isAddAutSubiso h),
   fun hAB' ↦ IsAddAutSubiso.trans hAB' (IsAddAutIso.isAddAutSubiso (IsAddAutIso.symm h))⟩

end AddGroup

section ZModModule

variable (n : ℕ) {V : Type*} [AddCommGroup V] [Module (ZMod n) V]

/-- Over a `ZMod n`-module `V`, two subsets are isomorphic up to additive automorphisms if and only
if they are isomorphic up to `ZMod n`-linear automorphisms `V ≃ₗ[ZMod n] V`. -/
theorem isAddAutIso_iff_exists_linearEquiv {A B : Set V} :
    IsAddAutIso A B ↔ ∃ φ : V ≃ₗ[ZMod n] V, φ '' A = B :=
  ⟨fun ⟨e, he⟩ ↦ ⟨AddEquiv.toZModLinearEquiv n e, he⟩, fun ⟨φ, hφ⟩ ↦ ⟨φ.toAddEquiv, hφ⟩⟩

/-- Over a `ZMod n`-module `V`, `A` is isomorphic to a subset of `B` up to additive automorphisms
if and only if some `ZMod n`-linear automorphism `φ : V ≃ₗ[ZMod n] V` maps `A` into `B`. -/
theorem isAddAutSubiso_iff_exists_linearEquiv {A B : Set V} :
    IsAddAutSubiso A B ↔ ∃ φ : V ≃ₗ[ZMod n] V, φ '' A ⊆ B :=
  ⟨fun ⟨e, he⟩ ↦ ⟨AddEquiv.toZModLinearEquiv n e, he⟩, fun ⟨φ, hφ⟩ ↦ ⟨φ.toAddEquiv, hφ⟩⟩

end ZModModule

end Set

namespace ZMod

/-- `ZMod p`-linear equivalence splitting `Fin n → ZMod p` (`1 ≤ n`) into its `0`-th coordinate and
the remaining `n - 1` coordinates. -/
def headTailLinearEquiv (p : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (Fin n → ZMod p) ≃ₗ[ZMod p] ZMod p × (Fin (n - 1) → ZMod p) where
  toFun x := (x ⟨0, hn⟩, fun i ↦ x ⟨i.1 + 1, by omega⟩)
  invFun cy j := if hj : j.1 = 0 then cy.1 else cy.2 ⟨j.1 - 1, by omega⟩
  left_inv x := by
    ext j
    by_cases hj : j.1 = 0
    · simp only [hj, ↓reduceDIte]; exact congrArg x (Fin.ext hj.symm)
    · simp only [hj, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp only; omega))
  right_inv := fun ⟨c, y⟩ ↦ by
    ext
    · simp
    · rename_i i
      have hne : i.1 + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceDIte, Nat.add_sub_cancel]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem headTailLinearEquiv_apply (p : ℕ) {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ZMod p) :
    headTailLinearEquiv p hn x = (x ⟨0, hn⟩, fun i ↦ x ⟨i.1 + 1, by omega⟩) := rfl

@[simp, grind =]
theorem headTailLinearEquiv_symm_apply (p : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (cy : ZMod p × (Fin (n - 1) → ZMod p)) (j : Fin n) :
    (headTailLinearEquiv p hn).symm cy j =
      if hj : j.1 = 0 then cy.1 else cy.2 ⟨j.1 - 1, by omega⟩ := rfl

/-- Evaluation of `(ZMod.headTailLinearEquiv p hn).symm` at coordinate `0`. -/
theorem headTailLinearEquiv_symm_apply_zero (p : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (cy : ZMod p × (Fin (n - 1) → ZMod p)) :
    (headTailLinearEquiv p hn).symm cy ⟨0, hn⟩ = cy.1 := by simp

/-- Evaluation of `(ZMod.headTailLinearEquiv p hn).symm` at shifted coordinate `i.1 + 1`. -/
theorem headTailLinearEquiv_symm_apply_succ (p : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (cy : ZMod p × (Fin (n - 1) → ZMod p)) (i : Fin (n - 1)) :
    (headTailLinearEquiv p hn).symm cy ⟨i.1 + 1, by omega⟩ = cy.2 i := by simp

/-- `ZMod p`-linear equivalence splitting `Fin n → ZMod p` (`ℓ ≤ n`) into its first `ℓ` coordinates
and its last `n - ℓ` coordinates. -/
def splitFinLinearEquiv (p : ℕ) {ℓ n : ℕ} (hℓn : ℓ ≤ n) :
    (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin ℓ → ZMod p) × (Fin (n - ℓ) → ZMod p) where
  toFun x := (fun i ↦ x ⟨i.1, by omega⟩, fun j ↦ x ⟨ℓ + j.1, by omega⟩)
  invFun yz k := if hk : k.1 < ℓ then yz.1 ⟨k.1, hk⟩ else yz.2 ⟨k.1 - ℓ, by omega⟩
  left_inv x := by
    ext k
    by_cases hk : k.1 < ℓ
    · simp only [hk, ↓reduceDIte]
    · simp only [hk, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp only; omega))
  right_inv := fun ⟨y, z⟩ ↦ by
    ext i
    · simp [i.2]
    · have hnot : ¬ (ℓ + i.1 < ℓ) := by omega
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem splitFinLinearEquiv_apply (p : ℕ) {ℓ n : ℕ} (hℓn : ℓ ≤ n) (x : Fin n → ZMod p) :
    splitFinLinearEquiv p hℓn x =
      (fun i ↦ x ⟨i.1, by omega⟩, fun j ↦ x ⟨ℓ + j.1, by omega⟩) := rfl

@[simp, grind =]
theorem splitFinLinearEquiv_symm_apply (p : ℕ) {ℓ n : ℕ} (hℓn : ℓ ≤ n)
    (yz : (Fin ℓ → ZMod p) × (Fin (n - ℓ) → ZMod p)) (k : Fin n) :
    (splitFinLinearEquiv p hℓn).symm yz k =
      if hk : k.1 < ℓ then yz.1 ⟨k.1, hk⟩ else yz.2 ⟨k.1 - ℓ, by omega⟩ := rfl

end ZMod

/-! ### 2. Higher-order sum-free hierarchy -/

section SumFreeHierarchy

/-- The higher-order sum-free hierarchy `\mathrm{SF}_k(G)` of an additive commutative group `G`:
`sumFreeHierarchy G 0` is the collection of sum-free subsets of `G`, and
`sumFreeHierarchy G (k + 1)` consists of all subsets in `sumFreeHierarchy G k` not contained in any
maximum-cardinality member of `sumFreeHierarchy G k`. -/
noncomputable def sumFreeHierarchy (G : Type*) [AddCommGroup G] : ℕ → Set (Set G)
  | 0 => {A : Set G | A.IsSumFree}
  | k + 1 =>
    {A ∈ sumFreeHierarchy G k |
      ¬ ∃ B ∈ {C ∈ sumFreeHierarchy G k | C.ncard = sSup (Set.ncard '' sumFreeHierarchy G k)},
        A ⊆ B}

/-- The `k`-th higher-order sum-free number `\mathrm{sf}_k(G)` of an additive commutative group `G`,
defined as `sSup (Set.ncard '' sumFreeHierarchy G k)` (equal to `0` when empty). -/
noncomputable def sumFreeHierarchyCard (G : Type*) [AddCommGroup G] (k : ℕ) : ℕ :=
  sSup (Set.ncard '' sumFreeHierarchy G k)

/-- The `k`-th extremal sum-free family `\widetilde{\mathrm{SF}}_k(G)` consisting of all subsets in
`sumFreeHierarchy G k` attaining `A.ncard = sumFreeHierarchyCard G k`. -/
noncomputable def extremalSumFreeHierarchy (G : Type*) [AddCommGroup G] (k : ℕ) : Set (Set G) :=
  {A ∈ sumFreeHierarchy G k | A.ncard = sumFreeHierarchyCard G k}

theorem sumFreeHierarchyCard_def (G : Type*) [AddCommGroup G] (k : ℕ) :
    sumFreeHierarchyCard G k = sSup (Set.ncard '' sumFreeHierarchy G k) := rfl
theorem extremalSumFreeHierarchy_def (G : Type*) [AddCommGroup G] (k : ℕ) :
    extremalSumFreeHierarchy G k =
      {A ∈ sumFreeHierarchy G k | A.ncard = sumFreeHierarchyCard G k} := rfl
theorem sumFreeHierarchy_zero (G : Type*) [AddCommGroup G] :
    sumFreeHierarchy G 0 = {A : Set G | A.IsSumFree} := rfl
theorem sumFreeHierarchy_succ (G : Type*) [AddCommGroup G] (k : ℕ) :
    sumFreeHierarchy G (k + 1) =
      {A ∈ sumFreeHierarchy G k | ¬ ∃ B ∈ extremalSumFreeHierarchy G k, A ⊆ B} := rfl
theorem sumFreeHierarchy_def (G : Type*) [AddCommGroup G] (k : ℕ) :
    sumFreeHierarchy G k = match k with
      | 0 => {A : Set G | A.IsSumFree}
      | k + 1 => {A ∈ sumFreeHierarchy G k | ¬ ∃ B ∈ extremalSumFreeHierarchy G k, A ⊆ B} := by
  cases k <;> rfl

@[simp, grind =]
theorem mem_sumFreeHierarchy_zero_iff {G : Type*} [AddCommGroup G] {A : Set G} :
    A ∈ sumFreeHierarchy G 0 ↔ A.IsSumFree := Iff.rfl

@[simp, grind =]
theorem mem_sumFreeHierarchy_succ_iff {G : Type*} [AddCommGroup G] {k : ℕ} {A : Set G} :
    A ∈ sumFreeHierarchy G (k + 1) ↔
      A ∈ sumFreeHierarchy G k ∧ ¬ ∃ B ∈ extremalSumFreeHierarchy G k, A ⊆ B := Iff.rfl

@[simp, grind =]
theorem mem_extremalSumFreeHierarchy_iff {G : Type*} [AddCommGroup G] {k : ℕ} {A : Set G} :
    A ∈ extremalSumFreeHierarchy G k ↔
      A ∈ sumFreeHierarchy G k ∧ A.ncard = sumFreeHierarchyCard G k := Iff.rfl

/-- Every extremal member at level `k` belongs to `sumFreeHierarchy G k`. -/
theorem extremalSumFreeHierarchy_subset_sumFreeHierarchy (G : Type*) [AddCommGroup G] (k : ℕ) :
    extremalSumFreeHierarchy G k ⊆ sumFreeHierarchy G k := fun _ hA ↦ hA.1

/-- Each hierarchy level `k + 1` is contained in level `k`. -/
theorem sumFreeHierarchy_succ_subset (G : Type*) [AddCommGroup G] (k : ℕ) :
    sumFreeHierarchy G (k + 1) ⊆ sumFreeHierarchy G k := fun _ hA ↦ hA.1

/-- The families `sumFreeHierarchy G k` are antitone in `k`. -/
theorem sumFreeHierarchy_antitone (G : Type*) [AddCommGroup G] :
    Antitone (sumFreeHierarchy G) :=
  antitone_nat_of_succ_le (sumFreeHierarchy_succ_subset G)

/-- Every member of `sumFreeHierarchy G k` is sum-free. -/
theorem isSumFree_of_mem_sumFreeHierarchy {G : Type*} [AddCommGroup G] {k : ℕ} {A : Set G}
    (hA : A ∈ sumFreeHierarchy G k) : A.IsSumFree :=
  sumFreeHierarchy_antitone G (Nat.zero_le k) hA

/-- Every member of `extremalSumFreeHierarchy G k` is sum-free. -/
theorem isSumFree_of_mem_extremalSumFreeHierarchy {G : Type*} [AddCommGroup G] {k : ℕ} {A : Set G}
    (hA : A ∈ extremalSumFreeHierarchy G k) : A.IsSumFree :=
  isSumFree_of_mem_sumFreeHierarchy hA.1

/-- Level-`k` extremals are disjoint from level `k + 1` of the hierarchy. -/
theorem disjoint_extremalSumFreeHierarchy_sumFreeHierarchy_succ (G : Type*) [AddCommGroup G]
    (k : ℕ) : Disjoint (extremalSumFreeHierarchy G k) (sumFreeHierarchy G (k + 1)) :=
  Set.disjoint_left.mpr fun A hAext hAsucc ↦ hAsucc.2 ⟨A, hAext, Set.Subset.rfl⟩

/-- The empty subset belongs to `sumFreeHierarchy G 0`. -/
theorem empty_mem_sumFreeHierarchy_zero (G : Type*) [AddCommGroup G] :
    (∅ : Set G) ∈ sumFreeHierarchy G 0 := Set.isSumFree_empty

/-- Level `0` of `sumFreeHierarchy G` is always nonempty. -/
theorem sumFreeHierarchy_zero_nonempty (G : Type*) [AddCommGroup G] :
    (sumFreeHierarchy G 0).Nonempty := ⟨∅, empty_mem_sumFreeHierarchy_zero G⟩

/-- Upper bound criterion for `sumFreeHierarchyCard G k`: if every `A ∈ sumFreeHierarchy G k` has
`A.ncard ≤ m`, then `sumFreeHierarchyCard G k ≤ m`. -/
theorem sumFreeHierarchyCard_le_of_forall {G : Type*} [AddCommGroup G] {k m : ℕ}
    (h : ∀ A ∈ sumFreeHierarchy G k, A.ncard ≤ m) :
    sumFreeHierarchyCard G k ≤ m := by
  rw [sumFreeHierarchyCard_def]
  by_cases hne : (Set.ncard '' sumFreeHierarchy G k).Nonempty
  · exact csSup_le hne fun _ ⟨A, hA, heq⟩ ↦ heq ▸ h A hA
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp

section FiniteGroupExplicit

variable (G : Type*) [AddCommGroup G] [Finite G]

/-- For a finite group `G`, `Set.ncard '' sumFreeHierarchy G k` is finite. -/
theorem finite_image_ncard_sumFreeHierarchy (k : ℕ) :
    (Set.ncard '' sumFreeHierarchy G k).Finite := Set.toFinite _

/-- For a finite group `G`, `Set.ncard '' sumFreeHierarchy G k` is bounded above in `ℕ`. -/
theorem bddAbove_image_ncard_sumFreeHierarchy (k : ℕ) :
    BddAbove (Set.ncard '' sumFreeHierarchy G k) :=
  (finite_image_ncard_sumFreeHierarchy G k).bddAbove

/-- In a finite group `G`, `2 * sumFreeHierarchyCard G k ≤ Nat.card G`. -/
theorem two_mul_sumFreeHierarchyCard_le_card (k : ℕ) :
    2 * sumFreeHierarchyCard G k ≤ Nat.card G := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hle : sumFreeHierarchyCard G k ≤ Fintype.card G / 2 :=
    sumFreeHierarchyCard_le_of_forall fun A hA ↦ by
      have hsf : Set.IsSumFree ((A.toFinset : Finset G) : Set G) := by
        simpa only [Set.coe_toFinset] using isSumFree_of_mem_sumFreeHierarchy hA
      have hcard := Finset.two_mul_card_le_card_of_isSumFree hsf
      rw [Set.ncard_eq_toFinset_card' A]; omega
  rw [Nat.card_eq_fintype_card]; omega

end FiniteGroupExplicit

section FiniteGroupImplicit

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- Every member of `sumFreeHierarchy G k` in a finite group `G` has cardinality at most
`sumFreeHierarchyCard G k`. -/
theorem le_sumFreeHierarchyCard {k : ℕ} {A : Set G} (hA : A ∈ sumFreeHierarchy G k) :
    A.ncard ≤ sumFreeHierarchyCard G k :=
  le_csSup (bddAbove_image_ncard_sumFreeHierarchy G k) ⟨A, hA, rfl⟩

/-- If `A ∈ sumFreeHierarchy G k` satisfies `sumFreeHierarchyCard G k ≤ A.ncard` in a finite group
`G`, then `A ∈ extremalSumFreeHierarchy G k`. -/
theorem mem_extremalSumFreeHierarchy_of_le_ncard {k : ℕ} {A : Set G}
    (hA : A ∈ sumFreeHierarchy G k) (hle : sumFreeHierarchyCard G k ≤ A.ncard) :
    A ∈ extremalSumFreeHierarchy G k :=
  ⟨hA, (le_sumFreeHierarchyCard hA).antisymm hle⟩

/-- Whenever `sumFreeHierarchy G k` is nonempty in a finite group `G`, the maximum
`sumFreeHierarchyCard G k` is attained by some `A ∈ extremalSumFreeHierarchy G k`. -/
theorem exists_mem_extremalSumFreeHierarchy {k : ℕ} (hne : (sumFreeHierarchy G k).Nonempty) :
    ∃ A ∈ extremalSumFreeHierarchy G k, A.ncard = sumFreeHierarchyCard G k := by
  obtain ⟨A, hA, hcard⟩ :=
    (hne.image Set.ncard).csSup_mem (finite_image_ncard_sumFreeHierarchy G k)
  exact ⟨A, ⟨hA, hcard⟩, hcard⟩

/-- In a finite group `G`, `extremalSumFreeHierarchy G k` is nonempty if and only if
`sumFreeHierarchy G k` is nonempty. -/
theorem extremalSumFreeHierarchy_nonempty_iff {k : ℕ} :
    (extremalSumFreeHierarchy G k).Nonempty ↔ (sumFreeHierarchy G k).Nonempty :=
  ⟨fun ⟨A, hA⟩ ↦ ⟨A, hA.1⟩, fun hne ↦
    let ⟨A, hA, _⟩ := exists_mem_extremalSumFreeHierarchy hne; ⟨A, hA⟩⟩

/-- For `1 ≤ k`, the empty set never belongs to `sumFreeHierarchy G k` in a finite group `G`. -/
theorem empty_notMem_sumFreeHierarchy {k : ℕ} (hk : 1 ≤ k) :
    (∅ : Set G) ∉ sumFreeHierarchy G k := fun hempty ↦ by
  have hmem1 := sumFreeHierarchy_antitone G hk hempty
  obtain ⟨B, hB⟩ := extremalSumFreeHierarchy_nonempty_iff.mpr (sumFreeHierarchy_zero_nonempty G)
  exact hmem1.2 ⟨B, hB, Set.empty_subset B⟩

/-- Every subset in `sumFreeHierarchy G k` for `1 ≤ k` has positive cardinality. -/
theorem ncard_pos_of_mem_sumFreeHierarchy {k : ℕ} (hk : 1 ≤ k) {A : Set G}
    (hA : A ∈ sumFreeHierarchy G k) : 0 < A.ncard :=
  (Set.ncard_pos (Set.toFinite A)).mpr (Set.nonempty_iff_ne_empty.mpr fun h0 ↦
    empty_notMem_sumFreeHierarchy hk (h0 ▸ hA))

/-- For `1 ≤ k` in a finite group `G`, `sumFreeHierarchyCard G k = 0` holds if and only if
`sumFreeHierarchy G k = ∅`. -/
theorem sumFreeHierarchyCard_eq_zero_iff_eq_empty {k : ℕ} (hk : 1 ≤ k) :
    sumFreeHierarchyCard G k = 0 ↔ sumFreeHierarchy G k = ∅ := by
  refine ⟨fun h0 ↦ Set.eq_empty_iff_forall_notMem.mpr fun A hA ↦ ?_,
    fun hempty ↦ by simp [sumFreeHierarchyCard_def, hempty]⟩
  have hpos := ncard_pos_of_mem_sumFreeHierarchy hk hA
  have hle := h0 ▸ le_sumFreeHierarchyCard hA
  omega

/-- Strict decrease from `k` to `k + 1` whenever `sumFreeHierarchy G (k + 1)` is nonempty. -/
theorem sumFreeHierarchyCard_succ_lt {k : ℕ} (hne : (sumFreeHierarchy G (k + 1)).Nonempty) :
    sumFreeHierarchyCard G (k + 1) < sumFreeHierarchyCard G k := by
  obtain ⟨A, hAext, hAcard⟩ := exists_mem_extremalSumFreeHierarchy hne
  have hle : A.ncard ≤ sumFreeHierarchyCard G k := le_sumFreeHierarchyCard hAext.1.1
  have hne_card : A.ncard ≠ sumFreeHierarchyCard G k := fun heq ↦
    hAext.1.2 ⟨A, ⟨hAext.1.1, heq⟩, Set.Subset.rfl⟩
  omega

/-- Strict decrease `sumFreeHierarchyCard G k < sumFreeHierarchyCard G (k - 1)` for `1 ≤ k`
whenever `sumFreeHierarchy G k` is nonempty. -/
theorem sumFreeHierarchyCard_lt_pred {k : ℕ} (hk : 1 ≤ k)
    (hne : (sumFreeHierarchy G k).Nonempty) :
    sumFreeHierarchyCard G k < sumFreeHierarchyCard G (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simpa using sumFreeHierarchyCard_succ_lt hne

/-- Every maximum-size sum-free subset `B ∈ extremalSumFreeHierarchy G 0` of a finite group `G` is
inclusion-maximal sum-free (`B.IsMaximalSumFree`). -/
theorem isMaximalSumFree_of_mem_extremalSumFreeHierarchy_zero {B : Set G}
    (hB : B ∈ extremalSumFreeHierarchy G 0) : B.IsMaximalSumFree := by
  rw [Set.isMaximalSumFree_iff_maximal]
  refine ⟨hB.1, fun C hCsf hBC ↦ ?_⟩
  have hle : C.ncard ≤ B.ncard := (le_sumFreeHierarchyCard hCsf).trans_eq hB.2.symm
  exact (Set.eq_of_subset_of_ncard_le hBC hle (Set.toFinite C)).symm.subset

end FiniteGroupImplicit

/-- Level `0` of `extremalSumFreeHierarchy G` is nonempty for every finite `G`. -/
theorem extremalSumFreeHierarchy_zero_nonempty (G : Type*) [AddCommGroup G] [Finite G] :
    (extremalSumFreeHierarchy G 0).Nonempty :=
  extremalSumFreeHierarchy_nonempty_iff.mpr (sumFreeHierarchy_zero_nonempty G)

/-- In a finite group `G`, `sumFreeHierarchyCard G` is antitone in the level `k`. -/
theorem sumFreeHierarchyCard_antitone (G : Type*) [AddCommGroup G] [Finite G] :
    Antitone (sumFreeHierarchyCard G) :=
  fun _ _ hkl ↦ sumFreeHierarchyCard_le_of_forall fun _ hA ↦
    le_sumFreeHierarchyCard (sumFreeHierarchy_antitone G hkl hA)

/-- In any nontrivial finite additive commutative group `G`, `0 < sumFreeHierarchyCard G 0`. -/
theorem sumFreeHierarchyCard_zero_pos (G : Type*) [AddCommGroup G] [Nontrivial G] [Finite G] :
    0 < sumFreeHierarchyCard G 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : G)
  have hle := le_sumFreeHierarchyCard (G := G) (k := 0)
    (Set.isSumFree_singleton_iff.mpr fun h ↦ hx (add_eq_left.mp h))
  rw [Set.ncard_singleton] at hle; omega

/-- For a finite group `G`, `sumFreeHierarchyCard G 0 = 0` iff `Subsingleton G`. -/
theorem sumFreeHierarchyCard_zero_eq_zero_iff_subsingleton {G : Type*} [AddCommGroup G]
    [Finite G] : sumFreeHierarchyCard G 0 = 0 ↔ Subsingleton G := by
  refine ⟨fun h0 ↦ by_contra fun hnot ↦ ?_, fun _ ↦ ?_⟩
  · have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hnot
    have hpos := sumFreeHierarchyCard_zero_pos G; omega
  · have hle := two_mul_sumFreeHierarchyCard_le_card G 0
    have hcard : Nat.card G = 1 := Nat.card_unique; omega

end SumFreeHierarchy

namespace AddEquiv

section HierarchyInvariance

variable {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]

private lemma image_ncard_eq_of_mem_iff (e : G₁ ≃+ G₂) {S₁ : Set (Set G₁)} {S₂ : Set (Set G₂)}
    (hiff : ∀ A : Set G₁, e '' A ∈ S₂ ↔ A ∈ S₁) :
    Set.ncard '' S₁ = Set.ncard '' S₂ := by
  ext m; simp only [Set.mem_image]
  refine ⟨fun ⟨A, hA, h⟩ ↦ ⟨e '' A, (hiff A).mpr hA,
    (Set.ncard_image_of_injective A e.injective).trans h⟩,
    fun ⟨B, hB, h⟩ ↦ ⟨e.symm '' B, (hiff _).mp ?_,
      (Set.ncard_image_of_injective B e.symm.injective).trans h⟩⟩
  have hpre : e '' (e.symm '' B) = B := by ext y; simp
  rwa [hpre]

private lemma sumFreeHierarchy_invariance_aux (e : G₁ ≃+ G₂) :
    ∀ k : ℕ, (∀ A : Set G₁, e '' A ∈ sumFreeHierarchy G₂ k ↔ A ∈ sumFreeHierarchy G₁ k) ∧
      sumFreeHierarchyCard G₁ k = sumFreeHierarchyCard G₂ k := by
  intro k; induction k with
  | zero =>
    have himg : ∀ A : Set G₁, e '' A ∈ sumFreeHierarchy G₂ 0 ↔ A ∈ sumFreeHierarchy G₁ 0 :=
      fun _ ↦ e.isSumFree_image_iff
    exact ⟨himg, congrArg sSup (image_ncard_eq_of_mem_iff e himg)⟩
  | succ k ih =>
    obtain ⟨hmem_k, hcard_k⟩ := ih
    have hext_k : ∀ B : Set G₁,
        e '' B ∈ extremalSumFreeHierarchy G₂ k ↔ B ∈ extremalSumFreeHierarchy G₁ k := fun B ↦ by
      rw [mem_extremalSumFreeHierarchy_iff, mem_extremalSumFreeHierarchy_iff, hmem_k,
        Set.ncard_image_of_injective B e.injective, hcard_k]
    have hmem_succ : ∀ A : Set G₁,
        e '' A ∈ sumFreeHierarchy G₂ (k + 1) ↔ A ∈ sumFreeHierarchy G₁ (k + 1) := fun A ↦ by
      rw [mem_sumFreeHierarchy_succ_iff, mem_sumFreeHierarchy_succ_iff, hmem_k]
      refine and_congr_right fun _ ↦ not_congr ⟨?_, ?_⟩
      · rintro ⟨B', hB'ext, hAB'⟩
        have hpre : e '' (e.symm '' B') = B' := by ext y; simp
        exact ⟨e.symm '' B', (hext_k _).mp (hpre.symm ▸ hB'ext),
          fun a ha ↦ ⟨e a, hAB' ⟨a, ha, rfl⟩, e.symm_apply_apply a⟩⟩
      · exact fun ⟨B, hBext, hAB⟩ ↦ ⟨e '' B, (hext_k B).mpr hBext, Set.image_mono hAB⟩
    exact ⟨hmem_succ, congrArg sSup (image_ncard_eq_of_mem_iff e hmem_succ)⟩

/-- Additive group isomorphisms preserve membership in `sumFreeHierarchy` at every level `k`. -/
theorem mem_sumFreeHierarchy_image_iff (e : G₁ ≃+ G₂) {k : ℕ} {A : Set G₁} :
    e '' A ∈ sumFreeHierarchy G₂ k ↔ A ∈ sumFreeHierarchy G₁ k :=
  (sumFreeHierarchy_invariance_aux e k).1 A

/-- Isomorphic additive commutative groups have equal `sumFreeHierarchyCard` at every level `k`. -/
theorem sumFreeHierarchyCard_eq (e : G₁ ≃+ G₂) (k : ℕ) :
    sumFreeHierarchyCard G₁ k = sumFreeHierarchyCard G₂ k :=
  (sumFreeHierarchy_invariance_aux e k).2

/-- Additive group isomorphisms preserve membership in `extremalSumFreeHierarchy` at every level
`k`. -/
theorem mem_extremalSumFreeHierarchy_image_iff (e : G₁ ≃+ G₂) {k : ℕ} {A : Set G₁} :
    e '' A ∈ extremalSumFreeHierarchy G₂ k ↔ A ∈ extremalSumFreeHierarchy G₁ k := by
  rw [mem_extremalSumFreeHierarchy_iff, mem_extremalSumFreeHierarchy_iff,
    mem_sumFreeHierarchy_image_iff e, Set.ncard_image_of_injective A e.injective,
    sumFreeHierarchyCard_eq e k]

end HierarchyInvariance

end AddEquiv

namespace Set

/-- Automorphism-isomorphic subsets of `G` belong to the same levels of `sumFreeHierarchy G`. -/
theorem IsAddAutIso.mem_sumFreeHierarchy_iff {G : Type*} [AddCommGroup G] {A B : Set G}
    (h : IsAddAutIso A B) {k : ℕ} :
    A ∈ sumFreeHierarchy G k ↔ B ∈ sumFreeHierarchy G k := by
  obtain ⟨e, rfl⟩ := h; exact (AddEquiv.mem_sumFreeHierarchy_image_iff e).symm

/-- Automorphism-isomorphic subsets of `G` belong to the same levels of
`extremalSumFreeHierarchy G`. -/
theorem IsAddAutIso.mem_extremalSumFreeHierarchy_iff {G : Type*} [AddCommGroup G] {A B : Set G}
    (h : IsAddAutIso A B) {k : ℕ} :
    A ∈ extremalSumFreeHierarchy G k ↔ B ∈ extremalSumFreeHierarchy G k := by
  obtain ⟨e, rfl⟩ := h; exact (AddEquiv.mem_extremalSumFreeHierarchy_image_iff e).symm

end Set

/-! ### 3. Residue intervals, middle cuboids, and structured sets -/

namespace Nat

/-- Every prime `p ≥ 11` satisfying `p % 3 = 2` has `2 ≤ (p + 1) / 6` and
`p = 6 * ((p + 1) / 6) - 1`. -/
theorem eq_six_mul_div_sub_one {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (hmod : p % 3 = 2) :
    2 ≤ (p + 1) / 6 ∧ p = 6 * ((p + 1) / 6) - 1 := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  omega

/-- Every prime `p ≥ 11` satisfying `p % 3 = 2` can be written as `p = 6 * m - 1` for some
`m ≥ 2`. -/
theorem exists_eq_six_mul_sub_one {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (hmod : p % 3 = 2) :
    ∃ m : ℕ, 2 ≤ m ∧ p = 6 * m - 1 :=
  ⟨(p + 1) / 6, eq_six_mul_div_sub_one hp hp11 hmod⟩

end Nat

namespace ZMod

section IccSet

/-- The modular residue interval `[a, b]` in `ZMod p`, defined as the image of `Set.Icc a b ⊆ ℕ`
under `Nat.cast : ℕ → ZMod p`. -/
def iccSet (p a b : ℕ) : Set (ZMod p) := (Nat.cast : ℕ → ZMod p) '' Set.Icc a b

theorem iccSet_def (p a b : ℕ) : iccSet p a b = (Nat.cast : ℕ → ZMod p) '' Set.Icc a b := rfl

@[simp, grind =]
theorem mem_iccSet_iff {p a b : ℕ} {x : ZMod p} :
    x ∈ iccSet p a b ↔ ∃ k : ℕ, (a ≤ k ∧ k ≤ b) ∧ (k : ZMod p) = x := by simp [iccSet_def]

/-- Natural-cast membership constructor for `ZMod.iccSet`. -/
theorem natCast_mem_iccSet {p a b k : ℕ} (hak : a ≤ k) (hkb : k ≤ b) :
    (k : ZMod p) ∈ iccSet p a b := ⟨k, ⟨hak, hkb⟩, rfl⟩

/-- Monotonicity of `ZMod.iccSet` in its endpoints. -/
theorem iccSet_mono {p a₁ b₁ a₂ b₂ : ℕ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    iccSet p a₁ b₁ ⊆ iccSet p a₂ b₂ := Set.image_mono (Set.Icc_subset_Icc ha hb)

/-- Adjacent or overlapping residue intervals merge into a single residue interval. -/
theorem iccSet_union_eq {p a b c d : ℕ} (hac : a ≤ c) (hcb : c ≤ b + 1) (hbd : b ≤ d) :
    iccSet p a b ∪ iccSet p c d = iccSet p a d := by
  rw [iccSet_def, iccSet_def, iccSet_def, ← Set.image_union]; congr 1
  ext k; simp only [Set.mem_union, Set.mem_Icc]; omega

/-- When `b < p`, an element `x : ZMod p` belongs to `ZMod.iccSet p a b` if and only if
`a ≤ x.val ∧ x.val ≤ b`. -/
theorem mem_iccSet_iff_val {p a b : ℕ} (hb : b < p) {x : ZMod p} :
    x ∈ iccSet p a b ↔ a ≤ x.val ∧ x.val ≤ b := by
  have : NeZero p := ⟨by omega⟩
  refine ⟨?_, fun ⟨hax, hxb⟩ ↦ ⟨x.val, ⟨hax, hxb⟩, ZMod.natCast_zmod_val x⟩⟩
  rintro ⟨k, ⟨hak, hkb⟩, rfl⟩
  rw [ZMod.val_natCast_of_lt (by omega)]; exact ⟨hak, hkb⟩

/-- When `a ≤ b` and `b < p`, `(ZMod.iccSet p a b).ncard = b + 1 - a`. -/
theorem ncard_iccSet {p a b : ℕ} (hab : a ≤ b) (hb : b < p) :
    (iccSet p a b).ncard = b + 1 - a := by
  have : NeZero p := ⟨by omega⟩
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod p) (Set.Icc a b) := fun u hu v hv huv ↦ by
    rw [Set.mem_Icc] at hu hv
    have hval := congrArg ZMod.val huv
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  have hIcc : (Set.Icc a b : Set ℕ) = (Finset.Icc a b : Finset ℕ) := (Finset.coe_Icc a b).symm
  rw [iccSet_def, hinj.ncard_image, hIcc, Set.ncard_coe_finset, Nat.card_Icc]

/-- Pointwise negation of `ZMod.iccSet p a b` for `1 ≤ a ≤ b < p` equals
`ZMod.iccSet p (p - b) (p - a)`. -/
theorem neg_iccSet {p a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b < p) :
    -(iccSet p a b) = iccSet p (p - b) (p - a) := by
  have hcast_sub : ∀ k : ℕ, k ≤ p → (((p - k : ℕ) : ZMod p) : ZMod p) = -(k : ZMod p) :=
    fun k hkp ↦ eq_neg_of_add_eq_zero_left <| by
      rw [← Nat.cast_add, Nat.sub_add_cancel hkp, ZMod.natCast_self]
  ext x; simp only [Set.mem_neg, mem_iccSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, ⟨hak, hkb⟩, hkx⟩
    exact ⟨p - k, ⟨by omega, by omega⟩, by rw [hcast_sub k (by omega), hkx, neg_neg]⟩
  · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
    exact ⟨p - k, ⟨by omega, by omega⟩, hcast_sub k (by omega)⟩

/-- For `p = 6 * m - 1` (`1 ≤ m`), `[2 * m, 4 * m - 1]` in `ZMod p` is symmetric under negation. -/
theorem neg_iccSet_two_mul_four_mul_sub_one {p m : ℕ} (hm : 1 ≤ m) (hp : p = 6 * m - 1) :
    -(iccSet p (2 * m) (4 * m - 1)) = iccSet p (2 * m) (4 * m - 1) := by
  rw [neg_iccSet (by omega) (by omega) (by omega)]; congr 1 <;> omega

/-- For `p = 6 * m - 1` (`2 ≤ m`), `-[2 * m - 1, 4 * m - 3] = [2 * m + 2, 4 * m]` in `ZMod p`. -/
theorem neg_iccSet_two_mul_sub_one_four_mul_sub_three {p m : ℕ} (hm : 2 ≤ m)
    (hp : p = 6 * m - 1) :
    -(iccSet p (2 * m - 1) (4 * m - 3)) = iccSet p (2 * m + 2) (4 * m) := by
  rw [neg_iccSet (by omega) (by omega) (by omega)]; congr 1 <;> omega

/-- Any modular residue interval `[a, b]` in `ZMod p` satisfying `b < p`, `b < 2 * a`, and
`2 * b < p + a` is sum-free. -/
theorem isSumFree_iccSet_of_bounds {p a b : ℕ} (hb : b < p) (hlo : b < 2 * a)
    (hhi : 2 * b < p + a) : (iccSet p a b).IsSumFree := by
  have : NeZero p := ⟨by omega⟩
  rw [Set.isSumFree_iff]; intro x hx y hy hxy
  obtain ⟨hx1, hx2⟩ := (mem_iccSet_iff_val hb).mp hx
  obtain ⟨hy1, hy2⟩ := (mem_iccSet_iff_val hb).mp hy
  obtain ⟨hxy1, hxy2⟩ := (mem_iccSet_iff_val hb).mp hxy
  rw [ZMod.val_add] at hxy1 hxy2
  by_cases hlt : x.val + y.val < p
  · rw [Nat.mod_eq_of_lt hlt] at hxy2; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hxy1; omega

/-- Whenever `p % 3 = 2`, `[(p + 1) / 3, (2 * p - 1) / 3]` in `ZMod p` has cardinality
`(p + 1) / 3`. -/
theorem ncard_iccSet_middle {p : ℕ} (hmod : p % 3 = 2) :
    (iccSet p ((p + 1) / 3) ((2 * p - 1) / 3)).ncard = (p + 1) / 3 := by
  rw [ncard_iccSet (by omega) (by omega)]; omega

/-- Whenever `p % 3 = 2`, `[(p + 1) / 3, (2 * p - 1) / 3]` in `ZMod p` is sum-free. -/
theorem isSumFree_iccSet_middle {p : ℕ} (hmod : p % 3 = 2) :
    (iccSet p ((p + 1) / 3) ((2 * p - 1) / 3)).IsSumFree :=
  isSumFree_iccSet_of_bounds (by omega) (by omega) (by omega)

/-- For `p = 6 * m - 1` (`1 ≤ m`), `[2 * m, 4 * m - 1]` in `ZMod p` is sum-free. -/
theorem isSumFree_iccSet_two_mul_four_mul_sub_one {p m : ℕ} (hm : 1 ≤ m) (hp : p = 6 * m - 1) :
    (iccSet p (2 * m) (4 * m - 1)).IsSumFree :=
  isSumFree_iccSet_of_bounds (by omega) (by omega) (by omega)

/-- For `p = 6 * m - 1` (`2 ≤ m`), `[2 * m - 1, 4 * m - 3]` in `ZMod p` has cardinality
`2 * m - 1`. -/
theorem ncard_iccSet_two_mul_sub_one_four_mul_sub_three {p m : ℕ} (hm : 2 ≤ m)
    (hp : p = 6 * m - 1) :
    (iccSet p (2 * m - 1) (4 * m - 3)).ncard = 2 * m - 1 := by
  rw [ncard_iccSet (by omega) (by omega)]; omega

/-- For `p = 6 * m - 1` (`2 ≤ m`), `[2 * m - 1, 4 * m - 3]` in `ZMod p` is sum-free. -/
theorem isSumFree_iccSet_two_mul_sub_one_four_mul_sub_three {p m : ℕ} (hm : 2 ≤ m)
    (hp : p = 6 * m - 1) :
    (iccSet p (2 * m - 1) (4 * m - 3)).IsSumFree :=
  isSumFree_iccSet_of_bounds (by omega) (by omega) (by omega)

/-- Whenever `8 ≤ p` and `p % 3 = 2`, `[(p - 2) / 3, (2 * p - 7) / 3]` in `ZMod p` has cardinality
`(p - 2) / 3`. -/
theorem ncard_iccSet_sub_two_div_three {p : ℕ} (hp8 : 8 ≤ p) (hmod : p % 3 = 2) :
    (iccSet p ((p - 2) / 3) ((2 * p - 7) / 3)).ncard = (p - 2) / 3 := by
  rw [ncard_iccSet (by omega) (by omega)]; omega

/-- Whenever `8 ≤ p` and `p % 3 = 2`, `[(p - 2) / 3, (2 * p - 7) / 3]` in `ZMod p` is sum-free. -/
theorem isSumFree_iccSet_sub_two_div_three {p : ℕ} (hp8 : 8 ≤ p) (hmod : p % 3 = 2) :
    (iccSet p ((p - 2) / 3) ((2 * p - 7) / 3)).IsSumFree :=
  isSumFree_iccSet_of_bounds (by omega) (by omega) (by omega)

end IccSet

section MiddleCuboid

/-- The standard middle-third cuboid `[(p + 1) / 3, (2 * p - 1) / 3] × (ZMod p)^(n - 1)` in
`Fin n → ZMod p`. -/
def middleCuboid (p n : ℕ) : Set (Fin n → ZMod p) :=
  {x : Fin n → ZMod p | ∀ h : 0 < n, x ⟨0, h⟩ ∈ iccSet p ((p + 1) / 3) ((2 * p - 1) / 3)}

theorem middleCuboid_def (p n : ℕ) :
    middleCuboid p n =
      {x : Fin n → ZMod p | ∀ h : 0 < n, x ⟨0, h⟩ ∈ iccSet p ((p + 1) / 3) ((2 * p - 1) / 3)} :=
  rfl

@[simp, grind =]
theorem mem_middleCuboid_iff {p n : ℕ} {x : Fin n → ZMod p} :
    x ∈ middleCuboid p n ↔
      ∀ h : 0 < n, x ⟨0, h⟩ ∈ iccSet p ((p + 1) / 3) ((2 * p - 1) / 3) := Iff.rfl

/-- For `1 ≤ n`, membership in `ZMod.middleCuboid p n` depends only on the `0`-th coordinate. -/
theorem mem_middleCuboid_iff_of_one_le {p n : ℕ} (hn : 1 ≤ n) {x : Fin n → ZMod p} :
    x ∈ middleCuboid p n ↔ x ⟨0, hn⟩ ∈ iccSet p ((p + 1) / 3) ((2 * p - 1) / 3) :=
  ⟨fun h ↦ h hn, fun h _ ↦ h⟩

/-- Under `ZMod.headTailLinearEquiv p hn`, `ZMod.middleCuboid p n` maps onto
`ZMod.iccSet p ((p + 1) / 3) ((2 * p - 1) / 3) ×ˢ Set.univ`. -/
theorem image_headTailLinearEquiv_middleCuboid (p : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    headTailLinearEquiv p hn '' middleCuboid p n =
      iccSet p ((p + 1) / 3) ((2 * p - 1) / 3) ×ˢ Set.univ := by
  ext ⟨c, y⟩; simp only [Set.mem_image, Set.mem_prod, Set.mem_univ, and_true]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hc ↦ ⟨(headTailLinearEquiv p hn).symm (c, y), ?_,
    (headTailLinearEquiv p hn).apply_symm_apply (c, y)⟩⟩
  · have hc : x ⟨0, hn⟩ = c := congrArg Prod.fst hxy
    exact hc ▸ (mem_middleCuboid_iff_of_one_le hn).mp hx
  · rwa [mem_middleCuboid_iff_of_one_le hn, headTailLinearEquiv_symm_apply_zero]

/-- For `p % 3 = 2` and `1 ≤ n`, `(ZMod.middleCuboid p n).ncard = (p + 1) / 3 * p ^ (n - 1)`. -/
theorem ncard_middleCuboid {p n : ℕ} (hmod : p % 3 = 2) (hn : 1 ≤ n) :
    (middleCuboid p n).ncard = (p + 1) / 3 * p ^ (n - 1) := by
  have : NeZero p := ⟨by omega⟩
  rw [← Set.ncard_image_of_injective _ (headTailLinearEquiv p hn).injective,
    image_headTailLinearEquiv_middleCuboid, Set.ncard_prod, ncard_iccSet_middle hmod,
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ZMod.card]

/-- For `p % 3 = 2` and `1 ≤ n`, `ZMod.middleCuboid p n` is sum-free. -/
theorem isSumFree_middleCuboid {p n : ℕ} (hmod : p % 3 = 2) (hn : 1 ≤ n) :
    (middleCuboid p n).IsSumFree := by
  let π : (Fin n → ZMod p) →+ ZMod p := Pi.evalAddMonoidHom (fun _ ↦ ZMod p) ⟨0, hn⟩
  have hpre : middleCuboid p n = π ⁻¹' iccSet p ((p + 1) / 3) ((2 * p - 1) / 3) :=
    Set.ext fun _ ↦ mem_middleCuboid_iff_of_one_le hn
  exact hpre ▸ (isSumFree_iccSet_middle hmod).preimage π

end MiddleCuboid

section CanonicalVeryStructured

/-- The canonical very structured subset of `Fin n → ZMod p` associated to a subset
`P ⊆ Fin (n - 1) → ZMod p` (with `m := (p + 1) / 6`), corresponding under
`ZMod.headTailLinearEquiv p hn` (`1 ≤ n`) to
`{(2m - 1, 0)} ∪ ({2m} × Pᶜ) ∪ ([2m + 1, 4m - 3] × univ) ∪ ({4m - 2} × {0}ᶜ) ∪ ({4m - 1} × P)`. -/
def canonicalVeryStructured (p n : ℕ) (P : Set (Fin (n - 1) → ZMod p)) :
    Set (Fin n → ZMod p) :=
  let m := (p + 1) / 6
  {x : Fin n → ZMod p | ∃ hn : 1 ≤ n,
    let c : ZMod p := x ⟨0, hn⟩
    let y : Fin (n - 1) → ZMod p := fun i ↦ x ⟨i.1 + 1, by omega⟩
    (c = ((2 * m - 1 : ℕ) : ZMod p) ∧ y = 0) ∨
      (c = ((2 * m : ℕ) : ZMod p) ∧ y ∉ P) ∨
      c ∈ iccSet p (2 * m + 1) (4 * m - 3) ∨
      (c = ((4 * m - 2 : ℕ) : ZMod p) ∧ y ≠ 0) ∨
      (c = ((4 * m - 1 : ℕ) : ZMod p) ∧ y ∈ P)}

theorem canonicalVeryStructured_def (p n : ℕ) (P : Set (Fin (n - 1) → ZMod p)) :
    canonicalVeryStructured p n P =
      let m := (p + 1) / 6
      {x : Fin n → ZMod p | ∃ hn : 1 ≤ n,
        let c : ZMod p := x ⟨0, hn⟩
        let y : Fin (n - 1) → ZMod p := fun i ↦ x ⟨i.1 + 1, by omega⟩
        (c = ((2 * m - 1 : ℕ) : ZMod p) ∧ y = 0) ∨
          (c = ((2 * m : ℕ) : ZMod p) ∧ y ∉ P) ∨
          c ∈ iccSet p (2 * m + 1) (4 * m - 3) ∨
          (c = ((4 * m - 2 : ℕ) : ZMod p) ∧ y ≠ 0) ∨
          (c = ((4 * m - 1 : ℕ) : ZMod p) ∧ y ∈ P)} := rfl

/-- Characterization of membership in `ZMod.canonicalVeryStructured p n P` for `1 ≤ n`. -/
theorem mem_canonicalVeryStructured_iff_of_one_le {p n : ℕ} (hn : 1 ≤ n)
    {P : Set (Fin (n - 1) → ZMod p)} {x : Fin n → ZMod p} :
    x ∈ canonicalVeryStructured p n P ↔
      let m := (p + 1) / 6
      let c := (headTailLinearEquiv p hn x).1
      let y := (headTailLinearEquiv p hn x).2
      (c = ((2 * m - 1 : ℕ) : ZMod p) ∧ y = 0) ∨
        (c = ((2 * m : ℕ) : ZMod p) ∧ y ∉ P) ∨
        c ∈ iccSet p (2 * m + 1) (4 * m - 3) ∨
        (c = ((4 * m - 2 : ℕ) : ZMod p) ∧ y ≠ 0) ∨
        (c = ((4 * m - 1 : ℕ) : ZMod p) ∧ y ∈ P) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hn, h⟩⟩

@[simp, grind =]
theorem headTailLinearEquiv_symm_mem_canonicalVeryStructured_iff {p n : ℕ} (hn : 1 ≤ n)
    {P : Set (Fin (n - 1) → ZMod p)} {cy : ZMod p × (Fin (n - 1) → ZMod p)} :
    (headTailLinearEquiv p hn).symm cy ∈ canonicalVeryStructured p n P ↔
      let m := (p + 1) / 6
      (cy.1 = ((2 * m - 1 : ℕ) : ZMod p) ∧ cy.2 = 0) ∨
        (cy.1 = ((2 * m : ℕ) : ZMod p) ∧ cy.2 ∉ P) ∨
        cy.1 ∈ iccSet p (2 * m + 1) (4 * m - 3) ∨
        (cy.1 = ((4 * m - 2 : ℕ) : ZMod p) ∧ cy.2 ≠ 0) ∨
        (cy.1 = ((4 * m - 1 : ℕ) : ZMod p) ∧ cy.2 ∈ P) := by
  rw [mem_canonicalVeryStructured_iff_of_one_le hn, (headTailLinearEquiv p hn).apply_symm_apply]

/-- Under `ZMod.headTailLinearEquiv p hn`, `ZMod.canonicalVeryStructured p n P` decomposes into the
five fiber slices over `2m - 1`, `2m`, `[2m + 1, 4m - 3]`, `4m - 2`, and `4m - 1`. -/
theorem image_headTailLinearEquiv_canonicalVeryStructured (p : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (P : Set (Fin (n - 1) → ZMod p)) :
    headTailLinearEquiv p hn '' canonicalVeryStructured p n P =
      let m := (p + 1) / 6
      {(((2 * m - 1 : ℕ) : ZMod p), (0 : Fin (n - 1) → ZMod p))} ∪
        {((2 * m : ℕ) : ZMod p)} ×ˢ Pᶜ ∪
        iccSet p (2 * m + 1) (4 * m - 3) ×ˢ Set.univ ∪
        {((4 * m - 2 : ℕ) : ZMod p)} ×ˢ {(0 : Fin (n - 1) → ZMod p)}ᶜ ∪
        {((4 * m - 1 : ℕ) : ZMod p)} ×ˢ P := by
  ext ⟨c, y⟩
  constructor
  · rintro ⟨x, hx, hxy⟩
    have hx' := (mem_canonicalVeryStructured_iff_of_one_le hn).mp hx
    dsimp only at hx'; rw [hxy] at hx'
    simpa only [Set.mem_union, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_prod,
      Set.mem_compl_iff, Set.mem_univ, and_true, or_assoc] using hx'
  · intro hmem
    refine ⟨(headTailLinearEquiv p hn).symm (c, y), ?_,
      (headTailLinearEquiv p hn).apply_symm_apply (c, y)⟩
    rw [headTailLinearEquiv_symm_mem_canonicalVeryStructured_iff hn]
    simpa only [Set.mem_union, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_prod,
      Set.mem_compl_iff, Set.mem_univ, and_true, or_assoc] using hmem

private lemma ncard_canonicalVeryStructured_of_eq_six_mul_sub_one {p m n : ℕ} (hm : 2 ≤ m)
    (hp : p = 6 * m - 1) (hn : 1 ≤ n) (P : Set (Fin (n - 1) → ZMod p)) :
    (canonicalVeryStructured p n P).ncard = (2 * m - 1) * p ^ (n - 1) := by
  have : NeZero p := ⟨by omega⟩
  let W := Fin (n - 1) → ZMod p
  have hm_eq : (p + 1) / 6 = m := by omega
  let S₁ : Set (ZMod p × W) := {(((2 * m - 1 : ℕ) : ZMod p), (0 : W))}
  let S₂ : Set (ZMod p × W) := {((2 * m : ℕ) : ZMod p)} ×ˢ Pᶜ
  let S₃ : Set (ZMod p × W) := iccSet p (2 * m + 1) (4 * m - 3) ×ˢ Set.univ
  let S₄ : Set (ZMod p × W) := {((4 * m - 2 : ℕ) : ZMod p)} ×ˢ {(0 : W)}ᶜ
  let S₅ : Set (ZMod p × W) := {((4 * m - 1 : ℕ) : ZMod p)} ×ˢ P
  have hval_fst : ∀ cy : ZMod p × W,
      (cy ∈ S₁ → cy.1.val = 2 * m - 1) ∧ (cy ∈ S₂ → cy.1.val = 2 * m) ∧
      (cy ∈ S₃ → 2 * m + 1 ≤ cy.1.val ∧ cy.1.val ≤ 4 * m - 3) ∧
      (cy ∈ S₄ → cy.1.val = 4 * m - 2) ∧ (cy ∈ S₅ → cy.1.val = 4 * m - 1) := by
    intro ⟨c, _⟩
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ (mem_iccSet_iff_val (by omega)).mp h.1,
      fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [(Prod.mk.inj (Set.mem_singleton_iff.mp h)).1, ZMod.val_natCast_of_lt (by omega)]
    · rw [Set.mem_singleton_iff.mp h.1, ZMod.val_natCast_of_lt (by omega)]
    · rw [Set.mem_singleton_iff.mp h.1, ZMod.val_natCast_of_lt (by omega)]
    · rw [Set.mem_singleton_iff.mp h.1, ZMod.val_natCast_of_lt (by omega)]
  have hd12 : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun cy h1 h2 ↦ by
    have := (hval_fst cy).1 h1; have := (hval_fst cy).2.1 h2; omega
  have hd12_3 : Disjoint (S₁ ∪ S₂) S₃ := Set.disjoint_left.mpr fun cy h12 h3 ↦ by
    have := (hval_fst cy).2.2.1 h3
    rcases h12 with h1 | h2 <;> [have := (hval_fst cy).1 h1; have := (hval_fst cy).2.1 h2] <;> omega
  have hd123_4 : Disjoint (S₁ ∪ S₂ ∪ S₃) S₄ := Set.disjoint_left.mpr fun cy h123 h4 ↦ by
    have := (hval_fst cy).2.2.2.1 h4
    rcases h123 with (h1 | h2) | h3
      <;> [have := (hval_fst cy).1 h1; have := (hval_fst cy).2.1 h2;
           have := (hval_fst cy).2.2.1 h3] <;> omega
  have hd1234_5 : Disjoint (S₁ ∪ S₂ ∪ S₃ ∪ S₄) S₅ := Set.disjoint_left.mpr fun cy h1234 h5 ↦ by
    have := (hval_fst cy).2.2.2.2 h5
    rcases h1234 with ((h1 | h2) | h3) | h4
      <;> [have := (hval_fst cy).1 h1; have := (hval_fst cy).2.1 h2;
           have := (hval_fst cy).2.2.1 h3; have := (hval_fst cy).2.2.2.1 h4] <;> omega
  have hW_card : Nat.card W = p ^ (n - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ZMod.card]
  have hP_le : P.ncard ≤ p ^ (n - 1) :=
    (Set.ncard_le_ncard (Set.subset_univ P)).trans_eq (by rw [Set.ncard_univ, hW_card])
  have hW_pos : 1 ≤ p ^ (n - 1) := Nat.one_le_pow (n - 1) p (by omega)
  have h2_card : S₂.ncard = p ^ (n - 1) - P.ncard := by
    rw [Set.ncard_prod, Set.ncard_singleton, one_mul, Set.ncard_compl P, hW_card]
  have h3_card : S₃.ncard = (2 * m - 3) * p ^ (n - 1) := by
    rw [Set.ncard_prod, ncard_iccSet (by omega) (by omega), Set.ncard_univ, hW_card]
    congr 1; omega
  have h4_card : S₄.ncard = p ^ (n - 1) - 1 := by
    rw [Set.ncard_prod, Set.ncard_singleton, one_mul, Set.ncard_compl {(0 : W)},
      Set.ncard_singleton, hW_card]
  rw [← Set.ncard_image_of_injective _ (headTailLinearEquiv p hn).injective,
    image_headTailLinearEquiv_canonicalVeryStructured]
  dsimp only; simp only [hm_eq]
  change (S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅).ncard = (2 * m - 1) * p ^ (n - 1)
  rw [Set.ncard_union_eq hd1234_5, Set.ncard_union_eq hd123_4, Set.ncard_union_eq hd12_3,
    Set.ncard_union_eq hd12, Set.ncard_singleton, h2_card, h3_card, h4_card, Set.ncard_prod,
    Set.ncard_singleton, one_mul]
  have hsum : 1 + (p ^ (n - 1) - P.ncard) + (2 * m - 3) * p ^ (n - 1) + (p ^ (n - 1) - 1) +
      P.ncard = (2 + (2 * m - 3)) * p ^ (n - 1) := by rw [Nat.add_mul, Nat.two_mul]; omega
  rw [hsum]; congr 1; omega

private lemma canonicalSlice_bounds {p m n : ℕ} (hm : 2 ≤ m) (hp : p = 6 * m - 1)
    {P : Set (Fin (n - 1) → ZMod p)} {c : ZMod p} {y : Fin (n - 1) → ZMod p}
    (h : (c = ((2 * m - 1 : ℕ) : ZMod p) ∧ y = 0) ∨ (c = ((2 * m : ℕ) : ZMod p) ∧ y ∉ P) ∨
      c ∈ iccSet p (2 * m + 1) (4 * m - 3) ∨ (c = ((4 * m - 2 : ℕ) : ZMod p) ∧ y ≠ 0) ∨
      (c = ((4 * m - 1 : ℕ) : ZMod p) ∧ y ∈ P)) :
    2 * m - 1 ≤ c.val ∧ c.val ≤ 4 * m - 1 ∧
      (c.val = 2 * m - 1 → y = 0) ∧ (c.val = 2 * m → y ∉ P) ∧
      (c.val = 4 * m - 2 → y ≠ 0) ∧ (c.val = 4 * m - 1 → y ∈ P) := by
  rcases h with ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | hc | ⟨rfl, hy⟩ | ⟨rfl, hy⟩
  · rw [ZMod.val_natCast_of_lt (by omega)]
    exact ⟨le_rfl, by omega, fun _ ↦ hy, by omega, by omega, by omega⟩
  · rw [ZMod.val_natCast_of_lt (by omega)]
    exact ⟨by omega, by omega, by omega, fun _ ↦ hy, by omega, by omega⟩
  · obtain ⟨h1, h2⟩ := (mem_iccSet_iff_val (by omega)).mp hc
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rw [ZMod.val_natCast_of_lt (by omega)]
    exact ⟨by omega, by omega, by omega, by omega, fun _ ↦ hy, by omega⟩
  · rw [ZMod.val_natCast_of_lt (by omega)]
    exact ⟨by omega, le_rfl, by omega, by omega, by omega, fun _ ↦ hy⟩

private lemma sumFree_slice_arith {p m u v w : ℕ} (hm : 2 ≤ m) (hp : p = 6 * m - 1)
    (hw_def : w = (u + v) % p) (hu1 : 2 * m - 1 ≤ u) (hu2 : u ≤ 4 * m - 1)
    (hv1 : 2 * m - 1 ≤ v) (hv2 : v ≤ 4 * m - 1) (hw1 : 2 * m - 1 ≤ w) (hw2 : w ≤ 4 * m - 1) :
    (u = 2 * m - 1 ∧ v = 2 * m - 1 ∧ w = 4 * m - 2) ∨
      (u = 2 * m - 1 ∧ v = 2 * m ∧ w = 4 * m - 1) ∨
      (u = 2 * m ∧ v = 2 * m - 1 ∧ w = 4 * m - 1) ∨
      (u = 4 * m - 1 ∧ v = 4 * m - 1 ∧ w = 2 * m - 1) := by
  by_cases hlt : u + v < p
  · rw [Nat.mod_eq_of_lt hlt] at hw_def
    by_cases hu : u = 2 * m - 1
    · by_cases hv : v = 2 * m - 1
      · exact Or.inl ⟨hu, hv, by omega⟩
      · exact Or.inr (Or.inl ⟨hu, by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hw_def
    exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))

private lemma isSumFree_canonicalVeryStructured_of_eq_six_mul_sub_one {p m n : ℕ} (hm : 2 ≤ m)
    (hp : p = 6 * m - 1) (hn : 1 ≤ n) {P : Set (Fin (n - 1) → ZMod p)}
    (hP : (0 : Fin (n - 1) → ZMod p) ∉ P + P) :
    (canonicalVeryStructured p n P).IsSumFree := by
  have : NeZero p := ⟨by omega⟩
  have hm_eq : (p + 1) / 6 = m := by omega
  rw [← (headTailLinearEquiv p hn).toAddEquiv.isSumFree_image_iff, Set.isSumFree_iff]
  rintro ⟨c₁, y₁⟩ ⟨x₁, hx₁, hx₁_eq⟩ ⟨c₂, y₂⟩ ⟨x₂, hx₂, hx₂_eq⟩ ⟨x₃, hx₃, hx₃_eq⟩
  change headTailLinearEquiv p hn x₁ = (c₁, y₁) at hx₁_eq
  change headTailLinearEquiv p hn x₂ = (c₂, y₂) at hx₂_eq
  change headTailLinearEquiv p hn x₃ = (c₁ + c₂, y₁ + y₂) at hx₃_eq
  have hmem₁ := (mem_canonicalVeryStructured_iff_of_one_le hn).mp hx₁
  have hmem₂ := (mem_canonicalVeryStructured_iff_of_one_le hn).mp hx₂
  have hmem₃ := (mem_canonicalVeryStructured_iff_of_one_le hn).mp hx₃
  dsimp only at hmem₁ hmem₂ hmem₃
  rw [hx₁_eq, hm_eq] at hmem₁; rw [hx₂_eq, hm_eq] at hmem₂; rw [hx₃_eq, hm_eq] at hmem₃
  dsimp only at hmem₁ hmem₂ hmem₃
  obtain ⟨h1_lo, h1_hi, h1_2m1, h1_2m, -, h1_4m1⟩ := canonicalSlice_bounds hm hp hmem₁
  obtain ⟨h2_lo, h2_hi, h2_2m1, h2_2m, -, h2_4m1⟩ := canonicalSlice_bounds hm hp hmem₂
  obtain ⟨h3_lo, h3_hi, h3_2m1, -, h3_4m2, h3_4m1⟩ := canonicalSlice_bounds hm hp hmem₃
  rcases sumFree_slice_arith hm hp (ZMod.val_add c₁ c₂) h1_lo h1_hi h2_lo h2_hi h3_lo h3_hi with
    ⟨hc1, hc2, hc3⟩ | ⟨hc1, hc2, hc3⟩ | ⟨hc1, hc2, hc3⟩ | ⟨hc1, hc2, hc3⟩
  · exact h3_4m2 hc3 (by rw [h1_2m1 hc1, h2_2m1 hc2, add_zero])
  · have hy : y₁ + y₂ = y₂ := by rw [h1_2m1 hc1, zero_add]
    exact h2_2m hc2 (hy ▸ h3_4m1 hc3)
  · have hy : y₁ + y₂ = y₁ := by rw [h2_2m1 hc2, add_zero]
    exact h1_2m hc1 (hy ▸ h3_4m1 hc3)
  · exact hP (Set.mem_add.mpr ⟨y₁, h1_4m1 hc1, y₂, h2_4m1 hc2, h3_2m1 hc3⟩)

/-- For a prime `p ≥ 11` with `p % 3 = 2` and `1 ≤ n`, `ZMod.canonicalVeryStructured p n P` has
cardinality `(p - 2) / 3 * p ^ (n - 1)`. -/
theorem ncard_canonicalVeryStructured {p n : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (hmod : p % 3 = 2) (hn : 1 ≤ n) (P : Set (Fin (n - 1) → ZMod p)) :
    (canonicalVeryStructured p n P).ncard = (p - 2) / 3 * p ^ (n - 1) := by
  obtain ⟨m, hm, hp_eq⟩ := Nat.exists_eq_six_mul_sub_one hp hp11 hmod
  rw [ncard_canonicalVeryStructured_of_eq_six_mul_sub_one hm hp_eq hn P]; congr 1; omega

/-- For a prime `p ≥ 11` with `p % 3 = 2`, `1 ≤ n`, and `0 ∉ P + P`,
`ZMod.canonicalVeryStructured p n P` is sum-free. -/
theorem isSumFree_canonicalVeryStructured {p n : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (hmod : p % 3 = 2) (hn : 1 ≤ n) {P : Set (Fin (n - 1) → ZMod p)}
    (hP : (0 : Fin (n - 1) → ZMod p) ∉ P + P) :
    (canonicalVeryStructured p n P).IsSumFree := by
  obtain ⟨m, hm, hp_eq⟩ := Nat.exists_eq_six_mul_sub_one hp hp11 hmod
  exact isSumFree_canonicalVeryStructured_of_eq_six_mul_sub_one hm hp_eq hn hP

/-- Under `ZMod.splitFinLinearEquiv p hℓn`, the cylinder over `B ⊆ Fin ℓ → ZMod p` in
`Fin n → ZMod p` maps onto `B ×ˢ Set.univ`. -/
theorem image_splitFinLinearEquiv_cylinder (p : ℕ) {ℓ n : ℕ} (hℓn : ℓ ≤ n)
    (B : Set (Fin ℓ → ZMod p)) :
    splitFinLinearEquiv p hℓn ''
      {x : Fin n → ZMod p | (fun i : Fin ℓ ↦ x ⟨i.1, lt_of_lt_of_le i.2 hℓn⟩) ∈ B} =
      B ×ˢ Set.univ := by
  ext ⟨y, z⟩; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true]
  refine ⟨fun ⟨x, hxB, hxyz⟩ ↦ ?_, fun hyB ↦
    ⟨(splitFinLinearEquiv p hℓn).symm (y, z), ?_,
      (splitFinLinearEquiv p hℓn).apply_symm_apply (y, z)⟩⟩
  · have hy : (fun i : Fin ℓ ↦ x ⟨i.1, lt_of_lt_of_le i.2 hℓn⟩) = y := congrArg Prod.fst hxyz
    exact hy ▸ hxB
  · have heq : (fun i : Fin ℓ ↦
        (splitFinLinearEquiv p hℓn).symm (y, z) ⟨i.1, lt_of_lt_of_le i.2 hℓn⟩) = y := by
      ext i; simp [i.2]
    rw [heq]; exact hyB

end CanonicalVeryStructured

end ZMod

namespace Set

section StructuredSets

/-- A subset `A ⊆ Fin n → ZMod p` is *very structured* (`Set.IsVeryStructured`) if `1 ≤ n` and
there exists a subset `P ⊆ Fin (n - 1) → ZMod p` with `0 ∉ P + P` such that `A` is isomorphic up to
automorphisms to `ZMod.canonicalVeryStructured p n P`. -/
def IsVeryStructured {p n : ℕ} (A : Set (Fin n → ZMod p)) : Prop :=
  1 ≤ n ∧ ∃ P : Set (Fin (n - 1) → ZMod p),
    (0 : Fin (n - 1) → ZMod p) ∉ P + P ∧ IsAddAutIso A (ZMod.canonicalVeryStructured p n P)

theorem isVeryStructured_def {p n : ℕ} (A : Set (Fin n → ZMod p)) :
    IsVeryStructured A =
      (1 ≤ n ∧ ∃ P : Set (Fin (n - 1) → ZMod p),
        (0 : Fin (n - 1) → ZMod p) ∉ P + P ∧
          IsAddAutIso A (ZMod.canonicalVeryStructured p n P)) := rfl

@[simp, grind =]
theorem isVeryStructured_iff {p n : ℕ} {A : Set (Fin n → ZMod p)} :
    IsVeryStructured A ↔
      1 ≤ n ∧ ∃ P : Set (Fin (n - 1) → ZMod p),
        (0 : Fin (n - 1) → ZMod p) ∉ P + P ∧
          IsAddAutIso A (ZMod.canonicalVeryStructured p n P) := Iff.rfl

/-- Every very structured subset of `Fin n → ZMod p` lives in positive dimension `1 ≤ n`. -/
theorem IsVeryStructured.one_le {p n : ℕ} {A : Set (Fin n → ZMod p)} (hA : IsVeryStructured A) :
    1 ≤ n := hA.1

/-- Every canonical set `ZMod.canonicalVeryStructured p n P` with `1 ≤ n` and `0 ∉ P + P` is very
structured. -/
theorem isVeryStructured_canonicalVeryStructured {p n : ℕ} (hn : 1 ≤ n)
    {P : Set (Fin (n - 1) → ZMod p)} (hP : (0 : Fin (n - 1) → ZMod p) ∉ P + P) :
    IsVeryStructured (ZMod.canonicalVeryStructured p n P) :=
  ⟨hn, P, hP, IsAddAutIso.refl _⟩

/-- Automorphism invariance of `Set.IsVeryStructured`. -/
theorem IsAddAutIso.isVeryStructured_iff {p n : ℕ} {A B : Set (Fin n → ZMod p)}
    (h : IsAddAutIso A B) : IsVeryStructured A ↔ IsVeryStructured B := by
  simp only [Set.isVeryStructured_iff]
  exact and_congr_right fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun hA ↦ IsAddAutIso.trans (IsAddAutIso.symm h) hA, fun hB ↦ IsAddAutIso.trans h hB⟩

/-- A subset `A ⊆ Fin n → ZMod p` is *structured* (`Set.IsStructured`) if there exist an
intermediate dimension `1 ≤ ℓ ≤ n` and a very structured subset `B ⊆ Fin ℓ → ZMod p` such that `A`
is isomorphic up to automorphisms to the cylinder over `B` in `Fin n → ZMod p`. -/
def IsStructured {p n : ℕ} (A : Set (Fin n → ZMod p)) : Prop :=
  ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ∃ (hℓn : ℓ ≤ n) (B : Set (Fin ℓ → ZMod p)),
    IsVeryStructured B ∧
      IsAddAutIso A {x : Fin n → ZMod p | (fun i : Fin ℓ ↦ x ⟨i.1, lt_of_lt_of_le i.2 hℓn⟩) ∈ B}

theorem isStructured_def {p n : ℕ} (A : Set (Fin n → ZMod p)) :
    IsStructured A =
      (∃ ℓ : ℕ, 1 ≤ ℓ ∧ ∃ (hℓn : ℓ ≤ n) (B : Set (Fin ℓ → ZMod p)),
        IsVeryStructured B ∧
          IsAddAutIso A
            {x : Fin n → ZMod p | (fun i : Fin ℓ ↦ x ⟨i.1, lt_of_lt_of_le i.2 hℓn⟩) ∈ B}) := rfl

@[simp, grind =]
theorem isStructured_iff {p n : ℕ} {A : Set (Fin n → ZMod p)} :
    IsStructured A ↔
      ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ∃ (hℓn : ℓ ≤ n) (B : Set (Fin ℓ → ZMod p)),
        IsVeryStructured B ∧
          IsAddAutIso A
            {x : Fin n → ZMod p | (fun i : Fin ℓ ↦ x ⟨i.1, lt_of_lt_of_le i.2 hℓn⟩) ∈ B} :=
  Iff.rfl

/-- Every structured subset of `Fin n → ZMod p` lives in positive dimension `1 ≤ n`. -/
theorem IsStructured.one_le {p n : ℕ} {A : Set (Fin n → ZMod p)} (hA : IsStructured A) :
    1 ≤ n := by obtain ⟨ℓ, h1, hℓn, _⟩ := hA; omega

/-- Every very structured subset is structured (taking `ℓ = n`). -/
theorem IsVeryStructured.isStructured {p n : ℕ} {A : Set (Fin n → ZMod p)}
    (hA : IsVeryStructured A) : IsStructured A := by
  refine ⟨n, IsVeryStructured.one_le hA, le_rfl, A, hA, ?_⟩
  have heq :
      {x : Fin n → ZMod p | (fun i : Fin n ↦ x ⟨i.1, lt_of_lt_of_le i.2 le_rfl⟩) ∈ A} = A := by
    ext x; simp
  exact heq ▸ IsAddAutIso.refl A

/-- Automorphism invariance of `Set.IsStructured`. -/
theorem IsAddAutIso.isStructured_iff {p n : ℕ} {A B : Set (Fin n → ZMod p)}
    (h : IsAddAutIso A B) : IsStructured A ↔ IsStructured B := by
  simp only [Set.isStructured_iff]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ exists_congr fun _ ↦
    exists_congr fun _ ↦ and_congr_right fun _ ↦
      ⟨fun hA ↦ IsAddAutIso.trans (IsAddAutIso.symm h) hA, fun hB ↦ IsAddAutIso.trans h hB⟩

/-- Product characterization of `Set.IsStructured` via `ZMod p`-linear equivalences onto
`B ×ˢ (Set.univ : Set (Fin (n - ℓ) → ZMod p))`. -/
theorem isStructured_iff_exists_prod_univ {p n : ℕ} {A : Set (Fin n → ZMod p)} :
    IsStructured A ↔
      ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ n ∧ ∃ B : Set (Fin ℓ → ZMod p), IsVeryStructured B ∧
        ∃ φ : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin ℓ → ZMod p) × (Fin (n - ℓ) → ZMod p),
          φ '' A = B ×ˢ Set.univ := by
  rw [isStructured_iff]
  refine exists_congr fun ℓ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hℓn, B, hB, hiso⟩
    obtain ⟨ψ, hψ⟩ := (isAddAutIso_iff_exists_linearEquiv p).mp hiso
    refine ⟨hℓn, B, hB, ψ.trans (ZMod.splitFinLinearEquiv p hℓn), ?_⟩
    have himg : (ψ.trans (ZMod.splitFinLinearEquiv p hℓn)) '' A =
        ZMod.splitFinLinearEquiv p hℓn '' (ψ '' A) := by ext y; simp
    rw [himg, hψ, ZMod.image_splitFinLinearEquiv_cylinder]
  · rintro ⟨hℓn, B, hB, φ, hφ⟩
    refine ⟨hℓn, B, hB, (isAddAutIso_iff_exists_linearEquiv p).mpr
      ⟨φ.trans (ZMod.splitFinLinearEquiv p hℓn).symm, ?_⟩⟩
    have himg : (φ.trans (ZMod.splitFinLinearEquiv p hℓn).symm) '' A =
        (ZMod.splitFinLinearEquiv p hℓn).symm '' (φ '' A) := by ext y; simp
    rw [himg, hφ, ← ZMod.image_splitFinLinearEquiv_cylinder p hℓn B]
    ext x
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hyx⟩ ↦
      ((ZMod.splitFinLinearEquiv p hℓn).symm_apply_apply y ▸ hyx) ▸ hy,
      fun hx ↦ ⟨_, ⟨x, hx, rfl⟩, (ZMod.splitFinLinearEquiv p hℓn).symm_apply_apply x⟩⟩

private lemma isAddAutIso_cylinder_of_isAddAutIso {p ℓ n : ℕ} (hℓn : ℓ ≤ n)
    {B₁ B₂ : Set (Fin ℓ → ZMod p)} (hB : IsAddAutIso B₁ B₂) :
    IsAddAutIso
      {x : Fin n → ZMod p | (fun i : Fin ℓ ↦ x ⟨i.1, lt_of_lt_of_le i.2 hℓn⟩) ∈ B₁}
      {x : Fin n → ZMod p | (fun i : Fin ℓ ↦ x ⟨i.1, lt_of_lt_of_le i.2 hℓn⟩) ∈ B₂} := by
  obtain ⟨e, rfl⟩ := hB
  let s := (ZMod.splitFinLinearEquiv p hℓn).toAddEquiv
  let eProd := AddEquiv.prodCongr e (AddEquiv.refl (Fin (n - ℓ) → ZMod p))
  refine ⟨(s.trans eProd).trans s.symm, ?_⟩
  ext x; simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hcomp : (fun i : Fin ℓ ↦
        ((s.trans eProd).trans s.symm) w ⟨i.1, lt_of_lt_of_le i.2 hℓn⟩) =
        e (fun i : Fin ℓ ↦ w ⟨i.1, lt_of_lt_of_le i.2 hℓn⟩) := by
      ext i
      change (ZMod.splitFinLinearEquiv p hℓn).symm
        (e (fun j ↦ w ⟨j.1, _⟩), fun j ↦ w ⟨ℓ + j.1, _⟩) ⟨i.1, lt_of_lt_of_le i.2 hℓn⟩ = _
      simp [i.2]
    rw [hcomp]; exact ⟨_, hw, rfl⟩
  · rintro ⟨u, huB₁, hux⟩
    let w : Fin n → ZMod p :=
      (ZMod.splitFinLinearEquiv p hℓn).symm (u, fun j ↦ x ⟨ℓ + j.1, by omega⟩)
    refine ⟨w, ?_, ?_⟩
    · have hw_fst : (fun i : Fin ℓ ↦ w ⟨i.1, lt_of_lt_of_le i.2 hℓn⟩) = u := by
        ext i
        change (ZMod.splitFinLinearEquiv p hℓn).symm _ ⟨i.1, lt_of_lt_of_le i.2 hℓn⟩ = u i
        simp [i.2]
      exact hw_fst ▸ huB₁
    · ext k
      change (ZMod.splitFinLinearEquiv p hℓn).symm
        (eProd (ZMod.splitFinLinearEquiv p hℓn w)) k = x k
      rw [(ZMod.splitFinLinearEquiv p hℓn).apply_symm_apply]
      change (ZMod.splitFinLinearEquiv p hℓn).symm (e u, fun j ↦ x ⟨ℓ + j.1, by omega⟩) k = x k
      rw [ZMod.splitFinLinearEquiv_symm_apply, hux]
      by_cases hk : k.1 < ℓ
      · simp [hk]
      · simp only [hk, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp only; omega))

/-- Cylinder extension: if `B ⊆ Fin ℓ → ZMod p` is structured and `ℓ ≤ n`, then the cylinder over
`B` in `Fin n → ZMod p` is structured. -/
theorem IsStructured.cylinder {p ℓ n : ℕ} (hℓn : ℓ ≤ n) {B : Set (Fin ℓ → ZMod p)}
    (hB : IsStructured B) :
    IsStructured {x : Fin n → ZMod p | (fun i : Fin ℓ ↦ x ⟨i.1, lt_of_lt_of_le i.2 hℓn⟩) ∈ B} := by
  obtain ⟨k, h1k, hkℓ, C, hC, hBC⟩ := hB
  exact ⟨k, h1k, hkℓ.trans hℓn, C, hC, isAddAutIso_cylinder_of_isAddAutIso hℓn hBC⟩

/-- In dimension `1`, structured subsets of `Fin 1 → ZMod p` coincide with very structured
subsets. -/
theorem isStructured_fin_one_iff_isVeryStructured {p : ℕ} {A : Set (Fin 1 → ZMod p)} :
    IsStructured A ↔ IsVeryStructured A := by
  refine ⟨?_, IsVeryStructured.isStructured⟩
  rintro ⟨ℓ, h1, hℓ1, B, hB, hAB⟩
  have hℓ : ℓ = 1 := by omega
  subst hℓ
  have heq :
      {x : Fin 1 → ZMod p | (fun i : Fin 1 ↦ x ⟨i.1, lt_of_lt_of_le i.2 hℓ1⟩) ∈ B} = B := by
    have hfun : ∀ x : Fin 1 → ZMod p, (fun i : Fin 1 ↦ x ⟨i.1, lt_of_lt_of_le i.2 hℓ1⟩) = x :=
      fun x ↦ funext fun i ↦ congrArg x (Fin.ext (by omega))
    ext x; rw [Set.mem_ofPred_eq, hfun]
  exact (IsAddAutIso.isVeryStructured_iff (heq ▸ hAB)).mpr hB

/-- For `p = 6 * m - 1` (`2 ≤ m`), a subset `A ⊆ Fin 1 → ZMod p` is very structured if and only if
`A` is isomorphic up to automorphisms to `{x | x 0 ∈ ZMod.iccSet p (2 * m - 1) (4 * m - 3)}`. -/
theorem isVeryStructured_fin_one_iff_of_eq_six_mul_sub_one {p m : ℕ} (hm : 2 ≤ m)
    (hp : p = 6 * m - 1) {A : Set (Fin 1 → ZMod p)} :
    IsVeryStructured A ↔
      IsAddAutIso A {x : Fin 1 → ZMod p | x 0 ∈ ZMod.iccSet p (2 * m - 1) (4 * m - 3)} := by
  have hm_eq : (p + 1) / 6 = m := by omega
  have hcanon_empty : ZMod.canonicalVeryStructured p 1 ∅ =
      {x : Fin 1 → ZMod p | x 0 ∈ ZMod.iccSet p (2 * m - 1) (4 * m - 3)} := by
    ext x; rw [ZMod.mem_canonicalVeryStructured_iff_of_one_le le_rfl]; dsimp only; rw [hm_eq]
    have hy0 : (ZMod.headTailLinearEquiv p (le_rfl : 1 ≤ 1) x).2 = 0 := by ext i; exact i.elim0
    have hx0 : (ZMod.headTailLinearEquiv p (le_rfl : 1 ≤ 1) x).1 = x 0 := rfl
    rw [hy0, hx0]
    simp only [and_true, Set.mem_empty_iff_false, not_false_eq_true, ne_eq, not_true_eq_false,
      and_false, or_false, Set.mem_ofPred_eq, ZMod.mem_iccSet_iff]
    refine ⟨?_, ?_⟩
    · rintro (h0 | h0 | ⟨k, ⟨h1, h2⟩, hk⟩)
      · exact ⟨2 * m - 1, ⟨le_rfl, by omega⟩, h0.symm⟩
      · exact ⟨2 * m, ⟨by omega, by omega⟩, h0.symm⟩
      · exact ⟨k, ⟨by omega, h2⟩, hk⟩
    · rintro ⟨k, ⟨h1, h2⟩, hk⟩
      by_cases hk1 : k = 2 * m - 1
      · exact Or.inl (hk.symm.trans (congrArg Nat.cast hk1))
      · by_cases hk2 : k = 2 * m
        · exact Or.inr (Or.inl (hk.symm.trans (congrArg Nat.cast hk2)))
        · exact Or.inr (Or.inr ⟨k, ⟨by omega, h2⟩, hk⟩)
  rw [isVeryStructured_iff]
  refine ⟨?_, fun hA ↦ ⟨le_rfl, ∅, by simp, hcanon_empty.symm ▸ hA⟩⟩
  rintro ⟨-, P, hP, hA⟩
  have hP_empty : P = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
    have hy0 : y = 0 := by ext i; exact i.elim0
    exact hP (Set.mem_add.mpr ⟨0, hy0 ▸ hy, 0, hy0 ▸ hy, add_zero 0⟩)
  rwa [hP_empty, hcanon_empty] at hA

/-- For `p = 6 * m - 1` (`2 ≤ m`), a subset `A ⊆ Fin 1 → ZMod p` is structured if and only if `A`
is isomorphic up to automorphisms to `{x | x 0 ∈ ZMod.iccSet p (2 * m - 1) (4 * m - 3)}`. -/
theorem isStructured_fin_one_iff_of_eq_six_mul_sub_one {p m : ℕ} (hm : 2 ≤ m)
    (hp : p = 6 * m - 1) {A : Set (Fin 1 → ZMod p)} :
    IsStructured A ↔
      IsAddAutIso A {x : Fin 1 → ZMod p | x 0 ∈ ZMod.iccSet p (2 * m - 1) (4 * m - 3)} :=
  isStructured_fin_one_iff_isVeryStructured.trans
    (isVeryStructured_fin_one_iff_of_eq_six_mul_sub_one hm hp)

/-- For a prime `p ≥ 11` with `p % 3 = 2`, a subset `A ⊆ Fin 1 → ZMod p` is very structured if and
only if `A` is isomorphic up to automorphisms to
`{x | x 0 ∈ ZMod.iccSet p ((p - 2) / 3) ((2 * p - 7) / 3)}`. -/
theorem isVeryStructured_fin_one_iff {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (hmod : p % 3 = 2)
    {A : Set (Fin 1 → ZMod p)} :
    IsVeryStructured A ↔
      IsAddAutIso A {x : Fin 1 → ZMod p | x 0 ∈ ZMod.iccSet p ((p - 2) / 3) ((2 * p - 7) / 3)} := by
  obtain ⟨m, hm, hp_eq⟩ := Nat.exists_eq_six_mul_sub_one hp hp11 hmod
  have h1 : (p - 2) / 3 = 2 * m - 1 := by omega
  have h2 : (2 * p - 7) / 3 = 4 * m - 3 := by omega
  rw [h1, h2]; exact isVeryStructured_fin_one_iff_of_eq_six_mul_sub_one hm hp_eq

/-- For a prime `p ≥ 11` with `p % 3 = 2`, a subset `A ⊆ Fin 1 → ZMod p` is structured if and only
if `A` is isomorphic up to automorphisms to
`{x | x 0 ∈ ZMod.iccSet p ((p - 2) / 3) ((2 * p - 7) / 3)}`. -/
theorem isStructured_fin_one_iff {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (hmod : p % 3 = 2)
    {A : Set (Fin 1 → ZMod p)} :
    IsStructured A ↔
      IsAddAutIso A {x : Fin 1 → ZMod p | x 0 ∈ ZMod.iccSet p ((p - 2) / 3) ((2 * p - 7) / 3)} :=
  isStructured_fin_one_iff_isVeryStructured.trans (isVeryStructured_fin_one_iff hp hp11 hmod)

/-- For `p = 6 * m - 1` (`2 ≤ m`), every structured subset `A ⊆ Fin n → ZMod p` has cardinality
`(2 * m - 1) * p ^ (n - 1)`. -/
theorem IsStructured.ncard_eq_of_eq_six_mul_sub_one {p m n : ℕ} (hm : 2 ≤ m)
    (hp : p = 6 * m - 1) {A : Set (Fin n → ZMod p)} (hA : IsStructured A) :
    A.ncard = (2 * m - 1) * p ^ (n - 1) := by
  have : NeZero p := ⟨by omega⟩
  obtain ⟨ℓ, h1ℓ, hℓn, B, ⟨_, P, -, hB_iso⟩, hiso⟩ := hA
  have hB_card : B.ncard = (2 * m - 1) * p ^ (ℓ - 1) :=
    (IsAddAutIso.ncard_eq hB_iso).trans
      (ZMod.ncard_canonicalVeryStructured_of_eq_six_mul_sub_one hm hp h1ℓ P)
  rw [IsAddAutIso.ncard_eq hiso,
    ← Set.ncard_image_of_injective _ (ZMod.splitFinLinearEquiv p hℓn).injective,
    ZMod.image_splitFinLinearEquiv_cylinder, Set.ncard_prod, hB_card, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ZMod.card, mul_assoc, ← pow_add]
  congr 2; omega

/-- For `p = 6 * m - 1` (`2 ≤ m`), every structured subset `A ⊆ Fin n → ZMod p` is sum-free. -/
theorem IsStructured.isSumFree_of_eq_six_mul_sub_one {p m n : ℕ} (hm : 2 ≤ m)
    (hp : p = 6 * m - 1) {A : Set (Fin n → ZMod p)} (hA : IsStructured A) :
    A.IsSumFree := by
  obtain ⟨ℓ, h1ℓ, hℓn, B, ⟨_, P, hP, hB_iso⟩, hiso⟩ := hA
  have hB_sf : B.IsSumFree := (IsAddAutIso.isSumFree_iff hB_iso).mpr
    (ZMod.isSumFree_canonicalVeryStructured_of_eq_six_mul_sub_one hm hp h1ℓ hP)
  let π : (Fin n → ZMod p) →+ (Fin ℓ → ZMod p) :=
    { toFun := fun x i ↦ x ⟨i.1, lt_of_lt_of_le i.2 hℓn⟩, map_zero' := rfl,
      map_add' := fun _ _ ↦ rfl }
  exact (IsAddAutIso.isSumFree_iff hiso).mpr (hB_sf.preimage π)

/-- For a prime `p ≥ 11` with `p % 3 = 2`, every structured subset `A ⊆ Fin n → ZMod p` has
cardinality `(p - 2) / 3 * p ^ (n - 1)`. -/
theorem IsStructured.ncard_eq {p n : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (hmod : p % 3 = 2)
    {A : Set (Fin n → ZMod p)} (hA : IsStructured A) :
    A.ncard = (p - 2) / 3 * p ^ (n - 1) := by
  obtain ⟨m, hm, hp_eq⟩ := Nat.exists_eq_six_mul_sub_one hp hp11 hmod
  rw [IsStructured.ncard_eq_of_eq_six_mul_sub_one hm hp_eq hA]; congr 1; omega

/-- For a prime `p ≥ 11` with `p % 3 = 2`, every structured subset `A ⊆ Fin n → ZMod p` is
sum-free. -/
theorem IsStructured.isSumFree {p n : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (hmod : p % 3 = 2)
    {A : Set (Fin n → ZMod p)} (hA : IsStructured A) :
    A.IsSumFree := by
  obtain ⟨m, hm, hp_eq⟩ := Nat.exists_eq_six_mul_sub_one hp hp11 hmod
  exact IsStructured.isSumFree_of_eq_six_mul_sub_one hm hp_eq hA

/-! ### 4. Non-covering of structured sets by middle cuboids -/

/-- For a prime `p ≥ 11` with `p % 3 = 2`, no structured subset `A ⊆ Fin n → ZMod p` is isomorphic
up to automorphisms to a subset of `ZMod.middleCuboid p n`. -/
theorem IsStructured.not_isAddAutSubiso_middleCuboid {p n : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (hmod : p % 3 = 2) {A : Set (Fin n → ZMod p)} (hA : IsStructured A) :
    ¬ IsAddAutSubiso A (ZMod.middleCuboid p n) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm, hp_eq⟩ := Nat.exists_eq_six_mul_sub_one hp hp11 hmod
  have hm_div : (p + 1) / 6 = m := by omega
  have hmid_lo : (p + 1) / 3 = 2 * m := by omega
  have hmid_hi : (2 * p - 1) / 3 = 4 * m - 1 := by omega
  obtain ⟨ℓ, h1ℓ, hℓn, B, ⟨_, P, hP, hB_iso⟩, hA_iso⟩ := hA
  have hn : 1 ≤ n := by omega
  let C : Set (Fin n → ZMod p) :=
    {x : Fin n → ZMod p |
      (fun i : Fin ℓ ↦ x ⟨i.1, lt_of_lt_of_le i.2 hℓn⟩) ∈ ZMod.canonicalVeryStructured p ℓ P}
  have hAC : IsAddAutIso A C :=
    IsAddAutIso.trans hA_iso (isAddAutIso_cylinder_of_isAddAutIso hℓn hB_iso)
  intro hsub
  obtain ⟨φ, hφ⟩ :=
    (isAddAutSubiso_iff_exists_linearEquiv p).mp ((IsAddAutIso.isAddAutSubiso_iff_left hAC).mp hsub)
  let j₀ : Fin n := ⟨0, hn⟩
  let f : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p := (LinearMap.proj j₀).comp φ.toLinearMap
  let Q₁ : Set (ZMod p) := ZMod.iccSet p (2 * m) (4 * m - 1)
  have hf_mem : ∀ x ∈ C, f x ∈ Q₁ := fun x hx ↦ by
    have hmem := (ZMod.mem_middleCuboid_iff_of_one_le hn).mp (hφ ⟨x, hx, rfl⟩)
    rwa [hmid_lo, hmid_hi] at hmem
  let e : Fin n → (Fin n → ZMod p) := fun j ↦ Pi.single j (1 : ZMod p)
  let c₀ : ZMod p := ((2 * m + 1 : ℕ) : ZMod p)
  have hc₀_mem : c₀ ∈ ZMod.iccSet p (2 * m + 1) (4 * m - 3) :=
    ZMod.natCast_mem_iccSet le_rfl (by omega)
  have hhyp : ∀ x : Fin n → ZMod p, x j₀ = c₀ → x ∈ C := fun x hx0 ↦ by
    change (fun i : Fin ℓ ↦ x ⟨i.1, lt_of_lt_of_le i.2 hℓn⟩) ∈
      ZMod.canonicalVeryStructured p ℓ P
    rw [ZMod.mem_canonicalVeryStructured_iff_of_one_le h1ℓ]; dsimp only; rw [hm_div]
    have hfst : (ZMod.headTailLinearEquiv p h1ℓ
        (fun i : Fin ℓ ↦ x ⟨i.1, lt_of_lt_of_le i.2 hℓn⟩)).1 = c₀ := hx0
    rw [hfst]
    exact Or.inr (Or.inr (Or.inl hc₀_mem))
  have hQ₁_card : Q₁.ncard = 2 * m := by rw [ZMod.ncard_iccSet (by omega) (by omega)]; omega
  have hfe_zero : ∀ j : Fin n, j ≠ j₀ → f (e j) = 0 := fun j hj ↦ by
    by_contra hfej
    let g : ZMod p → ZMod p := fun t ↦ f (c₀ • e j₀) + t * f (e j)
    have hg_inj : Function.Injective g := fun _ _ ht ↦
      mul_right_cancel₀ hfej (add_left_cancel ht)
    have hg_sub : Set.range g ⊆ Q₁ := by
      rintro _ ⟨t, rfl⟩
      have hxC : c₀ • e j₀ + t • e j ∈ C := hhyp _ (by simp [e, j₀, Pi.single_eq_of_ne hj.symm])
      have hlin : f (c₀ • e j₀ + t • e j) = g t := by simp [g, map_add, map_smul, smul_eq_mul]
      exact hlin ▸ hf_mem _ hxC
    have hle : (Set.range g).ncard ≤ Q₁.ncard := Set.ncard_le_ncard hg_sub
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hg_inj, Set.ncard_univ,
      Nat.card_eq_fintype_card, ZMod.card, hQ₁_card] at hle
    omega
  let μ : ZMod p := f (e j₀)
  have hfx_eq : ∀ x : Fin n → ZMod p, f x = μ * x j₀ := fun x ↦ by
    have hx_sum : x = ∑ j : Fin n, x j • e j := by
      ext k; simp [e, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx_sum]
    rw [map_sum, Finset.sum_eq_single j₀
      (fun j _ hj ↦ by rw [map_smul, hfe_zero j hj, smul_zero])
      (fun h ↦ (h (Finset.mem_univ j₀)).elim), map_smul, smul_eq_mul, mul_comm]
  have hμ_ne : μ ≠ 0 := fun hμ0 ↦ by
    have h1 : f (φ.symm (e j₀)) = 1 := by simp [f, e]
    rw [hfx_eq, hμ0, zero_mul] at h1; exact zero_ne_one h1
  have h0_notMem_P : (0 : Fin (ℓ - 1) → ZMod p) ∉ P := fun h0 ↦
    hP (Set.mem_add.mpr ⟨0, h0, 0, h0, add_zero 0⟩)
  have he₀_mem : ∀ z ∈ ZMod.iccSet p (2 * m - 1) (4 * m - 3), z • e j₀ ∈ C := by
    rintro _ ⟨k, ⟨hk1, hk2⟩, rfl⟩
    change (fun i : Fin ℓ ↦ ((k : ZMod p) • e j₀) ⟨i.1, lt_of_lt_of_le i.2 hℓn⟩) ∈
      ZMod.canonicalVeryStructured p ℓ P
    rw [ZMod.mem_canonicalVeryStructured_iff_of_one_le h1ℓ]; dsimp only; rw [hm_div]
    have hc_eq : (ZMod.headTailLinearEquiv p h1ℓ
        (fun i : Fin ℓ ↦ ((k : ZMod p) • e j₀) ⟨i.1, lt_of_lt_of_le i.2 hℓn⟩)).1 =
        (k : ZMod p) := by change ((k : ZMod p) • e j₀) j₀ = (k : ZMod p); simp [e]
    have hy_eq : (ZMod.headTailLinearEquiv p h1ℓ
        (fun i : Fin ℓ ↦ ((k : ZMod p) • e j₀) ⟨i.1, lt_of_lt_of_le i.2 hℓn⟩)).2 = 0 := by
      ext i; change ((k : ZMod p) • e j₀) ⟨i.1 + 1, by omega⟩ = 0
      have hne : (⟨i.1 + 1, by omega⟩ : Fin n) ≠ j₀ := fun h ↦ by
        have := congrArg Fin.val h; dsimp only [j₀] at this; omega
      simp [e, Pi.single_eq_of_ne hne]
    rw [hc_eq, hy_eq]
    by_cases hcase1 : k = 2 * m - 1
    · exact Or.inl ⟨congrArg Nat.cast hcase1, rfl⟩
    · by_cases hcase2 : k = 2 * m
      · exact Or.inr (Or.inl ⟨congrArg Nat.cast hcase2, h0_notMem_P⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨k, ⟨by omega, hk2⟩, rfl⟩))
  have hmul_sub1 : ∀ z ∈ ZMod.iccSet p (2 * m - 1) (4 * m - 3), μ * z ∈ Q₁ := fun z hz ↦ by
    have hval : f (z • e j₀) = μ * z := by rw [hfx_eq]; simp [e]
    exact hval ▸ hf_mem (z • e j₀) (he₀_mem z hz)
  have hQ₁_neg : -Q₁ = Q₁ := ZMod.neg_iccSet_two_mul_four_mul_sub_one (by omega) hp_eq
  have hmul_sub2 : ∀ z ∈ ZMod.iccSet p (2 * m + 2) (4 * m), μ * z ∈ Q₁ := fun z hz ↦ by
    rw [← ZMod.neg_iccSet_two_mul_sub_one_four_mul_sub_three hm hp_eq] at hz
    rw [← hQ₁_neg]; exact Set.mem_neg.mpr (by simpa [mul_neg] using hmul_sub1 (-z) hz)
  let I_big : Set (ZMod p) := ZMod.iccSet p (2 * m - 1) (4 * m)
  have hI_union : ZMod.iccSet p (2 * m - 1) (4 * m - 3) ∪ ZMod.iccSet p (2 * m + 2) (4 * m) =
      I_big := ZMod.iccSet_union_eq (by omega) (by omega) (by omega)
  have himg_sub : (μ * ·) '' I_big ⊆ Q₁ := by
    rintro _ ⟨z, hz, rfl⟩; rw [← hI_union] at hz
    exact hz.elim (hmul_sub1 z) (hmul_sub2 z)
  have hI_card : I_big.ncard = 2 * m + 2 := by rw [ZMod.ncard_iccSet (by omega) (by omega)]; omega
  have hle : ((μ * ·) '' I_big).ncard ≤ Q₁.ncard := Set.ncard_le_ncard himg_sub
  rw [Set.ncard_image_of_injective _ (mul_right_injective₀ hμ_ne), hI_card, hQ₁_card] at hle
  omega

/-- Superset form of non-covering: for a prime `p ≥ 11` with `p % 3 = 2`, no structured subset
`A ⊆ Fin n → ZMod p` is contained in a subset `B` isomorphic to `ZMod.middleCuboid p n`. -/
theorem IsStructured.not_exists_isAddAutIso_middleCuboid_superset {p n : ℕ} (hp : p.Prime)
    (hp11 : 11 ≤ p) (hmod : p % 3 = 2) {A : Set (Fin n → ZMod p)} (hA : IsStructured A) :
    ¬ ∃ B : Set (Fin n → ZMod p), IsAddAutIso B (ZMod.middleCuboid p n) ∧ A ⊆ B := by
  rw [← isAddAutSubiso_iff_exists_superset]
  exact IsStructured.not_isAddAutSubiso_middleCuboid hp hp11 hmod hA

end StructuredSets

end Set

end Papers.arxiv_2408_11232
