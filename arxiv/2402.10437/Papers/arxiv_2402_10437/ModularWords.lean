module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ara Basmajian, Robert Suzzi Valli,
   "Counting cusp excursions of reciprocal geodesics", arXiv:2402.10437,
   https://arxiv.org/abs/2402.10437v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Data.List.Rotate
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.NumberTheory.Modular
public import TauCeti.NumberTheory.Modular.Relations
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
public import PaperLib.NumberTheory.Modular.FreeProduct
public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric

/-!
# Free Product Presentation, Word Length, and Conjugacy in `PSL(2, ℤ)`

This module formalizes the free-product presentation `PSL(2, ℤ) ≃* (ℤ/2ℤ) * (ℤ/3ℤ)`, the
symmetric generating set `{a, b, b⁻¹}`, the word metric, and the conjugacy classification of
cyclically reduced words used in Ara Basmajian and Robert Suzzi Valli, *Counting cusp excursions
of reciprocal geodesics* (`arXiv:2402.10437v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_10437.genA`, `Papers.arxiv_2402_10437.genB`,
  `Papers.arxiv_2402_10437.genBMat`, `Papers.arxiv_2402_10437.coe_S_matrix`,
  `Papers.arxiv_2402_10437.coe_genBMat`, `Papers.arxiv_2402_10437.genSet`,
  `Papers.arxiv_2402_10437.isParabolic_genA_mul_genB`,
  `Papers.arxiv_2402_10437.isParabolic_genA_mul_genB_inv`,
  `Papers.arxiv_2402_10437.isSymmetricGeneratingSet_genSet`.
* `Papers.arxiv_2402_10437.ModularFactor`,
  `Papers.arxiv_2402_10437.psl2zCoprodIEquiv`,
  `Papers.arxiv_2402_10437.coprodWord`, `Papers.arxiv_2402_10437.wordOfList`,
  `Papers.arxiv_2402_10437.wordLength_genSet_eq_coprodWord_length`.
* `Papers.arxiv_2402_10437.conjWordLength`,
  `Papers.arxiv_2402_10437.IsCyclicallyReduced`,
  `Papers.arxiv_2402_10437.conj_of_isCyclicallyReduced`,
  `Papers.arxiv_2402_10437.conjWordLength_of_isCyclicallyReduced`,
  `Papers.arxiv_2402_10437.isConj_iff_isRotated_of_isCyclicallyReduced`,
  `Papers.arxiv_2402_10437.not_isOfFinOrder_of_isCyclicallyReduced`.
-/

public section

namespace Papers.arxiv_2402_10437

open ModularGroup TauCeti.ModularGroup Monoid.CoprodI
open scoped MatrixGroups Pointwise

/-! ### Section 1: Generators of `PSL(2, ℤ) ≅ ℤ/2ℤ * ℤ/3ℤ` -/

/-- The order-two generator `a = [S]` of `PSL(2, ℤ)`. -/
def genA : PSL(2, ℤ) := (ModularGroup.S : PSL(2, ℤ))
/-- Explicit definition of `genA`. -/
theorem genA_def : genA = (ModularGroup.S : PSL(2, ℤ)) := by rfl

/-- The order-three generator `b = [T * S]` of `PSL(2, ℤ)`. -/
def genB : PSL(2, ℤ) := (ModularGroup.T : PSL(2, ℤ)) * (ModularGroup.S : PSL(2, ℤ))
/-- Explicit definition of `genB`. -/
theorem genB_def : genB = (ModularGroup.T : PSL(2, ℤ)) * (ModularGroup.S : PSL(2, ℤ)) := by rfl

/-- The matrix representative `B = T * S` in `SL(2, ℤ)` of the order-three generator `genB`. -/
def genBMat : SL(2, ℤ) := ModularGroup.T * ModularGroup.S
/-- Explicit definition of `genBMat`. -/
theorem genBMat_def : genBMat = ModularGroup.T * ModularGroup.S := by rfl

/-- The underlying `2 × 2` integer matrix of `ModularGroup.S` is `!![0, -1; 1, 0]`. -/
theorem coe_S_matrix : (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 0] := rfl

/-- The underlying `2 × 2` integer matrix of `genBMat` is `!![1, -1; 1, 0]`. -/
theorem coe_genBMat : (genBMat : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -1; 1, 0] := by
  rw [genBMat_def]; ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The projective class of `genBMat` equals `genB`. -/
theorem genB_eq_mk_genBMat : genB = (genBMat : PSL(2, ℤ)) := by
  rw [genB_def, genBMat_def, QuotientGroup.mk_mul]

/-- The generator `genA` satisfies `genA ^ 2 = 1`. -/
@[simp] theorem genA_sq : genA ^ 2 = 1 := by rw [genA_def]; exact coe_S_sq
/-- The generator `genA` is its own inverse. -/
@[simp] theorem genA_inv : genA⁻¹ = genA := by rw [genA_def]; exact coe_S_inv
/-- The generator `genA` has exact order `2`. -/
@[simp] theorem orderOf_genA : orderOf genA = 2 := by rw [genA_def]; exact orderOf_coe_S
/-- The generator `genA` is nontrivial. -/
@[simp] theorem genA_ne_one : genA ≠ 1 := by
  intro h; have hord := orderOf_genA; rw [h, orderOf_one] at hord; omega

/-- The generator `genB` satisfies `genB ^ 3 = 1`. -/
@[simp] theorem genB_cube : genB ^ 3 = 1 := by rw [genB_def]; exact coe_T_mul_coe_S_pow_three
/-- The inverse of `genB` equals `genB ^ 2`. -/
theorem genB_inv : genB⁻¹ = genB ^ 2 := by rw [genB_def]; exact coe_T_mul_coe_S_inv
/-- The generator `genB` is nontrivial. -/
@[simp] theorem genB_ne_one : genB ≠ 1 := by
  intro h
  have h1 : (genBMat : PSL(2, ℤ)) = ((1 : SL(2, ℤ)) : PSL(2, ℤ)) := by rwa [← genB_eq_mk_genBMat]
  rw [Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff] at h1
  rcases h1 with h1 | h1 <;>
    simpa [coe_genBMat] using congrArg (fun M : SL(2, ℤ) ↦ (M : Matrix (Fin 2) (Fin 2) ℤ) 0 1) h1
/-- The generator `genB` has exact order `3`. -/
@[simp] theorem orderOf_genB : orderOf genB = 3 := orderOf_eq_prime genB_cube genB_ne_one
/-- The inverse `genB⁻¹` is nontrivial. -/
theorem genB_inv_ne_one : genB⁻¹ ≠ 1 := inv_ne_one.mpr genB_ne_one
/-- The elements `genB` and `genB⁻¹` are distinct. -/
@[simp] theorem genB_ne_genB_inv : genB ≠ genB⁻¹ := by
  intro h
  have hsq : genB ^ 2 = 1 := (sq genB).trans ((congrArg (genB * ·) h).trans (mul_inv_cancel genB))
  have h3 := genB_cube; rw [pow_succ, hsq, one_mul] at h3; exact genB_ne_one h3

/-- The product `genA * genB` is a parabolic element of `PSL(2, ℤ)`. -/
theorem isParabolic_genA_mul_genB :
    Matrix.ProjectiveSpecialLinearGroup.IsParabolic (genA * genB) := by
  have hmk : genA * genB = ((ModularGroup.S * genBMat : SL(2, ℤ)) : PSL(2, ℤ)) := by
    rw [genA_def, genB_eq_mk_genBMat, QuotientGroup.mk_mul]
  have htr : ((ModularGroup.S * genBMat : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 = 4 := by
    have hmat : ((ModularGroup.S * genBMat : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        !![-1, 0; 1, -1] := by rw [genBMat_def]; ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hmat, Matrix.trace_fin_two]; norm_num
  rw [hmk]
  refine (Matrix.ProjectiveSpecialLinearGroup.eq_one_or_isParabolic_of_trace_sq_eq_four
    htr).resolve_left fun h1 ↦ ?_
  rw [← hmk] at h1
  have hBA : genB = genA :=
    (inv_mul_cancel_left genA genB).symm.trans (by rw [h1, mul_one, genA_inv])
  have hord := congrArg orderOf hBA; rw [orderOf_genB, orderOf_genA] at hord; omega

/-- The product `genA * genB⁻¹` is a parabolic element of `PSL(2, ℤ)`. -/
theorem isParabolic_genA_mul_genB_inv :
    Matrix.ProjectiveSpecialLinearGroup.IsParabolic (genA * genB⁻¹) := by
  have heq : genA * genB⁻¹ = (ModularGroup.T : PSL(2, ℤ))⁻¹ := by
    rw [genA_def, genB_def, mul_inv_rev, ← mul_assoc, coe_S_inv, ← sq, coe_S_sq, one_mul]
  rw [heq, Matrix.ProjectiveSpecialLinearGroup.isParabolic_inv_iff]
  have htr : ((ModularGroup.T : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 = 4 := by
    change (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 = 4
    rw [Matrix.trace_fin_two]; norm_num
  refine (Matrix.ProjectiveSpecialLinearGroup.eq_one_or_isParabolic_of_trace_sq_eq_four
    htr).resolve_left fun h1 ↦ ?_
  have hord := orderOf_coe_T; rw [h1, orderOf_one] at hord; omega

/-- The symmetric generating set `{genA, genB, genB⁻¹}` of `PSL(2, ℤ)`. -/
def genSet : Set PSL(2, ℤ) := {genA, genB, genB⁻¹}
/-- Explicit definition of `genSet`. -/
theorem genSet_def : genSet = {genA, genB, genB⁻¹} := by rfl
/-- Membership characterization for `genSet`. -/
@[simp] theorem mem_genSet_iff {g : PSL(2, ℤ)} :
    g ∈ genSet ↔ g = genA ∨ g = genB ∨ g = genB⁻¹ := by rw [genSet_def]; rfl

/-- The generating set `genSet = {genA, genB, genB⁻¹}` is a symmetric generating set
of `PSL(2, ℤ)`. -/
theorem isSymmetricGeneratingSet_genSet : Group.IsSymmetricGeneratingSet genSet := by
  rw [Group.isSymmetricGeneratingSet_iff]
  refine ⟨?_, ?_⟩
  · ext g; simp only [Set.mem_inv, mem_genSet_iff]
    constructor
    · rintro (h | h | h)
      · exact Or.inl ((inv_eq_iff_eq_inv.mp h).trans genA_inv)
      · exact Or.inr (Or.inr (inv_eq_iff_eq_inv.mp h))
      · exact Or.inr (Or.inl ((inv_eq_iff_eq_inv.mp h).trans (inv_inv genB)))
    · rintro (rfl | rfl | rfl)
      · exact Or.inl genA_inv
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (inv_inv genB))
  · rw [eq_top_iff, ← closure_coe_S_coe_T_mul_coe_S]
    refine Subgroup.closure_mono ?_
    rintro g (rfl | rfl)
    · exact mem_genSet_iff.mpr (Or.inl genA_def.symm)
    · exact mem_genSet_iff.mpr (Or.inr (Or.inl genB_def.symm))

/-! ### Section 2: Reduced Word Equivalence and Word Length -/

/-- The `Bool`-indexed cyclic factors `ℤ/2ℤ` (`false`) and `ℤ/3ℤ` (`true`) whose free product is
isomorphic to `PSL(2, ℤ)`. -/
abbrev ModularFactor : Bool → Type :=
  fun b ↦ Bool.rec (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) b

/-- Decidable equality on each factor of `ModularFactor`. -/
scoped instance instDecidableEqModularFactor : ∀ b : Bool, DecidableEq (ModularFactor b)
  | false => inferInstanceAs (DecidableEq (Multiplicative (ZMod 2)))
  | true => inferInstanceAs (DecidableEq (Multiplicative (ZMod 3)))

/-- Multiplicative isomorphism between `Monoid.CoprodI ModularFactor` and `PSL(2, ℤ)`. -/
noncomputable def psl2zCoprodIEquiv : Monoid.CoprodI ModularFactor ≃* PSL(2, ℤ) :=
  (Monoid.coprodBoolEquiv (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))).trans
    ModularGroup.psl2zCoprodEquiv
/-- Explicit definition of `psl2zCoprodIEquiv`. -/
theorem psl2zCoprodIEquiv_def :
    psl2zCoprodIEquiv =
      (Monoid.coprodBoolEquiv (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))).trans
        ModularGroup.psl2zCoprodEquiv := by rfl
/-- Evaluation of `psl2zCoprodIEquiv` on the `false` (`ℤ/2ℤ`) factor. -/
theorem psl2zCoprodIEquiv_of_false (x : Multiplicative (ZMod 2)) :
    psl2zCoprodIEquiv (of (M := ModularFactor) (i := false) x) =
      genA ^ (Multiplicative.toAdd x).val := by
  rw [psl2zCoprodIEquiv_def, MulEquiv.trans_apply, Monoid.coprodBoolEquiv_apply_of_false,
    ModularGroup.psl2zCoprodEquiv_inl, genA_def]
/-- Evaluation of `psl2zCoprodIEquiv` on the `true` (`ℤ/3ℤ`) factor. -/
theorem psl2zCoprodIEquiv_of_true (x : Multiplicative (ZMod 3)) :
    psl2zCoprodIEquiv (of (M := ModularFactor) (i := true) x) =
      genB ^ (Multiplicative.toAdd x).val := by
  rw [psl2zCoprodIEquiv_def, MulEquiv.trans_apply, Monoid.coprodBoolEquiv_apply_of_true,
    ModularGroup.psl2zCoprodEquiv_inr, genB_def]
/-- Evaluation of `psl2zCoprodIEquiv.symm` on `genA`. -/
@[simp] theorem psl2zCoprodIEquiv_symm_genA :
    psl2zCoprodIEquiv.symm genA =
      of (M := ModularFactor) (i := false) (Multiplicative.ofAdd 1) :=
  psl2zCoprodIEquiv.injective <| by
    rw [MulEquiv.apply_symm_apply, psl2zCoprodIEquiv_of_false]
    change genA = genA ^ 1; rw [pow_one]
/-- Evaluation of `psl2zCoprodIEquiv.symm` on `genB`. -/
@[simp] theorem psl2zCoprodIEquiv_symm_genB :
    psl2zCoprodIEquiv.symm genB =
      of (M := ModularFactor) (i := true) (Multiplicative.ofAdd 1) :=
  psl2zCoprodIEquiv.injective <| by
    rw [MulEquiv.apply_symm_apply, psl2zCoprodIEquiv_of_true]
    change genB = genB ^ 1; rw [pow_one]
/-- Evaluation of `psl2zCoprodIEquiv.symm` on `genB⁻¹`. -/
@[simp] theorem psl2zCoprodIEquiv_symm_genB_inv :
    psl2zCoprodIEquiv.symm genB⁻¹ =
      of (M := ModularFactor) (i := true) (Multiplicative.ofAdd 2) :=
  psl2zCoprodIEquiv.injective <| by
    rw [MulEquiv.apply_symm_apply, psl2zCoprodIEquiv_of_true]
    change genB⁻¹ = genB ^ 2; exact genB_inv

/-- The canonical reduced word in `Monoid.CoprodI.Word ModularFactor` representing an element
of `PSL(2, ℤ)`. -/
noncomputable def coprodWord (g : PSL(2, ℤ)) : Word ModularFactor :=
  Word.equiv (psl2zCoprodIEquiv.symm g)
/-- Explicit definition of `coprodWord`. -/
theorem coprodWord_def (g : PSL(2, ℤ)) :
    coprodWord g = Word.equiv (psl2zCoprodIEquiv.symm g) := by rfl

/-- Construct a reduced word in `Monoid.CoprodI.Word ModularFactor` from a valid letter list. -/
def wordOfList (l : List (Σ i : Bool, ModularFactor i)) (h₁ : ∀ x ∈ l, x.2 ≠ 1)
    (h₂ : l.IsChain (fun a b ↦ a.1 ≠ b.1)) : Word ModularFactor := ⟨l, h₁, h₂⟩
/-- Explicit definition of `wordOfList`. -/
theorem wordOfList_def (l : List (Σ i : Bool, ModularFactor i)) (h₁ : ∀ x ∈ l, x.2 ≠ 1)
    (h₂ : l.IsChain (fun a b ↦ a.1 ≠ b.1)) : wordOfList l h₁ h₂ = ⟨l, h₁, h₂⟩ := by rfl
/-- The underlying list of `wordOfList l h₁ h₂` is `l`. -/
@[simp] theorem wordOfList_toList (l : List (Σ i : Bool, ModularFactor i))
    (h₁ : ∀ x ∈ l, x.2 ≠ 1) (h₂ : l.IsChain (fun a b ↦ a.1 ≠ b.1)) :
    (wordOfList l h₁ h₂).toList = l := by rfl

/-- The reduced-word map `coprodWord` is injective. -/
theorem coprodWord_injective : Function.Injective coprodWord :=
  Word.equiv.injective.comp psl2zCoprodIEquiv.symm.injective
/-- Evaluating the reduced word of `g : PSL(2, ℤ)` recovers `g`. -/
@[simp] theorem psl2zCoprodIEquiv_prod_coprodWord (g : PSL(2, ℤ)) :
    psl2zCoprodIEquiv (coprodWord g).prod = g := by
  rw [coprodWord_def]
  change psl2zCoprodIEquiv (Word.equiv.symm (Word.equiv (psl2zCoprodIEquiv.symm g))) = g
  rw [Equiv.symm_apply_apply, MulEquiv.apply_symm_apply]
/-- The reduced word of the product of a reduced word `w` is `w` itself. -/
@[simp] theorem coprodWord_psl2zCoprodIEquiv_prod (w : Word ModularFactor) :
    coprodWord (psl2zCoprodIEquiv w.prod) = w := by
  rw [coprodWord_def, MulEquiv.symm_apply_apply]; exact Word.equiv.apply_symm_apply w
/-- A reduced word list whose evaluation equals `g` is the reduced word of `g`. -/
theorem coprodWord_eq_wordOfList {g : PSL(2, ℤ)} {l : List (Σ i : Bool, ModularFactor i)}
    (h₁ : ∀ x ∈ l, x.2 ≠ 1) (h₂ : l.IsChain (fun a b ↦ a.1 ≠ b.1))
    (heval : psl2zCoprodIEquiv (wordOfList l h₁ h₂).prod = g) :
    coprodWord g = wordOfList l h₁ h₂ := by
  rw [← heval, coprodWord_psl2zCoprodIEquiv_prod]
/-- The reduced word of `1 : PSL(2, ℤ)` is the empty word. -/
@[simp] theorem coprodWord_one : coprodWord 1 = Word.empty := by
  apply coprodWord_eq_wordOfList (l := []) (by simp) List.isChain_nil
  change psl2zCoprodIEquiv (Word.empty : Word ModularFactor).prod = 1; simp

private lemma coprodWord_singleton {i : Bool} (m : ModularFactor i) (hm : m ≠ 1) {g : PSL(2, ℤ)}
    (hg : psl2zCoprodIEquiv (of m) = g) : (coprodWord g).toList = [⟨i, m⟩] := by
  have h1 : ∀ x ∈ ([⟨i, m⟩] : List (Σ j : Bool, ModularFactor j)), x.2 ≠ 1 := by
    intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hm
  exact congrArg Word.toList <| coprodWord_eq_wordOfList h1 (List.isChain_singleton _) (by
    change psl2zCoprodIEquiv (of m * 1) = g; rw [mul_one, hg])

/-- The reduced word of `genA` is the singleton `[⟨false, ofAdd 1⟩]`. -/
@[simp] theorem coprodWord_genA :
    (coprodWord genA).toList = [⟨false, Multiplicative.ofAdd 1⟩] :=
  coprodWord_singleton (i := false) (Multiplicative.ofAdd 1) (by decide) (by
    rw [psl2zCoprodIEquiv_of_false]; change genA ^ 1 = genA; rw [pow_one])
/-- The reduced word of `genB` is the singleton `[⟨true, ofAdd 1⟩]`. -/
@[simp] theorem coprodWord_genB :
    (coprodWord genB).toList = [⟨true, Multiplicative.ofAdd 1⟩] :=
  coprodWord_singleton (i := true) (Multiplicative.ofAdd 1) (by decide) (by
    rw [psl2zCoprodIEquiv_of_true]; change genB ^ 1 = genB; rw [pow_one])
/-- The reduced word of `genB⁻¹` is the singleton `[⟨true, ofAdd 2⟩]`. -/
@[simp] theorem coprodWord_genB_inv :
    (coprodWord genB⁻¹).toList = [⟨true, Multiplicative.ofAdd 2⟩] :=
  coprodWord_singleton (i := true) (Multiplicative.ofAdd 2) (by decide) (by
    rw [psl2zCoprodIEquiv_of_true]; change genB ^ 2 = genB⁻¹; exact genB_inv.symm)

private noncomputable def evalLetter (x : Σ i : Bool, ModularFactor i) : PSL(2, ℤ) :=
  psl2zCoprodIEquiv (of x.2)
private noncomputable def evalList (l : List (Σ i : Bool, ModularFactor i)) : PSL(2, ℤ) :=
  (l.map evalLetter).prod
private lemma evalList_nil : evalList [] = 1 := rfl
private lemma evalList_cons (x l) : evalList (x :: l) = evalLetter x * evalList l := by
  simp [evalList]
private lemma evalList_singleton (x) : evalList [x] = evalLetter x := by simp [evalList]
private lemma evalList_append (l₁ l₂) : evalList (l₁ ++ l₂) = evalList l₁ * evalList l₂ := by
  simp [evalList]
private lemma evalList_word_toList (w : Word ModularFactor) :
    evalList w.toList = psl2zCoprodIEquiv w.prod := by
  rw [evalList, Word.prod, map_list_prod, List.map_map]; rfl
private lemma evalList_coprodWord (g : PSL(2, ℤ)) : evalList (coprodWord g).toList = g := by
  rw [evalList_word_toList, psl2zCoprodIEquiv_prod_coprodWord]
private lemma coprodWord_toList_eq_of_evalList {g : PSL(2, ℤ)}
    {l : List (Σ i : Bool, ModularFactor i)} (h₁ : ∀ x ∈ l, x.2 ≠ 1)
    (h₂ : l.IsChain (fun a b ↦ a.1 ≠ b.1)) (heval : evalList l = g) :
    (coprodWord g).toList = l :=
  congrArg Word.toList <|
    coprodWord_eq_wordOfList h₁ h₂ (by rw [← evalList_word_toList, wordOfList_toList, heval])

private lemma evalLetter_mem_genSet {x : Σ i : Bool, ModularFactor i} (hx : x.2 ≠ 1) :
    evalLetter x ∈ genSet := by
  rcases x with ⟨b, m⟩; cases b <;> obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective m <;>
    fin_cases a
  · exact absurd rfl hx
  · change psl2zCoprodIEquiv (of (M := ModularFactor) (i := false) (Multiplicative.ofAdd 1)) ∈ _
    rw [psl2zCoprodIEquiv_of_false, mem_genSet_iff]
    exact Or.inl (by change genA ^ 1 = genA; rw [pow_one])
  · exact absurd rfl hx
  · change psl2zCoprodIEquiv (of (M := ModularFactor) (i := true) (Multiplicative.ofAdd 1)) ∈ _
    rw [psl2zCoprodIEquiv_of_true, mem_genSet_iff]
    exact Or.inr (Or.inl (by change genB ^ 1 = genB; rw [pow_one]))
  · change psl2zCoprodIEquiv (of (M := ModularFactor) (i := true) (Multiplicative.ofAdd 2)) ∈ _
    rw [psl2zCoprodIEquiv_of_true, mem_genSet_iff]
    exact Or.inr (Or.inr (by change genB ^ 2 = genB⁻¹; exact genB_inv.symm))

private lemma length_of_smul_le {i : Bool} (m : ModularFactor i) (w : Word ModularFactor) :
    (of m • w).toList.length ≤ w.toList.length + 1 := by
  have htail : (Word.equivPair i w).tail.toList.length ≤ w.toList.length := by
    have hw := congrArg (fun u : Word ModularFactor ↦ u.toList.length)
      ((Word.equivPair i).symm_apply_apply w)
    rw [Word.equivPair_symm, Word.rcons] at hw; split_ifs at hw <;> simp [← hw]
  rw [Word.of_smul_def, Word.rcons]; split_ifs
  · exact htail.trans (Nat.le_succ _)
  · simpa using Nat.succ_le_succ htail

private lemma coprodWord_mul_length_le_of_mem_symmUnit {s g : PSL(2, ℤ)}
    (hs : s ∈ Group.symmUnit genSet) :
    (coprodWord (s * g)).toList.length ≤ (coprodWord g).toList.length + 1 := by
  have hsmul : ∀ {i : Bool} (m : ModularFactor i), psl2zCoprodIEquiv.symm s = of m →
      (coprodWord (s * g)).toList.length ≤ (coprodWord g).toList.length + 1 := by
    intro i m hm
    have hact : coprodWord (s * g) = of m • coprodWord g := by
      rw [coprodWord_def, coprodWord_def, map_mul, hm]
      change (of m * psl2zCoprodIEquiv.symm g) • (Word.empty : Word ModularFactor) =
        of m • (psl2zCoprodIEquiv.symm g • (Word.empty : Word ModularFactor))
      rw [mul_smul]
    rw [hact]; exact length_of_smul_le m (coprodWord g)
  have hmem : s ∈ genSet ∨ s = 1 := by
    rcases Group.mem_symmUnit_iff.mp hs with h | h | h
    · exact Or.inl h
    · exact Or.inl (by simpa using isSymmetricGeneratingSet_genSet.inv_mem h)
    · exact Or.inr h
  rcases hmem with hs | rfl
  · rcases mem_genSet_iff.mp hs with rfl | rfl | rfl
    · exact hsmul (i := false) (Multiplicative.ofAdd 1) psl2zCoprodIEquiv_symm_genA
    · exact hsmul (i := true) (Multiplicative.ofAdd 1) psl2zCoprodIEquiv_symm_genB
    · exact hsmul (i := true) (Multiplicative.ofAdd 2) psl2zCoprodIEquiv_symm_genB_inv
  · rw [one_mul]; exact Nat.le_succ _

private lemma coprodWord_length_le_of_isWordOver {l : List PSL(2, ℤ)} {g : PSL(2, ℤ)}
    (hw : Monoid.IsWordOver (Group.symmUnit genSet) l g) :
    (coprodWord g).toList.length ≤ l.length := by
  induction l generalizing g with
  | nil => rcases Monoid.isWordOver_iff.mp hw with ⟨_, hprod⟩; rw [← hprod]; simp
  | cons s tl ih =>
    rcases Monoid.isWordOver_iff.mp hw with ⟨hmem, hprod⟩
    have htl : Monoid.IsWordOver (Group.symmUnit genSet) tl tl.prod :=
      Monoid.isWordOver_iff.mpr ⟨fun a ha ↦ hmem a (List.mem_cons_of_mem s ha), rfl⟩
    rw [← hprod, List.prod_cons]
    exact (coprodWord_mul_length_le_of_mem_symmUnit
      (hmem s List.mem_cons_self)).trans (Nat.succ_le_succ (ih htl))

/-- The word length of `g : PSL(2, ℤ)` with respect to `genSet = {genA, genB, genB⁻¹}` equals
the length of its canonical reduced word in `(ℤ/2ℤ) * (ℤ/3ℤ)`. -/
theorem wordLength_genSet_eq_coprodWord_length (g : PSL(2, ℤ)) :
    Group.wordLength genSet g = (coprodWord g).toList.length := by
  apply le_antisymm
  · rw [Group.wordLength_def]
    have hword : Monoid.IsWordOver (Group.symmUnit genSet)
        ((coprodWord g).toList.map evalLetter) g := by
      rw [Monoid.isWordOver_iff]
      refine ⟨fun a ha ↦ ?_, evalList_coprodWord g⟩
      rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩
      exact Group.subset_symmUnit genSet (evalLetter_mem_genSet ((coprodWord g).ne_one x hx))
    simpa using Monoid.setWordLength_le_length hword
  · have hmem : g ∈ Submonoid.closure (Group.symmUnit genSet) := by
      have hg : g ∈ (Subgroup.closure genSet : Set PSL(2, ℤ)) := by
        rw [isSymmetricGeneratingSet_genSet.closure_eq_top]; trivial
      rwa [← Group.submonoid_closure_symmUnit_eq_subgroup_closure genSet] at hg
    obtain ⟨l, hword, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hmem
    rw [Group.wordLength_def, ← hlen]; exact coprodWord_length_le_of_isWordOver hword

/-- The generator `genA` has word length `1` with respect to `genSet`. -/
@[simp] theorem wordLength_genSet_genA : Group.wordLength genSet genA = 1 := by
  rw [wordLength_genSet_eq_coprodWord_length, coprodWord_genA]; rfl
/-- The generator `genB` has word length `1` with respect to `genSet`. -/
@[simp] theorem wordLength_genSet_genB : Group.wordLength genSet genB = 1 := by
  rw [wordLength_genSet_eq_coprodWord_length, coprodWord_genB]; rfl
/-- The generator `genB⁻¹` has word length `1` with respect to `genSet`. -/
theorem wordLength_genSet_genB_inv : Group.wordLength genSet genB⁻¹ = 1 := by
  rw [wordLength_genSet_eq_coprodWord_length, coprodWord_genB_inv]; rfl

/-! ### Section 3: Conjugacy-Class Word Length and Cyclically Reduced Classification -/

/-- The minimal word length (with respect to `genSet`) among all representatives of a conjugacy
class in `PSL(2, ℤ)`. -/
noncomputable def conjWordLength (c : ConjClasses PSL(2, ℤ)) : ℕ :=
  sInf {n : ℕ | ∃ g : PSL(2, ℤ), ConjClasses.mk g = c ∧ Group.wordLength genSet g = n}
/-- Explicit definition of `conjWordLength`. -/
theorem conjWordLength_def (c : ConjClasses PSL(2, ℤ)) :
    conjWordLength c =
      sInf {n : ℕ | ∃ g : PSL(2, ℤ), ConjClasses.mk g = c ∧ Group.wordLength genSet g = n} := by rfl
/-- The conjugacy-class word length of `[g]` is at most the word length of `g`. -/
theorem conjWordLength_le_wordLength {g : PSL(2, ℤ)} :
    conjWordLength (ConjClasses.mk g) ≤ Group.wordLength genSet g := Nat.sInf_le ⟨g, rfl, rfl⟩
/-- Every conjugacy class in `PSL(2, ℤ)` has a representative realizing `conjWordLength`. -/
theorem exists_wordLength_eq_conjWordLength (c : ConjClasses PSL(2, ℤ)) :
    ∃ g : PSL(2, ℤ), ConjClasses.mk g = c ∧ Group.wordLength genSet g = conjWordLength c := by
  obtain ⟨g₀, hg₀⟩ := ConjClasses.mk_surjective c
  exact Nat.sInf_mem (s := {n : ℕ | ∃ g : PSL(2, ℤ), ConjClasses.mk g = c ∧
    Group.wordLength genSet g = n}) ⟨Group.wordLength genSet g₀, g₀, hg₀, rfl⟩
/-- Conjugate elements of `PSL(2, ℤ)` have equal conjugacy-class word lengths. -/
theorem conjWordLength_mk_eq_of_isConj {g h : PSL(2, ℤ)} (hgh : IsConj g h) :
    conjWordLength (ConjClasses.mk g) = conjWordLength (ConjClasses.mk h) := by
  rw [ConjClasses.mk_eq_mk_iff_isConj.mpr hgh]

/-- An element `g : PSL(2, ℤ)` is cyclically reduced (of length at least `2`) if its reduced word
has length at least `2` and its first and last letters lie in distinct free-product factors. -/
def IsCyclicallyReduced (g : PSL(2, ℤ)) : Prop :=
  2 ≤ (coprodWord g).toList.length ∧
    ∀ hne : (coprodWord g).toList ≠ [],
      ((coprodWord g).toList.head hne).1 ≠ ((coprodWord g).toList.getLast hne).1
/-- Explicit definition of `IsCyclicallyReduced`. -/
theorem isCyclicallyReduced_def (g : PSL(2, ℤ)) :
    IsCyclicallyReduced g =
      (2 ≤ (coprodWord g).toList.length ∧
        ∀ hne : (coprodWord g).toList ≠ [],
          ((coprodWord g).toList.head hne).1 ≠ ((coprodWord g).toList.getLast hne).1) := by rfl
/-- Characterization of `IsCyclicallyReduced`. -/
@[simp] theorem isCyclicallyReduced_iff (g : PSL(2, ℤ)) :
    IsCyclicallyReduced g ↔
      2 ≤ (coprodWord g).toList.length ∧
        ∀ hne : (coprodWord g).toList ≠ [],
          ((coprodWord g).toList.head hne).1 ≠ ((coprodWord g).toList.getLast hne).1 := by
  rw [isCyclicallyReduced_def]

private def invLetter : (Σ i : Bool, ModularFactor i) → (Σ i : Bool, ModularFactor i)
  | ⟨false, x⟩ => ⟨false, x⁻¹⟩
  | ⟨true, x⟩ => ⟨true, x⁻¹⟩
private lemma invLetter_fst (x) : (invLetter x).1 = x.1 := by rcases x with ⟨b, m⟩; cases b <;> rfl
private lemma invLetter_invLetter (x) : invLetter (invLetter x) = x := by
  rcases x with ⟨b, m⟩; cases b <;> simp [invLetter]
private lemma invLetter_snd_ne_one {x : Σ i : Bool, ModularFactor i} (hx : x.2 ≠ 1) :
    (invLetter x).2 ≠ 1 := by rcases x with ⟨b, m⟩; cases b <;> exact inv_ne_one.mpr hx
private lemma evalLetter_invLetter (x : Σ i : Bool, ModularFactor i) :
    evalLetter (invLetter x) = (evalLetter x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left; rcases x with ⟨b, m⟩
  cases b <;> (
    dsimp only [invLetter, evalLetter]
    rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one])

private def invList (l : List (Σ i : Bool, ModularFactor i)) :
    List (Σ i : Bool, ModularFactor i) := l.reverse.map invLetter
private lemma invList_length (l) : (invList l).length = l.length := by simp [invList]
private lemma invList_invList (l) : invList (invList l) = l := by
  simp [invList, List.map_reverse, List.map_map, Function.comp_def, invLetter_invLetter]
private lemma invList_ne_one {l} (h : ∀ x ∈ l, x.2 ≠ 1) : ∀ x ∈ invList l, x.2 ≠ 1 := by
  intro x hx; rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
  exact invLetter_snd_ne_one (h y (List.mem_reverse.mp hy))
private lemma invList_isChain {l} (h : l.IsChain (fun a b ↦ a.1 ≠ b.1)) :
    (invList l).IsChain (fun a b ↦ a.1 ≠ b.1) := by
  rw [invList, List.isChain_map]
  refine (List.isChain_reverse.mpr h).imp fun a b hab ↦ ?_
  rw [invLetter_fst, invLetter_fst]; exact hab.symm
private lemma evalList_invList (l) : evalList (invList l) = (evalList l)⁻¹ := by
  induction l with
  | nil => simp [invList, evalList]
  | cons x tl ih =>
    simp only [invList, List.reverse_cons, List.map_append, List.map_singleton]
    rw [evalList_append, evalList_singleton, evalList_cons, mul_inv_rev, evalLetter_invLetter]
    exact congrArg (· * (evalLetter x)⁻¹) ih
private lemma invList_head?_fst (l) : ∀ y ∈ (invList l).head?, ∃ z ∈ l.getLast?, y.1 = z.1 := by
  intro y hy; rw [invList, List.head?_map, List.head?_reverse] at hy
  rcases Option.mem_map.mp hy with ⟨z, hz, rfl⟩; exact ⟨z, hz, invLetter_fst z⟩
private lemma coprodWord_inv_toList (g : PSL(2, ℤ)) :
    (coprodWord g⁻¹).toList = invList (coprodWord g).toList :=
  coprodWord_toList_eq_of_evalList (invList_ne_one (coprodWord g).ne_one)
    (invList_isChain (coprodWord g).chain_ne) (by rw [evalList_invList, evalList_coprodWord])
private lemma coprodWord_inv_head_fst {w : PSL(2, ℤ)} (hne : (coprodWord w⁻¹).toList ≠ [])
    (hne0 : (coprodWord w).toList ≠ []) :
    ((coprodWord w⁻¹).toList.head hne).1 = ((coprodWord w).toList.getLast hne0).1 := by
  have hmem : (coprodWord w⁻¹).toList.head hne ∈ (invList (coprodWord w).toList).head? := by
    rw [← coprodWord_inv_toList]; exact List.head?_eq_some_head hne
  obtain ⟨z, hz, h1⟩ := invList_head?_fst _ _ hmem
  rw [List.getLast?_eq_some_getLast hne0, Option.mem_some_iff] at hz
  exact h1.trans (congrArg Sigma.fst hz.symm)
private lemma isCyclicallyReduced_inv {w : PSL(2, ℤ)} (hw : IsCyclicallyReduced w) :
    IsCyclicallyReduced w⁻¹ := by
  refine ⟨by rw [coprodWord_inv_toList, invList_length]; exact hw.1, fun hne ↦ ?_⟩
  have hne0 : (coprodWord w).toList ≠ [] := fun h ↦ hne (by rw [coprodWord_inv_toList, h]; rfl)
  have hlst : ((coprodWord w⁻¹).toList.getLast hne).1 = ((coprodWord w).toList.head hne0).1 := by
    have h1 : (coprodWord w⁻¹).toList.getLast hne = invLetter ((coprodWord w).toList.head hne0) :=
      by simp [coprodWord_inv_toList, invList, List.getLast_reverse]
    rw [h1, invLetter_fst]
  rw [coprodWord_inv_head_fst hne hne0, hlst]; exact (hw.2 hne0).symm

private def mulSameLetter (x y : Σ i : Bool, ModularFactor i) (h : x.1 = y.1) :
    Σ i : Bool, ModularFactor i := ⟨y.1, (h ▸ x.2) * y.2⟩
private lemma evalLetter_mulSameLetter (x y : Σ i : Bool, ModularFactor i) (h : x.1 = y.1) :
    evalLetter (mulSameLetter x y h) = evalLetter x * evalLetter y := by
  rcases x with ⟨bx, xv⟩; rcases y with ⟨by_, yv⟩; cases h
  rw [mulSameLetter, evalLetter, evalLetter, evalLetter, ← map_mul, ← map_mul]
private lemma mulSameLetter_eq_one_imp_evalLetter (x y : Σ i : Bool, ModularFactor i)
    (h : x.1 = y.1) (h1 : (mulSameLetter x y h).2 = 1) : evalLetter x * evalLetter y = 1 := by
  rcases x with ⟨bx, xv⟩; rcases y with ⟨by_, yv⟩; cases h
  change xv * yv = 1 at h1; rw [evalLetter, evalLetter, ← map_mul, ← map_mul]
  change psl2zCoprodIEquiv (of (xv * yv)) = 1; rw [h1, map_one, map_one]
private lemma evalList_rotate_isConj (l : List (Σ i : Bool, ModularFactor i)) (k : ℕ) :
    IsConj (evalList l) (evalList (l.rotate k)) := by
  induction k with
  | zero => rw [List.rotate_zero]
  | succ k ih =>
    refine ih.trans ?_; rw [← List.rotate_rotate]
    cases h : l.rotate k with
    | nil => rw [List.rotate_nil]
    | cons a tl =>
      rw [List.rotate_cons_succ, List.rotate_zero, evalList_cons, evalList_append,
        evalList_singleton, isConj_iff]
      exact ⟨(evalLetter a)⁻¹, by group⟩

private lemma conj_step_head {n : ℕ}
    (ih : ∀ (u w : PSL(2, ℤ)), (coprodWord u).toList.length = n → IsCyclicallyReduced w →
      (List.IsRotated (coprodWord w).toList (coprodWord (u * w * u⁻¹)).toList ∧
          (coprodWord (u * w * u⁻¹)).toList.length = (coprodWord w).toList.length) ∨
        (coprodWord w).toList.length < (coprodWord (u * w * u⁻¹)).toList.length)
    {u w : PSL(2, ℤ)} (hu : (coprodWord u).toList.length = n + 1) (hw : IsCyclicallyReduced w)
    (hux_hd : ∀ (hu_ne : (coprodWord u).toList ≠ []) (hw_ne : (coprodWord w).toList ≠ []),
      ((coprodWord u).toList.getLast hu_ne).1 = ((coprodWord w).toList.head hw_ne).1) :
    (List.IsRotated (coprodWord w).toList (coprodWord (u * w * u⁻¹)).toList ∧
        (coprodWord (u * w * u⁻¹)).toList.length = (coprodWord w).toList.length) ∨
      (coprodWord w).toList.length < (coprodWord (u * w * u⁻¹)).toList.length := by
  have hu_ne : (coprodWord u).toList ≠ [] := by intro h; simp [h] at hu
  set q := (coprodWord u).toList.dropLast; set x := (coprodWord u).toList.getLast hu_ne
  have hux : q ++ [x] = (coprodWord u).toList := List.dropLast_append_getLast hu_ne
  have hq_len : q.length = n := by simpa [hu] using congrArg List.length hux
  have hq_ne1 : ∀ a ∈ q, a.2 ≠ 1 :=
    fun a ha ↦ (coprodWord u).ne_one a (hux ▸ List.mem_append_left _ ha)
  have hx_ne1 : x.2 ≠ 1 :=
    (coprodWord u).ne_one x (hux ▸ List.mem_append_right _ List.mem_cons_self)
  have hu_chain : (q ++ [x]).IsChain (fun a b ↦ a.1 ≠ b.1) := hux ▸ (coprodWord u).chain_ne
  rw [List.isChain_append] at hu_chain
  have hq_last_ne_x : ∀ a ∈ q.getLast?, a.1 ≠ x.1 := fun a ha ↦ hu_chain.2.2 a ha x (by simp)
  set qElem : PSL(2, ℤ) := evalList q
  have hq_word : (coprodWord qElem).toList = q :=
    coprodWord_toList_eq_of_evalList hq_ne1 hu_chain.1 rfl
  have hconj_eq : u * w * u⁻¹ = qElem * (evalLetter x * w * (evalLetter x)⁻¹) * qElem⁻¹ := by
    have hu_eq : u = qElem * evalLetter x := by
      rw [← evalList_coprodWord u, ← hux, evalList_append, evalList_singleton]
    rw [hu_eq]; group
  have hwl_ne : (coprodWord w).toList ≠ [] := by intro h; have := hw.1; simp [h] at this
  rcases List.exists_cons_of_ne_nil hwl_ne with ⟨w0, wTail, hwl_cons⟩
  have hwTail_ne : wTail ≠ [] := by intro h; have := hw.1; rw [hwl_cons, h] at this; simp at this
  have hx_w0 : x.1 = w0.1 := by simpa [hwl_cons] using hux_hd hu_ne hwl_ne
  have hw0_ne_last : w0.1 ≠ (wTail.getLast hwTail_ne).1 := by
    simpa [hwl_cons, hwTail_ne] using hw.2 hwl_ne
  have hcons_chain : (w0 :: wTail).IsChain (fun a b ↦ a.1 ≠ b.1) :=
    hwl_cons ▸ (coprodWord w).chain_ne
  rw [List.isChain_cons] at hcons_chain
  have hw_eq : w = evalLetter w0 * evalList wTail := by
    rw [← evalList_coprodWord w, hwl_cons, evalList_cons]
  set c := mulSameLetter x w0 hx_w0
  by_cases hc : c.2 = 1
  · have hmul1 : evalLetter x * evalLetter w0 = 1 :=
      mulSameLetter_eq_one_imp_evalLetter x w0 hx_w0 hc
    set w' := evalLetter x * w * (evalLetter x)⁻¹
    have hw'_eval : evalList (wTail ++ [w0]) = w' := by
      rw [evalList_append, evalList_singleton]; simp only [w']
      rw [hw_eq, (eq_inv_of_mul_eq_one_right hmul1).symm, ← mul_assoc, hmul1, one_mul]
    have hw'_ne1 : ∀ a ∈ wTail ++ [w0], a.2 ≠ 1 := by
      intro a ha; apply (coprodWord w).ne_one; rw [hwl_cons]
      rcases List.mem_append.mp ha with ha | ha
      · exact List.mem_cons_of_mem _ ha
      · simp only [List.mem_singleton] at ha; subst ha; exact List.mem_cons_self
    have hw'_chain : (wTail ++ [w0]).IsChain (fun a b ↦ a.1 ≠ b.1) := by
      rw [List.isChain_append]
      refine ⟨hcons_chain.2, List.isChain_singleton _, fun a ha b hb ↦ ?_⟩
      rw [List.getLast?_eq_some_getLast hwTail_ne, Option.mem_some_iff] at ha
      simp only [List.head?_cons, Option.mem_some_iff] at hb; subst ha; subst hb
      exact hw0_ne_last.symm
    have hw'_word : (coprodWord w').toList = wTail ++ [w0] :=
      coprodWord_toList_eq_of_evalList hw'_ne1 hw'_chain hw'_eval
    have hw'_len : (coprodWord w').toList.length = (coprodWord w).toList.length := by
      rw [hw'_word, hwl_cons]; simp
    have hw'_cr : IsCyclicallyReduced w' := by
      refine ⟨by rw [hw'_len]; exact hw.1, fun hne' ↦ ?_⟩
      have hhd : (coprodWord w').toList.head hne' = wTail.head hwTail_ne := by
        simp [hw'_word, List.head_append_of_ne_nil hwTail_ne]
      have hlst : (coprodWord w').toList.getLast hne' = w0 := by simp [hw'_word]
      rw [hhd, hlst]; exact (hcons_chain.1 _ (List.head?_eq_some_head hwTail_ne)).symm
    have hstep := ih qElem w' (by rw [hq_word, hq_len]) hw'_cr
    rw [← hconj_eq] at hstep
    rcases hstep with ⟨hrot, hlen⟩ | hlt
    · left; refine ⟨?_, hlen.trans hw'_len⟩
      have hrot1 : List.IsRotated (coprodWord w).toList (coprodWord w').toList := by
        rw [hwl_cons, hw'_word]; exact (List.isRotated_concat w0 wTail).symm
      exact hrot1.trans hrot
    · right; rwa [hw'_len] at hlt
  · set L := q ++ (c :: wTail) ++ (invLetter x :: invList q)
    have hL_eval : evalList L = u * w * u⁻¹ := by
      rw [hconj_eq]; simp only [L, c, qElem, evalList_append, evalList_cons,
        evalLetter_mulSameLetter, evalLetter_invLetter, evalList_invList, hw_eq]; group
    have hL_ne1 : ∀ a ∈ L, a.2 ≠ 1 := by
      intro a ha; simp only [L, List.mem_append, List.mem_cons] at ha
      rcases ha with (ha | rfl | ha) | (rfl | ha)
      · exact hq_ne1 a ha
      · exact hc
      · exact (coprodWord w).ne_one a (hwl_cons ▸ List.mem_cons_of_mem _ ha)
      · exact invLetter_snd_ne_one hx_ne1
      · exact invList_ne_one hq_ne1 a ha
    have hL_chain : L.IsChain (fun a b ↦ a.1 ≠ b.1) := by
      have hc_tail : (c :: wTail).IsChain (fun a b ↦ a.1 ≠ b.1) :=
        List.isChain_cons.mpr ⟨fun y hy ↦ hcons_chain.1 y hy, hcons_chain.2⟩
      have hinv : (invLetter x :: invList q).IsChain (fun a b ↦ a.1 ≠ b.1) := by
        refine List.isChain_cons.mpr ⟨fun y hy ↦ ?_, invList_isChain hu_chain.1⟩
        obtain ⟨z, hz, hyz⟩ := invList_head?_fst q y hy
        rw [invLetter_fst, hyz]; exact (hq_last_ne_x z hz).symm
      rw [List.isChain_append]; refine ⟨?_, hinv, fun a ha b hb ↦ ?_⟩
      · rw [List.isChain_append]; refine ⟨hu_chain.1, hc_tail, fun a ha b hb ↦ ?_⟩
        simp only [List.head?_cons, Option.mem_some_iff] at hb; subst hb
        change a.1 ≠ w0.1; rw [← hx_w0]; exact hq_last_ne_x a ha
      · simp only [List.head?_cons, Option.mem_some_iff] at hb; subst hb
        have hne1 : c :: wTail ≠ [] := List.cons_ne_nil _ _
        rw [List.getLast?_append_of_ne_nil _ hne1, List.getLast?_eq_some_getLast hne1,
          Option.mem_some_iff] at ha; subst ha
        have hgl : (c :: wTail).getLast hne1 = wTail.getLast hwTail_ne := by simp [hwTail_ne]
        rw [hgl, invLetter_fst, hx_w0]; exact hw0_ne_last.symm
    right; rw [coprodWord_toList_eq_of_evalList hL_ne1 hL_chain hL_eval]
    simp only [L, List.length_append, List.length_cons, invList_length, hwl_cons]; omega

private lemma conj_of_isCyclicallyReduced_aux (n : ℕ) :
    ∀ (u w : PSL(2, ℤ)), (coprodWord u).toList.length = n → IsCyclicallyReduced w →
      (List.IsRotated (coprodWord w).toList (coprodWord (u * w * u⁻¹)).toList ∧
          (coprodWord (u * w * u⁻¹)).toList.length = (coprodWord w).toList.length) ∨
        (coprodWord w).toList.length < (coprodWord (u * w * u⁻¹)).toList.length := by
  induction n with
  | zero =>
    intro u w hu _
    have hu1 : u = 1 := by
      rw [← evalList_coprodWord u, List.eq_nil_of_length_eq_zero hu, evalList_nil]
    subst hu1; left; simp [List.IsRotated.refl]
  | succ n ih =>
    intro u w hu hw
    have hu_ne : (coprodWord u).toList ≠ [] := by intro h; simp [h] at hu
    have hw_ne : (coprodWord w).toList ≠ [] := by intro h; have := hw.1; simp [h] at this
    have hcases : ((coprodWord u).toList.getLast hu_ne).1 = ((coprodWord w).toList.head hw_ne).1 ∨
        ((coprodWord u).toList.getLast hu_ne).1 = ((coprodWord w).toList.getLast hw_ne).1 := by
      have hne := hw.2 hw_ne
      cases h1 : ((coprodWord u).toList.getLast hu_ne).1 <;>
        cases h2 : ((coprodWord w).toList.head hw_ne).1 <;>
        cases h3 : ((coprodWord w).toList.getLast hw_ne).1 <;> simp_all
    rcases hcases with hx_hd | hx_lst
    · exact conj_step_head ih hu hw fun _ _ ↦ hx_hd
    · have hstep := conj_step_head ih hu (isCyclicallyReduced_inv hw) fun _ hw' ↦ by
        rw [coprodWord_inv_head_fst hw' hw_ne]; exact hx_lst
      have hconj_inv : u * w⁻¹ * u⁻¹ = (u * w * u⁻¹)⁻¹ := by group
      rw [hconj_inv, coprodWord_inv_toList, coprodWord_inv_toList, invList_length,
        invList_length] at hstep
      rcases hstep with ⟨hrot, hlen⟩ | hlt
      · left; refine ⟨?_, hlen⟩
        have hrot' : List.IsRotated (invList (invList (coprodWord w).toList))
            (invList (invList (coprodWord (u * w * u⁻¹)).toList)) := hrot.reverse.map invLetter
        rwa [invList_invList, invList_invList] at hrot'
      · exact Or.inr hlt

/-- Every conjugate `u * w * u⁻¹` of a cyclically reduced word `w` either has reduced word equal
to a cyclic shift of `coprodWord w` (with the same word length) or has strictly greater word
length than `w`. -/
theorem conj_of_isCyclicallyReduced (w u : PSL(2, ℤ)) (hw : IsCyclicallyReduced w) :
    (List.IsRotated (coprodWord w).toList (coprodWord (u * w * u⁻¹)).toList ∧
        Group.wordLength genSet (u * w * u⁻¹) = Group.wordLength genSet w) ∨
      Group.wordLength genSet w < Group.wordLength genSet (u * w * u⁻¹) := by
  simp only [wordLength_genSet_eq_coprodWord_length]
  exact conj_of_isCyclicallyReduced_aux (coprodWord u).toList.length u w rfl hw

/-- A cyclically reduced element realizes the minimal word length in its conjugacy class. -/
theorem conjWordLength_of_isCyclicallyReduced {w : PSL(2, ℤ)} (hw : IsCyclicallyReduced w) :
    conjWordLength (ConjClasses.mk w) = Group.wordLength genSet w := by
  apply le_antisymm conjWordLength_le_wordLength
  obtain ⟨g, hgc, hg_len⟩ := exists_wordLength_eq_conjWordLength (ConjClasses.mk w)
  obtain ⟨u, hu⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hgc).symm
  rw [← hg_len, ← hu]
  rcases conj_of_isCyclicallyReduced w u hw with ⟨_, hlen⟩ | hlt
  · exact hlen.symm.le
  · exact hlt.le

/-- Two cyclically reduced elements of `PSL(2, ℤ)` are conjugate if and only if their reduced
words are cyclic shifts of each other. -/
theorem isConj_iff_isRotated_of_isCyclicallyReduced {w₁ w₂ : PSL(2, ℤ)}
    (hw₁ : IsCyclicallyReduced w₁) (hw₂ : IsCyclicallyReduced w₂) :
    IsConj w₁ w₂ ↔ List.IsRotated (coprodWord w₁).toList (coprodWord w₂).toList := by
  constructor
  · intro hconj
    have hlen : Group.wordLength genSet w₁ = Group.wordLength genSet w₂ := by
      rw [← conjWordLength_of_isCyclicallyReduced hw₁,
        ← conjWordLength_of_isCyclicallyReduced hw₂]
      exact conjWordLength_mk_eq_of_isConj hconj
    obtain ⟨u, hu⟩ := isConj_iff.mp hconj
    rcases conj_of_isCyclicallyReduced w₁ u hw₁ with ⟨hrot, _⟩ | hlt
    · rwa [hu] at hrot
    · rw [hu, hlen] at hlt; exact absurd hlt (lt_irrefl _)
  · rintro ⟨k, hk⟩
    have h := evalList_rotate_isConj (coprodWord w₁).toList k
    rwa [hk, evalList_coprodWord, evalList_coprodWord] at h

/-- Every cyclically reduced element of `PSL(2, ℤ)` has infinite order. -/
theorem not_isOfFinOrder_of_isCyclicallyReduced {w : PSL(2, ℤ)} (hw : IsCyclicallyReduced w) :
    ¬ IsOfFinOrder w := by
  intro hfin
  have hcontra : ∀ {g : PSL(2, ℤ)}, IsConj w g → Group.wordLength genSet g ≤ 1 → False := by
    intro g h hg
    have hge2 : 2 ≤ conjWordLength (ConjClasses.mk w) := by
      rw [conjWordLength_of_isCyclicallyReduced hw, wordLength_genSet_eq_coprodWord_length]
      exact hw.1
    have hle : conjWordLength (ConjClasses.mk w) ≤ 1 := by
      rw [conjWordLength_mk_eq_of_isConj h]; exact conjWordLength_le_wordLength.trans hg
    omega
  rcases ModularGroup.isConj_psl2z_of_isOfFinOrder hfin with h | h | h | h
  · exact hcontra h (by simp [Group.wordLength_one])
  · rw [← genA_def] at h; exact hcontra h (by simp)
  · have hU : (U : PSL(2, ℤ)) = genB⁻¹ := by
      rw [ModularGroup.coe_U_eq_coe_T_mul_coe_S_sq, ← genB_def, ← genB_inv]
    rw [hU] at h; exact hcontra h (by simp)
  · have hU2 : (U : PSL(2, ℤ)) ^ 2 = genB := by
      rw [← ModularGroup.coe_T_mul_coe_S_eq_coe_U_sq, ← genB_def]
    rw [hU2] at h; exact hcontra h (by simp)

end Papers.arxiv_2402_10437
