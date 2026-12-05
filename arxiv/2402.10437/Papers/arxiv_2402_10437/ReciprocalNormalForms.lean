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

public import Papers.arxiv_2402_10437.Compositions
public import Papers.arxiv_2402_10437.ModularWords

/-!
# Reciprocal Normal Forms, 2-to-1 Conjugacy Fibers, and Cyclic Run Invariance

This module formalizes the normal-form theory of reciprocal words in `PSL(2, ℤ) ≃* (ℤ/2ℤ) * (ℤ/3ℤ)`
from Sections 2 and 3 of Ara Basmajian and Robert Suzzi Valli, *Counting cusp excursions of
reciprocal geodesics* (`arXiv:2402.10437v1`), proved under standard Lean axioms:

1. **Sign-controlled letters, half-words, and normal forms**: `genBSign`, `fullSigns`,
   `normalFormList`, `halfWord`, and `normalForm`, proving `normalForm x = a (h a h⁻¹)`,
   reduced-word equality, cyclic reduction, exact word length `4 * t`, conjugacy word length
   `4 * t`, and injectivity of `normalForm`.
2. **Algebraic reduction**: Every element `a (γ a γ⁻¹)` with `γ ≠ 1` and `γ ≠ a` is conjugate in
   `PSL(2, ℤ)` to `normalForm x` for some `t ≥ 1` and `x : SignedTuple t`.
3. **Exact 2-to-1 conjugacy fibers**: Using the minimal positive period of the anti-palindromic
   periodic sequence `fullSigns x`, every conjugacy fiber in `SignedTuple t` (`t ≥ 1`) has exact
   cardinality `2` (`card_normalForm_conj_fiber`).
4. **Cyclic run invariance**: Counting circular run-starts of length `> D` on `fullSigns x`
   (`cyclicExcursionCount`), proving it equals twice the number of runs `> D` of `x` and is
   invariant under conjugacy of normal forms (`excursionCount_eq_of_isConj_normalForm`,
   `isExcursionComposition_runLengths_iff_of_isConj`).

## Main declarations

* `Papers.arxiv_2402_10437.genBSign`, `Papers.arxiv_2402_10437.fullSigns`,
  `Papers.arxiv_2402_10437.normalFormList`, `Papers.arxiv_2402_10437.halfWord`,
  `Papers.arxiv_2402_10437.normalForm`.
* `Papers.arxiv_2402_10437.exists_isConj_normalForm_of_involution_prod`,
  `Papers.arxiv_2402_10437.exists_conj_involution_prod_iff_exists_normalForm`.
* `Papers.arxiv_2402_10437.shiftFullSigns`, `Papers.arxiv_2402_10437.isConj_normalForm_iff`,
  `Papers.arxiv_2402_10437.card_normalForm_conj_fiber`.
* `Papers.arxiv_2402_10437.cyclicExcursionCount`,
  `Papers.arxiv_2402_10437.cyclicExcursionCount_eq_two_mul`,
  `Papers.arxiv_2402_10437.excursionCount_eq_of_isConj_normalForm`,
  `Papers.arxiv_2402_10437.isExcursionComposition_runLengths_iff_of_isConj`.
-/

public section

namespace Papers.arxiv_2402_10437

open Monoid.CoprodI
open scoped MatrixGroups

/-! ### Section 1: Sign-Controlled Letters, Half-Words, and Reciprocal Normal Forms -/

/-- The signed `b`-generator: `genB` for `true` (`+1`) and `genB⁻¹` for `false` (`-1`). -/
def genBSign (b : Bool) : PSL(2, ℤ) := if b then genB else genB⁻¹
/-- Explicit definition of `genBSign`. -/
theorem genBSign_def (b : Bool) : genBSign b = if b then genB else genB⁻¹ := by rfl
/-- `genBSign true` equals `genB`. -/
@[simp] theorem genBSign_true : genBSign true = genB := by rw [genBSign_def]; rfl
/-- `genBSign false` equals `genB⁻¹`. -/
@[simp] theorem genBSign_false : genBSign false = genB⁻¹ := by rw [genBSign_def]; rfl
/-- Negating the sign inverts `genBSign b`. -/
@[simp] theorem genBSign_not (b : Bool) : genBSign (!b) = (genBSign b)⁻¹ := by cases b <;> simp
/-- `genBSign b` is never trivial. -/
@[simp] theorem genBSign_ne_one (b : Bool) : genBSign b ≠ 1 := by
  cases b; · exact genB_inv_ne_one
  · exact genB_ne_one

/-- Anti-palindromic extension of `x : SignedTuple t` to length `2 * t`:
`(ε₀, ..., ε_{t-1}, -ε_{t-1}, ..., -ε₀)`. -/
def fullSigns {t : ℕ} (x : SignedTuple t) : Fin (2 * t) → Bool :=
  fun i ↦ if h : i.val < t then x ⟨i.val, h⟩ else !(x ⟨2 * t - 1 - i.val, by omega⟩)
/-- Explicit definition of `fullSigns`. -/
theorem fullSigns_def {t : ℕ} (x : SignedTuple t) :
    fullSigns x = fun i ↦
      if h : i.val < t then x ⟨i.val, h⟩ else !(x ⟨2 * t - 1 - i.val, by omega⟩) := by rfl
/-- On the first half `i < t`, `fullSigns x i` agrees with `x`. -/
@[simp] theorem fullSigns_left {t : ℕ} (x : SignedTuple t) (i : Fin (2 * t)) (hi : i.val < t) :
    fullSigns x i = x ⟨i.val, hi⟩ := by rw [fullSigns_def]; dsimp only; split_ifs; rfl
/-- On the second half `t ≤ i`, `fullSigns x i` is the negated reflection of `x`. -/
@[simp] theorem fullSigns_right {t : ℕ} (x : SignedTuple t) (i : Fin (2 * t)) (hi : t ≤ i.val) :
    fullSigns x i = !(x ⟨2 * t - 1 - i.val, by have := i.isLt; omega⟩) := by
  rw [fullSigns_def]; dsimp only; split_ifs with h
  · omega
  · rfl
/-- Reflection across the midpoint negates `fullSigns x`. -/
theorem fullSigns_reflect {t : ℕ} (x : SignedTuple t) (i : Fin (2 * t)) :
    fullSigns x ⟨2 * t - 1 - i.val, by omega⟩ = !(fullSigns x i) := by
  by_cases hi : i.val < t
  · rw [fullSigns_left x i hi,
      fullSigns_right x ⟨2 * t - 1 - i.val, by omega⟩ (by dsimp; omega)]
    congr 2; ext; dsimp; omega
  · rw [fullSigns_right x i (by omega),
      fullSigns_left x ⟨2 * t - 1 - i.val, by omega⟩ (by dsimp; omega), Bool.not_not]
/-- The anti-palindromic extension `fullSigns` is injective. -/
theorem fullSigns_injective {t : ℕ} : Function.Injective (fullSigns (t := t)) := by
  intro x y h; ext i
  have hi := congrFun h ⟨i.val, by omega⟩
  rwa [fullSigns_left x _ i.isLt, fullSigns_left y _ i.isLt] at hi

private def letterA : Σ i : Bool, ModularFactor i := ⟨false, Multiplicative.ofAdd 1⟩
private def letterB (b : Bool) : Σ i : Bool, ModularFactor i :=
  ⟨true, if b then Multiplicative.ofAdd 1 else Multiplicative.ofAdd 2⟩
private lemma letterB_injective : Function.Injective letterB := by
  intro b₁ b₂ h; cases b₁ <;> cases b₂
  · rfl
  · exact absurd (eq_of_heq (Sigma.mk.inj_iff.mp h).2) (by decide)
  · exact absurd (eq_of_heq (Sigma.mk.inj_iff.mp h).2) (by decide)
  · rfl
private noncomputable def evalLet (u : Σ i : Bool, ModularFactor i) : PSL(2, ℤ) :=
  psl2zCoprodIEquiv (of u.2)
private noncomputable def evalLst (l : List (Σ i : Bool, ModularFactor i)) : PSL(2, ℤ) :=
  (l.map evalLet).prod
private lemma evalLet_letterA : evalLet letterA = genA := by
  change psl2zCoprodIEquiv (of (M := ModularFactor) (i := false) (Multiplicative.ofAdd 1)) = genA
  rw [psl2zCoprodIEquiv_of_false]; change genA ^ 1 = genA; rw [pow_one]
private lemma evalLet_letterB (b : Bool) : evalLet (letterB b) = genBSign b := by
  cases b
  · change psl2zCoprodIEquiv (of (M := ModularFactor) (i := true) (Multiplicative.ofAdd 2)) = _
    rw [psl2zCoprodIEquiv_of_true, genBSign_false]; change genB ^ 2 = genB⁻¹; exact genB_inv.symm
  · change psl2zCoprodIEquiv (of (M := ModularFactor) (i := true) (Multiplicative.ofAdd 1)) = _
    rw [psl2zCoprodIEquiv_of_true, genBSign_true]; change genB ^ 1 = genB; rw [pow_one]
private lemma evalLst_word_toList (w : Word ModularFactor) :
    evalLst w.toList = psl2zCoprodIEquiv w.prod := by
  rw [evalLst, Word.prod, map_list_prod, List.map_map]; rfl
private lemma evalLst_coprodWord (g : PSL(2, ℤ)) : evalLst (coprodWord g).toList = g := by
  rw [evalLst_word_toList, psl2zCoprodIEquiv_prod_coprodWord]
private def pairList (bs : List Bool) : List (Σ i : Bool, ModularFactor i) :=
  bs.flatMap (fun b ↦ [letterA, letterB b])
private lemma pairList_length (bs : List Bool) : (pairList bs).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    change (letterA :: letterB b :: pairList tl).length = 2 * (tl.length + 1)
    simp only [List.length_cons, ih]; omega
private lemma pairList_ne_one (bs : List Bool) : ∀ u ∈ pairList bs, u.2 ≠ 1 := by
  intro u hu; rcases List.mem_flatMap.mp hu with ⟨b, _, hb⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl; · decide
  · cases b <;> decide
private lemma pairList_isChain (bs : List Bool) : (pairList bs).IsChain (fun u v ↦ u.1 ≠ v.1) := by
  induction bs with
  | nil => exact List.isChain_nil
  | cons b tl ih =>
    cases tl with
    | nil => change [letterA, letterB b].IsChain _; simp [letterA, letterB]
    | cons c tl' =>
      change (letterA :: letterB b :: letterA :: letterB c :: pairList tl').IsChain _
      exact List.isChain_cons_cons.mpr ⟨by simp [letterA, letterB],
        List.isChain_cons_cons.mpr ⟨by simp [letterA, letterB], ih⟩⟩
private lemma pairList_getElem_even (bs : List Bool) (i : ℕ) (hi : i < bs.length) :
    (pairList bs)[2 * i]'(by rw [pairList_length]; omega) = letterA := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b tl ih => cases i with | zero => rfl | succ k => exact ih k (by simpa using hi)
private lemma pairList_getElem_odd (bs : List Bool) (i : ℕ) (hi : i < bs.length) :
    (pairList bs)[2 * i + 1]'(by rw [pairList_length]; omega) = letterB bs[i] := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b tl ih => cases i with | zero => rfl | succ k => exact ih k (by simpa using hi)
private lemma evalLst_pairList (bs : List Bool) :
    evalLst (pairList bs) = (bs.map (fun b ↦ genA * genBSign b)).prod := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    change evalLst (letterA :: letterB b :: pairList tl) = _
    simp only [evalLst, List.map_cons, List.prod_cons, evalLet_letterA, evalLet_letterB]
    rw [← mul_assoc]; exact congrArg (genA * genBSign b * ·) ih

/-- The alternating reduced-word letter list of length `4 * t` representing the reciprocal normal
form `a b^{ε₁} ⋯ a b^{ε_t} a b^{-ε_t} ⋯ a b^{-ε₁}`. -/
def normalFormList {t : ℕ} (x : SignedTuple t) : List (Σ i : Bool, ModularFactor i) :=
  (List.finRange (2 * t)).flatMap (fun i ↦
    [⟨false, Multiplicative.ofAdd 1⟩,
     ⟨true, if fullSigns x i then Multiplicative.ofAdd 1 else Multiplicative.ofAdd 2⟩])
/-- Explicit definition of `normalFormList`. -/
theorem normalFormList_def {t : ℕ} (x : SignedTuple t) :
    normalFormList x = (List.finRange (2 * t)).flatMap (fun i ↦
      [⟨false, Multiplicative.ofAdd 1⟩,
       ⟨true, if fullSigns x i then Multiplicative.ofAdd 1 else Multiplicative.ofAdd 2⟩]) := by
  rfl
private lemma normalFormList_eq_pairList {t : ℕ} (x : SignedTuple t) :
    normalFormList x = pairList (List.ofFn (fullSigns x)) := by
  rw [normalFormList_def, pairList, List.ofFn_eq_map, List.flatMap_map]; rfl
/-- `normalFormList x` has length `4 * t`. -/
@[simp] theorem normalFormList_length {t : ℕ} (x : SignedTuple t) :
    (normalFormList x).length = 4 * t := by
  rw [normalFormList_eq_pairList, pairList_length, List.length_ofFn]; omega
/-- Every letter in `normalFormList x` is nontrivial in its free-product factor. -/
theorem normalFormList_ne_one {t : ℕ} (x : SignedTuple t) : ∀ u ∈ normalFormList x, u.2 ≠ 1 := by
  rw [normalFormList_eq_pairList]; exact pairList_ne_one _
/-- Consecutive letters in `normalFormList x` lie in distinct free-product factors. -/
theorem normalFormList_isChain {t : ℕ} (x : SignedTuple t) :
    (normalFormList x).IsChain (fun u v ↦ u.1 ≠ v.1) := by
  rw [normalFormList_eq_pairList]; exact pairList_isChain _
private lemma normalFormList_getElem_even {t : ℕ} (x : SignedTuple t) (q : ℕ) (hq : q < 2 * t) :
    (normalFormList x)[2 * q]'(by rw [normalFormList_length]; omega) = letterA := by
  simp only [normalFormList_eq_pairList]
  exact pairList_getElem_even (List.ofFn (fullSigns x)) q (by simp [hq])
private lemma normalFormList_getElem_odd {t : ℕ} (x : SignedTuple t) (q : ℕ) (hq : q < 2 * t) :
    (normalFormList x)[2 * q + 1]'(by rw [normalFormList_length]; omega) =
      letterB (fullSigns x ⟨q, hq⟩) := by
  simp only [normalFormList_eq_pairList]
  rw [pairList_getElem_odd _ q (by simp [hq]), List.getElem_ofFn]
/-- The map `x ↦ normalFormList x` is injective on `SignedTuple t`. -/
theorem normalFormList_injective {t : ℕ} : Function.Injective (normalFormList (t := t)) := by
  intro x y h; apply fullSigns_injective; ext i
  have h1 : (normalFormList x)[2 * i.val + 1]'(by rw [normalFormList_length]; omega) =
      (normalFormList y)[2 * i.val + 1]'(by rw [normalFormList_length]; omega) := by simp [h]
  rw [normalFormList_getElem_odd x i.val i.isLt, normalFormList_getElem_odd y i.val i.isLt] at h1
  exact letterB_injective h1

/-- The half-word `b^{ε₀} a b^{ε₁} ⋯ a b^{ε_{t-1}}` associated to `x : SignedTuple t`, defined
as `1` when `t = 0`. -/
def halfWord {t : ℕ} (x : SignedTuple t) : PSL(2, ℤ) :=
  if ht : 1 ≤ t then
    genBSign (x ⟨0, ht⟩) *
      ((List.finRange (t - 1)).map (fun i ↦ genA * genBSign (x ⟨i.val + 1, by omega⟩))).prod
  else 1
/-- Explicit definition of `halfWord`. -/
theorem halfWord_def {t : ℕ} (x : SignedTuple t) :
    halfWord x = if ht : 1 ≤ t then genBSign (x ⟨0, ht⟩) *
      ((List.finRange (t - 1)).map (fun i ↦ genA * genBSign (x ⟨i.val + 1, by omega⟩))).prod
    else 1 := by rfl
private lemma coprodWord_halfWord_toList {t : ℕ} (ht : 1 ≤ t) (x : SignedTuple t) :
    (coprodWord (halfWord x)).toList = letterB (x ⟨0, ht⟩) ::
      pairList (List.ofFn (fun i : Fin (t - 1) ↦ x ⟨i.val + 1, by omega⟩)) := by
  set tl := List.ofFn (fun i : Fin (t - 1) ↦ x ⟨i.val + 1, by omega⟩)
  have hne : ∀ u ∈ letterB (x ⟨0, ht⟩) :: pairList tl, u.2 ≠ 1 := fun u hu ↦ by
    rcases List.mem_cons.mp hu with rfl | hu; · cases x ⟨0, ht⟩ <;> decide
    · exact pairList_ne_one tl u hu
  have hch : (letterB (x ⟨0, ht⟩) :: pairList tl).IsChain (fun u v ↦ u.1 ≠ v.1) := by
    cases htl : tl with
    | nil => exact List.isChain_singleton _
    | cons c rest =>
      change (letterB (x ⟨0, ht⟩) :: letterA :: letterB c :: pairList rest).IsChain _
      exact List.isChain_cons_cons.mpr ⟨by simp [letterA, letterB], pairList_isChain (c :: rest)⟩
  have heval : psl2zCoprodIEquiv (wordOfList _ hne hch).prod = halfWord x := by
    rw [← evalLst_word_toList, wordOfList_toList]
    simp only [evalLst, List.map_cons, List.prod_cons, evalLet_letterB]
    change genBSign (x ⟨0, ht⟩) * evalLst (pairList tl) = halfWord x
    rw [evalLst_pairList, halfWord_def]; split_ifs
    simp [tl, List.ofFn_eq_map, List.map_map, Function.comp_def]
  have h := congrArg Word.toList (coprodWord_eq_wordOfList hne hch heval)
  rwa [wordOfList_toList] at h
/-- For `1 ≤ t`, `halfWord x` is nontrivial. -/
theorem halfWord_ne_one {t : ℕ} (ht : 1 ≤ t) (x : SignedTuple t) : halfWord x ≠ 1 := fun h ↦ by
  have h1 := congrArg (fun g ↦ (coprodWord g).toList) h
  rw [coprodWord_halfWord_toList ht x, coprodWord_one] at h1; exact List.cons_ne_nil _ _ h1
/-- For `1 ≤ t`, `halfWord x` is distinct from `genA`. -/
theorem halfWord_ne_genA {t : ℕ} (ht : 1 ≤ t) (x : SignedTuple t) : halfWord x ≠ genA := fun h ↦ by
  have h1 := congrArg (fun g ↦ (coprodWord g).toList) h
  rw [coprodWord_halfWord_toList ht x, coprodWord_genA] at h1
  have h2 := congrArg (fun l ↦ l.head?.map Sigma.fst) h1; simp [letterB] at h2

/-- The reciprocal normal form `a b^{ε₁} ⋯ a b^{ε_t} a b^{-ε_t} ⋯ a b^{-ε₁}` in `PSL(2, ℤ)`
associated to `x : SignedTuple t`. -/
noncomputable def normalForm {t : ℕ} (x : SignedTuple t) : PSL(2, ℤ) :=
  psl2zCoprodIEquiv
    (wordOfList (normalFormList x) (normalFormList_ne_one x) (normalFormList_isChain x)).prod
/-- Explicit definition of `normalForm`. -/
theorem normalForm_def {t : ℕ} (x : SignedTuple t) :
    normalForm x = psl2zCoprodIEquiv (wordOfList (normalFormList x) (normalFormList_ne_one x)
      (normalFormList_isChain x)).prod := by rfl
/-- Ordered product formula for `normalForm x` as the product of `genA * genBSign (fullSigns x i)`
over `i : Fin (2 * t)`. -/
theorem normalForm_eq_prod {t : ℕ} (x : SignedTuple t) :
    normalForm x =
      ((List.finRange (2 * t)).map (fun i ↦ genA * genBSign (fullSigns x i))).prod := by
  rw [normalForm_def, ← evalLst_word_toList, wordOfList_toList, normalFormList_eq_pairList,
    evalLst_pairList, List.ofFn_eq_map, List.map_map]; rfl
private lemma list_ofFn_fullSigns {t : ℕ} (x : SignedTuple t) :
    List.ofFn (fullSigns x) = List.ofFn x ++ ((List.ofFn x).map not).reverse := by
  apply List.ext_getElem; · simp; omega
  · intro i hi₁ _; rw [List.getElem_ofFn]; by_cases h : i < t
    · rw [fullSigns_left x ⟨i, by simp at hi₁; omega⟩ h,
        List.getElem_append_left (by simp [h]), List.getElem_ofFn]
    · rw [fullSigns_right x ⟨i, by simp at hi₁; omega⟩ (by dsimp; omega),
        List.getElem_append_right (by simp; omega), List.getElem_reverse, List.getElem_map,
        List.getElem_ofFn]; congr 2; ext; simp; omega
private lemma genA_mul_halfProd_inv (b : Bool) (bs : List Bool) :
    genA * (genBSign b * (bs.map (fun c ↦ genA * genBSign c)).prod)⁻¹ =
      (((b :: bs).map not).reverse.map (fun c ↦ genA * genBSign c)).prod := by
  induction bs generalizing b with
  | nil => simp
  | cons c tl ih =>
    have hmul : genBSign b * ((c :: tl).map (fun d ↦ genA * genBSign d)).prod =
        (genBSign b * genA) * (genBSign c * (tl.map (fun d ↦ genA * genBSign d)).prod) := by
      simp only [List.map_cons, List.prod_cons]; group
    rw [hmul, mul_inv_rev, ← mul_assoc, ih c, mul_inv_rev, genA_inv, ← genBSign_not b]
    simp only [List.map_cons, List.reverse_cons, List.map_append, List.prod_append, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, mul_assoc]
/-- Every reciprocal normal form (`1 ≤ t`) factors as `a * (h * a * h⁻¹)` where `h = halfWord x`. -/
theorem normalForm_eq_genA_mul_conj {t : ℕ} (ht : 1 ≤ t) (x : SignedTuple t) :
    normalForm x = genA * (halfWord x * genA * (halfWord x)⁻¹) := by
  set b0 := x ⟨0, ht⟩; set tl := List.ofFn (fun i : Fin (t - 1) ↦ x ⟨i.val + 1, by omega⟩)
  have hof : List.ofFn x = b0 :: tl :=
    List.ext_getElem (by simp [tl]; omega) fun i _ _ ↦ by cases i <;> simp [b0, tl]
  have hh : halfWord x = genBSign b0 * (tl.map (fun c ↦ genA * genBSign c)).prod := by
    rw [halfWord_def]; split_ifs
    simp [b0, tl, List.ofFn_eq_map, List.map_map, Function.comp_def]
  have hleft : genA * halfWord x = ((List.ofFn x).map (fun c ↦ genA * genBSign c)).prod := by
    rw [hh, hof, List.map_cons, List.prod_cons, mul_assoc]
  have hright : genA * (halfWord x)⁻¹ =
      (((List.ofFn x).map not).reverse.map (fun c ↦ genA * genBSign c)).prod := by
    rw [hh, hof]; exact genA_mul_halfProd_inv b0 tl
  have hprod : genA * (halfWord x * genA * (halfWord x)⁻¹) =
      (genA * halfWord x) * (genA * (halfWord x)⁻¹) := by group
  rw [hprod, hleft, hright, ← List.prod_append, ← List.map_append, ← list_ofFn_fullSigns,
    normalForm_eq_prod, List.ofFn_eq_map, List.map_map]; rfl
/-- The reduced word of `normalForm x` has underlying list `normalFormList x`. -/
@[simp] theorem coprodWord_normalForm {t : ℕ} (x : SignedTuple t) :
    (coprodWord (normalForm x)).toList = normalFormList x := by
  rw [normalForm_def, coprodWord_psl2zCoprodIEquiv_prod, wordOfList_toList]
/-- For `1 ≤ t`, `normalForm x` is cyclically reduced. -/
theorem isCyclicallyReduced_normalForm {t : ℕ} (ht : 1 ≤ t) (x : SignedTuple t) :
    IsCyclicallyReduced (normalForm x) := by
  rw [isCyclicallyReduced_iff, coprodWord_normalForm]
  refine ⟨by rw [normalFormList_length]; omega, fun hne ↦ ?_⟩
  have h0 : ((normalFormList x).head hne).1 = false := by
    rw [List.head_eq_getElem_zero]
    simpa [letterA] using congrArg Sigma.fst (normalFormList_getElem_even x 0 (by omega))
  have hlast : ((normalFormList x).getLast hne).1 = true := by
    rw [List.getLast_eq_getElem]
    have hidx : (normalFormList x).length - 1 = 2 * (2 * t - 1) + 1 := by
      rw [normalFormList_length]; omega
    have h1 : (normalFormList x)[(normalFormList x).length - 1]'(by
        have := List.length_pos_iff.mpr hne; omega) =
        (normalFormList x)[2 * (2 * t - 1) + 1]'(by rw [normalFormList_length]; omega) := by
      congr 1
    rw [h1, normalFormList_getElem_odd x (2 * t - 1) (by omega)]; rfl
  rw [h0, hlast]; decide
/-- The word length of `normalForm x` with respect to `genSet` is `4 * t`. -/
@[simp] theorem wordLength_genSet_normalForm {t : ℕ} (x : SignedTuple t) :
    Group.wordLength genSet (normalForm x) = 4 * t := by
  rw [wordLength_genSet_eq_coprodWord_length, coprodWord_normalForm, normalFormList_length]
/-- For `1 ≤ t`, the conjugacy-class word length of `normalForm x` is `4 * t`. -/
@[simp] theorem conjWordLength_normalForm {t : ℕ} (ht : 1 ≤ t) (x : SignedTuple t) :
    conjWordLength (ConjClasses.mk (normalForm x)) = 4 * t := by
  rw [conjWordLength_of_isCyclicallyReduced (isCyclicallyReduced_normalForm ht x),
    wordLength_genSet_normalForm]
/-- The map `x ↦ normalForm x` is injective on `SignedTuple t`. -/
theorem normalForm_injective {t : ℕ} : Function.Injective (normalForm (t := t)) := fun x y h ↦
  normalFormList_injective (by rw [← coprodWord_normalForm x, ← coprodWord_normalForm y, h])
/-- Conjugate reciprocal normal forms have the same half-length parameter `t`. -/
theorem eq_of_isConj_normalForm_lengths {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    {x : SignedTuple t₁} {y : SignedTuple t₂} (h : IsConj (normalForm x) (normalForm y)) :
    t₁ = t₂ := by
  have hlen := conjWordLength_mk_eq_of_isConj h
  rw [conjWordLength_normalForm ht₁ x, conjWordLength_normalForm ht₂ y] at hlen; omega

/-! ### Section 2: Algebraic Reduction of `a * (γ * a * γ⁻¹)` to `normalForm x` -/

private lemma eq_letterA_of_fst_false {u : Σ i : Bool, ModularFactor i} (hf : u.1 = false)
    (hne : u.2 ≠ 1) : u = letterA := by
  rcases u with ⟨b, m⟩; dsimp at hf; subst hf
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective m; fin_cases a; · exact absurd rfl hne
  · rfl
private lemma exists_letterB_of_fst_true {u : Σ i : Bool, ModularFactor i} (ht : u.1 = true)
    (hne : u.2 ≠ 1) : ∃ b : Bool, u = letterB b := by
  rcases u with ⟨i, m⟩; dsimp at ht; subst ht
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective m; fin_cases a; · exact absurd rfl hne
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩
private lemma wordLength_inv_eq (g : PSL(2, ℤ)) :
    (coprodWord g⁻¹).toList.length = (coprodWord g).toList.length := by
  rw [← wordLength_genSet_eq_coprodWord_length, ← wordLength_genSet_eq_coprodWord_length]
  exact Group.wordLength_inv genSet g
private lemma exists_halfWordList_of_true_ends :
    ∀ n (l : List (Σ i : Bool, ModularFactor i)), l.length = n →
      (∀ u ∈ l, u.2 ≠ 1) → l.IsChain (fun u v ↦ u.1 ≠ v.1) →
      ∀ hne : l ≠ [], (l.head hne).1 = true → (l.getLast hne).1 = true →
      ∃ (b : Bool) (tl : List Bool), l = letterB b :: pairList tl := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hlen h1 h2 hne hhd hlst
    match l with
    | [] => exact absurd rfl hne
    | [u] =>
      obtain ⟨b, rfl⟩ := exists_letterB_of_fst_true (by simpa using hhd) (h1 u (by simp))
      exact ⟨b, [], rfl⟩
    | [u, v] =>
      have hu : u.1 = true := by simpa using hhd
      have hv : v.1 = true := by simpa using hlst
      exact absurd (hu.trans hv.symm) (List.isChain_cons_cons.mp h2).1
    | u :: v :: w :: rest =>
      obtain ⟨b, rfl⟩ := exists_letterB_of_fst_true (by simpa using hhd) (h1 u (by simp))
      have hv1 : v.1 = false := by
        have := (List.isChain_cons_cons.mp h2).1; cases h : v.1 <;> simp_all [letterB]
      obtain rfl : v = letterA := eq_letterA_of_fst_false hv1 (h1 v (by simp))
      have hch_vw := (List.isChain_cons_cons.mp h2).2
      have hw1 : w.1 = true := by
        have := (List.isChain_cons_cons.mp hch_vw).1; cases h : w.1 <;> simp_all [letterA]
      obtain ⟨c, tl, hwr⟩ := ih (w :: rest).length (by simp [← hlen]) (w :: rest) rfl
        (fun x hx ↦ h1 x (by simp [hx])) (List.isChain_cons_cons.mp hch_vw).2
        (List.cons_ne_nil _ _) (by simpa using hw1) (by simpa using hlst)
      exact ⟨b, c :: tl, by rw [hwr]; rfl⟩

/-- Every element of the form `a * (γ * a * γ⁻¹)` with `γ ≠ 1` and `γ ≠ a` is conjugate in
`PSL(2, ℤ)` to a reciprocal normal form `normalForm x` (`1 ≤ t`). -/
theorem exists_isConj_normalForm_of_involution_prod {γ : PSL(2, ℤ)} (h1 : γ ≠ 1)
    (hA : γ ≠ genA) :
    ∃ (t : ℕ) (_ : 1 ≤ t) (x : SignedTuple t),
      IsConj (genA * (γ * genA * γ⁻¹)) (normalForm x) := by
  suffices hmain : ∀ n (γ : PSL(2, ℤ)), (coprodWord γ).toList.length = n → γ ≠ 1 → γ ≠ genA →
      ∃ (t : ℕ) (_ : 1 ≤ t) (x : SignedTuple t),
        IsConj (genA * (γ * genA * γ⁻¹)) (normalForm x) from
    hmain (coprodWord γ).toList.length γ rfl h1 hA
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro γ hlen h1 hA
    have hne : (coprodWord γ).toList ≠ [] := fun hempty ↦ h1 (by
      rw [← evalLst_coprodWord γ, hempty]; rfl)
    by_cases hhd : ((coprodWord γ).toList.head hne).1 = false
    · rcases List.exists_cons_of_ne_nil hne with ⟨u, tl, hcons⟩
      obtain rfl : u = letterA := eq_letterA_of_fst_false (by simpa [hcons] using hhd)
        ((coprodWord γ).ne_one u (hcons ▸ List.mem_cons_self))
      set γ' : PSL(2, ℤ) := evalLst tl
      have hγ_eq : γ = genA * γ' := by
        rw [← evalLst_coprodWord γ, hcons]; simp [evalLst, evalLet_letterA, γ']
      have hγ'_word : (coprodWord γ').toList = tl := by
        have h := congrArg Word.toList <| coprodWord_eq_wordOfList
          (fun a ha ↦ (coprodWord γ).ne_one a (hcons ▸ List.mem_cons_of_mem _ ha))
          (List.isChain_cons.mp (hcons ▸ (coprodWord γ).chain_ne)).2
          (by rw [← evalLst_word_toList, wordOfList_toList])
        rwa [wordOfList_toList] at h
      have hγ'_len : (coprodWord γ'⁻¹).toList.length < n := by
        rw [wordLength_inv_eq, hγ'_word, ← hlen, hcons]; simp
      have hγ'_ne1 : γ' ≠ 1 := fun h ↦ hA (by rw [hγ_eq, h, mul_one])
      have hγ'_neA : γ' ≠ genA := fun h ↦ by
        have htlA : tl = [letterA] := by rw [← hγ'_word, h, coprodWord_genA]; rfl
        have hch := hcons ▸ (coprodWord γ).chain_ne
        rw [htlA] at hch; exact (List.isChain_cons_cons.mp hch).1 rfl
      have hinv_neA : γ'⁻¹ ≠ genA := fun h ↦ hγ'_neA (by
        have := congrArg Inv.inv h; rwa [inv_inv, genA_inv] at this)
      obtain ⟨t, ht, x, hconj⟩ := ih _ hγ'_len γ'⁻¹ rfl (inv_ne_one.mpr hγ'_ne1) hinv_neA
      refine ⟨t, ht, x, IsConj.trans (isConj_iff.mpr ⟨γ'⁻¹, ?_⟩) hconj⟩
      have hAA : genA * genA = 1 := by rw [← sq, genA_sq]
      rw [hγ_eq, mul_inv_rev, genA_inv, inv_inv]
      calc γ'⁻¹ * (genA * (genA * γ' * genA * (γ'⁻¹ * genA))) * γ'
          = γ'⁻¹ * ((genA * genA) * γ' * genA * γ'⁻¹ * genA) * γ' := by group
        _ = genA * (γ'⁻¹ * genA * γ') := by rw [hAA]; group
    · by_cases hlst : ((coprodWord γ).toList.getLast hne).1 = false
      · set p := (coprodWord γ).toList.dropLast; set u := (coprodWord γ).toList.getLast hne
        have hpu : p ++ [u] = (coprodWord γ).toList := List.dropLast_append_getLast hne
        have hu : u = letterA := eq_letterA_of_fst_false hlst
          ((coprodWord γ).ne_one u (hpu ▸ List.mem_append_right _ List.mem_cons_self))
        have hpu_ch : (p ++ [u]).IsChain (fun a b ↦ a.1 ≠ b.1) := hpu ▸ (coprodWord γ).chain_ne
        set γ' : PSL(2, ℤ) := evalLst p
        have hγ_eq : γ = γ' * genA := by
          rw [← evalLst_coprodWord γ, ← hpu, hu]; simp [evalLst, evalLet_letterA, γ']
        have hγ'_word : (coprodWord γ').toList = p := by
          have h := congrArg Word.toList <| coprodWord_eq_wordOfList
            (fun a ha ↦ (coprodWord γ).ne_one a (hpu ▸ List.mem_append_left _ ha))
            (List.isChain_append.mp hpu_ch).1 (by rw [← evalLst_word_toList, wordOfList_toList])
          rwa [wordOfList_toList] at h
        have hγ'_len : (coprodWord γ').toList.length < n := by
          rw [hγ'_word, ← hlen, ← hpu]; simp
        have hγ'_ne1 : γ' ≠ 1 := fun h ↦ hA (by rw [hγ_eq, h, one_mul])
        have hγ'_neA : γ' ≠ genA := fun h ↦ by
          have hpA : p = [letterA] := by rw [← hγ'_word, h, coprodWord_genA]; rfl
          rw [hpA, hu] at hpu_ch; exact (List.isChain_cons_cons.mp hpu_ch).1 rfl
        have heq_conj : genA * (γ * genA * γ⁻¹) = genA * (γ' * genA * γ'⁻¹) := by
          have hAA : genA * genA = 1 := by rw [← sq, genA_sq]
          rw [hγ_eq, mul_inv_rev, genA_inv]
          calc genA * (γ' * genA * genA * (genA * γ'⁻¹))
              = genA * (γ' * (genA * genA) * genA * γ'⁻¹) := by group
            _ = genA * (γ' * genA * γ'⁻¹) := by rw [hAA]; group
        rw [heq_conj]; exact ih _ hγ'_len γ' rfl hγ'_ne1 hγ'_neA
      · have hhd_t : ((coprodWord γ).toList.head hne).1 = true := by
          cases h : ((coprodWord γ).toList.head hne).1 <;> simp_all
        have hlst_t : ((coprodWord γ).toList.getLast hne).1 = true := by
          cases h : ((coprodWord γ).toList.getLast hne).1 <;> simp_all
        obtain ⟨b, tl, hlist⟩ := exists_halfWordList_of_true_ends _ (coprodWord γ).toList rfl
          (coprodWord γ).ne_one (coprodWord γ).chain_ne hne hhd_t hlst_t
        set bs := b :: tl; set x : SignedTuple bs.length := fun i ↦ bs[i.val]
        have hht : 1 ≤ bs.length := by simp [bs]
        have hγ_half : γ = halfWord x := by
          apply coprodWord_injective; apply Word.ext
          rw [hlist, coprodWord_halfWord_toList hht x]
          have htl : List.ofFn (fun i : Fin (bs.length - 1) ↦ x ⟨i.val + 1, by omega⟩) = tl :=
            List.ext_getElem (by simp [bs]) fun i _ _ ↦ by simp [x, bs]
          rw [htl]; rfl
        exact ⟨bs.length, hht, x, by rw [hγ_half, ← normalForm_eq_genA_mul_conj hht x]⟩

/-- An element `g : PSL(2, ℤ)` is conjugate to `a * (γ * a * γ⁻¹)` with `γ ≠ 1` and `γ ≠ a`
if and only if it is conjugate to `normalForm x` for some `t ≥ 1` and `x : SignedTuple t`. -/
theorem exists_conj_involution_prod_iff_exists_normalForm (g : PSL(2, ℤ)) :
    (∃ σ γ : PSL(2, ℤ), γ ≠ 1 ∧ γ ≠ genA ∧ g = σ * (genA * (γ * genA * γ⁻¹)) * σ⁻¹) ↔
      ∃ (t : ℕ) (_ : 1 ≤ t) (x : SignedTuple t), IsConj g (normalForm x) := by
  constructor
  · rintro ⟨σ, γ, h1, hA, rfl⟩
    obtain ⟨t, ht, x, hconj⟩ := exists_isConj_normalForm_of_involution_prod h1 hA
    exact ⟨t, ht, x, (isConj_iff.mpr ⟨σ, rfl⟩).symm.trans hconj⟩
  · rintro ⟨t, ht, x, hconj⟩
    obtain ⟨σ, hσ⟩ := isConj_iff.mp hconj.symm
    exact ⟨σ, halfWord x, halfWord_ne_one ht x, halfWord_ne_genA ht x, by
      rw [← normalForm_eq_genA_mul_conj ht x, hσ]⟩

/-! ### Section 3: Exact 2-to-1 Conjugacy Fiber Theorem -/

/-- Cyclic shift of a `Fin (2 * t) → Bool` sign sequence by `s` steps. -/
def shiftFullSigns {t : ℕ} (s : ℕ) (f : Fin (2 * t) → Bool) : Fin (2 * t) → Bool :=
  fun i ↦ f ⟨(i.val + s) % (2 * t), Nat.mod_lt _ (by have := i.isLt; omega)⟩
/-- Explicit definition of `shiftFullSigns`. -/
theorem shiftFullSigns_def {t : ℕ} (s : ℕ) (f : Fin (2 * t) → Bool) :
    shiftFullSigns s f =
      fun i ↦ f ⟨(i.val + s) % (2 * t), Nat.mod_lt _ (by have := i.isLt; omega)⟩ := by rfl
/-- Evaluation of `shiftFullSigns`. -/
@[simp] theorem shiftFullSigns_apply {t : ℕ} (s : ℕ) (f : Fin (2 * t) → Bool) (i : Fin (2 * t)) :
    shiftFullSigns s f i = f ⟨(i.val + s) % (2 * t), Nat.mod_lt _ (by have := i.isLt; omega)⟩ := by
  rw [shiftFullSigns_def]

private lemma mod_four_mul_even (t a : ℕ) : (2 * a) % (4 * t) = 2 * (a % (2 * t)) := by
  rw [show 4 * t = 2 * (2 * t) by ring, Nat.mul_mod_mul_left]
private lemma mod_four_mul_odd (t a : ℕ) (ht : 1 ≤ t) :
    (2 * a + 1) % (4 * t) = 2 * (a % (2 * t)) + 1 := by
  have hdiv := Nat.div_add_mod a (2 * t); have hlt := Nat.mod_lt a (show 0 < 2 * t by omega)
  have h4 : 4 * t * (a / (2 * t)) = 2 * (2 * t * (a / (2 * t))) := by ring
  rw [show 2 * a + 1 = 4 * t * (a / (2 * t)) + (2 * (a % (2 * t)) + 1) by omega,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- Two reciprocal normal forms of the same half-length `t ≥ 1` are conjugate in `PSL(2, ℤ)` if
and only if `fullSigns y` is a cyclic shift of `fullSigns x`. -/
theorem isConj_normalForm_iff {t : ℕ} (ht : 1 ≤ t) (x y : SignedTuple t) :
    IsConj (normalForm x) (normalForm y) ↔
      ∃ s : ℕ, s < 2 * t ∧
        ∀ i : Fin (2 * t), fullSigns y i =
          fullSigns x ⟨(i.val + s) % (2 * t), Nat.mod_lt _ (by omega)⟩ := by
  rw [isConj_iff_isRotated_of_isCyclicallyReduced
    (isCyclicallyReduced_normalForm ht x) (isCyclicallyReduced_normalForm ht y),
    coprodWord_normalForm, coprodWord_normalForm]
  constructor
  · rintro ⟨k, hk⟩
    have hrot : (normalFormList x).rotate (k % (4 * t)) = normalFormList y := by
      rw [← hk, ← normalFormList_length x, List.rotate_mod]
    set r := k % (4 * t); have hr : r < 4 * t := Nat.mod_lt k (by omega)
    have hr_even : r % 2 = 0 := by
      have h0 : ((normalFormList x).rotate r)[0]'(by simp; omega) =
          (normalFormList y)[0]'(by rw [normalFormList_length]; omega) := by simp [hrot]
      rw [List.getElem_rotate, normalFormList_getElem_even y 0 (by omega)] at h0
      by_contra hodd
      have hmod : (0 + r) % (normalFormList x).length = 2 * (r / 2) + 1 := by
        rw [normalFormList_length, zero_add, Nat.mod_eq_of_lt hr]; omega
      have hx_get : (normalFormList x)[(0 + r) % (normalFormList x).length]'(by
          rw [normalFormList_length]; exact Nat.mod_lt _ (by omega)) =
          letterB (fullSigns x ⟨r / 2, by omega⟩) := by
        convert normalFormList_getElem_odd x (r / 2) (by omega) using 1; congr 1
      rw [hx_get] at h0; exact Bool.noConfusion (congrArg Sigma.fst h0)
    refine ⟨r / 2, by omega, fun i ↦ ?_⟩
    have hi : ((normalFormList x).rotate r)[2 * i.val + 1]'(by simp; omega) =
        (normalFormList y)[2 * i.val + 1]'(by rw [normalFormList_length]; omega) := by simp [hrot]
    rw [List.getElem_rotate, normalFormList_getElem_odd y i.val i.isLt] at hi
    have hmod : (2 * i.val + 1 + r) % (normalFormList x).length =
        2 * ((i.val + r / 2) % (2 * t)) + 1 := by
      rw [normalFormList_length, show 2 * i.val + 1 + r = 2 * (i.val + r / 2) + 1 by omega]
      exact mod_four_mul_odd t (i.val + r / 2) ht
    have hx_get : (normalFormList x)[(2 * i.val + 1 + r) % (normalFormList x).length]'(by
        rw [normalFormList_length]; exact Nat.mod_lt _ (by omega)) =
        letterB (fullSigns x ⟨(i.val + r / 2) % (2 * t), Nat.mod_lt _ (by omega)⟩) := by
      convert normalFormList_getElem_odd x ((i.val + r / 2) % (2 * t))
        (Nat.mod_lt _ (by omega)) using 1; congr 1
    rw [hx_get] at hi; exact (letterB_injective hi).symm
  · rintro ⟨s, _, hshift⟩
    refine ⟨2 * s, List.ext_getElem (by simp) fun k _ hk₂ ↦ ?_⟩
    rw [List.getElem_rotate]; have hk : k < 4 * t := by simpa using hk₂
    rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
    · have hmod : (2 * q + 2 * s) % (normalFormList x).length = 2 * ((q + s) % (2 * t)) := by
        rw [normalFormList_length, show 2 * q + 2 * s = 2 * (q + s) by omega]
        exact mod_four_mul_even t (q + s)
      have hl : (normalFormList x)[(2 * q + 2 * s) % (normalFormList x).length]'(by
          rw [normalFormList_length]; exact Nat.mod_lt _ (by omega)) = letterA := by
        convert normalFormList_getElem_even x ((q + s) % (2 * t)) (Nat.mod_lt _ (by omega))
          using 1; congr 1
      rw [hl, normalFormList_getElem_even y q (by omega)]
    · have hmod : (2 * q + 1 + 2 * s) % (normalFormList x).length =
          2 * ((q + s) % (2 * t)) + 1 := by
        rw [normalFormList_length, show 2 * q + 1 + 2 * s = 2 * (q + s) + 1 by omega]
        exact mod_four_mul_odd t (q + s) ht
      have hl : (normalFormList x)[(2 * q + 1 + 2 * s) % (normalFormList x).length]'(by
          rw [normalFormList_length]; exact Nat.mod_lt _ (by omega)) =
          letterB (fullSigns x ⟨(q + s) % (2 * t), Nat.mod_lt _ (by omega)⟩) := by
        convert normalFormList_getElem_odd x ((q + s) % (2 * t)) (Nat.mod_lt _ (by omega))
          using 1; congr 1
      rw [hl, normalFormList_getElem_odd y q (by omega), hshift ⟨q, by omega⟩]

/-- For `1 ≤ t`, every conjugacy class of a reciprocal normal form contains exactly `2`
distinct normal forms (`ξ : 𝒩_{4t} → N_{4t}` is everywhere 2-to-1). -/
theorem card_normalForm_conj_fiber {t : ℕ} (ht : 1 ≤ t) (x : SignedTuple t)
    [DecidablePred fun y : SignedTuple t ↦ IsConj (normalForm y) (normalForm x)] :
    (Finset.univ.filter (fun y : SignedTuple t ↦ IsConj (normalForm y) (normalForm x))).card =
      2 := by
  classical
  set f : ℕ → Bool := fun k ↦ fullSigns x ⟨k % (2 * t), Nat.mod_lt _ (by omega)⟩
  have hf_per : ∀ k, f (k + 2 * t) = f k := fun k ↦ by simp [f]
  have hf_anti : ∀ k j : ℕ, (k + j + 1) % (2 * t) = 0 → f k = !(f j) := fun k j hkj ↦ by
    have ha : k % (2 * t) < 2 * t := Nat.mod_lt _ (by omega)
    have hb : j % (2 * t) < 2 * t := Nat.mod_lt _ (by omega)
    have hab_mod : (k % (2 * t) + j % (2 * t) + 1) % (2 * t) = 0 := by
      rw [show (k % (2 * t) + j % (2 * t) + 1) % (2 * t) = (k + j + 1) % (2 * t) by
        simp [Nat.add_mod], hkj]
    have hab : k % (2 * t) + j % (2 * t) + 1 = 2 * t := by
      obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hab_mod
      rcases c with _ | _ | c
      · simp at hc
      · simpa using hc
      · exfalso; have hmul : 2 * t * (c + 1 + 1) = 4 * t + 2 * t * c := by ring
        omega
    have href := fullSigns_reflect x ⟨j % (2 * t), hb⟩
    have haeq : (⟨2 * t - 1 - j % (2 * t), by omega⟩ : Fin (2 * t)) = ⟨k % (2 * t), ha⟩ := by
      ext; dsimp; omega
    rw [haeq] at href; exact href
  let IsPer : ℕ → Prop := fun q ↦ ∀ k, f (k + q) = f k
  have hex : ∃ q, 1 ≤ q ∧ IsPer q := ⟨2 * t, by omega, hf_per⟩
  set p := Nat.find hex
  have hp_pos : 1 ≤ p := (Nat.find_spec hex).1; have hp_per : IsPer p := (Nat.find_spec hex).2
  have hp_min : ∀ q, 1 ≤ q → IsPer q → p ≤ q := fun q h1 hq ↦ Nat.find_min' hex ⟨h1, hq⟩
  have hper_mul : ∀ c, IsPer (p * c) := fun c ↦ by
    induction c with
    | zero => intro k; simp
    | succ c ih => intro k; rw [Nat.mul_succ, ← Nat.add_assoc, hp_per, ih]
  have hper_iff : ∀ q, IsPer q ↔ p ∣ q := fun q ↦ ⟨fun hq ↦ by
    have hrem : IsPer (q % p) := fun k ↦ by
      have h1 := hper_mul (q / p) (k + q % p)
      have h2 : k + q % p + p * (q / p) = k + q := by have := Nat.div_add_mod q p; omega
      rw [h2, hq] at h1; exact h1.symm
    refine Nat.dvd_of_mod_eq_zero (by_contra fun hne ↦ ?_)
    have hle := hp_min (q % p) (by omega) hrem; have hlt := Nat.mod_lt q (by omega : 0 < p); omega,
    fun ⟨c, hc⟩ ↦ hc ▸ hper_mul c⟩
  have hp_dvd_2t : p ∣ 2 * t := (hper_iff (2 * t)).mp hf_per
  have hp_le_2t : p ≤ 2 * t := Nat.le_of_dvd (by omega) hp_dvd_2t
  have hp_even : p % 2 = 0 := by
    by_contra hodd; set m := p / 2; set j := 2 * t - 1 - m
    have hanti : f m = !(f j) := hf_anti m j (by rw [show m + j + 1 = 2 * t by omega, Nat.mod_self])
    have hsame : f j = f m := by
      rw [show j = m + (2 * t - p) by omega]
      exact (hper_iff _).mpr (Nat.dvd_sub hp_dvd_2t (dvd_refl p)) m
    rw [hsame] at hanti; cases hm : f m <;> simp [hm] at hanti
  set m := p / 2
  have hp_eq : p = 2 * m := by omega
  have hm_pos : 1 ≤ m := by omega
  have hm_lt : m < 2 * t := by omega
  have hshift_anti_iff : ∀ s : ℕ,
      (∀ i : Fin (2 * t), f (2 * t - 1 - i.val + s) = !(f (i.val + s))) ↔ m ∣ s := fun s ↦ by
    set s' := 2 * t - s % (2 * t)
    have hss' : (s + s') % (2 * t) = 0 := by
      have hlt : s % (2 * t) < 2 * t := Nat.mod_lt _ (by omega)
      have hdiv := Nat.div_add_mod s (2 * t)
      have hmul : 2 * t * (s / (2 * t) + 1) = 2 * t * (s / (2 * t)) + 2 * t := by ring
      rw [show s + s' = (2 * t) * (s / (2 * t) + 1) by omega, Nat.mul_mod_right]
    have hper_ss' : IsPer (s + s') :=
      (hper_iff _).mpr (hp_dvd_2t.trans (Nat.dvd_of_mod_eq_zero hss'))
    have hstep : ∀ i : Fin (2 * t), f (2 * t - 1 - i.val + s) = !(f (i.val + s')) := fun i ↦
      hf_anti _ _ (by
        rw [show 2 * t - 1 - i.val + s + (i.val + s') + 1 = (s + s') + 2 * t by omega,
          Nat.add_mod_right, hss'])
    refine ⟨fun h ↦ ?_, fun hms i ↦ ?_⟩
    · have hfg : ∀ k : ℕ, f (k + s') = f (k + s) := fun k ↦ by
        have hi := h ⟨k % (2 * t), Nat.mod_lt _ (by omega)⟩
        rw [hstep ⟨k % (2 * t), Nat.mod_lt _ (by omega)⟩] at hi
        have hEq := Bool.not_inj hi
        have h1 : f (k % (2 * t) + s') = f (k + s') := by simp [f, Nat.add_mod]
        have h2 : f (k % (2 * t) + s) = f (k + s) := by simp [f, Nat.add_mod]
        rwa [h1, h2] at hEq
      have h2s : IsPer (2 * s) := fun k ↦ calc
        f (k + 2 * s) = f ((k + s) + s) := by congr 1; omega
        _ = f ((k + s) + s') := (hfg (k + s)).symm
        _ = f (k + (s + s')) := by congr 1; omega
        _ = f k := hper_ss' k
      have hp2s : p ∣ 2 * s := (hper_iff (2 * s)).mp h2s
      rw [hp_eq] at hp2s; exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp hp2s
    · have h2s : IsPer (2 * s) := (hper_iff _).mpr (hp_eq ▸ Nat.mul_dvd_mul_left 2 hms)
      rw [hstep i]; congr 1
      calc f (i.val + s') = f ((i.val + s') + 2 * s) := (h2s (i.val + s')).symm
        _ = f ((i.val + s) + (s + s')) := by congr 1; omega
        _ = f (i.val + s) := hper_ss' (i.val + s)
  set y1 : SignedTuple t := fun j ↦ fullSigns x ⟨(j.val + m) % (2 * t), Nat.mod_lt _ (by omega)⟩
  have hy1_full : ∀ i : Fin (2 * t), fullSigns y1 i = f (i.val + m) := fun i ↦ by
    by_cases hi : i.val < t
    · rw [fullSigns_left y1 i hi]
    · rw [fullSigns_right y1 i (by omega)]; dsimp only [y1]
      have hanti_m := (hshift_anti_iff m).mpr (dvd_refl m) i
      change (!(f (2 * t - 1 - i.val + m))) = f (i.val + m); rw [hanti_m, Bool.not_not]
  have hy1_ne : x ≠ y1 := fun h ↦ by
    have hm_per : IsPer m := fun k ↦ by
      have hk := hy1_full ⟨k % (2 * t), Nat.mod_lt _ (by omega)⟩; rw [← h] at hk
      have h1 : f (k % (2 * t) + m) = f (k + m) := by simp [f, Nat.add_mod]
      rw [h1] at hk; exact hk.symm
    have hle : p ≤ m := Nat.le_of_dvd (by omega) ((hper_iff m).mp hm_per); omega
  have hfib : Finset.univ.filter (fun y : SignedTuple t ↦ IsConj (normalForm y) (normalForm x)) =
      {x, y1} := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hconj ↦ ?_, fun h ↦ by
      rcases h with rfl | rfl; · exact IsConj.refl _
      · exact ((isConj_normalForm_iff ht x y1).mpr ⟨m, hm_lt, hy1_full⟩).symm⟩
    obtain ⟨s, _, hshift⟩ := (isConj_normalForm_iff ht x y).mp hconj.symm
    have hms : m ∣ s := (hshift_anti_iff s).mp fun i ↦ by
      have h1 : fullSigns y ⟨2 * t - 1 - i.val, by omega⟩ = f (2 * t - 1 - i.val + s) :=
        hshift ⟨2 * t - 1 - i.val, by omega⟩
      have h2 : fullSigns y i = f (i.val + s) := hshift i
      rw [← h1, fullSigns_reflect y i, h2]
    obtain ⟨q, rfl⟩ := hms
    rcases Nat.even_or_odd' q with ⟨c, rfl | rfl⟩
    · left; apply fullSigns_injective; ext i; rw [hshift i]
      have hfi : fullSigns x i = f i.val := by
        dsimp [f]; congr 1; ext; exact (Nat.mod_eq_of_lt i.isLt).symm
      rw [hfi]; change f (i.val + m * (2 * c)) = f i.val
      rw [show m * (2 * c) = p * c by rw [hp_eq]; ring]; exact hper_mul c i.val
    · right; apply fullSigns_injective; ext i; rw [hshift i, hy1_full i]
      change f (i.val + m * (2 * c + 1)) = f (i.val + m)
      rw [show i.val + m * (2 * c + 1) = (i.val + m) + p * c by rw [hp_eq]; ring]
      exact hper_mul c (i.val + m)
  rw [hfib, Finset.card_pair hy1_ne]

/-! ### Section 4: Cyclic Run Invariance Under Conjugacy -/

/-- Number of cyclic runs of length strictly greater than `D` in the anti-palindromic cyclic sign
word `fullSigns x`, counted by their starting positions `i : Fin (2 * t)`. -/
def cyclicExcursionCount (D : ℕ) {t : ℕ} (x : SignedTuple t) : ℕ :=
  (Finset.univ.filter fun i : Fin (2 * t) ↦
    fullSigns x ⟨(i.val + 2 * t - 1) % (2 * t), Nat.mod_lt _ (by have := i.isLt; omega)⟩ ≠
      fullSigns x i ∧
    ∀ j : Fin (D + 1),
      fullSigns x ⟨(i.val + j.val) % (2 * t), Nat.mod_lt _ (by have := i.isLt; omega)⟩ =
        fullSigns x i).card
/-- Explicit definition of `cyclicExcursionCount`. -/
theorem cyclicExcursionCount_def (D : ℕ) {t : ℕ} (x : SignedTuple t) :
    cyclicExcursionCount D x =
      (Finset.univ.filter fun i : Fin (2 * t) ↦
        fullSigns x ⟨(i.val + 2 * t - 1) % (2 * t), Nat.mod_lt _ (by have := i.isLt; omega)⟩ ≠
          fullSigns x i ∧
        ∀ j : Fin (D + 1),
          fullSigns x ⟨(i.val + j.val) % (2 * t), Nat.mod_lt _ (by have := i.isLt; omega)⟩ =
            fullSigns x i).card := by rfl

private abbrev IsCyclicLongStart {L : ℕ} (D : ℕ) (f : Fin L → Bool) (i : Fin L) : Prop :=
  f ⟨(i.val + L - 1) % L, Nat.mod_lt _ (by have := i.isLt; omega)⟩ ≠ f i ∧
    ∀ j : Fin (D + 1), f ⟨(i.val + j.val) % L, Nat.mod_lt _ (by have := i.isLt; omega)⟩ = f i
private lemma prev_shift_mod {L : ℕ} (hL : 0 < L) (a s : ℕ) :
    ((a + s) % L + L - 1) % L = ((a + L - 1) % L + s) % L := by
  have ha : (((a + s) % L + L - 1) % L + 1) % L = (a + s) % L := by
    rw [Nat.mod_add_mod, show (a + s) % L + L - 1 + 1 = (a + s) % L + L by omega,
      Nat.add_mod_right, Nat.mod_mod]
  have hb1 : ((a + L - 1) % L + 1) % L = a % L := by
    rw [Nat.mod_add_mod, show a + L - 1 + 1 = a + L by omega, Nat.add_mod_right]
  have hb : (((a + L - 1) % L + s) % L + 1) % L = (a + s) % L := by
    rw [Nat.mod_add_mod, show (a + L - 1) % L + s + 1 = ((a + L - 1) % L + 1) + s by omega,
      Nat.add_mod, hb1, ← Nat.add_mod]
  set u := ((a + s) % L + L - 1) % L; set v := ((a + L - 1) % L + s) % L
  have hu : u < L := Nat.mod_lt _ hL; have hv : v < L := Nat.mod_lt _ hL
  by_cases hu' : u + 1 < L <;> by_cases hv' : v + 1 < L
  · rw [Nat.mod_eq_of_lt hu'] at ha; rw [Nat.mod_eq_of_lt hv'] at hb; omega
  · rw [Nat.mod_eq_of_lt hu'] at ha; rw [show v + 1 = L by omega, Nat.mod_self] at hb; omega
  · rw [show u + 1 = L by omega, Nat.mod_self] at ha; rw [Nat.mod_eq_of_lt hv'] at hb; omega
  · omega
private lemma isCyclicLongStart_shift_iff {L : ℕ} (D s : ℕ) (f g : Fin L → Bool)
    (hshift : ∀ i : Fin L, g i = f ⟨(i.val + s) % L, Nat.mod_lt _ (by have := i.isLt; omega)⟩)
    (i : Fin L) :
    IsCyclicLongStart D g i ↔
      IsCyclicLongStart D f ⟨(i.val + s) % L, Nat.mod_lt _ (by have := i.isLt; omega)⟩ := by
  have hprev := prev_shift_mod (show 0 < L by have := i.isLt; omega) i.val s
  have hadd : ∀ j : Fin (D + 1), ((i.val + s) % L + j.val) % L = ((i.val + j.val) % L + s) % L :=
    fun j ↦ by rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
  simp only [IsCyclicLongStart, hshift]
  exact and_congr (by simp only [hprev]) (forall_congr' fun j ↦ by simp only [hadd j])

private def listLongRunCount (D : ℕ) (l : List Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin l.length ↦
    (∀ h : 0 < i.val, l[i.val - 1]'(by omega) ≠ l[i.val]) ∧
      ∃ hD : i.val + D < l.length,
        ∀ j : Fin (D + 1), l[i.val + j.val]'(by omega) = l[i.val]).card

private lemma listLongRunCount_replicate_append (D r : ℕ) (hr : 1 ≤ r) (b : Bool)
    (rest : List Bool) (hrest : ∀ h : rest ≠ [], rest.head h ≠ b) :
    listLongRunCount D (List.replicate r b ++ rest) =
      (if D < r then 1 else 0) + listLongRunCount D rest := by
  classical
  set l := List.replicate r b ++ rest; have hlen : l.length = r + rest.length := by simp [l]
  have hget_lt : ∀ (k : ℕ) (hk : k < r), l[k]'(by omega) = b := fun k hk ↦ by
    simp [l, List.getElem_append_left, hk]
  have hget_ge : ∀ (k : ℕ) (hk : k < rest.length), l[r + k]'(by omega) = rest[k] := fun k hk ↦ by
    simp [l, List.getElem_append_right (show (List.replicate r b).length ≤ r + k by simp)]
  set P : Fin l.length → Prop := fun i ↦
    (∀ h : 0 < i.val, l[i.val - 1]'(by omega) ≠ l[i.val]) ∧
      ∃ hD : i.val + D < l.length, ∀ j : Fin (D + 1), l[i.val + j.val]'(by omega) = l[i.val]
  set Q : Fin rest.length → Prop := fun k ↦
    (∀ h : 0 < k.val, rest[k.val - 1]'(by omega) ≠ rest[k.val]) ∧
      ∃ hD : k.val + D < rest.length,
        ∀ j : Fin (D + 1), rest[k.val + j.val]'(by omega) = rest[k.val]
  have h0_iff : P ⟨0, by omega⟩ ↔ D < r := ⟨fun ⟨_, hD, hall⟩ ↦ by_contra fun hge ↦ by
    cases hne : rest with
    | nil => dsimp at hD; simp [l, hne] at hD; omega
    | cons c cs =>
      have hne' : rest ≠ [] := by rw [hne]; exact List.cons_ne_nil _ _
      have hrb : l[r]'(by rw [hlen, hne]; simp) = rest.head hne' := by
        simpa [List.head_eq_getElem_zero] using hget_ge 0 (by rw [hne]; simp)
      have hrc' : l[r]'(by rw [hlen, hne]; simp) = l[0]'(by omega) := by
        simpa using hall ⟨r, by omega⟩
      rw [hrb, hget_lt 0 (by omega)] at hrc'; exact hrest hne' hrc',
    fun hDr ↦ ⟨fun h ↦ by dsimp at h; omega, by dsimp; omega, fun j ↦ by
      simpa using (hget_lt j.val (by omega)).trans (hget_lt 0 (by omega)).symm⟩⟩
  have hmid : ∀ i : Fin l.length, 0 < i.val → i.val < r → ¬ P i := fun i hpos hlt ⟨hprev, _⟩ ↦
    hprev hpos ((hget_lt _ (by omega)).trans (hget_lt _ hlt).symm)
  have hshift_iff : ∀ k : Fin rest.length, P ⟨r + k.val, by omega⟩ ↔ Q k := fun k ↦ ⟨
    fun ⟨hprev, hD, hall⟩ ↦ by
      dsimp at hD; refine ⟨fun hkpos ↦ ?_, by omega, fun j ↦ ?_⟩
      · have hg1 : l[r + k.val - 1]'(by omega) = rest[k.val - 1]'(by omega) := by
          simpa [show r + k.val - 1 = r + (k.val - 1) by omega] using hget_ge (k.val - 1) (by omega)
        simpa [hg1, hget_ge k.val k.isLt] using hprev (by dsimp; omega)
      · have hg1 : l[r + k.val + j.val]'(by omega) = rest[k.val + j.val]'(by omega) := by
          simpa [show r + k.val + j.val = r + (k.val + j.val) by omega] using
            hget_ge (k.val + j.val) (by omega)
        simpa [hg1, hget_ge k.val k.isLt] using hall j,
    fun ⟨hprev, hD, hall⟩ ↦ ⟨fun _ ↦ by
      by_cases hk0 : k.val = 0
      · have hne' : rest ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hg1 : l[r + k.val - 1]'(by omega) = b := by
          simpa [show r + k.val - 1 = r - 1 by omega] using hget_lt (r - 1) (by omega)
        have hg2 : l[r + k.val]'(by omega) = rest.head hne' := by
          rw [hget_ge k.val k.isLt, List.head_eq_getElem_zero]; congr 1
        simpa [hg1, hg2] using (hrest hne').symm
      · have hg1 : l[r + k.val - 1]'(by omega) = rest[k.val - 1]'(by omega) := by
          simpa [show r + k.val - 1 = r + (k.val - 1) by omega] using hget_ge (k.val - 1) (by omega)
        simpa [hg1, hget_ge k.val k.isLt] using hprev (by omega),
      by dsimp; omega, fun j ↦ by
        have hg1 : l[r + k.val + j.val]'(by omega) = rest[k.val + j.val]'(by omega) := by
          simpa [show r + k.val + j.val = r + (k.val + j.val) by omega] using
            hget_ge (k.val + j.val) (by omega)
        simpa [hg1, hget_ge k.val k.isLt] using hall j⟩⟩
  set S := Finset.univ.filter P
  have hsplit : S.card = (S.filter (fun i : Fin l.length ↦ i.val < r)).card +
      (S.filter (fun i : Fin l.length ↦ ¬ i.val < r)).card :=
    (Finset.card_filter_add_card_filter_not (s := S) (p := fun i : Fin l.length ↦ i.val < r)).symm
  have hS1 : (S.filter (fun i : Fin l.length ↦ i.val < r)).card = if D < r then 1 else 0 := by
    by_cases hDr : D < r
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hDr h]
      have hset : S.filter (fun i : Fin l.length ↦ i.val < r) = {⟨0, by omega⟩} := by
        ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun ⟨hPi, hlt⟩ ↦ by_contra fun hne0 ↦
          hmid i (Nat.pos_of_ne_zero fun h0 ↦ hne0 (Fin.ext h0)) hlt hPi,
          fun hi ↦ hi ▸ ⟨h0_iff.mpr hDr, by dsimp; omega⟩⟩
      rw [hset, Finset.card_singleton]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hDr, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro i hi; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_cases hi0 : i.val = 0
      · exact hDr (h0_iff.mp ((Fin.ext hi0 : i = ⟨0, by omega⟩) ▸ hi.1))
      · exact hmid i (by omega) hi.2 hi.1
  have hS2 : (S.filter (fun i : Fin l.length ↦ ¬ i.val < r)).card = listLongRunCount D rest := by
    refine Finset.card_bij (fun i hi ↦ ⟨i.val - r, by
        simp only [Finset.mem_filter] at hi; omega⟩) ?_ ?_ ?_
    · intro i hi; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have heq : (⟨r + (i.val - r), by omega⟩ : Fin l.length) = i := by ext; dsimp; omega
      exact (hshift_iff ⟨i.val - r, by omega⟩).mp (heq ▸ hi.1)
    · intro i₁ hi₁ i₂ hi₂ heq; simp only [Finset.mem_filter] at hi₁ hi₂
      have hv : i₁.val - r = i₂.val - r := congrArg Fin.val heq; ext; omega
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨⟨r + k.val, by omega⟩, ?_, by ext; dsimp; omega⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(hshift_iff k).mpr hk, by omega⟩
  have hcard : listLongRunCount D l = S.card := by rw [listLongRunCount]
  rw [hcard, hsplit, hS1, hS2]

private lemma listLongRunCount_buildSignedList (D : ℕ) (b : Bool) (c : List ℕ)
    (hc : ∀ r ∈ c, 0 < r) :
    listLongRunCount D (buildSignedList b c) = (c.filter (fun r ↦ decide (D < r))).length := by
  induction c generalizing b with
  | nil => change (Finset.univ.filter (p := fun _ : Fin 0 ↦ _)).card = 0; simp
  | cons r rs ih =>
    have hrs : ∀ x ∈ rs, 0 < x := fun x hx ↦ hc x (by simp [hx])
    have hrest : ∀ h : buildSignedList (!b) rs ≠ [], (buildSignedList (!b) rs).head h ≠ b := by
      cases rs with
      | nil => intro h; exact absurd rfl h
      | cons r' rs' =>
        intro _; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hrs r' (by simp)))
        simp [buildSignedList_cons, List.replicate_succ]
    rw [buildSignedList_cons, listLongRunCount_replicate_append D r (hc r (by simp)) b _ hrest,
      ih (!b) hrs]
    by_cases hDr : D < r <;> simp [hDr, Nat.add_comm]

private lemma listLongRunCount_map_not (D : ℕ) (l : List Bool) :
    listLongRunCount D (l.map not) = listLongRunCount D l := by
  classical
  refine Finset.card_bij (fun i _ ↦ ⟨i.val, by simpa using i.isLt⟩) ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hi with ⟨hprev, hD, hall⟩
    refine ⟨fun h ↦ ?_, by simpa using hD, fun j ↦ ?_⟩
    · have h1 := hprev h; simp only [List.getElem_map] at h1; exact fun heq ↦ h1 (by rw [heq])
    · have h1 := hall j; simp only [List.getElem_map] at h1; exact Bool.not_inj h1
  · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rcases hk with ⟨hprev, hD, hall⟩
    refine ⟨⟨k.val, by simp⟩, ?_, by ext; rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ ?_, by simpa using hD, fun j ↦ ?_⟩
    · simp only [List.getElem_map]; exact fun heq ↦ hprev h (Bool.not_inj heq)
    · simp only [List.getElem_map]; exact congrArg not (hall j)

private lemma listLongRunCount_ofFn (D : ℕ) {t : ℕ} (x : SignedTuple t) :
    listLongRunCount D (List.ofFn x) =
      ((runLengths x).blocks.filter (fun r ↦ decide (D < r))).length := by
  set c := runLengths x; set y := compToSignedTuple c
  have hry : runLengths y = c := runLengths_compToSignedTuple c
  have hof_y : List.ofFn y = buildSignedList true c.blocks := list_ofFn_compToSignedTuple c
  have hpos : ∀ r ∈ c.blocks, 0 < r := fun _ hr ↦ c.blocks_pos hr
  rcases runLengths_eq_iff.mp hry with hx | hx
  · rw [hx, hof_y]; exact listLongRunCount_buildSignedList D true c.blocks hpos
  · have hneg : List.ofFn (negTuple y) = (List.ofFn y).map not := by rw [List.map_ofFn]; rfl
    rw [hx, hneg, listLongRunCount_map_not, hof_y]
    exact listLongRunCount_buildSignedList D true c.blocks hpos

private lemma leftHalf_cyclicCount_eq {t : ℕ} (ht : 1 ≤ t) (D : ℕ) (x : SignedTuple t) :
    (Finset.univ.filter (fun i : Fin (2 * t) ↦
      IsCyclicLongStart D (fullSigns x) i ∧ i.val < t)).card =
      listLongRunCount D (List.ofFn x) := by
  have hbdry0 : fullSigns x ⟨2 * t - 1, by omega⟩ ≠ fullSigns x ⟨0, by omega⟩ := by
    have h := fullSigns_reflect x ⟨0, by omega⟩
    simp only [Nat.sub_zero] at h; rw [h]; cases fullSigns x ⟨0, by omega⟩ <;> decide
  have hbdryT : fullSigns x ⟨t - 1, by omega⟩ ≠ fullSigns x ⟨t, by omega⟩ := by
    have h := fullSigns_reflect x ⟨t - 1, by omega⟩
    have heq : (⟨2 * t - 1 - (t - 1), by omega⟩ : Fin (2 * t)) = ⟨t, by omega⟩ := by
      ext; dsimp; omega
    rw [heq] at h; intro h1; rw [h1] at h; cases fullSigns x ⟨t, by omega⟩ <;> simp at h
  refine Finset.card_bij (fun i hi ↦ ⟨i.val, by
      simp only [Finset.mem_filter] at hi; rw [List.length_ofFn]; exact hi.2.2⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsCyclicLongStart] at hi ⊢
    rcases hi with ⟨⟨hprev, hall⟩, hlt⟩
    have hD : i.val + D < t := by
      by_contra hge
      have h1 := hall ⟨t - 1 - i.val, by omega⟩; have h2 := hall ⟨t - i.val, by omega⟩
      have heq1 : (i.val + (t - 1 - i.val)) % (2 * t) = t - 1 := by
        rw [show i.val + (t - 1 - i.val) = t - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      have heq2 : (i.val + (t - i.val)) % (2 * t) = t := by
        rw [show i.val + (t - i.val) = t by omega, Nat.mod_eq_of_lt (by omega)]
      exact hbdryT ((by simpa [heq1] using h1 : fullSigns x ⟨t - 1, by omega⟩ = fullSigns x i).trans
        (by simpa [heq2] using h2 : fullSigns x ⟨t, by omega⟩ = fullSigns x i).symm)
    refine ⟨fun hpos ↦ ?_, by rw [List.length_ofFn]; exact hD, fun j ↦ ?_⟩
    · have hmod : (i.val + 2 * t - 1) % (2 * t) = i.val - 1 := by
        rw [show i.val + 2 * t - 1 = (i.val - 1) + 2 * t by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      simpa [fullSigns_left, hlt, show i.val - 1 < t by omega, hmod] using hprev
    · have hmod : (i.val + j.val) % (2 * t) = i.val + j.val := Nat.mod_eq_of_lt (by omega)
      simpa [fullSigns_left, hlt, show i.val + j.val < t by omega, hmod] using hall j
  · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.length_ofFn] at hk
    rcases hk with ⟨hprev, hD, hall⟩
    have hklt : k.val < t := by simpa using k.isLt
    refine ⟨⟨k.val, by omega⟩, ?_, by ext; rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsCyclicLongStart]
    refine ⟨⟨?_, fun j ↦ ?_⟩, hklt⟩
    · by_cases hk0 : k.val = 0
      · have hmod : (k.val + 2 * t - 1) % (2 * t) = 2 * t - 1 := by
          rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega)]
        have heq0 : (⟨k.val, by omega⟩ : Fin (2 * t)) = ⟨0, by omega⟩ := by ext; exact hk0
        simpa [hmod, heq0] using hbdry0
      · have hmod : (k.val + 2 * t - 1) % (2 * t) = k.val - 1 := by
          rw [show k.val + 2 * t - 1 = (k.val - 1) + 2 * t by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        simpa [fullSigns_left, hklt, show k.val - 1 < t by omega, hmod] using hprev (by omega)
    · have hmod : (k.val + j.val) % (2 * t) = k.val + j.val := Nat.mod_eq_of_lt (by omega)
      simpa [fullSigns_left, hklt, show k.val + j.val < t by omega, hmod] using hall j

/-- For `1 ≤ t`, `cyclicExcursionCount D x` equals twice the number of runs of `x` strictly
longer than `D`. -/
theorem cyclicExcursionCount_eq_two_mul {t : ℕ} (ht : 1 ≤ t) (D : ℕ) (x : SignedTuple t) :
    cyclicExcursionCount D x =
      2 * ((runLengths x).blocks.filter (fun r ↦ decide (D < r))).length := by
  classical
  set revNot : SignedTuple t := fun k ↦ !(x ⟨t - 1 - k.val, by omega⟩)
  have hshift_rev : ∀ i : Fin (2 * t),
      fullSigns revNot i = fullSigns x ⟨(i.val + t) % (2 * t), Nat.mod_lt _ (by omega)⟩ := by
    intro i; by_cases hi : i.val < t
    · have hmod : (i.val + t) % (2 * t) = i.val + t := Nat.mod_eq_of_lt (by omega)
      rw [fullSigns_left revNot i hi,
        fullSigns_right x ⟨(i.val + t) % (2 * t), Nat.mod_lt _ (by omega)⟩ (by dsimp; omega)]
      dsimp only [revNot]; congr 2; ext; dsimp; omega
    · have hmod : (i.val + t) % (2 * t) = i.val - t := by
        rw [show i.val + t = (i.val - t) + 2 * t by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [fullSigns_right revNot i (by omega),
        fullSigns_left x ⟨(i.val + t) % (2 * t), Nat.mod_lt _ (by omega)⟩ (by dsimp; omega)]
      dsimp only [revNot]; rw [Bool.not_not]; congr 1; ext; dsimp; omega
  set S := Finset.univ.filter (IsCyclicLongStart D (fullSigns x))
  have hcard : cyclicExcursionCount D x = S.card := by
    rw [cyclicExcursionCount_def]
  have hsplit : S.card = (S.filter (fun i : Fin (2 * t) ↦ i.val < t)).card +
      (S.filter (fun i : Fin (2 * t) ↦ ¬ i.val < t)).card :=
    (Finset.card_filter_add_card_filter_not (s := S) (p := fun i : Fin (2 * t) ↦ i.val < t)).symm
  have hS1 : (S.filter (fun i : Fin (2 * t) ↦ i.val < t)).card =
      listLongRunCount D (List.ofFn x) := by
    rw [← leftHalf_cyclicCount_eq ht D x]; congr 1; ext i; simp [S]
  have hS2 : (S.filter (fun i : Fin (2 * t) ↦ ¬ i.val < t)).card =
      listLongRunCount D (List.ofFn revNot) := by
    rw [← leftHalf_cyclicCount_eq ht D revNot]
    refine Finset.card_bij (fun i _ ↦ ⟨i.val - t, by omega⟩) ?_ ?_ ?_
    · intro i hi; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have heq : (⟨(i.val - t + t) % (2 * t), Nat.mod_lt _ (by omega)⟩ : Fin (2 * t)) = i := by
        ext; dsimp; rw [show i.val - t + t = i.val by omega, Nat.mod_eq_of_lt i.isLt]
      have hmem : IsCyclicLongStart D (fullSigns x)
          ⟨(i.val - t + t) % (2 * t), Nat.mod_lt _ (by omega)⟩ := heq.symm ▸ hi.1
      exact ⟨(isCyclicLongStart_shift_iff D t _ _ hshift_rev ⟨i.val - t, by omega⟩).mpr hmem,
        by omega⟩
    · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_filter] at hi₁ hi₂
      have hv : i₁.val - t = i₂.val - t := congrArg Fin.val h; ext; omega
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨⟨k.val + t, by omega⟩, ?_, by ext; dsimp; omega⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcyc := (isCyclicLongStart_shift_iff D t _ _ hshift_rev k).mp hk.1
      have heq : (⟨(k.val + t) % (2 * t), Nat.mod_lt _ (by omega)⟩ : Fin (2 * t)) =
          ⟨k.val + t, by omega⟩ := by ext; dsimp; exact Nat.mod_eq_of_lt (by omega)
      exact ⟨heq ▸ hcyc, by omega⟩
  have hrevNot_blocks : (runLengths revNot).blocks = (runLengths x).blocks.reverse := by
    have hof : List.ofFn revNot = ((List.ofFn x).map not).reverse :=
      List.ext_getElem (by simp) fun i _ _ ↦ by
        rw [List.getElem_ofFn, List.getElem_reverse, List.getElem_map, List.getElem_ofFn]
        simp [revNot]
    rw [runLengths_blocks, runLengths_blocks, hof, runLengthsList_reverse, runLengthsList_map_not]
  rw [hcard, hsplit, hS1, hS2, listLongRunCount_ofFn, listLongRunCount_ofFn, hrevNot_blocks,
    List.filter_reverse, List.length_reverse, two_mul]

/-- Conjugate reciprocal normal forms have the same cyclic excursion count for every depth `D`. -/
theorem cyclicExcursionCount_eq_of_isConj_normalForm {t : ℕ} (ht : 1 ≤ t) (D : ℕ)
    {x y : SignedTuple t} (h : IsConj (normalForm x) (normalForm y)) :
    cyclicExcursionCount D x = cyclicExcursionCount D y := by
  classical
  obtain ⟨s, _, hshift⟩ := (isConj_normalForm_iff ht x y).mp h
  rw [cyclicExcursionCount_def, cyclicExcursionCount_def]; symm
  refine Finset.card_bij (fun i _ ↦ ⟨(i.val + s) % (2 * t), Nat.mod_lt _ (by omega)⟩) ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (isCyclicLongStart_shift_iff D s (fullSigns x) (fullSigns y) hshift i).mp hi
  · intro i₁ _ i₂ _ heq
    have hv : (i₁.val + s) % (2 * t) = (i₂.val + s) % (2 * t) := congrArg Fin.val heq
    have hinv : ∀ a < 2 * t, (a + s + (2 * t - s % (2 * t))) % (2 * t) = a := fun a ha ↦ by
      have hdiv := Nat.div_add_mod s (2 * t); have hlt := Nat.mod_lt s (show 0 < 2 * t by omega)
      have hmul : 2 * t * (s / (2 * t) + 1) = 2 * t * (s / (2 * t)) + 2 * t := by ring
      rw [show a + s + (2 * t - s % (2 * t)) = a + 2 * t * (s / (2 * t) + 1) by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    ext; rw [← hinv i₁.val i₁.isLt, ← hinv i₂.val i₂.isLt, ← Nat.mod_add_mod (i₁.val + s), hv,
      Nat.mod_add_mod]
  · intro k hk
    set j : Fin (2 * t) := ⟨(k.val + (2 * t - s % (2 * t))) % (2 * t), Nat.mod_lt _ (by omega)⟩
    have hjk : (j.val + s) % (2 * t) = k.val := by
      dsimp [j]; rw [Nat.mod_add_mod]
      have hdiv := Nat.div_add_mod s (2 * t); have hlt := Nat.mod_lt s (show 0 < 2 * t by omega)
      have hmul : 2 * t * (s / (2 * t) + 1) = 2 * t * (s / (2 * t)) + 2 * t := by ring
      rw [show k.val + (2 * t - s % (2 * t)) + s = k.val + 2 * t * (s / (2 * t) + 1) by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]
    refine ⟨j, ?_, by ext; exact hjk⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact (isCyclicLongStart_shift_iff D s (fullSigns x) (fullSigns y) hshift j).mpr
      ((show (⟨(j.val + s) % (2 * t), Nat.mod_lt _ (by omega)⟩ : Fin (2 * t)) = k from
        Fin.ext hjk).symm ▸ hk)

/-- Conjugate reciprocal normal forms have the same number of runs strictly greater than `D`
in their associated signed tuples. -/
theorem excursionCount_eq_of_isConj_normalForm {t : ℕ} (ht : 1 ≤ t) (D : ℕ)
    {x y : SignedTuple t} (h : IsConj (normalForm x) (normalForm y)) :
    ((runLengths x).blocks.filter (fun r ↦ decide (D < r))).length =
      ((runLengths y).blocks.filter (fun r ↦ decide (D < r))).length := by
  have heq := cyclicExcursionCount_eq_of_isConj_normalForm ht D h
  rw [cyclicExcursionCount_eq_two_mul ht D x, cyclicExcursionCount_eq_two_mul ht D y] at heq; omega

/-- Membership of `runLengths x` in `IsExcursionComposition n D` is invariant under conjugacy
of reciprocal normal forms. -/
theorem isExcursionComposition_runLengths_iff_of_isConj {t : ℕ} (ht : 1 ≤ t) (n D : ℕ)
    {x y : SignedTuple t} (h : IsConj (normalForm x) (normalForm y)) :
    IsExcursionComposition n D (runLengths x) ↔ IsExcursionComposition n D (runLengths y) := by
  simp only [isExcursionComposition_iff, excursionCount_eq_of_isConj_normalForm ht D h]

end Papers.arxiv_2402_10437
