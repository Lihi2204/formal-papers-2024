module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Graves, "Pirashvili--Richter-type
   theorems for the reflexive and dihedral homology theories", arXiv:2401.12884,
   https://arxiv.org/abs/2401.12884, DOI: https://doi.org/10.5802/crmath.698. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12884.InvolutiveNonCommSets
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Algebra.Star.Module
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Involutive Algebras, Bimodules, and Bar Constructions (Section 4)

This module formalizes Section 4.1, Section 4.3, and Section 4.4 of Graves (`arXiv:2401.12884`):
* `InvolutiveAlgebra` and `InvolutiveBimodule` (Section 4.1), with the self-bimodule instance
  `InvolutiveBimodule A A`.
* The hyperoctahedral bar construction `hyperoctahedralBarIFas : IF(as) ⥤ Mod_k` and
  `hyperoctahedralBar : ΔH ⥤ Mod_k` (`H_A`, Definitions 4.6 and 4.7).
* The reflexive bar construction `reflexiveBar : IΓ(as) ⥤ Mod_k` (`R(A, M)`, Definition 4.8) and
  the restriction isomorphism `reflexiveBar_self_iso : R(A, A) ≅ H_A|_{IΓ(as)}` (Remark 4.9).
-/

public section

namespace Papers.arxiv_2401_12884

open CategoryTheory Opposite PaperLib
open scoped TensorProduct

/-! ### 1. Involutive Algebras and Involutive Bimodules (Section 4.1) -/

section InvolutiveAlgebraAndBimodule

/-- An **involutive `k`-algebra**: a unital associative `k`-algebra equipped with an
order-reversing involution `star` fixing scalars `algebraMap k A c`. -/
class InvolutiveAlgebra (k : Type*) (A : Type*)
    [CommRing k] [Ring A] [Algebra k A] [StarRing A] : Prop where
  /-- The involution fixes scalars `λ ∈ k`. -/
  star_algebraMap : ∀ c : k, star (algebraMap k A c) = algebraMap k A c

theorem InvolutiveAlgebra.star_smul (k : Type*) {A : Type*} [CommRing k] [Ring A] [Algebra k A]
    [StarRing A] [InvolutiveAlgebra k A] (c : k) (a : A) :
    star (c • a) = c • star a := by
  rw [Algebra.smul_def, star_mul, InvolutiveAlgebra.star_algebraMap, ← Algebra.commutes,
    ← Algebra.smul_def]

/-- An **involutive `A`-bimodule**: an `A`-bimodule `M` equipped with an additive
involution `star` satisfying `star (a₁ • (op a₂ • m)) = star a₂ • (op (star a₁) • star m)`. -/
class InvolutiveBimodule (A : Type*) (M : Type*)
    [Ring A] [StarRing A] [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [StarAddMonoid M] : Prop where
  /-- Anti-multiplicative compatibility with left and right actions of `A`. -/
  star_smul_bimodule : ∀ (a₁ a₂ : A) (m : M),
    star (a₁ • (MulOpposite.op a₂ • m)) = star a₂ • (MulOpposite.op (star a₁) • star m)

instance InvolutiveBimodule.instSelf (A : Type*) [Ring A] [StarRing A] :
    InvolutiveBimodule A A where
  star_smul_bimodule a₁ a₂ m := by
    change star (a₁ * (m * a₂)) = star a₂ * (star m * star a₁)
    rw [star_mul, star_mul, mul_assoc]

theorem InvolutiveBimodule.star_k_smul {k : Type*} (A : Type*) {M : Type*} [CommRing k] [Ring A]
    [Algebra k A] [StarRing A] [InvolutiveAlgebra k A] [AddCommGroup M] [Module k M] [Module A M]
    [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
    [StarAddMonoid M] [InvolutiveBimodule A M] (c : k) (m : M) :
    star (c • m) = c • star m := by
  have hcm : c • m = (algebraMap k A c) • (MulOpposite.op (1 : A) • m) := by
    rw [MulOpposite.op_one, one_smul, algebraMap_smul]
  rw [hcm, InvolutiveBimodule.star_smul_bimodule, star_one, one_smul,
    InvolutiveAlgebra.star_algebraMap]
  have hop : MulOpposite.op (algebraMap k A c) = c • (1 : Aᵐᵒᵖ) := by
    rw [← Algebra.algebraMap_eq_smul_one]; rfl
  rw [hop, smul_assoc, one_smul]

private lemma smul_k_comm_A {k A M : Type*} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    (c : k) (a : A) (m : M) : c • (a • m) = a • (c • m) := by
  rw [← smul_assoc, Algebra.smul_def, Algebra.commutes, mul_smul, algebraMap_smul]

private lemma smul_k_comm_A_op {k A M : Type*} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
    (c : k) (a : A) (m : M) : c • (MulOpposite.op a • m) = MulOpposite.op a • (c • m) := by
  rw [← smul_assoc]
  have hop : c • MulOpposite.op a = MulOpposite.op a * (c • (1 : Aᵐᵒᵖ)) := by
    rw [Algebra.smul_def, Algebra.commutes, Algebra.algebraMap_eq_smul_one]
  rw [hop, mul_smul, smul_assoc, one_smul]

end InvolutiveAlgebraAndBimodule

/-! ### 2. Signed Fiber Products and Bimodule Evaluation Helpers -/

section FiberProducts

/-- Ordered product `∏ a_j^{z_j}` in `A` over a list of `Fin n × Bool` pairs. -/
@[expose] def signedListProd {A : Type*} [Ring A] [StarRing A] {n : ℕ}
    (a : Fin n → A) (xs : List (Fin n × Bool)) : A :=
  (xs.map fun p => if p.2 then star (a p.1) else a p.1).prod

private lemma signedListProd_nil {A : Type*} [Ring A] [StarRing A] {n : ℕ} (a : Fin n → A) :
    signedListProd a [] = 1 := rfl

private lemma signedListProd_cons {A : Type*} [Ring A] [StarRing A] {n : ℕ} (a : Fin n → A)
    (p : Fin n × Bool) (xs : List (Fin n × Bool)) :
    signedListProd a (p :: xs) =
      (if p.2 then star (a p.1) else a p.1) * signedListProd a xs := rfl

private lemma signedListProd_append {A : Type*} [Ring A] [StarRing A] {n : ℕ} (a : Fin n → A)
    (xs ys : List (Fin n × Bool)) :
    signedListProd a (xs ++ ys) = signedListProd a xs * signedListProd a ys := by
  simp [signedListProd, List.map_append, List.prod_append]

private lemma signedListProd_c2FiberAct {A : Type*} [Ring A] [StarRing A] {n : ℕ} (a : Fin n → A)
    (t : Bool) (xs : List (Fin n × Bool)) :
    signedListProd a (c2FiberAct t xs) =
      if t then star (signedListProd a xs) else signedListProd a xs := by
  cases t
  · rfl
  · simp only [↓reduceIte, c2FiberAct_true, signedListProd]
    induction xs with
    | nil => simp
    | cons p rest ih =>
      simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons,
        List.prod_cons, star_mul, List.map_nil, List.prod_nil, mul_one]
      rw [ih]; congr 1; cases p.2 <;> simp

private lemma signedListProd_flatMap {A : Type*} [Ring A] [StarRing A] {n m : ℕ}
    (a : Fin n → A) (g : Fin m × Bool → List (Fin n × Bool)) (xs : List (Fin m × Bool)) :
    signedListProd a (xs.flatMap g) = (xs.map fun p => signedListProd a (g p)).prod := by
  induction xs with
  | nil => simp [signedListProd]
  | cons p rest ih =>
    simp only [List.flatMap_cons, signedListProd_append, ih, List.map_cons, List.prod_cons]

private lemma signedListProd_update_not_mem {A : Type*} [Ring A] [StarRing A] {n : ℕ}
    (a : Fin n → A) {xs : List (Fin n × Bool)} {j₀ : Fin n} (hnot : j₀ ∉ xs.map Prod.fst)
    (x : A) : signedListProd (Function.update a j₀ x) xs = signedListProd a xs := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    rw [signedListProd_cons, signedListProd_cons, ih hnot.2]
    congr 1; simp [Function.update_of_ne (Ne.symm hnot.1)]

private lemma signedListProd_update_add {A : Type*} [Ring A] [StarRing A] {n : ℕ}
    (a : Fin n → A) {xs : List (Fin n × Bool)} (hnodup : (xs.map Prod.fst).Nodup)
    (j₀ : Fin n) (x y : A) (hmem : j₀ ∈ xs.map Prod.fst) :
    signedListProd (Function.update a j₀ (x + y)) xs =
      signedListProd (Function.update a j₀ x) xs + signedListProd (Function.update a j₀ y) xs := by
  induction xs with
  | nil => simp at hmem
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rw [signedListProd_cons, signedListProd_cons, signedListProd_cons]
    by_cases hp : p.1 = j₀
    · subst hp
      rw [signedListProd_update_not_mem a hnodup.1,
        signedListProd_update_not_mem a hnodup.1,
        signedListProd_update_not_mem a hnodup.1, ← add_mul]
      congr 1; cases p.2 <;> simp [Function.update_self, star_add]
    · simp only [List.map_cons, List.mem_cons] at hmem
      have hm : j₀ ∈ rest.map Prod.fst := hmem.resolve_left (Ne.symm hp)
      have hupd (z : A) : (if p.2 then star (Function.update a j₀ z p.1)
          else Function.update a j₀ z p.1) = if p.2 then star (a p.1) else a p.1 := by
        rw [Function.update_of_ne hp]
      rw [hupd, hupd, hupd, ih hnodup.2 hm, mul_add]

private lemma signedListProd_update_smul {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    [StarRing A] [InvolutiveAlgebra k A] {n : ℕ}
    (a : Fin n → A) {xs : List (Fin n × Bool)} (hnodup : (xs.map Prod.fst).Nodup)
    (j₀ : Fin n) (c : k) (x : A) (hmem : j₀ ∈ xs.map Prod.fst) :
    signedListProd (Function.update a j₀ (c • x)) xs =
      c • signedListProd (Function.update a j₀ x) xs := by
  induction xs with
  | nil => simp at hmem
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rw [signedListProd_cons, signedListProd_cons]
    by_cases hp : p.1 = j₀
    · subst hp
      rw [signedListProd_update_not_mem a hnodup.1,
        signedListProd_update_not_mem a hnodup.1, ← smul_mul_assoc]
      congr 1; cases p.2
      · simp [Function.update_self]
      · simp [Function.update_self, InvolutiveAlgebra.star_smul k]
    · simp only [List.map_cons, List.mem_cons] at hmem
      have hm : j₀ ∈ rest.map Prod.fst := hmem.resolve_left (Ne.symm hp)
      have hupd (z : A) : (if p.2 then star (Function.update a j₀ z p.1)
          else Function.update a j₀ z p.1) = if p.2 then star (a p.1) else a p.1 := by
        rw [Function.update_of_ne hp]
      rw [hupd, hupd, ih hnodup.2 hm, Algebra.mul_smul_comm]

/-- Drop `0` entries and shift `j.succ ↦ j` in a fiber list `List (Fin (n + 1) × Bool)`. -/
@[expose] def toTailList {n : ℕ} (l : List (Fin (n + 1) × Bool)) : List (Fin n × Bool) :=
  l.filterMap fun p => if h : p.1 = 0 then none else some (p.1.pred h, p.2)

private lemma toTailList_nil {n : ℕ} : toTailList (n := n) [] = [] := rfl

private lemma toTailList_cons_ne {n : ℕ} {j : Fin (n + 1)} (hj : j ≠ 0) (s : Bool)
    (l : List (Fin (n + 1) × Bool)) :
    toTailList ((j, s) :: l) = (j.pred hj, s) :: toTailList l := by
  simp [toTailList, hj]

private lemma toTailList_cons_zero {n : ℕ} (s : Bool) (l : List (Fin (n + 1) × Bool)) :
    toTailList ((0, s) :: l) = toTailList l := by
  simp [toTailList]

private lemma toTailList_append {n : ℕ} (l₁ l₂ : List (Fin (n + 1) × Bool)) :
    toTailList (l₁ ++ l₂) = toTailList l₁ ++ toTailList l₂ := by
  simp [toTailList, List.filterMap_append]

private lemma toTailList_reverse {n : ℕ} (l : List (Fin (n + 1) × Bool)) :
    toTailList l.reverse = (toTailList l).reverse := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨j, s⟩
    rw [List.reverse_cons, toTailList_append, ih]
    by_cases hj : j = 0
    · subst hj
      have h1 : toTailList ([(0, s)] : List (Fin (n + 1) × Bool)) = [] := by simp [toTailList]
      rw [h1, List.append_nil, toTailList_cons_zero]
    · have h1 : toTailList ([(j, s)] : List (Fin (n + 1) × Bool)) = [(j.pred hj, s)] := by
        simp [toTailList, hj]
      rw [h1, toTailList_cons_ne hj, List.reverse_cons]

private lemma toTailList_map_flip {n : ℕ} (l : List (Fin (n + 1) × Bool)) :
    toTailList (l.map fun p => (p.1, !p.2)) = (toTailList l).map fun p => (p.1, !p.2) := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨j, s⟩
    by_cases h : j = 0
    · subst h; simp only [List.map_cons, toTailList_cons_zero]; exact ih
    · simp only [List.map_cons, toTailList_cons_ne h, ih]

private lemma toTailList_c2FiberAct {n : ℕ} (t : Bool) (l : List (Fin (n + 1) × Bool)) :
    toTailList (c2FiberAct t l) = c2FiberAct t (toTailList l) := by
  cases t
  · rfl
  · simp only [c2FiberAct_true, toTailList_map_flip, toTailList_reverse]

private lemma map_fst_c2FiberAct {α : Type*} (t : Bool) (l : List (α × Bool)) :
    (c2FiberAct t l).map Prod.fst = if t then (l.map Prod.fst).reverse else l.map Prod.fst := by
  cases t
  · rfl
  · simp only [c2FiberAct_true, ↓reduceIte, List.map_map, List.map_reverse]; rfl

private lemma mem_toTailList_fst_iff {n : ℕ} (l : List (Fin (n + 1) × Bool)) (j : Fin n) :
    j ∈ (toTailList l).map Prod.fst ↔ j.succ ∈ l.map Prod.fst := by
  induction l with
  | nil => simp [toTailList]
  | cons p rest ih =>
    rcases p with ⟨k, s⟩
    by_cases hp : k = 0
    · subst hp; rw [List.map_cons, toTailList_cons_zero, List.mem_cons, ih]
      simp [Fin.succ_ne_zero]
    · rw [toTailList_cons_ne hp, List.map_cons, List.map_cons, List.mem_cons, List.mem_cons, ih]
      constructor
      · rintro (h | h)
        · exact Or.inl (by dsimp only at h; rw [h, Fin.succ_pred])
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl (Fin.succ_inj.mp (by dsimp only at h ⊢; rw [Fin.succ_pred, h]))
        · exact Or.inr h

private lemma nodup_toTailList_fst {n : ℕ} {l : List (Fin (n + 1) × Bool)}
    (hl : (l.map Prod.fst).Nodup) : ((toTailList l).map Prod.fst).Nodup := by
  induction l with
  | nil => simp [toTailList]
  | cons p rest ih =>
    rcases p with ⟨k, s⟩
    simp only [List.map_cons, List.nodup_cons] at hl
    by_cases hp : k = 0
    · subst hp; rw [toTailList_cons_zero]; exact ih hl.2
    · rw [toTailList_cons_ne hp, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hl.2⟩
      intro hmem; rw [mem_toTailList_fst_iff] at hmem
      have hsucc : (k.pred hp).succ = k := Fin.succ_pred k hp
      rw [hsucc] at hmem; exact hl.1 hmem

/-- Split a fiber list around the first `0`-entry `(0, s₀)` into `(left, s₀, right)`. -/
@[expose] def splitOnZero {n : ℕ} :
    List (Fin (n + 1) × Bool) →
      List (Fin (n + 1) × Bool) × Bool × List (Fin (n + 1) × Bool)
  | [] => ([], false, [])
  | (j, s) :: rest =>
    if j = 0 then ([], s, rest)
    else
      let r := splitOnZero rest
      ((j, s) :: r.1, r.2.1, r.2.2)

private lemma splitOnZero_spec {n : ℕ} {l : List (Fin (n + 1) × Bool)}
    (h0 : (0 : Fin (n + 1)) ∈ l.map Prod.fst) (hnodup : (l.map Prod.fst).Nodup) :
    l = (splitOnZero l).1 ++ (0, (splitOnZero l).2.1) :: (splitOnZero l).2.2 ∧
      (0 : Fin (n + 1)) ∉ (splitOnZero l).1.map Prod.fst ∧
      (0 : Fin (n + 1)) ∉ (splitOnZero l).2.2.map Prod.fst := by
  induction l with
  | nil => simp at h0
  | cons p rest ih =>
    rcases p with ⟨j, s⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnodup h0
    by_cases hj : j = 0
    · subst hj
      simp only [splitOnZero, ↓reduceIte, List.nil_append, List.map_nil, List.not_mem_nil,
        not_false_eq_true, hnodup.1, and_self]
    · have hm : (0 : Fin (n + 1)) ∈ rest.map Prod.fst := h0.resolve_left (Ne.symm hj)
      obtain ⟨hsp, h1, h2⟩ := ih hm hnodup.2
      simp only [splitOnZero, hj, ↓reduceIte, List.cons_append, List.map_cons, List.mem_cons,
        not_or]
      exact ⟨congrArg ((j, s) :: ·) hsp, ⟨Ne.symm hj, h1⟩, h2⟩

private lemma splitOnZero_append_left {n : ℕ} {l₁ l₂ : List (Fin (n + 1) × Bool)}
    (h1 : (0 : Fin (n + 1)) ∉ l₁.map Prod.fst) (s₀ : Bool) :
    splitOnZero (l₁ ++ (0, s₀) :: l₂) = (l₁, s₀, l₂) := by
  induction l₁ with
  | nil => simp [splitOnZero]
  | cons p rest ih =>
    rcases p with ⟨j, s⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h1
    have hj : j ≠ 0 := Ne.symm h1.1
    simp only [List.cons_append, splitOnZero, hj, ↓reduceIte, ih h1.2]

private lemma splitOnZero_c2FiberAct_true {n : ℕ} {l : List (Fin (n + 1) × Bool)}
    (h0 : (0 : Fin (n + 1)) ∈ l.map Prod.fst) (hnodup : (l.map Prod.fst).Nodup) :
    splitOnZero (c2FiberAct true l) =
      (c2FiberAct true (splitOnZero l).2.2, !(splitOnZero l).2.1,
        c2FiberAct true (splitOnZero l).1) := by
  obtain ⟨heq, _, h2⟩ := splitOnZero_spec h0 hnodup
  conv_lhs => rw [heq]
  simp only [c2FiberAct_true, List.reverse_append, List.reverse_cons, List.map_append,
    List.append_assoc, List.cons_append, List.nil_append, List.map_cons]
  have h2' : (0 : Fin (n + 1)) ∉ ((splitOnZero l).2.2.reverse.map
      (fun p => (p.1, !p.2))).map Prod.fst := by
    simp only [List.map_map, List.map_reverse, List.mem_reverse]; exact h2
  exact splitOnZero_append_left h2' (!(splitOnZero l).2.1)

/-- Evaluate the basepoint fiber product `b₀ = ∏_{j ∈ f⁻¹(0)} a_j^{z_j}` in `M`. -/
@[expose] def evalFiberM {A M : Type*} [Ring A] [StarRing A] [AddCommGroup M]
    [Module A M] [Module Aᵐᵒᵖ M] [StarAddMonoid M] {n : ℕ}
    (m : M) (a : Fin n → A) (l : List (Fin (n + 1) × Bool)) : M :=
  let sp := splitOnZero l
  signedListProd a (toTailList sp.1) •
    (MulOpposite.op (signedListProd a (toTailList sp.2.2)) • (if sp.2.1 then star m else m))

private lemma evalFiberM_c2FiberAct {A M : Type*} [Ring A] [StarRing A] [AddCommGroup M]
    [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] [StarAddMonoid M]
    [InvolutiveBimodule A M] {n : ℕ} (m : M) (a : Fin n → A)
    {l : List (Fin (n + 1) × Bool)}
    (h0 : (0 : Fin (n + 1)) ∈ l.map Prod.fst) (hnodup : (l.map Prod.fst).Nodup)
    (t : Bool) :
    evalFiberM m a (c2FiberAct t l) =
      if t then star (evalFiberM m a l) else evalFiberM m a l := by
  cases t
  · rfl
  · simp only [↓reduceIte, evalFiberM, splitOnZero_c2FiberAct_true h0 hnodup,
      toTailList_c2FiberAct, signedListProd_c2FiberAct,
      InvolutiveBimodule.star_smul_bimodule]
    congr 2; cases (splitOnZero l).2.1 <;> simp [star_star]

end FiberProducts

/-! ### 3. Pure-Tensor Equivalence `A ⊗ A^{\otimes n} ≃ₗ[k] A^{\otimes (n + 1)}` -/

section TensorEquiv

private lemma tensor_pi_hom_ext {k M A P : Type*} [CommRing k] [AddCommGroup M] [Module k M]
    [Ring A] [Algebra k A] [AddCommGroup P] [Module k P] {n : ℕ}
    {f g : (M ⊗[k] (⨂[k] (_ : Fin n), A)) →ₗ[k] P}
    (h : ∀ (m : M) (a : Fin n → A), f (m ⊗ₜ[k] (⨂ₜ[k] i, a i)) = g (m ⊗ₜ[k] (⨂ₜ[k] i, a i))) :
    f = g := by
  apply TensorProduct.ext'; intro m x
  change (f.comp (TensorProduct.mk k M _ m)) x = (g.comp (TensorProduct.mk k M _ m)) x
  refine LinearMap.congr_fun (PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)) x
  exact h m a

/-- Canonical `k`-linear equivalence
`A ⊗[k] (⨂[k] (_ : Fin n), A) ≃ₗ[k] ⨂[k] (_ : Fin (n + 1)), A`. -/
noncomputable def tensorConsEquiv (k : Type*) (A : Type*) [CommRing k] [Ring A] [Algebra k A]
    (n : ℕ) : (A ⊗[k] (⨂[k] (_ : Fin n), A)) ≃ₗ[k] (⨂[k] (_ : Fin (n + 1)), A) :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift
      { toFun := fun a₀ => PiTensorProduct.lift
          { toFun := fun a => ⨂ₜ[k] i : Fin (n + 1), Fin.cases a₀ a i
            map_update_add' := fun {dec} a i x y => by
              have hdec : dec = instDecidableEqFin _ := Subsingleton.elim dec _
              subst hdec
              have hup (z : A) : (fun j : Fin (n + 1) => Fin.cases a₀ (Function.update a i z) j) =
                  Function.update (fun j : Fin (n + 1) => Fin.cases a₀ a j) i.succ z := by
                ext j; cases j using Fin.cases with
                | zero => simp [Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i))]
                | succ j' =>
                  by_cases hj : j' = i
                  · subst hj; simp
                  · simp [hj]
              rw [hup, hup, hup, (PiTensorProduct.tprod k).map_update_add]
            map_update_smul' := fun {dec} a i c x => by
              have hdec : dec = instDecidableEqFin _ := Subsingleton.elim dec _
              subst hdec
              have hup (z : A) : (fun j : Fin (n + 1) => Fin.cases a₀ (Function.update a i z) j) =
                  Function.update (fun j : Fin (n + 1) => Fin.cases a₀ a j) i.succ z := by
                ext j; cases j using Fin.cases with
                | zero => simp [Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i))]
                | succ j' =>
                  by_cases hj : j' = i
                  · subst hj; simp
                  · simp [hj]
              rw [hup, hup, (PiTensorProduct.tprod k).map_update_smul] }
        map_add' := fun x y => by
          apply PiTensorProduct.ext; ext a
          simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.lift.tprod,
            MultilinearMap.coe_mk, LinearMap.add_apply]
          have hup (z : A) : (fun j : Fin (n + 1) => Fin.cases z a j) =
              Function.update (fun j : Fin (n + 1) => Fin.cases (0 : A) a j) 0 z := by
            ext j; cases j using Fin.cases <;> simp
          change (PiTensorProduct.tprod k)
              (fun j : Fin (n + 1) => Fin.cases (motive := fun _ => A) (x + y) a j) =
            (PiTensorProduct.tprod k)
                (fun j : Fin (n + 1) => Fin.cases (motive := fun _ => A) x a j) +
              (PiTensorProduct.tprod k)
                (fun j : Fin (n + 1) => Fin.cases (motive := fun _ => A) y a j)
          rw [hup (x + y), hup x, hup y, (PiTensorProduct.tprod k).map_update_add]
        map_smul' := fun c x => by
          apply PiTensorProduct.ext; ext a
          simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.lift.tprod,
            MultilinearMap.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
          have hup (z : A) : (fun j : Fin (n + 1) => Fin.cases z a j) =
              Function.update (fun j : Fin (n + 1) => Fin.cases (0 : A) a j) 0 z := by
            ext j; cases j using Fin.cases <;> simp
          change (PiTensorProduct.tprod k)
              (fun j : Fin (n + 1) => Fin.cases (motive := fun _ => A) (c • x) a j) =
            c • (PiTensorProduct.tprod k)
              (fun j : Fin (n + 1) => Fin.cases (motive := fun _ => A) x a j)
          rw [hup (c • x), hup x, (PiTensorProduct.tprod k).map_update_smul, RingHom.id_apply] })
    (PiTensorProduct.lift
      { toFun := fun f => f 0 ⊗ₜ[k] (⨂ₜ[k] i : Fin n, f i.succ)
        map_update_add' := fun {dec} f j x y => by
          have hdec : dec = instDecidableEqFin _ := Subsingleton.elim dec _
          subst hdec
          cases j using Fin.cases with
          | zero =>
            have h0 (z : A) : (fun i : Fin n => Function.update f 0 z i.succ) =
                fun i => f i.succ := by ext i; simp
            simp only [Function.update_self, h0, TensorProduct.add_tmul]
          | succ j' =>
            have hup (z : A) : (fun i : Fin n => Function.update f j'.succ z i.succ) =
                Function.update (fun i : Fin n => f i.succ) j' z := by
              ext i; by_cases hi : i = j' <;> simp [hi]
            simp only [Function.update_of_ne (Fin.succ_ne_zero j').symm, hup]
            rw [(PiTensorProduct.tprod k).map_update_add, TensorProduct.tmul_add]
        map_update_smul' := fun {dec} f j c x => by
          have hdec : dec = instDecidableEqFin _ := Subsingleton.elim dec _
          subst hdec
          cases j using Fin.cases with
          | zero =>
            have h0 (z : A) : (fun i : Fin n => Function.update f 0 z i.succ) =
                fun i => f i.succ := by ext i; simp
            simp only [Function.update_self, h0, TensorProduct.smul_tmul', RingHom.id_apply]
          | succ j' =>
            have hup (z : A) : (fun i : Fin n => Function.update f j'.succ z i.succ) =
                Function.update (fun i : Fin n => f i.succ) j' z := by
              ext i; by_cases hi : i = j' <;> simp [hi]
            simp only [Function.update_of_ne (Fin.succ_ne_zero j').symm, hup]
            rw [(PiTensorProduct.tprod k).map_update_smul, TensorProduct.tmul_smul] })
    (by
      apply PiTensorProduct.ext; apply MultilinearMap.ext; intro f
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
        PiTensorProduct.lift.tprod, MultilinearMap.coe_mk, TensorProduct.lift.tmul,
        LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
      congr 1; funext i; cases i using Fin.cases <;> simp)
    (by
      apply tensor_pi_hom_ext; intro m a
      simp only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.lift.tmul,
        LinearMap.coe_mk, AddHom.coe_mk, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk,
        LinearMap.id_apply]
      simp)

@[simp] theorem tensorConsEquiv_tmul (k A : Type*) [CommRing k] [Ring A] [Algebra k A] (n : ℕ)
    (a₀ : A) (a : Fin n → A) :
    tensorConsEquiv k A n (a₀ ⊗ₜ[k] (⨂ₜ[k] i : Fin n, a i)) =
      ⨂ₜ[k] i : Fin (n + 1), Fin.cases a₀ a i := by
  dsimp only [tensorConsEquiv]
  simp only [LinearEquiv.coe_ofLinearMap, TensorProduct.lift.tmul, LinearMap.coe_mk,
    AddHom.coe_mk, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]

@[simp] theorem tensorConsEquiv_symm_tprod (k A : Type*) [CommRing k] [Ring A] [Algebra k A] (n : ℕ)
    (f : Fin (n + 1) → A) :
    (tensorConsEquiv k A n).symm (⨂ₜ[k] i : Fin (n + 1), f i) =
      f 0 ⊗ₜ[k] (⨂ₜ[k] i : Fin n, f i.succ) := by
  dsimp only [tensorConsEquiv]
  simp only [LinearEquiv.symm_ofLinearMap, LinearEquiv.coe_ofLinearMap,
    PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]

end TensorEquiv

/-! ### 4. The Hyperoctahedral Bar Construction `H_A` (Definitions 4.6 and 4.7) -/

section HyperoctahedralBar

universe w

private lemma fiberLabeledList_nodup_fst {X Y : InvolutiveNonCommSetCat} (f : X ⟶ Y)
    (i : Fin (Y.len + 1)) : ((fiberLabeledList f i).map Prod.fst).Nodup := by
  rw [fiberLabeledList_def, List.map_map]
  simpa [Function.comp_def] using InvolutiveNonCommSetCat.nodup_fiberList f i

private lemma mem_fiberLabeledList_fst_iff {X Y : InvolutiveNonCommSetCat} (f : X ⟶ Y)
    (i : Fin (Y.len + 1)) (j : Fin (X.len + 1)) :
    j ∈ (fiberLabeledList f i).map Prod.fst ↔ f.toFun j = i := by
  rw [fiberLabeledList_def, List.map_map]
  simpa [Function.comp_def] using InvolutiveNonCommSetCat.mem_fiberList_iff f i j

/-- Underlying `k`-linear map `(⨂ A^{\otimes (X.len + 1)}) →ₗ[k] (⨂ A^{\otimes (Y.len + 1)})` of
`hyperoctahedralBarIFas`. -/
noncomputable def hyperoctahedralBarIFasMap (k A : Type w) [CommRing k] [Ring A]
    [Algebra k A] [StarRing A] [InvolutiveAlgebra k A] {X Y : InvolutiveNonCommSetCat}
    (f : X ⟶ Y) :
    (⨂[k] (_ : Fin (X.len + 1)), A) →ₗ[k] (⨂[k] (_ : Fin (Y.len + 1)), A) :=
  PiTensorProduct.lift
    { toFun := fun a => ⨂ₜ[k] i : Fin (Y.len + 1), signedListProd a (fiberLabeledList f i)
      map_update_add' := fun {dec} a j₀ x y => by
        have hdec : dec = instDecidableEqFin _ := Subsingleton.elim dec _
        subst hdec
        set i₀ := f.toFun j₀
        have hb (i : Fin (Y.len + 1)) (hne : i ≠ i₀) (z : A) :
            signedListProd (Function.update a j₀ z) (fiberLabeledList f i) =
              signedListProd a (fiberLabeledList f i) :=
          signedListProd_update_not_mem a
            (by rw [mem_fiberLabeledList_fst_iff]; exact Ne.symm hne) z
        have hmem : j₀ ∈ (fiberLabeledList f i₀).map Prod.fst :=
          (mem_fiberLabeledList_fst_iff f i₀ j₀).mpr rfl
        have hadd := signedListProd_update_add a (fiberLabeledList_nodup_fst f i₀) j₀ x y hmem
        have hfun (z : A) :
            (fun i => signedListProd (Function.update a j₀ z) (fiberLabeledList f i)) =
              Function.update (fun i => signedListProd a (fiberLabeledList f i)) i₀
                (signedListProd (Function.update a j₀ z) (fiberLabeledList f i₀)) := by
          ext i; by_cases hi : i = i₀
          · subst hi; simp
          · simp [hi, hb i hi z]
        rw [hfun, hfun, hfun, hadd]
        exact (PiTensorProduct.tprod k).map_update_add
          (fun i => signedListProd a (fiberLabeledList f i)) i₀ _ _
      map_update_smul' := fun {dec} a j₀ c x => by
        have hdec : dec = instDecidableEqFin _ := Subsingleton.elim dec _
        subst hdec
        set i₀ := f.toFun j₀
        have hb (i : Fin (Y.len + 1)) (hne : i ≠ i₀) (z : A) :
            signedListProd (Function.update a j₀ z) (fiberLabeledList f i) =
              signedListProd a (fiberLabeledList f i) :=
          signedListProd_update_not_mem a
            (by rw [mem_fiberLabeledList_fst_iff]; exact Ne.symm hne) z
        have hmem : j₀ ∈ (fiberLabeledList f i₀).map Prod.fst :=
          (mem_fiberLabeledList_fst_iff f i₀ j₀).mpr rfl
        have hsmul := signedListProd_update_smul a (fiberLabeledList_nodup_fst f i₀) j₀ c x hmem
        have hfun (z : A) :
            (fun i => signedListProd (Function.update a j₀ z) (fiberLabeledList f i)) =
              Function.update (fun i => signedListProd a (fiberLabeledList f i)) i₀
                (signedListProd (Function.update a j₀ z) (fiberLabeledList f i₀)) := by
          ext i; by_cases hi : i = i₀
          · subst hi; simp
          · simp [hi, hb i hi z]
        rw [hfun, hfun, hsmul]
        exact (PiTensorProduct.tprod k).map_update_smul
          (fun i => signedListProd a (fiberLabeledList f i)) i₀ c _ }

private lemma fiberLabeledList_id (X : InvolutiveNonCommSetCat) (i : Fin (X.len + 1)) :
    fiberLabeledList (𝟙 X) i = [(i, false)] := by
  have h1 : (InvolutiveNonCommSetCat.fiberList (𝟙 X) i).Nodup :=
    InvolutiveNonCommSetCat.nodup_fiberList (𝟙 X) i
  have hmem : ∀ j, j ∈ InvolutiveNonCommSetCat.fiberList (𝟙 X) i ↔ j ∈ [i] := by
    intro j; rw [InvolutiveNonCommSetCat.mem_fiberList_iff, InvolutiveNonCommSetCat.id_toFun]
    simp
  have hlist : InvolutiveNonCommSetCat.fiberList (𝟙 X) i = [i] := by
    cases hl : InvolutiveNonCommSetCat.fiberList (𝟙 X) i with
    | nil =>
      have := (hmem i).mpr (by simp); rw [hl] at this; simp at this
    | cons a t =>
      have ha : a = i := by simpa using (hmem a).mp (by rw [hl]; simp)
      subst ha
      cases t with
      | nil => rfl
      | cons b t' =>
        have hb : b = a := by simpa using (hmem b).mp (by rw [hl]; simp)
        subst hb; rw [hl] at h1; simp at h1
  rw [fiberLabeledList_def, hlist]; simp [InvolutiveNonCommSetCat.id_sign]

/-- **Hyperoctahedral bar construction on `IF(as)`** (`H_A : IF(as) ⥤ Mod_k`). -/
@[expose] noncomputable def hyperoctahedralBarIFas (k A : Type w) [CommRing k] [Ring A]
    [Algebra k A] [StarRing A] [InvolutiveAlgebra k A] :
    InvolutiveNonCommSetCat ⥤ ModuleCat.{w} k where
  obj X := ModuleCat.of k (⨂[k] (_ : Fin (X.len + 1)), A)
  map f := ModuleCat.ofHom (hyperoctahedralBarIFasMap k A f)
  map_id X := by
    apply ModuleCat.hom_ext; apply PiTensorProduct.ext; ext a
    change hyperoctahedralBarIFasMap k A (𝟙 X) (⨂ₜ[k] i, a i) = ⨂ₜ[k] i, a i
    dsimp only [hyperoctahedralBarIFasMap]; rw [PiTensorProduct.lift.tprod]
    congr 1; ext i; simp [fiberLabeledList_id, signedListProd]
  map_comp {X Y Z} f g := by
    apply ModuleCat.hom_ext; apply PiTensorProduct.ext; ext a
    change hyperoctahedralBarIFasMap k A (f ≫ g) (⨂ₜ[k] i, a i) =
      hyperoctahedralBarIFasMap k A g (hyperoctahedralBarIFasMap k A f (⨂ₜ[k] i, a i))
    simp only [hyperoctahedralBarIFasMap, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
    congr 1; ext i
    simp only [fiberLabeledList_comp, signedListProd_flatMap, signedListProd_c2FiberAct]
    rfl

theorem hyperoctahedralBarIFas_map_tprod (k A : Type w) [CommRing k] [Ring A] [Algebra k A]
    [StarRing A] [InvolutiveAlgebra k A] {X Y : InvolutiveNonCommSetCat} (f : X ⟶ Y)
    (a : Fin (X.len + 1) → A) :
    (hyperoctahedralBarIFas k A).map f (⨂ₜ[k] j, a j) =
      ⨂ₜ[k] i, ((fiberLabeledList f i).map
        fun p => if p.2 then star (a p.1) else a p.1).prod := by
  dsimp only [hyperoctahedralBarIFas, hyperoctahedralBarIFasMap]
  change (hyperoctahedralBarIFasMap k A f) (⨂ₜ[k] j, a j) = _
  dsimp only [hyperoctahedralBarIFasMap]
  rw [PiTensorProduct.lift.tprod]; rfl

/-- **Hyperoctahedral bar construction on `ΔH`** (`H_A : ΔH ⥤ Mod_k`). -/
@[expose] noncomputable def hyperoctahedralBar (k A : Type w) [CommRing k] [Ring A] [Algebra k A]
    [StarRing A] [InvolutiveAlgebra k A] :
    HyperoctahedralCategory ⥤ ModuleCat.{w} k :=
  HyperoctahedralCategory.hyperoctahedralEquivIFas.functor ⋙ hyperoctahedralBarIFas k A

theorem hyperoctahedralBar_map_tprod (k A : Type w) [CommRing k] [Ring A] [Algebra k A]
    [StarRing A] [InvolutiveAlgebra k A] {X Y : HyperoctahedralCategory} (f : X ⟶ Y)
    (a : Fin (X.len + 1) → A) :
    (hyperoctahedralBar k A).map f (⨂ₜ[k] j, a j) =
      ⨂ₜ[k] i, ((fiberLabeledList
        (HyperoctahedralCategory.hyperoctahedralEquivIFas.functor.map f) i).map
        fun p => if p.2 then star (a p.1) else a p.1).prod :=
  hyperoctahedralBarIFas_map_tprod k A
    (HyperoctahedralCategory.hyperoctahedralEquivIFas.functor.map f) a

end HyperoctahedralBar

/-! ### 5. The Reflexive Bar Construction `R(A, M)` on `IΓ(as)` (Definition 4.8, Remark 4.9) -/

section ReflexiveBar

universe w

private lemma tail_not_zero_mem {X Y : BasedInvolutiveNonCommSetCat} (f : X ⟶ Y)
    (i : Fin Y.len) : (0 : Fin (X.len + 1)) ∉ (fiberLabeledList f.val i.succ).map Prod.fst := by
  rw [mem_fiberLabeledList_fst_iff, f.zero_eq]; exact (Fin.succ_ne_zero i).symm

private lemma zero_mem_base_fiber {X Y : BasedInvolutiveNonCommSetCat} (f : X ⟶ Y) :
    (0 : Fin (X.len + 1)) ∈ (fiberLabeledList f.val 0).map Prod.fst :=
  (mem_fiberLabeledList_fst_iff f.val 0 0).mpr f.zero_eq

private lemma evalFiberM_update_add {A M : Type*} [Ring A] [StarRing A] [AddCommGroup M]
    [Module A M] [Module Aᵐᵒᵖ M] [StarAddMonoid M] {n : ℕ}
    (m : M) (a : Fin n → A) {l : List (Fin (n + 1) × Bool)}
    (h0 : (0 : Fin (n + 1)) ∈ l.map Prod.fst) (hnodup : (l.map Prod.fst).Nodup)
    (j₀ : Fin n) (hj0 : j₀.succ ∈ l.map Prod.fst) (x y : A) :
    evalFiberM m (Function.update a j₀ (x + y)) l =
      evalFiberM m (Function.update a j₀ x) l + evalFiberM m (Function.update a j₀ y) l := by
  obtain ⟨heq, _, _⟩ := splitOnZero_spec h0 hnodup
  have hlen : (splitOnZero l).1 ++ (0, (splitOnZero l).2.1) :: (splitOnZero l).2.2 = l := heq.symm
  have hnd : (List.map Prod.fst (splitOnZero l).1 ++
      List.map Prod.fst ((0, (splitOnZero l).2.1) :: (splitOnZero l).2.2)).Nodup := by
    rw [← List.map_append, hlen]; exact hnodup
  have hnd1 : ((toTailList (splitOnZero l).1).map Prod.fst).Nodup :=
    nodup_toTailList_fst (List.nodup_append'.mp hnd).1
  have hnd2' : (0 :: (splitOnZero l).2.2.map Prod.fst).Nodup := by
    simpa only [List.map_cons] using (List.nodup_append'.mp hnd).2.1
  have hnd2 : ((toTailList (splitOnZero l).2.2).map Prod.fst).Nodup :=
    nodup_toTailList_fst (List.nodup_cons.mp hnd2').2
  have hdisj := (List.nodup_append'.mp hnd).2.2
  rw [List.map_cons] at hdisj
  dsimp only [evalFiberM]
  by_cases hj1 : j₀ ∈ (toTailList (splitOnZero l).1).map Prod.fst
  · have hj1' : j₀.succ ∈ (splitOnZero l).1.map Prod.fst :=
      (mem_toTailList_fst_iff _ j₀).mp hj1
    have hj2' : j₀.succ ∉ (splitOnZero l).2.2.map Prod.fst := by
      intro hmem; exact hdisj hj1' (List.mem_cons_of_mem _ hmem)
    have hj2 : j₀ ∉ (toTailList (splitOnZero l).2.2).map Prod.fst := by
      rwa [mem_toTailList_fst_iff]
    rw [signedListProd_update_not_mem a hj2, signedListProd_update_not_mem a hj2,
      signedListProd_update_not_mem a hj2, signedListProd_update_add a hnd1 j₀ x y hj1, add_smul]
  · rw [signedListProd_update_not_mem a hj1, signedListProd_update_not_mem a hj1,
      signedListProd_update_not_mem a hj1]
    have hj2 : j₀ ∈ (toTailList (splitOnZero l).2.2).map Prod.fst := by
      rw [mem_toTailList_fst_iff]
      rw [← hlen, List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hj0
      rcases hj0 with h1 | (hzero | h2)
      · exact False.elim (hj1 ((mem_toTailList_fst_iff _ j₀).mpr h1))
      · exact False.elim (Fin.succ_ne_zero j₀ hzero)
      · exact h2
    rw [signedListProd_update_add a hnd2 j₀ x y hj2, MulOpposite.op_add, add_smul, smul_add]

private lemma evalFiberM_update_smul {k A M : Type*} [CommRing k] [Ring A] [Algebra k A]
    [StarRing A] [InvolutiveAlgebra k A] [AddCommGroup M] [Module k M] [Module A M]
    [Module Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] [StarAddMonoid M]
    {n : ℕ} (m : M) (a : Fin n → A) {l : List (Fin (n + 1) × Bool)}
    (h0 : (0 : Fin (n + 1)) ∈ l.map Prod.fst) (hnodup : (l.map Prod.fst).Nodup)
    (j₀ : Fin n) (hj0 : j₀.succ ∈ l.map Prod.fst) (c : k) (x : A) :
    evalFiberM m (Function.update a j₀ (c • x)) l =
      c • evalFiberM m (Function.update a j₀ x) l := by
  obtain ⟨heq, _, _⟩ := splitOnZero_spec h0 hnodup
  have hlen : (splitOnZero l).1 ++ (0, (splitOnZero l).2.1) :: (splitOnZero l).2.2 = l := heq.symm
  have hnd : (List.map Prod.fst (splitOnZero l).1 ++
      List.map Prod.fst ((0, (splitOnZero l).2.1) :: (splitOnZero l).2.2)).Nodup := by
    rw [← List.map_append, hlen]; exact hnodup
  have hnd1 : ((toTailList (splitOnZero l).1).map Prod.fst).Nodup :=
    nodup_toTailList_fst (List.nodup_append'.mp hnd).1
  have hnd2' : (0 :: (splitOnZero l).2.2.map Prod.fst).Nodup := by
    simpa only [List.map_cons] using (List.nodup_append'.mp hnd).2.1
  have hnd2 : ((toTailList (splitOnZero l).2.2).map Prod.fst).Nodup :=
    nodup_toTailList_fst (List.nodup_cons.mp hnd2').2
  have hdisj := (List.nodup_append'.mp hnd).2.2
  rw [List.map_cons] at hdisj
  dsimp only [evalFiberM]
  by_cases hj1 : j₀ ∈ (toTailList (splitOnZero l).1).map Prod.fst
  · have hj1' : j₀.succ ∈ (splitOnZero l).1.map Prod.fst :=
      (mem_toTailList_fst_iff _ j₀).mp hj1
    have hj2' : j₀.succ ∉ (splitOnZero l).2.2.map Prod.fst := by
      intro hmem; exact hdisj hj1' (List.mem_cons_of_mem _ hmem)
    have hj2 : j₀ ∉ (toTailList (splitOnZero l).2.2).map Prod.fst := by
      rwa [mem_toTailList_fst_iff]
    rw [signedListProd_update_not_mem a hj2, signedListProd_update_not_mem a hj2,
      signedListProd_update_smul a hnd1 j₀ c x hj1, smul_assoc]
  · rw [signedListProd_update_not_mem a hj1, signedListProd_update_not_mem a hj1]
    have hj2 : j₀ ∈ (toTailList (splitOnZero l).2.2).map Prod.fst := by
      rw [mem_toTailList_fst_iff]
      rw [← hlen, List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hj0
      rcases hj0 with h1 | (hzero | h2)
      · exact False.elim (hj1 ((mem_toTailList_fst_iff _ j₀).mpr h1))
      · exact False.elim (Fin.succ_ne_zero j₀ hzero)
      · exact h2
    rw [signedListProd_update_smul a hnd2 j₀ c x hj2, MulOpposite.op_smul, smul_assoc,
      ← smul_k_comm_A]

private lemma signedListProd_toTailList_flatMap {A : Type*} [Ring A] [StarRing A]
    {X Y : BasedInvolutiveNonCommSetCat} (f : X ⟶ Y) (a : Fin X.len → A)
    (l : List (Fin (Y.len + 1) × Bool)) (h0 : (0 : Fin (Y.len + 1)) ∉ l.map Prod.fst) :
    signedListProd a (toTailList (l.flatMap fun p => c2FiberAct p.2 (fiberLabeledList f.val p.1))) =
      signedListProd (fun y => signedListProd a (toTailList (fiberLabeledList f.val y.succ)))
        (toTailList l) := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨y, s⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h0
    have hy : y ≠ 0 := Ne.symm h0.1
    rw [List.flatMap_cons, toTailList_append, signedListProd_append, ih h0.2,
      toTailList_cons_ne hy, signedListProd_cons, toTailList_c2FiberAct,
      signedListProd_c2FiberAct, Fin.succ_pred]

private lemma evalFiberM_comp {A M : Type*} [Ring A] [StarRing A] [AddCommGroup M]
    [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] [StarAddMonoid M]
    [InvolutiveBimodule A M] {X Y Z : BasedInvolutiveNonCommSetCat} (f : X ⟶ Y) (g : Y ⟶ Z)
    (m : M) (a : Fin X.len → A) :
    evalFiberM m a (fiberLabeledList (f ≫ g).val 0) =
      evalFiberM (evalFiberM m a (fiberLabeledList f.val 0))
        (fun y => signedListProd a (toTailList (fiberLabeledList f.val y.succ)))
        (fiberLabeledList g.val 0) := by
  set Lg := fiberLabeledList g.val 0
  set blk : Fin (Y.len + 1) × Bool → List (Fin (X.len + 1) × Bool) :=
    fun p => c2FiberAct p.2 (fiberLabeledList f.val p.1)
  have hcomp : fiberLabeledList (f ≫ g).val 0 = Lg.flatMap blk := by
    rw [BasedInvolutiveNonCommSetCat.comp_val, fiberLabeledList_comp]
  obtain ⟨hg_eq, hg1, hg2⟩ :=
    splitOnZero_spec (zero_mem_base_fiber g) (fiberLabeledList_nodup_fst g.val 0)
  have hblk_zero (p : Fin (Y.len + 1) × Bool) (hp : p.1 ≠ 0) :
      (0 : Fin (X.len + 1)) ∉ (blk p).map Prod.fst := by
    intro hmem
    have hmem' : (0 : Fin (X.len + 1)) ∈ (fiberLabeledList f.val p.1).map Prod.fst := by
      dsimp only [blk] at hmem; rw [map_fst_c2FiberAct] at hmem
      cases hp2 : p.2 <;> simp only [hp2, Bool.false_eq_true, ↓reduceIte,
        List.mem_reverse] at hmem <;> exact hmem
    rw [mem_fiberLabeledList_fst_iff, f.zero_eq] at hmem'
    exact hp hmem'.symm
  have hg1_zero : (0 : Fin (X.len + 1)) ∉ ((splitOnZero Lg).1.flatMap blk).map Prod.fst := by
    rw [List.mem_map]; rintro ⟨q, hq, hq0⟩
    rw [List.mem_flatMap] at hq; obtain ⟨p, hp, hqp⟩ := hq
    have hp0 : p.1 ≠ 0 := fun h => hg1 (h ▸ List.mem_map_of_mem hp)
    exact hblk_zero p hp0 (hq0 ▸ List.mem_map_of_mem hqp)
  have hnodup_b : ((blk (0, (splitOnZero Lg).2.1)).map Prod.fst).Nodup := by
    dsimp only [blk]; rw [map_fst_c2FiberAct]
    cases (splitOnZero Lg).2.1
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact fiberLabeledList_nodup_fst f.val 0
    · simp only [↓reduceIte]; exact List.nodup_reverse.mpr (fiberLabeledList_nodup_fst f.val 0)
  have hmem_b : (0 : Fin (X.len + 1)) ∈ (blk (0, (splitOnZero Lg).2.1)).map Prod.fst := by
    dsimp only [blk]; rw [map_fst_c2FiberAct]
    cases (splitOnZero Lg).2.1
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact zero_mem_base_fiber f
    · simp only [↓reduceIte, List.mem_reverse]; exact zero_mem_base_fiber f
  obtain ⟨hb_eq, hb1, _⟩ := splitOnZero_spec hmem_b hnodup_b
  have hflat : Lg.flatMap blk =
      ((splitOnZero Lg).1.flatMap blk ++ (splitOnZero (blk (0, (splitOnZero Lg).2.1))).1) ++
      (0, (splitOnZero (blk (0, (splitOnZero Lg).2.1))).2.1) ::
      ((splitOnZero (blk (0, (splitOnZero Lg).2.1))).2.2 ++ (splitOnZero Lg).2.2.flatMap blk) := by
    have hg_eq' : Lg = (splitOnZero Lg).1 ++ (0, (splitOnZero Lg).2.1) :: (splitOnZero Lg).2.2 :=
      hg_eq
    conv_lhs => rw [hg_eq', List.flatMap_append, List.flatMap_cons, hb_eq]
    simp [List.append_assoc]
  have hnot0 : (0 : Fin (X.len + 1)) ∉
      ((splitOnZero Lg).1.flatMap blk ++
        (splitOnZero (blk (0, (splitOnZero Lg).2.1))).1).map Prod.fst := by
    rw [List.map_append, List.mem_append, not_or]; exact ⟨hg1_zero, hb1⟩
  have hsp : splitOnZero (fiberLabeledList (f ≫ g).val 0) =
      ((splitOnZero Lg).1.flatMap blk ++ (splitOnZero (blk (0, (splitOnZero Lg).2.1))).1,
        (splitOnZero (blk (0, (splitOnZero Lg).2.1))).2.1,
        (splitOnZero (blk (0, (splitOnZero Lg).2.1))).2.2 ++ (splitOnZero Lg).2.2.flatMap blk) := by
    rw [hcomp, hflat]; exact splitOnZero_append_left hnot0 _
  dsimp only [evalFiberM]; rw [hsp]
  rw [toTailList_append, toTailList_append, signedListProd_append, signedListProd_append,
    signedListProd_toTailList_flatMap f a _ hg1, signedListProd_toTailList_flatMap f a _ hg2,
    mul_smul, MulOpposite.op_mul, mul_smul, smul_comm
      (signedListProd a (toTailList (splitOnZero (blk (0, (splitOnZero Lg).2.1))).1))
      (MulOpposite.op (signedListProd (fun y =>
        signedListProd a (toTailList (fiberLabeledList f.val y.succ)))
        (toTailList (splitOnZero Lg).2.2)))]
  congr 2
  exact evalFiberM_c2FiberAct m a (zero_mem_base_fiber f)
    (fiberLabeledList_nodup_fst f.val 0) (splitOnZero Lg).2.1

/-- Underlying `k`-linear map `(M ⊗ A^{\otimes X.len}) →ₗ[k] (M ⊗ A^{\otimes Y.len})` of
`reflexiveBar`. -/
noncomputable def reflexiveBarHom (k A M : Type w) [CommRing k] [Ring A] [Algebra k A]
    [StarRing A] [InvolutiveAlgebra k A] [AddCommGroup M] [Module k M] [Module A M]
    [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
    [StarAddMonoid M] [InvolutiveBimodule A M] {X Y : BasedInvolutiveNonCommSetCat}
    (f : X ⟶ Y) :
    (M ⊗[k] (⨂[k] (_ : Fin X.len), A)) →ₗ[k] (M ⊗[k] (⨂[k] (_ : Fin Y.len), A)) :=
  TensorProduct.lift
    { toFun := fun m => PiTensorProduct.lift
        { toFun := fun a =>
            evalFiberM m a (fiberLabeledList f.val 0) ⊗ₜ[k]
              (⨂ₜ[k] i : Fin Y.len, signedListProd a (toTailList (fiberLabeledList f.val i.succ)))
          map_update_add' := fun {dec} a j₀ x y => by
            have hdec : dec = instDecidableEqFin _ := Subsingleton.elim dec _
            subst hdec
            set i₀ := f.val.toFun j₀.succ
            by_cases hi0 : i₀ = 0
            · have hm0 : j₀.succ ∈ (fiberLabeledList f.val 0).map Prod.fst :=
                (mem_fiberLabeledList_fst_iff f.val 0 j₀.succ).mpr hi0
              have hb (i : Fin Y.len) (z : A) :
                  signedListProd (Function.update a j₀ z)
                      (toTailList (fiberLabeledList f.val i.succ)) =
                    signedListProd a (toTailList (fiberLabeledList f.val i.succ)) := by
                refine signedListProd_update_not_mem a ?_ z
                rw [mem_toTailList_fst_iff]
                intro hmem
                exact Fin.succ_ne_zero i
                  (((mem_fiberLabeledList_fst_iff f.val i.succ j₀.succ).mp hmem).symm.trans hi0)
              have hadd := evalFiberM_update_add m a (zero_mem_base_fiber f)
                (fiberLabeledList_nodup_fst f.val 0) j₀ hm0 x y
              simp only [hb]; rw [hadd, TensorProduct.add_tmul]
            · obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin Y.len, r₀.succ = i₀ :=
                ⟨i₀.pred hi0, Fin.succ_pred i₀ hi0⟩
              have hev (z : A) :
                  evalFiberM m (Function.update a j₀ z) (fiberLabeledList f.val 0) =
                    evalFiberM m a (fiberLabeledList f.val 0) := by
                obtain ⟨heq, _, _⟩ :=
                  splitOnZero_spec (zero_mem_base_fiber f) (fiberLabeledList_nodup_fst f.val 0)
                have hjnot : j₀.succ ∉ (fiberLabeledList f.val 0).map Prod.fst :=
                  fun h => hi0 ((mem_fiberLabeledList_fst_iff f.val 0 j₀.succ).mp h)
                have hnot12 (lpart : List (Fin (X.len + 1) × Bool))
                    (hsub : ∀ p ∈ lpart, p ∈ fiberLabeledList f.val 0) :
                    j₀ ∉ (toTailList lpart).map Prod.fst := by
                  rw [mem_toTailList_fst_iff]; intro hmem
                  rw [List.mem_map] at hmem; obtain ⟨p, hp, hp1⟩ := hmem
                  exact hjnot (hp1 ▸ List.mem_map_of_mem (hsub p hp))
                have h1 : j₀ ∉ (toTailList (splitOnZero (fiberLabeledList f.val 0)).1).map
                    Prod.fst :=
                  hnot12 _ fun p hp => by rw [heq]; exact List.mem_append_left _ hp
                have h2 : j₀ ∉ (toTailList (splitOnZero (fiberLabeledList f.val 0)).2.2).map
                    Prod.fst :=
                  hnot12 _ fun p hp => by
                    rw [heq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hp)
                dsimp only [evalFiberM]
                rw [signedListProd_update_not_mem a h1, signedListProd_update_not_mem a h2]
              have hmem : j₀ ∈ (toTailList (fiberLabeledList f.val r₀.succ)).map Prod.fst := by
                rw [mem_toTailList_fst_iff]
                exact (mem_fiberLabeledList_fst_iff f.val r₀.succ j₀.succ).mpr hr₀.symm
              have hnd : ((toTailList (fiberLabeledList f.val r₀.succ)).map Prod.fst).Nodup :=
                nodup_toTailList_fst (fiberLabeledList_nodup_fst f.val r₀.succ)
              have hadd := signedListProd_update_add a hnd j₀ x y hmem
              have hfun (z : A) :
                  (fun i : Fin Y.len => signedListProd (Function.update a j₀ z)
                      (toTailList (fiberLabeledList f.val i.succ))) =
                    Function.update (fun i : Fin Y.len =>
                        signedListProd a (toTailList (fiberLabeledList f.val i.succ))) r₀
                      (signedListProd (Function.update a j₀ z)
                        (toTailList (fiberLabeledList f.val r₀.succ))) := by
                ext i; by_cases hi : i = r₀
                · subst hi; simp
                · simp only [Function.update_of_ne hi]
                  refine signedListProd_update_not_mem a ?_ z
                  rw [mem_toTailList_fst_iff]
                  intro hmem'
                  have heq := (mem_fiberLabeledList_fst_iff f.val i.succ j₀.succ).mp hmem'
                  exact hi (Fin.succ_inj.mp (heq.symm.trans hr₀.symm))
              rw [hev, hev, hev, hfun, hfun, hfun, hadd,
                (PiTensorProduct.tprod k).map_update_add, TensorProduct.tmul_add]
          map_update_smul' := fun {dec} a j₀ c x => by
            have hdec : dec = instDecidableEqFin _ := Subsingleton.elim dec _
            subst hdec
            set i₀ := f.val.toFun j₀.succ
            by_cases hi0 : i₀ = 0
            · have hm0 : j₀.succ ∈ (fiberLabeledList f.val 0).map Prod.fst :=
                (mem_fiberLabeledList_fst_iff f.val 0 j₀.succ).mpr hi0
              have hb (i : Fin Y.len) (z : A) :
                  signedListProd (Function.update a j₀ z)
                      (toTailList (fiberLabeledList f.val i.succ)) =
                    signedListProd a (toTailList (fiberLabeledList f.val i.succ)) := by
                refine signedListProd_update_not_mem a ?_ z
                rw [mem_toTailList_fst_iff]
                intro hmem
                exact Fin.succ_ne_zero i
                  (((mem_fiberLabeledList_fst_iff f.val i.succ j₀.succ).mp hmem).symm.trans hi0)
              have hsmul := evalFiberM_update_smul m a (zero_mem_base_fiber f)
                (fiberLabeledList_nodup_fst f.val 0) j₀ hm0 c x
              simp only [hb]; rw [hsmul, TensorProduct.smul_tmul', RingHom.id_apply]
            · obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin Y.len, r₀.succ = i₀ :=
                ⟨i₀.pred hi0, Fin.succ_pred i₀ hi0⟩
              have hev (z : A) :
                  evalFiberM m (Function.update a j₀ z) (fiberLabeledList f.val 0) =
                    evalFiberM m a (fiberLabeledList f.val 0) := by
                obtain ⟨heq, _, _⟩ :=
                  splitOnZero_spec (zero_mem_base_fiber f) (fiberLabeledList_nodup_fst f.val 0)
                have hjnot : j₀.succ ∉ (fiberLabeledList f.val 0).map Prod.fst :=
                  fun h => hi0 ((mem_fiberLabeledList_fst_iff f.val 0 j₀.succ).mp h)
                have hnot12 (lpart : List (Fin (X.len + 1) × Bool))
                    (hsub : ∀ p ∈ lpart, p ∈ fiberLabeledList f.val 0) :
                    j₀ ∉ (toTailList lpart).map Prod.fst := by
                  rw [mem_toTailList_fst_iff]; intro hmem
                  rw [List.mem_map] at hmem; obtain ⟨p, hp, hp1⟩ := hmem
                  exact hjnot (hp1 ▸ List.mem_map_of_mem (hsub p hp))
                have h1 : j₀ ∉ (toTailList (splitOnZero (fiberLabeledList f.val 0)).1).map
                    Prod.fst :=
                  hnot12 _ fun p hp => by rw [heq]; exact List.mem_append_left _ hp
                have h2 : j₀ ∉ (toTailList (splitOnZero (fiberLabeledList f.val 0)).2.2).map
                    Prod.fst :=
                  hnot12 _ fun p hp => by
                    rw [heq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hp)
                dsimp only [evalFiberM]
                rw [signedListProd_update_not_mem a h1, signedListProd_update_not_mem a h2]
              have hmem : j₀ ∈ (toTailList (fiberLabeledList f.val r₀.succ)).map Prod.fst := by
                rw [mem_toTailList_fst_iff]
                exact (mem_fiberLabeledList_fst_iff f.val r₀.succ j₀.succ).mpr hr₀.symm
              have hnd : ((toTailList (fiberLabeledList f.val r₀.succ)).map Prod.fst).Nodup :=
                nodup_toTailList_fst (fiberLabeledList_nodup_fst f.val r₀.succ)
              have hsmul := signedListProd_update_smul a hnd j₀ c x hmem
              have hfun (z : A) :
                  (fun i : Fin Y.len => signedListProd (Function.update a j₀ z)
                      (toTailList (fiberLabeledList f.val i.succ))) =
                    Function.update (fun i : Fin Y.len =>
                        signedListProd a (toTailList (fiberLabeledList f.val i.succ))) r₀
                      (signedListProd (Function.update a j₀ z)
                        (toTailList (fiberLabeledList f.val r₀.succ))) := by
                ext i; by_cases hi : i = r₀
                · subst hi; simp
                · simp only [Function.update_of_ne hi]
                  refine signedListProd_update_not_mem a ?_ z
                  rw [mem_toTailList_fst_iff]
                  intro hmem'
                  have heq := (mem_fiberLabeledList_fst_iff f.val i.succ j₀.succ).mp hmem'
                  exact hi (Fin.succ_inj.mp (heq.symm.trans hr₀.symm))
              rw [hev, hev, hfun, hfun, hsmul,
                (PiTensorProduct.tprod k).map_update_smul, TensorProduct.tmul_smul] }
      map_add' := fun m₁ m₂ => by
        apply PiTensorProduct.ext; ext a
        simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.lift.tprod,
          MultilinearMap.coe_mk, LinearMap.add_apply]
        have hadd : evalFiberM (m₁ + m₂) a (fiberLabeledList f.val 0) =
            evalFiberM m₁ a (fiberLabeledList f.val 0) +
              evalFiberM m₂ a (fiberLabeledList f.val 0) := by
          dsimp only [evalFiberM]
          cases (splitOnZero (fiberLabeledList f.val 0)).2.1 <;>
            simp [star_add, smul_add]
        rw [hadd, TensorProduct.add_tmul]
      map_smul' := fun c m => by
        apply PiTensorProduct.ext; ext a
        simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.lift.tprod,
          MultilinearMap.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
        have hsmul : evalFiberM (c • m) a (fiberLabeledList f.val 0) =
            c • evalFiberM m a (fiberLabeledList f.val 0) := by
          dsimp only [evalFiberM]
          cases (splitOnZero (fiberLabeledList f.val 0)).2.1
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [← smul_k_comm_A_op, ← smul_k_comm_A]
          · simp only [↓reduceIte]
            rw [InvolutiveBimodule.star_k_smul A, ← smul_k_comm_A_op, ← smul_k_comm_A]
        rw [hsmul, TensorProduct.smul_tmul'] }

/-- **Reflexive bar construction on `IΓ(as)`** (`R(A, M) : IΓ(as) ⥤ Mod_k`). -/
@[expose] noncomputable def reflexiveBar (k A M : Type w) [CommRing k] [Ring A] [Algebra k A]
    [StarRing A] [InvolutiveAlgebra k A] [AddCommGroup M] [Module k M] [Module A M]
    [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
    [StarAddMonoid M] [InvolutiveBimodule A M] :
    BasedInvolutiveNonCommSetCat ⥤ ModuleCat.{w} k where
  obj X := ModuleCat.of k (M ⊗[k] (⨂[k] (_ : Fin X.len), A))
  map f := ModuleCat.ofHom (reflexiveBarHom k A M f)
  map_id X := by
    apply ModuleCat.hom_ext; apply tensor_pi_hom_ext; intro m a
    change reflexiveBarHom k A M (𝟙 X) (m ⊗ₜ[k] (⨂ₜ[k] i, a i)) = m ⊗ₜ[k] (⨂ₜ[k] i, a i)
    simp only [reflexiveBarHom, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
      PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
    have h0 : evalFiberM m a (fiberLabeledList (𝟙 (InvolutiveNonCommSetCat.mk X.len)) 0) = m := by
      rw [fiberLabeledList_id]
      simp [evalFiberM, splitOnZero, toTailList, signedListProd]
    have hi : (fun i : Fin X.len =>
        signedListProd a (toTailList
          (fiberLabeledList (𝟙 (InvolutiveNonCommSetCat.mk X.len)) i.succ))) = a := by
      ext i
      rw [fiberLabeledList_id]
      simp [toTailList, signedListProd]
    change evalFiberM m a (fiberLabeledList (𝟙 (InvolutiveNonCommSetCat.mk X.len)) 0) ⊗ₜ[k]
        (⨂ₜ[k] i : Fin X.len, signedListProd a (toTailList
          (fiberLabeledList (𝟙 (InvolutiveNonCommSetCat.mk X.len)) i.succ))) = _
    rw [h0, hi]
  map_comp {X Y Z} f g := by
    apply ModuleCat.hom_ext; apply tensor_pi_hom_ext; intro m a
    change reflexiveBarHom k A M (f ≫ g) (m ⊗ₜ[k] (⨂ₜ[k] i, a i)) =
      reflexiveBarHom k A M g (reflexiveBarHom k A M f (m ⊗ₜ[k] (⨂ₜ[k] i, a i)))
    simp only [reflexiveBarHom, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
      PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
    congr 1
    · exact evalFiberM_comp f g m a
    · congr 1; ext i
      have h0 : (0 : Fin (Y.len + 1)) ∉ (fiberLabeledList g.val i.succ).map Prod.fst :=
        tail_not_zero_mem g i
      simp only [BasedInvolutiveNonCommSetCat.comp_val, fiberLabeledList_comp]
      exact signedListProd_toTailList_flatMap f a _ h0

theorem reflexiveBar_map_tmul (k A M : Type w) [CommRing k] [Ring A] [Algebra k A]
    [StarRing A] [InvolutiveAlgebra k A] [AddCommGroup M] [Module k M] [Module A M]
    [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
    [StarAddMonoid M] [InvolutiveBimodule A M] {X Y : BasedInvolutiveNonCommSetCat}
    (f : X ⟶ Y) (m : M) (a : Fin X.len → A) :
    (reflexiveBar k A M).map f (m ⊗ₜ[k] (⨂ₜ[k] i, a i)) =
      evalFiberM m a (fiberLabeledList f.val 0) ⊗ₜ[k]
        (⨂ₜ[k] i : Fin Y.len, signedListProd a (toTailList (fiberLabeledList f.val i.succ))) := by
  dsimp only [reflexiveBar]
  change (reflexiveBarHom k A M f) (m ⊗ₜ[k] (⨂ₜ[k] i, a i)) = _
  dsimp only [reflexiveBarHom]; simp

private lemma signedListProd_toTailList_eq {A : Type*} [Ring A] [StarRing A] {n : ℕ}
    (m : A) (a : Fin n → A) (l : List (Fin (n + 1) × Bool))
    (h0 : (0 : Fin (n + 1)) ∉ l.map Prod.fst) :
    signedListProd a (toTailList l) = signedListProd (Fin.cases m a) l := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨j, s⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h0
    have hj : j ≠ 0 := Ne.symm h0.1
    rw [toTailList_cons_ne hj, signedListProd_cons, signedListProd_cons, ih h0.2]
    congr 1
    have hc : Fin.cases m a j = a (j.pred hj) := by
      conv_lhs => rw [← Fin.succ_pred j hj]
      rfl
    rw [hc]

private lemma evalFiberM_self_eq {A : Type*} [Ring A] [StarRing A] {n : ℕ}
    (m : A) (a : Fin n → A) {l : List (Fin (n + 1) × Bool)}
    (h0 : (0 : Fin (n + 1)) ∈ l.map Prod.fst) (hnodup : (l.map Prod.fst).Nodup) :
    evalFiberM m a l = signedListProd (Fin.cases m a) l := by
  obtain ⟨heq, h1, h2⟩ := splitOnZero_spec h0 hnodup
  conv_rhs => rw [heq]
  rw [signedListProd_append, signedListProd_cons]
  dsimp only [evalFiberM]
  rw [signedListProd_toTailList_eq m a _ h1, signedListProd_toTailList_eq m a _ h2]
  change signedListProd (Fin.cases m a) (splitOnZero l).1 *
      ((if (splitOnZero l).2.1 then star m else m) *
        signedListProd (Fin.cases m a) (splitOnZero l).2.2) = _
  cases (splitOnZero l).2.1 <;> simp

/-- For `M = A`, `R(A, A)` is naturally isomorphic to the restriction of
`H_A` along `IΓ(as) ⥤ IF(as)`. -/
noncomputable def reflexiveBar_self_iso (k A : Type w) [CommRing k] [Ring A] [Algebra k A]
    [StarRing A] [InvolutiveAlgebra k A] :
    reflexiveBar k A A ≅ BasedInvolutiveNonCommSetCat.basedToInvolutive ⋙
      hyperoctahedralBarIFas k A :=
  NatIso.ofComponents
    (fun X => (LinearEquiv.toModuleIso (tensorConsEquiv k A X.len) :
      (reflexiveBar k A A).obj X ≅
        (BasedInvolutiveNonCommSetCat.basedToInvolutive ⋙ hyperoctahedralBarIFas k A).obj X))
    (fun {X Y} f => by
      apply ModuleCat.hom_ext; apply tensor_pi_hom_ext; intro m a
      change tensorConsEquiv k A Y.len ((reflexiveBar k A A).map f (m ⊗ₜ[k] (⨂ₜ[k] i, a i))) =
        (hyperoctahedralBarIFas k A).map f.val
          (tensorConsEquiv k A X.len (m ⊗ₜ[k] (⨂ₜ[k] i, a i)))
      rw [reflexiveBar_map_tmul, tensorConsEquiv_tmul, tensorConsEquiv_tmul,
        hyperoctahedralBarIFas_map_tprod]
      congr 1; ext i; cases i using Fin.cases with
      | zero =>
        simp only [Fin.cases_zero]
        exact evalFiberM_self_eq m a (zero_mem_base_fiber f) (fiberLabeledList_nodup_fst f.val 0)
      | succ i' =>
        simp only [Fin.cases_succ]
        exact signedListProd_toTailList_eq m a _ (tail_not_zero_mem f i'))

end ReflexiveBar

end Papers.arxiv_2401_12884

