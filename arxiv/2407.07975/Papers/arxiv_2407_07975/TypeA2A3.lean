module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Nicolaides, Peter Rowley, "The
   Bruhat Order of a Finite Coxeter Group and Elnitsky Tilings", arXiv:2407.07975,
   https://arxiv.org/abs/2407.07975v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07975.ParabolicEmbedding

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Section 4.2 Example: Reducible Type $A_2 \times A_3$ and Elnitsky Tilings of the 24-gon

Formalizes Section 4.2 (`\subsection{Tilings of finite reducible Coxeter groups}`) of Robert
Nicolaides and Peter Rowley, *The Bruhat Order of a Finite Coxeter Group and Elnitsky Tilings*
(`arXiv:2407.07975v1`):

1. Direct-product Coxeter system `coxeterSystemA2xA3` for `W = A₂ × A₃` on
   `Equiv.Perm (Fin 3) × Equiv.Perm (Fin 4)` via `CoxeterSystem.ofExchange`.
2. Core-free parabolic subgroup `W_J = ⟨s₁, s₃, s₄⟩` of index `12`, its `12` minimal right coset
   representatives `a2a3CosetRep` (`ʲW`), and the `3 × 4` product grid (Figure 5).
3. Bruhat-refining linear order `a2a3LinearOrder` on `ʲW`, strong E-embedding `a2a3Embed`
   (Theorem 1.6), and exact evaluation of `φ_≪^J` on `s₁..s₅`.
4. Reducedness of `s₁ s₂ s₃ s₄ s₅ s₄ s₃ s₄` (length `8`) and its Elnitsky tiling of the `24`-gon
   (Figure 6).
-/

public section

namespace Papers.arxiv_2407_07975

open TauCeti

/-! ### Direct-Product Coxeter Systems and $W = A_2 \times A_3$ -/

section DirectProduct

private def prodLeftOpt {B B₁ B₂ : Type*} (e : B ≃ B₁ ⊕ B₂) (i : B) : Option B₁ :=
  match e i with | .inl a => some a | .inr _ => none

private def prodRightOpt {B B₁ B₂ : Type*} (e : B ≃ B₁ ⊕ B₂) (i : B) : Option B₂ :=
  match e i with | .inl _ => none | .inr b => some b

private theorem length_eq_prodWord_add {B B₁ B₂ : Type*} (e : B ≃ B₁ ⊕ B₂) (ω : List B) :
    ω.length = (ω.filterMap (prodLeftOpt e)).length + (ω.filterMap (prodRightOpt e)).length := by
  induction ω with
  | nil => rfl
  | cons i t ih => cases h : e i <;> simp [prodLeftOpt, prodRightOpt, h] at ih ⊢ <;> omega

private theorem exists_eraseIdx_filterMap {α β γ : Type*} (f : α → Option β) (g : α → Option γ)
    (hfg : ∀ x, (f x = none ∧ ∃ c, g x = some c) ∨ (∃ b, f x = some b ∧ g x = none)) :
    ∀ {ω : List α} {k : ℕ}, k < (ω.filterMap f).length →
      ∃ j < ω.length, (ω.eraseIdx j).filterMap f = (ω.filterMap f).eraseIdx k ∧
        (ω.eraseIdx j).filterMap g = ω.filterMap g
  | [], _, hk => by simp at hk
  | x :: t, k, hk => by
    rcases hfg x with ⟨hfx, _, hgx⟩ | ⟨_, hfx, hgx⟩
    · simp only [List.filterMap_cons, hfx] at hk
      obtain ⟨j, hj, hjf, hjg⟩ := exists_eraseIdx_filterMap f g hfg hk
      exact ⟨j + 1, Nat.succ_lt_succ hj, by simp [List.eraseIdx_cons_succ, hfx, hjf],
        by simp [List.eraseIdx_cons_succ, hgx, hjg]⟩
    · cases k with
      | zero => exact ⟨0, Nat.succ_pos _, by simp [hfx], by simp [hgx]⟩
      | succ k =>
        simp only [List.filterMap_cons, hfx, List.length_cons] at hk
        obtain ⟨j, hj, hjf, hjg⟩ := exists_eraseIdx_filterMap f g hfg (Nat.lt_of_succ_lt_succ hk)
        exact ⟨j + 1, Nat.succ_lt_succ hj, by simp [List.eraseIdx_cons_succ, hfx, hjf],
          by simp [List.eraseIdx_cons_succ, hgx, hjg]⟩

section ProdSystem

variable {B₁ B₂ B W₁ W₂ : Type*} [Group W₁] [Group W₂]
  {M₁ : CoxeterMatrix B₁} {M₂ : CoxeterMatrix B₂} {M : CoxeterMatrix B}
  (cs₁ : CoxeterSystem M₁ W₁) (cs₂ : CoxeterSystem M₂ W₂) (e : B ≃ B₁ ⊕ B₂)
  (hL : ∀ a b, M (e.symm (.inl a)) (e.symm (.inl b)) = M₁ a b)
  (hR : ∀ a b, M (e.symm (.inr a)) (e.symm (.inr b)) = M₂ a b)
  (hLR : ∀ a b, M (e.symm (.inl a)) (e.symm (.inr b)) = 2)
include cs₁ cs₂ e hL hR hLR

private def prodGenFun (i : B) : W₁ × W₂ :=
  match e i with | .inl a => (cs₁.simple a, 1) | .inr b => (1, cs₂.simple b)

private theorem orderOf_prodGenFun (i j : B) :
    orderOf (prodGenFun cs₁ cs₂ e i * prodGenFun cs₁ cs₂ e j) = M i j := by
  have oL : ∀ x : W₁, orderOf (x, (1 : W₂)) = orderOf x :=
    fun x ↦ orderOf_eq_orderOf_iff.mpr fun _ ↦ by simp [Prod.ext_iff]
  have oR : ∀ y : W₂, orderOf ((1 : W₁), y) = orderOf y :=
    fun y ↦ orderOf_eq_orderOf_iff.mpr fun _ ↦ by simp [Prod.ext_iff]
  have hi0 := (e.symm_apply_apply i).symm; have hj0 := (e.symm_apply_apply j).symm
  cases hi : e i <;> cases hj : e j <;> rw [hi] at hi0 <;> rw [hj] at hj0
  · simp only [prodGenFun, hi, hj, Prod.mk_mul_mk, mul_one, oL]
    rw [hi0, hj0, hL]; exact cs₁.orderOf_simple_mul_simple _ _
  · simp only [prodGenFun, hi, hj, Prod.mk_mul_mk, mul_one, one_mul]; rw [hi0, hj0, hLR]
    exact orderOf_eq_prime (by ext <;> simp) fun h ↦ cs₁.simple_ne_one _ (congrArg Prod.fst h)
  · simp only [prodGenFun, hi, hj, Prod.mk_mul_mk, mul_one, one_mul]
    rw [hi0, hj0, M.symmetric, hLR]
    exact orderOf_eq_prime (by ext <;> simp) fun h ↦ cs₂.simple_ne_one _ (congrArg Prod.snd h)
  · simp only [prodGenFun, hi, hj, Prod.mk_mul_mk, one_mul, oR]
    rw [hi0, hj0, hR]; exact cs₂.orderOf_simple_mul_simple _ _

private noncomputable def prodLiftHom : M.Group →* W₁ × W₂ :=
  M.toCoxeterSystem.lift ⟨prodGenFun cs₁ cs₂ e, fun i j ↦ by
    rw [← orderOf_prodGenFun cs₁ cs₂ e hL hR hLR i j, pow_orderOf_eq_one]⟩

private theorem prodLiftHom_simple (i : B) :
    prodLiftHom cs₁ cs₂ e hL hR hLR (M.toCoxeterSystem.simple i) = prodGenFun cs₁ cs₂ e i :=
  CoxeterSystem.lift_apply_simple M.toCoxeterSystem _ i

private theorem prodLiftHom_wordProd (ω : List B) :
    prodLiftHom cs₁ cs₂ e hL hR hLR (M.toCoxeterSystem.wordProd ω) =
      (cs₁.wordProd (ω.filterMap (prodLeftOpt e)),
       cs₂.wordProd (ω.filterMap (prodRightOpt e))) := by
  induction ω with
  | nil => rw [CoxeterSystem.wordProd_nil, map_one]; rfl
  | cons i t ih =>
    rw [CoxeterSystem.wordProd_cons, map_mul, prodLiftHom_simple, ih]
    cases hi : e i <;>
      simp [prodGenFun, prodLeftOpt, prodRightOpt, hi, CoxeterSystem.wordProd_cons]

private theorem isLeast_prodLength (p : W₁ × W₂) :
    IsLeast {n | ∃ ω : List B, prodLiftHom cs₁ cs₂ e hL hR hLR (M.toCoxeterSystem.wordProd ω) =
      p ∧ ω.length = n} (cs₁.length p.1 + cs₂.length p.2) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨ω₁, hω₁, hp₁⟩ := cs₁.exists_isReduced p.1
    obtain ⟨ω₂, hω₂, hp₂⟩ := cs₂.exists_isReduced p.2
    refine ⟨ω₁.map (e.symm ∘ Sum.inl) ++ ω₂.map (e.symm ∘ Sum.inr), ?_, ?_⟩
    · simp [prodLiftHom_wordProd, prodLeftOpt, prodRightOpt, List.filterMap_append,
        Function.comp_def, ← hp₁, ← hp₂]
    · rw [List.length_append, List.length_map, List.length_map, ← hω₁.eq, ← hω₂.eq, ← hp₁, ← hp₂]
  · rintro n ⟨ω, hω, rfl⟩; rw [prodLiftHom_wordProd] at hω
    have h1 : cs₁.length p.1 ≤ (ω.filterMap (prodLeftOpt e)).length := by
      rw [← congrArg Prod.fst hω]; exact cs₁.length_wordProd_le _
    have h2 : cs₂.length p.2 ≤ (ω.filterMap (prodRightOpt e)).length := by
      rw [← congrArg Prod.snd hω]; exact cs₂.length_wordProd_le _
    rw [length_eq_prodWord_add e ω]; omega

private theorem exchange_prodLiftHom (ω : List B) (i : B)
    (hω : let φ := prodLiftHom cs₁ cs₂ e hL hR hLR;
      cs₁.length (φ (M.toCoxeterSystem.wordProd ω)).1 +
        cs₂.length (φ (M.toCoxeterSystem.wordProd ω)).2 = ω.length)
    (hle : let φ := prodLiftHom cs₁ cs₂ e hL hR hLR;
      cs₁.length (φ (M.toCoxeterSystem.wordProd ω * M.toCoxeterSystem.simple i)).1 +
        cs₂.length (φ (M.toCoxeterSystem.wordProd ω * M.toCoxeterSystem.simple i)).2 ≤
      ω.length) :
    ∃ j < ω.length,
      prodLiftHom cs₁ cs₂ e hL hR hLR (M.toCoxeterSystem.wordProd (ω.eraseIdx j)) =
      prodLiftHom cs₁ cs₂ e hL hR hLR
        (M.toCoxeterSystem.wordProd ω * M.toCoxeterSystem.simple i) := by
  dsimp only at hω hle; rw [prodLiftHom_wordProd] at hω; dsimp only at hω
  rw [map_mul, prodLiftHom_wordProd, prodLiftHom_simple] at hle ⊢
  have hlen := length_eq_prodWord_add e ω
  have hL_le := cs₁.length_wordProd_le (ω.filterMap (prodLeftOpt e))
  have hR_le := cs₂.length_wordProd_le (ω.filterMap (prodRightOpt e))
  have hredL : cs₁.IsReduced (ω.filterMap (prodLeftOpt e)) := by
    rw [CoxeterSystem.IsReduced]; omega
  have hredR : cs₂.IsReduced (ω.filterMap (prodRightOpt e)) := by
    rw [CoxeterSystem.IsReduced]; omega
  cases hi : e i with
  | inl a =>
    simp only [prodGenFun, hi, Prod.mk_mul_mk, mul_one] at hle ⊢
    have hne := cs₁.length_mul_simple_ne (cs₁.wordProd (ω.filterMap (prodLeftOpt e))) a
    have hdesc : cs₁.IsRightDescent (cs₁.wordProd (ω.filterMap (prodLeftOpt e))) a := by
      rw [CoxeterSystem.IsRightDescent]; omega
    obtain ⟨k, hk, hke, -⟩ := cs₁.exchangeCondition_right hredL hdesc
    obtain ⟨j, hj, hLj, hRj⟩ := exists_eraseIdx_filterMap (prodLeftOpt e) (prodRightOpt e)
      (fun x ↦ by cases hx : e x with
        | inl u => exact Or.inr ⟨u, by simp [prodLeftOpt, hx], by simp [prodRightOpt, hx]⟩
        | inr v => exact Or.inl ⟨by simp [prodLeftOpt, hx], v, by simp [prodRightOpt, hx]⟩) hk
    exact ⟨j, hj, by rw [prodLiftHom_wordProd, hLj, hRj, hke]⟩
  | inr b =>
    simp only [prodGenFun, hi, Prod.mk_mul_mk, mul_one] at hle ⊢
    have hne := cs₂.length_mul_simple_ne (cs₂.wordProd (ω.filterMap (prodRightOpt e))) b
    have hdesc : cs₂.IsRightDescent (cs₂.wordProd (ω.filterMap (prodRightOpt e))) b := by
      rw [CoxeterSystem.IsRightDescent]; omega
    obtain ⟨k, hk, hke, -⟩ := cs₂.exchangeCondition_right hredR hdesc
    obtain ⟨j, hj, hRj, hLj⟩ := exists_eraseIdx_filterMap (prodRightOpt e) (prodLeftOpt e)
      (fun x ↦ by cases hx : e x with
        | inl u => exact Or.inl ⟨by simp [prodRightOpt, hx], u, by simp [prodLeftOpt, hx]⟩
        | inr v => exact Or.inr ⟨v, by simp [prodRightOpt, hx], by simp [prodLeftOpt, hx]⟩) hk
    exact ⟨j, hj, by rw [prodLiftHom_wordProd, hLj, hRj, hke]⟩

private noncomputable def prodCoxeterSystem : CoxeterSystem M (W₁ × W₂) :=
  M.toCoxeterSystem.ofExchange (prodLiftHom cs₁ cs₂ e hL hR hLR)
    (fun p ↦ cs₁.length p.1 + cs₂.length p.2)
    (fun i j ↦ by
      rw [prodLiftHom_simple, prodLiftHom_simple]
      exact orderOf_prodGenFun cs₁ cs₂ e hL hR hLR i j)
    (isLeast_prodLength cs₁ cs₂ e hL hR hLR)
    (exchange_prodLiftHom cs₁ cs₂ e hL hR hLR)

private theorem prodCoxeterSystem_isLeftDescent_iff (p : W₁ × W₂) (i : B) :
    (prodCoxeterSystem cs₁ cs₂ e hL hR hLR).IsLeftDescent p i ↔
      match e i with | .inl a => cs₁.IsLeftDescent p.1 a | .inr b => cs₂.IsLeftDescent p.2 b := by
  rw [CoxeterSystem.isLeftDescent_iff]; dsimp only [prodCoxeterSystem]
  rw [CoxeterSystem.ofExchange_simple, prodLiftHom_simple,
    CoxeterSystem.length_ofExchange, CoxeterSystem.length_ofExchange]
  cases hi : e i <;> simp [prodGenFun, hi, CoxeterSystem.isLeftDescent_iff] <;> omega

private theorem prodCoxeterSystem_bruhatLE_iff (p q : W₁ × W₂) :
    (prodCoxeterSystem cs₁ cs₂ e hL hR hLR).BruhatLE p q ↔
      cs₁.BruhatLE p.1 q.1 ∧ cs₂.BruhatLE p.2 q.2 := by
  let cs := prodCoxeterSystem cs₁ cs₂ e hL hR hLR
  obtain ⟨ω₁, hω₁, hq₁⟩ := cs₁.exists_isReduced q.1
  obtain ⟨ω₂, hω₂, hq₂⟩ := cs₂.exists_isReduced q.2
  have hω_eval : ∀ σ₁ σ₂,
      cs.wordProd (σ₁.map (e.symm ∘ Sum.inl) ++ σ₂.map (e.symm ∘ Sum.inr)) =
        (cs₁.wordProd σ₁, cs₂.wordProd σ₂) := fun σ₁ σ₂ ↦ by
    dsimp only [cs, prodCoxeterSystem]
    rw [CoxeterSystem.ofExchange_wordProd, prodLiftHom_wordProd]
    simp [prodLeftOpt, prodRightOpt, List.filterMap_append, Function.comp_def]
  have hω_prod : cs.wordProd (ω₁.map (e.symm ∘ Sum.inl) ++ ω₂.map (e.symm ∘ Sum.inr)) = q := by
    rw [hω_eval, ← hq₁, ← hq₂]
  have hω_red : cs.IsReduced (ω₁.map (e.symm ∘ Sum.inl) ++ ω₂.map (e.symm ∘ Sum.inr)) := by
    rw [CoxeterSystem.IsReduced, hω_prod]; dsimp only [cs, prodCoxeterSystem]
    rw [CoxeterSystem.length_ofExchange, List.length_append, List.length_map, List.length_map,
      ← hω₁.eq, ← hω₂.eq, ← hq₁, ← hq₂]
  nth_rw 1 [← hω_prod]
  rw [cs.bruhatLE_iff_exists_sublist_wordProd_eq hω_red, hq₁, hq₂,
    cs₁.bruhatLE_iff_exists_sublist_wordProd_eq hω₁,
    cs₂.bruhatLE_iff_exists_sublist_wordProd_eq hω₂]
  constructor
  · rintro ⟨σ, hσ, hσp⟩
    obtain ⟨σ₁', σ₂', rfl, hσ₁', hσ₂'⟩ := List.sublist_append_iff.mp hσ
    obtain ⟨σ₁, hσ₁, rfl⟩ := List.sublist_map_iff.mp hσ₁'
    obtain ⟨σ₂, hσ₂, rfl⟩ := List.sublist_map_iff.mp hσ₂'
    rw [hω_eval] at hσp
    exact ⟨⟨σ₁, hσ₁, congrArg Prod.fst hσp⟩, ⟨σ₂, hσ₂, congrArg Prod.snd hσp⟩⟩
  · rintro ⟨⟨σ₁, hσ₁, hσ₁p⟩, ⟨σ₂, hσ₂, hσ₂p⟩⟩
    exact ⟨_, (hσ₁.map _).append (hσ₂.map _), by rw [hω_eval, hσ₁p, hσ₂p]⟩

end ProdSystem

/-- The Coxeter matrix of type `A₂ × A₃` on `Fin 5`: `0 - 1` (`s₁ - s₂`) and `2 - 3 - 4`
(`s₃ - s₄ - s₅`) have entry `3`, diagonal entries are `1`, and all other off-diagonal pairs
commute (entry `2`). -/
def coxeterMatrixA2xA3 : CoxeterMatrix (Fin 5) where
  M := Matrix.of fun i j : Fin 5 ↦
    if i = j then 1
    else if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
        (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) ∨
        (i.val = 3 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 3) then 3
    else 2
  isSymm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  diagonal i := by fin_cases i <;> decide
  off_diagonal i j hij := by fin_cases i <;> fin_cases j <;> simp_all

private def a2a3IdxEquiv : Fin 5 ≃ Fin (3 - 1) ⊕ Fin (4 - 1) where
  toFun i := if h : i.val < 2 then .inl ⟨i.val, h⟩ else .inr ⟨i.val - 2, by omega⟩
  invFun | .inl a => ⟨a.val, by omega⟩ | .inr b => ⟨b.val + 2, by omega⟩
  left_inv i := by
    by_cases h : i.val < 2
    · exact Fin.ext (by simp [h])
    · exact Fin.ext (by simp [h]; omega)
  right_inv x := by cases x with | inl a => simp [a.isLt] | inr b => simp

/-- The canonical direct-product Coxeter system for `W = A₂ × A₃` on
`Equiv.Perm (Fin 3) × Equiv.Perm (Fin 4)`. -/
noncomputable def coxeterSystemA2xA3 :
    CoxeterSystem coxeterMatrixA2xA3 (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 4)) :=
  prodCoxeterSystem (permCoxeterSystem 3) (permCoxeterSystem 4) a2a3IdxEquiv
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide)

/-- Explicit adjacent-transposition formulas for the `5` simple reflections of `A₂ × A₃`. -/
def a2a3SimplePerm : Fin 5 → Equiv.Perm (Fin 3) × Equiv.Perm (Fin 4)
  | 0 => (Equiv.swap 0 1, 1)
  | 1 => (Equiv.swap 1 2, 1)
  | 2 => (1, Equiv.swap 0 1)
  | 3 => (1, Equiv.swap 1 2)
  | 4 => (1, Equiv.swap 2 3)

/-- Explicit evaluation of the simple reflections of `coxeterSystemA2xA3` as adjacent
transpositions in `Equiv.Perm (Fin 3) × Equiv.Perm (Fin 4)`. -/
@[simp]
theorem coxeterSystemA2xA3_simple (i : Fin 5) :
    coxeterSystemA2xA3.simple i = a2a3SimplePerm i := by
  rw [coxeterSystemA2xA3, prodCoxeterSystem, CoxeterSystem.ofExchange_simple, prodLiftHom_simple]
  fin_cases i <;>
    (dsimp [prodGenFun, a2a3IdxEquiv, a2a3SimplePerm]
     rw [permCoxeterSystem_simple, BraidGroup.transposition_eq_swap_castSucc_succ]; decide)

/-- Word evaluation in `coxeterSystemA2xA3` reduces to computable products of `a2a3SimplePerm`. -/
theorem coxeterSystemA2xA3_wordProd (ω : List (Fin 5)) :
    coxeterSystemA2xA3.wordProd ω = (ω.map a2a3SimplePerm).prod := by
  rw [CoxeterSystem.wordProd, funext coxeterSystemA2xA3_simple]

/-- Length in `coxeterSystemA2xA3` is the sum of the component Coxeter lengths in `S₃` and `S₄`.
-/
@[simp]
theorem coxeterSystemA2xA3_length (p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 4)) :
    coxeterSystemA2xA3.length p =
      (permCoxeterSystem 3).length p.1 + (permCoxeterSystem 4).length p.2 := by
  rw [coxeterSystemA2xA3, prodCoxeterSystem, CoxeterSystem.length_ofExchange]

/-- Bruhat order in `coxeterSystemA2xA3` is the product order of the component Bruhat orders on
`Equiv.Perm (Fin 3)` and `Equiv.Perm (Fin 4)`. -/
theorem coxeterSystemA2xA3_bruhatLE_iff (p q : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 4)) :
    coxeterSystemA2xA3.BruhatLE p q ↔
      (permCoxeterSystem 3).BruhatLE p.1 q.1 ∧ (permCoxeterSystem 4).BruhatLE p.2 q.2 := by
  rw [coxeterSystemA2xA3]
  exact prodCoxeterSystem_bruhatLE_iff _ _ a2a3IdxEquiv _ _ _ p q

end DirectProduct

/-! ### Standard Parabolic Subgroup $W_J = \langle s_1, s_3, s_4 \rangle$ and Minimal Cosets -/

section ParabolicAndCosetReps

/-- The parabolic generator subset `J = {s₁, s₃, s₄}` (`{0, 2, 3}` in `Fin 5`) of `A₂ × A₃`. -/
def a2a3Idx : Set (Fin 5) := {0, 2, 3}

/-- Characterization of `coxeterSystemA2xA3.parabolic a2a3Idx`: it is the subgroup stabilizing
`(2 : Fin 3)` and `(3 : Fin 4)`. -/
theorem mem_parabolic_a2a3Idx_iff (p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 4)) :
    p ∈ coxeterSystemA2xA3.parabolic a2a3Idx ↔ p.1 2 = 2 ∧ p.2 3 = 3 := by
  constructor
  · intro hp
    let H : Subgroup (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 4)) :=
      { carrier := {q | q.1 2 = 2 ∧ q.2 3 = 3}
        one_mem' := ⟨rfl, rfl⟩
        mul_mem' := fun hx hy ↦ ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
        inv_mem' := fun hx ↦ ⟨Equiv.Perm.inv_eq_iff_eq.mpr hx.1.symm,
          Equiv.Perm.inv_eq_iff_eq.mpr hx.2.symm⟩ }
    have hle : coxeterSystemA2xA3.parabolic a2a3Idx ≤ H :=
      coxeterSystemA2xA3.parabolic_le_iff.mpr fun i hi ↦ by
        rcases hi with rfl | rfl | rfl <;>
          (change (coxeterSystemA2xA3.simple _).1 2 = 2 ∧ (coxeterSystemA2xA3.simple _).2 3 = 3
           rw [coxeterSystemA2xA3_simple]; decide)
    exact hle hp
  · rintro ⟨hu, hv⟩
    have hs : ∀ i ∈ a2a3Idx, a2a3SimplePerm i ∈ coxeterSystemA2xA3.parabolic a2a3Idx :=
      fun i hi ↦ coxeterSystemA2xA3_simple i ▸ coxeterSystemA2xA3.simple_mem_parabolic hi
    have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> simp
    have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := fun x ↦ by fin_cases x <;> simp
    have hu_mem : (p.1, (1 : Equiv.Perm (Fin 4))) ∈ coxeterSystemA2xA3.parabolic a2a3Idx := by
      have hinj3 : ∀ {x y : Fin 3}, x ≠ y → (p.1 x).val ≠ (p.1 y).val :=
        fun h ↦ Fin.ext_iff.not.mp (p.1.injective.ne h)
      have huv : (p.1 2).val = 2 := congrArg Fin.val hu
      have h3 : (p.1 0).val ≠ 2 ∧ (p.1 1).val ≠ 2 ∧ (p.1 0).val ≠ (p.1 1).val :=
        ⟨by have := hinj3 (by decide : (0 : Fin 3) ≠ 2); omega,
         by have := hinj3 (by decide : (1 : Fin 3) ≠ 2); omega,
         hinj3 (by decide : (0 : Fin 3) ≠ 1)⟩
      have hcases : p.1 = 1 ∨ p.1 = Equiv.swap 0 1 := by
        by_cases hp0 : (p.1 0).val = 0
        · refine Or.inl (Equiv.ext fun x ↦ Fin.ext ?_)
          rcases hfin3 x with rfl | rfl | rfl
          · exact hp0
          · exact (by omega : (p.1 1).val = 1).trans (by decide)
          · exact huv
        · refine Or.inr (Equiv.ext fun x ↦ Fin.ext ?_)
          rcases hfin3 x with rfl | rfl | rfl
          · exact (by omega : (p.1 0).val = 1).trans (by decide)
          · exact (by omega : (p.1 1).val = 0).trans (by decide)
          · exact huv.trans (by decide)
      rcases hcases with h | h <;> rw [h]
      · exact one_mem _
      · exact hs 0 (Or.inl rfl)
    let c : Equiv.Perm (Fin 4) :=
      if p.2 2 = 2 then 1 else if p.2 2 = 1 then Equiv.swap 1 2 else Equiv.swap 0 2
    have hc_mem : ((1 : Equiv.Perm (Fin 3)), c) ∈ coxeterSystemA2xA3.parabolic a2a3Idx := by
      have h02 : ((1 : Equiv.Perm (Fin 3)), Equiv.swap (0 : Fin 4) 2) =
          a2a3SimplePerm 2 * a2a3SimplePerm 3 * a2a3SimplePerm 2 := by decide
      dsimp only [c]; split_ifs
      · exact one_mem _
      · exact hs 3 (Or.inr (Or.inr rfl))
      · rw [h02]
        exact mul_mem (mul_mem (hs 2 (Or.inr (Or.inl rfl))) (hs 3 (Or.inr (Or.inr rfl))))
          (hs 2 (Or.inr (Or.inl rfl)))
    have hcp2 : (c * p.2) 2 = 2 ∧ (c * p.2) 3 = 3 := by
      rcases hfin4 (p.2 2) with hz | hz | hz | hz
      · simp only [Equiv.Perm.mul_apply, c, hz, hv]; decide
      · simp only [Equiv.Perm.mul_apply, c, hz, hv]; decide
      · simp only [Equiv.Perm.mul_apply, c, hz, hv]; decide
      · exact absurd (p.2.injective (hz.trans hv.symm)) (by decide)
    have hq_mem : ((1 : Equiv.Perm (Fin 3)), c * p.2) ∈
        coxeterSystemA2xA3.parabolic a2a3Idx := by
      have hinj4 : ∀ {x y : Fin 4}, x ≠ y → ((c * p.2) x).val ≠ ((c * p.2) y).val :=
        fun h ↦ Fin.ext_iff.not.mp ((c * p.2).injective.ne h)
      have hv2 : ((c * p.2) 2).val = 2 := congrArg Fin.val hcp2.1
      have hv3 : ((c * p.2) 3).val = 3 := congrArg Fin.val hcp2.2
      have h4 : ((c * p.2) 0).val < 2 ∧ ((c * p.2) 1).val < 2 ∧
          ((c * p.2) 0).val ≠ ((c * p.2) 1).val :=
        ⟨by have := hinj4 (by decide : (0 : Fin 4) ≠ 2)
            have := hinj4 (by decide : (0 : Fin 4) ≠ 3); omega,
         by have := hinj4 (by decide : (1 : Fin 4) ≠ 2)
            have := hinj4 (by decide : (1 : Fin 4) ≠ 3); omega,
         hinj4 (by decide : (0 : Fin 4) ≠ 1)⟩
      have hcases : c * p.2 = 1 ∨ c * p.2 = Equiv.swap 0 1 := by
        by_cases hq0 : ((c * p.2) 0).val = 0
        · refine Or.inl (Equiv.ext fun x ↦ Fin.ext ?_)
          rcases hfin4 x with rfl | rfl | rfl | rfl
          · exact hq0
          · exact (by omega : ((c * p.2) 1).val = 1).trans (by decide)
          · exact hv2
          · exact hv3
        · refine Or.inr (Equiv.ext fun x ↦ Fin.ext ?_)
          rcases hfin4 x with rfl | rfl | rfl | rfl
          · exact (by omega : ((c * p.2) 0).val = 1).trans (by decide)
          · exact (by omega : ((c * p.2) 1).val = 0).trans (by decide)
          · exact hv2.trans (by decide)
          · exact hv3.trans (by decide)
      rcases hcases with h | h <;> rw [h]
      · exact one_mem _
      · exact hs 2 (Or.inr (Or.inl rfl))
    have hv_mem : ((1 : Equiv.Perm (Fin 3)), p.2) ∈ coxeterSystemA2xA3.parabolic a2a3Idx := by
      simpa [Prod.mk_mul_mk, inv_mul_cancel, mul_one] using mul_mem (inv_mem hc_mem) hq_mem
    simpa only [Prod.mk_mul_mk, mul_one, one_mul] using mul_mem hu_mem hv_mem

/-- The standard parabolic subgroup `W_J = ⟨s₁, s₃, s₄⟩` is core-free in `A₂ × A₃`. -/
theorem a2a3_parabolic_normalCore_eq_bot :
    (coxeterSystemA2xA3.parabolic a2a3Idx).normalCore = ⊥ := by
  rw [eq_bot_iff]; rintro ⟨u, v⟩ huv; rw [Subgroup.mem_bot]
  have h1 : ∀ a : Fin 3, u a = a := fun a ↦ by
    have hconj : Equiv.swap a 2 (u a) = 2 := by
      simpa [Equiv.Perm.mul_apply] using
        ((mem_parabolic_a2a3Idx_iff _).mp (huv (Equiv.swap a 2, 1))).1
    simpa using congrArg (Equiv.swap a 2) hconj
  have h2 : ∀ b : Fin 4, v b = b := fun b ↦ by
    have hconj : Equiv.swap b 3 (v b) = 3 := by
      simpa [Equiv.Perm.mul_apply] using
        ((mem_parabolic_a2a3Idx_iff _).mp (huv (1, Equiv.swap b 3))).2
    simpa using congrArg (Equiv.swap b 3) hconj
  exact Prod.ext (Equiv.ext h1) (Equiv.ext h2)

private def a2a3LeftRep : Fin 3 → Equiv.Perm (Fin 3)
  | 0 => 1 | 1 => Equiv.swap 1 2 | 2 => Equiv.swap 1 2 * Equiv.swap 0 1

private def a2a3RightRep : Fin 4 → Equiv.Perm (Fin 4)
  | 0 => 1 | 1 => Equiv.swap 2 3 | 2 => Equiv.swap 2 3 * Equiv.swap 1 2
  | 3 => Equiv.swap 2 3 * Equiv.swap 1 2 * Equiv.swap 0 1

/-- The `12` minimal right coset representatives of `W_J = ⟨s₁, s₃, s₄⟩` in `A₂ × A₃`, ordered
along the Bruhat refinement of Section 4.2:
`1, s₂, s₂s₁, s₅, s₂s₅, s₂s₁s₅, s₅s₄, s₂s₅s₄, s₂s₁s₅s₄, s₅s₄s₃, s₅s₄s₃s₂, s₅s₄s₃s₂s₁`. -/
def a2a3CosetRep (k : Fin 12) : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 4) :=
  (a2a3LeftRep ⟨k.val % 3, Nat.mod_lt _ (by decide)⟩, a2a3RightRep ⟨k.val / 3, by omega⟩)

private theorem mem_minimalRightCosets_a2a3_iff (p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 4)) :
    (∀ i ∈ a2a3Idx, ¬ coxeterSystemA2xA3.IsLeftDescent p i) ↔
      p.1⁻¹ 0 < p.1⁻¹ 1 ∧ p.2⁻¹ 0 < p.2⁻¹ 1 ∧ p.2⁻¹ 1 < p.2⁻¹ 2 := by
  have hflip : ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)) {a b : Fin n},
      a ≠ b → (¬ σ b < σ a ↔ σ a < σ b) := fun {n} σ {a b} hab ↦
    ⟨fun h ↦ lt_of_le_of_ne (not_lt.mp h) (σ.injective.ne hab), fun h ↦ not_lt.mpr h.le⟩
  simp only [a2a3Idx, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    coxeterSystemA2xA3, prodCoxeterSystem_isLeftDescent_iff, a2a3IdxEquiv,
    isLeftDescent_permCoxeterSystem_iff]
  dsimp
  rw [show BraidGroup.strand (n := 3) 0 = 0 from Fin.ext (by simp),
    show BraidGroup.strandSucc (n := 3) 0 = 1 from Fin.ext (by simp),
    show BraidGroup.strand (n := 4) 0 = 0 from Fin.ext (by simp),
    show BraidGroup.strandSucc (n := 4) 0 = 1 from Fin.ext (by simp),
    show BraidGroup.strand (n := 4) 1 = 1 from Fin.ext (by simp),
    show BraidGroup.strandSucc (n := 4) 1 = 2 from Fin.ext (by simp),
    hflip _ (by decide), hflip _ (by decide), hflip _ (by decide)]

/-- Every `a2a3CosetRep k` is a minimal right coset representative of `W_J`. -/
theorem a2a3CosetRep_mem_minimalRightCosets (k : Fin 12) :
    ∀ i ∈ a2a3Idx, ¬ coxeterSystemA2xA3.IsLeftDescent (a2a3CosetRep k) i := by
  rw [mem_minimalRightCosets_a2a3_iff]; fin_cases k <;> decide

private theorem a2a3LeftRep_eq_of_lt {u : Equiv.Perm (Fin 3)} (h : u⁻¹ 0 < u⁻¹ 1) :
    a2a3LeftRep ⟨2 - (u⁻¹ 2).val, by omega⟩ = u := by
  have n0 := Fin.ext_iff.not.mp (u⁻¹.injective.ne (by decide : (0 : Fin 3) ≠ 2))
  have n1 := Fin.ext_iff.not.mp (u⁻¹.injective.ne (by decide : (1 : Fin 3) ≠ 2))
  have h01 : (u⁻¹ 0).val < (u⁻¹ 1).val := h
  have h0 : (u⁻¹ 0).val = if (u⁻¹ 2).val = 0 then 1 else 0 := by split_ifs <;> omega
  have h1 : (u⁻¹ 1).val = if (u⁻¹ 2).val = 2 then 1 else 2 := by split_ifs <;> omega
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> simp
  have go : ∀ c : Fin 3, u⁻¹ 2 = c →
      a2a3LeftRep ⟨2 - c.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_succ_self _)⟩ = u := by
    intro c hc; rw [← inv_inj]; refine Equiv.ext fun x ↦ ?_
    rcases hfin3 x with rfl | rfl | rfl
    · exact Fin.ext (by
        rw [h0, congrArg Fin.val hc]; rcases hfin3 c with rfl | rfl | rfl <;> decide)
    · exact Fin.ext (by
        rw [h1, congrArg Fin.val hc]; rcases hfin3 c with rfl | rfl | rfl <;> decide)
    · rw [hc]; rcases hfin3 c with rfl | rfl | rfl <;> decide
  exact go (u⁻¹ 2) rfl

private theorem a2a3RightRep_eq_of_lt {v : Equiv.Perm (Fin 4)}
    (h01 : v⁻¹ 0 < v⁻¹ 1) (h12 : v⁻¹ 1 < v⁻¹ 2) :
    a2a3RightRep ⟨3 - (v⁻¹ 3).val, by omega⟩ = v := by
  have n0 := Fin.ext_iff.not.mp (v⁻¹.injective.ne (by decide : (0 : Fin 4) ≠ 3))
  have n1 := Fin.ext_iff.not.mp (v⁻¹.injective.ne (by decide : (1 : Fin 4) ≠ 3))
  have n2 := Fin.ext_iff.not.mp (v⁻¹.injective.ne (by decide : (2 : Fin 4) ≠ 3))
  have hlt01 : (v⁻¹ 0).val < (v⁻¹ 1).val := h01
  have hlt12 : (v⁻¹ 1).val < (v⁻¹ 2).val := h12
  have h0 : (v⁻¹ 0).val = if (v⁻¹ 3).val = 0 then 1 else 0 := by split_ifs <;> omega
  have h1 : (v⁻¹ 1).val = if (v⁻¹ 3).val ≤ 1 then 2 else 1 := by split_ifs <;> omega
  have h2 : (v⁻¹ 2).val = if (v⁻¹ 3).val = 3 then 2 else 3 := by split_ifs <;> omega
  have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := fun x ↦ by fin_cases x <;> simp
  have go : ∀ c : Fin 4, v⁻¹ 3 = c →
      a2a3RightRep ⟨3 - c.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_succ_self _)⟩ = v := by
    intro c hc; rw [← inv_inj]; refine Equiv.ext fun x ↦ ?_
    rcases hfin4 x with rfl | rfl | rfl | rfl
    · exact Fin.ext (by
        rw [h0, congrArg Fin.val hc]; rcases hfin4 c with rfl | rfl | rfl | rfl <;> decide)
    · exact Fin.ext (by
        rw [h1, congrArg Fin.val hc]; rcases hfin4 c with rfl | rfl | rfl | rfl <;> decide)
    · exact Fin.ext (by
        rw [h2, congrArg Fin.val hc]; rcases hfin4 c with rfl | rfl | rfl | rfl <;> decide)
    · rw [hc]; rcases hfin4 c with rfl | rfl | rfl | rfl <;> decide
  exact go (v⁻¹ 3) rfl

/-- Explicit bijection `Fin 12 ≃ MinimalRightCosets coxeterSystemA2xA3 a2a3Idx`. -/
def a2a3CosetEquiv : Fin 12 ≃ MinimalRightCosets coxeterSystemA2xA3 a2a3Idx where
  toFun k := ⟨a2a3CosetRep k, a2a3CosetRep_mem_minimalRightCosets k⟩
  invFun u := ⟨3 * (3 - (u.1.2⁻¹ 3).val) + (2 - (u.1.1⁻¹ 2).val), by omega⟩
  left_inv k := by
    have hL : ∀ c : Fin 3, ((a2a3LeftRep c)⁻¹ 2).val = 2 - c.val := fun c ↦ by
      fin_cases c <;> decide
    have hR : ∀ r : Fin 4, ((a2a3RightRep r)⁻¹ 3).val = 3 - r.val := fun r ↦ by
      fin_cases r <;> decide
    ext; change 3 * (3 - ((a2a3RightRep _)⁻¹ 3).val) + (2 - ((a2a3LeftRep _)⁻¹ 2).val) = k.val
    rw [hL, hR]; dsimp only; omega
  right_inv u := by
    obtain ⟨⟨u1, u2⟩, hu⟩ := u; have hmem := (mem_minimalRightCosets_a2a3_iff (u1, u2)).mp hu
    ext1; change a2a3CosetRep ⟨3 * (3 - (u2⁻¹ 3).val) + (2 - (u1⁻¹ 2).val), _⟩ = (u1, u2)
    dsimp only [a2a3CosetRep]
    rw [show (⟨(3 * (3 - (u2⁻¹ 3).val) + (2 - (u1⁻¹ 2).val)) % 3,
          Nat.mod_lt _ (by decide)⟩ : Fin 3) = ⟨2 - (u1⁻¹ 2).val, by omega⟩ from
        Fin.ext (by dsimp; omega),
      show (⟨(3 * (3 - (u2⁻¹ 3).val) + (2 - (u1⁻¹ 2).val)) / 3, by omega⟩ : Fin 4) =
          ⟨3 - (u2⁻¹ 3).val, by omega⟩ from Fin.ext (by dsimp; omega),
      a2a3LeftRep_eq_of_lt hmem.1, a2a3RightRep_eq_of_lt hmem.2.1 hmem.2.2]

/-- `a2a3CosetRep` bijects `Fin 12` onto `MinimalRightCosets coxeterSystemA2xA3 a2a3Idx`. -/
theorem a2a3CosetRep_bijective :
    Function.Bijective (fun k : Fin 12 ↦
      (⟨a2a3CosetRep k, a2a3CosetRep_mem_minimalRightCosets k⟩ :
        MinimalRightCosets coxeterSystemA2xA3 a2a3Idx)) :=
  a2a3CosetEquiv.bijective

/-- Canonical `Fintype` instance on `MinimalRightCosets coxeterSystemA2xA3 a2a3Idx` transported
along `a2a3CosetEquiv`. -/
@[instance_reducible]
scoped instance instFintypeA2A3MinimalRightCosets :
    Fintype (MinimalRightCosets coxeterSystemA2xA3 a2a3Idx) :=
  Fintype.ofEquiv (Fin 12) a2a3CosetEquiv

/-- The cardinality of `MinimalRightCosets coxeterSystemA2xA3 a2a3Idx` is `12`. -/
theorem card_a2a3MinimalRightCosets :
    Fintype.card (MinimalRightCosets coxeterSystemA2xA3 a2a3Idx) = 12 := by
  rw [Fintype.card_congr a2a3CosetEquiv.symm, Fintype.card_fin]

/-- The index of `W_J = ⟨s₁, s₃, s₄⟩` in `A₂ × A₃` is `12`. -/
theorem a2a3_parabolic_index : (coxeterSystemA2xA3.parabolic a2a3Idx).index = 12 := by
  rw [← card_minimalRightCosets_eq_index coxeterSystemA2xA3 a2a3Idx, card_a2a3MinimalRightCosets]

/-- Explicit word expressions for all `12` minimal right coset representatives `a2a3CosetRep`. -/
theorem a2a3CosetRep_eq_words :
    let s := coxeterSystemA2xA3.simple
    a2a3CosetRep 0 = 1 ∧ a2a3CosetRep 1 = s 1 ∧ a2a3CosetRep 2 = s 1 * s 0 ∧
    a2a3CosetRep 3 = s 4 ∧ a2a3CosetRep 4 = s 1 * s 4 ∧ a2a3CosetRep 5 = s 1 * s 0 * s 4 ∧
    a2a3CosetRep 6 = s 4 * s 3 ∧ a2a3CosetRep 7 = s 1 * s 4 * s 3 ∧
    a2a3CosetRep 8 = s 1 * s 0 * s 4 * s 3 ∧ a2a3CosetRep 9 = s 4 * s 3 * s 2 ∧
    a2a3CosetRep 10 = s 4 * s 3 * s 2 * s 1 ∧
    a2a3CosetRep 11 = s 4 * s 3 * s 2 * s 1 * s 0 := by
  simp only [coxeterSystemA2xA3_simple, a2a3CosetRep, a2a3LeftRep, a2a3RightRep]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **Figure 5 ($3 \times 4$ product grid)**: on the `12` minimal right coset representatives
`a2a3CosetRep (3 * r + c)`, the restricted Bruhat order coincides with the coordinatewise product
order `r₁ ≤ r₂ ∧ c₁ ≤ c₂`. -/
theorem a2a3CosetRep_bruhatLE_iff {r₁ r₂ c₁ c₂ : ℕ}
    (hr₁ : r₁ < 4) (hr₂ : r₂ < 4) (hc₁ : c₁ < 3) (hc₂ : c₂ < 3) :
    coxeterSystemA2xA3.BruhatLE
        (a2a3CosetRep ⟨3 * r₁ + c₁, by omega⟩)
        (a2a3CosetRep ⟨3 * r₂ + c₂, by omega⟩) ↔
      r₁ ≤ r₂ ∧ c₁ ≤ c₂ := by
  have hL : ∀ x₁ x₂ : Fin 3,
      (permCoxeterSystem 3).BruhatLE (a2a3LeftRep x₁) (a2a3LeftRep x₂) ↔ x₁ ≤ x₂ :=
    fun x₁ x₂ ↦ by fin_cases x₁ <;> fin_cases x₂ <;> decide
  have hR : ∀ y₁ y₂ : Fin 4,
      (permCoxeterSystem 4).BruhatLE (a2a3RightRep y₁) (a2a3RightRep y₂) ↔ y₁ ≤ y₂ :=
    fun y₁ y₂ ↦ by fin_cases y₁ <;> fin_cases y₂ <;> decide
  have hm : ∀ (r c : ℕ) (hc : c < 3),
      (⟨(3 * r + c) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = ⟨c, hc⟩ :=
    fun _ _ _ ↦ Fin.ext (by dsimp; omega)
  have hd : ∀ (r c : ℕ) (hr : r < 4) (hc : c < 3),
      (⟨(3 * r + c) / 3, by omega⟩ : Fin 4) = ⟨r, hr⟩ :=
    fun _ _ _ _ ↦ Fin.ext (by dsimp; omega)
  simp only [a2a3CosetRep, coxeterSystemA2xA3_bruhatLE_iff, hm r₁ c₁ hc₁, hd r₁ c₁ hr₁ hc₁,
    hm r₂ c₂ hc₂, hd r₂ c₂ hr₂ hc₂, hL, hR]
  exact ⟨fun ⟨hc, hr⟩ ↦ ⟨hr, hc⟩, fun ⟨hr, hc⟩ ↦ ⟨hc, hr⟩⟩

end ParabolicAndCosetReps

/-! ### Explicit Linear Refinement, Strong E-Embedding, and Generator Permutations -/

section LinearOrderAndEmbedding

/-- The explicit linear order `≪` on `MinimalRightCosets coxeterSystemA2xA3 a2a3Idx` matching
the linear ordering of Section 4.2. -/
@[instance_reducible]
def a2a3LinearOrder : LinearOrder (MinimalRightCosets coxeterSystemA2xA3 a2a3Idx) :=
  LinearOrder.lift' a2a3CosetEquiv.symm a2a3CosetEquiv.symm.injective

/-- The total ordering `a2a3LinearOrder` is a refinement of the Bruhat order restricted to
`ʲW`. -/
theorem isBruhatRefinement_a2a3LinearOrder :
    IsBruhatRefinement coxeterSystemA2xA3 a2a3Idx a2a3LinearOrder := by
  rw [isBruhatRefinement_iff]; intro u v huv hne
  obtain ⟨k₁, rfl⟩ := a2a3CosetEquiv.surjective u
  obtain ⟨k₂, rfl⟩ := a2a3CosetEquiv.surjective v
  change a2a3CosetEquiv.symm (a2a3CosetEquiv k₁) < a2a3CosetEquiv.symm (a2a3CosetEquiv k₂)
  simp only [Equiv.symm_apply_apply]
  change coxeterSystemA2xA3.BruhatLE (a2a3CosetRep k₁) (a2a3CosetRep k₂) at huv
  rw [show k₁ = ⟨3 * (k₁.val / 3) + k₁.val % 3, by omega⟩ from Fin.ext (by dsimp; omega),
    show k₂ = ⟨3 * (k₂.val / 3) + k₂.val % 3, by omega⟩ from Fin.ext (by dsimp; omega)] at huv
  have hgrid := (a2a3CosetRep_bruhatLE_iff (by omega) (by omega)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))).mp huv
  have hval : k₁.val ≠ k₂.val := fun h ↦ hne (congrArg a2a3CosetEquiv (Fin.ext h))
  rw [Fin.lt_def]; omega

/-- Under `a2a3LinearOrder`, the identity coset representative `1` has rank position `0`. -/
theorem rankPos_one_a2a3LinearOrder :
    (rankPos a2a3LinearOrder (oneMinimalRightCoset coxeterSystemA2xA3 a2a3Idx)).val = 0 :=
  isBruhatRefinement_a2a3LinearOrder.rankPos_one_eq_zero

/-- The strong E-embedding `φ_≪^J : A₂ × A₃ →* Equiv.Perm (Fin 12)` constructed from
`a2a3LinearOrder`. -/
noncomputable def a2a3Embed :
    Equiv.Perm (Fin 3) × Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 12) :=
  (Equiv.permCongrHom (finCongr card_a2a3MinimalRightCosets)).toMonoidHom.comp
    (parabolicPermHom coxeterSystemA2xA3 a2a3Idx a2a3LinearOrder)

/-- By Theorem 1.6, `a2a3Embed` is a strong E-embedding of `A₂ × A₃` into `Sym(12)`. -/
theorem isStrongEEmbedding_a2a3Embed : IsStrongEEmbedding coxeterSystemA2xA3 a2a3Embed := by
  rw [a2a3Embed, isStrongEEmbedding_permCongr_finCast,
    isStrongEEmbedding_parabolicPermHom_iff coxeterSystemA2xA3 a2a3Idx a2a3LinearOrder
      a2a3_parabolic_normalCore_eq_bot rankPos_one_a2a3LinearOrder]
  exact isBruhatRefinement_a2a3LinearOrder

/-- By Proposition 3.2, `a2a3Embed` is an E-embedding of `A₂ × A₃` into `Sym(12)`. -/
theorem isEEmbedding_a2a3Embed : coxeterSystemA2xA3.IsEEmbedding a2a3Embed :=
  isStrongEEmbedding_a2a3Embed.isEEmbedding

/-- The explicit permutations on `Fin 12` (0-indexed) assigned by `φ_≪^J` to `s₁..s₅`. -/
def a2a3TargetPerm : Fin 5 → Equiv.Perm (Fin 12)
  | 0 => Equiv.swap 1 2 * Equiv.swap 4 5 * Equiv.swap 7 8 * Equiv.swap 10 11
  | 1 => Equiv.swap 0 1 * Equiv.swap 3 4 * Equiv.swap 6 7 * Equiv.swap 9 10
  | 2 => Equiv.swap 6 9 * Equiv.swap 7 10 * Equiv.swap 8 11
  | 3 => Equiv.swap 3 6 * Equiv.swap 4 7 * Equiv.swap 5 8
  | 4 => Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5

private theorem finCongr_rankPos_a2a3CosetEquiv (k : Fin 12) :
    finCongr card_a2a3MinimalRightCosets (rankPos a2a3LinearOrder (a2a3CosetEquiv k)) = k := by
  let g : Fin 12 → Fin 12 := fun j ↦
    finCongr card_a2a3MinimalRightCosets (rankPos a2a3LinearOrder (a2a3CosetEquiv j))
  have hmono : ∀ {a b : Fin 12}, a < b → (g a).val < (g b).val := fun {a b} hab ↦ by
    have hlt : a2a3LinearOrder.lt (a2a3CosetEquiv a) (a2a3CosetEquiv b) := by
      change a2a3CosetEquiv.symm (a2a3CosetEquiv a) < a2a3CosetEquiv.symm (a2a3CosetEquiv b)
      simpa using hab
    simpa only [g, finCongr_apply, Fin.val_cast] using
      Fin.lt_def.mp ((rankPos_lt_iff a2a3LinearOrder).mpr hlt)
  have hle : ∀ {n : ℕ} (hn : n < 12), n ≤ (g ⟨n, hn⟩).val := fun {n} hn ↦ by
    induction n with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have := ih (Nat.lt_of_succ_lt hn)
      have := hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m) : (⟨m, by omega⟩ : Fin 12) < ⟨m + 1, hn⟩)
      omega
  have hge : ∀ {n : ℕ} (hn : n < 12), (g ⟨11 - n, by omega⟩).val ≤ 11 - n := fun {n} hn ↦ by
    induction n with
    | zero => exact Nat.le_of_lt_succ (g _).isLt
    | succ m ih =>
      have := ih (Nat.lt_of_succ_lt hn)
      have := hmono (Fin.mk_lt_mk.mpr (by omega) :
        (⟨11 - (m + 1), by omega⟩ : Fin 12) < ⟨11 - m, by omega⟩)
      omega
  have h1 : k.val ≤ (g k).val := by simpa only [Fin.eta] using hle k.isLt
  have h2 := hge (by omega : 11 - k.val < 12)
  rw [show (⟨11 - (11 - k.val), by omega⟩ : Fin 12) = k from Fin.ext (by dsimp; omega)] at h2
  exact Fin.ext (by change (g k).val = k.val; omega)

private theorem minimalRightCosetRep_a2a3_simple (i : Fin 5) (k : Fin 12) :
    coxeterSystemA2xA3.minimalRightCosetRep a2a3Idx
        (a2a3CosetRep k * (coxeterSystemA2xA3.simple i)⁻¹) =
      a2a3CosetRep (a2a3TargetPerm i k) := by
  have hfix : ∀ (i : Fin 5) (k : Fin 12),
      let p := a2a3CosetRep k * a2a3SimplePerm i * (a2a3CosetRep (a2a3TargetPerm i k))⁻¹
      p.1 2 = 2 ∧ p.2 3 = 3 := fun i k ↦ by fin_cases i <;> fin_cases k <;> decide
  rw [coxeterSystemA2xA3.inv_simple, coxeterSystemA2xA3_simple]
  set p := a2a3CosetRep k * a2a3SimplePerm i * (a2a3CosetRep (a2a3TargetPerm i k))⁻¹
  have hp : p ∈ coxeterSystemA2xA3.parabolic a2a3Idx :=
    (mem_parabolic_a2a3Idx_iff p).mpr (hfix i k)
  rw [show a2a3CosetRep k * a2a3SimplePerm i = p * a2a3CosetRep (a2a3TargetPerm i k) from by
    simp only [p, mul_assoc, inv_mul_cancel, mul_one]]
  exact coxeterSystemA2xA3.minimalRightCosetRep_mul_of_not_isLeftDescent hp
    (a2a3CosetRep_mem_minimalRightCosets (a2a3TargetPerm i k))

/-- Casting `parabolicPermHom coxeterSystemA2xA3 a2a3Idx a2a3LinearOrder` to `Equiv.Perm (Fin 12)`
evaluates on `s₁..s₅` to the exact target permutations of Section 4.2. -/
theorem parabolicPermHom_a2a3_simple (i : Fin 5) :
    Equiv.permCongrHom (finCongr card_a2a3MinimalRightCosets)
        (parabolicPermHom coxeterSystemA2xA3 a2a3Idx a2a3LinearOrder
          (coxeterSystemA2xA3.simple i)) =
      a2a3TargetPerm i := by
  ext k
  have hsymm : (finCongr card_a2a3MinimalRightCosets).symm k =
      rankPos a2a3LinearOrder (a2a3CosetEquiv k) :=
    (finCongr card_a2a3MinimalRightCosets).injective
      (by rw [Equiv.apply_symm_apply, finCongr_rankPos_a2a3CosetEquiv])
  rw [Equiv.permCongrHom_coe, Equiv.permCongr_apply, hsymm, parabolicPermHom_apply_rankPos,
    show (⟨coxeterSystemA2xA3.minimalRightCosetRep a2a3Idx
        ((a2a3CosetEquiv k).1 * (coxeterSystemA2xA3.simple i)⁻¹),
      coxeterSystemA2xA3.not_isLeftDescent_minimalRightCosetRep a2a3Idx _⟩ :
      MinimalRightCosets coxeterSystemA2xA3 a2a3Idx) =
      a2a3CosetEquiv (a2a3TargetPerm i k) from
      Subtype.ext (minimalRightCosetRep_a2a3_simple i k),
    finCongr_rankPos_a2a3CosetEquiv]

/-- Explicit 0-indexed permutations of `s₁..s₅` under `a2a3Embed`, matching Section 4.2. -/
theorem a2a3Embed_simple :
    let s := coxeterSystemA2xA3.simple
    a2a3Embed (s 0) = Equiv.swap 1 2 * Equiv.swap 4 5 * Equiv.swap 7 8 * Equiv.swap 10 11 ∧
    a2a3Embed (s 1) = Equiv.swap 0 1 * Equiv.swap 3 4 * Equiv.swap 6 7 * Equiv.swap 9 10 ∧
    a2a3Embed (s 2) = Equiv.swap 6 9 * Equiv.swap 7 10 * Equiv.swap 8 11 ∧
    a2a3Embed (s 3) = Equiv.swap 3 6 * Equiv.swap 4 7 * Equiv.swap 5 8 ∧
    a2a3Embed (s 4) = Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5 :=
  ⟨parabolicPermHom_a2a3_simple 0, parabolicPermHom_a2a3_simple 1,
    parabolicPermHom_a2a3_simple 2, parabolicPermHom_a2a3_simple 3,
    parabolicPermHom_a2a3_simple 4⟩

end LinearOrderAndEmbedding

/-! ### Reduced Word and Elnitsky Tiling of the 24-gon (Figure 6) -/

section ElnitskyTilingExample

/-- The reduced word `s₁ s₂ s₃ s₄ s₅ s₄ s₃ s₄` of length `8` in `A₂ × A₃` (Figure 6). -/
def a2a3ExampleWord : List (Fin 5) := [0, 1, 2, 3, 4, 3, 2, 3]

/-- `a2a3ExampleWord` is reduced of length `8 = 2 + 6` in `coxeterSystemA2xA3`. -/
theorem isReduced_a2a3ExampleWord : coxeterSystemA2xA3.IsReduced a2a3ExampleWord := by
  rw [CoxeterSystem.IsReduced, coxeterSystemA2xA3_wordProd, coxeterSystemA2xA3_length,
    permCoxeterSystem_length_eq_card_inversion, permCoxeterSystem_length_eq_card_inversion]
  decide

/-- For any angle `α ∈ [π / 4, π / 2)`, `a2a3ExampleWord` yields a valid Elnitsky tiling of the
`24`-gon under `a2a3Embed`. -/
theorem isWordTiling_a2a3ExampleWord {α : ℝ} (hα : α ∈ Set.Ico (Real.pi / 4) (Real.pi / 2)) :
    Elnitsky.IsWordTiling coxeterSystemA2xA3 a2a3Embed α a2a3ExampleWord :=
  isEEmbedding_a2a3Embed.isWordTiling_of_isReduced hα isReduced_a2a3ExampleWord

/-- The Elnitsky word tiling of `a2a3ExampleWord` belongs to `Elnitsky.tilingSet` of the `24`-gon
at `α ∈ [π / 4, π / 2)`. -/
theorem wordTiling_a2a3ExampleWord_mem_tilingSet {α : ℝ}
    (hα : α ∈ Set.Ico (Real.pi / 4) (Real.pi / 2)) :
    Elnitsky.wordTiling coxeterSystemA2xA3 a2a3Embed α a2a3ExampleWord ∈
      Elnitsky.tilingSet coxeterSystemA2xA3 a2a3Embed α
        (coxeterSystemA2xA3.wordProd a2a3ExampleWord) :=
  Elnitsky.wordTiling_mem_tilingSet isEEmbedding_a2a3Embed hα isReduced_a2a3ExampleWord rfl

/-- Specialization of the Figure 6 `24`-gon Elnitsky tiling at the standard angle `α = π / 4`. -/
theorem a2a3ExampleWord_tiling_pi_div_four :
    Elnitsky.IsWordTiling coxeterSystemA2xA3 a2a3Embed (Real.pi / 4) a2a3ExampleWord ∧
    Elnitsky.wordTiling coxeterSystemA2xA3 a2a3Embed (Real.pi / 4) a2a3ExampleWord ∈
      Elnitsky.tilingSet coxeterSystemA2xA3 a2a3Embed (Real.pi / 4)
        (coxeterSystemA2xA3.wordProd a2a3ExampleWord) :=
  have hα : Real.pi / 4 ∈ Set.Ico (Real.pi / 4) (Real.pi / 2) :=
    ⟨le_rfl, by linarith [Real.pi_pos]⟩
  ⟨isWordTiling_a2a3ExampleWord hα, wordTiling_a2a3ExampleWord_mem_tilingSet hα⟩

end ElnitskyTilingExample

end Papers.arxiv_2407_07975
