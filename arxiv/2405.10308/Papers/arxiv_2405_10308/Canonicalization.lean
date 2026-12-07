module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eden Frenkel, Tej Chajed, Oded Padon,
   Sharon Shoham, "Efficient Implementation of an Abstract Domain of Quantified First-Order
   Formulas", arXiv:2405.10308, https://arxiv.org/abs/2405.10308. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Antichain
public import Papers.arxiv_2405_10308.OrderHelpers
public import Papers.arxiv_2405_10308.Subsumption

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.Sort
import Mathlib.Data.Set.Finite.List
import Mathlib.GroupTheory.OrderOfElement

/-!
# Canonicalization, Total Order, and Antichain Representation

This module formalizes Section 3.3 (Definition 3 `def:canonicalization` in `main.tex:584-591`,
Theorem 2 `thm:canonicalization` in `main.tex:616-625`, and Corollary 1 in `main.tex:627-629`)
and Section 3.4 (Definition 4 Set Representation in `main.tex:643-645`, Theorem 3
`thm:representation` in `main.tex:659-664`, and Corollary 2 `cor:antichain` in `main.tex:666-669`)
of Eden Frenkel, Tej Chajed, Oded Padon, and Sharon Shoham, *Efficient Implementation of an
Abstract Domain of Quantified First-Order Formulas* (`arXiv:2405.10308`).

## Main definitions

- `BaseLeafOrder`, `BoundedLang.BaseOrder`: assignment of a total order with `⊥` least to each
  base leaf `L_A`.
- `BoundedLang.totalLinearOrder`, `BoundedLang.TotalLE`: total order `≤_L` on formulas of `L`.
- `BoundedLang.canon`: canonicalization function `c_L : L.Form → L.Form`.
- `BoundedLang.minSubsumes`, `BoundedLang.upClose`, `BoundedLang.IsUpwardClosed`,
  `BoundedLang.setRepr`: minimal elements `min_{⊑_L}`, upward closure `↑F`, and antichain
  representation `R_F`.

## Main results

- `BoundedLang.thm_canonicalization`: Theorem 2 (`c_L` is representative and decisive, `⊑_L` is a
  partial order on canonical formulas, and `≤_L` is a total order extending `⊑_L` on canonical
  formulas).
- `BoundedLang.finite_canonSet`: the set of canonical formulas of every bounded language (including
  `∧_ω[L]`) is finite.
- `BoundedLang.cor_canon_le_of_subsumes`: Corollary 1 (`φ ⊑_L ψ → c_L(φ) ≤_L c_L(ψ)`).
- `BoundedLang.thm_representation`: Theorem 3 (`R_F` is a canonical antichain with
  `⋀ R_F ≡ ⋀ F` and `↑R_F = ↑F`).
- `BoundedLang.cor_antichain`: Corollary 2 (for upward-closed `F`, `F = ↑R_F`).
-/

public section

namespace Papers.arxiv_2405_10308

open FirstOrder

universe u v w s

/-- Total order on a base language `L_A` with `⊥` as least element (`main.tex:600`). -/
structure BaseLeafOrder (Sig : FirstOrder.Language.{u, v}) (V : Type w)
    (A : Set (Sig.Formula V)) : Type (max u v w + 1) where
  /-- Arbitrary total order `≤_{L_A}` on `A ∪ {⊥}`. -/
  lin : LinearOrder (BaseForm Sig V A)
  /-- `⊥` is the least element of `≤_{L_A}`. -/
  bot_le : ∀ φ : BaseForm Sig V A, lin.le ⟨⊥, Or.inl rfl⟩ φ

namespace BoundedLang

variable {Sig : FirstOrder.Language.{u, v}} {V : Type w} [DecidableEq V]

/-- Assignment of an arbitrary total order `≤_{L_A}` (with `⊥` least) to each base language leaf
`L_A` occurring in a bounded first-order language `L`. -/
@[reducible, expose] def BaseOrder :
    ∀ {bv : Finset V}, BoundedLang Sig V bv → Type (max u v w + 1)
  | _, .base A _ _ => BaseLeafOrder Sig V A
  | _, .orBin L₁ L₂ => BaseOrder L₁ × BaseOrder L₂
  | _, .andBin L₁ L₂ => BaseOrder L₁ × BaseOrder L₂
  | _, .orK _ L => BaseOrder L
  | _, .andOmega L => BaseOrder L
  | _, .existsQ _ L _ => BaseOrder L
  | _, .forallQ _ L _ => BaseOrder L
  | _, .existsForallQ _ L _ => BaseOrder L

/-- Total order `≤_L` defined inductively on `L.Form` (Definition 3, `def:canonicalization`). -/
@[instance_reducible]
def totalLinearOrder : ∀ {bv : Finset V} (L : BoundedLang Sig V bv),
    L.BaseOrder → LinearOrder L.Form
  | _, .base _ _ _, bo => bo.lin
  | _, .orBin L₁ L₂, bo =>
      liftLinearOrder (lexProdLinearOrder (L₁.totalLinearOrder bo.1) (L₂.totalLinearOrder bo.2))
        (fun φ => (φ.left, φ.right)) (fun _ _ h => BinForm.ext (congrArg Prod.fst h)
          (congrArg Prod.snd h))
  | _, .andBin L₁ L₂, bo =>
      liftLinearOrder (lexProdLinearOrder (L₁.totalLinearOrder bo.1) (L₂.totalLinearOrder bo.2))
        (fun φ => (φ.left, φ.right)) (fun _ _ h => BinForm.ext (congrArg Prod.fst h)
          (congrArg Prod.snd h))
  | _, .orK _ L, bo =>
      liftLinearOrder (rlexLinearOrder (L.totalLinearOrder bo))
        OrKForm.disjuncts (fun _ _ h => OrKForm.ext h)
  | _, .andOmega L, bo =>
      liftLinearOrder (andLexLinearOrder (L.totalLinearOrder bo))
        AndOmegaForm.conjuncts (fun _ _ h => AndOmegaForm.ext h)
  | _, .existsQ _ L _, bo =>
      liftLinearOrder (L.totalLinearOrder bo) ExistsForm.body (fun _ _ h => ExistsForm.ext h)
  | _, .forallQ _ L _, bo =>
      liftLinearOrder (L.totalLinearOrder bo) ForallForm.body (fun _ _ h => ForallForm.ext h)
  | _, .existsForallQ _ L _, bo =>
      liftLinearOrder (lexProdLinearOrder inferInstance (L.totalLinearOrder bo))
        (fun φ => (φ.quant, φ.body)) (fun _ _ h => ExistsForallForm.ext
          (congrArg Prod.fst h) (congrArg Prod.snd h))

/-- The total order relation `φ ≤_L ψ` induced by `L.BaseOrder`. -/
@[expose] def TotalLE {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    (φ ψ : L.Form) : Prop :=
  (L.totalLinearOrder bo).le φ ψ

/-- The strict total order relation `φ <_L ψ` induced by `L.BaseOrder`. -/
@[expose] def TotalLT {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    (φ ψ : L.Form) : Prop :=
  (L.totalLinearOrder bo).lt φ ψ

/-- The minimal elements `min_{⊑_L} F = {φ ∈ F | ∀ ψ ∈ F \ {φ}, ¬ ψ ⊑_L φ}` (`main.tex:575`). -/
def minSubsumes {bv : Finset V} (L : BoundedLang Sig V bv) (F : Set L.Form) : Set L.Form :=
  {φ ∈ F | ∀ ψ ∈ F, ψ ≠ φ → ¬ L.Subsumes ψ φ}

lemma mem_minSubsumes {bv : Finset V} (L : BoundedLang Sig V bv) {F : Set L.Form} {φ : L.Form} :
    φ ∈ L.minSubsumes F ↔ φ ∈ F ∧ ∀ ψ ∈ F, ψ ≠ φ → ¬ L.Subsumes ψ φ :=
  Iff.rfl

lemma minSubsumes_subset {bv : Finset V} (L : BoundedLang Sig V bv) (F : Set L.Form) :
    L.minSubsumes F ⊆ F :=
  fun _ h => h.1

/-- Upward closure `↑F = {φ ∈ L | ∃ ψ ∈ F, ψ ⊑_L φ}` (`main.tex:657`). -/
def upClose {bv : Finset V} (L : BoundedLang Sig V bv) (F : Set L.Form) : Set L.Form :=
  {φ : L.Form | ∃ ψ ∈ F, L.Subsumes ψ φ}

lemma mem_upClose {bv : Finset V} (L : BoundedLang Sig V bv) {F : Set L.Form} {φ : L.Form} :
    φ ∈ L.upClose F ↔ ∃ ψ ∈ F, L.Subsumes ψ φ :=
  Iff.rfl

/-- Predicate stating that `F ⊆ L` is upward closed with respect to `⊑_L`. -/
def IsUpwardClosed {bv : Finset V} (L : BoundedLang Sig V bv) (F : Set L.Form) : Prop :=
  ∀ ⦃φ ψ : L.Form⦄, φ ∈ F → L.Subsumes φ ψ → ψ ∈ F

lemma isUpwardClosed_iff {bv : Finset V} (L : BoundedLang Sig V bv) {F : Set L.Form} :
    L.IsUpwardClosed F ↔ ∀ ⦃φ ψ : L.Form⦄, φ ∈ F → L.Subsumes φ ψ → ψ ∈ F :=
  Iff.rfl

lemma upClose_eq_self_iff {bv : Finset V} (L : BoundedLang Sig V bv) {F : Set L.Form} :
    L.upClose F = F ↔ L.IsUpwardClosed F := by
  constructor
  · intro h φ ψ hφ hsub
    rw [← h]
    exact ⟨φ, hφ, hsub⟩
  · intro h
    ext φ
    constructor
    · rintro ⟨ψ, hψ, hsub⟩
      exact h hψ hsub
    · intro hφ
      exact ⟨φ, hφ, L.subsumes_refl φ⟩

/-- Helper choosing the `≤_L`-least canonical permutation of a quantifier body over `𝔖_X`. -/
private noncomputable def canonQuantBody {bv X : Finset V} (L : BoundedLang Sig V bv)
    (bo : L.BaseOrder) (hX : Disjoint X bv) (c : L.Form → L.Form) (φ : L.Form) : L.Form := by
  classical
  let _ := L.totalLinearOrder bo
  let imgs : Finset L.Form := Finset.univ.image fun π : Equiv.Perm X =>
    c (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π) φ)
  have hne : imgs.Nonempty := ⟨_, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩⟩
  exact imgs.min' hne

/-- Definition 3 (Canonicalization, `def:canonicalization` in `main.tex:584-591`).
Maps each formula `φ : L.Form` to the unique canonical representative `c_L(φ)` of its
subsumption-equivalence class. -/
noncomputable def canon : ∀ {bv : Finset V} (L : BoundedLang Sig V bv),
    L.BaseOrder → L.Form → L.Form
  | _, .base _ _ _, _, φ => φ
  | _, .orBin L₁ L₂, bo, φ => ⟨L₁.canon bo.1 φ.left, L₂.canon bo.2 φ.right⟩
  | _, .andBin L₁ L₂, bo, φ => ⟨L₁.canon bo.1 φ.left, L₂.canon bo.2 φ.right⟩
  | _, .orK _ L, bo, φ =>
      let _ := L.totalLinearOrder bo
      let ds := (φ.disjuncts.map (L.canon bo)).mergeSort (fun a b => decide (a ≤ b))
      ⟨ds, by
        have hlen : ds.length = φ.disjuncts.length := by
          simp [ds, List.length_mergeSort]
        exact hlen.le.trans φ.length_le⟩
  | _, .andOmega L, bo, φ => by
      classical
      let _ := L.totalLinearOrder bo
      let cs := φ.conjuncts.map (L.canon bo)
      let S : Finset L.Form := cs.toFinset
      let M : Finset L.Form := S.filter (fun a => ∀ b ∈ S, b ≠ a → ¬ L.Subsumes b a)
      exact if hM : M.Nonempty then
        ⟨M.sort (· ≤ ·), by
          intro hnil
          obtain ⟨a, ha⟩ := hM
          have hmem : a ∈ M.sort (· ≤ ·) := (Finset.mem_sort _).mpr ha
          rw [hnil] at hmem
          cases hmem⟩
      else
        ⟨S.sort (· ≤ ·), by
          intro hnil
          obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil φ.conjuncts φ.ne_nil
          have hmem : L.canon bo c ∈ S.sort (· ≤ ·) :=
            (Finset.mem_sort _).mpr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩))
          rw [hnil] at hmem
          cases hmem⟩
  | _, .existsQ X L hX, bo, φ => ⟨canonQuantBody L bo hX (L.canon bo) φ.body⟩
  | _, .forallQ X L hX, bo, φ => ⟨canonQuantBody L bo hX (L.canon bo) φ.body⟩
  | _, .existsForallQ X L hX, bo, φ =>
      ⟨φ.quant, canonQuantBody L bo hX (L.canon bo) φ.body⟩

/-- Predicate stating that `φ` is canonical (`c_L(φ) = φ`, `main.tex:569`). -/
@[expose] def IsCanon {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    (φ : L.Form) : Prop :=
  L.canon bo φ = φ

/-- The set `𝐋` of all canonical formulas in `L` (`main.tex:632`). -/
@[expose] def canonSet {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder) :
    Set L.Form :=
  {φ : L.Form | L.IsCanon bo φ}

/-- Bundled induction invariants for Theorem 2 (`thm:canonicalization`) plus finiteness of `𝐋`. -/
private structure CanonProps {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder) : Prop
    where
  equiv : ∀ φ : L.Form, L.SubsumesEquiv (L.canon bo φ) φ
  decisive : ∀ φ ψ : L.Form, L.SubsumesEquiv φ ψ → L.canon bo φ = L.canon bo ψ
  ext_le : ∀ φ ψ : L.Form, L.IsCanon bo φ → L.IsCanon bo ψ → L.Subsumes φ ψ → L.TotalLE bo φ ψ
  finite_canon : (L.canonSet bo).Finite

private lemma canonProps_idempotent {bv : Finset V} {L : BoundedLang Sig V bv} {bo : L.BaseOrder}
    (hp : CanonProps L bo) (φ : L.Form) : L.IsCanon bo (L.canon bo φ) :=
  hp.decisive (L.canon bo φ) φ (hp.equiv φ)

private lemma canonProps_antisymm {bv : Finset V} {L : BoundedLang Sig V bv} {bo : L.BaseOrder}
    (hp : CanonProps L bo) {φ ψ : L.Form} (hφ : L.IsCanon bo φ) (hψ : L.IsCanon bo ψ)
    (h₁ : L.Subsumes φ ψ) (h₂ : L.Subsumes ψ φ) : φ = ψ := by
  rw [← hφ, ← hψ]
  exact hp.decisive φ ψ ⟨h₁, h₂⟩

private lemma canonProps_canon_le {bv : Finset V} {L : BoundedLang Sig V bv} {bo : L.BaseOrder}
    (hp : CanonProps L bo) {φ ψ : L.Form} (h : L.Subsumes φ ψ) :
    L.TotalLE bo (L.canon bo φ) (L.canon bo ψ) := by
  have hsub : L.Subsumes (L.canon bo φ) (L.canon bo ψ) :=
    L.subsumes_trans (hp.equiv φ).1 (L.subsumes_trans h (hp.equiv ψ).2)
  exact hp.ext_le _ _ (canonProps_idempotent hp φ) (canonProps_idempotent hp ψ) hsub

private lemma canonQuantBody_props {bv X : Finset V} (L : BoundedLang Sig V bv)
    (bo : L.BaseOrder) (hX : Disjoint X bv) (hp : CanonProps L bo) :
    (∀ φ : L.Form, ∃ π : Equiv.Perm X,
      canonQuantBody L bo hX (L.canon bo) φ =
        L.canon bo (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π) φ)) ∧
    (∀ φ : L.Form, ∀ π : Equiv.Perm X,
      L.TotalLE bo (canonQuantBody L bo hX (L.canon bo) φ)
        (L.canon bo (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π) φ))) ∧
    (∀ φ ψ : L.Form,
      (∃ π₁ : Equiv.Perm X,
        L.Subsumes φ (L.permAct (extendPerm X π₁) (extendPerm_fixes_of_disjoint hX π₁) ψ)) →
      (∃ π₂ : Equiv.Perm X,
        L.Subsumes ψ (L.permAct (extendPerm X π₂) (extendPerm_fixes_of_disjoint hX π₂) φ)) →
      canonQuantBody L bo hX (L.canon bo) φ = canonQuantBody L bo hX (L.canon bo) ψ) ∧
    (∀ φ ψ : L.Form,
      canonQuantBody L bo hX (L.canon bo) φ = φ →
      canonQuantBody L bo hX (L.canon bo) ψ = ψ →
      (∃ π : Equiv.Perm X,
        L.Subsumes φ (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π) ψ)) →
      L.TotalLE bo φ ψ) := by
  classical
  let _ := L.totalLinearOrder bo
  have hmem : ∀ φ : L.Form, ∃ π : Equiv.Perm X,
      canonQuantBody L bo hX (L.canon bo) φ =
        L.canon bo (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π) φ) := by
    intro φ
    have hmin_mem := Finset.min'_mem
      (Finset.univ.image fun π : Equiv.Perm X =>
        L.canon bo (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π) φ))
      ⟨_, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩⟩
    obtain ⟨π, _, hπ⟩ := Finset.mem_image.mp hmin_mem
    exact ⟨π, hπ.symm⟩
  have hle : ∀ φ : L.Form, ∀ π : Equiv.Perm X,
      L.TotalLE bo (canonQuantBody L bo hX (L.canon bo) φ)
        (L.canon bo (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π) φ)) := by
    intro φ π
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨π, Finset.mem_univ _, rfl⟩)
  have hdec : ∀ φ ψ : L.Form,
      (∃ π₁ : Equiv.Perm X,
        L.Subsumes φ (L.permAct (extendPerm X π₁) (extendPerm_fixes_of_disjoint hX π₁) ψ)) →
      (∃ π₂ : Equiv.Perm X,
        L.Subsumes ψ (L.permAct (extendPerm X π₂) (extendPerm_fixes_of_disjoint hX π₂) φ)) →
      canonQuantBody L bo hX (L.canon bo) φ = canonQuantBody L bo hX (L.canon bo) ψ := by
    rintro φ ψ ⟨π₁, hπ₁⟩ ⟨π₂, hπ₂⟩
    have hloop : L.Subsumes φ
        (L.permAct (extendPerm X (π₁ * π₂)) (extendPerm_fixes_of_disjoint hX (π₁ * π₂)) φ) := by
      have hstep := L.subsumes_permAct (extendPerm X π₁) (extendPerm_fixes_of_disjoint hX π₁) hπ₂
      rw [L.permAct_extendPerm_mul hX π₁ π₂ φ] at hstep
      exact L.subsumes_trans hπ₁ hstep
    have hpow : ∀ k : ℕ, L.Subsumes φ
        (L.permAct (extendPerm X ((π₁ * π₂) ^ k))
          (extendPerm_fixes_of_disjoint hX ((π₁ * π₂) ^ k)) φ) := by
      intro k
      induction k with
      | zero =>
        rw [L.permAct_extendPerm_congr hX (pow_zero _), L.permAct_extendPerm_one hX]
        exact L.subsumes_refl φ
      | succ k ihk =>
        have hstep := L.subsumes_permAct (extendPerm X ((π₁ * π₂) ^ k))
          (extendPerm_fixes_of_disjoint hX ((π₁ * π₂) ^ k)) hloop
        rw [L.permAct_extendPerm_mul hX ((π₁ * π₂) ^ k) (π₁ * π₂) φ,
          L.permAct_extendPerm_congr hX (pow_succ (π₁ * π₂) k).symm] at hstep
        exact L.subsumes_trans ihk hstep
    have hord_pos : 0 < orderOf (π₁ * π₂) := orderOf_pos (π₁ * π₂)
    have hback : L.Subsumes
        (L.permAct (extendPerm X (π₁ * π₂)) (extendPerm_fixes_of_disjoint hX (π₁ * π₂)) φ) φ := by
      have h1 := L.subsumes_permAct (extendPerm X (π₁ * π₂))
        (extendPerm_fixes_of_disjoint hX (π₁ * π₂)) (hpow (orderOf (π₁ * π₂) - 1))
      rw [L.permAct_extendPerm_mul hX (π₁ * π₂) ((π₁ * π₂) ^ (orderOf (π₁ * π₂) - 1)) φ] at h1
      have hpow_one : (π₁ * π₂) * (π₁ * π₂) ^ (orderOf (π₁ * π₂) - 1) = 1 := by
        rw [← pow_succ', Nat.sub_add_cancel hord_pos, pow_orderOf_eq_one]
      rw [L.permAct_extendPerm_congr hX hpow_one, L.permAct_extendPerm_one hX] at h1
      exact h1
    have hstep2 : L.Subsumes
        (L.permAct (extendPerm X π₁) (extendPerm_fixes_of_disjoint hX π₁) ψ) φ := by
      have hs := L.subsumes_permAct (extendPerm X π₁) (extendPerm_fixes_of_disjoint hX π₁) hπ₂
      rw [L.permAct_extendPerm_mul hX π₁ π₂ φ] at hs
      exact L.subsumes_trans hs hback
    have hequiv : L.SubsumesEquiv φ
        (L.permAct (extendPerm X π₁) (extendPerm_fixes_of_disjoint hX π₁) ψ) := ⟨hπ₁, hstep2⟩
    have himg : (Finset.univ.image fun σ : Equiv.Perm X =>
        L.canon bo (L.permAct (extendPerm X σ) (extendPerm_fixes_of_disjoint hX σ) φ)) =
      (Finset.univ.image fun τ : Equiv.Perm X =>
        L.canon bo (L.permAct (extendPerm X τ) (extendPerm_fixes_of_disjoint hX τ) ψ)) := by
      ext θ
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨σ, rfl⟩
        refine ⟨σ * π₁, ?_⟩
        symm
        apply hp.decisive
        have hsub1 := L.subsumes_permAct (extendPerm X σ) (extendPerm_fixes_of_disjoint hX σ)
          hequiv.1
        have hsub2 := L.subsumes_permAct (extendPerm X σ) (extendPerm_fixes_of_disjoint hX σ)
          hequiv.2
        rw [L.permAct_extendPerm_mul hX σ π₁ ψ] at hsub1 hsub2
        exact ⟨hsub1, hsub2⟩
      · rintro ⟨τ, rfl⟩
        refine ⟨τ * π₁⁻¹, ?_⟩
        apply hp.decisive
        have hsub1 := L.subsumes_permAct (extendPerm X (τ * π₁⁻¹))
          (extendPerm_fixes_of_disjoint hX (τ * π₁⁻¹)) hequiv.1
        have hsub2 := L.subsumes_permAct (extendPerm X (τ * π₁⁻¹))
          (extendPerm_fixes_of_disjoint hX (τ * π₁⁻¹)) hequiv.2
        rw [L.permAct_extendPerm_mul hX (τ * π₁⁻¹) π₁ ψ,
          L.permAct_extendPerm_congr hX (inv_mul_cancel_right τ π₁)] at hsub1 hsub2
        exact ⟨hsub1, hsub2⟩
    unfold canonQuantBody
    simp only [himg]
  have hext : ∀ φ ψ : L.Form,
      canonQuantBody L bo hX (L.canon bo) φ = φ →
      canonQuantBody L bo hX (L.canon bo) ψ = ψ →
      (∃ π : Equiv.Perm X,
        L.Subsumes φ (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π) ψ)) →
      L.TotalLE bo φ ψ := by
    rintro φ ψ hφ hψ ⟨π, hπ⟩
    have hψ_canon : L.IsCanon bo ψ := by
      obtain ⟨σ, hσ⟩ := hmem ψ
      rw [← hψ, hσ]
      exact canonProps_idempotent hp _
    have hinv_sub : L.Subsumes
        (L.permAct (extendPerm X π⁻¹) (extendPerm_fixes_of_disjoint hX π⁻¹) φ) ψ := by
      have hs := L.subsumes_permAct (extendPerm X π⁻¹) (extendPerm_fixes_of_disjoint hX π⁻¹) hπ
      rw [L.permAct_extendPerm_mul hX π⁻¹ π ψ,
        L.permAct_extendPerm_congr hX (inv_mul_cancel π), L.permAct_extendPerm_one hX] at hs
      exact hs
    have h1 : L.TotalLE bo φ
        (L.canon bo (L.permAct (extendPerm X π⁻¹) (extendPerm_fixes_of_disjoint hX π⁻¹) φ)) := by
      simpa [hφ] using hle φ π⁻¹
    have h2 : L.TotalLE bo
        (L.canon bo (L.permAct (extendPerm X π⁻¹) (extendPerm_fixes_of_disjoint hX π⁻¹) φ)) ψ := by
      rw [← hψ_canon]
      exact canonProps_canon_le hp hinv_sub
    exact le_trans h1 h2
  exact ⟨hmem, hle, hdec, hext⟩

private lemma canonQuantBody_equiv {bv X : Finset V} (L : BoundedLang Sig V bv)
    (bo : L.BaseOrder) (hX : Disjoint X bv) (hp : CanonProps L bo) (φ : L.Form)
    (hmem : ∃ π : Equiv.Perm X,
      canonQuantBody L bo hX (L.canon bo) φ =
        L.canon bo (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π) φ)) :
    (∃ π : Equiv.Perm X,
      L.Subsumes (canonQuantBody L bo hX (L.canon bo) φ)
        (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π) φ)) ∧
    (∃ π : Equiv.Perm X,
      L.Subsumes φ (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π)
        (canonQuantBody L bo hX (L.canon bo) φ))) := by
  obtain ⟨π, hπ⟩ := hmem
  constructor
  · refine ⟨π, ?_⟩
    rw [hπ]
    exact (hp.equiv _).1
  · refine ⟨π⁻¹, ?_⟩
    have hstep := L.subsumes_permAct (extendPerm X π⁻¹) (extendPerm_fixes_of_disjoint hX π⁻¹)
      (hp.equiv (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π) φ)).2
    rw [L.permAct_extendPerm_mul hX π⁻¹ π φ,
      L.permAct_extendPerm_congr hX (inv_mul_cancel π), L.permAct_extendPerm_one hX] at hstep
    rwa [hπ]

private theorem canonProps_all : ∀ {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder),
    CanonProps L bo
  | _, .base A hfin _, bo => by
    let _ := bo.lin
    refine ⟨fun φ => (BoundedLang.base A hfin _).subsumesEquiv_refl φ, ?_, ?_, ?_⟩
    · intro φ ψ h
      rcases h.1 with hbot | rfl
      · rcases h.2 with hbot' | rfl
        · exact BaseForm.ext (hbot.trans hbot'.symm)
        · rfl
      · rfl
    · intro φ ψ _ _ hsub
      rcases hsub with hbot | rfl
      · have hφ : φ = ⟨⊥, Or.inl rfl⟩ := BaseForm.ext hbot
        rw [hφ]
        exact bo.bot_le ψ
      · exact le_refl φ
    · have hsub : Set.Finite ({⊥} ∪ A : Set (Sig.Formula V)) :=
        (Set.finite_singleton ⊥).union hfin
      have _ : Finite ({⊥} ∪ A : Set (Sig.Formula V)) := hsub.to_subtype
      have _ : Finite (BaseForm Sig V A) := by
        refine Finite.of_injective (fun x : BaseForm Sig V A =>
          (⟨x.val, by
            rcases x.mem with h | h
            · exact Set.mem_union_left A (Set.mem_singleton_iff.mpr h)
            · exact Set.mem_union_right _ h⟩ : ({⊥} ∪ A : Set (Sig.Formula V)))) ?_
        intro a b hab
        exact BaseForm.ext (congrArg Subtype.val hab)
      exact Set.toFinite _
  | _, .orBin L₁ L₂, bo => by
    have hp₁ := canonProps_all L₁ bo.1
    have hp₂ := canonProps_all L₂ bo.2
    let _ := L₁.totalLinearOrder bo.1
    let _ := L₂.totalLinearOrder bo.2
    refine ⟨fun φ => ⟨⟨(hp₁.equiv φ.left).1, (hp₂.equiv φ.right).1⟩,
      ⟨(hp₁.equiv φ.left).2, (hp₂.equiv φ.right).2⟩⟩, ?_, ?_, ?_⟩
    · intro φ ψ h
      exact BinForm.ext (hp₁.decisive _ _ ⟨h.1.1, h.2.1⟩) (hp₂.decisive _ _ ⟨h.1.2, h.2.2⟩)
    · intro φ ψ hφ hψ hsub
      have hφ₁ : L₁.IsCanon bo.1 φ.left := congrArg BinForm.left hφ
      have hφ₂ : L₂.IsCanon bo.2 φ.right := congrArg BinForm.right hφ
      have hψ₁ : L₁.IsCanon bo.1 ψ.left := congrArg BinForm.left hψ
      have hψ₂ : L₂.IsCanon bo.2 ψ.right := congrArg BinForm.right hψ
      have hle₁ : φ.left ≤ ψ.left := hp₁.ext_le _ _ hφ₁ hψ₁ hsub.1
      have hle₂ : φ.right ≤ ψ.right := hp₂.ext_le _ _ hφ₂ hψ₂ hsub.2
      exact liftLinearOrder_le_of_le _ _ _ (lexProdLinearOrder_le_of_le _ _ hle₁ hle₂)
    · have hsub : (BoundedLang.orBin L₁ L₂).canonSet bo ⊆
          (fun p : L₁.Form × L₂.Form => BinForm.mk p.1 p.2) ''
            (L₁.canonSet bo.1 ×ˢ L₂.canonSet bo.2) := by
        intro φ hφ
        exact ⟨(φ.left, φ.right), ⟨congrArg BinForm.left hφ, congrArg BinForm.right hφ⟩, rfl⟩
      exact ((hp₁.finite_canon.prod hp₂.finite_canon).image _).subset hsub
  | _, .andBin L₁ L₂, bo => by
    have hp₁ := canonProps_all L₁ bo.1
    have hp₂ := canonProps_all L₂ bo.2
    let _ := L₁.totalLinearOrder bo.1
    let _ := L₂.totalLinearOrder bo.2
    refine ⟨fun φ => ⟨⟨(hp₁.equiv φ.left).1, (hp₂.equiv φ.right).1⟩,
      ⟨(hp₁.equiv φ.left).2, (hp₂.equiv φ.right).2⟩⟩, ?_, ?_, ?_⟩
    · intro φ ψ h
      exact BinForm.ext (hp₁.decisive _ _ ⟨h.1.1, h.2.1⟩) (hp₂.decisive _ _ ⟨h.1.2, h.2.2⟩)
    · intro φ ψ hφ hψ hsub
      have hφ₁ : L₁.IsCanon bo.1 φ.left := congrArg BinForm.left hφ
      have hφ₂ : L₂.IsCanon bo.2 φ.right := congrArg BinForm.right hφ
      have hψ₁ : L₁.IsCanon bo.1 ψ.left := congrArg BinForm.left hψ
      have hψ₂ : L₂.IsCanon bo.2 ψ.right := congrArg BinForm.right hψ
      have hle₁ : φ.left ≤ ψ.left := hp₁.ext_le _ _ hφ₁ hψ₁ hsub.1
      have hle₂ : φ.right ≤ ψ.right := hp₂.ext_le _ _ hφ₂ hψ₂ hsub.2
      exact liftLinearOrder_le_of_le _ _ _ (lexProdLinearOrder_le_of_le _ _ hle₁ hle₂)
    · have hsub : (BoundedLang.andBin L₁ L₂).canonSet bo ⊆
          (fun p : L₁.Form × L₂.Form => BinForm.mk p.1 p.2) ''
            (L₁.canonSet bo.1 ×ˢ L₂.canonSet bo.2) := by
        intro φ hφ
        exact ⟨(φ.left, φ.right), ⟨congrArg BinForm.left hφ, congrArg BinForm.right hφ⟩, rfl⟩
      exact ((hp₁.finite_canon.prod hp₂.finite_canon).image _).subset hsub
  | _, .orK k L, bo => by
    have hp := canonProps_all L bo
    let lin := L.totalLinearOrder bo
    let _ := lin
    have hdisj : ∀ φ : (BoundedLang.orK k L).Form,
        ((BoundedLang.orK k L).canon bo φ).disjuncts =
          (φ.disjuncts.map (L.canon bo)).mergeSort (fun a b => decide (a ≤ b)) :=
      fun _ => rfl
    have hequiv : ∀ φ : (BoundedLang.orK k L).Form,
        (BoundedLang.orK k L).SubsumesEquiv ((BoundedLang.orK k L).canon bo φ) φ := by
      intro φ
      have hperm : ((BoundedLang.orK k L).canon bo φ).disjuncts.Perm
          (φ.disjuncts.map (L.canon bo)) := by
        rw [hdisj]
        exact List.mergeSort_perm _ _
      obtain ⟨e, he⟩ := list_perm_exists_equiv_getElem hperm
      have hmap_len : (φ.disjuncts.map (L.canon bo)).length = φ.disjuncts.length :=
        List.length_map _
      let f : Fin ((BoundedLang.orK k L).canon bo φ).disjuncts.length →
          Fin φ.disjuncts.length := fun i => (e i).cast hmap_len
      have hf_inj : Function.Injective f := (Fin.cast_injective _).comp e.injective
      let g : Fin φ.disjuncts.length →
          Fin ((BoundedLang.orK k L).canon bo φ).disjuncts.length :=
        fun j => e.symm (j.cast hmap_len.symm)
      have hg_inj : Function.Injective g := e.symm.injective.comp (Fin.cast_injective _)
      refine ⟨⟨f, hf_inj, fun i => ?_⟩, ⟨g, hg_inj, fun j => ?_⟩⟩
      · have hget : ((BoundedLang.orK k L).canon bo φ).disjuncts[i] =
            L.canon bo φ.disjuncts[f i] := by
          have h1 := he i
          simpa [f, List.getElem_map] using h1
        rw [hget]
        exact (hp.equiv _).1
      · have hget : ((BoundedLang.orK k L).canon bo φ).disjuncts[g j] =
            L.canon bo φ.disjuncts[j] := by
          have h1 := he (g j)
          simp only [g, Equiv.apply_symm_apply] at h1
          simpa [List.getElem_map] using h1
        rw [hget]
        exact (hp.equiv _).2
    have hcanon_char : ∀ φ : (BoundedLang.orK k L).Form,
        (∀ d ∈ ((BoundedLang.orK k L).canon bo φ).disjuncts, L.IsCanon bo d) ∧
        (((BoundedLang.orK k L).canon bo φ).disjuncts.Pairwise (· ≤ ·)) := by
      intro φ
      refine ⟨?_, ?_⟩
      · intro d hd
        rw [hdisj] at hd
        have hmem := (List.mergeSort_perm (φ.disjuncts.map (L.canon bo)) _).mem_iff.mp hd
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hmem
        exact canonProps_idempotent hp x
      · rw [hdisj]
        exact List.pairwise_mergeSort' (r := (· ≤ ·)) (φ.disjuncts.map (L.canon bo))
    have hdec : ∀ φ ψ : (BoundedLang.orK k L).Form,
        (BoundedLang.orK k L).SubsumesEquiv φ ψ →
        (BoundedLang.orK k L).canon bo φ = (BoundedLang.orK k L).canon bo ψ := by
      intro φ ψ h
      let cφ := (BoundedLang.orK k L).canon bo φ
      let cψ := (BoundedLang.orK k L).canon bo ψ
      have hc : (BoundedLang.orK k L).SubsumesEquiv cφ cψ :=
        (BoundedLang.orK k L).subsumesEquiv_trans (hequiv φ)
          ((BoundedLang.orK k L).subsumesEquiv_trans h
            ((BoundedLang.orK k L).subsumesEquiv_symm (hequiv ψ)))
      rcases hc.1 with ⟨m₁, hinj₁, hm₁⟩
      rcases hc.2 with ⟨m₂, hinj₂, hm₂⟩
      have hlen : cφ.disjuncts.length = cψ.disjuncts.length := by
        have h1 : cφ.disjuncts.length ≤ cψ.disjuncts.length := by
          simpa using Fintype.card_le_of_injective m₁ hinj₁
        have h2 : cψ.disjuncts.length ≤ cφ.disjuncts.length := by
          simpa using Fintype.card_le_of_injective m₂ hinj₂
        omega
      let g : Fin cφ.disjuncts.length → Fin cφ.disjuncts.length := m₂ ∘ m₁
      have hg_bij : Function.Bijective g :=
        Finite.injective_iff_bijective.mp (hinj₂.comp hinj₁)
      let e : Equiv.Perm (Fin cφ.disjuncts.length) := Equiv.ofBijective g hg_bij
      have hstep : ∀ i : Fin cφ.disjuncts.length,
          L.Subsumes cφ.disjuncts[i] cφ.disjuncts[e i] := fun i =>
        L.subsumes_trans (hm₁ i) (hm₂ (m₁ i))
      have hpow : ∀ n (i : Fin cφ.disjuncts.length),
          L.Subsumes cφ.disjuncts[i] cφ.disjuncts[(e ^ n) i] := by
        intro n
        induction n with
        | zero => intro i; simpa using L.subsumes_refl _
        | succ n ihn =>
          intro i
          have hpow_step : (e ^ (n + 1)) i = (e ^ n) (e i) := by
            rw [pow_succ]
            rfl
          simpa [hpow_step] using L.subsumes_trans (hstep i) (ihn (e i))
      have heq_elem : ∀ i : Fin cφ.disjuncts.length, cφ.disjuncts[i] = cψ.disjuncts[m₁ i] := by
        intro i
        have hord_pos : 0 < orderOf e := orderOf_pos e
        have hback : L.Subsumes cψ.disjuncts[m₁ i] cφ.disjuncts[i] := by
          have h1 := L.subsumes_trans (hm₂ (m₁ i)) (hpow (orderOf e - 1) (e i))
          have hcyc : (e ^ (orderOf e - 1)) (e i) = i := by
            have hpow_eq : (e ^ (orderOf e - 1) * e) i = i := by
              rw [← pow_succ, Nat.sub_add_cancel hord_pos, pow_orderOf_eq_one]
              rfl
            exact hpow_eq
          simpa [hcyc] using h1
        exact canonProps_antisymm hp
          ((hcanon_char φ).1 _ (List.getElem_mem _))
          ((hcanon_char ψ).1 _ (List.getElem_mem _))
          (hm₁ i) hback
      have hm₁_bij : Function.Bijective m₁ := by
        refine ⟨hinj₁, ?_⟩
        have hsurj : Function.Bijective (fun i : Fin cφ.disjuncts.length =>
            (m₁ i).cast hlen.symm) :=
          Finite.injective_iff_bijective.mp ((Fin.cast_injective _).comp hinj₁)
        intro j
        obtain ⟨i, hi⟩ := hsurj.2 (j.cast hlen.symm)
        exact ⟨i, by simpa using congrArg (Fin.cast hlen) hi⟩
      have hperm : cφ.disjuncts.Perm cψ.disjuncts :=
        list_perm_of_equiv_getElem (Equiv.ofBijective m₁ hm₁_bij) heq_elem
      exact OrKForm.ext (hperm.eq_of_pairwise' (hcanon_char φ).2 (hcanon_char ψ).2)
    have hext : ∀ φ ψ : (BoundedLang.orK k L).Form,
        (BoundedLang.orK k L).IsCanon bo φ → (BoundedLang.orK k L).IsCanon bo ψ →
        (BoundedLang.orK k L).Subsumes φ ψ →
        (BoundedLang.orK k L).TotalLE bo φ ψ := by
      intro φ ψ hφ hψ hsub
      rcases hsub with ⟨m, hinj, hm⟩
      have hsortφ : φ.disjuncts.Pairwise lin.le := hφ ▸ (hcanon_char φ).2
      have hsortψ : ψ.disjuncts.Pairwise lin.le := hψ ▸ (hcanon_char ψ).2
      have hcanφ : ∀ d ∈ φ.disjuncts, L.IsCanon bo d := hφ ▸ (hcanon_char φ).1
      have hcanψ : ∀ d ∈ ψ.disjuncts, L.IsCanon bo d := hψ ▸ (hcanon_char ψ).1
      have hle_m : ∀ i : Fin φ.disjuncts.length, lin.le φ.disjuncts[i] ψ.disjuncts[m i] :=
        fun i => hp.ext_le _ _ (hcanφ _ (List.getElem_mem _)) (hcanψ _ (List.getElem_mem _)) (hm i)
      have hrlex := rlexLE_of_inj_le lin hsortφ hsortψ m hinj hle_m
      exact liftLinearOrder_le_of_le _ _ _ hrlex
    have hfin : ((BoundedLang.orK k L).canonSet bo).Finite := by
      have hsub : (BoundedLang.orK k L).canonSet bo ⊆
          (fun l : {l : List L.Form // l.length ≤ k} => OrKForm.mk l.1 l.2) ''
            {l : {l : List L.Form // l.length ≤ k} | ∀ d ∈ l.1, d ∈ L.canonSet bo} := by
        intro φ hφ
        refine ⟨⟨φ.disjuncts, φ.length_le⟩, fun d hd => ?_, rfl⟩
        exact (hφ ▸ (hcanon_char φ).1) d hd
      have hlist_fin : ({l : List L.Form | l.length ≤ k ∧ ∀ d ∈ l, d ∈ L.canonSet bo}).Finite := by
        have hstep : ∀ n : ℕ,
            ({l : List L.Form | l.length ≤ n ∧ ∀ d ∈ l, d ∈ L.canonSet bo}).Finite := by
          intro n
          induction n with
          | zero =>
            refine (Set.finite_singleton []).subset ?_
            rintro l ⟨hlen, _⟩
            exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
          | succ n ihn =>
            have hsub' : {l : List L.Form | l.length ≤ n + 1 ∧ ∀ d ∈ l, d ∈ L.canonSet bo} ⊆
                {[]} ∪ (fun p : L.Form × List L.Form => p.1 :: p.2) ''
                  (L.canonSet bo ×ˢ
                    {l : List L.Form | l.length ≤ n ∧ ∀ d ∈ l, d ∈ L.canonSet bo}) := by
              rintro (_ | ⟨a, tl⟩) ⟨hlen, hmem⟩
              · exact Or.inl rfl
              · right
                refine ⟨(a, tl), ⟨hmem a List.mem_cons_self, Nat.le_of_succ_le_succ hlen,
                  fun d hd => hmem d (List.mem_cons_of_mem a hd)⟩, rfl⟩
            exact ((Set.finite_singleton []).union
              ((hp.finite_canon.prod ihn).image _)).subset hsub'
        exact hstep k
      have hsub_fin : ({l : {l : List L.Form // l.length ≤ k} |
          ∀ d ∈ l.1, d ∈ L.canonSet bo}).Finite := by
        refine Set.Finite.of_finite_image (f := Subtype.val) ?_ (Subtype.val_injective.injOn)
        refine hlist_fin.subset ?_
        rintro _ ⟨l, hl, rfl⟩
        exact ⟨l.2, hl⟩
      exact (hsub_fin.image _).subset hsub
    exact ⟨hequiv, hdec, hext, hfin⟩
  | _, .andOmega L, bo => by
    classical
    have hp := canonProps_all L bo
    let lin := L.totalLinearOrder bo
    let _ := lin
    have hM_nonempty : ∀ φ : (BoundedLang.andOmega L).Form,
        let S : Finset L.Form := (φ.conjuncts.map (L.canon bo)).toFinset
        (S.filter (fun a => ∀ b ∈ S, b ≠ a → ¬ L.Subsumes b a)).Nonempty := by
      intro φ
      let S : Finset L.Form := (φ.conjuncts.map (L.canon bo)).toFinset
      obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil φ.conjuncts φ.ne_nil
      have hcS : L.canon bo c ∈ (S : Set L.Form) :=
        Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩))
      have hS_can : ∀ a ∈ (S : Set L.Form), L.IsCanon bo a := by
        intro a ha
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_coe.mp ha))
        exact canonProps_idempotent hp x
      obtain ⟨m, hm, _⟩ := exists_min_of_finite S.finite_toSet
        (fun a _ => L.subsumes_refl a)
        (fun _ _ _ _ _ _ => L.subsumes_trans)
        (fun a ha b hb => canonProps_antisymm hp (hS_can a ha) (hS_can b hb)) hcS
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hm.1,
        fun b hb hne => hm.2 b (Finset.mem_coe.mpr hb) hne⟩⟩
    have hcanon_eq : ∀ φ : (BoundedLang.andOmega L).Form,
        ((BoundedLang.andOmega L).canon bo φ).conjuncts =
        let S : Finset L.Form := (φ.conjuncts.map (L.canon bo)).toFinset
        (S.filter (fun a => ∀ b ∈ S, b ≠ a → ¬ L.Subsumes b a)).sort (· ≤ ·) := by
      intro φ
      simp only [canon, hM_nonempty φ, ↓reduceDIte]
    have hcanon_props : ∀ φ : (BoundedLang.andOmega L).Form,
        let cs := ((BoundedLang.andOmega L).canon bo φ).conjuncts
        (∀ c ∈ cs, L.IsCanon bo c) ∧
        cs.Pairwise (· < ·) ∧
        cs.Pairwise (fun a b => ¬ L.Subsumes a b) ∧
        IsAntichain L.Subsumes {c | c ∈ cs} := by
      intro φ
      let S : Finset L.Form := (φ.conjuncts.map (L.canon bo)).toFinset
      let M : Finset L.Form := S.filter (fun a => ∀ b ∈ S, b ≠ a → ¬ L.Subsumes b a)
      have hcs : ((BoundedLang.andOmega L).canon bo φ).conjuncts = M.sort (· ≤ ·) :=
        hcanon_eq φ
      rw [hcs]
      have hnodup : (M.sort (· ≤ ·)).Nodup := Finset.sort_nodup M (· ≤ ·)
      have hpw_le : (M.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort M (· ≤ ·)
      have hpw_lt : (M.sort (· ≤ ·)).Pairwise (· < ·) := by
        refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
        have hle := List.pairwise_iff_getElem.mp hpw_le i j hi hj hij
        have hne : (M.sort (· ≤ ·))[i] ≠ (M.sort (· ≤ ·))[j] :=
          fun heq => Nat.ne_of_lt hij
            (congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnodup
              (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))
        exact lt_of_le_of_ne hle hne
      have hanti : IsAntichain L.Subsumes {c | c ∈ M.sort (· ≤ ·)} := by
        intro a ha b hb hne hab
        have haM : a ∈ M := (Finset.mem_sort _).mp ha
        have hbM : b ∈ M := (Finset.mem_sort _).mp hb
        exact (Finset.mem_filter.mp hbM).2 a (Finset.mem_filter.mp haM).1 hne hab
      have hpw_anti : (M.sort (· ≤ ·)).Pairwise (fun a b => ¬ L.Subsumes a b) := by
        refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
        have hne : (M.sort (· ≤ ·))[i] ≠ (M.sort (· ≤ ·))[j] :=
          fun heq => Nat.ne_of_lt hij
            (congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnodup
              (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))
        exact hanti (List.getElem_mem hi) (List.getElem_mem hj) hne
      refine ⟨fun c hc => ?_, hpw_lt, hpw_anti, hanti⟩
      have hcS : c ∈ S := (Finset.mem_filter.mp ((Finset.mem_sort _).mp hc)).1
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hcS)
      exact canonProps_idempotent hp x
    have hequiv : ∀ φ : (BoundedLang.andOmega L).Form,
        (BoundedLang.andOmega L).SubsumesEquiv ((BoundedLang.andOmega L).canon bo φ) φ := by
      intro φ
      let S : Finset L.Form := (φ.conjuncts.map (L.canon bo)).toFinset
      let M : Finset L.Form := S.filter (fun a => ∀ b ∈ S, b ≠ a → ¬ L.Subsumes b a)
      have hcs : ((BoundedLang.andOmega L).canon bo φ).conjuncts = M.sort (· ≤ ·) :=
        hcanon_eq φ
      have hS_can : ∀ a ∈ (S : Set L.Form), L.IsCanon bo a := by
        intro a ha
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_coe.mp ha))
        exact canonProps_idempotent hp x
      constructor
      · have hex : ∀ i : Fin φ.conjuncts.length,
            ∃ j : Fin ((BoundedLang.andOmega L).canon bo φ).conjuncts.length,
              L.Subsumes ((BoundedLang.andOmega L).canon bo φ).conjuncts[j] φ.conjuncts[i] := by
          intro i
          have hmemS : L.canon bo φ.conjuncts[i] ∈ (S : Set L.Form) :=
            Finset.mem_coe.mpr (List.mem_toFinset.mpr
              (List.mem_map.mpr ⟨φ.conjuncts[i], List.getElem_mem _, rfl⟩))
          obtain ⟨m, hm, hmsub⟩ := exists_min_of_finite S.finite_toSet
            (fun a _ => L.subsumes_refl a)
            (fun _ _ _ _ _ _ => L.subsumes_trans)
            (fun a ha b hb => canonProps_antisymm hp (hS_can a ha) (hS_can b hb)) hmemS
          have hmM : m ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hm.1,
            fun b hb hne => hm.2 b (Finset.mem_coe.mpr hb) hne⟩
          have hm_cs : m ∈ ((BoundedLang.andOmega L).canon bo φ).conjuncts := by
            rw [hcs]; exact (Finset.mem_sort _).mpr hmM
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm_cs
          exact ⟨⟨j, hj⟩, L.subsumes_trans hmsub (hp.equiv _).1⟩
        exact ⟨fun i => (hex i).choose, fun i => (hex i).choose_spec⟩
      · have hex : ∀ j : Fin ((BoundedLang.andOmega L).canon bo φ).conjuncts.length,
            ∃ i : Fin φ.conjuncts.length,
              L.Subsumes φ.conjuncts[i] ((BoundedLang.andOmega L).canon bo φ).conjuncts[j] := by
          intro j
          have hjM : ((BoundedLang.andOmega L).canon bo φ).conjuncts[j] ∈ M := by
            have hmem : ((BoundedLang.andOmega L).canon bo φ).conjuncts[j] ∈ M.sort (· ≤ ·) := by
              rw [← hcs]
              exact List.getElem_mem j.2
            exact (Finset.mem_sort _).mp hmem
          have hjS := (Finset.mem_filter.mp hjM).1
          obtain ⟨x, hx, hxeq⟩ := List.mem_map.mp (List.mem_toFinset.mp hjS)
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
          exact ⟨⟨i, hi⟩, hxeq ▸ (hp.equiv _).2⟩
        exact ⟨fun j => (hex j).choose, fun j => (hex j).choose_spec⟩
    have hdec : ∀ φ ψ : (BoundedLang.andOmega L).Form,
        (BoundedLang.andOmega L).SubsumesEquiv φ ψ →
        (BoundedLang.andOmega L).canon bo φ = (BoundedLang.andOmega L).canon bo ψ := by
      intro φ ψ h
      let cφ := (BoundedLang.andOmega L).canon bo φ
      let cψ := (BoundedLang.andOmega L).canon bo ψ
      have hc : (BoundedLang.andOmega L).SubsumesEquiv cφ cψ :=
        (BoundedLang.andOmega L).subsumesEquiv_trans (hequiv φ)
          ((BoundedLang.andOmega L).subsumesEquiv_trans h
            ((BoundedLang.andOmega L).subsumesEquiv_symm (hequiv ψ)))
      rcases hc.1 with ⟨m₁, hm₁⟩
      rcases hc.2 with ⟨m₂, hm₂⟩
      have hmem_iff : ∀ a : L.Form, a ∈ cφ.conjuncts ↔ a ∈ cψ.conjuncts := by
        intro a
        constructor
        · intro ha
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
          let j := m₂ ⟨i, hi⟩
          let i' := m₁ j
          have hsub : L.Subsumes cφ.conjuncts[i'] cφ.conjuncts[i] :=
            L.subsumes_trans (hm₁ j) (hm₂ ⟨i, hi⟩)
          have heqi : cφ.conjuncts[i'] = cφ.conjuncts[i] :=
            (hcanon_props φ).2.2.2.eq (List.getElem_mem _) (List.getElem_mem _) hsub
          have heqa : cφ.conjuncts[i] = cψ.conjuncts[j] :=
            canonProps_antisymm hp
              ((hcanon_props φ).1 _ (List.getElem_mem _))
              ((hcanon_props ψ).1 _ (List.getElem_mem _))
              (heqi ▸ hm₁ j) (hm₂ ⟨i, hi⟩)
          rw [heqa]
          exact List.getElem_mem _
        · intro ha
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
          let i := m₁ ⟨j, hj⟩
          let j' := m₂ i
          have hsub : L.Subsumes cψ.conjuncts[j'] cψ.conjuncts[j] :=
            L.subsumes_trans (hm₂ i) (hm₁ ⟨j, hj⟩)
          have heqj : cψ.conjuncts[j'] = cψ.conjuncts[j] :=
            (hcanon_props ψ).2.2.2.eq (List.getElem_mem _) (List.getElem_mem _) hsub
          have heqa : cψ.conjuncts[j] = cφ.conjuncts[i] :=
            canonProps_antisymm hp
              ((hcanon_props ψ).1 _ (List.getElem_mem _))
              ((hcanon_props φ).1 _ (List.getElem_mem _))
              (heqj ▸ hm₂ i) (hm₁ ⟨j, hj⟩)
          rw [heqa]
          exact List.getElem_mem _
      exact AndOmegaForm.ext
        (List.Pairwise.eq_of_mem_iff (hcanon_props φ).2.1 (hcanon_props ψ).2.1 hmem_iff)
    have hext : ∀ φ ψ : (BoundedLang.andOmega L).Form,
        (BoundedLang.andOmega L).IsCanon bo φ →
        (BoundedLang.andOmega L).IsCanon bo ψ →
        (BoundedLang.andOmega L).Subsumes φ ψ →
        (BoundedLang.andOmega L).TotalLE bo φ ψ := by
      intro φ ψ hφ hψ hsub
      rcases hsub with ⟨m, hm⟩
      have hcanφ : ∀ c ∈ φ.conjuncts, L.IsCanon bo c := hφ ▸ (hcanon_props φ).1
      have hcanψ : ∀ c ∈ ψ.conjuncts, L.IsCanon bo c := hψ ▸ (hcanon_props ψ).1
      have hsortφ : φ.conjuncts.Pairwise (· < ·) := hφ ▸ (hcanon_props φ).2.1
      have hsortψ : ψ.conjuncts.Pairwise (· < ·) := hψ ▸ (hcanon_props ψ).2.1
      have hantiψ : ψ.conjuncts.Pairwise (fun a b => ¬ L.Subsumes a b) :=
        hψ ▸ (hcanon_props ψ).2.2.1
      have hand := andLexLE_of_subsumes_antichain lin
        (fun a b => L.IsCanon bo a ∧ L.IsCanon bo b ∧ L.Subsumes a b)
        (fun a b h => hp.ext_le a b h.1 h.2.1 h.2.2) hsortφ hsortψ
        (hantiψ.imp fun hab h => hab h.2.2)
        (fun b hb => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
          exact ⟨φ.conjuncts[m ⟨j, hj⟩], List.getElem_mem _,
            hcanφ _ (List.getElem_mem _), hcanψ _ (List.getElem_mem _), hm ⟨j, hj⟩⟩)
      exact liftLinearOrder_le_of_le _ _ _ hand
    have hfin : ((BoundedLang.andOmega L).canonSet bo).Finite := by
      have _ : Finite (L.canonSet bo) := hp.finite_canon.to_subtype
      let toSub : (BoundedLang.andOmega L).canonSet bo → Set (L.canonSet bo) :=
        fun φ => {x : L.canonSet bo | x.1 ∈ φ.1.conjuncts}
      have hinj : Function.Injective toSub := by
        rintro ⟨φ, hφ⟩ ⟨ψ, hψ⟩ heq
        apply Subtype.ext
        apply AndOmegaForm.ext
        have hpwφ : φ.conjuncts.Pairwise (· < ·) := by
          have h := (hcanon_props φ).2.1
          rwa [show ((BoundedLang.andOmega L).canon bo φ) = φ from hφ] at h
        have hpwψ : ψ.conjuncts.Pairwise (· < ·) := by
          have h := (hcanon_props ψ).2.1
          rwa [show ((BoundedLang.andOmega L).canon bo ψ) = ψ from hψ] at h
        refine List.Pairwise.eq_of_mem_iff hpwφ hpwψ fun a => ?_
        constructor
        · intro ha
          have ha_can : L.IsCanon bo a := by
            have h := (hcanon_props φ).1
            rw [show ((BoundedLang.andOmega L).canon bo φ) = φ from hφ] at h
            exact h a ha
          have hmem : (⟨a, ha_can⟩ : L.canonSet bo) ∈ toSub ⟨φ, hφ⟩ := ha
          rw [heq] at hmem
          exact hmem
        · intro ha
          have ha_can : L.IsCanon bo a := by
            have h := (hcanon_props ψ).1
            rw [show ((BoundedLang.andOmega L).canon bo ψ) = ψ from hψ] at h
            exact h a ha
          have hmem : (⟨a, ha_can⟩ : L.canonSet bo) ∈ toSub ⟨ψ, hψ⟩ := ha
          rw [← heq] at hmem
          exact hmem
      have _ : Finite ((BoundedLang.andOmega L).canonSet bo) :=
        Finite.of_injective toSub hinj
      exact Set.toFinite _
    exact ⟨hequiv, hdec, hext, hfin⟩
  | _, .existsQ X L hX, bo => by
    have hp := canonProps_all L bo
    let _ := L.totalLinearOrder bo
    obtain ⟨hmem, _, hdec, hext⟩ := canonQuantBody_props L bo hX hp
    refine ⟨fun φ => canonQuantBody_equiv L bo hX hp φ.body (hmem φ.body),
      fun φ ψ h => ExistsForm.ext (hdec _ _ h.1 h.2), ?_, ?_⟩
    · intro φ ψ hφ hψ hsub
      have hle := hext _ _ (congrArg ExistsForm.body hφ) (congrArg ExistsForm.body hψ) hsub
      exact liftLinearOrder_le_of_le _ _ _ hle
    · have hsub : (BoundedLang.existsQ X L hX).canonSet bo ⊆ ExistsForm.mk '' L.canonSet bo := by
        intro φ hφ
        obtain ⟨π, hπ⟩ := hmem φ.body
        refine ⟨φ.body, ?_, rfl⟩
        have hbody : canonQuantBody L bo hX (L.canon bo) φ.body = φ.body :=
          congrArg ExistsForm.body hφ
        rw [← hbody, hπ]
        exact canonProps_idempotent hp _
      exact (hp.finite_canon.image _).subset hsub
  | _, .forallQ X L hX, bo => by
    have hp := canonProps_all L bo
    let _ := L.totalLinearOrder bo
    obtain ⟨hmem, _, hdec, hext⟩ := canonQuantBody_props L bo hX hp
    refine ⟨fun φ => canonQuantBody_equiv L bo hX hp φ.body (hmem φ.body),
      fun φ ψ h => ForallForm.ext (hdec _ _ h.1 h.2), ?_, ?_⟩
    · intro φ ψ hφ hψ hsub
      have hle := hext _ _ (congrArg ForallForm.body hφ) (congrArg ForallForm.body hψ) hsub
      exact liftLinearOrder_le_of_le _ _ _ hle
    · have hsub : (BoundedLang.forallQ X L hX).canonSet bo ⊆ ForallForm.mk '' L.canonSet bo := by
        intro φ hφ
        obtain ⟨π, hπ⟩ := hmem φ.body
        refine ⟨φ.body, ?_, rfl⟩
        have hbody : canonQuantBody L bo hX (L.canon bo) φ.body = φ.body :=
          congrArg ForallForm.body hφ
        rw [← hbody, hπ]
        exact canonProps_idempotent hp _
      exact (hp.finite_canon.image _).subset hsub
  | _, .existsForallQ X L hX, bo => by
    have hp := canonProps_all L bo
    let _ := L.totalLinearOrder bo
    obtain ⟨hmem, _, hdec, hext⟩ := canonQuantBody_props L bo hX hp
    refine ⟨fun φ => ?_, ?_, ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := canonQuantBody_equiv L bo hX hp φ.body (hmem φ.body)
      exact ⟨⟨h1, le_refl φ.quant⟩, ⟨h2, le_refl φ.quant⟩⟩
    · intro φ ψ h
      have hq : φ.quant = ψ.quant := le_antisymm (α := Quant) h.1.2 h.2.2
      exact ExistsForallForm.ext hq (hdec _ _ h.1.1 h.2.1)
    · intro φ ψ hφ hψ hsub
      have hle_b : φ.body ≤ ψ.body := hext _ _ (congrArg ExistsForallForm.body hφ)
        (congrArg ExistsForallForm.body hψ) hsub.1
      exact liftLinearOrder_le_of_le _ _ _ (lexProdLinearOrder_le_of_le _ _ hsub.2 hle_b)
    · have hsub : (BoundedLang.existsForallQ X L hX).canonSet bo ⊆
          (fun p : Quant × L.Form => ExistsForallForm.mk p.1 p.2) ''
            (Set.univ ×ˢ L.canonSet bo) := by
        intro φ hφ
        obtain ⟨π, hπ⟩ := hmem φ.body
        refine ⟨(φ.quant, φ.body), ⟨trivial, ?_⟩, rfl⟩
        have hbody : canonQuantBody L bo hX (L.canon bo) φ.body = φ.body :=
          congrArg ExistsForallForm.body hφ
        rw [← hbody, hπ]
        exact canonProps_idempotent hp _
      have hqfin : (Set.univ : Set Quant).Finite := by
        have : (Set.univ : Set Quant) = {.all, .ex} := by
          ext q; cases q <;> simp
        rw [this]
        exact Set.toFinite _
      exact ((hqfin.prod hp.finite_canon).image _).subset hsub

/-- Representativeness of canonicalization: `c_L(φ) ≡_{⊑_L} φ` (Theorem 2). -/
theorem canon_equiv {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder) (φ : L.Form) :
    L.SubsumesEquiv (L.canon bo φ) φ :=
  (canonProps_all L bo).equiv φ

/-- Decisiveness of canonicalization: `φ ≡_{⊑_L} ψ ↔ c_L(φ) = c_L(ψ)` (Theorem 2). -/
theorem canon_eq_iff_subsumesEquiv {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    (φ ψ : L.Form) : L.SubsumesEquiv φ ψ ↔ L.canon bo φ = L.canon bo ψ := by
  constructor
  · exact (canonProps_all L bo).decisive φ ψ
  · intro h
    have h₁ := L.canon_equiv bo φ
    have h₂ := L.canon_equiv bo ψ
    rw [h] at h₁
    exact L.subsumesEquiv_trans (L.subsumesEquiv_symm h₁) h₂

/-- Idempotence of canonicalization: `c_L(c_L(φ)) = c_L(φ)`. -/
theorem canon_idempotent {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    (φ : L.Form) : L.IsCanon bo (L.canon bo φ) :=
  canonProps_idempotent (canonProps_all L bo) φ

/-- Antisymmetry of `⊑_L` on canonical formulas (making `⊑_L` a partial order on `𝐋`,
Theorem 2). -/
theorem subsumes_antisymm_on_canon {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    {φ ψ : L.Form} (hφ : L.IsCanon bo φ) (hψ : L.IsCanon bo ψ)
    (h₁ : L.Subsumes φ ψ) (h₂ : L.Subsumes ψ φ) : φ = ψ :=
  canonProps_antisymm (canonProps_all L bo) hφ hψ h₁ h₂

/-- Extension property: `≤_L` extends `⊑_L` on canonical formulas (Theorem 2). -/
theorem totalLE_of_subsumes_on_canon {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    {φ ψ : L.Form} (hφ : L.IsCanon bo φ) (hψ : L.IsCanon bo ψ) (h : L.Subsumes φ ψ) :
    L.TotalLE bo φ ψ :=
  (canonProps_all L bo).ext_le φ ψ hφ hψ h

/-- Finiteness of the set `𝐋` of canonical formulas for every bounded language `L`. -/
theorem finite_canonSet {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder) :
    (L.canonSet bo).Finite :=
  (canonProps_all L bo).finite_canon

/-- Theorem 2 (`thm:canonicalization` in `main.tex:616-625`).
For any bounded language `L`, `c_L` is representative and decisive w.r.t. `≡_{⊑_L}`, `⊑_L` is a
partial order over canonical formulas, and `≤_L` is a total order over canonical formulas extending
`⊑_L`. -/
theorem thm_canonicalization {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder) :
    (∀ φ, L.SubsumesEquiv (L.canon bo φ) φ) ∧
    (∀ φ ψ, L.SubsumesEquiv φ ψ ↔ L.canon bo φ = L.canon bo ψ) ∧
    (∀ φ ψ, L.IsCanon bo φ → L.IsCanon bo ψ → L.Subsumes φ ψ → L.Subsumes ψ φ → φ = ψ) ∧
    (∀ φ ψ, L.IsCanon bo φ → L.IsCanon bo ψ → L.TotalLE bo φ ψ ∨ L.TotalLE bo ψ φ) ∧
    (∀ φ ψ, L.IsCanon bo φ → L.IsCanon bo ψ → L.Subsumes φ ψ → L.TotalLE bo φ ψ) :=
  ⟨L.canon_equiv bo, L.canon_eq_iff_subsumesEquiv bo,
    fun _ _ => L.subsumes_antisymm_on_canon bo,
    fun φ ψ _ _ => (L.totalLinearOrder bo).le_total φ ψ,
    fun _ _ => L.totalLE_of_subsumes_on_canon bo⟩

/-- Corollary 1 (`main.tex:627-629`).
For any `φ, ψ ∈ L`, if `φ ⊑_L ψ` then `c_L(φ) ≤_L c_L(ψ)`. -/
theorem cor_canon_le_of_subsumes {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    {φ ψ : L.Form} (h : L.Subsumes φ ψ) : L.TotalLE bo (L.canon bo φ) (L.canon bo ψ) :=
  canonProps_canon_le (canonProps_all L bo) h

/-- Characterization of `canon` for `∧_ω[L]`: the minimal subset is always nonempty. -/
theorem canon_andOmega_conjuncts {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    (φ : L.andOmega.Form) :
    let _ := L.totalLinearOrder bo
    ∃ M : Finset L.Form,
      (∀ a, a ∈ M ↔ a ∈ L.minSubsumes (L.canon bo '' {c | c ∈ φ.conjuncts})) ∧
      (L.andOmega.canon bo φ).conjuncts = M.sort (· ≤ ·) := by
  classical
  let _ := L.totalLinearOrder bo
  let S : Finset L.Form := (φ.conjuncts.map (L.canon bo)).toFinset
  let M : Finset L.Form := S.filter (fun a => ∀ b ∈ S, b ≠ a → ¬ L.Subsumes b a)
  have hS_eq : (S : Set L.Form) = L.canon bo '' {c | c ∈ φ.conjuncts} := by
    ext a
    simp [S]
  have hS_can : ∀ a ∈ (S : Set L.Form), L.IsCanon bo a := by
    intro a ha
    rw [hS_eq] at ha
    obtain ⟨x, _, rfl⟩ := ha
    exact L.canon_idempotent bo x
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil φ.conjuncts φ.ne_nil
  have hcS : L.canon bo c ∈ (S : Set L.Form) := by
    rw [hS_eq]
    exact ⟨c, hc, rfl⟩
  obtain ⟨m, hm, _⟩ := exists_min_of_finite S.finite_toSet
    (fun a _ => L.subsumes_refl a)
    (fun _ _ _ _ _ _ => L.subsumes_trans)
    (fun a ha b hb => L.subsumes_antisymm_on_canon bo (hS_can a ha) (hS_can b hb)) hcS
  have hMne : M.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hm.1,
    fun b hb hne => hm.2 b (Finset.mem_coe.mpr hb) hne⟩⟩
  refine ⟨M, fun a => ?_, ?_⟩
  · simp only [M, Finset.mem_filter, minSubsumes, Set.mem_ofPred_eq, ← hS_eq, Finset.mem_coe]
  · simp only [canon, hMne, ↓reduceDIte, M, S]

/-- Structural characterization of canonical `∨_k[L]` formulas. -/
theorem isCanon_orK_iff {bv : Finset V} {k : ℕ} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    (φ : (L.orK k).Form) :
    (L.orK k).IsCanon bo φ ↔
      (∀ d ∈ φ.disjuncts, L.IsCanon bo d) ∧
      φ.disjuncts.Pairwise (L.totalLinearOrder bo).le := by
  let _ := L.totalLinearOrder bo
  constructor
  · intro hφ
    have hdisj : φ.disjuncts =
        (φ.disjuncts.map (L.canon bo)).mergeSort (fun a b => decide (a ≤ b)) :=
      (congrArg OrKForm.disjuncts hφ).symm
    refine ⟨fun d hd => ?_, ?_⟩
    · rw [hdisj] at hd
      have hmem := (List.mergeSort_perm (φ.disjuncts.map (L.canon bo)) _).mem_iff.mp hd
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hmem
      exact L.canon_idempotent bo x
    · rw [hdisj]
      exact List.pairwise_mergeSort' (r := (· ≤ ·)) _
  · rintro ⟨hcan, hpw⟩
    apply OrKForm.ext
    change (φ.disjuncts.map (L.canon bo)).mergeSort (fun a b => decide (a ≤ b)) = φ.disjuncts
    have hmap : φ.disjuncts.map (L.canon bo) = φ.disjuncts :=
      (List.map_congr_left hcan).trans (List.map_id _)
    rw [hmap]
    exact List.mergeSort_eq_self (· ≤ ·) hpw

/-- Structural characterization of canonical `∧_ω[L]` formulas. -/
theorem isCanon_andOmega_iff {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    (φ : L.andOmega.Form) :
    L.andOmega.IsCanon bo φ ↔
      (∀ c ∈ φ.conjuncts, L.IsCanon bo c) ∧
      φ.conjuncts.Pairwise (L.totalLinearOrder bo).lt ∧
      IsAntichain L.Subsumes {c | c ∈ φ.conjuncts} := by
  classical
  let _ := L.totalLinearOrder bo
  obtain ⟨M, hMmem, hMsort⟩ := L.canon_andOmega_conjuncts bo φ
  constructor
  · intro hφ
    have hcs : φ.conjuncts = M.sort (· ≤ ·) :=
      (congrArg AndOmegaForm.conjuncts hφ).symm.trans hMsort
    rw [hcs]
    have hnodup := Finset.sort_nodup M (· ≤ ·)
    have hpw_le := Finset.pairwise_sort M (· ≤ ·)
    refine ⟨fun c hc => ?_, ?_, ?_⟩
    · have hcM := (hMmem c).mp ((Finset.mem_sort _).mp hc)
      obtain ⟨x, _, rfl⟩ := hcM.1
      exact L.canon_idempotent bo x
    · refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
      have hle := List.pairwise_iff_getElem.mp hpw_le i j hi hj hij
      have hne : (M.sort (· ≤ ·))[i] ≠ (M.sort (· ≤ ·))[j] :=
        fun heq => Nat.ne_of_lt hij
          (congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnodup
            (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))
      exact lt_of_le_of_ne hle hne
    · intro a ha b hb hne hab
      exact ((hMmem b).mp ((Finset.mem_sort _).mp hb)).2 a
        ((hMmem a).mp ((Finset.mem_sort _).mp ha)).1 hne hab
  · rintro ⟨hcan, hpw_lt, hanti⟩
    apply AndOmegaForm.ext
    rw [hMsort]
    have hpw_le : φ.conjuncts.Pairwise (· ≤ ·) := hpw_lt.imp fun h => le_of_lt h
    have hnodup : φ.conjuncts.Nodup := hpw_lt.imp fun h => ne_of_lt h
    have hMeq : M = φ.conjuncts.toFinset := by
      ext a
      rw [hMmem, List.mem_toFinset]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, _⟩
        rwa [hcan x hx]
      · intro ha
        refine ⟨⟨a, ha, hcan a ha⟩, ?_⟩
        rintro b ⟨x, hx, rfl⟩ hne hab
        rw [hcan x hx] at hne hab
        exact hanti hx ha hne hab
    rw [hMeq]
    exact (List.toFinset_sort (· ≤ ·) hnodup).mpr hpw_le

/-- The body of a canonical `∃_X[L]` formula is canonical in `L`. -/
lemma isCanon_existsQ_body {bv X : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    (hX : Disjoint X bv) {φ : (L.existsQ X hX).Form}
    (hφ : (L.existsQ X hX).IsCanon bo φ) : L.IsCanon bo φ.body := by
  obtain ⟨hmem, _, _, _⟩ := canonQuantBody_props L bo hX (canonProps_all L bo)
  obtain ⟨π, hπ⟩ := hmem φ.body
  have hbody : canonQuantBody L bo hX (L.canon bo) φ.body = φ.body :=
    congrArg ExistsForm.body hφ
  rw [← hbody, hπ]
  exact L.canon_idempotent bo _

/-- The body of a canonical `∀_X[L]` formula is canonical in `L`. -/
lemma isCanon_forallQ_body {bv X : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    (hX : Disjoint X bv) {φ : (L.forallQ X hX).Form}
    (hφ : (L.forallQ X hX).IsCanon bo φ) : L.IsCanon bo φ.body := by
  obtain ⟨hmem, _, _, _⟩ := canonQuantBody_props L bo hX (canonProps_all L bo)
  obtain ⟨π, hπ⟩ := hmem φ.body
  have hbody : canonQuantBody L bo hX (L.canon bo) φ.body = φ.body :=
    congrArg ForallForm.body hφ
  rw [← hbody, hπ]
  exact L.canon_idempotent bo _

/-- The body of a canonical `∃∀_X[L]` formula is canonical in `L`. -/
lemma isCanon_existsForallQ_body {bv X : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    (hX : Disjoint X bv) {φ : (L.existsForallQ X hX).Form}
    (hφ : (L.existsForallQ X hX).IsCanon bo φ) : L.IsCanon bo φ.body := by
  obtain ⟨hmem, _, _, _⟩ := canonQuantBody_props L bo hX (canonProps_all L bo)
  obtain ⟨π, hπ⟩ := hmem φ.body
  have hbody : canonQuantBody L bo hX (L.canon bo) φ.body = φ.body :=
    congrArg ExistsForallForm.body hφ
  rw [← hbody, hπ]
  exact L.canon_idempotent bo _

/-- Characterization of canonical `∀_X[L]` formulas: the body is canonical in `L` and `≤_L`-least
among `{c_L(φ π) | π ∈ 𝔖_X}`. -/
lemma isCanon_forallQ_iff {bv X : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    (hX : Disjoint X bv) (φ : (L.forallQ X hX).Form) :
    (L.forallQ X hX).IsCanon bo φ ↔
      L.IsCanon bo φ.body ∧
      ∀ π : Equiv.Perm X,
        L.TotalLE bo φ.body
          (L.canon bo (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π) φ.body)) := by
  obtain ⟨hmem, hle, _, _⟩ := canonQuantBody_props L bo hX (canonProps_all L bo)
  constructor
  · intro hφ
    refine ⟨L.isCanon_forallQ_body bo hX hφ, fun π => ?_⟩
    have hbody : canonQuantBody L bo hX (L.canon bo) φ.body = φ.body :=
      congrArg ForallForm.body hφ
    have h := hle φ.body π
    rwa [hbody] at h
  · rintro ⟨hcan, hmin⟩
    obtain ⟨π, hπ⟩ := hmem φ.body
    have h1 : L.TotalLE bo (canonQuantBody L bo hX (L.canon bo) φ.body) φ.body := by
      have h := hle φ.body 1
      rwa [L.permAct_extendPerm_one hX, hcan] at h
    have h2 : L.TotalLE bo φ.body (canonQuantBody L bo hX (L.canon bo) φ.body) := by
      rw [hπ]
      exact hmin π
    exact ForallForm.ext ((L.totalLinearOrder bo).le_antisymm _ _ h1 h2)

lemma canon_base {A : Set (Sig.Formula V)} {hfin : A.Finite}
    {hclosed : ∀ φ ∈ A, ∀ π : Equiv.Perm V, permFormula π φ ∈ A}
    (bo : (BoundedLang.base A hfin hclosed).BaseOrder)
    (φ : (BoundedLang.base A hfin hclosed).Form) :
    (BoundedLang.base A hfin hclosed).canon bo φ = φ := by
  rfl

lemma totalLE_base_iff {A : Set (Sig.Formula V)} {hfin : A.Finite}
    {hclosed : ∀ φ ∈ A, ∀ π : Equiv.Perm V, permFormula π φ ∈ A}
    (bo : (BoundedLang.base A hfin hclosed).BaseOrder)
    (φ ψ : (BoundedLang.base A hfin hclosed).Form) :
    (BoundedLang.base A hfin hclosed).TotalLE bo φ ψ ↔ bo.lin.le φ ψ := by
  rfl

lemma totalLT_base_iff {A : Set (Sig.Formula V)} {hfin : A.Finite}
    {hclosed : ∀ φ ∈ A, ∀ π : Equiv.Perm V, permFormula π φ ∈ A}
    (bo : (BoundedLang.base A hfin hclosed).BaseOrder)
    (φ ψ : (BoundedLang.base A hfin hclosed).Form) :
    (BoundedLang.base A hfin hclosed).TotalLT bo φ ψ ↔ bo.lin.lt φ ψ := by
  rfl

lemma totalLE_orK_iff {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder) {k : ℕ}
    (φ ψ : (L.orK k).Form) :
    (L.orK k).TotalLE bo φ ψ ↔
      (rlexLinearOrder (L.totalLinearOrder bo)).le φ.disjuncts ψ.disjuncts := by
  let _ := rlexLinearOrder (L.totalLinearOrder bo)
  refine (liftLinearOrder_le_iff (rlexLinearOrder (L.totalLinearOrder bo))
    OrKForm.disjuncts (fun _ _ => OrKForm.ext) φ ψ).trans ?_
  constructor
  · rintro (rfl | hlt)
    · exact le_refl _
    · exact le_of_lt hlt
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inr hlt
    · exact Or.inl (OrKForm.ext heq)

lemma totalLE_existsForallQ_iff {bv X : Finset V} (L : BoundedLang Sig V bv)
    (hX : Disjoint X bv) (bo : (L.existsForallQ X hX).BaseOrder)
    (φ ψ : (L.existsForallQ X hX).Form) :
    (L.existsForallQ X hX).TotalLE bo φ ψ ↔
      φ.quant < ψ.quant ∨ (φ.quant = ψ.quant ∧ L.TotalLE bo φ.body ψ.body) := by
  let linL := L.totalLinearOrder bo
  let _ := linL
  let plin := lexProdLinearOrder (inferInstance : LinearOrder Quant) linL
  let f : (L.existsForallQ X hX).Form → Quant × L.Form := fun θ => (θ.quant, θ.body)
  have hf : Function.Injective f :=
    fun _ _ h => ExistsForallForm.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  change (liftLinearOrder plin f hf).le φ ψ ↔ _
  constructor
  · intro h
    have hle : plin.le (f φ) (f ψ) := by
      rcases (liftLinearOrder_le_iff plin f hf φ ψ).mp h with rfl | hlt
      · exact plin.le_refl _
      · exact @le_of_lt _ plin.toPreorder _ _ hlt
    rw [lexProdLinearOrder_le_iff] at hle
    rcases hle with heq | hq | ⟨hq, hb⟩
    · have hq : φ.quant = ψ.quant := congrArg Prod.fst heq
      have hb : φ.body = ψ.body := congrArg Prod.snd heq
      exact Or.inr ⟨hq, hb ▸ linL.le_refl _⟩
    · exact Or.inl hq
    · exact Or.inr ⟨hq, le_of_lt hb⟩
  · rintro (hq | ⟨hq, hle⟩)
    · refine liftLinearOrder_le_of_le plin f hf ?_
      exact (lexProdLinearOrder_le_iff _ _ _ _).mpr (Or.inr (Or.inl hq))
    · refine liftLinearOrder_le_of_le plin f hf ?_
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact (lexProdLinearOrder_le_iff _ _ _ _).mpr (Or.inr (Or.inr ⟨hq, hlt⟩))
      · exact (lexProdLinearOrder_le_iff _ _ _ _).mpr (Or.inl (Prod.ext hq heq))

lemma isCanon_orBin_iff {bv₁ bv₂ : Finset V}
    (L₁ : BoundedLang Sig V bv₁) (L₂ : BoundedLang Sig V bv₂)
    (bo : (L₁.orBin L₂).BaseOrder) (φ : (L₁.orBin L₂).Form) :
    (L₁.orBin L₂).IsCanon bo φ ↔ L₁.IsCanon bo.1 φ.left ∧ L₂.IsCanon bo.2 φ.right := by
  constructor
  · intro h
    exact ⟨congrArg BinForm.left h, congrArg BinForm.right h⟩
  · rintro ⟨h₁, h₂⟩
    exact BinForm.ext h₁ h₂

lemma isCanon_andBin_iff {bv₁ bv₂ : Finset V}
    (L₁ : BoundedLang Sig V bv₁) (L₂ : BoundedLang Sig V bv₂)
    (bo : (L₁.andBin L₂).BaseOrder) (φ : (L₁.andBin L₂).Form) :
    (L₁.andBin L₂).IsCanon bo φ ↔ L₁.IsCanon bo.1 φ.left ∧ L₂.IsCanon bo.2 φ.right := by
  constructor
  · intro h
    exact ⟨congrArg BinForm.left h, congrArg BinForm.right h⟩
  · rintro ⟨h₁, h₂⟩
    exact BinForm.ext h₁ h₂

lemma canon_existsForallQ_ex {bv X : Finset V} (L : BoundedLang Sig V bv) (hX : Disjoint X bv)
    (bo : (L.existsForallQ X hX).BaseOrder) (φ₀ : L.Form) :
    (L.existsForallQ X hX).canon bo ⟨.ex, φ₀⟩ = ⟨.ex, ((L.existsQ X hX).canon bo ⟨φ₀⟩).body⟩ := by
  rfl

lemma canon_existsForallQ_all {bv X : Finset V} (L : BoundedLang Sig V bv) (hX : Disjoint X bv)
    (bo : (L.existsForallQ X hX).BaseOrder) (φ₀ : L.Form) :
    (L.existsForallQ X hX).canon bo ⟨.all, φ₀⟩ = ⟨.all, ((L.forallQ X hX).canon bo ⟨φ₀⟩).body⟩ := by
  rfl

lemma canon_existsForallQ_quant {bv X : Finset V} (L : BoundedLang Sig V bv) (hX : Disjoint X bv)
    (bo : (L.existsForallQ X hX).BaseOrder) (φ : (L.existsForallQ X hX).Form) :
    ((L.existsForallQ X hX).canon bo φ).quant = φ.quant := by
  rfl

lemma isCanon_existsForallQ_ex_iff {bv X : Finset V} (L : BoundedLang Sig V bv)
    (hX : Disjoint X bv) (bo : (L.existsForallQ X hX).BaseOrder) (φ₀ : L.Form) :
    (L.existsForallQ X hX).IsCanon bo ⟨.ex, φ₀⟩ ↔ (L.existsQ X hX).IsCanon bo ⟨φ₀⟩ := by
  constructor
  · intro h; exact ExistsForm.ext (congrArg ExistsForallForm.body h)
  · intro h; exact ExistsForallForm.ext rfl (congrArg ExistsForm.body h)

lemma isCanon_existsForallQ_all_iff {bv X : Finset V} (L : BoundedLang Sig V bv)
    (hX : Disjoint X bv) (bo : (L.existsForallQ X hX).BaseOrder) (φ₀ : L.Form) :
    (L.existsForallQ X hX).IsCanon bo ⟨.all, φ₀⟩ ↔ (L.forallQ X hX).IsCanon bo ⟨φ₀⟩ := by
  constructor
  · intro h; exact ForallForm.ext (congrArg ExistsForallForm.body h)
  · intro h; exact ExistsForallForm.ext rfl (congrArg ForallForm.body h)

/-- The bottom element `⊥_L` is always canonical (`c_L(⊥_L) = ⊥_L`). -/
theorem canon_bot {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder) :
    L.IsCanon bo L.bot := by
  induction L with
  | base => rfl
  | orBin L₁ L₂ ih₁ ih₂ =>
    exact BinForm.ext (ih₁ bo.1) (ih₂ bo.2)
  | andBin L₁ L₂ ih₁ ih₂ =>
    exact BinForm.ext (ih₁ bo.1) (ih₂ bo.2)
  | orK k L _ =>
    exact OrKForm.ext List.mergeSort_nil
  | andOmega L ih =>
    classical
    let _ := L.totalLinearOrder bo
    have hbot : L.canon bo L.bot = L.bot := ih bo
    have hS : (L.andOmega.bot.conjuncts.map (L.canon bo)).toFinset = {L.bot} := by
      change ([L.bot].map (L.canon bo)).toFinset = {L.bot}
      simp [hbot]
    have hM : ({L.bot} : Finset L.Form).filter
        (fun a => ∀ b ∈ ({L.bot} : Finset L.Form), b ≠ a → ¬ L.Subsumes b a) = {L.bot} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl b rfl hne
      exact absurd rfl hne
    apply AndOmegaForm.ext
    simp only [canon, hS, hM, Finset.singleton_nonempty, ↓reduceDIte, Finset.sort_singleton]
    rfl
  | existsQ X L hX ih =>
    classical
    let _ := L.totalLinearOrder bo
    have hbot : L.canon bo L.bot = L.bot := ih bo
    have himg : (Finset.univ.image fun π : Equiv.Perm X =>
        L.canon bo (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π) L.bot)) =
        {L.bot} := by
      ext θ
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton,
        L.permAct_bot, hbot, exists_const]
      exact eq_comm
    apply ExistsForm.ext
    change canonQuantBody L bo hX (L.canon bo) L.bot = L.bot
    unfold canonQuantBody
    simp [himg]
  | forallQ X L hX ih =>
    classical
    let _ := L.totalLinearOrder bo
    have hbot : L.canon bo L.bot = L.bot := ih bo
    have himg : (Finset.univ.image fun π : Equiv.Perm X =>
        L.canon bo (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π) L.bot)) =
        {L.bot} := by
      ext θ
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton,
        L.permAct_bot, hbot, exists_const]
      exact eq_comm
    apply ForallForm.ext
    change canonQuantBody L bo hX (L.canon bo) L.bot = L.bot
    unfold canonQuantBody
    simp [himg]
  | existsForallQ X L hX ih =>
    classical
    let _ := L.totalLinearOrder bo
    have hbot : L.canon bo L.bot = L.bot := ih bo
    have himg : (Finset.univ.image fun π : Equiv.Perm X =>
        L.canon bo (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π) L.bot)) =
        {L.bot} := by
      ext θ
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton,
        L.permAct_bot, hbot, exists_const]
      exact eq_comm
    apply ExistsForallForm.ext
    · rfl
    · change canonQuantBody L bo hX (L.canon bo) L.bot = L.bot
      unfold canonQuantBody
      simp [himg]

/-- Exact characterization of `minSubsumes` on subsets of `𝐋`. -/
theorem exists_minSubsumes_subsumes {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    {S : Set L.Form} (hS : S ⊆ L.canonSet bo) {φ : L.Form} (hφ : φ ∈ S) :
    ∃ θ ∈ L.minSubsumes S, L.Subsumes θ φ :=
  exists_min_of_finite ((L.finite_canonSet bo).subset hS)
    (fun a _ => L.subsumes_refl a)
    (fun _ _ _ _ _ _ => L.subsumes_trans)
    (fun _ ha _ hb => L.subsumes_antisymm_on_canon bo (hS ha) (hS hb))
    hφ

/-- `minSubsumes L S` is always a `⊑_L`-antichain. -/
theorem minSubsumes_isAntichain {bv : Finset V} (L : BoundedLang Sig V bv) (S : Set L.Form) :
    IsAntichain L.Subsumes (L.minSubsumes S) :=
  fun _ ha _ hb hne => hb.2 _ ha.1 hne

/-- If `T ⊆ S ⊆ 𝐋` and every element of `S` is subsumed by some element of `T`, then
`min_{⊑_L} T = min_{⊑_L} S`. -/
theorem minSubsumes_eq_of_subset_of_forall_subsumes {bv : Finset V} (L : BoundedLang Sig V bv)
    (bo : L.BaseOrder) {T S : Set L.Form} (hTS : T ⊆ S) (hS : S ⊆ L.canonSet bo)
    (hcov : ∀ ψ ∈ S, ∃ θ ∈ T, L.Subsumes θ ψ) :
    L.minSubsumes T = L.minSubsumes S := by
  ext φ
  constructor
  · rintro ⟨hφT, hminT⟩
    refine ⟨hTS hφT, fun ψ hψS hne hψφ => ?_⟩
    obtain ⟨θ, hθT, hθψ⟩ := hcov ψ hψS
    have hθφ : L.Subsumes θ φ := L.subsumes_trans hθψ hψφ
    have hθeq : θ = φ := by
      by_contra hθne
      exact hminT θ hθT hθne hθφ
    subst hθeq
    exact hne (L.subsumes_antisymm_on_canon bo (hS hψS) (hS (hTS hφT)) hψφ hθψ)
  · rintro ⟨hφS, hminS⟩
    obtain ⟨θ, hθT, hθφ⟩ := hcov φ hφS
    have hθeq : θ = φ := by
      by_contra hθne
      exact hminS θ (hTS hθT) hθne hθφ
    subst hθeq
    exact ⟨hθT, fun ψ hψT hne => hminS ψ (hTS hψT) hne⟩

/-- An antichain is unchanged by `minSubsumes`. -/
lemma minSubsumes_eq_self_of_isAntichain {bv : Finset V} (L : BoundedLang Sig V bv)
    {S : Set L.Form} (hanti : IsAntichain L.Subsumes S) :
    L.minSubsumes S = S := by
  ext φ
  constructor
  · exact fun h => h.1
  · intro hφ
    exact ⟨hφ, fun ψ hψ hne => hanti hψ hφ hne⟩

/-! ### Representing Sets of Formulas (Section 3.4) -/

/-- Definition 4 (Set Representation, `main.tex:643-645`).
Given `F ⊆ L`, its antichain representation is `R_F = min_{⊑_L} {c_L(φ) | φ ∈ F}`. -/
noncomputable def setRepr {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    (F : Set L.Form) : Set L.Form :=
  L.minSubsumes (L.canon bo '' F)

lemma setRepr_eq_minSubsumes {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    (F : Set L.Form) : L.setRepr bo F = L.minSubsumes (L.canon bo '' F) := by
  rfl

lemma setRepr_subset_canon {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    (F : Set L.Form) : L.setRepr bo F ⊆ L.canonSet bo := by
  rintro _ ⟨⟨φ, _, rfl⟩, _⟩
  exact L.canon_idempotent bo φ

lemma setRepr_isAntichain {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    (F : Set L.Form) : IsAntichain L.Subsumes (L.setRepr bo F) :=
  L.minSubsumes_isAntichain _

/-- Semantic preservation: `⋀ R_F ≡ ⋀ F` (part of Theorem 3, `thm:representation`). -/
theorem setRepr_semEquiv {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    (F : Set L.Form) (st : FOState.{u, v, w, s} Sig V) :
    (∀ φ ∈ L.setRepr bo F, L.Realize st φ) ↔ (∀ φ ∈ F, L.Realize st φ) := by
  constructor
  · intro hR φ hφ
    have hcan_sub : L.canon bo '' F ⊆ L.canonSet bo := by
      rintro _ ⟨ψ, _, rfl⟩; exact L.canon_idempotent bo ψ
    obtain ⟨θ, hθR, hθsub⟩ :=
      L.exists_minSubsumes_subsumes bo hcan_sub ⟨φ, hφ, rfl⟩
    exact L.realize_of_subsumes st (L.subsumes_trans hθsub (L.canon_equiv bo φ).1) (hR θ hθR)
  · rintro hF _ ⟨⟨φ, hφ, rfl⟩, _⟩
    exact L.realize_of_subsumes st (L.canon_equiv bo φ).2 (hF φ hφ)

/-- Upward-closure preservation: `↑R_F = ↑F` (part of Theorem 3, `thm:representation`). -/
theorem upClose_setRepr {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    (F : Set L.Form) : L.upClose (L.setRepr bo F) = L.upClose F := by
  ext φ
  constructor
  · rintro ⟨_, ⟨⟨ψ, hψ, rfl⟩, _⟩, hsub⟩
    exact ⟨ψ, hψ, L.subsumes_trans (L.canon_equiv bo ψ).2 hsub⟩
  · rintro ⟨ψ, hψ, hsub⟩
    have hcan_sub : L.canon bo '' F ⊆ L.canonSet bo := by
      rintro _ ⟨χ, _, rfl⟩; exact L.canon_idempotent bo χ
    obtain ⟨θ, hθR, hθsub⟩ :=
      L.exists_minSubsumes_subsumes bo hcan_sub ⟨ψ, hψ, rfl⟩
    exact ⟨θ, hθR, L.subsumes_trans hθsub (L.subsumes_trans (L.canon_equiv bo ψ).1 hsub)⟩

/-- Theorem 3 (Antichain Representation, `thm:representation` in `main.tex:659-664`).
For any `F ⊆ L` and its representation `R_F = min_{⊑_L} {c_L(φ) | φ ∈ F}`, `R_F` is an antichain
of canonical formulas satisfying `⋀ R_F ≡ ⋀ F` and `↑R_F = ↑F`. -/
theorem thm_representation {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    (F : Set L.Form) :
    IsAntichain L.Subsumes (L.setRepr bo F) ∧
    L.setRepr bo F ⊆ L.canonSet bo ∧
    (∀ st : FOState.{u, v, w, s} Sig V,
      (∀ φ ∈ L.setRepr bo F, L.Realize st φ) ↔ (∀ φ ∈ F, L.Realize st φ)) ∧
    L.upClose (L.setRepr bo F) = L.upClose F :=
  ⟨L.setRepr_isAntichain bo F, L.setRepr_subset_canon bo F,
    L.setRepr_semEquiv bo F, L.upClose_setRepr bo F⟩

/-- Corollary 2 (`cor:antichain` in `main.tex:666-669`).
If `F ⊆ L` is upward closed w.r.t. `⊑_L`, then `F = ↑R_F`. -/
theorem cor_antichain {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    {F : Set L.Form} (hF : L.IsUpwardClosed F) :
    F = L.upClose (L.setRepr bo F) := by
  rw [L.upClose_setRepr bo F, (L.upClose_eq_self_iff).mpr hF]

/-- The representation of the full language `L` is `{⊥_L}`. -/
theorem setRepr_univ {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder) :
    L.setRepr bo Set.univ = {L.bot} := by
  ext φ
  constructor
  · rintro ⟨⟨ψ, _, rfl⟩, hmin⟩
    by_contra hne
    have hbot_mem : L.bot ∈ L.canon bo '' Set.univ := ⟨L.bot, trivial, L.canon_bot bo⟩
    exact hmin L.bot hbot_mem (Ne.symm hne) (L.bot_subsumes _)
  · rintro rfl
    refine ⟨⟨L.bot, trivial, L.canon_bot bo⟩, fun ψ hψ hne hsub => ?_⟩
    obtain ⟨χ, _, rfl⟩ := hψ
    exact hne (L.subsumes_antisymm_on_canon bo (L.canon_idempotent bo χ) (L.canon_bot bo)
      hsub (L.bot_subsumes _))

end BoundedLang

end Papers.arxiv_2405_10308
