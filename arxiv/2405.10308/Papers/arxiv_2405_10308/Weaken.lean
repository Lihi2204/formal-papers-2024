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

public import Papers.arxiv_2405_10308.Canonicalization

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Sort

/-!
# The Weaken Operator and Set Weakening

This module formalizes Section 4.1 (Definition 5 `def:weaken-operator-lang` in `main.tex:704-711`
and Theorem 4 `thm:weaken-implementation` in `main.tex:723-789`) and Section 4.2 (Theorem 5
`thm:weakenjoin` in `main.tex:852-858`, Corollary 3 `thm:weakenjoinset` in `main.tex:860-866`,
Corollary 4 in `main.tex:868-870`, and the sorted antichain algorithm in `main.tex:876-898`) of
Eden Frenkel, Tej Chajed, Oded Padon, and Sharon Shoham, *Efficient Implementation of an Abstract
Domain of Quantified First-Order Formulas* (`arXiv:2405.10308`).

## Formalization Note (`∧_ω[L]` in Theorem 4)

In `main.tex:761-762, 803`, the recursive formula for `∧_ω[L]` is written unconditionally as a
singleton set `{⋀ ⟨min_{⊑_L} (⋃_i W_L(φ_i, s))⟩_{≤_L}}`. When `⋃_i W_L(φ_i, s) = ∅`, this yields
the empty conjunction `⋀ ε`, which Definition 1 (`main.tex:417, 444`) explicitly excludes from
`∧_ω[L]`, and the true value of `W_{∧_ω[L]}(⋀ φ̄, s)` is `∅`. We prove both the concrete
counterexample (`weaken_andOmega_empty_counterexample`) and the sharp repaired characterization
(`weaken_andOmega`, with the singleton corollary `weaken_andOmega_of_nonempty` when the union is
nonempty).

## Main definitions

- `BoundedLang.weaken`: Definition 5 (`W_L(φ, s)`).
- `BoundedLang.weakenIter`: iterative weakening `Ω_{φ₀}(s₁, ..., s_n)` for `∀_X[L]`.
- `BoundedLang.alpha`, `BoundedLang.weakenSet`: state-set abstraction `α(S)` and set weakening
  `W_L(R, s)`.
- `BoundedLang.unsatFilter`, `BoundedLang.subsumingFilter`, `BoundedLang.weakenSetInsertLoop`:
  the `R|_{⊭ s}` and `R|_{⊑ φ}` filters and incremental `≤_L`-sorted antichain update algorithm.

## Main results

- `BoundedLang.weaken_of_realize`, `weaken_base`, `weaken_orBin`, `weaken_andBin`, `weaken_orK`,
  `weaken_andOmega`, `weaken_andOmega_of_nonempty`, `weaken_existsQ`, `weaken_forallQ`,
  `weaken_existsForallQ_ex`, `weaken_existsForallQ_all`: Theorem 4 (`thm:weaken-implementation`).
- `weaken_andOmega_empty_counterexample`: compiling counterexample to the unconditional singleton
  formula for `∧_ω[L]` in `main.tex:761-762`.
- `BoundedLang.thm_weakenjoin`: Theorem 5 (`R_{F ∩ α({s})} = W_L(R_F, s)`).
- `BoundedLang.cor_weakenjoinset`: Corollary 3 (iterated weakening for a finite list of states).
- `BoundedLang.cor_abstraction_set_of_states`: Corollary 4 (representation of `α({s₁, ..., s_n})`).
- `BoundedLang.not_subsumed_by_weakened_unsat` and `BoundedLang.weakenSetAlg_eq_weakenSet`:
  correctness of the incremental `≤_L`-sorted weakening algorithm (`main.tex:876-898`).
-/

public section

namespace Papers.arxiv_2405_10308

open FirstOrder

universe u v w s

/-- Embeds an existentially quantified formula `∃ X. φ` into `∃∀_X[L]`. -/
@[expose] def ExistsForm.toExistsForall {α : Type*} (φ : ExistsForm α) : ExistsForallForm α :=
  ⟨.ex, φ.body⟩

/-- Embeds a universally quantified formula `∀ X. φ` into `∃∀_X[L]`. -/
@[expose] def ForallForm.toExistsForall {α : Type*} (φ : ForallForm α) : ExistsForallForm α :=
  ⟨.all, φ.body⟩

namespace BoundedLang

variable {Sig : FirstOrder.Language.{u, v}} {V : Type w} [DecidableEq V]

/-! ### Definition 5 and Basic Properties of Weaken -/

/-- Definition 5 (The Weaken Operator, `def:weaken-operator-lang` in `main.tex:704-711`).
For a formula `φ ∈ L` and concrete state `st`, `W_L(φ, st)` is the set of `⊑_L`-minimal canonical
formulas subsumed by `φ` and satisfied by `st`. -/
noncomputable def weaken {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    (φ : L.Form) (st : FOState.{u, v, w, s} Sig V) : Set L.Form :=
  L.minSubsumes (L.canon bo '' {ψ : L.Form | L.Subsumes φ ψ ∧ L.Realize st ψ})

/-- Canonical-set reformulation of `L.weaken bo φ st`. -/
theorem weaken_eq_minSubsumes_canon {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    (φ : L.Form) (st : FOState.{u, v, w, s} Sig V) :
    L.weaken bo φ st =
      L.minSubsumes {ψ : L.Form | L.IsCanon bo ψ ∧ L.Subsumes φ ψ ∧ L.Realize st ψ} := by
  unfold weaken
  congr 1
  ext ψ
  constructor
  · rintro ⟨χ, ⟨hsub, hsat⟩, rfl⟩
    exact ⟨L.canon_idempotent bo χ,
      L.subsumes_trans hsub (L.canon_equiv bo χ).2,
      L.realize_of_subsumes st (L.canon_equiv bo χ).2 hsat⟩
  · rintro ⟨hcan, hsub, hsat⟩
    exact ⟨ψ, ⟨hsub, hsat⟩, hcan⟩

lemma weaken_subset_canon {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    (φ : L.Form) (st : FOState.{u, v, w, s} Sig V) :
    L.weaken bo φ st ⊆ L.canonSet bo := by
  rw [L.weaken_eq_minSubsumes_canon bo φ st]
  exact fun _ h => (L.minSubsumes_subset _ h).1

lemma weaken_isAntichain {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    (φ : L.Form) (st : FOState.{u, v, w, s} Sig V) :
    IsAntichain L.Subsumes (L.weaken bo φ st) :=
  L.minSubsumes_isAntichain (L.canon bo '' {ψ : L.Form | L.Subsumes φ ψ ∧ L.Realize st ψ})

lemma subsumes_of_mem_weaken {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    {φ θ : L.Form} {st : FOState.{u, v, w, s} Sig V} (h : θ ∈ L.weaken bo φ st) :
    L.Subsumes φ θ := by
  rw [weaken_eq_minSubsumes_canon] at h
  exact (L.minSubsumes_subset _ h).2.1

lemma realize_of_mem_weaken {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    {φ θ : L.Form} {st : FOState.{u, v, w, s} Sig V} (h : θ ∈ L.weaken bo φ st) :
    L.Realize st θ := by
  rw [weaken_eq_minSubsumes_canon] at h
  exact (L.minSubsumes_subset _ h).2.2

lemma isCanon_of_mem_weaken {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    {φ θ : L.Form} {st : FOState.{u, v, w, s} Sig V} (h : θ ∈ L.weaken bo φ st) :
    L.IsCanon bo θ :=
  L.weaken_subset_canon bo φ st h

/-- Completeness of `weaken`: every formula subsumed by `φ` and satisfied by `st` is subsumed by
some element of `W_L(φ, st)`. -/
theorem exists_mem_weaken_subsumes {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    {φ ψ : L.Form} {st : FOState.{u, v, w, s} Sig V}
    (hsub : L.Subsumes φ ψ) (hsat : L.Realize st ψ) :
    ∃ θ ∈ L.weaken bo φ st, L.Subsumes θ ψ := by
  have hS : {χ : L.Form | L.IsCanon bo χ ∧ L.Subsumes φ χ ∧ L.Realize st χ} ⊆ L.canonSet bo :=
    fun _ h => h.1
  have hmem : L.canon bo ψ ∈ {χ : L.Form | L.IsCanon bo χ ∧ L.Subsumes φ χ ∧ L.Realize st χ} :=
    ⟨L.canon_idempotent bo ψ, L.subsumes_trans hsub (L.canon_equiv bo ψ).2,
      L.realize_of_subsumes st (L.canon_equiv bo ψ).2 hsat⟩
  obtain ⟨θ, hθ, hθsub⟩ := L.exists_minSubsumes_subsumes bo hS hmem
  rw [← L.weaken_eq_minSubsumes_canon bo φ st] at hθ
  exact ⟨θ, hθ, L.subsumes_trans hθsub (L.canon_equiv bo ψ).1⟩

/-! ### Theorem 4: Recursive Implementation of Weaken (`thm:weaken-implementation`) -/

/-- Theorem 4 (Satisfied case, `main.tex:725`): if `φ` is canonical and `st ⊨ φ`, then
`W_L(φ, st) = {φ}`. -/
theorem weaken_of_realize {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    {φ : L.Form} {st : FOState.{u, v, w, s} Sig V}
    (hφ : L.IsCanon bo φ) (hsat : L.Realize st φ) :
    L.weaken bo φ st = {φ} := by
  rw [weaken_eq_minSubsumes_canon]
  ext ψ
  rw [L.mem_minSubsumes]
  constructor
  · rintro ⟨⟨_, hsub, _⟩, hmin⟩
    by_contra hne
    exact hmin φ ⟨hφ, L.subsumes_refl φ, hsat⟩ (Ne.symm hne) hsub
  · intro h
    rw [Set.mem_singleton_iff.mp h]
    refine ⟨⟨hφ, L.subsumes_refl φ, hsat⟩, fun θ hθ hne hθφ => ?_⟩
    exact hne (L.subsumes_antisymm_on_canon bo hθ.1 hφ hθφ hθ.2.1)

/-- Theorem 4 (Base case `L_A`, `main.tex:731-735`). -/
theorem weaken_base {A : Set (Sig.Formula V)} {hfin : A.Finite}
    {hclosed : ∀ φ ∈ A, ∀ π : Equiv.Perm V, permFormula π φ ∈ A}
    (bo : (BoundedLang.base A hfin hclosed).BaseOrder)
    {φ : (BoundedLang.base A hfin hclosed).Form} {st : FOState.{u, v, w, s} Sig V}
    (hunsat : ¬ (BoundedLang.base A hfin hclosed).Realize st φ) :
    (φ.val = ⊥ →
      (BoundedLang.base A hfin hclosed).weaken bo φ st =
        {ψ : BaseForm Sig V A | ψ.val ∈ A ∧ (BoundedLang.base A hfin hclosed).Realize st ψ}) ∧
    (φ.val ≠ ⊥ → (BoundedLang.base A hfin hclosed).weaken bo φ st = ∅) := by
  let L := BoundedLang.base A hfin hclosed
  constructor
  · intro hbot
    rw [L.weaken_eq_minSubsumes_canon bo φ st]
    ext ψ
    rw [L.mem_minSubsumes]
    constructor
    · rintro ⟨⟨_, _, hsat⟩, _⟩
      rcases ψ.mem with hψbot | hψA
      · change ψ.val.Realize st.asgn at hsat
        rw [hψbot] at hsat
        exact False.elim hsat
      · exact ⟨hψA, hsat⟩
    · rintro ⟨_, hsat⟩
      refine ⟨⟨BoundedLang.canon_base bo ψ, Or.inl hbot, hsat⟩, ?_⟩
      rintro θ ⟨_, _, hθsat⟩ hne hθψ
      rcases hθψ with hθbot | rfl
      · change θ.val.Realize st.asgn at hθsat
        rw [hθbot] at hθsat
        exact False.elim hθsat
      · exact hne rfl
  · intro hbot
    rw [L.weaken_eq_minSubsumes_canon bo φ st]
    ext ψ
    rw [L.mem_minSubsumes]
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, hsub, hsat⟩, _⟩
    rcases hsub with hφbot | rfl
    · exact hbot hφbot
    · exact hunsat hsat

/-- Theorem 4 (Binary disjunction `∨[L₁, L₂]`, `main.tex:738-740`). -/
theorem weaken_orBin {bv₁ bv₂ : Finset V}
    (L₁ : BoundedLang Sig V bv₁) (L₂ : BoundedLang Sig V bv₂)
    (bo : (L₁.orBin L₂).BaseOrder)
    {φ : (L₁.orBin L₂).Form} {st : FOState.{u, v, w, s} Sig V}
    (hφ : (L₁.orBin L₂).IsCanon bo φ) (hunsat : ¬ (L₁.orBin L₂).Realize st φ) :
    (L₁.orBin L₂).weaken bo φ st =
      {ψ : BinForm L₁.Form L₂.Form |
          ∃ ψ₁ ∈ L₁.weaken bo.1 φ.left st, ψ = ⟨ψ₁, φ.right⟩} ∪
      {ψ : BinForm L₁.Form L₂.Form |
          ∃ ψ₂ ∈ L₂.weaken bo.2 φ.right st, ψ = ⟨φ.left, ψ₂⟩} := by
  let L := L₁.orBin L₂
  have hφ₁ : L₁.IsCanon bo.1 φ.left := ((L₁.isCanon_orBin_iff L₂ bo φ).mp hφ).1
  have hφ₂ : L₂.IsCanon bo.2 φ.right := ((L₁.isCanon_orBin_iff L₂ bo φ).mp hφ).2
  have hunsat₁ : ¬ L₁.Realize st φ.left := fun h => hunsat (Or.inl h)
  have hunsat₂ : ¬ L₂.Realize st φ.right := fun h => hunsat (Or.inr h)
  let T : Set L.Form :=
    {ψ | ∃ ψ₁ ∈ L₁.weaken bo.1 φ.left st, ψ = ⟨ψ₁, φ.right⟩} ∪
    {ψ | ∃ ψ₂ ∈ L₂.weaken bo.2 φ.right st, ψ = ⟨φ.left, ψ₂⟩}
  let S : Set L.Form := {ψ | L.IsCanon bo ψ ∧ L.Subsumes φ ψ ∧ L.Realize st ψ}
  have hTS : T ⊆ S := by
    rintro ψ (⟨ψ₁, hψ₁, rfl⟩ | ⟨ψ₂, hψ₂, rfl⟩)
    · exact ⟨(L₁.isCanon_orBin_iff L₂ bo _).mpr ⟨L₁.isCanon_of_mem_weaken bo.1 hψ₁, hφ₂⟩,
        ⟨L₁.subsumes_of_mem_weaken bo.1 hψ₁, L₂.subsumes_refl φ.right⟩,
        Or.inl (L₁.realize_of_mem_weaken bo.1 hψ₁)⟩
    · exact ⟨(L₁.isCanon_orBin_iff L₂ bo _).mpr ⟨hφ₁, L₂.isCanon_of_mem_weaken bo.2 hψ₂⟩,
        ⟨L₁.subsumes_refl φ.left, L₂.subsumes_of_mem_weaken bo.2 hψ₂⟩,
        Or.inr (L₂.realize_of_mem_weaken bo.2 hψ₂)⟩
  have hcov : ∀ ψ ∈ S, ∃ θ ∈ T, L.Subsumes θ ψ := by
    rintro ψ ⟨_, ⟨hsub₁, hsub₂⟩, hsat₁ | hsat₂⟩
    · obtain ⟨θ₁, hθ₁, hθ₁ψ⟩ := L₁.exists_mem_weaken_subsumes bo.1 hsub₁ hsat₁
      exact ⟨⟨θ₁, φ.right⟩, Or.inl ⟨θ₁, hθ₁, rfl⟩, ⟨hθ₁ψ, hsub₂⟩⟩
    · obtain ⟨θ₂, hθ₂, hθ₂ψ⟩ := L₂.exists_mem_weaken_subsumes bo.2 hsub₂ hsat₂
      exact ⟨⟨φ.left, θ₂⟩, Or.inr ⟨θ₂, hθ₂, rfl⟩, ⟨hsub₁, hθ₂ψ⟩⟩
  have hanti : IsAntichain L.Subsumes T := by
    rintro a (⟨a₁, ha₁, rfl⟩ | ⟨a₂, ha₂, rfl⟩) b (⟨b₁, hb₁, rfl⟩ | ⟨b₂, hb₂, rfl⟩) hne ⟨hs₁, hs₂⟩
    · have heq := (L₁.weaken_isAntichain bo.1 φ.left st).eq ha₁ hb₁ hs₁
      exact hne (BinForm.ext heq rfl)
    · exact hunsat₁ (L₁.realize_of_subsumes st hs₁ (L₁.realize_of_mem_weaken bo.1 ha₁))
    · exact hunsat₂ (L₂.realize_of_subsumes st hs₂ (L₂.realize_of_mem_weaken bo.2 ha₂))
    · have heq := (L₂.weaken_isAntichain bo.2 φ.right st).eq ha₂ hb₂ hs₂
      exact hne (BinForm.ext rfl heq)
  rw [L.weaken_eq_minSubsumes_canon bo φ st,
    ← L.minSubsumes_eq_of_subset_of_forall_subsumes bo hTS (fun _ h => h.1) hcov,
    L.minSubsumes_eq_self_of_isAntichain hanti]

/-- Theorem 4 (Binary conjunction `∧[L₁, L₂]`, `main.tex:743-746`). -/
theorem weaken_andBin {bv₁ bv₂ : Finset V}
    (L₁ : BoundedLang Sig V bv₁) (L₂ : BoundedLang Sig V bv₂)
    (bo : (L₁.andBin L₂).BaseOrder)
    (φ : (L₁.andBin L₂).Form) (st : FOState.{u, v, w, s} Sig V) :
    (L₁.andBin L₂).weaken bo φ st =
      {ψ : BinForm L₁.Form L₂.Form |
        ψ.left ∈ L₁.weaken bo.1 φ.left st ∧ ψ.right ∈ L₂.weaken bo.2 φ.right st} := by
  let L := L₁.andBin L₂
  let T : Set L.Form :=
    {ψ | ψ.left ∈ L₁.weaken bo.1 φ.left st ∧ ψ.right ∈ L₂.weaken bo.2 φ.right st}
  let S : Set L.Form := {ψ | L.IsCanon bo ψ ∧ L.Subsumes φ ψ ∧ L.Realize st ψ}
  have hTS : T ⊆ S := fun ψ ⟨h₁, h₂⟩ =>
    ⟨(L₁.isCanon_andBin_iff L₂ bo ψ).mpr
        ⟨L₁.isCanon_of_mem_weaken bo.1 h₁, L₂.isCanon_of_mem_weaken bo.2 h₂⟩,
      ⟨L₁.subsumes_of_mem_weaken bo.1 h₁, L₂.subsumes_of_mem_weaken bo.2 h₂⟩,
      ⟨L₁.realize_of_mem_weaken bo.1 h₁, L₂.realize_of_mem_weaken bo.2 h₂⟩⟩
  have hcov : ∀ ψ ∈ S, ∃ θ ∈ T, L.Subsumes θ ψ := by
    rintro ψ ⟨_, ⟨hsub₁, hsub₂⟩, ⟨hsat₁, hsat₂⟩⟩
    obtain ⟨θ₁, hθ₁, hθ₁ψ⟩ := L₁.exists_mem_weaken_subsumes bo.1 hsub₁ hsat₁
    obtain ⟨θ₂, hθ₂, hθ₂ψ⟩ := L₂.exists_mem_weaken_subsumes bo.2 hsub₂ hsat₂
    exact ⟨⟨θ₁, θ₂⟩, ⟨hθ₁, hθ₂⟩, ⟨hθ₁ψ, hθ₂ψ⟩⟩
  have hanti : IsAntichain L.Subsumes T := by
    rintro a ⟨ha₁, ha₂⟩ b ⟨hb₁, hb₂⟩ hne ⟨hs₁, hs₂⟩
    exact hne (BinForm.ext
      ((L₁.weaken_isAntichain bo.1 φ.left st).eq ha₁ hb₁ hs₁)
      ((L₂.weaken_isAntichain bo.2 φ.right st).eq ha₂ hb₂ hs₂))
  rw [L.weaken_eq_minSubsumes_canon bo φ st,
    ← L.minSubsumes_eq_of_subset_of_forall_subsumes bo hTS (fun _ h => h.1) hcov,
    L.minSubsumes_eq_self_of_isAntichain hanti]

/-- Sorts a list of formulas in `L` according to `≤_L` (`⟨φ̄⟩_{≤_L}`). -/
def sortFormList {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    (l : List L.Form) : List L.Form :=
  let _ := L.totalLinearOrder bo
  l.mergeSort (fun a b => decide (a ≤ b))

lemma sortFormList_length {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    (l : List L.Form) : (L.sortFormList bo l).length = l.length := by
  let _ := L.totalLinearOrder bo
  exact List.length_mergeSort l

lemma sortFormList_perm {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    (l : List L.Form) : (L.sortFormList bo l).Perm l := by
  let _ := L.totalLinearOrder bo
  exact List.mergeSort_perm l _

lemma sortFormList_pairwise {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    (l : List L.Form) : (L.sortFormList bo l).Pairwise (L.totalLinearOrder bo).le := by
  let _ := L.totalLinearOrder bo
  exact List.pairwise_mergeSort' (r := (· ≤ ·)) l

/-- Theorem 4 (Homogeneous disjunction `∨_k[L]`, `main.tex:749-759`). -/
theorem weaken_orK {bv : Finset V} (k : ℕ) (L : BoundedLang Sig V bv) (bo : (L.orK k).BaseOrder)
    {φ : (L.orK k).Form} {st : FOState.{u, v, w, s} Sig V}
    (hφ : (L.orK k).IsCanon bo φ) :
    (L.orK k).weaken bo φ st =
      (L.orK k).minSubsumes (
        {γ : (L.orK k).Form |
          ∃ (i : Fin φ.disjuncts.length) (ψ : L.Form),
            ψ ∈ L.weaken bo φ.disjuncts[i] st ∧
            γ.disjuncts = L.sortFormList bo (φ.disjuncts.set i.1 ψ)} ∪
        {γ : (L.orK k).Form |
          φ.disjuncts.length < k ∧
          ∃ ψ : L.Form,
            ψ ∈ L.weaken bo L.bot st ∧
            γ.disjuncts = L.sortFormList bo (φ.disjuncts ++ [ψ])}) := by
  let Lk := L.orK k
  have hφ_can : ∀ d ∈ φ.disjuncts, L.IsCanon bo d := ((L.isCanon_orK_iff bo φ).mp hφ).1
  let W₁ : Set Lk.Form :=
    {γ | ∃ (i : Fin φ.disjuncts.length) (ψ : L.Form),
      ψ ∈ L.weaken bo φ.disjuncts[i] st ∧
      γ.disjuncts = L.sortFormList bo (φ.disjuncts.set i.1 ψ)}
  let W₂ : Set Lk.Form :=
    {γ | φ.disjuncts.length < k ∧ ∃ ψ : L.Form,
      ψ ∈ L.weaken bo L.bot st ∧
      γ.disjuncts = L.sortFormList bo (φ.disjuncts ++ [ψ])}
  let S : Set Lk.Form := {ψ | Lk.IsCanon bo ψ ∧ Lk.Subsumes φ ψ ∧ Lk.Realize st ψ}
  have hTS : W₁ ∪ W₂ ⊆ S := by
    rintro γ (⟨i, ψ, hψ, hdisj⟩ | ⟨hlt, ψ, hψ, hdisj⟩)
    · have hperm : γ.disjuncts.Perm (φ.disjuncts.set i.1 ψ) :=
        hdisj ▸ L.sortFormList_perm bo _
      refine ⟨(L.isCanon_orK_iff bo γ).mpr ⟨?_, hdisj ▸ L.sortFormList_pairwise bo _⟩, ?_, ?_⟩
      · intro d hd
        have hd' := hperm.mem_iff.mp hd
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd'
        have hj' : j < φ.disjuncts.length := by simpa using hj
        by_cases hji : i.1 = j
        · subst hji
          rw [List.getElem_set_self]
          exact L.isCanon_of_mem_weaken bo hψ
        · rw [List.getElem_set_ne hji]
          exact hφ_can _ (List.getElem_mem hj')
      · obtain ⟨e, he⟩ := list_perm_exists_equiv_getElem hperm.symm
        let m : Fin φ.disjuncts.length → Fin γ.disjuncts.length :=
          fun j => e (j.cast (List.length_set).symm)
        refine ⟨m, e.injective.comp (Fin.cast_injective _), fun j => ?_⟩
        have hget : γ.disjuncts[m j] = (φ.disjuncts.set i.1 ψ)[j.1]'(by simp) :=
          (he (j.cast (List.length_set).symm)).symm
        rw [hget]
        by_cases hji : j.1 = i.1
        · have hj_eq : j = i := Fin.ext hji
          subst hj_eq
          simp only [List.getElem_set_self]
          exact L.subsumes_of_mem_weaken bo hψ
        · simp only [List.getElem_set_ne (Ne.symm hji)]
          exact L.subsumes_refl _
      · refine ⟨ψ, hperm.mem_iff.mpr ?_, L.realize_of_mem_weaken bo hψ⟩
        have hmem_set : (φ.disjuncts.set i.1 ψ)[i.1]'(by simp) ∈ φ.disjuncts.set i.1 ψ :=
          List.getElem_mem _
        simpa [List.getElem_set_self] using hmem_set
    · have hperm : γ.disjuncts.Perm (φ.disjuncts ++ [ψ]) :=
        hdisj ▸ L.sortFormList_perm bo _
      refine ⟨(L.isCanon_orK_iff bo γ).mpr ⟨?_, hdisj ▸ L.sortFormList_pairwise bo _⟩, ?_, ?_⟩
      · intro d hd
        have hd' := hperm.mem_iff.mp hd
        rcases List.mem_append.mp hd' with hdφ | hdψ
        · exact hφ_can d hdφ
        · rw [List.mem_singleton.mp hdψ]
          exact L.isCanon_of_mem_weaken bo hψ
      · obtain ⟨e, he⟩ := list_perm_exists_equiv_getElem hperm.symm
        let emb : Fin φ.disjuncts.length → Fin (φ.disjuncts ++ [ψ]).length :=
          fun j => ⟨j.1, by simp [Nat.lt_succ_of_lt j.2]⟩
        have hemb_inj : Function.Injective emb := fun a b hab =>
          Fin.ext (by simpa [emb] using congrArg Fin.val hab)
        refine ⟨e ∘ emb, e.injective.comp hemb_inj, fun j => ?_⟩
        have hget : γ.disjuncts[(e ∘ emb) j] = (φ.disjuncts ++ [ψ])[emb j] := (he (emb j)).symm
        rw [hget]
        change L.Subsumes φ.disjuncts[j.1] (φ.disjuncts ++ [ψ])[j.1]
        rw [List.getElem_append_left j.2]
        exact L.subsumes_refl _
      · refine ⟨ψ, hperm.mem_iff.mpr (List.mem_append_right _ (List.mem_singleton_self _)),
          L.realize_of_mem_weaken bo hψ⟩
  have hcov : ∀ θ ∈ S, ∃ γ ∈ W₁ ∪ W₂, Lk.Subsumes γ θ := by
    rintro θ ⟨_, ⟨m, hm_inj, hm⟩, ⟨d, hd, hdsat⟩⟩
    obtain ⟨jstar, hjstar, rfl⟩ := List.getElem_of_mem hd
    by_cases hrange : ∃ i : Fin φ.disjuncts.length, m i = ⟨jstar, hjstar⟩
    · obtain ⟨i₀, hi₀⟩ := hrange
      have hsub_i₀ : L.Subsumes φ.disjuncts[i₀] θ.disjuncts[jstar] := by
        simpa [hi₀] using hm i₀
      obtain ⟨ψ, hψ, hψθ⟩ := L.exists_mem_weaken_subsumes bo hsub_i₀ hdsat
      let l' := L.sortFormList bo (φ.disjuncts.set i₀.1 ψ)
      have hlen' : l'.length ≤ k := by
        rw [L.sortFormList_length, List.length_set]
        exact φ.length_le
      refine ⟨⟨l', hlen'⟩, Or.inl ⟨i₀, ψ, hψ, rfl⟩, ?_⟩
      obtain ⟨e, he⟩ :=
        list_perm_exists_equiv_getElem (L.sortFormList_perm bo (φ.disjuncts.set i₀.1 ψ))
      let m' : Fin l'.length → Fin θ.disjuncts.length :=
        fun r => m ((e r).cast List.length_set)
      refine ⟨m', hm_inj.comp ((Fin.cast_injective _).comp e.injective), fun r => ?_⟩
      have hget : l'[r] = (φ.disjuncts.set i₀.1 ψ)[(e r).1] := he r
      rw [hget]
      let idx : Fin φ.disjuncts.length := (e r).cast List.length_set
      by_cases hidx : idx = i₀
      · have hval : (e r).1 = i₀.1 := congrArg Fin.val hidx
        have hmi : m' r = ⟨jstar, hjstar⟩ := by
          change m idx = _
          rw [hidx, hi₀]
        simp only [hval, List.getElem_set_self, hmi]
        exact hψθ
      · have hne : i₀.1 ≠ (e r).1 := fun h => hidx (Fin.ext h.symm)
        simp only [List.getElem_set_ne hne]
        exact hm idx
    · push Not at hrange
      have hlt_len : φ.disjuncts.length < θ.disjuncts.length := by
        have hle_len : φ.disjuncts.length ≤ θ.disjuncts.length := by
          simpa using Fintype.card_le_of_injective m hm_inj
        by_contra hnot
        have heq : φ.disjuncts.length = θ.disjuncts.length := by omega
        have hbij : Function.Bijective (fun i : Fin φ.disjuncts.length => (m i).cast heq.symm) :=
          Finite.injective_iff_bijective.mp ((Fin.cast_injective _).comp hm_inj)
        obtain ⟨i, hi⟩ := hbij.2 (Fin.cast heq.symm ⟨jstar, hjstar⟩)
        exact hrange i (by simpa using congrArg (Fin.cast heq) hi)
      have hlt_k : φ.disjuncts.length < k := lt_of_lt_of_le hlt_len θ.length_le
      obtain ⟨ψ, hψ, hψθ⟩ := L.exists_mem_weaken_subsumes bo (L.bot_subsumes _) hdsat
      let l' := L.sortFormList bo (φ.disjuncts ++ [ψ])
      have hlen' : l'.length ≤ k := by
        rw [L.sortFormList_length, List.length_append, List.length_singleton]
        omega
      refine ⟨⟨l', hlen'⟩, Or.inr ⟨hlt_k, ψ, hψ, rfl⟩, ?_⟩
      obtain ⟨e, he⟩ := list_perm_exists_equiv_getElem (L.sortFormList_perm bo (φ.disjuncts ++ [ψ]))
      let m0 : Fin (φ.disjuncts ++ [ψ]).length → Fin θ.disjuncts.length := fun r =>
        if hr : r.1 < φ.disjuncts.length then m ⟨r.1, hr⟩ else ⟨jstar, hjstar⟩
      have hm0_inj : Function.Injective m0 := by
        intro a b hab
        simp only [m0] at hab
        split_ifs at hab with ha hb hb
        · exact Fin.ext (by simpa using congrArg Fin.val (hm_inj hab))
        · exact absurd hab (hrange ⟨a.1, ha⟩)
        · exact absurd hab.symm (hrange ⟨b.1, hb⟩)
        · have ha_len : a.1 < φ.disjuncts.length + 1 := by simpa using a.2
          have hb_len : b.1 < φ.disjuncts.length + 1 := by simpa using b.2
          exact Fin.ext (by omega)
      refine ⟨m0 ∘ e, hm0_inj.comp e.injective, fun r => ?_⟩
      have hget : l'[r] = (φ.disjuncts ++ [ψ])[e r] := he r
      rw [hget]
      simp only [Function.comp_apply, m0]
      split_ifs with hr
      · change L.Subsumes (φ.disjuncts ++ [ψ])[(e r).1] θ.disjuncts[m ⟨(e r).1, hr⟩]
        rw [List.getElem_append_left hr]
        exact hm ⟨(e r).1, hr⟩
      · have heq_len : (e r).1 = φ.disjuncts.length := by
          have hlt2 : (e r).1 < φ.disjuncts.length + 1 := by simpa using (e r).2
          omega
        have hlast : (φ.disjuncts ++ [ψ])[(e r).1] = ψ := by
          simp [heq_len]
        simpa [hlast] using hψθ
  rw [Lk.weaken_eq_minSubsumes_canon bo φ st,
    Lk.minSubsumes_eq_of_subset_of_forall_subsumes bo hTS (fun _ h => h.1) hcov]

/-- Theorem 4 (Homogeneous conjunction `∧_ω[L]`, repaired for empty union, `main.tex:761-762`).
Let `M = min_{⊑_L} (⋃_{c ∈ φ̄} W_L(c, st))`.
- If `M` is nonempty, then `W_{∧_ω[L]}(⋀ φ̄, st) = {⋀ ⟨M⟩_{≤_L}}`.
- If `M` is empty, then `W_{∧_ω[L]}(⋀ φ̄, st) = ∅`. -/
theorem weaken_andOmega {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.andOmega.BaseOrder)
    (φ : L.andOmega.Form) (st : FOState.{u, v, w, s} Sig V) :
    let _ := L.totalLinearOrder bo
    let M : Set L.Form :=
      L.minSubsumes (⋃ c ∈ ({c | c ∈ φ.conjuncts} : Set L.Form), L.weaken bo c st)
    (M = ∅ → L.andOmega.weaken bo φ st = ∅) ∧
    (M.Nonempty →
      ∃ Mfin : Finset L.Form, (Mfin : Set L.Form) = M ∧
        ∃ hne : Mfin.sort (· ≤ ·) ≠ [],
          L.andOmega.weaken bo φ st = {⟨Mfin.sort (· ≤ ·), hne⟩}) := by
  classical
  let _ := L.totalLinearOrder bo
  let U : Set L.Form := ⋃ c ∈ ({c | c ∈ φ.conjuncts} : Set L.Form), L.weaken bo c st
  let M : Set L.Form := L.minSubsumes U
  have hU_can : U ⊆ L.canonSet bo := by
    intro ψ hψ
    simp only [U, Set.mem_iUnion, exists_prop] at hψ
    obtain ⟨c, _, hc⟩ := hψ
    exact L.isCanon_of_mem_weaken bo hc
  have hM_fin : M.Finite :=
    (L.finite_canonSet bo).subset (fun _ h => hU_can (L.minSubsumes_subset U h))
  constructor
  · intro hM_empty
    ext θ
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hθ
    have hsub := L.andOmega.subsumes_of_mem_weaken bo hθ
    have hsat := L.andOmega.realize_of_mem_weaken bo hθ
    rcases hsub with ⟨m, hm⟩
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil θ.conjuncts θ.ne_nil
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
    obtain ⟨ψ, hψ, _⟩ := L.exists_mem_weaken_subsumes bo (hm ⟨j, hj⟩) (hsat _ hd)
    have hψU : ψ ∈ U := Set.mem_biUnion (List.getElem_mem _) hψ
    obtain ⟨m₀, hm₀, _⟩ := L.exists_minSubsumes_subsumes bo hU_can hψU
    rw [hM_empty] at hm₀
    exact hm₀
  · intro hMne
    let Mfin : Finset L.Form := hM_fin.toFinset
    have hMfin_eq : (Mfin : Set L.Form) = M := hM_fin.coe_toFinset
    have hmem_Mfin : ∀ a, a ∈ Mfin ↔ a ∈ M := fun a => hM_fin.mem_toFinset
    have hne : Mfin.sort (· ≤ ·) ≠ [] := by
      intro hnil
      obtain ⟨a, ha⟩ := hMne
      have hmem : a ∈ Mfin.sort (· ≤ ·) := (Finset.mem_sort _).mpr ((hmem_Mfin a).mpr ha)
      rw [hnil] at hmem
      cases hmem
    refine ⟨Mfin, hMfin_eq, hne, ?_⟩
    let γ : L.andOmega.Form := ⟨Mfin.sort (· ≤ ·), hne⟩
    have hγ_can : L.andOmega.IsCanon bo γ := by
      rw [L.isCanon_andOmega_iff bo γ]
      have hnodup := Finset.sort_nodup Mfin (· ≤ ·)
      have hpw_le := Finset.pairwise_sort Mfin (· ≤ ·)
      refine ⟨fun c hc =>
        hU_can (L.minSubsumes_subset U ((hmem_Mfin c).mp ((Finset.mem_sort _).mp hc))),
        ?_, ?_⟩
      · refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
        have hle := List.pairwise_iff_getElem.mp hpw_le i j hi hj hij
        have hne' : (Mfin.sort (· ≤ ·))[i] ≠ (Mfin.sort (· ≤ ·))[j] :=
          fun heq => Nat.ne_of_lt hij
            (congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnodup
              (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))
        exact lt_of_le_of_ne hle hne'
      · intro a ha b hb hne' hab
        have haM : a ∈ M := (hmem_Mfin a).mp ((Finset.mem_sort _).mp ha)
        have hbM : b ∈ M := (hmem_Mfin b).mp ((Finset.mem_sort _).mp hb)
        exact (L.minSubsumes_isAntichain U) haM hbM hne' hab
    have hγ_sub : L.andOmega.Subsumes φ γ := by
      have hex : ∀ j : Fin γ.conjuncts.length,
          ∃ i : Fin φ.conjuncts.length, L.Subsumes φ.conjuncts[i] γ.conjuncts[j] := by
        intro j
        have hjM : γ.conjuncts[j] ∈ M :=
          (hmem_Mfin _).mp ((Finset.mem_sort _).mp (List.getElem_mem j.2))
        have hjU : γ.conjuncts[j] ∈ U := L.minSubsumes_subset U hjM
        simp only [U, Set.mem_iUnion, exists_prop] at hjU
        obtain ⟨c, hc, hcw⟩ := hjU
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        exact ⟨⟨i, hi⟩, L.subsumes_of_mem_weaken bo hcw⟩
      exact ⟨fun j => (hex j).choose, fun j => (hex j).choose_spec⟩
    have hγ_sat : L.andOmega.Realize st γ := by
      intro c hc
      have hcM : c ∈ M := (hmem_Mfin c).mp ((Finset.mem_sort _).mp hc)
      have hcU : c ∈ U := L.minSubsumes_subset U hcM
      simp only [U, Set.mem_iUnion, exists_prop] at hcU
      obtain ⟨d, _, hdw⟩ := hcU
      exact L.realize_of_mem_weaken bo hdw
    have hγ_min : ∀ θ : L.andOmega.Form, L.andOmega.IsCanon bo θ →
        L.andOmega.Subsumes φ θ → L.andOmega.Realize st θ → L.andOmega.Subsumes γ θ := by
      intro θ _ ⟨m, hm⟩ hθsat
      have hex : ∀ j : Fin θ.conjuncts.length,
          ∃ i : Fin γ.conjuncts.length, L.Subsumes γ.conjuncts[i] θ.conjuncts[j] := by
        intro j
        obtain ⟨ψ, hψ, hψθ⟩ := L.exists_mem_weaken_subsumes bo (hm j) (hθsat _ (List.getElem_mem _))
        have hψU : ψ ∈ U := Set.mem_biUnion (List.getElem_mem _) hψ
        obtain ⟨m₀, hm₀, hm₀ψ⟩ := L.exists_minSubsumes_subsumes bo hU_can hψU
        have hm₀_mem : m₀ ∈ γ.conjuncts := (Finset.mem_sort _).mpr ((hmem_Mfin m₀).mpr hm₀)
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm₀_mem
        exact ⟨⟨i, hi⟩, L.subsumes_trans hm₀ψ hψθ⟩
      exact ⟨fun j => (hex j).choose, fun j => (hex j).choose_spec⟩
    rw [L.andOmega.weaken_eq_minSubsumes_canon bo φ st]
    ext θ
    rw [L.andOmega.mem_minSubsumes]
    constructor
    · rintro ⟨⟨hθcan, hθsub, hθsat⟩, hmin⟩
      by_contra hne'
      exact hmin γ ⟨hγ_can, hγ_sub, hγ_sat⟩ (Ne.symm hne') (hγ_min θ hθcan hθsub hθsat)
    · rintro rfl
      refine ⟨⟨hγ_can, hγ_sub, hγ_sat⟩, fun θ hθ hne' hθγ => ?_⟩
      exact hne' (L.andOmega.subsumes_antisymm_on_canon bo hθ.1 hγ_can hθγ
        (hγ_min θ hθ.1 hθ.2.1 hθ.2.2))

/-- Theorem 4 (`∧_ω[L]` singleton corollary when the union of weakened conjuncts is nonempty). -/
theorem weaken_andOmega_of_nonempty {bv : Finset V} (L : BoundedLang Sig V bv)
    (bo : L.andOmega.BaseOrder) (φ : L.andOmega.Form) (st : FOState.{u, v, w, s} Sig V)
    (hneU : (⋃ c ∈ ({c | c ∈ φ.conjuncts} : Set L.Form), L.weaken bo c st).Nonempty) :
    let _ := L.totalLinearOrder bo
    ∃ Mfin : Finset L.Form,
      (Mfin : Set L.Form) =
        L.minSubsumes (⋃ c ∈ ({c | c ∈ φ.conjuncts} : Set L.Form), L.weaken bo c st) ∧
      ∃ hne : Mfin.sort (· ≤ ·) ≠ [],
        L.andOmega.weaken bo φ st = {⟨Mfin.sort (· ≤ ·), hne⟩} := by
  let U := ⋃ c ∈ ({c | c ∈ φ.conjuncts} : Set L.Form), L.weaken bo c st
  have hU_can : U ⊆ L.canonSet bo := by
    intro ψ hψ
    simp only [U, Set.mem_iUnion, exists_prop] at hψ
    obtain ⟨c, _, hc⟩ := hψ
    exact L.isCanon_of_mem_weaken bo hc
  obtain ⟨u, hu⟩ := hneU
  obtain ⟨m, hm, _⟩ := L.exists_minSubsumes_subsumes bo hU_can hu
  exact (L.weaken_andOmega bo φ st).2 ⟨m, hm⟩

/-- Theorem 4 (Existential quantification `∃_X[L]`, `main.tex:765-768`). -/
theorem weaken_existsQ {bv X : Finset V} (L : BoundedLang Sig V bv) (hX : Disjoint X bv)
    (bo : (L.existsQ X hX).BaseOrder)
    {φ : (L.existsQ X hX).Form} {st : FOState.{u, v, w, s} Sig V} :
    (L.existsQ X hX).weaken bo φ st =
      (L.existsQ X hX).minSubsumes
        {γ : (L.existsQ X hX).Form |
          ∃ (ν : X → st.Univ) (ψ : L.Form),
            ψ ∈ L.weaken bo φ.body (st.update X ν) ∧
            γ = (L.existsQ X hX).canon bo ⟨ψ⟩} := by
  let Le := L.existsQ X hX
  let T : Set Le.Form :=
    {γ | ∃ (ν : X → st.Univ) (ψ : L.Form),
      ψ ∈ L.weaken bo φ.body (st.update X ν) ∧ γ = Le.canon bo ⟨ψ⟩}
  let S : Set Le.Form := {θ | Le.IsCanon bo θ ∧ Le.Subsumes φ θ ∧ Le.Realize st θ}
  have hTS : T ⊆ S := by
    rintro _ ⟨ν, ψ, hψ, rfl⟩
    have hsub_raw : Le.Subsumes φ ⟨ψ⟩ := by
      refine ⟨1, ?_⟩
      rw [L.permAct_extendPerm_one hX]
      exact L.subsumes_of_mem_weaken bo hψ
    have hsat_raw : Le.Realize st ⟨ψ⟩ := ⟨ν, L.realize_of_mem_weaken bo hψ⟩
    exact ⟨Le.canon_idempotent bo ⟨ψ⟩,
      Le.subsumes_trans hsub_raw (Le.canon_equiv bo ⟨ψ⟩).2,
      Le.realize_of_subsumes st (Le.canon_equiv bo ⟨ψ⟩).2 hsat_raw⟩
  have hcov : ∀ θ ∈ S, ∃ γ ∈ T, Le.Subsumes γ θ := by
    rintro θ ⟨_, ⟨π, hπ⟩, ⟨ν, hν⟩⟩
    have hsat_perm : L.Realize (st.update X (ν ∘ π.symm))
        (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π) θ.body) := by
      rw [L.realize_permAct, FOState.update_relabel_extendPerm]
      have hcomp : (ν ∘ π.symm) ∘ ⇑π = ν := by funext x; simp
      simpa [hcomp] using hν
    obtain ⟨ψ, hψ, hψsub⟩ := L.exists_mem_weaken_subsumes bo hπ hsat_perm
    refine ⟨Le.canon bo ⟨ψ⟩, ⟨ν ∘ π.symm, ψ, hψ, rfl⟩, ?_⟩
    exact Le.subsumes_trans (Le.canon_equiv bo ⟨ψ⟩).1 ⟨π, hψsub⟩
  rw [Le.weaken_eq_minSubsumes_canon bo φ st,
    Le.minSubsumes_eq_of_subset_of_forall_subsumes bo hTS (fun _ h => h.1) hcov]

/-- Auxiliary left-to-right fold implementing `Ω_{φ₀}(s₁, ..., s_n)` (`main.tex:775-780`). -/
noncomputable def weakenIterAux {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    (S : Set L.Form) : List (FOState.{u, v, w, s} Sig V) → Set L.Form
  | [] => S
  | st :: sts => L.weakenIterAux bo (⋃ ψ ∈ S, L.weaken bo ψ st) sts

/-- Iterative single-formula weakening `Ω_{φ₀}(s₁, ..., s_n)` (`main.tex:775-780`). -/
noncomputable def weakenIter {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    (φ₀ : L.Form) (states : List (FOState.{u, v, w, s} Sig V)) : Set L.Form :=
  L.weakenIterAux bo {φ₀} states

private lemma weakenIterAux_sound {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    (states : List (FOState.{u, v, w, s} Sig V)) (S : Set L.Form) (φ₀ : L.Form)
    (hS : ∀ ψ ∈ S, L.IsCanon bo ψ ∧ L.Subsumes φ₀ ψ) :
    ∀ ψ ∈ L.weakenIterAux bo S states,
      L.IsCanon bo ψ ∧ L.Subsumes φ₀ ψ ∧ ∀ st ∈ states, L.Realize st ψ := by
  induction states generalizing S with
  | nil =>
    intro ψ hψ
    exact ⟨(hS ψ hψ).1, (hS ψ hψ).2, fun _ h => by cases h⟩
  | cons st sts ih =>
    intro ψ hψ
    let S' := ⋃ χ ∈ S, L.weaken bo χ st
    have hS' : ∀ χ ∈ S', L.IsCanon bo χ ∧ L.Subsumes φ₀ χ := by
      intro χ hχ
      simp only [S', Set.mem_iUnion, exists_prop] at hχ
      obtain ⟨ρ, hρ, hχw⟩ := hχ
      exact ⟨L.isCanon_of_mem_weaken bo hχw,
        L.subsumes_trans (hS ρ hρ).2 (L.subsumes_of_mem_weaken bo hχw)⟩
    have hstep := ih S' hS' ψ hψ
    have hsat_st : ∀ χ ∈ L.weakenIterAux bo S' sts, L.Realize st χ := by
      have hpres : ∀ (ls : List (FOState.{u, v, w, s} Sig V)) (T : Set L.Form),
          (∀ χ ∈ T, L.Realize st χ) → ∀ χ ∈ L.weakenIterAux bo T ls, L.Realize st χ := by
        intro ls
        induction ls with
        | nil => intro T hT χ hχ; exact hT χ hχ
        | cons st' ls' ih' =>
          intro T hT χ hχ
          refine ih' (⋃ ρ ∈ T, L.weaken bo ρ st') (fun ρ' hρ' => ?_) χ hχ
          simp only [Set.mem_iUnion, exists_prop] at hρ'
          obtain ⟨ρ, hρ, hρ'w⟩ := hρ'
          exact L.realize_of_subsumes st (L.subsumes_of_mem_weaken bo hρ'w) (hT ρ hρ)
      refine hpres sts S' fun χ hχ => ?_
      simp only [S', Set.mem_iUnion, exists_prop] at hχ
      obtain ⟨_, _, hχw⟩ := hχ
      exact L.realize_of_mem_weaken bo hχw
    refine ⟨hstep.1, hstep.2.1, fun st' hst' => ?_⟩
    rcases List.mem_cons.mp hst' with rfl | hmem
    · exact hsat_st ψ hψ
    · exact hstep.2.2 st' hmem

private lemma weakenIterAux_complete {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    (states : List (FOState.{u, v, w, s} Sig V)) (S : Set L.Form) {θ : L.Form}
    (hinit : ∃ ψ ∈ S, L.Subsumes ψ θ) (hsat : ∀ st ∈ states, L.Realize st θ) :
    ∃ ψ ∈ L.weakenIterAux bo S states, L.Subsumes ψ θ := by
  induction states generalizing S with
  | nil => exact hinit
  | cons st sts ih =>
    obtain ⟨ψ₀, hψ₀S, hψ₀θ⟩ := hinit
    obtain ⟨ψ₁, hψ₁w, hψ₁θ⟩ :=
      L.exists_mem_weaken_subsumes bo hψ₀θ (hsat st List.mem_cons_self)
    refine ih (⋃ χ ∈ S, L.weaken bo χ st) ⟨ψ₁, Set.mem_biUnion hψ₀S hψ₁w, hψ₁θ⟩
      (fun st' hst' => hsat st' (List.mem_cons_of_mem st hst'))

/-- Soundness of `weakenIter` (`Ω_{φ₀}`). -/
lemma weakenIter_sound {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    {φ₀ : L.Form} (hφ₀ : L.IsCanon bo φ₀) (states : List (FOState.{u, v, w, s} Sig V))
    {ψ : L.Form} (hψ : ψ ∈ L.weakenIter bo φ₀ states) :
    L.IsCanon bo ψ ∧ L.Subsumes φ₀ ψ ∧ ∀ st ∈ states, L.Realize st ψ :=
  L.weakenIterAux_sound bo states {φ₀} φ₀ (fun x hx => by
    have hx' : x = φ₀ := hx
    subst hx'
    exact ⟨hφ₀, L.subsumes_refl x⟩) ψ hψ

/-- Completeness of `weakenIter` (`Ω_{φ₀}`). -/
lemma weakenIter_complete {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    {φ₀ θ : L.Form} (states : List (FOState.{u, v, w, s} Sig V))
    (hsub : L.Subsumes φ₀ θ) (hsat : ∀ st ∈ states, L.Realize st θ) :
    ∃ ψ ∈ L.weakenIter bo φ₀ states, L.Subsumes ψ θ :=
  L.weakenIterAux_complete bo states {φ₀} ⟨φ₀, rfl, hsub⟩ hsat

/-- Theorem 4 (Universal quantification `∀_X[L]`, `main.tex:771-781`).
For any enumeration `states` of all extended states `{(σ, μ ←∪ ν) | ν : X → U}` (which always
exists since `X` and `st.Univ` are finite), `W_{∀_X[L]}(∀ X. φ, st)` equals
`min_{⊑} { c(∀ X. ψ) | ψ ∈ Ω_φ(states) }`. -/
theorem weaken_forallQ {bv X : Finset V} (L : BoundedLang Sig V bv) (hX : Disjoint X bv)
    (bo : (L.forallQ X hX).BaseOrder)
    {φ : (L.forallQ X hX).Form} {st : FOState.{u, v, w, s} Sig V}
    (hφ : (L.forallQ X hX).IsCanon bo φ)
    (states : List (FOState.{u, v, w, s} Sig V))
    (hstates : ∀ st', st' ∈ states ↔ ∃ ν : X → st.Univ, st' = st.update X ν) :
    (L.forallQ X hX).weaken bo φ st =
      (L.forallQ X hX).minSubsumes
        {γ : (L.forallQ X hX).Form |
          ∃ ψ ∈ L.weakenIter bo φ.body states,
            γ = (L.forallQ X hX).canon bo ⟨ψ⟩} := by
  let La := L.forallQ X hX
  have hbody_can : L.IsCanon bo φ.body := L.isCanon_forallQ_body bo hX hφ
  let T : Set La.Form := {γ | ∃ ψ ∈ L.weakenIter bo φ.body states, γ = La.canon bo ⟨ψ⟩}
  let S : Set La.Form := {θ | La.IsCanon bo θ ∧ La.Subsumes φ θ ∧ La.Realize st θ}
  have hTS : T ⊆ S := by
    rintro _ ⟨ψ, hψ, rfl⟩
    obtain ⟨_, hsub, hsat_all⟩ := L.weakenIter_sound bo hbody_can states hψ
    have hsub_raw : La.Subsumes φ ⟨ψ⟩ := by
      refine ⟨1, ?_⟩
      rw [L.permAct_extendPerm_one hX]
      exact hsub
    have hsat_raw : La.Realize st ⟨ψ⟩ := fun ν =>
      hsat_all (st.update X ν) ((hstates _).mpr ⟨ν, rfl⟩)
    exact ⟨La.canon_idempotent bo ⟨ψ⟩,
      La.subsumes_trans hsub_raw (La.canon_equiv bo ⟨ψ⟩).2,
      La.realize_of_subsumes st (La.canon_equiv bo ⟨ψ⟩).2 hsat_raw⟩
  have hcov : ∀ θ ∈ S, ∃ γ ∈ T, La.Subsumes γ θ := by
    rintro θ ⟨_, ⟨π, hπ⟩, hsat⟩
    have hsat_perm : ∀ st' ∈ states,
        L.Realize st' (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π) θ.body) := by
      intro st' hst'
      obtain ⟨ν, rfl⟩ := (hstates st').mp hst'
      rw [L.realize_permAct, FOState.update_relabel_extendPerm]
      exact hsat (ν ∘ π)
    obtain ⟨ψ, hψ, hψsub⟩ := L.weakenIter_complete bo states hπ hsat_perm
    exact ⟨La.canon bo ⟨ψ⟩, ⟨ψ, hψ, rfl⟩,
      La.subsumes_trans (La.canon_equiv bo ⟨ψ⟩).1 ⟨π, hψsub⟩⟩
  rw [La.weaken_eq_minSubsumes_canon bo φ st,
    La.minSubsumes_eq_of_subset_of_forall_subsumes bo hTS (fun _ h => h.1) hcov]

/-- Existence of a finite enumeration list of all extended states `{(σ, μ ←∪ ν) | ν : X → U}`
(using finiteness of `X` and `st.Univ`). -/
theorem exists_extended_states_list (X : Finset V) (st : FOState.{u, v, w, s} Sig V) :
    ∃ states : List (FOState.{u, v, w, s} Sig V),
      ∀ st', st' ∈ states ↔ ∃ ν : X → st.Univ, st' = st.update X ν := by
  let _ := st.fintypeUniv
  refine ⟨(Finset.univ : Finset (X → st.Univ)).toList.map (st.update X), fun st' => ?_⟩
  simp [eq_comm]

/-- Theorem 4 (Mixed quantifier `∃∀_X[L]`, existential case, `main.tex:784`). -/
theorem weaken_existsForallQ_ex {bv X : Finset V} (L : BoundedLang Sig V bv) (hX : Disjoint X bv)
    (bo : (L.existsForallQ X hX).BaseOrder)
    (φ₀ : L.Form) (st : FOState.{u, v, w, s} Sig V) :
    (L.existsForallQ X hX).weaken bo ⟨.ex, φ₀⟩ st =
      ExistsForm.toExistsForall '' (L.existsQ X hX).weaken bo ⟨φ₀⟩ st := by
  let Lef := L.existsForallQ X hX
  let Le := L.existsQ X hX
  rw [Lef.weaken_eq_minSubsumes_canon bo ⟨.ex, φ₀⟩ st,
    Le.weaken_eq_minSubsumes_canon bo ⟨φ₀⟩ st]
  ext θ
  rw [Lef.mem_minSubsumes]
  constructor
  · rintro ⟨⟨hcan, ⟨hsub, hq⟩, hsat⟩, hmin⟩
    rcases θ with ⟨qθ, bθ⟩
    have hθq : qθ = .ex := Quant.eq_ex_of_subsumes_ex hq
    subst hθq
    have hbody_can : Le.IsCanon bo ⟨bθ⟩ := (L.isCanon_existsForallQ_ex_iff hX bo bθ).mp hcan
    refine ⟨⟨bθ⟩, (Le.mem_minSubsumes).mpr ⟨⟨hbody_can, hsub, hsat⟩, ?_⟩, rfl⟩
    rintro ψ ⟨hψcan, hψsub, hψsat⟩ hne hψθ
    have hne' : ψ.toExistsForall ≠ ⟨.ex, bθ⟩ := fun h =>
      hne (ExistsForm.ext (congrArg ExistsForallForm.body h))
    refine hmin ψ.toExistsForall
      ⟨(L.isCanon_existsForallQ_ex_iff hX bo ψ.body).mpr hψcan, ⟨hψsub, Or.inr rfl⟩, hψsat⟩
      hne' ⟨hψθ, Or.inr rfl⟩
  · rintro ⟨ψ, hψ, rfl⟩
    rw [Le.mem_minSubsumes] at hψ
    rcases hψ with ⟨⟨hψcan, hψsub, hψsat⟩, hmin⟩
    refine ⟨⟨(L.isCanon_existsForallQ_ex_iff hX bo ψ.body).mpr hψcan,
      ⟨hψsub, Or.inr rfl⟩, hψsat⟩, ?_⟩
    rintro ⟨qρ, bρ⟩ ⟨hρcan, ⟨hρsub, hρq⟩, hρsat⟩ hne ⟨hρψ, _⟩
    have hρq_ex : qρ = .ex := Quant.eq_ex_of_subsumes_ex hρq
    subst hρq_ex
    have hne' : (⟨bρ⟩ : Le.Form) ≠ ψ := fun h =>
      hne (ExistsForallForm.ext rfl (congrArg ExistsForm.body h))
    exact hmin ⟨bρ⟩ ⟨(L.isCanon_existsForallQ_ex_iff hX bo bρ).mp hρcan, hρsub, hρsat⟩ hne' hρψ

/-- Theorem 4 (Mixed quantifier `∃∀_X[L]`, universal case, `main.tex:785`). -/
theorem weaken_existsForallQ_all {bv X : Finset V} (L : BoundedLang Sig V bv) (hX : Disjoint X bv)
    (bo : (L.existsForallQ X hX).BaseOrder)
    (φ₀ : L.Form) (st : FOState.{u, v, w, s} Sig V) :
    (L.existsForallQ X hX).weaken bo ⟨.all, φ₀⟩ st =
      (L.existsForallQ X hX).minSubsumes
        (ExistsForm.toExistsForall '' (L.existsQ X hX).weaken bo ⟨φ₀⟩ st ∪
         ForallForm.toExistsForall '' (L.forallQ X hX).weaken bo ⟨φ₀⟩ st) := by
  let Lef := L.existsForallQ X hX
  let Le := L.existsQ X hX
  let La := L.forallQ X hX
  let T : Set Lef.Form :=
    ExistsForm.toExistsForall '' Le.weaken bo ⟨φ₀⟩ st ∪
    ForallForm.toExistsForall '' La.weaken bo ⟨φ₀⟩ st
  let S : Set Lef.Form := {θ | Lef.IsCanon bo θ ∧ Lef.Subsumes ⟨.all, φ₀⟩ θ ∧ Lef.Realize st θ}
  have hTS : T ⊆ S := by
    rintro _ (⟨ψ, hψ, rfl⟩ | ⟨ψ, hψ, rfl⟩)
    · refine ⟨(L.isCanon_existsForallQ_ex_iff hX bo ψ.body).mpr (Le.isCanon_of_mem_weaken bo hψ),
        ⟨Le.subsumes_of_mem_weaken bo hψ, Or.inl rfl⟩, Le.realize_of_mem_weaken bo hψ⟩
    · refine ⟨(L.isCanon_existsForallQ_all_iff hX bo ψ.body).mpr (La.isCanon_of_mem_weaken bo hψ),
        ⟨La.subsumes_of_mem_weaken bo hψ, Or.inl rfl⟩, La.realize_of_mem_weaken bo hψ⟩
  have hcov : ∀ θ ∈ S, ∃ γ ∈ T, Lef.Subsumes γ θ := by
    rintro ⟨qθ, bθ⟩ ⟨_, ⟨hsub, _⟩, hsat⟩
    cases qθ
    · have hsat' : La.Realize st ⟨bθ⟩ := hsat
      have hsub' : La.Subsumes ⟨φ₀⟩ ⟨bθ⟩ := hsub
      obtain ⟨ψ, hψ, hψθ⟩ := La.exists_mem_weaken_subsumes bo hsub' hsat'
      exact ⟨ψ.toExistsForall, Or.inr ⟨ψ, hψ, rfl⟩, ⟨hψθ, Or.inl rfl⟩⟩
    · have hsat' : Le.Realize st ⟨bθ⟩ := hsat
      have hsub' : Le.Subsumes ⟨φ₀⟩ ⟨bθ⟩ := hsub
      obtain ⟨ψ, hψ, hψθ⟩ := Le.exists_mem_weaken_subsumes bo hsub' hsat'
      exact ⟨ψ.toExistsForall, Or.inl ⟨ψ, hψ, rfl⟩, ⟨hψθ, Or.inr rfl⟩⟩
  rw [Lef.weaken_eq_minSubsumes_canon bo ⟨.all, φ₀⟩ st,
    Lef.minSubsumes_eq_of_subset_of_forall_subsumes bo hTS (fun _ h => h.1) hcov]

/-! ### Section 4.2: Weakening Sets of Formulas and Join Theorems -/

/-- Concrete-to-abstract abstraction map `α(S) = {φ ∈ L | ∀ s ∈ S, s ⊨ φ}` (`main.tex:232`). -/
def alpha {bv : Finset V} (L : BoundedLang Sig V bv) (S : Set (FOState.{u, v, w, s} Sig V)) :
    Set L.Form :=
  {φ : L.Form | ∀ st ∈ S, L.Realize st φ}

lemma mem_alpha {bv : Finset V} (L : BoundedLang Sig V bv)
    {S : Set (FOState.{u, v, w, s} Sig V)} {φ : L.Form} :
    φ ∈ L.alpha S ↔ ∀ st ∈ S, L.Realize st φ := by
  rfl

lemma isUpwardClosed_alpha {bv : Finset V} (L : BoundedLang Sig V bv)
    (S : Set (FOState.{u, v, w, s} Sig V)) : L.IsUpwardClosed (L.alpha S) :=
  L.isUpwardClosed_iff.mpr fun _ _ hφ hsub st hst => L.realize_of_subsumes st hsub (hφ st hst)

lemma isUpwardClosed_inter {bv : Finset V} (L : BoundedLang Sig V bv) {F G : Set L.Form}
    (hF : L.IsUpwardClosed F) (hG : L.IsUpwardClosed G) : L.IsUpwardClosed (F ∩ G) :=
  L.isUpwardClosed_iff.mpr fun _ _ hφ hsub =>
    ⟨L.isUpwardClosed_iff.mp hF hφ.1 hsub, L.isUpwardClosed_iff.mp hG hφ.2 hsub⟩

/-- Set-level weaken operator `W_L(R, st) = min_{⊑_L} (⋃_{φ ∈ R} W_L(φ, st))` (`main.tex:840`). -/
noncomputable def weakenSet {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    (R : Set L.Form) (st : FOState.{u, v, w, s} Sig V) : Set L.Form :=
  L.minSubsumes (⋃ φ ∈ R, L.weaken bo φ st)

/-- Theorem 5 (From Weaken to Join, `thm:weakenjoin` in `main.tex:852-858`).
For any upward-closed `F ⊆ L`, representation `R_F`, and state `st`, the representation of
`F ⊔ α({st}) = F ∩ α({st})` is `W_L(R_F, st) = min_{⊑_L} (⋃_{φ ∈ R_F} W_L(φ, st))`. -/
theorem thm_weakenjoin {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    {F : Set L.Form} (hF : L.IsUpwardClosed F) (st : FOState.{u, v, w, s} Sig V) :
    L.setRepr bo (F ∩ L.alpha {st}) = L.weakenSet bo (L.setRepr bo F) st := by
  have hS_eq : L.canon bo '' (F ∩ L.alpha {st}) =
      {ψ : L.Form | L.IsCanon bo ψ ∧ ψ ∈ F ∧ L.Realize st ψ} := by
    ext ψ
    constructor
    · rintro ⟨χ, ⟨hχF, hχsat⟩, rfl⟩
      exact ⟨L.canon_idempotent bo χ, L.isUpwardClosed_iff.mp hF hχF (L.canon_equiv bo χ).2,
        L.realize_of_subsumes st (L.canon_equiv bo χ).2 (hχsat st rfl)⟩
    · rintro ⟨hψcan, hψF, hψsat⟩
      exact ⟨ψ, ⟨hψF, fun _ h => h ▸ hψsat⟩, hψcan⟩
  let T : Set L.Form := ⋃ φ ∈ L.setRepr bo F, L.weaken bo φ st
  let S : Set L.Form := {ψ : L.Form | L.IsCanon bo ψ ∧ ψ ∈ F ∧ L.Realize st ψ}
  have hTS : T ⊆ S := by
    intro ψ hψ
    simp only [T, Set.mem_iUnion, exists_prop] at hψ
    obtain ⟨φ, hφR, hψw⟩ := hψ
    have hφF : φ ∈ F := by
      rw [L.cor_antichain bo hF, L.mem_upClose]
      exact ⟨φ, hφR, L.subsumes_refl φ⟩
    exact ⟨L.isCanon_of_mem_weaken bo hψw,
      L.isUpwardClosed_iff.mp hF hφF (L.subsumes_of_mem_weaken bo hψw),
      L.realize_of_mem_weaken bo hψw⟩
  have hcov : ∀ ψ ∈ S, ∃ θ ∈ T, L.Subsumes θ ψ := by
    rintro ψ ⟨_, hψF, hψsat⟩
    rw [L.cor_antichain bo hF, L.mem_upClose] at hψF
    obtain ⟨φ, hφR, hφψ⟩ := hψF
    obtain ⟨θ, hθw, hθψ⟩ := L.exists_mem_weaken_subsumes bo hφψ hψsat
    exact ⟨θ, Set.mem_biUnion hφR hθw, hθψ⟩
  rw [L.setRepr_eq_minSubsumes bo, weakenSet, hS_eq,
    L.minSubsumes_eq_of_subset_of_forall_subsumes bo hTS (fun _ h => h.1) hcov]

/-- Corollary 3 (Weaken for a Set of States, `thm:weakenjoinset` in `main.tex:860-866`).
Iterating `W_L(·, s_i)` over a finite sequence of states `[s₁, ..., s_n]` computes the
representation of `F ⊔ α({s₁, ..., s_n})`. -/
theorem cor_weakenjoinset {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    {F : Set L.Form} (hF : L.IsUpwardClosed F) (states : List (FOState.{u, v, w, s} Sig V)) :
    L.setRepr bo (F ∩ L.alpha {st | st ∈ states}) =
      states.foldl (L.weakenSet bo) (L.setRepr bo F) := by
  induction states generalizing F with
  | nil =>
    have hα : L.alpha ({st | st ∈ ([] : List (FOState.{u, v, w, s} Sig V))}) = Set.univ := by
      ext φ; simp [alpha]
    rw [hα, Set.inter_univ]
    rfl
  | cons st sts ih =>
    have hF' : L.IsUpwardClosed (F ∩ L.alpha {st}) :=
      L.isUpwardClosed_inter hF (L.isUpwardClosed_alpha {st})
    have hinter : F ∩ L.alpha {x | x ∈ st :: sts} =
        (F ∩ L.alpha {st}) ∩ L.alpha {x | x ∈ sts} := by
      ext φ
      simp only [Set.mem_inter_iff, mem_alpha, Set.mem_ofPred_eq, List.mem_cons,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hφF, hall⟩
        exact ⟨⟨hφF, fun x hx => hall x (Or.inl hx)⟩, fun x hx => hall x (Or.inr hx)⟩
      · rintro ⟨⟨hφF, h1⟩, h2⟩
        refine ⟨hφF, fun x hx => hx.elim (h1 x) (h2 x)⟩
    rw [hinter, List.foldl_cons, ← L.thm_weakenjoin bo hF st]
    exact ih hF'

/-- Corollary 4 (Abstraction of a Set of States, `main.tex:868-870`).
The representation of `α({s₁, ..., s_n})` is obtained by iteratively weakening `{⊥_L}` with
`s₁, ..., s_n`. -/
theorem cor_abstraction_set_of_states {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    (states : List (FOState.{u, v, w, s} Sig V)) :
    L.setRepr bo (L.alpha {st | st ∈ states}) = states.foldl (L.weakenSet bo) {L.bot} := by
  have huniv_up : L.IsUpwardClosed (Set.univ : Set L.Form) :=
    L.isUpwardClosed_iff.mpr fun _ _ _ _ => trivial
  have h := L.cor_weakenjoinset bo huniv_up states
  rw [Set.univ_inter, L.setRepr_univ bo] at h
  exact h

/-! ### Incremental Sorted Antichain Weakening Algorithm (`alg:weaken-set`, `main.tex:876-898`) -/

/-- Filter `R|_{⊭ s} = {ψ ∈ R | s ⊭ ψ}` (`main.tex:889`). -/
def unsatFilter {bv : Finset V} (L : BoundedLang Sig V bv) (R : Set L.Form)
    (st : FOState.{u, v, w, s} Sig V) : Set L.Form :=
  {ψ ∈ R | ¬ L.Realize st ψ}

lemma mem_unsatFilter {bv : Finset V} (L : BoundedLang Sig V bv) {R : Set L.Form}
    {st : FOState.{u, v, w, s} Sig V} {ψ : L.Form} :
    ψ ∈ L.unsatFilter R st ↔ ψ ∈ R ∧ ¬ L.Realize st ψ := by
  rfl

/-- Filter `R|_{⊑ φ} = {ψ ∈ R | ψ ⊑_L φ}` (`main.tex:890`). -/
def subsumingFilter {bv : Finset V} (L : BoundedLang Sig V bv) (R : Set L.Form)
    (φ : L.Form) : Set L.Form :=
  {ψ ∈ R | L.Subsumes ψ φ}

lemma mem_subsumingFilter {bv : Finset V} (L : BoundedLang Sig V bv) {R : Set L.Form}
    {φ ψ : L.Form} :
    ψ ∈ L.subsumingFilter R φ ↔ ψ ∈ R ∧ L.Subsumes ψ φ := by
  rfl

/-- Key observation in `main.tex:897`: for an antichain `R`, no satisfied formula `φ ∈ R \ R|_{⊭ s}`
can be subsumed by any weakening `θ ∈ W_L(ψ, s)` of an unsatisfied formula `ψ ∈ R|_{⊭ s}`. -/
theorem not_subsumed_by_weakened_unsat {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    {R : Set L.Form} (hanti : IsAntichain L.Subsumes R)
    {st : FOState.{u, v, w, s} Sig V} {φ ψ θ : L.Form}
    (hφ : φ ∈ R \ L.unsatFilter R st) (hψ : ψ ∈ L.unsatFilter R st)
    (hθ : θ ∈ L.weaken bo ψ st) : ¬ L.Subsumes θ φ := by
  intro hθφ
  have hψφ : L.Subsumes ψ φ := L.subsumes_trans (L.subsumes_of_mem_weaken bo hθ) hθφ
  have hne : ψ ≠ φ := by
    rintro rfl
    exact hφ.2 hψ
  exact hanti hψ.1 hφ.1 hne hψφ

/-- Incremental insertion loop (`main.tex:894-896`): traverses a candidate list in ascending `≤_L`
order and inserts `φ` into `R` iff `R|_{⊑ φ} = ∅`. -/
noncomputable def weakenSetInsertLoop {bv : Finset V} (L : BoundedLang Sig V bv)
    (R : Set L.Form) : List L.Form → Set L.Form
  | [] => R
  | φ :: cs =>
      let _ := Classical.propDecidable (L.subsumingFilter R φ = ∅)
      L.weakenSetInsertLoop (if L.subsumingFilter R φ = ∅ then insert φ R else R) cs

private lemma weakenSetInsertLoop_eq_minSubsumes {bv : Finset V} (L : BoundedLang Sig V bv)
    (bo : L.BaseOrder) (cs : List L.Form) (R : Set L.Form)
    (hR_can : R ⊆ L.canonSet bo) (hR_anti : IsAntichain L.Subsumes R)
    (hcs_can : ∀ c ∈ cs, L.IsCanon bo c)
    (hcs_sort : cs.Pairwise (L.totalLinearOrder bo).le)
    (hno_sub_R : ∀ c ∈ cs, ∀ r ∈ R, c ≠ r → ¬ L.Subsumes c r) :
    L.weakenSetInsertLoop R cs = L.minSubsumes (R ∪ {c | c ∈ cs}) := by
  induction cs generalizing R with
  | nil =>
    have hempty : ({c : L.Form | c ∈ ([] : List L.Form)}) = ∅ := by ext; simp
    rw [weakenSetInsertLoop, hempty, Set.union_empty, L.minSubsumes_eq_self_of_isAntichain hR_anti]
  | cons a cs ih =>
    have ha_can : L.IsCanon bo a := hcs_can a List.mem_cons_self
    have hcs_can' : ∀ c ∈ cs, L.IsCanon bo c := fun c hc => hcs_can c (List.mem_cons_of_mem a hc)
    have hcs_sort' : cs.Pairwise (L.totalLinearOrder bo).le := (List.pairwise_cons.mp hcs_sort).2
    have ha_le_cs : ∀ c ∈ cs, L.TotalLE bo a c := (List.pairwise_cons.mp hcs_sort).1
    have hno_sub_R' : ∀ c ∈ cs, ∀ r ∈ R, c ≠ r → ¬ L.Subsumes c r :=
      fun c hc => hno_sub_R c (List.mem_cons_of_mem a hc)
    have hunion_eq : R ∪ {c : L.Form | c ∈ a :: cs} = insert a (R ∪ {c : L.Form | c ∈ cs}) := by
      ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff]
      tauto
    unfold weakenSetInsertLoop
    dsimp only
    by_cases hsub : L.subsumingFilter R a = ∅
    · simp only [hsub, ↓reduceIte]
      have hR'_can : insert a R ⊆ L.canonSet bo := Set.insert_subset ha_can hR_can
      have hR'_anti : IsAntichain L.Subsumes (insert a R) := by
        refine hR_anti.insert (fun r hr _ hra => ?_)
          (fun r hr hne har => hno_sub_R a List.mem_cons_self r hr hne har)
        have : r ∈ L.subsumingFilter R a := ⟨hr, hra⟩
        rw [hsub] at this
        exact this
      have hno_sub_R'' : ∀ c ∈ cs, ∀ r ∈ insert a R, c ≠ r → ¬ L.Subsumes c r := by
        intro c hc r hr hne hcr
        rcases Set.mem_insert_iff.mp hr with hreq | hrR
        · rw [hreq] at hne hcr
          have hle_ca : L.TotalLE bo c a :=
            L.totalLE_of_subsumes_on_canon bo (hcs_can' c hc) ha_can hcr
          exact hne ((L.totalLinearOrder bo).le_antisymm c a hle_ca (ha_le_cs c hc))
        · exact hno_sub_R' c hc r hrR hne hcr
      rw [ih (insert a R) hR'_can hR'_anti hcs_can' hcs_sort' hno_sub_R'', hunion_eq,
        Set.insert_union]
    · simp only [hsub, ↓reduceIte]
      rw [ih R hR_can hR_anti hcs_can' hcs_sort' hno_sub_R']
      obtain ⟨r, hr⟩ := Set.nonempty_iff_ne_empty.mpr hsub
      have hTS : R ∪ {c : L.Form | c ∈ cs} ⊆ R ∪ {c : L.Form | c ∈ a :: cs} := by
        rw [hunion_eq]
        exact Set.subset_insert a _
      have hS_can : R ∪ {c : L.Form | c ∈ a :: cs} ⊆ L.canonSet bo := by
        rintro x (hxR | hxcs)
        · exact hR_can hxR
        · exact hcs_can x hxcs
      have hcov : ∀ ψ ∈ R ∪ {c : L.Form | c ∈ a :: cs},
          ∃ θ ∈ R ∪ {c : L.Form | c ∈ cs}, L.Subsumes θ ψ := by
        intro ψ hψ
        rw [hunion_eq] at hψ
        rcases Set.mem_insert_iff.mp hψ with rfl | hψT
        · exact ⟨r, Or.inl hr.1, hr.2⟩
        · exact ⟨ψ, hψT, L.subsumes_refl ψ⟩
      exact L.minSubsumes_eq_of_subset_of_forall_subsumes bo hTS hS_can hcov

/-- Correctness of the incremental `≤_L`-sorted weakening algorithm (`alg:weaken-set`,
`main.tex:876-898`): removing `R|_{⊭ s}` from a canonical antichain `R` and inserting the
`≤_L`-sorted weakenings of `R|_{⊭ s}` whenever `R'|_{⊑ φ} = ∅` computes `W_L(R, s)`. -/
theorem weakenSetAlg_eq_weakenSet {bv : Finset V} (L : BoundedLang Sig V bv) (bo : L.BaseOrder)
    {R : Set L.Form} (hR_can : R ⊆ L.canonSet bo) (hR_anti : IsAntichain L.Subsumes R)
    (st : FOState.{u, v, w, s} Sig V) (cands : List L.Form)
    (hcands_mem : ∀ c, c ∈ cands ↔ c ∈ ⋃ ψ ∈ L.unsatFilter R st, L.weaken bo ψ st)
    (hcands_sort : cands.Pairwise (L.totalLinearOrder bo).le) :
    L.weakenSetInsertLoop (R \ L.unsatFilter R st) cands = L.weakenSet bo R st := by
  let Rsat := R \ L.unsatFilter R st
  have hRsat_can : Rsat ⊆ L.canonSet bo := Set.sdiff_subset.trans hR_can
  have hRsat_anti : IsAntichain L.Subsumes Rsat := hR_anti.subset Set.sdiff_subset
  have hcands_can : ∀ c ∈ cands, L.IsCanon bo c := by
    intro c hc
    have h := (hcands_mem c).mp hc
    simp only [Set.mem_iUnion, exists_prop] at h
    obtain ⟨_, _, hcw⟩ := h
    exact L.isCanon_of_mem_weaken bo hcw
  have hno_sub : ∀ c ∈ cands, ∀ r ∈ Rsat, c ≠ r → ¬ L.Subsumes c r := by
    intro c hc r hr _
    have h := (hcands_mem c).mp hc
    simp only [Set.mem_iUnion, exists_prop] at h
    obtain ⟨ψ, hψ, hcw⟩ := h
    exact L.not_subsumed_by_weakened_unsat bo hR_anti hr hψ hcw
  rw [L.weakenSetInsertLoop_eq_minSubsumes bo cands Rsat hRsat_can hRsat_anti hcands_can
    hcands_sort hno_sub]
  unfold weakenSet
  congr 1
  ext θ
  constructor
  · rintro (hθsat | hθc)
    · have hreal : L.Realize st θ := by
        by_contra hnot
        exact hθsat.2 ⟨hθsat.1, hnot⟩
      refine Set.mem_biUnion hθsat.1 ?_
      rw [L.weaken_of_realize bo (hR_can hθsat.1) hreal]
      rfl
    · have h := (hcands_mem θ).mp hθc
      simp only [Set.mem_iUnion, exists_prop] at h ⊢
      obtain ⟨ψ, hψ, hθw⟩ := h
      exact ⟨ψ, hψ.1, hθw⟩
  · intro hθ
    simp only [Set.mem_iUnion, exists_prop] at hθ
    obtain ⟨ψ, hψR, hθw⟩ := hθ
    by_cases hsat : L.Realize st ψ
    · rw [L.weaken_of_realize bo (hR_can hψR) hsat] at hθw
      have hθeq : θ = ψ := hθw
      subst hθeq
      exact Or.inl ⟨hψR, fun h => h.2 hsat⟩
    · right
      exact (hcands_mem θ).mpr (Set.mem_biUnion ⟨hψR, hsat⟩ hθw)

end BoundedLang

/-! ### Case-1 Counterexample for `∧_ω[L]` in Theorem 4 (`main.tex:761-762, 803`) -/

/-- A first-order signature with a single unary predicate symbol `p` (used in Examples 1–2 and the
`∧_ω[L]` empty-weakening counterexample). -/
@[expose] def unaryPredSig : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 1 => Unit
    | _ => Empty

/-- The unique unary relation symbol `p` of `unaryPredSig`. -/
@[expose] def unaryPredRel : unaryPredSig.Relations 1 := Unit.unit

/-- The atomic formula `p(v)` in `unaryPredSig`. -/
@[expose] def unaryPredAtom {V : Type*} (v : V) : unaryPredSig.Formula V :=
  FirstOrder.Language.Relations.formula₁ unaryPredRel (FirstOrder.Language.Term.var v)

lemma realize_unaryPredAtom {V : Type*} {M : Type*} [unaryPredSig.Structure M]
    (v : V → M) (x : V) :
    (unaryPredAtom x).Realize v ↔
      FirstOrder.Language.Structure.RelMap (L := unaryPredSig) unaryPredRel ![v x] := by
  exact FirstOrder.Language.Formula.realize_rel₁ (R := unaryPredRel) (t := .var x)

/-- Case-1 counterexample (`main.tex:761-762, 803`): for the finite `𝔖_V`-closed base language
`A = {p(x), ¬p(x)}`, `L = ∧_ω[L_A]`, the canonical formula `φ = ⋀ ⟨p(x)⟩ ∈ L`, and a finite
nonempty state `st` falsifying `p(x)`, we have `st ⊭ φ` yet `W_L(φ, st) = ∅` (rather than a
singleton set `{⋀ ε}`, since empty conjunctions are excluded from `∧_ω[L]`). -/
theorem weaken_andOmega_empty_counterexample :
    ∃ (A : Set (unaryPredSig.Formula (Fin 1)))
      (hfin : A.Finite)
      (hclosed : ∀ φ ∈ A, ∀ π : Equiv.Perm (Fin 1), permFormula π φ ∈ A)
      (bo : (BoundedLang.andOmega (BoundedLang.base A hfin hclosed)).BaseOrder)
      (φ : (BoundedLang.andOmega (BoundedLang.base A hfin hclosed)).Form)
      (st : FOState.{0, 0, 0, 0} unaryPredSig (Fin 1)),
      (BoundedLang.andOmega (BoundedLang.base A hfin hclosed)).IsCanon bo φ ∧
      ¬ (BoundedLang.andOmega (BoundedLang.base A hfin hclosed)).Realize st φ ∧
      (BoundedLang.andOmega (BoundedLang.base A hfin hclosed)).weaken bo φ st = ∅ := by
  classical
  let px : unaryPredSig.Formula (Fin 1) := unaryPredAtom (0 : Fin 1)
  let A : Set (unaryPredSig.Formula (Fin 1)) := {px, px.not}
  have hfin : A.Finite := Set.toFinite A
  have hclosed : ∀ φ ∈ A, ∀ π : Equiv.Perm (Fin 1), permFormula π φ ∈ A := by
    intro φ hφ π
    have hπ1 : π = 1 := Subsingleton.elim π 1
    rw [hπ1, permFormula_one]
    exact hφ
  let Lbase : BoundedLang unaryPredSig (Fin 1) ∅ := BoundedLang.base A hfin hclosed
  let L : BoundedLang unaryPredSig (Fin 1) ∅ := Lbase.andOmega
  let rank : BaseForm unaryPredSig (Fin 1) A → Fin 3 := fun f =>
    if f.val = ⊥ then 0 else if f.val = px then 1 else 2
  have hpx_ne_bot : px ≠ ⊥ := by
    intro h
    let _ : unaryPredSig.Structure (Fin 1) :=
      { funMap := fun f => Empty.elim f
        RelMap := fun {n} R _ =>
          match n, R with | 1, _ => True | 0, r => Empty.elim r | _ + 2, r => Empty.elim r }
    have hsat : px.Realize (fun _ : Fin 1 => (0 : Fin 1)) :=
      (realize_unaryPredAtom _ _).mpr trivial
    rw [h] at hsat
    exact hsat
  have hnot_ne_bot : px.not ≠ ⊥ := by
    intro h
    let _ : unaryPredSig.Structure (Fin 1) :=
      { funMap := fun f => Empty.elim f
        RelMap := fun {n} R _ =>
          match n, R with | 1, _ => False | 0, r => Empty.elim r | _ + 2, r => Empty.elim r }
    have hsat : px.not.Realize (fun _ : Fin 1 => (0 : Fin 1)) := by
      rw [FirstOrder.Language.Formula.realize_not, realize_unaryPredAtom]
      exact id
    rw [h] at hsat
    exact hsat
  have hpx_ne_not : px ≠ px.not := by
    intro h
    let _ : unaryPredSig.Structure (Fin 1) :=
      { funMap := fun f => Empty.elim f
        RelMap := fun {n} R _ =>
          match n, R with | 1, _ => True | 0, r => Empty.elim r | _ + 2, r => Empty.elim r }
    have h1 : px.Realize (fun _ : Fin 1 => (0 : Fin 1)) :=
      (realize_unaryPredAtom _ _).mpr trivial
    have h2 : px.not.Realize (fun _ : Fin 1 => (0 : Fin 1)) := h ▸ h1
    exact h2 h1
  have hcases : ∀ x : BaseForm unaryPredSig (Fin 1) A,
      x.val = ⊥ ∨ x.val = px ∨ x.val = px.not := by
    intro x
    rcases x.mem with h | h
    · exact Or.inl h
    · rcases Set.mem_insert_iff.mp h with h1 | h2
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Set.mem_singleton_iff.mp h2))
  have hrank_inj : Function.Injective rank := by
    intro a b hab
    apply BaseForm.ext
    rcases hcases a with ha | ha | ha <;> rcases hcases b with hb | hb | hb <;>
      simp [rank, ha, hb, hpx_ne_bot, hnot_ne_bot, hpx_ne_not.symm] at hab ⊢
  let bo : L.BaseOrder :=
    { lin := liftLinearOrder inferInstance rank hrank_inj
      bot_le := fun f => liftLinearOrder_le_of_le inferInstance rank hrank_inj (by simp [rank]) }
  let bpx : BaseForm unaryPredSig (Fin 1) A := ⟨px, Or.inr (Or.inl rfl)⟩
  let φ : L.Form := ⟨[bpx], List.cons_ne_nil _ _⟩
  let st : FOState.{0, 0, 0, 0} unaryPredSig (Fin 1) :=
    { Univ := Fin 2
      fintypeUniv := inferInstance
      nonemptyUniv := ⟨0⟩
      instStruct :=
        { funMap := fun f => Empty.elim f
          RelMap := fun {n} R _ =>
            match n, R with | 1, _ => False | 0, r => Empty.elim r | _ + 2, r => Empty.elim r }
      asgn := fun _ => 0 }
  refine ⟨A, hfin, hclosed, bo, φ, st, ?_, ?_, ?_⟩
  · rw [Lbase.isCanon_andOmega_iff bo φ]
    refine ⟨fun _ _ => BoundedLang.canon_base bo _, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb hne
    have ha' : a = bpx := by simpa [φ] using ha
    have hb' : b = bpx := by simpa [φ] using hb
    exact absurd (ha'.trans hb'.symm) hne
  · intro hsat
    have h := hsat bpx List.mem_cons_self
    let _ := st.instStruct
    change px.Realize st.asgn at h
    exact (realize_unaryPredAtom st.asgn 0).mp h
  · refine (Lbase.weaken_andOmega bo φ st).1 ?_
    ext ψ
    rw [Lbase.mem_minSubsumes]
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hU, _⟩
    simp only [Set.mem_iUnion, exists_prop] at hU
    obtain ⟨c, hc, hcw⟩ := hU
    have hceq : c = bpx := List.mem_singleton.mp hc
    subst hceq
    have hunsat_bpx : ¬ Lbase.Realize st bpx := by
      intro h
      let _ := st.instStruct
      change px.Realize st.asgn at h
      exact (realize_unaryPredAtom st.asgn 0).mp h
    rw [(BoundedLang.weaken_base bo hunsat_bpx).2 hpx_ne_bot] at hcw
    exact hcw

end Papers.arxiv_2405_10308
