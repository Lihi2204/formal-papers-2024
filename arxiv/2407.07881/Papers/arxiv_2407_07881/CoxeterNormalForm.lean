module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Nicolaides, Peter Rowley, "The
   deletion order and Coxeter groups", arXiv:2407.07881, https://arxiv.org/abs/2407.07881, DOI:
   https://doi.org/10.1016/j.jalgebra.2025.03.041. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Coxeter.NormalForm
public import Papers.arxiv_2407_07881.WordLemmas
public import TauCeti.GroupTheory.Coxeter.Bruhat
public import TauCeti.GroupTheory.Coxeter.Parabolic
public import TauCeti.GroupTheory.Perm.Coxeter

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import TauCeti.GroupTheory.Coxeter.Restriction

/-!
# Deletion Normal Form and Deletion Order on Coxeter Groups

Formalization of Section 4 ("Deletion order and Coxeter groups") of Nicolaides and Rowley,
*The deletion order and Coxeter groups* (`arXiv:2407.07881`).

## Main declarations

* `Papers.arxiv_2407_07881.deletionNormalForm`:
  the `<_Δ`-minimal reduced word `NF_Δ(w)` for `w : W` (`Definition 4.1`).
* `Papers.arxiv_2407_07881.coxDeletionLT`, `Papers.arxiv_2407_07881.coxDeletionLE`:
  the deletion order `<_Δ^W` and its reflexive closure `≤_Δ^W` on `W` (`Definition 4.2`).
* `Papers.arxiv_2407_07881.deletionNormalForm_eq_invShortLexNormalForm`:
  equality `NF_Δ(w) = NF_{RLex}(w)` (`Theorem 1.1` / `Theorem 4.3`).
* `Papers.arxiv_2407_07881.coxDeltaPart`, `Papers.arxiv_2407_07881.coxTauStep`,
  `Papers.arxiv_2407_07881.prod_map_coxDeltaPart`,
  `Papers.arxiv_2407_07881.existsUnique_coxDeltaDecomp`:
  parabolic minimal-coset-representative factorization `w = w_n ⋯ w_1`.
* `Papers.arxiv_2407_07881.coxDeletionLT_iff_deltaPart_tauStep`,
  `Papers.arxiv_2407_07881.coxDeletionLT_iff_lex_deltaPart`,
  `Papers.arxiv_2407_07881.corollary_headsAndTails_literal_disproof`:
  exact top-factor dichotomy, full iterated factor-lexicographic characterization, and disproof of
  the literal `∀ j = 1, ..., n` wording in Corollary 4.4 on `S₃` and `S₄`.
* `Papers.arxiv_2407_07881.coxDeletionLT_of_bruhatLT_ne`,
  `Papers.arxiv_2407_07881.coxDeletionLE_of_bruhatLE`:
  `< _Δ^W` refines the Bruhat order (`Corollary 4.5`).

## Formalization Notes

Corollary 4.4 (`corollary Heads and Tails Cox general`, `main.tex:467-475`) literally states
that for all `j = 1, ..., n`, `u <_Δ^W v` iff `u_n <_Δ^W v_n` or `u_n = v_n` and
`u_{j-1} ⋯ u_1 <_Δ v_{j-1} ⋯ v_1`, which omits intermediate factors for `j < n` (and omits the
`^W` superscript). We disprove the literal claim on `S₃` and `S₄` and prove both the sharp `j = n`
dichotomy and the full iterated factor-lexicographic characterization.
-/

public section

namespace Papers.arxiv_2407_07881

open CoxeterSystem

/-! ### Auxiliary helpers on reduced words and finite word minimization -/

private lemma finset_exists_min_deletionLE {α : Type*} [LinearOrder α] [Fintype α] :
    ∀ s : Finset (List α), s.Nonempty → ∃ ω ∈ s, ∀ τ ∈ s, deletionLE ω τ := by
  intro s hs
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s ha ih =>
    by_cases hne : s.Nonempty
    · obtain ⟨b, hbs, hmin⟩ := ih hne
      rcases deletionLE_total a b with hab | hba
      · refine ⟨a, Finset.mem_insert_self a s, fun τ hτ ↦ ?_⟩
        rcases Finset.mem_insert.mp hτ with rfl | hτs
        · exact deletionLE_refl τ
        · exact deletionLE_trans hab (hmin τ hτs)
      · refine ⟨b, Finset.mem_insert_of_mem hbs, fun τ hτ ↦ ?_⟩
        rcases Finset.mem_insert.mp hτ with rfl | hτs
        · exact hba
        · exact hmin τ hτs
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
      exact ⟨a, Finset.mem_insert_self a ∅, fun τ hτ ↦ by
        simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hτ
        subst hτ; exact deletionLE_refl _⟩

private lemma isReduced_middle_of_append {B W : Type*} [Group W] {M : CoxeterMatrix B}
    {cs : CoxeterSystem M W} {l₁ l₂ l₃ : List B}
    (hred : cs.IsReduced (l₁ ++ l₂ ++ l₃)) : cs.IsReduced l₂ := by
  have h1 : cs.length (cs.wordProd (l₁ ++ l₂ ++ l₃)) =
      l₁.length + l₂.length + l₃.length := by
    simpa [List.length_append, add_assoc] using hred.eq
  rw [cs.wordProd_append, cs.wordProd_append] at h1
  have hle := cs.length_mul_le (cs.wordProd l₁ * cs.wordProd l₂) (cs.wordProd l₃)
  have hle12 := cs.length_mul_le (cs.wordProd l₁) (cs.wordProd l₂)
  have hl1 := cs.length_wordProd_le l₁
  have hl2 := cs.length_wordProd_le l₂
  have hl3 := cs.length_wordProd_le l₃
  rw [CoxeterSystem.IsReduced]
  omega

private lemma isReduced_append_left {B W : Type*} [Group W] {M : CoxeterMatrix B}
    {cs : CoxeterSystem M W} {l₁ l₂ : List B} (hred : cs.IsReduced (l₁ ++ l₂)) :
    cs.IsReduced l₁ := by
  simpa using isReduced_middle_of_append (l₁ := []) (l₂ := l₁) (l₃ := l₂) (by simpa using hred)

private lemma deletionLE_append_left_iff {α : Type*} [LinearOrder α] [Fintype α]
    (w u v : List α) : deletionLE (w ++ u) (w ++ v) ↔ deletionLE u v := by
  simp [deletionLE_iff_lt_or_eq]

private lemma deletionLE_append_right_iff {α : Type*} [LinearOrder α] [Fintype α]
    (u v w : List α) : deletionLE (u ++ w) (v ++ w) ↔ deletionLE u v := by
  simp [deletionLE_iff_lt_or_eq]

private lemma overlineDelta_eq_append_singleton_of_mem {α : Type*} [DecidableEq α] {a : α} :
    ∀ {w : List α}, a ∈ w → ∃ u : List α, overlineDelta a w = u ++ [a]
  | [], h => by simp at h
  | x :: xs, h => by
    by_cases hxs : a ∈ xs
    · obtain ⟨u, hu⟩ := overlineDelta_eq_append_singleton_of_mem hxs
      exact ⟨x :: u, by simp [hxs, hu]⟩
    · obtain rfl : a = x := (List.mem_cons.mp h).resolve_right hxs
      exact ⟨[], by simp [hxs]⟩

private lemma wordProd_flatten {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) :
    ∀ l : List (List B), (l.map cs.wordProd).prod = cs.wordProd l.flatten
  | [] => by simp
  | x :: xs => by simp [cs.wordProd_append, wordProd_flatten cs xs]

/-! ### Definition 4.1: The deletion normal form `NF_Δ(w)` -/

section NormalFormDef

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  [Fintype B] [LinearOrder B]

/-- Existence and uniqueness of the `<_Δ`-minimal reduced word for any `w : W`,
using only finiteness of `R(w)` and totality of `<_Δ`. -/
theorem existsUnique_deletionMinimal (w : W) :
    ∃! ω : List B, cs.IsReduced ω ∧ cs.wordProd ω = w ∧
      ∀ τ : List B, cs.IsReduced τ → cs.wordProd τ = w → deletionLE ω τ := by
  classical
  let allLen : Finset (List B) :=
    (Finset.univ : Finset (Fin (cs.length w) → B)).image List.ofFn
  let redSet : Finset (List B) :=
    allLen.filter (fun τ ↦ cs.IsReduced τ ∧ cs.wordProd τ = w)
  have hmem_redSet : ∀ τ : List B, cs.IsReduced τ → cs.wordProd τ = w → τ ∈ redSet := by
    intro τ hτ hprod
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨fun i ↦ τ[i.val]'(by
      have := hτ.eq; rw [hprod] at this; exact this ▸ i.isLt), Finset.mem_univ _, ?_⟩, hτ, hprod⟩
    refine List.ext_getElem (by
      have := hτ.eq; rw [hprod] at this; simp [this]) fun i h1 h2 ↦ ?_
    simp
  obtain ⟨ω₀, hω₀_red, hω₀_prod⟩ := cs.exists_isReduced w
  obtain ⟨ω, hω_mem, hω_min⟩ :=
    finset_exists_min_deletionLE redSet ⟨ω₀, hmem_redSet ω₀ hω₀_red hω₀_prod.symm⟩
  obtain ⟨_, hω_red, hω_prod⟩ := Finset.mem_filter.mp hω_mem
  refine ⟨ω, ⟨hω_red, hω_prod, fun τ hτ hprod ↦ hω_min τ (hmem_redSet τ hτ hprod)⟩, ?_⟩
  rintro τ ⟨hτ_red, hτ_prod, hτ_min⟩
  exact deletionLE_antisymm (hτ_min ω hω_red hω_prod)
    (hω_min τ (hmem_redSet τ hτ_red hτ_prod))

/-- The `<_Δ`-normal form `NF_Δ(w)` of an element `w : W` (`Definition 4.1`): the unique reduced
word for `w` that is minimal in `<_Δ`. -/
noncomputable def deletionNormalForm (w : W) : List B :=
  (existsUnique_deletionMinimal cs w).choose

theorem deletionNormalForm_def (w : W) :
    deletionNormalForm cs w = (existsUnique_deletionMinimal cs w).choose := by
  rw [deletionNormalForm]

/-- `deletionNormalForm cs w` is a reduced word. -/
theorem isReduced_deletionNormalForm (w : W) : cs.IsReduced (deletionNormalForm cs w) := by
  rw [deletionNormalForm_def]
  exact (existsUnique_deletionMinimal cs w).choose_spec.1.1

/-- Evaluating `deletionNormalForm cs w` yields `w`. -/
@[simp]
theorem wordProd_deletionNormalForm (w : W) : cs.wordProd (deletionNormalForm cs w) = w := by
  rw [deletionNormalForm_def]
  exact (existsUnique_deletionMinimal cs w).choose_spec.1.2.1

/-- The length of `deletionNormalForm cs w` equals `cs.length w`. -/
@[simp]
theorem length_deletionNormalForm (w : W) : (deletionNormalForm cs w).length = cs.length w := by
  rw [← (isReduced_deletionNormalForm cs w).eq, wordProd_deletionNormalForm]

/-- `deletionNormalForm cs w` is `≤_Δ`-minimal among all reduced words spelling `w`. -/
theorem deletionLE_deletionNormalForm_of_isReduced {w : W} {τ : List B}
    (hτ : cs.IsReduced τ) (hprod : cs.wordProd τ = w) :
    deletionLE (deletionNormalForm cs w) τ := by
  rw [deletionNormalForm_def]
  exact (existsUnique_deletionMinimal cs w).choose_spec.1.2.2 τ hτ hprod

/-- Characterization of `deletionNormalForm cs w` as the unique `<_Δ`-minimal reduced word for `w`.
-/
theorem eq_deletionNormalForm_iff {w : W} {ω : List B} :
    ω = deletionNormalForm cs w ↔
      cs.IsReduced ω ∧ cs.wordProd ω = w ∧
        ∀ τ : List B, cs.IsReduced τ → cs.wordProd τ = w → deletionLE ω τ := by
  refine ⟨fun h ↦ h ▸ ⟨isReduced_deletionNormalForm cs w, wordProd_deletionNormalForm cs w,
      fun _ hτ hprod ↦ deletionLE_deletionNormalForm_of_isReduced cs hτ hprod⟩, fun h ↦ ?_⟩
  rw [deletionNormalForm_def]
  exact (existsUnique_deletionMinimal cs w).choose_spec.2 ω h

theorem deletionNormalForm_injective : Function.Injective (deletionNormalForm cs) := by
  intro u v huv
  have h := congrArg cs.wordProd huv
  simpa using h

@[simp]
theorem deletionNormalForm_eq_iff {u v : W} :
    deletionNormalForm cs u = deletionNormalForm cs v ↔ u = v :=
  (deletionNormalForm_injective cs).eq_iff

@[simp]
theorem deletionNormalForm_one : deletionNormalForm cs 1 = [] := by
  symm
  rw [eq_deletionNormalForm_iff]
  have hnil : cs.IsReduced ([] : List B) := by rw [CoxeterSystem.IsReduced]; simp
  refine ⟨hnil, cs.wordProd_nil, fun τ hτ hprod ↦ ?_⟩
  have hlen : τ.length = 0 := by rw [← hτ.eq, hprod, cs.length_one]
  rw [List.length_eq_zero_iff.mp hlen]
  exact deletionLE_refl []

@[simp]
theorem deletionNormalForm_eq_nil_iff {w : W} : deletionNormalForm cs w = [] ↔ w = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ deletionNormalForm_one cs⟩
  have hprod := wordProd_deletionNormalForm cs w
  rwa [h, cs.wordProd_nil, eq_comm] at hprod

@[simp]
theorem deletionNormalForm_simple (i : B) : deletionNormalForm cs (cs.simple i) = [i] := by
  symm
  rw [eq_deletionNormalForm_iff]
  have hsing : cs.IsReduced [i] := by rw [CoxeterSystem.IsReduced]; simp
  refine ⟨hsing, cs.wordProd_singleton i, fun τ hτ hprod ↦ ?_⟩
  have hlen : τ.length = 1 := by rw [← hτ.eq, hprod, cs.length_simple]
  obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp hlen
  rw [cs.wordProd_singleton] at hprod
  rw [cs.simple_injective hprod]
  exact deletionLE_refl [i]

/-- Any contiguous subword of `deletionNormalForm cs w` is itself the deletion normal form of its
product. -/
theorem deletionNormalForm_wordProd_of_split {w : W} {l₁ l₂ l₃ : List B}
    (hw : deletionNormalForm cs w = l₁ ++ l₂ ++ l₃) :
    deletionNormalForm cs (cs.wordProd l₂) = l₂ := by
  symm
  rw [eq_deletionNormalForm_iff]
  have hred : cs.IsReduced (l₁ ++ l₂ ++ l₃) := hw ▸ isReduced_deletionNormalForm cs w
  have hl₂ : cs.IsReduced l₂ := isReduced_middle_of_append hred
  refine ⟨hl₂, rfl, fun τ hτ hprod ↦ ?_⟩
  have hprod_all : cs.wordProd (l₁ ++ τ ++ l₃) = w := by
    calc
      cs.wordProd (l₁ ++ τ ++ l₃) = cs.wordProd l₁ * cs.wordProd τ * cs.wordProd l₃ := by
        rw [cs.wordProd_append, cs.wordProd_append]
      _ = cs.wordProd l₁ * cs.wordProd l₂ * cs.wordProd l₃ := by rw [hprod]
      _ = cs.wordProd (l₁ ++ l₂ ++ l₃) := by rw [← cs.wordProd_append, ← cs.wordProd_append]
      _ = w := by rw [← hw, wordProd_deletionNormalForm]
  have hlen_τ : τ.length = l₂.length := by rw [← hτ.eq, hprod, hl₂.eq]
  have hred_all : cs.IsReduced (l₁ ++ τ ++ l₃) := by
    have hlen : cs.length (cs.wordProd (l₁ ++ τ ++ l₃)) = (l₁ ++ τ ++ l₃).length := by
      rw [hprod_all, ← length_deletionNormalForm cs w, hw]
      simp [List.length_append, hlen_τ]
    exact hlen
  have hmin := deletionLE_deletionNormalForm_of_isReduced cs hred_all hprod_all
  rw [hw] at hmin
  exact (deletionLE_append_left_iff l₁ l₂ τ).mp ((deletionLE_append_right_iff _ _ l₃).mp hmin)

end NormalFormDef

/-! ### Definition 4.2: The deletion order `<_Δ^W` on `W` -/

section DeletionOrderW

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  [Fintype B] [LinearOrder B]

/-- The deletion order `<_Δ^W` on `W` (`Definition 4.2`): `w₁ < w₂` iff `NF_Δ(w₁) <_Δ NF_Δ(w₂)`.
-/
def coxDeletionLT (w₁ w₂ : W) : Prop :=
  deletionLT (deletionNormalForm cs w₁) (deletionNormalForm cs w₂)

/-- The reflexive closure `≤_Δ^W` of `coxDeletionLT` on `W`. -/
def coxDeletionLE (w₁ w₂ : W) : Prop :=
  deletionLE (deletionNormalForm cs w₁) (deletionNormalForm cs w₂)

theorem coxDeletionLT_def (w₁ w₂ : W) :
    coxDeletionLT cs w₁ w₂ = deletionLT (deletionNormalForm cs w₁) (deletionNormalForm cs w₂) := by
  rw [coxDeletionLT]

theorem coxDeletionLT_iff (w₁ w₂ : W) :
    coxDeletionLT cs w₁ w₂ ↔ deletionLT (deletionNormalForm cs w₁) (deletionNormalForm cs w₂) := by
  rw [coxDeletionLT_def]

theorem coxDeletionLE_def (w₁ w₂ : W) :
    coxDeletionLE cs w₁ w₂ = deletionLE (deletionNormalForm cs w₁) (deletionNormalForm cs w₂) := by
  rw [coxDeletionLE]

theorem coxDeletionLE_iff (w₁ w₂ : W) :
    coxDeletionLE cs w₁ w₂ ↔ deletionLE (deletionNormalForm cs w₁) (deletionNormalForm cs w₂) := by
  rw [coxDeletionLE_def]

theorem coxDeletionLE_iff_lt_or_eq (w₁ w₂ : W) :
    coxDeletionLE cs w₁ w₂ ↔ coxDeletionLT cs w₁ w₂ ∨ w₁ = w₂ := by
  rw [coxDeletionLE_def, deletionLE_iff_lt_or_eq, coxDeletionLT_def, deletionNormalForm_eq_iff]

theorem coxDeletionLT_irrefl (w : W) : ¬ coxDeletionLT cs w w :=
  deletionLT_irrefl _

theorem coxDeletionLT_trans {u v w : W} :
    coxDeletionLT cs u v → coxDeletionLT cs v w → coxDeletionLT cs u w :=
  deletionLT_trans

theorem coxDeletionLT_asymm {u v : W} : coxDeletionLT cs u v → ¬ coxDeletionLT cs v u :=
  deletionLT_asymm

theorem coxDeletionLT_trichotomous (u v : W) :
    coxDeletionLT cs u v ∨ u = v ∨ coxDeletionLT cs v u := by
  rcases deletionLT_trichotomous (deletionNormalForm cs u) (deletionNormalForm cs v) with
    h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (deletionNormalForm_injective cs h))
  · exact Or.inr (Or.inr h)

theorem ne_of_coxDeletionLT {u v : W} (h : coxDeletionLT cs u v) : u ≠ v := by
  rintro rfl; exact coxDeletionLT_irrefl cs u h

instance isStrictTotalOrder_coxDeletionLT : IsStrictTotalOrder W (coxDeletionLT cs) where
  irrefl := coxDeletionLT_irrefl cs
  trans _ _ _ := coxDeletionLT_trans cs
  trichotomous a b h1 h2 :=
    (coxDeletionLT_trichotomous cs a b).resolve_left h1 |>.resolve_right h2

@[simp]
theorem coxDeletionLE_refl (w : W) : coxDeletionLE cs w w :=
  deletionLE_refl _

theorem coxDeletionLE_of_lt {u v : W} (h : coxDeletionLT cs u v) : coxDeletionLE cs u v :=
  deletionLE_of_lt h

theorem coxDeletionLE_trans {u v w : W} :
    coxDeletionLE cs u v → coxDeletionLE cs v w → coxDeletionLE cs u w :=
  deletionLE_trans

theorem coxDeletionLE_antisymm {u v : W} (h1 : coxDeletionLE cs u v) (h2 : coxDeletionLE cs v u) :
    u = v :=
  deletionNormalForm_injective cs (deletionLE_antisymm h1 h2)

theorem coxDeletionLE_total (u v : W) : coxDeletionLE cs u v ∨ coxDeletionLE cs v u :=
  deletionLE_total _ _

theorem not_coxDeletionLT_of_le {u v : W} (h : coxDeletionLE cs u v) : ¬ coxDeletionLT cs v u :=
  not_deletionLT_of_le h

theorem coxDeletionLT_of_not_le {u v : W} (h : ¬ coxDeletionLE cs u v) : coxDeletionLT cs v u :=
  deletionLT_of_not_le h

theorem coxDeletionLE_iff_not_lt (u v : W) : coxDeletionLE cs u v ↔ ¬ coxDeletionLT cs v u :=
  deletionLE_iff_not_lt _ _

@[simp]
theorem coxDeletionLT_one_iff (w : W) : coxDeletionLT cs 1 w ↔ w ≠ 1 := by
  rw [coxDeletionLT_iff, deletionNormalForm_one, deletionLT_nil_iff,
    ne_eq, deletionNormalForm_eq_nil_iff]

@[simp]
theorem not_coxDeletionLT_one_right (w : W) : ¬ coxDeletionLT cs w 1 := by
  rw [coxDeletionLT_iff, deletionNormalForm_one]
  exact not_deletionLT_nil_right _

@[simp]
theorem coxDeletionLT_simple_iff (i j : B) :
    coxDeletionLT cs (cs.simple i) (cs.simple j) ↔ i < j := by
  rw [coxDeletionLT_iff, deletionNormalForm_simple, deletionNormalForm_simple,
    deletionLT_singleton_iff]

end DeletionOrderW

/-! ### Functoriality under Coxeter-system isomorphisms -/

section Morphisms

/-- Isomorphic Coxeter systems with the same matrix have identical deletion normal forms. -/
theorem deletionNormalForm_map {B W W' : Type*} [Group W] [Group W'] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (cs' : CoxeterSystem M W') [Fintype B] [LinearOrder B]
    (e : W ≃* W') (he : ∀ i : B, e (cs.simple i) = cs'.simple i) (w : W) :
    deletionNormalForm cs' (e w) = deletionNormalForm cs w := by
  have hprod : ∀ ω : List B, cs'.wordProd ω = e (cs.wordProd ω) := fun ω ↦ by
    induction ω with
    | nil => simp
    | cons a ω ih => simp [cs.wordProd_cons, cs'.wordProd_cons, he a, ih]
  have hlen : ∀ u : W, cs'.length (e u) = cs.length u := by
    intro u
    refine le_antisymm ?_ ?_
    · obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced u
      calc cs'.length (e (cs.wordProd ω)) = cs'.length (cs'.wordProd ω) := by rw [hprod]
        _ ≤ ω.length := cs'.length_wordProd_le ω
        _ = cs.length (cs.wordProd ω) := hω.eq.symm
    · obtain ⟨ω, hω, hω_eq⟩ := cs'.exists_isReduced (e u)
      have hωu : cs.wordProd ω = u := e.injective (by rw [← hprod, hω_eq])
      calc cs.length u = cs.length (cs.wordProd ω) := by rw [hωu]
        _ ≤ ω.length := cs.length_wordProd_le ω
        _ = cs'.length (e u) := by rw [hω_eq, hω.eq]
  have hred_iff : ∀ ω : List B, cs'.IsReduced ω ↔ cs.IsReduced ω := fun ω ↦ by
    rw [CoxeterSystem.IsReduced, CoxeterSystem.IsReduced, hprod, hlen]
  symm
  rw [eq_deletionNormalForm_iff]
  refine ⟨(hred_iff _).mpr (isReduced_deletionNormalForm cs w),
    by rw [hprod, wordProd_deletionNormalForm], fun τ hτ hτprod ↦ ?_⟩
  exact deletionLE_deletionNormalForm_of_isReduced cs ((hred_iff τ).mp hτ)
    (e.injective (by rw [← hprod, hτprod]))

/-- Isomorphic Coxeter systems have order-isomorphic deletion orders. -/
theorem coxDeletionLT_map_iff {B W W' : Type*} [Group W] [Group W'] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (cs' : CoxeterSystem M W') [Fintype B] [LinearOrder B]
    (e : W ≃* W') (he : ∀ i : B, e (cs.simple i) = cs'.simple i) (u v : W) :
    coxDeletionLT cs' (e u) (e v) ↔ coxDeletionLT cs u v := by
  simp only [coxDeletionLT_iff, deletionNormalForm_map cs cs' e he]

end Morphisms

/-! ### Theorem 1.1 / Theorem 4.3: `NF_Δ(w) = NF_{RLex}(w)` -/

section TheoremDeltaRLex

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  [Fintype B] [LinearOrder B]

private lemma deletionLT_of_bruhat_wordProd {x w : W} {ω : List B}
    (hxw : cs.BruhatLE x w) (hne : x ≠ w) (hprod : cs.wordProd ω = w)
    (hnfx : deletionNormalForm cs x = cs.invShortLexNormalForm x) :
    deletionLT (cs.invShortLexNormalForm x) ω := by
  obtain ⟨σ, hsub, hσ_prod, hσ_len⟩ := hxw.exists_sublist_wordProd_eq_length_eq ω hprod
  have hσ_red : cs.IsReduced σ := by rw [CoxeterSystem.IsReduced, hσ_prod, hσ_len]
  have hσ_ne : σ ≠ ω := fun heq ↦ hne (by rw [← hσ_prod, heq, hprod])
  have hlt : deletionLT σ ω := deletionLT_of_sublist_ne hsub hσ_ne
  have hle : deletionLE (cs.invShortLexNormalForm x) σ := by
    rw [← hnfx]
    exact deletionLE_deletionNormalForm_of_isReduced cs hσ_red hσ_prod
  rcases (deletionLE_iff_lt_or_eq _ _).mp hle with h | rfl
  · exact deletionLT_trans h hlt
  · exact hlt

/-- **Theorem 1.1 / Theorem 4.3 (`Theorem DeltaNF = RLexNF`)**: for every `w : W`, the deletion
normal form `NF_Δ(w)` coincides with the reverse-lexicographic normal form
`cs.invShortLexNormalForm w`. -/
theorem deletionNormalForm_eq_invShortLexNormalForm (w : W) :
    deletionNormalForm cs w = cs.invShortLexNormalForm w := by
  suffices H : ∀ n : ℕ, ∀ w : W, cs.length w = n →
      deletionNormalForm cs w = cs.invShortLexNormalForm w from H (cs.length w) w rfl
  intro n
  induction n with
  | zero =>
    intro w hw
    rw [cs.length_eq_zero_iff.mp hw, deletionNormalForm_one, cs.invShortLexNormalForm_one]
  | succ k ih =>
    intro w hw
    have hw_ne : w ≠ 1 := fun h ↦ by simp [h] at hw
    let i := cs.firstRightDescent w hw_ne
    let u := w * cs.simple i
    have hlen_u : cs.length u = k := by
      have h1 := cs.length_mul_simple_firstRightDescent hw_ne
      change cs.length u + 1 = cs.length w at h1
      omega
    have ih_u : deletionNormalForm cs u = cs.invShortLexNormalForm u := ih u hlen_u
    have hnf_w : cs.invShortLexNormalForm w = cs.invShortLexNormalForm u ++ [i] :=
      cs.invShortLexNormalForm_ne_one hw_ne
    symm
    rw [eq_deletionNormalForm_iff]
    refine ⟨cs.isReduced_invShortLexNormalForm w, cs.wordProd_invShortLexNormalForm w, ?_⟩
    intro τ hτ hτprod
    obtain rfl | ⟨τ', r, rfl⟩ := List.eq_nil_or_concat' τ
    · simp only [cs.wordProd_nil] at hτprod
      exact absurd hτprod.symm hw_ne
    have hlen_τ' : τ'.length = k := by
      have hlen := hτ.eq
      rw [hτprod, hw, List.length_append, List.length_singleton] at hlen
      omega
    have hτ'_red : cs.IsReduced τ' := isReduced_append_left hτ
    have hτ'_prod : cs.wordProd τ' = w * cs.simple r := by
      rw [← hτprod, cs.wordProd_append, cs.wordProd_singleton, cs.simple_mul_simple_cancel_right]
    have hr_desc : cs.IsRightDescent w r := by
      rw [cs.isRightDescent_iff, ← hτ'_prod, hτ'_red.eq, hlen_τ', hw]
    have hir : i ≤ r := cs.firstRightDescent_le_of_isRightDescent hw_ne hr_desc
    let v := w * cs.simple r
    have hlen_v : cs.length v = k := by
      have h1 := cs.isRightDescent_iff.mp hr_desc
      change cs.length v + 1 = cs.length w at h1
      omega
    have ih_v : deletionNormalForm cs v = cs.invShortLexNormalForm v := ih v hlen_v
    have hmin_v : deletionLE (cs.invShortLexNormalForm v) τ' := by
      rw [← ih_v]
      exact deletionLE_deletionNormalForm_of_isReduced cs hτ'_red hτ'_prod
    have hstep : deletionLE (cs.invShortLexNormalForm v ++ [r]) (τ' ++ [r]) :=
      (deletionLE_append_right_iff _ _ [r]).mpr hmin_v
    rcases hir.lt_or_eq with hir_lt | rfl
    · have hsub_v : cs.BruhatLE v w :=
        (cs.bruhatCovBy_mul_simple_of_isRightDescent hr_desc).bruhatLE
      have hsub_u : cs.BruhatLE u w :=
        (cs.bruhatCovBy_mul_simple_of_isRightDescent
          (cs.isRightDescent_firstRightDescent hw_ne)).bruhatLE
      have hne_vw : v ≠ w := fun heq ↦ by
        have hlen := congrArg cs.length heq
        rw [hlen_v, hw] at hlen; omega
      have hne_uw : u ≠ w := fun heq ↦ by
        have hlen := congrArg cs.length heq
        rw [hlen_u, hw] at hlen; omega
      have hprod_ui : cs.wordProd (cs.invShortLexNormalForm u ++ [i]) = w := by
        rw [← hnf_w, cs.wordProd_invShortLexNormalForm]
      have hprod_vr : cs.wordProd (cs.invShortLexNormalForm v ++ [r]) = w := by
        rw [cs.wordProd_append, cs.wordProd_singleton, cs.wordProd_invShortLexNormalForm,
          show v * cs.simple r = w by simp [v]]
      have hua : deletionLT (cs.invShortLexNormalForm u) (cs.invShortLexNormalForm u ++ [i]) :=
        deletionLT_of_sublist_ne (List.sublist_append_left _ [i]) (by simp)
      have hvb : deletionLT (cs.invShortLexNormalForm v) (cs.invShortLexNormalForm v ++ [r]) :=
        deletionLT_of_sublist_ne (List.sublist_append_left _ [r]) (by simp)
      have hva : deletionLT (cs.invShortLexNormalForm v) (cs.invShortLexNormalForm u ++ [i]) :=
        deletionLT_of_bruhat_wordProd cs hsub_v hne_vw hprod_ui ih_v
      have hub : deletionLT (cs.invShortLexNormalForm u) (cs.invShortLexNormalForm v ++ [r]) :=
        deletionLT_of_bruhat_wordProd cs hsub_u hne_uw hprod_vr ih_u
      have hsplit :=
        (deletionLT_split_right_iff (cs.invShortLexNormalForm u) (cs.invShortLexNormalForm v)
          i r hua hva hub hvb).mpr (Or.inl hir_lt)
      rw [hnf_w]
      exact deletionLE_trans (deletionLE_of_lt hsplit) hstep
    · rw [hnf_w]
      exact (deletionLE_append_right_iff _ _ [i]).mpr
        (by rw [← ih_u]; exact deletionLE_deletionNormalForm_of_isReduced cs hτ'_red hτ'_prod)

/-- Equivalent description of `coxDeletionLT cs u v` using `cs.invShortLexNormalForm`. -/
theorem coxDeletionLT_iff_invShortLexNormalForm (u v : W) :
    coxDeletionLT cs u v ↔
      deletionLT (cs.invShortLexNormalForm u) (cs.invShortLexNormalForm v) := by
  simp only [coxDeletionLT_iff, deletionNormalForm_eq_invShortLexNormalForm]

end TheoremDeltaRLex

/-! ### Parabolic factor decomposition `w = w_n ⋯ w_1` -/

section ParabolicFactors

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  [Fintype B] [LinearOrder B]

/-- The `k`-th parabolic factor `δ_k(w) = w_k` in the canonical decomposition `w = w_n ⋯ w_1`
from `Section 4`. -/
noncomputable def coxDeltaPart (k : B) (w : W) : W :=
  cs.wordProd (deltaPart k (deletionNormalForm cs w))

/-- The remaining suffix factor `τ_k(w)` below `k` obtained from `tauStep k (NF_Δ(w))`. -/
noncomputable def coxTauStep (k : B) (w : W) : W :=
  cs.wordProd (tauStep k (deletionNormalForm cs w))

theorem coxDeltaPart_def (k : B) (w : W) :
    coxDeltaPart cs k w = cs.wordProd (deltaPart k (deletionNormalForm cs w)) := by
  rw [coxDeltaPart]

theorem coxTauStep_def (k : B) (w : W) :
    coxTauStep cs k w = cs.wordProd (tauStep k (deletionNormalForm cs w)) := by
  rw [coxTauStep]

/-- The deletion normal form of `coxDeltaPart cs k w` is `deltaPart k (deletionNormalForm cs w)`.
-/
theorem deletionNormalForm_coxDeltaPart (k : B) (w : W) :
    deletionNormalForm cs (coxDeltaPart cs k w) = deltaPart k (deletionNormalForm cs w) := by
  let l : List B := Finset.univ.sort (· ≥ ·)
  have hk : k ∈ l := by rw [Finset.mem_sort]; exact Finset.mem_univ k
  obtain ⟨la, lb, hlab⟩ := List.append_of_mem hk
  have hflat := flatten_map_deltaPart (deletionNormalForm cs w)
  have hsplit : deletionNormalForm cs w =
      (la.map (deltaPart · (deletionNormalForm cs w))).flatten ++
        deltaPart k (deletionNormalForm cs w) ++
        (lb.map (deltaPart · (deletionNormalForm cs w))).flatten := by
    conv_lhs => rw [← hflat]
    rw [show (Finset.univ : Finset B).sort (· ≥ ·) = la ++ k :: lb from hlab]
    simp [List.append_assoc]
  exact deletionNormalForm_wordProd_of_split cs hsplit

/-- For `m = max`, the deletion normal form of `coxTauStep cs m w` is `tauStep m (NF_Δ(w))`. -/
theorem deletionNormalForm_coxTauStep_max [Nonempty B] (w : W) :
    let m := Finset.univ.max' Finset.univ_nonempty
    deletionNormalForm cs (coxTauStep cs m w) = tauStep m (deletionNormalForm cs w) := by
  intro m
  have hsplit : deletionNormalForm cs w =
      deltaPart m (deletionNormalForm cs w) ++ tauStep m (deletionNormalForm cs w) ++ [] := by
    rw [List.append_nil, deltaPart_max, overlineDelta_append_tauStep]
  exact deletionNormalForm_wordProd_of_split cs hsplit

/-- Each factor `coxDeltaPart cs k w` lies in the standard parabolic subgroup `W_{≤ k}`. -/
theorem coxDeltaPart_mem_parabolic (k : B) (w : W) :
    coxDeltaPart cs k w ∈ cs.parabolic {j : B | j ≤ k} :=
  cs.wordProd_mem_parabolic fun _ hj ↦ mem_deltaPart_le hj

/-- Each factor `coxDeltaPart cs k w` is a minimal left coset representative of `W_{< k}`. -/
theorem isMinimalCosetRep_coxDeltaPart (k : B) (w : W) :
    cs.IsMinimalCosetRep {j : B | j < k} (coxDeltaPart cs k w) := by
  by_cases hk : k ∈ deltaRemainder k (deletionNormalForm cs w)
  · obtain ⟨u, hu⟩ := overlineDelta_eq_append_singleton_of_mem hk
    have hnf : deletionNormalForm cs (coxDeltaPart cs k w) = u ++ [k] := by
      rw [deletionNormalForm_coxDeltaPart, deltaPart_def, hu]
    have hnf' : cs.invShortLexNormalForm (coxDeltaPart cs k w) = u ++ [k] := by
      rwa [← deletionNormalForm_eq_invShortLexNormalForm]
    have hne : coxDeltaPart cs k w ≠ 1 := by
      intro h1
      rw [h1, cs.invShortLexNormalForm_one] at hnf'
      exact List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil k []) hnf'.symm
    have hfirst : cs.firstRightDescent (coxDeltaPart cs k w) hne = k := by
      have hget := congrArg (fun l : List B ↦ l.getLast?) hnf'
      rw [cs.invShortLexNormalForm_ne_one hne, List.getLast?_concat, List.getLast?_concat] at hget
      exact Option.some.inj hget
    rw [cs.isMinimalCosetRep_iff]
    intro j hj
    exact ((cs.firstRightDescent_eq_iff hne).mp hfirst).2 j hj
  · have hzero : coxDeltaPart cs k w = 1 := by
      rw [coxDeltaPart_def, deltaPart_def, overlineDelta_of_notMem hk, cs.wordProd_nil]
    rw [hzero]
    exact cs.isMinimalCosetRep_one _

/-- For `m = max`, `coxTauStep cs m w` lies in the proper parabolic subgroup `W_{< m}`. -/
theorem coxTauStep_mem_parabolic_max [Nonempty B] (w : W) :
    let m := Finset.univ.max' Finset.univ_nonempty
    coxTauStep cs m w ∈ cs.parabolic {j : B | j < m} := by
  intro m
  refine cs.wordProd_mem_parabolic fun j hj ↦ ?_
  have hle : j ≤ m := Finset.le_max' Finset.univ j (Finset.mem_univ j)
  have hne : j ≠ m := fun heq ↦ notMem_tauStep m _ (heq ▸ hj)
  exact lt_of_le_of_ne hle hne

/-- Two-part top parabolic factorization `w = δ_max(w) * τ_max(w)`. -/
theorem coxDeltaPart_mul_coxTauStep_max [Nonempty B] (w : W) :
    let m := Finset.univ.max' Finset.univ_nonempty
    coxDeltaPart cs m w * coxTauStep cs m w = w := by
  intro m
  rw [coxDeltaPart_def, coxTauStep_def, ← cs.wordProd_append, deltaPart_max,
    overlineDelta_append_tauStep, wordProd_deletionNormalForm]

/-- Full descending parabolic decomposition `w = w_n ⋯ w_1`. -/
theorem prod_map_coxDeltaPart (w : W) :
    ((Finset.univ.sort (· ≥ ·)).map (fun k ↦ coxDeltaPart cs k w)).prod = w := by
  have hmap : (Finset.univ.sort (· ≥ ·)).map (fun k ↦ coxDeltaPart cs k w) =
      ((Finset.univ.sort (· ≥ ·)).map
        (fun k ↦ deltaPart k (deletionNormalForm cs w))).map cs.wordProd := by
    simp [coxDeltaPart]
  rw [hmap, wordProd_flatten, flatten_map_deltaPart, wordProd_deletionNormalForm]

omit [Fintype B] in
/-- Alternative characterization of a minimal coset representative `w_i ∈ W_{≤ i}` of `W_{< i}`:
either `w_i = 1`, or every reduced word for `w_i` ends in `s_i` (`main.tex:464`). -/
theorem isMinimalCosetRep_iff_forall_isReduced_getLast {k : B} {w : W}
    (hw : w ∈ cs.parabolic {j : B | j ≤ k}) (hne : w ≠ 1) :
    cs.IsMinimalCosetRep {j : B | j < k} w ↔
      ∀ τ : List B, cs.IsReduced τ → cs.wordProd τ = w →
        ∃ τ' : List B, τ = τ' ++ [k] := by
  constructor
  · intro hmin τ hτ hτprod
    obtain rfl | ⟨τ', r, rfl⟩ := List.eq_nil_or_concat' τ
    · exact absurd hτprod.symm hne
    have hτ'_red := isReduced_append_left hτ
    have hr_desc : cs.IsRightDescent w r := by
      rw [cs.isRightDescent_iff]
      conv_lhs =>
        rw [← hτprod, cs.wordProd_append, cs.wordProd_singleton,
          cs.simple_mul_simple_cancel_right, hτ'_red.eq]
      conv_rhs => rw [← hτprod, hτ.eq, List.length_append, List.length_singleton]
    have hsr : cs.simple r ∈ cs.parabolic {j : B | j ≤ k} :=
      cs.simple_mem_parabolic_of_isReduced (τ' ++ [r]) hτ (hτprod.symm ▸ hw) r (by simp)
    have hr_le : r ≤ k := cs.simple_mem_parabolic_iff.mp hsr
    have hnot_lt : ¬ r < k := fun hlt ↦ (cs.isMinimalCosetRep_iff.mp hmin r hlt) hr_desc
    exact ⟨τ', by rw [le_antisymm hr_le (not_lt.mp hnot_lt)]⟩
  · intro hlast
    rw [cs.isMinimalCosetRep_iff]
    intro j hj hdesc
    have hlen : cs.length (w * cs.simple j) + 1 = cs.length w := cs.isRightDescent_iff.mp hdesc
    obtain ⟨τ', hτ'red, hτ'prod⟩ := cs.exists_isReduced (w * cs.simple j)
    have hred : cs.IsReduced (τ' ++ [j]) := by
      rw [CoxeterSystem.IsReduced, cs.wordProd_append, cs.wordProd_singleton, ← hτ'prod,
        cs.simple_mul_simple_cancel_right, List.length_append, List.length_singleton,
        ← hlen, ← hτ'red.eq, ← hτ'prod]
    have hprod : cs.wordProd (τ' ++ [j]) = w := by
      rw [cs.wordProd_append, cs.wordProd_singleton, ← hτ'prod, cs.simple_mul_simple_cancel_right]
    obtain ⟨ρ, hρ⟩ := hlast (τ' ++ [j]) hred hprod
    have hj_eq : j = k := by
      have hget := congrArg List.getLast? hρ
      simpa using hget
    exact hj.ne hj_eq

omit [Fintype B] in
private lemma parabolic_prod_mem_of_lt {s : Finset B} {m : B}
    (hm : ∀ k ∈ s, k < m) {f : B → W}
    (hf : ∀ k ∈ s, f k ∈ cs.parabolic {j : B | j ≤ k}) :
    ((s.sort (· ≥ ·)).map f).prod ∈ cs.parabolic {j : B | j < m} := by
  suffices H : ∀ l : List B, (∀ k ∈ l, k < m ∧ f k ∈ cs.parabolic {j : B | j ≤ k}) →
      (l.map f).prod ∈ cs.parabolic {j : B | j < m} from
    H (s.sort (· ≥ ·)) fun k hk ↦ by
      rw [Finset.mem_sort] at hk
      exact ⟨hm k hk, hf k hk⟩
  intro l hl
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    have ha := hl a List.mem_cons_self
    refine mul_mem (cs.parabolic_mono (fun j hj ↦ lt_of_le_of_lt hj ha.1) ha.2) ?_
    exact ih fun k hk ↦ hl k (List.mem_cons_of_mem a hk)

omit [Fintype B] in
private lemma coxDeltaDecomp_eq_of_subset :
    ∀ (s : Finset B) (f g : B → W),
      (∀ k ∈ s, f k ∈ cs.parabolic {j : B | j ≤ k} ∧ cs.IsMinimalCosetRep {j : B | j < k} (f k)) →
      (∀ k ∈ s, g k ∈ cs.parabolic {j : B | j ≤ k} ∧ cs.IsMinimalCosetRep {j : B | j < k} (g k)) →
      ((s.sort (· ≥ ·)).map f).prod = ((s.sort (· ≥ ·)).map g).prod →
      ∀ k ∈ s, f k = g k := by
  intro s f g hf hg hprod k hk
  by_cases hs : s.Nonempty
  · let m := s.max' hs
    have hm_mem : m ∈ s := Finset.max'_mem s hs
    have hsort : s.sort (· ≥ ·) = m :: (s.erase m).sort (· ≥ ·) := by
      conv_lhs => rw [← Finset.insert_erase hm_mem]
      exact Finset.sort_insert (· ≥ ·)
        (fun b hb ↦ Finset.le_max' s b (Finset.mem_of_mem_erase hb)) (Finset.notMem_erase m s)
    rw [hsort, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons] at hprod
    have hlt_m : ∀ b ∈ s.erase m, b < m := fun b hb ↦ Finset.lt_max'_of_mem_erase_max' s hs hb
    have htail_f : (((s.erase m).sort (· ≥ ·)).map f).prod ∈ cs.parabolic {j : B | j < m} :=
      parabolic_prod_mem_of_lt cs hlt_m fun b hb ↦ (hf b (Finset.mem_of_mem_erase hb)).1
    have htail_g : (((s.erase m).sort (· ≥ ·)).map g).prod ∈ cs.parabolic {j : B | j < m} :=
      parabolic_prod_mem_of_lt cs hlt_m fun b hb ↦ (hg b (Finset.mem_of_mem_erase hb)).1
    obtain ⟨_, -, huniq⟩ :=
      cs.existsUnique_isMinimalCosetRep_mul {j : B | j < m}
        (g m * (((s.erase m).sort (· ≥ ·)).map g).prod)
    have h1 := huniq (f m, (((s.erase m).sort (· ≥ ·)).map f).prod)
      ⟨(hf m hm_mem).2, htail_f, hprod.symm⟩
    have h2 := huniq (g m, (((s.erase m).sort (· ≥ ·)).map g).prod)
      ⟨(hg m hm_mem).2, htail_g, rfl⟩
    have heq := h1.trans h2.symm
    rcases eq_or_ne k m with rfl | hkm
    · exact congrArg Prod.fst heq
    · have hk' : k ∈ s.erase m := Finset.mem_erase.mpr ⟨hkm, hk⟩
      exact coxDeltaDecomp_eq_of_subset (s.erase m) f g
        (fun b hb ↦ hf b (Finset.mem_of_mem_erase hb))
        (fun b hb ↦ hg b (Finset.mem_of_mem_erase hb)) (congrArg Prod.snd heq) k hk'
  · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs; simp at hk
termination_by s => s.card
decreasing_by exact Finset.card_erase_lt_of_mem hm_mem

/-- **Uniqueness of the parabolic decomposition `w = w_n ⋯ w_1`** (`Proposition 3.4.2` of
Björner–Brenti, `main.tex:463-465`): `fun k ↦ coxDeltaPart cs k w` is the unique family of minimal
left coset representatives `w_k ∈ W_{≤ k}` for `W_{< k}` whose descending product equals `w`. -/
theorem existsUnique_coxDeltaDecomp (w : W) :
    ∃! f : B → W,
      (∀ k : B, f k ∈ cs.parabolic {j : B | j ≤ k} ∧ cs.IsMinimalCosetRep {j : B | j < k} (f k)) ∧
      ((Finset.univ.sort (· ≥ ·)).map f).prod = w := by
  refine ⟨fun k ↦ coxDeltaPart cs k w,
    ⟨fun k ↦ ⟨coxDeltaPart_mem_parabolic cs k w, isMinimalCosetRep_coxDeltaPart cs k w⟩,
      prod_map_coxDeltaPart cs w⟩, ?_⟩
  rintro f ⟨hf, hfprod⟩
  ext k
  exact coxDeltaDecomp_eq_of_subset cs Finset.univ f (fun j ↦ coxDeltaPart cs j w)
    (fun j _ ↦ hf j)
    (fun j _ ↦ ⟨coxDeltaPart_mem_parabolic cs j w, isMinimalCosetRep_coxDeltaPart cs j w⟩)
    (hfprod.trans (prod_map_coxDeltaPart cs w).symm) k (Finset.mem_univ k)

/-- An element `u : W` is its own top `δ_max`-factor iff `u` is a minimal coset representative
for `W_{< max}`. -/
theorem coxDeltaPart_eq_self_iff_isMinimalCosetRep_max [Nonempty B] (u : W) :
    let m := Finset.univ.max' Finset.univ_nonempty
    coxDeltaPart cs m u = u ↔ cs.IsMinimalCosetRep {j : B | j < m} u := by
  intro m
  constructor
  · intro h
    rw [← h]
    exact isMinimalCosetRep_coxDeltaPart cs m u
  · intro hu
    obtain ⟨_, -, huniq⟩ := cs.existsUnique_isMinimalCosetRep_mul {j : B | j < m} u
    have h1 := huniq (coxDeltaPart cs m u, coxTauStep cs m u)
      ⟨isMinimalCosetRep_coxDeltaPart cs m u, coxTauStep_mem_parabolic_max cs u,
        (coxDeltaPart_mul_coxTauStep_max cs u).symm⟩
    have h2 := huniq (u, 1) ⟨hu, one_mem _, (mul_one u).symm⟩
    exact congrArg Prod.fst (h1.trans h2.symm)

end ParabolicFactors

/-! ### Corollary 4.4 (dichotomy, iterated repair, and literal erratum) & Corollary 4.5 -/

section DichotomyAndBruhat

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  [Fintype B] [LinearOrder B]

/-- **Sharp `j = n` case of Corollary 4.4**: `u <_Δ^W v` iff either `δ_max(u) <_Δ^W δ_max(v)`
or `δ_max(u) = δ_max(v)` and `τ_max(u) <_Δ^W τ_max(v)`. -/
theorem coxDeletionLT_iff_deltaPart_tauStep [Nonempty B] (u v : W) :
    let m := Finset.univ.max' Finset.univ_nonempty
    coxDeletionLT cs u v ↔
      coxDeletionLT cs (coxDeltaPart cs m u) (coxDeltaPart cs m v) ∨
        (coxDeltaPart cs m u = coxDeltaPart cs m v ∧
          coxDeletionLT cs (coxTauStep cs m u) (coxTauStep cs m v)) := by
  intro m
  simp only [coxDeletionLT_iff]
  have hu_tau := deletionNormalForm_coxTauStep_max cs u
  have hv_tau := deletionNormalForm_coxTauStep_max cs v
  dsimp only at hu_tau hv_tau
  rw [deletionNormalForm_coxDeltaPart, deletionNormalForm_coxDeltaPart,
    ← deletionNormalForm_eq_iff cs, deletionNormalForm_coxDeltaPart,
    deletionNormalForm_coxDeltaPart, hu_tau, hv_tau]
  exact deletionLT_iff_deltaPart_tauStep_lt (deletionNormalForm cs u) (deletionNormalForm cs v)

private lemma list_lex_cons_iff {α : Type*} {R : α → α → Prop} {x y : α} {xs ys : List α} :
    List.Lex R (x :: xs) (y :: ys) ↔ R x y ∨ (x = y ∧ List.Lex R xs ys) := by
  constructor
  · intro h
    cases h with
    | rel hr => exact Or.inl hr
    | cons hc => exact Or.inr ⟨rfl, hc⟩
  · rintro (hr | ⟨rfl, hc⟩)
    · exact .rel hr
    · exact .cons hc

omit [Fintype B] in
private lemma deletionLTOfSet_iff_lex_deltaPart_subset
    (s : Finset B) (u v : List B) (hu : ∀ x ∈ u, x ∈ s) (hv : ∀ x ∈ v, x ∈ s) :
    deletionLTOfSet s u v ↔
      List.Lex (deletionLTOfSet s)
        ((s.sort (· ≥ ·)).map (deltaPart · u))
        ((s.sort (· ≥ ·)).map (deltaPart · v)) := by
  by_cases hs : s.Nonempty
  · let m := s.max' hs
    let s' := s.erase m
    have hm_mem : m ∈ s := Finset.max'_mem s hs
    have hsort : s.sort (· ≥ ·) = m :: s'.sort (· ≥ ·) := by
      conv_lhs => rw [← Finset.insert_erase hm_mem]
      exact Finset.sort_insert (· ≥ ·)
        (fun b hb ↦ Finset.le_max' s b (Finset.mem_of_mem_erase hb)) (Finset.notMem_erase m s)
    have hdu : overlineDelta m u = deltaPart m u :=
      (deltaPart_of_forall_le fun x hx ↦ Finset.le_max' s x (hu x hx)).symm
    have hdv : overlineDelta m v = deltaPart m v :=
      (deltaPart_of_forall_le fun x hx ↦ Finset.le_max' s x (hv x hx)).symm
    have htu : ∀ x ∈ tauStep m u, x ∈ s' := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun e ↦ notMem_tauStep m u (e ▸ hx), hu x (mem_of_mem_tauStep hx)⟩
    have htv : ∀ x ∈ tauStep m v, x ∈ s' := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun e ↦ notMem_tauStep m v (e ▸ hx), hv x (mem_of_mem_tauStep hx)⟩
    have hcongr_u : (s'.sort (· ≥ ·)).map (deltaPart · (tauStep m u)) =
        (s'.sort (· ≥ ·)).map (deltaPart · u) :=
      List.map_congr_left fun k hk ↦ by
        rw [Finset.mem_sort] at hk
        rw [deltaPart_def, deltaPart_def,
          deltaRemainder_tauStep_of_lt (Finset.lt_max'_of_mem_erase_max' s hs hk)]
    have hcongr_v : (s'.sort (· ≥ ·)).map (deltaPart · (tauStep m v)) =
        (s'.sort (· ≥ ·)).map (deltaPart · v) :=
      List.map_congr_left fun k hk ↦ by
        rw [Finset.mem_sort] at hk
        rw [deltaPart_def, deltaPart_def,
          deltaRemainder_tauStep_of_lt (Finset.lt_max'_of_mem_erase_max' s hs hk)]
    have ih := deletionLTOfSet_iff_lex_deltaPart_subset s' (tauStep m u) (tauStep m v) htu htv
    rw [hcongr_u, hcongr_v] at ih
    have hmem_part : ∀ (w : List B), (∀ x ∈ w, x ∈ s) →
        ∀ b ∈ (s'.sort (· ≥ ·)).map (deltaPart · w), ∀ x ∈ b, x ∈ s' := by
      intro w hw b hb x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
      rw [Finset.mem_sort] at hk
      have hlt_m : k < m := Finset.lt_max'_of_mem_erase_max' s hs hk
      have hx_le : x ≤ k := mem_deltaPart_le hx
      have hx_w : x ∈ w := mem_of_mem_deltaRemainder (mem_of_mem_overlineDelta (by
        simpa [deltaPart_def] using hx))
      exact Finset.mem_erase.mpr ⟨(lt_of_le_of_lt hx_le hlt_m).ne, hw x hx_w⟩
    have hlex_congr : ∀ {a b : List (List B)},
        (∀ x ∈ a, ∀ y ∈ x, y ∈ s') → (∀ x ∈ b, ∀ y ∈ x, y ∈ s') →
        (List.Lex (deletionLTOfSet s') a b ↔ List.Lex (deletionLTOfSet s) a b) := by
      intro a b
      induction a generalizing b with
      | nil =>
        cases b with
        | nil => intro _ _; exact Iff.intro (fun h ↦ nomatch h) (fun h ↦ nomatch h)
        | cons _ _ => intro _ _; exact Iff.intro (fun _ ↦ .nil) (fun _ ↦ .nil)
      | cons ax as ih_a =>
        cases b with
        | nil => intro _ _; exact Iff.intro (fun h ↦ nomatch h) (fun h ↦ nomatch h)
        | cons bx bs =>
          intro ha hb
          have ha0 : ∀ y ∈ ax, y ∈ s' := ha ax List.mem_cons_self
          have hb0 : ∀ y ∈ bx, y ∈ s' := hb bx List.mem_cons_self
          have hhead : deletionLTOfSet s' ax bx ↔ deletionLTOfSet s ax bx :=
            (deletionLTOfSet_eq_subset s s' (Finset.erase_subset m s) ha0 hb0).symm
          have htail : List.Lex (deletionLTOfSet s') as bs ↔
              List.Lex (deletionLTOfSet s) as bs :=
            ih_a (fun x hx ↦ ha x (List.mem_cons_of_mem ax hx))
              (fun x hx ↦ hb x (List.mem_cons_of_mem bx hx))
          rw [list_lex_cons_iff, list_lex_cons_iff, hhead, htail]
    have hlex_eq := hlex_congr (hmem_part u hu) (hmem_part v hv)
    rw [hlex_eq] at ih
    rw [deletionLTOfSet_iff_overlineDelta_tauStep hs u v]
    change deletionLTOfSet s (overlineDelta m u) (overlineDelta m v) ∨
        (overlineDelta m u = overlineDelta m v ∧ deletionLTOfSet s' (tauStep m u) (tauStep m v)) ↔
      List.Lex (deletionLTOfSet s)
        ((s.sort (· ≥ ·)).map (deltaPart · u))
        ((s.sort (· ≥ ·)).map (deltaPart · v))
    rw [hdu, hdv, hsort, List.map_cons, List.map_cons, list_lex_cons_iff, ih]
  · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
    have hu0 : u = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx ↦ by simpa using hu x hx
    have hv0 : v = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx ↦ by simpa using hv x hx
    subst hu0; subst hv0
    simp
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem hm_mem

/-- **Repaired Corollary 4.4 (iterated factor-lexicographic characterization)**: for all `u, v : W`,
`u <_Δ^W v` if and only if the descending tuple `[δ_n(u), ..., δ_1(u)]` is lexicographically
smaller than `[δ_n(v), ..., δ_1(v)]` under `<_Δ^W`. -/
theorem coxDeletionLT_iff_lex_deltaPart (u v : W) :
    coxDeletionLT cs u v ↔
      List.Lex (coxDeletionLT cs)
        ((Finset.univ.sort (· ≥ ·)).map (fun k ↦ coxDeltaPart cs k u))
        ((Finset.univ.sort (· ≥ ·)).map (fun k ↦ coxDeltaPart cs k v)) := by
  have hword := deletionLTOfSet_iff_lex_deltaPart_subset Finset.univ
    (deletionNormalForm cs u) (deletionNormalForm cs v)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
  rw [← deletionLT_iff_ofSet] at hword
  change coxDeletionLT cs u v ↔ _
  rw [coxDeletionLT_iff, hword]
  have hlex : ∀ (l : List B),
      List.Lex (deletionLTOfSet Finset.univ)
          (l.map (deltaPart · (deletionNormalForm cs u)))
          (l.map (deltaPart · (deletionNormalForm cs v))) ↔
        List.Lex (coxDeletionLT cs)
          (l.map (fun k ↦ coxDeltaPart cs k u))
          (l.map (fun k ↦ coxDeltaPart cs k v)) := by
    intro l
    induction l with
    | nil => simp only [List.map_nil]; exact Iff.intro (fun h ↦ nomatch h) (fun h ↦ nomatch h)
    | cons a ls ih =>
      simp only [List.map_cons]
      have hhead : deletionLTOfSet Finset.univ (deltaPart a (deletionNormalForm cs u))
            (deltaPart a (deletionNormalForm cs v)) ↔
          coxDeletionLT cs (coxDeltaPart cs a u) (coxDeltaPart cs a v) := by
        rw [coxDeletionLT_iff, deletionNormalForm_coxDeltaPart, deletionNormalForm_coxDeltaPart,
          deletionLT_iff_ofSet]
      have heq_head : deltaPart a (deletionNormalForm cs u) =
            deltaPart a (deletionNormalForm cs v) ↔
          coxDeltaPart cs a u = coxDeltaPart cs a v := by
        rw [← deletionNormalForm_coxDeltaPart, ← deletionNormalForm_coxDeltaPart,
          deletionNormalForm_eq_iff]
      rw [list_lex_cons_iff, list_lex_cons_iff, hhead, heq_head, ih]
  exact hlex _

/-- **Erratum witness on `S₃` for Corollary 4.4**: taking `j = 0` (`1`-based `j = 1`), `u = 1`,
`v = s₀` in `TauCeti.permCoxeterSystem 3`, we have `u <_Δ^W v` and `u_max = 1 = v_max`, while the
truncated tail `{k < 0}` is `1` on both `u` and `v`. -/
theorem example_headsAndTails_counterexample_S3 :
    let cs := TauCeti.permCoxeterSystem 3
    let u : Equiv.Perm (Fin 3) := 1
    let v : Equiv.Perm (Fin 3) := cs.simple 0
    coxDeletionLT cs u v ∧
      coxDeltaPart cs 1 u = 1 ∧ coxDeltaPart cs 1 v = 1 ∧
      (((Finset.univ.filter (· < (0 : Fin 2))).sort (· ≥ ·)).map
          (coxDeltaPart cs · u)).prod = 1 ∧
      (((Finset.univ.filter (· < (0 : Fin 2))).sort (· ≥ ·)).map
          (coxDeltaPart cs · v)).prod = 1 := by
  intro cs u v
  have hv_ne : v ≠ 1 := cs.simple_ne_one 0
  have hlt : coxDeletionLT cs u v := (coxDeletionLT_one_iff cs v).mpr hv_ne
  have h1u : coxDeltaPart cs 1 u = 1 := by
    simp [coxDeltaPart_def, u]
  have h1v : coxDeltaPart cs 1 v = 1 := by
    simp [coxDeltaPart_def, v, deltaPart_def, deltaRemainder_cons, overlineDelta_of_notMem]
  exact ⟨hlt, h1u, h1v, by simp, by simp⟩

/-- **Erratum witness on `S₄` (nonempty tail) for Corollary 4.4**: taking `j = 1` (`1`-based
`j = 2`), `u = 1`, `v = s₁` in `TauCeti.permCoxeterSystem 4`, we have `u <_Δ^W v` and
`u_max = 1 = v_max`, while the nonempty truncated tail product `u₀ = 1 = v₀` gives
`¬ (u₀ <_Δ^W v₀)`. -/
theorem example_headsAndTails_counterexample_S4 :
    let cs := TauCeti.permCoxeterSystem 4
    let u : Equiv.Perm (Fin 4) := 1
    let v : Equiv.Perm (Fin 4) := cs.simple 1
    coxDeletionLT cs u v ∧
      coxDeltaPart cs 2 u = 1 ∧ coxDeltaPart cs 2 v = 1 ∧
      (((Finset.univ.filter (· < (1 : Fin 3))).sort (· ≥ ·)).map
          (coxDeltaPart cs · u)).prod = 1 ∧
      (((Finset.univ.filter (· < (1 : Fin 3))).sort (· ≥ ·)).map
          (coxDeltaPart cs · v)).prod = 1 := by
  intro cs u v
  have hv_ne : v ≠ 1 := cs.simple_ne_one 1
  have hlt : coxDeletionLT cs u v := (coxDeletionLT_one_iff cs v).mpr hv_ne
  have h2u : coxDeltaPart cs 2 u = 1 := by simp [coxDeltaPart_def, u]
  have h2v : coxDeltaPart cs 2 v = 1 := by
    simp [coxDeltaPart_def, v, deltaPart_def, deltaRemainder_cons, overlineDelta_of_notMem]
  have h0u : coxDeltaPart cs 0 u = 1 := by simp [coxDeltaPart_def, u]
  have h0v : coxDeltaPart cs 0 v = 1 := by
    simp [coxDeltaPart_def, v, deltaPart_def, deltaRemainder_cons]
  have hfilt : (Finset.univ.filter (· < (1 : Fin 3))) = {0} := by
    ext x; fin_cases x <;> simp
  have hsort : (Finset.univ.filter (· < (1 : Fin 3))).sort (· ≥ ·) = [0] := by
    rw [hfilt, Finset.sort_singleton]
  refine ⟨hlt, h2u, h2v, ?_, ?_⟩
  · rw [hsort]; simp [h0u]
  · rw [hsort]; simp [h0v]

/-- **Case-1 erratum disproof of literal Corollary 4.4 (`corollary Heads and Tails Cox general`)**:
the literal universal equivalence across all `j = 1, ..., n` (`main.tex:467-475`) is false for
`j < n`, witnessed by `S₄` (`n = 3`) at `j = 1` (`1`-based `j = 2`) with `u = 1`, `v = s₁`. -/
theorem corollary_headsAndTails_literal_disproof :
    ¬ (∀ (n : ℕ) [NeZero n] (W : Type) [Group W] (cs : CoxeterSystem (CoxeterMatrix.A n) W)
        (u v : W) (j : Fin n),
      let m : Fin n := Finset.univ.max' Finset.univ_nonempty
      let tail : W → W := fun w ↦
        (((Finset.univ.filter (· < j)).sort (· ≥ ·)).map (coxDeltaPart cs · w)).prod
      coxDeletionLT cs u v ↔
        coxDeletionLT cs (coxDeltaPart cs m u) (coxDeltaPart cs m v) ∨
          (coxDeltaPart cs m u = coxDeltaPart cs m v ∧ coxDeletionLT cs (tail u) (tail v))) := by
  intro h
  have hinst := h 3 (Equiv.Perm (Fin 4)) (TauCeti.permCoxeterSystem 4) 1
    ((TauCeti.permCoxeterSystem 4).simple 1) (1 : Fin 3)
  have hm : (Finset.univ : Finset (Fin 3)).max' Finset.univ_nonempty = 2 :=
    (Finset.max'_eq_iff _ _ _).mpr ⟨Finset.mem_univ _, fun b _ ↦ Nat.lt_succ_iff.mp b.isLt⟩
  obtain ⟨hlt, h2u, h2v, htu, htv⟩ := example_headsAndTails_counterexample_S4
  dsimp only at hinst
  rw [hm] at hinst
  have hrhs := hinst.mp hlt
  rw [h2u, h2v, htu, htv] at hrhs
  rcases hrhs with hbad | ⟨_, hbad⟩ <;> exact coxDeletionLT_irrefl _ 1 hbad

/-- **Corollary 4.5 (`Lemma Bruhat Less than`)**: the strict Bruhat order implies `<_Δ^W`. -/
theorem coxDeletionLT_of_bruhatLT_ne {u v : W} (huv : cs.BruhatLE u v) (hne : u ≠ v) :
    coxDeletionLT cs u v := by
  rw [coxDeletionLT_iff, deletionNormalForm_eq_invShortLexNormalForm]
  exact deletionLT_of_bruhat_wordProd cs huv hne (wordProd_deletionNormalForm cs v)
    (deletionNormalForm_eq_invShortLexNormalForm cs u)

/-- Weak form of Corollary 4.5: `cs.BruhatLE u v → coxDeletionLE cs u v`. -/
theorem coxDeletionLE_of_bruhatLE {u v : W} (huv : cs.BruhatLE u v) : coxDeletionLE cs u v := by
  rw [coxDeletionLE_iff_lt_or_eq]
  by_cases heq : u = v
  · exact Or.inr heq
  · exact Or.inl (coxDeletionLT_of_bruhatLT_ne cs huv heq)

end DichotomyAndBruhat

end Papers.arxiv_2407_07881
