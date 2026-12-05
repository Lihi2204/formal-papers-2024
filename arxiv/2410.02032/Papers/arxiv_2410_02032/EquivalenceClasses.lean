module

public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Logic.Relation
public import Papers.arxiv_2410_02032.ComplexityTech
public import Papers.arxiv_2410_02032.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Garrity, Otto Vaughn Osterman, "On
   the Factor Complexity Associated with a Family of Multidimensional Continued Fraction
   Algorithms", arXiv:2410.02032, https://arxiv.org/abs/2410.02032. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Equivalence Classes of TRIP Maps via Conjugacy and Twinning

Formalization of Section 7 and the Appendix of Garrity–Osterman (`arXiv:2410.02032`), proved under
standard Lean axioms.

## Main declarations
* `permLanguage`, `factorComplexity_permLanguage`, `permLanguage_codingLanguage_trip`,
  `permLanguage_inv_codingLanguage_trip`, `counterexample_conjugacy_uninverted` (§7.1).
* `revSubst`, `revLanguage`, `factorComplexity_revLanguage`, `revSubst_tripSubst`,
  `revLanguage_codingLanguage_trip`, `counterexample_twin_rev_swap_L1971` (§7.2, `prop:twin`).
* `tripMap_tripConjugate`, `isFareySeq_tripConjugate_iff`, `tripMap_tripTwin_eq`,
  `isFareySeq_tripTwin_iff`, `isFareySeq_fareySeq_of_linearIndependent` (dynamical transfers).
* `TripTriple`, `tripConjugate`, `tripTwin`, `TripEquiv`, `tripRep21`, `existsUnique_tripRep21`,
  `card_tripEquiv_class`, `sum_card_tripEquiv_classes`, `appendixTable21_eq_conjTwin`,
  `exists_eq_factorComplexity_of_tripEquiv`, `exists_eq_factorComplexity_isFareySeq_of_tripEquiv`,
  `counterexample_appendix_item6_row2_col5` (Appendix).

## Formalization notes
1. §7.1 states that if `L` is `S(ρ, τ₀, τ₁)`-adic, then `ρ(L)` is `S(e, τ₀ ρ, τ₁ ρ)`-adic; this
   holds for `ρ⁻¹(L)` (or `ρ(L)` with `τ_i ρ⁻¹`) and fails for `ρ = (123), τ₀ = τ₁ = e, seq = 0`.
2. §7.2 displays `S₁(σ, τ₀, τ₁) = R(S₀(σ(13), (12)τ₀, (12)τ₁))` without swapping `τ₀, τ₁`;
   `prop:twin` uses `(12)τ₁, (12)τ₀`.
3. Appendix Item 6 (`(e, 132, e)^*`, row 2 col 5) prints `(23, 123, 132)` (in Class 13) for
   `(23, 13, 23)`.
-/

public section

namespace Papers.arxiv_2410_02032

open scoped Matrix

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp

/-! ### 1. Permutation Action and Conjugacy -/
section Conjugacy

/-- Action of `ρ : Equiv.Perm A` on `L : Language A` (`w ∈ permLanguage ρ L ↔ w.map ⇑(ρ⁻¹) ∈ L`).
-/
@[expose] def permLanguage {A : Type*} (ρ : Equiv.Perm A) (L : Language A) : Language A where
  carrier := {w : List A | w.map ⇑(ρ⁻¹) ∈ L}
  factor_closed _ _ _ h := by
    simp only [Set.mem_ofPred_eq, List.map_append] at h; exact L.factor_closed h
theorem permLanguage_def {A : Type*} (ρ : Equiv.Perm A) (L : Language A) :
    (permLanguage ρ L : Set (List A)) = {w : List A | w.map ⇑(ρ⁻¹) ∈ L} := rfl
@[simp, grind =] theorem mem_permLanguage_iff {A : Type*} {ρ : Equiv.Perm A} {L : Language A}
    {w : List A} : w ∈ permLanguage ρ L ↔ w.map ⇑(ρ⁻¹) ∈ L := Iff.rfl
theorem mem_permLanguage_iff_exists {A : Type*} {ρ : Equiv.Perm A} {L : Language A}
    {w : List A} : w ∈ permLanguage ρ L ↔ ∃ v ∈ L, v.map ⇑ρ = w :=
  ⟨fun hw ↦ ⟨w.map ⇑(ρ⁻¹), hw, by simp [List.map_map]⟩,
    fun ⟨_, hv, h⟩ ↦ by subst h; simpa [mem_permLanguage_iff, List.map_map] using hv⟩
@[simp] theorem permLanguage_one {A : Type*} (L : Language A) : permLanguage 1 L = L := by ext; simp
@[simp] theorem permLanguage_mul {A : Type*} (ρ₁ ρ₂ : Equiv.Perm A) (L : Language A) :
    permLanguage (ρ₁ * ρ₂) L = permLanguage ρ₁ (permLanguage ρ₂ L) := by
  ext; simp [mem_permLanguage_iff, mul_inv_rev, List.map_map]
@[simp] theorem permLanguage_inv_permLanguage {A : Type*} (ρ : Equiv.Perm A) (L : Language A) :
    permLanguage (ρ⁻¹) (permLanguage ρ L) = L := by
  rw [← permLanguage_mul, inv_mul_cancel, permLanguage_one]
theorem factorComplexity_permLanguage {A : Type*} (ρ : Equiv.Perm A) (L : Language A) (n : ℕ) :
    factorComplexity (permLanguage ρ L) n = factorComplexity L n := by
  rw [factorComplexity_def, factorComplexity_def]
  have himg : languageOfLength (permLanguage ρ L) n = (·.map ⇑ρ) '' languageOfLength L n := by
    ext w; simp only [mem_languageOfLength_iff, mem_permLanguage_iff_exists, Set.mem_image]
    exact ⟨fun ⟨⟨v, hvL, hv⟩, hl⟩ ↦ ⟨v, ⟨hvL, by simpa [← hv] using hl⟩, hv⟩,
      fun ⟨v, ⟨hvL, hl⟩, hv⟩ ↦ ⟨⟨v, hvL, hv⟩, by simpa [← hv] using hl⟩⟩
  rw [himg, Set.ncard_image_of_injective _ (List.map_injective_iff.mpr ρ.injective)]
theorem permLanguage_isExtendable_iff {A : Type*} (ρ : Equiv.Perm A) (L : Language A) :
    (permLanguage ρ L).IsExtendable ↔ L.IsExtendable := by
  refine ⟨fun ⟨hl, hr⟩ ↦ ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩,
      fun ⟨hl, hr⟩ ↦ ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩⟩
  · obtain ⟨a, ha⟩ := hl (w.map ⇑ρ) (by simpa [List.map_map] using hw)
    exact ⟨ρ⁻¹ a, by simpa [List.map_map] using ha⟩
  · obtain ⟨b, hb⟩ := hr (w.map ⇑ρ) (by simpa [List.map_map] using hw)
    exact ⟨ρ⁻¹ b, by simpa [List.map_map] using hb⟩
  · obtain ⟨a, ha⟩ := hl (w.map ⇑(ρ⁻¹)) hw; exact ⟨ρ a, by simpa [List.map_append] using ha⟩
  · obtain ⟨b, hb⟩ := hr (w.map ⇑(ρ⁻¹)) hw; exact ⟨ρ b, by simpa [List.map_append] using hb⟩
private lemma compSubst_permSubst (σ τ : Equiv.Perm (Fin 3)) :
    compSubst (permSubst σ) (permSubst τ) = permSubst (σ * τ) :=
  funext fun a ↦ by simp [compSubst_apply, permSubst_apply]
private lemma permSubst_one :
    permSubst (1 : Equiv.Perm (Fin 3)) = List.singleton := funext fun _ ↦ rfl
private lemma compSubst_assoc {A : Type*} (σ₁ σ₂ σ₃ : Substitution A) :
    compSubst (compSubst σ₁ σ₂) σ₃ = compSubst σ₁ (compSubst σ₂ σ₃) :=
  funext fun a ↦ by simp only [compSubst_apply, substWord_compSubst]
private lemma compSubst_singleton_left {A : Type*} (σ : Substitution A) :
    compSubst List.singleton σ = σ := funext fun a ↦ by
  change substWord List.singleton (σ a) = σ a
  induction σ a with | nil => rfl | cons _ _ ih => rw [substWord_cons, ih]; rfl
private lemma substWord_permSubst (ρ : Equiv.Perm (Fin 3)) (w : List (Fin 3)) :
    substWord (permSubst ρ) w = w.map ⇑ρ := by
  induction w with | nil => rfl | cons _ _ ih => rw [substWord_cons, permSubst_apply, ih]; rfl
theorem compSubst_permSubst_tripSubst0 (ρ σ τ₀ τ₁ : Equiv.Perm (Fin 3)) :
    compSubst (permSubst ρ) (compSubst (tripSubst0 σ τ₀ τ₁) (permSubst (ρ⁻¹))) =
      tripSubst0 (ρ * σ) (τ₀ * ρ⁻¹) (τ₁ * ρ⁻¹) := by
  rw [tripSubst0_def, tripSubst0_def, ← compSubst_assoc, ← compSubst_assoc, compSubst_permSubst,
    compSubst_assoc, compSubst_assoc, compSubst_permSubst]
theorem compSubst_permSubst_tripSubst1 (ρ σ τ₀ τ₁ : Equiv.Perm (Fin 3)) :
    compSubst (permSubst ρ) (compSubst (tripSubst1 σ τ₀ τ₁) (permSubst (ρ⁻¹))) =
      tripSubst1 (ρ * σ) (τ₀ * ρ⁻¹) (τ₁ * ρ⁻¹) := by
  rw [tripSubst1_def, tripSubst1_def, ← compSubst_assoc, ← compSubst_assoc, compSubst_permSubst,
    compSubst_assoc, compSubst_assoc, compSubst_permSubst]
theorem compSubst_permSubst_tripSubst (ρ σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (i : Fin 2) :
    compSubst (permSubst ρ) (compSubst (tripSubst σ τ₀ τ₁ i) (permSubst (ρ⁻¹))) =
      tripSubst (ρ * σ) (τ₀ * ρ⁻¹) (τ₁ * ρ⁻¹) i := by
  rcases fin2_cases i with rfl | rfl
  exacts [compSubst_permSubst_tripSubst0 ρ σ τ₀ τ₁, compSubst_permSubst_tripSubst1 ρ σ τ₀ τ₁]
theorem codingSubst_permSubst_tripSubst (ρ σ τ₀ τ₁ : Equiv.Perm (Fin 3))
    (seq : ℕ → Fin 2) (n : ℕ) :
    compSubst (permSubst ρ)
        (compSubst (codingSubst (fun m ↦ tripSubst σ τ₀ τ₁ (seq m)) n) (permSubst (ρ⁻¹))) =
      codingSubst (fun m ↦ tripSubst (ρ * σ) (τ₀ * ρ⁻¹) (τ₁ * ρ⁻¹) (seq m)) n := by
  induction n with
  | zero => rw [codingSubst_zero, codingSubst_zero, compSubst_singleton_left, compSubst_permSubst,
      mul_inv_cancel, permSubst_one]
  | succ n ih =>
    rw [codingSubst_succ, codingSubst_succ, ← ih, compSubst_assoc, compSubst_assoc]; congr 1
    rw [← compSubst_permSubst_tripSubst ρ σ τ₀ τ₁ (seq n), compSubst_assoc]; congr 1
    rw [← compSubst_assoc (permSubst (ρ⁻¹)) (permSubst ρ), compSubst_permSubst, inv_mul_cancel,
      permSubst_one, compSubst_singleton_left]
/-- Conjugating `L(S(σ, τ₀, τ₁) ∘ seq)` by `ρ` gives `L(S(ρ * σ, τ₀ * ρ⁻¹, τ₁ * ρ⁻¹) ∘ seq)`. -/
theorem permLanguage_codingLanguage_trip (ρ σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (seq : ℕ → Fin 2) :
    permLanguage ρ (codingLanguage (fun m ↦ tripSubst σ τ₀ τ₁ (seq m))) =
      codingLanguage (fun m ↦ tripSubst (ρ * σ) (τ₀ * ρ⁻¹) (τ₁ * ρ⁻¹) (seq m)) := by
  have hmap : ∀ n c, (codingSubst (fun m ↦ tripSubst σ τ₀ τ₁ (seq m)) n c).map ⇑ρ =
      codingSubst (fun m ↦ tripSubst (ρ * σ) (τ₀ * ρ⁻¹) (τ₁ * ρ⁻¹) (seq m)) n (ρ c) := fun n c ↦ by
    have hsub := congrFun (codingSubst_permSubst_tripSubst ρ σ τ₀ τ₁ seq n) (ρ c)
    rw [compSubst_apply, compSubst_apply, permSubst_apply, substWord_singleton,
      show ρ⁻¹ (ρ c) = c by simp, substWord_permSubst] at hsub; exact hsub
  ext w; rw [mem_permLanguage_iff, mem_codingLanguage_iff, mem_codingLanguage_iff]
  constructor <;> rintro ⟨n, c, hc⟩
  · exact ⟨n, ρ c, by rw [← hmap n c]; simpa [List.map_map] using hc.map ⇑ρ⟩
  · refine ⟨n, ρ⁻¹ c, ?_⟩
    have hm := congrArg (List.map ⇑(ρ⁻¹)) (hmap n (ρ⁻¹ c))
    rw [List.map_map, show (⇑(ρ⁻¹) ∘ ⇑ρ) = id from funext fun x ↦ by simp, List.map_id,
      show ρ (ρ⁻¹ c) = c by simp] at hm; exact hm ▸ hc.map ⇑(ρ⁻¹)
/-- Repaired conjugacy proposition (§7.1): `ρ⁻¹(L)` is `S(e, τ₀ * ρ, τ₁ * ρ)`-adic. -/
theorem permLanguage_inv_codingLanguage_trip (ρ τ₀ τ₁ : Equiv.Perm (Fin 3)) (seq : ℕ → Fin 2) :
    permLanguage (ρ⁻¹) (codingLanguage (fun m ↦ tripSubst ρ τ₀ τ₁ (seq m))) =
      codingLanguage (fun m ↦ tripSubst 1 (τ₀ * ρ) (τ₁ * ρ) (seq m)) := by
  simpa using permLanguage_codingLanguage_trip (ρ⁻¹) ρ τ₀ τ₁ seq
theorem permLanguage_codingLanguage_trip_of_one (ρ τ₀ τ₁ : Equiv.Perm (Fin 3)) (seq : ℕ → Fin 2) :
    permLanguage ρ (codingLanguage (fun m ↦ tripSubst 1 τ₀ τ₁ (seq m))) =
      codingLanguage (fun m ↦ tripSubst ρ (τ₀ * ρ⁻¹) (τ₁ * ρ⁻¹) (seq m)) := by
  simpa using permLanguage_codingLanguage_trip ρ 1 τ₀ τ₁ seq
theorem wordLanguage_comp_perm {A : Type*} (ρ : Equiv.Perm A) (u : ℕ → A) :
    wordLanguage (fun n ↦ ρ (u n)) = permLanguage ρ (wordLanguage u) := by
  ext w; rw [mem_wordLanguage_iff, mem_permLanguage_iff, mem_wordLanguage_iff]
  constructor <;> rintro ⟨i, hi⟩ <;> refine ⟨i, ?_⟩
  · rw [← hi, List.length_map]; simp [InfiniteWord.infSlice_def, Function.comp_def]
  · have hmap := congrArg (·.map ⇑ρ) hi; rw [List.map_map, List.length_map] at hmap
    simpa [InfiniteWord.infSlice_def, Function.comp_def] using hmap
theorem hasCodingSeq_comp_tripSubst (ρ σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (seq : ℕ → Fin 2)
    {u : InfWord3} (hu : HasCodingSeq u (fun m ↦ tripSubst σ τ₀ τ₁ (seq m))) :
    HasCodingSeq (fun n ↦ ρ (u n)) (fun m ↦ tripSubst (ρ * σ) (τ₀ * ρ⁻¹) (τ₁ * ρ⁻¹) (seq m)) := by
  refine ⟨fun m ↦ tripSubst_nonErasing _ _ _ _, ?_⟩
  rcases hu with ⟨hnon, w, hw0, hwm⟩
  refine ⟨fun m n ↦ ρ (w m n), funext (fun n ↦ by simp [hw0]), fun m ↦ ?_⟩
  have hperm : ∀ (τ : Equiv.Perm (Fin 3)) (y : InfWord3),
      (fun n ↦ τ (y n)) = substInfWord (permSubst τ) y := fun τ y ↦ funext fun n ↦ by
    have hl : n < (substWord (permSubst τ) (List.infSlice y 0 (n + 1))).length := by
      rw [substWord_permSubst, List.length_map, List.length_infSlice]; omega
    rw [substInfWord_apply, dite_eq_left_of_eq_true (eq_true hl)]
    simp only [substWord_permSubst, List.getElem_map, List.getElem_infSlice, Nat.zero_add]
  have hnp : ∀ τ : Equiv.Perm (Fin 3), NonErasing (permSubst τ) := fun τ a ↦ by
    simp [permSubst_apply]
  have hsub : compSubst (permSubst ρ) (tripSubst σ τ₀ τ₁ (seq m)) =
      compSubst (tripSubst (ρ * σ) (τ₀ * ρ⁻¹) (τ₁ * ρ⁻¹) (seq m)) (permSubst ρ) := by
    rw [← compSubst_permSubst_tripSubst ρ σ τ₀ τ₁ (seq m), compSubst_assoc]; congr 1
    funext a; simp [compSubst_apply, permSubst_apply]
  dsimp only; rw [hperm ρ (w m), hperm ρ (w (m + 1)), hwm m, ← substInfWord_comp (hnp ρ) (hnon m),
    ← substInfWord_comp (fun a ↦ tripSubst_nonErasing _ _ _ _ a) (hnp ρ), hsub]
private lemma two_infix_append {α : Type*} {a b : α} {xs ys : List α} (h : [a, b] <:+: xs ++ ys) :
    [a, b] <:+: xs ∨ [a, b] <:+: ys ∨ (xs.getLast? = some a ∧ ys.head? = some b) := by
  induction xs with | nil => exact Or.inr (Or.inl h) | cons x xs ih =>
    rcases h with ⟨p, q, hpq⟩; cases p with
    | nil => simp only [List.nil_append] at hpq; cases xs with
      | nil => cases ys with | nil => simp at hpq | cons _ _ =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hpq
        exact Or.inr (Or.inr ⟨by simp [hpq.1], by simp [hpq.2.1]⟩)
      | cons _ xs' => simp only [List.cons_append, List.cons.injEq] at hpq
                      exact Or.inl ⟨[], xs', by simp [hpq.1, hpq.2.1]⟩
    | cons _ zs => simp only [List.cons_append, List.cons.injEq] at hpq
                   rcases ih ⟨zs, q, hpq.2⟩ with h1 | h2 | ⟨hl, hh⟩
                   exacts [Or.inl (h1.trans ⟨[x], [], by simp⟩), Or.inr (Or.inl h2),
                     Or.inr (Or.inr ⟨by cases xs <;> simp_all, hh⟩)]
private lemma not_mem_pair_of_codingSubst {σ : ℕ → Substitution (Fin 3)} {a b : Fin 3}
    (h1 : ∀ x : Fin 3, ¬ [a, b] <:+: σ 0 x)
    (h2 : ∀ x y : Fin 3, (σ 0 x).getLast? = some a → (σ 0 y).head? ≠ some b)
    (hne : NonErasing (σ 0)) (n : ℕ) (c : Fin 3) : ¬ [a, b] <:+: codingSubst σ n c := by
  have hsub : ∀ v : List (Fin 3), ¬ [a, b] <:+: substWord (σ 0) v ∧
      ((substWord (σ 0) v).head? = some b → ∃ y, (σ 0 y).head? = some b) := fun v ↦ by
    induction v with | nil => simp | cons x _ ih =>
      rw [substWord_cons]; refine ⟨fun h ↦ ?_, fun hh ↦ ?_⟩
      · rcases two_infix_append h with hx | hxs | ⟨hl, hh⟩
        exacts [h1 x hx, ih.1 hxs, let ⟨y, hy⟩ := ih.2 hh; h2 x y hl hy]
      · rw [List.head?_append_of_ne_nil _ (hne x)] at hh; exact ⟨x, hh⟩
  cases n with
  | zero => intro h; have hlen := h.length_le; change 2 ≤ ([c] : List (Fin 3)).length at hlen
            simp at hlen
  | succ n =>
    have hcomp : ∀ (k : ℕ) (σ' : ℕ → Substitution (Fin 3)),
        codingSubst σ' (k + 1) = compSubst (σ' 0) (codingSubst (fun m ↦ σ' (m + 1)) k) := by
      intro k; induction k with
      | zero => intro σ'; rw [codingSubst_succ, codingSubst_zero, compSubst_singleton_left]
                funext d; rw [compSubst_apply, codingSubst_zero]
                exact (substWord_singleton (σ' 0) d).symm
      | succ k ih => intro σ'; rw [codingSubst_succ, ih, codingSubst_succ, compSubst_assoc]
    rw [hcomp n σ, compSubst_apply]; exact (hsub _).1
/-- Counterexample refuting the uninverted conjugacy statement in Section 7.1 (`L1945`). -/
theorem counterexample_conjugacy_uninverted :
    let L := codingLanguage (fun _ : ℕ ↦ tripSubst perm123 1 1 0)
    ([0, 0] ∈ permLanguage perm123 L ∧ [1, 2] ∈ permLanguage perm123 L) ∧
      ∀ seq' : ℕ → Fin 2,
        permLanguage perm123 L ≠
          codingLanguage (fun m ↦ tripSubst 1 (1 * perm123) (1 * perm123) (seq' m)) := by
  intro L
  have hs0 : tripSubst perm123 1 1 0 = ![[2], [0], [1, 0]] :=
    funext fun a ↦ by fin_cases a <;> decide
  have hs1 : tripSubst 1 (1 * perm123) (1 * perm123) 0 = ![[2], [0, 2], [1]] :=
    funext fun a ↦ by fin_cases a <;> decide
  have hs2 : tripSubst 1 (1 * perm123) (1 * perm123) 1 = ![[1], [0, 2], [0]] :=
    funext fun a ↦ by fin_cases a <;> decide
  have hf : ∀ k, (fun _ : ℕ ↦ tripSubst perm123 1 1 0) k = ![[2], [0], [1, 0]] := fun _ ↦ hs0
  have h00 : [0, 0] ∈ permLanguage perm123 L := (mem_permLanguage_iff_exists).2 ⟨[2, 2], ⟨5, 2, by
    rw [show codingSubst (fun _ : ℕ ↦ tripSubst perm123 1 1 0) 5 2 = [0, 2, 2, 1, 0] by
      rw [funext hf]; rfl]; exact ⟨[0], [1, 0], by simp⟩⟩, by decide⟩
  have h12 : [1, 2] ∈ permLanguage perm123 L := (mem_permLanguage_iff_exists).2 ⟨[0, 1], ⟨6, 2, by
    rw [show codingSubst (fun _ : ℕ ↦ tripSubst perm123 1 1 0) 6 2 = [2, 1, 0, 1, 0, 0, 2] by
      rw [funext hf]; rfl]; exact ⟨[2, 1], [0, 0, 2], by simp⟩⟩, by decide⟩
  refine ⟨⟨h00, h12⟩, fun seq' heq ↦ ?_⟩
  rcases fin2_cases (seq' 0) with h0 | h0
  · obtain ⟨n, c, hc⟩ := (mem_codingLanguage_iff _ _).1 (heq ▸ h00)
    exact not_mem_pair_of_codingSubst
      (σ := fun m ↦ tripSubst 1 (1 * perm123) (1 * perm123) (seq' m)) (a := 0) (b := 0)
      (fun x ↦ by rw [h0, hs1]; fin_cases x <;> decide)
      (fun x y ↦ by rw [h0, hs1]; fin_cases x <;> fin_cases y <;> decide)
      (tripSubst_nonErasing _ _ _ _) n c hc
  · obtain ⟨n, c, hc⟩ := (mem_codingLanguage_iff _ _).1 (heq ▸ h12)
    exact not_mem_pair_of_codingSubst
      (σ := fun m ↦ tripSubst 1 (1 * perm123) (1 * perm123) (seq' m)) (a := 1) (b := 2)
      (fun x ↦ by rw [h0, hs2]; fin_cases x <;> decide)
      (fun x y ↦ by rw [h0, hs2]; fin_cases x <;> fin_cases y <;> decide)
      (tripSubst_nonErasing _ _ _ _) n c hc

end Conjugacy

/-! ### 2. Reversal and Twinning -/
section ReversalTwinning

/-- Reversal `R(σ)` of a substitution `σ`, defined by `(R(σ))(a) = (σ a).reverse`. -/
@[expose] def revSubst {A : Type*} (σ : Substitution A) : Substitution A := fun a ↦ (σ a).reverse
theorem revSubst_def {A : Type*} (σ : Substitution A) : revSubst σ = fun a ↦ (σ a).reverse := rfl
@[simp, grind =] theorem revSubst_apply {A : Type*} (σ : Substitution A) (a : A) :
    revSubst σ a = (σ a).reverse := rfl
@[simp] theorem revSubst_revSubst {A : Type*} (σ : Substitution A) :
    revSubst (revSubst σ) = σ := by funext a; simp
theorem revSubst_nonErasing_iff {A : Type*} (σ : Substitution A) :
    NonErasing (revSubst σ) ↔ NonErasing σ := by simp [nonErasing_iff, revSubst_apply]
theorem substWord_revSubst {A : Type*} (σ : Substitution A) (w : List A) :
    substWord (revSubst σ) w = (substWord σ w.reverse).reverse := by
  induction w with | nil => rfl | cons a w ih =>
    rw [substWord_cons, revSubst_apply, List.reverse_cons, substWord_append, ih,
      substWord_singleton]; simp
theorem compSubst_revSubst {A : Type*} (σ τ : Substitution A) :
    compSubst (revSubst σ) (revSubst τ) = revSubst (compSubst σ τ) := by
  funext a; rw [compSubst_apply, revSubst_apply, revSubst_apply, compSubst_apply,
    substWord_revSubst, List.reverse_reverse]
theorem codingSubst_revSubst {A : Type*} (σ : ℕ → Substitution A) (n : ℕ) :
    codingSubst (fun m ↦ revSubst (σ m)) n = revSubst (codingSubst σ n) := by
  induction n with | zero => funext a; rfl | succ n ih => simp [ih, compSubst_revSubst]
/-- Reversal `R(L) = {w.reverse | w ∈ L}` of a factorial language `L : Language A`. -/
@[expose] def revLanguage {A : Type*} (L : Language A) : Language A where
  carrier := {w : List A | w.reverse ∈ L}
  factor_closed _ _ _ h := by
    simp only [Set.mem_ofPred_eq, List.reverse_append] at h
    exact L.factor_closed (by simpa [List.append_assoc] using h)
theorem revLanguage_def {A : Type*} (L : Language A) :
    (revLanguage L : Set (List A)) = {w : List A | w.reverse ∈ L} := rfl
@[simp, grind =] theorem mem_revLanguage_iff {A : Type*} {L : Language A} {w : List A} :
    w ∈ revLanguage L ↔ w.reverse ∈ L := Iff.rfl
@[simp] theorem revLanguage_revLanguage {A : Type*} (L : Language A) :
    revLanguage (revLanguage L) = L := by ext; simp
theorem factorComplexity_revLanguage {A : Type*} (L : Language A) (n : ℕ) :
    factorComplexity (revLanguage L) n = factorComplexity L n := by
  rw [factorComplexity_def, factorComplexity_def]
  have himg : languageOfLength (revLanguage L) n = List.reverse '' languageOfLength L n := by
    ext w; simp only [mem_languageOfLength_iff, mem_revLanguage_iff, Set.mem_image]
    exact ⟨fun ⟨hwL, hl⟩ ↦ ⟨w.reverse, ⟨hwL, by simpa using hl⟩, by simp⟩,
      fun ⟨_, ⟨hvL, hl⟩, hv⟩ ↦ ⟨by simpa [← hv] using hvL, by simpa [← hv] using hl⟩⟩
  rw [himg, Set.ncard_image_of_injective _ List.reverse_injective]
theorem revLanguage_isExtendable_iff {A : Type*} (L : Language A) :
    (revLanguage L).IsExtendable ↔ L.IsExtendable := by
  refine ⟨fun ⟨hl, hr⟩ ↦ ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩,
      fun ⟨hl, hr⟩ ↦ ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩⟩
  · obtain ⟨b, hb⟩ := hr w.reverse (by simpa using hw); exact ⟨b, by simpa using hb⟩
  · obtain ⟨a, ha⟩ := hl w.reverse (by simpa using hw); exact ⟨a, by simpa using ha⟩
  · obtain ⟨b, hb⟩ := hr w.reverse hw; exact ⟨b, by simpa [mem_revLanguage_iff] using hb⟩
  · obtain ⟨a, ha⟩ := hl w.reverse hw; exact ⟨a, by simpa [mem_revLanguage_iff] using ha⟩
theorem revLanguage_codingLanguage (σ : ℕ → Substitution (Fin 3)) :
    revLanguage (codingLanguage σ) = codingLanguage (fun m ↦ revSubst (σ m)) := by
  ext w; rw [mem_revLanguage_iff, mem_codingLanguage_iff, mem_codingLanguage_iff]
  constructor <;> rintro ⟨n, c, hc⟩ <;> refine ⟨n, c, ?_⟩
  · simpa [codingSubst_revSubst, revSubst_apply] using hc.reverse
  · have hc' := hc.reverse; simpa [codingSubst_revSubst, revSubst_apply] using hc'
theorem revSubst_tripSubst0 (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) :
    revSubst (tripSubst0 σ τ₀ τ₁) = tripSubst1 (σ * perm13) (perm12 * τ₁) (perm12 * τ₀) := by
  funext a; simp only [revSubst_apply, tripSubst0_apply, tripSubst1_apply, compSubst_apply,
    permSubst_apply, substWord_singleton, Equiv.Perm.mul_apply]
  rcases fin3_cases (τ₀ a) with hb | hb | hb <;> rw [hb] <;>
    simp [perm12_def, perm13_def, Equiv.swap_apply_def]
theorem revSubst_tripSubst1 (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) :
    revSubst (tripSubst1 σ τ₀ τ₁) = tripSubst0 (σ * perm13) (perm12 * τ₁) (perm12 * τ₀) := by
  funext a; simp only [revSubst_apply, tripSubst0_apply, tripSubst1_apply, compSubst_apply,
    permSubst_apply, substWord_singleton, Equiv.Perm.mul_apply]
  rcases fin3_cases (τ₁ a) with hb | hb | hb <;> rw [hb] <;>
    simp [perm12_def, perm13_def, Equiv.swap_apply_def]
theorem revSubst_tripSubst (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (i : Fin 2) :
    revSubst (tripSubst σ τ₀ τ₁ i) =
      tripSubst (σ * perm13) (perm12 * τ₁) (perm12 * τ₀) (1 - i) := by
  fin_cases i <;> simp [revSubst_tripSubst0, revSubst_tripSubst1]
/-- Twinning proposition (`prop:twin`): `R(L)` for an `S(σ, τ₀, τ₁)`-adic language with coding
sequence `{i_n}` is `S(σ * (13), (12) * τ₁, (12) * τ₀)`-adic with sequence `{1 - i_n}`. -/
theorem revLanguage_codingLanguage_trip (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (seq : ℕ → Fin 2) :
    revLanguage (codingLanguage (fun m ↦ tripSubst σ τ₀ τ₁ (seq m))) =
      codingLanguage (fun m ↦ tripSubst (σ * perm13) (perm12 * τ₁) (perm12 * τ₀) (1 - seq m)) := by
  rw [revLanguage_codingLanguage]; congr 1; funext m; exact revSubst_tripSubst σ τ₀ τ₁ (seq m)
/-- Counterexample for the unswapped `(τ₀, τ₁)` display in §7.2 (`L1971`) before `prop:twin`. -/
theorem counterexample_twin_rev_swap_L1971 :
    tripSubst1 1 1 perm12 ≠ revSubst (tripSubst0 (1 * perm13) (perm12 * 1) (perm12 * perm12)) := by
  intro h; have h0 := congrFun h 0; revert h0; decide

end ReversalTwinning

/-! ### 3. Dynamical Transfers under Conjugacy and Twinning -/
section DynamicalTransfers

private def fm0InvQ : Matrix (Fin 3) (Fin 3) ℚ := !![0, 1, 0; -1, 0, 1; 1, 0, 0]
private def fm1InvQ : Matrix (Fin 3) (Fin 3) ℚ := !![1, 0, -1; 0, 1, 0; 0, 0, 1]
private def fm0Q : Matrix (Fin 3) (Fin 3) ℚ := !![0, 0, 1; 1, 0, 0; 0, 1, 1]
private def fm1Q : Matrix (Fin 3) (Fin 3) ℚ := !![1, 0, 1; 0, 1, 0; 0, 0, 1]
private lemma fm0_rat_mul : fm0InvQ * fm0Q = 1 ∧ fm0Q * fm0InvQ = 1 := by
  refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, fm0InvQ, fm0Q]
private lemma fm1_rat_mul : fm1InvQ * fm1Q = 1 ∧ fm1Q * fm1InvQ = 1 := by
  refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, fm1InvQ, fm1Q]
private lemma map_rat_mul (A B : Matrix (Fin 3) (Fin 3) ℚ) :
    (A * B).map (Rat.cast : ℚ → ℝ) = A.map (Rat.cast : ℚ → ℝ) * B.map (Rat.cast : ℚ → ℝ) := by
  ext i j; simp [Matrix.mul_apply, Rat.cast_sum, Rat.cast_mul]
private lemma fm0_inv_pair : fareyMatrix0 * fm0InvQ.map (Rat.cast : ℚ → ℝ) = 1 ∧
    fm0InvQ.map (Rat.cast : ℚ → ℝ) * fareyMatrix0 = 1 := by
  have h0 : fareyMatrix0 = fm0Q.map (Rat.cast : ℚ → ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [fm0Q]
  rw [h0, ← map_rat_mul, ← map_rat_mul, fm0_rat_mul.2, fm0_rat_mul.1]; simp
private lemma fm1_inv_pair : fareyMatrix1 * fm1InvQ.map (Rat.cast : ℚ → ℝ) = 1 ∧
    fm1InvQ.map (Rat.cast : ℚ → ℝ) * fareyMatrix1 = 1 := by
  have h1 : fareyMatrix1 = fm1Q.map (Rat.cast : ℚ → ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [fm1Q]
  rw [h1, ← map_rat_mul, ← map_rat_mul, fm1_rat_mul.2, fm1_rat_mul.1]; simp
private lemma permMatrix_farey_perm12 :
    permMatrix perm13 * fareyMatrix0 * permMatrix perm12 = fareyMatrix1 ∧
      permMatrix perm13 * fareyMatrix1 * permMatrix perm12 = fareyMatrix0 := by
  refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, permMatrix_apply, perm12_def, perm13_def,
      Equiv.swap_apply_def]
private lemma perm_sandwich_inv (σ τ : Equiv.Perm (Fin 3)) {F F_inv : Matrix (Fin 3) (Fin 3) ℝ}
    (h1 : F * F_inv = 1) (h2 : F_inv * F = 1) :
    (permMatrix σ * F * permMatrix τ) * (permMatrix (τ⁻¹) * F_inv * permMatrix (σ⁻¹)) = 1 ∧
      (permMatrix (τ⁻¹) * F_inv * permMatrix (σ⁻¹)) * (permMatrix σ * F * permMatrix τ) = 1 := by
  refine ⟨?_, ?_⟩ <;> simp only [Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc (permMatrix τ), ← permMatrix_mul, mul_inv_cancel, permMatrix_one,
      Matrix.one_mul, ← Matrix.mul_assoc F, h1, Matrix.one_mul, ← permMatrix_mul, mul_inv_cancel,
      permMatrix_one]
  · rw [← Matrix.mul_assoc (permMatrix (σ⁻¹)), ← permMatrix_mul, inv_mul_cancel, permMatrix_one,
      Matrix.one_mul, ← Matrix.mul_assoc F_inv, h2, Matrix.one_mul, ← permMatrix_mul,
      inv_mul_cancel, permMatrix_one]
private lemma tripMatrix0_inv (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) : (tripMatrix0 σ τ₀ τ₁)⁻¹ =
    permMatrix (τ₀⁻¹) * fm0InvQ.map (Rat.cast : ℚ → ℝ) * permMatrix (σ⁻¹) :=
  Matrix.inv_eq_right_inv (perm_sandwich_inv σ τ₀ fm0_inv_pair.1 fm0_inv_pair.2).1
private lemma tripMatrix1_inv (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) : (tripMatrix1 σ τ₀ τ₁)⁻¹ =
    permMatrix (τ₁⁻¹) * fm1InvQ.map (Rat.cast : ℚ → ℝ) * permMatrix (σ⁻¹) :=
  Matrix.inv_eq_right_inv (perm_sandwich_inv σ τ₁ fm1_inv_pair.1 fm1_inv_pair.2).1
theorem tripMatrix_tripConjugate (ρ σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (i : Fin 2) :
    tripMatrix (ρ * σ) (τ₀ * ρ⁻¹) (τ₁ * ρ⁻¹) i =
      permMatrix ρ * tripMatrix σ τ₀ τ₁ i * permMatrix (ρ⁻¹) := by
  fin_cases i <;> simp [tripMatrix0_def, tripMatrix1_def, permMatrix_mul, Matrix.mul_assoc]
theorem tripMatrix_tripTwin (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (i : Fin 2) :
    tripMatrix (σ * perm13) (perm12 * τ₁) (perm12 * τ₀) (1 - i) = tripMatrix σ τ₀ τ₁ i := by
  rcases fin2_cases i with rfl | rfl
  · simp only [sub_zero, tripMatrix_one, tripMatrix_zero, tripMatrix1_def, tripMatrix0_def,
      permMatrix_mul]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (permMatrix perm13),
      ← Matrix.mul_assoc (permMatrix perm13 * fareyMatrix1), permMatrix_farey_perm12.2,
      Matrix.mul_assoc]
  · simp only [sub_self, tripMatrix_zero, tripMatrix_one, tripMatrix0_def, tripMatrix1_def,
      permMatrix_mul]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (permMatrix perm13),
      ← Matrix.mul_assoc (permMatrix perm13 * fareyMatrix0), permMatrix_farey_perm12.1,
      Matrix.mul_assoc]
private lemma permMatrix_mulVec_cancel (ρ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) :
    permMatrix ρ *ᵥ (permMatrix (ρ⁻¹) *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, ← permMatrix_mul, mul_inv_cancel, permMatrix_one, Matrix.one_mulVec]
private lemma permMatrix_inv_mulVec_cancel (ρ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) :
    permMatrix (ρ⁻¹) *ᵥ (permMatrix ρ *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, ← permMatrix_mul, inv_mul_cancel, permMatrix_one, Matrix.one_mulVec]
private lemma mem_coneOfMatrix_perm_iff (ρ : Equiv.Perm (Fin 3)) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (τ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) :
    x ∈ coneOfMatrix (permMatrix ρ * M * permMatrix τ) ↔
      permMatrix (ρ⁻¹) *ᵥ x ∈ coneOfMatrix M := by
  refine ⟨fun ⟨a, ha, h⟩ ↦ ⟨permMatrix τ *ᵥ a, fun j ↦ by rw [permMatrix_mulVec]; exact ha _, ?_⟩,
    fun ⟨a, ha, h⟩ ↦ ⟨permMatrix (τ⁻¹) *ᵥ a, fun j ↦ by rw [permMatrix_mulVec]; exact ha _, ?_⟩⟩
  · subst h; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      ← Matrix.mul_assoc (permMatrix (ρ⁻¹)), ← permMatrix_mul, inv_mul_cancel, permMatrix_one,
      Matrix.one_mul]
  · rw [← permMatrix_mulVec_cancel ρ x, h, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc (permMatrix ρ * M), ← permMatrix_mul, mul_inv_cancel, permMatrix_one,
      Matrix.mul_one]
theorem mem_tripCone0_tripConjugate (ρ σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) :
    x ∈ tripCone0 (ρ * σ) (τ₀ * ρ⁻¹) (τ₁ * ρ⁻¹) ↔ permMatrix (ρ⁻¹) *ᵥ x ∈ tripCone0 σ τ₀ τ₁ := by
  simpa [tripCone0_def, tripMatrix0_def, permMatrix_mul, Matrix.mul_assoc] using
    mem_coneOfMatrix_perm_iff ρ (tripMatrix0 σ τ₀ τ₁) (ρ⁻¹) x
theorem mem_tripCone1_tripConjugate (ρ σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) :
    x ∈ tripCone1 (ρ * σ) (τ₀ * ρ⁻¹) (τ₁ * ρ⁻¹) ↔ permMatrix (ρ⁻¹) *ᵥ x ∈ tripCone1 σ τ₀ τ₁ := by
  simpa [tripCone1_def, tripMatrix1_def, permMatrix_mul, Matrix.mul_assoc] using
    mem_coneOfMatrix_perm_iff ρ (tripMatrix1 σ τ₀ τ₁) (ρ⁻¹) x
theorem tripCone0_tripTwin (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) :
    tripCone0 (σ * perm13) (perm12 * τ₁) (perm12 * τ₀) = tripCone1 σ τ₀ τ₁ := by
  simpa [tripCone0_def, tripCone1_def] using congrArg coneOfMatrix (tripMatrix_tripTwin σ τ₀ τ₁ 1)
theorem tripCone1_tripTwin (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) :
    tripCone1 (σ * perm13) (perm12 * τ₁) (perm12 * τ₀) = tripCone0 σ τ₀ τ₁ := by
  simpa [tripCone1_def, tripCone0_def] using congrArg coneOfMatrix (tripMatrix_tripTwin σ τ₀ τ₁ 0)
private lemma sum_permMatrix_mulVec (ρ : Equiv.Perm (Fin 3)) (y : Fin 3 → ℝ) :
    ∑ j : Fin 3, (permMatrix ρ *ᵥ y) j = ∑ j : Fin 3, y j := by
  simp_rw [permMatrix_mulVec]; exact Equiv.sum_comp ρ⁻¹ y
theorem permMatrix_mulVec_mem_projectiveTriangle_iff (ρ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) :
    permMatrix ρ *ᵥ x ∈ projectiveTriangle ↔ x ∈ projectiveTriangle := by
  simp only [mem_projectiveTriangle_iff, permMatrix_mulVec]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ by simpa using h1 (ρ j), (Equiv.sum_comp ρ⁻¹ x) ▸ h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ h1 _, (Equiv.sum_comp ρ⁻¹ x).trans h2⟩⟩
theorem tripMap_tripConjugate_step (ρ σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) :
    tripMap (ρ * σ) (τ₀ * ρ⁻¹) (τ₁ * ρ⁻¹) (permMatrix ρ *ᵥ x) =
      permMatrix ρ *ᵥ tripMap σ τ₀ τ₁ x := by
  have hy : tripConeMap (ρ * σ) (τ₀ * ρ⁻¹) (τ₁ * ρ⁻¹) (permMatrix ρ *ᵥ x) =
      permMatrix ρ *ᵥ tripConeMap σ τ₀ τ₁ x := by
    have hmem : permMatrix ρ *ᵥ x ∈ tripCone0 (ρ * σ) (τ₀ * ρ⁻¹) (τ₁ * ρ⁻¹) ↔
        x ∈ tripCone0 σ τ₀ τ₁ := by rw [mem_tripCone0_tripConjugate, permMatrix_inv_mulVec_cancel]
    rw [tripConeMap_apply, tripConeMap_apply, hmem]; split_ifs
    · rw [show (tripMatrix0 (ρ * σ) (τ₀ * ρ⁻¹) (τ₁ * ρ⁻¹))⁻¹ =
          permMatrix ρ * (tripMatrix0 σ τ₀ τ₁)⁻¹ * permMatrix (ρ⁻¹) by
        simp only [tripMatrix0_inv, mul_inv_rev, inv_inv, permMatrix_mul, Matrix.mul_assoc],
        Matrix.mulVec_mulVec, Matrix.mul_assoc, ← permMatrix_mul (ρ⁻¹) ρ, inv_mul_cancel,
        permMatrix_one, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    · rw [show (tripMatrix1 (ρ * σ) (τ₀ * ρ⁻¹) (τ₁ * ρ⁻¹))⁻¹ =
          permMatrix ρ * (tripMatrix1 σ τ₀ τ₁)⁻¹ * permMatrix (ρ⁻¹) by
        simp only [tripMatrix1_inv, mul_inv_rev, inv_inv, permMatrix_mul, Matrix.mul_assoc],
        Matrix.mulVec_mulVec, Matrix.mul_assoc, ← permMatrix_mul (ρ⁻¹) ρ, inv_mul_cancel,
        permMatrix_one, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  rw [tripMap_apply, tripMap_apply]; dsimp only; rw [hy, sum_permMatrix_mulVec]
  ext i; simp only [Pi.smul_apply, smul_eq_mul, permMatrix_mulVec]
theorem tripMap_tripConjugate (ρ σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (n : ℕ) (x : Fin 3 → ℝ) :
    (tripMap (ρ * σ) (τ₀ * ρ⁻¹) (τ₁ * ρ⁻¹))^[n] (permMatrix ρ *ᵥ x) =
      permMatrix ρ *ᵥ ((tripMap σ τ₀ τ₁)^[n] x) := by
  induction n generalizing x with | zero => rfl | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, tripMap_tripConjugate_step, ih]
theorem tripCylinderTriangle_tripConjugate (ρ σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (w : List (Fin 2)) :
    tripCylinderTriangle (ρ * σ) (τ₀ * ρ⁻¹) (τ₁ * ρ⁻¹) w =
      (fun z ↦ permMatrix ρ *ᵥ z) '' tripCylinderTriangle σ τ₀ τ₁ w := by
  have hmat : tripCylinderMatrix (ρ * σ) (τ₀ * ρ⁻¹) (τ₁ * ρ⁻¹) w =
      permMatrix ρ * tripCylinderMatrix σ τ₀ τ₁ w * permMatrix (ρ⁻¹) := by
    induction w with
    | nil => simp [← permMatrix_mul, mul_inv_cancel, permMatrix_one]
    | cons b bs ih =>
      simp only [tripCylinderMatrix_def, List.map_cons, List.prod_cons] at ih ⊢
      rw [tripMatrix_tripConjugate, ih]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (permMatrix ρ⁻¹), ← permMatrix_mul, inv_mul_cancel, permMatrix_one,
        Matrix.one_mul]
  ext y; rw [mem_tripCylinderTriangle_iff, mem_tripCylinderCone_iff, Set.mem_image]; constructor
  · rintro ⟨hc, htri⟩
    refine ⟨permMatrix (ρ⁻¹) *ᵥ y, ⟨?_, (permMatrix_mulVec_mem_projectiveTriangle_iff _ _).2 htri⟩,
      permMatrix_mulVec_cancel ρ y⟩
    rwa [mem_tripCylinderCone_iff, ← mem_coneOfMatrix_perm_iff ρ _ (ρ⁻¹), ← hmat]
  · rintro ⟨z, ⟨hc, htri⟩, rfl⟩
    refine ⟨?_, (permMatrix_mulVec_mem_projectiveTriangle_iff ρ z).2 htri⟩
    rwa [hmat, mem_coneOfMatrix_perm_iff ρ _ (ρ⁻¹), permMatrix_inv_mulVec_cancel]
theorem isFareySeq_tripConjugate_iff (ρ σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ)
    (seq : ℕ → Fin 2) : IsFareySeq (ρ * σ) (τ₀ * ρ⁻¹) (τ₁ * ρ⁻¹) (permMatrix ρ *ᵥ x) seq ↔
      IsFareySeq σ τ₀ τ₁ x seq := by
  simp only [isFareySeq_iff, tripMap_tripConjugate, tripCylinderCone_def, tripCylinderMatrix_def,
    List.map_singleton, List.prod_singleton, tripMatrix_tripConjugate, mem_coneOfMatrix_perm_iff,
    permMatrix_inv_mulVec_cancel]
theorem projectiveTriangle_subset_union_tripCone (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) {x : Fin 3 → ℝ}
    (hx : x ∈ projectiveTriangle) : x ∈ tripCone0 σ τ₀ τ₁ ∨ x ∈ tripCone1 σ τ₀ τ₁ := by
  have hx' := (permMatrix_mulVec_mem_projectiveTriangle_iff (σ⁻¹) x).2 hx
  rcases le_total ((permMatrix (σ⁻¹) *ᵥ x) 0) ((permMatrix (σ⁻¹) *ᵥ x) 2) with hle | hle
  · left; have h0 := ((mem_tripSubtriangle0_eee _).2 ⟨hx', hle⟩).1
    rw [tripCone0_def, tripMatrix0_def, permMatrix_one, Matrix.one_mul, Matrix.mul_one] at h0
    rwa [tripCone0_def, tripMatrix0_def, mem_coneOfMatrix_perm_iff σ]
  · right; have h1 := ((mem_tripSubtriangle1_eee _).2 ⟨hx', hle⟩).1
    rw [tripCone1_def, tripMatrix1_def, permMatrix_one, Matrix.one_mul, Matrix.mul_one] at h1
    rwa [tripCone1_def, tripMatrix1_def, mem_coneOfMatrix_perm_iff σ]
theorem tripMap_mem_projectiveTriangle (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) {x : Fin 3 → ℝ}
    (hx : x ∈ projectiveTriangle) : tripMap σ τ₀ τ₁ x ∈ projectiveTriangle := by
  have hx_ne : x ≠ 0 := fun h0 ↦ by have hsum := hx.2; simp [h0] at hsum
  have cone_mem : ∀ {M M_inv : Matrix (Fin 3) (Fin 3) ℝ}, M * M_inv = 1 → M_inv * M = 1 →
      x ∈ coneOfMatrix M → (∑ j, (M_inv *ᵥ x) j)⁻¹ • (M_inv *ᵥ x) ∈ projectiveTriangle := by
    intro M M_inv _ h2 ⟨a, ha, hx_eq⟩; rw [hx_eq, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
    have hsum_pos : 0 < ∑ j : Fin 3, a j := by
      obtain ⟨j₀, hj₀⟩ : ∃ j₀, a j₀ ≠ 0 :=
        Function.ne_iff.mp fun h0 ↦ hx_ne (by rw [hx_eq, h0]; exact Matrix.mulVec_zero M)
      exact lt_of_lt_of_le (lt_of_le_of_ne (ha j₀) (Ne.symm hj₀))
        (Finset.single_le_sum (fun j _ ↦ ha j) (Finset.mem_univ j₀))
    refine ⟨fun j ↦ mul_nonneg (inv_nonneg.mpr hsum_pos.le) (ha j), ?_⟩
    simp_rw [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; exact inv_mul_cancel₀ hsum_pos.ne'
  rw [tripMap_apply, tripConeMap_apply]; split_ifs with h0
  · refine cone_mem ?_ ?_ h0 <;> rw [tripMatrix0_inv, tripMatrix0_def]
    exacts [(perm_sandwich_inv σ τ₀ fm0_inv_pair.1 fm0_inv_pair.2).1,
      (perm_sandwich_inv σ τ₀ fm0_inv_pair.1 fm0_inv_pair.2).2]
  · refine cone_mem ?_ ?_
      ((projectiveTriangle_subset_union_tripCone σ τ₀ τ₁ hx).resolve_left h0) <;>
      rw [tripMatrix1_inv, tripMatrix1_def]
    exacts [(perm_sandwich_inv σ τ₁ fm1_inv_pair.1 fm1_inv_pair.2).1,
      (perm_sandwich_inv σ τ₁ fm1_inv_pair.1 fm1_inv_pair.2).2]
theorem tripMap_tripTwin_eq (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) {x : Fin 3 → ℝ}
    (hx : x ∈ projectiveTriangle) (hdisj : ¬ (x ∈ tripCone0 σ τ₀ τ₁ ∧ x ∈ tripCone1 σ τ₀ τ₁)) :
    tripMap (σ * perm13) (perm12 * τ₁) (perm12 * τ₀) x = tripMap σ τ₀ τ₁ x := by
  have hy : tripConeMap (σ * perm13) (perm12 * τ₁) (perm12 * τ₀) x = tripConeMap σ τ₀ τ₁ x := by
    rw [tripConeMap_apply, tripConeMap_apply, tripCone0_tripTwin]
    have h1 : tripMatrix0 (σ * perm13) (perm12 * τ₁) (perm12 * τ₀) = tripMatrix1 σ τ₀ τ₁ := by
      simpa only [sub_self, tripMatrix_zero, tripMatrix_one] using tripMatrix_tripTwin σ τ₀ τ₁ 1
    have h0 : tripMatrix1 (σ * perm13) (perm12 * τ₁) (perm12 * τ₀) = tripMatrix0 σ τ₀ τ₁ := by
      simpa only [sub_zero, tripMatrix_one, tripMatrix_zero] using tripMatrix_tripTwin σ τ₀ τ₁ 0
    rcases projectiveTriangle_subset_union_tripCone σ τ₀ τ₁ hx with hc0 | hc1
    · simp only [hc0, show x ∉ tripCone1 σ τ₀ τ₁ from fun h ↦ hdisj ⟨hc0, h⟩, ↓reduceIte, h0]
    · simp only [hc1, show x ∉ tripCone0 σ τ₀ τ₁ from fun h ↦ hdisj ⟨h, hc1⟩, ↓reduceIte, h1]
  rw [tripMap_apply, tripMap_apply]; dsimp only; rw [hy]
theorem tripCylinderTriangle_tripTwin (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) (w : List (Fin 2)) :
    tripCylinderTriangle (σ * perm13) (perm12 * τ₁) (perm12 * τ₀) (w.map (1 - ·)) =
      tripCylinderTriangle σ τ₀ τ₁ w := by
  simp only [tripCylinderTriangle_def, tripCylinderCone_def, tripCylinderMatrix_def, List.map_map,
    Function.comp_def, tripMatrix_tripTwin]
private lemma tripTwin_orbit_eq (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) {x : Fin 3 → ℝ}
    (hx : x ∈ projectiveTriangle)
    (hno : ∀ n, (tripMap (σ * perm13) (perm12 * τ₁) (perm12 * τ₀))^[n] x =
        (tripMap σ τ₀ τ₁)^[n] x → ¬ ((tripMap σ τ₀ τ₁)^[n] x ∈ tripCone0 σ τ₀ τ₁ ∧
        (tripMap σ τ₀ τ₁)^[n] x ∈ tripCone1 σ τ₀ τ₁)) (n : ℕ) :
    (tripMap (σ * perm13) (perm12 * τ₁) (perm12 * τ₀))^[n] x = (tripMap σ τ₀ τ₁)^[n] x ∧
      (tripMap σ τ₀ τ₁)^[n] x ∈ projectiveTriangle := by
  induction n with | zero => exact ⟨rfl, hx⟩ | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1]
    exact ⟨tripMap_tripTwin_eq σ τ₀ τ₁ ih.2 (hno n ih.1),
      tripMap_mem_projectiveTriangle σ τ₀ τ₁ ih.2⟩
theorem isFareySeq_tripTwin_iff (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) {x : Fin 3 → ℝ}
    (hx : x ∈ projectiveTriangle) (seq : ℕ → Fin 2) :
    IsFareySeq (σ * perm13) (perm12 * τ₁) (perm12 * τ₀) x (fun n ↦ 1 - seq n) ↔
      IsFareySeq σ τ₀ τ₁ x seq := by
  have hcyl : ∀ i : Fin 2, tripCylinderCone (σ * perm13) (perm12 * τ₁) (perm12 * τ₀) [1 - i] =
      tripCylinderCone σ τ₀ τ₁ [i] := fun i ↦ by
    simp only [tripCylinderCone_def, tripCylinderMatrix_def, List.map_singleton,
      List.prod_singleton, tripMatrix_tripTwin]
  have hcyl' : ∀ i : Fin 2, tripCylinderCone (σ * perm13) (perm12 * τ₁) (perm12 * τ₀) [i] =
      tripCylinderCone σ τ₀ τ₁ [1 - i] := fun i ↦ by
    have h := hcyl (1 - i); rwa [show (1 : Fin 2) - (1 - i) = i by fin_cases i <;> decide] at h
  constructor <;> intro h
  · have h_orb := tripTwin_orbit_eq σ τ₀ τ₁ hx fun n heq ⟨h0, h1⟩ ↦ by
      have e0 := (h n 1).1 (by
        rw [heq, hcyl' 1]; simpa [tripCylinderCone_def, tripCylinderMatrix_def] using h0)
      have e1 := (h n 0).1 (by
        rw [heq, hcyl' 0]; simpa [tripCylinderCone_def, tripCylinderMatrix_def] using h1)
      exact absurd (e0.symm.trans e1) (by decide)
    intro n i; have hi := h n (1 - i); rw [(h_orb n).1, hcyl i] at hi; rw [hi]; dsimp only
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases (seq n) with hb | hb <;> simp [hb]
  · have h_orb := tripTwin_orbit_eq σ τ₀ τ₁ hx fun n _ ⟨h0, h1⟩ ↦ by
      have e0 := (h n 0).1 (by simpa [tripCylinderCone_def, tripCylinderMatrix_def] using h0)
      have e1 := (h n 1).1 (by simpa [tripCylinderCone_def, tripCylinderMatrix_def] using h1)
      exact absurd (e0.symm.trans e1) (by decide)
    intro n i; rw [(h_orb n).1, hcyl' i, h n (1 - i)]; dsimp only
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases (seq n) with hb | hb <;> simp [hb]
theorem linearIndependent_permMatrix_iff (ρ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) :
    LinearIndependent ℚ (permMatrix ρ *ᵥ x) ↔ LinearIndependent ℚ x := by
  simp_rw [Fintype.linearIndependent_iff, permMatrix_mulVec]
  refine ⟨fun h g hg i ↦ ?_, fun h g hg i ↦ ?_⟩
  · simpa using h (fun j ↦ g (ρ⁻¹ j))
      (by simpa only [Equiv.sum_comp ρ⁻¹ (fun k ↦ g k • x k)] using hg) (ρ i)
  · have hsum := Equiv.sum_comp ρ⁻¹ (fun k ↦ g (ρ k) • x k)
    rw [show (fun k ↦ g (ρ (ρ⁻¹ k)) • x (ρ⁻¹ k)) = fun k ↦ g k • x (ρ⁻¹ k) from
      funext fun k ↦ by simp] at hsum
    simpa using h (fun j ↦ g (ρ j)) (hsum.symm.trans hg) (ρ⁻¹ i)
private lemma linearIndependent_smul_of_ne_zero {c : ℝ} (hc : c ≠ 0) {x : Fin 3 → ℝ}
    (hx : LinearIndependent ℚ x) : LinearIndependent ℚ (c • x) := by
  rw [Fintype.linearIndependent_iff] at hx ⊢; intro g hg i
  exact hx g (mul_eq_zero.mp (by rw [Finset.mul_sum]; simpa only [Pi.smul_apply, smul_eq_mul,
    Rat.smul_def, mul_left_comm] using hg) |>.resolve_left hc) i
private lemma linearIndependent_ratMatrix {A B : Matrix (Fin 3) (Fin 3) ℚ} (hAB : A * B = 1)
    {y : Fin 3 → ℝ} (hy : LinearIndependent ℚ y) :
    LinearIndependent ℚ (A.map (Rat.cast : ℚ → ℝ) *ᵥ y) := by
  rw [Fintype.linearIndependent_iff] at hy ⊢; intro g hg i
  have hsum : ∑ j : Fin 3, (Aᵀ *ᵥ g) j • y j = 0 := by
    rw [show ∑ j : Fin 3, (Aᵀ *ᵥ g) j • y j =
        ∑ k : Fin 3, g k • ((A.map (Rat.cast : ℚ → ℝ)) *ᵥ y) k by
      simp only [Matrix.mulVec_apply, Matrix.transpose_apply, dotProduct, Matrix.row_apply,
        Matrix.map_apply, Rat.smul_def, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring]
    exact hg
  have hzero : Aᵀ *ᵥ g = 0 := funext fun j ↦ hy (Aᵀ *ᵥ g) hsum j
  have hmul : Bᵀ *ᵥ (Aᵀ *ᵥ g) = g := by
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hAB, Matrix.transpose_one, Matrix.one_mulVec]
  rw [← hmul, hzero, Matrix.mulVec_zero, Pi.zero_apply]
private lemma linearIndependent_tripMap_step (σ τ₀ τ₁ : Equiv.Perm (Fin 3)) {x : Fin 3 → ℝ}
    (htri : x ∈ projectiveTriangle) (hx : LinearIndependent ℚ x) :
    LinearIndependent ℚ (tripMap σ τ₀ τ₁ x) := by
  have hy_li : LinearIndependent ℚ (tripConeMap σ τ₀ τ₁ x) := by
    rw [tripConeMap_apply]; split_ifs
    · rw [tripMatrix0_inv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        linearIndependent_permMatrix_iff]
      exact linearIndependent_ratMatrix fm0_rat_mul.1 ((linearIndependent_permMatrix_iff _ _).2 hx)
    · rw [tripMatrix1_inv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        linearIndependent_permMatrix_iff]
      exact linearIndependent_ratMatrix fm1_rat_mul.1 ((linearIndependent_permMatrix_iff _ _).2 hx)
  have hsum_ne : ∑ j : Fin 3, tripConeMap σ τ₀ τ₁ x j ≠ 0 := by
    have hsum1 := (tripMap_mem_projectiveTriangle σ τ₀ τ₁ htri).2
    rw [tripMap_apply] at hsum1; dsimp only at hsum1; intro h0
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h0, inv_zero, mul_zero] at hsum1
    exact one_ne_zero hsum1.symm
  rw [tripMap_apply]; exact linearIndependent_smul_of_ne_zero (inv_ne_zero hsum_ne) hy_li
/-- A `ℚ`-linearly independent point `x` cannot lie on the cone boundary `C₀ ∩ C₁`. -/
theorem not_mem_tripCone_inter_of_linearIndependent (σ τ₀ τ₁ : Equiv.Perm (Fin 3))
    {x : Fin 3 → ℝ} (hx : LinearIndependent ℚ x) :
    ¬ (x ∈ tripCone0 σ τ₀ τ₁ ∧ x ∈ tripCone1 σ τ₀ τ₁) := by
  rintro ⟨h0, h1⟩; set y := permMatrix (σ⁻¹) *ᵥ x
  have hy_li : LinearIndependent ℚ y := (linearIndependent_permMatrix_iff _ x).2 hx
  rw [tripCone0_def, tripMatrix0_def, mem_coneOfMatrix_perm_iff σ] at h0
  rw [tripCone1_def, tripMatrix1_def, mem_coneOfMatrix_perm_iff σ] at h1
  rcases h0 with ⟨a0, ha0, hya0⟩; rcases h1 with ⟨a1, ha1, hya1⟩
  have h00 : y 0 = a0 2 := by
    have h := congrFun hya0 0; change y 0 = _ at h
    simpa [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three] using h
  have h02 : y 2 = a0 1 + a0 2 := by
    have h := congrFun hya0 2; change y 2 = _ at h
    simpa [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three] using h
  have h10 : y 0 = a1 0 + a1 2 := by
    have h := congrFun hya1 0; change y 0 = _ at h
    simpa [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three] using h
  have h12 : y 2 = a1 2 := by
    have h := congrFun hya1 2; change y 2 = _ at h
    simpa [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three] using h
  have heq : y 0 = y 2 := by linarith [ha0 1, ha1 0]
  rw [Fintype.linearIndependent_iff] at hy_li
  have hz : (1 : ℚ) = 0 := hy_li ![1, 0, -1] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, one_smul, zero_smul, add_zero, neg_smul, heq]; ring) 0
  norm_num at hz
theorem isFareySeq_fareySeq_of_linearIndependent (σ τ₀ τ₁ : Equiv.Perm (Fin 3))
    {x : Fin 3 → ℝ} (htri : x ∈ projectiveTriangle) (hx : LinearIndependent ℚ x) :
    IsFareySeq σ τ₀ τ₁ x (fareySeq σ τ₀ τ₁ x) := by
  have horb : ∀ n, (tripMap σ τ₀ τ₁)^[n] x ∈ projectiveTriangle ∧
      LinearIndependent ℚ ((tripMap σ τ₀ τ₁)^[n] x) := fun n ↦ by
    induction n with | zero => exact ⟨htri, hx⟩ | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨tripMap_mem_projectiveTriangle σ τ₀ τ₁ ih.1,
        linearIndependent_tripMap_step σ τ₀ τ₁ ih.1 ih.2⟩
  intro n i; have hno := not_mem_tripCone_inter_of_linearIndependent σ τ₀ τ₁ (horb n).2
  have hunion := projectiveTriangle_subset_union_tripCone σ τ₀ τ₁ (horb n).1
  rw [fareySeq_apply, tripCylinderCone_def, tripCylinderMatrix_def, List.map_singleton,
    List.prod_singleton]
  fin_cases i
  · change _ ∈ tripCone0 σ τ₀ τ₁ ↔ _; split_ifs with h0 <;> simp [h0]
  · change _ ∈ tripCone1 σ τ₀ τ₁ ↔ _; split_ifs with h0
    · exact ⟨fun h1 ↦ absurd ⟨h0, h1⟩ hno, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ rfl, fun _ ↦ hunion.resolve_left h0⟩

end DynamicalTransfers

/-! ### 4. Equivalence Classes, 21 Representatives, and Appendix Partition -/
section EquivalenceClasses

/-- A TRIP parameter triple `(σ, τ₀, τ₁) ∈ S₃ × S₃ × S₃`. -/
abbrev TripTriple := Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)
theorem tripTriple_def :
    TripTriple = (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) := rfl
/-- Conjugacy action of `ρ ∈ S₃` on a TRIP triple `(σ, τ₀, τ₁)`. -/
@[expose] def tripConjugate (ρ : Equiv.Perm (Fin 3)) (t : TripTriple) : TripTriple :=
  (ρ * t.1, t.2.1 * ρ⁻¹, t.2.2 * ρ⁻¹)
theorem tripConjugate_def (ρ : Equiv.Perm (Fin 3)) (t : TripTriple) :
    tripConjugate ρ t = (ρ * t.1, t.2.1 * ρ⁻¹, t.2.2 * ρ⁻¹) := rfl
@[simp, grind =] theorem tripConjugate_apply (ρ : Equiv.Perm (Fin 3)) (t : TripTriple) :
    tripConjugate ρ t = (ρ * t.1, t.2.1 * ρ⁻¹, t.2.2 * ρ⁻¹) := rfl
theorem tripConjugate_one (t : TripTriple) : tripConjugate 1 t = t := by
  rcases t with ⟨_, _, _⟩; simp [tripConjugate]
theorem tripConjugate_mul (ρ₁ ρ₂ : Equiv.Perm (Fin 3)) (t : TripTriple) :
    tripConjugate ρ₁ (tripConjugate ρ₂ t) = tripConjugate (ρ₁ * ρ₂) t := by
  simp [tripConjugate, mul_assoc, mul_inv_rev]
/-- Twinning involution `(σ, τ₀, τ₁) ↦ (σ(13), (12)τ₁, (12)τ₀)` on TRIP triples. -/
@[expose] def tripTwin (t : TripTriple) : TripTriple :=
  (t.1 * perm13, perm12 * t.2.2, perm12 * t.2.1)
theorem tripTwin_def (t : TripTriple) :
    tripTwin t = (t.1 * perm13, perm12 * t.2.2, perm12 * t.2.1) := rfl
@[simp, grind =] theorem tripTwin_apply (t : TripTriple) :
    tripTwin t = (t.1 * perm13, perm12 * t.2.2, perm12 * t.2.1) := rfl
private lemma perm13_mul_perm13 : perm13 * perm13 = 1 := by decide
private lemma perm12_mul_perm12 : perm12 * perm12 = 1 := by decide
private lemma inv_perm13 : perm13⁻¹ = perm13 := by decide
theorem tripTwin_tripTwin (t : TripTriple) : tripTwin (tripTwin t) = t := by
  rcases t with ⟨_, _, _⟩; simp only [tripTwin_apply, mul_assoc, perm13_mul_perm13, mul_one]
  simp only [← mul_assoc, perm12_mul_perm12, one_mul]
theorem tripTwin_tripConjugate (ρ : Equiv.Perm (Fin 3)) (t : TripTriple) :
    tripTwin (tripConjugate ρ t) = tripConjugate ρ (tripTwin t) := by
  simp [tripTwin, tripConjugate, mul_assoc]
/-- Equivalence relation generated by conjugacy and twinning on `TripTriple`. -/
@[expose] def TripEquiv (t₁ t₂ : TripTriple) : Prop :=
  ∃ ρ : Equiv.Perm (Fin 3), t₂ = tripConjugate ρ t₁ ∨ t₂ = tripConjugate ρ (tripTwin t₁)
theorem tripEquiv_def (t₁ t₂ : TripTriple) : TripEquiv t₁ t₂ =
    ∃ ρ : Equiv.Perm (Fin 3), t₂ = tripConjugate ρ t₁ ∨ t₂ = tripConjugate ρ (tripTwin t₁) := rfl
@[simp, grind =] theorem tripEquiv_iff {t₁ t₂ : TripTriple} : TripEquiv t₁ t₂ ↔
    ∃ ρ : Equiv.Perm (Fin 3), t₂ = tripConjugate ρ t₁ ∨ t₂ = tripConjugate ρ (tripTwin t₁) :=
  Iff.rfl
theorem equivalence_tripEquiv : Equivalence TripEquiv where
  refl t := ⟨1, Or.inl (tripConjugate_one t).symm⟩
  symm := by
    rintro t₁ t₂ ⟨ρ, rfl | rfl⟩
    · exact ⟨ρ⁻¹, Or.inl (by simp)⟩
    · exact ⟨ρ⁻¹, Or.inr (by rw [← tripTwin_tripConjugate, tripConjugate_mul, inv_mul_cancel,
        tripConjugate_one, tripTwin_tripTwin])⟩
  trans := by
    rintro t₁ t₂ t₃ ⟨ρ₁, rfl | rfl⟩ ⟨ρ₂, rfl | rfl⟩
    · exact ⟨ρ₂ * ρ₁, Or.inl (tripConjugate_mul ρ₂ ρ₁ t₁)⟩
    · exact ⟨ρ₂ * ρ₁, Or.inr (by rw [tripTwin_tripConjugate, tripConjugate_mul])⟩
    · exact ⟨ρ₂ * ρ₁, Or.inr (tripConjugate_mul ρ₂ ρ₁ (tripTwin t₁))⟩
    · exact ⟨ρ₂ * ρ₁, Or.inl (by rw [tripTwin_tripConjugate, tripTwin_tripTwin, tripConjugate_mul])⟩
@[refl] theorem TripEquiv.refl (t : TripTriple) : TripEquiv t t := equivalence_tripEquiv.refl t
@[symm] theorem TripEquiv.symm {t₁ t₂ : TripTriple} (h : TripEquiv t₁ t₂) : TripEquiv t₂ t₁ :=
  equivalence_tripEquiv.symm h
theorem TripEquiv.trans {t₁ t₂ t₃ : TripTriple} (h₁ : TripEquiv t₁ t₂) (h₂ : TripEquiv t₂ t₃) :
    TripEquiv t₁ t₃ := equivalence_tripEquiv.trans h₁ h₂
theorem tripEquiv_tripConjugate (ρ : Equiv.Perm (Fin 3)) (t : TripTriple) :
    TripEquiv t (tripConjugate ρ t) := ⟨ρ, Or.inl rfl⟩
theorem tripEquiv_tripTwin (t : TripTriple) : TripEquiv t (tripTwin t) :=
  ⟨1, Or.inr (tripConjugate_one (tripTwin t)).symm⟩
theorem tripEquiv_iff_eqvGen (t₁ t₂ : TripTriple) : TripEquiv t₁ t₂ ↔
    Relation.EqvGen (fun a b : TripTriple ↦ (∃ ρ, b = tripConjugate ρ a) ∨ b = tripTwin a)
      t₁ t₂ := by
  refine ⟨?_, fun h ↦ by induction h with
    | rel a _ hab => rcases hab with ⟨ρ, rfl⟩ | rfl <;>
        first | exact tripEquiv_tripConjugate ρ a | exact tripEquiv_tripTwin a
    | refl a => exact TripEquiv.refl a | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2⟩
  rintro ⟨ρ, rfl | rfl⟩
  · exact Relation.EqvGen.rel _ _ (.inl ⟨ρ, rfl⟩)
  · exact Relation.EqvGen.trans _ (tripTwin t₁) _
      (Relation.EqvGen.rel _ _ (.inr rfl)) (Relation.EqvGen.rel _ _ (.inl ⟨ρ, rfl⟩))
private def perm6 : Fin 6 → Equiv.Perm (Fin 3)
  | 0 => 1 | 1 => perm12 | 2 => perm13 | 3 => perm23 | 4 => perm123 | 5 => perm132
private def perm6Vec : Fin 6 → Fin 3 → Fin 3
  | 0 => ![0, 1, 2] | 1 => ![1, 0, 2] | 2 => ![2, 1, 0]
  | 3 => ![0, 2, 1] | 4 => ![1, 2, 0] | 5 => ![2, 0, 1]
private def mul6 : Fin 6 → Fin 6 → Fin 6
  | 0 => ![0, 1, 2, 3, 4, 5] | 1 => ![1, 0, 5, 4, 3, 2] | 2 => ![2, 4, 0, 5, 1, 3]
  | 3 => ![3, 5, 4, 0, 2, 1] | 4 => ![4, 2, 3, 1, 5, 0] | 5 => ![5, 3, 1, 2, 0, 4]
private def inv6 : Fin 6 → Fin 6 := ![0, 1, 2, 3, 5, 4]
private lemma perm6_apply (a : Fin 6) (x : Fin 3) : perm6 a x = perm6Vec a x := by
  fin_cases a <;> fin_cases x <;>
    simp [perm6, perm6Vec, perm12_def, perm13_def, perm23_def, perm123_def, perm132_def,
      Equiv.swap_apply_def]
private lemma perm6_inj : Function.Injective perm6 := fun a b h ↦ by
  have hvec : perm6Vec a = perm6Vec b := funext fun x ↦ by rw [← perm6_apply, ← perm6_apply, h]
  revert a b hvec; decide
private lemma perm6_mul (a b : Fin 6) : perm6 a * perm6 b = perm6 (mul6 a b) := by
  apply Equiv.Perm.ext; intro x; rw [Equiv.Perm.mul_apply, perm6_apply, perm6_apply, perm6_apply]
  exact (by decide : ∀ a b x, perm6Vec a (perm6Vec b x) = perm6Vec (mul6 a b) x) a b x
private lemma perm6_inv (a : Fin 6) : (perm6 a)⁻¹ = perm6 (inv6 a) := by
  apply mul_right_cancel (b := perm6 a)
  rw [inv_mul_cancel, perm6_mul, show (1 : Equiv.Perm (Fin 3)) = perm6 0 from rfl]
  exact congrArg perm6 ((by decide : ∀ a, mul6 (inv6 a) a = 0) a).symm
private lemma perm6_surjective (σ : Equiv.Perm (Fin 3)) : ∃ j : Fin 6, perm6 j = σ := by
  have himg : (Finset.univ : Finset (Fin 6)).image perm6 = Finset.univ := Finset.eq_univ_of_card _
    (by rw [Finset.card_image_of_injective _ perm6_inj, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, Fintype.card_fin]; decide)
  exact (Finset.mem_image.1 (himg ▸ Finset.mem_univ σ)).imp fun _ h ↦ h.2
private def rep21Idx : Fin 21 → Fin 6 × Fin 6 :=
  ![(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1),
    (0, 2), (1, 2), (3, 2), (4, 2), (0, 3), (3, 3), (4, 3), (0, 4), (4, 4), (0, 5)]
/-- The 21 canonical TRIP equivalence class representatives listed in Section 7.2. -/
@[expose] def tripRep21 : Fin 21 → TripTriple :=
  ![(1, 1, 1), (1, perm12, 1), (1, perm13, 1), (1, perm23, 1), (1, perm123, 1), (1, perm132, 1),
    (1, 1, perm12), (1, perm12, perm12), (1, perm13, perm12), (1, perm23, perm12),
    (1, perm123, perm12), (1, 1, perm13), (1, perm12, perm13), (1, perm23, perm13),
    (1, perm123, perm13), (1, 1, perm23), (1, perm23, perm23), (1, perm123, perm23),
    (1, 1, perm123), (1, perm123, perm123), (1, 1, perm132)]
private lemma tripRep21_eq_perm6 (i : Fin 21) :
    tripRep21 i = (1, perm6 (rep21Idx i).1, perm6 (rep21Idx i).2) := by fin_cases i <;> rfl
private def twinNorm (p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) :
    Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) := (perm12 * p.2 * perm13, perm12 * p.1 * perm13)
private def twinNorm6 (p : Fin 6 × Fin 6) : Fin 6 × Fin 6 :=
  (mul6 (mul6 1 p.2) 2, mul6 (mul6 1 p.1) 2)
private lemma twinNorm_perm6 (p : Fin 6 × Fin 6) :
    twinNorm (perm6 p.1, perm6 p.2) = (perm6 (twinNorm6 p).1, perm6 (twinNorm6 p).2) := by
  rw [twinNorm, twinNorm6, show perm12 = perm6 1 from rfl, show perm13 = perm6 2 from rfl,
    perm6_mul, perm6_mul, perm6_mul, perm6_mul]
private def classIdx6 : Fin 6 × Fin 6 → Fin 21 := fun p ↦
  let t : Fin 6 → Fin 6 → Fin 21 :=
    ![![0, 6, 11, 15, 18, 20], ![1, 7, 12, 13, 14, 11], ![2, 8, 7, 9, 10, 6],
      ![3, 9, 13, 16, 17, 15], ![4, 10, 14, 17, 19, 18], ![5, 2, 1, 3, 4, 0]]
  t p.1 p.2
private lemma classIdx6_rep (i : Fin 21) :
    classIdx6 (rep21Idx i) = i ∧ classIdx6 (twinNorm6 (rep21Idx i)) = i := by revert i; decide
private lemma classIdx6_cover (p : Fin 6 × Fin 6) :
    p = rep21Idx (classIdx6 p) ∨ p = twinNorm6 (rep21Idx (classIdx6 p)) := by revert p; decide
private lemma tripEquiv_one_iff (p q : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) :
    TripEquiv (1, p.1, p.2) (1, q.1, q.2) ↔ q = p ∨ q = twinNorm p := by
  refine ⟨?_, by rintro (rfl | rfl) <;> [exact TripEquiv.refl _;
      exact ⟨perm13, Or.inr (by simp [tripConjugate_apply, tripTwin_apply, twinNorm])⟩]⟩
  rintro ⟨ρ, h | h⟩
  · simp only [tripConjugate_apply, mul_one, Prod.mk.injEq] at h
    obtain ⟨hρ, h1, h2⟩ := h; obtain rfl : ρ = 1 := hρ.symm
    simp only [inv_one, mul_one] at h1 h2; exact Or.inl (Prod.ext h1 h2)
  · simp only [tripConjugate_apply, tripTwin_apply, one_mul, Prod.mk.injEq] at h
    obtain ⟨hρ, h1, h2⟩ := h; obtain rfl : ρ = perm13 := by
      simpa [mul_assoc, perm13_mul_perm13] using (congrArg (· * perm13) hρ).symm
    rw [inv_perm13] at h1 h2; exact Or.inr (Prod.ext h1 h2)
private lemma rep21Pairs_iff6 (p : Fin 6 × Fin 6) (i : Fin 21) :
    (p = rep21Idx i ∨ p = twinNorm6 (rep21Idx i)) ↔ classIdx6 p = i :=
  ⟨by rintro (rfl | rfl); exacts [(classIdx6_rep i).1, (classIdx6_rep i).2],
    fun h ↦ h ▸ classIdx6_cover p⟩
theorem existsUnique_tripRep21 (t : TripTriple) : ∃! i : Fin 21, TripEquiv (tripRep21 i) t := by
  let p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) := (t.2.1 * t.1, t.2.2 * t.1)
  have hnorm : TripEquiv (1, p.1, p.2) t :=
    ⟨t.1, Or.inl (by rcases t with ⟨σ, τ₀, τ₁⟩; simp [p, tripConjugate_apply, mul_assoc])⟩
  obtain ⟨j₁, hj₁⟩ := perm6_surjective p.1; obtain ⟨j₂, hj₂⟩ := perm6_surjective p.2
  have hp : p = (perm6 j₁, perm6 j₂) := Prod.ext hj₁.symm hj₂.symm
  have heq6 : ∀ i : Fin 21, TripEquiv (tripRep21 i) t ↔ classIdx6 (j₁, j₂) = i := fun i ↦ by
    rw [tripRep21_eq_perm6 i, ← rep21Pairs_iff6 (j₁, j₂) i]
    have htr : TripEquiv (1, perm6 (rep21Idx i).1, perm6 (rep21Idx i).2) t ↔
        TripEquiv (1, perm6 (rep21Idx i).1, perm6 (rep21Idx i).2) (1, p.1, p.2) :=
      ⟨fun h ↦ h.trans hnorm.symm, fun h ↦ h.trans hnorm⟩
    rw [htr, tripEquiv_one_iff (perm6 (rep21Idx i).1, perm6 (rep21Idx i).2) p, hp, twinNorm_perm6]
    simp [Prod.ext_iff, perm6_inj.eq_iff]
  exact ⟨classIdx6 (j₁, j₂), (heq6 _).2 rfl, fun j hj ↦ ((heq6 j).1 hj).symm⟩
/-- Indices in `Fin 21` whose TRIP equivalence classes are self-twin (size 6 rather than 12). -/
@[expose] def starredTripIndices : Finset (Fin 21) := {5, 8, 12, 16, 19, 20}
theorem starredTripIndices_def : starredTripIndices = {5, 8, 12, 16, 19, 20} := rfl
@[simp, grind =] theorem mem_starredTripIndices_iff (i : Fin 21) :
    i ∈ starredTripIndices ↔ i = 5 ∨ i = 8 ∨ i = 12 ∨ i = 16 ∨ i = 19 ∨ i = 20 := by
  simp [starredTripIndices]
private lemma twinNorm_eq_self_iff_starred (i : Fin 21) :
    twinNorm6 (rep21Idx i) = rep21Idx i ↔ i ∈ starredTripIndices := by revert i; decide
theorem card_tripEquiv_class (i : Fin 21) :
    @Finset.card TripTriple
        (@Finset.filter TripTriple (TripEquiv (tripRep21 i) ·) (Classical.decPred _) Finset.univ) =
      if i ∈ starredTripIndices then 6 else 12 := by
  set p := (perm6 (rep21Idx i).1, perm6 (rep21Idx i).2)
  let S₁ := Finset.univ.image (fun j : Fin 6 ↦ tripConjugate (perm6 j) (1, p.1, p.2))
  let S₂ := Finset.univ.image (fun j : Fin 6 ↦ tripConjugate (perm6 j) (tripTwin (1, p.1, p.2)))
  have hunion : @Finset.filter TripTriple (TripEquiv (tripRep21 i) ·) (Classical.decPred _)
      Finset.univ = S₁ ∪ S₂ := by
    ext x; rw [@Finset.mem_filter TripTriple (TripEquiv (tripRep21 i) ·) (Classical.decPred _)]
    simp only [Finset.mem_univ, true_and, tripEquiv_iff, tripRep21_eq_perm6 i, S₁, S₂,
      Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨ρ, h | h⟩ <;> obtain ⟨j, rfl⟩ := perm6_surjective ρ <;>
        [exact Or.inl ⟨j, h.symm⟩; exact Or.inr ⟨j, h.symm⟩]
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩) <;> [exact ⟨perm6 j, Or.inl rfl⟩; exact ⟨perm6 j, Or.inr rfl⟩]
  have hc1 : S₁.card = 6 := (Finset.card_image_of_injective _ fun _ _ h ↦
    perm6_inj (by simpa [tripConjugate_apply] using congrArg Prod.fst h)).trans (by decide)
  have hc2 : S₂.card = 6 := (Finset.card_image_of_injective _ fun _ _ h ↦ by
    have h1 := congrArg Prod.fst h
    simp only [tripConjugate_apply, tripTwin_apply, one_mul] at h1
    exact perm6_inj (mul_right_cancel h1)).trans (by decide)
  rw [hunion]; by_cases hstar : i ∈ starredTripIndices
  · simp only [hstar, ↓reduceIte]
    have htw6 := (twinNorm_eq_self_iff_starred i).2 hstar
    have htw : twinNorm p = p := by
      dsimp only [p]; rw [twinNorm_perm6, Prod.ext_iff]
      exact ⟨congrArg perm6 (congrArg Prod.fst htw6), congrArg perm6 (congrArg Prod.snd htw6)⟩
    have hc1' := congrArg Prod.fst htw; have hc2' := congrArg Prod.snd htw
    dsimp [twinNorm] at hc1' hc2'
    have hstep1 : tripConjugate perm13 (1, p.1, p.2) = tripTwin (1, p.1, p.2) := by
      simp only [tripConjugate_apply, mul_one, tripTwin_apply, one_mul, inv_perm13]
      exact Prod.ext rfl (Prod.ext ((congrArg (· * perm13) hc1').symm.trans (by simp [mul_assoc]))
        ((congrArg (· * perm13) hc2').symm.trans (by simp [mul_assoc])))
    have hstep2 : tripConjugate perm13 (tripTwin (1, p.1, p.2)) = (1, p.1, p.2) := by
      simp only [tripConjugate_apply, tripTwin_apply, one_mul, perm13_mul_perm13, inv_perm13]
      exact Prod.ext rfl (Prod.ext hc1' hc2')
    have himg : S₂ = S₁ := by
      ext y; simp only [S₁, S₂, Finset.mem_image, Finset.mem_univ, true_and]
      constructor <;> rintro ⟨j, rfl⟩ <;> obtain ⟨k, hk⟩ := perm6_surjective (perm6 j * perm13) <;>
        [exact ⟨k, by rw [hk, ← tripConjugate_mul, hstep1]⟩;
          exact ⟨k, by rw [hk, ← tripConjugate_mul, hstep2]⟩]
    rw [himg, Finset.union_self, hc1]
  · simp only [hstar, ↓reduceIte]
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]; rintro y hy1 hy2
      simp only [S₁, S₂, Finset.mem_image, Finset.mem_univ, true_and] at hy1 hy2
      rcases hy1 with ⟨j₁, rfl⟩; rcases hy2 with ⟨j₂, heq⟩
      have heq' : tripConjugate (perm6 j₂)⁻¹ (tripConjugate (perm6 j₁) (1, p.1, p.2)) =
          tripTwin (1, p.1, p.2) := by
        rw [← heq, tripConjugate_mul, inv_mul_cancel, tripConjugate_one]
      have hrho : (perm6 j₂)⁻¹ * perm6 j₁ = perm13 := by
        simpa [tripConjugate_apply, tripTwin_apply] using congrArg Prod.fst heq'
      rw [tripConjugate_mul, hrho] at heq'
      have h2 := congrArg (fun t : TripTriple ↦ t.2.1) heq'
      have h3 := congrArg (fun t : TripTriple ↦ t.2.2) heq'
      simp only [tripConjugate_apply, tripTwin_apply, inv_perm13] at h2 h3
      have htwp : twinNorm p = p := Prod.ext
        (by simpa [twinNorm, ← mul_assoc, perm12_mul_perm12] using congrArg (perm12 * ·) h3)
        (by simpa [twinNorm, ← mul_assoc, perm12_mul_perm12] using congrArg (perm12 * ·) h2)
      dsimp only [p] at htwp; rw [twinNorm_perm6] at htwp
      exact hstar ((twinNorm_eq_self_iff_starred i).1
        (Prod.ext (perm6_inj (congrArg Prod.fst htwp)) (perm6_inj (congrArg Prod.snd htwp))))
    rw [Finset.card_union_of_disjoint hdisj, hc1, hc2]
theorem sum_card_tripEquiv_classes :
    ∑ i : Fin 21, @Finset.card TripTriple
        (@Finset.filter TripTriple (TripEquiv (tripRep21 i) ·) (Classical.decPred _) Finset.univ) =
      216 := by
  have hsum : ∑ i : Fin 21, (if i ∈ starredTripIndices then (6 : ℕ) else 12) = 216 := by decide
  rw [← hsum]; exact Finset.sum_congr rfl fun i _ ↦ card_tripEquiv_class i
theorem card_tripTriple : Fintype.card TripTriple = 216 := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]; norm_num
/-- All 21 repaired Appendix tables match `(tripConjugate · (tripRep21 i))` and
`(tripConjugate · (tripTwin (tripRep21 i)))`. -/
theorem appendixTable21_eq_conjTwin :
    let p6 : Fin 6 → Equiv.Perm (Fin 3) := ![1, perm12, perm13, perm23, perm123, perm132]
    let enc := fun a b c : Fin 6 ↦ (p6 a, p6 b, p6 c)
    let row1 : Fin 21 → Fin 6 → Fin 6 × Fin 6 × Fin 6 := ![
      ![(0,0,0),(1,1,1),(2,2,2),(3,3,3),(4,5,5),(5,4,4)],
      ![(0,1,0),(1,0,1),(2,5,2),(3,4,3),(4,2,5),(5,3,4)],
      ![(0,2,0),(1,4,1),(2,0,2),(3,5,3),(4,3,5),(5,1,4)],
      ![(0,3,0),(1,5,1),(2,4,2),(3,0,3),(4,1,5),(5,2,4)],
      ![(0,4,0),(1,2,1),(2,3,2),(3,1,3),(4,0,5),(5,5,4)],
      ![(0,5,0),(1,3,1),(2,1,2),(3,2,3),(4,4,5),(5,0,4)],
      ![(0,0,1),(1,1,0),(2,2,5),(3,3,4),(4,5,2),(5,4,3)],
      ![(0,1,1),(1,0,0),(2,5,5),(3,4,4),(4,2,2),(5,3,3)],
      ![(0,2,1),(1,4,0),(2,0,5),(3,5,4),(4,3,2),(5,1,3)],
      ![(0,3,1),(1,5,0),(2,4,5),(3,0,4),(4,1,2),(5,2,3)],
      ![(0,4,1),(1,2,0),(2,3,5),(3,1,4),(4,0,2),(5,5,3)],
      ![(0,0,2),(1,1,4),(2,2,0),(3,3,5),(4,5,3),(5,4,1)],
      ![(0,1,2),(1,0,4),(2,5,0),(3,4,5),(4,2,3),(5,3,1)],
      ![(0,3,2),(1,5,4),(2,4,0),(3,0,5),(4,1,3),(5,2,1)],
      ![(0,4,2),(1,2,4),(2,3,0),(3,1,5),(4,0,3),(5,5,1)],
      ![(0,0,3),(1,1,5),(2,2,4),(3,3,0),(4,5,1),(5,4,2)],
      ![(0,3,3),(1,5,5),(2,4,4),(3,0,0),(4,1,1),(5,2,2)],
      ![(0,4,3),(1,2,5),(2,3,4),(3,1,0),(4,0,1),(5,5,2)],
      ![(0,0,4),(1,1,2),(2,2,3),(3,3,1),(4,5,0),(5,4,5)],
      ![(0,4,4),(1,2,2),(2,3,3),(3,1,1),(4,0,0),(5,5,5)],
      ![(0,0,5),(1,1,3),(2,2,1),(3,3,2),(4,5,4),(5,4,0)]]
    let row2 : Fin 21 → Fin 6 → Fin 6 × Fin 6 × Fin 6 := ![
      ![(2,1,1),(5,0,0),(0,5,5),(4,4,4),(3,2,2),(1,3,3)],
      ![(2,1,0),(5,0,1),(0,5,2),(4,4,3),(3,2,5),(1,3,4)],
      ![(2,1,5),(5,0,3),(0,5,1),(4,4,2),(3,2,4),(1,3,0)],
      ![(2,1,4),(5,0,2),(0,5,3),(4,4,1),(3,2,0),(1,3,5)],
      ![(2,1,3),(5,0,5),(0,5,4),(4,4,0),(3,2,1),(1,3,2)],
      ![(2,1,2),(5,0,4),(0,5,0),(4,4,5),(3,2,3),(1,3,1)],
      ![(2,0,1),(5,1,0),(0,2,5),(4,3,4),(3,5,2),(1,4,3)],
      ![(2,0,0),(5,1,1),(0,2,2),(4,3,3),(3,5,5),(1,4,4)],
      ![(2,0,5),(5,1,3),(0,2,1),(4,3,2),(3,5,4),(1,4,0)],
      ![(2,0,4),(5,1,2),(0,2,3),(4,3,1),(3,5,0),(1,4,5)],
      ![(2,0,3),(5,1,5),(0,2,4),(4,3,0),(3,5,1),(1,4,2)],
      ![(2,5,1),(5,3,0),(0,1,5),(4,2,4),(3,4,2),(1,0,3)],
      ![(2,5,0),(5,3,1),(0,1,2),(4,2,3),(3,4,5),(1,0,4)],
      ![(2,5,4),(5,3,2),(0,1,3),(4,2,1),(3,4,0),(1,0,5)],
      ![(2,5,3),(5,3,5),(0,1,4),(4,2,0),(3,4,1),(1,0,2)],
      ![(2,4,1),(5,2,0),(0,3,5),(4,1,4),(3,0,2),(1,5,3)],
      ![(2,4,4),(5,2,2),(0,3,3),(4,1,1),(3,0,0),(1,5,5)],
      ![(2,4,3),(5,2,5),(0,3,4),(4,1,0),(3,0,1),(1,5,2)],
      ![(2,3,1),(5,5,0),(0,4,5),(4,0,4),(3,1,2),(1,2,3)],
      ![(2,3,3),(5,5,5),(0,4,4),(4,0,0),(3,1,1),(1,2,2)],
      ![(2,2,1),(5,4,0),(0,0,5),(4,5,4),(3,3,2),(1,1,3)]]
    ∀ (i : Fin 21) (j : Fin 6),
      enc (row1 i j).1 (row1 i j).2.1 (row1 i j).2.2 = tripConjugate (p6 j) (tripRep21 i) ∧
      enc (row2 i j).1 (row2 i j).2.1 (row2 i j).2.2 =
        tripConjugate (p6 j) (tripTwin (tripRep21 i)) := by
  intro p6 enc row1 row2 i j
  have hp6 : p6 = perm6 := funext fun k ↦ by fin_cases k <;> rfl
  let conj6 (r : Fin 6) (t : Fin 6 × Fin 6 × Fin 6) : Fin 6 × Fin 6 × Fin 6 :=
    (mul6 r t.1, mul6 t.2.1 (inv6 r), mul6 t.2.2 (inv6 r))
  let twin6 (t : Fin 6 × Fin 6 × Fin 6) : Fin 6 × Fin 6 × Fin 6 :=
    (mul6 t.1 2, mul6 1 t.2.2, mul6 1 t.2.1)
  have hcheck : ∀ (i : Fin 21) (j : Fin 6),
      row1 i j = conj6 j (0, (rep21Idx i).1, (rep21Idx i).2) ∧
      row2 i j = conj6 j (twin6 (0, (rep21Idx i).1, (rep21Idx i).2)) := by decide
  rcases hcheck i j with ⟨h1, h2⟩
  have he0 : (1 : Equiv.Perm (Fin 3)) = perm6 0 := rfl
  have he1 : perm12 = perm6 1 := rfl; have he2 : perm13 = perm6 2 := rfl
  refine ⟨?_, ?_⟩
  · dsimp only [enc]; rw [h1, hp6, tripRep21_eq_perm6 i]; dsimp only [conj6]
    simp only [tripConjugate_apply, he0, perm6_mul, perm6_inv]
  · dsimp only [enc]; rw [h2, hp6, tripRep21_eq_perm6 i]; dsimp only [conj6, twin6]
    simp only [tripConjugate_apply, tripTwin_apply, he0, he1, he2, perm6_mul, perm6_inv]
theorem exists_eq_factorComplexity_of_tripEquiv {t₁ t₂ : TripTriple} (h : TripEquiv t₁ t₂)
    (seq₁ : ℕ → Fin 2) : ∃ seq₂ : ℕ → Fin 2, ∀ n : ℕ,
      factorComplexity (codingLanguage (fun m ↦ tripSubst t₂.1 t₂.2.1 t₂.2.2 (seq₂ m))) n =
        factorComplexity (codingLanguage (fun m ↦ tripSubst t₁.1 t₁.2.1 t₁.2.2 (seq₁ m))) n := by
  rcases h with ⟨ρ, rfl | rfl⟩
  · refine ⟨seq₁, fun n ↦ ?_⟩
    rw [tripConjugate_apply, ← permLanguage_codingLanguage_trip, factorComplexity_permLanguage]
  · refine ⟨fun m ↦ 1 - seq₁ m, fun n ↦ ?_⟩
    rw [tripConjugate_apply, tripTwin_apply, ← permLanguage_codingLanguage_trip,
      factorComplexity_permLanguage, ← revLanguage_codingLanguage_trip,
      factorComplexity_revLanguage]
/-- Pulls back a rationally independent point and Farey sequence along `TripEquiv t₁ t₂`,
preserving `factorComplexity`. -/
theorem exists_eq_factorComplexity_isFareySeq_of_tripEquiv {t₁ t₂ : TripTriple}
    (h : TripEquiv t₁ t₂) {x₂ : Fin 3 → ℝ} (htri₂ : x₂ ∈ projectiveTriangle)
    (hli₂ : LinearIndependent ℚ x₂) {seq₂ : ℕ → Fin 2}
    (hseq₂ : IsFareySeq t₂.1 t₂.2.1 t₂.2.2 x₂ seq₂) :
    ∃ (x₁ : Fin 3 → ℝ) (seq₁ : ℕ → Fin 2),
      x₁ ∈ projectiveTriangle ∧ LinearIndependent ℚ x₁ ∧
      IsFareySeq t₁.1 t₁.2.1 t₁.2.2 x₁ seq₁ ∧
      ∀ n : ℕ,
        factorComplexity (codingLanguage (fun m ↦ tripSubst t₂.1 t₂.2.1 t₂.2.2 (seq₂ m))) n =
        factorComplexity (codingLanguage (fun m ↦ tripSubst t₁.1 t₁.2.1 t₁.2.2 (seq₁ m))) n := by
  rcases t₁ with ⟨σ, τ₀, τ₁⟩; rcases h with ⟨ρ, rfl | rfl⟩
  · refine ⟨permMatrix (ρ⁻¹) *ᵥ x₂, seq₂,
      (permMatrix_mulVec_mem_projectiveTriangle_iff _ _).2 htri₂,
      (linearIndependent_permMatrix_iff _ _).2 hli₂, ?_, fun n ↦ ?_⟩
    · rw [← isFareySeq_tripConjugate_iff ρ, permMatrix_mulVec_cancel]
      simpa only [tripConjugate_apply] using hseq₂
    · rw [tripConjugate_apply, ← permLanguage_codingLanguage_trip, factorComplexity_permLanguage]
  · have hsub : ∀ b : Fin 2, 1 - (1 - b) = b := fun b ↦ by fin_cases b <;> decide
    refine ⟨permMatrix (ρ⁻¹) *ᵥ x₂, fun m ↦ 1 - seq₂ m,
      (permMatrix_mulVec_mem_projectiveTriangle_iff _ _).2 htri₂,
      (linearIndependent_permMatrix_iff _ _).2 hli₂, ?_, fun n ↦ ?_⟩
    · have h1 : IsFareySeq (σ * perm13) (perm12 * τ₁) (perm12 * τ₀)
          (permMatrix (ρ⁻¹) *ᵥ x₂) seq₂ := by
        rw [← isFareySeq_tripConjugate_iff ρ, permMatrix_mulVec_cancel]
        simpa only [tripConjugate_apply, tripTwin_apply] using hseq₂
      rw [← isFareySeq_tripTwin_iff σ τ₀ τ₁
        ((permMatrix_mulVec_mem_projectiveTriangle_iff _ _).2 htri₂)]
      simpa only [hsub] using h1
    · rw [tripConjugate_apply, tripTwin_apply, ← permLanguage_codingLanguage_trip,
        factorComplexity_permLanguage]
      dsimp only
      rw [show (fun m ↦ tripSubst (σ * perm13) (perm12 * τ₁) (perm12 * τ₀) (seq₂ m)) =
          fun m ↦ tripSubst (σ * perm13) (perm12 * τ₁) (perm12 * τ₀) (1 - (1 - seq₂ m)) by
        simp only [hsub], ← revLanguage_codingLanguage_trip, factorComplexity_revLanguage]
/-- Explicit counterexample for the Appendix typo in Class 6 (`(e, 132, e)^*`, row 2 col 5,
`L2909`): the true twin conjugate is `(23, 13, 23)`, whereas `(23, 123, 132)` lies in Class 13. -/
theorem counterexample_appendix_item6_row2_col5 :
    tripConjugate perm123 (tripTwin (1, perm132, 1)) = (perm23, perm13, perm23) ∧
      (perm23, perm13, perm23) ≠ (perm23, perm123, perm132) ∧
      ¬ TripEquiv (1, perm132, 1) (perm23, perm123, perm132) ∧
      TripEquiv (1, perm12, perm13) (perm23, perm123, perm132) := by
  have he0 : (1 : Equiv.Perm (Fin 3)) = perm6 0 := rfl; have he1 : perm12 = perm6 1 := rfl
  have he2 : perm13 = perm6 2 := rfl; have he3 : perm23 = perm6 3 := rfl
  have he4 : perm123 = perm6 4 := rfl; have he5 : perm132 = perm6 5 := rfl
  refine ⟨?_, ?_, ?_, ⟨perm23, Or.inl ?_⟩⟩
  · simp only [tripConjugate_apply, tripTwin_apply]
    rw [he0, he1, he2, he3, he4, he5]; simp only [perm6_mul, perm6_inv]; rfl
  · intro h; have h1 := congrArg (fun t : TripTriple ↦ t.2.1) h
    dsimp only at h1; rw [he2, he4] at h1; exact absurd (perm6_inj h1) (by decide)
  · rintro ⟨ρ, h | h⟩ <;> obtain ⟨j, rfl⟩ := perm6_surjective ρ <;>
      simp only [tripConjugate_apply, tripTwin_apply, he0, he1, he2, he3, he4, he5,
        perm6_mul, perm6_inv, Prod.mk.injEq] at h
    · have h1 : mul6 j 0 = 3 := perm6_inj h.1.symm
      have h2 : mul6 5 (inv6 j) = 4 := perm6_inj h.2.1.symm
      revert j h1 h2; decide
    · have h1 : mul6 j (mul6 0 2) = 3 := perm6_inj h.1.symm
      have h2 : mul6 (mul6 1 0) (inv6 j) = 4 := perm6_inj h.2.1.symm
      revert j h1 h2; decide
  · simp only [tripConjugate_apply, he0, he1, he2, he3, he4, he5, perm6_mul, perm6_inv]; rfl

end EquivalenceClasses

end Papers.arxiv_2410_02032
