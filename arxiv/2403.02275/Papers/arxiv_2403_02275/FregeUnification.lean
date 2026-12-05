module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svyatoslav Gryaznov, Navid Talebanfard,
   "Bounded-Depth Frege Lower Bounds for Random 3-CNFs via Deterministic Restrictions",
   arXiv:2403.02275, https://arxiv.org/abs/2403.02275. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02275.Frege
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith

/-!
# DAG Unification and Subformula-Count Reduction for Frege Proofs

Formalizes **Proposition 3** (`prop:l bound implies steps`, cf. Krajíček 1995 Lemma 4.4.6,
`new1.tex:147-149`) of S. Gryaznov and N. Talebanfard, *Bounded-Depth Frege Lower Bounds for Random
3-CNFs via Deterministic Restrictions* (`arXiv:2403.02275`):

* Any depth-`k` `P`-Frege refutation `π` of a 3-CNF `F` yields another depth-`k` `P`-Frege
  refutation `π'` of `F` with `ℓ(π') ≤ C_P * κ(π) + 10 * |F| + 2`, proved constructively via
  most-general term unification on `BFormula (V ⊕ ℕ)`.
-/

public section

namespace Papers.arxiv_2403_02275

open Cslib.Logic.PL Finset BFormula

section Unification

variable {V : Type*}

/-- Substitute only the fresh schematic variables `Sum.inr x` in `BFormula (V ⊕ ℕ)`. -/
private def substFresh (θ : ℕ → BFormula (V ⊕ ℕ)) : BFormula (V ⊕ ℕ) → BFormula (V ⊕ ℕ) :=
  BFormula.subst (Sum.elim (fun v => BFormula.var (Sum.inl v)) θ)

/-- Ground fresh variables `Sum.inr x` using `σ : ℕ → BFormula V`, leaving `Sum.inl v` as
`var v`. -/
private def groundFresh (σ : ℕ → BFormula V) : BFormula (V ⊕ ℕ) → BFormula V :=
  BFormula.subst (Sum.elim BFormula.var σ)

/-- Embed `BFormula V` into `BFormula (V ⊕ ℕ)`. -/
private def liftOrig : BFormula V → BFormula (V ⊕ ℕ) :=
  BFormula.subst (fun v => BFormula.var (Sum.inl v))

private theorem groundFresh_liftOrig (σ : ℕ → BFormula V) (f : BFormula V) :
    groundFresh σ (liftOrig f) = f := by
  simp only [groundFresh, liftOrig, BFormula.subst_subst]
  change f.subst BFormula.var = f
  exact BFormula.subst_var f

private theorem substFresh_liftOrig (θ : ℕ → BFormula (V ⊕ ℕ)) (f : BFormula V) :
    substFresh θ (liftOrig f) = liftOrig f := by
  simp only [substFresh, liftOrig, BFormula.subst_subst]
  rfl

private theorem substFresh_substFresh (θ₁ θ₂ : ℕ → BFormula (V ⊕ ℕ)) (f : BFormula (V ⊕ ℕ)) :
    substFresh θ₂ (substFresh θ₁ f) = substFresh (fun x => substFresh θ₂ (θ₁ x)) f := by
  simp only [substFresh, BFormula.subst_subst]
  congr 1; funext u; cases u <;> rfl

private theorem groundFresh_substFresh (σ : ℕ → BFormula V) (θ : ℕ → BFormula (V ⊕ ℕ))
    (f : BFormula (V ⊕ ℕ)) :
    groundFresh σ (substFresh θ f) = groundFresh (fun x => groundFresh σ (θ x)) f := by
  simp only [groundFresh, substFresh, BFormula.subst_subst]
  congr 1; funext u; cases u <;> rfl

private theorem size_groundFresh_ge_of_mem_vars [DecidableEq V] {σ : ℕ → BFormula V}
    {f : BFormula (V ⊕ ℕ)} {x : ℕ} (hx : Sum.inr x ∈ f.vars) :
    (σ x).size ≤ (groundFresh σ f).size := by
  induction f with
  | const _ => simp at hx
  | var u =>
    simp only [BFormula.vars_var, Finset.mem_singleton] at hx
    subst hx; exact le_rfl
  | neg a ih =>
    have h := ih hx
    simp [groundFresh] at h ⊢; omega
  | or a b iha ihb =>
    rcases Finset.mem_union.1 hx with hxa | hxb
    · have h := iha hxa
      simp [groundFresh] at h ⊢; omega
    · have h := ihb hxb
      simp [groundFresh] at h ⊢; omega

private theorem size_groundFresh_gt_of_mem_vars_ne [DecidableEq V] {σ : ℕ → BFormula V}
    {f : BFormula (V ⊕ ℕ)} {x : ℕ} (hx : Sum.inr x ∈ f.vars)
    (hne : f ≠ BFormula.var (Sum.inr x)) :
    (σ x).size < (groundFresh σ f).size := by
  cases f with
  | const _ => simp at hx
  | var u =>
    simp only [BFormula.vars_var, Finset.mem_singleton] at hx
    subst hx; exact absurd rfl hne
  | neg a =>
    have h := size_groundFresh_ge_of_mem_vars (σ := σ) (f := a) hx
    simp [groundFresh] at h ⊢; omega
  | or a b =>
    rcases Finset.mem_union.1 hx with hxa | hxb
    · have h := size_groundFresh_ge_of_mem_vars (σ := σ) hxa
      have hb := (groundFresh σ b).size_pos
      simp [groundFresh] at h hb ⊢; omega
    · have h := size_groundFresh_ge_of_mem_vars (σ := σ) hxb
      have ha := (groundFresh σ a).size_pos
      simp [groundFresh] at h ha ⊢; omega

private def replaceFresh (x : ℕ) (t : BFormula (V ⊕ ℕ)) : BFormula (V ⊕ ℕ) → BFormula (V ⊕ ℕ) :=
  substFresh (fun y => if y = x then t else BFormula.var (Sum.inr y))

private theorem replaceFresh_of_notMem [DecidableEq V] {x : ℕ} {t f : BFormula (V ⊕ ℕ)}
    (hx : Sum.inr x ∉ f.vars) : replaceFresh x t f = f := by
  have : replaceFresh x t f = f.subst BFormula.var := by
    apply BFormula.subst_congr
    intro u hu
    cases u with
    | inl v => rfl
    | inr y =>
      have hne : y ≠ x := fun h => hx (h ▸ hu)
      simp [hne]
  simpa using this

private theorem vars_subset_of_mem_subformulas [DecidableEq V]
    {a b : BFormula (V ⊕ ℕ)} (hab : a ∈ b.subformulas) : a.vars ⊆ b.vars := by
  induction b with
  | const _ =>
    simp only [BFormula.subformulas_const, Finset.mem_singleton] at hab
    subst hab; exact Subset.rfl
  | var _ =>
    simp only [BFormula.subformulas_var, Finset.mem_singleton] at hab
    subst hab; exact Subset.rfl
  | neg a' ih =>
    rcases Finset.mem_insert.1 hab with rfl | hab
    · exact Subset.rfl
    · exact ih hab
  | or a' b' iha ihb =>
    rcases Finset.mem_insert.1 hab with rfl | hab
    · exact Subset.rfl
    · rcases Finset.mem_union.1 hab with h | h
      · exact (iha h).trans Finset.subset_union_left
      · exact (ihb h).trans Finset.subset_union_right

private theorem subformulas_replaceFresh_subset [DecidableEq V] {S : Finset (BFormula (V ⊕ ℕ))}
    (hclosed : ∀ f ∈ S, f.subformulas ⊆ S) {x : ℕ} {t : BFormula (V ⊕ ℕ)}
    (htS : t ∈ S) (hnot : Sum.inr x ∉ t.vars) {f : BFormula (V ⊕ ℕ)} (hfS : f ∈ S) :
    (replaceFresh x t f).subformulas ⊆ S.image (replaceFresh x t) := by
  induction f with
  | const b =>
    intro u hu
    simp only [replaceFresh, substFresh, BFormula.subst_const, BFormula.subformulas_const,
      Finset.mem_singleton] at hu
    subst hu
    exact Finset.mem_image.2 ⟨BFormula.const b, hfS, rfl⟩
  | var u =>
    cases u with
    | inl v =>
      intro w hw
      simp only [replaceFresh, substFresh, BFormula.subst_var_apply, Sum.elim_inl,
        BFormula.subformulas_var, Finset.mem_singleton] at hw
      subst hw
      exact Finset.mem_image.2 ⟨BFormula.var (Sum.inl v), hfS, rfl⟩
    | inr y =>
      by_cases hyx : y = x
      · subst hyx
        simp only [replaceFresh, substFresh, BFormula.subst_var_apply, Sum.elim_inr, ↓reduceIte]
        intro w hw
        have hwS : w ∈ S := hclosed t htS hw
        have hwnot : Sum.inr y ∉ w.vars := fun hwy =>
          hnot (vars_subset_of_mem_subformulas hw hwy)
        exact Finset.mem_image.2 ⟨w, hwS, replaceFresh_of_notMem hwnot⟩
      · intro w hw
        simp only [replaceFresh, substFresh, BFormula.subst_var_apply, Sum.elim_inr, hyx,
          ↓reduceIte, BFormula.subformulas_var, Finset.mem_singleton] at hw
        subst hw
        exact Finset.mem_image.2
          ⟨BFormula.var (Sum.inr y), hfS, by simp [replaceFresh, substFresh, hyx]⟩
  | neg a ih =>
    have haS : a ∈ S :=
      hclosed (BFormula.neg a) hfS (Finset.mem_insert_of_mem a.self_mem_subformulas)
    intro w hw
    simp only [replaceFresh, substFresh, BFormula.subst_neg, BFormula.subformulas_neg,
      Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · exact Finset.mem_image.2 ⟨BFormula.neg a, hfS, rfl⟩
    · exact ih haS hw
  | or a b iha ihb =>
    have haS : a ∈ S := hclosed (BFormula.or a b) hfS
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ a.self_mem_subformulas))
    have hbS : b ∈ S := hclosed (BFormula.or a b) hfS
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ b.self_mem_subformulas))
    intro w hw
    simp only [replaceFresh, substFresh, BFormula.subst_or, BFormula.subformulas_or,
      Finset.mem_insert, Finset.mem_union] at hw
    rcases hw with rfl | hwa | hwb
    · exact Finset.mem_image.2 ⟨BFormula.or a b, hfS, rfl⟩
    · exact iha haS hwa
    · exact ihb hbS hwb

/-- Unification engine: given a subformula-closed set `S`, equations `E ⊆ S × S`, and a ground
unifier `σ`, returns a fresh-variable substitution `θ` factoring `σ` that unifies `E` while
preserving subformula closure inside `S.image (substFresh θ)`. -/
private theorem unify_exists [DecidableEq V] (σ : ℕ → BFormula V) :
    ∀ (n m : ℕ) (S : Finset (BFormula (V ⊕ ℕ)))
      (E : List (BFormula (V ⊕ ℕ) × BFormula (V ⊕ ℕ))),
      #S = n →
      (E.map fun p => p.1.size + p.2.size).sum = m →
      (∀ f ∈ S, f.subformulas ⊆ S) →
      (∀ p ∈ E, p.1 ∈ S ∧ p.2 ∈ S) →
      (∀ p ∈ E, groundFresh σ p.1 = groundFresh σ p.2) →
      ∃ θ : ℕ → BFormula (V ⊕ ℕ),
        (∀ f, groundFresh σ (substFresh θ f) = groundFresh σ f) ∧
        (∀ p ∈ E, substFresh θ p.1 = substFresh θ p.2) ∧
        (∀ f ∈ S, (substFresh θ f).subformulas ⊆ S.image (substFresh θ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ihn =>
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ihm =>
      intro S E hSn hEm hclosed hES hEσ
      by_cases hall : ∀ p ∈ E, p.1 = p.2
      · refine ⟨fun y => BFormula.var (Sum.inr y), ?_, ?_, ?_⟩
        · intro f
          have hid : substFresh (fun y => BFormula.var (Sum.inr y)) f = f := by
            have : Sum.elim (fun v : V => BFormula.var (Sum.inl v))
                (fun y : ℕ => BFormula.var (Sum.inr y)) = BFormula.var := by
              funext u; cases u <;> rfl
            simp [substFresh, this]
          rw [hid]
        · intro p hp
          rw [hall p hp]
        · intro f hf
          have hid : ∀ g : BFormula (V ⊕ ℕ),
              substFresh (fun y => BFormula.var (Sum.inr y)) g = g := by
            intro g
            have : Sum.elim (fun v : V => BFormula.var (Sum.inl v))
                (fun y : ℕ => BFormula.var (Sum.inr y)) = BFormula.var := by
              funext u; cases u <;> rfl
            simp [substFresh, this]
          rw [hid f]
          intro w hw
          exact Finset.mem_image.2 ⟨w, hclosed f hf hw, hid w⟩
      · push Not at hall
        obtain ⟨⟨u, v⟩, huvE, huvNe⟩ := hall
        obtain ⟨E₁, E₂, rfl⟩ := List.append_of_mem huvE
        have hσeq : groundFresh σ u = groundFresh σ v := hEσ (u, v) (by simp)
        have huS : u ∈ S := (hES (u, v) (by simp)).1
        have hvS : v ∈ S := (hES (u, v) (by simp)).2
        -- Single factored elimination helper for `var (Sum.inr x) = t`.
        have elimVar : ∀ (x : ℕ) (t : BFormula (V ⊕ ℕ)),
            BFormula.var (Sum.inr x) ∈ S → t ∈ S →
            BFormula.var (Sum.inr x) ≠ t →
            groundFresh σ (BFormula.var (Sum.inr x)) = groundFresh σ t →
            ∃ θ : ℕ → BFormula (V ⊕ ℕ),
              (∀ f, groundFresh σ (substFresh θ f) = groundFresh σ f) ∧
              (∀ p ∈ E₁ ++ (u, v) :: E₂, substFresh θ p.1 = substFresh θ p.2) ∧
              (∀ f ∈ S, (substFresh θ f).subformulas ⊆ S.image (substFresh θ)) := by
          intro x t hxS htS hne hσxt
          have hnot : Sum.inr x ∉ t.vars := by
            intro hmem
            have hlt := size_groundFresh_gt_of_mem_vars_ne (σ := σ) hmem hne.symm
            have heq : (σ x).size = (groundFresh σ t).size := congrArg BFormula.size hσxt
            omega
          let r := replaceFresh x t
          let S' := S.image r
          let E' := (E₁ ++ (u, v) :: E₂).map fun p => (r p.1, r p.2)
          have hr_same : r (BFormula.var (Sum.inr x)) = r t := by
            have hr1 : r (BFormula.var (Sum.inr x)) = t := by
              simp [r, replaceFresh, substFresh]
            rw [hr1]
            exact (replaceFresh_of_notMem hnot).symm
          have hS'lt : #S' < n := by
            rw [← hSn]
            have hsub : S' ⊆ (S.erase (BFormula.var (Sum.inr x))).image r := by
              intro w hw
              obtain ⟨a, haS, rfl⟩ := Finset.mem_image.1 hw
              by_cases hax : a = BFormula.var (Sum.inr x)
              · subst hax
                exact Finset.mem_image.2 ⟨t, Finset.mem_erase.2 ⟨hne.symm, htS⟩, hr_same.symm⟩
              · exact Finset.mem_image.2 ⟨a, Finset.mem_erase.2 ⟨hax, haS⟩, rfl⟩
            exact (Finset.card_le_card hsub).trans_lt
              (Finset.card_image_le.trans_lt (Finset.card_erase_lt_of_mem hxS))
          have hground_r : ∀ f, groundFresh σ (r f) = groundFresh σ f := by
            intro f
            change groundFresh σ (replaceFresh x t f) = groundFresh σ f
            rw [replaceFresh, groundFresh_substFresh]
            congr 1; funext y
            by_cases hyx : y = x
            · subst hyx; simpa [groundFresh] using hσxt.symm
            · simp [hyx, groundFresh]
          have hclosed' : ∀ f ∈ S', f.subformulas ⊆ S' := by
            intro f hf
            obtain ⟨a, haS, rfl⟩ := Finset.mem_image.1 hf
            exact subformulas_replaceFresh_subset hclosed htS hnot haS
          have hES' : ∀ p ∈ E', p.1 ∈ S' ∧ p.2 ∈ S' := by
            intro p hp
            obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
            exact ⟨Finset.mem_image_of_mem _ (hES q hq).1,
              Finset.mem_image_of_mem _ (hES q hq).2⟩
          have hEσ' : ∀ p ∈ E', groundFresh σ p.1 = groundFresh σ p.2 := by
            intro p hp
            obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
            rw [hground_r, hground_r]; exact hEσ q hq
          obtain ⟨θ', hθ'g, hθ'E, hθ'S⟩ := ihn #S' hS'lt _ S' E' rfl rfl hclosed' hES' hEσ'
          refine ⟨fun y => substFresh θ' (if y = x then t else BFormula.var (Sum.inr y)),
            ?_, ?_, ?_⟩
          · intro f
            have hcomp : substFresh (fun y => substFresh θ'
                (if y = x then t else BFormula.var (Sum.inr y))) f =
                substFresh θ' (r f) := (substFresh_substFresh _ _ f).symm
            rw [hcomp, hθ'g, hground_r]
          · intro p hp
            have hcomp : ∀ g, substFresh (fun y => substFresh θ'
                (if y = x then t else BFormula.var (Sum.inr y))) g =
                substFresh θ' (r g) := fun g => (substFresh_substFresh _ _ g).symm
            rw [hcomp, hcomp]
            exact hθ'E (r p.1, r p.2) (List.mem_map.2 ⟨p, hp, rfl⟩)
          · intro f hf
            have hcomp : ∀ g, substFresh (fun y => substFresh θ'
                (if y = x then t else BFormula.var (Sum.inr y))) g =
                substFresh θ' (r g) := fun g => (substFresh_substFresh _ _ g).symm
            rw [hcomp]
            refine (hθ'S (r f) (Finset.mem_image_of_mem _ hf)).trans ?_
            intro w hw
            obtain ⟨a, haS', rfl⟩ := Finset.mem_image.1 hw
            obtain ⟨b, hbS, rfl⟩ := Finset.mem_image.1 haS'
            exact Finset.mem_image.2 ⟨b, hbS, hcomp b⟩
        cases u with
        | const b₁ =>
          cases v with
          | const b₂ =>
            simp only [groundFresh, BFormula.subst_const, BFormula.const.injEq] at hσeq
            exact absurd (congrArg BFormula.const hσeq) huvNe
          | var y =>
            cases y with
            | inl _ => simp [groundFresh] at hσeq
            | inr x => exact elimVar x (BFormula.const b₁) hvS huS huvNe.symm hσeq.symm
          | neg _ => simp [groundFresh] at hσeq
          | or _ _ => simp [groundFresh] at hσeq
        | var ux =>
          cases ux with
          | inl v₁ =>
            cases v with
            | const _ => simp [groundFresh] at hσeq
            | var vy =>
              cases vy with
              | inl v₂ =>
                simp only [groundFresh, BFormula.subst_var_apply, Sum.elim_inl,
                  BFormula.var.injEq] at hσeq
                exact absurd (congrArg (fun z => BFormula.var (Sum.inl z)) hσeq) huvNe
              | inr x => exact elimVar x (BFormula.var (Sum.inl v₁)) hvS huS huvNe.symm hσeq.symm
            | neg _ => simp [groundFresh] at hσeq
            | or _ _ => simp [groundFresh] at hσeq
          | inr x => exact elimVar x v huS hvS huvNe hσeq
        | neg u' =>
          cases v with
          | const _ => simp [groundFresh] at hσeq
          | var vy =>
            cases vy with
            | inl _ => simp [groundFresh] at hσeq
            | inr x => exact elimVar x (BFormula.neg u') hvS huS huvNe.symm hσeq.symm
          | neg v' =>
            let E' := E₁ ++ (u', v') :: E₂
            have hm_lt : (E'.map fun p => p.1.size + p.2.size).sum < m := by
              rw [← hEm]
              simp [E', List.map_append, List.map_cons, List.sum_append, List.sum_cons]
              omega
            have hu'S : u' ∈ S := hclosed _ huS (Finset.mem_insert_of_mem u'.self_mem_subformulas)
            have hv'S : v' ∈ S := hclosed _ hvS (Finset.mem_insert_of_mem v'.self_mem_subformulas)
            have hES' : ∀ p ∈ E', p.1 ∈ S ∧ p.2 ∈ S := by
              intro p hp
              simp only [E', List.mem_append, List.mem_cons] at hp
              rcases hp with h | rfl | h
              · exact hES p (List.mem_append_left _ h)
              · exact ⟨hu'S, hv'S⟩
              · exact hES p (List.mem_append_right _ (List.mem_cons_of_mem _ h))
            have hEσ' : ∀ p ∈ E', groundFresh σ p.1 = groundFresh σ p.2 := by
              intro p hp
              simp only [E', List.mem_append, List.mem_cons] at hp
              rcases hp with h | rfl | h
              · exact hEσ p (List.mem_append_left _ h)
              · simp only [groundFresh, BFormula.subst_neg, BFormula.neg.injEq] at hσeq
                exact hσeq
              · exact hEσ p (List.mem_append_right _ (List.mem_cons_of_mem _ h))
            obtain ⟨θ, hθg, hθE, hθS⟩ := ihm _ hm_lt S E' hSn rfl hclosed hES' hEσ'
            refine ⟨θ, hθg, ?_, hθS⟩
            intro p hp
            simp only [List.mem_append, List.mem_cons] at hp
            rcases hp with h | rfl | h
            · exact hθE p (List.mem_append_left _ h)
            · exact congrArg BFormula.neg (hθE (u', v') (by simp [E']))
            · exact hθE p (List.mem_append_right _ (List.mem_cons_of_mem _ h))
          | or _ _ => simp [groundFresh] at hσeq
        | or u₁ u₂ =>
          cases v with
          | const _ => simp [groundFresh] at hσeq
          | var vy =>
            cases vy with
            | inl _ => simp [groundFresh] at hσeq
            | inr x => exact elimVar x (BFormula.or u₁ u₂) hvS huS huvNe.symm hσeq.symm
          | neg _ => simp [groundFresh] at hσeq
          | or v₁ v₂ =>
            let E' := E₁ ++ (u₁, v₁) :: (u₂, v₂) :: E₂
            have hm_lt : (E'.map fun p => p.1.size + p.2.size).sum < m := by
              rw [← hEm]
              simp [E', List.map_append, List.map_cons, List.sum_append, List.sum_cons]
              omega
            have hu₁S : u₁ ∈ S := hclosed _ huS
              (Finset.mem_insert_of_mem (Finset.mem_union_left _ u₁.self_mem_subformulas))
            have hu₂S : u₂ ∈ S := hclosed _ huS
              (Finset.mem_insert_of_mem (Finset.mem_union_right _ u₂.self_mem_subformulas))
            have hv₁S : v₁ ∈ S := hclosed _ hvS
              (Finset.mem_insert_of_mem (Finset.mem_union_left _ v₁.self_mem_subformulas))
            have hv₂S : v₂ ∈ S := hclosed _ hvS
              (Finset.mem_insert_of_mem (Finset.mem_union_right _ v₂.self_mem_subformulas))
            have hES' : ∀ p ∈ E', p.1 ∈ S ∧ p.2 ∈ S := by
              intro p hp
              simp only [E', List.mem_append, List.mem_cons] at hp
              rcases hp with h | rfl | rfl | h
              · exact hES p (List.mem_append_left _ h)
              · exact ⟨hu₁S, hv₁S⟩
              · exact ⟨hu₂S, hv₂S⟩
              · exact hES p (List.mem_append_right _ (List.mem_cons_of_mem _ h))
            have hEσ' : ∀ p ∈ E', groundFresh σ p.1 = groundFresh σ p.2 := by
              intro p hp
              simp only [E', List.mem_append, List.mem_cons] at hp
              rcases hp with h | rfl | rfl | h
              · exact hEσ p (List.mem_append_left _ h)
              · simp only [groundFresh, BFormula.subst_or, BFormula.or.injEq] at hσeq
                exact hσeq.1
              · simp only [groundFresh, BFormula.subst_or, BFormula.or.injEq] at hσeq
                exact hσeq.2
              · exact hEσ p (List.mem_append_right _ (List.mem_cons_of_mem _ h))
            obtain ⟨θ, hθg, hθE, hθS⟩ := ihm _ hm_lt S E' hSn rfl hclosed hES' hEσ'
            refine ⟨θ, hθg, ?_, hθS⟩
            intro p hp
            simp only [List.mem_append, List.mem_cons] at hp
            rcases hp with h | rfl | h
            · exact hθE p (List.mem_append_left _ h)
            · exact congrArg₂ BFormula.or (hθE (u₁, v₁) (by simp [E']))
                (hθE (u₂, v₂) (by simp [E']))
            · exact hθE p (List.mem_append_right _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))

end Unification

/-- **Proposition 3 (`prop:l bound implies steps`, cf. Krajíček 1995 Lemma 4.4.6,
`new1.tex:147-149`)**: For any Frege system `P`, there exists a constant `C_P` (depending only on
`P`) such that for every 3-CNF `F` (every clause has at most 3 literals) and every depth-`k`
`P`-refutation `π` of `F`, there exists another depth-`k` `P`-refutation `π'` of `F` with
`ℓ(π') ≤ C_P * κ(π) + 10 * |F| + 2`. -/
theorem frege_subformula_bound_of_steps (P : FregeSystem) :
    ∃ C_P : ℕ, 1 ≤ C_P ∧
      ∀ {V : Type*} [DecidableEq V] {F : CNF V} (_h3 : ∀ c ∈ F, c.length ≤ 3)
        {π : List (BFormula V)},
        IsFregeRefutation P.rules (cnfToBFormulaSet F) π →
        ∃ π' : List (BFormula V),
          IsFregeRefutation P.rules (cnfToBFormulaSet F) π' ∧
          proofAltDepth π' ≤ proofAltDepth π ∧
          proofSteps π' = proofSteps π ∧
          proofSubformulaCount π' ≤ C_P * proofSteps π + 10 * F.length + 2 := by
  classical
  let ruleSize (r : FregeRule) : ℕ :=
    r.concl.size + (r.premises.map BFormula.size).sum
  let C_P : ℕ := P.rules.foldr (fun r acc => max (ruleSize r) acc) 1
  have hCP1 : 1 ≤ C_P := by
    suffices ∀ l : List FregeRule, 1 ≤ l.foldr (fun r acc => max (ruleSize r) acc) 1 from this _
    intro l; induction l with
    | nil => exact le_rfl
    | cons _ _ ih => exact ih.trans (le_max_right _ _)
  have hrule_le : ∀ r ∈ P.rules, ruleSize r ≤ C_P := by
    intro r hr
    suffices ∀ l : List FregeRule, ∀ x ∈ l,
        ruleSize x ≤ l.foldr (fun y acc => max (ruleSize y) acc) 1 from this P.rules r hr
    intro l; induction l with
    | nil => simp
    | cons a rest ih =>
      intro x hx; rcases List.mem_cons.1 hx with rfl | hx
      · exact le_max_left _ _
      · exact (ih x hx).trans (le_max_right _ _)
  refine ⟨C_P, hCP1, ?_⟩
  intro V _ F h3 π ⟨hπ, hbot⟩
  let freshRule (i : Fin π.length) (f : BFormula ℕ) : BFormula (V ⊕ ℕ) :=
    f.subst (fun v => BFormula.var (Sum.inr (Nat.pair i.1 v)))
  have hstep_data : ∀ i : Fin π.length,
      ∃ (line : BFormula (V ⊕ ℕ)) (αi : ℕ → BFormula V)
        (prems : List (BFormula (V ⊕ ℕ) × Fin π.length)),
        (∀ q ∈ prems, q.2 < i) ∧
        ((∃ c ∈ F, line = liftOrig (clauseToBFormula c) ∧ π[i.1] = clauseToBFormula c ∧
          prems = []) ∨
          (∃ r ∈ P.rules, line = freshRule i r.concl ∧ π[i.1] = r.concl.subst αi ∧
            (∀ p ∈ r.premises, ∃ j : Fin π.length, (freshRule i p, j) ∈ prems ∧
              j < i ∧ π[j.1] = p.subst αi) ∧
            (∀ q ∈ prems, ∃ p ∈ r.premises, q.1 = freshRule i p ∧ π[q.2.1] = p.subst αi))) := by
    intro i
    rcases hπ i with hax | ⟨r, hrP, α, hconcl, hprem⟩
    · obtain ⟨c, hcF, hcEq⟩ := hax
      exact ⟨liftOrig (clauseToBFormula c), fun _ => BFormula.const false, [],
        by simp, Or.inl ⟨c, hcF, rfl, hcEq, rfl⟩⟩
    · choose jfn hjlt hjEq using hprem
      let prems : List (BFormula (V ⊕ ℕ) × Fin π.length) :=
        r.premises.attach.map fun p => (freshRule i p.1, jfn p.1 p.2)
      refine ⟨freshRule i r.concl, α, prems, ?_, Or.inr ⟨r, hrP, rfl, hconcl, ?_, ?_⟩⟩
      · intro q hq
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 hq
        exact hjlt p.1 p.2
      · intro p hp
        refine ⟨jfn p hp, ?_, hjlt p hp, hjEq p hp⟩
        exact List.mem_map.2 ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩
      · intro q hq
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 hq
        exact ⟨p.1, p.2, rfl, hjEq p.1 p.2⟩
  choose line αstep prems _ hdata using hstep_data
  let σ : ℕ → BFormula V := fun k =>
    let p := Nat.unpair k
    if hi : p.1 < π.length then αstep ⟨p.1, hi⟩ p.2 else BFormula.const false
  have hground_fresh : ∀ (i : Fin π.length) (f : BFormula ℕ),
      groundFresh σ (freshRule i f) = f.subst (αstep i) := by
    intro i f
    simp only [groundFresh, freshRule, BFormula.subst_subst]
    congr 1; funext v
    simp [σ, Nat.unpair_pair, i.2]
  have hground_line : ∀ i : Fin π.length, groundFresh σ (line i) = π[i.1] := by
    intro i
    rcases hdata i with ⟨c, -, hline, hπi, -⟩ | ⟨r, -, hline, hπi, -⟩
    · rw [hline, groundFresh_liftOrig, hπi]
    · rw [hline, hground_fresh, hπi]
  obtain ⟨i₀val, hi₀, hi₀Eq⟩ := List.getElem_of_mem hbot
  let i₀ : Fin π.length := ⟨i₀val, hi₀⟩
  let S_F : Finset (BFormula (V ⊕ ℕ)) :=
    F.toFinset.biUnion fun c => (liftOrig (clauseToBFormula c)).subformulas
  let S_step (i : Fin π.length) : Finset (BFormula (V ⊕ ℕ)) :=
    (line i).subformulas ∪ (prems i).toFinset.biUnion fun q => q.1.subformulas
  let S₀ : Finset (BFormula (V ⊕ ℕ)) :=
    insert (BFormula.const false) (S_F ∪ (Finset.univ : Finset (Fin π.length)).biUnion S_step)
  have hS₀_closed : ∀ f ∈ S₀, f.subformulas ⊆ S₀ := by
    intro f hf w hw
    rcases Finset.mem_insert.1 hf with rfl | hf
    · simp only [BFormula.subformulas_const, Finset.mem_singleton] at hw
      exact hw ▸ Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      rcases Finset.mem_union.1 hf with hfF | hfSt
      · apply Finset.mem_union_left
        obtain ⟨c, hc, hfc⟩ := Finset.mem_biUnion.1 hfF
        exact Finset.mem_biUnion.2 ⟨c, hc, BFormula.subformulas_trans hw hfc⟩
      · apply Finset.mem_union_right
        obtain ⟨i, -, hfi⟩ := Finset.mem_biUnion.1 hfSt
        refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ?_⟩
        rcases Finset.mem_union.1 hfi with hfl | hfp
        · exact Finset.mem_union_left _ (BFormula.subformulas_trans hw hfl)
        · obtain ⟨q, hq, hfq⟩ := Finset.mem_biUnion.1 hfp
          exact Finset.mem_union_right _
            (Finset.mem_biUnion.2 ⟨q, hq, BFormula.subformulas_trans hw hfq⟩)
  have hS_F_card : #S_F ≤ 10 * F.length := by
    calc #S_F ≤ ∑ c ∈ F.toFinset, #(liftOrig (clauseToBFormula c)).subformulas :=
          Finset.card_biUnion_le
      _ ≤ ∑ c ∈ F.toFinset, (liftOrig (clauseToBFormula c)).size :=
          Finset.sum_le_sum fun c _ => BFormula.card_subformulas_le_size _
      _ ≤ ∑ _c ∈ F.toFinset, 10 := by
          refine Finset.sum_le_sum fun c hc => ?_
          have hsz : ∀ f : BFormula V, (liftOrig f).size = f.size := by
            intro f; induction f with
            | const _ => rfl
            | var _ => rfl
            | neg _ ih =>
              change 1 + (liftOrig _).size = 1 + _
              rw [ih]
            | or _ _ iha ihb =>
              change 1 + (liftOrig _).size + (liftOrig _).size = 1 + _ + _
              rw [iha, ihb]
          rw [hsz]
          have := size_clauseToBFormula_le c
          have := h3 c (List.mem_toFinset.1 hc)
          omega
      _ = #F.toFinset * 10 := by simp
      _ ≤ F.length * 10 := Nat.mul_le_mul_right 10 (List.toFinset_card_le F)
      _ = 10 * F.length := Nat.mul_comm _ _
  have hS_step_card : ∀ i : Fin π.length, #(S_step i \ S_F) ≤ C_P := by
    intro i
    rcases hdata i with ⟨c, hcF, hline, -, hprems⟩ | ⟨r, hrP, hline, -, -, hprems_in⟩
    · have hsub : S_step i ⊆ S_F := by
        simp only [S_step, hline, hprems, List.toFinset_nil, Finset.biUnion_empty,
          Finset.union_empty]
        intro w hw
        exact Finset.mem_biUnion.2 ⟨c, List.mem_toFinset.2 hcF, hw⟩
      rw [Finset.sdiff_eq_empty_iff_subset.2 hsub, Finset.card_empty]
      exact Nat.zero_le _
    · have hsz_fresh : ∀ f : BFormula ℕ, (freshRule i f).size = f.size := by
        intro f; induction f with
        | const _ => rfl
        | var _ => rfl
        | neg _ ih => simp [freshRule, ih]
        | or _ _ iha ihb => simp [freshRule, iha, ihb]
      have hsub_prem : ((prems i).toFinset.biUnion fun q => q.1.subformulas) ⊆
          r.premises.toFinset.biUnion fun p => (freshRule i p).subformulas := by
        intro w hw
        obtain ⟨q, hq, hwq⟩ := Finset.mem_biUnion.1 hw
        obtain ⟨p, hp, hqEq, -⟩ := hprems_in q (List.mem_toFinset.1 hq)
        exact Finset.mem_biUnion.2 ⟨p, List.mem_toFinset.2 hp, hqEq ▸ hwq⟩
      have hcard_prem : #((prems i).toFinset.biUnion fun q => q.1.subformulas) ≤
          (r.premises.map BFormula.size).sum := by
        calc #((prems i).toFinset.biUnion fun q => q.1.subformulas)
            ≤ #(r.premises.toFinset.biUnion fun p => (freshRule i p).subformulas) :=
              Finset.card_le_card hsub_prem
          _ ≤ ∑ p ∈ r.premises.toFinset, #(freshRule i p).subformulas := Finset.card_biUnion_le
          _ ≤ ∑ p ∈ r.premises.toFinset, p.size := Finset.sum_le_sum fun p _ => by
              rw [← hsz_fresh p]; exact BFormula.card_subformulas_le_size _
          _ ≤ (r.premises.map BFormula.size).sum := by
              induction r.premises with
              | nil => simp
              | cons a rest ih =>
                simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
                by_cases ha : a ∈ rest.toFinset
                · rw [Finset.insert_eq_of_mem ha]; omega
                · rw [Finset.sum_insert ha]; omega
      calc #(S_step i \ S_F) ≤ #(S_step i) := Finset.card_le_card Finset.sdiff_subset
        _ ≤ #(line i).subformulas + #((prems i).toFinset.biUnion fun q => q.1.subformulas) :=
            Finset.card_union_le _ _
        _ ≤ r.concl.size + (r.premises.map BFormula.size).sum := by
            have h1 : #(line i).subformulas ≤ r.concl.size := by
              rw [hline, ← hsz_fresh]; exact BFormula.card_subformulas_le_size _
            omega
        _ ≤ C_P := hrule_le r hrP
  have hS₀_card : #S₀ ≤ C_P * π.length + 10 * F.length + 1 := by
    have hsplit : S_F ∪ (Finset.univ : Finset (Fin π.length)).biUnion S_step =
        S_F ∪ (Finset.univ : Finset (Fin π.length)).biUnion (fun i => S_step i \ S_F) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
      tauto
    calc #S₀ ≤ #(S_F ∪ (Finset.univ : Finset (Fin π.length)).biUnion S_step) + 1 :=
          Finset.card_insert_le _ _
      _ = #(S_F ∪ (Finset.univ : Finset (Fin π.length)).biUnion (fun i => S_step i \ S_F)) + 1 := by
          rw [hsplit]
      _ ≤ #S_F + #((Finset.univ : Finset (Fin π.length)).biUnion (fun i => S_step i \ S_F)) +
        1 := by
          have := Finset.card_union_le S_F
            ((Finset.univ : Finset (Fin π.length)).biUnion (fun i => S_step i \ S_F))
          omega
      _ ≤ 10 * F.length + ∑ i : Fin π.length, #(S_step i \ S_F) + 1 := by
          have := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin π.length)))
            (t := fun i => S_step i \ S_F)
          omega
      _ ≤ 10 * F.length + ∑ _i : Fin π.length, C_P + 1 := by
          have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hS_step_card i
          omega
      _ = C_P * π.length + 10 * F.length + 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_id]
          rw [Nat.mul_comm π.length C_P]; omega
  let E : List (BFormula (V ⊕ ℕ) × BFormula (V ⊕ ℕ)) :=
    (line i₀, BFormula.const false) ::
      (List.finRange π.length).flatMap fun i => (prems i).map fun q => (q.1, line q.2)
  have hES₀ : ∀ p ∈ E, p.1 ∈ S₀ ∧ p.2 ∈ S₀ := by
    have hlineS : ∀ i : Fin π.length, line i ∈ S₀ := fun i =>
      Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
          Finset.mem_union_left _ (line i).self_mem_subformulas⟩))
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨hlineS i₀, Finset.mem_insert_self _ _⟩
    · obtain ⟨i, -, hqi⟩ := List.mem_flatMap.1 hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hqi
      refine ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨q, List.mem_toFinset.2 hq, q.1.self_mem_subformulas⟩)⟩)),
        hlineS q.2⟩
  have hEσ : ∀ p ∈ E, groundFresh σ p.1 = groundFresh σ p.2 := by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [hground_line i₀]; exact hi₀Eq
    · obtain ⟨i, -, hqi⟩ := List.mem_flatMap.1 hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hqi
      rw [hground_line q.2]
      rcases hdata i with ⟨-, -, -, -, hprems⟩ | ⟨r, -, -, -, -, hprems_in⟩
      · simp [hprems] at hq
      · obtain ⟨p', -, hqEq, hπj⟩ := hprems_in q hq
        rw [hqEq, hground_fresh, hπj]
  obtain ⟨θ, hθg, hθE, hθS⟩ := unify_exists σ #S₀ _ S₀ E rfl rfl hS₀_closed hES₀ hEσ
  let ground0 : BFormula (V ⊕ ℕ) → BFormula V := groundFresh (fun _ => BFormula.const false)
  let π' : List (BFormula V) :=
    (List.finRange π.length).map fun i => ground0 (substFresh θ (line i))
  have hπ'_len : π'.length = π.length := by simp [π']
  have hπ'_get : ∀ i : Fin π'.length,
      π'[i.1] = ground0 (substFresh θ (line ⟨i.1, hπ'_len ▸ i.2⟩)) := by
    intro i; simp [π']
  refine ⟨π', ⟨?_, ?_⟩, ?_, hπ'_len, ?_⟩
  · intro i
    rw [hπ'_get i]
    let i' : Fin π.length := ⟨i.1, hπ'_len ▸ i.2⟩
    rcases hdata i' with ⟨c, hcF, hline, -, -⟩ | ⟨r, hrP, hline, -, hprems_all, -⟩
    · left
      refine ⟨c, hcF, ?_⟩
      rw [hline, substFresh_liftOrig]
      exact groundFresh_liftOrig _ _
    · right
      let β : ℕ → BFormula V := fun v => ground0 (θ (Nat.pair i'.1 v))
      have hβ : ∀ f : BFormula ℕ, ground0 (substFresh θ (freshRule i' f)) = f.subst β := by
        intro f
        simp only [ground0, groundFresh, substFresh, freshRule, BFormula.subst_subst]
        congr 1
      refine ⟨r, hrP, β, ?_, ?_⟩
      · rw [hline, hβ]
      · intro p hp
        obtain ⟨j, hqmem, hji, -⟩ := hprems_all p hp
        have hj' : j.1 < π'.length := by omega
        refine ⟨⟨j.1, hj'⟩, hji, ?_⟩
        rw [hπ'_get ⟨j.1, hj'⟩]
        have heq_θ : substFresh θ (freshRule i' p) = substFresh θ (line j) := by
          apply hθE (freshRule i' p, line j)
          refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨i', List.mem_finRange _, ?_⟩)
          exact List.mem_map.2 ⟨(freshRule i' p, j), hqmem, rfl⟩
        rw [← hβ p, heq_θ]
  · have heq_bot : substFresh θ (line i₀) = BFormula.const false :=
      hθE (line i₀, BFormula.const false) List.mem_cons_self
    have : ground0 (substFresh θ (line i₀)) = BFormula.const false := by
      rw [heq_bot]; rfl
    rw [← this]
    exact List.mem_map.2 ⟨i₀, List.mem_finRange _, rfl⟩
  · apply proofAltDepth_le
    intro f hf
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hf
    have h1 : (ground0 (substFresh θ (line i))).altDepth ≤ (substFresh θ (line i)).altDepth := by
      change (BFormula.subst (Sum.elim BFormula.var (fun _ => BFormula.const false))
        (substFresh θ (line i))).altDepth ≤ (substFresh θ (line i)).altDepth
      simpa using BFormula.altDepth_subst_le (Sum.elim BFormula.var (fun _ => BFormula.const false))
        (substFresh θ (line i)) 0
        (fun u _ => by cases u <;> simp)
    have h2 : (substFresh θ (line i)).altDepth ≤ (groundFresh σ (substFresh θ (line i))).altDepth :=
      BFormula.altDepth_le_subst _ _
    rw [hθg, hground_line i] at h2
    exact (h1.trans h2).trans (altDepth_le_proofAltDepth (List.getElem_mem i.2))
  · have hsub_ground0 : ∀ g : BFormula (V ⊕ ℕ),
        (ground0 g).subformulas ⊆ insert (BFormula.const false) (g.subformulas.image ground0) := by
      intro g
      induction g with
      | const b =>
        intro w hw
        simp only [ground0, groundFresh, BFormula.subst_const, BFormula.subformulas_const,
          Finset.mem_singleton] at hw
        subst hw
        exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨BFormula.const b,
          Finset.mem_singleton_self _, rfl⟩)
      | var u =>
        cases u with
        | inl v =>
          intro w hw
          simp only [ground0, groundFresh, BFormula.subst_var_apply, Sum.elim_inl,
            BFormula.subformulas_var, Finset.mem_singleton] at hw
          subst hw
          exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨BFormula.var (Sum.inl v),
            Finset.mem_singleton_self _, rfl⟩)
        | inr x =>
          intro w hw
          simp only [ground0, groundFresh, BFormula.subst_var_apply, Sum.elim_inr,
            BFormula.subformulas_const, Finset.mem_singleton] at hw
          subst hw
          exact Finset.mem_insert_self _ _
      | neg a ih =>
        intro w hw
        simp only [ground0, groundFresh, BFormula.subst_neg, BFormula.subformulas_neg,
          Finset.mem_insert] at hw
        rcases hw with rfl | hw
        · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨BFormula.neg a,
            Finset.mem_insert_self _ _, rfl⟩)
        · rcases Finset.mem_insert.1 (ih hw) with rfl | hw'
          · exact Finset.mem_insert_self _ _
          · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hw'
            exact Finset.mem_insert_of_mem (Finset.mem_image.2
              ⟨t, Finset.mem_insert_of_mem ht, rfl⟩)
      | or a b iha ihb =>
        intro w hw
        simp only [ground0, groundFresh, BFormula.subst_or, BFormula.subformulas_or,
          Finset.mem_insert, Finset.mem_union] at hw
        rcases hw with rfl | hwa | hwb
        · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨BFormula.or a b,
            Finset.mem_insert_self _ _, rfl⟩)
        · rcases Finset.mem_insert.1 (iha hwa) with rfl | hw'
          · exact Finset.mem_insert_self _ _
          · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hw'
            exact Finset.mem_insert_of_mem (Finset.mem_image.2
              ⟨t, Finset.mem_insert_of_mem (Finset.mem_union_left _ ht), rfl⟩)
        · rcases Finset.mem_insert.1 (ihb hwb) with rfl | hw'
          · exact Finset.mem_insert_self _ _
          · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hw'
            exact Finset.mem_insert_of_mem (Finset.mem_image.2
              ⟨t, Finset.mem_insert_of_mem (Finset.mem_union_right _ ht), rfl⟩)
    have hsub_all : proofSubformulas π' ⊆
        insert (BFormula.const false) ((S₀.image (substFresh θ)).image ground0) := by
      intro w hw
      obtain ⟨f, hf, hwf⟩ := Finset.mem_biUnion.1 hw
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hf)
      rcases Finset.mem_insert.1 (hsub_ground0 _ hwf) with rfl | hw'
      · exact Finset.mem_insert_self _ _
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hw'
        have hlineS : line i ∈ S₀ := Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
            Finset.mem_union_left _ (line i).self_mem_subformulas⟩))
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hθS (line i) hlineS ht))
    calc proofSubformulaCount π'
        ≤ #(insert (BFormula.const false) ((S₀.image (substFresh θ)).image ground0)) :=
          Finset.card_le_card hsub_all
      _ ≤ #((S₀.image (substFresh θ)).image ground0) + 1 := Finset.card_insert_le _ _
      _ ≤ #S₀ + 1 := by
          have h1 := Finset.card_image_le (f := ground0) (s := S₀.image (substFresh θ))
          have h2 := Finset.card_image_le (f := substFresh θ) (s := S₀)
          omega
      _ ≤ C_P * proofSteps π + 10 * F.length + 2 := by
          rw [proofSteps_eq_length]; omega

end Papers.arxiv_2403_02275
