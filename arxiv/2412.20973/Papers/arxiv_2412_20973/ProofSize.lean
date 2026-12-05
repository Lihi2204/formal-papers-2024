module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Wang, "A Qualitative Analysis of
   Kernel Extension for Higher Order Proof Checking", arXiv:2412.20973,
   https://arxiv.org/abs/2412.20973. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20973.Equivalence
public import Papers.arxiv_2412_20973.OverrideSemantics
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Union

/-!
# Qualitative Proof-Size Separation Between HOL Light and HOLALA

Formalization of the Section 3 qualitative proof-size analysis (`main.tex:1291`): extending the
HOL Light kernel with primitive `→`, `∀`, and rules `MP`, `DISCH`, `GEN`, `SPEC` strictly shortens
both direct rule applications and derived rules (specifically `CONJ` and `DISJ1`).

Using `OverrideSemantics.lean`, this module establishes **universal lower bounds** over *every*
possible `HOLLightDeriv withEta sig Γ p` derivation tree (with or without `ETA_AX`), independent of
any particular hand-crafted HOL Light proof:

- `holLight_mp_size_lower_bound`: every HOL Light derivation of `{p → q, p} ⊢ q` has size `≥ 7`
  (vs. `3` steps in HOLALA, `holala_mp_size_eq_three`).
- `holLight_disch_size_lower_bound`: every HOL Light derivation of `∅ ⊢ p → p` has size `≥ 5`
  (vs. `2` steps in HOLALA, `holala_disch_size_eq_two`).
- `holLight_gen_size_lower_bound`: every HOL Light derivation of `∅ ⊢ ∀ x : bool. x = x` has size
  `≥ 3` (vs. `2` steps in HOLALA, `holala_gen_size_eq_two`).
- `holLight_spec_size_lower_bound`: every HOL Light derivation of `{∀ x : bool. x} ⊢ p` has size
  `≥ 3` (vs. `2` steps in HOLALA, `holala_spec_size_eq_two`).
- `holLight_disj1_size_lower_bound`: every HOL Light derivation of `{p} ⊢ p ∨ q` must use `ASSUME`,
  `defOr`, `defImp`, and `defForall` (giving universal lower bound `≥ 7`).
- `holala_conj_shorter_than_holLight` and `holala_disj1_shorter_than_holLight`: head-to-head
  step counts for derived `CONJ` (`27 < 46`) and `DISJ1` (`26 < 121`).

## Main definitions

- `holLight_orUnfold`, `holLight_disj1`, `holala_orUnfold`, `holala_disj1`: derived `DISJ1` in
  both kernels.

## Main results

- `holala_disj1_size`, `holLight_disj1_size_ge`, `holala_conj_shorter_than_holLight`,
  `holala_disj1_shorter_than_holLight`.
- `holLight_mp_size_lower_bound`, `holLight_disch_size_lower_bound`,
  `holLight_gen_size_lower_bound`, `holLight_spec_size_lower_bound`,
  `holLight_disj1_size_lower_bound`.
-/

public section

namespace Papers.arxiv_2412_20973

/-! ### Part 1: Derived `DISJ1` and Concrete `CONJ`/`DISJ1` Comparisons (`main.tex:1291`) -/

/-- Unfolding `p ∨ q` in HOL Light: `∅ ⊢ (p ∨ q) = ∀ r. (p → r) → ((q → r) → r)`. -/
def holLight_orUnfold {withEta : Bool} {sig : ConstSig} {p q : HolTerm}
    (hp : HolTerm.WellTyped sig p .bool) (hq : HolTerm.WellTyped sig q .bool) :
    HOLLightDeriv withEta sig ∅
      (HolTerm.eqApp .bool (HolTerm.orApp p q)
        (HolTerm.forallAbs .bool
          (HolTerm.impApp (HolTerm.impApp p (.bvar 0))
            (HolTerm.impApp (HolTerm.impApp q (.bvar 0)) (.bvar 0))))) := by
  have hbody1 : HolTerm.HasType sig [.bool]
      (.abs .bool (HolTerm.forallAbs .bool
        (HolTerm.impApp (HolTerm.impApp (.bvar 2) (.bvar 0))
          (HolTerm.impApp (HolTerm.impApp (.bvar 1) (.bvar 0)) (.bvar 0)))))
      (HolType.bool.arr .bool) :=
    .abs (.app (.const (sig.isInstance_forall .bool)) (.abs (.app (.app (.const sig.isInstance_imp)
      (.app (.app (.const sig.isInstance_imp) (.bvar rfl)) (.bvar rfl)))
      (.app (.app (.const sig.isInstance_imp)
        (.app (.app (.const sig.isInstance_imp) (.bvar rfl)) (.bvar rfl)))
        (.bvar rfl)))))
  have hbody2 : HolTerm.HasType sig [.bool]
      (HolTerm.forallAbs .bool
        (HolTerm.impApp (HolTerm.impApp p (.bvar 0))
          (HolTerm.impApp (HolTerm.impApp (.bvar 1) (.bvar 0)) (.bvar 0)))) .bool :=
    .app (.const (sig.isInstance_forall .bool))
      (.abs (.app (.app (.const sig.isInstance_imp)
        (.app (.app (.const sig.isInstance_imp)
          (by simpa using hp.weaken_append (B' := [.bool, .bool]))) (.bvar rfl)))
        (.app (.app (.const sig.isInstance_imp)
          (.app (.app (.const sig.isInstance_imp) (.bvar rfl)) (.bvar rfl)))
          (.bvar rfl))))
  have d1 := HOLLightDeriv.mkComb (HOLLightDeriv.mkComb (.defOr (withEta := withEta) (sig := sig))
    (.refl hp)) (.refl hq)
  have dBeta1 := (holLight_betaConv (withEta := withEta) (sig := sig) hbody1 hp).castConcl
    (q := HolTerm.eqApp (HolType.bool.arr .bool) (.app holOrDef p)
      (.abs .bool (HolTerm.forallAbs .bool
        (HolTerm.impApp (HolTerm.impApp p (.bvar 0))
          (HolTerm.impApp (HolTerm.impApp (.bvar 1) (.bvar 0)) (.bvar 0))))))
    (by simp)
  have dBeta1' := HOLLightDeriv.mkComb dBeta1 (.refl hq)
  have dBeta2 := (holLight_betaConv (withEta := withEta) (sig := sig) hbody2 hq).castConcl
    (q := HolTerm.eqApp .bool
      (.app (.abs .bool (HolTerm.forallAbs .bool
        (HolTerm.impApp (HolTerm.impApp p (.bvar 0))
          (HolTerm.impApp (HolTerm.impApp (.bvar 1) (.bvar 0)) (.bvar 0))))) q)
      (HolTerm.forallAbs .bool
        (HolTerm.impApp (HolTerm.impApp p (.bvar 0))
          (HolTerm.impApp (HolTerm.impApp q (.bvar 0)) (.bvar 0)))))
    (by simp [hp.openTerm_eq])
  exact (HOLLightDeriv.trans (HOLLightDeriv.trans d1 dBeta1') dBeta2).castCtx (by simp)

/-- Derived left disjunction introduction `DISJ1` in HOL Light (`main.tex:1291`):
`Γ ⊢ p` yields `Γ ⊢ p ∨ q`. -/
def holLight_disj1 {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm} {p q : HolTerm}
    (hq : HolTerm.WellTyped sig q .bool) (d : HOLLightDeriv withEta sig Γ p) :
    HOLLightDeriv withEta sig Γ (HolTerm.orApp p q) := by
  have hp := d.wellTyped.2
  let rId := HolTerm.freshId (HolTerm.fvCtx Γ ∪ HolTerm.fv p ∪ HolTerm.fv q)
  let r : HolTerm := .fvar rId .bool
  have hfreshCtx : (rId, HolType.bool) ∉ HolTerm.fvCtx Γ := fun h ↦
    HolTerm.freshId_not_mem _ .bool (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hfreshP : (rId, HolType.bool) ∉ HolTerm.fv p := fun h ↦
    HolTerm.freshId_not_mem _ .bool (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hfreshQ : (rId, HolType.bool) ∉ HolTerm.fv q := fun h ↦
    HolTerm.freshId_not_mem _ .bool (Finset.mem_union_right _ h)
  have hr : HolTerm.WellTyped sig r .bool := .fvar
  have hpr : HolTerm.WellTyped sig (HolTerm.impApp p r) .bool :=
    wellTyped_impApp_iff.mpr ⟨hp, hr⟩
  have hqr : HolTerm.WellTyped sig (HolTerm.impApp q r) .bool :=
    wellTyped_impApp_iff.mpr ⟨hq, hr⟩
  have hPR_not_in_Γ : HolTerm.impApp p r ∉ Γ := fun hmem ↦ by
    apply hfreshCtx
    exact HolTerm.mem_fvCtx.mpr ⟨_, hmem, by simp [r]⟩
  have hQR_not_in_Γ : HolTerm.impApp q r ∉ Γ := fun hmem ↦ by
    apply hfreshCtx
    exact HolTerm.mem_fvCtx.mpr ⟨_, hmem, by simp [r]⟩
  have dR := holLight_mp (.assume hpr) d
  have d1 := holLight_disch hqr dR
  have d2 := (holLight_disch hpr d1).castCtx (Γ' := Γ) (by
    ext t
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨hne1, _, rfl | ht⟩
      · exact absurd rfl hne1
      · exact ht
    · intro ht
      exact ⟨fun h ↦ hPR_not_in_Γ (h ▸ ht), fun h ↦ hQR_not_in_Γ (h ▸ ht), Or.inr ht⟩)
  have dGen := (holLight_gen (x := rId) (A := .bool) hfreshCtx d2).castConcl
    (q := HolTerm.forallAbs .bool
      (HolTerm.impApp (HolTerm.impApp p (.bvar 0))
        (HolTerm.impApp (HolTerm.impApp q (.bvar 0)) (.bvar 0))))
    (by
      simp only [HolTerm.closeTerm_app, HolTerm.closeTerm_const, HolTerm.closeTerm_fvar, r,
        beq_self_eq_true, Bool.and_self, ↓reduceIte, closeTerm_of_not_mem_fv hfreshP,
        closeTerm_of_not_mem_fv hfreshQ])
  exact (HOLLightDeriv.eqMp (holLight_sym (holLight_orUnfold hp hq)) dGen).castCtx (by simp)

/-- Unfolding `p ∨ q` in HOLALA: `∅ ⊢ (p ∨ q) = ∀ r. (p → r) → ((q → r) → r)`. -/
def holala_orUnfold {withEta : Bool} {sig : ConstSig} {p q : HolTerm}
    (hp : HolTerm.WellTyped sig p .bool) (hq : HolTerm.WellTyped sig q .bool) :
    HOLALADeriv withEta sig ∅
      (HolTerm.eqApp .bool (HolTerm.orApp p q)
        (HolTerm.forallAbs .bool
          (HolTerm.impApp (HolTerm.impApp p (.bvar 0))
            (HolTerm.impApp (HolTerm.impApp q (.bvar 0)) (.bvar 0))))) := by
  have hbody1 : HolTerm.HasType sig [.bool]
      (.abs .bool (HolTerm.forallAbs .bool
        (HolTerm.impApp (HolTerm.impApp (.bvar 2) (.bvar 0))
          (HolTerm.impApp (HolTerm.impApp (.bvar 1) (.bvar 0)) (.bvar 0)))))
      (HolType.bool.arr .bool) :=
    .abs (.app (.const (sig.isInstance_forall .bool)) (.abs (.app (.app (.const sig.isInstance_imp)
      (.app (.app (.const sig.isInstance_imp) (.bvar rfl)) (.bvar rfl)))
      (.app (.app (.const sig.isInstance_imp)
        (.app (.app (.const sig.isInstance_imp) (.bvar rfl)) (.bvar rfl)))
        (.bvar rfl)))))
  have hbody2 : HolTerm.HasType sig [.bool]
      (HolTerm.forallAbs .bool
        (HolTerm.impApp (HolTerm.impApp p (.bvar 0))
          (HolTerm.impApp (HolTerm.impApp (.bvar 1) (.bvar 0)) (.bvar 0)))) .bool :=
    .app (.const (sig.isInstance_forall .bool))
      (.abs (.app (.app (.const sig.isInstance_imp)
        (.app (.app (.const sig.isInstance_imp)
          (by simpa using hp.weaken_append (B' := [.bool, .bool]))) (.bvar rfl)))
        (.app (.app (.const sig.isInstance_imp)
          (.app (.app (.const sig.isInstance_imp) (.bvar rfl)) (.bvar rfl)))
          (.bvar rfl))))
  have d1 := HOLALADeriv.mkComb (HOLALADeriv.mkComb (.defOr (withEta := withEta) (sig := sig))
    (.refl hp)) (.refl hq)
  have dBeta1 := (holala_betaConv (withEta := withEta) (sig := sig) hbody1 hp).castConcl
    (q := HolTerm.eqApp (HolType.bool.arr .bool) (.app holOrDef p)
      (.abs .bool (HolTerm.forallAbs .bool
        (HolTerm.impApp (HolTerm.impApp p (.bvar 0))
          (HolTerm.impApp (HolTerm.impApp (.bvar 1) (.bvar 0)) (.bvar 0))))))
    (by simp)
  have dBeta1' := HOLALADeriv.mkComb dBeta1 (.refl hq)
  have dBeta2 := (holala_betaConv (withEta := withEta) (sig := sig) hbody2 hq).castConcl
    (q := HolTerm.eqApp .bool
      (.app (.abs .bool (HolTerm.forallAbs .bool
        (HolTerm.impApp (HolTerm.impApp p (.bvar 0))
          (HolTerm.impApp (HolTerm.impApp (.bvar 1) (.bvar 0)) (.bvar 0))))) q)
      (HolTerm.forallAbs .bool
        (HolTerm.impApp (HolTerm.impApp p (.bvar 0))
          (HolTerm.impApp (HolTerm.impApp q (.bvar 0)) (.bvar 0)))))
    (by simp [hp.openTerm_eq])
  exact (HOLALADeriv.trans (HOLALADeriv.trans d1 dBeta1') dBeta2).castCtx (by simp)

/-- Derived left disjunction introduction `DISJ1` in HOLALA (`main.tex:1291`):
`Γ ⊢ p` yields `Γ ⊢ p ∨ q`. -/
def holala_disj1 {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm} {p q : HolTerm}
    (hq : HolTerm.WellTyped sig q .bool) (d : HOLALADeriv withEta sig Γ p) :
    HOLALADeriv withEta sig Γ (HolTerm.orApp p q) := by
  have hp := d.wellTyped.2
  let rId := HolTerm.freshId (HolTerm.fvCtx Γ ∪ HolTerm.fv p ∪ HolTerm.fv q)
  let r : HolTerm := .fvar rId .bool
  have hfreshCtx : (rId, HolType.bool) ∉ HolTerm.fvCtx Γ := fun h ↦
    HolTerm.freshId_not_mem _ .bool (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hfreshP : (rId, HolType.bool) ∉ HolTerm.fv p := fun h ↦
    HolTerm.freshId_not_mem _ .bool (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hfreshQ : (rId, HolType.bool) ∉ HolTerm.fv q := fun h ↦
    HolTerm.freshId_not_mem _ .bool (Finset.mem_union_right _ h)
  have hr : HolTerm.WellTyped sig r .bool := .fvar
  have hpr : HolTerm.WellTyped sig (HolTerm.impApp p r) .bool :=
    wellTyped_impApp_iff.mpr ⟨hp, hr⟩
  have hqr : HolTerm.WellTyped sig (HolTerm.impApp q r) .bool :=
    wellTyped_impApp_iff.mpr ⟨hq, hr⟩
  have hPR_not_in_Γ : HolTerm.impApp p r ∉ Γ := fun hmem ↦ by
    apply hfreshCtx
    exact HolTerm.mem_fvCtx.mpr ⟨_, hmem, by simp [r]⟩
  have hQR_not_in_Γ : HolTerm.impApp q r ∉ Γ := fun hmem ↦ by
    apply hfreshCtx
    exact HolTerm.mem_fvCtx.mpr ⟨_, hmem, by simp [r]⟩
  have dR := HOLALADeriv.mp (.assume hpr) d
  have d1 := HOLALADeriv.disch hqr dR
  have d2 := (HOLALADeriv.disch hpr d1).castCtx (Γ' := Γ) (by
    ext t
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨hne1, _, rfl | ht⟩
      · exact absurd rfl hne1
      · exact ht
    · intro ht
      exact ⟨fun h ↦ hPR_not_in_Γ (h ▸ ht), fun h ↦ hQR_not_in_Γ (h ▸ ht), Or.inr ht⟩)
  have dGen := (HOLALADeriv.gen (x := rId) (A := .bool) hfreshCtx d2).castConcl
    (q := HolTerm.forallAbs .bool
      (HolTerm.impApp (HolTerm.impApp p (.bvar 0))
        (HolTerm.impApp (HolTerm.impApp q (.bvar 0)) (.bvar 0))))
    (by
      simp only [HolTerm.closeTerm_app, HolTerm.closeTerm_const, HolTerm.closeTerm_fvar, r,
        beq_self_eq_true, Bool.and_self, ↓reduceIte, closeTerm_of_not_mem_fv hfreshP,
        closeTerm_of_not_mem_fv hfreshQ])
  exact (HOLALADeriv.eqMp (holala_sym (holala_orUnfold hp hq)) dGen).castCtx (by simp)

private theorem holLight_orUnfold_size {withEta : Bool} {sig : ConstSig} {p q : HolTerm}
    (hp : HolTerm.WellTyped sig p .bool) (hq : HolTerm.WellTyped sig q .bool) :
    (holLight_orUnfold (withEta := withEta) hp hq).size = 13 := by
  unfold holLight_orUnfold
  refine (HOLLightDeriv.size_castCtx _ _).trans ?_
  refine (HOLLightDeriv.size_trans _ _).trans ?_
  have hL : ∀ {a b : Nat}, a = 10 → b = 2 → a + b + 1 = 13 := by omega
  apply hL
  · refine (HOLLightDeriv.size_trans _ _).trans ?_
    have hL2 : ∀ {a b : Nat}, a = 5 → b = 4 → a + b + 1 = 10 := by omega
    apply hL2
    · rw [HOLLightDeriv.size_mkComb, HOLLightDeriv.size_mkComb, HOLLightDeriv.size_defOr,
        HOLLightDeriv.size_refl, HOLLightDeriv.size_refl]
    · refine (HOLLightDeriv.size_mkComb _ _).trans ?_
      have hL3 : ∀ {a b : Nat}, a = 2 → b = 1 → a + b + 1 = 4 := by omega
      exact hL3 ((HOLLightDeriv.size_castConcl _ _).trans (holLight_betaConv_size _ _))
        (HOLLightDeriv.size_refl _)
  · exact (HOLLightDeriv.size_castConcl _ _).trans (holLight_betaConv_size _ _)

private theorem holala_orUnfold_size {withEta : Bool} {sig : ConstSig} {p q : HolTerm}
    (hp : HolTerm.WellTyped sig p .bool) (hq : HolTerm.WellTyped sig q .bool) :
    (holala_orUnfold (withEta := withEta) hp hq).size = 13 := by
  unfold holala_orUnfold
  refine (HOLALADeriv.size_castCtx _ _).trans ?_
  refine (HOLALADeriv.size_trans _ _).trans ?_
  have hL : ∀ {a b : Nat}, a = 10 → b = 2 → a + b + 1 = 13 := by omega
  apply hL
  · refine (HOLALADeriv.size_trans _ _).trans ?_
    have hL2 : ∀ {a b : Nat}, a = 5 → b = 4 → a + b + 1 = 10 := by omega
    apply hL2
    · rw [HOLALADeriv.size_mkComb, HOLALADeriv.size_mkComb, HOLALADeriv.size_defOr,
        HOLALADeriv.size_refl, HOLALADeriv.size_refl]
    · refine (HOLALADeriv.size_mkComb _ _).trans ?_
      have hL3 : ∀ {a b : Nat}, a = 2 → b = 1 → a + b + 1 = 4 := by omega
      exact hL3 ((HOLALADeriv.size_castConcl _ _).trans (holala_betaConv_size _ _))
        (HOLALADeriv.size_refl _)
  · exact (HOLALADeriv.size_castConcl _ _).trans (holala_betaConv_size _ _)

/-- Exact primitive step count of HOLALA's derived `DISJ1` rule (`main.tex:1291`). -/
theorem holala_disj1_size {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm} {p q : HolTerm}
    (hq : HolTerm.WellTyped sig q .bool) (d : HOLALADeriv withEta sig Γ p) :
    (holala_disj1 hq d).size = d.size + 25 := by
  unfold holala_disj1
  rw [HOLALADeriv.size_castCtx, HOLALADeriv.size_eqMp, holala_sym_size, holala_orUnfold_size,
    HOLALADeriv.size_castConcl, HOLALADeriv.size_gen, HOLALADeriv.size_castCtx,
    HOLALADeriv.size_disch, HOLALADeriv.size_disch, HOLALADeriv.size_mp, HOLALADeriv.size_assume]
  omega

/-- Lower bound on the primitive step count of HOL Light's derived `DISJ1` (`main.tex:1291`). -/
theorem holLight_disj1_size_ge {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm}
    {p q : HolTerm} (hq : HolTerm.WellTyped sig q .bool) (d : HOLLightDeriv withEta sig Γ p) :
    d.size + 120 ≤ (holLight_disj1 hq d).size := by
  unfold holLight_disj1
  rw [HOLLightDeriv.size_castCtx, HOLLightDeriv.size_eqMp, holLight_sym_size,
    holLight_orUnfold_size, HOLLightDeriv.size_castConcl]
  refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_left (holLight_gen_size_ge _ _) _) _)
  rw [HOLLightDeriv.size_castCtx]
  refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right
    (holLight_disch_size_ge _ _) _) _) _)
  refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.add_le_add_right (holLight_disch_size_ge _ _) _) _) _) _)
  refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right (holLight_mp_size_ge _ d) _) _) _) _) _)
  rw [HOLLightDeriv.size_assume]
  omega

/-- Derived `CONJ` comparison (`main.tex:1291`): on atomic assumptions `{p}, {q}`, HOLALA's
`CONJ` takes `27` steps whereas HOL Light's `CONJ` takes at least `46` steps. -/
theorem holala_conj_shorter_than_holLight (withEta : Bool) (sig : ConstSig) :
    let p : HolTerm := .fvar 0 .bool
    let q : HolTerm := .fvar 1 .bool
    (holala_conj (withEta := withEta) (sig := sig) (.assume .fvar) (.assume .fvar) :
      HOLALADeriv withEta sig ({p} ∪ {q}) (HolTerm.andApp p q)).size <
      (holLight_conj (withEta := withEta) (sig := sig) (.assume .fvar) (.assume .fvar) :
        HOLLightDeriv withEta sig ({p} ∪ {q}) (HolTerm.andApp p q)).size := by
  have h1 := holala_conj_size (withEta := withEta) (sig := sig)
    (.assume (.fvar (x := 0) (A := .bool))) (.assume (.fvar (x := 1) (A := .bool)))
  have h2 := holLight_conj_size_ge (withEta := withEta) (sig := sig)
    (.assume (.fvar (x := 0) (A := .bool))) (.assume (.fvar (x := 1) (A := .bool)))
  simp only [HOLALADeriv.size_assume, HOLLightDeriv.size_assume] at h1 h2
  omega

/-- Derived `DISJ1` comparison (`main.tex:1291`): on atomic assumption `{p}`, HOLALA's `DISJ1`
takes `26` steps whereas HOL Light's `DISJ1` takes at least `121` steps. -/
theorem holala_disj1_shorter_than_holLight (withEta : Bool) (sig : ConstSig) :
    let p : HolTerm := .fvar 0 .bool
    let q : HolTerm := .fvar 1 .bool
    (holala_disj1 (withEta := withEta) (sig := sig) (q := q) .fvar (.assume .fvar) :
      HOLALADeriv withEta sig {p} (HolTerm.orApp p q)).size <
      (holLight_disj1 (withEta := withEta) (sig := sig) (q := q) .fvar (.assume .fvar) :
        HOLLightDeriv withEta sig {p} (HolTerm.orApp p q)).size := by
  have h1 := holala_disj1_size (withEta := withEta) (sig := sig) (q := .fvar 1 .bool) .fvar
    (.assume (.fvar (x := 0) (A := .bool)))
  have h2 := holLight_disj1_size_ge (withEta := withEta) (sig := sig) (q := .fvar 1 .bool) .fvar
    (.assume (.fvar (x := 0) (A := .bool)))
  simp only [HOLALADeriv.size_assume, HOLLightDeriv.size_assume] at h1 h2
  omega

/-! ### Part 2: Semantic Independence Models and Universal Lower Bounds -/

private noncomputable def mkOps (t : Bool) (a i : Bool → Bool → Bool)
    (fa : ∀ α : Type, (α → Bool) → Bool) : LogicOps where
  opTop := t
  opAnd := a
  opImp := i
  opForall := fa
  opBot := fa Bool (fun p ↦ p)
  opOr p q := fa Bool (fun r ↦ i (i p r) (i (i q r) r))
  opExists α P := fa Bool (fun q ↦ i (fa α (fun x ↦ i (P x) q)) q)
  opNot p := i p (fa Bool (fun q ↦ q))

private noncomputable def stdFa : ∀ α : Type, (α → Bool) → Bool := by
  classical
  exact fun α P ↦ decide (P = fun _ ↦ true)

private theorem stdFa_eq_true (α : Type) (P : α → Bool) :
    stdFa α P = true ↔ P = fun _ ↦ true := by
  classical
  simp [stdFa]

private noncomputable def opsNoImp (c : Bool) : LogicOps :=
  mkOps true (· && ·) (fun _ _ ↦ c) stdFa

private theorem opsNoImp_valid (c : Bool) {k : Connective} (hk : k ≠ .imp) :
    (opsNoImp c).ValidDef k := by
  cases k
  · trivial
  · rfl
  · intro p q; cases p <;> cases q <;> rfl
  · exact absurd rfl hk
  · intro α P; exact stdFa_eq_true α P
  · rfl
  · intro p q; rfl
  · intro α P; rfl
  · intro p; rfl

private noncomputable def opsNoAnd (c : Bool) : LogicOps :=
  mkOps true (fun _ _ ↦ c) (fun p _ ↦ decide (c = p)) stdFa

private theorem opsNoAnd_valid (c : Bool) {k : Connective} (hk : k ≠ .and) :
    (opsNoAnd c).ValidDef k := by
  cases k
  · trivial
  · rfl
  · exact absurd rfl hk
  · intro p q; rfl
  · intro α P; exact stdFa_eq_true α P
  · rfl
  · intro p q; rfl
  · intro α P; rfl
  · intro p; rfl

private noncomputable def opsNoTop : LogicOps := by
  classical
  exact mkOps false (fun p q ↦ decide (p = false ∧ q = false))
    (fun p q ↦ decide (decide (p = false ∧ q = false) = p))
    (fun α P ↦ decide (P = fun _ ↦ false))

private theorem opsNoTop_valid {k : Connective} (hk : k ≠ .top) :
    opsNoTop.ValidDef k := by
  classical
  cases k
  · trivial
  · exact absurd rfl hk
  · intro p q; rfl
  · intro p q; rfl
  · intro α P; simp [opsNoTop, mkOps]
  · rfl
  · intro p q; rfl
  · intro α P; rfl
  · intro p; rfl

private noncomputable def opsNoForall (c : Bool) : LogicOps :=
  mkOps true (· && ·) (fun p q ↦ (!p) || q) (fun _ _ ↦ c)

private theorem opsNoForall_valid (c : Bool) {k : Connective} (hk : k ≠ .forall_) :
    (opsNoForall c).ValidDef k := by
  cases k
  · trivial
  · rfl
  · intro p q; cases p <;> cases q <;> rfl
  · intro p q; cases p <;> cases q <;> rfl
  · exact absurd rfl hk
  · rfl
  · intro p q; rfl
  · intro α P; rfl
  · intro p; rfl

private noncomputable def opsNoOrFalse : LogicOps :=
  { mkOps true (· && ·) (fun p q ↦ (!p) || q) stdFa with opOr := fun _ _ ↦ false }

private theorem opsNoOrFalse_valid {k : Connective} (hk : k ≠ .or) :
    opsNoOrFalse.ValidDef k := by
  cases k
  · trivial
  · rfl
  · intro p q; cases p <;> cases q <;> rfl
  · intro p q; cases p <;> cases q <;> rfl
  · intro α P; exact stdFa_eq_true α P
  · rfl
  · exact absurd rfl hk
  · intro α P; rfl
  · intro p; rfl

private def τ₀ : Nat → Type := fun _ ↦ Unit
private theorem hτ₀ : ∀ α, Nonempty (τ₀ α) := fun _ ↦ ⟨()⟩

private noncomputable def boolValEnv (b0 b1 : Bool) : FEnv StandardModel.canonical τ₀ :=
  fun x A ↦
    if h : A = .bool then
      h ▸ cast (denoteType_bool StandardModel.canonical τ₀).symm (if x = 0 then b0 else b1)
    else Classical.choice (denoteType_nonempty StandardModel.canonical τ₀ hτ₀ A)

private theorem evalBoolOps_fvar0 (ops : LogicOps) (b0 b1 : Bool) :
    evalBoolOps ops τ₀ hτ₀ (boolValEnv b0 b1) (.fvar 0 .bool) = b0 := by
  rw [evalBoolOps_fvar]
  simp [boolValEnv]

private theorem evalBoolOps_fvar1 (ops : LogicOps) (b0 b1 : Bool) :
    evalBoolOps ops τ₀ hτ₀ (boolValEnv b0 b1) (.fvar 1 .bool) = b1 := by
  rw [evalBoolOps_fvar]
  simp [boolValEnv]

/-- **Universal Lower Bound for `MP` (`main.tex:1291`)**:
Every HOL Light derivation of `{p → q, p} ⊢ q` (with or without `ETA_AX`) must use `≥ 2` `ASSUME`
leaves, `defImp`, and `defAnd`, so its size is at least `7` (whereas HOLALA proves the same
sequent in `3` steps via `HOLALADeriv.mp (.assume _) (.assume _)`). -/
theorem holLight_mp_size_lower_bound (withEta : Bool) (sig : ConstSig)
    (d : HOLLightDeriv withEta sig
      {HolTerm.impApp (.fvar 0 .bool) (.fvar 1 .bool), .fvar 0 .bool} (.fvar 1 .bool)) :
    7 ≤ d.size := by
  have hcard :
      ({HolTerm.impApp (.fvar 0 .bool) (.fvar 1 .bool), .fvar 0 .bool} : Finset HolTerm).card =
      2 := by
    rw [Finset.card_pair]
    simp
  have hassume : 2 ≤ d.assumeLeaves := by
    have := d.card_ctx_le_assumeLeaves
    omega
  have hDefImp : 1 ≤ d.defLeaves .imp := by
    by_contra h0
    have hz : d.defLeaves .imp = 0 := by omega
    have hsound := holLight_sound_override (ops := opsNoImp true) d (fun c ↦ by
      by_cases hc : c = .imp
      · left; exact hc ▸ hz
      · right; exact opsNoImp_valid true hc)
    have hq := hsound τ₀ hτ₀ (boolValEnv true false) (fun H hH ↦ by
      rcases Finset.mem_insert.mp hH with rfl | hH
      · rw [evalBoolOps_impApp (sig := sig) _ _ _ _ .fvar .fvar]; rfl
      · rcases Finset.mem_singleton.mp hH with rfl
        exact evalBoolOps_fvar0 (opsNoImp true) true false)
    rw [evalBoolOps_fvar1] at hq
    exact Bool.noConfusion hq
  have hDefAnd : 1 ≤ d.defLeaves .and := by
    by_contra h0
    have hz : d.defLeaves .and = 0 := by omega
    have hsound := holLight_sound_override (ops := opsNoAnd true) d (fun c ↦ by
      by_cases hc : c = .and
      · left; exact hc ▸ hz
      · right; exact opsNoAnd_valid true hc)
    have hq := hsound τ₀ hτ₀ (boolValEnv true false) (fun H hH ↦ by
      rcases Finset.mem_insert.mp hH with rfl | hH
      · rw [evalBoolOps_impApp (sig := sig) _ _ _ _ .fvar .fvar, evalBoolOps_fvar0]
        rfl
      · rcases Finset.mem_singleton.mp hH with rfl
        exact evalBoolOps_fvar0 (opsNoAnd true) true false)
    rw [evalBoolOps_fvar1] at hq
    exact Bool.noConfusion hq
  have hdisj := d.disjoint_leaves_le
  have hsize := d.leaves_le_size
  omega

/-- HOLALA proves `{p → q, p} ⊢ q` in exactly `3` primitive steps (strictly below the universal
HOL Light lower bound `7`). -/
theorem holala_mp_size_eq_three (withEta : Bool) (sig : ConstSig) :
    let p : HolTerm := .fvar 0 .bool
    let q : HolTerm := .fvar 1 .bool
    let d : HOLALADeriv withEta sig ({HolTerm.impApp p q} ∪ {p}) q :=
      .mp (.assume (wellTyped_impApp_iff.mpr ⟨.fvar, .fvar⟩)) (.assume .fvar)
    d.size = 3 := by
  refine (HOLALADeriv.size_mp _ _).trans ?_
  simp

/-- **Universal Lower Bound for `DISCH` (`main.tex:1291`)**:
Every HOL Light derivation of `∅ ⊢ p → p` (with or without `ETA_AX`) must use `defImp`, `defAnd`,
and `defTop`, so its size is at least `5` (whereas HOLALA proves `∅ ⊢ p → p` in `2` steps). -/
theorem holLight_disch_size_lower_bound (withEta : Bool) (sig : ConstSig)
    (d : HOLLightDeriv withEta sig ∅ (HolTerm.impApp (.fvar 0 .bool) (.fvar 0 .bool))) :
    5 ≤ d.size := by
  have hImp : 1 ≤ d.defLeaves .imp := by
    by_contra h0
    have hz : d.defLeaves .imp = 0 := by omega
    have hsound := holLight_sound_override (ops := opsNoImp false) d (fun c ↦ by
      by_cases hc : c = .imp
      · left; exact hc ▸ hz
      · right; exact opsNoImp_valid false hc)
    have h := hsound τ₀ hτ₀ (boolValEnv true false) (fun _ hH ↦ absurd hH (Finset.notMem_empty _))
    rw [evalBoolOps_impApp (sig := sig) _ _ _ _ .fvar .fvar] at h
    exact Bool.noConfusion h
  have hAnd : 1 ≤ d.defLeaves .and := by
    by_contra h0
    have hz : d.defLeaves .and = 0 := by omega
    have hsound := holLight_sound_override (ops := opsNoAnd false) d (fun c ↦ by
      by_cases hc : c = .and
      · left; exact hc ▸ hz
      · right; exact opsNoAnd_valid false hc)
    have h := hsound τ₀ hτ₀ (boolValEnv true false) (fun _ hH ↦ absurd hH (Finset.notMem_empty _))
    rw [evalBoolOps_impApp (sig := sig) _ _ _ _ .fvar .fvar, evalBoolOps_fvar0] at h
    exact Bool.noConfusion h
  have hTop : 1 ≤ d.defLeaves .top := by
    by_contra h0
    have hz : d.defLeaves .top = 0 := by omega
    have hsound := holLight_sound_override (ops := opsNoTop) d (fun c ↦ by
      by_cases hc : c = .top
      · left; exact hc ▸ hz
      · right; exact opsNoTop_valid hc)
    have h := hsound τ₀ hτ₀ (boolValEnv true false) (fun _ hH ↦ absurd hH (Finset.notMem_empty _))
    rw [evalBoolOps_impApp (sig := sig) _ _ _ _ .fvar .fvar, evalBoolOps_fvar0] at h
    simp [opsNoTop, mkOps] at h
  have hdisj := d.disjoint_leaves_le
  have hsize := d.leaves_le_size
  omega

/-- HOLALA proves `∅ ⊢ p → p` in exactly `2` primitive steps (strictly below the universal HOL
Light lower bound `5`). -/
theorem holala_disch_size_eq_two (withEta : Bool) (sig : ConstSig) :
    let p : HolTerm := .fvar 0 .bool
    let d : HOLALADeriv withEta sig ∅ (HolTerm.impApp p p) :=
      (HOLALADeriv.disch .fvar (.assume .fvar)).castCtx (by simp)
    d.size = 2 := by
  simp

/-- **Universal Lower Bound for `GEN` (`main.tex:1291`)**:
Every HOL Light derivation of `∅ ⊢ ∀ x : bool. x = x` (with or without `ETA_AX`) must use both
`defForall` and `defTop`, so its size is at least `3` (whereas HOLALA proves it in `2` steps). -/
theorem holLight_gen_size_lower_bound (withEta : Bool) (sig : ConstSig)
    (d : HOLLightDeriv withEta sig ∅
      (HolTerm.forallAbs .bool (HolTerm.eqApp .bool (.bvar 0) (.bvar 0)))) :
    3 ≤ d.size := by
  have hFa : 1 ≤ d.defLeaves .forall_ := by
    by_contra h0
    have hz : d.defLeaves .forall_ = 0 := by omega
    have hsound := holLight_sound_override (ops := opsNoForall false) d (fun c ↦ by
      by_cases hc : c = .forall_
      · left; exact hc ▸ hz
      · right; exact opsNoForall_valid false hc)
    have h := hsound τ₀ hτ₀ (boolValEnv true false) (fun _ hH ↦ absurd hH (Finset.notMem_empty _))
    rw [evalBoolOps_forallBoolRefl] at h
    exact Bool.noConfusion h
  have hTop : 1 ≤ d.defLeaves .top := by
    by_contra h0
    have hz : d.defLeaves .top = 0 := by omega
    have hsound := holLight_sound_override (ops := opsNoTop) d (fun c ↦ by
      by_cases hc : c = .top
      · left; exact hc ▸ hz
      · right; exact opsNoTop_valid hc)
    have h := hsound τ₀ hτ₀ (boolValEnv true false) (fun _ hH ↦ absurd hH (Finset.notMem_empty _))
    rw [evalBoolOps_forallBoolRefl] at h
    simp only [opsNoTop, mkOps, decide_eq_true_eq] at h
    exact Bool.noConfusion (congrFun h true)
  have hdisj := d.disjoint_leaves_le
  have hsize := d.leaves_le_size
  omega

/-- HOLALA proves `∅ ⊢ ∀ x : bool. x = x` in exactly `2` primitive steps (strictly below the
universal HOL Light lower bound `3`). -/
theorem holala_gen_size_eq_two (withEta : Bool) (sig : ConstSig) :
    let d : HOLALADeriv withEta sig ∅
        (HolTerm.forallAbs .bool (HolTerm.eqApp .bool (.bvar 0) (.bvar 0))) :=
      (HOLALADeriv.gen (x := 0) (A := .bool) (by simp)
        (.refl (.fvar (x := 0) (A := .bool)))).castConcl (by
          simp)
    d.size = 2 := by
  simp

/-- **Universal Lower Bound for `SPEC` (`main.tex:1291`)**:
Every HOL Light derivation of `{∀ x : bool. x} ⊢ p` (with or without `ETA_AX`) must use both
`ASSUME` and `defForall`, so its size is at least `3` (whereas HOLALA proves it in `2` steps). -/
theorem holLight_spec_size_lower_bound (withEta : Bool) (sig : ConstSig)
    (d : HOLLightDeriv withEta sig {HolTerm.forallAbs .bool (.bvar 0)} (.fvar 0 .bool)) :
    3 ≤ d.size := by
  have hassume : 1 ≤ d.assumeLeaves := by
    simpa using d.card_ctx_le_assumeLeaves
  have hFa : 1 ≤ d.defLeaves .forall_ := by
    by_contra h0
    have hz : d.defLeaves .forall_ = 0 := by omega
    have hsound := holLight_sound_override (ops := opsNoForall true) d (fun c ↦ by
      by_cases hc : c = .forall_
      · left; exact hc ▸ hz
      · right; exact opsNoForall_valid true hc)
    have h := hsound τ₀ hτ₀ (boolValEnv false false) (fun H hH ↦ by
      rcases Finset.mem_singleton.mp hH with rfl
      rw [evalBoolOps_forallBoolId]; rfl)
    rw [evalBoolOps_fvar0] at h
    exact Bool.noConfusion h
  have hdisj := d.disjoint_leaves_le
  have hsize := d.leaves_le_size
  omega

/-- HOLALA proves `{∀ x : bool. x} ⊢ p` in exactly `2` primitive steps (strictly below the
universal HOL Light lower bound `3`). -/
theorem holala_spec_size_eq_two (withEta : Bool) (sig : ConstSig) :
    let d : HOLALADeriv withEta sig {HolTerm.forallAbs .bool (.bvar 0)} (.fvar 0 .bool) :=
      (HOLALADeriv.spec (u := .fvar 0 .bool) .fvar
        (.assume (wellTyped_forallAbs_iff.mpr (.bvar rfl)))).castConcl (by simp)
    d.size = 2 := by
  simp

/-- **Universal Lower Bound for `DISJ1` (`main.tex:1291`)**:
Every HOL Light derivation of `{p} ⊢ p ∨ q` must use `ASSUME`, `defOr`, `defImp`, and `defForall`
(four disjoint leaf categories), giving a universal lower bound `7 ≤ d.size` in addition to the
concrete `26 < 121` comparison in `holala_disj1_shorter_than_holLight`. -/
theorem holLight_disj1_size_lower_bound (withEta : Bool) (sig : ConstSig)
    (d : HOLLightDeriv withEta sig {.fvar 0 .bool}
      (HolTerm.orApp (.fvar 0 .bool) (.fvar 1 .bool))) :
    7 ≤ d.size := by
  have hassume : 1 ≤ d.assumeLeaves := by
    simpa using d.card_ctx_le_assumeLeaves
  have hOr : 1 ≤ d.defLeaves .or := by
    by_contra h0
    have hz : d.defLeaves .or = 0 := by omega
    have hsound := holLight_sound_override (ops := opsNoOrFalse) d (fun c ↦ by
      by_cases hc : c = .or
      · left; exact hc ▸ hz
      · right; exact opsNoOrFalse_valid hc)
    have h := hsound τ₀ hτ₀ (boolValEnv true false) (fun H hH ↦ by
      rcases Finset.mem_singleton.mp hH with rfl
      exact evalBoolOps_fvar0 opsNoOrFalse true false)
    rw [evalBoolOps_orApp (sig := sig) _ _ _ _ .fvar .fvar] at h
    exact Bool.noConfusion h
  have hImp : 1 ≤ d.defLeaves .imp := by
    by_contra h0
    have hz : d.defLeaves .imp = 0 := by omega
    have hsound := holLight_sound_override (ops := opsNoImp false) d (fun c ↦ by
      by_cases hc : c = .imp
      · left; exact hc ▸ hz
      · right; exact opsNoImp_valid false hc)
    have h := hsound τ₀ hτ₀ (boolValEnv true false) (fun H hH ↦ by
      rcases Finset.mem_singleton.mp hH with rfl
      exact evalBoolOps_fvar0 (opsNoImp false) true false)
    rw [evalBoolOps_orApp (sig := sig) _ _ _ _ .fvar .fvar] at h
    have hEq := (stdFa_eq_true Bool _).mp h
    exact Bool.noConfusion (congrFun hEq true)
  have hFa : 1 ≤ d.defLeaves .forall_ := by
    by_contra h0
    have hz : d.defLeaves .forall_ = 0 := by omega
    have hsound := holLight_sound_override (ops := opsNoForall false) d (fun c ↦ by
      by_cases hc : c = .forall_
      · left; exact hc ▸ hz
      · right; exact opsNoForall_valid false hc)
    have h := hsound τ₀ hτ₀ (boolValEnv true false) (fun H hH ↦ by
      rcases Finset.mem_singleton.mp hH with rfl
      exact evalBoolOps_fvar0 (opsNoForall false) true false)
    rw [evalBoolOps_orApp (sig := sig) _ _ _ _ .fvar .fvar] at h
    exact Bool.noConfusion h
  have hdisj := d.disjoint_leaves_le
  have hsize := d.leaves_le_size
  omega

end Papers.arxiv_2412_20973
