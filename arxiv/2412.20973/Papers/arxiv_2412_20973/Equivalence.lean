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

public import Papers.arxiv_2412_20973.Kernels
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union

/-!
# Conservativity, Extensional Recovery, and Equivalence of HOL Light and HOLALA

Formalization of the main logical-equivalence results of Section 3 (`main.tex:1283-1330`):

1. **Conservativity without extensionality (`main.tex:1291`)**: Every HOLALA derivation (with or
   without `ETA_AX`) translates constructively into a HOL Light derivation of the exact same
   sequent (`holala_to_holLight`). In particular, the four added primitive rules (`MP`, `DISCH`,
   `GEN`, `SPEC`) and the modified HOLALA definitions of `⊤` and `∧` are derivable in HOL Light
   without `ETA_AX`.
2. **Recovery of HOL Light definitions in HOLALA with `ETA_AX` (`main.tex:1329`)**: HOLALA derives
   HOL Light's definitions of `⊤` and `∧` unconditionally, and after adding the axiom of
   extensionality `ETA_AX` (`withEta = true`) recovers HOL Light's original definitions of `→`
   (`holala_recover_defImp`) and `∀` (`holala_recover_defForall`). (Sharpness of the `ETA_AX`
   requirement is proved in `IntensionalModel.lean`.)
3. **Full logical equivalence (`holLight_equiv_holala`)**: With `ETA_AX`, `HOLLightKernel true sig`
   and `HOLALAKernel true sig` derive the exact same sequents as `Cslib.Logic.InferenceSystem`
   instances.

## Main definitions

- `holLight_mp`, `holLight_disch`, `holLight_gen`, `holLight_spec`: HOL Light derivations of the
  four added HOLALA primitive inference rules (without `ETA_AX`).
- `holLight_conj`, `holala_conj`: derived conjunction introduction `CONJ` in both kernels
  (`main.tex:1291`).
- `holala_to_holLight`: constructive simulation of `HOLALADeriv withEta sig` inside
  `HOLLightDeriv withEta sig` (for both `withEta = false` and `withEta = true`).
- `holLight_to_holala`: constructive simulation of `HOLLightDeriv true sig` inside
  `HOLALADeriv true sig`.

## Main results

- `holLight_defTop_holala` and `holLight_defAnd_holala`: HOL Light proves HOLALA's Table 1
  definitions of `⊤` and `∧` without `ETA_AX`.
- `holala_recover_defTop`, `holala_recover_defAnd`, `holala_recover_defImp`,
  `holala_recover_defForall`: HOLALA recovers all four HOL Light definitions (`→` and `∀` using
  `ETA_AX`, `main.tex:1329`).
- `holLight_equiv_holala`: equivalence of `HOLLightKernel true sig` and `HOLALAKernel true sig`
  as `Cslib.Logic.InferenceSystem` instances.
-/

public section

namespace Papers.arxiv_2412_20973

/-! ### Auxiliary Syntactic Helpers -/

/-- Closing a variable that does not occur free in `M` leaves `M` unchanged. -/
theorem closeTerm_of_not_mem_fv {k x : Nat} {A : HolType} :
    ∀ {M : HolTerm}, (x, A) ∉ HolTerm.fv M → HolTerm.closeTerm k x A M = M
  | .bvar _, _ => by simp
  | .fvar y B, h => by
    simp only [HolTerm.fv_fvar, Finset.mem_singleton, Prod.mk.injEq, not_and] at h
    simp only [HolTerm.closeTerm_fvar]
    have hf : (y == x && B == A) = false := by
      cases h₁ : (y == x) <;> cases h₂ : (B == A) <;> simp_all
    rw [hf]; rfl
  | .const _ _, _ => by simp
  | .abs _ M, h => by
    simp only [HolTerm.closeTerm_abs, HolTerm.abs.injEq, true_and]
    exact closeTerm_of_not_mem_fv (by simpa using h)
  | .app M N, h => by
    simp only [HolTerm.fv_app, Finset.mem_union, not_or] at h
    simp only [HolTerm.closeTerm_app, closeTerm_of_not_mem_fv h.1, closeTerm_of_not_mem_fv h.2]

private theorem singleSubst_wellTyped {sig : ConstSig} {x : Nat} {A : HolType} {u : HolTerm}
    (hu : HolTerm.WellTyped sig u A) :
    ∀ y B, HolTerm.WellTyped sig (HolTerm.singleSubst x A u y B) B := by
  intro y B
  by_cases h : y = x ∧ B = A
  · rcases h with ⟨rfl, rfl⟩
    simpa using hu
  · rw [HolTerm.singleSubst_of_ne u h]
    exact .fvar

private theorem eqApp_subst (σ : Nat → HolType → HolTerm) (A : HolType) (s t : HolTerm) :
    HolTerm.subst σ (HolTerm.eqApp A s t) =
      HolTerm.eqApp A (HolTerm.subst σ s) (HolTerm.subst σ t) := by
  simp

private theorem finset_erase_singleton_union_self {α : Type*} [DecidableEq α] (a b : α) :
    (({a} : Finset α).erase b ∪ (∅ : Finset α).erase a) ∪ {a} = {a} := by
  ext x
  simp only [Finset.erase_empty, Finset.union_empty, Finset.mem_union, Finset.mem_erase,
    Finset.mem_singleton]
  constructor
  · rintro (⟨_, rfl⟩ | rfl) <;> rfl
  · intro h; exact Or.inr h

private theorem finset_erase_union_singleton_self {α : Type*} [DecidableEq α]
    (a : α) (Γ : Finset α) :
    Γ.erase a ∪ {a} = Γ ∪ {a} := by
  ext x
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
  by_cases hx : x = a
  · subst hx; simp
  · simp [hx]

/-! ### Part 1: Derived Rules of HOL Light (Without `ETA_AX`) -/

/-- Reindex the hypothesis context of a HOL Light derivation along a definitional equality. -/
def HOLLightDeriv.castCtx {withEta : Bool} {sig : ConstSig} {Γ Γ' : Finset HolTerm} {p : HolTerm}
    (h : Γ = Γ') (d : HOLLightDeriv withEta sig Γ p) :
    HOLLightDeriv withEta sig Γ' p :=
  h ▸ d

/-- Reindex the conclusion of a HOL Light derivation along a term equality. -/
def HOLLightDeriv.castConcl {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm} {p q : HolTerm}
    (h : p = q) (d : HOLLightDeriv withEta sig Γ p) :
    HOLLightDeriv withEta sig Γ q :=
  h ▸ d

@[simp] theorem HOLLightDeriv.size_castCtx {withEta : Bool} {sig : ConstSig}
    {Γ Γ' : Finset HolTerm} {p : HolTerm} (h : Γ = Γ') (d : HOLLightDeriv withEta sig Γ p) :
    (d.castCtx h).size = d.size := by
  subst h; rfl

@[simp] theorem HOLLightDeriv.size_castConcl {withEta : Bool} {sig : ConstSig}
    {Γ : Finset HolTerm} {p q : HolTerm} (h : p = q) (d : HOLLightDeriv withEta sig Γ p) :
    (d.castConcl h).size = d.size := by
  subst h; rfl

/-- Derived symmetry rule `SYM` in HOL Light: `Γ ⊢ s = t` yields `Γ ⊢ t = s`. -/
def holLight_sym {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm} {A : HolType}
    {s t : HolTerm} (d : HOLLightDeriv withEta sig Γ (HolTerm.eqApp A s t)) :
    HOLLightDeriv withEta sig Γ (HolTerm.eqApp A t s) :=
  let hs : HolTerm.WellTyped sig s A := (wellTyped_eqApp_iff.mp d.wellTyped.2).1
  let dEq : HOLLightDeriv withEta sig ∅ (HolTerm.eqApp _ (HolTerm.eqConst A) (HolTerm.eqConst A)) :=
    .refl (.const (sig.isInstance_eq A))
  let d1 := HOLLightDeriv.mkComb dEq d
  let d2 := HOLLightDeriv.mkComb d1 (.refl hs)
  (HOLLightDeriv.eqMp d2 (.refl hs)).castCtx (by simp)

/-- Derived full β-conversion in HOL Light: `∅ ⊢ (λ x : A. body) u = body[u/0]`. -/
def holLight_betaConv {withEta : Bool} {sig : ConstSig} {A B : HolType} {body u : HolTerm}
    (hbody : HolTerm.HasType sig [A] body B) (hu : HolTerm.WellTyped sig u A) :
    HOLLightDeriv withEta sig ∅
      (HolTerm.eqApp B (.app (.abs A body) u) (HolTerm.open0 u body)) :=
  let x := HolTerm.freshId (HolTerm.fv body ∪ HolTerm.fv u)
  have hfresh : (x, A) ∉ HolTerm.fv body := fun h ↦
    HolTerm.freshId_not_mem (HolTerm.fv body ∪ HolTerm.fv u) A (Finset.mem_union_left _ h)
  let body' := HolTerm.open0 (.fvar x A) body
  have hbody' : HolTerm.WellTyped sig body' B := hbody.open0 .fvar
  have hclose : HolTerm.close0 x A body' = body :=
    HolTerm.closeTerm_openTerm_fresh 0 x A hfresh
  let dBeta : HOLLightDeriv withEta sig ∅
      (HolTerm.eqApp B (.app (.abs A body) (.fvar x A)) body') :=
    (HOLLightDeriv.beta (x := x) (A := A) hbody').castConcl (by rw [hclose])
  let σ := HolTerm.singleSubst x A u
  have hσ := singleSubst_wellTyped hu
  have hAbs : HolTerm.subst σ (.abs A body) = .abs A body :=
    HolTerm.singleSubst_of_not_mem_fv (by simpa using hfresh)
  have hBody' : HolTerm.subst σ body' = HolTerm.open0 u body :=
    HolTerm.singleSubst_open0 hu hfresh
  ((HOLLightDeriv.inst σ hσ dBeta).castCtx (by simp)).castConcl (by
    dsimp only [σ]
    rw [eqApp_subst, HolTerm.subst_app, hAbs, HolTerm.subst_fvar, HolTerm.singleSubst_self, hBody'])

/-- Derived truth theorem `TRUTH` in HOL Light: `∅ ⊢ ⊤`. -/
def holLight_truth {withEta : Bool} {sig : ConstSig} :
    HOLLightDeriv withEta sig ∅ HolTerm.topConst :=
  let hId : HolTerm.WellTyped sig (.abs .bool (.bvar 0)) (HolType.bool.arr .bool) :=
    .abs (.bvar rfl)
  (HOLLightDeriv.eqMp (holLight_sym .defTop) (.refl hId)).castCtx (by simp)

/-- Derived single-assumption weakening `ADD_ASSUM` in HOL Light:
`Γ ⊢ B` yields `Γ ∪ {A} ⊢ B`. -/
def holLight_addAssum {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm} {A B : HolTerm}
    (hA : HolTerm.WellTyped sig A .bool) (d : HOLLightDeriv withEta sig Γ B) :
    HOLLightDeriv withEta sig (Γ ∪ {A}) B :=
  let hB : HolTerm.WellTyped sig B .bool := d.wellTyped.2
  let d1 := HOLLightDeriv.deductAntisym (.assume hA) (.refl hB)
  let d2 := (HOLLightDeriv.eqMp d1 (.assume hA)).castCtx (finset_erase_singleton_union_self A _)
  (HOLLightDeriv.eqMp d2 d).castCtx (Finset.union_comm _ _)

/-- Derived `EQT_INTRO` in HOL Light: `Γ ⊢ p` yields `Γ ⊢ p = ⊤`. -/
def holLight_eqtIntro {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm} {p : HolTerm}
    (d : HOLLightDeriv withEta sig Γ p) :
    HOLLightDeriv withEta sig Γ (HolTerm.eqApp .bool p HolTerm.topConst) :=
  let d0 : HOLLightDeriv withEta sig (Γ.erase HolTerm.topConst)
      (HolTerm.eqApp .bool p HolTerm.topConst) :=
    (HOLLightDeriv.deductAntisym d holLight_truth).castCtx (by simp)
  if h : HolTerm.topConst ∈ Γ then
    (holLight_addAssum (.const sig.isInstance_top) d0).castCtx (by
      ext x
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      by_cases hx : x = HolTerm.topConst
      · subst hx; simp [h]
      · simp [hx])
  else
    d0.castCtx (Finset.erase_eq_of_notMem h)

/-- Derived `EQT_ELIM` in HOL Light: `Γ ⊢ p = ⊤` yields `Γ ⊢ p`. -/
def holLight_eqtElim {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm} {p : HolTerm}
    (d : HOLLightDeriv withEta sig Γ (HolTerm.eqApp .bool p HolTerm.topConst)) :
    HOLLightDeriv withEta sig Γ p :=
  (HOLLightDeriv.eqMp (holLight_sym d) holLight_truth).castCtx (by simp)

/-- Unfolding `p ∧ q` in HOL Light: `∅ ⊢ (p ∧ q) = ((λ f. f p q) = (λ f. f ⊤ ⊤))`. -/
def holLight_andUnfold {withEta : Bool} {sig : ConstSig} {p q : HolTerm}
    (hp : HolTerm.WellTyped sig p .bool) (hq : HolTerm.WellTyped sig q .bool) :
    let fTy := HolType.bool.arr (HolType.bool.arr .bool)
    HOLLightDeriv withEta sig ∅
      (HolTerm.eqApp .bool (HolTerm.andApp p q)
        (HolTerm.eqApp (fTy.arr .bool)
          (.abs fTy (.app (.app (.bvar 0) p) q))
          (.abs fTy (.app (.app (.bvar 0) HolTerm.topConst) HolTerm.topConst)))) := by
  intro fTy
  have hbody1 : HolTerm.HasType sig [.bool]
      (.abs .bool (HolTerm.eqApp (fTy.arr .bool)
        (.abs fTy (.app (.app (.bvar 0) (.bvar 2)) (.bvar 1)))
        (.abs fTy (.app (.app (.bvar 0) HolTerm.topConst) HolTerm.topConst))))
      (HolType.bool.arr .bool) :=
    .abs (.app (.app (.const (sig.isInstance_eq _))
      (.abs (.app (.app (.bvar rfl) (.bvar rfl)) (.bvar rfl))))
      (.abs (.app (.app (.bvar rfl) (.const (sig.isInstance_top))) (.const (sig.isInstance_top)))))
  have hbody2 : HolTerm.HasType sig [.bool]
      (HolTerm.eqApp (fTy.arr .bool)
        (.abs fTy (.app (.app (.bvar 0) p) (.bvar 1)))
        (.abs fTy (.app (.app (.bvar 0) HolTerm.topConst) HolTerm.topConst))) .bool :=
    .app (.app (.const (sig.isInstance_eq _))
      (.abs (.app (.app (.bvar rfl) (by simpa using hp.weaken_append (B' := [fTy, .bool])))
        (.bvar rfl))))
      (.abs (.app (.app (.bvar rfl) (.const (sig.isInstance_top))) (.const (sig.isInstance_top))))
  have d1 := HOLLightDeriv.mkComb (HOLLightDeriv.mkComb (.defAnd (withEta := withEta) (sig := sig))
    (.refl hp)) (.refl hq)
  have dBeta1 := holLight_betaConv (withEta := withEta) (sig := sig) hbody1 hp
  have hOpen1 : HolTerm.open0 p (.abs .bool (HolTerm.eqApp (fTy.arr .bool)
      (.abs fTy (.app (.app (.bvar 0) (.bvar 2)) (.bvar 1)))
      (.abs fTy (.app (.app (.bvar 0) HolTerm.topConst) HolTerm.topConst)))) =
      .abs .bool (HolTerm.eqApp (fTy.arr .bool)
        (.abs fTy (.app (.app (.bvar 0) p) (.bvar 1)))
        (.abs fTy (.app (.app (.bvar 0) HolTerm.topConst) HolTerm.topConst))) := by
    simp
  have dBeta1' := HOLLightDeriv.mkComb (dBeta1.castConcl (by rw [hOpen1])) (.refl hq)
  have dBeta2 := holLight_betaConv (withEta := withEta) (sig := sig) hbody2 hq
  have hOpen2 : HolTerm.open0 q (HolTerm.eqApp (fTy.arr .bool)
      (.abs fTy (.app (.app (.bvar 0) p) (.bvar 1)))
      (.abs fTy (.app (.app (.bvar 0) HolTerm.topConst) HolTerm.topConst))) =
      HolTerm.eqApp (fTy.arr .bool)
        (.abs fTy (.app (.app (.bvar 0) p) q))
        (.abs fTy (.app (.app (.bvar 0) HolTerm.topConst) HolTerm.topConst)) := by
    simp [hp.openTerm_eq]
  exact (HOLLightDeriv.trans (HOLLightDeriv.trans d1 dBeta1')
    (dBeta2.castConcl (by rw [hOpen2]))).castCtx (by simp)

/-- Derived conjunction introduction `CONJ` in HOL Light (`main.tex:1291`):
`Γ ⊢ p` and `Δ ⊢ q` yield `Γ ∪ Δ ⊢ p ∧ q`. -/
def holLight_conj {withEta : Bool} {sig : ConstSig} {Γ Δ : Finset HolTerm} {p q : HolTerm}
    (d₁ : HOLLightDeriv withEta sig Γ p) (d₂ : HOLLightDeriv withEta sig Δ q) :
    HOLLightDeriv withEta sig (Γ ∪ Δ) (HolTerm.andApp p q) := by
  let hp := d₁.wellTyped.2
  let hq := d₂.wellTyped.2
  let fTy := HolType.bool.arr (HolType.bool.arr .bool)
  let f := HolTerm.freshId (HolTerm.fvCtx (Γ ∪ Δ) ∪ HolTerm.fv p ∪ HolTerm.fv q)
  have hfreshCtx : (f, fTy) ∉ HolTerm.fvCtx (Γ ∪ Δ) := fun h ↦
    HolTerm.freshId_not_mem _ fTy (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hfreshP : (f, fTy) ∉ HolTerm.fv p := fun h ↦
    HolTerm.freshId_not_mem _ fTy (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hfreshQ : (f, fTy) ∉ HolTerm.fv q := fun h ↦
    HolTerm.freshId_not_mem _ fTy (Finset.mem_union_right _ h)
  have e1 := holLight_eqtIntro d₁
  have e2 := holLight_eqtIntro d₂
  have dApp := (HOLLightDeriv.mkComb
    (HOLLightDeriv.mkComb (.refl (.fvar (x := f) (A := fTy))) e1) e2).castCtx
      (Γ' := Γ ∪ Δ) (by simp)
  have dAbs := (HOLLightDeriv.abs (x := f) (A := fTy) hfreshCtx dApp).castConcl
    (q := HolTerm.eqApp (fTy.arr .bool)
      (.abs fTy (.app (.app (.bvar 0) p) q))
      (.abs fTy (.app (.app (.bvar 0) HolTerm.topConst) HolTerm.topConst))) (by
    simp only [HolTerm.closeTerm_app, HolTerm.closeTerm_fvar, HolTerm.closeTerm_const,
      beq_self_eq_true, Bool.and_self, ↓reduceIte, closeTerm_of_not_mem_fv hfreshP,
      closeTerm_of_not_mem_fv hfreshQ])
  exact (HOLLightDeriv.eqMp (holLight_sym (holLight_andUnfold hp hq)) dAbs).castCtx (by simp)

/-- Helper: applying the `i`-th projection (`λ x y. x` or `λ x y. y`) to `λ f. f a b`
reduces to `a` or `b` in HOL Light. -/
private def holLight_proj1Red {withEta : Bool} {sig : ConstSig} {a b : HolTerm}
    (ha : HolTerm.WellTyped sig a .bool) (hb : HolTerm.WellTyped sig b .bool) :
    let fTy := HolType.bool.arr (HolType.bool.arr .bool)
    let k1 : HolTerm := .abs .bool (.abs .bool (.bvar 1))
    HOLLightDeriv withEta sig ∅
      (HolTerm.eqApp .bool (.app (.abs fTy (.app (.app (.bvar 0) a) b)) k1) a) := by
  intro fTy k1
  have hk1 : HolTerm.WellTyped sig k1 fTy := .abs (.abs (.bvar rfl))
  have hF : HolTerm.HasType sig [fTy] (.app (.app (.bvar 0) a) b) .bool :=
    .app (.app (.bvar rfl) (by simpa using ha.weaken_append (B' := [fTy])))
      (by simpa using hb.weaken_append (B' := [fTy]))
  have hK1Body : HolTerm.HasType sig [.bool] (.abs .bool (.bvar 1)) (HolType.bool.arr .bool) :=
    .abs (.bvar rfl)
  have d1 := (holLight_betaConv (withEta := withEta) (sig := sig) hF hk1).castConcl
    (q := HolTerm.eqApp .bool (.app (.abs fTy (.app (.app (.bvar 0) a) b)) k1) (.app (.app k1 a) b))
    (by simp [ha.openTerm_eq, hb.openTerm_eq])
  have d2 := HOLLightDeriv.mkComb
    ((holLight_betaConv (withEta := withEta) (sig := sig) hK1Body ha).castConcl
      (q := HolTerm.eqApp (HolType.bool.arr .bool) (.app k1 a) (.abs .bool a))
      (by simp [k1]))
    (.refl hb)
  have d3 := (holLight_betaConv (withEta := withEta) (sig := sig)
    (by simpa using ha.weaken_append (B' := [.bool])) hb).castConcl
    (q := HolTerm.eqApp .bool (.app (.abs .bool a) b) a)
    (by simp [ha.openTerm_eq])
  exact (HOLLightDeriv.trans (HOLLightDeriv.trans d1 d2) d3).castCtx (by simp)

private def holLight_proj2Red {withEta : Bool} {sig : ConstSig} {a b : HolTerm}
    (ha : HolTerm.WellTyped sig a .bool) (hb : HolTerm.WellTyped sig b .bool) :
    let fTy := HolType.bool.arr (HolType.bool.arr .bool)
    let k2 : HolTerm := .abs .bool (.abs .bool (.bvar 0))
    HOLLightDeriv withEta sig ∅
      (HolTerm.eqApp .bool (.app (.abs fTy (.app (.app (.bvar 0) a) b)) k2) b) := by
  intro fTy k2
  have hk2 : HolTerm.WellTyped sig k2 fTy := .abs (.abs (.bvar rfl))
  have hF : HolTerm.HasType sig [fTy] (.app (.app (.bvar 0) a) b) .bool :=
    .app (.app (.bvar rfl) (by simpa using ha.weaken_append (B' := [fTy])))
      (by simpa using hb.weaken_append (B' := [fTy]))
  have hK2Body : HolTerm.HasType sig [.bool] (.abs .bool (.bvar 0)) (HolType.bool.arr .bool) :=
    .abs (.bvar rfl)
  have d1 := (holLight_betaConv (withEta := withEta) (sig := sig) hF hk2).castConcl
    (q := HolTerm.eqApp .bool (.app (.abs fTy (.app (.app (.bvar 0) a) b)) k2) (.app (.app k2 a) b))
    (by simp [ha.openTerm_eq, hb.openTerm_eq])
  have d2 := HOLLightDeriv.mkComb
    ((holLight_betaConv (withEta := withEta) (sig := sig) hK2Body ha).castConcl
      (q := HolTerm.eqApp (HolType.bool.arr .bool) (.app k2 a) (.abs .bool (.bvar 0)))
      (by simp [k2]))
    (.refl hb)
  have d3 := (holLight_betaConv (withEta := withEta) (sig := sig)
    (.bvar rfl : HolTerm.HasType sig [.bool] (.bvar 0) .bool) hb).castConcl
    (q := HolTerm.eqApp .bool (.app (.abs .bool (.bvar 0)) b) b)
    (by simp)
  exact (HOLLightDeriv.trans (HOLLightDeriv.trans d1 d2) d3).castCtx (by simp)

private theorem wellTyped_andApp_iff {sig : ConstSig} {p q : HolTerm} :
    HolTerm.WellTyped sig (HolTerm.andApp p q) .bool ↔
      HolTerm.WellTyped sig p .bool ∧ HolTerm.WellTyped sig q .bool := by
  constructor
  · intro h
    cases h with
    | app h₁ hq =>
      cases h₁ with
      | app hand hp =>
        cases hand
        exact ⟨hp, hq⟩
  · rintro ⟨hp, hq⟩
    exact .app (.app (.const sig.isInstance_and) hp) hq

/-- Derived left conjunction elimination `CONJUNCT1` in HOL Light: `Γ ⊢ p ∧ q` yields `Γ ⊢ p`. -/
def holLight_conjunct1 {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm} {p q : HolTerm}
    (d : HOLLightDeriv withEta sig Γ (HolTerm.andApp p q)) :
    HOLLightDeriv withEta sig Γ p := by
  rcases wellTyped_andApp_iff.mp d.wellTyped.2 with ⟨hp, hq⟩
  let htop : HolTerm.WellTyped sig HolTerm.topConst .bool := .const sig.isInstance_top
  let k1 : HolTerm := .abs .bool (.abs .bool (.bvar 1))
  have hk1 : HolTerm.WellTyped sig k1 (HolType.bool.arr (HolType.bool.arr .bool)) :=
    .abs (.abs (.bvar rfl))
  have dEq := (HOLLightDeriv.eqMp (holLight_andUnfold hp hq) d).castCtx (Γ' := Γ) (by simp)
  have dApp := (HOLLightDeriv.mkComb dEq (.refl hk1)).castCtx (Γ' := Γ) (by simp)
  have dL := holLight_sym (holLight_proj1Red (withEta := withEta) (sig := sig) hp hq)
  have dR := holLight_proj1Red (withEta := withEta) (sig := sig) htop htop
  have dPTop := (HOLLightDeriv.trans (HOLLightDeriv.trans dL dApp) dR).castCtx (Γ' := Γ) (by simp)
  exact holLight_eqtElim dPTop

/-- Derived right conjunction elimination `CONJUNCT2` in HOL Light: `Γ ⊢ p ∧ q` yields `Γ ⊢ q`. -/
def holLight_conjunct2 {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm} {p q : HolTerm}
    (d : HOLLightDeriv withEta sig Γ (HolTerm.andApp p q)) :
    HOLLightDeriv withEta sig Γ q := by
  rcases wellTyped_andApp_iff.mp d.wellTyped.2 with ⟨hp, hq⟩
  let htop : HolTerm.WellTyped sig HolTerm.topConst .bool := .const sig.isInstance_top
  let k2 : HolTerm := .abs .bool (.abs .bool (.bvar 0))
  have hk2 : HolTerm.WellTyped sig k2 (HolType.bool.arr (HolType.bool.arr .bool)) :=
    .abs (.abs (.bvar rfl))
  have dEq := (HOLLightDeriv.eqMp (holLight_andUnfold hp hq) d).castCtx (Γ' := Γ) (by simp)
  have dApp := (HOLLightDeriv.mkComb dEq (.refl hk2)).castCtx (Γ' := Γ) (by simp)
  have dL := holLight_sym (holLight_proj2Red (withEta := withEta) (sig := sig) hp hq)
  have dR := holLight_proj2Red (withEta := withEta) (sig := sig) htop htop
  have dQTop := (HOLLightDeriv.trans (HOLLightDeriv.trans dL dApp) dR).castCtx (Γ' := Γ) (by simp)
  exact holLight_eqtElim dQTop

/-- Unfolding `p → q` in HOL Light: `∅ ⊢ (p → q) = ((p ∧ q) = p)`. -/
def holLight_impUnfold {withEta : Bool} {sig : ConstSig} {p q : HolTerm}
    (hp : HolTerm.WellTyped sig p .bool) (hq : HolTerm.WellTyped sig q .bool) :
    HOLLightDeriv withEta sig ∅
      (HolTerm.eqApp .bool (HolTerm.impApp p q)
        (HolTerm.eqApp .bool (HolTerm.andApp p q) p)) := by
  have hbody1 : HolTerm.HasType sig [.bool]
      (.abs .bool (HolTerm.eqApp .bool (HolTerm.andApp (.bvar 1) (.bvar 0)) (.bvar 1)))
      (HolType.bool.arr .bool) :=
    .abs (.app (.app (.const (sig.isInstance_eq .bool))
      (.app (.app (.const sig.isInstance_and) (.bvar rfl)) (.bvar rfl))) (.bvar rfl))
  have hbody2 : HolTerm.HasType sig [.bool]
      (HolTerm.eqApp .bool (HolTerm.andApp p (.bvar 0)) p) .bool :=
    .app (.app (.const (sig.isInstance_eq .bool))
      (.app (.app (.const sig.isInstance_and) (by simpa using hp.weaken_append (B' := [.bool])))
        (.bvar rfl))) (by simpa using hp.weaken_append (B' := [.bool]))
  have d1 := HOLLightDeriv.mkComb (HOLLightDeriv.mkComb (.defImp (withEta := withEta) (sig := sig))
    (.refl hp)) (.refl hq)
  have dBeta1 := (holLight_betaConv (withEta := withEta) (sig := sig) hbody1 hp).castConcl
    (q := HolTerm.eqApp (HolType.bool.arr .bool) (.app holLightImpDef p)
      (.abs .bool (HolTerm.eqApp .bool (HolTerm.andApp p (.bvar 0)) p)))
    (by simp)
  have dBeta1' := HOLLightDeriv.mkComb dBeta1 (.refl hq)
  have dBeta2 := (holLight_betaConv (withEta := withEta) (sig := sig) hbody2 hq).castConcl
    (q := HolTerm.eqApp .bool
      (.app (.abs .bool (HolTerm.eqApp .bool (HolTerm.andApp p (.bvar 0)) p)) q)
      (HolTerm.eqApp .bool (HolTerm.andApp p q) p))
    (by simp [hp.openTerm_eq])
  exact (HOLLightDeriv.trans (HOLLightDeriv.trans d1 dBeta1') dBeta2).castCtx (by simp)

/-- HOL Light derives HOLALA's primitive rule `MP` (without `ETA_AX`):
`Γ ⊢ p → q` and `Δ ⊢ p` yield `Γ ∪ Δ ⊢ q`. -/
def holLight_mp {withEta : Bool} {sig : ConstSig} {Γ Δ : Finset HolTerm} {p q : HolTerm}
    (d₁ : HOLLightDeriv withEta sig Γ (HolTerm.impApp p q))
    (d₂ : HOLLightDeriv withEta sig Δ p) :
    HOLLightDeriv withEta sig (Γ ∪ Δ) q := by
  rcases wellTyped_impApp_iff.mp d₁.wellTyped.2 with ⟨hp, hq⟩
  have dEq := (HOLLightDeriv.eqMp (holLight_impUnfold hp hq) d₁).castCtx (Γ' := Γ) (by simp)
  have dAnd := HOLLightDeriv.eqMp (holLight_sym dEq) d₂
  exact holLight_conjunct2 dAnd

/-- HOL Light derives HOLALA's primitive rule `DISCH` (without `ETA_AX`):
`Γ ⊢ q` yields `Γ \ {p} ⊢ p → q`. -/
def holLight_disch {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm} {p q : HolTerm}
    (hp : HolTerm.WellTyped sig p .bool) (d : HOLLightDeriv withEta sig Γ q) :
    HOLLightDeriv withEta sig (Γ.erase p) (HolTerm.impApp p q) := by
  have hq := d.wellTyped.2
  have hpq : HolTerm.WellTyped sig (HolTerm.andApp p q) .bool :=
    wellTyped_andApp_iff.mpr ⟨hp, hq⟩
  have d1 := holLight_conj (.assume hp) d
  have d2 := holLight_conjunct1 (.assume (withEta := withEta) (sig := sig) hpq)
  have dEq := (HOLLightDeriv.deductAntisym d1 d2).castCtx (Γ' := Γ.erase p) (by simp)
  exact (HOLLightDeriv.eqMp (holLight_sym (holLight_impUnfold hp hq)) dEq).castCtx (by simp)

/-- Unfolding `∀_A P` in HOL Light: `∅ ⊢ (∀_A P) = (P = λ x : A. ⊤)`. -/
def holLight_forallUnfold {withEta : Bool} {sig : ConstSig} {A : HolType} {P : HolTerm}
    (hP : HolTerm.WellTyped sig P (A.arr .bool)) :
    HOLLightDeriv withEta sig ∅
      (HolTerm.eqApp .bool (.app (HolTerm.forallConst A) P)
        (HolTerm.eqApp (A.arr .bool) P (.abs A HolTerm.topConst))) := by
  have hbody : HolTerm.HasType sig [A.arr .bool]
      (HolTerm.eqApp (A.arr .bool) (.bvar 0) (.abs A HolTerm.topConst)) .bool :=
    .app (.app (.const (sig.isInstance_eq (A.arr .bool))) (.bvar rfl))
      (.abs (.const sig.isInstance_top))
  have d1 := HOLLightDeriv.mkComb (.defForall (withEta := withEta) (sig := sig) A) (.refl hP)
  have d2 := (holLight_betaConv (withEta := withEta) (sig := sig) hbody hP).castConcl
    (q := HolTerm.eqApp .bool (.app (holLightForallDef A) P)
      (HolTerm.eqApp (A.arr .bool) P (.abs A HolTerm.topConst)))
    (by simp)
  exact (HOLLightDeriv.trans d1 d2).castCtx (by simp)

/-- HOL Light derives HOLALA's primitive rule `GEN` (without `ETA_AX`):
`Γ ⊢ p` with `(x, A) ∉ fv(Γ)` yields `Γ ⊢ ∀ x : A. p`. -/
def holLight_gen {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm} {x : Nat} {A : HolType}
    {p : HolTerm} (hfresh : (x, A) ∉ HolTerm.fvCtx Γ) (d : HOLLightDeriv withEta sig Γ p) :
    HOLLightDeriv withEta sig Γ (HolTerm.forallAbs A (HolTerm.close0 x A p)) := by
  have hp := d.wellTyped.2
  have dEq := holLight_eqtIntro d
  have dAbs := (HOLLightDeriv.abs (x := x) (A := A) hfresh dEq).castConcl
    (q := HolTerm.eqApp (A.arr .bool) (.abs A (HolTerm.close0 x A p)) (.abs A HolTerm.topConst))
    (by simp)
  have hP : HolTerm.WellTyped sig (.abs A (HolTerm.close0 x A p)) (A.arr .bool) := hp.abs_close0
  exact (HOLLightDeriv.eqMp (holLight_sym (holLight_forallUnfold hP)) dAbs).castCtx (by simp)

/-- HOL Light derives HOLALA's primitive rule `SPEC` (without `ETA_AX`):
`Γ ⊢ ∀ x : A. body` yields `Γ ⊢ body[u/0]`. -/
def holLight_spec {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm} {A : HolType}
    {body u : HolTerm} (hu : HolTerm.WellTyped sig u A)
    (d : HOLLightDeriv withEta sig Γ (HolTerm.forallAbs A body)) :
    HOLLightDeriv withEta sig Γ (HolTerm.open0 u body) := by
  have hbody : HolTerm.HasType sig [A] body .bool := wellTyped_forallAbs_iff.mp d.wellTyped.2
  have hP : HolTerm.WellTyped sig (.abs A body) (A.arr .bool) := .abs hbody
  have dEq := (HOLLightDeriv.eqMp (holLight_forallUnfold hP) d).castCtx (Γ' := Γ) (by simp)
  have dApp := (HOLLightDeriv.mkComb dEq (.refl hu)).castCtx (Γ' := Γ) (by simp)
  have dL := holLight_sym (holLight_betaConv (withEta := withEta) (sig := sig) hbody hu)
  have dR := (holLight_betaConv (withEta := withEta) (sig := sig)
    (.const sig.isInstance_top : HolTerm.HasType sig [A] HolTerm.topConst .bool) hu).castConcl
    (q := HolTerm.eqApp .bool (.app (.abs A HolTerm.topConst) u) HolTerm.topConst)
    (by simp)
  have dTop := (HOLLightDeriv.trans (HOLLightDeriv.trans dL dApp) dR).castCtx (Γ' := Γ) (by simp)
  exact holLight_eqtElim dTop

/-- HOL Light derives HOLALA's Table 1 definition of `⊤` (`⊤ = ∀ x : bool. x → x`) without
`ETA_AX`. -/
def holLight_defTop_holala {withEta : Bool} {sig : ConstSig} :
    HOLLightDeriv withEta sig ∅ (HolTerm.eqApp .bool HolTerm.topConst holalaTopDef) := by
  let x : HolTerm := .fvar 0 .bool
  have hx : HolTerm.WellTyped sig x .bool := .fvar
  have dImp : HOLLightDeriv withEta sig ∅ (HolTerm.impApp x x) :=
    (holLight_disch hx (.assume hx)).castCtx (by simp)
  have dForall : HOLLightDeriv withEta sig ∅ holalaTopDef :=
    (holLight_gen (x := 0) (A := .bool) (by simp) dImp).castConcl (by
      simp [x])
  exact (HOLLightDeriv.deductAntisym holLight_truth dForall).castCtx (by simp)

/-- HOL Light derives HOLALA's (repaired) Table 1 definition of `∧`
(`∧ = λ p q. ∀ x. (p → (q → x)) → x`) without `ETA_AX`. -/
def holLight_defAnd_holala {withEta : Bool} {sig : ConstSig} :
    HOLLightDeriv withEta sig ∅
      (HolTerm.eqApp (HolType.bool.arr (HolType.bool.arr .bool))
        HolTerm.andConst holalaAndDef) := by
  let p : HolTerm := .fvar 0 .bool
  let q : HolTerm := .fvar 1 .bool
  let x : HolTerm := .fvar 2 .bool
  have hp : HolTerm.WellTyped sig p .bool := .fvar
  have hq : HolTerm.WellTyped sig q .bool := .fvar
  have hx : HolTerm.WellTyped sig x .bool := .fvar
  have hpq : HolTerm.WellTyped sig (HolTerm.andApp p q) .bool :=
    wellTyped_andApp_iff.mpr ⟨hp, hq⟩
  let H : HolTerm := HolTerm.impApp p (HolTerm.impApp q x)
  have hH : HolTerm.WellTyped sig H .bool :=
    wellTyped_impApp_iff.mpr ⟨hp, wellTyped_impApp_iff.mpr ⟨hq, hx⟩⟩
  let rhs : HolTerm := HolTerm.forallAbs .bool
    (HolTerm.impApp (HolTerm.impApp p (HolTerm.impApp q (.bvar 0))) (.bvar 0))
  have hrhs : HolTerm.WellTyped sig rhs .bool :=
    wellTyped_forallAbs_iff.mpr (.app (.app (.const sig.isInstance_imp)
      (.app (.app (.const sig.isInstance_imp) .fvar)
        (.app (.app (.const sig.isInstance_imp) .fvar) (.bvar rfl)))) (.bvar rfl))
  -- Direction 1: {p ∧ q} ⊢ ∀ x. (p → (q → x)) → x
  have dP : HOLLightDeriv withEta sig {HolTerm.andApp p q} p :=
    holLight_conjunct1 (.assume hpq)
  have dQ : HOLLightDeriv withEta sig {HolTerm.andApp p q} q :=
    holLight_conjunct2 (.assume hpq)
  have dX : HOLLightDeriv withEta sig ({H} ∪ {HolTerm.andApp p q}) x :=
    (holLight_mp (holLight_mp (.assume hH) dP) dQ).castCtx (by
      ext t; simp only [Finset.mem_union, Finset.mem_singleton]; tauto)
  have hneH : HolTerm.andApp p q ≠ H := by
    simp [H]
  have dDischH : HOLLightDeriv withEta sig {HolTerm.andApp p q} (HolTerm.impApp H x) :=
    (holLight_disch hH dX).castCtx (by
      ext t
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl⟩
        · exact absurd rfl hne
        · rfl
      · rintro rfl
        exact ⟨hneH, Or.inr rfl⟩)
  have hfreshX : (2, HolType.bool) ∉ HolTerm.fvCtx ({HolTerm.andApp p q} : Finset HolTerm) := by
    simp [p, q]
  have dDir1 : HOLLightDeriv withEta sig {HolTerm.andApp p q} rhs :=
    (holLight_gen (x := 2) (A := .bool) hfreshX dDischH).castConcl (by
      simp [rhs, H, p, q, x])
  -- Direction 2: {∀ x. (p → (q → x)) → x} ⊢ p ∧ q
  have dSpec : HOLLightDeriv withEta sig {rhs}
      (HolTerm.impApp (HolTerm.impApp p (HolTerm.impApp q (HolTerm.andApp p q)))
        (HolTerm.andApp p q)) :=
    (holLight_spec hpq (.assume hrhs)).castConcl (by
      simp [p, q])
  have dConjPQ : HOLLightDeriv withEta sig ({p} ∪ {q}) (HolTerm.andApp p q) :=
    holLight_conj (.assume hp) (.assume hq)
  have hnePQ : p ≠ q := by simp [p, q]
  have dImp1 : HOLLightDeriv withEta sig {p} (HolTerm.impApp q (HolTerm.andApp p q)) :=
    (holLight_disch hq dConjPQ).castCtx (by
      ext t
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl⟩
        · rfl
        · exact absurd rfl hne
      · rintro rfl
        exact ⟨hnePQ, Or.inl rfl⟩)
  have dImp2 : HOLLightDeriv withEta sig ∅
      (HolTerm.impApp p (HolTerm.impApp q (HolTerm.andApp p q))) :=
    (holLight_disch hp dImp1).castCtx (by simp)
  have dDir2 : HOLLightDeriv withEta sig {rhs} (HolTerm.andApp p q) :=
    (holLight_mp dSpec dImp2).castCtx (by simp)
  -- Combine into ∅ ⊢ (p ∧ q) = rhs, rewrite LHS via holLight_andUnfold, then ABS q and ABS p
  have dEqPQ : HOLLightDeriv withEta sig ∅ (HolTerm.eqApp .bool (HolTerm.andApp p q) rhs) :=
    (HOLLightDeriv.deductAntisym dDir2 dDir1).castCtx (by simp)
  have dBodyEq := (HOLLightDeriv.trans (holLight_sym (holLight_andUnfold hp hq)) dEqPQ).castCtx
    (Γ' := ∅) (by simp)
  have dAbsQ := HOLLightDeriv.abs (x := 1) (A := .bool) (by simp) dBodyEq
  have dAbsP := (HOLLightDeriv.abs (x := 0) (A := .bool) (by simp) dAbsQ).castConcl
    (q := HolTerm.eqApp (HolType.bool.arr (HolType.bool.arr .bool)) holLightAndDef holalaAndDef)
    (by
      simp [rhs, p, q])
  exact (HOLLightDeriv.trans .defAnd dAbsP).castCtx (by simp)

/-- **Conservativity Theorem (`main.tex:1291`)**: Every HOLALA derivation (with or without
`ETA_AX`) translates constructively into a HOL Light derivation of the exact same sequent. -/
def holala_to_holLight {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm} {p : HolTerm} :
    HOLALADeriv withEta sig Γ p → HOLLightDeriv withEta sig Γ p
  | .assume hA => .assume hA
  | .refl ht => .refl ht
  | .trans d₁ d₂ => .trans (holala_to_holLight d₁) (holala_to_holLight d₂)
  | .mkComb d₁ d₂ => .mkComb (holala_to_holLight d₁) (holala_to_holLight d₂)
  | .abs hfresh d => .abs hfresh (holala_to_holLight d)
  | .beta hbody => .beta hbody
  | .eqMp d₁ d₂ => .eqMp (holala_to_holLight d₁) (holala_to_holLight d₂)
  | .deductAntisym d₁ d₂ => .deductAntisym (holala_to_holLight d₁) (holala_to_holLight d₂)
  | .inst σ hσ d => .inst σ hσ (holala_to_holLight d)
  | .instType θ d => .instType θ (holala_to_holLight d)
  | .mp d₁ d₂ => holLight_mp (holala_to_holLight d₁) (holala_to_holLight d₂)
  | .disch hp d => holLight_disch hp (holala_to_holLight d)
  | .gen hfresh d => holLight_gen hfresh (holala_to_holLight d)
  | .spec hu d => holLight_spec hu (holala_to_holLight d)
  | .defTop => holLight_defTop_holala
  | .defAnd => holLight_defAnd_holala
  | .defExists A => .defExists A
  | .defOr => .defOr
  | .defBot => .defBot
  | .defNot => .defNot
  | .etaAx hEta hf => .etaAx hEta hf

/-! ### Part 2: Derived Rules of HOLALA and Recovery of HOL Light Definitions (`main.tex:1329`) -/

/-- Reindex the hypothesis context of a HOLALA derivation along a definitional equality. -/
def HOLALADeriv.castCtx {withEta : Bool} {sig : ConstSig} {Γ Γ' : Finset HolTerm} {p : HolTerm}
    (h : Γ = Γ') (d : HOLALADeriv withEta sig Γ p) :
    HOLALADeriv withEta sig Γ' p :=
  h ▸ d

/-- Reindex the conclusion of a HOLALA derivation along a term equality. -/
def HOLALADeriv.castConcl {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm} {p q : HolTerm}
    (h : p = q) (d : HOLALADeriv withEta sig Γ p) :
    HOLALADeriv withEta sig Γ q :=
  h ▸ d

@[simp] theorem HOLALADeriv.size_castCtx {withEta : Bool} {sig : ConstSig}
    {Γ Γ' : Finset HolTerm} {p : HolTerm} (h : Γ = Γ') (d : HOLALADeriv withEta sig Γ p) :
    (d.castCtx h).size = d.size := by
  subst h; rfl

@[simp] theorem HOLALADeriv.size_castConcl {withEta : Bool} {sig : ConstSig}
    {Γ : Finset HolTerm} {p q : HolTerm} (h : p = q) (d : HOLALADeriv withEta sig Γ p) :
    (d.castConcl h).size = d.size := by
  subst h; rfl

/-- Derived symmetry rule `SYM` in HOLALA: `Γ ⊢ s = t` yields `Γ ⊢ t = s`. -/
def holala_sym {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm} {A : HolType}
    {s t : HolTerm} (d : HOLALADeriv withEta sig Γ (HolTerm.eqApp A s t)) :
    HOLALADeriv withEta sig Γ (HolTerm.eqApp A t s) :=
  let hs : HolTerm.WellTyped sig s A := (wellTyped_eqApp_iff.mp d.wellTyped.2).1
  let dEq : HOLALADeriv withEta sig ∅ (HolTerm.eqApp _ (HolTerm.eqConst A) (HolTerm.eqConst A)) :=
    .refl (.const (sig.isInstance_eq A))
  let d1 := HOLALADeriv.mkComb dEq d
  let d2 := HOLALADeriv.mkComb d1 (.refl hs)
  (HOLALADeriv.eqMp d2 (.refl hs)).castCtx (by simp)

/-- Derived full β-conversion in HOLALA: `∅ ⊢ (λ x : A. body) u = body[u/0]`. -/
def holala_betaConv {withEta : Bool} {sig : ConstSig} {A B : HolType} {body u : HolTerm}
    (hbody : HolTerm.HasType sig [A] body B) (hu : HolTerm.WellTyped sig u A) :
    HOLALADeriv withEta sig ∅
      (HolTerm.eqApp B (.app (.abs A body) u) (HolTerm.open0 u body)) :=
  let x := HolTerm.freshId (HolTerm.fv body ∪ HolTerm.fv u)
  have hfresh : (x, A) ∉ HolTerm.fv body := fun h ↦
    HolTerm.freshId_not_mem (HolTerm.fv body ∪ HolTerm.fv u) A (Finset.mem_union_left _ h)
  let body' := HolTerm.open0 (.fvar x A) body
  have hbody' : HolTerm.WellTyped sig body' B := hbody.open0 .fvar
  have hclose : HolTerm.close0 x A body' = body :=
    HolTerm.closeTerm_openTerm_fresh 0 x A hfresh
  let dBeta : HOLALADeriv withEta sig ∅
      (HolTerm.eqApp B (.app (.abs A body) (.fvar x A)) body') :=
    (HOLALADeriv.beta (x := x) (A := A) hbody').castConcl (by rw [hclose])
  let σ := HolTerm.singleSubst x A u
  have hσ := singleSubst_wellTyped hu
  have hAbs : HolTerm.subst σ (.abs A body) = .abs A body :=
    HolTerm.singleSubst_of_not_mem_fv (by simpa using hfresh)
  have hBody' : HolTerm.subst σ body' = HolTerm.open0 u body :=
    HolTerm.singleSubst_open0 hu hfresh
  ((HOLALADeriv.inst σ hσ dBeta).castCtx (by simp)).castConcl (by
    dsimp only [σ]
    rw [eqApp_subst, HolTerm.subst_app, hAbs, HolTerm.subst_fvar, HolTerm.singleSubst_self, hBody'])

/-- Derived truth theorem `TRUTH` in HOLALA: `∅ ⊢ ⊤`. -/
def holala_truth {withEta : Bool} {sig : ConstSig} :
    HOLALADeriv withEta sig ∅ HolTerm.topConst :=
  let x : HolTerm := .fvar 0 .bool
  have hx : HolTerm.WellTyped sig x .bool := .fvar
  let dImp : HOLALADeriv withEta sig ∅ (HolTerm.impApp x x) :=
    (HOLALADeriv.disch hx (.assume hx)).castCtx (by simp)
  let dTopDef : HOLALADeriv withEta sig ∅ holalaTopDef :=
    (HOLALADeriv.gen (x := 0) (A := .bool) (by simp) dImp).castConcl (by
      simp [x])
  (HOLALADeriv.eqMp (holala_sym .defTop) dTopDef).castCtx (by simp)

/-- Derived single-assumption weakening `ADD_ASSUM` in HOLALA (3 steps via `DISCH` + `MP`). -/
def holala_addAssum {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm} {A B : HolTerm}
    (hA : HolTerm.WellTyped sig A .bool) (d : HOLALADeriv withEta sig Γ B) :
    HOLALADeriv withEta sig (Γ ∪ {A}) B :=
  (HOLALADeriv.mp (HOLALADeriv.disch hA d) (.assume hA)).castCtx
    (finset_erase_union_singleton_self A Γ)

/-- Derived `EQT_INTRO` in HOLALA: `Γ ⊢ p` yields `Γ ⊢ p = ⊤`. -/
def holala_eqtIntro {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm} {p : HolTerm}
    (d : HOLALADeriv withEta sig Γ p) :
    HOLALADeriv withEta sig Γ (HolTerm.eqApp .bool p HolTerm.topConst) :=
  let d0 : HOLALADeriv withEta sig (Γ.erase HolTerm.topConst)
      (HolTerm.eqApp .bool p HolTerm.topConst) :=
    (HOLALADeriv.deductAntisym d holala_truth).castCtx (by simp)
  if h : HolTerm.topConst ∈ Γ then
    (holala_addAssum (.const sig.isInstance_top) d0).castCtx (by
      ext x
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      by_cases hx : x = HolTerm.topConst
      · subst hx; simp [h]
      · simp [hx])
  else
    d0.castCtx (Finset.erase_eq_of_notMem h)

/-- Derived `EQT_ELIM` in HOLALA: `Γ ⊢ p = ⊤` yields `Γ ⊢ p`. -/
def holala_eqtElim {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm} {p : HolTerm}
    (d : HOLALADeriv withEta sig Γ (HolTerm.eqApp .bool p HolTerm.topConst)) :
    HOLALADeriv withEta sig Γ p :=
  (HOLALADeriv.eqMp (holala_sym d) holala_truth).castCtx (by simp)

/-- Unfolding `p ∧ q` in HOLALA: `∅ ⊢ (p ∧ q) = ∀ x. (p → (q → x)) → x`. -/
def holala_andUnfold {withEta : Bool} {sig : ConstSig} {p q : HolTerm}
    (hp : HolTerm.WellTyped sig p .bool) (hq : HolTerm.WellTyped sig q .bool) :
    HOLALADeriv withEta sig ∅
      (HolTerm.eqApp .bool (HolTerm.andApp p q)
        (HolTerm.forallAbs .bool
          (HolTerm.impApp (HolTerm.impApp p (HolTerm.impApp q (.bvar 0))) (.bvar 0)))) := by
  have hbody1 : HolTerm.HasType sig [.bool]
      (.abs .bool (HolTerm.forallAbs .bool
        (HolTerm.impApp (HolTerm.impApp (.bvar 2) (HolTerm.impApp (.bvar 1) (.bvar 0)))
          (.bvar 0)))) (HolType.bool.arr .bool) :=
    .abs (.app (.const (sig.isInstance_forall .bool)) (.abs (.app (.app (.const sig.isInstance_imp)
      (.app (.app (.const sig.isInstance_imp) (.bvar rfl))
        (.app (.app (.const sig.isInstance_imp) (.bvar rfl)) (.bvar rfl))))
      (.bvar rfl))))
  have hbody2 : HolTerm.HasType sig [.bool]
      (HolTerm.forallAbs .bool
        (HolTerm.impApp (HolTerm.impApp p (HolTerm.impApp (.bvar 1) (.bvar 0))) (.bvar 0)))
      .bool :=
    .app (.const (sig.isInstance_forall .bool))
      (.abs (.app (.app (.const sig.isInstance_imp)
        (.app (.app (.const sig.isInstance_imp)
          (by simpa using hp.weaken_append (B' := [.bool, .bool])))
          (.app (.app (.const sig.isInstance_imp) (.bvar rfl)) (.bvar rfl))))
        (.bvar rfl)))
  have d1 := HOLALADeriv.mkComb (HOLALADeriv.mkComb (.defAnd (withEta := withEta) (sig := sig))
    (.refl hp)) (.refl hq)
  have dBeta1 := (holala_betaConv (withEta := withEta) (sig := sig) hbody1 hp).castConcl
    (q := HolTerm.eqApp (HolType.bool.arr .bool) (.app holalaAndDef p)
      (.abs .bool (HolTerm.forallAbs .bool
        (HolTerm.impApp (HolTerm.impApp p (HolTerm.impApp (.bvar 1) (.bvar 0))) (.bvar 0)))))
    (by simp)
  have dBeta1' := HOLALADeriv.mkComb dBeta1 (.refl hq)
  have dBeta2 := (holala_betaConv (withEta := withEta) (sig := sig) hbody2 hq).castConcl
    (q := HolTerm.eqApp .bool
      (.app (.abs .bool (HolTerm.forallAbs .bool
        (HolTerm.impApp (HolTerm.impApp p (HolTerm.impApp (.bvar 1) (.bvar 0))) (.bvar 0)))) q)
      (HolTerm.forallAbs .bool
        (HolTerm.impApp (HolTerm.impApp p (HolTerm.impApp q (.bvar 0))) (.bvar 0))))
    (by simp [hp.openTerm_eq])
  exact (HOLALADeriv.trans (HOLALADeriv.trans d1 dBeta1') dBeta2).castCtx (by simp)

/-- Derived conjunction introduction `CONJ` in HOLALA (`main.tex:1291`):
`Γ ⊢ p` and `Δ ⊢ q` yield `Γ ∪ Δ ⊢ p ∧ q`. -/
def holala_conj {withEta : Bool} {sig : ConstSig} {Γ Δ : Finset HolTerm} {p q : HolTerm}
    (d₁ : HOLALADeriv withEta sig Γ p) (d₂ : HOLALADeriv withEta sig Δ q) :
    HOLALADeriv withEta sig (Γ ∪ Δ) (HolTerm.andApp p q) := by
  have hp := d₁.wellTyped.2
  have hq := d₂.wellTyped.2
  let xId := HolTerm.freshId (HolTerm.fvCtx (Γ ∪ Δ) ∪ HolTerm.fv p ∪ HolTerm.fv q)
  let x : HolTerm := .fvar xId .bool
  have hfreshCtx : (xId, HolType.bool) ∉ HolTerm.fvCtx (Γ ∪ Δ) := fun h ↦
    HolTerm.freshId_not_mem _ .bool (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hfreshP : (xId, HolType.bool) ∉ HolTerm.fv p := fun h ↦
    HolTerm.freshId_not_mem _ .bool (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hfreshQ : (xId, HolType.bool) ∉ HolTerm.fv q := fun h ↦
    HolTerm.freshId_not_mem _ .bool (Finset.mem_union_right _ h)
  have hx : HolTerm.WellTyped sig x .bool := .fvar
  let H : HolTerm := HolTerm.impApp p (HolTerm.impApp q x)
  have hH : HolTerm.WellTyped sig H .bool :=
    wellTyped_impApp_iff.mpr ⟨hp, wellTyped_impApp_iff.mpr ⟨hq, hx⟩⟩
  have hH_not_in : H ∉ Γ ∪ Δ := fun hmem ↦ by
    apply hfreshCtx
    exact HolTerm.mem_fvCtx.mpr ⟨_, hmem, by simp [H, x]⟩
  have dX := HOLALADeriv.mp (HOLALADeriv.mp (.assume hH) d₁) d₂
  have dDisch := (HOLALADeriv.disch hH dX).castCtx (Γ' := Γ ∪ Δ) (by
    ext t
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, (rfl | ht) | ht⟩
      · exact absurd rfl hne
      · exact Or.inl ht
      · exact Or.inr ht
    · intro ht
      have hne : t ≠ H := fun heq ↦ hH_not_in (heq ▸ (Finset.mem_union.mpr ht))
      rcases ht with ht | ht
      · exact ⟨hne, Or.inl (Or.inr ht)⟩
      · exact ⟨hne, Or.inr ht⟩)
  have dGen := (HOLALADeriv.gen (x := xId) (A := .bool) hfreshCtx dDisch).castConcl
    (q := HolTerm.forallAbs .bool
      (HolTerm.impApp (HolTerm.impApp p (HolTerm.impApp q (.bvar 0))) (.bvar 0)))
    (by
      simp only [H, HolTerm.closeTerm_app, HolTerm.closeTerm_const, HolTerm.closeTerm_fvar, x,
        beq_self_eq_true, Bool.and_self, ↓reduceIte, closeTerm_of_not_mem_fv hfreshP,
        closeTerm_of_not_mem_fv hfreshQ])
  exact (HOLALADeriv.eqMp (holala_sym (holala_andUnfold hp hq)) dGen).castCtx (by simp)

/-- Derived left conjunction elimination `CONJUNCT1` in HOLALA: `Γ ⊢ p ∧ q` yields `Γ ⊢ p`. -/
def holala_conjunct1 {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm} {p q : HolTerm}
    (d : HOLALADeriv withEta sig Γ (HolTerm.andApp p q)) :
    HOLALADeriv withEta sig Γ p := by
  rcases wellTyped_andApp_iff.mp d.wellTyped.2 with ⟨hp, hq⟩
  have dForall := (HOLALADeriv.eqMp (holala_andUnfold hp hq) d).castCtx (Γ' := Γ) (by simp)
  have dSpec := (HOLALADeriv.spec hp dForall).castConcl
    (q := HolTerm.impApp (HolTerm.impApp p (HolTerm.impApp q p)) p)
    (by simp [hp.openTerm_eq, hq.openTerm_eq])
  have dK : HOLALADeriv withEta sig ∅ (HolTerm.impApp p (HolTerm.impApp q p)) :=
    (HOLALADeriv.disch hp (HOLALADeriv.disch hq (.assume hp))).castCtx (by
      ext t; simp only [Finset.mem_erase, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨hne, _, rfl⟩; exact hne rfl)
  exact (HOLALADeriv.mp dSpec dK).castCtx (by simp)

/-- Derived right conjunction elimination `CONJUNCT2` in HOLALA: `Γ ⊢ p ∧ q` yields `Γ ⊢ q`. -/
def holala_conjunct2 {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm} {p q : HolTerm}
    (d : HOLALADeriv withEta sig Γ (HolTerm.andApp p q)) :
    HOLALADeriv withEta sig Γ q := by
  rcases wellTyped_andApp_iff.mp d.wellTyped.2 with ⟨hp, hq⟩
  have dForall := (HOLALADeriv.eqMp (holala_andUnfold hp hq) d).castCtx (Γ' := Γ) (by simp)
  have dSpec := (HOLALADeriv.spec hq dForall).castConcl
    (q := HolTerm.impApp (HolTerm.impApp p (HolTerm.impApp q q)) q)
    (by simp [hp.openTerm_eq, hq.openTerm_eq])
  have dK : HOLALADeriv withEta sig ∅ (HolTerm.impApp p (HolTerm.impApp q q)) :=
    (HOLALADeriv.disch hp (HOLALADeriv.disch hq (.assume hq))).castCtx (by simp)
  exact (HOLALADeriv.mp dSpec dK).castCtx (by simp)

/-! ### Recovery of Original HOL Light Definitions in HOLALA (`main.tex:1329`) -/

/-- HOLALA recovers HOL Light's definition of `⊤` (`⊤ = ((λ p. p) = (λ p. p))`) unconditionally
(even without `ETA_AX`). -/
def holala_recover_defTop {withEta : Bool} {sig : ConstSig} :
    HOLALADeriv withEta sig ∅ (HolTerm.eqApp .bool HolTerm.topConst holLightTopDef) :=
  let hId : HolTerm.WellTyped sig (.abs .bool (.bvar 0)) (HolType.bool.arr .bool) :=
    .abs (.bvar rfl)
  (HOLALADeriv.deductAntisym holala_truth (.refl hId)).castCtx (by simp)

private def holala_proj1Red {withEta : Bool} {sig : ConstSig} {a b : HolTerm}
    (ha : HolTerm.WellTyped sig a .bool) (hb : HolTerm.WellTyped sig b .bool) :
    let fTy := HolType.bool.arr (HolType.bool.arr .bool)
    let k1 : HolTerm := .abs .bool (.abs .bool (.bvar 1))
    HOLALADeriv withEta sig ∅
      (HolTerm.eqApp .bool (.app (.abs fTy (.app (.app (.bvar 0) a) b)) k1) a) := by
  intro fTy k1
  have hk1 : HolTerm.WellTyped sig k1 fTy := .abs (.abs (.bvar rfl))
  have hF : HolTerm.HasType sig [fTy] (.app (.app (.bvar 0) a) b) .bool :=
    .app (.app (.bvar rfl) (by simpa using ha.weaken_append (B' := [fTy])))
      (by simpa using hb.weaken_append (B' := [fTy]))
  have hK1Body : HolTerm.HasType sig [.bool] (.abs .bool (.bvar 1)) (HolType.bool.arr .bool) :=
    .abs (.bvar rfl)
  have d1 := (holala_betaConv (withEta := withEta) (sig := sig) hF hk1).castConcl
    (q := HolTerm.eqApp .bool (.app (.abs fTy (.app (.app (.bvar 0) a) b)) k1) (.app (.app k1 a) b))
    (by simp [ha.openTerm_eq, hb.openTerm_eq])
  have d2 := HOLALADeriv.mkComb
    ((holala_betaConv (withEta := withEta) (sig := sig) hK1Body ha).castConcl
      (q := HolTerm.eqApp (HolType.bool.arr .bool) (.app k1 a) (.abs .bool a))
      (by simp [k1]))
    (.refl hb)
  have d3 := (holala_betaConv (withEta := withEta) (sig := sig)
    (by simpa using ha.weaken_append (B' := [.bool])) hb).castConcl
    (q := HolTerm.eqApp .bool (.app (.abs .bool a) b) a)
    (by simp [ha.openTerm_eq])
  exact (HOLALADeriv.trans (HOLALADeriv.trans d1 d2) d3).castCtx (by simp)

private def holala_proj2Red {withEta : Bool} {sig : ConstSig} {a b : HolTerm}
    (ha : HolTerm.WellTyped sig a .bool) (hb : HolTerm.WellTyped sig b .bool) :
    let fTy := HolType.bool.arr (HolType.bool.arr .bool)
    let k2 : HolTerm := .abs .bool (.abs .bool (.bvar 0))
    HOLALADeriv withEta sig ∅
      (HolTerm.eqApp .bool (.app (.abs fTy (.app (.app (.bvar 0) a) b)) k2) b) := by
  intro fTy k2
  have hk2 : HolTerm.WellTyped sig k2 fTy := .abs (.abs (.bvar rfl))
  have hF : HolTerm.HasType sig [fTy] (.app (.app (.bvar 0) a) b) .bool :=
    .app (.app (.bvar rfl) (by simpa using ha.weaken_append (B' := [fTy])))
      (by simpa using hb.weaken_append (B' := [fTy]))
  have hK2Body : HolTerm.HasType sig [.bool] (.abs .bool (.bvar 0)) (HolType.bool.arr .bool) :=
    .abs (.bvar rfl)
  have d1 := (holala_betaConv (withEta := withEta) (sig := sig) hF hk2).castConcl
    (q := HolTerm.eqApp .bool (.app (.abs fTy (.app (.app (.bvar 0) a) b)) k2) (.app (.app k2 a) b))
    (by simp [ha.openTerm_eq, hb.openTerm_eq])
  have d2 := HOLALADeriv.mkComb
    ((holala_betaConv (withEta := withEta) (sig := sig) hK2Body ha).castConcl
      (q := HolTerm.eqApp (HolType.bool.arr .bool) (.app k2 a) (.abs .bool (.bvar 0)))
      (by simp [k2]))
    (.refl hb)
  have d3 := (holala_betaConv (withEta := withEta) (sig := sig)
    (.bvar rfl : HolTerm.HasType sig [.bool] (.bvar 0) .bool) hb).castConcl
    (q := HolTerm.eqApp .bool (.app (.abs .bool (.bvar 0)) b) b)
    (by simp)
  exact (HOLALADeriv.trans (HOLALADeriv.trans d1 d2) d3).castCtx (by simp)

/-- HOLALA recovers HOL Light's definition of `∧` (`∧ = λ p q. (λ f. f p q) = (λ f. f ⊤ ⊤)`)
unconditionally (even without `ETA_AX`). -/
def holala_recover_defAnd {withEta : Bool} {sig : ConstSig} :
    HOLALADeriv withEta sig ∅
      (HolTerm.eqApp (HolType.bool.arr (HolType.bool.arr .bool))
        HolTerm.andConst holLightAndDef) := by
  let fTy := HolType.bool.arr (HolType.bool.arr .bool)
  let p : HolTerm := .fvar 0 .bool
  let q : HolTerm := .fvar 1 .bool
  have hp : HolTerm.WellTyped sig p .bool := .fvar
  have hq : HolTerm.WellTyped sig q .bool := .fvar
  have htop : HolTerm.WellTyped sig HolTerm.topConst .bool := .const sig.isInstance_top
  have hpq : HolTerm.WellTyped sig (HolTerm.andApp p q) .bool :=
    wellTyped_andApp_iff.mpr ⟨hp, hq⟩
  let hlBody : HolTerm := HolTerm.eqApp (fTy.arr .bool)
    (.abs fTy (.app (.app (.bvar 0) p) q))
    (.abs fTy (.app (.app (.bvar 0) HolTerm.topConst) HolTerm.topConst))
  have hHlBody : HolTerm.WellTyped sig hlBody .bool :=
    wellTyped_eqApp_iff.mpr ⟨
      .abs (.app (.app (.bvar rfl) .fvar) .fvar),
      .abs (.app (.app (.bvar rfl) (.const sig.isInstance_top)) (.const sig.isInstance_top))⟩
  -- Direction 1: {p ∧ q} ⊢ (λ f. f p q) = (λ f. f ⊤ ⊤)
  have eP := holala_eqtIntro (holala_conjunct1 (.assume (withEta := withEta) (sig := sig) hpq))
  have eQ := holala_eqtIntro (holala_conjunct2 (.assume (withEta := withEta) (sig := sig) hpq))
  have dApp := (HOLALADeriv.mkComb
    (HOLALADeriv.mkComb (.refl (.fvar (x := 2) (A := fTy))) eP) eQ).castCtx
      (Γ' := {HolTerm.andApp p q}) (by simp)
  have hfreshF : (2, fTy) ∉ HolTerm.fvCtx ({HolTerm.andApp p q} : Finset HolTerm) := by
    simp [p, q, fTy]
  have dDir1 : HOLALADeriv withEta sig {HolTerm.andApp p q} hlBody :=
    (HOLALADeriv.abs (x := 2) (A := fTy) hfreshF dApp).castConcl (by
      simp [hlBody, p, q, fTy])
  -- Direction 2: {(λ f. f p q) = (λ f. f ⊤ ⊤)} ⊢ p ∧ q
  let k1 : HolTerm := .abs .bool (.abs .bool (.bvar 1))
  let k2 : HolTerm := .abs .bool (.abs .bool (.bvar 0))
  have hk1 : HolTerm.WellTyped sig k1 fTy := .abs (.abs (.bvar rfl))
  have hk2 : HolTerm.WellTyped sig k2 fTy := .abs (.abs (.bvar rfl))
  have dP : HOLALADeriv withEta sig {hlBody} p := by
    have dA := (HOLALADeriv.mkComb (.assume (withEta := withEta) hHlBody) (.refl hk1)).castCtx
      (Γ' := {hlBody}) (by simp [hlBody])
    have dL := holala_sym (holala_proj1Red (withEta := withEta) (sig := sig) hp hq)
    have dR := holala_proj1Red (withEta := withEta) (sig := sig) htop htop
    exact holala_eqtElim ((HOLALADeriv.trans (HOLALADeriv.trans dL dA) dR).castCtx
      (Γ' := {hlBody}) (by simp))
  have dQ : HOLALADeriv withEta sig {hlBody} q := by
    have dA := (HOLALADeriv.mkComb (.assume (withEta := withEta) hHlBody) (.refl hk2)).castCtx
      (Γ' := {hlBody}) (by simp [hlBody])
    have dL := holala_sym (holala_proj2Red (withEta := withEta) (sig := sig) hp hq)
    have dR := holala_proj2Red (withEta := withEta) (sig := sig) htop htop
    exact holala_eqtElim ((HOLALADeriv.trans (HOLALADeriv.trans dL dA) dR).castCtx
      (Γ' := {hlBody}) (by simp))
  have dDir2 : HOLALADeriv withEta sig {hlBody} (HolTerm.andApp p q) :=
    (holala_conj dP dQ).castCtx (by simp)
  -- Combine with holala_andUnfold, then ABS q, ABS p, and TRANS defAnd
  have dEqPQ : HOLALADeriv withEta sig ∅ (HolTerm.eqApp .bool (HolTerm.andApp p q) hlBody) :=
    (HOLALADeriv.deductAntisym dDir2 dDir1).castCtx (by simp)
  have dBodyEq := (HOLALADeriv.trans (holala_sym (holala_andUnfold hp hq)) dEqPQ).castCtx
    (Γ' := ∅) (by simp)
  have dAbsQ := HOLALADeriv.abs (x := 1) (A := .bool) (by simp) dBodyEq
  have dAbsP := (HOLALADeriv.abs (x := 0) (A := .bool) (by simp) dAbsQ).castConcl
    (q := HolTerm.eqApp (HolType.bool.arr (HolType.bool.arr .bool)) holalaAndDef holLightAndDef)
    (by
      simp [hlBody, p, q, fTy])
  exact (HOLALADeriv.trans .defAnd dAbsP).castCtx (by simp)

/-- **Recovery of `→` in HOLALA + `ETA_AX` (`main.tex:1329`)**:
With extensionality (`withEta = true`), HOLALA derives HOL Light's original definition
`(→) = λ p q. (p ∧ q) = p`. -/
def holala_recover_defImp {sig : ConstSig} :
    HOLALADeriv true sig ∅
      (HolTerm.eqApp (HolType.bool.arr (HolType.bool.arr .bool))
        HolTerm.impConst holLightImpDef) := by
  let p : HolTerm := .fvar 0 .bool
  let q : HolTerm := .fvar 1 .bool
  have hp : HolTerm.WellTyped sig p .bool := .fvar
  have hq : HolTerm.WellTyped sig q .bool := .fvar
  have hpq : HolTerm.WellTyped sig (HolTerm.andApp p q) .bool :=
    wellTyped_andApp_iff.mpr ⟨hp, hq⟩
  have hImp : HolTerm.WellTyped sig (HolTerm.impApp p q) .bool :=
    wellTyped_impApp_iff.mpr ⟨hp, hq⟩
  let rhs : HolTerm := HolTerm.eqApp .bool (HolTerm.andApp p q) p
  have hrhs : HolTerm.WellTyped sig rhs .bool := wellTyped_eqApp_iff.mpr ⟨hpq, hp⟩
  -- Direction 1: {p → q} ⊢ (p ∧ q) = p
  have dQ : HOLALADeriv true sig ({HolTerm.impApp p q} ∪ {p}) q :=
    HOLALADeriv.mp (.assume hImp) (.assume hp)
  have dAnd : HOLALADeriv true sig ({p} ∪ {HolTerm.impApp p q}) (HolTerm.andApp p q) :=
    (holala_conj (.assume hp) dQ).castCtx (by
      ext t; simp only [Finset.mem_union, Finset.mem_singleton]; tauto)
  have dP1 : HOLALADeriv true sig {HolTerm.andApp p q} p :=
    holala_conjunct1 (.assume hpq)
  have hneImpP : HolTerm.impApp p q ≠ p := by
    simp [p]
  have dDir1 : HOLALADeriv true sig {HolTerm.impApp p q} rhs :=
    (HOLALADeriv.deductAntisym dAnd dP1).castCtx (by
      ext t
      simp only [Finset.erase_singleton, Finset.union_empty, Finset.mem_erase, Finset.mem_union,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl⟩
        · exact absurd rfl hne
        · rfl
      · rintro rfl
        exact ⟨hneImpP, Or.inr rfl⟩)
  -- Direction 2: {(p ∧ q) = p} ⊢ p → q
  have dAnd2 : HOLALADeriv true sig ({rhs} ∪ {p}) (HolTerm.andApp p q) :=
    HOLALADeriv.eqMp (holala_sym (.assume hrhs)) (.assume hp)
  have dQ2 : HOLALADeriv true sig ({rhs} ∪ {p}) q := holala_conjunct2 dAnd2
  have hneRhsP : rhs ≠ p := by
    simp [rhs, p]
  have dDir2 : HOLALADeriv true sig {rhs} (HolTerm.impApp p q) :=
    (HOLALADeriv.disch hp dQ2).castCtx (by
      ext t
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl⟩
        · rfl
        · exact absurd rfl hne
      · rintro rfl
        exact ⟨hneRhsP, Or.inl rfl⟩)
  -- Combine into ∅ ⊢ (p → q) = ((p ∧ q) = p), then ABS q + ETA_AX + ABS p + ETA_AX
  have dEqPQ : HOLALADeriv true sig ∅ (HolTerm.eqApp .bool (HolTerm.impApp p q) rhs) :=
    (HOLALADeriv.deductAntisym dDir2 dDir1).castCtx (by simp)
  have dAbsQ : HOLALADeriv true sig ∅
      (HolTerm.eqApp (HolType.bool.arr .bool)
        (.abs .bool (.app (.app HolTerm.impConst p) (.bvar 0)))
        (.abs .bool (HolTerm.eqApp .bool (HolTerm.andApp p (.bvar 0)) p))) :=
    (HOLALADeriv.abs (x := 1) (A := .bool) (by simp) dEqPQ).castConcl (by
      simp [rhs, p, q])
  have hImpP : HolTerm.WellTyped sig (.app HolTerm.impConst p) (HolType.bool.arr .bool) :=
    .app (.const sig.isInstance_imp) hp
  have dEtaQ : HOLALADeriv true sig ∅
      (HolTerm.eqApp (HolType.bool.arr .bool)
        (.abs .bool (.app (.app HolTerm.impConst p) (.bvar 0))) (.app HolTerm.impConst p)) :=
    .etaAx rfl hImpP
  have dAfterEtaQ := (HOLALADeriv.trans (holala_sym dEtaQ) dAbsQ).castCtx (Γ' := ∅) (by simp)
  have dAbsP : HOLALADeriv true sig ∅
      (HolTerm.eqApp (HolType.bool.arr (HolType.bool.arr .bool))
        (.abs .bool (.app HolTerm.impConst (.bvar 0))) holLightImpDef) :=
    (HOLALADeriv.abs (x := 0) (A := .bool) (by simp) dAfterEtaQ).castConcl (by
      simp [p])
  have dEtaP : HOLALADeriv true sig ∅
      (HolTerm.eqApp (HolType.bool.arr (HolType.bool.arr .bool))
        (.abs .bool (.app HolTerm.impConst (.bvar 0))) HolTerm.impConst) :=
    .etaAx rfl (.const sig.isInstance_imp)
  exact (HOLALADeriv.trans (holala_sym dEtaP) dAbsP).castCtx (by simp)

/-- **Recovery of `∀_A` in HOLALA + `ETA_AX` (`main.tex:1329`)**:
With extensionality (`withEta = true`), HOLALA derives HOL Light's original definition
`(∀_A) = λ P : A → bool. (P = λ x : A. ⊤)`. -/
def holala_recover_defForall {sig : ConstSig} (A : HolType) :
    HOLALADeriv true sig ∅
      (HolTerm.eqApp ((A.arr .bool).arr .bool)
        (HolTerm.forallConst A) (holLightForallDef A)) := by
  let p : HolTerm := .fvar 0 (A.arr .bool)
  let x : HolTerm := .fvar 1 A
  have hp : HolTerm.WellTyped sig p (A.arr .bool) := .fvar
  have hx : HolTerm.WellTyped sig x A := .fvar
  have hfaP : HolTerm.WellTyped sig (.app (HolTerm.forallConst A) p) .bool :=
    .app (.const (sig.isInstance_forall A)) hp
  let rhs : HolTerm := HolTerm.eqApp (A.arr .bool) p (.abs A HolTerm.topConst)
  have hrhs : HolTerm.WellTyped sig rhs .bool :=
    wellTyped_eqApp_iff.mpr ⟨hp, .abs (.const sig.isInstance_top)⟩
  -- η-conversion for p: ∅ ⊢ (λ x : A. p x) = p
  have dEtaP : HOLALADeriv true sig ∅
      (HolTerm.eqApp (A.arr .bool) (.abs A (.app p (.bvar 0))) p) :=
    .etaAx rfl hp
  have dFaEta : HOLALADeriv true sig ∅
      (HolTerm.eqApp .bool (HolTerm.forallAbs A (.app p (.bvar 0)))
        (.app (HolTerm.forallConst A) p)) :=
    (HOLALADeriv.mkComb (.refl (.const (sig.isInstance_forall A))) dEtaP).castCtx (by simp)
  -- Direction 1: {∀_A p} ⊢ p = λ x : A. ⊤
  have dFaAbs : HOLALADeriv true sig {.app (HolTerm.forallConst A) p}
      (HolTerm.forallAbs A (.app p (.bvar 0))) :=
    (HOLALADeriv.eqMp (holala_sym dFaEta) (.assume hfaP)).castCtx (by simp)
  have dPX : HOLALADeriv true sig {.app (HolTerm.forallConst A) p} (.app p x) :=
    (HOLALADeriv.spec hx dFaAbs).castConcl (by simp [p])
  have dPXTop := holala_eqtIntro dPX
  have hfreshX1 : (1, A) ∉ HolTerm.fvCtx ({.app (HolTerm.forallConst A) p} : Finset HolTerm) := by
    simp [p]
  have dAbsX : HOLALADeriv true sig {.app (HolTerm.forallConst A) p}
      (HolTerm.eqApp (A.arr .bool) (.abs A (.app p (.bvar 0))) (.abs A HolTerm.topConst)) :=
    (HOLALADeriv.abs (x := 1) (A := A) hfreshX1 dPXTop).castConcl (by
      simp [p, x])
  have dDir1 : HOLALADeriv true sig {.app (HolTerm.forallConst A) p} rhs :=
    (HOLALADeriv.trans (holala_sym dEtaP) dAbsX).castCtx (by simp)
  -- Direction 2: {p = λ x : A. ⊤} ⊢ ∀_A p
  have dAppX := (HOLALADeriv.mkComb (.assume (withEta := true) hrhs) (.refl hx)).castCtx
    (Γ' := {rhs}) (by simp [rhs])
  have dBetaTop := (holala_betaConv (withEta := true) (sig := sig)
    (.const sig.isInstance_top : HolTerm.HasType sig [A] HolTerm.topConst .bool) hx).castConcl
    (q := HolTerm.eqApp .bool (.app (.abs A HolTerm.topConst) x) HolTerm.topConst)
    (by simp)
  have dPXTop2 := (HOLALADeriv.trans dAppX dBetaTop).castCtx (Γ' := {rhs}) (by simp)
  have dPX2 := holala_eqtElim dPXTop2
  have hfreshX2 : (1, A) ∉ HolTerm.fvCtx ({rhs} : Finset HolTerm) := by
    simp [rhs, p]
  have dGenX : HOLALADeriv true sig {rhs} (HolTerm.forallAbs A (.app p (.bvar 0))) :=
    (HOLALADeriv.gen (x := 1) (A := A) hfreshX2 dPX2).castConcl (by
      simp [p, x])
  have dDir2 : HOLALADeriv true sig {rhs} (.app (HolTerm.forallConst A) p) :=
    (HOLALADeriv.eqMp dFaEta dGenX).castCtx (by simp)
  -- Combine into ∅ ⊢ (∀_A p) = (p = λ x. ⊤), then ABS p + ETA_AX on ∀_A
  have dEq : HOLALADeriv true sig ∅
      (HolTerm.eqApp .bool (.app (HolTerm.forallConst A) p) rhs) :=
    (HOLALADeriv.deductAntisym dDir2 dDir1).castCtx (by simp)
  have dAbsP : HOLALADeriv true sig ∅
      (HolTerm.eqApp ((A.arr .bool).arr .bool)
        (.abs (A.arr .bool) (.app (HolTerm.forallConst A) (.bvar 0))) (holLightForallDef A)) :=
    (HOLALADeriv.abs (x := 0) (A := A.arr .bool) (by simp) dEq).castConcl (by
      simp [rhs, p])
  have dEtaFa : HOLALADeriv true sig ∅
      (HolTerm.eqApp ((A.arr .bool).arr .bool)
        (.abs (A.arr .bool) (.app (HolTerm.forallConst A) (.bvar 0)))
        (HolTerm.forallConst A)) :=
    .etaAx rfl (.const (sig.isInstance_forall A))
  exact (HOLALADeriv.trans (holala_sym dEtaFa) dAbsP).castCtx (by simp)

/-- **Reverse Simulation Theorem (`main.tex:1329`)**: With `ETA_AX` (`withEta = true`), every
HOL Light derivation translates constructively into a HOLALA derivation of the exact same
sequent. -/
def holLight_to_holala {sig : ConstSig} {Γ : Finset HolTerm} {p : HolTerm} :
    HOLLightDeriv true sig Γ p → HOLALADeriv true sig Γ p
  | .assume hA => .assume hA
  | .refl ht => .refl ht
  | .trans d₁ d₂ => .trans (holLight_to_holala d₁) (holLight_to_holala d₂)
  | .mkComb d₁ d₂ => .mkComb (holLight_to_holala d₁) (holLight_to_holala d₂)
  | .abs hfresh d => .abs hfresh (holLight_to_holala d)
  | .beta hbody => .beta hbody
  | .eqMp d₁ d₂ => .eqMp (holLight_to_holala d₁) (holLight_to_holala d₂)
  | .deductAntisym d₁ d₂ => .deductAntisym (holLight_to_holala d₁) (holLight_to_holala d₂)
  | .inst σ hσ d => .inst σ hσ (holLight_to_holala d)
  | .instType θ d => .instType θ (holLight_to_holala d)
  | .defTop => holala_recover_defTop
  | .defAnd => holala_recover_defAnd
  | .defImp => holala_recover_defImp
  | .defForall A => holala_recover_defForall A
  | .defExists A => .defExists A
  | .defOr => .defOr
  | .defBot => .defBot
  | .defNot => .defNot
  | .etaAx hEta hf => .etaAx hEta hf

/-- **Full Logical Equivalence Theorem (Section 3, `main.tex:1291, 1329`)**:
With `ETA_AX`, `HOLLightKernel true sig` and `HOLALAKernel true sig` derive the exact same
sequents as `Cslib.Logic.InferenceSystem` instances. -/
theorem holLight_equiv_holala (sig : ConstSig) (Γ : Finset HolTerm) (p : HolTerm) :
    Cslib.Logic.InferenceSystem.DerivableIn (HOLLightKernel true sig) (Γ, p) ↔
      Cslib.Logic.InferenceSystem.DerivableIn (HOLALAKernel true sig) (Γ, p) :=
  ⟨fun ⟨d⟩ ↦ ⟨holLight_to_holala d⟩, fun ⟨d⟩ ↦ ⟨holala_to_holLight d⟩⟩

/-! ### Step-Count Characterizations of Derived Rules (`main.tex:1291`) -/

/-- Exact primitive step count of HOL Light's derived `SYM` rule. -/
theorem holLight_sym_size {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm}
    {A : HolType} {s t : HolTerm} (d : HOLLightDeriv withEta sig Γ (HolTerm.eqApp A s t)) :
    (holLight_sym d).size = d.size + 6 := by
  unfold holLight_sym
  rw [HOLLightDeriv.size_castCtx, HOLLightDeriv.size_eqMp, HOLLightDeriv.size_mkComb,
    HOLLightDeriv.size_mkComb, HOLLightDeriv.size_refl, HOLLightDeriv.size_refl]
  omega

/-- Exact primitive step count of HOL Light's derived full β-conversion. -/
theorem holLight_betaConv_size {withEta : Bool} {sig : ConstSig} {A B : HolType}
    {body u : HolTerm} (hbody : HolTerm.HasType sig [A] body B) (hu : HolTerm.WellTyped sig u A) :
    (holLight_betaConv (withEta := withEta) hbody hu).size = 2 := by
  unfold holLight_betaConv
  refine (HOLLightDeriv.size_castConcl _ _).trans ?_
  refine (HOLLightDeriv.size_castCtx _ _).trans ?_
  refine (HOLLightDeriv.size_inst _ _ _).trans ?_
  rw [HOLLightDeriv.size_castConcl, HOLLightDeriv.size_beta]

private theorem holLight_truth_size {withEta : Bool} {sig : ConstSig} :
    (holLight_truth (withEta := withEta) (sig := sig)).size = 9 := by
  unfold holLight_truth
  refine (HOLLightDeriv.size_castCtx _ _).trans ?_
  refine (HOLLightDeriv.size_eqMp _ _).trans ?_
  rw [holLight_sym_size, HOLLightDeriv.size_defTop]
  exact congrArg (fun n ↦ 1 + 6 + n + 1) (HOLLightDeriv.size_refl _)

private theorem holLight_eqtIntro_size_ge {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm}
    {p : HolTerm} (d : HOLLightDeriv withEta sig Γ p) :
    d.size + 10 ≤ (holLight_eqtIntro d).size := by
  unfold holLight_eqtIntro
  split_ifs
  · unfold holLight_addAssum
    rw [HOLLightDeriv.size_castCtx, HOLLightDeriv.size_castCtx, HOLLightDeriv.size_eqMp,
      HOLLightDeriv.size_castCtx, HOLLightDeriv.size_eqMp, HOLLightDeriv.size_deductAntisym,
      HOLLightDeriv.size_assume, HOLLightDeriv.size_refl, HOLLightDeriv.size_castCtx,
      HOLLightDeriv.size_deductAntisym, holLight_truth_size]
    omega
  · rw [HOLLightDeriv.size_castCtx, HOLLightDeriv.size_castCtx, HOLLightDeriv.size_deductAntisym,
      holLight_truth_size]

private theorem holLight_andUnfold_size {withEta : Bool} {sig : ConstSig} {p q : HolTerm}
    (hp : HolTerm.WellTyped sig p .bool) (hq : HolTerm.WellTyped sig q .bool) :
    (holLight_andUnfold (withEta := withEta) hp hq).size = 13 := by
  unfold holLight_andUnfold
  refine (HOLLightDeriv.size_castCtx _ _).trans ?_
  refine (HOLLightDeriv.size_trans _ _).trans ?_
  have hL : ∀ {a b : Nat}, a = 10 → b = 2 → a + b + 1 = 13 := by omega
  apply hL
  · refine (HOLLightDeriv.size_trans _ _).trans ?_
    have hL2 : ∀ {a b : Nat}, a = 5 → b = 4 → a + b + 1 = 10 := by omega
    apply hL2
    · rw [HOLLightDeriv.size_mkComb, HOLLightDeriv.size_mkComb, HOLLightDeriv.size_defAnd,
        HOLLightDeriv.size_refl, HOLLightDeriv.size_refl]
    · refine (HOLLightDeriv.size_mkComb _ _).trans ?_
      have hL3 : ∀ {a b : Nat}, a = 2 → b = 1 → a + b + 1 = 4 := by omega
      exact hL3 ((HOLLightDeriv.size_castConcl _ _).trans (holLight_betaConv_size _ _))
        (HOLLightDeriv.size_refl _)
  · exact (HOLLightDeriv.size_castConcl _ _).trans (holLight_betaConv_size _ _)

/-- Exact primitive step count of HOLALA's derived `SYM` rule. -/
theorem holala_sym_size {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm}
    {A : HolType} {s t : HolTerm} (d : HOLALADeriv withEta sig Γ (HolTerm.eqApp A s t)) :
    (holala_sym d).size = d.size + 6 := by
  unfold holala_sym
  rw [HOLALADeriv.size_castCtx, HOLALADeriv.size_eqMp, HOLALADeriv.size_mkComb,
    HOLALADeriv.size_mkComb, HOLALADeriv.size_refl, HOLALADeriv.size_refl]
  omega

/-- Exact primitive step count of HOLALA's derived full β-conversion. -/
theorem holala_betaConv_size {withEta : Bool} {sig : ConstSig} {A B : HolType}
    {body u : HolTerm} (hbody : HolTerm.HasType sig [A] body B) (hu : HolTerm.WellTyped sig u A) :
    (holala_betaConv (withEta := withEta) hbody hu).size = 2 := by
  unfold holala_betaConv
  refine (HOLALADeriv.size_castConcl _ _).trans ?_
  refine (HOLALADeriv.size_castCtx _ _).trans ?_
  refine (HOLALADeriv.size_inst _ _ _).trans ?_
  rw [HOLALADeriv.size_castConcl, HOLALADeriv.size_beta]

private theorem holala_andUnfold_size {withEta : Bool} {sig : ConstSig} {p q : HolTerm}
    (hp : HolTerm.WellTyped sig p .bool) (hq : HolTerm.WellTyped sig q .bool) :
    (holala_andUnfold (withEta := withEta) hp hq).size = 13 := by
  unfold holala_andUnfold
  refine (HOLALADeriv.size_castCtx _ _).trans ?_
  refine (HOLALADeriv.size_trans _ _).trans ?_
  have hL : ∀ {a b : Nat}, a = 10 → b = 2 → a + b + 1 = 13 := by omega
  apply hL
  · refine (HOLALADeriv.size_trans _ _).trans ?_
    have hL2 : ∀ {a b : Nat}, a = 5 → b = 4 → a + b + 1 = 10 := by omega
    apply hL2
    · rw [HOLALADeriv.size_mkComb, HOLALADeriv.size_mkComb, HOLALADeriv.size_defAnd,
        HOLALADeriv.size_refl, HOLALADeriv.size_refl]
    · refine (HOLALADeriv.size_mkComb _ _).trans ?_
      have hL3 : ∀ {a b : Nat}, a = 2 → b = 1 → a + b + 1 = 4 := by omega
      exact hL3 ((HOLALADeriv.size_castConcl _ _).trans (holala_betaConv_size _ _))
        (HOLALADeriv.size_refl _)
  · exact (HOLALADeriv.size_castConcl _ _).trans (holala_betaConv_size _ _)

/-- Exact primitive step count of HOLALA's derived `CONJ` rule (`main.tex:1291`). -/
theorem holala_conj_size {withEta : Bool} {sig : ConstSig} {Γ Δ : Finset HolTerm} {p q : HolTerm}
    (d₁ : HOLALADeriv withEta sig Γ p) (d₂ : HOLALADeriv withEta sig Δ q) :
    (holala_conj d₁ d₂).size = d₁.size + d₂.size + 25 := by
  unfold holala_conj
  rw [HOLALADeriv.size_castCtx, HOLALADeriv.size_eqMp, holala_sym_size, holala_andUnfold_size,
    HOLALADeriv.size_castConcl, HOLALADeriv.size_gen, HOLALADeriv.size_castCtx,
    HOLALADeriv.size_disch, HOLALADeriv.size_mp, HOLALADeriv.size_mp, HOLALADeriv.size_assume]
  omega

/-- Lower bound on the primitive step count of HOL Light's derived `CONJ` rule (`main.tex:1291`). -/
theorem holLight_conj_size_ge {withEta : Bool} {sig : ConstSig} {Γ Δ : Finset HolTerm}
    {p q : HolTerm} (d₁ : HOLLightDeriv withEta sig Γ p) (d₂ : HOLLightDeriv withEta sig Δ q) :
    d₁.size + d₂.size + 44 ≤ (holLight_conj d₁ d₂).size := by
  have h1 := holLight_eqtIntro_size_ge d₁
  have h2 := holLight_eqtIntro_size_ge d₂
  unfold holLight_conj
  rw [HOLLightDeriv.size_castCtx, HOLLightDeriv.size_eqMp, holLight_sym_size,
    holLight_andUnfold_size, HOLLightDeriv.size_castConcl, HOLLightDeriv.size_abs,
    HOLLightDeriv.size_castCtx, HOLLightDeriv.size_mkComb, HOLLightDeriv.size_mkComb,
    HOLLightDeriv.size_refl]
  omega

/-- Lower bound on the primitive step count of HOL Light's derived `DISCH` rule. -/
theorem holLight_disch_size_ge {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm}
    {p q : HolTerm} (hp : HolTerm.WellTyped sig p .bool) (d : HOLLightDeriv withEta sig Γ q) :
    d.size + 45 ≤ (holLight_disch hp d).size := by
  unfold holLight_disch
  have hc := holLight_conj_size_ge (.assume (withEta := withEta) (sig := sig) hp) d
  rw [HOLLightDeriv.size_castCtx, HOLLightDeriv.size_eqMp, holLight_sym_size,
    HOLLightDeriv.size_castCtx, HOLLightDeriv.size_deductAntisym, HOLLightDeriv.size_assume] at *
  omega

/-- Lower bound on the primitive step count of HOL Light's derived `GEN` rule. -/
theorem holLight_gen_size_ge {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm}
    {x : Nat} {A : HolType} {p : HolTerm} (hfresh : (x, A) ∉ HolTerm.fvCtx Γ)
    (d : HOLLightDeriv withEta sig Γ p) :
    d.size + 11 ≤ (holLight_gen hfresh d).size := by
  unfold holLight_gen
  have he := holLight_eqtIntro_size_ge d
  rw [HOLLightDeriv.size_castCtx, HOLLightDeriv.size_eqMp, holLight_sym_size,
    HOLLightDeriv.size_castConcl, HOLLightDeriv.size_abs]
  omega

/-- Lower bound on the primitive step count of HOL Light's derived `MP` rule. -/
theorem holLight_mp_size_ge {withEta : Bool} {sig : ConstSig} {Γ Δ : Finset HolTerm}
    {p q : HolTerm} (d₁ : HOLLightDeriv withEta sig Γ (HolTerm.impApp p q))
    (d₂ : HOLLightDeriv withEta sig Δ p) :
    d₁.size + d₂.size + 10 ≤ (holLight_mp d₁ d₂).size := by
  unfold holLight_mp holLight_conjunct2 holLight_eqtElim
  rw [HOLLightDeriv.size_castCtx, HOLLightDeriv.size_eqMp, holLight_sym_size,
    HOLLightDeriv.size_castCtx, HOLLightDeriv.size_trans, HOLLightDeriv.size_trans,
    HOLLightDeriv.size_castCtx, HOLLightDeriv.size_mkComb, HOLLightDeriv.size_castCtx,
    HOLLightDeriv.size_eqMp, HOLLightDeriv.size_eqMp, holLight_sym_size,
    holLight_sym_size, HOLLightDeriv.size_castCtx, HOLLightDeriv.size_eqMp]
  omega

end Papers.arxiv_2412_20973
