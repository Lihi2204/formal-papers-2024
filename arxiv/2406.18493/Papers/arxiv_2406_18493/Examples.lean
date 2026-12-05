module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cynthia Kop, "A weakly monotonic, logically
   constrained, HORPO-variant", arXiv:2406.18493, https://arxiv.org/abs/2406.18493. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18493.Constrained

/-!
# Non-Degenerate LCSTRS Witness and Source-Discrepancy Counterexamples

Concrete intended-domain witness and compiling counterexample theorems accompanying
the formalization of Cynthia Kop, *A weakly monotonic, logically constrained,
HORPO-variant* (`arXiv:2406.18493`).

## Main definitions

* `Papers.arxiv_2406_18493.DemoSort`, `DemoSym`, `DemoVar`, `demoLCSTRS`, `demoData`:
  a non-degenerate multi-sorted (`Int` and `Bool`) higher-order LCSTRS with integer
  addition, positivity predicate, non-trivial partial argument filtering `π(f) = {0}`,
  and well-founded integer ordering `a ▸ b ↔ a > b ∧ a > 0`.
* `Papers.arxiv_2406_18493.DecRelLit`: literal Section 2 relation with `1 ≤ i ≤ m`
  in `(Rpo-appl)` (`main.tex:230`).
* `Papers.arxiv_2406_18493.ConstrainedGtMissingFilter`: literal Section 3 relation
  omitting `{n + 1, …, m} ⊆ π(f)` (`main.tex:557-559`).
* `Papers.arxiv_2406_18493.extPrecLeLit`: literal Section 3.3 value-precedence
  extension (`main.tex:584`).

## Main results

* `Papers.arxiv_2406_18493.demo_witness`: joint non-vacuity witness showing
  `demoData` satisfies the Main Theorem (`IsConstrainedReductionPair`), exhibits
  genuine calculation reduction, non-trivial argument filtering, and strict constrained
  HORPO orientation.
* `Papers.arxiv_2406_18493.literal_rpo_appl_not_terminating`: counterexample showing
  that the literal `1 ≤ i ≤ m` `(Rpo-appl)` rule (`main.tex:230`) allows a self-loop
  `g c ⊐ g c` and refutes well-foundedness (Corollary 2).
* `Papers.arxiv_2406_18493.literal_constrained_rpo_missing_filter_not_covered`:
  counterexample showing that omitting `{n + 1, …, m} ⊆ π(f)` (`main.tex:557-559`)
  refutes Coverage (Lemma 9, `main.tex:592-600`).
* `Papers.arxiv_2406_18493.literal_value_prec_not_transitive`: counterexample showing
  that the literal value-precedence extension (`main.tex:584`) is not transitive across
  sorts.
-/

public section

namespace Papers.arxiv_2406_18493

/-! ### Non-degenerate multi-sorted higher-order LCSTRS witness -/

/-- Base sorts (`Int` and `Bool`) for the concrete multi-sorted LCSTRS witness. -/
inductive DemoSort : Type where
  /-- Integer sort. -/
  | int : DemoSort
  /-- Boolean sort. -/
  | bool : DemoSort
  deriving DecidableEq

/-- Function symbols for the concrete higher-order LCSTRS witness. -/
inductive DemoSym : Type where
  /-- Integer value `n : ℤ`. -/
  | valInt : ℤ → DemoSym
  /-- Boolean value `b : Bool`. -/
  | valBool : Bool → DemoSym
  /-- Integer addition `+ :: Int ⇒ Int ⇒ Int` (calculation symbol). -/
  | add : DemoSym
  /-- Positivity predicate `>0 :: Int ⇒ Bool` (calculation symbol). -/
  | gtZero : DemoSym
  /-- Higher-order non-theory symbol `h :: (Int ⇒ Int) ⇒ Int ⇒ Int`. -/
  | h : DemoSym
  /-- Binary non-theory symbol `f :: Int ⇒ Int ⇒ Int` with partial filter `π(f) = {0}`. -/
  | f : DemoSym
  /-- Unary non-theory symbol `g :: Int ⇒ Int` with `π(g) = {0}`. -/
  | g : DemoSym
  /-- Non-theory constant `c :: Int`. -/
  | c : DemoSym
  deriving DecidableEq

/-- Typed variables for `DemoSort` (infinitely many of every simple type). -/
public abbrev DemoVar : Type := SimpleType DemoSort × ℕ

/-- Symbol typing for `DemoSym`. -/
@[expose] public def demoSymType : DemoSym → SimpleType DemoSort
  | .valInt _ => .base .int
  | .valBool _ => .base .bool
  | .add => .arrow (.base .int) (.arrow (.base .int) (.base .int))
  | .gtZero => .arrow (.base .int) (.base .bool)
  | .h => .arrow (.arrow (.base .int) (.base .int)) (.arrow (.base .int) (.base .int))
  | .f => .arrow (.base .int) (.arrow (.base .int) (.base .int))
  | .g => .arrow (.base .int) (.base .int)
  | .c => .base .int

/-- Theory symbol predicate for `DemoSym`. -/
@[expose] public def demoIsTheory : DemoSym → Prop
  | .valInt _ | .valBool _ | .add | .gtZero => True
  | .h | .f | .g | .c => False

/-- Value symbol predicate for `DemoSym`. -/
@[expose] public def demoIsValue : DemoSym → Prop
  | .valInt _ | .valBool _ => True
  | .add | .gtZero | .h | .f | .g | .c => False

/-- Calculation interpretation for `add` and `gtZero`. -/
@[expose] public def demoEvalTheory : DemoSym → List DemoSym → DemoSym
  | .add, [.valInt a, .valInt b] => .valInt (a + b)
  | .gtZero, [.valInt a] => .valBool (decide (a > 0))
  | _, _ => .valBool false

/-- Concrete multi-sorted higher-order LCSTRS with `Int`, `Bool`, `+`, `>0`, and
higher-order symbols `h, f, g, c`. -/
@[expose] public def demoLCSTRS : LCSTRS DemoSort DemoSym DemoVar where
  symType := demoSymType
  varType := Prod.fst
  var_inhabited := fun τ ↦ ⟨(τ, 0), rfl⟩
  boolSort := .bool
  trueVal := .valBool true
  isTheory := demoIsTheory
  isValue := demoIsValue
  trueVal_isValue := trivial
  trueVal_type := rfl
  isValue_imp_isTheory := fun {v} hv ↦ by cases v <;> simp_all [demoIsValue, demoIsTheory]
  isValue_base := fun {v} hv ↦ by
    cases v with
    | valInt _ => exact ⟨.int, rfl⟩
    | valBool _ => exact ⟨.bool, rfl⟩
    | _ => exact hv.elim
  isTheory_firstOrder := fun {s} hs σ hσ ↦ by
    cases s with
    | valInt _ | valBool _ => simp [demoSymType] at hσ
    | add =>
      simp only [demoSymType, argTypes_arrow, argTypes_base, List.mem_cons,
        List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl <;> exact ⟨.int, rfl⟩
    | gtZero =>
      simp only [demoSymType, argTypes_arrow, argTypes_base, List.mem_cons,
        List.not_mem_nil, or_false] at hσ
      subst hσ
      exact ⟨.int, rfl⟩
    | h | f | g | c => exact hs.elim
  evalTheory := demoEvalTheory
  evalTheory_spec := fun {s vs} hth hnv hfa ↦ by
    cases s with
    | valInt _ | valBool _ => exact absurd trivial hnv
    | h | f | g | c => exact hth.elim
    | add =>
      cases hfa with
      | cons h1 hrest =>
        cases hrest with
        | cons h2 hnil =>
          cases hnil
          rename_i v₁ v₂
          cases v₁ with
          | valInt a =>
            cases v₂ with
            | valInt b => exact ⟨trivial, rfl⟩
            | valBool _ => simp [demoSymType] at h2
            | _ => exact h2.1.elim
          | valBool _ => simp [demoSymType] at h1
          | _ => exact h1.1.elim
    | gtZero =>
      cases hfa with
      | cons h1 hnil =>
        cases hnil
        rename_i v₁
        cases v₁ with
        | valInt a => exact ⟨trivial, rfl⟩
        | valBool _ => simp [demoSymType] at h1
        | _ => exact h1.1.elim

/-- Precedence rank on non-value symbols of `DemoSym`: `h > f > g > c = add = gtZero`. -/
@[expose] public def demoRank : DemoSym → ℕ
  | .h => 3
  | .f => 2
  | .g => 1
  | _ => 0

/-- Filter for `DemoSym`: theory symbols regard all arguments; `f` regards only argument `0`. -/
@[expose] public def demoFilter : DemoSym → Finset ℕ
  | .add => Finset.range 2
  | .gtZero => Finset.range 1
  | .h => Finset.range 2
  | .f => {0}
  | .g => {0}
  | _ => ∅

/-- Strict value ordering `▸_ι`: on `Int`, `a ▸ b ↔ a > b ∧ a > 0`; on `Bool`, empty. -/
@[expose] public def demoValGt : DemoSort → DemoSym → DemoSym → Prop
  | .int, .valInt a, .valInt b => b < a ∧ 0 < a
  | _, _, _ => False

/-- Weak value ordering `≥_ι`: on `Int`, `(b ≤ a ∧ 0 < a) ∨ (a ≤ 0 ∧ b ≤ 0)`;
on `Bool`, all pairs of Booleans. -/
@[expose] public def demoValGe : DemoSort → DemoSym → DemoSym → Prop
  | .int, .valInt a, .valInt b => (b ≤ a ∧ 0 < a) ∨ (a ≤ 0 ∧ b ≤ 0)
  | .bool, .valBool _, .valBool _ => True
  | _, _, _ => False

/-- Measure proving well-foundedness of `demoValGt .int`. -/
private def demoIntMeasure : DemoSym → ℕ
  | .valInt a => a.toNat
  | _ => 0

private theorem demoValGt_wf (ι : DemoSort) : Relation.Terminating (demoValGt ι) := by
  cases ι with
  | bool =>
    rw [Relation.Terminating.iff_forall_sn]
    intro v
    exact Relation.SN.intro fun _ h ↦ h.elim
  | int =>
    have hwf : WellFounded (fun b a ↦ demoIntMeasure b < demoIntMeasure a) :=
      InvImage.wf demoIntMeasure Nat.lt_wfRel.wf
    refine Subrelation.wf (fun {b a} h ↦ ?_) hwf
    cases a <;> cases b <;> simp only [demoValGt] at h
    simp only [demoIntMeasure]
    omega

/-- Concrete `ConstrainedHORPOData` witness on `demoLCSTRS`. -/
public def demoData : ConstrainedHORPOData demoLCSTRS where
  precLe := fun s₁ s₂ ↦ demoRank s₂ ≤ demoRank s₁
  precLe_refl := fun _ _ ↦ le_refl _
  precLe_trans := fun _ _ _ h1 h2 ↦ le_trans h2 h1
  precGt_wf := by
    have hwf : WellFounded (fun s₂ s₁ ↦ demoRank s₂ < demoRank s₁) :=
      InvImage.wf demoRank Nat.lt_wfRel.wf
    refine Subrelation.wf (fun {s₂ s₁} h₀ ↦ ?_) hwf
    omega
  arity_bounded := fun _ _ ↦ ⟨2, fun s _ _ _ ↦ by
    cases s <;> simp [demoLCSTRS, demoSymType]⟩
  filter := demoFilter
  filter_subset := fun s ↦ by
    cases s <;> simp [demoFilter, demoLCSTRS, demoSymType]
  filter_theory := fun s hs ↦ by
    cases s <;> simp_all [demoLCSTRS, demoIsTheory, demoFilter, demoSymType]
  valGt := demoValGt
  valGe := demoValGe
  valGt_isValue := fun {ι v₁ v₂} h₀ ↦ by
    cases ι <;> cases v₁ <;> cases v₂ <;>
      simp_all [demoValGt, demoLCSTRS, demoIsValue, demoSymType]
  valGt_irrefl := fun {ι v} h₀ ↦ by
    cases ι <;> cases v <;> simp only [demoValGt] at h₀
    omega
  valGt_trans := fun {ι v₁ v₂ v₃} h₁ h₂ ↦ by
    cases ι <;> cases v₁ <;> cases v₂ <;> cases v₃ <;> simp only [demoValGt] at h₁ h₂ ⊢
    omega
  valGt_wf := demoValGt_wf
  valGe_refl := fun {ι v} hv hty ↦ by
    cases ι <;> cases v <;> simp [demoLCSTRS, demoIsValue, demoSymType] at hv hty
    · simp only [demoValGe]; omega
    · trivial
  valGe_trans := fun {ι v₁ v₂ v₃} h₁ h₂ ↦ by
    cases ι <;> cases v₁ <;> cases v₂ <;> cases v₃ <;> simp only [demoValGe] at h₁ h₂ ⊢
    omega
  valGe_compat := fun {ι v₁ v₂} hv₁ hty₁ hv₂ hty₂ h₀ ↦ by
    cases ι with
    | bool =>
      cases v₁ <;> cases v₂ <;> simp [demoLCSTRS, demoIsValue, demoSymType] at hv₁ hty₁ hv₂ hty₂
      exact Or.inr (Or.inr ⟨fun _ h' ↦ h', fun _ h' ↦ h'⟩)
    | int =>
      cases v₁ <;> cases v₂ <;> simp [demoLCSTRS, demoIsValue, demoSymType] at hv₁ hty₁ hv₂ hty₂
      simp only [demoValGe] at h₀
      rename_i a b
      rcases h₀ with ⟨hba, ha⟩ | ⟨ha, hb⟩
      · rcases lt_or_eq_of_le hba with hlt | rfl
        · exact Or.inl ⟨hlt, ha⟩
        · exact Or.inr (Or.inl rfl)
      · refine Or.inr (Or.inr ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩)
        · cases w <;> simp only [demoValGt] at hw; omega
        · cases w <;> simp only [demoValGt] at hw; omega

/-- Joint non-vacuity witness on the multi-sorted higher-order LCSTRS `demoLCSTRS`:
1. `(ConstrainedGeSameType demoData, ConstrainedGtSameType demoData)` is a genuine
   constrained reduction pair (Definition 1 & Main Theorem).
2. Calculation reduction `add 3 4 →_κ 7` holds and is contained in `⊒`.
3. Argument filtering makes `f 5 c ≈ f 5 (add 3 4)` despite different second arguments.
4. Under constraint `x > 0`, `g x ≻_{x > 0}^{x} g (x + (-1))` holds in `ConstrainedGtSameType`. -/
public theorem demo_witness :
    let x : DemoVar := (.base .int, 0)
    let φ : RawTerm DemoSym DemoVar := .app (.sym .gtZero) (.var x)
    let s₁ : RawTerm DemoSym DemoVar :=
      .app (.app (.sym .add) (.sym (.valInt 3))) (.sym (.valInt 4))
    let t₁ : RawTerm DemoSym DemoVar := .sym (.valInt 7)
    let s₂ : RawTerm DemoSym DemoVar := .app (.app (.sym .f) (.sym (.valInt 5))) (.sym .c)
    let t₂ : RawTerm DemoSym DemoVar := .app (.app (.sym .f) (.sym (.valInt 5))) s₁
    let s₃ : RawTerm DemoSym DemoVar := .app (.sym .g) (.var x)
    let t₃ : RawTerm DemoSym DemoVar :=
      .app (.sym .g) (.app (.app (.sym .add) (.var x)) (.sym (.valInt (-1))))
    IsConstrainedReductionPair demoLCSTRS
      (ConstrainedGeSameType demoData) (ConstrainedGtSameType demoData) ∧
    CalcStep demoLCSTRS s₁ t₁ ∧
    EqRel demoData.toHORPOSystem s₂ t₂ ∧
    ConstrainedGtSameType demoData s₃ t₃ φ {x} := by
  intro x φ s₁ t₁ s₂ t₂ s₃ t₃
  refine ⟨constrainedHORPO_sameType_isConstrainedReductionPair demoData, ?_, ?_, ?_⟩
  · -- (2) `add 3 4 →_κ 7`
    have hfa : List.Forall₂ (fun v σ ↦ demoLCSTRS.isValue v ∧ demoLCSTRS.symType v = σ)
        [.valInt 3, .valInt 4] (argTypes (demoLCSTRS.symType .add)) :=
      .cons ⟨trivial, rfl⟩ (.cons ⟨trivial, rfl⟩ .nil)
    exact .root trivial (by simp [demoLCSTRS, demoIsValue]) hfa
  · -- (3) `f 5 c ≈ f 5 (add 3 4)` because `π(f) = {0}` ignores argument index `1`
    have hs₂_raw : HasType demoLCSTRS.symType demoLCSTRS.varType
        (applyList (.sym DemoSym.f) [.sym (DemoSym.valInt 5), .sym DemoSym.c]) (.base .int) :=
      .app (.app (.sym DemoSym.f) (.sym (DemoSym.valInt 5))) (.sym DemoSym.c)
    have ht₂_raw : HasType demoLCSTRS.symType demoLCSTRS.varType
        (applyList (.sym DemoSym.f) [.sym (DemoSym.valInt 5), s₁]) (.base .int) :=
      .app (.app (.sym DemoSym.f) (.sym (DemoSym.valInt 5)))
        (.app (.app (.sym DemoSym.add) (.sym (DemoSym.valInt 3))) (.sym (DemoSym.valInt 4)))
    have hs₂ : HasType demoData.toHORPOSystem.symType demoData.toHORPOSystem.varType
        (applyList (.sym DemoSym.f) [.sym (DemoSym.valInt 5), .sym DemoSym.c])
        (.base PUnit.unit) := by
      rw [ConstrainedHORPOData.toHORPOSystem_symType, ConstrainedHORPOData.toHORPOSystem_varType]
      exact hs₂_raw.erase
    have ht₂ : HasType demoData.toHORPOSystem.symType demoData.toHORPOSystem.varType
        (applyList (.sym DemoSym.f) [.sym (DemoSym.valInt 5), s₁]) (.base PUnit.unit) := by
      rw [ConstrainedHORPOData.toHORPOSystem_symType, ConstrainedHORPOData.toHORPOSystem_varType]
      exact ht₂_raw.erase
    refine .args hs₂ ht₂ rfl (demoData.toHORPOSystem.precEq_refl .f) rfl rfl fun i hi hmem ↦ ?_
    have hi0 : i = 0 := by
      simpa [demoData, demoFilter] using hmem
    subst hi0
    have h5 : HasType demoData.toHORPOSystem.symType demoData.toHORPOSystem.varType
        (.sym (DemoSym.valInt 5)) (.base PUnit.unit) := by
      rw [ConstrainedHORPOData.toHORPOSystem_symType, ConstrainedHORPOData.toHORPOSystem_varType]
      exact (HasType.sym (DemoSym.valInt 5) (symType := demoLCSTRS.symType)
        (varType := demoLCSTRS.varType)).erase
    exact EqRel.refl demoData.toHORPOSystem h5
  · -- (4) `g x ≻_{x > 0}^{x} g (x + (-1))`
    have hx_ty : HasType demoLCSTRS.symType demoLCSTRS.varType (.var x) (.base .int) := .var x
    have hxm1_ty : HasType demoLCSTRS.symType demoLCSTRS.varType
        (.app (.app (.sym DemoSym.add) (.var x)) (.sym (DemoSym.valInt (-1)))) (.base .int) :=
      .app (.app (.sym DemoSym.add) hx_ty) (.sym (DemoSym.valInt (-1)))
    have hs₃_ty : HasType demoLCSTRS.symType demoLCSTRS.varType s₃ (.base .int) :=
      .app (.sym DemoSym.g) hx_ty
    have ht₃_ty : HasType demoLCSTRS.symType demoLCSTRS.varType t₃ (.base .int) :=
      .app (.sym DemoSym.g) hxm1_ty
    have hent : EntailsValGt demoData φ .int (.var x)
        (.app (.app (.sym .add) (.var x)) (.sym (.valInt (-1)))) := by
      intro γ hresp hgr v₁ v₂ hnf₁ hnf₂
      have hgx_gr := hgr x (Or.inl rfl)
      have hgx_ty : HasType demoLCSTRS.symType demoLCSTRS.varType (γ x) (.base .int) := hresp.1 x
      obtain ⟨v, hv, hvty, hvnf⟩ := calcNF_ground_theory_isValue hgx_gr.1 hgx_gr.2 hgx_ty
      have hv₁_eq : v₁ = v := by
        have := hnf₁.symm.trans hvnf
        injection this
      subst hv₁_eq
      cases v₁ with
      | valInt a =>
        -- Extract `a > 0` from `Respects φ γ`.
        have hgt_rtc : Relation.ReflTransGen (CalcStep demoLCSTRS)
            (subst γ φ) (.sym (.valBool (decide (a > 0)))) := by
          have h1 : Relation.ReflTransGen (CalcStep demoLCSTRS)
              (.app (.sym .gtZero) (γ x)) (.app (.sym .gtZero) (.sym (.valInt a))) :=
            calcStep_rtc_appRight (hvnf ▸ (demoLCSTRS.calcNF_spec (γ x)).1)
          have hfa : List.Forall₂ (fun v σ ↦ demoLCSTRS.isValue v ∧ demoLCSTRS.symType v = σ)
              [.valInt a] (argTypes (demoLCSTRS.symType .gtZero)) :=
            .cons ⟨trivial, rfl⟩ .nil
          exact h1.tail (.root trivial (by simp [demoLCSTRS, demoIsValue]) hfa)
        have hgt_nf : demoLCSTRS.calcNF (subst γ φ) = .sym (.valBool (decide (a > 0))) :=
          (demoLCSTRS.calcNF_unique hgt_rtc (normal_of_isValue trivial)).symm
        have htrue : decide (a > 0) = true := by
          have heq := hgt_nf.symm.trans hresp.2.2
          injection heq with hsym
          injection hsym
        have ha_pos : 0 < a := of_decide_eq_true htrue
        -- Evaluate `x + (-1)` under `γ` to `a + (-1)`.
        have hadd_rtc : Relation.ReflTransGen (CalcStep demoLCSTRS)
            (subst γ (.app (.app (.sym .add) (.var x)) (.sym (.valInt (-1)))))
            (.sym (.valInt (a + -1))) := by
          have h1 : Relation.ReflTransGen (CalcStep demoLCSTRS)
              (.app (.app (.sym .add) (γ x)) (.sym (.valInt (-1))))
              (.app (.app (.sym .add) (.sym (.valInt a))) (.sym (.valInt (-1)))) :=
            calcStep_rtc_appLeft (calcStep_rtc_appRight (hvnf ▸ (demoLCSTRS.calcNF_spec (γ x)).1))
          have hfa : List.Forall₂ (fun v σ ↦ demoLCSTRS.isValue v ∧ demoLCSTRS.symType v = σ)
              [.valInt a, .valInt (-1)] (argTypes (demoLCSTRS.symType .add)) :=
            .cons ⟨trivial, rfl⟩ (.cons ⟨trivial, rfl⟩ .nil)
          exact h1.tail (.root trivial (by simp [demoLCSTRS, demoIsValue]) hfa)
        have hadd_nf : demoLCSTRS.calcNF
            (subst γ (.app (.app (.sym .add) (.var x)) (.sym (.valInt (-1))))) =
            .sym (.valInt (a + -1)) :=
          (demoLCSTRS.calcNF_unique hadd_rtc (normal_of_isValue trivial)).symm
        have hv₂_eq : v₂ = .valInt (a + -1) := by
          have := hnf₂.symm.trans hadd_nf
          injection this
        subst hv₂_eq
        exact ⟨by omega, ha_pos⟩
      | valBool _ => simp [demoLCSTRS, demoSymType] at hvty
      | _ => exact hv.elim
    have hgt_arg : ConstrainedDecRel demoData φ {x} .gt (.var x)
        (.app (.app (.sym .add) (.var x)) (.sym (.valInt (-1)))) :=
      .gt_theory trivial ⟨⟨trivial, trivial⟩, trivial⟩ hx_ty hxm1_ty
        (by intro y hy; simpa using hy) hent
    have hnt_s₃ : ¬ demoLCSTRS.IsTheoryTerm (applyList (.sym DemoSym.g) [.var x]) :=
      fun h₀ ↦ h₀.1
    have hg_peq : demoData.nvPrecEq .g .g :=
      ⟨by simp [demoLCSTRS, demoIsValue], by simp [demoLCSTRS, demoIsValue],
        le_refl _, le_refl _⟩
    refine ⟨⟨.base .int, hs₃_ty, ht₃_ty⟩, ?_⟩
    have hs₃_ap : HasType demoLCSTRS.symType demoLCSTRS.varType
        (applyList (.sym DemoSym.g) [.var x]) (.base .int) := hs₃_ty
    have ht₃_ap : HasType demoLCSTRS.symType demoLCSTRS.varType
        (applyList (.sym DemoSym.g)
          [.app (.app (.sym DemoSym.add) (.var x)) (.sym (DemoSym.valInt (-1)))])
        (.base .int) := ht₃_ty
    refine .gt_args hnt_s₃ hs₃_ap ht₃_ap rfl rfl hg_peq rfl rfl
      (fun j hj hmem ↦ ?_) 0 (by simp) (by simp [demoData, demoFilter]) hgt_arg
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    exact .ge_greater hgt_arg

/-! ### Counterexample 1: Literal `(Rpo-appl)` with `1 ≤ i ≤ m` (`main.tex:230`) -/

/-- Literal Section 2 decrease relation using `1 ≤ i ≤ m` (`m ≥ 1`, omitting `i = 0`) in
`(Rpo-appl)` as literally printed in `main.tex:230`. -/
inductive DecRelLit {Sym Var : Type*} (S : HORPOSystem Sym Var) :
    DecKind → RawTerm Sym Var → RawTerm Sym Var → Prop where
  | ge_eq {s t : RawTerm Sym Var} : EqRel S s t → DecRelLit S .ge s t
  | ge_gt {s t : RawTerm Sym Var} : DecRelLit S .gt s t → DecRelLit S .ge s t
  | gt_rpo {s t : RawTerm Sym Var} {τ : TypeStruct} :
      HasType S.symType S.varType s τ →
      HasType S.symType S.varType t τ →
      DecRelLit S .rpo s t →
      DecRelLit S .gt s t
  | rpo_select {f : Sym} {ss : List (RawTerm Sym Var)} {t : RawTerm Sym Var}
      {τs τt : TypeStruct} :
      HasType S.symType S.varType (applyList (.sym f) ss) τs →
      HasType S.symType S.varType t τt →
      (∀ j, ss.length ≤ j → j < arity (S.symType f) → j ∈ S.filter f) →
      ∀ (i : ℕ) (hi : i < ss.length), i ∈ S.filter f →
        DecRelLit S .ge ss[i] t →
        DecRelLit S .rpo (applyList (.sym f) ss) t
  /-- Literal `(Rpo-appl)` (`main.tex:230`): requires `s ⊐⊐ tᵢ` only for `1 ≤ i ≤ m`
  (omitting `t₀`), even when restricted to `m ≥ 1` (`ts ≠ []`). -/
  | rpo_appl_lit {f : Sym} {ss : List (RawTerm Sym Var)} {t₀ : RawTerm Sym Var}
      {ts : List (RawTerm Sym Var)} {τs τt : TypeStruct} :
      ts ≠ [] →
      HasType S.symType S.varType (applyList (.sym f) ss) τs →
      HasType S.symType S.varType (applyList t₀ ts) τt →
      (∀ j, ss.length ≤ j → j < arity (S.symType f) → j ∈ S.filter f) →
      (∀ (i : ℕ) (hi : i < ts.length), DecRelLit S .rpo (applyList (.sym f) ss) ts[i]) →
      DecRelLit S .rpo (applyList (.sym f) ss) (applyList t₀ ts)

/-- Counterexample 1 (`main.tex:230,495-497`): under the literal `(Rpo-appl)` rule requiring
`s ⊐⊐ tᵢ` only for `1 ≤ i ≤ m` (even restricting to `m ≥ 1`), `g c ⊐_lit g c` holds on the
non-degenerate `HORPOSystem` `demoData.toHORPOSystem`, so `⊐_lit` is not well-founded. -/
public theorem literal_rpo_appl_not_terminating :
    let S := demoData.toHORPOSystem
    let s : RawTerm DemoSym DemoVar := .app (.sym .g) (.sym .c)
    DecRelLit S .gt s s ∧ ¬ Relation.Terminating (fun a b ↦ DecRelLit S .gt a b) := by
  intro S s
  have hc_ty : HasType S.symType S.varType (.sym DemoSym.c) (.base PUnit.unit) := by
    rw [ConstrainedHORPOData.toHORPOSystem_symType, ConstrainedHORPOData.toHORPOSystem_varType]
    exact (HasType.sym DemoSym.c (symType := demoLCSTRS.symType)
      (varType := demoLCSTRS.varType)).erase
  have hs_ty : HasType S.symType S.varType (applyList (.sym DemoSym.g) [.sym DemoSym.c])
      (.base PUnit.unit) := by
    rw [ConstrainedHORPOData.toHORPOSystem_symType, ConstrainedHORPOData.toHORPOSystem_varType]
    exact (HasType.app (HasType.sym DemoSym.g (symType := demoLCSTRS.symType)
      (varType := demoLCSTRS.varType)) (HasType.sym DemoSym.c)).erase
  have htail : ∀ j, ([RawTerm.sym DemoSym.c] : List (RawTerm DemoSym DemoVar)).length ≤ j →
      j < arity (S.symType .g) → j ∈ S.filter .g := by
    intro j hj1 hj2
    simp [S, demoData, demoLCSTRS, demoSymType] at hj1 hj2
    omega
  have hrpo_c : DecRelLit S .rpo (applyList (.sym .g) [.sym .c]) (.sym .c) :=
    .rpo_select hs_ty hc_ty htail 0 (by simp) (by simp [S, demoData, demoFilter])
      (.ge_eq (EqRel.refl S hc_ty))
  have hrpo_self : DecRelLit S .rpo (applyList (.sym .g) [.sym .c])
      (applyList (.sym .g) [.sym .c]) :=
    .rpo_appl_lit (List.cons_ne_nil _ _) hs_ty hs_ty htail fun i hi ↦ by
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      exact hrpo_c
  have hloop : DecRelLit S .gt s s := .gt_rpo hs_ty hs_ty hrpo_self
  refine ⟨hloop, fun hterm ↦ ?_⟩
  have hacyc := hterm.to_acyclic
  exact hacyc.irrefl s (.single hloop)

/-! ### Counterexample 2: Missing `{n + 1, …, m} ⊆ π(f)` in Section 3.2 (`main.tex:557-559`) -/

/-- Literal Section 3.2 `rpo_copy` and `gt_rpo` omitting the `{n + 1, …, m} ⊆ π(f)`
precondition (`main.tex:557-559,563-564`). -/
inductive ConstrainedGtMissingFilter {Base Sym Var : Type*} {L : LCSTRS Base Sym Var}
    (D : ConstrainedHORPOData L) (φ : RawTerm Sym Var) (Lset : Set Var) :
    RawTerm Sym Var → RawTerm Sym Var → Prop where
  | gt_rpo_copy {f g : Sym} {ss ts : List (RawTerm Sym Var)} {τs τt : SimpleType Base} :
      ¬ L.IsTheoryTerm (applyList (.sym f) ss) →
      HasType L.symType L.varType (applyList (.sym f) ss) τs →
      HasType L.symType L.varType (applyList (.sym g) ts) τt →
      eraseType τs = eraseType τt →
      D.nvPrecGt f g →
      ts = [] →
      ConstrainedGtMissingFilter D φ Lset (applyList (.sym f) ss) (applyList (.sym g) ts)

/-- Counterexample 2 (`main.tex:557-559,592-600`): omitting `{n + 1, …, m} ⊆ π(f)` from
`s succsucc_φ^L t` allows `f c ≻_true^∅ g` (where `f :: Int ⇒ Int ⇒ Int`, `π(f) = {0}`,
`g :: Int ⇒ Int`, `f ⊳ g`), yet `f c ⊐ g` fails in `demoData.toHORPOSystem`, refuting
the Coverage Lemma. -/
public theorem literal_constrained_rpo_missing_filter_not_covered :
    let s : RawTerm DemoSym DemoVar := .app (.sym .f) (.sym .c)
    let t : RawTerm DemoSym DemoVar := .sym .g
    let φ : RawTerm DemoSym DemoVar := .sym (.valBool true)
    ConstrainedGtMissingFilter demoData φ ∅ s t ∧
    ¬ Covers demoLCSTRS (Gt demoData.toHORPOSystem)
      (fun a b c d ↦ ConstrainedGtMissingFilter demoData c d a b) := by
  intro s t φ
  have hnt : ¬ demoLCSTRS.IsTheoryTerm (applyList (.sym DemoSym.f) [.sym DemoSym.c]) :=
    fun h₀ ↦ h₀.1
  have hs_ty : HasType demoLCSTRS.symType demoLCSTRS.varType
      (applyList (.sym DemoSym.f) [.sym DemoSym.c]) (.arrow (.base .int) (.base .int)) :=
    .app (.sym DemoSym.f) (.sym DemoSym.c)
  have ht_ty : HasType demoLCSTRS.symType demoLCSTRS.varType
      (applyList (.sym DemoSym.g) []) (.arrow (.base .int) (.base .int)) :=
    .sym DemoSym.g
  have hpgt : demoData.nvPrecGt .f .g := by
    refine ⟨by simp [demoLCSTRS, demoIsValue], by simp [demoLCSTRS, demoIsValue], ?_, ?_⟩
    · simp [demoData, demoRank]
    · simp [demoData, demoRank]
  have hrel : ConstrainedGtMissingFilter demoData φ ∅ s t :=
    .gt_rpo_copy hnt hs_ty ht_ty rfl hpgt rfl
  refine ⟨hrel, fun hcov ↦ ?_⟩
  let γ : DemoVar → RawTerm DemoSym DemoVar := RawTerm.var
  have hresp : demoLCSTRS.Respects φ γ := by
    refine ⟨fun x ↦ .var x, fun x hx ↦ hx.elim, ?_⟩
    exact demoLCSTRS.calcNF_of_isValue trivial
  have hgt : Gt demoData.toHORPOSystem
      (demoLCSTRS.calcNF (subst γ s)) (demoLCSTRS.calcNF (subst γ t)) :=
    hcov s t φ ∅ hrel γ hresp (fun _ h ↦ h.elim)
  have hsubst_id : ∀ u : RawTerm DemoSym DemoVar, subst γ u = u := by
    intro u
    induction u with
    | var _ => rfl
    | sym _ => rfl
    | app u₁ u₂ ih₁ ih₂ => simp [subst, ih₁, ih₂]
  have hnorm_sym : ∀ (s₀ : DemoSym), ¬ demoLCSTRS.isTheory s₀ →
      Relation.Normal (CalcStep demoLCSTRS) (.sym s₀) := by
    intro s₀ hnt₀ ⟨u, hu⟩
    generalize hq : RawTerm.sym (Var := DemoVar) s₀ = q at hu
    cases hu with
    | @root f' vs' hth _ _ =>
      have h1 : applyList (.sym f') (vs'.map .sym) = applyList (.sym s₀) [] := hq.symm
      obtain ⟨rfl, _⟩ := applyList_sym_inj h1
      exact hnt₀ hth
    | appLeft _ => cases hq
    | appRight _ => cases hq
  have hs_norm : Relation.Normal (CalcStep demoLCSTRS) s := by
    rintro ⟨u, hu⟩
    generalize hs0 : s = s₀ at hu
    cases hu with
    | @root f' vs' hth _ _ =>
      have h1 : applyList (.sym f') (vs'.map .sym) =
          applyList (.sym DemoSym.f) [.sym DemoSym.c] := hs0.symm
      obtain ⟨rfl, _⟩ := applyList_sym_inj h1
      exact hth.elim
    | appLeft hu' =>
      change RawTerm.app (.sym DemoSym.f) (.sym DemoSym.c) = _ at hs0
      injection hs0 with hf_eq _
      exact hnorm_sym .f (fun h₀ ↦ h₀) ⟨_, hf_eq ▸ hu'⟩
    | appRight hu' =>
      change RawTerm.app (.sym DemoSym.f) (.sym DemoSym.c) = _ at hs0
      injection hs0 with _ hc_eq
      exact hnorm_sym .c (fun h₀ ↦ h₀) ⟨_, hc_eq ▸ hu'⟩
  have ht_norm : Relation.Normal (CalcStep demoLCSTRS) t :=
    hnorm_sym .g (fun h₀ ↦ h₀)
  rw [hsubst_id, hsubst_id, demoLCSTRS.calcNF_of_normal hs_norm,
    demoLCSTRS.calcNF_of_normal ht_norm] at hgt
  -- Invert `Gt demoData.toHORPOSystem (f c) g`: every clause fails (`1 ∉ π(f) = {0}`).
  generalize hs_eq : s = s' at hgt
  generalize ht_eq : t = t' at hgt
  cases hgt with
  | @gt_mono x ss' _ _ _ _ _ _ _ _ _ =>
    have h1 : applyList (.var x) ss' = applyList (.sym .f) [.sym .c] := hs_eq.symm
    exact absurd h1 (applyList_var_ne_sym x .f ss' [.sym .c])
  | @gt_args f' g' ss' ts' _ _ _ _ hpeq _ _ _ _ _ _ _ =>
    have h1 : applyList (.sym f') ss' = applyList (.sym .f) [.sym .c] := hs_eq.symm
    have h2 : applyList (.sym g') ts' = applyList (.sym .g) [] := ht_eq.symm
    obtain ⟨rfl, _⟩ := applyList_sym_inj h1
    obtain ⟨rfl, _⟩ := applyList_sym_inj h2
    have hgf : demoData.extPrecLe .g .f := by
      simpa only [ConstrainedHORPOData.toHORPOSystem_precLe] using hpeq.2
    rcases hgf with ⟨_, _, hle⟩ | ⟨_, hvf⟩ | ⟨hvg, _, _⟩
    · simp [demoData, demoRank] at hle
    · exact hvf.elim
    · exact hvg.elim
  | gt_rpo _ _ hrpo =>
    have htail_fail : ∀ (f' : DemoSym) (ss' : List (RawTerm DemoSym DemoVar)),
        applyList (.sym f') ss' = s →
        (∀ j, ss'.length ≤ j → j < arity (demoData.toHORPOSystem.symType f') →
          j ∈ demoData.toHORPOSystem.filter f') → False := by
      intro f' ss' heq htail
      have h1 : applyList (.sym f') ss' = applyList (.sym .f) [.sym .c] := heq
      obtain ⟨rfl, rfl⟩ := applyList_sym_inj h1
      have hmem1 := htail 1 (by simp) (by simp [demoData, demoLCSTRS, demoSymType])
      simp [demoData, demoFilter] at hmem1
    cases hrpo with
    | rpo_select _ _ htail _ _ _ _ => exact htail_fail _ _ hs_eq.symm htail
    | rpo_appl _ _ htail _ _ => exact htail_fail _ _ hs_eq.symm htail
    | rpo_copy _ _ htail _ _ => exact htail_fail _ _ hs_eq.symm htail
    | rpo_lex _ _ htail _ _ _ _ _ _ _ _ _ _ => exact htail_fail _ _ hs_eq.symm htail

/-! ### Counterexample 3: Non-transitivity of literal value precedence (`main.tex:584`) -/

/-- Literal value-precedence extension from `main.tex:584`:
`v₁ ⊵_lit v₂` iff `v₁ ▸ v₂`, `v₁ = v₂`, or both `v₁` and `v₂` are minimal wrt `▸`. -/
public def extPrecLeLit {Base Sym Var : Type*} {L : LCSTRS Base Sym Var}
    (D : ConstrainedHORPOData L) (v₁ v₂ : Sym) : Prop :=
  D.valGtAny v₁ v₂ ∨ v₁ = v₂ ∨ (D.IsMinimalVal v₁ ∧ D.IsMinimalVal v₂)

/-- Counterexample 3 (`main.tex:584`): on `demoData` (which satisfies all Section 3.1
assumptions), `1 ⊵_lit 0` and `0 ⊵_lit true`, yet `¬ (1 ⊵_lit true)`, so the literal
value-precedence extension is not transitive (and hence not a quasi-ordering). -/
public theorem literal_value_prec_not_transitive :
    extPrecLeLit demoData (.valInt 1) (.valInt 0) ∧
    extPrecLeLit demoData (.valInt 0) (.valBool true) ∧
    ¬ extPrecLeLit demoData (.valInt 1) (.valBool true) := by
  have h10 : demoData.valGtAny (.valInt 1) (.valInt 0) := ⟨.int, ⟨by omega, by omega⟩⟩
  have hmin0 : demoData.IsMinimalVal (.valInt 0) := by
    refine ⟨trivial, fun w ⟨ι, hgt⟩ ↦ ?_⟩
    cases ι <;> cases w <;> simp [demoData, demoValGt] at hgt
  have hmint : demoData.IsMinimalVal (.valBool true) := by
    refine ⟨trivial, fun w ⟨ι, hgt⟩ ↦ ?_⟩
    cases ι <;> cases w <;> simp [demoData, demoValGt] at hgt
  refine ⟨Or.inl h10, Or.inr (Or.inr ⟨hmin0, hmint⟩), ?_⟩
  rintro (⟨ι, hgt⟩ | heq | ⟨hmin1, _⟩)
  · cases ι <;> simp [demoData, demoValGt] at hgt
  · cases heq
  · exact hmin1.2 (.valInt 0) h10

end Papers.arxiv_2406_18493
