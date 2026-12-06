module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liao Zhang, David M. Cerna, Cezary
   Kaliszyk, "Learning Rules Explaining Interactive Theorem Proving Tactic Prediction",
   arXiv:2411.01188, https://arxiv.org/abs/2411.01188. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01188.CIC
public import PaperLib.Logic.ProofTheory.Rewriting

/-!
# $\beta\delta\iota$-Confluence and Head Preservation for the Coq CIC Kernel

This module proves Takahashi-style confluence for both full $\beta\delta\iota$-reduction
(`CICRed true env`) and $\beta\iota$-reduction (`CICRed false emptyCoqEnv`), yielding normal-form
uniqueness (`CICConv.eq_of_isNormalForm`, `BetaIotaConv.eq_of_isNormalForm`) and head-constructor
preservation lemmas used to separate the Coq automation tactic sets $AS, R, T, AT, I$ in
`Orthogonalization.lean`.

## Main definitions

- `CICParRed`: parallel $\beta(\delta)\iota$-reduction on `CoqTerm`.
- `deltaExpand`, `cicCompleteDev`: Takahashi's complete parallel development for
  $\beta(\delta)\iota$-reduction.

## Main results

- `cicParRed_takahashi`: every parallel reduct of `M` reduces in one parallel step to
  `cicCompleteDev allowDelta env M`.
- `cicRed_isConfluent`: `Relation.IsConfluent (CICRed allowDelta env)`.
- `CICConv.eq_of_isNormalForm`, `BetaIotaConv.eq_of_isNormalForm`: unique normal forms under
  $\beta\delta\iota$- and $\beta\iota$-conversion.
- `reflTransGen_cicRed_const_eq`, `reflTransGen_cicRed_pi_head`, `reflTransGen_cicRed_mkEq`,
  `reflTransGen_cicRed_mkAnd`, `reflTransGen_cicRed_mkOr`: head-preservation and normal-form
  lemmas for tactic discrimination.
-/

public section

namespace Papers.arxiv_2411_01188

open PaperLib.Computability.TypeTheory.PureTypeSystem

/-! ### Parallel $\beta(\delta)\iota$-Reduction & Complete Development -/

/-- Parallel $\beta(\delta)\iota$-reduction for proving confluence of `CICRed`. -/
inductive CICParRed (allowDelta : Bool) (env : CoqEnv) : CoqTerm → CoqTerm → Prop where
  | sort (s : CoqSort) : CICParRed allowDelta env (.sort s) (.sort s)
  | var (k : ℕ) : CICParRed allowDelta env (.var k) (.var k)
  | const (c : CoqConst) : CICParRed allowDelta env (.const c) (.const c)
  | delta {c : CoqConst} {body : CoqTerm} :
      allowDelta = true → DeltaDef env c body → CICParRed allowDelta env (.const c) body
  | app {M₁ M₂ N₁ N₂ : CoqTerm} :
      CICParRed allowDelta env M₁ M₂ → CICParRed allowDelta env N₁ N₂ →
      CICParRed allowDelta env (.app M₁ N₁) (.app M₂ N₂)
  | lam {A₁ A₂ M₁ M₂ : CoqTerm} :
      CICParRed allowDelta env A₁ A₂ → CICParRed allowDelta env M₁ M₂ →
      CICParRed allowDelta env (.lam A₁ M₁) (.lam A₂ M₂)
  | pi {A₁ A₂ B₁ B₂ : CoqTerm} :
      CICParRed allowDelta env A₁ A₂ → CICParRed allowDelta env B₁ B₂ →
      CICParRed allowDelta env (.pi A₁ B₁) (.pi A₂ B₂)
  | beta {A₁ A₂ M₁ M₂ N₁ N₂ : CoqTerm} :
      CICParRed allowDelta env A₁ A₂ → CICParRed allowDelta env M₁ M₂ →
      CICParRed allowDelta env N₁ N₂ →
      CICParRed allowDelta env (.app (.lam A₁ M₁) N₁) (subst 0 N₂ M₂)
  | boolRectTrue {P P' t t' f f' : CoqTerm} :
      CICParRed allowDelta env P P' → CICParRed allowDelta env t t' →
      CICParRed allowDelta env f f' →
      CICParRed allowDelta env (mkBoolRect P t f (.const .boolTrue)) t'
  | boolRectFalse {P P' t t' f f' : CoqTerm} :
      CICParRed allowDelta env P P' → CICParRed allowDelta env t t' →
      CICParRed allowDelta env f f' →
      CICParRed allowDelta env (mkBoolRect P t f (.const .boolFalse)) f'
  | natRectO {P P' z z' s s' : CoqTerm} :
      CICParRed allowDelta env P P' → CICParRed allowDelta env z z' →
      CICParRed allowDelta env s s' →
      CICParRed allowDelta env (mkNatRect P z s (.const .natO)) z'
  | natRectS {P P' z z' s s' n n' : CoqTerm} :
      CICParRed allowDelta env P P' → CICParRed allowDelta env z z' →
      CICParRed allowDelta env s s' → CICParRed allowDelta env n n' →
      CICParRed allowDelta env (mkNatRect P z s (.app (.const .natS) n))
        (.app (.app s' n') (mkNatRect P' z' s' n'))
  | trueInd {P P' p p' : CoqTerm} :
      CICParRed allowDelta env P P' → CICParRed allowDelta env p p' →
      CICParRed allowDelta env (mkTrueInd P p mkTrueI) p'
  | trueRect {P P' p p' : CoqTerm} :
      CICParRed allowDelta env P P' → CICParRed allowDelta env p p' →
      CICParRed allowDelta env (mkTrueRect P p mkTrueI) p'
  | andInd {A A' B B' P P' f f' A₁ A₁' B₁ B₁' a a' b b' : CoqTerm} :
      CICParRed allowDelta env A A' → CICParRed allowDelta env B B' →
      CICParRed allowDelta env P P' → CICParRed allowDelta env f f' →
      CICParRed allowDelta env A₁ A₁' → CICParRed allowDelta env B₁ B₁' →
      CICParRed allowDelta env a a' → CICParRed allowDelta env b b' →
      CICParRed allowDelta env (mkAndInd A B P f (mkConj A₁ B₁ a b)) (.app (.app f' a') b')
  | orIndL {A A' B B' P P' f f' g g' A₁ A₁' B₁ B₁' a a' : CoqTerm} :
      CICParRed allowDelta env A A' → CICParRed allowDelta env B B' →
      CICParRed allowDelta env P P' → CICParRed allowDelta env f f' →
      CICParRed allowDelta env g g' → CICParRed allowDelta env A₁ A₁' →
      CICParRed allowDelta env B₁ B₁' → CICParRed allowDelta env a a' →
      CICParRed allowDelta env (mkOrInd A B P f g (mkOrIntrol A₁ B₁ a)) (.app f' a')
  | orIndR {A A' B B' P P' f f' g g' A₁ A₁' B₁ B₁' b b' : CoqTerm} :
      CICParRed allowDelta env A A' → CICParRed allowDelta env B B' →
      CICParRed allowDelta env P P' → CICParRed allowDelta env f f' →
      CICParRed allowDelta env g g' → CICParRed allowDelta env A₁ A₁' →
      CICParRed allowDelta env B₁ B₁' → CICParRed allowDelta env b b' →
      CICParRed allowDelta env (mkOrInd A B P f g (mkOrIntror A₁ B₁ b)) (.app g' b')
  | eqInd {A A' x x' P P' p p' y y' A₁ A₁' x₁ x₁' : CoqTerm} :
      CICParRed allowDelta env A A' → CICParRed allowDelta env x x' →
      CICParRed allowDelta env P P' → CICParRed allowDelta env p p' →
      CICParRed allowDelta env y y' → CICParRed allowDelta env A₁ A₁' →
      CICParRed allowDelta env x₁ x₁' →
      CICParRed allowDelta env (mkEqInd A x P p y (mkEqRefl A₁ x₁)) p'
  | eqRect {A A' x x' P P' p p' y y' A₁ A₁' x₁ x₁' : CoqTerm} :
      CICParRed allowDelta env A A' → CICParRed allowDelta env x x' →
      CICParRed allowDelta env P P' → CICParRed allowDelta env p p' →
      CICParRed allowDelta env y y' → CICParRed allowDelta env A₁ A₁' →
      CICParRed allowDelta env x₁ x₁' →
      CICParRed allowDelta env (mkEqRect A x P p y (mkEqRefl A₁ x₁)) p'

/-- Reflexivity of `CICParRed`. -/
theorem CICParRed.refl (allowDelta : Bool) (env : CoqEnv) (M : CoqTerm) :
    CICParRed allowDelta env M M := by
  induction M with
  | sort s => exact CICParRed.sort (allowDelta := allowDelta) (env := env) s
  | var k => exact .var k
  | const c => exact .const c
  | app M N ihM ihN => exact .app ihM ihN
  | lam A M ihA ihM => exact .lam ihA ihM
  | pi A B ihA ihB => exact .pi ihA ihB

/-- One-step `BetaStep` embeds into `CICParRed`. -/
theorem CICParRed.of_betaStep {allowDelta : Bool} {env : CoqEnv} {M N : CoqTerm}
    (h : BetaStep M N) : CICParRed allowDelta env M N := by
  induction h with
  | beta A M N => exact .beta (.refl _ _ A) (.refl _ _ M) (.refl _ _ N)
  | appLeft _ ih => exact .app ih (.refl _ _ _)
  | appRight _ ih => exact .app (.refl _ _ _) ih
  | lamDom _ ih => exact .lam ih (.refl _ _ _)
  | lamBody _ ih => exact .lam (.refl _ _ _) ih
  | piDom _ ih => exact .pi ih (.refl _ _ _)
  | piBody _ ih => exact .pi (.refl _ _ _) ih

/-- One-step `CompatClosure (CICStep allowDelta env)` embeds into `CICParRed`. -/
theorem CICParRed.of_compatClosure {allowDelta : Bool} {env : CoqEnv} {M N : CoqTerm}
    (h : CompatClosure (CICStep allowDelta env) M N) : CICParRed allowDelta env M N := by
  induction h with
  | step hs =>
    cases hs with
    | iota hi =>
      cases hi with
      | boolRectTrue => exact .boolRectTrue (.refl _ _ _) (.refl _ _ _) (.refl _ _ _)
      | boolRectFalse => exact .boolRectFalse (.refl _ _ _) (.refl _ _ _) (.refl _ _ _)
      | natRectO => exact .natRectO (.refl _ _ _) (.refl _ _ _) (.refl _ _ _)
      | natRectS => exact .natRectS (.refl _ _ _) (.refl _ _ _) (.refl _ _ _) (.refl _ _ _)
      | trueInd => exact .trueInd (.refl _ _ _) (.refl _ _ _)
      | trueRect => exact .trueRect (.refl _ _ _) (.refl _ _ _)
      | andInd =>
        exact .andInd (.refl _ _ _) (.refl _ _ _) (.refl _ _ _) (.refl _ _ _)
          (.refl _ _ _) (.refl _ _ _) (.refl _ _ _) (.refl _ _ _)
      | orIndL =>
        exact .orIndL (.refl _ _ _) (.refl _ _ _) (.refl _ _ _) (.refl _ _ _)
          (.refl _ _ _) (.refl _ _ _) (.refl _ _ _) (.refl _ _ _)
      | orIndR =>
        exact .orIndR (.refl _ _ _) (.refl _ _ _) (.refl _ _ _) (.refl _ _ _)
          (.refl _ _ _) (.refl _ _ _) (.refl _ _ _) (.refl _ _ _)
      | eqInd =>
        exact .eqInd (.refl _ _ _) (.refl _ _ _) (.refl _ _ _) (.refl _ _ _)
          (.refl _ _ _) (.refl _ _ _) (.refl _ _ _)
      | eqRect =>
        exact .eqRect (.refl _ _ _) (.refl _ _ _) (.refl _ _ _) (.refl _ _ _)
          (.refl _ _ _) (.refl _ _ _) (.refl _ _ _)
    | delta ha hd => exact .delta ha hd
  | appLeft _ ih => exact .app ih (.refl _ _ _)
  | appRight _ ih => exact .app (.refl _ _ _) ih
  | lamDom _ ih => exact .lam ih (.refl _ _ _)
  | lamBody _ ih => exact .lam (.refl _ _ _) ih
  | piDom _ ih => exact .pi ih (.refl _ _ _)
  | piBody _ ih => exact .pi (.refl _ _ _) ih

private theorem reflTransGen_cicRed_app {allowDelta : Bool} {env : CoqEnv}
    {M₁ M₂ N₁ N₂ : CoqTerm}
    (hM : Relation.ReflTransGen (CICRed allowDelta env) M₁ M₂)
    (hN : Relation.ReflTransGen (CICRed allowDelta env) N₁ N₂) :
    Relation.ReflTransGen (CICRed allowDelta env) (.app M₁ N₁) (.app M₂ N₂) :=
  Relation.ReflTransGen.trans
    (Relation.ReflTransGen.lift (fun X ↦ Term.app X N₁)
      (fun _ _ h ↦ Or.elim h (fun hb ↦ Or.inl (.appLeft hb)) (fun hc ↦ Or.inr (.appLeft hc)))
      _ _ hM)
    (Relation.ReflTransGen.lift (fun X ↦ Term.app M₂ X)
      (fun _ _ h ↦ Or.elim h (fun hb ↦ Or.inl (.appRight hb)) (fun hc ↦ Or.inr (.appRight hc)))
      _ _ hN)

private theorem reflTransGen_cicRed_lam {allowDelta : Bool} {env : CoqEnv}
    {A₁ A₂ M₁ M₂ : CoqTerm}
    (hA : Relation.ReflTransGen (CICRed allowDelta env) A₁ A₂)
    (hM : Relation.ReflTransGen (CICRed allowDelta env) M₁ M₂) :
    Relation.ReflTransGen (CICRed allowDelta env) (.lam A₁ M₁) (.lam A₂ M₂) :=
  Relation.ReflTransGen.trans
    (Relation.ReflTransGen.lift (fun X ↦ Term.lam X M₁)
      (fun _ _ h ↦ Or.elim h (fun hb ↦ Or.inl (.lamDom hb)) (fun hc ↦ Or.inr (.lamDom hc)))
      _ _ hA)
    (Relation.ReflTransGen.lift (fun X ↦ Term.lam A₂ X)
      (fun _ _ h ↦ Or.elim h (fun hb ↦ Or.inl (.lamBody hb)) (fun hc ↦ Or.inr (.lamBody hc)))
      _ _ hM)

private theorem reflTransGen_cicRed_pi {allowDelta : Bool} {env : CoqEnv}
    {A₁ A₂ B₁ B₂ : CoqTerm}
    (hA : Relation.ReflTransGen (CICRed allowDelta env) A₁ A₂)
    (hB : Relation.ReflTransGen (CICRed allowDelta env) B₁ B₂) :
    Relation.ReflTransGen (CICRed allowDelta env) (.pi A₁ B₁) (.pi A₂ B₂) :=
  Relation.ReflTransGen.trans
    (Relation.ReflTransGen.lift (fun X ↦ Term.pi X B₁)
      (fun _ _ h ↦ Or.elim h (fun hb ↦ Or.inl (.piDom hb)) (fun hc ↦ Or.inr (.piDom hc)))
      _ _ hA)
    (Relation.ReflTransGen.lift (fun X ↦ Term.pi A₂ X)
      (fun _ _ h ↦ Or.elim h (fun hb ↦ Or.inl (.piBody hb)) (fun hc ↦ Or.inr (.piBody hc)))
      _ _ hB)

/-- Every `CICParRed` step decomposes into zero or more `CICRed` steps. -/
theorem CICParRed.reflTransGen_cicRed {allowDelta : Bool} {env : CoqEnv} {M N : CoqTerm}
    (h : CICParRed allowDelta env M N) :
    Relation.ReflTransGen (CICRed allowDelta env) M N := by
  induction h with
  | sort => exact .refl
  | var => exact .refl
  | const => exact .refl
  | delta ha hd => exact .single (Or.inr (.step (.delta ha hd)))
  | app _ _ ihM ihN => exact reflTransGen_cicRed_app ihM ihN
  | lam _ _ ihA ihM => exact reflTransGen_cicRed_lam ihA ihM
  | pi _ _ ihA ihB => exact reflTransGen_cicRed_pi ihA ihB
  | @beta A₁ A₂ M₁ M₂ N₁ N₂ _ _ _ ihA ihM ihN =>
    exact (reflTransGen_cicRed_app (reflTransGen_cicRed_lam ihA ihM) ihN).trans
      (.single (Or.inl (.beta A₂ M₂ N₂)))
  | boolRectTrue _ _ _ ihP iht ihf =>
    exact (reflTransGen_cicRed_app (reflTransGen_cicRed_app (reflTransGen_cicRed_app
      (reflTransGen_cicRed_app .refl ihP) iht) ihf) .refl).trans
      (.single (Or.inr (.step (.iota (.boolRectTrue _ _ _)))))
  | boolRectFalse _ _ _ ihP iht ihf =>
    exact (reflTransGen_cicRed_app (reflTransGen_cicRed_app (reflTransGen_cicRed_app
      (reflTransGen_cicRed_app .refl ihP) iht) ihf) .refl).trans
      (.single (Or.inr (.step (.iota (.boolRectFalse _ _ _)))))
  | natRectO _ _ _ ihP ihz ihs =>
    exact (reflTransGen_cicRed_app (reflTransGen_cicRed_app (reflTransGen_cicRed_app
      (reflTransGen_cicRed_app .refl ihP) ihz) ihs) .refl).trans
      (.single (Or.inr (.step (.iota (.natRectO _ _ _)))))
  | natRectS _ _ _ _ ihP ihz ihs ihn =>
    exact (reflTransGen_cicRed_app (reflTransGen_cicRed_app (reflTransGen_cicRed_app
      (reflTransGen_cicRed_app .refl ihP) ihz) ihs)
      (reflTransGen_cicRed_app .refl ihn)).trans
      (.single (Or.inr (.step (.iota (.natRectS _ _ _ _)))))
  | trueInd _ _ ihP ihp =>
    exact (reflTransGen_cicRed_app (reflTransGen_cicRed_app (reflTransGen_cicRed_app
      .refl ihP) ihp) .refl).trans (.single (Or.inr (.step (.iota (.trueInd _ _)))))
  | trueRect _ _ ihP ihp =>
    exact (reflTransGen_cicRed_app (reflTransGen_cicRed_app (reflTransGen_cicRed_app
      .refl ihP) ihp) .refl).trans (.single (Or.inr (.step (.iota (.trueRect _ _)))))
  | andInd _ _ _ _ _ _ _ _ ihA ihB ihP ihf ihA₁ ihB₁ iha ihb =>
    exact (reflTransGen_cicRed_app (reflTransGen_cicRed_app (reflTransGen_cicRed_app
      (reflTransGen_cicRed_app (reflTransGen_cicRed_app .refl ihA) ihB) ihP) ihf)
      (reflTransGen_cicRed_app (reflTransGen_cicRed_app (reflTransGen_cicRed_app
        (reflTransGen_cicRed_app .refl ihA₁) ihB₁) iha) ihb)).trans
      (.single (Or.inr (.step (.iota (.andInd _ _ _ _ _ _ _ _)))))
  | orIndL _ _ _ _ _ _ _ _ ihA ihB ihP ihf ihg ihA₁ ihB₁ iha =>
    exact (reflTransGen_cicRed_app (reflTransGen_cicRed_app (reflTransGen_cicRed_app
      (reflTransGen_cicRed_app (reflTransGen_cicRed_app (reflTransGen_cicRed_app
        .refl ihA) ihB) ihP) ihf) ihg)
      (reflTransGen_cicRed_app (reflTransGen_cicRed_app (reflTransGen_cicRed_app
        .refl ihA₁) ihB₁) iha)).trans
      (.single (Or.inr (.step (.iota (.orIndL _ _ _ _ _ _ _ _)))))
  | orIndR _ _ _ _ _ _ _ _ ihA ihB ihP ihf ihg ihA₁ ihB₁ ihb =>
    exact (reflTransGen_cicRed_app (reflTransGen_cicRed_app (reflTransGen_cicRed_app
      (reflTransGen_cicRed_app (reflTransGen_cicRed_app (reflTransGen_cicRed_app
        .refl ihA) ihB) ihP) ihf) ihg)
      (reflTransGen_cicRed_app (reflTransGen_cicRed_app (reflTransGen_cicRed_app
        .refl ihA₁) ihB₁) ihb)).trans
      (.single (Or.inr (.step (.iota (.orIndR _ _ _ _ _ _ _ _)))))
  | eqInd _ _ _ _ _ _ _ ihA ihx ihP ihp ihy ihA₁ ihx₁ =>
    exact (reflTransGen_cicRed_app (reflTransGen_cicRed_app (reflTransGen_cicRed_app
      (reflTransGen_cicRed_app (reflTransGen_cicRed_app (reflTransGen_cicRed_app
        .refl ihA) ihx) ihP) ihp) ihy)
      (reflTransGen_cicRed_app (reflTransGen_cicRed_app .refl ihA₁) ihx₁)).trans
      (.single (Or.inr (.step (.iota (.eqInd _ _ _ _ _ _ _)))))
  | eqRect _ _ _ _ _ _ _ ihA ihx ihP ihp ihy ihA₁ ihx₁ =>
    exact (reflTransGen_cicRed_app (reflTransGen_cicRed_app (reflTransGen_cicRed_app
      (reflTransGen_cicRed_app (reflTransGen_cicRed_app (reflTransGen_cicRed_app
        .refl ihA) ihx) ihP) ihp) ihy)
      (reflTransGen_cicRed_app (reflTransGen_cicRed_app .refl ihA₁) ihx₁)).trans
      (.single (Or.inr (.step (.iota (.eqRect _ _ _ _ _ _ _)))))

/-- Shifting preserves `CICParRed`. -/
theorem CICParRed.shift {allowDelta : Bool} {env : CoqEnv} (d c : ℕ) {M N : CoqTerm}
    (h : CICParRed allowDelta env M N) :
    CICParRed allowDelta env (shift d c M) (shift d c N) := by
  induction h generalizing c with
  | sort s => exact .sort s
  | var k =>
    simp only [shift_var]
    split_ifs <;> exact CICParRed.var _
  | const a => exact .const a
  | delta ha hd =>
    rw [shift_const, (hd.closedAt.mono (Nat.zero_le c)).shift_eq d]
    exact .delta ha hd
  | app _ _ ihM ihN => exact .app (ihM c) (ihN c)
  | lam _ _ ihA ihM => exact .lam (ihA c) (ihM (c + 1))
  | pi _ _ ihA ihB => exact .pi (ihA c) (ihB (c + 1))
  | beta _ _ _ ihA ihM ihN =>
    simpa only [shift_app, shift_lam, shift_subst_lt (Nat.zero_le c), Nat.sub_zero]
      using CICParRed.beta (ihA c) (ihM (c + 1)) (ihN c)
  | boolRectTrue _ _ _ ihP iht ihf => exact .boolRectTrue (ihP c) (iht c) (ihf c)
  | boolRectFalse _ _ _ ihP iht ihf => exact .boolRectFalse (ihP c) (iht c) (ihf c)
  | natRectO _ _ _ ihP ihz ihs => exact .natRectO (ihP c) (ihz c) (ihs c)
  | natRectS _ _ _ _ ihP ihz ihs ihn =>
    simpa only [shift_mkNatRect, shift_app, shift_const] using
      .natRectS (ihP c) (ihz c) (ihs c) (ihn c)
  | trueInd _ _ ihP ihp => exact .trueInd (ihP c) (ihp c)
  | trueRect _ _ ihP ihp => exact .trueRect (ihP c) (ihp c)
  | andInd _ _ _ _ _ _ _ _ ihA ihB ihP ihf ihA₁ ihB₁ iha ihb =>
    exact .andInd (ihA c) (ihB c) (ihP c) (ihf c) (ihA₁ c) (ihB₁ c) (iha c) (ihb c)
  | orIndL _ _ _ _ _ _ _ _ ihA ihB ihP ihf ihg ihA₁ ihB₁ iha =>
    exact .orIndL (ihA c) (ihB c) (ihP c) (ihf c) (ihg c) (ihA₁ c) (ihB₁ c) (iha c)
  | orIndR _ _ _ _ _ _ _ _ ihA ihB ihP ihf ihg ihA₁ ihB₁ ihb =>
    exact .orIndR (ihA c) (ihB c) (ihP c) (ihf c) (ihg c) (ihA₁ c) (ihB₁ c) (ihb c)
  | eqInd _ _ _ _ _ _ _ ihA ihx ihP ihp ihy ihA₁ ihx₁ =>
    exact .eqInd (ihA c) (ihx c) (ihP c) (ihp c) (ihy c) (ihA₁ c) (ihx₁ c)
  | eqRect _ _ _ _ _ _ _ ihA ihx ihP ihp ihy ihA₁ ihx₁ =>
    exact .eqRect (ihA c) (ihx c) (ihP c) (ihp c) (ihy c) (ihA₁ c) (ihx₁ c)

/-- Substitution preserves `CICParRed`. -/
theorem CICParRed.subst {allowDelta : Bool} {env : CoqEnv} (k : ℕ)
    {M₁ M₂ U₁ U₂ : CoqTerm}
    (hM : CICParRed allowDelta env M₁ M₂) (hU : CICParRed allowDelta env U₁ U₂) :
    CICParRed allowDelta env (subst k U₁ M₁) (subst k U₂ M₂) := by
  induction hM generalizing k U₁ U₂ with
  | sort s => exact .sort s
  | var i =>
    simp only [subst_var]
    split_ifs
    · exact .var i
    · exact hU.shift k 0
    · exact .var (i - 1)
  | const a => exact .const a
  | delta ha hd =>
    rw [subst_const, (hd.closedAt.mono (Nat.zero_le k)).subst_eq U₂]
    exact .delta ha hd
  | app _ _ ihM ihN => exact .app (ihM k hU) (ihN k hU)
  | lam _ _ ihA ihM => exact .lam (ihA k hU) (ihM (k + 1) hU)
  | pi _ _ ihA ihB => exact .pi (ihA k hU) (ihB (k + 1) hU)
  | @beta _ A₂ _ M₂ _ N₂ _ _ _ ihA ihM ihN =>
    have hsub := subst_subst (Nat.zero_le k) N₂ U₂ M₂
    simp only [Nat.sub_zero] at hsub
    simpa only [subst_app, subst_lam, hsub]
      using CICParRed.beta (ihA k hU) (ihM (k + 1) hU) (ihN k hU)
  | boolRectTrue _ _ _ ihP iht ihf =>
    exact .boolRectTrue (ihP k hU) (iht k hU) (ihf k hU)
  | boolRectFalse _ _ _ ihP iht ihf =>
    exact .boolRectFalse (ihP k hU) (iht k hU) (ihf k hU)
  | natRectO _ _ _ ihP ihz ihs =>
    exact .natRectO (ihP k hU) (ihz k hU) (ihs k hU)
  | natRectS _ _ _ _ ihP ihz ihs ihn =>
    simpa only [subst_mkNatRect, subst_app, subst_const] using
      .natRectS (ihP k hU) (ihz k hU) (ihs k hU) (ihn k hU)
  | trueInd _ _ ihP ihp => exact .trueInd (ihP k hU) (ihp k hU)
  | trueRect _ _ ihP ihp => exact .trueRect (ihP k hU) (ihp k hU)
  | andInd _ _ _ _ _ _ _ _ ihA ihB ihP ihf ihA₁ ihB₁ iha ihb =>
    exact .andInd (ihA k hU) (ihB k hU) (ihP k hU) (ihf k hU)
      (ihA₁ k hU) (ihB₁ k hU) (iha k hU) (ihb k hU)
  | orIndL _ _ _ _ _ _ _ _ ihA ihB ihP ihf ihg ihA₁ ihB₁ iha =>
    exact .orIndL (ihA k hU) (ihB k hU) (ihP k hU) (ihf k hU) (ihg k hU)
      (ihA₁ k hU) (ihB₁ k hU) (iha k hU)
  | orIndR _ _ _ _ _ _ _ _ ihA ihB ihP ihf ihg ihA₁ ihB₁ ihb =>
    exact .orIndR (ihA k hU) (ihB k hU) (ihP k hU) (ihf k hU) (ihg k hU)
      (ihA₁ k hU) (ihB₁ k hU) (ihb k hU)
  | eqInd _ _ _ _ _ _ _ ihA ihx ihP ihp ihy ihA₁ ihx₁ =>
    exact .eqInd (ihA k hU) (ihx k hU) (ihP k hU) (ihp k hU) (ihy k hU)
      (ihA₁ k hU) (ihx₁ k hU)
  | eqRect _ _ _ _ _ _ _ ihA ihx ihP ihp ihy ihA₁ ihx₁ =>
    exact .eqRect (ihA k hU) (ihx k hU) (ihP k hU) (ihp k hU) (ihy k hU)
      (ihA₁ k hU) (ihx₁ k hU)

/-- Lookup the one-step $\delta$-expansion of constant `c`, if enabled and defined. -/
@[expose]
def deltaExpand (allowDelta : Bool) (env : CoqEnv) (c : CoqConst) : CoqTerm :=
  if allowDelta then
    match c with
    | .not => notBody
    | .iff => iffBody
    | .userConst s => (env.userConstDef s).getD (.const c)
    | _ => .const c
  else
    .const c

/-- Takahashi's complete parallel development for $\beta(\delta)\iota$-reduction. -/
@[expose]
def cicCompleteDev (allowDelta : Bool) (env : CoqEnv) : CoqTerm → CoqTerm
  | .sort s => .sort s
  | .var k => .var k
  | .const c => deltaExpand allowDelta env c
  | .app M N =>
    match M, N with
    | .lam _ M₀, N₀ =>
      subst 0 (cicCompleteDev allowDelta env N₀) (cicCompleteDev allowDelta env M₀)
    | .app (.app (.app (.const .boolRect) _) t) _, .const .boolTrue =>
      cicCompleteDev allowDelta env t
    | .app (.app (.app (.const .boolRect) _) _) f, .const .boolFalse =>
      cicCompleteDev allowDelta env f
    | .app (.app (.app (.const .natRect) _) z) _, .const .natO =>
      cicCompleteDev allowDelta env z
    | .app (.app (.app (.const .natRect) P) z) s, .app (.const .natS) n =>
      let P' := cicCompleteDev allowDelta env P
      let z' := cicCompleteDev allowDelta env z
      let s' := cicCompleteDev allowDelta env s
      let n' := cicCompleteDev allowDelta env n
      .app (.app s' n') (mkNatRect P' z' s' n')
    | .app (.app (.const .trueInd) _) p, .const .trueI =>
      cicCompleteDev allowDelta env p
    | .app (.app (.const .trueRect) _) p, .const .trueI =>
      cicCompleteDev allowDelta env p
    | .app (.app (.app (.app (.const .andInd) _) _) _) f,
        .app (.app (.app (.app (.const .conj) _) _) a) b =>
      .app (.app (cicCompleteDev allowDelta env f) (cicCompleteDev allowDelta env a))
        (cicCompleteDev allowDelta env b)
    | .app (.app (.app (.app (.app (.const .orInd) _) _) _) f) _,
        .app (.app (.app (.const .orIntrol) _) _) a =>
      .app (cicCompleteDev allowDelta env f) (cicCompleteDev allowDelta env a)
    | .app (.app (.app (.app (.app (.const .orInd) _) _) _) _) g,
        .app (.app (.app (.const .orIntror) _) _) b =>
      .app (cicCompleteDev allowDelta env g) (cicCompleteDev allowDelta env b)
    | .app (.app (.app (.app (.app (.const .eqInd) _) _) _) p) _,
        .app (.app (.const .eqRefl) _) _ =>
      cicCompleteDev allowDelta env p
    | .app (.app (.app (.app (.app (.const .eqRect) _) _) _) p) _,
        .app (.app (.const .eqRefl) _) _ =>
      cicCompleteDev allowDelta env p
    | M₀, N₀ =>
      .app (cicCompleteDev allowDelta env M₀) (cicCompleteDev allowDelta env N₀)
  | .lam A M => .lam (cicCompleteDev allowDelta env A) (cicCompleteDev allowDelta env M)
  | .pi A B => .pi (cicCompleteDev allowDelta env A) (cicCompleteDev allowDelta env B)

private theorem cicParRed_const_noDelta {allowDelta : Bool} {env : CoqEnv}
    {c : CoqConst} (hnd : ∀ body, ¬ DeltaDef env c body) {X : CoqTerm}
    (h : CICParRed allowDelta env (.const c) X) : X = .const c := by
  cases h with
  | const => rfl
  | delta _ hd => exact False.elim (hnd _ hd)

private theorem cicParRed_app_const_inv {allowDelta : Bool} {env : CoqEnv}
    {c : CoqConst} (hnd : ∀ body, ¬ DeltaDef env c body) {A X : CoqTerm}
    (h : CICParRed allowDelta env (.app (.const c) A) X) :
    ∃ A', X = .app (.const c) A' ∧ CICParRed allowDelta env A A' := by
  cases h with
  | app h1 h2 =>
    have hc := cicParRed_const_noDelta hnd h1
    subst hc
    exact ⟨_, rfl, h2⟩

private theorem cicParRed_app2_const_inv {allowDelta : Bool} {env : CoqEnv}
    {c : CoqConst} (hnd : ∀ body, ¬ DeltaDef env c body) {A B X : CoqTerm}
    (h : CICParRed allowDelta env (.app (.app (.const c) A) B) X) :
    ∃ A' B', X = .app (.app (.const c) A') B' ∧
      CICParRed allowDelta env A A' ∧ CICParRed allowDelta env B B' := by
  cases h with
  | app h1 h2 =>
    rcases cicParRed_app_const_inv hnd h1 with ⟨A', hA', hAA'⟩
    subst hA'
    exact ⟨A', _, rfl, hAA', h2⟩

private theorem cicParRed_app3_const_inv {allowDelta : Bool} {env : CoqEnv}
    {c : CoqConst} (hnd : ∀ body, ¬ DeltaDef env c body)
    (hc1 : c ≠ .trueInd) (hc2 : c ≠ .trueRect) {A B D X : CoqTerm}
    (h : CICParRed allowDelta env (.app (.app (.app (.const c) A) B) D) X) :
    ∃ A' B' D', X = .app (.app (.app (.const c) A') B') D' ∧
      CICParRed allowDelta env A A' ∧ CICParRed allowDelta env B B' ∧
      CICParRed allowDelta env D D' := by
  cases h with
  | app h1 h2 =>
    rcases cicParRed_app2_const_inv hnd h1 with ⟨A', B', hAB, hAA', hBB'⟩
    subst hAB
    exact ⟨A', B', _, rfl, hAA', hBB', h2⟩
  | trueInd => exact False.elim (hc1 rfl)
  | trueRect => exact False.elim (hc2 rfl)

private theorem cicParRed_app4_const_inv {allowDelta : Bool} {env : CoqEnv}
    {c : CoqConst} (hnd : ∀ body, ¬ DeltaDef env c body)
    (hc1 : c ≠ .boolRect) (hc2 : c ≠ .natRect) (hc3 : c ≠ .trueInd) (hc4 : c ≠ .trueRect)
    {A B D E X : CoqTerm}
    (h : CICParRed allowDelta env (.app (.app (.app (.app (.const c) A) B) D) E) X) :
    ∃ A' B' D' E', X = .app (.app (.app (.app (.const c) A') B') D') E' ∧
      CICParRed allowDelta env A A' ∧ CICParRed allowDelta env B B' ∧
      CICParRed allowDelta env D D' ∧ CICParRed allowDelta env E E' := by
  cases h with
  | app h1 h2 =>
    rcases cicParRed_app3_const_inv hnd hc3 hc4 h1 with
      ⟨A', B', D', hABD, hAA', hBB', hDD'⟩
    subst hABD
    exact ⟨A', B', D', _, rfl, hAA', hBB', hDD', h2⟩
  | boolRectTrue => exact False.elim (hc1 rfl)
  | boolRectFalse => exact False.elim (hc1 rfl)
  | natRectO => exact False.elim (hc2 rfl)
  | natRectS => exact False.elim (hc2 rfl)

private theorem cicParRed_app5_const_inv {allowDelta : Bool} {env : CoqEnv}
    {c : CoqConst} (hnd : ∀ body, ¬ DeltaDef env c body)
    (hc1 : c ≠ .andInd) (hc2 : c ≠ .boolRect) (hc3 : c ≠ .natRect)
    (hc4 : c ≠ .trueInd) (hc5 : c ≠ .trueRect) {A B D E F X : CoqTerm}
    (h : CICParRed allowDelta env (.app (.app (.app (.app (.app (.const c) A) B) D) E) F) X) :
    ∃ A' B' D' E' F', X = .app (.app (.app (.app (.app (.const c) A') B') D') E') F' ∧
      CICParRed allowDelta env A A' ∧ CICParRed allowDelta env B B' ∧
      CICParRed allowDelta env D D' ∧ CICParRed allowDelta env E E' ∧
      CICParRed allowDelta env F F' := by
  cases h with
  | app h1 h2 =>
    rcases cicParRed_app4_const_inv hnd hc2 hc3 hc4 hc5 h1 with
      ⟨A', B', D', E', hABDE, hAA', hBB', hDD', hEE'⟩
    subst hABDE
    exact ⟨A', B', D', E', _, rfl, hAA', hBB', hDD', hEE', h2⟩
  | andInd => exact False.elim (hc1 rfl)

private theorem cicParRed_const_to_deltaExpand (allowDelta : Bool) (env : CoqEnv) (c : CoqConst) :
    CICParRed allowDelta env (.const c) (deltaExpand allowDelta env c) := by
  cases allowDelta with
  | false =>
    simp only [deltaExpand, Bool.false_eq_true, ↓reduceIte]
    exact .const c
  | true =>
    cases c <;> simp only [deltaExpand, ↓reduceIte]
    all_goals try exact .const _
    · exact .delta rfl .not
    · exact .delta rfl .iff
    · rename_i s
      cases hdef : env.userConstDef s with
      | none => exact .const (.userConst s)
      | some body => exact .delta rfl (.user hdef)

private theorem cicParRed_deltaExpand_of_delta {allowDelta : Bool} {env : CoqEnv}
    {c : CoqConst} {body : CoqTerm} (ha : allowDelta = true) (hd : DeltaDef env c body) :
    CICParRed allowDelta env body (deltaExpand allowDelta env c) := by
  subst ha
  cases hd with
  | not => exact .refl true env notBody
  | iff => exact .refl true env iffBody
  | user hu =>
    simp only [deltaExpand, ↓reduceIte, hu, Option.getD_some]
    exact .refl true env _

private theorem cicParRed_lam_inv {allowDelta : Bool} {env : CoqEnv} {A M X : CoqTerm}
    (h : CICParRed allowDelta env (.lam A M) X) :
    ∃ A' M', X = .lam A' M' ∧
      CICParRed allowDelta env A A' ∧ CICParRed allowDelta env M M' := by
  cases h with
  | lam hA hM => exact ⟨_, _, rfl, hA, hM⟩

/-- **Takahashi triangle property**: every parallel reduct of `M` reduces in one parallel step to
`cicCompleteDev allowDelta env M`. -/
theorem cicParRed_takahashi {allowDelta : Bool} {env : CoqEnv} :
    ∀ {M N : CoqTerm}, CICParRed allowDelta env M N →
      CICParRed allowDelta env N (cicCompleteDev allowDelta env M)
  | M, N, h => by
    cases h with
    | sort s => exact .sort s
    | var k => exact .var k
    | const c => exact cicParRed_const_to_deltaExpand allowDelta env c
    | delta ha hd => exact cicParRed_deltaExpand_of_delta ha hd
    | lam hA hM => exact .lam (cicParRed_takahashi hA) (cicParRed_takahashi hM)
    | pi hA hB => exact .pi (cicParRed_takahashi hA) (cicParRed_takahashi hB)
    | beta _ hM hN =>
      dsimp only [cicCompleteDev]
      exact CICParRed.subst 0 (cicParRed_takahashi hM) (cicParRed_takahashi hN)
    | boolRectTrue _ ht _ =>
      dsimp only [mkBoolRect, cicCompleteDev]
      exact cicParRed_takahashi ht
    | boolRectFalse _ _ hf =>
      dsimp only [mkBoolRect, cicCompleteDev]
      exact cicParRed_takahashi hf
    | natRectO _ hz _ =>
      dsimp only [mkNatRect, cicCompleteDev]
      exact cicParRed_takahashi hz
    | natRectS hP hz hs hn =>
      dsimp only [mkNatRect, cicCompleteDev]
      exact .app (.app (cicParRed_takahashi hs) (cicParRed_takahashi hn))
        (.app (.app (.app (.app (.const .natRect) (cicParRed_takahashi hP))
          (cicParRed_takahashi hz)) (cicParRed_takahashi hs)) (cicParRed_takahashi hn))
    | trueInd _ hp =>
      dsimp only [mkTrueInd, mkTrueI, cicCompleteDev]
      exact cicParRed_takahashi hp
    | trueRect _ hp =>
      dsimp only [mkTrueRect, mkTrueI, cicCompleteDev]
      exact cicParRed_takahashi hp
    | andInd _ _ _ hf _ _ ha hb =>
      dsimp only [mkAndInd, mkConj, cicCompleteDev]
      exact .app (.app (cicParRed_takahashi hf) (cicParRed_takahashi ha))
        (cicParRed_takahashi hb)
    | orIndL _ _ _ hf _ _ _ ha =>
      dsimp only [mkOrInd, mkOrIntrol, cicCompleteDev]
      exact .app (cicParRed_takahashi hf) (cicParRed_takahashi ha)
    | orIndR _ _ _ _ hg _ _ hb =>
      dsimp only [mkOrInd, mkOrIntror, cicCompleteDev]
      exact .app (cicParRed_takahashi hg) (cicParRed_takahashi hb)
    | eqInd _ _ _ hp _ _ _ =>
      dsimp only [mkEqInd, mkEqRefl, cicCompleteDev]
      exact cicParRed_takahashi hp
    | eqRect _ _ _ hp _ _ _ =>
      dsimp only [mkEqRect, mkEqRefl, cicCompleteDev]
      exact cicParRed_takahashi hp
    | @app M₁ M₂ N₁ N₂ hM hN =>
      have ihM := cicParRed_takahashi hM
      have ihN := cicParRed_takahashi hN
      change CICParRed allowDelta env (.app M₂ N₂) (cicCompleteDev allowDelta env (.app M₁ N₁))
      rw [cicCompleteDev.eq_def]
      dsimp only
      split
      · rcases cicParRed_lam_inv hM with ⟨A', M', rfl, _, _⟩
        rcases cicParRed_lam_inv ihM with ⟨A'', M'', hdev, ihA, ihM'⟩
        simp only [cicCompleteDev] at hdev
        injection hdev with hAeq hMeq
        subst hMeq
        exact .beta ihA ihM' ihN
      · rcases cicParRed_app3_const_inv (fun _ hd ↦ by cases hd)
            (by rintro ⟨⟩) (by rintro ⟨⟩) hM with ⟨P', t', f', rfl, _, _, _⟩
        have ht := cicParRed_const_noDelta (fun _ hd ↦ by cases hd) hN
        subst ht
        dsimp only [cicCompleteDev, deltaExpand] at ihM
        rcases cicParRed_app3_const_inv (fun _ hd ↦ by cases hd)
            (by rintro ⟨⟩) (by rintro ⟨⟩) ihM with ⟨P'', t'', f'', hdev, _, htt'', _⟩
        injection hdev with hdev₁ _
        injection hdev₁ with _ ht''
        subst ht''
        exact .boolRectTrue (.refl _ _ P') htt'' (.refl _ _ f')
      · rcases cicParRed_app3_const_inv (fun _ hd ↦ by cases hd)
            (by rintro ⟨⟩) (by rintro ⟨⟩) hM with ⟨P', t', f', rfl, _, _, _⟩
        have hf := cicParRed_const_noDelta (fun _ hd ↦ by cases hd) hN
        subst hf
        dsimp only [cicCompleteDev, deltaExpand] at ihM
        rcases cicParRed_app3_const_inv (fun _ hd ↦ by cases hd)
            (by rintro ⟨⟩) (by rintro ⟨⟩) ihM with ⟨P'', t'', f'', hdev, _, _, hff''⟩
        injection hdev with _ hf''
        subst hf''
        exact .boolRectFalse (.refl _ _ P') (.refl _ _ t') hff''
      · rcases cicParRed_app3_const_inv (fun _ hd ↦ by cases hd)
            (by rintro ⟨⟩) (by rintro ⟨⟩) hM with ⟨P', z', s', rfl, _, _, _⟩
        have hO := cicParRed_const_noDelta (fun _ hd ↦ by cases hd) hN
        subst hO
        dsimp only [cicCompleteDev, deltaExpand] at ihM
        rcases cicParRed_app3_const_inv (fun _ hd ↦ by cases hd)
            (by rintro ⟨⟩) (by rintro ⟨⟩) ihM with ⟨P'', z'', s'', hdev, _, hzz'', _⟩
        injection hdev with hdev₁ _
        injection hdev₁ with _ hz''
        subst hz''
        exact .natRectO (.refl _ _ P') hzz'' (.refl _ _ s')
      · rcases cicParRed_app3_const_inv (fun _ hd ↦ by cases hd)
            (by rintro ⟨⟩) (by rintro ⟨⟩) hM with ⟨P', z', s', rfl, _, _, _⟩
        rcases cicParRed_app_const_inv (fun _ hd ↦ by cases hd) hN with ⟨n', rfl, _⟩
        dsimp only [cicCompleteDev, deltaExpand] at ihM ihN
        rcases cicParRed_app3_const_inv (fun _ hd ↦ by cases hd)
            (by rintro ⟨⟩) (by rintro ⟨⟩) ihM with ⟨P'', z'', s'', hdevM, hPP'', hzz'', hss''⟩
        rcases cicParRed_app_const_inv (fun _ hd ↦ by cases hd) ihN with ⟨n'', hdevN, hnn''⟩
        injection hdevM with hdevM₁ hs''
        injection hdevM₁ with hdevM₂ hz''
        injection hdevM₂ with _ hP''
        injection hdevN with _ hn''
        subst hP'' hz'' hs'' hn''
        exact .natRectS hPP'' hzz'' hss'' hnn''
      · rcases cicParRed_app2_const_inv (fun _ hd ↦ by cases hd) hM with ⟨P', p', rfl, _, _⟩
        have hI := cicParRed_const_noDelta (fun _ hd ↦ by cases hd) hN
        subst hI
        dsimp only [cicCompleteDev, deltaExpand] at ihM
        rcases cicParRed_app2_const_inv (fun _ hd ↦ by cases hd) ihM with ⟨P'', p'', hdev, _, hpp''⟩
        injection hdev with _ hp''
        subst hp''
        exact .trueInd (.refl _ _ P') hpp''
      · rcases cicParRed_app2_const_inv (fun _ hd ↦ by cases hd) hM with ⟨P', p', rfl, _, _⟩
        have hI := cicParRed_const_noDelta (fun _ hd ↦ by cases hd) hN
        subst hI
        dsimp only [cicCompleteDev, deltaExpand] at ihM
        rcases cicParRed_app2_const_inv (fun _ hd ↦ by cases hd) ihM with ⟨P'', p'', hdev, _, hpp''⟩
        injection hdev with _ hp''
        subst hp''
        exact .trueRect (.refl _ _ P') hpp''
      · rcases cicParRed_app4_const_inv (fun _ hd ↦ by cases hd)
            (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩) hM with
          ⟨A', B', P', f', rfl, _, _, _, _⟩
        rcases cicParRed_app4_const_inv (fun _ hd ↦ by cases hd)
            (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩) hN with
          ⟨A₁', B₁', a', b', rfl, _, _, _, _⟩
        dsimp only [cicCompleteDev, deltaExpand] at ihM ihN
        rcases cicParRed_app4_const_inv (fun _ hd ↦ by cases hd)
            (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩) ihM with
          ⟨A'', B'', P'', f'', hdevM, _, _, _, hff''⟩
        rcases cicParRed_app4_const_inv (fun _ hd ↦ by cases hd)
            (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩) ihN with
          ⟨A₁'', B₁'', a'', b'', hdevN, _, _, haa'', hbb''⟩
        injection hdevM with _ hf''
        injection hdevN with hdevN₁ hb''
        injection hdevN₁ with _ ha''
        subst hf'' ha'' hb''
        exact .andInd (.refl _ _ A') (.refl _ _ B') (.refl _ _ P') hff''
          (.refl _ _ A₁') (.refl _ _ B₁') haa'' hbb''
      · rcases cicParRed_app5_const_inv (fun _ hd ↦ by cases hd)
            (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩) hM with
          ⟨A', B', P', f', g', rfl, _, _, _, _, _⟩
        rcases cicParRed_app3_const_inv (fun _ hd ↦ by cases hd)
            (by rintro ⟨⟩) (by rintro ⟨⟩) hN with ⟨A₁', B₁', a', rfl, _, _, _⟩
        dsimp only [cicCompleteDev, deltaExpand] at ihM ihN
        rcases cicParRed_app5_const_inv (fun _ hd ↦ by cases hd)
            (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩) ihM with
          ⟨A'', B'', P'', f'', g'', hdevM, _, _, _, hff'', _⟩
        rcases cicParRed_app3_const_inv (fun _ hd ↦ by cases hd)
            (by rintro ⟨⟩) (by rintro ⟨⟩) ihN with ⟨A₁'', B₁'', a'', hdevN, _, _, haa''⟩
        injection hdevM with hdevM₁ _
        injection hdevM₁ with _ hf''
        injection hdevN with _ ha''
        subst hf'' ha''
        exact .orIndL (.refl _ _ A') (.refl _ _ B') (.refl _ _ P') hff''
          (.refl _ _ g') (.refl _ _ A₁') (.refl _ _ B₁') haa''
      · rcases cicParRed_app5_const_inv (fun _ hd ↦ by cases hd)
            (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩) hM with
          ⟨A', B', P', f', g', rfl, _, _, _, _, _⟩
        rcases cicParRed_app3_const_inv (fun _ hd ↦ by cases hd)
            (by rintro ⟨⟩) (by rintro ⟨⟩) hN with ⟨A₁', B₁', b', rfl, _, _, _⟩
        dsimp only [cicCompleteDev, deltaExpand] at ihM ihN
        rcases cicParRed_app5_const_inv (fun _ hd ↦ by cases hd)
            (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩) ihM with
          ⟨A'', B'', P'', f'', g'', hdevM, _, _, _, _, hgg''⟩
        rcases cicParRed_app3_const_inv (fun _ hd ↦ by cases hd)
            (by rintro ⟨⟩) (by rintro ⟨⟩) ihN with ⟨A₁'', B₁'', b'', hdevN, _, _, hbb''⟩
        injection hdevM with _ hg''
        injection hdevN with _ hb''
        subst hg'' hb''
        exact .orIndR (.refl _ _ A') (.refl _ _ B') (.refl _ _ P') (.refl _ _ f')
          hgg'' (.refl _ _ A₁') (.refl _ _ B₁') hbb''
      · rcases cicParRed_app5_const_inv (fun _ hd ↦ by cases hd)
            (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩) hM with
          ⟨A', x', P', p', y', rfl, _, _, _, _, _⟩
        rcases cicParRed_app2_const_inv (fun _ hd ↦ by cases hd) hN with ⟨A₁', x₁', rfl, _, _⟩
        dsimp only [cicCompleteDev, deltaExpand] at ihM
        rcases cicParRed_app5_const_inv (fun _ hd ↦ by cases hd)
            (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩) ihM with
          ⟨A'', x'', P'', p'', y'', hdevM, _, _, _, hpp'', _⟩
        injection hdevM with hdevM₁ _
        injection hdevM₁ with _ hp''
        subst hp''
        exact .eqInd (.refl _ _ A') (.refl _ _ x') (.refl _ _ P') hpp''
          (.refl _ _ y') (.refl _ _ A₁') (.refl _ _ x₁')
      · rcases cicParRed_app5_const_inv (fun _ hd ↦ by cases hd)
            (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩) hM with
          ⟨A', x', P', p', y', rfl, _, _, _, _, _⟩
        rcases cicParRed_app2_const_inv (fun _ hd ↦ by cases hd) hN with ⟨A₁', x₁', rfl, _, _⟩
        dsimp only [cicCompleteDev, deltaExpand] at ihM
        rcases cicParRed_app5_const_inv (fun _ hd ↦ by cases hd)
            (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩) ihM with
          ⟨A'', x'', P'', p'', y'', hdevM, _, _, _, hpp'', _⟩
        injection hdevM with hdevM₁ _
        injection hdevM₁ with _ hp''
        subst hp''
        exact .eqRect (.refl _ _ A') (.refl _ _ x') (.refl _ _ P') hpp''
          (.refl _ _ y') (.refl _ _ A₁') (.refl _ _ x₁')
      · exact .app ihM ihN

/-- Diamond property for `CICParRed`. -/
theorem CICParRed.diamond {allowDelta : Bool} {env : CoqEnv} {M N₁ N₂ : CoqTerm}
    (h₁ : CICParRed allowDelta env M N₁) (h₂ : CICParRed allowDelta env M N₂) :
    ∃ P : CoqTerm, CICParRed allowDelta env N₁ P ∧ CICParRed allowDelta env N₂ P :=
  ⟨cicCompleteDev allowDelta env M, cicParRed_takahashi h₁, cicParRed_takahashi h₂⟩

private theorem cicParRed_strip {allowDelta : Bool} {env : CoqEnv}
    {a b c : CoqTerm} (hab : CICParRed allowDelta env a b)
    (hac : Relation.ReflTransGen (CICParRed allowDelta env) a c) :
    ∃ d : CoqTerm, Relation.ReflTransGen (CICParRed allowDelta env) b d ∧
      CICParRed allowDelta env c d := by
  induction hac generalizing b with
  | refl => exact ⟨b, .refl, hab⟩
  | @tail c d _ hcd ih =>
    rcases ih hab with ⟨e, hbe, hce⟩
    rcases CICParRed.diamond hce hcd with ⟨f, hef, hdf⟩
    exact ⟨f, Relation.ReflTransGen.trans hbe (.single hef), hdf⟩

/-- Confluence of `CICParRed`. -/
theorem CICParRed.isConfluent (allowDelta : Bool) (env : CoqEnv) :
    Relation.IsConfluent (CICParRed allowDelta env) := by
  refine Relation.strip_lemma (fun a b c hab hac ↦ ?_)
  rcases cicParRed_strip hab hac with ⟨d, hbd, hcd⟩
  exact ⟨d, hbd, .single hcd⟩

/-- Multi-step `CICParRed` coincides with multi-step `CICRed`. -/
theorem reflTransGen_cicParRed_iff_cicRed (allowDelta : Bool) (env : CoqEnv) (M N : CoqTerm) :
    Relation.ReflTransGen (CICParRed allowDelta env) M N ↔
      Relation.ReflTransGen (CICRed allowDelta env) M N := by
  constructor
  · intro (h : Relation.ReflTransGen (CICParRed allowDelta env) M N)
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.trans hstep.reflTransGen_cicRed
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih =>
      refine ih.trans (.single ?_)
      exact hstep.elim CICParRed.of_betaStep CICParRed.of_compatClosure

/-- **Confluence of $\beta(\delta)\iota$-reduction**
(`Relation.IsConfluent (CICRed allowDelta env)`). -/
theorem cicRed_isConfluent (allowDelta : Bool) (env : CoqEnv) :
    Relation.IsConfluent (CICRed allowDelta env) := by
  intro a b c hab hac
  rw [← reflTransGen_cicParRed_iff_cicRed] at hab hac
  rcases CICParRed.isConfluent allowDelta env a b c hab hac with ⟨d, hbd, hcd⟩
  exact ⟨d, (reflTransGen_cicParRed_iff_cicRed allowDelta env b d).mp hbd,
    (reflTransGen_cicParRed_iff_cicRed allowDelta env c d).mp hcd⟩

/-- Uniqueness of normal forms under `CICConv env` ($\beta\delta\iota$). -/
theorem CICConv.eq_of_isNormalForm {env : CoqEnv} {M N : CoqTerm}
    (h : CICConv env M N)
    (hM : Relation.IsNormalForm (CICRed true env) M)
    (hN : Relation.IsNormalForm (CICRed true env) N) : M = N :=
  Relation.eq_of_eqvGen_of_isNormalForm_of_isConfluent (cicRed_isConfluent true env) h hM hN

/-- Uniqueness of normal forms under `BetaIotaConv` ($\beta\iota$). -/
theorem BetaIotaConv.eq_of_isNormalForm {M N : CoqTerm}
    (h : BetaIotaConv M N)
    (hM : Relation.IsNormalForm (CICRed false emptyCoqEnv) M)
    (hN : Relation.IsNormalForm (CICRed false emptyCoqEnv) N) : M = N :=
  Relation.eq_of_eqvGen_of_isNormalForm_of_isConfluent
    (cicRed_isConfluent false emptyCoqEnv) h hM hN

/-! ### Head Preservation & Normal Form Helpers -/

/-- Any term reachable in multi-step `CICRed` from `.const c` (where `c` has no $\delta$-rule) is
`.const c`. -/
theorem reflTransGen_cicRed_const_eq {allowDelta : Bool} {env : CoqEnv} {c : CoqConst}
    (hnd : ∀ body, ¬ DeltaDef env c body) {N : CoqTerm}
    (h : Relation.ReflTransGen (CICRed allowDelta env) (.const c) N) : N = .const c := by
  induction h with
  | refl => rfl
  | @tail b d _ hbd ih =>
    subst ih
    rcases hbd with hb | hc
    · cases hb
    · cases hc with
      | step hs =>
        cases hs with
        | iota hi => cases hi
        | delta _ hd => exact False.elim (hnd _ hd)

/-- Any term reachable in multi-step `CICRed` from `.pi A B` is a `.pi A' B'`. -/
theorem reflTransGen_cicRed_pi_head {allowDelta : Bool} {env : CoqEnv} {A B P : CoqTerm}
    (h : Relation.ReflTransGen (CICRed allowDelta env) (.pi A B) P) :
    ∃ A' B', P = .pi A' B' := by
  induction h with
  | refl => exact ⟨A, B, rfl⟩
  | @tail b d _ hbd ih =>
    rcases ih with ⟨A', B', rfl⟩
    rcases hbd with hb | hc
    · cases hb with
      | piDom => exact ⟨_, B', rfl⟩
      | piBody => exact ⟨A', _, rfl⟩
    · cases hc with
      | step hs =>
        cases hs with
        | iota hi => cases hi
      | piDom => exact ⟨_, B', rfl⟩
      | piBody => exact ⟨A', _, rfl⟩

/-- Any term reachable in multi-step `CICRed` from `mkEq T x y` has the form `mkEq T' x' y'`. -/
theorem reflTransGen_cicRed_mkEq {allowDelta : Bool} {env : CoqEnv} {T x y P : CoqTerm}
    (h : Relation.ReflTransGen (CICRed allowDelta env) (mkEq T x y) P) :
    ∃ T' x' y', P = mkEq T' x' y' := by
  induction h with
  | refl => exact ⟨T, x, y, rfl⟩
  | @tail b d _ hbd ih =>
    rcases ih with ⟨T', x', y', rfl⟩
    have hstep := (hbd.elim CICParRed.of_betaStep CICParRed.of_compatClosure)
    rcases cicParRed_app3_const_inv (fun _ hd ↦ by cases hd)
        (by rintro ⟨⟩) (by rintro ⟨⟩) hstep with
      ⟨T'', x'', y'', hd, _⟩
    exact ⟨T'', x'', y'', hd⟩

/-- Any term reachable in multi-step `CICRed` from `mkAnd p q` has the form `mkAnd p' q'`. -/
theorem reflTransGen_cicRed_mkAnd {allowDelta : Bool} {env : CoqEnv} {p q P : CoqTerm}
    (h : Relation.ReflTransGen (CICRed allowDelta env) (mkAnd p q) P) :
    ∃ p' q', P = mkAnd p' q' := by
  induction h with
  | refl => exact ⟨p, q, rfl⟩
  | @tail b d _ hbd ih =>
    rcases ih with ⟨p', q', rfl⟩
    have hstep := (hbd.elim CICParRed.of_betaStep CICParRed.of_compatClosure)
    rcases cicParRed_app2_const_inv (fun _ hd ↦ by cases hd) hstep with
      ⟨p'', q'', hd, _⟩
    exact ⟨p'', q'', hd⟩

/-- Any term reachable in multi-step `CICRed` from `mkOr p q` has the form `mkOr p' q'`. -/
theorem reflTransGen_cicRed_mkOr {allowDelta : Bool} {env : CoqEnv} {p q P : CoqTerm}
    (h : Relation.ReflTransGen (CICRed allowDelta env) (mkOr p q) P) :
    ∃ p' q', P = mkOr p' q' := by
  induction h with
  | refl => exact ⟨p, q, rfl⟩
  | @tail b d _ hbd ih =>
    rcases ih with ⟨p', q', rfl⟩
    have hstep := (hbd.elim CICParRed.of_betaStep CICParRed.of_compatClosure)
    rcases cicParRed_app2_const_inv (fun _ hd ↦ by cases hd) hstep with
      ⟨p'', q'', hd, _⟩
    exact ⟨p'', q'', hd⟩

/-- A non-$\delta$-reducible constant is in `CICRed` normal form. -/
theorem isNormalForm_cicRed_const {allowDelta : Bool} {env : CoqEnv} {c : CoqConst}
    (hnd : ∀ body, ¬ DeltaDef env c body) :
    Relation.IsNormalForm (CICRed allowDelta env) (.const c) := by
  intro N h
  rcases h with hb | hc
  · cases hb
  · cases hc with
    | step hs =>
      cases hs with
      | iota hi => cases hi
      | delta _ hd => exact hnd _ hd

private theorem isNormalForm_cicRed_const_app2 {allowDelta : Bool} {env : CoqEnv}
    {c : CoqConst} (hnd : ∀ body, allowDelta = true → ¬ DeltaDef env c body)
    {A B : CoqTerm}
    (hA : Relation.IsNormalForm (CICRed allowDelta env) A)
    (hB : Relation.IsNormalForm (CICRed allowDelta env) B) :
    Relation.IsNormalForm (CICRed allowDelta env) (.app (.app (.const c) A) B) := by
  intro N h
  rcases h with hb | hc
  · cases hb with
    | appLeft hb₁ =>
      cases hb₁ with
      | appLeft hb₂ => cases hb₂
      | appRight hb₂ => exact hA _ (Or.inl hb₂)
    | appRight hb₁ => exact hB _ (Or.inl hb₁)
  · cases hc with
    | step hs => cases hs with | iota hi => cases hi
    | appLeft hc₁ =>
      cases hc₁ with
      | step hs => cases hs with | iota hi => cases hi
      | appLeft hc₂ =>
        cases hc₂ with
        | step hs =>
          cases hs with
          | iota hi => cases hi
          | delta ha hd => exact hnd _ ha hd
      | appRight hc₂ => exact hA _ (Or.inr hc₂)
    | appRight hc₁ => exact hB _ (Or.inr hc₁)

/-- `mkIff A B` is in `BetaIota` (`allowDelta = false`) normal form whenever `A` and `B` are. -/
theorem isNormalForm_betaIota_mkIff {A B : CoqTerm}
    (hA : Relation.IsNormalForm (CICRed false emptyCoqEnv) A)
    (hB : Relation.IsNormalForm (CICRed false emptyCoqEnv) B) :
    Relation.IsNormalForm (CICRed false emptyCoqEnv) (mkIff A B) :=
  isNormalForm_cicRed_const_app2 (fun _ ha _ ↦ by cases ha) hA hB

/-- `mkOr A B` is in `CICRed` normal form whenever `A` and `B` are. -/
theorem isNormalForm_cicRed_mkOr {allowDelta : Bool} {env : CoqEnv} {A B : CoqTerm}
    (hA : Relation.IsNormalForm (CICRed allowDelta env) A)
    (hB : Relation.IsNormalForm (CICRed allowDelta env) B) :
    Relation.IsNormalForm (CICRed allowDelta env) (mkOr A B) :=
  isNormalForm_cicRed_const_app2 (fun _ _ hd ↦ by cases hd) hA hB

/-- `mkEq T x y` is in `CICRed` normal form whenever `T`, `x`, and `y` are. -/
theorem isNormalForm_cicRed_mkEq {allowDelta : Bool} {env : CoqEnv} {T x y : CoqTerm}
    (hT : Relation.IsNormalForm (CICRed allowDelta env) T)
    (hx : Relation.IsNormalForm (CICRed allowDelta env) x)
    (hy : Relation.IsNormalForm (CICRed allowDelta env) y) :
    Relation.IsNormalForm (CICRed allowDelta env) (mkEq T x y) := by
  intro N h
  rcases h with hb | hc
  · cases hb with
    | appLeft hb₁ =>
      cases hb₁ with
      | appLeft hb₂ =>
        cases hb₂ with
        | appLeft hb₃ => cases hb₃
        | appRight hb₃ => exact hT _ (Or.inl hb₃)
      | appRight hb₂ => exact hx _ (Or.inl hb₂)
    | appRight hb₁ => exact hy _ (Or.inl hb₁)
  · cases hc with
    | step hs => cases hs with | iota hi => cases hi
    | appLeft hc₁ =>
      cases hc₁ with
      | step hs => cases hs with | iota hi => cases hi
      | appLeft hc₂ =>
        cases hc₂ with
        | step hs => cases hs with | iota hi => cases hi
        | appLeft hc₃ =>
          cases hc₃ with
          | step hs =>
            cases hs with
            | iota hi => cases hi
            | delta _ hd => cases hd
        | appRight hc₃ => exact hT _ (Or.inr hc₃)
      | appRight hc₂ => exact hx _ (Or.inr hc₂)
    | appRight hc₁ => exact hy _ (Or.inr hc₁)

/-- `.pi A B` is in `CICRed` normal form whenever `A` and `B` are. -/
theorem isNormalForm_cicRed_pi {allowDelta : Bool} {env : CoqEnv} {A B : CoqTerm}
    (hA : Relation.IsNormalForm (CICRed allowDelta env) A)
    (hB : Relation.IsNormalForm (CICRed allowDelta env) B) :
    Relation.IsNormalForm (CICRed allowDelta env) (.pi A B) := by
  intro N h
  rcases h with hb | hc
  · cases hb with
    | piDom hb₁ => exact hA _ (Or.inl hb₁)
    | piBody hb₁ => exact hB _ (Or.inl hb₁)
  · cases hc with
    | step hs => cases hs with | iota hi => cases hi
    | piDom hc₁ => exact hA _ (Or.inr hc₁)
    | piBody hc₁ => exact hB _ (Or.inr hc₁)

/-- `mkAnd A B` is in `CICRed` normal form whenever `A` and `B` are. -/
theorem isNormalForm_cicRed_mkAnd {allowDelta : Bool} {env : CoqEnv} {A B : CoqTerm}
    (hA : Relation.IsNormalForm (CICRed allowDelta env) A)
    (hB : Relation.IsNormalForm (CICRed allowDelta env) B) :
    Relation.IsNormalForm (CICRed allowDelta env) (mkAnd A B) :=
  isNormalForm_cicRed_const_app2 (fun _ _ hd ↦ by cases hd) hA hB

/-- `.app (.const (.userConst s)) X` is in `CICRed` normal form whenever `s` has no $\delta$-rule
and `X` is in normal form. -/
theorem isNormalForm_cicRed_app_userConst {allowDelta : Bool} {env : CoqEnv} {s : String}
    (hnd : ∀ body, ¬ DeltaDef env (.userConst s) body) {X : CoqTerm}
    (hX : Relation.IsNormalForm (CICRed allowDelta env) X) :
    Relation.IsNormalForm (CICRed allowDelta env) (.app (.const (.userConst s)) X) := by
  intro N h
  rcases h with hb | hc
  · cases hb with
    | appLeft hb₁ => cases hb₁
    | appRight hb₁ => exact hX _ (Or.inl hb₁)
  · cases hc with
    | step hs => cases hs with | iota hi => cases hi
    | appLeft hc₁ =>
      cases hc₁ with
      | step hs =>
        cases hs with
        | iota hi => cases hi
        | delta _ hd => exact hnd _ hd
    | appRight hc₁ => exact hX _ (Or.inr hc₁)

/-- `.sort s` is in `CICRed` normal form. -/
theorem isNormalForm_cicRed_sort (allowDelta : Bool) (env : CoqEnv) (s : CoqSort) :
    Relation.IsNormalForm (CICRed allowDelta env) (.sort s) := by
  intro N (h : CICRed allowDelta env (.sort s) N)
  rcases h with hb | hc
  · cases hb
  · cases hc with
    | step hs => cases hs with | iota hi => cases hi

/-- Under `CICConv env M N`, if `M` is in normal form then `N` reduces to `M`. -/
theorem CICConv.reflTransGen_of_isNormalForm_left {env : CoqEnv} {M N : CoqTerm}
    (h : CICConv env M N) (hM : Relation.IsNormalForm (CICRed true env) M) :
    Relation.ReflTransGen (CICRed true env) N M := by
  have hcr : Relation.IsChurchRosser (CICRed true env) :=
    Relation.isChurchRosser_iff_isConfluent.mpr (cicRed_isConfluent true env)
  rcases hcr _ _ h with ⟨P, hMP, hNP⟩
  rcases Relation.ReflTransGen.cases_head hMP with rfl | ⟨_, hstep, _⟩
  · exact hNP
  · exact False.elim (hM _ hstep)

/-- Under `BetaIotaConv M N`, if `M` is in normal form then `N` reduces to `M`. -/
theorem BetaIotaConv.reflTransGen_of_isNormalForm_left {M N : CoqTerm}
    (h : BetaIotaConv M N) (hM : Relation.IsNormalForm (CICRed false emptyCoqEnv) M) :
    Relation.ReflTransGen (CICRed false emptyCoqEnv) N M := by
  have hcr : Relation.IsChurchRosser (CICRed false emptyCoqEnv) :=
    Relation.isChurchRosser_iff_isConfluent.mpr (cicRed_isConfluent false emptyCoqEnv)
  rcases hcr _ _ h with ⟨P, hMP, hNP⟩
  rcases Relation.ReflTransGen.cases_head hMP with rfl | ⟨_, hstep, _⟩
  · exact hNP
  · exact False.elim (hM _ hstep)

private theorem reflTransGen_cicRed_mkAnd_aux {allowDelta : Bool} {env : CoqEnv}
    {p₁ q₁ P : CoqTerm}
    (h : Relation.ReflTransGen (CICRed allowDelta env) (mkAnd p₁ q₁) P) :
    ∃ p' q', P = mkAnd p' q' ∧
      Relation.ReflTransGen (CICRed allowDelta env) p₁ p' ∧
      Relation.ReflTransGen (CICRed allowDelta env) q₁ q' := by
  induction h with
  | refl => exact ⟨p₁, q₁, rfl, .refl, .refl⟩
  | @tail b d _ hbd ih =>
    rcases ih with ⟨p', q', rfl, hp, hq⟩
    have hstep := hbd.elim CICParRed.of_betaStep CICParRed.of_compatClosure
    rcases cicParRed_app2_const_inv (fun _ hd ↦ by cases hd) hstep with
      ⟨p'', q'', rfl, hpp, hqq⟩
    exact ⟨p'', q'', rfl, hp.trans hpp.reflTransGen_cicRed, hq.trans hqq.reflTransGen_cicRed⟩

/-- Subterm projection for multi-step `CICRed` between `mkAnd` expressions. -/
theorem reflTransGen_cicRed_mkAnd_inj {allowDelta : Bool} {env : CoqEnv}
    {p₁ p₂ q₁ q₂ : CoqTerm}
    (h : Relation.ReflTransGen (CICRed allowDelta env) (mkAnd p₁ q₁) (mkAnd p₂ q₂)) :
    Relation.ReflTransGen (CICRed allowDelta env) p₁ p₂ ∧
      Relation.ReflTransGen (CICRed allowDelta env) q₁ q₂ := by
  rcases reflTransGen_cicRed_mkAnd_aux h with ⟨p', q', heq, hp, hq⟩
  injection heq with h1 hqeq
  injection h1 with _ hpeq
  subst hpeq hqeq
  exact ⟨hp, hq⟩

private theorem reflTransGen_cicRed_mkOr_aux {allowDelta : Bool} {env : CoqEnv}
    {p₁ q₁ P : CoqTerm}
    (h : Relation.ReflTransGen (CICRed allowDelta env) (mkOr p₁ q₁) P) :
    ∃ p' q', P = mkOr p' q' ∧
      Relation.ReflTransGen (CICRed allowDelta env) p₁ p' ∧
      Relation.ReflTransGen (CICRed allowDelta env) q₁ q' := by
  induction h with
  | refl => exact ⟨p₁, q₁, rfl, .refl, .refl⟩
  | @tail b d _ hbd ih =>
    rcases ih with ⟨p', q', rfl, hp, hq⟩
    have hstep := hbd.elim CICParRed.of_betaStep CICParRed.of_compatClosure
    rcases cicParRed_app2_const_inv (fun _ hd ↦ by cases hd) hstep with
      ⟨p'', q'', rfl, hpp, hqq⟩
    exact ⟨p'', q'', rfl, hp.trans hpp.reflTransGen_cicRed, hq.trans hqq.reflTransGen_cicRed⟩

/-- Subterm projection for multi-step `CICRed` between `mkOr` expressions. -/
theorem reflTransGen_cicRed_mkOr_inj {allowDelta : Bool} {env : CoqEnv}
    {p₁ p₂ q₁ q₂ : CoqTerm}
    (h : Relation.ReflTransGen (CICRed allowDelta env) (mkOr p₁ q₁) (mkOr p₂ q₂)) :
    Relation.ReflTransGen (CICRed allowDelta env) p₁ p₂ ∧
      Relation.ReflTransGen (CICRed allowDelta env) q₁ q₂ := by
  rcases reflTransGen_cicRed_mkOr_aux h with ⟨p', q', heq, hp, hq⟩
  injection heq with h1 hqeq
  injection h1 with _ hpeq
  subst hpeq hqeq
  exact ⟨hp, hq⟩

end Papers.arxiv_2411_01188
