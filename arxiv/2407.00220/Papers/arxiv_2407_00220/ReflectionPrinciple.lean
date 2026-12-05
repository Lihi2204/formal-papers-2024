module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Eberl, "A Reflection Principle for
   Potential Infinite Models of Type Theory", arXiv:2407.00220 (v1),
   https://arxiv.org/abs/2407.00220. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00220.ExampleLimits
public import Papers.arxiv_2407_00220.TypeInterpretation

/-!
# Limit Term Evaluation, the Reflection Principle, and Concrete Models

This module formalizes Section 3.3 and the concrete natural-number and
Boolean models of Section 3.2 of Matthias Eberl, *A Reflection Principle for
Potential Infinite Models of Type Theory* (`arXiv:2407.00220v1`), proving the reflection principle
relating limit and stage evaluations (including Boolean truth reflection), unconditional stage
coherence and derivation independence modulo `≍`, and concrete intended-domain instantiations over
`ℕ+` (`PNat`).

## Main declarations

- `LimEnv`, `LimEnv.getAt`, `EnvPmap`, `embStageEnv`, `envPmap_embStageEnv`, `HasLimValue`,
  `HasLimValue.unique`, `interpPair`, `mainthm`, `HasLimValue.bool_eq`,
  `HasLimValue.exists_lam_of_mem_filter`: `Γ`-environments in `M.lim`, verified limit evaluation
  into `[⟦ρ⟧ →_D ⟦σ⟧]`, existence under `D`-many abstraction state judgements, and the reflection
  principle (and Boolean truth coincidence) on `M.lim`.
- `RawLim`, `RawPmap`, `rawEmb`, `rawProj`, `RawPmap_of_RawPmap`, `pmap_rawEmb`, `pmap_rawProj`,
  `raw_embpmaplem_pos`, `raw_embpmaplem_neg`, `RawEnv`, `RawEnvPmap`, `rawEmbStageEnv`,
  `rawEnvPmap_rawEmbStageEnv`, `evalRawLim`, `mainthm_raw`, `mainthm_bool`, `appcor1`,
  `evalState_consistent`: total type-structure evaluation, Boolean truth reflection, and
  unconditional stage coherence and derivation independence modulo `≍`.
- `lexPotentialFilter`, `lexPotentialFilter_conditionD`, `natBoolLexInterpretation`,
  `natBoolLex_id_existsUnique_hasLimValue`, `natBoolLex_id_mainthm`, `natPredApp_bool_reflection`,
  `natBoolAtTopInterpretation`, `natBoolAtTop_id_not_hasLimValue`: lexicographic product stage
  filters, concrete `nat`/`prop` models over `ℕ+`, verified reflection on `() ⊢ λ x₀ : nat. x₀` and
  on `(x₀ : nat, p₁ : nat → prop) ⊢ p₁ x₀ : prop` (jointly exercising `(Var+)`, `(Var-)`, `(App)`,
  and Boolean truth reflection), and the filter counterexample under `(Filter)` and `(D)` alone.

## Source correspondence

- Section 3.2 unlabelled natural-number example (lines 781–783): `lexPotentialFilter`,
  `lexPotentialFilter_conditionD`, `natBoolLexInterpretation`.
- Section 3.3, unlabelled limit-evaluation definition (lines 805–812):
  `LimEnv`, `HasLimValue`, `HasLimValue.unique`, `HasLimValue.exists_lam_of_mem_filter`, `RawLim`,
  `RawEnv`, `evalRawLim`.
- Definition `\label{factlimtermdef}`: `EnvPmap`, `interpPair`, `interpPair_eq`, `interpPair_pmap`.
- Theorem `\label{mainthm}` and Boolean truth-value remark (lines 834–853): `mainthm`,
  `HasLimValue.bool_eq`, `mainthm_raw`, `mainthm_bool`, `natBoolLex_id_mainthm`,
  `natPredApp_bool_reflection`.
- Corollary `\label{appcor1}` and derivation-independence remark (lines 854–863): `embStageEnv`,
  `envPmap_embStageEnv`, `rawEmbStageEnv`, `rawEnvPmap_rawEmbStageEnv`, `appcor1`,
  `evalState_consistent`.

## Formalization Notes

In the unlabelled Definition of Section 3.3 (lines 805–812 of `ReflPotInf.tex`,
`arXiv:2407.00220v1`), limit term evaluation defines `⟦λ x_n : ρ. r⟧_A (B) := ⟦r⟧_{A.B}` and states
that `⟦r⟧_A ∈ ⟦ρ⟧`, where `⟦ρ → σ⟧ = [⟦ρ⟧ →_D ⟦σ⟧]` consists of functions defined on
`D(I_ρ × I_σ)`-many stages. Under Condition `(Filter)` and Condition `(D)` alone — prior to the
specific stage-filter construction `D_Γ` deferred to subsequent work on p. 12, line 756 — the
function `B ↦ ⟦r⟧_{A.B}` need not have `D(I_ρ × I_σ)`-many defined stages even for closed
core-fragment terms, as shown by `natBoolAtTop_id_not_hasLimValue` below (and in
`ErrataCounterexample.lean`) for `λ x₀ : nat. x₀` under `atTopPotentialFilter`. Accordingly, limit
evaluation is formalized both directly in `M.lim ρ` via `HasLimValue` (proving `mainthm`,
`HasLimValue.bool_eq`, and `HasLimValue.exists_lam_of_mem_filter`, and instantiated on
`natBoolLexInterpretation` via `lexPotentialFilter`) and totally in the full type structure `RawLim`
via `evalRawLim` (yielding `mainthm_raw`, `mainthm_bool`, `appcor1`, and `evalState_consistent`
unconditionally for every `TypeInterpretation`).
-/

@[expose] public section

namespace Papers.arxiv_2407_00220

universe u v w

/-! ### Verified Limit Evaluation on `M.lim` and Theorem `\label{mainthm}` -/

section VerifiedLimitEvaluation

variable {Base : Type u} {boolTy : Base} (M : TypeInterpretation.{u, v, w} Base boolTy)

/-- Limit `Γ`-environment carrier `⟦Γ⟧ = ⟦ρ₀⟧ × … × ⟦ρ_{n-1}⟧` with components in `M.lim`. -/
@[reducible]
noncomputable def LimEnv : Ctx Base → Type w
  | .nil => PUnit.{w + 1}
  | .snoc Γ ρ => LimEnv Γ × (M.lim ρ).carrier

/-- Variable lookup `A_k : (M.lim (Γ.getAt k hk)).carrier` in `LimEnv M Γ`. -/
noncomputable def LimEnv.getAt :
    {Γ : Ctx Base} → LimEnv M Γ → (k : ℕ) → (hk : k < Γ.length) →
      (M.lim (Γ.getAt k hk)).carrier
  | .nil, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | .snoc Γ ρ, A, k, hk =>
    if hlt : k < Γ.length then
      cast (by rw [Ctx.getAt_snoc_lt Γ ρ hlt hk]) (LimEnv.getAt A.1 k hlt)
    else
      cast (by
        have heq : k = Γ.length := Nat.le_antisymm (Nat.lt_succ_iff.mp hk) (Nat.not_lt.mp hlt)
        subst heq; rw [Ctx.getAt_snoc_eq Γ ρ hk]) A.2

theorem LimEnv.getAt_snoc_eq_heq {Γ : Ctx Base} {ρ : Ty Base}
    (A : LimEnv M (Γ.snoc ρ)) (hk : Γ.length < (Γ.snoc ρ).length) :
    LimEnv.getAt M A Γ.length hk ≍ A.2 := by
  dsimp only [LimEnv.getAt]; rw [dite_eq_right (Nat.lt_irrefl Γ.length)]; exact cast_heq _ A.2

@[simp]
theorem LimEnv.getAt_snoc_nil {ρ : Ty Base} (A : LimEnv M (Ctx.snoc .nil ρ))
    (hk : 0 < (Ctx.snoc .nil ρ).length) :
    LimEnv.getAt M A 0 hk = A.2 :=
  eq_of_heq (LimEnv.getAt_snoc_eq_heq M (Γ := .nil) A hk)

theorem LimEnv.getAt_snoc_lt_heq {Γ : Ctx Base} {ρ : Ty Base}
    (A : LimEnv M (Γ.snoc ρ)) {k : ℕ} (hlt : k < Γ.length) (hk : k < (Γ.snoc ρ).length) :
    LimEnv.getAt M A k hk ≍ LimEnv.getAt M A.1 k hlt := by
  dsimp only [LimEnv.getAt]; rw [dite_eq_left hlt]; exact cast_heq _ _

private theorem limPmap_of_heq {ρ₁ ρ₂ : Ty Base} (hρ : ρ₁ = ρ₂)
    {X₁ : (M.lim ρ₁).carrier} {X₂ : (M.lim ρ₂).carrier} (hX : X₁ ≍ X₂)
    {i₁ : TyIdx M.baseIdx ρ₁} {i₂ : TyIdx M.baseIdx ρ₂} (hi : i₁ ≍ i₂)
    {x₁ : (M.sys ρ₁).carrier i₁} {x₂ : (M.sys ρ₂).carrier i₂} (hx : x₁ ≍ x₂)
    (h : (M.lim ρ₂).pmap X₂ i₂ x₂) :
    (M.lim ρ₁).pmap X₁ i₁ x₁ := by
  subst hρ; cases hX; cases hi; cases hx; exact h

/-- Component-wise predecessor relation `A ↦ a` between `LimEnv M Γ` and `StageEnv M Γ C`. -/
def EnvPmap :
    {Γ : Ctx Base} → (C : CtxIdx M.baseIdx Γ) → LimEnv M Γ → StageEnv M Γ C → Prop
  | .nil, _, _, _ => True
  | .snoc _ ρ, C, A, a => EnvPmap C.1 A.1 a.1 ∧ (M.lim ρ).pmap A.2 C.2 a.2

/-- Coordinate lookup preserves `EnvPmap`. -/
theorem EnvPmap.getAt {Γ : Ctx Base} {C : CtxIdx M.baseIdx Γ} {A : LimEnv M Γ}
    {a : StageEnv M Γ C} (h : EnvPmap M C A a) (k : ℕ) (hk : k < Γ.length) :
    (M.lim (Γ.getAt k hk)).pmap (LimEnv.getAt M A k hk) (C.getAt k hk)
      (StageEnv.getAt M a k hk) := by
  induction Γ with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | snoc Γ ρ ih =>
    by_cases hlt : k < Γ.length
    · exact limPmap_of_heq M (Ctx.getAt_snoc_lt Γ ρ hlt hk) (LimEnv.getAt_snoc_lt_heq M A hlt hk)
        (CtxIdx.getAt_snoc_lt_heq Γ ρ C hlt hk) (StageEnv.getAt_snoc_lt_heq M a hlt hk)
        (ih h.1 hlt)
    · have heq : k = Γ.length := Nat.le_antisymm (Nat.lt_succ_iff.mp hk) (Nat.not_lt.mp hlt)
      subst heq
      exact limPmap_of_heq M (Ctx.getAt_snoc_eq Γ ρ hk) (LimEnv.getAt_snoc_eq_heq M A hk)
        (CtxIdx.getAt_snoc_eq_heq Γ ρ C hk) (StageEnv.getAt_snoc_eq_heq M a hk) h.2

/-- Component-wise stage-to-limit environment embedding `Emb_C(a) : LimEnv M Γ`. -/
noncomputable def embStageEnv :
    {Γ : Ctx Base} → {C : CtxIdx M.baseIdx Γ} → StageEnv M Γ C → LimEnv M Γ
  | .nil, _, _ => PUnit.unit
  | .snoc _ ρ, C, a => (embStageEnv a.1, (M.lim ρ).Emb C.2 a.2)

/-- Every embedded `C`-environment `embStageEnv M a` has `a` as a predecessor (`Emb_C(a) ↦ a`). -/
theorem envPmap_embStageEnv {Γ : Ctx Base} {C : CtxIdx M.baseIdx Γ} (a : StageEnv M Γ C) :
    EnvPmap M C (embStageEnv M a) a := by
  induction Γ with
  | nil => exact trivial
  | snoc _ ρ ih =>
    exact ⟨ih a.1, (M.lim ρ).pmap_Emb (le_refl C.2) ((M.sys ρ).pmap_refl C.2 a.2)⟩

/-- Verified limit evaluation relation `HasLimValue M d A V` asserting that `d : r :^Γ ρ` in limit
environment `A` evaluates to `V : (M.lim ρ).carrier` inside `[⟦ρ⟧ →_D ⟦σ⟧]`. -/
inductive HasLimValue :
    ∀ {Γ : Ctx Base} {r : Term Base} {ρ : Ty Base},
      HasType Γ r ρ → LimEnv M Γ → (M.lim ρ).carrier → Prop where
  /-- Variable evaluation: `x_k` evaluates to `A_k`. -/
  | var {Γ : Ctx Base} {k : ℕ} (hk : k < Γ.length) (A : LimEnv M Γ) :
      HasLimValue (.var hk) A (LimEnv.getAt M A k hk)
  /-- Application evaluation: from `r ⇓ F` and `s ⇓ B` infer `r s ⇓ F.1 B`. -/
  | app {Γ : Ctx Base} {r s : Term Base} {ρ σ : Ty Base}
      {d_r : HasType Γ r (.arr ρ σ)} {d_s : HasType Γ s ρ}
      {A : LimEnv M Γ} {F : (M.lim (.arr ρ σ)).carrier} {B : (M.lim ρ).carrier} :
      HasLimValue d_r A F → HasLimValue d_s A B → HasLimValue (.app d_r d_s) A (F.1 B)
  /-- Abstraction evaluation: `λ x_{|Γ|} : ρ. r ⇓ F` when `r` in `(A, B)` evaluates to `F.1 B`. -/
  | lam {Γ : Ctx Base} {r : Term Base} {ρ σ : Ty Base}
      {d_body : HasType (Γ.snoc ρ) r σ}
      {A : LimEnv M Γ} {F : (M.lim (.arr ρ σ)).carrier} :
      (∀ B : (M.lim ρ).carrier, HasLimValue d_body (A, B) (F.1 B)) →
      HasLimValue (.lam d_body) A F

/-- Uniqueness of verified limit values in `(M.lim ρ).carrier`. -/
theorem HasLimValue.unique {M : TypeInterpretation.{u, v, w} Base boolTy}
    {Γ : Ctx Base} {r : Term Base} {ρ : Ty Base} {d : HasType Γ r ρ}
    {A : LimEnv M Γ} {V₁ V₂ : (M.lim ρ).carrier}
    (h₁ : HasLimValue M d A V₁) (h₂ : HasLimValue M d A V₂) : V₁ = V₂ := by
  induction d with
  | var _ => cases h₁; cases h₂; rfl
  | app _ _ ih_r ih_s =>
    cases h₁ with
    | app hr₁ hs₁ =>
      cases h₂ with
      | app hr₂ hs₂ => rw [ih_r hr₁ hr₂, ih_s hs₁ hs₂]
  | lam _ ih_body =>
    cases h₁ with
    | lam hb₁ =>
      cases h₂ with
      | lam hb₂ => exact DFun.ext fun B ↦ ih_body (hb₁ B) (hb₂ B)

/-- Combined limit-and-stage interpretation pair `(⟦r⟧_A, ⟦r⟧_{a : C}^i) ∈ ⟦ρ⟧ × ⟦ρ⟧_i`. -/
noncomputable def interpPair {Γ : Ctx Base} {C : CtxIdx M.baseIdx Γ} {r : Term Base}
    {ρ : Ty Base} {d_ty : HasType Γ r ρ} {i : TyIdx M.baseIdx ρ}
    (d_st : HasState boolTy M.baseIdx C r ρ d_ty i) {A : LimEnv M Γ}
    (hex : ∃ V, HasLimValue M d_ty A V) (a : StageEnv M Γ C) :
    (M.lim ρ).carrier × (M.sys ρ).carrier i :=
  (hex.choose, evalState M d_st a)

theorem interpPair_eq {Γ : Ctx Base} {C : CtxIdx M.baseIdx Γ} {r : Term Base}
    {ρ : Ty Base} {d_ty : HasType Γ r ρ} {i : TyIdx M.baseIdx ρ}
    (d_st : HasState boolTy M.baseIdx C r ρ d_ty i) {A : LimEnv M Γ}
    {V : (M.lim ρ).carrier} (hV : HasLimValue M d_ty A V) (a : StageEnv M Γ C) :
    interpPair M d_st ⟨V, hV⟩ a = (V, evalState M d_st a) :=
  Prod.ext ((Exists.choose_spec ⟨V, hV⟩).unique hV) rfl

@[simp]
theorem interpPair_snd {Γ : Ctx Base} {C : CtxIdx M.baseIdx Γ} {r : Term Base}
    {ρ : Ty Base} {d_ty : HasType Γ r ρ} {i : TyIdx M.baseIdx ρ}
    (d_st : HasState boolTy M.baseIdx C r ρ d_ty i) {A : LimEnv M Γ}
    (hex : ∃ V, HasLimValue M d_ty A V) (a : StageEnv M Γ C) :
    (interpPair M d_st hex a).2 = evalState M d_st a :=
  rfl

/-- Reflection Principle on `M.lim`: if `d_ty : r :^Γ ρ` has limit value `V` in `A`,
`d_st : r :_C^i` is a state derivation, and `A ↦ a`, then `V ↦ ⟦r⟧_{a : C}^i`. -/
theorem mainthm {Γ : Ctx Base} {C : CtxIdx M.baseIdx Γ} {r : Term Base} {ρ : Ty Base}
    {d_ty : HasType Γ r ρ} {i : TyIdx M.baseIdx ρ} {A : LimEnv M Γ}
    {V : (M.lim ρ).carrier} {a : StageEnv M Γ C}
    (hV : HasLimValue M d_ty A V)
    (d_st : HasState boolTy M.baseIdx C r ρ d_ty i)
    (hEnv : EnvPmap M C A a) :
    (M.lim ρ).pmap V i (evalState M d_st a) := by
  induction d_st with
  | var_pos hk hpos hle =>
    cases hV
    exact (embpmaplem_pos M hpos).2 hle (hEnv.getAt M _ hk)
  | var_neg hk hneg hle =>
    cases hV
    exact (embpmaplem_neg M hneg).2 hle (hEnv.getAt M _ hk)
  | app _ _ ih_r ih_s =>
    cases hV with
    | app hV_r hV_s => exact ih_r hV_r hEnv _ _ (ih_s hV_s hEnv)
  | lam _ ih_body =>
    cases hV with
    | lam hV_body => exact fun B b hBb ↦ ih_body (a := (a, b)) (hV_body B) ⟨hEnv, hBb⟩

/-- Boolean Truth Reflection on `M.lim`: for any proposition-typed term `d_ty : r :^Γ prop` with
verified limit value `V`, state derivation `d_st : r :_C^i`, and `A ↦ a`, the Boolean truth value
in the limit coincides with the Boolean truth value at stage `i`. -/
theorem HasLimValue.bool_eq {M : TypeInterpretation.{u, v, w} Base boolTy}
    {Γ : Ctx Base} {C : CtxIdx M.baseIdx Γ} {r : Term Base}
    {d_ty : HasType Γ r (.base boolTy)} {i : M.baseIdx boolTy}
    {A : LimEnv M Γ} {V : (M.lim (.base boolTy)).carrier} {a : StageEnv M Γ C}
    (hV : HasLimValue M d_ty A V)
    (d_st : HasState boolTy M.baseIdx C r (.base boolTy) d_ty i)
    (hEnv : EnvPmap M C A a) :
    M.boolLimEquiv V = M.boolStageEquiv i (evalState M d_st a) :=
  (M.boolLim_pmap_iff V i (evalState M d_st a)).mp (mainthm M hV d_st hEnv)

/-- The components of `interpPair M d_st hex a` satisfy `(M.lim ρ).pmap` whenever `A ↦ a`. -/
theorem interpPair_pmap {Γ : Ctx Base} {C : CtxIdx M.baseIdx Γ} {r : Term Base}
    {ρ : Ty Base} {d_ty : HasType Γ r ρ} {i : TyIdx M.baseIdx ρ}
    (d_st : HasState boolTy M.baseIdx C r ρ d_ty i) {A : LimEnv M Γ}
    (hex : ∃ V, HasLimValue M d_ty A V) {a : StageEnv M Γ C} (hEnv : EnvPmap M C A a) :
    (M.lim ρ).pmap (interpPair M d_st hex a).1 i (interpPair M d_st hex a).2 :=
  mainthm M hex.choose_spec d_st hEnv

/-- Existence of `HasLimValue` for `λ x_{|Γ|} : ρ. r` whenever `r` has a limit value in `(A, B)` for
every `B ∈ ⟦ρ⟧`, `A ↦ a` holds at `C`, and `C ∣ λ x_{|Γ|}^ρ r : p` holds for `M.filter (.arr ρ σ)`-
many stages `p` (p. 12, line 756). -/
theorem HasLimValue.exists_lam_of_mem_filter {M : TypeInterpretation.{u, v, w} Base boolTy}
    {Γ : Ctx Base} {C : CtxIdx M.baseIdx Γ} {r : Term Base} {ρ σ : Ty Base}
    {d_body : HasType (Γ.snoc ρ) r σ} {A : LimEnv M Γ} {a : StageEnv M Γ C}
    (hEnv : EnvPmap M C A a)
    (hbody : ∀ B : (M.lim ρ).carrier, ∃ W : (M.lim σ).carrier, HasLimValue M d_body (A, B) W)
    (hstates :
      {p : TyIdx M.baseIdx (.arr ρ σ) |
        Nonempty (HasState boolTy M.baseIdx C (.lam Γ.length ρ r) (.arr ρ σ) (.lam d_body) p)} ∈
      M.filter (.arr ρ σ)) :
    ∃ F : (M.lim (.arr ρ σ)).carrier, HasLimValue M (.lam d_body) A F := by
  classical
  let f : (M.lim ρ).carrier → (M.lim σ).carrier := fun B ↦ (hbody B).choose
  have hf : ∀ B : (M.lim ρ).carrier, HasLimValue M d_body (A, B) (f B) :=
    fun B ↦ (hbody B).choose_spec
  have hdef : funDefinedSet (M.lim ρ).toTarget (M.lim σ).toTarget f ∈ M.filter (.arr ρ σ) := by
    refine (M.filter (.arr ρ σ)).mem_of_superset hstates fun p ⟨d_lam⟩ ↦ ?_
    cases d_lam with
    | lam d_st_body =>
      refine mem_funDefinedSet_iff.mpr ⟨evalState M (.lam d_st_body) a, fun B b hBb ↦ ?_⟩
      have hEnv' : EnvPmap M (.snoc C _) (A, B) (a, b) := ⟨hEnv, hBb⟩
      exact mainthm M (hf B) d_st_body hEnv'
  exact ⟨⟨f, hdef⟩, .lam hf⟩

end VerifiedLimitEvaluation

/-! ### Total Type-Structure Evaluation (`RawLim`) and Unconditional Corollary `\label{appcor1}` -/

section RawTypeStructure

variable {Base : Type u} {boolTy : Base} (M : TypeInterpretation.{u, v, w} Base boolTy)

/-- Ambient full type-structure carrier `RawLim M ρ` (`RawLim ρ → RawLim σ` on arrows). -/
@[reducible]
def RawLim : Ty Base → Type w
  | .base ι => (M.baseLim ι).carrier
  | .arr ρ σ => RawLim ρ → RawLim σ

/-- Logical-relation predecessor relation `RawPmap M ρ` between `RawLim M ρ` and `M.sys ρ`. -/
def RawPmap : (ρ : Ty Base) → RawLim M ρ → ∀ i : TyIdx M.baseIdx ρ, (M.sys ρ).carrier i → Prop
  | .base ι, A, i, a => (M.baseLim ι).pmap A i a
  | .arr ρ σ, F, p, f_p =>
    ∀ (B : RawLim M ρ) (b : (M.sys ρ).carrier p.1),
      RawPmap ρ B p.1 b → RawPmap σ (F B) p.2 (f_p b)

/-- Coherent stage-transfer maps `(emb, proj)` between `M.sys ρ` and `RawLim M ρ`. -/
structure RawTransfer (ρ : Ty Base) where
  /-- Stage-to-`RawLim` embedding. -/
  emb : ∀ i : TyIdx M.baseIdx ρ, (M.sys ρ).carrier i → RawLim M ρ
  /-- `RawLim`-to-stage projection. -/
  proj : ∀ i : TyIdx M.baseIdx ρ, RawLim M ρ → (M.sys ρ).carrier i
  /-- `emb` identifies consistent stage elements. -/
  emb_consistent : ∀ {i : TyIdx M.baseIdx ρ} {a b : (M.sys ρ).carrier i},
    (M.sys ρ).Consistent a b → emb i a = emb i b
  /-- Predecessor coherence of `emb`. -/
  pmap_emb : ∀ {i' i : TyIdx M.baseIdx ρ} (h : i ≤ i')
    {a' : (M.sys ρ).carrier i'} {a : (M.sys ρ).carrier i},
    (M.sys ρ).pmap h a' a → RawPmap M ρ (emb i' a') i a
  /-- Predecessor coherence of `proj`. -/
  pmap_proj : ∀ {i' i : TyIdx M.baseIdx ρ} (h : i ≤ i')
    {A : RawLim M ρ} {a : (M.sys ρ).carrier i},
    RawPmap M ρ A i a → (M.sys ρ).pmap h (proj i' A) a

/-- Structural construction of `RawTransfer M ρ` across all simple types `ρ`. -/
def rawTransfer : (ρ : Ty Base) → RawTransfer M ρ
  | .base ι =>
    { emb := (M.baseLim ι).Emb
      proj := (M.baseLim ι).Proj
      emb_consistent := (M.baseLim ι).Emb_consistent
      pmap_emb := (M.baseLim ι).pmap_Emb
      pmap_proj := (M.baseLim ι).pmap_Proj }
  | .arr ρ σ =>
    let oρ := rawTransfer ρ
    let oσ := rawTransfer σ
    { emb := fun p f_p B ↦ oσ.emb p.2 (f_p (oρ.proj p.1 B))
      proj := fun p F ↦
        { toFun := fun a ↦ oσ.proj p.2 (F (oρ.emb p.1 a))
          map_consistent := fun hab ↦ (oρ.emb_consistent hab) ▸ (M.sys σ).consistent_refl _ }
      emb_consistent := fun {p f g} hfg ↦
        funext fun B ↦ oσ.emb_consistent <| (M.sys σ).consistent_of_pmap <|
          ((M.sys (.arr ρ σ)).consistent_self_iff_pmap f g).mp hfg _ _
            ((M.sys ρ).pmap_refl p.1 (oρ.proj p.1 B))
      pmap_emb := fun {_ _} h {_ _} hp _ _ hBb ↦
        oσ.pmap_emb h.2 (hp _ _ (oρ.pmap_proj h.1 hBb))
      pmap_proj := fun {_ _} h {_ _} hFf a' a ha ↦
        oσ.pmap_proj h.2 (hFf (oρ.emb _ a') a (oρ.pmap_emb h.1 ha)) }

/-- Stage-to-`RawLim` embedding `rawEmb M ρ i : (M.sys ρ).carrier i → RawLim M ρ`. -/
def rawEmb (ρ : Ty Base) (i : TyIdx M.baseIdx ρ) : (M.sys ρ).carrier i → RawLim M ρ :=
  (rawTransfer M ρ).emb i

/-- `RawLim`-to-stage projection `rawProj M ρ i : RawLim M ρ → (M.sys ρ).carrier i`. -/
def rawProj (ρ : Ty Base) (i : TyIdx M.baseIdx ρ) : RawLim M ρ → (M.sys ρ).carrier i :=
  (rawTransfer M ρ).proj i

/-- Coherence of `rawEmb` with `RawPmap`: `a' ↦ a` implies `rawEmb i' a' ↦ a`. -/
theorem pmap_rawEmb (ρ : Ty Base) {i' i : TyIdx M.baseIdx ρ} (h : i ≤ i')
    {a' : (M.sys ρ).carrier i'} {a : (M.sys ρ).carrier i} (hp : (M.sys ρ).pmap h a' a) :
    RawPmap M ρ (rawEmb M ρ i' a') i a :=
  (rawTransfer M ρ).pmap_emb h hp

/-- Coherence of `rawProj` with `RawPmap`: `A ↦ a` implies `rawProj i' A ↦ a` for `i ≤ i'`. -/
theorem pmap_rawProj (ρ : Ty Base) {i' i : TyIdx M.baseIdx ρ} (h : i ≤ i')
    {A : RawLim M ρ} {a : (M.sys ρ).carrier i} (hp : RawPmap M ρ A i a) :
    (M.sys ρ).pmap h (rawProj M ρ i' A) a :=
  (rawTransfer M ρ).pmap_proj h hp

/-- Predecessor coherence of `RawPmap` across comparable stages `i ≤ i'`. -/
theorem RawPmap_of_RawPmap :
    ∀ (ρ : Ty Base) {A : RawLim M ρ} {i' i : TyIdx M.baseIdx ρ} (h : i ≤ i')
      {a' : (M.sys ρ).carrier i'} {a : (M.sys ρ).carrier i},
      RawPmap M ρ A i' a' → RawPmap M ρ A i a → (M.sys ρ).pmap h a' a
  | .base ι, _, _, _, h, _, _, ha', ha => (M.baseLim ι).pmap_of_pmap h ha' ha
  | .arr ρ σ, _, p', _, h, _, _, hf', hf => fun a' a ha ↦
    let B : RawLim M ρ := rawEmb M ρ p'.1 a'
    have hb' := pmap_rawEmb M ρ (le_refl p'.1) ((M.sys ρ).pmap_refl p'.1 a')
    RawPmap_of_RawPmap σ h.2 (hf' B a' hb') (hf B a (pmap_rawEmb M ρ h.1 ha))

private theorem raw_embpmaplem_aux :
    ∀ ρ : Ty Base,
      (IsPos boolTy ρ →
        ∀ {i i' : TyIdx M.baseIdx ρ} (h : i ≤ i') {A : RawLim M ρ} {a_i : (M.sys ρ).carrier i},
          RawPmap M ρ A i a_i → RawPmap M ρ A i' ((M.sys ρ).emb.emb h a_i)) ∧
      (IsNeg boolTy ρ →
        ∀ {i i' : TyIdx M.baseIdx ρ} (h : i ≤ i') {A : RawLim M ρ} {a' : (M.sys ρ).carrier i'},
          RawPmap M ρ A i' a' → RawPmap M ρ A i ((M.sys ρ).proj.proj h a'))
  | .base _ =>
    ⟨fun hpos {_ _} h {_ _} hp ↦ (embpmaplem_pos M hpos).2 h hp,
     fun hneg {_ _} h {_ _} hp ↦ (embpmaplem_neg M hneg).2 h hp⟩
  | .arr ρ σ =>
    let ihρ := raw_embpmaplem_aux ρ
    let ihσ := raw_embpmaplem_aux σ
    ⟨fun hpos {_ _} h {_ _} hFf B b' hBb' ↦ by
       obtain ⟨hρ, hσ⟩ := (isPos_arr_iff boolTy ρ σ).mp hpos
       exact ihσ.1 hσ h.2 (hFf B _ (ihρ.2 hρ h.1 hBb')),
     fun hneg {_ _} h {_ _} hFf' B b hBb ↦ by
       obtain ⟨hρ, hσ⟩ := (isNeg_arr_iff boolTy ρ σ).mp hneg
       exact ihσ.2 hσ h.2 (hFf' B _ (ihρ.1 hρ h.1 hBb))⟩

/-- Positive polarity predecessor preservation on `RawLim`. -/
theorem raw_embpmaplem_pos {ρ : Ty Base} (hpos : IsPos boolTy ρ)
    {i i' : TyIdx M.baseIdx ρ} (h : i ≤ i') {A : RawLim M ρ} {a_i : (M.sys ρ).carrier i}
    (hp : RawPmap M ρ A i a_i) :
    RawPmap M ρ A i' ((M.sys ρ).emb.emb h a_i) :=
  (raw_embpmaplem_aux M ρ).1 hpos h hp

/-- Negative polarity predecessor preservation on `RawLim`. -/
theorem raw_embpmaplem_neg {ρ : Ty Base} (hneg : IsNeg boolTy ρ)
    {i i' : TyIdx M.baseIdx ρ} (h : i ≤ i') {A : RawLim M ρ} {a' : (M.sys ρ).carrier i'}
    (hp : RawPmap M ρ A i' a') :
    RawPmap M ρ A i ((M.sys ρ).proj.proj h a') :=
  (raw_embpmaplem_aux M ρ).2 hneg h hp

/-- Total `Γ`-environment carrier `RawEnv M Γ` over `RawLim M`. -/
@[reducible]
def RawEnv : Ctx Base → Type w
  | .nil => PUnit.{w + 1}
  | .snoc Γ ρ => RawEnv Γ × RawLim M ρ

/-- Coordinate lookup `A_k : RawLim M (Γ.getAt k hk)` in `RawEnv M Γ`. -/
def RawEnv.getAt :
    {Γ : Ctx Base} → RawEnv M Γ → (k : ℕ) → (hk : k < Γ.length) → RawLim M (Γ.getAt k hk)
  | .nil, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | .snoc Γ ρ, A, k, hk =>
    if hlt : k < Γ.length then
      cast (by rw [Ctx.getAt_snoc_lt Γ ρ hlt hk]) (RawEnv.getAt A.1 k hlt)
    else
      cast (by
        have heq : k = Γ.length := Nat.le_antisymm (Nat.lt_succ_iff.mp hk) (Nat.not_lt.mp hlt)
        subst heq; rw [Ctx.getAt_snoc_eq Γ ρ hk]) A.2

theorem RawEnv.getAt_snoc_eq_heq {Γ : Ctx Base} {ρ : Ty Base}
    (A : RawEnv M (Γ.snoc ρ)) (hk : Γ.length < (Γ.snoc ρ).length) :
    RawEnv.getAt M A Γ.length hk ≍ A.2 := by
  dsimp only [RawEnv.getAt]; rw [dite_eq_right (Nat.lt_irrefl Γ.length)]; exact cast_heq _ A.2

theorem RawEnv.getAt_snoc_lt_heq {Γ : Ctx Base} {ρ : Ty Base}
    (A : RawEnv M (Γ.snoc ρ)) {k : ℕ} (hlt : k < Γ.length) (hk : k < (Γ.snoc ρ).length) :
    RawEnv.getAt M A k hk ≍ RawEnv.getAt M A.1 k hlt := by
  dsimp only [RawEnv.getAt]; rw [dite_eq_left hlt]; exact cast_heq _ _

private theorem rawPmap_of_heq {ρ₁ ρ₂ : Ty Base} (hρ : ρ₁ = ρ₂)
    {X₁ : RawLim M ρ₁} {X₂ : RawLim M ρ₂} (hX : X₁ ≍ X₂)
    {i₁ : TyIdx M.baseIdx ρ₁} {i₂ : TyIdx M.baseIdx ρ₂} (hi : i₁ ≍ i₂)
    {x₁ : (M.sys ρ₁).carrier i₁} {x₂ : (M.sys ρ₂).carrier i₂} (hx : x₁ ≍ x₂)
    (h : RawPmap M ρ₂ X₂ i₂ x₂) :
    RawPmap M ρ₁ X₁ i₁ x₁ := by
  subst hρ; cases hX; cases hi; cases hx; exact h

/-- Component-wise predecessor relation `A ↦ a` between `RawEnv M Γ` and `StageEnv M Γ C`. -/
def RawEnvPmap :
    {Γ : Ctx Base} → (C : CtxIdx M.baseIdx Γ) → RawEnv M Γ → StageEnv M Γ C → Prop
  | .nil, _, _, _ => True
  | .snoc _ ρ, C, A, a => RawEnvPmap C.1 A.1 a.1 ∧ RawPmap M ρ A.2 C.2 a.2

/-- Coordinate lookup preserves `RawEnvPmap`. -/
theorem RawEnvPmap.getAt {Γ : Ctx Base} {C : CtxIdx M.baseIdx Γ} {A : RawEnv M Γ}
    {a : StageEnv M Γ C} (h : RawEnvPmap M C A a) (k : ℕ) (hk : k < Γ.length) :
    RawPmap M (Γ.getAt k hk) (RawEnv.getAt M A k hk) (C.getAt k hk)
      (StageEnv.getAt M a k hk) := by
  induction Γ with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | snoc Γ ρ ih =>
    by_cases hlt : k < Γ.length
    · exact rawPmap_of_heq M (Ctx.getAt_snoc_lt Γ ρ hlt hk) (RawEnv.getAt_snoc_lt_heq M A hlt hk)
        (CtxIdx.getAt_snoc_lt_heq Γ ρ C hlt hk) (StageEnv.getAt_snoc_lt_heq M a hlt hk)
        (ih h.1 hlt)
    · have heq : k = Γ.length := Nat.le_antisymm (Nat.lt_succ_iff.mp hk) (Nat.not_lt.mp hlt)
      subst heq
      exact rawPmap_of_heq M (Ctx.getAt_snoc_eq Γ ρ hk) (RawEnv.getAt_snoc_eq_heq M A hk)
        (CtxIdx.getAt_snoc_eq_heq Γ ρ C hk) (StageEnv.getAt_snoc_eq_heq M a hk) h.2

/-- Component-wise stage-to-`RawEnv` embedding `Emb_C(a) : RawEnv M Γ`. -/
def rawEmbStageEnv :
    {Γ : Ctx Base} → {C : CtxIdx M.baseIdx Γ} → StageEnv M Γ C → RawEnv M Γ
  | .nil, _, _ => PUnit.unit
  | .snoc _ ρ, C, a => (rawEmbStageEnv a.1, rawEmb M ρ C.2 a.2)

/-- Every embedded `C`-environment `rawEmbStageEnv M a` has `a` as a predecessor. -/
theorem rawEnvPmap_rawEmbStageEnv {Γ : Ctx Base} {C : CtxIdx M.baseIdx Γ} (a : StageEnv M Γ C) :
    RawEnvPmap M C (rawEmbStageEnv M a) a := by
  induction Γ with
  | nil => exact trivial
  | snoc _ ρ ih =>
    exact ⟨ih a.1, pmap_rawEmb M ρ (le_refl C.2) ((M.sys ρ).pmap_refl C.2 a.2)⟩

/-- Total type-structure evaluation `⟦r⟧_A : RawLim M ρ` of `d_ty : r :^Γ ρ` in `A : RawEnv M Γ`. -/
def evalRawLim :
    {Γ : Ctx Base} → {r : Term Base} → {ρ : Ty Base} → HasType Γ r ρ → RawEnv M Γ → RawLim M ρ
  | _, _, _, .var hk, A => RawEnv.getAt M A _ hk
  | _, _, _, .app d_r d_s, A => evalRawLim d_r A (evalRawLim d_s A)
  | _, _, _, .lam d_body, A => fun B ↦ evalRawLim d_body (A, B)

@[simp]
theorem evalRawLim_var {Γ : Ctx Base} {k : ℕ} (hk : k < Γ.length) (A : RawEnv M Γ) :
    evalRawLim M (.var hk) A = RawEnv.getAt M A k hk := rfl

@[simp]
theorem evalRawLim_app {Γ : Ctx Base} {r s : Term Base} {ρ σ : Ty Base}
    (d_r : HasType Γ r (.arr ρ σ)) (d_s : HasType Γ s ρ) (A : RawEnv M Γ) :
    evalRawLim M (.app d_r d_s) A = evalRawLim M d_r A (evalRawLim M d_s A) := rfl

@[simp]
theorem evalRawLim_lam {Γ : Ctx Base} {r : Term Base} {ρ σ : Ty Base}
    (d_body : HasType (Γ.snoc ρ) r σ) (A : RawEnv M Γ) (B : RawLim M ρ) :
    evalRawLim M (.lam d_body) A B = evalRawLim M d_body (A, B) := rfl

/-- Unconditional Reflection Principle on `RawLim`: for every typing derivation `d_ty : r :^Γ ρ`,
state derivation `d_st : r :_C^i`, and environments `A ↦ a`, `⟦r⟧_A ↦ ⟦r⟧_{a : C}^i` holds. -/
theorem mainthm_raw {Γ : Ctx Base} {C : CtxIdx M.baseIdx Γ} {r : Term Base} {ρ : Ty Base}
    {d_ty : HasType Γ r ρ} {i : TyIdx M.baseIdx ρ} {A : RawEnv M Γ} {a : StageEnv M Γ C}
    (d_st : HasState boolTy M.baseIdx C r ρ d_ty i)
    (hEnv : RawEnvPmap M C A a) :
    RawPmap M ρ (evalRawLim M d_ty A) i (evalState M d_st a) := by
  induction d_st with
  | var_pos hk hpos hle => exact raw_embpmaplem_pos M hpos hle (hEnv.getAt M _ hk)
  | var_neg hk hneg hle => exact raw_embpmaplem_neg M hneg hle (hEnv.getAt M _ hk)
  | app _ _ ih_r ih_s => exact ih_r hEnv _ _ (ih_s hEnv)
  | lam _ ih_body => exact fun B b hBb ↦ ih_body (a := (a, b)) ⟨hEnv, hBb⟩

/-- Boolean Truth Reflection: for any proposition-typed term `d_ty : r :^Γ prop` with state
derivation `d_st : r :_C^i` and environments `A ↦ a`, truth in the limit equals truth at stage
`i`. -/
theorem mainthm_bool {Γ : Ctx Base} {C : CtxIdx M.baseIdx Γ} {r : Term Base}
    {d_ty : HasType Γ r (.base boolTy)} {i : M.baseIdx boolTy}
    {A : RawEnv M Γ} {a : StageEnv M Γ C}
    (d_st : HasState boolTy M.baseIdx C r (.base boolTy) d_ty i)
    (hEnv : RawEnvPmap M C A a) :
    M.boolLimEquiv (evalRawLim M d_ty A) = M.boolStageEquiv i (evalState M d_st a) :=
  (M.boolLim_pmap_iff (evalRawLim M d_ty A) i (evalState M d_st a)).mp (mainthm_raw M d_st hEnv)

/-- Unconditional Stage Predecessor Coherence (Corollary `\label{appcor1}`): for every typed term
`d_ty : r :^Γ ρ`, stages `h : i ≤ i'`, state derivations `d : r :_C^i` and `d' : r :_C^{i'}`, and
`C`-environment `a : StageEnv M Γ C`, `⟦r⟧_{a : C}^{i'} ↦ ⟦r⟧_{a : C}^i`. -/
theorem appcor1 {Γ : Ctx Base} {C : CtxIdx M.baseIdx Γ} {r : Term Base} {ρ : Ty Base}
    {d_ty : HasType Γ r ρ} {i i' : TyIdx M.baseIdx ρ} (h : i ≤ i')
    (d : HasState boolTy M.baseIdx C r ρ d_ty i)
    (d' : HasState boolTy M.baseIdx C r ρ d_ty i')
    (a : StageEnv M Γ C) :
    (M.sys ρ).pmap h (evalState M d' a) (evalState M d a) :=
  let hEnv := rawEnvPmap_rawEmbStageEnv M a
  RawPmap_of_RawPmap M ρ h (mainthm_raw M d' hEnv) (mainthm_raw M d hEnv)

/-- Derivation Independence Modulo `≍`: any two state derivations `d₁, d₂ : r :_C^i` at the same
stage `i` evaluate to consistent stage elements. -/
theorem evalState_consistent {Γ : Ctx Base} {C : CtxIdx M.baseIdx Γ} {r : Term Base} {ρ : Ty Base}
    {d_ty : HasType Γ r ρ} {i : TyIdx M.baseIdx ρ}
    (d₁ d₂ : HasState boolTy M.baseIdx C r ρ d_ty i)
    (a : StageEnv M Γ C) :
    (M.sys ρ).Consistent (evalState M d₁ a) (evalState M d₂ a) :=
  (M.sys ρ).consistent_of_pmap (appcor1 M (le_refl i) d₂ d₁ a)

end RawTypeStructure

/-! ### Lexicographic Stage Filter and Concrete `NatBoolBase` Models over `ℕ+` -/

section ConcreteModels

/-- Lexicographic product stage filter on `I × J`: `H ∈ lexPotentialFilter D_I D_J` iff
`{i : I | {j : J | (i, j) ∈ H} ∈ D_J} ∈ D_I`. -/
def lexPotentialFilter {I : Type u} {J : Type v} [Preorder I] [Preorder J]
    (D_I : PotentialFilter I) (D_J : PotentialFilter J) : PotentialFilter (I × J) where
  filter :=
    { sets := {H : Set (I × J) | {i : I | {j : J | (i, j) ∈ H} ∈ D_J.filter} ∈ D_I.filter}
      univ_sets := Filter.mem_of_superset Filter.univ_mem fun _ _ ↦ Filter.univ_mem
      sets_of_superset := fun hH₁ hsub ↦
        Filter.mem_of_superset hH₁ fun _ hi ↦ Filter.mem_of_superset hi fun _ hj ↦ hsub hj
      inter_sets := fun hH₁ hH₂ ↦
        Filter.mem_of_superset (Filter.inter_mem hH₁ hH₂) fun _ ⟨h₁, h₂⟩ ↦ Filter.inter_mem h₁ h₂ }
  cofinal_of_mem hH p := by
    obtain ⟨i', hi'_H, hi'⟩ := D_I.cofinal_of_mem hH p.1
    obtain ⟨j', hj'_H, hj'⟩ := D_J.cofinal_of_mem hi'_H p.2
    exact ⟨(i', j'), hj'_H, ⟨hi', hj'⟩⟩
  mem_of_nonempty_isUpperSet := fun {_} ⟨p₀, hp₀⟩ hup ↦
    D_I.mem_of_superset (D_I.ici_mem p₀.1) fun i hi ↦
      D_J.mem_of_superset (D_J.ici_mem p₀.2) fun j hj ↦ hup (⟨hi, hj⟩ : p₀ ≤ (i, j)) hp₀

theorem mem_lexPotentialFilter_iff {I : Type u} {J : Type v} [Preorder I] [Preorder J]
    {D_I : PotentialFilter I} {D_J : PotentialFilter J} {H : Set (I × J)} :
    H ∈ lexPotentialFilter D_I D_J ↔
      {i : I | {j : J | (i, j) ∈ H} ∈ D_J.filter} ∈ D_I.filter := by
  change H ∈ {H : Set (I × J) | {i : I | {j : J | (i, j) ∈ H} ∈ D_J.filter} ∈ D_I.filter} ↔ _
  exact Iff.of_eq Set.mem_ofPred_eq

@[simp]
theorem mem_lexPotentialFilter_filter_iff {I : Type u} {J : Type v} [Preorder I] [Preorder J]
    {D_I : PotentialFilter I} {D_J : PotentialFilter J} {H : Set (I × J)} :
    H ∈ (lexPotentialFilter D_I D_J).filter ↔
      {i : I | {j : J | (i, j) ∈ H} ∈ D_J.filter} ∈ D_I.filter :=
  mem_lexPotentialFilter_iff

/-- For any nonempty preorder `I`, `lexPotentialFilter D_I D_J` satisfies Condition `(D)`. -/
theorem lexPotentialFilter_conditionD {I : Type u} {J : Type v} [Preorder I] [Preorder J]
    [Nonempty I] (D_I : PotentialFilter I) (D_J : PotentialFilter J) :
    ConditionD (lexPotentialFilter D_I D_J) D_I D_J := by
  intro H I' hH hI'
  obtain ⟨i₁, hi₁_H, hi₁_I'⟩ :=
    D_I.nonempty_of_mem (D_I.inter_mem (mem_lexPotentialFilter_iff.mp hH) hI')
  exact D_J.mem_of_superset hi₁_H fun _ hj ↦ mem_filterApp_iff.mpr ⟨i₁, hi₁_I', hj⟩

/-- Base stage index family for `NatBoolBase`: `PUnit` for `.prop` and `ℕ+` for `.nat`. -/
@[reducible]
def natBoolBaseIdx : NatBoolBase → Type
  | .prop => PUnit
  | .nat => ℕ+

/-- Preorder instance on `natBoolBaseIdx ι`. -/
instance instPreorderNatBoolBaseIdx : ∀ ι : NatBoolBase, Preorder (natBoolBaseIdx ι)
  | .prop => inferInstanceAs (Preorder PUnit)
  | .nat => inferInstanceAs (Preorder ℕ+)

/-- Nonemptiness instance on `natBoolBaseIdx ι`. -/
instance instNonemptyNatBoolBaseIdx : ∀ ι : NatBoolBase, Nonempty (natBoolBaseIdx ι)
  | .prop => ⟨PUnit.unit⟩
  | .nat => ⟨1⟩

/-- Directedness instance on `natBoolBaseIdx ι`. -/
instance instIsDirectedNatBoolBaseIdx :
    ∀ ι : NatBoolBase, IsDirected (natBoolBaseIdx ι) (· ≤ ·)
  | .prop => ⟨fun _ _ ↦ ⟨PUnit.unit, le_rfl, le_rfl⟩⟩
  | .nat => inferInstanceAs (IsDirected ℕ+ (· ≤ ·))

/-- Base factor systems for `NatBoolBase`: `boolFactorSystem` and `natDirectFactorSystem`. -/
@[reducible]
noncomputable def natBoolBaseSys : (ι : NatBoolBase) → FactorSystem (natBoolBaseIdx ι)
  | .prop => boolFactorSystem
  | .nat => natDirectFactorSystem

/-- Lexicographic stage filter hierarchy over `Ty NatBoolBase` using `lexPotentialFilter`. -/
@[reducible]
def natBoolLexFilter : (ρ : Ty NatBoolBase) → PotentialFilter (TyIdx natBoolBaseIdx ρ)
  | .base .prop => unitPotentialFilter
  | .base .nat => natTailFilter
  | .arr ρ σ => lexPotentialFilter (natBoolLexFilter ρ) (natBoolLexFilter σ)

/-- Concrete intended-domain `TypeInterpretation` on `NatBoolBase` interpreting `.nat` as
`(natDirectFactorSystem, natDirectFactorTarget)` over `ℕ+` (`natTailFilter`), `.prop` as
`(boolFactorSystem, boolFactorTarget)` over `PUnit`, and arrows via `lexPotentialFilter`. -/
@[reducible]
noncomputable def natBoolLexInterpretation : TypeInterpretation NatBoolBase .prop where
  baseIdx := natBoolBaseIdx
  preorder_baseIdx := instPreorderNatBoolBaseIdx
  nonempty_baseIdx := instNonemptyNatBoolBaseIdx
  directed_baseIdx := instIsDirectedNatBoolBaseIdx
  subsingleton_boolIdx := inferInstanceAs (Subsingleton PUnit)
  baseSys := natBoolBaseSys
  baseSys_isDirect
    | .prop => boolFactorSystem_isDirect
    | .nat => natDirectFactorSystem_isDirect
  filter := natBoolLexFilter
  filter_condD ρ σ := lexPotentialFilter_conditionD (natBoolLexFilter ρ) (natBoolLexFilter σ)
  baseLim
    | .prop => boolFactorTarget
    | .nat => natDirectFactorTarget natTailFilter
  baseLim_isLimit
    | .prop => bool_isFactorLimit
    | .nat => natDirect_isFactorLimit natTailFilter
  boolStageEquiv _ := Equiv.refl Bool
  boolLimEquiv := Equiv.refl Bool
  boolLim_pmap_iff _ _ _ := Iff.rfl

/-- Closed identity λ-term `λ x₀ : nat. x₀` over `NatBoolBase`. -/
def natIdTerm : Term NatBoolBase :=
  .lam 0 (.base .nat) (.var 0)

theorem natIdTerm_def : natIdTerm = .lam 0 (.base .nat) (.var 0) :=
  rfl

/-- Typing derivation `() ⊢ λ x₀ : nat. x₀ : nat → nat` in the core fragment. -/
def natIdHasType : HasType .nil natIdTerm (.arr (.base .nat) (.base .nat)) :=
  .lam (.var Nat.zero_lt_one)

/-- State judgement derivation `() ∣ λ x₀ : nat. x₀ : i → j` for any stages `i ≤ j` in `ℕ+`. -/
def natIdHasState {i j : ℕ+} (hij : i ≤ j) :
    HasState .prop natBoolBaseIdx (Γ := .nil) PUnit.unit natIdTerm
      (.arr (.base .nat) (.base .nat)) natIdHasType (.arr i j) :=
  .lam (.var_pos Nat.zero_lt_one (.base NatBoolBase.nat) (by
    have hidx : CtxIdx.getAt (baseIdx := natBoolBaseIdx)
        (Γ := Ctx.snoc .nil (.base .nat)) (PUnit.unit, i) 0 Nat.zero_lt_one = i := by
      simpa using CtxIdx.getAt_snoc_eq (baseIdx := natBoolBaseIdx) .nil (.base .nat)
        (PUnit.unit, i) Nat.zero_lt_one
    exact hidx ▸ hij))

private theorem hasLimValue_var0_nat (M : TypeInterpretation NatBoolBase .prop)
    (B : (M.lim (.base .nat)).carrier) :
    HasLimValue M (Γ := Ctx.snoc .nil (.base .nat)) (.var Nat.zero_lt_one) (PUnit.unit, B) B := by
  have hget : LimEnv.getAt M (Γ := Ctx.snoc .nil (.base .nat))
      (PUnit.unit, B) 0 Nat.zero_lt_one = B :=
    LimEnv.getAt_snoc_nil M (ρ := .base .nat) (PUnit.unit, B) Nat.zero_lt_one
  exact hget ▸ HasLimValue.var (M := M) (Γ := Ctx.snoc .nil (.base .nat))
    Nat.zero_lt_one (PUnit.unit, B)

/-- Non-vacuity check on `natBoolLexInterpretation`: the closed core-fragment term
`() ⊢ λ x₀ : nat. x₀ : nat → nat` admits a unique verified limit value `V ∈ [ℕ →_D ℕ]`. -/
theorem natBoolLex_id_existsUnique_hasLimValue :
    ∃! V : (natBoolLexInterpretation.lim (.arr (.base .nat) (.base .nat))).carrier,
      HasLimValue natBoolLexInterpretation natIdHasType PUnit.unit V := by
  have hstates :
      {p : ℕ+ × ℕ+ |
        Nonempty (HasState .prop natBoolBaseIdx (Γ := .nil) PUnit.unit natIdTerm
          (.arr (.base .nat) (.base .nat)) natIdHasType p)} ∈
      natBoolLexInterpretation.filter (.arr (.base .nat) (.base .nat)) :=
    mem_lexPotentialFilter_iff.mpr <|
      Filter.mem_of_superset Filter.univ_mem fun i _ ↦
        natTailFilter.mem_of_superset (natTailFilter.ici_mem i) fun _ hij ↦
          show Nonempty _ from ⟨natIdHasState hij⟩
  obtain ⟨V, hV⟩ := HasLimValue.exists_lam_of_mem_filter
    (M := natBoolLexInterpretation) (Γ := .nil) (C := PUnit.unit) (A := PUnit.unit)
    (a := PUnit.unit) trivial (fun B ↦ ⟨B, hasLimValue_var0_nat natBoolLexInterpretation B⟩) hstates
  exact ⟨V, hV, fun W hW ↦ hW.unique hV⟩

/-- Explicit reflection check on `natBoolLexInterpretation`: the unique limit value `V` of
`() ⊢ λ x₀ : nat. x₀ : nat → nat` satisfies `V.1 n = n` for all `n : ℕ` and
`V ↦ evalState (natIdHasState hij) ()` across all stages `i ≤ j` in `ℕ+`. -/
theorem natBoolLex_id_mainthm :
    ∃ V : (natBoolLexInterpretation.lim (.arr (.base .nat) (.base .nat))).carrier,
      HasLimValue natBoolLexInterpretation natIdHasType PUnit.unit V ∧
      (∀ n : ℕ, V.1 n = n) ∧
      ∀ {i j : ℕ+} (hij : i ≤ j),
        (natBoolLexInterpretation.lim (.arr (.base .nat) (.base .nat))).pmap
          V (.arr i j) (evalState natBoolLexInterpretation (natIdHasState hij) PUnit.unit) := by
  obtain ⟨V, hV, _⟩ := natBoolLex_id_existsUnique_hasLimValue
  refine ⟨V, hV, fun n ↦ ?_, fun hij ↦ mainthm natBoolLexInterpretation hV (natIdHasState hij)
    trivial⟩
  cases hV with
  | lam hbody => exact (hbody n).unique (hasLimValue_var0_nat natBoolLexInterpretation n)

/-- Mixed-polarity core context `(x₀ : nat, p₁ : nat → prop)` pairing a positive variable with a
negative predicate variable. -/
abbrev natPredCtx : Ctx NatBoolBase :=
  (Ctx.nil.snoc (.base .nat)).snoc (.arr (.base .nat) (.base .prop))

/-- Application term `p₁ x₀ : prop` in `natPredCtx`. -/
def natPredAppTerm : Term NatBoolBase :=
  .app (.var 1) (.var 0)

/-- Typing derivation `(x₀ : nat, p₁ : nat → prop) ⊢ p₁ x₀ : prop` in the core fragment. -/
def natPredAppHasType : HasType natPredCtx natPredAppTerm (.base .prop) :=
  .app
    (HasType.var (Γ := natPredCtx) (k := 1) (by decide))
    (HasType.var (Γ := natPredCtx) (k := 0) (by decide))

/-- State derivation `(((), i₀), (i₁, ())) ∣ p₁ x₀ : ()` for any `i₀ ≤ i ≤ i₁` in `ℕ+`, applying
`(Var+)` at `x₀ : nat`, `(Var-)` at `p₁ : nat → prop`, and `(App)`. -/
def natPredAppHasState {i₀ i i₁ : ℕ+} (hi₀ : i₀ ≤ i) (hi₁ : i ≤ i₁) :
    HasState .prop natBoolBaseIdx (Γ := natPredCtx)
      ((PUnit.unit, i₀), (i₁, PUnit.unit)) natPredAppTerm (.base .prop)
      natPredAppHasType PUnit.unit :=
  HasState.app
    (baseIdx := natBoolBaseIdx) (Γ := natPredCtx) (ρ := .base .nat) (σ := .base .prop) (i := i)
    (.var_neg (by decide) (.arr (.base NatBoolBase.nat) .prop) (by
      have h1 : CtxIdx.getAt (baseIdx := natBoolBaseIdx) (Γ := natPredCtx)
          ((PUnit.unit, i₀), (i₁, PUnit.unit)) 1 (by decide) = (i₁, PUnit.unit) :=
        eq_of_heq (CtxIdx.getAt_snoc_eq_heq (baseIdx := natBoolBaseIdx)
          (Ctx.nil.snoc (.base .nat)) (.arr (.base .nat) (.base .prop))
          ((PUnit.unit, i₀), (i₁, PUnit.unit)) (by decide))
      exact h1 ▸ (⟨hi₁, trivial⟩ : ((i, PUnit.unit) : ℕ+ × Unit) ≤ (i₁, PUnit.unit))))
    (.var_pos (by decide) (.base NatBoolBase.nat) (by
      have h0a : CtxIdx.getAt (baseIdx := natBoolBaseIdx) (Γ := natPredCtx)
          ((PUnit.unit, i₀), (i₁, PUnit.unit)) 0 (by decide) ≍
        CtxIdx.getAt (baseIdx := natBoolBaseIdx) (Γ := Ctx.nil.snoc (.base .nat))
          (PUnit.unit, i₀) 0 Nat.zero_lt_one :=
        CtxIdx.getAt_snoc_lt_heq (baseIdx := natBoolBaseIdx)
          (Ctx.nil.snoc (.base .nat)) (.arr (.base .nat) (.base .prop))
          ((PUnit.unit, i₀), (i₁, PUnit.unit)) Nat.zero_lt_one (by decide)
      have h0b : CtxIdx.getAt (baseIdx := natBoolBaseIdx) (Γ := Ctx.nil.snoc (.base .nat))
          (PUnit.unit, i₀) 0 Nat.zero_lt_one ≍ i₀ :=
        CtxIdx.getAt_snoc_eq_heq (baseIdx := natBoolBaseIdx) .nil (.base .nat)
          (PUnit.unit, i₀) Nat.zero_lt_one
      exact eq_of_heq (h0a.trans h0b) ▸ hi₀))

/-- Every predicate `P : ℕ → Bool` defines a limit element of `⟦nat → prop⟧` in
`natBoolLexInterpretation` (defined at every stage `(i, ())` by restriction `m ↦ P m.1`). -/
noncomputable def natPredLimOfFun (P : ℕ → Bool) :
    (natBoolLexInterpretation.lim (.arr (.base .nat) (.base .prop))).carrier :=
  ⟨P, mem_lexPotentialFilter_iff.mpr <|
    Filter.mem_of_superset Filter.univ_mem fun _ _ ↦
      mem_unitPotentialFilter_iff.mpr <|
        mem_funDefinedSet_iff.mpr
          ⟨ConsistentFun.ofIsStandard natDirectFactorSystem_isStandard (fun m ↦ P m.1),
           fun _ _ hm ↦ hm ▸ rfl⟩⟩

/-- Joint intended-domain Boolean truth reflection for `(x₀ : nat, p₁ : nat → prop) ⊢ p₁ x₀ : prop`
in `natBoolLexInterpretation`: for every predicate `P : ℕ → Bool`, stages `i₀ ≤ i ≤ i₁` in `ℕ+`, and
`m₀ : Fin i₀.1`, limit evaluation yields `P m₀.1` and coincides with stage evaluation via `(Var+)`,
`(Var-)`, and `(App)`. -/
theorem natPredApp_bool_reflection (P : ℕ → Bool) {i₀ i i₁ : ℕ+} (hi₀ : i₀ ≤ i) (hi₁ : i ≤ i₁)
    (m₀ : Fin i₀.1) :
    let A : LimEnv natBoolLexInterpretation natPredCtx :=
      ((PUnit.unit, m₀.1), natPredLimOfFun P)
    let a : StageEnv natBoolLexInterpretation natPredCtx ((PUnit.unit, i₀), (i₁, PUnit.unit)) :=
      ((PUnit.unit, m₀),
       ConsistentFun.ofIsStandard natDirectFactorSystem_isStandard fun m : Fin i₁.1 ↦ P m.1)
    natPredAppHasType.InCoreFragment .prop ∧
    EnvPmap natBoolLexInterpretation (Γ := natPredCtx) ((PUnit.unit, i₀), (i₁, PUnit.unit)) A a ∧
    HasLimValue natBoolLexInterpretation natPredAppHasType A (P m₀.1) ∧
    evalState natBoolLexInterpretation (natPredAppHasState hi₀ hi₁) a = P m₀.1 := by
  intro A a
  have hcore : natPredAppHasType.InCoreFragment .prop := by
    refine (HasType.inCoreFragment_iff_isCore_ctxArr_of_isBetaNormal
      .prop (by simp [natPredAppTerm]) natPredAppHasType).mpr ?_
    simp
  have hEnv :
      EnvPmap natBoolLexInterpretation (Γ := natPredCtx)
        ((PUnit.unit, i₀), (i₁, PUnit.unit)) A a :=
    ⟨⟨trivial, rfl⟩, fun _ _ hm ↦ hm ▸ rfl⟩
  have hA1 : LimEnv.getAt natBoolLexInterpretation A 1 (by decide) = natPredLimOfFun P :=
    eq_of_heq (LimEnv.getAt_snoc_eq_heq natBoolLexInterpretation A (by decide))
  have hA0 : LimEnv.getAt natBoolLexInterpretation A 0 (by decide) = m₀.1 := by
    have hlt := LimEnv.getAt_snoc_lt_heq natBoolLexInterpretation A Nat.zero_lt_one (by decide)
    have heq := LimEnv.getAt_snoc_eq_heq natBoolLexInterpretation
      (Γ := .nil) (ρ := .base .nat) (PUnit.unit, m₀.1) Nat.zero_lt_one
    exact eq_of_heq (hlt.trans heq)
  have hV1 : HasLimValue natBoolLexInterpretation
      (HasType.var (Γ := natPredCtx) (k := 1) (by decide)) A (natPredLimOfFun P) :=
    hA1 ▸ HasLimValue.var (M := natBoolLexInterpretation) (Γ := natPredCtx) (by decide) A
  have hV0 : HasLimValue natBoolLexInterpretation
      (HasType.var (Γ := natPredCtx) (k := 0) (by decide)) A m₀.1 :=
    hA0 ▸ HasLimValue.var (M := natBoolLexInterpretation) (Γ := natPredCtx) (by decide) A
  have hV : HasLimValue natBoolLexInterpretation natPredAppHasType A (P m₀.1) :=
    HasLimValue.app hV1 hV0
  have heval : P m₀.1 = evalState natBoolLexInterpretation (natPredAppHasState hi₀ hi₁) a :=
    hV.bool_eq (natPredAppHasState hi₀ hi₁) hEnv
  exact ⟨hcore, hEnv, hV, heval.symm⟩

/-- Product `Filter.atTop` stage filter hierarchy over `Ty NatBoolBase`, satisfying `(Filter)` and
Condition `(D)`. -/
@[reducible]
def natBoolAtTopFilter (ρ : Ty NatBoolBase) : PotentialFilter (TyIdx natBoolBaseIdx ρ) :=
  atTopPotentialFilter (TyIdx natBoolBaseIdx ρ)

/-- Valid `TypeInterpretation` on `NatBoolBase` using `atTopPotentialFilter` at every type `ρ`. -/
@[reducible]
noncomputable def natBoolAtTopInterpretation : TypeInterpretation NatBoolBase .prop where
  baseIdx := natBoolBaseIdx
  preorder_baseIdx := instPreorderNatBoolBaseIdx
  nonempty_baseIdx := instNonemptyNatBoolBaseIdx
  directed_baseIdx := instIsDirectedNatBoolBaseIdx
  subsingleton_boolIdx := inferInstanceAs (Subsingleton PUnit)
  baseSys := natBoolBaseSys
  baseSys_isDirect
    | .prop => boolFactorSystem_isDirect
    | .nat => natDirectFactorSystem_isDirect
  filter := natBoolAtTopFilter
  filter_condD ρ σ :=
    atTopPotentialFilter_conditionD (TyIdx natBoolBaseIdx ρ) (TyIdx natBoolBaseIdx σ)
  baseLim
    | .prop => boolFactorTarget
    | .nat => natDirectFactorTarget (natBoolAtTopFilter (.base .nat))
  baseLim_isLimit
    | .prop => bool_isFactorLimit
    | .nat => natDirect_isFactorLimit (natBoolAtTopFilter (.base .nat))
  boolStageEquiv _ := Equiv.refl Bool
  boolLimEquiv := Equiv.refl Bool
  boolLim_pmap_iff _ _ _ := Iff.rfl

/-- Errata witness for the unlabelled limit-evaluation definition in Section 3.3 (lines 805–812):
under `natBoolAtTopInterpretation`, the closed core-fragment term `() ⊢ λ x₀ : nat. x₀ : nat → nat`
has no limit value in `[ℕ →_D ℕ]` because `{(i, j) : ℕ+ × ℕ+ | i ≤ j} ∉ Filter.atTop`. -/
theorem natBoolAtTop_id_not_hasLimValue :
    (natIdHasType.InCoreFragment .prop) ∧
      ¬ ∃ V : (natBoolAtTopInterpretation.lim (.arr (.base .nat) (.base .nat))).carrier,
          HasLimValue natBoolAtTopInterpretation natIdHasType PUnit.unit V := by
  refine ⟨⟨trivial, trivial, .inl (.base NatBoolBase.nat)⟩, ?_⟩
  rintro ⟨V, hV⟩
  have hVid : ∀ n : ℕ, V.1 n = n := by
    cases hV with
    | lam hbody =>
      exact fun n ↦ (hbody n).unique (hasLimValue_var0_nat natBoolAtTopInterpretation n)
  let _ : IsDirected
      (TyIdx natBoolAtTopInterpretation.baseIdx (.base .nat) ×
        TyIdx natBoolAtTopInterpretation.baseIdx (.base .nat)) (· ≤ ·) :=
    instIsDirectedTyIdx (baseIdx := natBoolAtTopInterpretation.baseIdx)
      (.arr (.base .nat) (.base .nat))
  obtain ⟨⟨i₀, j₀⟩, hp₀⟩ := Filter.mem_atTop_sets.mp V.2
  let i₁ : ℕ+ := ⟨j₀.1 + i₀.1, Nat.add_pos_left j₀.2 i₀.1⟩
  have hi₀₁ : i₀ ≤ i₁ := Nat.le_add_left i₀.1 j₀.1
  obtain ⟨f_p, hf_p⟩ := mem_funDefinedSet_iff.mp (hp₀ (i₁, j₀) ⟨hi₀₁, le_refl j₀⟩)
  have hlt : j₀.1 < i₁.1 := Nat.lt_add_of_pos_right i₀.2
  have hm_eq : (f_p ⟨j₀.1, hlt⟩).1 = V.1 j₀.1 := hf_p j₀.1 ⟨j₀.1, hlt⟩ rfl
  have hfj : (f_p ⟨j₀.1, hlt⟩).1 < j₀.1 := (f_p ⟨j₀.1, hlt⟩).2
  rw [hVid j₀.1] at hm_eq
  omega

end ConcreteModels

end Papers.arxiv_2407_00220
