module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Castaño, José Patricio Díaz Varela,
   Gabriel Savoy, "Strong standard completeness theorems for S5-modal Lukasiewicz logics",
   arXiv:2408.04757, https://arxiv.org/abs/2408.04757v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04757.FunctionalQuasivariety
public import Papers.arxiv_2408_04757.BoundedWidthAlgebra
public import Papers.arxiv_2408_04757.S5LindenbaumSemantics

import PaperLib.Algebra.MVAlgebra.Hyperarchimedean

/-!
# Finitary Strong Standard Completeness for `S5(ℒ)` and `S5_k(ℒ)`

Formalizes the algebraic-valuation to safe-Kripke-model bridges, non-standard strong completeness
of `S5(ℒ)` with respect to `S5(𝕄𝕍_to)` (Theorem 2.11(1)), finitary strong and weak standard
completeness of `S5(ℒ)` with respect to `S5([0, 1]_Ł)` (Theorem 2.12), failure of unrestricted
strong standard completeness for `S5(ℒ)` via Chang's non-Archimedean MV-chain, quasivariety
generation of `𝕄𝕄𝕍_k` by finite Łukasiewicz functional algebras and `[0, 1]_Ł^k` (Theorem 2.16
and Corollary 2.17), finitary strong standard completeness of `S5_k(ℒ)` with respect to
`S5_k([0, 1]_Ł)` (Theorem 2.18), and strict width-separation non-vacuity witnesses, proved
completely under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_04757.LFunctionalAlgebra.toS5Model`,
  `Papers.arxiv_2408_04757.LFunctionalAlgebra.isSafe_toS5Model`,
  `Papers.arxiv_2408_04757.LFunctionalAlgebra.truthValue_toS5Model`,
  `Papers.arxiv_2408_04757.S5Model.IsSafe.toLFunctionalAlgebra`,
  `Papers.arxiv_2408_04757.FunctionalMMV.ofUnitInterval_eq_inst`,
  `Papers.arxiv_2408_04757.standardFunctionalToS5Model`,
  `Papers.arxiv_2408_04757.truthValue_standardFunctionalToS5Model`: bidirectional bridges
  between algebraic `S5Formula.evalMMV` valuations and safe relational `S5Model` structures.
- `Papers.arxiv_2408_04757.S5Provable.iff_s5EntailsMVTo`: non-standard strong completeness
  `Γ ⊢_{S5(ℒ)} φ ↔ Γ ⊨_{S5(𝕄𝕍_to)} φ` (Theorem 2.11(1)).
- `Papers.arxiv_2408_04757.S5Formula.toMMVTerm`, `Papers.arxiv_2408_04757.S5Formula.atoms`,
  `Papers.arxiv_2408_04757.s5ListToQuasiIdentity`: syntactic translation from finitary modal
  consequence to `monadicMVLanguage.QuasiIdentity`.
- `Papers.arxiv_2408_04757.S5Provable.iff_s5EntailsStd_of_finset`,
  `Papers.arxiv_2408_04757.S5Provable.iff_s5EntailsStd_of_finite`,
  `Papers.arxiv_2408_04757.S5Provable.iff_s5EntailsStd_empty`,
  `Papers.arxiv_2408_04757.S5EntailsStd_not_implies_s5Provable`: finitary strong and weak
  standard completeness of `S5(ℒ)` (Theorem 2.12) and failure of unrestricted strong standard
  completeness.
- `Papers.arxiv_2408_04757.widthFinEquation`, `Papers.arxiv_2408_04757.mmvWidthVariety`,
  `Papers.arxiv_2408_04757.mmvWidthVariety_models_iff`,
  `Papers.arxiv_2408_04757.mmvWidthVariety_generated_by_finite_lukasiewicz`,
  `Papers.arxiv_2408_04757.mmvWidthVariety_generated_by_standardFin`: equational variety `𝕄𝕄𝕍_k`
  and its quasivariety generation by `L_m^k` (`m ≥ 1`) and `[0, 1]_Ł^k` (Theorem 2.16 and
  Corollary 2.17).
- `Papers.arxiv_2408_04757.S5WidthProvable.iff_s5WidthEntailsStd_of_finset`,
  `Papers.arxiv_2408_04757.S5WidthProvable.iff_s5WidthEntailsStd_of_finite`,
  `Papers.arxiv_2408_04757.S5WidthProvable.iff_s5WidthEntailsStd_empty`: finitary strong
  standard completeness of `S5_k(ℒ)` with respect to `S5_k([0, 1]_Ł)` (Theorem 2.18).

## Source correspondence

Corresponds to Castaño, Díaz Varela, and Savoy (`arXiv:2408.04757v1`,
`main.tex`):
- Introduction & Section 3 (`main.tex` lines 79–80 and 428): non-finitarity of `S5([0, 1]_Ł)`
  (`S5EntailsStd_not_implies_s5Provable`).
- Section 2.2 (`main.tex` lines 297–315, ):
  Theorem 2.11(1) (`S5Provable.iff_s5EntailsMVTo`) and Theorem 2.12
  (`S5Provable.iff_s5EntailsStd_of_finset`, `S5Provable.iff_s5EntailsStd_of_finite`).
- Section 2.3 (`main.tex` lines 323–330 and 386–424,
  ,
  ): `mmvWidthVariety`, Theorem 2.16
  (`mmvWidthVariety_generated_by_finite_lukasiewicz`), Corollary 2.17
  (`mmvWidthVariety_generated_by_standardFin`), and Theorem 2.18
  (`S5WidthProvable.iff_s5WidthEntailsStd_of_finset`,
  `S5WidthProvable.iff_s5WidthEntailsStd_of_finite`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_04757

open MVAlgebra MonadicMVAlgebra FirstOrder FirstOrder.Language PaperLib PaperLib.MVAlgebra
open scoped Papers.arxiv_2408_04757

/-! ### Section 1: Algebraic-Valuation and Safe-Model Bridges and Theorem 2.11(1) -/

section BridgesAndMVToCompleteness

private theorem isMVLUB_iff_isLUB {C : Type*} [MVAlgebra C] {S : Set C} {u : C} :
    IsMVLUB S u ↔ IsLUB (toAsResiduatedLattice '' S) (toAsResiduatedLattice u) := by
  rw [isMVLUB_iff]
  refine ⟨fun ⟨hub, hleast⟩ ↦ ⟨?_, fun b hb ↦ ?_⟩, fun ⟨hub, hleast⟩ ↦ ⟨?_, fun b hb ↦ ?_⟩⟩
  · rintro _ ⟨c, hc, rfl⟩; exact toAsResiduatedLattice_le_iff.mpr (hub c hc)
  · rw [← toAsResiduatedLattice_ofAsResiduatedLattice b, toAsResiduatedLattice_le_iff]
    exact hleast _ fun c hc ↦ toAsResiduatedLattice_le_iff.mp <|
      (toAsResiduatedLattice_ofAsResiduatedLattice b).symm ▸ hb ⟨c, hc, rfl⟩
  · intro c hc; exact toAsResiduatedLattice_le_iff.mp (hub ⟨c, hc, rfl⟩)
  · refine toAsResiduatedLattice_le_iff.mp (hleast ?_)
    rintro _ ⟨c, hc, rfl⟩; exact toAsResiduatedLattice_le_iff.mpr (hb c hc)

private theorem isMVGLB_iff_isGLB {C : Type*} [MVAlgebra C] {S : Set C} {l : C} :
    IsMVGLB S l ↔ IsGLB (toAsResiduatedLattice '' S) (toAsResiduatedLattice l) := by
  rw [isMVGLB_iff]
  refine ⟨fun ⟨hlb, hgreat⟩ ↦ ⟨?_, fun b hb ↦ ?_⟩, fun ⟨hlb, hgreat⟩ ↦ ⟨?_, fun b hb ↦ ?_⟩⟩
  · rintro _ ⟨c, hc, rfl⟩; exact toAsResiduatedLattice_le_iff.mpr (hlb c hc)
  · rw [← toAsResiduatedLattice_ofAsResiduatedLattice b, toAsResiduatedLattice_le_iff]
    exact hgreat _ fun c hc ↦ toAsResiduatedLattice_le_iff.mp <|
      (toAsResiduatedLattice_ofAsResiduatedLattice b).symm ▸ hb ⟨c, hc, rfl⟩
  · intro c hc; exact toAsResiduatedLattice_le_iff.mp (hlb ⟨c, hc, rfl⟩)
  · refine toAsResiduatedLattice_le_iff.mp (hgreat ?_)
    rintro _ ⟨c, hc, rfl⟩; exact toAsResiduatedLattice_le_iff.mpr (hb c hc)

/-- Safe Kripke-style S5 structure `⟨X, e, C⟩` induced by an algebraic valuation `v : P → F.Carrier`
into a concrete `ℒ`-functional algebra `F ≤ C^X`. -/
abbrev LFunctionalAlgebra.toS5Model.{u, v, w} {P : Type u} {X : Type v} {C : Type w}
    [Nonempty X] [MVAlgebra C] (F : LFunctionalAlgebra X C) (v : P → F.Carrier) :
    S5Model.{u, w, v} P C where
  X := X
  nonempty_X := inferInstance
  e x p := v p x

theorem LFunctionalAlgebra.toS5Model_def.{u, v, w} {P : Type u} {X : Type v} {C : Type w}
    [Nonempty X] [MVAlgebra C] (F : LFunctionalAlgebra X C) (v : P → F.Carrier) :
    F.toS5Model v = ⟨X, inferInstance, fun x p ↦ v p x⟩ := by rfl

theorem LFunctionalAlgebra.toS5Model_e.{u, v, w} {P : Type u} {X : Type v}
    {C : Type w} [Nonempty X] [MVAlgebra C] (F : LFunctionalAlgebra X C) (v : P → F.Carrier)
    (x : X) (p : P) : (F.toS5Model v).e x p = v p x := by rfl

/-- Pointwise evaluation `x ↦ evalMMV v φ x` witnesses `HasTruthValue` in `F.toS5Model v`. -/
theorem LFunctionalAlgebra.hasTruthValue_evalMMV.{u, v, w} {P : Type u} {X : Type v} {C : Type w}
    [Nonempty X] [MVAlgebra C] (F : LFunctionalAlgebra X C) (v : P → F.Carrier)
    (φ : S5Formula P) :
    (F.toS5Model v).HasTruthValue φ (fun x ↦ S5Formula.evalMMV v φ x) := by
  induction φ with
  | atom p =>
    simpa only [S5Formula.evalMMV_atom, LFunctionalAlgebra.toS5Model_e] using
      S5Model.HasTruthValue.atom (K := F.toS5Model v) p
  | bot =>
    simpa only [S5Formula.evalMMV_bot, LFunctionalAlgebra.Carrier.mvZero_apply] using
      S5Model.HasTruthValue.bot (K := F.toS5Model v)
  | conj φ ψ ih₁ ih₂ =>
    simpa only [S5Formula.evalMMV_conj, LFunctionalAlgebra.Carrier.mvMul_apply] using
      S5Model.HasTruthValue.conj ih₁ ih₂
  | impl φ ψ ih₁ ih₂ =>
    simpa only [S5Formula.evalMMV_impl, LFunctionalAlgebra.Carrier.mvImp_apply] using
      S5Model.HasTruthValue.impl ih₁ ih₂
  | box φ ih =>
    let x₀ : X := Classical.arbitrary X
    let c : C := (mForall (S5Formula.evalMMV v φ)) x₀
    have hconst (x : X) : (mForall (S5Formula.evalMMV v φ)) x = c :=
      (F.isMVGLB_mForall (S5Formula.evalMMV v φ).val x).unique
        (F.isMVGLB_mForall (S5Formula.evalMMV v φ).val x₀)
    have hglb : IsGLB (Set.range (toAsResiduatedLattice ∘ fun x ↦ S5Formula.evalMMV v φ x))
        (toAsResiduatedLattice c) := by
      rw [Set.range_comp]; exact isMVGLB_iff_isGLB.mp (F.isMVGLB_mForall _ x₀)
    have hfun : (fun x ↦ S5Formula.evalMMV v φ.box x) = (fun _ ↦ c) :=
      funext fun x ↦ by rw [S5Formula.evalMMV_box, hconst x]
    rw [hfun]
    exact S5Model.HasTruthValue.box c ih hglb
  | dia φ ih =>
    let x₀ : X := Classical.arbitrary X
    let c : C := (mExists (S5Formula.evalMMV v φ)) x₀
    have hconst (x : X) : (mExists (S5Formula.evalMMV v φ)) x = c :=
      (F.isMVLUB_mExists (S5Formula.evalMMV v φ).val x).unique
        (F.isMVLUB_mExists (S5Formula.evalMMV v φ).val x₀)
    have hlub : IsLUB (Set.range (toAsResiduatedLattice ∘ fun x ↦ S5Formula.evalMMV v φ x))
        (toAsResiduatedLattice c) := by
      rw [Set.range_comp]; exact isMVLUB_iff_isLUB.mp (F.isMVLUB_mExists _ x₀)
    have hfun : (fun x ↦ S5Formula.evalMMV v φ.dia x) = (fun _ ↦ c) :=
      funext fun x ↦ by rw [S5Formula.evalMMV_dia, hconst x]
    rw [hfun]
    exact S5Model.HasTruthValue.dia c ih hlub

/-- Every Kripke structure `F.toS5Model v` induced by an `ℒ`-functional algebra `F` is safe. -/
theorem LFunctionalAlgebra.isSafe_toS5Model.{u, v, w} {P : Type u} {X : Type v} {C : Type w}
    [Nonempty X] [MVAlgebra C] (F : LFunctionalAlgebra X C) (v : P → F.Carrier) :
    (F.toS5Model v).IsSafe :=
  S5Model.isSafe_iff.mpr fun φ ↦ ⟨_, F.hasTruthValue_evalMMV v φ⟩

/-- Relational truth values in `F.toS5Model v` coincide pointwise with algebraic `evalMMV`. -/
@[simp] theorem LFunctionalAlgebra.truthValue_toS5Model.{u, v, w} {P : Type u}
    {X : Type v} {C : Type w} [Nonempty X] [MVAlgebra C] (F : LFunctionalAlgebra X C)
    (v : P → F.Carrier) (φ : S5Formula P) (x : X) :
    (F.isSafe_toS5Model v).truthValue φ x = S5Formula.evalMMV v φ x :=
  congrFun ((F.isSafe_toS5Model v).truthValue_eq_of_hasTruthValue (F.hasTruthValue_evalMMV v φ)) x

/-- `F.toS5Model v` is a model of `Γ` iff `v` evaluates every formula in `Γ` to `mvOne`. -/
theorem LFunctionalAlgebra.isModelOf_toS5Model_iff.{u, v, w} {P : Type u} {X : Type v} {C : Type w}
    [Nonempty X] [MVAlgebra C] (F : LFunctionalAlgebra X C) (v : P → F.Carrier)
    {Γ : Set (S5Formula P)} :
    (F.toS5Model v).IsModelOf (F.isSafe_toS5Model v) Γ ↔
      ∀ ψ ∈ Γ, S5Formula.evalMMV v ψ = mvOne := by
  simp only [S5Model.isModelOf_iff, LFunctionalAlgebra.truthValue_toS5Model]
  exact ⟨fun h ψ hψ ↦ LFunctionalAlgebra.Carrier.ext (h ψ hψ),
    fun h ψ hψ x ↦ by rw [h ψ hψ, LFunctionalAlgebra.Carrier.mvOne_apply]⟩

/-- `F.toS5Model v` models `φ` iff `v` evaluates `φ` to `mvOne`. -/
theorem LFunctionalAlgebra.modelsFormula_toS5Model_iff.{u, v, w} {P : Type u} {X : Type v}
    {C : Type w} [Nonempty X] [MVAlgebra C] (F : LFunctionalAlgebra X C) (v : P → F.Carrier)
    {φ : S5Formula P} :
    (F.toS5Model v).ModelsFormula (F.isSafe_toS5Model v) φ ↔
      S5Formula.evalMMV v φ = mvOne := by
  simp only [S5Model.modelsFormula_iff, LFunctionalAlgebra.truthValue_toS5Model]
  exact ⟨fun h ↦ LFunctionalAlgebra.Carrier.ext h,
    fun h x ↦ by rw [h, LFunctionalAlgebra.Carrier.mvOne_apply]⟩

/-- Concrete `ℒ`-functional algebra on `K.X → C` generated by the truth-value functions of a
safe S5 structure `K` over an MV-chain `C`. -/
noncomputable def S5Model.IsSafe.toLFunctionalAlgebra.{u, v, w} {P : Type u} {C : Type w}
    [MVAlgebra C] {K : S5Model.{u, w, v} P C} (hK : K.IsSafe) (hC : IsMVChain C) :
    @LFunctionalAlgebra K.X C K.nonempty_X _ where
  isMVChain := hC
  toMVSubalgebra :=
    { carrier := Set.range hK.truthValue
      mvZero_mem' := ⟨.bot, funext fun x ↦ hK.truthValue_bot x⟩
      mvNeg_mem' := by rintro _ ⟨φ, rfl⟩; exact ⟨.neg φ, funext fun x ↦ hK.truthValue_neg φ x⟩
      mvAdd_mem' := by
        rintro _ _ ⟨φ, rfl⟩ ⟨ψ, rfl⟩
        refine ⟨.impl (.neg φ) ψ, funext fun x ↦ ?_⟩
        rw [hK.truthValue_impl, hK.truthValue_neg, mvImp_def, mvNeg_neg]; rfl }
  mExistsFun u := ⟨hK.truthValue (.dia (Classical.choose u.2)), ⟨_, rfl⟩⟩
  mForallFun u := ⟨hK.truthValue (.box (Classical.choose u.2)), ⟨_, rfl⟩⟩
  isMVLUB_mExists u x := by
    let φ := Classical.choose u.2
    have hφ : hK.truthValue φ = u.1 := Classical.choose_spec u.2
    have hrange : Set.range (u.1 : K.X → C) = Set.range (hK.truthValue φ) :=
      congrArg Set.range hφ.symm
    rw [isMVLUB_iff_isLUB, hrange, ← Set.range_comp]
    exact hK.isLUB_truthValue_dia φ x
  isMVGLB_mForall u x := by
    let φ := Classical.choose u.2
    have hφ : hK.truthValue φ = u.1 := Classical.choose_spec u.2
    have hrange : Set.range (u.1 : K.X → C) = Set.range (hK.truthValue φ) :=
      congrArg Set.range hφ.symm
    rw [isMVGLB_iff_isGLB, hrange, ← Set.range_comp]
    exact hK.isGLB_truthValue_box φ x

/-- Canonical valuation into `hK.toLFunctionalAlgebra hC` induced by a safe model `K`. -/
noncomputable def S5Model.IsSafe.toLFunctionalValuation.{u, v, w} {P : Type u} {C : Type w}
    [MVAlgebra C] {K : S5Model.{u, w, v} P C} (hK : K.IsSafe) (hC : IsMVChain C) :
    P → (hK.toLFunctionalAlgebra hC).Carrier :=
  fun p ↦ ⟨⟨hK.truthValue (.atom p), ⟨.atom p, rfl⟩⟩⟩

/-- Algebraic evaluation under `hK.toLFunctionalValuation hC` reproduces `hK.truthValue`. -/
theorem S5Model.IsSafe.evalMMV_toLFunctionalValuation.{u, v, w} {P : Type u} {C : Type w}
    [MVAlgebra C] {K : S5Model.{u, w, v} P C} (hK : K.IsSafe) (hC : IsMVChain C)
    (φ : S5Formula P) (x : K.X) :
    S5Formula.evalMMV (hK.toLFunctionalValuation hC) φ x = hK.truthValue φ x := by
  let _ : Nonempty K.X := K.nonempty_X
  induction φ generalizing x with
  | atom p => rw [S5Formula.evalMMV_atom]; rfl
  | bot => rw [S5Formula.evalMMV_bot]; exact (hK.truthValue_bot x).symm
  | conj φ ψ ih₁ ih₂ =>
    rw [S5Formula.evalMMV_conj, LFunctionalAlgebra.Carrier.mvMul_apply, ih₁ x, ih₂ x,
      hK.truthValue_conj]
  | impl φ ψ ih₁ ih₂ =>
    rw [S5Formula.evalMMV_impl, LFunctionalAlgebra.Carrier.mvImp_apply, ih₁ x, ih₂ x,
      hK.truthValue_impl]
  | box φ ih =>
    let F := hK.toLFunctionalAlgebra hC
    have h1 : IsMVGLB (Set.range (⇑(S5Formula.evalMMV (hK.toLFunctionalValuation hC) φ)))
        ((mForall (S5Formula.evalMMV (hK.toLFunctionalValuation hC) φ)) x) :=
      F.isMVGLB_mForall (S5Formula.evalMMV (hK.toLFunctionalValuation hC) φ).val x
    have h2 : IsMVGLB (Set.range (hK.truthValue φ)) (hK.truthValue (.box φ) x) := by
      rw [isMVGLB_iff_isGLB, ← Set.range_comp]; exact hK.isGLB_truthValue_box φ x
    have hrange : Set.range (⇑(S5Formula.evalMMV (hK.toLFunctionalValuation hC) φ)) =
        Set.range (hK.truthValue φ) :=
      Set.ext fun c ↦ exists_congr fun y ↦ by rw [ih y]
    rw [S5Formula.evalMMV_box]; exact h1.unique (hrange ▸ h2)
  | dia φ ih =>
    let F := hK.toLFunctionalAlgebra hC
    have h1 : IsMVLUB (Set.range (⇑(S5Formula.evalMMV (hK.toLFunctionalValuation hC) φ)))
        ((mExists (S5Formula.evalMMV (hK.toLFunctionalValuation hC) φ)) x) :=
      F.isMVLUB_mExists (S5Formula.evalMMV (hK.toLFunctionalValuation hC) φ).val x
    have h2 : IsMVLUB (Set.range (hK.truthValue φ)) (hK.truthValue (.dia φ) x) := by
      rw [isMVLUB_iff_isLUB, ← Set.range_comp]; exact hK.isLUB_truthValue_dia φ x
    have hrange : Set.range (⇑(S5Formula.evalMMV (hK.toLFunctionalValuation hC) φ)) =
        Set.range (hK.truthValue φ) :=
      Set.ext fun c ↦ exists_congr fun y ↦ by rw [ih y]
    rw [S5Formula.evalMMV_dia]; exact h1.unique (hrange ▸ h2)

/-- Agreement between the explicit `FunctionalMMV.ofUnitInterval X` instance and the global
`FunctionalMMV.instMonadicMVAlgebraUnitInterval` instance on `StandardFunctionalMMV X`. -/
theorem FunctionalMMV.ofUnitInterval_eq_inst (X : Type*) :
    FunctionalMMV.ofUnitInterval X = FunctionalMMV.instMonadicMVAlgebraUnitInterval :=
  MonadicMVAlgebra.ext_inst rfl
    (FunctionalMMV.mExists_ofUnitInterval_eq X)
    (FunctionalMMV.mForall_ofUnitInterval_eq X)

/-- `S5Formula.evalMMV` in `StandardFunctionalMMV X` agrees under `FunctionalMMV.ofUnitInterval X`
and `FunctionalMMV.instMonadicMVAlgebraUnitInterval`. -/
theorem evalMMV_ofUnitInterval_eq.{u, v} {P : Type u} {X : Type v}
    (v : P → StandardFunctionalMMV X) (φ : S5Formula P) :
    @S5Formula.evalMMV P (StandardFunctionalMMV X) (FunctionalMMV.ofUnitInterval X) v φ =
      S5Formula.evalMMV v φ := by
  rw [FunctionalMMV.ofUnitInterval_eq_inst X]

/-- Standard `[0, 1]_Ł`-valued S5 model induced by a valuation `v : P → StandardFunctionalMMV X`. -/
abbrev standardFunctionalToS5Model.{u, v} {P : Type u} {X : Type v} [Nonempty X]
    (v : P → StandardFunctionalMMV X) : S5Model.{u, 0, v} P unitInterval where
  X := X
  nonempty_X := inferInstance
  e x p := v p x

theorem standardFunctionalToS5Model_def.{u, v} {P : Type u} {X : Type v} [Nonempty X]
    (v : P → StandardFunctionalMMV X) :
    standardFunctionalToS5Model v = ⟨X, inferInstance, fun x p ↦ v p x⟩ := by rfl

theorem standardFunctionalToS5Model_e.{u, v} {P : Type u} {X : Type v}
    [Nonempty X] (v : P → StandardFunctionalMMV X) (x : X) (p : P) :
    (standardFunctionalToS5Model v).e x p = v p x := by rfl

/-- Truth values in `standardFunctionalToS5Model v` agree pointwise with `S5Formula.evalMMV v`. -/
theorem truthValue_standardFunctionalToS5Model.{u, v} {P : Type u} {X : Type v} [Nonempty X]
    (v : P → StandardFunctionalMMV X) (φ : S5Formula P) (x : X) :
    (S5Model.isSafe_unitInterval (standardFunctionalToS5Model v)).truthValue φ x =
      S5Formula.evalMMV v φ x := by
  induction φ generalizing x with
  | atom p =>
    rw [S5Model.IsSafe.truthValue_atom, standardFunctionalToS5Model_e, S5Formula.evalMMV_atom]
  | bot => rw [S5Model.IsSafe.truthValue_bot, S5Formula.evalMMV_bot, FunctionalMMV.mvZero_apply]
  | conj φ ψ ih₁ ih₂ =>
    rw [S5Model.IsSafe.truthValue_conj, S5Formula.evalMMV_conj, FunctionalMMV.mvMul_apply,
      ih₁ x, ih₂ x]
  | impl φ ψ ih₁ ih₂ =>
    rw [S5Model.IsSafe.truthValue_impl, S5Formula.evalMMV_impl, FunctionalMMV.mvImp_apply,
      ih₁ x, ih₂ x]
  | box φ ih =>
    rw [S5Model.IsSafe.truthValue_unitInterval_box, S5Formula.evalMMV_box,
      FunctionalMMV.mForall_unitInterval_apply]
    exact iInf_congr ih
  | dia φ ih =>
    rw [S5Model.IsSafe.truthValue_unitInterval_dia, S5Formula.evalMMV_dia,
      FunctionalMMV.mExists_unitInterval_apply]
    exact iSup_congr ih

/-- Truth values in `standardFunctionalToS5Model v` agree with `S5Formula.evalMMV` evaluated using
`FunctionalMMV.ofUnitInterval X`. -/
theorem truthValue_standardFunctionalToS5Model_ofUnitInterval.{u, v} {P : Type u} {X : Type v}
    [Nonempty X] (v : P → StandardFunctionalMMV X) (φ : S5Formula P) (x : X) :
    (S5Model.isSafe_unitInterval (standardFunctionalToS5Model v)).truthValue φ x =
      (@S5Formula.evalMMV P (StandardFunctionalMMV X) (FunctionalMMV.ofUnitInterval X) v φ) x := by
  rw [evalMMV_ofUnitInterval_eq, truthValue_standardFunctionalToS5Model]

/-- Extract the standard functional valuation `P → StandardFunctionalMMV K.X` from a `[0, 1]_Ł`
S5 structure `K`. -/
def S5Model.toStandardValuation.{u, v} {P : Type u} (K : S5Model.{u, 0, v} P unitInterval) :
    P → StandardFunctionalMMV K.X :=
  fun p ↦ ⟨fun x ↦ K.e x p⟩

theorem S5Model.toStandardValuation_def.{u, v} {P : Type u} (K : S5Model.{u, 0, v} P unitInterval) :
    K.toStandardValuation = fun p ↦ ⟨fun x ↦ K.e x p⟩ := by rfl

@[simp, grind =] theorem S5Model.toStandardValuation_apply.{u, v} {P : Type u}
    (K : S5Model.{u, 0, v} P unitInterval) (p : P) (x : K.X) :
    K.toStandardValuation p x = K.e x p := by rfl

/-- Relational truth values in any safe `[0, 1]_Ł` model `K` equal `S5Formula.evalMMV` under
`K.toStandardValuation`. -/
theorem S5Model.IsSafe.truthValue_eq_evalMMV_toStandardValuation.{u, v} {P : Type u}
    (K : S5Model.{u, 0, v} P unitInterval) (hK : K.IsSafe) (φ : S5Formula P) (x : K.X) :
    hK.truthValue φ x = S5Formula.evalMMV K.toStandardValuation φ x := by
  rcases K with ⟨X, hX, e⟩
  have heq : (⟨X, hX, e⟩ : S5Model.{u, 0, v} P unitInterval).toStandardValuation =
      fun p ↦ ⟨fun x ↦ e x p⟩ := rfl
  rw [heq]
  exact truthValue_standardFunctionalToS5Model (fun p ↦ ⟨fun x ↦ e x p⟩) φ x

private abbrev pullWorldsModel.{u, v, w} {P : Type u} {X : Type v} {Y : Type w}
    [Nonempty Y] (g : Y → X) (v : P → StandardFunctionalMMV X) :
    S5Model.{u, 0, w} P unitInterval :=
  ⟨Y, inferInstance, fun y p ↦ v p (g y)⟩

private theorem truthValue_pullWorldsModel.{u, v, w} {P : Type u} {X : Type v} {Y : Type w}
    [Nonempty Y] (g : Y → X) (hg : Function.Surjective g)
    (v : P → StandardFunctionalMMV X) (φ : S5Formula P) (y : Y) :
    (S5Model.isSafe_unitInterval (pullWorldsModel g v)).truthValue φ y =
      S5Formula.evalMMV v φ (g y) := by
  induction φ generalizing y with
  | atom p => rw [S5Model.IsSafe.truthValue_atom, S5Formula.evalMMV_atom]
  | bot => rw [S5Model.IsSafe.truthValue_bot, S5Formula.evalMMV_bot, FunctionalMMV.mvZero_apply]
  | conj φ ψ ih₁ ih₂ =>
    rw [S5Model.IsSafe.truthValue_conj, S5Formula.evalMMV_conj, FunctionalMMV.mvMul_apply,
      ih₁ y, ih₂ y]
  | impl φ ψ ih₁ ih₂ =>
    rw [S5Model.IsSafe.truthValue_impl, S5Formula.evalMMV_impl, FunctionalMMV.mvImp_apply,
      ih₁ y, ih₂ y]
  | box φ ih =>
    rw [S5Model.IsSafe.truthValue_unitInterval_box, S5Formula.evalMMV_box,
      FunctionalMMV.mForall_unitInterval_apply]
    refine le_antisymm ?_
      (le_iInf fun y' ↦ (iInf_le (fun x ↦ S5Formula.evalMMV v φ x) (g y')).trans_eq (ih y').symm)
    refine le_iInf fun x' ↦ ?_
    obtain ⟨y', rfl⟩ := hg x'
    exact (iInf_le _ y').trans_eq (ih y')
  | dia φ ih =>
    rw [S5Model.IsSafe.truthValue_unitInterval_dia, S5Formula.evalMMV_dia,
      FunctionalMMV.mExists_unitInterval_apply]
    refine le_antisymm
      (iSup_le fun y' ↦ (ih y').le.trans (le_iSup (fun x ↦ S5Formula.evalMMV v φ x) (g y'))) ?_
    refine iSup_le fun x' ↦ ?_
    obtain ⟨y', rfl⟩ := hg x'
    exact (ih y').symm.le.trans (le_iSup _ y')

/-- **Theorem 2.11(1)** (`main.tex` lines 297–303): `S5(ℒ)` is strongly complete with respect to
`S5(𝕄𝕍_to)`, i.e., `Γ ⊢_{S5(ℒ)} φ ↔ Γ ⊨_{S5(𝕄𝕍_to)} φ` for arbitrary theories `Γ`. -/
theorem S5Provable.iff_s5EntailsMVTo.{u} {P : Type u} {Γ : Set (S5Formula P)} {φ : S5Formula P} :
    S5Provable Γ φ ↔ S5EntailsMVTo Γ φ := by
  refine ⟨S5Provable.sound_mvTo, fun hent ↦ ?_⟩
  rw [s5EntailsMVTo_iff] at hent
  by_contra hnot
  have hne : S5AxLindenbaum.mk (∅ : Set (S5Formula P)) Γ φ ≠ mvOne := fun h1 ↦
    hnot (s5Provable_iff.mpr (S5AxLindenbaum.mk_eq_mvOne_iff.mp h1))
  obtain ⟨c, hc_fsi, hc_sep⟩ := exists_fsi_quotient_separating hne
  obtain ⟨X, C, hX, instC, F, _, ⟨iso⟩⟩ := fsi_iso_lFunctionalWithWitnesses hc_fsi
  let _ : Nonempty X := hX
  let _ : MVAlgebra C := instC
  let v : P → F.Carrier := fun p ↦ iso (c.quotientMkHom (S5AxLindenbaum.mk ∅ Γ (.atom p)))
  have hv_eval (ψ : S5Formula P) :
      S5Formula.evalMMV v ψ = iso (c.quotientMk (S5AxLindenbaum.mk ∅ Γ ψ)) := by
    have hv_eq : v = (iso.toMonadicMVHom.comp c.quotientMkHom) ∘
        (fun p ↦ S5AxLindenbaum.mk ∅ Γ (.atom p)) :=
      funext fun p ↦ (iso.toMonadicMVHom_apply _).symm.trans
        (MonadicMVHom.comp_apply iso.toMonadicMVHom c.quotientMkHom _).symm
    rw [hv_eq, ← MonadicMVHom.map_evalMMV, S5AxLindenbaum.evalMMV_mk_atom,
      MonadicMVHom.comp_apply, iso.toMonadicMVHom_apply, c.quotientMkHom_apply]
  have hmod : (F.toS5Model v).IsModelOf (F.isSafe_toS5Model v) Γ := by
    rw [F.isModelOf_toS5Model_iff]
    intro ψ hψ
    rw [hv_eval ψ, S5AxLindenbaum.mk_eq_mvOne_iff.mpr (.hyp hψ), ← c.quotientMkHom_apply,
      c.quotientMkHom.map_mvOne, iso.map_mvOne]
  have hφ := (F.modelsFormula_toS5Model_iff v).mp (hent C F.isMVChain (F.toS5Model v)
    (F.isSafe_toS5Model v) hmod)
  rw [hv_eval φ] at hφ
  exact hc_sep (iso.injective (hφ.trans (iso.map_mvOne.symm.trans
    (congrArg iso (c.quotientMkHom_apply mvOne ▸ c.quotientMkHom.map_mvOne.symm)))))

end BridgesAndMVToCompleteness

/-! ### Section 2: Syntactic Term/Quasi-Identity Bridge and Theorem 2.12 -/

section FinitaryGeneralCompleteness

/-- Translate an `S5Formula P` into a first-order term in `monadicMVLanguage.Term P`. -/
def S5Formula.toMMVTerm.{u} {P : Type u} : S5Formula P → monadicMVLanguage.Term P
  | .atom p => Term.var p
  | .bot => mmvZeroTerm
  | .conj φ ψ => mmvMulTerm (toMMVTerm φ) (toMMVTerm ψ)
  | .impl φ ψ => mmvImpTerm (toMMVTerm φ) (toMMVTerm ψ)
  | .box φ => mmvForallTerm (toMMVTerm φ)
  | .dia φ => mmvExistsTerm (toMMVTerm φ)

@[simp, grind =] theorem S5Formula.toMMVTerm_atom.{u} {P : Type u} (p : P) :
    (S5Formula.atom p).toMMVTerm = Term.var p := by rfl
@[simp, grind =] theorem S5Formula.toMMVTerm_bot.{u} {P : Type u} :
    (S5Formula.bot : S5Formula P).toMMVTerm = mmvZeroTerm := by rfl
@[simp, grind =] theorem S5Formula.toMMVTerm_conj.{u} {P : Type u} (φ ψ : S5Formula P) :
    (S5Formula.conj φ ψ).toMMVTerm = mmvMulTerm φ.toMMVTerm ψ.toMMVTerm := by rfl
@[simp, grind =] theorem S5Formula.toMMVTerm_impl.{u} {P : Type u} (φ ψ : S5Formula P) :
    (S5Formula.impl φ ψ).toMMVTerm = mmvImpTerm φ.toMMVTerm ψ.toMMVTerm := by rfl
@[simp, grind =] theorem S5Formula.toMMVTerm_box.{u} {P : Type u} (φ : S5Formula P) :
    (S5Formula.box φ).toMMVTerm = mmvForallTerm φ.toMMVTerm := by rfl
@[simp, grind =] theorem S5Formula.toMMVTerm_dia.{u} {P : Type u} (φ : S5Formula P) :
    (S5Formula.dia φ).toMMVTerm = mmvExistsTerm φ.toMMVTerm := by rfl

/-- Realizing `φ.toMMVTerm` in any `MonadicMVAlgebra A` coincides with `S5Formula.evalMMV`. -/
@[simp, grind =] theorem S5Formula.realize_toMMVTerm.{u, v} {P : Type u} {A : Type v}
    [MonadicMVAlgebra A] (v : P → A) (φ : S5Formula P) :
    φ.toMMVTerm.realize v = S5Formula.evalMMV v φ := by
  induction φ with
  | atom _ | bot => simp
  | conj _ _ ih₁ ih₂ | impl _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box _ ih | dia _ ih => simp [ih]

private def S5Formula.toMMVTermWith.{u} {P : Type u} {n : ℕ} (idx : P → Fin n) :
    S5Formula P → monadicMVLanguage.Term (Fin n)
  | .atom p => Term.var (idx p)
  | .bot => mmvZeroTerm
  | .conj φ ψ => mmvMulTerm (toMMVTermWith idx φ) (toMMVTermWith idx ψ)
  | .impl φ ψ => mmvImpTerm (toMMVTermWith idx φ) (toMMVTermWith idx ψ)
  | .box φ => mmvForallTerm (toMMVTermWith idx φ)
  | .dia φ => mmvExistsTerm (toMMVTermWith idx φ)

private theorem S5Formula.realize_toMMVTermWith.{u, v} {P : Type u} {A : Type v}
    [MonadicMVAlgebra A] {n : ℕ} (idx : P → Fin n) (w : Fin n → A) (φ : S5Formula P) :
    (φ.toMMVTermWith idx).realize w = S5Formula.evalMMV (w ∘ idx) φ := by
  induction φ with
  | atom _ | bot => simp [toMMVTermWith]
  | conj _ _ ih₁ ih₂ | impl _ _ ih₁ ih₂ => simp [toMMVTermWith, ih₁, ih₂]
  | box _ ih | dia _ ih => simp [toMMVTermWith, ih]

/-- Finite set of propositional variables occurring in an `S5Formula P`. -/
def S5Formula.atoms.{u} {P : Type u} [DecidableEq P] : S5Formula P → Finset P
  | .atom p => {p}
  | .bot => ∅
  | .conj φ ψ => φ.atoms ∪ ψ.atoms
  | .impl φ ψ => φ.atoms ∪ ψ.atoms
  | .box φ => φ.atoms
  | .dia φ => φ.atoms

@[simp, grind =] theorem S5Formula.atoms_atom.{u} {P : Type u} [DecidableEq P] (p : P) :
    (S5Formula.atom p).atoms = {p} := by rfl
@[simp, grind =] theorem S5Formula.atoms_bot.{u} {P : Type u} [DecidableEq P] :
    (S5Formula.bot : S5Formula P).atoms = ∅ := by rfl
@[simp, grind =] theorem S5Formula.atoms_conj.{u} {P : Type u} [DecidableEq P]
    (φ ψ : S5Formula P) : (S5Formula.conj φ ψ).atoms = φ.atoms ∪ ψ.atoms := by rfl
@[simp, grind =] theorem S5Formula.atoms_impl.{u} {P : Type u} [DecidableEq P]
    (φ ψ : S5Formula P) : (S5Formula.impl φ ψ).atoms = φ.atoms ∪ ψ.atoms := by rfl
@[simp, grind =] theorem S5Formula.atoms_box.{u} {P : Type u} [DecidableEq P] (φ : S5Formula P) :
    (S5Formula.box φ).atoms = φ.atoms := by rfl
@[simp, grind =] theorem S5Formula.atoms_dia.{u} {P : Type u} [DecidableEq P] (φ : S5Formula P) :
    (S5Formula.dia φ).atoms = φ.atoms := by rfl

/-- `S5Formula.evalMMV` depends only on the values of the valuation on `φ.atoms`. -/
theorem S5Formula.evalMMV_eq_of_eqOn_atoms.{u, v} {P : Type u} [DecidableEq P] {A : Type v}
    [MonadicMVAlgebra A] {v₁ v₂ : P → A} (φ : S5Formula P)
    (h : ∀ p ∈ φ.atoms, v₁ p = v₂ p) :
    S5Formula.evalMMV v₁ φ = S5Formula.evalMMV v₂ φ := by
  induction φ with
  | atom p => rw [evalMMV_atom, evalMMV_atom]; exact h p (Finset.mem_singleton_self p)
  | bot => rw [evalMMV_bot, evalMMV_bot]
  | conj φ ψ ih₁ ih₂ =>
    simp only [evalMMV_conj]
    rw [ih₁ fun p hp ↦ h p (Finset.mem_union_left _ hp),
      ih₂ fun p hp ↦ h p (Finset.mem_union_right _ hp)]
  | impl φ ψ ih₁ ih₂ =>
    simp only [evalMMV_impl]
    rw [ih₁ fun p hp ↦ h p (Finset.mem_union_left _ hp),
      ih₂ fun p hp ↦ h p (Finset.mem_union_right _ hp)]
  | box φ ih => simp only [evalMMV_box]; rw [ih h]
  | dia φ ih => simp only [evalMMV_dia]; rw [ih h]

private noncomputable def s5AtomSet.{u} {P : Type u} [DecidableEq P]
    (l : List (S5Formula P)) (φ : S5Formula P) : Finset P :=
  φ.atoms ∪ l.foldr (fun ψ acc ↦ ψ.atoms ∪ acc) ∅

private theorem atoms_subset_s5AtomSet_conc.{u} {P : Type u} [DecidableEq P]
    (l : List (S5Formula P)) (φ : S5Formula P) : φ.atoms ⊆ s5AtomSet l φ :=
  Finset.subset_union_left

private theorem atoms_subset_s5AtomSet_mem.{u} {P : Type u} [DecidableEq P]
    {l : List (S5Formula P)} {φ ψ : S5Formula P} (hψ : ψ ∈ l) :
    ψ.atoms ⊆ s5AtomSet l φ := by
  refine Finset.Subset.trans ?_ Finset.subset_union_right
  induction l with
  | nil => cases hψ
  | cons χ l ih =>
    rcases List.mem_cons.mp hψ with rfl | hmem
    · exact Finset.subset_union_left
    · exact Finset.Subset.trans (ih hmem) Finset.subset_union_right

/-- Encode a finitary modal consequence `l ⊢ φ` over arbitrary variables `P` as a finitary
`monadicMVLanguage.QuasiIdentity` with finite variable arity. -/
noncomputable def s5ListToQuasiIdentity.{u} {P : Type u} (l : List (S5Formula P))
    (φ : S5Formula P) : monadicMVLanguage.QuasiIdentity := by
  classical
  let s := s5AtomSet l φ
  let e : s ≃ Fin s.card := s.equivFin
  let idx : P → Fin (s.card + 1) := fun p ↦ if hp : p ∈ s then (e ⟨p, hp⟩).succ else 0
  exact ⟨s.card + 1, l.map (fun ψ ↦ (ψ.toMMVTermWith idx, mmvOneTerm)),
    φ.toMMVTermWith idx, mmvOneTerm⟩

/-- Exact semantic equivalence between `s5ListToQuasiIdentity l φ` holding in `A` and
`S5Formula.evalMMV` consequence over `A`. -/
theorem s5ListToQuasiIdentity_holds_iff.{u, v} {P : Type u} {A : Type v} [MonadicMVAlgebra A]
    (l : List (S5Formula P)) (φ : S5Formula P) :
    (s5ListToQuasiIdentity l φ).Holds A ↔
      ∀ v : P → A, (∀ ψ ∈ l, S5Formula.evalMMV v ψ = mvOne) →
        S5Formula.evalMMV v φ = mvOne := by
  classical
  dsimp only [s5ListToQuasiIdentity]
  let s := s5AtomSet l φ
  let e : s ≃ Fin s.card := s.equivFin
  let idx : P → Fin (s.card + 1) := fun p ↦ if hp : p ∈ s then (e ⟨p, hp⟩).succ else 0
  rw [QuasiIdentity.holds_iff]
  refine ⟨fun hq v hv ↦ ?_, fun hall w hw ↦ ?_⟩
  · let w : Fin (s.card + 1) → A := Fin.cons mvZero (fun i ↦ v (e.symm i).1)
    have hw_idx (p : P) (hp : p ∈ s) : (w ∘ idx) p = v p := by
      simp [Function.comp_apply, idx, hp, w]
    have hconc := hq w fun pr hpr ↦ by
      obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hpr
      rw [S5Formula.realize_toMMVTermWith, realize_mmvOneTerm,
        S5Formula.evalMMV_eq_of_eqOn_atoms ψ fun p hp ↦
          hw_idx p (atoms_subset_s5AtomSet_mem hψ hp),
        hv ψ hψ]
    rw [S5Formula.realize_toMMVTermWith, realize_mmvOneTerm,
      S5Formula.evalMMV_eq_of_eqOn_atoms φ fun p hp ↦
        hw_idx p (atoms_subset_s5AtomSet_conc l φ hp)] at hconc
    exact hconc
  · rw [S5Formula.realize_toMMVTermWith, realize_mmvOneTerm]
    refine hall (w ∘ idx) fun ψ hψ ↦ ?_
    have hpr := hw (ψ.toMMVTermWith idx, mmvOneTerm) (List.mem_map.mpr ⟨ψ, hψ, rfl⟩)
    rwa [S5Formula.realize_toMMVTermWith, realize_mmvOneTerm] at hpr

/-- **Theorem 2.12 (Finset form)** (`main.tex` lines 307–315): `S5(ℒ)` is finitely strongly
complete with respect to `S5([0, 1]_Ł)` for every finite premise set `Γ : Finset (S5Formula P)`. -/
theorem S5Provable.iff_s5EntailsStd_of_finset.{u} {P : Type u} (Γ : Finset (S5Formula P))
    (φ : S5Formula P) :
    S5Provable (Γ : Set (S5Formula P)) φ ↔ S5EntailsStd (Γ : Set (S5Formula P)) φ := by
  refine ⟨S5Provable.sound_std, fun hent ↦ ?_⟩
  rw [s5EntailsStd_iff] at hent
  rw [S5Provable.iff_forall_evalMMV_eq_one]
  intro B _ v hv
  have hqB : (s5ListToQuasiIdentity Γ.toList φ).Holds B := by
    refine (generatesQuasivariety_iff.mp mmv_generated_by_countable_standard.{u}).2
      _ (fun _ ↦ ?_) B (mmvVariety_models_of_monadicMVAlgebra B)
    rw [s5ListToQuasiIdentity_holds_iff]
    intro w hw
    refine FunctionalMMV.ext fun n ↦ ?_
    let g : ULift.{u} ℕ → ℕ := ULift.down
    have hg : Function.Surjective g := fun k ↦ ⟨ULift.up k, rfl⟩
    let K := pullWorldsModel (P := P) g w
    have hK := S5Model.isSafe_unitInterval K
    have hmod : K.IsModelOf hK (Γ : Set (S5Formula P)) := by
      rw [S5Model.isModelOf_iff]
      intro ψ hψ y
      rw [truthValue_pullWorldsModel g hg w ψ y,
        hw ψ (Finset.mem_toList.mpr hψ), FunctionalMMV.mvOne_apply]
    have hφ := (S5Model.modelsFormula_iff hK).mp (hent K hK hmod) (ULift.up n)
    rwa [truthValue_pullWorldsModel g hg w φ (ULift.up n)] at hφ
  exact (s5ListToQuasiIdentity_holds_iff Γ.toList φ).mp hqB v fun ψ hψ ↦
    hv ψ (Finset.mem_toList.mp hψ)

/-- **Theorem 2.12** (`main.tex` lines 307–315): `S5(ℒ)` is finitely strongly complete with
respect to `S5([0, 1]_Ł)` for every finite set of premises `Γ`. -/
theorem S5Provable.iff_s5EntailsStd_of_finite.{u} {P : Type u} {Γ : Set (S5Formula P)}
    (hΓ : Γ.Finite) {φ : S5Formula P} :
    S5Provable Γ φ ↔ S5EntailsStd Γ φ := by
  rw [← hΓ.coe_toFinset]
  exact S5Provable.iff_s5EntailsStd_of_finset hΓ.toFinset φ

/-- **Weak standard completeness** (Rutledge 1959; corollary of Theorem 2.12): `∅ ⊢_{S5(ℒ)} φ`
if and only if `∅ ⊨_{S5([0, 1]_Ł)} φ`. -/
theorem S5Provable.iff_s5EntailsStd_empty.{u} {P : Type u} {φ : S5Formula P} :
    S5Provable (∅ : Set (S5Formula P)) φ ↔ S5EntailsStd (∅ : Set (S5Formula P)) φ := by
  simpa using S5Provable.iff_s5EntailsStd_of_finset (∅ : Finset (S5Formula P)) φ

private theorem coe_mvNSMul_unitInterval (n : ℕ) (y : unitInterval) :
    ((mvNSMul n y : unitInterval) : ℝ) = min ((n : ℝ) * (y : ℝ)) 1 := by
  induction n with
  | zero => simp [coe_mvZero_icc]
  | succ n ih =>
    rw [mvNSMul_succ, coe_mvAdd_icc, ih]
    change min (min ((n : ℝ) * (y : ℝ)) 1 + (y : ℝ)) 1 = min (((n + 1 : ℕ) : ℝ) * (y : ℝ)) 1
    have hy0 : (0 : ℝ) ≤ (y : ℝ) := y.2.1
    rcases le_total ((n : ℝ) * (y : ℝ)) 1 with h | h
    · rw [min_eq_left h]; congr 1; push_cast; ring
    · rw [min_eq_right h, min_eq_right (le_add_of_nonneg_right hy0),
        min_eq_right (by push_cast; linarith)]

private theorem unitInterval_mvPow_eq_zero_of_ne_one {w : unitInterval} (hw : w ≠ mvOne) :
    ∃ n : ℕ, mvPow w n = mvZero := by
  have hw_lt : (w : ℝ) < 1 :=
    lt_of_le_of_ne w.2.2 fun h ↦ hw (Subtype.ext (h.trans (coe_mvOne_icc).symm))
  have hy_pos : (0 : ℝ) < ((mvNeg w : unitInterval) : ℝ) := by
    rw [coe_mvNeg_icc]; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ((mvNeg w : unitInterval) : ℝ))
  have hn_ge : 1 ≤ (n : ℝ) * ((mvNeg w : unitInterval) : ℝ) :=
    (div_lt_iff₀ hy_pos).mp hn |>.le
  refine ⟨n, ?_⟩
  have hns : mvNSMul n (mvNeg w) = mvOne := by
    apply Subtype.ext
    rw [coe_mvNSMul_unitInterval, coe_mvOne_icc]
    exact min_eq_right hn_ge
  rw [← mvNeg_neg (mvPow w n), mvNeg_mvPow, hns, mvNeg_one]

private def punitEval.{u, v} {P : Type u} {A : Type v} [MVAlgebra A] (v : P → A) :
    S5Formula P → A
  | .atom p => v p
  | .bot => mvZero
  | .conj φ ψ => mvMul (punitEval v φ) (punitEval v ψ)
  | .impl φ ψ => mvImp (punitEval v φ) (punitEval v ψ)
  | .box φ => punitEval v φ
  | .dia φ => punitEval v φ

private theorem punitEval_pow.{u, v} {P : Type u} {A : Type v} [MVAlgebra A] (v : P → A)
    (φ : S5Formula P) (n : ℕ) : punitEval v (.pow φ n) = mvPow (punitEval v φ) n := by
  induction n with
  | zero => simp [punitEval, S5Formula.top_def, mvImp_self, mvPow_zero]
  | succ n ih => simp [punitEval, mvPow_succ, ih]

private theorem punit_hasTruthValue_punitEval.{u, v} {P : Type u} {A : Type v} [MVAlgebra A]
    (v : P → A) (φ : S5Formula P) :
    ({ X := PUnit, nonempty_X := ⟨PUnit.unit⟩, e := fun _ p ↦ v p } :
      S5Model.{u, v, 0} P A).HasTruthValue φ (fun _ ↦ punitEval v φ) := by
  induction φ with
  | atom p => exact .atom p
  | bot => exact .bot
  | conj _ _ ih₁ ih₂ => exact .conj ih₁ ih₂
  | impl _ _ ih₁ ih₂ => exact .impl ih₁ ih₂
  | box φ ih =>
    refine .box (punitEval v φ) ih ?_
    have hr : Set.range (toAsResiduatedLattice ∘ fun _ : PUnit ↦ punitEval v φ) =
        {toAsResiduatedLattice (punitEval v φ)} := by
      ext z; simp [eq_comm]
    rw [hr]; exact isGLB_singleton
  | dia φ ih =>
    refine .dia (punitEval v φ) ih ?_
    have hr : Set.range (toAsResiduatedLattice ∘ fun _ : PUnit ↦ punitEval v φ) =
        {toAsResiduatedLattice (punitEval v φ)} := by
      ext z; simp [eq_comm]
    rw [hr]; exact isLUB_singleton

/-- **Failure of unrestricted strong standard completeness** (`main.tex` lines 79–80 & 428):
with infinite premises `Γ := {p → q^n | n : ℕ}` and `φ := p → (p * q)`, we have
`Γ ⊨_{S5([0, 1]_Ł)} φ` (by Archimedeanity of `[0, 1]_Ł`) whereas `Γ ⊬_{S5(ℒ)} φ` (refuted in a
single-world model over Chang's non-Archimedean MV-chain). -/
theorem S5EntailsStd_not_implies_s5Provable :
    ∃ (Γ : Set (S5Formula (Fin 2))) (φ : S5Formula (Fin 2)),
      S5EntailsStd Γ φ ∧ ¬ S5Provable Γ φ := by
  let Γ : Set (S5Formula (Fin 2)) := Set.range fun n : ℕ ↦ .impl (.atom 0) (.pow (.atom 1) n)
  let φ : S5Formula (Fin 2) := .impl (.atom 0) (.conj (.atom 0) (.atom 1))
  refine ⟨Γ, φ, ?_, ?_⟩
  · rw [s5EntailsStd_iff]
    intro K hK hmod
    rw [S5Model.modelsFormula_iff hK]
    intro x
    rw [hK.truthValue_impl, hK.truthValue_conj, hK.truthValue_atom, hK.truthValue_atom,
      ← mvLe_iff_mvImp_eq_one]
    by_cases hw : K.e x 1 = mvOne
    · rw [hw, mvMul_one]; exact mvLe_refl _
    · obtain ⟨n, hn⟩ := unitInterval_mvPow_eq_zero_of_ne_one hw
      have hmem := (S5Model.isModelOf_iff hK).mp hmod
        (.impl (.atom 0) (.pow (.atom 1) n)) ⟨n, rfl⟩ x
      rw [hK.truthValue_impl, hK.truthValue_pow, hK.truthValue_atom, hK.truthValue_atom, hn,
        mvImp_zero] at hmem
      have hu0 : K.e x 0 = mvZero := by
        have h := congrArg mvNeg hmem; rwa [mvNeg_neg, mvNeg_one] at h
      rw [hu0]; exact zero_mvLe _
  · intro hprov
    let v : Fin 2 → ChangChain := fun i ↦ if i = 0 then ChangChain.eps else mvNeg ChangChain.eps
    let K : S5Model.{0, 0, 0} (Fin 2) ChangChain := ⟨PUnit, ⟨PUnit.unit⟩, fun _ p ↦ v p⟩
    have hK : K.IsSafe := S5Model.isSafe_iff.mpr fun ψ ↦ ⟨_, punit_hasTruthValue_punitEval v ψ⟩
    have hval (ψ : S5Formula (Fin 2)) : hK.truthValue ψ PUnit.unit = punitEval v ψ :=
      congrFun (hK.truthValue_eq_of_hasTruthValue (punit_hasTruthValue_punitEval v ψ)) PUnit.unit
    have hmod : K.IsModelOf hK Γ := by
      rw [S5Model.isModelOf_iff]
      rintro _ ⟨n, rfl⟩ ⟨⟩
      rw [hval]
      change mvImp (v 0) (punitEval v (.pow (.atom 1) n)) = mvOne
      rw [punitEval_pow, ← mvLe_iff_mvImp_eq_one]
      have hinf := mvNeg_mvLe_mvNeg_iff.mpr
        ((isInfinitesimal_iff_forall_mvNSMul_le_mvNeg ChangChain.eps).mp
          ChangChain.isInfinitesimal_eps n)
      rwa [mvNeg_neg, mvNeg_mvNSMul] at hinf
    have hφ := (S5Model.modelsFormula_iff hK).mp
      ((s5EntailsMVTo_iff.mp hprov.sound_mvTo) ChangChain ChangChain.isMVChain K hK hmod) PUnit.unit
    rw [hval] at hφ
    change mvImp ChangChain.eps (mvMul ChangChain.eps (mvNeg ChangChain.eps)) = mvOne at hφ
    rw [mvMul_mvNeg_self, mvImp_zero] at hφ
    have h0 := congrArg mvNeg hφ
    rw [mvNeg_neg, mvNeg_one] at h0
    exact ChangChain.eps_ne_mvZero h0

end FinitaryGeneralCompleteness

/-! ### Section 3: Bounded-Width Variety `𝕄𝕄𝕍_k`, Theorem 2.16, and Corollary 2.17 -/

section BoundedWidthQuasivariety

/-- Finitary `monadicMVLanguage.FinEquation` expressing the bounded-width identity `(W_k)` in
`k + 1` variables. -/
def widthFinEquation (k : ℕ) : monadicMVLanguage.FinEquation :=
  ⟨k + 1, (S5Formula.widthAxiom S5Formula.atom).toMMVTerm, mmvOneTerm⟩

theorem widthFinEquation_def (k : ℕ) :
    widthFinEquation k =
      ⟨k + 1, (S5Formula.widthAxiom S5Formula.atom).toMMVTerm, mmvOneTerm⟩ := by rfl

/-- In any `MonadicMVAlgebra A`, `widthFinEquation k` holds iff `HasWidthLe A k`. -/
theorem satisfiesEquation_widthFinEquation_iff (A : Type*) [MonadicMVAlgebra A] (k : ℕ) :
    SatisfiesEquation A (widthFinEquation k).2.1 (widthFinEquation k).2.2 ↔ HasWidthLe A k := by
  rw [widthFinEquation_def, satisfiesEquation_iff, hasWidthLe_iff]
  refine forall_congr' fun x ↦ ?_
  rw [S5Formula.realize_toMMVTerm, realize_mmvOneTerm, S5Formula.evalMMV_widthAxiom, widthTerm_def]
  simp only [S5Formula.evalMMV_atom]

/-- Equational variety `𝕄𝕄𝕍_k` of monadic MV-algebras of width at most `k` (`main.tex` lines
327–330). -/
def mmvWidthVariety (k : ℕ) : monadicMVLanguage.Variety :=
  ⟨insert (widthFinEquation k) mmvVariety.equations⟩

theorem mmvWidthVariety_def (k : ℕ) :
    mmvWidthVariety k = ⟨insert (widthFinEquation k) mmvVariety.equations⟩ := by rfl

/-- Any `MonadicMVAlgebra A` satisfying `HasWidthLe A k` models `mmvWidthVariety k`. -/
theorem mmvWidthVariety_models_of_hasWidthLe {A : Type*} [MonadicMVAlgebra A] {k : ℕ}
    (hw : HasWidthLe A k) : (mmvWidthVariety k).Models A := by
  rw [Variety.models_iff, mmvWidthVariety_def]
  rintro e (rfl | he)
  · exact (satisfiesEquation_widthFinEquation_iff A k).mpr hw
  · exact mmvVariety_models_of_monadicMVAlgebra A e he

/-- Any `MonadicMVAlgebra A` modeling `mmvWidthVariety k` satisfies `HasWidthLe A k`. -/
theorem hasWidthLe_of_mmvWidthVariety_models {A : Type*} [MonadicMVAlgebra A] {k : ℕ}
    (hM : (mmvWidthVariety k).Models A) : HasWidthLe A k :=
  (satisfiesEquation_widthFinEquation_iff A k).mp
    (hM (widthFinEquation k) (Set.mem_insert _ _))

/-- Equivalence between `(mmvWidthVariety k).Models A` and `HasWidthLe A k` for a given
`MonadicMVAlgebra A`. -/
theorem mmvWidthVariety_models_iff_hasWidthLe {A : Type*} [MonadicMVAlgebra A] {k : ℕ} :
    (mmvWidthVariety k).Models A ↔ HasWidthLe A k :=
  ⟨hasWidthLe_of_mmvWidthVariety_models, mmvWidthVariety_models_of_hasWidthLe⟩

/-- Characterization of `monadicMVLanguage`-structures modeling `mmvWidthVariety k`. -/
theorem mmvWidthVariety_models_iff {M : Type*} [str : monadicMVLanguage.Structure M] {k : ℕ} :
    (mmvWidthVariety k).Models M ↔
      ∃ inst : MonadicMVAlgebra M,
        @instStructureMonadicMVLanguage M inst = str ∧ @HasWidthLe M inst k := by
  refine ⟨fun hM ↦ ?_, ?_⟩
  · have hMV : mmvVariety.Models M := fun e he ↦ hM e (Set.mem_insert_of_mem _ he)
    obtain ⟨inst, hstr⟩ := mmvVariety_models_iff.mp hMV
    subst hstr
    exact ⟨inst, rfl, @hasWidthLe_of_mmvWidthVariety_models M inst k hM⟩
  · rintro ⟨inst, rfl, hw⟩
    exact @mmvWidthVariety_models_of_hasWidthLe M inst k hw

/-- Every finite Łukasiewicz functional algebra `FiniteFunctionalMMV m k` (`L_m^k`) has width at
most `k`. -/
theorem finiteFunctionalMMV_hasWidthLe (m k : ℕ) :
    HasWidthLe (FiniteFunctionalMMV m k) k := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · let _ : Subsingleton (LukasiewiczChain 0) := subsingleton_lukasiewiczChain_zero
    rw [hasWidthLe_iff]; exact fun _ ↦ FunctionalMMV.ext fun _ ↦ Subsingleton.elim _ _
  · exact HasWidthLe.of_injective
      (FunctionalMMV.embedToUnitIntervalHom_injective (X := Fin k) hm)
      (FunctionalMMV.ofUnitInterval_eq_inst (Fin k) ▸ standardFunctionalMMV_fin_hasWidthLe k)

/-- **Theorem 2.16** (`main.tex` lines 386–392): `𝕄𝕄𝕍_k` (`mmvWidthVariety k`) is generated as a
quasivariety by the finite Łukasiewicz functional algebras `FiniteFunctionalMMV m k` (`L_m^k`) for
`m ≥ 1`. -/
theorem mmvWidthVariety_generated_by_finite_lukasiewicz.{u} (k : ℕ) :
    GeneratesQuasivariety.{u, 0, 0} (mmvWidthVariety k)
      (fun m : {m : ℕ // 1 ≤ m} ↦ FiniteFunctionalMMV m.1 k) := by
  rw [generatesQuasivariety_iff]
  refine ⟨fun m ↦ mmvWidthVariety_models_of_hasWidthLe (finiteFunctionalMMV_hasWidthLe m.1 k),
    fun q hq B _ hB ↦ ?_⟩
  obtain ⟨instB, rfl, hwB⟩ := mmvWidthVariety_models_iff.mp hB
  let _ : MonadicMVAlgebra B := instB
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · let _ : Subsingleton B := hasWidthLe_zero_iff.mp hwB
    exact QuasiIdentity.Holds.of_subsingleton q B
  · intro v hv; by_contra hne
    obtain ⟨c, hc_fsi, hc_sep⟩ := exists_fsi_quotient_separating hne
    have hwQ : HasWidthLe c.Quotient k := hwB.of_surjective c.quotientMkHom_surjective
    obtain ⟨V, instV, hV, α, hα_inj⟩ := fsi_hasWidthLe_embedding hc_fsi hk hwQ
    let _ : MVAlgebra V := instV
    let instFV : MonadicMVAlgebra (FunctionalMMV (Fin k) V) :=
      FunctionalMMV.ofFintypeMVChain (Fin k) V hV
    let _ : MonadicMVAlgebra (FunctionalMMV (Fin k) V) := instFV
    let π := c.quotientMkHom.toLanguageHom
    let αL := α.toLanguageHom
    let v' : Fin q.arity → FunctionalMMV (Fin k) V := αL ∘ π ∘ v
    have hv' (p) (hp : p ∈ q.premises) : p.1.realize v' = p.2.realize v' := by
      have hp1 : p.1.realize v' = αL (π (p.1.realize v)) := by
        rw [← HomClass.realize_term π, ← HomClass.realize_term αL]
      have hp2 : p.2.realize v' = αL (π (p.2.realize v)) := by
        rw [← HomClass.realize_term π, ← HomClass.realize_term αL]
      rw [hp1, hp2, hv p hp]
    let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    let ιV : MVHom (FunctionalMMV (Fin k) V) (Fin k → V) :=
      ⟨fun g ↦ g.toFun, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
    have hιV : Function.Injective ιV := fun _ _ h ↦ FunctionalMMV.ext (congrFun h)
    have hwit : ∀ a : FunctionalMMV (Fin k) V, ∃ x_a : Fin k, ∀ x : Fin k,
        ιV (mForall a) x = ιV a x_a := fun a ↦ by
      obtain ⟨j₀, _, hinf, _⟩ := FunctionalMMV.exists_mem_eq_finset_inf_of_isMVChain hV
        ⟨⟨0, hk⟩, Finset.mem_univ _⟩ a
      exact ⟨j₀, fun x ↦ hinf⟩
    obtain ⟨m, n, hm, hn, _, hcard, h, hh⟩ :=
      exists_finiteFunctionalMMV_partial_embedding hV ιV hιV hwit
        (finite_quasiIdentitySubtermSet q v')
    have hnk : n ≤ k := by simpa [cardinal_mk_le_nat_iff] using hcard
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let ιnk : Fin n ↪ Fin k := ⟨Fin.castLE hnk, Fin.castLE_injective hnk⟩
    have hq_mn : q.Holds (FiniteFunctionalMMV m n) :=
      (hq ⟨m, hm⟩).of_injective (FunctionalMMV.embedOfEmbeddingLukasiewicz m ιnk).toLanguageHom
        fun _ _ heq ↦ FunctionalMMV.embedOfEmbeddingLukasiewicz_injective m ιnk
          (by simpa only [MonadicMVHom.toLanguageHom_apply] using heq)
    have hconc := quasiIdentity_eq_of_isPartialMMVEmbedding Set.Subset.rfl hh hq_mn hv'
    have hconc1 : q.lhs.realize v' = αL (π (q.lhs.realize v)) := by
      rw [← HomClass.realize_term π, ← HomClass.realize_term αL]
    have hconc2 : q.rhs.realize v' = αL (π (q.rhs.realize v)) := by
      rw [← HomClass.realize_term π, ← HomClass.realize_term αL]
    rw [hconc1, hconc2] at hconc
    simp only [αL, π, MonadicMVHom.toLanguageHom_apply, MonadicCongruence.quotientMkHom_apply]
      at hconc
    exact hc_sep (hα_inj hconc)

/-- **Corollary 2.17** (`main.tex` lines 394–396): `𝕄𝕄𝕍_k` (`mmvWidthVariety k`) is generated as
a quasivariety by the single `k`-world standard functional algebra `StandardFunctionalMMV (Fin k)`
(`⟨[0, 1]_Ł^k, ∃_∨, ∀_∧⟩`). -/
theorem mmvWidthVariety_generated_by_standardFin.{u} (k : ℕ) :
    GeneratesQuasivariety.{u, 0, 0} (mmvWidthVariety k)
      (fun _ : PUnit ↦ StandardFunctionalMMV (Fin k)) := by
  refine (mmvWidthVariety_generated_by_finite_lukasiewicz.{u} k).of_injective_family
    (fun _ ↦ mmvWidthVariety_models_of_hasWidthLe
      (FunctionalMMV.ofUnitInterval_eq_inst (Fin k) ▸ standardFunctionalMMV_fin_hasWidthLe k))
    fun m ↦ ⟨PUnit.unit, (FunctionalMMV.embedToUnitIntervalHom (X := Fin k) m.2).toLanguageHom,
      fun _ _ heq ↦ FunctionalMMV.embedToUnitIntervalHom_injective (X := Fin k) m.2
        (by simpa only [MonadicMVHom.toLanguageHom_apply] using heq)⟩

end BoundedWidthQuasivariety

/-! ### Section 4: Finitary Strong Standard Completeness for `S5_k(ℒ)` (Theorem 2.18) -/

section FinitaryWidthCompleteness

/-- **Theorem 2.18 (Finset form)** (`main.tex` lines 403–424): `S5_k(ℒ)` is finitely strongly
complete with respect to `S5_k([0, 1]_Ł)` for every `k : ℕ` and `Γ : Finset (S5Formula P)`. -/
theorem S5WidthProvable.iff_s5WidthEntailsStd_of_finset.{u} {P : Type u} (k : ℕ)
    (Γ : Finset (S5Formula P)) (φ : S5Formula P) :
    S5WidthProvable k (Γ : Set (S5Formula P)) φ ↔
      S5WidthEntailsStd k (Γ : Set (S5Formula P)) φ := by
  refine ⟨S5WidthProvable.sound_std, fun hent ↦ ?_⟩
  rw [s5WidthEntailsStd_iff] at hent
  rw [S5WidthProvable.iff_forall_evalMMV_eq_one]
  intro B _ hWk v hv
  have hwB : HasWidthLe B k := hasWidthLe_iff.mpr fun x ↦ by
    have hx := hWk x
    rw [S5Formula.evalMMV_widthAxiom] at hx
    simp only [S5Formula.evalMMV_atom] at hx
    rwa [← widthTerm_def] at hx
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · let _ : Subsingleton B := hasWidthLe_zero_iff.mp hwB
    exact Subsingleton.elim _ _
  · have hqB : (s5ListToQuasiIdentity Γ.toList φ).Holds B := by
      refine (generatesQuasivariety_iff.mp (mmvWidthVariety_generated_by_standardFin.{u} k)).2
        _ (fun _ ↦ ?_) B (mmvWidthVariety_models_of_hasWidthLe hwB)
      rw [s5ListToQuasiIdentity_holds_iff]
      intro w hw
      refine FunctionalMMV.ext fun j ↦ ?_
      let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      let g : ULift.{u} (Fin k) → Fin k := ULift.down
      have hg : Function.Surjective g := fun i ↦ ⟨ULift.up i, rfl⟩
      let K := pullWorldsModel (P := P) g w
      have hcard : Cardinal.mk K.X ≤ (k : Cardinal.{u}) := by
        rw [cardinal_mk_le_nat_iff]
        refine ⟨inferInstance, ?_⟩
        change Nat.card (ULift.{u} (Fin k)) ≤ k
        rw [Nat.card_ulift, Nat.card_fin]
      have hK := S5Model.isSafe_unitInterval K
      have hmod : K.IsModelOf hK (Γ : Set (S5Formula P)) := by
        rw [S5Model.isModelOf_iff]
        intro ψ hψ y
        rw [truthValue_pullWorldsModel g hg w ψ y,
          hw ψ (Finset.mem_toList.mpr hψ), FunctionalMMV.mvOne_apply]
      have hφ := (S5Model.modelsFormula_iff hK).mp (hent K hcard hK hmod) (ULift.up j)
      rwa [truthValue_pullWorldsModel g hg w φ (ULift.up j)] at hφ
    exact (s5ListToQuasiIdentity_holds_iff Γ.toList φ).mp hqB v fun ψ hψ ↦
      hv ψ (Finset.mem_toList.mp hψ)

/-- **Theorem 2.18** (`main.tex` lines 403–424): `S5_k(ℒ)` is finitely strongly complete with
respect to `S5_k([0, 1]_Ł)` for every `k : ℕ` and every finite set of premises `Γ`. -/
theorem S5WidthProvable.iff_s5WidthEntailsStd_of_finite.{u} {P : Type u} {k : ℕ}
    {Γ : Set (S5Formula P)} (hΓ : Γ.Finite) {φ : S5Formula P} :
    S5WidthProvable k Γ φ ↔ S5WidthEntailsStd k Γ φ := by
  rw [← hΓ.coe_toFinset]
  exact S5WidthProvable.iff_s5WidthEntailsStd_of_finset k hΓ.toFinset φ

/-- Weak standard completeness for `S5_k(ℒ)`: `∅ ⊢_{S5_k(ℒ)} φ` iff `∅ ⊨_{S5_k([0, 1]_Ł)} φ`. -/
theorem S5WidthProvable.iff_s5WidthEntailsStd_empty.{u} {P : Type u} (k : ℕ) {φ : S5Formula P} :
    S5WidthProvable k (∅ : Set (S5Formula P)) φ ↔
      S5WidthEntailsStd k (∅ : Set (S5Formula P)) φ := by
  simpa using S5WidthProvable.iff_s5WidthEntailsStd_of_finset k (∅ : Finset (S5Formula P)) φ

end FinitaryWidthCompleteness

/-! ### Section 5: Non-Vacuity and Strict Width-Separation Witnesses -/

section NonVacuityWitnesses

/-- Degeneracy at width bound `k = 0`: `S5_0(ℒ)` proves falsity `⊥` (matching the vacuity of
nonempty models of cardinality `≤ 0`). -/
theorem S5WidthProvable.zero_bot.{u} {P : Type u} {Γ : Set (S5Formula P)} :
    S5WidthProvable 0 Γ .bot := by
  rw [S5WidthProvable.iff_forall_evalMMV_eq_one]
  intro A _ hWk _ _
  have hw0 : HasWidthLe A 0 := hasWidthLe_iff.mpr fun x ↦ by
    have hx := hWk x
    rw [S5Formula.evalMMV_widthAxiom] at hx
    simp only [S5Formula.evalMMV_atom] at hx
    rwa [← widthTerm_def] at hx
  let _ : Subsingleton A := hasWidthLe_zero_iff.mp hw0
  exact Subsingleton.elim _ _

/-- The bounded-width schema `(W_k)` is provable in `S5_k(ℒ)`. -/
theorem s5WidthProvable_widthAxiom (k : ℕ) :
    S5WidthProvable k (∅ : Set (S5Formula (Fin (k + 1))))
      (S5Formula.widthAxiom S5Formula.atom) :=
  s5WidthProvable_iff.mpr (.ax_ext (mem_widthAxiomSet.mpr ⟨S5Formula.atom, rfl⟩))

/-- The bounded-width schema `(W_k)` is valid in `S5_k([0, 1]_Ł)`. -/
theorem s5WidthEntailsStd_widthAxiom (k : ℕ) :
    S5WidthEntailsStd k (∅ : Set (S5Formula (Fin (k + 1))))
      (S5Formula.widthAxiom S5Formula.atom) :=
  (s5WidthProvable_widthAxiom k).sound_std

private theorem widthTerm_diag_eq_zero (k : ℕ) :
    widthTerm (fun i : Fin (k + 1) ↦
      (⟨fun j : Fin (k + 1) ↦ if j = i then (mvZero : unitInterval) else mvOne⟩ :
        StandardFunctionalMMV (Fin (k + 1)))) = mvZero := by
  let v : Fin (k + 1) → StandardFunctionalMMV (Fin (k + 1)) :=
    fun i ↦ ⟨fun j ↦ if j = i then mvZero else mvOne⟩
  have hsup (p : {p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2}) :
      mForall (mvSup (v p.1.1) (v p.1.2)) = mvOne := by
    have h1 : mvSup (v p.1.1) (v p.1.2) = mvOne := by
      refine FunctionalMMV.ext fun j ↦ ?_
      rw [FunctionalMMV.mvSup_apply, FunctionalMMV.mvOne_apply]
      by_cases hj : j = p.1.1
      · subst hj; simp only [v, FunctionalMMV.mk_apply, ↓reduceIte, p.2.ne]
        exact mvSup_eq_right_of_mvLe (zero_mvLe _)
      · simp only [v, FunctionalMMV.mk_apply, hj, ↓reduceIte]
        rw [mvSup_comm]; exact mvSup_eq_right_of_mvLe (mvLe_one _)
    rw [h1, mForall_mvOne]
  have hinf : (Finset.univ.inf fun p : {p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2} ↦
      toAsResiduatedLattice (mForall (mvSup (v p.1.1) (v p.1.2)))) = ⊤ := by
    refine le_antisymm le_top (Finset.le_inf fun p _ ↦ ?_)
    rw [hsup p, toAsResiduatedLattice_mvOne, BLAlgebra.one_eq_top]
  have hfor (i : Fin (k + 1)) : mForall (v i) = mvZero := by
    refine FunctionalMMV.ext fun j ↦ ?_
    rw [FunctionalMMV.mForall_unitInterval_apply, FunctionalMMV.mvZero_apply]
    refine le_antisymm ((iInf_le (v i) i).trans ?_) (mvLe_icc_iff.mp (zero_mvLe _))
    simp [v]
  have hsupR : (Finset.univ.sup fun i : Fin (k + 1) ↦
      toAsResiduatedLattice (mForall (v i))) = ⊥ := by
    refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) bot_le
    rw [hfor i, toAsResiduatedLattice_mvZero_eq_zero, BLAlgebra.zero_eq_bot]
  rw [widthTerm_def, hinf, hsupR, ofAsResiduatedLattice_top, ofAsResiduatedLattice_bot,
    one_mvImp]

/-- Strict separation of `(W_k)` in `(k + 1)`-world standard models: `(W_k)` fails in
`S5_{k+1}([0, 1]_Ł)`. -/
theorem not_s5WidthEntailsStd_succ_widthAxiom (k : ℕ) :
    ¬ S5WidthEntailsStd (k + 1) (∅ : Set (S5Formula (Fin (k + 1))))
      (S5Formula.widthAxiom S5Formula.atom) := by
  rw [s5WidthEntailsStd_iff]
  intro hent
  let v : Fin (k + 1) → StandardFunctionalMMV (Fin (k + 1)) :=
    fun i ↦ ⟨fun j ↦ if j = i then mvZero else mvOne⟩
  let K : S5Model.{0, 0, 0} (Fin (k + 1)) unitInterval :=
    ⟨Fin (k + 1), ⟨0⟩, fun x i ↦ v i x⟩
  have hK := S5Model.isSafe_unitInterval K
  have hcard : Cardinal.mk K.X ≤ ((k + 1 : ℕ) : Cardinal.{0}) := by
    rw [cardinal_mk_le_nat_iff]; exact ⟨inferInstance, by simp [K]⟩
  have hmod : K.IsModelOf hK ∅ :=
    (S5Model.isModelOf_iff hK).mpr fun _ hmem _ ↦ False.elim (Set.notMem_empty _ hmem)
  have hEq : K = standardFunctionalToS5Model v := by rw [standardFunctionalToS5Model_def]
  have h1 := (S5Model.modelsFormula_iff hK).mp (hent K hcard hK hmod) 0
  have h1' : (S5Model.isSafe_unitInterval (standardFunctionalToS5Model v)).truthValue
      (S5Formula.widthAxiom S5Formula.atom) 0 = mvOne := by
    simpa [hEq] using h1
  rw [truthValue_standardFunctionalToS5Model, S5Formula.evalMMV_widthAxiom] at h1'
  simp only [S5Formula.evalMMV_atom] at h1'
  rw [← widthTerm_def, widthTerm_diag_eq_zero k, FunctionalMMV.mvZero_apply] at h1'
  have h01 : ((mvZero : unitInterval) : ℝ) = ((mvOne : unitInterval) : ℝ) :=
    congrArg Subtype.val h1'
  rw [coe_mvZero_icc, coe_mvOne_icc] at h01
  exact zero_ne_one h01

/-- Strict separation of `S5_k(ℒ)` from `S5_{k+1}(ℒ)`: `(W_k)` is not provable in `S5_{k+1}(ℒ)`. -/
theorem not_s5WidthProvable_succ_widthAxiom (k : ℕ) :
    ¬ S5WidthProvable (k + 1) (∅ : Set (S5Formula (Fin (k + 1))))
      (S5Formula.widthAxiom S5Formula.atom) :=
  fun h ↦ not_s5WidthEntailsStd_succ_widthAxiom k h.sound_std

/-- `StandardFunctionalMMV (Fin (k + 1))` does not model `mmvWidthVariety k`. -/
theorem not_mmvWidthVariety_models_succ_standardFin (k : ℕ) :
    ¬ (mmvWidthVariety k).Models (StandardFunctionalMMV (Fin (k + 1))) := by
  intro hM
  have hw := (hasWidthLe_iff.mp (mmvWidthVariety_models_iff_hasWidthLe.mp hM))
    (fun i : Fin (k + 1) ↦ ⟨fun j ↦ if j = i then mvZero else mvOne⟩)
  rw [widthTerm_diag_eq_zero k] at hw
  have hw0 := congrArg (fun f : StandardFunctionalMMV (Fin (k + 1)) ↦ ((f 0 : unitInterval) : ℝ)) hw
  rw [FunctionalMMV.mvZero_apply, FunctionalMMV.mvOne_apply, coe_mvZero_icc, coe_mvOne_icc] at hw0
  exact zero_ne_one hw0

/-- Strict hierarchy of bounded-width varieties: `mmvWidthVariety k ≠ mmvWidthVariety (k + 1)`. -/
theorem mmvWidthVariety_ne_succ (k : ℕ) :
    mmvWidthVariety k ≠ mmvWidthVariety (k + 1) := by
  intro heq
  apply not_mmvWidthVariety_models_succ_standardFin k
  rw [heq]
  exact mmvWidthVariety_models_of_hasWidthLe
    (FunctionalMMV.ofUnitInterval_eq_inst (Fin (k + 1)) ▸
      standardFunctionalMMV_fin_hasWidthLe (k + 1))

/-- Modal non-collapse witness: `p → □ p` fails in a two-world standard `[0, 1]_Ł` model and is
hence unprovable in `S5(ℒ)` and `S5_k(ℒ)` for `k ≥ 2`. -/
theorem not_s5WidthEntailsStd_two_atom_imp_box :
    ¬ S5WidthEntailsStd 2 (∅ : Set (S5Formula (Fin 1)))
      (.impl (.atom 0) (.box (.atom 0))) := by
  rw [s5WidthEntailsStd_iff]
  intro hent
  let K : S5Model.{0, 0, 0} (Fin 1) unitInterval :=
    ⟨Bool, ⟨true⟩, fun b _ ↦ if b then mvOne else mvZero⟩
  have hK := S5Model.isSafe_unitInterval K
  have hcard : Cardinal.mk K.X ≤ ((2 : ℕ) : Cardinal.{0}) := by
    rw [cardinal_mk_le_nat_iff]; exact ⟨inferInstance, by simp [K]⟩
  have hmod : K.IsModelOf hK ∅ :=
    (S5Model.isModelOf_iff hK).mpr fun _ hmem _ ↦ False.elim (Set.notMem_empty _ hmem)
  have htrue := (S5Model.modelsFormula_iff hK).mp (hent K hcard hK hmod) true
  rw [hK.truthValue_impl, hK.truthValue_atom, hK.truthValue_unitInterval_box] at htrue
  change mvImp mvOne (⨅ b : Bool, hK.truthValue (.atom 0) b) = mvOne at htrue
  rw [one_mvImp] at htrue
  have hle : (⨅ b : Bool, hK.truthValue (.atom 0) b) ≤ hK.truthValue (.atom 0) false :=
    iInf_le _ false
  rw [htrue, hK.truthValue_atom] at hle
  have h10 : ((mvOne : unitInterval) : ℝ) ≤ ((mvZero : unitInterval) : ℝ) := hle
  rw [coe_mvOne_icc, coe_mvZero_icc] at h10
  exact zero_lt_one.not_ge h10

/-- Modal non-collapse in `S5(ℒ)`: `p → □ p` is unprovable in `S5(ℒ)`. -/
theorem not_s5Provable_atom_imp_box :
    ¬ S5Provable (∅ : Set (S5Formula (Fin 1))) (.impl (.atom 0) (.box (.atom 0))) := by
  intro h
  apply not_s5WidthEntailsStd_two_atom_imp_box
  rw [s5WidthEntailsStd_iff]
  intro K _ hK hmod
  exact (s5EntailsStd_iff.mp h.sound_std) K hK hmod

end NonVacuityWitnesses

end Papers.arxiv_2408_04757
