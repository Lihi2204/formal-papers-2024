module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Schneider, "The copolarity of
   pseudo-cones", arXiv:2407.17320 (arXiv:2407.17320v1), https://arxiv.org/abs/2407.17320.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17320.CentroaffineMetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Centroaffine Connections, Koszul Uniqueness, and Cubic Fundamental Form Antisymmetry

Formalizes the coordinate Christoffel symbols $\Gamma_{\gamma\alpha}^l$, conjugacy of the primal
and copolar centroaffine connections, Ricci metric compatibility and Koszul uniqueness of the
Levi-Civita midpoint connection $\widehat{\Gamma} = \frac{1}{2}(\Gamma + \Gamma^*)$, covariant
frame derivatives $X_{\alpha\|\beta}$ and $X_{\alpha\|\beta\|\gamma}$, the cubic fundamental form
$A_{\alpha\beta\gamma} = \langle X^*, X_{\alpha\|\beta\|\gamma}\rangle$, total symmetry of
$A_{\alpha\beta\gamma}$, and copolar antisymmetry $A_{\alpha\beta\gamma} =
-\overline{A}_{\alpha\beta\gamma}$ from Section 5 (`\label{sec5}`, lines 373–399)
of Rolf Schneider, *"The copolarity of pseudo-cones"* (`arXiv:2407.17320v1`).

## Main declarations

- `connectionSymbol`, `leviCivitaSymbolDual`, `covDerivFrame`, `sndCovDerivFrame`,
  `cubicFundamentalForm`.
- `eq_of_isSymm_of_covDerivMetric_eq_zero`, `areConjugate_connectionSymbol`,
  `covDerivMetric_leviCivita_eq_zero`, `eq_leviCivitaSymbolDual_of_covDerivMetric_eq_zero`.
- `inner_crucial_covDerivFrame_eq_metric`,
  `inner_fderiv_dual_covDerivFrame_add_inner_sndCovDerivFrame`,
  `inner_covDerivFrame_dual_add_inner_fderiv_dual_covDerivFrame`,
  `inner_covDerivFrame_dual_add_inner_sndCovDerivFrame_dual`,
  `inner_fderiv_dual_covDerivFrame_symm`.
- `cubicFundamentalForm_eq_centroaffine_cubicForm`, `isTotallySymmetric3_cubicFundamentalForm`,
  `cubicFundamentalForm_eq_neg_inner_swap`, `cubicFundamentalForm_copolar_eq_neg`.

## Source correspondence

Source preprint: `arXiv:2407.17320v1` (`main.tex`).
- Levi-Civita covariant differentiation and Ricci identity (lines 373–388):
  `areConjugate_connectionSymbol`, `covDerivMetric_leviCivita_eq_zero`,
  `eq_of_isSymm_of_covDerivMetric_eq_zero`, `eq_leviCivitaSymbolDual_of_covDerivMetric_eq_zero`,
  `inner_crucial_covDerivFrame_eq_metric`,
  `inner_fderiv_dual_covDerivFrame_add_inner_sndCovDerivFrame`,
  `inner_covDerivFrame_dual_add_inner_fderiv_dual_covDerivFrame`.
- Swapped covariant-derivative identities, total symmetry, and `\label{5.2}` (lines 388–398):
  `inner_covDerivFrame_dual_add_inner_sndCovDerivFrame_dual`,
  `inner_fderiv_dual_covDerivFrame_symm`,
  `cubicFundamentalForm_eq_centroaffine_cubicForm`, `isTotallySymmetric3_cubicFundamentalForm`,
  `cubicFundamentalForm_eq_neg_inner_swap`, `cubicFundamentalForm_copolar_eq_neg`.

## Formalization Notes

Two typographical omissions in the intermediate covariant-derivative identities of `\label{sec5}`
(lines 389 and 391):
1. At line 389, `⟨X^*_{α||β||γ}⟩` omits `, X` (and swaps `X` and `X^*`); the repaired identities
   are `inner_covDerivFrame_dual_add_inner_sndCovDerivFrame_dual` and
   `inner_fderiv_dual_covDerivFrame_symm`.
2. At line 391, `A_{αβγ} = -⟨X_γ, X_{α||β}⟩` omits the dual asterisk on `X^*_γ`
   (`cubicFundamentalForm_eq_neg_inner_swap`); see `CentroaffineWitnesses.lean` for the planar
   counterexample at $t = 1$.
-/

public section

namespace Papers.arxiv_2407_17320

open Convex Filter Function Matrix Module Set Topology
open scoped Pointwise RealInnerProductSpace

/-! ### Private splitting differentiability helpers -/

section SplittingHelpers

private noncomputable def centroSplittingCLM {W F : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F] (X : W → F) (p : W) :
    (W × ℝ) →L[ℝ] F :=
  (fderiv ℝ X p).coprod
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (TauCeti.Centroaffine.posNormal X p))

private lemma differentiableAt_centroSplittingCLM {W F : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F] {X : W → F} {p : W}
    (hX : ContDiffAt ℝ 2 X p) : DifferentiableAt ℝ (centroSplittingCLM X) p := by
  have hDx : DifferentiableAt ℝ (fderiv ℝ X) p :=
    (hX.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hpos : DifferentiableAt ℝ (TauCeti.Centroaffine.posNormal X) p := by
    have heq : TauCeti.Centroaffine.posNormal X = fun q ↦ -X q :=
      funext (TauCeti.Centroaffine.posNormal_apply X)
    exact heq ▸ (hX.differentiableAt (by norm_num)).neg
  have hsmul : DifferentiableAt ℝ
      (fun q ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (TauCeti.Centroaffine.posNormal X q)) p :=
    (ContinuousLinearMap.smulRightL ℝ ℝ F (ContinuousLinearMap.id ℝ ℝ)).differentiableAt.comp p hpos
  have heq : centroSplittingCLM X = fun q ↦ (ContinuousLinearMap.coprodEquivL ℝ :
      ((W →L[ℝ] F) × (ℝ →L[ℝ] F)) ≃L[ℝ] ((W × ℝ) →L[ℝ] F))
        (fderiv ℝ X q,
          (ContinuousLinearMap.id ℝ ℝ).smulRight (TauCeti.Centroaffine.posNormal X q)) :=
    funext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
  exact heq ▸ (ContinuousLinearMap.coprodEquivL ℝ :
    ((W →L[ℝ] F) × (ℝ →L[ℝ] F)) ≃L[ℝ] ((W × ℝ) →L[ℝ] F)).differentiableAt.comp p
      (hDx.prodMk hsmul)

private lemma isInvertible_centroSplittingCLM {W F : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : W → F} {p : W} (h : TauCeti.Centroaffine.IsCentroaffineAt X p) :
    (centroSplittingCLM X p).IsInvertible := by
  let invCLM : F →L[ℝ] W × ℝ :=
    (TauCeti.tangentialProj X (TauCeti.Centroaffine.posNormal X) p).prod
      (TauCeti.conormalForm X (TauCeti.Centroaffine.posNormal X) p)
  refine ⟨{ centroSplittingCLM X p with
    invFun := invCLM
    left_inv := fun ⟨v, c⟩ ↦ by
      have hcn : TauCeti.conormalForm X (TauCeti.Centroaffine.posNormal X) p (X p) = -1 := by
        have hn := h.conormal_apply_self
        rw [TauCeti.Centroaffine.conormal_apply] at hn; linarith
      ext
      · simp [centroSplittingCLM, invCLM, TauCeti.IsTransversalAt.tangentialProj_fderiv h,
          h.tangentialProj_self]
      · simp [centroSplittingCLM, invCLM, TauCeti.IsTransversalAt.conormalForm_fderiv h, hcn]
    right_inv := fun z ↦ by
      simpa [centroSplittingCLM, invCLM] using
        TauCeti.IsTransversalAt.fderiv_tangentialProj_add_conormalForm_smul h z
    continuous_toFun := (centroSplittingCLM X p).continuous
    continuous_invFun := invCLM.continuous }, rfl⟩

private lemma differentiableAt_tangentialProj_posNormal {W F : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : W → F} {p : W}
    (ht : ∀ᶠ q in 𝓝 p, TauCeti.Centroaffine.IsCentroaffineAt X q) (hX : ContDiffAt ℝ 2 X p) :
    DifferentiableAt ℝ (TauCeti.tangentialProj X (TauCeti.Centroaffine.posNormal X)) p := by
  have hinv := (differentiableAt_centroSplittingCLM hX).clm_inverse_of_completeSpace
    (isInvertible_centroSplittingCLM ht.self_of_nhds)
  exact ((ContinuousLinearMap.compL ℝ F (W × ℝ) W
    (ContinuousLinearMap.fst ℝ W ℝ)).differentiableAt.comp p hinv).congr_of_eventuallyEq
      (ht.mono fun _ hq ↦ ContinuousLinearMap.ext fun z ↦
        TauCeti.IsTransversalAt.tangentialProj_eq_of_decomp hq
          ((isInvertible_centroSplittingCLM hq).self_apply_inverse z))

private lemma differentiableAt_fderiv_fderiv_apply {W F : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F] {X : W → F} {p : W}
    (hX : ContDiffAt ℝ 3 X p) (v w : W) :
    DifferentiableAt ℝ (fun q ↦ fderiv ℝ (fderiv ℝ X) q v w) p :=
  ((((hX.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) le_rfl).differentiableAt
    one_ne_zero).clm_apply (differentiableAt_const v)).clm_apply (differentiableAt_const w)

end SplittingHelpers

/-! ### Coordinate connections, Koszul uniqueness, and cubic fundamental form -/

section CoordinateFormsAndCubic

/-- Coordinate Christoffel symbols `Γ_{γα}^l` of the induced centroaffine connection in a basis
`bV`. -/
@[expose] noncomputable def connectionSymbol {V E : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (bV : Module.Basis (Fin m) ℝ V) (X : V → E) (p : V) (γ α l : Fin m) : ℝ :=
  bV.repr (TauCeti.Centroaffine.connectionForm X p (bV γ) (bV α)) l

/-- Definitional unfolding of `connectionSymbol`. -/
theorem connectionSymbol_def {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (bV : Module.Basis (Fin m) ℝ V) (X : V → E) (p : V) (γ α l : Fin m) :
    connectionSymbol bV X p γ α l =
      bV.repr (TauCeti.Centroaffine.connectionForm X p (bV γ) (bV α)) l :=
  rfl

/-- Pointwise evaluation of `connectionSymbol`. -/
@[simp, grind =] theorem connectionSymbol_apply {V E : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (bV : Module.Basis (Fin m) ℝ V) (X : V → E) (p : V) (γ α l : Fin m) :
    connectionSymbol bV X p γ α l =
      bV.repr (TauCeti.Centroaffine.connectionForm X p (bV γ) (bV α)) l :=
  rfl

/-- Levi-Civita midpoint connection symbols `(1 / 2) * (Γ + Γ^*)` of a dual pair `(X, XStar)`. -/
@[expose] noncomputable def leviCivitaSymbolDual {V E : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (bV : Module.Basis (Fin m) ℝ V) (X XStar : V → E) (p : V) :
    Fin m → Fin m → Fin m → ℝ :=
  TauCeti.Centroaffine.leviCivitaSymbol (connectionSymbol bV X p) (connectionSymbol bV XStar p)

/-- Definitional unfolding of `leviCivitaSymbolDual`. -/
theorem leviCivitaSymbolDual_def {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (bV : Module.Basis (Fin m) ℝ V) (X XStar : V → E) (p : V) :
    leviCivitaSymbolDual bV X XStar p =
      TauCeti.Centroaffine.leviCivitaSymbol (connectionSymbol bV X p)
        (connectionSymbol bV XStar p) :=
  rfl

/-- Pointwise evaluation of `leviCivitaSymbolDual`. -/
@[simp, grind =] theorem leviCivitaSymbolDual_apply {V E : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (bV : Module.Basis (Fin m) ℝ V) (X XStar : V → E) (p : V) (γ α l : Fin m) :
    leviCivitaSymbolDual bV X XStar p γ α l =
      (1 / 2 : ℝ) * (connectionSymbol bV X p γ α l + connectionSymbol bV XStar p γ α l) :=
  rfl

/-- First covariant derivative `X_{α||β} = X_{αβ} - ∑ l, Γh_{αβ}^l X_l` of the coordinate frame. -/
@[expose] noncomputable def covDerivFrame {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (bV : Module.Basis (Fin m) ℝ V) (Γh : Fin m → Fin m → Fin m → ℝ) (X : V → E) (p : V)
    (α β : Fin m) : E :=
  fderiv ℝ (fderiv ℝ X) p (bV α) (bV β) - ∑ l, Γh α β l • fderiv ℝ X p (bV l)

/-- Definitional unfolding of `covDerivFrame`. -/
theorem covDerivFrame_def {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (bV : Module.Basis (Fin m) ℝ V) (Γh : Fin m → Fin m → Fin m → ℝ) (X : V → E) (p : V)
    (α β : Fin m) :
    covDerivFrame bV Γh X p α β =
      fderiv ℝ (fderiv ℝ X) p (bV α) (bV β) - ∑ l, Γh α β l • fderiv ℝ X p (bV l) :=
  rfl

/-- Pointwise evaluation of `covDerivFrame`. -/
@[simp, grind =] theorem covDerivFrame_apply {V E : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (bV : Module.Basis (Fin m) ℝ V) (Γh : Fin m → Fin m → Fin m → ℝ) (X : V → E) (p : V)
    (α β : Fin m) :
    covDerivFrame bV Γh X p α β =
      fderiv ℝ (fderiv ℝ X) p (bV α) (bV β) - ∑ l, Γh α β l • fderiv ℝ X p (bV l) :=
  rfl

/-- Second covariant derivative
`X_{α||β||γ} = ∂_γ(X_{α||β}) - ∑ l, (Γh_{γα}^l X_{l||β} + Γh_{γβ}^l X_{α||l})` of the frame. -/
@[expose] noncomputable def sndCovDerivFrame {V E : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (bV : Module.Basis (Fin m) ℝ V) (ΓhField : V → Fin m → Fin m → Fin m → ℝ) (X : V → E) (p : V)
    (α β γ : Fin m) : E :=
  fderiv ℝ (fun q ↦ covDerivFrame bV (ΓhField q) X q α β) p (bV γ) -
    ∑ l, (ΓhField p γ α l • covDerivFrame bV (ΓhField p) X p l β +
      ΓhField p γ β l • covDerivFrame bV (ΓhField p) X p α l)

/-- Definitional unfolding of `sndCovDerivFrame`. -/
theorem sndCovDerivFrame_def {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (bV : Module.Basis (Fin m) ℝ V) (ΓhField : V → Fin m → Fin m → Fin m → ℝ) (X : V → E) (p : V)
    (α β γ : Fin m) :
    sndCovDerivFrame bV ΓhField X p α β γ =
      fderiv ℝ (fun q ↦ covDerivFrame bV (ΓhField q) X q α β) p (bV γ) -
        ∑ l, (ΓhField p γ α l • covDerivFrame bV (ΓhField p) X p l β +
          ΓhField p γ β l • covDerivFrame bV (ΓhField p) X p α l) :=
  rfl

/-- Pointwise evaluation of `sndCovDerivFrame`. -/
@[simp, grind =] theorem sndCovDerivFrame_apply {V E : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (bV : Module.Basis (Fin m) ℝ V) (ΓhField : V → Fin m → Fin m → Fin m → ℝ) (X : V → E) (p : V)
    (α β γ : Fin m) :
    sndCovDerivFrame bV ΓhField X p α β γ =
      fderiv ℝ (fun q ↦ covDerivFrame bV (ΓhField q) X q α β) p (bV γ) -
        ∑ l, (ΓhField p γ α l • covDerivFrame bV (ΓhField p) X p l β +
          ΓhField p γ β l • covDerivFrame bV (ΓhField p) X p α l) :=
  rfl

/-- **Cubic fundamental form** `A_{αβγ} = ⟨X^*, X_{α||β||γ}⟩` of `X` with respect to `(X, XStar)`.
-/
@[expose] noncomputable def cubicFundamentalForm {V E : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (bV : Module.Basis (Fin m) ℝ V) (X XStar : V → E) (p : V) (α β γ : Fin m) : ℝ :=
  ⟪XStar p, sndCovDerivFrame bV (leviCivitaSymbolDual bV X XStar) X p α β γ⟫

/-- Definitional unfolding of `cubicFundamentalForm`. -/
theorem cubicFundamentalForm_def {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (bV : Module.Basis (Fin m) ℝ V) (X XStar : V → E) (p : V) (α β γ : Fin m) :
    cubicFundamentalForm bV X XStar p α β γ =
      ⟪XStar p, sndCovDerivFrame bV (leviCivitaSymbolDual bV X XStar) X p α β γ⟫ :=
  rfl

/-- Pointwise evaluation of `cubicFundamentalForm`. -/
@[simp, grind =] theorem cubicFundamentalForm_apply {V E : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (bV : Module.Basis (Fin m) ℝ V) (X XStar : V → E) (p : V) (α β γ : Fin m) :
    cubicFundamentalForm bV X XStar p α β γ =
      ⟪XStar p, sndCovDerivFrame bV (leviCivitaSymbolDual bV X XStar) X p α β γ⟫ :=
  rfl

/-- **Koszul uniqueness of torsion-free metric connections**: for any symmetric invertible metric
matrix `G`, at most one symmetric connection symbol `Γ` satisfies `covDerivMetric G dG Γ = 0`. -/
theorem eq_of_isSymm_of_covDerivMetric_eq_zero {m : ℕ}
    {G : Matrix (Fin m) (Fin m) ℝ} (hG_symm : G.IsSymm) (hG_det : G.det ≠ 0)
    {dG : Fin m → Matrix (Fin m) (Fin m) ℝ}
    {Γ₁ Γ₂ : Fin m → Fin m → Fin m → ℝ}
    (hΓ₁_symm : ∀ α β l, Γ₁ α β l = Γ₁ β α l)
    (hΓ₂_symm : ∀ α β l, Γ₂ α β l = Γ₂ β α l)
    (hΓ₁ : TauCeti.Centroaffine.covDerivMetric G dG Γ₁ = 0)
    (hΓ₂ : TauCeti.Centroaffine.covDerivMetric G dG Γ₂ = 0) :
    Γ₁ = Γ₂ := by
  let T : Fin m → Fin m → Fin m → ℝ := fun γ α β ↦ ∑ l, (Γ₁ γ α l - Γ₂ γ α l) * G l β
  have hT_symm : ∀ γ α β, T γ α β = T α γ β := fun γ α β ↦ by
    simp only [T, hΓ₁_symm γ α, hΓ₂_symm γ α]
  have hT_skew : ∀ γ α β, T γ α β + T γ β α = 0 := fun γ α β ↦ by
    have h1 := congrFun (congrFun (congrFun hΓ₁ γ) α) β
    have h2 := congrFun (congrFun (congrFun hΓ₂ γ) α) β
    rw [Pi.zero_apply, Pi.zero_apply, Pi.zero_apply,
      TauCeti.Centroaffine.covDerivMetric_apply] at h1 h2
    have hd1 : ∑ l, Γ₁ γ α l * G l β - ∑ l, Γ₂ γ α l * G l β = T γ α β := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hd2 : ∑ l, G α l * Γ₁ γ β l - ∑ l, G α l * Γ₂ γ β l = T γ β α := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hs : G l α = G α l := hG_symm.apply α l
      rw [← hs]; ring
    linarith
  have hT_zero : ∀ γ α β, T γ α β = 0 := fun γ α β ↦ by
    have e1 := hT_skew γ α β
    have e2 := hT_skew α β γ; rw [hT_symm α γ β] at e2
    have e3 := hT_skew β γ α; rw [hT_symm β γ α, hT_symm β α γ] at e3
    linarith
  have hinv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG_det)
  ext γ α l
  let u : Fin m → ℝ := fun k ↦ Γ₁ γ α k - Γ₂ γ α k
  have hu : u ᵥ* G = 0 := by ext β; exact hT_zero γ α β
  have hu0 : u = 0 := by
    calc u = u ᵥ* (G * G⁻¹) := by rw [hinv, Matrix.vecMul_one]
      _ = (u ᵥ* G) ᵥ* G⁻¹ := (Matrix.vecMul_vecMul u G G⁻¹).symm
      _ = 0 := by rw [hu, Matrix.zero_vecMul]
  exact sub_eq_zero.mp (congrFun hu0 l)

private lemma differentiableAt_connectionSymbol {V E : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (bV : Module.Basis (Fin m) ℝ V) {X : V → E}
    {p : V} (hcX_ev : ∀ᶠ q in 𝓝 p, TauCeti.Centroaffine.IsCentroaffineAt X q)
    (hXC3 : ContDiffAt ℝ 3 X p) (γ α l : Fin m) :
    DifferentiableAt ℝ (fun q ↦ connectionSymbol bV X q γ α l) p := by
  have htau := differentiableAt_tangentialProj_posNormal hcX_ev (hXC3.of_le (by norm_num))
  have hd2 := differentiableAt_fderiv_fderiv_apply hXC3 (bV γ) (bV α)
  let hcoord : V →L[ℝ] ℝ := (bV.coord l).toContinuousLinearMap
  have hrew : (fun q ↦ connectionSymbol bV X q γ α l) =
      fun q ↦ hcoord (TauCeti.tangentialProj X (TauCeti.Centroaffine.posNormal X) q
        (fderiv ℝ (fderiv ℝ X) q (bV γ) (bV α))) := by
    funext q
    simp only [connectionSymbol_apply, TauCeti.Centroaffine.connectionForm_apply,
      TauCeti.affineConnectionForm_apply]
    rfl
  rw [hrew]
  exact hcoord.differentiableAt.comp p (htau.clm_apply hd2)

private lemma differentiableAt_leviCivitaSymbolDual {V E : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (bV : Module.Basis (Fin m) ℝ V)
    {X XStar : V → E} {p : V}
    (hcX_ev : ∀ᶠ q in 𝓝 p, TauCeti.Centroaffine.IsCentroaffineAt X q)
    (hcXStar_ev : ∀ᶠ q in 𝓝 p, TauCeti.Centroaffine.IsCentroaffineAt XStar q)
    (hXC3 : ContDiffAt ℝ 3 X p) (hXStarC3 : ContDiffAt ℝ 3 XStar p) (γ α l : Fin m) :
    DifferentiableAt ℝ (fun q ↦ leviCivitaSymbolDual bV X XStar q γ α l) p :=
  ((differentiableAt_connectionSymbol bV hcX_ev hXC3 γ α l).add
    (differentiableAt_connectionSymbol bV hcXStar_ev hXStarC3 γ α l)).const_mul (1 / 2 : ℝ)

private lemma leviCivitaSymbolDual_swap {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (bV : Module.Basis (Fin m) ℝ V) (X XStar : V → E) (p : V) :
    leviCivitaSymbolDual bV X XStar p = leviCivitaSymbolDual bV XStar X p := by
  ext γ α l; simp [leviCivitaSymbolDual_apply, add_comm]

section CoordinateTheorems

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}
  (hdim : Module.finrank ℝ E = Module.finrank ℝ V + 1) {C : ProperCone ℝ E}
  (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E} (hK : IsCPseudoCone C K)
  {X XStar : V → E} {p : V} (hp : ∀ᶠ q in 𝓝 p, IsCrucialPair K (X q) (XStar q))
  (hXC3 : ContDiffAt ℝ 3 X p) (hXStarC3 : ContDiffAt ℝ 3 XStar p)
  (hX_inj : Injective (fderiv ℝ X p)) (hXStar_inj : Injective (fderiv ℝ XStar p))
  (bV : Module.Basis (Fin m) ℝ V)

include hdim hsal hK hp hXC3 hXStarC3 hX_inj hXStar_inj

/-- **Conjugacy of dual centroaffine connections**: the coordinate connection symbols of `X` and
`XStar` are conjugate with respect to `metricMatrix bV X p` and `dMetricMatrix bV X p`. -/
theorem areConjugate_connectionSymbol :
    TauCeti.Centroaffine.AreConjugate (metricMatrix bV X p) (dMetricMatrix bV X p)
      (connectionSymbol bV X p) (connectionSymbol bV XStar p) := by
  have hbr := eventually_crucial_bridge hp hXC3 hXStarC3 hX_inj hXStar_inj
  obtain ⟨hcX_ev, hcXStar_ev⟩ :=
    isCentroaffineAt_of_crucialPair hdim hsal hK hp hXC3 hXStarC3 hX_inj hXStar_inj
  have horth := inner_crucial_fderiv_eq_zero hsal hK hp
    (hXC3.differentiableAt (by norm_num)) (hXStarC3.differentiableAt (by norm_num))
  have hmet_pair :=
    centroaffineMetric_eq_neg_inner_fderiv hdim hsal hK hp hXC3 hXStarC3 hX_inj
  refine (TauCeti.Centroaffine.areConjugate_comm
    (metricMatrix_isSymm (hXC3.of_le (by norm_num)) bV)
    (dMetricMatrix_isSymm hXC3 bV)).mp fun γ α β ↦ ?_
  have hev : (fun q ↦ TauCeti.Centroaffine.metric X q (bV α) (bV β)) =ᶠ[𝓝 p]
      fun q ↦ -⟪fderiv ℝ XStar q (bV α), fderiv ℝ X q (bV β)⟫ :=
    hbr.mono fun q ⟨hq1, hq2, hq3, hq4, _⟩ ↦
      (centroaffineMetric_eq_neg_inner_fderiv hdim hsal hK hq1 hq2 hq3 hq4 (bV α) (bV β)).1
  have hdXStar : DifferentiableAt ℝ (fun q ↦ fderiv ℝ XStar q (bV α)) p :=
    ((hXStarC3.of_le (by norm_num)).hasFDerivAt_fderiv_apply le_rfl (bV α)).differentiableAt
  have hdX : DifferentiableAt ℝ (fun q ↦ fderiv ℝ X q (bV β)) p :=
    ((hXC3.of_le (by norm_num)).hasFDerivAt_fderiv_apply le_rfl (bV β)).differentiableAt
  have hfd_inner := fderiv_inner_apply ℝ hdXStar hdX (bV γ)
  rw [dMetricMatrix_apply, hev.fderiv_eq, fderiv_fun_neg, neg_apply, hfd_inner,
    ((hXStarC3.of_le (by norm_num)).hasFDerivAt_fderiv_apply le_rfl (bV α)).fderiv,
    ContinuousLinearMap.flip_apply,
    ((hXC3.of_le (by norm_num)).hasFDerivAt_fderiv_apply le_rfl (bV β)).fderiv,
    ContinuousLinearMap.flip_apply,
    hcXStar_ev.self_of_nhds.fderiv_fderiv_eq_gauss (bV γ) (bV α),
    hcX_ev.self_of_nhds.fderiv_fderiv_eq_gauss (bV γ) (bV β)]
  have hterm1 : -⟪fderiv ℝ XStar p (TauCeti.Centroaffine.connectionForm XStar p (bV γ) (bV α)) -
      TauCeti.Centroaffine.metric XStar p (bV γ) (bV α) • XStar p, fderiv ℝ X p (bV β)⟫ =
      ∑ l, connectionSymbol bV XStar p γ α l * metricMatrix bV X p l β := by
    rw [inner_sub_left, real_inner_smul_left, (horth (bV β)).1, mul_zero, sub_zero,
      ← bV.sum_repr (TauCeti.Centroaffine.connectionForm XStar p (bV γ) (bV α)),
      map_sum, sum_inner, neg_eq_iff_eq_neg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, real_inner_smul_left, connectionSymbol_apply, metricMatrix_apply,
      (hmet_pair (bV l) (bV β)).1]
    ring
  have hterm2 : -⟪fderiv ℝ XStar p (bV α),
      fderiv ℝ X p (TauCeti.Centroaffine.connectionForm X p (bV γ) (bV β)) -
        TauCeti.Centroaffine.metric X p (bV γ) (bV β) • X p⟫ =
      ∑ l, metricMatrix bV X p α l * connectionSymbol bV X p γ β l := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm (X p) (fderiv ℝ XStar p (bV α)),
      (horth (bV α)).2, mul_zero, sub_zero,
      ← bV.sum_repr (TauCeti.Centroaffine.connectionForm X p (bV γ) (bV β)),
      map_sum, inner_sum, neg_eq_iff_eq_neg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, real_inner_smul_right, connectionSymbol_apply, metricMatrix_apply,
      (hmet_pair (bV α) (bV l)).1]
    ring
  linarith [hterm1, hterm2]

/-- **Ricci metric-compatibility identity**: the covariant derivative of `metricMatrix bV X p`
with respect to the Levi-Civita midpoint `leviCivitaSymbolDual bV X XStar p` vanishes. -/
theorem covDerivMetric_leviCivita_eq_zero :
    TauCeti.Centroaffine.covDerivMetric (metricMatrix bV X p) (dMetricMatrix bV X p)
      (leviCivitaSymbolDual bV X XStar p) = 0 := by
  have hcomp := TauCeti.Centroaffine.areConjugate_leviCivitaSymbol
    (areConjugate_connectionSymbol hdim hsal hK hp hXC3 hXStarC3 hX_inj hXStar_inj bV)
    (metricMatrix_isSymm (hXC3.of_le (by norm_num)) bV)
    (dMetricMatrix_isSymm hXC3 bV)
  ext γ α β
  rw [Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, TauCeti.Centroaffine.covDerivMetric_apply]
  have h := hcomp γ α β
  dsimp only [leviCivitaSymbolDual] at h ⊢
  linarith

/-- **Characterization of `leviCivitaSymbolDual` as the unique Levi-Civita connection** of the
centroaffine metric `metricMatrix bV X p`. -/
theorem eq_leviCivitaSymbolDual_of_covDerivMetric_eq_zero
    {Γ : Fin m → Fin m → Fin m → ℝ} (hΓ_symm : ∀ α β l, Γ α β l = Γ β α l)
    (hΓ : TauCeti.Centroaffine.covDerivMetric (metricMatrix bV X p) (dMetricMatrix bV X p) Γ = 0) :
    Γ = leviCivitaSymbolDual bV X XStar p :=
  eq_of_isSymm_of_covDerivMetric_eq_zero
    (metricMatrix_isSymm (hXC3.of_le (by norm_num)) bV)
    (det_metricMatrix_ne_zero hdim hsal hK hp hXC3 hXStarC3 hX_inj hXStar_inj bV)
    hΓ_symm
    (TauCeti.Centroaffine.leviCivitaSymbol_symm
      (fun u v k ↦ by
        simp only [connectionSymbol_apply,
          TauCeti.Centroaffine.connectionForm_symm (hXC3.of_le (by norm_num))])
      (fun u v k ↦ by
        simp only [connectionSymbol_apply,
          TauCeti.Centroaffine.connectionForm_symm (hXStarC3.of_le (by norm_num))]))
    hΓ (covDerivMetric_leviCivita_eq_zero hdim hsal hK hp hXC3 hXStarC3 hX_inj hXStar_inj bV)

omit hXStar_inj in
/-- Pairing `XStar p` with the covariant frame derivative `covDerivFrame ... X p α β` recovers
the centroaffine metric `TauCeti.Centroaffine.metric X p (bV α) (bV β)`. -/
theorem inner_crucial_covDerivFrame_eq_metric (α β : Fin m) :
    ⟪XStar p, covDerivFrame bV (leviCivitaSymbolDual bV X XStar p) X p α β⟫ =
      TauCeti.Centroaffine.metric X p (bV α) (bV β) := by
  have horth := inner_crucial_fderiv_eq_zero hsal hK hp
    (hXC3.differentiableAt (by norm_num)) (hXStarC3.differentiableAt (by norm_num))
  rw [covDerivFrame_apply, inner_sub_right, inner_sum,
    centroaffineMetric_eq_inner_sndFDeriv hdim hsal hK hp hXC3 hXStarC3 hX_inj]
  have h0 : ∑ l, ⟪XStar p, leviCivitaSymbolDual bV X XStar p α β l • fderiv ℝ X p (bV l)⟫ = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by rw [real_inner_smul_right, (horth (bV l)).1, mul_zero]
  rw [h0, sub_zero]

/-- **First covariant derivative pairing identity**:
`⟪fderiv ℝ XStar p (bV γ), covDerivFrame ... X p α β⟫ + ⟪XStar p, sndCovDerivFrame ...⟫ = 0`. -/
theorem inner_fderiv_dual_covDerivFrame_add_inner_sndCovDerivFrame (α β γ : Fin m) :
    ⟪fderiv ℝ XStar p (bV γ), covDerivFrame bV (leviCivitaSymbolDual bV X XStar p) X p α β⟫ +
      ⟪XStar p, sndCovDerivFrame bV (leviCivitaSymbolDual bV X XStar) X p α β γ⟫ = 0 := by
  have hbr := eventually_crucial_bridge hp hXC3 hXStarC3 hX_inj hXStar_inj
  obtain ⟨hcX_ev, hcXStar_ev⟩ :=
    isCentroaffineAt_of_crucialPair hdim hsal hK hp hXC3 hXStarC3 hX_inj hXStar_inj
  let Γh := leviCivitaSymbolDual bV X XStar
  have hev : (fun q ↦ ⟪XStar q, covDerivFrame bV (Γh q) X q α β⟫) =ᶠ[𝓝 p]
      fun q ↦ TauCeti.Centroaffine.metric X q (bV α) (bV β) :=
    hbr.mono fun q ⟨hq1, hq2, hq3, hq4, _⟩ ↦
      inner_crucial_covDerivFrame_eq_metric hdim hsal hK hq1 hq2 hq3 hq4 bV α β
  have hd_cov : DifferentiableAt ℝ (fun q ↦ covDerivFrame bV (Γh q) X q α β) p := by
    have hd1 := differentiableAt_fderiv_fderiv_apply hXC3 (bV α) (bV β)
    have hd2 : DifferentiableAt ℝ (fun q ↦ ∑ l, Γh q α β l • fderiv ℝ X q (bV l)) p :=
      DifferentiableAt.fun_sum fun l _ ↦
        (differentiableAt_leviCivitaSymbolDual bV hcX_ev hcXStar_ev hXC3 hXStarC3 α β l).smul
          (((hXC3.of_le (by norm_num)).hasFDerivAt_fderiv_apply le_rfl (bV l)).differentiableAt)
    exact hd1.sub hd2
  have hfd := fderiv_inner_apply ℝ (hXStarC3.differentiableAt (by norm_num)) hd_cov (bV γ)
  rw [hev.fderiv_eq] at hfd
  have hricci := congrFun (congrFun (congrFun
    (covDerivMetric_leviCivita_eq_zero hdim hsal hK hp hXC3 hXStarC3 hX_inj hXStar_inj bV) γ) α) β
  rw [Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, TauCeti.Centroaffine.covDerivMetric_apply,
    dMetricMatrix_apply] at hricci
  rw [sndCovDerivFrame_apply, inner_sub_right, inner_sum]
  have hsum_eq : ∑ l, ⟪XStar p,
      Γh p γ α l • covDerivFrame bV (Γh p) X p l β +
        Γh p γ β l • covDerivFrame bV (Γh p) X p α l⟫ =
      ∑ l, Γh p γ α l * metricMatrix bV X p l β +
        ∑ l, metricMatrix bV X p α l * Γh p γ β l := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_crucial_covDerivFrame_eq_metric hdim hsal hK hp hXC3 hXStarC3 hX_inj bV l β,
      inner_crucial_covDerivFrame_eq_metric hdim hsal hK hp hXC3 hXStarC3 hX_inj bV α l,
      ← metricMatrix_apply, ← metricMatrix_apply]
    ring
  rw [hsum_eq]; linarith

/-- **Second covariant derivative pairing identity**:
`⟪covDerivFrame ... XStar p γ β, fderiv ℝ X p (bV α)⟫ + ⟪fderiv ℝ XStar p (bV γ), ...⟫ = 0`. -/
theorem inner_covDerivFrame_dual_add_inner_fderiv_dual_covDerivFrame (α β γ : Fin m) :
    ⟪covDerivFrame bV (leviCivitaSymbolDual bV X XStar p) XStar p γ β, fderiv ℝ X p (bV α)⟫ +
      ⟪fderiv ℝ XStar p (bV γ),
        covDerivFrame bV (leviCivitaSymbolDual bV X XStar p) X p α β⟫ = 0 := by
  have hbr := eventually_crucial_bridge hp hXC3 hXStarC3 hX_inj hXStar_inj
  have hmet_pair :=
    centroaffineMetric_eq_neg_inner_fderiv hdim hsal hK hp hXC3 hXStarC3 hX_inj
  let Γh := leviCivitaSymbolDual bV X XStar p
  have hev : (fun q ↦ ⟪fderiv ℝ XStar q (bV γ), fderiv ℝ X q (bV α)⟫) =ᶠ[𝓝 p]
      fun q ↦ -TauCeti.Centroaffine.metric X q (bV γ) (bV α) :=
    hbr.mono fun q ⟨hq1, hq2, hq3, hq4, _⟩ ↦ by
      dsimp only
      rw [(centroaffineMetric_eq_neg_inner_fderiv hdim hsal hK hq1 hq2 hq3 hq4 (bV γ) (bV α)).1,
        neg_neg]
  have hXC2 : ContDiffAt ℝ 2 X p := hXC3.of_le (by norm_num)
  have hXStarC2 : ContDiffAt ℝ 2 XStar p := hXStarC3.of_le (by norm_num)
  have hdXStar : DifferentiableAt ℝ (fun q ↦ fderiv ℝ XStar q (bV γ)) p :=
    (hXStarC2.hasFDerivAt_fderiv_apply le_rfl (bV γ)).differentiableAt
  have hdX : DifferentiableAt ℝ (fun q ↦ fderiv ℝ X q (bV α)) p :=
    (hXC2.hasFDerivAt_fderiv_apply le_rfl (bV α)).differentiableAt
  have hfd := fderiv_inner_apply ℝ hdXStar hdX (bV β)
  rw [hev.fderiv_eq, fderiv_fun_neg, neg_apply,
    (hXStarC2.hasFDerivAt_fderiv_apply le_rfl (bV γ)).fderiv,
    ContinuousLinearMap.flip_apply,
    (hXC2.hasFDerivAt_fderiv_apply le_rfl (bV α)).fderiv,
    ContinuousLinearMap.flip_apply,
    (hXStarC2.isSymmSndFDerivAt (by simp)).eq (bV β) (bV γ),
    (hXC2.isSymmSndFDerivAt (by simp)).eq (bV β) (bV α)] at hfd
  have hricci := congrFun (congrFun (congrFun
    (covDerivMetric_leviCivita_eq_zero hdim hsal hK hp hXC3 hXStarC3 hX_inj hXStar_inj bV) β) γ) α
  rw [Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, TauCeti.Centroaffine.covDerivMetric_apply,
    dMetricMatrix_apply] at hricci
  have hΓ_symm : ∀ a b l, Γh a b l = Γh b a l := fun a b l ↦
    TauCeti.Centroaffine.leviCivitaSymbol_symm
      (fun u v k ↦ by
        simp only [connectionSymbol_apply,
          TauCeti.Centroaffine.connectionForm_symm hXC2])
      (fun u v k ↦ by
        simp only [connectionSymbol_apply,
          TauCeti.Centroaffine.connectionForm_symm hXStarC2])
      a b l
  have hsum1 : ∑ l, ⟪Γh γ β l • fderiv ℝ XStar p (bV l), fderiv ℝ X p (bV α)⟫ =
      -∑ l, Γh β γ l * metricMatrix bV X p l α := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [real_inner_smul_left, hΓ_symm γ β l, metricMatrix_apply, (hmet_pair (bV l) (bV α)).1]
    ring
  have hsum2 : ∑ l, ⟪fderiv ℝ XStar p (bV γ), Γh α β l • fderiv ℝ X p (bV l)⟫ =
      -∑ l, metricMatrix bV X p γ l * Γh β α l := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [real_inner_smul_right, hΓ_symm α β l, metricMatrix_apply, (hmet_pair (bV γ) (bV l)).1]
    ring
  rw [covDerivFrame_apply, covDerivFrame_apply, inner_sub_left, inner_sub_right,
    sum_inner, inner_sum, hsum1, hsum2]
  linarith

/-- **Identification with the centroaffine cubic form**:
`cubicFundamentalForm bV X XStar p α β γ` equals
`TauCeti.Centroaffine.cubicForm (metricMatrix bV X p) (differenceTensor ...) α β γ`. -/
theorem cubicFundamentalForm_eq_centroaffine_cubicForm (α β γ : Fin m) :
    cubicFundamentalForm bV X XStar p α β γ =
      TauCeti.Centroaffine.cubicForm (metricMatrix bV X p)
        (TauCeti.Centroaffine.differenceTensor (connectionSymbol bV X p)
          (leviCivitaSymbolDual bV X XStar p)) α β γ := by
  have hbr := eventually_crucial_bridge hp hXC3 hXStarC3 hX_inj hXStar_inj
  obtain ⟨hcX_ev, hcXStar_ev⟩ :=
    isCentroaffineAt_of_crucialPair hdim hsal hK hp hXC3 hXStarC3 hX_inj hXStar_inj
  have horth := inner_crucial_fderiv_eq_zero hsal hK hp
    (hXC3.differentiableAt (by norm_num)) (hXStarC3.differentiableAt (by norm_num))
  let Γh := leviCivitaSymbolDual bV X XStar
  let diffC : V → Fin m → Fin m → Fin m → ℝ := fun q i j l ↦
    TauCeti.Centroaffine.differenceTensor (connectionSymbol bV X q) (Γh q) i j l
  have hev_frame : (fun q ↦ covDerivFrame bV (Γh q) X q α β) =ᶠ[𝓝 p]
      fun q ↦ ∑ l, diffC q α β l • fderiv ℝ X q (bV l) - metricMatrix bV X q α β • X q := by
    filter_upwards [hcX_ev] with q hq
    rw [covDerivFrame_apply, hq.fderiv_fderiv_eq_gauss (bV α) (bV β),
      ← bV.sum_repr (TauCeti.Centroaffine.connectionForm X q (bV α) (bV β)), map_sum]
    simp only [map_smul, connectionSymbol_apply, metricMatrix_apply, diffC,
      TauCeti.Centroaffine.differenceTensor_apply, sub_smul, Finset.sum_sub_distrib]
    abel
  have hd_diffC : ∀ l, DifferentiableAt ℝ (fun q ↦ diffC q α β l) p := fun l ↦
    (differentiableAt_connectionSymbol bV hcX_ev hXC3 α β l).sub
      (differentiableAt_leviCivitaSymbolDual bV hcX_ev hcXStar_ev hXC3 hXStarC3 α β l)
  have hd_met : DifferentiableAt ℝ (fun q ↦ metricMatrix bV X q α β) p := by
    have hev_m : (fun q ↦ metricMatrix bV X q α β) =ᶠ[𝓝 p]
        fun q ↦ -⟪fderiv ℝ XStar q (bV α), fderiv ℝ X q (bV β)⟫ :=
      hbr.mono fun q ⟨hq1, hq2, hq3, hq4, _⟩ ↦
        (centroaffineMetric_eq_neg_inner_fderiv hdim hsal hK hq1 hq2 hq3 hq4 (bV α) (bV β)).1
    have hd1 : DifferentiableAt ℝ (fun q ↦ fderiv ℝ XStar q (bV α)) p :=
      ((hXStarC3.of_le (by norm_num)).hasFDerivAt_fderiv_apply le_rfl (bV α)).differentiableAt
    have hd2 : DifferentiableAt ℝ (fun q ↦ fderiv ℝ X q (bV β)) p :=
      ((hXC3.of_le (by norm_num)).hasFDerivAt_fderiv_apply le_rfl (bV β)).differentiableAt
    exact (hd1.inner ℝ hd2).neg.congr_of_eventuallyEq hev_m
  have hd_sum : HasFDerivAt (fun q ↦ ∑ l, diffC q α β l • fderiv ℝ X q (bV l))
      (∑ l, (diffC p α β l • fderiv ℝ (fun q ↦ fderiv ℝ X q (bV l)) p +
        (fderiv ℝ (fun q ↦ diffC q α β l) p).smulRight (fderiv ℝ X p (bV l)))) p :=
    HasFDerivAt.fun_sum fun l _ ↦ (hd_diffC l).hasFDerivAt.smul
      (((hXC3.of_le (by norm_num)).hasFDerivAt_fderiv_apply
        le_rfl (bV l)).differentiableAt).hasFDerivAt
  have hd_sub : HasFDerivAt (fun q ↦ metricMatrix bV X q α β • X q)
      (metricMatrix bV X p α β • fderiv ℝ X p +
        (fderiv ℝ (fun q ↦ metricMatrix bV X q α β) p).smulRight (X p)) p :=
    hd_met.hasFDerivAt.smul (hXC3.differentiableAt (by norm_num)).hasFDerivAt
  have hfd_val : fderiv ℝ (fun q ↦ covDerivFrame bV (Γh q) X q α β) p (bV γ) =
      (∑ l, (fderiv ℝ (fun q ↦ diffC q α β l) p (bV γ) • fderiv ℝ X p (bV l) +
        diffC p α β l • fderiv ℝ (fderiv ℝ X) p (bV γ) (bV l))) -
        (dMetricMatrix bV X p γ α β • X p + metricMatrix bV X p α β • fderiv ℝ X p (bV γ)) := by
    rw [hev_frame.fderiv_eq, (hd_sum.fun_sub hd_sub).fderiv]
    simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, dMetricMatrix_apply, metricMatrix_apply]
    refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun l _ ↦ ?_) (add_comm _ _)
    rw [((hXC3.of_le (by norm_num)).hasFDerivAt_fderiv_apply le_rfl (bV l)).fderiv,
      ContinuousLinearMap.flip_apply, add_comm]
  have hricci := congrFun (congrFun (congrFun
    (covDerivMetric_leviCivita_eq_zero hdim hsal hK hp hXC3 hXStarC3 hX_inj hXStar_inj bV) γ) α) β
  rw [Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, TauCeti.Centroaffine.covDerivMetric_apply]
    at hricci
  rw [cubicFundamentalForm_apply, sndCovDerivFrame_apply, hfd_val, inner_sub_right,
    inner_sub_right, inner_add_right, inner_sum, inner_sum]
  have h1 : ∑ l, ⟪XStar p,
      fderiv ℝ (fun q ↦ diffC q α β l) p (bV γ) • fderiv ℝ X p (bV l) +
        diffC p α β l • fderiv ℝ (fderiv ℝ X) p (bV γ) (bV l)⟫ =
      TauCeti.Centroaffine.cubicForm (metricMatrix bV X p) (diffC p) α β γ := by
    rw [TauCeti.Centroaffine.cubicForm_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [inner_add_right, real_inner_smul_right, (horth (bV l)).1, mul_zero, zero_add,
      real_inner_smul_right,
      ← centroaffineMetric_eq_inner_sndFDeriv hdim hsal hK hp hXC3 hXStarC3 hX_inj,
      ← metricMatrix_apply, mul_comm]
  have h2 : ⟪XStar p, dMetricMatrix bV X p γ α β • X p⟫ +
      ⟪XStar p, metricMatrix bV X p α β • fderiv ℝ X p (bV γ)⟫ = -dMetricMatrix bV X p γ α β := by
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm (X p) (XStar p),
      hp.self_of_nhds.2.1, (horth (bV γ)).1]
    ring
  have h3 : ∑ l, ⟪XStar p,
      Γh p γ α l • covDerivFrame bV (Γh p) X p l β +
        Γh p γ β l • covDerivFrame bV (Γh p) X p α l⟫ =
      ∑ l, Γh p γ α l * metricMatrix bV X p l β +
        ∑ l, metricMatrix bV X p α l * Γh p γ β l := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_crucial_covDerivFrame_eq_metric hdim hsal hK hp hXC3 hXStarC3 hX_inj bV l β,
      inner_crucial_covDerivFrame_eq_metric hdim hsal hK hp hXC3 hXStarC3 hX_inj bV α l,
      ← metricMatrix_apply, ← metricMatrix_apply]
    ring
  rw [h1, h2, h3]; linarith

/-- **Total symmetry of the cubic fundamental form**: `cubicFundamentalForm bV X XStar p` is
symmetric in all three indices `(α, β, γ)`. -/
theorem isTotallySymmetric3_cubicFundamentalForm :
    TauCeti.Centroaffine.IsTotallySymmetric3 (cubicFundamentalForm bV X XStar p) := by
  have hcX_ev :=
    (isCentroaffineAt_of_crucialPair hdim hsal hK hp hXC3 hXStarC3 hX_inj hXStar_inj).1
  have heq : cubicFundamentalForm bV X XStar p =
      TauCeti.Centroaffine.cubicForm (metricMatrix bV X p)
        (TauCeti.Centroaffine.differenceTensor (connectionSymbol bV X p)
          (leviCivitaSymbolDual bV X XStar p)) :=
    funext fun α ↦ funext fun β ↦ funext fun γ ↦
      cubicFundamentalForm_eq_centroaffine_cubicForm hdim hsal hK hp hXC3 hXStarC3 hX_inj hXStar_inj
        bV α β γ
  rw [heq]
  refine TauCeti.Centroaffine.cubicForm_totally_symmetric
    (areConjugate_connectionSymbol hdim hsal hK hp hXC3 hXStarC3 hX_inj hXStar_inj bV)
    (metricMatrix_isSymm (hXC3.of_le (by norm_num)) bV)
    (dMetricMatrix_isSymm hXC3 bV) fun α β γ ↦ ?_
  have hcov_eq : ∀ i j k,
      TauCeti.Centroaffine.covDerivMetric (metricMatrix bV X p) (dMetricMatrix bV X p)
        (connectionSymbol bV X p) i j k =
      TauCeti.covDerivAffineFundamentalForm X (TauCeti.Centroaffine.posNormal X) p
        (bV i) (bV j) (bV k) := fun i j k ↦ by
    rw [TauCeti.Centroaffine.covDerivMetric_apply, dMetricMatrix_apply,
      TauCeti.covDerivAffineFundamentalForm_def,
      ← TauCeti.Centroaffine.connectionForm_apply, ← TauCeti.Centroaffine.connectionForm_apply,
      ← bV.sum_repr (TauCeti.Centroaffine.connectionForm X p (bV i) (bV j)),
      ← bV.sum_repr (TauCeti.Centroaffine.connectionForm X p (bV i) (bV k))]
    simp only [← TauCeti.Centroaffine.metric_apply, map_sum, map_smul,
      FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      connectionSymbol_apply, metricMatrix_apply]
    refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  rw [hcov_eq α β γ, hcov_eq β α γ]
  exact TauCeti.Centroaffine.covDerivAffineFundamentalForm_comm hcX_ev hXC3 (bV α) (bV β) (bV γ)

end CoordinateTheorems

section CopolarCoordinateTheorems

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}
  (hdim : Module.finrank ℝ E = Module.finrank ℝ V + 1) {C : ProperCone ℝ E}
  (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
  (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
  {X XStar : V → E} {p : V} (hp : ∀ᶠ q in 𝓝 p, IsCrucialPair K (X q) (XStar q))
  (hXC3 : ContDiffAt ℝ 3 X p) (hXStarC3 : ContDiffAt ℝ 3 XStar p)
  (hX_inj : Injective (fderiv ℝ X p)) (hXStar_inj : Injective (fderiv ℝ XStar p))
  (bV : Module.Basis (Fin m) ℝ V)

include hdim hsal hint hK hp hXC3 hXStarC3 hX_inj hXStar_inj

/-- **Repaired swapped first covariant derivative pairing identity**:
`⟪covDerivFrame ... XStar p α β, fderiv ℝ X p (bV γ)⟫ + ⟪X p, sndCovDerivFrame ...⟫ = 0`. -/
theorem inner_covDerivFrame_dual_add_inner_sndCovDerivFrame_dual (α β γ : Fin m) :
    ⟪covDerivFrame bV (leviCivitaSymbolDual bV X XStar p) XStar p α β, fderiv ℝ X p (bV γ)⟫ +
      ⟪X p, sndCovDerivFrame bV (leviCivitaSymbolDual bV X XStar) XStar p α β γ⟫ = 0 := by
  have hp_star : ∀ᶠ q in 𝓝 p, IsCrucialPair (copolar K) (XStar q) (X q) :=
    hp.mono fun _ hq ↦ isCrucialPair_copolar_of_isCrucialPair hsal hK hq
  have hsw := inner_fderiv_dual_covDerivFrame_add_inner_sndCovDerivFrame
    hdim (salient_polarCone_of_interior_nonempty hint) (isCPseudoCone_copolar hsal hK)
    hp_star hXStarC3 hXC3 hXStar_inj hX_inj bV α β γ
  have hswap_fn : leviCivitaSymbolDual bV XStar X = leviCivitaSymbolDual bV X XStar :=
    funext fun q ↦ leviCivitaSymbolDual_swap bV XStar X q
  rw [leviCivitaSymbolDual_swap bV XStar X, hswap_fn, real_inner_comm] at hsw
  exact hsw

/-- **Repaired swapped second covariant derivative pairing identity**:
`⟪fderiv ℝ XStar p (bV α), covDerivFrame ... X p γ β⟫ + ⟪covDerivFrame ... XStar p α β, ...⟫ = 0`.
-/
theorem inner_fderiv_dual_covDerivFrame_symm (α β γ : Fin m) :
    ⟪fderiv ℝ XStar p (bV α), covDerivFrame bV (leviCivitaSymbolDual bV X XStar p) X p γ β⟫ +
      ⟪covDerivFrame bV (leviCivitaSymbolDual bV X XStar p) XStar p α β,
        fderiv ℝ X p (bV γ)⟫ = 0 := by
  have hp_star : ∀ᶠ q in 𝓝 p, IsCrucialPair (copolar K) (XStar q) (X q) :=
    hp.mono fun _ hq ↦ isCrucialPair_copolar_of_isCrucialPair hsal hK hq
  have hsw := inner_covDerivFrame_dual_add_inner_fderiv_dual_covDerivFrame
    hdim (salient_polarCone_of_interior_nonempty hint) (isCPseudoCone_copolar hsal hK)
    hp_star hXStarC3 hXC3 hXStar_inj hX_inj bV α β γ
  rw [leviCivitaSymbolDual_swap bV XStar X,
    real_inner_comm (fderiv ℝ XStar p (bV α)),
    real_inner_comm (covDerivFrame bV (leviCivitaSymbolDual bV X XStar p) XStar p α β)] at hsw
  exact hsw

/-- **Repaired algebraic pairing identities** for `A_{αβγ}`:
`A_{αβγ} = -⟪fderiv ℝ XStar p (bV γ), covDerivFrame ...⟫ = ⟪covDerivFrame ..., fderiv ℝ X p (bV α)⟫`
and `A_{αβγ} = -\overline{A}_{γβα}`. -/
theorem cubicFundamentalForm_eq_neg_inner_swap (α β γ : Fin m) :
    cubicFundamentalForm bV X XStar p α β γ =
        -⟪fderiv ℝ XStar p (bV γ), covDerivFrame bV (leviCivitaSymbolDual bV X XStar p) X p α β⟫ ∧
      cubicFundamentalForm bV X XStar p α β γ =
        ⟪covDerivFrame bV (leviCivitaSymbolDual bV X XStar p) XStar p γ β,
          fderiv ℝ X p (bV α)⟫ ∧
      cubicFundamentalForm bV X XStar p α β γ = -cubicFundamentalForm bV XStar X p γ β α := by
  have h1 := inner_fderiv_dual_covDerivFrame_add_inner_sndCovDerivFrame
    hdim hsal hK hp hXC3 hXStarC3 hX_inj hXStar_inj bV α β γ
  have h2 := inner_covDerivFrame_dual_add_inner_fderiv_dual_covDerivFrame
    hdim hsal hK hp hXC3 hXStarC3 hX_inj hXStar_inj bV α β γ
  have h3 := inner_covDerivFrame_dual_add_inner_sndCovDerivFrame_dual
    hdim hsal hint hK hp hXC3 hXStarC3 hX_inj hXStar_inj bV γ β α
  have hswap_fn : leviCivitaSymbolDual bV XStar X = leviCivitaSymbolDual bV X XStar :=
    funext fun q ↦ leviCivitaSymbolDual_swap bV XStar X q
  rw [cubicFundamentalForm_apply, cubicFundamentalForm_apply, hswap_fn]
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Copolar antisymmetry of the cubic fundamental form**: under copolarity, the cubic fundamental
form changes sign:
`cubicFundamentalForm bV X XStar p α β γ = -cubicFundamentalForm bV XStar X p α β γ`. -/
theorem cubicFundamentalForm_copolar_eq_neg (α β γ : Fin m) :
    cubicFundamentalForm bV X XStar p α β γ = -cubicFundamentalForm bV XStar X p α β γ := by
  have hp_star : ∀ᶠ q in 𝓝 p, IsCrucialPair (copolar K) (XStar q) (X q) :=
    hp.mono fun _ hq ↦ isCrucialPair_copolar_of_isCrucialPair hsal hK hq
  have hsym := (isTotallySymmetric3_cubicFundamentalForm
    hdim (salient_polarCone_of_interior_nonempty hint) (isCPseudoCone_copolar hsal hK)
    hp_star hXStarC3 hXC3 hXStar_inj hX_inj bV).swap_fst_thd α β γ
  rw [(cubicFundamentalForm_eq_neg_inner_swap
    hdim hsal hint hK hp hXC3 hXStarC3 hX_inj hXStar_inj bV α β γ).2.2, hsym]

end CopolarCoordinateTheorems

end CoordinateFormsAndCubic

end Papers.arxiv_2407_17320
