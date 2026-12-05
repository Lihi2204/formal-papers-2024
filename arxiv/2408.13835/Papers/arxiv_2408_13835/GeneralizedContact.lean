module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janet Talvacchia, "CR structures, k-contact
   structures, and generalized Sasakian structures", arXiv:2408.13835,
   https://arxiv.org/abs/2408.13835. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Contact.ContactMetricExamples
public import PaperLib.Geometry.Contact.GeneralizedSasakian
public import PaperLib.Geometry.Contact.ProductIntegrability

import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Section 3: Generalized Contact, Generalized Metric, Poisson, and Generalized Sasakian Structures

Formalization of Section 3 (`main.tex` lines 166--290) of Janet Talvacchia,
*"CR manifolds, k-contact manifolds, and generalized Sasakian structures"* (`arXiv:2408.13835v1`),
strictly inside `namespace Papers.arxiv_2408_13835`.

## Main results

- `product_isIntegrableGeneralizedComplex`: Gomez--Talvacchia product integrability (`[GT1]`,
  `main.tex` lines 206--207).
- `example1_normalAlmostContact_isStrong` and `example1_normalAlmostContact_isNormal_iff`:
  Example 1 (`[PW]`, `main.tex` lines 209--216).
- `example2_contactForm_isGeneralizedContact` and `example2_contactForm_not_isStrong`:
  Example 2 (`[PW]`, `main.tex` lines 218--226), plus the concrete `S^{2n+1}` witness (`n ≥ 1`).
- `bFieldTransform_preserves_isNormal` and `bFieldTransform_preserves_isGeneralizedSasakian`:
  closed `B`-field gauge invariance (`[G1]`, `[GT2]`, `main.tex` lines 244--255).
- `canonicalPoissonBracket_isPoisson`: Theorem `[T1]` (`main.tex` line 267).
- `canonicalSharp_ofAlmostContact_eq_zero`,
  `canonicalSharp_ofAlmostContact_bFieldTransform_eq_zero`, and
  `canonicalPoissonBracket_ofAlmostContact_bFieldTransform_eq_zero`: the canonical Poisson
  structure of `ofAlmostContact S` and of **every** `B`-field transform
  `(ofAlmostContact S).bFieldTransform B` vanishes identically.
- `isGeneralizedSasakian_of_isSasakian`: every Sasakian manifold of dimension `≥ 3` is generalized
  Sasakian via `ofAlmostContactMetric`.
- Non-vacuity witnesses: `isGeneralizedSasakian_stdSphere` (`n ≥ 1`) and
  `not_isGeneralizedSasakian_standardCosymplecticR3`.
-/

public section

noncomputable section

open Bundle Filter Function Module Set TauCeti TauCeti.Manifold VectorField
open PaperLib.GeneralizedContact
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2408_13835

section Section3Structures

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Remark `[GT1]`** (`main.tex` lines 206--207): the product generalized almost complex structure
of two normal generalized contact structures on Hausdorff manifolds is integrable. -/
theorem product_isIntegrableGeneralizedComplex
    {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [T2Space M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [T2Space M₂]
    {𝓟₁ : AlmostGeneralizedContactStructure I₁ M₁}
    {𝓟₂ : AlmostGeneralizedContactStructure I₂ M₂}
    (h𝓟₁ : 𝓟₁.IsNormal) (h𝓟₂ : 𝓟₂.IsNormal) :
    IsIntegrableGeneralizedComplex (𝓟₁.prodGeneralizedComplex 𝓟₂) :=
  AlmostGeneralizedContactStructure.isIntegrable_prodGeneralizedComplex h𝓟₁ h𝓟₂

/-- **Example 1 (`[PW]`)** (`main.tex` lines 209--216): a normal almost contact structure
`(φ, ξ, η)` induces a strong (and in fact normal) generalized contact structure `(Φ, ξ, η)`. -/
theorem example1_normalAlmostContact_isStrong [T2Space M]
    (S : SmoothAlmostContactStructure I M) (hS : S.IsNormal) :
    (ofAlmostContact S).IsStrong :=
  isStrong_ofAlmostContact_of_isNormal S ((isNormal_ofAlmostContact_iff S).mpr hS)

/-- **Example 1 equivalence**: `ofAlmostContact S` is normal if and only if `S` is normal. -/
theorem example1_normalAlmostContact_isNormal_iff [T2Space M]
    (S : SmoothAlmostContactStructure I M) :
    (ofAlmostContact S).IsNormal ↔ S.IsNormal :=
  isNormal_ofAlmostContact_iff S

/-- **Example 2 (`[PW]`)** (`main.tex` lines 218--226): every contact form `α` defines a
generalized contact structure `ofContactForm α hα`. -/
theorem example2_contactForm_isGeneralizedContact
    (α : SmoothForm I M ℝ 1) (hα : α.IsContactForm) :
    (ofContactForm α hα).IsGeneralizedContact :=
  isGeneralizedContact_ofContactForm α hα

/-- **Example 2 non-strongness (`[PW]`)** (`main.tex` lines 224--226): on a nonempty Hausdorff
contact manifold of dimension `≥ 3`, the contact-form structure `ofContactForm α hα` is never
strong (nor normal). -/
theorem example2_contactForm_not_isStrong [T2Space M] [Nonempty M]
    (hdim : 3 ≤ Module.finrank ℝ E) (α : SmoothForm I M ℝ 1) (hα : α.IsContactForm) :
    ¬ (ofContactForm α hα).IsStrong :=
  not_isStrong_ofContactForm α hα hdim

/-- Concrete odd-sphere witness for Example 2 (`S^{2n+1}`, `n ≥ 1`): `ofContactForm` is
generalized contact and not strong. -/
theorem example2_stdSphere_witness (n : ℕ) (hn : 1 ≤ n) :
    (ofContactForm (sphereContactForm n) (isContactForm_sphereContactForm n)).IsGeneralizedContact ∧
      ¬ (ofContactForm (sphereContactForm n) (isContactForm_sphereContactForm n)).IsStrong :=
  ⟨isGeneralizedContact_ofContactForm_stdSphere n, not_isStrong_ofContactForm_stdSphere n hn⟩

/-- **B-field invariance (`[G1]`, `[GT2]`)** (`main.tex` lines 244--255): a closed `B`-field gauge
transformation preserves normality of a generalized almost contact structure. -/
theorem bFieldTransform_preserves_isNormal {B : SmoothTwoForm I M} (hB : B.IsClosed)
    (𝓟₀ : AlmostGeneralizedContactStructure I M) :
    (𝓟₀.bFieldTransform B).IsNormal ↔ 𝓟₀.IsNormal :=
  𝓟₀.isNormal_bFieldTransform_iff hB

/-- **B-field invariance for generalized Sasakian structures**: a closed `B`-field satisfying
`L_{e₊ + e₋} B = 0` preserves `IsGeneralizedSasakian`. -/
theorem bFieldTransform_preserves_isGeneralizedSasakian {B : SmoothTwoForm I M} (hB : B.IsClosed)
    (G : GeneralizedAlmostContactMetric I M)
    (hinv : SmoothForm.lieDeriv (G.ePlusSection.1 + G.eMinusSection.1) B = 0) :
    (G.bFieldTransform B).IsGeneralizedSasakian ↔ G.IsGeneralizedSasakian :=
  G.isGeneralizedSasakian_bFieldTransform_iff hB hinv

/-- **Theorem `[T1]`** (`main.tex` line 267): every normal generalized contact structure admits a
canonical Poisson bracket `π_M = π_0 + e_+ ∧ e_-` on `C^∞(M; ℝ)`. -/
theorem canonicalPoissonBracket_isPoisson
    {𝓟₀ : AlmostGeneralizedContactStructure I M} (h𝓟₀ : 𝓟₀.IsNormal) :
    (canonicalPoissonBracket 𝓟₀).IsPoissonBracket :=
  isPoissonBracket_canonicalPoissonBracket h𝓟₀

/-- The canonical Poisson sharp map `π♯` of `ofAlmostContact S` vanishes identically (`main.tex`
line 327). -/
theorem canonicalSharp_ofAlmostContact_eq_zero [T2Space M]
    (S : SmoothAlmostContactStructure I M) (x : M) :
    canonicalSharp (ofAlmostContact S) x = 0 := by
  ext α
  rw [canonicalSharp_apply, zero_apply, ofAlmostContact_atPoint, linearOfAlmostContact_apply,
    ofAlmostContact_eMinusSection]
  simp

/-- **Gauge-invariance vanishing lemma**: for every `2`-form `B` (closed or not), the canonical
Poisson sharp map `π♯` of `(ofAlmostContact S).bFieldTransform B` still vanishes identically,
refuting the Section 5 claim (`main.tex` lines 329--330) that the `B = dη` transform changes
`π = 0` to `(dη)⁻¹`. -/
theorem canonicalSharp_ofAlmostContact_bFieldTransform_eq_zero [T2Space M]
    (S : SmoothAlmostContactStructure I M) (B : SmoothTwoForm I M) (x : M) :
    canonicalSharp ((ofAlmostContact S).bFieldTransform B) x = 0 := by
  rw [canonicalSharp_bFieldTransform, canonicalSharp_ofAlmostContact_eq_zero]

/-- Consequently, the canonical Poisson bracket of `(ofAlmostContact S).bFieldTransform B` vanishes
on all smooth functions `f, g : C^∞(M; ℝ)`. -/
theorem canonicalPoissonBracket_ofAlmostContact_bFieldTransform_eq_zero [T2Space M]
    (S : SmoothAlmostContactStructure I M) (B : SmoothTwoForm I M)
    (f g : C^∞⟮I, M; ℝ⟯) :
    canonicalPoissonBracket ((ofAlmostContact S).bFieldTransform B) f g = 0 := by
  ext x
  rw [canonicalPoissonBracket_eq_mvfderiv_canonicalSharp,
    canonicalSharp_ofAlmostContact_bFieldTransform_eq_zero, zero_apply, map_zero]
  rfl

end Section3Structures

section SasakianToGeneralizedSasakian

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- On a nonempty Hausdorff manifold of dimension `≥ 3`, any contact metric structure `S` satisfies
`dη ≠ 0` (`main.tex` line 261). -/
theorem mextDeriv_etaForm_ofAlmostContactMetric_ne_zero [T2Space M] [Nonempty M]
    (hdim : 3 ≤ Module.finrank ℝ E) {S : AlmostContactMetricStructure I M}
    (hS : S.IsContactMetric) :
    mextDerivₗ I 1 (ofAlmostContactMetric S).etaForm ≠ 0 := by
  intro h0
  obtain ⟨x⟩ := ‹Nonempty M›
  have hfin : 2 ≤ Module.finrank ℝ (TangentSpace I x) := by
    rw [TauCeti.finrank_tangentSpace]; omega
  obtain ⟨u, hu_ker, hu_ne⟩ : ∃ u : TangentSpace I x, S.η x u = 0 ∧ u ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hker_bot : LinearMap.ker (S.η x) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro u hu
      exact hnone u hu
    have hrk := LinearMap.finrank_range_add_finrank_ker (S.η x)
    rw [hker_bot, finrank_bot, add_zero] at hrk
    have hle : Module.finrank ℝ (LinearMap.range (S.η x)) ≤ 1 := by
      simpa only [Module.finrank_self] using Submodule.finrank_le (LinearMap.range (S.η x))
    omega
  have hη_eq : (ofAlmostContactMetric S).toAlmostGeneralizedContactStructure.etaForm =
      (toSmoothAlmostContact S).etaSmoothForm := by
    rw [ofAlmostContactMetric_toAlmostGeneralizedContactStructure, ofAlmostContact_etaForm]
  obtain ⟨X, hX_sm, hX_eq⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  let Y : Π y : M, TangentSpace I y := fun y ↦ S.φ y (X y)
  have hY_sm : ContMDiff I I.tangent ∞ (T% Y) := S.contMDiff_φ_apply hX_sm
  have heval : (mextDerivₗ I 1 (toSmoothAlmostContact S).etaSmoothForm).1 x ![X x, Y x] = 0 := by
    have h0' := congrArg (fun (η₀ : SmoothForm I M ℝ 2) ↦ η₀.1 x ![X x, Y x]) h0
    rw [hη_eq] at h0'
    simpa [ZeroMemClass.coe_zero] using h0'
  have hm := SmoothForm.mextDeriv_apply_one (φ := (toSmoothAlmostContact S).etaSmoothForm)
    ((hX_sm.contMDiffAt (x := x)).mdifferentiableAt (by simp))
    ((hY_sm.contMDiffAt (x := x)).mdifferentiableAt (by simp))
  have h2 := (S.isContactMetric_iff_twoDEta.mp hS) hX_sm hY_sm x
  have h3 : (mextDerivₗ I 1 (toSmoothAlmostContact S).etaSmoothForm).1 x ![X x, Y x] =
      2 * ⟪X x, S.φ x (Y x)⟫_ℝ := by
    rw [mextDerivₗ_apply, hm]
    simp only [SmoothAlmostContactStructure.etaSmoothForm_apply, toSmoothAlmostContact_η]
    rw [← S.twoDEta_def, h2, S.fundamentalForm_def]
  rw [h3] at heval
  change 2 * ⟪X x, S.φ x (S.φ x (X x))⟫_ℝ = 0 at heval
  rw [hX_eq, S.φ_apply_φ, hu_ker, zero_smul, add_zero, inner_neg_right] at heval
  have hself : ⟪u, u⟫_ℝ = 0 := by linarith
  exact hu_ne (inner_self_eq_zero.mp hself)

/-- **Reverse direction of Main Theorem 1** (`main.tex` line 314): every Sasakian manifold of
dimension `≥ 3` is generalized Sasakian via its canonical generalized almost contact metric
structure `ofAlmostContactMetric S`. -/
theorem isGeneralizedSasakian_of_isSasakian [T2Space M] [Nonempty M]
    (hdim : 3 ≤ Module.finrank ℝ E) {S : AlmostContactMetricStructure I M} (hS : S.IsSasakian) :
    (ofAlmostContactMetric S).IsGeneralizedSasakian :=
  GeneralizedAlmostContactMetric.isGeneralizedSasakian_of_canonicalSharp_eq_zero
    ((isSasakian_iff_isNormal_ofAlmostContactMetric hS.1).mp hS)
    (mextDeriv_etaForm_ofAlmostContactMetric_ne_zero hdim hS.1)
    (by
      rw [ofAlmostContactMetric_toAlmostGeneralizedContactStructure]
      exact canonicalSharp_ofAlmostContact_eq_zero (toSmoothAlmostContact S))

/-- **Non-vacuity witness**: every odd-dimensional round sphere `S^{2n+1}` with `n ≥ 1` (`dim ≥ 3`)
is generalized Sasakian via `ofAlmostContactMetric (stdSphereSasakianStructure n)`. -/
theorem isGeneralizedSasakian_stdSphere (n : ℕ) (hn : 1 ≤ n) :
    (ofAlmostContactMetric (stdSphereSasakianStructure n)).IsGeneralizedSasakian := by
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hdim : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n + 1))) := by
    rw [finrank_euclideanSpace_fin]; omega
  exact isGeneralizedSasakian_of_isSasakian hdim (isSasakian_stdSphereSasakianStructure n)

/-- **Contrast witness (`dη = 0` obstruction)**: `standardCosymplecticR3` on `ℝ³` induces a normal
generalized almost contact metric structure, yet `dη = 0`, so it is **not** generalized Sasakian. -/
theorem not_isGeneralizedSasakian_standardCosymplecticR3 :
    (ofAlmostContactMetric standardCosymplecticR3).toAlmostGeneralizedContactStructure.IsNormal ∧
      ¬ (ofAlmostContactMetric standardCosymplecticR3).IsGeneralizedSasakian := by
  refine ⟨isNormal_ofAlmostContactMetric_standardCosymplecticR3, ?_⟩
  apply GeneralizedAlmostContactMetric.not_isGeneralizedSasakian_of_mextDeriv_eq_zero
  rw [ofAlmostContactMetric_toAlmostGeneralizedContactStructure, ofAlmostContact_etaForm]
  ext p v
  obtain ⟨X, hX_sm, hX_eq⟩ :=
    FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) ∞ (v 0)
  obtain ⟨Y, hY_sm, hY_eq⟩ :=
    FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) ∞ (v 1)
  have hv : v = ![X p, Y p] := by
    ext i; fin_cases i
    · exact hX_eq.symm
    · exact hY_eq.symm
  rw [hv, mextDerivₗ_apply, SmoothForm.mextDeriv_apply_one
    (φ := (toSmoothAlmostContact standardCosymplecticR3).etaSmoothForm)
    ((hX_sm.contMDiffAt (x := p)).mdifferentiableAt (by simp))
    ((hY_sm.contMDiffAt (x := p)).mdifferentiableAt (by simp))]
  have hcos := standardCosymplecticR3.isCosymplectic_def.mp isCosymplectic_standardCosymplecticR3
  have h2d : standardCosymplecticR3.twoDEta X Y p = 0 := by
    rw [standardCosymplecticR3.twoDEta_eq_covDerivEta hX_sm hY_sm p,
      hcos.covDerivEta_eq X hY_sm p, hcos.covDerivEta_eq Y hX_sm p]
    simp
  simpa [AlmostContactMetricStructure.twoDEta_def, SmoothAlmostContactStructure.etaSmoothForm_apply,
    toSmoothAlmostContact_η, ZeroMemClass.coe_zero] using h2d

end SasakianToGeneralizedSasakian

end Papers.arxiv_2408_13835
