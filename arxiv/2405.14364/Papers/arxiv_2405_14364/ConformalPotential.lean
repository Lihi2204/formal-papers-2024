module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mancho Manev, "Ricci--Bourguignon Almost
   Solitons with Special Potential on Sasaki-like Almost Contact Complex Riemannian Manifolds",
   arXiv:2405.14364, https://arxiv.org/abs/2405.14364. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14364.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Geometry.PseudoRiemannian.BilinearDivergence

/-!
# Non-Existence of Conformal-Potential $\beta$-RB Almost Solitons and Einstein Sasaki-Like Manifolds

Analysis of Section 3.1 (Theorem 3.2) and Subsection 3.1.1 (contact homothetic transformation
example) of Mancho Manev, *"Ricci--Bourguignon Almost Solitons with Special Potential on
Sasaki-like Almost Contact Complex Riemannian Manifolds"* (`arXiv:2405.14364v1`).

By the pseudo-Riemannian twice-contracted second Bianchi identity (`2 div_g Ric = dτ` applied to
both `g` and its associated Sasaki-like B-metric `g̃`), neither a conformal-potential `β`-RB-like
almost soliton (Theorem 3.2) nor an Einstein metric (Subsection 3.1.1) can exist on any nonempty
`(2n + 1)`-dimensional Sasaki-like accR manifold with `n ≥ 1`.

## Main declarations

- **Section 3.1 (Theorem 3.2 conditional derivations & Bianchi disproof)**:
  `ricciTensor_eq_of_conformalPotential`, `isAlmostEinsteinLike_of_conformalPotential`,
  `scalarCurvature_add_associated_of_conformalPotential`,
  `scalarCurvature_eq_of_conformalPotential`, `potential_sum_eq_of_conformalPotential`,
  `potential_eq_one_of_conformalPotential_critical`,
  `isEinsteinLike_iff_const_scalarCurvatures_of_conformalPotential`, and
  `not_isRBLikeAlmostSoliton_of_conformalPotential`.
- **Subsection 3.1.1 (Einstein Sasaki-like disproof, homothety parameters & coefficient check)**:
  `homothetyParamP`, `homothetyParamQ`, `homothetyParam_circle`, `homothetyParam_norm_sq`,
  `homothetyParam_denom_ne_zero_of_ne_excluded`, `homothetyParam_ne_zero_of_ne_excluded`,
  `not_isEinstein_of_isSasakiLike`, `contactHomothetyExample_ricci_and_scalarCurvatures`,
  `contactHomothetyExample_satisfies_conformal_relations`, and
  `source_erratum_contactHomothety_ricci_counterexample`.

## Source correspondence

- `main.tex`:
  Theorem 3.2 (`main.tex:382-495`, Eqs. (14)–(18)) and Subsection 3.1.1 (`main.tex:498-539`,
  Eqs. (27)–(29)).
- See `README.md` (`Refuted Key Results` and `Formalization Notes`) for full details.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open TauCeti.Manifold TauCeti.Manifold.AlmostContactBMetricStructure
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2405_14364

section Theorem32
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {S : AlmostContactBMetricStructure I M}

private lemma conformal_ricci_form {β : ℝ} {ϑ : Π x : M, TangentSpace I x}
    {lm tlm ψ tps : M → ℝ} (hsol : IsRBLikeAlmostSoliton S β ϑ lm tlm)
    (hconf : IsConformalField S.metric ϑ ψ)
    (hconf_assoc : IsConformalField S.associatedMetric ϑ tps)
    (x : M) (u v : TangentSpace I x) :
    S.cov.ricciTensor x u v =
      -(ψ x + lm x + β * S.scalarCurvature x) * S.metric x u v -
        (tps x + tlm x + β * S.associatedScalarCurvature x) * S.associatedMetric x u v := by
  have h1 := ((isRBLikeAlmostSoliton_iff S β ϑ lm tlm).1 hsol).2 x u v
  have hc1 : S.metric.lieDerivMetric S.cov ϑ x u v = 2 * ψ x * S.metric x u v := by
    rw [S.cov_def]; exact ((isConformalField_iff S.metric ϑ ψ).1 hconf).2 x u v
  have hc2 : S.associatedMetric.lieDerivMetric S.associatedCov ϑ x u v =
      2 * tps x * S.associatedMetric x u v := by
    rw [S.associatedCov_def]
    exact ((isConformalField_iff S.associatedMetric ϑ tps).1 hconf_assoc).2 x u v
  rw [hc1, hc2] at h1
  linarith

private lemma conformal_scalar_linear_relations (hs : S.IsSasakiLike) {β : ℝ}
    {ϑ : Π x : M, TangentSpace I x} {lm tlm ψ tps : M → ℝ}
    (hsol : IsRBLikeAlmostSoliton S β ϑ lm tlm)
    (hconf : IsConformalField S.metric ϑ ψ)
    (hconf_assoc : IsConformalField S.associatedMetric ϑ tps) (x : M) :
    (1 + 2 * (S.halfDim : ℝ) * β) * S.scalarCurvature x =
        -2 * (S.halfDim : ℝ) * (ψ x + lm x - 1) ∧
      (1 + 2 * (S.halfDim : ℝ) * β) * S.associatedScalarCurvature x =
        -2 * (S.halfDim : ℝ) * (tps x + tlm x - 1) := by
  have : Nonempty M := ⟨x⟩
  have hric_ael : IsAlmostEinsteinLike S
      (fun y ↦ -(ψ y + lm y + β * S.scalarCurvature y))
      (fun y ↦ -(tps y + tlm y + β * S.associatedScalarCurvature y)) 0 :=
    (isAlmostEinsteinLike_iff S _ _ _).2 fun y u v ↦ by
      rw [conformal_ricci_form hsol hconf hconf_assoc y u v]; simp only [Pi.zero_apply]; ring
  have hτ := hric_ael.scalarCurvature_eq x
  simp only [Pi.zero_apply] at hτ
  have hτstar := hric_ael.starScalarCurvature_eq x
  have hτtilde := hs.associatedScalarCurvature_eq x
  have hξ : S.cov.ricciTensor x (S.ξ x) (S.ξ x) = 2 * (S.halfDim : ℝ) := hs.ricciTensor_ξ_ξ x
  rw [conformal_ricci_form hsol hconf hconf_assoc x (S.ξ x) (S.ξ x), S.metric_ξ_ξ,
    S.associatedMetric_apply, S.φ_ξ, map_zero, S.η_ξ] at hξ
  constructor <;> linarith

/-- Conditional Ricci-tensor form from Theorem 3.2 (Eq. (14)): on a `(2n + 1)`-dimensional
Sasaki-like accR manifold (`n ≥ 1`) admitting a `β`-RB-like almost soliton with conformal
potential `ϑ` (having conformal functions `ψ` and `ψ̃` with respect to `g` and `g̃`),
`ρ = (τ / (2n) - 1) g + (τ̃ / (2n) - 1) g̃` for every `β ∈ ℝ` (see
`not_isRBLikeAlmostSoliton_of_conformalPotential` for non-existence when `M` is nonempty). -/
theorem ricciTensor_eq_of_conformalPotential (hs : S.IsSasakiLike) (hn : 1 ≤ S.halfDim)
    {β : ℝ} {ϑ : Π x : M, TangentSpace I x} {lm tlm ψ tps : M → ℝ}
    (hsol : IsRBLikeAlmostSoliton S β ϑ lm tlm)
    (hconf : IsConformalField S.metric ϑ ψ)
    (hconf_assoc : IsConformalField S.associatedMetric ϑ tps)
    (x : M) (u v : TangentSpace I x) :
    S.cov.ricciTensor x u v =
      (S.scalarCurvature x / (2 * (S.halfDim : ℝ)) - 1) * S.metric x u v +
        (S.associatedScalarCurvature x / (2 * (S.halfDim : ℝ)) - 1) *
          S.associatedMetric x u v := by
  have h2n : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
  obtain ⟨h1, h2⟩ := conformal_scalar_linear_relations hs hsol hconf hconf_assoc x
  have ha : -(ψ x + lm x + β * S.scalarCurvature x) =
      S.scalarCurvature x / (2 * (S.halfDim : ℝ)) - 1 := by
    field_simp [h2n]; linarith
  have hb : -(tps x + tlm x + β * S.associatedScalarCurvature x) =
      S.associatedScalarCurvature x / (2 * (S.halfDim : ℝ)) - 1 := by
    field_simp [h2n]; linarith
  rw [conformal_ricci_form hsol hconf hconf_assoc x u v]
  linear_combination S.metric x u v * ha + S.associatedMetric x u v * hb

/-- Conditional almost Einstein-like conclusion of Theorem 3.2:
`ρ = (τ / (2n) - 1) g + (τ̃ / (2n) - 1) g̃`. -/
theorem isAlmostEinsteinLike_of_conformalPotential (hs : S.IsSasakiLike) (hn : 1 ≤ S.halfDim)
    {β : ℝ} {ϑ : Π x : M, TangentSpace I x} {lm tlm ψ tps : M → ℝ}
    (hsol : IsRBLikeAlmostSoliton S β ϑ lm tlm)
    (hconf : IsConformalField S.metric ϑ ψ)
    (hconf_assoc : IsConformalField S.associatedMetric ϑ tps) :
    IsAlmostEinsteinLike S
      (fun x ↦ S.scalarCurvature x / (2 * (S.halfDim : ℝ)) - 1)
      (fun x ↦ S.associatedScalarCurvature x / (2 * (S.halfDim : ℝ)) - 1) 0 :=
  (isAlmostEinsteinLike_iff S _ _ _).2 fun x u v ↦ by
    rw [ricciTensor_eq_of_conformalPotential hs hn hsol hconf hconf_assoc x u v]
    simp only [Pi.zero_apply, zero_mul, add_zero]

/-- Conditional scalar-curvature sum from Theorem 3.2 (Eq. (15)):
`τ + τ̃ = 4 n (n + 1)` holds for all `β ∈ ℝ`. -/
theorem scalarCurvature_add_associated_of_conformalPotential (hs : S.IsSasakiLike)
    (hn : 1 ≤ S.halfDim) {β : ℝ} {ϑ : Π x : M, TangentSpace I x} {lm tlm ψ tps : M → ℝ}
    (hsol : IsRBLikeAlmostSoliton S β ϑ lm tlm)
    (hconf : IsConformalField S.metric ϑ ψ)
    (hconf_assoc : IsConformalField S.associatedMetric ϑ tps) (x : M) :
    S.scalarCurvature x + S.associatedScalarCurvature x =
      4 * (S.halfDim : ℝ) * ((S.halfDim : ℝ) + 1) := by
  have h2n : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
  have hξ := ricciTensor_eq_of_conformalPotential hs hn hsol hconf hconf_assoc x (S.ξ x) (S.ξ x)
  rw [hs.ricciTensor_ξ_ξ x, S.metric_ξ_ξ, S.associatedMetric_apply, S.φ_ξ, map_zero, S.η_ξ] at hξ
  field_simp [h2n] at hξ
  linarith

/-- Conditional scalar-curvature formulas from Theorem 3.2 (Eq. (16)): when `n ≥ 1` and
`β ≠ -1 / (2n)`, `τ = -2n (ψ + λ - 1) / (1 + 2n β)` and
`τ̃ = -2n (ψ̃ + λ̃ - 1) / (1 + 2n β)`. -/
theorem scalarCurvature_eq_of_conformalPotential (hs : S.IsSasakiLike) (hn : 1 ≤ S.halfDim)
    {β : ℝ} (hβ : β ≠ -(1 / (2 * (S.halfDim : ℝ))))
    {ϑ : Π x : M, TangentSpace I x} {lm tlm ψ tps : M → ℝ}
    (hsol : IsRBLikeAlmostSoliton S β ϑ lm tlm)
    (hconf : IsConformalField S.metric ϑ ψ)
    (hconf_assoc : IsConformalField S.associatedMetric ϑ tps) (x : M) :
    S.scalarCurvature x =
        -(2 * (S.halfDim : ℝ) / (1 + 2 * (S.halfDim : ℝ) * β)) * (ψ x + lm x - 1) ∧
      S.associatedScalarCurvature x =
        -(2 * (S.halfDim : ℝ) / (1 + 2 * (S.halfDim : ℝ) * β)) * (tps x + tlm x - 1) := by
  have hn0 : (S.halfDim : ℝ) ≠ 0 := by positivity
  have hdenom : 1 + 2 * (S.halfDim : ℝ) * β ≠ 0 := by
    intro h0; apply hβ
    field_simp [hn0]; linarith
  obtain ⟨h1, h2⟩ := conformal_scalar_linear_relations hs hsol hconf hconf_assoc x
  refine ⟨?_, ?_⟩ <;> field_simp [hdenom] <;> linarith

/-- Conditional potential-sum identity from Theorem 3.2 (Eq. (17)): when `n ≥ 1` and
`β ≠ -1 / (2n)`, `ψ + λ + ψ̃ + λ̃ + 2n [1 + 2(n + 1) β] = 0`. -/
theorem potential_sum_eq_of_conformalPotential (hs : S.IsSasakiLike) (hn : 1 ≤ S.halfDim)
    {β : ℝ} (hβ : β ≠ -(1 / (2 * (S.halfDim : ℝ))))
    {ϑ : Π x : M, TangentSpace I x} {lm tlm ψ tps : M → ℝ}
    (hsol : IsRBLikeAlmostSoliton S β ϑ lm tlm)
    (hconf : IsConformalField S.metric ϑ ψ)
    (hconf_assoc : IsConformalField S.associatedMetric ϑ tps) (x : M) :
    ψ x + lm x + tps x + tlm x +
      2 * (S.halfDim : ℝ) * (1 + 2 * ((S.halfDim : ℝ) + 1) * β) = 0 := by
  have h2n : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
  have hdenom : 1 + 2 * (S.halfDim : ℝ) * β ≠ 0 := by
    intro h0; apply hβ; field_simp [h2n]; linarith
  obtain ⟨hτ, hτtilde⟩ := scalarCurvature_eq_of_conformalPotential hs hn hβ hsol hconf hconf_assoc x
  have hsum := scalarCurvature_add_associated_of_conformalPotential hs hn hsol hconf hconf_assoc x
  rw [hτ, hτtilde] at hsum
  field_simp [hdenom, h2n] at hsum
  linarith

/-- Conditional critical-case identity from Theorem 3.2 (Eq. (18)): when `β = -1 / (2n)`,
`ψ + λ = 1` and `ψ̃ + λ̃ = 1`. -/
theorem potential_eq_one_of_conformalPotential_critical (hs : S.IsSasakiLike) (hn : 1 ≤ S.halfDim)
    {β : ℝ} (hβ : β = -(1 / (2 * (S.halfDim : ℝ))))
    {ϑ : Π x : M, TangentSpace I x} {lm tlm ψ tps : M → ℝ}
    (hsol : IsRBLikeAlmostSoliton S β ϑ lm tlm)
    (hconf : IsConformalField S.metric ϑ ψ)
    (hconf_assoc : IsConformalField S.associatedMetric ϑ tps) (x : M) :
    ψ x + lm x = 1 ∧ tps x + tlm x = 1 := by
  have h2n : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
  have hdenom : 1 + 2 * (S.halfDim : ℝ) * β = 0 := by rw [hβ]; field_simp [h2n]; ring
  obtain ⟨h1, h2⟩ := conformal_scalar_linear_relations hs hsol hconf hconf_assoc x
  rw [hdenom, zero_mul] at h1 h2
  refine ⟨?_, ?_⟩
  · have h0 : ψ x + lm x - 1 = 0 := by
      have hm := mul_eq_zero.mp h1.symm
      rcases hm with hneg | hz
      · exfalso; apply h2n; linarith
      · exact hz
    linarith
  · have h0 : tps x + tlm x - 1 = 0 := by
      have hm := mul_eq_zero.mp h2.symm
      rcases hm with hneg | hz
      · exfalso; apply h2n; linarith
      · exact hz
    linarith

/-- Under the hypotheses of Theorem 3.2 on a nonempty manifold (`n ≥ 1`), the manifold is
Einstein-like (with constant coefficients) if and only if `τ` and `τ̃` are constant (both sides
are vacuously conditioned on the unsatisfiable conformal-soliton hypotheses). -/
theorem isEinsteinLike_iff_const_scalarCurvatures_of_conformalPotential [Nonempty M]
    (hs : S.IsSasakiLike) (hn : 1 ≤ S.halfDim)
    {β : ℝ} {ϑ : Π x : M, TangentSpace I x} {lm tlm ψ tps : M → ℝ}
    (hsol : IsRBLikeAlmostSoliton S β ϑ lm tlm)
    (hconf : IsConformalField S.metric ϑ ψ)
    (hconf_assoc : IsConformalField S.associatedMetric ϑ tps) :
    (∃ a b c : ℝ, S.IsEinsteinLike a b c) ↔
      (∀ x y : M, S.scalarCurvature x = S.scalarCurvature y) ∧
        (∀ x y : M, S.associatedScalarCurvature x = S.associatedScalarCurvature y) := by
  constructor
  · rintro ⟨a, b, c, he⟩
    exact ⟨fun x y ↦ by rw [hs.scalarCurvature_eq_of_isEinsteinLike he x,
      hs.scalarCurvature_eq_of_isEinsteinLike he y],
      fun x y ↦ by rw [hs.associatedScalarCurvature_eq_of_isEinsteinLike he x,
        hs.associatedScalarCurvature_eq_of_isEinsteinLike he y]⟩
  · rintro ⟨hτ, hτtilde⟩
    obtain ⟨x₀⟩ := ‹Nonempty M›
    refine ⟨S.scalarCurvature x₀ / (2 * (S.halfDim : ℝ)) - 1,
      S.associatedScalarCurvature x₀ / (2 * (S.halfDim : ℝ)) - 1, 0,
      (S.isEinsteinLike_iff _ _ _).2 fun x u v ↦ ?_⟩
    rw [ricciTensor_eq_of_conformalPotential hs hn hsol hconf hconf_assoc x u v, hτ x x₀,
      hτtilde x x₀]
    simp only [zero_mul, add_zero]

omit [T2Space M] in
private lemma divBilin_associatedMetric_ξ (hs : S.IsSasakiLike) (x : M) :
    S.metric.divBilin S.cov (fun y ↦ S.associatedMetric y) x (S.ξ x) = -(2 * (S.halfDim : ℝ)) := by
  have : Nonempty M := ⟨x⟩
  have hfin : Module.finrank ℝ (TangentSpace I x) = 2 * S.halfDim + 1 :=
    S.finrank_eq_two_mul_halfDim_add_one
  have hslice : LinearMap.mk₂ ℝ
      (fun u v ↦ S.cov.derivBilinearTensor S.associatedMetric x v (S.ξ x) u)
      (fun u₁ u₂ v ↦ map_add _ u₁ u₂) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) =
      (-(1 : ℝ)) • (S.metric x).toBilinForm.compRight (S.φ x) +
        (1 : ℝ) • (-(S.metric x).toBilinForm + (S.η x).smulRight (S.η x)) := by
    ext u v
    simp only [LinearMap.mk₂_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply,
      LinearMap.BilinForm.compRight_apply, LinearMap.smulRight_apply,
      ContinuousLinearMap.toBilinForm_apply, smul_eq_mul, S.derivBilinearTensor_associatedMetric,
      S.isSasakiLike_iff_tensorF.1 hs, hs.cov_ξ, S.η_ξ, S.φ_ξ, map_zero, zero_mul, add_zero,
      map_neg, neg_apply, S.metric_apply_ξ, S.η_φ, S.metric_φ_apply, S.φ_apply_φ, map_add,
      map_smul]
    ring
  rw [S.metric.divBilin_def, hslice, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_compRight (S.metric.symm x), S.φ_def,
    (S.toAlmostContact x).trace_φ_eq_zero, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_neg, LinearMap.BilinForm.metricTrace_self, S.η_def,
    (S.isBMetric x).metricTrace_etaMulEta, hfin]
  push_cast
  ring

omit [T2Space M] in
private lemma divVec_ξ_eq_zero (hs : S.IsSasakiLike) (x : M) :
    divVec S.cov S.ξ x = 0 := by
  rw [divVec_def, show (S.cov S.ξ x).toLinearMap = -(S.φ x) from by
    ext u; simp [hs.cov_ξ], map_neg, S.φ_def, (S.toAlmostContact x).trace_φ_eq_zero, neg_zero]

omit [T2Space M] in
private lemma divBilin_etaTensor_smul_ξ (hs : S.IsSasakiLike) {f : M → ℝ} {x : M}
    (hf : MDiffAt f x) :
    S.metric.divBilin S.cov (fun y ↦ f y • S.etaTensor y) x (S.ξ x) =
      mvfderiv I f x (S.ξ x) := by
  have heq : (fun y ↦ f y • S.etaTensor y) =
      fun y ↦ f y • (S.metric y (S.ξ y)).smulRight (S.metric y (S.ξ y)) := by
    funext y; rw [S.etaTensor_def, S.ηCLM_def]
  have hrank := PseudoRiemannian.divBilin_rankOne S.isMetricCompatible
    (S.mdifferentiableAt_ξ x) hf (S.ξ x)
  rw [heq, hrank, S.metric_ξ_ξ, divVec_ξ_eq_zero hs x, hs.cov_ξ_ξ]
  simp only [map_zero, zero_apply, add_zero, mul_zero, mul_one]

omit [T2Space M] in
private lemma mdifferentiableAt_associatedMetric_apply {x : M}
    ⦃σ τ : Π y : M, TangentSpace I y⦄ (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    MDiffAt (fun y ↦ S.associatedMetric y (σ y) (τ y)) x :=
  S.associatedMetric.mdifferentiableAt_apply hσ hτ

omit [T2Space M] in
private lemma mdifferentiableAt_etaTensor_apply {x : M}
    ⦃σ τ : Π y : M, TangentSpace I y⦄ (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    MDiffAt (fun y ↦ S.etaTensor y (σ y) (τ y)) x := by
  have hfun : (fun y ↦ S.etaTensor y (σ y) (τ y)) =
      (fun y ↦ S.η y (σ y)) * (fun y ↦ S.η y (τ y)) := by
    funext y; simp [S.etaTensor_apply]
  rw [hfun]
  exact (S.mdifferentiableAt_η_apply hσ).mul (S.mdifferentiableAt_η_apply hτ)

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma mdifferentiableAt_smul_bilin {f : M → ℝ}
    {B : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ} {x : M}
    (hf : MDiffAt f x)
    (hB : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B y (σ y) (τ y)) x) :
    ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ (f y • B y) (σ y) (τ y)) x := fun _ _ hσ hτ ↦
  hf.mul (hB hσ hτ)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
private lemma mvfderiv_fun_const_mul {c : ℝ} {f : M → ℝ} {x : M} (hf : MDiffAt f x) :
    mvfderiv I (fun y ↦ c * f y) x = c • mvfderiv I f x := by
  rw [mvfderiv_fun_mul (mdifferentiableAt_const (c := c)) hf, mvfderiv_const]
  simp

private lemma ricciTensor_congr_cov
    {cov₁ cov₂ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞]
    (hcov : cov₁ = cov₂) (x : M) (u v : TangentSpace I x) :
    cov₁.ricciTensor x u v = cov₂.ricciTensor x u v := by
  subst hcov; congr!

private lemma ricciTensor_congr_metric
    {g₁ g₂ : ContMDiffNondegenerateMetric (I := I) (M := M)}
    [ContMDiffCovariantDerivative g₁.leviCivitaConnection ∞]
    [ContMDiffCovariantDerivative g₂.leviCivitaConnection ∞]
    (hg : g₁ = g₂) (x : M) (u v : TangentSpace I x) :
    g₁.leviCivitaConnection.ricciTensor x u v = g₂.leviCivitaConnection.ricciTensor x u v := by
  subst hg; congr!

/-- On a nonempty `(2n + 1)`-dimensional Sasaki-like accR manifold (`n ≥ 1`), no conformal
vector field `ϑ` (with respect to both `g` and `g̃`) can be the potential of a
`β`-RB-like almost soliton. -/
theorem not_isRBLikeAlmostSoliton_of_conformalPotential [Nonempty M] (hs : S.IsSasakiLike)
    (hn : 1 ≤ S.halfDim) (β : ℝ) (ϑ : Π x : M, TangentSpace I x)
    (lm tlm ψ tps : M → ℝ)
    (hconf : IsConformalField S.metric ϑ ψ)
    (hconf_assoc : IsConformalField S.associatedMetric ϑ tps) :
    ¬ IsRBLikeAlmostSoliton S β ϑ lm tlm := by
  intro hsol
  obtain ⟨x⟩ := ‹Nonempty M›
  have h2n : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
  let a : M → ℝ := fun y ↦ S.scalarCurvature y / (2 * (S.halfDim : ℝ)) - 1
  let b : M → ℝ := fun y ↦ S.associatedScalarCurvature y / (2 * (S.halfDim : ℝ)) - 1
  have hab_sum : ∀ y : M, a y + b y = 2 * (S.halfDim : ℝ) := by
    intro y
    have hsum := scalarCurvature_add_associated_of_conformalPotential hs hn hsol hconf hconf_assoc y
    dsimp [a, b]
    field_simp [h2n] at hsum ⊢
    linarith
  have ha_diff : ∀ y : M, MDiffAt a y := fun y ↦ by
    have ha_eq : a = fun z ↦ S.metric.scalarCurvature S.cov z / (2 * (S.halfDim : ℝ)) - 1 := by
      funext z; dsimp [a]; rw [S.scalarCurvature_def]
    rw [ha_eq]
    exact ((PseudoRiemannian.mdifferentiableAt_scalarCurvature S.metric S.cov y).div
      mdifferentiableAt_const h2n).sub mdifferentiableAt_const
  have hb_diff : ∀ y : M, MDiffAt b y := fun y ↦ by
    have hb_eq : b = fun z ↦
        S.associatedMetric.scalarCurvature S.associatedCov z / (2 * (S.halfDim : ℝ)) - 1 := by
      funext z; dsimp [b]; rw [S.associatedScalarCurvature_def]
    rw [hb_eq]
    exact ((PseudoRiemannian.mdifferentiableAt_scalarCurvature S.associatedMetric
      S.associatedCov y).div mdifferentiableAt_const h2n).sub mdifferentiableAt_const
  have hdab (y : M) : mvfderiv I a y (S.ξ y) + mvfderiv I b y (S.ξ y) = 0 := by
    have hconst : (fun z ↦ a z + b z) = fun _ ↦ 2 * (S.halfDim : ℝ) := funext hab_sum
    have h0 := congrArg (fun f : M → ℝ ↦ mvfderiv I f y (S.ξ y)) hconst
    rw [mvfderiv_fun_add (ha_diff y) (hb_diff y), add_apply, mvfderiv_const, zero_apply] at h0
    exact h0
  have hric_eq (y : M) : (S.cov.ricciTensor y).toContinuousBilinearMap =
      a y • S.metric y + b y • S.associatedMetric y := by
    ext u v
    exact ricciTensor_eq_of_conformalPotential hs hn hsol hconf hconf_assoc y u v
  have hsharp_assoc (y : M) :
      S.associatedMetric y (S.metric.sharp y (mvfderiv I b y).toLinearMap) (S.ξ y) =
        mvfderiv I b y (S.ξ y) := by
    rw [S.associatedMetric_apply, S.φ_ξ, map_zero, S.η_ξ, mul_one, ← S.metric_ξ_apply,
      S.metric.apply_apply_sharp, zero_add]
    rfl
  have hdiv_g (y : M) : mvfderiv I b y (S.ξ y) = 2 * b y := by
    have hbianchi := S.isMetricCompatible.two_mul_divBilin_ricciTensor_eq_mvfderiv_scalarCurvature
      S.isLeviCivitaConnection.torsion y (S.ξ y)
    have hdiv : S.metric.divBilin S.cov
        (fun z ↦ (S.cov.ricciTensor z).toContinuousBilinearMap) y (S.ξ y) =
        -(2 * (S.halfDim : ℝ)) * b y := by
      have hcongr : S.metric.divBilin S.cov
          (fun z ↦ (S.cov.ricciTensor z).toContinuousBilinearMap) y (S.ξ y) =
          S.metric.divBilin S.cov (fun z ↦ a z • S.metric z + b z • S.associatedMetric z) y
            (S.ξ y) :=
        congrArg (fun T ↦ S.metric.divBilin S.cov T y (S.ξ y)) (funext hric_eq)
      rw [hcongr, PseudoRiemannian.divBilin_add S.metric S.cov
          (mdifferentiableAt_smul_bilin (ha_diff y) fun _ _ hσ hτ ↦
            S.metric.mdifferentiableAt_apply hσ hτ)
          (mdifferentiableAt_smul_bilin (hb_diff y) mdifferentiableAt_associatedMetric_apply)
          (S.ξ y),
        PseudoRiemannian.divBilin_smul_metric S.isMetricCompatible (ha_diff y) (S.ξ y),
        PseudoRiemannian.divBilin_smul_fun S.metric S.cov (hb_diff y)
          mdifferentiableAt_associatedMetric_apply (S.ξ y),
        hsharp_assoc y, divBilin_associatedMetric_ξ hs y]
      linear_combination hdab y
    have hscal_eq : S.metric.scalarCurvature S.cov =
        fun z ↦ 2 * (S.halfDim : ℝ) * (a z + 1) := by
      funext z; rw [← S.scalarCurvature_def]; dsimp [a]; field_simp [h2n]; ring
    have hdτ : mvfderiv I (S.metric.scalarCurvature S.cov) y (S.ξ y) =
        2 * (S.halfDim : ℝ) * mvfderiv I a y (S.ξ y) := by
      rw [hscal_eq, mvfderiv_fun_const_mul (c := 2 * (S.halfDim : ℝ)) (f := fun z ↦ a z + 1)
          ((ha_diff y).add mdifferentiableAt_const),
        smul_apply, smul_eq_mul, mvfderiv_fun_add (ha_diff y) mdifferentiableAt_const,
        add_apply, mvfderiv_const, zero_apply, add_zero]
    rw [hdiv, hdτ] at hbianchi
    have hda : mvfderiv I a y (S.ξ y) = -2 * b y := by
      apply mul_left_cancel₀ h2n
      linarith
    linarith [hdab y]
  let S' := S.contactHomothetyStructure 0 1 (by norm_num)
  have hs' : S'.IsSasakiLike := hs.contactHomothety_isSasakiLike (by norm_num)
  have hric_eq' (y : M) : (S'.cov.ricciTensor y).toContinuousBilinearMap =
      b y • S'.metric y + ((-a y) • S'.associatedMetric y + (2 * a y) • S'.etaTensor y) := by
    ext u v
    change S'.cov.ricciTensor y u v = _
    have h1 : S'.cov.ricciTensor y u v =
        (S.contactHomothetyMetric 0 1 (by norm_num)).leviCivitaConnection.ricciTensor y u v :=
      (ricciTensor_congr_cov S'.cov_def y u v).trans
        (ricciTensor_congr_metric
          (S.contactHomothetyStructure_metric (p := 0) (q := 1) (by norm_num)) y u v)
    rw [h1, hs.contactHomothety_ricciTensor_eq (by norm_num),
      ricciTensor_eq_of_conformalPotential hs hn hsol hconf hconf_assoc y u v]
    have hm' : S'.metric y u v = S.associatedMetric y u v := by
      simp [S', S.contactHomothetyMetric_apply]
    have ham' : S'.associatedMetric y u v = -S.metric y u v + 2 * (S.η y u * S.η y v) := by
      rw [S.contactHomothetyStructure_associatedMetric_apply (p := 0) (q := 1) (by norm_num) y u v]
      ring
    have heta' : S'.etaTensor y u v = S.η y u * S.η y v := by simp [S']
    simp only [add_apply, smul_apply, smul_eq_mul, hm', ham', heta']
    change a y * S.metric y u v + b y * S.associatedMetric y u v = _
    ring
  have hdiv_g' (y : M) : mvfderiv I b y (S.ξ y) = 2 * a y := by
    have hbianchi' := S'.isMetricCompatible.two_mul_divBilin_ricciTensor_eq_mvfderiv_scalarCurvature
      S'.isLeviCivitaConnection.torsion y (S'.ξ y)
    have hna_diff : MDiffAt (fun z ↦ -a z) y := (ha_diff y).neg
    have h2a_diff : MDiffAt (fun z ↦ 2 * a z) y := mdifferentiableAt_const.mul (ha_diff y)
    have hsharp_assoc' :
        S'.associatedMetric y (S'.metric.sharp y (mvfderiv I (fun z ↦ -a z) y).toLinearMap)
          (S'.ξ y) = mvfderiv I (fun z ↦ -a z) y (S'.ξ y) := by
      rw [S'.associatedMetric_apply, S'.φ_ξ, map_zero, S'.η_ξ, mul_one, ← S'.metric_ξ_apply,
        S'.metric.apply_apply_sharp, zero_add]
      rfl
    have hdim' : S'.halfDim = S.halfDim := by
      rw [AlmostContactBMetricStructure.halfDim_def, AlmostContactBMetricStructure.halfDim_def]
    have hξ' : S'.ξ y = S.ξ y := S.contactHomothetyStructure_ξ (p := 0) (q := 1) (by norm_num) y
    have hdiv' : S'.metric.divBilin S'.cov
        (fun z ↦ (S'.cov.ricciTensor z).toContinuousBilinearMap) y (S'.ξ y) =
        2 * (S.halfDim : ℝ) * a y := by
      have hcongr : S'.metric.divBilin S'.cov
          (fun z ↦ (S'.cov.ricciTensor z).toContinuousBilinearMap) y (S'.ξ y) =
          S'.metric.divBilin S'.cov
            (fun z ↦ b z • S'.metric z + ((-a z) • S'.associatedMetric z +
              (2 * a z) • S'.etaTensor z)) y (S'.ξ y) :=
        congrArg (fun T ↦ S'.metric.divBilin S'.cov T y (S'.ξ y)) (funext hric_eq')
      have hdiv_sum2 : S'.metric.divBilin S'.cov
          (fun z ↦ (-a z) • S'.associatedMetric z + (2 * a z) • S'.etaTensor z) y (S'.ξ y) =
          S'.metric.divBilin S'.cov (fun z ↦ (-a z) • S'.associatedMetric z) y (S'.ξ y) +
            S'.metric.divBilin S'.cov (fun z ↦ (2 * a z) • S'.etaTensor z) y (S'.ξ y) :=
        PseudoRiemannian.divBilin_add S'.metric S'.cov
          (mdifferentiableAt_smul_bilin hna_diff fun _ _ hσ hτ ↦
            S'.associatedMetric.mdifferentiableAt_apply hσ hτ)
          (mdifferentiableAt_smul_bilin h2a_diff fun _ _ hσ hτ ↦
            mdifferentiableAt_etaTensor_apply hσ hτ)
          (S'.ξ y)
      rw [hcongr, PseudoRiemannian.divBilin_add S'.metric S'.cov
          (mdifferentiableAt_smul_bilin (hb_diff y) fun _ _ hσ hτ ↦
            S'.metric.mdifferentiableAt_apply hσ hτ)
          (fun _ _ hσ hτ ↦ (mdifferentiableAt_smul_bilin hna_diff fun _ _ hσ' hτ' ↦
              S'.associatedMetric.mdifferentiableAt_apply hσ' hτ') hσ hτ |>.add
            ((mdifferentiableAt_smul_bilin h2a_diff fun _ _ hσ' hτ' ↦
              mdifferentiableAt_etaTensor_apply hσ' hτ') hσ hτ))
          (S'.ξ y),
        PseudoRiemannian.divBilin_smul_metric S'.isMetricCompatible (hb_diff y) (S'.ξ y),
        hdiv_sum2,
        PseudoRiemannian.divBilin_smul_fun S'.metric S'.cov hna_diff
          (fun _ _ hσ hτ ↦ S'.associatedMetric.mdifferentiableAt_apply hσ hτ) (S'.ξ y),
        hsharp_assoc', divBilin_associatedMetric_ξ hs' y,
        divBilin_etaTensor_smul_ξ hs' h2a_diff]
      have hneg_a : mvfderiv I (fun z ↦ -a z) y (S'.ξ y) = -mvfderiv I a y (S'.ξ y) := by
        rw [mvfderiv_fun_neg, neg_apply]
      have htwo_a : mvfderiv I (fun z ↦ 2 * a z) y (S'.ξ y) = 2 * mvfderiv I a y (S'.ξ y) := by
        rw [mvfderiv_fun_const_mul (ha_diff y), smul_apply, smul_eq_mul]
      rw [hneg_a, htwo_a, hξ', hdim']
      linear_combination hdab y
    have hscal' : S'.metric.scalarCurvature S'.cov =
        fun z ↦ 2 * (S.halfDim : ℝ) * (b z + 1) := by
      funext z
      rw [S'.metric.scalarCurvature_def]
      have htr' : S'.cov.ricciTensor z =
          b z • (S'.metric z).toBilinForm +
            ((-a z) • (S'.associatedMetric z).toBilinForm +
              (2 * a z) • (S'.etaTensor z).toBilinForm) := by
        ext u v
        have he := congrArg (fun B : TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ ↦ B u v)
          (hric_eq' z)
        simpa [add_apply, smul_apply, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul] using he
      have hfin' : Module.finrank ℝ (TangentSpace I z) = 2 * S'.halfDim + 1 :=
        S'.finrank_eq_two_mul_halfDim_add_one
      have hη_tr : (S'.metric z).toBilinForm.metricTrace (S'.metric.nondegenerate z)
          (S'.etaTensor z).toBilinForm = 1 := by
        have hform : (S'.etaTensor z).toBilinForm =
            (S'.toAlmostContact z).η.smulRight (S'.toAlmostContact z).η := by
          ext u v; simp [S'.etaTensor_apply, S'.η_def]
        rw [hform]
        exact (S'.isBMetric z).metricTrace_etaMulEta
      rw [htr', LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_add,
        LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
        LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_self,
        S'.associatedMetric_toBilinForm, (S'.isBMetric z).metricTrace_associatedBMetric_self,
        hη_tr, hfin', hdim']
      push_cast
      linear_combination hab_sum z
    have hdτ' : mvfderiv I (S'.metric.scalarCurvature S'.cov) y (S'.ξ y) =
        2 * (S.halfDim : ℝ) * mvfderiv I b y (S'.ξ y) := by
      rw [hscal', mvfderiv_fun_const_mul (c := 2 * (S.halfDim : ℝ)) (f := fun z ↦ b z + 1)
          ((hb_diff y).add mdifferentiableAt_const),
        smul_apply, smul_eq_mul, mvfderiv_fun_add (hb_diff y) mdifferentiableAt_const,
        add_apply, mvfderiv_const, zero_apply, add_zero]
    rw [hdiv', hdτ', hξ'] at hbianchi'
    apply mul_left_cancel₀ h2n
    linarith
  have hb_const : b = fun _ ↦ (S.halfDim : ℝ) := by
    funext y
    have h1 := hdiv_g y
    have h2 := hdiv_g' y
    have h3 := hab_sum y
    linarith
  have h0 : mvfderiv I b x (S.ξ x) = 0 := by rw [hb_const, mvfderiv_const, zero_apply]
  have hpos : mvfderiv I b x (S.ξ x) = 2 * (S.halfDim : ℝ) := by
    have h := hdiv_g x
    rw [congrFun hb_const x] at h
    exact h
  have hn1 : (1 : ℝ) ≤ S.halfDim := Nat.one_le_cast.mpr hn
  linarith

end Theorem32

/-! ### Subsection 3.1.1: Einstein Sasaki-Like Disproof and Contact-Homothety Identities -/

section Subsection311

/-- Contact-homothetic parameter `p(t) = (1 / 2) (1 + √2 cos t)`. -/
def homothetyParamP (t : ℝ) : ℝ := (1 / 2 : ℝ) * (1 + Real.sqrt 2 * Real.cos t)

/-- Unfolding lemma for `homothetyParamP`. -/
theorem homothetyParamP_def (t : ℝ) :
    homothetyParamP t = (1 / 2 : ℝ) * (1 + Real.sqrt 2 * Real.cos t) := by rfl

/-- Contact-homothetic parameter `q(t) = -(1 / 2) (1 - √2 sin t)`. -/
def homothetyParamQ (t : ℝ) : ℝ := -(1 / 2 : ℝ) * (1 - Real.sqrt 2 * Real.sin t)

/-- Unfolding lemma for `homothetyParamQ`. -/
theorem homothetyParamQ_def (t : ℝ) :
    homothetyParamQ t = -(1 / 2 : ℝ) * (1 - Real.sqrt 2 * Real.sin t) := by rfl

/-- Circle relation `p(t)² + q(t)² - p(t) + q(t) = 0`. -/
theorem homothetyParam_circle (t : ℝ) :
    homothetyParamP t ^ 2 + homothetyParamQ t ^ 2 - homothetyParamP t + homothetyParamQ t = 0 := by
  unfold homothetyParamP homothetyParamQ
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsc : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  ring_nf
  rw [hsq]
  linear_combination (1 / 2 : ℝ) * hsc

/-- Radius identity `p(t)² + q(t)² = (1 / √2) (√2 + cos t - sin t)`. -/
theorem homothetyParam_norm_sq (t : ℝ) :
    homothetyParamP t ^ 2 + homothetyParamQ t ^ 2 =
      (1 / Real.sqrt 2) * (Real.sqrt 2 + Real.cos t - Real.sin t) := by
  have hc := homothetyParam_circle t
  have hdiff : homothetyParamP t - homothetyParamQ t =
      (1 / Real.sqrt 2) * (Real.sqrt 2 + Real.cos t - Real.sin t) := by
    unfold homothetyParamP homothetyParamQ
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]
    linear_combination (Real.cos t - Real.sin t) * hsq
  linarith

/-- Exclusion of `t = (8l + 3) π / 4` (`l ∈ ℤ`) ensures `√2 + cos t - sin t ≠ 0`. -/
theorem homothetyParam_denom_ne_zero_of_ne_excluded {t : ℝ}
    (ht : ∀ l : ℤ, t ≠ (8 * (l : ℝ) + 3) * (Real.pi / 4)) :
    Real.sqrt 2 + Real.cos t - Real.sin t ≠ 0 := by
  intro h0
  have hsin : Real.sin (t - Real.pi / 4) = 1 := by
    rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination -(Real.sqrt 2 / 2) * h0 + (1 / 2 : ℝ) * hsq
  obtain ⟨l, hl⟩ := Real.sin_eq_one_iff.mp hsin
  apply ht l
  linarith

/-- Exclusion of `t = (8l + 3) π / 4` (`l ∈ ℤ`) ensures `p(t)² + q(t)² ≠ 0`. -/
theorem homothetyParam_ne_zero_of_ne_excluded {t : ℝ}
    (ht : ∀ l : ℤ, t ≠ (8 * (l : ℝ) + 3) * (Real.pi / 4)) :
    homothetyParamP t ^ 2 + homothetyParamQ t ^ 2 ≠ 0 := by
  rw [homothetyParam_norm_sq]
  exact mul_ne_zero (one_div_ne_zero (by positivity))
    (homothetyParam_denom_ne_zero_of_ne_excluded ht)

section ContactHomothetyExample
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {S : AlmostContactBMetricStructure I M}

/-- **Non-existence of Einstein Sasaki-like accR manifolds**: on any nonempty
`(2n + 1)`-dimensional Sasaki-like accR manifold (`n ≥ 1`), the metric `g` cannot be Einstein
(`Ric = a g` for any `a : ℝ`, and in particular `a = 2n`). -/
theorem not_isEinstein_of_isSasakiLike [Nonempty M] (hs : S.IsSasakiLike)
    (hn : 1 ≤ S.halfDim) (a : ℝ) : ¬ S.IsEinstein a := by
  intro hEa
  obtain ⟨x⟩ := ‹Nonempty M›
  have ha : a = 2 * (S.halfDim : ℝ) := by
    have hξ := (S.isEinstein_iff a).1 hEa x (S.ξ x) (S.ξ x)
    rw [hs.ricciTensor_ξ_ξ x, S.metric_ξ_ξ x, mul_one] at hξ
    exact hξ.symm
  have hE : S.IsEinstein (2 * (S.halfDim : ℝ)) := ha ▸ hEa
  let S' := S.contactHomothetyStructure 0 1 (by norm_num)
  have hs' : S'.IsSasakiLike := hs.contactHomothety_isSasakiLike (by norm_num)
  have hE' : S'.IsEinsteinLike 0 (-(2 * (S.halfDim : ℝ))) (4 * (S.halfDim : ℝ)) := by
    rw [S'.isEinsteinLike_iff]
    intro y u v
    rw [hs.contactHomothety_ricciTensor_of_isEinstein hE (by norm_num) y u v]
    ring
  have hdim' : S'.halfDim = S.halfDim := by
    rw [AlmostContactBMetricStructure.halfDim_def, AlmostContactBMetricStructure.halfDim_def]
  have hτ' : ∀ y : M, S'.metric.scalarCurvature S'.cov y = 2 * (S.halfDim : ℝ) := fun y ↦ by
    rw [← S'.scalarCurvature_def, hs'.scalarCurvature_eq_of_isEinsteinLike hE' y, hdim']
    ring
  have hbianchi := S'.isMetricCompatible.two_mul_divBilin_ricciTensor_eq_mvfderiv_scalarCurvature
    S'.isLeviCivitaConnection.torsion x (S'.ξ x)
  have hcongr : (fun y ↦ (S'.cov.ricciTensor y).toContinuousBilinearMap) = S'.ricciCLM := by
    funext y; ext u v; exact (S'.ricciCLM_apply y u v).symm
  rw [hcongr, hs'.div_ricci_ξ_of_isEinsteinLike hE' x] at hbianchi
  have hconst : S'.metric.scalarCurvature S'.cov = fun _ ↦ 2 * (S.halfDim : ℝ) := funext hτ'
  rw [hconst, mvfderiv_const, zero_apply, hdim'] at hbianchi
  have hn1 : (1 : ℝ) ≤ S.halfDim := Nat.one_le_cast.mpr hn
  nlinarith

/-- Conditional contact-homothetic Ricci and scalar-curvature formulas (Subsection 3.1.1,
Eq. (28)): assuming `S.IsSasakiLike` and `S.IsEinstein (2 * n)` along `(p(t), q(t))`
(`t ≠ (8l + 3) π / 4`), the Ricci tensor has vanishing `η ⊗ η` component and `τ, τ̃` satisfy
Eq. (28) (see `not_isEinstein_of_isSasakiLike` for non-existence when `n ≥ 1` and `M` is
nonempty). -/
theorem contactHomothetyExample_ricci_and_scalarCurvatures (hs : S.IsSasakiLike)
    (hE : S.IsEinstein (2 * (S.halfDim : ℝ))) {t : ℝ}
    (ht : ∀ l : ℤ, t ≠ (8 * (l : ℝ) + 3) * (Real.pi / 4)) (x : M) :
    let hpq := homothetyParam_ne_zero_of_ne_excluded ht
    let St := S.contactHomothetyStructure (homothetyParamP t) (homothetyParamQ t) hpq
    let n : ℝ := S.halfDim
    (∀ u v : TangentSpace I x,
      St.cov.ricciTensor x u v =
        (2 * n / (homothetyParamP t ^ 2 + homothetyParamQ t ^ 2)) *
          (homothetyParamP t * St.metric x u v - homothetyParamQ t * St.associatedMetric x u v)) ∧
      St.scalarCurvature x =
        2 * n * (((n + 1) * Real.sqrt 2 + (2 * n + 1) * Real.cos t - Real.sin t) /
          (Real.sqrt 2 + Real.cos t - Real.sin t)) ∧
      St.associatedScalarCurvature x =
        2 * n * (((n + 1) * Real.sqrt 2 + Real.cos t - (2 * n + 1) * Real.sin t) /
          (Real.sqrt 2 + Real.cos t - Real.sin t)) := by
  dsimp only
  set hpq := homothetyParam_ne_zero_of_ne_excluded ht
  set St := S.contactHomothetyStructure (homothetyParamP t) (homothetyParamQ t) hpq
  have hden : Real.sqrt 2 + Real.cos t - Real.sin t ≠ 0 :=
    homothetyParam_denom_ne_zero_of_ne_excluded ht
  have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsq2_pow : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc := homothetyParam_circle t
  have hnorm := homothetyParam_norm_sq t
  refine ⟨fun u v ↦ ?_, ?_, ?_⟩
  · rw [hs.contactHomothety_ricciTensor_of_isEinstein hE hpq x u v]
    have h0 : homothetyParamP t ^ 2 + homothetyParamQ t ^ 2 -
        homothetyParamP t + homothetyParamQ t = 0 := hc
    rw [h0]; ring
  · rw [hs.contactHomothety_scalarCurvature_of_isEinstein hE hpq x, hnorm]
    unfold homothetyParamP
    field_simp [hden, hsq2]
    ring_nf; rw [hsq2_pow]; ring
  · rw [hs.contactHomothety_associatedScalarCurvature_of_isEinstein hE hpq x, hnorm]
    unfold homothetyParamQ
    field_simp [hden, hsq2]
    ring_nf; rw [hsq2_pow]; ring

/-- Conditional verification of Eqs. (29) and (18) in Subsection 3.1.1: defining `rhs1` and
`rhs2` (`ψ + λ` and `ψ̃ + λ̃`) by Eq. (29) satisfies the algebraic relations of Eqs. (16)–(17)
for `β ≠ -1 / (2n)` and reduces to Eq. (18) (`rhs1 = 1, rhs2 = 1`) for `β = -1 / (2n)`. -/
theorem contactHomothetyExample_satisfies_conformal_relations (hs : S.IsSasakiLike)
    (hE : S.IsEinstein (2 * (S.halfDim : ℝ))) (hn : 1 ≤ S.halfDim) {t : ℝ}
    (ht : ∀ l : ℤ, t ≠ (8 * (l : ℝ) + 3) * (Real.pi / 4)) (β : ℝ) (x : M) :
    let hpq := homothetyParam_ne_zero_of_ne_excluded ht
    let St := S.contactHomothetyStructure (homothetyParamP t) (homothetyParamQ t) hpq
    let n : ℝ := S.halfDim
    let rhs1 := 1 - (1 + 2 * n * β) *
      (((n + 1) * Real.sqrt 2 + (2 * n + 1) * Real.cos t - Real.sin t) /
        (Real.sqrt 2 + Real.cos t - Real.sin t))
    let rhs2 := 1 - (1 + 2 * n * β) *
      (((n + 1) * Real.sqrt 2 + Real.cos t - (2 * n + 1) * Real.sin t) /
        (Real.sqrt 2 + Real.cos t - Real.sin t))
    (β ≠ -(1 / (2 * n)) →
      St.scalarCurvature x = -(2 * n / (1 + 2 * n * β)) * (rhs1 - 1) ∧
      St.associatedScalarCurvature x = -(2 * n / (1 + 2 * n * β)) * (rhs2 - 1) ∧
      rhs1 + rhs2 + 2 * n * (1 + 2 * (n + 1) * β) = 0) ∧
    (β = -(1 / (2 * n)) → rhs1 = 1 ∧ rhs2 = 1) := by
  dsimp only
  have h2n : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
  have hden : Real.sqrt 2 + Real.cos t - Real.sin t ≠ 0 :=
    homothetyParam_denom_ne_zero_of_ne_excluded ht
  obtain ⟨_, hτ, hτtilde⟩ := contactHomothetyExample_ricci_and_scalarCurvatures hs hE ht x
  refine ⟨fun hβ ↦ ?_, fun hβ ↦ ?_⟩
  · have hdenom : 1 + 2 * (S.halfDim : ℝ) * β ≠ 0 := by
      intro h0; apply hβ; field_simp [h2n]; linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hτ]; field_simp [hdenom, hden]; ring
    · rw [hτtilde]; field_simp [hdenom, hden]; ring
    · field_simp [hden]; ring
  · rw [hβ]; constructor <;> (field_simp [h2n, hden]; ring)

/-- Subsidiary algebraic check for the omitted `+ q` coefficient in the contact-homothetic Ricci
formula: on any Sasaki-like accR manifold (`n ≥ 1`), omitting `+ q` in the `η ⊗ η` coefficient
violates `ρ_{p,q}(ξ, ξ) = 2n` whenever `p² + q² ≠ 0` and `q ≠ 0`. -/
theorem source_erratum_contactHomothety_ricci_counterexample (hs : S.IsSasakiLike)
    (hn : 1 ≤ S.halfDim) {p q : ℝ} (hpq : p ^ 2 + q ^ 2 ≠ 0) (hq : q ≠ 0) (x : M) :
    let Spq := S.contactHomothetyStructure p q hpq
    Spq.cov.ricciTensor x (Spq.ξ x) (Spq.ξ x) ≠
      (2 * (S.halfDim : ℝ) / (p ^ 2 + q ^ 2)) *
        (p * Spq.metric x (Spq.ξ x) (Spq.ξ x) -
          q * Spq.associatedMetric x (Spq.ξ x) (Spq.ξ x) +
          (p ^ 2 + q ^ 2 - p) * (Spq.η x (Spq.ξ x) * Spq.η x (Spq.ξ x))) := by
  dsimp only
  set Spq := S.contactHomothetyStructure p q hpq
  have hn1 : (1 : ℝ) ≤ S.halfDim := Nat.one_le_cast.mpr hn
  have h2n : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
  rw [(hs.contactHomothety_isSasakiLike hpq).ricciTensor_ξ_ξ x, Spq.metric_ξ_ξ,
    Spq.associatedMetric_apply, Spq.φ_ξ, map_zero, Spq.η_ξ]
  intro heq
  rw [AlmostContactBMetricStructure.halfDim_def, AlmostContactBMetricStructure.halfDim_def] at heq
  have hmul := congrArg (· * (p ^ 2 + q ^ 2)) heq
  field_simp [hpq] at hmul
  rw [AlmostContactBMetricStructure.halfDim_def] at h2n
  have hq0 : 2 * (((Module.finrank ℝ E - 1) / 2 : ℕ) : ℝ) * q = 0 := by linarith
  rcases mul_eq_zero.mp hq0 with h0 | h0
  · exact h2n h0
  · exact hq h0

end ContactHomothetyExample
end Subsection311
end Papers.arxiv_2405_14364
end
