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

/-!
# $\beta$-RB Almost Solitons with Conformal Potential on Sasaki-Like Manifolds

Formalization of Section 3.1 (Theorem 3.2, `\label{thm:conf}`) and Subsection 3.1.1 (contact
homothetic transformation example) of Mancho Manev, *"Ricci--Bourguignon Almost Solitons with
Special Potential on Sasaki-like Almost Contact Complex Riemannian Manifolds"*
(`arXiv:2405.14364v1`).

## Main declarations

- **Theorem 3.2 (`\label{thm:conf}`)**:
  `ricciTensor_eq_of_conformalPotential` (`\eqref{concl-go-Sl}`),
  `isAlmostEinsteinLike_of_conformalPotential`,
  `scalarCurvature_add_associated_of_conformalPotential` (`\eqref{concl-tttt-Sl}`),
  `scalarCurvature_eq_of_conformalPotential` (`\eqref{concl-tau-Sl}`),
  `potential_sum_eq_of_conformalPotential` (`\eqref{rel-Sl}`),
  `potential_eq_one_of_conformalPotential_critical` (`\eqref{func-case}`),
  `isEinsteinLike_iff_const_scalarCurvatures_of_conformalPotential`.
- **Subsection 3.1.1 (Contact homothetic example & coefficient check)**:
  `homothetyParamP`, `homothetyParamQ`, `homothetyParam_circle`,
  `homothetyParam_denom_ne_zero_of_ne_excluded`,
  `contactHomothetyExample_ricci_and_scalarCurvatures` (`\eqref{Ex1-ttt=}`),
  `contactHomothetyExample_satisfies_conformal_relations` (`\eqref{Ex1-psilm}`), and
  `source_erratum_contactHomothety_ricci_counterexample`.

## Source correspondence

- `main.tex`:
  Theorem 3.2 (`\label{thm:conf}`, `\eqref{concl-go-Sl}`–`\eqref{func-case}`) and
  Subsection 3.1.1 (`\eqref{Ex1-ttt}`–`\eqref{Ex1-psilm}`).
- See `Papers/arxiv_2405_14364/README.md` (`Formalization Notes`) for notes on the
  `IsAlmostEinsteinLike` vs. `IsEinsteinLike` formulation (`a, b` depend on `τ, τ̃`) and the
  `+ q` coefficient adjustment in Subsection 3.1.1.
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
  have h1 := (isRBLikeAlmostSoliton_iff S β ϑ lm tlm).1 hsol x u v
  have hc1 : S.metric.lieDerivMetric S.cov ϑ x u v = 2 * ψ x * S.metric x u v := by
    rw [S.cov_def]; exact (isConformalField_iff S.metric ϑ ψ).1 hconf x u v
  have hc2 : S.associatedMetric.lieDerivMetric S.associatedCov ϑ x u v =
      2 * tps x * S.associatedMetric x u v := by
    rw [S.associatedCov_def]
    exact (isConformalField_iff S.associatedMetric ϑ tps).1 hconf_assoc x u v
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

/-- **Theorem 3.2 (`\label{thm:conf}`, `\eqref{concl-go-Sl}`)**: on a `(2n + 1)`-dimensional
Sasaki-like accR manifold (`n ≥ 1`) admitting a `β`-RB-like almost soliton with conformal
potential `ϑ` (having conformal functions `ψ` and `ψ̃` with respect to `g` and `g̃`), the Ricci
tensor has the universal form `ρ = (τ / (2n) - 1) g + (τ̃ / (2n) - 1) g̃` for every `β ∈ ℝ`. -/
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

/-- Almost Einstein-like conclusion of Theorem 3.2 (`\label{thm:conf}`):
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
    rw [ricciTensor_eq_of_conformalPotential hs hn hsol hconf hconf_assoc x u v]; simp

/-- **Theorem 3.2 (`\eqref{concl-tttt-Sl}`)**: `τ + τ̃ = 4 n (n + 1)` holds for all `β ∈ ℝ`. -/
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

/-- **Theorem 3.2 (`\eqref{concl-tau-Sl}`)**: when `β ≠ -1 / (2n)`, the scalar curvatures `τ`
and `τ̃` are given separately by `τ = -2n (ψ + λ - 1) / (1 + 2n β)` and
`τ̃ = -2n (ψ̃ + λ̃ - 1) / (1 + 2n β)`. -/
theorem scalarCurvature_eq_of_conformalPotential (hs : S.IsSasakiLike)
    {β : ℝ} (hβ : β ≠ -(1 / (2 * (S.halfDim : ℝ))))
    {ϑ : Π x : M, TangentSpace I x} {lm tlm ψ tps : M → ℝ}
    (hsol : IsRBLikeAlmostSoliton S β ϑ lm tlm)
    (hconf : IsConformalField S.metric ϑ ψ)
    (hconf_assoc : IsConformalField S.associatedMetric ϑ tps) (x : M) :
    S.scalarCurvature x =
        -(2 * (S.halfDim : ℝ) / (1 + 2 * (S.halfDim : ℝ) * β)) * (ψ x + lm x - 1) ∧
      S.associatedScalarCurvature x =
        -(2 * (S.halfDim : ℝ) / (1 + 2 * (S.halfDim : ℝ) * β)) * (tps x + tlm x - 1) := by
  have hdenom : 1 + 2 * (S.halfDim : ℝ) * β ≠ 0 := by
    intro h0; apply hβ
    have hn0 : (S.halfDim : ℝ) ≠ 0 := by
      intro hn'; rw [hn', mul_zero, zero_mul, add_zero] at h0; exact one_ne_zero h0
    field_simp [hn0]; linarith
  obtain ⟨h1, h2⟩ := conformal_scalar_linear_relations hs hsol hconf hconf_assoc x
  refine ⟨?_, ?_⟩ <;> field_simp [hdenom] <;> linarith

/-- **Theorem 3.2 (`\eqref{rel-Sl}`)**: when `β ≠ -1 / (2n)`,
`ψ + λ + ψ̃ + λ̃ + 2n [1 + 2(n + 1) β] = 0`. -/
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
  obtain ⟨hτ, hτtilde⟩ := scalarCurvature_eq_of_conformalPotential hs hβ hsol hconf hconf_assoc x
  have hsum := scalarCurvature_add_associated_of_conformalPotential hs hn hsol hconf hconf_assoc x
  rw [hτ, hτtilde] at hsum
  field_simp [hdenom, h2n] at hsum
  linarith

/-- **Theorem 3.2 (`\eqref{func-case}`)**: in the critical case `β = -1 / (2n)`,
`ψ + λ = 1` and `ψ̃ + λ̃ = 1`. -/
theorem potential_eq_one_of_conformalPotential_critical (hs : S.IsSasakiLike) (hn : 1 ≤ S.halfDim)
    {β : ℝ} (hβ : β = -(1 / (2 * (S.halfDim : ℝ))))
    {ϑ : Π x : M, TangentSpace I x} {lm tlm ψ tps : M → ℝ}
    (hsol : IsRBLikeAlmostSoliton S β ϑ lm tlm)
    (hconf : IsConformalField S.metric ϑ ψ)
    (hconf_assoc : IsConformalField S.associatedMetric ϑ tps) (x : M) :
    ψ x + lm x = 1 ∧ tps x + tlm x = 1 := by
  have hn1 : (1 : ℝ) ≤ S.halfDim := Nat.one_le_cast.mpr hn
  have h2n : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
  have hdenom : 1 + 2 * (S.halfDim : ℝ) * β = 0 := by rw [hβ]; field_simp [h2n]; ring
  obtain ⟨h1, h2⟩ := conformal_scalar_linear_relations hs hsol hconf hconf_assoc x
  rw [hdenom, zero_mul] at h1 h2
  refine ⟨?_, ?_⟩
  · have h0 : ψ x + lm x - 1 = 0 := by
      have hm := mul_eq_zero.mp h1.symm
      rcases hm with hneg | hz
      · exfalso; linarith
      · exact hz
    linarith
  · have h0 : tps x + tlm x - 1 = 0 := by
      have hm := mul_eq_zero.mp h2.symm
      rcases hm with hneg | hz
      · exfalso; linarith
      · exact hz
    linarith

/-- Under the hypotheses of Theorem 3.2 on a nonempty manifold (`n ≥ 1`), the manifold is
Einstein-like (with constant coefficients) if and only if `τ` and `τ̃` are constant. -/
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
    simp

end Theorem32

/-! ### Subsection 3.1.1: Example of a $\beta$-RB Almost Soliton with Conformal Potential -/

section Subsection311

/-- Parameter `p(t) = (1 / 2) (1 + √2 cos t)` in Subsection 3.1.1. -/
def homothetyParamP (t : ℝ) : ℝ := (1 / 2 : ℝ) * (1 + Real.sqrt 2 * Real.cos t)

/-- Parameter `q(t) = -(1 / 2) (1 - √2 sin t)` in Subsection 3.1.1. -/
def homothetyParamQ (t : ℝ) : ℝ := -(1 / 2 : ℝ) * (1 - Real.sqrt 2 * Real.sin t)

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

/-- **Subsection 3.1.1 (`\eqref{Ex1-ttt=}`)**: on the contact homothetic image of an Einstein
Sasaki-like manifold (`Ric = 2n g`) along `(p(t), q(t))` (`t ≠ (8l + 3) π / 4`), the Ricci tensor
has vanishing `η ⊗ η` component and the scalar curvatures `τ`, `τ̃` match `\eqref{Ex1-ttt=}`. -/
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

/-- Verification of `\eqref{Ex1-psilm}` and `\eqref{func-case}` in Subsection 3.1.1: defining
`ψ + λ` and `ψ̃ + λ̃` by `\eqref{Ex1-psilm}` satisfies `\eqref{concl-tau-Sl}` and `\eqref{rel-Sl}`
for `β ≠ -1 / (2n)` and reduces to `\eqref{func-case}` (`ψ + λ = 1, ψ̃ + λ̃ = 1`) for
`β = -1 / (2n)`. -/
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

/-- **Counterexample for the omitted `+ q` coefficient (Subsection 3.1.1)**: omitting `+ q` in the
`η ⊗ η` coefficient of `ρ` (writing `(2n / (p² + q²)) (p g_{p,q} - q g̃_{p,q} + (p² + q² - p) η
⊗ η)`)
violates `ρ(ξ, ξ) = 2n` whenever `n ≥ 1`, `p² + q² ≠ 0`, and `q ≠ 0`. -/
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
