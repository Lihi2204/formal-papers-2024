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

/-!
# $\beta$-RB Almost Solitons with Vertical Potential on Sasaki-Like Manifolds

Formalization of Section 3.2 (Theorem 3.3) of Mancho Manev, *"Ricci--Bourguignon Almost Solitons
with Special Potential on Sasaki-like Almost Contact Complex Riemannian Manifolds"*
(`arXiv:2405.14364v1`).

## Main declarations

- `vertical_ricci_raw_form`, `deriv_potential_xi_raw`, `deriv_potential_eq_eta_smul`
- `ricciTensor_eq_of_verticalPotential`, `isAlmostEinsteinLike_of_verticalPotential`
- `scalarCurvature_eq_of_verticalPotential`, `deriv_potential_xi_eq_of_verticalPotential`
- `critical_relations_of_verticalPotential`,
  `isEinsteinLike_iff_const_scalarCurvatures_of_verticalPotential`.

## Source correspondence

- `main.tex`:
  Section 3.2 (Eqs. (30)–(31), `main.tex:555-565`) and Theorem 3.3 (Eqs. (32)–(36),
  `main.tex:569-599`).
- See `README.md` (`Formalization Notes`) for the note on the `IsAlmostEinsteinLike` vs.
  `IsEinsteinLike` formulation (`a, b, c` depend on `τ, τ̃`).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open TauCeti.Manifold TauCeti.Manifold.AlmostContactBMetricStructure
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2405_14364

section Theorem33
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {S : AlmostContactBMetricStructure I M}

/-- Intermediate Ricci decomposition for a vertical potential `ϑ = k • ξ`. -/
theorem vertical_ricci_raw_form (hs : S.IsSasakiLike) {β : ℝ}
    {ϑ : Π x : M, TangentSpace I x} {lm tlm k : M → ℝ}
    (hk : ∀ x : M, MDiffAt k x) (hvert : IsVerticalField S ϑ k)
    (hsol : IsRBLikeAlmostSoliton S β ϑ lm tlm) (x : M) (u v : TangentSpace I x) :
    S.cov.ricciTensor x u v =
      -(lm x + β * S.scalarCurvature x + k x) * S.metric x u v -
        (tlm x + β * S.associatedScalarCurvature x - k x) * S.associatedMetric x u v -
        (mvfderiv I k x u * S.η x v + mvfderiv I k x v * S.η x u) := by
  have hϑ : ϑ = fun y ↦ k y • S.ξ y := funext ((isVerticalField_iff S ϑ k).1 hvert)
  have h1 := ((isRBLikeAlmostSoliton_iff S β ϑ lm tlm).1 hsol).2 x u v
  rw [hϑ, hs.lieDerivMetric_smul_ξ (hk x) u v,
    hs.lieDerivAssociatedMetric_smul_ξ (hk x) u v] at h1
  linarith

/-- Reeb derivative `dk(ξ)` for a vertical potential function `k`. -/
theorem deriv_potential_xi_raw (hs : S.IsSasakiLike) {β : ℝ}
    {ϑ : Π x : M, TangentSpace I x} {lm tlm k : M → ℝ}
    (hk : ∀ x : M, MDiffAt k x) (hvert : IsVerticalField S ϑ k)
    (hsol : IsRBLikeAlmostSoliton S β ϑ lm tlm) (x : M) :
    mvfderiv I k x (S.ξ x) =
      -(1 / 2 : ℝ) *
        (lm x + tlm x + β * (S.scalarCurvature x + S.associatedScalarCurvature x) +
          2 * (S.halfDim : ℝ)) := by
  have hξ := vertical_ricci_raw_form hs hk hvert hsol x (S.ξ x) (S.ξ x)
  rw [hs.ricciTensor_ξ_ξ x, S.metric_ξ_ξ, S.associatedMetric_apply, S.φ_ξ, map_zero, S.η_ξ] at hξ
  linarith

/-- Horizontal constancy `dk(u) = dk(ξ) η(u)` for every tangent vector `u`. -/
theorem deriv_potential_eq_eta_smul (hs : S.IsSasakiLike) {β : ℝ}
    {ϑ : Π x : M, TangentSpace I x} {lm tlm k : M → ℝ}
    (hk : ∀ x : M, MDiffAt k x) (hvert : IsVerticalField S ϑ k)
    (hsol : IsRBLikeAlmostSoliton S β ϑ lm tlm) (x : M) (u : TangentSpace I x) :
    mvfderiv I k x u = mvfderiv I k x (S.ξ x) * S.η x u := by
  have hu := vertical_ricci_raw_form hs hk hvert hsol x u (S.ξ x)
  have hξ := deriv_potential_xi_raw hs hk hvert hsol x
  rw [hs.ricciTensor_ξ_right x u, S.metric_apply_ξ,
    S.associatedMetric_apply, S.φ_ξ, map_zero, S.η_ξ] at hu
  linear_combination hu - 2 * S.η x u * hξ

private lemma vertical_ricci_expanded (hs : S.IsSasakiLike) {β : ℝ}
    {ϑ : Π x : M, TangentSpace I x} {lm tlm k : M → ℝ}
    (hk : ∀ x : M, MDiffAt k x) (hvert : IsVerticalField S ϑ k)
    (hsol : IsRBLikeAlmostSoliton S β ϑ lm tlm) (x : M) (u v : TangentSpace I x) :
    S.cov.ricciTensor x u v =
      -(lm x + β * S.scalarCurvature x + k x) * S.metric x u v -
        (tlm x + β * S.associatedScalarCurvature x - k x) * S.associatedMetric x u v +
        (lm x + tlm x + β * (S.scalarCurvature x + S.associatedScalarCurvature x) +
          2 * (S.halfDim : ℝ)) * (S.η x u * S.η x v) := by
  rw [vertical_ricci_raw_form hs hk hvert hsol x u v,
    deriv_potential_eq_eta_smul hs hk hvert hsol x u,
    deriv_potential_eq_eta_smul hs hk hvert hsol x v,
    deriv_potential_xi_raw hs hk hvert hsol x]
  ring

private lemma vertical_scalar_linear_relations (hs : S.IsSasakiLike) {β : ℝ}
    {ϑ : Π x : M, TangentSpace I x} {lm tlm k : M → ℝ}
    (hk : ∀ x : M, MDiffAt k x) (hvert : IsVerticalField S ϑ k)
    (hsol : IsRBLikeAlmostSoliton S β ϑ lm tlm) (x : M) :
    (1 + 2 * (S.halfDim : ℝ) * β) * S.scalarCurvature x =
        -2 * (S.halfDim : ℝ) * (lm x + k x - 1) ∧
      (1 + 2 * (S.halfDim : ℝ) * β) * S.associatedScalarCurvature x =
        -2 * (S.halfDim : ℝ) * (tlm x - k x - 1) := by
  have : Nonempty M := ⟨x⟩
  have hric_ael : IsAlmostEinsteinLike S
      (fun y ↦ -(lm y + β * S.scalarCurvature y + k y))
      (fun y ↦ -(tlm y + β * S.associatedScalarCurvature y - k y))
      (fun y ↦ lm y + tlm y + β * (S.scalarCurvature y + S.associatedScalarCurvature y) +
        2 * (S.halfDim : ℝ)) :=
    (isAlmostEinsteinLike_iff S _ _ _).2 fun y u v ↦ by
      rw [vertical_ricci_expanded hs hk hvert hsol y u v]; ring
  have hτ := hric_ael.scalarCurvature_eq x
  have hτstar := hric_ael.starScalarCurvature_eq x
  have hτtilde := hs.associatedScalarCurvature_eq x
  constructor <;> linarith

/-- On a `(2n + 1)`-dimensional Sasaki-like accR manifold (`n ≥ 1`) admitting a `β`-RB-like almost
soliton with vertical potential `ϑ = k ξ`, the Ricci tensor satisfies
`ρ = (τ / (2n) - 1) g + (τ̃ / (2n) - 1) g̃ - {(τ + τ̃) / (2n) - 2(n + 1)} η ⊗ η`
for every `β ∈ ℝ`. -/
theorem ricciTensor_eq_of_verticalPotential (hs : S.IsSasakiLike) (hn : 1 ≤ S.halfDim)
    {β : ℝ} {ϑ : Π x : M, TangentSpace I x} {lm tlm k : M → ℝ}
    (hk : ∀ x : M, MDiffAt k x) (hvert : IsVerticalField S ϑ k)
    (hsol : IsRBLikeAlmostSoliton S β ϑ lm tlm) (x : M) (u v : TangentSpace I x) :
    S.cov.ricciTensor x u v =
      (S.scalarCurvature x / (2 * (S.halfDim : ℝ)) - 1) * S.metric x u v +
        (S.associatedScalarCurvature x / (2 * (S.halfDim : ℝ)) - 1) * S.associatedMetric x u v -
        ((S.scalarCurvature x + S.associatedScalarCurvature x) / (2 * (S.halfDim : ℝ)) -
          2 * ((S.halfDim : ℝ) + 1)) * (S.η x u * S.η x v) := by
  have h2n : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
  obtain ⟨h1, h2⟩ := vertical_scalar_linear_relations hs hk hvert hsol x
  have ha : -(lm x + β * S.scalarCurvature x + k x) =
      S.scalarCurvature x / (2 * (S.halfDim : ℝ)) - 1 := by
    field_simp [h2n]; linarith
  have hb : -(tlm x + β * S.associatedScalarCurvature x - k x) =
      S.associatedScalarCurvature x / (2 * (S.halfDim : ℝ)) - 1 := by
    field_simp [h2n]; linarith
  have hc : lm x + tlm x + β * (S.scalarCurvature x + S.associatedScalarCurvature x) +
      2 * (S.halfDim : ℝ) =
      -((S.scalarCurvature x + S.associatedScalarCurvature x) / (2 * (S.halfDim : ℝ)) -
        2 * ((S.halfDim : ℝ) + 1)) := by
    field_simp [h2n]; linarith
  rw [vertical_ricci_expanded hs hk hvert hsol x u v]
  linear_combination S.metric x u v * ha + S.associatedMetric x u v * hb +
    (S.η x u * S.η x v) * hc

/-- Almost Einstein-like conclusion for vertical-potential `β`-RB-like almost solitons on
Sasaki-like manifolds (`n ≥ 1`). -/
theorem isAlmostEinsteinLike_of_verticalPotential (hs : S.IsSasakiLike) (hn : 1 ≤ S.halfDim)
    {β : ℝ} {ϑ : Π x : M, TangentSpace I x} {lm tlm k : M → ℝ}
    (hk : ∀ x : M, MDiffAt k x) (hvert : IsVerticalField S ϑ k)
    (hsol : IsRBLikeAlmostSoliton S β ϑ lm tlm) :
    IsAlmostEinsteinLike S
      (fun x ↦ S.scalarCurvature x / (2 * (S.halfDim : ℝ)) - 1)
      (fun x ↦ S.associatedScalarCurvature x / (2 * (S.halfDim : ℝ)) - 1)
      (fun x ↦ -((S.scalarCurvature x + S.associatedScalarCurvature x) /
        (2 * (S.halfDim : ℝ)) - 2 * ((S.halfDim : ℝ) + 1))) :=
  (isAlmostEinsteinLike_iff S _ _ _).2 fun x u v ↦ by
    rw [ricciTensor_eq_of_verticalPotential hs hn hk hvert hsol x u v]; ring

/-- When `n ≥ 1` and `β ≠ -1 / (2n)`, `τ = -2n (λ + k - 1) / (1 + 2n β)` and
`τ̃ = -2n (λ̃ - k - 1) / (1 + 2n β)`. -/
theorem scalarCurvature_eq_of_verticalPotential (hs : S.IsSasakiLike) (hn : 1 ≤ S.halfDim)
    {β : ℝ} (hβ : β ≠ -(1 / (2 * (S.halfDim : ℝ))))
    {ϑ : Π x : M, TangentSpace I x} {lm tlm k : M → ℝ}
    (hk : ∀ x : M, MDiffAt k x) (hvert : IsVerticalField S ϑ k)
    (hsol : IsRBLikeAlmostSoliton S β ϑ lm tlm) (x : M) :
    S.scalarCurvature x = -(2 * (S.halfDim : ℝ) / (1 + 2 * (S.halfDim : ℝ) * β)) *
        (lm x + k x - 1) ∧
      S.associatedScalarCurvature x =
        -(2 * (S.halfDim : ℝ) / (1 + 2 * (S.halfDim : ℝ) * β)) * (tlm x - k x - 1) := by
  have hn0 : (S.halfDim : ℝ) ≠ 0 := by positivity
  have hdenom : 1 + 2 * (S.halfDim : ℝ) * β ≠ 0 := by
    intro h0; apply hβ
    field_simp [hn0]; linarith
  obtain ⟨h1, h2⟩ := vertical_scalar_linear_relations hs hk hvert hsol x
  refine ⟨?_, ?_⟩ <;> field_simp [hdenom] <;> linarith

/-- When `n ≥ 1` and `β ≠ -1 / (2n)`, `dk(ξ) = -(λ + λ̃ - 2) / (2 (1 + 2n β)) - n - 1`. -/
theorem deriv_potential_xi_eq_of_verticalPotential (hs : S.IsSasakiLike) (hn : 1 ≤ S.halfDim)
    {β : ℝ} (hβ : β ≠ -(1 / (2 * (S.halfDim : ℝ))))
    {ϑ : Π x : M, TangentSpace I x} {lm tlm k : M → ℝ}
    (hk : ∀ x : M, MDiffAt k x) (hvert : IsVerticalField S ϑ k)
    (hsol : IsRBLikeAlmostSoliton S β ϑ lm tlm) (x : M) :
    mvfderiv I k x (S.ξ x) =
      -((lm x + tlm x - 2) / (2 * (1 + 2 * (S.halfDim : ℝ) * β))) - (S.halfDim : ℝ) - 1 := by
  have hn0 : (S.halfDim : ℝ) ≠ 0 := by positivity
  have hdenom : 1 + 2 * (S.halfDim : ℝ) * β ≠ 0 := by
    intro h0; apply hβ; field_simp [hn0]; linarith
  obtain ⟨hτ, hτtilde⟩ := scalarCurvature_eq_of_verticalPotential hs hn hβ hk hvert hsol x
  have hsum : S.scalarCurvature x + S.associatedScalarCurvature x =
      -(2 * (S.halfDim : ℝ) * (lm x + tlm x - 2) / (1 + 2 * (S.halfDim : ℝ) * β)) := by
    rw [hτ, hτtilde]; ring
  apply mul_right_cancel₀ (mul_ne_zero (two_ne_zero (α := ℝ)) hdenom)
  calc mvfderiv I k x (S.ξ x) * (2 * (1 + 2 * (S.halfDim : ℝ) * β))
      = (-(1 / 2 : ℝ) * (lm x + tlm x + β *
          (-(2 * (S.halfDim : ℝ) * (lm x + tlm x - 2) / (1 + 2 * (S.halfDim : ℝ) * β))) +
          2 * (S.halfDim : ℝ))) * (2 * (1 + 2 * (S.halfDim : ℝ) * β)) := by
        rw [deriv_potential_xi_raw hs hk hvert hsol x, hsum]
    _ = -((lm x + tlm x - 2) + 2 * (S.halfDim : ℝ) * (1 + 2 * (S.halfDim : ℝ) * β) +
          2 * (1 + 2 * (S.halfDim : ℝ) * β)) := by
        have hcancel : (2 * (S.halfDim : ℝ) * (lm x + tlm x - 2) /
            (1 + 2 * (S.halfDim : ℝ) * β)) * (1 + 2 * (S.halfDim : ℝ) * β) =
            2 * (S.halfDim : ℝ) * (lm x + tlm x - 2) := div_mul_cancel₀ _ hdenom
        linear_combination (1 / 2 : ℝ) * β * 2 * hcancel
    _ = (-((lm x + tlm x - 2) / (2 * (1 + 2 * (S.halfDim : ℝ) * β))) -
          (S.halfDim : ℝ) - 1) * (2 * (1 + 2 * (S.halfDim : ℝ) * β)) := by
        have hcancel2 : ((lm x + tlm x - 2) / (2 * (1 + 2 * (S.halfDim : ℝ) * β))) *
            (2 * (1 + 2 * (S.halfDim : ℝ) * β)) = lm x + tlm x - 2 :=
          div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hdenom)
        linear_combination hcancel2

/-- In the critical case `β = -1 / (2n)` (`n ≥ 1`), `τ + τ̃ = 4 n {dk(ξ) + n + 1}`,
`λ = 1 - k`, and `λ̃ = 1 + k`. -/
theorem critical_relations_of_verticalPotential (hs : S.IsSasakiLike) (hn : 1 ≤ S.halfDim)
    {β : ℝ} (hβ : β = -(1 / (2 * (S.halfDim : ℝ))))
    {ϑ : Π x : M, TangentSpace I x} {lm tlm k : M → ℝ}
    (hk : ∀ x : M, MDiffAt k x) (hvert : IsVerticalField S ϑ k)
    (hsol : IsRBLikeAlmostSoliton S β ϑ lm tlm) (x : M) :
    S.scalarCurvature x + S.associatedScalarCurvature x =
        4 * (S.halfDim : ℝ) * (mvfderiv I k x (S.ξ x) + (S.halfDim : ℝ) + 1) ∧
      lm x = 1 - k x ∧ tlm x = 1 + k x := by
  have hn1 : (1 : ℝ) ≤ S.halfDim := Nat.one_le_cast.mpr hn
  have h2n : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
  have hdenom : 1 + 2 * (S.halfDim : ℝ) * β = 0 := by rw [hβ]; field_simp [h2n]; ring
  obtain ⟨h1, h2⟩ := vertical_scalar_linear_relations hs hk hvert hsol x
  rw [hdenom, zero_mul] at h1 h2
  have hlm : lm x = 1 - k x := by
    have hz : lm x + k x - 1 = 0 := by
      rcases mul_eq_zero.mp h1.symm with hneg | hz
      · exfalso; linarith
      · exact hz
    linarith
  have htlm : tlm x = 1 + k x := by
    have hz : tlm x - k x - 1 = 0 := by
      rcases mul_eq_zero.mp h2.symm with hneg | hz
      · exfalso; linarith
      · exact hz
    linarith
  have hdk := deriv_potential_xi_raw hs hk hvert hsol x
  rw [hlm, htlm, hβ] at hdk
  refine ⟨?_, hlm, htlm⟩
  field_simp [h2n] at hdk ⊢
  linarith

/-- On a nonempty manifold (`n ≥ 1`) satisfying the vertical-potential `β`-RB-like almost soliton
hypotheses, the manifold is Einstein-like (with constant coefficients) if and only if `τ` and `τ̃`
are constant. -/
theorem isEinsteinLike_iff_const_scalarCurvatures_of_verticalPotential [Nonempty M]
    (hs : S.IsSasakiLike) (hn : 1 ≤ S.halfDim)
    {β : ℝ} {ϑ : Π x : M, TangentSpace I x} {lm tlm k : M → ℝ}
    (hk : ∀ x : M, MDiffAt k x) (hvert : IsVerticalField S ϑ k)
    (hsol : IsRBLikeAlmostSoliton S β ϑ lm tlm) :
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
      S.associatedScalarCurvature x₀ / (2 * (S.halfDim : ℝ)) - 1,
      -((S.scalarCurvature x₀ + S.associatedScalarCurvature x₀) / (2 * (S.halfDim : ℝ)) -
        2 * ((S.halfDim : ℝ) + 1)),
      (S.isEinsteinLike_iff _ _ _).2 fun x u v ↦ ?_⟩
    rw [ricciTensor_eq_of_verticalPotential hs hn hk hvert hsol x u v, hτ x x₀, hτtilde x x₀]
    ring

end Theorem33
end Papers.arxiv_2405_14364
end
