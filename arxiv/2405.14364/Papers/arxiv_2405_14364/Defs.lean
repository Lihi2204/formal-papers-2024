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

public import PaperLib.Geometry.Contact.SasakiLikeAssociated

/-!
# Definitions and Trace Identities for $\beta$-Ricci–Bourguignon-Like Almost Solitons

Core definitions and trace identities from Sections 1, 2, and 3 of Mancho Manev,
*"Ricci--Bourguignon Almost Solitons with Special Potential on Sasaki-like Almost Contact Complex
Riemannian Manifolds"* (`arXiv:2405.14364v1`).

## Main declarations

- **Ricci–Bourguignon (almost) solitons (Section 1)**:
  `IsRBAlmostSoliton`, `IsRBSoliton`, `IsExpandingRBSoliton`, `IsSteadyRBSoliton`,
  `IsShrinkingRBSoliton`, `IsTrivialRBAlmostSoliton`, and specializations to Ricci, Einstein,
  traceless Ricci, and Schouten almost solitons.
- **Almost Einstein-like accR manifolds (Section 2.2)**:
  `IsAlmostEinsteinLike`, `IsAlmostEtaEinstein`, `IsAlmostEinstein`,
  `IsAlmostEinsteinLike.scalarCurvature_eq`, `IsAlmostEinsteinLike.starScalarCurvature_eq`,
  `IsAlmostEinsteinLike.ricciOp_ξ`.
- **$\beta$-Ricci–Bourguignon-like (almost) solitons & special potentials (Section 3)**:
  `IsEtaRBAlmostSoliton`, `IsEtaRBSoliton`, `IsRBLikeAlmostSoliton`, `IsRBLikeSoliton`,
  `IsConformalField`, `IsVerticalField`, `metricTrace_lieDerivMetric_associated_eq`,
  `IsRBLikeAlmostSoliton.trace_eq`, and `IsRBLikeAlmostSoliton.trace_eq_associatedCov`.

## Source correspondence

- `main.tex`:
  Eq. (1) (`main.tex:169`, `IsRBAlmostSoliton`, `IsRBSoliton`),
  Eq. (11) (`main.tex:298`, `IsAlmostEinsteinLike`, `IsAlmostEtaEinstein`, `IsAlmostEinstein`),
  Eq. (12) (`main.tex:329`, `IsEtaRBAlmostSoliton`),
  Definition 3.1 / Eq. (13) (`main.tex:339-347`, `IsRBLikeAlmostSoliton`, `IsRBLikeSoliton`,
  `IsRBLikeAlmostSoliton.trace_eq`, `IsRBLikeAlmostSoliton.trace_eq_associatedCov`),
  and Sections 3.1–3.2 (`main.tex:364-565`, `IsConformalField`, `IsVerticalField`).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open TauCeti.Manifold TauCeti.Manifold.AlmostContactBMetricStructure
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2405_14364

section Section1
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local instance instContMDiffCovariantDerivative_leviCivita
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
  g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl

/-- An **expanding** Ricci–Bourguignon soliton (`λ > 0`). -/
def IsExpandingRBSoliton (lm : ℝ) : Prop := 0 < lm

/-- A **steady** Ricci–Bourguignon soliton (`λ = 0`). -/
def IsSteadyRBSoliton (lm : ℝ) : Prop := lm = 0

/-- A **shrinking** Ricci–Bourguignon soliton (`λ < 0`). -/
def IsShrinkingRBSoliton (lm : ℝ) : Prop := lm < 0

/-- A **trivial** Ricci–Bourguignon almost soliton (`𝓛_ϑ g = 0`, i.e., `ϑ` is a Killing field). -/
def IsTrivialRBAlmostSoliton (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ϑ : Π x : M, TangentSpace I x) : Prop :=
  g.IsKillingField g.leviCivitaConnection ϑ

theorem isExpandingRBSoliton_def (lm : ℝ) : IsExpandingRBSoliton lm ↔ 0 < lm := Iff.rfl
@[simp, grind =] theorem isExpandingRBSoliton_iff (lm : ℝ) :
    IsExpandingRBSoliton lm ↔ 0 < lm := Iff.rfl

theorem isSteadyRBSoliton_def (lm : ℝ) : IsSteadyRBSoliton lm ↔ lm = 0 := Iff.rfl
@[simp, grind =] theorem isSteadyRBSoliton_iff (lm : ℝ) :
    IsSteadyRBSoliton lm ↔ lm = 0 := Iff.rfl

theorem isShrinkingRBSoliton_def (lm : ℝ) : IsShrinkingRBSoliton lm ↔ lm < 0 := Iff.rfl
@[simp, grind =] theorem isShrinkingRBSoliton_iff (lm : ℝ) :
    IsShrinkingRBSoliton lm ↔ lm < 0 := Iff.rfl

theorem isTrivialRBAlmostSoliton_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ϑ : Π x : M, TangentSpace I x) :
    IsTrivialRBAlmostSoliton g ϑ ↔ g.IsKillingField g.leviCivitaConnection ϑ :=
  Iff.rfl

@[simp, grind =] theorem isTrivialRBAlmostSoliton_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ϑ : Π x : M, TangentSpace I x) :
    IsTrivialRBAlmostSoliton g ϑ ↔ g.IsKillingField g.leviCivitaConnection ϑ :=
  Iff.rfl

section CurvatureSolitons
variable [T2Space M]

/-- A pseudo-Riemannian metric `g` admits a **$\beta$-Ricci–Bourguignon almost soliton** with
differentiable potential vector field `ϑ` and soliton function `λ` if
`ρ + (1 / 2) 𝓛_ϑ g + (λ + β τ) g = 0`. -/
def IsRBAlmostSoliton (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (β : ℝ)
    (ϑ : Π x : M, TangentSpace I x) (lm : M → ℝ) : Prop :=
  (∀ x : M, MDiffAt (T% ϑ) x) ∧
    ∀ (x : M) (u v : TangentSpace I x),
      g.leviCivitaConnection.ricciTensor x u v +
        (1 / 2 : ℝ) * g.lieDerivMetric g.leviCivitaConnection ϑ x u v +
        (lm x + β * g.scalarCurvature g.leviCivitaConnection x) * g x u v = 0

/-- A **$\beta$-Ricci–Bourguignon soliton** (`λ` constant). -/
def IsRBSoliton (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (β : ℝ)
    (ϑ : Π x : M, TangentSpace I x) (lm : ℝ) : Prop :=
  IsRBAlmostSoliton g β ϑ (fun _ ↦ lm)

theorem isRBAlmostSoliton_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (β : ℝ)
    (ϑ : Π x : M, TangentSpace I x) (lm : M → ℝ) :
    IsRBAlmostSoliton g β ϑ lm ↔
      (∀ x : M, MDiffAt (T% ϑ) x) ∧
        ∀ (x : M) (u v : TangentSpace I x),
          g.leviCivitaConnection.ricciTensor x u v +
            (1 / 2 : ℝ) * g.lieDerivMetric g.leviCivitaConnection ϑ x u v +
            (lm x + β * g.scalarCurvature g.leviCivitaConnection x) * g x u v = 0 :=
  Iff.rfl

@[grind =] theorem isRBAlmostSoliton_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (β : ℝ)
    (ϑ : Π x : M, TangentSpace I x) (lm : M → ℝ) :
    IsRBAlmostSoliton g β ϑ lm ↔
      (∀ x : M, MDiffAt (T% ϑ) x) ∧
        ∀ (x : M) (u v : TangentSpace I x),
          g.leviCivitaConnection.ricciTensor x u v +
            (1 / 2 : ℝ) * g.lieDerivMetric g.leviCivitaConnection ϑ x u v +
            (lm x + β * g.scalarCurvature g.leviCivitaConnection x) * g x u v = 0 :=
  Iff.rfl

theorem isRBSoliton_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (β : ℝ)
    (ϑ : Π x : M, TangentSpace I x) (lm : ℝ) :
    IsRBSoliton g β ϑ lm ↔ IsRBAlmostSoliton g β ϑ (fun _ ↦ lm) :=
  Iff.rfl

@[simp, grind =] theorem isRBSoliton_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (β : ℝ)
    (ϑ : Π x : M, TangentSpace I x) (lm : ℝ) :
    IsRBSoliton g β ϑ lm ↔ IsRBAlmostSoliton g β ϑ (fun _ ↦ lm) :=
  Iff.rfl

/-- For `β = 0`, a `β`-RB almost soliton is a **Ricci almost soliton**. -/
theorem isRBAlmostSoliton_zero_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ϑ : Π x : M, TangentSpace I x) (lm : M → ℝ) :
    IsRBAlmostSoliton g 0 ϑ lm ↔
      (∀ x : M, MDiffAt (T% ϑ) x) ∧
        ∀ (x : M) (u v : TangentSpace I x),
          g.leviCivitaConnection.ricciTensor x u v +
            (1 / 2 : ℝ) * g.lieDerivMetric g.leviCivitaConnection ϑ x u v +
            lm x * g x u v = 0 := by
  simp [isRBAlmostSoliton_iff]

/-- For `β = 1 / 2`, a `β`-RB almost soliton is an **Einstein almost soliton**. -/
theorem isRBAlmostSoliton_half_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ϑ : Π x : M, TangentSpace I x) (lm : M → ℝ) :
    IsRBAlmostSoliton g (1 / 2 : ℝ) ϑ lm ↔
      (∀ x : M, MDiffAt (T% ϑ) x) ∧
        ∀ (x : M) (u v : TangentSpace I x),
          g.leviCivitaConnection.ricciTensor x u v +
            (1 / 2 : ℝ) * g.lieDerivMetric g.leviCivitaConnection ϑ x u v +
            (lm x + (1 / 2 : ℝ) * g.scalarCurvature g.leviCivitaConnection x) * g x u v = 0 :=
  Iff.rfl

/-- For `β = 1 / m` (`m = Module.finrank ℝ E ≥ 1`), a `β`-RB almost soliton is a **traceless
Ricci almost soliton**. -/
theorem isRBAlmostSoliton_traceless_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (_hm : 1 ≤ Module.finrank ℝ E)
    (ϑ : Π x : M, TangentSpace I x) (lm : M → ℝ) :
    IsRBAlmostSoliton g (1 / (Module.finrank ℝ E : ℝ)) ϑ lm ↔
      (∀ x : M, MDiffAt (T% ϑ) x) ∧
        ∀ (x : M) (u v : TangentSpace I x),
          g.leviCivitaConnection.ricciTensor x u v +
            (1 / 2 : ℝ) * g.lieDerivMetric g.leviCivitaConnection ϑ x u v +
            (lm x + (1 / (Module.finrank ℝ E : ℝ)) *
              g.scalarCurvature g.leviCivitaConnection x) * g x u v = 0 :=
  Iff.rfl

/-- For `β = 1 / (2 (m - 1))` (`m = Module.finrank ℝ E ≥ 2`), a `β`-RB almost soliton is a
**Schouten almost soliton**. -/
theorem isRBAlmostSoliton_schouten_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (_hm : 2 ≤ Module.finrank ℝ E)
    (ϑ : Π x : M, TangentSpace I x) (lm : M → ℝ) :
    IsRBAlmostSoliton g (1 / (2 * ((Module.finrank ℝ E : ℝ) - 1))) ϑ lm ↔
      (∀ x : M, MDiffAt (T% ϑ) x) ∧
        ∀ (x : M) (u v : TangentSpace I x),
          g.leviCivitaConnection.ricciTensor x u v +
            (1 / 2 : ℝ) * g.lieDerivMetric g.leviCivitaConnection ϑ x u v +
            (lm x + (1 / (2 * ((Module.finrank ℝ E : ℝ) - 1))) *
              g.scalarCurvature g.leviCivitaConnection x) * g x u v = 0 :=
  Iff.rfl

end CurvatureSolitons
end Section1

section SpecialFields
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A differentiable vector field `ϑ` is **conformal** with respect to `g` with potential function
`ψ` if `𝓛_ϑ g = 2 ψ g`. -/
def IsConformalField (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ϑ : Π x : M, TangentSpace I x) (ψ : M → ℝ) : Prop :=
  (∀ x : M, MDiffAt (T% ϑ) x) ∧
    ∀ (x : M) (u v : TangentSpace I x),
      g.lieDerivMetric g.leviCivitaConnection ϑ x u v = 2 * ψ x * g x u v

theorem isConformalField_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ϑ : Π x : M, TangentSpace I x) (ψ : M → ℝ) :
    IsConformalField g ϑ ψ ↔
      (∀ x : M, MDiffAt (T% ϑ) x) ∧
        ∀ (x : M) (u v : TangentSpace I x),
          g.lieDerivMetric g.leviCivitaConnection ϑ x u v = 2 * ψ x * g x u v :=
  Iff.rfl

@[grind =] theorem isConformalField_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ϑ : Π x : M, TangentSpace I x) (ψ : M → ℝ) :
    IsConformalField g ϑ ψ ↔
      (∀ x : M, MDiffAt (T% ϑ) x) ∧
        ∀ (x : M) (u v : TangentSpace I x),
          g.lieDerivMetric g.leviCivitaConnection ϑ x u v = 2 * ψ x * g x u v :=
  Iff.rfl

/-- A vector field `ϑ` is **vertical** with potential function `k` if `ϑ = k ξ` everywhere. -/
def IsVerticalField (S : AlmostContactBMetricStructure I M)
    (ϑ : Π x : M, TangentSpace I x) (k : M → ℝ) : Prop :=
  ∀ x : M, ϑ x = k x • S.ξ x

theorem isVerticalField_def (S : AlmostContactBMetricStructure I M)
    (ϑ : Π x : M, TangentSpace I x) (k : M → ℝ) :
    IsVerticalField S ϑ k ↔ ∀ x : M, ϑ x = k x • S.ξ x := Iff.rfl

@[grind =] theorem isVerticalField_iff (S : AlmostContactBMetricStructure I M)
    (ϑ : Π x : M, TangentSpace I x) (k : M → ℝ) :
    IsVerticalField S ϑ k ↔ ∀ x : M, ϑ x = k x • S.ξ x := Iff.rfl

/-- Trace reduction `(1 / 2) tr_g(𝓛_ϑ g̃) = g^{ij} g̃(∇̃_{e_i} ϑ, e_j)`. -/
theorem metricTrace_lieDerivMetric_associated_eq {S : AlmostContactBMetricStructure I M}
    (ϑ : Π x : M, TangentSpace I x) (x : M) :
    (1 / 2 : ℝ) * (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
        (S.associatedMetric.lieDerivMetric S.associatedCov ϑ x) =
      (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
        ((S.associatedMetric x).toBilinForm.compLeft (S.associatedCov ϑ x).toLinearMap) := by
  have hflip : ((S.associatedMetric x).toBilinForm.compRight
      (S.associatedCov ϑ x).toLinearMap) =
      ((S.associatedMetric x).toBilinForm.compLeft
        (S.associatedCov ϑ x).toLinearMap).flip := by
    ext u v
    simp only [LinearMap.BilinForm.compRight_apply, LinearMap.BilinForm.flip_apply,
      LinearMap.BilinForm.compLeft_apply, ContinuousLinearMap.toBilinForm_apply]
    exact S.associatedMetric.apply_comm x u (S.associatedCov ϑ x v)
  rw [ContMDiffNondegenerateMetric.lieDerivMetric_def, LinearMap.BilinForm.metricTrace_add,
    hflip, LinearMap.BilinForm.metricTrace_flip (S.metric.symm x) (S.metric.nondegenerate x)]
  ring

end SpecialFields

section Section2And3
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (S : AlmostContactBMetricStructure I M)

/-- An almost contact B-metric manifold is **almost Einstein-like** with functions `(a, b, c)` if
`ρ = a g + b g̃ + c η ⊗ η` everywhere. -/
def IsAlmostEinsteinLike (a b c : M → ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x),
    S.cov.ricciTensor x u v =
      a x * S.metric x u v + b x * S.associatedMetric x u v + c x * (S.η x u * S.η x v)

/-- An almost contact B-metric manifold is **almost `η`-Einstein** (`b = 0`). -/
def IsAlmostEtaEinstein (a c : M → ℝ) : Prop := IsAlmostEinsteinLike S a 0 c

/-- An almost contact B-metric manifold is **almost Einstein** (`b = c = 0`). -/
def IsAlmostEinstein (a : M → ℝ) : Prop := IsAlmostEinsteinLike S a 0 0

theorem isAlmostEinsteinLike_def (a b c : M → ℝ) :
    IsAlmostEinsteinLike S a b c ↔
      ∀ (x : M) (u v : TangentSpace I x),
        S.cov.ricciTensor x u v =
          a x * S.metric x u v + b x * S.associatedMetric x u v + c x * (S.η x u * S.η x v) :=
  Iff.rfl

@[grind =] theorem isAlmostEinsteinLike_iff (a b c : M → ℝ) :
    IsAlmostEinsteinLike S a b c ↔
      ∀ (x : M) (u v : TangentSpace I x),
        S.cov.ricciTensor x u v =
          a x * S.metric x u v + b x * S.associatedMetric x u v + c x * (S.η x u * S.η x v) :=
  Iff.rfl

theorem isAlmostEtaEinstein_def (a c : M → ℝ) :
    IsAlmostEtaEinstein S a c ↔ IsAlmostEinsteinLike S a 0 c :=
  Iff.rfl

@[simp, grind =] theorem isAlmostEtaEinstein_iff (a c : M → ℝ) :
    IsAlmostEtaEinstein S a c ↔ IsAlmostEinsteinLike S a 0 c :=
  Iff.rfl

theorem isAlmostEinstein_def (a : M → ℝ) :
    IsAlmostEinstein S a ↔ IsAlmostEinsteinLike S a 0 0 :=
  Iff.rfl

@[simp, grind =] theorem isAlmostEinstein_iff (a : M → ℝ) :
    IsAlmostEinstein S a ↔ IsAlmostEinsteinLike S a 0 0 :=
  Iff.rfl

theorem isAlmostEinsteinLike_const_iff (a b c : ℝ) :
    IsAlmostEinsteinLike S (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) ↔ S.IsEinsteinLike a b c := by
  rw [isAlmostEinsteinLike_iff, S.isEinsteinLike_iff]

variable {S}

/-- Every Einstein-like manifold (with constant `(a, b, c)`) is almost Einstein-like. -/
theorem IsEinsteinLike.toIsAlmostEinsteinLike {a b c : ℝ} (h : S.IsEinsteinLike a b c) :
    IsAlmostEinsteinLike S (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) :=
  (isAlmostEinsteinLike_const_iff S a b c).2 h

/-- Pointwise scalar curvature of an almost Einstein-like manifold:
`τ(x) = (2n + 1) a(x) + b(x) + c(x)`. -/
theorem IsAlmostEinsteinLike.scalarCurvature_eq {a b c : M → ℝ}
    (h : IsAlmostEinsteinLike S a b c) (x : M) :
    S.scalarCurvature x = (2 * (S.halfDim : ℝ) + 1) * a x + b x + c x := by
  have : Nonempty M := ⟨x⟩
  have hfin : Module.finrank ℝ (TangentSpace I x) = 2 * S.halfDim + 1 :=
    S.finrank_eq_two_mul_halfDim_add_one
  have hric : S.cov.ricciTensor x =
      a x • (S.metric x).toBilinForm + b x • (S.associatedMetric x).toBilinForm +
        c x • (S.η x).smulRight (S.η x) := by
    ext u v
    simpa [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, smul_eq_mul] using
      h x u v
  rw [S.scalarCurvature_def, S.metric.scalarCurvature_def, hric,
    LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_self,
    S.associatedMetric_toBilinForm, (S.isBMetric x).metricTrace_associatedBMetric_self, S.η_def,
    (S.isBMetric x).metricTrace_etaMulEta, hfin]
  push_cast; ring

/-- Pointwise `*`-scalar curvature of an almost Einstein-like manifold:
`τ^*(x) = -2n b(x)`. -/
theorem IsAlmostEinsteinLike.starScalarCurvature_eq {a b c : M → ℝ}
    (h : IsAlmostEinsteinLike S a b c) (x : M) :
    S.starScalarCurvature x = -2 * (S.halfDim : ℝ) * b x := by
  have : Nonempty M := ⟨x⟩
  have hfin : Module.finrank ℝ (TangentSpace I x) = 2 * S.halfDim + 1 :=
    S.finrank_eq_two_mul_halfDim_add_one
  have hcomp : LinearMap.BilinForm.compRight (S.cov.ricciTensor x) (S.φ x) =
      a x • LinearMap.BilinForm.compRight (S.metric x).toBilinForm (S.φ x) +
        b x • (-(S.metric x).toBilinForm + (S.η x).smulRight (S.η x)) := by
    ext u v
    simp only [LinearMap.BilinForm.compRight_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.neg_apply, ContinuousLinearMap.toBilinForm_apply, LinearMap.smulRight_apply,
      smul_eq_mul, h x u (S.φ x v), S.associatedMetric_apply, S.φ_apply_φ, S.η_φ,
      mul_zero, add_zero, map_add, map_neg, map_smul, S.metric_apply_ξ]
    ring
  rw [S.starScalarCurvature_def, hcomp, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_compRight (S.metric.symm x), S.φ_def,
    (S.toAlmostContact x).trace_φ_eq_zero, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_neg, LinearMap.BilinForm.metricTrace_self, S.η_def,
    (S.isBMetric x).metricTrace_etaMulEta, hfin]
  push_cast; ring

/-- On an almost Einstein-like manifold, `ξ` is a pointwise eigenvector of the Ricci operator
with eigenvalue `a(x) + b(x) + c(x)`. -/
theorem IsAlmostEinsteinLike.ricciOp_ξ {a b c : M → ℝ}
    (h : IsAlmostEinsteinLike S a b c) (x : M) :
    S.ricciOp x (S.ξ x) = (a x + b x + c x) • S.ξ x := by
  rw [S.ricciOp_def]
  refine sub_eq_zero.mp ((S.metric.nondegenerate x).1 _ fun v ↦ ?_)
  change S.metric x (S.metric.ricciOp S.cov x (S.ξ x) - (a x + b x + c x) • S.ξ x) v = 0
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
    ContMDiffNondegenerateMetric.apply_ricciOp_apply, h x (S.ξ x) v,
    S.associatedMetric_apply, S.metric_ξ_apply, S.η_φ, S.η_ξ]
  ring

variable (S)

/-- An **almost `η`-Ricci–Bourguignon soliton** with differentiable potential vector field `ϑ`. -/
def IsEtaRBAlmostSoliton (β : ℝ) (ϑ : Π x : M, TangentSpace I x) (lm μ : M → ℝ) : Prop :=
  (∀ x : M, MDiffAt (T% ϑ) x) ∧
    ∀ (x : M) (u v : TangentSpace I x),
      S.cov.ricciTensor x u v + (1 / 2 : ℝ) * S.metric.lieDerivMetric S.cov ϑ x u v +
        (lm x + β * S.scalarCurvature x) * S.metric x u v + μ x * (S.η x u * S.η x v) = 0

/-- An **`η`-Ricci–Bourguignon soliton** (`λ, μ` constants). -/
def IsEtaRBSoliton (β : ℝ) (ϑ : Π x : M, TangentSpace I x) (lm μ : ℝ) : Prop :=
  IsEtaRBAlmostSoliton S β ϑ (fun _ ↦ lm) (fun _ ↦ μ)

theorem isEtaRBAlmostSoliton_def (β : ℝ) (ϑ : Π x : M, TangentSpace I x) (lm μ : M → ℝ) :
    IsEtaRBAlmostSoliton S β ϑ lm μ ↔
      (∀ x : M, MDiffAt (T% ϑ) x) ∧
        ∀ (x : M) (u v : TangentSpace I x),
          S.cov.ricciTensor x u v + (1 / 2 : ℝ) * S.metric.lieDerivMetric S.cov ϑ x u v +
            (lm x + β * S.scalarCurvature x) * S.metric x u v + μ x * (S.η x u * S.η x v) = 0 :=
  Iff.rfl

@[grind =] theorem isEtaRBAlmostSoliton_iff (β : ℝ)
    (ϑ : Π x : M, TangentSpace I x) (lm μ : M → ℝ) :
    IsEtaRBAlmostSoliton S β ϑ lm μ ↔
      (∀ x : M, MDiffAt (T% ϑ) x) ∧
        ∀ (x : M) (u v : TangentSpace I x),
          S.cov.ricciTensor x u v + (1 / 2 : ℝ) * S.metric.lieDerivMetric S.cov ϑ x u v +
            (lm x + β * S.scalarCurvature x) * S.metric x u v + μ x * (S.η x u * S.η x v) = 0 :=
  Iff.rfl

theorem isEtaRBSoliton_def (β : ℝ) (ϑ : Π x : M, TangentSpace I x) (lm μ : ℝ) :
    IsEtaRBSoliton S β ϑ lm μ ↔ IsEtaRBAlmostSoliton S β ϑ (fun _ ↦ lm) (fun _ ↦ μ) :=
  Iff.rfl

@[simp, grind =] theorem isEtaRBSoliton_iff (β : ℝ)
    (ϑ : Π x : M, TangentSpace I x) (lm μ : ℝ) :
    IsEtaRBSoliton S β ϑ lm μ ↔ IsEtaRBAlmostSoliton S β ϑ (fun _ ↦ lm) (fun _ ↦ μ) :=
  Iff.rfl

/-- An almost contact B-metric manifold admits a **$\beta$-Ricci–Bourguignon-like almost soliton**
with differentiable potential vector field `ϑ` and soliton functions `(λ, λ̃)` if
`ρ + (1 / 2) 𝓛_ϑ g + (1 / 2) 𝓛_ϑ g̃ + (λ + β τ) g + (λ̃ + β τ̃) g̃ = 0`. -/
def IsRBLikeAlmostSoliton (β : ℝ) (ϑ : Π x : M, TangentSpace I x) (lm tlm : M → ℝ) : Prop :=
  (∀ x : M, MDiffAt (T% ϑ) x) ∧
    ∀ (x : M) (u v : TangentSpace I x),
      S.cov.ricciTensor x u v +
        (1 / 2 : ℝ) * S.metric.lieDerivMetric S.cov ϑ x u v +
        (1 / 2 : ℝ) * S.associatedMetric.lieDerivMetric S.associatedCov ϑ x u v +
        (lm x + β * S.scalarCurvature x) * S.metric x u v +
        (tlm x + β * S.associatedScalarCurvature x) * S.associatedMetric x u v = 0

/-- A **$\beta$-Ricci–Bourguignon-like soliton** (`λ, λ̃` constants). -/
def IsRBLikeSoliton (β : ℝ) (ϑ : Π x : M, TangentSpace I x) (lm tlm : ℝ) : Prop :=
  IsRBLikeAlmostSoliton S β ϑ (fun _ ↦ lm) (fun _ ↦ tlm)

theorem isRBLikeAlmostSoliton_def (β : ℝ) (ϑ : Π x : M, TangentSpace I x) (lm tlm : M → ℝ) :
    IsRBLikeAlmostSoliton S β ϑ lm tlm ↔
      (∀ x : M, MDiffAt (T% ϑ) x) ∧
        ∀ (x : M) (u v : TangentSpace I x),
          S.cov.ricciTensor x u v +
            (1 / 2 : ℝ) * S.metric.lieDerivMetric S.cov ϑ x u v +
            (1 / 2 : ℝ) * S.associatedMetric.lieDerivMetric S.associatedCov ϑ x u v +
            (lm x + β * S.scalarCurvature x) * S.metric x u v +
            (tlm x + β * S.associatedScalarCurvature x) * S.associatedMetric x u v = 0 :=
  Iff.rfl

@[grind =] theorem isRBLikeAlmostSoliton_iff (β : ℝ)
    (ϑ : Π x : M, TangentSpace I x) (lm tlm : M → ℝ) :
    IsRBLikeAlmostSoliton S β ϑ lm tlm ↔
      (∀ x : M, MDiffAt (T% ϑ) x) ∧
        ∀ (x : M) (u v : TangentSpace I x),
          S.cov.ricciTensor x u v +
            (1 / 2 : ℝ) * S.metric.lieDerivMetric S.cov ϑ x u v +
            (1 / 2 : ℝ) * S.associatedMetric.lieDerivMetric S.associatedCov ϑ x u v +
            (lm x + β * S.scalarCurvature x) * S.metric x u v +
            (tlm x + β * S.associatedScalarCurvature x) * S.associatedMetric x u v = 0 :=
  Iff.rfl

theorem isRBLikeSoliton_def (β : ℝ) (ϑ : Π x : M, TangentSpace I x) (lm tlm : ℝ) :
    IsRBLikeSoliton S β ϑ lm tlm ↔ IsRBLikeAlmostSoliton S β ϑ (fun _ ↦ lm) (fun _ ↦ tlm) :=
  Iff.rfl

@[simp, grind =] theorem isRBLikeSoliton_iff (β : ℝ)
    (ϑ : Π x : M, TangentSpace I x) (lm tlm : ℝ) :
    IsRBLikeSoliton S β ϑ lm tlm ↔ IsRBLikeAlmostSoliton S β ϑ (fun _ ↦ lm) (fun _ ↦ tlm) :=
  Iff.rfl

variable {S}

/-- Trace of the `β`-RB-like almost soliton equation with respect to `g`:
`[1 + (2n + 1) β] τ + β τ̃ + div_g ϑ + (1 / 2) tr_g(𝓛_ϑ g̃) + (2n + 1) λ + λ̃ = 0`. -/
theorem IsRBLikeAlmostSoliton.trace_eq {β : ℝ} {ϑ : Π x : M, TangentSpace I x}
    {lm tlm : M → ℝ} (hsol : IsRBLikeAlmostSoliton S β ϑ lm tlm) (x : M) :
    (1 + (2 * (S.halfDim : ℝ) + 1) * β) * S.scalarCurvature x +
      β * S.associatedScalarCurvature x +
      divVec S.cov ϑ x +
      (1 / 2 : ℝ) * (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
        (S.associatedMetric.lieDerivMetric S.associatedCov ϑ x) +
      (2 * (S.halfDim : ℝ) + 1) * lm x + tlm x = 0 := by
  have : Nonempty M := ⟨x⟩
  have hfin : Module.finrank ℝ (TangentSpace I x) = 2 * S.halfDim + 1 :=
    S.finrank_eq_two_mul_halfDim_add_one
  have hsum : S.cov.ricciTensor x +
      (1 / 2 : ℝ) • S.metric.lieDerivMetric S.cov ϑ x +
      (1 / 2 : ℝ) • S.associatedMetric.lieDerivMetric S.associatedCov ϑ x +
      (lm x + β * S.scalarCurvature x) • (S.metric x).toBilinForm +
      (tlm x + β * S.associatedScalarCurvature x) • (S.associatedMetric x).toBilinForm = 0 := by
    ext u v
    simpa [LinearMap.add_apply, LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply,
      smul_eq_mul] using hsol.2 x u v
  have htr := congrArg ((S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)) hsum
  simp only [LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_zero, S.metric.metricTrace_lieDerivMetric,
    LinearMap.BilinForm.metricTrace_self, S.associatedMetric_toBilinForm,
    (S.isBMetric x).metricTrace_associatedBMetric_self, hfin] at htr
  rw [← S.metric.scalarCurvature_def, ← S.scalarCurvature_def] at htr
  push_cast at htr
  linarith

/-- Associated-connection form of the trace equation:
`[1 + (2n + 1) β] τ + β τ̃ + div_g ϑ + tr_g(g̃(∇̃_· ϑ, ·)) + (2n + 1) λ + λ̃ = 0`. -/
theorem IsRBLikeAlmostSoliton.trace_eq_associatedCov {β : ℝ} {ϑ : Π x : M, TangentSpace I x}
    {lm tlm : M → ℝ} (hsol : IsRBLikeAlmostSoliton S β ϑ lm tlm) (x : M) :
    (1 + (2 * (S.halfDim : ℝ) + 1) * β) * S.scalarCurvature x +
      β * S.associatedScalarCurvature x +
      divVec S.cov ϑ x +
      (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
        ((S.associatedMetric x).toBilinForm.compLeft (S.associatedCov ϑ x).toLinearMap) +
      (2 * (S.halfDim : ℝ) + 1) * lm x + tlm x = 0 := by
  rw [← metricTrace_lieDerivMetric_associated_eq]
  exact hsol.trace_eq x

end Section2And3
end Papers.arxiv_2405_14364
end
