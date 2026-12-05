module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Konstantos, Pavlos Motakis,
   "Orthogonal factors of operators on the Rosenthal X, spaces and the
   Bourgain-Rosenthal-Schechtman Rωp space", arXiv:2401.09583, https://arxiv.org/abs/2401.09583,
   DOI: https://doi.org/10.1016/j.jfa.2024.110802. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachLocalTheory.StrategicReproducibility
public import PaperLib.MeasureTheory.Function.DistributionalIso.Basic
public import PaperLib.MeasureTheory.Function.DistributionalIso.OrthogonalFactor

/-!
# Section 2 Recalls: Factors of the Identity, Distributional Isomorphisms, and Orthogonal Factors

This module recalls all definitions, remarks, and propositions of Section 2 of `arXiv:2401.09583`
(`R_omega_p.tex:263-381`) inside `Papers.arxiv_2401_09583` from the underlying `PaperLib`
theories:

* **Definition 2.1**: `IsFactorOfId`, `IsKFactorOfId`
* **Definition 2.2**: `HasLargeDiagonal`, `HasFactorizationProperty`,
  `HasPrimaryFactorizationProperty`
* **Definition 2.3**: `DistributionalEmbedding`,
  `DistributionalIso`, `IsDistributionallyIsomorphic`
* **Remark 2.4**: `exists_distributional_extension_sigma`
* **Definition 2.5**: `IsOrthogProj`,
  `IsLpBoundedOrthogProj`, `IsOrthogComplemented`
* **Remark 2.7**: `orthogComplemented_of_distributionalIso`,
  `lpBoundedOrthogProj_holderConjugate`, `orthogComplemented_dualEquiv`
* **Definition 2.8**: `IsOrthogFactorWithError`,
  `IsOrthogFactor`
* **Remark 2.9**: `orthogFactorWithError_id_sub`
* **Proposition 2.11**: `orthogFactorWithError_trans`

## Source correspondence

Formalizes Section 2 (`R_omega_p.tex`, lines 263–381) of `arXiv:2401.09583`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2401_09583

/-! ### Definition 2.1: Factors and `K`-factors of the identity -/

/-- Definition 2.1(a): `T : X →L[𝕜] X` is a **factor of the identity** if there exist
continuous linear operators `A, B : X →L[𝕜] X` with `A ∘ T ∘ B = id`. -/
abbrev IsFactorOfId {𝕜 X : Type*} [Semiring 𝕜]
    [AddCommMonoid X] [TopologicalSpace X] [Module 𝕜 X] (T : X →L[𝕜] X) : Prop :=
  ContinuousLinearMap.IsFactorOfId T

/-- Definition 2.1(b): `T : X →L[𝕜] X` is a **`K`-factor of the identity** if there exist
`A, B : X →L[𝕜] X` with `‖A‖ * ‖B‖ ≤ K` and `A ∘ T ∘ B = id`. -/
abbrev IsKFactorOfId {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (K : ℝ) (T : X →L[𝕜] X) : Prop :=
  ContinuousLinearMap.IsKFactorOfId K T

/-! ### Definition 2.2: Large diagonal, factorization property, and primary factorization -/

/-- Definition 2.2(a): `T : X →L[𝕜] X` has **large diagonal** with respect to a generalized
Schauder basis `b` if there exists `δ > 0` such that `δ ≤ ‖b.coord i (T (b i))‖` for all `i`. -/
abbrev HasLargeDiagonal {β 𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {L : SummationFilter β}
    (b : GeneralSchauderBasis β 𝕜 X L) (T : X →L[𝕜] X) : Prop :=
  GeneralSchauderBasis.HasLargeDiagonal b T

/-- Definition 2.2(b): a generalized Schauder basis `b` has the **factorization property** if
every continuous linear operator `T : X →L[𝕜] X` with large diagonal is a factor of the
identity. -/
abbrev HasFactorizationProperty {β 𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {L : SummationFilter β}
    (b : GeneralSchauderBasis β 𝕜 X L) : Prop :=
  GeneralSchauderBasis.HasFactorizationProperty b

/-- A seminormed space `X` over `𝕜` has the **primary factorization property** if for every
continuous linear operator `T : X →L[𝕜] X`, either `T` or `id - T` is a factor of the
identity. -/
abbrev HasPrimaryFactorizationProperty (𝕜 X : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  NormedSpace.HasPrimaryFactorizationProperty 𝕜 X

/-! ### Definition 2.3 and Remark 2.4: Distributional embeddings, isomorphisms, and extensions -/

/-- Definition 2.3: a real-linear map `X →ₗ[ℝ] Y` between `Lᵖ`
subspaces preserving distributions. -/
abbrev DistributionalEmbedding {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : MeasureTheory.Measure Ω} {μ' : MeasureTheory.Measure Ω'} (p : ℝ≥0∞)
    (X : Submodule ℝ (MeasureTheory.Lp ℝ p μ)) (Y : Submodule ℝ (MeasureTheory.Lp ℝ p μ')) :=
  MeasureTheory.DistributionalEmbedding p X Y

/-- Definition 2.3: a real-linear equivalence `X ≃ₗ[ℝ] Y` between
`Lᵖ` subspaces preserving distributions. -/
abbrev DistributionalIso {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : MeasureTheory.Measure Ω} {μ' : MeasureTheory.Measure Ω'} (p : ℝ≥0∞)
    (X : Submodule ℝ (MeasureTheory.Lp ℝ p μ)) (Y : Submodule ℝ (MeasureTheory.Lp ℝ p μ')) :=
  MeasureTheory.DistributionalIso p X Y

/-- Definition 2.3: two subspaces `X ≤ Lp ℝ p μ` and
`Y ≤ Lp ℝ p μ'` are **distributionally isomorphic** if there exists a distributional isomorphism
between them. -/
abbrev IsDistributionallyIsomorphic {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : MeasureTheory.Measure Ω} {μ' : MeasureTheory.Measure Ω'} (p : ℝ≥0∞)
    (X : Submodule ℝ (MeasureTheory.Lp ℝ p μ))
    (Y : Submodule ℝ (MeasureTheory.Lp ℝ p μ')) : Prop :=
  MeasureTheory.IsDistributionallyIsomorphic p X Y

/-- Remark 2.4: any distributional isomorphism
`e : DistributionalIso p X Y` (`1 ≤ p < ∞`) between subspaces of finite measure spaces extends
simultaneously to distributional linear isometry equivalences on `Lᵖ` and `L²` over generated
sub-`σ`-algebras, agreeing almost everywhere on `Lᵖ ∩ L²`. -/
theorem exists_distributional_extension_sigma {Ω Ω' : Type*}
    [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
    {μ : MeasureTheory.Measure Ω} {μ' : MeasureTheory.Measure Ω'}
    [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure μ']
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {X : Submodule ℝ (MeasureTheory.Lp ℝ p μ)}
    {Y : Submodule ℝ (MeasureTheory.Lp ℝ p μ')} (e : DistributionalIso p X Y) :
    ∃ (B : {m : MeasurableSpace Ω // m ≤ mΩ})
      (B' : {m : MeasurableSpace Ω' // m ≤ mΩ'})
      (hX : X ≤ MeasureTheory.lpMeas ℝ ℝ B.1 p μ)
      (_ : Y ≤ MeasureTheory.lpMeas ℝ ℝ B'.1 p μ')
      (j : MeasureTheory.lpMeas ℝ ℝ B.1 p μ ≃ₗᵢ[ℝ] MeasureTheory.lpMeas ℝ ℝ B'.1 p μ')
      (j₂ : MeasureTheory.lpMeas ℝ ℝ B.1 2 μ ≃ₗᵢ[ℝ] MeasureTheory.lpMeas ℝ ℝ B'.1 2 μ'),
      (∀ f : MeasureTheory.lpMeas ℝ ℝ B.1 p μ,
        ProbabilityTheory.IdentDistrib (f.1 : Ω → ℝ) ((j f).1 : Ω' → ℝ) μ μ') ∧
      (∀ f : MeasureTheory.lpMeas ℝ ℝ B.1 2 μ,
        ProbabilityTheory.IdentDistrib (f.1 : Ω → ℝ) ((j₂ f).1 : Ω' → ℝ) μ μ') ∧
      (∀ x : X, (j ⟨x.1, hX x.2⟩).1 = (e x).1) ∧
      (∀ (f : MeasureTheory.lpMeas ℝ ℝ B.1 p μ) (g : MeasureTheory.lpMeas ℝ ℝ B.1 2 μ),
        (f.1 : Ω → ℝ) =ᵐ[μ] (g.1 : Ω → ℝ) →
          ((j f).1 : Ω' → ℝ) =ᵐ[μ'] ((j₂ g).1 : Ω' → ℝ)) :=
  MeasureTheory.exists_distributional_extension_sigma hp e

/-! ### Definition 2.5 and Remark 2.7: `C`-orthogonally complemented subspaces -/

/-- Definition 2.5: an operator `P : L²(μ) →L[ℝ] L²(μ)` is an **orthogonal projection** if
`P² = P` and `P` is self-adjoint. -/
abbrev IsOrthogProj {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (P : MeasureTheory.Lp ℝ 2 μ →L[ℝ] MeasureTheory.Lp ℝ 2 μ) : Prop :=
  MeasureTheory.IsOrthogProj P

/-- Definition 2.5(a): an orthogonal projection
`P : L²(μ) →L[ℝ] L²(μ)` is **`p`-`C`-bounded** (`C > 0`) if `‖P f‖_p ≤ C ‖f‖_p` for all
`f ∈ L²(μ) ∩ Lᵖ(μ)`. -/
abbrev IsLpBoundedOrthogProj {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (p : ℝ≥0∞) (C : ℝ) (P : MeasureTheory.Lp ℝ 2 μ →L[ℝ] MeasureTheory.Lp ℝ 2 μ) : Prop :=
  MeasureTheory.IsLpBoundedOrthogProj p C P

/-- Definition 2.5(b): a closed subspace
`X ≤ Lp ℝ p μ` is **`C`-orthogonally complemented** (`1 ≤ p < ∞`) if it is the range of the `Lᵖ`
extension of a `p`-`C`-bounded orthogonal projection on `L²(μ)`. -/
abbrev IsOrthogComplemented {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (C : ℝ) (X : Submodule ℝ (MeasureTheory.Lp ℝ p μ)) : Prop :=
  MeasureTheory.IsOrthogComplemented p C X

/-- Remark 2.7(a): every distributional copy of a
`C`-orthogonally complemented subspace is `C`-orthogonally complemented. -/
theorem orthogComplemented_of_distributionalIso {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : MeasureTheory.Measure Ω} {μ' : MeasureTheory.Measure Ω'}
    [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure μ']
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ}
    {X : Submodule ℝ (MeasureTheory.Lp ℝ p μ)} {Y : Submodule ℝ (MeasureTheory.Lp ℝ p μ')}
    (hX : IsOrthogComplemented p C X) (e : DistributionalIso p X Y) :
    IsOrthogComplemented p C Y :=
  hX.of_distributionalIso e

/-- Remark 2.7(b): on a `σ`-finite measure space, if `p, q`
are Hölder conjugate with `q < ∞`, every `p`-`C`-bounded orthogonal projection is
`q`-`C`-bounded. -/
theorem lpBoundedOrthogProj_holderConjugate {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.SigmaFinite μ]
    {p q : ℝ≥0∞} [p.HolderConjugate q] (hq : q ≠ ∞) {C : ℝ}
    {P : MeasureTheory.Lp ℝ 2 μ →L[ℝ] MeasureTheory.Lp ℝ 2 μ}
    (hP : IsLpBoundedOrthogProj p C P) :
    IsLpBoundedOrthogProj q C P :=
  hP.holderConjugate hq

/-- Remark 2.7(c): for conjugate exponents `1 < p, q < ∞` on a
finite measure space, if `X ≤ Lp ℝ p μ` is `C`-orthogonally complemented, then `X_q ≤ Lp ℝ q μ`
is `C`-orthogonally complemented and `StrongDual ℝ X` is `C`-isomorphic to `X_q` via the
integral pairing. -/
theorem orthogComplemented_dualEquiv {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure μ]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p) (hp : p ≠ ∞) (hq : q ≠ ∞) {C : ℝ}
    {X : Submodule ℝ (MeasureTheory.Lp ℝ p μ)} (hX : IsOrthogComplemented p C X) :
    let hPq : IsLpBoundedOrthogProj q C hX.orthogProjL2 :=
      hX.isLpBoundedOrthogProj_orthogProjL2.holderConjugate hq
    let Xq : Submodule ℝ (MeasureTheory.Lp ℝ q μ) :=
      LinearMap.range (hPq.extendLp hq).toLinearMap
    IsOrthogComplemented q C Xq ∧
      ∃ Φ : Xq ≃L[ℝ] StrongDual ℝ X,
        (∀ (g : Xq) (x : X),
          Φ g x = MeasureTheory.integral μ fun ω ↦ (g.1 : Ω → ℝ) ω * (x.1 : Ω → ℝ) ω) ∧
        ‖(Φ : Xq →L[ℝ] StrongDual ℝ X)‖ ≤ 1 ∧
        ‖(Φ.symm : StrongDual ℝ X →L[ℝ] Xq)‖ ≤ C :=
  hX.dualEquiv hp1 hp hq

/-! ### Definition 2.8, Remark 2.9, and Proposition 2.11: Approximate orthogonal factors -/

/-- Definition 2.8: `T : X →L[ℝ] X` is an **orthogonal factor
of `S : Y →L[ℝ] Y` with error `ε`** if there exists `j : DistributionalEmbedding p Y X` such
that `‖j⁻¹ P_{j(Y)} T j - S‖ < ε`. -/
abbrev IsOrthogFactorWithError {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : MeasureTheory.Measure Ω} {μ' : MeasureTheory.Measure Ω'}
    [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure μ']
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ}
    {X : Submodule ℝ (MeasureTheory.Lp ℝ p μ)} {Y : Submodule ℝ (MeasureTheory.Lp ℝ p μ')}
    (hY : IsOrthogComplemented p C Y) (ε : ℝ) (T : X →L[ℝ] X) (S : Y →L[ℝ] Y) : Prop :=
  MeasureTheory.IsOrthogFactorWithError hY ε T S

/-- Definition 2.8: `T : X →L[ℝ] X` is an **(exact) orthogonal
factor of `S : Y →L[ℝ] Y`** if there exists `j : DistributionalEmbedding p Y X` such that
`j⁻¹ P_{j(Y)} T j = S`. -/
abbrev IsOrthogFactor {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : MeasureTheory.Measure Ω} {μ' : MeasureTheory.Measure Ω'}
    [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure μ']
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ}
    {X : Submodule ℝ (MeasureTheory.Lp ℝ p μ)} {Y : Submodule ℝ (MeasureTheory.Lp ℝ p μ')}
    (hY : IsOrthogComplemented p C Y) (T : X →L[ℝ] X) (S : Y →L[ℝ] Y) : Prop :=
  MeasureTheory.IsOrthogFactor hY T S

/-- Remark 2.9: if `T` is an orthogonal factor of `S` with error `ε`, then `I_X - T` is an
orthogonal factor of `I_Y - S` with error `ε`. -/
theorem orthogFactorWithError_id_sub {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : MeasureTheory.Measure Ω} {μ' : MeasureTheory.Measure Ω'}
    [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure μ']
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ}
    {X : Submodule ℝ (MeasureTheory.Lp ℝ p μ)} {Y : Submodule ℝ (MeasureTheory.Lp ℝ p μ')}
    {hY : IsOrthogComplemented p C Y} {ε : ℝ} {T : X →L[ℝ] X} {S : Y →L[ℝ] Y}
    (h : IsOrthogFactorWithError hY ε T S) :
    IsOrthogFactorWithError hY ε (ContinuousLinearMap.id ℝ X - T)
      (ContinuousLinearMap.id ℝ Y - S) :=
  h.id_sub

/-- Proposition 2.11: if `Y` is `C`-orthogonally complemented, `Z` is
`D`-orthogonally complemented, `T` is an orthogonal factor of `S` with error `ε₁`, and `S` is an
orthogonal factor of `R` with error `ε₂`, then `T` is an orthogonal factor of `R` with error
`D * ε₁ + ε₂`. -/
theorem orthogFactorWithError_trans {Ω Ω' Ω'' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {μ : MeasureTheory.Measure Ω} {μ' : MeasureTheory.Measure Ω'}
    {μ'' : MeasureTheory.Measure Ω''}
    [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure μ']
    [MeasureTheory.IsFiniteMeasure μ'']
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {C D ε₁ ε₂ : ℝ}
    {X : Submodule ℝ (MeasureTheory.Lp ℝ p μ)}
    {Y : Submodule ℝ (MeasureTheory.Lp ℝ p μ')}
    {Z : Submodule ℝ (MeasureTheory.Lp ℝ p μ'')}
    {hY : IsOrthogComplemented p C Y} {hZ : IsOrthogComplemented p D Z}
    {T : X →L[ℝ] X} {S : Y →L[ℝ] Y} {R : Z →L[ℝ] Z}
    (hTS : IsOrthogFactorWithError hY ε₁ T S) (hSR : IsOrthogFactorWithError hZ ε₂ S R) :
    IsOrthogFactorWithError hZ (D * ε₁ + ε₂) T R :=
  hTS.trans hSR

end Papers.arxiv_2401_09583
