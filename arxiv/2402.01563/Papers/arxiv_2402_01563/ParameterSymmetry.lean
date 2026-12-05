module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergiy Shklyar,
"First-order planar autoregressive model", arXiv:2402.01563 (v1),
https://arxiv.org/abs/2402.01563v1 (DOI: 10.15559/24-VMSTA263; Modern Stochastics:
Theory and Applications 12(1), 83-121, 2025). Original paper copyright (c) 2024
the author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import Papers.arxiv_2402_01563.Defs

/-!
# First-Order Planar Autoregressive Model: Parameter Symmetry and Causal Reparameterization

Semiparametric parameter identifiability, lattice-reflection reparameterizations $T_1, \ldots,
T_4$, the four-element symmetric parameter class on $a b + c = 0$, and the seven-sign-case
classification establishing that every stationary parameter quadruple with $D > 0$ admits a
unique causal reflection reparameterization (`arXiv:2402.01563v1`).

## Main declarations

- `IsIdentifiableParam`, `not_isIdentifiableParam_iff`: identifiability of the parameter of
  interest $\theta$ in a semiparametric statistical model $(\Omega, \mathcal{F}, P_{\theta, \phi},
  (\theta, \phi) \in \Psi)$.
- `planarParamSet`, `IsPlanarCausalCoeffs`: stationary parameter domain $\Theta \subseteq
  \mathbb{R}^4$ (`D > 0` and `v > 0`) and strict four-factor causality condition $f_1, f_2, f_3,
  f_4 > 0$.
- `planarFieldFlip`, `planarNoiseFlip`, `IsPlanarCoeffTransformValid`, `IsPlanarTransformValid`,
  `planarTransformDomain`, `planarParamTransform`: lattice reflections and parameter operators
  $T_1, T_2, T_3, T_4$ with explicit nonvanishing denominator guards, involution, factor and
  discriminant scaling, spectral denominator/density invariance, and planar AR(1) covariance
  transformation theorems.
- `planarSymParam`, `planarParamTransform_neg_mul_eq_planarSymParam`,
  `mem_planarParamSet_planarSymParam`, `planarSpectralDensity_planarSymParam_eq`,
  `injective_planarSymParam`, `card_planarSymParam_eq_four`: the four-element symmetric parameter
  equivalence class when $c = -a b$.
- `existsUnique_causal_planarParamTransform`,
  `planarFactors_seven_sign_cases_of_planarDiscriminant_pos`,
  `one_add_sq_sub_sq_sub_sq_eq_planarFactors`, `sq_add_sq_lt_one_add_sq_iff_three_sign_cases`,
  `sq_add_sq_lt_one_add_sq_iff_zero_or_one`, `one_add_sq_lt_sq_add_sq_iff_two_or_three`: unique
  causal reflection reparameterization for $D > 0$, complete seven-sign-case bijection, and the
  quadratic dichotomy $1 + c^2 \gtrless a^2 + b^2$.

## Source correspondence

- Semiparametric identifiability definition (`arXiv:2402.01563v1`): `IsIdentifiableParam`,
  `planarParamSet`, `IsPlanarCausalCoeffs`.
- `\label{tab:cocoef}`: `planarFieldFlip`, `planarNoiseFlip`, `IsPlanarCoeffTransformValid`,
  `IsPlanarTransformValid`, `planarTransformDomain`, `planarParamTransform`,
  `planarParamTransform_involutive`, `mem_planarParamSet_planarParamTransform`,
  `planarDenom_transform_one`, `planarDenom_transform_two`, `planarDenom_transform_three`,
  `IsPlanarStationary.planarFieldFlip`, `IsPlanarWhiteNoise.planarNoiseFlip`,
  `IsPlanarARSol.planarParamTransform`,
  `IsPlanarStationary.planarAutocov_planarFieldFlip_zero_or_one`,
  `planarAutocov_planarFieldFlip_two_or_three`.
- `\label{tab:cocoefsym}`: `planarSymParam`, `planarParamTransform_neg_mul_eq_planarSymParam`,
  `mem_planarParamSet_planarSymParam`, `planarSpectralDensity_planarSymParam_eq`,
  `injective_planarSymParam`, `card_planarSymParam_eq_four`.
- `\label{lemma:1of4}`, `\label{tab:7cases4}`: `isPlanarCausalCoeffs_transform_zero_iff`,
  `isPlanarCausalCoeffs_transform_one_iff`, `isPlanarCausalCoeffs_transform_two_iff`,
  `isPlanarCausalCoeffs_transform_three_iff`,
  `planarFactors_seven_sign_cases_of_planarDiscriminant_pos`,
  `existsUnique_causal_planarParamTransform`, `one_add_sq_sub_sq_sub_sq_eq_planarFactors`,
  `sq_add_sq_lt_one_add_sq_iff_three_sign_cases`, `sq_add_sq_lt_one_add_sq_iff_zero_or_one`,
  `one_add_sq_lt_sq_add_sq_iff_two_or_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_01563

open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ProbabilityTheory Real

private lemma fin4_cases (m : Fin 4) : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by
  revert m; decide

/-! ### Semiparametric identifiability and stationary parameter domain -/

/-- Identifiability of the first parameter component $\theta$ in a statistical model
$(P_{\theta, \phi})_{(\theta, \phi) \in \Psi}$ on a measurable space $\Omega$: equality of model
laws $P_{\theta_1, \phi_1} = P_{\theta_2, \phi_2}$ on $\Psi$ implies $\theta_1 = \theta_2$. -/
def IsIdentifiableParam {Ω Θ Φ : Type*} [MeasurableSpace Ω]
    (Ψ : Set (Θ × Φ)) (P : Θ × Φ → Measure Ω) : Prop :=
  ∀ p₁ ∈ Ψ, ∀ p₂ ∈ Ψ, P p₁ = P p₂ → p₁.1 = p₂.1

lemma isIdentifiableParam_def {Ω Θ Φ : Type*} [MeasurableSpace Ω]
    (Ψ : Set (Θ × Φ)) (P : Θ × Φ → Measure Ω) :
    IsIdentifiableParam Ψ P = (∀ p₁ ∈ Ψ, ∀ p₂ ∈ Ψ, P p₁ = P p₂ → p₁.1 = p₂.1) := by rfl

@[simp, grind =]
lemma isIdentifiableParam_iff {Ω Θ Φ : Type*} [MeasurableSpace Ω]
    {Ψ : Set (Θ × Φ)} {P : Θ × Φ → Measure Ω} :
    IsIdentifiableParam Ψ P ↔ ∀ p₁ ∈ Ψ, ∀ p₂ ∈ Ψ, P p₁ = P p₂ → p₁.1 = p₂.1 := by rfl

/-- Non-identifiability of $\theta$ on $\Psi$ is equivalent to the existence of two parameter
pairs in $\Psi$ with identical model law and distinct first components. -/
theorem not_isIdentifiableParam_iff {Ω Θ Φ : Type*} [MeasurableSpace Ω]
    {Ψ : Set (Θ × Φ)} {P : Θ × Φ → Measure Ω} :
    ¬ IsIdentifiableParam Ψ P ↔
      ∃ p₁ ∈ Ψ, ∃ p₂ ∈ Ψ, P p₁ = P p₂ ∧ p₁.1 ≠ p₂.1 := by
  rw [isIdentifiableParam_iff]; push Not; rfl

/-- Parameter domain $\Theta = \{(a, b, c, v) \in \mathbb{R}^4 : D(a, b, c) > 0 \text{ and }
v > 0\}$ of stationary first-order planar autoregressive models with positive innovation
variance. -/
def planarParamSet : Set (ℝ × ℝ × ℝ × ℝ) :=
  {θ | 0 < planarDiscriminant θ.1 θ.2.1 θ.2.2.1 ∧ 0 < θ.2.2.2}

lemma planarParamSet_def :
    planarParamSet = {θ | 0 < planarDiscriminant θ.1 θ.2.1 θ.2.2.1 ∧ 0 < θ.2.2.2} := by rfl

@[simp, grind =]
lemma mem_planarParamSet_iff {θ : ℝ × ℝ × ℝ × ℝ} :
    θ ∈ planarParamSet ↔ 0 < planarDiscriminant θ.1 θ.2.1 θ.2.2.1 ∧ 0 < θ.2.2.2 := by rfl

/-- Four-inequality coefficient causality predicate $f_1 > 0$, $f_2 > 0$, $f_3 > 0$, $f_4 > 0$
for the planar AR(1) coefficients $(a, b, c)$. -/
def IsPlanarCausalCoeffs (a b c : ℝ) : Prop :=
  0 < planarFactor1 a b c ∧ 0 < planarFactor2 a b c ∧
    0 < planarFactor3 a b c ∧ 0 < planarFactor4 a b c

lemma isPlanarCausalCoeffs_def (a b c : ℝ) :
    IsPlanarCausalCoeffs a b c =
      (0 < planarFactor1 a b c ∧ 0 < planarFactor2 a b c ∧
        0 < planarFactor3 a b c ∧ 0 < planarFactor4 a b c) := by rfl

@[simp, grind =]
lemma isPlanarCausalCoeffs_iff {a b c : ℝ} :
    IsPlanarCausalCoeffs a b c ↔
      0 < planarFactor1 a b c ∧ 0 < planarFactor2 a b c ∧
        0 < planarFactor3 a b c ∧ 0 < planarFactor4 a b c := by rfl

/-- Causal planar AR(1) coefficients have strictly positive discriminant $D > 0$. -/
theorem IsPlanarCausalCoeffs.planarDiscriminant_pos {a b c : ℝ}
    (h : IsPlanarCausalCoeffs a b c) : 0 < planarDiscriminant a b c := by
  rw [isPlanarCausalCoeffs_iff] at h
  rw [planarDiscriminant_def]
  exact mul_pos (mul_pos (mul_pos h.1 h.2.1) h.2.2.1) h.2.2.2

/-- Causal planar AR(1) coefficients paired with positive innovation variance belong to
`planarParamSet`. -/
theorem IsPlanarCausalCoeffs.mem_planarParamSet {a b c σSq : ℝ}
    (hc : IsPlanarCausalCoeffs a b c) (hσ : 0 < σSq) :
    (a, b, c, σSq) ∈ planarParamSet :=
  ⟨hc.planarDiscriminant_pos, hσ⟩

/-! ### Lattice reflections and parameter transformations $T_1, T_2, T_3, T_4$ -/

/-- Lattice reflection of a planar random field $X$ indexed by $m \in \{0, 1, 2, 3\}$:
identity $(i, j)$, point reflection $(-i, -j)$, horizontal reflection $(-i, j)$, and vertical
reflection $(i, -j)$. -/
def planarFieldFlip (m : Fin 4) {Ω : Type*} (X : ℤ × ℤ → Ω → ℝ) (p : ℤ × ℤ) (ω : Ω) : ℝ :=
  match m with
  | ⟨0, _⟩ => X (p.1, p.2) ω
  | ⟨1, _⟩ => X (-p.1, -p.2) ω
  | ⟨2, _⟩ => X (-p.1, p.2) ω
  | ⟨3, _⟩ => X (p.1, -p.2) ω

lemma planarFieldFlip_def (m : Fin 4) {Ω : Type*} (X : ℤ × ℤ → Ω → ℝ) :
    planarFieldFlip m X = fun p ω ↦
      match m with
      | ⟨0, _⟩ => X (p.1, p.2) ω
      | ⟨1, _⟩ => X (-p.1, -p.2) ω
      | ⟨2, _⟩ => X (-p.1, p.2) ω
      | ⟨3, _⟩ => X (p.1, -p.2) ω := by rfl

@[simp, grind =]
lemma planarFieldFlip_zero {Ω : Type*} (X : ℤ × ℤ → Ω → ℝ) (p : ℤ × ℤ) (ω : Ω) :
    planarFieldFlip 0 X p ω = X p ω := by rfl

@[simp, grind =]
lemma planarFieldFlip_one {Ω : Type*} (X : ℤ × ℤ → Ω → ℝ) (p : ℤ × ℤ) (ω : Ω) :
    planarFieldFlip 1 X p ω = X (-p.1, -p.2) ω := by rfl

@[simp, grind =]
lemma planarFieldFlip_two {Ω : Type*} (X : ℤ × ℤ → Ω → ℝ) (p : ℤ × ℤ) (ω : Ω) :
    planarFieldFlip 2 X p ω = X (-p.1, p.2) ω := by rfl

@[simp, grind =]
lemma planarFieldFlip_three {Ω : Type*} (X : ℤ × ℤ → Ω → ℝ) (p : ℤ × ℤ) (ω : Ω) :
    planarFieldFlip 3 X p ω = X (p.1, -p.2) ω := by rfl

lemma planarFieldFlip_zero_eq {Ω : Type*} (X : ℤ × ℤ → Ω → ℝ) :
    planarFieldFlip 0 X = X := by rfl

lemma planarFieldFlip_one_eq {Ω : Type*} (X : ℤ × ℤ → Ω → ℝ) :
    planarFieldFlip 1 X = fun p ↦ X (-p.1, -p.2) := by rfl

lemma planarFieldFlip_two_eq {Ω : Type*} (X : ℤ × ℤ → Ω → ℝ) :
    planarFieldFlip 2 X = fun p ↦ X (-p.1, p.2) := by rfl

lemma planarFieldFlip_three_eq {Ω : Type*} (X : ℤ × ℤ → Ω → ℝ) :
    planarFieldFlip 3 X = fun p ↦ X (p.1, -p.2) := by rfl

/-- Every lattice reflection `planarFieldFlip m` is an involution. -/
@[simp]
theorem planarFieldFlip_involutive (m : Fin 4) {Ω : Type*} (X : ℤ × ℤ → Ω → ℝ) :
    planarFieldFlip m (planarFieldFlip m X) = X := by
  ext ⟨i, j⟩ ω
  rcases fin4_cases m with rfl | rfl | rfl | rfl <;> simp

/-- Transformed innovation field associated with the $m$-th lattice reflection of the planar
AR(1) recurrence: $\epsilon_{i, j}$, $-c^{-1}\epsilon_{1-i, 1-j}$, $-a^{-1}\epsilon_{1-i, j}$,
and $-b^{-1}\epsilon_{i, 1-j}$. -/
noncomputable def planarNoiseFlip (m : Fin 4) (a b c : ℝ) {Ω : Type*}
    (ε : ℤ × ℤ → Ω → ℝ) (p : ℤ × ℤ) (ω : Ω) : ℝ :=
  match m with
  | ⟨0, _⟩ => ε (p.1, p.2) ω
  | ⟨1, _⟩ => -c⁻¹ * ε (1 - p.1, 1 - p.2) ω
  | ⟨2, _⟩ => -a⁻¹ * ε (1 - p.1, p.2) ω
  | ⟨3, _⟩ => -b⁻¹ * ε (p.1, 1 - p.2) ω

lemma planarNoiseFlip_def (m : Fin 4) (a b c : ℝ) {Ω : Type*} (ε : ℤ × ℤ → Ω → ℝ) :
    planarNoiseFlip m a b c ε = fun p ω ↦
      match m with
      | ⟨0, _⟩ => ε (p.1, p.2) ω
      | ⟨1, _⟩ => -c⁻¹ * ε (1 - p.1, 1 - p.2) ω
      | ⟨2, _⟩ => -a⁻¹ * ε (1 - p.1, p.2) ω
      | ⟨3, _⟩ => -b⁻¹ * ε (p.1, 1 - p.2) ω := by rfl

@[simp, grind =]
lemma planarNoiseFlip_zero (a b c : ℝ) {Ω : Type*} (ε : ℤ × ℤ → Ω → ℝ) (p : ℤ × ℤ) (ω : Ω) :
    planarNoiseFlip 0 a b c ε p ω = ε p ω := by rfl

@[simp, grind =]
lemma planarNoiseFlip_one (a b c : ℝ) {Ω : Type*} (ε : ℤ × ℤ → Ω → ℝ) (p : ℤ × ℤ) (ω : Ω) :
    planarNoiseFlip 1 a b c ε p ω = -c⁻¹ * ε (1 - p.1, 1 - p.2) ω := by rfl

@[simp, grind =]
lemma planarNoiseFlip_two (a b c : ℝ) {Ω : Type*} (ε : ℤ × ℤ → Ω → ℝ) (p : ℤ × ℤ) (ω : Ω) :
    planarNoiseFlip 2 a b c ε p ω = -a⁻¹ * ε (1 - p.1, p.2) ω := by rfl

@[simp, grind =]
lemma planarNoiseFlip_three (a b c : ℝ) {Ω : Type*} (ε : ℤ × ℤ → Ω → ℝ) (p : ℤ × ℤ) (ω : Ω) :
    planarNoiseFlip 3 a b c ε p ω = -b⁻¹ * ε (p.1, 1 - p.2) ω := by rfl

/-- Domain condition on $(a, b, c)$ guarding division by zero in the $m$-th parameter
transformation: `True`, $c \ne 0$, $a \ne 0$, and $b \ne 0$ for $m = 0, 1, 2, 3$. -/
def IsPlanarCoeffTransformValid (m : Fin 4) (a b c : ℝ) : Prop :=
  match m with
  | ⟨0, _⟩ => True
  | ⟨1, _⟩ => c ≠ 0
  | ⟨2, _⟩ => a ≠ 0
  | ⟨3, _⟩ => b ≠ 0

lemma isPlanarCoeffTransformValid_def (m : Fin 4) (a b c : ℝ) :
    IsPlanarCoeffTransformValid m a b c =
      match m with
      | ⟨0, _⟩ => True
      | ⟨1, _⟩ => c ≠ 0
      | ⟨2, _⟩ => a ≠ 0
      | ⟨3, _⟩ => b ≠ 0 := by rfl

@[simp, grind =]
lemma isPlanarCoeffTransformValid_zero (a b c : ℝ) :
    IsPlanarCoeffTransformValid 0 a b c ↔ True := by rfl

@[simp, grind =]
lemma isPlanarCoeffTransformValid_one (a b c : ℝ) :
    IsPlanarCoeffTransformValid 1 a b c ↔ c ≠ 0 := by rfl

@[simp, grind =]
lemma isPlanarCoeffTransformValid_two (a b c : ℝ) :
    IsPlanarCoeffTransformValid 2 a b c ↔ a ≠ 0 := by rfl

@[simp, grind =]
lemma isPlanarCoeffTransformValid_three (a b c : ℝ) :
    IsPlanarCoeffTransformValid 3 a b c ↔ b ≠ 0 := by rfl

/-- Domain condition on $\theta = (a, b, c, v)$ ensuring well-definedness of the $m$-th parameter
operator $T_{m+1}$. -/
def IsPlanarTransformValid (m : Fin 4) (θ : ℝ × ℝ × ℝ × ℝ) : Prop :=
  IsPlanarCoeffTransformValid m θ.1 θ.2.1 θ.2.2.1

lemma isPlanarTransformValid_def (m : Fin 4) (θ : ℝ × ℝ × ℝ × ℝ) :
    IsPlanarTransformValid m θ = IsPlanarCoeffTransformValid m θ.1 θ.2.1 θ.2.2.1 := by rfl

lemma isPlanarTransformValid_iff_coeff {m : Fin 4} {θ : ℝ × ℝ × ℝ × ℝ} :
    IsPlanarTransformValid m θ ↔ IsPlanarCoeffTransformValid m θ.1 θ.2.1 θ.2.2.1 := by rfl

@[simp, grind =]
lemma isPlanarTransformValid_zero (θ : ℝ × ℝ × ℝ × ℝ) :
    IsPlanarTransformValid 0 θ ↔ True := by rfl

@[simp, grind =]
lemma isPlanarTransformValid_one (θ : ℝ × ℝ × ℝ × ℝ) :
    IsPlanarTransformValid 1 θ ↔ θ.2.2.1 ≠ 0 := by rfl

@[simp, grind =]
lemma isPlanarTransformValid_two (θ : ℝ × ℝ × ℝ × ℝ) :
    IsPlanarTransformValid 2 θ ↔ θ.1 ≠ 0 := by rfl

@[simp, grind =]
lemma isPlanarTransformValid_three (θ : ℝ × ℝ × ℝ × ℝ) :
    IsPlanarTransformValid 3 θ ↔ θ.2.1 ≠ 0 := by rfl

/-- Domain $\Theta_{m+1} = \{\theta \in \Theta : \text{`IsPlanarTransformValid` } m \; \theta\}$
on which the parameter transformation $T_{m+1}$ is well-defined. -/
def planarTransformDomain (m : Fin 4) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {θ ∈ planarParamSet | IsPlanarTransformValid m θ}

lemma planarTransformDomain_def (m : Fin 4) :
    planarTransformDomain m = {θ ∈ planarParamSet | IsPlanarTransformValid m θ} := by rfl

@[simp, grind =]
lemma mem_planarTransformDomain_iff {m : Fin 4} {θ : ℝ × ℝ × ℝ × ℝ} :
    θ ∈ planarTransformDomain m ↔ θ ∈ planarParamSet ∧ IsPlanarTransformValid m θ := by rfl

/-- Parameter transformation operator $T_{m+1}$ mapping $(a, b, c, v)$ to the parameter quadruple
associated with the $m$-th lattice reflection. -/
noncomputable def planarParamTransform (m : Fin 4)
    (θ : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  match m with
  | ⟨0, _⟩ => θ
  | ⟨1, _⟩ => (-θ.2.1 / θ.2.2.1, -θ.1 / θ.2.2.1, 1 / θ.2.2.1, θ.2.2.1⁻¹ ^ 2 * θ.2.2.2)
  | ⟨2, _⟩ => (1 / θ.1, -θ.2.2.1 / θ.1, -θ.2.1 / θ.1, θ.1⁻¹ ^ 2 * θ.2.2.2)
  | ⟨3, _⟩ => (-θ.2.2.1 / θ.2.1, 1 / θ.2.1, -θ.1 / θ.2.1, θ.2.1⁻¹ ^ 2 * θ.2.2.2)

lemma planarParamTransform_def (m : Fin 4) (θ : ℝ × ℝ × ℝ × ℝ) :
    planarParamTransform m θ =
      match m with
      | ⟨0, _⟩ => θ
      | ⟨1, _⟩ => (-θ.2.1 / θ.2.2.1, -θ.1 / θ.2.2.1, 1 / θ.2.2.1, θ.2.2.1⁻¹ ^ 2 * θ.2.2.2)
      | ⟨2, _⟩ => (1 / θ.1, -θ.2.2.1 / θ.1, -θ.2.1 / θ.1, θ.1⁻¹ ^ 2 * θ.2.2.2)
      | ⟨3, _⟩ => (-θ.2.2.1 / θ.2.1, 1 / θ.2.1, -θ.1 / θ.2.1, θ.2.1⁻¹ ^ 2 * θ.2.2.2) := by rfl

@[simp, grind =]
lemma planarParamTransform_zero (θ : ℝ × ℝ × ℝ × ℝ) :
    planarParamTransform 0 θ = θ := by rfl

@[simp, grind =]
lemma planarParamTransform_one (θ : ℝ × ℝ × ℝ × ℝ) :
    planarParamTransform 1 θ =
      (-θ.2.1 / θ.2.2.1, -θ.1 / θ.2.2.1, 1 / θ.2.2.1, θ.2.2.1⁻¹ ^ 2 * θ.2.2.2) := by rfl

@[simp, grind =]
lemma planarParamTransform_two (θ : ℝ × ℝ × ℝ × ℝ) :
    planarParamTransform 2 θ =
      (1 / θ.1, -θ.2.2.1 / θ.1, -θ.2.1 / θ.1, θ.1⁻¹ ^ 2 * θ.2.2.2) := by rfl

@[simp, grind =]
lemma planarParamTransform_three (θ : ℝ × ℝ × ℝ × ℝ) :
    planarParamTransform 3 θ =
      (-θ.2.2.1 / θ.2.1, 1 / θ.2.1, -θ.1 / θ.2.1, θ.2.1⁻¹ ^ 2 * θ.2.2.2) := by rfl

/-! ### Algebraic, spectral, and stochastic properties of `planarParamTransform` -/

/-- `planarParamTransform m` preserves `IsPlanarTransformValid m`. -/
theorem IsPlanarTransformValid.planarParamTransform {m : Fin 4} {θ : ℝ × ℝ × ℝ × ℝ}
    (hv : IsPlanarTransformValid m θ) :
    IsPlanarTransformValid m (planarParamTransform m θ) := by
  rcases fin4_cases m with rfl | rfl | rfl | rfl
  · trivial
  · simp only [planarParamTransform_one, isPlanarTransformValid_one]
    exact one_div_ne_zero (by simpa using hv)
  · simp only [planarParamTransform_two, isPlanarTransformValid_two]
    exact one_div_ne_zero (by simpa using hv)
  · simp only [planarParamTransform_three, isPlanarTransformValid_three]
    exact one_div_ne_zero (by simpa using hv)

/-- On its domain `IsPlanarTransformValid m θ`, each operator `planarParamTransform m` is
self-inverse ($T_{m+1}^2 \theta = \theta$). -/
theorem planarParamTransform_involutive {m : Fin 4} {θ : ℝ × ℝ × ℝ × ℝ}
    (hv : IsPlanarTransformValid m θ) :
    planarParamTransform m (planarParamTransform m θ) = θ := by
  rcases θ with ⟨a, b, c, v⟩
  rcases fin4_cases m with rfl | rfl | rfl | rfl
  · rfl
  · have hc : c ≠ 0 := by simpa using hv
    simp only [planarParamTransform_one, Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp
  · have ha : a ≠ 0 := by simpa using hv
    simp only [planarParamTransform_two, Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp
  · have hb : b ≠ 0 := by simpa using hv
    simp only [planarParamTransform_three, Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp

/-- Linear factor transformation laws under $T_2$ when $c \ne 0$:
$(-f_1 / c, f_2 / c, f_3 / c, -f_4 / c)$. -/
theorem planarFactors_transform_one {a b c : ℝ} (hc : c ≠ 0) :
    planarFactor1 (-b / c) (-a / c) (1 / c) = -planarFactor1 a b c / c ∧
      planarFactor2 (-b / c) (-a / c) (1 / c) = planarFactor2 a b c / c ∧
      planarFactor3 (-b / c) (-a / c) (1 / c) = planarFactor3 a b c / c ∧
      planarFactor4 (-b / c) (-a / c) (1 / c) = -planarFactor4 a b c / c := by
  simp only [planarFactor1_apply, planarFactor2_apply, planarFactor3_apply, planarFactor4_apply]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (field_simp; ring)

/-- Discriminant scaling $D(-b/c, -a/c, 1/c) = D(a, b, c) / c^4$ under $T_2$ when $c \ne 0$. -/
theorem planarDiscriminant_transform_one {a b c : ℝ} (hc : c ≠ 0) :
    planarDiscriminant (-b / c) (-a / c) (1 / c) = planarDiscriminant a b c / c ^ 4 := by
  rcases planarFactors_transform_one (a := a) (b := b) hc with ⟨h1, h2, h3, h4⟩
  rw [planarDiscriminant_def, planarDiscriminant_def, h1, h2, h3, h4]; field_simp

/-- Linear factor transformation laws under $T_3$ when $a \ne 0$:
$(-f_1 / a, -f_2 / a, f_3 / a, f_4 / a)$. -/
theorem planarFactors_transform_two {a b c : ℝ} (ha : a ≠ 0) :
    planarFactor1 (1 / a) (-c / a) (-b / a) = -planarFactor1 a b c / a ∧
      planarFactor2 (1 / a) (-c / a) (-b / a) = -planarFactor2 a b c / a ∧
      planarFactor3 (1 / a) (-c / a) (-b / a) = planarFactor3 a b c / a ∧
      planarFactor4 (1 / a) (-c / a) (-b / a) = planarFactor4 a b c / a := by
  simp only [planarFactor1_apply, planarFactor2_apply, planarFactor3_apply, planarFactor4_apply]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (field_simp; ring)

/-- Discriminant scaling $D(1/a, -c/a, -b/a) = D(a, b, c) / a^4$ under $T_3$ when $a \ne 0$. -/
theorem planarDiscriminant_transform_two {a b c : ℝ} (ha : a ≠ 0) :
    planarDiscriminant (1 / a) (-c / a) (-b / a) = planarDiscriminant a b c / a ^ 4 := by
  rcases planarFactors_transform_two (b := b) (c := c) ha with ⟨h1, h2, h3, h4⟩
  rw [planarDiscriminant_def, planarDiscriminant_def, h1, h2, h3, h4]; field_simp

/-- Linear factor transformation laws under $T_4$ when $b \ne 0$:
$(-f_1 / b, f_2 / b, -f_3 / b, f_4 / b)$. -/
theorem planarFactors_transform_three {a b c : ℝ} (hb : b ≠ 0) :
    planarFactor1 (-c / b) (1 / b) (-a / b) = -planarFactor1 a b c / b ∧
      planarFactor2 (-c / b) (1 / b) (-a / b) = planarFactor2 a b c / b ∧
      planarFactor3 (-c / b) (1 / b) (-a / b) = -planarFactor3 a b c / b ∧
      planarFactor4 (-c / b) (1 / b) (-a / b) = planarFactor4 a b c / b := by
  simp only [planarFactor1_apply, planarFactor2_apply, planarFactor3_apply, planarFactor4_apply]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (field_simp; ring)

/-- Discriminant scaling $D(-c/b, 1/b, -a/b) = D(a, b, c) / b^4$ under $T_4$ when $b \ne 0$. -/
theorem planarDiscriminant_transform_three {a b c : ℝ} (hb : b ≠ 0) :
    planarDiscriminant (-c / b) (1 / b) (-a / b) = planarDiscriminant a b c / b ^ 4 := by
  rcases planarFactors_transform_three (a := a) (c := c) hb with ⟨h1, h2, h3, h4⟩
  rw [planarDiscriminant_def, planarDiscriminant_def, h1, h2, h3, h4]; field_simp

/-- Strict positivity of `planarDiscriminant` is preserved by `planarParamTransform m` on its
domain. -/
theorem planarDiscriminant_planarParamTransform_pos {m : Fin 4} {θ : ℝ × ℝ × ℝ × ℝ}
    (hD : 0 < planarDiscriminant θ.1 θ.2.1 θ.2.2.1) (hv : IsPlanarTransformValid m θ) :
    0 < planarDiscriminant (planarParamTransform m θ).1
      (planarParamTransform m θ).2.1 (planarParamTransform m θ).2.2.1 := by
  rcases θ with ⟨a, b, c, v⟩
  rcases fin4_cases m with rfl | rfl | rfl | rfl
  · exact hD
  · have hc : c ≠ 0 := by simpa using hv
    rw [planarParamTransform_one, planarDiscriminant_transform_one hc]
    exact div_pos hD (by positivity)
  · have ha : a ≠ 0 := by simpa using hv
    rw [planarParamTransform_two, planarDiscriminant_transform_two ha]
    exact div_pos hD (by positivity)
  · have hb : b ≠ 0 := by simpa using hv
    rw [planarParamTransform_three, planarDiscriminant_transform_three hb]
    exact div_pos hD (by positivity)

/-- `planarParamTransform m` maps $\Theta_{m+1}$ into $\Theta$: if $\theta \in \Theta$ and
`IsPlanarTransformValid m θ`, then $T_{m+1}\theta \in \Theta$. -/
theorem mem_planarParamSet_planarParamTransform {m : Fin 4} {θ : ℝ × ℝ × ℝ × ℝ}
    (hθ : θ ∈ planarParamSet) (hv : IsPlanarTransformValid m θ) :
    planarParamTransform m θ ∈ planarParamSet := by
  refine ⟨planarDiscriminant_planarParamTransform_pos hθ.1 hv, ?_⟩
  rcases θ with ⟨a, b, c, v⟩
  have hv_pos : 0 < v := hθ.2
  rcases fin4_cases m with rfl | rfl | rfl | rfl
  · exact hv_pos
  · have hc : c ≠ 0 := by simpa using hv
    simp only [planarParamTransform_one]; positivity
  · have ha : a ≠ 0 := by simpa using hv
    simp only [planarParamTransform_two]; positivity
  · have hb : b ≠ 0 := by simpa using hv
    simp only [planarParamTransform_three]; positivity

/-- The separability relation $a b + c = 0$ is preserved by `planarParamTransform m` on its
domain. -/
theorem planarParamTransform_symmetric_iff {m : Fin 4} {θ : ℝ × ℝ × ℝ × ℝ}
    (hv : IsPlanarTransformValid m θ) :
    (planarParamTransform m θ).1 * (planarParamTransform m θ).2.1 +
        (planarParamTransform m θ).2.2.1 = 0 ↔
      θ.1 * θ.2.1 + θ.2.2.1 = 0 := by
  rcases θ with ⟨a, b, c, v⟩
  rcases fin4_cases m with rfl | rfl | rfl | rfl
  · rfl
  · have hc : c ≠ 0 := by simpa using hv
    simp only [planarParamTransform_one]
    have hcalc : (-b / c) * (-a / c) + 1 / c = (a * b + c) / c ^ 2 := by field_simp
    rw [hcalc, div_eq_zero_iff]; exact or_iff_left (pow_ne_zero 2 hc)
  · have ha : a ≠ 0 := by simpa using hv
    simp only [planarParamTransform_two]
    have hcalc : (1 / a) * (-c / a) + -b / a = -(a * b + c) / a ^ 2 := by field_simp; ring
    rw [hcalc, div_eq_zero_iff, neg_eq_zero]; exact or_iff_left (pow_ne_zero 2 ha)
  · have hb : b ≠ 0 := by simpa using hv
    simp only [planarParamTransform_three]
    have hcalc : (-c / b) * (1 / b) + -a / b = -(a * b + c) / b ^ 2 := by field_simp; ring
    rw [hcalc, div_eq_zero_iff, neg_eq_zero]; exact or_iff_left (pow_ne_zero 2 hb)

/-- Spectral denominator scaling under $T_2$ ($c \ne 0$):
$g(-b/c, -a/c, 1/c; \nu) = c^{-2} g(a, b, c; \nu)$. -/
theorem planarDenom_transform_one {a b c : ℝ} (hc : c ≠ 0) (ν : ℝ × ℝ) :
    planarDenom (-b / c) (-a / c) (1 / c) ν = c⁻¹ ^ 2 * planarDenom a b c ν := by
  rw [planarDenom_eq_trig, planarDenom_eq_trig]; field_simp; ring

/-- Spectral denominator scaling under $T_3$ ($a \ne 0$):
$g(1/a, -c/a, -b/a; \nu) = a^{-2} g(a, b, c; -\nu_1, \nu_2)$. -/
theorem planarDenom_transform_two {a b c : ℝ} (ha : a ≠ 0) (ν : ℝ × ℝ) :
    planarDenom (1 / a) (-c / a) (-b / a) ν = a⁻¹ ^ 2 * planarDenom a b c (-ν.1, ν.2) := by
  rw [planarDenom_eq_trig, planarDenom_eq_trig]
  simp only [mul_neg, Real.cos_neg, Real.sin_neg]; field_simp; ring

/-- Spectral denominator scaling under $T_4$ ($b \ne 0$):
$g(-c/b, 1/b, -a/b; \nu) = b^{-2} g(a, b, c; \nu_1, -\nu_2)$. -/
theorem planarDenom_transform_three {a b c : ℝ} (hb : b ≠ 0) (ν : ℝ × ℝ) :
    planarDenom (-c / b) (1 / b) (-a / b) ν = b⁻¹ ^ 2 * planarDenom a b c (ν.1, -ν.2) := by
  rw [planarDenom_eq_trig, planarDenom_eq_trig]
  simp only [mul_neg, Real.cos_neg, Real.sin_neg]; field_simp; ring

/-- Single-coordinate frequency reflections yield identical spectral denominators:
$g(a, b, c; -\nu_1, \nu_2) = g(a, b, c; \nu_1, -\nu_2)$. -/
theorem planarDenom_flip_fst_eq_flip_snd (a b c : ℝ) (ν : ℝ × ℝ) :
    planarDenom a b c (-ν.1, ν.2) = planarDenom a b c (ν.1, -ν.2) := by
  have hneg : ((-ν.1, ν.2) : ℝ × ℝ) = -((ν.1, -ν.2) : ℝ × ℝ) := by ext <;> simp
  rw [hneg, planarDenom_neg]

/-- Exact invariance of `planarSpectralDensity` under $T_2$ when $c \ne 0$. -/
theorem planarSpectralDensity_transform_one {a b c σSq : ℝ} (hc : c ≠ 0) :
    planarSpectralDensity (-b / c) (-a / c) (1 / c) (c⁻¹ ^ 2 * σSq) =
      planarSpectralDensity a b c σSq := by
  ext ν
  rw [planarSpectralDensity_apply, planarSpectralDensity_apply, planarDenom_transform_one hc,
    mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero hc))]

/-- Horizontal frequency-reflection law of `planarSpectralDensity` under $T_3$ when $a \ne 0$. -/
theorem planarSpectralDensity_transform_two {a b c σSq : ℝ} (ha : a ≠ 0) (ν : ℝ × ℝ) :
    planarSpectralDensity (1 / a) (-c / a) (-b / a) (a⁻¹ ^ 2 * σSq) ν =
      planarSpectralDensity a b c σSq (-ν.1, ν.2) := by
  rw [planarSpectralDensity_apply, planarSpectralDensity_apply, planarDenom_transform_two ha,
    mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero ha))]

/-- Vertical frequency-reflection law of `planarSpectralDensity` under $T_4$ when $b \ne 0$. -/
theorem planarSpectralDensity_transform_three {a b c σSq : ℝ} (hb : b ≠ 0) (ν : ℝ × ℝ) :
    planarSpectralDensity (-c / b) (1 / b) (-a / b) (b⁻¹ ^ 2 * σSq) ν =
      planarSpectralDensity a b c σSq (ν.1, -ν.2) := by
  rw [planarSpectralDensity_apply, planarSpectralDensity_apply, planarDenom_transform_three hb,
    mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero hb))]

/-- In the symmetric case $a b + c = 0$, every valid transformation `planarParamTransform m`
leaves `planarSpectralDensity` unchanged. -/
theorem planarSpectralDensity_planarParamTransform_of_symmetric {m : Fin 4} {a b c σSq : ℝ}
    (hsym : a * b + c = 0) (hv : IsPlanarTransformValid m (a, b, c, σSq)) :
    planarSpectralDensity (planarParamTransform m (a, b, c, σSq)).1
        (planarParamTransform m (a, b, c, σSq)).2.1
        (planarParamTransform m (a, b, c, σSq)).2.2.1
        (planarParamTransform m (a, b, c, σSq)).2.2.2 =
      planarSpectralDensity a b c σSq := by
  have hflip (ν : ℝ × ℝ) : planarDenom a b c (-ν.1, ν.2) = planarDenom a b c ν := by
    rw [planarDenom_eq_trig, planarDenom_eq_trig, hsym]; simp
  rcases fin4_cases m with rfl | rfl | rfl | rfl
  · rfl
  · exact planarSpectralDensity_transform_one (by simpa using hv)
  · ext ν
    rw [planarParamTransform_two, planarSpectralDensity_transform_two (by simpa using hv),
      planarSpectralDensity_apply, planarSpectralDensity_apply, hflip]
  · ext ν
    rw [planarParamTransform_three, planarSpectralDensity_transform_three (by simpa using hv),
      planarSpectralDensity_apply, planarSpectralDensity_apply,
      ← planarDenom_flip_fst_eq_flip_snd, hflip]

private lemma isPlanarWhiteNoise_scale_comp {Ω : Type*} [MeasurableSpace Ω]
    {ε : ℤ × ℤ → Ω → ℝ} {σSq : ℝ} {P : Measure Ω} (hε : IsPlanarWhiteNoise ε σSq P)
    (s : ℝ) {φ : ℤ × ℤ → ℤ × ℤ} (hφ : Function.Injective φ) :
    IsPlanarWhiteNoise (fun p ω ↦ s * ε (φ p) ω) (s ^ 2 * σSq) P := by
  refine ⟨fun p ↦ (hε.memLp (φ p)).const_mul s,
    fun p ↦ by rw [integral_const_mul, hε.integral_eq_zero (φ p), mul_zero],
    fun p ↦ by rw [variance_const_mul, hε.variance_eq (φ p)],
    fun p q hpq ↦ ?_⟩
  rw [covariance_const_mul_left, covariance_const_mul_right, hε.cov_eq_zero (hφ.ne hpq),
    mul_zero, mul_zero]

/-- Wide-sense stationarity is preserved by every lattice reflection `planarFieldFlip m`. -/
theorem IsPlanarStationary.planarFieldFlip {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω} (hX : IsPlanarStationary X P) (m : Fin 4) :
    IsPlanarStationary (Papers.arxiv_2402_01563.planarFieldFlip m X) P := by
  rcases fin4_cases m with rfl | rfl | rfl | rfl
  · exact hX
  · exact hX.neg_index
  · exact hX.flip_fst
  · exact hX.flip_snd

/-- For any planar white noise $\epsilon$ with variance $\sigma^2$, `planarNoiseFlip m a b c ε` is
planar white noise with transformed variance `(planarParamTransform m (a, b, c, σSq)).2.2.2`. -/
theorem IsPlanarWhiteNoise.planarNoiseFlip {Ω : Type*} [MeasurableSpace Ω]
    {ε : ℤ × ℤ → Ω → ℝ} {σSq : ℝ} {P : Measure Ω} (hε : IsPlanarWhiteNoise ε σSq P)
    (m : Fin 4) (a b c : ℝ) :
    IsPlanarWhiteNoise (Papers.arxiv_2402_01563.planarNoiseFlip m a b c ε)
      (planarParamTransform m (a, b, c, σSq)).2.2.2 P := by
  rcases fin4_cases m with rfl | rfl | rfl | rfl
  · exact hε
  · have hinj : Function.Injective (fun p : ℤ × ℤ ↦ (1 - p.1, 1 - p.2)) := by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h; simp only [Prod.mk.injEq] at h ⊢; omega
    simpa [planarNoiseFlip_def] using isPlanarWhiteNoise_scale_comp hε (-c⁻¹) hinj
  · have hinj : Function.Injective (fun p : ℤ × ℤ ↦ (1 - p.1, p.2)) := by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h; simp only [Prod.mk.injEq] at h ⊢; omega
    simpa [planarNoiseFlip_def] using isPlanarWhiteNoise_scale_comp hε (-a⁻¹) hinj
  · have hinj : Function.Injective (fun p : ℤ × ℤ ↦ (p.1, 1 - p.2)) := by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h; simp only [Prod.mk.injEq] at h ⊢; omega
    simpa [planarNoiseFlip_def] using isPlanarWhiteNoise_scale_comp hε (-b⁻¹) hinj

/-- If $X$ solves the planar AR(1) recurrence with coefficients $(a, b, c)$ and innovation field
$\epsilon$, and `IsPlanarTransformValid m (a, b, c, σSq)` holds, then `planarFieldFlip m X` solves
the planar AR(1) recurrence with transformed coefficients and innovation
`planarNoiseFlip m a b c ε`. -/
theorem IsPlanarARSol.planarParamTransform {Ω : Type*} [MeasurableSpace Ω]
    {a b c σSq : ℝ} {ε X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω} {m : Fin 4}
    (hAR : IsPlanarARSol a b c ε X P) (hv : IsPlanarTransformValid m (a, b, c, σSq)) :
    IsPlanarARSol (Papers.arxiv_2402_01563.planarParamTransform m (a, b, c, σSq)).1
      (Papers.arxiv_2402_01563.planarParamTransform m (a, b, c, σSq)).2.1
      (Papers.arxiv_2402_01563.planarParamTransform m (a, b, c, σSq)).2.2.1
      (planarNoiseFlip m a b c ε) (planarFieldFlip m X) P := by
  rw [isPlanarARSol_iff]
  intro i j
  rcases fin4_cases m with rfl | rfl | rfl | rfl
  · exact hAR i j
  · have hc : c ≠ 0 := by simpa using hv
    filter_upwards [hAR (1 - i) (1 - j)] with ω hω
    simp only [planarFieldFlip_one, planarNoiseFlip_one, planarParamTransform_one]
    rw [show -(i - 1) = 1 - i by ring, show -(j - 1) = 1 - j by ring]
    rw [show 1 - i - 1 = -i by ring, show 1 - j - 1 = -j by ring] at hω
    rw [hω]; field_simp; ring
  · have ha : a ≠ 0 := by simpa using hv
    filter_upwards [hAR (1 - i) j] with ω hω
    simp only [planarFieldFlip_two, planarNoiseFlip_two, planarParamTransform_two]
    rw [show -(i - 1) = 1 - i by ring]
    rw [show 1 - i - 1 = -i by ring] at hω
    rw [hω]; field_simp; ring
  · have hb : b ≠ 0 := by simpa using hv
    filter_upwards [hAR i (1 - j)] with ω hω
    simp only [planarFieldFlip_three, planarNoiseFlip_three, planarParamTransform_three]
    rw [show -(j - 1) = 1 - j by ring]
    rw [show 1 - j - 1 = -j by ring] at hω
    rw [hω]; field_simp; ring

/-- For a stationary planar field $X$, negating the first lag coordinate of `planarAutocov`
equals negating the second lag coordinate: $\gamma_X(-h_1, h_2) = \gamma_X(h_1, -h_2)$. -/
theorem IsPlanarStationary.planarAutocov_flip_fst_eq_flip_snd {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω} (hX : IsPlanarStationary X P) (h : ℤ × ℤ) :
    planarAutocov X P (-h.1, h.2) = planarAutocov X P (h.1, -h.2) := by
  have hneg : ((-h.1, h.2) : ℤ × ℤ) = -((h.1, -h.2) : ℤ × ℤ) := by ext <;> simp
  rw [hneg, hX.planarAutocov_neg]

/-- For $m = 0$ or $m = 1$ ($X_{i, j}$ and $X_{-i, -j}$), `planarFieldFlip m X` has the exact same
autocovariance function as $X$. -/
theorem IsPlanarStationary.planarAutocov_planarFieldFlip_zero_or_one
    {Ω : Type*} [MeasurableSpace Ω] {X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω}
    (hX : IsPlanarStationary X P) {m : Fin 4} (hm : m = 0 ∨ m = 1) (h : ℤ × ℤ) :
    planarAutocov (Papers.arxiv_2402_01563.planarFieldFlip m X) P h = planarAutocov X P h := by
  rcases hm with rfl | rfl
  · rfl
  · exact hX.planarAutocov_neg_index h

/-- For $m = 2$ or $m = 3$ ($X_{-i, j}$ and $X_{i, -j}$), the autocovariance function of
`planarFieldFlip m X` is single-coordinate flip-symmetric to that of $X$. -/
theorem planarAutocov_planarFieldFlip_two_or_three {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ × ℤ → Ω → ℝ} {P : Measure Ω} (hX : IsPlanarStationary X P)
    {m : Fin 4} (hm : m = 2 ∨ m = 3) (h : ℤ × ℤ) :
    planarAutocov (planarFieldFlip m X) P h = planarAutocov X P (-h.1, h.2) ∧
      planarAutocov X P (-h.1, h.2) = planarAutocov X P (h.1, -h.2) := by
  have hflip := hX.planarAutocov_flip_fst_eq_flip_snd h
  refine ⟨?_, hflip⟩
  rcases hm with rfl | rfl
  · exact planarAutocov_flip_fst X P h
  · rw [planarFieldFlip_three_eq, planarAutocov_flip_snd, ← hflip]

/-! ### Four-element symmetric parameter class ($c = -a b$) -/

/-- Explicit four-element parameter family in the separable symmetric regime $c = -a b$:
$(a, b, -a b, \sigma^2)$, $(a^{-1}, b^{-1}, -a^{-1} b^{-1}, a^{-2} b^{-2} \sigma^2)$,
$(a^{-1}, b, -a^{-1} b, a^{-2} \sigma^2)$, and $(a, b^{-1}, -a b^{-1}, b^{-2} \sigma^2)$. -/
noncomputable def planarSymParam (m : Fin 4) (a b σSq : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  match m with
  | ⟨0, _⟩ => (a, b, -a * b, σSq)
  | ⟨1, _⟩ => (a⁻¹, b⁻¹, -a⁻¹ * b⁻¹, a⁻¹ ^ 2 * b⁻¹ ^ 2 * σSq)
  | ⟨2, _⟩ => (a⁻¹, b, -a⁻¹ * b, a⁻¹ ^ 2 * σSq)
  | ⟨3, _⟩ => (a, b⁻¹, -a * b⁻¹, b⁻¹ ^ 2 * σSq)

lemma planarSymParam_def (m : Fin 4) (a b σSq : ℝ) :
    planarSymParam m a b σSq =
      match m with
      | ⟨0, _⟩ => (a, b, -a * b, σSq)
      | ⟨1, _⟩ => (a⁻¹, b⁻¹, -a⁻¹ * b⁻¹, a⁻¹ ^ 2 * b⁻¹ ^ 2 * σSq)
      | ⟨2, _⟩ => (a⁻¹, b, -a⁻¹ * b, a⁻¹ ^ 2 * σSq)
      | ⟨3, _⟩ => (a, b⁻¹, -a * b⁻¹, b⁻¹ ^ 2 * σSq) := by rfl

@[simp, grind =]
lemma planarSymParam_zero (a b σSq : ℝ) :
    planarSymParam 0 a b σSq = (a, b, -a * b, σSq) := by rfl

@[simp, grind =]
lemma planarSymParam_one (a b σSq : ℝ) :
    planarSymParam 1 a b σSq = (a⁻¹, b⁻¹, -a⁻¹ * b⁻¹, a⁻¹ ^ 2 * b⁻¹ ^ 2 * σSq) := by rfl

@[simp, grind =]
lemma planarSymParam_two (a b σSq : ℝ) :
    planarSymParam 2 a b σSq = (a⁻¹, b, -a⁻¹ * b, a⁻¹ ^ 2 * σSq) := by rfl

@[simp, grind =]
lemma planarSymParam_three (a b σSq : ℝ) :
    planarSymParam 3 a b σSq = (a, b⁻¹, -a * b⁻¹, b⁻¹ ^ 2 * σSq) := by rfl

/-- When $a \ne 0$ and $b \ne 0$, applying `planarParamTransform m` to $(a, b, -a b, \sigma^2)$
yields `planarSymParam m a b σSq` for every $m \in \{0, 1, 2, 3\}$. -/
theorem planarParamTransform_neg_mul_eq_planarSymParam {a b σSq : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (m : Fin 4) :
    planarParamTransform m (a, b, -a * b, σSq) = planarSymParam m a b σSq := by
  rcases fin4_cases m with rfl | rfl | rfl | rfl
  · rfl
  · simp only [planarParamTransform_one, planarSymParam_one, Prod.mk.injEq]
    refine ⟨by field_simp, by field_simp, by field_simp, by field_simp⟩
  · simp only [planarParamTransform_two, planarSymParam_two, Prod.mk.injEq]
    refine ⟨one_div a, by field_simp, by field_simp, trivial⟩
  · simp only [planarParamTransform_three, planarSymParam_three, Prod.mk.injEq]
    refine ⟨by field_simp, one_div b, by field_simp, trivial⟩

/-- Factorization $D(a, b, -a b) = (1 - a^2)^2 (1 - b^2)^2$ in the symmetric case $c = -a b$. -/
theorem planarDiscriminant_neg_mul (a b : ℝ) :
    planarDiscriminant a b (-a * b) = (1 - a ^ 2) ^ 2 * (1 - b ^ 2) ^ 2 := by
  rw [planarDiscriminant_apply]; ring

private lemma isPlanarTransformValid_neg_mul {a b σSq : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (m : Fin 4) :
    IsPlanarTransformValid m (a, b, -a * b, σSq) := by
  rcases fin4_cases m with rfl | rfl | rfl | rfl <;> simp [ha, hb]

/-- For $a \ne 0$, $b \ne 0$, $|a| \ne 1$, $|b| \ne 1$, and $\sigma^2 > 0$, all four symmetric
parameter quadruples `planarSymParam m a b σSq` belong to `planarParamSet`. -/
theorem mem_planarParamSet_planarSymParam {a b σSq : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (ha1 : |a| ≠ 1) (hb1 : |b| ≠ 1) (hσ : 0 < σSq) (m : Fin 4) :
    planarSymParam m a b σSq ∈ planarParamSet := by
  rw [← planarParamTransform_neg_mul_eq_planarSymParam ha hb m]
  refine mem_planarParamSet_planarParamTransform ⟨?_, hσ⟩ (isPlanarTransformValid_neg_mul ha hb m)
  rw [planarDiscriminant_neg_mul]
  have ha2 : 1 - a ^ 2 ≠ 0 := fun h0 ↦
    ha1 (by rcases sq_eq_one_iff.mp (by linarith : a ^ 2 = 1) with rfl | rfl <;> simp)
  have hb2 : 1 - b ^ 2 ≠ 0 := fun h0 ↦
    hb1 (by rcases sq_eq_one_iff.mp (by linarith : b ^ 2 = 1) with rfl | rfl <;> simp)
  positivity

/-- For $a \ne 0$ and $b \ne 0$, all four symmetric quadruples `planarSymParam m a b σSq`
determine the exact same `planarSpectralDensity`. -/
theorem planarSpectralDensity_planarSymParam_eq {a b σSq : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (m : Fin 4) :
    planarSpectralDensity (planarSymParam m a b σSq).1 (planarSymParam m a b σSq).2.1
        (planarSymParam m a b σSq).2.2.1 (planarSymParam m a b σSq).2.2.2 =
      planarSpectralDensity a b (-a * b) σSq := by
  rw [← planarParamTransform_neg_mul_eq_planarSymParam ha hb m]
  exact planarSpectralDensity_planarParamTransform_of_symmetric (by ring)
    (isPlanarTransformValid_neg_mul ha hb m)

/-- For $a \ne 0$, $b \ne 0$, $|a| \ne 1$, and $|b| \ne 1$, the four parameter quadruples
`planarSymParam m a b σSq` ($m \in \mathrm{Fin}\, 4$) are pairwise distinct. -/
theorem injective_planarSymParam {a b σSq : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (ha1 : |a| ≠ 1) (hb1 : |b| ≠ 1) :
    Function.Injective (fun m : Fin 4 ↦ planarSymParam m a b σSq) := by
  have hainv : a ≠ a⁻¹ := fun h ↦ by
    have hsq : a ^ 2 = 1 := by
      calc a ^ 2 = a * a := sq a
        _ = a * a⁻¹ := by nth_rw 2 [h]
        _ = 1 := mul_inv_cancel₀ ha
    rcases sq_eq_one_iff.mp hsq with rfl | rfl <;> simp at ha1
  have hbinv : b ≠ b⁻¹ := fun h ↦ by
    have hsq : b ^ 2 = 1 := by
      calc b ^ 2 = b * b := sq b
        _ = b * b⁻¹ := by nth_rw 2 [h]
        _ = 1 := mul_inv_cancel₀ hb
    rcases sq_eq_one_iff.mp hsq with rfl | rfl <;> simp at hb1
  intro m₁ m₂ hm
  rcases fin4_cases m₁ with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases m₂ with rfl | rfl | rfl | rfl
  all_goals first | rfl | (
    dsimp only [planarSymParam] at hm
    injection hm with h1 hrest
    injection hrest with h2 _
    first | exact absurd h1 hainv | exact absurd h1.symm hainv |
      exact absurd h2 hbinv | exact absurd h2.symm hbinv)

/-- For $a \ne 0$, $b \ne 0$, $|a| \ne 1$, and $|b| \ne 1$, the four symmetric parameter tuples
have cardinality $4$. -/
theorem card_planarSymParam_eq_four {a b σSq : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (ha1 : |a| ≠ 1) (hb1 : |b| ≠ 1) :
    ({(a, b, -a * b, σSq), (a⁻¹, b⁻¹, -a⁻¹ * b⁻¹, a⁻¹ ^ 2 * b⁻¹ ^ 2 * σSq),
      (a⁻¹, b, -a⁻¹ * b, a⁻¹ ^ 2 * σSq), (a, b⁻¹, -a * b⁻¹, b⁻¹ ^ 2 * σSq)} :
        Finset (ℝ × ℝ × ℝ × ℝ)).card = 4 := by
  have himg :
      Finset.univ.image (fun m : Fin 4 ↦ planarSymParam m a b σSq) =
        {(a, b, -a * b, σSq), (a⁻¹, b⁻¹, -a⁻¹ * b⁻¹, a⁻¹ ^ 2 * b⁻¹ ^ 2 * σSq),
          (a⁻¹, b, -a⁻¹ * b, a⁻¹ ^ 2 * σSq), (a, b⁻¹, -a * b⁻¹, b⁻¹ ^ 2 * σSq)} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨m, rfl⟩
      rcases fin4_cases m with rfl | rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ (injective_planarSymParam ha hb ha1 hb1),
    Finset.card_fin]

/-! ### Seven-sign-case classification, unique causal reparameterization, and $1 + c^2 \gtrless
a^2 + b^2$ dichotomy -/

/-- Linear recovery identity $4 a = f_3 + f_4 - f_1 - f_2$. -/
theorem four_mul_fst_eq_planarFactors (a b c : ℝ) :
    4 * a = planarFactor3 a b c + planarFactor4 a b c -
      planarFactor1 a b c - planarFactor2 a b c := by
  simp only [planarFactor1_apply, planarFactor2_apply, planarFactor3_apply, planarFactor4_apply]
  ring

/-- Linear recovery identity $4 b = f_2 + f_4 - f_1 - f_3$. -/
theorem four_mul_snd_eq_planarFactors (a b c : ℝ) :
    4 * b = planarFactor2 a b c + planarFactor4 a b c -
      planarFactor1 a b c - planarFactor3 a b c := by
  simp only [planarFactor1_apply, planarFactor2_apply, planarFactor3_apply, planarFactor4_apply]
  ring

/-- Linear recovery identity $4 c = f_2 + f_3 - f_1 - f_4$. -/
theorem four_mul_trd_eq_planarFactors (a b c : ℝ) :
    4 * c = planarFactor2 a b c + planarFactor3 a b c -
      planarFactor1 a b c - planarFactor4 a b c := by
  simp only [planarFactor1_apply, planarFactor2_apply, planarFactor3_apply, planarFactor4_apply]
  ring

private lemma num_neg_of_div_pos_of_neg {x y : ℝ} (h : 0 < x / y) (hy : y < 0) : x < 0 := by
  rcases div_pos_iff.mp h with ⟨_, hpos⟩ | ⟨hx, _⟩ <;> linarith

private lemma num_pos_of_div_pos_of_pos {x y : ℝ} (h : 0 < x / y) (hy : 0 < y) : 0 < x := by
  rcases div_pos_iff.mp h with ⟨hx, _⟩ | ⟨_, hneg⟩ <;> linarith

/-- Exact sign-case characterization of causality for $m = 0$ ($T_1$): all four factors
$f_1, f_2, f_3, f_4$ are strictly positive. -/
theorem isPlanarCausalCoeffs_transform_zero_iff (θ : ℝ × ℝ × ℝ × ℝ) :
    (IsPlanarTransformValid 0 θ ∧
        IsPlanarCausalCoeffs (planarParamTransform 0 θ).1
          (planarParamTransform 0 θ).2.1 (planarParamTransform 0 θ).2.2.1) ↔
      0 < planarFactor1 θ.1 θ.2.1 θ.2.2.1 ∧ 0 < planarFactor2 θ.1 θ.2.1 θ.2.2.1 ∧
        0 < planarFactor3 θ.1 θ.2.1 θ.2.2.1 ∧ 0 < planarFactor4 θ.1 θ.2.1 θ.2.2.1 := by
  simp

/-- Exact sign-case characterization of causality for $m = 1$ ($T_2$, $X_{-i, -j}$): either
$f_1 < 0, f_2 > 0, f_3 > 0, f_4 < 0$ (which implies $c > 0$) or
$f_1 > 0, f_2 < 0, f_3 < 0, f_4 > 0$ (which implies $c < 0$). -/
theorem isPlanarCausalCoeffs_transform_one_iff (θ : ℝ × ℝ × ℝ × ℝ) :
    (IsPlanarTransformValid 1 θ ∧
        IsPlanarCausalCoeffs (planarParamTransform 1 θ).1
          (planarParamTransform 1 θ).2.1 (planarParamTransform 1 θ).2.2.1) ↔
      (planarFactor1 θ.1 θ.2.1 θ.2.2.1 < 0 ∧ 0 < planarFactor2 θ.1 θ.2.1 θ.2.2.1 ∧
          0 < planarFactor3 θ.1 θ.2.1 θ.2.2.1 ∧ planarFactor4 θ.1 θ.2.1 θ.2.2.1 < 0 ∧
          0 < θ.2.2.1) ∨
        (0 < planarFactor1 θ.1 θ.2.1 θ.2.2.1 ∧ planarFactor2 θ.1 θ.2.1 θ.2.2.1 < 0 ∧
          planarFactor3 θ.1 θ.2.1 θ.2.2.1 < 0 ∧ 0 < planarFactor4 θ.1 θ.2.1 θ.2.2.1 ∧
          θ.2.2.1 < 0) := by
  rcases θ with ⟨a, b, c, v⟩
  dsimp only
  constructor
  · rintro ⟨hc, hcaus⟩
    have hc' : c ≠ 0 := by simpa using hc
    rcases planarFactors_transform_one (a := a) (b := b) hc' with ⟨hf1, hf2, hf3, hf4⟩
    simp only [planarParamTransform_one, isPlanarCausalCoeffs_iff, hf1, hf2, hf3, hf4] at hcaus
    rcases lt_or_gt_of_ne hc' with hcn | hcp
    · exact Or.inr ⟨by linarith [num_neg_of_div_pos_of_neg hcaus.1 hcn],
        num_neg_of_div_pos_of_neg hcaus.2.1 hcn, num_neg_of_div_pos_of_neg hcaus.2.2.1 hcn,
        by linarith [num_neg_of_div_pos_of_neg hcaus.2.2.2 hcn], hcn⟩
    · exact Or.inl ⟨by linarith [num_pos_of_div_pos_of_pos hcaus.1 hcp],
        num_pos_of_div_pos_of_pos hcaus.2.1 hcp, num_pos_of_div_pos_of_pos hcaus.2.2.1 hcp,
        by linarith [num_pos_of_div_pos_of_pos hcaus.2.2.2 hcp], hcp⟩
  · rintro (⟨h1, h2, h3, h4, hcp⟩ | ⟨h1, h2, h3, h4, hcn⟩)
    · have hc' : c ≠ 0 := ne_of_gt hcp
      rcases planarFactors_transform_one (a := a) (b := b) hc' with ⟨hf1, hf2, hf3, hf4⟩
      refine ⟨by simpa using hc', ?_⟩
      simp only [planarParamTransform_one, isPlanarCausalCoeffs_iff, hf1, hf2, hf3, hf4]
      exact ⟨div_pos (by linarith) hcp, div_pos h2 hcp,
        div_pos h3 hcp, div_pos (by linarith) hcp⟩
    · have hc' : c ≠ 0 := ne_of_lt hcn
      rcases planarFactors_transform_one (a := a) (b := b) hc' with ⟨hf1, hf2, hf3, hf4⟩
      refine ⟨by simpa using hc', ?_⟩
      simp only [planarParamTransform_one, isPlanarCausalCoeffs_iff, hf1, hf2, hf3, hf4]
      exact ⟨div_pos_of_neg_of_neg (by linarith) hcn, div_pos_of_neg_of_neg h2 hcn,
        div_pos_of_neg_of_neg h3 hcn, div_pos_of_neg_of_neg (by linarith) hcn⟩

/-- Exact sign-case characterization of causality for $m = 2$ ($T_3$, $X_{-i, j}$): either
$f_1 < 0, f_2 < 0, f_3 > 0, f_4 > 0$ (which implies $a > 0$) or
$f_1 > 0, f_2 > 0, f_3 < 0, f_4 < 0$ (which implies $a < 0$). -/
theorem isPlanarCausalCoeffs_transform_two_iff (θ : ℝ × ℝ × ℝ × ℝ) :
    (IsPlanarTransformValid 2 θ ∧
        IsPlanarCausalCoeffs (planarParamTransform 2 θ).1
          (planarParamTransform 2 θ).2.1 (planarParamTransform 2 θ).2.2.1) ↔
      (planarFactor1 θ.1 θ.2.1 θ.2.2.1 < 0 ∧ planarFactor2 θ.1 θ.2.1 θ.2.2.1 < 0 ∧
          0 < planarFactor3 θ.1 θ.2.1 θ.2.2.1 ∧ 0 < planarFactor4 θ.1 θ.2.1 θ.2.2.1 ∧
          0 < θ.1) ∨
        (0 < planarFactor1 θ.1 θ.2.1 θ.2.2.1 ∧ 0 < planarFactor2 θ.1 θ.2.1 θ.2.2.1 ∧
          planarFactor3 θ.1 θ.2.1 θ.2.2.1 < 0 ∧ planarFactor4 θ.1 θ.2.1 θ.2.2.1 < 0 ∧
          θ.1 < 0) := by
  rcases θ with ⟨a, b, c, v⟩
  dsimp only
  constructor
  · rintro ⟨ha, hcaus⟩
    have ha' : a ≠ 0 := by simpa using ha
    rcases planarFactors_transform_two (b := b) (c := c) ha' with ⟨hf1, hf2, hf3, hf4⟩
    simp only [planarParamTransform_two, isPlanarCausalCoeffs_iff, hf1, hf2, hf3, hf4] at hcaus
    rcases lt_or_gt_of_ne ha' with han | hap
    · exact Or.inr ⟨by linarith [num_neg_of_div_pos_of_neg hcaus.1 han],
        by linarith [num_neg_of_div_pos_of_neg hcaus.2.1 han],
        num_neg_of_div_pos_of_neg hcaus.2.2.1 han,
        num_neg_of_div_pos_of_neg hcaus.2.2.2 han, han⟩
    · exact Or.inl ⟨by linarith [num_pos_of_div_pos_of_pos hcaus.1 hap],
        by linarith [num_pos_of_div_pos_of_pos hcaus.2.1 hap],
        num_pos_of_div_pos_of_pos hcaus.2.2.1 hap,
        num_pos_of_div_pos_of_pos hcaus.2.2.2 hap, hap⟩
  · rintro (⟨h1, h2, h3, h4, hap⟩ | ⟨h1, h2, h3, h4, han⟩)
    · have ha' : a ≠ 0 := ne_of_gt hap
      rcases planarFactors_transform_two (b := b) (c := c) ha' with ⟨hf1, hf2, hf3, hf4⟩
      refine ⟨by simpa using ha', ?_⟩
      simp only [planarParamTransform_two, isPlanarCausalCoeffs_iff, hf1, hf2, hf3, hf4]
      exact ⟨div_pos (by linarith) hap, div_pos (by linarith) hap,
        div_pos h3 hap, div_pos h4 hap⟩
    · have ha' : a ≠ 0 := ne_of_lt han
      rcases planarFactors_transform_two (b := b) (c := c) ha' with ⟨hf1, hf2, hf3, hf4⟩
      refine ⟨by simpa using ha', ?_⟩
      simp only [planarParamTransform_two, isPlanarCausalCoeffs_iff, hf1, hf2, hf3, hf4]
      exact ⟨div_pos_of_neg_of_neg (by linarith) han, div_pos_of_neg_of_neg (by linarith) han,
        div_pos_of_neg_of_neg h3 han, div_pos_of_neg_of_neg h4 han⟩

/-- Exact sign-case characterization of causality for $m = 3$ ($T_4$, $X_{i, -j}$): either
$f_1 < 0, f_2 > 0, f_3 < 0, f_4 > 0$ (which implies $b > 0$) or
$f_1 > 0, f_2 < 0, f_3 > 0, f_4 < 0$ (which implies $b < 0$). -/
theorem isPlanarCausalCoeffs_transform_three_iff (θ : ℝ × ℝ × ℝ × ℝ) :
    (IsPlanarTransformValid 3 θ ∧
        IsPlanarCausalCoeffs (planarParamTransform 3 θ).1
          (planarParamTransform 3 θ).2.1 (planarParamTransform 3 θ).2.2.1) ↔
      (planarFactor1 θ.1 θ.2.1 θ.2.2.1 < 0 ∧ 0 < planarFactor2 θ.1 θ.2.1 θ.2.2.1 ∧
          planarFactor3 θ.1 θ.2.1 θ.2.2.1 < 0 ∧ 0 < planarFactor4 θ.1 θ.2.1 θ.2.2.1 ∧
          0 < θ.2.1) ∨
        (0 < planarFactor1 θ.1 θ.2.1 θ.2.2.1 ∧ planarFactor2 θ.1 θ.2.1 θ.2.2.1 < 0 ∧
          0 < planarFactor3 θ.1 θ.2.1 θ.2.2.1 ∧ planarFactor4 θ.1 θ.2.1 θ.2.2.1 < 0 ∧
          θ.2.1 < 0) := by
  rcases θ with ⟨a, b, c, v⟩
  dsimp only
  constructor
  · rintro ⟨hb, hcaus⟩
    have hb' : b ≠ 0 := by simpa using hb
    rcases planarFactors_transform_three (a := a) (c := c) hb' with ⟨hf1, hf2, hf3, hf4⟩
    simp only [planarParamTransform_three, isPlanarCausalCoeffs_iff, hf1, hf2, hf3, hf4] at hcaus
    rcases lt_or_gt_of_ne hb' with hbn | hbp
    · exact Or.inr ⟨by linarith [num_neg_of_div_pos_of_neg hcaus.1 hbn],
        num_neg_of_div_pos_of_neg hcaus.2.1 hbn,
        by linarith [num_neg_of_div_pos_of_neg hcaus.2.2.1 hbn],
        num_neg_of_div_pos_of_neg hcaus.2.2.2 hbn, hbn⟩
    · exact Or.inl ⟨by linarith [num_pos_of_div_pos_of_pos hcaus.1 hbp],
        num_pos_of_div_pos_of_pos hcaus.2.1 hbp,
        by linarith [num_pos_of_div_pos_of_pos hcaus.2.2.1 hbp],
        num_pos_of_div_pos_of_pos hcaus.2.2.2 hbp, hbp⟩
  · rintro (⟨h1, h2, h3, h4, hbp⟩ | ⟨h1, h2, h3, h4, hbn⟩)
    · have hb' : b ≠ 0 := ne_of_gt hbp
      rcases planarFactors_transform_three (a := a) (c := c) hb' with ⟨hf1, hf2, hf3, hf4⟩
      refine ⟨by simpa using hb', ?_⟩
      simp only [planarParamTransform_three, isPlanarCausalCoeffs_iff, hf1, hf2, hf3, hf4]
      exact ⟨div_pos (by linarith) hbp, div_pos h2 hbp,
        div_pos (by linarith) hbp, div_pos h4 hbp⟩
    · have hb' : b ≠ 0 := ne_of_lt hbn
      rcases planarFactors_transform_three (a := a) (c := c) hb' with ⟨hf1, hf2, hf3, hf4⟩
      refine ⟨by simpa using hb', ?_⟩
      simp only [planarParamTransform_three, isPlanarCausalCoeffs_iff, hf1, hf2, hf3, hf4]
      exact ⟨div_pos_of_neg_of_neg (by linarith) hbn, div_pos_of_neg_of_neg h2 hbn,
        div_pos_of_neg_of_neg (by linarith) hbn, div_pos_of_neg_of_neg h4 hbn⟩

/-- Exhaustive seven-sign-case classification when $D(a, b, c) > 0$, together with the implied
strict signs of $c$, $a$, and $b$ in the six two-negative cases. -/
theorem planarFactors_seven_sign_cases_of_planarDiscriminant_pos {a b c : ℝ}
    (hD : 0 < planarDiscriminant a b c) :
    (0 < planarFactor1 a b c ∧ 0 < planarFactor2 a b c ∧
        0 < planarFactor3 a b c ∧ 0 < planarFactor4 a b c) ∨
      (planarFactor1 a b c < 0 ∧ 0 < planarFactor2 a b c ∧
        0 < planarFactor3 a b c ∧ planarFactor4 a b c < 0 ∧ 0 < c) ∨
      (0 < planarFactor1 a b c ∧ planarFactor2 a b c < 0 ∧
        planarFactor3 a b c < 0 ∧ 0 < planarFactor4 a b c ∧ c < 0) ∨
      (planarFactor1 a b c < 0 ∧ planarFactor2 a b c < 0 ∧
        0 < planarFactor3 a b c ∧ 0 < planarFactor4 a b c ∧ 0 < a) ∨
      (0 < planarFactor1 a b c ∧ 0 < planarFactor2 a b c ∧
        planarFactor3 a b c < 0 ∧ planarFactor4 a b c < 0 ∧ a < 0) ∨
      (planarFactor1 a b c < 0 ∧ 0 < planarFactor2 a b c ∧
        planarFactor3 a b c < 0 ∧ 0 < planarFactor4 a b c ∧ 0 < b) ∨
      (0 < planarFactor1 a b c ∧ planarFactor2 a b c < 0 ∧
        0 < planarFactor3 a b c ∧ planarFactor4 a b c < 0 ∧ b < 0) := by
  rw [planarDiscriminant_def] at hD
  have hsum := sum_planarFactors a b c
  have h4a := four_mul_fst_eq_planarFactors a b c
  have h4b := four_mul_snd_eq_planarFactors a b c
  have h4c := four_mul_trd_eq_planarFactors a b c
  set f₁ := planarFactor1 a b c
  set f₂ := planarFactor2 a b c
  set f₃ := planarFactor3 a b c
  set f₄ := planarFactor4 a b c
  have hf1 : f₁ ≠ 0 := fun h ↦ by simp [h] at hD
  have hf2 : f₂ ≠ 0 := fun h ↦ by simp [h] at hD
  have hf3 : f₃ ≠ 0 := fun h ↦ by simp [h] at hD
  have hf4 : f₄ ≠ 0 := fun h ↦ by simp [h] at hD
  rcases lt_or_gt_of_ne hf1 with h1n | h1p <;>
    rcases lt_or_gt_of_ne hf2 with h2n | h2p <;>
    rcases lt_or_gt_of_ne hf3 with h3n | h3p <;>
    rcases lt_or_gt_of_ne hf4 with h4n | h4p
  · exfalso; linarith
  · exfalso
    have := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h1n h2n) h3n) h4p
    linarith
  · exfalso
    have := mul_neg_of_pos_of_neg (mul_pos (mul_pos_of_neg_of_neg h1n h2n) h3p) h4n
    linarith
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1n, h2n, h3p, h4p, by linarith⟩)))
  · exfalso
    have := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos h1n h2p) h3n) h4n
    linarith
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1n, h2p, h3n, h4p, by linarith⟩)))))
  · exact Or.inr (Or.inl ⟨h1n, h2p, h3p, h4n, by linarith⟩)
  · exfalso
    have := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h1n h2p) h3p) h4p
    linarith
  · exfalso
    have := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h1p h2n) h3n) h4n
    linarith
  · exact Or.inr (Or.inr (Or.inl ⟨h1p, h2n, h3n, h4p, by linarith⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1p, h2n, h3p, h4n, by linarith⟩)))))
  · exfalso
    have := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1p h2n) h3p) h4p
    linarith
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1p, h2p, h3n, h4n, by linarith⟩))))
  · exfalso
    have := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos h1p h2p) h3n) h4p
    linarith
  · exfalso
    have := mul_neg_of_pos_of_neg (mul_pos (mul_pos h1p h2p) h3p) h4n
    linarith
  · exact Or.inl ⟨h1p, h2p, h3p, h4p⟩

/-- Whenever $D(a, b, c) > 0$, exactly one of the four reparameterizations
`planarParamTransform m θ` ($m \in \mathrm{Fin}\, 4$) is well-defined and satisfies the
four-factor causality conditions `IsPlanarCausalCoeffs`. -/
theorem existsUnique_causal_planarParamTransform {θ : ℝ × ℝ × ℝ × ℝ}
    (hD : 0 < planarDiscriminant θ.1 θ.2.1 θ.2.2.1) :
    ∃! m : Fin 4,
      IsPlanarTransformValid m θ ∧
        IsPlanarCausalCoeffs (planarParamTransform m θ).1
          (planarParamTransform m θ).2.1 (planarParamTransform m θ).2.2.1 := by
  have hex : ∃ m : Fin 4,
      IsPlanarTransformValid m θ ∧
        IsPlanarCausalCoeffs (planarParamTransform m θ).1
          (planarParamTransform m θ).2.1 (planarParamTransform m θ).2.2.1 := by
    rcases planarFactors_seven_sign_cases_of_planarDiscriminant_pos hD with
      h0 | h1a | h1b | h2a | h2b | h3a | h3b
    · exact ⟨0, (isPlanarCausalCoeffs_transform_zero_iff θ).mpr h0⟩
    · exact ⟨1, (isPlanarCausalCoeffs_transform_one_iff θ).mpr (Or.inl h1a)⟩
    · exact ⟨1, (isPlanarCausalCoeffs_transform_one_iff θ).mpr (Or.inr h1b)⟩
    · exact ⟨2, (isPlanarCausalCoeffs_transform_two_iff θ).mpr (Or.inl h2a)⟩
    · exact ⟨2, (isPlanarCausalCoeffs_transform_two_iff θ).mpr (Or.inr h2b)⟩
    · exact ⟨3, (isPlanarCausalCoeffs_transform_three_iff θ).mpr (Or.inl h3a)⟩
    · exact ⟨3, (isPlanarCausalCoeffs_transform_three_iff θ).mpr (Or.inr h3b)⟩
  rcases hex with ⟨m, hm⟩
  refine ⟨m, hm, fun n hn ↦ ?_⟩
  rcases fin4_cases n with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases m with rfl | rfl | rfl | rfl
  all_goals first | rfl | (
    exfalso
    try rw [isPlanarCausalCoeffs_transform_zero_iff] at hm
    try rw [isPlanarCausalCoeffs_transform_one_iff] at hm
    try rw [isPlanarCausalCoeffs_transform_two_iff] at hm
    try rw [isPlanarCausalCoeffs_transform_three_iff] at hm
    try rw [isPlanarCausalCoeffs_transform_zero_iff] at hn
    try rw [isPlanarCausalCoeffs_transform_one_iff] at hn
    try rw [isPlanarCausalCoeffs_transform_two_iff] at hn
    try rw [isPlanarCausalCoeffs_transform_three_iff] at hn
    (try (rcases hm with hm | hm)) <;> (try (rcases hn with hn | hn)) <;> linarith)

/-- Quadratic-factor identity $1 + c^2 - a^2 - b^2 = (f_1 f_4 + f_2 f_3) / 2$. -/
theorem one_add_sq_sub_sq_sub_sq_eq_planarFactors (a b c : ℝ) :
    1 + c ^ 2 - a ^ 2 - b ^ 2 =
      (planarFactor1 a b c * planarFactor4 a b c +
        planarFactor2 a b c * planarFactor3 a b c) / 2 := by
  simp only [planarFactor1_apply, planarFactor2_apply, planarFactor3_apply, planarFactor4_apply]
  ring

/-- When $D(a, b, c) > 0$, equality $a^2 + b^2 = 1 + c^2$ cannot occur. -/
theorem sq_add_sq_ne_one_add_sq_of_planarDiscriminant_pos {a b c : ℝ}
    (hD : 0 < planarDiscriminant a b c) : a ^ 2 + b ^ 2 ≠ 1 + c ^ 2 := by
  intro heq
  have hsym := sq_sub_four_mul_sq_eq_planarDiscriminant_sym a b c
  have hzero : 1 + c ^ 2 - a ^ 2 - b ^ 2 = 0 := by linarith
  rw [hzero] at hsym
  nlinarith [sq_nonneg (a * b + c)]

/-- When $D(a, b, c) > 0$, the inequality $a^2 + b^2 < 1 + c^2$ holds if and only if $(a, b, c)$
belongs to one of the three sign regimes corresponding to $m = 0$ or $m = 1$:
$(+, +, +, +)$, $(-, +, +, -)$ with $c > 0$, or $(+, -, -, +)$ with $c < 0$. -/
theorem sq_add_sq_lt_one_add_sq_iff_three_sign_cases {a b c : ℝ}
    (hD : 0 < planarDiscriminant a b c) :
    a ^ 2 + b ^ 2 < 1 + c ^ 2 ↔
      (0 < planarFactor1 a b c ∧ 0 < planarFactor2 a b c ∧
          0 < planarFactor3 a b c ∧ 0 < planarFactor4 a b c) ∨
        (planarFactor1 a b c < 0 ∧ 0 < planarFactor2 a b c ∧
          0 < planarFactor3 a b c ∧ planarFactor4 a b c < 0 ∧ 0 < c) ∨
        (0 < planarFactor1 a b c ∧ planarFactor2 a b c < 0 ∧
          planarFactor3 a b c < 0 ∧ 0 < planarFactor4 a b c ∧ c < 0) := by
  have hquad := one_add_sq_sub_sq_sub_sq_eq_planarFactors a b c
  constructor
  · intro hlt
    rcases planarFactors_seven_sign_cases_of_planarDiscriminant_pos hD with
      h0 | h1a | h1b | ⟨h1, h2, h3, h4, _⟩ | ⟨h1, h2, h3, h4, _⟩ |
        ⟨h1, h2, h3, h4, _⟩ | ⟨h1, h2, h3, h4, _⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1a)
    · exact Or.inr (Or.inr h1b)
    · exfalso; nlinarith [mul_neg_of_neg_of_pos h1 h4, mul_neg_of_neg_of_pos h2 h3]
    · exfalso; nlinarith [mul_neg_of_pos_of_neg h1 h4, mul_neg_of_pos_of_neg h2 h3]
    · exfalso; nlinarith [mul_neg_of_neg_of_pos h1 h4, mul_neg_of_pos_of_neg h2 h3]
    · exfalso; nlinarith [mul_neg_of_pos_of_neg h1 h4, mul_neg_of_neg_of_pos h2 h3]
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, _⟩ | ⟨h1, h2, h3, h4, _⟩)
    · nlinarith [mul_pos h1 h4, mul_pos h2 h3]
    · nlinarith [mul_pos_of_neg_of_neg h1 h4, mul_pos h2 h3]
    · nlinarith [mul_pos h1 h4, mul_pos_of_neg_of_neg h2 h3]

/-- For the causal reflection index $m$ of $\theta = (a, b, c, v)$ with $D(a, b, c) > 0$,
$a^2 + b^2 < 1 + c^2$ holds if and only if $m = 0$ or $m = 1$. -/
theorem sq_add_sq_lt_one_add_sq_iff_zero_or_one {θ : ℝ × ℝ × ℝ × ℝ} {m : Fin 4}
    (hD : 0 < planarDiscriminant θ.1 θ.2.1 θ.2.2.1)
    (hm : IsPlanarTransformValid m θ ∧
      IsPlanarCausalCoeffs (planarParamTransform m θ).1
        (planarParamTransform m θ).2.1 (planarParamTransform m θ).2.2.1) :
    θ.1 ^ 2 + θ.2.1 ^ 2 < 1 + θ.2.2.1 ^ 2 ↔ m = 0 ∨ m = 1 := by
  rw [sq_add_sq_lt_one_add_sq_iff_three_sign_cases hD]
  constructor
  · intro hcases
    have hm' : ∃ m' : Fin 4, (m' = 0 ∨ m' = 1) ∧
        IsPlanarTransformValid m' θ ∧
        IsPlanarCausalCoeffs (planarParamTransform m' θ).1
          (planarParamTransform m' θ).2.1 (planarParamTransform m' θ).2.2.1 := by
      rcases hcases with h0 | h1a | h1b
      · exact ⟨0, Or.inl rfl, (isPlanarCausalCoeffs_transform_zero_iff θ).mpr h0⟩
      · exact ⟨1, Or.inr rfl, (isPlanarCausalCoeffs_transform_one_iff θ).mpr (Or.inl h1a)⟩
      · exact ⟨1, Or.inr rfl, (isPlanarCausalCoeffs_transform_one_iff θ).mpr (Or.inr h1b)⟩
    rcases hm' with ⟨m', hm01, hm'_caus⟩
    have heq := (existsUnique_causal_planarParamTransform hD).unique hm hm'_caus
    rwa [heq]
  · rintro (rfl | rfl)
    · exact Or.inl ((isPlanarCausalCoeffs_transform_zero_iff θ).mp hm)
    · rcases (isPlanarCausalCoeffs_transform_one_iff θ).mp hm with h1a | h1b
      · exact Or.inr (Or.inl h1a)
      · exact Or.inr (Or.inr h1b)

/-- For the causal reflection index $m$ of $\theta = (a, b, c, v)$ with $D(a, b, c) > 0$,
$1 + c^2 < a^2 + b^2$ holds if and only if $m = 2$ or $m = 3$. -/
theorem one_add_sq_lt_sq_add_sq_iff_two_or_three {θ : ℝ × ℝ × ℝ × ℝ} {m : Fin 4}
    (hD : 0 < planarDiscriminant θ.1 θ.2.1 θ.2.2.1)
    (hm : IsPlanarTransformValid m θ ∧
      IsPlanarCausalCoeffs (planarParamTransform m θ).1
        (planarParamTransform m θ).2.1 (planarParamTransform m θ).2.2.1) :
    1 + θ.2.2.1 ^ 2 < θ.1 ^ 2 + θ.2.1 ^ 2 ↔ m = 2 ∨ m = 3 := by
  have hne := sq_add_sq_ne_one_add_sq_of_planarDiscriminant_pos hD
  have hlt_iff := sq_add_sq_lt_one_add_sq_iff_zero_or_one hD hm
  have hm_dichot : ¬ (m = 0 ∨ m = 1) ↔ m = 2 ∨ m = 3 := by
    rcases fin4_cases m with rfl | rfl | rfl | rfl <;> decide
  rw [← hm_dichot, ← hlt_iff]
  constructor
  · intro hgt hlt; linarith
  · intro hnot
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hlt hnot
    · exact hgt

end Papers.arxiv_2402_01563
