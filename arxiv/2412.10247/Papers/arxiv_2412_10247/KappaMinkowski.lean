module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. S. Basilio, V. G. Kupriyanov, M. A.
   Kurkov, "Charged Particle in Lie-Poisson Electrodynamics", arXiv:2412.10247 (v1),
   https://arxiv.org/abs/2412.10247. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10247.MinkowskiPoisson
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `κ`-Minkowski Lie-Poisson Electrodynamics and Gauge-Invariant Coordinates

Formalization of `arXiv:2412.10247v1`, Section 2c (with the coordinate gauge-invariance PDE
instantiated from Section 2d):

- The 4-dimensional `κ`-Minkowski Lie-algebra structure constants
  `C^{μν}_σ = κ (δ^μ_0 δ^ν_σ - δ^ν_0 δ^μ_σ)` and Poisson bivector `Θ^{μν}(x)` (Eq. (2.27)).
- Explicit `4 × 4` matrices `γ(p)`, its inverse `γ̄(p)`, `ρ(p)`, and `ρ̄(p)` (Eqs. (2.28),
  (2.29), (2.31)), together with proofs of the first and second master equations and the `κ = 0`
  commutative limit.
- The one-parameter family of `κ`-Minkowski gauge-invariant momenta
  `π_μ(p, A) = (ω ρ^ν_μ(A) + (1 - ω) ρ^ν_μ(p))(p_ν - A_ν)` (Eq. `\eqref{pikappa}`) and its
  gauge-invariance PDE `\eqref{mepi1}` for all `ω ∈ ℝ`.
- The explicit gauge-invariant coordinate matrix `Δ^μ_ν(p) = ρ̄^μ_α(p) γ̄^α_ν(p)` and coordinates
  `ξ^μ(x, A(x)) = Δ^μ_ν(A(x)) x^ν`, proving the repaired gauge-invariance PDE, vanishing
  infinitesimal gauge variation, and an explicit counterexample showing that the plus-sign
  form of Eq. (2.35) fails whenever `κ ≠ 0`.

## Main declarations

- `Papers.arxiv_2412_10247.kappaStructureConstants`
- `Papers.arxiv_2412_10247.kappaGamma`
- `Papers.arxiv_2412_10247.kappaGammaInv`
- `Papers.arxiv_2412_10247.kappaGamma_firstMasterEq`
- `Papers.arxiv_2412_10247.kappaRho`
- `Papers.arxiv_2412_10247.kappaRhoInv`
- `Papers.arxiv_2412_10247.SatisfiesSecondMasterEq`
- `Papers.arxiv_2412_10247.kappaRho_secondMasterEq`
- `Papers.arxiv_2412_10247.kappaMomentum`
- `Papers.arxiv_2412_10247.kappaMomentum_gauge_pde`
- `Papers.arxiv_2412_10247.kappaDelta`
- `Papers.arxiv_2412_10247.kappaDelta_repaired_pde`
- `Papers.arxiv_2412_10247.kappaGaugeInvCoord`
- `Papers.arxiv_2412_10247.kappaGaugeInvCoord_gauge_invariant`
- `Papers.arxiv_2412_10247.kappa_eq235_sign_counterexample`

## Source correspondence

- `MQ_01d++.tex`:
  - Eq. `\eqref{secondmaster}` (line 645): second master equation for `(γ, ρ)`.
  - Eq. `\eqref{mepi1}` (line 685): gauge-invariance PDE for `π_μ(p, A)`.
  - Eqs. (2.27)–(2.31), `\eqref{pikappa}` (lines 775–819): `κ`-Minkowski structure constants,
    matrices `γ(p)`, `γ̄(p)`, `ρ(p)`, and one-parameter gauge-invariant momentum `π_μ(p, A)`.
  - Eqs. `\eqref{invcoord}`–`\eqref{DeltaSol}` (lines 830–845): gauge-invariant coordinates
    `ξ^μ(x, A(x)) = Δ^μ_ν(A(x)) x^ν` and `Δ^μ_ν(p) = ρ̄^μ_α(p) γ̄^α_ν(p)`.

## Formalization Notes

- In Eq. (2.35) (line 839 of `MQ_01d++.tex`, `arXiv:2412.10247v1`), the gauge-invariance PDE
  for `Δ^μ_ν(p)` is printed with a `+` sign on `C^{αβ}_ν Δ^mu_α(p)`; the exact PDE satisfied
  by `Δ^μ_ν = ρ̄^μ_α γ̄^α_ν` is `-C^{αβ}_ν Δ^μ_α(p) + γ^β_α(p) ∂^α_p Δ^μ_ν(p) = 0`, proved in
  `kappaDelta_repaired_pde` and disproved in its plus-sign form by
  `kappa_eq235_sign_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2412_10247

/-! ### Differentiability helpers on `Fin 4 → ℝ` -/

private lemma partialCoord_const_mul_proj (μ ν : Fin 4) (c : ℝ) (p : Fin 4 → ℝ) :
    partialCoord μ (fun q : Fin 4 → ℝ ↦ c * q ν) p = if ν = μ then c else 0 := by
  let L : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) ν
  have hfn : (fun q : Fin 4 → ℝ ↦ c * q ν) = ⇑L := by
    ext q
    simp [L]
  rw [partialCoord_def, hfn, L.fderiv]
  simp [L, Pi.single_apply]

private lemma hasFDerivAt_exp_zero (a : ℝ) (p : Fin 4 → ℝ) :
    HasFDerivAt (fun q : Fin 4 → ℝ ↦ Real.exp (a * q 0))
      (Real.exp (a * p 0) •
        (a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0)) p := by
  let L : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0
  have hlin : HasFDerivAt (fun q : Fin 4 → ℝ ↦ a * q 0) L p := by
    have hfn : (fun q : Fin 4 → ℝ ↦ a * q 0) = ⇑L := by
      ext q
      simp [L]
    rw [hfn]
    exact L.hasFDerivAt
  simpa [Function.comp_def] using (Real.hasDerivAt_exp (a * p 0)).comp_hasFDerivAt p hlin

private lemma partialCoord_const_mul_exp_zero (μ : Fin 4) (c a : ℝ) (p : Fin 4 → ℝ) :
    partialCoord μ (fun q : Fin 4 → ℝ ↦ c * Real.exp (a * q 0)) p =
      if μ = 0 then c * a * Real.exp (a * p 0) else 0 := by
  have hmul := (hasFDerivAt_exp_zero a p).const_mul c
  rw [partialCoord_def, hmul.fderiv]
  by_cases hμ : μ = 0
  · subst hμ
    simp
    ring
  · simp [Ne.symm hμ, hμ]

/-! ### `κ`-Minkowski Lie-algebra structure constants -/

/-- `κ`-Minkowski Lie-algebra structure constants on 4-dimensional Minkowski spacetime
(Eq. (2.27)): `C^{μν}_σ = κ (δ^μ_0 δ^ν_σ - δ^ν_0 δ^μ_σ)`. -/
def kappaStructureConstants (κ : ℝ) : LieStructureConstants 4 where
  c μ ν σ :=
    κ * ((if μ = 0 then 1 else 0) * (if ν = σ then 1 else 0) -
         (if ν = 0 then 1 else 0) * (if μ = σ then 1 else 0))
  antisymm μ ν σ := by ring
  jacobi μ ν ρ lam := by
    fin_cases μ <;> fin_cases ν <;> fin_cases ρ <;>
      simp [Fin.sum_univ_four]

@[simp]
theorem kappaStructureConstants_c (κ : ℝ) (μ ν σ : Fin 4) :
    (kappaStructureConstants κ).c μ ν σ =
      κ * ((if μ = 0 then 1 else 0) * (if ν = σ then 1 else 0) -
           (if ν = 0 then 1 else 0) * (if μ = σ then 1 else 0)) := rfl

/-- The `κ`-Minkowski Poisson bivector `Θ^{μν}(x) = κ (δ^μ_0 x^ν - δ^ν_0 x^μ)` (Eq. (2.27)). -/
theorem kappaStructureConstants_poissonBivector (κ : ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    (kappaStructureConstants κ).poissonBivector x μ ν =
      κ * ((if μ = 0 then 1 else 0) * x ν - (if ν = 0 then 1 else 0) * x μ) := by
  rw [LieStructureConstants.poissonBivector_def]
  simp only [kappaStructureConstants_c, Fin.sum_univ_four]
  fin_cases μ <;> fin_cases ν <;> simp

@[simp]
theorem kappaStructureConstants_zero :
    kappaStructureConstants 0 = LieStructureConstants.zero 4 := by
  ext μ ν σ
  simp

/-! ### `κ`-Minkowski matrices `γ`, `γ̄`, `ρ`, and `ρ̄` -/

/-- The `4 × 4` `κ`-Minkowski deformation matrix `γ^μ_ν(p)` (Eq. (2.28)). -/
def kappaGamma (κ : ℝ) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν ↦ if μ = ν then 1 else if μ = 0 then -κ * p ν else 0

@[simp]
theorem kappaGamma_apply (κ : ℝ) (p : Fin 4 → ℝ) (μ ν : Fin 4) :
    kappaGamma κ p μ ν = if μ = ν then 1 else if μ = 0 then -κ * p ν else 0 := rfl

@[simp]
theorem kappaGamma_zero (p : Fin 4 → ℝ) :
    kappaGamma 0 p = 1 := by
  ext μ ν
  by_cases h : μ = ν
  · subst h
    simp
  · simp [h]

/-- Inverse `4 × 4` matrix `γ̄^μ_ν(p)` of `kappaGamma κ p` (Eq. (2.29)). -/
def kappaGammaInv (κ : ℝ) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν ↦ if μ = ν then 1 else if μ = 0 then κ * p ν else 0

@[simp]
theorem kappaGammaInv_apply (κ : ℝ) (p : Fin 4 → ℝ) (μ ν : Fin 4) :
    kappaGammaInv κ p μ ν = if μ = ν then 1 else if μ = 0 then κ * p ν else 0 := rfl

@[simp]
theorem kappaGammaInv_zero (p : Fin 4 → ℝ) :
    kappaGammaInv 0 p = 1 := by
  ext μ ν
  by_cases h : μ = ν
  · subst h
    simp
  · simp [h]

theorem kappaGamma_mul_inv (κ : ℝ) (p : Fin 4 → ℝ) :
    kappaGamma κ p * kappaGammaInv κ p = 1 := by
  ext μ ν
  simp only [Matrix.mul_apply, Fin.sum_univ_four, kappaGamma_apply, kappaGammaInv_apply,
    Matrix.one_apply]
  fin_cases μ <;> fin_cases ν <;> simp

theorem kappaGammaInv_mul (κ : ℝ) (p : Fin 4 → ℝ) :
    kappaGammaInv κ p * kappaGamma κ p = 1 := by
  ext μ ν
  simp only [Matrix.mul_apply, Fin.sum_univ_four, kappaGamma_apply, kappaGammaInv_apply,
    Matrix.one_apply]
  fin_cases μ <;> fin_cases ν <;> simp

/-- `kappaGamma κ` satisfies the first master equation `\eqref{firstmaster}` with
`kappaStructureConstants κ`. -/
theorem kappaGamma_firstMasterEq (κ : ℝ) :
    SatisfiesFirstMasterEq (kappaStructureConstants κ) (kappaGamma κ) := by
  intro p ν ξ lam
  have hpart : ∀ (μ a b : Fin 4),
      partialCoord μ (fun q ↦ kappaGamma κ q a b) p =
        if a = b then 0 else if a = 0 then (if b = μ then -κ else 0) else 0 := by
    intro μ a b
    by_cases hab : a = b
    · subst hab
      simp
    · by_cases ha0 : a = 0
      · subst ha0
        have heq : (fun q : Fin 4 → ℝ ↦ kappaGamma κ q 0 b) = fun q ↦ -κ * q b := by
          ext q
          simp [hab]
        rw [heq, partialCoord_const_mul_proj]
        simp [hab]
      · have heq : (fun q : Fin 4 → ℝ ↦ kappaGamma κ q a b) = fun _ ↦ 0 := by
          ext q
          simp [hab, ha0]
        rw [heq, partialCoord_const]
        simp [hab, ha0]
  simp only [hpart]
  simp only [Fin.sum_univ_four, kappaGamma_apply, kappaStructureConstants_c]
  fin_cases ν <;> fin_cases ξ <;> fin_cases lam <;> simp

/-- The `4 × 4` `κ`-Minkowski matrix `ρ^μ_ν(p) = diag(1, e^{κ p_0}, e^{κ p_0}, e^{κ p_0})`
(Eq. (2.31)). -/
noncomputable def kappaRho (κ : ℝ) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal fun μ ↦ if μ = 0 then 1 else Real.exp (κ * p 0)

@[simp]
theorem kappaRho_apply (κ : ℝ) (p : Fin 4 → ℝ) (μ ν : Fin 4) :
    kappaRho κ p μ ν =
      if μ = ν then (if μ = 0 then 1 else Real.exp (κ * p 0)) else 0 := by
  simp [kappaRho, Matrix.diagonal_apply]

@[simp]
theorem kappaRho_zero (p : Fin 4 → ℝ) :
    kappaRho 0 p = 1 := by
  ext μ ν
  by_cases h : μ = ν
  · subst h
    simp
  · simp [h]

/-- Inverse `4 × 4` matrix `ρ̄^μ_ν(p) = diag(1, e^{-κ p_0}, e^{-κ p_0}, e^{-κ p_0})` of
`kappaRho κ p`. -/
noncomputable def kappaRhoInv (κ : ℝ) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal fun μ ↦ if μ = 0 then 1 else Real.exp (-κ * p 0)

@[simp]
theorem kappaRhoInv_apply (κ : ℝ) (p : Fin 4 → ℝ) (μ ν : Fin 4) :
    kappaRhoInv κ p μ ν =
      if μ = ν then (if μ = 0 then 1 else Real.exp (-κ * p 0)) else 0 := by
  simp [kappaRhoInv, Matrix.diagonal_apply]

@[simp]
theorem kappaRhoInv_zero (p : Fin 4 → ℝ) :
    kappaRhoInv 0 p = 1 := by
  ext μ ν
  by_cases h : μ = ν
  · subst h
    simp
  · simp [h]

theorem kappaRho_mul_inv (κ : ℝ) (p : Fin 4 → ℝ) :
    kappaRho κ p * kappaRhoInv κ p = 1 := by
  ext μ ν
  simp only [Matrix.mul_apply, Fin.sum_univ_four, kappaRho_apply, kappaRhoInv_apply,
    Matrix.one_apply]
  fin_cases μ <;> fin_cases ν <;> simp [← Real.exp_add]

theorem kappaRhoInv_mul (κ : ℝ) (p : Fin 4 → ℝ) :
    kappaRhoInv κ p * kappaRho κ p = 1 := by
  ext μ ν
  simp only [Matrix.mul_apply, Fin.sum_univ_four, kappaRho_apply, kappaRhoInv_apply,
    Matrix.one_apply]
  fin_cases μ <;> fin_cases ν <;> simp [← Real.exp_add]

/-- `kappaRho κ` satisfies the second master equation `\eqref{secondmaster}` relative to
`kappaGamma κ`. -/
theorem kappaRho_secondMasterEq (κ : ℝ) :
    SatisfiesSecondMasterEq (kappaGamma κ) (kappaRho κ) := by
  intro p ν μ alpha
  have hrho : ∀ (σ a b : Fin 4),
      partialCoord σ (fun q ↦ kappaRho κ q a b) p =
        if a = b then
          (if a = 0 then 0 else if σ = 0 then κ * Real.exp (κ * p 0) else 0)
        else 0 := by
    intro σ a b
    by_cases hab : a = b
    · subst hab
      by_cases ha0 : a = 0
      · subst ha0
        simp
      · have heq : (fun q : Fin 4 → ℝ ↦ kappaRho κ q a a) =
            fun q ↦ 1 * Real.exp (κ * q 0) := by
          ext q
          simp [ha0]
        rw [heq, partialCoord_const_mul_exp_zero]
        simp [ha0]
    · have heq : (fun q : Fin 4 → ℝ ↦ kappaRho κ q a b) = fun _ ↦ 0 := by
        ext q
        simp [hab]
      rw [heq, partialCoord_const]
      simp [hab]
  have hgam : ∀ (a b : Fin 4),
      partialCoord μ (fun q ↦ kappaGamma κ q a b) p =
        if a = b then 0 else if a = 0 then (if b = μ then -κ else 0) else 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab
      simp
    · by_cases ha0 : a = 0
      · subst ha0
        have heq : (fun q : Fin 4 → ℝ ↦ kappaGamma κ q 0 b) = fun q ↦ -κ * q b := by
          ext q
          simp [hab]
        rw [heq, partialCoord_const_mul_proj]
        simp [hab]
      · have heq : (fun q : Fin 4 → ℝ ↦ kappaGamma κ q a b) = fun _ ↦ 0 := by
          ext q
          simp [hab, ha0]
        rw [heq, partialCoord_const]
        simp [hab, ha0]
  simp only [hrho, hgam]
  simp only [Fin.sum_univ_four, kappaGamma_apply, kappaRho_apply]
  fin_cases ν <;> fin_cases μ <;> fin_cases alpha <;> simp <;> ring

/-! ### One-parameter `κ`-Minkowski gauge-invariant momentum -/

/-- One-parameter family of `κ`-Minkowski gauge-invariant momenta (Eq. `\eqref{pikappa}`):
`π_μ(p, A) = ∑_ν (ω ρ^ν_μ(A) + (1 - ω) ρ^ν_μ(p))(p_ν - A_ν)`. -/
noncomputable def kappaMomentum (κ ω : ℝ) (p A : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  ∑ ν : Fin 4, (ω * kappaRho κ A ν μ + (1 - ω) * kappaRho κ p ν μ) * (p ν - A ν)

theorem kappaMomentum_zero_idx (κ ω : ℝ) (p A : Fin 4 → ℝ) :
    kappaMomentum κ ω p A 0 = p 0 - A 0 := by
  simp only [kappaMomentum, Fin.sum_univ_four, kappaRho_apply]
  norm_num

theorem kappaMomentum_spatial (κ ω : ℝ) (p A : Fin 4 → ℝ) {μ : Fin 4} (hμ : μ ≠ 0) :
    kappaMomentum κ ω p A μ =
      (ω * Real.exp (κ * A 0) + (1 - ω) * Real.exp (κ * p 0)) * (p μ - A μ) := by
  simp only [kappaMomentum, Fin.sum_univ_four, kappaRho_apply]
  fin_cases μ
  · exact False.elim (hμ rfl)
  · simp
  · simp
  · simp

@[simp]
theorem kappaMomentum_zero (ω : ℝ) (p A : Fin 4 → ℝ) (μ : Fin 4) :
    kappaMomentum 0 ω p A μ = commMomentum (fun _ ↦ A) 0 p μ := by
  simp only [kappaMomentum, kappaRho_zero, Matrix.one_apply, commMomentum_apply, Fin.sum_univ_four]
  fin_cases μ <;> simp

private lemma partialCoord_kappaMomentum_A (κ ω : ℝ) (p A : Fin 4 → ℝ)
    (σ μ : Fin 4) :
    partialCoord σ (fun B ↦ kappaMomentum κ ω p B μ) A =
      if μ = 0 then
        (if σ = 0 then -1 else 0)
      else
        (if σ = 0 then ω * κ * Real.exp (κ * A 0) * (p μ - A μ) else 0) -
        (if μ = σ then ω * Real.exp (κ * A 0) + (1 - ω) * Real.exp (κ * p 0) else 0) := by
  by_cases hμ : μ = 0
  · subst hμ
    have heq : (fun B : Fin 4 → ℝ ↦ kappaMomentum κ ω p B 0) =
        fun B ↦ p 0 + (-1 : ℝ) * B 0 := by
      ext B
      rw [kappaMomentum_zero_idx]
      ring
    rw [heq, partialCoord_add σ (differentiableAt_const _)
      ((hasFDerivAt_const_mul_proj 0 (-1) A).differentiableAt),
      partialCoord_const, zero_add, partialCoord_const_mul_proj]
    fin_cases σ <;> simp
  · let f : (Fin 4 → ℝ) → ℝ := fun B ↦ ω * Real.exp (κ * B 0) + (1 - ω) * Real.exp (κ * p 0)
    let g : (Fin 4 → ℝ) → ℝ := fun B ↦ p μ - B μ
    have heq : (fun B : Fin 4 → ℝ ↦ kappaMomentum κ ω p B μ) = f * g := by
      ext B
      exact kappaMomentum_spatial κ ω p B hμ
    have hf1 : HasFDerivAt f
        (ω • (Real.exp (κ * A 0) •
          (κ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0))) A :=
      ((hasFDerivAt_exp_zero κ A).const_mul ω).add_const ((1 - ω) * Real.exp (κ * p 0))
    have hf2 : HasFDerivAt g
        (-(1 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) μ) A := by
      have hsub : g = fun B ↦ p μ + ((-1 : ℝ) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) μ) B := by
        ext B
        simp [g, sub_eq_add_neg]
      rw [hsub]
      exact (ContinuousLinearMap.hasFDerivAt _).const_add (p μ)
    rw [heq, partialCoord_def, (hf1.mul hf2).fderiv]
    simp only [f, g, hμ, ↓reduceIte, add_apply, smul_apply,
      ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul]
    fin_cases μ
    · exact False.elim (hμ rfl)
    · fin_cases σ <;> simp; ring
    · fin_cases σ <;> simp; ring
    · fin_cases σ <;> simp; ring
where
  hasFDerivAt_const_mul_proj (ν : Fin 4) (c : ℝ) (q : Fin 4 → ℝ) :
      HasFDerivAt (fun x : Fin 4 → ℝ ↦ c * x ν)
        (c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) ν) q := by
    have hfn : (fun x : Fin 4 → ℝ ↦ c * x ν) =
        ⇑(c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) ν) := by
      ext x
      simp
    rw [hfn]
    exact ContinuousLinearMap.hasFDerivAt _

private lemma partialCoord_kappaMomentum_p (κ ω : ℝ) (p A : Fin 4 → ℝ)
    (σ μ : Fin 4) :
    partialCoord σ (fun q ↦ kappaMomentum κ ω q A μ) p =
      if μ = 0 then
        (if σ = 0 then 1 else 0)
      else
        (if σ = 0 then (1 - ω) * κ * Real.exp (κ * p 0) * (p μ - A μ) else 0) +
        (if μ = σ then ω * Real.exp (κ * A 0) + (1 - ω) * Real.exp (κ * p 0) else 0) := by
  by_cases hμ : μ = 0
  · subst hμ
    have heq : (fun q : Fin 4 → ℝ ↦ kappaMomentum κ ω q A 0) =
        fun q ↦ (1 : ℝ) * q 0 + (-A 0) := by
      ext q
      rw [kappaMomentum_zero_idx]
      ring
    have hproj : HasFDerivAt (fun q : Fin 4 → ℝ ↦ (1 : ℝ) * q 0)
        ((1 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0) p := by
      have hfn : (fun q : Fin 4 → ℝ ↦ (1 : ℝ) * q 0) =
          ⇑((1 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0) := by
        ext q
        simp
      rw [hfn]
      exact ContinuousLinearMap.hasFDerivAt _
    rw [heq, partialCoord_add σ hproj.differentiableAt (differentiableAt_const _),
      partialCoord_const, add_zero, partialCoord_const_mul_proj]
    fin_cases σ <;> simp
  · let f : (Fin 4 → ℝ) → ℝ := fun q ↦ ω * Real.exp (κ * A 0) + (1 - ω) * Real.exp (κ * q 0)
    let g : (Fin 4 → ℝ) → ℝ := fun q ↦ q μ - A μ
    have heq : (fun q : Fin 4 → ℝ ↦ kappaMomentum κ ω q A μ) = f * g := by
      ext q
      exact kappaMomentum_spatial κ ω q A hμ
    have hf1 : HasFDerivAt f
        ((1 - ω) • (Real.exp (κ * p 0) •
          (κ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0))) p :=
      ((hasFDerivAt_exp_zero κ p).const_mul (1 - ω)).const_add (ω * Real.exp (κ * A 0))
    have hf2 : HasFDerivAt g
        ((1 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) μ) p := by
      have hsub : g = fun q ↦ ((1 : ℝ) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) μ) q + (-A μ) := by
        ext q
        simp [g, sub_eq_add_neg]
      rw [hsub]
      exact (ContinuousLinearMap.hasFDerivAt _).add_const (-A μ)
    rw [heq, partialCoord_def, (hf1.mul hf2).fderiv]
    simp only [f, g, hμ, ↓reduceIte, add_apply, smul_apply,
      ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul]
    fin_cases σ <;> simp [hμ]; ring

/-- The one-parameter `κ`-Minkowski momentum `kappaMomentum κ ω` satisfies the gauge-invariance
PDE `\eqref{mepi1}` for every `ω ∈ ℝ` and `κ ∈ ℝ`. -/
theorem kappaMomentum_gauge_pde (κ ω : ℝ) (p A : Fin 4 → ℝ) (ν μ : Fin 4) :
    (∑ σ : Fin 4, kappaGamma κ A ν σ * partialCoord σ (fun B ↦ kappaMomentum κ ω p B μ) A) +
    (∑ σ : Fin 4, kappaGamma κ p ν σ * partialCoord σ (fun q ↦ kappaMomentum κ ω q A μ) p) = 0 := by
  simp only [Fin.sum_univ_four, kappaGamma_apply, partialCoord_kappaMomentum_A,
    partialCoord_kappaMomentum_p]
  fin_cases ν <;> fin_cases μ <;> simp <;> ring

/-! ### `κ`-Minkowski gauge-invariant coordinates and Eq. (2.35) counterexample -/

/-- The `4 × 4` `κ`-Minkowski coordinate dressing matrix
`Δ^μ_ν(p) = ρ̄^μ_α(p) γ̄^α_ν(p)` (Eq. `\eqref{DeltaSol}`). -/
noncomputable def kappaDelta (κ : ℝ) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  kappaRhoInv κ p * kappaGammaInv κ p

theorem kappaDelta_apply (κ : ℝ) (p : Fin 4 → ℝ) (μ ν : Fin 4) :
    kappaDelta κ p μ ν =
      if μ = 0 then (if ν = 0 then 1 else κ * p ν)
      else (if μ = ν then Real.exp (-κ * p 0) else 0) := by
  simp only [kappaDelta, Matrix.mul_apply, Fin.sum_univ_four, kappaRhoInv_apply,
    kappaGammaInv_apply]
  fin_cases μ <;> fin_cases ν <;> simp

@[simp]
theorem kappaDelta_zero (p : Fin 4 → ℝ) :
    kappaDelta 0 p = 1 := by
  simp [kappaDelta]

private lemma partialCoord_kappaDelta (κ : ℝ) (p : Fin 4 → ℝ) (α μ ν : Fin 4) :
    partialCoord α (fun q ↦ kappaDelta κ q μ ν) p =
      if μ = 0 then
        (if ν = 0 then 0 else if ν = α then κ else 0)
      else
        (if μ = ν then (if α = 0 then -κ * Real.exp (-κ * p 0) else 0) else 0) := by
  by_cases hμ : μ = 0
  · subst hμ
    by_cases hν : ν = 0
    · subst hν
      have heq : (fun q : Fin 4 → ℝ ↦ kappaDelta κ q 0 0) = fun _ ↦ 1 := by
        ext q
        simp [kappaDelta_apply]
      rw [heq, partialCoord_const]
      simp
    · have heq : (fun q : Fin 4 → ℝ ↦ kappaDelta κ q 0 ν) = fun q ↦ κ * q ν := by
        ext q
        simp [kappaDelta_apply, hν]
      rw [heq, partialCoord_const_mul_proj]
      simp [hν]
  · by_cases hμν : μ = ν
    · subst hμν
      have heq : (fun q : Fin 4 → ℝ ↦ kappaDelta κ q μ μ) =
          fun q ↦ 1 * Real.exp (-κ * q 0) := by
        ext q
        simp [kappaDelta_apply, hμ]
      rw [heq, partialCoord_const_mul_exp_zero]
      simp [hμ]
    · have heq : (fun q : Fin 4 → ℝ ↦ kappaDelta κ q μ ν) = fun _ ↦ 0 := by
        ext q
        simp [kappaDelta_apply, hμ, hμν]
      rw [heq, partialCoord_const]
      simp [hμ, hμν]

/-- Repaired gauge-invariance PDE for `Δ^μ_ν(p)` (Eq. (2.35) with corrected sign on the
structure-constant term):
`-∑_α C^{αβ}_ν Δ^μ_α(p) + ∑_α γ^β_α(p) ∂^α_p Δ^μ_ν(p) = 0`. -/
theorem kappaDelta_repaired_pde (κ : ℝ) (p : Fin 4 → ℝ) (β μ ν : Fin 4) :
    -(∑ α : Fin 4, (kappaStructureConstants κ).c α β ν * kappaDelta κ p μ α) +
    (∑ α : Fin 4, kappaGamma κ p β α * partialCoord α (fun q ↦ kappaDelta κ q μ ν) p) = 0 := by
  simp only [partialCoord_kappaDelta]
  simp only [Fin.sum_univ_four, kappaStructureConstants_c, kappaDelta_apply, kappaGamma_apply]
  fin_cases β <;> fin_cases μ <;> fin_cases ν <;> simp <;> ring

/-- Gauge-invariant `κ`-Minkowski particle coordinates
`ξ^μ(x, A(x)) = Δ^μ_ν(A(x)) x^ν` (Eq. `\eqref{ginvcoordsGen}`). -/
noncomputable def kappaGaugeInvCoord (κ : ℝ) (A x : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  ∑ ν : Fin 4, kappaDelta κ A μ ν * x ν

theorem kappaGaugeInvCoord_apply (κ : ℝ) (A x : Fin 4 → ℝ) (μ : Fin 4) :
    kappaGaugeInvCoord κ A x μ = ∑ ν : Fin 4, kappaDelta κ A μ ν * x ν := rfl

@[simp]
theorem kappaGaugeInvCoord_zero (A x : Fin 4 → ℝ) (μ : Fin 4) :
    kappaGaugeInvCoord 0 A x μ = x μ := by
  simp only [kappaGaugeInvCoord, kappaDelta_zero, Matrix.one_apply, Fin.sum_univ_four]
  fin_cases μ <;> simp

/-- Infinitesimal Lie-Poisson gauge variation `δ_f ξ^μ` of `ξ^μ(x, A(x)) = Δ^μ_ν(A(x)) x^ν`
generated by `δ_f A_α = γ^β_α(A) ∂_β f` (Eq. `\eqref{picondi}`) and
`δ_f x^ν = -C^{να}_β x^β ∂_α f` (Eq. `\eqref{gaugenc}`). -/
noncomputable def kappaGaugeVarCoord (κ : ℝ) (A x df : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  (∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
    partialCoord α (fun q ↦ kappaDelta κ q μ ν) A * (kappaGamma κ A β α * df β) * x ν) +
  (∑ ν : Fin 4, kappaDelta κ A μ ν *
    (-∑ α : Fin 4, ∑ β : Fin 4, (kappaStructureConstants κ).c ν α β * x β * df α))

/-- Vanishing of the infinitesimal Lie-Poisson gauge variation `δ_f ξ^μ = 0` for the
`κ`-Minkowski gauge-invariant coordinates (Eq. `\eqref{invcoord}`). -/
theorem kappaGaugeInvCoord_gauge_invariant (κ : ℝ) (A x df : Fin 4 → ℝ) (μ : Fin 4) :
    kappaGaugeVarCoord κ A x df μ = 0 := by
  simp only [kappaGaugeVarCoord, partialCoord_kappaDelta]
  simp only [Fin.sum_univ_four, kappaDelta_apply, kappaGamma_apply, kappaStructureConstants_c]
  fin_cases μ <;> simp <;> ring

/-- Explicit counterexample showing that the plus-sign form of Eq. (2.35),
`+∑_α C^{αβ}_ν Δ^μ_α(p) + ∑_α γ^β_α(p) ∂^α_p Δ^μ_ν(p) = 0`, fails for `κ ≠ 0` at
`p = 0`, `β = 0`, `μ = 1`, `ν = 1`, where the left-hand side evaluates to `-2 * κ`. -/
theorem kappa_eq235_sign_counterexample {κ : ℝ} (hκ : κ ≠ 0) :
    (∑ α : Fin 4, (kappaStructureConstants κ).c α 0 1 * kappaDelta κ 0 1 α) +
    (∑ α : Fin 4, kappaGamma κ 0 0 α * partialCoord α (fun q ↦ kappaDelta κ q 1 1) 0) ≠ 0 := by
  simp only [partialCoord_kappaDelta]
  simp only [Fin.sum_univ_four, kappaStructureConstants_c, kappaDelta_apply, kappaGamma_apply]
  norm_num
  intro h
  exact hκ (by linarith)

end Papers.arxiv_2412_10247
