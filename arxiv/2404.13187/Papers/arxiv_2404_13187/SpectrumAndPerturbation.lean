module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byron Droguett, Claudio Bórquez, "Casimir
   effect of a rough membrane in an Aether-like Lorentz-violating scenario", arXiv:2404.13187
   (v1), https://arxiv.org/abs/2404.13187v1, DOI: https://doi.org/10.1142/S0217751X24500982.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.BoxSineBasis
public import Papers.arxiv_2404_13187.MembraneAndKleinGordon

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# Dirichlet Spectrum and Roughness Perturbation Theory on the Unit Square

Formalization of Section 2, Eqs. (2.10)--(2.17) and the `r₁, r₂` spectral decomposition of
Droguett and Bórquez, *"Casimir effect of a rough membrane in an Aether-like Lorentz-violating
scenario"*.

We formalize:
1. The normalized Dirichlet sine modes `dirichletMode n m` on `[0, 1]^2`, their bridge to
   `TauCeti.PDE.normalizedBoxSineMode` and `TauCeti.PDE.openBoxSineModeLp`, Dirichlet boundary
   vanishing, $L^2((0,1)^2)$ orthonormality, and exact second coordinate partial derivatives.
2. The zeroth-order parallel and perpendicular spatial operators `spatialOpZeroPar` and
   `spatialOpZeroPerp`, their exact eigenvalues `zeroOrderEigenParCorr` and
   `zeroOrderEigenPerpCorr` on `dirichletMode n m`, and the paper's squared-factor expressions
   `zeroOrderEigenParPaper` and `zeroOrderEigenPerpPaper`.
3. The exact $L^2((0,1)^2)$ Rayleigh--Schrödinger first-order perturbation integral
   `firstOrderShiftExact`, its reduction to an integral against `1 - cos(2 m π u)`, comparison
   with the averaged shift `firstOrderShiftAvg` (`firstOrderShiftExact_eq_avg_of_cos_orthog`),
   the sinusoidal witness for `m ≥ 3` vs. `m = 1, 2`, and the total eigenvalues and `r₁, r₂`
   factorizations.

## Main declarations

- `dirichletMode`, `dirichletMode_eq_normalizedBoxSineMode`, `dirichletMode_dirichletBC`
- `setIntegral_sq_dirichletMode`, `setIntegral_dirichletMode_mul_eq_zero`
- `spatialOpZeroPar`, `spatialOpZeroPerp`, `spatialOpZeroPar_dirichletMode`,
  `spatialOpZeroPerp_dirichletMode`
- `zeroOrderEigenParCorr`, `zeroOrderEigenPerpCorr`, `zeroOrderEigenParPaper`,
  `zeroOrderEigenPerpPaper`, `zeroOrderEigenParPaper_ne_corr`, `zeroOrderEigenPerpPaper_ne_corr`
- `roughPerturbPar`, `roughPerturbPerp`, `firstOrderShiftExact`, `firstOrderShiftExact_eq`,
  `firstOrderShiftAvg`, `firstOrderShiftExact_eq_avg_of_cos_orthog`
- `integral_cos_mul_roughPerturb_sinusoidal`, `firstOrderShift_sinusoidal_modes`
- `totalEigenParPaper`, `totalEigenPerpPaper`, `totalEigenParCorr`, `totalEigenPerpCorr`,
  `totalEigenParExact`, `totalEigenPerpExact`, `r1Par`, `r2ParPaper`, `r2ParCorr`,
  `r1PerpPaper`, `r1PerpCorr`, `r2Perp`

## Source correspondence

- `main.tex` (Section 2, Eqs. (2.10)--(2.17); Section 3,
  `r₁, r₂` decomposition):
  - Eq. (2.10): `dirichletMode`, `dirichletMode_dirichletBC`
  - Eqs. (2.11)--(2.12):
    `spatialOpZeroPar`, `spatialOpZeroPerp`
  - Eq. (2.13): `zeroOrderEigenParPaper`, `zeroOrderEigenPerpPaper`,
    `zeroOrderEigenParCorr`, `zeroOrderEigenPerpCorr`
  - Eqs. (2.14)--(2.15): `firstOrderShiftExact`, `firstOrderShiftAvg`,
    `roughPerturbPar`, `roughPerturbPerp`
  - Eqs. (2.16)--(2.17):
    `totalEigenParPaper`, `totalEigenPerpPaper`, `totalEigenParCorr`, `totalEigenPerpCorr`,
    `totalEigenParExact`, `totalEigenPerpExact`
  - `r₁, r₂` decomposition: `r1Par`, `r2ParPaper`,
    `r2ParCorr`, `r1PerpPaper`, `r1PerpCorr`, `r2Perp`

## Formalization Notes

1. In Eq. (2.13) and Eqs. (2.16)--(2.17), `(1 - σ₂)` from the linear
   operators `\label{SpatialOperatorparal}` and `\label{SpatialOperatorPerp}` is squared to
   `(1 - σ₂)^2` (`zeroOrderEigenParPaper_ne_corr`, `zeroOrderEigenPerpPaper_ne_corr`).
2. In Eq. (2.14), the diagonal Rayleigh--Schrödinger expectation uses
   `2 sin^2(m π u) = 1 - cos(2 m π u)` rather than replacing `2 sin^2(m π u)` by `1`; for the
   paper's cosine roughness `h(x) = ε cos(2π x / L + θ)`, the `cos(2 m π u)` moment vanishes for
   `m ≥ 3` (`firstOrderShiftExact = firstOrderShiftAvg`) but is nonzero for `m = 1` and `m = 2`
   (`firstOrderShift_sinusoidal_modes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2404_13187

section DirichletModes

/-- Normalized Dirichlet sine mode `2 sin(n π v) sin(m π u)` on `[0, 1]^2` (`uv = (u, v)`). -/
def dirichletMode (n m : ℕ) (uv : Fin 2 → ℝ) : ℝ :=
  2 * Real.sin ((n : ℝ) * Real.pi * uv 1) * Real.sin ((m : ℝ) * Real.pi * uv 0)
theorem dirichletMode_def (n m : ℕ) (uv : Fin 2 → ℝ) :
    dirichletMode n m uv =
      2 * Real.sin ((n : ℝ) * Real.pi * uv 1) * Real.sin ((m : ℝ) * Real.pi * uv 0) := by rfl
@[simp, grind =] theorem dirichletMode_apply (n m : ℕ) (uv : Fin 2 → ℝ) :
    dirichletMode n m uv =
      2 * Real.sin ((n : ℝ) * Real.pi * uv 1) * Real.sin ((m : ℝ) * Real.pi * uv 0) := by rfl

/-- Bridge between `dirichletMode n m` and `TauCeti.PDE.normalizedBoxSineMode` on `[0, 1]^2`. -/
theorem dirichletMode_eq_normalizedBoxSineMode (n m : ℕ) (uv : Fin 2 → ℝ) :
    dirichletMode n m uv =
      TauCeti.PDE.normalizedBoxSineMode (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) ![m, n]
        (WithLp.toLp 2 uv) := by
  rw [dirichletMode_apply, TauCeti.PDE.normalizedBoxSineMode_apply, TauCeti.PDE.boxSineMode_apply,
    Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, div_one]
  change 2 * Real.sin ((n : ℝ) * Real.pi * uv 1) * Real.sin ((m : ℝ) * Real.pi * uv 0) =
    (Real.sqrt 2 * Real.sqrt 2) *
      (Real.sin ((m : ℝ) * Real.pi * uv 0) * Real.sin ((n : ℝ) * Real.pi * uv 1))
  rw [Real.mul_self_sqrt (by norm_num)]
  ring

/-- Dirichlet boundary conditions on `[0, 1]^2` (Eq. (2.10)). -/
theorem dirichletMode_dirichletBC (n m : ℕ) (u v : ℝ) :
    dirichletMode n m ![u, 0] = 0 ∧ dirichletMode n m ![u, 1] = 0 ∧
      dirichletMode n m ![0, v] = 0 ∧ dirichletMode n m ![1, v] = 0 := by
  simp only [dirichletMode_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one,
    Real.sin_zero, Real.sin_nat_mul_pi, zero_mul, and_self]

/-- `dirichletMode n m` vanishes on `frontier TauCeti.PDE.unitSquareDomain`. -/
theorem dirichletMode_eq_zero_on_frontier (n m : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (TauCeti.PDE.unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :
    dirichletMode n m x.ofLp = 0 := by
  rw [dirichletMode_eq_normalizedBoxSineMode, WithLp.toLp_ofLp]
  rw [TauCeti.PDE.unitSquareDomain_def] at hx
  exact TauCeti.PDE.normalizedBoxSineMode_eq_zero_on_frontier (fun _ ↦ zero_lt_one) ![m, n] hx

/-- Unit $L^2((0,1)^2)$ normalization of `dirichletMode n m` for `0 < n, 0 < m`. -/
theorem setIntegral_sq_dirichletMode {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ∫ x in (TauCeti.PDE.unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
      dirichletMode n m x.ofLp ^ 2 = 1 := by
  have hcongr : (fun x : EuclideanSpace ℝ (Fin 2) ↦ dirichletMode n m x.ofLp ^ 2) =
      fun x ↦ TauCeti.PDE.normalizedBoxSineMode (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1)
        ![m, n] x ^ 2 := by
    ext x; rw [dirichletMode_eq_normalizedBoxSineMode, WithLp.toLp_ofLp]
  rw [hcongr, TauCeti.PDE.unitSquareDomain_def]
  exact TauCeti.PDE.setIntegral_sq_normalizedBoxSineMode (fun _ ↦ zero_lt_one)
    (Fin.forall_fin_two.mpr ⟨hm, hn⟩)

/-- Pairwise $L^2((0,1)^2)$-orthogonality of distinct `dirichletMode`s for positive indices. -/
theorem setIntegral_dirichletMode_mul_eq_zero {n m n' m' : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hn' : 0 < n') (hm' : 0 < m') (hne : (n, m) ≠ (n', m')) :
    ∫ x in (TauCeti.PDE.unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
      dirichletMode n m x.ofLp * dirichletMode n' m' x.ofLp = 0 := by
  have hcongr : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        dirichletMode n m x.ofLp * dirichletMode n' m' x.ofLp) =
      fun x ↦
        TauCeti.PDE.normalizedBoxSineMode (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) ![m, n] x *
          TauCeti.PDE.normalizedBoxSineMode (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1)
            ![m', n'] x := by
    ext x; simp only [dirichletMode_eq_normalizedBoxSineMode, WithLp.toLp_ofLp]
  have hne_vec : (![m, n] : Fin 2 → ℕ) ≠ ![m', n'] := fun h ↦ by
    apply hne
    have h0 : m = m' := by simpa using congrFun h 0
    have h1 : n = n' := by simpa using congrFun h 1
    exact Prod.ext h1 h0
  rw [hcongr, TauCeti.PDE.unitSquareDomain_def]
  exact TauCeti.PDE.setIntegral_normalizedBoxSineMode_mul_eq_zero (fun _ ↦ zero_lt_one)
    (Fin.forall_fin_two.mpr ⟨hm, hn⟩) (Fin.forall_fin_two.mpr ⟨hm', hn'⟩) hne_vec

/-- Almost-everywhere bridge from `dirichletMode (n + 1) (m + 1)` to `openBoxSineModeLp`. -/
theorem coeFn_openBoxSineModeLp_eq_dirichletMode (n m : ℕ) :
    ⇑(TauCeti.PDE.openBoxSineModeLp (fun _ : Fin 2 ↦ zero_lt_one) ![m, n]) =ᵐ[
        MeasureTheory.volume.restrict
          (TauCeti.PDE.unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ dirichletMode (n + 1) (m + 1) x.ofLp := by
  rw [TauCeti.PDE.unitSquareDomain_def]
  filter_upwards [TauCeti.PDE.coeFn_openBoxSineModeLp (fun _ : Fin 2 ↦ zero_lt_one) ![m, n]]
    with x hx
  rw [hx, dirichletMode_eq_normalizedBoxSineMode, WithLp.toLp_ofLp]
  congr 1
  ext i; fin_cases i <;> rfl

private lemma update_fin2_zero (p : Fin 2 → ℝ) (s : ℝ) :
    Function.update p 0 s = ![s, p 1] := by ext i; fin_cases i <;> simp

private lemma update_fin2_one (p : Fin 2 → ℝ) (s : ℝ) :
    Function.update p 1 s = ![p 0, s] := by ext i; fin_cases i <;> simp

/-- First coordinate partial derivative `∂_u (dirichletMode n m)`. -/
theorem coordPartialScalar_zero_dirichletMode (n m : ℕ) (u v : ℝ) :
    PseudoEuclidean.coordPartialScalar 0 (dirichletMode n m) ![u, v] =
      2 * (m : ℝ) * Real.pi * Real.sin ((n : ℝ) * Real.pi * v) *
        Real.cos ((m : ℝ) * Real.pi * u) := by
  refine HasDerivAt.coordPartialScalar_eq ?_
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin ((m : ℝ) * Real.pi * t))
      (Real.cos ((m : ℝ) * Real.pi * u) * ((m : ℝ) * Real.pi)) u :=
    (Real.hasDerivAt_sin _).comp u
      (by simpa using (hasDerivAt_id' u).const_mul ((m : ℝ) * Real.pi))
  have h1 : HasDerivAt (fun t : ℝ ↦
        2 * Real.sin ((n : ℝ) * Real.pi * v) * Real.sin ((m : ℝ) * Real.pi * t))
      (2 * (m : ℝ) * Real.pi * Real.sin ((n : ℝ) * Real.pi * v) *
        Real.cos ((m : ℝ) * Real.pi * u)) u := by
    convert hsin.const_mul (2 * Real.sin ((n : ℝ) * Real.pi * v)) using 1; ring
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [update_fin2_zero]; rfl

/-- First coordinate partial derivative `∂_v (dirichletMode n m)`. -/
theorem coordPartialScalar_one_dirichletMode (n m : ℕ) (u v : ℝ) :
    PseudoEuclidean.coordPartialScalar 1 (dirichletMode n m) ![u, v] =
      2 * (n : ℝ) * Real.pi * Real.cos ((n : ℝ) * Real.pi * v) *
        Real.sin ((m : ℝ) * Real.pi * u) := by
  refine HasDerivAt.coordPartialScalar_eq ?_
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin ((n : ℝ) * Real.pi * s))
      (Real.cos ((n : ℝ) * Real.pi * v) * ((n : ℝ) * Real.pi)) v :=
    (Real.hasDerivAt_sin _).comp v
      (by simpa using (hasDerivAt_id' v).const_mul ((n : ℝ) * Real.pi))
  have h1 : HasDerivAt (fun s : ℝ ↦
        2 * Real.sin ((n : ℝ) * Real.pi * s) * Real.sin ((m : ℝ) * Real.pi * u))
      (2 * (n : ℝ) * Real.pi * Real.cos ((n : ℝ) * Real.pi * v) *
        Real.sin ((m : ℝ) * Real.pi * u)) v := by
    convert hsin.const_mul (2 * Real.sin ((m : ℝ) * Real.pi * u)) using 1
    · ext s; ring
    · ring
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only; rw [update_fin2_one]; rfl

/-- Second coordinate partial derivative `∂_u^2 (dirichletMode n m)`. -/
theorem coordPartialScalar2_zero_dirichletMode (n m : ℕ) (uv : Fin 2 → ℝ) :
    PseudoEuclidean.coordPartialScalar 0
        (PseudoEuclidean.coordPartialScalar 0 (dirichletMode n m)) uv =
      -(((m : ℝ) * Real.pi) ^ 2) * dirichletMode n m uv := by
  have heq : PseudoEuclidean.coordPartialScalar 0 (dirichletMode n m) =
      fun z : Fin 2 → ℝ ↦
        2 * (m : ℝ) * Real.pi * Real.sin ((n : ℝ) * Real.pi * z 1) *
          Real.cos ((m : ℝ) * Real.pi * z 0) := by
    ext z
    rw [show z = ![z 0, z 1] by ext i; fin_cases i <;> rfl]
    exact coordPartialScalar_zero_dirichletMode n m (z 0) (z 1)
  rw [heq]
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos ((m : ℝ) * Real.pi * t))
      (-Real.sin ((m : ℝ) * Real.pi * uv 0) * ((m : ℝ) * Real.pi)) (uv 0) :=
    (Real.hasDerivAt_cos _).comp (uv 0)
      (by simpa using (hasDerivAt_id' (uv 0)).const_mul ((m : ℝ) * Real.pi))
  have h1 : HasDerivAt (fun t : ℝ ↦
        2 * (m : ℝ) * Real.pi * Real.sin ((n : ℝ) * Real.pi * uv 1) *
          Real.cos ((m : ℝ) * Real.pi * t))
      (-(((m : ℝ) * Real.pi) ^ 2) * dirichletMode n m uv) (uv 0) := by
    convert hcos.const_mul (2 * (m : ℝ) * Real.pi * Real.sin ((n : ℝ) * Real.pi * uv 1)) using 1
    rw [dirichletMode_apply]; ring
  refine HasDerivAt.coordPartialScalar_eq (h1.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ ?_))
  dsimp only; rw [update_fin2_zero]; rfl

/-- Second coordinate partial derivative `∂_v^2 (dirichletMode n m)`. -/
theorem coordPartialScalar2_one_dirichletMode (n m : ℕ) (uv : Fin 2 → ℝ) :
    PseudoEuclidean.coordPartialScalar 1
        (PseudoEuclidean.coordPartialScalar 1 (dirichletMode n m)) uv =
      -(((n : ℝ) * Real.pi) ^ 2) * dirichletMode n m uv := by
  have heq : PseudoEuclidean.coordPartialScalar 1 (dirichletMode n m) =
      fun z : Fin 2 → ℝ ↦
        2 * (n : ℝ) * Real.pi * Real.cos ((n : ℝ) * Real.pi * z 1) *
          Real.sin ((m : ℝ) * Real.pi * z 0) := by
    ext z
    rw [show z = ![z 0, z 1] by ext i; fin_cases i <;> rfl]
    exact coordPartialScalar_one_dirichletMode n m (z 0) (z 1)
  rw [heq]
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos ((n : ℝ) * Real.pi * s))
      (-Real.sin ((n : ℝ) * Real.pi * uv 1) * ((n : ℝ) * Real.pi)) (uv 1) :=
    (Real.hasDerivAt_cos _).comp (uv 1)
      (by simpa using (hasDerivAt_id' (uv 1)).const_mul ((n : ℝ) * Real.pi))
  have h1 : HasDerivAt (fun s : ℝ ↦
        2 * (n : ℝ) * Real.pi * Real.cos ((n : ℝ) * Real.pi * s) *
          Real.sin ((m : ℝ) * Real.pi * uv 0))
      (-(((n : ℝ) * Real.pi) ^ 2) * dirichletMode n m uv) (uv 1) := by
    convert hcos.const_mul (2 * (n : ℝ) * Real.pi * Real.sin ((m : ℝ) * Real.pi * uv 0)) using 1
    · ext s; ring
    · rw [dirichletMode_apply]; ring
  refine HasDerivAt.coordPartialScalar_eq (h1.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ ?_))
  dsimp only; rw [update_fin2_one]; rfl

end DirichletModes

section ZeroOrderOperators

/-- Zeroth-order parallel spatial operator `-((1 - σ₂) / L^2) ∂_u^2 - (1 / a^2) ∂_v^2`
(Eq. (2.11)). -/
def spatialOpZeroPar (L a σ₂ : ℝ) (ψ : (Fin 2 → ℝ) → ℝ) (uv : Fin 2 → ℝ) : ℝ :=
  -((1 - σ₂) / L ^ 2) *
      PseudoEuclidean.coordPartialScalar 0 (PseudoEuclidean.coordPartialScalar 0 ψ) uv -
    (1 / a ^ 2) *
      PseudoEuclidean.coordPartialScalar 1 (PseudoEuclidean.coordPartialScalar 1 ψ) uv
theorem spatialOpZeroPar_def (L a σ₂ : ℝ) (ψ : (Fin 2 → ℝ) → ℝ) (uv : Fin 2 → ℝ) :
    spatialOpZeroPar L a σ₂ ψ uv =
      -((1 - σ₂) / L ^ 2) *
          PseudoEuclidean.coordPartialScalar 0 (PseudoEuclidean.coordPartialScalar 0 ψ) uv -
        (1 / a ^ 2) *
          PseudoEuclidean.coordPartialScalar 1 (PseudoEuclidean.coordPartialScalar 1 ψ) uv := by
  rfl
@[simp, grind =] theorem spatialOpZeroPar_apply (L a σ₂ : ℝ) (ψ : (Fin 2 → ℝ) → ℝ)
    (uv : Fin 2 → ℝ) :
    spatialOpZeroPar L a σ₂ ψ uv =
      -((1 - σ₂) / L ^ 2) *
          PseudoEuclidean.coordPartialScalar 0 (PseudoEuclidean.coordPartialScalar 0 ψ) uv -
        (1 / a ^ 2) *
          PseudoEuclidean.coordPartialScalar 1 (PseudoEuclidean.coordPartialScalar 1 ψ) uv := by
  rfl

/-- Zeroth-order perpendicular spatial operator `-(1 / L^2) ∂_u^2 - ((1 - σ₂) / a^2) ∂_v^2`
(Eq. (2.12)). -/
def spatialOpZeroPerp (L a σ₂ : ℝ) (ψ : (Fin 2 → ℝ) → ℝ) (uv : Fin 2 → ℝ) : ℝ :=
  -(1 / L ^ 2) *
      PseudoEuclidean.coordPartialScalar 0 (PseudoEuclidean.coordPartialScalar 0 ψ) uv -
    ((1 - σ₂) / a ^ 2) *
      PseudoEuclidean.coordPartialScalar 1 (PseudoEuclidean.coordPartialScalar 1 ψ) uv
theorem spatialOpZeroPerp_def (L a σ₂ : ℝ) (ψ : (Fin 2 → ℝ) → ℝ) (uv : Fin 2 → ℝ) :
    spatialOpZeroPerp L a σ₂ ψ uv =
      -(1 / L ^ 2) *
          PseudoEuclidean.coordPartialScalar 0 (PseudoEuclidean.coordPartialScalar 0 ψ) uv -
        ((1 - σ₂) / a ^ 2) *
          PseudoEuclidean.coordPartialScalar 1 (PseudoEuclidean.coordPartialScalar 1 ψ) uv := by
  rfl
@[simp, grind =] theorem spatialOpZeroPerp_apply (L a σ₂ : ℝ) (ψ : (Fin 2 → ℝ) → ℝ)
    (uv : Fin 2 → ℝ) :
    spatialOpZeroPerp L a σ₂ ψ uv =
      -(1 / L ^ 2) *
          PseudoEuclidean.coordPartialScalar 0 (PseudoEuclidean.coordPartialScalar 0 ψ) uv -
        ((1 - σ₂) / a ^ 2) *
          PseudoEuclidean.coordPartialScalar 1 (PseudoEuclidean.coordPartialScalar 1 ψ) uv := by
  rfl

/-- Operator-consistent zeroth-order parallel eigenvalue
`((1 - σ₂)(mπ/L)^2 + (nπ/a)^2) / (1 + σ₁)`. -/
def zeroOrderEigenParCorr (L a σ₁ σ₂ : ℝ) (n m : ℕ) : ℝ :=
  ((1 - σ₂) * ((m : ℝ) * Real.pi / L) ^ 2 + ((n : ℝ) * Real.pi / a) ^ 2) / (1 + σ₁)
theorem zeroOrderEigenParCorr_def (L a σ₁ σ₂ : ℝ) (n m : ℕ) :
    zeroOrderEigenParCorr L a σ₁ σ₂ n m =
      ((1 - σ₂) * ((m : ℝ) * Real.pi / L) ^ 2 + ((n : ℝ) * Real.pi / a) ^ 2) / (1 + σ₁) := by
  rfl
@[simp, grind =] theorem zeroOrderEigenParCorr_apply (L a σ₁ σ₂ : ℝ) (n m : ℕ) :
    zeroOrderEigenParCorr L a σ₁ σ₂ n m =
      ((1 - σ₂) * ((m : ℝ) * Real.pi / L) ^ 2 + ((n : ℝ) * Real.pi / a) ^ 2) / (1 + σ₁) := by
  rfl

/-- Operator-consistent zeroth-order perpendicular eigenvalue. -/
def zeroOrderEigenPerpCorr (L a σ₁ σ₂ : ℝ) (n m : ℕ) : ℝ :=
  (((m : ℝ) * Real.pi / L) ^ 2 + (1 - σ₂) * ((n : ℝ) * Real.pi / a) ^ 2) / (1 + σ₁)
theorem zeroOrderEigenPerpCorr_def (L a σ₁ σ₂ : ℝ) (n m : ℕ) :
    zeroOrderEigenPerpCorr L a σ₁ σ₂ n m =
      (((m : ℝ) * Real.pi / L) ^ 2 + (1 - σ₂) * ((n : ℝ) * Real.pi / a) ^ 2) / (1 + σ₁) := by
  rfl
@[simp, grind =] theorem zeroOrderEigenPerpCorr_apply (L a σ₁ σ₂ : ℝ) (n m : ℕ) :
    zeroOrderEigenPerpCorr L a σ₁ σ₂ n m =
      (((m : ℝ) * Real.pi / L) ^ 2 + (1 - σ₂) * ((n : ℝ) * Real.pi / a) ^ 2) / (1 + σ₁) := by
  rfl

/-- Exact eigenvalue identity for `spatialOpZeroPar` acting on `dirichletMode n m`. -/
theorem spatialOpZeroPar_dirichletMode {L a σ₁ σ₂ : ℝ} (hσ₁ : 1 + σ₁ ≠ 0)
    (n m : ℕ) (uv : Fin 2 → ℝ) :
    spatialOpZeroPar L a σ₂ (dirichletMode n m) uv =
      (1 + σ₁) * zeroOrderEigenParCorr L a σ₁ σ₂ n m * dirichletMode n m uv := by
  rw [spatialOpZeroPar_apply, zeroOrderEigenParCorr_apply,
    coordPartialScalar2_zero_dirichletMode, coordPartialScalar2_one_dirichletMode]
  field_simp [hσ₁]; ring

/-- Exact eigenvalue identity for `spatialOpZeroPerp` acting on `dirichletMode n m`. -/
theorem spatialOpZeroPerp_dirichletMode {L a σ₁ σ₂ : ℝ} (hσ₁ : 1 + σ₁ ≠ 0)
    (n m : ℕ) (uv : Fin 2 → ℝ) :
    spatialOpZeroPerp L a σ₂ (dirichletMode n m) uv =
      (1 + σ₁) * zeroOrderEigenPerpCorr L a σ₁ σ₂ n m * dirichletMode n m uv := by
  rw [spatialOpZeroPerp_apply, zeroOrderEigenPerpCorr_apply,
    coordPartialScalar2_zero_dirichletMode, coordPartialScalar2_one_dirichletMode]
  field_simp [hσ₁]; ring

/-- Paper's Eq. (2.13) parallel eigenvalue with `(1 - σ₂)^2`. -/
def zeroOrderEigenParPaper (L a σ₁ σ₂ : ℝ) (n m : ℕ) : ℝ :=
  ((1 - σ₂) ^ 2 * ((m : ℝ) * Real.pi / L) ^ 2 + ((n : ℝ) * Real.pi / a) ^ 2) / (1 + σ₁)
theorem zeroOrderEigenParPaper_def (L a σ₁ σ₂ : ℝ) (n m : ℕ) :
    zeroOrderEigenParPaper L a σ₁ σ₂ n m =
      ((1 - σ₂) ^ 2 * ((m : ℝ) * Real.pi / L) ^ 2 + ((n : ℝ) * Real.pi / a) ^ 2) / (1 + σ₁) := by
  rfl
@[simp, grind =] theorem zeroOrderEigenParPaper_apply (L a σ₁ σ₂ : ℝ) (n m : ℕ) :
    zeroOrderEigenParPaper L a σ₁ σ₂ n m =
      ((1 - σ₂) ^ 2 * ((m : ℝ) * Real.pi / L) ^ 2 + ((n : ℝ) * Real.pi / a) ^ 2) / (1 + σ₁) := by
  rfl

/-- Paper's Eq. (2.13) perpendicular eigenvalue with `(1 - σ₂)^2`. -/
def zeroOrderEigenPerpPaper (L a σ₁ σ₂ : ℝ) (n m : ℕ) : ℝ :=
  (((m : ℝ) * Real.pi / L) ^ 2 + (1 - σ₂) ^ 2 * ((n : ℝ) * Real.pi / a) ^ 2) / (1 + σ₁)
theorem zeroOrderEigenPerpPaper_def (L a σ₁ σ₂ : ℝ) (n m : ℕ) :
    zeroOrderEigenPerpPaper L a σ₁ σ₂ n m =
      (((m : ℝ) * Real.pi / L) ^ 2 + (1 - σ₂) ^ 2 * ((n : ℝ) * Real.pi / a) ^ 2) / (1 + σ₁) := by
  rfl
@[simp, grind =] theorem zeroOrderEigenPerpPaper_apply (L a σ₁ σ₂ : ℝ) (n m : ℕ) :
    zeroOrderEigenPerpPaper L a σ₁ σ₂ n m =
      (((m : ℝ) * Real.pi / L) ^ 2 + (1 - σ₂) ^ 2 * ((n : ℝ) * Real.pi / a) ^ 2) / (1 + σ₁) := by
  rfl

/-- Erratum #1 (parallel): `zeroOrderEigenParPaper` differs from `zeroOrderEigenParCorr`
whenever `σ₂ ≠ 0`, `σ₂ ≠ 1`, `m ≠ 0`, `L ≠ 0`, and `1 + σ₁ ≠ 0`. -/
theorem zeroOrderEigenParPaper_ne_corr {L a σ₁ σ₂ : ℝ} {n m : ℕ}
    (hσ₂0 : σ₂ ≠ 0) (hσ₂1 : σ₂ ≠ 1) (hm : m ≠ 0) (hL : L ≠ 0) (hσ₁ : 1 + σ₁ ≠ 0) :
    zeroOrderEigenParPaper L a σ₁ σ₂ n m ≠ zeroOrderEigenParCorr L a σ₁ σ₂ n m := by
  intro heq
  rw [zeroOrderEigenParPaper_apply, zeroOrderEigenParCorr_apply] at heq
  have hdiff : ((1 - σ₂) ^ 2 * ((m : ℝ) * Real.pi / L) ^ 2 + ((n : ℝ) * Real.pi / a) ^ 2) /
        (1 + σ₁) -
      ((1 - σ₂) * ((m : ℝ) * Real.pi / L) ^ 2 + ((n : ℝ) * Real.pi / a) ^ 2) / (1 + σ₁) =
      (-σ₂ * (1 - σ₂) * ((m : ℝ) * Real.pi / L) ^ 2) / (1 + σ₁) := by ring
  rw [heq, sub_self] at hdiff
  have hne : (-σ₂ * (1 - σ₂) * ((m : ℝ) * Real.pi / L) ^ 2) / (1 + σ₁) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hσ₂0) (sub_ne_zero.mpr hσ₂1.symm))
      (pow_ne_zero 2 (div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hm) Real.pi_ne_zero) hL)))
      hσ₁
  exact hne hdiff.symm

/-- Erratum #1 (perpendicular): `zeroOrderEigenPerpPaper` differs from `zeroOrderEigenPerpCorr`
whenever `σ₂ ≠ 0`, `σ₂ ≠ 1`, `n ≠ 0`, `a ≠ 0`, and `1 + σ₁ ≠ 0`. -/
theorem zeroOrderEigenPerpPaper_ne_corr {L a σ₁ σ₂ : ℝ} {n m : ℕ}
    (hσ₂0 : σ₂ ≠ 0) (hσ₂1 : σ₂ ≠ 1) (hn : n ≠ 0) (ha : a ≠ 0) (hσ₁ : 1 + σ₁ ≠ 0) :
    zeroOrderEigenPerpPaper L a σ₁ σ₂ n m ≠ zeroOrderEigenPerpCorr L a σ₁ σ₂ n m := by
  intro heq
  rw [zeroOrderEigenPerpPaper_apply, zeroOrderEigenPerpCorr_apply] at heq
  have hdiff : (((m : ℝ) * Real.pi / L) ^ 2 + (1 - σ₂) ^ 2 * ((n : ℝ) * Real.pi / a) ^ 2) /
        (1 + σ₁) -
      (((m : ℝ) * Real.pi / L) ^ 2 + (1 - σ₂) * ((n : ℝ) * Real.pi / a) ^ 2) / (1 + σ₁) =
      (-σ₂ * (1 - σ₂) * ((n : ℝ) * Real.pi / a) ^ 2) / (1 + σ₁) := by ring
  rw [heq, sub_self] at hdiff
  have hne : (-σ₂ * (1 - σ₂) * ((n : ℝ) * Real.pi / a) ^ 2) / (1 + σ₁) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hσ₂0) (sub_ne_zero.mpr hσ₂1.symm))
      (pow_ne_zero 2 (div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hn) Real.pi_ne_zero) ha)))
      hσ₁
  exact hne hdiff.symm

end ZeroOrderOperators

section FirstOrderPerturbation

/-- Parallel roughness potential `M_∥ = M` (Eq. (2.15)). -/
def roughPerturbPar (M : ℝ → ℝ) (u : ℝ) : ℝ := M u
theorem roughPerturbPar_def (M : ℝ → ℝ) (u : ℝ) : roughPerturbPar M u = M u := by rfl
@[simp, grind =] theorem roughPerturbPar_apply (M : ℝ → ℝ) (u : ℝ) :
    roughPerturbPar M u = M u := by rfl

/-- Perpendicular roughness potential `M_⊥ = (1 - σ₂) M` (Eq. (2.15)). -/
def roughPerturbPerp (σ₂ : ℝ) (M : ℝ → ℝ) (u : ℝ) : ℝ := (1 - σ₂) * M u
theorem roughPerturbPerp_def (σ₂ : ℝ) (M : ℝ → ℝ) (u : ℝ) :
    roughPerturbPerp σ₂ M u = (1 - σ₂) * M u := by rfl
@[simp, grind =] theorem roughPerturbPerp_apply (σ₂ : ℝ) (M : ℝ → ℝ) (u : ℝ) :
    roughPerturbPerp σ₂ M u = (1 - σ₂) * M u := by rfl

/-- Exact $L^2((0,1)^2)$ Rayleigh--Schrödinger first-order shift
`∫_0^1 ∫_0^1 φ_{n,m}(u,v) (M(u) ∂_v^2 φ_{n,m}(u,v)) / (1 + σ₁) dv du`. -/
def firstOrderShiftExact (σ₁ : ℝ) (M : ℝ → ℝ) (n m : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
    dirichletMode n m ![u, v] *
      (M u * PseudoEuclidean.coordPartialScalar 1
        (PseudoEuclidean.coordPartialScalar 1 (dirichletMode n m)) ![u, v]) /
      (1 + σ₁)
theorem firstOrderShiftExact_def (σ₁ : ℝ) (M : ℝ → ℝ) (n m : ℕ) :
    firstOrderShiftExact σ₁ M n m =
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        dirichletMode n m ![u, v] *
          (M u * PseudoEuclidean.coordPartialScalar 1
            (PseudoEuclidean.coordPartialScalar 1 (dirichletMode n m)) ![u, v]) /
          (1 + σ₁) := by rfl
@[simp, grind =] theorem firstOrderShiftExact_apply (σ₁ : ℝ) (M : ℝ → ℝ) (n m : ℕ) :
    firstOrderShiftExact σ₁ M n m =
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        dirichletMode n m ![u, v] *
          (M u * PseudoEuclidean.coordPartialScalar 1
            (PseudoEuclidean.coordPartialScalar 1 (dirichletMode n m)) ![u, v]) /
          (1 + σ₁) := by rfl

private lemma integral_two_mul_sin_sq_zero_one {n : ℕ} (hn : 0 < n) :
    ∫ v in (0 : ℝ)..1, 2 * Real.sin ((n : ℝ) * Real.pi * v) ^ 2 = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let g : ℝ → ℝ := fun θ ↦ Real.sin (((k : ℝ) + 1) * θ) * Real.sin (((k : ℝ) + 1) * θ)
  have hrew : (fun v : ℝ ↦ 2 * Real.sin (((k.succ : ℕ) : ℝ) * Real.pi * v) ^ 2) =
      fun v : ℝ ↦ 2 * g (Real.pi * v) := by
    ext v; simp only [g, Nat.cast_succ, sq]; ring_nf
  rw [hrew, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left g Real.pi_ne_zero]
  simp only [mul_zero, mul_one, smul_eq_mul]
  rw [show 2 * (Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, g θ) =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, g θ by ring]
  simpa [g, Nat.cast_succ] using TauCeti.two_div_pi_mul_integral_sin_succ_mul_sin_succ k k

private lemma setIntegral_unitSquare_prod (f g : ℝ → ℝ) :
    ∫ x in (TauCeti.PDE.unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
        f (x 0) * g (x 1) =
      (∫ u in (0 : ℝ)..1, f u) * (∫ v in (0 : ℝ)..1, g v) := by
  have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
        (Set.univ.pi fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1) =
      (TauCeti.PDE.unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    simp [TauCeti.PDE.unitSquareDomain_def, TauCeti.PDE.coe_openBox]
  have hmp : MeasureTheory.MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
      (MeasureTheory.volume.restrict
        (TauCeti.PDE.unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))
      (MeasureTheory.Measure.pi fun _ : Fin 2 ↦
        MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    rw [← MeasureTheory.Measure.restrict_pi_pi, ← MeasureTheory.volume_pi, ← hpre]
    exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).restrict_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
  let F : Fin 2 → ℝ → ℝ := ![f, g]
  have hprod : ∫ x in (TauCeti.PDE.unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
        f (x 0) * g (x 1) =
      ∫ x in (TauCeti.PDE.unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
        ∏ i : Fin 2, F i (x i) := by
    congr 1; ext x; rw [Fin.prod_univ_two]; rfl
  have hrhs : (∫ u in (0 : ℝ)..1, f u) * (∫ v in (0 : ℝ)..1, g v) =
      ∏ i : Fin 2, ∫ t in Set.Ioo (0 : ℝ) 1, F i t := by
    simp [F, Fin.prod_univ_two, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le zero_le_one]
  rw [hprod, hrhs, ← MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun _ : Fin 2 ↦ MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) F,
    ← hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurableEmbedding]
  rfl

/-- The 2D Lebesgue integral on `TauCeti.PDE.unitSquareDomain` equals `firstOrderShiftExact`. -/
theorem setIntegral_unitSquare_firstOrderShift (σ₁ : ℝ) (M : ℝ → ℝ) (n m : ℕ) :
    ∫ x in (TauCeti.PDE.unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
        dirichletMode n m x.ofLp *
          (M (x 0) * PseudoEuclidean.coordPartialScalar 1
            (PseudoEuclidean.coordPartialScalar 1 (dirichletMode n m)) x.ofLp) /
          (1 + σ₁) =
      firstOrderShiftExact σ₁ M n m := by
  let f : ℝ → ℝ := fun u ↦ -(((n : ℝ) * Real.pi) ^ 2) / (1 + σ₁) *
    M u * (2 * Real.sin ((m : ℝ) * Real.pi * u) ^ 2)
  let g : ℝ → ℝ := fun v ↦ 2 * Real.sin ((n : ℝ) * Real.pi * v) ^ 2
  have h2d : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        dirichletMode n m x.ofLp *
          (M (x 0) * PseudoEuclidean.coordPartialScalar 1
            (PseudoEuclidean.coordPartialScalar 1 (dirichletMode n m)) x.ofLp) /
          (1 + σ₁)) =
      fun x ↦ f (x 0) * g (x 1) := by
    ext x
    rw [coordPartialScalar2_one_dirichletMode, dirichletMode_apply]
    simp only [f, g]
    ring
  have hiter : ∀ u : ℝ, (fun v : ℝ ↦
        dirichletMode n m ![u, v] *
          (M u * PseudoEuclidean.coordPartialScalar 1
            (PseudoEuclidean.coordPartialScalar 1 (dirichletMode n m)) ![u, v]) /
          (1 + σ₁)) =
      fun v ↦ f u * g v := fun u ↦ by
    ext v
    rw [coordPartialScalar2_one_dirichletMode, dirichletMode_apply]
    simp only [f, g, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [h2d, setIntegral_unitSquare_prod, firstOrderShiftExact_apply]
  simp_rw [hiter, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]

/-- Exact evaluation of `firstOrderShiftExact` for `0 < n`:
`firstOrderShiftExact σ₁ M n m = -((n π)^2 / (1 + σ₁)) * ∫ u in 0..1, (1 - cos(2 m π u)) * M u`.
-/
theorem firstOrderShiftExact_eq {σ₁ : ℝ} {M : ℝ → ℝ} {n : ℕ} (hn : 0 < n) (m : ℕ) :
    firstOrderShiftExact σ₁ M n m =
      -(((n : ℝ) * Real.pi) ^ 2 / (1 + σ₁)) *
        ∫ u in (0 : ℝ)..1, (1 - Real.cos (2 * (m : ℝ) * Real.pi * u)) * M u := by
  rw [firstOrderShiftExact_apply]
  have hinner : ∀ u : ℝ, (fun v : ℝ ↦
        dirichletMode n m ![u, v] *
          (M u * PseudoEuclidean.coordPartialScalar 1
            (PseudoEuclidean.coordPartialScalar 1 (dirichletMode n m)) ![u, v]) /
          (1 + σ₁)) =
      fun v ↦ (-(((n : ℝ) * Real.pi) ^ 2 / (1 + σ₁)) *
        ((1 - Real.cos (2 * (m : ℝ) * Real.pi * u)) * M u)) *
        (2 * Real.sin ((n : ℝ) * Real.pi * v) ^ 2) := fun u ↦ by
    ext v
    rw [coordPartialScalar2_one_dirichletMode, dirichletMode_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcos : Real.cos (2 * (m : ℝ) * Real.pi * u) =
        1 - 2 * Real.sin ((m : ℝ) * Real.pi * u) ^ 2 := by
      have h2 := Real.cos_two_mul ((m : ℝ) * Real.pi * u)
      have hsq := Real.sin_sq_add_cos_sq ((m : ℝ) * Real.pi * u)
      rw [show 2 * (m : ℝ) * Real.pi * u = 2 * ((m : ℝ) * Real.pi * u) by ring]
      linarith
    rw [hcos]
    ring
  have hv : ∀ c : ℝ,
      ∫ v in (0 : ℝ)..1, c * (2 * Real.sin ((n : ℝ) * Real.pi * v) ^ 2) = c := fun c ↦ by
    rw [intervalIntegral.integral_const_mul, integral_two_mul_sin_sq_zero_one hn, mul_one]
  simp_rw [hinner, hv]
  rw [intervalIntegral.integral_const_mul]

/-- Paper's Eq. (2.14) averaged first-order shift
`-((n π)^2 / (1 + σ₁)) * ∫ u in 0..1, M u`. -/
def firstOrderShiftAvg (σ₁ : ℝ) (M : ℝ → ℝ) (n : ℕ) : ℝ :=
  -(((n : ℝ) * Real.pi) ^ 2 / (1 + σ₁)) * ∫ u in (0 : ℝ)..1, M u
theorem firstOrderShiftAvg_def (σ₁ : ℝ) (M : ℝ → ℝ) (n : ℕ) :
    firstOrderShiftAvg σ₁ M n =
      -(((n : ℝ) * Real.pi) ^ 2 / (1 + σ₁)) * ∫ u in (0 : ℝ)..1, M u := by rfl
@[simp, grind =] theorem firstOrderShiftAvg_apply (σ₁ : ℝ) (M : ℝ → ℝ) (n : ℕ) :
    firstOrderShiftAvg σ₁ M n =
      -(((n : ℝ) * Real.pi) ^ 2 / (1 + σ₁)) * ∫ u in (0 : ℝ)..1, M u := by rfl

/-- Exact discrepancy between `firstOrderShiftExact` and Eq. (2.14) `firstOrderShiftAvg`. -/
theorem firstOrderShiftExact_sub_avg {σ₁ : ℝ} {M : ℝ → ℝ} {n : ℕ} (hn : 0 < n) (m : ℕ)
    (hM : IntervalIntegrable M MeasureTheory.volume 0 1) :
    firstOrderShiftExact σ₁ M n m - firstOrderShiftAvg σ₁ M n =
      (((n : ℝ) * Real.pi) ^ 2 / (1 + σ₁)) *
        ∫ u in (0 : ℝ)..1, Real.cos (2 * (m : ℝ) * Real.pi * u) * M u := by
  have hcosM : IntervalIntegrable (fun u ↦ Real.cos (2 * (m : ℝ) * Real.pi * u) * M u)
      MeasureTheory.volume 0 1 := by
    have hc : Continuous (fun u : ℝ ↦ Real.cos (2 * (m : ℝ) * Real.pi * u)) := by fun_prop
    exact hM.continuousOn_mul hc.continuousOn
  have hrew : (fun u : ℝ ↦ (1 - Real.cos (2 * (m : ℝ) * Real.pi * u)) * M u) =
      fun u ↦ M u - Real.cos (2 * (m : ℝ) * Real.pi * u) * M u := funext fun u ↦ by ring
  rw [firstOrderShiftExact_eq hn m, firstOrderShiftAvg_apply, hrew,
    intervalIntegral.integral_sub hM hcosM]
  ring

/-- `firstOrderShiftExact` equals the paper's Eq. (2.14) averaged shift whenever the
`cos(2 m π u)` moment of `M` vanishes on `[0, 1]`. -/
theorem firstOrderShiftExact_eq_avg_of_cos_orthog {σ₁ : ℝ} {M : ℝ → ℝ} {n : ℕ} (hn : 0 < n)
    (m : ℕ) (hM : IntervalIntegrable M MeasureTheory.volume 0 1)
    (horth : ∫ u in (0 : ℝ)..1, Real.cos (2 * (m : ℝ) * Real.pi * u) * M u = 0) :
    firstOrderShiftExact σ₁ M n m = firstOrderShiftAvg σ₁ M n := by
  have h := firstOrderShiftExact_sub_avg (σ₁ := σ₁) hn m hM
  rw [horth, mul_zero] at h
  exact sub_eq_zero.mp h

private lemma integral_cos_two_mul_int_pi (k : ℤ) :
    ∫ u in (0 : ℝ)..1, Real.cos (2 * (k : ℝ) * Real.pi * u) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [ite_eq_right hk]
    have hc : 2 * (k : ℝ) * Real.pi ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hk)) Real.pi_ne_zero
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ Real.sin (2 * (k : ℝ) * Real.pi * t) / (2 * (k : ℝ) * Real.pi))
          (Real.cos (2 * (k : ℝ) * Real.pi * u)) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * (k : ℝ) * Real.pi * t))
          (Real.cos (2 * (k : ℝ) * Real.pi * u) * (2 * (k : ℝ) * Real.pi)) u :=
        (Real.hasDerivAt_sin _).comp u
          (by simpa using (hasDerivAt_id' u).const_mul (2 * (k : ℝ) * Real.pi))
      convert h1.div_const (2 * (k : ℝ) * Real.pi) using 1
      field_simp [hc]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    rw [mul_one, mul_zero, Real.sin_zero, zero_div, sub_zero,
      show 2 * (k : ℝ) * Real.pi = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_int_mul_pi, zero_div]

private lemma integral_sin_two_mul_int_pi (k : ℤ) :
    ∫ u in (0 : ℝ)..1, Real.sin (2 * (k : ℝ) * Real.pi * u) = 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hc : 2 * (k : ℝ) * Real.pi ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hk)) Real.pi_ne_zero
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ -Real.cos (2 * (k : ℝ) * Real.pi * t) / (2 * (k : ℝ) * Real.pi))
          (Real.sin (2 * (k : ℝ) * Real.pi * u)) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.cos (2 * (k : ℝ) * Real.pi * t))
          (-Real.sin (2 * (k : ℝ) * Real.pi * u) * (2 * (k : ℝ) * Real.pi)) u :=
        (Real.hasDerivAt_cos _).comp u
          (by simpa using (hasDerivAt_id' u).const_mul (2 * (k : ℝ) * Real.pi))
      convert h1.neg.div_const (2 * (k : ℝ) * Real.pi) using 1
      field_simp [hc]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    rw [mul_one, mul_zero, Real.cos_zero,
      show 2 * (k : ℝ) * Real.pi = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.cos_int_mul_pi, show (-1 : ℝ) ^ (2 * k) = 1 by rw [zpow_mul]; norm_num,
      sub_self]

private lemma integral_cos_mul_cos (m p : ℕ) (hm : 0 < m) :
    ∫ u in (0 : ℝ)..1, Real.cos (2 * (m : ℝ) * Real.pi * u) *
        Real.cos (2 * (p : ℝ) * Real.pi * u) =
      if m = p then 1 / 2 else 0 := by
  have hid : (fun u : ℝ ↦ Real.cos (2 * (m : ℝ) * Real.pi * u) *
        Real.cos (2 * (p : ℝ) * Real.pi * u)) =
      fun u ↦ (1 / 2 : ℝ) * Real.cos (2 * (((m + p : ℤ) : ℝ)) * Real.pi * u) +
        (1 / 2 : ℝ) * Real.cos (2 * (((m - p : ℤ) : ℝ)) * Real.pi * u) := by
    ext u
    have hadd : Real.cos (2 * ((m : ℤ) + p : ℤ) * Real.pi * u) +
        Real.cos (2 * ((m : ℤ) - p : ℤ) * Real.pi * u) =
        2 * Real.cos (2 * (m : ℝ) * Real.pi * u) * Real.cos (2 * (p : ℝ) * Real.pi * u) := by
      have hc := Real.cos_add_cos (2 * ((m : ℤ) + p : ℤ) * Real.pi * u)
        (2 * ((m : ℤ) - p : ℤ) * Real.pi * u)
      push_cast at hc ⊢
      have ha : (2 * ((m : ℝ) + p) * Real.pi * u + 2 * ((m : ℝ) - p) * Real.pi * u) / 2 =
          2 * (m : ℝ) * Real.pi * u := by ring
      have hb : (2 * ((m : ℝ) + p) * Real.pi * u - 2 * ((m : ℝ) - p) * Real.pi * u) / 2 =
          2 * (p : ℝ) * Real.pi * u := by ring
      rw [ha, hb] at hc
      linarith
    linarith
  rw [hid, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_two_mul_int_pi, integral_cos_two_mul_int_pi]
  have hmp_ne : (m : ℤ) + p ≠ 0 := by omega
  rw [ite_eq_right hmp_ne]
  by_cases hmp : m = p
  · subst hmp; simp
  · have hsub : (m : ℤ) - p ≠ 0 := by omega
    rw [ite_eq_right hmp, ite_eq_right hsub]
    ring

private lemma integral_cos_mul_sin (m p : ℕ) :
    ∫ u in (0 : ℝ)..1, Real.cos (2 * (m : ℝ) * Real.pi * u) *
        Real.sin (2 * (p : ℝ) * Real.pi * u) = 0 := by
  have hid : (fun u : ℝ ↦ Real.cos (2 * (m : ℝ) * Real.pi * u) *
        Real.sin (2 * (p : ℝ) * Real.pi * u)) =
      fun u ↦ (1 / 2 : ℝ) * Real.sin (2 * (((p + m : ℤ) : ℝ)) * Real.pi * u) +
        (1 / 2 : ℝ) * Real.sin (2 * (((p - m : ℤ) : ℝ)) * Real.pi * u) := by
    ext u
    have hs1 := Real.sin_add (2 * (p : ℝ) * Real.pi * u) (2 * (m : ℝ) * Real.pi * u)
    have hs2 := Real.sin_sub (2 * (p : ℝ) * Real.pi * u) (2 * (m : ℝ) * Real.pi * u)
    push_cast
    have ha : 2 * ((p : ℝ) + m) * Real.pi * u =
        2 * (p : ℝ) * Real.pi * u + 2 * (m : ℝ) * Real.pi * u := by ring
    have hb : 2 * ((p : ℝ) - m) * Real.pi * u =
        2 * (p : ℝ) * Real.pi * u - 2 * (m : ℝ) * Real.pi * u := by ring
    rw [ha, hb, hs1, hs2]
    ring
  rw [hid, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_two_mul_int_pi, integral_sin_two_mul_int_pi]
  ring

/-- Exact `cos(2 m π u)` moment of `roughPerturbationPotential` for the paper's periodic roughness
`h(x) = ε cos(2π x / L + θ)`. Vanishes for `m ≥ 3` (`0`) and is explicit for
`m = 1` and `m = 2`. -/
theorem integral_cos_mul_roughPerturb_sinusoidal {L a ε θ : ℝ} (hL : L ≠ 0) {m : ℕ}
    (hm : 0 < m) :
    let h : ℝ → ℝ := fun x ↦ ε * Real.cos (2 * Real.pi * x / L + θ)
    ∫ u in (0 : ℝ)..1,
        Real.cos (2 * (m : ℝ) * Real.pi * u) * roughPerturbationPotential L a h u =
      (if m = 1 then ε * Real.cos θ / a ^ 3 else 0) -
        (if m = 2 then 3 * ε ^ 2 * Real.cos (2 * θ) / (4 * a ^ 4) else 0) := by
  intro h
  have hexp : (fun u : ℝ ↦ Real.cos (2 * (m : ℝ) * Real.pi * u) *
        roughPerturbationPotential L a h u) =
      fun u ↦ (2 * ε * Real.cos θ / a ^ 3) *
          (Real.cos (2 * (m : ℝ) * Real.pi * u) * Real.cos (2 * (1 : ℕ) * Real.pi * u)) -
        (2 * ε * Real.sin θ / a ^ 3) *
          (Real.cos (2 * (m : ℝ) * Real.pi * u) * Real.sin (2 * (1 : ℕ) * Real.pi * u)) -
        (3 * ε ^ 2 / (2 * a ^ 4)) *
          (Real.cos (2 * (m : ℝ) * Real.pi * u) * Real.cos (2 * (0 : ℕ) * Real.pi * u)) -
        (3 * ε ^ 2 * Real.cos (2 * θ) / (2 * a ^ 4)) *
          (Real.cos (2 * (m : ℝ) * Real.pi * u) * Real.cos (2 * (2 : ℕ) * Real.pi * u)) +
        (3 * ε ^ 2 * Real.sin (2 * θ) / (2 * a ^ 4)) *
          (Real.cos (2 * (m : ℝ) * Real.pi * u) * Real.sin (2 * (2 : ℕ) * Real.pi * u)) := by
    ext u
    rw [roughPerturbationPotential_apply]
    simp only [h, show 2 * Real.pi * (u * L) / L = 2 * Real.pi * u by field_simp [hL]]
    have hcos1 := Real.cos_add (2 * Real.pi * u) θ
    have hsq : Real.cos (2 * Real.pi * u + θ) ^ 2 =
        1 / 2 + 1 / 2 * Real.cos (4 * Real.pi * u + 2 * θ) := by
      have h2 := Real.cos_two_mul (2 * Real.pi * u + θ)
      rw [show 2 * (2 * Real.pi * u + θ) = 4 * Real.pi * u + 2 * θ by ring] at h2
      linarith
    have hcos2 := Real.cos_add (4 * Real.pi * u) (2 * θ)
    rw [mul_pow, hsq, hcos1, hcos2]
    push_cast
    simp only [mul_one, mul_zero, zero_mul, Real.cos_zero]
    ring
  rw [hexp]
  have hi1 : IntervalIntegrable (fun u : ℝ ↦ (2 * ε * Real.cos θ / a ^ 3) *
      (Real.cos (2 * (m : ℝ) * Real.pi * u) * Real.cos (2 * (1 : ℕ) * Real.pi * u)))
      MeasureTheory.volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
  have hi2 : IntervalIntegrable (fun u : ℝ ↦ (2 * ε * Real.sin θ / a ^ 3) *
      (Real.cos (2 * (m : ℝ) * Real.pi * u) * Real.sin (2 * (1 : ℕ) * Real.pi * u)))
      MeasureTheory.volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
  have hi3 : IntervalIntegrable (fun u : ℝ ↦ (3 * ε ^ 2 / (2 * a ^ 4)) *
      (Real.cos (2 * (m : ℝ) * Real.pi * u) * Real.cos (2 * (0 : ℕ) * Real.pi * u)))
      MeasureTheory.volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
  have hi4 : IntervalIntegrable (fun u : ℝ ↦ (3 * ε ^ 2 * Real.cos (2 * θ) / (2 * a ^ 4)) *
      (Real.cos (2 * (m : ℝ) * Real.pi * u) * Real.cos (2 * (2 : ℕ) * Real.pi * u)))
      MeasureTheory.volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
  have hi5 : IntervalIntegrable (fun u : ℝ ↦ (3 * ε ^ 2 * Real.sin (2 * θ) / (2 * a ^ 4)) *
      (Real.cos (2 * (m : ℝ) * Real.pi * u) * Real.sin (2 * (2 : ℕ) * Real.pi * u)))
      MeasureTheory.volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_add (hi1.sub hi2 |>.sub hi3 |>.sub hi4) hi5,
    intervalIntegral.integral_sub (hi1.sub hi2 |>.sub hi3) hi4,
    intervalIntegral.integral_sub (hi1.sub hi2) hi3,
    intervalIntegral.integral_sub hi1 hi2]
  simp only [intervalIntegral.integral_const_mul, integral_cos_mul_cos m 1 hm,
    integral_cos_mul_cos m 0 hm, integral_cos_mul_cos m 2 hm,
    integral_cos_mul_sin m 1, integral_cos_mul_sin m 2]
  have hm0 : m ≠ 0 := hm.ne'
  rw [ite_eq_right hm0]
  split_ifs <;> ring

/-- Erratum #2 witness on `h(x) = ε cos(2π x / L + θ)`: `firstOrderShiftExact` matches
`firstOrderShiftAvg` for all `m ≥ 3`, while at `θ = 0, ε ≠ 0, a ≠ 0, 1 + σ₁ ≠ 0, 0 < n`, both
`m = 1` and `m = 2` give strictly different shifts. -/
theorem firstOrderShift_sinusoidal_modes {L a σ₁ ε θ : ℝ} {n : ℕ}
    (hL : L ≠ 0) (ha : a ≠ 0) (hσ₁ : 1 + σ₁ ≠ 0) (hn : 0 < n) (hε : ε ≠ 0) :
    let h : ℝ → ℝ := fun x ↦ ε * Real.cos (2 * Real.pi * x / L + θ)
    (∀ m : ℕ, 3 ≤ m →
      firstOrderShiftExact σ₁ (roughPerturbationPotential L a h) n m =
        firstOrderShiftAvg σ₁ (roughPerturbationPotential L a h) n) ∧
    (let h0 : ℝ → ℝ := fun x ↦ ε * Real.cos (2 * Real.pi * x / L)
     firstOrderShiftExact σ₁ (roughPerturbationPotential L a h0) n 1 ≠
       firstOrderShiftAvg σ₁ (roughPerturbationPotential L a h0) n ∧
     firstOrderShiftExact σ₁ (roughPerturbationPotential L a h0) n 2 ≠
       firstOrderShiftAvg σ₁ (roughPerturbationPotential L a h0) n) := by
  intro h
  have hint : ∀ ψ₀ : ℝ, IntervalIntegrable
      (roughPerturbationPotential L a (fun x ↦ ε * Real.cos (2 * Real.pi * x / L + ψ₀)))
      MeasureTheory.volume 0 1 := fun ψ₀ ↦ by
    have heq : roughPerturbationPotential L a (fun x ↦ ε * Real.cos (2 * Real.pi * x / L + ψ₀)) =
        fun u ↦ 2 * (ε * Real.cos (2 * Real.pi * (u * L) / L + ψ₀)) / a ^ 3 -
          3 * (ε * Real.cos (2 * Real.pi * (u * L) / L + ψ₀)) ^ 2 / a ^ 4 := by
      ext u; exact roughPerturbationPotential_apply L a _ u
    rw [heq]
    exact Continuous.intervalIntegrable (by fun_prop) 0 1
  refine ⟨fun m hm ↦ ?_, ?_⟩
  · refine firstOrderShiftExact_eq_avg_of_cos_orthog hn m (hint θ) ?_
    rw [integral_cos_mul_roughPerturb_sinusoidal hL (by omega : 0 < m)]
    have h1 : m ≠ 1 := by omega
    have h2 : m ≠ 2 := by omega
    rw [ite_eq_right h1, ite_eq_right h2, sub_zero]
  · intro h0
    have h0eq : h0 = fun x ↦ ε * Real.cos (2 * Real.pi * x / L + 0) := by ext x; simp [h0]
    have hM0 : IntervalIntegrable (roughPerturbationPotential L a h0)
        MeasureTheory.volume 0 1 := by
      rw [h0eq]; exact hint 0
    have hpref : (((n : ℝ) * Real.pi) ^ 2 / (1 + σ₁)) ≠ 0 :=
      div_ne_zero (pow_ne_zero 2 (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') Real.pi_ne_zero)) hσ₁
    constructor
    · intro heq
      have hsub := firstOrderShiftExact_sub_avg (σ₁ := σ₁) hn 1 hM0
      rw [heq, sub_self, h0eq, integral_cos_mul_roughPerturb_sinusoidal hL zero_lt_one] at hsub
      simp only [↓reduceIte, OfNat.one_ne_ofNat, Real.cos_zero, mul_one, sub_zero] at hsub
      exact mul_ne_zero hpref (div_ne_zero hε (pow_ne_zero 3 ha)) hsub.symm
    · intro heq
      have hsub := firstOrderShiftExact_sub_avg (σ₁ := σ₁) hn 2 hM0
      rw [heq, sub_self, h0eq, integral_cos_mul_roughPerturb_sinusoidal hL (by norm_num)] at hsub
      simp only [OfNat.ofNat_ne_one, ↓reduceIte, mul_zero, Real.cos_zero, mul_one,
        zero_sub] at hsub
      have hnz : -(3 * ε ^ 2 / (4 * a ^ 4)) ≠ 0 :=
        neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hε))
          (mul_ne_zero (by norm_num) (pow_ne_zero 4 ha)))
      exact mul_ne_zero hpref hnz hsub.symm

end FirstOrderPerturbation

section TotalEigenvaluesAndR12

/-- Paper's Eq. (2.16) total parallel eigenvalue. -/
def totalEigenParPaper (L a σ₁ σ₂ : ℝ) (M : ℝ → ℝ) (n m : ℕ) : ℝ :=
  (((n : ℝ) * Real.pi / a) ^ 2 + (1 - σ₂) ^ 2 * ((m : ℝ) * Real.pi / L) ^ 2 -
    ((n : ℝ) * Real.pi) ^ 2 * ∫ u in (0 : ℝ)..1, roughPerturbPar M u) / (1 + σ₁)
theorem totalEigenParPaper_def (L a σ₁ σ₂ : ℝ) (M : ℝ → ℝ) (n m : ℕ) :
    totalEigenParPaper L a σ₁ σ₂ M n m =
      (((n : ℝ) * Real.pi / a) ^ 2 + (1 - σ₂) ^ 2 * ((m : ℝ) * Real.pi / L) ^ 2 -
        ((n : ℝ) * Real.pi) ^ 2 * ∫ u in (0 : ℝ)..1, roughPerturbPar M u) / (1 + σ₁) := by rfl
@[simp, grind =] theorem totalEigenParPaper_apply (L a σ₁ σ₂ : ℝ) (M : ℝ → ℝ) (n m : ℕ) :
    totalEigenParPaper L a σ₁ σ₂ M n m =
      (((n : ℝ) * Real.pi / a) ^ 2 + (1 - σ₂) ^ 2 * ((m : ℝ) * Real.pi / L) ^ 2 -
        ((n : ℝ) * Real.pi) ^ 2 * ∫ u in (0 : ℝ)..1, roughPerturbPar M u) / (1 + σ₁) := by rfl

/-- Paper's Eq. (2.17) total perpendicular eigenvalue. -/
def totalEigenPerpPaper (L a σ₁ σ₂ : ℝ) (M : ℝ → ℝ) (n m : ℕ) : ℝ :=
  ((1 - σ₂) ^ 2 * ((n : ℝ) * Real.pi / a) ^ 2 + ((m : ℝ) * Real.pi / L) ^ 2 -
    ((n : ℝ) * Real.pi) ^ 2 * ∫ u in (0 : ℝ)..1, roughPerturbPerp σ₂ M u) / (1 + σ₁)
theorem totalEigenPerpPaper_def (L a σ₁ σ₂ : ℝ) (M : ℝ → ℝ) (n m : ℕ) :
    totalEigenPerpPaper L a σ₁ σ₂ M n m =
      ((1 - σ₂) ^ 2 * ((n : ℝ) * Real.pi / a) ^ 2 + ((m : ℝ) * Real.pi / L) ^ 2 -
        ((n : ℝ) * Real.pi) ^ 2 * ∫ u in (0 : ℝ)..1, roughPerturbPerp σ₂ M u) / (1 + σ₁) := by
  rfl
@[simp, grind =] theorem totalEigenPerpPaper_apply (L a σ₁ σ₂ : ℝ) (M : ℝ → ℝ) (n m : ℕ) :
    totalEigenPerpPaper L a σ₁ σ₂ M n m =
      ((1 - σ₂) ^ 2 * ((n : ℝ) * Real.pi / a) ^ 2 + ((m : ℝ) * Real.pi / L) ^ 2 -
        ((n : ℝ) * Real.pi) ^ 2 * ∫ u in (0 : ℝ)..1, roughPerturbPerp σ₂ M u) / (1 + σ₁) := by
  rfl

/-- Operator-consistent averaged total parallel eigenvalue (with `(1 - σ₂)`). -/
def totalEigenParCorr (L a σ₁ σ₂ : ℝ) (M : ℝ → ℝ) (n m : ℕ) : ℝ :=
  (((n : ℝ) * Real.pi / a) ^ 2 + (1 - σ₂) * ((m : ℝ) * Real.pi / L) ^ 2 -
    ((n : ℝ) * Real.pi) ^ 2 * ∫ u in (0 : ℝ)..1, roughPerturbPar M u) / (1 + σ₁)
theorem totalEigenParCorr_def (L a σ₁ σ₂ : ℝ) (M : ℝ → ℝ) (n m : ℕ) :
    totalEigenParCorr L a σ₁ σ₂ M n m =
      (((n : ℝ) * Real.pi / a) ^ 2 + (1 - σ₂) * ((m : ℝ) * Real.pi / L) ^ 2 -
        ((n : ℝ) * Real.pi) ^ 2 * ∫ u in (0 : ℝ)..1, roughPerturbPar M u) / (1 + σ₁) := by rfl
@[simp, grind =] theorem totalEigenParCorr_apply (L a σ₁ σ₂ : ℝ) (M : ℝ → ℝ) (n m : ℕ) :
    totalEigenParCorr L a σ₁ σ₂ M n m =
      (((n : ℝ) * Real.pi / a) ^ 2 + (1 - σ₂) * ((m : ℝ) * Real.pi / L) ^ 2 -
        ((n : ℝ) * Real.pi) ^ 2 * ∫ u in (0 : ℝ)..1, roughPerturbPar M u) / (1 + σ₁) := by rfl

/-- Operator-consistent averaged total perpendicular eigenvalue (with `(1 - σ₂)`). -/
def totalEigenPerpCorr (L a σ₁ σ₂ : ℝ) (M : ℝ → ℝ) (n m : ℕ) : ℝ :=
  ((1 - σ₂) * ((n : ℝ) * Real.pi / a) ^ 2 + ((m : ℝ) * Real.pi / L) ^ 2 -
    ((n : ℝ) * Real.pi) ^ 2 * ∫ u in (0 : ℝ)..1, roughPerturbPerp σ₂ M u) / (1 + σ₁)
theorem totalEigenPerpCorr_def (L a σ₁ σ₂ : ℝ) (M : ℝ → ℝ) (n m : ℕ) :
    totalEigenPerpCorr L a σ₁ σ₂ M n m =
      ((1 - σ₂) * ((n : ℝ) * Real.pi / a) ^ 2 + ((m : ℝ) * Real.pi / L) ^ 2 -
        ((n : ℝ) * Real.pi) ^ 2 * ∫ u in (0 : ℝ)..1, roughPerturbPerp σ₂ M u) / (1 + σ₁) := by
  rfl
@[simp, grind =] theorem totalEigenPerpCorr_apply (L a σ₁ σ₂ : ℝ) (M : ℝ → ℝ) (n m : ℕ) :
    totalEigenPerpCorr L a σ₁ σ₂ M n m =
      ((1 - σ₂) * ((n : ℝ) * Real.pi / a) ^ 2 + ((m : ℝ) * Real.pi / L) ^ 2 -
        ((n : ℝ) * Real.pi) ^ 2 * ∫ u in (0 : ℝ)..1, roughPerturbPerp σ₂ M u) / (1 + σ₁) := by
  rfl

/-- Exact first-order parallel eigenvalue using `firstOrderShiftExact`. -/
def totalEigenParExact (L a σ₁ σ₂ : ℝ) (M : ℝ → ℝ) (n m : ℕ) : ℝ :=
  zeroOrderEigenParCorr L a σ₁ σ₂ n m + firstOrderShiftExact σ₁ (roughPerturbPar M) n m
theorem totalEigenParExact_def (L a σ₁ σ₂ : ℝ) (M : ℝ → ℝ) (n m : ℕ) :
    totalEigenParExact L a σ₁ σ₂ M n m =
      zeroOrderEigenParCorr L a σ₁ σ₂ n m + firstOrderShiftExact σ₁ (roughPerturbPar M) n m := by
  rfl
@[simp, grind =] theorem totalEigenParExact_apply (L a σ₁ σ₂ : ℝ) (M : ℝ → ℝ) (n m : ℕ) :
    totalEigenParExact L a σ₁ σ₂ M n m =
      zeroOrderEigenParCorr L a σ₁ σ₂ n m + firstOrderShiftExact σ₁ (roughPerturbPar M) n m := by
  rfl

/-- Exact first-order perpendicular eigenvalue using `firstOrderShiftExact`. -/
def totalEigenPerpExact (L a σ₁ σ₂ : ℝ) (M : ℝ → ℝ) (n m : ℕ) : ℝ :=
  zeroOrderEigenPerpCorr L a σ₁ σ₂ n m + firstOrderShiftExact σ₁ (roughPerturbPerp σ₂ M) n m
theorem totalEigenPerpExact_def (L a σ₁ σ₂ : ℝ) (M : ℝ → ℝ) (n m : ℕ) :
    totalEigenPerpExact L a σ₁ σ₂ M n m =
      zeroOrderEigenPerpCorr L a σ₁ σ₂ n m +
        firstOrderShiftExact σ₁ (roughPerturbPerp σ₂ M) n m := by rfl
@[simp, grind =] theorem totalEigenPerpExact_apply (L a σ₁ σ₂ : ℝ) (M : ℝ → ℝ) (n m : ℕ) :
    totalEigenPerpExact L a σ₁ σ₂ M n m =
      zeroOrderEigenPerpCorr L a σ₁ σ₂ n m +
        firstOrderShiftExact σ₁ (roughPerturbPerp σ₂ M) n m := by rfl

/-- When the `cos(2 m π u)` moment vanishes, `totalEigenParExact` agrees with
`totalEigenParCorr`. -/
theorem totalEigenParExact_eq_corr_of_cos_orthog {L a σ₁ σ₂ : ℝ} {M : ℝ → ℝ} {n : ℕ}
    (hn : 0 < n) (m : ℕ) (hM : IntervalIntegrable M MeasureTheory.volume 0 1)
    (horth : ∫ u in (0 : ℝ)..1, Real.cos (2 * (m : ℝ) * Real.pi * u) * M u = 0) :
    totalEigenParExact L a σ₁ σ₂ M n m = totalEigenParCorr L a σ₁ σ₂ M n m := by
  have hpar : roughPerturbPar M = M := by ext u; rfl
  rw [totalEigenParExact_apply, totalEigenParCorr_apply, hpar,
    firstOrderShiftExact_eq_avg_of_cos_orthog hn m hM horth,
    zeroOrderEigenParCorr_apply, firstOrderShiftAvg_apply]
  ring

/-- When the `cos(2 m π u)` moment vanishes, `totalEigenPerpExact` agrees with
`totalEigenPerpCorr`. -/
theorem totalEigenPerpExact_eq_corr_of_cos_orthog {L a σ₁ σ₂ : ℝ} {M : ℝ → ℝ} {n : ℕ}
    (hn : 0 < n) (m : ℕ) (hM : IntervalIntegrable M MeasureTheory.volume 0 1)
    (horth : ∫ u in (0 : ℝ)..1, Real.cos (2 * (m : ℝ) * Real.pi * u) * M u = 0) :
    totalEigenPerpExact L a σ₁ σ₂ M n m = totalEigenPerpCorr L a σ₁ σ₂ M n m := by
  have hperp : roughPerturbPerp σ₂ M = fun u ↦ (1 - σ₂) * M u := by
    ext u; exact roughPerturbPerp_apply σ₂ M u
  have hM' : IntervalIntegrable (roughPerturbPerp σ₂ M) MeasureTheory.volume 0 1 := by
    rw [hperp]; exact hM.const_mul (1 - σ₂)
  have horth' : ∫ u in (0 : ℝ)..1,
      Real.cos (2 * (m : ℝ) * Real.pi * u) * roughPerturbPerp σ₂ M u = 0 := by
    have heq : (fun u ↦ Real.cos (2 * (m : ℝ) * Real.pi * u) * roughPerturbPerp σ₂ M u) =
        fun u ↦ (1 - σ₂) * (Real.cos (2 * (m : ℝ) * Real.pi * u) * M u) := by
      ext u; simp [roughPerturbPerp_apply]; ring
    rw [heq, intervalIntegral.integral_const_mul, horth, mul_zero]
  rw [totalEigenPerpExact_apply, totalEigenPerpCorr_apply,
    firstOrderShiftExact_eq_avg_of_cos_orthog hn m hM' horth',
    zeroOrderEigenPerpCorr_apply, firstOrderShiftAvg_apply]
  ring

/-- Spectral coefficient `r_{1, ∥} = π^2 (1/a^2 - ∫ M_∥)`. -/
def r1Par (M : ℝ → ℝ) (a : ℝ) : ℝ :=
  Real.pi ^ 2 * (1 / a ^ 2 - ∫ u in (0 : ℝ)..1, roughPerturbPar M u)
theorem r1Par_def (M : ℝ → ℝ) (a : ℝ) :
    r1Par M a = Real.pi ^ 2 * (1 / a ^ 2 - ∫ u in (0 : ℝ)..1, roughPerturbPar M u) := by rfl
@[simp, grind =] theorem r1Par_apply (M : ℝ → ℝ) (a : ℝ) :
    r1Par M a = Real.pi ^ 2 * (1 / a ^ 2 - ∫ u in (0 : ℝ)..1, roughPerturbPar M u) := by rfl

/-- Paper's `r_{2, ∥} = (1 - σ₂)^2 (π / L)^2`. -/
def r2ParPaper (L σ₂ : ℝ) : ℝ := (1 - σ₂) ^ 2 * (Real.pi / L) ^ 2
theorem r2ParPaper_def (L σ₂ : ℝ) :
    r2ParPaper L σ₂ = (1 - σ₂) ^ 2 * (Real.pi / L) ^ 2 := by rfl
@[simp, grind =] theorem r2ParPaper_apply (L σ₂ : ℝ) :
    r2ParPaper L σ₂ = (1 - σ₂) ^ 2 * (Real.pi / L) ^ 2 := by rfl

/-- Operator-consistent `r_{2, ∥} = (1 - σ₂) (π / L)^2`. -/
def r2ParCorr (L σ₂ : ℝ) : ℝ := (1 - σ₂) * (Real.pi / L) ^ 2
theorem r2ParCorr_def (L σ₂ : ℝ) :
    r2ParCorr L σ₂ = (1 - σ₂) * (Real.pi / L) ^ 2 := by rfl
@[simp, grind =] theorem r2ParCorr_apply (L σ₂ : ℝ) :
    r2ParCorr L σ₂ = (1 - σ₂) * (Real.pi / L) ^ 2 := by rfl

/-- Paper's `r_{1, ⊥} = π^2 ((1 - σ₂)^2 / a^2 - ∫ M_⊥)`. -/
def r1PerpPaper (σ₂ : ℝ) (M : ℝ → ℝ) (a : ℝ) : ℝ :=
  Real.pi ^ 2 * ((1 - σ₂) ^ 2 / a ^ 2 - ∫ u in (0 : ℝ)..1, roughPerturbPerp σ₂ M u)
theorem r1PerpPaper_def (σ₂ : ℝ) (M : ℝ → ℝ) (a : ℝ) :
    r1PerpPaper σ₂ M a =
      Real.pi ^ 2 * ((1 - σ₂) ^ 2 / a ^ 2 - ∫ u in (0 : ℝ)..1, roughPerturbPerp σ₂ M u) := by
  rfl
@[simp, grind =] theorem r1PerpPaper_apply (σ₂ : ℝ) (M : ℝ → ℝ) (a : ℝ) :
    r1PerpPaper σ₂ M a =
      Real.pi ^ 2 * ((1 - σ₂) ^ 2 / a ^ 2 - ∫ u in (0 : ℝ)..1, roughPerturbPerp σ₂ M u) := by
  rfl

/-- Operator-consistent `r_{1, ⊥} = π^2 ((1 - σ₂) / a^2 - ∫ M_⊥)`. -/
def r1PerpCorr (σ₂ : ℝ) (M : ℝ → ℝ) (a : ℝ) : ℝ :=
  Real.pi ^ 2 * ((1 - σ₂) / a ^ 2 - ∫ u in (0 : ℝ)..1, roughPerturbPerp σ₂ M u)
theorem r1PerpCorr_def (σ₂ : ℝ) (M : ℝ → ℝ) (a : ℝ) :
    r1PerpCorr σ₂ M a =
      Real.pi ^ 2 * ((1 - σ₂) / a ^ 2 - ∫ u in (0 : ℝ)..1, roughPerturbPerp σ₂ M u) := by rfl
@[simp, grind =] theorem r1PerpCorr_apply (σ₂ : ℝ) (M : ℝ → ℝ) (a : ℝ) :
    r1PerpCorr σ₂ M a =
      Real.pi ^ 2 * ((1 - σ₂) / a ^ 2 - ∫ u in (0 : ℝ)..1, roughPerturbPerp σ₂ M u) := by rfl

/-- Spectral coefficient `r_{2, ⊥} = (π / L)^2`. -/
def r2Perp (L : ℝ) : ℝ := (Real.pi / L) ^ 2
theorem r2Perp_def (L : ℝ) : r2Perp L = (Real.pi / L) ^ 2 := by rfl
@[simp, grind =] theorem r2Perp_apply (L : ℝ) : r2Perp L = (Real.pi / L) ^ 2 := by rfl

/-- `r₁, r₂` factorization of `totalEigenParPaper`. -/
theorem totalEigenParPaper_eq_r1_r2 (L a σ₁ σ₂ : ℝ) (M : ℝ → ℝ) (n m : ℕ) :
    totalEigenParPaper L a σ₁ σ₂ M n m =
      (r1Par M a * (n : ℝ) ^ 2 + r2ParPaper L σ₂ * (m : ℝ) ^ 2) / (1 + σ₁) := by
  simp only [totalEigenParPaper_apply, r1Par_apply, r2ParPaper_apply]; ring

/-- `r₁, r₂` factorization of `totalEigenPerpPaper`. -/
theorem totalEigenPerpPaper_eq_r1_r2 (L a σ₁ σ₂ : ℝ) (M : ℝ → ℝ) (n m : ℕ) :
    totalEigenPerpPaper L a σ₁ σ₂ M n m =
      (r1PerpPaper σ₂ M a * (n : ℝ) ^ 2 + r2Perp L * (m : ℝ) ^ 2) / (1 + σ₁) := by
  simp only [totalEigenPerpPaper_apply, r1PerpPaper_apply, r2Perp_apply]; ring

/-- `r₁, r₂` factorization of `totalEigenParCorr`. -/
theorem totalEigenParCorr_eq_r1_r2 (L a σ₁ σ₂ : ℝ) (M : ℝ → ℝ) (n m : ℕ) :
    totalEigenParCorr L a σ₁ σ₂ M n m =
      (r1Par M a * (n : ℝ) ^ 2 + r2ParCorr L σ₂ * (m : ℝ) ^ 2) / (1 + σ₁) := by
  simp only [totalEigenParCorr_apply, r1Par_apply, r2ParCorr_apply]; ring

/-- `r₁, r₂` factorization of `totalEigenPerpCorr`. -/
theorem totalEigenPerpCorr_eq_r1_r2 (L a σ₁ σ₂ : ℝ) (M : ℝ → ℝ) (n m : ℕ) :
    totalEigenPerpCorr L a σ₁ σ₂ M n m =
      (r1PerpCorr σ₂ M a * (n : ℝ) ^ 2 + r2Perp L * (m : ℝ) ^ 2) / (1 + σ₁) := by
  simp only [totalEigenPerpCorr_apply, r1PerpCorr_apply, r2Perp_apply]; ring

end TotalEigenvaluesAndR12

end Papers.arxiv_2404_13187
