module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Padilla, Robert G. C. Smith,
   "Smoothed asymptotics: from number theory to QFT", arXiv:2401.10981 (v2),
   https://arxiv.org/abs/2401.10981. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2401_10981.Defs
public import Papers.arxiv_2401_10981.GaugeInvariance
public import Papers.arxiv_2401_10981.IrreducibleLoopIntegrals

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
import TauCeti.RepresentationTheory.Spin.Structure

/-!
# Fermion Vacuum Polarisation and Generalised Ward Identities

Formalizes Appendix A (`QFT1PRDv1revised.tex`, lines 590–616) of Padilla and Smith
(`arXiv:2401.10981v2`): 4D Dirac Clifford representation and trace identities
(`minkowskiInnerℂ_comm`), Feynman-parameter shift decomposition, regularized fermion vacuum
polarisation `vacPolFermionReg`, exact gauge cancellation of the logarithmic $J_0$ transverse term,
and sufficiency of `WuCond1 (-1) η₂ θ₂` for the asymptotic Ward identities under standard Lean
axioms (converse necessity, exact equivalences, and full-prefactor statements are in
`VacuumPolarisationWard`).

## Source correspondence

- `QFT1PRDv1revised.tex` (`arXiv:2401.10981v2`):
  Appendix A (lines 590–616).

## Formalization Notes

The regularised vacuum-polarisation formula (line 603) corrects the third term in the
ILI-decomposed formula (line 597) from $I_2(\mathcal{M})$ to $I_0(\mathcal{M})$, and in
mostly-positive signature `(-, +, +, +)` the Feynman-shifted mass is
`feynmanMassSq m p x = m ^ 2 + x * (1 - x) * PseudoEuclidean.minkowskiInner p p`.
-/

public section

namespace Papers.arxiv_2401_10981

open MeasureTheory Filter Set Real
open scoped Topology BigOperators

/-! ### 1. 4D Minkowski Covector and Complexified Wick Helpers -/

section Minkowski4

/-- Lowering an index of a contravariant 4-vector: $u_\mu = g_{\mu\mu} u^\mu$. -/
def minkowskiLower (u : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  minkowskiMetricInv μ μ * u μ

theorem minkowskiLower_def :
    minkowskiLower = fun (u : Fin 4 → ℝ) (μ : Fin 4) ↦ minkowskiMetricInv μ μ * u μ := by rfl

@[simp] theorem minkowskiLower_apply (u : Fin 4 → ℝ) (μ : Fin 4) :
    minkowskiLower u μ = minkowskiMetricInv μ μ * u μ := by rfl

/-- `PseudoEuclidean.minkowskiInner u v` written as contraction $\sum_\mu u^\mu v_\mu$. -/
theorem minkowskiInner_eq_sum_mul_lower (u v : Fin 4 → ℝ) :
    PseudoEuclidean.minkowskiInner u v = ∑ μ : Fin 4, u μ * minkowskiLower v μ := by
  simp [PseudoEuclidean.minkowskiInner_apply, minkowskiLower_apply, Fin.sum_univ_four,
    PseudoEuclidean.minkowski13Sign_def]

/-- `PseudoEuclidean.minkowskiInner u v` written as contraction $\sum_\mu u_\mu v^\mu$. -/
theorem minkowskiInner_eq_sum_lower_mul (u v : Fin 4 → ℝ) :
    PseudoEuclidean.minkowskiInner u v = ∑ μ : Fin 4, minkowskiLower u μ * v μ := by
  simp [PseudoEuclidean.minkowskiInner_apply, minkowskiLower_apply, Fin.sum_univ_four,
    PseudoEuclidean.minkowski13Sign_def]

/-- Complexified covector index lowering $u_\mu = g_{\mu\mu} u^\mu$. -/
def minkowskiLowerℂ (u : Fin 4 → ℂ) (μ : Fin 4) : ℂ :=
  (minkowskiMetricInv μ μ : ℂ) * u μ

theorem minkowskiLowerℂ_def : minkowskiLowerℂ =
    fun (u : Fin 4 → ℂ) (μ : Fin 4) ↦ (minkowskiMetricInv μ μ : ℂ) * u μ := by rfl

@[simp] theorem minkowskiLowerℂ_apply (u : Fin 4 → ℂ) (μ : Fin 4) :
    minkowskiLowerℂ u μ = (minkowskiMetricInv μ μ : ℂ) * u μ := by rfl

theorem minkowskiLowerℂ_ofReal (u : Fin 4 → ℝ) (μ : Fin 4) :
    minkowskiLowerℂ (fun α ↦ (u α : ℂ)) μ = (minkowskiLower u μ : ℂ) := by
  simp [minkowskiLowerℂ_apply, minkowskiLower_apply]

/-- Complexified 4D mostly-positive Minkowski inner product. -/
def minkowskiInnerℂ (u v : Fin 4 → ℂ) : ℂ :=
  ∑ μ : Fin 4, (minkowskiMetricInv μ μ : ℂ) * u μ * v μ

theorem minkowskiInnerℂ_def : minkowskiInnerℂ =
    fun u v : Fin 4 → ℂ ↦ ∑ μ : Fin 4, (minkowskiMetricInv μ μ : ℂ) * u μ * v μ := by rfl

@[simp] theorem minkowskiInnerℂ_apply (u v : Fin 4 → ℂ) :
    minkowskiInnerℂ u v = ∑ μ : Fin 4, (minkowskiMetricInv μ μ : ℂ) * u μ * v μ := by rfl

theorem minkowskiInnerℂ_comm (u v : Fin 4 → ℂ) : minkowskiInnerℂ u v = minkowskiInnerℂ v u :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

theorem minkowskiInnerℂ_ofReal (u v : Fin 4 → ℝ) :
    minkowskiInnerℂ (fun α ↦ (u α : ℂ)) (fun α ↦ (v α : ℂ)) =
      (PseudoEuclidean.minkowskiInner u v : ℂ) := by
  simp [minkowskiInnerℂ_apply, PseudoEuclidean.minkowskiInner_apply, Fin.sum_univ_four,
    PseudoEuclidean.minkowski13Sign_def]

/-- Wick-rotated 4-momentum vector $q_W^\mu = \mathrm{wickMomentum}\,\mu\,q$ on
`EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def wickVec (q : EuclideanSpace ℝ (Fin 4)) (μ : Fin 4) : ℂ :=
  wickMomentum μ q

theorem wickVec_def :
    wickVec = fun (q : EuclideanSpace ℝ (Fin 4)) (μ : Fin 4) ↦ wickMomentum μ q := by rfl

@[simp] theorem wickVec_apply (q : EuclideanSpace ℝ (Fin 4)) (μ : Fin 4) :
    wickVec q μ = wickMomentum μ q := by rfl

theorem minkowskiInnerℂ_wickVec_self (q : EuclideanSpace ℝ (Fin 4)) :
    minkowskiInnerℂ (wickVec q) (wickVec q) = (‖q‖ ^ 2 : ℂ) := by
  simp only [minkowskiInnerℂ_apply, wickVec_apply, wickMomentum_apply]
  have hterm : ∀ μ : Fin 4, (minkowskiMetricInv μ μ : ℂ) * (wickFactor μ * (q μ : ℂ)) *
      (wickFactor μ * (q μ : ℂ)) = (q μ : ℂ) ^ 2 := fun μ ↦ by
    have h1 : (minkowskiMetricInv μ μ : ℂ) * (wickFactor μ * wickFactor μ) = 1 := by
      rw [wickFactor_mul_self]; fin_cases μ <;> simp [PseudoEuclidean.minkowski13Sign_def]
    linear_combination (q μ : ℂ) ^ 2 * h1
  simp_rw [hterm, ← Complex.ofReal_pow, ← Complex.ofReal_sum]
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]

end Minkowski4

/-! ### 2. Dirac Gamma Matrices and Trace Identities -/

section DiracAlgebra

/-- 4D mostly-positive Dirac Clifford relation
$\{\gamma_\mu, \gamma_\nu\} = -2 g_{\mu\nu} I_4$. -/
def IsDiracGamma (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  ∀ μ ν : Fin 4,
    γ μ * γ ν + γ ν * γ μ = (-2 * (minkowskiMetricInv μ ν : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ)

theorem isDiracGamma_def : IsDiracGamma = fun γ ↦ ∀ μ ν : Fin 4,
    γ μ * γ ν + γ ν * γ μ = (-2 * (minkowskiMetricInv μ ν : ℂ)) • 1 := by rfl

@[simp] theorem isDiracGamma_iff (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    IsDiracGamma γ ↔ ∀ μ ν : Fin 4,
      γ μ * γ ν + γ ν * γ μ =
        (-2 * (minkowskiMetricInv μ ν : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by rfl

private lemma minkowskiWeight_ne_zero (μ : Fin 4) : -(minkowskiMetricInv μ μ : ℂ) ≠ 0 := by
  simp only [minkowskiMetricInv_apply, ↓reduceIte, PseudoEuclidean.minkowski13Sign_def]
  fin_cases μ <;> norm_num

/-- Existence of a 4D complex matrix representation of the Dirac Clifford algebra via
`CliffordAlgebra.nonempty_algEquiv_matrix_of_finrank_eq_two_mul`. -/
theorem exists_isDiracGamma :
    ∃ γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ, IsDiracGamma γ := by
  let Q : QuadraticForm ℂ (Fin 4 → ℂ) :=
    QuadraticMap.weightedSumSquares ℂ (fun μ : Fin 4 ↦ -(minkowskiMetricInv μ μ : ℂ))
  have hQ : Q.Nondegenerate := QuadraticMap.nondegenerate_weightedSumSquares fun μ ↦
    (IsUnit.mk0 _ (minkowskiWeight_ne_zero μ)).isRegular
  obtain ⟨eAlg⟩ := CliffordAlgebra.nonempty_algEquiv_matrix_of_finrank_eq_two_mul (l := 2) hQ
    (by rw [Module.finrank_fin_fun])
  let e : Fin 4 → (Fin 4 → ℂ) := fun μ ↦ Pi.single μ 1
  refine ⟨fun μ ↦ eAlg (CliffordAlgebra.ι Q (e μ)), fun μ ν ↦ ?_⟩
  have hpolar : QuadraticMap.polar Q (e μ) (e ν) = -2 * (minkowskiMetricInv μ ν : ℂ) := by
    simp only [QuadraticMap.polar, Q, QuadraticMap.weightedSumSquares_apply, smul_eq_mul,
      Pi.add_apply, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single μ (fun i _ hi ↦ by simp [e, Pi.single_apply, hi])
      (fun h ↦ absurd (Finset.mem_univ μ) h)]
    by_cases h : μ = ν <;> simp [e, h, minkowskiMetricInv_apply]; ring
  have hmap := congrArg eAlg (CliffordAlgebra.ι_mul_ι_add_swap (Q := Q) (e μ) (e ν))
  rw [hpolar] at hmap
  rwa [map_add, map_mul, map_mul, AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one] at hmap

/-- Feynman slash $\slashed{v} = \sum_{\mu=0}^3 v^\mu \gamma_\mu$. -/
def diracSlash (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ μ : Fin 4, (v μ : ℂ) • γ μ

theorem diracSlash_def :
    diracSlash = fun (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 4 → ℝ) ↦
      ∑ μ : Fin 4, (v μ : ℂ) • γ μ := by rfl

@[simp] theorem diracSlash_apply (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 4 → ℝ) :
    diracSlash γ v = ∑ μ : Fin 4, (v μ : ℂ) • γ μ := by rfl

/-- Complexified Feynman slash $\slashed{v} = \sum_{\mu=0}^3 v^\mu \gamma_\mu$ for
$v : \mathrm{Fin}\,4 \to \mathbb{C}$. -/
def diracSlashℂ (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 4 → ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ μ : Fin 4, v μ • γ μ

theorem diracSlashℂ_def : diracSlashℂ = fun γ v ↦ ∑ μ : Fin 4, v μ • γ μ := by rfl

@[simp] theorem diracSlashℂ_apply (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 4 → ℂ) :
    diracSlashℂ γ v = ∑ μ : Fin 4, v μ • γ μ := by rfl

theorem diracSlashℂ_ofReal (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 4 → ℝ) :
    diracSlashℂ γ (fun μ ↦ (v μ : ℂ)) = diracSlash γ v := by rfl

/-- Chirality matrix $\gamma_5 = i \gamma_0 \gamma_1 \gamma_2 \gamma_3$. -/
def gamma5 (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Complex.I • (γ 0 * γ 1 * γ 2 * γ 3)

theorem gamma5_def : gamma5 = fun γ ↦ Complex.I • (γ 0 * γ 1 * γ 2 * γ 3) := by rfl

@[simp] theorem gamma5_apply (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    gamma5 γ = Complex.I • (γ 0 * γ 1 * γ 2 * γ 3) := by rfl

private lemma gamma_mul_self {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsDiracGamma γ) (μ : Fin 4) :
    γ μ * γ μ = (-(minkowskiMetricInv μ μ : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h := congrArg ((1 / 2 : ℂ) • ·) (hγ μ μ)
  rw [← two_smul ℂ (γ μ * γ μ), smul_smul, smul_smul] at h; simpa using h

private lemma gamma_mul_anticomm {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsDiracGamma γ) {μ ν : Fin 4} (h : μ ≠ ν) : γ μ * γ ν = -(γ ν * γ μ) :=
  eq_neg_of_add_eq_zero_left <| by simpa [minkowskiMetricInv_apply, h] using hγ μ ν

private lemma gamma_swap_sign {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsDiracGamma γ) (μ a : Fin 4) :
    γ μ * γ a = (if μ = a then (1 : ℂ) else -1) • (γ a * γ μ) := by
  split_ifs with h
  · subst h; simp
  · simpa using gamma_mul_anticomm hγ h

private lemma gamma_mul_prod0123 {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsDiracGamma γ) (μ : Fin 4) :
    γ μ * (γ 0 * γ 1 * γ 2 * γ 3) = -((γ 0 * γ 1 * γ 2 * γ 3) * γ μ) := by
  have hs := gamma_swap_sign hγ μ
  have hneg : (if μ = 0 then (1 : ℂ) else -1) * (if μ = 1 then 1 else -1) *
      (if μ = 2 then 1 else -1) * (if μ = 3 then 1 else -1) = -1 := by fin_cases μ <;> norm_num
  rw [show γ μ * (γ 0 * γ 1 * γ 2 * γ 3) = γ μ * (γ 0 * (γ 1 * (γ 2 * γ 3))) by simp [mul_assoc],
    ← mul_assoc (γ μ), hs 0, smul_mul_assoc, mul_assoc (γ 0), ← mul_assoc (γ μ), hs 1,
    smul_mul_assoc, mul_smul_comm, mul_assoc (γ 1), ← mul_assoc (γ μ), hs 2, smul_mul_assoc,
    mul_smul_comm, mul_smul_comm, mul_assoc (γ 2), hs 3]
  simp only [mul_smul_comm, smul_smul, ← mul_assoc, hneg, neg_one_smul]

/-- `gamma5` anticommutes with each Dirac matrix `γ μ`. -/
theorem gamma5_mul_gamma {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsDiracGamma γ) (μ : Fin 4) : gamma5 γ * γ μ = -(γ μ * gamma5 γ) := by
  have h := congrArg (Complex.I • ·) (gamma_mul_prod0123 hγ μ)
  simp only [gamma5_apply, smul_mul_assoc, mul_smul_comm, smul_neg] at h ⊢
  exact neg_eq_iff_eq_neg.mp h.symm

/-- `gamma5` squares to the identity matrix. -/
theorem gamma5_mul_gamma5 {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (hγ : IsDiracGamma γ) :
    gamma5 γ * gamma5 γ = (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  let P := γ 0 * γ 1 * γ 2 * γ 3
  have h00 : γ 0 * γ 0 = 1 := by simpa [minkowskiMetricInv_apply] using gamma_mul_self hγ 0
  have hii : ∀ {μ : Fin 4}, μ ≠ 0 → γ μ * γ μ = -1 := fun {μ} hμ ↦ by
    have hs : PseudoEuclidean.minkowski13Sign μ = 1 := by
      rw [PseudoEuclidean.minkowski13Sign_def]; fin_cases μ <;> simp_all
    simpa [minkowskiMetricInv_apply, hs] using gamma_mul_self hγ μ
  have hP0 : P * γ 0 = -(γ 1 * γ 2 * γ 3) := by
    rw [neg_eq_iff_eq_neg.mp (gamma_mul_prod0123 hγ 0).symm]
    simp only [← mul_assoc, h00, one_mul]
  have hsw : ∀ {a b : Fin 4}, a ≠ b → γ a * γ b = -(γ b * γ a) := fun h ↦ gamma_mul_anticomm hγ h
  have hPP : P * P = -1 := by
    calc P * P = -(γ 1 * γ 2 * (γ 3 * γ 1) * γ 2 * γ 3) := by
            rw [show P * P = (P * γ 0) * γ 1 * γ 2 * γ 3 by simp [P, mul_assoc], hP0]
            simp only [neg_mul, mul_assoc]
      _ = γ 1 * (γ 2 * γ 1) * γ 3 * γ 2 * γ 3 := by
            rw [hsw (by decide : (3 : Fin 4) ≠ 1)]; simp [mul_assoc]
      _ = -(γ 1 * γ 1 * γ 2 * (γ 3 * γ 2) * γ 3) := by
            rw [hsw (by decide : (2 : Fin 4) ≠ 1)]; simp [mul_assoc]
      _ = -((γ 2 * γ 2) * (γ 3 * γ 3)) := by
            rw [hii (by decide), hsw (by decide : (3 : Fin 4) ≠ 2)]; simp [mul_assoc]
      _ = -1 := by rw [hii (by decide), hii (by decide)]; simp
  rw [gamma5_apply, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I]
  change (-1 : ℂ) • (P * P) = 1; rw [hPP, neg_smul, one_smul, neg_neg]

private lemma trace_eq_zero_of_anticomm_gamma5 {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsDiracGamma γ) (A : Matrix (Fin 4) (Fin 4) ℂ)
    (hA : gamma5 γ * A = -(A * gamma5 γ)) : Matrix.trace A = 0 := by
  have hcyc : Matrix.trace A = -Matrix.trace A := calc
    Matrix.trace A = Matrix.trace ((gamma5 γ * gamma5 γ) * A) := by
      rw [gamma5_mul_gamma5 hγ, one_mul]
    _ = Matrix.trace ((gamma5 γ * A) * gamma5 γ) := by
      rw [mul_assoc, Matrix.trace_mul_comm]
    _ = -Matrix.trace A := by
      rw [hA, neg_mul, Matrix.trace_neg, mul_assoc, gamma5_mul_gamma5 hγ, mul_one]
  linear_combination (1 / 2 : ℂ) * hcyc

/-- Trace of a single Dirac matrix vanishes in any representation. -/
theorem trace_gamma_eq_zero {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsDiracGamma γ) (μ : Fin 4) : Matrix.trace (γ μ) = 0 :=
  trace_eq_zero_of_anticomm_gamma5 hγ (γ μ) (gamma5_mul_gamma hγ μ)

/-- Trace of a product of two Dirac matrices:
$\mathrm{Tr}(\gamma_\mu \gamma_\nu) = -4 g_{\mu\nu}$. -/
theorem trace_gamma_mul_gamma {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsDiracGamma γ) (μ ν : Fin 4) :
    Matrix.trace (γ μ * γ ν) = -4 * (minkowskiMetricInv μ ν : ℂ) := by
  have htr := congrArg Matrix.trace (hγ μ ν)
  rw [Matrix.trace_add, Matrix.trace_mul_comm (γ ν) (γ μ), ← two_mul,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at htr
  simp only [smul_eq_mul, Nat.cast_ofNat] at htr; linear_combination (1 / 2 : ℂ) * htr

/-- Trace of a product of three Dirac matrices vanishes in any representation. -/
theorem trace_gamma_mul3_eq_zero {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsDiracGamma γ) (μ ν ρ : Fin 4) :
    Matrix.trace (γ μ * γ ν * γ ρ) = 0 := by
  refine trace_eq_zero_of_anticomm_gamma5 hγ (γ μ * γ ν * γ ρ) ?_
  rw [← mul_assoc (gamma5 γ) (γ μ * γ ν) (γ ρ), ← mul_assoc (gamma5 γ) (γ μ) (γ ν),
    gamma5_mul_gamma hγ μ]
  simp only [neg_mul, mul_assoc]
  rw [← mul_assoc (gamma5 γ) (γ ν) (γ ρ), gamma5_mul_gamma hγ ν]
  simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
  rw [gamma5_mul_gamma hγ ρ]; simp only [mul_neg, ← mul_assoc]

/-- Trace of a product of four Dirac matrices:
$\mathrm{Tr}(\gamma_\mu \gamma_\nu \gamma_\rho \gamma_\sigma) =
4 (g_{\mu\nu} g_{\rho\sigma} - g_{\mu\rho} g_{\nu\sigma} + g_{\mu\sigma} g_{\nu\rho})$. -/
theorem trace_gamma_mul4 {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsDiracGamma γ) (μ ν ρ σ : Fin 4) :
    Matrix.trace (γ μ * γ ν * γ ρ * γ σ) =
      4 * ((minkowskiMetricInv μ ν * minkowskiMetricInv ρ σ -
        minkowskiMetricInv μ ρ * minkowskiMetricInv ν σ +
        minkowskiMetricInv μ σ * minkowskiMetricInv ν ρ : ℝ) : ℂ) := by
  let g : Fin 4 → Fin 4 → ℂ := fun a b ↦ (minkowskiMetricInv a b : ℂ)
  have hswap : ∀ a b : Fin 4,
      γ a * γ b = (-2 * g a b) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - γ b * γ a :=
    fun a b ↦ eq_sub_of_add_eq (hγ a b)
  have hmat : γ μ * γ ν * γ ρ * γ σ = (-2 * g μ ν) • (γ ρ * γ σ) +
      (2 * g μ ρ) • (γ ν * γ σ) - (2 * g μ σ) • (γ ν * γ ρ) - (γ ν * γ ρ * γ σ) * γ μ := by
    rw [hswap μ ν]; simp only [sub_mul, smul_mul_assoc, one_mul, mul_assoc]
    rw [← mul_assoc (γ μ), hswap μ ρ]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_neg, neg_smul,
      neg_mul, mul_assoc]
    rw [hswap μ σ]; simp only [mul_sub, mul_neg, neg_mul, mul_smul_comm, mul_one, neg_smul]; abel
  have htr := congrArg Matrix.trace hmat
  rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_mul_comm (γ ν * γ ρ * γ σ) (γ μ), ← mul_assoc, ← mul_assoc,
    trace_gamma_mul_gamma hγ ρ σ, trace_gamma_mul_gamma hγ ν σ,
    trace_gamma_mul_gamma hγ ν ρ] at htr
  simp only [smul_eq_mul, g, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul] at htr ⊢
  linear_combination (1 / 2 : ℂ) * htr

/-- Complexified Dirac trace identity for the fermion vacuum polarisation numerator in
line 593. -/
theorem trace_diracVacuumNumeratorℂ {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsDiracGamma γ) (m : ℂ) (k p : Fin 4 → ℂ) (μ ν : Fin 4) :
    Matrix.trace (γ μ * (diracSlashℂ γ k + m • 1) * γ ν *
        (diracSlashℂ γ (k + p) + m • 1)) =
      (4 : ℂ) *
        (2 * minkowskiLowerℂ k μ * minkowskiLowerℂ k ν +
          minkowskiLowerℂ k μ * minkowskiLowerℂ p ν +
          minkowskiLowerℂ p μ * minkowskiLowerℂ k ν -
          (minkowskiMetricInv μ ν : ℂ) *
            (minkowskiInnerℂ k k + minkowskiInnerℂ k p + m ^ 2)) := by
  have hexp : γ μ * (diracSlashℂ γ k + m • 1) * γ ν * (diracSlashℂ γ (k + p) + m • 1) =
      γ μ * diracSlashℂ γ k * γ ν * diracSlashℂ γ (k + p) +
        m • (γ μ * diracSlashℂ γ k * γ ν) + m • (γ μ * γ ν * diracSlashℂ γ (k + p)) +
        (m * m) • (γ μ * γ ν) := by
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul, mul_one,
      mul_assoc]; abel
  have htr1 : Matrix.trace (γ μ * diracSlashℂ γ k * γ ν) = 0 := by
    simp [diracSlashℂ_apply, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum,
      trace_gamma_mul3_eq_zero hγ]
  have htr2 : Matrix.trace (γ μ * γ ν * diracSlashℂ γ (k + p)) = 0 := by
    simp [diracSlashℂ_apply, Finset.mul_sum, Matrix.trace_sum, trace_gamma_mul3_eq_zero hγ]
  have htr4 : Matrix.trace (γ μ * diracSlashℂ γ k * γ ν * diracSlashℂ γ (k + p)) =
      (4 : ℂ) * (minkowskiLowerℂ k μ * minkowskiLowerℂ (k + p) ν -
        (minkowskiMetricInv μ ν : ℂ) * minkowskiInnerℂ k (k + p) +
        minkowskiLowerℂ k ν * minkowskiLowerℂ (k + p) μ) := by
    simp only [diracSlashℂ_apply, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, trace_gamma_mul4 hγ]
    fin_cases μ <;> fin_cases ν <;>
      simp [minkowskiLowerℂ_apply, minkowskiInnerℂ_apply, Fin.sum_univ_four,
        PseudoEuclidean.minkowski13Sign_def] <;> ring
  rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_smul, htr1, htr2, htr4, trace_gamma_mul_gamma hγ μ ν]
  simp only [smul_eq_mul, mul_zero, add_zero, minkowskiLowerℂ_apply, minkowskiInnerℂ_apply,
    Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring

/-- Dirac trace identity for the fermion vacuum polarisation numerator in
line 593. -/
theorem trace_diracVacuumNumerator {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsDiracGamma γ) (m : ℝ) (k p : Fin 4 → ℝ) (μ ν : Fin 4) :
    Matrix.trace (γ μ * (diracSlash γ k + (m : ℂ) • 1) * γ ν *
        (diracSlash γ (k + p) + (m : ℂ) • 1)) =
      (4 : ℂ) *
        (((2 * minkowskiLower k μ * minkowskiLower k ν +
            minkowskiLower k μ * minkowskiLower p ν +
            minkowskiLower p μ * minkowskiLower k ν -
            minkowskiMetricInv μ ν *
              (PseudoEuclidean.minkowskiInner k k +
                PseudoEuclidean.minkowskiInner k p + m ^ 2) : ℝ) : ℂ)) := by
  have h := trace_diracVacuumNumeratorℂ hγ (m : ℂ) (fun α ↦ (k α : ℂ)) (fun α ↦ (p α : ℂ)) μ ν
  rw [show (fun α ↦ (k α : ℂ)) + (fun α ↦ (p α : ℂ)) = fun α ↦ ((k + p) α : ℂ) from
    funext fun _ ↦ (Complex.ofReal_add _ _).symm, diracSlashℂ_ofReal, diracSlashℂ_ofReal] at h
  simp only [minkowskiLowerℂ_ofReal, minkowskiInnerℂ_ofReal] at h; push_cast; exact h

end DiracAlgebra

/-! ### 3. Feynman Parameterization and Momentum-Shift Decomposition -/

section FeynmanParam

/-- Feynman-shifted mass parameter $M^2(x) = m^2 + x(1-x)p^2$ in mostly-positive signature. -/
def feynmanMassSq (m : ℝ) (p : Fin 4 → ℝ) (x : ℝ) : ℝ :=
  m ^ 2 + x * (1 - x) * PseudoEuclidean.minkowskiInner p p

theorem feynmanMassSq_def :
    feynmanMassSq = fun (m : ℝ) (p : Fin 4 → ℝ) (x : ℝ) ↦
      m ^ 2 + x * (1 - x) * PseudoEuclidean.minkowskiInner p p := by rfl

@[simp] theorem feynmanMassSq_apply (m : ℝ) (p : Fin 4 → ℝ) (x : ℝ) :
    feynmanMassSq m p x = m ^ 2 + x * (1 - x) * PseudoEuclidean.minkowskiInner p p := by rfl

/-- Feynman parameter identity $(AB)^{-1} = \int_0^1 ((1-x)A + xB)^{-2}\,dx$. -/
theorem feynman_param_inv_mul {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (A * B)⁻¹ = ∫ x in (0 : ℝ)..1, ((1 - x) * A + x * B) ^ (-2 : ℤ) := by
  let L : ℝ → ℝ := fun x ↦ (1 - x) * A + x * B
  have hL_pos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < L x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hxp
    · simpa [L] using hA
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hx.2) hA.le) (mul_pos hxp hB)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ t / (A * L t)) (L x ^ (-2 : ℤ)) x := fun x hx ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hx; have hLx : L x ≠ 0 := (hL_pos x hx).ne'
    have h1 := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).mul_const A
    have h2 := (hasDerivAt_id x).mul_const B
    have hL_deriv : HasDerivAt L ((0 - 1) * A + 1 * B) x := h1.add h2
    have hL_d : HasDerivAt L (B - A) x := by convert hL_deriv using 1; ring
    have hq := (hasDerivAt_id x).div (hL_d.const_mul A) (mul_ne_zero hA.ne' hLx)
    have hval : ((1 * (A * L x) - x * (A * (B - A))) / (A * L x) ^ 2) = L x ^ (-2 : ℤ) := by
      rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]
      field_simp [hA.ne', hLx]; simp only [L]; ring
    exact hval ▸ hq
  have hcont : ContinuousOn (fun x : ℝ ↦ L x ^ (-2 : ℤ)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)).continuousOn.zpow₀ _
      fun x hx ↦ Or.inl (hL_pos x hx).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]; simp [L]

private lemma minkowskiInnerℂ_feynman_denom_shift (m x : ℂ) (q p : Fin 4 → ℂ) :
    (1 - x) * (minkowskiInnerℂ (q - x • p) (q - x • p) + m ^ 2) +
      x * (minkowskiInnerℂ (q + (1 - x) • p) (q + (1 - x) • p) + m ^ 2) =
      minkowskiInnerℂ q q + (m ^ 2 + x * (1 - x) * minkowskiInnerℂ p p) := by
  simp only [minkowskiInnerℂ_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_four]; ring

/-- Complexified Wick-rotated Feynman denominator shift identity: the Feynman-parameterized
denominator at shifted Wick momentum `wickVec q` equals `(‖q‖ ^ 2 + feynmanMassSq m p x : ℂ)`. -/
theorem feynman_denom_shiftℂ (m x : ℝ) (q : EuclideanSpace ℝ (Fin 4)) (p : Fin 4 → ℝ) :
    (1 - (x : ℂ)) *
        (minkowskiInnerℂ (wickVec q - (x : ℂ) • fun α ↦ (p α : ℂ))
          (wickVec q - (x : ℂ) • fun α ↦ (p α : ℂ)) + (m : ℂ) ^ 2) +
      (x : ℂ) *
        (minkowskiInnerℂ (wickVec q + (1 - (x : ℂ)) • fun α ↦ (p α : ℂ))
          (wickVec q + (1 - (x : ℂ)) • fun α ↦ (p α : ℂ)) + (m : ℂ) ^ 2) =
      (‖q‖ ^ 2 + feynmanMassSq m p x : ℂ) := by
  have h := minkowskiInnerℂ_feynman_denom_shift (m : ℂ) (x : ℂ) (wickVec q) (fun α ↦ (p α : ℂ))
  rw [minkowskiInnerℂ_wickVec_self, minkowskiInnerℂ_ofReal] at h
  simpa [feynmanMassSq_apply] using h

/-- Feynman denominator completion of the square under $k = q - x p$. -/
theorem feynman_denom_shift (m x : ℝ) (q p : Fin 4 → ℝ) :
    (1 - x) * (PseudoEuclidean.minkowskiInner (q - x • p) (q - x • p) + m ^ 2) +
      x * (PseudoEuclidean.minkowskiInner (q - x • p + p) (q - x • p + p) + m ^ 2) =
      PseudoEuclidean.minkowskiInner q q + feynmanMassSq m p x := by
  simp only [PseudoEuclidean.minkowskiInner_apply, feynmanMassSq_apply, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Pre-shift Feynman parameterization of the two-propagator product via `feynman_param_inv_mul`
and `feynman_denom_shift` at `q = k + x • p`. -/
theorem feynman_propagator_prod_inv {m : ℝ} {k p : Fin 4 → ℝ}
    (hA : 0 < PseudoEuclidean.minkowskiInner k k + m ^ 2)
    (hB : 0 < PseudoEuclidean.minkowskiInner (k + p) (k + p) + m ^ 2) :
    ((PseudoEuclidean.minkowskiInner k k + m ^ 2) *
        (PseudoEuclidean.minkowskiInner (k + p) (k + p) + m ^ 2))⁻¹ =
      ∫ x in (0 : ℝ)..1,
        (PseudoEuclidean.minkowskiInner (k + x • p) (k + x • p) + feynmanMassSq m p x) ^
          (-2 : ℤ) := by
  rw [feynman_param_inv_mul hA hB]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hs := feynman_denom_shift m x (k + x • p) p; rw [add_sub_cancel_right] at hs; rw [hs]

/-- Pre-shift Feynman parameterization specialized to purely spatial momenta `k 0 = 0`,
`p 0 = 0` and nonzero mass `m ≠ 0`. -/
theorem feynman_propagator_prod_inv_spatial {m : ℝ} (hm : m ≠ 0) {k p : Fin 4 → ℝ}
    (hk0 : k 0 = 0) (hp0 : p 0 = 0) :
    ((PseudoEuclidean.minkowskiInner k k + m ^ 2) *
        (PseudoEuclidean.minkowskiInner (k + p) (k + p) + m ^ 2))⁻¹ =
      ∫ x in (0 : ℝ)..1,
        (PseudoEuclidean.minkowskiInner (k + x • p) (k + x • p) + feynmanMassSq m p x) ^
          (-2 : ℤ) := by
  have hpos : ∀ v : Fin 4 → ℝ, v 0 = 0 → 0 < PseudoEuclidean.minkowskiInner v v + m ^ 2 :=
    fun v hv ↦ by
      rw [PseudoEuclidean.minkowskiInner_apply, hv]
      nlinarith [sq_pos_of_ne_zero hm, sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  exact feynman_propagator_prod_inv (hpos k hk0) (hpos (k + p) (by simp [hk0, hp0]))

private lemma feynman_numerator_shift_complex {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsDiracGamma γ) (m x : ℂ) (q p : Fin 4 → ℂ) (μ ν : Fin 4) :
    Matrix.trace (γ μ * (diracSlashℂ γ (q - x • p) + m • 1) * γ ν *
        (diracSlashℂ γ (q + (1 - x) • p) + m • 1)) =
      (4 : ℂ) *
        (2 * minkowskiLowerℂ q μ * minkowskiLowerℂ q ν -
          (minkowskiMetricInv μ ν : ℂ) *
            (minkowskiInnerℂ q q + (m ^ 2 + x * (1 - x) * minkowskiInnerℂ p p)) +
          2 * x * (1 - x) *
            (minkowskiInnerℂ p p * (minkowskiMetricInv μ ν : ℂ) -
              minkowskiLowerℂ p μ * minkowskiLowerℂ p ν) +
          (1 - 2 * x) *
            (minkowskiLowerℂ q μ * minkowskiLowerℂ p ν +
              minkowskiLowerℂ p μ * minkowskiLowerℂ q ν -
              (minkowskiMetricInv μ ν : ℂ) * minkowskiInnerℂ q p)) := by
  rw [show q + (1 - x) • p = q - x • p + p from funext fun _ ↦ by simp; ring,
    trace_diracVacuumNumeratorℂ hγ m (q - x • p) p μ ν]
  congr 1; simp only [minkowskiLowerℂ_apply, minkowskiInnerℂ_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Fin.sum_univ_four]; ring

/-- Complexified Wick-rotated algebraic numerator shift identity at shifted momentum
`wickVec q - x • p`. -/
theorem feynman_numerator_shiftℂ {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsDiracGamma γ) (m x : ℝ) (q : EuclideanSpace ℝ (Fin 4)) (p : Fin 4 → ℝ)
    (μ ν : Fin 4) :
    Matrix.trace
        (γ μ * (diracSlashℂ γ (wickVec q - (x : ℂ) • fun α ↦ (p α : ℂ)) + (m : ℂ) • 1) *
          γ ν *
          (diracSlashℂ γ (wickVec q + (1 - (x : ℂ)) • fun α ↦ (p α : ℂ)) + (m : ℂ) • 1)) =
      (4 : ℂ) *
        (2 * minkowskiLowerℂ (wickVec q) μ * minkowskiLowerℂ (wickVec q) ν -
          (minkowskiMetricInv μ ν : ℂ) * ((‖q‖ ^ 2 + feynmanMassSq m p x : ℝ) : ℂ) +
          ((2 * x * (1 - x) *
            (PseudoEuclidean.minkowskiInner p p * minkowskiMetricInv μ ν -
              minkowskiLower p μ * minkowskiLower p ν) : ℝ) : ℂ) +
          (1 - 2 * (x : ℂ)) *
            (minkowskiLowerℂ (wickVec q) μ * (minkowskiLower p ν : ℂ) +
              (minkowskiLower p μ : ℂ) * minkowskiLowerℂ (wickVec q) ν -
              (minkowskiMetricInv μ ν : ℂ) *
                minkowskiInnerℂ (wickVec q) (fun α ↦ (p α : ℂ)))) := by
  have h := feynman_numerator_shift_complex hγ m x (wickVec q) (fun α ↦ (p α : ℂ)) μ ν
  rw [minkowskiInnerℂ_wickVec_self, minkowskiInnerℂ_ofReal] at h
  refine h.trans ?_; simp only [minkowskiLowerℂ_ofReal, feynmanMassSq_apply]; push_cast; ring

/-- Algebraic numerator shift identity at $k = q - x p$. -/
theorem feynman_numerator_shift {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hγ : IsDiracGamma γ) (m x : ℝ) (q p : Fin 4 → ℝ) (μ ν : Fin 4) :
    Matrix.trace (γ μ * (diracSlash γ (q - x • p) + (m : ℂ) • 1) * γ ν *
        (diracSlash γ (q - x • p + p) + (m : ℂ) • 1)) =
      (4 : ℂ) *
        (((2 * minkowskiLower q μ * minkowskiLower q ν -
            minkowskiMetricInv μ ν * (PseudoEuclidean.minkowskiInner q q + feynmanMassSq m p x) +
            2 * x * (1 - x) *
              (PseudoEuclidean.minkowskiInner p p * minkowskiMetricInv μ ν -
                minkowskiLower p μ * minkowskiLower p ν) +
            (1 - 2 * x) *
              (minkowskiLower q μ * minkowskiLower p ν +
                minkowskiLower p μ * minkowskiLower q ν -
                minkowskiMetricInv μ ν * PseudoEuclidean.minkowskiInner q p) : ℝ) : ℂ)) := by
  have h := feynman_numerator_shift_complex hγ m x (fun α ↦ (q α : ℂ)) (fun α ↦ (p α : ℂ)) μ ν
  rw [show (fun α ↦ (q α : ℂ)) - _ = fun α ↦ ((q - x • p) α : ℂ) from funext fun _ ↦ by simp,
    show (fun α ↦ (q α : ℂ)) + _ = fun α ↦ ((q - x • p + p) α : ℂ) from
      funext fun _ ↦ by simp; ring, diracSlashℂ_ofReal, diracSlashℂ_ofReal] at h
  refine h.trans ?_
  simp only [minkowskiLowerℂ_ofReal, minkowskiInnerℂ_ofReal, feynmanMassSq_apply]; push_cast; ring

end FeynmanParam

/-! ### 4. Regularized Fermion Vacuum Polarisation and Ward Identities -/

section VacuumPolarisationWard

/-- Feynman-parameter integrand of the $\eta$-regularized fermion vacuum polarisation tensor
line 603. -/
noncomputable def vacPolFermionIntegrand (η₂ θ₂ η₀ : ℝ → ℝ) (Λ m : ℝ) (p : Fin 4 → ℝ)
    (μ ν : Fin 4) (x : ℝ) : ℂ :=
  Complex.I *
    (((2 * tensorILI2 (-1) θ₂ Λ (feynmanMassSq m p x) μ ν -
        minkowskiMetricInv μ ν * scalarILI (-1) η₂ Λ (feynmanMassSq m p x) +
        2 * x * (1 - x) *
          (PseudoEuclidean.minkowskiInner p p * minkowskiMetricInv μ ν -
            minkowskiLower p μ * minkowskiLower p ν) *
          scalarILI 0 η₀ Λ (feynmanMassSq m p x) : ℝ) : ℂ))

theorem vacPolFermionIntegrand_def :
    vacPolFermionIntegrand =
      fun (η₂ θ₂ η₀ : ℝ → ℝ) (Λ m : ℝ) (p : Fin 4 → ℝ) (μ ν : Fin 4) (x : ℝ) ↦
        Complex.I *
          (((2 * tensorILI2 (-1) θ₂ Λ (feynmanMassSq m p x) μ ν -
              minkowskiMetricInv μ ν * scalarILI (-1) η₂ Λ (feynmanMassSq m p x) +
              2 * x * (1 - x) *
                (PseudoEuclidean.minkowskiInner p p * minkowskiMetricInv μ ν -
                  minkowskiLower p μ * minkowskiLower p ν) *
                scalarILI 0 η₀ Λ (feynmanMassSq m p x) : ℝ) : ℂ)) := by rfl

@[simp] theorem vacPolFermionIntegrand_apply (η₂ θ₂ η₀ : ℝ → ℝ) (Λ m : ℝ) (p : Fin 4 → ℝ)
    (μ ν : Fin 4) (x : ℝ) :
    vacPolFermionIntegrand η₂ θ₂ η₀ Λ m p μ ν x =
      Complex.I *
        (((2 * tensorILI2 (-1) θ₂ Λ (feynmanMassSq m p x) μ ν -
            minkowskiMetricInv μ ν * scalarILI (-1) η₂ Λ (feynmanMassSq m p x) +
            2 * x * (1 - x) *
              (PseudoEuclidean.minkowskiInner p p * minkowskiMetricInv μ ν -
                minkowskiLower p μ * minkowskiLower p ν) *
              scalarILI 0 η₀ Λ (feynmanMassSq m p x) : ℝ) : ℂ)) := by rfl

/-- Regularized fermion vacuum polarisation tensor line 603. -/
noncomputable def vacPolFermionReg (η₂ θ₂ η₀ : ℝ → ℝ) (Λ m : ℝ) (p : Fin 4 → ℝ)
    (μ ν : Fin 4) : ℂ :=
  ∫ x in (0 : ℝ)..1, vacPolFermionIntegrand η₂ θ₂ η₀ Λ m p μ ν x

theorem vacPolFermionReg_def :
    vacPolFermionReg = fun (η₂ θ₂ η₀ : ℝ → ℝ) (Λ m : ℝ) (p : Fin 4 → ℝ) (μ ν : Fin 4) ↦
      ∫ x in (0 : ℝ)..1, vacPolFermionIntegrand η₂ θ₂ η₀ Λ m p μ ν x := by rfl

@[simp] theorem vacPolFermionReg_apply (η₂ θ₂ η₀ : ℝ → ℝ) (Λ m : ℝ) (p : Fin 4 → ℝ)
    (μ ν : Fin 4) :
    vacPolFermionReg η₂ θ₂ η₀ Λ m p μ ν =
      ∫ x in (0 : ℝ)..1, vacPolFermionIntegrand η₂ θ₂ η₀ Λ m p μ ν x := by rfl

/-- Exact left contraction cancellation of $p^2 g_{\mu\nu} - p_\mu p_\nu$. -/
theorem transverse_projector_contract_left (p : Fin 4 → ℝ) (ν : Fin 4) :
    ∑ μ : Fin 4, p μ *
      (PseudoEuclidean.minkowskiInner p p * minkowskiMetricInv μ ν -
        minkowskiLower p μ * minkowskiLower p ν) = 0 := by
  fin_cases ν <;>
    simp [PseudoEuclidean.minkowskiInner_apply, minkowskiLower_apply, Fin.sum_univ_four,
      minkowskiMetricInv_apply, PseudoEuclidean.minkowski13Sign_def] <;> ring

/-- Exact right contraction cancellation of $p^2 g_{\mu\nu} - p_\mu p_\nu$. -/
theorem transverse_projector_contract_right (p : Fin 4 → ℝ) (μ : Fin 4) :
    ∑ ν : Fin 4,
      (PseudoEuclidean.minkowskiInner p p * minkowskiMetricInv μ ν -
        minkowskiLower p μ * minkowskiLower p ν) * p ν = 0 := by
  fin_cases μ <;>
    simp [PseudoEuclidean.minkowskiInner_apply, minkowskiLower_apply, Fin.sum_univ_four,
      minkowskiMetricInv_apply, PseudoEuclidean.minkowski13Sign_def] <;> ring

/-- Positivity of `feynmanMassSq m p x` on `[0, 1]` for $m \ne 0$ and $p^2 \ge 0$. -/
theorem feynmanMassSq_pos_of_nonneg {m : ℝ} (hm : m ≠ 0) {p : Fin 4 → ℝ}
    (hp : 0 ≤ PseudoEuclidean.minkowskiInner p p) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < feynmanMassSq m p x := by
  rw [feynmanMassSq_apply]
  linarith [sq_pos_of_ne_zero hm, mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) hp]

/-- Subthreshold bounds on `feynmanMassSq m p x` for `x ∈ [0, 1]`. -/
theorem feynmanMassSq_bounds_of_subthreshold {m : ℝ} {p : Fin 4 → ℝ}
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    min (m ^ 2) (m ^ 2 + (1 / 4 : ℝ) * PseudoEuclidean.minkowskiInner p p) ≤
        feynmanMassSq m p x ∧
      feynmanMassSq m p x ≤
        max (m ^ 2) (m ^ 2 + (1 / 4 : ℝ) * PseudoEuclidean.minkowskiInner p p) := by
  have hx0 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hx4 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  rw [feynmanMassSq_apply]
  rcases le_total 0 (PseudoEuclidean.minkowskiInner p p) with hnn | hnp
  · exact ⟨(min_le_left _ _).trans (le_add_of_nonneg_right (mul_nonneg hx0 hnn)),
      (add_le_add_right (mul_le_mul_of_nonneg_right hx4 hnn) _).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (by linarith [mul_le_mul_of_nonpos_right hx4 hnp]),
      le_trans (by linarith [mul_nonpos_of_nonneg_of_nonpos hx0 hnp]) (le_max_left _ _)⟩

private lemma log_one_add_div_sq_le' {c x : ℝ} (hc : 0 ≤ c) (hx : 0 < x) :
    0 ≤ Real.log (1 + c / x ^ 2) ∧
      Real.log (1 + c / x ^ 2) ≤ Real.log (1 + c) + c + 2 * |Real.log x| := by
  have hpos : 0 < 1 + c / x ^ 2 := by positivity
  refine ⟨Real.log_nonneg (by linarith [div_nonneg hc (sq_nonneg x)]), ?_⟩
  by_cases hx1 : x ≤ 1
  · have hle : 1 + c / x ^ 2 ≤ (1 + c) / x ^ 2 := by
      rw [show 1 + c / x ^ 2 = (x ^ 2 + c) / x ^ 2 by field_simp]; gcongr; nlinarith
    have hlog := Real.log_le_log hpos hle
    rw [Real.log_div (by positivity) (sq_pos_of_pos hx).ne', Real.log_pow] at hlog
    rw [abs_of_nonpos (Real.log_nonpos hx.le hx1)]; push_cast at hlog; linarith
  · push Not at hx1
    linarith [Real.log_le_sub_one_of_pos hpos, div_le_self hc (one_le_pow₀ (n := 2) hx1.le),
      Real.log_nonneg (by linarith : 1 ≤ 1 + c), abs_nonneg (Real.log x)]

private lemma continuousOn_log_err {Λ c : ℝ} (hΛ : 0 < Λ) (hc : 0 < c) :
    ContinuousOn (fun x : ℝ ↦ Real.log (1 + c / (Λ * x) ^ 2)) (Ioi (0 : ℝ)) :=
  ContinuousOn.log (continuousOn_const.add (continuousOn_const.div
    ((continuousOn_const.mul continuousOn_id).pow 2)
    fun _ hx ↦ pow_ne_zero 2 (mul_pos hΛ hx).ne')) fun _ _ ↦ ne_of_gt (by positivity)

private lemma integrableOn_deriv_mul_log_dom {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η) (a : ℝ) :
    IntegrableOn (fun x : ℝ ↦ |deriv η x| * (a + 2 * |Real.log x|)) (Ioi (0 : ℝ)) := by
  have hd : IntegrableOn (deriv η) (Ioi (0 : ℝ)) := by
    simpa using hη.integrableOn_pow_mul_iteratedDeriv 0 1
  exact IntegrableOn.congr_fun
    ((hd.norm.const_mul a).add (hη.integrableOn_deriv_mul_log.norm.const_mul 2))
    (fun x _ ↦ by simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]; ring) measurableSet_Ioi

private lemma integrableOn_abs_deriv_mul_log_err {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η)
    {Λ c : ℝ} (hΛ : 0 < Λ) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ |deriv η x| * Real.log (1 + c / (Λ * x) ^ 2)) (Ioi (0 : ℝ)) := by
  have hcont := ((hη.contDiff 2).continuous_deriv (by norm_num)).abs.continuousOn.mul
    (continuousOn_log_err hΛ hc)
  refine (integrableOn_deriv_mul_log_dom hη (Real.log (1 + c / Λ ^ 2) + c / Λ ^ 2)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hle := log_one_add_div_sq_le' (div_nonneg hc.le (sq_nonneg Λ)) hx
  rw [show c / (Λ * x) ^ 2 = (c / Λ ^ 2) / x ^ 2 by ring, Real.norm_eq_abs, abs_mul, abs_abs,
    abs_of_nonneg hle.1]
  exact mul_le_mul_of_nonneg_left hle.2 (abs_nonneg _)

private lemma abs_integral_deriv_mul_log_le {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η)
    {Λ Msq c₁ : ℝ} (hΛ : 0 < Λ) (hM : 0 < Msq) (hMc : Msq ≤ c₁) :
    |∫ x in Ioi (0 : ℝ), deriv η x * Real.log (1 + Msq / (Λ * x) ^ 2)| ≤
      ∫ x in Ioi (0 : ℝ), |deriv η x| * Real.log (1 + c₁ / (Λ * x) ^ 2) := by
  have hdom := integrableOn_abs_deriv_mul_log_err hη hΛ (lt_of_lt_of_le hM hMc)
  have hpt : ∀ x ∈ Ioi (0 : ℝ), ‖deriv η x * Real.log (1 + Msq / (Λ * x) ^ 2)‖ ≤
      |deriv η x| * Real.log (1 + c₁ / (Λ * x) ^ 2) := fun x _ ↦ by
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.log_nonneg (by linarith [div_nonneg hM.le (sq_nonneg (Λ * x))]))]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by gcongr)) (abs_nonneg _)
  have hint : IntegrableOn
      (fun x : ℝ ↦ ‖deriv η x * Real.log (1 + Msq / (Λ * x) ^ 2)‖) (Ioi (0 : ℝ)) :=
    (hdom.mono' ((((hη.contDiff 2).continuous_deriv (by norm_num)).continuousOn.mul
      (continuousOn_log_err hΛ hM)).aestronglyMeasurable measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact hpt x hx)).norm
  exact (Real.norm_eq_abs _).symm.trans_le ((norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on hint hdom measurableSet_Ioi hpt))

private lemma integrableOn_Ioi_r_div_sq_add_eta {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η)
    {Λ Msq : ℝ} (hΛ : 0 < Λ) (hM : 0 < Msq) :
    IntegrableOn (fun r : ℝ ↦ (r / (r ^ 2 + Msq)) * η (r / Λ)) (Ioi (0 : ℝ)) := by
  simpa [pow_one, zpow_neg_one, div_eq_mul_inv] using
    integrableOn_Ioi_pow_mul_sq_add_zpow hη hΛ hM 1 (-1)

private lemma integral_Ioi_r_div_sq_add_sub_exact {η : ℝ → ℝ} (hη : IsRegulator η)
    {Λ Msq : ℝ} (hΛ : 0 < Λ) (hM : 0 < Msq) :
    (∫ r in Ioi (0 : ℝ), (r / (r ^ 2 + Msq)) * η (r / Λ)) -
      ((1 / 2 : ℝ) * Real.log (Λ ^ 2 / Msq) + gammaFinitePart η) =
      -(1 / 2 : ℝ) * ∫ x in Ioi (0 : ℝ), deriv η x * Real.log (1 + Msq / (Λ * x) ^ 2) := by
  have hηs : IsHalfLineSchwartz (fun r ↦ η (r / Λ)) := by
    simpa [div_eq_inv_mul] using hη.isHalfLineSchwartz.scale (inv_pos.mpr hΛ)
  let F₀ : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * (Real.log (r ^ 2 + Msq) - Real.log Msq)
  have hF₀_bd : ∀ r : ℝ, 0 ≤ F₀ r ∧ F₀ r ≤ r ^ 2 / (2 * Msq) := fun r ↦ by
    have hle := Real.log_le_sub_one_of_pos (by positivity : 0 < (r ^ 2 + Msq) / Msq)
    rw [show (r ^ 2 + Msq) / Msq - 1 = r ^ 2 / Msq by field_simp [hM.ne']; ring] at hle
    dsimp [F₀]; rw [← Real.log_div (by positivity) hM.ne']
    exact ⟨mul_nonneg (by norm_num) (Real.log_nonneg (by rw [le_div_iff₀ hM]; nlinarith)),
      (mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by ring)⟩
  have hF₀_d : ∀ r : ℝ, HasDerivAt F₀ (r / (r ^ 2 + Msq)) r := fun r ↦ by
    convert (((((hasDerivAt_pow 2 r).add_const Msq).log (by positivity)).sub_const
      (Real.log Msq)).const_mul (1 / 2 : ℝ)) using 1; field_simp; ring
  have hint1 := integrableOn_Ioi_r_div_sq_add_eta hη.isHalfLineSchwartz hΛ hM
  have hηd : ∀ r : ℝ, HasDerivAt (fun t ↦ η (t / Λ)) (Λ⁻¹ * deriv η (r / Λ)) r := fun r ↦ by
    simpa [Function.comp_def, div_eq_inv_mul, mul_comm] using
      (hη.isHalfLineSchwartz.differentiable.differentiableAt.hasDerivAt).comp r
        ((hasDerivAt_id r).div_const Λ)
  have hint2 : IntegrableOn (fun r ↦ F₀ r * (Λ⁻¹ * deriv η (r / Λ))) (Ioi (0 : ℝ)) := by
    have hd2 : IntegrableOn (fun r : ℝ ↦ r ^ 2 * (Λ⁻¹ * deriv η (r / Λ))) (Ioi (0 : ℝ)) := by
      simpa [show (fun r ↦ deriv (fun t ↦ η (t / Λ)) r) = fun r ↦ Λ⁻¹ * deriv η (r / Λ) from
        funext fun r ↦ (hηd r).deriv, iteratedDeriv_one] using
        hηs.integrableOn_pow_mul_iteratedDeriv 2 1
    refine (hd2.norm.const_mul (2 * Msq)⁻¹).mono'
      (((continuous_iff_continuousAt.mpr fun r ↦ (hF₀_d r).continuousAt).mul (continuous_const.mul
        (((hη.isHalfLineSchwartz.contDiff 2).continuous_deriv (by norm_num)).comp
          (continuous_id.div_const Λ)))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _; have hbd := hF₀_bd r
    rw [Real.norm_eq_abs (F₀ r * _), abs_mul (F₀ r), abs_of_nonneg hbd.1,
      Real.norm_eq_abs (r ^ 2 * _), abs_mul (r ^ 2), abs_of_nonneg (sq_nonneg r), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbd.2.trans_eq (by ring)) (abs_nonneg _)
  have hg_top : Tendsto (fun r ↦ F₀ r * η (r / Λ)) atTop (𝓝 0) := by
    have h2' := (hηs.tendsto_pow_mul_iteratedDeriv_atTop 2 0).norm.const_mul (2 * Msq)⁻¹
    simp only [iteratedDeriv_zero, Real.norm_eq_abs, abs_mul, abs_sq, norm_zero, mul_zero] at h2'
    refine squeeze_zero_norm' (Eventually.of_forall fun r ↦ ?_) h2'
    have hbd := hF₀_bd r; rw [Real.norm_eq_abs (F₀ r * _), abs_mul (F₀ r), abs_of_nonneg hbd.1]
    exact (mul_le_mul_of_nonneg_right hbd.2 (abs_nonneg _)).trans_eq (by ring)
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun r _ ↦ (hF₀_d r).mul (hηd r)) (hint1.add hint2) hg_top
  rw [integral_add hint1 hint2, show (F₀ * fun t ↦ η (t / Λ)) 0 = 0 by simp [F₀], sub_zero]
    at hftc
  have hibp : (∫ r in Ioi (0 : ℝ), (r / (r ^ 2 + Msq)) * η (r / Λ)) =
      -(∫ x in Ioi (0 : ℝ), F₀ (Λ * x) * deriv η x) := by
    have hsub := integral_comp_mul_left_Ioi (fun r ↦ F₀ r * deriv η (r / Λ)) 0 hΛ
    simp only [mul_zero, smul_eq_mul, mul_div_cancel_left₀ _ hΛ.ne'] at hsub
    have hpull : (∫ r in Ioi (0 : ℝ), F₀ r * (Λ⁻¹ * deriv η (r / Λ))) =
        Λ⁻¹ * ∫ r in Ioi (0 : ℝ), F₀ r * deriv η (r / Λ) := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    linarith [hftc, hsub, hpull]
  have hdn : IntegrableOn (deriv η) (Ioi (0 : ℝ)) := by
    simpa using hη.isHalfLineSchwartz.integrableOn_pow_mul_iteratedDeriv 0 1
  let g0 : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.log (Λ ^ 2 / Msq) * deriv η x
  let g1 : ℝ → ℝ := fun x ↦ deriv η x * Real.log x
  let g2 : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (deriv η x * Real.log (1 + Msq / (Λ * x) ^ 2))
  have hF_exp : ∀ x ∈ Ioi (0 : ℝ), F₀ (Λ * x) * deriv η x = g0 x + g1 x + g2 x := fun x hx ↦ by
    have hx0 : 0 < x := hx; have hΛx : 0 < Λ * x := mul_pos hΛ hx0
    have hlog1 : Real.log ((Λ * x) ^ 2 + Msq) =
        Real.log (Λ ^ 2) + 2 * Real.log x + Real.log (1 + Msq / (Λ * x) ^ 2) := by
      rw [show (Λ * x) ^ 2 + Msq = (Λ * x) ^ 2 * (1 + Msq / (Λ * x) ^ 2) by field_simp [hΛx.ne'],
        Real.log_mul (sq_pos_of_pos hΛx).ne' (by positivity), Real.log_pow,
        Real.log_mul hΛ.ne' hx0.ne', Real.log_pow]; push_cast; ring
    dsimp only [F₀, g0, g1, g2]; rw [hlog1, Real.log_div (pow_pos hΛ 2).ne' hM.ne']; ring
  have hint_err : IntegrableOn g2 (Ioi (0 : ℝ)) :=
    ((integrableOn_abs_deriv_mul_log_err hη.isHalfLineSchwartz hΛ hM).const_mul (1 / 2)).mono'
      ((continuousOn_const.mul (((hη.isHalfLineSchwartz.contDiff 2).continuous_deriv
        (by norm_num)).continuousOn.mul (continuousOn_log_err hΛ hM))).aestronglyMeasurable
        measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _; dsimp only [g2]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num), abs_mul, abs_of_nonneg
            (Real.log_nonneg (by linarith [div_nonneg hM.le (sq_nonneg (Λ * x))]))])
  have hint_f : ∫ x in Ioi (0 : ℝ), deriv η x = -1 := by
    linarith [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto (a := (0 : ℝ)) (m := 0)
      hη.isHalfLineSchwartz.continuous.continuousWithinAt (fun x _ ↦
        hη.isHalfLineSchwartz.differentiable.differentiableAt.hasDerivAt)
      hdn hη.isHalfLineSchwartz.tendsto_atTop, hη.eval_zero]
  have hg01 : IntegrableOn (fun x ↦ g0 x + g1 x) (Ioi (0 : ℝ)) :=
    (hdn.const_mul _).add hη.isHalfLineSchwartz.integrableOn_deriv_mul_log
  rw [hibp, setIntegral_congr_fun measurableSet_Ioi hF_exp, integral_add hg01 hint_err,
    integral_add (hdn.const_mul _) hη.isHalfLineSchwartz.integrableOn_deriv_mul_log,
    gammaFinitePart_def]
  simp only [g2, integral_const_mul, hint_f]; ring

private lemma tendsto_integral_deriv_log_err {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η)
    {c₁ : ℝ} (hc₁ : 0 < c₁) :
    Tendsto (fun Λ : ℝ ↦ ∫ x in Ioi (0 : ℝ), |deriv η x| * Real.log (1 + c₁ / (Λ * x) ^ 2))
      atTop (𝓝 0) := by
  have ht := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (F := fun Λ x ↦ |deriv η x| * Real.log (1 + c₁ / (Λ * x) ^ 2))
    (f := fun _ : ℝ ↦ (0 : ℝ))
    (bound := fun x : ℝ ↦ |deriv η x| * (Real.log (1 + c₁) + c₁ + 2 * |Real.log x|))
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hΛ ↦
      (((hη.contDiff 2).continuous_deriv (by norm_num)).abs.continuousOn.mul
        (continuousOn_log_err hΛ hc₁)).aestronglyMeasurable measurableSet_Ioi) ?_
    (integrableOn_deriv_mul_log_dom hη (Real.log (1 + c₁) + c₁)) ?_
  · simpa using ht
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with Λ hΛ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hlog1 : Real.log (1 + c₁ / (Λ * x) ^ 2) ≤ Real.log (1 + c₁ / x ^ 2) := by
      have : x ^ 2 ≤ (Λ * x) ^ 2 := by
        rw [mul_pow]; exact le_mul_of_one_le_left (sq_nonneg x) (one_le_pow₀ hΛ)
      have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx; exact Real.log_le_log (by positivity) (by gcongr)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (Real.log_nonneg
      (by linarith [div_nonneg hc₁.le (sq_nonneg (Λ * x))]))]
    exact mul_le_mul_of_nonneg_left (hlog1.trans (log_one_add_div_sq_le' hc₁.le hx).2)
      (abs_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    have hsq : Tendsto (fun Λ : ℝ ↦ c₁ / (Λ * x) ^ 2) atTop (𝓝 0) := by
      rw [show (fun Λ : ℝ ↦ c₁ / (Λ * x) ^ 2) = fun Λ ↦ (c₁ / x ^ 2) / Λ ^ 2 from
        funext fun Λ ↦ by rw [mul_pow, div_div, mul_comm (Λ ^ 2) (x ^ 2)]]
      exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa using (((Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hsq))).const_mul |deriv η x|

private lemma integrableOn_Ioi_pow_div_sq_add_sq (p : ℕ) (hp : p ≤ 2) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun r : ℝ ↦ r ^ p / (r ^ 2 + c) ^ 2) (Ioi (0 : ℝ)) := by
  have hcont : Continuous (fun r : ℝ ↦ r ^ p / (r ^ 2 + c) ^ 2) :=
    (continuous_pow p).div (((continuous_pow 2).add continuous_const).pow 2)
      fun _ ↦ pow_ne_zero 2 (by positivity)
  have hIoc :=
    (hcont.continuousOn.integrableOn_Icc (a := 0) (b := 1) (μ := volume)).mono_set
      Ioc_subset_Icc_self
  have hIoi : IntegrableOn (fun r : ℝ ↦ r ^ p / (r ^ 2 + c) ^ 2) (Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (show (p : ℝ) - 4 < -1 by
      linarith [show (p : ℝ) ≤ 2 by exact_mod_cast hp]) zero_lt_one).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := zero_lt_one.trans hr
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg hr0.le p) (sq_nonneg _))]
    refine (div_le_div_of_nonneg_left (pow_nonneg hr0.le p) (by positivity)
      (pow_le_pow_left₀ (sq_nonneg r) (by linarith) 2)).trans_eq ?_
    rw [Real.rpow_sub hr0, Real.rpow_natCast, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]; ring
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact hIoc.union hIoi

private lemma integrableOn_Ioi_mul_r_div_sq_add_sq {Msq : ℝ} (hM : 0 < Msq) :
    IntegrableOn (fun r : ℝ ↦ Msq * r / (r ^ 2 + Msq) ^ 2) (Ioi (0 : ℝ)) :=
  IntegrableOn.congr_fun ((integrableOn_Ioi_pow_div_sq_add_sq 1 (by decide) hM).const_mul Msq)
    (fun r _ ↦ by rw [pow_one, mul_div_assoc]) measurableSet_Ioi

private lemma integral_Ioi_r_div_sq_add_sq_eq {Msq : ℝ} (hM : 0 < Msq) :
    (∫ r in Ioi (0 : ℝ), Msq * r / (r ^ 2 + Msq) ^ 2) = 1 / 2 := by
  let H : ℝ → ℝ := fun r ↦ -(Msq / 2) * (r ^ 2 + Msq)⁻¹
  have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt H (Msq * r / (r ^ 2 + Msq) ^ 2) r := fun r _ ↦ by
    convert (((hasDerivAt_pow 2 r).add_const Msq).inv (by positivity)).const_mul (-(Msq / 2))
      using 1; field_simp; ring
  have hlim : Tendsto H atTop (𝓝 0) := by
    simpa [H] using (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop
      (by norm_num : 2 ≠ 0)).atTop_add (tendsto_const_nhds (x := Msq)))).const_mul (-(Msq / 2))
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_Ioi_mul_r_div_sq_add_sq hM) hlim]
  dsimp [H]; rw [zero_pow (by norm_num), zero_add]; field_simp [hM.ne']; ring

/-- Reduction of $2 J_2^{\mu\nu}[\theta_2](M^2) - g^{\mu\nu} J_2[\eta_2](M^2)$ to
$J_2[\tilde\theta_2](M^2) + M^2 J_0[\theta_2](M^2)$. -/
theorem quadILI_tensor_eq_scalar {η₂ θ₂ : ℝ → ℝ}
    (hη : IsHalfLineSchwartz η₂) (hθ : IsHalfLineSchwartz θ₂)
    {Λ Msq : ℝ} (hΛ : 0 < Λ) (hM : 0 < Msq) (μ ν : Fin 4) :
    2 * tensorILI2 (-1) θ₂ Λ Msq μ ν - minkowskiMetricInv μ ν * scalarILI (-1) η₂ Λ Msq =
      -(1 / 2 : ℝ) * minkowskiMetricInv μ ν *
        (scalarILI (-1) (tildeTheta (-1) η₂ θ₂) Λ Msq + Msq * scalarILI 0 θ₂ Λ Msq) := by
  have htilde_ili : scalarILI (-1) (tildeTheta (-1) η₂ θ₂) Λ Msq =
      2 * scalarILI (-1) η₂ Λ Msq - scalarILI (-1) θ₂ Λ Msq := by
    rw [tildeTheta_neg_one, show (2 * η₂ - θ₂ : ℝ → ℝ) = (fun x ↦ 2 * η₂ x) - θ₂ from rfl,
      scalarILI_sub (-1) (hη.smul 2) hθ hΛ hM, scalarILI_const_mul]
  rw [tensorILI2_eq_scalarILI (-1) hθ hΛ hM μ ν, show (-1 + 1 : ℤ) = 0 from rfl, htilde_ili]; ring

/-- Uniform-in-$M^2$ asymptotic expansion of $J_2[\tilde\theta_2](M^2) + M^2 J_0[\theta_2](M^2)$
on $[c_0, c_1]$ without assuming `WuCond1 (-1) η₂ θ₂`. -/
theorem quadILI_scalar_uniform_asymptotic {η₂ θ₂ : ℝ → ℝ}
    (hη : IsRegulator η₂) (hθ : IsRegulator θ₂)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ c₁) :
    ∀ ε > 0, ∀ᶠ Λ : ℝ in atTop, ∀ Msq ∈ Set.Icc c₀ c₁,
      |(scalarILI (-1) (tildeTheta (-1) η₂ θ₂) Λ Msq + Msq * scalarILI 0 θ₂ Λ Msq) -
          (1 / (8 * π ^ 2)) * (Λ ^ 2 * mellinMoment 1 (tildeTheta (-1) η₂ θ₂) +
            2 * Msq * (gammaFinitePart θ₂ - gammaFinitePart η₂ - 1 / 4))| ≤ ε := by
  have hc₁ : 0 < c₁ := lt_of_lt_of_le hc₀ hc₀₁
  let tildeθ := tildeTheta (-1) η₂ θ₂
  have htilde_reg : IsRegulator tildeθ := isRegulator_tildeTheta (by decide) hη hθ
  have hgam_tilde : gammaFinitePart θ₂ - gammaFinitePart tildeθ - 1 / 2 =
      2 * (gammaFinitePart θ₂ - gammaFinitePart η₂ - 1 / 4) := by
    dsimp [tildeθ]
    rw [gammaFinitePart_tildeTheta_neg_one hη.isHalfLineSchwartz hθ.isHalfLineSchwartz]; ring
  rcases hθ.isHalfLineSchwartz.decay_deriv 0 with ⟨D, _, hD_bd⟩
  let K₂ : ℝ := c₁ * D * ∫ r in Ioi (0 : ℝ), r ^ 2 / (r ^ 2 + c₀) ^ 2
  let E : ℝ → ℝ := fun Λ ↦ (c₁ / (8 * π ^ 2)) *
    ((1 / 2 : ℝ) * (∫ x in Ioi (0 : ℝ), |deriv θ₂ x| * Real.log (1 + c₁ / (Λ * x) ^ 2)) +
      (1 / 2 : ℝ) * (∫ x in Ioi (0 : ℝ), |deriv tildeθ x| * Real.log (1 + c₁ / (Λ * x) ^ 2)) +
      K₂ / Λ)
  have hE_lim : Tendsto E atTop (𝓝 0) := by
    simpa [E, add_assoc] using ((((tendsto_integral_deriv_log_err hθ.isHalfLineSchwartz
      hc₁).const_mul (1 / 2 : ℝ)).add ((tendsto_integral_deriv_log_err
      htilde_reg.isHalfLineSchwartz hc₁).const_mul (1 / 2 : ℝ))).add
      (tendsto_const_nhds.div_atTop tendsto_id)).const_mul (c₁ / (8 * π ^ 2))
  have hbd : ∀ᶠ Λ : ℝ in atTop, ∀ Msq ∈ Set.Icc c₀ c₁,
      |(scalarILI (-1) tildeθ Λ Msq + Msq * scalarILI 0 θ₂ Λ Msq) -
          (1 / (8 * π ^ 2)) * (Λ ^ 2 * mellinMoment 1 tildeθ +
            2 * Msq * (gammaFinitePart θ₂ - gammaFinitePart η₂ - 1 / 4))| ≤ E Λ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ Msq hMsq
    have hM : 0 < Msq := lt_of_lt_of_le hc₀ hMsq.1
    set Iθ := ∫ r in Ioi (0 : ℝ), (r / (r ^ 2 + Msq)) * θ₂ (r / Λ)
    set Itilde := ∫ r in Ioi (0 : ℝ), (r / (r ^ 2 + Msq)) * tildeθ (r / Λ)
    set Jθ := ∫ r in Ioi (0 : ℝ), (Msq * r / (r ^ 2 + Msq) ^ 2) * θ₂ (r / Λ)
    have htilde_rad : scalarILI (-1) tildeθ Λ Msq =
        (1 / (8 * π ^ 2)) * (Λ ^ 2 * mellinMoment 1 tildeθ - Msq * Itilde) := by
      have hint1 : IntegrableOn (fun r : ℝ ↦ r * tildeθ (r / Λ)) (Ioi (0 : ℝ)) := by
        simpa using integrableOn_Ioi_pow_mul_sq_add_zpow htilde_reg.isHalfLineSchwartz hΛ hM 1 0
      have hsplit :
          (fun r : ℝ ↦ r ^ 3 * (r ^ 2 + Msq) ^ (-(2 + (-1 : ℤ))) * tildeθ (r / Λ)) =
            fun r ↦ r * tildeθ (r / Λ) - Msq * ((r / (r ^ 2 + Msq)) * tildeθ (r / Λ)) := by
        funext r; rw [show (-(2 + (-1 : ℤ)) : ℤ) = -1 by norm_num, zpow_neg_one]
        field_simp [show r ^ 2 + Msq ≠ 0 by positivity]; ring
      have hm_int : (∫ r in Ioi (0 : ℝ), r * tildeθ (r / Λ)) = Λ ^ 2 * mellinMoment 1 tildeθ := by
        have hsub := integral_comp_mul_left_Ioi (fun y ↦ y * tildeθ y) 0 (inv_pos.mpr hΛ)
        have h1 : (∫ r in Ioi (0 : ℝ), r * tildeθ (r / Λ)) =
            Λ * ∫ r in Ioi (0 : ℝ), (Λ⁻¹ * r) * tildeθ (Λ⁻¹ * r) := by
          rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
            rw [div_eq_inv_mul, mul_assoc]; field_simp [hΛ.ne']
        have hm1 : (∫ y in Ioi (0 : ℝ), y * tildeθ y) = mellinMoment 1 tildeθ :=
          setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by rw [pow_one]
        rw [h1, hsub, mul_zero, smul_eq_mul, hm1]; field_simp [hΛ.ne']
      rw [scalarILI_eq_radial (-1) htilde_reg.isHalfLineSchwartz hΛ hM, hsplit, integral_sub hint1
        ((integrableOn_Ioi_r_div_sq_add_eta htilde_reg.isHalfLineSchwartz hΛ hM).const_mul Msq),
        integral_const_mul, hm_int]
    have hint_main : IntegrableOn
        (fun r : ℝ ↦ (Msq * r / (r ^ 2 + Msq) ^ 2) * θ₂ (r / Λ)) (Ioi (0 : ℝ)) :=
      IntegrableOn.congr_fun ((integrableOn_Ioi_pow_mul_sq_add_zpow hθ.isHalfLineSchwartz hΛ hM 1
        (-2)).const_mul Msq) (fun r _ ↦ by
          rw [pow_one, show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]; ring)
        measurableSet_Ioi
    have hθ_rad : Msq * scalarILI 0 θ₂ Λ Msq = (1 / (8 * π ^ 2)) * (Msq * Iθ - Msq * Jθ) := by
      have hsplit : (fun r : ℝ ↦ r ^ 3 * (r ^ 2 + Msq) ^ (-(2 + (0 : ℤ))) * θ₂ (r / Λ)) =
          fun r ↦ (r / (r ^ 2 + Msq)) * θ₂ (r / Λ) -
            (Msq * r / (r ^ 2 + Msq) ^ 2) * θ₂ (r / Λ) := by
        funext r; rw [show (-(2 + (0 : ℤ)) : ℤ) = -2 by norm_num, zpow_neg, zpow_two]
        field_simp [show r ^ 2 + Msq ≠ 0 by positivity]; ring
      rw [scalarILI_eq_radial 0 hθ.isHalfLineSchwartz hΛ hM, hsplit,
        integral_sub (integrableOn_Ioi_r_div_sq_add_eta hθ.isHalfLineSchwartz hΛ hM) hint_main]
      ring
    have herr1 : |Iθ - Itilde - (gammaFinitePart θ₂ - gammaFinitePart tildeθ)| ≤
        (1 / 2 : ℝ) * (∫ x in Ioi (0 : ℝ), |deriv θ₂ x| * Real.log (1 + c₁ / (Λ * x) ^ 2)) +
          (1 / 2 : ℝ) * (∫ x in Ioi (0 : ℝ), |deriv tildeθ x| *
            Real.log (1 + c₁ / (Λ * x) ^ 2)) := by
      have hdiff : Iθ - Itilde - (gammaFinitePart θ₂ - gammaFinitePart tildeθ) =
          -(1 / 2 : ℝ) * (∫ x in Ioi (0 : ℝ), deriv θ₂ x * Real.log (1 + Msq / (Λ * x) ^ 2)) +
            (1 / 2 : ℝ) * (∫ x in Ioi (0 : ℝ), deriv tildeθ x *
              Real.log (1 + Msq / (Λ * x) ^ 2)) := by
        linear_combination integral_Ioi_r_div_sq_add_sub_exact hθ hΛ hM -
          integral_Ioi_r_div_sq_add_sub_exact htilde_reg hΛ hM
      rw [hdiff]; refine (abs_add_le _ _).trans ?_
      simp only [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      gcongr
      · exact abs_integral_deriv_mul_log_le hθ.isHalfLineSchwartz hΛ hM hMsq.2
      · exact abs_integral_deriv_mul_log_le htilde_reg.isHalfLineSchwartz hΛ hM hMsq.2
    have herr2 : |Jθ - 1 / 2| ≤ K₂ / Λ := by
      have hint_base := integrableOn_Ioi_mul_r_div_sq_add_sq hM
      have hdiff_int : Jθ - 1 / 2 =
          ∫ r in Ioi (0 : ℝ), (Msq * r / (r ^ 2 + Msq) ^ 2) * (θ₂ (r / Λ) - 1) := by
        dsimp only [Jθ]; rw [← integral_Ioi_r_div_sq_add_sq_eq hM, ← integral_sub hint_main
          hint_base]; exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by ring
      have hpt : ∀ r ∈ Ioi (0 : ℝ), ‖(Msq * r / (r ^ 2 + Msq) ^ 2) * (θ₂ (r / Λ) - 1)‖ ≤
          (c₁ * D / Λ) * (r ^ 2 / (r ^ 2 + c₀) ^ 2) := fun r (hr0 : 0 < r) ↦ by
        have hmvt := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le
          (fun y _ ↦ hθ.isHalfLineSchwartz.differentiable.differentiableAt) (fun y hy ↦ by
            simpa [Real.norm_eq_abs] using hD_bd y hy) (Set.mem_Ici.mpr le_rfl)
          (Set.mem_Ici.mpr (div_nonneg hr0.le hΛ.le))
        rw [hθ.eval_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg hr0.le hΛ.le)] at hmvt
        have hfrac : Msq * r / (r ^ 2 + Msq) ^ 2 ≤ c₁ * r / (r ^ 2 + c₀) ^ 2 :=
          (div_le_div_of_nonneg_right (by nlinarith [hMsq.2]) (sq_nonneg _)).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_left₀ (by positivity) (by linarith [hMsq.1]) 2))
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        exact (mul_le_mul hfrac hmvt (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hint_sub : IntegrableOn
          (fun r : ℝ ↦ ‖(Msq * r / (r ^ 2 + Msq) ^ 2) * (θ₂ (r / Λ) - 1)‖) (Ioi (0 : ℝ)) :=
        (IntegrableOn.congr_fun (hint_main.sub hint_base)
          (fun r _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioi).norm
      have hnorm := (Real.norm_eq_abs _).symm.trans_le ((norm_integral_le_integral_norm _).trans
        (setIntegral_mono_on hint_sub ((integrableOn_Ioi_pow_div_sq_add_sq 2 le_rfl
          hc₀).const_mul (c₁ * D / Λ)) measurableSet_Ioi hpt))
      rw [hdiff_int]; exact hnorm.trans_eq (by rw [integral_const_mul]; dsimp [K₂]; ring)
    have hmain_eq : (scalarILI (-1) tildeθ Λ Msq + Msq * scalarILI 0 θ₂ Λ Msq) -
        (1 / (8 * π ^ 2)) * (Λ ^ 2 * mellinMoment 1 tildeθ +
          2 * Msq * (gammaFinitePart θ₂ - gammaFinitePart η₂ - 1 / 4)) =
        (Msq / (8 * π ^ 2)) * ((Iθ - Itilde - (gammaFinitePart θ₂ - gammaFinitePart tildeθ)) -
          (Jθ - 1 / 2)) := by
      rw [htilde_rad, hθ_rad]; linear_combination (Msq / (8 * π ^ 2)) * hgam_tilde
    rw [hmain_eq, abs_mul, abs_of_nonneg (div_nonneg hM.le (by positivity))]; dsimp [E]
    exact mul_le_mul (by gcongr; exact hMsq.2) ((abs_sub _ _).trans (add_le_add herr1 herr2))
      (abs_nonneg _) (by positivity)
  intro ε hε
  filter_upwards [hbd, (tendsto_order.1 hE_lim).2 ε hε] with Λ hΛ1 hΛE Msq hMsq
  exact (hΛ1 Msq hMsq).trans hΛE.le

/-- Uniform-in-$M^2$ quadratic cancellation on $[c_0, c_1]$ under `WuCond1 (-1) η₂ θ₂`. -/
theorem quadILI_uniform_tendsto_of_wuCond1 {η₂ θ₂ : ℝ → ℝ}
    (hη : IsRegulator η₂) (hθ : IsRegulator θ₂) (hwu : WuCond1 (-1) η₂ θ₂)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ c₁) (μ ν : Fin 4) :
    ∀ ε > 0, ∀ᶠ Λ : ℝ in atTop, ∀ Msq ∈ Set.Icc c₀ c₁,
      |2 * tensorILI2 (-1) θ₂ Λ Msq μ ν - minkowskiMetricInv μ ν * scalarILI (-1) η₂ Λ Msq| ≤
        ε := by
  obtain ⟨hreg_m, hgam⟩ := (wuCond1_neg_one_iff hη hθ).mp hwu
  have hm1 : mellinMoment 1 (tildeTheta (-1) η₂ θ₂) = 0 := ((isEnhancedOrder_iff 1 _).mp hreg_m).2
  have hg_bd : |minkowskiMetricInv μ ν| ≤ 1 := by
    simp only [minkowskiMetricInv_apply]
    split_ifs <;> [fin_cases μ; norm_num] <;> norm_num [PseudoEuclidean.minkowski13Sign_def]
  intro ε hε; filter_upwards [eventually_gt_atTop (0 : ℝ),
    quadILI_scalar_uniform_asymptotic hη hθ hc₀ hc₀₁ ε hε] with Λ hΛ hbd Msq hMsq
  have hM := lt_of_lt_of_le hc₀ hMsq.1
  have hMbd := hbd Msq hMsq
  simp only [hm1, hgam, sub_self, mul_zero, add_zero, sub_zero] at hMbd
  rw [quadILI_tensor_eq_scalar hη.isHalfLineSchwartz hθ.isHalfLineSchwartz hΛ hM μ ν,
    abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact (mul_le_mul (by linarith) hMbd (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)

/-- Continuity of `scalarILI α η Λ` on compact positive intervals `[c₀, c₁]`. -/
theorem continuousOn_scalarILI_Ioi {α : ℤ} (hα : -2 ≤ α) {η : ℝ → ℝ}
    (hη : IsHalfLineSchwartz η) {Λ : ℝ} (hΛ : 0 < Λ) {c₀ c₁ : ℝ}
    (hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ c₁) :
    ContinuousOn (fun Msq : ℝ ↦ scalarILI α η Λ Msq) (Set.Icc c₀ c₁) := by
  refine ContinuousOn.congr (continuousOn_const.mul ?_) fun Msq hMsq ↦
    scalarILI_eq_radial α hη hΛ (lt_of_lt_of_le hc₀ hMsq.1)
  have hηs : IsHalfLineSchwartz (fun r ↦ η (r / Λ)) := by
    simpa [div_eq_inv_mul] using hη.scale (inv_pos.mpr hΛ)
  refine MeasureTheory.continuousOn_of_dominated (μ := volume.restrict (Ioi (0 : ℝ))) ?_ ?_
    ((hηs.integrableOn_pow_mul 3).norm.const_mul (c₀ ^ (-(2 + α)))) ?_
  · intro Msq hMsq; have hM := lt_of_lt_of_le hc₀ hMsq.1
    exact (((continuous_pow 3).mul (((continuous_pow 2).add continuous_const).zpow₀ _
      fun r ↦ Or.inl (by positivity : r ^ 2 + Msq ≠ 0))).mul hηs.continuous).aestronglyMeasurable
  · intro Msq hMsq; filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rcases Int.eq_ofNat_of_zero_le (by omega : 0 ≤ 2 + α) with ⟨k, hk⟩
    have hpow : (r ^ 2 + Msq) ^ (-(2 + α)) ≤ c₀ ^ (-(2 + α)) := by
      rw [hk, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (pow_pos hc₀ k)
        (pow_le_pow_left₀ hc₀.le (by linarith [sq_nonneg r, hMsq.1]) k)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr.le 3),
      abs_of_nonneg (zpow_nonneg (by linarith [hc₀, hMsq.1, sq_nonneg r]) _),
      show r ^ 3 * (r ^ 2 + Msq) ^ (-(2 + α)) * |η (r / Λ)| =
        (r ^ 2 + Msq) ^ (-(2 + α)) * |r ^ 3 * η (r / Λ)| by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hr.le 3)]; ring]
    exact mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
    exact (continuousOn_const.mul (ContinuousOn.zpow₀ (continuousOn_const.add continuousOn_id) _
      fun Msq hMsq ↦ Or.inl (ne_of_gt (by dsimp; linarith [hc₀, hMsq.1, sq_nonneg r])))).mul
        continuousOn_const

private noncomputable def flipCoordIso (μ : Fin 4) :
    EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun x := WithLp.toLp 2 (fun i ↦ if i = μ then -x i else x i)
  invFun x := WithLp.toLp 2 (fun i ↦ if i = μ then -x i else x i)
  left_inv x := by ext i; dsimp; split_ifs <;> simp
  right_inv x := by ext i; dsimp; split_ifs <;> simp
  map_add' x y := by ext i; simp [PiLp.add_apply]; split_ifs <;> ring
  map_smul' c x := by ext i; simp [PiLp.smul_apply]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp; simp only [sq_abs]; split_ifs <;> ring

private lemma flipCoordIso_apply (μ i : Fin 4) (q : EuclideanSpace ℝ (Fin 4)) :
    (flipCoordIso μ q) i = if i = μ then -q i else q i := by rfl

/-- Rank-1 4D Euclidean odd-momentum vanishing:
`∫ k : EuclideanSpace ℝ (Fin 4), k μ * F ‖k‖ = 0`. -/
theorem integral_euclid_coord_mul_radial (F : ℝ → ℝ) (μ : Fin 4) :
    (∫ k : EuclideanSpace ℝ (Fin 4), k μ * F ‖k‖) = 0 := by
  have h0 := ((flipCoordIso μ).measurePreserving.integral_comp
    (flipCoordIso μ).toHomeomorph.measurableEmbedding (fun k ↦ k μ * F ‖k‖)).symm
  have h1 : (∫ k, (flipCoordIso μ k) μ * F ‖flipCoordIso μ k‖) =
      -(∫ k : EuclideanSpace ℝ (Fin 4), k μ * F ‖k‖) := by
    rw [← integral_neg]; refine integral_congr_ae (.of_forall fun k ↦ ?_)
    dsimp only; rw [(flipCoordIso μ).norm_map, flipCoordIso_apply]; simp
  linarith

/-- `wickTensorILI2 α η Λ Msq μ ν` equals `(tensorILI2 α η Λ Msq μ ν : ℂ)`. -/
theorem wickTensorILI2_eq_tensorILI2 (α : ℤ) {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η)
    {Λ Msq : ℝ} (hΛ : 0 < Λ) (hM : 0 < Msq) (μ ν : Fin 4) :
    wickTensorILI2 α η Λ Msq μ ν = (tensorILI2 α η Λ Msq μ ν : ℂ) := by
  rw [wickTensorILI2_eq_ofReal α hη hΛ hM μ ν, tensorILI2_eq_radial_4d α hη hΛ hM μ ν]

/-- The imaginary part of `wickTensorILI2 α η Λ Msq μ ν` vanishes. -/
theorem wickTensorILI2_im_eq_zero (α : ℤ) {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η)
    {Λ Msq : ℝ} (hΛ : 0 < Λ) (hM : 0 < Msq) (μ ν : Fin 4) :
    (wickTensorILI2 α η Λ Msq μ ν).im = 0 := by
  rw [wickTensorILI2_eq_tensorILI2 α hη hΛ hM μ ν, Complex.ofReal_im]

/-- Regularized Wick-rotated, Feynman-parameterized, shifted Dirac-trace integrand of
line 593, normalized by `1 / 4`. -/
noncomputable def vacPolWickShiftIntegrand (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ)
    (η : ℝ → ℝ) (Λ m : ℝ) (p : Fin 4 → ℝ) (μ ν : Fin 4) (x : ℝ)
    (q : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  (1 / 4 : ℂ) * Matrix.trace (γ μ * (diracSlashℂ γ (wickVec q - (x : ℂ) • fun α ↦ (p α : ℂ)) +
      (m : ℂ) • 1) * γ ν * (diracSlashℂ γ (wickVec q + (1 - (x : ℂ)) • fun α ↦ (p α : ℂ)) +
      (m : ℂ) • 1)) *
    ((1 - (x : ℂ)) * (minkowskiInnerℂ (wickVec q - (x : ℂ) • fun α ↦ (p α : ℂ))
        (wickVec q - (x : ℂ) • fun α ↦ (p α : ℂ)) + (m : ℂ) ^ 2) +
      (x : ℂ) * (minkowskiInnerℂ (wickVec q + (1 - (x : ℂ)) • fun α ↦ (p α : ℂ))
        (wickVec q + (1 - (x : ℂ)) • fun α ↦ (p α : ℂ)) + (m : ℂ) ^ 2)) ^ (-2 : ℤ) *
    (η (‖q‖ / Λ) : ℂ)

theorem vacPolWickShiftIntegrand_def :
    vacPolWickShiftIntegrand = fun (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (η : ℝ → ℝ)
      (Λ m : ℝ) (p : Fin 4 → ℝ) (μ ν : Fin 4) (x : ℝ) (q : EuclideanSpace ℝ (Fin 4)) ↦
      (1 / 4 : ℂ) * Matrix.trace (γ μ * (diracSlashℂ γ (wickVec q - (x : ℂ) • fun α ↦ (p α : ℂ)) +
        (m : ℂ) • 1) * γ ν * (diracSlashℂ γ (wickVec q + (1 - (x : ℂ)) • fun α ↦ (p α : ℂ)) +
        (m : ℂ) • 1)) *
        ((1 - (x : ℂ)) * (minkowskiInnerℂ (wickVec q - (x : ℂ) • fun α ↦ (p α : ℂ))
          (wickVec q - (x : ℂ) • fun α ↦ (p α : ℂ)) + (m : ℂ) ^ 2) +
        (x : ℂ) * (minkowskiInnerℂ (wickVec q + (1 - (x : ℂ)) • fun α ↦ (p α : ℂ))
          (wickVec q + (1 - (x : ℂ)) • fun α ↦ (p α : ℂ)) + (m : ℂ) ^ 2)) ^ (-2 : ℤ) *
        (η (‖q‖ / Λ) : ℂ) := by rfl

@[simp] theorem vacPolWickShiftIntegrand_apply (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ)
    (η : ℝ → ℝ) (Λ m : ℝ) (p : Fin 4 → ℝ) (μ ν : Fin 4) (x : ℝ)
    (q : EuclideanSpace ℝ (Fin 4)) :
    vacPolWickShiftIntegrand γ η Λ m p μ ν x q =
      (1 / 4 : ℂ) * Matrix.trace (γ μ * (diracSlashℂ γ (wickVec q - (x : ℂ) • fun α ↦ (p α : ℂ)) +
          (m : ℂ) • 1) * γ ν * (diracSlashℂ γ (wickVec q + (1 - (x : ℂ)) • fun α ↦ (p α : ℂ)) +
          (m : ℂ) • 1)) *
        ((1 - (x : ℂ)) * (minkowskiInnerℂ (wickVec q - (x : ℂ) • fun α ↦ (p α : ℂ))
            (wickVec q - (x : ℂ) • fun α ↦ (p α : ℂ)) + (m : ℂ) ^ 2) +
          (x : ℂ) * (minkowskiInnerℂ (wickVec q + (1 - (x : ℂ)) • fun α ↦ (p α : ℂ))
            (wickVec q + (1 - (x : ℂ)) • fun α ↦ (p α : ℂ)) + (m : ℂ) ^ 2)) ^ (-2 : ℤ) *
        (η (‖q‖ / Λ) : ℂ) := by rfl

private lemma integral_ofReal_euclid (f : EuclideanSpace ℝ (Fin 4) → ℝ) :
    (∫ q, (f q : ℂ)) = ((∫ q, f q : ℝ) : ℂ) := integral_ofReal

private lemma continuous_sq_add_neg2_eta {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η)
    (Λ : ℝ) {Msq : ℝ} (hM : 0 < Msq) :
    Continuous (fun q : EuclideanSpace ℝ (Fin 4) ↦ (‖q‖ ^ 2 + Msq) ^ (-2 : ℤ) * η (‖q‖ / Λ)) :=
  (((continuous_norm.pow 2).add continuous_const).zpow₀ (-2)
    fun _ ↦ Or.inl (by positivity : _ ^ 2 + Msq ≠ 0)).mul
    (hη.continuous.comp (continuous_norm.div_const Λ))

private lemma integrable_euclid_coord_mul_sq_add_neg2 {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η)
    {Λ Msq : ℝ} (hΛ : 0 < Λ) (hM : 0 < Msq) (α : Fin 4) :
    Integrable (fun q : EuclideanSpace ℝ (Fin 4) ↦
      q α * ((‖q‖ ^ 2 + Msq) ^ (-2 : ℤ) * η (‖q‖ / Λ))) := by
  refine (integrable_euclid_norm_pow_mul_sq_add_zpow hη hΛ hM 1 (-2)).mono
    ((PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) α).mul
      (continuous_sq_add_neg2_eta hη Λ hM)).aestronglyMeasurable (.of_forall fun q ↦ ?_)
  simp only [Real.norm_eq_abs, abs_mul, pow_one, abs_of_nonneg (norm_nonneg q), mul_assoc ‖q‖]
  exact mul_le_mul_of_nonneg_right
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le q α) (by positivity)

private lemma integrable_euclid_coord_mul2_sq_add_neg2 {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η)
    {Λ Msq : ℝ} (hΛ : 0 < Λ) (hM : 0 < Msq) (μ ν : Fin 4) :
    Integrable (fun q : EuclideanSpace ℝ (Fin 4) ↦
      q μ * q ν * ((‖q‖ ^ 2 + Msq) ^ (-2 : ℤ) * η (‖q‖ / Λ))) := by
  have hc := fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) i
  refine (integrable_euclid_norm_pow_mul_sq_add_zpow hη hΛ hM 2 (-2)).mono
    (((hc μ).mul (hc ν)).mul (continuous_sq_add_neg2_eta hη Λ hM)).aestronglyMeasurable
    (.of_forall fun q ↦ ?_)
  have hq : ∀ i, |q i| ≤ ‖q‖ := fun i ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le q i
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (norm_nonneg q),
    mul_assoc (‖q‖ ^ 2)]
  exact mul_le_mul_of_nonneg_right
    (by nlinarith [abs_nonneg (q μ), abs_nonneg (q ν), hq μ, hq ν]) (by positivity)

private lemma integrable_lowerℂ_wickVec_mul {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η)
    {Λ Msq : ℝ} (hΛ : 0 < Λ) (hM : 0 < Msq) (μ ν : Fin 4) :
    Integrable (fun q : EuclideanSpace ℝ (Fin 4) ↦
      minkowskiLowerℂ (wickVec q) μ * minkowskiLowerℂ (wickVec q) ν *
        (((‖q‖ ^ 2 + Msq) ^ (-2 : ℤ) * η (‖q‖ / Λ) : ℝ) : ℂ)) := by
  have heq : (fun q : EuclideanSpace ℝ (Fin 4) ↦
      minkowskiLowerℂ (wickVec q) μ * minkowskiLowerℂ (wickVec q) ν *
        (((‖q‖ ^ 2 + Msq) ^ (-2 : ℤ) * η (‖q‖ / Λ) : ℝ) : ℂ)) =
      fun q ↦ ((minkowskiMetricInv μ μ * minkowskiMetricInv ν ν : ℝ) : ℂ) *
        (wickFactor μ * wickFactor ν) *
        ((q μ * q ν * ((‖q‖ ^ 2 + Msq) ^ (-2 : ℤ) * η (‖q‖ / Λ)) : ℝ) : ℂ) := by
    funext q; simp only [minkowskiLowerℂ_apply, wickVec_apply, wickMomentum_apply,
      Complex.ofReal_mul]; ring
  rw [heq]
  exact (Complex.ofRealCLM.integrable_comp
    (integrable_euclid_coord_mul2_sq_add_neg2 hη hΛ hM μ ν)).const_mul _

private lemma integral_lowerℂ_wickVec_mul {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η)
    {Λ Msq : ℝ} (hΛ : 0 < Λ) (hM : 0 < Msq) (μ ν : Fin 4) :
    ((2 * π) ^ (-4 : ℤ) : ℂ) * ∫ q : EuclideanSpace ℝ (Fin 4),
      minkowskiLowerℂ (wickVec q) μ * minkowskiLowerℂ (wickVec q) ν *
        (((‖q‖ ^ 2 + Msq) ^ (-2 : ℤ) * η (‖q‖ / Λ) : ℝ) : ℂ) =
      (tensorILI2 (-1) η Λ Msq μ ν : ℂ) := by
  by_cases hμν : μ = ν
  · subst hμν
    have hsq : (minkowskiMetricInv μ μ : ℂ) * (minkowskiMetricInv μ μ : ℂ) = 1 := by
      fin_cases μ <;> simp [minkowskiMetricInv_apply, PseudoEuclidean.minkowski13Sign_def]
    rw [show (fun q : EuclideanSpace ℝ (Fin 4) ↦ minkowskiLowerℂ (wickVec q) μ *
        minkowskiLowerℂ (wickVec q) μ * (((‖q‖ ^ 2 + Msq) ^ (-2 : ℤ) * η (‖q‖ / Λ) : ℝ) :
        ℂ)) = fun q ↦ wickMomentum μ q * wickMomentum μ q * (((‖q‖ ^ 2 + Msq) ^
        (-(3 + (-1 : ℤ))) * η (‖q‖ / Λ) : ℝ) : ℂ) from funext fun q ↦ by
      rw [show (-(3 + (-1 : ℤ)) : ℤ) = -2 by norm_num]; simp only [minkowskiLowerℂ_apply,
        wickVec_apply]; linear_combination (wickMomentum μ q * wickMomentum μ q *
        (((‖q‖ ^ 2 + Msq) ^ (-2 : ℤ) * η (‖q‖ / Λ) : ℝ) : ℂ)) * hsq,
      ← wickTensorILI2_eq_tensorILI2 (-1) hη hΛ hM μ μ, wickTensorILI2_def]
  · let g : EuclideanSpace ℝ (Fin 4) → ℂ := fun q ↦
      minkowskiLowerℂ (wickVec q) μ * minkowskiLowerℂ (wickVec q) ν *
        (((‖q‖ ^ 2 + Msq) ^ (-2 : ℤ) * η (‖q‖ / Λ) : ℝ) : ℂ)
    have h0 := ((flipCoordIso μ).measurePreserving.integral_comp
      (flipCoordIso μ).toHomeomorph.measurableEmbedding g).symm
    have h1 : (∫ q, g (flipCoordIso μ q)) = -(∫ q, g q) := by
      rw [← integral_neg]; refine integral_congr_ae (.of_forall fun q ↦ ?_)
      dsimp only [g]; rw [(flipCoordIso μ).norm_map]
      simp only [minkowskiLowerℂ_apply, wickVec_apply, wickMomentum_apply, flipCoordIso_apply,
        ↓reduceIte, Ne.symm hμν, Complex.ofReal_neg]; ring
    change ((2 * π) ^ (-4 : ℤ) : ℂ) * (∫ q, g q) = _
    rw [show (∫ q, g q) = 0 by linear_combination (1 / 2 : ℂ) * (h0.trans h1), mul_zero,
      tensorILI2_eq_radial_4d (-1) hη hΛ hM μ ν, minkowskiMetricInv_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hμν]; simp

private lemma integrable_and_integral_coord_mul {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η)
    {Λ Msq : ℝ} (hΛ : 0 < Λ) (hM : 0 < Msq) (α : Fin 4) (c : ℂ) :
    Integrable (fun q : EuclideanSpace ℝ (Fin 4) ↦
      c * ((q α : ℂ) * (((‖q‖ ^ 2 + Msq) ^ (-2 : ℤ) * η (‖q‖ / Λ) : ℝ) : ℂ))) ∧
      (∫ q : EuclideanSpace ℝ (Fin 4),
        c * ((q α : ℂ) * (((‖q‖ ^ 2 + Msq) ^ (-2 : ℤ) * η (‖q‖ / Λ) : ℝ) : ℂ))) = 0 := by
  have heq : (fun q : EuclideanSpace ℝ (Fin 4) ↦
      c * ((q α : ℂ) * (((‖q‖ ^ 2 + Msq) ^ (-2 : ℤ) * η (‖q‖ / Λ) : ℝ) : ℂ))) =
      fun q ↦ c * ((q α * ((‖q‖ ^ 2 + Msq) ^ (-2 : ℤ) * η (‖q‖ / Λ)) : ℝ) : ℂ) := by
    funext q; simp only [Complex.ofReal_mul]
  rw [heq]
  refine ⟨(Complex.ofRealCLM.integrable_comp
    (integrable_euclid_coord_mul_sq_add_neg2 hη hΛ hM α)).const_mul c, ?_⟩
  rw [integral_const_mul, integral_ofReal_euclid,
    integral_euclid_coord_mul_radial (fun r : ℝ ↦ (r ^ 2 + Msq) ^ (-2 : ℤ) * η (r / Λ)) α,
    Complex.ofReal_zero, mul_zero]

/-- Equivalence between the Wick-rotated Feynman-parameterized shifted fermion loop integral
line 593 and `vacPolFermionReg`. -/
theorem vacPolFermionReg_eq_wickShiftLoopIntegral
    {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} (hγ : IsDiracGamma γ)
    {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η) {Λ : ℝ} (hΛ : 0 < Λ)
    {m : ℝ} (hm : m ≠ 0) {p : Fin 4 → ℝ}
    (hp : 0 < m ^ 2 + (1 / 4 : ℝ) * PseudoEuclidean.minkowskiInner p p) (μ ν : Fin 4) :
    ∫ x in (0 : ℝ)..1, Complex.I * ((2 * π) ^ (-4 : ℤ) : ℂ) *
        ∫ q : EuclideanSpace ℝ (Fin 4), vacPolWickShiftIntegrand γ η Λ m p μ ν x q =
      vacPolFermionReg η η η Λ m p μ ν := by
  rw [vacPolFermionReg_apply]; refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hx; set Msq := feynmanMassSq m p x
  have hM : 0 < Msq := lt_of_lt_of_le (lt_min (sq_pos_of_ne_zero hm) hp)
    (feynmanMassSq_bounds_of_subthreshold hx).1
  let F : ℝ → ℝ := fun r ↦ (r ^ 2 + Msq) ^ (-2 : ℤ) * η (r / Λ)
  let term (α : Fin 4) (c : ℂ) (q : EuclideanSpace ℝ (Fin 4)) : ℂ :=
    c * ((q α : ℂ) * (((‖q‖ ^ 2 + Msq) ^ (-2 : ℤ) * η (‖q‖ / Λ) : ℝ) : ℂ))
  let t1 (q : EuclideanSpace ℝ (Fin 4)) : ℂ :=
    2 * (minkowskiLowerℂ (wickVec q) μ * minkowskiLowerℂ (wickVec q) ν * ((F ‖q‖ : ℝ) : ℂ))
  let t2 (q : EuclideanSpace ℝ (Fin 4)) : ℂ :=
    (minkowskiMetricInv μ ν : ℂ) * (((‖q‖ ^ 2 + Msq) ^ (-1 : ℤ) * η (‖q‖ / Λ) : ℝ) : ℂ)
  let c₃ : ℂ := ((2 * x * (1 - x) * (PseudoEuclidean.minkowskiInner p p *
    minkowskiMetricInv μ ν - minkowskiLower p μ * minkowskiLower p ν) : ℝ) : ℂ)
  let t3 (q : EuclideanSpace ℝ (Fin 4)) : ℂ := c₃ * ((F ‖q‖ : ℝ) : ℂ)
  let s : ℂ := 1 - 2 * (x : ℂ)
  let cμ : ℂ := s * (minkowskiMetricInv μ μ : ℂ) * wickFactor μ * (minkowskiLower p ν : ℂ)
  let cν : ℂ := s * (minkowskiMetricInv ν ν : ℂ) * wickFactor ν * (minkowskiLower p μ : ℂ)
  let cα (α : Fin 4) : ℂ := s * (minkowskiMetricInv μ ν : ℂ) *
    (minkowskiMetricInv α α : ℂ) * wickFactor α * (p α : ℂ)
  let t4 (q : EuclideanSpace ℝ (Fin 4)) : ℂ :=
    term μ cμ q + term ν cν q - ∑ α : Fin 4, term α (cα α) q
  have hsplit :
      vacPolWickShiftIntegrand γ η Λ m p μ ν x = fun q ↦ (t1 q - t2 q + t3 q) + t4 q := by
    funext q
    rw [vacPolWickShiftIntegrand_apply, feynman_denom_shiftℂ, feynman_numerator_shiftℂ hγ]
    have hz2 : ((‖q‖ ^ 2 + Msq : ℝ) : ℂ) ^ (-2 : ℤ) = (((‖q‖ ^ 2 + Msq) ^ (-2 : ℤ) : ℝ) : ℂ) :=
      (map_zpow₀ Complex.ofRealHom (‖q‖ ^ 2 + Msq) (-2)).symm
    have hz1 : ((‖q‖ ^ 2 + Msq : ℝ) : ℂ) * (((‖q‖ ^ 2 + Msq) ^ (-2 : ℤ) : ℝ) : ℂ) =
        (((‖q‖ ^ 2 + Msq) ^ (-1 : ℤ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← zpow_one_add₀ (by positivity : ‖q‖ ^ 2 + Msq ≠ 0)]; norm_num
    set W := (((‖q‖ ^ 2 + Msq) ^ (-2 : ℤ) : ℝ) : ℂ)
    set E := (η (‖q‖ / Λ) : ℂ); set g := (minkowskiMetricInv μ ν : ℂ)
    have hV : s * (minkowskiLowerℂ (wickVec q) μ * (minkowskiLower p ν : ℂ) +
        (minkowskiLower p μ : ℂ) * minkowskiLowerℂ (wickVec q) ν -
        g * minkowskiInnerℂ (wickVec q) (fun α ↦ (p α : ℂ))) * (W * E) = t4 q := by
      simp only [t4, term, s, cμ, cν, cα, W, E, g, minkowskiInnerℂ_apply, minkowskiLowerℂ_apply,
        wickVec_apply, wickMomentum_apply, sub_mul, add_mul, mul_sub, mul_add,
        Finset.mul_sum, Finset.sum_mul, Complex.ofReal_mul]
      exact congrArg₂ (· - ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [show (‖q‖ : ℂ) ^ 2 + (feynmanMassSq m p x : ℂ) = ((‖q‖ ^ 2 + Msq : ℝ) : ℂ) by
      push_cast; rfl, hz2, show (1 / 4 : ℂ) * ((4 : ℂ) * (2 * minkowskiLowerℂ (wickVec q) μ *
        minkowskiLowerℂ (wickVec q) ν - g * ((‖q‖ ^ 2 + Msq : ℝ) : ℂ) + c₃ +
        (1 - 2 * (x : ℂ)) * (minkowskiLowerℂ (wickVec q) μ * (minkowskiLower p ν : ℂ) +
          (minkowskiLower p μ : ℂ) * minkowskiLowerℂ (wickVec q) ν -
          g * minkowskiInnerℂ (wickVec q) (fun α ↦ (p α : ℂ))))) * W * E =
        t1 q - g * (((‖q‖ ^ 2 + Msq : ℝ) : ℂ) * W * E) + t3 q + t4 q by
      rw [← hV]; dsimp only [t1, t3, F, W, E, g, s]; simp only [Complex.ofReal_mul]; ring, hz1]
    dsimp only [t2, E, g]; simp only [Complex.ofReal_mul]
  have hi1 : Integrable t1 := (integrable_lowerℂ_wickVec_mul hη hΛ hM μ ν).const_mul 2
  have hi2 : Integrable t2 :=
    (Complex.ofRealCLM.integrable_comp (integrable_scalarILI_integrand hη hΛ hM (-1))).const_mul _
  have hi3 : Integrable t3 :=
    (Complex.ofRealCLM.integrable_comp (integrable_scalarILI_integrand hη hΛ hM 0)).const_mul _
  have hμi := integrable_and_integral_coord_mul hη hΛ hM μ cμ
  have hνi := integrable_and_integral_coord_mul hη hΛ hM ν cν
  have hαi := fun α ↦ integrable_and_integral_coord_mul hη hΛ hM α (cα α)
  have hμν : Integrable (fun q ↦ term μ cμ q + term ν cν q) := hμi.1.add hνi.1
  have hαs : Integrable (fun q ↦ ∑ α : Fin 4, term α (cα α) q) :=
    integrable_finsetSum _ fun α _ ↦ (hαi α).1
  have hint_t4 : ∫ q : EuclideanSpace ℝ (Fin 4), t4 q = 0 := by
    dsimp only [t4]; rw [integral_sub hμν hαs]
    dsimp only [term]; rw [integral_add hμi.1 hνi.1, integral_finsetSum _ fun α _ ↦ (hαi α).1,
      hμi.2, hνi.2, Finset.sum_congr rfl fun α _ ↦ (hαi α).2]; simp
  have hq_sum : (∫ q : EuclideanSpace ℝ (Fin 4), vacPolWickShiftIntegrand γ η Λ m p μ ν x q) =
      (∫ q, t1 q) - (∫ q, t2 q) + (∫ q, t3 q) := by
    have hit4 : Integrable t4 := hμν.sub hαs
    have h12 : Integrable (fun q ↦ t1 q - t2 q) := hi1.sub hi2
    have h123 : Integrable (fun q ↦ t1 q - t2 q + t3 q) := h12.add hi3
    rw [hsplit]; dsimp only
    rw [integral_add h123 hit4, integral_add h12 hi3, integral_sub hi1 hi2, hint_t4, add_zero]
  have hpi : ((2 * π) ^ (-4 : ℤ) : ℂ) = (((2 * π) ^ (-4 : ℤ) : ℝ) : ℂ) := by push_cast; rfl
  have hev1 : ((2 * π) ^ (-4 : ℤ) : ℂ) * ∫ q, t1 q = (2 * tensorILI2 (-1) η Λ Msq μ ν : ℂ) := by
    dsimp only [t1]; rw [integral_const_mul, ← mul_assoc, mul_comm ((2 * π) ^ (-4 : ℤ) : ℂ) 2,
      mul_assoc, integral_lowerℂ_wickVec_mul hη hΛ hM μ ν]
  have hev2 : ((2 * π) ^ (-4 : ℤ) : ℂ) * ∫ q, t2 q =
      (minkowskiMetricInv μ ν * scalarILI (-1) η Λ Msq : ℂ) := by
    dsimp only [t2]; rw [integral_const_mul, integral_ofReal_euclid, ← mul_assoc,
      mul_comm ((2 * π) ^ (-4 : ℤ) : ℂ), mul_assoc, hpi, ← Complex.ofReal_mul, scalarILI_apply]
    norm_num
  have hev3 : ((2 * π) ^ (-4 : ℤ) : ℂ) * ∫ q, t3 q =
      (2 * x * (1 - x) * (PseudoEuclidean.minkowskiInner p p * minkowskiMetricInv μ ν -
        minkowskiLower p μ * minkowskiLower p ν) * scalarILI 0 η Λ Msq : ℂ) := by
    dsimp only [t3, F]; rw [integral_const_mul, integral_ofReal_euclid, ← mul_assoc,
      mul_comm ((2 * π) ^ (-4 : ℤ) : ℂ), mul_assoc, hpi, ← Complex.ofReal_mul, scalarILI_apply]
    dsimp only [c₃]; push_cast; norm_num
  rw [hq_sum, mul_add, mul_sub, mul_assoc Complex.I, mul_assoc Complex.I, mul_assoc Complex.I,
    hev1, hev2, hev3, vacPolFermionIntegrand_apply]; push_cast; ring

/-- Interval integrability of `vacPolFermionIntegrand` on `[0, 1]` under subthreshold kinematics. -/
theorem intervalIntegrable_vacPolFermionIntegrand {η₂ θ₂ η₀ : ℝ → ℝ}
    (hη₂ : IsHalfLineSchwartz η₂) (hθ₂ : IsHalfLineSchwartz θ₂) (hη₀ : IsHalfLineSchwartz η₀)
    {Λ : ℝ} (hΛ : 0 < Λ) {m : ℝ} (hm : m ≠ 0) {p : Fin 4 → ℝ}
    (hp : 0 < m ^ 2 + (1 / 4 : ℝ) * PseudoEuclidean.minkowskiInner p p) (μ ν : Fin 4) :
    IntervalIntegrable (vacPolFermionIntegrand η₂ θ₂ η₀ Λ m p μ ν) volume 0 1 := by
  let c₀ := min (m ^ 2) (m ^ 2 + (1 / 4 : ℝ) * PseudoEuclidean.minkowskiInner p p)
  have hc₀ : 0 < c₀ := lt_min (sq_pos_of_ne_zero hm) hp
  have hM_cont : Continuous (feynmanMassSq m p) := continuous_const.add
    ((continuous_id.mul (continuous_const.sub continuous_id)).mul continuous_const)
  have hc_sc : ∀ {α : ℤ} {f : ℝ → ℝ}, -2 ≤ α → IsHalfLineSchwartz f →
      ContinuousOn (fun x ↦ scalarILI α f Λ (feynmanMassSq m p x)) (Set.Icc 0 1) :=
    fun hα hf ↦ (continuousOn_scalarILI_Ioi hα hf hΛ hc₀ min_le_max).comp hM_cont.continuousOn
      fun _ hx ↦ feynmanMassSq_bounds_of_subthreshold hx
  have hc_t2 :
      ContinuousOn (fun x ↦ tensorILI2 (-1) θ₂ Λ (feynmanMassSq m p x) μ ν) (Set.Icc 0 1) :=
    ContinuousOn.congr ((continuousOn_const (c := (1 / 4 : ℝ) * minkowskiMetricInv μ ν)).mul
      ((hc_sc (by decide) hθ₂).sub (hM_cont.continuousOn.mul (hc_sc (by decide) hθ₂))))
      fun x hx ↦ tensorILI2_eq_scalarILI (-1) hθ₂ hΛ
        (lt_of_lt_of_le hc₀ (feynmanMassSq_bounds_of_subthreshold hx).1) μ ν
  refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le zero_le_one]
  exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
    (((continuousOn_const.mul hc_t2).sub (continuousOn_const.mul (hc_sc (by decide) hη₂))).add
      ((((continuousOn_const.mul continuousOn_id).mul
        (continuousOn_const.sub continuousOn_id)).mul continuousOn_const).mul
        (hc_sc (by decide) hη₀))))

/-- Symmetry $\Pi^{(f)}_{\mu\nu} = \Pi^{(f)}_{\nu\mu}$ of `vacPolFermionReg`. -/
theorem vacPolFermionReg_symm (η₂ θ₂ η₀ : ℝ → ℝ) (Λ m : ℝ) (p : Fin 4 → ℝ) (μ ν : Fin 4) :
    vacPolFermionReg η₂ θ₂ η₀ Λ m p μ ν = vacPolFermionReg η₂ θ₂ η₀ Λ m p ν μ := by
  simp only [vacPolFermionReg_apply, vacPolFermionIntegrand_apply]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [show tensorILI2 (-1) θ₂ Λ (feynmanMassSq m p x) μ ν =
      tensorILI2 (-1) θ₂ Λ (feynmanMassSq m p x) ν μ by
    simp only [tensorILI2_apply, wickTensorILI2_def]; congr 2; exact integral_congr_ae (.of_forall
      fun _ ↦ by ring), minkowskiMetricInv_symm μ ν, mul_comm (minkowskiLower p μ)]

/-- Asymptotic left generalised Ward identity $\sum_\mu p^\mu \Pi^{(f)}_{\mu\nu}(p) \to 0$. -/
theorem vacPolFermionReg_ward_left {η₂ θ₂ η₀ : ℝ → ℝ}
    (hη₂ : IsRegulator η₂) (hθ₂ : IsRegulator θ₂) (hη₀ : IsHalfLineSchwartz η₀)
    (hwu : WuCond1 (-1) η₂ θ₂) {m : ℝ} (hm : m ≠ 0) {p : Fin 4 → ℝ}
    (hp : 0 < m ^ 2 + (1 / 4 : ℝ) * PseudoEuclidean.minkowskiInner p p) (ν : Fin 4) :
    Tendsto (fun Λ : ℝ ↦ ∑ μ : Fin 4, (p μ : ℂ) * vacPolFermionReg η₂ θ₂ η₀ Λ m p μ ν)
      atTop (𝓝 0) := by
  let c₀ := min (m ^ 2) (m ^ 2 + (1 / 4 : ℝ) * PseudoEuclidean.minkowskiInner p p)
  have hc₀ : 0 < c₀ := lt_min (sq_pos_of_ne_zero hm) hp
  rw [Metric.tendsto_atTop]; intro ε hε
  let Pnorm : ℝ := ∑ μ : Fin 4, |p μ|; let δ : ℝ := ε / (4 * (Pnorm + 1))
  obtain ⟨L, hL⟩ := ((eventually_gt_atTop (0 : ℝ)).and (eventually_all.mpr fun μ ↦
    quadILI_uniform_tendsto_of_wuCond1 hη₂ hθ₂ hwu hc₀ min_le_max μ ν δ
      (by positivity))).exists_forall_of_atTop
  refine ⟨L, fun Λ hΛ_ge ↦ ?_⟩; obtain ⟨hΛ, hΛ_bd⟩ := hL Λ hΛ_ge
  have hint_fn : ∀ μ : Fin 4, IntervalIntegrable
      (fun x ↦ (p μ : ℂ) * vacPolFermionIntegrand η₂ θ₂ η₀ Λ m p μ ν x) volume 0 1 := fun μ ↦
    (intervalIntegrable_vacPolFermionIntegrand hη₂.isHalfLineSchwartz hθ₂.isHalfLineSchwartz hη₀
      hΛ hm hp μ ν).const_mul _
  have hsum_eq : (∑ μ : Fin 4, (p μ : ℂ) * vacPolFermionReg η₂ θ₂ η₀ Λ m p μ ν) = ∫ x in
      (0 : ℝ)..1, ∑ μ : Fin 4, (p μ : ℂ) * vacPolFermionIntegrand η₂ θ₂ η₀ Λ m p μ ν x := by
    simp only [vacPolFermionReg_apply, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_finsetSum fun μ _ ↦ hint_fn μ]
  have hcancel : ∀ x : ℝ, (∑ μ : Fin 4, (p μ : ℂ) * vacPolFermionIntegrand η₂ θ₂ η₀ Λ m p μ ν x) =
      Complex.I * (((∑ μ : Fin 4, p μ * (2 * tensorILI2 (-1) θ₂ Λ (feynmanMassSq m p x) μ ν -
        minkowskiMetricInv μ ν * scalarILI (-1) η₂ Λ (feynmanMassSq m p x))) : ℝ) : ℂ) := by
    intro x
    simp only [vacPolFermionIntegrand_apply, mul_left_comm _ Complex.I, ← Complex.ofReal_mul]
    rw [← Finset.mul_sum, ← Complex.ofReal_sum]; congr 2
    have htr : (∑ μ : Fin 4, p μ * (PseudoEuclidean.minkowskiInner p p * minkowskiMetricInv μ ν -
        minkowskiLower p μ * minkowskiLower p ν)) *
        (2 * x * (1 - x) * scalarILI 0 η₀ Λ (feynmanMassSq m p x)) = 0 := by
      rw [transverse_projector_contract_left, zero_mul]
    symm; rw [← add_zero (∑ μ : Fin 4, _), ← htr, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_eq, dist_zero_right]
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ‖∑ μ : Fin 4, (p μ : ℂ) * vacPolFermionIntegrand η₂ θ₂ η₀ Λ m p μ ν x‖ ≤ Pnorm * δ := by
    intro x hx
    rw [hcancel x, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun μ _ ↦ ?_).trans_eq (Finset.sum_mul ..).symm)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left
      (hΛ_bd μ _ (feynmanMassSq_bounds_of_subthreshold hx)) (abs_nonneg _)
  have hmono : (∫ x in (0 : ℝ)..1,
      ‖∑ μ : Fin 4, (p μ : ℂ) * vacPolFermionIntegrand η₂ θ₂ η₀ Λ m p μ ν x‖) ≤ Pnorm * δ :=
    (intervalIntegral.integral_mono_on zero_le_one
      ((IntervalIntegrable.sum Finset.univ fun μ _ ↦ hint_fn μ).norm)
      (intervalIntegrable_const (c := Pnorm * δ)) hpt).trans_eq (by simp)
  have hfinal : Pnorm * δ < ε := by
    have : 0 < Pnorm + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : Pnorm ≤ Pnorm + 1)
      (by positivity : 0 ≤ δ), show (Pnorm + 1) * δ = ε / 4 by dsimp [δ]; field_simp]
  exact (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_lt
    (hmono.trans_lt hfinal)

/-- Asymptotic right generalised Ward identity $\sum_\nu \Pi^{(f)}_{\mu\nu}(p) p^\nu \to 0$. -/
theorem vacPolFermionReg_ward_right {η₂ θ₂ η₀ : ℝ → ℝ}
    (hη₂ : IsRegulator η₂) (hθ₂ : IsRegulator θ₂) (hη₀ : IsHalfLineSchwartz η₀)
    (hwu : WuCond1 (-1) η₂ θ₂) {m : ℝ} (hm : m ≠ 0) {p : Fin 4 → ℝ}
    (hp : 0 < m ^ 2 + (1 / 4 : ℝ) * PseudoEuclidean.minkowskiInner p p) (μ : Fin 4) :
    Tendsto (fun Λ : ℝ ↦ ∑ ν : Fin 4, vacPolFermionReg η₂ θ₂ η₀ Λ m p μ ν * (p ν : ℂ))
      atTop (𝓝 0) := by
  have heq : (fun Λ : ℝ ↦ ∑ ν : Fin 4, vacPolFermionReg η₂ θ₂ η₀ Λ m p μ ν * (p ν : ℂ)) =
      fun Λ ↦ ∑ ν : Fin 4, (p ν : ℂ) * vacPolFermionReg η₂ θ₂ η₀ Λ m p ν μ :=
    funext fun Λ ↦ Finset.sum_congr rfl fun ν _ ↦ by rw [vacPolFermionReg_symm, mul_comm]
  rw [heq]; exact vacPolFermionReg_ward_left hη₂ hθ₂ hη₀ hwu hm hp μ

/-- Non-vacuity witness for the asymptotic Ward identities of `vacPolFermionReg`. -/
theorem exists_vacPolFermionReg_ward :
    ∃ (η₂ θ₂ η₀ : ℝ → ℝ) (m : ℝ) (p : Fin 4 → ℝ),
      IsRegulator η₂ ∧ IsRegulator θ₂ ∧ IsRegulator η₀ ∧
        WuCond1 (-1) η₂ θ₂ ∧ m ≠ 0 ∧ p ≠ 0 ∧ 0 ≤ PseudoEuclidean.minkowskiInner p p ∧
        (∀ ν : Fin 4, Tendsto (fun Λ : ℝ ↦
          ∑ μ : Fin 4, (p μ : ℂ) * vacPolFermionReg η₂ θ₂ η₀ Λ m p μ ν) atTop (𝓝 0)) ∧
        (∀ μ : Fin 4, Tendsto (fun Λ : ℝ ↦
          ∑ ν : Fin 4, vacPolFermionReg η₂ θ₂ η₀ Λ m p μ ν * (p ν : ℂ)) atTop (𝓝 0)) := by
  obtain ⟨η₁, hη₁⟩ := exists_isEnhancedOrder_one
  obtain ⟨hreg, _⟩ := (isEnhancedOrder_iff 1 η₁).mp hη₁
  let θ₂ := rescaledRegulator η₁ (Real.exp (-1 / 4)); let p : Fin 4 → ℝ := ![0, 1, 0, 0]
  have hθ₂ : IsRegulator θ₂ := isRegulator_rescaledRegulator hreg (Real.exp_pos _)
  have hwu := wuCond1_rescaledSolution hη₁ (-1) le_rfl
  have hp0 : 0 < 1 ^ 2 + (1 / 4 : ℝ) * PseudoEuclidean.minkowskiInner p p := by
    simp [PseudoEuclidean.minkowskiInner_apply, p]; norm_num
  exact ⟨η₁, θ₂, η₁, 1, p, hreg, hθ₂, hreg, hwu, one_ne_zero,
    fun h ↦ by simpa [p] using congrFun h 1, by simp [PseudoEuclidean.minkowskiInner_apply, p],
    fun ν ↦ vacPolFermionReg_ward_left hreg hθ₂ hreg.isHalfLineSchwartz hwu one_ne_zero hp0 ν,
    fun μ ↦ vacPolFermionReg_ward_right hreg hθ₂ hreg.isHalfLineSchwartz hwu one_ne_zero hp0 μ⟩

end VacuumPolarisationWard

end Papers.arxiv_2401_10981
