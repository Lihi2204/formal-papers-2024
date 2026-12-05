module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athanasios E. Tzavaras, "Sustained
   Oscillations in Hyperbolic–Parabolic Systems", arXiv:2404.18457,
   https://arxiv.org/abs/2404.18457, DOI: https://doi.org/10.1007/s00205-024-01999-5. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2404_18457.LinearOscillations1D
public import Papers.arxiv_2404_18457.LinearOscillationsMD
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Linear Adiabatic Thermoviscoelasticity (Section 2.4 and Remark 2.1)

Formalization of Section 2.4 and Remark 2.1 of `arXiv:2404.18457` (Tzavaras, 2024):
- Multi-dimensional linear adiabatic thermoviscoelasticity (`linate`, `κ = 0`), modified acoustic
  tensor `Q^m = Q + (M ν) ⊗ (M ν)` (positive definite under `(H₁)` and `(H₂)` without `(H₃)`),
  spectral eigenbasis, reduction (`odeds`, `eqb`, `exode3`), and slowly decaying adiabatic waves
  exhibiting leading-order oscillations in `(θ, ∇u, ∇v)` (`behtheta`);
- Remark 2.1 (`lintvead2`): 1-d adiabatic linear thermoviscoelasticity (`κ = 0`) with leading-order
  oscillations in `(w, ∂_x v, θ)`, contrasting with `κ > 0`.

All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2404_18457

open Asymptotics Complex Filter Matrix Set Topology
open scoped BigOperators

private lemma hasDerivAt_dotProduct_update {d : ℕ} (ν x : Fin d → ℝ) (α : Fin d) :
    HasDerivAt (fun s : ℝ ↦ dotProduct ν (Function.update x α s)) (ν α) (x α) := by
  have hfun : (fun s : ℝ ↦ dotProduct ν (Function.update x α s)) =
      fun s : ℝ ↦ ν α * s + ∑ β ∈ Finset.univ.erase α, ν β * x β := by
    ext s
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ α), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun β hβ ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hβ)]
  rw [hfun]
  simpa using ((hasDerivAt_id (x α)).const_mul (ν α)).add_const
    (∑ β ∈ Finset.univ.erase α, ν β * x β)

private lemma hasDerivAt_const_mul_cexp_md (c ρ : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ c * Complex.exp (ρ * (τ : ℂ)))
      (c * ρ * Complex.exp (ρ * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ ρ * (τ : ℂ)) ρ t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ρ
  convert h1.cexp.const_mul c using 1; ring

/-! ### 5. Section 2.4: Linear Adiabatic Thermoviscoelasticity (`linate`, `κ = 0`) -/

/-- Multi-dimensional linear adiabatic thermoviscoelasticity (`linate`, Section 2.4): the special
case `κ = 0` of (`lintved`). -/
def IsLinearAdiabaticMDSol {d : ℕ}
    (A : Fin d → Fin d → Fin d → Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (mu : ℝ) (u : ℝ → (Fin d → ℝ) → Fin d → ℂ) (theta : ℝ → (Fin d → ℝ) → ℂ) : Prop :=
  IsLinearThermoViscoMDSol A M mu 0 u theta

/-- Definitional unfolding lemma for `IsLinearAdiabaticMDSol`. -/
theorem isLinearAdiabaticMDSol_def {d : ℕ}
    (A : Fin d → Fin d → Fin d → Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (mu : ℝ) (u : ℝ → (Fin d → ℝ) → Fin d → ℂ) (theta : ℝ → (Fin d → ℝ) → ℂ) :
    IsLinearAdiabaticMDSol A M mu u theta ↔ IsLinearThermoViscoMDSol A M mu 0 u theta := by rfl

/-- Modified acoustic tensor `Q^m(ν) = Q(ν) + (M ν) ⊗ (M ν)` (`main.tex:798`). -/
def modifiedAcousticTensor {d : ℕ} (A : Fin d → Fin d → Fin d → Fin d → ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (ν : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  acousticTensor A ν + Matrix.vecMulVec (M.mulVec ν) (M.mulVec ν)

/-- Entrywise evaluation lemma for `modifiedAcousticTensor`. -/
@[simp] theorem modifiedAcousticTensor_apply {d : ℕ}
    (A : Fin d → Fin d → Fin d → Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (ν : Fin d → ℝ) (k l : Fin d) :
    modifiedAcousticTensor A M ν k l =
      acousticTensor A ν k l + M.mulVec ν k * M.mulVec ν l := by rfl

/-- Under `(H₁)` and `(H₂)` (without requiring `(H₃)`), the modified acoustic tensor `Q^m(ν)` is
symmetric positive definite (`main.tex:795-800`). -/
theorem modifiedAcousticTensor_posDef {d : ℕ} {A : Fin d → Fin d → Fin d → Fin d → ℝ}
    (hA1 : IsSymmetricElasticTensor A) (hA2 : IsRankOneConvexTensor A)
    (M : Matrix (Fin d) (Fin d) ℝ) {ν : Fin d → ℝ} (hν : dotProduct ν ν = 1) :
    (modifiedAcousticTensor A M ν).PosDef := by
  have hQ := acousticTensor_posDef hA1 hA2 hν
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun ξ hξ ↦ ?_⟩
  · ext k l
    simp only [Matrix.conjTranspose_apply, star_trivial, modifiedAcousticTensor_apply]
    have hQk := congr_fun (congr_fun hQ.isHermitian k) l
    simp only [Matrix.conjTranspose_apply, star_trivial] at hQk
    rw [hQk]; ring
  · have h1 := (Matrix.posDef_iff_dotProduct_mulVec.mp hQ).2 hξ
    let w : Fin d → ℝ := M.mulVec ν
    have h2 : dotProduct (star ξ) ((Matrix.vecMulVec w w).mulVec ξ) =
        (dotProduct w ξ) ^ 2 := by
      simp only [dotProduct, star_trivial, Matrix.mulVec, Matrix.vecMulVec_apply, sq,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [modifiedAcousticTensor, Matrix.add_mulVec, dotProduct_add, h2]
    linarith [sq_nonneg (dotProduct w ξ)]

/-- Spectral decomposition of the modified acoustic tensor `Q^m(ν)` (`main.tex:800-803`): under
`(H₁)` and `(H₂)`, `Q^m(ν)` has an orthonormal basis of unit eigenvectors `ζ^r` with strictly
positive eigenvalues `σ^r > 0`. -/
theorem exists_modifiedAcousticTensor_eigenbasis {d : ℕ}
    {A : Fin d → Fin d → Fin d → Fin d → ℝ}
    (hA1 : IsSymmetricElasticTensor A) (hA2 : IsRankOneConvexTensor A)
    (M : Matrix (Fin d) (Fin d) ℝ) {ν : Fin d → ℝ} (hν : dotProduct ν ν = 1) :
    ∃ (sigma : Fin d → ℝ) (ζ : Fin d → Fin d → ℝ),
      (∀ r, 0 < sigma r) ∧
      (∀ r, dotProduct (ζ r) (ζ r) = 1) ∧
      (∀ r s, r ≠ s → dotProduct (ζ r) (ζ s) = 0) ∧
      (∀ r, (modifiedAcousticTensor A M ν).mulVec (ζ r) = sigma r • ζ r) := by
  have hPD := modifiedAcousticTensor_posDef hA1 hA2 M hν
  have hH := hPD.isHermitian
  refine ⟨hH.eigenvalues, fun r ↦ ⇑(hH.eigenvectorBasis r), ?_, ?_, ?_, ?_⟩
  · intro r
    have hnorm : dotProduct (⇑(hH.eigenvectorBasis r)) (⇑(hH.eigenvectorBasis r)) = 1 := by
      have h := hH.eigenvectorBasis.orthonormal.1 r
      rw [EuclideanSpace.norm_eq] at h
      have hsq : ∑ i : Fin d, ‖(hH.eigenvectorBasis r).ofLp i‖ ^ 2 = 1 := by
        have := congr_arg (· ^ 2) h
        rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at this
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
    have hne : (⇑(hH.eigenvectorBasis r) : Fin d → ℝ) ≠ 0 := fun h0 ↦ by
      rw [h0, dotProduct_zero] at hnorm; norm_num at hnorm
    have hq := (Matrix.posDef_iff_dotProduct_mulVec.mp hPD).2 hne
    rw [hH.mulVec_eigenvectorBasis r, dotProduct_smul, smul_eq_mul, star_trivial,
      hnorm, mul_one] at hq
    exact hq
  · intro r
    have h := hH.eigenvectorBasis.orthonormal.1 r
    rw [EuclideanSpace.norm_eq] at h
    have hsq : ∑ i : Fin d, ‖(hH.eigenvectorBasis r).ofLp i‖ ^ 2 = 1 := by
      have := congr_arg (· ^ 2) h
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at this
    simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
  · intro r s hrs
    have h : inner ℝ (hH.eigenvectorBasis r) (hH.eigenvectorBasis s) = 0 :=
      hH.eigenvectorBasis.orthonormal.2 hrs
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [dotProduct, star_trivial, mul_comm] using h
  · intro r
    exact hH.mulVec_eigenvectorBasis r

/-- Reduced adiabatic amplitude ODE (`odeds`, `main.tex:781-785`):
`ä_k = -n² ∑_l Q^m_{k l}(ν) a_l - μ n² ȧ_k`. -/
def IsAdiabaticODEMDSol {d : ℕ} (A : Fin d → Fin d → Fin d → Fin d → ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (mu : ℝ) (n : ℕ) (ν : Fin d → ℝ)
    (a : ℝ → Fin d → ℂ) : Prop :=
  ∀ t : ℝ, ∀ k : Fin d,
    deriv (fun s ↦ deriv (fun τ ↦ a τ k) s) t =
      -((n : ℂ) ^ 2) * (∑ l : Fin d, (modifiedAcousticTensor A M ν k l : ℂ) * a t l) -
      (mu : ℂ) * (n : ℂ) ^ 2 * deriv (fun τ ↦ a τ k) t

/-- Definitional unfolding lemma for `IsAdiabaticODEMDSol`. -/
theorem isAdiabaticODEMDSol_def {d : ℕ} (A : Fin d → Fin d → Fin d → Fin d → ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (mu : ℝ) (n : ℕ) (ν : Fin d → ℝ)
    (a : ℝ → Fin d → ℂ) :
    IsAdiabaticODEMDSol A M mu n ν a ↔
      ∀ t : ℝ, ∀ k : Fin d,
        deriv (fun s ↦ deriv (fun τ ↦ a τ k) s) t =
          -((n : ℂ) ^ 2) * (∑ l : Fin d, (modifiedAcousticTensor A M ν k l : ℂ) * a t l) -
          (mu : ℂ) * (n : ℂ) ^ 2 * deriv (fun τ ↦ a τ k) t := by rfl

/-- Selecting `b(t) = -∑_k (M ν)_k a_k(t)` (`eqb`) turns any solution of (`odeds`) into a solution
of the full adiabatic ODE (`oded` with `κ = 0`) (`main.tex:786-793`). -/
theorem isODEMDSol_zero_of_adiabaticODE {d : ℕ}
    {A : Fin d → Fin d → Fin d → Fin d → ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
    {mu : ℝ} {n : ℕ} {ν : Fin d → ℝ} {a : ℝ → Fin d → ℂ}
    (ha : IsAdiabaticODEMDSol A M mu n ν a)
    (ha1 : ∀ t k, DifferentiableAt ℝ (fun τ ↦ a τ k) t) :
    IsODEMDSol A M mu 0 n ν a
      (fun t ↦ -(∑ l : Fin d, ((M.mulVec ν l : ℝ) : ℂ) * a t l)) := by
  rw [isODEMDSol_def]
  intro t
  refine ⟨fun k ↦ ?_, ?_⟩
  · have hk := ha t k
    simp only [modifiedAcousticTensor_apply, Complex.ofReal_add, Complex.ofReal_mul, add_mul,
      Finset.sum_add_distrib] at hk
    have hMsum : ∑ l : Fin d, ((M.mulVec ν k : ℝ) : ℂ) * ((M.mulVec ν l : ℝ) : ℂ) * a t l =
        ((M.mulVec ν k : ℝ) : ℂ) * ∑ l : Fin d, ((M.mulVec ν l : ℝ) : ℂ) * a t l := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hk, hMsum]; ring
  · have hsum_d : HasDerivAt (fun τ ↦ ∑ l : Fin d, ((M.mulVec ν l : ℝ) : ℂ) * a τ l)
        (∑ l : Fin d, ((M.mulVec ν l : ℝ) : ℂ) * deriv (fun τ ↦ a τ l) t) t := by
      simpa using HasDerivAt.fun_sum (u := Finset.univ)
        (fun l _ ↦ (ha1 t l).hasDerivAt.const_mul ((M.mulVec ν l : ℝ) : ℂ))
    rw [hsum_d.fun_neg.deriv]; simp

/-- Eigenpair reduction (`exode3`, `main.tex:804-809`): for a unit eigenvector `ζ` of `Q^m(ν)` with
eigenvalue `σ`, `a_k(t) = α(t) ζ_k` solves (`odeds`) if and only if `α` solves the scalar
viscoelastic ODE `α̈ + μ n² α̇ + n² σ α = 0` (`IsViscoODE1DSol`). -/
theorem adiabatic_anform_iff_viscoODE1D {d : ℕ}
    {A : Fin d → Fin d → Fin d → Fin d → ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
    {mu sigma : ℝ} {n : ℕ} {ν ζ : Fin d → ℝ} {α : ℝ → ℂ}
    (hζ : dotProduct ζ ζ = 1)
    (heig : (modifiedAcousticTensor A M ν).mulVec ζ = sigma • ζ)
    (hα1 : ∀ t, DifferentiableAt ℝ α t)
    (hα2 : ∀ t, DifferentiableAt ℝ (deriv α) t) :
    IsAdiabaticODEMDSol A M mu n ν (fun t k ↦ α t * (ζ k : ℂ)) ↔
      IsViscoODE1DSol sigma mu n α := by
  have hd1 : ∀ t k, deriv (fun τ ↦ α τ * (ζ k : ℂ)) t = deriv α t * (ζ k : ℂ) := fun t k ↦
    ((hα1 t).hasDerivAt.mul_const (ζ k : ℂ)).deriv
  have hd2 : ∀ t k, deriv (fun s ↦ deriv (fun τ ↦ α τ * (ζ k : ℂ)) s) t =
      deriv (deriv α) t * (ζ k : ℂ) := fun t k ↦ by
    rw [show (fun s ↦ deriv (fun τ ↦ α τ * (ζ k : ℂ)) s) = fun s ↦ deriv α s * (ζ k : ℂ) from
      funext fun s ↦ hd1 s k]
    exact ((hα2 t).hasDerivAt.mul_const (ζ k : ℂ)).deriv
  have hQζ : ∀ k, ∑ l : Fin d, (modifiedAcousticTensor A M ν k l : ℂ) * (ζ l : ℂ) =
      (sigma : ℂ) * (ζ k : ℂ) := fun k ↦ by
    have hk := congr_fun heig k
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hk
    exact_mod_cast hk
  have hζ_sum : ∑ k : Fin d, (ζ k : ℂ) * (ζ k : ℂ) = 1 := by
    have : (∑ k : Fin d, ζ k * ζ k : ℝ) = 1 := hζ
    exact_mod_cast this
  rw [isViscoODE1DSol_def]
  constructor
  · intro h t
    have hsum : ∑ k : Fin d, (ζ k : ℂ) *
        deriv (fun s ↦ deriv (fun τ ↦ α τ * (ζ k : ℂ)) s) t =
        ∑ k : Fin d, (ζ k : ℂ) *
          (-((n : ℂ) ^ 2) * (∑ l : Fin d, (modifiedAcousticTensor A M ν k l : ℂ) *
              (α t * (ζ l : ℂ))) -
            (mu : ℂ) * (n : ℂ) ^ 2 * deriv (fun τ ↦ α τ * (ζ k : ℂ)) t) :=
      Finset.sum_congr rfl fun k _ ↦ congr_arg ((ζ k : ℂ) * ·) (h t k)
    have hlhs : ∑ k : Fin d, (ζ k : ℂ) *
        deriv (fun s ↦ deriv (fun τ ↦ α τ * (ζ k : ℂ)) s) t = deriv (deriv α) t := by
      simp_rw [hd2]
      have : ∑ k : Fin d, (ζ k : ℂ) * (deriv (deriv α) t * (ζ k : ℂ)) =
          deriv (deriv α) t * ∑ k : Fin d, (ζ k : ℂ) * (ζ k : ℂ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [this, hζ_sum, mul_one]
    have hrhs : ∑ k : Fin d, (ζ k : ℂ) *
        (-((n : ℂ) ^ 2) * (∑ l : Fin d, (modifiedAcousticTensor A M ν k l : ℂ) *
            (α t * (ζ l : ℂ))) -
          (mu : ℂ) * (n : ℂ) ^ 2 * deriv (fun τ ↦ α τ * (ζ k : ℂ)) t) =
        -((n : ℂ) ^ 2) * (sigma : ℂ) * α t - (mu : ℂ) * (n : ℂ) ^ 2 * deriv α t := by
      have hstep : ∀ k, (ζ k : ℂ) *
          (-((n : ℂ) ^ 2) * (∑ l : Fin d, (modifiedAcousticTensor A M ν k l : ℂ) *
              (α t * (ζ l : ℂ))) -
            (mu : ℂ) * (n : ℂ) ^ 2 * deriv (fun τ ↦ α τ * (ζ k : ℂ)) t) =
          (-((n : ℂ) ^ 2) * (sigma : ℂ) * α t - (mu : ℂ) * (n : ℂ) ^ 2 * deriv α t) *
            ((ζ k : ℂ) * (ζ k : ℂ)) := fun k ↦ by
        have hql : ∑ l : Fin d, (modifiedAcousticTensor A M ν k l : ℂ) * (α t * (ζ l : ℂ)) =
            α t * ((sigma : ℂ) * (ζ k : ℂ)) := by
          rw [← hQζ k, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by ring
        rw [hql, hd1]; ring
      simp_rw [hstep]; rw [← Finset.mul_sum, hζ_sum, mul_one]
    rw [hlhs, hrhs] at hsum; linear_combination hsum
  · intro h t k
    rw [hd2, hd1]
    have hql : ∑ l : Fin d, (modifiedAcousticTensor A M ν k l : ℂ) * (α t * (ζ l : ℂ)) =
        α t * ((sigma : ℂ) * (ζ k : ℂ)) := by
      rw [← hQζ k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hql]
    linear_combination (ζ k : ℂ) * (h t)

/-- Slowly decaying adiabatic displacement solution `u_n(t, x) = (1/n) e^{ρ_+(n) t + i n ν·x} ζ`
(`main.tex:815`). -/
noncomputable def adiabaticSolMD_U {d : ℕ} (sigma mu : ℝ) (n : ℕ) (ν ζ : Fin d → ℝ)
    (t : ℝ) (x : Fin d → ℝ) (k : Fin d) : ℂ :=
  viscoSol1D sigma mu n t (dotProduct ν x) * (ζ k : ℂ)

/-- Definitional evaluation lemma for `adiabaticSolMD_U`. -/
@[simp] theorem adiabaticSolMD_U_apply {d : ℕ} (sigma mu : ℝ) (n : ℕ) (ν ζ : Fin d → ℝ)
    (t : ℝ) (x : Fin d → ℝ) (k : Fin d) :
    adiabaticSolMD_U sigma mu n ν ζ t x k =
      viscoSol1D sigma mu n t (dotProduct ν x) * (ζ k : ℂ) := by rfl

/-- Slowly decaying adiabatic temperature solution
`θ_n(t, x) = i (ζ · M ν) e^{ρ_+(n) t + i n ν·x}` (`behtheta`, `main.tex:818-821`). -/
noncomputable def adiabaticSolMD_Theta {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (sigma mu : ℝ) (n : ℕ) (ν ζ : Fin d → ℝ) (t : ℝ) (x : Fin d → ℝ) : ℂ :=
  Complex.I * ((dotProduct ζ (M.mulVec ν) : ℝ) : ℂ) *
    Complex.exp ((viscoRootPlus sigma mu n : ℂ) * (t : ℂ)) * planeWave n ν x

/-- Definitional evaluation lemma for `adiabaticSolMD_Theta`. -/
@[simp] theorem adiabaticSolMD_Theta_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (sigma mu : ℝ) (n : ℕ) (ν ζ : Fin d → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    adiabaticSolMD_Theta M sigma mu n ν ζ t x =
      Complex.I * ((dotProduct ζ (M.mulVec ν) : ℝ) : ℂ) *
        Complex.exp ((viscoRootPlus sigma mu n : ℂ) * (t : ℂ)) * planeWave n ν x := by rfl

/-- Exact adiabatic solution theorem (`main.tex:812-822`): for any unit eigenpair `(σ, ζ)` of
`Q^m(ν)` (`|ν| = |ζ| = 1`), `(adiabaticSolMD_U, adiabaticSolMD_Theta)` solves (`linate`) whenever
`μ ≠ 0`, `n ≠ 0`, and `4 σ ≤ μ² n²`. -/
theorem adiabaticSolMD_solves {d : ℕ}
    {A : Fin d → Fin d → Fin d → Fin d → ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
    {sigma mu : ℝ} {n : ℕ} {ν ζ : Fin d → ℝ}
    (hmu : mu ≠ 0) (hn : n ≠ 0) (hdisc : 4 * sigma ≤ mu ^ 2 * (n : ℝ) ^ 2)
    (hν : dotProduct ν ν = 1) (hζ : dotProduct ζ ζ = 1)
    (heig : (modifiedAcousticTensor A M ν).mulVec ζ = sigma • ζ) :
    IsLinearAdiabaticMDSol A M mu (adiabaticSolMD_U sigma mu n ν ζ)
      (adiabaticSolMD_Theta M sigma mu n ν ζ) := by
  let ρ : ℝ := viscoRootPlus sigma mu n
  let α : ℝ → ℂ := fun τ : ℝ ↦ Complex.exp ((ρ : ℂ) * (τ : ℂ))
  have hα_d : ∀ t : ℝ, HasDerivAt α ((ρ : ℂ) * Complex.exp ((ρ : ℂ) * (t : ℂ))) t := fun t ↦ by
    simpa [α] using hasDerivAt_const_mul_cexp_md (1 : ℂ) (ρ : ℂ) t
  have hα' : deriv α = fun τ : ℝ ↦ (ρ : ℂ) * Complex.exp ((ρ : ℂ) * (τ : ℂ)) :=
    funext fun t ↦ (hα_d t).deriv
  have hα''_d : ∀ t : ℝ, HasDerivAt (deriv α)
      ((ρ : ℂ) * (ρ : ℂ) * Complex.exp ((ρ : ℂ) * (t : ℂ))) t := by
    rw [hα']; exact fun t ↦ hasDerivAt_const_mul_cexp_md (ρ : ℂ) (ρ : ℂ) t
  have hvisco : IsViscoODE1DSol sigma mu n α := by
    rw [isViscoODE1DSol_def]
    have hrootC : (ρ : ℂ) ^ 2 + (mu : ℂ) * (n : ℂ) ^ 2 * (ρ : ℂ) +
        (sigma : ℂ) * (n : ℂ) ^ 2 = 0 := by
      exact_mod_cast (viscoRoots_are_roots hmu hn hdisc).1
    intro t
    rw [(hα''_d t).deriv, (hα_d t).deriv]
    dsimp only [α]; linear_combination Complex.exp ((ρ : ℂ) * (t : ℂ)) * hrootC
  have hadia := (adiabatic_anform_iff_viscoODE1D hζ heig (fun t ↦ (hα_d t).differentiableAt)
    (fun t ↦ (hα''_d t).differentiableAt)).mpr hvisco
  have hode := isODEMDSol_zero_of_adiabaticODE hadia
    (fun t k ↦ (hα_d t).differentiableAt.mul_const (ζ k : ℂ))
  have hu_eq : adiabaticSolMD_U sigma mu n ν ζ = ansatzMD_U n ν (fun t k ↦ α t * (ζ k : ℂ)) := by
    ext t x k; simp only [adiabaticSolMD_U_apply, viscoSol1D_apply, ansatzU_apply,
      ansatzMD_U_apply, planeWave_apply, α, ρ]; ring
  have hθ_eq : adiabaticSolMD_Theta M sigma mu n ν ζ =
      ansatzMD_Theta n ν
        (fun t ↦ -(∑ l : Fin d, ((M.mulVec ν l : ℝ) : ℂ) * (α t * (ζ l : ℂ)))) := by
    ext t x
    simp only [adiabaticSolMD_Theta_apply, ansatzMD_Theta_apply, α, ρ]
    have hdot : ∑ l : Fin d, ((M.mulVec ν l : ℝ) : ℂ) *
        (Complex.exp ((ρ : ℂ) * (t : ℂ)) * (ζ l : ℂ)) =
        ((dotProduct ζ (M.mulVec ν) : ℝ) : ℂ) * Complex.exp ((ρ : ℂ) * (t : ℂ)) := by
      simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hdot]; ring
  rw [isLinearAdiabaticMDSol_def, hu_eq, hθ_eq]
  refine (ansatzMD_solves_lintved_iff_oded hn hν
    (fun t k ↦ (hα_d t).differentiableAt.mul_const (ζ k : ℂ))
    (fun t k ↦ by
      have : (fun s ↦ deriv (fun τ ↦ α τ * (ζ k : ℂ)) s) = fun s ↦ deriv α s * (ζ k : ℂ) :=
        funext fun s ↦ by rw [((hα_d s).mul_const (ζ k : ℂ)).deriv, (hα_d s).deriv]
      rw [this]; exact (hα''_d t).differentiableAt.mul_const (ζ k : ℂ))
    (fun t ↦ (DifferentiableAt.fun_sum fun l _ ↦
      ((hα_d t).differentiableAt.mul_const (ζ l : ℂ)).const_mul _).neg)).mpr hode

/-- Asymptotics of the adiabatic oscillating solution (`behtheta`, `main.tex:815-830`):
`(u_n, ∂_t u_n)` decay to `0`, while `θ_n`, `∇ u_n`, and `∇(∂_t u_n)` sustain leading-order
oscillations of order `O(1)` (`θ_n ~ i (ζ · M ν) e^{i n ν·x - (σ/μ) t}`, contrasting with `κ > 0`
where `θ_n → 0` and oscillations first appear in `Δ θ_n`). -/
theorem adiabaticSolMD_asymptotics {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    {sigma mu : ℝ} (hmu : 0 < mu) (ν ζ : Fin d → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    ((∀ k : Fin d, Tendsto (fun n ↦ adiabaticSolMD_U sigma mu n ν ζ t x k) atTop (𝓝 0)) ∧
     (∀ k : Fin d, Tendsto (fun n ↦ deriv (fun τ ↦ adiabaticSolMD_U sigma mu n ν ζ τ x k) t)
       atTop (𝓝 0))) ∧
    ((fun n ↦ adiabaticSolMD_Theta M sigma mu n ν ζ t x -
        Complex.I * ((dotProduct ζ (M.mulVec ν) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (n : ℂ) * ((dotProduct ν x : ℝ) : ℂ) -
            ((sigma / mu : ℝ) : ℂ) * t))
      =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) ∧
     (∀ k α : Fin d,
      (fun n ↦ gradVecC (adiabaticSolMD_U sigma mu n ν ζ t) x k α -
          Complex.I * ((ζ k : ℂ) * (ν α : ℂ)) *
            Complex.exp (Complex.I * (n : ℂ) * ((dotProduct ν x : ℝ) : ℂ) -
              ((sigma / mu : ℝ) : ℂ) * t))
        =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2)) ∧
     (∀ k α : Fin d,
      (fun n ↦ gradVecC (fun y j ↦ deriv (fun τ ↦ adiabaticSolMD_U sigma mu n ν ζ τ y j) t) x k α -
          Complex.I * ((-sigma / mu : ℝ) : ℂ) * ((ζ k : ℂ) * (ν α : ℂ)) *
            Complex.exp (Complex.I * (n : ℂ) * ((dotProduct ν x : ℝ) : ℂ) -
              ((sigma / mu : ℝ) : ℂ) * t))
        =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2))) := by
  have h1D := viscoSol1D_asymptotics (lam := sigma) hmu t (dotProduct ν x)
  let cV : ℕ → ℂ := fun n ↦
    (n : ℂ)⁻¹ * Complex.exp ((viscoRootPlus sigma mu n : ℂ) * (t : ℂ))
  have hv1d_x : ∀ n : ℕ, deriv (viscoSol1D sigma mu n t) (dotProduct ν x) =
      cV n * (Complex.I * (n : ℂ)) * planeWave n ν x := fun n ↦ by
    have hfun : viscoSol1D sigma mu n t =
        fun s : ℝ ↦ cV n * Complex.exp (Complex.I * (n : ℂ) * (s : ℂ)) := by
      ext s; simp only [viscoSol1D_apply, ansatzU_apply, cV]
    rw [hfun, (hasDerivAt_const_mul_cexp_md (cV n) (Complex.I * (n : ℂ)) (dotProduct ν x)).deriv,
      planeWave_apply]
  have hdiff_ut : ∀ (n : ℕ) (s : ℝ),
      DifferentiableAt ℝ (fun τ : ℝ ↦ viscoSol1D sigma mu n τ s) t := fun n s ↦ by
    have : (fun τ : ℝ ↦ viscoSol1D sigma mu n τ s) =
        fun τ : ℝ ↦ ((n : ℂ)⁻¹ * Complex.exp (Complex.I * (n : ℂ) * (s : ℂ))) *
          Complex.exp ((viscoRootPlus sigma mu n : ℂ) * (τ : ℂ)) := by
      ext τ; simp only [viscoSol1D_apply, ansatzU_apply]; ring
    rw [this]; exact (hasDerivAt_const_mul_cexp_md _ _ t).differentiableAt
  have hut_formula : ∀ (n : ℕ) (s : ℝ),
      deriv (fun τ : ℝ ↦ viscoSol1D sigma mu n τ s) t =
        (cV n * (viscoRootPlus sigma mu n : ℂ)) *
          Complex.exp (Complex.I * (n : ℂ) * (s : ℂ)) := fun n s ↦ by
    have : (fun τ : ℝ ↦ viscoSol1D sigma mu n τ s) =
        fun τ : ℝ ↦ ((n : ℂ)⁻¹ * Complex.exp (Complex.I * (n : ℂ) * (s : ℂ))) *
          Complex.exp ((viscoRootPlus sigma mu n : ℂ) * (τ : ℂ)) := by
      ext τ; simp only [viscoSol1D_apply, ansatzU_apply]; ring
    rw [this, (hasDerivAt_const_mul_cexp_md _ _ t).deriv]; simp only [cV]; ring
  have hvt1d_x : ∀ n : ℕ,
      deriv (fun y : ℝ ↦ deriv (fun τ : ℝ ↦ viscoSol1D sigma mu n τ y) t) (dotProduct ν x) =
      (cV n * (viscoRootPlus sigma mu n : ℂ)) * (Complex.I * (n : ℂ)) *
        planeWave n ν x := fun n ↦ by
    simp_rw [hut_formula]
    rw [(hasDerivAt_const_mul_cexp_md _ (Complex.I * (n : ℂ)) (dotProduct ν x)).deriv,
      planeWave_apply]
  have hdu_1d : ∀ n : ℕ, n ≠ 0 →
      deriv (viscoSol1D sigma mu n t) (dotProduct ν x) =
        Complex.I * Complex.exp ((viscoRootPlus sigma mu n : ℂ) * (t : ℂ)) *
          planeWave n ν x := fun n hn ↦ by
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [hv1d_x n]; simp only [cV]; field_simp [hnC]
  refine ⟨⟨fun k ↦ ?_, fun k ↦ ?_⟩, ⟨?_, fun k α ↦ ?_, fun k α ↦ ?_⟩⟩
  · simpa [adiabaticSolMD_U_apply] using h1D.1.1.mul_const (ζ k : ℂ)
  · have hdt : ∀ n, deriv (fun τ : ℝ ↦ adiabaticSolMD_U sigma mu n ν ζ τ x k) t =
        deriv (fun τ : ℝ ↦ viscoSol1D sigma mu n τ (dotProduct ν x)) t * (ζ k : ℂ) := fun n ↦
      ((hdiff_ut n (dotProduct ν x)).hasDerivAt.mul_const (ζ k : ℂ)).deriv
    simp_rw [hdt]; simpa using h1D.1.2.mul_const (ζ k : ℂ)
  · refine (h1D.2.1.const_mul_left ((dotProduct ζ (M.mulVec ν) : ℝ) : ℂ)).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hdu_1d n (by omega), adiabaticSolMD_Theta_apply]; ring
  · have hgrad : ∀ n, gradVecC (adiabaticSolMD_U sigma mu n ν ζ t) x k α =
        deriv (viscoSol1D sigma mu n t) (dotProduct ν x) * ((ζ k : ℂ) * (ν α : ℂ)) := fun n ↦ by
      simp only [gradVecC_apply]
      have hfun : (fun y ↦ adiabaticSolMD_U sigma mu n ν ζ t y k) =
          fun y ↦ (cV n * (ζ k : ℂ)) * planeWave n ν y := by
        ext y; simp only [adiabaticSolMD_U_apply, viscoSol1D_apply, ansatzU_apply, planeWave_apply,
          cV]; ring
      rw [hfun, partialDerivC_const_mul_planeWave, hv1d_x n]; ring
    refine (h1D.2.1.const_mul_left ((ζ k : ℂ) * (ν α : ℂ))).congr'
      (Eventually.of_forall fun n ↦ by dsimp only; rw [hgrad n]; ring) EventuallyEq.rfl
  · have hgrad : ∀ n,
        gradVecC (fun y j ↦ deriv (fun τ : ℝ ↦ adiabaticSolMD_U sigma mu n ν ζ τ y j) t) x k α =
        deriv (fun y : ℝ ↦ deriv (fun τ : ℝ ↦ viscoSol1D sigma mu n τ y) t) (dotProduct ν x) *
          ((ζ k : ℂ) * (ν α : ℂ)) := fun n ↦ by
      simp only [gradVecC_apply]
      have hfun : (fun y ↦ deriv (fun τ : ℝ ↦ adiabaticSolMD_U sigma mu n ν ζ τ y k) t) =
          fun y ↦ (cV n * (viscoRootPlus sigma mu n : ℂ) * (ζ k : ℂ)) * planeWave n ν y := by
        ext y
        have hdt := ((hdiff_ut n (dotProduct ν y)).hasDerivAt.mul_const (ζ k : ℂ)).deriv
        change deriv (fun τ : ℝ ↦ viscoSol1D sigma mu n τ (dotProduct ν y) * (ζ k : ℂ)) t = _
        rw [hdt, hut_formula, planeWave_apply]; ring
      rw [hfun, partialDerivC_const_mul_planeWave, hvt1d_x n]; ring
    refine (h1D.2.2.const_mul_left ((ζ k : ℂ) * (ν α : ℂ))).congr'
      (Eventually.of_forall fun n ↦ by dsimp only; rw [hgrad n]; ring) EventuallyEq.rfl

/-! ### 6. Remark 2.1: 1-D Adiabatic Linear Thermoviscoelasticity (`lintvead2`) -/

/-- Exact 1-d adiabatic displacement `u_n(t, x)` (`lintvead2`, Remark 2.1) with effective modulus
`σ = λ + m²`. -/
noncomputable def adiabatic1D_U (lam m mu : ℝ) (n : ℕ) (t x : ℝ) : ℂ :=
  viscoSol1D (lam + m ^ 2) mu n t x

/-- Definitional evaluation lemma for `adiabatic1D_U`. -/
@[simp] theorem adiabatic1D_U_apply (lam m mu : ℝ) (n : ℕ) (t x : ℝ) :
    adiabatic1D_U lam m mu n t x = viscoSol1D (lam + m ^ 2) mu n t x := by rfl

/-- Exact 1-d adiabatic temperature `θ_n(t, x) = i m exp(i n x + ρ_+(n) t)` (`lintvead2`). -/
noncomputable def adiabatic1D_Theta (lam m mu : ℝ) (n : ℕ) (t x : ℝ) : ℂ :=
  Complex.I * (m : ℂ) * Complex.exp ((viscoRootPlus (lam + m ^ 2) mu n : ℂ) * (t : ℂ)) *
    Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))

/-- Definitional evaluation lemma for `adiabatic1D_Theta`. -/
@[simp] theorem adiabatic1D_Theta_apply (lam m mu : ℝ) (n : ℕ) (t x : ℝ) :
    adiabatic1D_Theta lam m mu n t x =
      Complex.I * (m : ℂ) * Complex.exp ((viscoRootPlus (lam + m ^ 2) mu n : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) := by rfl

/-- **Remark 2.1 (`lintvead2`, `main.tex:549-563`)**: For `μ ≠ 0`, `n ≠ 0`, and
`4(λ + m²) ≤ μ² n²`, `(w_n, v_n, θ_n) = (∂_x u_n, ∂_t u_n, θ_n)` is an exact solution of the 1-d
adiabatic linear thermoviscoelasticity system (`lintvead2`, i.e. `κ = 0`). -/
theorem remark2_1_adiabatic1D_solves {lam m mu : ℝ} {n : ℕ}
    (hmu : mu ≠ 0) (hn : n ≠ 0) (hdisc : 4 * (lam + m ^ 2) ≤ mu ^ 2 * (n : ℝ) ^ 2) :
    IsLinearThermoVisco1DFirstOrderSol lam m mu 0
      (fun t x ↦ deriv (adiabatic1D_U lam m mu n t) x)
      (fun t x ↦ deriv (fun τ ↦ adiabatic1D_U lam m mu n τ x) t)
      (adiabatic1D_Theta lam m mu n) := by
  rw [isLinearThermoVisco1DFirstOrderSol_def]
  let σ : ℝ := lam + m ^ 2
  let ρ : ℝ := viscoRootPlus σ mu n
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hrootC : (ρ : ℂ) ^ 2 + (mu : ℂ) * (n : ℂ) ^ 2 * (ρ : ℂ) + (σ : ℂ) * (n : ℂ) ^ 2 = 0 := by
    exact_mod_cast (viscoRoots_are_roots hmu hn hdisc).1
  have hw : ∀ t x, deriv (adiabatic1D_U lam m mu n t) x =
      Complex.I * Complex.exp ((ρ : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) := fun t x ↦ by
    have : adiabatic1D_U lam m mu n t = fun y : ℝ ↦
        ((n : ℂ)⁻¹ * Complex.exp ((ρ : ℂ) * (t : ℂ))) *
          Complex.exp (Complex.I * (n : ℂ) * (y : ℂ)) := by
      ext y; simp only [adiabatic1D_U_apply, viscoSol1D_apply, ansatzU_apply, ρ, σ]
    rw [this, (hasDerivAt_const_mul_cexp_md _ (Complex.I * (n : ℂ)) x).deriv]
    field_simp [hnC]
  have hv : ∀ t x, deriv (fun τ ↦ adiabatic1D_U lam m mu n τ x) t =
      ((n : ℂ)⁻¹ * (ρ : ℂ)) * Complex.exp ((ρ : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) := fun t x ↦ by
    have : (fun τ ↦ adiabatic1D_U lam m mu n τ x) = fun τ : ℝ ↦
        ((n : ℂ)⁻¹ * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) *
          Complex.exp ((ρ : ℂ) * (τ : ℂ)) := by
      ext τ; simp only [adiabatic1D_U_apply, viscoSol1D_apply, ansatzU_apply, ρ, σ]; ring
    rw [this, (hasDerivAt_const_mul_cexp_md _ (ρ : ℂ) t).deriv]; ring
  have hvx : ∀ t x, deriv (fun y ↦ deriv (fun τ ↦ adiabatic1D_U lam m mu n τ y) t) x =
      Complex.I * (ρ : ℂ) * Complex.exp ((ρ : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) := fun t x ↦ by
    simp_rw [hv]
    rw [(hasDerivAt_const_mul_cexp_md _ (Complex.I * (n : ℂ)) x).deriv]
    field_simp [hnC]
  have hvxx : ∀ t x, deriv (fun y ↦ deriv (fun z ↦ deriv (fun τ ↦
      adiabatic1D_U lam m mu n τ z) t) y) x =
      -((n : ℂ) * (ρ : ℂ)) * Complex.exp ((ρ : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) := fun t x ↦ by
    simp_rw [hvx]
    rw [(hasDerivAt_const_mul_cexp_md _ (Complex.I * (n : ℂ)) x).deriv]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (n : ℂ) * (ρ : ℂ) * Complex.exp ((ρ : ℂ) * (t : ℂ)) *
      Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) * hI
  have hwx : ∀ t x, deriv (fun y ↦ deriv (adiabatic1D_U lam m mu n t) y) x =
      -(n : ℂ) * Complex.exp ((ρ : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) := fun t x ↦ by
    simp_rw [hw]
    rw [(hasDerivAt_const_mul_cexp_md _ (Complex.I * (n : ℂ)) x).deriv]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (n : ℂ) * Complex.exp ((ρ : ℂ) * (t : ℂ)) *
      Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) * hI
  have hθx : ∀ t x, deriv (adiabatic1D_Theta lam m mu n t) x =
      -((m : ℂ) * (n : ℂ)) * Complex.exp ((ρ : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) := fun t x ↦ by
    have : adiabatic1D_Theta lam m mu n t = fun y : ℝ ↦
        (Complex.I * (m : ℂ) * Complex.exp ((ρ : ℂ) * (t : ℂ))) *
          Complex.exp (Complex.I * (n : ℂ) * (y : ℂ)) := by
      ext y; simp only [adiabatic1D_Theta_apply, ρ, σ]
    rw [this, (hasDerivAt_const_mul_cexp_md _ (Complex.I * (n : ℂ)) x).deriv]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (m : ℂ) * (n : ℂ) * Complex.exp ((ρ : ℂ) * (t : ℂ)) *
      Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) * hI
  intro t x
  refine ⟨?_, ?_, ?_⟩
  · have : (fun τ ↦ deriv (adiabatic1D_U lam m mu n τ) x) = fun τ : ℝ ↦
        (Complex.I * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) *
          Complex.exp ((ρ : ℂ) * (τ : ℂ)) := funext fun τ ↦ by rw [hw]; ring
    rw [this, (hasDerivAt_const_mul_cexp_md _ (ρ : ℂ) t).deriv, hvx]; ring
  · have hvt : deriv (fun τ ↦ deriv (fun τ' ↦ adiabatic1D_U lam m mu n τ' x) τ) t =
        ((n : ℂ)⁻¹ * (ρ : ℂ) ^ 2) * Complex.exp ((ρ : ℂ) * (t : ℂ)) *
          Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) := by
      have : (fun τ ↦ deriv (fun τ' ↦ adiabatic1D_U lam m mu n τ' x) τ) = fun τ : ℝ ↦
          (((n : ℂ)⁻¹ * (ρ : ℂ)) * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) *
            Complex.exp ((ρ : ℂ) * (τ : ℂ)) := funext fun τ ↦ by rw [hv]; ring
      rw [this, (hasDerivAt_const_mul_cexp_md _ (ρ : ℂ) t).deriv]; ring
    rw [hvt, hwx, hθx, hvxx]
    have hσC : (σ : ℂ) = (lam : ℂ) + (m : ℂ) ^ 2 := by simp [σ]
    rw [hσC] at hrootC
    apply sub_eq_zero.mp
    have hfac : ((n : ℂ)⁻¹ * (ρ : ℂ) ^ 2) * Complex.exp ((ρ : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) -
        ((lam : ℂ) * (-(n : ℂ) * Complex.exp ((ρ : ℂ) * (t : ℂ)) *
          Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) +
        (m : ℂ) * (-((m : ℂ) * (n : ℂ)) * Complex.exp ((ρ : ℂ) * (t : ℂ)) *
          Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) +
        (mu : ℂ) * (-((n : ℂ) * (ρ : ℂ)) * Complex.exp ((ρ : ℂ) * (t : ℂ)) *
          Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)))) =
        (n : ℂ)⁻¹ * Complex.exp ((ρ : ℂ) * (t : ℂ)) *
          Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) *
          ((ρ : ℂ) ^ 2 + (mu : ℂ) * (n : ℂ) ^ 2 * (ρ : ℂ) +
            ((lam : ℂ) + (m : ℂ) ^ 2) * (n : ℂ) ^ 2) := by
      field_simp [hnC]; ring
    rw [hfac, hrootC, mul_zero]
  · have hθt : deriv (fun τ ↦ adiabatic1D_Theta lam m mu n τ x) t =
        Complex.I * (m : ℂ) * (ρ : ℂ) * Complex.exp ((ρ : ℂ) * (t : ℂ)) *
          Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) := by
      have : (fun τ ↦ adiabatic1D_Theta lam m mu n τ x) = fun τ : ℝ ↦
          (Complex.I * (m : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) *
            Complex.exp ((ρ : ℂ) * (τ : ℂ)) := funext fun τ ↦ by
        simp only [adiabatic1D_Theta_apply, ρ, σ]; ring
      rw [this, (hasDerivAt_const_mul_cexp_md _ (ρ : ℂ) t).deriv]; ring
    rw [hθt, hvx]; simp only [Complex.ofReal_zero, zero_mul, add_zero]; ring

/-- **Remark 2.1 asymptotics (`main.tex:560-563`)**: For 1-d adiabatic thermoviscoelasticity
(`κ = 0`), oscillations appear to leading order in the vector `(w_n, ∂_x v_n, θ_n)` (with `θ_n`
itself oscillating at `O(1)` rather than `θ_n → 0` as in the `κ > 0` case). -/
theorem remark2_1_adiabatic1D_asymptotics {lam m mu : ℝ} (hmu : 0 < mu) (t x : ℝ) :
    ((fun n ↦ deriv (adiabatic1D_U lam m mu n t) x -
        Complex.I * Complex.exp (Complex.I * (n : ℂ) * x -
          (((lam + m ^ 2) / mu : ℝ) : ℂ) * t))
      =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2)) ∧
    ((fun n ↦ deriv (fun y ↦ deriv (fun τ ↦ adiabatic1D_U lam m mu n τ y) t) x -
        Complex.I * ((-(lam + m ^ 2) / mu : ℝ) : ℂ) *
          Complex.exp (Complex.I * (n : ℂ) * x -
            (((lam + m ^ 2) / mu : ℝ) : ℂ) * t))
      =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2)) ∧
    ((fun n ↦ adiabatic1D_Theta lam m mu n t x -
        Complex.I * (m : ℂ) * Complex.exp (Complex.I * (n : ℂ) * x -
          (((lam + m ^ 2) / mu : ℝ) : ℂ) * t))
      =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2)) := by
  have h1D := viscoSol1D_asymptotics (lam := lam + m ^ 2) hmu t x
  refine ⟨h1D.2.1, h1D.2.2, ?_⟩
  refine (h1D.2.1.const_mul_left (m : ℂ)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw : deriv (viscoSol1D (lam + m ^ 2) mu n t) x =
      Complex.I * Complex.exp ((viscoRootPlus (lam + m ^ 2) mu n : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) := by
    have : viscoSol1D (lam + m ^ 2) mu n t = fun y : ℝ ↦
        ((n : ℂ)⁻¹ * Complex.exp ((viscoRootPlus (lam + m ^ 2) mu n : ℂ) * (t : ℂ))) *
          Complex.exp (Complex.I * (n : ℂ) * (y : ℂ)) := by
      ext y; simp only [viscoSol1D_apply, ansatzU_apply]
    rw [this, (hasDerivAt_const_mul_cexp_md _ (Complex.I * (n : ℂ)) x).deriv]
    field_simp [hnC]
  rw [hw, adiabatic1D_Theta_apply]; ring

end Papers.arxiv_2404_18457

end
