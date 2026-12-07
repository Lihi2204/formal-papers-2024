module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Taha Sant'Ana, Hui Liu, "Two-spinon
   effects on the thermal Tonks-Girardeau gas", arXiv:2410.20929 (v4),
   https://arxiv.org/abs/2410.20929, DOI: https://doi.org/10.1088/1402-4896/ae24c1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Lieb–Liniger Bethe Ansatz and Tonks–Girardeau Thermal Equilibrium

This module formalizes Section 2 (`main.tex:110–205`, `arXiv:2410.20929v4`), covering the
repulsive Lieb–Liniger Bose gas and its infinite-coupling Tonks–Girardeau thermal equilibrium limit:

- Two-body scattering phase shift $\theta(\lambda) = \arctan(\lambda / \gamma)$ and scattering
  kernel $K(\lambda - \mu) = \partial_\lambda (2\theta(\lambda - \mu)) =
  2\gamma / ((\lambda - \mu)^2 + \gamma^2)$ (`main.tex:139, 158, 263`).
- Equivalence between the logarithmic Bethe ansatz equations with half-integer quantum numbers
  (including the zero-temperature Fermi sea $\mathcal{I}_j = j - (N + 1)/2$) and the exponential
  Bethe ansatz equations (`main.tex:134–146`).
- Combinatorial partition-function identities relating symmetric sums over injective $N$-tuples to
  sums over strictly increasing $N$-tuples and gap-index tuples $n_{j+1,j} = n_{j+1} - n_j \ge 1$
  (`main.tex:167–173`).
- Thermodynamic Bethe ansatz (TBA) root-hole density relation, Yang–Yang integral equation,
  existence and uniform $\gamma \to \infty$ convergence of $\gamma$-dependent Yang–Yang and TBA
  solutions, total particle density, thermodynamic entropy, and zero-temperature
  ($\beta \to \infty$) Fermi–Dirac limits (`main.tex:152–204`).

All declarations are proved using standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_20929

open Filter Topology
open scoped BigOperators Nat

/-! ### Scattering Phase Shift and Differential Kernel -/

/-- The two-body scattering phase shift $\theta(\lambda) = \arctan(\lambda / \gamma)$ of the
one-dimensional Lieb–Liniger model with coupling constant $\gamma$. -/
noncomputable def scatteringPhase (γ lam : ℝ) : ℝ :=
  Real.arctan (lam / γ)

/-- Unapplied defining equation for `scatteringPhase`. -/
theorem scatteringPhase_def :
    scatteringPhase = fun γ lam ↦ Real.arctan (lam / γ) := by
  ext γ lam
  simp [scatteringPhase]

/-- Evaluation of `scatteringPhase`. -/
@[simp]
theorem scatteringPhase_apply (γ lam : ℝ) :
    scatteringPhase γ lam = Real.arctan (lam / γ) := by
  simp [scatteringPhase]

/-- Totalized algebraic value of `scatteringPhase` at $\gamma = 0$ (free-boson coupling via
totalized division $\lambda / 0 = 0$; distinct from the $\gamma \to 0^+$ limit
$\pm\frac{\pi}{2}\mathrm{sgn}(\lambda)$ and the $\gamma \to +\infty$ Tonks–Girardeau
limit). -/
theorem scatteringPhase_zero_left (lam : ℝ) :
    scatteringPhase 0 lam = 0 := by
  simp [scatteringPhase]

/-- At vanishing rapidity difference $\lambda = 0$, the scattering phase shift vanishes. -/
theorem scatteringPhase_zero_right (γ : ℝ) :
    scatteringPhase γ 0 = 0 := by
  simp [scatteringPhase]

/-- Odd parity of the scattering phase shift in the rapidity variable. -/
theorem scatteringPhase_neg (γ lam : ℝ) :
    scatteringPhase γ (-lam) = -scatteringPhase γ lam := by
  simp [scatteringPhase, neg_div]

/-- The Lieb–Liniger differential scattering kernel
$K(\lambda) = \partial_\lambda (2\theta(\lambda)) = 2\gamma / (\lambda^2 + \gamma^2)$. -/
noncomputable def scatteringKernel (γ lam : ℝ) : ℝ :=
  2 * γ / (lam ^ 2 + γ ^ 2)

/-- Unapplied defining equation for `scatteringKernel`. -/
theorem scatteringKernel_def :
    scatteringKernel = fun γ lam ↦ 2 * γ / (lam ^ 2 + γ ^ 2) := by
  ext γ lam
  simp [scatteringKernel]

/-- Evaluation of `scatteringKernel`. -/
@[simp]
theorem scatteringKernel_apply (γ lam : ℝ) :
    scatteringKernel γ lam = 2 * γ / (lam ^ 2 + γ ^ 2) := by
  simp [scatteringKernel]

/-- Algebraic free-boson value of `scatteringKernel` at $\gamma = 0$: $2 \cdot 0 / (\lambda^2 +
0^2) = 0$ (totalized at $\lambda = 0$; distinct from the $\gamma \to +\infty$ Tonks–Girardeau
limit where $K_\gamma(\lambda) \to 0$ pointwise). -/
theorem scatteringKernel_zero_left (lam : ℝ) :
    scatteringKernel 0 lam = 0 := by
  simp [scatteringKernel]

/-- Nonnegativity of the Lieb–Liniger scattering kernel in the repulsive regime $\gamma \ge 0$. -/
theorem scatteringKernel_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (lam : ℝ) :
    0 ≤ scatteringKernel γ lam := by
  rw [scatteringKernel_apply]
  exact div_nonneg (mul_nonneg (by norm_num) hγ) (add_nonneg (sq_nonneg lam) (sq_nonneg γ))

/-- Even parity of the Lieb–Liniger scattering kernel in the rapidity difference. -/
theorem scatteringKernel_even (γ lam : ℝ) :
    scatteringKernel γ (-lam) = scatteringKernel γ lam := by
  simp [scatteringKernel]

/-- For $\gamma \ne 0$, the derivative of $2\,\theta(\lambda) = 2\arctan(\lambda / \gamma)$ with
respect to $\lambda$ equals the scattering kernel $K(\lambda) = 2\gamma / (\lambda^2 + \gamma^2)$.
-/
theorem hasDerivAt_two_mul_scatteringPhase {γ : ℝ} (hγ : γ ≠ 0) (lam : ℝ) :
    HasDerivAt (fun x ↦ 2 * scatteringPhase γ x) (scatteringKernel γ lam) lam := by
  have hatan : HasDerivAt (fun x : ℝ ↦ Real.arctan (x / γ))
      ((1 + (lam / γ) ^ 2)⁻¹ * (1 / γ)) lam := by
    simpa using ((hasDerivAt_id lam).div_const γ).arctan
  have hmul : HasDerivAt (fun x ↦ 2 * scatteringPhase γ x)
      (2 * ((1 + (lam / γ) ^ 2)⁻¹ * (1 / γ))) lam := by
    simpa [scatteringPhase] using hatan.const_mul (2 : ℝ)
  have hval : 2 * ((1 + (lam / γ) ^ 2)⁻¹ * (1 / γ)) = scatteringKernel γ lam := by
    rw [scatteringKernel_apply]
    have hdenom : lam ^ 2 + γ ^ 2 ≠ 0 := by
      intro h0
      have hγ2_le : γ ^ 2 ≤ 0 := by linarith [sq_nonneg lam]
      have hγ2 : γ ^ 2 = 0 := le_antisymm hγ2_le (sq_nonneg γ)
      exact hγ (sq_eq_zero_iff.mp hγ2)
    have h1 : 1 + (lam / γ) ^ 2 ≠ 0 := by positivity
    field_simp [hγ, hdenom, h1]
    ring
  exact hval ▸ hmul

/-! ### Fermi Sea Quantum Numbers and Bethe Ansatz Equations -/

/-- Zero-temperature Fermi sea quantum numbers $\mathcal{I}_j = j - (N + 1)/2$ for
$j \in \{1, \dots, N\}$, indexed by `j : Fin N` via $j \mapsto j.\mathrm{val} + 1$. -/
noncomputable def fermiSeaQuantumNumber (N : ℕ) (j : Fin N) : ℝ :=
  (j.1 + 1 : ℝ) - (N + 1 : ℝ) / 2

/-- Unapplied defining equation for `fermiSeaQuantumNumber`. -/
theorem fermiSeaQuantumNumber_def :
    fermiSeaQuantumNumber = fun (N : ℕ) (j : Fin N) ↦ (j.1 + 1 : ℝ) - (N + 1 : ℝ) / 2 := by
  ext N j
  simp [fermiSeaQuantumNumber]

/-- Evaluation of `fermiSeaQuantumNumber`. -/
@[simp]
theorem fermiSeaQuantumNumber_apply (N : ℕ) (j : Fin N) :
    fermiSeaQuantumNumber N j = (j.1 + 1 : ℝ) - (N + 1 : ℝ) / 2 := by
  simp [fermiSeaQuantumNumber]

/-- Reflection antisymmetry $\mathcal{I}_{N + 1 - j} = -\mathcal{I}_j$ of the Fermi sea quantum
numbers. -/
theorem fermiSeaQuantumNumber_rev (N : ℕ) (j : Fin N) :
    fermiSeaQuantumNumber N j.rev = -fermiSeaQuantumNumber N j := by
  simp only [fermiSeaQuantumNumber_apply, Fin.val_rev]
  have hcast : ((N - (j.1 + 1) : ℕ) : ℝ) = (N : ℝ) - ((j.1 : ℝ) + 1) := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt j.isLt), Nat.cast_succ]
  rw [hcast]
  ring

/-- Twice a Fermi sea quantum number is an integer of the same parity as $N - 1$. -/
theorem two_mul_fermiSeaQuantumNumber_eq_int (N : ℕ) (j : Fin N) :
    2 * fermiSeaQuantumNumber N j = ((2 * (j.1 : ℤ) + 1 - (N : ℤ) : ℤ) : ℝ) := by
  simp only [fermiSeaQuantumNumber_apply]
  push_cast
  ring

/-- Every Fermi sea quantum number has the shifted-integer form $k - (N - 1)/2$ with
$k = j.\mathrm{val} \in \mathbb{Z}$. -/
theorem fermiSeaQuantumNumber_eq_sub_half (N : ℕ) (j : Fin N) :
    fermiSeaQuantumNumber N j = ((j.1 : ℤ) : ℝ) - (N - 1 : ℝ) / 2 := by
  simp only [fermiSeaQuantumNumber_apply]
  push_cast
  ring

/-- Logarithmic form of the Lieb–Liniger Bethe ansatz equations on a ring of circumference $L$:
$$
  \lambda_j + \frac{2}{L} \sum_{\ell = 1}^N
    \arctan\!\left(\frac{\lambda_j - \lambda_\ell}{\gamma}\right)
  = \frac{2\pi}{L}\mathcal{I}_j, \qquad j = 1, \dots, N.
$$ -/
def satisfiesLogBetheEquations (L γ : ℝ) {N : ℕ} (lam : Fin N → ℝ) (I : Fin N → ℝ) : Prop :=
  ∀ j : Fin N,
    lam j + (2 / L) * ∑ l : Fin N, Real.arctan ((lam j - lam l) / γ) = (2 * Real.pi / L) * I j

/-- Unapplied defining equation for `satisfiesLogBetheEquations`. -/
theorem satisfiesLogBetheEquations_def :
    @satisfiesLogBetheEquations =
      fun (L γ : ℝ) {N : ℕ} (lam I : Fin N → ℝ) ↦ ∀ j : Fin N,
        lam j + (2 / L) * ∑ l : Fin N, Real.arctan ((lam j - lam l) / γ) =
          (2 * Real.pi / L) * I j := by
  ext L γ N lam I
  simp [satisfiesLogBetheEquations]

/-- Characterization of `satisfiesLogBetheEquations`. -/
@[simp]
theorem satisfiesLogBetheEquations_iff (L γ : ℝ) {N : ℕ} (lam : Fin N → ℝ) (I : Fin N → ℝ) :
    satisfiesLogBetheEquations L γ lam I ↔
      ∀ j : Fin N,
        lam j + (2 / L) * ∑ l : Fin N, Real.arctan ((lam j - lam l) / γ) =
          (2 * Real.pi / L) * I j := by
  simp [satisfiesLogBetheEquations]

/-- Exponential form of the Lieb–Liniger Bethe ansatz equations on a ring of circumference $L$:
$$
  e^{i \lambda_j L} = \prod_{\ell \ne j} \frac{\lambda_j - \lambda_\ell + i\gamma}
  {\lambda_j - \lambda_\ell - i\gamma}, \qquad j = 1, \dots, N.
$$ -/
def satisfiesExpBetheEquations (L γ : ℝ) {N : ℕ} (lam : Fin N → ℝ) : Prop :=
  ∀ j : Fin N,
    Complex.exp (Complex.I * (lam j : ℂ) * (L : ℂ)) =
      ∏ l ∈ Finset.univ.erase j,
        (((lam j - lam l : ℝ) + Complex.I * (γ : ℂ)) /
          ((lam j - lam l : ℝ) - Complex.I * (γ : ℂ)))

/-- Unapplied defining equation for `satisfiesExpBetheEquations`. -/
theorem satisfiesExpBetheEquations_def :
    @satisfiesExpBetheEquations =
      fun (L γ : ℝ) {N : ℕ} (lam : Fin N → ℝ) ↦ ∀ j : Fin N,
        Complex.exp (Complex.I * (lam j : ℂ) * (L : ℂ)) =
          ∏ l ∈ Finset.univ.erase j,
            (((lam j - lam l : ℝ) + Complex.I * (γ : ℂ)) /
              ((lam j - lam l : ℝ) - Complex.I * (γ : ℂ))) := by
  ext L γ N lam
  simp [satisfiesExpBetheEquations]

/-- Characterization of `satisfiesExpBetheEquations`. -/
@[simp]
theorem satisfiesExpBetheEquations_iff (L γ : ℝ) {N : ℕ} (lam : Fin N → ℝ) :
    satisfiesExpBetheEquations L γ lam ↔
      ∀ j : Fin N,
        Complex.exp (Complex.I * (lam j : ℂ) * (L : ℂ)) =
          ∏ l ∈ Finset.univ.erase j,
            (((lam j - lam l : ℝ) + Complex.I * (γ : ℂ)) /
              ((lam j - lam l : ℝ) - Complex.I * (γ : ℂ))) := by
  simp [satisfiesExpBetheEquations]

/-- Cayley transform identity $e^{2 i \arctan x} = \frac{1 + i x}{1 - i x}$ for $x \in \mathbb{R}$.
-/
private theorem exp_two_mul_I_mul_arctan (x : ℝ) :
    Complex.exp (2 * Complex.I * (Real.arctan x : ℂ)) =
      (1 + Complex.I * (x : ℂ)) / (1 - Complex.I * (x : ℂ)) := by
  have hexp : Complex.exp (2 * Complex.I * (Real.arctan x : ℂ)) =
      Complex.exp ((Real.arctan x : ℂ) * Complex.I) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_arctan, Real.sin_arctan]
  set s : ℝ := Real.sqrt (1 + x ^ 2)
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have h1ix : 1 - Complex.I * (x : ℂ) ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0; simp at him
    have hre := congrArg Complex.re h0; simp [him] at hre
  have hs_sq : (s : ℂ) ^ 2 = 1 + (x : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ 1 + x ^ 2)
  push_cast
  rw [add_sq, mul_pow, div_pow, div_pow, eq_div_iff h1ix]
  field_simp [hs_ne]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  ring_nf; simp only [Complex.I_sq, hI3, hs_sq]; ring

/-- Single-factor scattering phase identity for $\gamma \ne 0$:
$$
  \exp\!\left(-2i \arctan\!\left(\frac{\Delta}{\gamma}\right)\right)
  = -\,\frac{\Delta + i\gamma}{\Delta - i\gamma}.
$$ -/
private theorem exp_neg_two_mul_I_mul_arctan_div {γ : ℝ} (hγ : γ ≠ 0) (Δ : ℝ) :
    Complex.exp (-(2 * Complex.I * (Real.arctan (Δ / γ) : ℂ))) =
      -(((Δ : ℂ) + Complex.I * (γ : ℂ)) / ((Δ : ℂ) - Complex.I * (γ : ℂ))) := by
  rw [Complex.exp_neg, exp_two_mul_I_mul_arctan (Δ / γ), inv_div]; push_cast
  have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  have hden2 : (Δ : ℂ) - Complex.I * (γ : ℂ) ≠ 0 := fun h0 ↦
    hγ (by simpa using congrArg Complex.im h0)
  have h1 : (γ : ℂ) + Complex.I * (Δ : ℂ) ≠ 0 := fun h0 ↦
    hγ (by simpa using congrArg Complex.re h0)
  have h1div : 1 + Complex.I * ((Δ : ℂ) / (γ : ℂ)) ≠ 0 := fun h0 ↦ h1 <| by
    have hmul : (1 + Complex.I * ((Δ : ℂ) / (γ : ℂ))) * (γ : ℂ) = 0 := by simp [h0]
    rwa [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hγc] at hmul
  field_simp [hγc, hden2, h1, h1div]; ring_nf; simp only [Complex.I_sq]; ring

/-- Any solution of the logarithmic Bethe ansatz equations with quantum numbers of the form
$\mathcal{I}_j = k_j - (N - 1)/2$ ($k_j \in \mathbb{Z}$) solves the exponential Bethe ansatz
equations. -/
theorem expBethe_of_logBethe {L γ : ℝ} (hL : L ≠ 0) (hγ : γ ≠ 0)
    {N : ℕ} {lam I : Fin N → ℝ}
    (hlog : satisfiesLogBetheEquations L γ lam I)
    (hI : ∀ j : Fin N, ∃ k : ℤ, I j = (k : ℝ) - (N - 1 : ℝ) / 2) :
    satisfiesExpBetheEquations L γ lam := by
  intro j; obtain ⟨k, hk⟩ := hI j
  have hsum_erase : ∑ l : Fin N, Real.arctan ((lam j - lam l) / γ) =
      ∑ l ∈ Finset.univ.erase j, Real.arctan ((lam j - lam l) / γ) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]; simp
  have hreal : lam j * L = (k : ℝ) * (2 * Real.pi) - ((N - 1 : ℕ) : ℝ) * Real.pi -
      ∑ l ∈ Finset.univ.erase j, 2 * Real.arctan ((lam j - lam l) / γ) := by
    have hmulL := congrArg (· * L) (hlog j)
    rw [hk, hsum_erase] at hmulL
    rw [Nat.cast_sub (Nat.succ_le_of_lt j.pos), Nat.cast_one]
    have h1 : (2 / L) * (∑ l ∈ Finset.univ.erase j, Real.arctan ((lam j - lam l) / γ)) * L =
        ∑ l ∈ Finset.univ.erase j, 2 * Real.arctan ((lam j - lam l) / γ) := by
      rw [← Finset.mul_sum]; field_simp [hL]
    have h2 : (2 * Real.pi / L) * ((k : ℝ) - (N - 1 : ℝ) / 2) * L =
        (k : ℝ) * (2 * Real.pi) - (N - 1 : ℝ) * Real.pi := by field_simp [hL]
    linarith [mul_add (lam j)
      ((2 / L) * ∑ l ∈ Finset.univ.erase j, Real.arctan ((lam j - lam l) / γ)) L]
  have hcomplex : Complex.I * (lam j : ℂ) * (L : ℂ) =
      (k : ℂ) * (2 * Real.pi * Complex.I) - ((N - 1 : ℕ) : ℂ) * (Real.pi * Complex.I) +
        ∑ l ∈ Finset.univ.erase j,
          -(2 * Complex.I * (Real.arctan ((lam j - lam l) / γ) : ℂ)) := by
    have hcast := congrArg Complex.ofReal hreal
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_intCast,
      Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_ofNat] at hcast
    calc Complex.I * (lam j : ℂ) * (L : ℂ) = Complex.I * ((lam j : ℂ) * (L : ℂ)) := by ring
      _ = Complex.I * ((k : ℂ) * (2 * Real.pi) - ((N - 1 : ℕ) : ℂ) * Real.pi -
            ∑ l ∈ Finset.univ.erase j, 2 * (Real.arctan ((lam j - lam l) / γ) : ℂ)) := by
          rw [hcast]
      _ = _ := by
          rw [mul_sub, mul_sub, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hcomplex, Complex.exp_add, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, one_div,
    Complex.exp_nat_mul, Complex.exp_pi_mul_I, Complex.exp_sum]
  have hprod :
      ∏ l ∈ Finset.univ.erase j,
          Complex.exp (-(2 * Complex.I * (Real.arctan ((lam j - lam l) / γ) : ℂ))) =
        (-1 : ℂ) ^ (N - 1) * ∏ l ∈ Finset.univ.erase j,
          (((lam j - lam l : ℝ) + Complex.I * (γ : ℂ)) /
            ((lam j - lam l : ℝ) - Complex.I * (γ : ℂ))) := by
    have hf : ∀ l ∈ Finset.univ.erase j,
        Complex.exp (-(2 * Complex.I * (Real.arctan ((lam j - lam l) / γ) : ℂ))) = (-1 : ℂ) *
          (((lam j - lam l : ℝ) + Complex.I * (γ : ℂ)) /
            ((lam j - lam l : ℝ) - Complex.I * (γ : ℂ))) := fun l _ ↦ by
      rw [exp_neg_two_mul_I_mul_arctan_div hγ (lam j - lam l), neg_one_mul]
    rw [Finset.prod_congr rfl hf, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
  rw [hprod, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)), one_mul]

/-- Solutions of the logarithmic Bethe ansatz equations for the zero-temperature Fermi sea
quantum numbers $\mathcal{I}_j = j - (N + 1)/2$ satisfy the exponential Bethe ansatz equations.
-/
theorem expBethe_of_logBethe_fermiSea {L γ : ℝ} (hL : L ≠ 0) (hγ : γ ≠ 0)
    {N : ℕ} {lam : Fin N → ℝ}
    (hlog : satisfiesLogBetheEquations L γ lam (fermiSeaQuantumNumber N)) :
    satisfiesExpBetheEquations L γ lam :=
  expBethe_of_logBethe hL hγ hlog fun j ↦ ⟨(j.1 : ℤ), fermiSeaQuantumNumber_eq_sub_half N j⟩

/-! ### Partition Function Ordering Combinatorics -/

/-- Two strictly increasing sequences `Fin N → α` with the same image are equal. -/
private theorem strictMono_eq_of_range_eq {α : Type*} [LinearOrder α] {N : ℕ}
    {f₁ f₂ : Fin N → α} (hf₁ : StrictMono f₁) (hf₂ : StrictMono f₂)
    (hr : Set.range f₁ = Set.range f₂) : f₁ = f₂ := by
  funext i
  by_contra hne
  have h12 : ∀ a b : Fin N, f₁ a = f₂ b → a = b := by
    suffices hle : ∀ {g₁ g₂ : Fin N → α}, StrictMono g₁ → StrictMono g₂ →
        Set.range g₁ = Set.range g₂ → ∀ (m : ℕ) (a b : Fin N), a.1 = m → g₁ a = g₂ b → a ≤ b by
      intro a b hab
      exact le_antisymm (hle hf₁ hf₂ hr a.1 a b rfl hab) (hle hf₂ hf₁ hr.symm b.1 b a rfl hab.symm)
    intro g₁ g₂ hg₁ hg₂ hgr m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro a b hm hab
      by_contra hba
      have hlt : b < a := lt_of_not_ge hba
      obtain ⟨c, hc⟩ := hgr ▸ Set.mem_range_self b
      have hbc : b ≤ c := ih b.1 (hm ▸ hlt) b c rfl hc.symm
      have hgbc : g₂ b ≤ g₂ c := hg₂.monotone hbc
      have hb_lt : g₁ b < g₁ a := hg₁ hlt
      rw [hc, ← hab] at hgbc
      exact not_lt_of_ge hgbc hb_lt
  obtain ⟨j, hj⟩ := hr ▸ Set.mem_range_self i
  have hij : i = j := h12 i j hj.symm
  exact hne (hj.symm.trans (congrArg f₂ hij.symm))

/-- Canonical bijection between pairs `(f, σ)` of a strictly increasing `N`-tuple `f` and a
permutation `σ : Equiv.Perm (Fin N)` and injective `N`-tuples `g = f ∘ σ`. -/
private noncomputable def strictMonoPermEquivInjective
    (α : Type*) [LinearOrder α] (N : ℕ) :
    {f : Fin N → α // StrictMono f} × Equiv.Perm (Fin N) ≃
      {g : Fin N → α // Function.Injective g} where
  toFun p := ⟨p.1.1 ∘ p.2, p.1.2.injective.comp p.2.injective⟩
  invFun g :=
    let S : Finset α := Finset.univ.image g.1
    have hcard : S.card = N := by
      rw [Finset.card_image_of_injective _ g.2, Finset.card_univ, Fintype.card_fin]
    let e : Fin N ≃o S := S.orderIsoOfFin hcard
    let f : Fin N → α := fun i ↦ (e i).1
    have hf : StrictMono f := fun a b hab ↦ e.strictMono hab
    let gSub : Fin N ≃ S :=
      { toFun := fun i ↦ ⟨g.1 i, Finset.mem_image_of_mem g.1 (Finset.mem_univ i)⟩
        invFun := fun y ↦ Classical.choose (Finset.mem_image.mp y.2)
        left_inv := fun i ↦ g.2 (Classical.choose_spec
          (Finset.mem_image.mp (Finset.mem_image_of_mem g.1 (Finset.mem_univ i)))).2
        right_inv := fun y ↦ Subtype.ext (Classical.choose_spec (Finset.mem_image.mp y.2)).2 }
    let σ : Equiv.Perm (Fin N) := gSub.trans e.toEquiv.symm
    ⟨⟨f, hf⟩, σ⟩
  left_inv p := by
    rcases p with ⟨⟨f, hf⟩, σ⟩
    dsimp only
    set g : Fin N → α := f ∘ σ
    have hg : Function.Injective g := hf.injective.comp σ.injective
    set S : Finset α := Finset.univ.image g
    have hcard : S.card = N := by
      rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]
    set e : Fin N ≃o S := S.orderIsoOfFin hcard
    set f' : Fin N → α := fun i ↦ (e i).1
    have hf' : StrictMono f' := fun a b hab ↦ e.strictMono hab
    have hrange : Set.range f' = Set.range f := by
      ext x
      simp only [Set.mem_range, f']
      constructor
      · rintro ⟨i, rfl⟩
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (e i).2
        exact ⟨σ j, hj⟩
      · rintro ⟨y, rfl⟩
        have hy : f y ∈ S := by
          simp only [S, g, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
          exact ⟨σ.symm y, by simp⟩
        exact ⟨e.symm ⟨f y, hy⟩, by simp⟩
    have hff' : f' = f := strictMono_eq_of_range_eq hf' hf hrange
    have hσ :
        ({ toFun := fun i ↦ ⟨g i, Finset.mem_image_of_mem g (Finset.mem_univ i)⟩
           invFun := fun y ↦ Classical.choose (Finset.mem_image.mp y.2)
           left_inv := fun i ↦ hg (Classical.choose_spec
             (Finset.mem_image.mp (Finset.mem_image_of_mem g (Finset.mem_univ i)))).2
           right_inv := fun y ↦ Subtype.ext (Classical.choose_spec (Finset.mem_image.mp y.2)).2 } :
          Fin N ≃ S).trans e.toEquiv.symm = σ := by
      ext i
      refine congrArg (fun k : Fin N ↦ k.1) (hf.injective ?_)
      have happ : f' (e.symm ⟨g i, Finset.mem_image_of_mem g (Finset.mem_univ i)⟩) = g i := by
        simp [f']
      rw [hff'] at happ
      exact happ
    simp only [Prod.mk.injEq]
    exact ⟨Subtype.ext hff', hσ⟩
  right_inv g := by
    ext i
    dsimp only [Function.comp_apply, Equiv.trans_apply, Equiv.coe_fn_symm_mk]
    exact congrArg Subtype.val (OrderIso.apply_symm_apply _ _)

/-- Combinatorial identity relating the symmetrized sum over all injective $N$-tuples to the sum
over strictly ordered $N$-tuples $n_1 < n_2 < \dots < n_N$:
$$
  \frac{1}{N!} \sum_{\substack{n_1, \dots, n_N \\ \text{distinct}}} W(n_1, \dots, n_N)
  = \sum_{n_1 < n_2 < \dots < n_N} W(n_1, \dots, n_N).
$$ -/
theorem inv_factorial_mul_sum_injective_eq_sum_strictMono
    {α : Type*} [Fintype α] [LinearOrder α] {N : ℕ}
    (W : (Fin N → α) → ℝ)
    (hW : ∀ f (σ : Equiv.Perm (Fin N)), W (f ∘ σ) = W f) :
    (1 / (N ! : ℝ)) * ∑ f ∈ Finset.univ.filter Function.Injective, W f =
      ∑ f ∈ Finset.univ.filter StrictMono, W f := by
  have hsum_inj :
      ∑ f ∈ Finset.univ.filter Function.Injective, W f =
        ∑ g : {g : Fin N → α // Function.Injective g}, W g.1 := by
    rw [← Finset.sum_coe_sort (Finset.univ.filter (Function.Injective : (Fin N → α) → Prop))]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ by simp)
      (fun g ↦ W g.1) (fun g ↦ W g.1) (fun _ ↦ rfl)
  have hsum_sm :
      ∑ f ∈ Finset.univ.filter StrictMono, W f =
        ∑ f : {f : Fin N → α // StrictMono f}, W f.1 := by
    rw [← Finset.sum_coe_sort (Finset.univ.filter (StrictMono : (Fin N → α) → Prop))]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ by simp)
      (fun f ↦ W f.1) (fun f ↦ W f.1) (fun _ ↦ rfl)
  rw [hsum_inj, hsum_sm]
  have hbij := Fintype.sum_equiv (strictMonoPermEquivInjective α N)
    (fun p ↦ W (p.1.1 ∘ p.2)) (fun g ↦ W g.1) (fun _ ↦ rfl)
  rw [← hbij, Fintype.sum_prod_type]
  simp only [hW, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  have hfac : (N ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  field_simp [hfac]

/-- Canonical Boltzmann weight $\exp\!\left(-\beta \sum_{j=1}^N \lambda_{n_j}^2\right)$ of an
$N$-tuple of rapidity indices $n = (n_1, \dots, n_N)$. -/
noncomputable def boltzmannTupleWeight
    {α : Type*} (beta : ℝ) (lam : α → ℝ) {N : ℕ} (n : Fin N → α) : ℝ :=
  Real.exp (-beta * ∑ j : Fin N, (lam (n j)) ^ 2)

/-- Unapplied defining equation for `boltzmannTupleWeight`. -/
theorem boltzmannTupleWeight_def :
    @boltzmannTupleWeight =
      fun _ beta lam _ n ↦ Real.exp (-beta * ∑ j, (lam (n j)) ^ 2) := by
  ext α beta lam N n
  simp [boltzmannTupleWeight]

/-- Evaluation of `boltzmannTupleWeight`. -/
@[simp]
theorem boltzmannTupleWeight_apply {α : Type*} (beta : ℝ) (lam : α → ℝ) {N : ℕ} (n : Fin N → α) :
    boltzmannTupleWeight beta lam n = Real.exp (-beta * ∑ j : Fin N, (lam (n j)) ^ 2) := by
  simp [boltzmannTupleWeight]

/-- Permutation invariance of the Boltzmann tuple weight. -/
theorem boltzmannTupleWeight_perm {α : Type*} (beta : ℝ) (lam : α → ℝ) {N : ℕ}
    (n : Fin N → α) (σ : Equiv.Perm (Fin N)) :
    boltzmannTupleWeight beta lam (n ∘ σ) = boltzmannTupleWeight beta lam n := by
  simp only [boltzmannTupleWeight_apply, Function.comp_apply]
  congr 2
  exact Equiv.sum_comp σ fun j ↦ (lam (n j)) ^ 2

/-- Ordered-sum representation of the canonical Boltzmann partition function over distinct
rapidities:
$$
  \frac{1}{N!} \sum_{\substack{n_1, \dots, n_N \\ \text{distinct}}}
    \exp\!\left(-\beta \sum_{j=1}^N \lambda_{n_j}^2\right)
  = \sum_{n_1 < n_2 < \dots < n_N}
    \exp\!\left(-\beta \sum_{j=1}^N \lambda_{n_j}^2\right).
$$ -/
theorem boltzmannPartitionFunction_ordered
    {α : Type*} [Fintype α] [LinearOrder α] (beta : ℝ) (lam : α → ℝ) (N : ℕ) :
    (1 / (N ! : ℝ)) *
        ∑ n ∈ Finset.univ.filter (Function.Injective : (Fin N → α) → Prop),
          boltzmannTupleWeight beta lam n =
      ∑ n ∈ Finset.univ.filter (StrictMono : (Fin N → α) → Prop),
        boltzmannTupleWeight beta lam n :=
  inv_factorial_mul_sum_injective_eq_sum_strictMono
    (boltzmannTupleWeight beta lam) (boltzmannTupleWeight_perm beta lam)

/-- Helper filter decomposition on `Fin N` for index `< j.succ.1`. -/
private lemma finFilter_lt_succ {N : ℕ} (j : Fin N) :
    Finset.univ.filter (fun i : Fin N ↦ i.1 < j.succ.1) =
      insert j (Finset.univ.filter (fun i : Fin N ↦ i.1 < j.castSucc.1)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff]
  tauto

/-- Telescoping recovery of a strictly increasing `(N + 1)`-tuple from its starting index and
adjacent gaps. -/
private lemma strictMono_gap_telescope {M N : ℕ} {n : Fin (N + 1) → Fin M}
    (hn : StrictMono n) (k : Fin (N + 1)) :
    (n 0).1 +
        ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < k.1),
          ((n i.succ).1 - (n i.castSucc).1) = (n k).1 := by
  induction k using Fin.induction with
  | zero => simp
  | succ j ih =>
    have hj_not : j ∉ Finset.univ.filter (fun i : Fin N ↦ i.1 < j.castSucc.1) := by simp
    rw [finFilter_lt_succ j, Finset.sum_insert hj_not]
    have hlt : (n j.castSucc).1 < (n j.succ).1 := hn Fin.castSucc_lt_succ
    omega

/-- Bijection between strictly increasing `(N + 1)`-tuples `n : Fin (N + 1) → Fin M` and
gap-index tuples `(n₀, Δ)` consisting of a starting index `n₀ : Fin M` and positive step gaps
`Δ i = n (i + 1) - n i ≥ 1` with `n₀ + ∑ i, Δ i < M`. -/
def strictMonoFinEquivGapSum (M N : ℕ) :
    {n : Fin (N + 1) → Fin M // StrictMono n} ≃
      {p : Fin M × (Fin N → ℕ) //
        (∀ i, 1 ≤ p.2 i) ∧ p.1.1 + ∑ i : Fin N, p.2 i < M} where
  toFun n :=
    ⟨(n.1 0, fun i ↦ (n.1 i.succ).1 - (n.1 i.castSucc).1),
      ⟨fun _ ↦ Nat.sub_pos_of_lt (n.2 Fin.castSucc_lt_succ), by
        have huniv :
            Finset.univ.filter (fun i : Fin N ↦ i.1 < (Fin.last N).1) = Finset.univ := by
          ext i; simp
        have htel := strictMono_gap_telescope n.2 (Fin.last N)
        rw [huniv] at htel; rw [htel]; exact (n.1 (Fin.last N)).isLt⟩⟩
  invFun p :=
    ⟨fun j ↦
      ⟨p.1.1.1 + ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < j.1), p.1.2 i,
        lt_of_le_of_lt
          (Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) _) p.2.2⟩,
      fun {a b} hab ↦ by
        dsimp only
        let a0 : Fin N := ⟨a.1, lt_of_lt_of_le hab (Nat.lt_succ_iff.mp b.isLt)⟩
        let s := Finset.univ.filter (fun i : Fin N ↦ i.1 < a.1)
        let t := Finset.univ.filter (fun i : Fin N ↦ i.1 < b.1)
        have ha0_mem : a0 ∈ t := by simpa [t, a0] using hab
        have hst : s ⊆ t.erase a0 := fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, s] at hi
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, t]
          exact ⟨fun h ↦ by subst h; simp [a0] at hi, lt_trans hi hab⟩
        have hlt : ∑ i ∈ s, p.1.2 i < ∑ i ∈ t, p.1.2 i := by
          have hle := Finset.sum_le_sum_of_subset (f := p.1.2) hst
          rw [← Finset.add_sum_erase t p.1.2 ha0_mem]
          exact lt_of_le_of_lt hle (Nat.lt_add_of_pos_left (p.2.1 a0))
        exact Fin.lt_def.mpr (Nat.add_lt_add_left hlt _)⟩
  left_inv n := Subtype.ext (funext fun j ↦ Fin.ext (strictMono_gap_telescope n.2 j))
  right_inv p := by
    apply Subtype.ext; apply Prod.ext
    · ext; simp
    · ext i; dsimp only
      have hi_not : i ∉ Finset.univ.filter (fun k : Fin N ↦ k.1 < i.castSucc.1) := by simp
      rw [finFilter_lt_succ i, Finset.sum_insert hi_not]; omega

/-- First coordinate (starting index) of `strictMonoFinEquivGapSum`. -/
@[simp]
theorem strictMonoFinEquivGapSum_apply_fst (M N : ℕ)
    (n : {n : Fin (N + 1) → Fin M // StrictMono n}) :
    (strictMonoFinEquivGapSum M N n).1.1 = n.1 0 := by simp [strictMonoFinEquivGapSum]

/-- Second coordinate (gap sequence) of `strictMonoFinEquivGapSum`. -/
@[simp]
theorem strictMonoFinEquivGapSum_apply_snd (M N : ℕ)
    (n : {n : Fin (N + 1) → Fin M // StrictMono n}) (i : Fin N) :
    (strictMonoFinEquivGapSum M N n).1.2 i = (n.1 i.succ).1 - (n.1 i.castSucc).1 := by
  simp [strictMonoFinEquivGapSum]

/-- Explicit index value reconstructed by `(strictMonoFinEquivGapSum M N).symm`. -/
@[simp]
theorem strictMonoFinEquivGapSum_symm_val (M N : ℕ)
    (p : {p : Fin M × (Fin N → ℕ) //
      (∀ i, 1 ≤ p.2 i) ∧ p.1.1 + ∑ i : Fin N, p.2 i < M})
    (j : Fin (N + 1)) :
    (((strictMonoFinEquivGapSum M N).symm p).1 j).1 =
      p.1.1.1 + ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < j.1), p.1.2 i := by
  simp [strictMonoFinEquivGapSum]

/-- Scoped `Fintype` instance on bounded gap-index tuples induced by
`strictMonoFinEquivGapSum`. -/
noncomputable scoped instance instFintypeGapTuple (M N : ℕ) :
    Fintype {p : Fin M × (Fin N → ℕ) //
      (∀ i, 1 ≤ p.2 i) ∧ p.1.1 + ∑ i : Fin N, p.2 i < M} :=
  Fintype.ofEquiv _ (strictMonoFinEquivGapSum M N)

/-- Gap-index reformulation of the ordered canonical Boltzmann partition function on $M$
allowed rapidity slots: replacing $n_1 < n_2 < \dots < n_{N+1} < M$ by the starting index
$n_1$ and positive step gaps $n_{j+1,j} := n_{j+1} - n_j \ge 1$.
(Note: the gap-index sum written in Section 2.1 of the source paper omits the outer sum over
the starting index $n_1$ (`p.1`).) -/
theorem boltzmannPartitionFunction_gapSum (M N : ℕ) (beta : ℝ) (lam : Fin M → ℝ) :
    ∑ n ∈ Finset.univ.filter (StrictMono : (Fin (N + 1) → Fin M) → Prop),
        boltzmannTupleWeight beta lam n =
      ∑ p : {p : Fin M × (Fin N → ℕ) //
          (∀ i, 1 ≤ p.2 i) ∧ p.1.1 + ∑ i : Fin N, p.2 i < M},
        Real.exp (-beta *
          ∑ j : Fin (N + 1), (lam (((strictMonoFinEquivGapSum M N).symm p).1 j)) ^ 2) := by
  have hsum_sm :
      ∑ n ∈ Finset.univ.filter (StrictMono : (Fin (N + 1) → Fin M) → Prop),
          boltzmannTupleWeight beta lam n =
        ∑ n : {n : Fin (N + 1) → Fin M // StrictMono n},
          boltzmannTupleWeight beta lam n.1 := by
    rw [← Finset.sum_coe_sort (Finset.univ.filter (StrictMono : (Fin (N + 1) → Fin M) → Prop))]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ by simp) _ _ fun _ ↦ rfl
  rw [hsum_sm]
  refine Fintype.sum_equiv (strictMonoFinEquivGapSum M N)
    (fun n ↦ boltzmannTupleWeight beta lam n.1) _ fun n ↦ ?_
  rw [← boltzmannTupleWeight_apply, Equiv.symm_apply_apply]

/-! ### Thermodynamic Bethe Ansatz and Infinite-Coupling Limit -/

/-- Total particle number density $n = \int \rho(\lambda)\,d\lambda$. -/
noncomputable def totalParticleDensity (rho : ℝ → ℝ) : ℝ := ∫ lam, rho lam

/-- Unapplied defining equation for `totalParticleDensity`. -/
theorem totalParticleDensity_def :
    totalParticleDensity = fun rho ↦ ∫ lam, rho lam := by ext rho; simp [totalParticleDensity]

/-- Evaluation of `totalParticleDensity`. -/
@[simp]
theorem totalParticleDensity_apply (rho : ℝ → ℝ) :
    totalParticleDensity rho = ∫ lam, rho lam := by simp [totalParticleDensity]

/-- Thermodynamic particle-density relation $N / L = \int \rho(\lambda)\,d\lambda$. -/
def densityRelation (N : ℕ) (L : ℝ) (rho : ℝ → ℝ) : Prop :=
  (N : ℝ) / L = totalParticleDensity rho

/-- Unapplied defining equation for `densityRelation`. -/
theorem densityRelation_def :
    densityRelation = fun (N : ℕ) (L : ℝ) (rho : ℝ → ℝ) ↦
      (N : ℝ) / L = totalParticleDensity rho := by ext N L rho; simp [densityRelation]

/-- Characterization of `densityRelation`. -/
@[simp]
theorem densityRelation_iff (N : ℕ) (L : ℝ) (rho : ℝ → ℝ) :
    densityRelation N L rho ↔ (N : ℝ) / L = totalParticleDensity rho := by simp [densityRelation]

/-- Thermodynamic Bethe ansatz integral relation between particle root density $\rho(\lambda)$
and hole density $\rho_h(\lambda)$:
$$
  2\pi\bigl(\rho(\lambda) + \rho_h(\lambda)\bigr)
  = 1 + \int K(\lambda - \mu)\,\rho(\mu)\,d\mu.
$$ -/
def tbaDensityRel (γ : ℝ) (rho rhoh : ℝ → ℝ) : Prop :=
  ∀ lam, 2 * Real.pi * (rho lam + rhoh lam) = 1 + ∫ mu, scatteringKernel γ (lam - mu) * rho mu

/-- Unapplied defining equation for `tbaDensityRel`. -/
theorem tbaDensityRel_def :
    tbaDensityRel = fun γ rho rhoh ↦
      ∀ lam, 2 * Real.pi * (rho lam + rhoh lam) =
        1 + ∫ mu, scatteringKernel γ (lam - mu) * rho mu := by ext γ rho rhoh; simp [tbaDensityRel]

/-- Characterization of `tbaDensityRel`. -/
@[simp]
theorem tbaDensityRel_iff (γ : ℝ) (rho rhoh : ℝ → ℝ) :
    tbaDensityRel γ rho rhoh ↔
      ∀ lam, 2 * Real.pi * (rho lam + rhoh lam) =
        1 + ∫ mu, scatteringKernel γ (lam - mu) * rho mu := by simp [tbaDensityRel]

/-- Kernel-parameterized thermodynamic Bethe ansatz density relation
$2\pi(\rho(\lambda) + \rho_h(\lambda)) = 1 + \int K(\lambda - \mu)\,\rho(\mu)\,d\mu$. -/
def tbaDensityRelWithKernel (K : ℝ → ℝ) (rho rhoh : ℝ → ℝ) : Prop :=
  ∀ lam, 2 * Real.pi * (rho lam + rhoh lam) = 1 + ∫ mu, K (lam - mu) * rho mu

/-- Unapplied defining equation for `tbaDensityRelWithKernel`. -/
theorem tbaDensityRelWithKernel_def :
    tbaDensityRelWithKernel = fun K rho rhoh ↦
      ∀ lam, 2 * Real.pi * (rho lam + rhoh lam) = 1 + ∫ mu, K (lam - mu) * rho mu := by
  ext K rho rhoh; simp [tbaDensityRelWithKernel]

/-- Characterization of `tbaDensityRelWithKernel`. -/
@[simp]
theorem tbaDensityRelWithKernel_iff (K : ℝ → ℝ) (rho rhoh : ℝ → ℝ) :
    tbaDensityRelWithKernel K rho rhoh ↔
      ∀ lam, 2 * Real.pi * (rho lam + rhoh lam) = 1 + ∫ mu, K (lam - mu) * rho mu := by
  simp [tbaDensityRelWithKernel]

/-- `tbaDensityRel γ` coincides with `tbaDensityRelWithKernel (scatteringKernel γ)`. -/
theorem tbaDensityRel_eq_withKernel (γ : ℝ) :
    tbaDensityRel γ = tbaDensityRelWithKernel (scatteringKernel γ) := by
  ext rho rhoh; simp [tbaDensityRel, tbaDensityRelWithKernel]

/-- Yang–Yang integral equation for the dressed excitation energy $\varepsilon(\lambda)$ at
inverse temperature $\beta$, chemical potential $\eta$, and coupling $\gamma$:
$$
  \varepsilon(\lambda) = \lambda^2 - \eta - \frac{1}{2\pi\beta}
  \int K(\lambda - \mu)\log\!\left(1 + e^{-\beta \varepsilon(\mu)}\right) d\mu.
$$ -/
def yangYangEquation (beta eta γ : ℝ) (eps : ℝ → ℝ) : Prop :=
  ∀ lam,
    eps lam =
      lam ^ 2 - eta -
        (1 / (2 * Real.pi * beta)) *
          ∫ mu, scatteringKernel γ (lam - mu) * Real.log (1 + Real.exp (-beta * eps mu))

/-- Unapplied defining equation for `yangYangEquation`. -/
theorem yangYangEquation_def :
    yangYangEquation = fun beta eta γ eps ↦
      ∀ lam,
        eps lam =
          lam ^ 2 - eta -
            (1 / (2 * Real.pi * beta)) *
              ∫ mu, scatteringKernel γ (lam - mu) * Real.log (1 + Real.exp (-beta * eps mu)) := by
  ext beta eta γ eps; simp [yangYangEquation]

/-- Characterization of `yangYangEquation`. -/
@[simp]
theorem yangYangEquation_iff (beta eta γ : ℝ) (eps : ℝ → ℝ) :
    yangYangEquation beta eta γ eps ↔
      ∀ lam,
        eps lam =
          lam ^ 2 - eta -
            (1 / (2 * Real.pi * beta)) *
              ∫ mu, scatteringKernel γ (lam - mu) * Real.log (1 + Real.exp (-beta * eps mu)) := by
  simp [yangYangEquation]

/-- Kernel-parameterized Yang–Yang integral equation for the dressed excitation energy
$\varepsilon(\lambda)$ with scattering kernel $K$. -/
def yangYangEquationWithKernel (K : ℝ → ℝ) (beta eta : ℝ) (eps : ℝ → ℝ) : Prop :=
  ∀ lam,
    eps lam =
      lam ^ 2 - eta -
        (1 / (2 * Real.pi * beta)) *
          ∫ mu, K (lam - mu) * Real.log (1 + Real.exp (-beta * eps mu))

/-- Unapplied defining equation for `yangYangEquationWithKernel`. -/
theorem yangYangEquationWithKernel_def :
    yangYangEquationWithKernel = fun K beta eta eps ↦
      ∀ lam,
        eps lam =
          lam ^ 2 - eta -
            (1 / (2 * Real.pi * beta)) *
              ∫ mu, K (lam - mu) * Real.log (1 + Real.exp (-beta * eps mu)) := by
  ext K beta eta eps; simp [yangYangEquationWithKernel]

/-- Characterization of `yangYangEquationWithKernel`. -/
@[simp]
theorem yangYangEquationWithKernel_iff (K : ℝ → ℝ) (beta eta : ℝ) (eps : ℝ → ℝ) :
    yangYangEquationWithKernel K beta eta eps ↔
      ∀ lam,
        eps lam =
          lam ^ 2 - eta -
            (1 / (2 * Real.pi * beta)) *
              ∫ mu, K (lam - mu) * Real.log (1 + Real.exp (-beta * eps mu)) := by
  simp [yangYangEquationWithKernel]

/-- `yangYangEquation beta eta γ` coincides with
`yangYangEquationWithKernel (scatteringKernel γ) beta eta`. -/
theorem yangYangEquation_eq_withKernel (beta eta γ : ℝ) :
    yangYangEquation beta eta γ = yangYangEquationWithKernel (scatteringKernel γ) beta eta := by
  ext eps; simp [yangYangEquation, yangYangEquationWithKernel]

/-- Thermodynamic Bethe ansatz entropy density integrand
$$
  s(\rho, \rho_h) = \rho_t \log \rho_t - \rho \log \rho - \rho_h \log \rho_h,
  \qquad \rho_t := \rho + \rho_h.
$$ -/
noncomputable def tbaEntropyDensity (rho rhoh : ℝ) : ℝ :=
  let rhot := rho + rhoh
  rhot * Real.log rhot - rho * Real.log rho - rhoh * Real.log rhoh

/-- Unapplied defining equation for `tbaEntropyDensity`. -/
theorem tbaEntropyDensity_def :
    tbaEntropyDensity = fun rho rhoh ↦
      let rhot := rho + rhoh
      rhot * Real.log rhot - rho * Real.log rho - rhoh * Real.log rhoh := by
  ext rho rhoh
  simp [tbaEntropyDensity]

/-- Evaluation of `tbaEntropyDensity`. -/
@[simp]
theorem tbaEntropyDensity_apply (rho rhoh : ℝ) :
    tbaEntropyDensity rho rhoh =
      (rho + rhoh) * Real.log (rho + rhoh) - rho * Real.log rho - rhoh * Real.log rhoh := by
  simp [tbaEntropyDensity]

/-- Nonnegativity of the thermodynamic entropy density for nonnegative particle and hole
densities $\rho \ge 0$, $\rho_h \ge 0$. -/
theorem tbaEntropyDensity_nonneg {rho rhoh : ℝ} (hrho : 0 ≤ rho) (hrhoh : 0 ≤ rhoh) :
    0 ≤ tbaEntropyDensity rho rhoh := by
  rw [tbaEntropyDensity_apply]
  rcases eq_or_lt_of_le hrho with rfl | hrho_pos
  · simp
  · rcases eq_or_lt_of_le hrhoh with rfl | hrhoh_pos
    · simp
    · have hlog1 : Real.log rho ≤ Real.log (rho + rhoh) :=
        Real.log_le_log hrho_pos (by linarith)
      have hlog2 : Real.log rhoh ≤ Real.log (rho + rhoh) :=
        Real.log_le_log hrhoh_pos (by linarith)
      have hmul1 : rho * Real.log rho ≤ rho * Real.log (rho + rhoh) :=
        mul_le_mul_of_nonneg_left hlog1 hrho
      have hmul2 : rhoh * Real.log rhoh ≤ rhoh * Real.log (rho + rhoh) :=
        mul_le_mul_of_nonneg_left hlog2 hrhoh
      linarith

/-- Thermodynamic Bethe ansatz entropy $S = L \int s(\rho(\lambda), \rho_h(\lambda))\,d\lambda$.
-/
noncomputable def tbaEntropy (L : ℝ) (rho rhoh : ℝ → ℝ) : ℝ :=
  L * ∫ lam, tbaEntropyDensity (rho lam) (rhoh lam)

/-- Unapplied defining equation for `tbaEntropy`. -/
theorem tbaEntropy_def :
    tbaEntropy = fun L rho rhoh ↦ L * ∫ lam, tbaEntropyDensity (rho lam) (rhoh lam) := by
  ext L rho rhoh
  simp [tbaEntropy]

/-- Evaluation of `tbaEntropy`. -/
@[simp]
theorem tbaEntropy_apply (L : ℝ) (rho rhoh : ℝ → ℝ) :
    tbaEntropy L rho rhoh = L * ∫ lam, tbaEntropyDensity (rho lam) (rhoh lam) := by
  simp [tbaEntropy]

/-- Nonnegativity of the thermodynamic Bethe ansatz entropy for $L \ge 0$ and nonnegative
particle and hole densities $\rho \ge 0$, $\rho_h \ge 0$. -/
theorem tbaEntropy_nonneg {L : ℝ} (hL : 0 ≤ L) {rho rhoh : ℝ → ℝ}
    (hrho : ∀ lam, 0 ≤ rho lam) (hrhoh : ∀ lam, 0 ≤ rhoh lam) :
    0 ≤ tbaEntropy L rho rhoh := by
  rw [tbaEntropy_apply]
  refine mul_nonneg hL (MeasureTheory.integral_nonneg fun lam ↦ ?_)
  exact tbaEntropyDensity_nonneg (hrho lam) (hrhoh lam)

/-- Free-fermion dressed excitation energy $\varepsilon(\lambda) = \lambda^2 - \eta$ in the
infinite-coupling Tonks–Girardeau limit. -/
noncomputable def tonksGirardeauPseudoEnergy (eta lam : ℝ) : ℝ :=
  lam ^ 2 - eta

/-- Unapplied defining equation for `tonksGirardeauPseudoEnergy`. -/
theorem tonksGirardeauPseudoEnergy_def :
    tonksGirardeauPseudoEnergy = fun eta lam ↦ lam ^ 2 - eta := by
  ext eta lam
  simp [tonksGirardeauPseudoEnergy]

/-- Evaluation of `tonksGirardeauPseudoEnergy`. -/
@[simp]
theorem tonksGirardeauPseudoEnergy_apply (eta lam : ℝ) :
    tonksGirardeauPseudoEnergy eta lam = lam ^ 2 - eta := by
  simp [tonksGirardeauPseudoEnergy]

/-- In the decoupled ($K \equiv 0$) Tonks–Girardeau limit $\gamma \to +\infty$,
$\varepsilon(\lambda) = \lambda^2 - \eta$ satisfies the kernel-free Yang–Yang equation
identically. -/
theorem tonksGirardeau_yangYangEquation (beta eta : ℝ) :
    yangYangEquationWithKernel (fun _ ↦ 0) beta eta (tonksGirardeauPseudoEnergy eta) := by
  intro lam
  simp

/-- Tonks–Girardeau thermal particle root density
$$
  \rho(\lambda) = \frac{1}{2\pi\bigl(1 + e^{\beta(\lambda^2 - \eta)}\bigr)}.
$$ -/
noncomputable def tonksGirardeauParticleDensity (beta eta lam : ℝ) : ℝ :=
  1 / (2 * Real.pi * (1 + Real.exp (beta * (lam ^ 2 - eta))))

/-- Unapplied defining equation for `tonksGirardeauParticleDensity`. -/
theorem tonksGirardeauParticleDensity_def :
    tonksGirardeauParticleDensity =
      fun beta eta lam ↦ 1 / (2 * Real.pi * (1 + Real.exp (beta * (lam ^ 2 - eta)))) := by
  ext beta eta lam
  simp [tonksGirardeauParticleDensity]

/-- Evaluation of `tonksGirardeauParticleDensity`. -/
@[simp]
theorem tonksGirardeauParticleDensity_apply (beta eta lam : ℝ) :
    tonksGirardeauParticleDensity beta eta lam =
      1 / (2 * Real.pi * (1 + Real.exp (beta * (lam ^ 2 - eta)))) := by
  simp [tonksGirardeauParticleDensity]

/-- Strict positivity of the Tonks–Girardeau particle density at every finite temperature. -/
theorem tonksGirardeauParticleDensity_pos (beta eta lam : ℝ) :
    0 < tonksGirardeauParticleDensity beta eta lam := by
  rw [tonksGirardeauParticleDensity_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hexp : 0 < Real.exp (beta * (lam ^ 2 - eta)) := Real.exp_pos _
  positivity

/-- Tonks–Girardeau thermal hole density
$$
  \rho_h(\lambda) = \frac{1}{2\pi\bigl(1 + e^{-\beta(\lambda^2 - \eta)}\bigr)}.
$$ -/
noncomputable def tonksGirardeauHoleDensity (beta eta lam : ℝ) : ℝ :=
  1 / (2 * Real.pi * (1 + Real.exp (-beta * (lam ^ 2 - eta))))

/-- Unapplied defining equation for `tonksGirardeauHoleDensity`. -/
theorem tonksGirardeauHoleDensity_def :
    tonksGirardeauHoleDensity =
      fun beta eta lam ↦ 1 / (2 * Real.pi * (1 + Real.exp (-beta * (lam ^ 2 - eta)))) := by
  ext beta eta lam
  simp [tonksGirardeauHoleDensity]

/-- Evaluation of `tonksGirardeauHoleDensity`. -/
@[simp]
theorem tonksGirardeauHoleDensity_apply (beta eta lam : ℝ) :
    tonksGirardeauHoleDensity beta eta lam =
      1 / (2 * Real.pi * (1 + Real.exp (-beta * (lam ^ 2 - eta)))) := by
  simp [tonksGirardeauHoleDensity]

/-- Strict positivity of the Tonks–Girardeau hole density at every finite temperature. -/
theorem tonksGirardeauHoleDensity_pos (beta eta lam : ℝ) :
    0 < tonksGirardeauHoleDensity beta eta lam := by
  rw [tonksGirardeauHoleDensity_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hexp : 0 < Real.exp (-beta * (lam ^ 2 - eta)) := Real.exp_pos _
  positivity

/-- Pointwise vanishing of the Lieb–Liniger scattering kernel $K(\lambda) = 2\gamma /
(\lambda^2 + \gamma^2) \to 0$ in the infinite-coupling limit $\gamma \to +\infty$. -/
theorem tendsto_scatteringKernel_atTop (lam : ℝ) :
    Tendsto (fun γ ↦ scatteringKernel γ lam) atTop (𝓝 0) := by
  have hupper : Tendsto (fun γ : ℝ ↦ 2 / γ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with γ hγ
    exact scatteringKernel_nonneg hγ lam
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    rw [scatteringKernel_apply]
    have hdenom : γ ^ 2 ≤ lam ^ 2 + γ ^ 2 := le_add_of_nonneg_left (sq_nonneg lam)
    have hγ2 : 0 < γ ^ 2 := sq_pos_of_pos hγ
    calc
      2 * γ / (lam ^ 2 + γ ^ 2) ≤ 2 * γ / γ ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) hγ2 hdenom
      _ = 2 / γ := by
        field_simp [hγ.ne']

/-- Uniform bound $|K_\gamma(\lambda)| \le 2 / \gamma$ for $\gamma > 0$. -/
private lemma scatteringKernel_le_two_div {γ : ℝ} (hγ : 0 < γ) (lam : ℝ) :
    scatteringKernel γ lam ≤ 2 / γ := by
  rw [scatteringKernel_apply]
  have hdenom : γ ^ 2 ≤ lam ^ 2 + γ ^ 2 := le_add_of_nonneg_left (sq_nonneg lam)
  have hγ2 : 0 < γ ^ 2 := sq_pos_of_pos hγ
  calc
    2 * γ / (lam ^ 2 + γ ^ 2) ≤ 2 * γ / γ ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) hγ2 hdenom
    _ = 2 / γ := by field_simp [hγ.ne']

/-- Vanishing of the scattering integral $\int K_\gamma(\lambda - \mu) f(\mu)\,d\mu \to 0$ as
$\gamma \to +\infty$ for every $f \in L^1(\mathbb{R})$. -/
theorem tendsto_integral_scatteringKernel_mul_atTop {f : ℝ → ℝ}
    (hf : MeasureTheory.Integrable f) (lam : ℝ) :
    Tendsto (fun γ ↦ ∫ mu, scatteringKernel γ (lam - mu) * f mu) atTop (𝓝 0) := by
  have hbound : Tendsto (fun γ : ℝ ↦ (2 / γ) * ∫ mu, ‖f mu‖) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id |>.mul_const
      (∫ mu, ‖f mu‖)
    simpa using h
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
  · exact Eventually.of_forall fun _ ↦ norm_nonneg _
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    have hcont : Continuous (fun mu : ℝ ↦ scatteringKernel γ (lam - mu)) := by
      simp only [scatteringKernel_def]
      refine continuous_const.div ?_ fun x ↦ by positivity
      exact ((continuous_const.sub continuous_id).pow 2).add continuous_const
    have hint : MeasureTheory.Integrable (fun mu ↦ scatteringKernel γ (lam - mu) * f mu) := by
      refine (hf.norm.const_mul (2 / γ)).mono'
        (hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable) (Eventually.of_forall fun mu ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (scatteringKernel_nonneg hγ.le _)]
      exact mul_le_mul_of_nonneg_right (scatteringKernel_le_two_div hγ _) (abs_nonneg _)
    calc
      ‖∫ mu, scatteringKernel γ (lam - mu) * f mu‖
          ≤ ∫ mu, ‖scatteringKernel γ (lam - mu) * f mu‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ mu, (2 / γ) * ‖f mu‖ := by
        refine MeasureTheory.integral_mono hint.norm (hf.norm.const_mul (2 / γ)) fun mu ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (scatteringKernel_nonneg hγ.le _)]
        exact mul_le_mul_of_nonneg_right (scatteringKernel_le_two_div hγ _) (abs_nonneg _)
      _ = (2 / γ) * ∫ mu, ‖f mu‖ := MeasureTheory.integral_const_mul _ _

/-- Integrability of the Tonks–Girardeau thermal particle density on $\mathbb{R}$ for
$\beta > 0$. -/
theorem integrable_tonksGirardeauParticleDensity {beta : ℝ} (hbeta : 0 < beta) (eta : ℝ) :
    MeasureTheory.Integrable (tonksGirardeauParticleDensity beta eta) := by
  have hdom : MeasureTheory.Integrable
      (fun mu : ℝ ↦ (1 / (2 * Real.pi)) * Real.exp (beta * eta) * Real.exp (-beta * mu ^ 2)) :=
    (integrable_exp_neg_mul_sq hbeta).const_mul _
  have hcont : Continuous (tonksGirardeauParticleDensity beta eta) := by
    simp only [tonksGirardeauParticleDensity_def]
    refine continuous_const.div ?_ fun x ↦ by positivity
    refine continuous_const.mul (continuous_const.add (Real.continuous_exp.comp ?_))
    exact continuous_const.mul ((continuous_id.pow 2).sub continuous_const)
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun mu ↦ ?_)
  rw [Real.norm_of_nonneg (tonksGirardeauParticleDensity_pos beta eta mu).le,
    tonksGirardeauParticleDensity_apply]
  have hexp_pos : 0 < Real.exp (beta * (mu ^ 2 - eta)) := Real.exp_pos _
  have hle : 1 / (2 * Real.pi * (1 + Real.exp (beta * (mu ^ 2 - eta)))) ≤
      1 / (2 * Real.pi * Real.exp (beta * (mu ^ 2 - eta))) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith [Real.pi_pos]
  refine hle.trans_eq ?_
  rw [show beta * (mu ^ 2 - eta) = -(-beta * mu ^ 2 + beta * eta) by ring, Real.exp_neg,
    Real.exp_add]
  field_simp [Real.pi_ne_zero]

/-- Integrability of $\log(1 + e^{-\beta(\mu^2 - \eta)})$ on $\mathbb{R}$ for $\beta > 0$. -/
theorem integrable_log_one_add_exp_neg_tonksGirardeau {beta : ℝ} (hbeta : 0 < beta) (eta : ℝ) :
    MeasureTheory.Integrable
      (fun mu : ℝ ↦ Real.log (1 + Real.exp (-beta * tonksGirardeauPseudoEnergy eta mu))) := by
  have hdom : MeasureTheory.Integrable
      (fun mu : ℝ ↦ Real.exp (beta * eta) * Real.exp (-beta * mu ^ 2)) :=
    (integrable_exp_neg_mul_sq hbeta).const_mul _
  have hcont : Continuous
      (fun mu : ℝ ↦ Real.log (1 + Real.exp (-beta * tonksGirardeauPseudoEnergy eta mu))) := by
    refine Continuous.log ?_ fun mu ↦ by positivity
    exact continuous_const.add (Real.continuous_exp.comp (continuous_const.mul
      ((continuous_id.pow 2).sub continuous_const)))
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun mu ↦ ?_)
  have hpos : 0 ≤ Real.log (1 + Real.exp (-beta * tonksGirardeauPseudoEnergy eta mu)) :=
    Real.log_nonneg (by linarith [Real.exp_pos (-beta * tonksGirardeauPseudoEnergy eta mu)])
  rw [Real.norm_of_nonneg hpos]
  have hle := Real.log_le_sub_one_of_pos
    (by positivity : 0 < 1 + Real.exp (-beta * tonksGirardeauPseudoEnergy eta mu))
  refine hle.trans_eq ?_
  rw [add_sub_cancel_left, tonksGirardeauPseudoEnergy_apply,
    show -beta * (mu ^ 2 - eta) = beta * eta + (-beta * mu ^ 2) by ring, Real.exp_add]

/-- Infinite-coupling ($\gamma \to +\infty$) limit of the Yang–Yang integral term for the
Tonks–Girardeau pseudoenergy:
$\lambda^2 - \eta - \frac{1}{2\pi\beta}\int K_\gamma(\lambda - \mu)
\log(1 + e^{-\beta \varepsilon(\mu)})\,d\mu \to \lambda^2 - \eta$. -/
theorem tendsto_yangYang_rhs_atTop {beta : ℝ} (hbeta : 0 < beta) (eta lam : ℝ) :
    Tendsto (fun γ : ℝ ↦
      lam ^ 2 - eta - (1 / (2 * Real.pi * beta)) *
        ∫ mu, scatteringKernel γ (lam - mu) *
          Real.log (1 + Real.exp (-beta * tonksGirardeauPseudoEnergy eta mu)))
      atTop (𝓝 (tonksGirardeauPseudoEnergy eta lam)) := by
  have hint := tendsto_integral_scatteringKernel_mul_atTop
    (integrable_log_one_add_exp_neg_tonksGirardeau hbeta eta) lam
  have hlim := (tendsto_const_nhds (x := lam ^ 2 - eta)).sub
    ((tendsto_const_nhds (x := 1 / (2 * Real.pi * beta))).mul hint)
  simpa [tonksGirardeauPseudoEnergy_apply] using hlim

/-- Infinite-coupling ($\gamma \to +\infty$) limit of the TBA integral right-hand side for the
Tonks–Girardeau particle density:
$1 + \int K_\gamma(\lambda - \mu)\rho(\mu)\,d\mu \to 1$. -/
theorem tendsto_tbaDensity_rhs_atTop {beta : ℝ} (hbeta : 0 < beta) (eta lam : ℝ) :
    Tendsto (fun γ : ℝ ↦
      1 + ∫ mu, scatteringKernel γ (lam - mu) * tonksGirardeauParticleDensity beta eta mu)
      atTop (𝓝 1) := by
  have hint := tendsto_integral_scatteringKernel_mul_atTop
    (integrable_tonksGirardeauParticleDensity hbeta eta) lam
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hint

/-- Uniform convergence $\varepsilon_\gamma(\lambda) \to \lambda^2 - \eta$ as $\gamma \to +\infty$
for any family of measurable solutions of the nonlinear Yang–Yang integral equation satisfying a
uniform quadratic lower bound $\varepsilon_\gamma(\lambda) \ge \lambda^2 - \eta - C$. -/
theorem tendsto_yangYang_of_lower_bound {beta : ℝ} (hbeta : 0 < beta) (eta : ℝ)
    (eps : ℝ → ℝ → ℝ) (hYY : ∀ᶠ γ in atTop, yangYangEquation beta eta γ (eps γ))
    (hmeas : ∀ᶠ γ in atTop, Measurable (eps γ))
    {C : ℝ} (hlb : ∀ᶠ γ in atTop, ∀ lam : ℝ, lam ^ 2 - eta - C ≤ eps γ lam) :
    ∀ δ > 0, ∀ᶠ γ in atTop, ∀ lam : ℝ,
      |eps γ lam - tonksGirardeauPseudoEnergy eta lam| ≤ δ := by
  intro δ hδ
  let h : ℝ → ℝ := fun mu ↦ Real.exp (beta * (C + eta)) * Real.exp (-beta * mu ^ 2)
  have hh : MeasureTheory.Integrable h := (integrable_exp_neg_mul_sq hbeta).const_mul _
  have hγ_lim : Tendsto (fun γ : ℝ ↦ (∫ mu, h mu) / (Real.pi * beta * γ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (tendsto_const_nhds (x := (∫ mu, h mu) / (Real.pi * beta))).mul
        (tendsto_inv_atTop_zero (𝕜 := ℝ))
  filter_upwards [hYY, hmeas, hlb, eventually_gt_atTop (0 : ℝ),
    hγ_lim.eventually (Iic_mem_nhds hδ)] with γ hYYγ hmeasγ hlbγ hγ hδγ lam
  have hker_cont : Continuous (fun mu ↦ scatteringKernel γ (lam - mu)) := by
    unfold scatteringKernel
    refine Continuous.div continuous_const ?_ fun mu ↦ by positivity
    exact ((continuous_const.sub continuous_id).pow 2).add continuous_const
  have hint : MeasureTheory.Integrable (fun mu ↦
      scatteringKernel γ (lam - mu) * Real.log (1 + Real.exp (-beta * eps γ mu))) := by
    refine (hh.const_mul (2 / γ)).mono'
      ((hker_cont.measurable.mul
        (((measurable_const.mul hmeasγ).exp.const_add 1).log)).aestronglyMeasurable)
      (Eventually.of_forall fun mu ↦ ?_)
    have hlog0 : 0 ≤ Real.log (1 + Real.exp (-beta * eps γ mu)) :=
      Real.log_nonneg (by linarith [Real.exp_pos (-beta * eps γ mu)])
    have hker0 : 0 ≤ scatteringKernel γ (lam - mu) := by
      unfold scatteringKernel; positivity
    rw [Real.norm_of_nonneg (mul_nonneg hker0 hlog0)]
    have hlog_le : Real.log (1 + Real.exp (-beta * eps γ mu)) ≤ h mu := by
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [add_sub_cancel_left]
      have hexp : -beta * eps γ mu ≤ beta * (C + eta) + -beta * mu ^ 2 := by
        nlinarith [hlbγ mu]
      simpa [h, Real.exp_add] using Real.exp_le_exp.mpr hexp
    exact mul_le_mul (scatteringKernel_le_two_div hγ _) hlog_le hlog0 (by positivity)
  have heq : eps γ lam - tonksGirardeauPseudoEnergy eta lam =
      -(1 / (2 * Real.pi * beta)) * ∫ mu, scatteringKernel γ (lam - mu) *
        Real.log (1 + Real.exp (-beta * eps γ mu)) := by
    rw [hYYγ lam, tonksGirardeauPseudoEnergy_apply]; ring
  rw [heq, abs_mul, abs_neg, abs_of_pos (by positivity [Real.pi_pos])]
  have hint_le : |∫ mu, scatteringKernel γ (lam - mu) *
      Real.log (1 + Real.exp (-beta * eps γ mu))| ≤ (2 / γ) * ∫ mu, h mu := by
    rw [← Real.norm_eq_abs]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_mono hint.norm (hh.const_mul (2 / γ)) fun mu ↦ ?_
    have hlog0 : 0 ≤ Real.log (1 + Real.exp (-beta * eps γ mu)) :=
      Real.log_nonneg (by linarith [Real.exp_pos (-beta * eps γ mu)])
    have hker0 : 0 ≤ scatteringKernel γ (lam - mu) := by unfold scatteringKernel; positivity
    rw [Real.norm_of_nonneg (mul_nonneg hker0 hlog0)]
    refine mul_le_mul (scatteringKernel_le_two_div hγ _) ?_ hlog0 (by positivity)
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [add_sub_cancel_left]
    have hexp : -beta * eps γ mu ≤ beta * (C + eta) + -beta * mu ^ 2 := by nlinarith [hlbγ mu]
    simpa [h, Real.exp_add] using Real.exp_le_exp.mpr hexp
  calc (1 / (2 * Real.pi * beta)) * |∫ mu, scatteringKernel γ (lam - mu) *
        Real.log (1 + Real.exp (-beta * eps γ mu))|
      ≤ (1 / (2 * Real.pi * beta)) * ((2 / γ) * ∫ mu, h mu) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity [Real.pi_pos])
    _ = (∫ mu, h mu) / (Real.pi * beta * γ) := by field_simp [Real.pi_ne_zero, hbeta.ne', hγ.ne']
    _ ≤ δ := hδγ

/-- The Tonks–Girardeau Fermi–Dirac particle and hole densities satisfy the decoupled
($K \equiv 0$) thermodynamic Bethe ansatz density identity $2\pi(\rho(\lambda) + \rho_h(\lambda))
= 1$. -/
theorem tonksGirardeau_tbaDensityRel (beta eta : ℝ) :
    tbaDensityRelWithKernel (fun _ ↦ 0)
      (tonksGirardeauParticleDensity beta eta) (tonksGirardeauHoleDensity beta eta) := by
  intro lam
  simp only [zero_mul, MeasureTheory.integral_zero, add_zero,
    tonksGirardeauParticleDensity_apply, tonksGirardeauHoleDensity_apply]
  set x : ℝ := beta * (lam ^ 2 - eta)
  rw [show -beta * (lam ^ 2 - eta) = -x by simp [x], Real.exp_neg]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hexp : Real.exp x ≠ 0 := Real.exp_ne_zero x
  have h1 : 1 + Real.exp x ≠ 0 := by positivity [Real.exp_pos x]
  have h2 : 1 + (Real.exp x)⁻¹ ≠ 0 := by positivity [Real.exp_pos x]
  field_simp [hpi, hexp, h1, h2]; ring

/-- Continuity of the Tonks–Girardeau particle density. -/
private lemma continuous_tonksGirardeauParticleDensity (beta eta : ℝ) :
    Continuous (tonksGirardeauParticleDensity beta eta) := by
  simp only [tonksGirardeauParticleDensity_def]
  exact continuous_const.div (continuous_const.mul (continuous_const.add
    (Real.continuous_exp.comp (continuous_const.mul
      ((continuous_id.pow 2).sub continuous_const))))) fun _ ↦ by positivity

/-- Complementary Fermi–Dirac weight identity `(1 + exp u)⁻¹ + (1 + exp (-u))⁻¹ = 1`. -/
private lemma inv_one_add_exp_add_neg (u : ℝ) :
    (1 + Real.exp u)⁻¹ + (1 + Real.exp (-u))⁻¹ = 1 := by
  rw [Real.exp_neg]
  have he0 : Real.exp u ≠ 0 := Real.exp_ne_zero u
  have h1 : 1 + Real.exp u ≠ 0 := by positivity
  have h2 : 1 + (Real.exp u)⁻¹ ≠ 0 := by positivity [Real.exp_pos u]
  field_simp [he0, h1, h2]; ring

/-- Algebraic simplification of `tbaEntropyDensity` at Fermi–Dirac densities. -/
private lemma tbaEntropyDensity_fermiDirac (x : ℝ) :
    tbaEntropyDensity (1 / (2 * Real.pi * (1 + Real.exp x)))
      (1 / (2 * Real.pi * (1 + Real.exp (-x)))) =
      (2 * Real.pi)⁻¹ * (Real.log (1 + Real.exp (-|x|)) + |x| / (1 + Real.exp |x|)) := by
  set c := (2 * Real.pi)⁻¹; set p := (1 + Real.exp x)⁻¹; set q := (1 + Real.exp (-x))⁻¹
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpq : p + q = 1 := inv_one_add_exp_add_neg x
  have hrho : 1 / (2 * Real.pi * (1 + Real.exp x)) = c * p := by rw [one_div, mul_inv, mul_comm]
  have hrhoh : 1 / (2 * Real.pi * (1 + Real.exp (-x))) = c * q := by rw [one_div, mul_inv, mul_comm]
  have hid : tbaEntropyDensity (c * p) (c * q) =
      c * (p * Real.log (1 + Real.exp x) + q * Real.log (1 + Real.exp (-x))) := by
    rw [tbaEntropyDensity_apply, ← mul_add, hpq, mul_one,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp only [c, p, q, Real.log_inv]
    calc c * -Real.log (2 * Real.pi) -
          c * p * (-Real.log (2 * Real.pi) + -Real.log (1 + Real.exp x)) -
          c * q * (-Real.log (2 * Real.pi) + -Real.log (1 + Real.exp (-x)))
        = c * ((p + q - 1) * Real.log (2 * Real.pi) +
            p * Real.log (1 + Real.exp x) + q * Real.log (1 + Real.exp (-x))) := by ring
      _ = _ := by rw [hpq]; ring
  let f : ℝ → ℝ := fun u ↦ (1 + Real.exp u)⁻¹ * Real.log (1 + Real.exp u) +
    (1 + Real.exp (-u))⁻¹ * Real.log (1 + Real.exp (-u))
  have hfabs : f x = f |x| := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx]; simp only [f, neg_neg, add_comm]
  have hfu : f |x| = Real.log (1 + Real.exp (-|x|)) + |x| / (1 + Real.exp |x|) := by
    set u := |x|
    have hmul : 1 + Real.exp u = Real.exp u * (1 + Real.exp (-u)) := by
      rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
    have hlog_u : Real.log (1 + Real.exp u) = u + Real.log (1 + Real.exp (-u)) := by
      rw [hmul, Real.log_mul (Real.exp_ne_zero u) (by positivity), Real.log_exp]
    calc f u = Real.log (1 + Real.exp (-u)) * ((1 + Real.exp u)⁻¹ + (1 + Real.exp (-u))⁻¹) +
          u / (1 + Real.exp u) := by simp only [f, hlog_u, div_eq_mul_inv]; ring
      _ = Real.log (1 + Real.exp (-u)) + u / (1 + Real.exp u) := by
          rw [inv_one_add_exp_add_neg u, mul_one]
  rw [hrho, hrhoh, hid]; exact congrArg (c * ·) (hfabs.trans hfu)

/-- Integrability of the Tonks–Girardeau TBA entropy density on $\mathbb{R}$ for $\beta > 0$. -/
theorem integrable_tbaEntropyDensity_tonksGirardeau {beta : ℝ} (hbeta : 0 < beta) (eta : ℝ) :
    MeasureTheory.Integrable (fun lam ↦ tbaEntropyDensity
      (tonksGirardeauParticleDensity beta eta lam) (tonksGirardeauHoleDensity beta eta lam)) := by
  have hdom : MeasureTheory.Integrable (fun lam : ℝ ↦
      (Real.pi⁻¹ * Real.exp (beta * |eta| / 2)) * Real.exp (-(beta / 2) * lam ^ 2)) :=
    (integrable_exp_neg_mul_sq (half_pos hbeta)).const_mul _
  have hcp := continuous_tonksGirardeauParticleDensity beta eta
  have hch : Continuous (tonksGirardeauHoleDensity beta eta) := by
    simp only [tonksGirardeauHoleDensity_def]
    exact continuous_const.div (continuous_const.mul (continuous_const.add
      (Real.continuous_exp.comp (continuous_const.mul
        ((continuous_id.pow 2).sub continuous_const))))) fun _ ↦ by positivity
  have hcont : Continuous (fun lam ↦ tbaEntropyDensity
      (tonksGirardeauParticleDensity beta eta lam) (tonksGirardeauHoleDensity beta eta lam)) := by
    simp only [tbaEntropyDensity_apply]
    exact (((hcp.add hch).mul ((hcp.add hch).log fun _ ↦
      (add_pos (tonksGirardeauParticleDensity_pos _ _ _)
        (tonksGirardeauHoleDensity_pos _ _ _)).ne')).sub
      (hcp.mul (hcp.log fun _ ↦ (tonksGirardeauParticleDensity_pos _ _ _).ne'))).sub
      (hch.mul (hch.log fun _ ↦ (tonksGirardeauHoleDensity_pos _ _ _).ne'))
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun lam ↦ ?_)
  have hn := tbaEntropyDensity_nonneg (tonksGirardeauParticleDensity_pos beta eta lam).le
    (tonksGirardeauHoleDensity_pos beta eta lam).le
  rw [Real.norm_of_nonneg hn, tonksGirardeauParticleDensity_apply, tonksGirardeauHoleDensity_apply,
    show -beta * (lam ^ 2 - eta) = -(beta * (lam ^ 2 - eta)) by ring, tbaEntropyDensity_fermiDirac]
  set u : ℝ := |beta * (lam ^ 2 - eta)|
  have h1 : Real.log (1 + Real.exp (-u)) ≤ Real.exp (-u) := by
    simpa [add_sub_cancel_left] using
      Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp (-u))
  have h2 : u / (1 + Real.exp u) ≤ u * Real.exp (-u) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (Real.exp_pos u) (by linarith)
  have h3 : (1 + u) * Real.exp (-u) ≤ 2 * Real.exp (-u / 2) := by
    have hmul : 1 + u ≤ 2 * Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
    calc (1 + u) * Real.exp (-u) ≤ (2 * Real.exp (u / 2)) * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
      _ = 2 * Real.exp (-u / 2) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  have h4 : -u / 2 ≤ beta * |eta| / 2 + -(beta / 2) * lam ^ 2 := by
    have h1' : beta * (lam ^ 2 - eta) ≤ u := le_abs_self _
    have h2' : beta * eta ≤ beta * |eta| := mul_le_mul_of_nonneg_left (le_abs_self _) hbeta.le
    linarith
  have h5 : Real.exp (-u / 2) ≤ Real.exp (beta * |eta| / 2) * Real.exp (-(beta / 2) * lam ^ 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr h4
  have hcomb : Real.log (1 + Real.exp (-u)) + u / (1 + Real.exp u) ≤
      2 * (Real.exp (beta * |eta| / 2) * Real.exp (-(beta / 2) * lam ^ 2)) := by
    linarith [show (1 + u) * Real.exp (-u) = Real.exp (-u) + u * Real.exp (-u) by ring]
  calc (2 * Real.pi)⁻¹ * (Real.log (1 + Real.exp (-u)) + u / (1 + Real.exp u))
      ≤ (2 * Real.pi)⁻¹ * (2 * (Real.exp (beta * |eta| / 2) *
          Real.exp (-(beta / 2) * lam ^ 2))) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity [Real.pi_pos])
    _ = (Real.pi⁻¹ * Real.exp (beta * |eta| / 2)) * Real.exp (-(beta / 2) * lam ^ 2) := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]

/-- Ratio of hole density to particle density in the Tonks–Girardeau regime:
$\rho_h(\lambda) / \rho(\lambda) = e^{\beta \varepsilon(\lambda)}$ with
$\varepsilon(\lambda) = \lambda^2 - \eta$. -/
theorem tonksGirardeau_hole_div_particle (beta eta lam : ℝ) :
    tonksGirardeauHoleDensity beta eta lam / tonksGirardeauParticleDensity beta eta lam =
      Real.exp (beta * tonksGirardeauPseudoEnergy eta lam) := by
  simp only [tonksGirardeauHoleDensity_apply, tonksGirardeauParticleDensity_apply,
    tonksGirardeauPseudoEnergy_apply]
  set x : ℝ := beta * (lam ^ 2 - eta)
  have hneg : -beta * (lam ^ 2 - eta) = -x := by simp [x]
  rw [hneg, Real.exp_neg]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hexp : Real.exp x ≠ 0 := Real.exp_ne_zero x
  have h1 : 1 + Real.exp x ≠ 0 := by positivity [Real.exp_pos x]
  have h2 : 1 + (Real.exp x)⁻¹ ≠ 0 := by positivity [Real.exp_pos x]
  field_simp [hpi, hexp, h1, h2]
  ring

/-- Zero-temperature ($\beta \to +\infty$) Fermi sea limit inside the Fermi surface
$\lambda^2 < \eta$: $2\pi\rho(\lambda) \to 1$. -/
theorem tendsto_tonksGirardeauParticleDensity_zeroTemp_inside {eta lam : ℝ} (h : lam ^ 2 < eta) :
    Tendsto (fun beta ↦ 2 * Real.pi * tonksGirardeauParticleDensity beta eta lam) atTop (𝓝 1) := by
  have heq : (fun beta ↦ 2 * Real.pi * tonksGirardeauParticleDensity beta eta lam) =
      fun beta ↦ (1 + Real.exp (beta * (lam ^ 2 - eta)))⁻¹ := by
    ext beta
    rw [tonksGirardeauParticleDensity_apply, one_div]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h1 : 1 + Real.exp (beta * (lam ^ 2 - eta)) ≠ 0 := by positivity
    field_simp [hpi, h1]
  rw [heq]
  have hlin : Tendsto (fun beta : ℝ ↦ beta * (lam ^ 2 - eta)) atTop atBot :=
    Tendsto.atTop_mul_const_of_neg (sub_neg.mpr h) tendsto_id
  have hexp : Tendsto (fun beta : ℝ ↦ Real.exp (beta * (lam ^ 2 - eta))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hden : Tendsto (fun beta : ℝ ↦ 1 + Real.exp (beta * (lam ^ 2 - eta))) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hexp
  simpa using hden.inv₀ (by norm_num)

/-- Zero-temperature ($\beta \to +\infty$) Fermi sea limit outside the Fermi surface
$\eta < \lambda^2$: $2\pi\rho(\lambda) \to 0$. -/
theorem tendsto_tonksGirardeauParticleDensity_zeroTemp_outside {eta lam : ℝ} (h : eta < lam ^ 2) :
    Tendsto (fun beta ↦ 2 * Real.pi * tonksGirardeauParticleDensity beta eta lam) atTop (𝓝 0) := by
  have heq : (fun beta ↦ 2 * Real.pi * tonksGirardeauParticleDensity beta eta lam) =
      fun beta ↦ 1 / (1 + Real.exp (beta * (lam ^ 2 - eta))) := by
    ext beta
    rw [tonksGirardeauParticleDensity_apply]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h1 : 1 + Real.exp (beta * (lam ^ 2 - eta)) ≠ 0 := by positivity
    field_simp [hpi, h1]
  rw [heq]
  have hlin : Tendsto (fun beta : ℝ ↦ beta * (lam ^ 2 - eta)) atTop atTop :=
    Tendsto.atTop_mul_const (sub_pos.mpr h) tendsto_id
  have hexp : Tendsto (fun beta : ℝ ↦ Real.exp (beta * (lam ^ 2 - eta))) atTop atTop :=
    Real.tendsto_exp_atTop.comp hlin
  have hden : Tendsto (fun beta : ℝ ↦ 1 + Real.exp (beta * (lam ^ 2 - eta))) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 hexp
  exact tendsto_const_nhds.div_atTop hden

/-- Zero-temperature Fermi-sea normalization $\int_{-\sqrt{\eta}}^{\sqrt{\eta}}
\frac{1}{2\pi}\,d\lambda = \frac{\sqrt{\eta}}{\pi}$ for $\eta \ge 0$. -/
theorem integral_fermiSeaDensity {eta : ℝ} (heta : 0 ≤ eta) :
    ∫ _ in Set.Icc (-Real.sqrt eta) (Real.sqrt eta), (1 / (2 * Real.pi) : ℝ) =
      Real.sqrt eta / Real.pi := by
  have hsqrt : 0 ≤ Real.sqrt eta := by have h := Real.sqrt_le_sqrt heta; rwa [Real.sqrt_zero] at h
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Icc,
    sub_neg_eq_add, ← two_mul, max_eq_left (by positivity)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

/-- Zero-temperature limit ($\beta \to +\infty$) of the Tonks–Girardeau total particle density
for $\eta > 0$: $\lim_{\beta \to +\infty} \int \rho(\lambda)\,d\lambda = \sqrt{\eta} / \pi$. -/
theorem tendsto_totalParticleDensity_zeroTemp {eta : ℝ} (heta : 0 < eta) :
    Tendsto (fun beta : ℝ ↦ totalParticleDensity (tonksGirardeauParticleDensity beta eta))
      atTop (𝓝 (Real.sqrt eta / Real.pi)) := by
  let s := Set.Icc (-Real.sqrt eta) (Real.sqrt eta)
  let limFn : ℝ → ℝ := s.indicator (fun _ ↦ (1 / (2 * Real.pi) : ℝ))
  have hlim_int : ∫ lam, limFn lam = Real.sqrt eta / Real.pi := by
    rw [MeasureTheory.integral_indicator measurableSet_Icc, integral_fermiSeaDensity heta.le]
  let g : ℝ → ℝ := fun lam ↦
    (Set.Icc (-Real.sqrt (eta + 1)) (Real.sqrt (eta + 1))).indicator
        (fun _ ↦ (1 / (2 * Real.pi) : ℝ)) lam +
      (1 / (2 * Real.pi)) * Real.exp eta * Real.exp (-1 * lam ^ 2)
  have hg_int : MeasureTheory.Integrable g :=
    ((MeasureTheory.integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator
      measurableSet_Icc).add ((integrable_exp_neg_mul_sq one_pos).const_mul _)
  have hmeas : ∀ᶠ beta in atTop, MeasureTheory.AEStronglyMeasurable
      (tonksGirardeauParticleDensity beta eta) MeasureTheory.volume :=
    Eventually.of_forall fun beta ↦
      (continuous_tonksGirardeauParticleDensity beta eta).aestronglyMeasurable
  have hbound : ∀ᶠ beta in atTop, ∀ᵐ lam ∂MeasureTheory.volume,
      ‖tonksGirardeauParticleDensity beta eta lam‖ ≤ g lam := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with beta hbeta
    refine Eventually.of_forall fun lam ↦ ?_
    rw [Real.norm_of_nonneg (tonksGirardeauParticleDensity_pos beta eta lam).le,
      tonksGirardeauParticleDensity_apply]
    by_cases hle : lam ^ 2 ≤ eta + 1
    · have hsq : lam ^ 2 ≤ (Real.sqrt (eta + 1)) ^ 2 := by rwa [Real.sq_sqrt (by linarith)]
      have habs : |lam| ≤ Real.sqrt (eta + 1) := by
        simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using sq_le_sq.mp hsq
      have h1 : 1 / (2 * Real.pi * (1 + Real.exp (beta * (lam ^ 2 - eta)))) ≤
          1 / (2 * Real.pi) :=
        one_div_le_one_div_of_le (by positivity [Real.pi_pos]) (le_mul_of_one_le_right
          (by positivity [Real.pi_pos]) (by linarith [Real.exp_pos (beta * (lam ^ 2 - eta))]))
      simp only [g, Set.indicator_of_mem (Set.mem_Icc.mpr (abs_le.mp habs))]
      linarith [show 0 ≤ (1 / (2 * Real.pi)) * Real.exp eta * Real.exp (-1 * lam ^ 2) by
        positivity [Real.pi_pos]]
    · have hpos : 0 < lam ^ 2 - eta := by linarith
      have hexp : Real.exp (lam ^ 2 - eta) ≤ Real.exp (beta * (lam ^ 2 - eta)) :=
        Real.exp_le_exp.mpr (le_mul_of_one_le_left hpos.le hbeta)
      have hle' : 1 / (2 * Real.pi * (1 + Real.exp (beta * (lam ^ 2 - eta)))) ≤
          (1 / (2 * Real.pi)) * Real.exp eta * Real.exp (-1 * lam ^ 2) := by
        calc 1 / (2 * Real.pi * (1 + Real.exp (beta * (lam ^ 2 - eta))))
            ≤ 1 / (2 * Real.pi * Real.exp (lam ^ 2 - eta)) :=
              one_div_le_one_div_of_le (by positivity [Real.pi_pos])
                (mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (lam ^ 2 - eta)])
                  (by positivity [Real.pi_pos]))
          _ = (1 / (2 * Real.pi)) * Real.exp eta * Real.exp (-1 * lam ^ 2) := by
              rw [show lam ^ 2 - eta = -(eta + -1 * lam ^ 2) by ring, Real.exp_neg, Real.exp_add]
              field_simp [Real.pi_ne_zero, Real.exp_ne_zero]
      have hind : 0 ≤ (Set.Icc (-Real.sqrt (eta + 1)) (Real.sqrt (eta + 1))).indicator
          (fun _ ↦ (1 / (2 * Real.pi) : ℝ)) lam :=
        Set.indicator_nonneg (fun _ _ ↦ by positivity [Real.pi_pos]) lam
      dsimp only [g]; linarith
  have hlim : ∀ᵐ lam ∂MeasureTheory.volume,
      Tendsto (fun beta : ℝ ↦ tonksGirardeauParticleDensity beta eta lam)
        atTop (𝓝 (limFn lam)) := by
    have hcnt : ({-Real.sqrt eta, Real.sqrt eta} : Set ℝ).Countable :=
      (Set.countable_singleton _).insert _
    filter_upwards [hcnt.ae_notMem MeasureTheory.volume] with lam hlam
    have hne : lam ^ 2 ≠ eta := by
      intro heq
      have hsq : |lam| = Real.sqrt eta := by rw [← Real.sqrt_sq_eq_abs, heq]
      rcases (abs_eq (Real.sqrt_nonneg eta)).mp hsq with rfl | rfl <;> simp at hlam
    have hcongr : ∀ beta : ℝ, (1 / (2 * Real.pi)) *
        (2 * Real.pi * tonksGirardeauParticleDensity beta eta lam) =
        tonksGirardeauParticleDensity beta eta lam := fun beta ↦ by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have habs : |lam| < Real.sqrt eta := by
        simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_lt_sqrt (sq_nonneg _) hlt
      have hmem : lam ∈ s := (abs_lt.mp habs).imp le_of_lt le_of_lt
      have hsub := ((tendsto_const_nhds (x := (1 / (2 * Real.pi) : ℝ))).mul
        (tendsto_tonksGirardeauParticleDensity_zeroTemp_inside hlt)).congr hcongr
      simpa [limFn, s, hmem] using hsub
    · have hnot : lam ∉ s := by
        intro hmem
        have hsq : lam ^ 2 ≤ (Real.sqrt eta) ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_nonneg (Real.sqrt_nonneg eta)]; exact abs_le.mpr hmem)
        rw [Real.sq_sqrt heta.le] at hsq; linarith
      have hsub := ((tendsto_const_nhds (x := (1 / (2 * Real.pi) : ℝ))).mul
        (tendsto_tonksGirardeauParticleDensity_zeroTemp_outside hgt)).congr hcongr
      simpa [limFn, s, hnot] using hsub
  simpa only [totalParticleDensity_def, hlim_int] using
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence g hmeas hbound hg_int hlim

end Papers.arxiv_2410_20929

end
