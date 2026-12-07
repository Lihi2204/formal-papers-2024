module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Golsa Ghiaasi, Bruno
   Clerckx, "Localized and Distributed Beyond Diagonal Reconfigurable Intelligent Surfaces with
   Lossy Interconnections: Modeling and Optimization", arXiv:2402.05881 (v2),
   https://arxiv.org/abs/2402.05881v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Localized and Distributed BD-RIS System Model and Deterministic Scaling

This module formalizes the MIMO and SISO system models for localized and distributed Beyond
Diagonal Reconfigurable Intelligent Surfaces (BD-RIS) from Section II and
the deterministic achievable received signal power bounds and LoS scaling laws from Section III
of Nerini, Ghiaasi, and Clerckx (`arXiv:2402.05881v2`).

## Main declarations

- `Papers.arxiv_2402_05881.mimoChannel`: effective MIMO channel
  $\mathbf{H} = \mathbf{H}_{RT} + \mathbf{H}_R \boldsymbol{\Theta} \mathbf{H}_T$.
- `Papers.arxiv_2402_05881.localizedChannelR`, `Papers.arxiv_2402_05881.localizedChannelT`,
  `Papers.arxiv_2402_05881.distributedChannelR`, `Papers.arxiv_2402_05881.distributedChannelT`:
  localized and distributed RIS channel decompositions.
- `Papers.arxiv_2402_05881.receivedSignalPower`, `Papers.arxiv_2402_05881.sisoReceivedPower`:
  MIMO and SISO received signal power expressions.
- `Papers.arxiv_2402_05881.singleConnectedMatrix`: diagonal unitary scattering matrix
  $\boldsymbol{\Theta} = \mathrm{diag}(e^{j\theta_1}, \ldots, e^{j\theta_N})$ of a conventional
  single-connected RIS.
- `Papers.arxiv_2402_05881.sisoReceivedPower_singleConnected_le` and
  `Papers.arxiv_2402_05881.exists_singleConnectedMatrix_sisoReceivedPower_eq`: deterministic
  upper bound and achievability of $\left(\sum_n |h_{R,n}| |h_{T,n}|\right)^2$ for
  single-connected RIS.
- `Papers.arxiv_2402_05881.sisoReceivedPower_unitary_le` and
  `Papers.arxiv_2402_05881.exists_symm_unitary_sisoReceivedPower_eq`: deterministic upper bound
  and achievability of $\|\mathbf{h}_R\|_2^2 \|\mathbf{h}_T\|_2^2$ by a symmetric unitary
  scattering matrix for fully-connected BD-RIS.
- `Papers.arxiv_2402_05881.losLocSCPower_eq_losLocFCPower`,
  `Papers.arxiv_2402_05881.losDisSCPower_eq`, `Papers.arxiv_2402_05881.losDisFCPower_eq`:
  closed-form scaling laws under line-of-sight (LoS) small-scale fading.

## Source correspondence

- `main.tex` (`arXiv:2402.05881v2`):
  - Section II (`\label{sec:system}`, `\eqref{eq:H}`, `\eqref{eq:z}`, `\eqref{eq:PR}`):
    `mimoChannel`, `localizedChannelR`, `localizedChannelT`, `distributedChannelR`,
    `distributedChannelT`, `receivedSignalPower`.
  - Section III (`\label{sec:scaling-laws}`, `\eqref{eq:P-Loc-SC-random}`–`\eqref{eq:P-Dis-FC}`,
    Footnote 2): `sisoReceivedPower`, `singleConnectedMatrix`,
    `sisoReceivedPower_singleConnected_le`, `exists_singleConnectedMatrix_sisoReceivedPower_eq`,
    `sisoReceivedPower_unitary_le`, `exists_symm_unitary_sisoReceivedPower_eq`,
    `singleConnected_power_le_fullyConnected_power`, `losLocSCPower_eq_losLocFCPower`,
    `losDisSCPower_eq`, `losDisFCPower_eq`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Section III Proposition 1 and
Section III-D gain inequality notes).
-/

public section

noncomputable section

namespace Papers.arxiv_2402_05881

open Complex Matrix
open scoped ComplexConjugate

/-! ### MIMO and SISO Channel Models (Section II) -/

/-- Effective MIMO wireless channel $\mathbf{H} = \mathbf{H}_{RT} + \mathbf{H}_R \boldsymbol{\Theta}
\mathbf{H}_T$ aided by an $N$-element BD-RIS with scattering matrix $\boldsymbol{\Theta}$. -/
@[expose] def mimoChannel {N_R N_T N : ℕ} (H_RT : Matrix (Fin N_R) (Fin N_T) ℂ)
    (H_R : Matrix (Fin N_R) (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (H_T : Matrix (Fin N) (Fin N_T) ℂ) : Matrix (Fin N_R) (Fin N_T) ℂ :=
  H_RT + H_R * Θ * H_T

theorem mimoChannel_def {N_R N_T N : ℕ} (H_RT : Matrix (Fin N_R) (Fin N_T) ℂ)
    (H_R : Matrix (Fin N_R) (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (H_T : Matrix (Fin N) (Fin N_T) ℂ) :
    mimoChannel H_RT H_R Θ H_T = H_RT + H_R * Θ * H_T :=
  rfl

/-- RIS-to-receiver channel $\mathbf{H}_R^{\mathrm{Loc}} = \sqrt{\rho_R} \widetilde{\mathbf{H}}_R$
for a localized RIS with common path-gain $\rho_R \ge 0$. -/
@[expose] def localizedChannelR {N_R N : ℕ} (ρ_R : ℝ)
    (H_R_tilde : Matrix (Fin N_R) (Fin N) ℂ) : Matrix (Fin N_R) (Fin N) ℂ :=
  (Real.sqrt ρ_R : ℂ) • H_R_tilde

theorem localizedChannelR_def {N_R N : ℕ} (ρ_R : ℝ)
    (H_R_tilde : Matrix (Fin N_R) (Fin N) ℂ) :
    localizedChannelR ρ_R H_R_tilde = (Real.sqrt ρ_R : ℂ) • H_R_tilde :=
  rfl

/-- Transmitter-to-RIS channel
$\mathbf{H}_T^{\mathrm{Loc}} = \sqrt{\rho_T} \widetilde{\mathbf{H}}_T$
for a localized RIS with common path-gain $\rho_T \ge 0$. -/
@[expose] def localizedChannelT {N N_T : ℕ} (ρ_T : ℝ)
    (H_T_tilde : Matrix (Fin N) (Fin N_T) ℂ) : Matrix (Fin N) (Fin N_T) ℂ :=
  (Real.sqrt ρ_T : ℂ) • H_T_tilde

theorem localizedChannelT_def {N N_T : ℕ} (ρ_T : ℝ)
    (H_T_tilde : Matrix (Fin N) (Fin N_T) ℂ) :
    localizedChannelT ρ_T H_T_tilde = (Real.sqrt ρ_T : ℂ) • H_T_tilde :=
  rfl

/-- RIS-to-receiver channel $\mathbf{H}_R^{\mathrm{Dis}} = \widetilde{\mathbf{H}}_R
\mathbf{R}_R^{1/2}$ for a distributed RIS with per-element path-gains $\boldsymbol{\rho}_R$. -/
@[expose] def distributedChannelR {N_R N : ℕ} (ρ_R : Fin N → ℝ)
    (H_R_tilde : Matrix (Fin N_R) (Fin N) ℂ) : Matrix (Fin N_R) (Fin N) ℂ :=
  H_R_tilde * diagonal (fun n ↦ (Real.sqrt (ρ_R n) : ℂ))

theorem distributedChannelR_def {N_R N : ℕ} (ρ_R : Fin N → ℝ)
    (H_R_tilde : Matrix (Fin N_R) (Fin N) ℂ) :
    distributedChannelR ρ_R H_R_tilde =
      H_R_tilde * diagonal (fun n ↦ (Real.sqrt (ρ_R n) : ℂ)) :=
  rfl

/-- Transmitter-to-RIS channel $\mathbf{H}_T^{\mathrm{Dis}} = \mathbf{R}_T^{1/2}
\widetilde{\mathbf{H}}_T$
for a distributed RIS with per-element path-gains $\boldsymbol{\rho}_T$. -/
@[expose] def distributedChannelT {N N_T : ℕ} (ρ_T : Fin N → ℝ)
    (H_T_tilde : Matrix (Fin N) (Fin N_T) ℂ) : Matrix (Fin N) (Fin N_T) ℂ :=
  diagonal (fun n ↦ (Real.sqrt (ρ_T n) : ℂ)) * H_T_tilde

theorem distributedChannelT_def {N N_T : ℕ} (ρ_T : Fin N → ℝ)
    (H_T_tilde : Matrix (Fin N) (Fin N_T) ℂ) :
    distributedChannelT ρ_T H_T_tilde =
      diagonal (fun n ↦ (Real.sqrt (ρ_T n) : ℂ)) * H_T_tilde :=
  rfl

/-- MIMO received signal power $P_R = P_T |\mathbf{g}(\mathbf{H}_{RT} + \mathbf{H}_R
\boldsymbol{\Theta} \mathbf{H}_T)\mathbf{w}|^2$ for transmit power $P_T$, combining vector
$\mathbf{g}$, and precoding vector $\mathbf{w}$. -/
@[expose] def receivedSignalPower {N_R N_T N : ℕ} (P_T : ℝ) (g : Fin N_R → ℂ)
    (H_RT : Matrix (Fin N_R) (Fin N_T) ℂ) (H_R : Matrix (Fin N_R) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H_T : Matrix (Fin N) (Fin N_T) ℂ)
    (w : Fin N_T → ℂ) : ℝ :=
  P_T * ‖dotProduct g (mimoChannel H_RT H_R Θ H_T *ᵥ w)‖ ^ 2

theorem receivedSignalPower_def {N_R N_T N : ℕ} (P_T : ℝ) (g : Fin N_R → ℂ)
    (H_RT : Matrix (Fin N_R) (Fin N_T) ℂ) (H_R : Matrix (Fin N_R) (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H_T : Matrix (Fin N) (Fin N_T) ℂ)
    (w : Fin N_T → ℂ) :
    receivedSignalPower P_T g H_RT H_R Θ H_T w =
      P_T * ‖dotProduct g (mimoChannel H_RT H_R Θ H_T *ᵥ w)‖ ^ 2 :=
  rfl

/-- SISO received signal power $P_R = |\mathbf{h}_R^T \boldsymbol{\Theta} \mathbf{h}_T|^2$
with obstructed direct link ($\mathbf{H}_{RT} = \mathbf{0}$) and unit transmit power ($P_T = 1$). -/
@[expose] def sisoReceivedPower {N : ℕ} (h_R : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (h_T : Fin N → ℂ) : ℝ :=
  ‖dotProduct h_R (Θ *ᵥ h_T)‖ ^ 2

theorem sisoReceivedPower_def {N : ℕ} (h_R : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (h_T : Fin N → ℂ) :
    sisoReceivedPower h_R Θ h_T = ‖dotProduct h_R (Θ *ᵥ h_T)‖ ^ 2 :=
  rfl

/-- Equivalence between the $N_R = N_T = 1$, $P_T = 1$, $\mathbf{H}_{RT} = \mathbf{0}$
specialization of `receivedSignalPower` and `sisoReceivedPower`. -/
theorem receivedSignalPower_siso_eq {N : ℕ} (h_R : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (h_T : Fin N → ℂ) :
    receivedSignalPower 1 (fun _ : Fin 1 ↦ 1) 0 (Matrix.of fun _ ↦ h_R) Θ
      (Matrix.of fun n _ ↦ h_T n) (fun _ : Fin 1 ↦ 1) =
      sisoReceivedPower h_R Θ h_T := by
  simp only [receivedSignalPower, sisoReceivedPower, mimoChannel, zero_add, one_mul]
  congr 2
  simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, one_mul, mul_one, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-! ### Single-Connected RIS Scattering Matrix and Power Optimality -/

/-- Scattering matrix $\boldsymbol{\Theta} = \mathrm{diag}(e^{j\theta_1}, \ldots, e^{j\theta_N})$
of a single-connected (conventional) RIS with phase shifts
$\theta_1, \ldots, \theta_N \in \mathbb{R}$. -/
@[expose] def singleConnectedMatrix {N : ℕ} (θ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  diagonal (fun n ↦ Complex.exp ((θ n : ℂ) * I))

theorem singleConnectedMatrix_def {N : ℕ} (θ : Fin N → ℝ) :
    singleConnectedMatrix θ = diagonal (fun n ↦ Complex.exp ((θ n : ℂ) * I)) :=
  rfl

@[simp]
theorem singleConnectedMatrix_apply_self {N : ℕ} (θ : Fin N → ℝ) (n : Fin N) :
    singleConnectedMatrix θ n n = Complex.exp ((θ n : ℂ) * I) := by
  simp [singleConnectedMatrix]

@[simp]
theorem singleConnectedMatrix_apply_ne {N : ℕ} (θ : Fin N → ℝ) {n m : Fin N} (h : n ≠ m) :
    singleConnectedMatrix θ n m = 0 := by
  simp [singleConnectedMatrix, h]

/-- Every single-connected RIS scattering matrix is symmetric. -/
theorem singleConnectedMatrix_isSymm {N : ℕ} (θ : Fin N → ℝ) :
    (singleConnectedMatrix θ).IsSymm := by
  simp [singleConnectedMatrix]

/-- Every single-connected RIS scattering matrix is diagonal. -/
theorem singleConnectedMatrix_isDiag {N : ℕ} (θ : Fin N → ℝ) :
    Matrix.IsDiag (singleConnectedMatrix θ) :=
  Matrix.isDiag_diagonal _

/-- Every single-connected RIS scattering matrix is unitary. -/
theorem singleConnectedMatrix_mem_unitaryGroup {N : ℕ} (θ : Fin N → ℝ) :
    singleConnectedMatrix θ ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change singleConnectedMatrix θ * (singleConnectedMatrix θ)ᴴ = 1
  rw [singleConnectedMatrix, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  ext i
  rw [Pi.star_apply, Complex.star_def, ← Complex.exp_conj]
  simp [← Complex.exp_add]

/-- SISO received power achieved by a single-connected RIS with phase vector
$\boldsymbol{\theta}$. -/
theorem sisoReceivedPower_singleConnected {N : ℕ} (h_R : Fin N → ℂ) (θ : Fin N → ℝ)
    (h_T : Fin N → ℂ) :
    sisoReceivedPower h_R (singleConnectedMatrix θ) h_T =
      ‖∑ n : Fin N, h_R n * Complex.exp ((θ n : ℂ) * I) * h_T n‖ ^ 2 := by
  simp only [sisoReceivedPower, singleConnectedMatrix, dotProduct, mulVec_diagonal]
  congr 2
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Upper bound on the SISO received power of any single-connected RIS:
$P_R \le \left(\sum_{n=1}^N |[\mathbf{h}_R]_n| |[\mathbf{h}_T]_n|\right)^2$. -/
theorem sisoReceivedPower_singleConnected_le {N : ℕ} (h_R : Fin N → ℂ) (θ : Fin N → ℝ)
    (h_T : Fin N → ℂ) :
    sisoReceivedPower h_R (singleConnectedMatrix θ) h_T ≤
      (∑ n : Fin N, ‖h_R n‖ * ‖h_T n‖) ^ 2 := by
  rw [sisoReceivedPower_singleConnected]
  have htri :
      ‖∑ n : Fin N, h_R n * Complex.exp ((θ n : ℂ) * I) * h_T n‖ ≤
        ∑ n : Fin N, ‖h_R n‖ * ‖h_T n‖ := by
    calc
      ‖∑ n : Fin N, h_R n * Complex.exp ((θ n : ℂ) * I) * h_T n‖
          ≤ ∑ n : Fin N, ‖h_R n * Complex.exp ((θ n : ℂ) * I) * h_T n‖ :=
        norm_sum_le _ _
      _ = ∑ n : Fin N, ‖h_R n‖ * ‖h_T n‖ := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact pow_le_pow_left₀ (norm_nonneg _) htri 2

/-- Achievability of the coherent-combining upper bound
$P_R^{\mathrm{SC}} = \left(\sum_{n=1}^N |[\mathbf{h}_R]_n| |[\mathbf{h}_T]_n|\right)^2$
by choosing $\theta_n = -(\arg([\mathbf{h}_R]_n) + \arg([\mathbf{h}_T]_n))$. -/
theorem exists_singleConnectedMatrix_sisoReceivedPower_eq {N : ℕ}
    (h_R h_T : Fin N → ℂ) :
    ∃ θ : Fin N → ℝ,
      sisoReceivedPower h_R (singleConnectedMatrix θ) h_T =
        (∑ n : Fin N, ‖h_R n‖ * ‖h_T n‖) ^ 2 := by
  refine ⟨fun n ↦ -(Complex.arg (h_R n) + Complex.arg (h_T n)), ?_⟩
  rw [sisoReceivedPower_singleConnected]
  have hterm : ∀ n : Fin N,
      h_R n * Complex.exp (((-(Complex.arg (h_R n) + Complex.arg (h_T n)) : ℝ) : ℂ) * I) *
        h_T n = ((‖h_R n‖ * ‖h_T n‖ : ℝ) : ℂ) := by
    intro n
    have hr := Complex.norm_mul_exp_arg_mul_I (h_R n)
    have ht := Complex.norm_mul_exp_arg_mul_I (h_T n)
    calc
      h_R n * Complex.exp (((-(Complex.arg (h_R n) + Complex.arg (h_T n)) : ℝ) : ℂ) * I) *
          h_T n
          = (↑‖h_R n‖ * Complex.exp (↑(Complex.arg (h_R n)) * I)) *
              Complex.exp (((-(Complex.arg (h_R n) + Complex.arg (h_T n)) : ℝ) : ℂ) * I) *
              (↑‖h_T n‖ * Complex.exp (↑(Complex.arg (h_T n)) * I)) := by
            rw [hr, ht]
      _ = ↑(‖h_R n‖ * ‖h_T n‖) *
            (Complex.exp (↑(Complex.arg (h_R n)) * I) *
              Complex.exp (((-(Complex.arg (h_R n) + Complex.arg (h_T n)) : ℝ) : ℂ) * I) *
              Complex.exp (↑(Complex.arg (h_T n)) * I)) := by
            push_cast
            ring
      _ = ↑(‖h_R n‖ * ‖h_T n‖) * Complex.exp 0 := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 2
            push_cast
            ring
      _ = ((‖h_R n‖ * ‖h_T n‖ : ℝ) : ℂ) := by simp
  simp_rw [hterm, ← Complex.ofReal_sum, Complex.norm_of_nonneg
    (Finset.sum_nonneg fun n _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]

/-! ### Fully-Connected BD-RIS Scattering Matrix and Power Optimality -/

/-- Upper bound on SISO received power for any unitary scattering matrix
$\boldsymbol{\Theta} \in U(N)$:
$P_R \le \|\mathbf{h}_R\|_2^2 \|\mathbf{h}_T\|_2^2$. -/
theorem sisoReceivedPower_unitary_le {N : ℕ} (h_R : Fin N → ℂ)
    {Θ : Matrix (Fin N) (Fin N) ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (h_T : Fin N → ℂ) :
    sisoReceivedPower h_R Θ h_T ≤
      (∑ n : Fin N, ‖h_R n‖ ^ 2) * (∑ n : Fin N, ‖h_T n‖ ^ 2) := by
  rw [sisoReceivedPower]
  have hcs : ‖dotProduct h_R (Θ *ᵥ h_T)‖ ^ 2 ≤
      (∑ n : Fin N, ‖h_R n‖ ^ 2) * (∑ n : Fin N, ‖(Θ *ᵥ h_T) n‖ ^ 2) := by
    have h1 : ‖∑ n : Fin N, h_R n * (Θ *ᵥ h_T) n‖ ≤
        ∑ n : Fin N, ‖h_R n‖ * ‖(Θ *ᵥ h_T) n‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ (norm_mul _ _).le)
    have h2 : (∑ n : Fin N, ‖h_R n‖ * ‖(Θ *ᵥ h_T) n‖) ^ 2 ≤
        (∑ n : Fin N, ‖h_R n‖ ^ 2) * (∑ n : Fin N, ‖(Θ *ᵥ h_T) n‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun n ↦ ‖h_R n‖) (fun n ↦ ‖(Θ *ᵥ h_T) n‖)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have hunit : ∑ n : Fin N, ‖(Θ *ᵥ h_T) n‖ ^ 2 = ∑ n : Fin N, ‖h_T n‖ ^ 2 := by
    have hnorm_sq : ∀ z : Fin N → ℂ,
        ((∑ n : Fin N, ‖z n‖ ^ 2 : ℝ) : ℂ) = star z ⬝ᵥ z := by
      intro z
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum,
        Complex.ofReal_pow]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hU : Θᴴ * Θ = 1 := (Matrix.mem_unitaryGroup_iff').1 hΘ
    have hdot : star (Θ *ᵥ h_T) ⬝ᵥ (Θ *ᵥ h_T) = star h_T ⬝ᵥ h_T := by
      calc
        star (Θ *ᵥ h_T) ⬝ᵥ (Θ *ᵥ h_T)
            = (star h_T ᵥ* Θᴴ) ⬝ᵥ (Θ *ᵥ h_T) := by rw [Matrix.star_mulVec]
        _ = star h_T ⬝ᵥ (Θᴴ *ᵥ (Θ *ᵥ h_T)) := by rw [← Matrix.dotProduct_mulVec]
        _ = star h_T ⬝ᵥ ((Θᴴ * Θ) *ᵥ h_T) := by rw [Matrix.mulVec_mulVec]
        _ = star h_T ⬝ᵥ h_T := by rw [hU, Matrix.one_mulVec]
    have hcast :
        ((∑ n : Fin N, ‖(Θ *ᵥ h_T) n‖ ^ 2 : ℝ) : ℂ) =
          ((∑ n : Fin N, ‖h_T n‖ ^ 2 : ℝ) : ℂ) := by
      rw [hnorm_sq, hnorm_sq, hdot]
    exact Complex.ofReal_injective hcast
  rw [hunit] at hcs
  exact hcs

private lemma exists_unitaryGroup_col_zero_eq {N : ℕ} [NeZero N] (v : Fin N → ℂ)
    (hv : ∑ n : Fin N, ‖v n‖ ^ 2 = 1) :
    ∃ U : Matrix.unitaryGroup (Fin N) ℂ, (U : Matrix (Fin N) (Fin N) ℂ) *ᵥ Pi.single 0 1 = v := by
  classical
  let vE : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 v
  have hvE : ‖vE‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [vE, hv]
  have hortho : Orthonormal ℂ (({(0 : Fin N)} : Set (Fin N)).domRestrict fun _ ↦ vE) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_singleton_iff] at hi hj
    have hsub : (⟨i, hi⟩ : ({(0 : Fin N)} : Set (Fin N))) = ⟨j, hj⟩ :=
      Subtype.ext (hi.trans hj.symm)
    rw [hsub]
    simp [inner_self_eq_norm_sq_to_K, hvE]
  obtain ⟨b, hb⟩ := hortho.exists_orthonormalBasis_extension_of_card_eq
    (by simp)
  have hb0 : b 0 = vE := hb 0 (Set.mem_singleton 0)
  let U : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦ b j i
  have hU_unit : U ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    have hij : inner ℂ (b i) (b j) = if i = j then 1 else 0 :=
      orthonormal_iff_ite.1 b.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hij
    simpa [U, Matrix.mul_apply, dotProduct, mul_comm, Matrix.one_apply] using hij
  refine ⟨⟨U, hU_unit⟩, ?_⟩
  ext i
  have hcol : (U *ᵥ Pi.single (0 : Fin N) (1 : ℂ)) i = b 0 i := by
    simp [U, mulVec]
  rw [hcol, hb0]

private lemma exists_symm_unitary_mulVec_eq {N : ℕ} [NeZero N] (v w : Fin N → ℂ)
    (hv : ∑ n : Fin N, ‖v n‖ ^ 2 = 1) (hw : ∑ n : Fin N, ‖w n‖ ^ 2 = 1) :
    ∃ Θ : Matrix (Fin N) (Fin N) ℂ,
      Θ.IsSymm ∧ Θ ∈ Matrix.unitaryGroup (Fin N) ℂ ∧ Θ *ᵥ v = w := by
  obtain ⟨U, hU⟩ := exists_unitaryGroup_col_zero_eq v hv
  let y : Fin N → ℂ := (U : Matrix (Fin N) (Fin N) ℂ)ᵀ *ᵥ w
  have hy_norm : ∑ n : Fin N, ‖y n‖ ^ 2 = 1 := by
    have hUt_unit : (U : Matrix (Fin N) (Fin N) ℂ)ᵀ ∈ Matrix.unitaryGroup (Fin N) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      have hUU : (U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ = 1 :=
        (Matrix.mem_unitaryGroup_iff).1 U.2
      calc
        ((U : Matrix (Fin N) (Fin N) ℂ)ᵀ)ᴴ * (U : Matrix (Fin N) (Fin N) ℂ)ᵀ
            = ((U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ)ᵀ := by
              rw [Matrix.transpose_mul, Matrix.conjTranspose_transpose,
                Matrix.transpose_conjTranspose]
        _ = 1 := by rw [hUU, Matrix.transpose_one]
    have hnorm_sq : ∀ z : Fin N → ℂ,
        ((∑ n : Fin N, ‖z n‖ ^ 2 : ℝ) : ℂ) = star z ⬝ᵥ z := by
      intro z
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum,
        Complex.ofReal_pow]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hdot : star y ⬝ᵥ y = star w ⬝ᵥ w := by
      have hUtH : ((U : Matrix (Fin N) (Fin N) ℂ)ᵀ)ᴴ * (U : Matrix (Fin N) (Fin N) ℂ)ᵀ = 1 :=
        (Matrix.mem_unitaryGroup_iff').1 hUt_unit
      calc
        star y ⬝ᵥ y
            = (star w ᵥ* ((U : Matrix (Fin N) (Fin N) ℂ)ᵀ)ᴴ) ⬝ᵥ
                ((U : Matrix (Fin N) (Fin N) ℂ)ᵀ *ᵥ w) := by
              rw [Matrix.star_mulVec]
        _ = star w ⬝ᵥ (((U : Matrix (Fin N) (Fin N) ℂ)ᵀ)ᴴ *ᵥ
              ((U : Matrix (Fin N) (Fin N) ℂ)ᵀ *ᵥ w)) := by
              rw [← Matrix.dotProduct_mulVec]
        _ = star w ⬝ᵥ
              ((((U : Matrix (Fin N) (Fin N) ℂ)ᵀ)ᴴ * (U : Matrix (Fin N) (Fin N) ℂ)ᵀ) *ᵥ w) := by
              rw [Matrix.mulVec_mulVec]
        _ = star w ⬝ᵥ w := by rw [hUtH, Matrix.one_mulVec]
    exact Complex.ofReal_injective (by rw [hnorm_sq, hdot, ← hnorm_sq, hw])
  obtain ⟨S, hS_symm, hS_unit, hS_mul⟩ : ∃ S : Matrix (Fin N) (Fin N) ℂ,
      S.IsSymm ∧ S ∈ Matrix.unitaryGroup (Fin N) ℂ ∧ S *ᵥ Pi.single 0 1 = y := by
    rcases N with _ | M
    · exact absurd rfl (NeZero.ne 0)
    · rcases M with _ | K
      · refine ⟨diagonal (fun _ ↦ y 0), by simp, ?_, ?_⟩
        · rw [Matrix.mem_unitaryGroup_iff']
          ext i j
          fin_cases i; fin_cases j
          have hy0 : ‖y 0‖ ^ 2 = 1 := by simpa using hy_norm
          have hmul : star (y 0) * y 0 = 1 := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            exact_mod_cast hy0
          simpa using hmul
        · ext i
          fin_cases i
          simp
      · let tail : Fin (K + 1) → ℂ := fun k ↦ y k.succ
        let r : ℝ := Real.sqrt (∑ k : Fin (K + 1), ‖tail k‖ ^ 2)
        have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
        have hy_split : ‖y 0‖ ^ 2 + r ^ 2 = 1 := by
          have hsum : ∑ n : Fin (K + 2), ‖y n‖ ^ 2 =
              ‖y 0‖ ^ 2 + ∑ k : Fin (K + 1), ‖tail k‖ ^ 2 := by
            rw [Fin.sum_univ_succ]
          have hsq : r ^ 2 = ∑ k : Fin (K + 1), ‖tail k‖ ^ 2 :=
            Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
          linarith
        let q : Fin (K + 1) → ℂ :=
          if hr : r = 0 then Pi.single 0 1 else (r⁻¹ : ℂ) • tail
        have hq_norm : ∑ k : Fin (K + 1), ‖q k‖ ^ 2 = 1 := by
          by_cases hr : r = 0
          · simp [q, hr, Pi.single_apply, apply_ite norm]
          · have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr)
            have htail_sq : ∑ k : Fin (K + 1), ‖tail k‖ ^ 2 = r ^ 2 :=
              (Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)).symm
            simp only [q, hr, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, norm_mul,
              norm_inv, mul_pow, ← Finset.mul_sum, htail_sq]
            field_simp [hr_pos.ne']
            simp
        have htail_eq : (r : ℂ) • q = tail := by
          by_cases hr : r = 0
          · have hsum0 : ∑ k : Fin (K + 1), ‖tail k‖ ^ 2 = 0 := by
              have hsq : r ^ 2 = ∑ k : Fin (K + 1), ‖tail k‖ ^ 2 :=
                Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
              simpa [hr] using hsq.symm
            ext k
            have hk0 : ‖tail k‖ ^ 2 = 0 :=
              Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _) |>.1 hsum0 k
                (Finset.mem_univ k)
            have hk : tail k = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hk0)
            simp [hr, hk]
          · ext k
            simp only [q, hr, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
            have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
            field_simp [hrc]
        obtain ⟨V, hV⟩ := exists_unitaryGroup_col_zero_eq q hq_norm
        let M2 : Matrix (Fin (K + 2)) (Fin (K + 2)) ℂ :=
          Matrix.of fun i j ↦
            if i = 0 ∧ j = 0 then y 0
            else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (r : ℂ)
            else if i = 1 ∧ j = 1 then -star (y 0)
            else if i = j then 1
            else 0
        have hM2_symm : M2.IsSymm := by
          ext i j
          simp only [Matrix.transpose_apply, M2]
          by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0 <;>
            by_cases hi1 : i = 1 <;> by_cases hj1 : j = 1 <;>
            simp [hi0, hj0, hi1, hj1, eq_comm, or_comm]
        have hsucc2_ne_zero : ∀ x : Fin K, x.succ.succ ≠ (0 : Fin (K + 2)) :=
          fun x ↦ Fin.succ_ne_zero _
        have hsucc2_ne_one : ∀ x : Fin K, x.succ.succ ≠ (1 : Fin (K + 2)) :=
          fun x h ↦ Fin.succ_ne_zero x (@Fin.succ_injective (K + 1) _ _ h)
        have hM2_00 : M2 0 0 = y 0 := by simp [M2]
        have hM2_01 : M2 0 1 = (r : ℂ) := by
          change M2 0 (0 : Fin (K + 1)).succ = (r : ℂ)
          simp [M2]
        have hM2_10 : M2 1 0 = (r : ℂ) := by
          change M2 (0 : Fin (K + 1)).succ 0 = (r : ℂ)
          simp [M2]
        have hM2_11 : M2 1 1 = -star (y 0) := by
          change M2 (0 : Fin (K + 1)).succ (0 : Fin (K + 1)).succ = -star (y 0)
          simp [M2]
        have hM2_0s : ∀ k : Fin K, M2 0 k.succ.succ = 0 := fun k ↦ by
          have h0s : k.succ.succ ≠ (0 : Fin (K + 2)) := hsucc2_ne_zero k
          have h1s : k.succ.succ ≠ (1 : Fin (K + 2)) := hsucc2_ne_one k
          simp [M2, h0s.symm, h1s]
        have hM2_1s : ∀ k : Fin K, M2 1 k.succ.succ = 0 := fun k ↦ by
          have h1s : k.succ.succ ≠ (1 : Fin (K + 2)) := hsucc2_ne_one k
          simp [M2, h1s.symm, h1s]
        have hM2_s0 : ∀ k : Fin K, M2 k.succ.succ 0 = 0 := fun k ↦ by
          rw [← hM2_symm.apply, hM2_0s]
        have hM2_s1 : ∀ k : Fin K, M2 k.succ.succ 1 = 0 := fun k ↦ by
          rw [← hM2_symm.apply, hM2_1s]
        have hM2_ss : ∀ a b : Fin K,
            M2 a.succ.succ b.succ.succ = if a = b then 1 else 0 := fun a b ↦ by
          have ha0 := hsucc2_ne_zero a
          have ha1 := hsucc2_ne_one a
          have hb0 := hsucc2_ne_zero b
          have hb1 := hsucc2_ne_one b
          have heq : (a.succ.succ = b.succ.succ) ↔ a = b := by
            simp [Fin.succ_inj]
          simp [M2, ha0, ha1, hb0, hb1, heq]
        have hM2_unit : M2 ∈ Matrix.unitaryGroup (Fin (K + 2)) ℂ := by
          rw [Matrix.mem_unitaryGroup_iff']
          ext i j
          have hy0_mul : star (y 0) * y 0 + (r : ℂ) * (r : ℂ) = 1 := by
            have h1 : star (y 0) * y 0 = ((‖y 0‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            rw [h1]
            have hsq : ‖y 0‖ ^ 2 + r * r = 1 := by linarith [hy_split]
            exact_mod_cast hsq
          rw [Matrix.mul_apply]
          have hsum_split : ∀ f : Fin (K + 2) → ℂ,
              ∑ k : Fin (K + 2), f k = f 0 + f 1 + ∑ k : Fin K, f k.succ.succ := by
            intro f
            rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
            simp [add_assoc]
          rw [hsum_split]
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
          · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
            · change star (M2 0 0) * M2 0 0 + star (M2 1 0) * M2 1 0 +
                ∑ k : Fin K, star (M2 k.succ.succ 0) * M2 k.succ.succ 0 = 1
              rw [hM2_00, hM2_10]
              have hzero : ∑ k : Fin K, star (M2 k.succ.succ 0) * M2 k.succ.succ 0 = 0 :=
                Finset.sum_eq_zero fun k _ ↦ by rw [hM2_s0]; simp
              rw [hzero, add_zero]
              simpa using hy0_mul
            · rcases Fin.eq_zero_or_eq_succ j' with rfl | ⟨j'', rfl⟩
              · change star (M2 0 0) * M2 0 1 + star (M2 1 0) * M2 1 1 +
                  ∑ k : Fin K, star (M2 k.succ.succ 0) * M2 k.succ.succ 1 = 0
                simp [hM2_00, hM2_01, hM2_10, hM2_11, hM2_s0]
                ring
              · change star (M2 0 0) * M2 0 j''.succ.succ +
                  star (M2 1 0) * M2 1 j''.succ.succ +
                  ∑ k : Fin K, star (M2 k.succ.succ 0) * M2 k.succ.succ j''.succ.succ = 0
                simp [hM2_0s, hM2_1s, hM2_s0]
          · rcases Fin.eq_zero_or_eq_succ i' with rfl | ⟨i'', rfl⟩
            · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
              · change star (M2 0 1) * M2 0 0 + star (M2 1 1) * M2 1 0 +
                  ∑ k : Fin K, star (M2 k.succ.succ 1) * M2 k.succ.succ 0 = 0
                simp [hM2_00, hM2_01, hM2_10, hM2_11, hM2_s0]
                ring
              · rcases Fin.eq_zero_or_eq_succ j' with rfl | ⟨j'', rfl⟩
                · change star (M2 0 1) * M2 0 1 + star (M2 1 1) * M2 1 1 +
                    ∑ k : Fin K, star (M2 k.succ.succ 1) * M2 k.succ.succ 1 = 1
                  rw [hM2_01, hM2_11]
                  have hzero : ∑ k : Fin K, star (M2 k.succ.succ 1) * M2 k.succ.succ 1 = 0 :=
                    Finset.sum_eq_zero fun k _ ↦ by rw [hM2_s1]; simp
                  rw [hzero, add_zero]
                  have hstar : star (r : ℂ) * (r : ℂ) + star (-star (y 0)) * (-star (y 0)) =
                      star (y 0) * y 0 + (r : ℂ) * (r : ℂ) := by
                    rw [star_neg, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
                    ring
                  rw [hstar, hy0_mul]
                · change star (M2 0 1) * M2 0 j''.succ.succ +
                    star (M2 1 1) * M2 1 j''.succ.succ +
                    ∑ k : Fin K, star (M2 k.succ.succ 1) * M2 k.succ.succ j''.succ.succ = 0
                  simp [hM2_0s, hM2_1s, hM2_s1]
            · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
              · change star (M2 0 i''.succ.succ) * M2 0 0 +
                  star (M2 1 i''.succ.succ) * M2 1 0 +
                  ∑ k : Fin K, star (M2 k.succ.succ i''.succ.succ) * M2 k.succ.succ 0 = 0
                simp [hM2_0s, hM2_1s, hM2_s0]
              · rcases Fin.eq_zero_or_eq_succ j' with rfl | ⟨j'', rfl⟩
                · change star (M2 0 i''.succ.succ) * M2 0 1 +
                    star (M2 1 i''.succ.succ) * M2 1 1 +
                    ∑ k : Fin K, star (M2 k.succ.succ i''.succ.succ) * M2 k.succ.succ 1 = 0
                  simp [hM2_0s, hM2_1s, hM2_s1]
                · change star (M2 0 i''.succ.succ) * M2 0 j''.succ.succ +
                    star (M2 1 i''.succ.succ) * M2 1 j''.succ.succ +
                    ∑ k : Fin K,
                      star (M2 k.succ.succ i''.succ.succ) * M2 k.succ.succ j''.succ.succ =
                    if i''.succ.succ = j''.succ.succ then 1 else 0
                  simp only [hM2_0s, hM2_1s, star_zero, zero_mul, add_zero, zero_add, hM2_ss,
                    Fin.succ_inj]
                  by_cases hij : i'' = j''
                  · subst hij
                    rw [Finset.sum_eq_single i'']
                    · simp
                    · intro k _ hki; simp [hki]
                    · intro hi_mem; exact absurd (Finset.mem_univ i'') hi_mem
                  · rw [Finset.sum_eq_zero]
                    · simp [hij]
                    · intro k _
                      by_cases hki : k = i''
                      · subst hki; simp [hij]
                      · simp [hki]
        let Vhat : Matrix (Fin (K + 2)) (Fin (K + 2)) ℂ :=
          Matrix.of fun i j ↦
            Fin.cases (Fin.cases (1 : ℂ) (fun _ ↦ 0) j)
              (fun i' ↦ Fin.cases (0 : ℂ)
                (fun j' ↦ (V : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ) i' j') j) i
        have hVhat_00 : Vhat 0 0 = 1 := by simp [Vhat]
        have hVhat_0s : ∀ k : Fin (K + 1), Vhat 0 k.succ = 0 := fun k ↦ by simp [Vhat]
        have hVhat_s0 : ∀ k : Fin (K + 1), Vhat k.succ 0 = 0 := fun k ↦ by simp [Vhat]
        have hVhat_ss : ∀ a b : Fin (K + 1),
            Vhat a.succ b.succ = (V : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ) a b :=
          fun a b ↦ by simp [Vhat]
        have hVhat_unit : Vhat ∈ Matrix.unitaryGroup (Fin (K + 2)) ℂ := by
          rw [Matrix.mem_unitaryGroup_iff']
          ext i j
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
          · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
            · change star (Vhat 0 0) * Vhat 0 0 +
                ∑ k : Fin (K + 1), star (Vhat k.succ 0) * Vhat k.succ 0 = 1
              simp [hVhat_00, hVhat_s0]
            · change star (Vhat 0 0) * Vhat 0 j'.succ +
                ∑ k : Fin (K + 1), star (Vhat k.succ 0) * Vhat k.succ j'.succ = 0
              simp [hVhat_0s, hVhat_s0]
          · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
            · change star (Vhat 0 i'.succ) * Vhat 0 0 +
                ∑ k : Fin (K + 1), star (Vhat k.succ i'.succ) * Vhat k.succ 0 = 0
              simp [hVhat_0s, hVhat_s0]
            · have hVH : ((V : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ)ᴴ *
                  (V : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ)) i' j' =
                  (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ) i' j' :=
                congrFun (congrFun ((Matrix.mem_unitaryGroup_iff').1 V.2) i') j'
              change star (Vhat 0 i'.succ) * Vhat 0 j'.succ +
                ∑ k : Fin (K + 1), star (Vhat k.succ i'.succ) * Vhat k.succ j'.succ =
                if i'.succ = j'.succ then 1 else 0
              simp only [hVhat_0s, star_zero, zero_mul, zero_add, hVhat_ss, Fin.succ_inj]
              simpa [Matrix.mul_apply, Matrix.one_apply] using hVH
        let S : Matrix (Fin (K + 2)) (Fin (K + 2)) ℂ := Vhat * M2 * Vhatᵀ
        refine ⟨S, ?_, ?_, ?_⟩
        · dsimp [S]
          rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            hM2_symm.eq, Matrix.mul_assoc]
        · have hVhatT_unit : Vhatᵀ ∈ Matrix.unitaryGroup (Fin (K + 2)) ℂ := by
            rw [Matrix.mem_unitaryGroup_iff]
            have hVV : Vhatᴴ * Vhat = 1 := (Matrix.mem_unitaryGroup_iff').1 hVhat_unit
            calc
              Vhatᵀ * (Vhatᵀ)ᴴ = (Vhatᴴ * Vhat)ᵀ := by
                rw [Matrix.transpose_mul, Matrix.conjTranspose_transpose,
                  Matrix.transpose_conjTranspose]
              _ = 1 := by rw [hVV, Matrix.transpose_one]
          exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hVhat_unit hM2_unit) hVhatT_unit
        · have hVhatT_e0 : Vhatᵀ *ᵥ Pi.single (0 : Fin (K + 2)) (1 : ℂ) = Pi.single 0 1 := by
            ext i
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
            · simp [hVhat_00, mulVec]
            · simp [hVhat_0s, mulVec]
          have hM2_e0 : M2 *ᵥ Pi.single (0 : Fin (K + 2)) (1 : ℂ) =
              Fin.cases (y 0) (fun k ↦ if k = 0 then (r : ℂ) else 0) := by
            ext i
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
            · simp [hM2_00, mulVec]
            · rcases Fin.eq_zero_or_eq_succ i' with rfl | ⟨i'', rfl⟩
              · change (M2 *ᵥ Pi.single 0 1) 1 = (r : ℂ)
                simp [hM2_10, mulVec]
              · change (M2 *ᵥ Pi.single 0 1) i''.succ.succ = 0
                simp [hM2_s0, mulVec]
          have hVhat_mul : Vhat *ᵥ (M2 *ᵥ Pi.single (0 : Fin (K + 2)) (1 : ℂ)) = y := by
            ext i
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
            · change ∑ k : Fin (K + 2), Vhat 0 k * (M2 *ᵥ Pi.single 0 1) k = y 0
              rw [Fin.sum_univ_succ, hVhat_00, hM2_e0]
              simp [hVhat_0s]
            · change ∑ k : Fin (K + 2), Vhat i'.succ k * (M2 *ᵥ Pi.single 0 1) k = y i'.succ
              rw [Fin.sum_univ_succ, hVhat_s0, zero_mul, zero_add, hM2_e0]
              have hcol0 : (V *ᵥ Pi.single (0 : Fin (K + 1)) (1 : ℂ)) i' = q i' :=
                congrFun hV i'
              have htail_i : tail i' = y i'.succ := rfl
              rw [← htail_i, ← htail_eq, Pi.smul_apply, smul_eq_mul, ← hcol0, mulVec]
              simp [hVhat_ss]
              ring
          dsimp [S]
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            hVhatT_e0, hVhat_mul]
  let Θ : Matrix (Fin N) (Fin N) ℂ :=
    (U : Matrix (Fin N) (Fin N) ℂ).map star * S * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ
  refine ⟨Θ, ?_, ?_, ?_⟩
  · dsimp [Θ]
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hS_symm.eq, Matrix.mul_assoc]
    have hconj_t : ((U : Matrix (Fin N) (Fin N) ℂ)ᴴ)ᵀ =
        (U : Matrix (Fin N) (Fin N) ℂ).map star := by
      ext i j; rfl
    have hconj_map : ((U : Matrix (Fin N) (Fin N) ℂ).map star)ᵀ =
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
      ext i j; rfl
    rw [hconj_t]
    congr 2
  · have hUconj_unit : (U : Matrix (Fin N) (Fin N) ℂ).map star ∈ Matrix.unitaryGroup (Fin N) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      have hUU : (U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ = 1 :=
        (Matrix.mem_unitaryGroup_iff).1 U.2
      have hmap : ((U : Matrix (Fin N) (Fin N) ℂ).map star) *
          ((U : Matrix (Fin N) (Fin N) ℂ).map star)ᴴ =
          ((U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ).map star := by
        ext i j
        simp [Matrix.mul_apply]
      change (U : Matrix (Fin N) (Fin N) ℂ).map star *
        ((U : Matrix (Fin N) (Fin N) ℂ).map star)ᴴ = 1
      rw [hmap, hUU]
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have hUH_unit : (U : Matrix (Fin N) (Fin N) ℂ)ᴴ ∈ Matrix.unitaryGroup (Fin N) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      have hUU : (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U : Matrix (Fin N) (Fin N) ℂ) = 1 :=
        (Matrix.mem_unitaryGroup_iff').1 U.2
      change (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * ((U : Matrix (Fin N) (Fin N) ℂ)ᴴ)ᴴ = 1
      simpa [Matrix.conjTranspose_conjTranspose] using hUU
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hUconj_unit hS_unit) hUH_unit
  · have hUH_v : (U : Matrix (Fin N) (Fin N) ℂ)ᴴ *ᵥ v = Pi.single 0 1 := by
      have hUU : (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U : Matrix (Fin N) (Fin N) ℂ) = 1 :=
        (Matrix.mem_unitaryGroup_iff').1 U.2
      calc
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ *ᵥ v
            = (U : Matrix (Fin N) (Fin N) ℂ)ᴴ *ᵥ
                ((U : Matrix (Fin N) (Fin N) ℂ) *ᵥ Pi.single 0 1) := by rw [hU]
        _ = ((U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U : Matrix (Fin N) (Fin N) ℂ)) *ᵥ
              Pi.single 0 1 := by rw [Matrix.mulVec_mulVec]
        _ = Pi.single 0 1 := by rw [hUU, Matrix.one_mulVec]
    have hUconj_y : (U : Matrix (Fin N) (Fin N) ℂ).map star *ᵥ y = w := by
      have hUU : (U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ = 1 :=
        (Matrix.mem_unitaryGroup_iff).1 U.2
      have hUconj_Ut : (U : Matrix (Fin N) (Fin N) ℂ).map star *
          (U : Matrix (Fin N) (Fin N) ℂ)ᵀ = 1 := by
        have hmap : ((U : Matrix (Fin N) (Fin N) ℂ).map star) *
            (U : Matrix (Fin N) (Fin N) ℂ)ᵀ =
            ((U : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ).map star := by
          ext i j
          simp [Matrix.mul_apply]
        rw [hmap, hUU]
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      calc
        (U : Matrix (Fin N) (Fin N) ℂ).map star *ᵥ y
            = (U : Matrix (Fin N) (Fin N) ℂ).map star *ᵥ
                ((U : Matrix (Fin N) (Fin N) ℂ)ᵀ *ᵥ w) := rfl
        _ = ((U : Matrix (Fin N) (Fin N) ℂ).map star * (U : Matrix (Fin N) (Fin N) ℂ)ᵀ) *ᵥ
              w := by rw [Matrix.mulVec_mulVec]
        _ = w := by rw [hUconj_Ut, Matrix.one_mulVec]
    dsimp [Θ]
    change ((U : Matrix (Fin N) (Fin N) ℂ).map star * S * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) *ᵥ v = w
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hUH_v, hS_mul, hUconj_y]

/-- Achievability of the fully-connected BD-RIS received power upper bound
$P_R^{\mathrm{FC}} = \|\mathbf{h}_R\|_2^2 \|\mathbf{h}_T\|_2^2$ by a symmetric unitary
scattering matrix $\boldsymbol{\Theta}$ ($\boldsymbol{\Theta}^T = \boldsymbol{\Theta}$,
$\boldsymbol{\Theta}^H \boldsymbol{\Theta} = \mathbf{I}$). -/
theorem exists_symm_unitary_sisoReceivedPower_eq {N : ℕ} [NeZero N]
    (h_R h_T : Fin N → ℂ) :
    ∃ Θ : Matrix (Fin N) (Fin N) ℂ,
      Θ.IsSymm ∧ Θ ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
        sisoReceivedPower h_R Θ h_T =
          (∑ n : Fin N, ‖h_R n‖ ^ 2) * (∑ n : Fin N, ‖h_T n‖ ^ 2) := by
  let nr : ℝ := Real.sqrt (∑ n : Fin N, ‖h_R n‖ ^ 2)
  let nt : ℝ := Real.sqrt (∑ n : Fin N, ‖h_T n‖ ^ 2)
  by_cases hnr : nr = 0
  · refine ⟨1, Matrix.isSymm_one, Submonoid.one_mem _, ?_⟩
    have hsumR : ∑ n : Fin N, ‖h_R n‖ ^ 2 = 0 := by
      have hsq : nr ^ 2 = ∑ n : Fin N, ‖h_R n‖ ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun n _ ↦ sq_nonneg _)
      simpa [hnr] using hsq.symm
    have hR0 : h_R = 0 := by
      ext n
      have hn0 : ‖h_R n‖ ^ 2 = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ sq_nonneg _) |>.1 hsumR n
          (Finset.mem_univ n)
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 hn0)
    simp [sisoReceivedPower, hR0]
  · by_cases hnt : nt = 0
    · refine ⟨1, Matrix.isSymm_one, Submonoid.one_mem _, ?_⟩
      have hsumT : ∑ n : Fin N, ‖h_T n‖ ^ 2 = 0 := by
        have hsq : nt ^ 2 = ∑ n : Fin N, ‖h_T n‖ ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg fun n _ ↦ sq_nonneg _)
        simpa [hnt] using hsq.symm
      have hT0 : h_T = 0 := by
        ext n
        have hn0 : ‖h_T n‖ ^ 2 = 0 :=
          Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ sq_nonneg _) |>.1 hsumT n
            (Finset.mem_univ n)
        exact norm_eq_zero.1 (sq_eq_zero_iff.1 hn0)
      simp [sisoReceivedPower, hT0]
    · have hnr_pos : 0 < nr := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hnr)
      have hnt_pos : 0 < nt := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hnt)
      have hsumR : ∑ n : Fin N, ‖h_R n‖ ^ 2 = nr ^ 2 :=
        (Real.sq_sqrt (Finset.sum_nonneg fun n _ ↦ sq_nonneg _)).symm
      have hsumT : ∑ n : Fin N, ‖h_T n‖ ^ 2 = nt ^ 2 :=
        (Real.sq_sqrt (Finset.sum_nonneg fun n _ ↦ sq_nonneg _)).symm
      let v : Fin N → ℂ := fun n ↦ (nt⁻¹ : ℂ) * h_T n
      let w : Fin N → ℂ := fun n ↦ (nr⁻¹ : ℂ) * star (h_R n)
      have hv_norm : ∑ n : Fin N, ‖v n‖ ^ 2 = 1 := by
        simp only [v, norm_mul, norm_inv, mul_pow, ← Finset.mul_sum, hsumT]
        field_simp [hnt_pos.ne']
        simp
      have hw_norm : ∑ n : Fin N, ‖w n‖ ^ 2 = 1 := by
        simp only [w, norm_mul, norm_inv, Complex.star_def, Complex.norm_conj, mul_pow,
          ← Finset.mul_sum, hsumR]
        field_simp [hnr_pos.ne']
        simp
      obtain ⟨Θ, hΘ_symm, hΘ_unit, hΘ_mul⟩ := exists_symm_unitary_mulVec_eq v w hv_norm hw_norm
      refine ⟨Θ, hΘ_symm, hΘ_unit, ?_⟩
      have hT_eq : h_T = (nt : ℂ) • v := by
        ext n
        have hntc : (nt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnt_pos.ne'
        simp only [v, Pi.smul_apply, smul_eq_mul]
        field_simp [hntc]
      have hR_eq : h_R = (nr : ℂ) • star w := by
        ext n
        have hnrc : (nr : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnr_pos.ne'
        simp only [w, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul', star_star]
        rw [Complex.star_def, Complex.conj_inv, Complex.conj_ofReal]
        field_simp [hnrc]
      have hdot : dotProduct h_R (Θ *ᵥ h_T) = ((nr * nt : ℝ) : ℂ) := by
        rw [hT_eq, Matrix.mulVec_smul, hΘ_mul, hR_eq, smul_dotProduct, dotProduct_smul]
        have hww : dotProduct (star w) w = 1 := by
          have hnorm_sq : ((∑ n : Fin N, ‖w n‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := by
            simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum,
              Complex.ofReal_pow]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          rw [← hnorm_sq, hw_norm]
          norm_num
        rw [hww]
        push_cast
        ring
      rw [sisoReceivedPower, hdot, Complex.norm_of_nonneg (mul_nonneg hnr_pos.le hnt_pos.le),
        mul_pow, ← hsumR, ← hsumT]

/-- Deterministic dominance of fully-connected BD-RIS over single-connected RIS:
$\left(\sum_{n=1}^N |[\mathbf{h}_R]_n| |[\mathbf{h}_T]_n|\right)^2 \le
\|\mathbf{h}_R\|_2^2 \|\mathbf{h}_T\|_2^2$. -/
theorem singleConnected_power_le_fullyConnected_power {N : ℕ} (h_R h_T : Fin N → ℂ) :
    (∑ n : Fin N, ‖h_R n‖ * ‖h_T n‖) ^ 2 ≤
      (∑ n : Fin N, ‖h_R n‖ ^ 2) * (∑ n : Fin N, ‖h_T n‖ ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun n ↦ ‖h_R n‖) (fun n ↦ ‖h_T n‖)

/-! ### Line-of-Sight (LoS) Small-Scale Fading Scaling Laws (Footnote 2) -/

/-- Line-of-sight (LoS) channel vector $h_n = \sqrt{\rho_n} e^{j\phi_n}$. -/
@[expose] def losChannelVec {N : ℕ} (ρ : Fin N → ℝ) (φ : Fin N → ℝ) : Fin N → ℂ :=
  fun n ↦ (Real.sqrt (ρ n) : ℂ) * Complex.exp ((φ n : ℂ) * I)

theorem losChannelVec_def {N : ℕ} (ρ : Fin N → ℝ) (φ : Fin N → ℝ) :
    losChannelVec ρ φ = fun n ↦ (Real.sqrt (ρ n) : ℂ) * Complex.exp ((φ n : ℂ) * I) :=
  rfl

/-- Under LoS small-scale fading with distance-dependent path gains
$[\boldsymbol{\rho}_i]_n = C_0 [\mathbf{d}_i]_n^{-a}$, the achievable distributed single-connected
received power equals
$C_0^2 \left(\sum_{n=1}^N ([\mathbf{d}_R]_n [\mathbf{d}_T]_n)^{-a/2}\right)^2$. -/
theorem losDisSCPower_eq {N : ℕ} {C₀ a : ℝ} (hC₀ : 0 ≤ C₀)
    {d_R d_T : Fin N → ℝ} (hdR : ∀ n, 0 ≤ d_R n) (hdT : ∀ n, 0 ≤ d_T n)
    (ψ_R ψ_T : Fin N → ℝ) :
    (∑ n : Fin N,
      ‖losChannelVec (fun k ↦ C₀ * d_R k ^ (-a)) ψ_R n‖ *
        ‖losChannelVec (fun k ↦ C₀ * d_T k ^ (-a)) ψ_T n‖) ^ 2 =
      C₀ ^ 2 * (∑ n : Fin N, (d_R n * d_T n) ^ (-a / 2)) ^ 2 := by
  have hterm : ∀ n : Fin N,
      ‖losChannelVec (fun k ↦ C₀ * d_R k ^ (-a)) ψ_R n‖ *
        ‖losChannelVec (fun k ↦ C₀ * d_T k ^ (-a)) ψ_T n‖ =
        C₀ * (d_R n * d_T n) ^ (-a / 2) := by
    intro n
    have hρR : 0 ≤ C₀ * d_R n ^ (-a) := mul_nonneg hC₀ (Real.rpow_nonneg (hdR n) _)
    have hprod_nonneg : 0 ≤ d_R n * d_T n := mul_nonneg (hdR n) (hdT n)
    simp only [losChannelVec, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [← Real.sqrt_mul hρR, Real.sqrt_eq_rpow]
    have hprod : (C₀ * d_R n ^ (-a)) * (C₀ * d_T n ^ (-a)) =
        C₀ ^ 2 * (d_R n * d_T n) ^ (-a) := by
      rw [Real.mul_rpow (hdR n) (hdT n)]
      ring
    rw [hprod, Real.mul_rpow (sq_nonneg C₀) (Real.rpow_nonneg hprod_nonneg _),
      ← Real.sqrt_eq_rpow (C₀ ^ 2), Real.sqrt_sq hC₀,
      ← Real.rpow_mul hprod_nonneg]
    ring_nf
  simp_rw [hterm, ← Finset.mul_sum, mul_pow]

/-- Under LoS small-scale fading, the achievable distributed fully-connected received power equals
$C_0^2 \left(\sum_{n=1}^N [\mathbf{d}_R]_n^{-a}\right)
\left(\sum_{n=1}^N [\mathbf{d}_T]_n^{-a}\right)$. -/
theorem losDisFCPower_eq {N : ℕ} {C₀ a : ℝ} (hC₀ : 0 ≤ C₀)
    {d_R d_T : Fin N → ℝ} (hdR : ∀ n, 0 ≤ d_R n) (hdT : ∀ n, 0 ≤ d_T n)
    (ψ_R ψ_T : Fin N → ℝ) :
    (∑ n : Fin N, ‖losChannelVec (fun k ↦ C₀ * d_R k ^ (-a)) ψ_R n‖ ^ 2) *
      (∑ n : Fin N, ‖losChannelVec (fun k ↦ C₀ * d_T k ^ (-a)) ψ_T n‖ ^ 2) =
      C₀ ^ 2 * (∑ n : Fin N, d_R n ^ (-a)) * (∑ n : Fin N, d_T n ^ (-a)) := by
  have hsum : ∀ (d : Fin N → ℝ) (hd : ∀ n, 0 ≤ d n) (ψ : Fin N → ℝ),
      ∑ n : Fin N, ‖losChannelVec (fun k ↦ C₀ * d k ^ (-a)) ψ n‖ ^ 2 =
        C₀ * ∑ n : Fin N, d n ^ (-a) := by
    intro d hd ψ
    have hterm : ∀ n : Fin N,
        ‖losChannelVec (fun k ↦ C₀ * d k ^ (-a)) ψ n‖ ^ 2 = C₀ * d n ^ (-a) := by
      intro n
      have hρ : 0 ≤ C₀ * d n ^ (-a) := mul_nonneg hC₀ (Real.rpow_nonneg (hd n) _)
      simp only [losChannelVec, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
        Complex.norm_exp_ofReal_mul_I, mul_one, Real.sq_sqrt hρ]
    simp_rw [hterm, ← Finset.mul_sum]
  rw [hsum d_R hdR ψ_R, hsum d_T hdT ψ_T]
  ring

/-- Under LoS small-scale fading, localized single-connected and localized fully-connected RIS
both achieve received power $N^2 C_0^2 d_R^{-a} d_T^{-a}$. -/
theorem losLocSCPower_eq_losLocFCPower {N : ℕ} {C₀ d_R d_T a : ℝ}
    (hC₀ : 0 ≤ C₀) (hdR : 0 ≤ d_R) (hdT : 0 ≤ d_T) (φ_R φ_T : Fin N → ℝ) :
    (∑ n : Fin N,
      ‖losChannelVec (fun _ ↦ C₀ * d_R ^ (-a)) φ_R n‖ *
        ‖losChannelVec (fun _ ↦ C₀ * d_T ^ (-a)) φ_T n‖) ^ 2 =
      (N : ℝ) ^ 2 * C₀ ^ 2 * d_R ^ (-a) * d_T ^ (-a) ∧
    (∑ n : Fin N, ‖losChannelVec (fun _ ↦ C₀ * d_R ^ (-a)) φ_R n‖ ^ 2) *
      (∑ n : Fin N, ‖losChannelVec (fun _ ↦ C₀ * d_T ^ (-a)) φ_T n‖ ^ 2) =
      (N : ℝ) ^ 2 * C₀ ^ 2 * d_R ^ (-a) * d_T ^ (-a) := by
  have h1 := losDisSCPower_eq (a := a) hC₀ (fun _ ↦ hdR) (fun _ ↦ hdT) φ_R φ_T
  have h2 := losDisFCPower_eq (a := a) hC₀ (fun _ ↦ hdR) (fun _ ↦ hdT) φ_R φ_T
  have hrpow : (d_R * d_T) ^ (-a / 2) * (d_R * d_T) ^ (-a / 2) = d_R ^ (-a) * d_T ^ (-a) := by
    have hhalf : ∀ x : ℝ, 0 ≤ x → x ^ (-a / 2) * x ^ (-a / 2) = x ^ (-a) := by
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0
        by_cases ha : a = 0 <;> simp [ha]
      · rw [← Real.rpow_add (lt_of_le_of_ne hx (Ne.symm hx0))]
        ring_nf
    rw [Real.mul_rpow hdR hdT]
    calc
      d_R ^ (-a / 2) * d_T ^ (-a / 2) * (d_R ^ (-a / 2) * d_T ^ (-a / 2))
          = (d_R ^ (-a / 2) * d_R ^ (-a / 2)) * (d_T ^ (-a / 2) * d_T ^ (-a / 2)) := by ring
      _ = d_R ^ (-a) * d_T ^ (-a) := by rw [hhalf d_R hdR, hhalf d_T hdT]
  constructor
  · rw [h1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      C₀ ^ 2 * ((N : ℝ) * (d_R * d_T) ^ (-a / 2)) ^ 2
          = (N : ℝ) ^ 2 * C₀ ^ 2 * ((d_R * d_T) ^ (-a / 2) * (d_R * d_T) ^ (-a / 2)) := by ring
      _ = (N : ℝ) ^ 2 * C₀ ^ 2 * d_R ^ (-a) * d_T ^ (-a) := by rw [hrpow]; ring
  · rw [h2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

end Papers.arxiv_2402_05881
