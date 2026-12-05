module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Ebert, Christian Ferko, Cian Luke
   Martin, Gabriele Tartaglino-Mazzucchelli, "Flows in the Space of Interacting Chiral Boson
   Theories", arXiv:2403.18242 (v3), https://arxiv.org/abs/2403.18242, DOI:
   https://doi.org/10.1103/PhysRevD.110.046005. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18242.Defs
public import Papers.arxiv_2403_18242.FirstOrderQuantization

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Root-$\TT$-Deformed Spectrum (`arXiv:2403.18242`, Section 4.2)

Formalizes Section 4.2 of *Flows in the Space of Interacting Chiral Boson Theories* under
standard Lean axioms.

## Main declarations

- `(1, 1)` particle-on-a-ring sector: `hPR11`, `pPR11`, `zeroModeEnergyFormula`,
  `modMaxBornInfeldV_one_one_ring_eq`, `zeroModeEnergyFormula_hPR11_of_nonneg`,
  `zeroModeEnergyFormula_hPR11_ne_of_neg`, `hPR11_eq_rescaled_radius`, `solPhi11`, `solPhiBar11`,
  `solPhi11_eom_gauge_zero`, `solPhi11_periodicity`, `solPhiBar11_periodicity`.
- Bogoliubov diagonalization & counterexample: `bogA`, `bogADag`, `bogB`, `bogBDag`,
  `bogA_comm_bogADag`, `bogB_comm_bogBDag`, `bog_diagonalize_level`, `bog_momentum_preserved`,
  `bog_casimir_cancellation`, `zeroModeEnergyFormula_oscillator_counterexample`.
- `(2, 1)` large-momentum expansion & no-go mixing: `sqrt_add_sq_sub_le`, `ham21LeadIntegrand`,
  `intervalIntegral_ham21Lead`, `h21Osc`, `h21Osc_no_monomial_eigenvector`.
- Formal `(1, 1)` & `(2, 2)` field redefinitions: `hyperbolicFieldPhi`,
  `hyperbolicFieldPhiBar`, `chiralLagrangian11_redef`, `eom11_redef_iff`, `polarVec2`,
  `polar_hyperbolic_redef_ham22`.
-/

public section

open Matrix MeasureTheory intervalIntegral

namespace Papers.arxiv_2403_18242

private lemma cosh_half_sq_sub_sinh_half_sq (γ : ℝ) :
    Real.cosh (γ / 2) ^ 2 - Real.sinh (γ / 2) ^ 2 = 1 :=
  Real.cosh_sq_sub_sinh_sq (γ / 2)

private lemma cosh_half_sq_add_sinh_half_sq (γ : ℝ) :
    Real.cosh (γ / 2) ^ 2 + Real.sinh (γ / 2) ^ 2 = Real.cosh γ := by
  have h1 : Real.cosh (γ / 2) = (Real.exp (γ / 2) + Real.exp (-(γ / 2))) / 2 :=
    Real.cosh_eq (γ / 2)
  have h2 : Real.sinh (γ / 2) = (Real.exp (γ / 2) - Real.exp (-(γ / 2))) / 2 :=
    Real.sinh_eq (γ / 2)
  have h3 : Real.cosh γ = (Real.exp γ + Real.exp (-γ)) / 2 := Real.cosh_eq γ
  rw [h1, h2, h3]
  have hp : Real.exp (γ / 2) * Real.exp (γ / 2) = Real.exp γ := by
    rw [← Real.exp_add]; congr 1; ring
  have hm : Real.exp (-(γ / 2)) * Real.exp (-(γ / 2)) = Real.exp (-γ) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination (hp + hm) / 2

private lemma two_mul_cosh_half_mul_sinh_half (γ : ℝ) :
    2 * Real.cosh (γ / 2) * Real.sinh (γ / 2) = Real.sinh γ := by
  have h1 : Real.cosh (γ / 2) = (Real.exp (γ / 2) + Real.exp (-(γ / 2))) / 2 :=
    Real.cosh_eq (γ / 2)
  have h2 : Real.sinh (γ / 2) = (Real.exp (γ / 2) - Real.exp (-(γ / 2))) / 2 :=
    Real.sinh_eq (γ / 2)
  have h3 : Real.sinh γ = (Real.exp γ - Real.exp (-γ)) / 2 := Real.sinh_eq γ
  rw [h1, h2, h3]
  have hp : Real.exp (γ / 2) * Real.exp (γ / 2) = Real.exp γ := by
    rw [← Real.exp_add]; congr 1; ring
  have hm : Real.exp (-(γ / 2)) * Real.exp (-(γ / 2)) = Real.exp (-γ) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination (hp - hm) / 2

/-! ### 1. (1, 1) Particle-on-a-Ring Sector, Radius Rescaling & Classical Solutions -/

/-- Deformed $(1, 1)$ particle-on-a-ring energy
$H_{\mathrm{PR}}^{(\gamma)} = \pi (p^2 + \overbar{p}^2)\cosh\gamma +
2\pi p\overbar{p}\sinh\gamma$. -/
noncomputable def hPR11 (γ p pbar : ℝ) : ℝ :=
  Real.pi * (p ^ 2 + pbar ^ 2) * Real.cosh γ + 2 * Real.pi * p * pbar * Real.sinh γ
theorem hPR11_def (γ p pbar : ℝ) : hPR11 γ p pbar =
    Real.pi * (p ^ 2 + pbar ^ 2) * Real.cosh γ + 2 * Real.pi * p * pbar * Real.sinh γ := by
  unfold hPR11; rfl

@[simp]
lemma hPR11_zero (p pbar : ℝ) : hPR11 0 p pbar = Real.pi * (p ^ 2 + pbar ^ 2) := by
  simp [hPR11_def]

/-- Particle-on-a-ring momentum $P_{\mathrm{PR}} = \pi (p^2 - \overbar{p}^2)$. -/
noncomputable def pPR11 (p pbar : ℝ) : ℝ := Real.pi * (p ^ 2 - pbar ^ 2)
theorem pPR11_def (p pbar : ℝ) : pPR11 p pbar = Real.pi * (p ^ 2 - pbar ^ 2) := by
  unfold pPR11; rfl

/-- Holographic zero-mode energy formula
$E^{(\gamma)} = E_0 \cosh\gamma + \sqrt{E_0^2 - P_0^2}\sinh\gamma$. -/
noncomputable def zeroModeEnergyFormula (γ E₀ P₀ : ℝ) : ℝ :=
  E₀ * Real.cosh γ + Real.sqrt (E₀ ^ 2 - P₀ ^ 2) * Real.sinh γ
theorem zeroModeEnergyFormula_def (γ E₀ P₀ : ℝ) : zeroModeEnergyFormula γ E₀ P₀ =
    E₀ * Real.cosh γ + Real.sqrt (E₀ ^ 2 - P₀ ^ 2) * Real.sinh γ := by
  unfold zeroModeEnergyFormula; rfl

private lemma chiralInv_one_one (u v : EuclideanSpace ℝ (Fin 1)) :
    chiralInvS u v = (u 0 ^ 2 + v 0 ^ 2) / 2 ∧ chiralInvP u v = (u 0 ^ 2 - v 0 ^ 2) / 2 := by
  have hu : ‖u‖ ^ 2 = u 0 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
  have hv : ‖v‖ ^ 2 = v 0 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
  rw [chiralInvS_def, chiralInvP_def, hu, hv]; exact ⟨rfl, rfl⟩

/-- On the $(1, 1)$ root-$\TT$ locus (`lam = 0`), when $u_0 v_0 \ge 0$, the exact square root
$\sqrt{S^2 - P^2}$ equals $u_0 v_0$. -/
theorem modMaxBornInfeldV_one_one_eq_of_nonneg (γ : ℝ) (u v : EuclideanSpace ℝ (Fin 1))
    (hnonneg : 0 ≤ u 0 * v 0) :
    modMaxBornInfeldV γ 0 (chiralInvS u v) (chiralInvP u v) =
      ((u 0 ^ 2 + v 0 ^ 2) / 2) * Real.cosh γ + (u 0 * v 0) * Real.sinh γ := by
  rcases chiralInv_one_one u v with ⟨hS, hP⟩
  rw [modMaxBornInfeldV_zero_lam, hS, hP,
    show ((u 0 ^ 2 + v 0 ^ 2) / 2) ^ 2 - ((u 0 ^ 2 - v 0 ^ 2) / 2) ^ 2 = (u 0 * v 0) ^ 2 from by
      ring, Real.sqrt_sq hnonneg]
  ring

/-- Cylinder integral of `modMaxBornInfeldV` for constant $(1, 1)$ zero-mode gradients matches
`hPR11` iff $p \overbar{p} \ge 0$ (or $\gamma = 0$). -/
theorem modMaxBornInfeldV_one_one_ring_eq (γ p pbar : ℝ) (u v : EuclideanSpace ℝ (Fin 1))
    (hu : u 0 = p) (hv : v 0 = pbar) (hnonneg : 0 ≤ p * pbar) :
    2 * Real.pi * modMaxBornInfeldV γ 0 (chiralInvS u v) (chiralInvP u v) = hPR11 γ p pbar := by
  rw [modMaxBornInfeldV_one_one_eq_of_nonneg γ u v (by rwa [hu, hv]), hu, hv, hPR11_def]; ring

theorem modMaxBornInfeldV_one_one_ring_ne {γ p pbar : ℝ} (hγ : γ ≠ 0) (hneg : p * pbar < 0)
    (u v : EuclideanSpace ℝ (Fin 1)) (hu : u 0 = p) (hv : v 0 = pbar) :
    2 * Real.pi * modMaxBornInfeldV γ 0 (chiralInvS u v) (chiralInvP u v) ≠ hPR11 γ p pbar := by
  rcases chiralInv_one_one u v with ⟨hS, hP⟩
  rw [modMaxBornInfeldV_zero_lam, hS, hP, hu, hv, hPR11_def,
    show ((p ^ 2 + pbar ^ 2) / 2) ^ 2 - ((p ^ 2 - pbar ^ 2) / 2) ^ 2 = (-p * pbar) ^ 2 from by
      ring, Real.sqrt_sq (by linarith)]
  intro heq
  have hsh : 4 * Real.pi * p * pbar * Real.sinh γ = 0 := by linarith
  have hnz : 4 * Real.pi * p * pbar ≠ 0 := by
    have hpi := Real.pi_pos
    intro h0; nlinarith [mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hpi.ne') hneg.ne]
  exact hγ (Real.sinh_eq_zero.mp ((mul_eq_zero.mp hsh).resolve_left hnz))

/-- Zero-mode formula agrees with `hPR11` when $0 \le p \overbar{p}$. -/
theorem zeroModeEnergyFormula_hPR11_of_nonneg (γ p pbar : ℝ) (hnonneg : 0 ≤ p * pbar) :
    zeroModeEnergyFormula γ (hPR11 0 p pbar) (pPR11 p pbar) = hPR11 γ p pbar := by
  rw [zeroModeEnergyFormula_def, hPR11_zero, pPR11_def, hPR11_def,
    show (Real.pi * (p ^ 2 + pbar ^ 2)) ^ 2 - (Real.pi * (p ^ 2 - pbar ^ 2)) ^ 2 =
      (2 * Real.pi * (p * pbar)) ^ 2 from by ring,
    Real.sqrt_sq (mul_nonneg (by positivity) hnonneg)]
  ring

/-- When $p \overbar{p} < 0$ and $\gamma \neq 0$, the zero-mode formula and `hPR11` differ
because $\sqrt{p^2 \overbar{p}^2} = |p \overbar{p}| = -p \overbar{p}$. -/
theorem zeroModeEnergyFormula_hPR11_ne_of_neg {γ p pbar : ℝ} (hγ : γ ≠ 0) (hneg : p * pbar < 0) :
    zeroModeEnergyFormula γ (hPR11 0 p pbar) (pPR11 p pbar) ≠ hPR11 γ p pbar := by
  rw [zeroModeEnergyFormula_def, hPR11_zero, pPR11_def, hPR11_def,
    show (Real.pi * (p ^ 2 + pbar ^ 2)) ^ 2 - (Real.pi * (p ^ 2 - pbar ^ 2)) ^ 2 =
      (-(2 * Real.pi * (p * pbar))) ^ 2 from by ring,
    Real.sqrt_sq (by have hpi := Real.pi_pos; nlinarith)]
  intro heq
  have hsh : 4 * Real.pi * (p * pbar) * Real.sinh γ = 0 := by linarith
  have hnz : 4 * Real.pi * (p * pbar) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hneg.ne
  exact hγ (Real.sinh_eq_zero.mp ((mul_eq_zero.mp hsh).resolve_left hnz))

/-- Target-space radius rescaling: with $w = \sqrt{\pi}(p + \overbar{p})$,
$\overbar{w} = \sqrt{\pi}(p - \overbar{p})$, and $R = \exp(-\gamma/2)$,
$\frac{1}{2}((w/R)^2 + (R\overbar{w})^2) = H_{\mathrm{PR}}^{(\gamma)}$. -/
theorem hPR11_eq_rescaled_radius (γ p pbar : ℝ) :
    ((Real.sqrt Real.pi * (p + pbar) / Real.exp (-γ / 2)) ^ 2 +
      (Real.exp (-γ / 2) * (Real.sqrt Real.pi * (p - pbar))) ^ 2) / 2 = hPR11 γ p pbar := by
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hexpP : (Real.exp (-γ / 2) ^ 2)⁻¹ = Real.cosh γ + Real.sinh γ := by
    rw [← Real.exp_nat_mul, show (2 : ℕ) * (-γ / 2) = -γ from by ring, ← Real.exp_neg,
      neg_neg, Real.cosh_add_sinh]
  have hexpM : Real.exp (-γ / 2) ^ 2 = Real.cosh γ - Real.sinh γ := by
    rw [← Real.exp_nat_mul, show (2 : ℕ) * (-γ / 2) = -γ from by ring, ← Real.cosh_add_sinh,
      Real.cosh_neg, Real.sinh_neg]; ring
  rw [show (Real.sqrt Real.pi * (p + pbar) / Real.exp (-γ / 2)) ^ 2 =
      Real.pi * (p + pbar) ^ 2 * (Real.exp (-γ / 2) ^ 2)⁻¹ from by
      rw [div_pow, mul_pow, hsq, div_eq_mul_inv],
    show (Real.exp (-γ / 2) * (Real.sqrt Real.pi * (p - pbar))) ^ 2 =
      Real.exp (-γ / 2) ^ 2 * (Real.pi * (p - pbar) ^ 2) from by
      rw [mul_pow, mul_pow, hsq],
    hexpP, hexpM, hPR11_def]
  ring

/-- Classical periodic linear solution $\phi_p^{(\gamma)}(t, \theta)$. -/
noncomputable def solPhi11 (γ p pbar t θ : ℝ) : ℝ :=
  p * θ + (p * Real.cosh γ + pbar * Real.sinh γ) * t
theorem solPhi11_def (γ p pbar t θ : ℝ) :
    solPhi11 γ p pbar t θ = p * θ + (p * Real.cosh γ + pbar * Real.sinh γ) * t := by
  unfold solPhi11; rfl

/-- Classical periodic linear solution $\overbar{\phi}_{\overbar{p}}^{(\gamma)}(t, \theta)$. -/
noncomputable def solPhiBar11 (γ p pbar t θ : ℝ) : ℝ :=
  pbar * θ - (pbar * Real.cosh γ + p * Real.sinh γ) * t
theorem solPhiBar11_def (γ p pbar t θ : ℝ) :
    solPhiBar11 γ p pbar t θ = pbar * θ - (pbar * Real.cosh γ + p * Real.sinh γ) * t := by
  unfold solPhiBar11; rfl

lemma hasDerivAt_solPhi11_t (γ p pbar t θ : ℝ) :
    HasDerivAt (fun s ↦ solPhi11 γ p pbar s θ) (p * Real.cosh γ + pbar * Real.sinh γ) t := by
  rw [show (fun s ↦ solPhi11 γ p pbar s θ) = _ from funext (fun s ↦ solPhi11_def γ p pbar s θ)]
  exact ((hasDerivAt_const t (p * θ)).fun_add
    ((hasDerivAt_id t).const_mul (p * Real.cosh γ + pbar * Real.sinh γ))).congr_deriv (by ring)

lemma hasDerivAt_solPhi11_theta (γ p pbar t θ : ℝ) :
    HasDerivAt (fun φ ↦ solPhi11 γ p pbar t φ) p θ := by
  rw [show (fun φ ↦ solPhi11 γ p pbar t φ) = _ from funext (solPhi11_def γ p pbar t)]
  exact (((hasDerivAt_id θ).const_mul p).fun_add
    (hasDerivAt_const θ ((p * Real.cosh γ + pbar * Real.sinh γ) * t))).congr_deriv (by ring)

lemma hasDerivAt_solPhiBar11_t (γ p pbar t θ : ℝ) :
    HasDerivAt (fun s ↦ solPhiBar11 γ p pbar s θ)
      (-(pbar * Real.cosh γ + p * Real.sinh γ)) t := by
  rw [show (fun s ↦ solPhiBar11 γ p pbar s θ) = _ from
    funext (fun s ↦ solPhiBar11_def γ p pbar s θ)]
  exact ((hasDerivAt_const t (pbar * θ)).fun_sub
    ((hasDerivAt_id t).const_mul (pbar * Real.cosh γ + p * Real.sinh γ))).congr_deriv (by ring)

lemma hasDerivAt_solPhiBar11_theta (γ p pbar t θ : ℝ) :
    HasDerivAt (fun φ ↦ solPhiBar11 γ p pbar t φ) pbar θ := by
  rw [show (fun φ ↦ solPhiBar11 γ p pbar t φ) = _ from funext (solPhiBar11_def γ p pbar t)]
  exact (((hasDerivAt_id θ).const_mul pbar).fun_sub
    (hasDerivAt_const θ ((pbar * Real.cosh γ + p * Real.sinh γ) * t))).congr_deriv (by ring)

/-- Exact gauge-fixed deformed equations of motion for `solPhi11` and `solPhiBar11`. -/
theorem solPhi11_eom_gauge_zero (γ p pbar t θ : ℝ) :
    deriv (fun s ↦ solPhi11 γ p pbar s θ) t -
      deriv (fun φ ↦ solPhi11 γ p pbar t φ) θ * Real.cosh γ -
      deriv (fun φ ↦ solPhiBar11 γ p pbar t φ) θ * Real.sinh γ = 0 ∧
    deriv (fun s ↦ solPhiBar11 γ p pbar s θ) t +
      deriv (fun φ ↦ solPhiBar11 γ p pbar t φ) θ * Real.cosh γ +
      deriv (fun φ ↦ solPhi11 γ p pbar t φ) θ * Real.sinh γ = 0 := by
  rw [(hasDerivAt_solPhi11_t γ p pbar t θ).deriv, (hasDerivAt_solPhi11_theta γ p pbar t θ).deriv,
    (hasDerivAt_solPhiBar11_t γ p pbar t θ).deriv,
    (hasDerivAt_solPhiBar11_theta γ p pbar t θ).deriv]
  exact ⟨by ring, by ring⟩

theorem solPhi11_periodicity (γ p pbar t θ : ℝ) :
    solPhi11 γ p pbar t (θ + 2 * Real.pi) - solPhi11 γ p pbar t θ = 2 * Real.pi * p := by
  simp only [solPhi11_def]; ring

theorem solPhiBar11_periodicity (γ p pbar t θ : ℝ) :
    solPhiBar11 γ p pbar t (θ + 2 * Real.pi) - solPhiBar11 γ p pbar t θ = 2 * Real.pi * pbar := by
  simp only [solPhiBar11_def]; ring

/-! ### 2. (1, 1) Bogoliubov Diagonalization & Zero-Mode Counterexample -/

/-- Bogoliubov-transformed chiral annihilation operator $a(\gamma)$ on
`MvPolynomial (Fin 2) ℂ`. -/
noncomputable def bogA (γ : ℝ) : Module.End ℂ (MvPolynomial (Fin 2) ℂ) :=
  (Real.cosh (γ / 2) : ℂ) • fockAnnih 0 - (Real.sinh (γ / 2) : ℂ) • fockCreate 1
theorem bogA_def (γ : ℝ) : bogA γ =
    (Real.cosh (γ / 2) : ℂ) • fockAnnih 0 - (Real.sinh (γ / 2) : ℂ) • fockCreate 1 := by
  unfold bogA; rfl

/-- Bogoliubov-transformed chiral creation operator $a^\dagger(\gamma)$ on
`MvPolynomial (Fin 2) ℂ`. -/
noncomputable def bogADag (γ : ℝ) : Module.End ℂ (MvPolynomial (Fin 2) ℂ) :=
  (Real.cosh (γ / 2) : ℂ) • fockCreate 0 - (Real.sinh (γ / 2) : ℂ) • fockAnnih 1
theorem bogADag_def (γ : ℝ) : bogADag γ =
    (Real.cosh (γ / 2) : ℂ) • fockCreate 0 - (Real.sinh (γ / 2) : ℂ) • fockAnnih 1 := by
  unfold bogADag; rfl

/-- Bogoliubov-transformed anti-chiral annihilation operator $b(\gamma)$ on
`MvPolynomial (Fin 2) ℂ`. -/
noncomputable def bogB (γ : ℝ) : Module.End ℂ (MvPolynomial (Fin 2) ℂ) :=
  (Real.cosh (γ / 2) : ℂ) • fockAnnih 1 - (Real.sinh (γ / 2) : ℂ) • fockCreate 0
theorem bogB_def (γ : ℝ) : bogB γ =
    (Real.cosh (γ / 2) : ℂ) • fockAnnih 1 - (Real.sinh (γ / 2) : ℂ) • fockCreate 0 := by
  unfold bogB; rfl

/-- Bogoliubov-transformed anti-chiral creation operator $b^\dagger(\gamma)$ on
`MvPolynomial (Fin 2) ℂ`. -/
noncomputable def bogBDag (γ : ℝ) : Module.End ℂ (MvPolynomial (Fin 2) ℂ) :=
  (Real.cosh (γ / 2) : ℂ) • fockCreate 1 - (Real.sinh (γ / 2) : ℂ) • fockAnnih 0
theorem bogBDag_def (γ : ℝ) : bogBDag γ =
    (Real.cosh (γ / 2) : ℂ) • fockCreate 1 - (Real.sinh (γ / 2) : ℂ) • fockAnnih 0 := by
  unfold bogBDag; rfl

private lemma fock2_comm_rules :
    (fockAnnih (ι := Fin 2) 0 * fockCreate 0 - fockCreate 0 * fockAnnih 0 = 1) ∧
    (fockAnnih (ι := Fin 2) 1 * fockCreate 1 - fockCreate 1 * fockAnnih 1 = 1) ∧
    (fockAnnih (ι := Fin 2) 0 * fockAnnih 1 = fockAnnih 1 * fockAnnih 0) ∧
    (fockCreate (ι := Fin 2) 0 * fockCreate 1 = fockCreate 1 * fockCreate 0) ∧
    (fockAnnih (ι := Fin 2) 0 * fockCreate 1 = fockCreate 1 * fockAnnih 0) ∧
    (fockAnnih (ι := Fin 2) 1 * fockCreate 0 = fockCreate 0 * fockAnnih 1) :=
  ⟨by simpa using fockAnnih_comm_fockCreate (0 : Fin 2) 0,
   by simpa using fockAnnih_comm_fockCreate (1 : Fin 2) 1,
   sub_eq_zero.mp (fockAnnih_comm_fockAnnih (0 : Fin 2) 1),
   sub_eq_zero.mp (fockCreate_comm_fockCreate (0 : Fin 2) 1),
   sub_eq_zero.mp (by simpa using fockAnnih_comm_fockCreate (0 : Fin 2) 1),
   sub_eq_zero.mp (by simpa using fockAnnih_comm_fockCreate (1 : Fin 2) 0)⟩

private lemma bog_comm_self_alg {A : Type*} [Ring A] [Algebra ℂ A] (a₀ adag₀ b₀ bdag₀ : A)
    (hAA : a₀ * adag₀ - adag₀ * a₀ = 1) (hBB : b₀ * bdag₀ - bdag₀ * b₀ = 1)
    (hAB : a₀ * b₀ = b₀ * a₀) (hAdagBdag : adag₀ * bdag₀ = bdag₀ * adag₀) {c s : ℂ}
    (hcs : c ^ 2 - s ^ 2 = 1) :
    (c • a₀ - s • bdag₀) * (c • adag₀ - s • b₀) -
      (c • adag₀ - s • b₀) * (c • a₀ - s • bdag₀) = 1 := by
  have h1 : bdag₀ * b₀ - b₀ * bdag₀ = -1 := by rw [← hBB]; abel
  calc
    _ = (c * c) • (a₀ * adag₀ - adag₀ * a₀) + (s * s) • (bdag₀ * b₀ - b₀ * bdag₀) -
        (c * s) • (a₀ * b₀ - b₀ * a₀) - (c * s) • (bdag₀ * adag₀ - adag₀ * bdag₀) := by
      simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub,
        mul_comm s c]
      abel
    _ = (c ^ 2 - s ^ 2) • (1 : A) := by
      rw [hAA, h1, hAB, hAdagBdag, sub_self, sub_self, smul_zero, sub_zero, sub_zero,
        smul_neg, ← sub_eq_add_neg, ← sub_smul]; congr 1; ring
    _ = 1 := by rw [hcs, one_smul]

theorem bogA_comm_bogADag (γ : ℝ) : bogA γ * bogADag γ - bogADag γ * bogA γ = 1 := by
  rcases fock2_comm_rules with ⟨hAA, hBB, hAB, hAdagBdag, _, _⟩
  rw [bogA_def, bogADag_def]
  exact bog_comm_self_alg _ _ _ _ hAA hBB hAB hAdagBdag
    (by exact_mod_cast cosh_half_sq_sub_sinh_half_sq γ)

theorem bogB_comm_bogBDag (γ : ℝ) : bogB γ * bogBDag γ - bogBDag γ * bogB γ = 1 := by
  rcases fock2_comm_rules with ⟨hAA, hBB, hAB, hAdagBdag, _, _⟩
  rw [bogB_def, bogBDag_def]
  exact bog_comm_self_alg _ _ _ _ hBB hAA hAB.symm hAdagBdag.symm
    (by exact_mod_cast cosh_half_sq_sub_sinh_half_sq γ)

theorem bogA_comm_bogB (γ : ℝ) : bogA γ * bogB γ - bogB γ * bogA γ = 0 := by
  rcases fock2_comm_rules with ⟨hAA, hBB, hAB, hAdagBdag, _, _⟩
  rw [bogA_def, bogB_def]
  let c : ℂ := Real.cosh (γ / 2); let s : ℂ := Real.sinh (γ / 2)
  change (c • fockAnnih 0 - s • fockCreate 1) * (c • fockAnnih 1 - s • fockCreate 0) -
    (c • fockAnnih 1 - s • fockCreate 0) * (c • fockAnnih 0 - s • fockCreate 1) = 0
  trans (c * c) • (fockAnnih (0 : Fin 2) * fockAnnih 1 - fockAnnih 1 * fockAnnih 0) +
      (s * s) • (fockCreate 1 * fockCreate 0 - fockCreate 0 * fockCreate 1) -
      (c * s) • ((fockAnnih 0 * fockCreate 0 - fockCreate 0 * fockAnnih 0) -
        (fockAnnih 1 * fockCreate 1 - fockCreate 1 * fockAnnih 1))
  · simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub,
      mul_comm s c]
    abel
  · rw [hAB, hAdagBdag, hAA, hBB]
    simp only [sub_self, smul_zero, add_zero]

theorem bogA_comm_bogBDag (γ : ℝ) : bogA γ * bogBDag γ - bogBDag γ * bogA γ = 0 := by
  rcases fock2_comm_rules with ⟨_, _, _, _, hABdag, _⟩
  rw [bogA_def, bogBDag_def]
  let c : ℂ := Real.cosh (γ / 2); let s : ℂ := Real.sinh (γ / 2)
  change (c • fockAnnih 0 - s • fockCreate 1) * (c • fockCreate 1 - s • fockAnnih 0) -
    (c • fockCreate 1 - s • fockAnnih 0) * (c • fockAnnih 0 - s • fockCreate 1) = 0
  trans (c * c) • (fockAnnih (0 : Fin 2) * fockCreate 1 - fockCreate 1 * fockAnnih 0) +
      (s * s) • (fockCreate 1 * fockAnnih 0 - fockAnnih 0 * fockCreate 1) -
      (c * s) • (fockAnnih 0 * fockAnnih 0 - fockAnnih 0 * fockAnnih 0) -
      (c * s) • (fockCreate 1 * fockCreate 1 - fockCreate 1 * fockCreate 1)
  · simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub,
      mul_comm s c]
    abel
  · rw [hABdag]
    simp only [sub_self, smul_zero, add_zero]

theorem bogADag_comm_bogBDag (γ : ℝ) : bogADag γ * bogBDag γ - bogBDag γ * bogADag γ = 0 := by
  rcases fock2_comm_rules with ⟨hAA, hBB, hAB, hAdagBdag, _, _⟩
  rw [bogADag_def, bogBDag_def]
  let c : ℂ := Real.cosh (γ / 2); let s : ℂ := Real.sinh (γ / 2)
  change (c • fockCreate 0 - s • fockAnnih 1) * (c • fockCreate 1 - s • fockAnnih 0) -
    (c • fockCreate 1 - s • fockAnnih 0) * (c • fockCreate 0 - s • fockAnnih 1) = 0
  trans (c * c) • (fockCreate (0 : Fin 2) * fockCreate 1 - fockCreate 1 * fockCreate 0) +
      (s * s) • (fockAnnih 1 * fockAnnih 0 - fockAnnih 0 * fockAnnih 1) +
      (c * s) • ((fockAnnih 0 * fockCreate 0 - fockCreate 0 * fockAnnih 0) -
        (fockAnnih 1 * fockCreate 1 - fockCreate 1 * fockAnnih 1))
  · simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub,
      mul_comm s c]
    abel
  · rw [hAdagBdag, hAB, hAA, hBB]
    simp only [sub_self, smul_zero, add_zero]

private lemma bog_quad_sums {A : Type*} [Ring A] [Algebra ℂ A] (a₀ adag₀ b₀ bdag₀ : A)
    (hAA : a₀ * adag₀ = adag₀ * a₀ + 1) (hBB : b₀ * bdag₀ = bdag₀ * b₀ + 1)
    (hAB : a₀ * b₀ = b₀ * a₀) (hAdagBdag : adag₀ * bdag₀ = bdag₀ * adag₀) (γ : ℝ) :
    let c : ℂ := Real.cosh (γ / 2); let s : ℂ := Real.sinh (γ / 2)
    let a := c • a₀ - s • bdag₀; let adag := c • adag₀ - s • b₀
    let b := c • b₀ - s • adag₀; let bdag := c • bdag₀ - s • a₀
    (adag * a + bdag * b = (Real.cosh γ : ℂ) • (adag₀ * a₀ + bdag₀ * b₀) +
        ((Real.cosh γ : ℂ) - 1) • (1 : A) - (Real.sinh γ : ℂ) • (adag₀ * bdag₀ + a₀ * b₀)) ∧
      (adag * bdag + a * b = (Real.cosh γ : ℂ) • (adag₀ * bdag₀ + a₀ * b₀) -
        (Real.sinh γ : ℂ) • (adag₀ * a₀ + bdag₀ * b₀ + 1)) ∧
      (adag * a - bdag * b = adag₀ * a₀ - bdag₀ * b₀) := by
  intro c s a adag b bdag
  have hcs1 : c ^ 2 - s ^ 2 = 1 := by
    dsimp [c, s]; exact_mod_cast cosh_half_sq_sub_sinh_half_sq γ
  have hcsAdd : c ^ 2 + s ^ 2 = (Real.cosh γ : ℂ) := by
    dsimp [c, s]; exact_mod_cast cosh_half_sq_add_sinh_half_sq γ
  have hcsMul : 2 * c * s = (Real.sinh γ : ℂ) := by
    dsimp [c, s]; exact_mod_cast two_mul_cosh_half_mul_sinh_half γ
  have h2s : 2 * s ^ 2 = (Real.cosh γ : ℂ) - 1 := by linear_combination hcsAdd - hcs1
  have hada : adag * a = (c ^ 2) • (adag₀ * a₀) + (s ^ 2) • (bdag₀ * b₀ + 1) -
      (c * s) • (adag₀ * bdag₀ + a₀ * b₀) := by
    dsimp [adag, a]
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
    rw [hBB, ← hAB, ← sq, ← sq, mul_comm s c, smul_add, smul_add]; abel
  have hbdb : bdag * b = (c ^ 2) • (bdag₀ * b₀) + (s ^ 2) • (adag₀ * a₀ + 1) -
      (c * s) • (adag₀ * bdag₀ + a₀ * b₀) := by
    dsimp [bdag, b]
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
    rw [hAA, ← hAdagBdag, ← sq, ← sq, mul_comm s c, smul_add, smul_add]; abel
  have hadbd : adag * bdag = (c ^ 2) • (adag₀ * bdag₀) + (s ^ 2) • (a₀ * b₀) -
      (c * s) • (adag₀ * a₀ + bdag₀ * b₀ + 1) := by
    dsimp [adag, bdag]
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
    rw [hBB, ← hAB, ← sq, ← sq, mul_comm s c, smul_add, smul_add, smul_add]; abel
  have hab : a * b = (c ^ 2) • (a₀ * b₀) + (s ^ 2) • (adag₀ * bdag₀) -
      (c * s) • (adag₀ * a₀ + bdag₀ * b₀ + 1) := by
    dsimp [a, b]; simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
    rw [hAA, ← hAdagBdag, ← sq, ← sq, mul_comm s c, smul_add, smul_add, smul_add]; abel
  refine ⟨?_, ?_, ?_⟩
  · rw [hada, hbdb]
    calc
      _ = (c ^ 2 + s ^ 2) • (adag₀ * a₀ + bdag₀ * b₀) + (2 * s ^ 2) • (1 : A) -
          (2 * c * s) • (adag₀ * bdag₀ + a₀ * b₀) := by
        rw [show (2 : ℂ) * s ^ 2 = s ^ 2 + s ^ 2 from two_mul _,
          show 2 * c * s = c * s + c * s from by ring]
        simp only [add_smul, smul_add]; abel
      _ = _ := by rw [hcsAdd, h2s, hcsMul]
  · rw [hadbd, hab]
    calc
      _ = (c ^ 2 + s ^ 2) • (adag₀ * bdag₀ + a₀ * b₀) -
          (2 * c * s) • (adag₀ * a₀ + bdag₀ * b₀ + 1) := by
        rw [show 2 * c * s = c * s + c * s from by ring]
        simp only [add_smul, smul_add]; abel
      _ = _ := by rw [hcsAdd, hcsMul]
  · rw [hada, hbdb]
    calc
      _ = (c ^ 2 - s ^ 2) • (adag₀ * a₀) - (c ^ 2 - s ^ 2) • (bdag₀ * b₀) := by
        simp only [sub_smul, smul_add]; abel
      _ = _ := by rw [hcs1, one_smul, one_smul]

private lemma bog_unit_alg {A : Type*} [Ring A] [Algebra ℂ A] (Ntot Mtot : A) (γ : ℝ) :
    let cγ : ℂ := Real.cosh γ; let sγ : ℂ := Real.sinh γ
    cγ • (cγ • Ntot + (cγ - 1) • 1 - sγ • Mtot) +
      sγ • (cγ • Mtot - sγ • (Ntot + 1)) = Ntot + (1 - cγ) • 1 := by
  intro cγ sγ
  have hhyp : cγ ^ 2 - sγ ^ 2 = 1 := by
    dsimp [cγ, sγ]; exact_mod_cast Real.cosh_sq_sub_sinh_sq γ
  have hc1 : cγ * cγ - sγ * sγ = 1 := by linear_combination hhyp
  have hc2 : cγ * (cγ - 1) - sγ * sγ = 1 - cγ := by linear_combination hhyp
  trans (cγ * cγ - sγ * sγ) • Ntot + (cγ * (cγ - 1) - sγ * sγ) • (1 : A) +
      (sγ * cγ - cγ * sγ) • Mtot
  · simp only [smul_add, smul_sub, smul_smul, sub_smul, mul_sub, mul_one]; abel
  · rw [hc1, hc2, mul_comm sγ cγ, sub_self, zero_smul, add_zero, one_smul]

/-- Exact Bogoliubov diagonalization of the level-$n$ $(1, 1)$ oscillator Hamiltonian:
$n ((a^\dagger a + b^\dagger b)\cosh\gamma + (a^\dagger b^\dagger + a b)\sinh\gamma) =
n(\tilde{a}^\dagger \tilde{a} + \tilde{b}^\dagger \tilde{b}) + n(1 - \cosh\gamma)\cdot 1$. -/
theorem bog_diagonalize_level (γ : ℝ) (n : ℕ) :
    (n : ℂ) • ((Real.cosh γ : ℂ) • (bogADag γ * bogA γ + bogBDag γ * bogB γ) +
      (Real.sinh γ : ℂ) • (bogADag γ * bogBDag γ + bogA γ * bogB γ)) =
      (n : ℂ) • (fockNumber (0 : Fin 2) + fockNumber 1) +
        ((n : ℂ) * (1 - (Real.cosh γ : ℂ))) • (1 : Module.End ℂ (MvPolynomial (Fin 2) ℂ)) := by
  rcases fock2_comm_rules with ⟨hAA0, hBB0, hAB, hAdagBdag, _, _⟩
  have hAA : fockAnnih (ι := Fin 2) 0 * fockCreate 0 = fockCreate 0 * fockAnnih 0 + 1 :=
    (sub_add_cancel _ _).symm.trans (by rw [hAA0, add_comm])
  have hBB : fockAnnih (ι := Fin 2) 1 * fockCreate 1 = fockCreate 1 * fockAnnih 1 + 1 :=
    (sub_add_cancel _ _).symm.trans (by rw [hBB0, add_comm])
  rcases bog_quad_sums (fockAnnih (ι := Fin 2) 0) (fockCreate 0) (fockAnnih 1) (fockCreate 1)
    hAA hBB hAB hAdagBdag γ with ⟨hsum, hmix, _⟩
  let Ntot : Module.End ℂ (MvPolynomial (Fin 2) ℂ) :=
    fockCreate 0 * fockAnnih 0 + fockCreate 1 * fockAnnih 1
  let Mtot : Module.End ℂ (MvPolynomial (Fin 2) ℂ) :=
    fockCreate 0 * fockCreate 1 + fockAnnih 0 * fockAnnih 1
  rw [bogA_def, bogADag_def, bogB_def, bogBDag_def, hsum, hmix, fockNumber_def, fockNumber_def]
  change (n : ℂ) • ((Real.cosh γ : ℂ) • ((Real.cosh γ : ℂ) • Ntot +
      ((Real.cosh γ : ℂ) - 1) • 1 - (Real.sinh γ : ℂ) • Mtot) +
      (Real.sinh γ : ℂ) • ((Real.cosh γ : ℂ) • Mtot - (Real.sinh γ : ℂ) • (Ntot + 1))) = _
  rw [bog_unit_alg Ntot Mtot γ, smul_add, smul_smul]

/-- Momentum invariance under the Bogoliubov transformation:
$a^\dagger(\gamma) a(\gamma) - b^\dagger(\gamma) b(\gamma) =
\tilde{a}^\dagger \tilde{a} - \tilde{b}^\dagger \tilde{b}$. -/
theorem bog_momentum_preserved (γ : ℝ) :
    bogADag γ * bogA γ - bogBDag γ * bogB γ = fockNumber (0 : Fin 2) - fockNumber 1 := by
  rcases fock2_comm_rules with ⟨hAA0, hBB0, hAB, hAdagBdag, _, _⟩
  have hAA : fockAnnih (ι := Fin 2) 0 * fockCreate 0 = fockCreate 0 * fockAnnih 0 + 1 :=
    (sub_add_cancel _ _).symm.trans (by rw [hAA0, add_comm])
  have hBB : fockAnnih (ι := Fin 2) 1 * fockCreate 1 = fockCreate 1 * fockAnnih 1 + 1 :=
    (sub_add_cancel _ _).symm.trans (by rw [hBB0, add_comm])
  rcases bog_quad_sums (fockAnnih (ι := Fin 2) 0) (fockCreate 0) (fockAnnih 1) (fockCreate 1)
    hAA hBB hAB hAdagBdag γ with ⟨_, _, hmom⟩
  rw [bogA_def, bogADag_def, bogB_def, bogBDag_def, fockNumber_def, fockNumber_def]
  exact hmom

/-- Zeta-regularized Casimir shift cancellation:
$\zeta(-1)(1 - \cosh\gamma) - \frac{1}{12}\cosh\gamma = -\frac{1}{12}$. -/
theorem bog_casimir_cancellation (γ : ℝ) :
    riemannZeta (-1 : ℂ) * (1 - (Real.cosh γ : ℂ)) - (1 / 12 : ℂ) * (Real.cosh γ : ℂ) =
      (-1 / 12 : ℂ) := by
  rw [riemannZeta_neg_one]; ring

theorem zeroModeEnergyFormula_zero_momentum_ne {γ E₀ : ℝ} (hγ : γ ≠ 0) (hE₀ : 0 < E₀) :
    zeroModeEnergyFormula γ E₀ 0 = E₀ * Real.exp γ ∧ zeroModeEnergyFormula γ E₀ 0 ≠ E₀ := by
  have hval : zeroModeEnergyFormula γ E₀ 0 = E₀ * Real.exp γ := by
    rw [zeroModeEnergyFormula_def, zero_pow (by norm_num), sub_zero, Real.sqrt_sq hE₀.le,
      ← mul_add, Real.cosh_add_sinh]
  refine ⟨hval, fun heq ↦ ?_⟩
  rw [hval] at heq
  have hexp : Real.exp γ = 1 := mul_left_cancel₀ hE₀.ne' (by simpa using heq)
  exact hγ (Real.exp_injective (hexp.trans Real.exp_zero.symm))

/-- Explicit counterexample to the zero-mode formula: for a state with $p = \overbar{p} = 0$
and level-1 symmetric oscillator excitation ($N_L = N_R = 1$, true energy $E_0 = 23/12$,
$P_0 = 0$), `zeroModeEnergyFormula` gives $(23/12) e^\gamma \neq 23/12$
for all $\gamma \neq 0$. -/
theorem zeroModeEnergyFormula_oscillator_counterexample {γ : ℝ} (hγ : γ ≠ 0) :
    zeroModeEnergyFormula γ (23 / 12) 0 ≠ 23 / 12 :=
  (zeroModeEnergyFormula_zero_momentum_ne hγ (by norm_num)).2

/-! ### 3. (2, 1) Large-Momentum Expansion, Mode Integral & Eigenstate Mixing -/

/-- Explicit remainder bound for the $(2, 1)$ large-momentum square-root expansion:
for $0 < p_1 + \delta_1$, $|\sqrt{(p_1 + \delta_1)^2 + \delta_2^2} - (p_1 + \delta_1)| \le
\frac{\delta_2^2}{p_1 + \delta_1}$. -/
theorem sqrt_add_sq_sub_le {p₁ δ₁ δ₂ : ℝ} (hpos : 0 < p₁ + δ₁) :
    |Real.sqrt ((p₁ + δ₁) ^ 2 + δ₂ ^ 2) - (p₁ + δ₁)| ≤ δ₂ ^ 2 / (p₁ + δ₁) := by
  set a := p₁ + δ₁
  have hsq_ge : a ≤ Real.sqrt (a ^ 2 + δ₂ ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq hpos.le]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ₂))
  have hdiff_nonneg : 0 ≤ Real.sqrt (a ^ 2 + δ₂ ^ 2) - a := sub_nonneg.mpr hsq_ge
  have hprod : (Real.sqrt (a ^ 2 + δ₂ ^ 2) - a) * (Real.sqrt (a ^ 2 + δ₂ ^ 2) + a) = δ₂ ^ 2 := by
    rw [show (Real.sqrt (a ^ 2 + δ₂ ^ 2) - a) * (Real.sqrt (a ^ 2 + δ₂ ^ 2) + a) =
      Real.sqrt (a ^ 2 + δ₂ ^ 2) ^ 2 - a ^ 2 from by ring,
      Real.sq_sqrt (by positivity)]; ring
  have hsum_ge : a < Real.sqrt (a ^ 2 + δ₂ ^ 2) + a := by linarith
  rw [abs_of_nonneg hdiff_nonneg, le_div_iff₀ hpos]
  nlinarith [mul_le_mul_of_nonneg_left hsum_ge.le hdiff_nonneg]

private lemma intervalIntegral_modeDeriv_mul (M : ℕ) (p q : ℝ) (a adag b bdag : Fin M → ℂ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      modeFieldThetaDeriv M p a adag θ * modeFieldThetaDeriv M q b bdag θ) =
      2 * Real.pi * (p : ℂ) * (q : ℂ) +
        ∑ n : Fin M, (((n : ℕ) + 1 : ℕ) : ℂ) * (a n * bdag n + adag n * b n) := by
  let cPi : ℂ := ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)
  let r (n : Fin M) : ℂ := ((Real.sqrt ((n : ℕ) + 1))⁻¹ : ℂ)
  let u₁ (n : Fin M) := cPi * (r n * (Complex.I * (((n : ℕ) + 1 : ℕ) : ℂ) * a n))
  let v₁ (n : Fin M) := cPi * (-r n * (Complex.I * (((n : ℕ) + 1 : ℕ) : ℂ) * adag n))
  let u₂ (n : Fin M) := cPi * (r n * (Complex.I * (((n : ℕ) + 1 : ℕ) : ℂ) * b n))
  let v₂ (n : Fin M) := cPi * (-r n * (Complex.I * (((n : ℕ) + 1 : ℕ) : ℂ) * bdag n))
  have hc₁ := fourierOsc_continuous M u₁ v₁
  have hc₂ := fourierOsc_continuous M u₂ v₂
  have hadd {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ + g θ) = (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) +
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ :=
    intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  rw [show (fun θ ↦ modeFieldThetaDeriv M p a adag θ * modeFieldThetaDeriv M q b bdag θ) =
      fun θ ↦ ((p : ℂ) * (q : ℂ)) + (p : ℂ) * fourierOsc M u₂ v₂ θ +
        (q : ℂ) * fourierOsc M u₁ v₁ θ + fourierOsc M u₁ v₁ θ * fourierOsc M u₂ v₂ θ from by
      ext θ
      have hL : modeFieldThetaDeriv M p a adag θ = (p : ℂ) + fourierOsc M u₁ v₁ θ := by
        simp only [modeFieldThetaDeriv_def, fourierOsc_def, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun n _ ↦ ?_; dsimp [cPi, r, u₁, v₁]; ring
      have hR : modeFieldThetaDeriv M q b bdag θ = (q : ℂ) + fourierOsc M u₂ v₂ θ := by
        simp only [modeFieldThetaDeriv_def, fourierOsc_def, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun n _ ↦ ?_; dsimp [cPi, r, u₂, v₂]; ring
      rw [hL, hR]; ring,
    hadd, hadd, hadd, intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral_fourierOsc,
    intervalIntegral_fourierOsc, intervalIntegral_fourierOsc_mul]
  · have hcPi_sq : cPi * cPi * (2 * Real.pi : ℂ) = 1 := by
      dsimp [cPi]
      exact_mod_cast (show (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
        (2 * Real.pi) = 1 by
        rw [← mul_inv, Real.mul_self_sqrt (by positivity), inv_mul_cancel₀ (by positivity)])
    have hr_sq (n : Fin M) : r n * r n * (((n : ℕ) + 1 : ℕ) : ℂ) = 1 := by
      dsimp [r]
      exact_mod_cast (show (Real.sqrt ((n : ℕ) + 1))⁻¹ * (Real.sqrt ((n : ℕ) + 1))⁻¹ *
        ((n : ℕ) + 1 : ℝ) = 1 by
        rw [← mul_inv, Real.mul_self_sqrt (by positivity), inv_mul_cancel₀ (by positivity)])
    rw [show (2 * Real.pi : ℂ) * ∑ n : Fin M, (u₁ n * v₂ n + v₁ n * u₂ n) =
        ∑ n : Fin M, (((n : ℕ) + 1 : ℕ) : ℂ) * (a n * bdag n + adag n * b n) from by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [show (2 * Real.pi : ℂ) * (u₁ n * v₂ n + v₁ n * u₂ n) =
          (cPi * cPi * (2 * Real.pi : ℂ)) * (r n * r n * (((n : ℕ) + 1 : ℕ) : ℂ)) *
          (-(Complex.I * Complex.I)) * (((n : ℕ) + 1 : ℕ) : ℂ) *
          (a n * bdag n + adag n * b n) from by dsimp [u₁, v₁, u₂, v₂]; ring,
          hcPi_sq, hr_sq, Complex.I_mul_I]; ring,
      show ((2 * Real.pi - 0 : ℝ) • ((p : ℂ) * (q : ℂ))) = 2 * Real.pi * (p : ℂ) * (q : ℂ) from by
        rw [sub_zero, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring]
    simp only [mul_zero, add_zero]
  all_goals fun_prop

/-- Leading-order integrand of the $(2, 1)$ large-momentum Hamiltonian. -/
noncomputable def ham21LeadIntegrand (γ : ℝ) (M : ℕ) (p₁ p₂ pbar₁ : ℝ)
    (a₁ a₁dag a₂ a₂dag b₁ b₁dag : Fin M → ℂ) (θ : ℝ) : ℂ :=
  ((modeFieldThetaDeriv M p₁ a₁ a₁dag θ ^ 2 + modeFieldThetaDeriv M p₂ a₂ a₂dag θ ^ 2 +
    modeFieldThetaDeriv M pbar₁ b₁dag b₁ θ ^ 2) / 2) * (Real.cosh γ : ℂ) +
    (modeFieldThetaDeriv M p₁ a₁ a₁dag θ * modeFieldThetaDeriv M pbar₁ b₁dag b₁ θ) *
      (Real.sinh γ : ℂ)

theorem ham21LeadIntegrand_def (γ : ℝ) (M : ℕ) (p₁ p₂ pbar₁ : ℝ)
    (a₁ a₁dag a₂ a₂dag b₁ b₁dag : Fin M → ℂ) (θ : ℝ) :
    ham21LeadIntegrand γ M p₁ p₂ pbar₁ a₁ a₁dag a₂ a₂dag b₁ b₁dag θ =
      ((modeFieldThetaDeriv M p₁ a₁ a₁dag θ ^ 2 + modeFieldThetaDeriv M p₂ a₂ a₂dag θ ^ 2 +
        modeFieldThetaDeriv M pbar₁ b₁dag b₁ θ ^ 2) / 2) * (Real.cosh γ : ℂ) +
        (modeFieldThetaDeriv M p₁ a₁ a₁dag θ * modeFieldThetaDeriv M pbar₁ b₁dag b₁ θ) *
          (Real.sinh γ : ℂ) := by
  unfold ham21LeadIntegrand; rfl

/-- Exact cylinder integral of the leading-order $(2, 1)$ large-momentum Hamiltonian. -/
theorem intervalIntegral_ham21Lead (γ : ℝ) (M : ℕ) (p₁ p₂ pbar₁ : ℝ)
    (a₁ a₁dag a₂ a₂dag b₁ b₁dag : Fin M → ℂ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ham21LeadIntegrand γ M p₁ p₂ pbar₁ a₁ a₁dag a₂ a₂dag b₁ b₁dag θ) =
      (Real.pi * ((p₁ : ℂ) ^ 2 + (p₂ : ℂ) ^ 2 + (pbar₁ : ℂ) ^ 2) +
        (1 / 2 : ℂ) * ∑ n : Fin M, (((n : ℕ) + 1 : ℕ) : ℂ) *
          ((a₁ n * a₁dag n + a₁dag n * a₁ n) + (a₂ n * a₂dag n + a₂dag n * a₂ n) +
            (b₁dag n * b₁ n + b₁ n * b₁dag n))) * (Real.cosh γ : ℂ) +
      (2 * Real.pi * (p₁ : ℂ) * (pbar₁ : ℂ) +
        ∑ n : Fin M, (((n : ℕ) + 1 : ℕ) : ℂ) * (a₁ n * b₁ n + a₁dag n * b₁dag n)) *
        (Real.sinh γ : ℂ) := by
  have hc (p : ℝ) (u v : Fin M → ℂ) : Continuous (modeFieldThetaDeriv M p u v) := by
    change Continuous fun θ ↦ modeFieldThetaDeriv M p u v θ
    simp only [modeFieldThetaDeriv_def, fourierOsc_def]; fun_prop
  have h1 := hc p₁ a₁ a₁dag; have h2 := hc p₂ a₂ a₂dag; have h3 := hc pbar₁ b₁dag b₁
  have hadd {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ + g θ) = (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) +
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ :=
    intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  rw [show (fun θ ↦ ham21LeadIntegrand γ M p₁ p₂ pbar₁ a₁ a₁dag a₂ a₂dag b₁ b₁dag θ) =
      fun θ ↦ (Real.cosh γ : ℂ) * (1 / 2 : ℂ) *
        ((modeFieldThetaDeriv M p₁ a₁ a₁dag θ * modeFieldThetaDeriv M p₁ a₁ a₁dag θ) +
        (modeFieldThetaDeriv M p₂ a₂ a₂dag θ * modeFieldThetaDeriv M p₂ a₂ a₂dag θ) +
        (modeFieldThetaDeriv M pbar₁ b₁dag b₁ θ * modeFieldThetaDeriv M pbar₁ b₁dag b₁ θ)) +
        (Real.sinh γ : ℂ) *
        (modeFieldThetaDeriv M p₁ a₁ a₁dag θ * modeFieldThetaDeriv M pbar₁ b₁dag b₁ θ) from by
      ext θ; rw [ham21LeadIntegrand_def]; ring,
    hadd, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hadd, hadd, intervalIntegral_modeDeriv_mul, intervalIntegral_modeDeriv_mul,
    intervalIntegral_modeDeriv_mul, intervalIntegral_modeDeriv_mul]
  · simp only [mul_add, Finset.sum_add_distrib]; ring
  all_goals fun_prop

/-- Leading level-$n$ $(2, 1)$ oscillator Hamiltonian on the 3-mode Fock space
`MvPolynomial (Fin 3) ℂ` (modes `0 ↦ a₁`, `1 ↦ a₂`, `2 ↦ b₁`). -/
noncomputable def h21Osc (γ : ℝ) (n : ℕ) : Module.End ℂ (MvPolynomial (Fin 3) ℂ) :=
  (n : ℂ) • ((Real.cosh γ : ℂ) • (fockNumber 0 + fockNumber 1 + fockNumber 2) +
    (Real.sinh γ : ℂ) • (fockAnnih 0 * fockAnnih 2 + fockCreate 0 * fockCreate 2))
theorem h21Osc_def (γ : ℝ) (n : ℕ) : h21Osc γ n =
    (n : ℂ) • ((Real.cosh γ : ℂ) • (fockNumber 0 + fockNumber 1 + fockNumber 2) +
      (Real.sinh γ : ℂ) • (fockAnnih 0 * fockAnnih 2 + fockCreate 0 * fockCreate 2)) := by
  unfold h21Osc; rfl

theorem coeff_h21Osc_monomial_raise (γ : ℝ) (n : ℕ) (f : Fin 3 →₀ ℕ) :
    (h21Osc γ n (MvPolynomial.monomial f 1)).coeff
      (f + Finsupp.single 0 1 + Finsupp.single 2 1) = (n : ℂ) * (Real.sinh γ : ℂ) := by
  set g : Fin 3 →₀ ℕ := f + Finsupp.single 0 1 + Finsupp.single 2 1
  have hfg : f ≠ g := fun h ↦ by
    have h0 := congrArg (fun u : Fin 3 →₀ ℕ ↦ u 0) h; simp [g] at h0
  have hsub : f - Finsupp.single (2 : Fin 3) 1 - Finsupp.single (0 : Fin 3) 1 ≠ g := fun h ↦ by
    have h0 := congrArg (fun u : Fin 3 →₀ ℕ ↦ u 0) h; simp [g] at h0
  have hN (k : Fin 3) : (fockNumber k (MvPolynomial.monomial f 1)).coeff g = 0 := by
    rw [fockNumber_monomial, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_monomial]
    simp [hfg]
  have hAA : ((fockAnnih (0 : Fin 3) * fockAnnih 2 :
      Module.End ℂ (MvPolynomial (Fin 3) ℂ)) (MvPolynomial.monomial f 1)).coeff g = 0 := by
    change (fockAnnih 0 (fockAnnih 2 (MvPolynomial.monomial f 1))).coeff g = 0
    simp only [fockAnnih_apply, MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial]
    simp [hsub]
  have hCC : ((fockCreate (0 : Fin 3) * fockCreate 2 :
      Module.End ℂ (MvPolynomial (Fin 3) ℂ)) (MvPolynomial.monomial f 1)).coeff g = 1 := by
    change (fockCreate 0 (fockCreate 2 (MvPolynomial.monomial f 1))).coeff g = 1
    simp only [fockCreate_apply]
    rw [show MvPolynomial.X (0 : Fin 3) = MvPolynomial.monomial (Finsupp.single 0 1) (1 : ℂ)
        from rfl,
      show MvPolynomial.X (2 : Fin 3) = MvPolynomial.monomial (Finsupp.single 2 1) (1 : ℂ)
        from rfl,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul,
      show Finsupp.single (0 : Fin 3) 1 + (Finsupp.single 2 1 + f) = g from by
        simp only [g]; abel, MvPolynomial.coeff_monomial]
    simp
  change MvPolynomial.lcoeff ℂ g (h21Osc γ n (MvPolynomial.monomial f 1)) =
    (n : ℂ) * (Real.sinh γ : ℂ)
  rw [h21Osc_def]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add, smul_eq_mul,
    MvPolynomial.lcoeff_apply, hN 0, hN 1, hN 2, hAA, hCC]
  ring

/-- Eigenstate-mixing no-go theorem: for $\gamma \neq 0$ and $n \ge 1$, no Fock number basis
monomial is an eigenstate of `h21Osc γ n`. -/
theorem h21Osc_no_monomial_eigenvector {γ : ℝ} (hγ : γ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (f : Fin 3 →₀ ℕ) (μ : ℂ) :
    h21Osc γ n (MvPolynomial.monomial f 1) ≠ μ • MvPolynomial.monomial f 1 := by
  set g : Fin 3 →₀ ℕ := f + Finsupp.single 0 1 + Finsupp.single 2 1
  have hfg : f ≠ g := fun h ↦ by
    have h0 := congrArg (fun u : Fin 3 →₀ ℕ ↦ u 0) h; simp [g] at h0
  intro heq
  have hcoeff := congrArg (fun P : MvPolynomial (Fin 3) ℂ ↦ P.coeff g) heq
  rw [coeff_h21Osc_monomial_raise, MvPolynomial.coeff_smul, smul_eq_mul,
    MvPolynomial.coeff_monomial] at hcoeff
  simp only [hfg, ↓reduceIte, mul_zero] at hcoeff
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsh0 : (Real.sinh γ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mt Real.sinh_eq_zero.mp hγ)
  exact mul_ne_zero hn0 hsh0 hcoeff

/-! ### 4. Formal (1, 1) and (2, 2) Field Redefinitions -/

/-- Hyperbolic field redefinition $\Phi = \cosh(\gamma/2)\phi + \sinh(\gamma/2)\overbar{\phi}$. -/
noncomputable def hyperbolicFieldPhi (γ φ φbar : ℝ) : ℝ :=
  Real.cosh (γ / 2) * φ + Real.sinh (γ / 2) * φbar
theorem hyperbolicFieldPhi_def (γ φ φbar : ℝ) : hyperbolicFieldPhi γ φ φbar =
    Real.cosh (γ / 2) * φ + Real.sinh (γ / 2) * φbar := by unfold hyperbolicFieldPhi; rfl

/-- Hyperbolic field redefinition
$\overbar{\Phi} = \sinh(\gamma/2)\phi + \cosh(\gamma/2)\overbar{\phi}$. -/
noncomputable def hyperbolicFieldPhiBar (γ φ φbar : ℝ) : ℝ :=
  Real.sinh (γ / 2) * φ + Real.cosh (γ / 2) * φbar
theorem hyperbolicFieldPhiBar_def (γ φ φbar : ℝ) : hyperbolicFieldPhiBar γ φ φbar =
    Real.sinh (γ / 2) * φ + Real.cosh (γ / 2) * φbar := by unfold hyperbolicFieldPhiBar; rfl

/-- Inverse hyperbolic field redefinition
$\phi = \cosh(\gamma/2)\Phi - \sinh(\gamma/2)\overbar{\Phi}$. -/
noncomputable def invHyperbolicPhi (γ Φ Φbar : ℝ) : ℝ :=
  Real.cosh (γ / 2) * Φ - Real.sinh (γ / 2) * Φbar
theorem invHyperbolicPhi_def (γ Φ Φbar : ℝ) : invHyperbolicPhi γ Φ Φbar =
    Real.cosh (γ / 2) * Φ - Real.sinh (γ / 2) * Φbar := by unfold invHyperbolicPhi; rfl

/-- Inverse hyperbolic field redefinition
$\overbar{\phi} = -\sinh(\gamma/2)\Phi + \cosh(\gamma/2)\overbar{\Phi}$. -/
noncomputable def invHyperbolicPhiBar (γ Φ Φbar : ℝ) : ℝ :=
  -Real.sinh (γ / 2) * Φ + Real.cosh (γ / 2) * Φbar
theorem invHyperbolicPhiBar_def (γ Φ Φbar : ℝ) : invHyperbolicPhiBar γ Φ Φbar =
    -Real.sinh (γ / 2) * Φ + Real.cosh (γ / 2) * Φbar := by unfold invHyperbolicPhiBar; rfl

theorem invHyperbolic_hyperbolic (γ φ φbar : ℝ) :
    invHyperbolicPhi γ (hyperbolicFieldPhi γ φ φbar) (hyperbolicFieldPhiBar γ φ φbar) = φ ∧
    invHyperbolicPhiBar γ (hyperbolicFieldPhi γ φ φbar) (hyperbolicFieldPhiBar γ φ φbar) =
      φbar := by
  have h1 := cosh_half_sq_sub_sinh_half_sq γ
  simp only [invHyperbolicPhi_def, invHyperbolicPhiBar_def, hyperbolicFieldPhi_def,
    hyperbolicFieldPhiBar_def]
  exact ⟨by linear_combination φ * h1, by linear_combination φbar * h1⟩

/-- Formal $(1, 1)$ Lagrangian and Hamiltonian redefinition: the hyperbolic transformation
diagonalizes the deformed quadratic Lagrangian into free form. -/
theorem chiralLagrangian11_redef (γ φ' φdot φbar' φbardot : ℝ) :
    let Φ' := hyperbolicFieldPhi γ φ' φbar'
    let Φdot := hyperbolicFieldPhi γ φdot φbardot
    let Φbar' := hyperbolicFieldPhiBar γ φ' φbar'
    let Φbardot := hyperbolicFieldPhiBar γ φdot φbardot
    (Φ' * Φdot - Φbar' * Φbardot) / 2 - (Φ' ^ 2 + Φbar' ^ 2) / 2 =
      (φ' * φdot - φbar' * φbardot) / 2 -
        (Real.cosh γ * (φ' ^ 2 + φbar' ^ 2) / 2 + Real.sinh γ * (φ' * φbar')) := by
  have h1 := cosh_half_sq_sub_sinh_half_sq γ
  have h2 := cosh_half_sq_add_sinh_half_sq γ
  have h3 := two_mul_cosh_half_mul_sinh_half γ
  simp only [hyperbolicFieldPhi_def, hyperbolicFieldPhiBar_def]
  linear_combination ((φ' * φdot - φbar' * φbardot) / 2) * h1 -
    ((φ' ^ 2 + φbar' ^ 2) / 2) * h2 - (φ' * φbar') * h3

/-- Formal $(1, 1)$ equation-of-motion equivalence between redefined and deformed fields. -/
theorem eom11_redef_iff (γ φ' φdot φbar' φbardot : ℝ) :
    (φdot - φ' * Real.cosh γ - φbar' * Real.sinh γ = 0 ∧
      φbardot + φbar' * Real.cosh γ + φ' * Real.sinh γ = 0) ↔
    (hyperbolicFieldPhi γ φdot φbardot = hyperbolicFieldPhi γ φ' φbar' ∧
      hyperbolicFieldPhiBar γ φdot φbardot = -hyperbolicFieldPhiBar γ φ' φbar') := by
  have h1 := cosh_half_sq_sub_sinh_half_sq γ
  have h2 := cosh_half_sq_add_sinh_half_sq γ
  have h3 := two_mul_cosh_half_mul_sinh_half γ
  simp only [hyperbolicFieldPhi_def, hyperbolicFieldPhiBar_def]
  constructor
  · rintro ⟨e1, e2⟩
    rw [← h2, ← h3] at e1 e2
    refine ⟨?_, ?_⟩
    · linear_combination Real.cosh (γ / 2) * e1 + Real.sinh (γ / 2) * e2 +
        (Real.cosh (γ / 2) * φ' + Real.sinh (γ / 2) * φbar') * h1
    · linear_combination Real.sinh (γ / 2) * e1 + Real.cosh (γ / 2) * e2 -
        (Real.sinh (γ / 2) * φ' + Real.cosh (γ / 2) * φbar') * h1
  · rintro ⟨f1, f2⟩
    rw [← h2, ← h3]
    refine ⟨?_, ?_⟩
    · linear_combination Real.cosh (γ / 2) * f1 - Real.sinh (γ / 2) * f2 - φdot * h1
    · linear_combination -Real.sinh (γ / 2) * f1 + Real.cosh (γ / 2) * f2 - φbardot * h1

/-- Euclidean 2-vector $(r \cos\Theta, r \sin\Theta)$ for the $(2, 2)$ polar coordinate field
redefinition. -/
noncomputable def polarVec2 (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![r * Real.cos θ, r * Real.sin θ]
theorem polarVec2_def (r θ : ℝ) :
    polarVec2 r θ = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![r * Real.cos θ, r * Real.sin θ] := by
  unfold polarVec2; rfl

lemma norm_sq_polarVec2 (r θ : ℝ) : ‖polarVec2 r θ‖ ^ 2 = r ^ 2 := by
  rw [polarVec2_def, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs]
  change (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2
  linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ

/-- $(2, 2)$ polar coordinate simplification: for `0 ≤ r' * rbar'`,
`modMaxBornInfeldV γ 0 (chiralInvS u v) (chiralInvP u v)` equals
$\frac{1}{2}(r^{\prime 2} + \overbar{r}^{\prime 2})\cosh\gamma + r'\overbar{r}'\sinh\gamma$. -/
theorem modMaxBornInfeldV_two_two_polar (γ r' θ' rbar' θbar' : ℝ) (hnonneg : 0 ≤ r' * rbar') :
    modMaxBornInfeldV γ 0 (chiralInvS (polarVec2 r' θ') (polarVec2 rbar' θbar'))
      (chiralInvP (polarVec2 r' θ') (polarVec2 rbar' θbar')) =
      ((r' ^ 2 + rbar' ^ 2) / 2) * Real.cosh γ + (r' * rbar') * Real.sinh γ := by
  rw [modMaxBornInfeldV_zero_lam, chiralInvS_def, chiralInvP_def, norm_sq_polarVec2,
    norm_sq_polarVec2, show ((r' ^ 2 + rbar' ^ 2) / 2) ^ 2 - ((r' ^ 2 - rbar' ^ 2) / 2) ^ 2 =
      (r' * rbar') ^ 2 from by ring, Real.sqrt_sq hnonneg]
  ring

/-- Formal $(2, 2)$ polar and hyperbolic redefinition: under
$r' = \cosh(\gamma/2)\rho' - \sinh(\gamma/2)\overbar{\rho}'$ and
$\overbar{r}' = -\sinh(\gamma/2)\rho' + \cosh(\gamma/2)\overbar{\rho}'$ with
$r'\overbar{r}' \ge 0$, the $(2, 2)$ root-$\TT$ Hamiltonian reduces to
$\frac{1}{2}(\rho^{\prime 2} + \overbar{\rho}^{\prime 2})$. -/
theorem polar_hyperbolic_redef_ham22 (γ θ' θbar' ρ' ρbar' : ℝ)
    (hnonneg : 0 ≤ invHyperbolicPhi γ ρ' ρbar' * invHyperbolicPhiBar γ ρ' ρbar') :
    modMaxBornInfeldV γ 0
      (chiralInvS (polarVec2 (invHyperbolicPhi γ ρ' ρbar') θ')
        (polarVec2 (invHyperbolicPhiBar γ ρ' ρbar') θbar'))
      (chiralInvP (polarVec2 (invHyperbolicPhi γ ρ' ρbar') θ')
        (polarVec2 (invHyperbolicPhiBar γ ρ' ρbar') θbar')) =
      (ρ' ^ 2 + ρbar' ^ 2) / 2 := by
  rw [modMaxBornInfeldV_two_two_polar γ _ θ' _ θbar' hnonneg, invHyperbolicPhi_def,
    invHyperbolicPhiBar_def]
  have h1 := cosh_half_sq_sub_sinh_half_sq γ
  have h2 := cosh_half_sq_add_sinh_half_sq γ
  have h3 := two_mul_cosh_half_mul_sinh_half γ
  have hhyp : Real.cosh γ ^ 2 - Real.sinh γ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq γ
  linear_combination ((ρ' ^ 2 + ρbar' ^ 2) / 2 * Real.cosh γ) * h2 -
    ((ρ' ^ 2 + ρbar' ^ 2) / 2 * Real.sinh γ) * h3 -
    (ρ' * ρbar' * Real.cosh γ) * h3 + (ρ' * ρbar' * Real.sinh γ) * h2 +
    ((ρ' ^ 2 + ρbar' ^ 2) / 2) * hhyp

end Papers.arxiv_2403_18242
