module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Bravetti, Miguel Ángel García
   Ariza, Pablo Padilla, "Asymmetric Relaxations Through the Lens of Information Geometry",
   arXiv:2402.14267 (v2), https://arxiv.org/abs/2402.14267v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14267.DualGeometry
public import Papers.arxiv_2402_14267.IdealGasIsobaric
public import Papers.arxiv_2402_14267.QuantumPolylog
public import Papers.arxiv_2402_14267.QuantumIdealGas
public import PaperLib.Analysis.SpecialFunctions.RealPolylog
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Papers.arxiv_2402_14267.GeneralAsymmetry
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Classical Rigid-Container Ideal Gases and Appendix B Classical Limits

This module formalizes the classical rigid-container ideal gas equations (`Eq. (22)`), asymmetric
relaxation, and Appendix B classical limits (`\label{app:QG}`, `drafta.tex:619–630, 860–876`) of
`arXiv:2402.14267v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Classical rigid-gas thermodynamics (`Eq. (22)`)**: `rigidGasU`, `rigidGasN`, `rigidGasPsi`,
  `rigidGasC111`, `rigidGas_normalization_eq`, `hasDerivAt_rigidGasPsi_mu`,
  `contDiffOn_rigidGasPsi`, `rigidGas_legendre_identity`, `rigidGasC111_eq_neg_thirdDeriv`,
  `amariChentsovDual_rigidGasPsi`, `rigidGasC111_eq_neg_deriv_firstLaw`,
  `secondDeriv_rigidGasPsi_pos`, and `rigidGasC111_neg`.
- **Opposite asymmetry, Fig. 2 profile, and non-vacuity**: `rigidGas_cooling_faster_than_warming`,
  `rigidGas_equidistant_closer_hot`, `rigidGas_cooling_crit_min`,
  `rigidGas_equidistant_exists`, and `rigidGas_cooling_faster_than_warming_nonvacuous`.
- **Dilute fugacity vs. fixed-`μ` limits (`App. B`)**:
  `quantumGasC111_div_rigidGasC111_tendsto_one_fugacity`,
  `quantumGasC111_div_rigidGasC111_tendsto_one`, `quantumGasC111_tendsto_asymptotic_fixedMu`,
  `rigidGasC111_tendsto_asymptotic_fixedMu`, `quantumGas_classical_fixedMu_ratio_ne_one`, and
  `quantumGas_classical_fixedMu_box_ne_one`.

## Formalization Notes

- `drafta.tex` (`arXiv:2402.14267v2`, Appendix B `\label{app:QG}`,
  lines 868–876) asserts that keeping only the leading `T`-power (`T → ∞`) while substituting
  `Li_b(∓ξ) ≈ ∓ξ` (`ξ → 0`) reduces `C^{111}_±` to `C^{111}_c`. When `μ < 0` is held fixed while
  `T → ∞`, `ξ = exp(μ / (k_B T)) → 1`, so the leading scaling `-T^{a - 1} ξ` holds up to a
  positive constant factor (`quantumGasC111_tendsto_asymptotic_fixedMu`), whereas the ratio
  `C^{111}_± / C^{111}_c` converges to `∓ Li_{a + 2}(∓ 1) ≠ 1` (strictly `< 1` for Fermi–Dirac
  and `> 1` for Bose–Einstein, `quantumGas_classical_fixedMu_ratio_ne_one`). The true reduction
  `C^{111}_± / C^{111}_c → 1` holds uniformly in the dilute fugacity regime `ξ → 0⁺`
  (`quantumGasC111_div_rigidGasC111_tendsto_one_fugacity`).
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2402_14267

section ClassicalRigidGas

/-- Internal energy `U_c = A c k_B T^{c+1} exp(μ/(k_B T))` of a classical rigid-container ideal
gas (`Eq. (22a)`). -/
noncomputable def rigidGasU (A c kB T μ : ℝ) : ℝ :=
  A * c * kB * T ^ (c + 1) * Real.exp (μ / (kB * T))

/-- Definitional unfolding of `rigidGasU`. -/
theorem rigidGasU_def (A c kB T μ : ℝ) :
    rigidGasU A c kB T μ = A * c * kB * T ^ (c + 1) * Real.exp (μ / (kB * T)) := by
  rw [rigidGasU]

/-- Particle number `N_c = A T^c exp(μ/(k_B T))` of a classical rigid-container ideal gas
(`Eq. (22b)`). -/
noncomputable def rigidGasN (A c kB T μ : ℝ) : ℝ :=
  A * T ^ c * Real.exp (μ / (kB * T))

/-- Definitional unfolding of `rigidGasN`. -/
theorem rigidGasN_def (A c kB T μ : ℝ) :
    rigidGasN A c kB T μ = A * T ^ c * Real.exp (μ / (kB * T)) := by
  rw [rigidGasN]

/-- Massieu-type potential `ψ_c = A k_B T^{c+1} exp(μ/(k_B T))` of a classical rigid gas. -/
noncomputable def rigidGasPsi (A c kB T μ : ℝ) : ℝ :=
  A * kB * T ^ (c + 1) * Real.exp (μ / (kB * T))

/-- Definitional unfolding of `rigidGasPsi`. -/
theorem rigidGasPsi_def (A c kB T μ : ℝ) :
    rigidGasPsi A c kB T μ = A * kB * T ^ (c + 1) * Real.exp (μ / (kB * T)) := by
  rw [rigidGasPsi]

/-- Constant-`μ` Amari–Chentsov component `C^{111}_c` of a classical rigid gas (`App. B`,
`drafta.tex:865`). -/
noncomputable def rigidGasC111 (A c kB T μ : ℝ) : ℝ :=
  -A * kB ^ (-2 : ℤ) * T ^ (c - 5) * Real.exp (μ / (kB * T)) *
    (c * (c ^ 2 - 1) * kB ^ 3 * T ^ 3 - 3 * μ * (c - 1) * c * kB ^ 2 * T ^ 2 +
      3 * μ ^ 2 * (c - 1) * kB * T - μ ^ 3)

/-- Definitional unfolding of `rigidGasC111`. -/
theorem rigidGasC111_def (A c kB T μ : ℝ) :
    rigidGasC111 A c kB T μ =
      -A * kB ^ (-2 : ℤ) * T ^ (c - 5) * Real.exp (μ / (kB * T)) *
        (c * (c ^ 2 - 1) * kB ^ 3 * T ^ 3 - 3 * μ * (c - 1) * c * kB ^ 2 * T ^ 2 +
          3 * μ ^ 2 * (c - 1) * kB * T - μ ^ 3) := by
  rw [rigidGasC111]

/-- With `A = κ Γ(a + 1) k_B^{a + 1}` and `c = a + 1`, `rigidGas` matches the fugacity-`ξ`
leading approximation of `quantumGasU`, `quantumGasN`, and `quantumGasPsi`. -/
theorem rigidGas_normalization_eq (κ : ℝ) {a kB T : ℝ} (ha : a + 1 ≠ 0) (hkB : 0 < kB)
    (hT : 0 < T) (μ : ℝ) :
    let A := κ * Real.Gamma (a + 1) * kB ^ (a + 1)
    rigidGasU A (a + 1) kB T μ =
      κ * Real.Gamma (a + 2) * (kB * T) ^ (a + 2) * Real.exp (μ / (kB * T)) ∧
    rigidGasN A (a + 1) kB T μ =
      κ * Real.Gamma (a + 1) * (kB * T) ^ (a + 1) * Real.exp (μ / (kB * T)) ∧
    rigidGasPsi A (a + 1) kB T μ =
      κ * Real.Gamma (a + 1) * (kB * T) ^ (a + 2) * Real.exp (μ / (kB * T)) := by
  intro A
  have h1 : (kB * T) ^ (a + 1) = kB ^ (a + 1) * T ^ (a + 1) :=
    Real.mul_rpow hkB.le hT.le
  have h2 : (kB * T) ^ (a + 2) = kB ^ (a + 1) * kB * T ^ (a + 2) := by
    rw [Real.mul_rpow hkB.le hT.le, show a + 2 = (a + 1) + 1 by ring,
      Real.rpow_add_one hkB.ne' (a + 1)]
  refine ⟨?_, ?_, ?_⟩
  · rw [rigidGasU_def, h2, show a + 2 = (a + 1) + 1 by ring, Real.Gamma_add_one ha]
    dsimp [A]
    ring
  · rw [rigidGasN_def, h1]
    dsimp [A]
    ring
  · rw [rigidGasPsi_def, h2]
    dsimp [A]
    ring

private lemma hasDerivAt_rpow_mul_exp_inv (m kB μ : ℝ) {τ : ℝ} (hkB : 0 < kB) (hτ : 0 < τ) :
    HasDerivAt (fun x : ℝ ↦ x ^ m * Real.exp (μ / (kB * x)))
      (m * τ ^ (m - 1) * Real.exp (μ / (kB * τ)) -
        (μ / kB) * τ ^ (m - 2) * Real.exp (μ / (kB * τ))) τ := by
  have hr := Real.hasDerivAt_rpow_const (x := τ) (p := m) (Or.inl hτ.ne')
  have hexp := (hasDerivAt_div_mul kB μ hkB hτ).exp
  refine (hr.mul hexp).congr_deriv ?_
  have hpow : τ ^ m * τ ^ (-2 : ℝ) = τ ^ (m - 2) := by
    rw [← Real.rpow_add hτ]
    ring_nf
  have hinv2 : (τ ^ 2)⁻¹ = τ ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hτ.le, Real.rpow_two]
  calc
    m * τ ^ (m - 1) * Real.exp (μ / (kB * τ)) +
        τ ^ m * (Real.exp (μ / (kB * τ)) * -(μ / (kB * τ ^ 2)))
        = m * τ ^ (m - 1) * Real.exp (μ / (kB * τ)) -
            (μ / kB) * (τ ^ m * (τ ^ 2)⁻¹) * Real.exp (μ / (kB * τ)) := by ring
    _ = m * τ ^ (m - 1) * Real.exp (μ / (kB * τ)) -
          (μ / kB) * τ ^ (m - 2) * Real.exp (μ / (kB * τ)) := by rw [hinv2, hpow]

private noncomputable def rgPsi1 (A c kB μ τ : ℝ) : ℝ :=
  A * ((c + 1) * kB * τ ^ c - μ * τ ^ (c - 1)) * Real.exp (μ / (kB * τ))

private noncomputable def rgPsi2 (A c kB μ τ : ℝ) : ℝ :=
  A * kB⁻¹ * (c * (c + 1) * kB ^ 2 * τ ^ (c - 1) - 2 * c * μ * kB * τ ^ (c - 2) +
    μ ^ 2 * τ ^ (c - 3)) * Real.exp (μ / (kB * τ))

/-- Partial derivative wrt `μ`: `∂ψ_c/∂μ = N_c`. -/
theorem hasDerivAt_rigidGasPsi_mu (A c kB T μ : ℝ) (hkB : 0 < kB) (hT : 0 < T) :
    HasDerivAt (fun ν ↦ rigidGasPsi A c kB T ν) (rigidGasN A c kB T μ) μ := by
  have harg : HasDerivAt (fun ν : ℝ ↦ ν / (kB * T)) (kB * T)⁻¹ μ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id μ).div_const (kB * T)
  have hd := (harg.exp).const_mul (A * kB * T ^ (c + 1))
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun ν ↦
    (rigidGasPsi_def A c kB T ν).symm)).congr_deriv ?_
  rw [rigidGasN_def, Real.rpow_add_one hT.ne' c]
  field_simp [hkB.ne', hT.ne']

private lemma hasDerivAt_rigidGasPsi_T (A c kB μ : ℝ) {T : ℝ} (hkB : 0 < kB) (hT : 0 < T) :
    HasDerivAt (fun τ ↦ rigidGasPsi A c kB τ μ) (rgPsi1 A c kB μ T) T := by
  have hd := (hasDerivAt_rpow_mul_exp_inv (c + 1) kB μ hkB hT).const_mul (A * kB)
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
    rw [rigidGasPsi_def]; ring)).congr_deriv ?_
  dsimp [rgPsi1]
  rw [show c + 1 - 1 = c by ring, show c + 1 - 2 = c - 1 by ring]
  field_simp [hkB.ne']

private lemma hasDerivAt_rgPsi1_T (A c kB μ : ℝ) {T : ℝ} (hkB : 0 < kB) (hT : 0 < T) :
    HasDerivAt (rgPsi1 A c kB μ) (rgPsi2 A c kB μ T) T := by
  have h1 := (hasDerivAt_rpow_mul_exp_inv c kB μ hkB hT).const_mul ((c + 1) * kB)
  have h2 := (hasDerivAt_rpow_mul_exp_inv (c - 1) kB μ hkB hT).const_mul μ
  have hd := (h1.sub h2).const_mul A
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
    dsimp [rgPsi1]; ring)).congr_deriv ?_
  dsimp [rgPsi2]
  rw [show c - 1 - 1 = c - 2 by ring, show c - 1 - 2 = c - 3 by ring]
  field_simp [hkB.ne']
  ring

private lemma hasDerivAt_rgPsi2_T (A c kB μ : ℝ) {T : ℝ} (hkB : 0 < kB) (hT : 0 < T) :
    HasDerivAt (rgPsi2 A c kB μ) (-rigidGasC111 A c kB T μ) T := by
  have h1 := (hasDerivAt_rpow_mul_exp_inv (c - 1) kB μ hkB hT).const_mul (c * (c + 1) * kB ^ 2)
  have h2 := (hasDerivAt_rpow_mul_exp_inv (c - 2) kB μ hkB hT).const_mul (2 * c * μ * kB)
  have h3 := (hasDerivAt_rpow_mul_exp_inv (c - 3) kB μ hkB hT).const_mul (μ ^ 2)
  have hd := ((h1.sub h2).add h3).const_mul (A * kB⁻¹)
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
    dsimp [rgPsi2]; ring)).congr_deriv ?_
  have hT3 : T ^ (c - 2) = T ^ (c - 5) * T ^ 3 := by
    rw [← Real.rpow_natCast T 3, ← Real.rpow_add hT]
    ring_nf
  have hT2 : T ^ (c - 3) = T ^ (c - 5) * T ^ 2 := by
    rw [← Real.rpow_natCast T 2, ← Real.rpow_add hT]
    ring_nf
  have hT1 : T ^ (c - 4) = T ^ (c - 5) * T := by
    rw [show c - 4 = (c - 5) + 1 by ring, Real.rpow_add_one hT.ne']
  rw [rigidGasC111_def, show kB ^ (-2 : ℤ) = (kB ^ 2)⁻¹ by norm_num [zpow_neg]]
  rw [show c - 1 - 1 = c - 2 by ring, show c - 1 - 2 = c - 3 by ring,
    show c - 2 - 1 = c - 3 by ring, show c - 2 - 2 = c - 4 by ring,
    show c - 3 - 1 = c - 4 by ring, show c - 3 - 2 = c - 5 by ring,
    hT3, hT2, hT1]
  field_simp [hkB.ne']
  ring

/-- Smoothness of `τ ↦ rigidGasPsi A c kB τ μ` of any order `n : ℕ` on `Ioi 0`. -/
theorem contDiffOn_rigidGasPsi (n : ℕ) (A c kB μ : ℝ) (hkB : 0 < kB) :
    ContDiffOn ℝ n (fun τ ↦ rigidGasPsi A c kB τ μ) (Ioi 0) := by
  intro T hT
  rw [mem_Ioi] at hT
  have harg : ContDiffAt ℝ n (fun τ : ℝ ↦ μ / (kB * τ)) T :=
    contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id) (mul_pos hkB hT).ne'
  have hcd : ContDiffAt ℝ n (fun τ : ℝ ↦
      A * kB * τ ^ (c + 1) * Real.exp (μ / (kB * τ))) T :=
    ((contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hT.ne')).mul harg.exp)
  exact (hcd.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦
    (rigidGasPsi_def A c kB τ μ).symm)).contDiffWithinAt

/-- Legendre identity `T ∂ψ_c/∂T + μ N_c - ψ_c = U_c` for the classical rigid gas. -/
theorem rigidGas_legendre_identity (A c kB T μ : ℝ) (hkB : 0 < kB) (hT : 0 < T) :
    T * deriv (fun τ ↦ rigidGasPsi A c kB τ μ) T + μ * rigidGasN A c kB T μ -
      rigidGasPsi A c kB T μ = rigidGasU A c kB T μ := by
  rw [(hasDerivAt_rigidGasPsi_T A c kB μ hkB hT).deriv]
  dsimp [rgPsi1]
  rw [rigidGasN_def, rigidGasPsi_def, rigidGasU_def, Real.rpow_add_one hT.ne' c]
  have hT1 : T * T ^ (c - 1) = T ^ c := by
    rw [show c = (c - 1) + 1 by ring, Real.rpow_add_one hT.ne']
    ring
  calc
    T * (A * ((c + 1) * kB * T ^ c - μ * T ^ (c - 1)) * Real.exp (μ / (kB * T))) +
        μ * (A * T ^ c * Real.exp (μ / (kB * T))) -
        A * kB * (T ^ c * T) * Real.exp (μ / (kB * T))
        = A * (T * T ^ (c - 1)) * (-μ) * Real.exp (μ / (kB * T)) +
            A * T ^ c * μ * Real.exp (μ / (kB * T)) +
            A * c * kB * (T ^ c * T) * Real.exp (μ / (kB * T)) := by ring
    _ = A * c * kB * (T ^ c * T) * Real.exp (μ / (kB * T)) := by rw [hT1]; ring

/-- Verification that `rigidGasC111` equals `-∂³ψ_c/∂T³` (`App. B`, `drafta.tex:865`). -/
theorem rigidGasC111_eq_neg_thirdDeriv (A c kB T μ : ℝ) (hkB : 0 < kB) (hT : 0 < T) :
    rigidGasC111 A c kB T μ =
      -deriv (deriv (deriv (fun τ ↦ rigidGasPsi A c kB τ μ))) T := by
  have hev1 : deriv (fun τ ↦ rigidGasPsi A c kB τ μ) =ᶠ[𝓝 T] rgPsi1 A c kB μ := by
    filter_upwards [lt_mem_nhds hT] with τ hτ
    exact (hasDerivAt_rigidGasPsi_T A c kB μ hkB hτ).deriv
  have hev2 : deriv (deriv (fun τ ↦ rigidGasPsi A c kB τ μ)) =ᶠ[𝓝 T] rgPsi2 A c kB μ := by
    filter_upwards [hev1.eventuallyEq_nhds, lt_mem_nhds hT] with τ hfdτ hτ
    rw [hfdτ.deriv_eq, (hasDerivAt_rgPsi1_T A c kB μ hkB hτ).deriv]
  have hd3 := (hasDerivAt_rgPsi2_T A c kB μ hkB hT).congr_of_eventuallyEq hev2
  rw [hd3.deriv, neg_neg]

/-- Evaluation of `amariChentsovDual` on `T ↦ rigidGasPsi` recovers `rigidGasC111`. -/
theorem amariChentsovDual_rigidGasPsi (A c kB T μ : ℝ) (hkB : 0 < kB) (hT : 0 < T) :
    amariChentsovDual (fun τ ↦ rigidGasPsi A c kB τ μ) T 1 1 1 = rigidGasC111 A c kB T μ := by
  rw [amariChentsovDual_real, rigidGasC111_eq_neg_thirdDeriv A c kB T μ hkB hT]
  ring

/-- Appendix B First-Law derivation check for the classical rigid gas (`drafta.tex:856–865`). -/
theorem rigidGasC111_eq_neg_deriv_firstLaw (A c kB T μ : ℝ) (hkB : 0 < kB) (hT : 0 < T) :
    rigidGasC111 A c kB T μ =
      -deriv (fun τ ↦ (1 / τ) * deriv (fun s ↦ rigidGasU A c kB s μ) τ -
        (μ / τ) * deriv (fun s ↦ rigidGasN A c kB s μ) τ) T := by
  have hU_deriv : ∀ τ : ℝ, 0 < τ →
      HasDerivAt (fun s ↦ rigidGasU A c kB s μ) (c * rgPsi1 A c kB μ τ) τ := fun τ hτ ↦ by
    have heq : (fun s ↦ rigidGasU A c kB s μ) =
        fun s ↦ c * rigidGasPsi A c kB s μ := funext fun s ↦ by
      rw [rigidGasU_def, rigidGasPsi_def]
      ring
    rw [heq]
    exact (hasDerivAt_rigidGasPsi_T A c kB μ hkB hτ).const_mul c
  have hN_deriv : ∀ τ : ℝ, 0 < τ →
      HasDerivAt (fun s ↦ rigidGasN A c kB s μ)
        (A * (c * τ ^ (c - 1) - (μ / kB) * τ ^ (c - 2)) * Real.exp (μ / (kB * τ))) τ :=
    fun τ hτ ↦ by
      have hd := (hasDerivAt_rpow_mul_exp_inv c kB μ hkB hτ).const_mul A
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        rw [rigidGasN_def]; ring)).congr_deriv ?_
      ring
  have hev : (fun τ ↦ (1 / τ) * deriv (fun s ↦ rigidGasU A c kB s μ) τ -
      (μ / τ) * deriv (fun s ↦ rigidGasN A c kB s μ) τ) =ᶠ[𝓝 T] rgPsi2 A c kB μ := by
    filter_upwards [lt_mem_nhds hT] with τ hτ
    rw [(hU_deriv τ hτ).deriv, (hN_deriv τ hτ).deriv]
    have hTc : τ ^ c = τ ^ (c - 1) * τ := by
      rw [← Real.rpow_add_one hτ.ne' (c - 1), sub_add_cancel]
    have hTc1 : τ ^ (c - 1) = τ ^ (c - 2) * τ := by
      rw [← Real.rpow_add_one hτ.ne' (c - 2), show c - 2 + 1 = c - 1 by ring]
    have hTc2 : τ ^ (c - 2) = τ ^ (c - 3) * τ := by
      rw [← Real.rpow_add_one hτ.ne' (c - 3), show c - 3 + 1 = c - 2 by ring]
    dsimp [rgPsi1, rgPsi2]
    rw [hTc, hTc1, hTc2]
    field_simp [hkB.ne', hτ.ne']
    ring
  rw [hev.deriv_eq, (hasDerivAt_rgPsi2_T A c kB μ hkB hT).deriv, neg_neg]

/-- Second derivative `∂²ψ_c/∂T² > 0` for `A > 0, c ≥ 1, kB > 0, T > 0, μ < 0`. -/
theorem secondDeriv_rigidGasPsi_pos {A c kB T μ : ℝ}
    (hA : 0 < A) (hc : 1 ≤ c) (hkB : 0 < kB) (hT : 0 < T) (hμ : μ < 0) :
    0 < deriv (deriv (fun τ ↦ rigidGasPsi A c kB τ μ)) T := by
  have hev1 : deriv (fun τ ↦ rigidGasPsi A c kB τ μ) =ᶠ[𝓝 T] rgPsi1 A c kB μ := by
    filter_upwards [lt_mem_nhds hT] with τ hτ
    exact (hasDerivAt_rigidGasPsi_T A c kB μ hkB hτ).deriv
  rw [hev1.deriv_eq, (hasDerivAt_rgPsi1_T A c kB μ hkB hT).deriv]
  dsimp [rgPsi2]
  have h1 : 0 < c * (c + 1) * kB ^ 2 * T ^ (c - 1) := by positivity
  have h2 : 0 < -2 * c * μ * kB * T ^ (c - 2) := by
    have : 0 < -2 * c * μ := by nlinarith
    positivity
  have h3 : 0 < μ ^ 2 * T ^ (c - 3) := by
    have : 0 < μ ^ 2 := sq_pos_of_neg hμ
    positivity
  have hsum : 0 < c * (c + 1) * kB ^ 2 * T ^ (c - 1) - 2 * c * μ * kB * T ^ (c - 2) +
      μ ^ 2 * T ^ (c - 3) := by linarith
  positivity

/-- **Strict negativity of `C^{111}_c`** (`App. B`, `drafta.tex:628, 865`):
for `A > 0, c ≥ 1, kB > 0, T > 0, μ < 0`, `rigidGasC111 A c kB T μ < 0`. -/
theorem rigidGasC111_neg {A c kB T μ : ℝ}
    (hA : 0 < A) (hc : 1 ≤ c) (hkB : 0 < kB) (hT : 0 < T) (hμ : μ < 0) :
    rigidGasC111 A c kB T μ < 0 := by
  rw [rigidGasC111_def]
  have hc1 : 0 ≤ c - 1 := by linarith
  have hc2 : 0 ≤ c ^ 2 - 1 := by nlinarith
  have hneg_mu : 0 < -μ := neg_pos.mpr hμ
  have h1 : 0 ≤ c * (c ^ 2 - 1) * kB ^ 3 * T ^ 3 := by positivity
  have h2 : 0 ≤ -3 * μ * (c - 1) * c * kB ^ 2 * T ^ 2 := by
    have : 0 ≤ 3 * (-μ) * (c - 1) * c * kB ^ 2 * T ^ 2 := by positivity
    linarith
  have h3 : 0 ≤ 3 * μ ^ 2 * (c - 1) * kB * T := by positivity
  have h4 : 0 < -μ ^ 3 := by nlinarith [sq_pos_of_neg hμ]
  have hpoly : 0 < c * (c ^ 2 - 1) * kB ^ 3 * T ^ 3 -
      3 * μ * (c - 1) * c * kB ^ 2 * T ^ 2 + 3 * μ ^ 2 * (c - 1) * kB * T - μ ^ 3 := by linarith
  have hpref : 0 < A * kB ^ (-2 : ℤ) * T ^ (c - 5) * Real.exp (μ / (kB * T)) := by
    have : 0 < kB ^ (-2 : ℤ) := zpow_pos hkB _
    positivity
  nlinarith

/-- **Classical rigid-gas opposite relaxation asymmetry** (`drafta.tex:619–630`):
at constant `μ < 0` with `A > 0, c ≥ 1`, classical rigid ideal gases cool down strictly faster
than they warm up. -/
theorem rigidGas_cooling_faster_than_warming {A c kB Tq μ lam T₀minus T₀plus : ℝ}
    (hA : 0 < A) (hc : 1 ≤ c) (hkB : 0 < kB) (hTq : 0 < Tq) (hμ : μ < 0) (hlam : 0 < lam)
    (hT₀minus_pos : 0 < T₀minus) (hT₀minus_lt : T₀minus < Tq) (hT₀plus_gt : Tq < T₀plus)
    (h_init : bregmanDivergence (fun τ ↦ rigidGasPsi A c kB τ μ) Tq T₀plus =
      bregmanDivergence (fun τ ↦ rigidGasPsi A c kB τ μ) Tq T₀minus) :
    let ψ : ℝ → ℝ := fun τ ↦ rigidGasPsi A c kB τ μ
    let Tplus := isobaricTemp Tq T₀plus lam
    let Tminus := isobaricTemp Tq T₀minus lam
    (∀ t > 0,
      amariChentsovDual ψ (Tminus t) (deriv Tminus t) (deriv Tminus t) (deriv Tminus t) < 0 ∧
      0 < amariChentsovDual ψ (Tplus t) (deriv Tplus t) (deriv Tplus t) (deriv Tplus t)) ∧
    ∀ t > 0, bregmanDivergence ψ Tq (Tplus t) < bregmanDivergence ψ Tq (Tminus t) :=
  isobaric_cooling_faster_of_thirdDeriv_pos hTq hlam hT₀minus_pos hT₀minus_lt hT₀plus_gt
    (contDiffOn_rigidGasPsi 3 A c kB μ hkB)
    (fun τ hτ ↦ by
      have hneg := rigidGasC111_neg hA hc hkB hτ hμ
      rw [rigidGasC111_eq_neg_thirdDeriv A c kB τ μ hkB hτ] at hneg
      linarith)
    h_init

/-- **Figure 2 temperature-asymmetry profile for classical rigid ideal gases**
(`arXiv:2402.14267v2`, Section 6 & Figure 2): an equidistant warmer state `T₀⁺ > T_q` lies
strictly closer in temperature to `T_q` than `0 < T₀⁻ < T_q`. -/
theorem rigidGas_equidistant_closer_hot {A c kB Tq μ T₀minus T₀plus : ℝ}
    (hA : 0 < A) (hc : 1 ≤ c) (hkB : 0 < kB) (hTq : 0 < Tq) (hμ : μ < 0)
    (hT₀minus_pos : 0 < T₀minus) (hT₀minus_lt : T₀minus < Tq) (hT₀plus_gt : Tq < T₀plus)
    (h_init : bregmanDivergence (fun τ ↦ rigidGasPsi A c kB τ μ) Tq T₀plus =
      bregmanDivergence (fun τ ↦ rigidGasPsi A c kB τ μ) Tq T₀minus) :
    T₀plus - Tq < Tq - T₀minus :=
  isobaric_equidistant_closer_hot_of_thirdDeriv_pos hTq hT₀minus_pos hT₀minus_lt hT₀plus_gt
    (contDiffOn_rigidGasPsi 3 A c kB μ hkB)
    (fun τ hτ ↦ secondDeriv_rigidGasPsi_pos hA hc hkB hτ hμ)
    (fun τ hτ ↦ by
      have hneg := rigidGasC111_neg hA hc hkB hτ hμ
      rw [rigidGasC111_eq_neg_thirdDeriv A c kB τ μ hkB hτ] at hneg
      linarith)
    h_init

/-- **Figure 2 critical minimum profile for classical rigid ideal gases**
(`arXiv:2402.14267v2`, Section 6 & Figure 2): `ΔD*(t) = D_ψ(T_q ‖ T⁺(t)) - D_ψ(T_q ‖ T⁻(t))`
attains a unique global strict minimum `< 0` at the unique equal-speed time `t_* > 0`, strictly
decreasing on `[0, t_*]` and strictly increasing on `[t_*, ∞)`. -/
theorem rigidGas_cooling_crit_min {A c kB Tq μ lam T₀minus T₀plus : ℝ}
    (hA : 0 < A) (hc : 1 ≤ c) (hkB : 0 < kB) (hTq : 0 < Tq) (hμ : μ < 0) (hlam : 0 < lam)
    (hT₀minus_pos : 0 < T₀minus) (hT₀minus_lt : T₀minus < Tq) (hT₀plus_gt : Tq < T₀plus)
    (h_init : bregmanDivergence (fun τ ↦ rigidGasPsi A c kB τ μ) Tq T₀plus =
      bregmanDivergence (fun τ ↦ rigidGasPsi A c kB τ μ) Tq T₀minus) :
    let ψ : ℝ → ℝ := fun τ ↦ rigidGasPsi A c kB τ μ
    let Tplus := isobaricTemp Tq T₀plus lam
    let Tminus := isobaricTemp Tq T₀minus lam
    let ΔD : ℝ → ℝ := fun t ↦ bregmanDivergence ψ Tq (Tplus t) - bregmanDivergence ψ Tq (Tminus t)
    (∃! tstar : ℝ, 0 < tstar ∧
      hessMetric ψ (Tplus tstar) (deriv Tplus tstar) (deriv Tplus tstar) =
        hessMetric ψ (Tminus tstar) (deriv Tminus tstar) (deriv Tminus tstar)) ∧
    ∀ tstar : ℝ, 0 < tstar →
      hessMetric ψ (Tplus tstar) (deriv Tplus tstar) (deriv Tplus tstar) =
        hessMetric ψ (Tminus tstar) (deriv Tminus tstar) (deriv Tminus tstar) →
      StrictAntiOn ΔD (Icc 0 tstar) ∧ StrictMonoOn ΔD (Ici tstar) ∧
        ΔD tstar < 0 ∧ (∀ t ≥ 0, ΔD tstar ≤ ΔD t) ∧
        (∀ t ≥ 0, t ≠ tstar → ΔD tstar < ΔD t) :=
  isobaric_cooling_crit_min_of_thirdDeriv_pos hTq hlam hT₀minus_pos hT₀minus_lt hT₀plus_gt
    (contDiffOn_rigidGasPsi 3 A c kB μ hkB)
    (fun τ hτ ↦ by
      have hneg := rigidGasC111_neg hA hc hkB hτ hμ
      rw [rigidGasC111_eq_neg_thirdDeriv A c kB τ μ hkB hτ] at hneg
      linarith)
    h_init

/-- Existence of thermodynamically equidistant states for the classical rigid gas. -/
theorem rigidGas_equidistant_exists {A c kB Tq μ T₀minus : ℝ}
    (hA : 0 < A) (hc : 1 ≤ c) (hkB : 0 < kB) (hTq : 0 < Tq) (hμ : μ < 0)
    (hT₀minus_pos : 0 < T₀minus) (hT₀minus_lt : T₀minus < Tq) :
    ∃ T₀plus : ℝ, Tq < T₀plus ∧
      bregmanDivergence (fun τ ↦ rigidGasPsi A c kB τ μ) Tq T₀plus =
        bregmanDivergence (fun τ ↦ rigidGasPsi A c kB τ μ) Tq T₀minus := by
  let ψ : ℝ → ℝ := fun τ ↦ rigidGasPsi A c kB τ μ
  let C₀ : ℝ := A * kB * (Real.exp (-1) / 2)
  have hC₀ : 0 < C₀ := by positivity
  let T₀ : ℝ := max (2 * (c + 1) * Tq) (-μ / kB)
  have hT₀_gt : Tq < T₀ := by
    have : Tq < 2 * (c + 1) * Tq := by nlinarith
    exact this.trans_le (le_max_left _ _)
  have hD_lower : ∀ T : ℝ, T₀ ≤ T → ψ Tq + C₀ * T ^ (c + 1) ≤ bregmanDivergence ψ Tq T := by
    intro T hT_ge
    have hT_pos : 0 < T := (hTq.trans hT₀_gt).trans_le hT_ge
    have hT_2 : 2 * (c + 1) * Tq ≤ T := (le_max_left _ _).trans hT_ge
    have hT_mu : -μ / kB ≤ T := (le_max_right _ _).trans hT_ge
    rw [bregmanDivergence_real, (hasDerivAt_rigidGasPsi_T A c kB μ hkB hT_pos).deriv]
    have hψ_eq : ψ T = A * kB * T * T ^ c * Real.exp (μ / (kB * T)) := by
      dsimp [ψ]
      rw [rigidGasPsi_def, Real.rpow_add_one hT_pos.ne' c]
      ring
    have hsplit : -ψ T + (T - Tq) * rgPsi1 A c kB μ T =
        A * ((c * T - (c + 1) * Tq) * kB * T ^ c + (-μ) * (T - Tq) * T ^ (c - 1)) *
          Real.exp (μ / (kB * T)) := by
      rw [hψ_eq]
      dsimp [rgPsi1]
      ring
    have hξ_ge : Real.exp (-1) ≤ Real.exp (μ / (kB * T)) := by
      rw [Real.exp_le_exp, le_div_iff₀ (mul_pos hkB hT_pos)]
      have : -μ ≤ kB * T := by linarith [(div_le_iff₀ hkB).mp hT_mu]
      linarith
    have hlin : T / 2 ≤ c * T - (c + 1) * Tq := by nlinarith
    have hterm2 : 0 ≤ (-μ) * (T - Tq) * T ^ (c - 1) := by
      have : 0 < T - Tq := by linarith [hTq.trans hT₀_gt]
      have : 0 < -μ := neg_pos.mpr hμ
      positivity
    have hterm1 : (T / 2) * kB * T ^ c * Real.exp (-1) ≤
        ((c * T - (c + 1) * Tq) * kB * T ^ c + (-μ) * (T - Tq) * T ^ (c - 1)) *
          Real.exp (μ / (kB * T)) := by
      refine mul_le_mul ?_ hξ_ge (Real.exp_pos _).le ?_
      · linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlin hkB.le)
          (Real.rpow_nonneg hT_pos.le c)]
      · have h1 : 0 ≤ (c * T - (c + 1) * Tq) * kB * T ^ c :=
          mul_nonneg (mul_nonneg (by linarith) hkB.le) (Real.rpow_nonneg hT_pos.le c)
        linarith [hterm2]
    have hC₀_eq : A * ((T / 2) * kB * T ^ c * Real.exp (-1)) = C₀ * T ^ (c + 1) := by
      dsimp [C₀]
      rw [Real.rpow_add_one hT_pos.ne' c]
      ring
    have hfinal := mul_le_mul_of_nonneg_left hterm1 hA.le
    rw [← mul_assoc] at hfinal
    linarith [hsplit, hC₀_eq, hfinal]
  have htend_base : Tendsto (fun T : ℝ ↦ ψ Tq + C₀ * T ^ (c + 1)) atTop atTop :=
    Filter.tendsto_atTop_add_const_left atTop (ψ Tq)
      ((tendsto_rpow_atTop (by linarith : 0 < c + 1)).const_mul_atTop hC₀)
  have htend : Tendsto (fun T ↦ bregmanDivergence ψ Tq T) atTop atTop :=
    Filter.tendsto_atTop_mono' atTop (eventually_ge_atTop T₀ |>.mono fun _ h ↦ hD_lower _ h)
      htend_base
  exact isobaric_equidistant_exists_of_tendsto_atTop hTq hT₀minus_pos hT₀minus_lt
    (contDiffOn_rigidGasPsi 3 A c kB μ hkB)
    (fun τ hτ ↦ secondDeriv_rigidGasPsi_pos hA hc hkB hτ hμ) htend

/-- Non-vacuity check for the 3D monatomic classical rigid gas (`A = 1, c = 3/2, kB = 1,
Tq = 1, μ = -1, λ = 1, T₀⁻ = 1/2`). -/
theorem rigidGas_cooling_faster_than_warming_nonvacuous :
    ∃ T₀minus T₀plus : ℝ, 0 < T₀minus ∧ T₀minus < 1 ∧ 1 < T₀plus ∧
      bregmanDivergence (fun τ ↦ rigidGasPsi 1 (3 / 2) 1 τ (-1)) 1 T₀plus =
        bregmanDivergence (fun τ ↦ rigidGasPsi 1 (3 / 2) 1 τ (-1)) 1 T₀minus ∧
      ∀ t > 0,
        bregmanDivergence (fun τ ↦ rigidGasPsi 1 (3 / 2) 1 τ (-1)) 1
          (isobaricTemp 1 T₀plus 1 t) <
        bregmanDivergence (fun τ ↦ rigidGasPsi 1 (3 / 2) 1 τ (-1)) 1
          (isobaricTemp 1 T₀minus 1 t) := by
  rcases rigidGas_equidistant_exists (A := 1) (c := 3 / 2) (kB := 1) (Tq := 1) (μ := -1)
    (T₀minus := 1 / 2) one_pos (by norm_num) one_pos one_pos (by norm_num) (by norm_num)
    (by norm_num) with ⟨T₀plus, hTp_gt, h_init⟩
  refine ⟨1 / 2, T₀plus, by norm_num, by norm_num, hTp_gt, h_init, ?_⟩
  exact (rigidGas_cooling_faster_than_warming (A := 1) (c := 3 / 2) (kB := 1) (Tq := 1)
    (μ := -1) (lam := 1) (T₀minus := 1 / 2) (T₀plus := T₀plus)
    one_pos (by norm_num) one_pos one_pos (by norm_num) one_pos (by norm_num) (by norm_num)
    hTp_gt h_init).2

end ClassicalRigidGas

section ClassicalLimitAsymptotics

private lemma weighted_ratio_sub_one_le {w₀ w₁ w₂ w₃ r₀ r₁ r₂ r₃ ε : ℝ}
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (hsum : 0 < w₀ + w₁ + w₂ + w₃)
    (hr₀ : |r₀ - 1| < ε) (hr₁ : |r₁ - 1| < ε) (hr₂ : |r₂ - 1| < ε) (hr₃ : |r₃ - 1| < ε) :
    |(w₀ * r₀ + w₁ * r₁ + w₂ * r₂ + w₃ * r₃) / (w₀ + w₁ + w₂ + w₃) - 1| < ε := by
  have hrew : (w₀ * r₀ + w₁ * r₁ + w₂ * r₂ + w₃ * r₃) / (w₀ + w₁ + w₂ + w₃) - 1 =
      (w₀ * (r₀ - 1) + w₁ * (r₁ - 1) + w₂ * (r₂ - 1) + w₃ * (r₃ - 1)) /
        (w₀ + w₁ + w₂ + w₃) := by
    field_simp [hsum.ne']
    ring
  rw [hrew, abs_div, abs_of_pos hsum, div_lt_iff₀ hsum]
  have htri : |w₀ * (r₀ - 1) + w₁ * (r₁ - 1) + w₂ * (r₂ - 1) + w₃ * (r₃ - 1)| ≤
      w₀ * |r₀ - 1| + w₁ * |r₁ - 1| + w₂ * |r₂ - 1| + w₃ * |r₃ - 1| := by
    calc
      |w₀ * (r₀ - 1) + w₁ * (r₁ - 1) + w₂ * (r₂ - 1) + w₃ * (r₃ - 1)|
          ≤ |w₀ * (r₀ - 1) + w₁ * (r₁ - 1) + w₂ * (r₂ - 1)| + |w₃ * (r₃ - 1)| := abs_add_le _ _
      _ ≤ |w₀ * (r₀ - 1) + w₁ * (r₁ - 1)| + |w₂ * (r₂ - 1)| + |w₃ * (r₃ - 1)| := by
        linarith [abs_add_le (w₀ * (r₀ - 1) + w₁ * (r₁ - 1)) (w₂ * (r₂ - 1))]
      _ ≤ |w₀ * (r₀ - 1)| + |w₁ * (r₁ - 1)| + |w₂ * (r₂ - 1)| + |w₃ * (r₃ - 1)| := by
        linarith [abs_add_le (w₀ * (r₀ - 1)) (w₁ * (r₁ - 1))]
      _ = w₀ * |r₀ - 1| + w₁ * |r₁ - 1| + w₂ * |r₂ - 1| + w₃ * |r₃ - 1| := by
        simp only [abs_mul, abs_of_nonneg hw₀, abs_of_nonneg hw₁, abs_of_nonneg hw₂,
          abs_of_nonneg hw₃]
  have hterm0 : w₀ * |r₀ - 1| ≤ w₀ * ε := mul_le_mul_of_nonneg_left hr₀.le hw₀
  have hterm1 : w₁ * |r₁ - 1| ≤ w₁ * ε := mul_le_mul_of_nonneg_left hr₁.le hw₁
  have hterm2 : w₂ * |r₂ - 1| ≤ w₂ * ε := mul_le_mul_of_nonneg_left hr₂.le hw₂
  have hterm3 : w₃ * |r₃ - 1| ≤ w₃ * ε := mul_le_mul_of_nonneg_left hr₃.le hw₃
  have hstrict : w₀ * |r₀ - 1| + w₁ * |r₁ - 1| + w₂ * |r₂ - 1| + w₃ * |r₃ - 1| <
      ε * (w₀ + w₁ + w₂ + w₃) := by
    by_cases h0 : w₀ = 0
    · by_cases h1 : w₁ = 0
      · by_cases h2 : w₂ = 0
        · have hw3_pos : 0 < w₃ := by linarith
          nlinarith [mul_lt_mul_of_pos_left hr₃ hw3_pos]
        · have hw2_pos : 0 < w₂ := lt_of_le_of_ne hw₂ (Ne.symm h2)
          nlinarith [mul_lt_mul_of_pos_left hr₂ hw2_pos]
      · have hw1_pos : 0 < w₁ := lt_of_le_of_ne hw₁ (Ne.symm h1)
        nlinarith [mul_lt_mul_of_pos_left hr₁ hw1_pos]
    · have hw0_pos : 0 < w₀ := lt_of_le_of_ne hw₀ (Ne.symm h0)
      nlinarith [mul_lt_mul_of_pos_left hr₀ hw0_pos]
  exact htri.trans_lt hstrict

private lemma rigidGasC111_matched_eq (κ a kB T μ : ℝ) (hkB : 0 < kB) :
    let A := κ * Real.Gamma (a + 1) * kB ^ (a + 1)
    let ξ := Real.exp (μ / (kB * T))
    rigidGasC111 A (a + 1) kB T μ =
      -(κ * kB ^ (a - 1) * T ^ (a - 4) * Real.Gamma (a + 1)) * ξ *
        ((-μ) ^ 3 + 3 * a * μ ^ 2 * kB * T + 3 * a * (a + 1) * (-μ) * kB ^ 2 * T ^ 2 +
          a * (a + 1) * (a + 2) * kB ^ 3 * T ^ 3) := by
  intro A ξ
  rw [rigidGasC111_def]
  have hk_pow : kB ^ (a + 1) * kB ^ (-2 : ℤ) = kB ^ (a - 1) := by
    rw [← Real.rpow_intCast kB (-2), ← Real.rpow_add hkB]
    ring_nf
  have hT_pow : T ^ (a + 1 - 5) = T ^ (a - 4) := by ring_nf
  have hmain : -(κ * Real.Gamma (a + 1) * kB ^ (a + 1)) * kB ^ (-2 : ℤ) * T ^ (a + 1 - 5) *
      Real.exp (μ / (kB * T)) =
      -(κ * kB ^ (a - 1) * T ^ (a - 4) * Real.Gamma (a + 1)) * ξ := by
    dsimp [ξ]
    rw [hT_pow]
    calc
      -(κ * Real.Gamma (a + 1) * kB ^ (a + 1)) * kB ^ (-2 : ℤ) * T ^ (a - 4) *
          Real.exp (μ / (kB * T))
          = -(κ * (kB ^ (a + 1) * kB ^ (-2 : ℤ)) * T ^ (a - 4) * Real.Gamma (a + 1)) *
              Real.exp (μ / (kB * T)) := by ring
      _ = -(κ * kB ^ (a - 1) * T ^ (a - 4) * Real.Gamma (a + 1)) *
            Real.exp (μ / (kB * T)) := by rw [hk_pow]
  dsimp [A]
  rw [hmain]
  congr 1
  ring

/-- **Uniform dilute-fugacity classical limit** (`drafta.tex:595, 629, 871`):
with `A = κ Γ(a + 1) k_B^{a + 1}` and `c = a + 1`, the ratio `C^{111}_± / C^{111}_c` converges
uniformly to `1` across all `(k_B, T, μ)` (`k_B > 0`, `T > 0`, `μ < 0`) as the fugacity
`ξ = exp(μ / (k_B T)) → 0⁺`. -/
theorem quantumGasC111_div_rigidGasC111_tendsto_one_fugacity (st : QuantumStat)
    {κ a : ℝ} (hκ : 0 < κ) (ha : 1 / 2 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {kB T μ : ℝ}, 0 < kB → 0 < T → μ < 0 →
      Real.exp (μ / (kB * T)) < δ →
        |quantumGasC111 st κ a kB T μ /
          rigidGasC111 (κ * Real.Gamma (a + 1) * kB ^ (a + 1)) (a + 1) kB T μ - 1| < ε := by
  let σ : ℝ := -st.sign
  have hσ : σ = 1 ∨ σ = -1 := st.neg_sign_eq_one_or_neg_one
  have hσ_sq : σ ^ 2 = 1 := st.neg_sign_sq
  have hσ_ne : σ ≠ 0 := st.neg_sign_ne_zero
  have hb : ∀ b : ℝ, ∃ δ > 0, ∀ {x : ℝ}, 0 < x → x < δ →
      |Real.polylog b (σ * x) / (σ * x) - 1| < ε := fun b ↦ by
    have ht := tendsto_polylog_div_self b hσ
    rcases Metric.tendsto_nhdsWithin_nhds.mp ht ε hε with ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, fun {x} hx0 hxδ ↦ ?_⟩
    simpa [Real.dist_eq] using hball hx0 (by simpa [Real.dist_eq, abs_of_pos hx0] using hxδ)
  rcases hb (a - 1) with ⟨δ₀, hδ₀, hL₀⟩
  rcases hb a with ⟨δ₁, hδ₁, hL₁⟩
  rcases hb (a + 1) with ⟨δ₂, hδ₂, hL₂⟩
  rcases hb (a + 2) with ⟨δ₃, hδ₃, hL₃⟩
  refine ⟨min (min δ₀ δ₁) (min δ₂ δ₃), by positivity, fun {kB T μ} hkB hT hμ hξδ ↦ ?_⟩
  let ξ : ℝ := Real.exp (μ / (kB * T))
  have hξ_pos : 0 < ξ := Real.exp_pos _
  have hξ0 : ξ < δ₀ := hξδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hξ1 : ξ < δ₁ := hξδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hξ2 : ξ < δ₂ := hξδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hξ3 : ξ < δ₃ := hξδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let w₀ : ℝ := (-μ) ^ 3
  let w₁ : ℝ := 3 * a * μ ^ 2 * kB * T
  let w₂ : ℝ := 3 * a * (a + 1) * (-μ) * kB ^ 2 * T ^ 2
  let w₃ : ℝ := a * (a + 1) * (a + 2) * kB ^ 3 * T ^ 3
  have hw₀ : 0 < w₀ := pow_pos (neg_pos.mpr hμ) 3
  have hw₁ : 0 < w₁ := by
    have : 0 < μ ^ 2 := sq_pos_of_neg hμ
    positivity
  have hw₂ : 0 < w₂ := by
    have : 0 < -μ := neg_pos.mpr hμ
    positivity
  have hw₃ : 0 < w₃ := by positivity
  let r₀ : ℝ := Real.polylog (a - 1) (σ * ξ) / (σ * ξ)
  let r₁ : ℝ := Real.polylog a (σ * ξ) / (σ * ξ)
  let r₂ : ℝ := Real.polylog (a + 1) (σ * ξ) / (σ * ξ)
  let r₃ : ℝ := Real.polylog (a + 2) (σ * ξ) / (σ * ξ)
  have hpoly_eq : ∀ b : ℝ, σ * Real.polylog b (σ * ξ) =
      (Real.polylog b (σ * ξ) / (σ * ξ)) * ξ := fun b ↦ by
    have hmul : σ * Real.polylog b (σ * ξ) =
        (Real.polylog b (σ * ξ) / (σ * ξ)) * (σ ^ 2 * ξ) := by
      field_simp [hσ_ne, hξ_pos.ne']
    rw [hmul, hσ_sq, one_mul]
  have hΓ : 0 < Real.Gamma (a + 1) := Real.Gamma_pos_of_pos (by linarith)
  let P : ℝ := κ * kB ^ (a - 1) * T ^ (a - 4) * Real.Gamma (a + 1)
  have hP_pos : 0 < P := by positivity
  have hQ_eq : quantumGasC111 st κ a kB T μ =
      -P * ξ * (w₀ * r₀ + w₁ * r₁ + w₂ * r₂ + w₃ * r₃) := by
    have h0 := hpoly_eq (a - 1)
    have h1 := hpoly_eq a
    have h2 := hpoly_eq (a + 1)
    have h3 := hpoly_eq (a + 2)
    rw [quantumGasC111_def]
    change σ * κ * kB ^ (a - 1) * T ^ (a - 4) * Real.Gamma (a + 1) *
        (μ ^ 3 * Real.polylog (a - 1) (σ * ξ) +
          a * kB * T * ((a + 1) * kB * T * (3 * μ * Real.polylog (a + 1) (σ * ξ) -
            (a + 2) * kB * T * Real.polylog (a + 2) (σ * ξ)) -
            3 * μ ^ 2 * Real.polylog a (σ * ξ))) =
      -P * ξ * (w₀ * r₀ + w₁ * r₁ + w₂ * r₂ + w₃ * r₃)
    dsimp [P, w₀, w₁, w₂, w₃, r₀, r₁, r₂, r₃]
    linear_combination
      (κ * kB ^ (a - 1) * T ^ (a - 4) * Real.Gamma (a + 1) * μ ^ 3) * h0 -
      (κ * kB ^ (a - 1) * T ^ (a - 4) * Real.Gamma (a + 1) * (3 * a * μ ^ 2 * kB * T)) * h1 +
      (κ * kB ^ (a - 1) * T ^ (a - 4) * Real.Gamma (a + 1) *
        (3 * a * (a + 1) * μ * kB ^ 2 * T ^ 2)) * h2 -
      (κ * kB ^ (a - 1) * T ^ (a - 4) * Real.Gamma (a + 1) *
        (a * (a + 1) * (a + 2) * kB ^ 3 * T ^ 3)) * h3
  have hR_eq : rigidGasC111 (κ * Real.Gamma (a + 1) * kB ^ (a + 1)) (a + 1) kB T μ =
      -P * ξ * (w₀ + w₁ + w₂ + w₃) := by
    simpa [P, ξ, w₀, w₁, w₂, w₃] using rigidGasC111_matched_eq κ a kB T μ hkB
  rw [hQ_eq, hR_eq, mul_div_mul_left _ _ (mul_ne_zero (neg_ne_zero.mpr hP_pos.ne') hξ_pos.ne')]
  exact weighted_ratio_sub_one_le hw₀.le hw₁.le hw₂.le hw₃.le (by linarith)
    (hL₀ hξ_pos hξ0) (hL₁ hξ_pos hξ1) (hL₂ hξ_pos hξ2) (hL₃ hξ_pos hξ3)

/-- Fixed-`(k_B, T)` dilute fugacity limit `μ → -∞` (`drafta.tex:595, 629`):
`C^{111}_± / C^{111}_c → 1`. -/
theorem quantumGasC111_div_rigidGasC111_tendsto_one (st : QuantumStat)
    {κ a kB T : ℝ} (hκ : 0 < κ) (ha : 1 / 2 ≤ a) (hkB : 0 < kB) (hT : 0 < T) :
    Tendsto (fun μ : ℝ ↦ quantumGasC111 st κ a kB T μ /
      rigidGasC111 (κ * Real.Gamma (a + 1) * kB ^ (a + 1)) (a + 1) kB T μ) atBot (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ :=
    quantumGasC111_div_rigidGasC111_tendsto_one_fugacity st hκ ha hε
  have hexp : Tendsto (fun μ : ℝ ↦ Real.exp (μ / (kB * T))) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.atBot_div_const (mul_pos hkB hT))
  filter_upwards [eventually_lt_atBot (0 : ℝ), hexp.eventually (gt_mem_nhds hδ)] with μ hμ hξ
  simpa [Real.dist_eq] using hbound hkB hT hμ hξ

/-- **Fixed-`μ`, high-temperature leading scaling of `C^{111}_±`** (`drafta.tex:874`):
at fixed `μ < 0`, dividing `quantumGasC111 st κ a kB T μ` by `-T^{a - 1} exp(μ / (k_B T))`
converges as `T → +∞` to
`κ k_B^{a + 2} Γ(a + 1) a (a + 1) (a + 2) (-st.sign * Li_{a + 2}(-st.sign))`. -/
theorem quantumGasC111_tendsto_asymptotic_fixedMu (st : QuantumStat) {κ a kB μ : ℝ}
    (ha : 1 / 2 ≤ a) (hkB : 0 < kB) (hμ : μ < 0) :
    Tendsto (fun T : ℝ ↦
        quantumGasC111 st κ a kB T μ / (-T ^ (a - 1) * Real.exp (μ / (kB * T))))
      atTop
      (𝓝 (κ * kB ^ (a + 2) * Real.Gamma (a + 1) * a * (a + 1) * (a + 2) *
        (-st.sign * Real.polylog (a + 2) (-st.sign)))) := by
  let σ : ℝ := -st.sign
  have hσ : σ = 1 ∨ σ = -1 := st.neg_sign_eq_one_or_neg_one
  have hinv_T : Tendsto (fun T : ℝ ↦ T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hξ : Tendsto (fun T : ℝ ↦ Real.exp (μ / (kB * T))) atTop (𝓝 1) := by
    have harg : Tendsto (fun T : ℝ ↦ μ / (kB * T)) atTop (𝓝 0) := by
      have heq : (fun T : ℝ ↦ μ / (kB * T)) = fun T ↦ (μ / kB) * T⁻¹ := funext fun T ↦ by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
      rw [heq]
      simpa using hinv_T.const_mul (μ / kB)
    simpa [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp harg
  have hσξ : Tendsto (fun T : ℝ ↦ σ * Real.exp (μ / (kB * T))) atTop (𝓝 σ) := by
    simpa using hξ.const_mul σ
  have hσ_mem : σ ∈ Icc (-1 : ℝ) 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hpoly_tend : ∀ {b : ℝ}, 1 < b →
      Tendsto (fun T : ℝ ↦ Real.polylog b (σ * Real.exp (μ / (kB * T))))
        atTop (𝓝 (Real.polylog b σ)) := fun {b} hb ↦ by
    have hcont := (continuousOn_polylog_Icc_neg_one hb).continuousWithinAt hσ_mem
    have hev : ∀ᶠ T in atTop, σ * Real.exp (μ / (kB * T)) ∈ Icc (-1 : ℝ) 1 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      have hle : Real.exp (μ / (kB * T)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_neg_of_neg_of_pos hμ (mul_pos hkB hT)).le
      have hpos : 0 < Real.exp (μ / (kB * T)) := Real.exp_pos _
      rw [mem_Icc]
      rcases hσ with h | h <;> rw [h] <;> constructor <;> linarith
    exact hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hσξ hev)
  have hL2 : Tendsto (fun T : ℝ ↦ Real.polylog (a + 2) (σ * Real.exp (μ / (kB * T))) /
      Real.exp (μ / (kB * T))) atTop (𝓝 (Real.polylog (a + 2) σ)) := by
    have hdiv := (hpoly_tend (by linarith : 1 < a + 2)).div hξ one_ne_zero
    rw [div_one] at hdiv
    exact hdiv.congr fun _ ↦ Pi.div_apply _ _ _
  have hL1 : Tendsto (fun T : ℝ ↦ (μ / T) *
      (Real.polylog (a + 1) (σ * Real.exp (μ / (kB * T))) /
        Real.exp (μ / (kB * T)))) atTop (𝓝 0) := by
    have hmuT : Tendsto (fun T : ℝ ↦ μ / T) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hinv_T.const_mul μ
    have hL1' : Tendsto (fun T : ℝ ↦ Real.polylog (a + 1) (σ * Real.exp (μ / (kB * T))) /
        Real.exp (μ / (kB * T))) atTop (𝓝 (Real.polylog (a + 1) σ)) := by
      have hdiv := (hpoly_tend (by linarith : 1 < a + 1)).div hξ one_ne_zero
      rw [div_one] at hdiv
      exact hdiv.congr fun _ ↦ Pi.div_apply _ _ _
    simpa [zero_mul] using hmuT.mul hL1'
  have h1mξ_bound : ∀ {T : ℝ}, (-μ) / kB ≤ T →
      ((-μ) / (2 * kB)) * T⁻¹ ≤ 1 - Real.exp (μ / (kB * T)) := fun {T} hT_ge ↦ by
    have hT_pos : 0 < T := lt_of_lt_of_le (div_pos (neg_pos.mpr hμ) hkB) hT_ge
    let u : ℝ := (-μ) / (kB * T)
    have hu_pos : 0 < u := div_pos (neg_pos.mpr hμ) (mul_pos hkB hT_pos)
    have hu_le : u ≤ 1 := by
      dsimp [u]
      rw [div_le_one (mul_pos hkB hT_pos)]
      have : -μ ≤ kB * T := by
        have := (div_le_iff₀ hkB).mp hT_ge
        linarith
      exact this
    have hexp_ge : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hexp_le : Real.exp (μ / (kB * T)) ≤ (1 + u)⁻¹ := by
      rw [show μ / (kB * T) = -u by dsimp [u]; ring, Real.exp_neg]
      exact (inv_anti₀ (by linarith) hexp_ge)
    have hstep : u / 2 ≤ 1 - (1 + u)⁻¹ := by
      rw [show (1 : ℝ) - (1 + u)⁻¹ = u / (1 + u) by field_simp [(by linarith : 1 + u ≠ 0)]; ring]
      exact div_le_div_of_nonneg_left hu_pos.le (by linarith) (by linarith)
    calc
      ((-μ) / (2 * kB)) * T⁻¹ = u / 2 := by dsimp [u]; ring
      _ ≤ 1 - (1 + u)⁻¹ := hstep
      _ ≤ 1 - Real.exp (μ / (kB * T)) := by linarith
  have hL0 : Tendsto (fun T : ℝ ↦ (μ ^ 2 / T ^ 2) *
      (Real.polylog a (σ * Real.exp (μ / (kB * T))) /
        Real.exp (μ / (kB * T)))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let C : ℝ := 2 * kB * (-μ)
    have hC_pos : 0 < C := mul_pos (mul_pos two_pos hkB) (neg_pos.mpr hμ)
    filter_upwards [eventually_ge_atTop (max ((-μ) / kB) ((C + 1) / ε))] with T hT_ge
    have hT_mu : (-μ) / kB ≤ T := (le_max_left _ _).trans hT_ge
    have hT_eps : (C + 1) / ε ≤ T := (le_max_right _ _).trans hT_ge
    have hT_pos : 0 < T := lt_of_lt_of_le (div_pos (neg_pos.mpr hμ) hkB) hT_mu
    have hξ0 : 0 < Real.exp (μ / (kB * T)) := Real.exp_pos _
    have hξ1 : Real.exp (μ / (kB * T)) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos hμ (mul_pos hkB hT_pos))
    have h1mξ := h1mξ_bound hT_mu
    have hpoly_le : |Real.polylog a (σ * Real.exp (μ / (kB * T)))| /
        Real.exp (μ / (kB * T)) ≤ (1 - Real.exp (μ / (kB * T)))⁻¹ := by
      have hle := abs_polylog_le_div_one_sub (by linarith : 0 ≤ a) hξ0 hξ1 hσ
      rw [div_le_iff₀ hξ0]
      calc
        |Real.polylog a (σ * Real.exp (μ / (kB * T)))|
            ≤ Real.exp (μ / (kB * T)) / (1 - Real.exp (μ / (kB * T))) := hle
        _ = (1 - Real.exp (μ / (kB * T)))⁻¹ * Real.exp (μ / (kB * T)) := by
          rw [div_eq_mul_inv, mul_comm]
    have hinv_le : (1 - Real.exp (μ / (kB * T)))⁻¹ ≤ ((2 * kB) / (-μ)) * T := by
      have hpos_l : 0 < ((-μ) / (2 * kB)) * T⁻¹ :=
        mul_pos (div_pos (neg_pos.mpr hμ) (mul_pos two_pos hkB)) (inv_pos.mpr hT_pos)
      calc
        (1 - Real.exp (μ / (kB * T)))⁻¹ ≤ (((-μ) / (2 * kB)) * T⁻¹)⁻¹ :=
          inv_anti₀ hpos_l h1mξ
        _ = ((2 * kB) / (-μ)) * T := by
          field_simp [hT_pos.ne', hkB.ne', hμ.ne]
    rw [Real.dist_eq, sub_zero, abs_mul, abs_div, abs_of_pos (sq_pos_of_neg hμ),
      abs_of_pos (sq_pos_of_pos hT_pos), abs_div, abs_of_pos hξ0]
    have hprod : (μ ^ 2 / T ^ 2) *
        (|Real.polylog a (σ * Real.exp (μ / (kB * T)))| / Real.exp (μ / (kB * T))) ≤
        C / T := by
      calc
        (μ ^ 2 / T ^ 2) *
            (|Real.polylog a (σ * Real.exp (μ / (kB * T)))| / Real.exp (μ / (kB * T)))
            ≤ (μ ^ 2 / T ^ 2) * (((2 * kB) / (-μ)) * T) :=
          mul_le_mul_of_nonneg_left (hpoly_le.trans hinv_le) (by positivity)
        _ = C / T := by
          dsimp [C]
          field_simp [hT_pos.ne', hμ.ne]
    have hCT : C / T < ε := (div_lt_iff₀ hT_pos).mpr (by
      have hmul := (div_le_iff₀ hε).mp hT_eps
      linarith)
    exact hprod.trans_lt hCT
  have hLm1 : Tendsto (fun T : ℝ ↦ (μ ^ 3 / T ^ 3) *
      (Real.polylog (a - 1) (σ * Real.exp (μ / (kB * T))) /
        Real.exp (μ / (kB * T)))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let C : ℝ := 4 * kB ^ 2 * (-μ)
    have hC_pos : 0 < C := mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hkB)) (neg_pos.mpr hμ)
    filter_upwards [eventually_ge_atTop (max ((-μ) / kB) ((C + 1) / ε))] with T hT_ge
    have hT_mu : (-μ) / kB ≤ T := (le_max_left _ _).trans hT_ge
    have hT_eps : (C + 1) / ε ≤ T := (le_max_right _ _).trans hT_ge
    have hT_pos : 0 < T := lt_of_lt_of_le (div_pos (neg_pos.mpr hμ) hkB) hT_mu
    have hξ0 : 0 < Real.exp (μ / (kB * T)) := Real.exp_pos _
    have hξ1 : Real.exp (μ / (kB * T)) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos hμ (mul_pos hkB hT_pos))
    have h1mξ := h1mξ_bound hT_mu
    have hpoly_le : |Real.polylog (a - 1) (σ * Real.exp (μ / (kB * T)))| /
        Real.exp (μ / (kB * T)) ≤ ((1 - Real.exp (μ / (kB * T))) ^ 2)⁻¹ := by
      have hle := abs_polylog_le_div_one_sub_sq (by linarith : -1 ≤ a - 1) hξ0 hξ1 hσ
      rw [div_le_iff₀ hξ0]
      calc
        |Real.polylog (a - 1) (σ * Real.exp (μ / (kB * T)))|
            ≤ Real.exp (μ / (kB * T)) / (1 - Real.exp (μ / (kB * T))) ^ 2 := hle
        _ = ((1 - Real.exp (μ / (kB * T))) ^ 2)⁻¹ * Real.exp (μ / (kB * T)) := by
          rw [div_eq_mul_inv, mul_comm]
    have hinv_le : ((1 - Real.exp (μ / (kB * T))) ^ 2)⁻¹ ≤ ((2 * kB) / (-μ)) ^ 2 * T ^ 2 := by
      have hpos_l : 0 < ((-μ) / (2 * kB)) * T⁻¹ :=
        mul_pos (div_pos (neg_pos.mpr hμ) (mul_pos two_pos hkB)) (inv_pos.mpr hT_pos)
      have hsq : (((-μ) / (2 * kB)) * T⁻¹) ^ 2 ≤ (1 - Real.exp (μ / (kB * T))) ^ 2 :=
        pow_le_pow_left₀ hpos_l.le h1mξ 2
      calc
        ((1 - Real.exp (μ / (kB * T))) ^ 2)⁻¹ ≤ ((((-μ) / (2 * kB)) * T⁻¹) ^ 2)⁻¹ :=
          inv_anti₀ (sq_pos_of_pos hpos_l) hsq
        _ = ((2 * kB) / (-μ)) ^ 2 * T ^ 2 := by
          field_simp [hT_pos.ne', hkB.ne', hμ.ne]
    rw [Real.dist_eq, sub_zero, abs_mul, abs_div, abs_div, abs_of_pos hξ0,
      abs_of_pos (pow_pos hT_pos 3), show |μ ^ 3| = (-μ) ^ 3 by
        rw [abs_pow, abs_of_neg hμ]]
    have hneg : 0 < -μ := neg_pos.mpr hμ
    have hprod : ((-μ) ^ 3 / T ^ 3) *
        (|Real.polylog (a - 1) (σ * Real.exp (μ / (kB * T)))| / Real.exp (μ / (kB * T))) ≤
        C / T := by
      calc
        ((-μ) ^ 3 / T ^ 3) *
            (|Real.polylog (a - 1) (σ * Real.exp (μ / (kB * T)))| / Real.exp (μ / (kB * T)))
            ≤ ((-μ) ^ 3 / T ^ 3) * (((2 * kB) / (-μ)) ^ 2 * T ^ 2) :=
          mul_le_mul_of_nonneg_left (hpoly_le.trans hinv_le) (by positivity)
        _ = C / T := by
          dsimp [C]
          field_simp [hT_pos.ne', hμ.ne]
          ring
    have hCT : C / T < ε := (div_lt_iff₀ hT_pos).mpr (by
      have hmul := (div_le_iff₀ hε).mp hT_eps
      linarith)
    exact hprod.trans_lt hCT
  have hcomb : Tendsto (fun T : ℝ ↦
      -(σ * κ * kB ^ (a - 1) * Real.Gamma (a + 1)) *
        ((μ ^ 3 / T ^ 3) * (Real.polylog (a - 1) (σ * Real.exp (μ / (kB * T))) /
          Real.exp (μ / (kB * T)))) +
      (σ * κ * kB ^ a * Real.Gamma (a + 1) * (3 * a)) *
        ((μ ^ 2 / T ^ 2) * (Real.polylog a (σ * Real.exp (μ / (kB * T))) /
          Real.exp (μ / (kB * T)))) -
      (σ * κ * kB ^ (a + 1) * Real.Gamma (a + 1) * (3 * a * (a + 1))) *
        ((μ / T) * (Real.polylog (a + 1) (σ * Real.exp (μ / (kB * T))) /
          Real.exp (μ / (kB * T)))) +
      (σ * κ * kB ^ (a + 2) * Real.Gamma (a + 1) * a * (a + 1) * (a + 2)) *
        (Real.polylog (a + 2) (σ * Real.exp (μ / (kB * T))) /
          Real.exp (μ / (kB * T))))
      atTop
      (𝓝 (κ * kB ^ (a + 2) * Real.Gamma (a + 1) * a * (a + 1) * (a + 2) *
        (σ * Real.polylog (a + 2) σ))) := by
    have ht0 := hLm1.const_mul (-(σ * κ * kB ^ (a - 1) * Real.Gamma (a + 1)))
    have ht1 := hL0.const_mul (σ * κ * kB ^ a * Real.Gamma (a + 1) * (3 * a))
    have ht2 := hL1.const_mul (σ * κ * kB ^ (a + 1) * Real.Gamma (a + 1) * (3 * a * (a + 1)))
    have ht3 := hL2.const_mul (σ * κ * kB ^ (a + 2) * Real.Gamma (a + 1) * a * (a + 1) * (a + 2))
    simpa [mul_zero, add_zero, sub_zero, mul_assoc, mul_left_comm, mul_comm] using
      ((ht0.add ht1).sub ht2).add ht3
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  symm
  have hT_pow : T ^ (a - 4) / T ^ (a - 1) = (T ^ 3)⁻¹ := by
    rw [← Real.rpow_sub hT, show (a - 4) - (a - 1) = (-3 : ℝ) by ring,
      Real.rpow_neg hT.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hk0 : kB ^ (a - 1) * kB = kB ^ a := by
    rw [← Real.rpow_add_one hkB.ne' (a - 1), sub_add_cancel]
  have hk1 : kB ^ (a - 1) * kB ^ 2 = kB ^ (a + 1) := by
    rw [← Real.rpow_natCast kB 2, ← Real.rpow_add hkB]
    ring_nf
  have hk2 : kB ^ (a - 1) * kB ^ 3 = kB ^ (a + 2) := by
    rw [← Real.rpow_natCast kB 3, ← Real.rpow_add hkB]
    ring_nf
  have hξ_ne : Real.exp (μ / (kB * T)) ≠ 0 := Real.exp_ne_zero _
  rw [quantumGasC111_def]
  change (σ * κ * kB ^ (a - 1) * T ^ (a - 4) * Real.Gamma (a + 1) *
      (μ ^ 3 * Real.polylog (a - 1) (σ * Real.exp (μ / (kB * T))) +
        a * kB * T * ((a + 1) * kB * T * (3 * μ * Real.polylog (a + 1)
          (σ * Real.exp (μ / (kB * T))) -
          (a + 2) * kB * T * Real.polylog (a + 2) (σ * Real.exp (μ / (kB * T)))) -
          3 * μ ^ 2 * Real.polylog a (σ * Real.exp (μ / (kB * T)))))) /
      (-T ^ (a - 1) * Real.exp (μ / (kB * T))) = _
  rw [show ∀ x : ℝ, x / (-T ^ (a - 1) * Real.exp (μ / (kB * T))) =
      -(x / (T ^ (a - 1) * Real.exp (μ / (kB * T)))) by intro x; ring]
  have hpref : T ^ (a - 4) / (T ^ (a - 1) * Real.exp (μ / (kB * T))) =
      (T ^ 3)⁻¹ * (Real.exp (μ / (kB * T)))⁻¹ := by
    rw [← div_div, hT_pow, div_eq_mul_inv]
  calc
    -(σ * κ * kB ^ (a - 1) * T ^ (a - 4) * Real.Gamma (a + 1) *
        (μ ^ 3 * Real.polylog (a - 1) (σ * Real.exp (μ / (kB * T))) +
          a * kB * T * ((a + 1) * kB * T * (3 * μ * Real.polylog (a + 1)
            (σ * Real.exp (μ / (kB * T))) -
            (a + 2) * kB * T * Real.polylog (a + 2) (σ * Real.exp (μ / (kB * T)))) -
            3 * μ ^ 2 * Real.polylog a (σ * Real.exp (μ / (kB * T))))) /
        (T ^ (a - 1) * Real.exp (μ / (kB * T))))
        = -(σ * κ * kB ^ (a - 1) * Real.Gamma (a + 1) *
            (T ^ (a - 4) / (T ^ (a - 1) * Real.exp (μ / (kB * T)))) *
            (μ ^ 3 * Real.polylog (a - 1) (σ * Real.exp (μ / (kB * T))) +
              a * kB * T * ((a + 1) * kB * T * (3 * μ * Real.polylog (a + 1)
                (σ * Real.exp (μ / (kB * T))) -
                (a + 2) * kB * T * Real.polylog (a + 2) (σ * Real.exp (μ / (kB * T)))) -
                3 * μ ^ 2 * Real.polylog a (σ * Real.exp (μ / (kB * T)))))) := by ring
    _ = -(σ * κ * kB ^ (a - 1) * Real.Gamma (a + 1) * (T ^ 3)⁻¹ *
            (Real.exp (μ / (kB * T)))⁻¹ *
            (μ ^ 3 * Real.polylog (a - 1) (σ * Real.exp (μ / (kB * T))) +
              a * kB * T * ((a + 1) * kB * T * (3 * μ * Real.polylog (a + 1)
                (σ * Real.exp (μ / (kB * T))) -
                (a + 2) * kB * T * Real.polylog (a + 2) (σ * Real.exp (μ / (kB * T)))) -
                3 * μ ^ 2 * Real.polylog a (σ * Real.exp (μ / (kB * T)))))) := by
      rw [hpref]
      ring
    _ = _ := by
      rw [← hk0, ← hk1, ← hk2]
      field_simp [hT.ne', hξ_ne]
      ring

/-- **Fixed-`μ`, high-temperature leading scaling of `C^{111}_c`** (`drafta.tex:874`):
with `A = κ Γ(a + 1) k_B^{a + 1}` and `c = a + 1`, dividing `rigidGasC111 A (a + 1) kB T μ`
by `-T^{a - 1} exp(μ / (k_B T))` converges as `T → +∞` to
`κ k_B^{a + 2} Γ(a + 1) a (a + 1) (a + 2)`. -/
theorem rigidGasC111_tendsto_asymptotic_fixedMu (κ a : ℝ) {kB μ : ℝ} (hkB : 0 < kB) :
    let A := κ * Real.Gamma (a + 1) * kB ^ (a + 1)
    Tendsto (fun T : ℝ ↦
        rigidGasC111 A (a + 1) kB T μ / (-T ^ (a - 1) * Real.exp (μ / (kB * T))))
      atTop (𝓝 (κ * kB ^ (a + 2) * Real.Gamma (a + 1) * a * (a + 1) * (a + 2))) := by
  intro A
  have hinv_T : Tendsto (fun T : ℝ ↦ T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hinv_T2 : Tendsto (fun T : ℝ ↦ (T ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa [inv_pow] using hinv_T.pow 2
  have hinv_T3 : Tendsto (fun T : ℝ ↦ (T ^ 3)⁻¹) atTop (𝓝 0) := by
    simpa [inv_pow] using hinv_T.pow 3
  have hpoly : Tendsto (fun T : ℝ ↦
      a * (a + 1) * (a + 2) * kB ^ 3 +
      3 * a * (a + 1) * (-μ) * kB ^ 2 * T⁻¹ +
      3 * a * μ ^ 2 * kB * (T ^ 2)⁻¹ +
      (-μ) ^ 3 * (T ^ 3)⁻¹) atTop (𝓝 (a * (a + 1) * (a + 2) * kB ^ 3)) := by
    have hlim :=
      (((tendsto_const_nhds (x := a * (a + 1) * (a + 2) * kB ^ 3)).add
        (hinv_T.const_mul (3 * a * (a + 1) * (-μ) * kB ^ 2))).add
        (hinv_T2.const_mul (3 * a * μ ^ 2 * kB))).add (hinv_T3.const_mul ((-μ) ^ 3))
    rw [mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero] at hlim
    exact hlim.congr fun _ ↦ by dsimp
  have hscaled := hpoly.const_mul (κ * kB ^ (a - 1) * Real.Gamma (a + 1))
  have hlim_eq : κ * kB ^ (a - 1) * Real.Gamma (a + 1) * (a * (a + 1) * (a + 2) * kB ^ 3) =
      κ * kB ^ (a + 2) * Real.Gamma (a + 1) * a * (a + 1) * (a + 2) := by
    have hk2 : kB ^ (a - 1) * kB ^ 3 = kB ^ (a + 2) := by
      rw [← Real.rpow_natCast kB 3, ← Real.rpow_add hkB]
      ring_nf
    calc
      κ * kB ^ (a - 1) * Real.Gamma (a + 1) * (a * (a + 1) * (a + 2) * kB ^ 3)
          = κ * (kB ^ (a - 1) * kB ^ 3) * Real.Gamma (a + 1) * a * (a + 1) * (a + 2) := by ring
      _ = κ * kB ^ (a + 2) * Real.Gamma (a + 1) * a * (a + 1) * (a + 2) := by rw [hk2]
  rw [hlim_eq] at hscaled
  refine hscaled.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  dsimp [A]
  rw [rigidGasC111_matched_eq κ a kB T μ hkB]
  have hT_pow : T ^ (a - 4) / T ^ (a - 1) = (T ^ 3)⁻¹ := by
    rw [← Real.rpow_sub hT, show (a - 4) - (a - 1) = (-3 : ℝ) by ring,
      Real.rpow_neg hT.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hξ_ne : Real.exp (μ / (kB * T)) ≠ 0 := Real.exp_ne_zero _
  calc
    (κ * kB ^ (a - 1) * Real.Gamma (a + 1)) *
        (a * (a + 1) * (a + 2) * kB ^ 3 +
          3 * a * (a + 1) * (-μ) * kB ^ 2 * T⁻¹ +
          3 * a * μ ^ 2 * kB * (T ^ 2)⁻¹ +
          (-μ) ^ 3 * (T ^ 3)⁻¹)
        = κ * kB ^ (a - 1) * Real.Gamma (a + 1) * (T ^ 3)⁻¹ *
            ((-μ) ^ 3 + 3 * a * μ ^ 2 * kB * T +
              3 * a * (a + 1) * (-μ) * kB ^ 2 * T ^ 2 +
              a * (a + 1) * (a + 2) * kB ^ 3 * T ^ 3) := by
      field_simp [hT.ne']
      ring
    _ = (-(κ * kB ^ (a - 1) * T ^ (a - 4) * Real.Gamma (a + 1)) * Real.exp (μ / (kB * T)) *
          ((-μ) ^ 3 + 3 * a * μ ^ 2 * kB * T +
            3 * a * (a + 1) * (-μ) * kB ^ 2 * T ^ 2 +
            a * (a + 1) * (a + 2) * kB ^ 3 * T ^ 3)) /
          (-T ^ (a - 1) * Real.exp (μ / (kB * T))) := by
      rw [← hT_pow]
      field_simp [hT.ne', hξ_ne]

/-- **Source erratum (`Appendix B`, `drafta.tex:868–876`)**:
when `μ < 0` is held fixed (`ξ = exp(μ / (k_B T)) → 1`), the ratio `C^{111}_± / C^{111}_c`
converges as `T → +∞` to `-st.sign * Li_{a + 2}(-st.sign) > 0`, which is strictly less than `1`
for Fermi–Dirac and strictly greater than `1` for Bose–Einstein (hence `≠ 1`). -/
theorem quantumGas_classical_fixedMu_ratio_ne_one (st : QuantumStat)
    {κ a kB μ : ℝ} (hκ : 0 < κ) (ha : 1 / 2 ≤ a) (hkB : 0 < kB) (hμ : μ < 0) :
    let A := κ * Real.Gamma (a + 1) * kB ^ (a + 1)
    let L := -st.sign * Real.polylog (a + 2) (-st.sign)
    0 < L ∧ L ≠ 1 ∧
      Tendsto (fun T : ℝ ↦ quantumGasC111 st κ a kB T μ /
        rigidGasC111 A (a + 1) kB T μ) atTop (𝓝 L) ∧
      ¬ Tendsto (fun T : ℝ ↦ quantumGasC111 st κ a kB T μ /
        rigidGasC111 A (a + 1) kB T μ) atTop (𝓝 1) := by
  intro A L
  have hΓ : 0 < Real.Gamma (a + 1) := Real.Gamma_pos_of_pos (by linarith)
  let D : ℝ := κ * kB ^ (a + 2) * Real.Gamma (a + 1) * a * (a + 1) * (a + 2)
  have hD_pos : 0 < D := by positivity
  have hQ := quantumGasC111_tendsto_asymptotic_fixedMu st (κ := κ) ha hkB hμ
  have hR := rigidGasC111_tendsto_asymptotic_fixedMu κ a (μ := μ) hkB
  have hdiv : Tendsto (fun T : ℝ ↦
      (quantumGasC111 st κ a kB T μ / (-T ^ (a - 1) * Real.exp (μ / (kB * T)))) /
      (rigidGasC111 A (a + 1) kB T μ / (-T ^ (a - 1) * Real.exp (μ / (kB * T)))))
      atTop (𝓝 ((D * L) / D)) := by
    have hdiv0 := hQ.div hR hD_pos.ne'
    have hlim_eq :
        κ * kB ^ (a + 2) * Real.Gamma (a + 1) * a * (a + 1) * (a + 2) *
          (-st.sign * Real.polylog (a + 2) (-st.sign)) /
          (κ * kB ^ (a + 2) * Real.Gamma (a + 1) * a * (a + 1) * (a + 2)) =
        (D * L) / D := by
      dsimp [D, L]
    rw [hlim_eq] at hdiv0
    exact hdiv0.congr fun _ ↦ Pi.div_apply _ _ _
  have hlim_simp : (D * L) / D = L := mul_div_cancel_left₀ L hD_pos.ne'
  rw [hlim_simp] at hdiv
  have hratio : Tendsto (fun T : ℝ ↦ quantumGasC111 st κ a kB T μ /
      rigidGasC111 A (a + 1) kB T μ) atTop (𝓝 L) := by
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hden_ne : -T ^ (a - 1) * Real.exp (μ / (kB * T)) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (Real.rpow_pos_of_pos hT _).ne') (Real.exp_ne_zero _)
    rw [div_div_div_cancel_right₀ hden_ne]
  obtain ⟨hL_pos, hL_ne⟩ :=
    neg_sign_mul_polylog_neg_sign_pos_and_ne_one st (by linarith : 1 < a + 2)
  refine ⟨hL_pos, hL_ne, hratio, fun ht1 ↦ ?_⟩
  exact hL_ne (tendsto_nhds_unique hratio ht1)

/-- Specialization of `quantumGas_classical_fixedMu_ratio_ne_one` to a 3-DOF ideal gas in a 3D
box (`a = 1 / 2`, `c = a + 1 = 3 / 2`, `drafta.tex:876`). -/
theorem quantumGas_classical_fixedMu_box_ne_one (st : QuantumStat)
    {κ kB μ : ℝ} (hκ : 0 < κ) (hkB : 0 < kB) (hμ : μ < 0) :
    let A := κ * Real.Gamma ((1 / 2 : ℝ) + 1) * kB ^ ((1 / 2 : ℝ) + 1)
    ¬ Tendsto (fun T : ℝ ↦ quantumGasC111 st κ (1 / 2) kB T μ /
      rigidGasC111 A (3 / 2) kB T μ) atTop (𝓝 1) := by
  have h := (quantumGas_classical_fixedMu_ratio_ne_one st (a := 1 / 2) hκ le_rfl hkB hμ).2.2.2
  simpa only [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] using h

end ClassicalLimitAsymptotics

end Papers.arxiv_2402_14267
