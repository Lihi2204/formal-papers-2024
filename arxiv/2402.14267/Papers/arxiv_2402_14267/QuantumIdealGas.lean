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
public import PaperLib.Analysis.SpecialFunctions.RealPolylog
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Papers.arxiv_2402_14267.GeneralAsymmetry
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Asymmetric Relaxation of Quantum Ideal Gases

This module formalizes the Bose–Einstein and Fermi–Dirac results of Section 6 (`\label{sec:QG}`,
lines 552–615) and Appendix B (`\label{app:QG}`, lines 828–859) of `arXiv:2402.14267v2` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Equations of state and potential** (`Eq. (20)`): `quantumGasU`, `quantumGasN`,
  `quantumGasPsi`, `hasDerivAt_quantumGasPsi_mu`, `contDiffOn_quantumGasPsi`, and the Legendre
  identity `quantumGas_legendre_identity`.
- **Amari–Chentsov tensor and negativity** (`Eq. (21)`): `quantumGasC111`,
  `quantumGasC111_eq_neg_thirdDeriv`, `amariChentsovDual_quantumGasPsi`,
  `quantumGasC111_eq_neg_deriv_firstLaw`, `secondDeriv_quantumGasPsi_pos`, and
  `quantumGasC111_neg`.
- **Proposition 2, Figure 2 profile, and non-vacuity**: shared scalar isobaric lemmas
  (`isobaric_cooling_faster_of_thirdDeriv_pos`, `isobaric_equidistant_closer_hot_of_thirdDeriv_pos`,
  `isobaric_cooling_crit_min_of_thirdDeriv_pos`, `isobaric_equidistant_exists_of_tendsto_atTop`),
  `quantumGas_cooling_faster_than_warming`, `quantumGas_equidistant_closer_hot`,
  `quantumGas_cooling_crit_min`, `quantumGas_equidistant_exists`, and
  `quantumGas_cooling_faster_than_warming_nonvacuous`.

## Formalization Notes

None for the constant-`μ < 0` quantum ideal gas results in Section 6; see
`Papers/arxiv_2402_14267/ClassicalRigidGas.lean` for the Appendix B asymptotic discrepancy.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2402_14267

section QuantumIdealGas

/-- Internal energy `U_±` of a Fermi–Dirac or Bose–Einstein ideal gas (`Eq. (20a)`). -/
noncomputable def quantumGasU (st : QuantumStat) (κ a kB T μ : ℝ) : ℝ :=
  -st.sign * κ * Real.Gamma (a + 2) * (kB * T) ^ (a + 2) *
    Real.polylog (a + 2) (-st.sign * Real.exp (μ / (kB * T)))

/-- Definitional unfolding of `quantumGasU`. -/
theorem quantumGasU_def (st : QuantumStat) (κ a kB T μ : ℝ) :
    quantumGasU st κ a kB T μ =
      -st.sign * κ * Real.Gamma (a + 2) * (kB * T) ^ (a + 2) *
        Real.polylog (a + 2) (-st.sign * Real.exp (μ / (kB * T))) := by
  rw [quantumGasU]

/-- Particle number `N_±` of a Fermi–Dirac or Bose–Einstein ideal gas (`Eq. (20b)`). -/
noncomputable def quantumGasN (st : QuantumStat) (κ a kB T μ : ℝ) : ℝ :=
  -st.sign * κ * Real.Gamma (a + 1) * (kB * T) ^ (a + 1) *
    Real.polylog (a + 1) (-st.sign * Real.exp (μ / (kB * T)))

/-- Definitional unfolding of `quantumGasN`. -/
theorem quantumGasN_def (st : QuantumStat) (κ a kB T μ : ℝ) :
    quantumGasN st κ a kB T μ =
      -st.sign * κ * Real.Gamma (a + 1) * (kB * T) ^ (a + 1) *
        Real.polylog (a + 1) (-st.sign * Real.exp (μ / (kB * T))) := by
  rw [quantumGasN]

/-- Thermodynamic Massieu-type potential `ψ(T, μ)` for a quantum ideal gas
(`drafta.tex:577`). -/
noncomputable def quantumGasPsi (st : QuantumStat) (κ a kB T μ : ℝ) : ℝ :=
  -st.sign * κ * Real.Gamma (a + 1) * (kB * T) ^ (a + 2) *
    Real.polylog (a + 2) (-st.sign * Real.exp (μ / (kB * T)))

/-- Definitional unfolding of `quantumGasPsi`. -/
theorem quantumGasPsi_def (st : QuantumStat) (κ a kB T μ : ℝ) :
    quantumGasPsi st κ a kB T μ =
      -st.sign * κ * Real.Gamma (a + 1) * (kB * T) ^ (a + 2) *
        Real.polylog (a + 2) (-st.sign * Real.exp (μ / (kB * T))) := by
  rw [quantumGasPsi]

/-- Constant-`μ` Amari–Chentsov component `C^{111}_±` (`Eq. (21)`). -/
noncomputable def quantumGasC111 (st : QuantumStat) (κ a kB T μ : ℝ) : ℝ :=
  let ξ := Real.exp (μ / (kB * T))
  let σ := -st.sign
  σ * κ * kB ^ (a - 1) * T ^ (a - 4) * Real.Gamma (a + 1) *
    (μ ^ 3 * Real.polylog (a - 1) (σ * ξ) +
      a * kB * T * ((a + 1) * kB * T * (3 * μ * Real.polylog (a + 1) (σ * ξ) -
        (a + 2) * kB * T * Real.polylog (a + 2) (σ * ξ)) -
        3 * μ ^ 2 * Real.polylog a (σ * ξ)))

/-- Definitional unfolding of `quantumGasC111`. -/
theorem quantumGasC111_def (st : QuantumStat) (κ a kB T μ : ℝ) :
    quantumGasC111 st κ a kB T μ =
      -st.sign * κ * kB ^ (a - 1) * T ^ (a - 4) * Real.Gamma (a + 1) *
        (μ ^ 3 * Real.polylog (a - 1) (-st.sign * Real.exp (μ / (kB * T))) +
          a * kB * T * ((a + 1) * kB * T *
            (3 * μ * Real.polylog (a + 1) (-st.sign * Real.exp (μ / (kB * T))) -
              (a + 2) * kB * T * Real.polylog (a + 2) (-st.sign * Real.exp (μ / (kB * T)))) -
            3 * μ ^ 2 * Real.polylog a (-st.sign * Real.exp (μ / (kB * T))))) := by
  rw [quantumGasC111]

/-- Derivative of `τ ↦ μ / (kB * τ)` wrt temperature `τ > 0`. -/
theorem hasDerivAt_div_mul (kB μ : ℝ) {τ : ℝ} (hkB : 0 < kB) (hτ : 0 < τ) :
    HasDerivAt (fun x : ℝ ↦ μ / (kB * x)) (-(μ / (kB * τ ^ 2))) τ := by
  have hinv := (hasDerivAt_inv hτ.ne').const_mul (μ / kB)
  refine (hinv.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · dsimp; ring
  · field_simp [hkB.ne', hτ.ne']

private noncomputable def qgPoly (st : QuantumStat) (b kB μ τ : ℝ) : ℝ :=
  Real.polylog b (-st.sign * Real.exp (μ / (kB * τ)))

private lemma hasDerivAt_qgPoly (st : QuantumStat) (b kB μ : ℝ) {τ : ℝ}
    (hkB : 0 < kB) (hτ : 0 < τ) (hμ : μ < 0) :
    HasDerivAt (qgPoly st b kB μ) (-(μ / (kB * τ ^ 2)) * qgPoly st (b - 1) kB μ τ) τ := by
  have hu : μ / (kB * τ) < 0 := div_neg_of_neg_of_pos hμ (mul_pos hkB hτ)
  have hcomp := (hasDerivAt_polylog_exp b st.neg_sign_eq_one_or_neg_one hu).comp τ
    (hasDerivAt_div_mul kB μ hkB hτ)
  exact (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by dsimp [qgPoly]; ring)

private lemma contDiffAt_qgPoly (n : ℕ) (st : QuantumStat) (b kB μ : ℝ) {τ : ℝ}
    (hkB : 0 < kB) (hτ : 0 < τ) (hμ : μ < 0) :
    ContDiffAt ℝ n (qgPoly st b kB μ) τ := by
  have hu : μ / (kB * τ) < 0 := div_neg_of_neg_of_pos hμ (mul_pos hkB hτ)
  have hpoly := contDiffAt_polylog_exp n b st.neg_sign_eq_one_or_neg_one hu
  have harg : ContDiffAt ℝ n (fun x : ℝ ↦ μ / (kB * x)) τ :=
    contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id) (mul_pos hkB hτ).ne'
  have hc : ContDiffAt ℝ n
      ((fun r ↦ Real.polylog b (-st.sign * Real.exp r)) ∘ (fun x ↦ μ / (kB * x))) τ :=
    hpoly.comp τ harg
  exact hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_rpow_mul_qgPoly (st : QuantumStat) (m b kB μ : ℝ) {τ : ℝ}
    (hkB : 0 < kB) (hτ : 0 < τ) (hμ : μ < 0) :
    HasDerivAt (fun x : ℝ ↦ x ^ m * qgPoly st b kB μ x)
      (m * τ ^ (m - 1) * qgPoly st b kB μ τ -
        (μ / kB) * τ ^ (m - 2) * qgPoly st (b - 1) kB μ τ) τ := by
  have hr := Real.hasDerivAt_rpow_const (x := τ) (p := m) (Or.inl hτ.ne')
  refine (hr.mul (hasDerivAt_qgPoly st b kB μ hkB hτ hμ)).congr_deriv ?_
  have hpow : τ ^ m * (τ ^ 2)⁻¹ = τ ^ (m - 2) := by
    rw [← Real.rpow_two, ← Real.rpow_neg hτ.le, ← Real.rpow_add hτ]
    ring_nf
  calc m * τ ^ (m - 1) * qgPoly st b kB μ τ +
        τ ^ m * (-(μ / (kB * τ ^ 2)) * qgPoly st (b - 1) kB μ τ)
      = m * τ ^ (m - 1) * qgPoly st b kB μ τ -
          (μ / kB) * (τ ^ m * (τ ^ 2)⁻¹) * qgPoly st (b - 1) kB μ τ := by ring
    _ = m * τ ^ (m - 1) * qgPoly st b kB μ τ -
          (μ / kB) * τ ^ (m - 2) * qgPoly st (b - 1) kB μ τ := by rw [hpow]

/-- Partial derivative wrt `μ`: `∂ψ/∂μ = N_±` (`drafta.tex:577, 842`). -/
theorem hasDerivAt_quantumGasPsi_mu (st : QuantumStat) (κ a kB T : ℝ) {μ : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hμ : μ < 0) :
    HasDerivAt (fun ν ↦ quantumGasPsi st κ a kB T ν) (quantumGasN st κ a kB T μ) μ := by
  have hu : μ / (kB * T) < 0 := div_neg_of_neg_of_pos hμ (mul_pos hkB hT)
  have hpoly := hasDerivAt_polylog_exp (a + 2) st.neg_sign_eq_one_or_neg_one hu
  have harg : HasDerivAt (fun ν : ℝ ↦ ν / (kB * T)) (kB * T)⁻¹ μ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id μ).div_const (kB * T)
  let C := -st.sign * κ * Real.Gamma (a + 1) * (kB * T) ^ (a + 2)
  have hcomp := (hpoly.comp μ harg).const_mul C
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun ν ↦
    (quantumGasPsi_def st κ a kB T ν).symm)).congr_deriv ?_
  have hkT : 0 < kB * T := mul_pos hkB hT
  have hpow : (kB * T) ^ (a + 2) * (kB * T)⁻¹ = (kB * T) ^ (a + 1) := by
    rw [show a + 2 = (a + 1) + 1 by ring, Real.rpow_add_one hkT.ne', mul_assoc,
      mul_inv_cancel₀ hkT.ne', mul_one]
  rw [show a + 2 - 1 = a + 1 by ring, quantumGasN_def]
  dsimp [C]
  calc
    -st.sign * κ * Real.Gamma (a + 1) * (kB * T) ^ (a + 2) *
        (Real.polylog (a + 1) (-st.sign * Real.exp (μ / (kB * T))) * (kB * T)⁻¹)
        = -st.sign * κ * Real.Gamma (a + 1) * ((kB * T) ^ (a + 2) * (kB * T)⁻¹) *
            Real.polylog (a + 1) (-st.sign * Real.exp (μ / (kB * T))) := by ring
    _ = -st.sign * κ * Real.Gamma (a + 1) * (kB * T) ^ (a + 1) *
          Real.polylog (a + 1) (-st.sign * Real.exp (μ / (kB * T))) := by rw [hpow]

private noncomputable def qgPsi1 (st : QuantumStat) (κ a kB μ τ : ℝ) : ℝ :=
  -st.sign * κ * Real.Gamma (a + 1) * kB ^ (a + 1) *
    ((a + 2) * kB * τ ^ (a + 1) * qgPoly st (a + 2) kB μ τ -
      μ * τ ^ a * qgPoly st (a + 1) kB μ τ)

private noncomputable def qgPsi2 (st : QuantumStat) (κ a kB μ τ : ℝ) : ℝ :=
  -st.sign * κ * Real.Gamma (a + 1) * kB ^ a *
    ((a + 1) * (a + 2) * kB ^ 2 * τ ^ a * qgPoly st (a + 2) kB μ τ -
      2 * (a + 1) * μ * kB * τ ^ (a - 1) * qgPoly st (a + 1) kB μ τ +
      μ ^ 2 * τ ^ (a - 2) * qgPoly st a kB μ τ)

private lemma hasDerivAt_quantumGasPsi_T (st : QuantumStat) (κ a kB μ : ℝ) {T : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hμ : μ < 0) :
    HasDerivAt (fun τ ↦ quantumGasPsi st κ a kB τ μ) (qgPsi1 st κ a kB μ T) T := by
  let C := -st.sign * κ * Real.Gamma (a + 1) * kB ^ (a + 2)
  have hd := (hasDerivAt_rpow_mul_qgPoly st (a + 2) (a + 2) kB μ hkB hT hμ).const_mul C
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hT] with τ hτ
    rw [quantumGasPsi_def, Real.mul_rpow hkB.le hτ.le]
    dsimp [C, qgPoly]
    ring
  · have hk2 : kB ^ (a + 2) = kB ^ (a + 1) * kB := by
      rw [← Real.rpow_add_one hkB.ne' (a + 1)]
      ring_nf
    dsimp [C, qgPsi1]
    rw [show a + 2 - 1 = a + 1 by ring, show a + 2 - 2 = a by ring, hk2]
    field_simp [hkB.ne']

private lemma hasDerivAt_qgPsi1_T (st : QuantumStat) (κ a kB μ : ℝ) {T : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hμ : μ < 0) :
    HasDerivAt (qgPsi1 st κ a kB μ) (qgPsi2 st κ a kB μ T) T := by
  have h1 := (hasDerivAt_rpow_mul_qgPoly st (a + 1) (a + 2) kB μ hkB hT hμ).const_mul
    ((a + 2) * kB)
  have h2 := (hasDerivAt_rpow_mul_qgPoly st a (a + 1) kB μ hkB hT hμ).const_mul μ
  have hd := (h1.sub h2).const_mul (-st.sign * κ * Real.Gamma (a + 1) * kB ^ (a + 1))
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
    dsimp [qgPsi1]; ring)).congr_deriv ?_
  dsimp [qgPsi2]
  rw [show a + 1 - 1 = a by ring, show a + 1 - 2 = a - 1 by ring,
    show a + 2 - 1 = a + 1 by ring, Real.rpow_add_one hkB.ne' a]
  field_simp [hkB.ne']
  ring

private lemma hasDerivAt_qgPsi2_T (st : QuantumStat) (κ a kB μ : ℝ) {T : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hμ : μ < 0) :
    HasDerivAt (qgPsi2 st κ a kB μ) (-quantumGasC111 st κ a kB T μ) T := by
  have h1 := (hasDerivAt_rpow_mul_qgPoly st a (a + 2) kB μ hkB hT hμ).const_mul
    ((a + 1) * (a + 2) * kB ^ 2)
  have h2 := (hasDerivAt_rpow_mul_qgPoly st (a - 1) (a + 1) kB μ hkB hT hμ).const_mul
    (2 * (a + 1) * μ * kB)
  have h3 := (hasDerivAt_rpow_mul_qgPoly st (a - 2) a kB μ hkB hT hμ).const_mul (μ ^ 2)
  have hd := ((h1.sub h2).add h3).const_mul (-st.sign * κ * Real.Gamma (a + 1) * kB ^ a)
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
    dsimp [qgPsi2]; ring)).congr_deriv ?_
  have hka : kB ^ a = kB ^ (a - 1) * kB := by rw [← Real.rpow_add_one hkB.ne', sub_add_cancel]
  have hT3 : T ^ (a - 1) = T ^ (a - 4) * T ^ 3 := by
    rw [← Real.rpow_natCast T 3, ← Real.rpow_add hT]
    ring_nf
  have hT2 : T ^ (a - 2) = T ^ (a - 4) * T ^ 2 := by
    rw [← Real.rpow_natCast T 2, ← Real.rpow_add hT]
    ring_nf
  have hT1 : T ^ (a - 3) = T ^ (a - 4) * T := by
    rw [← Real.rpow_add_one hT.ne' (a - 4)]
    ring_nf
  rw [quantumGasC111_def]
  dsimp [qgPoly]
  rw [show a + 2 - 1 = a + 1 by ring, show a + 1 - 1 = a by ring,
    show a - 1 - 1 = a - 2 by ring, show a - 1 - 2 = a - 3 by ring,
    show a - 2 - 1 = a - 3 by ring, show a - 2 - 2 = a - 4 by ring, hka, hT3, hT2, hT1]
  field_simp [hkB.ne']
  ring

/-- Smoothness of `τ ↦ quantumGasPsi st κ a kB τ μ` of any order `n : ℕ` on `Ioi 0`. -/
theorem contDiffOn_quantumGasPsi (n : ℕ) (st : QuantumStat) (κ a kB μ : ℝ)
    (hkB : 0 < kB) (hμ : μ < 0) :
    ContDiffOn ℝ n (fun τ ↦ quantumGasPsi st κ a kB τ μ) (Ioi 0) := by
  intro T hT
  rw [mem_Ioi] at hT
  have hcd : ContDiffAt ℝ n (fun τ : ℝ ↦
      (-st.sign * κ * Real.Gamma (a + 1) * kB ^ (a + 2)) *
        (τ ^ (a + 2) * qgPoly st (a + 2) kB μ τ)) T :=
    contDiffAt_const.mul ((Real.contDiffAt_rpow_const_of_ne hT.ne').mul
      (contDiffAt_qgPoly n st (a + 2) kB μ hkB hT hμ))
  have hev : (fun τ ↦ (-st.sign * κ * Real.Gamma (a + 1) * kB ^ (a + 2)) *
      (τ ^ (a + 2) * qgPoly st (a + 2) kB μ τ)) =ᶠ[𝓝 T]
      (fun τ ↦ quantumGasPsi st κ a kB τ μ) := by
    filter_upwards [lt_mem_nhds hT] with τ hτ
    rw [quantumGasPsi_def, Real.mul_rpow hkB.le hτ.le]
    dsimp [qgPoly]
    ring
  exact (hcd.congr_of_eventuallyEq hev.symm).contDiffWithinAt

/-- Legendre identity `T ∂ψ/∂T + μ N_± - ψ = U_±` (`drafta.tex:564–577, 839`). -/
theorem quantumGas_legendre_identity (st : QuantumStat) (κ : ℝ) {a kB T μ : ℝ}
    (ha : a + 1 ≠ 0) (hkB : 0 < kB) (hT : 0 < T) (hμ : μ < 0) :
    T * deriv (fun τ ↦ quantumGasPsi st κ a kB τ μ) T + μ * quantumGasN st κ a kB T μ -
      quantumGasPsi st κ a kB T μ = quantumGasU st κ a kB T μ := by
  rw [(hasDerivAt_quantumGasPsi_T st κ a kB μ hkB hT hμ).deriv]
  dsimp [qgPsi1, qgPoly]
  have hk1 : kB ^ (a + 1) = kB ^ a * kB := Real.rpow_add_one hkB.ne' a
  have hk2 : kB ^ (a + 2) = kB ^ a * kB ^ 2 := by
    rw [← Real.rpow_natCast kB 2, ← Real.rpow_add hkB]
    ring_nf
  have hT1 : T ^ (a + 1) = T ^ a * T := Real.rpow_add_one hT.ne' a
  have hT2 : T ^ (a + 2) = T ^ a * T ^ 2 := by
    rw [← Real.rpow_natCast T 2, ← Real.rpow_add hT]
    ring_nf
  have hG : Real.Gamma (a + 2) = (a + 1) * Real.Gamma (a + 1) := by
    rw [show a + 2 = (a + 1) + 1 by ring, Real.Gamma_add_one ha]
  rw [quantumGasN_def, quantumGasPsi_def, quantumGasU_def, hG,
    Real.mul_rpow hkB.le hT.le, Real.mul_rpow hkB.le hT.le, hk1, hk2, hT1, hT2]
  ring

/-- Verification that `quantumGasC111` equals `-∂³ψ/∂T³` (`Eq. (21)` & `Eq. (19)`). -/
theorem quantumGasC111_eq_neg_thirdDeriv (st : QuantumStat) (κ a kB T μ : ℝ)
    (hkB : 0 < kB) (hT : 0 < T) (hμ : μ < 0) :
    quantumGasC111 st κ a kB T μ =
      -deriv (deriv (deriv (fun τ ↦ quantumGasPsi st κ a kB τ μ))) T := by
  have hev1 : deriv (fun τ ↦ quantumGasPsi st κ a kB τ μ) =ᶠ[𝓝 T] qgPsi1 st κ a kB μ := by
    filter_upwards [lt_mem_nhds hT] with τ hτ
    exact (hasDerivAt_quantumGasPsi_T st κ a kB μ hkB hτ hμ).deriv
  have hev2 : deriv (deriv (fun τ ↦ quantumGasPsi st κ a kB τ μ)) =ᶠ[𝓝 T] qgPsi2 st κ a kB μ := by
    filter_upwards [hev1.eventuallyEq_nhds, lt_mem_nhds hT] with τ hfdτ hτ
    rw [hfdτ.deriv_eq, (hasDerivAt_qgPsi1_T st κ a kB μ hkB hτ hμ).deriv]
  rw [((hasDerivAt_qgPsi2_T st κ a kB μ hkB hT hμ).congr_of_eventuallyEq hev2).deriv, neg_neg]

/-- Evaluation of the 1D dual Amari–Chentsov tensor `amariChentsovDual` on `T ↦ quantumGasPsi`
recovers `quantumGasC111`. -/
theorem amariChentsovDual_quantumGasPsi (st : QuantumStat) (κ a kB T μ : ℝ)
    (hkB : 0 < kB) (hT : 0 < T) (hμ : μ < 0) :
    amariChentsovDual (fun τ ↦ quantumGasPsi st κ a kB τ μ) T 1 1 1 =
      quantumGasC111 st κ a kB T μ := by
  rw [amariChentsovDual_real, quantumGasC111_eq_neg_thirdDeriv st κ a kB T μ hkB hT hμ]
  ring

/-- Appendix B First-Law derivation check (`drafta.tex:849–858`):
`C^{111}_± = -∂/∂T ((1/T) ∂U_±/∂T - (μ/T) ∂N_±/∂T)`. -/
theorem quantumGasC111_eq_neg_deriv_firstLaw (st : QuantumStat) (κ : ℝ) {a kB T μ : ℝ}
    (ha : a + 1 ≠ 0) (hkB : 0 < kB) (hT : 0 < T) (hμ : μ < 0) :
    quantumGasC111 st κ a kB T μ =
      -deriv (fun τ ↦ (1 / τ) * deriv (fun s ↦ quantumGasU st κ a kB s μ) τ -
        (μ / τ) * deriv (fun s ↦ quantumGasN st κ a kB s μ) τ) T := by
  have hU_deriv : ∀ τ : ℝ, 0 < τ →
      HasDerivAt (fun s ↦ quantumGasU st κ a kB s μ)
        ((a + 1) * qgPsi1 st κ a kB μ τ) τ := fun τ hτ ↦ by
    have heq : (fun s ↦ quantumGasU st κ a kB s μ) =
        fun s ↦ (a + 1) * quantumGasPsi st κ a kB s μ := funext fun s ↦ by
      rw [quantumGasU_def, quantumGasPsi_def, show a + 2 = (a + 1) + 1 by ring,
        Real.Gamma_add_one ha]
      ring
    rw [heq]
    exact (hasDerivAt_quantumGasPsi_T st κ a kB μ hkB hτ hμ).const_mul (a + 1)
  have hN_deriv : ∀ τ : ℝ, 0 < τ →
      HasDerivAt (fun s ↦ quantumGasN st κ a kB s μ)
        (-st.sign * κ * Real.Gamma (a + 1) * kB ^ a *
          ((a + 1) * kB * τ ^ a * qgPoly st (a + 1) kB μ τ -
            μ * τ ^ (a - 1) * qgPoly st a kB μ τ)) τ := fun τ hτ ↦ by
    let CN := -st.sign * κ * Real.Gamma (a + 1) * kB ^ (a + 1)
    have hd := (hasDerivAt_rpow_mul_qgPoly st (a + 1) (a + 1) kB μ hkB hτ hμ).const_mul CN
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds hτ] with s hs
      rw [quantumGasN_def, Real.mul_rpow hkB.le hs.le]
      dsimp [CN, qgPoly]
      ring
    · dsimp [CN]
      rw [show a + 1 - 1 = a by ring, show a + 1 - 2 = a - 1 by ring,
        Real.rpow_add_one hkB.ne' a]
      field_simp [hkB.ne']
  have hev : (fun τ ↦ (1 / τ) * deriv (fun s ↦ quantumGasU st κ a kB s μ) τ -
      (μ / τ) * deriv (fun s ↦ quantumGasN st κ a kB s μ) τ) =ᶠ[𝓝 T] qgPsi2 st κ a kB μ := by
    filter_upwards [lt_mem_nhds hT] with τ hτ
    rw [(hU_deriv τ hτ).deriv, (hN_deriv τ hτ).deriv]
    have hTa : τ ^ a = τ ^ (a - 1) * τ := by rw [← Real.rpow_add_one hτ.ne', sub_add_cancel]
    have hTa_1 : τ ^ (a - 1) = τ ^ (a - 2) * τ := by
      rw [← Real.rpow_add_one hτ.ne' (a - 2)]
      ring_nf
    dsimp [qgPsi1, qgPsi2]
    rw [Real.rpow_add_one hkB.ne' a, Real.rpow_add_one hτ.ne' a, hTa, hTa_1]
    field_simp [hτ.ne']
    ring
  rw [hev.deriv_eq, (hasDerivAt_qgPsi2_T st κ a kB μ hkB hT hμ).deriv, neg_neg]

private lemma neg_sign_mul_qgPoly_pos (st : QuantumStat) {b kB T μ : ℝ}
    (hb : -1 < b) (hkB : 0 < kB) (hT : 0 < T) (hμ : μ < 0) :
    0 < -st.sign * qgPoly st b kB μ T := by
  have hξ0 : 0 < Real.exp (μ / (kB * T)) := Real.exp_pos _
  have hξ1 : Real.exp (μ / (kB * T)) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos hμ (mul_pos hkB hT))
  dsimp [qgPoly]
  cases st with
  | fermi =>
    simp only [QuantumStat.sign_fermi, neg_mul, one_mul]
    exact neg_pos.mpr (polylog_neg_of_neg hb hξ0 hξ1)
  | bose =>
    simp only [QuantumStat.sign_bose, neg_neg, one_mul]
    exact Real.polylog_pos b ⟨hξ0, hξ1⟩

/-- Second derivative `∂²ψ/∂T² > 0` for `κ > 0, a ≥ 1/2, kB > 0, T > 0, μ < 0`
(strict convexity of `T ↦ ψ(T, μ)` on `Ioi 0`). -/
theorem secondDeriv_quantumGasPsi_pos (st : QuantumStat) {κ a kB T μ : ℝ}
    (hκ : 0 < κ) (ha : 1 / 2 ≤ a) (hkB : 0 < kB) (hT : 0 < T) (hμ : μ < 0) :
    0 < deriv (deriv (fun τ ↦ quantumGasPsi st κ a kB τ μ)) T := by
  have hev1 : deriv (fun τ ↦ quantumGasPsi st κ a kB τ μ) =ᶠ[𝓝 T] qgPsi1 st κ a kB μ := by
    filter_upwards [lt_mem_nhds hT] with τ hτ
    exact (hasDerivAt_quantumGasPsi_T st κ a kB μ hkB hτ hμ).deriv
  rw [hev1.deriv_eq, (hasDerivAt_qgPsi1_T st κ a kB μ hkB hT hμ).deriv]
  have hΓ : 0 < Real.Gamma (a + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hLa2 := neg_sign_mul_qgPoly_pos st (b := a + 2) (by linarith) hkB hT hμ
  have hLa1 := neg_sign_mul_qgPoly_pos st (b := a + 1) (by linarith) hkB hT hμ
  have hLa0 := neg_sign_mul_qgPoly_pos st (b := a) (by linarith) hkB hT hμ
  have hμ2 : 0 < μ ^ 2 := sq_pos_of_neg hμ
  have hneg : 0 < -μ := neg_pos.mpr hμ
  have hsplit : qgPsi2 st κ a kB μ T =
      κ * Real.Gamma (a + 1) * kB ^ a *
        ((a + 1) * (a + 2) * kB ^ 2 * T ^ a * (-st.sign * qgPoly st (a + 2) kB μ T) +
          2 * (a + 1) * (-μ) * kB * T ^ (a - 1) * (-st.sign * qgPoly st (a + 1) kB μ T) +
          μ ^ 2 * T ^ (a - 2) * (-st.sign * qgPoly st a kB μ T)) := by
    dsimp [qgPsi2]
    ring
  rw [hsplit]
  positivity

/-- **Strict negativity of `C^{111}_±`** (`drafta.tex:594`):
for `κ > 0, a ≥ 1/2, kB > 0, T > 0, μ < 0`, every term of `Eq. (21)` is strictly negative. -/
theorem quantumGasC111_neg (st : QuantumStat) {κ a kB T μ : ℝ}
    (hκ : 0 < κ) (ha : 1 / 2 ≤ a) (hkB : 0 < kB) (hT : 0 < T) (hμ : μ < 0) :
    quantumGasC111 st κ a kB T μ < 0 := by
  have hΓ : 0 < Real.Gamma (a + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hLm1 := neg_sign_mul_qgPoly_pos st (b := a - 1) (by linarith) hkB hT hμ
  have hL0 := neg_sign_mul_qgPoly_pos st (b := a) (by linarith) hkB hT hμ
  have hL1 := neg_sign_mul_qgPoly_pos st (b := a + 1) (by linarith) hkB hT hμ
  have hL2 := neg_sign_mul_qgPoly_pos st (b := a + 2) (by linarith) hkB hT hμ
  have hneg : 0 < -μ := neg_pos.mpr hμ
  have hμ2 : 0 < μ ^ 2 := sq_pos_of_neg hμ
  have hrew : quantumGasC111 st κ a kB T μ =
      -(κ * kB ^ (a - 1) * T ^ (a - 4) * Real.Gamma (a + 1) *
        ((-μ) ^ 3 * (-st.sign * qgPoly st (a - 1) kB μ T) +
          3 * a * μ ^ 2 * kB * T * (-st.sign * qgPoly st a kB μ T) +
          3 * a * (a + 1) * (-μ) * kB ^ 2 * T ^ 2 * (-st.sign * qgPoly st (a + 1) kB μ T) +
          a * (a + 1) * (a + 2) * kB ^ 3 * T ^ 3 * (-st.sign * qgPoly st (a + 2) kB μ T))) := by
    rw [quantumGasC111_def]
    dsimp [qgPoly]
    ring
  rw [hrew, neg_lt_zero]
  positivity

private lemma isobaricTemp_gt {Tq T₀ lam t : ℝ} (hT₀ : Tq < T₀) :
    Tq < isobaricTemp Tq T₀ lam t := by
  rw [isobaricTemp_def]
  linarith [mul_pos (sub_pos.mpr hT₀) (Real.exp_pos (-lam * t))]

private lemma isobaricTemp_lt {Tq T₀ lam t : ℝ} (hT₀ : T₀ < Tq) :
    isobaricTemp Tq T₀ lam t < Tq := by
  rw [isobaricTemp_def]
  linarith [mul_pos (sub_pos.mpr hT₀) (Real.exp_pos (-lam * t))]

private lemma isobaricTemp_pos {Tq T₀ lam t : ℝ}
    (hTq : 0 < Tq) (hT₀ : 0 < T₀) (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    0 < isobaricTemp Tq T₀ lam t := by
  have hexp : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [isobaricTemp_def, show Tq + (T₀ - Tq) * Real.exp (-lam * t) =
      Tq * (1 - Real.exp (-lam * t)) + T₀ * Real.exp (-lam * t) by ring]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hTq.le (sub_nonneg.mpr hexp))
    (mul_pos hT₀ (Real.exp_pos _))

private lemma tendsto_isobaricTemp_atTop {Tq T₀ lam : ℝ} (hlam : 0 < lam) :
    Tendsto (isobaricTemp Tq T₀ lam) atTop (𝓝 Tq) := by
  have hexp : Tendsto (fun t ↦ Real.exp (-lam * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))
  simpa only [mul_zero, add_zero] using
    ((tendsto_const_nhds (x := Tq)).add (hexp.const_mul (T₀ - Tq))).congr fun t ↦
      (isobaricTemp_def Tq T₀ lam t).symm

/-- Shared scalar Theorem 2 criterion (`dual` coordinates): any smooth potential `ψ` on `Ioi 0`
with `ψ''' > 0` yields faster cooling than warming along Newton's Law of Cooling trajectories
starting from equidistant initial temperatures `0 < T₀⁻ < T_q < T₀⁺`. -/
theorem isobaric_cooling_faster_of_thirdDeriv_pos {ψ : ℝ → ℝ} {Tq lam T₀minus T₀plus : ℝ}
    (hTq : 0 < Tq) (hlam : 0 < lam)
    (hT₀minus_pos : 0 < T₀minus) (hT₀minus_lt : T₀minus < Tq) (hT₀plus_gt : Tq < T₀plus)
    (hψ : ContDiffOn ℝ 3 ψ (Ioi 0))
    (hψ3 : ∀ τ : ℝ, 0 < τ → 0 < deriv (deriv (deriv ψ)) τ)
    (h_init : bregmanDivergence ψ Tq T₀plus = bregmanDivergence ψ Tq T₀minus) :
    let Tplus := isobaricTemp Tq T₀plus lam
    let Tminus := isobaricTemp Tq T₀minus lam
    (∀ t > 0,
      amariChentsovDual ψ (Tminus t) (deriv Tminus t) (deriv Tminus t) (deriv Tminus t) < 0 ∧
      0 < amariChentsovDual ψ (Tplus t) (deriv Tplus t) (deriv Tplus t) (deriv Tplus t)) ∧
    ∀ t > 0, bregmanDivergence ψ Tq (Tplus t) < bregmanDivergence ψ Tq (Tminus t) := by
  intro Tplus Tminus
  have hTp_pos : ∀ t : ℝ, 0 < Tplus t := fun t ↦ hTq.trans (isobaricTemp_gt hT₀plus_gt)
  have hTm_pos : ∀ t ≥ 0, 0 < Tminus t := fun _ ht ↦ isobaricTemp_pos hTq hT₀minus_pos hlam.le ht
  have hsign : ∀ t > 0,
      amariChentsovDual ψ (Tminus t) (deriv Tminus t) (deriv Tminus t) (deriv Tminus t) < 0 ∧
      0 < amariChentsovDual ψ (Tplus t) (deriv Tplus t) (deriv Tplus t) (deriv Tplus t) := by
    intro t ht
    have hdTp : deriv Tplus t = -lam * (Tplus t - Tq) :=
      (hasDerivAt_isobaricTemp Tq T₀plus lam t).deriv
    have hdTm : deriv Tminus t = -lam * (Tminus t - Tq) :=
      (hasDerivAt_isobaricTemp Tq T₀minus lam t).deriv
    have hdTp_neg : deriv Tplus t < 0 := by
      rw [hdTp]; nlinarith [isobaricTemp_gt (lam := lam) (t := t) hT₀plus_gt]
    have hdTm_pos : 0 < deriv Tminus t := by
      rw [hdTm]; nlinarith [isobaricTemp_lt (lam := lam) (t := t) hT₀minus_lt]
    have hCm : -deriv (deriv (deriv ψ)) (Tminus t) < 0 := neg_lt_zero.mpr (hψ3 _ (hTm_pos t ht.le))
    have hCp : -deriv (deriv (deriv ψ)) (Tplus t) < 0 := neg_lt_zero.mpr (hψ3 _ (hTp_pos t))
    rw [amariChentsovDual_real, amariChentsovDual_real]
    have hpowm : 0 < deriv Tminus t ^ 3 := pow_pos hdTm_pos 3
    have hpowp : deriv Tplus t ^ 3 < 0 := by nlinarith [sq_pos_of_neg hdTp_neg]
    refine ⟨?_, ?_⟩
    · rw [show -deriv (deriv (deriv ψ)) (Tminus t) * deriv Tminus t * deriv Tminus t *
          deriv Tminus t = -deriv (deriv (deriv ψ)) (Tminus t) * deriv Tminus t ^ 3 by ring]
      exact mul_neg_of_neg_of_pos hCm hpowm
    · rw [show -deriv (deriv (deriv ψ)) (Tplus t) * deriv Tplus t * deriv Tplus t *
          deriv Tplus t = -deriv (deriv (deriv ψ)) (Tplus t) * deriv Tplus t ^ 3 by ring]
      exact mul_pos_of_neg_of_neg hCp hpowp
  refine ⟨hsign, ?_⟩
  have hcont_T : ∀ T₀, ContinuousOn (isobaricTemp Tq T₀ lam) (Ici 0) := fun T₀ ↦
    (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_isobaricTemp Tq T₀ lam t).continuousAt).continuousOn
  have hψ_c1 : ContDiffAt ℝ 1 ψ Tq := (hψ.contDiffAt (Ioi_mem_nhds hTq)).of_le (by norm_num)
  have htend : Tendsto
      (fun t ↦ bregmanDivergence ψ Tq (Tminus t) - bregmanDivergence ψ Tq (Tplus t))
      atTop (𝓝 0) := by
    have h1 := tendsto_bregmanDivergence_right_of_tendsto hψ_c1
      (tendsto_isobaricTemp_atTop (T₀ := T₀minus) hlam)
    have h2 := tendsto_bregmanDivergence_right_of_tendsto hψ_c1
      (tendsto_isobaricTemp_atTop (T₀ := T₀plus) hlam)
    simpa only [sub_self] using h1.sub h2
  refine asymmetric_relaxation_dual_1d hlam isOpen_Ioi hψ
    (fun t _ ↦ hTp_pos t) (fun t ht ↦ hTm_pos t ht) (hcont_T T₀plus) (hcont_T T₀minus)
    (fun t _ ↦ hasDerivAt_isobaricTemp Tq T₀plus lam t)
    (fun t _ ↦ hasDerivAt_isobaricTemp Tq T₀minus lam t)
    (by simpa [Tplus, Tminus, isobaricTemp_zero] using h_init) htend fun t ht _ ↦ ?_
  have hs := hsign t ht
  simp only [amariChentsovDual_real] at hs
  linarith [show -deriv (deriv (deriv ψ)) (Tminus t) * deriv Tminus t * deriv Tminus t *
      deriv Tminus t = -deriv (deriv (deriv ψ)) (Tminus t) * deriv Tminus t ^ 3 by ring,
    show -deriv (deriv (deriv ψ)) (Tplus t) * deriv Tplus t * deriv Tplus t *
      deriv Tplus t = -deriv (deriv (deriv ψ)) (Tplus t) * deriv Tplus t ^ 3 by ring]

private lemma hasDerivAt_bregmanDivergence_real {ψ : ℝ → ℝ} {Tq τ : ℝ}
    (hψ : ContDiffAt ℝ 3 ψ τ) :
    HasDerivAt (fun r ↦ bregmanDivergence ψ Tq r) (deriv (deriv ψ) τ * (τ - Tq)) τ := by
  have hdψ : HasDerivAt ψ (deriv ψ τ) τ := (hψ.differentiableAt (by norm_num)).hasDerivAt
  have hfd1 : DifferentiableAt ℝ (fderiv ℝ ψ) τ :=
    (hψ.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hdψ_eq : (fun r ↦ (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (fderiv ℝ ψ r)) = deriv ψ :=
    funext fun r ↦ by
      simp only [ContinuousLinearMap.apply_apply, fderiv_eq_smul_deriv, smul_eq_mul, one_mul]
  have hdiff_dψ : DifferentiableAt ℝ (deriv ψ) τ := by
    rw [← hdψ_eq]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp τ hfd1
  have hd_dψ : HasDerivAt (deriv ψ) (deriv (deriv ψ) τ) τ := hdiff_dψ.hasDerivAt
  have hd : HasDerivAt (fun r ↦ ψ Tq - ψ r - deriv ψ r * (Tq - r))
      (0 - deriv ψ τ - (deriv (deriv ψ) τ * (Tq - τ) + deriv ψ τ * (0 - 1))) τ :=
    ((hasDerivAt_const τ (ψ Tq)).fun_sub hdψ).fun_sub
      (hd_dψ.fun_mul ((hasDerivAt_const τ Tq).fun_sub (hasDerivAt_id τ)))
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun r ↦
    bregmanDivergence_real ψ Tq r)).congr_deriv ?_
  ring

private lemma differentiableAt_secondDeriv {ψ : ℝ → ℝ} {τ : ℝ} (hψ : ContDiffAt ℝ 3 ψ τ) :
    DifferentiableAt ℝ (deriv (deriv ψ)) τ := by
  have hfd2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ ψ)) τ :=
    ((hψ.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have heq : (fun r ↦ (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
      ((ContinuousLinearMap.apply ℝ (ℝ →L[ℝ] ℝ) (1 : ℝ)) (fderiv ℝ (fderiv ℝ ψ) r))) =
      deriv (deriv ψ) := funext fun r ↦ by
    simp only [ContinuousLinearMap.apply_apply, ← hessMetric_def, hessMetric_real, mul_one]
  rw [← heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp τ
    ((ContinuousLinearMap.apply ℝ (ℝ →L[ℝ] ℝ) (1 : ℝ)).differentiableAt.comp τ hfd2)

/-- **Figure 2 temperature-asymmetry lemma** (`arXiv:2402.14267v2`, Figure 2 `DBE.eps` at
`drafta.tex:598`): for any `C³` scalar potential `ψ` on `Ioi 0` with `ψ'' > 0` and `ψ''' > 0`,
an equidistant warmer state `T₀⁺ > T_q` has strictly smaller temperature distance to `T_q` than
the cooler state `0 < T₀⁻ < T_q`. -/
theorem isobaric_equidistant_closer_hot_of_thirdDeriv_pos {ψ : ℝ → ℝ} {Tq T₀minus T₀plus : ℝ}
    (hTq : 0 < Tq) (hT₀minus_pos : 0 < T₀minus) (hT₀minus_lt : T₀minus < Tq)
    (hT₀plus_gt : Tq < T₀plus) (hψ : ContDiffOn ℝ 3 ψ (Ioi 0))
    (hψ2 : ∀ τ : ℝ, 0 < τ → 0 < deriv (deriv ψ) τ)
    (hψ3 : ∀ τ : ℝ, 0 < τ → 0 < deriv (deriv (deriv ψ)) τ)
    (h_init : bregmanDivergence ψ Tq T₀plus = bregmanDivergence ψ Tq T₀minus) :
    T₀plus - Tq < Tq - T₀minus := by
  let f : ℝ → ℝ := fun τ ↦ bregmanDivergence ψ Tq τ
  have hf_deriv : ∀ τ : ℝ, 0 < τ → HasDerivAt f (deriv (deriv ψ) τ * (τ - Tq)) τ := fun τ hτ ↦
    hasDerivAt_bregmanDivergence_real (hψ.contDiffAt (Ioi_mem_nhds hτ))
  have hf_mono : StrictMonoOn f (Ici Tq) := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici Tq)
    (fun τ hτ ↦ (hf_deriv τ (hTq.trans_le (mem_Ici.mp hτ))).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ by
      rw [interior_Ici] at hτ
      exact (hf_deriv τ (hTq.trans hτ)).hasDerivWithinAt)
    (fun τ hτ ↦ by
      rw [interior_Ici] at hτ
      exact mul_pos (hψ2 τ (hTq.trans hτ)) (sub_pos.mpr hτ))
  have hd2_mono : StrictMonoOn (deriv (deriv ψ)) (Ioi 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0)
      (fun τ hτ ↦ (differentiableAt_secondDeriv
        (hψ.contDiffAt (Ioi_mem_nhds hτ))).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ by
        rw [interior_Ioi] at hτ
        exact (differentiableAt_secondDeriv
          (hψ.contDiffAt (Ioi_mem_nhds hτ))).hasDerivAt.hasDerivWithinAt)
      (fun τ hτ ↦ by rw [interior_Ioi] at hτ; exact hψ3 τ hτ)
  let δ : ℝ := Tq - T₀minus
  have hδ_pos : 0 < δ := sub_pos.mpr hT₀minus_lt
  let g : ℝ → ℝ := fun u ↦ f (Tq + u) - f (Tq - u)
  have hg_deriv : ∀ u ∈ Icc 0 δ,
      HasDerivAt g (u * (deriv (deriv ψ) (Tq + u) - deriv (deriv ψ) (Tq - u))) u := by
    intro u hu
    have h1 := (hf_deriv (Tq + u) (by linarith [hu.1])).comp u
      ((hasDerivAt_const u Tq).add (hasDerivAt_id u))
    have h2 := (hf_deriv (Tq - u) (by dsimp [δ] at hu; linarith [hu.2, hT₀minus_pos])).comp u
      ((hasDerivAt_const u Tq).sub (hasDerivAt_id u))
    exact (h1.sub h2).congr_deriv (by ring)
  have hg_mono : StrictMonoOn g (Icc 0 δ) := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 δ)
    (fun u hu ↦ (hg_deriv u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hg_deriv u (interior_subset hu)).hasDerivWithinAt)
    (fun u hu ↦ by
      rw [interior_Icc] at hu
      dsimp [δ] at hu
      exact mul_pos hu.1 (sub_pos.mpr (hd2_mono
        (mem_Ioi.mpr (by linarith [hu.2, hT₀minus_pos]))
        (mem_Ioi.mpr (by linarith [hu.1, hTq]))
        (by linarith [hu.1]))))
  have hg0 : g 0 < g δ := hg_mono ⟨le_rfl, hδ_pos.le⟩ ⟨hδ_pos.le, le_rfl⟩ hδ_pos
  have hf_lt : f T₀plus < f (Tq + δ) := by
    have h0 : g 0 = 0 := by simp [g]
    have hd : g δ = f (Tq + δ) - f T₀minus := by simp [g, δ]
    linarith [h_init]
  by_contra hge
  push Not at hge
  have hle : Tq + δ ≤ T₀plus := by dsimp [δ]; linarith
  have hfm : f (Tq + δ) ≤ f T₀plus := by
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq]
    · exact (hf_mono (mem_Ici.mpr (by linarith)) (mem_Ici.mpr hT₀plus_gt.le) hlt).le
  linarith

private lemma no_two_zeros_of_pos_deriv_at_zero {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Ici 0))
    (hpos : ∀ t > 0, h t = 0 → ∃ h' > 0, HasDerivAt h h' t)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (ha0 : h a = 0) (hb0 : h b = 0) : False := by
  obtain ⟨ha', ha'_pos, hda⟩ := hpos a ha ha0
  have hsla : Tendsto (slope h a) (𝓝[>] a) (𝓝 ha') :=
    (hasDerivAt_iff_tendsto_slope.mp hda).mono_left (nhdsWithin_mono a fun _ hx ↦ ne_of_gt hx)
  rcases Metric.tendsto_nhdsWithin_nhds.mp hsla ha' ha'_pos with ⟨δa, hδa, hball_a⟩
  let b₁ : ℝ := a + min (δa / 2) ((b - a) / 2)
  have hb₁_gt : a < b₁ := by
    dsimp [b₁]
    linarith [lt_min (half_pos hδa) (half_pos (sub_pos.mpr hab))]
  have hb₁_lt : b₁ < b := by dsimp [b₁]; linarith [min_le_right (δa / 2) ((b - a) / 2)]
  have hb₁_dist : dist b₁ a < δa := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hb₁_gt)]
    dsimp [b₁]
    linarith [min_le_left (δa / 2) ((b - a) / 2)]
  have hb₁_slope : 0 < slope h a b₁ := by
    have hlt := hball_a hb₁_gt hb₁_dist
    rw [Real.dist_eq, abs_sub_lt_iff] at hlt
    linarith
  have hb₁_pos : 0 < h b₁ := by
    rw [slope_def_field, ha0, sub_zero] at hb₁_slope
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hb₁_gt)).mp hb₁_slope
  let S : Set ℝ := Icc b₁ b ∩ h ⁻¹' {0}
  have hS_closed : IsClosed S :=
    (hcont.mono (show Icc b₁ b ⊆ Ici 0 from
      fun _ hx ↦ mem_Ici.mpr (ha.le.trans (hb₁_gt.le.trans hx.1)))).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
  have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed inter_subset_left
  have hb_mem : b ∈ S := ⟨⟨hb₁_lt.le, le_rfl⟩, hb0⟩
  let s : ℝ := sInf S
  have hs_mem : s ∈ S := hS_comp.sInf_mem ⟨b, hb_mem⟩
  have hs_zero : h s = 0 := hs_mem.2
  have hb₁_lt_s : b₁ < s := lt_of_le_of_ne hs_mem.1.1 fun heq ↦ by
    rw [← heq] at hs_zero
    linarith
  have hs_pos : 0 < s := ha.trans (hb₁_gt.trans hb₁_lt_s)
  have hpos_left : ∀ x ∈ Ioo b₁ s, 0 < h x := fun x hx ↦ by
    by_contra hx_le
    push Not at hx_le
    have hx_ne : h x ≠ 0 := fun hx0 ↦
      (csInf_le (bddBelow_Icc.mono inter_subset_left)
        ⟨⟨hx.1.le, hx.2.le.trans hs_mem.1.2⟩, hx0⟩).not_gt hx.2
    have hx_neg : h x < 0 := lt_of_le_of_ne hx_le hx_ne
    have hcont_sub : ContinuousOn h (Icc b₁ x) := hcont.mono fun y hy ↦
      ha.le.trans (hb₁_gt.le.trans hy.1)
    rcases intermediate_value_Icc' hx.1.le hcont_sub ⟨hx_neg.le, hb₁_pos.le⟩ with ⟨z, hz, hz0⟩
    have hz_mem : z ∈ S := ⟨⟨hz.1, hz.2.trans (hx.2.le.trans hs_mem.1.2)⟩, hz0⟩
    exact (csInf_le (bddBelow_Icc.mono inter_subset_left) hz_mem).not_gt (hz.2.trans_lt hx.2)
  obtain ⟨hs', hs'_pos, hds⟩ := hpos s hs_pos hs_zero
  have hsls : Tendsto (slope h s) (𝓝[<] s) (𝓝 hs') :=
    (hasDerivAt_iff_tendsto_slope.mp hds).mono_left (nhdsWithin_mono s fun _ hx ↦ ne_of_lt hx)
  rcases Metric.tendsto_nhdsWithin_nhds.mp hsls hs' hs'_pos with ⟨δs, hδs, hball_s⟩
  let x : ℝ := s - min (δs / 2) ((s - b₁) / 2)
  have hx_gt : b₁ < x := by
    dsimp [x]; linarith [min_le_right (δs / 2) ((s - b₁) / 2)]
  have hx_lt : x < s := by
    dsimp [x]; linarith [lt_min (half_pos hδs) (half_pos (sub_pos.mpr hb₁_lt_s))]
  have hx_dist : dist x s < δs := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx_lt)]
    dsimp [x]
    linarith [min_le_left (δs / 2) ((s - b₁) / 2)]
  have hx_slope : 0 < slope h s x := by
    have hlt := hball_s hx_lt hx_dist
    rw [Real.dist_eq, abs_sub_lt_iff] at hlt
    linarith
  rw [slope_def_field, hs_zero, sub_zero] at hx_slope
  have hx_neg : h x < 0 := by
    by_contra hx_nonneg
    push Not at hx_nonneg
    exact absurd hx_slope (not_lt.mpr (div_nonpos_of_nonneg_of_nonpos hx_nonneg
      (sub_neg.mpr hx_lt).le))
  linarith [hpos_left x ⟨hx_gt, hx_lt⟩]

/-- **Figure 2 unique critical minimum profile** (`arXiv:2402.14267v2`, Figure 2 `DBE.eps` at
`drafta.tex:598`): for any `C³` scalar potential `ψ` on `Ioi 0` with `ψ''' > 0`, `ΔD*(t) =
D_ψ(T_q ‖ T⁺(t)) - D_ψ(T_q ‖ T⁻(t))` admits a unique critical equal-speed time `t_* > 0`,
strictly decreases on `[0, t_*]`, strictly increases on `[t_*, ∞)`, and attains its unique
global minimum `< 0` on `[0, ∞)` at `t_*`. -/
theorem isobaric_cooling_crit_min_of_thirdDeriv_pos {ψ : ℝ → ℝ} {Tq lam T₀minus T₀plus : ℝ}
    (hTq : 0 < Tq) (hlam : 0 < lam)
    (hT₀minus_pos : 0 < T₀minus) (hT₀minus_lt : T₀minus < Tq) (hT₀plus_gt : Tq < T₀plus)
    (hψ : ContDiffOn ℝ 3 ψ (Ioi 0))
    (hψ3 : ∀ τ : ℝ, 0 < τ → 0 < deriv (deriv (deriv ψ)) τ)
    (h_init : bregmanDivergence ψ Tq T₀plus = bregmanDivergence ψ Tq T₀minus) :
    let Tplus := isobaricTemp Tq T₀plus lam
    let Tminus := isobaricTemp Tq T₀minus lam
    let ΔD : ℝ → ℝ := fun t ↦
      bregmanDivergence ψ Tq (Tplus t) - bregmanDivergence ψ Tq (Tminus t)
    (∃! tstar : ℝ, 0 < tstar ∧
      hessMetric ψ (Tplus tstar) (deriv Tplus tstar) (deriv Tplus tstar) =
        hessMetric ψ (Tminus tstar) (deriv Tminus tstar) (deriv Tminus tstar)) ∧
    ∀ tstar : ℝ, 0 < tstar →
      hessMetric ψ (Tplus tstar) (deriv Tplus tstar) (deriv Tplus tstar) =
        hessMetric ψ (Tminus tstar) (deriv Tminus tstar) (deriv Tminus tstar) →
      StrictAntiOn ΔD (Icc 0 tstar) ∧ StrictMonoOn ΔD (Ici tstar) ∧
        ΔD tstar < 0 ∧ (∀ t ≥ 0, ΔD tstar ≤ ΔD t) ∧
        (∀ t ≥ 0, t ≠ tstar → ΔD tstar < ΔD t) := by
  intro Tplus Tminus ΔD
  have hTp_pos : ∀ t : ℝ, 0 < Tplus t := fun t ↦ hTq.trans (isobaricTemp_gt hT₀plus_gt)
  have hTm_pos : ∀ t ≥ 0, 0 < Tminus t := fun _ ht ↦ isobaricTemp_pos hTq hT₀minus_pos hlam.le ht
  have hfast := isobaric_cooling_faster_of_thirdDeriv_pos hTq hlam hT₀minus_pos hT₀minus_lt
    hT₀plus_gt hψ hψ3 h_init
  let h : ℝ → ℝ := fun t ↦ -(1 / lam) *
    (hessMetric ψ (Tplus t) (deriv Tplus t) (deriv Tplus t) -
      hessMetric ψ (Tminus t) (deriv Tminus t) (deriv Tminus t))
  have hΔD_deriv : ∀ t ≥ 0, HasDerivAt ΔD (h t) t := fun t ht ↦ by
    have hp := hasDerivAt_bregmanDivergence_dual_along_flow
      ((hψ.contDiffAt (Ioi_mem_nhds (hTp_pos t))).of_le (by norm_num))
      (hasDerivAt_isobaricTemp Tq T₀plus lam t) hlam.ne'
    have hm := hasDerivAt_bregmanDivergence_dual_along_flow
      ((hψ.contDiffAt (Ioi_mem_nhds (hTm_pos t ht))).of_le (by norm_num))
      (hasDerivAt_isobaricTemp Tq T₀minus lam t) hlam.ne'
    exact (hp.sub hm).congr_deriv (by dsimp [h]; ring)
  have hcont_ΔD : ContinuousOn ΔD (Ici 0) := fun t ht ↦
    (hΔD_deriv t (mem_Ici.mp ht)).continuousAt.continuousWithinAt
  have h_eq : ∀ t : ℝ, h t = -(1 / lam) *
      (deriv (deriv ψ) (Tplus t) * (-lam * (Tplus t - Tq)) ^ 2 -
        deriv (deriv ψ) (Tminus t) * (-lam * (Tminus t - Tq)) ^ 2) := fun t ↦ by
    dsimp [h]
    rw [hessMetric_real, hessMetric_real, (hasDerivAt_isobaricTemp Tq T₀plus lam t).deriv,
      (hasDerivAt_isobaricTemp Tq T₀minus lam t).deriv]
    ring
  have hcont_T : ∀ T₀, Continuous (isobaricTemp Tq T₀ lam) := fun T₀ ↦
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_isobaricTemp Tq T₀ lam t).continuousAt
  have hcont_h : ContinuousOn h (Ici 0) := fun t ht ↦ by
    have hp_c : ContinuousAt (fun r ↦ deriv (deriv ψ) (Tplus r)) t :=
      (differentiableAt_secondDeriv
        (hψ.contDiffAt (Ioi_mem_nhds (hTp_pos t)))).continuousAt.comp_of_eq
        (hcont_T T₀plus).continuousAt rfl
    have hm_c : ContinuousAt (fun r ↦ deriv (deriv ψ) (Tminus r)) t :=
      (differentiableAt_secondDeriv
        (hψ.contDiffAt (Ioi_mem_nhds (hTm_pos t (mem_Ici.mp ht))))).continuousAt.comp_of_eq
        (hcont_T T₀minus).continuousAt rfl
    have hca : ContinuousAt (fun r ↦ -(1 / lam) *
        (deriv (deriv ψ) (Tplus r) * (-lam * (Tplus r - Tq)) ^ 2 -
          deriv (deriv ψ) (Tminus r) * (-lam * (Tminus r - Tq)) ^ 2)) t :=
      continuousAt_const.mul
        ((hp_c.mul (((continuousAt_const.mul ((hcont_T T₀plus).continuousAt.sub
          continuousAt_const)).pow 2))).sub
        (hm_c.mul (((continuousAt_const.mul ((hcont_T T₀minus).continuousAt.sub
          continuousAt_const)).pow 2))))
    exact (hca.congr (Eventually.of_forall fun r ↦ (h_eq r).symm)).continuousWithinAt
  have hpos_zero : ∀ t > 0, h t = 0 → ∃ h' > 0, HasDerivAt h h' t := fun t ht hz ↦ by
    have hs_eq : hessMetric ψ (Tplus t) (deriv Tplus t) (deriv Tplus t) =
        hessMetric ψ (Tminus t) (deriv Tminus t) (deriv Tminus t) := by
      have hmul : (1 / lam) * (hessMetric ψ (Tplus t) (deriv Tplus t) (deriv Tplus t) -
          hessMetric ψ (Tminus t) (deriv Tminus t) (deriv Tminus t)) = 0 := by
        dsimp [h] at hz; linarith
      rcases mul_eq_zero.mp hmul with h1 | h2
      · exact absurd h1 (one_div_ne_zero hlam.ne')
      · linarith
    have hev_deriv : deriv ΔD =ᶠ[𝓝 t] h := by
      filter_upwards [Ioi_mem_nhds ht] with r hr
      exact (hΔD_deriv r hr.le).deriv
    have hev_sub : deriv ΔD =ᶠ[𝓝 t]
        fun r ↦ deriv (fun u ↦ bregmanDivergence ψ Tq (Tplus u)) r -
          deriv (fun u ↦ bregmanDivergence ψ Tq (Tminus u)) r := by
      filter_upwards [Ioi_mem_nhds ht] with r hr
      have hp := (hasDerivAt_bregmanDivergence_dual_along_flow
        ((hψ.contDiffAt (Ioi_mem_nhds (hTp_pos r))).of_le (by norm_num))
        (hasDerivAt_isobaricTemp Tq T₀plus lam r) hlam.ne').differentiableAt
      have hm := (hasDerivAt_bregmanDivergence_dual_along_flow
        ((hψ.contDiffAt (Ioi_mem_nhds (hTm_pos r hr.le))).of_le (by norm_num))
        (hasDerivAt_isobaricTemp Tq T₀minus lam r) hlam.ne').differentiableAt
      exact deriv_sub hp hm
    have h2p := secondDeriv_bregmanDivergence_dual_along_flow (Ioi_mem_nhds ht)
      (hψ.contDiffAt (Ioi_mem_nhds (hTp_pos t)))
      (fun r _ ↦ hasDerivAt_isobaricTemp Tq T₀plus lam r) hlam.ne'
    have h2m := secondDeriv_bregmanDivergence_dual_along_flow (Ioi_mem_nhds ht)
      (hψ.contDiffAt (Ioi_mem_nhds (hTm_pos t ht.le)))
      (fun r _ ↦ hasDerivAt_isobaricTemp Tq T₀minus lam r) hlam.ne'
    have hd_h : HasDerivAt h
        ((amariChentsovDual ψ (Tplus t) (deriv Tplus t) (deriv Tplus t) (deriv Tplus t) -
          amariChentsovDual ψ (Tminus t) (deriv Tminus t) (deriv Tminus t) (deriv Tminus t)) /
          lam) t := by
      refine (((h2p.sub h2m).congr_of_eventuallyEq hev_sub).congr_of_eventuallyEq
        hev_deriv.symm).congr_deriv ?_
      rw [hs_eq]
      ring
    have hsign := hfast.1 t ht
    exact ⟨_, div_pos (by linarith [hsign.1, hsign.2]) hlam, hd_h⟩
  have htend : Tendsto ΔD atTop (𝓝 0) := by
    have hψ_c1 : ContDiffAt ℝ 1 ψ Tq := (hψ.contDiffAt (Ioi_mem_nhds hTq)).of_le (by norm_num)
    have h1 := tendsto_bregmanDivergence_right_of_tendsto hψ_c1
      (tendsto_isobaricTemp_atTop (T₀ := T₀plus) hlam)
    have h2 := tendsto_bregmanDivergence_right_of_tendsto hψ_c1
      (tendsto_isobaricTemp_atTop (T₀ := T₀minus) hlam)
    simpa only [sub_self] using h1.sub h2
  have hΔD0 : ΔD 0 = 0 := by
    dsimp [ΔD, Tplus, Tminus]
    rw [isobaricTemp_zero, isobaricTemp_zero, h_init, sub_self]
  have hΔD1 : ΔD 1 < 0 := sub_neg.mpr (hfast.2 1 one_pos)
  have hev_M : ∀ᶠ t in atTop, ΔD 1 < ΔD t := htend.eventually (lt_mem_nhds hΔD1)
  rcases (atTop_basis.eventually_iff).mp hev_M with ⟨N, _, hN⟩
  let M : ℝ := max N 2
  have h1_lt_M : (1 : ℝ) < M := lt_of_lt_of_le (by norm_num) (le_max_right N 2)
  have hΔDM : ΔD 1 < ΔD M := hN (mem_Ici.mpr (le_max_left N 2))
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨1, by norm_num, h1_lt_M.le⟩ (hcont_ΔD.mono Icc_subset_Ici_self)
  have ht₀_le1 : ΔD t₀ ≤ ΔD 1 := ht₀_min ⟨by norm_num, h1_lt_M.le⟩
  have ht₀_pos : 0 < t₀ := by
    rcases eq_or_lt_of_le ht₀_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  have ht₀_lt_M : t₀ < M := by
    rcases eq_or_lt_of_le ht₀_mem.2 with rfl | hlt
    · linarith
    · exact hlt
  have ht₀_deriv : deriv ΔD t₀ = 0 :=
    (ht₀_min.isLocalMin (Icc_mem_nhds ht₀_pos ht₀_lt_M)).deriv_eq_zero
  have ht₀_h : h t₀ = 0 := by rw [← (hΔD_deriv t₀ ht₀_pos.le).deriv, ht₀_deriv]
  have hs_iff : ∀ t : ℝ,
      hessMetric ψ (Tplus t) (deriv Tplus t) (deriv Tplus t) =
        hessMetric ψ (Tminus t) (deriv Tminus t) (deriv Tminus t) ↔ h t = 0 := fun t ↦ by
    dsimp [h]
    constructor
    · intro heq; rw [heq, sub_self, mul_zero]
    · intro hz
      rcases mul_eq_zero.mp hz with h1 | h2
      · exact absurd h1 (neg_ne_zero.mpr (one_div_ne_zero hlam.ne'))
      · exact sub_eq_zero.mp h2
  have huniq : ∃! tstar : ℝ, 0 < tstar ∧
      hessMetric ψ (Tplus tstar) (deriv Tplus tstar) (deriv Tplus tstar) =
        hessMetric ψ (Tminus tstar) (deriv Tminus tstar) (deriv Tminus tstar) := by
    refine ⟨t₀, ⟨ht₀_pos, (hs_iff t₀).mpr ht₀_h⟩, fun t ⟨ht_pos, ht_eq⟩ ↦ ?_⟩
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · exact False.elim
        (no_two_zeros_of_pos_deriv_at_zero hcont_h hpos_zero ht_pos hlt ((hs_iff t).mp ht_eq) ht₀_h)
    · rfl
    · exact False.elim (no_two_zeros_of_pos_deriv_at_zero hcont_h hpos_zero ht₀_pos hgt
        ht₀_h ((hs_iff t).mp ht_eq))
  refine ⟨huniq, fun tstar htstar_pos htstar_eq ↦ ?_⟩
  have htstar_h : h tstar = 0 := (hs_iff tstar).mp htstar_eq
  have hno_zero : ∀ t > 0, h t = 0 → t = tstar := fun t ht hz ↦
    huniq.unique ⟨ht, (hs_iff t).mpr hz⟩ ⟨htstar_pos, htstar_eq⟩
  obtain ⟨h', h'_pos, hd_star⟩ := hpos_zero tstar htstar_pos htstar_h
  have hsl_star_lt : Tendsto (slope h tstar) (𝓝[<] tstar) (𝓝 h') :=
    (hasDerivAt_iff_tendsto_slope.mp hd_star).mono_left
      (nhdsWithin_mono tstar fun _ hx ↦ ne_of_lt hx)
  rcases Metric.tendsto_nhdsWithin_nhds.mp hsl_star_lt h' h'_pos with ⟨δ₁, hδ₁, hball₁⟩
  let x₁ : ℝ := tstar - min (δ₁ / 2) (tstar / 2)
  have hx₁_pos : 0 < x₁ := by dsimp [x₁]; linarith [min_le_right (δ₁ / 2) (tstar / 2)]
  have hx₁_lt : x₁ < tstar := by
    dsimp [x₁]; linarith [lt_min (half_pos hδ₁) (half_pos htstar_pos)]
  have hx₁_dist : dist x₁ tstar < δ₁ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx₁_lt)]
    dsimp [x₁]; linarith [min_le_left (δ₁ / 2) (tstar / 2)]
  have hx₁_neg : h x₁ < 0 := by
    have hlt := hball₁ hx₁_lt hx₁_dist
    rw [Real.dist_eq, abs_sub_lt_iff] at hlt
    have hslp : 0 < slope h tstar x₁ := by linarith
    rw [slope_def_field, htstar_h, sub_zero] at hslp
    by_contra hx_nonneg
    push Not at hx_nonneg
    exact absurd hslp (not_lt.mpr (div_nonpos_of_nonneg_of_nonpos hx_nonneg
      (sub_neg.mpr hx₁_lt).le))
  have hsl_star_gt : Tendsto (slope h tstar) (𝓝[>] tstar) (𝓝 h') :=
    (hasDerivAt_iff_tendsto_slope.mp hd_star).mono_left
      (nhdsWithin_mono tstar fun _ hx ↦ ne_of_gt hx)
  rcases Metric.tendsto_nhdsWithin_nhds.mp hsl_star_gt h' h'_pos with ⟨δ₂, hδ₂, hball₂⟩
  let x₂ : ℝ := tstar + δ₂ / 2
  have hx₂_gt : tstar < x₂ := by dsimp [x₂]; linarith
  have hx₂_dist : dist x₂ tstar < δ₂ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx₂_gt)]
    dsimp [x₂]; linarith
  have hx₂_pos : 0 < h x₂ := by
    have hlt := hball₂ hx₂_gt hx₂_dist
    rw [Real.dist_eq, abs_sub_lt_iff] at hlt
    have hslp : 0 < slope h tstar x₂ := by linarith
    rw [slope_def_field, htstar_h, sub_zero] at hslp
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hx₂_gt)).mp hslp
  have hneg_left : ∀ t ∈ Ioo 0 tstar, h t < 0 := fun t ht ↦ by
    by_contra ht_ge
    push Not at ht_ge
    rcases le_total t x₁ with hle | hge
    · rcases intermediate_value_Icc' hle (hcont_h.mono fun y hy ↦ ht.1.le.trans hy.1)
          ⟨hx₁_neg.le, ht_ge⟩ with ⟨z, hz, hz0⟩
      have hz_eq := hno_zero z (ht.1.trans_le hz.1) hz0
      linarith [hz.2.trans_lt hx₁_lt]
    · rcases intermediate_value_Icc hge (hcont_h.mono fun y hy ↦ hx₁_pos.le.trans hy.1)
          ⟨hx₁_neg.le, ht_ge⟩ with ⟨z, hz, hz0⟩
      have hz_eq := hno_zero z (hx₁_pos.trans_le hz.1) hz0
      linarith [hz.2.trans_lt ht.2]
  have hpos_right : ∀ t ∈ Ioi tstar, 0 < h t := fun t ht ↦ by
    rcases le_total t x₂ with hle | hge
    · by_contra ht_le
      push Not at ht_le
      rcases intermediate_value_Icc hle (hcont_h.mono fun y hy ↦
          (htstar_pos.trans (mem_Ioi.mp ht)).le.trans hy.1) ⟨ht_le, hx₂_pos.le⟩ with ⟨z, hz, hz0⟩
      have hz_eq := hno_zero z ((htstar_pos.trans (mem_Ioi.mp ht)).trans_le hz.1) hz0
      linarith [hz.1, mem_Ioi.mp ht]
    · by_contra ht_le
      push Not at ht_le
      rcases intermediate_value_Icc' hge
          (hcont_h.mono fun y hy ↦ mem_Ici.mpr ((htstar_pos.trans hx₂_gt).le.trans hy.1))
          ⟨ht_le, hx₂_pos.le⟩ with ⟨z, hz, hz0⟩
      have hz_eq := hno_zero z ((htstar_pos.trans hx₂_gt).trans_le hz.1) hz0
      linarith [hz.1, hx₂_gt]
  have hanti : StrictAntiOn ΔD (Icc 0 tstar) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 tstar)
      (hcont_ΔD.mono Icc_subset_Ici_self)
      (fun t ht ↦ (hΔD_deriv t (interior_subset ht).1).hasDerivWithinAt)
      (fun t ht ↦ by rw [interior_Icc] at ht; exact hneg_left t ht)
  have hmono_D : StrictMonoOn ΔD (Ici tstar) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici tstar)
      (hcont_ΔD.mono (Ici_subset_Ici.mpr htstar_pos.le))
      (fun t ht ↦
        (hΔD_deriv t (htstar_pos.le.trans (mem_Ici.mp (interior_subset ht)))).hasDerivWithinAt)
      (fun t ht ↦ by rw [interior_Ici] at ht; exact hpos_right t ht)
  have hmin_le : ∀ t ≥ 0, ΔD tstar ≤ ΔD t := fun t ht ↦ by
    rcases le_total t tstar with hle | hge
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact (hanti ⟨ht, hlt.le⟩ ⟨htstar_pos.le, le_rfl⟩ hlt).le
    · rcases eq_or_lt_of_le hge with rfl | hgt
      · exact le_rfl
      · exact (hmono_D (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt).le
  have hmin_lt : ∀ t ≥ 0, t ≠ tstar → ΔD tstar < ΔD t := fun t ht hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hanti ⟨ht, hlt.le⟩ ⟨htstar_pos.le, le_rfl⟩ hlt
    · exact hmono_D (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt
  exact ⟨hanti, hmono_D, sub_neg.mpr (hfast.2 tstar htstar_pos), hmin_le, hmin_lt⟩

/-- Existence of an equidistant initial state `T₀⁺ > T_q` from `0 < T₀⁻ < T_q` whenever
`ψ` is strictly convex (`ψ'' > 0`) on `Ioi 0` and `T ↦ D_ψ(T_q ‖ T)` tends to `+∞`. -/
theorem isobaric_equidistant_exists_of_tendsto_atTop {ψ : ℝ → ℝ} {Tq T₀minus : ℝ}
    (hTq : 0 < Tq) (hT₀minus_pos : 0 < T₀minus) (hT₀minus_lt : T₀minus < Tq)
    (hψ : ContDiffOn ℝ 3 ψ (Ioi 0))
    (hψ2 : ∀ τ : ℝ, 0 < τ → 0 < deriv (deriv ψ) τ)
    (htend : Tendsto (fun T ↦ bregmanDivergence ψ Tq T) atTop atTop) :
    ∃ T₀plus : ℝ, Tq < T₀plus ∧
      bregmanDivergence ψ Tq T₀plus = bregmanDivergence ψ Tq T₀minus := by
  let D : ℝ → ℝ := fun T ↦ bregmanDivergence ψ Tq T
  have hstrict := strictConvexOn_of_deriv2_pos' (convex_Ioi 0) hψ.continuousOn hψ2
  have hdiff_Tm := (hψ.contDiffAt (Ioi_mem_nhds hT₀minus_pos)).differentiableAt (by norm_num)
  have hD_pos : 0 < D T₀minus :=
    bregmanDivergence_pos_of_ne hstrict hTq hT₀minus_pos hT₀minus_lt.ne' hdiff_Tm
  rcases (atTop_basis.eventually_iff).mp (htend.eventually_ge_atTop (D T₀minus + 1)) with
    ⟨M₀, _, hM₀⟩
  let M : ℝ := max M₀ (Tq + 1)
  have hTq_lt_M : Tq < M := lt_of_lt_of_le (by linarith) (le_max_right M₀ (Tq + 1))
  have hDM : D T₀minus + 1 ≤ D M := hM₀ (le_max_left _ _)
  have hD_cont : ContinuousOn D (Icc Tq M) := fun T hT ↦ by
    have hψT : ContDiffAt ℝ 3 ψ T := hψ.contDiffAt (Ioi_mem_nhds (hTq.trans_le hT.1))
    have hfd : ContinuousAt (deriv ψ) T := by
      have hfd0 : ContinuousAt (fun τ ↦ fderiv ℝ ψ τ 1) T :=
        (hψT.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
      exact hfd0.congr (Eventually.of_forall fun τ ↦ by simp [fderiv_eq_smul_deriv])
    have heq : D = fun τ ↦ ψ Tq - ψ τ - deriv ψ τ * (Tq - τ) := funext fun τ ↦ by
      dsimp [D]
      rw [bregmanDivergence_real]
    rw [heq]
    exact ((continuousAt_const.sub hψT.continuousAt).sub
      (hfd.mul (continuousAt_const.sub continuousAt_id))).continuousWithinAt
  have hDTq : D Tq = 0 := bregmanDivergence_self ψ Tq
  rcases intermediate_value_Icc hTq_lt_M.le hD_cont
    (by rw [hDTq]; exact ⟨hD_pos.le, by linarith⟩) with ⟨T₀plus, hT₀p_mem, hT₀p_eq⟩
  exact ⟨T₀plus, lt_of_le_of_ne hT₀p_mem.1 (by rintro rfl; linarith), hT₀p_eq⟩

/-- **Proposition 2** (`arXiv:2402.14267v2`, Section 6 `\label{sec:QG}`, lines 596–604):
At constant `μ < 0`, ideal Bose–Einstein and Fermi–Dirac gases cool down strictly faster than they
warm up when relaxing from thermodynamically equidistant states `0 < T₀⁻ < T_q < T₀⁺`. -/
theorem quantumGas_cooling_faster_than_warming (st : QuantumStat)
    {κ a kB Tq μ lam T₀minus T₀plus : ℝ}
    (hκ : 0 < κ) (ha : 1 / 2 ≤ a) (hkB : 0 < kB) (hTq : 0 < Tq) (hμ : μ < 0) (hlam : 0 < lam)
    (hT₀minus_pos : 0 < T₀minus) (hT₀minus_lt : T₀minus < Tq) (hT₀plus_gt : Tq < T₀plus)
    (h_init : bregmanDivergence (fun τ ↦ quantumGasPsi st κ a kB τ μ) Tq T₀plus =
      bregmanDivergence (fun τ ↦ quantumGasPsi st κ a kB τ μ) Tq T₀minus) :
    let ψ : ℝ → ℝ := fun τ ↦ quantumGasPsi st κ a kB τ μ
    let Tplus := isobaricTemp Tq T₀plus lam
    let Tminus := isobaricTemp Tq T₀minus lam
    (∀ t > 0,
      amariChentsovDual ψ (Tminus t) (deriv Tminus t) (deriv Tminus t) (deriv Tminus t) < 0 ∧
      0 < amariChentsovDual ψ (Tplus t) (deriv Tplus t) (deriv Tplus t) (deriv Tplus t)) ∧
    ∀ t > 0, bregmanDivergence ψ Tq (Tplus t) < bregmanDivergence ψ Tq (Tminus t) :=
  isobaric_cooling_faster_of_thirdDeriv_pos hTq hlam hT₀minus_pos hT₀minus_lt hT₀plus_gt
    (contDiffOn_quantumGasPsi 3 st κ a kB μ hkB hμ)
    (fun τ hτ ↦ by
      have hneg := quantumGasC111_neg st hκ ha hkB hτ hμ
      rw [quantumGasC111_eq_neg_thirdDeriv st κ a kB τ μ hkB hτ hμ] at hneg
      linarith)
    h_init

/-- **Figure 2 temperature-asymmetry profile for quantum ideal gases**
(`arXiv:2402.14267v2`, Figure 2 `DBE.eps` at `drafta.tex:598`): an equidistant warmer state
`T₀⁺ > T_q` lies strictly closer in temperature to `T_q` than `0 < T₀⁻ < T_q`. -/
theorem quantumGas_equidistant_closer_hot (st : QuantumStat)
    {κ a kB Tq μ T₀minus T₀plus : ℝ}
    (hκ : 0 < κ) (ha : 1 / 2 ≤ a) (hkB : 0 < kB) (hTq : 0 < Tq) (hμ : μ < 0)
    (hT₀minus_pos : 0 < T₀minus) (hT₀minus_lt : T₀minus < Tq) (hT₀plus_gt : Tq < T₀plus)
    (h_init : bregmanDivergence (fun τ ↦ quantumGasPsi st κ a kB τ μ) Tq T₀plus =
      bregmanDivergence (fun τ ↦ quantumGasPsi st κ a kB τ μ) Tq T₀minus) :
    T₀plus - Tq < Tq - T₀minus :=
  isobaric_equidistant_closer_hot_of_thirdDeriv_pos hTq hT₀minus_pos hT₀minus_lt hT₀plus_gt
    (contDiffOn_quantumGasPsi 3 st κ a kB μ hkB hμ)
    (fun τ hτ ↦ secondDeriv_quantumGasPsi_pos st hκ ha hkB hτ hμ)
    (fun τ hτ ↦ by
      have hneg := quantumGasC111_neg st hκ ha hkB hτ hμ
      rw [quantumGasC111_eq_neg_thirdDeriv st κ a kB τ μ hkB hτ hμ] at hneg
      linarith)
    h_init

/-- **Figure 2 critical minimum profile for quantum ideal gases**
(`arXiv:2402.14267v2`, Figure 2 `DBE.eps` at `drafta.tex:598`): `ΔD*(t) = D_ψ(T_q ‖ T⁺(t)) -
D_ψ(T_q ‖ T⁻(t))` attains a unique global strict minimum `< 0` at the unique equal-speed
time `t_* > 0`, strictly decreasing on `[0, t_*]` and strictly increasing on `[t_*, ∞)`. -/
theorem quantumGas_cooling_crit_min (st : QuantumStat)
    {κ a kB Tq μ lam T₀minus T₀plus : ℝ}
    (hκ : 0 < κ) (ha : 1 / 2 ≤ a) (hkB : 0 < kB) (hTq : 0 < Tq) (hμ : μ < 0) (hlam : 0 < lam)
    (hT₀minus_pos : 0 < T₀minus) (hT₀minus_lt : T₀minus < Tq) (hT₀plus_gt : Tq < T₀plus)
    (h_init : bregmanDivergence (fun τ ↦ quantumGasPsi st κ a kB τ μ) Tq T₀plus =
      bregmanDivergence (fun τ ↦ quantumGasPsi st κ a kB τ μ) Tq T₀minus) :
    let ψ : ℝ → ℝ := fun τ ↦ quantumGasPsi st κ a kB τ μ
    let Tplus := isobaricTemp Tq T₀plus lam
    let Tminus := isobaricTemp Tq T₀minus lam
    let ΔD : ℝ → ℝ := fun t ↦
      bregmanDivergence ψ Tq (Tplus t) - bregmanDivergence ψ Tq (Tminus t)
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
    (contDiffOn_quantumGasPsi 3 st κ a kB μ hkB hμ)
    (fun τ hτ ↦ by
      have hneg := quantumGasC111_neg st hκ ha hkB hτ hμ
      rw [quantumGasC111_eq_neg_thirdDeriv st κ a kB τ μ hkB hτ hμ] at hneg
      linarith)
    h_init

/-- **Existence of thermodynamically equidistant states for quantum ideal gases**:
since `lim_{T→0⁺} D_ψ(T_q ‖ T) = ψ(T_q)` is finite while `lim_{T→+∞} D_ψ(T_q ‖ T) = +∞`,
any `0 < T₀⁻ < T_q` admits a counterpart `T₀⁺ > T_q` with `D_ψ(T_q ‖ T₀⁺) = D_ψ(T_q ‖ T₀⁻)`. -/
theorem quantumGas_equidistant_exists (st : QuantumStat) {κ a kB Tq μ T₀minus : ℝ}
    (hκ : 0 < κ) (ha : 1 / 2 ≤ a) (hkB : 0 < kB) (hTq : 0 < Tq) (hμ : μ < 0)
    (hT₀minus_pos : 0 < T₀minus) (hT₀minus_lt : T₀minus < Tq) :
    ∃ T₀plus : ℝ, Tq < T₀plus ∧
      bregmanDivergence (fun τ ↦ quantumGasPsi st κ a kB τ μ) Tq T₀plus =
        bregmanDivergence (fun τ ↦ quantumGasPsi st κ a kB τ μ) Tq T₀minus := by
  let ψ : ℝ → ℝ := fun τ ↦ quantumGasPsi st κ a kB τ μ
  have hΓ : 0 < Real.Gamma (a + 1) := Real.Gamma_pos_of_pos (by linarith)
  let C₀ : ℝ := κ * Real.Gamma (a + 1) * kB ^ (a + 2) * (Real.exp (-1) / 8)
  have hC₀ : 0 < C₀ := by positivity
  let T₀ : ℝ := max (2 * (a + 2) * Tq) (-μ / kB)
  have hT₀_gt : Tq < T₀ := lt_of_lt_of_le (by nlinarith) (le_max_left _ _)
  have hD_lower : ∀ T : ℝ, T₀ ≤ T →
      ψ Tq + C₀ * T ^ (a + 2) ≤ bregmanDivergence ψ Tq T := fun T hT_ge ↦ by
    have hT_pos : 0 < T := (hTq.trans hT₀_gt).trans_le hT_ge
    have hT_2 : 2 * (a + 2) * Tq ≤ T := (le_max_left _ _).trans hT_ge
    have hT_mu : -μ / kB ≤ T := (le_max_right _ _).trans hT_ge
    have hD_eq : bregmanDivergence ψ Tq T =
        ψ Tq + (-ψ T + (T - Tq) * qgPsi1 st κ a kB μ T) := by
      rw [bregmanDivergence_real, (hasDerivAt_quantumGasPsi_T st κ a kB μ hkB hT_pos hμ).deriv]
      ring
    have hψ_eq : ψ T = -st.sign * κ * Real.Gamma (a + 1) * kB ^ (a + 2) *
        T ^ (a + 2) * qgPoly st (a + 2) kB μ T := by
      dsimp [ψ, qgPoly]
      rw [quantumGasPsi_def, Real.mul_rpow hkB.le hT_pos.le]
      ring
    have hk2 : kB ^ (a + 2) = kB ^ (a + 1) * kB := by
      rw [← Real.rpow_add_one hkB.ne' (a + 1)]
      ring_nf
    have hT2 : T ^ (a + 2) = T ^ (a + 1) * T := by
      rw [← Real.rpow_add_one hT_pos.ne' (a + 1)]
      ring_nf
    have hsplit : -ψ T + (T - Tq) * qgPsi1 st κ a kB μ T =
        κ * Real.Gamma (a + 1) * kB ^ (a + 1) *
          (((a + 1) * T - (a + 2) * Tq) * kB * T ^ (a + 1) *
              (-st.sign * qgPoly st (a + 2) kB μ T) +
            (-μ) * (T - Tq) * T ^ a * (-st.sign * qgPoly st (a + 1) kB μ T)) := by
      rw [hψ_eq, hk2, hT2]
      dsimp [qgPsi1]
      ring
    have hξ_ge : Real.exp (-1) ≤ Real.exp (μ / (kB * T)) := by
      rw [Real.exp_le_exp, le_div_iff₀ (mul_pos hkB hT_pos)]
      have : -μ ≤ T * kB := (div_le_iff₀ hkB).mp hT_mu
      linarith
    have hL2_ge : Real.exp (-1) / 4 ≤ -st.sign * qgPoly st (a + 2) kB μ T :=
      (div_le_div_of_nonneg_right hξ_ge (by norm_num)).trans
        (quarter_le_neg_sign_mul_polylog st (by linarith) (Real.exp_pos _)
          (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos hμ (mul_pos hkB hT_pos))))
    have hL1_pos := neg_sign_mul_qgPoly_pos st (b := a + 1) (by linarith) hkB hT_pos hμ
    have hlin : T / 2 ≤ (a + 1) * T - (a + 2) * Tq := by nlinarith
    have hterm2 : 0 ≤ (-μ) * (T - Tq) * T ^ a * (-st.sign * qgPoly st (a + 1) kB μ T) := by
      have : 0 < T - Tq := by linarith [hTq.trans hT₀_gt]
      have : 0 < -μ := neg_pos.mpr hμ
      positivity
    have hterm1 : (T / 2) * kB * T ^ (a + 1) * (Real.exp (-1) / 4) ≤
        ((a + 1) * T - (a + 2) * Tq) * kB * T ^ (a + 1) *
          (-st.sign * qgPoly st (a + 2) kB μ T) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlin hkB.le)
        (by positivity)) hL2_ge (by positivity)
        (mul_nonneg (mul_nonneg (by linarith) hkB.le) (by positivity))
    have hC₀_eq : κ * Real.Gamma (a + 1) * kB ^ (a + 1) *
        ((T / 2) * kB * T ^ (a + 1) * (Real.exp (-1) / 4)) = C₀ * T ^ (a + 2) := by
      dsimp [C₀]
      rw [hk2, hT2]
      ring
    have hmul : κ * Real.Gamma (a + 1) * kB ^ (a + 1) *
          ((T / 2) * kB * T ^ (a + 1) * (Real.exp (-1) / 4)) ≤
        κ * Real.Gamma (a + 1) * kB ^ (a + 1) *
          (((a + 1) * T - (a + 2) * Tq) * kB * T ^ (a + 1) *
              (-st.sign * qgPoly st (a + 2) kB μ T) +
            (-μ) * (T - Tq) * T ^ a * (-st.sign * qgPoly st (a + 1) kB μ T)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [hD_eq, hsplit, hC₀_eq, hmul]
  have htend : Tendsto (fun T ↦ bregmanDivergence ψ Tq T) atTop atTop :=
    Filter.tendsto_atTop_mono' atTop (eventually_ge_atTop T₀ |>.mono fun _ h ↦ hD_lower _ h)
      (Filter.tendsto_atTop_add_const_left atTop (ψ Tq)
        ((tendsto_rpow_atTop (by linarith : 0 < a + 2)).const_mul_atTop hC₀))
  exact isobaric_equidistant_exists_of_tendsto_atTop hTq hT₀minus_pos hT₀minus_lt
    (contDiffOn_quantumGasPsi 3 st κ a kB μ hkB hμ)
    (fun τ hτ ↦ secondDeriv_quantumGasPsi_pos st hκ ha hkB hτ hμ) htend

/-- **Non-vacuity check** for Proposition 2 on Bose–Einstein and Fermi–Dirac gases
(`κ = 1, a = 1/2, k_B = 1, T_q = 1, μ = -1, λ = 1, T₀⁻ = 1/2`). -/
theorem quantumGas_cooling_faster_than_warming_nonvacuous (st : QuantumStat) :
    ∃ T₀minus T₀plus : ℝ, 0 < T₀minus ∧ T₀minus < 1 ∧ 1 < T₀plus ∧
      bregmanDivergence (fun τ ↦ quantumGasPsi st 1 (1 / 2) 1 τ (-1)) 1 T₀plus =
        bregmanDivergence (fun τ ↦ quantumGasPsi st 1 (1 / 2) 1 τ (-1)) 1 T₀minus ∧
      ∀ t > 0,
        bregmanDivergence (fun τ ↦ quantumGasPsi st 1 (1 / 2) 1 τ (-1)) 1
          (isobaricTemp 1 T₀plus 1 t) <
        bregmanDivergence (fun τ ↦ quantumGasPsi st 1 (1 / 2) 1 τ (-1)) 1
          (isobaricTemp 1 T₀minus 1 t) := by
  obtain ⟨T₀plus, hTp_gt, h_init⟩ := quantumGas_equidistant_exists st (κ := 1) (a := 1 / 2)
    (kB := 1) (Tq := 1) (μ := -1) (T₀minus := 1 / 2) one_pos le_rfl one_pos one_pos (by norm_num)
    (by norm_num) (by norm_num)
  exact ⟨1 / 2, T₀plus, by norm_num, by norm_num, hTp_gt, h_init,
    (quantumGas_cooling_faster_than_warming st (κ := 1) (a := 1 / 2) (kB := 1) (Tq := 1)
      (μ := -1) (lam := 1) (T₀minus := 1 / 2) (T₀plus := T₀plus)
      one_pos le_rfl one_pos one_pos (by norm_num) one_pos (by norm_num) (by norm_num) hTp_gt
      h_init).2⟩

end QuantumIdealGas

end Papers.arxiv_2402_14267
