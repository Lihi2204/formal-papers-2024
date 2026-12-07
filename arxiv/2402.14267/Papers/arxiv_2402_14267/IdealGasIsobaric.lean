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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Asymmetric Isobaric Relaxation of a Closed Ideal Gas

Formalizes Section 4, Section 5, and Appendix A of `arXiv:2402.14267v2` (`drafta.tex`):

- **Ideal gas thermodynamics** (Eqs. `(15)`–`(16)` & App. A): `idealGasU`, `idealGasV`,
  `idealGasS`, `idealGasS_eq_TV`, First Law checks (`idealGas_firstLaw_T`, `idealGas_firstLaw_P`),
  availability `idealGasAvail`, `idealGasEnergySV`, and Bregman identity
  `idealGas_bregman_eq_avail`.
- **Isobaric relaxation & Proposition 1** (Eqs. `(17)`, `(19)` & App. A): `isobaricTemp`,
  `idealGasDeltaAvail`, first/second derivatives (`hasDerivAt_idealGasDeltaAvail`,
  `hasDerivAt_deriv_idealGasDeltaAvail`), Amari–Chentsov tensor
  `amariChentsovDual_idealGasMassieuT`, Proposition 1 (`idealGas_warming_faster_than_cooling`),
  and monoatomic non-vacuity.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_14267

open Filter Set
open scoped Topology

section IdealGasThermodynamics

/-- Internal energy `U = c * N₀ * k_B * T` (`arXiv:2402.14267v2`, Eq. `(15a)`). -/
noncomputable def idealGasU (c N₀ kB T : ℝ) : ℝ := c * N₀ * kB * T

/-- Definitional unfolding of `idealGasU`. -/
theorem idealGasU_def (c N₀ kB T : ℝ) :
    idealGasU c N₀ kB T = c * N₀ * kB * T := by rw [idealGasU]

/-- Volume `V = N₀ * k_B * T / P` (`arXiv:2402.14267v2`, Eq. `(15b)`). -/
noncomputable def idealGasV (N₀ kB T P : ℝ) : ℝ := N₀ * kB * T / P

/-- Definitional unfolding of `idealGasV`. -/
theorem idealGasV_def (N₀ kB T P : ℝ) : idealGasV N₀ kB T P = N₀ * kB * T / P := by rw [idealGasV]

/-- Ideal gas entropy `S(T, P)` (`arXiv:2402.14267v2`, Eq. `(16)`). -/
noncomputable def idealGasS (c N₀ kB Tq Pq T P : ℝ) : ℝ :=
  N₀ * kB * ((c + 1) * Real.log (T / Tq) - Real.log (P / Pq))

/-- Definitional unfolding of `idealGasS`. -/
theorem idealGasS_def (c N₀ kB Tq Pq T P : ℝ) :
    idealGasS c N₀ kB Tq Pq T P =
      N₀ * kB * ((c + 1) * Real.log (T / Tq) - Real.log (P / Pq)) := by rw [idealGasS]

/-- Ideal gas entropy vanishes at `(T_q, P_q)`. -/
@[simp, grind =]
theorem idealGasS_self (c N₀ kB Tq Pq : ℝ) : idealGasS c N₀ kB Tq Pq Tq Pq = 0 := by
  by_cases hTq : Tq = 0 <;> by_cases hPq : Pq = 0 <;> simp [idealGasS_def, hTq, hPq]

/-- Entropy in `(T, V)` coordinates (`arXiv:2402.14267v2`, Appendix A). -/
theorem idealGasS_eq_TV {c N₀ kB Tq Pq T P : ℝ} (hN₀ : 0 < N₀) (hkB : 0 < kB)
    (hTq : 0 < Tq) (hPq : 0 < Pq) (hT : 0 < T) (hP : 0 < P) :
    idealGasS c N₀ kB Tq Pq T P =
      N₀ * kB * Real.log ((T / Tq) ^ c *
        (idealGasV N₀ kB T P / idealGasV N₀ kB Tq Pq)) := by
  have hTTq := div_pos hT hTq
  have hPPq := div_pos hP hPq
  have hV : idealGasV N₀ kB T P / idealGasV N₀ kB Tq Pq = (T / Tq) / (P / Pq) := by
    rw [idealGasV_def, idealGasV_def]
    field_simp [hN₀.ne', hkB.ne', hTq.ne', hPq.ne', hP.ne']
  rw [hV, Real.log_mul (Real.rpow_pos_of_pos hTTq c).ne' (div_pos hTTq hPPq).ne',
    Real.log_rpow hTTq, Real.log_div hTTq.ne' hPPq.ne', idealGasS_def]
  ring

private lemma hasDerivAt_log_div {a x : ℝ} (ha : a ≠ 0) (hx : x ≠ 0) :
    HasDerivAt (fun τ ↦ Real.log (τ / a)) x⁻¹ x := by
  have h1 := ((hasDerivAt_id x).div_const a).log (div_ne_zero hx ha)
  simp only [id_eq] at h1
  exact h1.congr_deriv (by field_simp [ha, hx])

private lemma hasDerivAt_idealGasS_T (c N₀ kB Tq Pq P : ℝ) {T : ℝ}
    (hTq : 0 < Tq) (hT : 0 < T) :
    HasDerivAt (fun τ ↦ idealGasS c N₀ kB Tq Pq τ P) ((c + 1) * N₀ * kB / T) T :=
  ((((hasDerivAt_log_div hTq.ne' hT.ne').const_mul (c + 1)).sub_const
    (Real.log (P / Pq))).const_mul (N₀ * kB)).congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ (idealGasS_def c N₀ kB Tq Pq τ P).symm)
    |>.congr_deriv (by ring)

private lemma hasDerivAt_idealGasS_P (c N₀ kB Tq Pq T : ℝ) {P : ℝ}
    (hPq : 0 < Pq) (hP : 0 < P) :
    HasDerivAt (fun π ↦ idealGasS c N₀ kB Tq Pq T π) (-(N₀ * kB / P)) P :=
  (((hasDerivAt_const P ((c + 1) * Real.log (T / Tq))).sub
    (hasDerivAt_log_div hPq.ne' hP.ne')).const_mul (N₀ * kB)).congr_of_eventuallyEq
    (Eventually.of_forall fun π ↦ (idealGasS_def c N₀ kB Tq Pq T π).symm)
    |>.congr_deriv (by simp only [zero_sub]; ring)

/-- **First Law of Thermodynamics** wrt `T` at constant `P` (`arXiv:2402.14267v2`, App. A). -/
theorem idealGas_firstLaw_T (c N₀ kB Tq Pq : ℝ) {T P : ℝ}
    (hTq : 0 < Tq) (hT : 0 < T) (hP : 0 < P) :
    deriv (fun τ ↦ idealGasU c N₀ kB τ) T =
      T * deriv (fun τ ↦ idealGasS c N₀ kB Tq Pq τ P) T -
        P * deriv (fun τ ↦ idealGasV N₀ kB τ P) T := by
  have hU : HasDerivAt (fun τ ↦ idealGasU c N₀ kB τ) (c * N₀ * kB) T := by
    simpa [idealGasU_def] using (hasDerivAt_id T).const_mul (c * N₀ * kB)
  have hV : HasDerivAt (fun τ ↦ idealGasV N₀ kB τ P) (N₀ * kB / P) T := by
    simpa [idealGasV_def] using ((hasDerivAt_id T).const_mul (N₀ * kB)).div_const P
  rw [hU.deriv, (hasDerivAt_idealGasS_T c N₀ kB Tq Pq P hTq hT).deriv, hV.deriv]
  field_simp [hT.ne', hP.ne']; ring

/-- **First Law of Thermodynamics** wrt `P` at constant `T` (`arXiv:2402.14267v2`, App. A). -/
theorem idealGas_firstLaw_P (c N₀ kB Tq Pq : ℝ) {T P : ℝ} (hPq : 0 < Pq) (hP : 0 < P) :
    deriv (fun _ ↦ idealGasU c N₀ kB T) P =
      T * deriv (fun π ↦ idealGasS c N₀ kB Tq Pq T π) P -
        P * deriv (fun π ↦ idealGasV N₀ kB T π) P := by
  have hV : HasDerivAt (fun π ↦ idealGasV N₀ kB T π) (-(N₀ * kB * T) / P ^ 2) P := by
    have h1 := ((hasDerivAt_id P).inv hP.ne').const_mul (N₀ * kB * T)
    simp only [id_eq] at h1
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun π ↦ by
      simp [idealGasV_def, div_eq_mul_inv])).congr_deriv (by ring)
  rw [deriv_const, (hasDerivAt_idealGasS_P c N₀ kB Tq Pq T hPq hP).deriv, hV.deriv]
  field_simp [hP.ne']; ring

/-- Thermodynamic availability `D^*_q(T, P)` (`arXiv:2402.14267v2`, Eq. `(10)` & App. A). -/
noncomputable def idealGasAvail (c N₀ kB Tq Pq T P : ℝ) : ℝ :=
  N₀ * kB * T * (c + Pq / P) - (c + 1) * N₀ * kB * Tq - Tq * idealGasS c N₀ kB Tq Pq T P

/-- Definitional unfolding of `idealGasAvail`. -/
theorem idealGasAvail_def (c N₀ kB Tq Pq T P : ℝ) :
    idealGasAvail c N₀ kB Tq Pq T P =
      N₀ * kB * T * (c + Pq / P) - (c + 1) * N₀ * kB * Tq -
        Tq * idealGasS c N₀ kB Tq Pq T P := by rw [idealGasAvail]

/-- Energy representation `D^*_q = U + ψ_q - T_q S + P_q V` (`arXiv:2402.14267v2`, App. A). -/
theorem idealGasAvail_eq_energy_form (c N₀ kB Tq Pq T P : ℝ) :
    idealGasAvail c N₀ kB Tq Pq T P =
      idealGasU c N₀ kB T + (-(c + 1) * N₀ * kB * Tq) -
        Tq * idealGasS c N₀ kB Tq Pq T P + Pq * idealGasV N₀ kB T P := by
  rw [idealGasAvail_def, idealGasU_def, idealGasV_def]; ring

/-- Isobaric availability formula `D^*_q(T, P_q)` (`arXiv:2402.14267v2`, Sec. 4 & App. A). -/
theorem idealGasAvail_isobaric (c N₀ kB Tq : ℝ) {Pq : ℝ} (hPq : Pq ≠ 0) (T : ℝ) :
    idealGasAvail c N₀ kB Tq Pq T Pq =
      (c + 1) * N₀ * kB * (T - Tq - Tq * Real.log (T / Tq)) := by
  rw [idealGasAvail_def, idealGasS_def, div_self hPq, Real.log_one, sub_zero]; ring

/-- Ideal gas availability vanishes at `(T_q, P_q)`. -/
@[simp, grind =]
theorem idealGasAvail_self (c N₀ kB Tq : ℝ) {Pq : ℝ} (hPq : Pq ≠ 0) :
    idealGasAvail c N₀ kB Tq Pq Tq Pq = 0 := by
  rw [idealGasAvail_isobaric c N₀ kB Tq hPq]
  by_cases hTq : Tq = 0 <;> simp [hTq]

private lemma idealGasAvail_split {c N₀ kB Tq Pq T P : ℝ}
    (hTq : 0 < Tq) (hPq : 0 < Pq) (hT : 0 < T) (hP : 0 < P) :
    idealGasAvail c N₀ kB Tq Pq T P =
      N₀ * kB * Tq * (c * (T / Tq - 1 - Real.log (T / Tq)) +
        ((T / Tq) * (Pq / P) - 1 - Real.log ((T / Tq) * (Pq / P)))) := by
  have hlog : Real.log ((T / Tq) * (Pq / P)) = Real.log (T / Tq) - Real.log (P / Pq) := by
    rw [Real.log_mul (div_pos hT hTq).ne' (div_pos hPq hP).ne', ← inv_div P Pq, Real.log_inv,
      sub_eq_add_neg]
  rw [idealGasAvail_def, idealGasS_def, hlog]; field_simp [hTq.ne', hP.ne']; ring

/-- Nonnegativity of ideal gas availability on `T > 0, P > 0`. -/
theorem idealGasAvail_nonneg {c N₀ kB Tq Pq T P : ℝ} (hc : 0 < c) (hN₀ : 0 < N₀)
    (hkB : 0 < kB) (hTq : 0 < Tq) (hPq : 0 < Pq) (hT : 0 < T) (hP : 0 < P) :
    0 ≤ idealGasAvail c N₀ kB Tq Pq T P := by
  rw [idealGasAvail_split hTq hPq hT hP]
  exact mul_nonneg (by positivity) (add_nonneg
    (mul_nonneg hc.le (sub_nonneg.mpr (Real.log_le_sub_one_of_pos (div_pos hT hTq))))
    (sub_nonneg.mpr (Real.log_le_sub_one_of_pos (mul_pos (div_pos hT hTq) (div_pos hPq hP)))))

/-- Vanishing of ideal gas availability iff `(T, P) = (T_q, P_q)`. -/
theorem idealGasAvail_eq_zero_iff {c N₀ kB Tq Pq T P : ℝ} (hc : 0 < c) (hN₀ : 0 < N₀)
    (hkB : 0 < kB) (hTq : 0 < Tq) (hPq : 0 < Pq) (hT : 0 < T) (hP : 0 < P) :
    idealGasAvail c N₀ kB Tq Pq T P = 0 ↔ T = Tq ∧ P = Pq := by
  refine ⟨fun h0 ↦ ?_, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ idealGasAvail_self c N₀ kB T hP.ne'⟩
  rw [idealGasAvail_split hTq hPq hT hP] at h0
  have h1 := mul_nonneg hc.le (sub_nonneg.mpr (Real.log_le_sub_one_of_pos (div_pos hT hTq)))
  have h2 := sub_nonneg.mpr
    (Real.log_le_sub_one_of_pos (mul_pos (div_pos hT hTq) (div_pos hPq hP)))
  have hsum0 := (mul_eq_zero.mp h0).resolve_left (by positivity)
  have hx1 : T / Tq = 1 := by
    by_contra hne
    linarith [mul_pos hc (sub_pos.mpr (Real.log_lt_sub_one_of_pos (div_pos hT hTq) hne))]
  have hy1 : (T / Tq) * (Pq / P) = 1 := by
    by_contra hne
    linarith [sub_pos.mpr
      (Real.log_lt_sub_one_of_pos (mul_pos (div_pos hT hTq) (div_pos hPq hP)) hne)]
  rw [hx1, one_mul] at hy1
  exact ⟨(div_eq_one_iff_eq hTq.ne').mp hx1, ((div_eq_one_iff_eq hP.ne').mp hy1).symm⟩

/-- Internal energy `U(S, V)` in `(S, V)` coordinates on `ℝ × ℝ`. -/
noncomputable def idealGasEnergySV (c N₀ kB Tq Pq : ℝ) (x : ℝ × ℝ) : ℝ :=
  c * N₀ * kB * Tq * (idealGasV N₀ kB Tq Pq / x.2) ^ (1 / c) * Real.exp (x.1 / (c * N₀ * kB))

/-- Definitional unfolding of `idealGasEnergySV`. -/
theorem idealGasEnergySV_def (c N₀ kB Tq Pq : ℝ) (x : ℝ × ℝ) :
    idealGasEnergySV c N₀ kB Tq Pq x =
      c * N₀ * kB * Tq * (idealGasV N₀ kB Tq Pq / x.2) ^ (1 / c) *
        Real.exp (x.1 / (c * N₀ * kB)) := by rw [idealGasEnergySV]

/-- Evaluating `idealGasEnergySV` at `(S(T, P), V(T, P))` gives `idealGasU c N₀ kB T`. -/
theorem idealGasEnergySV_apply_SV {c N₀ kB Tq Pq T P : ℝ} (hc : 0 < c) (hN₀ : 0 < N₀)
    (hkB : 0 < kB) (hTq : 0 < Tq) (hPq : 0 < Pq) (hT : 0 < T) (hP : 0 < P) :
    idealGasEnergySV c N₀ kB Tq Pq (idealGasS c N₀ kB Tq Pq T P, idealGasV N₀ kB T P) =
      idealGasU c N₀ kB T := by
  have hVq : 0 < idealGasV N₀ kB Tq Pq := by rw [idealGasV_def]; positivity
  have hV : 0 < idealGasV N₀ kB T P := by rw [idealGasV_def]; positivity
  have hVratio : idealGasV N₀ kB Tq Pq / idealGasV N₀ kB T P = (Tq / T) * (P / Pq) := by
    rw [idealGasV_def, idealGasV_def]
    field_simp [hN₀.ne', hkB.ne', hTq.ne', hPq.ne', hT.ne', hP.ne']
  rw [idealGasEnergySV_def, Real.rpow_def_of_pos (div_pos hVq hV),
    mul_assoc (c * N₀ * kB * Tq) (Real.exp _), ← Real.exp_add]
  dsimp only
  have hexp : Real.log (idealGasV N₀ kB Tq Pq / idealGasV N₀ kB T P) * (1 / c) +
      idealGasS c N₀ kB Tq Pq T P / (c * N₀ * kB) = Real.log (T / Tq) := by
    rw [hVratio, idealGasS_def, Real.log_mul (div_pos hTq hT).ne' (div_pos hP hPq).ne',
      ← inv_div T Tq, Real.log_inv]
    field_simp [hc.ne', hN₀.ne', hkB.ne']; ring
  rw [hexp, Real.exp_log (div_pos hT hTq), idealGasU_def]; field_simp [hTq.ne']

/-- First Law Fréchet derivative `dU = T dS - P dV` of `idealGasEnergySV`. -/
theorem hasFDerivAt_idealGasEnergySV {c N₀ kB Tq Pq T P : ℝ} (hc : 0 < c) (hN₀ : 0 < N₀)
    (hkB : 0 < kB) (hTq : 0 < Tq) (hPq : 0 < Pq) (hT : 0 < T) (hP : 0 < P) :
    HasFDerivAt (idealGasEnergySV c N₀ kB Tq Pq)
      (T • ContinuousLinearMap.fst ℝ ℝ ℝ + (-P) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (idealGasS c N₀ kB Tq Pq T P, idealGasV N₀ kB T P) := by
  let Vq := idealGasV N₀ kB Tq Pq
  let s := idealGasS c N₀ kB Tq Pq T P
  let v := idealGasV N₀ kB T P
  have hVq : 0 < Vq := by dsimp [Vq]; rw [idealGasV_def]; positivity
  have hv : 0 < v := by dsimp [v]; rw [idealGasV_def]; positivity
  have hinv : HasDerivAt (fun y : ℝ ↦ Vq / y) (-(Vq / v ^ 2)) v := by
    have hd := ((hasDerivAt_id v).inv hv.ne').const_mul Vq
    simp only [id_eq] at hd
    exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦
      (div_eq_mul_inv Vq y).symm)).congr_deriv (by ring)
  have hrpow : HasDerivAt (fun y : ℝ ↦ (Vq / y) ^ (1 / c))
      (-((Vq / v) ^ (1 / c) / (c * v))) v := by
    refine ((Real.hasDerivAt_rpow_const (Or.inl (div_pos hVq hv).ne')).comp v hinv).congr_deriv ?_
    rw [Real.rpow_sub_one (div_pos hVq hv).ne']; field_simp [hc.ne', hVq.ne', hv.ne']
  have hexp1 : HasDerivAt (fun y : ℝ ↦ Real.exp (y / (c * N₀ * kB)))
      (Real.exp (s / (c * N₀ * kB)) / (c * N₀ * kB)) s := by
    refine (((hasDerivAt_id s).div_const (c * N₀ * kB)).exp).congr_deriv ?_
    simp only [id_eq]; ring
  have hUeq : c * N₀ * kB * Tq * (Vq / v) ^ (1 / c) * Real.exp (s / (c * N₀ * kB)) =
      c * N₀ * kB * T := by
    simpa [idealGasEnergySV_def, idealGasU_def, Vq, s, v] using
      idealGasEnergySV_apply_SV hc hN₀ hkB hTq hPq hT hP
  refine (((((hrpow.comp_hasFDerivAt (s, v)
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (s, v)))).const_mul (c * N₀ * kB * Tq)).mul
      (hexp1.comp_hasFDerivAt (s, v)
        (hasFDerivAt_fst (𝕜 := ℝ) (p := (s, v))))).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by
      simp [idealGasEnergySV_def, Vq, Function.comp_def, mul_assoc])).congr_fderiv ?_)
  refine ContinuousLinearMap.ext fun u ↦ ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, Function.comp_def]
  have h1 : c * N₀ * kB * Tq * (Vq / v) ^ (1 / c) *
      (Real.exp (s / (c * N₀ * kB)) / (c * N₀ * kB)) = T := by
    rw [mul_div_assoc', hUeq]; field_simp [hc.ne', hN₀.ne', hkB.ne']
  have h2 : Real.exp (s / (c * N₀ * kB)) *
      (c * N₀ * kB * Tq * -((Vq / v) ^ (1 / c) / (c * v))) = -P := by
    rw [show Real.exp (s / (c * N₀ * kB)) * (c * N₀ * kB * Tq * -((Vq / v) ^ (1 / c) / (c * v))) =
        -(c * N₀ * kB * Tq * (Vq / v) ^ (1 / c) * Real.exp (s / (c * N₀ * kB))) / (c * v) by ring,
      hUeq]
    dsimp [v]; rw [idealGasV_def]; field_simp [hc.ne', hN₀.ne', hkB.ne', hT.ne', hP.ne']
  linear_combination u.1 * h1 + u.2 * h2

/-- Legendre transform `legendrePot` of `idealGasEnergySV` at `(T_q, P_q)` equals
`ψ_q = -(c + 1) N₀ k_B T_q` (`arXiv:2402.14267v2`, Appendix A). -/
theorem idealGas_legendrePot_eq {c N₀ kB Tq Pq : ℝ}
    (hc : 0 < c) (hN₀ : 0 < N₀) (hkB : 0 < kB) (hTq : 0 < Tq) (hPq : 0 < Pq) :
    legendrePot (idealGasEnergySV c N₀ kB Tq Pq)
      (idealGasS c N₀ kB Tq Pq Tq Pq, idealGasV N₀ kB Tq Pq) = -(c + 1) * N₀ * kB * Tq := by
  rw [legendrePot_def, (hasFDerivAt_idealGasEnergySV hc hN₀ hkB hTq hPq hTq hPq).fderiv,
    idealGasEnergySV_apply_SV hc hN₀ hkB hTq hPq hTq hPq, idealGasS_self, idealGasU_def,
    idealGasV_def]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  field_simp [hPq.ne']; ring

/-- **Bregman divergence of internal energy equals thermodynamic availability**
(`arXiv:2402.14267v2`, Eq. `(10)` & Appendix A). -/
theorem idealGas_bregman_eq_avail {c N₀ kB Tq Pq T P : ℝ} (hc : 0 < c) (hN₀ : 0 < N₀)
    (hkB : 0 < kB) (hTq : 0 < Tq) (hPq : 0 < Pq) (hT : 0 < T) (hP : 0 < P) :
    bregmanDivergence (idealGasEnergySV c N₀ kB Tq Pq)
      (idealGasS c N₀ kB Tq Pq T P, idealGasV N₀ kB T P)
      (idealGasS c N₀ kB Tq Pq Tq Pq, idealGasV N₀ kB Tq Pq) =
      idealGasAvail c N₀ kB Tq Pq T P := by
  rw [bregmanDivergence_def, idealGasEnergySV_apply_SV hc hN₀ hkB hTq hPq hT hP,
    idealGasEnergySV_apply_SV hc hN₀ hkB hTq hPq hTq hPq,
    (hasFDerivAt_idealGasEnergySV hc hN₀ hkB hTq hPq hTq hPq).fderiv,
    idealGasAvail_eq_energy_form, idealGasS_self]
  simp only [idealGasU_def, idealGasV_def, Prod.mk_sub_mk, sub_zero, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  field_simp [hPq.ne']; ring

end IdealGasThermodynamics

section IsobaricRelaxation

/-- Solution `T(t) = T_q + (T₀ - T_q) exp(-λ t)` to Newton's Law of Cooling (`Eq. (1)`). -/
noncomputable def isobaricTemp (Tq T₀ lam t : ℝ) : ℝ := Tq + (T₀ - Tq) * Real.exp (-lam * t)

/-- Definitional unfolding of `isobaricTemp`. -/
theorem isobaricTemp_def (Tq T₀ lam t : ℝ) :
    isobaricTemp Tq T₀ lam t = Tq + (T₀ - Tq) * Real.exp (-lam * t) := by rw [isobaricTemp]

/-- Initial temperature `T(0) = T₀` along Newton's Law of Cooling. -/
@[simp, grind =]
theorem isobaricTemp_zero (Tq T₀ lam : ℝ) : isobaricTemp Tq T₀ lam 0 = T₀ := by
  simp [isobaricTemp_def]

/-- `isobaricTemp` satisfies Newton's Law of Cooling `dT/dt = -λ (T - T_q)`. -/
theorem hasDerivAt_isobaricTemp (Tq T₀ lam t : ℝ) :
    HasDerivAt (isobaricTemp Tq T₀ lam) (-lam * (isobaricTemp Tq T₀ lam t - Tq)) t := by
  have h1 := ((hasDerivAt_id t).const_mul (-lam)).exp
  simp only [id_eq] at h1
  exact ((h1.const_mul (T₀ - Tq)).const_add Tq).congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ (isobaricTemp_def Tq T₀ lam τ).symm)
    |>.congr_deriv (by rw [isobaricTemp_def]; ring)

private lemma isobaricTemp_gt_of_gt {Tq T₀ lam t : ℝ} (hT₀ : Tq < T₀) :
    Tq < isobaricTemp Tq T₀ lam t := by
  rw [isobaricTemp_def]; linarith [mul_pos (sub_pos.mpr hT₀) (Real.exp_pos (-lam * t))]

private lemma isobaricTemp_lt_of_lt {Tq T₀ lam t : ℝ} (hT₀ : T₀ < Tq) :
    isobaricTemp Tq T₀ lam t < Tq := by
  rw [isobaricTemp_def]; linarith [mul_pos (sub_pos.mpr hT₀) (Real.exp_pos (-lam * t))]

private lemma isobaricTemp_pos_of_nonneg {Tq T₀ lam t : ℝ}
    (hTq : 0 < Tq) (hT₀ : 0 < T₀) (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    0 < isobaricTemp Tq T₀ lam t := by
  have hexp_le : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [isobaricTemp_def, show Tq + (T₀ - Tq) * Real.exp (-lam * t) =
      Tq * (1 - Real.exp (-lam * t)) + T₀ * Real.exp (-lam * t) by ring]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hTq.le (sub_nonneg.mpr hexp_le))
    (mul_pos hT₀ (Real.exp_pos _))

/-- Isobaric availability difference `ΔD^* = D^*_q(T⁺, P_q) - D^*_q(T⁻, P_q)` (`Eq. (17)`). -/
noncomputable def idealGasDeltaAvail (c N₀ kB Tq Tplus Tminus : ℝ) : ℝ :=
  idealGasAvail c N₀ kB Tq 1 Tplus 1 - idealGasAvail c N₀ kB Tq 1 Tminus 1

/-- Definitional unfolding of `idealGasDeltaAvail`. -/
theorem idealGasDeltaAvail_def (c N₀ kB Tq Tplus Tminus : ℝ) :
    idealGasDeltaAvail c N₀ kB Tq Tplus Tminus =
      idealGasAvail c N₀ kB Tq 1 Tplus 1 - idealGasAvail c N₀ kB Tq 1 Tminus 1 := by
  rw [idealGasDeltaAvail]

/-- At any constant `Pq ≠ 0`, `D^*_q(T⁺, P_q) - D^*_q(T⁻, P_q)` equals `idealGasDeltaAvail`. -/
theorem idealGasAvail_sub_eq_idealGasDeltaAvail (c N₀ kB Tq : ℝ) {Pq : ℝ} (hPq : Pq ≠ 0)
    (Tplus Tminus : ℝ) :
    idealGasAvail c N₀ kB Tq Pq Tplus Pq - idealGasAvail c N₀ kB Tq Pq Tminus Pq =
      idealGasDeltaAvail c N₀ kB Tq Tplus Tminus := by
  rw [idealGasDeltaAvail_def, idealGasAvail_isobaric c N₀ kB Tq hPq,
    idealGasAvail_isobaric c N₀ kB Tq hPq, idealGasAvail_isobaric c N₀ kB Tq one_ne_zero,
    idealGasAvail_isobaric c N₀ kB Tq one_ne_zero]

/-- Explicit logarithmic formula for `ΔD^*` (`arXiv:2402.14267v2`, Eq. `(17)`). -/
theorem idealGasDeltaAvail_eq (c N₀ kB Tq : ℝ) {Tplus Tminus : ℝ}
    (hTq : 0 < Tq) (hTp : 0 < Tplus) (hTm : 0 < Tminus) :
    idealGasDeltaAvail c N₀ kB Tq Tplus Tminus =
      (c + 1) * N₀ * kB * ((Tplus - Tminus) - Tq * Real.log (Tplus / Tminus)) := by
  rw [idealGasDeltaAvail_def, idealGasAvail_isobaric c N₀ kB Tq one_ne_zero,
    idealGasAvail_isobaric c N₀ kB Tq one_ne_zero]
  have hlog : Real.log (Tplus / Tq) - Real.log (Tminus / Tq) = Real.log (Tplus / Tminus) := by
    rw [← Real.log_div (div_pos hTp hTq).ne' (div_pos hTm hTq).ne',
      div_div_div_cancel_right₀ hTq.ne']
  rw [← hlog]; ring

private noncomputable def deltaAvailDeriv (c N₀ kB Tq lam T₀plus T₀minus t : ℝ) : ℝ :=
  -lam * (c + 1) * N₀ * kB * (isobaricTemp Tq T₀plus lam t - isobaricTemp Tq T₀minus lam t) *
    (1 - Tq ^ 2 / (isobaricTemp Tq T₀plus lam t * isobaricTemp Tq T₀minus lam t))

/-- First time derivative of `ΔD^*(t)` (`arXiv:2402.14267v2`, Appendix A). -/
theorem hasDerivAt_idealGasDeltaAvail (c N₀ kB Tq lam T₀plus T₀minus t : ℝ) (hTq : 0 < Tq)
    (hTp : 0 < isobaricTemp Tq T₀plus lam t) (hTm : 0 < isobaricTemp Tq T₀minus lam t) :
    HasDerivAt
      (fun τ ↦ idealGasDeltaAvail c N₀ kB Tq
        (isobaricTemp Tq T₀plus lam τ) (isobaricTemp Tq T₀minus lam τ))
      (-lam * (c + 1) * N₀ * kB *
        (isobaricTemp Tq T₀plus lam t - isobaricTemp Tq T₀minus lam t) *
        (1 - Tq ^ 2 / (isobaricTemp Tq T₀plus lam t * isobaricTemp Tq T₀minus lam t))) t := by
  have hdTp := hasDerivAt_isobaricTemp Tq T₀plus lam t
  have hdTm := hasDerivAt_isobaricTemp Tq T₀minus lam t
  have hdiff := ((hdTp.sub hdTm).sub ((((hdTp.div_const Tq).log (div_pos hTp hTq).ne').sub
    ((hdTm.div_const Tq).log (div_pos hTm hTq).ne')).const_mul Tq)).const_mul
    ((c + 1) * N₀ * kB)
  refine hdiff.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_) |>.congr_deriv ?_
  · rw [idealGasDeltaAvail_def, idealGasAvail_isobaric c N₀ kB Tq one_ne_zero,
      idealGasAvail_isobaric c N₀ kB Tq one_ne_zero]
    dsimp only [Pi.sub_apply]; ring
  · field_simp [hTq.ne', hTp.ne', hTm.ne']; ring

/-- Second time derivative of `ΔD^*(t)` at `t_*` where `T⁺(t_*) T⁻(t_*) = T_q²`
(`arXiv:2402.14267v2`, Appendix A). -/
theorem hasDerivAt_deriv_idealGasDeltaAvail (c N₀ kB Tq lam T₀plus T₀minus tstar : ℝ)
    (hTq : 0 < Tq) (hTp : 0 < isobaricTemp Tq T₀plus lam tstar)
    (hTm : 0 < isobaricTemp Tq T₀minus lam tstar)
    (hcrit : isobaricTemp Tq T₀plus lam tstar * isobaricTemp Tq T₀minus lam tstar = Tq ^ 2) :
    HasDerivAt
      (deriv (fun τ ↦ idealGasDeltaAvail c N₀ kB Tq
        (isobaricTemp Tq T₀plus lam τ) (isobaricTemp Tq T₀minus lam τ)))
      (-lam ^ 2 * (c + 1) * N₀ * kB *
        ((isobaricTemp Tq T₀plus lam tstar - isobaricTemp Tq T₀minus lam tstar) / Tq) *
        (Real.sqrt (isobaricTemp Tq T₀plus lam tstar) -
          Real.sqrt (isobaricTemp Tq T₀minus lam tstar)) ^ 2) tstar := by
  let Tplus := isobaricTemp Tq T₀plus lam
  let Tminus := isobaricTemp Tq T₀minus lam
  let g := deltaAvailDeriv c N₀ kB Tq lam T₀plus T₀minus
  have hcont : ∀ T₀, Continuous (isobaricTemp Tq T₀ lam) := fun _ ↦
    continuous_const.add (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  have hev_deriv : deriv (fun τ ↦ idealGasDeltaAvail c N₀ kB Tq
      (Tplus τ) (Tminus τ)) =ᶠ[𝓝 tstar] g :=
    (((hcont T₀plus).continuousAt.eventually (lt_mem_nhds hTp)).and
      ((hcont T₀minus).continuousAt.eventually (lt_mem_nhds hTm))).mono fun τ ⟨hp, hm⟩ ↦
      (hasDerivAt_idealGasDeltaAvail c N₀ kB Tq lam T₀plus T₀minus τ hTq hp hm).deriv
  have hdTp := hasDerivAt_isobaricTemp Tq T₀plus lam tstar
  have hdTm := hasDerivAt_isobaricTemp Tq T₀minus lam tstar
  have hfac : HasDerivAt (fun τ ↦ 1 - Tq ^ 2 / (Tplus τ * Tminus τ))
      (-Tq ^ 2 * (-((-lam * (Tplus tstar - Tq)) * Tminus tstar +
        Tplus tstar * (-lam * (Tminus tstar - Tq))) / (Tplus tstar * Tminus tstar) ^ 2))
      tstar :=
    ((hasDerivAt_const tstar (1 : ℝ)).sub
      (((hdTp.mul hdTm).inv (mul_pos hTp hTm).ne').const_mul
        (Tq ^ 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by
        dsimp only [Pi.sub_apply, Pi.inv_apply, Pi.mul_apply]; rw [div_eq_mul_inv])
      |>.congr_deriv (by dsimp only [Pi.mul_apply]; ring)
  have hg : HasDerivAt g
      (-lam ^ 2 * (c + 1) * N₀ * kB * ((Tplus tstar - Tminus tstar) / Tq) *
        (Real.sqrt (Tplus tstar) - Real.sqrt (Tminus tstar)) ^ 2) tstar := by
    refine (((hdTp.sub hdTm).const_mul (-lam * (c + 1) * N₀ * kB)).mul
      hfac).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
        simp only [Pi.mul_apply, Pi.sub_apply, g, deltaAvailDeriv, Tplus, Tminus, div_eq_mul_inv,
          mul_inv]) |>.congr_deriv ?_
    dsimp only [Pi.sub_apply]
    have hzero : 1 - Tq ^ 2 / (Tplus tstar * Tminus tstar) = 0 := by
      rw [hcrit, div_self (sq_pos_of_pos hTq).ne', sub_self]
    have hsq : Real.sqrt (Tplus tstar) * Real.sqrt (Tminus tstar) = Tq := by
      rw [← Real.sqrt_mul hTp.le, hcrit, Real.sqrt_sq hTq.le]
    have hsum : Tplus tstar + Tminus tstar - 2 * Tq =
        (Real.sqrt (Tplus tstar) - Real.sqrt (Tminus tstar)) ^ 2 := by
      rw [sub_sq, Real.sq_sqrt hTp.le, Real.sq_sqrt hTm.le, mul_assoc, hsq]; ring
    have hid : -((-lam * (Tplus tstar - Tq)) * Tminus tstar +
        Tplus tstar * (-lam * (Tminus tstar - Tq))) =
        -(lam * Tq * (Tplus tstar + Tminus tstar - 2 * Tq)) := by
      calc _ = lam * (2 * (Tplus tstar * Tminus tstar) - Tq * (Tplus tstar + Tminus tstar)) := by
            ring
        _ = lam * (2 * Tq ^ 2 - Tq * (Tplus tstar + Tminus tstar)) := by rw [hcrit]
        _ = _ := by ring
    rw [hzero, mul_zero, zero_add, hid, hsum, hcrit]; field_simp [hTq.ne']; ring
  exact hg.congr_of_eventuallyEq hev_deriv

/-- At a critical point `t_*`, `ΔD̈^*(t_*) < 0` (`arXiv:2402.14267v2`, Appendix A). -/
theorem secondDeriv_idealGasDeltaAvail_neg {c N₀ kB Tq lam T₀plus T₀minus tstar : ℝ}
    (hc : 0 < c) (hN₀ : 0 < N₀) (hkB : 0 < kB) (hTq : 0 < Tq) (hlam : 0 < lam)
    (hT₀minus_lt : T₀minus < Tq) (hT₀plus_gt : Tq < T₀plus)
    (hcrit : isobaricTemp Tq T₀plus lam tstar * isobaricTemp Tq T₀minus lam tstar = Tq ^ 2) :
    -lam ^ 2 * (c + 1) * N₀ * kB *
      ((isobaricTemp Tq T₀plus lam tstar - isobaricTemp Tq T₀minus lam tstar) / Tq) *
      (Real.sqrt (isobaricTemp Tq T₀plus lam tstar) -
        Real.sqrt (isobaricTemp Tq T₀minus lam tstar)) ^ 2 < 0 := by
  have hTp := isobaricTemp_gt_of_gt (lam := lam) (t := tstar) hT₀plus_gt
  have hTm_lt := isobaricTemp_lt_of_lt (lam := lam) (t := tstar) hT₀minus_lt
  have hTm_pos : 0 < isobaricTemp Tq T₀minus lam tstar :=
    pos_of_mul_pos_right (by rw [hcrit]; exact sq_pos_of_pos hTq) (hTq.trans hTp).le
  have hdiff : 0 < isobaricTemp Tq T₀plus lam tstar - isobaricTemp Tq T₀minus lam tstar := by
    linarith
  have hsqrt : Real.sqrt (isobaricTemp Tq T₀minus lam tstar) <
      Real.sqrt (isobaricTemp Tq T₀plus lam tstar) := Real.sqrt_lt_sqrt hTm_pos.le (by linarith)
  have hpos : 0 < lam ^ 2 * (c + 1) * N₀ * kB *
      ((isobaricTemp Tq T₀plus lam tstar - isobaricTemp Tq T₀minus lam tstar) / Tq) *
      (Real.sqrt (isobaricTemp Tq T₀plus lam tstar) -
        Real.sqrt (isobaricTemp Tq T₀minus lam tstar)) ^ 2 := by positivity
  linarith

/-- Isobaric Massieu potential `ψ(T, -P) = T S - P V - U` (`arXiv:2402.14267v2`, Secs. 2 & 5). -/
noncomputable def idealGasMassieuT (c N₀ kB Tq Pq P T : ℝ) : ℝ :=
  N₀ * kB * T * ((c + 1) * Real.log (T / Tq) - Real.log (P / Pq) - (c + 1))

/-- Definitional unfolding of `idealGasMassieuT`. -/
theorem idealGasMassieuT_def (c N₀ kB Tq Pq P T : ℝ) :
    idealGasMassieuT c N₀ kB Tq Pq P T =
      N₀ * kB * T * ((c + 1) * Real.log (T / Tq) - Real.log (P / Pq) - (c + 1)) := by
  rw [idealGasMassieuT]

/-- **Amari–Chentsov tensor at constant pressure** (`arXiv:2402.14267v2`, Eq. `(19)`):
`C^{111} = -∂³ψ/∂T³ = (c + 1) N₀ k_B / T²`. -/
theorem amariChentsovDual_idealGasMassieuT (c N₀ kB Tq Pq P : ℝ) {T : ℝ}
    (hTq : 0 < Tq) (hT : 0 < T) :
    amariChentsovDual (idealGasMassieuT c N₀ kB Tq Pq P) T 1 1 1 =
      (c + 1) * N₀ * kB / T ^ 2 := by
  let ψ := idealGasMassieuT c N₀ kB Tq Pq P
  let L₁ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let L₂ : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := L₁.smulRight L₁
  have hd1 : ∀ τ : ℝ, 0 < τ → HasDerivAt ψ (idealGasS c N₀ kB Tq Pq τ P) τ := fun τ hτ ↦ by
    have hprod := ((hasDerivAt_id τ).const_mul (N₀ * kB)).mul
      ((((hasDerivAt_log_div hTq.ne' hτ.ne').const_mul (c + 1)).sub_const
        (Real.log (P / Pq))).sub_const (c + 1))
    simp only [id_eq] at hprod
    refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
      (idealGasMassieuT_def c N₀ kB Tq Pq P s).symm)).congr_deriv ?_
    rw [idealGasS_def]; field_simp [hτ.ne']; ring
  have hev1 : fderiv ℝ ψ =ᶠ[𝓝 T] fun τ ↦ idealGasS c N₀ kB Tq Pq τ P • L₁ := by
    filter_upwards [lt_mem_nhds hT] with τ hτ
    exact ContinuousLinearMap.ext fun u ↦ by
      rw [(hd1 τ hτ).hasFDerivAt.fderiv]; simp [L₁, smul_eq_mul, mul_comm]
  have hev2 : fderiv ℝ (fderiv ℝ ψ) =ᶠ[𝓝 T] fun τ ↦ ((c + 1) * N₀ * kB / τ) • L₂ := by
    filter_upwards [hev1.eventuallyEq_nhds, lt_mem_nhds hT] with τ hfdτ hτ
    have hdτ := (((hasDerivAt_idealGasS_T c N₀ kB Tq Pq P hTq hτ).hasFDerivAt.smul_const
      L₁).congr_of_eventuallyEq hfdτ).fderiv
    exact ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ by
      rw [hdτ]; simp [L₁, L₂, smul_eq_mul]; ring
  have hd3 : HasDerivAt (fun τ ↦ (c + 1) * N₀ * kB / τ) (-((c + 1) * N₀ * kB) / T ^ 2) T := by
    have h1 := ((hasDerivAt_id T).inv hT.ne').const_mul ((c + 1) * N₀ * kB)
    simp only [id_eq] at h1
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
      simp [div_eq_mul_inv])).congr_deriv (by ring)
  rw [amariChentsovDual_def, thirdFDeriv_def,
    ((hd3.hasFDerivAt.smul_const L₂).congr_of_eventuallyEq hev2).fderiv]
  simp [L₁, L₂, smul_eq_mul]; ring

/-- **Section 5 Amari–Chentsov confirmation** (`arXiv:2402.14267v2`, Section 5):
at `t_*` where `T⁺(t_*) T⁻(t_*) = T_q²`,
`(c + 1) N₀ k_B ((Ṫ⁺)³ / (T⁺)² - (Ṫ⁻)³ / (T⁻)²) = λ ΔD̈^*(t_*) < 0`. -/
theorem idealGas_amariChentsov_critical_neg {c N₀ kB Tq lam T₀plus T₀minus tstar : ℝ}
    (hc : 0 < c) (hN₀ : 0 < N₀) (hkB : 0 < kB) (hTq : 0 < Tq) (hlam : 0 < lam)
    (hT₀minus_lt : T₀minus < Tq) (hT₀plus_gt : Tq < T₀plus)
    (hcrit : isobaricTemp Tq T₀plus lam tstar * isobaricTemp Tq T₀minus lam tstar = Tq ^ 2) :
    let Tp := isobaricTemp Tq T₀plus lam tstar
    let Tm := isobaricTemp Tq T₀minus lam tstar
    let dTp := -lam * (Tp - Tq)
    let dTm := -lam * (Tm - Tq)
    (c + 1) * N₀ * kB * (dTp ^ 3 / Tp ^ 2 - dTm ^ 3 / Tm ^ 2) =
      lam * (-lam ^ 2 * (c + 1) * N₀ * kB * ((Tp - Tm) / Tq) *
        (Real.sqrt Tp - Real.sqrt Tm) ^ 2) ∧
    (c + 1) * N₀ * kB * (dTp ^ 3 / Tp ^ 2 - dTm ^ 3 / Tm ^ 2) < 0 := by
  intro Tp Tm dTp dTm
  have hTp := isobaricTemp_gt_of_gt (lam := lam) (t := tstar) hT₀plus_gt
  have hTm : 0 < Tm := pos_of_mul_pos_right (by rw [hcrit]; exact sq_pos_of_pos hTq)
    (hTq.trans hTp).le
  have hsq : Real.sqrt Tp * Real.sqrt Tm = Tq := by
    rw [← Real.sqrt_mul (hTq.trans hTp).le, hcrit, Real.sqrt_sq hTq.le]
  have hnum : -(Tp - Tq) ^ 3 * Tm ^ 2 + (Tm - Tq) ^ 3 * Tp ^ 2 =
      -Tq ^ 3 * (Tp - Tm) * (Real.sqrt Tp - Real.sqrt Tm) ^ 2 := by
    have hid_sq (a b : ℝ) : -(a ^ 2 - a * b) ^ 3 * (b ^ 2) ^ 2 + (b ^ 2 - a * b) ^ 3 * (a ^ 2) ^ 2 =
        -(a * b) ^ 3 * (a ^ 2 - b ^ 2) * (a - b) ^ 2 := by ring
    have h := hid_sq (Real.sqrt Tp) (Real.sqrt Tm)
    rwa [Real.sq_sqrt (hTq.trans hTp).le, Real.sq_sqrt hTm.le, hsq] at h
  have hid : (c + 1) * N₀ * kB * (dTp ^ 3 / Tp ^ 2 - dTm ^ 3 / Tm ^ 2) =
      lam * (-lam ^ 2 * (c + 1) * N₀ * kB * ((Tp - Tm) / Tq) *
        (Real.sqrt Tp - Real.sqrt Tm) ^ 2) := by
    dsimp [dTp, dTm]
    rw [div_sub_div _ _ (pow_ne_zero 2 (hTq.trans hTp).ne') (pow_ne_zero 2 hTm.ne'),
      show Tp ^ 2 * Tm ^ 2 = Tq ^ 4 by calc Tp ^ 2 * Tm ^ 2 = (Tp * Tm) ^ 2 := by ring
        _ = Tq ^ 4 := by rw [hcrit]; ring,
      show (-lam * (Tp - Tq)) ^ 3 * Tm ^ 2 - Tp ^ 2 * (-lam * (Tm - Tq)) ^ 3 =
        lam ^ 3 * (-(Tp - Tq) ^ 3 * Tm ^ 2 + (Tm - Tq) ^ 3 * Tp ^ 2) by ring, hnum]
    field_simp [hTq.ne']
  exact ⟨hid, hid ▸ mul_neg_of_pos_of_neg hlam (secondDeriv_idealGasDeltaAvail_neg
    hc hN₀ hkB hTq hlam hT₀minus_lt hT₀plus_gt hcrit)⟩

private noncomputable def etaDiv (u : ℝ) : ℝ := u - 1 - Real.log u

private lemma etaDiv_strictMonoOn : StrictMonoOn etaDiv (Ici 1) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 1) (f' := fun u ↦ 1 - u⁻¹)
    (fun _ hu ↦ ((continuousAt_id.sub continuousAt_const).sub
      (Real.continuousAt_log (by linarith [mem_Ici.mp hu]))).continuousWithinAt)
    (fun u hu ↦ by
      rw [interior_Ici] at hu
      exact (((hasDerivAt_id u).sub_const 1).sub
        (Real.hasDerivAt_log (zero_lt_one.trans hu).ne')).hasDerivWithinAt)
    (fun _ hu ↦ by rw [interior_Ici] at hu; rw [sub_pos, inv_lt_one_iff₀]; exact Or.inr hu)

private lemma etaDiv_strictAntiOn : StrictAntiOn etaDiv (Ioc 0 1) :=
  strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioc 0 1) (f' := fun u ↦ 1 - u⁻¹)
    (fun _ hu ↦ ((continuousAt_id.sub continuousAt_const).sub
      (Real.continuousAt_log hu.1.ne')).continuousWithinAt)
    (fun u hu ↦ by
      rw [interior_Ioc] at hu
      exact (((hasDerivAt_id u).sub_const 1).sub (Real.hasDerivAt_log hu.1.ne')).hasDerivWithinAt)
    (fun _ hu ↦ by rw [interior_Ioc] at hu; rw [sub_neg, one_lt_inv₀ hu.1]; exact hu.2)

private lemma etaDiv_gt_etaDiv_inv {x : ℝ} (hx : 1 < x) : etaDiv (x⁻¹) < etaDiv x := by
  let k : ℝ → ℝ := fun u ↦ u - u⁻¹ - 2 * Real.log u
  have hk_mono : StrictMonoOn k (Ici 1) := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 1)
    (f' := fun u ↦ 1 + (u ^ 2)⁻¹ - 2 * u⁻¹)
    (fun u hu ↦ by
      have hu0 : u ≠ 0 := by linarith [mem_Ici.mp hu]
      exact ((continuousAt_id.sub (continuousAt_inv₀ hu0)).sub
        ((Real.continuousAt_log hu0).const_mul 2)).continuousWithinAt)
    (fun u hu ↦ by
      rw [interior_Ici] at hu; have hu0 := zero_lt_one.trans hu
      have hd := ((hasDerivAt_id u).sub ((hasDerivAt_id u).inv hu0.ne')).sub
        ((Real.hasDerivAt_log hu0.ne').const_mul 2)
      exact ((hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by simp only [id_eq]; field_simp [hu0.ne']; ring)).hasDerivWithinAt)
    (fun u hu ↦ by
      rw [interior_Ici] at hu; have hu0 := zero_lt_one.trans hu
      rw [show 1 + (u ^ 2)⁻¹ - 2 * u⁻¹ = (1 - u⁻¹) ^ 2 by field_simp [hu0.ne']; ring]
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr (inv_ne_one.mpr hu.ne').symm))
  have hk0 : k 1 < k x := hk_mono self_mem_Ici hx.le hx
  have hk1 : k 1 = 0 := by simp [k]
  have hdiff : etaDiv x - etaDiv (x⁻¹) = k x := by simp only [etaDiv, k, Real.log_inv]; ring
  linarith

private lemma etaDiv_one_add_lt_one_sub {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    etaDiv (1 + b) < etaDiv (1 - b) := by
  let m : ℝ → ℝ := fun u ↦ 2 * u + Real.log (1 - u) - Real.log (1 + u)
  have hm_anti : StrictAntiOn m (Ico 0 1) := strictAntiOn_of_hasDerivWithinAt_neg (convex_Ico 0 1)
    (f' := fun u ↦ 2 + -(1 - u)⁻¹ - (1 + u)⁻¹)
    (fun _ hu ↦ ((continuousAt_id.const_mul 2).add
      ((Real.continuousAt_log (by simp only [Pi.sub_apply, id_eq]; linarith [hu.2])).comp_of_eq
        (continuousAt_const.sub continuousAt_id) rfl)).sub
      ((Real.continuousAt_log (by simp only [Pi.add_apply, id_eq]; linarith [hu.1])).comp_of_eq
        (continuousAt_const.add continuousAt_id) rfl) |>.continuousWithinAt)
    (fun u hu ↦ by
      rw [interior_Ico] at hu
      have h1m : 0 < 1 - u := by linarith [hu.2]
      have h1p : 0 < 1 + u := by linarith [hu.1]
      have hd := (((hasDerivAt_id u).const_mul 2).add
        (((hasDerivAt_const u 1).sub (hasDerivAt_id u)).log
          (by simp only [Pi.sub_apply, id_eq]; exact h1m.ne'))).sub
        (((hasDerivAt_const u 1).add (hasDerivAt_id u)).log
          (by simp only [Pi.add_apply, id_eq]; exact h1p.ne'))
      exact ((hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by dsimp; field_simp [h1m.ne', h1p.ne']; ring)).hasDerivWithinAt)
    (fun u hu ↦ by
      rw [interior_Ico] at hu
      have h1m : 0 < 1 - u := by linarith [hu.2]
      have h1p : 0 < 1 + u := by linarith [hu.1]
      rw [show 2 + -(1 - u)⁻¹ - (1 + u)⁻¹ = -2 * u ^ 2 / ((1 - u) * (1 + u)) by
        field_simp [h1m.ne', h1p.ne']; ring]
      exact div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos hu.1]) (mul_pos h1m h1p))
  have hm0 : m b < m 0 := hm_anti (left_mem_Ico.mpr zero_lt_one) ⟨hb0.le, hb1⟩ hb0
  have hm_zero : m 0 = 0 := by simp [m]
  have hdiff : etaDiv (1 + b) - etaDiv (1 - b) = m b := by simp only [etaDiv, m]; ring
  linarith

/-- **Proposition 1** (`arXiv:2402.14267v2`, Section 4 `\label{sec:IG}`):
For an ideal gas relaxing isobarically according to Newton's Law of Cooling from equidistant
initial temperatures `0 < T₀⁻ < T_q < T₀⁺`, warming up occurs strictly faster than cooling down. -/
theorem idealGas_warming_faster_than_cooling {c N₀ kB Tq Pq lam T₀minus T₀plus : ℝ}
    (hc : 0 < c) (hN₀ : 0 < N₀) (hkB : 0 < kB) (hTq : 0 < Tq) (hPq : 0 < Pq) (hlam : 0 < lam)
    (hT₀minus_pos : 0 < T₀minus) (hT₀minus_lt : T₀minus < Tq) (hT₀plus_gt : Tq < T₀plus)
    (h_init : idealGasAvail c N₀ kB Tq Pq T₀plus Pq =
      idealGasAvail c N₀ kB Tq Pq T₀minus Pq) :
    let Tplus := isobaricTemp Tq T₀plus lam
    let Tminus := isobaricTemp Tq T₀minus lam
    let ΔD : ℝ → ℝ := fun t ↦
      idealGasAvail c N₀ kB Tq Pq (Tplus t) Pq -
        idealGasAvail c N₀ kB Tq Pq (Tminus t) Pq
    (T₀plus * T₀minus < Tq ^ 2 ∧ T₀plus - Tq > Tq - T₀minus) ∧
      (∃! tstar : ℝ, 0 < tstar ∧ Tplus tstar * Tminus tstar = Tq ^ 2) ∧
      (∀ tstar : ℝ, 0 < tstar → Tplus tstar * Tminus tstar = Tq ^ 2 →
        StrictMonoOn ΔD (Icc 0 tstar) ∧ StrictAntiOn ΔD (Ici tstar)) ∧
      Tendsto ΔD atTop (𝓝 0) ∧
      ∀ t : ℝ, 0 < t →
        idealGasAvail c N₀ kB Tq Pq (Tminus t) Pq <
          idealGasAvail c N₀ kB Tq Pq (Tplus t) Pq := by
  intro Tplus Tminus ΔD
  have hconst_pos : 0 < (c + 1) * N₀ * kB := by positivity
  have hfx_eq_fy : etaDiv (T₀plus / Tq) = etaDiv (T₀minus / Tq) := by
    rw [idealGasAvail_isobaric c N₀ kB Tq hPq.ne',
      idealGasAvail_isobaric c N₀ kB Tq hPq.ne'] at h_init
    have h1 := mul_left_cancel₀ hconst_pos.ne' h_init
    simp only [etaDiv]; field_simp [hTq.ne']; linarith
  have hx1 : 1 < T₀plus / Tq := (one_lt_div hTq).mpr hT₀plus_gt
  have hy0 : 0 < T₀minus / Tq := div_pos hT₀minus_pos hTq
  have hy1 : T₀minus / Tq < 1 := (div_lt_one hTq).mpr hT₀minus_lt
  have hprod_lt : T₀plus * T₀minus < Tq ^ 2 := by
    have hinv_lt : etaDiv ((T₀plus / Tq)⁻¹) < etaDiv (T₀minus / Tq) := by
      rw [← hfx_eq_fy]; exact etaDiv_gt_etaDiv_inv hx1
    have hy_lt_inv : T₀minus / Tq < (T₀plus / Tq)⁻¹ := lt_of_not_ge fun hle ↦ by
      rcases eq_or_lt_of_le hle with h | h
      · rw [h] at hinv_lt; exact lt_irrefl _ hinv_lt
      · exact absurd (etaDiv_strictAntiOn ⟨inv_pos.mpr (zero_lt_one.trans hx1),
          (inv_lt_one_of_one_lt₀ hx1).le⟩ ⟨hy0, hy1.le⟩ h) hinv_lt.not_gt
    rw [← div_lt_one (sq_pos_of_pos hTq),
      show (T₀plus * T₀minus) / Tq ^ 2 = (T₀minus / Tq) * (T₀plus / Tq) by ring,
      ← lt_div_iff₀ (zero_lt_one.trans hx1), one_div]
    exact hy_lt_inv
  have hdiff_gt : T₀plus - Tq > Tq - T₀minus := by
    let b0 : ℝ := 1 - T₀minus / Tq
    have hb0 : 0 < b0 := sub_pos.mpr hy1
    have hlt : etaDiv (1 + b0) < etaDiv (T₀plus / Tq) := by
      rw [hfx_eq_fy, show T₀minus / Tq = 1 - b0 by dsimp [b0]; ring]
      exact etaDiv_one_add_lt_one_sub hb0 (by dsimp [b0]; linarith)
    have hb_lt_x : 1 + b0 < T₀plus / Tq := lt_of_not_ge fun hle ↦ by
      rcases eq_or_lt_of_le hle with h | h
      · rw [h] at hlt; exact lt_irrefl _ hlt
      · exact absurd (etaDiv_strictMonoOn hx1.le (by rw [mem_Ici]; linarith) h) hlt.not_gt
    have hsum_gt : 2 < (T₀plus + T₀minus) / Tq := by
      rw [add_div]; dsimp [b0] at hb_lt_x; linarith
    linarith [(lt_div_iff₀ hTq).mp hsum_gt]
  let a := T₀plus - Tq; let b := Tq - T₀minus
  have ha : 0 < a := sub_pos.mpr hT₀plus_gt
  have hb : 0 < b := sub_pos.mpr hT₀minus_lt
  let estar := Tq * (a - b) / (a * b)
  have hestar_pos : 0 < estar := div_pos (mul_pos hTq (by dsimp [a, b]; linarith))
    (mul_pos ha hb)
  have hestar_lt : estar < 1 := by
    rw [div_lt_one (mul_pos ha hb)]
    linarith [show a * b - Tq * (a - b) = Tq ^ 2 - T₀plus * T₀minus by dsimp [a, b]; ring]
  let t0 := -(Real.log estar) / lam
  have ht0_pos : 0 < t0 := div_pos (neg_pos.mpr (Real.log_neg hestar_pos hestar_lt)) hlam
  have hprod_diff : ∀ t : ℝ, Tplus t * Tminus t - Tq ^ 2 =
      Real.exp (-lam * t) * (a * b) * (estar - Real.exp (-lam * t)) := fun t ↦ by
    dsimp [Tplus, Tminus, a, b, estar]; rw [isobaricTemp_def, isobaricTemp_def]
    field_simp [ha.ne', hb.ne']; ring
  have hcrit_iff : ∀ t : ℝ, Tplus t * Tminus t = Tq ^ 2 ↔ Real.exp (-lam * t) = estar :=
    fun t ↦ ⟨fun heq ↦ by
      have h0 : Real.exp (-lam * t) * (a * b) * (estar - Real.exp (-lam * t)) = 0 := by
        linarith [hprod_diff t]
      have hz := (mul_eq_zero.mp h0).resolve_left
        (mul_pos (Real.exp_pos (-lam * t)) (mul_pos ha hb)).ne'
      linarith,
    fun hexp ↦ by have h := hprod_diff t; rw [hexp, sub_self, mul_zero] at h; linarith⟩
  have ht0_crit : Tplus t0 * Tminus t0 = Tq ^ 2 := by
    rw [hcrit_iff, show -lam * t0 = Real.log estar by dsimp [t0]; field_simp [hlam.ne'],
      Real.exp_log hestar_pos]
  have huniq : ∃! tstar : ℝ, 0 < tstar ∧ Tplus tstar * Tminus tstar = Tq ^ 2 :=
    ⟨t0, ⟨ht0_pos, ht0_crit⟩, fun t ⟨_, ht⟩ ↦
      mul_left_cancel₀ (neg_ne_zero.mpr hlam.ne')
        (Real.exp_injective (by rw [(hcrit_iff t).mp ht, (hcrit_iff t0).mp ht0_crit]))⟩
  have hTp_pos : ∀ t, 0 < Tplus t := fun t ↦ hTq.trans (isobaricTemp_gt_of_gt hT₀plus_gt)
  have hTm_pos : ∀ t, 0 ≤ t → 0 < Tminus t := fun _ ht ↦
    isobaricTemp_pos_of_nonneg hTq hT₀minus_pos hlam.le ht
  have hmono_anti : ∀ tstar : ℝ, 0 < tstar → Tplus tstar * Tminus tstar = Tq ^ 2 →
      StrictMonoOn ΔD (Icc 0 tstar) ∧ StrictAntiOn ΔD (Ici tstar) := by
    intro tstar htstar_pos htstar_crit
    have hexp_star : Real.exp (-lam * tstar) = estar := (hcrit_iff tstar).mp htstar_crit
    have hΔD_deriv : ∀ t : ℝ, 0 ≤ t →
        HasDerivAt ΔD (deltaAvailDeriv c N₀ kB Tq lam T₀plus T₀minus t) t := fun t ht ↦
      (hasDerivAt_idealGasDeltaAvail c N₀ kB Tq lam T₀plus T₀minus t hTq (hTp_pos t)
        (hTm_pos t ht)).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦
          idealGasAvail_sub_eq_idealGasDeltaAvail c N₀ kB Tq hPq.ne' (Tplus τ) (Tminus τ))
    have hpre : ∀ t : ℝ, -lam * (c + 1) * N₀ * kB * (Tplus t - Tminus t) < 0 := fun t ↦ by
      have hdiff : 0 < Tplus t - Tminus t := by
        linarith [isobaricTemp_gt_of_gt (lam := lam) (t := t) hT₀plus_gt,
          isobaricTemp_lt_of_lt (lam := lam) (t := t) hT₀minus_lt]
      have hpos : 0 < lam * (c + 1) * N₀ * kB * (Tplus t - Tminus t) := by positivity
      linarith
    refine ⟨strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 tstar)
      (fun t ht ↦ (hΔD_deriv t ht.1).continuousAt.continuousWithinAt)
      (fun t ht ↦ by rw [interior_Icc] at ht; exact (hΔD_deriv t ht.1.le).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have hexp_gt : estar < Real.exp (-lam * t) := by
          rw [← hexp_star, Real.exp_lt_exp]
          exact mul_lt_mul_of_neg_left ht.2 (neg_lt_zero.mpr hlam)
        have hlt_tq : Tplus t * Tminus t < Tq ^ 2 := by
          linarith [hprod_diff t, mul_neg_of_pos_of_neg
            (mul_pos (Real.exp_pos (-lam * t)) (mul_pos ha hb)) (sub_neg.mpr hexp_gt)]
        exact mul_pos_of_neg_of_neg (hpre t)
          (by rwa [sub_neg, one_lt_div (mul_pos (hTp_pos t) (hTm_pos t ht.1.le))])),
      strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici tstar)
      (fun t ht ↦
        (hΔD_deriv t (htstar_pos.le.trans (mem_Ici.mp ht))).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht; exact (hΔD_deriv t (htstar_pos.le.trans ht.le)).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        have hexp_lt : Real.exp (-lam * t) < estar := by
          rw [← hexp_star, Real.exp_lt_exp]
          exact mul_lt_mul_of_neg_left (mem_Ioi.mp ht) (neg_lt_zero.mpr hlam)
        have hgt_tq : Tq ^ 2 < Tplus t * Tminus t := by
          linarith [hprod_diff t, mul_pos
            (mul_pos (Real.exp_pos (-lam * t)) (mul_pos ha hb)) (sub_pos.mpr hexp_lt)]
        exact mul_neg_of_neg_of_pos (hpre t)
          (by rwa [sub_pos, div_lt_one
            (mul_pos (hTp_pos t) (hTm_pos t (htstar_pos.le.trans ht.le)))]))⟩
  have htend : Tendsto ΔD atTop (𝓝 0) := by
    have hexp_tend : Tendsto (fun t ↦ Real.exp (-lam * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))
    have hTp_tend : Tendsto Tplus atTop (𝓝 Tq) := by
      simpa only [mul_zero, add_zero] using
        ((tendsto_const_nhds (x := Tq)).add (hexp_tend.const_mul (T₀plus - Tq))).congr fun t ↦
          (isobaricTemp_def Tq T₀plus lam t).symm
    have hTm_tend : Tendsto Tminus atTop (𝓝 Tq) := by
      simpa only [mul_zero, add_zero] using
        ((tendsto_const_nhds (x := Tq)).add (hexp_tend.const_mul (T₀minus - Tq))).congr fun t ↦
          (isobaricTemp_def Tq T₀minus lam t).symm
    have hlog_tend : Tendsto (fun t ↦ Real.log (Tplus t / Tminus t)) atTop (𝓝 0) := by
      have hdiv := hTp_tend.div hTm_tend hTq.ne'
      rw [div_self hTq.ne'] at hdiv
      simpa [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
    refine (show Tendsto (fun t ↦ (c + 1) * N₀ * kB *
        ((Tplus t - Tminus t) - Tq * Real.log (Tplus t / Tminus t))) atTop (𝓝 0) from by
      simpa using ((hTp_tend.sub hTm_tend).sub (hlog_tend.const_mul Tq)).const_mul
        ((c + 1) * N₀ * kB)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [← idealGasDeltaAvail_eq c N₀ kB Tq hTq (hTp_pos t) (hTm_pos t ht),
      ← idealGasAvail_sub_eq_idealGasDeltaAvail c N₀ kB Tq hPq.ne']
  have hpos_all : ∀ t : ℝ, 0 < t →
      idealGasAvail c N₀ kB Tq Pq (Tminus t) Pq < idealGasAvail c N₀ kB Tq Pq (Tplus t) Pq := by
    intro t ht; rw [← sub_pos]; change 0 < ΔD t
    have hΔD0 : ΔD 0 = 0 := by
      dsimp [ΔD, Tplus, Tminus]; rw [isobaricTemp_zero, isobaricTemp_zero, h_init, sub_self]
    rcases hmono_anti t0 ht0_pos ht0_crit with ⟨hmono, hanti⟩
    rcases le_or_gt t t0 with hle | hgt
    · rw [← hΔD0]; exact hmono ⟨le_rfl, ht0_pos.le⟩ ⟨ht.le, hle⟩ ht
    · have hs_nonneg : 0 ≤ ΔD (t + 1) := le_of_tendsto htend (by
        filter_upwards [eventually_ge_atTop (t + 1)] with u hu
        rcases eq_or_lt_of_le hu with rfl | hlt
        · exact le_rfl
        · exact (hanti (show t0 ≤ t + 1 by linarith) (show t0 ≤ u by linarith) hlt).le)
      have hdec := hanti hgt.le (show t0 ≤ t + 1 by linarith) (by linarith : t < t + 1)
      linarith
  exact ⟨⟨hprod_lt, hdiff_gt⟩, huniq, hmono_anti, htend, hpos_all⟩

/-- **Existence of thermodynamically equidistant states** at constant pressure. -/
theorem idealGas_equidistant_exists (c N₀ kB : ℝ) {Tq Pq T₀plus : ℝ}
    (hTq : 0 < Tq) (hPq : 0 < Pq) (hT₀plus_gt : Tq < T₀plus) :
    ∃ T₀minus : ℝ, 0 < T₀minus ∧ T₀minus < Tq ∧
      idealGasAvail c N₀ kB Tq Pq T₀plus Pq =
        idealGasAvail c N₀ kB Tq Pq T₀minus Pq := by
  let x := T₀plus / Tq
  have hx : 1 < x := (one_lt_div hTq).mpr hT₀plus_gt
  let v := etaDiv x
  have hv : 0 < v := by
    have h1 := etaDiv_strictMonoOn self_mem_Ici hx.le hx
    simp only [etaDiv, sub_self, Real.log_one] at h1; exact h1
  let y₀ := Real.exp (-(v + 1))
  have hy₀_pos : 0 < y₀ := Real.exp_pos _
  have hy₀_lt : y₀ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hfy₀ : v < etaDiv y₀ := by simp only [etaDiv, y₀, Real.log_exp]; linarith
  have hcont : ContinuousOn etaDiv (Icc y₀ 1) := fun _ hu ↦
    ((continuousAt_id.sub continuousAt_const).sub
      (Real.continuousAt_log (lt_of_lt_of_le hy₀_pos hu.1).ne')).continuousWithinAt
  rcases intermediate_value_Icc' hy₀_lt.le hcont (by
      simp only [etaDiv, sub_self, Real.log_one, mem_Icc]; exact ⟨hv.le, hfy₀.le⟩) with
    ⟨y, hy_mem, hy_eq⟩
  have hy_lt : y < 1 := by
    rcases eq_or_lt_of_le hy_mem.2 with rfl | hlt
    · exfalso; simp only [etaDiv, sub_self, Real.log_one] at hy_eq; linarith
    · exact hlt
  refine ⟨Tq * y, mul_pos hTq (lt_of_lt_of_le hy₀_pos hy_mem.1),
    (mul_lt_iff_lt_one_right hTq).mpr hy_lt, ?_⟩
  rw [idealGasAvail_isobaric c N₀ kB Tq hPq.ne', idealGasAvail_isobaric c N₀ kB Tq hPq.ne',
    show T₀plus - Tq - Tq * Real.log (T₀plus / Tq) = Tq * etaDiv x by
      dsimp [x, etaDiv]; field_simp [hTq.ne'],
    show Tq * y - Tq - Tq * Real.log (Tq * y / Tq) = Tq * etaDiv y by
      rw [show Tq * y / Tq = y by field_simp [hTq.ne']]; dsimp [etaDiv]; ring, hy_eq]

/-- **Non-vacuity check** for Proposition 1 on a monoatomic closed ideal gas (`c = 3 / 2`,
`N₀ = 1`, `k_B = 1`, `T_q = 300`, `P_q = 100`, `λ = 1`). -/
theorem idealGas_warming_faster_than_cooling_nonvacuous :
    ∃ T₀minus T₀plus : ℝ, 0 < T₀minus ∧ T₀minus < 300 ∧ 300 < T₀plus ∧
      idealGasAvail (3 / 2) 1 1 300 100 T₀plus 100 =
        idealGasAvail (3 / 2) 1 1 300 100 T₀minus 100 ∧
      ∀ t : ℝ, 0 < t →
        idealGasAvail (3 / 2) 1 1 300 100 (isobaricTemp 300 T₀minus 1 t) 100 <
          idealGasAvail (3 / 2) 1 1 300 100 (isobaricTemp 300 T₀plus 1 t) 100 := by
  rcases idealGas_equidistant_exists (3 / 2) 1 1 (Tq := 300) (Pq := 100) (T₀plus := 400)
    (by norm_num) (by norm_num) (by norm_num) with ⟨T₀minus, hm_pos, hm_lt, h_init⟩
  exact ⟨T₀minus, 400, hm_pos, hm_lt, by norm_num, h_init,
    (idealGas_warming_faster_than_cooling (c := 3 / 2) (N₀ := 1) (kB := 1) (Tq := 300)
      (Pq := 100) (lam := 1) (by norm_num) one_pos one_pos (by norm_num) (by norm_num)
      one_pos hm_pos hm_lt (by norm_num) h_init).2.2.2.2⟩

end IsobaricRelaxation

end Papers.arxiv_2402_14267
