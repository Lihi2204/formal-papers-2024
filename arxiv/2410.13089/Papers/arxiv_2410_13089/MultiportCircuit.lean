module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Gabriele Gradoni, Bruno
   Clerckx, "Physics-Compliant Modeling and Scaling Laws of Multi-RIS Aided Systems",
   arXiv:2410.13089 (v1), https://arxiv.org/abs/2410.13089v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13089.Defs

import Mathlib.Data.List.OfFn
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Multiport Reciprocity, Terminated Circuit Analysis, and Block Bidiagonal Inversion

This module proves the reciprocity characterization of Section II, the terminated multiport circuit
derivation of Equation (3), the single-hop blocking and block lower bidiagonal reductions of
Equations (6)–(8), Proposition 1, and the cascaded impedance-product channel formula (Equations
(12)–(13)) of Matteo Nerini, Gabriele Gradoni, and Bruno Clerckx, *"Physics-Compliant Modeling and
Scaling Laws of Multi-RIS Aided Systems"*, `arXiv:2410.13089v1`, under standard Lean axioms.

## Main declarations

* `isSymmetric_toMatrix_iff`: reciprocity characterization `net.toMatrixᵀ = net.toMatrix`.
* `channel_eq_of_circuit`, `existsUnique_circuit_solution`, `circuit_solution_voltages`:
  terminated multiport circuit derivation of `v_R = channelOfImpedance net ZI Z₀ * v_T` and
  existence/uniqueness of port currents for given source voltage `vS`.
* `channelOfImpedance_eq_sum`, `channelOfImpedance_eq_corner`, `zII_eq_blockLowerBidiagonal`,
  `risSumImpedance_eq_blockLowerBidiagonal`: double-sum expansion, single-hop corner reduction,
  and block lower bidiagonal form of `Z_II` and `Z_I + Z_II`.
* `proposition_one_blockLowerBidiagonal_inv`, `proposition_one_prodBlock_inv`,
  `inv_risSumImpedance_corner_eq`, `channelOfImpedance_eq_impedanceProduct`: closed-form inverse
  of complex block lower bidiagonal matrices, bottom-left inverse block `(Fin.last m, 0)` of
  `(Z_I + Z_II)⁻¹`, and cascaded impedance-product channel representation.

## Source correspondence

* `main.tex`, Section II (line 131, reciprocity): `isSymmetric_toMatrix_iff`.
* `main.tex`, Section III (lines 140–171, Fig. 1, Assumptions 1–2, Eq. (3) `\label{eq:H1}`):
  `channel_eq_of_circuit`, `existsUnique_circuit_solution`, `circuit_solution_voltages`.
* `main.tex`, Section III (lines 173–275, Assumptions 3–6, Eqs. (6)–(7) `\label{eq:H2}`, Eq. (8),
  Proposition 1 `\label{pro}` / Eq. (9) `\label{eq:M}` / Eqs. (10)–(11) `\label{eq:N}`,
  Eq. (12) `\label{eq:pro2}`, Eq. (13) `\label{eq:H3}`): `channelOfImpedance_eq_sum`,
  `channelOfImpedance_eq_corner`, `zII_eq_blockLowerBidiagonal`,
  `risSumImpedance_eq_blockLowerBidiagonal`, `proposition_one_blockLowerBidiagonal_inv`,
  `proposition_one_prodBlock_inv`, `inv_risSumImpedance_corner_eq`,
  `channelOfImpedance_eq_impedanceProduct`.

## Formalization Notes

None in the scope of this module (see `README.md#formalization-notes` for Section IV-A).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2410_13089

/-! ### 1. Multiport Reciprocity and Terminated Circuit Equations -/

section CircuitModel

/-- Reciprocity characterization for a multiport wireless channel: `net.toMatrix` is symmetric
(`Zᵀ = Z`) if and only if `z_TR = z_RT`, `z_TI = z_ITᵀ`, `z_IR = z_RIᵀ`, and `Z_IIᵀ = Z_II`. -/
theorem isSymmetric_toMatrix_iff {L N_I : ℕ} (net : MultiportNetwork L N_I) :
    net.toMatrixᵀ = net.toMatrix ↔
      net.zTR = net.zRT ∧ net.zTI = net.zITᵀ ∧ net.zIR = net.zRIᵀ ∧ net.ZIIᵀ = net.ZII := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using congr_fun (congr_fun h (Sum.inr (Sum.inr ()))) (Sum.inl ())
    · ext ⟨⟩ q
      simpa using (congr_fun (congr_fun h (Sum.inl ())) (Sum.inr (Sum.inl q))).symm
    · ext p ⟨⟩
      simpa using (congr_fun (congr_fun h (Sum.inr (Sum.inl p))) (Sum.inr (Sum.inr ()))).symm
    · ext p q
      simpa using congr_fun (congr_fun h (Sum.inr (Sum.inl p))) (Sum.inr (Sum.inl q))
  · rintro ⟨hTR, hTI, hIR, hII⟩
    ext p q
    rcases p with ⟨⟩ | ⟨p | ⟨⟩⟩ <;> rcases q with ⟨⟩ | ⟨q | ⟨⟩⟩
    · simp
    · simpa using (congr_fun (congr_fun hTI ()) q).symm
    · simpa using hTR.symm
    · simpa using congr_fun (congr_fun hTI ()) p
    · simpa using congr_fun (congr_fun hII p) q
    · simpa using (congr_fun (congr_fun hIR p) ()).symm
    · simpa using hTR
    · simpa using congr_fun (congr_fun hIR q) ()
    · simp

private lemma mulVec_unit_const {α : Type*} (M : Matrix α Unit ℂ) (c : ℂ) :
    M *ᵥ (fun _ ↦ c) = fun a ↦ M a () * c := by
  ext a
  simp [Matrix.mulVec]

private lemma unit_mulVec_unit {α : Type*} [Fintype α]
    (R : Matrix Unit α ℂ) (C : Matrix α Unit ℂ) (c : ℂ) :
    (R *ᵥ (C *ᵥ (fun _ ↦ c))) () = (R * C) () () * c := by
  rw [Matrix.mulVec_mulVec, mulVec_unit_const]

private lemma mulVec_toMatrix_inl {L N_I : ℕ} (net : MultiportNetwork L N_I)
    (i : PortIdx L N_I → ℂ) :
    (net.toMatrix *ᵥ i) (Sum.inl ()) =
      net.zTT * i (Sum.inl ()) +
        (net.zTI *ᵥ (fun p ↦ i (Sum.inr (Sum.inl p)))) () +
        net.zTR * i (Sum.inr (Sum.inr ())) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
    MultiportNetwork.toMatrix_inl_inl, MultiportNetwork.toMatrix_inl_inr_inl,
    MultiportNetwork.toMatrix_inl_inr_inr]
  ring

private lemma mulVec_toMatrix_inr_inl {L N_I : ℕ} (net : MultiportNetwork L N_I)
    (i : PortIdx L N_I → ℂ) (p : Fin L × Fin N_I) :
    (net.toMatrix *ᵥ i) (Sum.inr (Sum.inl p)) =
      (net.zIT *ᵥ (fun _ ↦ i (Sum.inl ()))) p +
        (net.ZII *ᵥ (fun q ↦ i (Sum.inr (Sum.inl q)))) p +
        (net.zIR *ᵥ (fun _ ↦ i (Sum.inr (Sum.inr ())))) p := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
    MultiportNetwork.toMatrix_inr_inl_inl, MultiportNetwork.toMatrix_inr_inl_inr_inl,
    MultiportNetwork.toMatrix_inr_inl_inr_inr]
  ring

private lemma mulVec_toMatrix_inr_inr {L N_I : ℕ} (net : MultiportNetwork L N_I)
    (i : PortIdx L N_I → ℂ) :
    (net.toMatrix *ᵥ i) (Sum.inr (Sum.inr ())) =
      net.zRT * i (Sum.inl ()) +
        (net.zRI *ᵥ (fun p ↦ i (Sum.inr (Sum.inl p)))) () +
        net.zRR * i (Sum.inr (Sum.inr ())) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
    MultiportNetwork.toMatrix_inr_inr_inl, MultiportNetwork.toMatrix_inr_inr_inr_inl,
    MultiportNetwork.toMatrix_inr_inr_inr_inr]
  ring

private lemma risCurrent_eq_of_circuit {L N_I : ℕ} (net : MultiportNetwork L N_I)
    (ZI : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ)
    (i : PortIdx L N_I → ℂ)
    (hRIS : (fun p ↦ (net.toMatrix *ᵥ i) (Sum.inr (Sum.inl p))) =
      -(risBlockDiagonal ZI) *ᵥ (fun p ↦ i (Sum.inr (Sum.inl p))))
    (hzIR : net.zIR = 0) (hUnit : IsUnit (risBlockDiagonal ZI + net.ZII)) :
    (fun p ↦ i (Sum.inr (Sum.inl p))) =
      -((risBlockDiagonal ZI + net.ZII)⁻¹ * net.zIT) *ᵥ (fun _ ↦ i (Sum.inl ())) := by
  let iI : Fin L × Fin N_I → ℂ := fun p ↦ i (Sum.inr (Sum.inl p))
  have hsum : (risBlockDiagonal ZI + net.ZII) *ᵥ iI = -(net.zIT *ᵥ (fun _ ↦ i (Sum.inl ()))) := by
    ext p
    have hp := congr_fun hRIS p
    rw [mulVec_toMatrix_inr_inl, hzIR, Matrix.zero_mulVec, Pi.zero_apply, add_zero,
      Matrix.neg_mulVec, Pi.neg_apply, eq_neg_iff_add_eq_zero] at hp
    rw [Matrix.add_mulVec, Pi.add_apply, Pi.neg_apply, eq_neg_iff_add_eq_zero]
    change ((risBlockDiagonal ZI *ᵥ iI) p + (net.ZII *ᵥ iI) p) +
      (net.zIT *ᵥ (fun _ ↦ i (Sum.inl ()))) p = 0
    rw [add_comm ((risBlockDiagonal ZI *ᵥ iI) p), add_comm _ ((net.zIT *ᵥ _) p), ← add_assoc]
    exact hp
  have hdet : IsUnit (risBlockDiagonal ZI + net.ZII).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  calc
    iI = ((risBlockDiagonal ZI + net.ZII)⁻¹ * (risBlockDiagonal ZI + net.ZII)) *ᵥ iI := by
      rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    _ = (risBlockDiagonal ZI + net.ZII)⁻¹ *ᵥ ((risBlockDiagonal ZI + net.ZII) *ᵥ iI) := by
      rw [Matrix.mulVec_mulVec]
    _ = (risBlockDiagonal ZI + net.ZII)⁻¹ *ᵥ (-(net.zIT *ᵥ (fun _ ↦ i (Sum.inl ())))) := by
      rw [hsum]
    _ = -((risBlockDiagonal ZI + net.ZII)⁻¹ * net.zIT) *ᵥ (fun _ ↦ i (Sum.inl ())) := by
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.neg_mulVec]

/-- For any port voltages `v` and currents `i` satisfying Ohm's law `net.toMatrix *ᵥ i = v`, the
RIS load relation `v_I = -Z_I *ᵥ i_I`, and the receiver load relation `v_R = -Z₀ * i_R` under
unilateral and matched transmitter/receiver conditions with `Z₀ ≠ 0` and invertible `Z_I + Z_II`,
the receiver voltage satisfies `v_R = channelOfImpedance net ZI Z₀ * v_T`. -/
theorem channel_eq_of_circuit {L N_I : ℕ} (net : MultiportNetwork L N_I)
    (ZI : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) (Z₀ : ℂ)
    (v i : PortIdx L N_I → ℂ)
    (hOhm : net.toMatrix *ᵥ i = v)
    (hRIS : (fun p ↦ v (Sum.inr (Sum.inl p))) =
      -(risBlockDiagonal ZI) *ᵥ (fun p ↦ i (Sum.inr (Sum.inl p))))
    (hRx : v (Sum.inr (Sum.inr ())) = -Z₀ * i (Sum.inr (Sum.inr ())))
    (hUni : IsUnilateralTxRx net) (hMatch : IsMatchedTxRx net Z₀)
    (hZ₀ : Z₀ ≠ 0) (hUnit : IsUnit (risBlockDiagonal ZI + net.ZII)) :
    v (Sum.inr (Sum.inr ())) = channelOfImpedance net ZI Z₀ * v (Sum.inl ()) := by
  rcases isUnilateralTxRx_iff net |>.mp hUni with ⟨hzTI, hzTR, hzIR⟩
  rcases isMatchedTxRx_iff net Z₀ |>.mp hMatch with ⟨hzTT, hzRR⟩
  have hTx : v (Sum.inl ()) = Z₀ * i (Sum.inl ()) := by
    have h0 := congr_fun hOhm (Sum.inl ())
    rw [mulVec_toMatrix_inl, hzTI, hzTR, hzTT, Matrix.zero_mulVec] at h0
    simpa using h0.symm
  have hRIS' : (fun p ↦ (net.toMatrix *ᵥ i) (Sum.inr (Sum.inl p))) =
      -(risBlockDiagonal ZI) *ᵥ (fun p ↦ i (Sum.inr (Sum.inl p))) := by
    simpa [hOhm] using hRIS
  have hiI := risCurrent_eq_of_circuit net ZI i hRIS' hzIR hUnit
  have hRxOhm : v (Sum.inr (Sum.inr ())) =
      net.zRT * i (Sum.inl ()) + (net.zRI *ᵥ (fun p ↦ i (Sum.inr (Sum.inl p)))) () +
        Z₀ * i (Sum.inr (Sum.inr ())) := by
    have h0 := congr_fun hOhm (Sum.inr (Sum.inr ()))
    rw [mulVec_toMatrix_inr_inr, hzRR] at h0
    exact h0.symm
  have hRI_eval : (net.zRI *ᵥ (fun p ↦ i (Sum.inr (Sum.inl p)))) () =
      -(net.zRI * (risBlockDiagonal ZI + net.ZII)⁻¹ * net.zIT) () () * i (Sum.inl ()) := by
    rw [hiI, Matrix.neg_mulVec, Matrix.mulVec_neg, Pi.neg_apply,
      unit_mulVec_unit net.zRI ((risBlockDiagonal ZI + net.ZII)⁻¹ * net.zIT) (i (Sum.inl ())),
      Matrix.mul_assoc]
    ring
  have h2vR : 2 * v (Sum.inr (Sum.inr ())) =
      (net.zRT - (net.zRI * (risBlockDiagonal ZI + net.ZII)⁻¹ * net.zIT) () ()) *
        i (Sum.inl ()) := by
    rw [hRI_eval] at hRxOhm
    linear_combination hRxOhm + hRx
  rw [channelOfImpedance_def, hTx]
  have h2Z₀ : 2 * Z₀ ≠ 0 := mul_ne_zero two_ne_zero hZ₀
  calc
    v (Sum.inr (Sum.inr ()))
        = 2⁻¹ * (2 * v (Sum.inr (Sum.inr ()))) := by ring
    _ = 2⁻¹ * ((net.zRT - (net.zRI * (risBlockDiagonal ZI + net.ZII)⁻¹ * net.zIT) () ()) *
          i (Sum.inl ())) := by rw [h2vR]
    _ = ((2 * Z₀)⁻¹ * (net.zRT - (net.zRI * (risBlockDiagonal ZI + net.ZII)⁻¹ * net.zIT) () ())) *
          (Z₀ * i (Sum.inl ())) := by
        field_simp [hZ₀, h2Z₀]

/-- Existence and uniqueness of port currents solving Ohm's law with transmitter series source
voltage `vS` and source impedance `Z₀`, RIS load `Z_I`, and receiver load `Z₀` under unilateral
and matched transmitter/receiver conditions with `Z₀ ≠ 0` and invertible `Z_I + Z_II`. -/
theorem existsUnique_circuit_solution {L N_I : ℕ} (net : MultiportNetwork L N_I)
    (ZI : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) (Z₀ vS : ℂ)
    (hUni : IsUnilateralTxRx net) (hMatch : IsMatchedTxRx net Z₀)
    (hZ₀ : Z₀ ≠ 0) (hUnit : IsUnit (risBlockDiagonal ZI + net.ZII)) :
    ∃! i : PortIdx L N_I → ℂ,
      (net.toMatrix *ᵥ i) (Sum.inl ()) = vS - Z₀ * i (Sum.inl ()) ∧
      (fun p ↦ (net.toMatrix *ᵥ i) (Sum.inr (Sum.inl p))) =
        -(risBlockDiagonal ZI) *ᵥ (fun p ↦ i (Sum.inr (Sum.inl p))) ∧
      (net.toMatrix *ᵥ i) (Sum.inr (Sum.inr ())) = -Z₀ * i (Sum.inr (Sum.inr ())) := by
  rcases isUnilateralTxRx_iff net |>.mp hUni with ⟨hzTI, hzTR, hzIR⟩
  rcases isMatchedTxRx_iff net Z₀ |>.mp hMatch with ⟨hzTT, hzRR⟩
  have h2Z₀ : 2 * Z₀ ≠ 0 := mul_ne_zero two_ne_zero hZ₀
  let iT : ℂ := (2 * Z₀)⁻¹ * vS
  let iI : Fin L × Fin N_I → ℂ :=
    -((risBlockDiagonal ZI + net.ZII)⁻¹ * net.zIT) *ᵥ (fun _ ↦ iT)
  let iR : ℂ := -(2 * Z₀)⁻¹ * (net.zRT * iT + (net.zRI *ᵥ iI) ())
  let iSol : PortIdx L N_I → ℂ := fun p ↦ match p with
    | Sum.inl () => iT
    | Sum.inr (Sum.inl q) => iI q
    | Sum.inr (Sum.inr ()) => iR
  refine ⟨iSol, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [mulVec_toMatrix_inl, hzTI, hzTR, hzTT, Matrix.zero_mulVec]
    simp only [iSol, Pi.zero_apply, add_zero, zero_mul, iT]
    field_simp [h2Z₀]
    ring
  · ext p
    rw [mulVec_toMatrix_inr_inl, hzIR, Matrix.zero_mulVec, Pi.zero_apply, add_zero]
    have hiI_eq : (risBlockDiagonal ZI + net.ZII) *ᵥ iI = -(net.zIT *ᵥ (fun _ ↦ iT)) := by
      have hdet : IsUnit (risBlockDiagonal ZI + net.ZII).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp hUnit
      calc
        (risBlockDiagonal ZI + net.ZII) *ᵥ iI
            = (risBlockDiagonal ZI + net.ZII) *ᵥ
                (-((risBlockDiagonal ZI + net.ZII)⁻¹ *ᵥ (net.zIT *ᵥ (fun _ ↦ iT)))) := by
              simp [iI, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
        _ = -(((risBlockDiagonal ZI + net.ZII) * (risBlockDiagonal ZI + net.ZII)⁻¹) *ᵥ
              (net.zIT *ᵥ (fun _ ↦ iT))) := by
              rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec]
        _ = -(net.zIT *ᵥ (fun _ ↦ iT)) := by
              rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have hp := congr_fun hiI_eq p
    simp only [Matrix.add_mulVec, Pi.add_apply, Pi.neg_apply, Matrix.neg_mulVec] at hp ⊢
    change (net.zIT *ᵥ (fun _ ↦ iT)) p + (net.ZII *ᵥ iI) p = -((risBlockDiagonal ZI *ᵥ iI) p)
    linear_combination hp
  · rw [mulVec_toMatrix_inr_inr, hzRR]
    change net.zRT * iT + (net.zRI *ᵥ iI) () + Z₀ * iR = -Z₀ * iR
    simp only [iR]
    field_simp [h2Z₀]
    ring
  · rintro i' ⟨h1, h2, h3⟩
    have hiT' : i' (Sum.inl ()) = iT := by
      rw [mulVec_toMatrix_inl, hzTI, hzTR, hzTT, Matrix.zero_mulVec] at h1
      simp only [Pi.zero_apply, add_zero, zero_mul] at h1
      have h2eq : (2 * Z₀) * i' (Sum.inl ()) = vS := by linear_combination h1
      calc
        i' (Sum.inl ()) = (2 * Z₀)⁻¹ * ((2 * Z₀) * i' (Sum.inl ())) := by
          field_simp [h2Z₀]
        _ = iT := by rw [h2eq]
    have hiI' : (fun p ↦ i' (Sum.inr (Sum.inl p))) = iI := by
      rw [risCurrent_eq_of_circuit net ZI i' h2 hzIR hUnit, hiT']
    have hiR' : i' (Sum.inr (Sum.inr ())) = iR := by
      rw [mulVec_toMatrix_inr_inr, hzRR, hiT', hiI'] at h3
      have h2eq : (2 * Z₀) * i' (Sum.inr (Sum.inr ())) =
          -(net.zRT * iT + (net.zRI *ᵥ iI) ()) := by
        linear_combination h3
      calc
        i' (Sum.inr (Sum.inr ())) = (2 * Z₀)⁻¹ * ((2 * Z₀) * i' (Sum.inr (Sum.inr ()))) := by
          field_simp [h2Z₀]
        _ = iR := by rw [h2eq]; ring
    ext p
    rcases p with ⟨⟩ | ⟨q | ⟨⟩⟩
    · exact hiT'
    · exact congr_fun hiI' q
    · exact hiR'

/-- On any solution of the terminated multiport circuit with transmitter source voltage `vS`,
source/load impedance `Z₀ ≠ 0`, and invertible `Z_I + Z_II` under unilateral and matched
transmitter/receiver conditions, `v_T = vS / 2` and `v_R = channelOfImpedance net ZI Z₀ * v_T`. -/
theorem circuit_solution_voltages {L N_I : ℕ} (net : MultiportNetwork L N_I)
    (ZI : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) (Z₀ vS : ℂ)
    (v i : PortIdx L N_I → ℂ)
    (hOhm : net.toMatrix *ᵥ i = v)
    (hTx : v (Sum.inl ()) = vS - Z₀ * i (Sum.inl ()))
    (hRIS : (fun p ↦ v (Sum.inr (Sum.inl p))) =
      -(risBlockDiagonal ZI) *ᵥ (fun p ↦ i (Sum.inr (Sum.inl p))))
    (hRx : v (Sum.inr (Sum.inr ())) = -Z₀ * i (Sum.inr (Sum.inr ())))
    (hUni : IsUnilateralTxRx net) (hMatch : IsMatchedTxRx net Z₀)
    (hZ₀ : Z₀ ≠ 0) (hUnit : IsUnit (risBlockDiagonal ZI + net.ZII)) :
    v (Sum.inl ()) = vS / 2 ∧
      v (Sum.inr (Sum.inr ())) = channelOfImpedance net ZI Z₀ * v (Sum.inl ()) := by
  refine ⟨?_, channel_eq_of_circuit net ZI Z₀ v i hOhm hRIS hRx hUni hMatch hZ₀ hUnit⟩
  rcases isUnilateralTxRx_iff net |>.mp hUni with ⟨hzTI, hzTR, _⟩
  rcases isMatchedTxRx_iff net Z₀ |>.mp hMatch with ⟨hzTT, _⟩
  have h0 := congr_fun hOhm (Sum.inl ())
  rw [mulVec_toMatrix_inl, hzTI, hzTR, hzTT, Matrix.zero_mulVec] at h0
  simp only [Pi.zero_apply, add_zero, zero_mul] at h0
  have h2v : 2 * v (Sum.inl ()) = vS := by linear_combination hTx - h0
  linear_combination h2v / 2

end CircuitModel

/-! ### 2. Multi-Hop Blocking, Block Bidiagonal Reduction, and Inverse Formula -/

section MultiHopReduction

/-- Expansion of `channelOfImpedance` as a double sum over the `L × L` RIS sub-blocks of
`(Z_I + Z_II)⁻¹`. -/
theorem channelOfImpedance_eq_sum {L N_I : ℕ} (net : MultiportNetwork L N_I)
    (ZI : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) (Z₀ : ℂ) :
    channelOfImpedance net ZI Z₀ =
      (2 * Z₀)⁻¹ * (net.zRT - ∑ i : Fin L, ∑ j : Fin L,
        (net.risToRxBlock i * (risBlockDiagonal ZI + net.ZII)⁻¹.prodBlock i j *
          net.txToRisBlock j) () ()) := by
  rw [channelOfImpedance_def]
  congr 2
  let Y := (risBlockDiagonal ZI + net.ZII)⁻¹
  have h1 : (net.zRI * Y * net.zIT) () () =
      ∑ j : Fin L, ∑ b : Fin N_I,
        (∑ i : Fin L, ∑ a : Fin N_I, net.zRI () (i, a) * Y (i, a) (j, b)) *
          net.zIT (j, b) () := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have h2 : ∀ i j : Fin L,
      (net.risToRxBlock i * Y.prodBlock i j * net.txToRisBlock j) () () =
        ∑ b : Fin N_I, ∑ a : Fin N_I,
          net.zRI () (i, a) * Y (i, a) (j, b) * net.zIT (j, b) () := by
    intro i j
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    simp
  rw [h1, Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h2 i j]
  have hL :
      (∑ j : Fin L, ∑ b : Fin N_I,
        (∑ i : Fin L, ∑ a : Fin N_I, net.zRI () (i, a) * Y (i, a) (j, b)) *
          net.zIT (j, b) ()) =
      ∑ j : Fin L, ∑ i : Fin L, ∑ b : Fin N_I, ∑ a : Fin N_I,
        net.zRI () (i, a) * Y (i, a) (j, b) * net.zIT (j, b) () := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hL, Finset.sum_comm]

/-- Under `IsSingleHopBlocked`, `channelOfImpedance` reduces to the single bottom-left block
`(Fin.last m, 0)` of `(Z_I + Z_II)⁻¹`. -/
theorem channelOfImpedance_eq_corner {m N_I : ℕ} (net : MultiportNetwork (m + 1) N_I)
    (ZI : Fin (m + 1) → Matrix (Fin N_I) (Fin N_I) ℂ) (Z₀ : ℂ)
    (hBlock : IsSingleHopBlocked net) :
    channelOfImpedance net ZI Z₀ =
      -(2 * Z₀)⁻¹ *
        (net.risToRxBlock (Fin.last m) *
          (risBlockDiagonal ZI + net.ZII)⁻¹.prodBlock (Fin.last m) 0 *
          net.txToRisBlock 0) () () := by
  rcases isSingleHopBlocked_iff net |>.mp hBlock with ⟨hTx, hRx, hzRT⟩
  rw [channelOfImpedance_eq_sum, hzRT]
  let Y := (risBlockDiagonal ZI + net.ZII)⁻¹
  have hsum :
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (net.risToRxBlock i * Y.prodBlock i j * net.txToRisBlock j) () ()) =
      (net.risToRxBlock (Fin.last m) * Y.prodBlock (Fin.last m) 0 *
        net.txToRisBlock 0) () () := by
    rw [Finset.sum_eq_single (Fin.last m)]
    · rw [Finset.sum_eq_single 0]
      · intro j _ hj
        rw [hTx j hj, Matrix.mul_zero, Matrix.zero_apply]
      · intro h0
        exact False.elim (h0 (Finset.mem_univ 0))
    · intro i _ hi
      rw [hRx i hi]
      simp
    · intro hlast
      exact False.elim (hlast (Finset.mem_univ (Fin.last m)))
  rw [hsum]
  ring

/-- Under unilateral, nearest-neighbor, and matched uncoupled RIS conditions, `net.ZII` is block
lower bidiagonal with diagonal blocks `Z₀ • 1` and subdiagonal blocks `Z_{ℓ,ℓ-1}`. -/
theorem zII_eq_blockLowerBidiagonal {L N_I : ℕ} (net : MultiportNetwork L N_I) (Z₀ : ℂ)
    (hUniRIS : IsUnilateralRIS net) (hNN : IsNearestNeighborRIS net)
    (hMatchRIS : IsMatchedUncoupledRIS net Z₀) :
    net.ZII =
      Matrix.blockLowerBidiagonal (fun _ ↦ Z₀ • 1)
        (fun ℓ ↦ if h : 0 < ℓ.1 then net.risSubBlock ℓ ⟨ℓ.1 - 1, by omega⟩ else 0) := by
  rw [isUnilateralRIS_iff] at hUniRIS
  rw [isNearestNeighborRIS_iff] at hNN
  rw [isMatchedUncoupledRIS_iff] at hMatchRIS
  apply Matrix.ext_prodBlock
  intro i j
  rw [← MultiportNetwork.risSubBlock_def]
  by_cases h1 : i = j
  · subst h1
    simp [hMatchRIS i]
  · by_cases h2 : i.1 = j.1 + 1
    · have hj_eq : (⟨i.1 - 1, by omega⟩ : Fin L) = j := Fin.ext (by dsimp; omega)
      rw [Matrix.prodBlock_blockLowerBidiagonal_of_succ _ _ h2]
      split_ifs
      · rw [hj_eq]
      · omega
    · rw [Matrix.prodBlock_blockLowerBidiagonal_of_ne _ _ h1 h2]
      have hval : i.1 ≠ j.1 := Fin.val_ne_of_ne h1
      rcases lt_or_gt_of_ne hval with hlt | hgt
      · exact hUniRIS i j hlt
      · exact hNN i j (by omega)

/-- Under unilateral, nearest-neighbor, and matched uncoupled RIS conditions, `Z_I + Z_II` is
block lower bidiagonal with diagonal blocks `Z_{I,ℓ} + Z₀ • 1` and subdiagonal blocks
`Z_{ℓ,ℓ-1}`. -/
theorem risSumImpedance_eq_blockLowerBidiagonal {L N_I : ℕ} (net : MultiportNetwork L N_I)
    (ZI : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) (Z₀ : ℂ)
    (hUniRIS : IsUnilateralRIS net) (hNN : IsNearestNeighborRIS net)
    (hMatchRIS : IsMatchedUncoupledRIS net Z₀) :
    risBlockDiagonal ZI + net.ZII =
      Matrix.blockLowerBidiagonal (fun ℓ ↦ ZI ℓ + Z₀ • 1)
        (fun ℓ ↦ if h : 0 < ℓ.1 then net.risSubBlock ℓ ⟨ℓ.1 - 1, by omega⟩ else 0) := by
  rw [isUnilateralRIS_iff] at hUniRIS
  rw [isNearestNeighborRIS_iff] at hNN
  rw [isMatchedUncoupledRIS_iff] at hMatchRIS
  apply Matrix.ext_prodBlock
  intro i j
  rw [Matrix.prodBlock_add, prodBlock_risBlockDiagonal, ← MultiportNetwork.risSubBlock_def]
  by_cases h1 : i = j
  · subst h1
    simp [hMatchRIS i]
  · simp only [h1, ↓reduceIte, zero_add]
    by_cases h2 : i.1 = j.1 + 1
    · have hj_eq : (⟨i.1 - 1, by omega⟩ : Fin L) = j := Fin.ext (by dsimp; omega)
      rw [Matrix.prodBlock_blockLowerBidiagonal_of_succ _ _ h2]
      split_ifs
      · rw [hj_eq]
      · omega
    · rw [Matrix.prodBlock_blockLowerBidiagonal_of_ne _ _ h1 h2]
      have hval : i.1 ≠ j.1 := Fin.val_ne_of_ne h1
      rcases lt_or_gt_of_ne hval with hlt | hgt
      · exact hUniRIS i j hlt
      · exact hNN i j (by omega)

/-- Closed-form inverse of a complex block lower bidiagonal matrix with invertible diagonal blocks
`D ℓ` in terms of `Matrix.blockLowerBidiagonalInv`. -/
theorem proposition_one_blockLowerBidiagonal_inv {L N : ℕ}
    (D S : Fin L → Matrix (Fin N) (Fin N) ℂ) (hD : ∀ ℓ, IsUnit (D ℓ)) :
    (Matrix.blockLowerBidiagonal D S)⁻¹ =
      Matrix.blockLowerBidiagonalInv (fun ℓ ↦ (D ℓ)⁻¹) S :=
  Matrix.inv_blockLowerBidiagonal D S hD

/-- Explicit block-entry formula for the inverse of a complex block lower bidiagonal matrix with
invertible diagonal blocks: zero above the diagonal, `(D i)⁻¹` on the diagonal, and the signed
descending non-commutative product `(-1)^(i - j) • ((D i)⁻¹ * ∏_{k=i}^{j+1} (S_k * D_{k-1}⁻¹))`
below the diagonal. -/
theorem proposition_one_prodBlock_inv {L N : ℕ}
    (D S : Fin L → Matrix (Fin N) (Fin N) ℂ) (hD : ∀ ℓ, IsUnit (D ℓ)) (i j : Fin L) :
    (Matrix.blockLowerBidiagonal D S)⁻¹.prodBlock i j =
      if i < j then (0 : Matrix (Fin N) (Fin N) ℂ)
      else if i = j then (D i)⁻¹
      else (-1 : ℂ) ^ (i.1 - j.1) •
        ((D i)⁻¹ *
          (List.ofFn fun k : Fin (i.1 - j.1) ↦
            S ⟨i.1 - k, by omega⟩ * (D ⟨i.1 - k - 1, by omega⟩)⁻¹).prod) := by
  rw [proposition_one_blockLowerBidiagonal_inv D S hD]
  by_cases hlt : i < j
  · simp only [hlt, ↓reduceIte]
    exact Matrix.prodBlock_blockLowerBidiagonalInv_of_lt (fun ℓ ↦ (D ℓ)⁻¹) S hlt
  · simp only [hlt, ↓reduceIte]
    by_cases heq : i = j
    · subst heq
      simp only [↓reduceIte]
      exact Matrix.prodBlock_blockLowerBidiagonalInv_self (fun ℓ ↦ (D ℓ)⁻¹) S i
    · simp only [heq, ↓reduceIte]
      have hle : j ≤ i := not_lt.mp hlt
      rw [Matrix.prodBlock_blockLowerBidiagonalInv_of_le (fun ℓ ↦ (D ℓ)⁻¹) S hle,
        Matrix.blockBidiagChain_eq_mul_listProd (fun ℓ ↦ (D ℓ)⁻¹) S (Fin.mk_le_mk.mp hle) i.2]

/-- Closed-form bottom-left block `(Fin.last m, 0)` of `(Z_I + Z_II)⁻¹` under unilateral,
nearest-neighbor, and matched uncoupled RIS conditions with invertible `Z_{I,ℓ} + Z₀ • 1`. -/
theorem inv_risSumImpedance_corner_eq {m N_I : ℕ} (net : MultiportNetwork (m + 1) N_I)
    (ZI : Fin (m + 1) → Matrix (Fin N_I) (Fin N_I) ℂ) (Z₀ : ℂ)
    (hUniRIS : IsUnilateralRIS net) (hNN : IsNearestNeighborRIS net)
    (hMatchRIS : IsMatchedUncoupledRIS net Z₀)
    (hUnit : ∀ ℓ : Fin (m + 1), IsUnit (ZI ℓ + Z₀ • 1)) :
    (risBlockDiagonal ZI + net.ZII)⁻¹.prodBlock (Fin.last m) 0 =
      (-1 : ℂ) ^ m •
        ((ZI (Fin.last m) + Z₀ • 1)⁻¹ *
          (List.ofFn fun k : Fin m ↦
            net.risSubBlock ⟨m - k, by omega⟩ ⟨m - k - 1, by omega⟩ *
              (ZI ⟨m - k - 1, by omega⟩ + Z₀ • 1)⁻¹).prod) := by
  rw [risSumImpedance_eq_blockLowerBidiagonal net ZI Z₀ hUniRIS hNN hMatchRIS,
    Matrix.prodBlock_inv_blockLowerBidiagonal_last_zero_eq_listProd _ _ hUnit]
  congr 4
  funext k
  have hk := k.isLt
  split_ifs with hpos
  · rfl
  · dsimp at hpos
    omega

/-- Closed-form cascaded impedance-product formula for `channelOfImpedance` under single-hop
blocking and unilateral, nearest-neighbor, matched uncoupled RIS conditions. -/
theorem channelOfImpedance_eq_impedanceProduct {m N_I : ℕ}
    (net : MultiportNetwork (m + 1) N_I)
    (ZI : Fin (m + 1) → Matrix (Fin N_I) (Fin N_I) ℂ) (Z₀ : ℂ)
    (hBlock : IsSingleHopBlocked net) (hUniRIS : IsUnilateralRIS net)
    (hNN : IsNearestNeighborRIS net) (hMatchRIS : IsMatchedUncoupledRIS net Z₀)
    (hUnit : ∀ ℓ : Fin (m + 1), IsUnit (ZI ℓ + Z₀ • 1)) :
    channelOfImpedance net ZI Z₀ =
      -((-1 : ℂ) ^ m / (2 * Z₀)) *
        (net.risToRxBlock (Fin.last m) * (ZI (Fin.last m) + Z₀ • 1)⁻¹ *
          (List.ofFn fun k : Fin m ↦
            net.risSubBlock ⟨m - k, by omega⟩ ⟨m - k - 1, by omega⟩ *
              (ZI ⟨m - k - 1, by omega⟩ + Z₀ • 1)⁻¹).prod *
          net.txToRisBlock 0) () () := by
  rw [channelOfImpedance_eq_corner net ZI Z₀ hBlock,
    inv_risSumImpedance_corner_eq net ZI Z₀ hUniRIS hNN hMatchRIS hUnit,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.mul_assoc]
  ring

end MultiHopReduction

end Papers.arxiv_2410_13089
