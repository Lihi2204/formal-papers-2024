module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. F. Lozano, I. Ledoino, B. J. Plohr, D.
   Marchesin, "Structure of undercompressive shock waves in three-phase flow in porous media",
   arXiv:2412.04439, https://arxiv.org/abs/2412.04439. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_04439.PhaseSymmetries

import Mathlib.Tactic.FieldSimp

/-!
# Off-Line Hugoniot Parameterization and Mixed-Contact Cubic Reduction

Formalizes the algebraic off-line Rankine–Hugoniot parameterization and cubic double-root
reduction used in the proof of Lemma `lemm:MixedContact` in Section 4.3 of `arXiv:2412.04439`:

1. **Off-line state parameterization**: `offLineState` and exact identities for `satGas`,
   `totalMobility`, characteristic determinant/trace of `coreyJacobian`, and the Rankine–Hugoniot
   difference and sum combinations relative to `invState .gas s`.
2. **Reduced cubic and derivative**: `cubicG`, `cubicGDeriv`, and the exact reduction showing any
   off-line mixed double contact conjugate of `invState .gas s` yields a simultaneous nonzero root
   `d ∈ (-1, 1)` (`offLine_double_root_of_mixedContact`).
3. **Obstructions for `(ν_G^-)^2 / ν_G > 8`**: ruling out same-line mixed double contact
   (`no_same_line_mixed_gt_sUmbilic`) and simultaneous roots of `cubicG` and `cubicGDeriv` in the
   regime `(μ_o - μ_w)^2 > 8 μ_g (μ_w + μ_o)` (`no_double_root_cubicG_of_gt`).

## Main declarations

* `offLineState`, `satGas_offLineState`, `totalMobility_offLineState`,
  `slowSpeed_eq_iff_det_zero_trace`, `coreyJacobian_offLineState_det_trace`,
  `offLine_rh_identities`.
* `cubicG`, `cubicGDeriv`, `cubicG_eq_from_sigma`, `cubicG_deriv_eq1_identity`.
* `no_same_line_mixed_gt_sUmbilic`, `offLine_double_root_of_mixedContact`,
  `no_double_root_cubicG_of_gt`.

## Source correspondence

* `main.tex` Section 4.3 (`lemm:MixedContact`, algebraic cubic
  reduction for off-line mixed double contact along `[G, D]`).
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped Matrix

namespace Papers.arxiv_2412_04439

/-! ### 1. Off-Line Hugoniot Parameterization and Identities -/

section OffLineParameterization

/-- Parameterized off-line state `U(d, t)` with `U_w = μ_w(1 + d) / K`, `U_o = μ_o(1 - d) / K`,
where `K = (μ_w + μ_o) - (μ_o - μ_w) d + μ_g t`. -/
def offLineState (μw μo μg d t : ℝ) : Fin 2 → ℝ :=
  let K := (μw + μo) - (μo - μw) * d + μg * t
  ![μw * (1 + d) / K, μo * (1 - d) / K]

/-- Definitional unfolding of `offLineState`. -/
lemma offLineState_def (μw μo μg d t : ℝ) :
    offLineState μw μo μg d t =
      let K := (μw + μo) - (μo - μw) * d + μg * t
      ![μw * (1 + d) / K, μo * (1 - d) / K] := (rfl)

/-- Pointwise formula for `offLineState`. -/
lemma offLineState_apply (μw μo μg d t : ℝ) :
    offLineState μw μo μg d t =
      ![μw * (1 + d) / ((μw + μo) - (μo - μw) * d + μg * t),
        μo * (1 - d) / ((μw + μo) - (μo - μw) * d + μg * t)] := (rfl)

/-- Zero-coordinate evaluation of `offLineState`. -/
@[simp] lemma offLineState_zero (μw μo μg d t : ℝ) :
    offLineState μw μo μg d t 0 =
      μw * (1 + d) / ((μw + μo) - (μo - μw) * d + μg * t) := (rfl)

/-- One-coordinate evaluation of `offLineState`. -/
@[simp] lemma offLineState_one (μw μo μg d t : ℝ) :
    offLineState μw μo μg d t 1 =
      μo * (1 - d) / ((μw + μo) - (μo - μw) * d + μg * t) := (rfl)

/-- Gas saturation `satGas` evaluated at `offLineState`. -/
lemma satGas_offLineState {μw μo μg d t : ℝ}
    (hK : (μw + μo) - (μo - μw) * d + μg * t ≠ 0) :
    satGas (offLineState μw μo μg d t) =
      μg * t / ((μw + μo) - (μo - μw) * d + μg * t) := by
  set K := (μw + μo) - (μo - μw) * d + μg * t
  rw [satGas_apply, offLineState_zero, offLineState_one]
  change 1 - μw * (1 + d) / K - μo * (1 - d) / K = μg * t / K
  field_simp [hK]; dsimp [K]; ring

/-- Total mobility evaluated at `offLineState`. -/
lemma totalMobility_offLineState {μw μo μg d t : ℝ}
    (hK : (μw + μo) - (μo - μw) * d + μg * t ≠ 0) :
    totalMobility μw μo μg (offLineState μw μo μg d t) =
      (μw * (1 + d) ^ 2 + μo * (1 - d) ^ 2 + μg * t ^ 2) /
        ((μw + μo) - (μo - μw) * d + μg * t) ^ 2 := by
  set K := (μw + μo) - (μo - μw) * d + μg * t
  rw [totalMobility_apply, satGas_offLineState hK, offLineState_zero, offLineState_one]
  change (μw * (1 + d) / K) ^ 2 / μw + (μo * (1 - d) / K) ^ 2 / μo + (μg * t / K) ^ 2 / μg =
    (μw * (1 + d) ^ 2 + μo * (1 - d) ^ 2 + μg * t ^ 2) / K ^ 2
  field_simp [hK]

/-- Equivalence `λ_s(U) = σ` with `det(DF(U) - σ I) = 0` and `0 ≤ tr(DF(U)) - 2 σ`. -/
lemma slowSpeed_eq_iff_det_zero_trace {μw μo μg σ : ℝ} {U : Fin 2 → ℝ}
    (hdisc : 0 ≤ jacDiscr μw μo μg U) :
    slowSpeed μw μo μg U = σ ↔
      (coreyJacobian μw μo μg U - σ • 1).det = 0 ∧
        0 ≤ (coreyJacobian μw μo μg U).trace - 2 * σ := by
  set A := coreyJacobian μw μo μg U
  have hdet : (A - σ • 1).det = A.det - A.trace * σ + σ ^ 2 := by
    simp [Matrix.det_fin_two, Matrix.trace_fin_two]; ring
  have hjd : jacDiscr μw μo μg U = A.trace ^ 2 - 4 * A.det := jacDiscr_apply μw μo μg U
  have hr : Real.sqrt (jacDiscr μw μo μg U) ^ 2 = A.trace ^ 2 - 4 * A.det := by
    rw [Real.sq_sqrt hdisc, hjd]
  rw [slowSpeed_apply, hdet]
  constructor
  · intro h
    have heq : Real.sqrt (jacDiscr μw μo μg U) = A.trace - 2 * σ := by linarith
    have hsq : Real.sqrt (jacDiscr μw μo μg U) ^ 2 = (A.trace - 2 * σ) ^ 2 := by rw [heq]
    refine ⟨?_, ?_⟩
    · nlinarith [hr, hsq]
    · rw [← heq]; exact Real.sqrt_nonneg _
  · rintro ⟨hd0, htr⟩
    have hsq2 : (A.trace - 2 * σ) ^ 2 = Real.sqrt (jacDiscr μw μo μg U) ^ 2 := by linarith
    have habs : A.trace - 2 * σ = Real.sqrt (jacDiscr μw μo μg U) :=
      (sq_eq_sq₀ htr (Real.sqrt_nonneg _)).mp hsq2
    linarith


/-- Characteristic determinant and trace formulas of `coreyJacobian` at `offLineState` for
`σ = 2 K / lTdt`. -/
lemma coreyJacobian_offLineState_det_trace {μw μo μg d t : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg)
    (hK : 0 < (μw + μo) - (μo - μw) * d + μg * t) :
    let K := (μw + μo) - (μo - μw) * d + μg * t
    let A := μw * (1 + d) ^ 2 + μo * (1 - d) ^ 2
    let B := μo * (1 - d) ^ 2 - μw * (1 + d) ^ 2
    let lTdt := A + μg * t ^ 2
    let σ := 2 * K / lTdt
    let Eq1 := d * μg * t ^ 2 - B * (t - 1)
    let trSgn := (t - 1) * A + d * B
    lTdt ≠ 0 →
      (coreyJacobian μw μo μg (offLineState μw μo μg d t) - σ • 1).det =
          -4 * K ^ 2 * d * Eq1 / lTdt ^ 3 ∧
        (coreyJacobian μw μo μg (offLineState μw μo μg d t)).trace - 2 * σ =
          2 * K * trSgn / lTdt ^ 2 := by
  intro K A B lTdt σ Eq1 trSgn hlTdt
  have hK' : K ≠ 0 := hK.ne'
  have hμw' : μw ≠ 0 := hμw.ne'
  have hμo' : μo ≠ 0 := hμo.ne'
  have hμg' : μg ≠ 0 := hμg.ne'
  have hU0 : offLineState μw μo μg d t 0 = μw * (1 + d) / K := rfl
  have hU1 : offLineState μw μo μg d t 1 = μo * (1 - d) / K := rfl
  have hsg : satGas (offLineState μw μo μg d t) = μg * t / K := satGas_offLineState hK'
  set J := coreyJacobian μw μo μg (offLineState μw μo μg d t)
  have hA_eq : A = μw * (1 + d) ^ 2 + μo * (1 - d) ^ 2 := rfl
  have hB_eq : B = μo * (1 - d) ^ 2 - μw * (1 + d) ^ 2 := rfl
  have hK_eq : K = (μw + μo) - (μo - μw) * d + μg * t := rfl
  have hlTdt_eq : lTdt = μw * (1 + d) ^ 2 + μo * (1 - d) ^ 2 + μg * t ^ 2 := rfl
  have hlT_sum :
      (μw * (1 + d) / K) ^ 2 / μw + (μo * (1 - d) / K) ^ 2 / μo + (μg * t / K) ^ 2 / μg =
        lTdt / K ^ 2 := by
    rw [hlTdt_eq]; field_simp [hμw', hμo', hμg', hK']
  have hJ00 : J 0 0 =
      2 * K * ((1 + d) * (μo * (1 - d) ^ 2 + μg * t ^ 2) + t * μw * (1 + d) ^ 2) / lTdt ^ 2 := by
    simp only [J, coreyJacobian_apply, Matrix.of_apply, Matrix.cons_val_zero, hU0, hU1, hsg,
      hlT_sum]
    field_simp [hμw', hμo', hμg', hK', hlTdt]
  have hJ01 : J 0 1 = -(2 * K * μw * (1 + d) ^ 2 * ((1 - d) - t) / lTdt ^ 2) := by
    simp only [J, coreyJacobian_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, hU0, hU1, hsg, hlT_sum]
    field_simp [hμw', hμo', hμg', hK', hlTdt]
  have hJ10 : J 1 0 = -(2 * K * μo * (1 - d) ^ 2 * ((1 + d) - t) / lTdt ^ 2) := by
    simp only [J, coreyJacobian_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, hU0, hU1, hsg, hlT_sum]
    field_simp [hμw', hμo', hμg', hK', hlTdt]
  have hJ11 : J 1 1 =
      2 * K * ((1 - d) * (μw * (1 + d) ^ 2 + μg * t ^ 2) + t * μo * (1 - d) ^ 2) / lTdt ^ 2 := by
    simp only [J, coreyJacobian_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, hU0, hU1, hsg, hlT_sum]
    field_simp [hμw', hμo', hμg', hK', hlTdt]
  rw [Matrix.det_fin_two, Matrix.trace_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne zero_ne_one, Matrix.one_apply_ne one_ne_zero, smul_eq_mul, mul_one,
    mul_zero, sub_zero]
  change (J 0 0 - σ) * (J 1 1 - σ) - J 0 1 * J 1 0 = -4 * K ^ 2 * d * Eq1 / lTdt ^ 3 ∧
    J 0 0 + J 1 1 - 2 * σ = 2 * K * trSgn / lTdt ^ 2
  rw [hJ00, hJ01, hJ10, hJ11]
  have hσ_eq : σ = 2 * K / lTdt := rfl
  have hEq1_eq : Eq1 = d * μg * t ^ 2 - (μo * (1 - d) ^ 2 - μw * (1 + d) ^ 2) * (t - 1) := rfl
  have htr_eq : trSgn =
      (t - 1) * (μw * (1 + d) ^ 2 + μo * (1 - d) ^ 2) +
        d * (μo * (1 - d) ^ 2 - μw * (1 + d) ^ 2) := rfl
  rw [hσ_eq, hEq1_eq, htr_eq]
  clear hJ00 hJ01 hJ10 hJ11 J hU0 hU1 hsg hA_eq hB_eq hK_eq hσ_eq hEq1_eq htr_eq
  constructor
  · field_simp [hlTdt, hK']
    rw [hlTdt_eq]; ring
  · field_simp [hlTdt, hK']
    rw [hlTdt_eq]; ring

/-- Linear combinations of the Rankine–Hugoniot residual between `offLineState μw μo μg d t` and
`invState μw μo μg .gas s`. -/
lemma offLine_rh_identities {μw μo μg s d t σ : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg)
    (hK : 0 < (μw + μo) - (μo - μw) * d + μg * t)
    (hlTdt : 0 < μw * (1 + d) ^ 2 + μo * (1 - d) ^ 2 + μg * t ^ 2) :
    let K := (μw + μo) - (μo - μw) * d + μg * t
    let M := μw + μo
    let lTdt := μw * (1 + d) ^ 2 + μo * (1 - d) ^ 2 + μg * t ^ 2
    let U' := offLineState μw μo μg d t
    let X := invState μw μo μg .gas s
    let F' := coreyFlux μw μo μg U'
    let FX := coreyFlux μw μo μg X
    μo * (F' 0 - FX 0 - σ * (U' 0 - X 0)) - μw * (F' 1 - FX 1 - σ * (U' 1 - X 1)) =
        2 * μw * μo * d * (2 / lTdt - σ / K) ∧
      (σ = 2 * K / lTdt → σ = lambdaA μw μo μg .gas s →
        (F' 0 - FX 0 - σ * (U' 0 - X 0)) + (F' 1 - FX 1 - σ * (U' 1 - X 1)) =
          (s * K - M * (1 - d ^ 2)) / lTdt) := by
  intro K M lTdt U' X F' FX
  have hK' : K ≠ 0 := hK.ne'
  have hM' : M ≠ 0 := by dsimp only [M]; linarith
  have hT : totalMobility μw μo μg U' = lTdt / K ^ 2 := totalMobility_offLineState hK'
  have hFX0 : FX 0 = reducedFlux (viscRatio μw μo μg .gas) s * (μw / M) := by
    simp only [FX, X, coreyFlux_invState hμw hμo hμg .gas s, invState_gas_zero]; rfl
  have hFX1 : FX 1 = reducedFlux (viscRatio μw μo μg .gas) s * (μo / M) := by
    simp only [FX, X, coreyFlux_invState hμw hμo hμg .gas s, invState_gas_one]; rfl
  have hU'0 : U' 0 = μw * (1 + d) / K := rfl
  have hU'1 : U' 1 = μo * (1 - d) / K := rfl
  have hF'0 : F' 0 = (μw * (1 + d) / K) ^ 2 / μw / (lTdt / K ^ 2) := by
    dsimp only [F']; rw [coreyFlux_zero, coreyFracW_apply, hU'0, hT]
  have hF'1 : F' 1 = (μo * (1 - d) / K) ^ 2 / μo / (lTdt / K ^ 2) := by
    dsimp only [F']; rw [coreyFlux_one, coreyFracO_apply, hU'1, hT]
  have hX0 : X 0 = s * (μw / M) := invState_gas_zero μw μo μg s
  have hX1 : X 1 = s * (μo / M) := invState_gas_one μw μo μg s
  constructor
  · rw [hF'0, hF'1, hFX0, hFX1, hU'0, hU'1, hX0, hX1]
    have hK_eq : K = (μw + μo) - (μo - μw) * d + μg * t := rfl
    clear hFX0 hFX1 hF'0 hF'1 hU'0 hU'1 hX0 hX1 hT FX F' X U'
    have hlT_ne : lTdt ≠ 0 := hlTdt.ne'
    have hμw' : μw ≠ 0 := hμw.ne'
    have hμo' : μo ≠ 0 := hμo.ne'
    have hsub1 : (μw * (1 + d) / K) ^ 2 / μw / (lTdt / K ^ 2) = μw * (1 + d) ^ 2 / lTdt := by
      field_simp
    have hsub2 : (μo * (1 - d) / K) ^ 2 / μo / (lTdt / K ^ 2) = μo * (1 - d) ^ 2 / lTdt := by
      field_simp
    rw [hsub1, hsub2]
    clear hsub1 hsub2 hlTdt hK hμw hμo hμg
    field_simp; ring
  · rintro rfl hsig
    have hlam := lambdaA_eq_reduced hμw hμo hμg .gas s
    rw [hlam] at hsig
    rw [hF'0, hF'1, hFX0, hFX1, hU'0, hU'1, hX0, hX1, reducedFlux_apply]
    have hν : 0 < viscRatio μw μo μg .gas := viscRatio_pos hμw hμo hμg .gas
    have hD : reducedDenom (viscRatio μw μo μg .gas) s ≠ 0 := (reducedDenom_pos hν s).ne'
    have hsub : s ^ 2 / reducedDenom (viscRatio μw μo μg .gas) s = s * (2 * K / lTdt) / 2 := by
      rw [hsig]; ring
    have hsub' : s ^ 2 / reducedDenom (viscRatio μw μo μg .gas) s * (μw / M) +
        s ^ 2 / reducedDenom (viscRatio μw μo μg .gas) s * (μo / M) = s * (2 * K / lTdt) / 2 := by
      have hm : μw / M + μo / M = 1 := by dsimp only [M]; field_simp [hM']
      calc s ^ 2 / reducedDenom (viscRatio μw μo μg .gas) s * (μw / M) +
            s ^ 2 / reducedDenom (viscRatio μw μo μg .gas) s * (μo / M)
          = (s ^ 2 / reducedDenom (viscRatio μw μo μg .gas) s) * (μw / M + μo / M) := by ring
        _ = s * (2 * K / lTdt) / 2 := by rw [hm, mul_one, hsub]
    have hlT_ne : lTdt ≠ 0 := hlTdt.ne'
    have hμw' : μw ≠ 0 := hμw.ne'
    have hμo' : μo ≠ 0 := hμo.ne'
    have hsub1 : (μw * (1 + d) / K) ^ 2 / μw / (lTdt / K ^ 2) = μw * (1 + d) ^ 2 / lTdt := by
      field_simp
    have hsub2 : (μo * (1 - d) / K) ^ 2 / μo / (lTdt / K ^ 2) = μo * (1 - d) ^ 2 / lTdt := by
      field_simp
    have hm1 : μw / M + μo / M = 1 := by dsimp only [M]; field_simp [hM']
    have hM_eq : μw + μo = M := rfl
    have hlTdt_eq : lTdt = μw * (1 + d) ^ 2 + μo * (1 - d) ^ 2 + μg * t ^ 2 := rfl
    rw [hsub1, hsub2]
    clear hsub1 hsub2 hsub hF'0 hF'1 hFX0 hFX1 hU'0 hU'1 hX0 hX1 hT FX F' X U'
      hlTdt hK hμw hμo hμg hsig hlam hν hD
    have hA : μw * (1 + d) ^ 2 / lTdt - 2 * K / lTdt * (μw * (1 + d) / K) +
        (μo * (1 - d) ^ 2 / lTdt - 2 * K / lTdt * (μo * (1 - d) / K)) =
        -(M * (1 - d ^ 2)) / lTdt := by
      have h1 : 2 * K / lTdt * (μw * (1 + d) / K) = 2 * μw * (1 + d) / lTdt := by field_simp
      have h2 : 2 * K / lTdt * (μo * (1 - d) / K) = 2 * μo * (1 - d) / lTdt := by field_simp
      rw [h1, h2, ← hM_eq]; field_simp; ring
    have hB : 2 * K / lTdt * (s * (μw / M)) + 2 * K / lTdt * (s * (μo / M)) =
        2 * K / lTdt * s := by
      calc 2 * K / lTdt * (s * (μw / M)) + 2 * K / lTdt * (s * (μo / M))
          = 2 * K / lTdt * s * (μw / M + μo / M) := by ring
        _ = 2 * K / lTdt * s := by rw [hm1, mul_one]
    linear_combination hA + hB - hsub'

end OffLineParameterization

/-! ### 2. Reduced Cubic Equation and Obstructions -/

section CubicReduction

/-- Reduced cubic `G(s, d)` governing `σ(offLineState; invState .gas s) = λ_a(s)`. -/
def cubicG (μw μo μg s d : ℝ) : ℝ :=
  let M := μw + μo
  let δ := μo - μw
  let ν := M / μg
  2 * δ * μg * s * (ν - (ν + 1) * s) +
    (s ^ 2 * (δ ^ 2 + 2 * M * μg + M ^ 2) - M ^ 2) * d -
    2 * s * δ * M * d ^ 2 + M ^ 2 * d ^ 3

/-- Definitional unfolding of `cubicG`. -/
lemma cubicG_def (μw μo μg s d : ℝ) :
    cubicG μw μo μg s d =
      let M := μw + μo
      let δ := μo - μw
      let ν := M / μg
      2 * δ * μg * s * (ν - (ν + 1) * s) +
        (s ^ 2 * (δ ^ 2 + 2 * M * μg + M ^ 2) - M ^ 2) * d -
        2 * s * δ * M * d ^ 2 + M ^ 2 * d ^ 3 := (rfl)

/-- Pointwise evaluation of `cubicG`. -/
lemma cubicG_apply (μw μo μg s d : ℝ) :
    cubicG μw μo μg s d =
      2 * (μo - μw) * μg * s * ((μw + μo) / μg - ((μw + μo) / μg + 1) * s) +
        (s ^ 2 * ((μo - μw) ^ 2 + 2 * (μw + μo) * μg + (μw + μo) ^ 2) - (μw + μo) ^ 2) * d -
        2 * s * (μo - μw) * (μw + μo) * d ^ 2 + (μw + μo) ^ 2 * d ^ 3 := (rfl)

/-- Partial derivative `∂_d cubicG(μw, μo, μg, s, d)` with respect to `d`. -/
def cubicGDeriv (μw μo μg s d : ℝ) : ℝ :=
  let M := μw + μo
  let δ := μo - μw
  (s ^ 2 * (δ ^ 2 + 2 * M * μg + M ^ 2) - M ^ 2) - 4 * s * δ * M * d + 3 * M ^ 2 * d ^ 2

/-- Definitional unfolding of `cubicGDeriv`. -/
lemma cubicGDeriv_def (μw μo μg s d : ℝ) :
    cubicGDeriv μw μo μg s d =
      let M := μw + μo
      let δ := μo - μw
      (s ^ 2 * (δ ^ 2 + 2 * M * μg + M ^ 2) - M ^ 2) -
        4 * s * δ * M * d + 3 * M ^ 2 * d ^ 2 := (rfl)

/-- Pointwise evaluation of `cubicGDeriv`. -/
lemma cubicGDeriv_apply (μw μo μg s d : ℝ) :
    cubicGDeriv μw μo μg s d =
      (s ^ 2 * ((μo - μw) ^ 2 + 2 * (μw + μo) * μg + (μw + μo) ^ 2) - (μw + μo) ^ 2) -
        4 * s * (μo - μw) * (μw + μo) * d + 3 * (μw + μo) ^ 2 * d ^ 2 := (rfl)

/-- Algebraic identity equating the speed equation `K D - s lTdt = 0` to `-d * cubicG`. -/
lemma cubicG_eq_from_sigma {μw μo μg s d : ℝ}
    (hμg : 0 < μg) (hs : s ≠ 0) :
    let M := μw + μo
    let δ := μo - μw
    let ν := M / μg
    let t := (M * (1 - d ^ 2) / s - M + δ * d) / μg
    let K := M - δ * d + μg * t
    let lTdt := μw * (1 + d) ^ 2 + μo * (1 - d) ^ 2 + μg * t ^ 2
    let D := reducedDenom ν s
    μg * s * (K * D - s * lTdt) = -d * cubicG μw μo μg s d := by
  intro M δ ν t K lTdt D
  dsimp only [D]; rw [reducedDenom_apply]
  dsimp only [cubicG, K, lTdt, t, ν, δ, M]
  field_simp [hμg.ne', hs]; ring

/-- Algebraic identity equating `cubicG * (1 + d^2) + d (1 - d^2) * cubicGDeriv` to the
determinant residual `-2 μ_g s^2 Eq_1`. -/
lemma cubicG_deriv_eq1_identity (μw μo μg s d : ℝ) (hμg : 0 < μg) (hs : s ≠ 0) :
    let M := μw + μo
    let δ := μo - μw
    let t := (M * (1 - d ^ 2) / s - M + δ * d) / μg
    let B := μo * (1 - d) ^ 2 - μw * (1 + d) ^ 2
    let Eq1 := d * μg * t ^ 2 - B * (t - 1)
    cubicG μw μo μg s d * (1 + d ^ 2) + d * (1 - d ^ 2) * cubicGDeriv μw μo μg s d =
      -2 * μg * s ^ 2 * Eq1 := by
  intro M δ t B Eq1
  dsimp only [cubicG, cubicGDeriv, Eq1, B, t, δ, M]
  field_simp [hμg.ne', hs]; ring

/-- Same-line invariant obstruction: when `1 < ν_G`, no distinct state on `[G, D]` forms a
mixed double contact with `invState .gas s` for `s > s_U`. -/
theorem no_same_line_mixed_gt_sUmbilic {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) {s s' σ : ℝ}
    (hν1 : 1 < viscRatio μw μo μg .gas)
    (hs'0 : 0 ≤ s') (hsU : sUmbilic (viscRatio μw μo μg .gas) < s) (hne : s' ≠ s)
    (hRH : MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ
      (invState μw μo μg .gas s') (invState μw μo μg .gas s))
    (hslow : slowSpeed μw μo μg (invState μw μo μg .gas s') = σ)
    (hfast : σ = fastSpeed μw μo μg (invState μw μo μg .gas s)) : False := by
  set ν := viscRatio μw μo μg .gas
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg .gas
  have hU := sUmbilic_mem_Ioo hν
  have hRH1d := (satisfiesRankineHugoniot_invState_iff hμw hμo hμg .gas σ s' s).mp hRH
  have hsig : σ = lambdaA μw μo μg .gas s := by
    rw [hfast, (speeds_invState_of_sUmbilic_le hμw hμo hμg .gas hsU.le).2]
  have hRHA : MeasureTheory.SatisfiesRankineHugoniot (reducedFlux ν)
      (lambdaA μw μo μg .gas s) s' s := by rwa [← hsig]
  have hs_eq : s = doubleContactMap ν s' :=
    (reducedRH_lambdaA_iff_eq_doubleContactMap hμw hμo hμg .gas hne).mp hRHA
  rcases le_or_gt s' (sUmbilic ν) with hle | hgt
  · have hsla : lambdaA μw μo μg .gas s' = σ := by
      rwa [(speeds_invState_of_le_sUmbilic hμw hμo hμg .gas hle).1] at hslow
    have hid := (reducedRH_identity_iff hν hne).mp hRH1d
    rw [← hsla, lambdaA_eq_reduced hμw hμo hμg .gas s'] at hid
    have hD' := (reducedDenom_pos hν s').ne'
    have hD := (reducedDenom_pos hν s).ne'
    have hmul : 2 * s' * reducedDenom ν s / ν = s + s' - 2 * s * s' := by
      have h1 : 2 * s' / reducedDenom ν s' / ν * reducedDenom ν s' * reducedDenom ν s =
          2 * s' * reducedDenom ν s / ν := by field_simp [hν.ne', hD']
      linarith
    have hid2 := (reducedRH_identity_iff hν hne).mp hRH1d
    rw [hsig, lambdaA_eq_reduced hμw hμo hμg .gas s] at hid2
    have hmul2 : 2 * s * reducedDenom ν s' / ν = s + s' - 2 * s * s' := by
      have h1 : 2 * s / reducedDenom ν s / ν * reducedDenom ν s' * reducedDenom ν s =
          2 * s * reducedDenom ν s' / ν := by field_simp [hν.ne', hD]
      linarith
    have heq : 2 * s' * reducedDenom ν s = 2 * s * reducedDenom ν s' := by
      have a := (div_eq_iff hν.ne').mp hmul
      have b := (div_eq_iff hν.ne').mp hmul2
      linarith
    have hfac : 2 * (s' - s) * (s' * s * (ν + 1) - ν) = 0 := by
      simp only [reducedDenom_apply] at heq; linarith
    have hq : s' * s * (ν + 1) = ν := sub_eq_zero.mp
      ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hne)))
    have hs'_pos : 0 < s' := by
      by_contra h0; have : s' = 0 := le_antisymm (not_lt.mp h0) hs'0
      rw [this, zero_mul, zero_mul] at hq; linarith
    have hs_eq2 : s = ν / (s' * (ν + 1)) := by
      rw [eq_div_iff (mul_ne_zero hs'_pos.ne' (by linarith))]; linear_combination hq
    have hpoly : (2 * s' * reducedDenom ν s - (s + s' - 2 * s * s') * ν) * (ν + 1) = 0 := by
      have := (div_eq_iff hν.ne').mp hmul
      rw [this, sub_self, zero_mul]
    rw [hs_eq2, reducedDenom_apply] at hpoly
    have hcancel : (s' ^ 2 + ν * (1 - s') ^ 2) * (ν * (ν + 1)) = 0 := by
      have hstep : (s' ^ 2 + ν * (1 - s') ^ 2) * (ν * (ν + 1)) =
          ((2 * s' * ((ν / (s' * (ν + 1))) ^ 2 + ν * (1 - ν / (s' * (ν + 1))) ^ 2) -
            (ν / (s' * (ν + 1)) + s' - 2 * (ν / (s' * (ν + 1))) * s') * ν) * (ν + 1)) *
            (s' * (ν + 1)) := by
        field_simp [hs'_pos.ne', (by linarith : ν + 1 ≠ 0)]; ring
      rw [hstep, hpoly, zero_mul]
    have hD_zero : reducedDenom ν s' = 0 := by
      rw [reducedDenom_apply]
      exact (mul_eq_zero.mp hcancel).resolve_right (mul_ne_zero hν.ne' (by linarith))
    linarith [reducedDenom_pos hν s']
  · have hslb : lambdaB μw μo μg .gas s' = σ := by
      rwa [(speeds_invState_of_sUmbilic_le hμw hμo hμg .gas hgt.le).1] at hslow
    have hdiff := lambdaA_doubleContactMap_sub_lambdaB hμw hμo hμg .gas s'
    dsimp only at hdiff
    rw [← hs_eq, ← hsig, ← hslb, sub_self] at hdiff
    have hR : 0 < 4 * (ν + 1) * s' ^ 2 - 4 * ν * s' + ν := by
      have : 4 * (ν + 1) * s' ^ 2 - 4 * ν * s' + ν = ν * (2 * s' - 1) ^ 2 + 4 * s' ^ 2 := by ring
      rw [this]
      have hs'p : 0 < s' := hU.1.trans hgt
      linarith [show 0 < 4 * s' ^ 2 by positivity, show 0 ≤ ν * (2 * s' - 1) ^ 2 by positivity]
    have hden : (reducedDenom ν s') ^ 2 * (4 * (ν + 1) * s' ^ 2 - 4 * ν * s' + ν) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (reducedDenom_pos hν s').ne') hR.ne'
    have hnum : 2 * (s' * (ν + 1) - ν) * (2 * s' ^ 2 * (ν + 1) - ν) * s' ^ 2 = 0 :=
      (div_eq_zero_iff.mp hdiff.symm).resolve_right hden
    have hs'_pos : 0 < s' := hU.1.trans hgt
    have hU_pos : 0 < s' * (ν + 1) - ν := by
      rw [sUmbilic_apply, div_lt_iff₀ (by linarith)] at hgt; linarith
    have hL_pos : 0 < 2 * s' ^ 2 * (ν + 1) - ν := by
      have hsq : ν / (2 * (ν + 1)) < s' ^ 2 := by
        have hU2 : sUmbilic ν ^ 2 < s' ^ 2 := pow_lt_pow_left₀ hgt hU.1.le (by norm_num)
        have hLU : ν / (2 * (ν + 1)) < sUmbilic ν ^ 2 := by
          rw [sUmbilic_apply, div_pow, div_lt_div_iff₀ (by linarith) (by positivity)]
          have hpos : 0 < ν * (ν + 1) * (ν - 1) :=
            mul_pos (mul_pos hν (by linarith)) (by linarith [show (1 : ℝ) < ν from hν1])
          linarith
        linarith
      rw [div_lt_iff₀ (by linarith)] at hsq; linarith
    have hprod : 0 < 2 * (s' * (ν + 1) - ν) * (2 * s' ^ 2 * (ν + 1) - ν) * s' ^ 2 :=
      mul_pos (mul_pos (mul_pos (by norm_num) hU_pos) hL_pos) (sq_pos_of_pos hs'_pos)
    linarith

private lemma no_boundary_mixed_pos {μw μo μg s : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (hs : 0 < s)
    {U' : Fin 2 → ℝ} (hbd : U' 0 = 0 ∨ U' 1 = 0)
    (hRH : MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg)
      (lambdaA μw μo μg .gas s) U' (invState μw μo μg .gas s)) : False := by
  have hwo : 0 < μw + μo := by linarith
  have hν : 0 < viscRatio μw μo μg .gas := viscRatio_pos hμw hμo hμg .gas
  have hD := (reducedDenom_pos hν s).ne'
  rw [MeasureTheory.satisfiesRankineHugoniot_iff] at hRH
  rcases hbd with h0 | h1
  · have hrh0 := congrFun hRH 0
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coreyFlux_invState hμw hμo hμg .gas s,
      coreyFlux_zero, coreyFracW_apply, h0, zero_pow two_ne_zero, zero_div, invState_gas_zero,
      reducedFlux_apply, lambdaA_eq_reduced hμw hμo hμg .gas s] at hrh0
    have hmul : s ^ 2 * μw / (reducedDenom (viscRatio μw μo μg .gas) s * (μw + μo)) = 0 := by
      field_simp [hD, hwo.ne'] at hrh0 ⊢; linarith
    have hp : 0 < s ^ 2 * μw / (reducedDenom (viscRatio μw μo μg .gas) s * (μw + μo)) :=
      div_pos (mul_pos (sq_pos_of_pos hs) hμw) (mul_pos (reducedDenom_pos hν s) hwo)
    linarith
  · have hrh1 := congrFun hRH 1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coreyFlux_invState hμw hμo hμg .gas s,
      coreyFlux_one, coreyFracO_apply, h1, zero_pow two_ne_zero, zero_div, invState_gas_one,
      reducedFlux_apply, lambdaA_eq_reduced hμw hμo hμg .gas s] at hrh1
    have hmul : s ^ 2 * μo / (reducedDenom (viscRatio μw μo μg .gas) s * (μw + μo)) = 0 := by
      field_simp [hD, hwo.ne'] at hrh1 ⊢; linarith
    have hp : 0 < s ^ 2 * μo / (reducedDenom (viscRatio μw μo μg .gas) s * (μw + μo)) :=
      div_pos (mul_pos (sq_pos_of_pos hs) hμo) (mul_pos (reducedDenom_pos hν s) hwo)
    linarith

/-- Shared algebraic reduction: any off-line mixed double contact conjugate `U' ∈ Ω \ [G, D]`
of `invState .gas s` (`0 < s`) produces a nonzero coordinate `d ∈ (-1, 1)` solving both
`cubicG = 0` and `cubicGDeriv = 0`. -/
theorem offLine_double_root_of_mixedContact {μw μo μg s : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (hs : 0 < s)
    {U' : Fin 2 → ℝ} (hU'_mem : U' ∈ satTriangle)
    (hon : invFunctional μw μo μg .gas (U' - invVertex .gas) ≠ 0)
    (hRH : MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg)
      (lambdaA μw μo μg .gas s) U' (invState μw μo μg .gas s))
    (hslow : slowSpeed μw μo μg U' = lambdaA μw μo μg .gas s) :
    ∃ d : ℝ, d ≠ 0 ∧ d ^ 2 < 1 ∧
      cubicG μw μo μg s d = 0 ∧ cubicGDeriv μw μo μg s d = 0 := by
  have hU'01 : U' 0 ≠ 0 ∧ U' 1 ≠ 0 :=
    ⟨fun h ↦ no_boundary_mixed_pos hμw hμo hμg hs (Or.inl h) hRH,
     fun h ↦ no_boundary_mixed_pos hμw hμo hμg hs (Or.inr h) hRH⟩
  have hU'pos := mem_satTriangle_iff.mp hU'_mem
  have h0pos : 0 < U' 0 := lt_of_le_of_ne hU'pos.1 (Ne.symm hU'01.1)
  have h1pos : 0 < U' 1 := lt_of_le_of_ne hU'pos.2.1 (Ne.symm hU'01.2)
  set S_tot := U' 0 / μw + U' 1 / μo
  have hS_pos : 0 < S_tot := by positivity
  set K := 2 / S_tot
  have hK : 0 < K := div_pos (by norm_num) hS_pos
  set d := (U' 0 / μw - U' 1 / μo) / S_tot
  set t := satGas U' * K / μg
  have hU'0_eq : U' 0 = μw * (1 + d) / K := by
    dsimp only [K, d, S_tot]; field_simp [hμw.ne', hμo.ne', hS_pos.ne']; ring
  have hU'1_eq : U' 1 = μo * (1 - d) / K := by
    dsimp only [K, d, S_tot]; field_simp [hμw.ne', hμo.ne', hS_pos.ne']; ring
  have hsg_eq : satGas U' = μg * t / K := by
    dsimp only [t]; field_simp [hμg.ne', hK.ne']
  have hK_eq : K = (μw + μo) - (μo - μw) * d + μg * t := by
    have hsum1 : U' 0 + U' 1 + satGas U' = 1 := by simp [satGas_apply]
    rw [hU'0_eq, hU'1_eq, hsg_eq] at hsum1
    field_simp [hK.ne'] at hsum1; linarith
  have hd_ne : d ≠ 0 := by
    intro hd0; apply hon
    simp only [invFunctional_gas, Pi.sub_apply, invVertex_gas, vertexG_zero, vertexG_one,
      sub_zero, hU'0_eq, hU'1_eq, hd0, add_zero, sub_zero, mul_one]; ring
  have hd1 : d ^ 2 < 1 := by
    have hlt : |U' 0 / μw - U' 1 / μo| < S_tot := by
      dsimp only [S_tot]; rw [abs_lt]
      constructor <;> linarith [div_pos h0pos hμw, div_pos h1pos hμo]
    have hd_abs : |d| < 1 := by
      dsimp only [d]; rw [abs_div, abs_of_pos hS_pos]; exact (div_lt_one hS_pos).mpr hlt
    have hsq : d ^ 2 < (1 : ℝ) ^ 2 := by
      rw [← sq_abs d]; exact pow_lt_pow_left₀ hd_abs (abs_nonneg d) two_ne_zero
    linarith
  have hU'_off : U' = offLineState μw μo μg d t := by
    ext i; fin_cases i <;> dsimp
    · rw [offLineState_zero, ← hK_eq, hU'0_eq]
    · rw [offLineState_one, ← hK_eq, hU'1_eq]
  rw [hU'_off] at hRH hslow
  have h1d : 0 < 1 + d := by by_contra h; have := not_lt.mp h; nlinarith
  have hlTdt : 0 < μw * (1 + d) ^ 2 + μo * (1 - d) ^ 2 + μg * t ^ 2 :=
    add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (mul_pos hμw (sq_pos_of_pos h1d)) (by positivity))
      (by positivity)
  have hid := offLine_rh_identities (s := s) (σ := lambdaA μw μo μg .gas s) hμw hμo hμg
    (hK_eq ▸ hK) hlTdt
  rw [MeasureTheory.satisfiesRankineHugoniot_iff] at hRH
  have hF0 : coreyFlux μw μo μg (offLineState μw μo μg d t) 0 -
      coreyFlux μw μo μg (invState μw μo μg .gas s) 0 -
      lambdaA μw μo μg .gas s *
        (offLineState μw μo μg d t 0 - invState μw μo μg .gas s 0) = 0 := by
    have := congrFun hRH 0; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
  have hF1 : coreyFlux μw μo μg (offLineState μw μo μg d t) 1 -
      coreyFlux μw μo μg (invState μw μo μg .gas s) 1 -
      lambdaA μw μo μg .gas s *
        (offLineState μw μo μg d t 1 - invState μw μo μg .gas s 1) = 0 := by
    have := congrFun hRH 1; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
  have h2l : 2 / (μw * (1 + d) ^ 2 + μo * (1 - d) ^ 2 + μg * t ^ 2) -
      lambdaA μw μo μg .gas s / ((μw + μo) - (μo - μw) * d + μg * t) = 0 := by
    have hm := hid.1; rw [hF0, hF1, mul_zero, mul_zero, sub_self] at hm
    exact (mul_eq_zero.mp hm.symm).resolve_left (mul_ne_zero (by positivity) hd_ne)
  have hsig_eq : lambdaA μw μo μg .gas s =
      2 * ((μw + μo) - (μo - μw) * d + μg * t) /
        (μw * (1 + d) ^ 2 + μo * (1 - d) ^ 2 + μg * t ^ 2) := by
    rw [sub_eq_zero, div_eq_div_iff hlTdt.ne' (hK_eq ▸ hK).ne'] at h2l
    rw [eq_div_iff hlTdt.ne']; linarith
  have hsum_eq := hid.2 hsig_eq rfl
  rw [hF0, hF1, add_zero] at hsum_eq
  have hK_eq_s : s * ((μw + μo) - (μo - μw) * d + μg * t) - (μw + μo) * (1 - d ^ 2) = 0 :=
    (div_eq_zero_iff.mp hsum_eq.symm).resolve_right hlTdt.ne'
  have ht_eq_s : t = ((μw + μo) * (1 - d ^ 2) / s - (μw + μo) + (μo - μw) * d) / μg := by
    field_simp [hμg.ne', hs.ne']; linarith
  have hG0 : cubicG μw μo μg s d = 0 := by
    have hc := cubicG_eq_from_sigma (μw := μw) (μo := μo) (μg := μg) (s := s) (d := d) hμg hs.ne'
    dsimp only at hc
    rw [← ht_eq_s] at hc
    have hνg : viscRatio μw μo μg .gas = (μw + μo) / μg := by simp [viscRatio_apply]
    have hKD : ((μw + μo) - (μo - μw) * d + μg * t) *
        reducedDenom ((μw + μo) / μg) s -
        s * (μw * (1 + d) ^ 2 + μo * (1 - d) ^ 2 + μg * t ^ 2) = 0 := by
      have hlam : lambdaA μw μo μg .gas s = 2 * s / reducedDenom ((μw + μo) / μg) s := by
        rw [← hνg]; exact lambdaA_eq_reduced hμw hμo hμg .gas s
      have hD : reducedDenom ((μw + μo) / μg) s ≠ 0 := by
        rw [← hνg]; exact (reducedDenom_pos (viscRatio_pos hμw hμo hμg .gas) s).ne'
      rw [hlam, div_eq_div_iff hD hlTdt.ne'] at hsig_eq; linarith
    rw [hKD, mul_zero] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_left (neg_ne_zero.mpr hd_ne)
  have hd_det := (slowSpeed_eq_iff_det_zero_trace
    (jacDiscr_nonneg_of_mem_satTriangle hμw hμo hμg (offLineState μw μo μg d t))).mp hslow
  have hjd := coreyJacobian_offLineState_det_trace hμw hμo hμg (hK_eq ▸ hK) hlTdt.ne'
  have hdet0 := hd_det.1
  rw [hsig_eq, hjd.1] at hdet0
  have hEq1 : d * μg * t ^ 2 - (μo * (1 - d) ^ 2 - μw * (1 + d) ^ 2) * (t - 1) = 0 := by
    have htop := (div_eq_zero_iff.mp hdet0).resolve_right (pow_ne_zero 3 hlTdt.ne')
    have h4k : -4 * ((μw + μo) - (μo - μw) * d + μg * t) ^ 2 * d ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (hK_eq ▸ hK).ne')) hd_ne
    exact (mul_eq_zero.mp htop).resolve_left h4k
  have hGd0 : cubicGDeriv μw μo μg s d = 0 := by
    have hid2 := cubicG_deriv_eq1_identity μw μo μg s d hμg hs.ne'
    dsimp only at hid2
    rw [← ht_eq_s, hG0, zero_mul, zero_add] at hid2
    have h0' : d * (1 - d ^ 2) * cubicGDeriv μw μo μg s d = 0 := by
      rw [hid2, hEq1]; ring
    exact (mul_eq_zero.mp h0').resolve_left (mul_ne_zero hd_ne (by linarith))
  exact ⟨d, hd_ne, hd1, hG0, hGd0⟩

private lemma cubicG_double_root_poly (μw μo μg s d x : ℝ) (hM : μw + μo ≠ 0)
    (hG0 : cubicG μw μo μg s d = 0) (hd0 : cubicGDeriv μw μo μg s d = 0) :
    cubicG μw μo μg s x =
      (μw + μo) ^ 2 * (x - d) ^ 2 * (x + 2 * d - 2 * s * (μo - μw) / (μw + μo)) := by
  have hc0 : 2 * (μo - μw) * μg * s * ((μw + μo) / μg - ((μw + μo) / μg + 1) * s) =
      -2 * s * (μo - μw) * (μw + μo) * d ^ 2 + 2 * (μw + μo) ^ 2 * d ^ 3 := by
    rw [cubicG_apply] at hG0
    rw [cubicGDeriv_apply] at hd0
    linear_combination hG0 - d * hd0
  rw [cubicG_apply, hc0]
  have hc1 : s ^ 2 * ((μo - μw) ^ 2 + 2 * (μw + μo) * μg + (μw + μo) ^ 2) - (μw + μo) ^ 2 =
      4 * s * (μo - μw) * (μw + μo) * d - 3 * (μw + μo) ^ 2 * d ^ 2 := by
    rw [cubicGDeriv_apply] at hd0; linarith
  rw [hc1]
  field_simp [hM]; ring

private lemma cubicG_half_root_pos {μw μo μg s : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg)
    (hgt8 : 8 * μg * (μw + μo) < (μo - μw) ^ 2)
    (hδ : 0 < μo - μw) (hM8 : 8 * μg < μw + μo)
    (hsU : (μw + μo) / ((μw + μo) + μg) < s) (hs1 : s ≤ 1) :
    0 < cubicG μw μo μg s ((μo - μw) / (2 * (μw + μo))) := by
  have hM : 0 < μw + μo := by linarith
  have hδ_lt : (μo - μw) ^ 2 < (μw + μo) ^ 2 := by
    have hsub : (μw + μo) ^ 2 - (μo - μw) ^ 2 = 4 * μw * μo := by ring
    linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hμw) hμo]
  set M := μw + μo
  set δ := μo - μw
  have hid : 8 * M / δ * cubicG μw μo μg s (δ / (2 * M)) =
      (4 * δ ^ 2 - 12 * M ^ 2 - 8 * M * μg) * s ^ 2 +
        (16 * M ^ 2 - 4 * δ ^ 2) * s + (δ ^ 2 - 4 * M ^ 2) := by
    rw [cubicG_apply]; field_simp [hM.ne', hμg.ne', hδ.ne']; ring
  let q : ℝ → ℝ := fun x ↦
    (4 * δ ^ 2 - 12 * M ^ 2 - 8 * M * μg) * x ^ 2 + (16 * M ^ 2 - 4 * δ ^ 2) * x +
      (δ ^ 2 - 4 * M ^ 2)
  have hq_lead : 4 * δ ^ 2 - 12 * M ^ 2 - 8 * M * μg < 0 := by
    linarith [hδ_lt, mul_pos (mul_pos (by norm_num : (0 : ℝ) < 8) hM) hμg]
  have hq1 : 0 < q 1 := by dsimp only [q]; linarith [hgt8]
  have hqU : 0 < q (M / (M + μg)) := by
    have hfac : q (M / (M + μg)) =
        (δ ^ 2 * (M - μg) ^ 2 - 4 * M ^ 2 * μg ^ 2) / (M + μg) ^ 2 := by
      dsimp only [q]; field_simp [(by linarith : M + μg ≠ 0)]; ring
    rw [hfac]
    have hpos1 : 0 < 8 * M * μg * (M - μg) ^ 2 - 4 * M ^ 2 * μg ^ 2 := by
      have : 8 * M * μg * (M - μg) ^ 2 - 4 * M ^ 2 * μg ^ 2 =
          4 * M * μg * (2 * M - μg) * (M - 2 * μg) := by ring
      rw [this]
      exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hM) hμg) (by linarith)) (by linarith)
    have hpos_num : 0 < δ ^ 2 * (M - μg) ^ 2 - 4 * M ^ 2 * μg ^ 2 := by
      have h1 : 8 * M * μg * (M - μg) ^ 2 ≤ δ ^ 2 * (M - μg) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith : 8 * M * μg ≤ δ ^ 2) (sq_nonneg _)
      linarith
    exact div_pos hpos_num (sq_pos_of_pos (by linarith))
  have hconc : 0 < q s := by
    by_cases hs_eq1 : s = 1
    · subst hs_eq1; exact hq1
    · have hs_lt1 : s < 1 := lt_of_le_of_ne hs1 hs_eq1
      set u := M / (M + μg)
      have hu1 : 0 < 1 - u := by dsimp [u]; rw [sub_pos, div_lt_one (by linarith)]; linarith
      set t := (s - u) / (1 - u)
      have ht0 : 0 < t := div_pos (by linarith) hu1
      have ht1 : t < 1 := (div_lt_one hu1).mpr (by linarith)
      have hs_comb : s = (1 - t) * u + t * 1 := by dsimp [t]; field_simp [hu1.ne']; ring
      have hq_comb : q ((1 - t) * u + t * 1) =
          (1 - t) * q u + t * q 1 +
            (-(4 * δ ^ 2 - 12 * M ^ 2 - 8 * M * μg)) * t * (1 - t) * (1 - u) ^ 2 := by
        dsimp only [q]; ring
      rw [hs_comb, hq_comb]
      have term3 : 0 < (-(4 * δ ^ 2 - 12 * M ^ 2 - 8 * M * μg)) * t * (1 - t) * (1 - u) ^ 2 :=
        mul_pos (mul_pos (mul_pos (by linarith) ht0) (by linarith)) (pow_pos hu1 2)
      linarith [mul_pos (by linarith : 0 < 1 - t) hqU, mul_pos ht0 hq1]
  have hmul_pos : 0 < 8 * M / δ * cubicG μw μo μg s (δ / (2 * M)) := by
    rw [hid]; exact hconc
  exact pos_of_mul_pos_right hmul_pos (by positivity)

/-- Forward direction in `II_O`: when `δ^2 > 8 μ_g M` (`δ = μ_o - μ_w > μ_g`), the cubic
`cubicG` has three distinct real roots (`0`, `δ/(2M)`, `δ/M` sign changes) and hence no
simultaneous zero with `cubicGDeriv`. -/
theorem no_double_root_cubicG_of_gt {μw μo μg s d : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg)
    (hIIO : μg < μo - μw) (hgt8 : 8 * μg * (μw + μo) < (μo - μw) ^ 2)
    (hsU : sUmbilic (viscRatio μw μo μg .gas) < s) (hs1 : s ≤ 1)
    (hG0 : cubicG μw μo μg s d = 0) (hd0 : cubicGDeriv μw μo μg s d = 0) : False := by
  have hM : 0 < μw + μo := by linarith
  have hδ : 0 < μo - μw := by linarith
  have hδ_lt : (μo - μw) ^ 2 < (μw + μo) ^ 2 := by
    have hsub : (μw + μo) ^ 2 - (μo - μw) ^ 2 = 4 * μw * μo := by ring
    linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hμw) hμo]
  have hM8 : 8 * μg < μw + μo := by nlinarith [hgt8, hδ_lt, hM]
  have hν : 0 < viscRatio μw μo μg .gas := viscRatio_pos hμw hμo hμg .gas
  have hν_eq : viscRatio μw μo μg .gas = (μw + μo) / μg := by simp [viscRatio_apply]
  have hU := sUmbilic_mem_Ioo hν
  have hs0 : 0 < s := hU.1.trans hsU
  have hsU_eq : sUmbilic (viscRatio μw μo μg .gas) = (μw + μo) / (μw + μo + μg) := by
    rw [sUmbilic_apply, hν_eq]; field_simp [hμg.ne', (by linarith : μw + μo + μg ≠ 0)]; ring
  have hsU' : (μw + μo) / (μw + μo + μg) < s := hsU_eq ▸ hsU
  have hc0 : 2 * (μo - μw) * μg * s *
      ((μw + μo) / μg - ((μw + μo) / μg + 1) * s) < 0 := by
    have hlin : (μw + μo) / μg - ((μw + μo) / μg + 1) * s < 0 := by
      rw [← hν_eq]; rw [sUmbilic_apply, div_lt_iff₀ (by linarith)] at hsU; linarith
    exact mul_neg_of_pos_of_neg (by positivity) hlin
  have hc1 : 0 < s ^ 2 * ((μo - μw) ^ 2 + 2 * (μw + μo) * μg + (μw + μo) ^ 2) -
      (μw + μo) ^ 2 := by
    have hs_sq : ((μw + μo) / (μw + μo + μg)) ^ 2 < s ^ 2 :=
      pow_lt_pow_left₀ hsU' (div_nonneg hM.le (by linarith)) (by norm_num : 2 ≠ 0)
    have hnum : (μw + μo) ^ 2 < ((μw + μo) / (μw + μo + μg)) ^ 2 *
        ((μo - μw) ^ 2 + 2 * (μw + μo) * μg + (μw + μo) ^ 2) := by
      rw [div_pow, div_mul_eq_mul_div, lt_div_iff₀ (sq_pos_of_pos (by linarith))]
      have hμδ_sq : μg ^ 2 < (μo - μw) ^ 2 := pow_lt_pow_left₀ hIIO hμg.le (by norm_num : 2 ≠ 0)
      have hq : 0 < (μw + μo) ^ 2 * ((μo - μw) ^ 2 - μg ^ 2) :=
        mul_pos (sq_pos_of_pos hM) (by linarith)
      linarith [show (μw + μo) ^ 2 * ((μo - μw) ^ 2 + 2 * (μw + μo) * μg + (μw + μo) ^ 2) -
        (μw + μo) ^ 2 * (μw + μo + μg) ^ 2 = (μw + μo) ^ 2 * ((μo - μw) ^ 2 - μg ^ 2) by ring]
    have hpos_coeff : 0 < (μo - μw) ^ 2 + 2 * (μw + μo) * μg + (μw + μo) ^ 2 := by positivity
    linarith [mul_lt_mul_of_pos_right hs_sq hpos_coeff]
  have hd_pos : 0 < d := by
    by_contra hdle
    have hle : d ≤ 0 := not_lt.mp hdle
    have t1 : (s ^ 2 * ((μo - μw) ^ 2 + 2 * (μw + μo) * μg + (μw + μo) ^ 2) -
        (μw + μo) ^ 2) * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc1.le hle
    have t2 : -(2 * s * (μo - μw) * (μw + μo) * d ^ 2) ≤ 0 := neg_nonpos.mpr (by positivity)
    have t3 : (μw + μo) ^ 2 * d ^ 3 ≤ 0 := by
      rw [show d ^ 3 = d ^ 2 * d by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) hle)
    rw [cubicG_apply] at hG0; linarith
  have hG_d1 : cubicG μw μo μg s ((μo - μw) / (μw + μo)) =
      -(4 * μw * μo * (μo - μw) / (μw + μo) * (1 - s) ^ 2) := by
    rw [cubicG_apply]; field_simp [hM.ne', hμg.ne']; ring
  have hG_d1_nonpos : cubicG μw μo μg s ((μo - μw) / (μw + μo)) ≤ 0 := by
    rw [hG_d1]; exact neg_nonpos.mpr (by positivity)
  have hG_d0_pos : 0 < cubicG μw μo μg s ((μo - μw) / (2 * (μw + μo))) :=
    cubicG_half_root_pos hμw hμo hμg hgt8 hδ hM8 hsU' hs1
  have h0_fac := cubicG_double_root_poly μw μo μg s d 0 hM.ne' hG0 hd0
  have hd0_fac := cubicG_double_root_poly μw μo μg s d ((μo - μw) / (2 * (μw + μo))) hM.ne' hG0 hd0
  have hd1_fac := cubicG_double_root_poly μw μo μg s d ((μo - μw) / (μw + μo)) hM.ne' hG0 hd0
  have hG0_neg : cubicG μw μo μg s 0 < 0 := by rw [cubicG_apply]; linarith
  have hr_neg0 : 0 + 2 * d - 2 * s * (μo - μw) / (μw + μo) < 0 := by
    rw [h0_fac] at hG0_neg
    by_contra hr0
    have hnn : 0 ≤ (μw + μo) ^ 2 * (0 - d) ^ 2 * (0 + 2 * d - 2 * s * (μo - μw) / (μw + μo)) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg (0 - d))) (not_lt.mp hr0)
    linarith
  have hr_posd0 : 0 < (μo - μw) / (2 * (μw + μo)) + 2 * d - 2 * s * (μo - μw) / (μw + μo) := by
    rw [hd0_fac] at hG_d0_pos
    exact pos_of_mul_pos_right hG_d0_pos (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hr_posd1 : 0 < (μo - μw) / (μw + μo) + 2 * d - 2 * s * (μo - μw) / (μw + μo) := by
    have hhalf : (μo - μw) / (2 * (μw + μo)) < (μo - μw) / (μw + μo) :=
      div_lt_div_of_pos_left hδ (by positivity) (by linarith)
    linarith
  have hd_eq_d1 : d = (μo - μw) / (μw + μo) := by
    rw [hd1_fac] at hG_d1_nonpos
    have hsq0 : ((μo - μw) / (μw + μo) - d) ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right
        (nonpos_of_mul_nonpos_left hG_d1_nonpos hr_posd1) (sq_pos_of_pos hM)
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))).symm
  rw [hd_eq_d1] at hr_neg0
  have hnn : 0 ≤ 0 + 2 * ((μo - μw) / (μw + μo)) - 2 * s * (μo - μw) / (μw + μo) := by
    have : 0 + 2 * ((μo - μw) / (μw + μo)) - 2 * s * (μo - μw) / (μw + μo) =
        2 * (1 - s) * (μo - μw) / (μw + μo) := by ring
    rw [this]; exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hδ.le) hM.le
  linarith

end CubicReduction

end Papers.arxiv_2412_04439
