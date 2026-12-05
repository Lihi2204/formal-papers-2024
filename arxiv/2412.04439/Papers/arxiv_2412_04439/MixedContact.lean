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

public import Papers.arxiv_2412_04439.MixedContactCubic

import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.IntermediateValue

/-!
# Mixed Double Contact along Invariant Lines (`lemm:MixedContact`)

Formalizes the mixed double contact characterization of Section 4.3 of `arXiv:2412.04439`
(*Structure of undercompressive shock waves in three-phase flow in porous media* by L. F. Lozano,
I. Ledoino, B. J. Plohr, and D. Marchesin), building on the off-line cubic reduction in
`MixedContactCubic`:

1. **Mixed double contact characterization (`lemm:MixedContact`)**: for the umbilic point in
   `II_O ∪ II_W`, existence of a mixed double contact state `X^G = invState .gas s` (`s ∈ (s_U, 1]`)
   with off-line conjugate `𝒳^G ∈ Ω` (`λ_s(𝒳^G) = σ(𝒳^G; X^G) = λ_f(X^G)`) holds if and only if
   `(ν_G^-)^2 / ν_G ≤ 8` (`mixedContact_gas_iff`), together with the boundary `[E, B]`
   characterization at `X^G = D` (`\eqref{eq:mixedcontact0}`–`\eqref{eq:mixedcontact15}`,
   `mixedContact_endpoint_D_iff`).
2. **Cyclic extension (`Remark` after `lemm:MixedContact`)**: transfer across `[G, D]`, `[W, E]`,
   and `[O, B]` (`mixedContact_invariantLine_iff`) and membership in `InMixedDoubleContactLocus`
   (`inMixedDoubleContactLocus_of_mixedContact`).

## Main declarations

* `mixedContact_gas_iff`, `mixedContact_endpoint_D_iff`, `mixedContact_invariantLine_iff`,
  `inMixedDoubleContactLocus_of_mixedContact`.

## Source correspondence

* `main.tex` Section 4.3 (`lemm:MixedContact`,
  `\eqref{eq:mixedcontact0}`–`\eqref{eq:mixedcontact15}`, and the cyclic symmetry `Remark` on
  `[W, E]` and `[O, B]`).
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped Matrix

namespace Papers.arxiv_2412_04439

/-! ### 1. Mixed Double Contact on `[G, D]` (`lemm:MixedContact`) -/

section MixedContactGas

/-- Backward witness when `δ^2 = 8 μ_g M` (`s = 1`, `d_0 = δ / (2 M)`, `t_0 = 2`). -/
private lemma mixedContact_gas_eq_eight_witness {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg)
    (hIIO : μg < μo - μw) (heq8 : (μo - μw) ^ 2 = 8 * μg * (μw + μo)) :
    ∃ U' ∈ satTriangle, U' ≠ invState μw μo μg .gas 1 ∧
      MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg)
        (fastSpeed μw μo μg (invState μw μo μg .gas 1)) U' (invState μw μo μg .gas 1) ∧
      slowSpeed μw μo μg U' = fastSpeed μw μo μg (invState μw μo μg .gas 1) := by
  set M := μw + μo
  set δ := μo - μw
  have hM : 0 < M := by linarith
  have hδ : 0 < δ := by linarith
  have hδM : δ < M := by dsimp [δ, M]; linarith
  set d0 := δ / (2 * M)
  have hd0_pos : 0 < d0 := by positivity
  have hd0_lt : d0 < 1 / 2 := by
    dsimp [d0]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  set t0 : ℝ := 2
  have hK_eq : M - δ * d0 + μg * t0 = M * (1 - d0 ^ 2) := by
    dsimp [d0, t0]; field_simp [hM.ne', hμg.ne']; linear_combination -heq8
  have hK : 0 < M - δ * d0 + μg * t0 := by
    rw [hK_eq]; exact mul_pos hM (by nlinarith)
  set U' := offLineState μw μo μg d0 t0
  have hU'_mem : U' ∈ satTriangle := by
    rw [mem_satTriangle_iff]
    refine ⟨?_, ?_, ?_⟩
    · simp only [U', offLineState_zero]
      exact div_nonneg (mul_nonneg hμw.le (by linarith)) hK.le
    · simp only [U', offLineState_one]
      exact div_nonneg (mul_nonneg hμo.le (by linarith)) hK.le
    · have hsg : 0 ≤ satGas U' := by
        rw [satGas_offLineState hK.ne']; exact div_nonneg (by positivity) hK.le
      simp only [satGas_apply] at hsg; linarith
  have hU'_ne : U' ≠ invState μw μo μg .gas 1 := by
    intro heq
    have hfun : invFunctional μw μo μg .gas (U' - invVertex .gas) = 0 := by
      rw [heq]; exact invFunctional_invState_sub_invVertex (effVisc_pos hμw hμo hμg .gas).ne' 1
    simp only [invFunctional_gas, Pi.sub_apply, invVertex_gas, vertexG_zero, vertexG_one,
      sub_zero, U', offLineState_zero, offLineState_one] at hfun
    have h0 : 2 * μw * μo * d0 / (M - δ * d0 + μg * t0) = 0 := by
      have : μo * (μw * (1 + d0) / (M - δ * d0 + μg * t0)) -
          μw * (μo * (1 - d0) / (M - δ * d0 + μg * t0)) =
          2 * μw * μo * d0 / (M - δ * d0 + μg * t0) := by field_simp [hK.ne']; ring
      linarith
    have hp : 0 < 2 * μw * μo * d0 / (M - δ * d0 + μg * t0) := div_pos (by positivity) hK
    linarith
  have hfast1 : fastSpeed μw μo μg (invState μw μo μg .gas 1) = 2 := by
    have h1 : sUmbilic (viscRatio μw μo μg .gas) ≤ 1 :=
      (sUmbilic_mem_Ioo (viscRatio_pos hμw hμo hμg .gas)).2.le
    rw [(speeds_invState_of_sUmbilic_le hμw hμo hμg .gas h1).2,
      lambdaA_eq_reduced hμw hμo hμg .gas 1, reducedDenom_one]; norm_num
  have hlTdt : 0 < μw * (1 + d0) ^ 2 + μo * (1 - d0) ^ 2 + μg * t0 ^ 2 := by positivity
  have hsig_eq : 2 * (M - δ * d0 + μg * t0) /
      (μw * (1 + d0) ^ 2 + μo * (1 - d0) ^ 2 + μg * t0 ^ 2) = 2 := by
    have hlT_eq : μw * (1 + d0) ^ 2 + μo * (1 - d0) ^ 2 + μg * t0 ^ 2 = M * (1 - d0 ^ 2) := by
      have hA_eq : μw * (1 + d0) ^ 2 + μo * (1 - d0) ^ 2 = M * (1 + d0 ^ 2) - 2 * δ * d0 := by
        dsimp [M, δ]; ring
      have hd_eq : d0 = δ / (2 * M) := rfl
      have ht_eq : t0 = 2 := rfl
      rw [hA_eq, hd_eq, ht_eq]
      field_simp [hM.ne']
      linarith [heq8]
    rw [hK_eq, hlT_eq, show 2 * (M * (1 - d0 ^ 2)) / (M * (1 - d0 ^ 2)) = 2 by
      have hMd : M * (1 - d0 ^ 2) ≠ 0 := mul_ne_zero hM.ne' (by nlinarith)
      rw [mul_div_cancel_right₀ _ hMd]]
  have hid := offLine_rh_identities (s := 1) (σ := 2) hμw hμo hμg hK hlTdt
  have hdiff0 : μo * (coreyFlux μw μo μg U' 0 - coreyFlux μw μo μg (invState μw μo μg .gas 1) 0 -
      2 * (U' 0 - invState μw μo μg .gas 1 0)) -
      μw * (coreyFlux μw μo μg U' 1 - coreyFlux μw μo μg (invState μw μo μg .gas 1) 1 -
      2 * (U' 1 - invState μw μo μg .gas 1 1)) = 0 := by
    have hK_eq_lT : μw + μo - (μo - μw) * d0 + μg * t0 =
        μw * (1 + d0) ^ 2 + μo * (1 - d0) ^ 2 + μg * t0 ^ 2 := by
      have h2 := (div_eq_iff hlTdt.ne').mp hsig_eq
      dsimp only [M, δ] at h2; linarith
    rw [hid.1, hK_eq_lT, sub_self, mul_zero]
  have hsum0 : (coreyFlux μw μo μg U' 0 - coreyFlux μw μo μg (invState μw μo μg .gas 1) 0 -
      2 * (U' 0 - invState μw μo μg .gas 1 0)) +
      (coreyFlux μw μo μg U' 1 - coreyFlux μw μo μg (invState μw μo μg .gas 1) 1 -
      2 * (U' 1 - invState μw μo μg .gas 1 1)) = 0 := by
    have h2lam : (2 : ℝ) = lambdaA μw μo μg .gas 1 := by
      rw [lambdaA_eq_reduced hμw hμo hμg .gas 1, reducedDenom_one]; norm_num
    rw [hid.2 hsig_eq.symm h2lam, one_mul, hK_eq, sub_self, zero_div]
  have hRH : MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) 2
      (invState μw μo μg .gas 1) U' := by
    rw [MeasureTheory.satisfiesRankineHugoniot_iff]
    ext i; fin_cases i <;> simp only [Fin.reduceFinMk, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    · have : (μw + μo) * (coreyFlux μw μo μg U' 0 -
          coreyFlux μw μo μg (invState μw μo μg .gas 1) 0 -
          2 * (U' 0 - invState μw μo μg .gas 1 0)) = 0 := by
        linear_combination μw * hsum0 + hdiff0
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hM.ne')
    · have : (μw + μo) * (coreyFlux μw μo μg U' 1 -
          coreyFlux μw μo μg (invState μw μo μg .gas 1) 1 -
          2 * (U' 1 - invState μw μo μg .gas 1 1)) = 0 := by
        linear_combination μo * hsum0 - hdiff0
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hM.ne')
  have hRHsym : MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg)
      (fastSpeed μw μo μg (invState μw μo μg .gas 1)) U' (invState μw μo μg .gas 1) := by
    rw [MeasureTheory.satisfiesRankineHugoniot_iff] at hRH ⊢
    rw [hfast1, ← neg_sub (coreyFlux μw μo μg _), hRH, ← smul_neg, neg_sub]
  have hjd := coreyJacobian_offLineState_det_trace hμw hμo hμg hK hlTdt.ne'
  have hB_eq : μo * (1 - d0) ^ 2 - μw * (1 + d0) ^ 2 = δ * d0 ^ 2 := by
    have hM2 : 2 * (μw + μo) ≠ 0 := by linarith
    dsimp only [d0, M, δ]; field_simp [hM2]; ring
  have hEq1 : d0 * μg * t0 ^ 2 - (μo * (1 - d0) ^ 2 - μw * (1 + d0) ^ 2) * (t0 - 1) = 0 := by
    rw [hB_eq]
    have hM2 : 2 * (μw + μo) ≠ 0 := by linarith
    have heq8' : (μo - μw) ^ 2 = 8 * μg * (μw + μo) := heq8
    dsimp only [d0, t0, M, δ]; field_simp [hM2]; linear_combination -((μo - μw) * heq8')
  have htr : 0 ≤ (t0 - 1) * (μw * (1 + d0) ^ 2 + μo * (1 - d0) ^ 2) +
      d0 * (μo * (1 - d0) ^ 2 - μw * (1 + d0) ^ 2) := by
    rw [hB_eq]; dsimp [t0]; positivity
  have hdet0 : (coreyJacobian μw μo μg U' - (2 : ℝ) • 1).det = 0 := by
    have := hjd.1; rw [← hsig_eq, this, hEq1]; ring
  have htr0 : 0 ≤ (coreyJacobian μw μo μg U').trace - 2 * 2 := by
    have hsub := hjd.2
    rw [show (coreyJacobian μw μo μg U').trace - 2 * 2 =
      (coreyJacobian μw μo μg U').trace -
        2 * (2 * (M - δ * d0 + μg * t0) /
          (μw * (1 + d0) ^ 2 + μo * (1 - d0) ^ 2 + μg * t0 ^ 2)) by rw [hsig_eq], hsub]
    exact div_nonneg (mul_nonneg (by linarith) htr) (sq_nonneg _)
  have hslow := (slowSpeed_eq_iff_det_zero_trace
    (jacDiscr_nonneg_of_mem_satTriangle hμw hμo hμg U')).mpr ⟨hdet0, htr0⟩
  exact ⟨U', hU'_mem, hU'_ne, hRHsym, by rw [hslow, hfast1]⟩

private lemma lt_eight_B_eq {μw μo d : ℝ} (hδ : μo - μw ≠ 0) :
    μo * (1 - d) ^ 2 - μw * (1 + d) ^ 2 =
      (μo - μw) * (1 - 2 * (μw + μo) / (μo - μw) * d + d ^ 2) := by
  field_simp [hδ]; ring

private lemma lt_eight_sU_lt {μw μo μg d t : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (hδ : 0 < μo - μw)
    (hd0 : 0 < d) (hd_half : d < 1 / 2)
    (hd_bound : 2 * (μw + μo) * d < μo - μw)
    (ht : t = ((μo - μw) * (1 - 3 * d ^ 2) + 2 * (μw + μo) * d ^ 3 +
        d * ((μo - μw) - (μw + μo) * d) ^ 2 / μg) / ((μo - μw) * (1 - d ^ 2)))
    (hK : 0 < (μw + μo) - (μo - μw) * d + μg * t) :
    sUmbilic (viscRatio μw μo μg .gas) <
      (μw + μo) * (1 - d ^ 2) / ((μw + μo) - (μo - μw) * d + μg * t) := by
  have hM : 0 < μw + μo := by linarith
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have hδMd : 0 < (μo - μw) - (μw + μo) * d := by nlinarith
  have h2Md : 0 < (μo - μw) - 2 * (μw + μo) * d := sub_pos.mpr hd_bound
  have hMδd : 0 < (μw + μo) - (μo - μw) * d := by nlinarith
  have hsU_eq : sUmbilic (viscRatio μw μo μg .gas) = (μw + μo) / (μw + μo + μg) := by
    rw [sUmbilic_apply, viscRatio_apply, effVisc_gas, gammaVisc_gas]
    field_simp [hμg.ne', (by linarith : μw + μo + μg ≠ 0)]; ring
  rw [hsU_eq, div_lt_div_iff₀ (by linarith) hK]
  have hmul : ((1 - d ^ 2) * (μw + μo + μg) - ((μw + μo) - (μo - μw) * d + μg * t)) *
      ((μo - μw) * (1 - d ^ 2)) =
      d ^ 2 * (((μo - μw) - (μw + μo) * d) * ((μw + μo) - (μo - μw) * d) +
        μg * ((μo - μw) - 2 * (μw + μo) * d + (μo - μw) * d ^ 2)) := by
    rw [ht]; field_simp [hδ.ne', h1d2.ne', hμg.ne']; ring
  have hrhs : 0 < d ^ 2 * (((μo - μw) - (μw + μo) * d) * ((μw + μo) - (μo - μw) * d) +
      μg * ((μo - μw) - 2 * (μw + μo) * d + (μo - μw) * d ^ 2)) :=
    mul_pos (sq_pos_of_pos hd0)
      (add_pos (mul_pos hδMd hMδd) (mul_pos hμg (by nlinarith [sq_pos_of_pos hd0])))
  have hpos : 0 < (1 - d ^ 2) * (μw + μo + μg) - ((μw + μo) - (μo - μw) * d + μg * t) :=
    pos_of_mul_pos_left (hmul ▸ hrhs) (mul_pos hδ h1d2).le
  nlinarith [sq_nonneg d]

private lemma lt_eight_s_le_one {μw μo μg d t : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (hδ : 0 < μo - μw)
    (hlt8 : (μo - μw) ^ 2 < 8 * μg * (μw + μo))
    (hd0 : 0 < d) (hd_half : d < 1 / 2) (hd_bound : 2 * (μw + μo) * d < μo - μw)
    (ht : t = ((μo - μw) * (1 - 3 * d ^ 2) + 2 * (μw + μo) * d ^ 3 +
        d * ((μo - μw) - (μw + μo) * d) ^ 2 / μg) / ((μo - μw) * (1 - d ^ 2)))
    (hK : 0 < (μw + μo) - (μo - μw) * d + μg * t) :
    (μw + μo) * (1 - d ^ 2) / ((μw + μo) - (μo - μw) * d + μg * t) ≤ 1 := by
  have hM : 0 < μw + μo := by linarith
  have hδM : μo - μw < μw + μo := by linarith
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  rw [div_le_one hK]
  have heq_sub :
      (((μw + μo) - (μo - μw) * d + μg * t) - (μw + μo) * (1 - d ^ 2)) *
        ((μo - μw) * (1 - d ^ 2)) =
      μg * ((μo - μw) * (1 - 3 * d ^ 2) + 2 * (μw + μo) * d ^ 3) +
        d ^ 2 * ((μo - μw) - (μw + μo) * d) * ((μo - μw) * d - (μw + μo)) := by
    rw [ht]; field_simp [hδ.ne', h1d2.ne', hμg.ne']; ring
  set u := 2 * (μw + μo) * d / (μo - μw)
  have hu0 : 0 < u := by positivity
  have hu1 : u < 1 := by dsimp only [u]; rw [div_lt_one hδ]; exact hd_bound
  set e := (μo - μw) / (μw + μo)
  have he0 : 0 < e := div_pos hδ hM
  have he1 : e < 1 := (div_lt_one hM).mpr hδM
  have hfac : 8 * (μw + μo) / (μo - μw) ^ 3 *
      ((μo - μw) ^ 2 / (8 * (μw + μo)) * ((μo - μw) * (1 - 3 * d ^ 2) + 2 * (μw + μo) * d ^ 3) +
        d ^ 2 * ((μo - μw) - (μw + μo) * d) * ((μo - μw) * d - (μw + μo))) =
      (1 - u) * (4 * (1 + u - u ^ 2) - e ^ 2 * u ^ 2 * (3 - 2 * u)) / 4 := by
    dsimp only [u, e]; field_simp [hδ.ne', hM.ne']; ring
  have h13 : 0 < 1 - 3 * d ^ 2 := by nlinarith
  have hpoly_13 : 0 < (μo - μw) * (1 - 3 * d ^ 2) + 2 * (μw + μo) * d ^ 3 := by
    linarith [mul_pos hδ h13, show 0 ≤ 2 * (μw + μo) * d ^ 3 by positivity]
  have hcmp1 : (μo - μw) ^ 2 / (8 * (μw + μo)) *
        ((μo - μw) * (1 - 3 * d ^ 2) + 2 * (μw + μo) * d ^ 3) <
      μg * ((μo - μw) * (1 - 3 * d ^ 2) + 2 * (μw + μo) * d ^ 3) := by
    have hltμ : (μo - μw) ^ 2 / (8 * (μw + μo)) < μg :=
      (div_lt_iff₀ (by positivity)).mpr (by linarith)
    exact mul_lt_mul_of_pos_right hltμ hpoly_13
  have hinner : 0 < (1 - u) * (4 * (1 + u - u ^ 2) - e ^ 2 * u ^ 2 * (3 - 2 * u)) / 4 := by
    have h32u : 0 ≤ 3 - 2 * u := by linarith
    have he2 : e ^ 2 * u ^ 2 * (3 - 2 * u) ≤ 1 * u ^ 2 * (3 - 2 * u) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg u)) h32u
    have hquad : 0 < 4 * (1 + u - u ^ 2) - u ^ 2 * (3 - 2 * u) := by
      rw [show 4 * (1 + u - u ^ 2) - u ^ 2 * (3 - 2 * u) =
        4 * (1 - u ^ 2) + u * (4 - 3 * u) + 2 * u ^ 3 by ring]
      linarith [show 0 < 4 * (1 - u ^ 2) by nlinarith,
        mul_pos hu0 (by linarith : 0 < 4 - 3 * u), show 0 < 2 * u ^ 3 by positivity]
    exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  have hcmp2 : 0 < (μo - μw) ^ 2 / (8 * (μw + μo)) *
        ((μo - μw) * (1 - 3 * d ^ 2) + 2 * (μw + μo) * d ^ 3) +
      d ^ 2 * ((μo - μw) - (μw + μo) * d) * ((μo - μw) * d - (μw + μo)) :=
    pos_of_mul_pos_right (hfac ▸ hinner) (by positivity)
  have hpos : 0 < (((μw + μo) - (μo - μw) * d + μg * t) - (μw + μo) * (1 - d ^ 2)) *
      ((μo - μw) * (1 - d ^ 2)) := by linarith
  linarith [pos_of_mul_pos_left hpos (mul_pos hδ h1d2).le]

private lemma lt_eight_kd_identity {μw μo μg d t : ℝ} (hμg : μg ≠ 0)
    (hK : (μw + μo) - (μo - μw) * d + μg * t ≠ 0) :
    (((μw + μo) - (μo - μw) * d + μg * t) *
        reducedDenom ((μw + μo) / μg)
          ((μw + μo) * (1 - d ^ 2) / ((μw + μo) - (μo - μw) * d + μg * t)) -
        ((μw + μo) * (1 - d ^ 2) / ((μw + μo) - (μo - μw) * d + μg * t)) *
          (μw * (1 + d) ^ 2 + μo * (1 - d) ^ 2 + μg * t ^ 2)) *
        ((μw + μo) - (μo - μw) * d + μg * t) -
      (μw + μo) * d * (d * μg * t ^ 2 - (μo * (1 - d) ^ 2 - μw * (1 + d) ^ 2) * (t - 1)) =
      (μw + μo) * d * ((μo - μw) * (1 - 3 * d ^ 2) + 2 * (μw + μo) * d ^ 3 +
        d * ((μo - μw) - (μw + μo) * d) ^ 2 / μg - (μo - μw) * (1 - d ^ 2) * t) := by
  rw [reducedDenom_apply]
  field_simp [hμg, hK]
  ring

private lemma lt_eight_witness_verify {μw μo μg d t : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (hδ : 0 < μo - μw)
    (hd0 : 0 < d) (hd_half : d < 1 / 2) (ht_gt1 : 1 < t)
    (ht : t = ((μo - μw) * (1 - 3 * d ^ 2) + 2 * (μw + μo) * d ^ 3 +
        d * ((μo - μw) - (μw + μo) * d) ^ 2 / μg) / ((μo - μw) * (1 - d ^ 2)))
    (hEq1 : d * μg * t ^ 2 - (μo * (1 - d) ^ 2 - μw * (1 + d) ^ 2) * (t - 1) = 0)
    (hB_pos : 0 < μo * (1 - d) ^ 2 - μw * (1 + d) ^ 2)
    (hK : 0 < (μw + μo) - (μo - μw) * d + μg * t)
    (hsU : sUmbilic (viscRatio μw μo μg .gas) <
      (μw + μo) * (1 - d ^ 2) / ((μw + μo) - (μo - μw) * d + μg * t)) :
    let K := (μw + μo) - (μo - μw) * d + μg * t
    let s := (μw + μo) * (1 - d ^ 2) / K
    let U' := offLineState μw μo μg d t
    U' ∈ satTriangle ∧ U' ≠ invState μw μo μg .gas s ∧
      MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg)
        (fastSpeed μw μo μg (invState μw μo μg .gas s)) U' (invState μw μo μg .gas s) ∧
      slowSpeed μw μo μg U' = fastSpeed μw μo μg (invState μw μo μg .gas s) := by
  intro K s U'
  have hM : 0 < μw + μo := by linarith
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have hs_pos : 0 < s := div_pos (mul_pos hM h1d2) hK
  have hU'_mem : U' ∈ satTriangle := by
    rw [mem_satTriangle_iff]
    refine ⟨?_, ?_, ?_⟩
    · simp only [U', offLineState_zero]
      exact div_nonneg (mul_nonneg hμw.le (by linarith)) hK.le
    · simp only [U', offLineState_one]
      exact div_nonneg (mul_nonneg hμo.le (by linarith)) hK.le
    · have hsg : 0 ≤ satGas U' := by
        rw [satGas_offLineState hK.ne']; exact div_nonneg (by positivity) hK.le
      simp only [satGas_apply] at hsg; linarith
  have hU'_ne : U' ≠ invState μw μo μg .gas s := by
    intro heq
    have hfun : invFunctional μw μo μg .gas (U' - invVertex .gas) = 0 := by
      rw [heq]; exact invFunctional_invState_sub_invVertex (effVisc_pos hμw hμo hμg .gas).ne' s
    simp only [invFunctional_gas, Pi.sub_apply, invVertex_gas, vertexG_zero, vertexG_one,
      sub_zero, U', offLineState_zero, offLineState_one] at hfun
    have h0 : 2 * μw * μo * d / K = 0 := by
      have : μo * (μw * (1 + d) / K) - μw * (μo * (1 - d) / K) = 2 * μw * μo * d / K := by
        field_simp [hK.ne']; ring
      linarith
    have hp : 0 < 2 * μw * μo * d / K := div_pos (by positivity) hK
    linarith
  have hlTdt : 0 < μw * (1 + d) ^ 2 + μo * (1 - d) ^ 2 + μg * t ^ 2 := by positivity
  set lTdt := μw * (1 + d) ^ 2 + μo * (1 - d) ^ 2 + μg * t ^ 2
  set σ := 2 * K / lTdt
  have hK_eq_s : s * K = (μw + μo) * (1 - d ^ 2) := by
    dsimp only [s]; rw [div_mul_cancel₀ _ hK.ne']
  have hsig_eq : σ = lambdaA μw μo μg .gas s := by
    have ht_diff : (μo - μw) * (1 - 3 * d ^ 2) + 2 * (μw + μo) * d ^ 3 +
        d * ((μo - μw) - (μw + μo) * d) ^ 2 / μg - (μo - μw) * (1 - d ^ 2) * t = 0 := by
      rw [ht, mul_div_cancel₀ _ (mul_ne_zero hδ.ne' h1d2.ne'), sub_self]
    have hid_kd := lt_eight_kd_identity hμg.ne' hK.ne'
    rw [hEq1, mul_zero, sub_zero, ht_diff, mul_zero] at hid_kd
    have hKD : K * reducedDenom ((μw + μo) / μg) s - s * lTdt = 0 :=
      (mul_eq_zero.mp hid_kd).resolve_right hK.ne'
    have hν_gas : viscRatio μw μo μg .gas = (μw + μo) / μg := by simp [viscRatio_apply]
    rw [lambdaA_eq_reduced hμw hμo hμg .gas s, hν_gas]
    have hD := (reducedDenom_pos (div_pos hM hμg) s).ne'
    dsimp only [σ]
    rw [div_eq_div_iff hlTdt.ne' hD]; linarith
  have hid := offLine_rh_identities (s := s) (σ := σ) hμw hμo hμg hK hlTdt
  have hdiff0 : μo * (coreyFlux μw μo μg U' 0 - coreyFlux μw μo μg (invState μw μo μg .gas s) 0 -
      σ * (U' 0 - invState μw μo μg .gas s 0)) -
      μw * (coreyFlux μw μo μg U' 1 - coreyFlux μw μo μg (invState μw μo μg .gas s) 1 -
      σ * (U' 1 - invState μw μo μg .gas s 1)) = 0 := by
    have h2 : 2 / lTdt - σ / K = 0 := by
      dsimp only [σ]
      rw [div_div, mul_comm lTdt K, ← div_div, mul_div_cancel_right₀ _ hK.ne', sub_self]
    rw [hid.1, h2, mul_zero]
  have hsum0 : (coreyFlux μw μo μg U' 0 - coreyFlux μw μo μg (invState μw μo μg .gas s) 0 -
      σ * (U' 0 - invState μw μo μg .gas s 0)) +
      (coreyFlux μw μo μg U' 1 - coreyFlux μw μo μg (invState μw μo μg .gas s) 1 -
      σ * (U' 1 - invState μw μo μg .gas s 1)) = 0 := by
    rw [hid.2 rfl hsig_eq, hK_eq_s, sub_self, zero_div]
  have hRH : MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ
      (invState μw μo μg .gas s) U' := by
    rw [MeasureTheory.satisfiesRankineHugoniot_iff]
    ext i; fin_cases i <;> simp only [Fin.reduceFinMk, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    · have : (μw + μo) * (coreyFlux μw μo μg U' 0 -
          coreyFlux μw μo μg (invState μw μo μg .gas s) 0 -
          σ * (U' 0 - invState μw μo μg .gas s 0)) = 0 := by
        linear_combination μw * hsum0 + hdiff0
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hM.ne')
    · have : (μw + μo) * (coreyFlux μw μo μg U' 1 -
          coreyFlux μw μo μg (invState μw μo μg .gas s) 1 -
          σ * (U' 1 - invState μw μo μg .gas s 1)) = 0 := by
        linear_combination μo * hsum0 - hdiff0
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hM.ne')
  have hfast : fastSpeed μw μo μg (invState μw μo μg .gas s) = σ := by
    rw [(speeds_invState_of_sUmbilic_le hμw hμo hμg .gas hsU.le).2, hsig_eq]
  have hRHsym : MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg)
      (fastSpeed μw μo μg (invState μw μo μg .gas s)) U' (invState μw μo μg .gas s) := by
    rw [MeasureTheory.satisfiesRankineHugoniot_iff] at hRH ⊢
    rw [hfast, ← neg_sub (coreyFlux μw μo μg _), hRH, ← smul_neg, neg_sub]
  have hjd := coreyJacobian_offLineState_det_trace hμw hμo hμg hK hlTdt.ne'
  have hdet0 : (coreyJacobian μw μo μg U' - σ • 1).det = 0 := by
    have := hjd.1
    change (coreyJacobian μw μo μg U' - σ • 1).det =
      -4 * K ^ 2 * d * (d * μg * t ^ 2 - (μo * (1 - d) ^ 2 - μw * (1 + d) ^ 2) * (t - 1)) /
        lTdt ^ 3 at this
    rw [this, hEq1, mul_zero, zero_div]
  have htr : 0 ≤ (t - 1) * (μw * (1 + d) ^ 2 + μo * (1 - d) ^ 2) +
      d * (μo * (1 - d) ^ 2 - μw * (1 + d) ^ 2) := by
    have hA_pos : 0 < μw * (1 + d) ^ 2 + μo * (1 - d) ^ 2 := by positivity
    nlinarith [mul_pos hA_pos (sub_pos.mpr ht_gt1), mul_pos hd0 hB_pos]
  have htr0 : 0 ≤ (coreyJacobian μw μo μg U').trace - 2 * σ := by
    have := hjd.2; rw [this]
    exact div_nonneg (mul_nonneg (by linarith) htr) (sq_nonneg _)
  have hslow := (slowSpeed_eq_iff_det_zero_trace
    (jacDiscr_nonneg_of_mem_satTriangle hμw hμo hμg U')).mpr ⟨hdet0, htr0⟩
  exact ⟨hU'_mem, hU'_ne, hRHsym, by rw [hslow, hfast]⟩

/-- Explicit IVT branch when `δ^2 < 8 μ_g M`: parameterizes `t(d)`, `K(d)`, `s(d)`, `Eq_1(d)/d`
on `d ∈ [0, δ / (2 M)]` and locates a root `d_* ∈ (0, δ / (2 M))` giving a mixed double contact
pair `(𝒳^G, X^G)` in `Ω` with `s(d_*) ∈ (s_U, 1]`. -/
private lemma mixedContact_gas_lt_eight_witness {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg)
    (hIIO : μg < μo - μw) (hlt8 : (μo - μw) ^ 2 < 8 * μg * (μw + μo)) :
    ∃ s ∈ Ioc (sUmbilic (viscRatio μw μo μg .gas)) 1,
      ∃ U' ∈ satTriangle, U' ≠ invState μw μo μg .gas s ∧
        MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg)
          (fastSpeed μw μo μg (invState μw μo μg .gas s)) U' (invState μw μo μg .gas s) ∧
        slowSpeed μw μo μg U' = fastSpeed μw μo μg (invState μw μo μg .gas s) := by
  set M := μw + μo
  set δ := μo - μw
  have hM : 0 < M := by linarith
  have hδ : 0 < δ := by linarith
  set d0 := δ / (2 * M)
  have hd0_pos : 0 < d0 := by positivity
  have hd0_lt : d0 < 1 / 2 := by
    dsimp [d0]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  let tf : ℝ → ℝ := fun d ↦
    (δ * (1 - 3 * d ^ 2) + 2 * M * d ^ 3 + d * (δ - M * d) ^ 2 / μg) / (δ * (1 - d ^ 2))
  let Bf : ℝ → ℝ := fun d ↦ μo * (1 - d) ^ 2 - μw * (1 + d) ^ 2
  let φ : ℝ → ℝ := fun d ↦
    μg * (tf d) ^ 2 - (δ * (1 - 2 * M / δ * d + d ^ 2)) *
      ((δ - M * d) * ((δ - M * d) / μg - 2 * d) / (δ * (1 - d ^ 2)))
  have htf_cont : ContinuousOn tf (Icc 0 d0) := by
    refine ContinuousOn.div ?_ ?_ fun d hd ↦ ?_
    · refine (((continuousOn_const.mul (continuousOn_const.sub
          (continuousOn_const.mul (continuousOn_pow 2)))).add
        (continuousOn_const.mul (continuousOn_pow 3))).add
        (((continuousOn_id.mul ((continuousOn_const.sub
          (continuousOn_const.mul continuousOn_id)).pow 2)).div_const μg)))
    · exact continuousOn_const.mul (continuousOn_const.sub (continuousOn_pow 2))
    · have hd1 : d < 1 := lt_trans (lt_of_le_of_lt hd.2 hd0_lt) (by norm_num)
      exact mul_ne_zero hδ.ne' (by nlinarith [hd.1])
  have hφ_cont : ContinuousOn φ (Icc 0 d0) := by
    refine (continuousOn_const.mul (htf_cont.pow 2)).sub ?_
    refine (continuousOn_const.mul ((continuousOn_const.sub
      (continuousOn_const.mul continuousOn_id)).add (continuousOn_pow 2))).mul ?_
    refine ContinuousOn.div ?_ ?_ fun d hd ↦ ?_
    · exact (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).mul
        (((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).div_const μg).sub
          (continuousOn_const.mul continuousOn_id))
    · exact continuousOn_const.mul (continuousOn_const.sub (continuousOn_pow 2))
    · have hd1 : d < 1 := lt_trans (lt_of_le_of_lt hd.2 hd0_lt) (by norm_num)
      exact mul_ne_zero hδ.ne' (by nlinarith [hd.1])
  have hφ0 : φ 0 < 0 := by
    have htf0 : tf 0 = 1 := by dsimp [tf]; field_simp [hδ.ne']; ring
    have hφ0_eq : φ 0 = (μg ^ 2 - δ ^ 2) / μg := by
      dsimp only [φ]; rw [htf0]; field_simp [hδ.ne', hμg.ne']; ring
    rw [hφ0_eq]
    exact div_neg_of_neg_of_pos (by nlinarith) hμg
  have hφd0 : 0 < φ d0 := by
    set x := d0 ^ 2
    set y := δ ^ 2 / (8 * μg * M)
    have hx0 : 0 < x := sq_pos_of_pos hd0_pos
    have hx14 : x < 1 / 4 := by
      have : d0 ^ 2 < (1 / 2) ^ 2 := pow_lt_pow_left₀ hd0_lt hd0_pos.le (by norm_num)
      linarith
    have hy0 : 0 < y := by positivity
    have hy1 : y < 1 := (div_lt_one (by positivity)).mpr hlt8
    have htf_d0 : tf d0 = (1 - 2 * x + y) / (1 - x) := by
      dsimp only [tf, x, y, d0]; field_simp [hδ.ne', hM.ne', hμg.ne', (by linarith : 1 - x ≠ 0)]
      ring
    have hφ_eq : φ d0 = μg * ((1 - y) * ((1 - 2 * x) ^ 2 + (3 - 4 * x) * y)) / (1 - x) ^ 2 := by
      dsimp only [φ]; rw [htf_d0]
      have h1x : 1 - x ≠ 0 := by linarith
      have h1d0 : 1 - d0 ^ 2 = 1 - x := rfl
      rw [h1d0]; dsimp only [y, x, d0]; field_simp [hδ.ne', hM.ne', hμg.ne', h1x]; ring
    rw [hφ_eq]
    have hfac : 0 < (1 - y) * ((1 - 2 * x) ^ 2 + (3 - 4 * x) * y) :=
      mul_pos (by linarith) (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by linarith) hy0))
    exact div_pos (mul_pos hμg hfac) (pow_pos (by linarith) 2)
  have h0mem : (0 : ℝ) ∈ Set.uIcc (φ 0) (φ d0) :=
    Set.mem_uIcc.mpr (Or.inl ⟨hφ0.le, hφd0.le⟩)
  obtain ⟨d, hd_mem, hφd⟩ := intermediate_value_uIcc ((Set.uIcc_of_le hd0_pos.le).symm ▸ hφ_cont)
    h0mem
  rw [Set.uIcc_of_le hd0_pos.le] at hd_mem
  have hd_pos : 0 < d := by
    rcases eq_or_lt_of_le hd_mem.1 with rfl | hp
    · linarith
    · exact hp
  have hd_lt : d < d0 := by
    rcases eq_or_lt_of_le hd_mem.2 with rfl | hlt
    · linarith
    · exact hlt
  have hd_half : d < 1 / 2 := hd_lt.trans hd0_lt
  set t := tf d
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith [hd_pos]
  have ht_pos : 0 < t := by
    dsimp only [t, tf]
    refine div_pos ?_ (mul_pos hδ h1d2)
    have h13 : 0 < 1 - 3 * d ^ 2 := by nlinarith [hd_pos]
    have h2 : 0 ≤ 2 * M * d ^ 3 := by positivity
    have h3 : 0 ≤ d * (δ - M * d) ^ 2 / μg := by positivity
    linarith [mul_pos hδ h13]
  have hK : 0 < M - δ * d + μg * t := by
    have hMδ : 0 < M - δ * d := by nlinarith [hd_pos]
    linarith [mul_pos hμg ht_pos]
  have hd_bound : 2 * M * d < δ := by
    have : d * (2 * M) < δ := (lt_div_iff₀ (by positivity)).mp hd_lt
    linarith
  have hB_eq : Bf d = δ * (1 - 2 * M / δ * d + d ^ 2) := lt_eight_B_eq hδ.ne'
  have hB_pos : 0 < Bf d := by
    rw [hB_eq]
    have hlin : 0 ≤ 1 - 2 * M / δ * d := by
      have : 2 * M / δ * d < 1 := by field_simp [hδ.ne']; linarith [hd_bound]
      linarith
    exact mul_pos hδ (by nlinarith [sq_pos_of_pos hd_pos])
  have ht_sub_one : t - 1 = d * (δ - M * d) * ((δ - M * d) / μg - 2 * d) / (δ * (1 - d ^ 2)) := by
    dsimp only [t, tf]; field_simp [hδ.ne', h1d2.ne', hμg.ne']; ring
  have hEq1 : d * μg * t ^ 2 - Bf d * (t - 1) = 0 := by
    have hfac : d * μg * t ^ 2 - Bf d * (t - 1) = d * φ d := by
      dsimp only [φ, t]; rw [hB_eq, ht_sub_one]; ring
    rw [hfac, hφd, mul_zero]
  have ht_gt_one : 1 < t := by
    have : 0 < Bf d * (t - 1) := by
      have : 0 < d * μg * t ^ 2 := mul_pos (mul_pos hd_pos hμg) (sq_pos_of_pos ht_pos)
      linarith
    linarith [pos_of_mul_pos_right this hB_pos.le]
  have hsU : sUmbilic (viscRatio μw μo μg .gas) < M * (1 - d ^ 2) / (M - δ * d + μg * t) :=
    lt_eight_sU_lt hμw hμo hμg hδ hd_pos hd_half hd_bound rfl hK
  have hs1 : M * (1 - d ^ 2) / (M - δ * d + μg * t) ≤ 1 :=
    lt_eight_s_le_one hμw hμo hμg hδ hlt8 hd_pos hd_half hd_bound rfl hK
  obtain ⟨hUm, hUne, hRH, hslow⟩ :=
    lt_eight_witness_verify hμw hμo hμg hδ hd_pos hd_half ht_gt_one rfl hEq1 hB_pos hK hsU
  exact ⟨M * (1 - d ^ 2) / (M - δ * d + μg * t), ⟨hsU, hs1⟩, _, hUm, hUne, hRH, hslow⟩

private lemma mixedContact_gas_IIO_iff {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg)
    (hIIO : umbilicPoint μw μo μg ∈ regionIIO) :
    (∃ s ∈ Ioc (sUmbilic (viscRatio μw μo μg .gas)) 1,
      ∃ U' ∈ satTriangle, U' ≠ invState μw μo μg .gas s ∧ ∃ σ : ℝ,
        MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ
          U' (invState μw μo μg .gas s) ∧
        slowSpeed μw μo μg U' = σ ∧
        σ = fastSpeed μw μo μg (invState μw μo μg .gas s)) ↔
      (viscRatioMinus μw μo μg .gas) ^ 2 / viscRatio μw μo μg .gas ≤ 8 := by
  have hcor := (cor_nuUmbilic hμw hμo hμg).1.mp hIIO
  have hμ_IIO : μg < μo - μw := by
    have hoil := hcor.1
    rw [viscRatio_apply, effVisc_oil, gammaVisc_oil, div_lt_one hμo] at hoil; linarith
  rw [viscRatioMinus_sq_div_viscRatio_eq hμw hμo hμg .gas, effViscMinus_gas, gammaVisc_gas,
    effVisc_gas, div_le_iff₀ (by positivity)]
  constructor
  · rintro ⟨s, ⟨hsU, hs1⟩, U', hU'_mem, hU'_ne, σ, hRH, hslow, hfast⟩
    by_contra hgt8
    push Not at hgt8
    have hgt8' : 8 * μg * (μw + μo) < (μo - μw) ^ 2 := by
      have : (μw - μo) ^ 2 = (μo - μw) ^ 2 := by ring
      linarith
    have hσ_lam : σ = lambdaA μw μo μg .gas s := by
      rw [hfast, (speeds_invState_of_sUmbilic_le hμw hμo hμg .gas hsU.le).2]
    have hs0 : 0 < s := (sUmbilic_mem_Ioo (viscRatio_pos hμw hμo hμg .gas)).1.trans hsU
    by_cases hon : invFunctional μw μo μg .gas (U' - invVertex .gas) = 0
    · obtain ⟨s', hs', rfl⟩ :=
        (mem_stateSegment_invOpposite_iff hμw hμo hμg .gas).mp ⟨hU'_mem, hon⟩
      have hne' : s' ≠ s := fun h ↦ hU'_ne (by rw [h])
      exact no_same_line_mixed_gt_sUmbilic hμw hμo hμg hcor.2.1 hs'.1 hsU hne' hRH hslow hfast
    · obtain ⟨d, _, _, hG0, hGd0⟩ := offLine_double_root_of_mixedContact hμw hμo hμg hs0 hU'_mem
        hon (hσ_lam ▸ hRH) (hslow.trans hσ_lam)
      exact no_double_root_cubicG_of_gt hμw hμo hμg hμ_IIO hgt8' hsU hs1 hG0 hGd0
  · intro hle8
    have hle8' : (μo - μw) ^ 2 ≤ 8 * μg * (μw + μo) := by
      have : (μo - μw) ^ 2 = (μw - μo) ^ 2 := by ring
      linarith
    rcases eq_or_lt_of_le hle8' with heq8 | hlt8
    · obtain ⟨U', hU'_mem, hU'_ne, hRH, hslow⟩ :=
        mixedContact_gas_eq_eight_witness hμw hμo hμg hμ_IIO heq8
      exact ⟨1, ⟨(sUmbilic_mem_Ioo (viscRatio_pos hμw hμo hμg .gas)).2, le_rfl⟩,
        U', hU'_mem, hU'_ne, _, hRH, hslow, rfl⟩
    · obtain ⟨s, hs, U', hU'_mem, hU'_ne, hRH, hslow⟩ :=
        mixedContact_gas_lt_eight_witness hμw hμo hμg hμ_IIO hlt8
      exact ⟨s, hs, U', hU'_mem, hU'_ne, _, hRH, hslow, rfl⟩

/-- Mixed double contact characterization on the invariant segment `(U, D]` of `[G, D]`
(`lemm:MixedContact`, L800–861): for `U ∈ II_O ∪ II_W`, there exists a mixed double contact state
`X^G = invState Γ s` with `s ∈ (s_U, 1]` and conjugate `𝒳^G ∈ Ω \ {X^G}` satisfying
`λ_s(𝒳^G) = σ(𝒳^G; X^G) = λ_f(X^G)` iff `(ν_G^-)^2 / ν_G ≤ 8`. -/
theorem mixedContact_gas_iff {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg)
    (hII : umbilicPoint μw μo μg ∈ regionIIO ∨ umbilicPoint μw μo μg ∈ regionIIW) :
    (∃ s ∈ Ioc (sUmbilic (viscRatio μw μo μg .gas)) 1,
      ∃ U' ∈ satTriangle, U' ≠ invState μw μo μg .gas s ∧ ∃ σ : ℝ,
        MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ
          U' (invState μw μo μg .gas s) ∧
        slowSpeed μw μo μg U' = σ ∧
        σ = fastSpeed μw μo μg (invState μw μo μg .gas s)) ↔
      (viscRatioMinus μw μo μg .gas) ^ 2 / viscRatio μw μo μg .gas ≤ 8 := by
  rcases hII with hIIO | hIIW
  · exact mixedContact_gas_IIO_iff hμw hμo hμg hIIO
  · have hIIO' : umbilicPoint μo μw μg ∈ regionIIO := by
      refine mem_regionIIO_iff.mpr
        ⟨satTriangleInterior_subset (umbilicPoint_mem_satTriangleInterior hμo hμw hμg), ?_⟩
      rw [umbilicPoint_one, show μo + μw + μg = μw + μo + μg by ring]
      simpa only [umbilicPoint_zero] using (mem_regionIIW_iff.mp hIIW).2
    have hiff := mixedContact_gas_IIO_iff hμo hμw hμg hIIO'
    have hν_eq : viscRatio μo μw μg .gas = viscRatio μw μo μg .gas := by
      simp [viscRatio_apply, add_comm]
    have hrat_eq : (viscRatioMinus μo μw μg .gas) ^ 2 / viscRatio μo μw μg .gas =
        (viscRatioMinus μw μo μg .gas) ^ 2 / viscRatio μw μo μg .gas := by
      rw [viscRatioMinus_sq_div_viscRatio_eq hμo hμw hμg .gas,
        viscRatioMinus_sq_div_viscRatio_eq hμw hμo hμg .gas]
      simp only [effViscMinus_gas, gammaVisc_gas, effVisc_gas]
      ring
    rw [hrat_eq, hν_eq] at hiff
    rw [← hiff]
    constructor
    · rintro ⟨s, hs, U', hU', hne, σ, hRH, hslow, hfast⟩
      refine ⟨s, hs, swapWO U', swapWO_mem_satTriangle_iff.mpr hU', ?_, σ, ?_, ?_, ?_⟩
      · intro heq; apply hne; apply swapWO_injective
        rwa [invState_gas_swapWO]
      · rwa [← invState_gas_swapWO, satisfiesRankineHugoniot_swapWO_iff]
      · rwa [slowSpeed_swapWO hμw hμo hμg]
      · rwa [← invState_gas_swapWO, fastSpeed_swapWO hμw hμo hμg]
    · rintro ⟨s, hs, V', hV', hne, σ, hRH, hslow, hfast⟩
      refine ⟨s, hs, swapWO V', swapWO_mem_satTriangle_iff.mpr hV', ?_, σ, ?_, ?_, ?_⟩
      · intro heq; apply hne; apply swapWO_injective
        simpa [invState_gas_swapWO] using heq
      · rw [← satisfiesRankineHugoniot_swapWO_iff, swapWO_swapWO, invState_gas_swapWO]; exact hRH
      · rw [slowSpeed_swapWO hμo hμw hμg V', hslow]
      · rwa [← invState_gas_swapWO, fastSpeed_swapWO hμw hμo hμg] at hfast

/-- Boundary characterization `\eqref{eq:mixedcontact0}`–`\eqref{eq:mixedcontact15}` at `X^G = D`:
in `II_O ∪ II_W`, an off-line mixed double contact state `𝒳^G ∈ Ω \ [G, D]` at `X^G = D` exists
if and only if `(ν_G^-)^2 / ν_G = 8`. -/
theorem mixedContact_endpoint_D_iff {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg)
    (hII : umbilicPoint μw μo μg ∈ regionIIO ∨ umbilicPoint μw μo μg ∈ regionIIW) :
    (∃ U' ∈ satTriangle, invFunctional μw μo μg .gas (U' - invVertex .gas) ≠ 0 ∧ ∃ σ : ℝ,
      MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ
        U' (invOpposite μw μo μg .gas) ∧
      slowSpeed μw μo μg U' = σ ∧
      σ = fastSpeed μw μo μg (invOpposite μw μo μg .gas)) ↔
      (viscRatioMinus μw μo μg .gas) ^ 2 / viscRatio μw μo μg .gas = 8 := by
  have hcheck_IIO : ∀ mw mo mg : ℝ, 0 < mw → 0 < mo → 0 < mg →
      umbilicPoint mw mo mg ∈ regionIIO →
      ((∃ U' ∈ satTriangle, invFunctional mw mo mg .gas (U' - invVertex .gas) ≠ 0 ∧ ∃ σ : ℝ,
        MeasureTheory.SatisfiesRankineHugoniot (coreyFlux mw mo mg) σ
          U' (invOpposite mw mo mg .gas) ∧
        slowSpeed mw mo mg U' = σ ∧
        σ = fastSpeed mw mo mg (invOpposite mw mo mg .gas)) ↔
        (viscRatioMinus mw mo mg .gas) ^ 2 / viscRatio mw mo mg .gas = 8) := by
    intro mw mo mg hmw hmo hmg hO
    have hcor := (cor_nuUmbilic hmw hmo hmg).1.mp hO
    have hμ_IIO : mg < mo - mw := by
      have hoil := hcor.1
      rw [viscRatio_apply, effVisc_oil, gammaVisc_oil, div_lt_one hmo] at hoil; linarith
    rw [viscRatioMinus_sq_div_viscRatio_eq hmw hmo hmg .gas, effViscMinus_gas, gammaVisc_gas,
      effVisc_gas, div_eq_iff (by positivity)]
    constructor
    · rintro ⟨U', hU'_mem, hon, σ, hRH, hslow, hfast⟩
      rw [← invState_one mw mo mg .gas] at hRH hfast
      have hσ_lam : σ = lambdaA mw mo mg .gas 1 := by
        rw [hfast, (speeds_invState_of_sUmbilic_le hmw hmo hmg .gas
          (sUmbilic_mem_Ioo (viscRatio_pos hmw hmo hmg .gas)).2.le).2]
      obtain ⟨d, _, _, hG1, hGd1⟩ := offLine_double_root_of_mixedContact hmw hmo hmg one_pos
        hU'_mem hon (hσ_lam ▸ hRH) (hslow.trans hσ_lam)
      have hG1_fac : cubicG mw mo mg 1 d =
          ((mw + mo) * d - (mo - mw)) * ((mw + mo) * d ^ 2 - (mo - mw) * d + 2 * mg) := by
        rw [cubicG_apply]; field_simp [hmg.ne']; ring
      have hGd1_fac : cubicGDeriv mw mo mg 1 d =
          3 * (mw + mo) ^ 2 * d ^ 2 - 4 * (mw + mo) * (mo - mw) * d +
            (mo - mw) ^ 2 + 2 * (mw + mo) * mg := by
        rw [cubicGDeriv_apply]; ring
      rw [hG1_fac] at hG1
      rcases mul_eq_zero.mp hG1 with hlin | hquad
      · have hd_eq : d = (mo - mw) / (mw + mo) := by
          rw [eq_div_iff (by linarith)]; linarith
        rw [hd_eq] at hGd1 hGd1_fac
        have hval : 3 * (mw + mo) ^ 2 * ((mo - mw) / (mw + mo)) ^ 2 -
            4 * (mw + mo) * (mo - mw) * ((mo - mw) / (mw + mo)) +
            (mo - mw) ^ 2 + 2 * (mw + mo) * mg = 2 * (mw + mo) * mg := by
          field_simp [(by linarith : mw + mo ≠ 0)]; ring
        have hpos : 0 < 2 * (mw + mo) * mg := by positivity
        linarith
      · have hprod : cubicGDeriv mw mo mg 1 d =
            (mw + mo) * ((mw + mo) * d ^ 2 - (mo - mw) * d + 2 * mg) +
              ((mw + mo) * d - (mo - mw)) * (2 * (mw + mo) * d - (mo - mw)) := by
          rw [hGd1_fac]; ring
        rw [hquad, mul_zero, zero_add] at hprod
        have hlin_ne : (mw + mo) * d - (mo - mw) ≠ 0 := by
          intro h0
          have : d = (mo - mw) / (mw + mo) := by rw [eq_div_iff (by linarith)]; linarith
          rw [this] at hquad
          have : (mw + mo) * ((mo - mw) / (mw + mo)) ^ 2 - (mo - mw) * ((mo - mw) / (mw + mo)) +
              2 * mg = 2 * mg := by field_simp [(by linarith : mw + mo ≠ 0)]; ring
          linarith
        have hd_half_eq : 2 * (mw + mo) * d - (mo - mw) = 0 :=
          (mul_eq_zero.mp (hGd1 ▸ hprod.symm)).resolve_left hlin_ne
        have hd0_val : d = (mo - mw) / (2 * (mw + mo)) := by
          rw [eq_div_iff (by linarith)]; linarith
        rw [hd0_val] at hquad
        have h8eq : 8 * mg * (mw + mo) - (mw - mo) ^ 2 = 0 := by
          have hmul : 4 * (mw + mo) * ((mw + mo) * ((mo - mw) / (2 * (mw + mo))) ^ 2 -
              (mo - mw) * ((mo - mw) / (2 * (mw + mo))) + 2 * mg) =
              8 * mg * (mw + mo) - (mw - mo) ^ 2 := by
            field_simp [(by linarith : mw + mo ≠ 0)]; ring
          rw [← hmul, hquad, mul_zero]
        linarith
    · intro heq8
      have heq8' : (mo - mw) ^ 2 = 8 * mg * (mw + mo) := by
        have : (mw - mo) ^ 2 = (mo - mw) ^ 2 := by ring
        linarith
      obtain ⟨U', hU'_mem, hU'_ne, hRH, hslow⟩ :=
        mixedContact_gas_eq_eight_witness hmw hmo hmg hμ_IIO heq8'
      have hon : invFunctional mw mo mg .gas (U' - invVertex .gas) ≠ 0 := by
        intro h0
        have := eq_invState_of_invFunctional_eq_zero (effVisc_pos hmw hmo hmg .gas).ne' h0
        have hs' : effSat .gas U' ∈ Icc (0 : ℝ) 1 := effSat_mem_Icc_of_mem_satTriangle .gas hU'_mem
        exact no_same_line_mixed_gt_sUmbilic hmw hmo hmg hcor.2.1 hs'.1
          (sUmbilic_mem_Ioo (viscRatio_pos hmw hmo hmg .gas)).2
          (fun heq_s ↦ hU'_ne (by rw [this, heq_s]))
          (by rw [← this]; exact hRH) (by rw [← this]; exact hslow) rfl
      refine ⟨U', hU'_mem, hon, _, ?_, hslow, ?_⟩
      · rwa [← invState_one]
      · rw [← invState_one]
  rcases hII with hIIO | hIIW
  · exact hcheck_IIO μw μo μg hμw hμo hμg hIIO
  · have hIIO' : umbilicPoint μo μw μg ∈ regionIIO := by
      refine mem_regionIIO_iff.mpr
        ⟨satTriangleInterior_subset (umbilicPoint_mem_satTriangleInterior hμo hμw hμg), ?_⟩
      rw [umbilicPoint_one, show μo + μw + μg = μw + μo + μg by ring]
      simpa only [umbilicPoint_zero] using (mem_regionIIW_iff.mp hIIW).2
    have hiff := hcheck_IIO μo μw μg hμo hμw hμg hIIO'
    have hrat_eq : (viscRatioMinus μo μw μg .gas) ^ 2 / viscRatio μo μw μg .gas =
        (viscRatioMinus μw μo μg .gas) ^ 2 / viscRatio μw μo μg .gas := by
      rw [viscRatioMinus_sq_div_viscRatio_eq hμo hμw hμg .gas,
        viscRatioMinus_sq_div_viscRatio_eq hμw hμo hμg .gas]
      simp only [effViscMinus_gas, gammaVisc_gas, effVisc_gas]
      ring
    rw [hrat_eq] at hiff
    rw [← hiff]
    constructor
    · rintro ⟨U', hU', hon, σ, hRH, hslow, hfast⟩
      refine ⟨swapWO U', swapWO_mem_satTriangle_iff.mpr hU', ?_, σ, ?_, ?_, ?_⟩
      · intro h0; apply hon
        simp only [invFunctional_gas, Pi.sub_apply, invVertex_gas, vertexG_zero, vertexG_one,
          sub_zero, swapWO_zero, swapWO_one] at h0 ⊢; linarith
      · rw [← invState_one, ← invState_gas_swapWO, satisfiesRankineHugoniot_swapWO_iff,
          invState_one]
        exact hRH
      · rwa [slowSpeed_swapWO hμw hμo hμg]
      · rwa [← invState_one, ← invState_gas_swapWO, fastSpeed_swapWO hμw hμo hμg, invState_one]
    · rintro ⟨V', hV', hon, σ, hRH, hslow, hfast⟩
      refine ⟨swapWO V', swapWO_mem_satTriangle_iff.mpr hV', ?_, σ, ?_, ?_, ?_⟩
      · intro h0; apply hon
        simp only [invFunctional_gas, Pi.sub_apply, invVertex_gas, vertexG_zero, vertexG_one,
          sub_zero, swapWO_zero, swapWO_one] at h0 ⊢; linarith
      · rw [← invState_one, ← invState_gas_swapWO, invState_one] at hRH
        rwa [← satisfiesRankineHugoniot_swapWO_iff, swapWO_swapWO]
      · rw [slowSpeed_swapWO hμo hμw hμg V', hslow]
      · rwa [← invState_one, ← invState_gas_swapWO, fastSpeed_swapWO hμw hμo hμg,
          invState_one] at hfast

end MixedContactGas

/-! ### 2. Cyclic Transfer to `[W, E]` and `[O, B]` (`Remark` after `lemm:MixedContact`) -/

section CyclicMixedContact

private lemma mixedContact_water_iff_gas {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) :
    (∃ s ∈ Ioc (sUmbilic (viscRatio μw μo μg .water)) 1,
      ∃ U' ∈ satTriangle, U' ≠ invState μw μo μg .water s ∧ ∃ σ : ℝ,
        MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ
          U' (invState μw μo μg .water s) ∧
        slowSpeed μw μo μg U' = σ ∧
        σ = fastSpeed μw μo μg (invState μw μo μg .water s)) ↔
      (∃ s ∈ Ioc (sUmbilic (viscRatio μo μg μw .gas)) 1,
        ∃ V' ∈ satTriangle, V' ≠ invState μo μg μw .gas s ∧ ∃ σ : ℝ,
          MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μo μg μw) σ
            V' (invState μo μg μw .gas s) ∧
          slowSpeed μo μg μw V' = σ ∧
          σ = fastSpeed μo μg μw (invState μo μg μw .gas s)) := by
  have hνw : viscRatio μw μo μg .water = viscRatio μo μg μw .gas := by simp [viscRatio_apply]
  have hog : μo + μg ≠ 0 := by linarith
  rw [hνw]
  constructor
  · rintro ⟨s, hs, U', hU', hne, σ, hRH, hslow, hfast⟩
    refine ⟨s, hs, rotState U', rotState_mem_satTriangle_iff.mpr hU', ?_, σ, ?_, ?_, ?_⟩
    · intro h; apply hne; apply rotState_injective; rwa [rotState_invState_water hog]
    · rwa [← rotState_invState_water hog s, satisfiesRankineHugoniot_rotState_iff hμw hμo hμg]
    · rwa [slowSpeed_rotState hμw hμo hμg]
    · rwa [← rotState_invState_water hog s, fastSpeed_rotState hμw hμo hμg]
  · rintro ⟨s, hs, V', hV', hne, σ, hRH, hslow, hfast⟩
    have hV'mem : ![satGas V', V' 0] ∈ satTriangle := by
      rwa [← rotState_mem_satTriangle_iff, rotState_leftInverse]
    refine ⟨s, hs, ![satGas V', V' 0], hV'mem, ?_, σ, ?_, ?_, ?_⟩
    · intro h; apply hne; have := congrArg rotState h
      rwa [rotState_leftInverse, rotState_invState_water hog] at this
    · rw [← satisfiesRankineHugoniot_rotState_iff hμw hμo hμg, rotState_leftInverse,
        rotState_invState_water hog s]; exact hRH
    · rwa [← slowSpeed_rotState hμw hμo hμg ![satGas V', V' 0], rotState_leftInverse]
    · rwa [← rotState_invState_water hog s, fastSpeed_rotState hμw hμo hμg] at hfast

/-- Cyclic transfer of `lemm:MixedContact` across all three invariant lines `[G, D]`, `[W, E]`,
and `[O, B]` (`Remark` after `lemm:MixedContact`). -/
theorem mixedContact_invariantLine_iff {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex)
    (hII : InFlankingTypeIIRegion μw μo μg Γ) :
    (∃ s ∈ Ioc (sUmbilic (viscRatio μw μo μg Γ)) 1,
      ∃ U' ∈ satTriangle, U' ≠ invState μw μo μg Γ s ∧ ∃ σ : ℝ,
        MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ
          U' (invState μw μo μg Γ s) ∧
        slowSpeed μw μo μg U' = σ ∧
        σ = fastSpeed μw μo μg (invState μw μo μg Γ s)) ↔
      (viscRatioMinus μw μo μg Γ) ^ 2 / viscRatio μw μo μg Γ ≤ 8 := by
  cases Γ
  · exact mixedContact_gas_iff hμw hμo hμg ((inFlankingTypeIIRegion_gas μw μo μg).mp hII)
  · rw [mixedContact_water_iff_gas hμw hμo hμg]
    have hII' := rotState_region_water_to_gas hμw hμo hμg hII
    have hiff := mixedContact_gas_iff hμo hμg hμw ((inFlankingTypeIIRegion_gas μo μg μw).mp hII')
    have hrat : (viscRatioMinus μo μg μw .gas) ^ 2 / viscRatio μo μg μw .gas =
        (viscRatioMinus μw μo μg .water) ^ 2 / viscRatio μw μo μg .water := by
      rw [viscRatioMinus_sq_div_viscRatio_eq hμo hμg hμw .gas,
        viscRatioMinus_sq_div_viscRatio_eq hμw hμo hμg .water]
      simp only [effViscMinus_gas, gammaVisc_gas, effVisc_gas, effViscMinus_water,
        gammaVisc_water, effVisc_water]
    rwa [← hrat]
  · have hII_w := rotState_region_oil_to_water hμw hμo hμg hII
    have hII_g := rotState_region_water_to_gas hμo hμg hμw hII_w
    have hiff := mixedContact_gas_iff hμg hμw hμo ((inFlankingTypeIIRegion_gas μg μw μo).mp hII_g)
    have hrat : (viscRatioMinus μg μw μo .gas) ^ 2 / viscRatio μg μw μo .gas =
        (viscRatioMinus μw μo μg .oil) ^ 2 / viscRatio μw μo μg .oil := by
      rw [viscRatioMinus_sq_div_viscRatio_eq hμg hμw hμo .gas,
        viscRatioMinus_sq_div_viscRatio_eq hμw hμo hμg .oil]
      simp only [effViscMinus_gas, gammaVisc_gas, effVisc_gas, effViscMinus_oil,
        gammaVisc_oil, effVisc_oil]
      ring
    rw [← hrat, ← hiff, ← mixedContact_water_iff_gas hμo hμg hμw]
    have hwg : μw + μg ≠ 0 := by linarith
    have hν_ow : viscRatio μw μo μg .oil = viscRatio μo μg μw .water := by
      simp [viscRatio_apply, add_comm]
    rw [hν_ow]
    constructor
    · rintro ⟨s, hs, U', hU', hne, σ, hRH, hslow, hfast⟩
      refine ⟨s, hs, rotState U', rotState_mem_satTriangle_iff.mpr hU', ?_, σ, ?_, ?_, ?_⟩
      · intro h; apply hne; apply rotState_injective; rwa [rotState_invState_oil hwg]
      · rwa [← rotState_invState_oil hwg s, satisfiesRankineHugoniot_rotState_iff hμw hμo hμg]
      · rwa [slowSpeed_rotState hμw hμo hμg]
      · rwa [← rotState_invState_oil hwg s, fastSpeed_rotState hμw hμo hμg]
    · rintro ⟨s, hs, V', hV', hne, σ, hRH, hslow, hfast⟩
      have hV'mem : ![satGas V', V' 0] ∈ satTriangle := by
        rwa [← rotState_mem_satTriangle_iff, rotState_leftInverse]
      refine ⟨s, hs, ![satGas V', V' 0], hV'mem, ?_, σ, ?_, ?_, ?_⟩
      · intro h; apply hne; have := congrArg rotState h
        rwa [rotState_leftInverse, rotState_invState_oil hwg] at this
      · rw [← satisfiesRankineHugoniot_rotState_iff hμw hμo hμg, rotState_leftInverse,
          rotState_invState_oil hwg s]; exact hRH
      · rwa [← slowSpeed_rotState hμw hμo hμg ![satGas V', V' 0], rotState_leftInverse]
      · rwa [← rotState_invState_oil hwg s, fastSpeed_rotState hμw hμo hμg] at hfast

/-- Every mixed double contact state on `[0, 1]` belongs to `InMixedDoubleContactLocus`. -/
theorem inMixedDoubleContactLocus_of_mixedContact {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {U' : Fin 2 → ℝ} (hU' : U' ∈ satTriangle)
    (hne : U' ≠ invState μw μo μg Γ s) {σ : ℝ}
    (hRH : MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ U'
      (invState μw μo μg Γ s))
    (hslow : slowSpeed μw μo μg U' = σ)
    (hfast : σ = fastSpeed μw μo μg (invState μw μo μg Γ s)) :
    InMixedDoubleContactLocus μw μo μg (invState μw μo μg Γ s) := by
  simp only [inMixedDoubleContactLocus_iff, inDoubleContactLocus_iff]
  right
  refine ⟨invState_mem_satTriangle hμw hμo hμg Γ hs, U', hU', hne, σ, ?_, ?_, ?_⟩
  · rw [MeasureTheory.satisfiesRankineHugoniot_iff] at hRH ⊢
    rw [← neg_sub (coreyFlux μw μo μg _), hRH, ← smul_neg, neg_sub]
  · rw [familySpeed_true]; exact hfast.symm
  · rw [familySpeed_false]; exact hslow.symm

end CyclicMixedContact

end Papers.arxiv_2412_04439
