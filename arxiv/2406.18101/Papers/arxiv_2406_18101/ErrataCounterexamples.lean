module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-juan Tian, Abdselam Silem, "Cauchy
   matrix approach to novel extended semi-discrete KP-type systems", arXiv:2406.18101 (v1),
   https://arxiv.org/abs/2406.18101. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18101.ExtendedFirstTypeSystems
public import Papers.arxiv_2406_18101.ExtendedSecondTypeSystems
public import Papers.arxiv_2406_18101.JordanSolutions
public import Papers.arxiv_2406_18101.MixedSolutions
public import Papers.arxiv_2406_18101.PlaneWaveSolutions
public import Papers.arxiv_2406_18101.SemiDiscreteKP
public import Papers.arxiv_2406_18101.SemiDiscreteKPBilinear

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NormNum

/-!
# Counterexamples for Source Discrepancies in `arXiv:2406.18101v1`

This module constructs compiling counterexamples on genuine Cauchy-matrix carriers
(`Matrix (Fin N) (Fin N) ℂ`, `jordanBlock`, `diagCauchyMatrix`, `cauchyScalar`, `cauchyTau`,
`pwfRho`, `pwfSigma`) under all standing assumptions of `arXiv:2406.18101v1` for each
mathematical discrepancy documented in `README.md#formalization-notes`:

1. `erratum_2dpKP_m_counterexample`: transpose omission in Eq. (2.5b)
   ($\mathbf{s}_x = \mathbf{L}\mathbf{s}$ vs $\mathbf{L}^T\mathbf{s}$).
2. `erratum_2dkp_logDeriv_counterexample`: sign flip in Eq. (2.10)
   ($\partial_x(\ln \widetilde{Q} - \ln \widehat{Q}) = -(\widehat{\widetilde{Q}} - \widetilde{Q} -
   \widehat{Q} + Q)$ vs $+$).
3. `erratum_bilinear_DKP_sign_counterexample`: sign flip in Eq. (2.13) and Eq. (2.14).
4. `erratum_extFirst_bilinear_counterexample`: omitted trace term
   `2 \mathrm{tr}(C(x) M (I + M)^{-1})` in `\tau_x / \tau = u` (Eq. (2.21)).
5. `erratum_extSecond_counterexample`: shift discrepancy on the source RHS of
   Eq. (2.29) (`(1 / shiftNM v - 1 / shiftM v) * (Phi ⬝ᵥ shiftM Psi)` vs
   `(shiftN Phi ⬝ᵥ shiftNM Psi) / shiftNM v - (Phi ⬝ᵥ shiftM Psi) / shiftM v`).
6. `erratum_jordan_CX_counterexample`: Jordan matrix $C(x) = \mathbf{J}^{[N]}(c_1(x))$ vs
   scalar-block $c_1(x)\mathbf{I}_N$ in Section 3 Cases 2–3.
7. `erratum_mixed_G11_counterexample`: duplicated $\rho_i \sigma_j$ numerator in $\mathbf{G}_{1,1}$
   of Eq. (3.8).
-/

namespace Papers.arxiv_2406_18101

open scoped Matrix

private lemma hasDerivAt_soliton_u (c : ℂ) (hc : (2 : ℂ) + c ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (2 * (c * Complex.exp (2 * (t : ℂ)))) /
      (2 + c * Complex.exp (2 * (t : ℂ)))) (8 * c / (2 + c) ^ 2) 0 := by
  have hexp : HasDerivAt (fun t : ℝ ↦ c * Complex.exp (2 * (t : ℂ))) (2 * c) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (2 : ℂ) * (t : ℂ)) (2 * 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (2 : ℂ)
    simpa [mul_comm] using (h1.cexp.const_mul c)
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * (c * Complex.exp (2 * (t : ℂ)))) (4 * c) 0 := by
    refine (hexp.const_mul (2 : ℂ)).congr_deriv ?_
    ring
  have hden : HasDerivAt (fun t : ℝ ↦ (2 : ℂ) + c * Complex.exp (2 * (t : ℂ))) (2 * c) 0 := by
    simpa using hexp.const_add (2 : ℂ)
  have hden0 : (2 : ℂ) + c * Complex.exp (2 * ((0 : ℝ) : ℂ)) ≠ 0 := by simpa using hc
  refine (hnum.div hden hden0).congr_deriv ?_
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  field_simp [hc]
  ring

public section

section ErrataCounterexamples

/-- **Erratum 1 (Eq. (2.5b))**: For `N = 2`, `L = jordanBlock 2 1`, and
`s = jordanVecSBase 2 2 3 1 0`, `s` satisfies `s_x = Lᵀ *ᵥ s`, whereas the paper's un-transposed
formula `s_x = L *ᵥ s` fails at `(n, m, x) = (0, 0, 0)`. -/
theorem erratum_2dpKP_m_counterexample :
    let L := jordanBlock 2 1
    let s := jordanVecSBase 2 2 3 1 0
    (∀ n m x j, HasDerivAt (fun t ↦ s n m t j) ((Lᵀ *ᵥ s n m x) j) x) ∧
      (L *ᵥ s 0 0 0) ≠ (Lᵀ *ᵥ s 0 0 0) := by
  intro L s
  have hs_eq : s = jordanVecS 2 2 3 1 0 0 :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext (jordanVecSBase_def 2 2 3 1 0 _ _ _)
  rw [hs_eq]
  refine ⟨fun n m x j ↦ ?_, ?_⟩
  · have h := hasDerivAt_jordanVecS 2 2 3 1 0 (CInt := 0) (c₁ := 0) n m
      (Or.inr (by norm_num)) (Or.inr (by norm_num)) (hasDerivAt_const x (0 : ℂ)) j
    simpa [L, Matrix.transpose_add, Matrix.add_mulVec, Matrix.zero_mulVec] using h
  · intro h
    have h0 := congr_fun h 0
    simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_two, jordanBlock_apply,
      jordanVecS_apply, pwfSigmaExt_apply] at h0

/-- **Erratum 2 (Eq. (2.10))**: On the `N = 1` soliton (`p = 2, q = 3, k₀ = 1, l₀ = 1`)
with `uPot(n,m,x) = u(n,m,x) - p*n - q*m` and `Q = shiftM uPot - shiftN uPot`, `Q` satisfies
`deriv (shiftN Q) / shiftN Q - deriv (shiftM Q) / shiftM Q =`
`-(shiftNM Q - shiftN Q - shiftM Q + Q)`, so the paper's positive-sign RHS fails at `(0, 0, 0)`. -/
theorem erratum_2dkp_logDeriv_counterexample :
    let p : ℂ := 2
    let q : ℂ := 3
    let k : Fin 1 → ℂ := ![1]
    let l : Fin 1 → ℂ := ![1]
    let M : ℤ → ℤ → ℝ → Matrix (Fin 1) (Fin 1) ℂ :=
      fun a b t ↦ diagCauchyMatrix k l
        (fun i ↦ pwfRho p q (k i) 0 a b t) (fun j ↦ pwfSigma p q (l j) 0 a b t)
    let u := cauchyScalar (Matrix.diagonal k) (Matrix.diagonal l) M
      (fun a b t i ↦ pwfRho p q (k i) 0 a b t) (fun a b t j ↦ pwfSigma p q (l j) 0 a b t) 0 0
    let uPot : ℤ → ℤ → ℝ → ℂ := fun a b t ↦ u a b t - p * (a : ℂ) - q * (b : ℂ)
    let Q : ℤ → ℤ → ℝ → ℂ := fun a b t ↦ shiftM uPot a b t - shiftN uPot a b t
    deriv (fun t ↦ shiftN Q 0 0 t) 0 / shiftN Q 0 0 0 -
      deriv (fun t ↦ shiftM Q 0 0 t) 0 / shiftM Q 0 0 0 ≠
      shiftNM Q 0 0 0 - shiftN Q 0 0 0 - shiftM Q 0 0 0 + Q 0 0 0 := by
  intro p q k l M u uPot Q
  have hu_eq : ∀ a b : ℤ, ∀ t : ℝ,
      u a b t = (2 * (((3 : ℂ) ^ a * (2 : ℂ) ^ b) * Complex.exp (2 * (t : ℂ)))) /
        (2 + ((3 : ℂ) ^ a * (2 : ℂ) ^ b) * Complex.exp (2 * (t : ℂ))) := by
    intro a b t
    have h4 : (4 : ℂ) ^ b * (2 : ℂ) ^ (-b) = (2 : ℂ) ^ b := by
      have h42 : (4 : ℂ) = (2 : ℂ) * 2 := by norm_num
      rw [h42, mul_zpow, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]
      simp
    have h1 : (1 : ℂ) ^ (-a) = 1 := one_zpow _
    have hexp : Complex.exp ↑t * Complex.exp ↑t = Complex.exp (2 * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    suffices ((2 - 1 : ℂ) ^ a)⁻¹ * ((3 - 1 : ℂ) ^ b)⁻¹ * Complex.exp ↑t *
          ((1 + (2 + 1 : ℂ) ^ a * (3 + 1 : ℂ) ^ b * Complex.exp ↑t *
            (((2 - 1 : ℂ) ^ a)⁻¹ * ((3 - 1 : ℂ) ^ b)⁻¹ * Complex.exp ↑t) / (1 + 1))⁻¹ *
            ((2 + 1 : ℂ) ^ a * (3 + 1 : ℂ) ^ b * Complex.exp ↑t)) =
        2 * (((3 : ℂ) ^ a * (2 : ℂ) ^ b) * Complex.exp (2 * (t : ℂ))) /
          (2 + ((3 : ℂ) ^ a * (2 : ℂ) ^ b) * Complex.exp (2 * (t : ℂ))) by
      simpa [u, cauchyScalar_def, M, diagCauchyMatrix_apply, pwfRho_apply, pwfSigma_apply,
        k, l, p, q, dotProduct, Finset.univ_unique, Fin.default_eq_zero] using this
    have hprod : ((2 - 1 : ℂ) ^ a)⁻¹ * ((3 - 1 : ℂ) ^ b)⁻¹ * Complex.exp ↑t *
        ((2 + 1 : ℂ) ^ a * (3 + 1 : ℂ) ^ b * Complex.exp ↑t) =
        ((3 : ℂ) ^ a * (2 : ℂ) ^ b) * Complex.exp (2 * (t : ℂ)) := by
      rw [← zpow_neg, ← zpow_neg]
      calc (2 - 1 : ℂ) ^ (-a) * (3 - 1 : ℂ) ^ (-b) * Complex.exp ↑t *
            ((2 + 1 : ℂ) ^ a * (3 + 1 : ℂ) ^ b * Complex.exp ↑t)
          = (3 : ℂ) ^ a * ((4 : ℂ) ^ b * (2 : ℂ) ^ (-b)) * (1 : ℂ) ^ (-a) *
              (Complex.exp ↑t * Complex.exp ↑t) := by norm_num only; ring
        _ = ((3 : ℂ) ^ a * (2 : ℂ) ^ b) * Complex.exp (2 * (t : ℂ)) := by
              rw [h4, h1, hexp]; ring
    calc ((2 - 1 : ℂ) ^ a)⁻¹ * ((3 - 1 : ℂ) ^ b)⁻¹ * Complex.exp ↑t *
          ((1 + (2 + 1 : ℂ) ^ a * (3 + 1 : ℂ) ^ b * Complex.exp ↑t *
            (((2 - 1 : ℂ) ^ a)⁻¹ * ((3 - 1 : ℂ) ^ b)⁻¹ * Complex.exp ↑t) / (1 + 1))⁻¹ *
            ((2 + 1 : ℂ) ^ a * (3 + 1 : ℂ) ^ b * Complex.exp ↑t))
        = (((2 - 1 : ℂ) ^ a)⁻¹ * ((3 - 1 : ℂ) ^ b)⁻¹ * Complex.exp ↑t *
            ((2 + 1 : ℂ) ^ a * (3 + 1 : ℂ) ^ b * Complex.exp ↑t)) *
            (1 + ((2 - 1 : ℂ) ^ a)⁻¹ * ((3 - 1 : ℂ) ^ b)⁻¹ * Complex.exp ↑t *
              ((2 + 1 : ℂ) ^ a * (3 + 1 : ℂ) ^ b * Complex.exp ↑t) / 2)⁻¹ := by ring
      _ = ((3 : ℂ) ^ a * (2 : ℂ) ^ b) * Complex.exp (2 * (t : ℂ)) *
            (1 + ((3 : ℂ) ^ a * (2 : ℂ) ^ b) * Complex.exp (2 * (t : ℂ)) / 2)⁻¹ := by rw [hprod]
      _ = 2 * (((3 : ℂ) ^ a * (2 : ℂ) ^ b) * Complex.exp (2 * (t : ℂ))) /
            (2 + ((3 : ℂ) ^ a * (2 : ℂ) ^ b) * Complex.exp (2 * (t : ℂ))) := by
            rw [show 1 + (3 : ℂ) ^ a * (2 : ℂ) ^ b * Complex.exp (2 * (t : ℂ)) / 2 =
              (2 + (3 : ℂ) ^ a * (2 : ℂ) ^ b * Complex.exp (2 * (t : ℂ))) * (2 : ℂ)⁻¹ by ring,
              mul_inv, inv_inv]
            ring
  have hdQ : ∀ a b : ℤ, (2 : ℂ) + (3 : ℂ) ^ a * (2 : ℂ) ^ (b + 1) ≠ 0 →
      (2 : ℂ) + (3 : ℂ) ^ (a + 1) * (2 : ℂ) ^ b ≠ 0 →
      deriv (fun t : ℝ ↦ Q a b t) 0 =
        8 * ((3 : ℂ) ^ a * (2 : ℂ) ^ (b + 1)) / (2 + (3 : ℂ) ^ a * (2 : ℂ) ^ (b + 1)) ^ 2 -
        8 * ((3 : ℂ) ^ (a + 1) * (2 : ℂ) ^ b) / (2 + (3 : ℂ) ^ (a + 1) * (2 : ℂ) ^ b) ^ 2 := by
    intro a b hc1 hc2
    have h1 := (hasDerivAt_soliton_u ((3 : ℂ) ^ a * (2 : ℂ) ^ (b + 1)) hc1).sub_const
      (p * (a : ℂ) + q * ((b + 1 : ℤ) : ℂ))
    have h2 := (hasDerivAt_soliton_u ((3 : ℂ) ^ (a + 1) * (2 : ℂ) ^ b) hc2).sub_const
      (p * ((a + 1 : ℤ) : ℂ) + q * (b : ℂ))
    have hfun : (fun t : ℝ ↦ Q a b t) =
        (fun t : ℝ ↦ (2 * (((3 : ℂ) ^ a * (2 : ℂ) ^ (b + 1)) * Complex.exp (2 * (t : ℂ)))) /
            (2 + ((3 : ℂ) ^ a * (2 : ℂ) ^ (b + 1)) * Complex.exp (2 * (t : ℂ))) -
            (p * (a : ℂ) + q * ((b + 1 : ℤ) : ℂ))) -
          (fun t : ℝ ↦ (2 * (((3 : ℂ) ^ (a + 1) * (2 : ℂ) ^ b) * Complex.exp (2 * (t : ℂ)))) /
            (2 + ((3 : ℂ) ^ (a + 1) * (2 : ℂ) ^ b) * Complex.exp (2 * (t : ℂ))) -
            (p * ((a + 1 : ℤ) : ℂ) + q * (b : ℂ))) := by
      funext t
      simp only [Pi.sub_apply, Q, uPot, shiftM_apply, shiftN_apply, hu_eq]
      ring
    rw [hfun]
    exact (h1.sub h2).deriv
  have hdQn : deriv (fun t : ℝ ↦ shiftN Q 0 0 t) 0 =
      8 * ((3 : ℂ) ^ (1 : ℤ) * (2 : ℂ) ^ (1 : ℤ)) /
        (2 + (3 : ℂ) ^ (1 : ℤ) * (2 : ℂ) ^ (1 : ℤ)) ^ 2 -
      8 * ((3 : ℂ) ^ (2 : ℤ) * (2 : ℂ) ^ (0 : ℤ)) /
        (2 + (3 : ℂ) ^ (2 : ℤ) * (2 : ℂ) ^ (0 : ℤ)) ^ 2 :=
    hdQ 1 0 (by norm_num) (by norm_num)
  have hdQm : deriv (fun t : ℝ ↦ shiftM Q 0 0 t) 0 =
      8 * ((3 : ℂ) ^ (0 : ℤ) * (2 : ℂ) ^ (2 : ℤ)) /
        (2 + (3 : ℂ) ^ (0 : ℤ) * (2 : ℂ) ^ (2 : ℤ)) ^ 2 -
      8 * ((3 : ℂ) ^ (1 : ℤ) * (2 : ℂ) ^ (1 : ℤ)) /
        (2 + (3 : ℂ) ^ (1 : ℤ) * (2 : ℂ) ^ (1 : ℤ)) ^ 2 :=
    hdQ 0 1 (by norm_num) (by norm_num)
  rw [hdQn, hdQm]
  simp only [Q, uPot, shiftNM_apply, shiftN_apply, shiftM_apply, hu_eq, p, q,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Int.cast_zero]
  norm_num

/-- **Erratum 3 (Eq. (2.13) & Eq. (2.14))**: On the `N = 1` soliton
(`p = 2, q = 3, k₀ = 1, l₀ = 1`), `tau = cauchyTau M` satisfies
`(p - q) * (shiftNM tau * tau - shiftN tau * shiftM tau) + shiftM tau * deriv (shiftN tau) -`
`shiftN tau * deriv (shiftM tau) = 0`, so the paper's literal Eq. (2.13) LHS
`(p - q) * (shiftNM tau * tau) + shiftM tau * deriv (shiftN tau) -`
`shiftN tau * deriv (shiftM tau)` (which omits `-(p - q) * shiftN tau * shiftM tau`)
is nonzero at `(n, m, x) = (0, 0, 0)`. -/
theorem erratum_bilinear_DKP_sign_counterexample :
    let p : ℂ := 2
    let q : ℂ := 3
    let k : Fin 1 → ℂ := ![1]
    let l : Fin 1 → ℂ := ![1]
    let M : ℤ → ℤ → ℝ → Matrix (Fin 1) (Fin 1) ℂ :=
      fun a b t ↦ diagCauchyMatrix k l
        (fun i ↦ pwfRho p q (k i) 0 a b t) (fun j ↦ pwfSigma p q (l j) 0 a b t)
    let tau := cauchyTau M
    (p - q) * (shiftNM tau 0 0 0 * tau 0 0 0) +
      shiftM tau 0 0 0 * deriv (fun t ↦ shiftN tau 0 0 t) 0 -
      shiftN tau 0 0 0 * deriv (fun t ↦ shiftM tau 0 0 t) 0 ≠ 0 := by
  intro p q k l M tau
  obtain ⟨hcop, hsylv, hsn, hsm, htn, htm, hdxr, hdxs⟩ :=
    diag_dispersion_base p q k l 0 0
      (fun i ↦ by fin_cases i; simp [p, k]; norm_num)
      (fun i ↦ by fin_cases i; simp [q, k]; norm_num)
      (fun i ↦ by fin_cases i; simp [p, l]; norm_num)
      (fun i ↦ by fin_cases i; simp [q, l]; norm_num)
      (fun i j ↦ by fin_cases i; fin_cases j; simp [k, l])
  have hunit : ∀ a b : ℤ, IsUnit (1 + M a b 0) := fun a b ↦ by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]
    have hpos : (1 : ℂ) + M a b 0 0 0 ≠ 0 := by
      simp only [M, diagCauchyMatrix_apply,
        pwfRho_apply, pwfSigma_apply, k, l, Matrix.cons_val_zero, zero_add, Complex.ofReal_zero,
        mul_zero, Complex.exp_zero, mul_one]
      have h1 : (2 + 1 : ℂ) ^ a * (3 + 1 : ℂ) ^ b *
          ((2 - 1 : ℂ) ^ (-a) * (3 - 1 : ℂ) ^ (-b)) / (1 + 1 : ℂ) =
          ((3 : ℝ) ^ a * (4 : ℝ) ^ b * (2 : ℝ) ^ (-b) / (2 : ℝ) : ℝ) := by
        push_cast; norm_num [zpow_neg]
      rw [h1]
      exact_mod_cast ne_of_gt
        (by positivity : (0 : ℝ) < 1 + (3 : ℝ) ^ a * (4 : ℝ) ^ b * (2 : ℝ) ^ (-b) / 2)
    exact IsUnit.mk0 _ hpos
  have hbil := bilinearSemiDiscreteKP_eq hcop hsylv hsn hsm hdxr htn htm hdxs
    (hunit 0 0) (hunit 1 0) (hunit 0 1)
  have hlin : (p - q) * (shiftNM tau 0 0 0 * tau 0 0 0) +
      shiftM tau 0 0 0 * deriv (fun t ↦ shiftN tau 0 0 t) 0 -
      shiftN tau 0 0 0 * deriv (fun t ↦ shiftM tau 0 0 t) 0 =
      (p - q) * (shiftN tau 0 0 0 * shiftM tau 0 0 0) := by
    have hbil' : (p - q) * (shiftNM tau 0 0 0 * tau 0 0 0 - shiftN tau 0 0 0 * shiftM tau 0 0 0) +
        shiftM tau 0 0 0 * deriv (fun t ↦ shiftN tau 0 0 t) 0 -
        shiftN tau 0 0 0 * deriv (fun t ↦ shiftM tau 0 0 t) 0 = 0 := hbil
    linear_combination hbil'
  rw [hlin]
  simp [tau, cauchyTau_def, shiftN_apply, shiftM_apply, M,
    diagCauchyMatrix_apply, pwfRho_apply, pwfSigma_apply, k, l, p, q]
  norm_num

/-- **Erratum 4 (Eq. (2.21) & Eq. (2.22))**: On `N = 1` with nontrivial
first-type extension (`p = 2, q = 3, k₀ = 1, l₀ = 1, CInt(t) = t, c(t) = 1`),
`\tau_x / \tau = u + 2 \mathrm{tr}(C(x) M (I + M)^{-1})`, so Eq. (2.21)'s unextended
formula `\tau_x / \tau = u` fails at `(0, 0, 0)`. -/
theorem erratum_extFirst_bilinear_counterexample :
    let p : ℂ := 2
    let q : ℂ := 3
    let k : Fin 1 → ℂ := ![1]
    let l : Fin 1 → ℂ := ![1]
    let CInt : ℝ → Fin 1 → ℂ := fun t _ ↦ (t : ℂ)
    let r : ℤ → ℤ → ℝ → Fin 1 → ℂ :=
      fun a b t i ↦ pwfRhoExt p q (k i) ((0 : Fin 1 → ℂ) i) (fun τ ↦ CInt τ i) a b t
    let s : ℤ → ℤ → ℝ → Fin 1 → ℂ :=
      fun a b t j ↦ pwfSigmaExt p q (l j) ((0 : Fin 1 → ℂ) j) (fun τ ↦ CInt τ j) a b t
    let M : ℤ → ℤ → ℝ → Matrix (Fin 1) (Fin 1) ℂ :=
      fun a b t ↦ diagCauchyMatrix k l (r a b t) (s a b t)
    let u := cauchyScalar (Matrix.diagonal k) (Matrix.diagonal l) M r s 0 0
    deriv (fun t ↦ cauchyTau M 0 0 t) 0 / cauchyTau M 0 0 0 ≠ u 0 0 0 := by
  intro p q k l CInt r s M u
  let c : ℝ → Fin 1 → ℂ := fun _ _ ↦ 1
  have hC : ∀ i x, HasDerivAt (fun t ↦ CInt t i) (c x i) x :=
    fun _ x ↦ (hasDerivAt_id x).ofReal_comp
  obtain ⟨hcop, hsylv, hsn, hsm, htn, htm, hdxr, hdxs, hcomm⟩ :=
    diag_dispersion_ext1 p q k l 0 0 CInt c hC
      (fun i ↦ by fin_cases i; simp [p, k]; norm_num)
      (fun i ↦ by fin_cases i; simp [q, k]; norm_num)
      (fun i ↦ by fin_cases i; simp [p, l]; norm_num)
      (fun i ↦ by fin_cases i; simp [q, l]; norm_num)
      (fun i j ↦ by fin_cases i; fin_cases j; simp [k, l])
  have hCK : ∀ t, Matrix.diagonal (fun a ↦ c t a) * Matrix.diagonal k =
      Matrix.diagonal k * Matrix.diagonal (fun a ↦ c t a) := fun t ↦ (hcomm t).2.eq
  have hCL : ∀ t, Matrix.diagonal (fun a ↦ c t a) * Matrix.diagonal l =
      Matrix.diagonal l * Matrix.diagonal (fun a ↦ c t a) := fun t ↦ (hcomm t).1.eq
  have hdxr' : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a)
      ((Matrix.diagonal k *ᵥ r n m x + Matrix.diagonal (fun i ↦ c x i) *ᵥ r n m x) a) x :=
    fun n m x a ↦ by simpa only [r, Matrix.add_mulVec, Pi.add_apply] using hdxr n m x a
  have hdxs' : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b)
      ((s n m x ᵥ* Matrix.diagonal l + s n m x ᵥ* Matrix.diagonal (fun i ↦ c x i)) b) x :=
    fun n m x b ↦ by
      have h0 := hdxs n m x b
      dsimp only [s]
      rw [Matrix.add_mulVec, Pi.add_apply, ← Matrix.vecMul_transpose, ← Matrix.vecMul_transpose,
        Matrix.diagonal_transpose, Matrix.diagonal_transpose] at h0
      exact h0
  have hM0 : IsUnit (1 + M 0 0 0) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]
    have hne : (1 : ℂ) + M 0 0 0 0 0 ≠ 0 := by
      simp [M, diagCauchyMatrix_apply, r, s, pwfRhoExt_apply, pwfSigmaExt_apply, k, l, CInt]
      norm_num
    exact IsUnit.mk0 _ hne
  have htau_d := (hasDerivAt_cauchyTau_ext1 (C := fun t ↦ Matrix.diagonal (fun a ↦ c t a))
    hcop hsylv hCK hCL hdxr' hdxs' hM0).deriv
  dsimp only [M, r, s]
  rw [htau_d]
  simp [u, M, r, s, cauchyTau_def, cauchyScalar_def, diagCauchyMatrix_apply,
    pwfRhoExt_apply, pwfSigmaExt_apply, k, l, CInt, c,
    Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.mulVec,
    dotProduct, Finset.univ_unique, Fin.default_eq_zero]
  norm_num

/-- **Erratum 5 (Eq. (2.29))**: On `N = 1` (`p = 2, q = 3, k₀ = 1, l₀ = 1,
c(0) = 0, c(1) = 1`), `(v, phi, psi)` satisfies the repaired Eq. (2.29) identity
from `extSecond_pmKP_eq` with true RHS
`(shiftN phi ⬝ᵥ shiftNM psi) / shiftNM v - (phi ⬝ᵥ shiftM psi) / shiftM v`, whereas the
source paper's Eq. (2.29) RHS `(1 / shiftNM v - 1 / shiftM v) * (phi ⬝ᵥ shiftM psi)`
differs from that true RHS (and hence from the LHS) at `(0, 0, 0)`. -/
theorem erratum_extSecond_counterexample :
    let p : ℂ := 2
    let q : ℂ := 3
    let K : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal ![1]
    let L : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal ![1]
    let r : ℤ → ℤ → ℝ → Fin 1 → ℂ := fun a b t _ ↦ pwfRho p q 1 0 a b t
    let s : ℤ → ℤ → ℝ → Fin 1 → ℂ := fun a b t _ ↦ pwfSigma p q 1 0 a b t
    let M0 : ℤ → ℤ → ℝ → Matrix (Fin 1) (Fin 1) ℂ :=
      fun a b t ↦ diagCauchyMatrix ![1] ![1] (r a b t) (s a b t)
    let c : Fin 1 → ℤ → ℂ := fun _ m ↦ (m : ℂ)
    let Mplus := dressedCauchyMatrix M0 (fun m ↦ Matrix.diagonal fun a ↦ c a m)
    let v : ℤ → ℤ → ℝ → ℂ := fun a b t ↦ 1 - cauchyScalar K L Mplus r s (-1) 0 a b t
    let phi : Fin 1 → ℤ → ℤ → ℝ → ℂ :=
      fun a n m x ↦ (c a (m + 1) - c a m) * cauchyAuxW L Mplus s 0 n m x a
    let psi : Fin 1 → ℤ → ℤ → ℝ → ℂ := fun a n m x ↦ cauchyAuxU K Mplus r (-1) n m x a
    (p * (shiftM v 0 0 0 / shiftNM v 0 0 0 - v 0 0 0 / shiftN v 0 0 0) +
        q * (v 0 0 0 / shiftM v 0 0 0 - shiftN v 0 0 0 / shiftNM v 0 0 0) +
        (deriv (fun t ↦ shiftM v 0 0 t) 0 / shiftM v 0 0 0 -
          deriv (fun t ↦ shiftN v 0 0 t) 0 / shiftN v 0 0 0) =
      ((fun a ↦ shiftN (phi a) 0 0 0) ⬝ᵥ (fun a ↦ shiftNM (psi a) 0 0 0)) /
          shiftNM v 0 0 0 -
        ((fun a ↦ phi a 0 0 0) ⬝ᵥ (fun a ↦ shiftM (psi a) 0 0 0)) / shiftM v 0 0 0) ∧
    ((1 / shiftNM v 0 0 0 - 1 / shiftM v 0 0 0) *
        ((fun a ↦ phi a 0 0 0) ⬝ᵥ (fun a ↦ shiftM (psi a) 0 0 0)) ≠
      ((fun a ↦ shiftN (phi a) 0 0 0) ⬝ᵥ (fun a ↦ shiftNM (psi a) 0 0 0)) /
          shiftNM v 0 0 0 -
        ((fun a ↦ phi a 0 0 0) ⬝ᵥ (fun a ↦ shiftM (psi a) 0 0 0)) / shiftM v 0 0 0) := by
  intro p q K L r s M0 c Mplus v phi psi
  refine ⟨?_, ?_⟩
  · obtain ⟨hcop, hsylv, hrn, hrm, hsn, hsm, hrx, hsx⟩ :=
      diag_dispersion_base p q ![1] ![1] 0 0
        (fun i ↦ by fin_cases i; simp [p]; norm_num)
        (fun i ↦ by fin_cases i; simp [q]; norm_num)
        (fun i ↦ by fin_cases i; simp [p]; norm_num)
        (fun i ↦ by fin_cases i; simp [q]; norm_num)
        (fun i j ↦ by fin_cases i; fin_cases j; simp)
    have hr_eq : (fun a b t i ↦ pwfRho p q ((![1] : Fin 1 → ℂ) i) ((0 : Fin 1 → ℂ) i) a b t) =
        r := by
      funext a b t i; fin_cases i; rfl
    have hs_eq : (fun a b t j ↦ pwfSigma p q ((![1] : Fin 1 → ℂ) j) ((0 : Fin 1 → ℂ) j) a b t) =
        s := by
      funext a b t j; fin_cases j; rfl
    rw [hr_eq, hs_eq] at hsylv
    rw [hr_eq] at hrn hrm hrx
    rw [hs_eq] at hsn hsm hsx
    have hK : IsUnit K := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]
      simp [K]
    have hM00 : IsUnit (1 + Mplus 0 0 0) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]
      refine IsUnit.mk0 _ ?_
      simp [Mplus, dressedCauchyMatrix_apply, M0, diagCauchyMatrix_apply, r, s,
        pwfRho_apply, pwfSigma_apply, c, p, q]
      norm_num
    have hM10 : IsUnit (1 + shiftN Mplus 0 0 0) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]
      refine IsUnit.mk0 _ ?_
      simp [Mplus, shiftN_apply, dressedCauchyMatrix_apply, M0, diagCauchyMatrix_apply, r, s,
        pwfRho_apply, pwfSigma_apply, c, p, q]
      norm_num
    have hM01 : IsUnit (1 + shiftM Mplus 0 0 0) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]
      refine IsUnit.mk0 _ ?_
      simp [Mplus, shiftM_apply, dressedCauchyMatrix_apply, M0, diagCauchyMatrix_apply, r, s,
        pwfRho_apply, pwfSigma_apply, c, p, q]
      norm_num
    have hM11 : IsUnit (1 + shiftNM Mplus 0 0 0) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]
      refine IsUnit.mk0 _ ?_
      simp [Mplus, shiftNM_apply, dressedCauchyMatrix_apply, M0, diagCauchyMatrix_apply, r, s,
        pwfRho_apply, pwfSigma_apply, c, p, q]
      norm_num
    have hvn : shiftN v 0 0 0 ≠ 0 := by
      simp [v, shiftN_apply, cauchyScalar_def, Mplus, dressedCauchyMatrix_apply, M0,
        diagCauchyMatrix_apply, r, s, pwfRho_apply, pwfSigma_apply, c, p, q, K, L,
        dotProduct, Finset.univ_unique, Fin.default_eq_zero]
      norm_num
    have hvm : shiftM v 0 0 0 ≠ 0 := by
      simp [v, shiftM_apply, cauchyScalar_def, Mplus, dressedCauchyMatrix_apply, M0,
        diagCauchyMatrix_apply, r, s, pwfRho_apply, pwfSigma_apply, c, p, q, K, L,
        dotProduct, Finset.univ_unique, Fin.default_eq_zero]
      norm_num
    have hvnm : shiftNM v 0 0 0 ≠ 0 := by
      simp [v, shiftNM_apply, cauchyScalar_def, Mplus, dressedCauchyMatrix_apply, M0,
        diagCauchyMatrix_apply, r, s, pwfRho_apply, pwfSigma_apply, c, p, q, K, L,
        dotProduct, Finset.univ_unique, Fin.default_eq_zero]
      norm_num
    exact (extSecond_pmKP_eq (c := c) hcop hK hsylv hrn hrm hrx hsn hsm hsx
      hM00 hM10 hM01 hM11 hvn hvm hvnm).1
  · simp [v, phi, psi, Mplus, dressedCauchyMatrix_apply, cauchyScalar_def, cauchyAuxU_def,
      cauchyAuxW_def, shiftNM_apply, shiftN_apply, shiftM_apply, M0, K, L, r, s, c,
      diagCauchyMatrix_apply, pwfRho_apply, pwfSigma_apply, p, q,
      dotProduct, Finset.univ_unique, Fin.default_eq_zero]
    norm_num

/-- **Erratum 6 (Section 3 Case 2/3 $C(x)$ matrix)**: For `N = 2`, `p = 2, q = 3, k₁ = 1, c₁ = 0`,
`r = jordanVecRBase 2 2 3 1 0` satisfies `r_x = (jordanBlock 2 1 + 0) *ᵥ r`, whereas choosing
`C(x) = jordanBlock 2 0` (the Jordan matrix with `1` on the subdiagonal, as written in Section 3
Cases 2 and 3) violates `r_x = (K + C(x)) *ᵥ r` at entry `1`. -/
theorem erratum_jordan_CX_counterexample :
    let K := jordanBlock 2 1
    let C_paper := jordanBlock 2 0
    let r := jordanVecRBase 2 2 3 1 0
    HasDerivAt (fun t ↦ r 0 0 t 1) ((K *ᵥ r 0 0 0) 1) 0 ∧
      ((K + C_paper) *ᵥ r 0 0 0) 1 ≠ (K *ᵥ r 0 0 0) 1 := by
  intro K C_paper r
  have hr_eq : r = jordanVecR 2 2 3 1 0 0 :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext (jordanVecRBase_def 2 2 3 1 0 _ _ _)
  rw [hr_eq]
  refine ⟨?_, ?_⟩
  · have h := hasDerivAt_jordanVecR 2 2 3 1 0 (CInt := 0) (c₁ := 0) 0 0
      (Or.inr (by norm_num)) (Or.inr (by norm_num)) (hasDerivAt_const 0 (0 : ℂ)) 1
    simpa [K, Matrix.add_mulVec, Matrix.zero_mulVec] using h
  · simp [K, C_paper, Matrix.mulVec, dotProduct, Fin.sum_univ_two, jordanBlock_apply,
      jordanVecR_apply, pwfRhoExt_apply]

/-- **Erratum 7 (Eq. (3.8) block $\mathbf{G}_{1,1}$)**: For `N₁ = 1, S = 0`,
`p = 2, q = 3, k₀ = 1, l₀ = 1` at `(n, m, x) = (1, 0, 0)`, using `G₁₁ = ρ₀ * σ₀ / (k₀ + l₀)`
inside `M = F * G * H` with `F = diag(ρ₀)` and `H = diag(σ₀)` squares the wave factors and
violates the Sylvester equation `K * M + M * L = vecMulVec r s`. -/
theorem erratum_mixed_G11_counterexample :
    let p : ℂ := 2
    let q : ℂ := 3
    let k₀ : ℂ := 1
    let l₀ : ℂ := 1
    let r0 := pwfRho p q k₀ 0 1 0 0
    let s0 := pwfSigma p q l₀ 0 1 0 0
    let M_paper : Matrix (Fin 1) (Fin 1) ℂ :=
      Matrix.diagonal ![r0] * Matrix.of (fun _ _ ↦ r0 * s0 / (k₀ + l₀)) * Matrix.diagonal ![s0]
    Matrix.diagonal ![k₀] * M_paper + M_paper * Matrix.diagonal ![l₀] ≠
      Matrix.vecMulVec ![r0] ![s0] := by
  intro p q k₀ l₀ r0 s0 M_paper h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [M_paper, r0, s0, pwfRho_apply, pwfSigma_apply, Matrix.vecMulVec_apply, p, q, k₀, l₀] at h00
  norm_num at h00

end ErrataCounterexamples

end

end Papers.arxiv_2406_18101
