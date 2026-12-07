module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Benzi, Daniele La Pegna, Paolo
   Maria Mariano, "Spectra and pseudospectra in the evaluation of material stability in phase
   field schemes", arXiv:2410.20570 (v3), https://arxiv.org/abs/2410.20570. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20570.QuasicrystalNonNormality

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Eigenvector Conditioning of $9 \times 9$ Quasicrystal Evolution Matrices

Quantitative spectral condition number bounds $\kappa_2(V) \approx 6.50 \times 10^3$
(`MB_DLP_PMM.tex`, Sections 7.3–7.4, lines 987 and 1086) for unit-column eigenvector matrices
diagonalizing the SI Al-Pd-Mn wave-diffusion matrices `alPdMnWaveMatrix9Complete`, under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2410_20570.alPdMn_eigenvector_l2CondNumber_lower_bound`: universal lower bound
  $\kappa_2(V) \ge 6470$ for every unit-column eigenvector matrix across Sections 7.3–7.4.
- `Papers.arxiv_2410_20570.alPdMn_chi01_phi19_exists_unit_eigenbasis_l2CondNumber`: explicit
  unit-column eigenbasis witness at $\chi = 0.1\ \mathrm{GPa}$, $\phi = 19$ achieving
  $6490 \le \kappa_2(V) \le 6505$.

## Source correspondence

- `MB_DLP_PMM.tex` (`arXiv:2410.20570v3`), Sections 7.3–7.4 (lines 987 and 1086).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_20570

open Matrix Polynomial Set
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### Eigenvector Conditioning $\kappa_2(V) \approx 6.50 \times 10^3$ -/

private lemma exists_mem_range_of_mul_eq_mul_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {A V : Matrix n n ℂ} {lam : n → ℂ} (hV : IsUnit V) (heig : A * V = V * diagonal lam)
    {z : ℂ} (hz : z ∈ spectrum ℂ A) : ∃ j : n, lam j = z := by
  by_contra hall; push Not at hall
  have hdiag : IsUnit (z • (1 : Matrix n n ℂ) - diagonal lam) := by
    refine isUnit_iff_exists_inv.mpr ⟨diagonal fun j ↦ (z - lam j)⁻¹, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij; simp [sub_ne_zero.mpr (hall i).symm]
    · simp [hij]
  have heq : z • (1 : Matrix n n ℂ) - A = V * (z • 1 - diagonal lam) * V⁻¹ := by
    have hAV : A = V * diagonal lam * V⁻¹ := by
      rw [← heig, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hV), Matrix.mul_one]
    rw [hAV]
    have hV1 : V * (1 : Matrix n n ℂ) * V⁻¹ = 1 := by
      rw [Matrix.mul_one, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hV)]
    simp only [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc, hV1]
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, heq] at hz
  have hVinv : IsUnit V⁻¹ :=
    isUnit_iff_exists_inv.mpr ⟨V, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hV)⟩
  exact hz ((hV.mul hdiag).mul hVinv)

private lemma l2CondNumber_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (M : Matrix ι ι ℂ) :
    (Matrix.reindex e e M).l2CondNumber = M.l2CondNumber := by
  have hinv : (Matrix.reindex e e M)⁻¹ = Matrix.reindex e e M⁻¹ := by
    simp [Matrix.reindex_apply, Matrix.inv_submatrix_equiv]
  rw [Matrix.l2CondNumber_def, Matrix.l2CondNumber_def, hinv, l2_opNorm_reindex, l2_opNorm_reindex]

private lemma modeBlock_complex_pair_and_norm_ge {c₁ c₂ c₃ rho ς : ℝ}
    (hrho : 0 < rho) (hς : 0 < ς) (hc₃ : c₃ < 0)
    (hrouth : c₂ ^ 2 / (rho * ς) < c₁ * c₃)
    (hdisc : ∀ r ∈ Set.Icc c₃ 0, (r - c₃) ^ 2 < 4 * (-c₁ + r * (r - c₃))) :
    ∃ (r : ℝ) (zPlus zMinus : ℂ),
      r ∈ Set.Icc c₃ 0 ∧
      (cubicCharPoly (-c₃) (-c₁) (c₁ * c₃ - c₂ ^ 2 / (rho * ς))).eval r = 0 ∧
      zPlus ∈ spectrum ℂ (quasicrystalModeBlock c₁ c₂ c₃ rho ς).toComplex ∧
      zMinus = star zPlus ∧
      zPlus.re = -(r - c₃) / 2 ∧
      0 < zPlus.im ∧
      4 * zPlus.im ^ 2 = 4 * (-c₁ + r * (r - c₃)) - (r - c₃) ^ 2 ∧
      ‖zPlus‖ ^ 2 = -c₁ + r * (r - c₃) := by
  obtain ⟨r, hr_icc, hr_ev⟩ := exists_modeBlock_real_root_in_Icc hrho hς hc₃ hrouth
  set B : ℝ := r - c₃
  set C : ℝ := -c₁ + r * (r - c₃)
  have hBC : B ^ 2 < 4 * C := hdisc r hr_icc
  set s : ℝ := Real.sqrt (4 * C - B ^ 2) / 2
  set zPlus : ℂ := ⟨-B / 2, s⟩
  set zMinus : ℂ := ⟨-B / 2, -s⟩
  have hzP_spec := ((quasicrystalModeBlock_deflated_roots_of_real_root hr_ev).2 hBC).1
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_sq : Real.sqrt (4 * C - B ^ 2) ^ 2 = 4 * C - B ^ 2 := Real.sq_sqrt (by linarith)
  have hz_im : 4 * zPlus.im ^ 2 = 4 * C - B ^ 2 := by dsimp [zPlus, s]; nlinarith
  have hz_norm : ‖zPlus‖ ^ 2 = C := by
    rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [zPlus, s]; nlinarith
  exact ⟨r, zPlus, zMinus, hr_icc, hr_ev, hzP_spec, rfl, rfl, hs_pos, hz_im, hz_norm⟩

private lemma mem_spectrum_toComplex_iff_eval_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (z : ℂ) :
    z ∈ spectrum ℂ M.toComplex ↔ M.toComplex.charpoly.eval z = 0 := by
  rw [Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero]
  have hof : (Complex.ofReal : ℝ → ℂ) = algebraMap ℝ ℂ := rfl
  rw [Matrix.toComplex_real, hof, Matrix.charpoly_map, Polynomial.eval_map_algebraMap]

private lemma alPdMn_longitudinal_complex_pair_and_transverse_bound
    {chiGPa k0GPa ς : ℝ} (hchi0 : 0 ≤ chiGPa) (hchi1 : chiGPa ≤ 3 / 2)
    (hk00 : 0 ≤ k0GPa) (hk01 : k0GPa ≤ 1) (hς_pos : 0 < ς) (hς_lo : (3000000 : ℝ) ≤ ς) :
    let c₁L : ℝ := -((10 ^ 9 : ℝ) * 215 / 5100)
    let c₁T : ℝ := -((10 ^ 9 : ℝ) * 65 / 5100)
    let c₂ : ℝ := -((10 ^ 9 : ℝ) * chiGPa)
    let c₃L : ℝ := -((10 ^ 9 : ℝ) * (638 / 10000 + k0GPa)) / ς
    let c₃T : ℝ := -((10 ^ 9 : ℝ) * (44 / 1000 + k0GPa)) / ς
    let M_L := quasicrystalModeBlock c₁L c₂ c₃L 5100 ς
    let M_T := quasicrystalModeBlock c₁T c₂ c₃T 5100 ς
    (∃ zP zM : ℂ,
      zP ∈ spectrum ℂ M_L.toComplex ∧
      zM ∈ spectrum ℂ M_L.toComplex ∧
      zM = star zP ∧
      0 < zP.im ∧
      (6487 : ℝ) ≤ zP.im ∧
      zM.im < 0 ∧
      (42125000 : ℝ) ≤ ‖zP‖ ^ 2 ∧
      0 < ‖zP‖) ∧
    (∀ μ ∈ spectrum ℂ M_T.toComplex, ‖μ‖ < 6490) := by
  dsimp only
  set c₁L : ℝ := -((10 ^ 9 : ℝ) * 215 / 5100)
  set c₁T : ℝ := -((10 ^ 9 : ℝ) * 65 / 5100)
  set c₂ : ℝ := -((10 ^ 9 : ℝ) * chiGPa)
  set c₃L : ℝ := -((10 ^ 9 : ℝ) * (638 / 10000 + k0GPa)) / ς
  set c₃T : ℝ := -((10 ^ 9 : ℝ) * (44 / 1000 + k0GPa)) / ς
  set M_L := quasicrystalModeBlock c₁L c₂ c₃L 5100 ς
  set M_T := quasicrystalModeBlock c₁T c₂ c₃T 5100 ς
  have hc₃L_neg : c₃L < 0 := by dsimp [c₃L]; rw [neg_div, neg_lt_zero]; positivity
  have hc₃T_neg : c₃T < 0 := by dsimp [c₃T]; rw [neg_div, neg_lt_zero]; positivity
  have hc₃L_lo : (-355 : ℝ) ≤ c₃L := by
    dsimp [c₃L]; rw [neg_div, le_neg, div_le_iff₀ hς_pos]; nlinarith only [hk01, hς_lo]
  have hc₃T_lo : (-355 : ℝ) ≤ c₃T := by
    dsimp [c₃T]; rw [neg_div, le_neg, div_le_iff₀ hς_pos]; nlinarith only [hk01, hς_lo]
  have hc₂_bd : c₂ ^ 2 ≤ ((10 ^ 9 : ℝ) * (3 / 2)) ^ 2 := by
    dsimp [c₂]; nlinarith only [hchi0, hchi1]
  have hrouthL : c₂ ^ 2 / (5100 * ς) < c₁L * c₃L := by
    have hnum : (10 ^ 9 : ℝ) ^ 2 * (3 / 2) ^ 2 / 5100 <
        ((10 ^ 9 : ℝ) * 215 / 5100) * ((10 ^ 9 : ℝ) * (638 / 10000 + 0)) := by norm_num
    have h1 : c₂ ^ 2 / (5100 * ς) ≤ ((10 ^ 9 : ℝ) ^ 2 * (3 / 2) ^ 2 / 5100) / ς := by
      rw [show ((10 ^ 9 : ℝ) ^ 2 * (3 / 2) ^ 2 / 5100) / ς =
        ((10 ^ 9 : ℝ) * (3 / 2)) ^ 2 / (5100 * ς) by ring]
      exact div_le_div_of_nonneg_right hc₂_bd (mul_pos (by norm_num) hς_pos).le
    have h2 : (((10 ^ 9 : ℝ) * 215 / 5100) * ((10 ^ 9 : ℝ) * (638 / 10000 + 0))) / ς ≤
        c₁L * c₃L := by
      rw [show c₁L * c₃L =
          (((10 ^ 9 : ℝ) * 215 / 5100) * ((10 ^ 9 : ℝ) * (638 / 10000 + k0GPa))) / ς by
        dsimp [c₁L, c₃L]; ring]
      exact div_le_div_of_nonneg_right (by linarith only [hk00]) hς_pos.le
    exact h1.trans_lt ((div_lt_div_of_pos_right hnum hς_pos).trans_le h2)
  have hrouthT : c₂ ^ 2 / (5100 * ς) < c₁T * c₃T := by
    have hnum : (10 ^ 9 : ℝ) ^ 2 * (3 / 2) ^ 2 / 5100 <
        ((10 ^ 9 : ℝ) * 65 / 5100) * ((10 ^ 9 : ℝ) * (44 / 1000 + 0)) := by norm_num
    have h1 : c₂ ^ 2 / (5100 * ς) ≤ ((10 ^ 9 : ℝ) ^ 2 * (3 / 2) ^ 2 / 5100) / ς := by
      rw [show ((10 ^ 9 : ℝ) ^ 2 * (3 / 2) ^ 2 / 5100) / ς =
        ((10 ^ 9 : ℝ) * (3 / 2)) ^ 2 / (5100 * ς) by ring]
      exact div_le_div_of_nonneg_right hc₂_bd (mul_pos (by norm_num) hς_pos).le
    have h2 : (((10 ^ 9 : ℝ) * 65 / 5100) * ((10 ^ 9 : ℝ) * (44 / 1000 + 0))) / ς ≤
        c₁T * c₃T := by
      rw [show c₁T * c₃T =
          (((10 ^ 9 : ℝ) * 65 / 5100) * ((10 ^ 9 : ℝ) * (44 / 1000 + k0GPa))) / ς by
        dsimp [c₁T, c₃T]; ring]
      exact div_le_div_of_nonneg_right (by linarith only [hk00]) hς_pos.le
    exact h1.trans_lt ((div_lt_div_of_pos_right hnum hς_pos).trans_le h2)
  have hc₃L_sq : c₃L ^ 2 ≤ 355 ^ 2 := by nlinarith only [hc₃L_neg, hc₃L_lo]
  have hdiscL : ∀ r ∈ Set.Icc c₃L 0, (r - c₃L) ^ 2 < 4 * (-c₁L + r * (r - c₃L)) := by
    rintro r ⟨hr0, hr1⟩
    have h1 : (r - c₃L) ^ 2 ≤ c₃L ^ 2 := by nlinarith only [hr0, hr1]
    have h2 : -(c₃L ^ 2) ≤ 4 * (r * (r - c₃L)) := by nlinarith only [sq_nonneg (2 * r - c₃L)]
    dsimp [c₁L]; linarith only [h1, h2, hc₃L_sq]
  obtain ⟨rL, zP, zM, hrL_icc, _, hzP_L, hzM_def, _, hzP_im, hzP_im_eq, hzP_sq⟩ :=
    modeBlock_complex_pair_and_norm_ge (by norm_num) hς_pos hc₃L_neg hrouthL hdiscL
  have hzP_ge_sq : (42125000 : ℝ) ≤ ‖zP‖ ^ 2 := by
    have h1 : -(c₃L ^ 2) ≤ 4 * (rL * (rL - c₃L)) := by nlinarith only [sq_nonneg (2 * rL - c₃L)]
    rw [hzP_sq]; dsimp [c₁L]; linarith only [h1, hc₃L_sq]
  have hzP_im_ge : (6487 : ℝ) ≤ zP.im := by
    refine le_of_pow_le_pow_left₀ two_ne_zero hzP_im.le ?_
    have h1 : (rL - c₃L) ^ 2 ≤ c₃L ^ 2 := by nlinarith only [hrL_icc.1, hrL_icc.2]
    linarith only [hzP_im_eq, hzP_sq, hzP_ge_sq, hc₃L_sq, h1]
  have hzP_pos : 0 < ‖zP‖ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg zP) (by linarith only [hzP_ge_sq]))
  have hzM_spec_L : zM ∈ spectrum ℂ M_L.toComplex := by
    rw [hzM_def, Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero]
    rw [Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero] at hzP_L
    have hc : aeval (star zP) M_L.charpoly = star (aeval zP M_L.charpoly) :=
      aeval_algHom_apply Complex.conjAe.toAlgHom zP M_L.charpoly
    rw [hc, hzP_L, star_zero]
  have hzM_im : zM.im < 0 := by rw [hzM_def]; simpa using hzP_im
  have hMT_norm_lt : ∀ μ ∈ spectrum ℂ M_T.toComplex, ‖μ‖ < 6490 := fun μ hμ ↦ by
    rw [Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero,
      charpoly_quasicrystalModeBlock_eq_cubicCharPoly, aeval_cubicCharPoly] at hμ
    have hcub : μ ^ 3 = (c₃T : ℂ) * μ ^ 2 + (c₁T : ℂ) * μ -
        ((c₁T * c₃T - c₂ ^ 2 / (5100 * ς) : ℝ) : ℂ) := by
      push_cast at hμ ⊢; linear_combination hμ
    have htri : ‖μ‖ ^ 3 ≤ |c₃T| * ‖μ‖ ^ 2 + |c₁T| * ‖μ‖ +
        |c₁T * c₃T - c₂ ^ 2 / (5100 * ς)| := by
      have h1 := congrArg norm hcub
      rw [norm_pow] at h1
      calc ‖μ‖ ^ 3 = ‖((c₃T : ℂ) * μ ^ 2 + (c₁T : ℂ) * μ) -
            ((c₁T * c₃T - c₂ ^ 2 / (5100 * ς) : ℝ) : ℂ)‖ := h1
        _ ≤ ‖(c₃T : ℂ) * μ ^ 2 + (c₁T : ℂ) * μ‖ +
            ‖((c₁T * c₃T - c₂ ^ 2 / (5100 * ς) : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ ≤ ‖(c₃T : ℂ) * μ ^ 2‖ + ‖(c₁T : ℂ) * μ‖ +
            ‖((c₁T * c₃T - c₂ ^ 2 / (5100 * ς) : ℝ) : ℂ)‖ := by gcongr; exact norm_add_le _ _
        _ = |c₃T| * ‖μ‖ ^ 2 + |c₁T| * ‖μ‖ + |c₁T * c₃T - c₂ ^ 2 / (5100 * ς)| := by
            simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have habs3 : |c₃T| ≤ 355 := abs_le.mpr ⟨hc₃T_lo, by linarith only [hc₃T_neg]⟩
    have habs1 : |c₁T| = (10 ^ 9 : ℝ) * 65 / 5100 := by
      dsimp [c₁T]; rw [abs_neg, abs_of_nonneg (by positivity)]
    have hconst : |c₁T * c₃T - c₂ ^ 2 / (5100 * ς)| ≤ 355 * ((10 ^ 9 : ℝ) * 65 / 5100) := by
      rw [abs_of_pos (sub_pos.mpr hrouthT)]
      have hnn : 0 ≤ c₂ ^ 2 / (5100 * ς) := by positivity
      have hprod : c₁T * c₃T ≤ 355 * ((10 ^ 9 : ℝ) * 65 / 5100) := by
        dsimp [c₁T]; nlinarith only [hc₃T_lo]
      linarith only [hprod, hnn]
    by_contra hge; push Not at hge
    have hpow2 : (6490 : ℝ) ^ 2 ≤ ‖μ‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hge 2
    have h1 : |c₃T| * ‖μ‖ ^ 2 ≤ 355 * ‖μ‖ ^ 2 := mul_le_mul_of_nonneg_right habs3 (sq_nonneg _)
    have h2 : |c₁T| * ‖μ‖ ≤ ((10 ^ 9 : ℝ) * 65 / 5100) * ‖μ‖ := by rw [habs1]
    have h3 : ‖μ‖ ^ 3 ≤ 355 * ‖μ‖ ^ 2 + ((10 ^ 9 : ℝ) * 65 / 5100) * ‖μ‖ +
        355 * ((10 ^ 9 : ℝ) * 65 / 5100) := by linarith only [htri, h1, h2, hconst]
    nlinarith only [h3, hge, hpow2, sq_nonneg ‖μ‖]
  exact ⟨⟨zP, zM, hzP_L, hzM_spec_L, hzM_def, hzP_im, hzP_im_ge, hzM_im, hzP_ge_sq, hzP_pos⟩,
    hMT_norm_lt⟩

private lemma alPdMn_eigenvector_l2CondNumber_lower_bound_aux
    {chiGPa k0GPa phi qMax condBound : ℝ} (hchi0 : 0 ≤ chiGPa) (hchi1 : chiGPa ≤ 3 / 2)
    (hk00 : 0 ≤ k0GPa) (hk01 : k0GPa ≤ 1) (hphi15 : 15 ≤ phi) (hphi20 : phi ≤ 20)
    (hqMax : (10 ^ 9 : ℝ) * chiGPa / Real.exp phi ≤ 6487 * qMax) (hqMax_nn : 0 ≤ qMax)
    (hcond_sq : condBound ^ 2 * (2 + 2 * qMax ^ 2) ≤ 2 * 42125000)
    {n : Vec3} (hn : ‖n‖ = 1) {V : Mat9C} {lam : Idx9 → ℂ} (hV : IsUnit V)
    (hdiag : (alPdMnWaveMatrix9Complete chiGPa 0 k0GPa (Real.exp phi) 1 n).toComplex * V =
      V * Matrix.diagonal lam)
    (hcol : ∀ j : Idx9, ‖WithLp.toLp 2 (fun i ↦ V i j)‖ = 1) :
    condBound ≤ V.l2CondNumber := by
  set ς := Real.exp phi
  have hς_pos : 0 < ς := Real.exp_pos phi
  obtain ⟨hς_lo, _⟩ := exp_bounds_of_15_le_le_20 hphi15 hphi20
  set A := alPdMnWaveMatrix9Complete chiGPa 0 k0GPa ς 1 n
  set c₁L : ℝ := -((10 ^ 9 : ℝ) * 215 / 5100)
  set c₁T : ℝ := -((10 ^ 9 : ℝ) * 65 / 5100)
  set c₂ : ℝ := -((10 ^ 9 : ℝ) * chiGPa)
  set c₃L : ℝ := -((10 ^ 9 : ℝ) * (638 / 10000 + k0GPa)) / ς
  set c₃T : ℝ := -((10 ^ 9 : ℝ) * (44 / 1000 + k0GPa)) / ς
  set M_L := quasicrystalModeBlock c₁L c₂ c₃L 5100 ς
  set M_T := quasicrystalModeBlock c₁T c₂ c₃T 5100 ς
  obtain ⟨⟨zP, zM, hzP_L, hzM_spec_L, hzM_def, hzP_im, hzP_im_ge, hzM_im, hzP_ge_sq, hzP_pos⟩,
      hMT_norm_lt⟩ :=
    alPdMn_longitudinal_complex_pair_and_transverse_bound hchi0 hchi1 hk00 hk01 hς_pos hς_lo
  have hspA : spectrum ℂ A.toComplex = spectrum ℂ M_L.toComplex ∪ spectrum ℂ M_T.toComplex := by
    ext z
    rw [Set.mem_union, mem_spectrum_toComplex_iff_eval_charpoly,
      mem_spectrum_toComplex_iff_eval_charpoly, mem_spectrum_toComplex_iff_eval_charpoly,
      alPdMn_charpoly_split hn, Polynomial.eval_mul, Polynomial.eval_pow, mul_eq_zero,
      pow_eq_zero_iff (by decide : 2 ≠ 0)]
  obtain ⟨j₁, hj₁⟩ := exists_mem_range_of_mul_eq_mul_diagonal hV hdiag
    (hspA ▸ Set.mem_union_left _ hzP_L)
  obtain ⟨j₂, hj₂⟩ := exists_mem_range_of_mul_eq_mul_diagonal hV hdiag
    (hspA ▸ Set.mem_union_left _ hzM_spec_L)
  set uQ : unitaryGroup Idx9 ℂ :=
    ⟨(unitVecOrthogonalFrame9 hn).toComplex, unitVecOrthogonalFrame9_toComplex_mem_unitaryGroup hn⟩
  set W := Matrix.reindex idx9BlockEquiv idx9BlockEquiv
    (star (uQ : Matrix Idx9 Idx9 ℂ) * V)
  have hW_cond : W.l2CondNumber = V.l2CondNumber := by
    rw [l2CondNumber_reindex]
    simpa only [Submonoid.coe_one, Matrix.mul_one] using
      Matrix.l2CondNumber_unitary_mul_mul V (Unitary.star_mem uQ.2) (1 : unitaryGroup Idx9 ℂ).2
  have hW_unit : IsUnit W := by
    have hsu : IsUnit (star (uQ : Matrix Idx9 Idx9 ℂ)) :=
      isUnit_iff_exists_inv.mpr ⟨uQ, Matrix.mem_unitaryGroup_iff'.mp uQ.2⟩
    have hW0 : IsUnit (star (uQ : Matrix Idx9 Idx9 ℂ) * V) := hsu.mul hV
    rw [Matrix.isUnit_iff_isUnit_det] at hW0 ⊢
    dsimp only [W]
    rw [Matrix.reindex_apply, Matrix.det_submatrix_equiv_self]
    exact hW0
  set B : Matrix (Fin 3 ⊕ (Fin 3 ⊕ Fin 3)) (Fin 3 ⊕ (Fin 3 ⊕ Fin 3)) ℂ :=
    Matrix.fromBlocks M_L.toComplex 0 0 (Matrix.fromBlocks M_T.toComplex 0 0 M_T.toComplex)
  have hBW : B * W = W * Matrix.diagonal (lam ∘ idx9BlockEquiv.symm) := by
    have hB_eq : B = Matrix.reindex idx9BlockEquiv idx9BlockEquiv
        (star (uQ : Matrix Idx9 Idx9 ℂ) * A.toComplex * (uQ : Matrix Idx9 Idx9 ℂ)) :=
      (alPdMn_unitary_conj_block hn).symm
    have hU : (uQ : Matrix Idx9 Idx9 ℂ) * star (uQ : Matrix Idx9 Idx9 ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff.mp uQ.2
    have hre_mul (X Y : Matrix Idx9 Idx9 ℂ) :
        Matrix.reindex idx9BlockEquiv idx9BlockEquiv X *
          Matrix.reindex idx9BlockEquiv idx9BlockEquiv Y =
        Matrix.reindex idx9BlockEquiv idx9BlockEquiv (X * Y) := by
      ext i j; simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact idx9BlockEquiv.symm.sum_comp
        (fun m ↦ X (idx9BlockEquiv.symm i) m * Y m (idx9BlockEquiv.symm j))
    rw [hB_eq, show W = Matrix.reindex idx9BlockEquiv idx9BlockEquiv
      (star (uQ : Matrix Idx9 Idx9 ℂ) * V) by rfl, hre_mul,
      show star (uQ : Matrix Idx9 Idx9 ℂ) * A.toComplex * (uQ : Matrix Idx9 Idx9 ℂ) *
        (star (uQ : Matrix Idx9 Idx9 ℂ) * V) = star (uQ : Matrix Idx9 Idx9 ℂ) * (A.toComplex * V) by
        rw [Matrix.mul_assoc _ (uQ : Matrix Idx9 Idx9 ℂ),
          ← Matrix.mul_assoc (uQ : Matrix Idx9 Idx9 ℂ) (star (uQ : Matrix Idx9 Idx9 ℂ)),
          hU, Matrix.one_mul, Matrix.mul_assoc],
      hdiag]
    rw [show Matrix.diagonal (lam ∘ idx9BlockEquiv.symm) =
        Matrix.reindex idx9BlockEquiv idx9BlockEquiv (Matrix.diagonal lam) by
      ext i j; by_cases hij : i = j
      · subst hij; simp
      · simp [hij, idx9BlockEquiv.symm.injective.ne hij]]
    rw [hre_mul, Matrix.mul_assoc]
  have hW_col (k : Fin 3 ⊕ (Fin 3 ⊕ Fin 3)) :
      ‖WithLp.toLp 2 (fun i ↦ W i k)‖ = 1 := by
    let v : EuclideanSpace ℂ Idx9 := WithLp.toLp 2 (fun i ↦ V i (idx9BlockEquiv.symm k))
    have hv1 : ‖v‖ = 1 := hcol (idx9BlockEquiv.symm k)
    have hQv : ‖(UnitaryGroup.toLinearIsometryEquiv ⟨star (uQ : Matrix Idx9 Idx9 ℂ),
        Unitary.star_mem uQ.2⟩) v‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map, hv1]
    have hcol_norm : ‖WithLp.toLp 2 (fun i ↦ W i k)‖ =
        ‖(UnitaryGroup.toLinearIsometryEquiv ⟨star (uQ : Matrix Idx9 Idx9 ℂ),
          Unitary.star_mem uQ.2⟩) v‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← idx9BlockEquiv.sum_comp]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hpt : W (idx9BlockEquiv b) k =
          ((UnitaryGroup.toLinearIsometryEquiv ⟨star (uQ : Matrix Idx9 Idx9 ℂ),
            Unitary.star_mem uQ.2⟩) v).ofLp b := by
        simp only [W, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          UnitaryGroup.toLinearIsometryEquiv_apply]
        change (star (uQ : Matrix Idx9 Idx9 ℂ) * V) b (idx9BlockEquiv.symm k) =
          (star (uQ : Matrix Idx9 Idx9 ℂ) *ᵥ v.ofLp) b
        simp [Matrix.mul_apply, mulVec, dotProduct, v]
      change ‖W (idx9BlockEquiv b) k‖ ^ 2 = _
      rw [hpt]
    exact hcol_norm.trans hQv
  let qFn : ℂ → ℂ := fun z ↦ ((c₂ / ς : ℝ) : ℂ) / (z - (c₃L : ℂ))
  have h_canon_vec (k : Fin 3 ⊕ (Fin 3 ⊕ Fin 3)) {z : ℂ} (hzim : z.im ≠ 0) (hz_ge : 6490 ≤ ‖z‖)
      (hlam_k : lam (idx9BlockEquiv.symm k) = z) :
      (∀ i : Fin 3, W (.inr (.inl i)) k = 0 ∧ W (.inr (.inr i)) k = 0) ∧
      ∃ α : ℂ, ‖α‖ = 1 ∧
        let N : ℝ := Real.sqrt (1 + ‖z‖ ^ 2 + ‖qFn z‖ ^ 2)
        W (.inl 0) k = α / (N : ℂ) ∧
        W (.inl 1) k = α * z / (N : ℂ) ∧
        W (.inl 2) k = α * qFn z / (N : ℂ) := by
    have heig_col : B *ᵥ (fun i ↦ W i k) = z • (fun i ↦ W i k) := by
      ext i
      have hi := congr_fun (congr_fun hBW i) k
      rw [Matrix.mul_apply, Matrix.mul_diagonal] at hi
      change (∑ j, B i j * W j k) = z * W i k
      rw [hi, Function.comp_apply, hlam_k, mul_comm]
    have hz_not_T : z ∉ spectrum ℂ M_T.toComplex := fun h ↦ by linarith [hMT_norm_lt z h]
    have hT_zero (u : Fin 3 → ℂ) (hu : M_T.toComplex *ᵥ u = z • u) : u = 0 := by
      have hker : (z • (1 : Mat3C) - M_T.toComplex) *ᵥ u = 0 := by
        rw [sub_mulVec, smul_mulVec, one_mulVec, hu, sub_self]
      have hunit : IsUnit (z • (1 : Mat3C) - M_T.toComplex) := by
        by_contra hnu
        exact hz_not_T (by rwa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one])
      rcases isUnit_iff_exists_inv'.mp hunit with ⟨Q, hQ⟩
      rw [← one_mulVec u, ← hQ, ← mulVec_mulVec, hker, mulVec_zero]
    have hT1_0 : (fun i : Fin 3 ↦ W (.inr (.inl i)) k) = 0 := by
      refine hT_zero _ ?_
      ext i
      have h1 := congr_fun heig_col (.inr (.inl i))
      simpa [B, mulVec, dotProduct, Fintype.sum_sum_type] using h1
    have hT2_0 : (fun i : Fin 3 ↦ W (.inr (.inr i)) k) = 0 := by
      refine hT_zero _ ?_
      ext i
      have h1 := congr_fun heig_col (.inr (.inr i))
      simpa [B, mulVec, dotProduct, Fintype.sum_sum_type] using h1
    have hL_eig : M_L.toComplex *ᵥ (fun i ↦ W (.inl i) k) = z • (fun i ↦ W (.inl i) k) := by
      ext i
      have h1 := congr_fun heig_col (.inl i)
      simpa [B, mulVec, dotProduct, Fintype.sum_sum_type] using h1
    have hw1 : W (.inl 1) k = z * W (.inl 0) k := by
      have h0 := congr_fun hL_eig 0
      simpa [M_L, mulVec, dotProduct, Fin.sum_univ_three, quasicrystalModeBlock_apply] using h0
    have hw2 : W (.inl 2) k = qFn z * W (.inl 0) k := by
      have h2 := congr_fun hL_eig 2
      simp only [M_L, mulVec, dotProduct, Fin.sum_univ_three, Matrix.toComplex_real,
        Matrix.map_apply, quasicrystalModeBlock_apply, Pi.smul_apply, smul_eq_mul] at h2
      change ((c₂ / ς : ℝ) : ℂ) * W (.inl 0) k + 0 * W (.inl 1) k +
        (c₃L : ℂ) * W (.inl 2) k = z * W (.inl 2) k at h2
      have hne : z - (c₃L : ℂ) ≠ 0 := fun h ↦ by
        have him := congrArg Complex.im h
        simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at him
        exact hzim him
      dsimp [qFn]
      field_simp [hne]
      linear_combination -h2
    have hnorm1 : ‖W (.inl 0) k‖ ^ 2 * (1 + ‖z‖ ^ 2 + ‖qFn z‖ ^ 2) = 1 := by
      have hcol_sq := congrArg (fun r : ℝ ↦ r ^ 2) (hW_col k)
      rw [EuclideanSpace.norm_sq_eq, one_pow, Fintype.sum_sum_type, Fintype.sum_sum_type]
        at hcol_sq
      have hT1s : ∑ i : Fin 3, ‖W (.inr (.inl i)) k‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [congr_fun hT1_0 i]; simp
      have hT2s : ∑ i : Fin 3, ‖W (.inr (.inr i)) k‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [congr_fun hT2_0 i]; simp
      rw [hT1s, hT2s, add_zero, add_zero, Fin.sum_univ_three] at hcol_sq
      dsimp only at hcol_sq
      rw [hw1, hw2, norm_mul, norm_mul, mul_pow, mul_pow] at hcol_sq
      linarith only [hcol_sq]
    set N : ℝ := Real.sqrt (1 + ‖z‖ ^ 2 + ‖qFn z‖ ^ 2)
    have hN2 : N ^ 2 = 1 + ‖z‖ ^ 2 + ‖qFn z‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hNpos : 0 < N := by dsimp [N]; exact Real.sqrt_pos.mpr (by positivity)
    have hnw0 : ‖W (.inl 0) k‖ = 1 / N := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [one_div, inv_pow, hN2]
      exact eq_inv_of_mul_eq_one_left hnorm1
    let α : ℂ := W (.inl 0) k * (N : ℂ)
    have hα : ‖α‖ = 1 := by
      dsimp [α]; rw [norm_mul, hnw0, Complex.norm_real, Real.norm_of_nonneg hNpos.le]
      exact one_div_mul_cancel hNpos.ne'
    refine ⟨fun i ↦ ⟨congr_fun hT1_0 i, congr_fun hT2_0 i⟩, α, hα, ?_, ?_, ?_⟩
    · dsimp [α]; rw [mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hNpos.ne')]
    · dsimp [α]; rw [mul_right_comm, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hNpos.ne'),
        hw1, mul_comm]
    · dsimp [α]; rw [mul_right_comm, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hNpos.ne'),
        hw2, mul_comm]
  set k₁ := idx9BlockEquiv j₁
  set k₂ := idx9BlockEquiv j₂
  have hk_ne : k₁ ≠ k₂ := fun h ↦ by
    have heq : zP = zM := hj₁.symm.trans ((idx9BlockEquiv.injective h) ▸ hj₂)
    linarith only [congrArg Complex.im heq, hzP_im, hzM_im]
  have hzP6490 : (6490 : ℝ) ≤ ‖zP‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg zP) (by linarith only [hzP_ge_sq])
  have hzM6490 : (6490 : ℝ) ≤ ‖zM‖ := by rwa [hzM_def, norm_star]
  obtain ⟨hT_k₁, α₁, hα₁, hk1_0, hk1_1, hk1_2⟩ :=
    h_canon_vec k₁ hzP_im.ne' hzP6490 (by simpa [k₁] using hj₁)
  obtain ⟨hT_k₂, α₂, hα₂, hk2_0, hk2_1, hk2_2⟩ :=
    h_canon_vec k₂ hzM_im.ne hzM6490 (by simpa [k₂] using hj₂)
  have hq_conj : qFn zM = star (qFn zP) := by
    rw [hzM_def]; dsimp [qFn]
    simp only [map_div₀, map_sub, Complex.conj_ofReal]
  have hq_norm_eq : ‖qFn zM‖ = ‖qFn zP‖ := by rw [hq_conj, norm_star]
  have hzM_norm_eq : ‖zM‖ = ‖zP‖ := by rw [hzM_def, norm_star]
  set N : ℝ := Real.sqrt (1 + ‖zP‖ ^ 2 + ‖qFn zP‖ ^ 2)
  have hN_eq : Real.sqrt (1 + ‖zM‖ ^ 2 + ‖qFn zM‖ ^ 2) = N := by
    rw [hzM_norm_eq, hq_norm_eq]
  change W (.inl 0) k₁ = α₁ / (N : ℂ) at hk1_0
  change W (.inl 1) k₁ = α₁ * zP / (N : ℂ) at hk1_1
  change W (.inl 2) k₁ = α₁ * qFn zP / (N : ℂ) at hk1_2
  rw [hN_eq] at hk2_0 hk2_1 hk2_2
  have hN_pos : 0 < N := Real.sqrt_pos.mpr (by positivity)
  have hq_le : ‖qFn zP‖ ≤ qMax := by
    dsimp [qFn]
    have hnum : ‖((c₂ / ς : ℝ) : ℂ)‖ ≤ 6487 * qMax := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hς_pos]
      dsimp [c₂]; rw [abs_neg, abs_of_nonneg (by positivity)]
      simpa [ς] using hqMax
    have hden : (6487 : ℝ) ≤ ‖zP - (c₃L : ℂ)‖ := by
      have him : (zP - (c₃L : ℂ)).im = zP.im := by simp
      exact (hzP_im_ge.trans (le_abs_self _)).trans (him ▸ Complex.abs_im_le_norm _)
    rw [norm_div]
    exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans
      (by rw [mul_div_cancel_left₀ _ (by norm_num)])
  let θ : ℂ := zP / (‖zP‖ : ℂ)
  have hθ : ‖θ‖ = 1 := by
    dsimp [θ]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hzP_pos.le,
      div_self hzP_pos.ne']
  have hθ_zP : star θ * zP = (‖zP‖ : ℂ) := by
    have hzz : star zP * zP = ((‖zP‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    have hst : star θ = star zP / (‖zP‖ : ℂ) := by dsimp [θ]; simp
    rw [hst, div_mul_eq_mul_div, hzz, Complex.ofReal_pow, sq,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hzP_pos.ne')]
  have hθ_zM : θ * zM = (‖zP‖ : ℂ) := by
    have heq : θ * zM = star (star θ * zP) := by simp [hzM_def, mul_comm]
    rw [heq, hθ_zP, Complex.star_def, Complex.conj_ofReal]
  let β₁ : ℂ := α₁⁻¹ * star θ
  let β₂ : ℂ := α₂⁻¹ * θ
  have hβ₁ : ‖β₁‖ = 1 := by simp [β₁, norm_inv, hα₁, hθ]
  have hβ₂ : ‖β₂‖ = 1 := by simp [β₂, norm_inv, hα₂, hθ]
  let s2 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  let x : EuclideanSpace ℂ (Fin 3 ⊕ (Fin 3 ⊕ Fin 3)) :=
    s2 • (β₁ • EuclideanSpace.single k₁ 1 - β₂ • EuclideanSpace.single k₂ 1)
  let y : EuclideanSpace ℂ (Fin 3 ⊕ (Fin 3 ⊕ Fin 3)) :=
    s2 • (β₁ • EuclideanSpace.single k₁ 1 + β₂ • EuclideanSpace.single k₂ 1)
  have hs2_sq : ‖s2‖ ^ 2 = 1 / 2 := by
    dsimp [s2]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div, inv_pow,
      Real.sq_sqrt (by norm_num), one_div]
  have hxy_norm (sgn : ℂ) (hsgn : ‖sgn‖ = 1) :
      ‖s2 • (β₁ • EuclideanSpace.single k₁ (1 : ℂ) +
        sgn • (β₂ • EuclideanSpace.single k₂ (1 : ℂ)))‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, EuclideanSpace.norm_sq_eq]
    have hsum : (∑ i : Fin 3 ⊕ (Fin 3 ⊕ Fin 3),
        ‖(s2 • (β₁ • EuclideanSpace.single k₁ (1 : ℂ) +
          sgn • (β₂ • EuclideanSpace.single k₂ (1 : ℂ)))).ofLp i‖ ^ 2) =
        ‖s2‖ ^ 2 * (‖β₁‖ ^ 2 + ‖sgn * β₂‖ ^ 2) := by
      have hterm (i : Fin 3 ⊕ (Fin 3 ⊕ Fin 3)) :
          ‖(s2 • (β₁ • EuclideanSpace.single k₁ (1 : ℂ) +
            sgn • (β₂ • EuclideanSpace.single k₂ (1 : ℂ)))).ofLp i‖ ^ 2 =
            (if i = k₁ then ‖s2‖ ^ 2 * ‖β₁‖ ^ 2 else 0) +
              (if i = k₂ then ‖s2‖ ^ 2 * ‖sgn * β₂‖ ^ 2 else 0) := by
        by_cases h1 : i = k₁
        · subst h1; simp [EuclideanSpace.single, hk_ne, mul_pow]
        · by_cases h2 : i = k₂
          · subst h2; simp [EuclideanSpace.single, hk_ne.symm, mul_pow]
          · simp [EuclideanSpace.single, h1, h2]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [hsum, hs2_sq, hβ₁, norm_mul, hsgn, hβ₂]; norm_num
  have hxe : x = s2 • (β₁ • EuclideanSpace.single k₁ (1 : ℂ) +
      (-1 : ℂ) • (β₂ • EuclideanSpace.single k₂ (1 : ℂ))) := by simp [x, sub_eq_add_neg]
  have hx1 : ‖x‖ = 1 := hxe ▸ hxy_norm (-1) (by simp)
  have hy1 : ‖y‖ = 1 := by simpa only [y, one_smul] using hxy_norm 1 (by simp)
  have hW_vec (sgn : ℂ) (i : Fin 3 ⊕ (Fin 3 ⊕ Fin 3)) :
      (W.toEuclideanLin (s2 • (β₁ • EuclideanSpace.single k₁ (1 : ℂ) +
        sgn • (β₂ • EuclideanSpace.single k₂ (1 : ℂ))))).ofLp i =
      s2 * (β₁ * W i k₁ + sgn * (β₂ * W i k₂)) := by
    change (∑ k, W i k * (s2 • (β₁ • EuclideanSpace.single k₁ (1 : ℂ) +
      sgn • (β₂ • EuclideanSpace.single k₂ (1 : ℂ)))).ofLp k) = _
    have hcoord (k : Fin 3 ⊕ (Fin 3 ⊕ Fin 3)) :
        (s2 • (β₁ • EuclideanSpace.single k₁ (1 : ℂ) +
          sgn • (β₂ • EuclideanSpace.single k₂ (1 : ℂ)))).ofLp k =
          s2 * ((if k = k₁ then β₁ else 0) + (if k = k₂ then sgn * β₂ else 0)) := by
      by_cases h1 : k = k₁
      · subst h1; simp [EuclideanSpace.single, hk_ne]
      · by_cases h2 : k = k₂
        · subst h2; simp [EuclideanSpace.single, hk_ne.symm]
        · simp [EuclideanSpace.single, h1, h2]
    simp only [hcoord]
    have hsplit (k : Fin 3 ⊕ (Fin 3 ⊕ Fin 3)) :
        W i k * (s2 * ((if k = k₁ then β₁ else 0) + (if k = k₂ then sgn * β₂ else 0))) =
        (if k = k₁ then s2 * (β₁ * W i k₁) else 0) +
          (if k = k₂ then s2 * (sgn * (β₂ * W i k₂)) else 0) := by
      by_cases h1 : k = k₁
      · subst h1; simp [hk_ne]; ring
      · by_cases h2 : k = k₂
        · subst h2; simp [hk_ne.symm]; ring
        · simp [h1, h2]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hα₁0 : β₁ * α₁ = star θ := by
    dsimp [β₁]; rw [mul_right_comm, inv_mul_cancel₀ (fun h ↦ by simp [h] at hα₁), one_mul]
  have hα₂0 : β₂ * α₂ = θ := by
    dsimp [β₂]; rw [mul_right_comm, inv_mul_cancel₀ (fun h ↦ by simp [h] at hα₂), one_mul]
  have hWx_sq : ‖W.toEuclideanLin x‖ ^ 2 ≤ (2 + 2 * qMax ^ 2) / N ^ 2 := by
    have hx_pt (i : Fin 3 ⊕ (Fin 3 ⊕ Fin 3)) :
        (W.toEuclideanLin x).ofLp i = s2 * (β₁ * W i k₁ - β₂ * W i k₂) := by
      rw [hxe, hW_vec]; ring
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hT1 : ∑ i : Fin 3, ‖(W.toEuclideanLin x).ofLp (.inr (.inl i))‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hx_pt, (hT_k₁ i).1, (hT_k₂ i).1]; simp
    have hT2 : ∑ i : Fin 3, ‖(W.toEuclideanLin x).ofLp (.inr (.inr i))‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hx_pt, (hT_k₁ i).2, (hT_k₂ i).2]; simp
    rw [hT1, hT2, add_zero, add_zero, Fin.sum_univ_three]
    have h0 : ‖(W.toEuclideanLin x).ofLp (.inl 0)‖ ^ 2 ≤ 2 / N ^ 2 := by
      rw [hx_pt, hk1_0, hk2_0, show β₁ * (α₁ / (N : ℂ)) - β₂ * (α₂ / (N : ℂ)) =
          (star θ - θ) / (N : ℂ) by linear_combination (1 / (N : ℂ)) * hα₁0 - (1 / (N : ℂ)) * hα₂0,
        norm_mul, mul_pow, hs2_sq, norm_div, Complex.norm_real, Real.norm_of_nonneg hN_pos.le,
        div_pow]
      have hdiff : ‖star θ - θ‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_star, hθ]; norm_num)
      have hdiff2 : ‖star θ - θ‖ ^ 2 ≤ 4 := by nlinarith only [hdiff, norm_nonneg (star θ - θ)]
      calc (1 / 2 : ℝ) * (‖star θ - θ‖ ^ 2 / N ^ 2)
          ≤ (1 / 2 : ℝ) * (4 / N ^ 2) := by gcongr
        _ = 2 / N ^ 2 := by ring
    have h1 : ‖(W.toEuclideanLin x).ofLp (.inl 1)‖ ^ 2 = 0 := by
      rw [hx_pt, hk1_1, hk2_1]
      have hnum : β₁ * (α₁ * zP) - β₂ * (α₂ * zM) = 0 := by
        rw [← mul_assoc, hα₁0, hθ_zP, ← mul_assoc, hα₂0, hθ_zM, sub_self]
      rw [show β₁ * (α₁ * zP / (N : ℂ)) - β₂ * (α₂ * zM / (N : ℂ)) =
          (β₁ * (α₁ * zP) - β₂ * (α₂ * zM)) / (N : ℂ) by ring, hnum, zero_div, mul_zero,
        norm_zero, zero_pow two_ne_zero]
    have h2 : ‖(W.toEuclideanLin x).ofLp (.inl 2)‖ ^ 2 ≤ 2 * qMax ^ 2 / N ^ 2 := by
      rw [hx_pt, hk1_2, hk2_2,
        show β₁ * (α₁ * qFn zP / (N : ℂ)) - β₂ * (α₂ * qFn zM / (N : ℂ)) =
          (star θ * qFn zP - θ * qFn zM) / (N : ℂ) by
          linear_combination (qFn zP / (N : ℂ)) * hα₁0 - (qFn zM / (N : ℂ)) * hα₂0,
        norm_mul, mul_pow, hs2_sq, norm_div, Complex.norm_real, Real.norm_of_nonneg hN_pos.le,
        div_pow]
      have hdiff : ‖star θ * qFn zP - θ * qFn zM‖ ≤ 2 * qMax := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_star, hθ, one_mul, one_mul, hq_norm_eq]
        linarith only [hq_le]
      have hdiff2 : ‖star θ * qFn zP - θ * qFn zM‖ ^ 2 ≤ 4 * qMax ^ 2 := by
        nlinarith only [hdiff, hqMax_nn, norm_nonneg (star θ * qFn zP - θ * qFn zM)]
      calc (1 / 2 : ℝ) * (‖star θ * qFn zP - θ * qFn zM‖ ^ 2 / N ^ 2)
          ≤ (1 / 2 : ℝ) * (4 * qMax ^ 2 / N ^ 2) := by gcongr
        _ = 2 * qMax ^ 2 / N ^ 2 := by ring
    rw [add_div]; linarith only [h0, h1, h2]
  have hWy_ge : Real.sqrt 2 * ‖zP‖ / N ≤ ‖W.toEuclideanLin y‖ := by
    have hye : y = s2 • (β₁ • EuclideanSpace.single k₁ (1 : ℂ) +
        (1 : ℂ) • (β₂ • EuclideanSpace.single k₂ (1 : ℂ))) := by simp [y]
    have hy_pt : (W.toEuclideanLin y).ofLp (.inl 1) =
        s2 * (β₁ * W (.inl 1) k₁ + β₂ * W (.inl 1) k₂) := by
      rw [hye, hW_vec]; ring
    have hval : ‖(W.toEuclideanLin y).ofLp (.inl 1)‖ = Real.sqrt 2 * ‖zP‖ / N := by
      rw [hy_pt, hk1_1, hk2_1,
        show s2 * (β₁ * (α₁ * zP / (N : ℂ)) + β₂ * (α₂ * zM / (N : ℂ))) =
          s2 * ((β₁ * (α₁ * zP) + β₂ * (α₂ * zM)) / (N : ℂ)) by ring,
        ← mul_assoc, hα₁0, hθ_zP, ← mul_assoc, hα₂0, hθ_zM]
      have hreal : (1 / Real.sqrt 2 : ℝ) * ((‖zP‖ + ‖zP‖) / N) = Real.sqrt 2 * ‖zP‖ / N := by
        have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hN_pos.ne', hsq2]; linarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hcast : s2 * (((‖zP‖ : ℂ) + (‖zP‖ : ℂ)) / (N : ℂ)) =
          (((Real.sqrt 2 * ‖zP‖ / N : ℝ) : ℂ)) := by
        dsimp [s2]; rw [← hreal]; push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact hval ▸ PiLp.norm_apply_le (W.toEuclideanLin y) (.inl 1)
  have hW_norm_ge : Real.sqrt 2 * ‖zP‖ / N ≤ ‖W‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    have hle := (toEuclideanCLM (𝕜 := ℂ) W).le_opNorm y
    rw [hy1, mul_one] at hle
    exact hWy_ge.trans hle
  have hWinv_ge : N / Real.sqrt (2 + 2 * qMax ^ 2) ≤ ‖W⁻¹‖ := by
    have hWx_le : ‖W.toEuclideanLin x‖ ≤ Real.sqrt (2 + 2 * qMax ^ 2) / N := by
      rw [← Real.sqrt_sq (norm_nonneg (W.toEuclideanLin x)),
        show Real.sqrt (2 + 2 * qMax ^ 2) / N = Real.sqrt ((2 + 2 * qMax ^ 2) / N ^ 2) by
          rw [Real.sqrt_div (by positivity), Real.sqrt_sq hN_pos.le]]
      exact Real.sqrt_le_sqrt hWx_sq
    have hid : W⁻¹.toEuclideanLin (W.toEuclideanLin x) = x := by
      apply WithLp.ofLp_injective 2
      change W⁻¹ *ᵥ (W *ᵥ x.ofLp) = x.ofLp
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hW_unit),
        one_mulVec]
    have h1 : 1 ≤ ‖W⁻¹‖ * (Real.sqrt (2 + 2 * qMax ^ 2) / N) := by
      calc (1 : ℝ) = ‖x‖ := hx1.symm
        _ = ‖W⁻¹.toEuclideanLin (W.toEuclideanLin x)‖ := by rw [hid]
        _ ≤ ‖W⁻¹‖ * ‖W.toEuclideanLin x‖ := by
              rw [← Matrix.l2_opNorm_toEuclideanCLM]
              exact (toEuclideanCLM (𝕜 := ℂ) W⁻¹).le_opNorm _
        _ ≤ ‖W⁻¹‖ * (Real.sqrt (2 + 2 * qMax ^ 2) / N) :=
              mul_le_mul_of_nonneg_left hWx_le (norm_nonneg _)
    rwa [← div_le_iff₀ (div_pos (Real.sqrt_pos.mpr (by positivity)) hN_pos), one_div,
      inv_div] at h1
  rw [← hW_cond, Matrix.l2CondNumber_def]
  have hprod_ge : (Real.sqrt 2 / Real.sqrt (2 + 2 * qMax ^ 2)) * ‖zP‖ ≤ ‖W‖ * ‖W⁻¹‖ := by
    have h1 := mul_le_mul hW_norm_ge hWinv_ge (by positivity) (norm_nonneg W)
    refine le_trans ?_ h1
    rw [show (Real.sqrt 2 * ‖zP‖ / N) * (N / Real.sqrt (2 + 2 * qMax ^ 2)) =
        (Real.sqrt 2 / Real.sqrt (2 + 2 * qMax ^ 2)) * ‖zP‖ by field_simp [hN_pos.ne']]
  refine le_trans ?_ hprod_ge
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity),
    div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [hcond_sq, hzP_ge_sq]

/-- Universal eigenvector condition number lower bound (`MB_DLP_PMM.tex`, lines 987 and 1086):
across $\chi \in [0, 1.5]\ \mathrm{GPa}$, $k_0 \in [0, 1]\ \mathrm{GPa/m^2}$, $\phi \in [15, 20]$,
and `‖n‖ = 1`, **every** invertible unit-column eigenvector matrix $V$ diagonalizing
`A.toComplex` (`A.toComplex * V = V * diagonal lam`) satisfies $\kappa_2(V) \ge 6470$. -/
theorem alPdMn_eigenvector_l2CondNumber_lower_bound
    {chiGPa k0GPa phi : ℝ} (hchi0 : 0 ≤ chiGPa) (hchi1 : chiGPa ≤ 3 / 2)
    (hk00 : 0 ≤ k0GPa) (hk01 : k0GPa ≤ 1) (hphi15 : 15 ≤ phi) (hphi20 : phi ≤ 20)
    {n : Vec3} (hn : ‖n‖ = 1) {V : Mat9C} {lam : Idx9 → ℂ} (hV : IsUnit V)
    (hdiag : (alPdMnWaveMatrix9Complete chiGPa 0 k0GPa (Real.exp phi) 1 n).toComplex * V =
      V * Matrix.diagonal lam)
    (hcol : ∀ j : Idx9, ‖WithLp.toLp 2 (fun i ↦ V i j)‖ = 1) :
    (6470 : ℝ) ≤ V.l2CondNumber := by
  obtain ⟨hς_lo, _⟩ := exp_bounds_of_15_le_le_20 hphi15 hphi20
  have hq : (10 ^ 9 : ℝ) * chiGPa / Real.exp phi ≤ 6487 * 0.078 := by
    rw [div_le_iff₀ (Real.exp_pos phi)]; nlinarith
  exact alPdMn_eigenvector_l2CondNumber_lower_bound_aux hchi0 hchi1 hk00 hk01 hphi15 hphi20
    hq (by norm_num) (by norm_num) hn hV hdiag hcol

private lemma modeBlock_vec_inv_bound
    {c₂ c₃ ς r q0 N0 N1 : ℝ} {zP zM q1 q2 : ℂ}
    (hς_pos : 0 < ς) (hς_hi : ς ≤ (178482302 : ℝ))
    (hc₂_eq : c₂ = -((10 ^ 9 : ℝ) * (1 / 10)))
    (hN0_pos : 0 < N0) (hN1_pos : 0 < N1)
    (hN0_sq : N0 ^ 2 = 1 + r ^ 2 + q0 ^ 2) (hN1_sq : N1 ^ 2 = 1 + ‖zP‖ ^ 2 + ‖q1‖ ^ 2)
    (hq0_eq : q0 = (c₂ / ς) / (r - c₃)) (hr_icc : r ∈ Set.Icc c₃ 0)
    (hc₃_lo : (-0.36 : ℝ) ≤ c₃) (hr_gap : 0.0002 ≤ r - c₃) (hrc3_le : r - c₃ ≤ 0.001)
    (hN0_lower : (550 : ℝ) ≤ N0) (hN1_lo : (3569 : ℝ) ≤ N1) (hq1_le : ‖q1‖ ≤ 0.0002)
    (hq2_norm : ‖q2‖ = ‖q1‖) (hzM_def : zM = star zP)
    (hzP_re : zP.re = -(r - c₃) / 2) (hzP_im : 0 < zP.im) (hzP_im_lo : (3569 : ℝ) ≤ zP.im)
    (hregime : (‖zP‖ ≤ 6493 ∧ r - c₃ ≤ 0.0003) ∨ ‖zP‖ ≤ 3572) :
    let v0 : Fin 3 → ℂ := ![1 / (N0 : ℂ), (r : ℂ) / (N0 : ℂ), (q0 : ℂ) / (N0 : ℂ)]
    let v1 : Fin 3 → ℂ := ![1 / (N1 : ℂ), zP / (N1 : ℂ), q1 / (N1 : ℂ)]
    let v2 : Fin 3 → ℂ := ![1 / (N1 : ℂ), zM / (N1 : ℂ), q2 / (N1 : ℂ)]
    let V_b : Mat3C := Matrix.of fun i j ↦ match j with | 0 => v0 i | 1 => v1 i | 2 => v2 i
    ∀ c : EuclideanSpace ℂ (Fin 3), ‖c‖ ≤ (4596 : ℝ) * ‖V_b.toEuclideanLin c‖ := by
  intro v0 v1 v2 V_b c
  set y := V_b.toEuclideanLin c
  set c0 := c.ofLp 0; set c1 := c.ofLp 1; set c2 := c.ofLp 2
  set y0 := y.ofLp 0; set y1 := y.ofLp 1; set y2 := y.ofLp 2
  have hcy (i : Fin 3) : y.ofLp i = c0 * v0 i + c1 * v1 i + c2 * v2 i := by
    change (V_b *ᵥ c.ofLp) i = _
    simp only [mulVec, dotProduct, Fin.sum_univ_three, V_b, Matrix.of_apply, c0, c1, c2]
    ring
  have hsum_c : ‖c0‖ ^ 2 + ‖c1‖ ^ 2 + ‖c2‖ ^ 2 = ‖c‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hsum_y : ‖y0‖ ^ 2 + ‖y1‖ ^ 2 + ‖y2‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hy2_le : ‖y2‖ ≤ ‖y‖ := PiLp.norm_apply_le y 2
  have hv02_ge : (0.9999 : ℝ) ≤ ‖v0 2‖ := by
    have h1 : (0.9999 : ℝ) ^ 2 * N0 ^ 2 ≤ q0 ^ 2 := by
      have hr2 : r ^ 2 ≤ 1 := by nlinarith only [hr_icc.1, hr_icc.2, hc₃_lo]
      nlinarith only [hN0_sq, hN0_lower, hr2]
    rw [show v0 2 = (q0 : ℂ) / (N0 : ℂ) from rfl, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hN0_pos.le, Real.norm_eq_abs, le_div_iff₀ hN0_pos]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by rw [mul_pow, sq_abs]; exact h1)
  have hv12_le : ‖v1 2‖ ≤ 1e-7 := by
    rw [show v1 2 = q1 / (N1 : ℂ) from rfl, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hN1_pos.le, div_le_iff₀ hN1_pos]
    linarith only [hq1_le, hN1_lo]
  have hc0_le : ‖c0‖ ≤ 1.0002 * ‖y‖ + 1e-6 * ‖c‖ := by
    have he2 : c0 * v0 2 = y2 - c1 * v1 2 - c2 * v2 2 := by linear_combination -(hcy 2)
    have htri : ‖c0‖ * ‖v0 2‖ ≤ ‖y2‖ + ‖c1‖ * ‖v1 2‖ + ‖c2‖ * ‖v2 2‖ := by
      calc ‖c0‖ * ‖v0 2‖ = ‖c0 * v0 2‖ := (norm_mul _ _).symm
        _ = ‖(y2 - c1 * v1 2) - c2 * v2 2‖ := by rw [he2]
        _ ≤ ‖y2 - c1 * v1 2‖ + ‖c2 * v2 2‖ := norm_sub_le _ _
        _ ≤ ‖y2‖ + ‖c1 * v1 2‖ + ‖c2 * v2 2‖ := by gcongr; exact norm_sub_le _ _
        _ = ‖y2‖ + ‖c1‖ * ‖v1 2‖ + ‖c2‖ * ‖v2 2‖ := by simp only [norm_mul]
    have hc1_le : ‖c1‖ ≤ ‖c‖ := PiLp.norm_apply_le c 1
    have hc2_le : ‖c2‖ ≤ ‖c‖ := PiLp.norm_apply_le c 2
    have hv22_eq : ‖v2 2‖ = ‖v1 2‖ := by
      calc ‖v2 2‖ = ‖q2‖ / ‖(N1 : ℂ)‖ := norm_div q2 (N1 : ℂ)
        _ = ‖q1‖ / ‖(N1 : ℂ)‖ := by rw [hq2_norm]
        _ = ‖v1 2‖ := (norm_div q1 (N1 : ℂ)).symm
    rw [hv22_eq] at htri
    nlinarith only [htri, hv02_ge, hv12_le, hy2_le, hc1_le, hc2_le,
      norm_nonneg c0, norm_nonneg c1, norm_nonneg c2, norm_nonneg c]
  set w0 : ℂ := y0 - c0 * v0 0
  set w1 : ℂ := y1 - c0 * v0 1
  have hw0_eq : c1 + c2 = (N1 : ℂ) * w0 := by
    have h0 : w0 = (c1 + c2) / (N1 : ℂ) := by
      dsimp [w0, y0]; rw [hcy 0]; simp [v1, v2]; ring
    rw [h0, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hN1_pos.ne')]
  have hzp_sub : zP - zM = ((2 * zP.im : ℝ) : ℂ) * Complex.I := by
    rw [hzM_def]; apply Complex.ext <;> simp; ring
  have hzp_add : zP + zM = ((2 * zP.re : ℝ) : ℂ) := by
    rw [hzM_def]; apply Complex.ext <;> simp; ring
  have hw1_eq : ((zP.im : ℂ) * Complex.I) * (c1 - c2) =
      (N1 : ℂ) * (w1 - (zP.re : ℂ) * w0) := by
    have h1 : w1 = (c1 * zP + c2 * zM) / (N1 : ℂ) := by
      dsimp [w1, y1]; rw [hcy 1]; simp [v1, v2]; ring
    have hcomb : 2 * (c1 * zP + c2 * zM) =
        (c1 + c2) * (zP + zM) + (c1 - c2) * (zP - zM) := by ring
    rw [hzp_add, hzp_sub] at hcomb
    have h1N : (N1 : ℂ) * w1 = c1 * zP + c2 * zM := by
      rw [h1, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hN1_pos.ne')]
    push_cast at hcomb
    linear_combination -(2 * h1N + hcomb + 2 * (zP.re : ℂ) * hw0_eq) / 2
  have hc12_add : ‖c1 + c2‖ = N1 * ‖w0‖ := by
    rw [hw0_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hN1_pos.le]
  have hc12_sub : zP.im * ‖c1 - c2‖ ≤ N1 * (‖w1‖ + 0.0005 * ‖w0‖) := by
    have hnorm := congrArg norm hw1_eq
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hzP_im.le, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hN1_pos.le] at hnorm
    have hzre : ‖(zP.re : ℂ)‖ ≤ 0.0005 := by
      rw [Complex.norm_real, Real.norm_eq_abs, hzP_re]
      exact abs_le.mpr ⟨by linarith only [hrc3_le], by linarith only [hr_gap]⟩
    have htri : ‖w1 - (zP.re : ℂ) * w0‖ ≤ ‖w1‖ + 0.0005 * ‖w0‖ :=
      (norm_sub_le _ _).trans (by rw [norm_mul]; gcongr)
    exact hnorm.le.trans (mul_le_mul_of_nonneg_left htri hN1_pos.le)
  have hpar : ‖c1‖ ^ 2 + ‖c2‖ ^ 2 = (‖c1 + c2‖ ^ 2 + ‖c1 - c2‖ ^ 2) / 2 := by
    have h := parallelogram_law_with_norm ℂ c1 c2
    linarith only [h]
  have hc_sub_le : ‖c1 - c2‖ ≤ (N1 / 3569) * (‖w1‖ + 0.0005 * ‖w0‖) := by
    have h1 : 3569 * ‖c1 - c2‖ ≤ zP.im * ‖c1 - c2‖ :=
      mul_le_mul_of_nonneg_right hzP_im_lo (norm_nonneg _)
    have h2 : 3569 * ‖c1 - c2‖ ≤ N1 * (‖w1‖ + 0.0005 * ‖w0‖) := h1.trans hc12_sub
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 3569)]
    linarith only [h2]
  have hr1 : |r| ≤ 0.36 :=
    abs_le.mpr ⟨by linarith only [hr_icc.1, hc₃_lo], by linarith only [hr_icc.2]⟩
  have hy01 : ‖y0‖ ^ 2 + ‖y1‖ ^ 2 ≤ ‖y‖ ^ 2 := by linarith only [hsum_y, sq_nonneg ‖y2‖]
  have hfinish : ∀ {a0 a1 aSum N1_hi C12 aY aC : ℝ},
      0 ≤ a0 → 0 ≤ a1 → 0 ≤ aSum → 0 ≤ N1_hi →
      a0 ^ 2 + a1 ^ 2 ≤ aSum ^ 2 →
      ‖v0 0‖ ≤ a0 → ‖v0 1‖ ≤ a1 → N1 ≤ N1_hi →
      N1_hi ^ 2 + 10 ≤ C12 ^ 2 → (N1_hi / 3569) ^ 2 ≤ 3.5 →
      1 + aSum * 1.0002 ≤ aY → aSum * 1e-6 ≤ aC →
      (1.0002 : ℝ) ^ 2 + C12 ^ 2 / 2 * aY ^ 2 +
        (1.0002 * 1e-6 + C12 ^ 2 / 2 * aY * aC) * 9192 +
        ((1e-6 : ℝ) ^ 2 + C12 ^ 2 / 2 * aC ^ 2) * 4596 ^ 2 ≤ 4596 ^ 2 →
      1 - ((1e-6 : ℝ) ^ 2 + C12 ^ 2 / 2 * aC ^ 2) > 0 →
      ‖c‖ ≤ 4596 * ‖y‖ := by
    intro a0 a1 aSum N1_hi C12 aY aC ha0 ha1 haSum hN1hi_nn haSq hv00 hv01 hN1_hi
      hC12 hrat haY haC hquad hpos_lead
    have hw0_le : ‖w0‖ ≤ ‖y0‖ + a0 * ‖c0‖ :=
      (norm_sub_le _ _).trans (by rw [norm_mul]; nlinarith only [hv00, norm_nonneg c0])
    have hw1_le : ‖w1‖ ≤ ‖y1‖ + a1 * ‖c0‖ :=
      (norm_sub_le _ _).trans (by rw [norm_mul]; nlinarith only [hv01, norm_nonneg c0])
    have hw01_sq : ‖w0‖ ^ 2 + ‖w1‖ ^ 2 ≤ (‖y‖ + aSum * ‖c0‖) ^ 2 := by
      have hcs : a0 * ‖y0‖ + a1 * ‖y1‖ ≤ aSum * ‖y‖ := by
        have h1 : (a0 * ‖y0‖ + a1 * ‖y1‖) ^ 2 ≤ (a0 ^ 2 + a1 ^ 2) * (‖y0‖ ^ 2 + ‖y1‖ ^ 2) := by
          nlinarith only [sq_nonneg (a1 * ‖y0‖ - a0 * ‖y1‖)]
        have h2 : (a0 ^ 2 + a1 ^ 2) * (‖y0‖ ^ 2 + ‖y1‖ ^ 2) ≤ (aSum * ‖y‖) ^ 2 := by
          have : (a0 ^ 2 + a1 ^ 2) * (‖y0‖ ^ 2 + ‖y1‖ ^ 2) ≤ aSum ^ 2 * ‖y‖ ^ 2 :=
            mul_le_mul haSq hy01 (by positivity) (by positivity)
          linarith only [this]
        exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (h1.trans h2)
      have hsq0 := pow_le_pow_left₀ (norm_nonneg _) hw0_le 2
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hw1_le 2
      have hm1 : (a0 * ‖y0‖ + a1 * ‖y1‖) * ‖c0‖ ≤ aSum * ‖y‖ * ‖c0‖ :=
        mul_le_mul_of_nonneg_right hcs (norm_nonneg c0)
      have hm2 : (a0 ^ 2 + a1 ^ 2) * ‖c0‖ ^ 2 ≤ aSum ^ 2 * ‖c0‖ ^ 2 :=
        mul_le_mul_of_nonneg_right haSq (sq_nonneg ‖c0‖)
      linarith only [hsq0, hsq1, hy01, hm1, hm2]
    have hsum_c12 : ‖c1 + c2‖ ^ 2 + ‖c1 - c2‖ ^ 2 ≤ C12 ^ 2 * (‖w0‖ ^ 2 + ‖w1‖ ^ 2) := by
      have hc12a : ‖c1 + c2‖ ^ 2 ≤ N1_hi ^ 2 * ‖w0‖ ^ 2 := by
        rw [hc12_add, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hN1_pos.le hN1_hi 2) (sq_nonneg _)
      have hc12s : ‖c1 - c2‖ ^ 2 ≤ (N1_hi / 3569) ^ 2 * (‖w1‖ + 0.0005 * ‖w0‖) ^ 2 := by
        refine (pow_le_pow_left₀ (norm_nonneg _) hc_sub_le 2).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hN1_hi (by norm_num)) 2)
          (sq_nonneg _)
      have hcross : (N1_hi / 3569) ^ 2 * (‖w1‖ + 0.0005 * ‖w0‖) ^ 2 ≤
          4 * ‖w1‖ ^ 2 + 10 * ‖w0‖ ^ 2 := by
        have h1 : (‖w1‖ + 0.0005 * ‖w0‖) ^ 2 ≤ (1 + 0.0005) * ‖w1‖ ^ 2 + 0.0006 * ‖w0‖ ^ 2 := by
          nlinarith only [sq_nonneg (‖w1‖ - ‖w0‖), norm_nonneg w0, norm_nonneg w1]
        have h2 : (N1_hi / 3569) ^ 2 * (‖w1‖ + 0.0005 * ‖w0‖) ^ 2 ≤
            3.5 * ((1 + 0.0005) * ‖w1‖ ^ 2 + 0.0006 * ‖w0‖ ^ 2) :=
          mul_le_mul hrat h1 (sq_nonneg _) (by norm_num)
        nlinarith only [h2, sq_nonneg ‖w0‖, sq_nonneg ‖w1‖]
      have h4le : 4 ≤ C12 ^ 2 := by nlinarith only [hC12, sq_nonneg N1_hi]
      nlinarith only [hc12a, hc12s, hcross, hC12, h4le, sq_nonneg ‖w0‖, sq_nonneg ‖w1‖]
    have hc_sq : ‖c‖ ^ 2 ≤ (4596 * ‖y‖) ^ 2 := by
      have hbig : ‖c‖ ^ 2 ≤ ‖c0‖ ^ 2 + C12 ^ 2 / 2 * (‖y‖ + aSum * ‖c0‖) ^ 2 := by
        rw [← hsum_c, add_assoc, hpar]
        have h1 : (‖c1 + c2‖ ^ 2 + ‖c1 - c2‖ ^ 2) / 2 ≤
            C12 ^ 2 / 2 * (‖y‖ + aSum * ‖c0‖) ^ 2 := by
          have h2 : C12 ^ 2 * (‖w0‖ ^ 2 + ‖w1‖ ^ 2) ≤ C12 ^ 2 * (‖y‖ + aSum * ‖c0‖) ^ 2 :=
            mul_le_mul_of_nonneg_left hw01_sq (sq_nonneg C12)
          linarith only [hsum_c12, h2]
        linarith only [h1]
      have hbd1 : ‖y‖ + aSum * ‖c0‖ ≤ aY * ‖y‖ + aC * ‖c‖ := by
        nlinarith only [hc0_le, haSum, haY, haC, norm_nonneg y, norm_nonneg c]
      have hbd1_sq : (‖y‖ + aSum * ‖c0‖) ^ 2 ≤ (aY * ‖y‖ + aC * ‖c‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hbd1 2
      have hc0_sq : ‖c0‖ ^ 2 ≤ (1.0002 * ‖y‖ + 1e-6 * ‖c‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg c0) hc0_le 2
      have hcomb : ‖c‖ ^ 2 ≤
          ((1.0002 : ℝ) ^ 2 + C12 ^ 2 / 2 * aY ^ 2) * ‖y‖ ^ 2 +
            2 * (1.0002 * 1e-6 + C12 ^ 2 / 2 * aY * aC) * ‖y‖ * ‖c‖ +
            ((1e-6 : ℝ) ^ 2 + C12 ^ 2 / 2 * aC ^ 2) * ‖c‖ ^ 2 := by
        have h1 : C12 ^ 2 / 2 * (‖y‖ + aSum * ‖c0‖) ^ 2 ≤
            C12 ^ 2 / 2 * (aY * ‖y‖ + aC * ‖c‖) ^ 2 :=
          mul_le_mul_of_nonneg_left hbd1_sq (by positivity)
        linarith only [hbig, hc0_sq, h1]
      have hdiff_nn : 0 ≤ (1 - ((1e-6 : ℝ) ^ 2 + C12 ^ 2 / 2 * aC ^ 2)) *
          ((4596 * ‖y‖) ^ 2 - ‖c‖ ^ 2) := by
        by_contra hlt; push Not at hlt
        have h2y : 2 * ‖y‖ * ‖c‖ ≤
            9192 * ‖y‖ ^ 2 + (1 / 4596 : ℝ) * (‖c‖ ^ 2 - (4596 * ‖y‖) ^ 2) := by
          nlinarith only [sq_nonneg (‖c‖ - 4596 * ‖y‖)]
        have hcoef_nn : 0 ≤ 1.0002 * (1e-6 : ℝ) + C12 ^ 2 / 2 * aY * aC := by
          have haY_nn : 0 ≤ aY := by linarith only [haY, haSum]
          have haC_nn : 0 ≤ aC := by linarith only [haC, haSum]
          positivity
        have hmul_c : (4596 * ‖y‖) ^ 2 < ‖c‖ ^ 2 := by nlinarith only [hlt, hpos_lead]
        have hcross_le : (1.0002 * (1e-6 : ℝ) + C12 ^ 2 / 2 * aY * aC) *
            (2 * ‖y‖ * ‖c‖) ≤
            (1.0002 * (1e-6 : ℝ) + C12 ^ 2 / 2 * aY * aC) *
              (9192 * ‖y‖ ^ 2 + (1 / 4596 : ℝ) * (‖c‖ ^ 2 - (4596 * ‖y‖) ^ 2)) :=
          mul_le_mul_of_nonneg_left h2y hcoef_nn
        have hlead_le : (1 - ((1e-6 : ℝ) ^ 2 + C12 ^ 2 / 2 * aC ^ 2)) *
            (‖c‖ ^ 2 - (4596 * ‖y‖) ^ 2) ≤
            ((1.0002 * (1e-6 : ℝ) + C12 ^ 2 / 2 * aY * aC) / 4596) *
              (‖c‖ ^ 2 - (4596 * ‖y‖) ^ 2) := by
          nlinarith only [hcomb, hcross_le, hquad, sq_nonneg ‖y‖]
        have hcoef_lt : (1.0002 * (1e-6 : ℝ) + C12 ^ 2 / 2 * aY * aC) / 4596 <
            1 - ((1e-6 : ℝ) ^ 2 + C12 ^ 2 / 2 * aC ^ 2) := by
          nlinarith only [hquad, hcoef_nn, sq_nonneg (C12 * aY)]
        nlinarith only [hlead_le, hcoef_lt, hmul_c]
      nlinarith only [hdiff_nn, hpos_lead]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hc_sq
  rcases hregime with ⟨hzP_hi, hrc3_tight⟩ | hzP_hi
  · have hN0_tight : (1800 : ℝ) ≤ N0 := by
      have h1 : 0.55 ≤ -(c₂ / ς) := by
        rw [hc₂_eq, neg_div, neg_neg, le_div_iff₀ hς_pos]; linarith only [hς_hi]
      have hq_ge : (1800 : ℝ) ≤ -q0 := by
        rw [hq0_eq, ← neg_div, le_div_iff₀ (by linarith only [hr_gap])]
        nlinarith only [h1, hrc3_tight]
      refine le_of_pow_le_pow_left₀ two_ne_zero hN0_pos.le ?_
      rw [hN0_sq]; nlinarith only [hq_ge, sq_nonneg r]
    have hN1_hi : N1 ≤ 6493.01 := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
      rw [hN1_sq]
      nlinarith only [pow_le_pow_left₀ (norm_nonneg zP) hzP_hi 2, hq1_le, norm_nonneg q1]
    have hv00_tight : ‖v0 0‖ ≤ 0.0006 := by
      rw [show v0 0 = 1 / (N0 : ℂ) from rfl, norm_div, norm_one, Complex.norm_real,
        Real.norm_of_nonneg hN0_pos.le, div_le_iff₀ hN0_pos]
      linarith only [hN0_tight]
    have hv01_tight : ‖v0 1‖ ≤ 0.0003 := by
      rw [show v0 1 = (r : ℂ) / (N0 : ℂ) from rfl, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hN0_pos.le, Real.norm_eq_abs, div_le_iff₀ hN0_pos]
      linarith only [hr1, hN0_tight]
    exact hfinish (a0 := 0.0006) (a1 := 0.0003) (aSum := 0.0007) (N1_hi := 6493.01)
      (C12 := 6493.02) (aY := 1.000701) (aC := 1e-9)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hv00_tight hv01_tight hN1_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · have hN1_hi : N1 ≤ 3572.1 := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
      rw [hN1_sq]
      nlinarith only [pow_le_pow_left₀ (norm_nonneg zP) hzP_hi 2, hq1_le, norm_nonneg q1]
    have hv00_le : ‖v0 0‖ ≤ 0.002 := by
      rw [show v0 0 = 1 / (N0 : ℂ) from rfl, norm_div, norm_one, Complex.norm_real,
        Real.norm_of_nonneg hN0_pos.le, div_le_iff₀ hN0_pos]
      linarith only [hN0_lower]
    have hv01_le : ‖v0 1‖ ≤ 0.001 := by
      rw [show v0 1 = (r : ℂ) / (N0 : ℂ) from rfl, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hN0_pos.le, Real.norm_eq_abs, div_le_iff₀ hN0_pos]
      linarith only [hr1, hN0_lower]
    exact hfinish (a0 := 0.002) (a1 := 0.001) (aSum := 0.003) (N1_hi := 3572.1)
      (C12 := 3573) (aY := 1.004) (aC := 1e-8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hv00_le hv01_le hN1_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

private lemma alPdMn_chi01_phi19_modeBlock_eigenbasis
    {c₁ c₂ c₃ ς r : ℝ} {zP zM : ℂ}
    (hς_pos : 0 < ς) (hς_lo : (178482300 : ℝ) ≤ ς) (hς_hi : ς ≤ (178482302 : ℝ))
    (hc₂_eq : c₂ = -((10 ^ 9 : ℝ) * (1 / 10))) (hr_icc : r ∈ Set.Icc c₃ 0)
    (hr_ev : (cubicCharPoly (-c₃) (-c₁) (c₁ * c₃ - c₂ ^ 2 / (5100 * ς))).eval r = 0)
    (hzP_spec : zP ∈ spectrum ℂ (quasicrystalModeBlock c₁ c₂ c₃ 5100 ς).toComplex)
    (hzM_def : zM = star zP) (hzP_re : zP.re = -(r - c₃) / 2) (hzP_im : 0 < zP.im)
    (hzP_im_lo : (3569 : ℝ) ≤ zP.im) (hc₃_lo : (-0.36 : ℝ) ≤ c₃) (hr_gap : 0.0002 ≤ r - c₃)
    (hc1_lo : (3569 : ℝ) ^ 2 ≤ -c₁)
    (hregime : (‖zP‖ ≤ 6493 ∧ r - c₃ ≤ 0.0003) ∨ ‖zP‖ ≤ 3572) :
    ∃ (V_b : Mat3C) (lam_b : Fin 3 → ℂ),
      (quasicrystalModeBlock c₁ c₂ c₃ 5100 ς).toComplex * V_b =
        V_b * Matrix.diagonal lam_b ∧
      (∀ j : Fin 3, ‖WithLp.toLp 2 (fun i ↦ V_b i j)‖ = 1) ∧
      IsUnit V_b ∧ ‖V_b‖ ≤ Real.sqrt 2.001 ∧ ‖V_b⁻¹‖ ≤ (4596 : ℝ) := by
  have hr_ne_c₃ : r - c₃ ≠ 0 := by linarith only [hr_gap]
  let lam_b : Fin 3 → ℂ := ![(r : ℂ), zP, zM]
  let q0 : ℝ := (c₂ / ς) / (r - c₃)
  let N0 : ℝ := Real.sqrt (1 + r ^ 2 + q0 ^ 2)
  let q1 : ℂ := ((c₂ / ς : ℝ) : ℂ) / (zP - (c₃ : ℂ))
  let q2 : ℂ := ((c₂ / ς : ℝ) : ℂ) / (zM - (c₃ : ℂ))
  let N1 : ℝ := Real.sqrt (1 + ‖zP‖ ^ 2 + ‖q1‖ ^ 2)
  let v0 : Fin 3 → ℂ := ![1 / (N0 : ℂ), (r : ℂ) / (N0 : ℂ), (q0 : ℂ) / (N0 : ℂ)]
  let v1 : Fin 3 → ℂ := ![1 / (N1 : ℂ), zP / (N1 : ℂ), q1 / (N1 : ℂ)]
  let v2 : Fin 3 → ℂ := ![1 / (N1 : ℂ), zM / (N1 : ℂ), q2 / (N1 : ℂ)]
  let V_b : Mat3C := Matrix.of fun i j ↦ match j with | 0 => v0 i | 1 => v1 i | 2 => v2 i
  have hN0_pos : 0 < N0 := Real.sqrt_pos.mpr (by positivity)
  have hN1_pos : 0 < N1 := Real.sqrt_pos.mpr (by positivity)
  have hN0_sq : N0 ^ 2 = 1 + r ^ 2 + q0 ^ 2 := Real.sq_sqrt (by positivity)
  have hN1_sq : N1 ^ 2 = 1 + ‖zP‖ ^ 2 + ‖q1‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hev := hr_ev; rw [eval_cubicCharPoly] at hev
  have hprod : (r - c₃) * (r ^ 2 - c₁) = c₂ ^ 2 / (5100 * ς) := by linear_combination hev
  have hrc3_le : r - c₃ ≤ (0.001 : ℝ) := by
    have hden_ge : (3569 : ℝ) ^ 2 ≤ r ^ 2 - c₁ := by linarith only [hc1_lo, sq_nonneg r]
    have hnum_hi : c₂ ^ 2 / (5100 * ς) ≤ (0.1e9 : ℝ) ^ 2 / (5100 * 178482300) := by
      have hc2v : c₂ ^ 2 = (0.1e9 : ℝ) ^ 2 := by rw [hc₂_eq]; ring
      rw [hc2v]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hς_lo])
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (3569 : ℝ) ^ 2)
    calc (r - c₃) * (3569 : ℝ) ^ 2
        ≤ (r - c₃) * (r ^ 2 - c₁) := mul_le_mul_of_nonneg_left hden_ge (by linarith only [hr_gap])
      _ = c₂ ^ 2 / (5100 * ς) := hprod
      _ ≤ (0.1e9 : ℝ) ^ 2 / (5100 * 178482300) := hnum_hi
      _ ≤ (0.001 : ℝ) * (3569 : ℝ) ^ 2 := by norm_num
  have hN0_lower : (550 : ℝ) ≤ N0 := by
    have h1 : 0.55 ≤ -(c₂ / ς) := by
      rw [hc₂_eq, neg_div, neg_neg, le_div_iff₀ hς_pos]; linarith only [hς_hi]
    have hq_ge' : (550 : ℝ) ≤ -q0 := by
      dsimp [q0]; rw [← neg_div, le_div_iff₀ (by linarith only [hr_gap])]
      nlinarith only [h1, hrc3_le]
    refine le_of_pow_le_pow_left₀ two_ne_zero hN0_pos.le ?_
    rw [hN0_sq]; nlinarith only [hq_ge', sq_nonneg r]
  have hq1_le : ‖q1‖ ≤ (0.0002 : ℝ) := by
    have hnum : ‖((c₂ / ς : ℝ) : ℂ)‖ ≤ 0.57 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hς_pos]
      rw [hc₂_eq, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ hς_pos]
      linarith only [hς_lo]
    have hden : (3569 : ℝ) ≤ ‖zP - (c₃ : ℂ)‖ := by
      have him : (zP - (c₃ : ℂ)).im = zP.im := by simp
      exact (hzP_im_lo.trans (le_abs_self _)).trans (him ▸ Complex.abs_im_le_norm _)
    dsimp [q1]; rw [norm_div]
    exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans (by norm_num)
  have hq2_eq : q2 = star q1 := by
    dsimp [q2, q1]; rw [hzM_def]; simp
  have hq2_norm : ‖q2‖ = ‖q1‖ := by rw [hq2_eq, norm_star]
  have hN1_lo : (3569 : ℝ) ≤ N1 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero hN1_pos.le ?_
    rw [hN1_sq]
    have hzP_norm_ge : 3569 ^ 2 ≤ ‖zP‖ ^ 2 := by
      have h1 : zP.im ^ 2 ≤ ‖zP‖ ^ 2 := by
        have := (le_abs_self zP.im).trans (Complex.abs_im_le_norm zP)
        nlinarith only [this, norm_nonneg zP, hzP_im]
      nlinarith only [h1, pow_le_pow_left₀ (by norm_num) hzP_im_lo 2]
    linarith only [hzP_norm_ge, sq_nonneg ‖q1‖]
  have hv_norm : ∀ j : Fin 3, ‖WithLp.toLp 2 (fun i ↦ V_b i j)‖ = 1 := fun j ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, one_pow]
    fin_cases j
    · change ‖(1 : ℂ) / (N0 : ℂ)‖ ^ 2 + ‖(r : ℂ) / (N0 : ℂ)‖ ^ 2 + ‖(q0 : ℂ) / (N0 : ℂ)‖ ^ 2 = 1
      simp only [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hN0_pos.le,
        Real.norm_eq_abs, div_pow, one_pow, sq_abs, ← add_div, ← hN0_sq,
        div_self (pow_ne_zero 2 hN0_pos.ne')]
    · change ‖(1 : ℂ) / (N1 : ℂ)‖ ^ 2 + ‖zP / (N1 : ℂ)‖ ^ 2 + ‖q1 / (N1 : ℂ)‖ ^ 2 = 1
      simp only [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hN1_pos.le,
        div_pow, one_pow, ← add_div, ← hN1_sq, div_self (pow_ne_zero 2 hN1_pos.ne')]
    · change ‖(1 : ℂ) / (N1 : ℂ)‖ ^ 2 + ‖zM / (N1 : ℂ)‖ ^ 2 + ‖q2 / (N1 : ℂ)‖ ^ 2 = 1
      simp only [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hN1_pos.le,
        div_pow, one_pow, ← add_div, hzM_def, norm_star, hq2_norm, ← hN1_sq,
        div_self (pow_ne_zero 2 hN1_pos.ne')]
  have heig_mul : (quasicrystalModeBlock c₁ c₂ c₃ 5100 ς).toComplex * V_b =
      V_b * Matrix.diagonal lam_b := by
    have hpoly (z : ℂ) (hp : z ^ 3 - (c₃ : ℂ) * z ^ 2 - (c₁ : ℂ) * z +
        ((c₁ * c₃ - c₂ ^ 2 / (5100 * ς) : ℝ) : ℂ) = 0)
        (hne : z - (c₃ : ℂ) ≠ 0) :
        (c₁ : ℂ) + ((c₂ / 5100 : ℝ) : ℂ) * (((c₂ / ς : ℝ) : ℂ) / (z - (c₃ : ℂ))) = z ^ 2 := by
      have hς_ne : (ς : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hς_pos.ne'
      push_cast at hp ⊢; field_simp [hne, hς_ne] at hp ⊢; linear_combination -hp
    have hcol_vec (z q : ℂ) (N : ℝ) (hN_pos : 0 < N) (hz_ne : z - (c₃ : ℂ) ≠ 0)
        (hq : q = ((c₂ / ς : ℝ) : ℂ) / (z - (c₃ : ℂ)))
        (hp : z ^ 3 - (c₃ : ℂ) * z ^ 2 - (c₁ : ℂ) * z +
          ((c₁ * c₃ - c₂ ^ 2 / (5100 * ς) : ℝ) : ℂ) = 0) :
        (quasicrystalModeBlock c₁ c₂ c₃ 5100 ς).toComplex *ᵥ
            ![1 / (N : ℂ), z / (N : ℂ), q / (N : ℂ)] =
          z • ![1 / (N : ℂ), z / (N : ℂ), q / (N : ℂ)] := by
      have he2 := hpoly z hp hz_ne
      ext i; fin_cases i
      · simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.toComplex_real, Matrix.map_apply,
          quasicrystalModeBlock_apply, Pi.smul_apply, smul_eq_mul]
        change 0 * (1 / (N : ℂ)) + 1 * (z / (N : ℂ)) + 0 * (q / (N : ℂ)) = z * (1 / (N : ℂ))
        ring
      · simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.toComplex_real, Matrix.map_apply,
          quasicrystalModeBlock_apply, Pi.smul_apply, smul_eq_mul]
        change (c₁ : ℂ) * (1 / (N : ℂ)) + 0 * (z / (N : ℂ)) +
            ((c₂ / 5100 : ℝ) : ℂ) * (q / (N : ℂ)) = z * (z / (N : ℂ))
        rw [show (c₁ : ℂ) * (1 / (N : ℂ)) + 0 * (z / (N : ℂ)) +
            ((c₂ / 5100 : ℝ) : ℂ) * (q / (N : ℂ)) =
            ((c₁ : ℂ) + ((c₂ / 5100 : ℝ) : ℂ) * (((c₂ / ς : ℝ) : ℂ) / (z - (c₃ : ℂ)))) /
              (N : ℂ) by rw [hq]; ring]
        rw [he2]; ring
      · simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.toComplex_real, Matrix.map_apply,
          quasicrystalModeBlock_apply, Pi.smul_apply, smul_eq_mul]
        change ((c₂ / ς : ℝ) : ℂ) * (1 / (N : ℂ)) + 0 * (z / (N : ℂ)) +
            (c₃ : ℂ) * (q / (N : ℂ)) = z * (q / (N : ℂ))
        rw [hq]
        field_simp [hz_ne, Complex.ofReal_ne_zero.mpr hN_pos.ne']
        ring
    have hp_r : ((r : ℂ)) ^ 3 - (c₃ : ℂ) * ((r : ℂ)) ^ 2 - (c₁ : ℂ) * (r : ℂ) +
        ((c₁ * c₃ - c₂ ^ 2 / (5100 * ς) : ℝ) : ℂ) = 0 := by
      rw [eval_cubicCharPoly] at hr_ev
      have h1 : (r : ℂ) ^ 3 + ((-c₃ : ℝ) : ℂ) * (r : ℂ) ^ 2 + ((-c₁ : ℝ) : ℂ) * (r : ℂ) +
          ((c₁ * c₃ - c₂ ^ 2 / (5100 * ς) : ℝ) : ℂ) = 0 := by exact_mod_cast hr_ev
      push_cast at h1 ⊢; linear_combination h1
    have hr_ne : ((r : ℂ)) - (c₃ : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero]; exact hr_ne_c₃
    have hq0_c : (q0 : ℂ) = ((c₂ / ς : ℝ) : ℂ) / ((r : ℂ) - (c₃ : ℂ)) := by
      dsimp [q0]; push_cast; rfl
    have hp_zP : zP ^ 3 - (c₃ : ℂ) * zP ^ 2 - (c₁ : ℂ) * zP +
        ((c₁ * c₃ - c₂ ^ 2 / (5100 * ς) : ℝ) : ℂ) = 0 := by
      have hzP_s := hzP_spec
      rw [Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero,
        charpoly_quasicrystalModeBlock_eq_cubicCharPoly, aeval_cubicCharPoly] at hzP_s
      push_cast at hzP_s ⊢; linear_combination hzP_s
    have hp_zM : zM ^ 3 - (c₃ : ℂ) * zM ^ 2 - (c₁ : ℂ) * zM +
        ((c₁ * c₃ - c₂ ^ 2 / (5100 * ς) : ℝ) : ℂ) = 0 := by
      rw [hzM_def]
      have heq : (star zP) ^ 3 - (c₃ : ℂ) * (star zP) ^ 2 - (c₁ : ℂ) * star zP +
          ((c₁ * c₃ - c₂ ^ 2 / (5100 * ς) : ℝ) : ℂ) =
          star (zP ^ 3 - (c₃ : ℂ) * zP ^ 2 - (c₁ : ℂ) * zP +
            ((c₁ * c₃ - c₂ ^ 2 / (5100 * ς) : ℝ) : ℂ)) := by simp
      rw [heq, hp_zP, star_zero]
    have hzP_ne : zP - (c₃ : ℂ) ≠ 0 := fun h ↦ by
      have him := congrArg Complex.im h
      simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at him
      linarith only [him, hzP_im]
    have hzM_ne : zM - (c₃ : ℂ) ≠ 0 := fun h ↦ by
      have him := congrArg Complex.im h
      simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im, hzM_def,
        Complex.star_def, Complex.conj_im] at him
      linarith only [him, hzP_im]
    have hcol0 := hcol_vec (r : ℂ) (q0 : ℂ) N0 hN0_pos hr_ne hq0_c hp_r
    have hcol1 := hcol_vec zP q1 N1 hN1_pos hzP_ne rfl hp_zP
    have hcol2 := hcol_vec zM q2 N1 hN1_pos hzM_ne rfl hp_zM
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    fin_cases j
    · have h := congr_fun hcol0 i; simpa [V_b, lam_b, v0, mulVec, dotProduct, mul_comm] using h
    · have h := congr_fun hcol1 i; simpa [V_b, lam_b, v1, mulVec, dotProduct, mul_comm] using h
    · have h := congr_fun hcol2 i; simpa [V_b, lam_b, v2, mulVec, dotProduct, mul_comm] using h
  have hV_norm : ‖V_b‖ ≤ Real.sqrt 2.001 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine (toEuclideanCLM (𝕜 := ℂ) V_b).opNorm_le_bound (by positivity) fun x ↦ ?_
    set x0 := x.ofLp 0; set x1 := x.ofLp 1; set x2 := x.ofLp 2
    have hsum_x : ‖x0‖ ^ 2 + ‖x1‖ ^ 2 + ‖x2‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hv00 : ‖v0 0‖ ≤ 0.002 := by
      rw [show v0 0 = 1 / (N0 : ℂ) from rfl, norm_div, norm_one, Complex.norm_real,
        Real.norm_of_nonneg hN0_pos.le, div_le_iff₀ hN0_pos]
      linarith only [hN0_lower]
    have hv01 : ‖v0 1‖ ≤ 0.001 := by
      rw [show v0 1 = (r : ℂ) / (N0 : ℂ) from rfl, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hN0_pos.le, Real.norm_eq_abs, div_le_iff₀ hN0_pos]
      have hr1 : |r| ≤ 0.36 :=
        abs_le.mpr ⟨by linarith only [hr_icc.1, hc₃_lo], by linarith only [hr_icc.2]⟩
      linarith only [hr1, hN0_lower]
    have hv02 : ‖v0 2‖ ≤ 1 := by
      rw [show v0 2 = (q0 : ℂ) / (N0 : ℂ) from rfl, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hN0_pos.le, Real.norm_eq_abs, div_le_one hN0_pos]
      refine le_of_pow_le_pow_left₀ two_ne_zero hN0_pos.le ?_
      rw [sq_abs, hN0_sq]; linarith only [sq_nonneg r]
    have hv10 : ‖v1 0‖ ≤ 0.0003 := by
      rw [show v1 0 = 1 / (N1 : ℂ) from rfl, norm_div, norm_one, Complex.norm_real,
        Real.norm_of_nonneg hN1_pos.le, div_le_iff₀ hN1_pos]
      linarith only [hN1_lo]
    have hv11 : ‖v1 1‖ ≤ 1 := by
      rw [show v1 1 = zP / (N1 : ℂ) from rfl, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hN1_pos.le, div_le_one hN1_pos]
      refine le_of_pow_le_pow_left₀ two_ne_zero hN1_pos.le ?_
      rw [hN1_sq]; linarith only [sq_nonneg ‖q1‖]
    have hv12 : ‖v1 2‖ ≤ 1e-7 := by
      rw [show v1 2 = q1 / (N1 : ℂ) from rfl, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hN1_pos.le, div_le_iff₀ hN1_pos]
      linarith only [hq1_le, hN1_lo]
    have hv20 : ‖v2 0‖ = ‖v1 0‖ := rfl
    have hv21 : ‖v2 1‖ = ‖v1 1‖ := by
      calc ‖v2 1‖ = ‖zM‖ / ‖(N1 : ℂ)‖ := norm_div zM (N1 : ℂ)
        _ = ‖zP‖ / ‖(N1 : ℂ)‖ := by rw [hzM_def, norm_star]
        _ = ‖v1 1‖ := (norm_div zP (N1 : ℂ)).symm
    have hv22 : ‖v2 2‖ = ‖v1 2‖ := by
      calc ‖v2 2‖ = ‖q2‖ / ‖(N1 : ℂ)‖ := norm_div q2 (N1 : ℂ)
        _ = ‖q1‖ / ‖(N1 : ℂ)‖ := by rw [hq2_norm]
        _ = ‖v1 2‖ := (norm_div q1 (N1 : ℂ)).symm
    have hcomp (i : Fin 3) :
        (toEuclideanCLM (𝕜 := ℂ) V_b x).ofLp i = x0 * v0 i + x1 * v1 i + x2 * v2 i := by
      change (V_b *ᵥ x.ofLp) i = _
      simp only [mulVec, dotProduct, Fin.sum_univ_three, V_b, Matrix.of_apply, x0, x1, x2]
      ring
    have htri3 (i : Fin 3) : ‖x0 * v0 i + x1 * v1 i + x2 * v2 i‖ ≤
        ‖x0‖ * ‖v0 i‖ + ‖x1‖ * ‖v1 i‖ + ‖x2‖ * ‖v2 i‖ := by
      calc ‖x0 * v0 i + x1 * v1 i + x2 * v2 i‖
          ≤ ‖x0 * v0 i + x1 * v1 i‖ + ‖x2 * v2 i‖ := norm_add_le _ _
        _ ≤ ‖x0 * v0 i‖ + ‖x1 * v1 i‖ + ‖x2 * v2 i‖ := by gcongr; exact norm_add_le _ _
        _ = ‖x0‖ * ‖v0 i‖ + ‖x1‖ * ‖v1 i‖ + ‖x2‖ * ‖v2 i‖ := by simp only [norm_mul]
    have hs0 : ‖x0 * v0 0 + x1 * v1 0 + x2 * v2 0‖ ^ 2 ≤
        0.0001 * ‖x0‖ ^ 2 + 0.0001 * (‖x1‖ ^ 2 + ‖x2‖ ^ 2) := by
      have htri : ‖x0 * v0 0 + x1 * v1 0 + x2 * v2 0‖ ≤
          0.002 * ‖x0‖ + 0.0003 * ‖x1‖ + 0.0003 * ‖x2‖ := by
        have h := htri3 0; rw [hv20] at h
        nlinarith only [h, hv00, hv10, norm_nonneg x0, norm_nonneg x1, norm_nonneg x2]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith only [hsq, sq_nonneg (‖x0‖ - ‖x1‖), sq_nonneg (‖x0‖ - ‖x2‖),
        sq_nonneg (‖x1‖ - ‖x2‖)]
    have hs1 : ‖x0 * v0 1 + x1 * v1 1 + x2 * v2 1‖ ^ 2 ≤
        0.0026 * ‖x0‖ ^ 2 + 2.0008 * (‖x1‖ ^ 2 + ‖x2‖ ^ 2) := by
      have htri : ‖x0 * v0 1 + x1 * v1 1 + x2 * v2 1‖ ≤
          0.001 * ‖x0‖ + (‖x1‖ + ‖x2‖) := by
        have h := htri3 1; rw [hv21] at h
        nlinarith only [h, hv01, hv11, norm_nonneg x0, norm_nonneg x1, norm_nonneg x2]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith only [hsq, sq_nonneg (‖x1‖ - ‖x2‖), sq_nonneg (0.05 * ‖x0‖ - 0.02 * (‖x1‖ + ‖x2‖))]
    have hs2 : ‖x0 * v0 2 + x1 * v1 2 + x2 * v2 2‖ ^ 2 ≤
        1.0001 * ‖x0‖ ^ 2 + 0.0001 * (‖x1‖ ^ 2 + ‖x2‖ ^ 2) := by
      have htri : ‖x0 * v0 2 + x1 * v1 2 + x2 * v2 2‖ ≤
          ‖x0‖ + 1e-7 * (‖x1‖ + ‖x2‖) := by
        have h := htri3 2; rw [hv22] at h
        nlinarith only [h, hv02, hv12, norm_nonneg x0, norm_nonneg x1, norm_nonneg x2]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith only [hsq, sq_nonneg (‖x1‖ - ‖x2‖), sq_nonneg (1e-4 * ‖x0‖ - 1e-3 * (‖x1‖ + ‖x2‖))]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      hcomp 0, hcomp 1, hcomp 2, ← hsum_x]
    linarith only [hs0, hs1, hs2, sq_nonneg ‖x0‖, sq_nonneg ‖x1‖, sq_nonneg ‖x2‖]
  have hV_inv_bd : ∀ c : EuclideanSpace ℂ (Fin 3), ‖c‖ ≤ (4596 : ℝ) * ‖V_b.toEuclideanLin c‖ :=
    modeBlock_vec_inv_bound hς_pos hς_hi hc₂_eq hN0_pos hN1_pos hN0_sq hN1_sq rfl
      hr_icc hc₃_lo hr_gap hrc3_le hN0_lower hN1_lo hq1_le hq2_norm hzM_def hzP_re hzP_im
      hzP_im_lo hregime
  have hV_unit : IsUnit V_b := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨cvec, hc0, hVc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hlin : V_b.toEuclideanLin (WithLp.toLp 2 cvec) = 0 :=
      WithLp.ofLp_injective 2 (by simpa using hVc)
    have hbd := hV_inv_bd (WithLp.toLp 2 cvec)
    rw [hlin, norm_zero, mul_zero] at hbd
    have hc_zero : WithLp.toLp 2 cvec = 0 := norm_le_zero_iff.mp hbd
    exact hc0 (congrArg WithLp.ofLp hc_zero)
  have hV_inv_norm : ‖V_b⁻¹‖ ≤ (4596 : ℝ) := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine (toEuclideanCLM (𝕜 := ℂ) V_b⁻¹).opNorm_le_bound (by norm_num) fun y ↦ ?_
    have hrec : V_b.toEuclideanLin (V_b⁻¹.toEuclideanLin y) = y := by
      apply WithLp.ofLp_injective 2
      change V_b *ᵥ (V_b⁻¹ *ᵥ y.ofLp) = y.ofLp
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hV_unit),
        one_mulVec]
    change ‖V_b⁻¹.toEuclideanLin y‖ ≤ (4596 : ℝ) * ‖y‖
    simpa only [hrec] using hV_inv_bd (V_b⁻¹.toEuclideanLin y)
  exact ⟨V_b, lam_b, heig_mul, hv_norm, hV_unit, hV_norm, hV_inv_norm⟩

/-- Explicit unit-column eigenvector diagonalization witness at $\chi = 0.1\ \mathrm{GPa}$,
$\alpha = 0$, $k_0 = 0$, $\phi = 19$, $k = 1$, achieving $6490 \le \kappa_2(V) \le 6505$
(`MB_DLP_PMM.tex`, line 987: $\kappa_2(V) = 6.50 \times 10^3$). -/
theorem alPdMn_chi01_phi19_exists_unit_eigenbasis_l2CondNumber {n : Vec3} (hn : ‖n‖ = 1) :
    let A := alPdMnWaveMatrix9Complete (1 / 10) 0 0 (Real.exp 19) 1 n
    ∃ (V : Mat9C) (lam : Idx9 → ℂ),
      IsUnit V ∧
      (∀ j : Idx9, ‖WithLp.toLp 2 (fun i ↦ V i j)‖ = 1) ∧
      A.toComplex * V = V * Matrix.diagonal lam ∧
      (6490 : ℝ) ≤ V.l2CondNumber ∧ V.l2CondNumber ≤ (6505 : ℝ) := by
  dsimp only
  set ς := Real.exp 19
  have hς_pos : 0 < ς := Real.exp_pos 19
  obtain ⟨hς_lo, hς_hi⟩ := exp19_bounds_nn
  set A := alPdMnWaveMatrix9Complete (1 / 10) 0 0 ς 1 n
  set c₁L : ℝ := -((10 ^ 9 : ℝ) * 215 / 5100)
  set c₁T : ℝ := -((10 ^ 9 : ℝ) * 65 / 5100)
  set c₂ : ℝ := -((10 ^ 9 : ℝ) * (1 / 10))
  set c₃L : ℝ := -((10 ^ 9 : ℝ) * (638 / 10000)) / ς
  set c₃T : ℝ := -((10 ^ 9 : ℝ) * (44 / 1000)) / ς
  set M_L := quasicrystalModeBlock c₁L c₂ c₃L 5100 ς
  set M_T := quasicrystalModeBlock c₁T c₂ c₃T 5100 ς
  have hc₃L_bd : (-0.36 : ℝ) ≤ c₃L ∧ c₃L ≤ (-0.35 : ℝ) := by
    dsimp [c₃L]; rw [neg_div, le_neg, neg_le, div_le_iff₀ hς_pos, le_div_iff₀ hς_pos]
    constructor <;> linarith only [hς_lo, hς_hi]
  have hc₃T_bd : (-0.25 : ℝ) ≤ c₃T ∧ c₃T ≤ (-0.24 : ℝ) := by
    dsimp [c₃T]; rw [neg_div, le_neg, neg_le, div_le_iff₀ hς_pos, le_div_iff₀ hς_pos]
    constructor <;> linarith only [hς_lo, hς_hi]
  have hc₃L_neg : c₃L < 0 := by linarith only [hc₃L_bd.2]
  have hc₃T_neg : c₃T < 0 := by linarith only [hc₃T_bd.2]
  have hrouthL : c₂ ^ 2 / (5100 * ς) < c₁L * c₃L := by
    have hnum : ((10 ^ 9 : ℝ) * (1 / 10)) ^ 2 / 5100 <
        ((10 ^ 9 : ℝ) * 215 / 5100) * ((10 ^ 9 : ℝ) * (638 / 10000)) := by norm_num
    rw [show c₂ ^ 2 / (5100 * ς) = (((10 ^ 9 : ℝ) * (1 / 10)) ^ 2 / 5100) / ς by
        dsimp [c₂]; ring,
      show c₁L * c₃L = (((10 ^ 9 : ℝ) * 215 / 5100) * ((10 ^ 9 : ℝ) * (638 / 10000))) / ς by
        dsimp [c₁L, c₃L]; ring]
    exact div_lt_div_of_pos_right hnum hς_pos
  have hrouthT : c₂ ^ 2 / (5100 * ς) < c₁T * c₃T := by
    have hnum : ((10 ^ 9 : ℝ) * (1 / 10)) ^ 2 / 5100 <
        ((10 ^ 9 : ℝ) * 65 / 5100) * ((10 ^ 9 : ℝ) * (44 / 1000)) := by norm_num
    rw [show c₂ ^ 2 / (5100 * ς) = (((10 ^ 9 : ℝ) * (1 / 10)) ^ 2 / 5100) / ς by
        dsimp [c₂]; ring,
      show c₁T * c₃T = (((10 ^ 9 : ℝ) * 65 / 5100) * ((10 ^ 9 : ℝ) * (44 / 1000))) / ς by
        dsimp [c₁T, c₃T]; ring]
    exact div_lt_div_of_pos_right hnum hς_pos
  have hc₃L_sq1 : c₃L ^ 2 ≤ 1 := by nlinarith only [hc₃L_bd.1, hc₃L_bd.2]
  have hc₃T_sq1 : c₃T ^ 2 ≤ 1 := by nlinarith only [hc₃T_bd.1, hc₃T_bd.2]
  have hdiscL : ∀ r ∈ Set.Icc c₃L 0, (r - c₃L) ^ 2 < 4 * (-c₁L + r * (r - c₃L)) := by
    rintro r ⟨hr0, hr1⟩
    have h1 : (r - c₃L) ^ 2 ≤ c₃L ^ 2 := by nlinarith only [hr0, hr1]
    have h2 : -(c₃L ^ 2) ≤ 4 * (r * (r - c₃L)) := by nlinarith only [sq_nonneg (2 * r - c₃L)]
    dsimp [c₁L]; linarith only [h1, h2, hc₃L_sq1]
  have hdiscT : ∀ r ∈ Set.Icc c₃T 0, (r - c₃T) ^ 2 < 4 * (-c₁T + r * (r - c₃T)) := by
    rintro r ⟨hr0, hr1⟩
    have h1 : (r - c₃T) ^ 2 ≤ c₃T ^ 2 := by nlinarith only [hr0, hr1]
    have h2 : -(c₃T ^ 2) ≤ 4 * (r * (r - c₃T)) := by nlinarith only [sq_nonneg (2 * r - c₃T)]
    dsimp [c₁T]; linarith only [h1, h2, hc₃T_sq1]
  obtain ⟨rL, zPL, zML, hrL_icc, hrL_ev, hzPL_spec, hzML_def, hzPL_re, hzPL_im, hzPL_im_eq,
      hzPL_sq⟩ :=
    modeBlock_complex_pair_and_norm_ge (by norm_num) hς_pos hc₃L_neg hrouthL hdiscL
  obtain ⟨rT, zPT, zMT, hrT_icc, hrT_ev, hzPT_spec, hzMT_def, hzPT_re, hzPT_im, hzPT_im_eq,
      hzPT_sq⟩ :=
    modeBlock_complex_pair_and_norm_ge (by norm_num) hς_pos hc₃T_neg hrouthT hdiscT
  have hrL_gap : (0.0002 : ℝ) ≤ rL - c₃L := by
    have hev := hrL_ev; rw [eval_cubicCharPoly] at hev
    have hprod : (rL - c₃L) * (rL ^ 2 - c₁L) = c₂ ^ 2 / (5100 * ς) := by linear_combination hev
    have hrL2 : rL ^ 2 ≤ c₃L ^ 2 := by nlinarith only [hrL_icc.1, hrL_icc.2]
    have hden : rL ^ 2 - c₁L ≤ (10 ^ 9 : ℝ) * 215 / 5100 + 1 := by
      dsimp [c₁L]; linarith only [hrL2, hc₃L_sq1]
    have hnum_lo : (0.0002 : ℝ) * ((10 ^ 9 : ℝ) * 215 / 5100 + 1) ≤ c₂ ^ 2 / (5100 * ς) := by
      rw [le_div_iff₀ (by positivity)]; dsimp [c₂]; linarith only [hς_hi]
    have hr_pos : 0 < rL ^ 2 - c₁L := by dsimp [c₁L]; linarith only [sq_nonneg rL]
    refine le_of_mul_le_mul_right ?_ hr_pos
    calc (0.0002 : ℝ) * (rL ^ 2 - c₁L)
        ≤ 0.0002 * ((10 ^ 9 : ℝ) * 215 / 5100 + 1) := by linarith only [hden]
      _ ≤ c₂ ^ 2 / (5100 * ς) := hnum_lo
      _ = (rL - c₃L) * (rL ^ 2 - c₁L) := hprod.symm
  have hrT_gap : (0.0005 : ℝ) ≤ rT - c₃T := by
    have hev := hrT_ev; rw [eval_cubicCharPoly] at hev
    have hprod : (rT - c₃T) * (rT ^ 2 - c₁T) = c₂ ^ 2 / (5100 * ς) := by linear_combination hev
    have hrT2 : rT ^ 2 ≤ c₃T ^ 2 := by nlinarith only [hrT_icc.1, hrT_icc.2]
    have hden : rT ^ 2 - c₁T ≤ (10 ^ 9 : ℝ) * 65 / 5100 + 1 := by
      dsimp [c₁T]; linarith only [hrT2, hc₃T_sq1]
    have hnum_lo : (0.0005 : ℝ) * ((10 ^ 9 : ℝ) * 65 / 5100 + 1) ≤ c₂ ^ 2 / (5100 * ς) := by
      rw [le_div_iff₀ (by positivity)]; dsimp [c₂]; linarith only [hς_hi]
    have hr_pos : 0 < rT ^ 2 - c₁T := by dsimp [c₁T]; linarith only [sq_nonneg rT]
    refine le_of_mul_le_mul_right ?_ hr_pos
    calc (0.0005 : ℝ) * (rT ^ 2 - c₁T)
        ≤ 0.0005 * ((10 ^ 9 : ℝ) * 65 / 5100 + 1) := by linarith only [hden]
      _ ≤ c₂ ^ 2 / (5100 * ς) := hnum_lo
      _ = (rT - c₃T) * (rT ^ 2 - c₁T) := hprod.symm
  have hzPL_im_ge : (6490 : ℝ) ≤ zPL.im := by
    refine le_of_pow_le_pow_left₀ two_ne_zero hzPL_im.le ?_
    have h1 : -(c₃L ^ 2) ≤ 4 * (rL * (rL - c₃L)) := by nlinarith only [sq_nonneg (2 * rL - c₃L)]
    have h2 : (rL - c₃L) ^ 2 ≤ c₃L ^ 2 := by nlinarith only [hrL_icc.1, hrL_icc.2]
    dsimp [c₁L] at hzPL_im_eq ⊢; linarith only [hzPL_im_eq, h1, h2, hc₃L_sq1]
  have hzPT_im_ge : (3569 : ℝ) ≤ zPT.im := by
    refine le_of_pow_le_pow_left₀ two_ne_zero hzPT_im.le ?_
    have h1 : -(c₃T ^ 2) ≤ 4 * (rT * (rT - c₃T)) := by nlinarith only [sq_nonneg (2 * rT - c₃T)]
    have h2 : (rT - c₃T) ^ 2 ≤ c₃T ^ 2 := by nlinarith only [hrT_icc.1, hrT_icc.2]
    dsimp [c₁T] at hzPT_im_eq ⊢; linarith only [hzPT_im_eq, h1, h2, hc₃T_sq1]
  have hzPL_hi : ‖zPL‖ ≤ 6493 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
    have hsub : rL * (rL - c₃L) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hrL_icc.2 (sub_nonneg.mpr hrL_icc.1)
    dsimp [c₁L] at hzPL_sq ⊢; linarith only [hzPL_sq, hsub]
  have hzPT_hi : ‖zPT‖ ≤ 3572 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
    have hsub : rT * (rT - c₃T) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hrT_icc.2 (sub_nonneg.mpr hrT_icc.1)
    dsimp [c₁T] at hzPT_sq ⊢; linarith only [hzPT_sq, hsub]
  have hrL_tight : rL - c₃L ≤ 0.0003 := by
    have hev := hrL_ev; rw [eval_cubicCharPoly] at hev
    have hprod : (rL - c₃L) * (rL ^ 2 - c₁L) = c₂ ^ 2 / (5100 * ς) := by linear_combination hev
    have hden_ge : (10 ^ 9 : ℝ) * 215 / 5100 ≤ rL ^ 2 - c₁L := by
      dsimp [c₁L]; linarith only [sq_nonneg rL]
    have hnum_hi : c₂ ^ 2 / (5100 * ς) ≤ (0.1e9 : ℝ) ^ 2 / (5100 * 178482300) := by
      have hc2v : c₂ ^ 2 = (0.1e9 : ℝ) ^ 2 := by dsimp [c₂]; ring
      rw [hc2v]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hς_lo])
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (10 ^ 9 : ℝ) * 215 / 5100)
    calc (rL - c₃L) * ((10 ^ 9 : ℝ) * 215 / 5100)
        ≤ (rL - c₃L) * (rL ^ 2 - c₁L) :=
          mul_le_mul_of_nonneg_left hden_ge (by linarith only [hrL_gap])
      _ = c₂ ^ 2 / (5100 * ς) := hprod
      _ ≤ (0.1e9 : ℝ) ^ 2 / (5100 * 178482300) := hnum_hi
      _ ≤ (0.0003 : ℝ) * ((10 ^ 9 : ℝ) * 215 / 5100) := by norm_num
  obtain ⟨V_L, lam_L, hML_mul, hVL_col, hVL_unit, hVL_norm, hVL_inv⟩ :=
    alPdMn_chi01_phi19_modeBlock_eigenbasis hς_pos hς_lo hς_hi rfl
      hrL_icc hrL_ev hzPL_spec hzML_def hzPL_re hzPL_im (by linarith only [hzPL_im_ge]) hc₃L_bd.1
      hrL_gap (by norm_num [c₁L]) (Or.inl ⟨hzPL_hi, hrL_tight⟩)
  obtain ⟨V_T, lam_T, hMT_mul, hVT_col, hVT_unit, hVT_norm, hVT_inv⟩ :=
    alPdMn_chi01_phi19_modeBlock_eigenbasis hς_pos hς_lo hς_hi rfl
      hrT_icc hrT_ev hzPT_spec hzMT_def hzPT_re hzPT_im hzPT_im_ge (by linarith only [hc₃T_bd.1])
      (by linarith only [hrT_gap]) (by norm_num [c₁T]) (Or.inr hzPT_hi)
  set B_V : Matrix (Fin 3 ⊕ (Fin 3 ⊕ Fin 3)) (Fin 3 ⊕ (Fin 3 ⊕ Fin 3)) ℂ :=
    Matrix.fromBlocks V_L 0 0 (Matrix.fromBlocks V_T 0 0 V_T)
  set B_lam : Fin 3 ⊕ (Fin 3 ⊕ Fin 3) → ℂ := Sum.elim lam_L (Sum.elim lam_T lam_T)
  set B : Matrix (Fin 3 ⊕ (Fin 3 ⊕ Fin 3)) (Fin 3 ⊕ (Fin 3 ⊕ Fin 3)) ℂ :=
    Matrix.fromBlocks M_L.toComplex 0 0 (Matrix.fromBlocks M_T.toComplex 0 0 M_T.toComplex)
  have hBV_mul : B * B_V = B_V * Matrix.diagonal B_lam := by
    have hdiag : Matrix.diagonal B_lam =
        Matrix.fromBlocks (Matrix.diagonal lam_L) 0 0
          (Matrix.fromBlocks (Matrix.diagonal lam_T) 0 0 (Matrix.diagonal lam_T)) := by
      ext (i | (i | i)) (j | (j | j)) <;> simp [B_lam, Matrix.fromBlocks, Matrix.diagonal]
    rw [hdiag]
    dsimp only [B, B_V, M_L, M_T, c₂] at hML_mul hMT_mul ⊢
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      hML_mul, hMT_mul]
  have hBV_unit : IsUnit B_V := by
    refine isUnit_iff_exists_inv.mpr
      ⟨Matrix.fromBlocks V_L⁻¹ 0 0 (Matrix.fromBlocks V_T⁻¹ 0 0 V_T⁻¹), ?_⟩
    have hL := Matrix.mul_nonsing_inv V_L ((Matrix.isUnit_iff_isUnit_det _).mp hVL_unit)
    have hT := Matrix.mul_nonsing_inv V_T ((Matrix.isUnit_iff_isUnit_det _).mp hVT_unit)
    simp only [B_V, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, hL, hT, Matrix.fromBlocks_one]
  have hBV_inv : B_V⁻¹ = Matrix.fromBlocks V_L⁻¹ 0 0 (Matrix.fromBlocks V_T⁻¹ 0 0 V_T⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    have hL := Matrix.mul_nonsing_inv V_L ((Matrix.isUnit_iff_isUnit_det _).mp hVL_unit)
    have hT := Matrix.mul_nonsing_inv V_T ((Matrix.isUnit_iff_isUnit_det _).mp hVT_unit)
    simp only [B_V, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, hL, hT, Matrix.fromBlocks_one]
  have hBV_cond_le : B_V.l2CondNumber ≤ 6505 := by
    have hnorm : ‖B_V‖ ≤ Real.sqrt 2.001 := by
      refine (l2_opNorm_fromBlocks_zero_le V_L (Matrix.fromBlocks V_T 0 0 V_T)).trans ?_
      exact max_le hVL_norm
        ((l2_opNorm_fromBlocks_zero_le V_T V_T).trans (by rw [max_self]; exact hVT_norm))
    have hinv : ‖B_V⁻¹‖ ≤ 4596 := by
      rw [hBV_inv]
      refine (l2_opNorm_fromBlocks_zero_le V_L⁻¹ (Matrix.fromBlocks V_T⁻¹ 0 0 V_T⁻¹)).trans ?_
      exact max_le hVL_inv
        ((l2_opNorm_fromBlocks_zero_le V_T⁻¹ V_T⁻¹).trans (by rw [max_self]; exact hVT_inv))
    rw [Matrix.l2CondNumber_def]
    have hprod := mul_le_mul hnorm hinv (norm_nonneg B_V⁻¹) (Real.sqrt_nonneg _)
    refine hprod.trans (le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_)
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  set uQ : unitaryGroup Idx9 ℂ :=
    ⟨(unitVecOrthogonalFrame9 hn).toComplex, unitVecOrthogonalFrame9_toComplex_mem_unitaryGroup hn⟩
  set V : Mat9C :=
    (uQ : Matrix Idx9 Idx9 ℂ) * Matrix.reindex idx9BlockEquiv.symm idx9BlockEquiv.symm B_V
  set lam : Idx9 → ℂ := B_lam ∘ idx9BlockEquiv
  have hV_unit : IsUnit V := by
    have hu : IsUnit (uQ : Matrix Idx9 Idx9 ℂ) :=
      isUnit_iff_exists_inv.mpr ⟨star uQ, Matrix.mem_unitaryGroup_iff.mp uQ.2⟩
    have hre : IsUnit (Matrix.reindex idx9BlockEquiv.symm idx9BlockEquiv.symm B_V) := by
      rw [Matrix.isUnit_iff_isUnit_det] at hBV_unit ⊢
      rw [Matrix.reindex_apply, Matrix.det_submatrix_equiv_self]; exact hBV_unit
    exact hu.mul hre
  have hV_col : ∀ j : Idx9, ‖WithLp.toLp 2 (fun i ↦ V i j)‖ = 1 := fun j ↦ by
    let k := idx9BlockEquiv j
    let w : EuclideanSpace ℂ Idx9 := WithLp.toLp 2 (fun i ↦ B_V (idx9BlockEquiv i) k)
    have hw_norm : ‖w‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      dsimp only [w]
      rw [EuclideanSpace.norm_sq_eq, one_pow, idx9BlockEquiv.sum_comp (fun m ↦ ‖B_V m k‖ ^ 2)]
      have hsq_col : ∀ {M : Mat3C} {m : Fin 3},
          ‖WithLp.toLp 2 (fun i ↦ M i m)‖ = 1 → ∑ i : Fin 3, ‖M i m‖ ^ 2 = 1 := fun h ↦ by
        have h2 := congrArg (fun r : ℝ ↦ r ^ 2) h
        rwa [EuclideanSpace.norm_sq_eq, one_pow] at h2
      rcases k with m | (m | m)
      · simpa [B_V, Fintype.sum_sum_type, Matrix.fromBlocks] using hsq_col (hVL_col m)
      · simpa [B_V, Fintype.sum_sum_type, Matrix.fromBlocks] using hsq_col (hVT_col m)
      · simpa [B_V, Fintype.sum_sum_type, Matrix.fromBlocks] using hsq_col (hVT_col m)
    have hQw : ‖(UnitaryGroup.toLinearIsometryEquiv uQ) w‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map, hw_norm]
    have heq : WithLp.toLp 2 (fun i ↦ V i j) = (UnitaryGroup.toLinearIsometryEquiv uQ) w := by
      ext i
      simp only [WithLp.ofLp_toLp, UnitaryGroup.toLinearIsometryEquiv_apply]
      change ((uQ : Matrix Idx9 Idx9 ℂ) *
        Matrix.reindex idx9BlockEquiv.symm idx9BlockEquiv.symm B_V) i j =
        ((uQ : Matrix Idx9 Idx9 ℂ) *ᵥ w.ofLp) i
      simp [Matrix.mul_apply, mulVec, dotProduct, Matrix.reindex_apply, w, k]
    rw [heq, hQw]
  have hV_diag : A.toComplex * V = V * Matrix.diagonal lam := by
    have hre_mul (X Y : Matrix (Fin 3 ⊕ (Fin 3 ⊕ Fin 3)) (Fin 3 ⊕ (Fin 3 ⊕ Fin 3)) ℂ) :
        Matrix.reindex idx9BlockEquiv.symm idx9BlockEquiv.symm X *
          Matrix.reindex idx9BlockEquiv.symm idx9BlockEquiv.symm Y =
        Matrix.reindex idx9BlockEquiv.symm idx9BlockEquiv.symm (X * Y) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
      exact idx9BlockEquiv.sum_comp (fun m ↦ X (idx9BlockEquiv i) m * Y m (idx9BlockEquiv j))
    have hA_conj : A.toComplex =
        (uQ : Matrix Idx9 Idx9 ℂ) *
          Matrix.reindex idx9BlockEquiv.symm idx9BlockEquiv.symm B *
          star (uQ : Matrix Idx9 Idx9 ℂ) := by
      have hB_eq := alPdMn_unitary_conj_block (chiGPa := 1 / 10) (k0GPa := 0) (ς := ς) hn
      simp only [add_zero] at hB_eq
      change Matrix.reindex idx9BlockEquiv idx9BlockEquiv
          (star (uQ : Matrix Idx9 Idx9 ℂ) * A.toComplex * (uQ : Matrix Idx9 Idx9 ℂ)) = B at hB_eq
      have h1 : star (uQ : Matrix Idx9 Idx9 ℂ) * A.toComplex * (uQ : Matrix Idx9 Idx9 ℂ) =
          Matrix.reindex idx9BlockEquiv.symm idx9BlockEquiv.symm B := by
        rw [← hB_eq]; ext i j; simp
      have hU : (uQ : Matrix Idx9 Idx9 ℂ) * star (uQ : Matrix Idx9 Idx9 ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff.mp uQ.2
      calc A.toComplex
          = (uQ : Matrix Idx9 Idx9 ℂ) *
              (star (uQ : Matrix Idx9 Idx9 ℂ) * A.toComplex * (uQ : Matrix Idx9 Idx9 ℂ)) *
              star (uQ : Matrix Idx9 Idx9 ℂ) := by
              rw [← Matrix.mul_assoc (uQ : Matrix Idx9 Idx9 ℂ),
                ← Matrix.mul_assoc (uQ : Matrix Idx9 Idx9 ℂ), hU, Matrix.one_mul,
                Matrix.mul_assoc, hU, Matrix.mul_one]
        _ = (uQ : Matrix Idx9 Idx9 ℂ) *
              Matrix.reindex idx9BlockEquiv.symm idx9BlockEquiv.symm B *
              star (uQ : Matrix Idx9 Idx9 ℂ) := by rw [h1]
    have hU2 : star (uQ : Matrix Idx9 Idx9 ℂ) * (uQ : Matrix Idx9 Idx9 ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp uQ.2
    have hdiag_lam : Matrix.diagonal lam =
        Matrix.reindex idx9BlockEquiv.symm idx9BlockEquiv.symm (Matrix.diagonal B_lam) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [lam]
      · simp [lam, hij, idx9BlockEquiv.injective.ne hij]
    rw [hA_conj]
    calc (uQ : Matrix Idx9 Idx9 ℂ) *
          Matrix.reindex idx9BlockEquiv.symm idx9BlockEquiv.symm B *
          star (uQ : Matrix Idx9 Idx9 ℂ) *
          ((uQ : Matrix Idx9 Idx9 ℂ) *
            Matrix.reindex idx9BlockEquiv.symm idx9BlockEquiv.symm B_V)
        = (uQ : Matrix Idx9 Idx9 ℂ) *
            (Matrix.reindex idx9BlockEquiv.symm idx9BlockEquiv.symm B *
              (star (uQ : Matrix Idx9 Idx9 ℂ) * (uQ : Matrix Idx9 Idx9 ℂ)) *
              Matrix.reindex idx9BlockEquiv.symm idx9BlockEquiv.symm B_V) := by
            simp only [Matrix.mul_assoc]
      _ = (uQ : Matrix Idx9 Idx9 ℂ) *
            Matrix.reindex idx9BlockEquiv.symm idx9BlockEquiv.symm (B * B_V) := by
            rw [hU2, Matrix.mul_one, hre_mul]
      _ = (uQ : Matrix Idx9 Idx9 ℂ) *
            Matrix.reindex idx9BlockEquiv.symm idx9BlockEquiv.symm
              (B_V * Matrix.diagonal B_lam) := by
            rw [hBV_mul]
      _ = V * Matrix.diagonal lam := by
            rw [← hre_mul, ← hdiag_lam, Matrix.mul_assoc]
  have hV_cond_eq : V.l2CondNumber = B_V.l2CondNumber := by
    have h1 : V.l2CondNumber =
        (Matrix.reindex idx9BlockEquiv.symm idx9BlockEquiv.symm B_V).l2CondNumber := by
      simpa only [V, Submonoid.coe_one, Matrix.mul_one] using
        Matrix.l2CondNumber_unitary_mul_mul
          (Matrix.reindex idx9BlockEquiv.symm idx9BlockEquiv.symm B_V) uQ.2
          (1 : unitaryGroup Idx9 ℂ).2
    rw [h1, l2CondNumber_reindex]
  have hV_lo : (6490 : ℝ) ≤ V.l2CondNumber := by
    have hq : (10 ^ 9 : ℝ) * (1 / 10) / Real.exp 19 ≤ 6487 * 0.0001 := by
      rw [div_le_iff₀ hς_pos]; linarith
    exact alPdMn_eigenvector_l2CondNumber_lower_bound_aux (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hq (by norm_num) (by norm_num) hn
      hV_unit hV_diag hV_col
  exact ⟨V, lam, hV_unit, hV_col, hV_diag, hV_lo, hV_cond_eq ▸ hBV_cond_le⟩

end Papers.arxiv_2410_20570

end
