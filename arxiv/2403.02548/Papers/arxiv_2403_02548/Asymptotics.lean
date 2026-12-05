module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Martin, Chau Nguyen, "The least
   primary factor of the multiplicative group", arXiv:2403.02548v1,
   https://arxiv.org/abs/2403.02548v1. Copyright © 2024 Greg Martin, Chau Nguyen (retained under
   CC BY 4.0: https://creativecommons.org/licenses/by/4.0/), provided as-is without warranties
   (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.SelbergDelange.ResidueClassPrimes
public import Papers.arxiv_2403_02548.EulerFactors

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Asymptotic Formulas for $\#\mathcal{A}_q(x)$ and $\#\mathcal{E}_q(x)$

Formalization of Definition 3.10 (the residue-class bridge), Lemma 2.4, Theorem 1.1,
Proposition 3.11, and Theorem 1.3 of Greg Martin and Chau Nguyen, *The least primary factor of the
multiplicative group*, `arXiv:2403.02548v1`, together with the $q = 2$ companion asymptotic and
counterexample documenting why Theorem 1.3 requires $q \ge 3$. All results are proved under
standard Lean axioms.

## Main declarations

* **Residue-class bridge (`Definition 3.10`, `Proposition 3.6`)**:
  `Papers.arxiv_2403_02548.oddGeCountSet_eq_filter_residuePrimeSet`,
  `Papers.arxiv_2403_02548.exponentBeta_eq_card_div_totient`.
* **General odd and full threshold asymptotics (`Proposition 3.11`)**:
  `Papers.arxiv_2403_02548.exists_abs_card_oddGeCountSet_sub_le`,
  `Papers.arxiv_2403_02548.exists_abs_card_geCountSet_sub_le`.
* **Exceptional set $S(n) \ne 2$ (`Lemma 2.4`, `Theorem 1.1`)**:
  `Papers.arxiv_2403_02548.constG4`,
  `Papers.arxiv_2403_02548.constG4_def`,
  `Papers.arxiv_2403_02548.constG4_pos`,
  `Papers.arxiv_2403_02548.constG4_eq_cofactor_div_gamma`,
  `Papers.arxiv_2403_02548.leadingConst_three_eq_three_halves_constG4`,
  `Papers.arxiv_2403_02548.exists_abs_card_oddGeCountSet_three_sub_le`,
  `Papers.arxiv_2403_02548.theorem_exceptions_sharp`,
  `Papers.arxiv_2403_02548.theorem_exceptions`.
* **Main asymptotic (`Theorem 1.3`)**:
  `Papers.arxiv_2403_02548.theorem_main`,
  `Papers.arxiv_2403_02548.theorem_main_of_le_log_cbrt`.
* **Companion $q = 2$ asymptotic and counterexample**:
  `Papers.arxiv_2403_02548.card_excCountSet_two_add_card_geCountSet_three`,
  `Papers.arxiv_2403_02548.exists_abs_card_excCountSet_two_sub_x_le`,
  `Papers.arxiv_2403_02548.exponentBeta_two`,
  `Papers.arxiv_2403_02548.leadingConst_two`,
  `Papers.arxiv_2403_02548.not_theorem_main_at_two`.

## Source correspondence

* `\label{notation 2.1}` (`Definition 3.10`) —
  `oddGeCountSet_eq_filter_residuePrimeSet`, `exponentBeta_eq_card_div_totient`.
* `\label{lemma 4.10}` (`Proposition 3.11`) — `exists_abs_card_oddGeCountSet_sub_le`.
* `\label{A3 asymptotic}` (`Lemma 2.4`) —
  `constG4`, `exists_abs_card_oddGeCountSet_three_sub_le`.
* `\label{exceptions theorem}` (`Theorem 1.1`) —
  `theorem_exceptions_sharp`, `theorem_exceptions`.
* `\label{main theorem}` (`Theorem 1.3`) —
  `theorem_main`, `theorem_main_of_le_log_cbrt`, `not_theorem_main_at_two`.
-/

public section

namespace Papers.arxiv_2403_02548

/-! ### 1. Definition 3.10 bridge and Proposition 3.11 -/

/-- **Definition 3.10 / Proposition 3.6 bridge**: for $q \ge 3$, the set $\mathcal{A}'_q(x)$
coincides with the integers $1 \le n \le \lfloor x \rfloor$ in $\mathcal{N}_{\mathcal{B}_q}$. -/
theorem oddGeCountSet_eq_filter_residuePrimeSet {q : ℕ} (hq3 : 3 ≤ q) (x : ℝ) :
    oddGeCountSet q x =
      (Finset.Icc 1 ⌊x⌋₊).filter
        (· ∈ DirichletCharacter.residuePrimeSet (modulusQ q) (allowedResidues q)) := by
  ext n
  simp only [mem_oddGeCountSet_iff_prime_dvd_mem_allowedResidues hq3, Finset.mem_filter,
    Finset.mem_Icc, DirichletCharacter.mem_residuePrimeSet_iff]
  tauto

/-- $\beta_q = \#\mathcal{B}_q / \phi(Q_q)$. -/
theorem exponentBeta_eq_card_div_totient (q : ℕ) :
    exponentBeta q = ((allowedResidues q).card : ℝ) / ((modulusQ q).totient : ℝ) := by
  rw [exponentBeta_def, card_allowedResidues_eq]

/-- **Proposition 3.11**: for every integer $q \ge 3$ (in particular every
prime power $q \ge 3$),
$$\#\mathcal{A}'_q(x) = \frac{x}{(\log x)^{1 - \beta_q}}
  \left(\frac{G_{\mathcal{B}_q}(1)}{\Gamma(\beta_q)} + O((\log x)^{-1/4})\right)$$
for all $x \ge 2$. -/
theorem exists_abs_card_oddGeCountSet_sub_le {q : ℕ} (hq3 : 3 ≤ q) :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |((oddGeCountSet q x).card : ℝ) -
          x / Real.log x ^ (1 - exponentBeta q) *
            (DirichletCharacter.residuePrimeCofactorOne (modulusQ q) (allowedResidues q) /
              Real.Gamma (exponentBeta q))| ≤
        C * (x / Real.log x ^ (1 - exponentBeta q) * Real.log x ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨C, hC_pos, hbound⟩ :=
    DirichletCharacter.exists_abs_card_residuePrimeSet_sub_le_quarter
      (modulusQ q) (allowedResidues q) (allowedResidues_nonempty q)
  refine ⟨C, hC_pos, fun x hx ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hmain_pow :
      Real.log x ^ (exponentBeta q - 1) = (Real.log x ^ (1 - exponentBeta q))⁻¹ := by
    rw [show exponentBeta q - 1 = -(1 - exponentBeta q) by ring, Real.rpow_neg hlogx_pos.le]
  have herr_pow :
      Real.log x ^ (exponentBeta q - 5 / 4) =
        (Real.log x ^ (1 - exponentBeta q))⁻¹ * Real.log x ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_neg hlogx_pos.le, ← Real.rpow_add hlogx_pos]; congr 1; ring
  have hspec := hbound x hx
  rw [← oddGeCountSet_eq_filter_residuePrimeSet hq3 x, ← exponentBeta_eq_card_div_totient q,
    hmain_pow, herr_pow] at hspec
  have hmain_eq :
      DirichletCharacter.residuePrimeCofactorOne (modulusQ q) (allowedResidues q) /
          Real.Gamma (exponentBeta q) * x * (Real.log x ^ (1 - exponentBeta q))⁻¹ =
        x / Real.log x ^ (1 - exponentBeta q) *
          (DirichletCharacter.residuePrimeCofactorOne (modulusQ q) (allowedResidues q) /
            Real.Gamma (exponentBeta q)) := by
    rw [div_eq_mul_inv (a := x)]; ring
  have herr_eq :
      C * x * ((Real.log x ^ (1 - exponentBeta q))⁻¹ * Real.log x ^ (-(1 / 4 : ℝ))) =
        C * (x / Real.log x ^ (1 - exponentBeta q) * Real.log x ^ (-(1 / 4 : ℝ))) := by
    rw [div_eq_mul_inv (a := x)]; ring
  rwa [hmain_eq, herr_eq] at hspec

/-! ### 2. Lemma 2.4 ($q = 3$ odd count asymptotic) -/

/-- The constant $g_4 = \frac{1}{2\sqrt{2}} \prod_{p \equiv 3 \pmod 4} (1 - p^{-2})^{1/2}$ from
Lemma 2.4. -/
noncomputable def constG4 : ℝ :=
  1 / (2 * Real.sqrt 2) * Real.sqrt eulerProdModFourOne

/-- Definitional unfolding of `constG4`. -/
theorem constG4_def :
    constG4 = 1 / (2 * Real.sqrt 2) * Real.sqrt eulerProdModFourOne := by
  rfl

/-- $g_4 > 0$. -/
theorem constG4_pos : 0 < constG4 := by
  rw [constG4_def]
  exact mul_pos (div_pos one_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))))
    (Real.sqrt_pos.mpr eulerProdModFourOne_pos)

/-- Identification $g_4 = G_{\mathcal{B}_3}(1) / \Gamma(\beta_3)$ (eq. `(5.2)` /
`\label{convergent Euler}`). -/
theorem constG4_eq_cofactor_div_gamma :
    constG4 =
      DirichletCharacter.residuePrimeCofactorOne (modulusQ 3) (allowedResidues 3) /
        Real.Gamma (exponentBeta 3) := by
  rw [constG4_def, residuePrimeCofactorOne_three_eq, exponentBeta_three, Real.Gamma_one_half_eq]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h8 : Real.sqrt (Real.pi / 8) = Real.sqrt Real.pi / (2 * Real.sqrt 2) := by
    rw [Real.sqrt_div hpi.le, show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [h8]
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hspi, hs2]

/-- $C_3 = \frac{3}{2} g_4$. -/
theorem leadingConst_three_eq_three_halves_constG4 :
    leadingConst 3 = 3 / 2 * constG4 := by
  rw [leadingConst_three_eq, constG4_def]; ring

/-- **Lemma 2.4**:
$$\#\mathcal{A}'_3(x) = \frac{g_4 x}{(\log x)^{1/2}} + O\left(\frac{x}{(\log x)^{3/4}}\right)$$
for all $x \ge 2$. -/
theorem exists_abs_card_oddGeCountSet_three_sub_le :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |((oddGeCountSet 3 x).card : ℝ) - constG4 * x / Real.log x ^ (1 / 2 : ℝ)| ≤
        C * (x / Real.log x ^ (3 / 4 : ℝ)) := by
  obtain ⟨C, hC_pos, hbound⟩ := exists_abs_card_oddGeCountSet_sub_le (le_refl 3)
  refine ⟨C, hC_pos, fun x hx ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hspec := hbound x hx
  rw [← constG4_eq_cofactor_div_gamma, exponentBeta_three,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hspec
  have hmul_pow :
      Real.log x ^ (1 / 2 : ℝ) * Real.log x ^ (1 / 4 : ℝ) = Real.log x ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hlogx_pos]; congr 1; norm_num
  have hmain :
      x / Real.log x ^ (1 / 2 : ℝ) * constG4 = constG4 * x / Real.log x ^ (1 / 2 : ℝ) := by ring
  have herr :
      x / Real.log x ^ (1 / 2 : ℝ) * Real.log x ^ (-(1 / 4 : ℝ)) =
        x / Real.log x ^ (3 / 4 : ℝ) := by
    rw [Real.rpow_neg hlogx_pos.le, div_eq_mul_inv, mul_assoc, ← mul_inv, hmul_pow,
      ← div_eq_mul_inv]
  rwa [hmain, herr] at hspec

/-! ### 3. Half-argument shift and asymptotic for $\#\mathcal{A}_q(x)$ -/

/-- Monotonicity comparison of logarithmic error scales: for $a \le b$ and $x \ge 2$,
$x / (\log x)^b \le (\log 2)^{a - b} (x / (\log x)^a)$. -/
private lemma div_log_rpow_le_of_le {a b x : ℝ} (hab : a ≤ b) (hx : 2 ≤ x) :
    x / Real.log x ^ b ≤ Real.log 2 ^ (a - b) * (x / Real.log x ^ a) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hpow : (Real.log x ^ b)⁻¹ ≤ Real.log 2 ^ (a - b) * (Real.log x ^ a)⁻¹ := by
    rw [← Real.rpow_neg hlogx_pos.le, ← Real.rpow_neg hlogx_pos.le,
      show -b = (a - b) + (-a) by ring, Real.rpow_add hlogx_pos]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hlog2_pos (Real.log_le_log (by norm_num) hx) (by linarith))
      (Real.rpow_nonneg hlogx_pos.le _)
  have hmul := mul_le_mul_of_nonneg_left hpow (by linarith : (0 : ℝ) ≤ x)
  rw [div_eq_mul_inv, div_eq_mul_inv]; linarith

/-- For $x \ge 4$, $\frac{1}{2} \log x \le \log(x / 2)$ and $\log x - \log(x / 2) = \log 2$. -/
private lemma log_half_ge_half_log {x : ℝ} (hx : 4 ≤ x) :
    (1 / 2 : ℝ) * Real.log x ≤ Real.log (x / 2) ∧ Real.log x - Real.log (x / 2) = Real.log 2 := by
  have hsub : Real.log x - Real.log (x / 2) = Real.log 2 := by
    rw [Real.log_div (by linarith) (by norm_num : (2 : ℝ) ≠ 0)]; ring
  have hlog2_le : Real.log 2 ≤ Real.log (x / 2) := Real.log_le_log (by norm_num) (by linarith)
  exact ⟨by linarith, hsub⟩

/-- Mean-value bound on the half-argument shift
$|(\log(x / 2))^{-\alpha} - (\log x)^{-\alpha}| \le
  (\log 2 \cdot \alpha \cdot 2^{\alpha + 1}) (\log x)^{-\alpha - 1}$
for $\alpha \ge 0$ and $x \ge 4$. -/
private lemma abs_rpow_log_half_sub_le {α x : ℝ} (hα : 0 ≤ α) (hx : 4 ≤ x) :
    |Real.log (x / 2) ^ (-α) - Real.log x ^ (-α)| ≤
      (Real.log 2 * α * (2 : ℝ) ^ (α + 1)) * Real.log x ^ (-α - 1) := by
  set a : ℝ := Real.log (x / 2)
  set b : ℝ := Real.log x
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha_pos : 0 < a := Real.log_pos (by linarith)
  have hb_pos : 0 < b := Real.log_pos (by linarith)
  obtain ⟨hhalf, hsub⟩ := log_half_ge_half_log hx
  have hab : a < b := by linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-α)) (Set.Icc a b) := fun t ht ↦
    (Real.continuousAt_rpow_const t (-α)
      (Or.inl (lt_of_lt_of_le ha_pos ht.1).ne')).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun t : ℝ ↦ t ^ (-α)) ((-α) * t ^ (-α - 1)) t := fun t ht ↦
    Real.hasDerivAt_rpow_const (p := -α) (Or.inl (lt_trans ha_pos ht.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (-α)) _ hab hcont hderiv
  have hdiff : b ^ (-α) - a ^ (-α) = (b - a) * ((-α) * c ^ (-α - 1)) := by
    have := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hslope; linarith
  have hc_pos : 0 < c := lt_trans ha_pos hc.1
  have habs : |a ^ (-α) - b ^ (-α)| = Real.log 2 * α * c ^ (-α - 1) := by
    rw [abs_sub_comm, hdiff, hsub, abs_mul, abs_mul, abs_of_pos hlog2_pos, abs_neg,
      abs_of_nonneg hα, abs_of_pos (Real.rpow_pos_of_pos hc_pos _)]; ring
  have hc_le : c ^ (-α - 1) ≤ (2 : ℝ) ^ (α + 1) * b ^ (-α - 1) := by
    have h1 := Real.rpow_le_rpow_of_nonpos ha_pos hc.1.le (by linarith : -α - 1 ≤ 0)
    have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (by linarith : -α - 1 ≤ 0)
    rw [Real.mul_rpow (by norm_num) hb_pos.le, one_div, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num), show -(-α - 1) = α + 1 by ring] at h2
    exact h1.trans h2
  rw [habs]
  have hmul := mul_le_mul_of_nonneg_left hc_le (mul_nonneg hlog2_pos.le hα)
  linarith

/-- Asymptotic for $\#\mathcal{A}_q(x) = \#\mathcal{A}'_q(x) + \#\mathcal{A}'_q(x / 2)$ for every
$q \ge 3$ and all $x \ge 2$:
$$\#\mathcal{A}_q(x) = \frac{C_q x}{(\log x)^{1 - \beta_q}}
  + O_q\left(\frac{x}{(\log x)^{5/4 - \beta_q}}\right).$$ -/
theorem exists_abs_card_geCountSet_sub_le {q : ℕ} (hq3 : 3 ≤ q) :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |((geCountSet q x).card : ℝ) -
          leadingConst q * x / Real.log x ^ (1 - exponentBeta q)| ≤
        C * (x / Real.log x ^ (5 / 4 - exponentBeta q)) := by
  obtain ⟨C₁, hC₁_pos, hodd⟩ := exists_abs_card_oddGeCountSet_sub_le hq3
  set β : ℝ := exponentBeta q
  set α : ℝ := 1 - β
  set A : ℝ :=
    DirichletCharacter.residuePrimeCofactorOne (modulusQ q) (allowedResidues q) / Real.Gamma β
  have hβ_le : β ≤ 1 := exponentBeta_le_one q
  have hα_nonneg : 0 ≤ α := sub_nonneg.mpr hβ_le
  have h54_pos : 0 < 5 / 4 - β := by linarith
  have hA_pos : 0 < A := div_pos
    (DirichletCharacter.residuePrimeCofactorOne_pos _ _)
    (Real.Gamma_pos_of_pos (exponentBeta_pos q))
  have hC_eq : leadingConst q = 3 / 2 * A := by rw [leadingConst_def]; ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set K_shift : ℝ := (Real.log 2 * α * (2 : ℝ) ^ (α + 1)) * Real.log 2 ^ (-(3 / 4 : ℝ))
  set C_big : ℝ := C₁ + C₁ / 2 * (2 : ℝ) ^ (5 / 4 - β) + A / 2 * K_shift
  set M_small : ℝ := 4 + leadingConst q * 4 / Real.log 2 ^ α
  set C_small : ℝ := M_small * (Real.log 4 ^ (5 / 4 - β) / 2)
  have hC_big_pos : 0 < C_big := by
    have hK_nonneg : 0 ≤ K_shift := by positivity
    have h2_pos : 0 < (2 : ℝ) ^ (5 / 4 - β) := Real.rpow_pos_of_pos (by norm_num) _
    dsimp only [C_big]
    linarith [mul_pos (half_pos hC₁_pos) h2_pos, mul_nonneg (half_pos hA_pos).le hK_nonneg]
  refine ⟨max C_big C_small, lt_of_lt_of_le hC_big_pos (le_max_left _ _), fun x hx ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hx_pos : 0 < x := by linarith
  by_cases hx4 : 4 ≤ x
  · have hcard : ((geCountSet q x).card : ℝ) =
        ((oddGeCountSet q x).card : ℝ) + ((oddGeCountSet q (x / 2)).card : ℝ) := by
      exact_mod_cast card_geCountSet_eq_add_half hq3 x
    have hlogx2_pos : 0 < Real.log (x / 2) := Real.log_pos (by linarith)
    have hpow_comb (u : ℝ) (hu : 0 < Real.log u) :
        u / Real.log u ^ α * Real.log u ^ (-(1 / 4 : ℝ)) = u / Real.log u ^ (5 / 4 - β) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hu.le, mul_assoc, ← Real.rpow_add hu,
        show -α + -(1 / 4 : ℝ) = -(5 / 4 - β) by ring, Real.rpow_neg hu.le, ← div_eq_mul_inv]
    have hb1 := hodd x hx; rw [hpow_comb x hlogx_pos] at hb1
    have hb2 := hodd (x / 2) (by linarith); rw [hpow_comb (x / 2) hlogx2_pos] at hb2
    have hhalf := (log_half_ge_half_log hx4).1
    have hterm2 :
        C₁ * ((x / 2) / Real.log (x / 2) ^ (5 / 4 - β)) ≤
          C₁ / 2 * (2 : ℝ) ^ (5 / 4 - β) * (x / Real.log x ^ (5 / 4 - β)) := by
      have hpow_le :
          (Real.log (x / 2) ^ (5 / 4 - β))⁻¹ ≤
            (2 : ℝ) ^ (5 / 4 - β) * (Real.log x ^ (5 / 4 - β))⁻¹ := by
        rw [← Real.rpow_neg hlogx2_pos.le, ← Real.rpow_neg hlogx_pos.le]
        have hstep :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (by linarith : -(5 / 4 - β) ≤ 0)
        rw [Real.mul_rpow (by norm_num) hlogx_pos.le, one_div, Real.inv_rpow (by norm_num),
          ← Real.rpow_neg (by norm_num), neg_neg] at hstep
        exact hstep
      have hmul := mul_le_mul_of_nonneg_left hpow_le
        (mul_nonneg hC₁_pos.le (by positivity : 0 ≤ x / 2))
      have hlhs : C₁ * ((x / 2) / Real.log (x / 2) ^ (5 / 4 - β)) =
          C₁ * (x / 2) * (Real.log (x / 2) ^ (5 / 4 - β))⁻¹ := by
        rw [div_eq_mul_inv (b := Real.log (x / 2) ^ (5 / 4 - β))]; ring
      have hrhs : C₁ * (x / 2) * ((2 : ℝ) ^ (5 / 4 - β) * (Real.log x ^ (5 / 4 - β))⁻¹) =
          C₁ / 2 * (2 : ℝ) ^ (5 / 4 - β) * (x / Real.log x ^ (5 / 4 - β)) := by
        rw [div_eq_mul_inv (b := Real.log x ^ (5 / 4 - β))]; ring
      linarith
    have hterm3 :
        A * (x / 2) * |Real.log (x / 2) ^ (-α) - Real.log x ^ (-α)| ≤
          A / 2 * K_shift * (x / Real.log x ^ (5 / 4 - β)) := by
      have hmvt := abs_rpow_log_half_sub_le hα_nonneg hx4
      have hsplit : Real.log x ^ (-α - 1) =
          Real.log x ^ (-(3 / 4 : ℝ)) * (Real.log x ^ (5 / 4 - β))⁻¹ := by
        rw [← Real.rpow_neg hlogx_pos.le, ← Real.rpow_add hlogx_pos]; congr 1; ring
      have h34 := Real.rpow_le_rpow_of_nonpos hlog2_pos (Real.log_le_log (by norm_num) hx)
        (by norm_num : -(3 / 4 : ℝ) ≤ 0)
      have hshift : |Real.log (x / 2) ^ (-α) - Real.log x ^ (-α)| ≤
          K_shift * (Real.log x ^ (5 / 4 - β))⁻¹ := by
        rw [hsplit] at hmvt
        have hcoeff : 0 ≤ Real.log 2 * α * (2 : ℝ) ^ (α + 1) := by positivity
        have hstep := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h34
            (inv_nonneg.mpr (Real.rpow_nonneg hlogx_pos.le (5 / 4 - β))))
          hcoeff
        dsimp only [K_shift]; linarith
      have hmul := mul_le_mul_of_nonneg_left hshift
        (mul_nonneg hA_pos.le (by positivity : 0 ≤ x / 2))
      have hrhs : A * (x / 2) * (K_shift * (Real.log x ^ (5 / 4 - β))⁻¹) =
          A / 2 * K_shift * (x / Real.log x ^ (5 / 4 - β)) := by
        rw [div_eq_mul_inv (b := Real.log x ^ (5 / 4 - β))]; ring
      linarith
    have hdecomp :
        ((geCountSet q x).card : ℝ) - leadingConst q * x / Real.log x ^ α =
          (((oddGeCountSet q x).card : ℝ) - x / Real.log x ^ α * A) +
            (((oddGeCountSet q (x / 2)).card : ℝ) - (x / 2) / Real.log (x / 2) ^ α * A) +
            A * (x / 2) * (Real.log (x / 2) ^ (-α) - Real.log x ^ (-α)) := by
      rw [hcard, hC_eq, Real.rpow_neg hlogx2_pos.le, Real.rpow_neg hlogx_pos.le]
      simp only [div_eq_mul_inv]; ring
    have htri :
        |((geCountSet q x).card : ℝ) - leadingConst q * x / Real.log x ^ α| ≤
          |((oddGeCountSet q x).card : ℝ) - x / Real.log x ^ α * A| +
            |((oddGeCountSet q (x / 2)).card : ℝ) - (x / 2) / Real.log (x / 2) ^ α * A| +
            A * (x / 2) * |Real.log (x / 2) ^ (-α) - Real.log x ^ (-α)| := by
      rw [hdecomp]
      have h1 := abs_add_le
        ((((oddGeCountSet q x).card : ℝ) - x / Real.log x ^ α * A) +
          (((oddGeCountSet q (x / 2)).card : ℝ) - (x / 2) / Real.log (x / 2) ^ α * A))
        (A * (x / 2) * (Real.log (x / 2) ^ (-α) - Real.log x ^ (-α)))
      have h2 := abs_add_le
        (((oddGeCountSet q x).card : ℝ) - x / Real.log x ^ α * A)
        (((oddGeCountSet q (x / 2)).card : ℝ) - (x / 2) / Real.log (x / 2) ^ α * A)
      have h3 :
          |A * (x / 2) * (Real.log (x / 2) ^ (-α) - Real.log x ^ (-α))| =
            A * (x / 2) * |Real.log (x / 2) ^ (-α) - Real.log x ^ (-α)| := by
        rw [abs_mul, abs_of_pos (mul_pos hA_pos (by positivity))]
      linarith
    have hfac :
        C₁ * (x / Real.log x ^ (5 / 4 - β)) +
            C₁ / 2 * (2 : ℝ) ^ (5 / 4 - β) * (x / Real.log x ^ (5 / 4 - β)) +
            A / 2 * K_shift * (x / Real.log x ^ (5 / 4 - β)) =
          C_big * (x / Real.log x ^ (5 / 4 - β)) := by
      simp only [C_big]; ring
    have hsum :
        |((geCountSet q x).card : ℝ) - leadingConst q * x / Real.log x ^ α| ≤
          C_big * (x / Real.log x ^ (5 / 4 - β)) := by linarith
    exact hsum.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (div_nonneg hx_pos.le (Real.rpow_nonneg hlogx_pos.le _)))
  · have hx_lt : x < 4 := not_le.mp hx4
    have hcard_le : ((geCountSet q x).card : ℝ) ≤ 4 := by
      have hsub : geCountSet q x ⊆ Finset.Icc 1 ⌊x⌋₊ := by
        rw [geCountSet_def]; exact Finset.filter_subset _ _
      have hc1 : (geCountSet q x).card ≤ ⌊x⌋₊ := by
        have := Finset.card_le_card hsub
        rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
      have hc2 : ((geCountSet q x).card : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hc1
      linarith [Nat.floor_le hx_pos.le]
    have hmain_le : leadingConst q * x / Real.log x ^ α ≤ leadingConst q * 4 / Real.log 2 ^ α :=
      div_le_div₀ (mul_nonneg (leadingConst_pos q).le (by norm_num))
        (mul_le_mul_of_nonneg_left hx_lt.le (leadingConst_pos q).le)
        (Real.rpow_pos_of_pos hlog2_pos _)
        (Real.rpow_le_rpow hlog2_pos.le (Real.log_le_log (by norm_num) hx) hα_nonneg)
    have hlhs_le :
        |((geCountSet q x).card : ℝ) - leadingConst q * x / Real.log x ^ α| ≤ M_small := by
      have h1 : 0 ≤ ((geCountSet q x).card : ℝ) := Nat.cast_nonneg _
      have h2 : 0 ≤ leadingConst q * x / Real.log x ^ α :=
        div_nonneg (mul_nonneg (leadingConst_pos q).le hx_pos.le) (Real.rpow_nonneg hlogx_pos.le _)
      rw [abs_le]; dsimp only [M_small]; constructor <;> linarith
    have hrhs_ge : 2 / Real.log 4 ^ (5 / 4 - β) ≤ x / Real.log x ^ (5 / 4 - β) :=
      div_le_div₀ (by linarith) hx (Real.rpow_pos_of_pos hlogx_pos _)
        (Real.rpow_le_rpow hlogx_pos.le (Real.log_le_log hx_pos hx_lt.le) h54_pos.le)
    have hC_small_mul : M_small ≤ C_small * (x / Real.log x ^ (5 / 4 - β)) := by
      have hM_nonneg : 0 ≤ M_small := by
        have := (leadingConst_pos q).le
        have := Real.rpow_pos_of_pos hlog2_pos α
        positivity
      have hlog4_ne : Real.log 4 ^ (5 / 4 - β) ≠ 0 := (Real.rpow_pos_of_pos hlog4_pos _).ne'
      calc M_small = C_small * (2 / Real.log 4 ^ (5 / 4 - β)) := by
            simp only [C_small]; field_simp [hlog4_ne]
        _ ≤ C_small * (x / Real.log x ^ (5 / 4 - β)) :=
            mul_le_mul_of_nonneg_left hrhs_ge (mul_nonneg hM_nonneg (by positivity))
    exact (hlhs_le.trans hC_small_mul).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (div_nonneg hx_pos.le (Real.rpow_nonneg hlogx_pos.le _)))

/-! ### 4. Theorem 1.1 (sharp and headline forms) -/

/-- **Theorem 1.1 (sharp error term from the proof)**:
$$\#\{1 \le n \le x : S(n) \ne 2\} = C_3 \frac{x}{(\log x)^{1/2}}
  + O\left(\frac{x}{(\log x)^{3/4}}\right)$$
for all $x \ge 2$. -/
theorem theorem_exceptions_sharp :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ leastPrimaryFactor n ≠ 2)).card : ℝ) -
          leadingConst 3 * x / Real.log x ^ (1 / 2 : ℝ)| ≤
        C * (x / Real.log x ^ (3 / 4 : ℝ)) := by
  obtain ⟨C, hC_pos, hbound⟩ := exists_abs_card_geCountSet_sub_le (le_refl 3)
  refine ⟨C, hC_pos, fun x hx ↦ ?_⟩
  have hspec := hbound x hx
  rw [geCountSet_three_eq_ne_two, exponentBeta_three,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (5 / 4 : ℝ) - 1 / 2 = 3 / 4 by norm_num] at hspec
  exact hspec

/-- **Theorem 1.1**:
$$\#\{1 \le n \le x : S(n) \ne 2\} = C_3 \frac{x}{(\log x)^{1/2}}
  + O\left(\frac{x}{(\log x)^{2/3}}\right)$$
for all $x \ge 2$, where $C_3 = \frac{3}{4\sqrt{2}}
\prod_{p \equiv 3 \pmod 4} (1 - p^{-2})^{1/2}$. -/
theorem theorem_exceptions :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ leastPrimaryFactor n ≠ 2)).card : ℝ) -
          leadingConst 3 * x / Real.log x ^ (1 / 2 : ℝ)| ≤
        C * (x / Real.log x ^ (2 / 3 : ℝ)) := by
  obtain ⟨C, hC_pos, hbound⟩ := theorem_exceptions_sharp
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C * Real.log 2 ^ ((2 / 3 : ℝ) - 3 / 4),
    mul_pos hC_pos (Real.rpow_pos_of_pos hlog2_pos _), fun x hx ↦ ?_⟩
  have hcomp := mul_le_mul_of_nonneg_left
    (div_log_rpow_le_of_le (a := 2 / 3) (b := 3 / 4) (by norm_num) hx) hC_pos.le
  linarith [hbound x hx]

/-! ### 5. Theorem 1.3 (asymptotic for $\#\mathcal{E}_q(x)$ for prime powers $q \ge 3$) -/

/-- **Theorem 1.3**: for every prime power $q \ge 3$,
$\beta_{q^+} < \beta_q$ (so the error term is strictly lower order than the main term) and
$$\#\mathcal{E}_q(x) = \frac{C_q x}{(\log x)^{1 - \beta_q}}
  + O_q\left(\frac{x}{(\log x)^{1 - \beta_{q^+}}}\right)$$
for all $x \ge 2$. -/
theorem theorem_main {q : ℕ} (hq : IsPrimePow q) (hq3 : 3 ≤ q) :
    exponentBeta (nextPrimePower q) < exponentBeta q ∧
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |((excCountSet q x).card : ℝ) -
          leadingConst q * x / Real.log x ^ (1 - exponentBeta q)| ≤
        C * (x / Real.log x ^ (1 - exponentBeta (nextPrimePower q))) := by
  refine ⟨exponentBeta_nextPrimePower_lt hq hq3, ?_⟩
  have hqplus3 : 3 ≤ nextPrimePower q := by have := lt_nextPrimePower q; omega
  obtain ⟨C₁, hC₁_pos, hbound1⟩ := exists_abs_card_geCountSet_sub_le hq3
  obtain ⟨C₂, hC₂_pos, hbound2⟩ := exists_abs_card_geCountSet_sub_le hqplus3
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβ_le : 1 - exponentBeta (nextPrimePower q) ≤ 5 / 4 - exponentBeta q := by
    linarith [exponentBeta_sub_nextPrimePower_lt_one_fourth hq3]
  set δ : ℝ := (1 - exponentBeta (nextPrimePower q)) - (5 / 4 - exponentBeta q)
  set C : ℝ :=
    C₁ * Real.log 2 ^ δ + leadingConst (nextPrimePower q) + C₂ * Real.log 2 ^ (-(1 / 4 : ℝ))
  have hC_pos : 0 < C := by
    have h1 := mul_pos hC₁_pos (Real.rpow_pos_of_pos hlog2_pos δ)
    have h2 := leadingConst_pos (nextPrimePower q)
    have h3 := mul_pos hC₂_pos (Real.rpow_pos_of_pos hlog2_pos (-(1 / 4 : ℝ)))
    dsimp only [C]; linarith
  refine ⟨C, hC_pos, fun x hx ↦ ?_⟩
  have hsub_fin : geCountSet (nextPrimePower q) x ⊆ geCountSet q x := fun n hn ↦ by
    rw [mem_geCountSet_iff] at hn ⊢
    exact ⟨hn.1, hn.2.1, le_trans (ENat.natCast_le_natCast.mpr (lt_nextPrimePower q).le) hn.2.2⟩
  have hcard_cast :
      ((excCountSet q x).card : ℝ) =
        ((geCountSet q x).card : ℝ) - ((geCountSet (nextPrimePower q) x).card : ℝ) := by
    rw [card_excCountSet_eq_sub, Nat.cast_sub (Finset.card_le_card hsub_fin)]
  have htri :
      |((excCountSet q x).card : ℝ) - leadingConst q * x / Real.log x ^ (1 - exponentBeta q)| ≤
        |((geCountSet q x).card : ℝ) - leadingConst q * x / Real.log x ^ (1 - exponentBeta q)| +
          ((geCountSet (nextPrimePower q) x).card : ℝ) := by
    have hrew :
        ((excCountSet q x).card : ℝ) - leadingConst q * x / Real.log x ^ (1 - exponentBeta q) =
          (((geCountSet q x).card : ℝ) - leadingConst q * x / Real.log x ^ (1 - exponentBeta q)) +
            (-((geCountSet (nextPrimePower q) x).card : ℝ)) := by rw [hcard_cast]; ring
    rw [hrew]
    have hneg : |-((geCountSet (nextPrimePower q) x).card : ℝ)| =
        ((geCountSet (nextPrimePower q) x).card : ℝ) := by
      rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    linarith [abs_add_le
      (((geCountSet q x).card : ℝ) - leadingConst q * x / Real.log x ^ (1 - exponentBeta q))
      (-((geCountSet (nextPrimePower q) x).card : ℝ))]
  have herr1 :
      C₁ * (x / Real.log x ^ (5 / 4 - exponentBeta q)) ≤
        C₁ * Real.log 2 ^ δ * (x / Real.log x ^ (1 - exponentBeta (nextPrimePower q))) := by
    have hcomp := mul_le_mul_of_nonneg_left (div_log_rpow_le_of_le hβ_le hx) hC₁_pos.le
    dsimp only [δ]; linarith
  have hge_next :
      ((geCountSet (nextPrimePower q) x).card : ℝ) ≤
        (leadingConst (nextPrimePower q) + C₂ * Real.log 2 ^ (-(1 / 4 : ℝ))) *
          (x / Real.log x ^ (1 - exponentBeta (nextPrimePower q))) := by
    have hb2 := (le_abs_self _).trans (hbound2 x hx)
    have hcomp2 := mul_le_mul_of_nonneg_left
      (div_log_rpow_le_of_le (a := 1 - exponentBeta (nextPrimePower q))
        (b := 5 / 4 - exponentBeta (nextPrimePower q)) (by linarith) hx) hC₂_pos.le
    rw [show (1 - exponentBeta (nextPrimePower q)) -
        (5 / 4 - exponentBeta (nextPrimePower q)) = -(1 / 4 : ℝ) by ring] at hcomp2
    have hmain2 :
        leadingConst (nextPrimePower q) * x /
            Real.log x ^ (1 - exponentBeta (nextPrimePower q)) =
          leadingConst (nextPrimePower q) *
            (x / Real.log x ^ (1 - exponentBeta (nextPrimePower q))) := by ring
    linarith
  have h1 := (hbound1 x hx).trans herr1
  have hfac :
      C₁ * Real.log 2 ^ δ * (x / Real.log x ^ (1 - exponentBeta (nextPrimePower q))) +
          (leadingConst (nextPrimePower q) + C₂ * Real.log 2 ^ (-(1 / 4 : ℝ))) *
            (x / Real.log x ^ (1 - exponentBeta (nextPrimePower q))) =
        C * (x / Real.log x ^ (1 - exponentBeta (nextPrimePower q))) := by
    simp only [C]; ring
  linarith

/-- **Theorem 1.3** restricted to the paper's range
$q \le (\log x)^{1/3}$ (with $x \ge 1$ so $\log x \ge 0$ and $(\log x)^{1/3}$ is the genuine
real cube root), together with $\beta_{q^+} < \beta_q$. -/
theorem theorem_main_of_le_log_cbrt {q : ℕ} (hq : IsPrimePow q) (hq3 : 3 ≤ q) :
    exponentBeta (nextPrimePower q) < exponentBeta q ∧
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x → (q : ℝ) ≤ Real.log x ^ (1 / 3 : ℝ) →
      |((excCountSet q x).card : ℝ) -
          leadingConst q * x / Real.log x ^ (1 - exponentBeta q)| ≤
        C * (x / Real.log x ^ (1 - exponentBeta (nextPrimePower q))) := by
  obtain ⟨hlt, C, hC_pos, hbound⟩ := theorem_main hq hq3
  refine ⟨hlt, C, hC_pos, fun x hx1 hqx ↦ hbound x ?_⟩
  have h3le : (3 : ℝ) ≤ Real.log x ^ (1 / 3 : ℝ) := le_trans (by exact_mod_cast hq3) hqx
  have hpow3 : (3 : ℝ) ^ (3 : ℝ) ≤ (Real.log x ^ (1 / 3 : ℝ)) ^ (3 : ℝ) :=
    Real.rpow_le_rpow (by norm_num) h3le (by norm_num)
  rw [← Real.rpow_mul (Real.log_nonneg hx1), show (1 / 3 : ℝ) * 3 = 1 by norm_num, Real.rpow_one,
    show (3 : ℝ) ^ (3 : ℝ) = 27 by norm_num] at hpow3
  have hexp : Real.exp 27 ≤ x := by
    rw [← Real.exp_log (by linarith : 0 < x)]; exact Real.exp_le_exp.mpr hpow3
  linarith [Real.add_one_le_exp (27 : ℝ)]

/-! ### 6. Companion $q = 2$ asymptotic and counterexample to Theorem 1.3 at $q = 2$ -/

/-- Partition of $\{1, \dots, \lfloor x \rfloor\}$ into $\mathcal{E}_2(x)$ and
$\mathcal{A}_3(x) = \{1 \le n \le \lfloor x \rfloor : S(n) \ne 2\}$. -/
theorem card_excCountSet_two_add_card_geCountSet_three (x : ℝ) :
    (excCountSet 2 x).card + (geCountSet 3 x).card = ⌊x⌋₊ := by
  rw [excCountSet_def, geCountSet_three_eq_ne_two]
  have hdisj :
      Disjoint ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ leastPrimaryFactor n = ((2 : ℕ) : ENat)))
        ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ leastPrimaryFactor n ≠ 2)) := by
    rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
  have hunion :
      (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ leastPrimaryFactor n = ((2 : ℕ) : ENat)) ∪
          (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ leastPrimaryFactor n ≠ 2) =
        Finset.Icc 1 ⌊x⌋₊ := by
    ext n; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun h ↦ (em (leastPrimaryFactor n = 2)).elim (fun heq ↦ Or.inl ⟨h, heq⟩)
        (fun hne ↦ Or.inr ⟨h, hne⟩)⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Nat.card_Icc, Nat.add_sub_cancel]

/-- Companion asymptotic at $q = 2$: almost all integers have $S(n) = 2$, namely
$$\#\mathcal{E}_2(x) = x + O\left(\frac{x}{(\log x)^{1/2}}\right)$$
for all $x \ge 2$. -/
theorem exists_abs_card_excCountSet_two_sub_x_le :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |((excCountSet 2 x).card : ℝ) - x| ≤ C * (x / Real.log x ^ (1 / 2 : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, hbound⟩ := exists_abs_card_geCountSet_sub_le (le_refl 3)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C : ℝ := 1 + leadingConst 3 + C₁ * Real.log 2 ^ (-(1 / 4 : ℝ))
  have hC_pos : 0 < C := by
    have h1 := leadingConst_pos 3
    have h2 := mul_pos hC₁_pos (Real.rpow_pos_of_pos hlog2_pos (-(1 / 4 : ℝ)))
    dsimp only [C]; linarith
  refine ⟨C, hC_pos, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hpart : ((excCountSet 2 x).card : ℝ) + ((geCountSet 3 x).card : ℝ) = (⌊x⌋₊ : ℝ) := by
    exact_mod_cast card_excCountSet_two_add_card_geCountSet_three x
  have hfloor : |(⌊x⌋₊ : ℝ) - x| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [Nat.floor_le hx_pos.le, Nat.lt_floor_add_one x]
  have hsqrt_le : Real.log x ^ (1 / 2 : ℝ) ≤ x := by
    by_cases h1 : Real.log x ≤ 1
    · calc Real.log x ^ (1 / 2 : ℝ) ≤ (1 : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hlogx_pos.le h1 (by norm_num)
        _ = 1 := Real.one_rpow _
        _ ≤ x := by linarith
    · calc Real.log x ^ (1 / 2 : ℝ) ≤ Real.log x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h1) (by norm_num)
        _ = Real.log x := Real.rpow_one _
        _ ≤ x := (Real.log_le_sub_one_of_pos hx_pos).trans (by linarith)
  have hone_le : 1 ≤ x / Real.log x ^ (1 / 2 : ℝ) :=
    (one_le_div (Real.rpow_pos_of_pos hlogx_pos _)).mpr hsqrt_le
  have hge3 :
      ((geCountSet 3 x).card : ℝ) ≤
        (leadingConst 3 + C₁ * Real.log 2 ^ (-(1 / 4 : ℝ))) * (x / Real.log x ^ (1 / 2 : ℝ)) := by
    have hb := (le_abs_self _).trans (hbound x hx)
    rw [exponentBeta_three, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show (5 / 4 : ℝ) - 1 / 2 = 3 / 4 by norm_num] at hb
    have hcomp := mul_le_mul_of_nonneg_left
      (div_log_rpow_le_of_le (a := 1 / 2) (b := 3 / 4) (by norm_num) hx) hC₁_pos.le
    rw [show (1 / 2 : ℝ) - 3 / 4 = -(1 / 4 : ℝ) by norm_num] at hcomp
    have hmain :
        leadingConst 3 * x / Real.log x ^ (1 / 2 : ℝ) =
          leadingConst 3 * (x / Real.log x ^ (1 / 2 : ℝ)) := by ring
    linarith
  have hsplit :
      ((excCountSet 2 x).card : ℝ) - x = ((⌊x⌋₊ : ℝ) - x) + (-((geCountSet 3 x).card : ℝ)) := by
    linarith
  have hneg : |-((geCountSet 3 x).card : ℝ)| = ((geCountSet 3 x).card : ℝ) := by
    rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
  have htri : |((excCountSet 2 x).card : ℝ) - x| ≤
      |(⌊x⌋₊ : ℝ) - x| + ((geCountSet 3 x).card : ℝ) := by
    rw [hsplit]; linarith [abs_add_le ((⌊x⌋₊ : ℝ) - x) (-((geCountSet 3 x).card : ℝ))]
  have hfac :
      x / Real.log x ^ (1 / 2 : ℝ) +
          (leadingConst 3 + C₁ * Real.log 2 ^ (-(1 / 4 : ℝ))) * (x / Real.log x ^ (1 / 2 : ℝ)) =
        C * (x / Real.log x ^ (1 / 2 : ℝ)) := by simp only [C]; ring
  linarith

private lemma modulusQ_two : modulusQ 2 = 1 := by
  rw [modulusQ_def, show Nat.primesBelow 2 = ∅ by decide, Finset.prod_empty]

private lemma residueCountB_two : residueCountB 2 = 1 := by
  rw [residueCountB_def, show Nat.primesBelow 2 = ∅ by decide, Finset.prod_empty]

/-- At $q = 2$, $\beta_2 = 1$ (since $Q_2 = 1$ and $B_2 = 1$). -/
@[simp]
theorem exponentBeta_two : exponentBeta 2 = 1 := by
  rw [exponentBeta_def, residueCountB_two, modulusQ_two]; simp

/-- At $q = 2$, $C_2 = \frac{3}{2} \ne 1$. -/
@[simp]
theorem leadingConst_two : leadingConst 2 = 3 / 2 := by
  classical
  have hQ2 : modulusQ 2 = 1 := modulusQ_two
  have htot2 : (modulusQ 2).totient = 1 := by rw [hQ2]; decide
  have hcardB2 : (allowedResidues 2).card = 1 := by
    rw [card_allowedResidues_eq, residueCountB_two]
  have hsub_ZMod : Subsingleton (ZMod (modulusQ 2)) := by rw [hQ2]; infer_instance
  have huniv_char : (Finset.univ : Finset (DirichletCharacter ℂ (modulusQ 2))) = {1} := by
    have hcard : (Finset.univ : Finset (DirichletCharacter ℂ (modulusQ 2))).card = 1 := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ (modulusQ 2), htot2]
    obtain ⟨χ, hχ⟩ := Finset.card_eq_one.mp hcard
    have h1 : (1 : DirichletCharacter ℂ (modulusQ 2)) ∈ ({χ} : Finset _) := by
      rw [← hχ]; exact Finset.mem_univ 1
    rw [Finset.mem_singleton] at h1; rwa [← h1] at hχ
  have hlog_zero :
      DirichletCharacter.residuePrimeCorrectionLog (modulusQ 2) (allowedResidues 2) 1 = 0 := by
    rw [DirichletCharacter.residuePrimeCorrectionLog_def]
    have hterm :
        ∀ p : Nat.Primes,
          DirichletCharacter.residuePrimeCorrectionLogTerm (modulusQ 2) (allowedResidues 2) 1 p =
            0 := fun p ↦ by
      rw [DirichletCharacter.residuePrimeCorrectionLogTerm_def]
      have hex :
          ∃ u ∈ allowedResidues 2, (u : ZMod (modulusQ 2)) = ((p : ℕ) : ZMod (modulusQ 2)) :=
        ⟨1, one_mem_allowedResidues 2, Subsingleton.elim _ _⟩
      have hunit : IsUnit ((p : ℕ) : ZMod (modulusQ 2)) := by
        rw [ZMod.isUnit_iff_coprime, hQ2]; exact Nat.coprime_one_right _
      have h1p : (1 : DirichletCharacter ℂ (modulusQ 2)) (p : ℕ) = 1 := MulChar.one_apply hunit
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hex h), huniv_char, Finset.sum_singleton,
        DirichletCharacter.residueCharSum_one, htot2, hcardB2, h1p]
      simp
    simp only [hterm, tsum_zero]
  have hcorr1 :
      DirichletCharacter.residuePrimeCorrection (modulusQ 2) (allowedResidues 2) 1 = 1 := by
    rw [DirichletCharacter.residuePrimeCorrection_def, hlog_zero, Complex.exp_zero]
  have hpow := residuePrimeCofactorOne_allowedResidues_pow_totient 2
  have hpf : (modulusQ 2).primeFactors = ∅ := by rw [hQ2, Nat.primeFactors_one]
  have herase : Finset.univ.erase (1 : DirichletCharacter ℂ (modulusQ 2)) = ∅ := by
    rw [huniv_char, Finset.erase_singleton]
  rw [htot2, pow_one, hcorr1, hpf, Finset.prod_empty, herase, Finset.prod_empty, mul_one,
    mul_one] at hpow
  have hG2 : DirichletCharacter.residuePrimeCofactorOne (modulusQ 2) (allowedResidues 2) = 1 := by
    simpa using congrArg Complex.re hpow
  rw [leadingConst_def, hG2, exponentBeta_two, Real.Gamma_one]; norm_num

/-- **Counterexample to Theorem 1.3 at $q = 2$**: extrapolating the formula of Theorem 1.3 to
$q = 2$ fails even on $x \ge 1$ with $2 \le (\log x)^{1/3}$, because $\beta_2 = 1$ and
$C_2 = \frac{3}{2}$ yield main term $\frac{3}{2} x$, whereas $\#\mathcal{E}_2(x) = x +
O(x / (\log x)^{1/2})$. -/
theorem not_theorem_main_at_two :
    ¬ ∃ C > 0, ∀ x : ℝ, 1 ≤ x → (2 : ℝ) ≤ Real.log x ^ (1 / 3 : ℝ) →
      |((excCountSet 2 x).card : ℝ) -
          leadingConst 2 * x / Real.log x ^ (1 - exponentBeta 2)| ≤
        C * (x / Real.log x ^ (1 - exponentBeta (nextPrimePower 2))) := by
  rintro ⟨C, hC_pos, hbound⟩
  obtain ⟨C₀, hC₀_pos, htwo⟩ := exists_abs_card_excCountSet_two_sub_x_le
  set t : ℝ := max 8 ((4 * (C + C₀)) ^ 2)
  have ht8 : 8 ≤ t := le_max_left _ _
  have ht_sq : (4 * (C + C₀)) ^ 2 ≤ t := le_max_right _ _
  have ht_pos : 0 < t := by linarith
  set x : ℝ := Real.exp t
  have hx_pos : 0 < x := Real.exp_pos t
  have hx2 : 2 ≤ x := by linarith [Real.add_one_le_exp t]
  have hlogx : Real.log x = t := Real.log_exp t
  have hcbrt : (2 : ℝ) ≤ Real.log x ^ (1 / 3 : ℝ) := by
    rw [hlogx]
    have h8eq : (2 : ℝ) = (8 : ℝ) ^ (1 / 3 : ℝ) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
    rw [h8eq]; exact Real.rpow_le_rpow (by norm_num) ht8 (by norm_num)
  have hb := hbound x (by linarith) hcbrt
  have h2 := htwo x hx2
  rw [leadingConst_two, exponentBeta_two, nextPrimePower_two, exponentBeta_three, hlogx,
    sub_self, Real.rpow_zero, div_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hb
  rw [hlogx] at h2
  have htri : (1 / 2 : ℝ) * x ≤ (C + C₀) * (x / t ^ (1 / 2 : ℝ)) := by
    have hhalf_eq :
        (1 / 2 : ℝ) * x =
          |(((excCountSet 2 x).card : ℝ) - x) -
            (((excCountSet 2 x).card : ℝ) - 3 / 2 * x)| := by
      rw [show (((excCountSet 2 x).card : ℝ) - x) -
            (((excCountSet 2 x).card : ℝ) - 3 / 2 * x) = (1 / 2 : ℝ) * x by ring,
        abs_of_pos (by positivity)]
    linarith [abs_sub (((excCountSet 2 x).card : ℝ) - x) (((excCountSet 2 x).card : ℝ) - 3 / 2 * x)]
  have htsqrt_pos : 0 < t ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht_pos _
  have htsqrt_le : t ^ (1 / 2 : ℝ) ≤ 2 * (C + C₀) := by
    have hmul := mul_le_mul_of_nonneg_right htri htsqrt_pos.le
    rw [mul_assoc (C + C₀), div_mul_cancel₀ _ htsqrt_pos.ne'] at hmul
    have h3 := le_of_mul_le_mul_right (show ((1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) * x ≤ (C + C₀) * x by
      linarith) hx_pos
    linarith
  have htsqrt_ge : 4 * (C + C₀) ≤ t ^ (1 / 2 : ℝ) := by
    have hsq_rpow : ((4 * (C + C₀)) ^ 2) ^ (1 / 2 : ℝ) = 4 * (C + C₀) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ 4 * (C + C₀))]; norm_num
    rw [← hsq_rpow]; exact Real.rpow_le_rpow (sq_nonneg _) ht_sq (by norm_num)
  linarith

end Papers.arxiv_2403_02548

end
