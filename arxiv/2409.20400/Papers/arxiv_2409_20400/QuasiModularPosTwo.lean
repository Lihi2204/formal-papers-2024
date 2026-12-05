module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, George E. Andrews,
   Roberto Tauraso, "Further study on MacMahon-type sums of divisors", arXiv:2409.20400v1,
   https://arxiv.org/abs/2409.20400, DOI: https://doi.org/10.1007/s40993-024-00611-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_20400.PosTwoUmbral
public import Papers.arxiv_2409_20400.QuasiModularNegTwo
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Basic

import PaperLib.NumberTheory.ModularForms.JacobiTheta.TripleProductExt
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Papers.arxiv_2409_20400.ChebyshevIdentities

/-!
# Quasimodular Structure at $a = 2$: Theorem 6.1 and Corollary 6.1

Formalization of the quotient bridge, differential-difference recurrence (Theorem 6.1), and
level-$2$ mixed-weight quasimodularity (Corollary 6.1) in Section 6.2 of
Amdeberhan–Andrews–Tauraso, *Further study on MacMahon-type sums of divisors*
(`arXiv:2409.20400v1`),
building on `PosTwoUmbral.lean` (Lemmas 6.1 and 6.2) and proved under standard Lean axioms.

## Main declarations

- `macMahonSeries_two_eq_div_gaussTriangularSeries`,
  `macMahonUpper_two_eq_div_gaussTriangularUpper`: self-contained Jacobi triple product proof of
  $U_t(2, q) = \frac{1}{4^t (2t)!} \frac{T_t(q)}{B(q)}$ on $\|q\| < 1$ and $\mathbb{H}$.
- `macMahonSeries_two_one_eq_lambertMoment`, `macMahonUpper_two_one_eq_E2`,
  `macMahonUpper_two_one_eq_E2_two_mul`: base-case Lambert and $E_2$ formulas
  $U_1(2, q) = \mathbf{S}_1(q) - 4\,\mathbf{S}_1(q^2) = -\frac{1}{8} - \frac{1}{24} E_2(\tau) +
  \frac{1}{6} E_2(2\tau)$.
- `macMahonUpper_two_recurrence`: Theorem 6.1,
  $U_t(2, q) = \frac{1}{t(2t - 1)}\bigl(D + U_1(2, q) - \binom{t}{2}\bigr) U_{t - 1}(2, q)$.
- `macMahonUpper_two_one_eq_correctedE2`, `macMahonUpper_two_one_mem_mixedQuasiModularSubmodule`,
  `macMahonUpper_two_mem_mixedQuasiModularSubmodule`: Corollary 6.1,
  $U_t(2, q) \in \widetilde{M}_{\le 2t}(\Gamma_0(2))$.
- `macMahonUpper_two_one_notMem_mixedQuasiModularSubmodule_top`,
  `macMahonUpper_two_one_notMem_range_evalE₂E₄E₆`, `macMahonUpper_two_one_ne_zero`: level-sharpness
  and non-vacuity witnesses showing $U_1(2, q) \notin \mathbb{C}[E_2, E_4, E_6]$.

## Source correspondence

- `main.tex`, Section 6.2 (lines 473–501):
  - Theorem 6.1 (lines 473–494): `macMahonSeries_two_eq_div_gaussTriangularSeries`,
    `macMahonUpper_two_eq_div_gaussTriangularUpper`, `macMahonSeries_two_one_eq_lambertMoment`,
    `macMahonUpper_two_one_eq_E2`, `macMahonUpper_two_one_eq_E2_two_mul`,
    `macMahonUpper_two_recurrence`.
  - Corollary 6.1 (`\label{quasi2}`, lines 497–501): `macMahonUpper_two_one_eq_correctedE2`,
    `macMahonUpper_two_one_mem_mixedQuasiModularSubmodule`,
    `macMahonUpper_two_mem_mixedQuasiModularSubmodule`,
    `macMahonUpper_two_one_notMem_mixedQuasiModularSubmodule_top`,
    `macMahonUpper_two_one_notMem_range_evalE₂E₄E₆`, `macMahonUpper_two_one_ne_zero`.

## Formalization Notes

None mathematically in Section 6.2 (in `main.tex` line 500, the proof of Corollary 6.1 writes
`Theorem~\ref{quasi2}`, a minor cross-reference typo for the unlabelled Theorem 6.1).
-/

public noncomputable section

open UpperHalfPlane hiding I
open Real Complex Filter Function Matrix.SpecialLinearGroup ModularGroup EisensteinSeries
  Derivative
open scoped ArithmeticFunction.sigma Manifold MatrixGroups ModularForm Polynomial Topology

namespace Papers.arxiv_2409_20400

open ModularForm

/-! ### 1. Quotient Bridge $U_t(2, q) = \frac{1}{4^t(2t)!}\frac{T_t(q)}{B(q)}$ and Theorem 6.1 -/

section BridgeAndTheoremOne

private lemma summable_exp_mul_triangular {M r : ℝ} (hM : 0 ≤ M) (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable (fun n : ℕ ↦ M ^ n * r ^ (n * (n + 1) / 2)) := by
  have htend : Tendsto (fun k : ℕ ↦ (M + 1) * r ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).const_mul (M + 1)
  obtain ⟨K, hK⟩ := (htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_norm_bounded_eventually hgeom ?_
  filter_upwards [Nat.cofinite_eq_atTop ▸ Filter.eventually_ge_atTop (2 * K)] with n hn
  rw [Real.norm_of_nonneg (by positivity)]
  have hexp : K * n ≤ n * (n + 1) / 2 := by
    have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
    nlinarith
  have hbase : M * r ^ K ≤ 1 / 2 := by
    have h1 : M * r ^ K ≤ (M + 1) * r ^ K := by nlinarith [pow_nonneg hr0 K]
    exact h1.trans hK.le
  calc M ^ n * r ^ (n * (n + 1) / 2)
      ≤ M ^ n * r ^ (K * n) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr.le hexp) (pow_nonneg hM n)
    _ = (M * r ^ K) ^ n := by rw [pow_mul, ← mul_pow]
    _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hbase n

private lemma exists_laurent_param_of_norm_lt_one {x : ℂ} (hx : ‖x‖ < 1) :
    ∃ ζ : ℂ, ζ ≠ 0 ∧ ζ + ζ⁻¹ ≠ 0 ∧ (ζ + ζ⁻¹) ^ 2 = x + 4 := by
  have hx4 : x + 4 ≠ 0 := by
    intro h0
    have hx_eq : x = -4 := eq_neg_of_add_eq_zero_left h0
    rw [hx_eq, norm_neg, Complex.norm_ofNat] at hx
    norm_num at hx
  set w : ℂ := cexp (Complex.log (x + 4) / 2)
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hw2 : w ^ 2 = x + 4 := by
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hx4]
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = x := by
    rcases eq_or_ne x 0 with rfl | hx0
    · exact ⟨0, by norm_num⟩
    · refine ⟨cexp (Complex.log x / 2), ?_⟩
      rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hx0]
  set ζ : ℂ := (w + s) / 2
  have hprod : ζ * ((w - s) / 2) = 1 := by
    calc ζ * ((w - s) / 2) = (w ^ 2 - s ^ 2) / 4 := by dsimp [ζ]; ring
      _ = ((x + 4) - x) / 4 := by rw [hw2, hs]
      _ = 1 := by ring
  have hζ0 : ζ ≠ 0 := left_ne_zero_of_mul_eq_one hprod
  have hζinv : ζ⁻¹ = (w - s) / 2 := inv_eq_of_mul_eq_one_right hprod
  have hsum : ζ + ζ⁻¹ = w := by rw [hζinv]; dsimp [ζ]; ring
  exact ⟨ζ, hζ0, hsum.symm ▸ hw0, hsum.symm ▸ hw2⟩

private lemma eval_modifiedChebyshev_add_four_div_four (n : ℕ) (x : ℂ) :
    (modifiedChebyshev ℂ n).eval ((x + 4) / 4) =
      ∑ t ∈ Finset.range (n + 1), ((n + t).choose (2 * t) : ℂ) * x ^ t := by
  let L : ℚ[X] := (Polynomial.X + 4) * Polynomial.C (1 / 4 : ℚ)
  let P : ℚ[X] := (modifiedChebyshev ℚ n).comp L
  have hdegL : L.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 : (Polynomial.X + 4 : ℚ[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (by simp)
    have h2 : (Polynomial.C (1 / 4 : ℚ)).natDegree = 0 := Polynomial.natDegree_C _
    omega
  have hdegP : P.natDegree < n + 1 := by
    have := Polynomial.natDegree_comp_le (p := modifiedChebyshev ℚ n) (q := L)
    have hmc := natDegree_modifiedChebyshev_le ℚ n
    nlinarith
  have hsumP := Polynomial.as_sum_range' P (n + 1) hdegP
  have hmap := congrArg (fun p : ℚ[X] ↦ (p.map (Rat.castHom ℂ)).eval x) hsumP
  have hlhs : (P.map (Rat.castHom ℂ)).eval x = (modifiedChebyshev ℂ n).eval ((x + 4) / 4) := by
    simp only [P, L, Polynomial.map_comp, map_modifiedChebyshev, Polynomial.map_mul,
      Polynomial.map_add, Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_C,
      Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_C, map_div₀, map_one, map_ofNat]
    ring_nf
  rw [hlhs, Polynomial.map_sum, Polynomial.eval_finsetSum] at hmap
  rw [hmap]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Polynomial.map_monomial, Polynomial.eval_monomial, coeff_modifiedChebyshev_add_four_div_four]
  simp

private lemma hasSum_triangular_choose_mul_pow {q x : ℂ} (hq : ‖q‖ < 1) (hx : ‖x‖ < 1) :
    HasSum (fun t : ℕ ↦
        (∑' n : ℕ, ((n + t).choose (2 * t) : ℂ) * q ^ (n * (n + 1) / 2)) * x ^ t)
      (gaussTriangularSeries q * ∏' m : ℕ, (1 + x * macMahonTerm 2 q (m + 1))) := by
  obtain ⟨ζ, hζ0, hζsum, hζsq⟩ := exists_laurent_param_of_norm_lt_one hx
  set z : ℂ := ζ ^ 2
  have hz0 : z ≠ 0 := pow_ne_zero 2 hζ0
  have hq2 : ‖q ^ 2‖ < 1 := TauCeti.norm_pow_lt_one hq two_ne_zero
  have hmG : Multipliable (fun m : ℕ ↦ (1 + q ^ (m + 1)) * (1 - q ^ (2 * (m + 1)))) :=
    (TauCeti.multipliable_one_add_pow hq).mul
      ((TauCeti.multipliable_one_sub_pow_mul hq2 1).congr fun _ ↦ by ring)
  have hmU : Multipliable (fun m : ℕ ↦ 1 + x * macMahonTerm 2 q (m + 1)) :=
    multipliable_one_add_mul_macMahonTerm 2 x hq
  have hm1 : Multipliable (fun m : ℕ ↦ 1 - q ^ (m + 1)) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq 1
  have hm2 : Multipliable (fun m : ℕ ↦ 1 + q ^ (m + 1) * z⁻¹) :=
    (TauCeti.multipliable_one_sub_pow_mul hq (-z⁻¹)).congr fun _ ↦ by ring
  have hm3 : Multipliable (fun m : ℕ ↦ 1 + q ^ (m + 1) * z) :=
    (TauCeti.multipliable_one_sub_pow_mul hq (-z)).congr fun _ ↦ by ring
  set P1 : ℂ := ∏' m : ℕ, (1 - q ^ (m + 1))
  set P2 : ℂ := ∏' m : ℕ, (1 + q ^ (m + 1) * z⁻¹)
  set P3 : ℂ := ∏' m : ℕ, (1 + q ^ (m + 1) * z)
  have hprod_eq : gaussTriangularSeries q * ∏' m : ℕ, (1 + x * macMahonTerm 2 q (m + 1)) =
      P1 * P2 * P3 := by
    rw [gaussTriangularSeries_def, ← Complex.tprod_gauss_triangular hq, ← hmG.tprod_mul hmU]
    dsimp only [P1, P2, P3]
    rw [← hm1.tprod_mul hm2, ← (hm1.mul hm2).tprod_mul hm3]
    refine tprod_congr fun m ↦ ?_
    have h1q : 1 + q ^ (m + 1) ≠ 0 := by
      intro h0
      have hqm : ‖q ^ (m + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)
      have hneg : q ^ (m + 1) = -1 := by linear_combination h0
      rw [hneg, norm_neg, norm_one] at hqm; exact lt_irrefl 1 hqm
    have hx_eq : x = z + z⁻¹ - 2 := by
      have h1 : z + z⁻¹ = (ζ + ζ⁻¹) ^ 2 - 2 := by
        dsimp [z]; field_simp [hζ0]; ring
      linear_combination hζsq.symm - h1
    rw [macMahonTerm_def, show 1 + 2 * q ^ (m + 1) + q ^ (2 * (m + 1)) =
      (1 + q ^ (m + 1)) ^ 2 by rw [mul_comm 2 (m + 1), pow_mul]; ring,
      show 1 - q ^ (2 * (m + 1)) = (1 - q ^ (m + 1)) * (1 + q ^ (m + 1)) by
        rw [mul_comm 2 (m + 1), pow_mul]; ring, hx_eq]
    field_simp [h1q, hz0]
    ring
  have hjtp :=
    (Complex.hasSum_triangular_jacobi_triple_product hq hz0).nat_add_neg_add_one.mul_left ζ
  have hcheb : HasSum (fun n : ℕ ↦ (modifiedChebyshev ℂ n).eval ((x + 4) / 4) *
        q ^ (n * (n + 1) / 2))
      (gaussTriangularSeries q * ∏' m : ℕ, (1 + x * macMahonTerm 2 q (m + 1))) := by
    have hcoeff : ζ * ((1 + z⁻¹) * P1 * P2 * P3) =
        (ζ + ζ⁻¹) * (gaussTriangularSeries q * ∏' m : ℕ, (1 + x * macMahonTerm 2 q (m + 1))) := by
      rw [hprod_eq]
      have hζz : ζ * (1 + z⁻¹) = ζ + ζ⁻¹ := by dsimp [z]; field_simp [hζ0]
      calc ζ * ((1 + z⁻¹) * P1 * P2 * P3) = (ζ * (1 + z⁻¹)) * (P1 * P2 * P3) := by ring
        _ = (ζ + ζ⁻¹) * (P1 * P2 * P3) := by rw [hζz]
    change HasSum _ (ζ * ((1 + z⁻¹) * P1 * P2 * P3)) at hjtp
    rw [hcoeff] at hjtp
    refine (hasSum_mul_left_iff hζsum).mp (hjtp.congr_fun fun n ↦ ?_)
    have hpos : (((n : ℤ) * ((n : ℤ) + 1)).toNat / 2) = n * (n + 1) / 2 := by norm_cast
    have hneg : ((-((n : ℤ) + 1) * (-((n : ℤ) + 1) + 1)).toNat / 2) = n * (n + 1) / 2 := by
      have : -((n : ℤ) + 1) * (-((n : ℤ) + 1) + 1) = (n : ℤ) * ((n : ℤ) + 1) := by ring
      rw [this, hpos]
    have hneg_exp : -((n : ℤ) + 1) = -(((n + 1 : ℕ) : ℤ)) := by push_cast; ring
    rw [hpos, hneg, hneg_exp, zpow_natCast, zpow_neg, zpow_natCast]
    have hpow1 : ζ * z ^ n = ζ ^ (2 * n + 1) := by dsimp [z]; rw [← pow_mul]; ring
    have hpow2 : ζ * (z ^ (n + 1))⁻¹ = (ζ⁻¹) ^ (2 * n + 1) := by
      dsimp [z]; rw [← pow_mul, inv_pow, show 2 * (n + 1) = (2 * n + 1) + 1 by ring, pow_succ]
      field_simp [hζ0]
    have hval := add_inv_mul_modifiedChebyshev_eval_sq_div_four hζ0 n
    rw [hζsq] at hval
    symm
    calc ζ * (q ^ (n * (n + 1) / 2) * z ^ n + q ^ (n * (n + 1) / 2) * (z ^ (n + 1))⁻¹)
        = (ζ * z ^ n + ζ * (z ^ (n + 1))⁻¹) * q ^ (n * (n + 1) / 2) := by ring
      _ = (ζ ^ (2 * n + 1) + (ζ⁻¹) ^ (2 * n + 1)) * q ^ (n * (n + 1) / 2) := by rw [hpow1, hpow2]
      _ = (ζ + ζ⁻¹) * ((modifiedChebyshev ℂ n).eval ((x + 4) / 4) * q ^ (n * (n + 1) / 2)) := by
            rw [← hval]; ring
  let F : ℕ → ℕ → ℂ := fun n t ↦ ((n + t).choose (2 * t) : ℂ) * q ^ (n * (n + 1) / 2) * x ^ t
  have hF_zero (n t : ℕ) (ht : n < t) : F n t = 0 := by
    simp [F, Nat.choose_eq_zero_of_lt (by omega : n + t < 2 * t)]
  have hF_row (n : ℕ) : Summable (fun t : ℕ ↦ ‖F n t‖) :=
    summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun t ht ↦ by
      rw [hF_zero n t (by rw [Finset.mem_range] at ht; omega), norm_zero]
  have hF_maj : Summable (fun n : ℕ ↦ ∑' t : ℕ, ‖F n t‖) := by
    refine (summable_exp_mul_triangular (M := 8) (by norm_num) (norm_nonneg q) hq).of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun t ht ↦ by
      rw [hF_zero n t (by rw [Finset.mem_range] at ht; omega), norm_zero]]
    have hle : ∑ t ∈ Finset.range (n + 1), ‖F n t‖ ≤
        ∑ t ∈ Finset.range (n + 1), (4 : ℝ) ^ n * ‖q‖ ^ (n * (n + 1) / 2) := by
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have htn : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hch : ((n + t).choose (2 * t) : ℝ) ≤ (4 : ℝ) ^ n := by
        have h1 : (n + t).choose (2 * t) ≤ 2 ^ (n + t) :=
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_range.mpr (by omega : 2 * t < n + t + 1))).trans_eq
            (Nat.sum_range_choose (n + t))
        have h2 : 2 ^ (n + t) ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h3 : (2 ^ (2 * n) : ℕ) = 4 ^ n := by rw [pow_mul]; norm_num
        exact_mod_cast h1.trans (h2.trans_eq h3)
      have hxpow : ‖x‖ ^ t ≤ 1 := pow_le_one₀ (norm_nonneg x) hx.le
      simp only [F, norm_mul, Complex.norm_natCast, norm_pow]
      calc ((n + t).choose (2 * t) : ℝ) * ‖q‖ ^ (n * (n + 1) / 2) * ‖x‖ ^ t
          ≤ ((n + t).choose (2 * t) : ℝ) * ‖q‖ ^ (n * (n + 1) / 2) * 1 := by gcongr
        _ ≤ (4 : ℝ) ^ n * ‖q‖ ^ (n * (n + 1) / 2) := by rw [mul_one]; gcongr
    refine hle.trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
    gcongr
    have h2n : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))
    calc ((n + 1 : ℕ) : ℝ) * (4 : ℝ) ^ n ≤ (2 : ℝ) ^ n * (4 : ℝ) ^ n := by gcongr
      _ = (8 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  let uNN : (Σ _ : ℕ, ℕ) → NNReal := fun p ↦ ⟨‖F p.1 p.2‖, norm_nonneg _⟩
  have huNN : Summable uNN := NNReal.summable_sigma.mpr
    ⟨fun n ↦ NNReal.summable_coe.mp (hF_row n), NNReal.summable_coe.mp <|
      hF_maj.congr fun n ↦ (NNReal.coe_tsum (f := fun t ↦ uNN ⟨n, t⟩)).symm⟩
  have hp_norm : Summable (fun p : ℕ × ℕ ↦ ‖Function.uncurry F p‖) :=
    ((Equiv.sigmaEquivProd ℕ ℕ).summable_iff (f := fun p ↦ ‖Function.uncurry F p‖)).mp
      (NNReal.summable_coe.mpr huNN)
  have hp : Summable (Function.uncurry F) := hp_norm.of_norm
  have hcol : HasSum (fun t : ℕ ↦ ∑' n : ℕ, F n t) (∑' n : ℕ, ∑' t : ℕ, F n t) :=
    hp.tsum_comm ▸ hp.prod_symm.prod.hasSum
  have hrhs : (∑' n : ℕ, ∑' t : ℕ, F n t) =
      gaussTriangularSeries q * ∏' m : ℕ, (1 + x * macMahonTerm 2 q (m + 1)) := by
    rw [← hcheb.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun t ht ↦
      hF_zero n t (by rw [Finset.mem_range] at ht; omega),
      eval_modifiedChebyshev_add_four_div_four, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ ↦ by dsimp [F]; ring
  rw [hrhs] at hcol
  exact hcol.congr_fun fun t ↦ tsum_mul_right.symm

/-- **Bridge identity** on the open unit disk $\|q\| < 1$:
$U_t(2, q) = \frac{1}{4^t (2t)!} \frac{T_t(q)}{B(q)}$. -/
theorem macMahonSeries_two_eq_div_gaussTriangularSeries (t : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    macMahonSeries 2 t q =
      (1 / ((4 : ℂ) ^ t * ((2 * t).factorial : ℂ))) *
        (posTwoFactorialSeries t q / gaussTriangularSeries q) := by
  have h1 : ∀ {x : ℂ}, ‖x‖ < 1 →
      HasSum (fun k : ℕ ↦ (gaussTriangularSeries q * macMahonSeries 2 k q) * x ^ k)
        (gaussTriangularSeries q * ∏' m : ℕ, (1 + x * macMahonTerm 2 q (m + 1))) := fun {x} _ ↦
    ((hasSum_macMahonSeries_mul_pow 2 x hq).mul_left (gaussTriangularSeries q)).congr_fun
      fun k ↦ by ring
  have hcoeff := eq_of_hasSum_pow_unitDisk h1
    (fun {x} hx ↦ hasSum_triangular_choose_mul_pow hq hx) t
  have hT : posTwoFactorialSeries t q = (4 : ℂ) ^ t * ((2 * t).factorial : ℂ) *
      ∑' n : ℕ, ((n + t).choose (2 * t) : ℂ) * q ^ (n * (n + 1) / 2) := by
    rw [posTwoFactorialSeries_def, mul_assoc]
    congr 1
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]
  have hB : gaussTriangularSeries q ≠ 0 := gaussTriangularSeries_ne_zero hq
  have h4 : (4 : ℂ) ^ t ≠ 0 := pow_ne_zero t (by norm_num)
  have hfac : ((2 * t).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hT, ← hcoeff]
  field_simp [hB, h4, hfac]

/-- **Bridge identity** on the upper half-plane $\mathbb{H}$:
$U_t(2, q(\tau)) = \frac{1}{4^t (2t)!} \frac{T_t(\tau)}{B(\tau)}$. -/
theorem macMahonUpper_two_eq_div_gaussTriangularUpper (t : ℕ) (τ : ℍ) :
    macMahonUpper 2 t τ =
      (1 / ((4 : ℂ) ^ t * ((2 * t).factorial : ℂ))) *
        (posTwoFactorialUpper t τ / gaussTriangularUpper τ) := by
  have hq : Function.Periodic.qParam 1 (τ : ℂ) = cexp (2 * π * I * (τ : ℂ)) := by
    simp [Function.Periodic.qParam]
  rw [macMahonUpper_apply, hq, posTwoFactorialUpper_apply, gaussTriangularUpper_apply]
  exact macMahonSeries_two_eq_div_gaussTriangularSeries t
    (UpperHalfPlane.norm_exp_two_pi_I_lt_one τ)

/-- Base $t = 1$ Lambert representation on $\|q\| < 1$:
$U_1(2, q) = \mathbf{S}_1(q) - 4\,\mathbf{S}_1(q^2)$. -/
theorem macMahonSeries_two_one_eq_lambertMoment {q : ℂ} (hq : ‖q‖ < 1) :
    macMahonSeries 2 1 q = lambertMoment 1 q - 4 * lambertMoment 1 (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := TauCeti.norm_pow_lt_one hq two_ne_zero
  rw [← macMahonSeries_neg_two_one_eq_lambertMoment hq,
    ← macMahonSeries_neg_two_one_eq_lambertMoment hq2, macMahonSeries_one, macMahonSeries_one,
    macMahonSeries_one, ← tsum_mul_left,
    ← (summable_macMahonTerm (-2) hq).tsum_sub ((summable_macMahonTerm (-2) hq2).mul_left 4)]
  refine tsum_congr fun m ↦ ?_
  set w : ℂ := q ^ (m + 1)
  have hw : ‖w‖ < 1 := by
    dsimp [w]; rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)
  have h1m : 1 - w ≠ 0 := fun h ↦ by
    have : w = 1 := by linear_combination -h
    rw [this, norm_one] at hw; exact lt_irrefl 1 hw
  have h1p : 1 + w ≠ 0 := fun h ↦ by
    have : w = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hw; exact lt_irrefl 1 hw
  rw [macMahonTerm_def, macMahonTerm_def, macMahonTerm_def,
    show (q ^ 2) ^ (m + 1) = w ^ 2 by dsimp [w]; rw [← pow_mul, mul_comm 2, pow_mul],
    show (q ^ 2) ^ (2 * (m + 1)) = w ^ 4 by dsimp [w]; rw [← pow_mul, ← pow_mul]; ring_nf,
    show q ^ (2 * (m + 1)) = w ^ 2 by dsimp [w]; rw [mul_comm 2, pow_mul]]
  have hd1 : 1 + (2 : ℂ) * w + w ^ 2 = (1 + w) ^ 2 := by ring
  have hd2 : 1 + (-2 : ℂ) * w + w ^ 2 = (1 - w) ^ 2 := by ring
  have hd3 : 1 + (-2 : ℂ) * w ^ 2 + w ^ 4 = (1 - w) ^ 2 * (1 + w) ^ 2 := by ring
  rw [hd1, hd2, hd3]
  field_simp [h1m, h1p]; ring

/-- Base $t = 1$ Eisenstein representation on $\mathbb{H}$ (using `TauCeti.scaleGL 2`):
$U_1(2, q(\tau)) = -\frac{1}{8} - \frac{1}{24} E_2(\tau) + \frac{1}{6} E_2(2\tau)$. -/
theorem macMahonUpper_two_one_eq_E2 (τ : ℍ) :
    macMahonUpper 2 1 τ =
      -1 / 8 - (1 / 24 : ℂ) * EisensteinSeries.E2 τ +
        (1 / 6 : ℂ) * EisensteinSeries.E2 (TauCeti.scaleGL 2 • τ) := by
  have hq2 : Function.Periodic.qParam 1 ↑(TauCeti.scaleGL 2 • τ) =
      Function.Periodic.qParam 1 (τ : ℂ) ^ 2 := by
    rw [TauCeti.coe_scaleGL_smul]
    simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [macMahonUpper_apply,
    macMahonSeries_two_one_eq_lambertMoment (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos),
    ← hq2, ← lambertMomentUpper_apply,
    ← lambertMomentUpper_apply, lambertMomentUpper_one_eq_sub_E2_div τ,
    lambertMomentUpper_one_eq_sub_E2_div (TauCeti.scaleGL 2 • τ)]
  ring

/-- Base $t = 1$ Eisenstein representation on $\mathbb{H}$ with doubled argument $2\tau$. -/
theorem macMahonUpper_two_one_eq_E2_two_mul (τ : ℍ) :
    macMahonUpper 2 1 τ =
      -1 / 8 - (1 / 24 : ℂ) * EisensteinSeries.E2 τ +
        (1 / 6 : ℂ) * EisensteinSeries.E2 ⟨2 * (τ : ℂ), by simp [τ.im_pos]⟩ := by
  have h2τ : TauCeti.scaleGL 2 • τ = (⟨2 * (τ : ℂ), by simp [τ.im_pos]⟩ : ℍ) :=
    UpperHalfPlane.ext (by simp [TauCeti.coe_scaleGL_smul])
  rw [← h2τ]; exact macMahonUpper_two_one_eq_E2 τ

private lemma normalizedDerivOfComplex_div_apply {F G : ℍ → ℂ} (hF : MDiff F) (hG : MDiff G)
    {τ : ℍ} (hGτ : G τ ≠ 0) :
    D (F / G) τ = (D F τ * G τ - F τ * D G τ) / (G τ) ^ 2 := by
  have hF' : DifferentiableAt ℂ (F ∘ ofComplex) (τ : ℂ) := mdifferentiableAt_iff.mp (hF τ)
  have hG' : DifferentiableAt ℂ (G ∘ ofComplex) (τ : ℂ) := mdifferentiableAt_iff.mp (hG τ)
  have hG0 : (G ∘ ofComplex) (τ : ℂ) ≠ 0 := by simpa [ofComplex_apply] using hGτ
  have hcomp : ((F / G) ∘ ofComplex) = (F ∘ ofComplex) / (G ∘ ofComplex) := rfl
  rw [Derivative.normalizedDerivOfComplex, hcomp, deriv_div hF' hG' hG0]
  simp only [Function.comp_apply, ofComplex_apply, Derivative.normalizedDerivOfComplex]
  ring

/-- **Theorem 6.1** (`main.tex` lines 473–494): differential-difference recurrence for $U_t(2, q)$
on $\mathbb{H}$ for every $t \ge 1$:
$$U_t(2, q) = \frac{1}{t(2t - 1)}\left(D + U_1(2, q) - \binom{t}{2}\right) U_{t - 1}(2, q).$$ -/
theorem macMahonUpper_two_recurrence {t : ℕ} (ht : 1 ≤ t) (τ : ℍ) :
    macMahonUpper 2 t τ =
      (1 / ((t : ℂ) * (2 * (t : ℂ) - 1))) *
        (D (macMahonUpper 2 (t - 1)) τ +
          (macMahonUpper 2 1 τ - (t.choose 2 : ℂ)) * macMahonUpper 2 (t - 1) τ) := by
  set α : ℕ → ℂ := fun k ↦ 1 / ((4 : ℂ) ^ k * ((2 * k).factorial : ℂ))
  have hU_fun (k : ℕ) : macMahonUpper 2 k = α k • (posTwoFactorialUpper k / gaussTriangularUpper) :=
    funext fun u ↦ macMahonUpper_two_eq_div_gaussTriangularUpper k u
  have hdiv_mdiff : MDiff (posTwoFactorialUpper (t - 1) / gaussTriangularUpper) := fun u ↦
    (mdifferentiable_posTwoFactorialUpper (t - 1) u).div (mdifferentiable_gaussTriangularUpper u)
      (gaussTriangularUpper_ne_zero u)
  have hDU : D (macMahonUpper 2 (t - 1)) τ =
      α (t - 1) * (D (posTwoFactorialUpper (t - 1)) τ / gaussTriangularUpper τ -
        posTwoFactorialUpper (t - 1) τ / (gaussTriangularUpper τ) ^ 2 *
          (posTwoFactorialUpper 1 τ / 8)) := by
    rw [hU_fun (t - 1), normalizedDerivOfComplex_smul _ _ hdiv_mdiff]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [normalizedDerivOfComplex_div_apply (mdifferentiable_posTwoFactorialUpper (t - 1))
      mdifferentiable_gaussTriangularUpper (gaussTriangularUpper_ne_zero τ)]
    have hDB : D gaussTriangularUpper τ = posTwoFactorialUpper 1 τ / 8 := by
      rw [posTwoFactorialUpper_one_eq_eight_mul_deriv_gaussTriangularUpper τ]; ring
    rw [hDB]
    have hB : gaussTriangularUpper τ ≠ 0 := gaussTriangularUpper_ne_zero τ
    field_simp [hB]
  have hU1 : macMahonUpper 2 1 τ = posTwoFactorialUpper 1 τ / (8 * gaussTriangularUpper τ) := by
    rw [macMahonUpper_two_eq_div_gaussTriangularUpper 1 τ]; norm_num; ring
  have hch : (t.choose 2 : ℂ) = (t : ℂ) * ((t : ℂ) - 1) / 2 := by
    have hnat : 2 * t.choose 2 = t * (t - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self t).two_dvd
    have hC : (2 : ℂ) * (t.choose 2 : ℂ) = (t : ℂ) * ((t : ℂ) - 1) := by
      have h1 : ((2 * t.choose 2 : ℕ) : ℂ) = ((t * (t - 1) : ℕ) : ℂ) := by exact_mod_cast hnat
      simpa [Nat.cast_sub ht] using h1
    linear_combination hC / 2
  have hα_rel : (t : ℂ) * (2 * (t : ℂ) - 1) * α t = α (t - 1) / 8 := by
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have hfac : ((2 * (s + 1)).factorial : ℂ) =
        (2 * ((s + 1 : ℕ) : ℂ)) * (2 * ((s + 1 : ℕ) : ℂ) - 1) * ((2 * s).factorial : ℂ) := by
      have hnat : (2 * (s + 1)).factorial = (2 * s + 2) * (2 * s + 1) * (2 * s).factorial := by
        rw [show 2 * (s + 1) = (2 * s + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
        ring
      have hC : ((2 * (s + 1)).factorial : ℂ) =
          ((2 * s + 2 : ℕ) : ℂ) * ((2 * s + 1 : ℕ) : ℂ) * ((2 * s).factorial : ℂ) := by
        exact_mod_cast hnat
      rw [hC]; push_cast; ring
    have hf0 : ((2 * s).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h40 : (4 : ℂ) ^ s ≠ 0 := pow_ne_zero s (by norm_num)
    have hden : (4 : ℂ) ^ (s + 1) * ((2 * (s + 1)).factorial : ℂ) =
        8 * ((s + 1 : ℕ) : ℂ) * (2 * ((s + 1 : ℕ) : ℂ) - 1) *
          ((4 : ℂ) ^ s * ((2 * s).factorial : ℂ)) := by
      rw [pow_succ', hfac]; ring
    have hden_ne : (4 : ℂ) ^ (s + 1) * ((2 * (s + 1)).factorial : ℂ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    dsimp [α]
    rw [mul_one_div, div_div, div_eq_div_iff hden_ne
      (mul_ne_zero (mul_ne_zero h40 hf0) (by norm_num)), hden]
    ring
  have hB : gaussTriangularUpper τ ≠ 0 := gaussTriangularUpper_ne_zero τ
  have ht0 : (t : ℂ) * (2 * (t : ℂ) - 1) ≠ 0 := by
    have h1 : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : 2 * (t : ℂ) - 1 ≠ 0 := by
      have : 2 * (t : ℂ) - 1 = ((2 * t - 1 : ℕ) : ℂ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero h1 h2
  have hUt : macMahonUpper 2 t τ = α t * (posTwoFactorialUpper t τ / gaussTriangularUpper τ) :=
    macMahonUpper_two_eq_div_gaussTriangularUpper t τ
  have hUt1 : macMahonUpper 2 (t - 1) τ =
      α (t - 1) * (posTwoFactorialUpper (t - 1) τ / gaussTriangularUpper τ) :=
    macMahonUpper_two_eq_div_gaussTriangularUpper (t - 1) τ
  rw [hUt, hUt1, hDU, hU1, hch, posTwoFactorialUpper_eq_eight_deriv_sub ht τ]
  have hα_eq : α t = α (t - 1) / (8 * ((t : ℂ) * (2 * (t : ℂ) - 1))) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) ht0)]
    linear_combination 8 * hα_rel
  rw [hα_eq]
  field_simp [hB, ht0]; ring

end BridgeAndTheoremOne

/-! ### 2. Corollary 6.1 and Level-Sharpness Non-Vacuity -/

section CorollaryAndSharpness

/-- Level-$2$ decomposition of $U_1(2, q(\tau))$ in terms of $1$, $E_2$, and the weight-$2$
modular form `TauCeti.EisensteinSeries.correctedE2 2` on $\Gamma_0(2)$:
$U_1(2, q) = -\frac{1}{8} + \frac{1}{24} E_2 - \frac{1}{12}(E_2(\tau) - 2 E_2(2\tau))$. -/
theorem macMahonUpper_two_one_eq_correctedE2 :
    macMahonUpper 2 1 =
      -(1 / 8 : ℂ) • (1 : ℍ → ℂ) + (1 / 24 : ℂ) • EisensteinSeries.E2 -
        (1 / 12 : ℂ) • ⇑(TauCeti.EisensteinSeries.correctedE2 2) := by
  ext τ
  rw [macMahonUpper_two_one_eq_E2 τ]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
    TauCeti.EisensteinSeries.correctedE2_apply]
  push_cast; ring

/-- Base case $t = 1$ of Corollary 6.1:
$U_1(2, q) \in \widetilde{M}_{\le 2}(\Gamma_0(2))$. -/
theorem macMahonUpper_two_one_mem_mixedQuasiModularSubmodule :
    macMahonUpper 2 1 ∈ mixedQuasiModularSubmodule (CongruenceSubgroup.Gamma0 2) 2 := by
  rw [macMahonUpper_two_one_eq_correctedE2]
  have h1 : (1 : ℍ → ℂ) ∈ mixedQuasiModularSubmodule (CongruenceSubgroup.Gamma0 2) 2 :=
    one_mem_mixedQuasiModularSubmodule _ 2
  have hE2 : EisensteinSeries.E2 ∈ mixedQuasiModularSubmodule (CongruenceSubgroup.Gamma0 2) 2 :=
    mem_mixedQuasiModularSubmodule_of_mem_quasiModularSubmodule le_rfl
      (E2_mem_quasiModularSubmodule _)
  have hC2 : (⇑(TauCeti.EisensteinSeries.correctedE2 2) : ℍ → ℂ) ∈
      mixedQuasiModularSubmodule (CongruenceSubgroup.Gamma0 2) 2 :=
    mem_mixedQuasiModularSubmodule_of_mem_quasiModularSubmodule le_rfl (p := 0)
      (mem_quasiModularSubmodule_zero_iff.mpr ⟨TauCeti.EisensteinSeries.correctedE2 2, rfl⟩)
  exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ h1)
    (Submodule.smul_mem _ _ hE2)) (Submodule.smul_mem _ _ hC2)

/-- **Corollary 6.1 (`\label{quasi2}`, `main.tex` lines 497–501)**: for every $t \in \mathbb{N}$,
$U_t(2, q(\tau)) \in \widetilde{M}_{\le 2t}(\Gamma_0(2))$. -/
theorem macMahonUpper_two_mem_mixedQuasiModularSubmodule (t : ℕ) :
    macMahonUpper 2 t ∈ mixedQuasiModularSubmodule (CongruenceSubgroup.Gamma0 2) (2 * t) := by
  induction t with
  | zero =>
    rw [macMahonUpper_zero, mul_zero]
    exact const_mem_mixedQuasiModularSubmodule _ 0 1
  | succ t ih =>
    have hfun : macMahonUpper 2 (t + 1) =
        (1 / (((t + 1 : ℕ) : ℂ) * (2 * ((t + 1 : ℕ) : ℂ) - 1))) •
          (D (macMahonUpper 2 t) +
            (macMahonUpper 2 1 - ((t + 1).choose 2 : ℂ) • (1 : ℍ → ℂ)) * macMahonUpper 2 t) := by
      ext τ
      simpa only [Pi.smul_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply,
        smul_eq_mul, mul_one, Nat.add_sub_cancel] using
        macMahonUpper_two_recurrence (t := t + 1) (by omega) τ
    rw [hfun]
    have hD : D (macMahonUpper 2 t) ∈
        mixedQuasiModularSubmodule (CongruenceSubgroup.Gamma0 2) (2 * (t + 1)) := by
      simpa [show 2 * t + 2 = 2 * (t + 1) by ring] using
        normalizedDerivOfComplex_mem_mixedQuasiModularSubmodule ih
    have hcoeff : macMahonUpper 2 1 - ((t + 1).choose 2 : ℂ) • (1 : ℍ → ℂ) ∈
        mixedQuasiModularSubmodule (CongruenceSubgroup.Gamma0 2) 2 :=
      Submodule.sub_mem _ macMahonUpper_two_one_mem_mixedQuasiModularSubmodule
        (Submodule.smul_mem _ _ (one_mem_mixedQuasiModularSubmodule _ 2))
    have hprod : (macMahonUpper 2 1 - ((t + 1).choose 2 : ℂ) • (1 : ℍ → ℂ)) *
        macMahonUpper 2 t ∈
        mixedQuasiModularSubmodule (CongruenceSubgroup.Gamma0 2) (2 * (t + 1)) := by
      simpa [show 2 + 2 * t = 2 * (t + 1) by ring] using
        mul_mem_mixedQuasiModularSubmodule hcoeff ih
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ hD hprod)

private lemma mixedQuasiModularSubmodule_top_two_le_span :
    mixedQuasiModularSubmodule ⊤ 2 ≤
      Submodule.span ℂ ({(1 : ℍ → ℂ), EisensteinSeries.E2} : Set _) := by
  rw [mixedQuasiModularSubmodule_def]
  refine iSup₂_le fun k hk ↦ iSup_le fun p f hf ↦ ?_
  obtain ⟨g, hg⟩ := (kanekoZagierEquiv ⊤ (k : ℤ) p).surjective ⟨f, hf⟩
  have hf_eq : f = ∑ j : Fin (p + 1), (g j : ℍ → ℂ) * EisensteinSeries.E2 ^ (j : ℕ) := by
    rw [← kanekoZagierEquiv_apply]; exact (congrArg Subtype.val hg).symm
  rw [hf_eq]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  let h : ModularForm 𝒮ℒ ((k : ℤ) - 2 * (j : ℤ)) :=
    (g j).mcast rfl (MonoidHom.range_eq_map (mapGL ℝ))
  have hcoe : (g j : ℍ → ℂ) = ⇑h := rfl
  rw [hcoe]
  by_cases hneg : (k : ℤ) - 2 * (j : ℤ) < 0
  · rw [ModularFormClass.levelOne_neg_weight_eq_zero hneg h, zero_mul]; exact zero_mem _
  · have hk2 : k ≤ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    interval_cases k
    · have hj0 : (j : ℕ) = 0 := by omega
      have h0 : (0 : ℤ) - 2 * (j : ℤ) = 0 := by omega
      obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const (h.mcast h0 rfl)
      have hfun : (⇑h : ℍ → ℂ) * EisensteinSeries.E2 ^ (j : ℕ) = c • (1 : ℍ → ℂ) := by
        ext τ; have hτ := congrFun hc τ
        simp only [ModularForm.mcast_apply, Function.const_apply] at hτ
        simp [hj0, hτ]
      rw [hfun]; exact Submodule.smul_mem _ c (Submodule.subset_span (by simp))
    · have hodd : Odd ((1 : ℤ) - 2 * (j : ℤ)) := ⟨-(j : ℤ), by ring⟩
      rw [ModularForm.levelOne_odd_weight_eq_zero hodd h]; simp
    · have hj_le : (j : ℕ) ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj_le with hj0 | hj1
      · have h2 : (2 : ℤ) - 2 * (j : ℤ) = 2 := by omega
        have hzero : h.mcast h2 rfl = 0 :=
          (rank_zero_iff_forall_zero.mp ModularForm.levelOne_weight_two_rank_zero) (h.mcast h2 rfl)
        have hfun : (⇑h : ℍ → ℂ) = 0 := by
          ext τ; simpa [ModularForm.mcast_apply] using DFunLike.congr_fun hzero τ
        rw [hfun, zero_mul]; exact zero_mem _
      · have h0 : (2 : ℤ) - 2 * (j : ℤ) = 0 := by omega
        obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const (h.mcast h0 rfl)
        have hfun : (⇑h : ℍ → ℂ) * EisensteinSeries.E2 ^ (j : ℕ) = c • EisensteinSeries.E2 := by
          ext τ; have hτ := congrFun hc τ
          simp only [ModularForm.mcast_apply, Function.const_apply] at hτ
          simp [hj1, hτ]
        rw [hfun]; exact Submodule.smul_mem _ c (Submodule.subset_span (by simp))

private lemma correctedE2_two_notMem_mixedQuasiModularSubmodule_top :
    (⇑(TauCeti.EisensteinSeries.correctedE2 2) : ℍ → ℂ) ∉ mixedQuasiModularSubmodule ⊤ 2 := by
  intro hmem
  obtain ⟨c₀, c₁, hcomb⟩ :=
    Submodule.mem_span_pair.mp (mixedQuasiModularSubmodule_top_two_le_span hmem)
  have hsum : ∀ z : ℍ, HasSum (fun n : ℕ ↦
      (if n = 0 then c₀ + c₁ else c₁ * (-24 * (σ 1 n : ℂ))) • Function.Periodic.qParam 1 z ^ n)
      (TauCeti.EisensteinSeries.correctedE2 2 z) := fun z ↦ by
    have h1 : HasSum
        (fun n : ℕ ↦ (if n = 0 then c₀ else 0) • Function.Periodic.qParam 1 z ^ n) c₀ := by
      simpa using hasSum_single 0
        (f := fun n : ℕ ↦ (if n = 0 then c₀ else 0) • Function.Periodic.qParam 1 z ^ n)
        fun n hn ↦ by simp [hn]
    have hE : HasSum (fun n : ℕ ↦
        (c₁ * (if n = 0 then 1 else -24 * (σ 1 n : ℂ))) • Function.Periodic.qParam 1 z ^ n)
        (c₁ * EisensteinSeries.E2 z) := by
      have h0 := (EisensteinSeries.hasSum_qExpansion_E2 (z := z)).const_smul c₁
      refine h0.congr_fun fun n ↦ ?_
      simp [Function.Periodic.qParam, smul_eq_mul, mul_assoc]
    have hz : TauCeti.EisensteinSeries.correctedE2 2 z = c₀ + c₁ * EisensteinSeries.E2 z := by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using (congrFun hcomb z).symm
    rw [hz]
    refine (h1.add hE).congr_fun fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn <;> simp [*, smul_eq_mul]
  have hcoeff (n : ℕ) : (if n = 0 then c₀ + c₁ else c₁ * (-24 * (σ 1 n : ℂ))) =
      (qExpansion 1 (TauCeti.EisensteinSeries.correctedE2 2)).coeff n :=
    ModularFormClass.qExpansion_coeff_unique one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map 2) hsum n
  have h1 := hcoeff 1
  have h2 := hcoeff 2
  rw [TauCeti.EisensteinSeries.qExpansion_coeff_correctedE2] at h1 h2
  have hs1 : σ 1 1 = 1 := by decide
  have hs2 : σ 1 2 = 3 := by decide
  simp only [Nat.one_ne_zero, ↓reduceIte, hs1, Nat.cast_one, show ¬(2 ∣ 1) by omega, sub_zero] at h1
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, hs2, Nat.cast_ofNat, dvd_refl,
    Nat.div_self zero_lt_two, hs1, Nat.cast_one] at h2
  have hc1 : c₁ = 1 := by linear_combination -h1 / 24
  rw [hc1] at h2
  norm_num at h2

private lemma correctedE2_two_eq_of_macMahonUpper_two_one :
    (⇑(TauCeti.EisensteinSeries.correctedE2 2) : ℍ → ℂ) =
      (-12 : ℂ) • (macMahonUpper 2 1 + (1 / 8 : ℂ) • (1 : ℍ → ℂ) -
        (1 / 24 : ℂ) • EisensteinSeries.E2) := by
  rw [macMahonUpper_two_one_eq_correctedE2]
  ext τ; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.one_apply, smul_eq_mul]; ring

private lemma sum_range_ite_le {M K : ℕ} (hKM : K ≤ M) (f : ℕ → ℍ → ℂ) :
    (∑ k ∈ Finset.range (M + 1), if k ≤ K then f k else 0) =
      ∑ k ∈ Finset.range (K + 1), f k := by
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hKM))
    (fun k _ hk ↦ ite_eq_right fun hle ↦ hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))]
  exact Finset.sum_congr rfl fun k hk ↦ ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

/-- **Level-sharpness / non-vacuity**: $U_1(2, q)$ does not lie in the level-one mixed-weight
quasimodular space $\widetilde{M}_{\le 2}(\mathrm{SL}_2(\mathbb{Z}))$. -/
theorem macMahonUpper_two_one_notMem_mixedQuasiModularSubmodule_top :
    macMahonUpper 2 1 ∉ mixedQuasiModularSubmodule ⊤ 2 := by
  intro hmem
  apply correctedE2_two_notMem_mixedQuasiModularSubmodule_top
  rw [correctedE2_two_eq_of_macMahonUpper_two_one]
  refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.add_mem _ hmem
    (Submodule.smul_mem _ _ (one_mem_mixedQuasiModularSubmodule ⊤ 2)))
    (Submodule.smul_mem _ _ (mem_mixedQuasiModularSubmodule_of_mem_quasiModularSubmodule le_rfl
      (E2_mem_quasiModularSubmodule ⊤))))

/-- **Strong level-sharpness**: $U_1(2, q)$ does not lie in the entire level-one quasimodular ring
$\mathbb{C}[E_2, E_4, E_6]$ of any weight. -/
theorem macMahonUpper_two_one_notMem_range_evalE₂E₄E₆ :
    macMahonUpper 2 1 ∉ evalE₂E₄E₆.range := by
  intro hmem
  have hC2_range : (⇑(TauCeti.EisensteinSeries.correctedE2 2) : ℍ → ℂ) ∈
      (evalE₂E₄E₆.range.toSubmodule : Submodule ℂ (ℍ → ℂ)) := by
    rw [correctedE2_two_eq_of_macMahonUpper_two_one]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.add_mem _ hmem
      (Submodule.smul_mem _ _ evalE₂E₄E₆.range.one_mem))
      (Submodule.smul_mem _ _ E2_mem_range_evalE₂E₄E₆))
  rw [range_evalE₂E₄E₆_toSubmodule_eq_iSup, iSup_prod'] at hC2_range
  have hfin : ∃ (K p : ℕ) (f : ℕ → ℍ → ℂ),
      (∀ k ≤ K, f k ∈ quasiModularSubmodule ⊤ (k : ℤ) p) ∧
        (⇑(TauCeti.EisensteinSeries.correctedE2 2) : ℍ → ℂ) = ∑ k ∈ Finset.range (K + 1), f k := by
    refine Submodule.iSup_induction _
      (motive := fun x : ℍ → ℂ ↦ ∃ (K p : ℕ) (f : ℕ → ℍ → ℂ),
        (∀ k ≤ K, f k ∈ quasiModularSubmodule ⊤ (k : ℤ) p) ∧
          x = ∑ k ∈ Finset.range (K + 1), f k) hC2_range ?_ ?_ ?_
    · rintro ⟨k, p⟩ x hx
      by_cases hk : k < 0
      · rw [eq_bot_quasiModularSubmodule_of_neg ⊤ hk p, Submodule.mem_bot] at hx
        exact ⟨0, 0, fun _ ↦ 0, fun _ _ ↦ zero_mem _, by simp [hx]⟩
      · refine ⟨k.toNat, p, fun j ↦ if j = k.toNat then x else 0, fun j _ ↦ ?_, by simp⟩
        dsimp only; split_ifs with hj
        · rwa [hj, Int.toNat_of_nonneg (not_lt.mp hk)]
        · exact zero_mem _
    · exact ⟨0, 0, fun _ ↦ 0, fun _ _ ↦ zero_mem _, by simp⟩
    · rintro x y ⟨K₁, p₁, f₁, hf₁, rfl⟩ ⟨K₂, p₂, f₂, hf₂, rfl⟩
      refine ⟨max K₁ K₂, max p₁ p₂,
        fun k ↦ (if k ≤ K₁ then f₁ k else 0) + (if k ≤ K₂ then f₂ k else 0), fun k _ ↦ ?_, ?_⟩
      · dsimp only; refine add_mem ?_ ?_
        · split_ifs with h1
          · exact mono_depth_quasiModularSubmodule (le_max_left p₁ p₂) (hf₁ k h1)
          · exact zero_mem _
        · split_ifs with h2
          · exact mono_depth_quasiModularSubmodule (le_max_right p₁ p₂) (hf₂ k h2)
          · exact zero_mem _
      · rw [Finset.sum_add_distrib, sum_range_ite_le (le_max_left K₁ K₂),
          sum_range_ite_le (le_max_right K₁ K₂)]
  obtain ⟨K, p, f, hf, hsum⟩ := hfin
  have : (CongruenceSubgroup.Gamma0 2).FiniteIndex :=
    ⟨by rw [CongruenceSubgroup.Gamma0_prime_index (p := 2) (by decide)]; omega⟩
  set K' := max K 2
  let g : ℕ → ℍ → ℂ := fun k ↦
    (if k ≤ K then f k else 0) -
      if k = 2 then (⇑(TauCeti.EisensteinSeries.correctedE2 2) : ℍ → ℂ) else 0
  have hg_mem : ∀ k ≤ K', g k ∈ quasiModularSubmodule (CongruenceSubgroup.Gamma0 2) (k : ℤ) p :=
    fun k _ ↦ Submodule.sub_mem _
      (by
        split_ifs with hk
        · exact anti_group_quasiModularSubmodule le_top (k : ℤ) p (hf k hk)
        · exact zero_mem _)
      (by
        split_ifs with hk2
        · subst hk2
          exact mono_depth_quasiModularSubmodule (Nat.zero_le p)
            (mem_quasiModularSubmodule_zero_iff.mpr ⟨TauCeti.EisensteinSeries.correctedE2 2, rfl⟩)
        · exact zero_mem _)
  have hg_sum : ∑ k ∈ Finset.range (K' + 1), g k = 0 := by
    simp only [g, K', Finset.sum_sub_distrib, sum_range_ite_le (le_max_left K 2),
      Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_of_le (le_max_right K 2), ↓reduceIte,
      ← hsum, sub_self]
  have hg2 := eq_zero_of_sum_mem_quasiModularSubmodule hg_mem hg_sum 2 (le_max_right K 2)
  have hC2_eq : (⇑(TauCeti.EisensteinSeries.correctedE2 2) : ℍ → ℂ) =
      if 2 ≤ K then f 2 else 0 := by
    dsimp [g] at hg2; simpa using (sub_eq_zero.mp hg2).symm
  apply correctedE2_two_notMem_mixedQuasiModularSubmodule_top
  rw [hC2_eq]
  split_ifs with h2K
  · exact mem_mixedQuasiModularSubmodule_of_mem_quasiModularSubmodule le_rfl (hf 2 h2K)
  · exact zero_mem _

/-- Non-vacuity witness: $U_1(2, q(\tau))$ is not identically zero on $\mathbb{H}$. -/
theorem macMahonUpper_two_one_ne_zero : macMahonUpper 2 1 ≠ 0 :=
  fun h0 ↦ macMahonUpper_two_one_notMem_mixedQuasiModularSubmodule_top (h0.symm ▸ zero_mem _)

end CorollaryAndSharpness

end Papers.arxiv_2409_20400

end
