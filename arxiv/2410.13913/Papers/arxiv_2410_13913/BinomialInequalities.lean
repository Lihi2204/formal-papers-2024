/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuqi Hu, Changyu Ren, Ziyi Wang,
   "Newton-Maclaurin type inequalities for linear combinations of elementary symmetric
   functions", arXiv:2410.13913, https://arxiv.org/abs/2410.13913, DOI:
   https://doi.org/10.1017/prm.2025.26. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13913.BinomialIdentities
public import Papers.arxiv_2410_13913.SymmetricSlice

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Newton-Maclaurin Type Inequalities for Binomial Symmetric Mean Operators

Theorem 5 (log-concavity `\eqref{e1.8}`, equality characterization `\eqref{e1.9}`, lower-index
log-concavity `\eqref{e3.8}`, and Maclaurin power-mean chain `\eqref{e1.10}`), Ren's $s = 1$
specialization, and Corollary 7 with endpoint-sign sharpness for Shuqi Hu,
Changyu Ren, and Ziyi Wang, *Newton-Maclaurin type inequalities for linear combinations of
elementary symmetric functions* (`arXiv:2410.13913`).

## Main declarations

* **Theorem 5, collapsed-root remark & Ren's $s = 1$ theorem**:
  `Papers.arxiv_2410_13913.binomSymmMean_mul_le_sq`,
  `Papers.arxiv_2410_13913.binomSymmMean_mul_eq_sq_iff`,
  `Papers.arxiv_2410_13913.binomSymmMean_remark_collapsed_ratio`,
  `Papers.arxiv_2410_13913.binomSymmMean_low_mul_le_sq`,
  `Papers.arxiv_2410_13913.binomSymmMean_rpow_le`,
  `Papers.arxiv_2410_13913.binomSymmMean_one_mul_le_sq`,
  `Papers.arxiv_2410_13913.binomSymmMean_one_rpow_le`.
* **Corollary 7 & sharpness**:
  `Papers.arxiv_2410_13913.binomSymmMean_mul_ge_of_nonneg`,
  `Papers.arxiv_2410_13913.binomSymmMean_cor7_endpoint_sign_counterexample`,
  `Papers.arxiv_2410_13913.binomSymmMean_joint_nonvacuity`.

## Source correspondence

Read against `main.tex` (`arXiv:2410.13913`):

* Theorem 5 (`\label{th5}`, `\eqref{e1.8}`, `\eqref{e1.9}`, `\eqref{e3.8}`, `\eqref{e1.10}`,
  `lines 306–328`, `954–1035`), Remark (`lines 330–334`), and Ren's $s = 1$ theorem
  (`lines 194–200`): `Papers.arxiv_2410_13913.binomSymmMean_mul_le_sq`,
  `Papers.arxiv_2410_13913.binomSymmMean_mul_eq_sq_iff`,
  `Papers.arxiv_2410_13913.binomSymmMean_remark_collapsed_ratio`,
  `Papers.arxiv_2410_13913.binomSymmMean_low_mul_le_sq`,
  `Papers.arxiv_2410_13913.binomSymmMean_rpow_le`,
  `Papers.arxiv_2410_13913.binomSymmMean_one_mul_le_sq`,
  `Papers.arxiv_2410_13913.binomSymmMean_one_rpow_le`.
* Corollary 7 (`\label{cor7}`, `lines 338–347`):
  `Papers.arxiv_2410_13913.binomSymmMean_mul_ge_of_nonneg`,
  `Papers.arxiv_2410_13913.binomSymmMean_cor7_endpoint_sign_counterexample`.

## Formalization Notes

* **Endpoint sign condition in Corollary 7**: In
  `main.tex` (`lines 338–347`), Corollary 7 assumes
  $S_{q; s}(x) \ge 0$ only for $q = l, \dots, k - 1$ and concludes
  $S_{l; s}(x) S_{k - 1; s}(x) \ge S_{l - 1; s}(x) S_{k; s}(x)$ for $s + 1 \le l < k \le n$.
  When $k \ge l + 2$ and both $S_{l - 1; s}(x) < 0$ and $S_{k; s}(x) < 0$, the inequality fails
  (`Papers.arxiv_2410_13913.binomSymmMean_cor7_endpoint_sign_counterexample` at
  $x = (-10, -10, -10, 6, 10)$, $\alpha = 0$, $s = 1$, $l = 3$, $k = 5$). Adding
  $k = l + 1 \lor 0 \le S_{l - 1; s}(x) \lor 0 \le S_{k; s}(x)$ restores the inequality
  (`Papers.arxiv_2410_13913.binomSymmMean_mul_ge_of_nonneg`). See
  `README.md#formalization-notes`.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2410_13913

/-! ### 1. Theorem 5 and Ren's `s = 1` specialization -/

private noncomputable def shearBivar (α : ℝ) :
    MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.C α * MvPolynomial.X 1, -MvPolynomial.X 1]

private lemma shearBivar_involutive (α : ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    shearBivar α (shearBivar α P) = P := by
  induction P using MvPolynomial.induction_on with
  | C _ => simp [shearBivar]
  | add _ _ hp hq => rw [map_add, map_add, hp, hq]
  | mul_X _ i ih => rw [map_mul, map_mul, ih]; fin_cases i <;> simp [shearBivar]

private lemma pderiv_one_shearBivar (α : ℝ) (F : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.pderiv 1 (shearBivar α F) = shearBivar α (dirDeriv α F) := by
  have h0 : shearBivar α (MvPolynomial.X 0) =
      MvPolynomial.X 0 + MvPolynomial.C α * MvPolynomial.X 1 := by simp [shearBivar]
  have h1 : shearBivar α (MvPolynomial.X 1) = -MvPolynomial.X 1 := by simp [shearBivar]
  have hc : shearBivar α (MvPolynomial.C α) = MvPolynomial.C α := by simp [shearBivar]
  induction F using MvPolynomial.induction_on with
  | C _ => simp [shearBivar, dirDeriv_def]
  | add _ _ hp hq => simp only [map_add, dirDeriv_add, hp, hq]
  | mul_X p i ih =>
    fin_cases i
    · change MvPolynomial.pderiv 1 (shearBivar α (p * MvPolynomial.X 0)) =
        shearBivar α (dirDeriv α (p * MvPolynomial.X 0))
      simp only [map_mul, h0, MvPolynomial.pderiv_mul, ih, map_add, MvPolynomial.pderiv_C,
        MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        dirDeriv_def, map_sub, map_one, map_zero, hc]; ring
    · change MvPolynomial.pderiv 1 (shearBivar α (p * MvPolynomial.X 1)) =
        shearBivar α (dirDeriv α (p * MvPolynomial.X 1))
      simp only [map_mul, h1, MvPolynomial.pderiv_mul, ih, map_neg, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        dirDeriv_def, map_sub, map_add, map_one, map_zero, hc]; ring

private lemma isRealRootedHomogeneous_shearBivar {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (α : ℝ) (hF : IsRealRootedHomogeneous d F) :
    IsRealRootedHomogeneous d (shearBivar α F) := by
  obtain ⟨c, u, v, hc, huv, rfl⟩ := isRealRootedHomogeneous_iff_exists_linear_factors.mp hF
  rw [isRealRootedHomogeneous_iff_exists_linear_factors]
  refine ⟨c, u, fun r ↦ -(α * u r + v r), hc, fun r ↦ ?_, ?_⟩
  · by_cases hu : u r = 0
    · right; have hv := (huv r).resolve_left (not_not.mpr hu); dsimp only; rw [hu]; simp [hv]
    · exact Or.inl hu
  · simp only [shearBivar, map_mul, MvPolynomial.aeval_C, map_prod, map_sub, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, map_add, MvPolynomial.algebraMap_eq]
    congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by ring

private lemma rootMultiplicity_dehomogX_shearBivar {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (α γ : ℝ) (hF : IsRealRootedHomogeneous d F) :
    (dehomogX (shearBivar α F)).rootMultiplicity (-γ - α) =
      (dehomogX F).rootMultiplicity γ := by
  obtain ⟨c, u, v, hc, huv, rfl⟩ := isRealRootedHomogeneous_iff_exists_linear_factors.mp hF
  have hdx1 : dehomogX (MvPolynomial.C c * ∏ r : Fin d,
      (MvPolynomial.C (u r) * MvPolynomial.X 0 - MvPolynomial.C (v r) * MvPolynomial.X 1)) =
      Polynomial.C c * ∏ r : Fin d, (Polynomial.C (u r) * Polynomial.X - Polynomial.C (v r)) := by
    simp [dehomogX_mul, dehomogX_prod]
  have hdx2 : dehomogX (shearBivar α (MvPolynomial.C c * ∏ r : Fin d,
      (MvPolynomial.C (u r) * MvPolynomial.X 0 - MvPolynomial.C (v r) * MvPolynomial.X 1))) =
      Polynomial.C c * ∏ r : Fin d,
        (Polynomial.C (u r) * Polynomial.X + Polynomial.C (α * u r + v r)) := by
    simp only [shearBivar, map_mul, MvPolynomial.aeval_C, map_prod, map_sub, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, dehomogX_mul, dehomogX_C, dehomogX_prod,
      dehomogX_sub, dehomogX_add, dehomogX_neg, dehomogX_X_zero, dehomogX_X_one,
      MvPolynomial.algebraMap_eq, mul_neg, mul_one, Polynomial.C_add]
    congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by ring
  rw [hdx1, hdx2, Polynomial.rootMultiplicity_C_mul hc, Polynomial.rootMultiplicity_C_mul hc]
  have hne1 : ∀ r ∈ (Finset.univ : Finset (Fin d)),
      Polynomial.C (u r) * Polynomial.X - Polynomial.C (v r) ≠ 0 := fun r _ h0 ↦ by
    have hc1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h0
    have hc0 := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
      Polynomial.coeff_X_zero, Polynomial.coeff_C, ite_true, ite_false, one_ne_zero, mul_one,
      mul_zero, zero_sub, sub_zero, Polynomial.coeff_zero] at hc1 hc0
    exact (huv r).elim (· hc1) (· (neg_eq_zero.mp hc0))
  have hne2 : ∀ r ∈ (Finset.univ : Finset (Fin d)),
      Polynomial.C (u r) * Polynomial.X + Polynomial.C (α * u r + v r) ≠ 0 := fun r _ h0 ↦ by
    have hc1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h0
    have hc0 := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
      Polynomial.coeff_X_zero, Polynomial.coeff_C, ite_true, ite_false, one_ne_zero, mul_one,
      mul_zero, zero_add, add_zero, Polynomial.coeff_zero] at hc1 hc0
    rw [hc1, mul_zero, zero_add] at hc0; exact (huv r).elim (· hc1) (· hc0)
  rw [rootMultiplicity_prod_finset Finset.univ _ hne2,
    rootMultiplicity_prod_finset Finset.univ _ hne1]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hu : u r = 0
  · simp only [hu, map_zero, zero_mul, zero_sub, zero_add, ← Polynomial.C_neg,
      Polynomial.rootMultiplicity_C]
  · have hlin1 : Polynomial.C (u r) * Polynomial.X - Polynomial.C (v r) =
        Polynomial.C (u r) * (Polynomial.X - Polynomial.C (v r / u r)) := by
      rw [mul_sub, ← Polynomial.C_mul, mul_div_cancel₀ _ hu]
    have hlin2 : Polynomial.C (u r) * Polynomial.X + Polynomial.C (α * u r + v r) =
        Polynomial.C (u r) * (Polynomial.X - Polynomial.C (-(v r / u r) - α)) := by
      rw [mul_sub, ← Polynomial.C_mul,
        show u r * (-(v r / u r) - α) = -(α * u r + v r) by field_simp [hu]; ring, map_neg]; ring
    rw [hlin1, hlin2, Polynomial.rootMultiplicity_C_mul hu, Polynomial.rootMultiplicity_C_mul hu,
      Polynomial.rootMultiplicity_X_sub_C, Polynomial.rootMultiplicity_X_sub_C]
    split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; first | apply h2; linear_combination -h1 |
      apply h1; linear_combination -h2)

private lemma rootMultiplicity_eq_succ_of_dirDeriv {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : IsRealRootedHomogeneous d F) {α γ : ℝ} (hγ : γ ≠ -α)
    (hd : dirDeriv α F ≠ 0) (hm : 2 ≤ (dehomogX (dirDeriv α F)).rootMultiplicity γ) :
    (dehomogX F).rootMultiplicity γ = (dehomogX (dirDeriv α F)).rootMultiplicity γ + 1 := by
  have hp1_ne : MvPolynomial.pderiv 1 (shearBivar α F) ≠ 0 := by
    rw [pderiv_one_shearBivar]; intro h0; apply hd
    have h := congrArg (shearBivar α) h0
    rw [shearBivar_involutive, show shearBivar α 0 = 0 by simp [shearBivar]] at h; exact h
  have hrm := (isRealRootedHomogeneous_shearBivar α hF).rootMultiplicity_eq_succ_of_pderiv_one
    hp1_ne (fun (h0 : -γ - α = 0) ↦ hγ (by linarith)) (by
      rw [pderiv_one_shearBivar,
        rootMultiplicity_dehomogX_shearBivar α γ (hF.dirDeriv_of_ne_zero α hd)]; exact hm)
  rwa [pderiv_one_shearBivar,
    rootMultiplicity_dehomogX_shearBivar α γ (hF.dirDeriv_of_ne_zero α hd),
    rootMultiplicity_dehomogX_shearBivar α γ hF] at hrm

private lemma three_roots_newton_identity (α c : ℝ) (u v : Fin 3 → ℝ) :
    let M₀ := c * (u 0 * u 1 * u 2)
    let M₁ := c * (v 0 * u 1 * u 2 + u 0 * v 1 * u 2 + u 0 * u 1 * v 2) / 3
    let M₂ := c * (u 0 * v 1 * v 2 + v 0 * u 1 * v 2 + v 0 * v 1 * u 2) / 3
    let M₃ := c * (v 0 * v 1 * v 2)
    18 * ((M₂ + α * M₁) ^ 2 - (M₁ + α * M₀) * (M₃ + α * M₂)) =
      c ^ 2 * ((v 0 * u 1 - v 1 * u 0) ^ 2 * (v 2 + α * u 2) ^ 2 +
        (v 0 * u 2 - v 2 * u 0) ^ 2 * (v 1 + α * u 1) ^ 2 +
        (v 1 * u 2 - v 2 * u 1) ^ 2 * (v 0 + α * u 0) ^ 2) := by
  dsimp only; ring

private lemma iterate_dirDeriv_homogProdPoly_aux {t n : ℕ} (htn : t ≤ n) (α : ℝ)
    (x : Fin n → ℝ) :
    (dirDeriv α)^[t] (homogProdPoly x) =
      MvPolynomial.C (n.descFactorial t : ℝ) *
        ∑ r ∈ Finset.range (n - t + 1),
          MvPolynomial.C ((-1 : ℝ) ^ r * (Nat.choose (n - t) r : ℝ) *
            binomSymmMean α t (r + t) x) *
            MvPolynomial.X 0 ^ (n - t - r) * MvPolynomial.X 1 ^ r := by
  induction t with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.descFactorial_zero, Nat.cast_one, map_one,
      one_mul, Nat.sub_zero, add_zero, binomSymmMean_zero_left]
    rw [homogProdPoly_eq_sum_esymmSum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [mul_assoc ((-1 : ℝ) ^ r),
      mul_choose_elemSymmMean (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) x, elemSymm_def]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih (by omega), dirDeriv_def]
    set S : MvPolynomial (Fin 2) ℝ := ∑ r ∈ Finset.range (n - t + 1),
      MvPolynomial.C ((-1 : ℝ) ^ r * (Nat.choose (n - t) r : ℝ) *
        binomSymmMean α t (r + t) x) *
        MvPolynomial.X 0 ^ (n - t - r) * MvPolynomial.X 1 ^ r
    have hlin :
        MvPolynomial.C α * MvPolynomial.pderiv 0 (MvPolynomial.C (n.descFactorial t : ℝ) * S) -
        MvPolynomial.pderiv 1 (MvPolynomial.C (n.descFactorial t : ℝ) * S) =
        MvPolynomial.C (n.descFactorial t : ℝ) * dirDeriv α S := by
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
        MvPolynomial.pderiv_C, dirDeriv_def]; ring
    rw [hlin,
      dirDeriv_sum_choose_mean (by omega : 1 ≤ n - t) α (fun r ↦ binomSymmMean α t (r + t) x),
      ← mul_assoc, ← MvPolynomial.C_mul, ← Nat.cast_mul, mul_comm (n.descFactorial t) (n - t),
      ← Nat.descFactorial_succ, show n - t - 1 = n - (t + 1) by omega,
      show n - t = n - (t + 1) + 1 by omega]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show r + 1 + t = r + t + 1 by omega, show r + (t + 1) = r + t + 1 by omega,
      binomSymmMean_succ_left]

private lemma iterate_pderiv_binom_poly {m p d : ℕ} (hpd : p + d ≤ m) (M : ℕ → ℝ) :
    (MvPolynomial.pderiv (0 : Fin 2))^[m - p - d] ((MvPolynomial.pderiv (1 : Fin 2))^[p]
      (∑ r ∈ Finset.range (m + 1),
        MvPolynomial.C ((-1 : ℝ) ^ r * (Nat.choose m r : ℝ) * M r) *
          MvPolynomial.X 0 ^ (m - r) * MvPolynomial.X 1 ^ r)) =
      MvPolynomial.C ((-1 : ℝ) ^ p * ((Nat.factorial m : ℝ) / (Nat.factorial d : ℝ))) *
        ∑ j ∈ Finset.range (d + 1),
          MvPolynomial.C ((-1 : ℝ) ^ j * (Nat.choose d j : ℝ) * M (p + j)) *
            MvPolynomial.X 0 ^ (d - j) * MvPolynomial.X 1 ^ j := by
  have hmon1 : ∀ (c : ℝ) (a b q : ℕ), (MvPolynomial.pderiv (1 : Fin 2))^[q]
      (MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X 1 ^ b) =
      MvPolynomial.C (c * (b.descFactorial q : ℝ)) * MvPolynomial.X 0 ^ a *
        MvPolynomial.X 1 ^ (b - q) := by
    intro c a b q; induction q with
    | zero => simp
    | succ q ih =>
      rw [Function.iterate_succ_apply', ih, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_C, zero_mul, zero_add, MvPolynomial.pderiv_pow,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, mul_zero, zero_mul,
        zero_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one,
        Nat.descFactorial_succ, Nat.sub_sub, Nat.cast_mul, ← MvPolynomial.C_eq_natCast]
      simp only [map_mul]; ring
  have hmon0 : ∀ (c : ℝ) (a b q : ℕ), (MvPolynomial.pderiv (0 : Fin 2))^[q]
      (MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X 1 ^ b) =
      MvPolynomial.C (c * (a.descFactorial q : ℝ)) * MvPolynomial.X 0 ^ (a - q) *
        MvPolynomial.X 1 ^ b := by
    intro c a b q; induction q with
    | zero => simp
    | succ q ih =>
      rw [Function.iterate_succ_apply', ih, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_C, zero_mul, zero_add, MvPolynomial.pderiv_pow,
        MvPolynomial.pderiv_X_self, mul_one, MvPolynomial.pderiv_pow,
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, mul_zero, add_zero,
        Nat.descFactorial_succ, Nat.sub_sub, Nat.cast_mul, ← MvPolynomial.C_eq_natCast]
      simp only [map_mul]; ring
  have hsum_pd : ∀ (i : Fin 2) (q : ℕ) (s : Finset ℕ) (g : ℕ → MvPolynomial (Fin 2) ℝ),
      (MvPolynomial.pderiv i)^[q] (∑ j ∈ s, g j) = ∑ j ∈ s, (MvPolynomial.pderiv i)^[q] (g j) := by
    intro i q s g; induction q with
    | zero => simp
    | succ q ih =>
      rw [Function.iterate_succ_apply', ih, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (Function.iterate_succ_apply' _ q (g j)).symm
  let term : ℕ → MvPolynomial (Fin 2) ℝ := fun r ↦
    MvPolynomial.C ((-1 : ℝ) ^ r * (Nat.choose m r : ℝ) * M r *
      (r.descFactorial p : ℝ) * ((m - r).descFactorial (m - p - d) : ℝ)) *
      MvPolynomial.X (0 : Fin 2) ^ (m - r - (m - p - d)) * MvPolynomial.X 1 ^ (r - p)
  rw [hsum_pd, hsum_pd]
  have hrew : ∑ j ∈ Finset.range (m + 1), (MvPolynomial.pderiv (0 : Fin 2))^[m - p - d]
      ((MvPolynomial.pderiv (1 : Fin 2))^[p] (MvPolynomial.C ((-1 : ℝ) ^ j * (Nat.choose m j : ℝ) *
        M j) * MvPolynomial.X 0 ^ (m - j) * MvPolynomial.X 1 ^ j)) =
      ∑ r ∈ Finset.range (m + 1), term r :=
    Finset.sum_congr rfl fun r _ ↦ by dsimp [term]; rw [hmon1, hmon0]
  rw [hrew]
  have hsub : (Finset.range (d + 1)).image (fun j ↦ p + j) ⊆ Finset.range (m + 1) := fun r hr ↦ by
    rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
  rw [← Finset.sum_subset hsub (fun r hr hnot ↦ by
      have := Finset.mem_range.mp hr
      by_cases hrp : r < p
      · dsimp [term]; rw [Nat.descFactorial_eq_zero_iff_lt.mpr hrp]; simp
      · have hpr : p ≤ r := Nat.not_lt.mp hrp
        have hle' : p + d < r := lt_of_not_ge fun hle ↦
          hnot (Finset.mem_image.mpr ⟨r - p,
            Finset.mem_range.mpr
              (Nat.lt_succ_of_le (Nat.sub_le_of_le_add (Nat.add_comm p d ▸ hle))),
            Nat.add_sub_of_le hpr⟩)
        dsimp [term]
        rw [(Nat.descFactorial_eq_zero_iff_lt (n := m - r) (k := m - p - d)).mpr (by omega)]
        simp),
    Finset.sum_image fun _ _ _ _ h ↦ Nat.add_left_cancel h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  dsimp [term]; have hjd := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show m - (p + j) - (m - p - d) = d - j by omega, show p + j - p = j by omega]
  have hdf_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hnat : Nat.choose m (p + j) * ((p + j).descFactorial p *
      (m - (p + j)).descFactorial (m - p - d)) * d.factorial = Nat.choose d j * m.factorial := by
    have hp := Nat.factorial_mul_descFactorial (Nat.le_add_right p j)
    have hq := Nat.factorial_mul_descFactorial (show m - p - d ≤ m - (p + j) by omega)
    rw [show p + j - p = j by omega] at hp
    rw [show m - (p + j) - (m - p - d) = d - j by omega] at hq
    rw [← Nat.choose_mul_factorial_mul_factorial (n := m) (k := p + j) (by omega),
      ← hp, ← hq, ← Nat.choose_mul_factorial_mul_factorial hjd]; ring
  have hreal : (Nat.choose m (p + j) : ℝ) * (((p + j).descFactorial p : ℝ) *
      ((m - (p + j)).descFactorial (m - p - d) : ℝ)) =
      ((Nat.factorial m : ℝ) / (Nat.factorial d : ℝ)) * (Nat.choose d j : ℝ) := by
    rw [div_mul_eq_mul_div, eq_div_iff hdf_ne]; exact_mod_cast (hnat.trans (Nat.mul_comm _ _))
  have hcoeff : (-1 : ℝ) ^ (p + j) * (Nat.choose m (p + j) : ℝ) * M (p + j) *
      ((p + j).descFactorial p : ℝ) * ((m - (p + j)).descFactorial (m - p - d) : ℝ) =
      ((-1 : ℝ) ^ p * ((Nat.factorial m : ℝ) / (Nat.factorial d : ℝ))) *
        ((-1 : ℝ) ^ j * (Nat.choose d j : ℝ) * M (p + j)) := by
    calc _ = (-1 : ℝ) ^ p * (-1 : ℝ) ^ j * M (p + j) * ((Nat.choose m (p + j) : ℝ) *
          (((p + j).descFactorial p : ℝ) * ((m - (p + j)).descFactorial (m - p - d) : ℝ))) := by
          rw [pow_add]; ring
      _ = _ := by rw [hreal]; ring
  rw [hcoeff, map_mul]; ring

private lemma exists_cubic_roots_of_binomSymmMean (α : ℝ) {s k n : ℕ} (hs : 1 ≤ s)
    (hsk : s + 1 ≤ k) (hkn : k + 1 ≤ n) {x : Fin n → ℝ}
    (hne : ∃ j ≤ 3, binomSymmMean α (s - 1) (k - 2 + j) x ≠ 0) :
    ∃ (c : ℝ) (u v : Fin 3 → ℝ),
      c ≠ 0 ∧ (∀ r, u r ≠ 0 ∨ v r ≠ 0) ∧
      binomSymmMean α s (k - 1) x =
        c * (v 0 * u 1 * u 2 + u 0 * v 1 * u 2 + u 0 * u 1 * v 2) / 3 +
          α * (c * (u 0 * u 1 * u 2)) ∧
      binomSymmMean α s k x =
        c * (u 0 * v 1 * v 2 + v 0 * u 1 * v 2 + v 0 * v 1 * u 2) / 3 +
          α * (c * (v 0 * u 1 * u 2 + u 0 * v 1 * u 2 + u 0 * u 1 * v 2) / 3) ∧
      binomSymmMean α s (k + 1) x =
        c * (v 0 * v 1 * v 2) +
          α * (c * (u 0 * v 1 * v 2 + v 0 * u 1 * v 2 + v 0 * v 1 * u 2) / 3) ∧
      ((∀ r₁ r₂ : Fin 3, v r₁ * u r₂ = v r₂ * u r₁) →
        (∀ i j : Fin n, x i = x j) ∨
        (binomSymmMean α s k x = 0 ∧
          binomSymmMean α s (k - 1) x * binomSymmMean α s (k + 1) x = 0)) := by
  let t : ℕ := s - 1; let m : ℕ := n - t; let p : ℕ := k - s - 1
  let M : ℕ → ℝ := fun r ↦ binomSymmMean α t (r + t) x
  let H : MvPolynomial (Fin 2) ℝ := ∑ r ∈ Finset.range (m + 1),
    MvPolynomial.C ((-1 : ℝ) ^ r * (Nat.choose m r : ℝ) * M r) *
      MvPolynomial.X 0 ^ (m - r) * MvPolynomial.X 1 ^ r
  let S₃ : MvPolynomial (Fin 2) ℝ := ∑ j ∈ Finset.range 4,
    MvPolynomial.C ((-1 : ℝ) ^ j * (Nat.choose 3 j : ℝ) * M (p + j)) *
      MvPolynomial.X 0 ^ (3 - j) * MvPolynomial.X 1 ^ j
  have hS₃_coeff : ∀ j ≤ 3, (dehomogX S₃).coeff (3 - j) =
      (-1 : ℝ) ^ j * (Nat.choose 3 j : ℝ) * M (p + j) := fun j hj ↦ by
    dsimp only [S₃]; rw [dehomogX_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
    · simp only [dehomogX_mul, dehomogX_C, dehomogX_pow, dehomogX_X_zero, dehomogX_X_one,
        one_pow, mul_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self]
    · intro l hl _; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      simp only [dehomogX_mul, dehomogX_C, dehomogX_pow, dehomogX_X_zero, dehomogX_X_one,
        one_pow, mul_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        show 3 - j ≠ 3 - l by omega, ite_false, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot
  have hS₃_ne : S₃ ≠ 0 := by
    rcases hne with ⟨j₀, hj₀, hne₀⟩
    intro h0; have hc := congrArg (fun P ↦ (dehomogX P).coeff (3 - j₀)) h0
    rw [dehomogX_zero, Polynomial.coeff_zero, hS₃_coeff j₀ hj₀] at hc
    have hM0 := (mul_eq_zero.mp hc).resolve_left (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.choose_pos hj₀).ne'))
    dsimp only [M] at hM0; rw [show p + j₀ + t = k - 2 + j₀ by omega] at hM0; exact hne₀ hM0
  let c₀ : ℝ := (-1 : ℝ) ^ p * ((Nat.factorial m : ℝ) / (Nat.factorial 3 : ℝ))
  have hc₀_ne : c₀ ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num))
    (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 3)))
  have hG_eq : (MvPolynomial.pderiv (0 : Fin 2))^[m - p - 3]
      ((MvPolynomial.pderiv (1 : Fin 2))^[p] H) = MvPolynomial.C c₀ * S₃ := by
    simpa [H, S₃, c₀] using iterate_pderiv_binom_poly (m := m) (p := p) (d := 3) (by omega) M
  have hG_ne : (MvPolynomial.pderiv 0)^[m - p - 3] ((MvPolynomial.pderiv 1)^[p] H) ≠ 0 :=
    hG_eq ▸ mul_ne_zero (MvPolynomial.C_eq_zero.not.mpr hc₀_ne) hS₃_ne
  have hH_ne : H ≠ 0 := fun h0 ↦ hG_ne (by
    have hpd1 : (MvPolynomial.pderiv 1)^[p] H = 0 := by
      rw [h0]; induction p with | zero => rfl | succ p ih => simp [Function.iterate_succ_apply', ih]
    rw [hpd1]; induction (m - p - 3) with
      | zero => rfl | succ q ih => simp [Function.iterate_succ_apply', ih])
  have hF_eq : (dirDeriv α)^[t] (homogProdPoly x) = MvPolynomial.C (n.descFactorial t : ℝ) * H :=
    iterate_dirDeriv_homogProdPoly_aux (by omega) α x
  have hdesc_ne : (n.descFactorial t : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.descFactorial_pos.mpr (by omega)))
  have hF_rr := (isRealRootedHomogeneous_homogProdPoly x).iterate_dirDeriv_of_ne_zero α t
    (hF_eq ▸ mul_ne_zero (MvPolynomial.C_eq_zero.not.mpr hdesc_ne) hH_ne)
  have hH_inv : H = MvPolynomial.C (n.descFactorial t : ℝ)⁻¹ *
      (MvPolynomial.C (n.descFactorial t : ℝ) * H) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hdesc_ne, map_one, one_mul]
  rw [hF_eq, isRealRootedHomogeneous_def] at hF_rr
  have hH_rr : IsRealRootedHomogeneous m H := by
    rw [isRealRootedHomogeneous_def]; exact ⟨hH_inv ▸ hF_rr.1.C_mul _, hH_ne,
      by rw [hH_inv, dehomogX_mul, dehomogX_C]; exact Polynomial.Splits.C_mul hF_rr.2.2 _⟩
  have hG_rr := hH_rr.iterate_pderiv (m - p - 3) p hG_ne
  rw [show m - (m - p - 3) - p = 3 by omega, hG_eq, isRealRootedHomogeneous_def] at hG_rr
  have hS₃_inv : S₃ = MvPolynomial.C c₀⁻¹ * (MvPolynomial.C c₀ * S₃) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc₀_ne, map_one, one_mul]
  have hS₃_rr : IsRealRootedHomogeneous 3 S₃ := by
    rw [isRealRootedHomogeneous_def]; exact ⟨hS₃_inv ▸ hG_rr.1.C_mul _, hS₃_ne,
      by rw [hS₃_inv, dehomogX_mul, dehomogX_C]; exact Polynomial.Splits.C_mul hG_rr.2.2 _⟩
  obtain ⟨c, u, v, hc, huv, hfac⟩ := isRealRootedHomogeneous_iff_exists_linear_factors.mp hS₃_rr
  have hprod_exp : dehomogX S₃ = Polynomial.C c *
      ∏ r : Fin 3, (Polynomial.C (u r) * Polynomial.X - Polynomial.C (v r)) := by
    rw [hfac, dehomogX_mul, dehomogX_C, dehomogX_prod]
    simp [dehomogX_sub, dehomogX_mul, dehomogX_C, dehomogX_X_zero, dehomogX_X_one]
  have hpoly3 : ∏ r : Fin 3, (Polynomial.C (u r) * Polynomial.X - Polynomial.C (v r)) =
      Polynomial.C (u 0 * u 1 * u 2) * Polynomial.X ^ 3 -
      Polynomial.C (v 0 * u 1 * u 2 + u 0 * v 1 * u 2 + u 0 * u 1 * v 2) * Polynomial.X ^ 2 +
      Polynomial.C (u 0 * v 1 * v 2 + v 0 * u 1 * v 2 + v 0 * v 1 * u 2) * Polynomial.X ^ 1 -
      Polynomial.C (v 0 * v 1 * v 2) * Polynomial.X ^ 0 := by
    rw [Fin.prod_univ_three]; simp only [pow_one, pow_zero, mul_one, map_mul, map_add]; ring
  have hM_coeff : ∀ j ≤ 3, (-1 : ℝ) ^ j * (Nat.choose 3 j : ℝ) * M (p + j) =
      (Polynomial.C c *
        (Polynomial.C (u 0 * u 1 * u 2) * Polynomial.X ^ 3 -
         Polynomial.C (v 0 * u 1 * u 2 + u 0 * v 1 * u 2 + u 0 * u 1 * v 2) * Polynomial.X ^ 2 +
         Polynomial.C (u 0 * v 1 * v 2 + v 0 * u 1 * v 2 + v 0 * v 1 * u 2) * Polynomial.X ^ 1 -
         Polynomial.C (v 0 * v 1 * v 2) * Polynomial.X ^ 0)).coeff (3 - j) := fun j hj ↦ by
    rw [← hS₃_coeff j hj, hprod_exp, hpoly3]
  have hM0 : M (p + 0) = c * (u 0 * u 1 * u 2) := by
    have h := hM_coeff 0 (by omega); simp only [Nat.sub_zero, Polynomial.coeff_C_mul,
      Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one,
      pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one] at h; norm_num at h; exact h
  have hM1 : M (p + 1) = c * (v 0 * u 1 * u 2 + u 0 * v 1 * u 2 + u 0 * u 1 * v 2) / 3 := by
    have h := hM_coeff 1 (by omega); simp only [show 3 - 1 = 2 by omega, Polynomial.coeff_C_mul,
      Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, pow_one, Nat.choose_one_right, Nat.cast_ofNat] at h
    norm_num at h; linarith
  have hM2 : M (p + 2) = c * (u 0 * v 1 * v 2 + v 0 * u 1 * v 2 + v 0 * v 1 * u 2) / 3 := by
    have h := hM_coeff 2 (by omega); simp only [show 3 - 2 = 1 by omega, Polynomial.coeff_C_mul,
      Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow] at h
    norm_num at h; linarith
  have hM3 : M (p + 3) = c * (v 0 * v 1 * v 2) := by
    have h := hM_coeff 3 le_rfl; simp only [Nat.sub_self, Polynomial.coeff_C_mul,
      Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Nat.choose_self, Nat.cast_one] at h; norm_num at h; linarith
  have hS_km1 : binomSymmMean α s (k - 1) x = M (p + 1) + α * M (p + 0) := by
    have hrec := binomSymmMean_succ_left α t (k - 2) x
    rw [show t + 1 = s by omega, show k - 2 + 1 = k - 1 by omega] at hrec; dsimp only [M]
    rw [show p + 1 + t = k - 1 by omega, show p + 0 + t = k - 2 by omega]; exact hrec
  have hS_k : binomSymmMean α s k x = M (p + 2) + α * M (p + 1) := by
    have hrec := binomSymmMean_succ_left α t (k - 1) x
    rw [show t + 1 = s by omega, show k - 1 + 1 = k by omega] at hrec
    dsimp only [M]; rw [show p + 2 + t = k by omega, show p + 1 + t = k - 1 by omega]; exact hrec
  have hS_k1 : binomSymmMean α s (k + 1) x = M (p + 3) + α * M (p + 2) := by
    have hrec := binomSymmMean_succ_left α t k x; rw [show t + 1 = s by omega] at hrec
    dsimp only [M]; rw [show p + 3 + t = k + 1 by omega, show p + 2 + t = k by omega]; exact hrec
  refine ⟨c, u, v, hc, huv, by rw [hS_km1, hM1, hM0], by rw [hS_k, hM2, hM1],
    by rw [hS_k1, hM3, hM2], fun hcoinc ↦ ?_⟩
  by_cases hu0 : u 0 = 0
  · right; have hv0 : v 0 ≠ 0 := (huv 0).resolve_left (not_not.mpr hu0)
    have hu1 : u 1 = 0 :=
      (mul_eq_zero.mp (by have h := hcoinc 0 1; rwa [hu0, mul_zero] at h)).resolve_left hv0
    have hu2 : u 2 = 0 :=
      (mul_eq_zero.mp (by have h := hcoinc 0 2; rwa [hu0, mul_zero] at h)).resolve_left hv0
    rw [hS_k, hS_km1, hM2, hM1, hM0, hu0, hu1, hu2]; simp
  · by_cases hv0 : v 0 = 0
    · right; have hv1 : v 1 = 0 :=
        (mul_eq_zero.mp (by have h := hcoinc 1 0; rwa [hv0, zero_mul] at h)).resolve_right hu0
      have hv2 : v 2 = 0 :=
        (mul_eq_zero.mp (by have h := hcoinc 2 0; rwa [hv0, zero_mul] at h)).resolve_right hu0
      rw [hS_k, hS_k1, hM3, hM2, hM1, hv0, hv1, hv2]; simp
    · set γ : ℝ := v 0 / u 0; have hγ_ne0 : γ ≠ 0 := div_ne_zero hv0 hu0
      have hu_ne : ∀ r : Fin 3, u r ≠ 0 := fun r hr0 ↦ by
        have h := hcoinc r 0; rw [hr0, mul_zero] at h
        exact (huv r).elim (· hr0) fun hvr ↦ hvr ((mul_eq_zero.mp h).resolve_right hu0)
      have hv_eq : ∀ r : Fin 3, v r = γ * u r := fun r ↦ by
        calc v r = (v r * u 0) / u 0 := (mul_div_cancel_right₀ (v r) hu0).symm
          _ = (v 0 * u r) / u 0 := by rw [hcoinc r 0]
          _ = γ * u r := by dsimp [γ]; ring
      by_cases hγα : γ = -α
      · right; refine ⟨by rw [hS_k, hM2, hM1, hv_eq 0, hv_eq 1, hv_eq 2, hγα]; ring,
          by rw [hS_km1, hM1, hM0, hv_eq 0, hv_eq 1, hv_eq 2, hγα]; ring⟩
      · left
        have hdx_S₃ : dehomogX S₃ =
            Polynomial.C (c * (u 0 * u 1 * u 2)) * (Polynomial.X - Polynomial.C γ) ^ 3 := by
          rw [hprod_exp, Fin.prod_univ_three]
          have hrw : ∀ r : Fin 3, Polynomial.C (u r) * Polynomial.X - Polynomial.C (v r) =
              Polynomial.C (u r) * (Polynomial.X - Polynomial.C γ) := fun r ↦ by
            rw [hv_eq r, Polynomial.C_mul, mul_sub]; ring
          rw [hrw 0, hrw 1, hrw 2]; simp only [Polynomial.C_mul]; ring
        have hcu_ne : c * (u 0 * u 1 * u 2) ≠ 0 :=
          mul_ne_zero hc (mul_ne_zero (mul_ne_zero (hu_ne 0) (hu_ne 1)) (hu_ne 2))
        have hrm_G : (dehomogX ((MvPolynomial.pderiv 0)^[m - p - 3]
            ((MvPolynomial.pderiv 1)^[p] H))).rootMultiplicity γ = 3 := by
          rw [hG_eq, dehomogX_mul, dehomogX_C, Polynomial.rootMultiplicity_C_mul hc₀_ne,
            hdx_S₃, Polynomial.rootMultiplicity_C_mul hcu_ne,
            Polynomial.rootMultiplicity_X_sub_C_pow]
        have hrm_H := hH_rr.rootMultiplicity_add_of_iterate_pderiv (i := m - p - 3) (j := p)
          (by omega) hG_ne (Or.inr hγ_ne0) (by omega)
        have hrm_F : (dehomogX ((dirDeriv α)^[t] (homogProdPoly x))).rootMultiplicity γ = m := by
          rw [hF_eq, dehomogX_mul, dehomogX_C, Polynomial.rootMultiplicity_C_mul hdesc_ne]; omega
        have hup : ∀ q ≤ t,
            (dehomogX ((dirDeriv α)^[t - q] (homogProdPoly x))).rootMultiplicity γ = m + q := by
          intro q; induction q with
          | zero => simpa using hrm_F
          | succ q ih =>
            intro hqt; have hprev := ih (by omega)
            have hstep_eq : (dirDeriv α)^[t - q] (homogProdPoly x) =
                dirDeriv α ((dirDeriv α)^[t - (q + 1)] (homogProdPoly x)) := by
              rw [show t - q = (t - (q + 1)) + 1 by omega, Function.iterate_succ_apply']
            have hd_ne :
                dirDeriv α ((dirDeriv α)^[t - (q + 1)] (homogProdPoly x)) ≠ 0 := fun h0 ↦ by
              rw [hstep_eq, h0, dehomogX_zero, Polynomial.rootMultiplicity_zero] at hprev; omega
            have hrr_sub := (isRealRootedHomogeneous_homogProdPoly x).iterate_dirDeriv_of_ne_zero
              α (t - (q + 1)) (fun h0 ↦ hd_ne (by rw [h0, dirDeriv_zero]))
            have hsucc := rootMultiplicity_eq_succ_of_dirDeriv hrr_sub hγα hd_ne
              (by rw [← hstep_eq, hprev]; omega)
            rw [← hstep_eq, hprev] at hsucc; omega
        have hrm_n : (dehomogX (homogProdPoly x)).rootMultiplicity γ = n := by
          have h := hup t le_rfl; rw [Nat.sub_self, Function.iterate_zero_apply] at h
          dsimp only [m, t] at h; omega
        rw [show dehomogX (homogProdPoly x) = ∏ r : Fin n, (Polynomial.X - Polynomial.C (x r)) by
            simp [homogProdPoly_def, dehomogX_prod],
          rootMultiplicity_prod_finset Finset.univ _
            (fun r _ ↦ Polynomial.X_sub_C_ne_zero (x r))] at hrm_n
        have hall_γ : ∀ r : Fin n, x r = γ := by
          classical
          intro r; by_contra hr_ne
          have hlt : ∑ r' : Fin n, (Polynomial.X - Polynomial.C (x r')).rootMultiplicity γ <
              ∑ _r' : Fin n, 1 := by
            refine Finset.sum_lt_sum (fun r' _ ↦ ?_) ⟨r, Finset.mem_univ r, ?_⟩
            · rw [Polynomial.rootMultiplicity_X_sub_C]; split_ifs <;> omega
            · rw [Polynomial.rootMultiplicity_X_sub_C]; simp [Ne.symm hr_ne]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            mul_one] at hlt; omega
        intro i j; rw [hall_γ i, hall_γ j]

/-- Theorem 5 (`\label{th5}`, `\eqref{e1.8}`): Newton-type inequality for the `(s + 1)`-term
binomial symmetric mean operator `S_{k; s}(x)` for all `1 ≤ s`, `s + 1 ≤ k ≤ n - 1`, and
`x : Fin n → ℝ`. -/
theorem binomSymmMean_mul_le_sq (α : ℝ) {s k n : ℕ} (hs : 1 ≤ s) (hsk : s + 1 ≤ k)
    (hkn : k + 1 ≤ n) (x : Fin n → ℝ) :
    binomSymmMean α s (k - 1) x * binomSymmMean α s (k + 1) x ≤ binomSymmMean α s k x ^ 2 := by
  by_cases hne : ∃ j ≤ 3, binomSymmMean α (s - 1) (k - 2 + j) x ≠ 0
  · obtain ⟨c, u, v, _, _, hkm1, hk0, hk1, _⟩ :=
      exists_cubic_roots_of_binomSymmMean α hs hsk hkn hne
    have hid := three_roots_newton_identity α c u v; dsimp only at hid
    rw [hkm1, hk0, hk1]
    have hnonneg : 0 ≤ c ^ 2 * ((v 0 * u 1 - v 1 * u 0) ^ 2 * (v 2 + α * u 2) ^ 2 +
        (v 0 * u 2 - v 2 * u 0) ^ 2 * (v 1 + α * u 1) ^ 2 +
        (v 1 * u 2 - v 2 * u 1) ^ 2 * (v 0 + α * u 0) ^ 2) := by positivity
    linarith
  · push Not at hne
    have h0 : binomSymmMean α (s - 1) (k - 2) x = 0 := by simpa using hne 0 (by omega)
    have h1 : binomSymmMean α (s - 1) (k - 1) x = 0 := by
      simpa [show k - 2 + 1 = k - 1 by omega] using hne 1 (by omega)
    have h2 : binomSymmMean α (s - 1) k x = 0 := by
      simpa [show k - 2 + 2 = k by omega] using hne 2 (by omega)
    have hS1 : binomSymmMean α s (k - 1) x = 0 := by
      have hrec := binomSymmMean_succ_left α (s - 1) (k - 2) x
      rw [show s - 1 + 1 = s by omega, show k - 2 + 1 = k - 1 by omega] at hrec
      rw [hrec, h1, h0]; ring
    have hS2 : binomSymmMean α s k x = 0 := by
      have hrec := binomSymmMean_succ_left α (s - 1) (k - 1) x
      rw [show s - 1 + 1 = s by omega, show k - 1 + 1 = k by omega] at hrec
      rw [hrec, h2, h1]; ring
    rw [hS1, hS2]; norm_num

private lemma exists_two_roots_eq_neg_mul {α : ℝ} {u v : Fin 3 → ℝ}
    (huv : ∀ r, u r ≠ 0 ∨ v r ≠ 0) (hnot_coinc : ¬ ∀ r₁ r₂ : Fin 3, v r₁ * u r₂ = v r₂ * u r₁)
    (h01 : (v 0 * u 1 - v 1 * u 0) * (v 2 + α * u 2) = 0)
    (h02 : (v 0 * u 2 - v 2 * u 0) * (v 1 + α * u 1) = 0)
    (h12 : (v 1 * u 2 - v 2 * u 1) * (v 0 + α * u 0) = 0) :
    (v 0 + α * u 0 = 0 ∧ v 1 + α * u 1 = 0) ∨ (v 0 + α * u 0 = 0 ∧ v 2 + α * u 2 = 0) ∨
    (v 1 + α * u 1 = 0 ∧ v 2 + α * u 2 = 0) := by
  have step : ∀ {a b d : Fin 3}, (v a * u b - v b * u a) * (v d + α * u d) = 0 →
      (v a * u d - v d * u a) * (v b + α * u b) = 0 → v a * u b ≠ v b * u a →
      (v a + α * u a = 0 ∧ v d + α * u d = 0) ∨ (v b + α * u b = 0 ∧ v d + α * u d = 0) := by
    intro a b d hab had hne_ab
    have hd : v d + α * u d = 0 := (mul_eq_zero.mp hab).resolve_left (sub_ne_zero.mpr hne_ab)
    have hud : u d ≠ 0 := fun hu0 ↦ (huv d).elim (· hu0) fun hv0 ↦
      hv0 (by rw [hu0, mul_zero, add_zero] at hd; exact hd)
    rw [show v a * u d - v d * u a = u d * (v a + α * u a) by linear_combination -u a * hd] at had
    rcases mul_eq_zero.mp had with h1 | hb
    · exact Or.inl ⟨(mul_eq_zero.mp h1).resolve_left hud, hd⟩
    · exact Or.inr ⟨hb, hd⟩
  by_cases d01 : v 0 * u 1 = v 1 * u 0
  · by_cases d02 : v 0 * u 2 = v 2 * u 0
    · exfalso; apply hnot_coinc; intro r₁ r₂
      have d12 : v 1 * u 2 = v 2 * u 1 := by
        by_cases hu0 : u 0 = 0
        · have hv0 : v 0 ≠ 0 := (huv 0).resolve_left (not_not.mpr hu0)
          rw [hu0, mul_zero, add_zero] at h12
          exact sub_eq_zero.mp ((mul_eq_zero.mp h12).resolve_right hv0)
        · have hmul0 : (v 1 * u 2 - v 2 * u 1) * u 0 = 0 := by
            calc _ = (v 1 * u 0) * u 2 - (v 2 * u 0) * u 1 := by ring
              _ = (v 0 * u 1) * u 2 - (v 0 * u 2) * u 1 := by rw [← d01, ← d02]
              _ = 0 := by ring
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right hu0)
      fin_cases r₁ <;> fin_cases r₂ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        first | exact d01 | exact d01.symm | exact d02 | exact d02.symm | exact d12 | exact d12.symm
    · rcases step h02 h01 d02 with ⟨h0, h1⟩ | ⟨h2, h1⟩
      · exact Or.inl ⟨h0, h1⟩
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
  · rcases step h01 h02 d01 with ⟨h0, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h0, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)

/-- Exact equality characterization in Theorem 5 (`\label{th5}`, `\eqref{e1.9}`): for `1 ≤ s`,
`s + 1 ≤ k ≤ n - 1`, `S_{k - 1; s}(x) S_{k + 1; s}(x) = S_{k; s}(x)^2` holds if and only if all
coordinates of `x` are equal, both sides vanish simultaneously, or
`S_{k; s}(x) / S_{k - 1; s}(x) = S_{k + 1; s}(x) / S_{k; s}(x) = -α`. -/
theorem binomSymmMean_mul_eq_sq_iff (α : ℝ) {s k n : ℕ} (hs : 1 ≤ s) (hsk : s + 1 ≤ k)
    (hkn : k + 1 ≤ n) (x : Fin n → ℝ) :
    binomSymmMean α s (k - 1) x * binomSymmMean α s (k + 1) x = binomSymmMean α s k x ^ 2 ↔
      (∀ i j : Fin n, x i = x j) ∨
        (binomSymmMean α s k x = 0 ∧
          binomSymmMean α s (k - 1) x * binomSymmMean α s (k + 1) x = 0) ∨
        (binomSymmMean α s (k - 1) x ≠ 0 ∧ binomSymmMean α s k x ≠ 0 ∧
          binomSymmMean α s k x / binomSymmMean α s (k - 1) x = -α ∧
          binomSymmMean α s (k + 1) x / binomSymmMean α s k x = -α) := by
  constructor
  · intro heq
    by_cases hne : ∃ j ≤ 3, binomSymmMean α (s - 1) (k - 2 + j) x ≠ 0
    · obtain ⟨c, u, v, hc, huv, hkm1, hk0, hk1, hrig⟩ :=
        exists_cubic_roots_of_binomSymmMean α hs hsk hkn hne
      have hid := three_roots_newton_identity α c u v; dsimp only at hid
      rw [← hkm1, ← hk0, ← hk1, heq, sub_self, mul_zero] at hid
      have hsum0 : (v 0 * u 1 - v 1 * u 0) ^ 2 * (v 2 + α * u 2) ^ 2 +
          (v 0 * u 2 - v 2 * u 0) ^ 2 * (v 1 + α * u 1) ^ 2 +
          (v 1 * u 2 - v 2 * u 1) ^ 2 * (v 0 + α * u 0) ^ 2 = 0 :=
        (mul_eq_zero.mp hid.symm).resolve_left (pow_ne_zero 2 hc)
      by_cases hcoinc : ∀ r₁ r₂ : Fin 3, v r₁ * u r₂ = v r₂ * u r₁
      · rcases hrig hcoinc with hconst | hzero
        · exact Or.inl hconst
        · exact Or.inr (Or.inl hzero)
      · right
        have h12_sum := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp hsum0
        have h01_sum := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp h12_sum.1
        have ht0 : (v 0 * u 1 - v 1 * u 0) * (v 2 + α * u 2) = 0 :=
          sq_eq_zero_iff.mp (by linear_combination h01_sum.1)
        have ht1 : (v 0 * u 2 - v 2 * u 0) * (v 1 + α * u 1) = 0 :=
          sq_eq_zero_iff.mp (by linear_combination h01_sum.2)
        have ht2 : (v 1 * u 2 - v 2 * u 1) * (v 0 + α * u 0) = 0 :=
          sq_eq_zero_iff.mp (by linear_combination h12_sum.2)
        have hratios : binomSymmMean α s k x = -α * binomSymmMean α s (k - 1) x ∧
            binomSymmMean α s (k + 1) x = -α * binomSymmMean α s k x := by
          rw [hkm1, hk0, hk1]
          rcases exists_two_roots_eq_neg_mul huv hcoinc ht0 ht1 ht2 with
            ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
          · rw [show v 0 = -α * u 0 by linarith, show v 1 = -α * u 1 by linarith]
            constructor <;> ring
          · rw [show v 0 = -α * u 0 by linarith, show v 2 = -α * u 2 by linarith]
            constructor <;> ring
          · rw [show v 1 = -α * u 1 by linarith, show v 2 = -α * u 2 by linarith]
            constructor <;> ring
        by_cases hSk0 : binomSymmMean α s k x = 0
        · exact Or.inl ⟨hSk0, by rw [heq, hSk0]; norm_num⟩
        · right
          have hSkm1_ne : binomSymmMean α s (k - 1) x ≠ 0 := fun h0 ↦
            hSk0 (by rw [hratios.1, h0, mul_zero])
          exact ⟨hSkm1_ne, hSk0, div_eq_of_eq_mul hSkm1_ne hratios.1,
            div_eq_of_eq_mul hSk0 hratios.2⟩
    · push Not at hne
      have h0 : binomSymmMean α (s - 1) (k - 2) x = 0 := by simpa using hne 0 (by omega)
      have h1 : binomSymmMean α (s - 1) (k - 1) x = 0 := by
        simpa [show k - 2 + 1 = k - 1 by omega] using hne 1 (by omega)
      have h2 : binomSymmMean α (s - 1) k x = 0 := by
        simpa [show k - 2 + 2 = k by omega] using hne 2 (by omega)
      have hS1 : binomSymmMean α s (k - 1) x = 0 := by
        have hrec := binomSymmMean_succ_left α (s - 1) (k - 2) x
        rw [show s - 1 + 1 = s by omega, show k - 2 + 1 = k - 1 by omega] at hrec
        rw [hrec, h1, h0]; ring
      have hS2 : binomSymmMean α s k x = 0 := by
        have hrec := binomSymmMean_succ_left α (s - 1) (k - 1) x
        rw [show s - 1 + 1 = s by omega, show k - 1 + 1 = k by omega] at hrec
        rw [hrec, h2, h1]; ring
      exact Or.inr (Or.inl ⟨hS2, by rw [hS1, zero_mul]⟩)
  · rintro (hconst | ⟨hS0, hprod0⟩ | ⟨hkm1_ne, hk0_ne, hr1, hr2⟩)
    · set i₀ : Fin n := ⟨0, by omega⟩
      have hx_eq : x = fun _ : Fin n ↦ x i₀ := funext fun j ↦ hconst j i₀
      rw [hx_eq, binomSymmMean_const α (by omega : s ≤ k - 1) (by omega),
        binomSymmMean_const α (by omega : s ≤ k + 1) hkn,
        binomSymmMean_const α (by omega : s ≤ k) (by omega)]
      calc (x i₀ + α) ^ s * x i₀ ^ (k - 1 - s) * ((x i₀ + α) ^ s * x i₀ ^ (k + 1 - s))
          = ((x i₀ + α) ^ s) ^ 2 * (x i₀ ^ (k - 1 - s) * x i₀ ^ (k + 1 - s)) := by ring
        _ = ((x i₀ + α) ^ s * x i₀ ^ (k - s)) ^ 2 := by
            rw [← pow_add, show k - 1 - s + (k + 1 - s) = (k - s) * 2 by omega, pow_mul]; ring
    · rw [hprod0, hS0]; norm_num
    · rw [(div_eq_iff hk0_ne).mp hr2, (div_eq_iff hkm1_ne).mp hr1]; ring

/-- Remark after Theorem 5 (`lines 330–334`): if `n - s` coordinates of `x` outside a subset `T` of
cardinality `s` equal `-α`, and `S_{k - 1; s}(x)` and `S_{k; s}(x)` are nonzero (`1 ≤ s`,
`s + 1 ≤ k ≤ n - 1`), then `S_{k; s}(x) / S_{k - 1; s}(x) = S_{k + 1; s}(x) / S_{k; s}(x) = -α`. -/
theorem binomSymmMean_remark_collapsed_ratio (α : ℝ) {s k n : ℕ} (hs : 1 ≤ s) (hsk : s + 1 ≤ k)
    (hkn : k + 1 ≤ n) {T : Finset (Fin n)} (hT : T.card = s) {x : Fin n → ℝ}
    (hx : ∀ i ∉ T, x i = -α) (hkm1 : binomSymmMean α s (k - 1) x ≠ 0)
    (hk : binomSymmMean α s k x ≠ 0) :
    binomSymmMean α s k x / binomSymmMean α s (k - 1) x = -α ∧
      binomSymmMean α s (k + 1) x / binomSymmMean α s k x = -α := by
  have hekm1 := binomSymmMean_eq_of_compl_eq_neg α (by omega : s ≤ k - 1) (by omega) hT hx
  have hek := binomSymmMean_eq_of_compl_eq_neg α (by omega : s ≤ k) (by omega) hT hx
  have hek1 := binomSymmMean_eq_of_compl_eq_neg α (by omega : s ≤ k + 1) hkn hT hx
  have hr1 : binomSymmMean α s k x = (-α) * binomSymmMean α s (k - 1) x := by
    rw [hek, hekm1, show k - s = k - 1 - s + 1 by omega, pow_succ]; ring
  have hr2 : binomSymmMean α s (k + 1) x = (-α) * binomSymmMean α s k x := by
    rw [hek1, hek, show k + 1 - s = k - s + 1 by omega, pow_succ]; ring
  exact ⟨div_eq_of_eq_mul hkm1 hr1, div_eq_of_eq_mul hk hr2⟩

private lemma choose_mul_choose_symm_le (s b i : ℕ) (hi1 : 1 ≤ i) (hib : 2 * i ≤ b + 1) :
    Nat.choose s (i - 1) * Nat.choose s (b - i + 1) ≤ Nat.choose s i * Nat.choose s (b - i) := by
  by_cases hbi_s : s < b - i + 1
  · rw [Nat.choose_eq_zero_of_lt hbi_s, mul_zero]; exact Nat.zero_le _
  · by_cases his : s < i
    · omega
    · have h1 := Nat.choose_succ_right_eq s (i - 1)
      have h2 := Nat.choose_succ_right_eq s (b - i)
      rw [show i - 1 + 1 = i by omega] at h1
      have hmul :
          (Nat.choose s (i - 1) * Nat.choose s (b - i + 1)) * ((s - (i - 1)) * (b - i + 1)) =
          (Nat.choose s i * Nat.choose s (b - i)) * (i * (s - (b - i))) := by
        calc _ = (Nat.choose s (i - 1) * (s - (i - 1))) *
              (Nat.choose s (b - i + 1) * (b - i + 1)) := by ring
          _ = (Nat.choose s i * i) * (Nat.choose s (b - i) * (s - (b - i))) := by rw [← h1, h2]
          _ = _ := by ring
      have hfactor : i * (s - (b - i)) ≤ (s - (i - 1)) * (b - i + 1) := by
        have hb1 : b - i ≤ s := by omega
        have hib' : i ≤ b := by omega
        have hi_sub : i - 1 ≤ s := by omega
        have hi_s : i ≤ s := by omega
        zify [hb1, hib', hi1, hi_sub, hi_s]
        have hid : ((s : ℤ) - (i - 1)) * (b - i + 1) - (i : ℤ) * (s - (b - i)) =
            ((b : ℤ) + 1 - 2 * i) * (s + 1) := by ring
        have hib_z : (2 : ℤ) * i ≤ b + 1 := by exact_mod_cast hib
        nlinarith
      exact Nat.le_of_mul_le_mul_right
        (hmul ▸ Nat.mul_le_mul_left (Nat.choose s i * Nat.choose s (b - i)) hfactor)
        (Nat.mul_pos (by omega) (by omega))

private lemma sum_Icc_anti_pair_nonneg {L R M : ℕ} (hLR : L ≤ R) (hsum : L + R = M)
    (d E : ℕ → ℝ) (hd_anti : ∀ j ∈ Finset.Icc L R, d (M - j) = -d j)
    (hprod : ∀ j ∈ Finset.Icc L R, 2 * j ≤ M → 0 ≤ d j * (E j - E (M - j))) :
    0 ≤ ∑ j ∈ Finset.Icc L R, d j * E j := by
  have hrefl : ∑ j ∈ Finset.Icc L R, d (M - j) * E (M - j) = ∑ j ∈ Finset.Icc L R, d j * E j := by
    refine Finset.sum_bij (fun j _ ↦ M - j) (fun j hj ↦ ?_)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega)
      (fun j hj ↦ ⟨M - j, ?_, by have := Finset.mem_Icc.mp hj; omega⟩) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_Icc] at hj ⊢; omega
    · simp only [Finset.mem_Icc] at hj ⊢; omega
  have h2 : 2 * ∑ j ∈ Finset.Icc L R, d j * E j =
      ∑ j ∈ Finset.Icc L R, (d j * E j + d (M - j) * E (M - j)) := by
    rw [two_mul, Finset.sum_add_distrib, ← hrefl]
  have hp : ∀ j ∈ Finset.Icc L R, 0 ≤ d j * E j + d (M - j) * E (M - j) := fun j hj ↦ by
    have hj_mem := Finset.mem_Icc.mp hj
    rw [show d j * E j + d (M - j) * E (M - j) = d j * (E j - E (M - j)) by rw [hd_anti j hj]; ring]
    rcases le_or_gt (2 * j) M with hj2 | hj2
    · exact hprod j hj hj2
    · have h1 := hprod (M - j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
      rw [hd_anti j hj, show M - (M - j) = j by omega] at h1
      linarith [show d j * (E j - E (M - j)) = (-d j) * (E (M - j) - E j) by ring]
  linarith [Finset.sum_nonneg hp]

private lemma prod_poly_range_eq_sum_coeff (A B : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) (α : ℝ)
    (f g : ℕ → ℝ) :
    (∑ i ∈ Finset.range A, f i * α ^ i) * (∑ j ∈ Finset.range B, g j * α ^ j) =
      ∑ b ∈ Finset.range (A + B - 1),
        (∑ p ∈ Finset.Icc (b + 1 - B) (min b (A - 1)), f p * g (b - p)) * α ^ b := by
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have h1 : ∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B, (f i * α ^ i) * (g j * α ^ j) =
      ∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B,
        ∑ b ∈ Finset.range (A + B - 1), (if i + j = b then f i * g j else 0) * α ^ b := by
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hj
    rw [Finset.sum_eq_single (i + j) (fun b _ hne ↦ by simp [hne.symm])
      (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)]
    simp [pow_add]; ring
  rw [h1]; simp_rw [Finset.sum_comm (s := Finset.range B) (t := Finset.range (A + B - 1))]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [Finset.sum_mul]
  have hinner : ∀ i ∈ Finset.range A,
      (∑ j ∈ Finset.range B, if i + j = b then f i * g j else 0) =
      if i ≤ b ∧ b - i < B then f i * g (b - i) else 0 := fun i _ ↦ by
    by_cases h : i ≤ b ∧ b - i < B
    · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd h hnot), Finset.sum_eq_single (b - i)
        (fun j hj hne ↦ by
          have := Finset.mem_range.mp hj; by_cases hij : i + j = b
          · exfalso; exact hne (by omega)
          · simp [hij])
        (fun hnot ↦ absurd (Finset.mem_range.mpr h.2) hnot)]
      simp [Nat.add_sub_of_le h.1]
    · rw [ite_eq_right_iff.mpr (fun hyes ↦ absurd hyes h), Finset.sum_eq_zero fun j hj ↦ by
        have := Finset.mem_range.mp hj; by_cases hij : i + j = b
        · exfalso; exact h ⟨by omega, by omega⟩
        · simp [hij]]
  simp_rw [← Finset.sum_mul]; rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  congr 1; congr 1; ext p; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega

/-- Lower-index log-concavity (`\eqref{e3.8}`, `lines 962–1033`): for `1 ≤ k ≤ s`, `k + 1 ≤ n`,
`0 ≤ α`, and `E_1(x), …, E_s(x) ≥ 0`, we have
`S_{k - 1; s}(x) S_{k + 1; s}(x) ≤ S_{k; s}(x)^2`. -/
theorem binomSymmMean_low_mul_le_sq (α : ℝ) {s k n : ℕ} (_hs : 1 ≤ s) (hk1 : 1 ≤ k) (hks : k ≤ s)
    (_hkn : k + 1 ≤ n) (hα : 0 ≤ α) (x : Fin n → ℝ)
    (hnonneg : ∀ r, 1 ≤ r → r ≤ s → 0 ≤ elemSymmMean r x) :
    binomSymmMean α s (k - 1) x * binomSymmMean α s (k + 1) x ≤ binomSymmMean α s k x ^ 2 := by
  let f : ℕ → ℕ → ℝ := fun m i ↦ (Nat.choose s i : ℝ) * elemSymmMean (m - i) x
  have hSk : binomSymmMean α s k x = ∑ i ∈ Finset.range (k + 1), f k i * α ^ i := by
    rw [binomSymmMean_def]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [f]; ring
  have hSkm1 : binomSymmMean α s (k - 1) x = ∑ i ∈ Finset.range k, f (k - 1) i * α ^ i := by
    rw [binomSymmMean_def, show k - 1 + 1 = k by omega]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [f]; ring
  have hSk1 : binomSymmMean α s (k + 1) x = ∑ i ∈ Finset.range (k + 2), f (k + 1) i * α ^ i := by
    rw [binomSymmMean_def]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [f]; ring
  rw [hSk, sq, hSkm1, hSk1,
    prod_poly_range_eq_sum_coeff (k + 1) (k + 1) (by omega) (by omega) α (f k) (f k),
    prod_poly_range_eq_sum_coeff k (k + 2) (by omega) (by omega) α (f (k - 1)) (f (k + 1)),
    show k + (k + 2) - 1 = k + 1 + (k + 1) - 1 by omega]
  refine Finset.sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_right ?_ (pow_nonneg hα b)
  have hb_le : b ≤ 2 * k := by have := Finset.mem_range.mp hb; omega
  simp only [Nat.add_sub_cancel]
  let c₀ : ℕ → ℝ := fun j ↦
    if j = b + 1 then 0 else (Nat.choose s j : ℝ) * (Nat.choose s (b - j) : ℝ)
  let c₁ : ℕ → ℝ := fun j ↦
    if j = 0 then 0 else (Nat.choose s (j - 1) : ℝ) * (Nat.choose s (b + 1 - j) : ℝ)
  let d : ℕ → ℝ := fun j ↦ c₀ j - c₁ j
  let E : ℕ → ℝ := fun j ↦ elemSymmMean (k - j) x * elemSymmMean (k + j - b) x
  have hd_anti : ∀ j, j ≤ b + 1 → d (b + 1 - j) = -d j := fun j hjb ↦ by
    dsimp only [d, c₀, c₁]
    rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj1; · simp
    · rcases eq_or_lt_of_le hjb with rfl | hjb1; · simp
      · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
          ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
          show b - (b + 1 - j) = j - 1 by omega, show b + 1 - j - 1 = b - j by omega,
          show b + 1 - (b + 1 - j) = j by omega]; ring
  have hd_nonneg : ∀ j, 2 * j ≤ b + 1 → 0 ≤ d j := fun j hj ↦ by
    dsimp only [d, c₀, c₁]
    rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj1; · simp
    · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        show b + 1 - j = b - j + 1 by omega]
      have hreal : ((Nat.choose s (j - 1) : ℝ) * (Nat.choose s (b - j + 1) : ℝ)) ≤
          (Nat.choose s j : ℝ) * (Nat.choose s (b - j) : ℝ) := by
        exact_mod_cast choose_mul_choose_symm_le s b j hj1 hj
      linarith
  have hE_nonneg : ∀ r, r ≤ s → 0 ≤ elemSymmMean r x := fun r hrs ↦ by
    rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr1; · simp
    · exact hnonneg r hr1 hrs
  have hprod_ge : ∀ j, b + 1 ≤ k + j → j ≤ k → 2 * j ≤ b + 1 →
      0 ≤ d j * (E j - E (b + 1 - j)) := fun j hbk hjk hj2 ↦ by
    rcases eq_or_lt_of_le hj2 with hj2_eq | hj2_lt
    · rw [show b + 1 - j = j by omega, sub_self, mul_zero]
    · have hEc := elemSymmMean_mul_ge_of_nonneg (a := k + j - b) (c := k - j) (s := s)
        (by omega) (by omega) (by omega) hnonneg
      dsimp only [E]; rw [show k - (b + 1 - j) = k + j - b - 1 by omega,
        show k + (b + 1 - j) - b = k - j + 1 by omega]
      exact mul_nonneg (hd_nonneg j hj2) (by linarith)
  rcases eq_or_lt_of_le (Nat.zero_le b) with rfl | hb1
  · simp only [zero_add, le_add_iff_nonneg_left, zero_le, Nat.sub_eq_zero_of_le, inf_of_le_left,
      Finset.Icc_self, zero_tsub, Finset.sum_singleton, f, Nat.choose_zero_right, Nat.cast_one,
      Nat.sub_zero, one_mul]
    rw [← sq]
    exact elemSymmMean_mul_le_sq hk1 x
  · rcases lt_trichotomy b k with hbk | hbk_eq | hkb
    · rw [show Finset.Icc (b + 1 - (k + 1)) (min b k) = Finset.range (b + 1) by ext j; simp; omega,
        show Finset.Icc (b + 1 - (k + 2)) (min b (k - 1)) = Finset.range (b + 1) by
          ext j; simp; omega]
      have hL1 : ∑ j ∈ Finset.range (b + 1), f k j * f k (b - j) =
          ∑ j ∈ Finset.range (b + 2), c₀ j * E j := by
        rw [Finset.sum_range_succ _ (b + 1), show c₀ (b + 1) = 0 by simp [c₀], zero_mul, add_zero]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); dsimp [f, c₀, E]
        rw [ite_eq_right_iff.mpr (by omega), show k - (b - j) = k + j - b by omega]; ring
      have hL2 : ∑ p ∈ Finset.range (b + 1), f (k - 1) p * f (k + 1) (b - p) =
          ∑ j ∈ Finset.range (b + 2), c₁ j * E j := by
        rw [Finset.sum_range_succ' _ (b + 1), show c₁ 0 = 0 by simp [c₁], zero_mul, add_zero]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        rw [show c₁ (p + 1) = (Nat.choose s p : ℝ) * (Nat.choose s (b - p) : ℝ) by
          dsimp only [c₁]; rw [ite_eq_right_iff.mpr (by omega),
            Nat.add_sub_cancel, Nat.succ_sub_succ_eq_sub]]
        dsimp [f, E]; rw [show k - (p + 1) = k - 1 - p by omega,
          show k + (p + 1) - b = k + 1 - (b - p) by omega]; ring
      rw [← sub_nonneg, hL1, hL2, ← Finset.sum_sub_distrib]; simp_rw [← sub_mul]
      rw [show Finset.range (b + 2) = Finset.Icc 0 (b + 1) by
        ext j; simp only [Finset.mem_range, Finset.mem_Icc]; omega]
      exact sum_Icc_anti_pair_nonneg (Nat.zero_le _) (zero_add _) d E
        (fun j hj ↦ hd_anti j (Finset.mem_Icc.mp hj).2)
        (fun j hj hj2 ↦ hprod_ge j (by omega) (by have := Finset.mem_Icc.mp hj; omega) hj2)
    · subst b
      rw [show Finset.Icc (k + 1 - (k + 1)) (min k k) = Finset.range (k + 1) by ext j; simp,
        show Finset.Icc (k + 1 - (k + 2)) (min k (k - 1)) = Finset.range k by ext j; simp; omega,
        Finset.sum_range_succ _ k]
      have htail : 0 ≤ f k k * f k (k - k) := by
        simp only [f, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul,
          elemSymmMean_zero, mul_one]
        exact mul_nonneg (Nat.cast_nonneg _) (hE_nonneg k hks)
      let dk : ℕ → ℝ := fun i ↦ (Nat.choose s i : ℝ) * (Nat.choose s (k - i) : ℝ) -
        (Nat.choose s (k - 1 - i) : ℝ) * (Nat.choose s (i + 1) : ℝ)
      let Ek : ℕ → ℝ := fun i ↦ elemSymmMean i x * elemSymmMean (k - i) x
      have hsum_k : 0 ≤ ∑ i ∈ Finset.range k,
          (f k i * f k (k - i) - f (k - 1) i * f (k + 1) (k - i)) := by
        rw [show Finset.range k = Finset.Icc 0 (k - 1) by
          ext j; simp only [Finset.mem_range, Finset.mem_Icc]; omega, Finset.sum_sub_distrib]
        have hrefl_k : ∑ i ∈ Finset.Icc 0 (k - 1), f (k - 1) i * f (k + 1) (k - i) =
            ∑ i ∈ Finset.Icc 0 (k - 1),
              (Nat.choose s (k - 1 - i) : ℝ) * (Nat.choose s (i + 1) : ℝ) * Ek i := by
          refine Finset.sum_bij (fun i _ ↦ k - 1 - i)
            (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
            (fun i₁ hi₁ i₂ hi₂ h ↦ by
              have := Finset.mem_Icc.mp hi₁; have := Finset.mem_Icc.mp hi₂; omega)
            (fun i hi ↦ ⟨k - 1 - i, by simp only [Finset.mem_Icc] at hi ⊢; omega,
              by have := Finset.mem_Icc.mp hi; omega⟩)
            (fun i hi ↦ ?_)
          have hik : i < k := by have := Finset.mem_Icc.mp hi; omega
          dsimp [f, Ek]; rw [show k + 1 - (k - i) = 1 + i by omega,
            show k - 1 - (k - 1 - i) = i by omega,
            show k - 1 - i + 1 = k - i by omega,
            show k - (k - 1 - i) = 1 + i by omega]; ring
        rw [hrefl_k, ← Finset.sum_sub_distrib,
          show ∑ i ∈ Finset.Icc 0 (k - 1),
            (f k i * f k (k - i) - (Nat.choose s (k - 1 - i) : ℝ) * (Nat.choose s (i + 1) : ℝ) *
              Ek i) = ∑ i ∈ Finset.Icc 0 (k - 1), dk i * Ek i from
            Finset.sum_congr rfl fun i hi ↦ by
              have hik : i < k := by have := Finset.mem_Icc.mp hi; omega
              dsimp [f, dk, Ek]; rw [show k - (k - i) = i by omega]; ring]
        refine sum_Icc_anti_pair_nonneg (Nat.zero_le _) (zero_add _) dk Ek
          (fun i hi ↦ by
            have hik : i < k := by have := Finset.mem_Icc.mp hi; omega
            dsimp only [dk]; rw [show k - 1 - (k - 1 - i) = i by omega,
              show k - (k - 1 - i) = i + 1 by omega, show k - 1 - i + 1 = k - i by omega]; ring)
          (fun i hi hi2 ↦ ?_)
        have hik : i < k := by have := Finset.mem_Icc.mp hi; omega
        rcases eq_or_lt_of_le hi2 with hi2_eq | hi2_lt
        · dsimp [dk]; rw [show k - 1 - i = i by omega, show k - i = i + 1 by omega]; ring_nf; simp
        · have hc_real : (Nat.choose s i : ℝ) * (Nat.choose s (k - i) : ℝ) ≤
              (Nat.choose s (k - 1 - i) : ℝ) * (Nat.choose s (i + 1) : ℝ) := by
            have := choose_mul_choose_symm_le s k (i + 1) (by omega) (by omega)
            rw [show i + 1 - 1 = i by omega, show k - (i + 1) + 1 = k - i by omega,
              show k - (i + 1) = k - 1 - i by omega, Nat.mul_comm (Nat.choose s (i + 1))] at this
            exact_mod_cast this
          have hE_le := elemSymmMean_mul_ge_of_nonneg (a := i + 1) (c := k - 1 - i) (s := s)
            (by omega) (by omega) (by omega) hnonneg
          rw [show i + 1 - 1 = i by omega, show k - 1 - i + 1 = k - i by omega] at hE_le
          dsimp [dk, Ek]; rw [show k - (k - 1 - i) = i + 1 by omega]
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      rw [Finset.sum_sub_distrib] at hsum_k; linarith
    · rcases eq_or_lt_of_le hb_le with rfl | hlt2k
      · rw [show Finset.Icc (2 * k + 1 - (k + 1)) (min (2 * k) k) = {k} by ext j; simp; omega,
          show Finset.Icc (2 * k + 1 - (k + 2)) (min (2 * k) (k - 1)) = {k - 1} by
            ext j; simp; omega,
          Finset.sum_singleton, Finset.sum_singleton]
        dsimp [f]; rw [show 2 * k - k = k by omega, show 2 * k - (k - 1) = k + 1 by omega,
          show k - 1 - (k - 1) = 0 by omega, show k + 1 - (k + 1) = 0 by omega, Nat.sub_self]
        simp only [elemSymmMean_zero, mul_one]
        have := choose_mul_choose_symm_le s (2 * k) k hk1 (by omega)
        rw [show 2 * k - k + 1 = k + 1 by omega, show 2 * k - k = k by omega] at this
        exact_mod_cast this
      · rw [show Finset.Icc (b + 1 - (k + 1)) (min b k) = Finset.Icc (b - k) k by
            ext j; simp; omega,
          show Finset.Icc (b + 1 - (k + 2)) (min b (k - 1)) = Finset.Icc (b - k - 1) (k - 1) by
            ext j; simp; omega]
        have hI1_rew : ∑ j ∈ Finset.Icc (b - k) k, f k j * f k (b - j) =
            ∑ j ∈ Finset.Icc (b - k) k, c₀ j * E j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have := Finset.mem_Icc.mp hj; dsimp [f, c₀, E]
          rw [ite_eq_right_iff.mpr (by omega), show k - (b - j) = k + j - b by omega]; ring
        have hI2_shift : ∑ p ∈ Finset.Icc (b - k - 1) (k - 1), f (k - 1) p * f (k + 1) (b - p) =
            ∑ j ∈ Finset.Icc (b - k) k, c₁ j * E j := by
          refine Finset.sum_bij (fun p _ ↦ p + 1) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ by omega)
            (fun j hj ↦ ⟨j - 1, ?_, by have := Finset.mem_Icc.mp hj; omega⟩) (fun p hp ↦ ?_)
          · simp only [Finset.mem_Icc] at hp ⊢; omega
          · simp only [Finset.mem_Icc] at hj ⊢; omega
          · have := Finset.mem_Icc.mp hp
            rw [show c₁ (p + 1) = (Nat.choose s p : ℝ) * (Nat.choose s (b - p) : ℝ) by
              dsimp only [c₁]; rw [ite_eq_right_iff.mpr (by omega),
                Nat.add_sub_cancel, Nat.succ_sub_succ_eq_sub]]
            dsimp [f, E]; rw [show k - (p + 1) = k - 1 - p by omega,
              show k + (p + 1) - b = k + 1 - (b - p) by omega]; ring
        have hsplit_Icc : Finset.Icc (b - k) k = insert (b - k) (Finset.Icc (b - k + 1) k) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [← sub_nonneg, hI1_rew, hI2_shift, ← Finset.sum_sub_distrib, hsplit_Icc,
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        have hfirst : 0 ≤ d (b - k) * E (b - k) := by
          dsimp only [E]; rw [show k - (b - k) = 2 * k - b by omega,
            show k + (b - k) - b = 0 by omega, elemSymmMean_zero, mul_one]
          exact mul_nonneg (hd_nonneg (b - k) (by have := hb_le; omega))
            (hE_nonneg (2 * k - b) (by omega))
        have hrest := sum_Icc_anti_pair_nonneg (by omega : b - k + 1 ≤ k)
          (by omega : b - k + 1 + k = b + 1) d E
          (fun j hj ↦ by have := Finset.mem_Icc.mp hj; exact hd_anti j (by omega))
          (fun j hj hj2 ↦ by
            have := Finset.mem_Icc.mp hj; exact hprod_ge j (by omega) (by omega) hj2)
        dsimp only [d] at hfirst hrest ⊢; simp_rw [sub_mul] at hfirst hrest; linarith

/-- Theorem 5 (`\label{th5}`, `\eqref{e1.10}`): Maclaurin power-mean chain
`S_{j; s}(x)^{1/j} ≤ S_{i; s}(x)^{1/i}` (`1 ≤ i ≤ j ≤ k`) for `1 ≤ s`, `2 ≤ k ≤ n`, `0 ≤ α`,
`E_1(x), …, E_s(x) ≥ 0`, and `S_{m; s}(x) ≥ 0` for `s + 1 ≤ m ≤ k`. -/
theorem binomSymmMean_rpow_le (α : ℝ) {s k n i j : ℕ} (hs : 1 ≤ s) (_hk : 2 ≤ k) (hkn : k ≤ n)
    (hα : 0 ≤ α) (x : Fin n → ℝ) (hx : ∀ r, 1 ≤ r → r ≤ s → 0 ≤ elemSymmMean r x)
    (hm : ∀ m, s + 1 ≤ m → m ≤ k → 0 ≤ binomSymmMean α s m x)
    (hi : 1 ≤ i) (hij : i ≤ j) (hjk : j ≤ k) :
    binomSymmMean α s j x ^ (1 / (j : ℝ)) ≤ binomSymmMean α s i x ^ (1 / (i : ℝ)) := by
  have hE0 : ∀ r, r ≤ s → 0 ≤ elemSymmMean r x := fun r hrs ↦ by
    rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hp; · simp
    · exact hx r hp hrs
  have hnonneg_all : ∀ m, 1 ≤ m → m ≤ k → 0 ≤ binomSymmMean α s m x := fun m _ hmk ↦ by
    rcases le_or_gt m s with hms | hsm
    · rw [binomSymmMean_def]; refine Finset.sum_nonneg fun r hr ↦ ?_
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hα r)) (hE0 (m - r) (by omega))
    · exact hm m hsm hmk
  have hlog_all : ∀ m, 1 ≤ m → m < k →
      binomSymmMean α s (m - 1) x * binomSymmMean α s (m + 1) x ≤ binomSymmMean α s m x ^ 2 :=
    fun m hm1 hmk ↦ by
      rcases le_or_gt m s with hms | hsm
      · exact binomSymmMean_low_mul_le_sq α hs hm1 hms (by omega) hα x hx
      · exact binomSymmMean_mul_le_sq α hs (Nat.succ_le_of_lt hsm) (by omega) x
  have hgap_all : ∀ q, 1 ≤ q → q + 1 ≤ k → binomSymmMean α s (q - 1) x ≠ 0 →
      binomSymmMean α s q x = 0 → binomSymmMean α s (q + 1) x = 0 →
      ∀ r, q ≤ r → r ≤ k → binomSymmMean α s r x = 0 := by
    intro q hq1 _ hqm1 hq0 hq10 r hqr hrk
    rcases le_or_gt q s with hqs | hsq
    · rcases eq_or_lt_of_le hα with rfl | hα_pos
      · simp only [binomSymmMean_zero_param] at hq0 hq10 ⊢
        exact elemSymmMean_eq_zero_of_adj_eq_zero hq1 hq0 hq10 r hqr
      · exfalso
        have hpos_q : 0 < binomSymmMean α s q x := by
          rw [binomSymmMean_def]
          refine Finset.sum_pos' (fun a ha ↦ ?_) ⟨q, Finset.mem_range.mpr (Nat.lt_succ_self q), ?_⟩
          · have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hα a))
              (hE0 (q - a) (by omega))
          · rw [Nat.sub_self, elemSymmMean_zero, mul_one]
            exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hqs)) (pow_pos hα_pos q)
        linarith
    · exact binomSymmMean_eq_zero_of_adj_eq_zero hsq ⟨q - 1, by omega, by omega, hqm1⟩
        hq0 hq10 r hqr (hrk.trans hkn)
  exact rpow_inv_le_of_logConcave (binomSymmMean_zero_right α s x) hnonneg_all hlog_all hgap_all
    i j hi hij hjk

/-- Ren's `s = 1` Newton-type inequality (`\cite{Ren}`, `lines 196–198`):
`(E_k(x) + α E_{k - 1}(x))^2 ≥ (E_{k - 1}(x) + α E_{k - 2}(x))(E_{k + 1}(x) + α E_k(x))` for
`2 ≤ k ≤ n - 1`. -/
theorem binomSymmMean_one_mul_le_sq (α : ℝ) {k n : ℕ} (hk : 2 ≤ k) (hkn : k + 1 ≤ n)
    (x : Fin n → ℝ) :
    binomSymmMean α 1 (k - 1) x * binomSymmMean α 1 (k + 1) x ≤ binomSymmMean α 1 k x ^ 2 :=
  binomSymmMean_mul_le_sq α le_rfl hk hkn x

/-- Ren's `s = 1` Maclaurin power-mean chain (`\cite{Ren}`, `lines 199–200`): for `2 ≤ k ≤ n`,
`0 ≤ α`, `0 ≤ E_1(x)`, and `0 ≤ E_m(x) + α E_{m - 1}(x)` for `2 ≤ m ≤ k`,
`S_{j; 1}(x)^{1/j} ≤ S_{i; 1}(x)^{1/i}` for `1 ≤ i ≤ j ≤ k`. -/
theorem binomSymmMean_one_rpow_le (α : ℝ) {k n i j : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (hα : 0 ≤ α)
    (x : Fin n → ℝ) (hx1 : 0 ≤ elemSymmMean 1 x)
    (hm : ∀ m, 2 ≤ m → m ≤ k → 0 ≤ binomSymmMean α 1 m x)
    (hi : 1 ≤ i) (hij : i ≤ j) (hjk : j ≤ k) :
    binomSymmMean α 1 j x ^ (1 / (j : ℝ)) ≤ binomSymmMean α 1 i x ^ (1 / (i : ℝ)) :=
  binomSymmMean_rpow_le α le_rfl hk hkn hα x
    (fun r hr1 hr2 ↦ by obtain rfl : r = 1 := (by omega); exact hx1) hm hi hij hjk

/-! ### 4. Corollary 7 and non-vacuity -/

/-- Repaired Corollary 7 (`\label{cor7}`, `lines 338–347`): for `1 ≤ s`, `s + 1 ≤ l < k ≤ n`, if
`S_{q; s}(x) ≥ 0` for `l ≤ q < k` and the endpoint guard
`k = l + 1 ∨ 0 ≤ S_{l - 1; s}(x) ∨ 0 ≤ S_{k; s}(x)` holds, then
`S_{l - 1; s}(x) S_{k; s}(x) ≤ S_{l; s}(x) S_{k - 1; s}(x)`. -/
theorem binomSymmMean_mul_ge_of_nonneg (α : ℝ) {s l k n : ℕ} (hs : 1 ≤ s) (hsl : s + 1 ≤ l)
    (hlk : l < k) (hkn : k ≤ n) {x : Fin n → ℝ}
    (hnonneg : ∀ q, l ≤ q → q < k → 0 ≤ binomSymmMean α s q x)
    (hend : k = l + 1 ∨ 0 ≤ binomSymmMean α s (l - 1) x ∨ 0 ≤ binomSymmMean α s k x) :
    binomSymmMean α s (l - 1) x * binomSymmMean α s k x ≤
      binomSymmMean α s l x * binomSymmMean α s (k - 1) x :=
  mul_ge_of_logConcave (M := fun q ↦ binomSymmMean α s q x) (by omega) hlk hnonneg
    (fun q hql hqk ↦ binomSymmMean_mul_le_sq α hs (by omega) (by omega) x)
    (fun q hql hqk hqm1 hq0 hq1 ↦
      binomSymmMean_eq_zero_of_adj_eq_zero (by omega) ⟨q - 1, by omega, by omega, hqm1⟩
        hq0 hq1 k (Nat.le_of_lt hqk) hkn) hend

private lemma elemSymm_succ_vecCons (m : ℕ) {n : ℕ} (a : ℝ) (v : Fin n → ℝ) :
    elemSymm (m + 1) (Matrix.vecCons a v) = elemSymm (m + 1) v + a * elemSymm m v := by
  have h := elemSymm_succ_succAbove m (Matrix.vecCons a v) 0
  rwa [show Matrix.vecCons a v ∘ (0 : Fin (n + 1)).succAbove = v from funext fun _ ↦ rfl,
    Matrix.cons_val_zero] at h

private lemma elemSymm_nil_of_pos {m : ℕ} (hm : 0 < m) : elemSymm m ![] = 0 :=
  elemSymm_of_gt hm ![]

/-- Counterexample showing the endpoint sign guard in Corollary 7 is sharp:
for `x = (-10, -10, -10, 6, 10)`, `α = 0`, `s = 1`, `l = 3`, `k = 5`, we have `0 ≤ S_{3; 1}(x)` and
`0 ≤ S_{4; 1}(x)`, yet `S_{3; 1}(x) S_{4; 1}(x) < S_{2; 1}(x) S_{5; 1}(x)`. -/
theorem binomSymmMean_cor7_endpoint_sign_counterexample :
    let x : Fin 5 → ℝ := ![-10, -10, -10, 6, 10]
    0 ≤ binomSymmMean 0 1 3 x ∧ 0 ≤ binomSymmMean 0 1 4 x ∧
      binomSymmMean 0 1 3 x * binomSymmMean 0 1 4 x <
        binomSymmMean 0 1 2 x * binomSymmMean 0 1 5 x := by
  intro x
  have h2 : elemSymm 2 x = -120 := by
    dsimp only [x]; repeat rw [elemSymm_succ_vecCons]
    rw [elemSymm_nil_of_pos (by omega), elemSymm_zero]; norm_num
  have h3 : elemSymm 3 x = 2000 := by
    dsimp only [x]; repeat rw [elemSymm_succ_vecCons]
    rw [elemSymm_nil_of_pos (by omega), elemSymm_nil_of_pos (by omega),
      elemSymm_nil_of_pos (by omega), elemSymm_zero]; norm_num
  have h4 : elemSymm 4 x = 2000 := by
    dsimp only [x]; repeat rw [elemSymm_succ_vecCons]
    repeat rw [elemSymm_nil_of_pos (by omega)]
    rw [elemSymm_zero]; norm_num
  rw [binomSymmMean_zero_param, binomSymmMean_zero_param, binomSymmMean_zero_param,
    binomSymmMean_zero_param, elemSymmMean_self, elemSymmMean_def, elemSymmMean_def,
    elemSymmMean_def, h2, h3, h4, show Nat.choose 5 2 = 10 by decide,
    show Nat.choose 5 3 = 10 by decide, show Nat.choose 5 4 = 5 by decide]
  dsimp only [x]; rw [Fin.prod_univ_five]; norm_num

/-- Non-vacuity witness showing that `x = (1, 2, 3, 4, 5)` with `α = 1`, `s = 2`, `k = 4` satisfies
all hypotheses of Theorem 5 (`\eqref{e1.8}`, `\eqref{e1.10}`) and Corollary 7 (`l = 3`, `k = 5`)
simultaneously while being strictly non-degenerate. -/
theorem binomSymmMean_joint_nonvacuity :
    let x : Fin 5 → ℝ := ![1, 2, 3, 4, 5]
    x 0 ≠ x 1 ∧ (∀ r, 1 ≤ r → r ≤ 2 → 0 ≤ elemSymmMean r x) ∧
      (∀ m, 3 ≤ m → m ≤ 5 → 0 ≤ binomSymmMean 1 2 m x) ∧
      (0 ≤ binomSymmMean 1 2 2 x ∨ 0 ≤ binomSymmMean 1 2 5 x) ∧
      binomSymmMean 1 2 3 x * binomSymmMean 1 2 5 x ≤ binomSymmMean 1 2 4 x ^ 2 ∧
      binomSymmMean 1 2 4 x ^ (1 / (4 : ℝ)) ≤ binomSymmMean 1 2 2 x ^ (1 / (2 : ℝ)) ∧
      binomSymmMean 1 2 2 x * binomSymmMean 1 2 5 x ≤
        binomSymmMean 1 2 3 x * binomSymmMean 1 2 4 x := by
  intro x
  have hx0 : ∀ i : Fin 5, 0 ≤ x i := fun i ↦ by fin_cases i <;> dsimp [x] <;> norm_num
  have hE : ∀ r, 1 ≤ r → r ≤ 2 → 0 ≤ elemSymmMean r x := fun r _ _ ↦ elemSymmMean_nonneg r hx0
  have hS : ∀ m, 0 ≤ binomSymmMean 1 2 m x := fun m ↦ by
    rw [binomSymmMean_def]; refine Finset.sum_nonneg fun i _ ↦ ?_
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_one i))
      (elemSymmMean_nonneg (m - i) hx0)
  exact ⟨by dsimp [x]; norm_num, hE, fun m _ _ ↦ hS m, Or.inl (hS 2),
    binomSymmMean_mul_le_sq 1 (by omega) (by omega) le_rfl x,
    binomSymmMean_rpow_le 1 (by omega) (by omega) (by omega) zero_le_one x hE
      (fun m _ _ ↦ hS m) (by omega) (by omega) le_rfl,
    binomSymmMean_mul_ge_of_nonneg 1 (s := 2) (l := 3) (k := 5) (n := 5)
      (by omega) (by omega) (by omega) le_rfl (fun q _ _ ↦ hS q) (Or.inr (Or.inl (hS 2)))⟩

end Papers.arxiv_2410_13913

end
