module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Shengbo Zhao, "Omega Theorems
   for Logarithmic Derivatives of Zeta and L-functions Near the 1-line", arXiv:2404.17250,
   https://arxiv.org/abs/2404.17250. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ClassFieldHecke.VariableZeroDensity

import PaperLib.NumberTheory.ClassFieldHecke.DirichletZeroDetection
import PaperLib.NumberTheory.Sieve.ContinuousLargeSieve

/-!
# Arbitrary-Height and Polylogarithmic Zero-Density Bounds for Dirichlet L-Functions

This module establishes unconditional zero-density estimates under standard Lean axioms for
primitive and fixed-modulus nonprincipal Dirichlet `L`-functions across rectangles
`[1 - η, 1] × [-H, H]` of arbitrary height `1 ≤ H ≤ Q`, together with the polylogarithmic height
specialization `H = (log q) ^ M + 2` needed to control the exceptional character set when
approximating `-L' / L` near `Re s = 1`.

## Main declarations

- `exists_card_exceptionalPrimChars_le_mul_height`: uniform linear-in-height
  zero-density bound for primitive Dirichlet characters of conductor `2 ≤ q ≤ Q` on rectangles
  `[1 - η, 1] × [-H, H]` with `0 < η ≤ 1 / 8` and `1 ≤ H ≤ Q`.
- `exists_card_exceptionalCharsMod_le_mul_height`: fixed-modulus transfer
  giving `#(exceptionalCharsMod q (1 - η) H) ≤ C₀ * H * (1 + log q) ^ 10 * q ^ (128 * η)` for
  `2 ≤ q`, `0 < η ≤ 1 / 8`, and `1 ≤ H ≤ q`.
- `exists_card_exceptionalCharsMod_polylog_le`: polylogarithmic height
  specialization at `H = (log q) ^ M + 2` (`M ≥ 0`), bounding
  `#(exceptionalCharsMod q (1 - η) H)` by `C * (log q) ^ (M + 10) * q ^ (128 * η)` for all
  sufficiently large moduli `q ≥ q₀`.

## Source correspondence

- `PNMLB.tex` (`arXiv:2404.17250v1`),
  equation `\eqref{meas bad setq}`: exceptional character cardinality bound at polylogarithmic
  truncation height `T = Y + 2 = (log q) ^ (20 / ε) + 2`.

## Formalization Notes

None.
-/

public section

open Complex Real Filter MeasureTheory Finset LargeSieve RiemannZeta DirichletCharacter
  PaperLib.DirichletCharacter
open scoped Topology ArithmeticFunction DirichletCharacter

namespace Papers.arxiv_2404_17250

/-- On a dyadic block `(M, 2M]` (`M ≥ 1`), the Taylor factor `(-log (n / M)) ^ m / m!` has
absolute value at most `1 / m!`. -/
private lemma norm_taylor_dyadic_coeff_le {M : ℕ} (hM : 1 ≤ M) {σ : ℝ} (c : ℕ → ℂ) (m : ℕ)
    {n : ℕ} (hn : n ∈ Finset.Ioc M (2 * M)) :
    ‖c n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
        (((-Real.log ((n : ℝ) / M)) ^ m / (m.factorial : ℝ) : ℝ) : ℂ)‖ ≤
      ‖c n‖ * (n : ℝ) ^ (-σ) / (m.factorial : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hn_mem := Finset.mem_Ioc.mp hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_le : |-Real.log ((n : ℝ) / M)| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg (Real.log_nonneg ((le_div_iff₀ hM_pos).mpr (by
      rw [one_mul]; exact_mod_cast hn_mem.1.le)))]
    exact (Real.log_le_log (by positivity)
      ((div_le_iff₀ hM_pos).mpr (show (n : ℝ) ≤ 2 * (M : ℝ) by exact_mod_cast hn_mem.2))).trans
        (by linarith [Real.log_two_lt_d9])
  have hpow_le : |(-Real.log ((n : ℝ) / M)) ^ m| ≤ 1 :=
    (abs_pow _ m).trans_le (pow_le_one₀ (abs_nonneg _) hlog_le)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, Nat.abs_cast,
    abs_of_pos (Real.rpow_pos_of_pos hn_pos _)]
  exact (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hpow_le (Nat.cast_nonneg _)) (by positivity)).trans_eq (by ring)

/-- Real-part decoupling on `(M, 2M]` via Taylor expansion of `(n / M) ^ (-δ)` for `δ ∈ [0, 1]`. -/
private lemma norm_dyadic_sum_decouple_re {M : ℕ} (hM : 1 ≤ M) {σ δ τ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (c : ℕ → ℂ) :
    ‖∑ n ∈ Finset.Ioc M (2 * M), c n * (n : ℂ) ^ (-(((σ + δ : ℝ) : ℂ) + (τ : ℂ) * I))‖ ^ 2 ≤
      2 * ∑' m : ℕ, (2 : ℝ) ^ m *
        ‖dirichletPoly (Finset.Ioc M (2 * M))
          (fun n ↦ c n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
            (((-Real.log ((n : ℝ) / M)) ^ m / (m.factorial : ℝ) : ℝ) : ℂ)) τ‖ ^ 2 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set b : ℕ → ℕ → ℂ := fun m n ↦ c n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
    (((-Real.log ((n : ℝ) / M)) ^ m / (m.factorial : ℝ) : ℝ) : ℂ)
  set D : ℕ → ℂ := fun m ↦ dirichletPoly (Finset.Ioc M (2 * M)) (b m) τ
  have hD_eq : ∀ m : ℕ, D m =
      ∑ n ∈ Finset.Ioc M (2 * M), b m n * Complex.exp (-I * Real.log n * τ) := fun m ↦
    dirichletPoly_apply (fun n hn ↦ by rw [Finset.mem_Ioc] at hn; omega) (b m) τ
  have hexp1 : ∀ n : ℕ, ‖Complex.exp (-I * (Real.log (n : ℝ) : ℂ) * (τ : ℂ))‖ = 1 := fun n ↦ by
    rw [show -I * (Real.log (n : ℝ) : ℂ) * (τ : ℂ) = (((-(Real.log (n : ℝ) * τ)) : ℝ) : ℂ) * I
      by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hterm : ∀ n ∈ Finset.Ioc M (2 * M),
      c n * (n : ℂ) ^ (-(((σ + δ : ℝ) : ℂ) + (τ : ℂ) * I)) = (((M : ℝ) ^ (-δ) : ℝ) : ℂ) *
        ∑' m : ℕ, ((δ ^ m : ℝ) : ℂ) * (b m n * Complex.exp (-I * Real.log n * τ)) := by
    intro n hn; rw [Finset.mem_Ioc] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcpow : (n : ℂ) ^ (-(((σ + δ : ℝ) : ℂ) + (τ : ℂ) * I)) =
        (((M : ℝ) ^ (-δ) : ℝ) : ℂ) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
          (Real.exp (-δ * Real.log ((n : ℝ) / M)) : ℂ) * Complex.exp (-I * Real.log n * τ) := by
      rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne'),
        ← Complex.ofReal_log hn_pos.le, Real.rpow_def_of_pos hM_pos, Real.rpow_def_of_pos hn_pos,
        Real.log_div hn_pos.ne' hM_pos.ne']
      simp only [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    have hexp_ser : (Real.exp (-δ * Real.log ((n : ℝ) / M)) : ℂ) = ∑' m : ℕ, ((δ ^ m : ℝ) : ℂ) *
        (((-Real.log ((n : ℝ) / M)) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, Complex.ofReal_tsum]
      refine tsum_congr fun m ↦ ?_; rw [← Complex.ofReal_mul]; congr 1
      rw [show -δ * Real.log ((n : ℝ) / M) = δ * (-Real.log ((n : ℝ) / M)) by ring, mul_pow]; ring
    rw [hcpow, hexp_ser,
      show c n * ((((M : ℝ) ^ (-δ) : ℝ) : ℂ) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
          (∑' m : ℕ, ((δ ^ m : ℝ) : ℂ) *
            (((-Real.log ((n : ℝ) / M)) ^ m / (m.factorial : ℝ) : ℝ) : ℂ)) *
          Complex.exp (-I * Real.log n * τ)) = (((M : ℝ) ^ (-δ) : ℝ) : ℂ) *
        ((c n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp (-I * Real.log n * τ)) *
          ∑' m : ℕ, ((δ ^ m : ℝ) : ℂ) *
            (((-Real.log ((n : ℝ) / M)) ^ m / (m.factorial : ℝ) : ℝ) : ℂ)) by ring,
      ← tsum_mul_left]
    exact congrArg _ (tsum_congr fun m ↦ by dsimp only [b]; ring)
  set C₀ : ℝ := ∑ n ∈ Finset.Ioc M (2 * M), ‖c n‖ * (n : ℝ) ^ (-σ)
  have hD_le : ∀ m : ℕ, ‖D m‖ ≤ C₀ / (m.factorial : ℝ) := fun m ↦ by
    rw [hD_eq]; refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n hn ↦ ?_).trans_eq
      (Finset.sum_div _ _ _).symm)
    rw [norm_mul, hexp1 n, mul_one]; exact norm_taylor_dyadic_coeff_le hM c m hn
  have hD_sum : Summable fun m : ℕ ↦ ‖D m‖ :=
    ((Real.summable_pow_div_factorial 1).mul_left C₀).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun m ↦ by simpa [div_eq_mul_inv] using hD_le m)
  have hD_sq_sum : Summable fun m : ℕ ↦ (2 : ℝ) ^ m * ‖D m‖ ^ 2 := by
    refine ((Real.summable_pow_div_factorial 2).mul_left (C₀ ^ 2)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun m ↦ ?_
    have hfac1 : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hsq : ‖D m‖ ^ 2 ≤ C₀ ^ 2 / (m.factorial : ℝ) :=
      (pow_le_pow_left₀ (norm_nonneg _) (hD_le m) 2).trans
        ((by ring : (C₀ / (m.factorial : ℝ)) ^ 2 =
          C₀ ^ 2 / ((m.factorial : ℝ) * (m.factorial : ℝ))).le.trans (by gcongr; nlinarith))
    exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring)
  have hsum_eq : ∑ n ∈ Finset.Ioc M (2 * M),
      c n * (n : ℂ) ^ (-(((σ + δ : ℝ) : ℂ) + (τ : ℂ) * I)) =
      (((M : ℝ) ^ (-δ) : ℝ) : ℂ) * ∑' m : ℕ, ((δ ^ m : ℝ) : ℂ) * D m := by
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; congr 1
    have hsumm : ∀ n ∈ Finset.Ioc M (2 * M), Summable fun m : ℕ ↦
        ((δ ^ m : ℝ) : ℂ) * (b m n * Complex.exp (-I * Real.log n * τ)) := fun n hn ↦ by
      refine ((Real.summable_pow_div_factorial 1).mul_left
        (‖c n‖ * (n : ℝ) ^ (-σ))).of_norm_bounded fun m ↦ ?_
      rw [norm_mul, norm_mul, hexp1 n, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg hδ0 m)]
      exact (mul_le_mul (pow_le_one₀ hδ0 hδ1) (norm_taylor_dyadic_coeff_le hM c m hn)
        (norm_nonneg _) zero_le_one).trans_eq (by simp [div_eq_mul_inv])
    rw [← Summable.tsum_finsetSum hsumm]
    exact tsum_congr fun m ↦ by rw [hD_eq, Finset.mul_sum]
  have hnorm_le : ‖∑ n ∈ Finset.Ioc M (2 * M),
      c n * (n : ℂ) ^ (-(((σ + δ : ℝ) : ℂ) + (τ : ℂ) * I))‖ ≤ ∑' m : ℕ, ‖D m‖ := by
    rw [hsum_eq, norm_mul]
    have hMδ_le : ‖(((M : ℝ) ^ (-δ) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hM_pos.le _)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hM) (by linarith)
    have hterm_le : ∀ m : ℕ, ‖((δ ^ m : ℝ) : ℂ) * D m‖ ≤ ‖D m‖ := fun m ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hδ0 m)]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hδ0 hδ1) (norm_nonneg _)).trans_eq (one_mul _)
    have hsum_δD : Summable fun m : ℕ ↦ ‖((δ ^ m : ℝ) : ℂ) * D m‖ :=
      hD_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    exact (mul_le_mul hMδ_le (norm_tsum_le_tsum_norm hsum_δD) (norm_nonneg _) zero_le_one).trans
      ((one_mul _).le.trans (hsum_δD.tsum_le_tsum hterm_le hD_sum))
  have hcs_tsum : (∑' m : ℕ, ‖D m‖) ^ 2 ≤ 2 * ∑' m : ℕ, (2 : ℝ) ^ m * ‖D m‖ ^ 2 := by
    refine le_of_tendsto ((hD_sum.hasSum.tendsto_sum_nat).pow 2) (Eventually.of_forall fun N ↦ ?_)
    have hrew : ∑ m ∈ Finset.range N, ‖D m‖ = ∑ m ∈ Finset.range N,
        Real.sqrt ((1 / 2 : ℝ) ^ m) * Real.sqrt ((2 : ℝ) ^ m * ‖D m‖ ^ 2) :=
      Finset.sum_congr rfl fun m _ ↦ by
        rw [← Real.sqrt_mul (by positivity), ← mul_assoc, ← mul_pow,
          show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, one_mul, Real.sqrt_sq (norm_nonneg _)]
    rw [hrew]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun m ↦ Real.sqrt ((1 / 2 : ℝ) ^ m)) (fun m ↦ Real.sqrt ((2 : ℝ) ^ m * ‖D m‖ ^ 2))
    simp_rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ _),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ _ * ‖D _‖ ^ 2)] at hcs
    have hgeom_le : ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ m ≤ 2 :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
        (fun _ _ ↦ by positivity)).trans_eq (by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)
    exact hcs.trans (mul_le_mul hgeom_le (hD_sq_sum.sum_le_tsum _ (fun _ _ ↦ by positivity))
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (by norm_num))
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs_tsum

/-- Continuous Gallagher large-sieve bound summed over a subset of primitive characters of
modulus `1 ≤ q ≤ Q`. -/
private lemma sum_primChars_sobolev_gallagher_le {Q : ℕ} (hQ : 1 ≤ Q) (L : ℕ)
    {A B : ℝ} (hAB : A ≤ B) (S : Finset (Σ q : ℕ, DirichletCharacter ℂ q))
    (hS_sub : ∀ p ∈ S, 1 ≤ p.1 ∧ p.1 ≤ Q ∧ p.2.IsPrimitive) (b : ℕ → ℂ) :
    (∑ p ∈ S, ((3 / 2 : ℝ) *
          (∫ t in A..B, ‖dirichletPoly (Finset.Icc 1 L) (fun n ↦ b n * p.2 n) t‖ ^ 2) +
        (1 / 2 : ℝ) *
          (∫ t in A..B, ‖dirichletPolyDeriv (Finset.Icc 1 L) (fun n ↦ b n * p.2 n) t‖ ^ 2))) ≤
      (B - A) * ((Q : ℝ) ^ 2 + π * L) * ((3 / 2 : ℝ) + (1 / 2 : ℝ) * (Real.log L) ^ 2) *
        ∑ n ∈ Finset.Icc 1 L, ‖b n‖ ^ 2 := by
  classical
  set V_sob : (Σ q : ℕ, DirichletCharacter ℂ q) → ℝ := fun p ↦
    (3 / 2 : ℝ) * (∫ t in A..B, ‖dirichletPoly (Finset.Icc 1 L) (fun n ↦ b n * p.2 n) t‖ ^ 2) +
    (1 / 2 : ℝ) * (∫ t in A..B, ‖dirichletPolyDeriv (Finset.Icc 1 L) (fun n ↦ b n * p.2 n) t‖ ^ 2)
  set AllPrim : Finset (Σ q : ℕ, DirichletCharacter ℂ q) :=
    (Finset.Icc 1 Q).sigma fun q ↦
      (Finset.univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive
  have hS_sub_all : S ⊆ AllPrim := fun p hp ↦ by
    obtain ⟨h1, h2, h3⟩ := hS_sub p hp; simp [AllPrim, h1, h2, h3]
  have hcomm_sq : ∀ (F : ∀ q : ℕ, DirichletCharacter ℂ q → ℝ → ℝ),
      (∀ q χ, Continuous (F q χ)) → (∀ q χ t, 0 ≤ F q χ t) →
      (∑ q ∈ Finset.Icc 1 Q,
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
          ∫ t in A..B, F q χ t) ≤
      ∫ t in A..B, ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive, F q χ t := by
    intro F hF hFnn
    have hcomm_eq : ∫ t in A..B, ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive, F q χ t =
      ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
          ∫ t in A..B, F q χ t := by
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
        exact fun χ _ ↦ (hF q χ).intervalIntegrable _ _
      · exact fun q _ ↦ (continuous_const.mul
          (continuous_finsetSum _ fun χ _ ↦ hF q χ)).intervalIntegrable _ _
    rw [hcomm_eq]; refine Finset.sum_le_sum fun q hq ↦ ?_
    have hqt : (1 : ℝ) ≤ (q : ℝ) / q.totient := by
      rw [one_le_div (Nat.cast_pos.mpr (Nat.totient_pos.mpr (Finset.mem_Icc.mp hq).1))]
      exact_mod_cast Nat.totient_le q
    simpa [one_mul] using mul_le_mul_of_nonneg_right hqt
      (Finset.sum_nonneg fun χ _ ↦ intervalIntegral.integral_nonneg hAB fun t _ ↦ hFnn q χ t)
  have h1 : ∑ p ∈ S, V_sob p ≤ ∑ p ∈ AllPrim, V_sob p :=
    Finset.sum_le_sum_of_subset_of_nonneg hS_sub_all fun p _ _ ↦ add_nonneg
      (mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hAB fun _ _ ↦ sq_nonneg _))
      (mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hAB fun _ _ ↦ sq_nonneg _))
  have hp1 := (hcomm_sq (fun q χ t ↦ ‖dirichletPoly (Finset.Icc 1 L) (fun n ↦ b n * χ n) t‖ ^ 2)
    (fun _ _ ↦ (continuous_pow 2).comp (continuous_dirichletPoly _ _).norm)
    (fun _ _ _ ↦ sq_nonneg _)).trans (integral_largeSieve_dirichletPoly_Icc_gallagher_le hQ L b hAB)
  have hp2 := (hcomm_sq
    (fun q χ t ↦ ‖dirichletPolyDeriv (Finset.Icc 1 L) (fun n ↦ b n * χ n) t‖ ^ 2)
    (fun _ _ ↦ (continuous_pow 2).comp (continuous_dirichletPolyDeriv _ _).norm)
    (fun _ _ _ ↦ sq_nonneg _)).trans
      (integral_largeSieve_dirichletPolyDeriv_Icc_gallagher_le hQ L b hAB)
  have h2 : ∑ p ∈ AllPrim, V_sob p =
      (3 / 2 : ℝ) * (∑ q ∈ Finset.Icc 1 Q,
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
          ∫ t in A..B, ‖dirichletPoly (Finset.Icc 1 L) (fun n ↦ b n * χ n) t‖ ^ 2) +
      (1 / 2 : ℝ) * (∑ q ∈ Finset.Icc 1 Q,
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter IsPrimitive,
          ∫ t in A..B, ‖dirichletPolyDeriv (Finset.Icc 1 L) (fun n ↦ b n * χ n) t‖ ^ 2) := by
    dsimp only [AllPrim, V_sob]
    simp_rw [Finset.sum_sigma, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact (h1.trans_eq h2).trans ((by linarith : _ ≤
    (3 / 2 : ℝ) * ((B - A) * ((Q : ℝ) ^ 2 + π * L) * ∑ n ∈ Finset.Icc 1 L, ‖b n‖ ^ 2) +
    (1 / 2 : ℝ) * ((B - A) * ((Q : ℝ) ^ 2 + π * L) * (Real.log L) ^ 2 *
      ∑ n ∈ Finset.Icc 1 L, ‖b n‖ ^ 2)).trans_eq (by ring))

/-- Dyadic large-values bound for primitive Dirichlet characters of modulus `1 ≤ q ≤ Q`. -/
private lemma card_primChars_dyadic_large_values_le {Q M : ℕ} (hQ : 1 ≤ Q) (hM : 1 ≤ M)
    {σ H V : ℝ} (hH : 0 ≤ H) (hV : 0 < V) (c : ℕ → ℂ)
    (S : Finset (Σ q : ℕ, DirichletCharacter ℂ q))
    (hS_sub : ∀ p ∈ S, 1 ≤ p.1 ∧ p.1 ≤ Q ∧ p.2.IsPrimitive)
    (hS_val : ∀ p ∈ S, ∃ ρ : ℂ, σ ≤ ρ.re ∧ ρ.re ≤ σ + 1 ∧ |ρ.im| ≤ H ∧
      V ≤ ‖∑ n ∈ Finset.Ioc M (2 * M), c n * p.2 n * (n : ℂ) ^ (-ρ)‖) :
    (S.card : ℝ) ≤ 256 * (H + 1) * ((Q : ℝ) ^ 2 + π * (2 * M : ℕ)) *
      (1 + (Real.log (2 * M : ℕ)) ^ 2) / V ^ 2 *
        ∑ n ∈ Finset.Ioc M (2 * M), ‖c n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) := by
  set L : ℕ := 2 * M
  set A : ℝ := -(H + 1)
  set B : ℝ := H + 1
  have hAB : A ≤ B := by dsimp [A, B]; linarith
  have hsub_Icc : Finset.Ioc M L ⊆ Finset.Icc 1 L := fun n hn ↦ by
    rw [Finset.mem_Ioc] at hn; rw [Finset.mem_Icc]; omega
  set a : ℕ → ℕ → ℂ := fun m n ↦
    if n ∈ Finset.Ioc M L then c n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
      (((-Real.log ((n : ℝ) / M)) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) else 0
  set G₀ : ℝ := ∑ n ∈ Finset.Ioc M L, ‖c n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)
  set U : ℕ → (Σ q : ℕ, DirichletCharacter ℂ q) → ℝ := fun m p ↦
    (3 / 2 : ℝ) * (∫ t in A..B, ‖dirichletPoly (Finset.Icc 1 L) (fun n ↦ a m n * p.2 n) t‖ ^ 2) +
    (1 / 2 : ℝ) * (∫ t in A..B,
      ‖dirichletPolyDeriv (Finset.Icc 1 L) (fun n ↦ a m n * p.2 n) t‖ ^ 2)
  have hU_nn : ∀ (m : ℕ) (p : Σ q : ℕ, DirichletCharacter ℂ q), 0 ≤ U m p := fun _ _ ↦
    add_nonneg
      (mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hAB fun _ _ ↦ sq_nonneg _))
      (mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hAB fun _ _ ↦ sq_nonneg _))
  have ha_l2 : ∀ m : ℕ, ∑ n ∈ Finset.Icc 1 L, ‖a m n‖ ^ 2 ≤ G₀ / (m.factorial : ℝ) ^ 2 := fun m ↦ by
    rw [← Finset.sum_subset hsub_Icc (fun n _ hn ↦ by
      have ha0 : a m n = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hn; simp [ha0]), Finset.sum_div]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := Finset.mem_Ioc.mp hn; omega)
    have ha_v : a m n = c n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
        (((-Real.log ((n : ℝ) / M)) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) :=
      ite_eq_left_iff.mpr fun h ↦ absurd hn h
    rw [ha_v]
    refine ((pow_le_pow_left₀ (norm_nonneg _) (norm_taylor_dyadic_coeff_le hM c m hn) 2).trans_eq
      (by ring : _ = ‖c n‖ ^ 2 * ((n : ℝ) ^ (-σ)) ^ 2 / (m.factorial : ℝ) ^ 2)).trans_eq ?_
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-σ)) 2, ← Real.rpow_mul hn_pos.le]; congr 3; ring
  set K_ls : ℝ := (B - A) * ((Q : ℝ) ^ 2 + π * L) *
    ((3 / 2 : ℝ) + (1 / 2 : ℝ) * (Real.log L) ^ 2) * G₀
  have hU_m_le : ∀ m : ℕ, (2 : ℝ) ^ m * ∑ p ∈ S, U m p ≤ K_ls * ((2 : ℝ) ^ m / (m.factorial : ℝ)) :=
    fun m ↦ by
      have h1 := sum_primChars_sobolev_gallagher_le hQ L hAB S hS_sub (a m)
      have h2 : (B - A) * ((Q : ℝ) ^ 2 + π * L) *
            ((3 / 2 : ℝ) + (1 / 2 : ℝ) * (Real.log L) ^ 2) *
            ∑ n ∈ Finset.Icc 1 L, ‖a m n‖ ^ 2 ≤ K_ls / (m.factorial : ℝ) ^ 2 :=
        (mul_le_mul_of_nonneg_left (ha_l2 m) (by
          have : 0 ≤ B - A := sub_nonneg.mpr hAB; positivity)).trans_eq (by dsimp [K_ls]; ring)
      have hG0 : 0 ≤ G₀ := Finset.sum_nonneg fun _ _ ↦ by positivity
      have hK_nn : 0 ≤ K_ls := by have : 0 ≤ B - A := sub_nonneg.mpr hAB; dsimp [K_ls]; positivity
      have hfac1 : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
      have hfac_sq : (m.factorial : ℝ) ≤ (m.factorial : ℝ) ^ 2 := by nlinarith
      exact ((mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)).trans_eq
        (by ring : _ = K_ls * ((2 : ℝ) ^ m / (m.factorial : ℝ) ^ 2))).trans (by gcongr)
  have hU_sum_m : Summable fun m : ℕ ↦ (2 : ℝ) ^ m * ∑ p ∈ S, U m p :=
    ((Real.summable_pow_div_factorial 2).mul_left K_ls).of_nonneg_of_le
      (fun m ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ ↦ hU_nn m p)) hU_m_le
  have hU_sum_p : ∀ p ∈ S, Summable fun m : ℕ ↦ (2 : ℝ) ^ m * U m p := fun p hp ↦
    hU_sum_m.of_nonneg_of_le (fun m ↦ mul_nonneg (by positivity) (hU_nn m p)) (fun m ↦
      mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun p' ↦ U m p') (fun p' _ ↦ hU_nn m p') hp) (by positivity))
  have hchar_bd : ∀ p ∈ S, V ^ 2 ≤ 2 * ∑' m : ℕ, (2 : ℝ) ^ m * U m p := by
    intro p hp; obtain ⟨ρ, hρ_lo, hρ_hi, hρ_im, hval⟩ := hS_val p hp
    set δ : ℝ := ρ.re - σ; set τ : ℝ := ρ.im
    have hdec := norm_dyadic_sum_decouple_re hM (σ := σ) (δ := δ) (τ := τ)
      (by dsimp [δ]; linarith) (by dsimp [δ]; linarith) (fun n ↦ c n * p.2 n)
    rw [show (((σ + δ : ℝ) : ℂ) + (τ : ℂ) * I) = ρ by apply Complex.ext <;> simp [δ, τ]] at hdec
    have ha_eq : ∀ m : ℕ, dirichletPoly (Finset.Ioc M (2 * M))
        (fun n ↦ c n * p.2 n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
          (((-Real.log ((n : ℝ) / M)) ^ m / (m.factorial : ℝ) : ℝ) : ℂ)) τ =
        dirichletPoly (Finset.Icc 1 L) (fun n ↦ a m n * p.2 n) τ := fun m ↦ by
      rw [dirichletPoly_apply (fun n hn ↦ by rw [Finset.mem_Ioc] at hn; omega),
        dirichletPoly_apply (fun n hn ↦ (Finset.mem_Icc.mp hn).1)]
      change ∑ n ∈ Finset.Ioc M L, _ = _
      rw [← Finset.sum_subset hsub_Icc (fun n _ hn ↦ by
        have ha0 : a m n = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hn; simp [ha0])]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have ha_v : a m n = c n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) *
          (((-Real.log ((n : ℝ) / M)) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) :=
        ite_eq_left_iff.mpr fun h ↦ absurd hn h
      rw [ha_v]; ring
    have hsob : ∀ m : ℕ,
        ‖dirichletPoly (Finset.Icc 1 L) (fun n ↦ a m n * p.2 n) τ‖ ^ 2 ≤ U m p := fun m ↦ by
      have h1 := dirichletPoly_norm_sq_sobolev_zero_le (Finset.Icc 1 L)
        (fun n ↦ a m n * p.2 n) τ (δ := 1) (lam := 1) zero_lt_one zero_lt_one
      norm_num at h1; have habs := abs_le.mp hρ_im
      have hmono : ∀ (F : ℝ → ℝ), Continuous F → (∀ t, 0 ≤ F t) →
          ∫ t in (τ - 1 / 2)..(τ + 1 / 2), F t ≤ ∫ t in A..B, F t := fun F hF hFnn ↦ by
        rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le hAB]
        exact MeasureTheory.setIntegral_mono_set
          (hF.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          (Eventually.of_forall hFnn) (Eventually.of_forall fun t ht ↦
            ⟨(by dsimp [A, τ]; linarith : A ≤ τ - 1 / 2).trans_lt ht.1,
              ht.2.trans (by dsimp [B, τ]; linarith)⟩)
      exact h1.trans (add_le_add
        (mul_le_mul_of_nonneg_left (hmono _ ((continuous_pow 2).comp
          (continuous_dirichletPoly _ _).norm) fun _ ↦ sq_nonneg _) (by norm_num))
        (mul_le_mul_of_nonneg_left (hmono _ ((continuous_pow 2).comp
          (continuous_dirichletPolyDeriv _ _).norm) fun _ ↦ sq_nonneg _) (by norm_num)))
    have hsum_lhs : Summable fun m : ℕ ↦ (2 : ℝ) ^ m *
        ‖dirichletPoly (Finset.Icc 1 L) (fun n ↦ a m n * p.2 n) τ‖ ^ 2 :=
      (hU_sum_p p hp).of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ by gcongr; exact hsob m)
    have hdec' : ‖∑ n ∈ Finset.Ioc M (2 * M), c n * p.2 n * (n : ℂ) ^ (-ρ)‖ ^ 2 ≤
        2 * ∑' m : ℕ, (2 : ℝ) ^ m *
          ‖dirichletPoly (Finset.Icc 1 L) (fun n ↦ a m n * p.2 n) τ‖ ^ 2 := by
      simpa only [ha_eq] using hdec
    exact (pow_le_pow_left₀ hV.le hval 2).trans (hdec'.trans (mul_le_mul_of_nonneg_left
      (hsum_lhs.tsum_le_tsum (fun m ↦ by gcongr; exact hsob m) (hU_sum_p p hp)) (by norm_num)))
  have hexp2_le : ∑' m : ℕ, (2 : ℝ) ^ m / (m.factorial : ℝ) ≤ 8 := by
    rw [show (∑' m : ℕ, (2 : ℝ) ^ m / (m.factorial : ℝ)) = Real.exp 2 by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div],
      show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hG0 : 0 ≤ G₀ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hK_ls_nn : 0 ≤ K_ls := by
    have : 0 ≤ B - A := sub_nonneg.mpr hAB; dsimp [K_ls]; positivity
  have hcard_mul_V2 : (S.card : ℝ) * V ^ 2 ≤ 16 * K_ls := by
    calc (S.card : ℝ) * V ^ 2 = ∑ _p ∈ S, V ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S, 2 * ∑' m : ℕ, (2 : ℝ) ^ m * U m p := Finset.sum_le_sum hchar_bd
      _ = 2 * ∑' m : ℕ, (2 : ℝ) ^ m * ∑ p ∈ S, U m p := by
          rw [← Finset.mul_sum, ← Summable.tsum_finsetSum hU_sum_p]
          exact congrArg _ (tsum_congr fun m ↦ (Finset.mul_sum _ _ _).symm)
      _ ≤ 2 * ∑' m : ℕ, K_ls * ((2 : ℝ) ^ m / (m.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (hU_sum_m.tsum_le_tsum hU_m_le
            ((Real.summable_pow_div_factorial 2).mul_left K_ls)) (by norm_num)
      _ = 2 * (K_ls * ∑' m : ℕ, (2 : ℝ) ^ m / (m.factorial : ℝ)) := by rw [tsum_mul_left]
      _ ≤ 16 * K_ls := by nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hV)]
  refine hcard_mul_V2.trans ?_
  have h1 : (3 / 2 : ℝ) + (1 / 2 : ℝ) * (Real.log L) ^ 2 ≤ 8 * (1 + (Real.log L) ^ 2) := by
    nlinarith [sq_nonneg (Real.log L)]
  have h2 : 0 ≤ (H + 1) * ((Q : ℝ) ^ 2 + π * L) := by positivity
  dsimp [K_ls]; rw [show B - A = 2 * (H + 1) by dsimp [A, B]; ring]
  nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hG0) h2]

/-- Dyadic `L²` energy bound for smoothed mollifier coefficients bounded by `iterDivCount 2`. -/
private lemma sum_mollifier_dyadic_l2_le {M : ℕ} (hM : 1 ≤ M) {η : ℝ} (hη : η ≤ 1 / 8)
    {c : ℕ → ℂ} (hc : ∀ n ∈ Finset.Ioc M (2 * M), ‖c n‖ ≤ (iterDivCount 2 n : ℝ)) :
    ∑ n ∈ Finset.Ioc M (2 * M), ‖c n‖ ^ 2 * (n : ℝ) ^ (-2 * (1 - η)) ≤
      2 * (M : ℝ) ^ (2 * η - 1) * (1 + Real.log ((2 * M : ℕ) : ℝ)) ^ 3 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hstep : ∀ n ∈ Finset.Ioc M (2 * M),
      ‖c n‖ ^ 2 * (n : ℝ) ^ (-2 * (1 - η)) ≤
        (M : ℝ) ^ (2 * η - 2) * (iterDivCount 4 n : ℝ) := fun n hn ↦ by
    have hsq : (iterDivCount 2 n : ℝ) ^ 2 ≤ (iterDivCount 4 n : ℝ) := by
      rw [sq]; exact_mod_cast iterDivCount_mul_iterDivCount_le 2 2 n
    have hrpow : (n : ℝ) ^ (-2 * (1 - η)) ≤ (M : ℝ) ^ (2 * η - 2) := by
      rw [show -2 * (1 - η) = 2 * η - 2 by ring]
      exact Real.rpow_le_rpow_of_nonpos hM_pos
        (by exact_mod_cast (Finset.mem_Ioc.mp hn).1.le) (by linarith)
    exact ((mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hc n hn) 2) hrpow
      (Real.rpow_nonneg (Nat.cast_nonneg n) _) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hM_pos.le _))).trans_eq (mul_comm _ _)
  calc ∑ n ∈ Finset.Ioc M (2 * M), ‖c n‖ ^ 2 * (n : ℝ) ^ (-2 * (1 - η))
      ≤ (M : ℝ) ^ (2 * η - 2) * ∑ n ∈ Finset.Ioc M (2 * M), (iterDivCount 4 n : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hstep
    _ ≤ (M : ℝ) ^ (2 * η - 2) * ∑ n ∈ Finset.Icc 1 (2 * M), (iterDivCount 4 n : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (fun n hn ↦ by rw [Finset.mem_Ioc] at hn; rw [Finset.mem_Icc]; omega)
          fun _ _ _ ↦ by positivity) (by positivity)
    _ ≤ (M : ℝ) ^ (2 * η - 2) * (((2 * M : ℕ) : ℝ) * (1 + Real.log ((2 * M : ℕ) : ℝ)) ^ 3) :=
        mul_le_mul_of_nonneg_left (sum_iterDivCount_le 4 (by omega) (2 * M) (by omega))
          (by positivity)
    _ = 2 * (M : ℝ) ^ (2 * η - 1) * (1 + Real.log ((2 * M : ℕ) : ℝ)) ^ 3 := by
        have hM1 : (M : ℝ) ^ (2 * η - 2) * (M : ℝ) = (M : ℝ) ^ (2 * η - 1) := by
          conv_lhs => rhs; rw [← Real.rpow_one (M : ℝ)]
          rw [← Real.rpow_add hM_pos]; congr 1; ring
        push_cast; linear_combination 2 * (1 + Real.log (2 * (M : ℝ))) ^ 3 * hM1

/-- Per-shell cardinality bound linear in `H` (`1 ≤ H`) for `(M, 2M]` with `Q ^ 2 ≤ M ≤ Q ^ 64`. -/
private lemma card_dyadic_shell_mul_height_le {Q M K : ℕ} (hQ : 400 ≤ Q) (hM_lo : Q ^ 2 ≤ M)
    (hM_hi : M ≤ Q ^ 64) (hK_pos : 1 ≤ K) (hK_le : (K : ℝ) ≤ 128 * (1 + Real.log (Q : ℝ)))
    {η H : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / 8) (hH1 : 1 ≤ H)
    {c : ℕ → ℂ} (hc : ∀ n ∈ Finset.Ioc M (2 * M), ‖c n‖ ≤ (iterDivCount 2 n : ℝ))
    (S : Finset (Σ q : ℕ, DirichletCharacter ℂ q))
    (hS_sub : ∀ p ∈ S, 1 ≤ p.1 ∧ p.1 ≤ Q ∧ p.2.IsPrimitive)
    (hS_val : ∀ p ∈ S, ∃ ρ : ℂ, 1 - η ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ H ∧
      (1 / (4 * (K : ℝ))) ≤ ‖∑ n ∈ Finset.Ioc M (2 * M), c n * p.2 n * (n : ℂ) ^ (-ρ)‖) :
    (S.card : ℝ) ≤ (2 ^ 62 : ℝ) * H * (1 + Real.log (Q : ℝ)) ^ 7 * (Q : ℝ) ^ (128 * η) := by
  have hM_ge1 : 1 ≤ M := le_trans (by nlinarith) hM_lo
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_ge1
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLS := card_primChars_dyadic_large_values_le (Q := Q) (M := M) (by omega) hM_ge1
    (σ := 1 - η) (H := H) (V := 1 / (4 * (K : ℝ))) (by linarith) (by positivity) c S hS_sub
    (fun p hp ↦ by obtain ⟨ρ, h1, h2, h3, h4⟩ := hS_val p hp; exact ⟨ρ, h1, by linarith, h3, h4⟩)
  have hG0 := sum_mollifier_dyadic_l2_le hM_ge1 hη_le hc
  have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Q by omega))
  have hlog2M_nn : 0 ≤ Real.log ((2 * M : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * M by omega))
  have hH_add : H + 1 ≤ 2 * H := by linarith
  have hQM : (Q : ℝ) ^ 2 + π * ((2 * M : ℕ) : ℝ) ≤ 9 * (M : ℝ) := by
    have hQ2M : (Q : ℝ) ^ 2 ≤ (M : ℝ) := by exact_mod_cast hM_lo
    push_cast; nlinarith [Real.pi_le_four]
  have hlog2M : 1 + Real.log ((2 * M : ℕ) : ℝ) ≤ 65 * (1 + Real.log (Q : ℝ)) := by
    have h1 := Real.log_le_log (Nat.cast_pos.mpr (by omega))
      (show ((2 * M : ℕ) : ℝ) ≤ 2 * (Q : ℝ) ^ 64 by exact_mod_cast Nat.mul_le_mul_left 2 hM_hi)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    norm_num at h1; push_cast; linarith [Real.log_two_lt_d9]
  have hlog2M_sq : 1 + (Real.log ((2 * M : ℕ) : ℝ)) ^ 2 ≤
      (1 + Real.log ((2 * M : ℕ) : ℝ)) ^ 2 := by nlinarith
  have hM_2eta : (M : ℝ) * (M : ℝ) ^ (2 * η - 1) ≤ (Q : ℝ) ^ (128 * η) := by
    have hmul : (M : ℝ) * (M : ℝ) ^ (2 * η - 1) = (M : ℝ) ^ (2 * η) := by
      conv_lhs => lhs; rw [← Real.rpow_one (M : ℝ)]
      rw [← Real.rpow_add hM_pos]; congr 1; ring
    rw [hmul]
    exact (Real.rpow_le_rpow hM_pos.le (show (M : ℝ) ≤ (Q : ℝ) ^ 64 by exact_mod_cast hM_hi)
      (by positivity)).trans_eq (by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hQ_pos.le]; congr 1; push_cast; ring)
  have hV2 : 1 / (1 / (4 * (K : ℝ))) ^ 2 = 16 * (K : ℝ) ^ 2 := by
    have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
    field_simp [hK_ne]; ring
  have hK2 : 16 * (K : ℝ) ^ 2 ≤ 2 ^ 18 * (1 + Real.log (Q : ℝ)) ^ 2 := by
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg K) hK_le 2, sq_nonneg (1 + Real.log (Q : ℝ))]
  have hG0_nn : 0 ≤ ∑ n ∈ Finset.Ioc M (2 * M), ‖c n‖ ^ 2 * (n : ℝ) ^ (-2 * (1 - η)) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hnum : (256 * 2 * 9 * 2 ^ 18 * 2 * 65 ^ 5 : ℝ) ≤ 2 ^ 62 := by norm_num
  calc (S.card : ℝ)
      ≤ 256 * (H + 1) * ((Q : ℝ) ^ 2 + π * (2 * M : ℕ)) * (1 + (Real.log (2 * M : ℕ)) ^ 2) *
          (16 * (K : ℝ) ^ 2) *
            ∑ n ∈ Finset.Ioc M (2 * M), ‖c n‖ ^ 2 * (n : ℝ) ^ (-2 * (1 - η)) := by
        rw [← hV2]; simpa [div_eq_mul_inv, mul_assoc] using hLS
    _ ≤ 256 * (2 * H) * (9 * (M : ℝ)) *
          (1 + Real.log ((2 * M : ℕ) : ℝ)) ^ 2 * (2 ^ 18 * (1 + Real.log (Q : ℝ)) ^ 2) *
          (2 * (M : ℝ) ^ (2 * η - 1) *
            (1 + Real.log ((2 * M : ℕ) : ℝ)) ^ 3) := by gcongr
    _ = (256 * 2 * 9 * 2 ^ 18 * 2) * H * (1 + Real.log (Q : ℝ)) ^ 2 *
          (1 + Real.log ((2 * M : ℕ) : ℝ)) ^ 5 * ((M : ℝ) * (M : ℝ) ^ (2 * η - 1)) := by ring
    _ ≤ (256 * 2 * 9 * 2 ^ 18 * 2) * H * (1 + Real.log (Q : ℝ)) ^ 2 *
          (65 * (1 + Real.log (Q : ℝ))) ^ 5 * (Q : ℝ) ^ (128 * η) := by
        have hpow5 := pow_le_pow_left₀ (by linarith) hlog2M 5; gcongr
    _ = (256 * 2 * 9 * 2 ^ 18 * 2 * 65 ^ 5) * H * (1 + Real.log (Q : ℝ)) ^ 7 *
          (Q : ℝ) ^ (128 * η) := by ring
    _ ≤ (2 ^ 62 : ℝ) * H * (1 + Real.log (Q : ℝ)) ^ 7 * (Q : ℝ) ^ (128 * η) := by gcongr

/-- Trivial upper bound `#(exceptionalPrimChars Q σ H) ≤ Q ^ 2` for any `Q : ℕ` and `σ, H : ℝ`. -/
private lemma card_exceptionalPrimChars_le_sq (Q : ℕ) (σ H : ℝ) :
    ((exceptionalPrimChars Q σ H).card : ℝ) ≤ (Q : ℝ) ^ 2 := by
  have hsub : exceptionalPrimChars Q σ H ⊆
      (Finset.Icc 2 Q).sigma fun q ↦ (Finset.univ : Finset (DirichletCharacter ℂ q)) :=
    fun p hp ↦ by
      rw [mem_exceptionalPrimChars] at hp
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hp.1, hp.2.1⟩, Finset.mem_univ _⟩
  have hc1 := (Finset.card_le_card hsub).trans_eq (Finset.card_sigma _ _)
  have hc2 : ∑ q ∈ Finset.Icc 2 Q, Fintype.card (DirichletCharacter ℂ q) ≤ Q * Q := by
    calc ∑ q ∈ Finset.Icc 2 Q, Fintype.card (DirichletCharacter ℂ q)
        ≤ ∑ _q ∈ Finset.Icc 2 Q, Q := Finset.sum_le_sum fun q hq ↦ by
          rw [Finset.mem_Icc] at hq; have : NeZero q := ⟨by omega⟩
          rw [← Nat.card_eq_fintype_card,
            DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
          exact (Nat.totient_le q).trans hq.2
      _ ≤ Q * Q := by rw [Finset.sum_const, smul_eq_mul]; gcongr; rw [Nat.card_Icc]; omega
  exact_mod_cast (hc1.trans hc2).trans_eq (sq Q).symm

/-- Pairwise-disjoint dyadic covering of `(X₀, X₀ * N]` by `K = Nat.clog 2 N` shells. -/
private lemma dyadic_cover_Ioc {X₀ N : ℕ} (hX₀ : 1 ≤ X₀) (hN : 2 ≤ N) :
    let K := Nat.clog 2 N
    1 ≤ K ∧ Finset.Ioc X₀ (X₀ * N) ⊆
      ((Finset.range K).biUnion fun k ↦ Finset.Ioc (X₀ * 2 ^ k) (2 * (X₀ * 2 ^ k))) ∧
    Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ)
      (fun k ↦ Finset.Ioc (X₀ * 2 ^ k) (2 * (X₀ * 2 ^ k))) := by
  set K : ℕ := Nat.clog 2 N
  refine ⟨Nat.clog_pos (by omega) (by omega), fun n hn ↦ ?_, fun k₁ _ k₂ _ hne ↦ ?_⟩
  · rw [Finset.mem_Ioc] at hn
    have hn_le : n ≤ X₀ * 2 ^ K :=
      hn.2.trans (Nat.mul_le_mul_left X₀ (Nat.le_pow_clog (by omega) _))
    set r : ℕ := (n - 1) / X₀
    have hr_pos : 1 ≤ r := (Nat.le_div_iff_mul_le hX₀).mpr (by omega)
    set k : ℕ := Nat.log 2 r
    have hk_lo : 2 ^ k ≤ r := Nat.pow_log_le_self 2 (by omega)
    have hk_hi : r < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) r
    have hk_lt_K : k < K := by
      by_contra hge; push Not at hge
      have h2 := (Nat.le_div_iff_mul_le hX₀).mp ((Nat.pow_le_pow_right (by omega) hge).trans hk_lo)
      rw [mul_comm] at h2; omega
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt_K, Finset.mem_Ioc.mpr ⟨?_, ?_⟩⟩
    · have h1 := (Nat.le_div_iff_mul_le hX₀).mp hk_lo; rw [mul_comm] at h1; omega
    · have h1 := (Nat.div_lt_iff_lt_mul hX₀).mp hk_hi
      have h2 : 2 ^ (k + 1) * X₀ = 2 * (X₀ * 2 ^ k) := by rw [pow_succ']; ring
      omega
  · change Disjoint _ _; rw [Finset.disjoint_left]; intro n hn1 hn2
    rw [Finset.mem_Ioc] at hn1 hn2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := Nat.mul_le_mul_left X₀
        (show 2 * 2 ^ k₁ ≤ 2 ^ k₂ by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) hlt)
      have : X₀ * (2 * 2 ^ k₁) = 2 * (X₀ * 2 ^ k₁) := by ring
      omega
    · have h1 := Nat.mul_le_mul_left X₀
        (show 2 * 2 ^ k₂ ≤ 2 ^ k₁ by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) hgt)
      have : X₀ * (2 * 2 ^ k₂) = 2 * (X₀ * 2 ^ k₂) := by ring
      omega

/-- Large-`Q` (`Q ≥ 400`, `C_det ≤ Q`) arbitrary-height (`1 ≤ H ≤ Q`) dyadic zero-density bound
`#(exceptionalPrimChars Q (1 - η) H) ≤ 2 ^ 69 * H * (1 + log Q) ^ 8 * Q ^ (128 * η)`. -/
private lemma card_exceptionalPrimChars_large_Q_mul_height_le {Q : ℕ} {C_det η H : ℝ}
    (hdet : ∀ {Q' q X₀ : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q},
      χ ≠ 1 → q ≤ Q' → 1 ≤ X₀ → ∀ {H' Y : ℝ}, 1 ≤ H' → 6144 ≤ Y →
      C_det * (Q' : ℝ) * Real.sqrt (X₀ : ℝ) * H' ≤ Y ^ (1 / 4 : ℝ) →
      ∀ {ρ : ℂ}, 3 / 4 ≤ ρ.re → |ρ.im| ≤ H' → χ.LFunction ρ = 0 →
      (1 / 4 : ℝ) ≤ ‖∑ n ∈ Finset.Ioc X₀ ⌊Y ^ 2⌋₊,
        mollifierConv X₀ n * χ n * (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Y) : ℂ)‖)
    (hQ400 : 400 ≤ Q) (hQC : C_det ≤ (Q : ℝ)) (hη_pos : 0 < η) (hη_le : η ≤ 1 / 8)
    (hH1 : 1 ≤ H) (hHQ : H ≤ (Q : ℝ)) :
    ((exceptionalPrimChars Q (1 - η) H).card : ℝ) ≤
      (2 ^ 69 : ℝ) * H * (1 + Real.log (Q : ℝ)) ^ 8 * (Q : ℝ) ^ (128 * η) := by
  classical
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (show 1 ≤ Q by omega)
  have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQ_ge1
  set X₀ : ℕ := Q ^ 2
  set Y : ℝ := (Q : ℝ) ^ 32
  have hX₀_ge1 : 1 ≤ X₀ := by dsimp [X₀]; nlinarith
  have hY_ge : 6144 ≤ Y := by
    have hQ4 : (400 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ400
    have h2 : (Q : ℝ) ^ 2 ≤ (Q : ℝ) ^ 32 := pow_le_pow_right₀ hQ_ge1 (by omega)
    dsimp [Y]; nlinarith
  have hY_cond : C_det * (Q : ℝ) * Real.sqrt (X₀ : ℝ) * H ≤ Y ^ (1 / 4 : ℝ) := by
    have hsqrt : Real.sqrt (X₀ : ℝ) = (Q : ℝ) := by
      dsimp [X₀]; rw [Nat.cast_pow, Real.sqrt_sq hQ_pos.le]
    have hY14 : Y ^ (1 / 4 : ℝ) = (Q : ℝ) ^ 8 := by
      dsimp [Y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hQ_pos.le]; norm_num
    rw [hsqrt, hY14]
    exact (by gcongr : C_det * (Q : ℝ) * (Q : ℝ) * H ≤
      (Q : ℝ) * (Q : ℝ) * (Q : ℝ) * (Q : ℝ)).trans
      ((by ring : (Q : ℝ) * (Q : ℝ) * (Q : ℝ) * (Q : ℝ) = (Q : ℝ) ^ 4).le.trans
        (pow_le_pow_right₀ hQ_ge1 (by omega)))
  have hY2_eq : ⌊Y ^ 2⌋₊ = Q ^ 64 := by
    rw [show Y ^ 2 = ((Q ^ 64 : ℕ) : ℝ) by dsimp [Y]; push_cast; ring, Nat.floor_natCast]
  obtain ⟨hK_pos, hcover0, hdisj⟩ := dyadic_cover_Ioc hX₀_ge1
    (le_trans (by omega : 2 ≤ Q) (by
      simpa using Nat.pow_le_pow_right (show 0 < Q by omega) (show 1 ≤ 62 by omega)))
  set K : ℕ := Nat.clog 2 (Q ^ 62)
  have hcover : Finset.Ioc X₀ (Q ^ 64) ⊆
      (Finset.range K).biUnion fun k ↦ Finset.Ioc (X₀ * 2 ^ k) (2 * (X₀ * 2 ^ k)) := by
    rwa [show X₀ * Q ^ 62 = Q ^ 64 by dsimp [X₀]; ring] at hcover0
  have hK_le : (K : ℝ) ≤ 128 * (1 + Real.log (Q : ℝ)) := by
    have hlt : 2 ^ (K - 1) < Q ^ 62 := (Nat.lt_clog_iff_pow_lt (by omega)).mp (by omega)
    have h := Real.log_le_log (by positivity) (show ((2 : ℝ) ^ (K - 1)) ≤ (Q : ℝ) ^ 62 by
      exact_mod_cast hlt.le)
    rw [Real.log_pow, Real.log_pow, Nat.cast_sub hK_pos, Nat.cast_one] at h; push_cast at h
    nlinarith [Real.log_two_gt_d9]
  set c_mol : ℕ → ℂ := fun n ↦
    if n ≤ Q ^ 64 then mollifierConv X₀ n * (Real.exp (-(n : ℝ) / Y) : ℂ) else 0
  have hc_mol_bd : ∀ n : ℕ, ‖c_mol n‖ ≤ (iterDivCount 2 n : ℝ) := fun n ↦ by
    dsimp only [c_mol]; split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul (norm_mollifierConv_le_iterDivCount X₀ n)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith)
          (by dsimp [Y]; positivity))) (Real.exp_pos _).le (by positivity)).trans_eq (mul_one _)
    · simp
  set E : ℕ → Finset (Σ q : ℕ, DirichletCharacter ℂ q) := fun k ↦
    (exceptionalPrimChars Q (1 - η) H).filter fun p ↦
      ∃ ρ : ℂ, 1 - η ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ H ∧
        (1 / (4 * (K : ℝ))) ≤ ‖∑ n ∈ Finset.Ioc (X₀ * 2 ^ k) (2 * (X₀ * 2 ^ k)),
          c_mol n * p.2 n * (n : ℂ) ^ (-ρ)‖
  have hE_cover : exceptionalPrimChars Q (1 - η) H ⊆ (Finset.range K).biUnion E := by
    intro p hp; have hp_mem := hp; rw [mem_exceptionalPrimChars] at hp
    obtain ⟨hp2, hpQ, hp_prim, hnot_all⟩ := hp
    have : NeZero p.1 := ⟨by omega⟩
    have hnot : ¬ HasNoZeroInBox p.2 (1 - η) H := hnot_all
    have hp_ne1 : p.2 ≠ 1 := fun h1 ↦ by
      have hc := (isPrimitive_def p.2).mp hp_prim; rw [h1, conductor_one] at hc; omega
    rw [hasNoZeroInBox_iff] at hnot; push Not at hnot
    obtain ⟨ρ, hρ_lo, hρ_hi, hρ_im, hLρ⟩ := hnot
    have hdet_p := hdet hp_ne1 hpQ hX₀_ge1 hH1 hY_ge hY_cond (by linarith) hρ_im hLρ
    have hsum_split : ∑ n ∈ Finset.Ioc X₀ (Q ^ 64),
        mollifierConv X₀ n * p.2 n * (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Y) : ℂ) =
      ∑ k ∈ Finset.range K, ∑ n ∈ Finset.Ioc (X₀ * 2 ^ k) (2 * (X₀ * 2 ^ k)),
        c_mol n * p.2 n * (n : ℂ) ^ (-ρ) := by
      calc ∑ n ∈ Finset.Ioc X₀ (Q ^ 64),
              mollifierConv X₀ n * p.2 n * (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Y) : ℂ)
          = ∑ n ∈ Finset.Ioc X₀ (Q ^ 64), c_mol n * p.2 n * (n : ℂ) ^ (-ρ) :=
            Finset.sum_congr rfl fun n hn ↦ by
              have hc : c_mol n = mollifierConv X₀ n * (Real.exp (-(n : ℝ) / Y) : ℂ) :=
                ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ioc.mp hn).2 h
              rw [hc]; ring
        _ = ∑ n ∈ (Finset.range K).biUnion (fun k ↦ Finset.Ioc (X₀ * 2 ^ k) (2 * (X₀ * 2 ^ k))),
              c_mol n * p.2 n * (n : ℂ) ^ (-ρ) := by
            refine Finset.sum_subset hcover fun n hn hn_not ↦ ?_
            obtain ⟨k, _, hnk⟩ := Finset.mem_biUnion.mp hn
            rw [Finset.mem_Ioc] at hnk hn_not
            have hgt : ¬ n ≤ Q ^ 64 := by
              have := lt_of_le_of_lt
                (Nat.le_mul_of_pos_right X₀ (Nat.one_le_pow _ _ (by omega))) hnk.1
              omega
            simp [c_mol, hgt]
        _ = ∑ k ∈ Finset.range K, ∑ n ∈ Finset.Ioc (X₀ * 2 ^ k) (2 * (X₀ * 2 ^ k)),
              c_mol n * p.2 n * (n : ℂ) ^ (-ρ) := Finset.sum_biUnion hdisj
    rw [hY2_eq, hsum_split] at hdet_p
    by_contra hnone; rw [Finset.mem_biUnion] at hnone; push Not at hnone
    have hsum_lt : ‖∑ k ∈ Finset.range K, ∑ n ∈ Finset.Ioc (X₀ * 2 ^ k) (2 * (X₀ * 2 ^ k)),
          c_mol n * p.2 n * (n : ℂ) ^ (-ρ)‖ < 1 / 4 := by
      have hterm : ∀ k ∈ Finset.range K, ‖∑ n ∈ Finset.Ioc (X₀ * 2 ^ k) (2 * (X₀ * 2 ^ k)),
          c_mol n * p.2 n * (n : ℂ) ^ (-ρ)‖ < 1 / (4 * (K : ℝ)) := fun k hk ↦ by
        have hnotE := hnone k hk; simp only [E, Finset.mem_filter, hp_mem, true_and] at hnotE
        push Not at hnotE; exact hnotE ρ hρ_lo hρ_hi hρ_im
      have hlt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hterm
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
      have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
      exact (norm_sum_le _ _).trans_lt (hlt.trans_eq (by field_simp [hK_ne]))
    linarith
  have hEk_bd : ∀ k ∈ Finset.range K, ((E k).card : ℝ) ≤
      (2 ^ 62 : ℝ) * H * (1 + Real.log (Q : ℝ)) ^ 7 * (Q : ℝ) ^ (128 * η) := fun k hk ↦ by
    have hlt : 2 ^ k < Q ^ 62 := (Nat.lt_clog_iff_pow_lt (by omega)).mp (Finset.mem_range.mp hk)
    exact card_dyadic_shell_mul_height_le hQ400
      (Nat.le_mul_of_pos_right X₀ (Nat.one_le_pow _ _ (by omega)))
      ((Nat.mul_le_mul_left X₀ hlt.le).trans_eq (by dsimp [X₀]; ring))
      hK_pos hK_le hη_pos hη_le hH1 (fun n _ ↦ hc_mol_bd n) (E k)
      (fun p hp ↦ by
        have hp' := (Finset.mem_filter.mp hp).1
        rw [mem_exceptionalPrimChars] at hp'; exact ⟨by omega, hp'.2.1, hp'.2.2.1⟩)
      (fun p hp ↦ (Finset.mem_filter.mp hp).2)
  have hcard_sum : ((exceptionalPrimChars Q (1 - η) H).card : ℝ) ≤
      ∑ k ∈ Finset.range K, ((E k).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hE_cover).trans Finset.card_biUnion_le
  calc ((exceptionalPrimChars Q (1 - η) H).card : ℝ)
      ≤ ∑ _k ∈ Finset.range K,
          (2 ^ 62 : ℝ) * H * (1 + Real.log (Q : ℝ)) ^ 7 * (Q : ℝ) ^ (128 * η) :=
        hcard_sum.trans (Finset.sum_le_sum hEk_bd)
    _ = (K : ℝ) * ((2 ^ 62 : ℝ) * H * (1 + Real.log (Q : ℝ)) ^ 7 * (Q : ℝ) ^ (128 * η)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (128 * (1 + Real.log (Q : ℝ))) *
          ((2 ^ 62 : ℝ) * H * (1 + Real.log (Q : ℝ)) ^ 7 * (Q : ℝ) ^ (128 * η)) := by gcongr
    _ = (2 ^ 69 : ℝ) * H * (1 + Real.log (Q : ℝ)) ^ 8 * (Q : ℝ) ^ (128 * η) := by ring

/-- **Arbitrary-height zero-density bound for primitive Dirichlet characters**:
there exists an absolute constant `C₀ > 0` such that for all `Q ≥ 2`, `0 < η ≤ 1 / 8`, and
`1 ≤ H ≤ Q`, at most `C₀ * H * (1 + Real.log Q) ^ 8 * Q ^ (128 * η)` primitive Dirichlet
characters of conductor `2 ≤ q ≤ Q` have a zero in `[1 - η, 1] × [-H, H]`. -/
theorem exists_card_exceptionalPrimChars_le_mul_height :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {Q : ℕ} {η H : ℝ},
      2 ≤ Q → 0 < η → η ≤ 1 / 8 → 1 ≤ H → H ≤ (Q : ℝ) →
      ((exceptionalPrimChars Q (1 - η) H).card : ℝ) ≤
        C₀ * H * (1 + Real.log (Q : ℝ)) ^ 8 * (Q : ℝ) ^ (128 * η) := by
  obtain ⟨C_det, _, hdet⟩ := exists_typeI_mollifier_detector
  set Q₀ : ℕ := max 400 (Nat.ceil C_det)
  set C₀ : ℝ := max (2 ^ 69 : ℝ) ((Q₀ : ℝ) ^ 2 + 1)
  refine ⟨C₀, lt_of_lt_of_le (by positivity) (le_max_right _ _),
    fun {Q η H} hQ hη_pos hη_le hH1 hHQ ↦ ?_⟩
  have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (show 1 ≤ Q by omega)
  have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQ_ge1
  by_cases hQ_small : Q < Q₀
  · have hprod1 : (1 : ℝ) ≤ H * (1 + Real.log (Q : ℝ)) ^ 8 * (Q : ℝ) ^ (128 * η) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hH1 (one_le_pow₀ (by linarith)))
        (Real.one_le_rpow hQ_ge1 (by positivity))
    have hC₀_ge : (Q : ℝ) ^ 2 ≤ C₀ :=
      (show (Q : ℝ) ^ 2 ≤ (Q₀ : ℝ) ^ 2 + 1 by
        nlinarith [show (Q : ℝ) ≤ (Q₀ : ℝ) by exact_mod_cast hQ_small.le]).trans (le_max_right _ _)
    calc ((exceptionalPrimChars Q (1 - η) H).card : ℝ)
        ≤ C₀ * 1 := by
          rw [mul_one]; exact (card_exceptionalPrimChars_le_sq Q (1 - η) H).trans hC₀_ge
      _ ≤ C₀ * (H * (1 + Real.log (Q : ℝ)) ^ 8 * (Q : ℝ) ^ (128 * η)) :=
          mul_le_mul_of_nonneg_left hprod1 (le_trans (by positivity) (le_max_right _ _))
      _ = C₀ * H * (1 + Real.log (Q : ℝ)) ^ 8 * (Q : ℝ) ^ (128 * η) := by ring
  · push Not at hQ_small
    have hbd := card_exceptionalPrimChars_large_Q_mul_height_le hdet
      (le_trans (le_max_left _ _) hQ_small)
      ((Nat.le_ceil C_det).trans (by exact_mod_cast le_trans (le_max_right _ _) hQ_small))
      hη_pos hη_le hH1 hHQ
    exact hbd.trans (by gcongr; exact le_max_left _ _)

/-- **Arbitrary-height zero-density bound for nonprincipal Dirichlet characters modulo `q`**:
there exists an absolute constant `C₀ > 0` such that for every modulus `q ≥ 2` (`[NeZero q]`),
every `0 < η ≤ 1 / 8`, and every `1 ≤ H ≤ q`, at most
`C₀ * H * (1 + Real.log q) ^ 10 * q ^ (128 * η)` nonprincipal characters modulo `q` have a zero
in `[1 - η, 1] × [-H, H]`. -/
theorem exists_card_exceptionalCharsMod_le_mul_height :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {q : ℕ} [NeZero q] {η H : ℝ},
      2 ≤ q → 0 < η → η ≤ 1 / 8 → 1 ≤ H → H ≤ (q : ℝ) →
      ((exceptionalCharsMod q (1 - η) H).card : ℝ) ≤
        C₀ * H * (1 + Real.log (q : ℝ)) ^ 10 * (q : ℝ) ^ (128 * η) := by
  obtain ⟨C₀, hC₀, hprim⟩ := exists_card_exceptionalPrimChars_le_mul_height
  refine ⟨C₀, hC₀, fun {q} _ {η H} hq hη_pos hη_le hH1 hHq ↦ ?_⟩
  have h1 : ((exceptionalCharsMod q (1 - η) H).card : ℝ) ≤
      ((exceptionalPrimChars q (1 - η) H).card : ℝ) :=
    Nat.cast_le.mpr (card_exceptionalCharsMod_le_exceptionalPrimChars q (by linarith) H)
  have h2 := hprim hq hη_pos hη_le hH1 hHq
  have h1_le_log : (1 : ℝ) ≤ 1 + Real.log (q : ℝ) :=
    le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega)))
  have hpow : (1 + Real.log (q : ℝ)) ^ 8 ≤ (1 + Real.log (q : ℝ)) ^ 10 :=
    pow_le_pow_right₀ h1_le_log (by omega)
  exact (h1.trans h2).trans (by gcongr)

/-- **Polylogarithmic-height zero-density bound for nonprincipal Dirichlet characters modulo `q`**:
for every exponent `M ≥ 0`, there exist `C > 0` and a threshold `q₀ ≥ 3` such that for every
modulus `q ≥ q₀` (`[NeZero q]`) and every `0 < η ≤ 1 / 8`, setting `H := (Real.log q) ^ M + 2`,
at most `C * (Real.log q) ^ (M + 10) * q ^ (128 * η)` nonprincipal characters modulo `q` have a
zero in `[1 - η, 1] × [-H, H]`. -/
theorem exists_card_exceptionalCharsMod_polylog_le (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ, 3 ≤ q₀ ∧
      ∀ {q : ℕ} [NeZero q] {η : ℝ},
        q₀ ≤ q → 0 < η → η ≤ 1 / 8 →
        let H : ℝ := (Real.log (q : ℝ)) ^ M + 2
        ((exceptionalCharsMod q (1 - η) H).card : ℝ) ≤
          C * (Real.log (q : ℝ)) ^ (M + 10) * (q : ℝ) ^ (128 * η) := by
  obtain ⟨C₀, hC₀, hmod⟩ := exists_card_exceptionalCharsMod_le_mul_height
  set m : ℕ := Nat.ceil M
  set F : ℝ := ((m + 1).factorial : ℝ)
  set q₀ : ℕ := max 4 (Nat.ceil (Real.exp (2 * F)))
  refine ⟨3072 * C₀, by positivity, q₀, le_trans (by omega : 3 ≤ 4) (le_max_left _ _),
    fun {q} _ {η} hq hη_pos hη_le ↦ ?_⟩
  intro H
  have hq4 : (4 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast le_trans (le_max_left 4 _) hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hF_ge1 : (1 : ℝ) ≤ F := by dsimp [F]; exact_mod_cast Nat.factorial_pos (m + 1)
  have hF_pos : (0 : ℝ) < F := by linarith
  have hexp_le_q : Real.exp (2 * F) ≤ (q : ℝ) :=
    (Nat.le_ceil (Real.exp (2 * F))).trans
      (by exact_mod_cast le_trans (le_max_right 4 _) hq)
  set L : ℝ := Real.log (q : ℝ)
  have hL_ge_2F : 2 * F ≤ L := (Real.le_log_iff_exp_le hq_pos).mpr hexp_le_q
  have hL_ge1 : (1 : ℝ) ≤ L := by linarith
  have hL_pos : (0 : ℝ) < L := by linarith
  have hH_ge1 : 1 ≤ H := by
    have : 0 ≤ L ^ M := Real.rpow_nonneg hL_pos.le M
    dsimp [H, L]; linarith
  have hH_le_q : H ≤ (q : ℝ) := by
    have hLM_le_m : L ^ M ≤ L ^ m := by
      rw [← Real.rpow_natCast L m]
      exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (Nat.le_ceil M)
    have hfac_exp : L ^ (m + 1) / F ≤ (q : ℝ) :=
      (Real.pow_div_factorial_le_exp L hL_pos.le (m + 1)).trans_eq (Real.exp_log hq_pos)
    have hpow_mul : L ^ m * (2 * F) ≤ (q : ℝ) * F := by
      have h1 : L ^ m * L ≤ (q : ℝ) * F := by
        have h2 := (div_le_iff₀ hF_pos).mp hfac_exp
        rwa [pow_succ] at h2
      exact (mul_le_mul_of_nonneg_left hL_ge_2F (pow_nonneg hL_pos.le m)).trans h1
    have hLm_le_half : L ^ m ≤ (q : ℝ) / 2 := by
      rw [le_div_iff₀ zero_lt_two]
      exact le_of_mul_le_mul_right (by linarith : L ^ m * 2 * F ≤ (q : ℝ) * F) hF_pos
    dsimp [H, L]; linarith
  have hcard := hmod (by omega) hη_pos hη_le hH_ge1 hH_le_q
  have hH_le_3LM : H ≤ 3 * L ^ M := by
    have h1 : (1 : ℝ) ≤ L ^ M := Real.one_le_rpow hL_ge1 hM
    dsimp [H, L]; linarith
  have hlog10_le : (1 + L) ^ 10 ≤ 1024 * L ^ (10 : ℝ) := by
    have h1 : (1 + L) ^ 10 ≤ (2 * L) ^ 10 := pow_le_pow_left₀ (by linarith) (by linarith) 10
    rw [mul_pow, show (2 : ℝ) ^ 10 = 1024 by norm_num, ← Real.rpow_natCast L 10] at h1
    exact_mod_cast h1
  have hprod_le : H * (1 + L) ^ 10 ≤ 3072 * L ^ (M + 10) := by
    calc H * (1 + L) ^ 10
        ≤ (3 * L ^ M) * (1024 * L ^ (10 : ℝ)) :=
          mul_le_mul hH_le_3LM hlog10_le (by positivity) (by positivity)
      _ = 3072 * (L ^ M * L ^ (10 : ℝ)) := by ring
      _ = 3072 * L ^ (M + 10) := by rw [← Real.rpow_add hL_pos]
  calc ((exceptionalCharsMod q (1 - η) H).card : ℝ)
      ≤ C₀ * H * (1 + L) ^ 10 * (q : ℝ) ^ (128 * η) := hcard
    _ = C₀ * (H * (1 + L) ^ 10) * (q : ℝ) ^ (128 * η) := by ring
    _ ≤ C₀ * (3072 * L ^ (M + 10)) * (q : ℝ) ^ (128 * η) := by gcongr
    _ = 3072 * C₀ * L ^ (M + 10) * (q : ℝ) ^ (128 * η) := by ring

end Papers.arxiv_2404_17250
