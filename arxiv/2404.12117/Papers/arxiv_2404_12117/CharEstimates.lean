module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander P. Mangerel, "On a Goldbach-Type
   Problem for the Liouville Function", arXiv:2404.12117, https://arxiv.org/abs/2404.12117, DOI:
   https://doi.org/10.1093/imrn/rnae149. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization

import PaperLib.NumberTheory.Analytic.PolyaVinogradov
import PaperLib.NumberTheory.NumberField.SelmerResidue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.NumberTheory.LSeries.BoundaryConvergence.DirichletEulerProduct
import TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta
import TauCeti.NumberTheory.NumberField.Units.Dirichlet
import TauCeti.NumberTheory.QuadraticOrder.Field

/-!
# Analytic Character Sum Estimates and Effective Lower Bounds for $L(1, \chi_D)$

This module proves four self-contained analytic estimates for Dirichlet characters under standard
Lean axioms:

1. **Pólya–Vinogradov tail bound for $L(1, \chi)$**: for any primitive character $\chi \pmod d$
   ($d \ge 2$) and $M \ge 1$,
   $\left|\sum_{1 \le n \le M} \chi(n)/n - L(1, \chi)\right| \le \sqrt{d}(1 + \log d) / M$.
2. **Critical-line partial character sum bound**: splitting $\sum_{1 \le n < d} \chi(n)
   n^{-1/2 - it}$ at $y \ge 1$ and applying discrete Abel summation with Pólya–Vinogradov yields
   the bound $2\sqrt{y} + 3(1 + |t|)\sqrt{d}(1 + \log d)/\sqrt{y}$.
3. **Dirichlet hyperbola estimate for $1 * \chi$**: for any $X \ge 0$ and $D \ge 1$,
   $\left|\sum_{1 \le n \le X} (1 * \chi)(n) - X L(1, \chi)\right| \le D +
   2(X/D)\sqrt{d}(1 + \log d)$.
4. **Effective lower bound on $L(1, \chi_D)$**: combining the quadratic class number formula
   $\kappa_{\mathbb{Q}(\sqrt{D})} = L(1, \chi_D)$ with the effective regulator lower bound gives an
   explicit constant $c_0 > 0$ such that $c_0 / \sqrt{|D|} \le \mathrm{Re} L(1, \chi_D)$
   for every fundamental discriminant $D \ne 1$.

## Main declarations

- `norm_sum_Icc_div_sub_LFunction_one_le`: Pólya–Vinogradov tail bound for partial sums of
  $L(1, \chi)$.
- `norm_sum_Ico_cpow_neg_half_sub_I_le`: split Pólya–Vinogradov bound for
  $\sum_{1 \le n < d} \chi(n) n^{-1/2 - it}$.
- `norm_sum_divisors_sub_mul_LFunction_one_le`: Dirichlet hyperbola asymptotic with explicit
  Pólya–Vinogradov error for $\sum_{1 \le n \le X} (1 * \chi)(n)$.
- `exists_effective_pos_div_sqrt_le_LFunction_one_fundamentalDiscriminantChar`: effective lower
  bound $c_0 / \sqrt{|D|} \le \mathrm{Re} L(1, \chi_D)$ for fundamental discriminants
  $D \ne 1$.
-/

public section

namespace Papers.arxiv_2404_12117

/-! ### Elementary Helpers: Character Norms, Discrete Abel Summation, and Telescoping -/

private lemma norm_char_le_one {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (n : ℕ) :
    ‖χ n‖ ≤ 1 := by
  by_cases hu : IsUnit (n : ZMod d)
  · have hpow : (χ (n : ZMod d)) ^ Fintype.card (ZMod d)ˣ = 1 := by
      rw [← map_pow, ← hu.unit_spec, ← Units.val_pow_eq_pow_val, pow_card_eq_one,
        Units.val_one, map_one]
    exact (Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_ne_zero).le
  · rw [MulChar.map_nonunit χ hu, norm_zero]
    exact zero_le_one

private lemma ne_one_of_isPrimitive {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h1
  rw [DirichletCharacter.isPrimitive_def, h1, DirichletCharacter.conductor_one] at hχ
  omega

private lemma polyaVinogradov_nonneg {d : ℕ} (hd : 2 ≤ d) :
    0 ≤ Real.sqrt d * (1 + Real.log d) := by
  have hlog : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  positivity

private lemma norm_sum_Ioc_nat_le {d : ℕ} (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive) (a b : ℕ) :
    ‖∑ n ∈ Finset.Ioc a b, χ n‖ ≤ Real.sqrt d * (1 + Real.log d) := by
  have hbij : ∑ n ∈ Finset.Ioc a b, χ n = ∑ n ∈ Finset.Ioc (a : ℤ) (b : ℤ), χ n := by
    refine Finset.sum_nbij (fun n : ℕ ↦ (n : ℤ))
      (fun n hn ↦ by simp only [Finset.mem_Ioc] at hn ⊢; omega)
      (fun _ _ _ _ h ↦ Int.ofNat.inj h)
      (fun z hz ↦ by
        simp only [Finset.mem_coe, Finset.mem_Ioc] at hz
        exact ⟨z.toNat, by simp only [Finset.mem_coe, Finset.mem_Ioc]; omega,
          by dsimp only; omega⟩)
      (fun _ _ ↦ by simp)
  rw [hbij]
  exact hχ.norm_sum_Ioc_le_polyaVinogradov hd a b

private lemma sum_Ico_sub_succ {a b : ℕ} (hab : a ≤ b) (h : ℕ → ℝ) :
    ∑ k ∈ Finset.Ico a b, (h k - h (k + 1)) = h a - h b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show a + (m + 1) = (a + m) + 1 by omega, Finset.sum_Ico_succ_top (by omega), ih]
    ring

private lemma abel_sum_Ioc {f g : ℕ → ℂ} {a b : ℕ} (hab : a < b) :
    ∑ n ∈ Finset.Ioc a b, f n * g n =
      (∑ n ∈ Finset.Ioc a b, f n) * g b +
        ∑ k ∈ Finset.Ico (a + 1) b, (∑ n ∈ Finset.Ioc a k, f n) * (g k - g (k + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
  clear hab
  induction m with
  | zero =>
    have hIoc : Finset.Ioc a (a + 1) = {a + 1} := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    simp [hIoc]
  | succ m ih =>
    have hstep : a + 1 + (m + 1) = (a + 1 + m) + 1 := by omega
    rw [Nat.succ_eq_add_one] at ih ⊢
    rw [hstep, Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega),
      Finset.sum_Ico_succ_top (by omega), ih]
    ring

/-! ### 1. Pólya–Vinogradov Tail Bound for $L(1, \chi)$ -/

private lemma norm_sum_Ioc_div_le {d : ℕ} (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive) {M K : ℕ} (hM : 1 ≤ M) (hMK : M ≤ K) :
    ‖∑ n ∈ Finset.Ioc M K, χ n / (n : ℂ)‖ ≤ Real.sqrt d * (1 + Real.log d) / (M : ℝ) := by
  set B : ℝ := Real.sqrt d * (1 + Real.log d)
  have hB : 0 ≤ B := polyaVinogradov_nonneg hd
  rcases hMK.eq_or_lt with rfl | hlt
  · simp only [Finset.Ioc_self, Finset.sum_empty, norm_zero]
    exact div_nonneg hB (Nat.cast_nonneg M)
  have habel := abel_sum_Ioc (f := fun n ↦ χ n) (g := fun n ↦ ((n : ℂ))⁻¹) hlt
  have heq : ∑ n ∈ Finset.Ioc M K, χ n / (n : ℂ) =
      ∑ n ∈ Finset.Ioc M K, χ n * ((n : ℂ))⁻¹ := by
    refine Finset.sum_congr rfl fun n _ ↦ div_eq_mul_inv _ _
  have hK_norm : ‖((K : ℂ))⁻¹‖ = (K : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_natCast]
  have hdiff_norm (k : ℕ) (hk : 1 ≤ k) :
      ‖((k : ℂ))⁻¹ - (((k + 1 : ℕ) : ℂ))⁻¹‖ = (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk_le : (k : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_succ k
    have hnonneg : 0 ≤ (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ :=
      sub_nonneg.mpr (inv_anti₀ hk_pos hk_le)
    have hcast : ((k : ℂ))⁻¹ - (((k + 1 : ℕ) : ℂ))⁻¹ =
        (((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg hnonneg]
  have hM1_le : ((M + 1 : ℕ) : ℝ)⁻¹ ≤ (M : ℝ)⁻¹ :=
    inv_anti₀ (Nat.cast_pos.mpr hM) (by exact_mod_cast Nat.le_succ M)
  calc
    ‖∑ n ∈ Finset.Ioc M K, χ n / (n : ℂ)‖
      = ‖(∑ n ∈ Finset.Ioc M K, χ n) * ((K : ℂ))⁻¹ +
          ∑ k ∈ Finset.Ico (M + 1) K,
            (∑ n ∈ Finset.Ioc M k, χ n) * (((k : ℂ))⁻¹ - (((k + 1 : ℕ) : ℂ))⁻¹)‖ := by
        rw [heq, habel]
    _ ≤ ‖(∑ n ∈ Finset.Ioc M K, χ n) * ((K : ℂ))⁻¹‖ +
          ‖∑ k ∈ Finset.Ico (M + 1) K,
            (∑ n ∈ Finset.Ioc M k, χ n) * (((k : ℂ))⁻¹ - (((k + 1 : ℕ) : ℂ))⁻¹)‖ :=
        norm_add_le _ _
    _ ≤ B * (K : ℝ)⁻¹ +
          ∑ k ∈ Finset.Ico (M + 1) K, B * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) := by
        gcongr
        · rw [norm_mul, hK_norm]
          exact mul_le_mul_of_nonneg_right (norm_sum_Ioc_nat_le hd hχ M K) (by positivity)
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
          have hk1 : 1 ≤ k := by
            simp only [Finset.mem_Ico] at hk
            omega
          rw [norm_mul, hdiff_norm k hk1]
          have hsub : 0 ≤ (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ :=
            sub_nonneg.mpr (inv_anti₀ (Nat.cast_pos.mpr hk1) (by exact_mod_cast Nat.le_succ k))
          exact mul_le_mul_of_nonneg_right (norm_sum_Ioc_nat_le hd hχ M k) hsub
    _ = B * ((K : ℝ)⁻¹ + ∑ k ∈ Finset.Ico (M + 1) K, ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹)) := by
        rw [← Finset.mul_sum, ← mul_add]
    _ = B * ((M + 1 : ℕ) : ℝ)⁻¹ := by
        rw [sum_Ico_sub_succ (Nat.succ_le_of_lt hlt) (fun k : ℕ ↦ (k : ℝ)⁻¹)]
        ring
    _ ≤ B * (M : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hM1_le hB
    _ = B / (M : ℝ) := (div_eq_mul_inv B (M : ℝ)).symm

/-- **Pólya–Vinogradov tail bound for $L(1, \chi)$**: for any integer $d \ge 2$, primitive
Dirichlet character $\chi$ modulo $d$, and truncation threshold $M \ge 1$, the difference between
the partial Dirichlet series $\sum_{1 \le n \le M} \chi(n)/n$ and $L(1, \chi)$ has modulus at most
$\sqrt{d}(1 + \log d) / M$. -/
theorem norm_sum_Icc_div_sub_LFunction_one_le {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive) {M : ℕ} (hM : 1 ≤ M) :
    ‖(∑ n ∈ Finset.Icc 1 M, χ n / (n : ℂ)) - χ.LFunction 1‖ ≤
      Real.sqrt d * (1 + Real.log d) / (M : ℝ) := by
  have hχ_ne : χ ≠ 1 := ne_one_of_isPrimitive hd hχ
  have htend : Filter.Tendsto
      (fun K : ℕ ↦ ‖(∑ n ∈ Finset.Icc 1 M, χ n / (n : ℂ)) -
        ∑ n ∈ Finset.Icc 1 K, χ n / (n : ℂ)‖)
      Filter.atTop
      (nhds ‖(∑ n ∈ Finset.Icc 1 M, χ n / (n : ℂ)) - χ.LFunction 1‖) :=
    ((DirichletCharacter.tendsto_sum_Icc_div_LFunction_one χ hχ_ne).const_sub _).norm
  refine le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨M, fun K hMK ↦ ?_⟩)
  have hsplit : Finset.Icc 1 K = Finset.Icc 1 M ∪ Finset.Ioc M K := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Ioc M K) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at hn1 hn2; omega
  have hdiff : (∑ n ∈ Finset.Icc 1 M, χ n / (n : ℂ)) -
      ∑ n ∈ Finset.Icc 1 K, χ n / (n : ℂ) =
      -(∑ n ∈ Finset.Ioc M K, χ n / (n : ℂ)) := by
    rw [hsplit, Finset.sum_union hdisj]; ring
  rw [hdiff, norm_neg]
  exact norm_sum_Ioc_div_le hd hχ hM hMK

/-! ### 2. Critical-Line Partial Character Sum Estimate -/

private lemma sum_Icc_inv_sqrt_le (m : ℕ) :
    ∑ n ∈ Finset.Icc 1 m, (Real.sqrt n)⁻¹ ≤ 2 * Real.sqrt m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm1 : (0 : ℝ) < Real.sqrt (m + 1 : ℕ) := Real.sqrt_pos.mpr (by positivity)
    have hstep : (Real.sqrt (m + 1 : ℕ))⁻¹ ≤ 2 * (Real.sqrt (m + 1 : ℕ) - Real.sqrt m) := by
      rw [inv_le_iff_one_le_mul₀' hm1]
      have hsq : (2 * Real.sqrt m * Real.sqrt (m + 1 : ℕ)) ^ 2 ≤ (2 * (m : ℝ) + 1) ^ 2 := by
        have h1 : (Real.sqrt m) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
        have h2 : (Real.sqrt (m + 1 : ℕ)) ^ 2 = ((m + 1 : ℕ) : ℝ) :=
          Real.sq_sqrt (Nat.cast_nonneg (m + 1))
        have hcalc : (2 * Real.sqrt m * Real.sqrt (m + 1 : ℕ)) ^ 2 =
            4 * (Real.sqrt m) ^ 2 * (Real.sqrt (m + 1 : ℕ)) ^ 2 := by ring
        rw [hcalc, h1, h2]
        push_cast
        nlinarith
      have hprod : 2 * Real.sqrt m * Real.sqrt (m + 1 : ℕ) ≤ 2 * (m : ℝ) + 1 :=
        le_of_sq_le_sq hsq (by positivity)
      have h2 : Real.sqrt (m + 1 : ℕ) * Real.sqrt (m + 1 : ℕ) = (m : ℝ) + 1 := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg (m + 1)), Nat.cast_add, Nat.cast_one]
      nlinarith
    linarith

private lemma norm_natCast_cpow_neg_half_sub_I {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ‖(n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ = (Real.sqrt n)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hre : (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)).re = -(1 / 2 : ℝ) := by
    simp
  rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
    hre, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]

private lemma norm_cpow_neg_half_sub_I_diff_le {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    ‖(k : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) -
      ((k + 1 : ℕ) : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      (1 + 2 * |t|) * ((Real.sqrt k)⁻¹ - (Real.sqrt (k + 1 : ℕ))⁻¹) := by
  let c : ℂ := (1 : ℂ) + 2 * (t : ℂ) * Complex.I
  let φ : ℝ → ℂ := fun x ↦ Complex.exp (c * (Real.log x : ℂ))
  have hφ_eq (n : ℕ) (hn : 1 ≤ n) :
      φ ((Real.sqrt n)⁻¹) = (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Complex.cpow_def_of_ne_zero hn_ne]
    simp only [φ]
    congr 1
    have hlogC : Complex.log (n : ℂ) = (Real.log n : ℂ) := by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, Complex.ofReal_log hn_pos.le]
    have hlogR : Real.log ((Real.sqrt n)⁻¹) = -(Real.log n / 2) := by
      rw [Real.log_inv, Real.log_sqrt hn_pos.le]
    rw [hlogC, hlogR]
    simp only [c]
    push_cast
    ring
  have hderiv (x : ℝ) (hx : 0 < x) :
      HasDerivAt φ (φ x * (c * ((x⁻¹ : ℝ) : ℂ))) x := by
    have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
    have h2 : HasDerivAt (fun u : ℝ ↦ (Real.log u : ℂ)) ((x⁻¹ : ℝ) : ℂ) x :=
      h1.ofReal_comp
    have h3 : HasDerivAt (fun u : ℝ ↦ c * (Real.log u : ℂ)) (c * ((x⁻¹ : ℝ) : ℂ)) x :=
      h2.const_mul c
    have h4 : HasDerivAt (fun u : ℝ ↦ Complex.exp (c * (Real.log u : ℂ)))
        (Complex.exp (c * (Real.log x : ℂ)) * (c * ((x⁻¹ : ℝ) : ℂ))) x :=
      h3.cexp
    exact h4
  have hbound (x : ℝ) (hx : 0 < x) : ‖φ x * (c * ((x⁻¹ : ℝ) : ℂ))‖ ≤ 1 + 2 * |t| := by
    have hre : (c * (Real.log x : ℂ)).re = Real.log x := by
      simp [c]
    have hφ_norm : ‖φ x‖ = x := by
      simp only [φ, Complex.norm_exp, hre, Real.exp_log hx]
    have hxinv_norm : ‖((x⁻¹ : ℝ) : ℂ)‖ = x⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hx.le)]
    have hc_norm : ‖c‖ ≤ 1 + 2 * |t| := by
      calc
        ‖(1 : ℂ) + 2 * (t : ℂ) * Complex.I‖
          ≤ ‖(1 : ℂ)‖ + ‖2 * (t : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = 1 + 2 * |t| := by
          rw [norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_eq_abs, Complex.norm_I, mul_one]
    rw [norm_mul, norm_mul, hφ_norm, hxinv_norm]
    calc
      x * (‖c‖ * x⁻¹) = ‖c‖ * (x * x⁻¹) := by ring
      _ = ‖c‖ := by rw [mul_inv_cancel₀ hx.ne', mul_one]
      _ ≤ 1 + 2 * |t| := hc_norm
  let a : ℝ := (Real.sqrt (k + 1 : ℕ))⁻¹
  let b : ℝ := (Real.sqrt k)⁻¹
  have ha_pos : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hab : a ≤ b := inv_anti₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk))
    (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k))
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := φ) (f' := fun x ↦ φ x * (c * ((x⁻¹ : ℝ) : ℂ))) (s := Set.Icc a b) (C := 1 + 2 * |t|)
    (fun x hx ↦ (hderiv x (lt_of_lt_of_le ha_pos hx.1)).hasDerivWithinAt)
    (fun x hx ↦ hbound x (lt_of_lt_of_le ha_pos hx.1))
    (convex_Icc a b)
    (Set.left_mem_Icc.mpr hab)
    (Set.right_mem_Icc.mpr hab)
  rw [hφ_eq k hk, hφ_eq (k + 1) (by omega)] at hmvt
  simpa only [Real.norm_of_nonneg (sub_nonneg.mpr hab)] using hmvt

/-- **Split Pólya–Vinogradov bound for critical-line character sums**: for any integer $d \ge 2$,
primitive Dirichlet character $\chi$ modulo $d$, real $t$, and split parameter $y \ge 1$,
$\left|\sum_{1 \le n < d} \chi(n) n^{-1/2 - it}\right| \le 2\sqrt{y} +
3(1 + |t|)\sqrt{d}(1 + \log d)/\sqrt{y}$. -/
theorem norm_sum_Ico_cpow_neg_half_sub_I_le {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive) (t : ℝ) {y : ℕ} (hy : 1 ≤ y) :
    ‖∑ n ∈ Finset.Ico 1 d, χ n * (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      2 * Real.sqrt y + 3 * (1 + |t|) * (Real.sqrt d * (1 + Real.log d)) / Real.sqrt y := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  set B : ℝ := Real.sqrt d * (1 + Real.log d)
  have hB : 0 ≤ B := polyaVinogradov_nonneg hd
  set m : ℕ := min (d - 1) y
  have hIco_eq : Finset.Ico 1 d = Finset.Icc 1 m ∪ Finset.Ioc m (d - 1) := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc, m]
    omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Ioc m (d - 1)) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hn1 hn2
    omega
  have hhead : ‖∑ n ∈ Finset.Icc 1 m, χ n * (n : ℂ) ^ (-s)‖ ≤ 2 * Real.sqrt y := by
    calc
      ‖∑ n ∈ Finset.Icc 1 m, χ n * (n : ℂ) ^ (-s)‖
        ≤ ∑ n ∈ Finset.Icc 1 m, ‖χ n * (n : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 m, (Real.sqrt n)⁻¹ := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          rw [norm_mul, norm_natCast_cpow_neg_half_sub_I hn1 t]
          exact mul_le_of_le_one_left (by positivity) (norm_char_le_one χ n)
      _ ≤ 2 * Real.sqrt m := sum_Icc_inv_sqrt_le m
      _ ≤ 2 * Real.sqrt y := by
          gcongr
          exact min_le_right (d - 1) y
  have htail : ‖∑ n ∈ Finset.Ioc m (d - 1), χ n * (n : ℂ) ^ (-s)‖ ≤
      3 * (1 + |t|) * B / Real.sqrt y := by
    by_cases hdy : d - 1 ≤ y
    · have hm : m = d - 1 := min_eq_left hdy
      rw [hm, Finset.Ioc_self, Finset.sum_empty, norm_zero]
      have : 0 ≤ 1 + |t| := by positivity
      positivity
    · have hlt : y < d - 1 := Nat.lt_of_not_ge hdy
      have hm : m = y := min_eq_right hlt.le
      rw [hm]
      have habel := abel_sum_Ioc (f := fun n ↦ χ n) (g := fun n ↦ (n : ℂ) ^ (-s)) hlt
      have hd1_pos : 1 ≤ d - 1 := by omega
      have hsqrt_y_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hy)
      have hsqrt_le : (Real.sqrt (y + 1 : ℕ))⁻¹ ≤ (Real.sqrt y)⁻¹ :=
        inv_anti₀ hsqrt_y_pos (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ y))
      calc
        ‖∑ n ∈ Finset.Ioc y (d - 1), χ n * (n : ℂ) ^ (-s)‖
          = ‖(∑ n ∈ Finset.Ioc y (d - 1), χ n) * ((d - 1 : ℕ) : ℂ) ^ (-s) +
              ∑ k ∈ Finset.Ico (y + 1) (d - 1),
                (∑ n ∈ Finset.Ioc y k, χ n) * ((k : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s))‖ := by
            rw [habel]
        _ ≤ ‖(∑ n ∈ Finset.Ioc y (d - 1), χ n) * ((d - 1 : ℕ) : ℂ) ^ (-s)‖ +
              ‖∑ k ∈ Finset.Ico (y + 1) (d - 1),
                (∑ n ∈ Finset.Ioc y k, χ n) * ((k : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s))‖ :=
            norm_add_le _ _
        _ ≤ B * (Real.sqrt (d - 1 : ℕ))⁻¹ +
              ∑ k ∈ Finset.Ico (y + 1) (d - 1),
                B * ((1 + 2 * |t|) * ((Real.sqrt k)⁻¹ - (Real.sqrt (k + 1 : ℕ))⁻¹)) := by
            gcongr
            · rw [norm_mul, norm_natCast_cpow_neg_half_sub_I hd1_pos t]
              exact mul_le_mul_of_nonneg_right (norm_sum_Ioc_nat_le hd hχ y (d - 1))
                (by positivity)
            · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
              have hk1 : 1 ≤ k := by
                simp only [Finset.mem_Ico] at hk
                omega
              rw [norm_mul]
              exact mul_le_mul (norm_sum_Ioc_nat_le hd hχ y k)
                (norm_cpow_neg_half_sub_I_diff_le hk1 t) (norm_nonneg _) hB
        _ = B * ((Real.sqrt (d - 1 : ℕ))⁻¹ +
              (1 + 2 * |t|) *
                ∑ k ∈ Finset.Ico (y + 1) (d - 1),
                  ((Real.sqrt k)⁻¹ - (Real.sqrt (k + 1 : ℕ))⁻¹)) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
        _ = B * ((Real.sqrt (d - 1 : ℕ))⁻¹ +
              (1 + 2 * |t|) * ((Real.sqrt (y + 1 : ℕ))⁻¹ - (Real.sqrt (d - 1 : ℕ))⁻¹)) := by
            rw [sum_Ico_sub_succ (Nat.succ_le_of_lt hlt) (fun k : ℕ ↦ (Real.sqrt k)⁻¹)]
        _ ≤ B * ((1 + 2 * |t|) * (Real.sqrt (y + 1 : ℕ))⁻¹) := by
            refine mul_le_mul_of_nonneg_left ?_ hB
            have hinv_nonneg : 0 ≤ (Real.sqrt (d - 1 : ℕ))⁻¹ := by positivity
            have habs_nonneg : 0 ≤ |t| := abs_nonneg t
            nlinarith
        _ ≤ B * (3 * (1 + |t|) * (Real.sqrt y)⁻¹) := by
            refine mul_le_mul_of_nonneg_left ?_ hB
            have h12 : 1 + 2 * |t| ≤ 3 * (1 + |t|) := by linarith [abs_nonneg t]
            exact mul_le_mul h12 hsqrt_le (by positivity) (by positivity)
        _ = 3 * (1 + |t|) * B / Real.sqrt y := by
            rw [div_eq_mul_inv]
            ring
  rw [hIco_eq, Finset.sum_union hdisj]
  exact (norm_add_le _ _).trans (add_le_add hhead htail)

/-! ### 3. Dirichlet Hyperbola Estimate for $1 * \chi$ -/

private lemma sum_divisors_hyperbola (f : ℕ → ℂ) (X : ℕ) {D : ℕ} (hD : 1 ≤ D) :
    ∑ n ∈ Finset.Icc 1 X, ∑ k ∈ n.divisors, f k =
      (∑ k ∈ Finset.Icc 1 D, f k * ((X / k : ℕ) : ℂ)) +
        ∑ m ∈ Finset.Icc 1 (X / D), ∑ k ∈ Finset.Ioc D (X / m), f k := by
  let P : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter fun p ↦ p.1 * p.2 ≤ X
  have hLHS : ∑ n ∈ Finset.Icc 1 X, ∑ k ∈ n.divisors, f k = ∑ p ∈ P, f p.1 := by
    rw [← Finset.sum_sigma (f := fun x : (n : ℕ) × ℕ ↦ f x.2)]
    symm
    refine Finset.sum_nbij (fun p : ℕ × ℕ ↦ (⟨p.1 * p.2, p.1⟩ : (n : ℕ) × ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      have hpos : 1 ≤ p.1 * p.2 := Nat.mul_pos hp.1.1.1 hp.1.2.1
      exact ⟨⟨hpos, hp.2⟩, ⟨dvd_mul_right p.1 p.2, by omega⟩⟩
    · intro p₁ hp₁ p₂ _ heq
      simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp₁
      have hfst : p₁.1 * p₁.2 = p₂.1 * p₂.2 := congrArg Sigma.fst heq
      have hsnd : p₁.1 = p₂.1 := by simpa using congrArg Sigma.snd heq
      rw [hsnd] at hfst
      exact Prod.ext hsnd (Nat.eq_of_mul_eq_mul_left (by omega) hfst)
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx
      obtain ⟨⟨hx1, hxX⟩, ⟨hdvd, _⟩⟩ := hx
      have hk_pos : 1 ≤ x.2 := Nat.pos_of_dvd_of_pos hdvd hx1
      have hk_le : x.2 ≤ x.1 := Nat.le_of_dvd hx1 hdvd
      have hm_eq : x.2 * (x.1 / x.2) = x.1 := Nat.mul_div_cancel' hdvd
      have hm_pos : 1 ≤ x.1 / x.2 := Nat.div_pos hk_le hk_pos
      have hm_le : x.1 / x.2 ≤ X := (Nat.div_le_self x.1 x.2).trans hxX
      refine ⟨(x.2, x.1 / x.2), ?_, Sigma.ext hm_eq (heq_of_eq rfl)⟩
      simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨hk_pos, hk_le.trans hxX⟩, ⟨hm_pos, hm_le⟩⟩, by omega⟩
    · intro _ _; rfl
  have hP1 : ∑ p ∈ P.filter (fun p ↦ p.1 ≤ D), f p.1 =
      ∑ k ∈ Finset.Icc 1 D, f k * ((X / k : ℕ) : ℂ) := by
    have hcard : ∑ k ∈ Finset.Icc 1 D, ∑ _m ∈ Finset.Icc 1 (X / k), f k =
        ∑ k ∈ Finset.Icc 1 D, f k * ((X / k : ℕ) : ℂ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Nat.card_Icc, mul_comm]
    rw [← hcard, ← Finset.sum_sigma (f := fun x : (k : ℕ) × ℕ ↦ f x.1)]
    refine Finset.sum_nbij (fun p : ℕ × ℕ ↦ (⟨p.1, p.2⟩ : (k : ℕ) × ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      simp only [Finset.mem_sigma, Finset.mem_Icc]
      refine ⟨⟨hp.1.1.1.1, hp.2⟩, hp.1.1.2.1, ?_⟩
      exact (Nat.le_div_iff_mul_le hp.1.1.1.1).mpr (by simpa [mul_comm] using hp.1.2)
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (congrArg Sigma.fst heq) (by simpa using congrArg Sigma.snd heq)
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hx
      obtain ⟨⟨hk1, hkD⟩, ⟨hm1, hmX⟩⟩ := hx
      have hmul : x.1 * x.2 ≤ X := by
        simpa [mul_comm] using (Nat.le_div_iff_mul_le hk1).mp hmX
      exact ⟨(x.1, x.2), by
        simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨hk1, le_trans (Nat.le_mul_of_pos_right x.1 hm1) hmul⟩,
          ⟨hm1, le_trans (Nat.le_mul_of_pos_left x.2 hk1) hmul⟩⟩, hmul⟩, hkD⟩, rfl⟩
    · intro _ _; rfl
  have hP2 : ∑ p ∈ P.filter (fun p ↦ ¬ p.1 ≤ D), f p.1 =
      ∑ m ∈ Finset.Icc 1 (X / D), ∑ k ∈ Finset.Ioc D (X / m), f k := by
    rw [← Finset.sum_sigma (f := fun x : (m : ℕ) × ℕ ↦ f x.2)]
    refine Finset.sum_nbij (fun p : ℕ × ℕ ↦ (⟨p.2, p.1⟩ : (m : ℕ) × ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc]
      have hDk : D < p.1 := Nat.lt_of_not_ge hp.2
      have hDm : p.2 * D ≤ X := le_trans (Nat.mul_le_mul_left p.2 hDk.le)
        (by simpa [mul_comm] using hp.1.2)
      refine ⟨⟨hp.1.1.2.1, (Nat.le_div_iff_mul_le hD).mpr hDm⟩, hDk, ?_⟩
      exact (Nat.le_div_iff_mul_le hp.1.1.2.1).mpr hp.1.2
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (by simpa using congrArg Sigma.snd heq) (congrArg Sigma.fst heq)
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc] at hx
      obtain ⟨⟨hm1, _⟩, ⟨hDk, hkX⟩⟩ := hx
      have hk1 : 1 ≤ x.2 := by omega
      have hmul : x.2 * x.1 ≤ X := (Nat.le_div_iff_mul_le hm1).mp hkX
      exact ⟨(x.2, x.1), by
        simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨hk1, le_trans (Nat.le_mul_of_pos_right x.2 hm1) hmul⟩,
          ⟨hm1, le_trans (Nat.le_mul_of_pos_left x.1 hk1) hmul⟩⟩, hmul⟩, by omega⟩, rfl⟩
    · intro _ _; rfl
  rw [hLHS, ← Finset.sum_filter_add_sum_filter_not P (fun p ↦ p.1 ≤ D), hP1, hP2]

/-- **Dirichlet hyperbola bound for $1 * \chi$**: for any integer $d \ge 2$, primitive Dirichlet
character $\chi$ modulo $d$, summation length $X$, and hyperbola cutoff $D \ge 1$,
$\left|\sum_{1 \le n \le X} \sum_{k \mid n} \chi(k) - X L(1, \chi)\right| \le D +
2(X/D)\sqrt{d}(1 + \log d)$. -/
theorem norm_sum_divisors_sub_mul_LFunction_one_le {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive) (X : ℕ) {D : ℕ} (hD : 1 ≤ D) :
    ‖(∑ n ∈ Finset.Icc 1 X, ∑ k ∈ n.divisors, χ k) - (X : ℂ) * χ.LFunction 1‖ ≤
      (D : ℝ) + 2 * ((X : ℝ) / D) * (Real.sqrt d * (1 + Real.log d)) := by
  set B : ℝ := Real.sqrt d * (1 + Real.log d)
  have hB : 0 ≤ B := polyaVinogradov_nonneg hd
  have hdecomp :
      (∑ n ∈ Finset.Icc 1 X, ∑ k ∈ n.divisors, χ k) - (X : ℂ) * χ.LFunction 1 =
        (∑ k ∈ Finset.Icc 1 D, χ k * (((X / k : ℕ) : ℂ) - (X : ℂ) / (k : ℂ))) +
          ((X : ℂ) * ((∑ k ∈ Finset.Icc 1 D, χ k / (k : ℂ)) - χ.LFunction 1) +
            ∑ m ∈ Finset.Icc 1 (X / D), ∑ k ∈ Finset.Ioc D (X / m), χ k) := by
    rw [sum_divisors_hyperbola (fun k ↦ χ k) X hD]
    have hmul : ∑ k ∈ Finset.Icc 1 D, χ k * (((X / k : ℕ) : ℂ) - (X : ℂ) / (k : ℂ)) =
        (∑ k ∈ Finset.Icc 1 D, χ k * ((X / k : ℕ) : ℂ)) -
          (X : ℂ) * ∑ k ∈ Finset.Icc 1 D, χ k / (k : ℂ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hmul]
    ring
  have hterm1 : ‖∑ k ∈ Finset.Icc 1 D, χ k * (((X / k : ℕ) : ℂ) - (X : ℂ) / (k : ℂ))‖ ≤
      (D : ℝ) := by
    calc
      ‖∑ k ∈ Finset.Icc 1 D, χ k * (((X / k : ℕ) : ℂ) - (X : ℂ) / (k : ℂ))‖
        ≤ ∑ k ∈ Finset.Icc 1 D, ‖χ k * (((X / k : ℕ) : ℂ) - (X : ℂ) / (k : ℂ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 D, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
          have hcast : (((X / k : ℕ) : ℂ) - (X : ℂ) / (k : ℂ)) =
              ((((X / k : ℕ) : ℝ) - (X : ℝ) / (k : ℝ) : ℝ) : ℂ) := by
            push_cast
            rfl
          have hdiv_mod : (X : ℝ) = (k : ℝ) * ((X / k : ℕ) : ℝ) + ((X % k : ℕ) : ℝ) := by
            exact_mod_cast (Nat.div_add_mod X k).symm
          have hfrac : (X : ℝ) / (k : ℝ) - ((X / k : ℕ) : ℝ) = ((X % k : ℕ) : ℝ) / (k : ℝ) := by
            field_simp [hk_pos.ne']
            linarith
          have hfrac_le : ‖(((X / k : ℕ) : ℂ) - (X : ℂ) / (k : ℂ))‖ ≤ 1 := by
            rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, hfrac,
              abs_of_nonneg (by positivity)]
            exact (div_le_one hk_pos).mpr (by exact_mod_cast (Nat.mod_lt X hk1).le)
          rw [norm_mul]
          simpa using mul_le_mul (norm_char_le_one χ k) hfrac_le (norm_nonneg _) zero_le_one
      _ = (D : ℝ) := by simp [Nat.card_Icc]
  have hterm2 :
      ‖(X : ℂ) * ((∑ k ∈ Finset.Icc 1 D, χ k / (k : ℂ)) - χ.LFunction 1)‖ ≤
        ((X : ℝ) / D) * B := by
    rw [norm_mul, Complex.norm_natCast]
    calc
      (X : ℝ) * ‖(∑ k ∈ Finset.Icc 1 D, χ k / (k : ℂ)) - χ.LFunction 1‖
        ≤ (X : ℝ) * (B / (D : ℝ)) :=
          mul_le_mul_of_nonneg_left (norm_sum_Icc_div_sub_LFunction_one_le hd hχ hD)
            (Nat.cast_nonneg X)
      _ = ((X : ℝ) / D) * B := by ring
  have hterm3 :
      ‖∑ m ∈ Finset.Icc 1 (X / D), ∑ k ∈ Finset.Ioc D (X / m), χ k‖ ≤
        ((X : ℝ) / D) * B := by
    have hdiv_le : ((X / D : ℕ) : ℝ) ≤ (X : ℝ) / D := Nat.cast_div_le
    calc
      ‖∑ m ∈ Finset.Icc 1 (X / D), ∑ k ∈ Finset.Ioc D (X / m), χ k‖
        ≤ ∑ m ∈ Finset.Icc 1 (X / D), ‖∑ k ∈ Finset.Ioc D (X / m), χ k‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.Icc 1 (X / D), B :=
          Finset.sum_le_sum fun m _ ↦ norm_sum_Ioc_nat_le hd hχ D (X / m)
      _ = ((X / D : ℕ) : ℝ) * B := by simp [Nat.card_Icc]
      _ ≤ ((X : ℝ) / D) * B := mul_le_mul_of_nonneg_right hdiv_le hB
  rw [hdecomp]
  calc
    ‖(∑ k ∈ Finset.Icc 1 D, χ k * (((X / k : ℕ) : ℂ) - (X : ℂ) / (k : ℂ))) +
        ((X : ℂ) * ((∑ k ∈ Finset.Icc 1 D, χ k / (k : ℂ)) - χ.LFunction 1) +
          ∑ m ∈ Finset.Icc 1 (X / D), ∑ k ∈ Finset.Ioc D (X / m), χ k)‖
      ≤ ‖∑ k ∈ Finset.Icc 1 D, χ k * (((X / k : ℕ) : ℂ) - (X : ℂ) / (k : ℂ))‖ +
          (‖(X : ℂ) * ((∑ k ∈ Finset.Icc 1 D, χ k / (k : ℂ)) - χ.LFunction 1)‖ +
            ‖∑ m ∈ Finset.Icc 1 (X / D), ∑ k ∈ Finset.Ioc D (X / m), χ k‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ (D : ℝ) + (((X : ℝ) / D) * B + ((X : ℝ) / D) * B) :=
        add_le_add hterm1 (add_le_add hterm2 hterm3)
    _ = (D : ℝ) + 2 * ((X : ℝ) / D) * B := by ring

/-! ### 4. Effective Lower Bound on $L(1, \chi_D)$ for Fundamental Discriminants -/

private lemma discr_quadraticAlgebra_eq_of_isFundamentalDiscr {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare D)] :
    NumberField.discr (QuadraticAlgebra ℚ (D : ℚ) 0) = D := by
  have hmod := hD.emod_four_eq_zero_or_one
  let O := TauCeti.QuadraticOrder.numberFieldOrder D hmod
  have hmax : O =
      TauCeti.GlobalNumberFields.maximalNumberFieldOrder (QuadraticAlgebra ℚ (D : ℚ) 0) :=
    (TauCeti.QuadraticOrder.numberFieldOrder_eq_maximal_iff D hmod).mpr hD
  have hidx : O.index = 1 := O.index_eq_one_iff.mpr hmax
  have hdisc := O.discr_eq_index_sq_mul
  rw [TauCeti.QuadraticOrder.numberFieldOrder_discr, hidx] at hdisc
  simpa using hdisc.symm

private lemma lFunction_fundamentalDiscriminantCharCast_congr {D₁ D₂ : ℤ}
    [NeZero D₁.natAbs] [NeZero D₂.natAbs] (h₁ : Int.IsFundamentalDiscr D₁)
    (h₂ : Int.IsFundamentalDiscr D₂) (heq : D₁ = D₂) (s : ℂ) :
    (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D₁ h₁).LFunction s =
      (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D₂ h₂).LFunction s := by
  subst heq
  rfl

private lemma dedekindZeta_residue_quadraticAlgebra_eq_LFunction_one {D : ℤ}
    [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D) (hD1 : D ≠ 1) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Module.finrank ℚ K = 2 ∧
      NumberField.discr K = D ∧
      (NumberField.dedekindZeta_residue K : ℂ) =
        (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD).LFunction 1 := by
  have hnsqZ : ¬ IsSquare D := fun h ↦ hD.not_isSquare_rat hD1 (h.map (Int.castRingHom ℚ))
  have : Fact (¬ IsSquare D) := ⟨hnsqZ⟩
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  have hdeg : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hdiscr : NumberField.discr K = D := discr_quadraticAlgebra_eq_of_isFundamentalDiscr hD
  refine ⟨K, inferInstance, inferInstance, hdeg, hdiscr, ?_⟩
  have hres := TauCeti.NumberField.dedekindZeta_residue_eq_LFunction_one (K := K) hdeg
  have hchar :
      (TauCeti.Multiquadratic.fundamentalDiscriminantChar (NumberField.discr K)
        (TauCeti.Multiquadratic.isFundamentalDiscr_discr hdeg)).ringHomComp (Int.castRingHom ℂ) =
      TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ (NumberField.discr K)
        (TauCeti.Multiquadratic.isFundamentalDiscr_discr hdeg) := by
    ext a
    simp [TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
  rw [hchar] at hres
  exact hres.trans (lFunction_fundamentalDiscriminantCharCast_congr _ hD hdiscr 1)

/-- **Effective lower bound on $L(1, \chi_D)$**: there exists an explicit positive constant
$c_0 > 0$ such that every fundamental discriminant $D \ne 1$ satisfies
$c_0 / \sqrt{|D|} \le \mathrm{Re} L(1, \chi_D)$. -/
theorem exists_effective_pos_div_sqrt_le_LFunction_one_fundamentalDiscriminantChar :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ (D : ℤ) [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D), D ≠ 1 →
        c₀ / Real.sqrt (D.natAbs : ℝ) ≤
          ((TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD).LFunction 1).re := by
  let r₀ : ℝ :=
    min (TauCeti.NumberField.Units.regulatorLowerBound 2 0)
      (TauCeti.NumberField.Units.regulatorLowerBound 2 1)
  have hr₀_pos : 0 < r₀ := lt_min
    (TauCeti.NumberField.Units.regulatorLowerBound_pos 2 0)
    (TauCeti.NumberField.Units.regulatorLowerBound_pos 2 1)
  refine ⟨r₀ / 8, by positivity, fun D _ hD hD1 ↦ ?_⟩
  obtain ⟨K, _, _, hdeg, hdiscr, hres⟩ :=
    dedekindZeta_residue_quadraticAlgebra_eq_LFunction_one hD hD1
  have hres_re : NumberField.dedekindZeta_residue K =
      ((TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD).LFunction 1).re := by
    simpa using congrArg Complex.re hres
  have hsel := PaperLib.NumberField.le_dedekindZeta_residue_of_finrank_sq K
  have hrank_eq : NumberField.Units.rank K + NumberField.InfinitePlace.nrComplexPlaces K + 1 = 2 :=
    (NumberField.Units.rank_add_nrComplexPlaces_add_one K).trans hdeg
  have hr_le : r₀ ≤
      TauCeti.NumberField.Units.regulatorLowerBound (Module.finrank ℚ K)
        (NumberField.Units.rank K) := by
    rw [hdeg]
    rcases (by omega : NumberField.Units.rank K = 0 ∨ NumberField.Units.rank K = 1) with h0 | h1
    · rw [h0]
      exact min_le_left _ _
    · rw [h1]
      exact min_le_right _ _
  have hplace : (1 : ℝ) ≤ (2 : ℝ) ^ NumberField.InfinitePlace.nrRealPlaces K *
      (2 * Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K :=
    one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num))
      (one_le_pow₀ (by linarith [Real.pi_gt_three]))
  have hnum : r₀ ≤ (2 : ℝ) ^ NumberField.InfinitePlace.nrRealPlaces K *
      (2 * Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K *
      TauCeti.NumberField.Units.regulatorLowerBound (Module.finrank ℚ K)
        (NumberField.Units.rank K) := by
    calc
      r₀ = 1 * r₀ := (one_mul r₀).symm
      _ ≤ ((2 : ℝ) ^ NumberField.InfinitePlace.nrRealPlaces K *
            (2 * Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K) *
            TauCeti.NumberField.Units.regulatorLowerBound (Module.finrank ℚ K)
              (NumberField.Units.rank K) :=
          mul_le_mul hplace hr_le hr₀_pos.le (by positivity)
  have habs_discr : |(NumberField.discr K : ℝ)| = (D.natAbs : ℝ) := by
    rw [hdiscr, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hden : 2 * (Module.finrank ℚ K : ℝ) ^ 2 * Real.sqrt |(NumberField.discr K : ℝ)| =
      8 * Real.sqrt (D.natAbs : ℝ) := by
    rw [hdeg, habs_discr]
    norm_num
  have hden_pos : 0 < 8 * Real.sqrt (D.natAbs : ℝ) := by
    have hD_pos : 0 < D.natAbs := NeZero.pos D.natAbs
    positivity
  rw [← hres_re]
  calc
    r₀ / 8 / Real.sqrt (D.natAbs : ℝ)
      = r₀ / (8 * Real.sqrt (D.natAbs : ℝ)) := by rw [div_div]
    _ ≤ (2 : ℝ) ^ NumberField.InfinitePlace.nrRealPlaces K *
          (2 * Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K *
          TauCeti.NumberField.Units.regulatorLowerBound (Module.finrank ℚ K)
            (NumberField.Units.rank K) /
          (8 * Real.sqrt (D.natAbs : ℝ)) :=
        div_le_div_of_nonneg_right hnum hden_pos.le
    _ = (2 : ℝ) ^ NumberField.InfinitePlace.nrRealPlaces K *
          (2 * Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K *
          TauCeti.NumberField.Units.regulatorLowerBound (Module.finrank ℚ K)
            (NumberField.Units.rank K) /
          (2 * (Module.finrank ℚ K : ℝ) ^ 2 * Real.sqrt |(NumberField.discr K : ℝ)|) := by
        rw [hden]
    _ ≤ NumberField.dedekindZeta_residue K := hsel

end Papers.arxiv_2404_12117
