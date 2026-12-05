module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkat Murali, Sithembele Nkonkobe,
   "Extended Equivalence of Fuzzy Sets", arXiv:2406.16951 (v1),
   https://arxiv.org/abs/2406.16951. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import «Papers».arxiv_2406_16951.Defs

/-!
# Exponential Generating Functions for Extended Fuzzy Equivalences

This module formalizes Equation (8) (`\label{equation:8}`, line 271) of Venkat Murali and
Sithembele Nkonkobe, *Extended Equivalence of Fuzzy Sets* (`arXiv:2406.16951v1`), proved under
standard Lean axioms:

- Formal exponential generating functions `f₀Egf` (`f₀Egf_def`, `coeff_f₀Egf`,
  `constantCoeff_f₀Egf`) and `f₂Egf` (`f₂Egf_def`, `coeff_f₂Egf`, `constantCoeff_f₂Egf`) over
  $\mathbb{Q}$.
- Binomial convolution factorization `f₂Formula_eq_sum_choose_mul_f₀Formula` and formal power
  series identities `f₂Egf_eq_f₀Egf_mul_rescale_exp`, `one_sub_exp_pow_mul_f₀Egf`, and
  `one_sub_exp_pow_mul_f₂Egf`:
  $$(2 - e^X)^{k+1} \sum_{n=0}^{\infty} F_{n,0}(k)\frac{X^n}{n!} = 1, \qquad
    (2 - e^X)^{k+1} \sum_{n=0}^{\infty} F_{n,2}(k)\frac{X^n}{n!} = e^{2X}.$$
- Convergent real exponential generating functions `hasSum_f₀Formula_div_factorial` and
  `hasSum_f₂Formula_div_factorial` for $|t| < \log 2$.
-/

public section

namespace Papers.arxiv_2406_16951

section ExponentialGeneratingFunctions

/-- Formal exponential generating function $\sum_{n=0}^{\infty} F_{n,0}(k) \frac{X^n}{n!}$ over
$\mathbb{Q}$. -/
@[expose] def f₀Egf (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (f₀Formula k n : ℚ) / (n.factorial : ℚ)

/-- Definitional unfolding of `f₀Egf`. -/
theorem f₀Egf_def (k : ℕ) :
    f₀Egf k = PowerSeries.mk fun n ↦ (f₀Formula k n : ℚ) / (n.factorial : ℚ) :=
  rfl

/-- Coefficient of $X^n$ in `f₀Egf k`. -/
@[simp]
theorem coeff_f₀Egf (k n : ℕ) :
    PowerSeries.coeff n (f₀Egf k) = (f₀Formula k n : ℚ) / (n.factorial : ℚ) :=
  PowerSeries.coeff_mk _ _

/-- Constant term of `f₀Egf k`. -/
@[simp]
theorem constantCoeff_f₀Egf (k : ℕ) :
    PowerSeries.constantCoeff (f₀Egf k) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_f₀Egf]
  simp [f₀Formula_def]

/-- Formal exponential generating function $\sum_{n=0}^{\infty} F_{n,2}(k) \frac{X^n}{n!}$ over
$\mathbb{Q}$. -/
@[expose] def f₂Egf (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (f₂Formula k n : ℚ) / (n.factorial : ℚ)

/-- Definitional unfolding of `f₂Egf`. -/
theorem f₂Egf_def (k : ℕ) :
    f₂Egf k = PowerSeries.mk fun n ↦ (f₂Formula k n : ℚ) / (n.factorial : ℚ) :=
  rfl

/-- Coefficient of $X^n$ in `f₂Egf k`. -/
@[simp]
theorem coeff_f₂Egf (k n : ℕ) :
    PowerSeries.coeff n (f₂Egf k) = (f₂Formula k n : ℚ) / (n.factorial : ℚ) :=
  PowerSeries.coeff_mk _ _

/-- Constant term of `f₂Egf k`. -/
@[simp]
theorem constantCoeff_f₂Egf (k : ℕ) :
    PowerSeries.constantCoeff (f₂Egf k) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_f₂Egf]
  simp [f₂Formula_def]

/-- Binomial convolution identity $F_{n,2}(k) = \sum_{i=0}^{n} \binom{n}{i} F_{i,0}(k) 2^{n-i}$. -/
theorem f₂Formula_eq_sum_choose_mul_f₀Formula (k n : ℕ) :
    f₂Formula k n = ∑ i ∈ Finset.range (n + 1), n.choose i * f₀Formula k i * 2 ^ (n - i) := by
  rw [f₂Formula_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [f₀Formula_def]
  congr 2
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Formal generating function factorization $\sum_{n \ge 0} F_{n,2}(k) \frac{X^n}{n!} =
e^{2X} \sum_{n \ge 0} F_{n,0}(k) \frac{X^n}{n!}$. -/
theorem f₂Egf_eq_f₀Egf_mul_rescale_exp (k : ℕ) :
    f₂Egf k = f₀Egf k * PowerSeries.rescale 2 (PowerSeries.exp ℚ) := by
  ext n
  rw [coeff_f₂Egf, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i m ↦ PowerSeries.coeff i (f₀Egf k) *
        PowerSeries.coeff m (PowerSeries.rescale 2 (PowerSeries.exp ℚ))),
    f₂Formula_eq_sum_choose_mul_f₀Formula]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [coeff_f₀Egf, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    Algebra.algebraMap_self, RingHom.id_apply]
  have hch := Nat.choose_mul_factorial_mul_factorial hin
  have hchq : (n.choose i : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast hch
  have hi0 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hni0 : ((n - i).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hi0, hni0, hn0]
  rw [← hchq]
  ring

/-- Formal exponential generating function identity $(2 - e^X)^{k+1} \sum_{n=0}^{\infty} F_{n,0}(k)
\frac{X^n}{n!} = 1$ over $\mathbb{Q}$. -/
theorem one_sub_exp_pow_mul_f₀Egf (k : ℕ) :
    (2 - PowerSeries.exp ℚ) ^ (k + 1) * f₀Egf k = 1 := by
  have hsub : PowerSeries.HasSubst (PowerSeries.exp ℚ - 1) := PowerSeries.HasSubst.exp_sub_one
  have hbase : (PowerSeries.mk (fun r : ℕ ↦ ((k + r).choose k : ℚ))) *
      (1 - PowerSeries.X) ^ (k + 1) = 1 :=
    PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one ℚ k
  have happ := congrArg (PowerSeries.substAlgHom hsub) hbase
  rw [map_mul, map_pow, map_sub, map_one, PowerSeries.substAlgHom_X] at happ
  have h1 : (1 - (PowerSeries.exp ℚ - 1)) ^ (k + 1) = (2 - PowerSeries.exp ℚ) ^ (k + 1) := by
    congr 1
    ring
  have h2 : PowerSeries.substAlgHom hsub (PowerSeries.mk fun r : ℕ ↦ ((k + r).choose k : ℚ)) =
      f₀Egf k := by
    rw [PowerSeries.coe_substAlgHom]
    ext n
    rw [PowerSeries.coeff_subst' hsub, coeff_f₀Egf, f₀Formula_def]
    have hfin : (fun r : ℕ ↦
        PowerSeries.coeff r (PowerSeries.mk fun m : ℕ ↦ ((k + m).choose k : ℚ)) •
          PowerSeries.coeff n ((PowerSeries.exp ℚ - 1) ^ r)) =
        fun r : ℕ ↦ ((k + r).choose r : ℚ) *
          ((r.factorial : ℚ) * ((Nat.stirlingSecond n r : ℚ) / (n.factorial : ℚ))) := by
      ext r
      rw [PowerSeries.coeff_mk, Nat.choose_symm_add,
        PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
        PowerSeries.coeff_smul, PowerSeries.coeff_stirlingSecondPow, smul_eq_mul, smul_eq_mul,
        Algebra.algebraMap_self, RingHom.id_apply]
    rw [hfin, finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
    · push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    · intro r hr
      rw [Function.mem_support, ne_eq] at hr
      rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
      by_contra! hlt
      simp [Nat.stirlingSecond_eq_zero_of_lt hlt] at hr
  rw [h1, h2, mul_comm] at happ
  exact happ

/-- Formal exponential generating function identity $(2 - e^X)^{k+1} \sum_{n=0}^{\infty} F_{n,2}(k)
\frac{X^n}{n!} = e^{2X}$ over $\mathbb{Q}$. -/
theorem one_sub_exp_pow_mul_f₂Egf (k : ℕ) :
    (2 - PowerSeries.exp ℚ) ^ (k + 1) * f₂Egf k = PowerSeries.rescale 2 (PowerSeries.exp ℚ) := by
  rw [f₂Egf_eq_f₀Egf_mul_rescale_exp, ← mul_assoc, one_sub_exp_pow_mul_f₀Egf, one_mul]

/-- Auxiliary real geometric-binomial series $\sum_{r=0}^{\infty} \binom{k + r}{r} y^r =
(1 - y)^{-(k + 1)}$ for $|y| < 1$. -/
private lemma hasSum_choose_add_mul_pow (k : ℕ) {y : ℝ} (hy : |y| < 1) :
    HasSum (fun r : ℕ ↦ ((k + r).choose r : ℝ) * y ^ r) ((1 - y)⁻¹ ^ (k + 1)) := by
  have hneg : |-y| < 1 := by simpa using hy
  have hbin := Real.hasSum_choose_mul_pow (-((k + 1 : ℕ) : ℝ)) hneg
  have hpos : 0 < 1 - y := by linarith [(abs_lt.mp hy).2]
  have hlim : (1 + -y) ^ (-((k + 1 : ℕ) : ℝ)) = (1 - y)⁻¹ ^ (k + 1) := by
    rw [← sub_eq_add_neg, Real.rpow_neg hpos.le, Real.rpow_natCast, inv_pow]
  rw [hlim] at hbin
  refine hbin.congr_fun fun r ↦ ?_
  have hch : Ring.choose (-((k + 1 : ℕ) : ℝ)) r =
      (-1 : ℝ) ^ r * ((k + r).choose r : ℝ) := by
    have h1 := Ring.map_choose (Int.castRingHom ℝ) (-((k + 1 : ℕ) : ℤ)) r
    rw [Ring.choose_neg, Nat.cast_add, Nat.cast_one] at h1
    have hidx : (k : ℤ) + 1 + (r : ℤ) - 1 = ((k + r : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hidx, Ring.choose_natCast, Units.smul_def, zsmul_eq_mul, eq_intCast, Int.cast_mul,
      Int.cast_negOnePow_natCast] at h1
    simpa [Nat.choose_symm_add] using h1.symm
  rw [hch, neg_pow y r]
  have hsq : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    ((k + r).choose r : ℝ) * y ^ r
        = ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) * (((k + r).choose r : ℝ) * y ^ r) := by
          rw [hsq, one_mul]
    _ = (-1 : ℝ) ^ r * ((k + r).choose r : ℝ) * ((-1 : ℝ) ^ r * y ^ r) := by ring

/-- Helper bound $|e^t - 1| < 1$ whenever $|t| < \log 2$. -/
private lemma abs_exp_sub_one_lt_one {t : ℝ} (ht : |t| < Real.log 2) :
    |Real.exp t - 1| < 1 := by
  rw [abs_lt] at ht ⊢
  refine ⟨by linarith [Real.exp_pos t], ?_⟩
  have hexp : Real.exp t < 2 := by
    calc
      Real.exp t < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr ht.2
      _ = 2 := Real.exp_log two_pos
  linarith

/-- Auxiliary real exponential series $\sum_{n=0}^{\infty} \frac{s^n}{n!} = e^s$ deduced from
`Real.hasSum_stirlingSecond_div_factorial 1`. -/
private lemma hasSum_real_pow_div_factorial (s : ℝ) :
    HasSum (fun n : ℕ ↦ s ^ n / (n.factorial : ℝ)) (Real.exp s) := by
  have h1 := Real.hasSum_stirlingSecond_div_factorial 1 s
  rw [Nat.factorial_one, Nat.cast_one, div_one, pow_one] at h1
  have h2 := (hasSum_nat_add_iff' 1).mpr h1
  simp only [Finset.sum_range_one, Nat.stirlingSecond_one_right, Nat.cast_one, one_mul] at h2
  have h3 : HasSum (fun n : ℕ ↦ s ^ (n + 1) / ((n + 1).factorial : ℝ))
      (Real.exp s - ∑ i ∈ Finset.range 1, s ^ i / (i.factorial : ℝ)) := by
    simpa using h2
  exact (hasSum_nat_add_iff' 1).mp h3

/-- Convergent real exponential generating function $\sum_{n=0}^{\infty} F_{n,0}(k) \frac{t^n}{n!} =
\frac{1}{(2 - e^t)^{k+1}}$ for $|t| < \log 2$ (`\label{equation:8}`). -/
theorem hasSum_f₀Formula_div_factorial (k : ℕ) {t : ℝ} (ht : |t| < Real.log 2) :
    HasSum (fun n : ℕ ↦ (f₀Formula k n : ℝ) * t ^ n / (n.factorial : ℝ))
      (1 / (2 - Real.exp t) ^ (k + 1)) := by
  let g : ℕ × ℕ → ℝ := fun p ↦
    ((k + p.1).choose p.1 * p.1.factorial * Nat.stirlingSecond p.2 p.1 : ℝ) *
      t ^ p.2 / (p.2.factorial : ℝ)
  let gAbs : ℕ × ℕ → ℝ := fun p ↦
    ((k + p.1).choose p.1 * p.1.factorial * Nat.stirlingSecond p.2 p.1 : ℝ) *
      |t| ^ p.2 / (p.2.factorial : ℝ)
  have hrow (s : ℝ) (r : ℕ) :
      HasSum (fun n : ℕ ↦
        ((k + r).choose r * r.factorial * Nat.stirlingSecond n r : ℝ) *
          s ^ n / (n.factorial : ℝ))
        (((k + r).choose r : ℝ) * (Real.exp s - 1) ^ r) := by
    have hst := (Real.hasSum_stirlingSecond_div_factorial r s).mul_left
      (((k + r).choose r : ℝ) * (r.factorial : ℝ))
    have hr0 : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    refine (hst.congr_fun fun n ↦ ?_).trans_eq ?_
    · ring
    · field_simp [hr0]
  have habs_lt : |(|t|)| < Real.log 2 := by simpa using ht
  have hy_abs : |Real.exp |t| - 1| < 1 := abs_exp_sub_one_lt_one habs_lt
  have hcol_abs : HasSum (fun r : ℕ ↦ ((k + r).choose r : ℝ) * (Real.exp |t| - 1) ^ r)
      ((1 - (Real.exp |t| - 1))⁻¹ ^ (k + 1)) :=
    hasSum_choose_add_mul_pow k hy_abs
  have hsum_gAbs : Summable gAbs := by
    rw [← (Equiv.sigmaEquivProd ℕ ℕ).summable_iff]
    refine (summable_sigma_of_nonneg fun p ↦ by dsimp [gAbs]; positivity).2 ⟨?_, ?_⟩
    · intro r
      exact (hrow |t| r).summable
    · refine hcol_abs.summable.congr fun r ↦ ?_
      exact ((hrow |t| r).tsum_eq).symm
  have hsum_g : Summable g := by
    refine hsum_gAbs.of_norm_bounded fun p ↦ ?_
    simp only [g, gAbs, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast]
    exact le_rfl
  have hy : |Real.exp t - 1| < 1 := abs_exp_sub_one_lt_one ht
  have hcol : HasSum (fun r : ℕ ↦ ((k + r).choose r : ℝ) * (Real.exp t - 1) ^ r)
      (1 / (2 - Real.exp t) ^ (k + 1)) := by
    convert hasSum_choose_add_mul_pow k hy using 1
    rw [one_div, inv_pow]
    congr 1
    ring
  have hprod_sum : HasSum g (1 / (2 - Real.exp t) ^ (k + 1)) := by
    refine hsum_g.hasSum_iff.mpr ?_
    rw [← (Equiv.sigmaEquivProd ℕ ℕ).tsum_eq g]
    change ∑' (p : (_ : ℕ) × ℕ), (g ∘ Equiv.sigmaEquivProd ℕ ℕ) p =
      1 / (2 - Real.exp t) ^ (k + 1)
    rw [Summable.tsum_sigma' (fun r ↦ (hrow t r).summable)
        ((Equiv.sigmaEquivProd ℕ ℕ).summable_iff.mpr hsum_g)]
    have htsum_r : (fun r : ℕ ↦ ∑' n : ℕ, g (r, n)) =
        fun r : ℕ ↦ ((k + r).choose r : ℝ) * (Real.exp t - 1) ^ r := by
      ext r
      exact (hrow t r).tsum_eq
    simp_rw [Function.comp_apply, Equiv.sigmaEquivProd_apply, htsum_r]
    exact hcol.tsum_eq
  have hswap' : HasSum (fun p : ℕ × ℕ ↦ g (p.2, p.1)) (1 / (2 - Real.exp t) ^ (k + 1)) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hprod_sum
  have hsum_swap : Summable (fun p : ℕ × ℕ ↦ g (p.2, p.1)) := hswap'.summable
  have hfiber : HasSum (fun n : ℕ ↦ ∑' r : ℕ, g (r, n)) (1 / (2 - Real.exp t) ^ (k + 1)) := by
    have h1 := (Equiv.sigmaEquivProd ℕ ℕ).hasSum_iff.mpr hswap'
    refine HasSum.sigma h1 fun n ↦ ?_
    exact ((Equiv.sigmaEquivProd ℕ ℕ).summable_iff.mpr hsum_swap).sigma_factor n |>.hasSum
  refine hfiber.congr_fun fun n ↦ ?_
  rw [tsum_eq_sum (s := Finset.range (n + 1))]
  · rw [f₀Formula_def]
    push_cast
    simp_rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp [g]
  · intro r hr
    rw [Finset.mem_range, Nat.lt_succ_iff] at hr
    push Not at hr
    simp [g, Nat.stirlingSecond_eq_zero_of_lt hr]

/-- Convergent real exponential generating function $\sum_{n=0}^{\infty} F_{n,2}(k) \frac{t^n}{n!} =
\frac{e^{2t}}{(2 - e^t)^{k+1}}$ for $|t| < \log 2$ (`\label{equation:8}`). -/
theorem hasSum_f₂Formula_div_factorial (k : ℕ) {t : ℝ} (ht : |t| < Real.log 2) :
    HasSum (fun n : ℕ ↦ (f₂Formula k n : ℝ) * t ^ n / (n.factorial : ℝ))
      (Real.exp (2 * t) / (2 - Real.exp t) ^ (k + 1)) := by
  let a : ℕ → ℝ := fun i ↦ (f₀Formula k i : ℝ) * t ^ i / (i.factorial : ℝ)
  let b : ℕ → ℝ := fun m ↦ (2 * t) ^ m / (m.factorial : ℝ)
  have ha : HasSum a (1 / (2 - Real.exp t) ^ (k + 1)) := hasSum_f₀Formula_div_factorial k ht
  have hb : HasSum b (Real.exp (2 * t)) := hasSum_real_pow_div_factorial (2 * t)
  have habs_lt : |(|t|)| < Real.log 2 := by simpa using ht
  have ha_abs : Summable (fun i ↦ ‖a i‖) := by
    refine (hasSum_f₀Formula_div_factorial k habs_lt).summable.congr fun i ↦ ?_
    simp only [a, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast]
  have hb_abs : Summable (fun m ↦ ‖b m‖) := by
    refine (hasSum_real_pow_div_factorial (2 * |t|)).summable.congr fun m ↦ ?_
    simp only [b, Real.norm_eq_abs, abs_div, abs_pow, abs_mul, Nat.abs_cast, Nat.abs_ofNat]
  have hprod_norm : Summable (fun p : ℕ × ℕ ↦ ‖a p.1 * b p.2‖) := by
    rw [← (Equiv.sigmaEquivProd ℕ ℕ).summable_iff]
    refine (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).2 ⟨?_, ?_⟩
    · intro i
      simp only [Equiv.sigmaEquivProd_apply, norm_mul]
      exact hb_abs.mul_left ‖a i‖
    · simp only [Equiv.sigmaEquivProd_apply, norm_mul, tsum_mul_left]
      exact ha_abs.mul_right (∑' m, ‖b m‖)
  have hprod : Summable (fun p : ℕ × ℕ ↦ a p.1 * b p.2) := hprod_norm.of_norm
  have hcauchy := ha.summable.tsum_mul_tsum_eq_tsum_sum_range hb.summable hprod
  have hsum_range := summable_sum_mul_range_of_summable_mul hprod
  rw [ha.tsum_eq, hb.tsum_eq, one_div_mul_eq_div] at hcauchy
  have hres : HasSum (fun n ↦ ∑ i ∈ Finset.range (n + 1), a i * b (n - i))
      (Real.exp (2 * t) / (2 - Real.exp t) ^ (k + 1)) :=
    hcauchy ▸ hsum_range.hasSum
  refine hres.congr_fun fun n ↦ ?_
  rw [f₂Formula_eq_sum_choose_mul_f₀Formula]
  push_cast
  simp_rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hch := Nat.choose_mul_factorial_mul_factorial hin
  have hch_r : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast hch
  have hi0 : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hni0 : ((n - i).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  dsimp only [a, b]
  rw [mul_pow]
  field_simp [hi0, hni0, hn0]
  have hpow : t ^ n = t ^ i * t ^ (n - i) := by
    rw [← pow_add, Nat.add_sub_of_le hin]
  rw [hpow, ← hch_r]
  ring

end ExponentialGeneratingFunctions

end Papers.arxiv_2406_16951
