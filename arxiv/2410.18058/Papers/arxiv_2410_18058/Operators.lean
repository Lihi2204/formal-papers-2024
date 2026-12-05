module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ronald Orozco López, "On the Heine Binomial Operators", arXiv:2410.18058v1,
https://arxiv.org/abs/2410.18058v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2410_18058/README.md. -/

public import Papers.arxiv_2410_18058.Defs

/-!
# Action of Heine Binomial Operators on Polynomials and Analytic Series (Theorem 1 & Fubini)

Formalizes under standard Lean axioms Theorem 1 (`L168–191`), the operator limit
$\mathrm{T}(b D_q) = \lim_{n \to \infty} \mathrm{H}_n(b D_q)$ (`L166, L188`), polynomial evaluation
compatibility between `heineBinomialPolyOp`/`chenExpPolyOp` and `heineBinomialOp`/`chenExpOp`, and
the reusable term-by-term analytic series interchange
(`sum_hahnPoly_eq_heineBinomialOp_of_tsum_pow`) underlying Theorems 7–13 of Ronald Orozco López,
*On the Heine Binomial Operators*, `arXiv:2410.18058v1`.

## Main declarations

* Polynomial evaluation compatibility: `Papers.arxiv_2410_18058.heineBinomialOp_eval_poly`,
  `Papers.arxiv_2410_18058.chenExpOp_eval_poly`.
* Polynomial monomial action (`Theorem 1` on $R[X]$ / $K[X]$):
  `Papers.arxiv_2410_18058.heineBinomialPolyOp_zero`,
  `Papers.arxiv_2410_18058.heineBinomialPolyOp_X_pow`,
  `Papers.arxiv_2410_18058.chenExpPolyOp_X_pow`.
* Scalar monomial action (`Theorem 1` on $\mathbb{k} \to \mathbb{k}$, `L168–191`):
  `Papers.arxiv_2410_18058.heineBinomialOp_pow_zero` ($n = 0$),
  `Papers.arxiv_2410_18058.heineBinomialOp_pow` ($\Phi_m^{(q^n)}(b, x \mid q)$ for all
  $n \in \mathbb{N}$, specializing to $x^m$ at $n = 0$ and
  $\sum_{k=0}^m \binom{m}{k}_q (q^n; q)_k b^k x^{m-k}$ for $n \ge 1$),
  `Papers.arxiv_2410_18058.chenExpOp_pow` ($\mathrm{r}_m(b, x \mid q)$ at $n = \infty$),
  `Papers.arxiv_2410_18058.tendsto_heineBinomialOp_pow`
  ($\lim_{n \to \infty} \mathrm{H}_n(b D_q)\{t^m\} = \mathrm{T}(b D_q)\{t^m\} =
  \mathrm{r}_m(b, x \mid q) = \mathrm{r}_m(x, b \mid q)$).
* Analytic term-by-term operator interchange:
  `Papers.arxiv_2410_18058.sum_hahnPoly_eq_heineBinomialOp_of_tsum_pow`.

## Source correspondence

* `main.tex` (`arXiv:2410.18058v1`):
  - Lines 164–167: $\mathrm{T}(b D_q) = \lim_{n \to \infty} \mathrm{H}_n(b D_q)$
    (`tendsto_heineBinomialOp_eval_poly`, `tendsto_heineBinomialOp_pow`).
  - Lines 168–191 (`Theorem 1`): `heineBinomialPolyOp_X_pow`, `heineBinomialOp_pow_zero`,
    `heineBinomialOp_pow`, `heineBinomialOp_pow_of_pos`, `chenExpOp_pow`,
    `tendsto_heineBinomialOp_pow`.

## Formalization Notes

None in Theorem 1 (note that $\Phi_m^{(q^0)}(b, x \mid q) = \Phi_m^{(1)}(b, x \mid q) = x^m$
automatically unifies the $n = 0$ and $n \ge 1$ cases, and $\mathrm{r}_m(b, x \mid q) =
\mathrm{r}_m(x, b \mid q)$ by symmetry).
-/

public section

namespace Papers.arxiv_2410_18058

open QCalculus
open scoped Polynomial

/-! ### Polynomial-level Theorem 1 and evaluation bridges -/

section PolynomialAction

/-- At $n = 0$, the polynomial operator $\mathrm{H}_0(b D_q)$ is the identity on $R[X]$. -/
@[simp, grind =]
theorem heineBinomialPolyOp_zero {R : Type*} [CommRing R] (q b : R) (p : R[X]) :
    heineBinomialPolyOp q b 0 p = p := by
  rw [heineBinomialPolyOp_apply, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [hk]
  · simp

private lemma qBinom_add_mul_qPochhammer_commRing {R : Type*} [CommRing R] (q : R) (m k : ℕ) :
    QAnalogue.qBinom q (m + k) k * TauCeti.qPochhammer q q k =
      TauCeti.qPochhammer (q ^ (m + 1)) q k := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    have hstep :
        QAnalogue.qBinom q (m + k + 1) (k + 1) * (1 - q ^ (k + 1)) =
          (1 - q ^ (m + k + 1)) * QAnalogue.qBinom q (m + k) k := by
      rw [← QAnalogue.one_sub_mul_qInt, ← QAnalogue.one_sub_mul_qInt]
      linear_combination (1 - q) * QAnalogue.qBinom_succ_mul_qInt q (m + k) k
    rw [show m + (k + 1) = m + k + 1 by omega, TauCeti.qPochhammer_succ q q k,
      ← pow_succ' q k,
      show QAnalogue.qBinom q (m + k + 1) (k + 1) *
          (TauCeti.qPochhammer q q k * (1 - q ^ (k + 1))) =
        (QAnalogue.qBinom q (m + k + 1) (k + 1) * (1 - q ^ (k + 1))) *
          TauCeti.qPochhammer q q k by ring,
      hstep, mul_assoc, ih m, TauCeti.qPochhammer_succ (q ^ (m + 1)) q k, ← pow_add,
      show m + 1 + k = m + k + 1 by omega]
    ring

private lemma heineWeight_mul_qPochhammer {R : Type*} [CommRing R] (q : R) (n k : ℕ) :
    heineWeight q n k * TauCeti.qPochhammer q q k = TauCeti.qPochhammer (q ^ n) q k := by
  cases n with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [TauCeti.qPochhammer_one_left_succ]
  | succ m =>
    rw [heineWeight_succ_left]
    exact qBinom_add_mul_qPochhammer_commRing q m k

/-- Monomial action over any commutative ring `R`: for all $n, m \in \mathbb{N}$,
$\mathrm{H}_n(b D_q)(X^m) = \Phi_m^{(q^n)}(b, X \mid q)$. -/
theorem heineBinomialPolyOp_X_pow {R : Type*} [CommRing R] (q b : R) (n m : ℕ) :
    heineBinomialPolyOp q b n (Polynomial.X ^ m) = hahnPolyX m q (q ^ n) b := by
  nontriviality R
  rw [heineBinomialPolyOp_apply, Polynomial.natDegree_X_pow, hahnPolyX_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iterate_chenLiuPolyDeriv_X_pow, Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul]
  congr 2
  calc
    heineWeight q n k * b ^ k * (QAnalogue.qBinom q m k * TauCeti.qPochhammer q q k)
        = QAnalogue.qBinom q m k * (heineWeight q n k * TauCeti.qPochhammer q q k) * b ^ k := by
          ring
    _ = QAnalogue.qBinom q m k * TauCeti.qPochhammer (q ^ n) q k * b ^ k := by
          rw [heineWeight_mul_qPochhammer]

/-- Polynomial Chen--Liu operator on monomials over a field `K`: whenever $(q; q)_k \ne 0$ for
$k \le m$, $\mathrm{T}(b D_q)(X^m) = \Phi_m^{(0)}(b, X \mid q)$. -/
theorem chenExpPolyOp_X_pow {K : Type*} [Field K] {q : K} (b : K) (m : ℕ)
    (hq : ∀ k ≤ m, TauCeti.qPochhammer q q k ≠ 0) :
    chenExpPolyOp q b (Polynomial.X ^ m) = hahnPolyX m q 0 b := by
  rw [chenExpPolyOp_apply, Polynomial.natDegree_X_pow, hahnPolyX_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hqk : TauCeti.qPochhammer q q k ≠ 0 := hq k hkm
  rw [iterate_chenLiuPolyDeriv_X_pow, Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul,
    TauCeti.qPochhammer_zero_left, mul_one]
  congr 2
  field_simp [hqk]

end PolynomialAction

section ScalarAction

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Evaluation compatibility: on any polynomial $p \in \mathbb{k}[X]$, the scalar operator
$\mathrm{H}_n(b D_q)$ agrees everywhere with polynomial evaluation of `heineBinomialPolyOp`. -/
theorem heineBinomialOp_eval_poly (q b : 𝕜) (n : ℕ) (p : 𝕜[X]) (x : 𝕜) :
    heineBinomialOp q b n (fun t ↦ p.eval t) x = (heineBinomialPolyOp q b n p).eval x := by
  rw [heineBinomialOp_def, heineBinomialPolyOp_apply,
    tsum_eq_sum (s := Finset.range (p.natDegree + 1)), Polynomial.eval_finsetSum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iterate_chenLiuDeriv_eval_poly, Polynomial.eval_smul, smul_eq_mul]
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    have hzero : (chenLiuPolyDeriv q)^[k] p = 0 := by
      ext j
      rw [coeff_iterate_chenLiuPolyDeriv, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        mul_zero, Polynomial.coeff_zero]
    rw [iterate_chenLiuDeriv_eval_poly, hzero, Polynomial.eval_zero, mul_zero]

/-- Evaluation compatibility: on any polynomial $p \in \mathbb{k}[X]$, the scalar operator
$\mathrm{T}(b D_q)$ agrees everywhere with polynomial evaluation of `chenExpPolyOp`. -/
theorem chenExpOp_eval_poly (q b : 𝕜) (p : 𝕜[X]) (x : 𝕜) :
    chenExpOp q b (fun t ↦ p.eval t) x = (chenExpPolyOp q b p).eval x := by
  rw [chenExpOp_def, chenExpPolyOp_apply,
    tsum_eq_sum (s := Finset.range (p.natDegree + 1)), Polynomial.eval_finsetSum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iterate_chenLiuDeriv_eval_poly, Polynomial.eval_smul, smul_eq_mul]
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    have hzero : (chenLiuPolyDeriv q)^[k] p = 0 := by
      ext j
      rw [coeff_iterate_chenLiuPolyDeriv, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        mul_zero, Polynomial.coeff_zero]
    rw [iterate_chenLiuDeriv_eval_poly, hzero, Polynomial.eval_zero, mul_zero]

/-- Pointwise limit $\lim_{n \to \infty} \mathrm{H}_n(b D_q)\{p\}(x) = \mathrm{T}(b D_q)\{p\}(x)$
for every polynomial $p \in \mathbb{k}[X]$ when $\lVert q \rVert < 1$. -/
theorem tendsto_heineBinomialOp_eval_poly {q : 𝕜} (hq : ‖q‖ < 1) (b : 𝕜) (p : 𝕜[X]) (x : 𝕜) :
    Filter.Tendsto (fun n : ℕ ↦ heineBinomialOp q b n (fun t ↦ p.eval t) x) Filter.atTop
      (nhds (chenExpOp q b (fun t ↦ p.eval t) x)) := by
  have hfn : ∀ n : ℕ,
      heineBinomialOp q b n (fun t ↦ p.eval t) x =
        ∑ k ∈ Finset.range (p.natDegree + 1),
          (TauCeti.qPochhammer (q ^ n) q k / TauCeti.qPochhammer q q k) * b ^ k *
            ((chenLiuPolyDeriv q)^[k] p).eval x := fun n ↦ by
    rw [heineBinomialOp_eval_poly, heineBinomialPolyOp_apply, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.eval_smul, smul_eq_mul, heineWeight_eq_qPochhammer_div_of_norm_lt_one hq n k]
  have hlim_rhs :
      chenExpOp q b (fun t ↦ p.eval t) x =
        ∑ k ∈ Finset.range (p.natDegree + 1),
          (1 / TauCeti.qPochhammer q q k) * b ^ k * ((chenLiuPolyDeriv q)^[k] p).eval x := by
    rw [chenExpOp_eval_poly, chenExpPolyOp_apply, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.eval_smul, smul_eq_mul, one_div_mul_eq_div]
  rw [hlim_rhs]
  refine (tendsto_finsetSum (Finset.range (p.natDegree + 1)) fun k _ ↦ ?_).congr
    fun n ↦ (hfn n).symm
  have hqp :
      Filter.Tendsto (fun n : ℕ ↦ TauCeti.qPochhammer (q ^ n) q k) Filter.atTop (nhds 1) := by
    have hq0 := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
    have hprod := tendsto_finsetProd (Finset.range k) fun j _ ↦ by
      simpa using (tendsto_const_nhds (x := (1 : 𝕜))).sub (hq0.mul_const (q ^ j))
    rw [Finset.prod_const_one] at hprod
    simpa only [TauCeti.qPochhammer_def] using hprod
  exact (((hqp.div_const (TauCeti.qPochhammer q q k)).mul_const (b ^ k)).mul_const _)

/-- Identity action on monomials at $n = 0$: $\mathrm{H}_0(b D_q)\{t \mapsto t^m\}(x) = x^m$. -/
theorem heineBinomialOp_pow_zero (q b : 𝕜) (m : ℕ) (x : 𝕜) :
    heineBinomialOp q b 0 (fun t ↦ t ^ m) x = x ^ m :=
  heineBinomialOp_zero q b (fun t ↦ t ^ m) x

/-- Unified finite-$n$ monomial action: for every $n, m \in \mathbb{N}$ and $q, b, x \in
\mathbb{k}$, $\mathrm{H}_n(b D_q)\{t \mapsto t^m\}(x) = \Phi_m^{(q^n)}(b, x \mid q)$ (specializing
to $x^m$ at $n = 0$ and $\sum_{k=0}^m \binom{m}{k}_q (q^n; q)_k b^k x^{m-k}$ for all $n \ge 1$). -/
theorem heineBinomialOp_pow (q b : 𝕜) (n m : ℕ) (x : 𝕜) :
    heineBinomialOp q b n (fun t ↦ t ^ m) x = hahnPoly m q (q ^ n) b x := by
  have h := heineBinomialOp_eval_poly q b n (Polynomial.X ^ m) x
  simpa [Polynomial.eval_pow, Polynomial.eval_X, heineBinomialPolyOp_X_pow] using h

/-- Explicit finite-sum action on monomials for positive operator index $n \ge 1$:
$\mathrm{H}_n(b D_q)\{t \mapsto t^m\}(x) = \Phi_m^{(q^n)}(b, x \mid q) =
\sum_{k=0}^m \binom{m}{k}_q (q^n; q)_k b^k x^{m-k}$, with $n \ge 1$ ensuring the leading $k = 1$
factor $1 - q^n$ is not identically forced to vanish as at $n = 0$. -/
theorem heineBinomialOp_pow_of_pos (q b : 𝕜) {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (x : 𝕜) :
    heineBinomialOp q b n (fun t ↦ t ^ m) x = hahnPoly m q (q ^ n) b x ∧
      hahnPoly m q (q ^ n) b x =
        ∑ k ∈ Finset.range (m + 1),
          QAnalogue.qBinom q m k * TauCeti.qPochhammer (q ^ n) q k * b ^ k * x ^ (m - k) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact ⟨heineBinomialOp_pow q b (1 + r) m x, hahnPoly_def m q (q ^ (1 + r)) b x⟩

/-- Scalar Chen--Liu $q$-exponential operator on monomials ($n = \infty$ branch): for
$\lVert q \rVert < 1$, $\mathrm{T}(b D_q)\{t \mapsto t^m\}(x) = \mathrm{r}_m(b, x \mid q)$. -/
theorem chenExpOp_pow {q : 𝕜} (hq : ‖q‖ < 1) (b : 𝕜) (m : ℕ) (x : 𝕜) :
    chenExpOp q b (fun t ↦ t ^ m) x = rogersSzego m q b x := by
  have h := chenExpOp_eval_poly q b (Polynomial.X ^ m) x
  rw [chenExpPolyOp_X_pow b m (fun k _ ↦ qPochhammer_self_ne_zero_of_norm_lt_one hq k),
    eval_hahnPolyX, ← rogersSzego_eq_hahnPoly_zero] at h
  simpa [Polynomial.eval_pow, Polynomial.eval_X] using h

/-- Pointwise $n \to \infty$ limit of $\mathrm{H}_n(b D_q)$ on monomials: for $\lVert q \rVert < 1$,
$\lim_{n \to \infty} \mathrm{H}_n(b D_q)\{t \mapsto t^m\}(x) = \mathrm{r}_m(b, x \mid q) =
\mathrm{r}_m(x, b \mid q)$. -/
theorem tendsto_heineBinomialOp_pow {q : 𝕜} (hq : ‖q‖ < 1) (b : 𝕜) (m : ℕ) (x : 𝕜) :
    Filter.Tendsto (fun n : ℕ ↦ heineBinomialOp q b n (fun t ↦ t ^ m) x) Filter.atTop
      (nhds (rogersSzego m q b x)) ∧
      rogersSzego m q b x = rogersSzego m q x b := by
  refine ⟨?_, rogersSzego_comm m q b x⟩
  simpa only [← heineBinomialOp_pow] using tendsto_hahnPoly_pow_rogersSzego hq m b x

end ScalarAction

/-! ### Term-by-term analytic power series interchange (`heineBinomialOp_tsum_pow`) -/

section AnalyticInterchange

private lemma summable_succ_mul_pow_of_lt_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Summable fun r : ℕ ↦ ((r : ℝ) + 1) * u ^ r := by
  by_cases hu_zero : u = 0
  · subst hu_zero
    refine summable_of_ne_finset_zero (s := {0}) fun r hr ↦ ?_
    rw [Finset.mem_singleton] at hr
    rw [zero_pow hr, mul_zero]
  · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_zero)
    set s : ℝ := (1 + u) / 2
    have hs_lt : s < 1 := by dsimp [s]; linarith
    have hs_sub_pos : 0 < s - u := by dsimp [s]; linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (u / (s - u))
    refine summable_of_ratio_norm_eventually_le hs_lt ?_
    filter_upwards [Filter.eventually_ge_atTop N] with r hr
    have hrN : u / (s - u) ≤ (r : ℝ) + 1 := by
      have hle : (N : ℝ) ≤ r := Nat.cast_le.mpr hr
      linarith
    have hkey : ((r : ℝ) + 2) * u ≤ s * ((r : ℝ) + 1) := by
      have hm := mul_le_mul_of_nonneg_right hrN hs_sub_pos.le
      rw [div_mul_cancel₀ _ hs_sub_pos.ne'] at hm
      linarith
    rw [Nat.cast_add, Nat.cast_one, show (r : ℝ) + 1 + 1 = (r : ℝ) + 2 by ring, pow_succ,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    calc
      ((r : ℝ) + 2) * (u ^ r * u) = (((r : ℝ) + 2) * u) * u ^ r := by ring
      _ ≤ (s * ((r : ℝ) + 1)) * u ^ r := mul_le_mul_of_nonneg_right hkey (pow_nonneg hu0 r)
      _ = s * (((r : ℝ) + 1) * u ^ r) := by ring

private lemma summable_poly_mul_of_lt {a : ℕ → ℝ} (ha : ∀ r, 0 ≤ a r) {M ρ : ℝ}
    (hM_nn : 0 ≤ M) (hM_lt : M < ρ) (hsum : Summable fun r : ℕ ↦ a r * ρ ^ r) :
    Summable fun r : ℕ ↦ a r * (((r : ℝ) + 1) * M ^ r) := by
  have hρ_pos : 0 < ρ := hM_nn.trans_lt hM_lt
  have hs_lin := summable_succ_mul_pow_of_lt_one (div_nonneg hM_nn hρ_pos.le)
    ((div_lt_one hρ_pos).mpr hM_lt)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hs_lin.tendsto_atTop_zero 1 zero_lt_one
  refine (summable_nat_add_iff N₀).mp ?_
  refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (ha _) (by positivity)) (fun j ↦ ?_)
    ((summable_nat_add_iff N₀).mpr hsum)
  have hj := hN₀ (j + N₀) (Nat.le_add_left N₀ j)
  rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity)] at hj
  have hle1 : ((↑(j + N₀) : ℝ) + 1) * M ^ (j + N₀) ≤ ρ ^ (j + N₀) := by
    have hm := mul_le_mul_of_nonneg_right hj.le (pow_nonneg hρ_pos.le (j + N₀))
    rwa [one_mul, mul_assoc, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hρ_pos.ne')] at hm
  exact mul_le_mul_of_nonneg_left hle1 (ha _)

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- General analytic interchange theorem for `heineBinomialOp`: if $f(t) = \sum_{m=0}^\infty c_m
t^m$ on the open disk $\lVert t \rVert < R$, $\lVert q \rVert < 1$, and there exists a radius
$\rho \in (\max(\lVert b \rVert, \lVert x \rVert), R)$ such that $\sum_{m=0}^\infty \lVert c_m
\rVert \rho^m < \infty$ (automatically true whenever $\sum_m c_m t^m$ has radius of convergence at
least $R$ over `ℝ` or `ℂ`, or when $\sum_m \lVert c_m \rVert \rho^m$ converges at some scalar radius
$\rho$), then $\mathrm{H}_n(b D_q)$ commutes with the infinite power series:
$\sum_{m=0}^\infty c_m \Phi_m^{(q^n)}(b, x \mid q) = \mathrm{H}_n(b D_q)\{f\}(x)$. -/
theorem sum_hahnPoly_eq_heineBinomialOp_of_tsum_pow {q : 𝕜} (hq : ‖q‖ < 1) (b x : 𝕜) (n : ℕ)
    {c : ℕ → 𝕜} {R ρ : ℝ} (hρ_lt_R : ρ < R) (hbρ : ‖b‖ < ρ) (hxρ : ‖x‖ < ρ)
    (hsum_disk : ∀ t : 𝕜, ‖t‖ < R → Summable fun m : ℕ ↦ ‖c m‖ * ‖t‖ ^ m)
    (hsum_ρ : Summable fun m : ℕ ↦ ‖c m‖ * ρ ^ m)
    {f : 𝕜 → 𝕜} (hf : ∀ t : 𝕜, ‖t‖ < R → f t = ∑' m : ℕ, c m * t ^ m) :
    Summable (fun m : ℕ ↦ c m * hahnPoly m q (q ^ n) b x) ∧
      (∑' m : ℕ, c m * hahnPoly m q (q ^ n) b x) = heineBinomialOp q b n f x := by
  have hρ_pos : 0 < ρ := (norm_nonneg b).trans_lt hbρ
  have hR_pos : 0 < R := hρ_pos.trans hρ_lt_R
  have hxR : ‖x‖ < R := hxρ.trans hρ_lt_R
  set M := max ‖b‖ ‖x‖
  have hM_lt_ρ : M < ρ := max_lt hbρ hxρ
  have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg b) (le_max_left _ _)
  have hpoly_sum : Summable fun r : ℕ ↦ ‖c r‖ * (((r : ℝ) + 1) * M ^ r) :=
    summable_poly_mul_of_lt (fun r ↦ norm_nonneg (c r)) hM_nonneg hM_lt_ρ hsum_ρ
  -- Step 2: absolute summability on `ℕ × ℕ` of
  -- `term (k, j) := heineWeight q n k * b^k * (qBinom q (j+k) k * (q; q)_k * c (j+k) * x^j)`
  let term : ℕ × ℕ → 𝕜 := fun p ↦
    heineWeight q n p.1 * b ^ p.1 *
      ((QAnalogue.qBinom q (p.2 + p.1) p.1 * TauCeti.qPochhammer q q p.1 * c (p.2 + p.1)) *
        x ^ p.2)
  have hterm_simp : ∀ k j : ℕ,
      term (k, j) =
        c (j + k) *
          (QAnalogue.qBinom q (j + k) k * TauCeti.qPochhammer (q ^ n) q k *
            b ^ k * x ^ j) := fun k j ↦ by
    dsimp [term]
    calc
      heineWeight q n k * b ^ k *
          (QAnalogue.qBinom q (j + k) k * TauCeti.qPochhammer q q k * c (j + k) * x ^ j)
          = c (j + k) *
              (QAnalogue.qBinom q (j + k) k * (heineWeight q n k * TauCeti.qPochhammer q q k) *
                b ^ k * x ^ j) := by ring
      _ = c (j + k) *
            (QAnalogue.qBinom q (j + k) k * TauCeti.qPochhammer (q ^ n) q k *
              b ^ k * x ^ j) := by rw [heineWeight_mul_qPochhammer]
  set C_B : ℝ :=
    (2 * Real.exp (2 / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖) *
      Real.exp (1 / (1 - ‖q‖))
  have hCB_nonneg : 0 ≤ C_B := by
    dsimp [C_B]
    exact mul_nonneg (div_nonneg (by positivity) (norm_nonneg _)) (Real.exp_nonneg _)
  have hterm_bound : ∀ k j : ℕ,
      ‖term (k, j)‖ ≤ C_B * (‖c (j + k)‖ * M ^ (j + k)) := fun k j ↦ by
    rw [hterm_simp, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    have hb1 := norm_qBinom_le hq (j + k) k
    have hqn_le1 : ‖q ^ n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
    have hp1 : ‖TauCeti.qPochhammer (q ^ n) q k‖ ≤ Real.exp (1 / (1 - ‖q‖)) :=
      (norm_qPochhammer_le_exp (q ^ n) hq k).trans
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hqn_le1 (sub_pos.mpr hq).le))
    have hcoef : ‖QAnalogue.qBinom q (j + k) k‖ * ‖TauCeti.qPochhammer (q ^ n) q k‖ ≤ C_B :=
      mul_le_mul hb1 hp1 (norm_nonneg _) (div_nonneg (by positivity) (norm_nonneg _))
    have hbx : ‖b‖ ^ k * ‖x‖ ^ j ≤ M ^ (j + k) := by
      rw [pow_add M j k, mul_comm (M ^ j) (M ^ k)]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg b) (le_max_left _ _) k)
        (pow_le_pow_left₀ (norm_nonneg x) (le_max_right _ _) j)
        (pow_nonneg (norm_nonneg x) j) (pow_nonneg hM_nonneg k)
    calc
      ‖c (j + k)‖ *
          (‖QAnalogue.qBinom q (j + k) k‖ * ‖TauCeti.qPochhammer (q ^ n) q k‖ *
            ‖b‖ ^ k * ‖x‖ ^ j)
          = ‖c (j + k)‖ *
              ((‖QAnalogue.qBinom q (j + k) k‖ * ‖TauCeti.qPochhammer (q ^ n) q k‖) *
                (‖b‖ ^ k * ‖x‖ ^ j)) := by ring
      _ ≤ ‖c (j + k)‖ * (C_B * M ^ (j + k)) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            exact mul_le_mul hcoef hbx (by positivity) hCB_nonneg
      _ = C_B * (‖c (j + k)‖ * M ^ (j + k)) := by ring
  let sigmaEquiv : (Σ r : ℕ, Fin (r + 1)) ≃ ℕ × ℕ :=
    { toFun := fun ⟨r, k⟩ ↦ (k.1, r - k.1)
      invFun := fun ⟨k, j⟩ ↦ ⟨j + k, ⟨k, by omega⟩⟩
      left_inv := fun ⟨r, ⟨k, hk⟩⟩ ↦ by
        have hadd : r - k + k = r := Nat.sub_add_cancel (Nat.lt_succ_iff.mp hk)
        refine Sigma.ext hadd ?_
        exact (Fin.heq_ext_iff (congrArg (· + 1) hadd)).mpr rfl
      right_inv := fun ⟨k, j⟩ ↦ by
        ext
        · rfl
        · dsimp; omega }
  have hsigma_norm_sum : Summable fun s : (Σ r : ℕ, Fin (r + 1)) ↦ ‖term (sigmaEquiv s)‖ := by
    rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun r ↦ Summable.of_finite, ?_⟩
    refine Summable.of_nonneg_of_le (fun r ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
      (hpoly_sum.mul_left C_B)
    rw [tsum_fintype]
    calc
      (∑ k : Fin (r + 1), ‖term (sigmaEquiv ⟨r, k⟩)‖)
          ≤ ∑ _k : Fin (r + 1), C_B * (‖c r‖ * M ^ r) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hk_le : k.1 ≤ r := Nat.lt_succ_iff.mp k.2
            have hadd : r - k.1 + k.1 = r := Nat.sub_add_cancel hk_le
            simpa [sigmaEquiv, hadd] using hterm_bound k.1 (r - k.1)
      _ = C_B * (‖c r‖ * ((r + 1 : ℝ) * M ^ r)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_add, Nat.cast_one]
            ring
  have hprod_norm_sum : Summable fun p : ℕ × ℕ ↦ ‖term p‖ :=
    sigmaEquiv.summable_iff.mp hsigma_norm_sum
  have hprod_sum : Summable term := hprod_norm_sum.of_norm
  have hsigma_sum : Summable fun s : (Σ r : ℕ, Fin (r + 1)) ↦ term (sigmaEquiv s) :=
    sigmaEquiv.summable_iff.mpr hprod_sum
  have hfiber : ∀ r : ℕ,
      (∑' k : Fin (r + 1), term (sigmaEquiv ⟨r, k⟩)) = c r * hahnPoly r q (q ^ n) b x := by
    intro r
    rw [tsum_fintype]
    dsimp [sigmaEquiv]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ term (k, r - k)) (r + 1), hahnPoly_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hterm_simp k (r - k), Nat.sub_add_cancel hkr]
  have hway1_summable : Summable fun r : ℕ ↦ c r * hahnPoly r q (q ^ n) b x := by
    set K_H : ℝ := 2 * Real.exp ((2 + ‖q ^ n‖) / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
    refine Summable.of_norm_bounded (hpoly_sum.mul_left K_H) fun r ↦ ?_
    rw [norm_mul]
    have hh := norm_hahnPoly_le hq (q ^ n) b x r
    calc
      ‖c r‖ * ‖hahnPoly r q (q ^ n) b x‖
          ≤ ‖c r‖ * (K_H * (r + 1 : ℝ) * M ^ r) :=
            mul_le_mul_of_nonneg_left hh (norm_nonneg _)
      _ = K_H * (‖c r‖ * ((r + 1 : ℝ) * M ^ r)) := by ring
  refine ⟨hway1_summable, ?_⟩
  have htsum_sigma : (∑' p : ℕ × ℕ, term p) = ∑' r : ℕ, c r * hahnPoly r q (q ^ n) b x := by
    rw [← sigmaEquiv.tsum_eq term, hsigma_sum.tsum_sigma' (fun _ ↦ Summable.of_finite)]
    exact tsum_congr hfiber
  have hrow_summable : ∀ k : ℕ, Summable fun j : ℕ ↦ term (k, j) := fun k ↦
    ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hprod_norm_sum).1 k |>.of_norm
  have htsum_prod : (∑' p : ℕ × ℕ, term p) = heineBinomialOp q b n f x := by
    rw [hprod_sum.tsum_prod' hrow_summable, heineBinomialOp_def]
    refine tsum_congr fun k ↦ ?_
    dsimp [term]
    rw [tsum_mul_left, (iterate_chenLiuDeriv_of_hasSum_pow hq.le hR_pos hsum_disk hf k).2 x hxR]
  rw [← htsum_sigma, htsum_prod]

end AnalyticInterchange

end Papers.arxiv_2410_18058
