module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ende Pan, Ce Xu, "General Mneimneh-type
   Binomial Sum involving Harmonic Numbers", arXiv:2403.04107, https://arxiv.org/abs/2403.04107.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04107.Defs

/-!
# Logarithmic Integrals and Multiple Harmonic Summation Identities

Section 2.3 lemmas, Stirling logarithmic-power convergence on $[-1, 1)$, and Section 3–5 summation
and integral helpers for *General Mneimneh-type Binomial Sum involving Harmonic Numbers*
(`arXiv:2403.04107`, `main.tex`, dated 2024-03-06):

1. Partial logarithmic integrals $\int_0^x t^{n - 1} \log^m(1 - t)\,dt$ for $x < 1$ in terms of
   weighted and unweighted repeated-unit multiple harmonic star sums (`weightedMhssUnit`, `mhss`).
2. Definite logarithmic integrals $\int_0^1 t^{n - 1} \log^p(1 - t)\,dt$ on $[0, 1]$ evaluated in
   terms of harmonic Bell numbers (`harmonicBell`).
3. Shifted multiple harmonic star sum decomposition over antitone index tuples into products of
   multiple harmonic star sums and multiple harmonic sums, together with its repeated-unit
   specialization.
4. Auxiliary combinatorial and analytic identities used in Sections 3–5: the alternating binomial
   inversion sum, the quadratic harmonic sum $\sum_{j=1}^n H_j / j$, and the power-logarithmic
   integral $\int_0^1 z^{j - 1} \log^r(z)\,dz$.
5. Ordered partial-sum convergence of the Stirling logarithmic-power generating series on the full
   left-closed interval $x \in [-1, 1)$ (`tendsto_sum_stirlingFirst_log_pow` for $k \ge 1$ and
   `tendsto_sum_stirlingFirst_log_pow_from_zero` for all $k \in \mathbb{N}$).

## Main declarations

- `Papers.arxiv_2403_04107.intervalIntegrable_pow_mul_log_one_sub_of_lt_one`,
  `Papers.arxiv_2403_04107.integral_zero_to_x_pow_mul_log_one_sub`: interval integrability and
  exact formula for $\int_0^x t^{n - 1} \log^m(1 - t)\,dt$ for $n, m \ge 1$ and $x < 1$.
- `Papers.arxiv_2403_04107.integrableOn_Ioo_pow_mul_log_one_sub`,
  `Papers.arxiv_2403_04107.intervalIntegrable_pow_mul_log_one_sub`,
  `Papers.arxiv_2403_04107.integral_pow_mul_log_one_sub_eq_harmonicBell`: integrability on
  $(0, 1)$ and $[0, 1]$, and exact evaluation
  $\int_0^1 t^{n - 1} \log^p(1 - t)\,dt = (-1)^p Y_p(n) / n$.
- `Papers.arxiv_2403_04107.sum_shifted_antitone_prod_eq`,
  `Papers.arxiv_2403_04107.sum_shifted_replicate_one_eq`: shifted antitone multiple harmonic
  star sum decomposition and its repeated-unit specialization.
- `Papers.arxiv_2403_04107.sum_Icc_alternating_choose_mul_choose`: alternating binomial identity
  $\sum_{l = i}^p (-1)^l \binom{l}{i} \binom{p}{l} = \mathbf{1}_{p = i} (-1)^p$.
- `Papers.arxiv_2403_04107.sum_Icc_harmonic_div_eq`: harmonic summation identity
  $\sum_{j = 1}^n H_j / j = (H_n^2 + H_n^{(2)}) / 2$.
- `Papers.arxiv_2403_04107.intervalIntegrable_pow_mul_log_zero_one`,
  `Papers.arxiv_2403_04107.integral_pow_mul_log_zero_one`: integrability and evaluation
  $\int_0^1 z^{j - 1} \log^r(z)\,dz = (-1)^r r! / j^{r + 1}$.
- `Papers.arxiv_2403_04107.tendsto_sum_stirlingFirst_log_pow`,
  `Papers.arxiv_2403_04107.tendsto_sum_stirlingFirst_log_pow_from_zero`: ordered partial-sum
  convergence of the Stirling logarithmic-power generating series on $x \in [-1, 1)$.

## Source correspondence

Corresponds to `main.tex` (Subsection 2.1, Subsection 2.3, and
helpers in Sections 3–5):
- Stirling logarithmic-power generating series on $[-1, 1)$ (line 291):
  `tendsto_sum_stirlingFirst_log_pow`, `tendsto_sum_stirlingFirst_log_pow_from_zero`.
- Lemma 2.1 (`\label{lem-Bell-Log}`, lines 380–384):
  `integrableOn_Ioo_pow_mul_log_one_sub`, `intervalIntegrable_pow_mul_log_one_sub`,
  `integral_pow_mul_log_one_sub_eq_harmonicBell`.
- Lemma 2.2 (`\label{lem-x-mhs-Log}` and `\eqref{equ-log-x-m}`, lines 386–396):
  `intervalIntegrable_pow_mul_log_one_sub_of_lt_one`, `integral_zero_to_x_pow_mul_log_one_sub`.
- Lemma 2.3 (`\label{lem-PMPLs2}` and `\eqref{eq-PMPLs2}`, lines 398–405):
  `sum_shifted_antitone_prod_eq`.
- Section 3 helpers (lines 437–440, 449–450):
  `sum_Icc_alternating_choose_mul_choose`, `sum_shifted_replicate_one_eq`.
- Section 4 identity (line 500): `sum_Icc_harmonic_div_eq`.
- Section 5 integral helper (`\eqref{equ-noexp}`, lines 510–513):
  `intervalIntegrable_pow_mul_log_zero_one`, `integral_pow_mul_log_zero_one`.

## Formalization Notes

None (the $k = 0$ lower-index discrepancy at `main.tex:291` is formalized in `Errata.lean`;
`tendsto_sum_stirlingFirst_log_pow` covers $k \ge 1$ starting at $n = 1$ on $x \in [-1, 1)$, and
`tendsto_sum_stirlingFirst_log_pow_from_zero` covers all $k \in \mathbb{N}$ starting at $n = 0$ on
$x \in [-1, 1)$).
-/

public section

namespace Papers.arxiv_2403_04107

open Filter MeasureTheory Set
open scoped Topology

/-! ### Logarithmic Integrals on `(0, 1)` and `[0, 1]` -/

section ZeroOneLogIntegrals

private lemma exp_neg_image_Ioi :
    (fun v : ℝ ↦ Real.exp (-v)) '' Set.Ioi 0 = Set.Ioo 0 1 := by
  ext z
  simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
  exact ⟨fun ⟨v, hv, hz⟩ ↦ hz ▸ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩,
    fun ⟨hz0, hz1⟩ ↦ ⟨-Real.log z, neg_pos.mpr (Real.log_neg hz0 hz1),
      by rw [neg_neg, Real.exp_log hz0]⟩⟩

private lemma hasDerivWithinAt_exp_neg_Ioi (v : ℝ) (_ : v ∈ Set.Ioi (0 : ℝ)) :
    HasDerivWithinAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-v)) (Set.Ioi 0) v :=
  (((hasDerivAt_neg v).exp).congr_deriv (by ring)).hasDerivWithinAt

private lemma injOn_exp_neg_Ioi : Set.InjOn (fun v : ℝ ↦ Real.exp (-v)) (Set.Ioi 0) :=
  fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h)

private lemma integrableOn_Ioo_pow_mul_log (m r : ℕ) :
    IntegrableOn (fun z : ℝ ↦ z ^ m * Real.log z ^ r) (Set.Ioo 0 1) := by
  rw [← exp_neg_image_Ioi, integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi hasDerivWithinAt_exp_neg_Ioi injOn_exp_neg_Ioi]
  have hgam : IntegrableOn (fun v : ℝ ↦ Real.exp (-v) * v ^ r) (Set.Ioi 0) := by
    simpa only [add_sub_cancel_right, Real.rpow_natCast] using
      Real.GammaIntegral_convergent (s := (r : ℝ) + 1) (by positivity)
  have hmeas : AEStronglyMeasurable
      (fun v : ℝ ↦ |(-Real.exp (-v))| • ((Real.exp (-v)) ^ m * Real.log (Real.exp (-v)) ^ r))
      (volume.restrict (Set.Ioi 0)) := by
    have hcont : Continuous fun v : ℝ ↦
        |(-Real.exp (-v))| • ((Real.exp (-v)) ^ m * Real.log (Real.exp (-v)) ^ r) := by
      simp only [abs_neg, abs_of_pos (Real.exp_pos _), Real.log_exp, smul_eq_mul]
      fun_prop
    exact hcont.aestronglyMeasurable
  refine hgam.mono' hmeas ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall ?_))
  intro v hv
  have hv_pos : 0 < v := hv
  simp only [abs_neg, abs_of_pos (Real.exp_pos (-v)), Real.log_exp, smul_eq_mul, norm_mul,
    Real.norm_of_nonneg (Real.exp_pos (-v)).le, norm_pow, norm_neg,
    Real.norm_of_nonneg hv_pos.le]
  have hpow_le : Real.exp (-v) ^ m ≤ 1 :=
    pow_le_one₀ (Real.exp_pos (-v)).le (Real.exp_le_one_iff.mpr (by linarith))
  calc Real.exp (-v) * (Real.exp (-v) ^ m * v ^ r)
      ≤ Real.exp (-v) * (1 * v ^ r) := by gcongr
    _ = Real.exp (-v) * v ^ r := by ring

/-- Interval integrability of $z \mapsto z^{j - 1} \log^r(z)$ on $[0, 1]$ for $j \ge 1$ and
$r \in \mathbb{N}$. -/
theorem intervalIntegrable_pow_mul_log_zero_one {j : ℕ} (hj : 1 ≤ j) (r : ℕ) :
    IntervalIntegrable (fun z : ℝ ↦ z ^ (j - 1) * Real.log z ^ r) volume 0 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [Nat.add_sub_cancel]
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    (integrableOn_Ioo_pow_mul_log m r)

/-- Exact evaluation $\int_0^1 z^{j - 1} \log^r(z)\,dz = \frac{(-1)^r r!}{j^{r + 1}}$ for
$j \ge 1$ and $r \in \mathbb{N}$. -/
theorem integral_pow_mul_log_zero_one {j : ℕ} (hj : 1 ≤ j) (r : ℕ) :
    ∫ z in (0 : ℝ)..1, z ^ (j - 1) * Real.log z ^ r =
      (-1 : ℝ) ^ r * (r.factorial : ℝ) / (j : ℝ) ^ (r + 1) := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← exp_neg_image_Ioi, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      hasDerivWithinAt_exp_neg_Ioi injOn_exp_neg_Ioi]
  have hcongr : Set.EqOn
      (fun v : ℝ ↦ |(-Real.exp (-v))| • ((Real.exp (-v)) ^ (j - 1) * Real.log (Real.exp (-v)) ^ r))
      (fun v : ℝ ↦ (-1 : ℝ) ^ r * (v ^ ((r : ℝ) + 1 - 1) * Real.exp (-((j : ℝ) * v))))
      (Set.Ioi 0) := by
    intro v hv
    have hj_sub : j - 1 + 1 = j := Nat.sub_add_cancel hj
    simp only [abs_neg, abs_of_pos (Real.exp_pos (-v)), Real.log_exp, smul_eq_mul,
      add_sub_cancel_right, Real.rpow_natCast]
    calc Real.exp (-v) * (Real.exp (-v) ^ (j - 1) * (-v) ^ r)
        = (-v) ^ r * (Real.exp (-v) ^ (j - 1) * Real.exp (-v)) := by ring
      _ = ((-1 : ℝ) * v) ^ r * Real.exp (-v) ^ (j - 1 + 1) := by rw [pow_succ, neg_one_mul]
      _ = (-1 : ℝ) ^ r * (v ^ r * Real.exp (-((j : ℝ) * v))) := by
          rw [hj_sub, mul_pow, ← Real.exp_nat_mul]; ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hgam_eq := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (r : ℝ) + 1) (r := (j : ℝ)) (by positivity) hj_pos
  rw [hgam_eq, Real.Gamma_nat_eq_factorial,
    show (r : ℝ) + 1 = ((r + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast, one_div, inv_pow]
  have hj_ne : (j : ℝ) ≠ 0 := hj_pos.ne'
  field_simp

end ZeroOneLogIntegrals

/-! ### Partial Logarithmic Integrals on `[0, x]` for `x < 1` -/

section PartialLogIntegrals

/-- Interval integrability of $t \mapsto t^{n - 1} \log^m(1 - t)$ on $[0, x]$ for $n \ge 1$,
$m \in \mathbb{N}$, and $x < 1$. -/
theorem intervalIntegrable_pow_mul_log_one_sub_of_lt_one {n m : ℕ} {x : ℝ} (hn : 1 ≤ n)
    (hx : x < 1) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (n - 1) * Real.log (1 - t) ^ m) volume 0 x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  have hsub_ne : ∀ t ∈ Set.uIcc (0 : ℝ) x, 1 - t ≠ 0 := by
    intro t ht
    have ht_le : t ≤ max 0 x := ht.2
    have hmax_lt : max 0 x < 1 := max_lt zero_lt_one hx
    linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ k * Real.log (1 - t) ^ m) (Set.uIcc (0 : ℝ) x) :=
    ((continuous_pow k).continuousOn).mul
      (((continuousOn_const.sub continuousOn_id).log hsub_ne).pow m)
  exact hcont.intervalIntegrable

private lemma integral_zero_to_x_pow_mul_log_one_sub_zero {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, t ^ (n - 1) * Real.log (1 - t) ^ 0 = x ^ n / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ ↦ s ^ n / (n : ℝ)) (t ^ (n - 1) * Real.log (1 - t) ^ 0) t := by
    intro t _
    simp only [pow_zero, mul_one]
    refine ((hasDerivAt_pow n t).div_const (n : ℝ)).congr_deriv ?_
    rw [mul_div_cancel_left₀ _ hn_ne]
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ (n - 1) * Real.log (1 - t) ^ 0) volume 0 x := by
    simp only [pow_zero, mul_one]
    exact ((continuous_pow (n - 1)).continuousOn).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, zero_pow (by omega), zero_div,
    sub_zero]

private lemma integral_zero_to_x_pow_mul_log_one_sub_succ {n m : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x < 1) :
    ∫ t in (0 : ℝ)..x, t ^ (n - 1) * Real.log (1 - t) ^ (m + 1) =
      (x ^ n - 1) / (n : ℝ) * Real.log (1 - x) ^ (m + 1) -
        ((m + 1 : ℝ) / (n : ℝ)) *
          ∑ k ∈ Finset.Icc 1 n, ∫ t in (0 : ℝ)..x, t ^ (k - 1) * Real.log (1 - t) ^ m := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hsub_ne : ∀ t ∈ Set.uIcc (0 : ℝ) x, 1 - t ≠ 0 := by
    intro t ht
    have hmax_lt : max 0 x < 1 := max_lt zero_lt_one hx
    linarith [ht.2]
  let u : ℝ → ℝ := fun t ↦ Real.log (1 - t) ^ (m + 1)
  let u' : ℝ → ℝ := fun t ↦ ((m : ℝ) + 1) * Real.log (1 - t) ^ m * (-1 / (1 - t))
  let v : ℝ → ℝ := fun t ↦ (t ^ n - 1) / (n : ℝ)
  let v' : ℝ → ℝ := fun t ↦ t ^ (n - 1)
  have hu : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt u (u' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-1 / (1 - t)) t := by
      simpa [div_eq_mul_inv] using h1.log (hsub_ne t ht)
    have h3 : HasDerivAt u (((m + 1 : ℕ) : ℝ) * Real.log (1 - t) ^ m * (-1 / (1 - t))) t := by
      simpa [u, Nat.add_sub_cancel] using h2.fun_pow (m + 1)
    simpa [u', Nat.cast_add, Nat.cast_one] using h3
  have hv : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt v (v' t) t := by
    intro t _
    refine (((hasDerivAt_pow n t).sub_const 1).div_const (n : ℝ)).congr_deriv ?_
    dsimp only [v']
    rw [mul_div_cancel_left₀ _ hn_ne]
  have hu'_cont : ContinuousOn u' (Set.uIcc (0 : ℝ) x) := by
    refine ContinuousOn.mul (continuousOn_const.mul
      (((continuousOn_const.sub continuousOn_id).log hsub_ne).pow m)) ?_
    exact continuousOn_const.div (continuousOn_const.sub continuousOn_id) hsub_ne
  have hu' : IntervalIntegrable u' volume 0 x := hu'_cont.intervalIntegrable
  have hv' : IntervalIntegrable v' volume 0 x :=
    ((continuous_pow (n - 1)).continuousOn).intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hswap_uv :
      (∫ t in (0 : ℝ)..x, t ^ (n - 1) * Real.log (1 - t) ^ (m + 1)) =
        ∫ t in (0 : ℝ)..x, u t * v' t := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [u, v']; ring
  have hu0 : u 0 = 0 := by simp [u]
  have hgeom : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      u' t * v t = ((m + 1 : ℝ) / (n : ℝ)) *
        ∑ k ∈ Finset.Icc 1 n, t ^ (k - 1) * Real.log (1 - t) ^ m := by
    intro t ht
    have ht_ne : 1 - t ≠ 0 := hsub_ne t ht
    have hsum_eq : (∑ k ∈ Finset.Icc 1 n, t ^ (k - 1)) = ∑ k ∈ Finset.range n, t ^ k := by
      refine Finset.sum_bij (fun k _ ↦ k - 1)
        (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
        (fun a ha b hb hab ↦ by
          have ha1 := (Finset.mem_Icc.mp ha).1
          have hb1 := (Finset.mem_Icc.mp hb).1
          omega)
        (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Finset.mem_range.mp hk⟩,
          Nat.add_sub_cancel k 1⟩)
        (fun _ _ ↦ rfl)
    have hgeom_mul : (∑ k ∈ Finset.range n, t ^ k) * (1 - t) = 1 - t ^ n := by
      have h := geom_sum_mul t n
      linarith
    have hdiv : -(t ^ n - 1) / (1 - t) = ∑ k ∈ Finset.Icc 1 n, t ^ (k - 1) := by
      rw [hsum_eq, div_eq_iff ht_ne]
      linarith
    dsimp only [u', v]
    rw [← Finset.sum_mul, ← hdiv]
    field_simp [ht_ne, hn_ne]
  have hint_k : ∀ k ∈ Finset.Icc 1 n,
      IntervalIntegrable (fun t : ℝ ↦ t ^ (k - 1) * Real.log (1 - t) ^ m) volume 0 x := by
    intro k hk
    exact intervalIntegrable_pow_mul_log_one_sub_of_lt_one (Finset.mem_Icc.mp hk).1 hx
  rw [hswap_uv, hibp, hu0, zero_mul, sub_zero]
  rw [intervalIntegral.integral_congr (fun t ht ↦ hgeom t ht),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hint_k]
  dsimp only [u, v]
  ring

private lemma integral_zero_to_x_pow_mul_log_one_sub_all (m : ℕ) :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {x : ℝ}, x < 1 →
      ∫ t in (0 : ℝ)..x, t ^ (n - 1) * Real.log (1 - t) ^ m =
        (m.factorial : ℝ) * (-1 : ℝ) ^ m / (n : ℝ) * weightedMhssUnit n m x +
          1 / (n : ℝ) * ∑ j ∈ Finset.range m,
            (-1 : ℝ) ^ j * (j.factorial : ℝ) * (m.choose j : ℝ) *
              Real.log (1 - x) ^ (m - j) *
              (weightedMhssUnit n j x - mhss n (List.replicate j 1)) := by
  induction m with
  | zero =>
    intro n hn x _
    rw [integral_zero_to_x_pow_mul_log_one_sub_zero hn x]
    simp [div_eq_mul_inv, mul_comm]
  | succ m ih =>
    intro n hn x hx
    rw [integral_zero_to_x_pow_mul_log_one_sub_succ hn hx]
    have hsum_ih :
        (∑ k ∈ Finset.Icc 1 n, ∫ t in (0 : ℝ)..x, t ^ (k - 1) * Real.log (1 - t) ^ m) =
          ((m.factorial : ℝ) * (-1 : ℝ) ^ m * weightedMhssUnit n (m + 1) x) +
            ∑ j ∈ Finset.range m,
              (-1 : ℝ) ^ j * (j.factorial : ℝ) * (m.choose j : ℝ) *
                Real.log (1 - x) ^ (m - j) *
                (weightedMhssUnit n (j + 1) x - mhss n (List.replicate (j + 1) 1)) := by
      have hterm : ∀ k ∈ Finset.Icc 1 n,
          (∫ t in (0 : ℝ)..x, t ^ (k - 1) * Real.log (1 - t) ^ m) =
            (m.factorial : ℝ) * (-1 : ℝ) ^ m * (weightedMhssUnit k m x / (k : ℝ)) +
              ∑ j ∈ Finset.range m,
                (-1 : ℝ) ^ j * (j.factorial : ℝ) * (m.choose j : ℝ) *
                  Real.log (1 - x) ^ (m - j) *
                  ((weightedMhssUnit k j x - mhss k (List.replicate j 1)) / (k : ℝ)) := by
        intro k hk
        rw [ih (Finset.mem_Icc.mp hk).1 hx, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
        weightedMhssUnit_succ_right]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [sub_div]
      rw [Finset.sum_sub_distrib, weightedMhssUnit_succ_right, List.replicate_succ, mhss_cons]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_one, one_div_mul_eq_div]
    rw [hsum_ih, mul_add, ← sub_sub]
    have hmain_term :
        -((m + 1 : ℝ) / (n : ℝ)) *
            ((m.factorial : ℝ) * (-1 : ℝ) ^ m * weightedMhssUnit n (m + 1) x) =
          ((m + 1).factorial : ℝ) * (-1 : ℝ) ^ (m + 1) / (n : ℝ) *
            weightedMhssUnit n (m + 1) x := by
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      ring
    have hcoeff_j : ∀ j ∈ Finset.range m,
        -((m + 1 : ℝ) / (n : ℝ)) *
            ((-1 : ℝ) ^ j * (j.factorial : ℝ) * (m.choose j : ℝ) *
              Real.log (1 - x) ^ (m - j) *
              (weightedMhssUnit n (j + 1) x - mhss n (List.replicate (j + 1) 1))) =
          1 / (n : ℝ) *
            ((-1 : ℝ) ^ (j + 1) * ((j + 1).factorial : ℝ) * ((m + 1).choose (j + 1) : ℝ) *
              Real.log (1 - x) ^ (m + 1 - (j + 1)) *
              (weightedMhssUnit n (j + 1) x - mhss n (List.replicate (j + 1) 1))) := by
      intro j _
      have hch : (m + 1) * m.choose j = (m + 1).choose (j + 1) * (j + 1) :=
        Nat.add_one_mul_choose_eq m j
      have hchR : ((m + 1 : ℝ)) * (m.choose j : ℝ) =
          ((m + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1) := by
        exact_mod_cast hch
      rw [Nat.add_sub_add_right, pow_succ, Nat.factorial_succ]
      push_cast
      calc -((m + 1 : ℝ) / (n : ℝ)) *
            ((-1 : ℝ) ^ j * (j.factorial : ℝ) * (m.choose j : ℝ) *
              Real.log (1 - x) ^ (m - j) *
              (weightedMhssUnit n (j + 1) x - mhss n (List.replicate (j + 1) 1)))
          = 1 / (n : ℝ) *
              ((-1 : ℝ) ^ j * (-1 : ℝ) * (j.factorial : ℝ) *
                ((m + 1 : ℝ) * (m.choose j : ℝ)) * Real.log (1 - x) ^ (m - j) *
                (weightedMhssUnit n (j + 1) x - mhss n (List.replicate (j + 1) 1))) := by ring
        _ = 1 / (n : ℝ) *
              ((-1 : ℝ) ^ j * (-1 : ℝ) * (((j : ℝ) + 1) * (j.factorial : ℝ)) *
                ((m + 1).choose (j + 1) : ℝ) * Real.log (1 - x) ^ (m - j) *
                (weightedMhssUnit n (j + 1) x - mhss n (List.replicate (j + 1) 1))) := by
            rw [hchR]; ring
    have hsum_j :
        (x ^ n - 1) / (n : ℝ) * Real.log (1 - x) ^ (m + 1) -
            ((m + 1 : ℝ) / (n : ℝ)) * ∑ j ∈ Finset.range m,
              (-1 : ℝ) ^ j * (j.factorial : ℝ) * (m.choose j : ℝ) *
                Real.log (1 - x) ^ (m - j) *
                (weightedMhssUnit n (j + 1) x - mhss n (List.replicate (j + 1) 1)) =
          1 / (n : ℝ) * ∑ j ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ j * (j.factorial : ℝ) * ((m + 1).choose j : ℝ) *
              Real.log (1 - x) ^ (m + 1 - j) *
              (weightedMhssUnit n j x - mhss n (List.replicate j 1)) := by
      rw [Finset.sum_range_succ', mul_add]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, one_mul,
        Nat.choose_zero_right, Nat.sub_zero, weightedMhssUnit_zero_right, List.replicate_zero,
        mhss_nil]
      have hrest :
          -((m + 1 : ℝ) / (n : ℝ)) * ∑ j ∈ Finset.range m,
              (-1 : ℝ) ^ j * (j.factorial : ℝ) * (m.choose j : ℝ) *
                Real.log (1 - x) ^ (m - j) *
                (weightedMhssUnit n (j + 1) x - mhss n (List.replicate (j + 1) 1)) =
            1 / (n : ℝ) * ∑ j ∈ Finset.range m,
              (-1 : ℝ) ^ (j + 1) * ((j + 1).factorial : ℝ) * ((m + 1).choose (j + 1) : ℝ) *
                Real.log (1 - x) ^ (m + 1 - (j + 1)) *
                (weightedMhssUnit n (j + 1) x - mhss n (List.replicate (j + 1) 1)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj ↦ hcoeff_j j hj
      have hsum_neg :
          -(∑ j ∈ Finset.range m,
              (-1 : ℝ) ^ j * (j.factorial : ℝ) * (m.choose j : ℝ) *
                Real.log (1 - x) ^ (m - j) *
                (weightedMhssUnit n (j + 1) x - mhss n (List.replicate (j + 1) 1))) =
            (-1 : ℝ) * ∑ j ∈ Finset.range m,
              (-1 : ℝ) ^ j * (j.factorial : ℝ) * (m.choose j : ℝ) *
                Real.log (1 - x) ^ (m - j) *
                (weightedMhssUnit n (j + 1) x - mhss n (List.replicate (j + 1) 1)) := by
        ring
      rw [sub_eq_add_neg, show -(((m + 1 : ℝ) / (n : ℝ)) *
          ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * (j.factorial : ℝ) * (m.choose j : ℝ) *
            Real.log (1 - x) ^ (m - j) *
            (weightedMhssUnit n (j + 1) x - mhss n (List.replicate (j + 1) 1))) =
          -((m + 1 : ℝ) / (n : ℝ)) * ∑ j ∈ Finset.range m,
            (-1 : ℝ) ^ j * (j.factorial : ℝ) * (m.choose j : ℝ) * Real.log (1 - x) ^ (m - j) *
              (weightedMhssUnit n (j + 1) x - mhss n (List.replicate (j + 1) 1)) by ring,
        hrest, add_comm]
      clear hsum_neg
      congr 1
      ring
    calc (x ^ n - 1) / (n : ℝ) * Real.log (1 - x) ^ (m + 1) -
          ((m + 1 : ℝ) / (n : ℝ)) *
            ((m.factorial : ℝ) * (-1 : ℝ) ^ m * weightedMhssUnit n (m + 1) x) -
          ((m + 1 : ℝ) / (n : ℝ)) * ∑ j ∈ Finset.range m,
            (-1 : ℝ) ^ j * (j.factorial : ℝ) * (m.choose j : ℝ) *
              Real.log (1 - x) ^ (m - j) *
              (weightedMhssUnit n (j + 1) x - mhss n (List.replicate (j + 1) 1))
        = -((m + 1 : ℝ) / (n : ℝ)) *
            ((m.factorial : ℝ) * (-1 : ℝ) ^ m * weightedMhssUnit n (m + 1) x) +
            ((x ^ n - 1) / (n : ℝ) * Real.log (1 - x) ^ (m + 1) -
              ((m + 1 : ℝ) / (n : ℝ)) * ∑ j ∈ Finset.range m,
                (-1 : ℝ) ^ j * (j.factorial : ℝ) * (m.choose j : ℝ) *
                  Real.log (1 - x) ^ (m - j) *
                  (weightedMhssUnit n (j + 1) x - mhss n (List.replicate (j + 1) 1))) := by ring
      _ = ((m + 1).factorial : ℝ) * (-1 : ℝ) ^ (m + 1) / (n : ℝ) *
            weightedMhssUnit n (m + 1) x +
            1 / (n : ℝ) * ∑ j ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ j * (j.factorial : ℝ) * ((m + 1).choose j : ℝ) *
                Real.log (1 - x) ^ (m + 1 - j) *
                (weightedMhssUnit n j x - mhss n (List.replicate j 1)) := by
          rw [hmain_term, hsum_j]

/-- Evaluation of the partial logarithmic integral
$\int_0^x t^{n - 1} \log^m(1 - t)\,dt$ for $n, m \ge 1$ and $x < 1$ in terms of
`weightedMhssUnit` and `mhss`. -/
theorem integral_zero_to_x_pow_mul_log_one_sub {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {x : ℝ}
    (hx : x < 1) :
    ∫ t in (0 : ℝ)..x, t ^ (n - 1) * Real.log (1 - t) ^ m =
      (m.factorial : ℝ) * (-1 : ℝ) ^ m / (n : ℝ) * weightedMhssUnit n m x +
        1 / (n : ℝ) * ∑ j ∈ Finset.range m,
          (-1 : ℝ) ^ j * (j.factorial : ℝ) * (m.choose j : ℝ) * Real.log (1 - x) ^ (m - j) *
            (weightedMhssUnit n j x - mhss n (List.replicate j 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact integral_zero_to_x_pow_mul_log_one_sub_all (k + 1) hn hx

end PartialLogIntegrals

/-! ### Definite Logarithmic Integrals and Harmonic Bell Numbers -/

section DefiniteBellLogIntegrals

/-- Integrability of $t \mapsto t^{n - 1} \log^p(1 - t)$ on $(0, 1)$ for $n \ge 1$ and
$p \in \mathbb{N}$. -/
theorem integrableOn_Ioo_pow_mul_log_one_sub {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (n - 1) * Real.log (1 - t) ^ p) (Set.Ioo 0 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  have hlog : IntervalIntegrable (fun u : ℝ ↦ Real.log u ^ p) volume 0 1 := by
    have h0 := intervalIntegrable_pow_mul_log_zero_one (j := 1) le_rfl p
    simpa only [Nat.sub_self, pow_zero, one_mul] using h0
  have hsub : IntervalIntegrable (fun t : ℝ ↦ Real.log (1 - t) ^ p) volume 0 1 := by
    simpa only [sub_zero, sub_self] using (hlog.comp_sub_left 1).symm
  have hfull : IntervalIntegrable (fun t : ℝ ↦ t ^ k * Real.log (1 - t) ^ p) volume 0 1 :=
    hsub.continuousOn_mul ((continuous_pow k).continuousOn)
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hfull

/-- Interval integrability of $t \mapsto t^{n - 1} \log^p(1 - t)$ on $[0, 1]$ for $n \ge 1$ and
$p \in \mathbb{N}$. -/
theorem intervalIntegrable_pow_mul_log_one_sub {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (n - 1) * Real.log (1 - t) ^ p) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    (integrableOn_Ioo_pow_mul_log_one_sub hn p)

private lemma continuous_weightedMhssUnit (n r : ℕ) : Continuous (weightedMhssUnit n r) := by
  induction r generalizing n with
  | zero =>
    have heq : weightedMhssUnit n 0 = fun x : ℝ ↦ x ^ n := by
      ext x; rw [weightedMhssUnit_zero_right]
    rw [heq]
    exact continuous_pow n
  | succ r ih =>
    have heq : weightedMhssUnit n (r + 1) =
        fun x : ℝ ↦ ∑ k ∈ Finset.Icc 1 n, weightedMhssUnit k r x / (k : ℝ) := by
      ext x; rw [weightedMhssUnit_succ_right]
    rw [heq]
    exact continuous_finsetSum (Finset.Icc 1 n) fun k _ ↦ (ih k).div_const (k : ℝ)

private lemma tendsto_log_pow_mul_one_sub_nhdsLT_one {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun x : ℝ ↦ Real.log (1 - x) ^ r * (1 - x)) (𝓝[<] 1) (𝓝 0) := by
  have hbase : Tendsto (fun u : ℝ ↦ Real.log u ^ r * u) (𝓝[>] 0) (𝓝 0) := by
    have hr_pos : (0 : ℝ) < 1 / (r : ℝ) := by positivity
    have h1 := (tendsto_log_mul_rpow_nhdsGT_zero hr_pos).pow r
    rw [zero_pow (by omega)] at h1
    refine h1.congr' ((eventually_mem_nhdsWithin).mono fun u hu ↦ ?_)
    have hu_pos : 0 < u := hu
    have hr_ne : (r : ℝ) ≠ 0 := by positivity
    rw [mul_pow, ← Real.rpow_natCast (u ^ (1 / (r : ℝ))) r,
      ← Real.rpow_mul hu_pos.le, one_div_mul_cancel hr_ne, Real.rpow_one]
  have hsub : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact ((continuous_sub_left (1 : ℝ)).tendsto' 1 0 (sub_self 1)).mono_left
        nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun x hx ↦ sub_pos.mpr hx
  exact hbase.comp hsub

private lemma tendsto_log_pow_mul_weightedMhssUnit_sub_mhss {r : ℕ} (hr : 1 ≤ r) (n j : ℕ) :
    Tendsto
      (fun x : ℝ ↦ Real.log (1 - x) ^ r * (weightedMhssUnit n j x - mhss n (List.replicate j 1)))
      (𝓝[<] 1) (𝓝 0) := by
  induction j generalizing n with
  | zero =>
    have hfactor : ∀ x : ℝ,
        Real.log (1 - x) ^ r * (weightedMhssUnit n 0 x - mhss n (List.replicate 0 1)) =
          (Real.log (1 - x) ^ r * (1 - x)) * (-∑ i ∈ Finset.range n, x ^ i) := by
      intro x
      simp only [weightedMhssUnit_zero_right, List.replicate_zero, mhss_nil]
      have hgeom : (∑ i ∈ Finset.range n, x ^ i) * (x - 1) = x ^ n - 1 := geom_sum_mul x n
      linear_combination -(Real.log (1 - x) ^ r) * hgeom
    simp_rw [hfactor]
    have hpoly : Tendsto (fun x : ℝ ↦ -∑ i ∈ Finset.range n, x ^ i) (𝓝[<] 1)
        (𝓝 (-∑ i ∈ Finset.range n, (1 : ℝ) ^ i)) :=
      ((continuous_finsetSum _ fun i _ ↦ continuous_pow i).neg.continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    simpa only [zero_mul] using (tendsto_log_pow_mul_one_sub_nhdsLT_one hr).mul hpoly
  | succ j ih =>
    have hsplit : ∀ x : ℝ,
        Real.log (1 - x) ^ r *
            (weightedMhssUnit n (j + 1) x - mhss n (List.replicate (j + 1) 1)) =
          ∑ k ∈ Finset.Icc 1 n,
            (Real.log (1 - x) ^ r * (weightedMhssUnit k j x - mhss k (List.replicate j 1))) /
              (k : ℝ) := by
      intro x
      rw [weightedMhssUnit_succ_right, List.replicate_succ, mhss_cons, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_one, one_div_mul_eq_div]
      ring
    simp_rw [hsplit]
    have hsum : Tendsto
        (fun x : ℝ ↦ ∑ k ∈ Finset.Icc 1 n,
          (Real.log (1 - x) ^ r * (weightedMhssUnit k j x - mhss k (List.replicate j 1))) /
            (k : ℝ))
        (𝓝[<] 1) (𝓝 (∑ k ∈ Finset.Icc 1 n, (0 : ℝ))) :=
      tendsto_finsetSum (Finset.Icc 1 n) fun k _ ↦ by
        simpa only [zero_div] using (ih k).div_const (k : ℝ)
    simpa only [Finset.sum_const_zero] using hsum

/-- Definite logarithmic integral identity: for $n \ge 1$ and $p \in \mathbb{N}$,
$\int_0^1 t^{n - 1} \log^p(1 - t)\,dt = \frac{(-1)^p Y_p(n)}{n}$. -/
theorem integral_pow_mul_log_one_sub_eq_harmonicBell {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ (n - 1) * Real.log (1 - t) ^ p =
      (-1 : ℝ) ^ p * harmonicBell p n / (n : ℝ) := by
  cases p with
  | zero =>
    simpa only [pow_zero, one_mul, one_pow, harmonicBell_zero, mul_one] using
      integral_zero_to_x_pow_mul_log_one_sub_zero hn 1
  | succ m =>
    have hcont : ContinuousOn
        (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, t ^ (n - 1) * Real.log (1 - t) ^ (m + 1))
        (Set.Icc 0 1) := by
      rw [← Set.uIcc_of_le zero_le_one]
      exact intervalIntegral.continuousOn_primitive_interval'
        (intervalIntegrable_pow_mul_log_one_sub hn (m + 1)) Set.left_mem_uIcc
    have hlim_lhs : Tendsto
        (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, t ^ (n - 1) * Real.log (1 - t) ^ (m + 1))
        (𝓝[<] 1)
        (𝓝 (∫ t in (0 : ℝ)..1, t ^ (n - 1) * Real.log (1 - t) ^ (m + 1))) := by
      have hcw := hcont.continuousWithinAt (by simp : (1 : ℝ) ∈ Set.Icc 0 1)
      refine hcw.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_id.mono_left nhdsWithin_le_nhds) ?_)
      exact mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Set.Ioo_subset_Icc_self
    have hlim_first : Tendsto
        (fun x : ℝ ↦ ((m + 1).factorial : ℝ) * (-1 : ℝ) ^ (m + 1) / (n : ℝ) *
          weightedMhssUnit n (m + 1) x)
        (𝓝[<] 1)
        (𝓝 (((m + 1).factorial : ℝ) * (-1 : ℝ) ^ (m + 1) / (n : ℝ) *
          weightedMhssUnit n (m + 1) 1)) :=
      tendsto_const_nhds.mul
        ((continuous_weightedMhssUnit n (m + 1)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds)
    have hfirst_eq :
        ((m + 1).factorial : ℝ) * (-1 : ℝ) ^ (m + 1) / (n : ℝ) * weightedMhssUnit n (m + 1) 1 =
          (-1 : ℝ) ^ (m + 1) * harmonicBell (m + 1) n / (n : ℝ) := by
      rw [weightedMhssUnit_one_eq_mhss, mhss_replicate_one_eq_harmonicBell_div_factorial]
      have hfac : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
      field_simp
    have hlim_rem : Tendsto
        (fun x : ℝ ↦ 1 / (n : ℝ) * ∑ j ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ j * (j.factorial : ℝ) * ((m + 1).choose j : ℝ) *
            Real.log (1 - x) ^ (m + 1 - j) *
            (weightedMhssUnit n j x - mhss n (List.replicate j 1)))
        (𝓝[<] 1) (𝓝 0) := by
      have hsum_t : Tendsto
          (fun x : ℝ ↦ ∑ j ∈ Finset.range (m + 1),
            ((-1 : ℝ) ^ j * (j.factorial : ℝ) * ((m + 1).choose j : ℝ)) *
              (Real.log (1 - x) ^ (m + 1 - j) *
                (weightedMhssUnit n j x - mhss n (List.replicate j 1))))
          (𝓝[<] 1) (𝓝 (∑ _j ∈ Finset.range (m + 1), (0 : ℝ))) :=
        tendsto_finsetSum (Finset.range (m + 1)) fun j hj ↦ by
          have hj_le : j < m + 1 := Finset.mem_range.mp hj
          have hlim_j := tendsto_log_pow_mul_weightedMhssUnit_sub_mhss (by omega : 1 ≤ m + 1 - j)
            n j
          simpa only [mul_zero] using
            (tendsto_const_nhds (x := (-1 : ℝ) ^ j * (j.factorial : ℝ) *
              ((m + 1).choose j : ℝ))).mul hlim_j
      have hsum : Tendsto
          (fun x : ℝ ↦ ∑ j ∈ Finset.range (m + 1),
            ((-1 : ℝ) ^ j * (j.factorial : ℝ) * ((m + 1).choose j : ℝ)) *
              (Real.log (1 - x) ^ (m + 1 - j) *
                (weightedMhssUnit n j x - mhss n (List.replicate j 1))))
          (𝓝[<] 1) (𝓝 0) := by
        simpa only [Finset.sum_const_zero] using hsum_t
      have hcongr_sum : ∀ x : ℝ,
          1 / (n : ℝ) * ∑ j ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ j * (j.factorial : ℝ) * ((m + 1).choose j : ℝ) *
                Real.log (1 - x) ^ (m + 1 - j) *
                (weightedMhssUnit n j x - mhss n (List.replicate j 1)) =
            1 / (n : ℝ) * ∑ j ∈ Finset.range (m + 1),
              ((-1 : ℝ) ^ j * (j.factorial : ℝ) * ((m + 1).choose j : ℝ)) *
                (Real.log (1 - x) ^ (m + 1 - j) *
                  (weightedMhssUnit n j x - mhss n (List.replicate j 1))) := by
        intro x
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hcongr_sum]
      simpa only [mul_zero] using tendsto_const_nhds.mul hsum
    have hlim_rhs : Tendsto
        (fun x : ℝ ↦ ((m + 1).factorial : ℝ) * (-1 : ℝ) ^ (m + 1) / (n : ℝ) *
            weightedMhssUnit n (m + 1) x +
          1 / (n : ℝ) * ∑ j ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ j * (j.factorial : ℝ) * ((m + 1).choose j : ℝ) *
              Real.log (1 - x) ^ (m + 1 - j) *
              (weightedMhssUnit n j x - mhss n (List.replicate j 1)))
        (𝓝[<] 1)
        (𝓝 ((-1 : ℝ) ^ (m + 1) * harmonicBell (m + 1) n / (n : ℝ))) := by
      rw [← hfirst_eq]
      simpa only [add_zero] using hlim_first.add hlim_rem
    have hlim_lhs' : Tendsto
        (fun x : ℝ ↦ ((m + 1).factorial : ℝ) * (-1 : ℝ) ^ (m + 1) / (n : ℝ) *
            weightedMhssUnit n (m + 1) x +
          1 / (n : ℝ) * ∑ j ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ j * (j.factorial : ℝ) * ((m + 1).choose j : ℝ) *
              Real.log (1 - x) ^ (m + 1 - j) *
              (weightedMhssUnit n j x - mhss n (List.replicate j 1)))
        (𝓝[<] 1)
        (𝓝 (∫ t in (0 : ℝ)..1, t ^ (n - 1) * Real.log (1 - t) ^ (m + 1))) := by
      refine hlim_lhs.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
      exact integral_zero_to_x_pow_mul_log_one_sub hn (Nat.succ_pos m) hx
    exact tendsto_nhds_unique hlim_lhs' hlim_rhs

end DefiniteBellLogIntegrals

/-! ### Shifted Multiple Harmonic Star Sums -/

section ShiftedMhss

/-- Shifted antitone product decomposition: for $n, l \in \mathbb{N}$ and index list $k$,
$\sum_{n \ge n_1 \ge \cdots \ge n_r > 0} \prod_{j=1}^r \frac{1}{(n_j + l)^{k_j}}
= (-1)^r \sum_{j=0}^r (-1)^j \zeta_{n + l}^\star(k_{<j}) \zeta_l((k_{\ge j})^{\mathrm{rev}})$. -/
theorem sum_shifted_antitone_prod_eq (n l : ℕ) (k : List ℕ) :
    (∑ u : {u : Fin k.length → Fin n // Antitone u},
        ∏ j : Fin k.length, 1 / (((u.1 j : ℕ) + 1 + l : ℕ) : ℝ) ^ k[j]) =
      (-1 : ℝ) ^ k.length * ∑ j ∈ Finset.range (k.length + 1),
        (-1 : ℝ) ^ j * mhss (n + l) (k.take j) * mhs l (k.drop j).reverse := by
  let fs : List (ℕ → ℝ) := k.map fun kj (m : ℕ) ↦ (1 : ℝ) / (m : ℝ) ^ kj
  have hshift := MultipleZeta.seqHarmonicStarSum_shift n l fs
  have hlhs :
      MultipleZeta.seqHarmonicStarSum n (fs.map fun f (m : ℕ) ↦ f (m + l)) =
        ∑ u : {u : Fin k.length → Fin n // Antitone u},
          ∏ j : Fin k.length, 1 / (((u.1 j : ℕ) + 1 + l : ℕ) : ℝ) ^ k[j] := by
    rw [MultipleZeta.seqHarmonicStarSum_eq_sum_antitone]
    have hlen : (fs.map fun f (m : ℕ) ↦ f (m + l)).length = k.length := by simp [fs]
    let e : {u : Fin k.length → Fin n // Antitone u} ≃
        {u : Fin (fs.map fun f (m : ℕ) ↦ f (m + l)).length → Fin n // Antitone u} :=
      { toFun := fun u ↦ ⟨fun i ↦ u.1 (i.cast hlen), fun _ _ hij ↦ u.2 hij⟩
        invFun := fun u ↦ ⟨fun i ↦ u.1 (i.cast hlen.symm), fun _ _ hij ↦ u.2 hij⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← (finCongr hlen.symm).prod_comp]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    change (fs.map fun (f : ℕ → ℝ) (m : ℕ) ↦ f (m + l))[(j.cast hlen.symm).1]
      ((u.1 j : ℕ) + 1) = _
    simp [fs]
  have hrhs :
      (-1 : ℝ) ^ fs.length * ∑ j ∈ Finset.range (fs.length + 1),
          (-1 : ℝ) ^ j * MultipleZeta.seqHarmonicStarSum (n + l) (fs.take j) *
            MultipleZeta.seqHarmonicSum l (fs.drop j).reverse =
        (-1 : ℝ) ^ k.length * ∑ j ∈ Finset.range (k.length + 1),
          (-1 : ℝ) ^ j * mhss (n + l) (k.take j) * mhs l (k.drop j).reverse := by
    have hfs_len : fs.length = k.length := List.length_map _
    rw [hfs_len]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have htake : fs.take j = (k.take j).map fun kj (m : ℕ) ↦ (1 : ℝ) / (m : ℝ) ^ kj := by
      dsimp only [fs]; rw [← List.map_take]
    have hdrop : (fs.drop j).reverse =
        ((k.drop j).reverse).map fun kj (m : ℕ) ↦ (1 : ℝ) / (m : ℝ) ^ kj := by
      dsimp only [fs]; rw [← List.map_drop, ← List.map_reverse]
    rw [htake, hdrop, ← mhss_def, ← mhs_def]
  rw [← hlhs, hshift, hrhs]

/-- Repeated-unit specialization of `sum_shifted_antitone_prod_eq`: for $1 \le j \le n$ and
$1 \le p$,
$\sum_{n - j + 1 \ge i_1 \ge \cdots \ge i_{p - 1} \ge 1}
\frac{1}{(i_1 + j - 1) \cdots (i_{p - 1} + j - 1)}
= (-1)^{p - 1} \sum_{i = 0}^{p - 1} (-1)^i \zeta_n^\star(\{1\}_i)
\zeta_{j - 1}(\{1\}_{p - 1 - i})$. -/
theorem sum_shifted_replicate_one_eq {n j p : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) (hp : 1 ≤ p) :
    (∑ u : {u : Fin (p - 1) → Fin (n - j + 1) // Antitone u},
        ∏ i : Fin (p - 1), 1 / (((u.1 i : ℕ) + j : ℕ) : ℝ)) =
      (-1 : ℝ) ^ (p - 1) * ∑ i ∈ Finset.range p,
        (-1 : ℝ) ^ i * mhss n (List.replicate i 1) *
          mhs (j - 1) (List.replicate (p - 1 - i) 1) := by
  let k : List ℕ := List.replicate (p - 1) 1
  have hspec := sum_shifted_antitone_prod_eq (n - j + 1) (j - 1) k
  have hlen : k.length = p - 1 := List.length_replicate
  have hlhs :
      (∑ u : {u : Fin (p - 1) → Fin (n - j + 1) // Antitone u},
          ∏ i : Fin (p - 1), 1 / (((u.1 i : ℕ) + j : ℕ) : ℝ)) =
        ∑ u : {u : Fin k.length → Fin (n - j + 1) // Antitone u},
          ∏ i : Fin k.length, 1 / (((u.1 i : ℕ) + 1 + (j - 1) : ℕ) : ℝ) ^ k[i] := by
    let e : {u : Fin (p - 1) → Fin (n - j + 1) // Antitone u} ≃
        {u : Fin k.length → Fin (n - j + 1) // Antitone u} :=
      { toFun := fun u ↦ ⟨fun i ↦ u.1 (i.cast hlen), fun _ _ hij ↦ u.2 hij⟩
        invFun := fun u ↦ ⟨fun i ↦ u.1 (i.cast hlen.symm), fun _ _ hij ↦ u.2 hij⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← (finCongr hlen.symm).prod_comp]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hk_i : k[(i.cast hlen.symm).1] = 1 := by
      dsimp only [k]; exact List.getElem_replicate _
    have hidx : (u.1 i : ℕ) + 1 + (j - 1) = (u.1 i : ℕ) + j := by omega
    change _ = 1 / (((u.1 i : ℕ) + 1 + (j - 1) : ℕ) : ℝ) ^ k[(i.cast hlen.symm).1]
    rw [hk_i, pow_one, hidx]
  have hrhs :
      (-1 : ℝ) ^ k.length * ∑ i ∈ Finset.range (k.length + 1),
          (-1 : ℝ) ^ i * mhss (n - j + 1 + (j - 1)) (k.take i) * mhs (j - 1) (k.drop i).reverse =
        (-1 : ℝ) ^ (p - 1) * ∑ i ∈ Finset.range p,
          (-1 : ℝ) ^ i * mhss n (List.replicate i 1) *
            mhs (j - 1) (List.replicate (p - 1 - i) 1) := by
    have hn_eq : n - j + 1 + (j - 1) = n := by omega
    have hp_eq : p - 1 + 1 = p := by omega
    rw [hlen, hn_eq, hp_eq]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ p - 1 := by have := Finset.mem_range.mp hi; omega
    have htake : k.take i = List.replicate i 1 := by
      dsimp only [k]
      rw [List.take_replicate, min_eq_left hi_le]
    have hdrop : (k.drop i).reverse = List.replicate (p - 1 - i) 1 := by
      dsimp only [k]
      rw [List.drop_replicate, List.reverse_replicate]
    rw [htake, hdrop]
  rw [hlhs, hspec, hrhs]

end ShiftedMhss

/-! ### Summation Helpers for Sections 3–5 -/

section SummationHelpers

/-- Alternating binomial inversion identity: for $i \le p$,
$\sum_{l = i}^p (-1)^l \binom{l}{i} \binom{p}{l} = \mathbf{1}_{p = i} (-1)^p$. -/
theorem sum_Icc_alternating_choose_mul_choose (i p : ℕ) (hip : i ≤ p) :
    ∑ l ∈ Finset.Icc i p, (-1 : ℝ) ^ l * (l.choose i : ℝ) * (p.choose l : ℝ) =
      if p = i then (-1 : ℝ) ^ p else 0 := by
  have hbij :
      (∑ l ∈ Finset.Icc i p, (-1 : ℝ) ^ l * (l.choose i : ℝ) * (p.choose l : ℝ)) =
        ∑ k ∈ Finset.range (p - i + 1),
          (-1 : ℝ) ^ (i + k) * ((i + k).choose i : ℝ) * (p.choose (i + k) : ℝ) := by
    refine Finset.sum_bij (fun l _ ↦ l - i)
      (fun l hl ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hl; omega))
      (fun a ha b hb hab ↦ by
        have ha1 := (Finset.mem_Icc.mp ha).1
        have hb1 := (Finset.mem_Icc.mp hb).1
        omega)
      (fun k hk ↦ ⟨i + k, Finset.mem_Icc.mpr ⟨Nat.le_add_right i k,
        by have := Finset.mem_range.mp hk; omega⟩, Nat.add_sub_cancel_left i k⟩)
      fun l hl ↦ by
        have hl1 := (Finset.mem_Icc.mp hl).1
        rw [Nat.add_sub_cancel' hl1]
  have hterm :
      (∑ k ∈ Finset.range (p - i + 1),
          (-1 : ℝ) ^ (i + k) * ((i + k).choose i : ℝ) * (p.choose (i + k) : ℝ)) =
        (-1 : ℝ) ^ i * (p.choose i : ℝ) *
          ∑ k ∈ Finset.range (p - i + 1), (-1 : ℝ) ^ k * ((p - i).choose k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hch : p.choose (i + k) * (i + k).choose i = p.choose i * (p - i).choose k := by
      simpa only [Nat.add_sub_cancel_left] using Nat.choose_mul (n := p) (k := i + k) (s := i)
        (Nat.le_add_right i k)
    have hchR : (p.choose (i + k) : ℝ) * ((i + k).choose i : ℝ) =
        (p.choose i : ℝ) * ((p - i).choose k : ℝ) := by
      exact_mod_cast hch
    rw [pow_add]
    calc (-1 : ℝ) ^ i * (-1 : ℝ) ^ k * ((i + k).choose i : ℝ) * (p.choose (i + k) : ℝ)
        = (-1 : ℝ) ^ i * (-1 : ℝ) ^ k * ((p.choose (i + k) : ℝ) * ((i + k).choose i : ℝ)) := by ring
      _ = (-1 : ℝ) ^ i * (-1 : ℝ) ^ k * ((p.choose i : ℝ) * ((p - i).choose k : ℝ)) := by rw [hchR]
      _ = (-1 : ℝ) ^ i * (p.choose i : ℝ) * ((-1 : ℝ) ^ k * ((p - i).choose k : ℝ)) := by ring
  have halt : (∑ k ∈ Finset.range (p - i + 1), (-1 : ℝ) ^ k * ((p - i).choose k : ℝ)) =
      if p - i = 0 then 1 else 0 := by
    have hZ : (∑ k ∈ Finset.range (p - i + 1), ((-1 : ℤ) ^ k * ((p - i).choose k : ℤ))) =
        if p - i = 0 then 1 else 0 := Int.alternating_sum_range_choose
    have hR := congrArg (Int.cast : ℤ → ℝ) hZ
    push_cast at hR
    split_ifs at hR ⊢ <;> simpa using hR
  rw [hbij, hterm, halt]
  by_cases hpi : p = i
  · subst hpi; simp
  · have hne : p - i ≠ 0 := by omega
    simp [hpi, hne]

/-- Quadratic harmonic summation identity:
$\sum_{j = 1}^n \frac{H_j}{j} = \frac{H_n^2 + H_n^{(2)}}{2}$. -/
theorem sum_Icc_harmonic_div_eq (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (harmonic j : ℝ) / (j : ℝ) =
      ((harmonic n : ℝ) ^ 2 + Harmonic.genHarmonic n 2) / 2 := by
  have h1 : mhss n (List.replicate 2 1) = ∑ j ∈ Finset.Icc 1 n, (harmonic j : ℝ) / (j : ℝ) := by
    rw [List.replicate_succ, mhss_cons]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [List.replicate_one, mhss_singleton, Nat.cast_one, Harmonic.genHarmonic_one, pow_one,
      one_div_mul_eq_div]
  have h2 := mhss_replicate_one_eq_harmonicBell_div_factorial n 2
  rw [h1, harmonicBell_two, Nat.factorial_two, Nat.cast_two] at h2
  exact h2

end SummationHelpers

/-! ### Stirling Logarithmic-Power Series Convergence on `[-1, 1)` -/

section StirlingLogSeries

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ m ∈ Finset.range N, f (m + 1) := by
  refine Finset.sum_bij (fun n _ ↦ n - 1)
    (fun n hn ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega))
    (fun a ha b hb hab ↦ by
      have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega)
    (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos m, Finset.mem_range.mp hm⟩,
      Nat.add_sub_cancel m 1⟩)
    fun n hn ↦ by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hn).1]

private lemma stirlingFirst_div_factorial_integral_step (k M : ℕ) (x : ℝ)
    (hx : x ∈ Set.Icc (-1 : ℝ) 0) :
    (∑ n ∈ Finset.Icc 1 (M + 1),
        (Nat.stirlingFirst n (k + 1) : ℝ) * x ^ n / (n.factorial : ℝ)) =
      (∫ t in (0 : ℝ)..x,
        (∑ m ∈ Finset.range (M + 1),
          (Nat.stirlingFirst m k : ℝ) * t ^ m / (m.factorial : ℝ)) / (1 - t)) -
      ((Nat.stirlingFirst (M + 1) (k + 1) : ℝ) / (M.factorial : ℝ)) *
        ∫ t in (0 : ℝ)..x, t ^ (M + 1) / (1 - t) := by
  have h1t : ∀ t ∈ Set.uIcc (0 : ℝ) x, 1 - t ≠ 0 := by
    intro t ht
    rw [Set.uIcc_of_ge hx.2] at ht
    linarith [ht.2]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt
        (fun s : ℝ ↦
          ∑ n ∈ Finset.Icc 1 (M + 1),
            (Nat.stirlingFirst n (k + 1) : ℝ) * s ^ n / (n.factorial : ℝ))
        ((∑ m ∈ Finset.range (M + 1),
            (Nat.stirlingFirst m k : ℝ) * t ^ m / (m.factorial : ℝ)) / (1 - t) -
          ((Nat.stirlingFirst (M + 1) (k + 1) : ℝ) / (M.factorial : ℝ)) *
            (t ^ (M + 1) / (1 - t))) t := by
    intro t ht
    have hft : HasDerivAt
        (fun s : ℝ ↦
          ∑ n ∈ Finset.Icc 1 (M + 1),
            (Nat.stirlingFirst n (k + 1) : ℝ) * s ^ n / (n.factorial : ℝ))
        (∑ n ∈ Finset.Icc 1 (M + 1),
          (Nat.stirlingFirst n (k + 1) : ℝ) * t ^ (n - 1) / ((n - 1).factorial : ℝ)) t := by
      have hterm : ∀ n ∈ Finset.Icc 1 (M + 1),
          HasDerivAt (fun s : ℝ ↦ (Nat.stirlingFirst n (k + 1) : ℝ) * s ^ n / (n.factorial : ℝ))
            ((Nat.stirlingFirst n (k + 1) : ℝ) * t ^ (n - 1) / ((n - 1).factorial : ℝ)) t := by
        intro n hn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
          exact_mod_cast (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        have hpred_ne : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
        refine (((hasDerivAt_pow n t).const_mul (Nat.stirlingFirst n (k + 1) : ℝ)).div_const
          (n.factorial : ℝ)).congr_deriv ?_
        rw [hfac]
        field_simp [hn_ne, hpred_ne]
      simpa using HasDerivAt.fun_sum hterm
    refine hft.congr_deriv ?_
    have h1t_ne : 1 - t ≠ 0 := h1t t ht
    have hshift :
        (∑ n ∈ Finset.Icc 1 (M + 1),
            (Nat.stirlingFirst n (k + 1) : ℝ) * t ^ (n - 1) / ((n - 1).factorial : ℝ)) =
          ∑ m ∈ Finset.range (M + 1),
            (Nat.stirlingFirst (m + 1) (k + 1) : ℝ) * t ^ m / (m.factorial : ℝ) := by
      simpa only [Nat.add_sub_cancel] using sum_Icc_one_eq_sum_range (M + 1)
        (fun n ↦ (Nat.stirlingFirst n (k + 1) : ℝ) * t ^ (n - 1) / ((n - 1).factorial : ℝ))
    have hrec :
        (∑ m ∈ Finset.range (M + 1),
            (Nat.stirlingFirst (m + 1) (k + 1) : ℝ) * t ^ m / (m.factorial : ℝ)) =
          (∑ m ∈ Finset.range (M + 1),
            (Nat.stirlingFirst m k : ℝ) * t ^ m / (m.factorial : ℝ)) +
          ∑ m ∈ Finset.range M,
            (Nat.stirlingFirst (m + 1) (k + 1) : ℝ) * t ^ (m + 1) / (m.factorial : ℝ) := by
      have hsplit :
          (∑ m ∈ Finset.range (M + 1),
              (Nat.stirlingFirst (m + 1) (k + 1) : ℝ) * t ^ m / (m.factorial : ℝ)) =
            (∑ m ∈ Finset.range (M + 1),
              (Nat.stirlingFirst m k : ℝ) * t ^ m / (m.factorial : ℝ)) +
            ∑ m ∈ Finset.range (M + 1),
              (m : ℝ) * (Nat.stirlingFirst m (k + 1) : ℝ) * t ^ m / (m.factorial : ℝ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Nat.stirlingFirst_succ_succ, Nat.cast_add, Nat.cast_mul]; ring
      rw [hsplit]
      congr 1
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Nat.factorial_succ]; push_cast
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hm1, hmf]
    have hmul :
        (1 - t) *
            (∑ n ∈ Finset.Icc 1 (M + 1),
              (Nat.stirlingFirst n (k + 1) : ℝ) * t ^ (n - 1) / ((n - 1).factorial : ℝ)) =
          (∑ m ∈ Finset.range (M + 1),
            (Nat.stirlingFirst m k : ℝ) * t ^ m / (m.factorial : ℝ)) -
            (Nat.stirlingFirst (M + 1) (k + 1) : ℝ) * t ^ (M + 1) / (M.factorial : ℝ) := by
      rw [hshift, sub_mul, one_mul, Finset.mul_sum]
      have ht_sum :
          (∑ m ∈ Finset.range (M + 1),
              t * ((Nat.stirlingFirst (m + 1) (k + 1) : ℝ) * t ^ m / (m.factorial : ℝ))) =
            (∑ m ∈ Finset.range M,
              (Nat.stirlingFirst (m + 1) (k + 1) : ℝ) * t ^ (m + 1) / (m.factorial : ℝ)) +
              (Nat.stirlingFirst (M + 1) (k + 1) : ℝ) * t ^ (M + 1) / (M.factorial : ℝ) := by
        rw [Finset.sum_range_succ]
        congr 1
        · exact Finset.sum_congr rfl fun m _ ↦ by rw [pow_succ]; ring
        · rw [pow_succ]; ring
      rw [ht_sum, hrec]; ring
    have hdiv := congrArg (· / (1 - t)) hmul
    rw [mul_div_cancel_left₀ _ h1t_ne] at hdiv
    rw [hdiv]
    field_simp [h1t_ne]
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦
        (∑ m ∈ Finset.range (M + 1),
          (Nat.stirlingFirst m k : ℝ) * t ^ m / (m.factorial : ℝ)) / (1 - t))
      MeasureTheory.volume 0 x := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div ?_ (continuousOn_const.sub continuousOn_id) h1t
    exact (continuous_finsetSum _ fun m _ ↦
      (continuous_const.mul (continuous_pow m)).div_const _).continuousOn
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (M + 1) / (1 - t)) MeasureTheory.volume 0 x :=
    ContinuousOn.intervalIntegrable
      ((continuous_pow (M + 1)).continuousOn.div (continuousOn_const.sub continuousOn_id) h1t)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub (hint2.const_mul _))
  have h0val :
      (∑ n ∈ Finset.Icc 1 (M + 1),
        (Nat.stirlingFirst n (k + 1) : ℝ) * (0 : ℝ) ^ n / (n.factorial : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    simp [zero_pow hn0]
  rw [h0val, sub_zero] at hftc
  rw [← hftc, intervalIntegral.integral_sub hint1 (hint2.const_mul _),
    intervalIntegral.integral_const_mul]

private lemma stirlingFirst_div_factorial_le_pow_log (k n : ℕ) (hn : 1 ≤ n) :
    (Nat.stirlingFirst n (k + 1) : ℝ) / (n.factorial : ℝ) ≤
      (1 + Real.log (n : ℝ)) ^ k / (n : ℝ) := by
  have hstr := stirlingFirst_eq_factorial_mul_mhs_replicate_one hn (Nat.succ_pos k)
  rw [Nat.succ_sub_one] at hstr
  have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpred_pos : (0 : ℝ) < ((n - 1).factorial : ℝ) := by positivity
  have hdiv : (Nat.stirlingFirst n (k + 1) : ℝ) / (n.factorial : ℝ) =
      mhs (n - 1) (List.replicate k 1) / (n : ℝ) := by
    rw [hstr, hfac]; field_simp [hn_pos.ne', hpred_pos.ne']
  rw [hdiv, mhs_replicate_one_eq_multipleHarmonicUnit]
  gcongr
  have hle1 := MultipleZeta.multipleHarmonicUnit_le_genHarmonic_pow (n - 1) k
  have hle2 : Harmonic.genHarmonic (n - 1) 1 ≤ Harmonic.genHarmonic n 1 :=
    Harmonic.genHarmonic_mono_left (Nat.sub_le n 1) 1
  have hle3 : Harmonic.genHarmonic n 1 ≤ 1 + Real.log (n : ℝ) :=
    Harmonic.genHarmonic_one_le_one_add_log hn
  have hnn : 0 ≤ Harmonic.genHarmonic (n - 1) 1 := Harmonic.genHarmonic_nonneg _ _
  exact hle1.trans (pow_le_pow_left₀ hnn (hle2.trans hle3) k)

private lemma tendsto_stirlingFirst_div_factorial_zero (k : ℕ) :
    Filter.Tendsto
      (fun N : ℕ ↦ (Nat.stirlingFirst N (k + 1) : ℝ) / (N.factorial : ℝ))
      Filter.atTop (𝓝 0) := by
  have hlog : Filter.Tendsto (fun x : ℝ ↦ (1 + Real.log x) ^ k / x) Filter.atTop (𝓝 0) := by
    have hpow : ∀ j : ℕ, Filter.Tendsto (fun x : ℝ ↦ Real.log x ^ j / x) Filter.atTop (𝓝 0) :=
      fun j ↦ by simpa using Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 j one_ne_zero
    have hsum : Filter.Tendsto
        (fun x : ℝ ↦ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (Real.log x ^ j / x))
        Filter.atTop (𝓝 (∑ _j ∈ Finset.range (k + 1), (0 : ℝ))) :=
      tendsto_finsetSum _ fun j _ ↦ by
        simpa only [mul_zero] using (tendsto_const_nhds (x := (k.choose j : ℝ))).mul (hpow j)
    rw [Finset.sum_const_zero] at hsum
    refine hsum.congr' (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [add_comm 1 (Real.log x), add_pow, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [one_pow, mul_one]; ring
  refine squeeze_zero_norm' ?_ (hlog.comp tendsto_natCast_atTop_atTop)
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  rw [Real.norm_of_nonneg (by positivity)]
  exact stirlingFirst_div_factorial_le_pow_log k N hN

private lemma abs_integral_pow_div_one_sub_le (M : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 0) :
    |∫ t in (0 : ℝ)..x, t ^ (M + 1) / (1 - t)| ≤ 1 / ((M + 2 : ℕ) : ℝ) := by
  have h1t : ∀ t ∈ Set.uIcc x (0 : ℝ), 1 - t ≠ 0 := by
    intro t ht
    rw [Set.uIcc_of_le hx.2] at ht
    linarith [ht.2]
  have hint_abs : IntervalIntegrable
      (fun t : ℝ ↦ |t ^ (M + 1) / (1 - t)|) MeasureTheory.volume x 0 :=
    ContinuousOn.intervalIntegrable
      (((continuous_pow (M + 1)).continuousOn.div (continuousOn_const.sub continuousOn_id) h1t).abs)
  have hint_neg : IntervalIntegrable
      (fun t : ℝ ↦ (-t) ^ (M + 1)) MeasureTheory.volume x 0 :=
    ContinuousOn.intervalIntegrable ((continuousOn_id.neg).pow (M + 1))
  have hmono :
      (∫ t in x..(0 : ℝ), |t ^ (M + 1) / (1 - t)|) ≤ ∫ t in x..(0 : ℝ), (-t) ^ (M + 1) := by
    refine intervalIntegral.integral_mono_on hx.2 hint_abs hint_neg fun t ht ↦ ?_
    have h1t_ge : (1 : ℝ) ≤ 1 - t := by linarith [ht.2]
    have h1t_pos : (0 : ℝ) < 1 - t := by linarith
    have hnt_nn : (0 : ℝ) ≤ -t := by linarith [ht.2]
    rw [abs_div, abs_of_pos h1t_pos, abs_pow, abs_of_nonpos ht.2]
    exact (div_le_div_of_nonneg_left (pow_nonneg hnt_nn _) zero_lt_one h1t_ge).trans_eq (div_one _)
  have hval : (∫ t in x..(0 : ℝ), (-t) ^ (M + 1)) = (-x) ^ (M + 2) / ((M + 2 : ℕ) : ℝ) := by
    have hderiv : ∀ t ∈ Set.uIcc x (0 : ℝ),
        HasDerivAt (fun s : ℝ ↦ -((-s) ^ (M + 2) / ((M + 2 : ℕ) : ℝ))) ((-t) ^ (M + 1)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ (-s) ^ (M + 2))
          (((M + 2 : ℕ) : ℝ) * (-t) ^ (M + 1) * (-1)) t := by
        simpa [Nat.add_sub_cancel] using ((hasDerivAt_id t).neg).fun_pow (M + 2)
      refine ((h1.div_const ((M + 2 : ℕ) : ℝ)).neg).congr_deriv ?_
      have hM2 : ((M + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hM2]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_neg]
    simp [zero_pow (Nat.succ_ne_zero (M + 1))]
  have hpow_le : (-x) ^ (M + 2) ≤ 1 := pow_le_one₀ (by linarith [hx.2]) (by linarith [hx.1])
  rw [intervalIntegral.integral_symm, abs_neg]
  calc
    |∫ t in x..(0 : ℝ), t ^ (M + 1) / (1 - t)|
        ≤ ∫ t in x..(0 : ℝ), |t ^ (M + 1) / (1 - t)| :=
          intervalIntegral.abs_integral_le_integral_abs hx.2
    _ ≤ ∫ t in x..(0 : ℝ), (-t) ^ (M + 1) := hmono
    _ = (-x) ^ (M + 2) / ((M + 2 : ℕ) : ℝ) := hval
    _ ≤ 1 / ((M + 2 : ℕ) : ℝ) := by gcongr

private lemma stirlingFirst_partialSum_uniform_on_Icc (k : ℕ) :
    ∃ C : ℕ → ℝ, Filter.Tendsto C Filter.atTop (𝓝 0) ∧
      ∀ N : ℕ, ∀ x ∈ Set.Icc (-1 : ℝ) 0,
        |(∑ n ∈ Finset.range (N + 1),
            (-1 : ℝ) ^ k * (k.factorial : ℝ) *
              ((Nat.stirlingFirst n k : ℝ) * x ^ n / (n.factorial : ℝ))) -
          Real.log (1 - x) ^ k| ≤ C N := by
  induction k with
  | zero =>
    refine ⟨fun _ ↦ 0, tendsto_const_nhds, fun N x _ ↦ ?_⟩
    rw [Finset.sum_range_succ']
    have hzero :
        (∑ i ∈ Finset.range N,
          (-1 : ℝ) ^ 0 * ((0 : ℕ).factorial : ℝ) *
            ((Nat.stirlingFirst (i + 1) 0 : ℝ) * x ^ (i + 1) / ((i + 1).factorial : ℝ))) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp
    rw [hzero, zero_add]
    simp
  | succ k ih =>
    rcases ih with ⟨C, hC0, hCbound⟩
    let C' : ℕ → ℝ
      | 0 => Real.log 2 ^ (k + 1)
      | M + 1 => ((k + 1 : ℕ) : ℝ) * C M +
          ((k + 1).factorial : ℝ) *
            ((Nat.stirlingFirst (M + 1) (k + 1) : ℝ) / ((M + 1).factorial : ℝ))
    refine ⟨C', ?_, ?_⟩
    · rw [← Filter.tendsto_add_atTop_iff_nat 1]
      have hstep_tend :
          Filter.Tendsto
            (fun M : ℕ ↦ (Nat.stirlingFirst (M + 1) (k + 1) : ℝ) / ((M + 1).factorial : ℝ))
            Filter.atTop (𝓝 0) :=
        (tendsto_stirlingFirst_div_factorial_zero k).comp (Filter.tendsto_add_atTop_nat 1)
      simpa only [C', mul_zero, add_zero] using
        (tendsto_const_nhds (x := ((k + 1 : ℕ) : ℝ)).mul hC0).add
          (tendsto_const_nhds (x := ((k + 1).factorial : ℝ)).mul hstep_tend)
    · intro N x hx
      cases N with
      | zero =>
        change |∑ n ∈ Finset.range 1,
            (-1 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) *
              ((Nat.stirlingFirst n (k + 1) : ℝ) * x ^ n / (n.factorial : ℝ)) -
            Real.log (1 - x) ^ (k + 1)| ≤ Real.log 2 ^ (k + 1)
        simp only [Finset.sum_range_one, Nat.stirlingFirst_zero_succ, Nat.cast_zero, zero_mul,
          zero_div, mul_zero, zero_sub, abs_neg]
        have h1x_ge : (1 : ℝ) ≤ 1 - x := by linarith [hx.2]
        have h1x_le : 1 - x ≤ 2 := by linarith [hx.1]
        have hlog_nn : 0 ≤ Real.log (1 - x) := Real.log_nonneg h1x_ge
        have hlog_le : Real.log (1 - x) ≤ Real.log 2 := Real.log_le_log (by linarith) h1x_le
        rw [abs_of_nonneg (pow_nonneg hlog_nn _)]
        exact pow_le_pow_left₀ hlog_nn hlog_le (k + 1)
      | succ M =>
        have h1t : ∀ t ∈ Set.uIcc (0 : ℝ) x, 1 - t ≠ 0 := by
          intro t ht
          rw [Set.uIcc_of_ge hx.2] at ht
          linarith [ht.2]
        have hlog_ftc :
            Real.log (1 - x) ^ (k + 1) =
              -((k + 1 : ℕ) : ℝ) * ∫ t in (0 : ℝ)..x, Real.log (1 - t) ^ k / (1 - t) := by
          have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
              HasDerivAt (fun s : ℝ ↦ Real.log (1 - s) ^ (k + 1))
                (-((k + 1 : ℕ) : ℝ) * (Real.log (1 - t) ^ k / (1 - t))) t := by
            intro t ht
            have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-1 / (1 - t)) t := by
              simpa [div_eq_mul_inv] using ((hasDerivAt_id t).const_sub (1 : ℝ)).log (h1t t ht)
            refine (h1.fun_pow (k + 1)).congr_deriv ?_
            simp only [Nat.add_sub_cancel]; ring
          have hint : IntervalIntegrable
              (fun t : ℝ ↦ -((k + 1 : ℕ) : ℝ) * (Real.log (1 - t) ^ k / (1 - t)))
              MeasureTheory.volume 0 x :=
            ContinuousOn.intervalIntegrable (continuousOn_const.mul
              ((((continuousOn_const.sub continuousOn_id).log h1t).pow k).div
                (continuousOn_const.sub continuousOn_id) h1t))
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
          rw [sub_zero, Real.log_one, zero_pow (Nat.succ_ne_zero k), sub_zero] at hftc
          rw [← hftc, intervalIntegral.integral_const_mul]
        have hsum_Icc :
            (∑ n ∈ Finset.range (M + 2),
                (-1 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) *
                  ((Nat.stirlingFirst n (k + 1) : ℝ) * x ^ n / (n.factorial : ℝ))) =
              (-1 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) *
                ∑ n ∈ Finset.Icc 1 (M + 1),
                  (Nat.stirlingFirst n (k + 1) : ℝ) * x ^ n / (n.factorial : ℝ) := by
          rw [Finset.sum_range_succ', Nat.stirlingFirst_zero_succ]
          simp only [Nat.cast_zero, zero_mul, zero_div, mul_zero, add_zero]
          rw [sum_Icc_one_eq_sum_range (M + 1)
            (fun n ↦ (Nat.stirlingFirst n (k + 1) : ℝ) * x ^ n / (n.factorial : ℝ)),
            Finset.mul_sum]
        have hstep := stirlingFirst_div_factorial_integral_step k M x hx
        have hmain_int :
            (-1 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) *
                (∫ t in (0 : ℝ)..x,
                  (∑ m ∈ Finset.range (M + 1),
                    (Nat.stirlingFirst m k : ℝ) * t ^ m / (m.factorial : ℝ)) / (1 - t)) =
              -((k + 1 : ℕ) : ℝ) *
                ∫ t in (0 : ℝ)..x,
                  (∑ m ∈ Finset.range (M + 1),
                    (-1 : ℝ) ^ k * (k.factorial : ℝ) *
                      ((Nat.stirlingFirst m k : ℝ) * t ^ m / (m.factorial : ℝ))) / (1 - t) := by
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          rw [← Finset.mul_sum, Nat.factorial_succ, pow_succ]; push_cast; ring
        have hint_sum : IntervalIntegrable
            (fun t : ℝ ↦
              (∑ m ∈ Finset.range (M + 1),
                (-1 : ℝ) ^ k * (k.factorial : ℝ) *
                  ((Nat.stirlingFirst m k : ℝ) * t ^ m / (m.factorial : ℝ))) / (1 - t))
            MeasureTheory.volume 0 x := by
          refine ContinuousOn.intervalIntegrable ?_
          refine ContinuousOn.div ?_ (continuousOn_const.sub continuousOn_id) h1t
          exact (continuous_finsetSum _ fun m _ ↦
            continuous_const.mul
              ((continuous_const.mul (continuous_pow m)).div_const _)).continuousOn
        have hint_log : IntervalIntegrable
            (fun t : ℝ ↦ Real.log (1 - t) ^ k / (1 - t)) MeasureTheory.volume 0 x :=
          ContinuousOn.intervalIntegrable
            ((((continuousOn_const.sub continuousOn_id).log h1t).pow k).div
              (continuousOn_const.sub continuousOn_id) h1t)
        have hdiff_eq :
            (∑ n ∈ Finset.range (M + 2),
                (-1 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) *
                  ((Nat.stirlingFirst n (k + 1) : ℝ) * x ^ n / (n.factorial : ℝ))) -
              Real.log (1 - x) ^ (k + 1) =
              -((k + 1 : ℕ) : ℝ) *
                  (∫ t in (0 : ℝ)..x,
                    ((∑ m ∈ Finset.range (M + 1),
                      (-1 : ℝ) ^ k * (k.factorial : ℝ) *
                        ((Nat.stirlingFirst m k : ℝ) * t ^ m / (m.factorial : ℝ))) -
                      Real.log (1 - t) ^ k) / (1 - t)) -
                (-1 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) *
                  ((Nat.stirlingFirst (M + 1) (k + 1) : ℝ) / (M.factorial : ℝ)) *
                    ∫ t in (0 : ℝ)..x, t ^ (M + 1) / (1 - t) := by
          rw [hsum_Icc, hstep, mul_sub, hmain_int, hlog_ftc]
          have hsub_int :
              (∫ t in (0 : ℝ)..x,
                  (∑ m ∈ Finset.range (M + 1),
                    (-1 : ℝ) ^ k * (k.factorial : ℝ) *
                      ((Nat.stirlingFirst m k : ℝ) * t ^ m / (m.factorial : ℝ))) / (1 - t)) -
                (∫ t in (0 : ℝ)..x, Real.log (1 - t) ^ k / (1 - t)) =
                ∫ t in (0 : ℝ)..x,
                  ((∑ m ∈ Finset.range (M + 1),
                    (-1 : ℝ) ^ k * (k.factorial : ℝ) *
                      ((Nat.stirlingFirst m k : ℝ) * t ^ m / (m.factorial : ℝ))) -
                    Real.log (1 - t) ^ k) / (1 - t) := by
            rw [← intervalIntegral.integral_sub hint_sum hint_log]
            exact intervalIntegral.integral_congr fun t _ ↦ by ring
          linear_combination -((k + 1 : ℕ) : ℝ) * hsub_int
        have hterm1 :
            |-((k + 1 : ℕ) : ℝ) *
                (∫ t in (0 : ℝ)..x,
                  ((∑ m ∈ Finset.range (M + 1),
                    (-1 : ℝ) ^ k * (k.factorial : ℝ) *
                      ((Nat.stirlingFirst m k : ℝ) * t ^ m / (m.factorial : ℝ))) -
                    Real.log (1 - t) ^ k) / (1 - t))| ≤ ((k + 1 : ℕ) : ℝ) * C M := by
          rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))]
          gcongr
          have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) x,
              ‖((∑ m ∈ Finset.range (M + 1),
                  (-1 : ℝ) ^ k * (k.factorial : ℝ) *
                    ((Nat.stirlingFirst m k : ℝ) * t ^ m / (m.factorial : ℝ))) -
                  Real.log (1 - t) ^ k) / (1 - t)‖ ≤ C M := by
            intro t ht
            rw [Set.uIoc_of_ge hx.2] at ht
            have htIcc : t ∈ Set.Icc (-1 : ℝ) 0 := ⟨le_trans hx.1 ht.1.le, ht.2⟩
            have h1t_ge : (1 : ℝ) ≤ 1 - t := by linarith [ht.2]
            have h1t_pos : (0 : ℝ) < 1 - t := by linarith
            rw [Real.norm_eq_abs, abs_div, abs_of_pos h1t_pos]
            calc
              _ ≤ |(∑ m ∈ Finset.range (M + 1),
                    (-1 : ℝ) ^ k * (k.factorial : ℝ) *
                      ((Nat.stirlingFirst m k : ℝ) * t ^ m / (m.factorial : ℝ))) -
                    Real.log (1 - t) ^ k| / 1 :=
                  div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one h1t_ge
              _ = _ := div_one _
              _ ≤ C M := hCbound M t htIcc
          have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
          rw [Real.norm_eq_abs] at hle
          have hdist : |x - 0| ≤ 1 := by rw [sub_zero, abs_of_nonpos hx.2]; linarith [hx.1]
          have hCM_nn : 0 ≤ C M := le_trans (abs_nonneg _) (hCbound M x hx)
          exact hle.trans ((mul_le_mul_of_nonneg_left hdist hCM_nn).trans_eq (mul_one _))
        have hterm2 :
            |(-1 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) *
                ((Nat.stirlingFirst (M + 1) (k + 1) : ℝ) / (M.factorial : ℝ)) *
                  ∫ t in (0 : ℝ)..x, t ^ (M + 1) / (1 - t)| ≤
              ((k + 1).factorial : ℝ) *
                ((Nat.stirlingFirst (M + 1) (k + 1) : ℝ) / ((M + 1).factorial : ℝ)) := by
          rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k + 1).factorial : ℝ)),
            abs_of_nonneg (by positivity :
              (0 : ℝ) ≤ (Nat.stirlingFirst (M + 1) (k + 1) : ℝ) / (M.factorial : ℝ))]
          have hrem := abs_integral_pow_div_one_sub_le M hx
          have hfrac :
              ((Nat.stirlingFirst (M + 1) (k + 1) : ℝ) / (M.factorial : ℝ)) *
                  (1 / ((M + 2 : ℕ) : ℝ)) ≤
                (Nat.stirlingFirst (M + 1) (k + 1) : ℝ) / ((M + 1).factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul, mul_one_div, div_div, mul_comm ((M + 1 : ℕ) : ℝ)]
            have hMle : ((M + 1 : ℕ) : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by
              exact_mod_cast Nat.le_succ (M + 1)
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left hMle (by positivity))
          calc
            ((k + 1).factorial : ℝ) *
                ((Nat.stirlingFirst (M + 1) (k + 1) : ℝ) / (M.factorial : ℝ)) *
                  |∫ t in (0 : ℝ)..x, t ^ (M + 1) / (1 - t)|
                ≤ ((k + 1).factorial : ℝ) *
                    ((Nat.stirlingFirst (M + 1) (k + 1) : ℝ) / (M.factorial : ℝ)) *
                      (1 / ((M + 2 : ℕ) : ℝ)) := by gcongr
            _ = ((k + 1).factorial : ℝ) *
                  (((Nat.stirlingFirst (M + 1) (k + 1) : ℝ) / (M.factorial : ℝ)) *
                    (1 / ((M + 2 : ℕ) : ℝ))) := by ring
            _ ≤ ((k + 1).factorial : ℝ) *
                  ((Nat.stirlingFirst (M + 1) (k + 1) : ℝ) / ((M + 1).factorial : ℝ)) := by gcongr
        rw [hdiff_eq]
        exact (abs_sub _ _).trans (add_le_add hterm1 hterm2)

/-- Ordered partial-sum convergence of the Stirling logarithmic-power generating series on the
full left-closed interval $x \in [-1, 1)$ for $k \ge 1$:
$\lim_{N \to \infty} (-1)^k k! \sum_{n = 1}^N s(n, k) \frac{x^n}{n!} = \log^k(1 - x)$. -/
theorem tendsto_sum_stirlingFirst_log_pow {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Ico (-1 : ℝ) 1) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k * (k.factorial : ℝ) *
        ((Nat.stirlingFirst n k : ℝ) * x ^ n / (n.factorial : ℝ)))
      Filter.atTop (𝓝 (Real.log (1 - x) ^ k)) := by
  by_cases hx0 : x ≤ 0
  · obtain ⟨C, hC0, hCbound⟩ := stirlingFirst_partialSum_uniform_on_Icc k
    have hEq : ∀ N : ℕ,
        (∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k * (k.factorial : ℝ) *
            ((Nat.stirlingFirst n k : ℝ) * x ^ n / (n.factorial : ℝ))) =
          ∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * (k.factorial : ℝ) *
            ((Nat.stirlingFirst n k : ℝ) * x ^ n / (n.factorial : ℝ)) := by
      intro N
      rw [Finset.sum_range_succ', Nat.stirlingFirst_eq_zero_of_lt hk]
      simp only [Nat.cast_zero, zero_mul, zero_div, mul_zero, add_zero]
      exact sum_Icc_one_eq_sum_range N
        (fun n ↦ (-1 : ℝ) ^ k * (k.factorial : ℝ) *
          ((Nat.stirlingFirst n k : ℝ) * x ^ n / (n.factorial : ℝ)))
    simp_rw [hEq]
    rw [← tendsto_sub_nhds_zero_iff]
    exact squeeze_zero_norm (fun N ↦ by simpa [Real.norm_eq_abs] using hCbound N x ⟨hx.1, hx0⟩) hC0
  · have hlt : |x| < 1 := abs_lt.mpr ⟨by linarith, hx.2⟩
    have ht := (hasSum_stirlingFirst_log_pow hk hlt).tendsto_sum_nat
    refine ht.congr fun N ↦ ?_
    exact (sum_Icc_one_eq_sum_range N
      (fun n ↦ (-1 : ℝ) ^ k * (k.factorial : ℝ) *
        ((Nat.stirlingFirst n k : ℝ) * x ^ n / (n.factorial : ℝ)))).symm

/-- Ordered partial-sum convergence of the $n = 0$-inclusive Stirling logarithmic-power generating
series for all $k \in \mathbb{N}$ on the full left-closed interval $x \in [-1, 1)$:
$\lim_{N \to \infty} (-1)^k k! \sum_{n = 0}^N s(n, k) \frac{x^n}{n!} = \log^k(1 - x)$. -/
theorem tendsto_sum_stirlingFirst_log_pow_from_zero (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ico (-1 : ℝ) 1) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * (k.factorial : ℝ) *
        ((Nat.stirlingFirst n k : ℝ) * x ^ n / (n.factorial : ℝ)))
      Filter.atTop (𝓝 (Real.log (1 - x) ^ k)) := by
  cases k with
  | zero =>
    have hconst : ∀ N : ℕ,
        (∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ 0 * ((0 : ℕ).factorial : ℝ) *
            ((Nat.stirlingFirst n 0 : ℝ) * x ^ n / (n.factorial : ℝ))) = 1 := by
      intro N
      rw [Finset.sum_range_succ']
      have hzero :
          (∑ i ∈ Finset.range N, (-1 : ℝ) ^ 0 * ((0 : ℕ).factorial : ℝ) *
              ((Nat.stirlingFirst (i + 1) 0 : ℝ) * x ^ (i + 1) / ((i + 1).factorial : ℝ))) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp
      rw [hzero, zero_add]; simp
    simp_rw [hconst, pow_zero]
    exact tendsto_const_nhds
  | succ k =>
    refine (tendsto_sum_stirlingFirst_log_pow (Nat.succ_pos k) hx).congr fun N ↦ ?_
    rw [Finset.sum_range_succ']
    simp only [Nat.stirlingFirst_zero_succ, Nat.cast_zero, zero_mul, zero_div, mul_zero, add_zero]
    exact sum_Icc_one_eq_sum_range N
      (fun n ↦ (-1 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) *
        ((Nat.stirlingFirst n (k + 1) : ℝ) * x ^ n / (n.factorial : ℝ)))

end StirlingLogSeries

end Papers.arxiv_2403_04107

end
