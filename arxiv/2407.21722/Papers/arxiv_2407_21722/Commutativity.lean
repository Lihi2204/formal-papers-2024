module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Abel, Ana Maria Acu, Margareta
   Heilmann, Ioan Rasa, "Commutativity and spectral properties for a general class of
   Szasz-Mirakjan-Durrmeyer operators", arXiv:2407.21722, https://arxiv.org/abs/2407.21722.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21722.GrowthMapping

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Composition, Commutativity, and Iterates of $S_{n,j}$

Composition law $S_{m,j}(S_{n,j} f) = S_{mn/(m+n), j} f$ ($j \in \mathbb{Z}$), commutativity
($n, m > 2A$), iterate identity $S_{m,j}^l f = S_{m/l, j} f$, and iterative linear
combination identity for $I - (I - S_{n,j})^{m+1}$.

## Main declarations

* `Papers.arxiv_2407_21722.abs_szaszMirakjanDurrmeyer_comp_le_iterated`,
  `Papers.arxiv_2407_21722.abs_szaszMirakjanDurrmeyer_comp_le`, `comp_bound_counterexample`
* `Papers.arxiv_2407_21722.szaszMirakjanDurrmeyer_comp`, `szaszMirakjanDurrmeyer_comp_eq`
* `Papers.arxiv_2407_21722.szaszMirakjanDurrmeyer_comm`, `szaszMirakjanDurrmeyer_iterate`
* `Papers.arxiv_2407_21722.szaszMirakjanDurrmeyer_iterated_combo`

## Source correspondence

* `main.tex` Section 2 (L177–401).

## Formalization Notes

* Section 2 displayed two-step bound (`L177–186`): omits the growth constant $K > 0$ from
  $|f(t)| \le K e^{At}$ and writes $A$ instead of $B = \frac{An}{n-A}$ in the exponent
  (disproved under all standing hypotheses at $K = 1$ in `comp_bound_counterexample`; repaired
  in `abs_szaszMirakjanDurrmeyer_comp_le` and `abs_szaszMirakjanDurrmeyer_comp_le_iterated`).
-/

public section

open Filter Function MeasureTheory Set Topology

namespace Papers.arxiv_2407_21722

/-! ### 1. Power-Series Kernel and Boundary Identities -/

section KernelCombinatorics

private lemma integrable_tsum_of_summable_integral_norm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℕ → α → ℝ} (hcont : AEStronglyMeasurable (fun a ↦ ∑' k, F k a) μ)
    (hF_int : ∀ k : ℕ, Integrable (F k) μ) (hF_sum : Summable fun k : ℕ ↦ ∫ a, ‖F k a‖ ∂μ) :
    Integrable (fun a ↦ ∑' k : ℕ, F k a) μ := by
  let c : ℕ → NNReal := fun k ↦ ⟨∫ a, ‖F k a‖ ∂μ, integral_nonneg fun _ ↦ norm_nonneg _⟩
  refine ⟨hcont, ((lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm).trans_eq (by
    rw [lintegral_tsum fun k ↦ (hF_int k).aestronglyMeasurable.eNorm]
    exact tsum_congr fun k ↦ (ofReal_integral_norm_eq_lintegral_eNorm
      (hF_int k)).symm.trans (ENNReal.ofReal_eq_coe_nnreal (c k).2))).trans_lt
    (ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hF_sum)).lt_top⟩

private lemma fac_ne_zero (n : ℕ) : (n.factorial : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr n.factorial_ne_zero

private lemma choose_eq_fac_div_real {a b : ℕ} (hab : b ≤ a) :
    (a.choose b : ℝ) = (a.factorial : ℝ) / ((b.factorial : ℝ) * ((a - b).factorial : ℝ)) := by
  rw [eq_div_iff (mul_ne_zero (fac_ne_zero b) (fac_ne_zero (a - b))), ← mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hab

private lemma hasSum_pow_div_factorial_real (z : ℝ) :
    HasSum (fun k : ℕ ↦ z ^ k / (k.factorial : ℝ)) (Real.exp z) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (Real.summable_pow_div_factorial z).hasSum

private lemma summable_norm_pow_div_factorial_real (z : ℝ) :
    Summable fun k : ℕ ↦ ‖z ^ k / (k.factorial : ℝ)‖ :=
  (Real.summable_pow_div_factorial |z|).congr fun k ↦ by simp [Real.norm_eq_abs]

private lemma integral_szaszBasis_mul_le {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (r l : ℕ) :
    ∫ t in Ici (0 : ℝ), szaszBasis m r t * szaszBasis n l t ≤ 1 / m :=
  (integral_mono_ae (integrableOn_szaszBasis_mul hm hn r l) (integrableOn_szaszBasis hm r)
    (ae_restrict_of_forall_mem measurableSet_Ici fun _ ht ↦ mul_le_of_le_one_right
      (szaszBasis_nonneg hm.le ht r) (szaszBasis_le_one hn.le ht l))).trans_eq
    (integral_szaszBasis_Ici hm r)

private lemma shifted_factorial_series (k p : ℕ) (z : ℝ) :
    HasSum (fun l : ℕ ↦ ((l + k + p).factorial : ℝ) /
        (((l + p).factorial : ℝ) * (l.factorial : ℝ)) * z ^ l)
      (Real.exp z * ∑ ν ∈ Finset.range (k + 1),
        (k.choose ν : ℝ) * ((k + p).factorial : ℝ) / ((ν + p).factorial : ℝ) * z ^ ν) := by
  let f : ℕ → ℝ :=
    fun ν ↦ (k.choose ν : ℝ) * ((k + p).factorial : ℝ) / ((ν + p).factorial : ℝ) * z ^ ν
  let g : ℕ → ℝ := fun r ↦ z ^ r / (r.factorial : ℝ)
  have hf0 : ∀ ν ∉ Finset.range (k + 1), f ν = 0 := fun ν hν ↦ by
    simp [f, Nat.choose_eq_zero_of_lt (by simpa [Finset.mem_range, not_lt] using hν)]
  have hf_norm : Summable fun ν ↦ ‖f ν‖ :=
    summable_of_ne_finset_zero (s := Finset.range (k + 1)) fun ν hν ↦ by simp [hf0 ν hν]
  have hg_norm : Summable fun r ↦ ‖g r‖ := summable_norm_pow_div_factorial_real z
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hg_norm
  have hterm (l : ℕ) : (∑ ab ∈ Finset.antidiagonal l, f ab.1 * g ab.2) =
      ((l + k + p).factorial : ℝ) / (((l + p).factorial : ℝ) * (l.factorial : ℝ)) * z ^ l := by
    have hc : ∀ ab ∈ Finset.antidiagonal l, f ab.1 * g ab.2 = (((k + p).factorial : ℝ) /
        ((l + p).factorial : ℝ) * z ^ l) * ((k.choose ab.1 : ℝ) * ((l + p).choose ab.2 : ℝ)) :=
      fun ab hab ↦ by
        have hs : ab.1 + ab.2 = l := Finset.mem_antidiagonal.mp hab
        dsimp [f, g]; rw [choose_eq_fac_div_real (show ab.2 ≤ l + p by omega),
          show l + p - ab.2 = ab.1 + p by omega, mul_div_assoc', mul_assoc _ (z ^ ab.1),
          ← pow_add, hs]
        field_simp [fac_ne_zero (l + p), fac_ne_zero ab.2, fac_ne_zero (ab.1 + p)]
    rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, show ∑ ab ∈ Finset.antidiagonal l,
        (k.choose ab.1 : ℝ) * ((l + p).choose ab.2 : ℝ) = ((k + (l + p)).choose l : ℝ) from by
          exact_mod_cast (Nat.add_choose_eq k (l + p) l).symm,
      show k + (l + p) = l + k + p by omega, choose_eq_fac_div_real (show l ≤ l + k + p by omega),
      show l + k + p - l = k + p by omega]
    field_simp [fac_ne_zero (k + p), fac_ne_zero (l + p), fac_ne_zero l]
  have hs := summable_sum_mul_antidiagonal_of_summable_norm' hf_norm hf_norm.of_norm
    hg_norm hg_norm.of_norm
  simp_rw [hterm] at hs hprod; rw [tsum_eq_sum hf0, (hasSum_pow_div_factorial_real z).tsum_eq,
    mul_comm _ (Real.exp z)] at hprod; exact hprod ▸ hs.hasSum

private lemma kernel_sum_plus {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (p : ℕ) (x y : ℝ) :
    m * n * ∑' k : ℕ, ∑' l : ℕ, szaszBasis m (p + k) x * szaszBasis n l y *
        (∫ t in Ici (0 : ℝ), szaszBasis m k t * szaszBasis n (p + l) t) =
      (m * n / (m + n)) * ∑' ν : ℕ,
        szaszBasis (m * n / (m + n)) (p + ν) x * szaszBasis (m * n / (m + n)) ν y := by
  have hmn0 : m + n ≠ 0 := (add_pos hm hn).ne'
  let M := m * n / (m + n); let w := m ^ 2 * x / (m + n); let z := n ^ 2 * y / (m + n)
  let C₁ := m * n ^ (p + 1) / (m + n) * Real.exp (-(m * x)) * Real.exp (-(n * y)) *
    (m * x / (m + n)) ^ p
  have hinner (k : ℕ) : (∑' l : ℕ, m * n * (szaszBasis m (p + k) x * szaszBasis n l y *
        ∫ t in Ici (0 : ℝ), szaszBasis m k t * szaszBasis n (p + l) t)) =
      C₁ * Real.exp z * ∑ ν ∈ Finset.range (k + 1), ((w * z) ^ ν /
        ((ν.factorial : ℝ) * ((ν + p).factorial : ℝ))) *
          (w ^ (k - ν) / ((k - ν).factorial : ℝ)) := by
    have hterm_l (l : ℕ) : m * n * (szaszBasis m (p + k) x * szaszBasis n l y *
          ∫ t in Ici (0 : ℝ), szaszBasis m k t * szaszBasis n (p + l) t) =
        (C₁ * (w ^ k / ((k.factorial : ℝ) * ((k + p).factorial : ℝ)))) * (((l + k + p).factorial :
          ℝ) / (((l + p).factorial : ℝ) * (l.factorial : ℝ)) * z ^ l) := by
      rw [integral_szaszBasis_mul_Ici hm hn k (p + l),
        choose_eq_fac_div_real (show p + l ≤ k + (p + l) by omega),
        show k + (p + l) - (p + l) = k by omega, show k + (p + l) = l + k + p by omega,
        show p + l = l + p by omega, szaszBasis_apply, szaszBasis_apply,
        show (p + k).factorial = (k + p).factorial by rw [add_comm],
        show l + k + p + 1 = k + p + l + 1 by omega]
      dsimp [C₁, w, z]; simp only [div_pow, mul_pow, pow_add, pow_one]
      field_simp [hm.ne', hn.ne', hmn0, fac_ne_zero k, fac_ne_zero l, fac_ne_zero (k + p),
        fac_ne_zero (l + p)]
      rw [show (m ^ 2) ^ k = (m ^ k) ^ 2 by rw [← pow_mul, ← pow_mul, mul_comm],
        show (n ^ 2) ^ l = (n ^ l) ^ 2 by rw [← pow_mul, ← pow_mul, mul_comm]]; ring
    simp_rw [hterm_l, tsum_mul_left, (shifted_factorial_series k p z).tsum_eq]
    rw [mul_mul_mul_comm]; congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν hν ↦ ?_
    have hle : ν ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hν)
    rw [choose_eq_fac_div_real hle, show w ^ k = w ^ ν * w ^ (k - ν) by
      rw [← pow_add, Nat.add_sub_of_le hle], mul_pow]
    field_simp [fac_ne_zero ν, fac_ne_zero (k - ν), fac_ne_zero k, fac_ne_zero (ν + p),
      fac_ne_zero (k + p)]
  let f : ℕ → ℝ := fun ν ↦ (w * z) ^ ν / ((ν.factorial : ℝ) * ((ν + p).factorial : ℝ))
  have hf_norm : Summable fun ν ↦ ‖f ν‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ν ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_pow,
        abs_of_pos (by positivity : (0 : ℝ) < (ν.factorial : ℝ) * ((ν + p).factorial : ℝ)),
        div_mul_eq_div_div]
      exact div_le_self (div_nonneg (pow_nonneg (abs_nonneg _) _) (by positivity))
        (by exact_mod_cast (ν + p).factorial_pos)) (Real.summable_pow_div_factorial |w * z|)
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_norm
    (summable_norm_pow_div_factorial_real w)
  rw [(hasSum_pow_div_factorial_real w).tsum_eq] at hcauchy
  have hexp : Real.exp (-(m * x)) * Real.exp (-(n * y)) * Real.exp z * Real.exp w =
      Real.exp (-(M * x)) * Real.exp (-(M * y)) := by
    simp only [← Real.exp_add]; congr 1; dsimp [M, w, z]; field_simp [hmn0]; ring
  have hp1 : m * n ^ (p + 1) / (m + n) * (m * x / (m + n)) ^ p = M * (M * x) ^ p := by
    dsimp [M]; simp only [mul_pow, div_pow, pow_succ]; field_simp [hmn0]
  rw [← tsum_mul_left, tsum_congr fun k ↦ tsum_mul_left.symm.trans (hinner k), tsum_mul_left,
    ← hcauchy, show C₁ * Real.exp z * ((∑' ν, f ν) * Real.exp w) = (m * n ^ (p + 1) / (m + n) *
      (m * x / (m + n)) ^ p) * (Real.exp (-(m * x)) * Real.exp (-(n * y)) * Real.exp z *
      Real.exp w) * ∑' ν, f ν from by dsimp [C₁]; ring, hp1, hexp,
    mul_assoc M _ (Real.exp (-(M * x)) * Real.exp (-(M * y))), mul_assoc M _ (∑' ν, f ν)]
  congr 1; rw [← tsum_mul_left]; refine tsum_congr fun ν ↦ ?_
  rw [szaszBasis_apply, szaszBasis_apply]; dsimp [f]
  rw [show w * z = (M * x) * (M * y) by dsimp [M, w, z]; field_simp [hmn0],
    mul_pow (M * x) (M * y) ν, pow_add, add_comm p ν]
  dsimp [M]; field_simp [fac_ne_zero ν, fac_ne_zero (ν + p)]

private lemma gram_pascal_step {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (r l : ℕ) :
    m * (∫ t in Ici (0 : ℝ), szaszBasis m r t * szaszBasis n (l + 1) t) +
      n * (∫ t in Ici (0 : ℝ), szaszBasis m (r + 1) t * szaszBasis n l t) =
      (m + n) * (∫ t in Ici (0 : ℝ), szaszBasis m (r + 1) t * szaszBasis n (l + 1) t) := by
  simp_rw [integral_szaszBasis_mul_Ici hm hn, show r + (l + 1) = r + l + 1 by omega,
    show r + 1 + l = r + l + 1 by omega, show r + 1 + (l + 1) = r + l + 2 by omega,
    Nat.choose_succ_succ (r + l + 1) l]
  push_cast; simp only [pow_add, pow_one]; field_simp [(add_pos hm hn).ne']; ring

private lemma szasz_boundary_comp_unit {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (p : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range p, szaszBasis m k x) + ∑' r : ℕ, szaszBasis m (p + r) x *
        (m * ∑ l ∈ Finset.range p, ∫ t in Ici (0 : ℝ), szaszBasis m r t * szaszBasis n l t) =
      ∑ i ∈ Finset.range p, szaszBasis (m * n / (m + n)) i x := by
  have hmn0 : m + n ≠ 0 := (add_pos hm hn).ne'
  let S : ℕ → ℕ → ℝ := fun q r ↦
    m * ∑ l ∈ Finset.range q, ∫ t in Ici (0 : ℝ), szaszBasis m r t * szaszBasis n l t
  have hS_bound (q r : ℕ) : |S q r| ≤ q := by
    rw [abs_of_nonneg (mul_nonneg hm.le (Finset.sum_nonneg fun l _ ↦
      setIntegral_nonneg measurableSet_Ici fun t ht ↦
        mul_nonneg (szaszBasis_nonneg hm.le ht r) (szaszBasis_nonneg hn.le ht l)))]
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ (1 / m)
      fun l _ ↦ integral_szaszBasis_mul_le hm hn r l) hm.le).trans_eq
      (by simp only [Finset.card_range, nsmul_eq_mul, one_div]; field_simp [hm.ne'])
  have hS_sum (q k : ℕ) : Summable fun r ↦ szaszBasis m (k + r) x * S q r :=
    Summable.of_norm_bounded (((summable_abs_szaszBasis m x).comp_injective
      (fun a b (hab : k + a = k + b) ↦ by omega)).mul_right (q : ℝ)) fun r ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hS_bound q r) (abs_nonneg _)
  have hS_step (q r : ℕ) : S (q + 1) r - S q (r + 1) =
      (m + n) * ∫ t in Ici (0 : ℝ), szaszBasis m (r + 1) t * szaszBasis n q t := by
    induction q with
    | zero => simp only [S, Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero, zero_add,
        Finset.range_one, Finset.sum_singleton, integral_szaszBasis_mul_Ici hm hn, pow_zero,
        mul_one, Nat.choose_zero_right, Nat.cast_one, add_zero]; field_simp [hmn0]; ring
    | succ q ih => simp only [S, Finset.sum_range_succ, mul_add] at ih ⊢
                   linarith [ih, gram_pascal_step hm hn r q]
  have hS_zero (q : ℕ) : 1 - S q 0 = (n / (m + n)) ^ q := by
    induction q with
    | zero => simp [S]
    | succ q ih =>
      have hadd : S (q + 1) 0 = S q 0 + (n / (m + n)) ^ q * (m / (m + n)) := by
        simp only [S, Finset.sum_range_succ, integral_szaszBasis_mul_Ici hm hn,
          pow_zero, one_mul, zero_add, Nat.choose_self, Nat.cast_one, mul_one]
        rw [mul_add]; congr 1; rw [div_pow, pow_succ]; field_simp [hmn0]
      rw [hadd, ← sub_sub, ih, ← mul_one_sub, show 1 - m / (m + n) = n / (m + n) by
        field_simp [hmn0]; ring, ← pow_succ]
  induction p with
  | zero => simp
  | succ p ih =>
    have hsplit : ∑' r : ℕ, szaszBasis m (p + r) x * S p r = szaszBasis m p x * S p 0 +
        ∑' r : ℕ, szaszBasis m (p + 1 + r) x * S p (r + 1) := (hS_sum p p).tsum_eq_zero_add.trans
      (by congr 1; exact tsum_congr fun r ↦ by rw [show p + (r + 1) = p + 1 + r by omega])
    have hS_shift : Summable fun r : ℕ ↦ szaszBasis m (p + 1 + r) x * S p (r + 1) :=
      ((hS_sum p p).comp_injective Nat.succ_injective).congr fun r ↦ by dsimp; congr 2; omega
    let z := m ^ 2 * x / (m + n)
    have hterm_r (r : ℕ) : szaszBasis m (p + 1 + r) x * (S (p + 1) r - S p (r + 1)) =
        ((m * n / (m + n) * x) ^ p / (p.factorial : ℝ) * Real.exp (-(m * x))) *
          (z ^ (r + 1) / ((r + 1).factorial : ℝ)) := by
      rw [hS_step p r, integral_szaszBasis_mul_Ici hm hn (r + 1) p, szaszBasis_apply,
        choose_eq_fac_div_real (show p ≤ r + 1 + p by omega), show r + 1 + p - p = r + 1 by omega,
        show p + 1 + r = r + 1 + p by omega, show r + 1 + p + 1 = r + p + 2 by omega]
      dsimp [z]; simp only [mul_pow, div_pow, pow_add, pow_one]
      field_simp [hmn0, fac_ne_zero p, fac_ne_zero (r + 1), fac_ne_zero (r + 1 + p)]; ring
    have hdiff : (∑' r : ℕ, szaszBasis m (p + 1 + r) x * S (p + 1) r) -
          (∑' r : ℕ, szaszBasis m (p + 1 + r) x * S p (r + 1)) =
        szaszBasis (m * n / (m + n)) p x - (n / (m + n)) ^ p * szaszBasis m p x := by
      have hexp_tail :
          HasSum (fun r : ℕ ↦ z ^ (r + 1) / ((r + 1).factorial : ℝ)) (Real.exp z - 1) := by
        simpa using (hasSum_nat_add_iff' 1).mpr (hasSum_pow_div_factorial_real z)
      rw [← (hS_sum (p + 1) (p + 1)).tsum_sub hS_shift]
      simp_rw [← mul_sub, hterm_r, tsum_mul_left, hexp_tail.tsum_eq]
      rw [szaszBasis_apply, szaszBasis_apply, mul_sub_left_distrib, mul_one,
        mul_assoc _ (Real.exp _), show Real.exp (-(m * x)) * Real.exp z =
          Real.exp (-(m * n / (m + n) * x)) by
            rw [← Real.exp_add]; congr 1; dsimp [z]; field_simp [hmn0]; ring,
        show (m * n / (m + n) * x) ^ p = (n / (m + n)) ^ p * (m * x) ^ p by
          rw [← mul_pow]; congr 1; field_simp [hmn0]]; ring
    rw [Finset.sum_range_succ, Finset.sum_range_succ]; dsimp only [S] at hsplit hdiff
    linarith [ih, hsplit, hdiff, show szaszBasis m p x * (1 - S p 0) =
      (n / (m + n)) ^ p * szaszBasis m p x from by rw [hS_zero]; ring]

private lemma szasz_boundary_comp {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (p : ℕ) (c x : ℝ) :
    c * (∑ k ∈ Finset.range p, szaszBasis m k x) + ∑' r : ℕ, szaszBasis m (p + r) x * (m *
        ∫ t in Ici (0 : ℝ), szaszBasis m r t * (c * ∑ l ∈ Finset.range p, szaszBasis n l t)) =
      c * ∑ i ∈ Finset.range p, szaszBasis (m * n / (m + n)) i x := by
  have hint (r : ℕ) : m * ∫ t in Ici (0 : ℝ), szaszBasis m r t *
        (c * ∑ l ∈ Finset.range p, szaszBasis n l t) = c * (m * ∑ l ∈ Finset.range p,
          ∫ t in Ici (0 : ℝ), szaszBasis m r t * szaszBasis n l t) := by
    rw [show (fun t ↦ szaszBasis m r t * (c * ∑ l ∈ Finset.range p, szaszBasis n l t)) =
        fun t ↦ c * ∑ l ∈ Finset.range p, szaszBasis m r t * szaszBasis n l t from by
          ext t; simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      integral_const_mul, integral_finsetSum _ fun _ _ ↦ integrableOn_szaszBasis_mul hm hn r _]
    ring
  simp_rw [hint, mul_left_comm (szaszBasis m (p + _) x) c, tsum_mul_left, ← mul_add,
    szasz_boundary_comp_unit hm hn p x]

end KernelCombinatorics

/-! ### 2. Shifted Kernel Representation and Fubini Exchange -/

section ShiftedKernel

private noncomputable def szaszShiftedKernel (n : ℝ) (k₀ m₀ : ℕ) (x y : ℝ) : ℝ :=
  n * ∑' l : ℕ, szaszBasis n (k₀ + l) x * szaszBasis n (m₀ + l) y

private noncomputable def szaszShiftedTail (n : ℝ) (k₀ m₀ : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' l : ℕ, szaszBasis n (k₀ + l) x * (n * ∫ t in Ici (0 : ℝ), szaszBasis n (m₀ + l) t * f t)

private lemma szaszShiftedKernel_nonneg {n x y : ℝ} (hn : 0 ≤ n) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (k₀ m₀ : ℕ) : 0 ≤ szaszShiftedKernel n k₀ m₀ x y := mul_nonneg hn <| tsum_nonneg
  fun _ ↦ mul_nonneg (szaszBasis_nonneg hn hx _) (szaszBasis_nonneg hn hy _)

private lemma summable_norm_szaszBasis_shifted_mul (n : ℝ) (k₀ m₀ : ℕ) (x y : ℝ) :
    Summable fun l : ℕ ↦ ‖szaszBasis n (k₀ + l) x * szaszBasis n (m₀ + l) y‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_)
    (((summable_abs_szaszBasis n x).comp_injective
      (fun a b (hab : k₀ + a = k₀ + b) ↦ by omega)).mul_right (Real.exp (|n * y| - n * y)))
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_szaszBasis n (m₀ + l) y]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.exp_pos _).le
    (szaszBasis_le_one (abs_nonneg n) (abs_nonneg y) _)) (abs_nonneg _)

private lemma measurable_szaszShiftedKernel (n : ℝ) (k₀ m₀ : ℕ) :
    Measurable fun p : ℝ × ℝ ↦ szaszShiftedKernel n k₀ m₀ p.1 p.2 :=
  measurable_of_tendsto_metrizable (fun _ ↦ Continuous.measurable (by fun_prop))
    (tendsto_pi_nhds.mpr fun p ↦ tendsto_const_nhds.mul
      ((summable_norm_szaszBasis_shifted_mul n k₀ m₀ p.1 p.2).of_norm.hasSum.tendsto_sum_nat))

private lemma abs_szaszShiftedKernel_le {n y : ℝ} (hn : 0 ≤ n) (hy : 0 ≤ y) (k₀ m₀ : ℕ)
    (x : ℝ) : |szaszShiftedKernel n k₀ m₀ x y| ≤
      Real.exp (n * (|x| - x)) * szaszShiftedKernel n k₀ m₀ |x| y := by
  rw [szaszShiftedKernel, szaszShiftedKernel, abs_mul, abs_of_nonneg hn]
  have htsum : |∑' l : ℕ, szaszBasis n (k₀ + l) x * szaszBasis n (m₀ + l) y| ≤
      Real.exp (n * (|x| - x)) * ∑' l, szaszBasis n (k₀ + l) |x| * szaszBasis n (m₀ + l) y :=
    (norm_tsum_le_tsum_norm (summable_norm_szaszBasis_shifted_mul n k₀ m₀ x y)).trans_eq (by
      rw [← tsum_mul_left]; exact tsum_congr fun l ↦ by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_szaszBasis_of_nonneg hn (k₀ + l) x,
          abs_of_nonneg (szaszBasis_nonneg hn hy _), mul_assoc])
  exact (mul_le_mul_of_nonneg_left htsum hn).trans_eq (by ring)

private lemma tsum_szaszBasis_shifted_le_one {n x : ℝ} (hn : 0 ≤ n) (hx : 0 ≤ x) (k₀ : ℕ) :
    (∑' l : ℕ, szaszBasis n (k₀ + l) x) ≤ 1 := by
  have hsplit := (summable_szaszBasis n x).sum_add_tsum_nat_add k₀
  simp_rw [add_comm _ k₀] at hsplit; rw [tsum_szaszBasis] at hsplit
  linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.range k₀) ↦ szaszBasis_nonneg hn hx k)]

private lemma abs_szaszShiftedKernel_le_const {n x : ℝ} (hn : 0 ≤ n) (hx : 0 ≤ x)
    (k₀ m₀ : ℕ) (y : ℝ) : |szaszShiftedKernel n k₀ m₀ x y| ≤ n * Real.exp (n * (|y| - y)) := by
  rw [szaszShiftedKernel, abs_mul, abs_of_nonneg hn]
  refine mul_le_mul_of_nonneg_left (((norm_tsum_le_tsum_norm
    (summable_norm_szaszBasis_shifted_mul n k₀ m₀ x y)).trans <|
    (summable_norm_szaszBasis_shifted_mul n k₀ m₀ x y).tsum_le_tsum (fun l ↦ by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (szaszBasis_nonneg hn hx _),
        abs_szaszBasis_of_nonneg hn (m₀ + l) y]
      exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.exp_pos _).le
        (szaszBasis_le_one hn (abs_nonneg y) _)) (szaszBasis_nonneg hn hx _)).trans_eq
        (mul_comm _ _))
      (((summable_szaszBasis n x).comp_injective
        (fun _ _ h ↦ @Nat.add_left_cancel k₀ _ _ h)).mul_left _)).trans (by
    rw [tsum_mul_left]
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (tsum_szaszBasis_shifted_le_one hn hx k₀))) hn

private lemma shifted_term_exp_eq {A n : ℝ} (hAn : A < n) (hn : 0 < n) (k₀ m₀ l : ℕ) (x : ℝ) :
    szaszBasis n (k₀ + l) x * (n * (n ^ (m₀ + l) / (n - A) ^ (m₀ + l + 1))) =
      ((n - A) / n) ^ ((k₀ : ℤ) - (m₀ : ℤ) - 1) * Real.exp (A * n / (n - A) * x) *
        szaszBasis (n ^ 2 / (n - A)) (k₀ + l) x := by
  have hsub0 : n - A ≠ 0 := (sub_pos.mpr hAn).ne'
  rw [szaszBasis_apply, szaszBasis_apply,
    show Real.exp (-(n * x)) = Real.exp (A * n / (n - A) * x) *
      Real.exp (-(n ^ 2 / (n - A) * x)) by rw [← Real.exp_add]; congr 1; field_simp [hsub0]; ring,
    show (n ^ 2 / (n - A) * x) ^ (k₀ + l) = (n / (n - A)) ^ (k₀ + l) * (n * x) ^ (k₀ + l) by
      rw [← mul_pow]; congr 1; field_simp [hsub0], ← mul_div_assoc,
    show n * n ^ (m₀ + l) / (n - A) ^ (m₀ + l + 1) = ((n - A) / n) ^ ((k₀ : ℤ) - (m₀ : ℤ) - 1) *
        (n / (n - A)) ^ (k₀ + l) by
      rw [← inv_div n (n - A), inv_zpow, ← zpow_neg, ← zpow_natCast (n / (n - A)) (k₀ + l),
        ← zpow_add₀ (div_ne_zero hn.ne' hsub0),
        show -((k₀ : ℤ) - (m₀ : ℤ) - 1) + ((k₀ + l : ℕ) : ℤ) = ((m₀ + l + 1 : ℕ) : ℤ) by
          push_cast; omega, zpow_natCast, div_pow, pow_succ]; ring]; ring

private lemma szaszShifted_series_data {A n : ℝ} (hAn : A < n) (hn : 0 < n) (k₀ m₀ : ℕ)
    {g : ℝ → ℝ} (hg : g ∈ expGrowthSubmodule A) (x : ℝ) :
    IntegrableOn (fun y ↦ g y * szaszShiftedKernel n k₀ m₀ x y) (Ici (0 : ℝ)) volume ∧
      szaszShiftedTail n k₀ m₀ g x =
        ∫ y in Ici (0 : ℝ), g y * szaszShiftedKernel n k₀ m₀ x y := by
  have hg' := mem_expGrowthSubmodule_iff.mp hg; rcases hg'.exists_bound with ⟨K, _, hbound⟩
  let μ := volume.restrict (Ici (0 : ℝ))
  let F : ℕ → ℝ → ℝ := fun l y ↦ n * (szaszBasis n (k₀ + l) x * (szaszBasis n (m₀ + l) y * g y))
  have hF_int (l : ℕ) : Integrable (F l) μ :=
    ((integrableOn_szaszBasis_mul_of_mem hAn (m₀ + l) hg).const_mul (n * szaszBasis n (k₀ + l) x))
      |>.congr (Filter.Eventually.of_forall fun y ↦ by dsimp [F]; ring)
  have hF_sum : Summable fun l : ℕ ↦ ∫ y, ‖F l y‖ ∂μ := by
    let N := n ^ 2 / (n - A); let C := K * Real.exp (n * (|x| - x)) *
      ((n - A) / n) ^ ((k₀ : ℤ) - (m₀ : ℤ) - 1) * Real.exp (A * n / (n - A) * |x|)
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun l ↦ ((integral_mono_ae (hF_int l).norm
        ((integrableOn_szaszBasis_mul_exp_Ici hAn (m₀ + l)).const_mul
          (K * n * |szaszBasis n (k₀ + l) x|))
        (ae_restrict_of_forall_mem measurableSet_Ici fun y hy ↦ by
          dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hn,
            abs_of_nonneg (szaszBasis_nonneg hn.le hy _)]
          exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (hbound y hy) (szaszBasis_nonneg hn.le hy _)) (abs_nonneg _)) hn.le).trans_eq
            (by ring))).trans_eq
          (by rw [integral_const_mul, integral_szaszBasis_mul_exp_Ici hAn (m₀ + l)])).trans_eq ?_)
      (((summable_szaszBasis N |x|).comp_injective
        (fun _ _ h ↦ @Nat.add_left_cancel k₀ _ _ h)).mul_left C)
    rw [abs_szaszBasis_of_nonneg hn.le, show K * n * (Real.exp (n * (|x| - x)) *
        szaszBasis n (k₀ + l) |x|) * (n ^ (m₀ + l) / (n - A) ^ (m₀ + l + 1)) =
      K * Real.exp (n * (|x| - x)) * (szaszBasis n (k₀ + l) |x| *
        (n * (n ^ (m₀ + l) / (n - A) ^ (m₀ + l + 1)))) by ring,
      shifted_term_exp_eq hAn hn k₀ m₀ l |x|]; dsimp [C, N]; ring
  have hsum_eq : (fun y ↦ ∑' l : ℕ, F l y) = fun y ↦ g y * szaszShiftedKernel n k₀ m₀ x y := by
    ext y; simp_rw [show ∀ l, F l y = (n * g y) * (szaszBasis n (k₀ + l) x *
        szaszBasis n (m₀ + l) y) from fun l ↦ by dsimp [F]; ring, tsum_mul_left,
      szaszShiftedKernel]; ring
  refine ⟨by rw [← hsum_eq]; exact integrable_tsum_of_summable_integral_norm (by
    rw [hsum_eq]; exact hg'.locallyIntegrableOn.aestronglyMeasurable.mul
      (((measurable_szaszShiftedKernel n k₀ m₀).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable)) hF_int hF_sum, ?_⟩
  rw [szaszShiftedTail, tsum_congr (fun l ↦ show szaszBasis n (k₀ + l) x *
      (n * ∫ y in Ici (0 : ℝ), szaszBasis n (m₀ + l) y * g y) = ∫ y, F l y ∂μ from by
        dsimp [F, μ]; rw [← integral_const_mul, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ici fun y _ ↦ by ring),
    integral_tsum_of_summable_integral_norm hF_int hF_sum]
  exact setIntegral_congr_fun measurableSet_Ici fun y _ ↦ congrFun hsum_eq y

private lemma integral_exp_mul_szaszShiftedKernel_le {A n x : ℝ} (hAn : A < n) (hn : 0 < n)
    (hx : 0 ≤ x) (k₀ m₀ : ℕ) :
    ∫ y in Ici (0 : ℝ), Real.exp (A * y) * szaszShiftedKernel n k₀ m₀ x y ≤
      ((n - A) / n) ^ ((k₀ : ℤ) - (m₀ : ℤ) - 1) * Real.exp (A * n / (n - A) * x) := by
  rw [← (szaszShifted_series_data hAn hn k₀ m₀ (exp_mem_expGrowthSubmodule A) x).2,
    szaszShiftedTail, tsum_congr fun l ↦ by
      rw [integral_szaszBasis_mul_exp_Ici hAn (m₀ + l), shifted_term_exp_eq hAn hn k₀ m₀ l x],
    tsum_mul_left]
  exact mul_le_of_le_one_right (mul_nonneg (zpow_nonneg (div_nonneg (sub_pos.mpr hAn).le
    hn.le) _) (Real.exp_pos _).le) (tsum_szaszBasis_shifted_le_one (by positivity) hx k₀)

private lemma szaszBasis_range_mem_expGrowthSubmodule {n B : ℝ} (hn : 0 ≤ n) (hB : 0 ≤ B)
    (p : ℕ) (c : ℝ) :
    (fun y ↦ c * ∑ k ∈ Finset.range p, szaszBasis n k y) ∈ expGrowthSubmodule B := by
  refine mem_expGrowthSubmodule_iff.mpr ((hasExpGrowthOnIci_iff B _).mpr
    ⟨(Continuous.continuousOn (by fun_prop)).locallyIntegrableOn measurableSet_Ici,
      |c| + 1, by positivity, fun y hy ↦ ?_⟩)
  have hsum_le : (∑ k ∈ Finset.range p, szaszBasis n k y) ≤ 1 := tsum_szaszBasis n y ▸
    Summable.sum_le_tsum _ (fun k _ ↦ szaszBasis_nonneg hn hy k) (summable_szaszBasis n y)
  rw [abs_mul, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ szaszBasis_nonneg hn hy k)]
  exact (mul_le_of_le_one_right (abs_nonneg c) hsum_le).trans
    (by nlinarith [Real.one_le_exp (mul_nonneg hB hy), abs_nonneg c])

private lemma szaszShiftedTail_mem_expGrowthSubmodule {A n : ℝ} (hA : 0 ≤ A) (hAn : A < n)
    {k₀ m₀ : ℕ} (hkm : k₀ = 0 ∨ m₀ = 0) {f : ℝ → ℝ} (hf : f ∈ expGrowthSubmodule A) :
    szaszShiftedTail n k₀ m₀ f ∈ expGrowthSubmodule (A * n / (n - A)) := by
  have hn : 0 < n := hA.trans_lt hAn
  have hβ : 0 ≤ A * n / (n - A) := div_nonneg (mul_nonneg hA hn.le) (sub_pos.mpr hAn).le
  rcases hkm with rfl | rfl
  · rw [show szaszShiftedTail n 0 m₀ f = szaszMirakjanDurrmeyer n (-m₀ : ℤ) f from by
      ext y; rw [szaszMirakjanDurrmeyer_of_nonpos (by omega), szaszShiftedTail]
      exact tsum_congr fun k ↦ by simp only [zero_add, neg_neg, Int.toNat_natCast, add_comm m₀ k]]
    exact szaszMirakjanDurrmeyer_mem_expGrowthSubmodule hA hAn (-m₀ : ℤ) hf
  · rw [show szaszShiftedTail n k₀ 0 f = szaszMirakjanDurrmeyer n (k₀ : ℤ) f -
        fun y ↦ f 0 * ∑ k ∈ Finset.range k₀, szaszBasis n k y from by
      ext y; rw [Pi.sub_apply, szaszMirakjanDurrmeyer_of_nonneg (by omega), szaszShiftedTail]
      simp only [Int.toNat_natCast, zero_add]; ring]
    exact (expGrowthSubmodule (A * n / (n - A))).sub_mem
      (szaszMirakjanDurrmeyer_mem_expGrowthSubmodule hA hAn (k₀ : ℤ) hf)
      (szaszBasis_range_mem_expGrowthSubmodule hn.le hβ k₀ (f 0))

private lemma szaszShiftedTail_comp_eq_integral {A n m : ℝ} (hA : 0 ≤ A) (hAn : A < n)
    (hAm : A * n / (n - A) < m) {k₀ m₀ : ℕ} (hkm : k₀ = 0 ∨ m₀ = 0) {f : ℝ → ℝ}
    (hf : f ∈ expGrowthSubmodule A) (x : ℝ) :
    szaszShiftedTail m k₀ m₀ (szaszShiftedTail n k₀ m₀ f) x =
      ∫ y in Ici (0 : ℝ), f y *
        ∫ t in Ici (0 : ℝ), szaszShiftedKernel n k₀ m₀ t y * szaszShiftedKernel m k₀ m₀ x t := by
  have hn : 0 < n := hA.trans_lt hAn
  have hm : 0 < m := (div_nonneg (mul_nonneg hA hn.le) (sub_pos.mpr hAn).le).trans_lt hAm
  have hf' := mem_expGrowthSubmodule_iff.mp hf; rcases hf'.exists_bound with ⟨C, hC, hbound⟩
  let μ := volume.restrict (Ici (0 : ℝ))
  let g : ℝ → ℝ → ℝ := fun t y ↦
    f y * (szaszShiftedKernel n k₀ m₀ t y * szaszShiftedKernel m k₀ m₀ x t)
  have hg_meas : AEStronglyMeasurable (uncurry g) (μ.prod μ) :=
    hf'.locallyIntegrableOn.aestronglyMeasurable.comp_snd.mul
      (((measurable_szaszShiftedKernel n k₀ m₀).mul ((measurable_szaszShiftedKernel m k₀ m₀).comp
        (measurable_const.prodMk measurable_fst))).aestronglyMeasurable)
  have hg_prod : Integrable (uncurry g) (μ.prod μ) := by
    refine (integrable_prod_iff hg_meas).mpr ⟨Filter.Eventually.of_forall fun t ↦
      ((szaszShifted_series_data hAn hn k₀ m₀ hf t).1.mul_const _).congr
        (Filter.Eventually.of_forall fun y ↦ by dsimp [uncurry, g]; ring), ?_⟩
    refine Integrable.mono' ((szaszShifted_series_data hAm hm k₀ m₀
        (exp_mem_expGrowthSubmodule (A * n / (n - A))) |x|).1.const_mul
        (C * ((n - A) / n) ^ ((k₀ : ℤ) - (m₀ : ℤ) - 1) * Real.exp (m * (|x| - x))))
      hg_meas.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    dsimp only [uncurry]; rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hint_y : ∫ y, ‖g t y‖ ∂μ ≤ C * Real.exp (m * (|x| - x)) *
        szaszShiftedKernel m k₀ m₀ |x| t *
          ∫ y in Ici (0 : ℝ), Real.exp (A * y) * szaszShiftedKernel n k₀ m₀ t y := by
      rw [← integral_const_mul]
      refine integral_mono_ae (((szaszShifted_series_data hAn hn k₀ m₀ hf t).1.mul_const
          _).norm.congr (Filter.Eventually.of_forall fun y ↦ by dsimp [g]; rw [mul_assoc]))
        ((szaszShifted_series_data hAn hn k₀ m₀
          (exp_mem_expGrowthSubmodule A) t).1.const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
      have hkn := szaszShiftedKernel_nonneg hn.le ht hy k₀ m₀
      dsimp [g]; rw [abs_mul, abs_mul, abs_of_nonneg hkn]
      exact (mul_le_mul (hbound y hy) (mul_le_mul_of_nonneg_left
        (abs_szaszShiftedKernel_le hm.le ht k₀ m₀ x) hkn) (mul_nonneg hkn (abs_nonneg _))
        (by positivity)).trans_eq (by ring)
    exact hint_y.trans <| (mul_le_mul_of_nonneg_left
      (integral_exp_mul_szaszShiftedKernel_le hAn hn ht k₀ m₀)
      (mul_nonneg (mul_nonneg hC.le (Real.exp_pos _).le)
        (szaszShiftedKernel_nonneg hm.le (abs_nonneg x) ht k₀ m₀))).trans_eq (by ring)
  rw [(szaszShifted_series_data hAm hm k₀ m₀
    (szaszShiftedTail_mem_expGrowthSubmodule hA hAn hkm hf) x).2]
  simp_rw [fun t ↦ show szaszShiftedTail n k₀ m₀ f t * szaszShiftedKernel m k₀ m₀ x t =
      ∫ y, g t y ∂μ from by
    rw [(szaszShifted_series_data hAn hn k₀ m₀ hf t).2, ← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp [g]; ring)]
  exact (integral_integral_swap hg_prod).trans (integral_congr_ae
    (Filter.Eventually.of_forall fun y ↦ by dsimp [g]; rw [integral_const_mul]))

private lemma szaszBasis_mul_bdd_series_data {m r M : ℝ} (hm : 0 < m) (hr : 0 < r)
    (a : ℕ) (b : ℕ → ℕ) (z : ℝ) (g : ℕ → ℝ → ℝ)
    (hgm : ∀ l, Measurable (g l)) (hg_le : ∀ l t, 0 ≤ t → |g l t| ≤ M) :
    (∀ l, Integrable (fun t ↦ r * szaszBasis r (a + l) z * szaszBasis m (b l) t * g l t)
        (volume.restrict (Ici 0))) ∧
      Summable fun l ↦ ∫ t in Ici (0 : ℝ),
        ‖r * szaszBasis r (a + l) z * szaszBasis m (b l) t * g l t‖ := by
  have hpt (l : ℕ) : ∀ t ∈ Ici (0 : ℝ), ‖r * szaszBasis r (a + l) z *
      szaszBasis m (b l) t * g l t‖ ≤ |r * szaszBasis r (a + l) z| * M * szaszBasis m (b l) t :=
    fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (szaszBasis_nonneg hm.le ht _)]
      exact (mul_le_mul_of_nonneg_left (hg_le l t ht)
        (mul_nonneg (abs_nonneg _) (szaszBasis_nonneg hm.le ht _))).trans_eq (by ring)
  have hint (l : ℕ) : Integrable (fun t ↦ r * szaszBasis r (a + l) z *
      szaszBasis m (b l) t * g l t) (volume.restrict (Ici 0)) :=
    Integrable.mono' ((integrableOn_szaszBasis hm (b l)).const_mul _)
      (((measurable_const.mul (measurable_szaszBasis m (b l))).mul (hgm l)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ici (hpt l))
  refine ⟨hint, Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (fun l ↦ (integral_mono_ae (hint l).norm ((integrableOn_szaszBasis hm (b l)).const_mul _)
      (ae_restrict_of_forall_mem measurableSet_Ici (hpt l))).trans_eq (by
        rw [integral_const_mul, integral_szaszBasis_Ici hm (b l), abs_mul, abs_of_pos hr]
        dsimp [comp_def]; ring))
    (((summable_abs_szaszBasis r z).comp_injective
      (fun x y (hxy : a + x = a + y) ↦ by omega)).mul_left (r / m * M))⟩

private lemma integral_szaszShiftedKernel_mul_eq {m n : ℝ} (hm : 0 < m) (hn : 0 < n)
    {k₀ m₀ : ℕ} (hkm : k₀ = 0 ∨ m₀ = 0) (x y : ℝ) :
    ∫ t in Ici (0 : ℝ), szaszShiftedKernel n k₀ m₀ t y * szaszShiftedKernel m k₀ m₀ x t =
      szaszShiftedKernel (m * n / (m + n)) k₀ m₀ x y := by
  let μ := volume.restrict (Ici (0 : ℝ))
  let F : ℕ → ℝ → ℝ := fun k t ↦
    m * szaszBasis m (k₀ + k) x * szaszBasis m (m₀ + k) t * szaszShiftedKernel n k₀ m₀ t y
  have ⟨hF_int, hF_sum⟩ := szaszBasis_mul_bdd_series_data hm hm k₀ (fun k ↦ m₀ + k) x
    (fun _ t ↦ szaszShiftedKernel n k₀ m₀ t y)
    (fun _ ↦ (measurable_szaszShiftedKernel n k₀ m₀).comp (measurable_id.prodMk measurable_const))
    (fun _ t ht ↦ abs_szaszShiftedKernel_le_const hn.le ht k₀ m₀ y)
  rw [show ∫ t in Ici (0 : ℝ), szaszShiftedKernel n k₀ m₀ t y * szaszShiftedKernel m k₀ m₀ x t =
      ∫ t, ∑' k : ℕ, F k t ∂μ from setIntegral_congr_fun measurableSet_Ici fun t _ ↦ by
    simp_rw [show ∀ k, F k t = (m * szaszShiftedKernel n k₀ m₀ t y) *
        (szaszBasis m (k₀ + k) x * szaszBasis m (m₀ + k) t) from fun k ↦ by dsimp [F]; ring,
      tsum_mul_left, szaszShiftedKernel]; ring,
    ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hinner_k (k : ℕ) : ∫ t, F k t ∂μ = (m * n) * ∑' l : ℕ, szaszBasis m (k₀ + k) x *
        szaszBasis n (m₀ + l) y * ∫ t in Ici (0 : ℝ), szaszBasis m (m₀ + k) t *
          szaszBasis n (k₀ + l) t := by
    let G : ℕ → ℝ → ℝ := fun l t ↦
      n * szaszBasis n (m₀ + l) y * szaszBasis m (m₀ + k) t * szaszBasis n (k₀ + l) t
    have ⟨hG_int, hG_sum⟩ := szaszBasis_mul_bdd_series_data hm hn m₀ (fun _ ↦ m₀ + k) y
      (fun l t ↦ szaszBasis n (k₀ + l) t) (fun l ↦ measurable_szaszBasis n (k₀ + l))
      fun l t ht ↦ abs_of_nonneg (szaszBasis_nonneg hn.le ht _) ▸ szaszBasis_le_one hn.le ht _
    have hFk : F k = fun t ↦ (m * szaszBasis m (k₀ + k) x) * ∑' l : ℕ, G l t := by
      ext t; simp_rw [show ∀ l, G l t = (szaszBasis m (m₀ + k) t * n) *
        (szaszBasis n (k₀ + l) t * szaszBasis n (m₀ + l) y) from fun l ↦ by dsimp [G]; ring,
        tsum_mul_left, mul_assoc (szaszBasis m (m₀ + k) t) n]
      rw [← szaszShiftedKernel]; dsimp [F]; ring
    rw [hFk, integral_const_mul, ← integral_tsum_of_summable_integral_norm hG_int hG_sum,
      ← tsum_mul_left, ← tsum_mul_left]
    exact tsum_congr fun l ↦ by
      rw [show ∫ t, G l t ∂μ = (n * szaszBasis n (m₀ + l) y) *
          ∫ t in Ici (0 : ℝ), szaszBasis m (m₀ + k) t * szaszBasis n (k₀ + l) t from by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ici fun _ _ ↦ by dsimp [G]; ring]; ring
  rw [tsum_congr hinner_k, tsum_mul_left]
  rcases hkm with rfl | rfl
  · have hsum2 : Summable (uncurry fun k l : ℕ ↦ szaszBasis m k x * szaszBasis n (m₀ + l) y *
        ∫ t in Ici (0 : ℝ), szaszBasis m (m₀ + k) t * szaszBasis n l t) := by
      refine Summable.of_norm_bounded ((summable_abs_szaszBasis m x).mul_of_nonneg
        (((summable_abs_szaszBasis n y).comp_injective
          (fun a b (hab : m₀ + a = m₀ + b) ↦ by omega)).mul_left (1 / m))
        (fun _ ↦ abs_nonneg _) (fun _ ↦ mul_nonneg (by positivity) (abs_nonneg _))) fun p ↦ ?_
      dsimp only [uncurry]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg
        (setIntegral_nonneg measurableSet_Ici fun t ht ↦
          mul_nonneg (szaszBasis_nonneg hm.le ht _) (szaszBasis_nonneg hn.le ht _))]
      exact (mul_le_mul_of_nonneg_left (integral_szaszBasis_mul_le hm hn _ _)
        (by positivity)).trans_eq (by dsimp [comp_def]; ring)
    simp only [zero_add]; rw [← Summable.tsum_comm hsum2]
    simp_rw [fun l k ↦ show szaszBasis m k x * szaszBasis n (m₀ + l) y *
        ∫ t in Ici (0 : ℝ), szaszBasis m (m₀ + k) t * szaszBasis n l t =
      szaszBasis n (m₀ + l) y * szaszBasis m k x *
        ∫ t in Ici (0 : ℝ), szaszBasis n l t * szaszBasis m (m₀ + k) t from by
      rw [setIntegral_congr_fun measurableSet_Ici fun t _ ↦ mul_comm _ (szaszBasis n l t)]; ring]
    rw [show m * n / (m + n) = n * m / (n + m) by ring, szaszShiftedKernel, mul_comm m n,
      kernel_sum_plus hn hm m₀ y x]
    simp only [zero_add]; congr 1; exact tsum_congr fun ν ↦ by ring
  · simp only [zero_add, szaszShiftedKernel]; exact kernel_sum_plus hm hn k₀ x y

private lemma szaszShiftedTail_comp {A n m : ℝ} (hA : 0 ≤ A) (hAn : A < n)
    (hAm : A * n / (n - A) < m) {k₀ m₀ : ℕ} (hkm : k₀ = 0 ∨ m₀ = 0) {f : ℝ → ℝ}
    (hf : f ∈ expGrowthSubmodule A) (x : ℝ) :
    szaszShiftedTail m k₀ m₀ (szaszShiftedTail n k₀ m₀ f) x =
      szaszShiftedTail (m * n / (m + n)) k₀ m₀ f x := by
  have hn : 0 < n := hA.trans_lt hAn; have hsub : 0 < n - A := sub_pos.mpr hAn
  have hm : 0 < m := (div_nonneg (mul_nonneg hA hn.le) hsub.le).trans_lt hAm
  have hAmn : A < m * n / (m + n) := by
    rw [lt_div_iff₀ (add_pos hm hn)]; linarith [(div_lt_iff₀ hsub).mp hAm]
  rw [szaszShiftedTail_comp_eq_integral hA hAn hAm hkm hf x,
    (szaszShifted_series_data hAmn (hA.trans_lt hAmn) k₀ m₀ hf x).2]
  exact setIntegral_congr_fun measurableSet_Ici fun y _ ↦ by
    rw [integral_szaszShiftedKernel_mul_eq hm hn hkm x y]

end ShiftedKernel

/-! ### 3. Main Theorems: Composition, Commutativity, and Iterates -/

section MainResults

/-- Direct two-step exponential growth bound for $S_{m,j}(S_{n,j} f)$ obtained by iterating
`abs_szaszMirakjanDurrmeyer_le` without invoking Theorem 1 (`szaszMirakjanDurrmeyer_comp`): for
$f \in E_A$ with $|f(t)| \le K e^{At}$ on $[0, \infty)$, $0 \le A < n$, $B := \frac{An}{n-A} < m$,
and $x \ge 0$,
$$|(S_{m,j}(S_{n,j} f))(x)| \le K \left(1 + \left(\frac{n-A}{n}\right)^{j-1}\right)
  \left(1 + \left(\frac{m-B}{m}\right)^{j-1} e^{\frac{Bm}{m-B} x}\right).$$ -/
theorem abs_szaszMirakjanDurrmeyer_comp_le_iterated {A n m : ℝ} (hA : 0 ≤ A) (hAn : A < n)
    (hAm : A * n / (n - A) < m) (j : ℤ) {f : ℝ → ℝ}
    (hf : f ∈ MeasureTheory.expGrowthSubmodule A)
    {K : ℝ} (hK : 0 < K) (hbound : ∀ t ≥ 0, |f t| ≤ K * Real.exp (A * t))
    {x : ℝ} (hx : 0 ≤ x) :
    let B : ℝ := A * n / (n - A)
    |szaszMirakjanDurrmeyer m j (szaszMirakjanDurrmeyer n j f) x| ≤
      K * (1 + ((n - A) / n) ^ (j - 1)) *
        (1 + ((m - B) / m) ^ (j - 1) * Real.exp (B * m / (m - B) * x)) := by
  intro B
  have hn : 0 < n := hA.trans_lt hAn
  have hsub : 0 < n - A := sub_pos.mpr hAn
  have hB : 0 ≤ B := div_nonneg (mul_nonneg hA hn.le) hsub.le
  have hSn : szaszMirakjanDurrmeyer n j f ∈ MeasureTheory.expGrowthSubmodule B :=
    szaszMirakjanDurrmeyer_mem_expGrowthSubmodule hA hAn j hf
  have hK' : 0 < K * (1 + ((n - A) / n) ^ (j - 1)) := by
    have : 0 < ((n - A) / n) ^ (j - 1) := zpow_pos (div_pos hsub hn) _
    positivity
  have hbound' : ∀ t ≥ 0,
      |szaszMirakjanDurrmeyer n j f t| ≤
        K * (1 + ((n - A) / n) ^ (j - 1)) * Real.exp (B * t) := by
    intro t ht
    have h1 := abs_szaszMirakjanDurrmeyer_le hA hAn j hf hK hbound ht
    have hexp : 1 ≤ Real.exp (B * t) := Real.one_le_exp (mul_nonneg hB ht)
    calc |szaszMirakjanDurrmeyer n j f t|
      _ ≤ K * (1 + ((n - A) / n) ^ (j - 1) * Real.exp (B * t)) := h1
      _ ≤ K * (Real.exp (B * t) + ((n - A) / n) ^ (j - 1) * Real.exp (B * t)) := by gcongr
      _ = K * (1 + ((n - A) / n) ^ (j - 1)) * Real.exp (B * t) := by ring
  exact abs_szaszMirakjanDurrmeyer_le hB hAm j hSn hK' hbound' hx

/-- Composition law for $S_{n,j}$: for $f \in E_A$ ($A \ge 0$), $n > A$, $m > \frac{An}{n-A}$,
and $j \in \mathbb{Z}$, $(S_{m,j}(S_{n,j} f))(x) = (S_{\frac{mn}{m+n}, j} f)(x)$. -/
theorem szaszMirakjanDurrmeyer_comp {A n m : ℝ} (hA : 0 ≤ A) (hAn : A < n)
    (hAm : A * n / (n - A) < m) (j : ℤ) {f : ℝ → ℝ}
    (hf : f ∈ MeasureTheory.expGrowthSubmodule A) (x : ℝ) :
    szaszMirakjanDurrmeyer m j (szaszMirakjanDurrmeyer n j f) x =
      szaszMirakjanDurrmeyer (m * n / (m + n)) j f x := by
  have hn : 0 < n := hA.trans_lt hAn; have hβ : 0 ≤ A * n / (n - A) :=
    div_nonneg (mul_nonneg hA hn.le) (sub_pos.mpr hAn).le; have hm : 0 < m := hβ.trans_lt hAm
  by_cases hj : j ≤ 0
  · have htail_eq (r : ℝ) (g : ℝ → ℝ) (y : ℝ) :
        szaszMirakjanDurrmeyer r j g y = szaszShiftedTail r 0 (-j).toNat g y := by
      rw [szaszMirakjanDurrmeyer_of_nonpos hj, szaszShiftedTail]
      exact tsum_congr fun k ↦ by simp only [zero_add, add_comm (-j).toNat k]
    rw [htail_eq m _ x, show szaszMirakjanDurrmeyer n j f = szaszShiftedTail n 0 (-j).toNat f
      from funext (htail_eq n f), szaszShiftedTail_comp hA hAn hAm (Or.inl rfl) hf x,
      ← htail_eq (m * n / (m + n)) f x]
  · have ⟨hj0, hp⟩ : 0 ≤ j ∧ 1 ≤ j.toNat := ⟨by omega, by omega⟩
    let p := j.toNat
    let S₁ : ℝ → (ℝ → ℝ) → ℝ → ℝ := fun r g y ↦ g 0 * ∑ k ∈ Finset.range p, szaszBasis r k y
    have hsplit (r : ℝ) (g : ℝ → ℝ) (y : ℝ) :
        szaszMirakjanDurrmeyer r j g y = S₁ r g y + szaszShiftedTail r p 0 g y := by
      rw [szaszMirakjanDurrmeyer_of_nonneg hj0, szaszShiftedTail]; simp only [zero_add, p, S₁]
    have hS1_mem : S₁ n f ∈ expGrowthSubmodule (A * n / (n - A)) :=
      szaszBasis_range_mem_expGrowthSubmodule hn.le hβ p (f 0)
    rw [show szaszMirakjanDurrmeyer n j f = S₁ n f + szaszShiftedTail n p 0 f from
        funext (hsplit n f), szaszMirakjanDurrmeyer_add hβ hAm j hS1_mem
        (szaszShiftedTail_mem_expGrowthSubmodule hA hAn (Or.inr rfl) hf) x,
      hsplit m (S₁ n f) x, hsplit m (szaszShiftedTail n p 0 f) x]
    have hT3 : S₁ m (S₁ n f) x = f 0 * ∑ k ∈ Finset.range p, szaszBasis m k x := by
      dsimp [S₁]; rw [Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [szaszBasis_zero_right, hk])
        (fun hmem ↦ absurd (Finset.mem_range.mpr hp) hmem)]; simp
    have hT5 : S₁ m (szaszShiftedTail n p 0 f) x = 0 := by
      dsimp [S₁]; rw [szaszShiftedTail]; simp [szaszBasis_zero_right, show p ≠ 0 by omega]
    have hT4 : S₁ m (S₁ n f) x + szaszShiftedTail m p 0 (S₁ n f) x =
        S₁ (m * n / (m + n)) f x := by
      rw [hT3, szaszShiftedTail]; simp only [zero_add]; exact szasz_boundary_comp hm hn p (f 0) x
    rw [hsplit (m * n / (m + n)) f x]
    linarith [hT4, hT5, @szaszShiftedTail_comp A n m hA hAn hAm p 0 (Or.inr rfl) f hf x]

/-- Function equality form of `szaszMirakjanDurrmeyer_comp`. -/
theorem szaszMirakjanDurrmeyer_comp_eq {A n m : ℝ} (hA : 0 ≤ A) (hAn : A < n)
    (hAm : A * n / (n - A) < m) (j : ℤ) {f : ℝ → ℝ}
    (hf : f ∈ MeasureTheory.expGrowthSubmodule A) :
    szaszMirakjanDurrmeyer m j (szaszMirakjanDurrmeyer n j f) =
      szaszMirakjanDurrmeyer (m * n / (m + n)) j f :=
  funext (szaszMirakjanDurrmeyer_comp hA hAn hAm j hf)

/-- Sharp two-step exponential growth bound for $S_{m,j}(S_{n,j} f)$ (repairing the Section 2
displayed bound at `main.tex:177–186`): for $f \in E_A$ with $|f(t)| \le K e^{At}$ on
$[0, \infty)$, $0 \le A < n$, $B := \frac{An}{n-A} < m$, and $x \ge 0$,
$$|(S_{m,j}(S_{n,j} f))(x)| \le K \left(1 + \left(\frac{n-A}{n}\right)^{j-1}
  \left(\frac{m-B}{m}\right)^{j-1} e^{\frac{Bm}{m-B} x}\right).$$ -/
theorem abs_szaszMirakjanDurrmeyer_comp_le {A n m : ℝ} (hA : 0 ≤ A) (hAn : A < n)
    (hAm : A * n / (n - A) < m) (j : ℤ) {f : ℝ → ℝ}
    (hf : f ∈ MeasureTheory.expGrowthSubmodule A)
    {K : ℝ} (hK : 0 < K) (hbound : ∀ t ≥ 0, |f t| ≤ K * Real.exp (A * t))
    {x : ℝ} (hx : 0 ≤ x) :
    let B : ℝ := A * n / (n - A)
    |szaszMirakjanDurrmeyer m j (szaszMirakjanDurrmeyer n j f) x| ≤
      K * (1 + ((n - A) / n) ^ (j - 1) * ((m - B) / m) ^ (j - 1) *
        Real.exp (B * m / (m - B) * x)) := by
  intro B
  have hn : 0 < n := hA.trans_lt hAn
  have hsub : 0 < n - A := sub_pos.mpr hAn
  have hB : 0 ≤ B := div_nonneg (mul_nonneg hA hn.le) hsub.le
  have hm : 0 < m := hB.trans_lt hAm
  let M : ℝ := m * n / (m + n)
  have hAM : A < M := by
    dsimp [M]; rw [lt_div_iff₀ (add_pos hm hn)]; linarith [(div_lt_iff₀ hsub).mp hAm]
  have hM : 0 < M := hA.trans_lt hAM
  have hsubM : 0 < M - A := sub_pos.mpr hAM
  have hratio : (M - A) / M = ((n - A) / n) * ((m - B) / m) := by
    dsimp [M, B]
    field_simp [hn.ne', hm.ne', hsub.ne', (add_pos hm hn).ne']
    ring
  have hexp_rate : A * M / (M - A) = B * m / (m - B) := by
    have hsubB : 0 < m - B := sub_pos.mpr hAm
    rw [div_eq_div_iff hsubM.ne' hsubB.ne']
    dsimp [M, B]
    field_simp [hsub.ne', (add_pos hm hn).ne']
    ring
  rw [szaszMirakjanDurrmeyer_comp hA hAn hAm j hf x]
  have hle := abs_szaszMirakjanDurrmeyer_le hA hAM j hf hK hbound hx
  rw [hratio, mul_zpow, hexp_rate] at hle
  exact hle

/-- **Case-1 counterexample to Section 2 displayed bound (`main.tex:177–186`)**: at $A = 1$,
$n = 2$, $m = 3$, $j = 0$, $f = \exp \in E_1$ (even with unit growth constant $K = 1$,
$|f(t)| \le 1 \cdot e^t$), and $x = 1 \ge 0$, $|(S_{3,0}(S_{2,0} \exp))(1)| = 6 e^6$ strictly
exceeds the literal source bound $1 + 6 e^3$. -/
theorem comp_bound_counterexample :
    (0 : ℝ) ≤ 1 ∧ (1 : ℝ) < 2 ∧ (1 * 2 / (2 - 1) : ℝ) < 3 ∧
    Real.exp ∈ MeasureTheory.expGrowthSubmodule 1 ∧
    (∀ t ≥ 0, |Real.exp t| ≤ (1 : ℝ) * Real.exp (1 * t)) ∧
    1 + ((2 - 1) / 2 : ℝ) ^ ((0 : ℤ) - 1) *
        ((3 - 1 * 2 / (2 - 1)) / 3 : ℝ) ^ ((0 : ℤ) - 1) *
        Real.exp (1 * 3 / (3 - 1 * 2 / (2 - 1)) * 1) <
      |szaszMirakjanDurrmeyer 3 0 (szaszMirakjanDurrmeyer 2 0 Real.exp) 1| := by
  have hexp_mem : Real.exp ∈ MeasureTheory.expGrowthSubmodule 1 := by
    simpa only [one_mul] using MeasureTheory.exp_mem_expGrowthSubmodule (1 : ℝ)
  refine ⟨by norm_num, by norm_num, by norm_num, hexp_mem,
    fun t _ ↦ by rw [abs_of_pos (Real.exp_pos t), one_mul, one_mul], ?_⟩
  rw [szaszMirakjanDurrmeyer_comp (by norm_num) (by norm_num) (by norm_num) 0 hexp_mem 1,
    szaszMirakjanDurrmeyer_zero_eq_szaszDurrmeyer (by norm_num) (by norm_num) hexp_mem]
  have hval : MeasureTheory.szaszDurrmeyer (3 * 2 / (3 + 2)) Real.exp 1 = 6 * Real.exp 6 := by
    have he := MeasureTheory.szaszDurrmeyer_exp (α := 1) (n := 3 * 2 / (3 + 2))
      (by norm_num) (by norm_num) 1
    simp only [one_mul] at he
    rw [he]
    norm_num
  rw [hval, abs_of_pos (by positivity)]
  have hrhs : 1 + ((2 - 1) / 2 : ℝ) ^ ((0 : ℤ) - 1) *
      ((3 - 1 * 2 / (2 - 1)) / 3 : ℝ) ^ ((0 : ℤ) - 1) *
      Real.exp (1 * 3 / (3 - 1 * 2 / (2 - 1)) * 1) = 1 + 6 * Real.exp 3 := by
    norm_num
  rw [hrhs]
  have h3gt : (4 : ℝ) < Real.exp 3 := by
    linarith [Real.add_one_lt_exp (by norm_num : (3 : ℝ) ≠ 0)]
  have h6 : Real.exp 6 = Real.exp 3 * Real.exp 3 := by
    rw [show (6 : ℝ) = 3 + 3 by norm_num, Real.exp_add]
  nlinarith

/-- Commutativity of $S_{n,j}$ ($A \ge 0$, $n, m > 2A$, $f \in E_A$):
$S_{m,j}(S_{n,j} f) = S_{n,j}(S_{m,j} f)$. -/
theorem szaszMirakjanDurrmeyer_comm {A n m : ℝ} (hA : 0 ≤ A) (h2An : 2 * A < n)
    (h2Am : 2 * A < m) (j : ℤ) {f : ℝ → ℝ}
    (hf : f ∈ MeasureTheory.expGrowthSubmodule A) :
    szaszMirakjanDurrmeyer m j (szaszMirakjanDurrmeyer n j f) =
      szaszMirakjanDurrmeyer n j (szaszMirakjanDurrmeyer m j f) := by
  have ⟨hAn, hAm⟩ : A < n ∧ A < m := ⟨by linarith, by linarith⟩
  rw [szaszMirakjanDurrmeyer_comp_eq hA hAn (((div_le_iff₀ (sub_pos.mpr hAn)).mpr
      (by nlinarith)).trans_lt h2Am) j hf,
    szaszMirakjanDurrmeyer_comp_eq hA hAm (((div_le_iff₀ (sub_pos.mpr hAm)).mpr
      (by nlinarith)).trans_lt h2An) j hf, show m * n / (m + n) = n * m / (n + m) by ring]

/-- Iterate formula $S_{m,j}^l f = S_{m/l, j} f$ ($A \ge 0$, $1 \le l$, $l A < m$). -/
theorem szaszMirakjanDurrmeyer_iterate {A m : ℝ} (hA : 0 ≤ A) {l : ℕ} (hl : 1 ≤ l)
    (hlA : (l : ℝ) * A < m) (j : ℤ) {f : ℝ → ℝ}
    (hf : f ∈ MeasureTheory.expGrowthSubmodule A) :
    (szaszMirakjanDurrmeyer m j)^[l] f = szaszMirakjanDurrmeyer (m / (l : ℝ)) j f := by
  induction l with
  | zero => omega
  | succ l ih =>
    rcases Nat.eq_zero_or_pos l with rfl | hl_pos
    · simp
    · have hl_r : (0 : ℝ) < l := Nat.cast_pos.mpr hl_pos
      have hm : 0 < m := lt_of_le_of_lt (by positivity) hlA
      have hAl : A < m / (l : ℝ) := (lt_div_iff₀ hl_r).mpr
        (lt_of_le_of_lt (by push_cast; nlinarith) hlA)
      have hAm : A * (m / (l : ℝ)) / (m / (l : ℝ) - A) < m := by
        rw [div_lt_iff₀ (sub_pos.mpr hAl), show A * (m / (l : ℝ)) = m * A / (l : ℝ) by ring,
          show m * (m / (l : ℝ) - A) = m * (m - (l : ℝ) * A) / (l : ℝ) by field_simp [hl_r.ne'],
          div_lt_div_iff_of_pos_right hl_r]
        nlinarith [(by simpa [Nat.cast_add, Nat.cast_one] using hlA : ((l : ℝ) + 1) * A < m)]
      rw [iterate_succ_apply', ih hl_pos (lt_of_le_of_lt (by push_cast; nlinarith) hlA),
        szaszMirakjanDurrmeyer_comp_eq hA hAl hAm j hf]
      congr 1; rw [show m + m / (l : ℝ) = m * ((l : ℝ) + 1) / (l : ℝ) by field_simp [hl_r.ne']]
      push_cast; field_simp [hl_r.ne', show (l : ℝ) + 1 ≠ 0 by positivity, hm.ne']

/-- Growth preservation under iterates of $S_{m,j}$ ($A \ge 0$, $l A < m$, $f \in E_A$). -/
theorem szaszMirakjanDurrmeyer_iterate_mem_expGrowthSubmodule {A m : ℝ} (hA : 0 ≤ A) {l : ℕ}
    (hlA : (l : ℝ) * A < m) (j : ℤ) {f : ℝ → ℝ}
    (hf : f ∈ MeasureTheory.expGrowthSubmodule A) :
    (szaszMirakjanDurrmeyer m j)^[l] f ∈
      MeasureTheory.expGrowthSubmodule (A * m / (m - (l : ℝ) * A)) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl_pos
  · simpa [(by simpa using hlA : 0 < m).ne'] using hf
  · have hl_r : (0 : ℝ) < l := Nat.cast_pos.mpr hl_pos
    have hmem := szaszMirakjanDurrmeyer_mem_expGrowthSubmodule hA
      ((lt_div_iff₀ hl_r).mpr (by simpa [mul_comm] using hlA)) j hf
    rw [show A * (m / (l : ℝ)) / (m / (l : ℝ) - A) = A * m / (m - (l : ℝ) * A) by
      field_simp [hl_r.ne']] at hmem
    rwa [szaszMirakjanDurrmeyer_iterate hA hl_pos hlA j hf]

/-- Binomial expansion of $(I - S_{n,j})^k f$ ($A \ge 0$, $k A < n$, $f \in E_A$). -/
theorem szaszMirakjanDurrmeyer_sub_iterate_eq {A n : ℝ} (hA : 0 ≤ A) {k : ℕ}
    (hkA : (k : ℝ) * A < n) (j : ℤ) {f : ℝ → ℝ}
    (hf : f ∈ MeasureTheory.expGrowthSubmodule A) :
    (fun g ↦ g - szaszMirakjanDurrmeyer n j g)^[k] f =
      ∑ i ∈ Finset.range (k + 1),
        ((-1 : ℝ) ^ i * (k.choose i : ℝ)) • ((szaszMirakjanDurrmeyer n j)^[i] f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hn : 0 < n := lt_of_le_of_lt (by positivity) hkA
    have hkA_prev : (k : ℝ) * A < n := lt_of_le_of_lt (by push_cast; nlinarith) hkA
    have hsub_k := sub_pos.mpr hkA_prev; let B := A * n / (n - (k : ℝ) * A)
    have hB : 0 ≤ B := div_nonneg (mul_nonneg hA hn.le) hsub_k.le
    have hBn : B < n := by
      dsimp [B]; rw [div_lt_iff₀ hsub_k]
      nlinarith [(by simpa [Nat.cast_add, Nat.cast_one] using hkA : ((k : ℝ) + 1) * A < n)]
    have hterm_mem : ∀ i ∈ Finset.range (k + 1),
        ((-1 : ℝ) ^ i * (k.choose i : ℝ)) • ((szaszMirakjanDurrmeyer n j)^[i] f) ∈
          expGrowthSubmodule B := fun i hi ↦ by
      have hle : (i : ℝ) * A ≤ (k : ℝ) * A := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) hA
      have hiA : (i : ℝ) * A < n := hle.trans_lt hkA_prev
      have hmono : A * n / (n - (i : ℝ) * A) ≤ B := by
        dsimp [B]; rw [div_le_div_iff₀ (sub_pos.mpr hiA) hsub_k]; nlinarith [mul_nonneg hA hn.le]
      exact (expGrowthSubmodule B).smul_mem _ (expGrowthSubmodule_mono hmono
        (szaszMirakjanDurrmeyer_iterate_mem_expGrowthSubmodule hA hiA j hf))
    rw [iterate_succ_apply', ih hkA_prev]; ext x; simp only [Pi.sub_apply]
    rw [szaszMirakjanDurrmeyer_sum (Finset.range (k + 1)) hB hBn j hterm_mem x]
    have hsmul (i : ℕ) : szaszMirakjanDurrmeyer n j
        (((-1 : ℝ) ^ i * (k.choose i : ℝ)) • ((szaszMirakjanDurrmeyer n j)^[i] f)) x =
        ((-1 : ℝ) ^ i * (k.choose i : ℝ)) * ((szaszMirakjanDurrmeyer n j)^[i + 1] f x) := by
      rw [szaszMirakjanDurrmeyer_smul, iterate_succ_apply']
    simp_rw [hsmul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [pow_zero, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, mul_one,
      iterate_zero, id_eq]
    have hdiff : (∑ i ∈ Finset.range k, ((-1 : ℝ) ^ (i + 1) * (k.choose (i + 1) : ℝ)) *
          ((szaszMirakjanDurrmeyer n j)^[i + 1] f x)) - (∑ i ∈ Finset.range k,
          ((-1 : ℝ) ^ i * (k.choose i : ℝ)) * ((szaszMirakjanDurrmeyer n j)^[i + 1] f x)) =
        ∑ i ∈ Finset.range k, ((-1 : ℝ) ^ (i + 1) * ((k + 1).choose (i + 1) : ℝ)) *
          ((szaszMirakjanDurrmeyer n j)^[i + 1] f x) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.choose_succ_succ, pow_succ]; push_cast; ring
    rw [pow_succ]; linarith [hdiff]

/-- Iterative linear combination identity in iterate form ($A \ge 0$, $(m+1)A < n$). -/
theorem szaszMirakjanDurrmeyer_iterated_combo_iterate {A n : ℝ} (hA : 0 ≤ A) {m : ℕ}
    (hmA : ((m : ℝ) + 1) * A < n) (j : ℤ) {f : ℝ → ℝ}
    (hf : f ∈ MeasureTheory.expGrowthSubmodule A) :
    f - (fun g ↦ g - szaszMirakjanDurrmeyer n j g)^[m + 1] f =
      ∑ i ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ i * ((m + 1).choose (i + 1) : ℝ)) •
          ((szaszMirakjanDurrmeyer n j)^[i + 1] f) := by
  rw [szaszMirakjanDurrmeyer_sub_iterate_eq hA (by simpa [Nat.cast_add, Nat.cast_one] using hmA)
      j hf, Finset.sum_range_succ']
  ext x; simp only [Pi.sub_apply, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, iterate_zero, id_eq, one_mul]
  rw [add_comm _ (f x), sub_add_eq_sub_sub, sub_self, zero_sub, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ]; ring

/-- Iterative linear combination identity: for $A \ge 0$, $m \in \mathbb{N}$, $(m + 1) A < n$,
and $f \in E_A$,
$f - (I - S_{n,j})^{m+1} f = \sum_{i=0}^m (-1)^i \binom{m+1}{i+1} S_{n/(i+1), j} f$. -/
theorem szaszMirakjanDurrmeyer_iterated_combo {A n : ℝ} (hA : 0 ≤ A) {m : ℕ}
    (hmA : ((m : ℝ) + 1) * A < n) (j : ℤ) {f : ℝ → ℝ}
    (hf : f ∈ MeasureTheory.expGrowthSubmodule A) :
    f - (fun g ↦ g - szaszMirakjanDurrmeyer n j g)^[m + 1] f =
      ∑ i ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ i * ((m + 1).choose (i + 1) : ℝ)) •
          szaszMirakjanDurrmeyer (n / ((i : ℝ) + 1)) j f := by
  rw [szaszMirakjanDurrmeyer_iterated_combo_iterate hA hmA j hf]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiA : ((i + 1 : ℕ) : ℝ) * A < n := lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))) hA)
    (by simpa [Nat.cast_add, Nat.cast_one] using hmA)
  rw [szaszMirakjanDurrmeyer_iterate hA (Nat.succ_pos i) hiA j hf]; push_cast; rfl

end MainResults

end Papers.arxiv_2407_21722
