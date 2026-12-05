module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews and Mohamed El Bachraoui,
   "Identities involving partitions with distinct even parts and $4$-regular partitions",
   arXiv:2410.02738 (v1), https://arxiv.org/abs/2410.02738v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.Summation

/-!
# Analytic $q$-Series Identities for Restricted Partitions

Analytic $q$-series summations and double-series transformations over the open complex unit disk
$\lVert q \rVert < 1$ relating generating functions of restricted partitions with distinct even
parts (`DE1`, `DE2`, `DE3`) to $4$-regular infinite $q$-Pochhammer products.

## Main declarations

* `QSeries.hasSum_help_id_1`, `QSeries.tsum_help_id_1`: auxiliary summation identity for
  $\sum_{n=0}^\infty q^{2n} (q^{4n+4}; q^4)_\infty (q; q)_{2n}$.
* `QSeries.hasSum_de1_qSeries`, `QSeries.tsum_main_id_1`: generating-function identity for
  partitions with distinct even parts and odd largest part (`DE1`).
* `QSeries.hasSum_help_id_2`, `QSeries.tsum_help_id_2`: auxiliary summation identity for
  $\sum_{n=0}^\infty q^{2n} (q^{4n+4}; q^4)_\infty (q; q)_{2n+1}$.
* `QSeries.hasSum_de2_qSeries`, `QSeries.tsum_main_id_2`: generating-function identity for
  partitions with distinct even parts whose largest part is odd and repeated (`DE2`).
* `QSeries.hasSum_help_id_3`, `QSeries.tsum_help_id_3`: auxiliary summation identity for
  $\sum_{n=0}^\infty q^{4n+1} (q^{4n+4}; q^4)_\infty (q; q)_{2n}$.
* `QSeries.hasSum_de3_qSeries`, `QSeries.tsum_main_id_3`: generating-function identity for
  partitions with distinct even parts whose largest part is odd and unique (`DE3`).

## Source correspondence

* `main.tex` (`arXiv:2410.02738v1`, Sections 2–5):
  - `\label{thm main-1}`, `\label{help id-1}`: `QSeries.hasSum_help_id_1`,
    `QSeries.tsum_help_id_1`.
  - `\label{thm main-1}`, `\label{main id-1}`: `QSeries.hasSum_de1_qSeries`,
    `QSeries.tsum_main_id_1`.
  - `\label{thm main-2}`, `\label{help id-2}`: `QSeries.hasSum_help_id_2`,
    `QSeries.tsum_help_id_2`.
  - `\label{thm main-2}`, `\label{main-id-2}`: `QSeries.hasSum_de2_qSeries`,
    `QSeries.tsum_main_id_2`.
  - `\label{thm main-3}`, `\label{help id-3}`: `QSeries.hasSum_help_id_3`,
    `QSeries.tsum_help_id_3`.
  - `\label{thm main-3}`, `\label{main-id-3}`: `QSeries.hasSum_de3_qSeries`,
    `QSeries.tsum_main_id_3`.
-/

@[expose] public section

namespace Papers.arxiv_2410_02738

namespace QSeries

/-! ### Private analytic, algebraic, and double-series helper lemmas -/

private lemma norm_pow_lt_one_of_pos {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 0 < k) :
    ‖q ^ k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hk.ne'

private lemma one_add_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : 1 + q ≠ 0 := by
  intro h
  have h1 : q = -1 := eq_neg_of_add_eq_zero_right h
  rw [h1, norm_neg, norm_one] at hq
  exact lt_irrefl 1 hq

private lemma one_add_cube_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : 1 + q ^ 3 ≠ 0 :=
  one_add_ne_zero (norm_pow_lt_one_of_pos hq (k := 3) (by omega))

private lemma one_sub_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : 1 - q ≠ 0 := by
  intro h
  have h1 : q = 1 := (sub_eq_zero.mp h).symm
  rw [h1, norm_one] at hq
  exact lt_irrefl 1 hq

private lemma qPochhammerInf_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {a b : ℕ} (ha : 0 < a)
    (hb : 0 < b) : TauCeti.qPochhammerInf (q ^ a) (q ^ b) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one_of_pos hq hb)
    (norm_pow_lt_one_of_pos hq ha)

private lemma qPochhammerInf_neg_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {a b : ℕ} (ha : 0 < a)
    (hb : 0 < b) : TauCeti.qPochhammerInf (-q ^ a) (q ^ b) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one_of_pos hq hb)
    (by simpa only [norm_neg] using norm_pow_lt_one_of_pos hq ha)

private lemma qPochhammer_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (n : ℕ) : TauCeti.qPochhammer (q ^ a) (q ^ b) n ≠ 0 := by
  have hinf := qPochhammerInf_pow_ne_zero hq ha hb
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul (norm_pow_lt_one_of_pos hq hb) (q ^ a) n] at hinf
  exact left_ne_zero_of_mul hinf

private lemma qPochhammer_neg_sq_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n ≠ 0 := by
  have hinf := qPochhammerInf_neg_pow_ne_zero hq (a := 2) (b := 2) (by omega) (by omega)
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul (norm_pow_lt_one_of_pos hq (k := 2) (by omega))
    (-q ^ 2) n] at hinf
  exact left_ne_zero_of_mul hinf

private lemma qPochhammerInf_four_self_eq {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) := by
  have h := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 2)
    (norm_pow_lt_one_of_pos hq (k := 2) (by omega))
  rwa [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h

private lemma qPochhammerInf_self_split {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q =
      TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  simpa only [sq] using QCalculus.qPochhammerInf_eq_mul_even_odd q hq

private lemma qPochhammerInf_pow_four_shift {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) =
      TauCeti.qPochhammer (q ^ 4) (q ^ 4) n * TauCeti.qPochhammerInf (q ^ (4 * n + 4)) (q ^ 4) := by
  have h := TauCeti.qPochhammerInf_eq_qPochhammer_mul
    (norm_pow_lt_one_of_pos hq (k := 4) (by omega)) (q ^ 4) n
  rwa [show q ^ 4 * (q ^ 4) ^ n = q ^ (4 * n + 4) by
    rw [← pow_mul, ← pow_add]; congr 1; omega] at h

private lemma qPochhammer_four_eq_mul_neg_sq (q : ℂ) (n : ℕ) :
    TauCeti.qPochhammer (q ^ 4) (q ^ 4) n =
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) n * TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n := by
  have h := QCalculus.qPochhammer_sq_sq (q ^ 2) (q ^ 2) n
  rwa [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h

private lemma qPochhammer_self_two_mul_eq (q : ℂ) (n : ℕ) :
    TauCeti.qPochhammer q q (2 * n) =
      TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n := by
  simpa only [sq] using QCalculus.qPochhammer_two_mul q q n

private lemma qPochhammer_self_two_mul_add_one_eq (q : ℂ) (n : ℕ) :
    TauCeti.qPochhammer q q (2 * n + 1) =
      TauCeti.qPochhammer q (q ^ 2) (n + 1) * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n := by
  rw [QCalculus.qPochhammer_two_mul_add_one, TauCeti.qPochhammer_succ_left q (q ^ 2) n, ← sq]
  ring

private lemma qPochhammer_self_two_mul_add_one_cube (q : ℂ) (n : ℕ) :
    TauCeti.qPochhammer q q (2 * n + 1) =
      (1 - q) * TauCeti.qPochhammer (q ^ 3) (q ^ 2) n *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) n := by
  rw [QCalculus.qPochhammer_two_mul_add_one, ← sq, show q * q ^ 2 = q ^ 3 by ring]
  ring

private lemma ratio_two_mul_eq {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    TauCeti.qPochhammer q q (2 * n) / TauCeti.qPochhammer (q ^ 4) (q ^ 4) n =
      TauCeti.qPochhammer q (q ^ 2) n / TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n := by
  have h2 := qPochhammer_pow_ne_zero hq (a := 2) (b := 2) (by omega) (by omega) n
  have hneg := qPochhammer_neg_sq_ne_zero hq n
  rw [qPochhammer_self_two_mul_eq, qPochhammer_four_eq_mul_neg_sq]
  field_simp [h2, hneg]

private lemma ratio_four_div_two_mul_eq {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) :
    TauCeti.qPochhammer (q ^ 4) (q ^ 4) m / TauCeti.qPochhammer q q (2 * m) =
      TauCeti.qPochhammer (-q ^ 2) (q ^ 2) m / TauCeti.qPochhammer q (q ^ 2) m := by
  have h1 : TauCeti.qPochhammer q (q ^ 2) m ≠ 0 := by
    have h := qPochhammer_pow_ne_zero hq (a := 1) (b := 2) (by omega) (by omega) m
    rwa [pow_one] at h
  have h2 := qPochhammer_pow_ne_zero hq (a := 2) (b := 2) (by omega) (by omega) m
  rw [qPochhammer_four_eq_mul_neg_sq, qPochhammer_self_two_mul_eq]
  field_simp [h1, h2]

private lemma ratio_four_div_two_mul_add_one_eq {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) :
    TauCeti.qPochhammer (q ^ 4) (q ^ 4) m / TauCeti.qPochhammer q q (2 * m + 1) =
      TauCeti.qPochhammer (-q ^ 2) (q ^ 2) m / TauCeti.qPochhammer q (q ^ 2) (m + 1) := by
  have h1 : TauCeti.qPochhammer q (q ^ 2) (m + 1) ≠ 0 := by
    have h := qPochhammer_pow_ne_zero hq (a := 1) (b := 2) (by omega) (by omega) (m + 1)
    rwa [pow_one] at h
  have h2 := qPochhammer_pow_ne_zero hq (a := 2) (b := 2) (by omega) (by omega) m
  rw [qPochhammer_four_eq_mul_neg_sq, qPochhammer_self_two_mul_add_one_eq]
  field_simp [h1, h2]

private lemma ratio_sq_four_div_two_mul_eq {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) :
    TauCeti.qPochhammer (q ^ 2) (q ^ 4) m / TauCeti.qPochhammer q q (2 * m) =
      TauCeti.qPochhammer (-q) (q ^ 2) m / TauCeti.qPochhammer (q ^ 2) (q ^ 2) m := by
  have h1 : TauCeti.qPochhammer q (q ^ 2) m ≠ 0 := by
    have h := qPochhammer_pow_ne_zero hq (a := 1) (b := 2) (by omega) (by omega) m
    rwa [pow_one] at h
  have h2 := qPochhammer_pow_ne_zero hq (a := 2) (b := 2) (by omega) (by omega) m
  have hsq : TauCeti.qPochhammer (q ^ 2) (q ^ 4) m =
      TauCeti.qPochhammer q (q ^ 2) m * TauCeti.qPochhammer (-q) (q ^ 2) m := by
    have h := QCalculus.qPochhammer_sq_sq q (q ^ 2) m
    rwa [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h
  rw [hsq, qPochhammer_self_two_mul_eq]
  field_simp [h1, h2]

private lemma ratio_six_four_div_two_mul_add_one_eq {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) :
    TauCeti.qPochhammer (q ^ 6) (q ^ 4) m / TauCeti.qPochhammer q q (2 * m + 1) =
      TauCeti.qPochhammer (-q ^ 3) (q ^ 2) m /
        ((1 - q) * TauCeti.qPochhammer (q ^ 2) (q ^ 2) m) := by
  have h1q := one_sub_ne_zero hq
  have h3 := qPochhammer_pow_ne_zero hq (a := 3) (b := 2) (by omega) (by omega) m
  have h2 := qPochhammer_pow_ne_zero hq (a := 2) (b := 2) (by omega) (by omega) m
  have hsq : TauCeti.qPochhammer (q ^ 6) (q ^ 4) m =
      TauCeti.qPochhammer (q ^ 3) (q ^ 2) m * TauCeti.qPochhammer (-q ^ 3) (q ^ 2) m := by
    have h := QCalculus.qPochhammer_sq_sq (q ^ 3) (q ^ 2) m
    rwa [show (q ^ 3) ^ 2 = q ^ 6 by ring, show (q ^ 2) ^ 2 = q ^ 4 by ring] at h
  rw [hsq, qPochhammer_self_two_mul_add_one_cube]
  field_simp [h1q, h3, h2]

private lemma exists_bound_inv_qPochhammer {a q : ℂ} (hq : ‖q‖ < 1)
    (ha : TauCeti.qPochhammerInf a q ≠ 0) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, ‖(TauCeti.qPochhammer a q n)⁻¹‖ ≤ C := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (((TauCeti.tendsto_qPochhammer hq a).inv₀ ha).eventually
      (Metric.ball_mem_nhds (TauCeti.qPochhammerInf a q)⁻¹ one_pos))
  let M : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    fun n ↦ ‖(TauCeti.qPochhammer a q n)⁻¹‖
  refine ⟨max M (‖(TauCeti.qPochhammerInf a q)⁻¹‖ + 1) + 1, by positivity, fun n ↦ ?_⟩
  by_cases hn : n < N + 1
  · linarith [Finset.le_sup' (f := fun j ↦ ‖(TauCeti.qPochhammer a q j)⁻¹‖)
      (Finset.mem_range.mpr hn), le_max_left M (‖(TauCeti.qPochhammerInf a q)⁻¹‖ + 1)]
  · have hball := hN n (by omega)
    rw [dist_eq_norm] at hball
    linarith [norm_le_norm_sub_add (TauCeti.qPochhammer a q n)⁻¹ (TauCeti.qPochhammerInf a q)⁻¹,
      le_max_right M (‖(TauCeti.qPochhammerInf a q)⁻¹‖ + 1)]

private lemma summable_de_series {q : ℂ} (hq : ‖q‖ < 1) {r : ℕ} (hr : 0 < r) (c : ℕ)
    (a : ℂ) {b : ℂ} (hb : TauCeti.qPochhammerInf b (q ^ 2) ≠ 0) (k : ℕ) :
    Summable fun m : ℕ ↦
      TauCeti.qPochhammer a (q ^ 2) m * q ^ (r * m + c) /
        TauCeti.qPochhammer b (q ^ 2) (m + k) := by
  have hq2 := norm_pow_lt_one_of_pos hq (k := 2) (by omega)
  have hqr := norm_pow_lt_one_of_pos hq hr
  obtain ⟨C, hC_pos, hC⟩ := exists_bound_inv_qPochhammer hq2 hb
  set B : ℝ := Real.exp (‖a‖ / (1 - ‖q ^ 2‖)) * ‖q ^ c‖ * C
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg (q ^ r)) hqr).mul_left B) fun m ↦ ?_
  rw [div_eq_mul_inv, pow_add, pow_mul, norm_mul, norm_mul, norm_mul, norm_pow (q ^ r)]
  have h1 := QCalculus.norm_qPochhammer_le_exp a hq2 m
  have h2 := hC (m + k)
  exact (show ‖TauCeti.qPochhammer a (q ^ 2) m‖ * (‖q ^ r‖ ^ m * ‖q ^ c‖) *
        ‖(TauCeti.qPochhammer b (q ^ 2) (m + k))⁻¹‖ ≤
      Real.exp (‖a‖ / (1 - ‖q ^ 2‖)) * (‖q ^ r‖ ^ m * ‖q ^ c‖) * C by gcongr).trans_eq
    (by dsimp only [B]; ring)

private lemma summable_double_transform_rhs {q : ℂ} (hq : ‖q‖ < 1) (r : ℕ) {s : ℕ}
    (hs : 1 ≤ s) :
    Summable fun m : ℕ ↦
      q ^ (s * m) /
        (TauCeti.qPochhammer q q m * TauCeti.qPochhammerInf (q ^ (2 * m + r)) (q ^ 4)) := by
  have hqs := norm_pow_lt_one_of_pos hq (k := s) (by omega)
  have hq4 := norm_pow_lt_one_of_pos hq (k := 4) (by omega)
  obtain ⟨C1, hC1_pos, hC1⟩ := exists_bound_inv_qPochhammer hq
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
  have hlim : Filter.Tendsto (fun m : ℕ ↦ (TauCeti.qPochhammerInf (q ^ (2 * m + r)) (q ^ 4))⁻¹)
      Filter.atTop (nhds 1) := by
    have hw : Filter.Tendsto (fun m : ℕ ↦ q ^ (2 * m + r)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun m : ℕ ↦ (q ^ 2) ^ m * q ^ r) Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
          (norm_pow_lt_one_of_pos hq (k := 2) (by omega))).mul_const (q ^ r)
      exact h1.congr fun m ↦ by rw [← pow_mul, ← pow_add]
    simpa using (TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hq4 hw).inv₀ one_ne_zero
  refine Summable.of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one (norm_nonneg (q ^ s)) hqs).mul_left (C1 * 2)) ?_
  filter_upwards [hlim.eventually (Metric.ball_mem_nhds 1 one_pos)] with m hm
  rw [dist_eq_norm] at hm
  have hinv_le : ‖(TauCeti.qPochhammerInf (q ^ (2 * m + r)) (q ^ 4))⁻¹‖ ≤ 2 := by
    linarith [norm_le_norm_sub_add (TauCeti.qPochhammerInf (q ^ (2 * m + r)) (q ^ 4))⁻¹ 1,
      show ‖(1 : ℂ)‖ = 1 from norm_one]
  rw [div_eq_mul_inv, mul_inv, pow_mul, norm_mul, norm_mul, norm_pow (q ^ s)]
  have h1 := hC1 m
  exact (show ‖q ^ s‖ ^ m * (‖(TauCeti.qPochhammer q q m)⁻¹‖ *
        ‖(TauCeti.qPochhammerInf (q ^ (2 * m + r)) (q ^ 4))⁻¹‖) ≤
      ‖q ^ s‖ ^ m * (C1 * 2) by gcongr).trans_eq (by ring)

/-- Master double-series transformation exchanging the $q$-exponential summation indices for
parameters $r, s \ge 1$ and $\lVert q \rVert < 1$:
$$\sum_{n=0}^\infty \frac{(q; q)_{2n + s - 1} q^{r n}}{(q^4; q^4)_n}
  = (q; q)_\infty \sum_{m=0}^\infty \frac{q^{s m}}{(q; q)_m (q^{2m + r}; q^4)_\infty}.$$ -/
private lemma tsum_double_transform {q : ℂ} (hq : ‖q‖ < 1) {r s : ℕ} (hr : 1 ≤ r)
    (hs : 1 ≤ s) :
    (∑' n : ℕ, TauCeti.qPochhammer q q (2 * n + s - 1) * q ^ (r * n) /
        TauCeti.qPochhammer (q ^ 4) (q ^ 4) n) =
      TauCeti.qPochhammerInf q q *
        ∑' m : ℕ, q ^ (s * m) /
          (TauCeti.qPochhammer q q m * TauCeti.qPochhammerInf (q ^ (2 * m + r)) (q ^ 4)) := by
  have hq4 := norm_pow_lt_one_of_pos hq (k := 4) (by omega)
  have hqr := norm_pow_lt_one_of_pos hq (k := r) (by omega)
  have hqs := norm_pow_lt_one_of_pos hq (k := s) (by omega)
  let F : ℕ → ℕ → ℂ := fun n m ↦
    TauCeti.qPochhammerInf q q *
      (q ^ (r * n + (2 * n + s) * m) /
        (TauCeti.qPochhammer (q ^ 4) (q ^ 4) n * TauCeti.qPochhammer q q m))
  have hF_sum : Summable (Function.uncurry F) := by
    obtain ⟨C1, hC1_pos, hC1⟩ := exists_bound_inv_qPochhammer hq4
      (qPochhammerInf_pow_ne_zero hq (a := 4) (b := 4) (by omega) (by omega))
    obtain ⟨C2, hC2_pos, hC2⟩ := exists_bound_inv_qPochhammer hq
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
    have hgeom : Summable fun p : ℕ × ℕ ↦
        (‖TauCeti.qPochhammerInf q q‖ * C1 * ‖q ^ r‖ ^ p.1) * (C2 * ‖q ^ s‖ ^ p.2) :=
      ((summable_geometric_of_lt_one (norm_nonneg (q ^ r)) hqr).mul_left
        (‖TauCeti.qPochhammerInf q q‖ * C1)).mul_of_nonneg
        ((summable_geometric_of_lt_one (norm_nonneg (q ^ s)) hqs).mul_left C2)
        (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine Summable.of_norm_bounded hgeom fun p ↦ ?_
    change ‖F p.1 p.2‖ ≤ _
    dsimp only [F]
    rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_pow q]
    have hpow : ‖q‖ ^ (r * p.1 + (2 * p.1 + s) * p.2) ≤
        ‖q ^ r‖ ^ p.1 * ‖q ^ s‖ ^ p.2 := by
      rw [norm_pow, norm_pow, ← pow_mul, ← pow_mul, ← pow_add]
      exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
    have h1 := hC1 p.1
    have h2 := hC2 p.2
    exact (show ‖TauCeti.qPochhammerInf q q‖ *
        (‖q‖ ^ (r * p.1 + (2 * p.1 + s) * p.2) *
          (‖(TauCeti.qPochhammer (q ^ 4) (q ^ 4) p.1)⁻¹‖ *
            ‖(TauCeti.qPochhammer q q p.2)⁻¹‖)) ≤
        ‖TauCeti.qPochhammerInf q q‖ *
          ((‖q ^ r‖ ^ p.1 * ‖q ^ s‖ ^ p.2) * (C1 * C2)) by gcongr).trans_eq (by ring)
  have hrow : ∀ n : ℕ, (∑' m : ℕ, F n m) =
      TauCeti.qPochhammer q q (2 * n + s - 1) * q ^ (r * n) /
        TauCeti.qPochhammer (q ^ 4) (q ^ 4) n := fun n ↦ by
    have ht : ‖q ^ (2 * n + s)‖ < 1 := norm_pow_lt_one_of_pos hq (k := 2 * n + s) (by omega)
    have hpull : (∑' m : ℕ, F n m) =
        (TauCeti.qPochhammerInf q q * q ^ (r * n) /
          TauCeti.qPochhammer (q ^ 4) (q ^ 4) n) *
          (1 / TauCeti.qPochhammerInf (q ^ (2 * n + s)) q) := by
      rw [← QCalculus.tsum_inv_qPochhammer_mul_pow hq ht, ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      have hp : q ^ (r * n + (2 * n + s) * m) = q ^ (r * n) * (q ^ (2 * n + s)) ^ m := by
        rw [pow_add, pow_mul q (2 * n + s) m]
      dsimp only [F]
      rw [hp]
      ring
    have hsplit := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q (2 * n + s - 1)
    have hexp : q * q ^ (2 * n + s - 1) = q ^ (2 * n + s) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [hexp] at hsplit
    have hne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ht
    rw [hpull, hsplit]
    field_simp [hne, qPochhammer_pow_ne_zero hq (a := 4) (b := 4) (by omega) (by omega) n]
  have hcol : ∀ m : ℕ, (∑' n : ℕ, F n m) =
      TauCeti.qPochhammerInf q q *
        (q ^ (s * m) /
          (TauCeti.qPochhammer q q m * TauCeti.qPochhammerInf (q ^ (2 * m + r)) (q ^ 4))) :=
    fun m ↦ by
      have ht : ‖q ^ (2 * m + r)‖ < 1 := norm_pow_lt_one_of_pos hq (k := 2 * m + r) (by omega)
      calc
        (∑' n : ℕ, F n m)
            = (TauCeti.qPochhammerInf q q * (q ^ (s * m) / TauCeti.qPochhammer q q m)) *
                ∑' n : ℕ, (q ^ (2 * m + r)) ^ n / TauCeti.qPochhammer (q ^ 4) (q ^ 4) n := by
              rw [← tsum_mul_left]
              refine tsum_congr fun n ↦ ?_
              have hp : q ^ (r * n + (2 * n + s) * m) =
                  q ^ (s * m) * (q ^ (2 * m + r)) ^ n := by
                rw [← pow_mul, ← pow_add]
                congr 1
                ring
              dsimp only [F]
              rw [hp]
              ring
        _ = TauCeti.qPochhammerInf q q *
              (q ^ (s * m) /
                (TauCeti.qPochhammer q q m *
                  TauCeti.qPochhammerInf (q ^ (2 * m + r)) (q ^ 4))) := by
              rw [QCalculus.tsum_inv_qPochhammer_mul_pow hq4 ht]
              ring
  calc
    (∑' n : ℕ, TauCeti.qPochhammer q q (2 * n + s - 1) * q ^ (r * n) /
        TauCeti.qPochhammer (q ^ 4) (q ^ 4) n)
        = ∑' n : ℕ, ∑' m : ℕ, F n m := tsum_congr fun n ↦ (hrow n).symm
    _ = ∑' m : ℕ, ∑' n : ℕ, F n m := hF_sum.tsum_comm.symm
    _ = ∑' m : ℕ, TauCeti.qPochhammerInf q q *
          (q ^ (s * m) /
            (TauCeti.qPochhammer q q m * TauCeti.qPochhammerInf (q ^ (2 * m + r)) (q ^ 4))) :=
          tsum_congr hcol
    _ = TauCeti.qPochhammerInf q q *
          ∑' m : ℕ, q ^ (s * m) /
            (TauCeti.qPochhammer q q m * TauCeti.qPochhammerInf (q ^ (2 * m + r)) (q ^ 4)) :=
          tsum_mul_left

private lemma tsum_parity_split {q : ℂ} (hq : ‖q‖ < 1) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (∑' n : ℕ, TauCeti.qPochhammer q q (2 * n + s - 1) * q ^ (r * n) /
        TauCeti.qPochhammer (q ^ 4) (q ^ 4) n) =
      (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (q ^ r) (q ^ 4)) *
        (∑' m : ℕ, TauCeti.qPochhammer (q ^ r) (q ^ 4) m * q ^ (2 * s * m) /
          TauCeti.qPochhammer q q (2 * m)) +
      (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (q ^ (r + 2)) (q ^ 4)) *
        (∑' m : ℕ, TauCeti.qPochhammer (q ^ (r + 2)) (q ^ 4) m * q ^ (2 * s * m + s) /
          TauCeti.qPochhammer q q (2 * m + 1)) := by
  have hq4 := norm_pow_lt_one_of_pos hq (k := 4) (by omega)
  let g : ℕ → ℂ := fun m ↦
    q ^ (s * m) /
      (TauCeti.qPochhammer q q m * TauCeti.qPochhammerInf (q ^ (2 * m + r)) (q ^ 4))
  have hg_sum : Summable g := summable_double_transform_rhs hq r hs
  have hg_even : Summable fun m : ℕ ↦ g (2 * m) :=
    hg_sum.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have hg_odd : Summable fun m : ℕ ↦ g (2 * m + 1) :=
    hg_sum.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  have hsplit : (∑' m : ℕ, g m) = (∑' m : ℕ, g (2 * m)) + ∑' m : ℕ, g (2 * m + 1) :=
    (tsum_even_add_odd hg_even hg_odd).symm
  have heven_eq : (TauCeti.qPochhammerInf q q * ∑' m : ℕ, g (2 * m)) =
      (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (q ^ r) (q ^ 4)) *
        (∑' m : ℕ, TauCeti.qPochhammer (q ^ r) (q ^ 4) m * q ^ (2 * s * m) /
          TauCeti.qPochhammer q q (2 * m)) := by
    rw [div_mul_eq_mul_div,
      eq_div_iff (qPochhammerInf_pow_ne_zero hq (a := r) (b := 4) (by omega) (by omega)),
      mul_assoc, ← tsum_mul_right]
    congr 1
    refine tsum_congr fun m ↦ ?_
    have hsh := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq4 (q ^ r) m
    rw [show q ^ r * (q ^ 4) ^ m = q ^ (2 * (2 * m) + r) by
      rw [← pow_mul, ← pow_add]; congr 1; omega] at hsh
    have hne := qPochhammerInf_pow_ne_zero hq (a := 2 * (2 * m) + r) (b := 4) (by omega) (by omega)
    dsimp only [g]
    rw [hsh, show s * (2 * m) = 2 * s * m by ring]
    field_simp [hne, QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (2 * m)]
  have hodd_eq : (TauCeti.qPochhammerInf q q * ∑' m : ℕ, g (2 * m + 1)) =
      (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (q ^ (r + 2)) (q ^ 4)) *
        (∑' m : ℕ, TauCeti.qPochhammer (q ^ (r + 2)) (q ^ 4) m * q ^ (2 * s * m + s) /
          TauCeti.qPochhammer q q (2 * m + 1)) := by
    rw [div_mul_eq_mul_div,
      eq_div_iff (qPochhammerInf_pow_ne_zero hq (a := r + 2) (b := 4) (by omega) (by omega)),
      mul_assoc, ← tsum_mul_right]
    congr 1
    refine tsum_congr fun m ↦ ?_
    have hsh := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq4 (q ^ (r + 2)) m
    rw [show q ^ (r + 2) * (q ^ 4) ^ m = q ^ (2 * (2 * m + 1) + r) by
      rw [← pow_mul, ← pow_add]; congr 1; omega] at hsh
    have hne := qPochhammerInf_pow_ne_zero hq (a := 2 * (2 * m + 1) + r) (b := 4)
      (by omega) (by omega)
    dsimp only [g]
    rw [hsh, show s * (2 * m + 1) = 2 * s * m + s by ring]
    field_simp [hne, QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (2 * m + 1)]
  rw [tsum_double_transform hq hr hs]
  change TauCeti.qPochhammerInf q q * (∑' m : ℕ, g m) = _
  rw [hsplit, mul_add, heven_eq, hodd_eq]

/-! ### Section 3: Auxiliary and main identities for `DE1` -/

/-- Auxiliary $q$-series summation identity (`HasSum` form): for $\lVert q \rVert < 1$ in
$\mathbb{C}$,
$$\sum_{n=0}^\infty q^{2n} (q^{4n+4}; q^4)_\infty (q; q)_{2n}
  = \frac{2 (q^4; q^4)_\infty}{1 + q} - \frac{(q; q)_\infty}{1 + q}.$$ -/
theorem hasSum_help_id_1 {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ q ^ (2 * n) * TauCeti.qPochhammerInf (q ^ (4 * n + 4)) (q ^ 4) *
        TauCeti.qPochhammer q q (2 * n))
      (2 * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / (1 + q) -
        TauCeti.qPochhammerInf q q / (1 + q)) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hsum : HasSum (fun n : ℕ ↦ (0 : ℂ) ^ (2 * n) *
        TauCeti.qPochhammerInf ((0 : ℂ) ^ (4 * n + 4)) ((0 : ℂ) ^ 4) *
        TauCeti.qPochhammer (0 : ℂ) 0 (2 * n)) 1 :=
      (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun n ↦ by
        cases n with
        | zero => simp
        | succ n => simp [zero_pow (by omega : 2 * (n + 1) ≠ 0)]
    convert hsum using 1
    simp
    norm_num
  · have hq2 := norm_pow_lt_one_of_pos hq (k := 2) (by omega)
    have hb0 : -q ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hq0)
    have h1q := one_add_ne_zero hq
    have hab : q * q ^ 2 ≠ -q ^ 2 := by
      intro h
      have h' : q ^ 2 * (1 + q) = 0 := by linear_combination h
      exact (mul_ne_zero (pow_ne_zero 2 hq0) h1q) h'
    have hb_inf := qPochhammerInf_neg_pow_ne_zero hq (a := 2) (b := 2) (by omega) (by omega)
    have hasv := (QCalculus.hasSum_andrewsSubbaraoVidyasagar
      (a := q) (b := -q ^ 2) (q := q ^ 2) hq2 hb0 hab hb_inf).mul_left
      (TauCeti.qPochhammerInf (q ^ 4) (q ^ 4))
    have hterm : ∀ n : ℕ,
        q ^ (2 * n) * TauCeti.qPochhammerInf (q ^ (4 * n + 4)) (q ^ 4) *
          TauCeti.qPochhammer q q (2 * n) =
        TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) *
          (TauCeti.qPochhammer q (q ^ 2) n / TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n *
            (q ^ 2) ^ n) := fun n ↦ by
      rw [← ratio_two_mul_eq hq n, qPochhammerInf_pow_four_shift hq n, ← pow_mul]
      field_simp [qPochhammer_pow_ne_zero hq (a := 4) (b := 4) (by omega) (by omega) n]
    have hval : TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) *
        (q ^ 2 * TauCeti.qPochhammerInf q (q ^ 2) /
          (-q ^ 2 * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) * (1 - q * q ^ 2 / (-q ^ 2))) +
          (1 - q ^ 2 / (-q ^ 2)) / (1 - q * q ^ 2 / (-q ^ 2))) =
        2 * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / (1 + q) -
          TauCeti.qPochhammerInf q q / (1 + q) := by
      have hdiv1 : q * q ^ 2 / (-q ^ 2) = -q := by field_simp [hq0]
      have hdiv2 : q ^ 2 / (-q ^ 2) = -1 := by field_simp [hq0]
      rw [hdiv1, hdiv2, show (1 : ℂ) - -q = 1 + q by ring, show (1 : ℂ) - -1 = 2 by ring,
        qPochhammerInf_four_self_eq hq, qPochhammerInf_self_split hq]
      field_simp [hq0, hb_inf, h1q]
      ring
    exact hval ▸ hasv.congr_fun hterm

/-- Auxiliary $q$-series summation identity (`tsum` form): for $\lVert q \rVert < 1$ in
$\mathbb{C}$,
$$\sum_{n=0}^\infty q^{2n} (q^{4n+4}; q^4)_\infty (q; q)_{2n}
  = \frac{2 (q^4; q^4)_\infty}{1 + q} - \frac{(q; q)_\infty}{1 + q}.$$ -/
theorem tsum_help_id_1 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (2 * n) * TauCeti.qPochhammerInf (q ^ (4 * n + 4)) (q ^ 4) *
        TauCeti.qPochhammer q q (2 * n)) =
      2 * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / (1 + q) -
        TauCeti.qPochhammerInf q q / (1 + q) :=
  (hasSum_help_id_1 hq).tsum_eq

/-- Analytic generating-function identity (`HasSum` form) for partitions with distinct even parts
and odd largest part (`DE1`): for $\lVert q \rVert < 1$ in $\mathbb{C}$,
$$\sum_{n=0}^\infty \frac{(-q^2; q^2)_n q^{2n+1}}{(q; q^2)_{n+1}}
  = \frac{(q^4; q^4)_\infty / (q; q)_\infty - 1}{1 + q}.$$ -/
theorem hasSum_de1_qSeries {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n * q ^ (2 * n + 1) /
        TauCeti.qPochhammer q (q ^ 2) (n + 1))
      ((TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf q q - 1) / (1 + q)) := by
  have hq2 := norm_pow_lt_one_of_pos hq (k := 2) (by omega)
  have hne_q12 : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  have hsum : Summable fun n : ℕ ↦
      TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n * q ^ (2 * n + 1) /
        TauCeti.qPochhammer q (q ^ 2) (n + 1) :=
    summable_de_series hq (r := 2) (by omega) 1 (-q ^ 2) hne_q12 1
  have hpar := tsum_parity_split hq (r := 2) (s := 1) (by omega) (by omega)
  have hpar' :
      (∑' n : ℕ, TauCeti.qPochhammer q q (2 * n) * q ^ (2 * n) /
          TauCeti.qPochhammer (q ^ 4) (q ^ 4) n) =
        (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (q ^ 2) (q ^ 4)) *
          (∑' m : ℕ, TauCeti.qPochhammer (q ^ 2) (q ^ 4) m * q ^ (2 * m) /
            TauCeti.qPochhammer q q (2 * m)) +
        (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (q ^ 4) (q ^ 4)) *
          (∑' m : ℕ, TauCeti.qPochhammer (q ^ 4) (q ^ 4) m * q ^ (2 * m + 1) /
            TauCeti.qPochhammer q q (2 * m + 1)) := by
    simpa only [Nat.add_sub_cancel, mul_one] using hpar
  have heven_eval :
      (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (q ^ 2) (q ^ 4)) *
        (∑' m : ℕ, TauCeti.qPochhammer (q ^ 2) (q ^ 4) m * q ^ (2 * m) /
          TauCeti.qPochhammer q q (2 * m)) = 1 / (1 + q) := by
    have htsum : (∑' m : ℕ, TauCeti.qPochhammer (q ^ 2) (q ^ 4) m * q ^ (2 * m) /
        TauCeti.qPochhammer q q (2 * m)) =
        TauCeti.qPochhammerInf (-q * q ^ 2) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
      rw [← QCalculus.tsum_qBinomial (-q) hq2 hq2]
      refine tsum_congr fun m ↦ ?_
      rw [← ratio_sq_four_div_two_mul_eq hq m, pow_mul]
      ring
    have hinf_sq : TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) =
        TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (-q) (q ^ 2) := by
      have h := QCalculus.qPochhammerInf_sq_eq_mul_neg q hq2
      rwa [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h
    have hshift : TauCeti.qPochhammerInf (-q) (q ^ 2) =
        (1 + q) * TauCeti.qPochhammerInf (-q * q ^ 2) (q ^ 2) := by
      simpa only [sub_neg_eq_add] using TauCeti.qPochhammerInf_eq_mul_shift hq2 (-q)
    have hq3_eq : -q * q ^ 2 = -q ^ 3 := by ring
    have hne_q3 : TauCeti.qPochhammerInf (-q ^ 3) (q ^ 2) ≠ 0 :=
      qPochhammerInf_neg_pow_ne_zero hq (a := 3) (b := 2) (by omega) (by omega)
    have hne_q22 := qPochhammerInf_pow_ne_zero hq (a := 2) (b := 2) (by omega) (by omega)
    rw [htsum, qPochhammerInf_self_split hq, hinf_sq, hshift, hq3_eq]
    field_simp [hne_q3, hne_q12, hne_q22, one_add_ne_zero hq]
  have hodd_congr :
      (∑' m : ℕ, TauCeti.qPochhammer (q ^ 4) (q ^ 4) m * q ^ (2 * m + 1) /
        TauCeti.qPochhammer q q (2 * m + 1)) =
      ∑' m : ℕ, TauCeti.qPochhammer (-q ^ 2) (q ^ 2) m * q ^ (2 * m + 1) /
        TauCeti.qPochhammer q (q ^ 2) (m + 1) := by
    refine tsum_congr fun m ↦ ?_
    have hr := ratio_four_div_two_mul_add_one_eq hq m
    calc
      TauCeti.qPochhammer (q ^ 4) (q ^ 4) m * q ^ (2 * m + 1) /
          TauCeti.qPochhammer q q (2 * m + 1)
          = (TauCeti.qPochhammer (q ^ 4) (q ^ 4) m / TauCeti.qPochhammer q q (2 * m + 1)) *
              q ^ (2 * m + 1) := by ring
      _ = TauCeti.qPochhammer (-q ^ 2) (q ^ 2) m * q ^ (2 * m + 1) /
            TauCeti.qPochhammer q (q ^ 2) (m + 1) := by rw [hr]; ring
  have hlhs_eq :
      TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) *
        (∑' n : ℕ, TauCeti.qPochhammer q q (2 * n) * q ^ (2 * n) /
          TauCeti.qPochhammer (q ^ 4) (q ^ 4) n) =
      ∑' n : ℕ, q ^ (2 * n) * TauCeti.qPochhammerInf (q ^ (4 * n + 4)) (q ^ 4) *
        TauCeti.qPochhammer q q (2 * n) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [qPochhammerInf_pow_four_shift hq n]
    field_simp [qPochhammer_pow_ne_zero hq (a := 4) (b := 4) (by omega) (by omega) n]
  rw [heven_eval, hodd_congr] at hpar'
  have hqq_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hq4_ne := qPochhammerInf_pow_ne_zero hq (a := 4) (b := 4) (by omega) (by omega)
  have h1q := one_add_ne_zero hq
  have hhelp := tsum_help_id_1 hq
  rw [← hlhs_eq, hpar'] at hhelp
  have hval :
      (∑' m : ℕ, TauCeti.qPochhammer (-q ^ 2) (q ^ 2) m * q ^ (2 * m + 1) /
        TauCeti.qPochhammer q (q ^ 2) (m + 1)) =
      (TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf q q - 1) / (1 + q) := by
    field_simp [hqq_ne, hq4_ne, h1q] at hhelp ⊢
    linear_combination hhelp
  exact hval ▸ hsum.hasSum

/-- Main generating-function identity (`tsum` form) for partitions with distinct even parts and
odd largest part (`DE1`): for $\lVert q \rVert < 1$ in $\mathbb{C}$,
$$(1 + q) \sum_{n=0}^\infty \frac{(-q^2; q^2)_n q^{2n+1}}{(q; q^2)_{n+1}}
  = \frac{(q^4; q^4)_\infty}{(q; q)_\infty} - 1.$$ -/
theorem tsum_main_id_1 {q : ℂ} (hq : ‖q‖ < 1) :
    (1 + q) * (∑' n : ℕ, TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n * q ^ (2 * n + 1) /
        TauCeti.qPochhammer q (q ^ 2) (n + 1)) =
      TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf q q - 1 := by
  rw [(hasSum_de1_qSeries hq).tsum_eq, mul_div_cancel₀ _ (one_add_ne_zero hq)]

/-! ### Section 4: Auxiliary and main identities for `DE2` -/

/-- Auxiliary $q$-series summation identity (`HasSum` form): for $\lVert q \rVert < 1$ in
$\mathbb{C}$,
$$\sum_{n=0}^\infty q^{2n} (q^{4n+4}; q^4)_\infty (q; q)_{2n+1}
  = \frac{2 (1 - q) (q^4; q^4)_\infty}{1 + q^3} - \frac{(q; q)_\infty}{1 + q^3}.$$ -/
theorem hasSum_help_id_2 {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ q ^ (2 * n) * TauCeti.qPochhammerInf (q ^ (4 * n + 4)) (q ^ 4) *
        TauCeti.qPochhammer q q (2 * n + 1))
      (2 * (1 - q) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / (1 + q ^ 3) -
        TauCeti.qPochhammerInf q q / (1 + q ^ 3)) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hsum : HasSum (fun n : ℕ ↦ (0 : ℂ) ^ (2 * n) *
        TauCeti.qPochhammerInf ((0 : ℂ) ^ (4 * n + 4)) ((0 : ℂ) ^ 4) *
        TauCeti.qPochhammer (0 : ℂ) 0 (2 * n + 1)) 1 :=
      (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun n ↦ by
        cases n with
        | zero => simp
        | succ n => simp [zero_pow (by omega : 2 * (n + 1) ≠ 0)]
    convert hsum using 1
    simp
    norm_num
  · have hq2 := norm_pow_lt_one_of_pos hq (k := 2) (by omega)
    have hb0 : -q ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hq0)
    have h1q3 := one_add_cube_ne_zero hq
    have hab : q ^ 3 * q ^ 2 ≠ -q ^ 2 := by
      intro h
      have h' : q ^ 2 * (1 + q ^ 3) = 0 := by linear_combination h
      exact (mul_ne_zero (pow_ne_zero 2 hq0) h1q3) h'
    have hb_inf := qPochhammerInf_neg_pow_ne_zero hq (a := 2) (b := 2) (by omega) (by omega)
    have hasv := (QCalculus.hasSum_andrewsSubbaraoVidyasagar
      (a := q ^ 3) (b := -q ^ 2) (q := q ^ 2) hq2 hb0 hab hb_inf).mul_left
      ((1 - q) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4))
    have hterm : ∀ n : ℕ,
        q ^ (2 * n) * TauCeti.qPochhammerInf (q ^ (4 * n + 4)) (q ^ 4) *
          TauCeti.qPochhammer q q (2 * n + 1) =
        ((1 - q) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4)) *
          (TauCeti.qPochhammer (q ^ 3) (q ^ 2) n / TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n *
            (q ^ 2) ^ n) := fun n ↦ by
      have h2 := qPochhammer_pow_ne_zero hq (a := 2) (b := 2) (by omega) (by omega) n
      have hneg := qPochhammer_neg_sq_ne_zero hq n
      rw [qPochhammerInf_pow_four_shift hq n, qPochhammer_four_eq_mul_neg_sq,
        qPochhammer_self_two_mul_add_one_cube, ← pow_mul]
      field_simp [h2, hneg]
    have hval : ((1 - q) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4)) *
        (q ^ 2 * TauCeti.qPochhammerInf (q ^ 3) (q ^ 2) /
          (-q ^ 2 * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) * (1 - q ^ 3 * q ^ 2 / (-q ^ 2))) +
          (1 - q ^ 2 / (-q ^ 2)) / (1 - q ^ 3 * q ^ 2 / (-q ^ 2))) =
        2 * (1 - q) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / (1 + q ^ 3) -
          TauCeti.qPochhammerInf q q / (1 + q ^ 3) := by
      have hdiv1 : q ^ 3 * q ^ 2 / (-q ^ 2) = -q ^ 3 := by field_simp [hq0]
      have hdiv2 : q ^ 2 / (-q ^ 2) = -1 := by field_simp [hq0]
      have hsh_odd : (1 - q) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 2) =
          TauCeti.qPochhammerInf q (q ^ 2) := by
        simpa only [show q * q ^ 2 = q ^ 3 by ring] using
          (TauCeti.qPochhammerInf_eq_mul_shift hq2 q).symm
      rw [hdiv1, hdiv2, show (1 : ℂ) - -q ^ 3 = 1 + q ^ 3 by ring,
        show (1 : ℂ) - -1 = 2 by ring, qPochhammerInf_four_self_eq hq,
        qPochhammerInf_self_split hq, ← hsh_odd]
      field_simp [hq0, hb_inf, h1q3]
      ring
    exact hval ▸ hasv.congr_fun hterm

/-- Auxiliary $q$-series summation identity (`tsum` form): for $\lVert q \rVert < 1$ in
$\mathbb{C}$,
$$\sum_{n=0}^\infty q^{2n} (q^{4n+4}; q^4)_\infty (q; q)_{2n+1}
  = \frac{2 (1 - q) (q^4; q^4)_\infty}{1 + q^3} - \frac{(q; q)_\infty}{1 + q^3}.$$ -/
theorem tsum_help_id_2 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (2 * n) * TauCeti.qPochhammerInf (q ^ (4 * n + 4)) (q ^ 4) *
        TauCeti.qPochhammer q q (2 * n + 1)) =
      2 * (1 - q) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / (1 + q ^ 3) -
        TauCeti.qPochhammerInf q q / (1 + q ^ 3) :=
  (hasSum_help_id_2 hq).tsum_eq

/-- Analytic generating-function identity (`HasSum` form) for partitions with distinct even parts
whose largest part is odd and appears at least twice (`DE2`): for $\lVert q \rVert < 1$ in
$\mathbb{C}$,
$$\sum_{n=0}^\infty \frac{(-q^2; q^2)_n q^{4n+2}}{(q; q^2)_{n+1}}
  = \frac{(q^4; q^4)_\infty / (q^2; q)_\infty - 1}{1 + q^3}.$$ -/
theorem hasSum_de2_qSeries {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n * q ^ (4 * n + 2) /
        TauCeti.qPochhammer q (q ^ 2) (n + 1))
      ((TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf (q ^ 2) q - 1) /
        (1 + q ^ 3)) := by
  have hq2 := norm_pow_lt_one_of_pos hq (k := 2) (by omega)
  have hq4 := norm_pow_lt_one_of_pos hq (k := 4) (by omega)
  have hne_q12 : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  have hsum : Summable fun n : ℕ ↦
      TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n * q ^ (4 * n + 2) /
        TauCeti.qPochhammer q (q ^ 2) (n + 1) :=
    summable_de_series hq (r := 4) (by omega) 2 (-q ^ 2) hne_q12 1
  have hpar := tsum_parity_split hq (r := 2) (s := 2) (by omega) (by omega)
  have hpar' :
      (∑' n : ℕ, TauCeti.qPochhammer q q (2 * n + 1) * q ^ (2 * n) /
          TauCeti.qPochhammer (q ^ 4) (q ^ 4) n) =
        (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (q ^ 2) (q ^ 4)) *
          (∑' m : ℕ, TauCeti.qPochhammer (q ^ 2) (q ^ 4) m * q ^ (4 * m) /
            TauCeti.qPochhammer q q (2 * m)) +
        (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (q ^ 4) (q ^ 4)) *
          (∑' m : ℕ, TauCeti.qPochhammer (q ^ 4) (q ^ 4) m * q ^ (4 * m + 2) /
            TauCeti.qPochhammer q q (2 * m + 1)) := by
    have hsub : ∀ n : ℕ, 2 * n + 2 - 1 = 2 * n + 1 := fun n ↦ by omega
    simpa only [hsub, show (2 : ℕ) * 2 = 4 from rfl] using hpar
  have heven_eval :
      (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (q ^ 2) (q ^ 4)) *
        (∑' m : ℕ, TauCeti.qPochhammer (q ^ 2) (q ^ 4) m * q ^ (4 * m) /
          TauCeti.qPochhammer q q (2 * m)) = (1 - q) / (1 + q ^ 3) := by
    have htsum : (∑' m : ℕ, TauCeti.qPochhammer (q ^ 2) (q ^ 4) m * q ^ (4 * m) /
        TauCeti.qPochhammer q q (2 * m)) =
        TauCeti.qPochhammerInf (-q * q ^ 4) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ 4) (q ^ 2) := by
      rw [← QCalculus.tsum_qBinomial (-q) hq2 hq4]
      refine tsum_congr fun m ↦ ?_
      rw [← ratio_sq_four_div_two_mul_eq hq m, pow_mul]
      ring
    have hinf_sq : TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) =
        TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (-q) (q ^ 2) := by
      have h := QCalculus.qPochhammerInf_sq_eq_mul_neg q hq2
      rwa [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h
    have hsh_neg : TauCeti.qPochhammerInf (-q) (q ^ 2) =
        (1 + q) * (1 + q ^ 3) * TauCeti.qPochhammerInf (-q * q ^ 4) (q ^ 2) := by
      have h := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (-q) 2
      rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_one,
        show (q ^ 2) ^ 1 = q ^ 2 by ring, show (q ^ 2) ^ 2 = q ^ 4 by ring,
        show 1 - -q = 1 + q by ring, show 1 - -q * q ^ 2 = 1 + q ^ 3 by ring] at h
      exact h
    have hsh_even : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) =
        (1 - q ^ 2) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 2) := by
      have h := TauCeti.qPochhammerInf_eq_mul_shift hq2 (q ^ 2)
      rwa [show q ^ 2 * q ^ 2 = q ^ 4 by ring] at h
    have hq5_eq : -q * q ^ 4 = -q ^ 5 := by ring
    have hne_q5 : TauCeti.qPochhammerInf (-q ^ 5) (q ^ 2) ≠ 0 :=
      qPochhammerInf_neg_pow_ne_zero hq (a := 5) (b := 2) (by omega) (by omega)
    have hne_q42 := qPochhammerInf_pow_ne_zero hq (a := 4) (b := 2) (by omega) (by omega)
    rw [htsum, qPochhammerInf_self_split hq, hinf_sq, hsh_neg, hsh_even, hq5_eq]
    field_simp [hne_q5, hne_q12, hne_q42, one_add_ne_zero hq, one_add_cube_ne_zero hq]
    ring
  have hodd_congr :
      (∑' m : ℕ, TauCeti.qPochhammer (q ^ 4) (q ^ 4) m * q ^ (4 * m + 2) /
        TauCeti.qPochhammer q q (2 * m + 1)) =
      ∑' m : ℕ, TauCeti.qPochhammer (-q ^ 2) (q ^ 2) m * q ^ (4 * m + 2) /
        TauCeti.qPochhammer q (q ^ 2) (m + 1) := by
    refine tsum_congr fun m ↦ ?_
    have hr := ratio_four_div_two_mul_add_one_eq hq m
    calc
      TauCeti.qPochhammer (q ^ 4) (q ^ 4) m * q ^ (4 * m + 2) /
          TauCeti.qPochhammer q q (2 * m + 1)
          = (TauCeti.qPochhammer (q ^ 4) (q ^ 4) m / TauCeti.qPochhammer q q (2 * m + 1)) *
              q ^ (4 * m + 2) := by ring
      _ = TauCeti.qPochhammer (-q ^ 2) (q ^ 2) m * q ^ (4 * m + 2) /
            TauCeti.qPochhammer q (q ^ 2) (m + 1) := by rw [hr]; ring
  have hlhs_eq :
      TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) *
        (∑' n : ℕ, TauCeti.qPochhammer q q (2 * n + 1) * q ^ (2 * n) /
          TauCeti.qPochhammer (q ^ 4) (q ^ 4) n) =
      ∑' n : ℕ, q ^ (2 * n) * TauCeti.qPochhammerInf (q ^ (4 * n + 4)) (q ^ 4) *
        TauCeti.qPochhammer q q (2 * n + 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [qPochhammerInf_pow_four_shift hq n]
    field_simp [qPochhammer_pow_ne_zero hq (a := 4) (b := 4) (by omega) (by omega) n]
  rw [heven_eval, hodd_congr] at hpar'
  have hsh_qq : TauCeti.qPochhammerInf q q = (1 - q) * TauCeti.qPochhammerInf (q ^ 2) q := by
    simpa only [sq] using TauCeti.qPochhammerInf_eq_mul_shift hq q
  have hq2q_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq2
  have hq4_ne := qPochhammerInf_pow_ne_zero hq (a := 4) (b := 4) (by omega) (by omega)
  have h1q3 := one_add_cube_ne_zero hq
  have h1q_sub := one_sub_ne_zero hq
  have hhelp := tsum_help_id_2 hq
  rw [← hlhs_eq, hpar', hsh_qq] at hhelp
  have hval :
      (∑' m : ℕ, TauCeti.qPochhammer (-q ^ 2) (q ^ 2) m * q ^ (4 * m + 2) /
        TauCeti.qPochhammer q (q ^ 2) (m + 1)) =
      (TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf (q ^ 2) q - 1) /
        (1 + q ^ 3) := by
    field_simp [hq2q_ne, hq4_ne, h1q3, h1q_sub] at hhelp ⊢
    linear_combination hhelp
  exact hval ▸ hsum.hasSum

/-- Main generating-function identity (`tsum` form) for partitions with distinct even parts whose
largest part is odd and appears at least twice (`DE2`): for $\lVert q \rVert < 1$ in $\mathbb{C}$,
$$(1 + q^3) \sum_{n=0}^\infty \frac{(-q^2; q^2)_n q^{4n+2}}{(q; q^2)_{n+1}}
  = \frac{(q^4; q^4)_\infty}{(q^2; q)_\infty} - 1.$$ -/
theorem tsum_main_id_2 {q : ℂ} (hq : ‖q‖ < 1) :
    (1 + q ^ 3) * (∑' n : ℕ, TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n * q ^ (4 * n + 2) /
        TauCeti.qPochhammer q (q ^ 2) (n + 1)) =
      TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf (q ^ 2) q - 1 := by
  rw [(hasSum_de2_qSeries hq).tsum_eq, mul_div_cancel₀ _ (one_add_cube_ne_zero hq)]

/-! ### Section 5: Auxiliary and main identities for `DE3` -/

/-- Auxiliary $q$-series summation identity (`HasSum` form): for $\lVert q \rVert < 1$ in
$\mathbb{C}$,
$$\sum_{n=0}^\infty q^{4n+1} (q^{4n+4}; q^4)_\infty (q; q)_{2n}
  = \frac{2 q^2 (q^4; q^4)_\infty}{1 + q^3} + \frac{q (1 - q) (q; q)_\infty}{1 + q^3}.$$ -/
theorem hasSum_help_id_3 {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ q ^ (4 * n + 1) * TauCeti.qPochhammerInf (q ^ (4 * n + 4)) (q ^ 4) *
        TauCeti.qPochhammer q q (2 * n))
      (2 * q ^ 2 * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / (1 + q ^ 3) +
        q * (1 - q) * TauCeti.qPochhammerInf q q / (1 + q ^ 3)) := by
  have hsub := (hasSum_help_id_1 hq).sub (hasSum_help_id_2 hq)
  have hterm : ∀ n : ℕ,
      q ^ (4 * n + 1) * TauCeti.qPochhammerInf (q ^ (4 * n + 4)) (q ^ 4) *
        TauCeti.qPochhammer q q (2 * n) =
      q ^ (2 * n) * TauCeti.qPochhammerInf (q ^ (4 * n + 4)) (q ^ 4) *
          TauCeti.qPochhammer q q (2 * n) -
        q ^ (2 * n) * TauCeti.qPochhammerInf (q ^ (4 * n + 4)) (q ^ 4) *
          TauCeti.qPochhammer q q (2 * n + 1) := fun n ↦ by
    rw [TauCeti.qPochhammer_succ q q (2 * n),
      show q ^ (4 * n + 1) = q ^ (2 * n) * (q * q ^ (2 * n)) by
        rw [← pow_succ', ← pow_add]; congr 1; omega]
    ring
  have hval :
      (2 * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / (1 + q) -
          TauCeti.qPochhammerInf q q / (1 + q)) -
        (2 * (1 - q) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / (1 + q ^ 3) -
          TauCeti.qPochhammerInf q q / (1 + q ^ 3)) =
      2 * q ^ 2 * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / (1 + q ^ 3) +
        q * (1 - q) * TauCeti.qPochhammerInf q q / (1 + q ^ 3) := by
    field_simp [one_add_ne_zero hq, one_add_cube_ne_zero hq]
    ring
  exact hval ▸ hsub.congr_fun hterm

/-- Auxiliary $q$-series summation identity (`tsum` form): for $\lVert q \rVert < 1$ in
$\mathbb{C}$,
$$\sum_{n=0}^\infty q^{4n+1} (q^{4n+4}; q^4)_\infty (q; q)_{2n}
  = \frac{2 q^2 (q^4; q^4)_\infty}{1 + q^3} + \frac{q (1 - q) (q; q)_\infty}{1 + q^3}.$$ -/
theorem tsum_help_id_3 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (4 * n + 1) * TauCeti.qPochhammerInf (q ^ (4 * n + 4)) (q ^ 4) *
        TauCeti.qPochhammer q q (2 * n)) =
      2 * q ^ 2 * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / (1 + q ^ 3) +
        q * (1 - q) * TauCeti.qPochhammerInf q q / (1 + q ^ 3) :=
  (hasSum_help_id_3 hq).tsum_eq

/-- Analytic generating-function identity (`HasSum` form) for partitions with distinct even parts
whose largest part is odd and appears exactly once (`DE3`): for $\lVert q \rVert < 1$ in
$\mathbb{C}$,
$$\sum_{n=0}^\infty \frac{(-q^2; q^2)_n q^{2n+1}}{(q; q^2)_n}
  = \frac{q^2 (q^4; q^4)_\infty / (q; q)_\infty - q^2 + q}{1 + q^3}.$$ -/
theorem hasSum_de3_qSeries {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n * q ^ (2 * n + 1) /
        TauCeti.qPochhammer q (q ^ 2) n)
      ((q ^ 2 * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf q q - q ^ 2 + q) /
        (1 + q ^ 3)) := by
  have hq2 := norm_pow_lt_one_of_pos hq (k := 2) (by omega)
  have hne_q12 : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  have hsum : Summable fun n : ℕ ↦
      TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n * q ^ (2 * n + 1) /
        TauCeti.qPochhammer q (q ^ 2) n := by
    simpa only [add_zero] using summable_de_series hq (r := 2) (by omega) 1 (-q ^ 2) hne_q12 0
  have hpar := tsum_parity_split hq (r := 4) (s := 1) (by omega) (by omega)
  have hpar' :
      (∑' n : ℕ, TauCeti.qPochhammer q q (2 * n) * q ^ (4 * n) /
          TauCeti.qPochhammer (q ^ 4) (q ^ 4) n) =
        (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (q ^ 4) (q ^ 4)) *
          (∑' m : ℕ, TauCeti.qPochhammer (q ^ 4) (q ^ 4) m * q ^ (2 * m) /
            TauCeti.qPochhammer q q (2 * m)) +
        (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (q ^ 6) (q ^ 4)) *
          (∑' m : ℕ, TauCeti.qPochhammer (q ^ 6) (q ^ 4) m * q ^ (2 * m + 1) /
            TauCeti.qPochhammer q q (2 * m + 1)) := by
    simpa only [Nat.add_sub_cancel, two_mul 1] using hpar
  have heven_congr :
      (∑' m : ℕ, TauCeti.qPochhammer (q ^ 4) (q ^ 4) m * q ^ (2 * m) /
        TauCeti.qPochhammer q q (2 * m)) =
      ∑' m : ℕ, TauCeti.qPochhammer (-q ^ 2) (q ^ 2) m * q ^ (2 * m) /
        TauCeti.qPochhammer q (q ^ 2) m := by
    refine tsum_congr fun m ↦ ?_
    have hr := ratio_four_div_two_mul_eq hq m
    calc
      TauCeti.qPochhammer (q ^ 4) (q ^ 4) m * q ^ (2 * m) /
          TauCeti.qPochhammer q q (2 * m)
          = (TauCeti.qPochhammer (q ^ 4) (q ^ 4) m / TauCeti.qPochhammer q q (2 * m)) *
              q ^ (2 * m) := by ring
      _ = TauCeti.qPochhammer (-q ^ 2) (q ^ 2) m * q ^ (2 * m) /
            TauCeti.qPochhammer q (q ^ 2) m := by rw [hr]; ring
  have hodd_eval :
      (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (q ^ 6) (q ^ 4)) *
        (∑' m : ℕ, TauCeti.qPochhammer (q ^ 6) (q ^ 4) m * q ^ (2 * m + 1) /
          TauCeti.qPochhammer q q (2 * m + 1)) = q / (1 + q ^ 3) := by
    have htsum : (∑' m : ℕ, TauCeti.qPochhammer (q ^ 6) (q ^ 4) m * q ^ (2 * m + 1) /
        TauCeti.qPochhammer q q (2 * m + 1)) =
        (q / (1 - q)) *
          (TauCeti.qPochhammerInf (-q ^ 3 * q ^ 2) (q ^ 2) /
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by
      rw [← QCalculus.tsum_qBinomial (-q ^ 3) hq2 hq2, ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      have hr := ratio_six_four_div_two_mul_add_one_eq hq m
      have h1q := one_sub_ne_zero hq
      have h2 := qPochhammer_pow_ne_zero hq (a := 2) (b := 2) (by omega) (by omega) m
      calc
        TauCeti.qPochhammer (q ^ 6) (q ^ 4) m * q ^ (2 * m + 1) /
            TauCeti.qPochhammer q q (2 * m + 1)
            = (TauCeti.qPochhammer (q ^ 6) (q ^ 4) m /
                TauCeti.qPochhammer q q (2 * m + 1)) * (q ^ (2 * m) * q) := by
              rw [pow_succ]; ring
        _ = q / (1 - q) *
              (TauCeti.qPochhammer (-q ^ 3) (q ^ 2) m /
                TauCeti.qPochhammer (q ^ 2) (q ^ 2) m * (q ^ 2) ^ m) := by
              rw [hr, pow_mul]
              field_simp [h1q, h2]
    have hinf_sq : TauCeti.qPochhammerInf (q ^ 6) (q ^ 4) =
        TauCeti.qPochhammerInf (q ^ 3) (q ^ 2) * TauCeti.qPochhammerInf (-q ^ 3) (q ^ 2) := by
      have h := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 3) hq2
      rwa [show (q ^ 3) ^ 2 = q ^ 6 by ring, show (q ^ 2) ^ 2 = q ^ 4 by ring] at h
    have hsh_odd : TauCeti.qPochhammerInf q (q ^ 2) =
        (1 - q) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 2) := by
      simpa only [show q * q ^ 2 = q ^ 3 by ring] using
        TauCeti.qPochhammerInf_eq_mul_shift hq2 q
    have hsh_neg : TauCeti.qPochhammerInf (-q ^ 3) (q ^ 2) =
        (1 + q ^ 3) * TauCeti.qPochhammerInf (-q ^ 3 * q ^ 2) (q ^ 2) := by
      simpa only [sub_neg_eq_add] using TauCeti.qPochhammerInf_eq_mul_shift hq2 (-q ^ 3)
    have hq5_eq : -q ^ 3 * q ^ 2 = -q ^ 5 := by ring
    have hne_q5 : TauCeti.qPochhammerInf (-q ^ 5) (q ^ 2) ≠ 0 :=
      qPochhammerInf_neg_pow_ne_zero hq (a := 5) (b := 2) (by omega) (by omega)
    have hne_q32 := qPochhammerInf_pow_ne_zero hq (a := 3) (b := 2) (by omega) (by omega)
    have hne_q22 := qPochhammerInf_pow_ne_zero hq (a := 2) (b := 2) (by omega) (by omega)
    rw [htsum, qPochhammerInf_self_split hq, hinf_sq, hsh_odd, hsh_neg, hq5_eq]
    field_simp [hne_q5, hne_q32, hne_q22, one_sub_ne_zero hq, one_add_cube_ne_zero hq]
  have hlhs_eq :
      q * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) *
        (∑' n : ℕ, TauCeti.qPochhammer q q (2 * n) * q ^ (4 * n) /
          TauCeti.qPochhammer (q ^ 4) (q ^ 4) n) =
      ∑' n : ℕ, q ^ (4 * n + 1) * TauCeti.qPochhammerInf (q ^ (4 * n + 4)) (q ^ 4) *
        TauCeti.qPochhammer q q (2 * n) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [qPochhammerInf_pow_four_shift hq n, pow_succ]
    field_simp [qPochhammer_pow_ne_zero hq (a := 4) (b := 4) (by omega) (by omega) n]
    ring
  have hmul_q :
      q * (∑' m : ℕ, TauCeti.qPochhammer (-q ^ 2) (q ^ 2) m * q ^ (2 * m) /
        TauCeti.qPochhammer q (q ^ 2) m) =
      ∑' m : ℕ, TauCeti.qPochhammer (-q ^ 2) (q ^ 2) m * q ^ (2 * m + 1) /
        TauCeti.qPochhammer q (q ^ 2) m := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [pow_succ]
    ring
  rw [heven_congr, hodd_eval] at hpar'
  have hqq_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hq4_ne := qPochhammerInf_pow_ne_zero hq (a := 4) (b := 4) (by omega) (by omega)
  have h1q3 := one_add_cube_ne_zero hq
  have hhelp := tsum_help_id_3 hq
  rw [← hlhs_eq, hpar'] at hhelp
  have hval :
      (∑' m : ℕ, TauCeti.qPochhammer (-q ^ 2) (q ^ 2) m * q ^ (2 * m + 1) /
        TauCeti.qPochhammer q (q ^ 2) m) =
      (q ^ 2 * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf q q - q ^ 2 + q) /
        (1 + q ^ 3) := by
    rw [← hmul_q]
    field_simp [hqq_ne, hq4_ne, h1q3] at hhelp ⊢
    linear_combination hhelp
  exact hval ▸ hsum.hasSum

/-- Main generating-function identity (`tsum` form) for partitions with distinct even parts whose
largest part is odd and appears exactly once (`DE3`): for $\lVert q \rVert < 1$ in $\mathbb{C}$,
$$(1 + q^3) \sum_{n=0}^\infty \frac{(-q^2; q^2)_n q^{2n+1}}{(q; q^2)_n}
  = \frac{q^2 (q^4; q^4)_\infty}{(q; q)_\infty} - q^2 + q.$$ -/
theorem tsum_main_id_3 {q : ℂ} (hq : ‖q‖ < 1) :
    (1 + q ^ 3) * (∑' n : ℕ, TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n * q ^ (2 * n + 1) /
        TauCeti.qPochhammer q (q ^ 2) n) =
      q ^ 2 * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf q q - q ^ 2 + q := by
  rw [(hasSum_de3_qSeries hq).tsum_eq, mul_div_cancel₀ _ (one_add_cube_ne_zero hq)]

end QSeries

end Papers.arxiv_2410_02738
