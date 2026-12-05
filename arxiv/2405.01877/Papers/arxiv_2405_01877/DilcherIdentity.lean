module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Archit Agarwal, Subhash Chand Bhoria, Pramod Eyyunni, and Bibekananda Maji, "A divisor generating
q-series identity and its applications to probability theory and random graphs", arXiv:2405.01877v1,
https://arxiv.org/abs/2405.01877v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2405_01877.DilcherCombinatorics
public import Papers.arxiv_2405_01877.GeneralIdentity

/-!
# Dilcher's Generalized $q$-Series Identity and Uchimura Tail Series

This module formalizes Uchimura's tail series $U_{m, i}(q)$, the Dilcher $q$-series $V_{k, r}(q)$
and its binomial recurrence, the generalization of Dilcher's identity for $r, k \ge 1$, its $r = 1$
specialization, and its equivalence with Dilcher's original $U_t(q) = U_{t, 1}(q)$ identity.

## Main declarations

- `uchimuraTail`, `uchimuraTail_def`, `summable_norm_uchimuraTail_term`,
  `summable_uchimuraTail_term`: Uchimura tail series $U_{m, i}(q)$ and convergence.
- `dilcherV`, `dilcherV_def`, `summable_norm_dilcherV_term`, `summable_dilcherV_term`,
  `dilcherV_eq_tsum_choose`, `dilcherV_add_sub_one_eq_tsum_choose`: $V_{k, r}(q)$, convergence,
  and binomial-coefficient product expansions.
- `pow_sub_one_mul_sum_choose_div_pow_eq`, `dilcherV_eq_sum_Icc`,
  `dilcherV_eq_sum_dilcherA_mul_uchimuraTail`: binomial recurrence expansions of $V_{k, r}(q)$.
- `tsum_dilcher_generalization`, `tsum_dilcher_specialization_one`,
  `sum_uchimuraTail_eq_sum_uchimuraTail_one`, `tsum_dilcher_eq_sum_uchimuraTail_one`,
  `tsum_dilcher_eq_sum_dilcherSeq`: Dilcher's generalized identity, $r = 1$ specialization, and
  equivalence with the $U_t(q)$ and $a(k, t)$ forms.

## Source correspondence (`main.tex`, `arXiv:2405.01877`)

- `\label{U(m,k)}` (`main.tex:403`): `uchimuraTail`, `uchimuraTail_def`,
  `summable_norm_uchimuraTail_term`, `summable_uchimuraTail_term`.
- `\label{V_k,r}` (`main.tex:840`): `dilcherV`, `dilcherV_def`, `summable_norm_dilcherV_term`,
  `summable_dilcherV_term`.
- `\label{identity came from binomial}` (`main.tex:844`, `848`):
  `pow_sub_one_mul_sum_choose_div_pow_eq`.
- `\label{Recurrence relation in V}` (`main.tex:856`): `dilcherV_eq_sum_Icc`.
- `\label{v_j,r+j-1}` (`main.tex:860`): `dilcherV_eq_tsum_choose`,
  `dilcherV_add_sub_one_eq_tsum_choose`.
- `\label{Dilcher's generalization}`, `\label{Dilcher's gen_equn}` (`main.tex:393`, `395`, `881`):
  `dilcherV_eq_sum_dilcherA_mul_uchimuraTail`, `tsum_dilcher_generalization`.
- `\label{Dilcher_rhs}`, `\label{dilcher's wrong identity}` (`main.tex:383`, `408–417`):
  `tsum_dilcher_specialization_one`, `sum_uchimuraTail_eq_sum_uchimuraTail_one`,
  `tsum_dilcher_eq_sum_uchimuraTail_one`, `tsum_dilcher_eq_sum_dilcherSeq`.

## Formalization notes

Note on `\label{dilcher's wrong identity}` (`main.tex:383–388`) and
`\label{Dilcher_rhs}` (`main.tex:408–417`): the source prose claims Dilcher's identity uses
$U_t(q) = U_{t, 1}(q)$ erroneously instead of $U_{t, j + t}(q)$. In fact, both right-hand sides
are identically equal for all $k \in \mathbb{N}$ and $\lVert q \rVert < 1$
(`sum_uchimuraTail_eq_sum_uchimuraTail_one`), since grouping by $m = j + t$ makes the missing
terms $1 \le n < m$ vanish via $\sum_{t = 1}^m \frac{s(m, t)}{m!} n^t = \binom{n}{m} = 0$.
All $q$-series statements require the standing assumption $\lVert q \rVert < 1$ (`main.tex:141`).
-/

@[expose] public section

namespace Papers.arxiv_2405_01877

/-! ### Private analytic and combinatorial helpers -/

private lemma norm_qPochhammerInf_pow_le {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    ‖TauCeti.qPochhammerInf (q ^ k) q‖ ≤ 2 * Real.exp (1 / (1 - ‖q‖)) := by
  have hqk : ‖q ^ k‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
  have h1 : ‖1 - q ^ k‖ ≤ 2 := (norm_sub_le (1 : ℂ) (q ^ k)).trans (by rw [norm_one]; linarith)
  have h2 : ‖q‖ * ‖q ^ k‖ / (1 - ‖q‖) ≤ 1 / (1 - ‖q‖) := div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left (norm_nonneg _) hq.le).trans hqk) (sub_pos.mpr hq).le
  exact (TauCeti.norm_qPochhammerInf_le hq (q ^ k)).trans
    (mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_nonneg _) (by norm_num))

private lemma norm_inv_qPochhammer_self_le {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) :
    ‖(TauCeti.qPochhammer q q m)⁻¹‖ ≤
      2 * Real.exp (1 / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖ := by
  have hq_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q m; rw [← pow_succ' q m] at hfac
  have hinv : (TauCeti.qPochhammer q q m)⁻¹ =
      TauCeti.qPochhammerInf (q ^ (m + 1)) q / TauCeti.qPochhammerInf q q := by
    rw [hfac]
    field_simp [left_ne_zero_of_mul (hfac ▸ hq_inf), right_ne_zero_of_mul (hfac ▸ hq_inf)]
  rw [hinv, norm_div]
  exact div_le_div_of_nonneg_right (norm_qPochhammerInf_pow_le hq (m + 1)) (norm_nonneg _)

private lemma sum_Icc_Icc_swap_shift {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → ℕ → M) :
    (∑ j ∈ Finset.Icc 1 k, ∑ t ∈ Finset.Icc 1 j, f t j) =
      ∑ t ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc 0 (k - t), f t (j + t) := by
  have h1 : ∀ j ∈ Finset.Icc 1 k, ∑ t ∈ Finset.Icc 1 j, f t j =
      ∑ t ∈ Finset.Icc 1 k, if t ≤ j then f t j else 0 := fun j hj ↦ by
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; have := (Finset.mem_Icc.mp hj).2; omega
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij (· - t)
    (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢; omega)
    (fun j₁ hj₁ j₂ hj₂ h ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hj₁ hj₂; dsimp at h; omega)
    (fun m hm ↦ ⟨m + t, by
      simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_filter] at hm ⊢
      have := Finset.mem_Icc.mp ht; omega, by dsimp; omega⟩)
    (fun j hj ↦ congrArg (f t) (Nat.sub_add_cancel
      (by simp only [Finset.mem_filter, Finset.mem_Icc] at hj; exact hj.2)).symm)

/-! ### Uchimura's tail series $U_{m, i}(q)$ -/

section UchimuraTail

/-- Uchimura's tail series $U_{m, i}(q) = \sum_{n = i}^\infty n^m q^n (q^{n + 1}; q)_\infty$,
indexed over $n \in \mathbb{N}$ via $n \mapsto n + i$. -/
noncomputable def uchimuraTail (m i : ℕ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, ((n + i : ℂ) ^ m) * q ^ (n + i) * TauCeti.qPochhammerInf (q ^ (n + i + 1)) q

/-- Defining `tsum` expansion for `uchimuraTail`. -/
theorem uchimuraTail_def (m i : ℕ) (q : ℂ) :
    uchimuraTail m i q =
      ∑' n : ℕ, ((n + i : ℂ) ^ m) * q ^ (n + i) * TauCeti.qPochhammerInf (q ^ (n + i + 1)) q := rfl

/-- Absolute summability of the series defining `uchimuraTail m i q` for $\lVert q \rVert < 1$. -/
theorem summable_norm_uchimuraTail_term (m i : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      ‖((n + i : ℂ) ^ m) * q ^ (n + i) * TauCeti.qPochhammerInf (q ^ (n + i + 1)) q‖ := by
  let C : ℝ := 2 * Real.exp (1 / (1 - ‖q‖))
  have hgeom : Summable fun n : ℕ ↦ (n : ℝ) ^ m * ‖q‖ ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one m (by simpa using hq)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (((summable_nat_add_iff i).mpr hgeom).mul_left C)
  rw [norm_mul, norm_mul, norm_pow, norm_pow, show ‖(n + i : ℂ)‖ = ((n + i : ℕ) : ℝ) by
    rw [← Nat.cast_add, Complex.norm_natCast]]
  linarith [mul_le_mul_of_nonneg_left (norm_qPochhammerInf_pow_le hq (n + i + 1))
    (show 0 ≤ ((n + i : ℕ) : ℝ) ^ m * ‖q‖ ^ (n + i) by positivity)]

/-- Summability of the series defining `uchimuraTail m i q` for $\lVert q \rVert < 1$. -/
theorem summable_uchimuraTail_term (m i : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      ((n + i : ℂ) ^ m) * q ^ (n + i) * TauCeti.qPochhammerInf (q ^ (n + i + 1)) q :=
  (summable_norm_uchimuraTail_term m i hq).of_norm

end UchimuraTail

/-! ### Dilcher's series $V_{k, r}(q)$ and binomial recurrence -/

section DilcherV

/-- Dilcher's $q$-series
$V_{k, r}(q) = \sum_{n = 1}^\infty \frac{(-1)^{n - 1} q^{\binom{n}{2} + n r}}
{(1 - q^n)^k (q; q)_n}$, indexed over $n \in \mathbb{N}$ via $n \mapsto n + 1$. -/
noncomputable def dilcherV (k r : ℕ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2 + (n + 1) * r) /
    ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1))

/-- Defining `tsum` expansion for `dilcherV`. -/
theorem dilcherV_def (k r : ℕ) (q : ℂ) :
    dilcherV k r q = ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2 + (n + 1) * r) /
      ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1)) := rfl

/-- Absolute summability of the series defining `dilcherV k r q` for $\lVert q \rVert < 1$. -/
theorem summable_norm_dilcherV_term (k r : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      ‖(-1 : ℂ) ^ n * q ^ ((n + 1).choose 2 + (n + 1) * r) /
        ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1))‖ := by
  let C : ℝ := ((1 - ‖q‖)⁻¹) ^ k * (2 * Real.exp (1 / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C)
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_mul,
    norm_pow, div_eq_mul_inv, mul_inv, ← inv_pow, ← norm_inv, ← norm_inv]
  have hnum : ‖q‖ ^ ((n + 1).choose 2 + (n + 1) * r) ≤ ‖q‖ ^ n := by
    refine pow_le_pow_of_le_one (norm_nonneg q) hq.le (le_trans ?_ (Nat.le_add_right _ _))
    rcases n with _ | n
    · simp
    · rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact (Nat.le_div_iff_mul_le zero_lt_two).mpr (by nlinarith)
  have h1q : ‖(1 - q ^ (n + 1))⁻¹‖ ^ k ≤ ((1 - ‖q‖)⁻¹) ^ k := by
    have htri : (1 : ℝ) ≤ ‖1 - q ^ (n + 1)‖ + ‖q ^ (n + 1)‖ := by
      simpa only [sub_add_cancel, norm_one] using norm_add_le (1 - q ^ (n + 1)) (q ^ (n + 1))
    have hqpow : ‖q ^ (n + 1)‖ ≤ ‖q‖ := by
      rw [norm_pow, pow_succ]
      exact mul_le_of_le_one_left (norm_nonneg q) (pow_le_one₀ (norm_nonneg q) hq.le)
    rw [norm_inv]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (sub_pos.mpr hq) (by linarith)) k
  have hqp := norm_inv_qPochhammer_self_le hq (n + 1)
  linarith [show ‖q‖ ^ ((n + 1).choose 2 + (n + 1) * r) *
        (‖(1 - q ^ (n + 1))⁻¹‖ ^ k * ‖(TauCeti.qPochhammer q q (n + 1))⁻¹‖) ≤
      ‖q‖ ^ n * (((1 - ‖q‖)⁻¹) ^ k *
        (2 * Real.exp (1 / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖)) by gcongr]

/-- Summability of the series defining `dilcherV k r q` for $\lVert q \rVert < 1$. -/
theorem summable_dilcherV_term (k r : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2 + (n + 1) * r) /
        ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1)) :=
  (summable_norm_dilcherV_term k r hq).of_norm

/-- Binomial-coefficient infinite-product expansion for `dilcherV k r q` ($\lVert q \rVert < 1$). -/
theorem dilcherV_eq_tsum_choose (k r : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    dilcherV k r q =
      ∑' n : ℕ, (((n + k).choose k : ℕ) : ℂ) * q ^ (n + r) *
        TauCeti.qPochhammerInf (q ^ (n + r + 1)) q := by
  have hlhs : dilcherV k r q =
      ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2 + (n + 1) * r) /
        ((1 - q ^ (n + 1)) ^ (k : ℂ) * TauCeti.qPochhammer q q (n + 1)) := by
    rw [dilcherV_def]; exact tsum_congr fun n ↦ by rw [Complex.cpow_natCast]
  rw [hlhs, tsum_uchimura_two_var (q := q) (α := (k : ℂ)) hq r]
  refine tsum_congr fun n ↦ ?_
  rw [← Nat.cast_add, Ring.choose_natCast, add_comm k n, Nat.choose_symm_add]

/-- Shifted infinite-product expansion for $V_{j, r + j - 1}(q)$ ($1 \le r + j$,
$\lVert q \rVert < 1$). -/
theorem dilcherV_add_sub_one_eq_tsum_choose {j r : ℕ} (hrj : 1 ≤ r + j) {q : ℂ} (hq : ‖q‖ < 1) :
    dilcherV j (r + j - 1) q =
      ∑' n : ℕ, (((n + j).choose j : ℕ) : ℂ) * q ^ (n + r + j - 1) *
        TauCeti.qPochhammerInf (q ^ (n + r + j)) q := by
  rw [dilcherV_eq_tsum_choose j (r + j - 1) hq]
  exact tsum_congr fun n ↦ by
    rw [show n + (r + j - 1) = n + r + j - 1 by omega, show n + r + j - 1 + 1 = n + r + j by omega]

/-- Finite algebraic binomial identity: for $x \in \mathbb{C}$ with $x \ne 1$ and $k, r \ge 1$,
$x^{r - 1} \sum_{j = 1}^k \binom{k - 1}{j - 1} \frac{x^j}{(1 - x)^j} = \frac{x^r}{(1 - x)^k}$. -/
theorem pow_sub_one_mul_sum_choose_div_pow_eq {x : ℂ} (hx : x ≠ 1) {k r : ℕ}
    (hk : 1 ≤ k) (hr : 1 ≤ r) :
    x ^ (r - 1) * ∑ j ∈ Finset.Icc 1 k, ((k - 1).choose (j - 1) : ℂ) * (x ^ j / (1 - x) ^ j) =
      x ^ r / (1 - x) ^ k := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have hadd : (1 / (1 - x)) ^ (k - 1) =
      ∑ m ∈ Finset.range k, ((k - 1).choose m : ℂ) * (x ^ m / (1 - x) ^ m) := by
    rw [← show x / (1 - x) + 1 = 1 / (1 - x) by field_simp [h1x]; ring,
      add_pow (x / (1 - x)) 1 (k - 1), Nat.sub_add_cancel hk]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [one_pow, mul_one, div_pow]; ring
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    show Order.succ k - 1 = k by simp]
  have hmul : x ^ (r - 1) * ∑ m ∈ Finset.range k,
        ((k - 1).choose (1 + m - 1) : ℂ) * (x ^ (1 + m) / (1 - x) ^ (1 + m)) =
      (x ^ r / (1 - x)) * ∑ m ∈ Finset.range k, ((k - 1).choose m : ℂ) * (x ^ m / (1 - x) ^ m) := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Nat.add_sub_cancel_left, add_comm 1 m, ← pow_sub_one_mul (by omega : r ≠ 0) x,
      pow_succ x m, pow_succ (1 - x) m]
    field_simp [h1x]
  rw [hmul, ← hadd, div_pow, one_pow, div_mul_div_comm, mul_one, ← pow_succ' (1 - x) (k - 1),
    Nat.sub_add_cancel hk]

/-- Finite recurrence relation for $V_{k, r}(q)$ ($\lVert q \rVert < 1$, $k, r \ge 1$):
$V_{k, r}(q) = \sum_{j = 1}^k \binom{k - 1}{j - 1} V_{j, r + j - 1}(q)$. -/
theorem dilcherV_eq_sum_Icc {q : ℂ} (hq : ‖q‖ < 1) {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    dilcherV k r q =
      ∑ j ∈ Finset.Icc 1 k, ((k - 1).choose (j - 1) : ℂ) * dilcherV j (r + j - 1) q := by
  have hsum_j : ∀ j ∈ Finset.Icc 1 k, Summable fun n : ℕ ↦
      ((k - 1).choose (j - 1) : ℂ) *
        ((-1 : ℂ) ^ n * q ^ ((n + 1).choose 2 + (n + 1) * (r + j - 1)) /
          ((1 - q ^ (n + 1)) ^ j * TauCeti.qPochhammer q q (n + 1))) := fun j _ ↦
    (summable_dilcherV_term j (r + j - 1) hq).mul_left _
  have hterm : ∀ n : ℕ,
      (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2 + (n + 1) * r) /
          ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1)) =
        ∑ j ∈ Finset.Icc 1 k, ((k - 1).choose (j - 1) : ℂ) *
          ((-1 : ℂ) ^ n * q ^ ((n + 1).choose 2 + (n + 1) * (r + j - 1)) /
            ((1 - q ^ (n + 1)) ^ j * TauCeti.qPochhammer q q (n + 1))) := fun n ↦ by
    have hqne : q ^ (n + 1) ≠ 1 := fun h ↦ lt_irrefl (1 : ℝ) <| by
      have hlt : ‖q ^ (n + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
      rwa [h, norm_one] at hlt
    have hpow := congrArg (fun z : ℂ ↦ (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) /
      TauCeti.qPochhammer q q (n + 1) * z) (pow_sub_one_mul_sum_choose_div_pow_eq hqne hk hr)
    rw [Finset.mul_sum, Finset.mul_sum] at hpow
    calc (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2 + (n + 1) * r) /
          ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1))
        = (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) / TauCeti.qPochhammer q q (n + 1) *
            ((q ^ (n + 1)) ^ r / (1 - q ^ (n + 1)) ^ k) := by rw [← pow_mul, pow_add q]; ring
      _ = _ := hpow.symm.trans (Finset.sum_congr rfl fun j _ ↦ by
            have hadd : r - 1 + j = r + j - 1 := by omega
            rw [← pow_mul, ← pow_mul, show (n + 1).choose 2 + (n + 1) * (r + j - 1) =
              (n + 1).choose 2 + (n + 1) * (r - 1) + (n + 1) * j by rw [← hadd]; ring,
              pow_add q, pow_add q]; ring)
  rw [dilcherV_def, tsum_congr hterm, Summable.tsum_finsetSum hsum_j]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [tsum_mul_left, dilcherV_def]

end DilcherV

/-! ### Dilcher's generalized identity and $r = 1$ specializations -/

section MainTheorems

/-- Intermediate expansion of $V_{k, r}(q)$ in terms of $A(j, r, t)$ and Uchimura tail series
$U_{t, r + j - 1}(q)$ ($\lVert q \rVert < 1$, $k, r \ge 1$). -/
theorem dilcherV_eq_sum_dilcherA_mul_uchimuraTail {q : ℂ} (hq : ‖q‖ < 1) {k r : ℕ}
    (hk : 1 ≤ k) (hr : 1 ≤ r) :
    dilcherV k r q =
      ∑ j ∈ Finset.Icc 1 k, ((k - 1).choose (j - 1) : ℂ) *
        ∑ t ∈ Finset.range (j + 1), (dilcherA j r t : ℂ) * uchimuraTail t (r + j - 1) q := by
  rw [dilcherV_eq_sum_Icc hq hk hr]
  refine Finset.sum_congr rfl fun j hj ↦ congrArg (((k - 1).choose (j - 1) : ℂ) * ·) ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [dilcherV_add_sub_one_eq_tsum_choose (by omega) hq]
  have hsum_t : ∀ t ∈ Finset.range (j + 1), Summable fun n : ℕ ↦
      (dilcherA j r t : ℂ) * (((n + ((r + j - 1 : ℕ) : ℂ) : ℂ) ^ t) * q ^ (n + (r + j - 1)) *
        TauCeti.qPochhammerInf (q ^ (n + (r + j - 1) + 1)) q) := fun t _ ↦
    (summable_uchimuraTail_term t (r + j - 1) hq).mul_left _
  have hterm : ∀ n : ℕ, (((n + j).choose j : ℕ) : ℂ) * q ^ (n + r + j - 1) *
        TauCeti.qPochhammerInf (q ^ (n + r + j)) q =
      ∑ t ∈ Finset.range (j + 1), (dilcherA j r t : ℂ) *
        (((n + ((r + j - 1 : ℕ) : ℂ) : ℂ) ^ t) * q ^ (n + (r + j - 1)) *
          TauCeti.qPochhammerInf (q ^ (n + (r + j - 1) + 1)) q) := fun n ↦ by
    have hch := natChoose_sub_add_one_eq_sum_dilcherA (n := n + r + j - 1) (r := r) (by omega) j
    rw [show n + r + j - 1 + 1 - r = n + j by omega] at hch
    have hc := congrArg ((↑) : ℚ → ℂ) hch; push_cast at hc
    rw [hc, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ ↦ by
      rw [show ((n + r + j - 1 : ℕ) : ℂ) = (n : ℂ) + ((r + j - 1 : ℕ) : ℂ) by
          exact_mod_cast (by omega : n + r + j - 1 = n + (r + j - 1)),
        show n + (r + j - 1) = n + r + j - 1 by omega,
        show n + r + j - 1 + 1 = n + r + j by omega]; ring
  rw [tsum_congr hterm, Summable.tsum_finsetSum hsum_t]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [tsum_mul_left, uchimuraTail_def]

/-- Generalized Dilcher $q$-series identity ($\lVert q \rVert < 1$, $r, k \ge 1$). -/
theorem tsum_dilcher_generalization {q : ℂ} (hq : ‖q‖ < 1) {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2 + (n + 1) * r) /
        ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1))) =
      (∑ t ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc 0 (k - t),
        (((k - 1).choose (j + t - 1) : ℕ) : ℂ) * (dilcherA (j + t) r t : ℂ) *
          uchimuraTail t (r + j + t - 1) q) +
      ∑ j ∈ Finset.Icc 1 k,
        (((k - 1).choose (j - 1) : ℕ) : ℂ) * (dilcherA j r 0 : ℂ) *
          uchimuraTail 0 (r + j - 1) q := by
  rw [← dilcherV_def, dilcherV_eq_sum_dilcherA_mul_uchimuraTail hq hk hr]
  have hsplit : ∀ j : ℕ,
      ∑ t ∈ Finset.range (j + 1), (dilcherA j r t : ℂ) * uchimuraTail t (r + j - 1) q =
        (∑ t ∈ Finset.Icc 1 j, (dilcherA j r t : ℂ) * uchimuraTail t (r + j - 1) q) +
          (dilcherA j r 0 : ℂ) * uchimuraTail 0 (r + j - 1) q := fun j ↦ by
    rw [show Finset.range (j + 1) = insert 0 (Finset.Icc 1 j) by
        ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), add_comm]
  simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ ↦ by ring)
  simp_rw [Finset.mul_sum]
  rw [sum_Icc_Icc_swap_shift k fun t j ↦
    (((k - 1).choose (j - 1) : ℕ) : ℂ) * ((dilcherA j r t : ℂ) * uchimuraTail t (r + j - 1) q)]
  exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [show r + (j + t) - 1 = r + j + t - 1 by omega]; ring

/-- Specialization of the generalized Dilcher identity at $r = 1$ ($\lVert q \rVert < 1$,
$k \ge 1$). -/
theorem tsum_dilcher_specialization_one {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) /
        ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1))) =
      ∑ t ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc 0 (k - t),
        (((k - 1).choose (j + t - 1) : ℕ) : ℂ) *
          ((Nat.signedStirlingFirst (j + t) t : ℂ) / ((j + t).factorial : ℂ)) *
          uchimuraTail t (j + t) q := by
  have hlhs : (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) /
        ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1))) =
      ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2 + (n + 1) * 1) /
        ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1)) := tsum_congr fun n ↦ by
    rw [Nat.choose_succ_succ' (n + 1) 1, Nat.choose_one_right, mul_one, add_comm (n + 1)]
  have hzero : (∑ j ∈ Finset.Icc 1 k, (((k - 1).choose (j - 1) : ℕ) : ℂ) * (dilcherA j 1 0 : ℂ) *
      uchimuraTail 0 (1 + j - 1) q) = 0 := Finset.sum_eq_zero fun j hj ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hj).1
    simp [dilcherA_one_mid]
  rw [hlhs, tsum_dilcher_generalization hq (r := 1) le_rfl hk, hzero, add_zero]
  exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [dilcherA_one_mid, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
      show 1 + j + t - 1 = j + t by omega]

private lemma uchimuraTail_one_sub {q : ℂ} (hq : ‖q‖ < 1) (t : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    uchimuraTail t 1 q - uchimuraTail t m q =
      ∑ n ∈ Finset.range (m - 1),
        ((n + (1 : ℕ) : ℂ) ^ t) * q ^ (n + 1) * TauCeti.qPochhammerInf (q ^ (n + 2)) q := by
  have hsplit := (summable_uchimuraTail_term t 1 hq).sum_add_tsum_nat_add (m - 1)
  have h2 : (∑' n : ℕ, (((n + (m - 1) : ℕ) : ℂ) + ((1 : ℕ) : ℂ)) ^ t * q ^ (n + (m - 1) + 1) *
        TauCeti.qPochhammerInf (q ^ (n + (m - 1) + 1 + 1)) q) = uchimuraTail t m q := by
    rw [uchimuraTail_def]; refine tsum_congr fun n ↦ ?_
    rw [show n + (m - 1) + 1 = n + m by omega]; congr 3; push_cast [Nat.cast_sub hm]; ring
  rw [h2] at hsplit; exact (eq_sub_of_add_eq hsplit).symm

private lemma sum_Icc_signedStirlingFirst_div_factorial_mul_pow_eq_zero {m n : ℕ} (hm : 1 ≤ m)
    (hn : n + 1 < m) :
    (∑ t ∈ Finset.Icc 1 m,
      ((Nat.signedStirlingFirst m t : ℂ) / (m.factorial : ℂ)) * ((n + (1 : ℕ) : ℂ) ^ t)) = 0 := by
  have hch := natChoose_sub_add_one_eq_sum_dilcherA (n := n + 1) (r := 1) (by omega) m
  rw [show n + 1 + 1 - 1 = n + 1 by omega, Nat.choose_eq_zero_of_lt hn, Nat.cast_zero] at hch
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [show Finset.range (m' + 1 + 1) = insert 0 (Finset.Icc 1 (m' + 1)) by
      ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp), dilcherA_one_mid, Nat.signedStirlingFirst_succ_zero,
    Int.cast_zero, zero_div, zero_mul, zero_add] at hch
  have hc := congrArg ((↑) : ℚ → ℂ) (show (∑ t ∈ Finset.Icc 1 (m' + 1),
      ((Nat.signedStirlingFirst (m' + 1) t : ℚ) / ((m' + 1).factorial : ℚ)) *
        ((n + 1 : ℕ) : ℚ) ^ t) = 0 by simp_rw [← dilcherA_one_mid]; exact hch.symm)
  push_cast at hc; simpa only [Nat.cast_add, Nat.cast_one] using hc

/-- Equivalence between the tail-sum right-hand side and the $U_t(q) = U_{t, 1}(q)$ right-hand
side for all $\lVert q \rVert < 1$ and $k \in \mathbb{N}$. -/
theorem sum_uchimuraTail_eq_sum_uchimuraTail_one {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    (∑ t ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc 0 (k - t),
        (((k - 1).choose (j + t - 1) : ℕ) : ℂ) *
          ((Nat.signedStirlingFirst (j + t) t : ℂ) / ((j + t).factorial : ℂ)) *
          uchimuraTail t (j + t) q) =
      ∑ t ∈ Finset.Icc 1 k,
        (∑ j ∈ Finset.Icc 0 (k - t),
          (((k - 1).choose (j + t - 1) : ℕ) : ℂ) *
            ((Nat.signedStirlingFirst (j + t) t : ℂ) / ((j + t).factorial : ℂ))) *
        uchimuraTail t 1 q := by
  symm; apply eq_of_sub_eq_zero
  simp_rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← mul_sub]
  rw [(sum_Icc_Icc_swap_shift k fun t m ↦ (((k - 1).choose (m - 1) : ℕ) : ℂ) *
      ((Nat.signedStirlingFirst m t : ℂ) / (m.factorial : ℂ)) *
      (uchimuraTail t 1 q - uchimuraTail t m q)).symm]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  simp_rw [uchimuraTail_one_sub hq _ hm1, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  have hfac := congrArg (((((k - 1).choose (m - 1) : ℕ) : ℂ) *
      (q ^ (n + 1) * TauCeti.qPochhammerInf (q ^ (n + 2)) q)) * ·)
    (sum_Icc_signedStirlingFirst_div_factorial_mul_pow_eq_zero hm1 (n := n)
      (by rw [Finset.mem_range] at hn; omega))
  rw [Finset.mul_sum, mul_zero] at hfac
  exact (Finset.sum_congr rfl fun t _ ↦ by ring).trans hfac

/-- Dilcher's original identity expressed with $U_t(q) = U_{t, 1}(q)$ ($\lVert q \rVert < 1$,
$k \ge 1$). -/
theorem tsum_dilcher_eq_sum_uchimuraTail_one {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) /
        ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1))) =
      ∑ t ∈ Finset.Icc 1 k,
        (∑ j ∈ Finset.Icc 0 (k - t),
          (((k - 1).choose (j + t - 1) : ℕ) : ℂ) *
            ((Nat.signedStirlingFirst (j + t) t : ℂ) / ((j + t).factorial : ℂ))) *
        uchimuraTail t 1 q :=
  (tsum_dilcher_specialization_one hq hk).trans (sum_uchimuraTail_eq_sum_uchimuraTail_one hq k)

/-- Dilcher's identity in terms of `dilcherSeq k t` ($\lVert q \rVert < 1$, $k \ge 1$). -/
theorem tsum_dilcher_eq_sum_dilcherSeq {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) /
        ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1))) =
      ∑ t ∈ Finset.Icc 1 k, (dilcherSeq k t : ℂ) * uchimuraTail t 1 q := by
  rw [tsum_dilcher_eq_sum_uchimuraTail_one hq hk]
  exact Finset.sum_congr rfl fun t ht ↦ by
    have hseq := congrArg ((↑) : ℚ → ℂ)
      (dilcherSeq_eq_sum (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2)
    push_cast at hseq; rw [hseq]

end MainTheorems

end Papers.arxiv_2405_01877
