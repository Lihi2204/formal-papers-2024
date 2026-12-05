module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Archit Agarwal, Subhash Chand Bhoria, Pramod Eyyunni, and Bibekananda Maji, "A divisor generating
q-series identity and its applications to probability theory and random graphs", arXiv:2405.01877v1,
https://arxiv.org/abs/2405.01877v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.QCalculus.QGauss

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Generalized Andrews--Crippa--Simon Recurrences and Limit Theorems

This module formalizes the Andrews--Crippa--Simon recurrence $t_n(q)$, its one-parameter
generalization $t_n(a, q)$, the shifted product helper $\prod_{j = 0}^{k - 1} (a - q^{j + 1})$,
the Bringmann--Jennings-Shaffer geometric limit theorem, the alternating-sequence conjecture of
Andrews--Crippa--Simon, and the master limit theorems for polynomial-growth sequences from
Section 3.2 of `arXiv:2405.01877`.

## Main declarations

- `acsSeq`, `acsSeq_zero`, `acsSeq_succ`: Andrews--Crippa--Simon recurrence
  $t_{n + 1}(q) = f(n + 1) + (1 - q^n) t_n(q)$ (`\label{recurrence_Andrews}`).
- `genAcsSeq`, `genAcsSeq_zero`, `genAcsSeq_succ`, `genAcsSeq_zero_left`: generalized recurrence
  $t_{n + 1}(a, q) = \frac{f(n + 1) - a f(n + 2)}{1 - a q^{n + 1}} +
  \frac{1 - q^n}{1 - a q^{n + 1}} t_n(a, q)$ (`\label{define t_n}`).
- `prodSubPow`, `prodSubPow_def`, `prodSubPow_zero`, `prodSubPow_succ`, `prodSubPow_zero_left`,
  `prodSubPow_eq_qPochhammer`, `prodSubPow_norm_bound`, `tsum_prodSubPow_mul_pow`: API for
  $\prod_{j = 0}^{k - 1} (a - q^{j + 1})$, its $q$-Pochhammer bridge, exponential decay bound, and
  $q$-binomial generating series.
- `tendsto_acsSeq_geom_sub`, `tendsto_acsSeq_geom_sub_of_lt_min`: Bringmann--Jennings-Shaffer
  geometric limit theorem (`main.tex:654-659`).
- `tendsto_acsSeq_alt_one_sub`: Andrews--Crippa--Simon alternating conjecture
  (`\label{Conjecture_ACS}`, `main.tex:651`).
- `tendsto_genAcsSeq_sub`, `tendsto_genAcsSeq_sub_qPochhammer`: master limit theorems for
  polynomial-growth sequences (`main.tex:1236, 1254`).

## Source correspondence

Source paper: Agarwal--Bhoria--Eyyunni--Maji, `arXiv:2405.01877` (`main.tex`):
- `\label{recurrence_Andrews}` (`main.tex:634`): `acsSeq`, `acsSeq_zero`, `acsSeq_succ`.
- `\label{Conjecture_ACS}` (`main.tex:651`): `tendsto_acsSeq_alt_one_sub`.
- Geometric limit theorem (`main.tex:654-659`): `tendsto_acsSeq_geom_sub`,
  `tendsto_acsSeq_geom_sub_of_lt_min`.
- `\label{define t_n}` (`main.tex:670`): `genAcsSeq`, `genAcsSeq_zero`, `genAcsSeq_succ`,
  `genAcsSeq_zero_left`.
- `\label{limit in term of T(a,q,q)}` (`main.tex:1236`) and
  `\label{limit formula in term of F(q^n)}` (`main.tex:1254`): `tendsto_genAcsSeq_sub`,
  `tendsto_genAcsSeq_sub_qPochhammer`.
-/

@[expose] public section

namespace Papers.arxiv_2405_01877

open Finset Filter Topology

/-! ### Auxiliary norm, summability, and $q$-Pochhammer helpers -/

section Helpers

private lemma norm_mul_pow_le {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    (a : 𝕜) (n : ℕ) : ‖a * q ^ n‖ ≤ ‖a‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)

private lemma one_sub_pow_succ_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) : 1 - q ^ (k + 1) ≠ 0 :=
  fun h ↦ by
    have hlt : ‖q ^ (k + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
    rw [(sub_eq_zero.mp h).symm, norm_one] at hlt; exact lt_irrefl 1 hlt

private lemma one_sub_a_mul_pow_ne_zero {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) (k : ℕ) :
    1 - a * q ^ k ≠ 0 := by
  have hlt : ‖a * q ^ k‖ < 1 := (norm_mul_pow_le hq a k).trans_lt ha
  exact sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt

private lemma choose_two_succ (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]

private lemma norm_qPochhammerInf_pow_succ_le {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    ‖TauCeti.qPochhammerInf (q ^ (n + 1)) q‖ ≤
      (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) := by
  have h1 : ‖1 - q ^ (n + 1)‖ ≤ 1 + ‖q‖ := by
    have hpow : ‖q ^ (n + 1)‖ ≤ ‖q‖ := by
      rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg q) hq.le (Nat.succ_ne_zero n)
    exact (norm_sub_le (1 : ℂ) _).trans (by rw [norm_one]; linarith)
  have h2 : ‖q‖ * ‖q ^ (n + 1)‖ / (1 - ‖q‖) ≤ ‖q‖ / (1 - ‖q‖) :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg q)
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le)) (sub_pos.mpr hq).le
  exact (TauCeti.norm_qPochhammerInf_le hq (q ^ (n + 1))).trans
    (mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_nonneg _) (by positivity))

private lemma norm_inv_qPochhammer_self_le {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    ‖(TauCeti.qPochhammer q q k)⁻¹‖ ≤
      2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖ := by
  have hqinf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q k
  have hinv : (TauCeti.qPochhammer q q k)⁻¹ =
      TauCeti.qPochhammerInf (q ^ (k + 1)) q / TauCeti.qPochhammerInf q q := by
    rw [← pow_succ' q k] at hfac
    have h1 : TauCeti.qPochhammer q q k ≠ 0 := left_ne_zero_of_mul (hfac ▸ hqinf)
    have h2 : TauCeti.qPochhammerInf (q ^ (k + 1)) q ≠ 0 := right_ne_zero_of_mul (hfac ▸ hqinf)
    rw [hfac]
    field_simp [h1, h2]
  rw [hinv, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  exact (norm_qPochhammerInf_pow_succ_le hq k).trans (by gcongr; linarith)

private lemma summable_succ_pow_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ k) * r ^ n := by
  rcases eq_or_ne r 0 with rfl | hr_ne
  · exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      rw [Finset.mem_singleton] at hn; simp [zero_pow hn]
  · have hrn : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
    have h := (summable_pow_mul_geometric_of_norm_lt_one k hrn).comp_injective Nat.succ_injective
    have h1 : Summable fun n : ℕ ↦ r * (((n + 1 : ℝ) ^ k) * r ^ n) :=
      h.congr fun n ↦ by simp only [Function.comp_apply, Nat.cast_succ, pow_succ']; ring
    exact (h1.mul_left r⁻¹).congr fun n ↦ by rw [← mul_assoc, inv_mul_cancel₀ hr_ne, one_mul]

private lemma qPochhammerInf_eq_tprod_nat {q : ℂ} (hq : ‖q‖ < 1) (w : ℂ) :
    TauCeti.qPochhammerInf w q = ∏' m : ℕ, (1 - w * q ^ m) := by
  have hm : Multipliable fun m : ℕ ↦ 1 - w * q ^ (m + 1) :=
    (TauCeti.multipliable_one_sub_pow_mul hq w).congr fun n ↦ by rw [mul_comm w]
  rw [TauCeti.qPochhammerInf_def, tprod_eq_zero_mul' (f := fun m : ℕ ↦ 1 - w * q ^ m) hm]
  simp only [pow_zero, mul_one]; exact congrArg _ (tprod_congr fun n ↦ by ring)

end Helpers

/-! ### Recurrences and shifted-product API -/

section RecurrencesAndProduct

/-- The Andrews--Crippa--Simon recurrence sequence:
$t_0(q) = 0$ and $t_{n + 1}(q) = f(n + 1) + (1 - q^n) t_n(q)$. -/
def acsSeq (f : ℕ → ℂ) (q : ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => f (n + 1) + (1 - q ^ n) * acsSeq f q n

/-- Base value `acsSeq f q 0 = 0`. -/
@[simp, grind =]
theorem acsSeq_zero (f : ℕ → ℂ) (q : ℂ) : acsSeq f q 0 = 0 := rfl

/-- Recurrence step for `acsSeq`. -/
@[simp, grind =]
theorem acsSeq_succ (f : ℕ → ℂ) (q : ℂ) (n : ℕ) :
    acsSeq f q (n + 1) = f (n + 1) + (1 - q ^ n) * acsSeq f q n := rfl

/-- Generalized Andrews--Crippa--Simon recurrence sequence:
$t_0(a, q) = 0$ and
$t_{n + 1}(a, q) = \frac{f(n + 1) - a f(n + 2)}{1 - a q^{n + 1}} +
\frac{1 - q^n}{1 - a q^{n + 1}} t_n(a, q)$. -/
noncomputable def genAcsSeq (f : ℕ → ℂ) (a q : ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 =>
    (f (n + 1) - a * f (n + 2)) / (1 - a * q ^ (n + 1)) +
      (1 - q ^ n) / (1 - a * q ^ (n + 1)) * genAcsSeq f a q n

/-- Base value `genAcsSeq f a q 0 = 0`. -/
@[simp, grind =]
theorem genAcsSeq_zero (f : ℕ → ℂ) (a q : ℂ) : genAcsSeq f a q 0 = 0 := rfl

/-- Recurrence step for `genAcsSeq`. -/
@[simp, grind =]
theorem genAcsSeq_succ (f : ℕ → ℂ) (a q : ℂ) (n : ℕ) :
    genAcsSeq f a q (n + 1) =
      (f (n + 1) - a * f (n + 2)) / (1 - a * q ^ (n + 1)) +
        (1 - q ^ n) / (1 - a * q ^ (n + 1)) * genAcsSeq f a q n := rfl

/-- At $a = 0$, `genAcsSeq f 0 q` reduces to `acsSeq f q`. -/
@[simp, grind =]
theorem genAcsSeq_zero_left (f : ℕ → ℂ) (q : ℂ) : genAcsSeq f 0 q = acsSeq f q := by
  ext n; induction n with
  | zero => rfl
  | succ n ih => simp [genAcsSeq_succ, acsSeq_succ, ih]

/-- Shifted finite product $\prod_{j = 0}^{k - 1} (a - q^{j + 1})$ occurring in generalized
Andrews--Crippa--Simon and Gupta--Kumar series. -/
noncomputable def prodSubPow (a q : ℂ) (k : ℕ) : ℂ :=
  ∏ j ∈ Finset.range k, (a - q ^ (j + 1))

/-- Definitional expansion of `prodSubPow`. -/
theorem prodSubPow_def (a q : ℂ) (k : ℕ) :
    prodSubPow a q k = ∏ j ∈ Finset.range k, (a - q ^ (j + 1)) :=
  rfl

/-- Base value `prodSubPow a q 0 = 1`. -/
@[simp, grind =]
theorem prodSubPow_zero (a q : ℂ) : prodSubPow a q 0 = 1 := by
  simp [prodSubPow_def]

/-- Inductive step `prodSubPow a q (k + 1) = prodSubPow a q k * (a - q ^ (k + 1))`. -/
theorem prodSubPow_succ (a q : ℂ) (k : ℕ) :
    prodSubPow a q (k + 1) = prodSubPow a q k * (a - q ^ (k + 1)) := by
  rw [prodSubPow_def, Finset.prod_range_succ, ← prodSubPow_def]

/-- Specialization at $a = 0$:
$\prod_{j = 0}^{k - 1} (-q^{j + 1}) = (-1)^k q^{\binom{k + 1}{2}}$. -/
theorem prodSubPow_zero_left (q : ℂ) (k : ℕ) :
    prodSubPow 0 q k = (-1 : ℂ) ^ k * q ^ ((k + 1).choose 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prodSubPow_succ, ih, zero_sub, choose_two_succ (k + 1), pow_succ (-1 : ℂ) k, pow_add q]
    ring

/-- Bridge between `prodSubPow` and `TauCeti.qPochhammer` for $a \ne 0$:
$\prod_{j = 0}^{k - 1} (a - q^{j + 1}) = (q / a; q)_k a^k$. -/
theorem prodSubPow_eq_qPochhammer {a : ℂ} (ha0 : a ≠ 0) (q : ℂ) (k : ℕ) :
    prodSubPow a q k = TauCeti.qPochhammer (q / a) q k * a ^ k := by
  have ha : a ^ k = ∏ _j ∈ Finset.range k, a := by simp
  rw [prodSubPow_def, TauCeti.qPochhammer_def, ha, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_; field_simp [ha0]; ring

/-- Exponential decay bound for `prodSubPow`: for $\lVert a \rVert < 1$ and $\lVert q \rVert < 1$,
there exist $C \ge 0$ and $0 \le \rho < 1$ with $\lVert \mathrm{prodSubPow}(a, q, k) \rVert \le
C \rho^k$ for all $k \in \mathbb{N}$. -/
theorem prodSubPow_norm_bound {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧ ∀ k : ℕ, ‖prodSubPow a q k‖ ≤ C * ρ ^ k := by
  set ρ : ℝ := (1 + ‖a‖) / 2
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ_lt : ρ < 1 := by dsimp only [ρ]; linarith
  obtain ⟨M, hM⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).comp
    (tendsto_add_atTop_nat 1)).eventually (eventually_le_nhds (by
      linarith : (0 : ℝ) < (1 - ‖a‖) / 2)) |>.exists_forall_of_atTop
  let C0 : ℝ := (Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
    fun k ↦ ‖prodSubPow a q k‖ / ρ ^ k
  have hC0 : 0 ≤ C0 := le_trans (div_nonneg (norm_nonneg _) (pow_nonneg hρ_pos.le 0))
    (Finset.le_sup' (fun k ↦ ‖prodSubPow a q k‖ / ρ ^ k) (Finset.mem_range.mpr (Nat.succ_pos M)))
  refine ⟨C0, ρ, hC0, hρ_pos.le, hρ_lt, fun k ↦ ?_⟩
  rcases le_or_gt k M with hkM | hkM
  · exact (div_le_iff₀ (pow_pos hρ_pos k)).mp
      (Finset.le_sup' (f := fun j ↦ ‖prodSubPow a q j‖ / ρ ^ j)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hkM)))
  · have hsplit : prodSubPow a q k =
        prodSubPow a q M * ∏ j ∈ Finset.Ico M k, (a - q ^ (j + 1)) := by
      rw [prodSubPow_def, prodSubPow_def, ← Finset.prod_range_mul_prod_Ico _ hkM.le]
    have htail : ‖∏ j ∈ Finset.Ico M k, (a - q ^ (j + 1))‖ ≤ ρ ^ (k - M) := by
      rw [norm_prod]
      calc (∏ j ∈ Finset.Ico M k, ‖a - q ^ (j + 1)‖)
          ≤ ∏ _j ∈ Finset.Ico M k, ρ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ by
              have hjM := (Finset.mem_Ico.mp hj).1
              have hqM : ‖q ^ (j + 1)‖ ≤ (1 - ‖a‖) / 2 := by
                simpa [norm_pow] using hM j hjM
              exact (norm_sub_le a _).trans (by dsimp only [ρ]; linarith)
        _ = ρ ^ (k - M) := by simp [Finset.prod_const]
    have hMbd : ‖prodSubPow a q M‖ ≤ C0 * ρ ^ M := (div_le_iff₀ (pow_pos hρ_pos M)).mp
      (Finset.le_sup' (f := fun j ↦ ‖prodSubPow a q j‖ / ρ ^ j)
        (Finset.mem_range.mpr (Nat.lt_succ_self M)))
    rw [hsplit, norm_mul]
    calc ‖prodSubPow a q M‖ * ‖∏ j ∈ Finset.Ico M k, (a - q ^ (j + 1))‖
        ≤ (C0 * ρ ^ M) * ρ ^ (k - M) := mul_le_mul hMbd htail (norm_nonneg _) (by positivity)
      _ = C0 * ρ ^ k := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hkM.le]

/-- $q$-binomial generating series for `prodSubPow`: for $\lVert a \rVert < 1$,
$\lVert q \rVert < 1$, and $m \in \mathbb{N}$,
$$\sum_{n = 0}^\infty \frac{\prod_{j = 0}^{n - 1} (a - q^{j + 1})}{(q; q)_n} (q^m)^n
= \frac{(q^{m + 1}; q)_\infty}{(a q^m; q)_\infty}.$$ -/
theorem tsum_prodSubPow_mul_pow {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) (m : ℕ) :
    Summable (fun n : ℕ ↦ prodSubPow a q n / TauCeti.qPochhammer q q n * (q ^ m) ^ n) ∧
    (∑' n : ℕ, prodSubPow a q n / TauCeti.qPochhammer q q n * (q ^ m) ^ n) =
      TauCeti.qPochhammerInf (q ^ (m + 1)) q / TauCeti.qPochhammerInf (a * q ^ m) q := by
  by_cases ha0 : a = 0
  · subst ha0
    have he : ∀ n : ℕ, prodSubPow 0 q n / TauCeti.qPochhammer q q n * (q ^ m) ^ n =
        (-1 : ℂ) ^ n * q ^ (n.choose 2) * (q ^ (m + 1)) ^ n / TauCeti.qPochhammer q q n := by
      intro n
      rw [prodSubPow_zero_left, choose_two_succ, pow_add q, pow_succ' q m, mul_pow, ← pow_mul]
      ring
    exact ⟨(QCalculus.summable_norm_euler_qPochhammerInf hq (q ^ (m + 1))).of_norm.congr fun n ↦
        (he n).symm,
      (tsum_congr he).trans (by
        rw [QCalculus.tsum_euler_qPochhammerInf hq (q ^ (m + 1)), zero_mul,
          TauCeti.qPochhammerInf_zero_left, div_one])⟩
  · have haqm : ‖a * q ^ m‖ < 1 := (norm_mul_pow_le hq a m).trans_lt ha
    have he : ∀ n : ℕ, prodSubPow a q n / TauCeti.qPochhammer q q n * (q ^ m) ^ n =
        TauCeti.qPochhammer (q / a) q n / TauCeti.qPochhammer q q n * (a * q ^ m) ^ n := fun n ↦ by
      rw [prodSubPow_eq_qPochhammer ha0 q n, mul_pow]; ring
    have hts := QCalculus.tsum_qBinomial (q / a) hq haqm
    rw [show q / a * (a * q ^ m) = q ^ (m + 1) by rw [pow_succ']; field_simp [ha0]] at hts
    exact ⟨(QCalculus.summable_qBinomial_term (q / a) hq haqm).congr fun n ↦ (he n).symm,
      (tsum_congr he).trans hts⟩

end RecurrencesAndProduct

/-! ### Telescoping, growth bounds, and generating-function iteration -/

section MasterLimits

private lemma genAcs_telescoping (f : ℕ → ℂ) {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) (l : ℕ) :
    (∑ n ∈ Finset.Icc 1 l, f n) - a / (1 - a) * f (l + 1) -
        (1 - a * q ^ l) / (1 - a) * genAcsSeq f a q l =
      -(a / (1 - a) * f 1) + ∑ k ∈ Finset.range l, q ^ k * genAcsSeq f a q k := by
  have h1a : 1 - a ≠ 0 := by simpa using one_sub_a_mul_pow_ne_zero ha hq 0
  induction l with
  | zero => simp
  | succ l ih =>
    have hsplit : (∑ n ∈ Finset.Icc 1 (l + 1), f n) = (∑ n ∈ Finset.Icc 1 l, f n) + f (l + 1) := by
      rw [← Finset.Ico_succ_right_eq_Icc, ← Finset.Ico_succ_right_eq_Icc,
        Order.succ_eq_add_one, Order.succ_eq_add_one,
        Finset.sum_Ico_succ_top (by omega : 1 ≤ l + 1)]
    have hrec : (1 - a * q ^ (l + 1)) * genAcsSeq f a q (l + 1) =
        f (l + 1) - a * f (l + 2) + (1 - q ^ l) * genAcsSeq f a q l := by
      rw [genAcsSeq_succ]; field_simp [one_sub_a_mul_pow_ne_zero ha hq (l + 1)]
    rw [hsplit, Finset.sum_range_succ, ← add_assoc, ← ih, show l + 1 + 1 = l + 2 from rfl]
    field_simp [h1a]
    linear_combination -hrec

private lemma tsum_prodSubPow_div_qPochhammer {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) :
    Summable (fun k : ℕ ↦ prodSubPow a q k / TauCeti.qPochhammer q q (k + 1)) ∧
    (∑' k : ℕ, prodSubPow a q k / TauCeti.qPochhammer q q (k + 1)) = 1 / (1 - a) := by
  let B : ℕ → ℂ := fun k ↦ ∏ j ∈ Finset.range k, (a - q ^ j)
  have hB0 : B 0 = 1 := by simp [B]
  have hB_succ : ∀ k : ℕ, B (k + 1) = (a - 1) * prodSubPow a q k := fun k ↦ by
    dsimp only [B]; rw [prodSubPow_def, Finset.prod_range_succ', pow_zero, mul_comm]
  have hB_sum : Summable (fun k : ℕ ↦ B k / TauCeti.qPochhammer q q k) ∧
      (∑' k : ℕ, B k / TauCeti.qPochhammer q q k) = 0 := by
    by_cases ha0 : a = 0
    · subst ha0
      have he : ∀ k : ℕ, B k / TauCeti.qPochhammer q q k =
          (-1 : ℂ) ^ k * q ^ (k.choose 2) * (1 : ℂ) ^ k / TauCeti.qPochhammer q q k := fun k ↦ by
        have hB : B k = (-1 : ℂ) ^ k * q ^ (k.choose 2) := by
          induction k with
          | zero => simp [B]
          | succ k ih =>
            dsimp only [B] at ih ⊢
            rw [Finset.prod_range_succ, ih, zero_sub, choose_two_succ,
              pow_succ (-1 : ℂ) k, pow_add q]; ring
        rw [hB, one_pow, mul_one]
      have hts := QCalculus.tsum_euler_qPochhammerInf hq (1 : ℂ)
      rw [TauCeti.qPochhammerInf_one_left] at hts
      exact ⟨(QCalculus.summable_norm_euler_qPochhammerInf hq 1).of_norm.congr fun k ↦ (he k).symm,
        (tsum_congr he).trans hts⟩
    · have he : ∀ k : ℕ, B k / TauCeti.qPochhammer q q k =
          TauCeti.qPochhammer (1 / a) q k / TauCeti.qPochhammer q q k * a ^ k := fun k ↦ by
        have ha' : a ^ k = ∏ _j ∈ Finset.range k, a := by simp
        have hB : B k = TauCeti.qPochhammer (1 / a) q k * a ^ k := by
          rw [TauCeti.qPochhammer_def, ha', ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ ↦ ?_; field_simp [ha0]
        rw [hB]; ring
      have hts := QCalculus.tsum_qBinomial (1 / a) hq ha
      rw [one_div_mul_cancel ha0, TauCeti.qPochhammerInf_one_left, zero_div] at hts
      exact ⟨(QCalculus.summable_qBinomial_term (1 / a) hq ha).congr fun k ↦ (he k).symm,
        (tsum_congr he).trans hts⟩
  have h1a : 1 - a ≠ 0 := by simpa using one_sub_a_mul_pow_ne_zero ha hq 0
  have ha1 : a - 1 ≠ 0 := fun h ↦ h1a (by linear_combination -h)
  have hs1 : Summable fun k : ℕ ↦ prodSubPow a q k / TauCeti.qPochhammer q q (k + 1) := by
    have hshift := (summable_nat_add_iff 1).2 hB_sum.1
    exact (hshift.mul_left (a - 1)⁻¹).congr fun k ↦ by
      rw [hB_succ, mul_div_assoc', inv_mul_cancel_left₀ ha1]
  have hsum_val := hB_sum.2
  rw [hB_sum.1.tsum_eq_zero_add, hB0, TauCeti.qPochhammer_zero, div_one] at hsum_val
  have hsplit : (∑' k : ℕ, B (k + 1) / TauCeti.qPochhammer q q (k + 1)) =
      (a - 1) * ∑' k : ℕ, prodSubPow a q k / TauCeti.qPochhammer q q (k + 1) := by
    rw [← hs1.tsum_mul_left]; exact tsum_congr fun k ↦ by rw [hB_succ, mul_div_assoc']
  rw [hsplit] at hsum_val
  exact ⟨hs1, eq_div_of_mul_eq h1a (by linear_combination -hsum_val)⟩

private lemma genAcsSeq_growth_bound {f : ℕ → ℂ} {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1)
    {C r : ℝ} {d : ℕ} (hC0 : 0 ≤ C) (hr1 : 1 ≤ r)
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ d * r ^ n) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ n : ℕ, ‖genAcsSeq f a q n‖ ≤ C' * (n : ℝ) ^ (d + 1) * r ^ n := by
  let α : ℝ := 1 + ‖a‖ * ‖q‖ / (1 - ‖a‖)
  have hα : 0 ≤ α := by dsimp only [α]; have := sub_pos.mpr ha; positivity
  let M : ℝ := Real.exp (α / (1 - ‖q‖))
  let C1 : ℝ := (C + ‖a‖ * C * 2 ^ d * r) / (1 - ‖a‖)
  have hC1 : 0 ≤ C1 := div_nonneg (by positivity) (sub_pos.mpr ha).le
  let P : ℕ → ℝ := fun m ↦ ∏ j ∈ Finset.range m, Real.exp (α * ‖q‖ ^ j)
  have hP_le : ∀ m : ℕ, P m ≤ M := fun m ↦ by
    dsimp only [P, M]; rw [← Real.exp_sum]; apply Real.exp_le_exp.mpr
    rw [← Finset.mul_sum]
    have hgeom : (∑ j ∈ Finset.range m, ‖q‖ ^ j) ≤ (1 - ‖q‖)⁻¹ := by
      rw [← tsum_geometric_of_lt_one (norm_nonneg q) hq]
      exact (summable_geometric_of_lt_one (norm_nonneg q) hq).sum_le_tsum _
        fun _ _ ↦ pow_nonneg (norm_nonneg q) _
    exact (mul_le_mul_of_nonneg_left hgeom hα).trans_eq (div_eq_mul_inv α _).symm
  have hP_ge : ∀ m : ℕ, 1 ≤ P m := fun m ↦
    Finset.one_le_prod₀ fun j _ ↦ Real.one_le_exp (mul_nonneg hα (pow_nonneg (norm_nonneg q) j))
  have hw : ∀ m : ℕ, ‖(1 - q ^ m) / (1 - a * q ^ (m + 1))‖ ≤ Real.exp (α * ‖q‖ ^ m) := fun m ↦ by
    have hnum : ‖1 - q ^ m‖ ≤ Real.exp (‖q‖ ^ m) :=
      ((norm_sub_le (1 : ℂ) _).trans (by rw [norm_one, norm_pow])).trans
        ((add_comm (1 : ℝ) _).trans_le (Real.add_one_le_exp _))
    have hden_ge : 1 - ‖a‖ * ‖q‖ ^ (m + 1) ≤ ‖1 - a * q ^ (m + 1)‖ := by
      have := norm_sub_norm_le (1 : ℂ) (a * q ^ (m + 1))
      rw [norm_one, norm_mul, norm_pow] at this; exact this
    have haq_pos : 0 < 1 - ‖a‖ * ‖q‖ ^ (m + 1) := by
      have : ‖a‖ * ‖q‖ ^ (m + 1) ≤ ‖a‖ :=
        mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)
      linarith
    have hinv : ‖1 - a * q ^ (m + 1)‖⁻¹ ≤ Real.exp (‖a‖ * ‖q‖ ^ (m + 1) / (1 - ‖a‖)) := by
      have h1 : (1 - ‖a‖ * ‖q‖ ^ (m + 1))⁻¹ =
          1 + (‖a‖ * ‖q‖ ^ (m + 1)) / (1 - ‖a‖ * ‖q‖ ^ (m + 1)) := by
        field_simp [haq_pos.ne']; ring
      have h2 : 1 - ‖a‖ ≤ 1 - ‖a‖ * ‖q‖ ^ (m + 1) := by
        have := mul_le_of_le_one_right (norm_nonneg a)
          (pow_le_one₀ (norm_nonneg q) hq.le (n := m + 1))
        linarith
      calc ‖1 - a * q ^ (m + 1)‖⁻¹ ≤ (1 - ‖a‖ * ‖q‖ ^ (m + 1))⁻¹ := inv_anti₀ haq_pos hden_ge
        _ ≤ 1 + (‖a‖ * ‖q‖ ^ (m + 1)) / (1 - ‖a‖) := by rw [h1]; gcongr
        _ ≤ Real.exp (‖a‖ * ‖q‖ ^ (m + 1) / (1 - ‖a‖)) :=
            (add_comm (1 : ℝ) _).trans_le (Real.add_one_le_exp _)
    rw [norm_div, div_eq_mul_inv]
    calc ‖1 - q ^ m‖ * ‖1 - a * q ^ (m + 1)‖⁻¹
        ≤ Real.exp (‖q‖ ^ m) * Real.exp (‖a‖ * ‖q‖ ^ (m + 1) / (1 - ‖a‖)) :=
          mul_le_mul hnum hinv (inv_nonneg.mpr (norm_nonneg _)) (Real.exp_pos _).le
      _ = Real.exp (α * ‖q‖ ^ m) := by
          rw [← Real.exp_add]; congr 1; dsimp only [α]; rw [pow_succ']; ring
  let g : ℕ → ℝ := fun m ↦ ‖(f (m + 1) - a * f (m + 2)) / (1 - a * q ^ (m + 1))‖
  have hg_le : ∀ m : ℕ, g m ≤ C1 * ((m + 1 : ℝ) ^ d) * r ^ (m + 1) := fun m ↦ by
    have hden_ge : 1 - ‖a‖ ≤ ‖1 - a * q ^ (m + 1)‖ := by
      have := norm_sub_norm_le (1 : ℂ) (a * q ^ (m + 1))
      rw [norm_one] at this; linarith [norm_mul_pow_le hq a (m + 1)]
    have hf1 := hf (m + 1) (Nat.succ_pos m)
    have hf2 := hf (m + 2) (Nat.succ_pos (m + 1))
    have h2m : (m + 2 : ℝ) ^ d ≤ 2 ^ d * (m + 1 : ℝ) ^ d := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) d
    dsimp only [g, C1]
    rw [norm_div]
    refine (div_le_div_of_nonneg_left (norm_nonneg _) (sub_pos.mpr ha) hden_ge).trans ?_
    calc (‖f (m + 1) - a * f (m + 2)‖) / (1 - ‖a‖)
        ≤ (‖f (m + 1)‖ + ‖a‖ * ‖f (m + 2)‖) / (1 - ‖a‖) :=
          div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (by rw [norm_mul]))
            (sub_pos.mpr ha).le
      _ ≤ (C * ((m + 1 : ℕ) : ℝ) ^ d * r ^ (m + 1) +
            ‖a‖ * (C * ((m + 2 : ℕ) : ℝ) ^ d * r ^ (m + 2))) / (1 - ‖a‖) := by gcongr
      _ ≤ (C * (m + 1 : ℝ) ^ d * r ^ (m + 1) +
            ‖a‖ * (C * (2 ^ d * (m + 1 : ℝ) ^ d) * (r ^ (m + 1) * r))) / (1 - ‖a‖) := by
          push_cast; rw [pow_succ r (m + 1)]; gcongr
      _ = (C + ‖a‖ * C * 2 ^ d * r) / (1 - ‖a‖) * ((m + 1 : ℝ) ^ d) * r ^ (m + 1) := by ring
  have hind : ∀ n : ℕ, ‖genAcsSeq f a q n‖ ≤ P n * ∑ m ∈ Finset.range n, g m := fun n ↦ by
    induction n with
    | zero => simp [P]
    | succ n ih =>
      have hP_succ : P (n + 1) = P n * Real.exp (α * ‖q‖ ^ n) := by
        dsimp only [P]; rw [Finset.prod_range_succ]
      rw [genAcsSeq_succ, Finset.sum_range_succ, hP_succ, mul_add]
      have h1 : g n ≤ (P n * Real.exp (α * ‖q‖ ^ n)) * g n :=
        le_mul_of_one_le_left (norm_nonneg _)
          (one_le_mul_of_one_le_of_one_le (hP_ge n)
            (Real.one_le_exp (mul_nonneg hα (pow_nonneg (norm_nonneg q) n))))
      have h2 : ‖(1 - q ^ n) / (1 - a * q ^ (n + 1)) * genAcsSeq f a q n‖ ≤
          (P n * Real.exp (α * ‖q‖ ^ n)) * ∑ m ∈ Finset.range n, g m := by
        rw [norm_mul]
        exact (mul_le_mul (hw n) ih (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
      exact (norm_add_le _ _).trans (by dsimp only [P, g] at h1 h2 ⊢; linarith)
  refine ⟨M * C1, mul_nonneg (Real.exp_pos _).le hC1, fun n ↦ ?_⟩
  have hsum : (∑ m ∈ Finset.range n, g m) ≤ C1 * (n : ℝ) ^ (d + 1) * r ^ n := by
    calc (∑ m ∈ Finset.range n, g m)
        ≤ ∑ _m ∈ Finset.range n, C1 * (n : ℝ) ^ d * r ^ n :=
          Finset.sum_le_sum fun m hm ↦ (hg_le m).trans <| by
            have hmn : m + 1 ≤ n := Finset.mem_range.mp hm
            have hmR : (m + 1 : ℝ) ≤ n := by exact_mod_cast hmn
            gcongr
      _ = C1 * (n : ℝ) ^ (d + 1) * r ^ n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ' (n : ℝ) d]; ring
  exact (hind n).trans ((mul_le_mul (hP_le n) hsum (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (Real.exp_pos _).le).trans_eq (by ring))

private lemma genAcs_gf_functional_eq {f : ℕ → ℂ} {a q z : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1)
    (hs_Tz : Summable fun n : ℕ ↦ genAcsSeq f a q n * z ^ n)
    (hs_Tqz : Summable fun n : ℕ ↦ genAcsSeq f a q n * (q * z) ^ n)
    (hs_Fz : Summable fun m : ℕ ↦ f (m + 1) * z ^ m) :
    (1 - z) * (∑' n : ℕ, genAcsSeq f a q n * z ^ n) =
      (z - a) * (∑' m : ℕ, f (m + 1) * z ^ m) + a * f 1 -
        (z - a) * (∑' n : ℕ, genAcsSeq f a q n * (q * z) ^ n) := by
  let t := genAcsSeq f a q
  let T : ℂ → ℂ := fun w ↦ ∑' n : ℕ, t n * w ^ n
  let F : ℂ → ℂ := fun w ↦ ∑' m : ℕ, f (m + 1) * w ^ m
  have h2 : T z = ∑' n : ℕ, t (n + 1) * z ^ (n + 1) := by
    dsimp only [T]; rw [hs_Tz.tsum_eq_zero_add, show t 0 * z ^ 0 = 0 by simp [t], zero_add]
  have h3 : T (q * z) = ∑' n : ℕ, t (n + 1) * (q * z) ^ (n + 1) := by
    dsimp only [T]
    rw [hs_Tqz.tsum_eq_zero_add, show t 0 * (q * z) ^ 0 = 0 by simp [t], zero_add]
  have hF_shift : F z = f 1 + ∑' n : ℕ, f (n + 2) * z ^ (n + 1) := by
    dsimp only [F]; rw [hs_Fz.tsum_eq_zero_add]; simp
  have hF2 : Summable fun n : ℕ ↦ f (n + 2) * z ^ (n + 1) :=
    hs_Fz.comp_injective Nat.succ_injective
  have hF_z : Summable fun n : ℕ ↦ f (n + 1) * z ^ (n + 1) :=
    (hs_Fz.mul_right z).congr fun n ↦ by rw [pow_succ']; ring
  have hTz1 : Summable fun n : ℕ ↦ t n * z ^ (n + 1) :=
    (hs_Tz.mul_right z).congr fun n ↦ by rw [pow_succ']; ring
  have hTqz1 : Summable fun n : ℕ ↦ t n * (q * z) ^ n * z := hs_Tqz.mul_right z
  have hcomb : T z - a * T (q * z) = (z * F z - a * (F z - f 1)) + (z * T z - z * T (q * z)) := by
    have hterm : T z - a * T (q * z) =
        (∑' n : ℕ, f (n + 1) * z ^ (n + 1)) - a * (∑' n : ℕ, f (n + 2) * z ^ (n + 1)) +
          ((∑' n : ℕ, t n * z ^ (n + 1)) - ∑' n : ℕ, t n * (q * z) ^ n * z) := by
      have ht1 : Summable fun n : ℕ ↦ t (n + 1) * z ^ (n + 1) :=
        hs_Tz.comp_injective Nat.succ_injective
      have htq : Summable fun n : ℕ ↦ a * (t (n + 1) * (q * z) ^ (n + 1)) :=
        (hs_Tqz.comp_injective Nat.succ_injective).mul_left a
      rw [h2, h3, ← tsum_mul_left, ← tsum_mul_left, ← ht1.tsum_sub htq,
        ← hF_z.tsum_sub (hF2.mul_left a), ← hTz1.tsum_sub hTqz1,
        ← (hF_z.sub (hF2.mul_left a)).tsum_add (hTz1.sub hTqz1)]
      refine tsum_congr fun n ↦ ?_
      have hrec : (1 - a * q ^ (n + 1)) * t (n + 1) =
          f (n + 1) - a * f (n + 2) + (1 - q ^ n) * t n := by
        dsimp only [t]; rw [genAcsSeq_succ]; field_simp [one_sub_a_mul_pow_ne_zero ha hq (n + 1)]
      have hmul := congrArg (· * z ^ (n + 1)) hrec
      rw [mul_pow, mul_pow]
      rw [pow_succ' z n] at hmul ⊢
      linear_combination hmul
    have hzF : z * F z = ∑' n : ℕ, f (n + 1) * z ^ (n + 1) := by
      dsimp only [F]; rw [← tsum_mul_left]
      exact tsum_congr fun n ↦ by rw [pow_succ']; ring
    have hzT : z * T z = ∑' n : ℕ, t n * z ^ (n + 1) := by
      dsimp only [T]; rw [← tsum_mul_left]
      exact tsum_congr fun n ↦ by rw [pow_succ']; ring
    have hzTq : z * T (q * z) = ∑' n : ℕ, t n * (q * z) ^ n * z := by
      dsimp only [T]; rw [← tsum_mul_left]
      exact tsum_congr fun n ↦ by ring
    rw [hterm, hzF, hzT, hzTq, hF_shift, add_sub_cancel_left]
  linear_combination hcomb

private lemma genAcs_gf_remainder_tendsto_zero {f : ℕ → ℂ} {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1)
    {C' r : ℝ} {d : ℕ} (hC' : 0 ≤ C') (hr1 : 1 ≤ r) (hrq : r * ‖q‖ < 1)
    (ht_bd : ∀ n : ℕ, ‖genAcsSeq f a q n‖ ≤ C' * (n : ℝ) ^ (d + 1) * r ^ n)
    (hs_T : ∀ {z : ℂ}, r * ‖z‖ < 1 → Summable fun n : ℕ ↦ ‖genAcsSeq f a q n * z ^ n‖) :
    Tendsto (fun K : ℕ ↦
      prodSubPow a q K / TauCeti.qPochhammer q q K *
        ∑' n : ℕ, genAcsSeq f a q n * (q ^ (K + 1)) ^ n) atTop (𝓝 0) := by
  let t := genAcsSeq f a q
  let T : ℂ → ℂ := fun z ↦ ∑' n : ℕ, t n * z ^ n
  have hqk_lt : ∀ k : ℕ, r * ‖q ^ (k + 1)‖ < 1 := fun k ↦ by
    rw [norm_pow]
    have hqp : ‖q‖ ^ (k + 1) ≤ ‖q‖ :=
      pow_le_of_le_one (norm_nonneg q) hq.le (Nat.succ_ne_zero k)
    exact (mul_le_mul_of_nonneg_left hqp (zero_le_one.trans hr1)).trans_lt hrq
  have hT0 : Tendsto (fun K : ℕ ↦ T (q ^ (K + 1))) atTop (𝓝 0) := by
    have hsumM := summable_succ_pow_mul_geom (mul_nonneg (zero_le_one.trans hr1) (norm_nonneg q))
      hrq (d + 1)
    let M : ℝ := C' * ∑' n : ℕ, ((n + 1 : ℝ) ^ (d + 1) * (r * ‖q‖) ^ n)
    have hqK : Tendsto (fun K : ℕ ↦ r * ‖q‖ ^ (K + 1) * M) atTop (𝓝 0) := by
      have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).comp
        (tendsto_add_atTop_nat 1)
      simpa only [mul_zero, zero_mul, Function.comp_apply] using
        (tendsto_const_nhds.mul hp).mul_const M
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun K ↦ ?_) hqK)
    rw [sub_zero]
    have hT_shift : T (q ^ (K + 1)) = ∑' n : ℕ, t (n + 1) * (q ^ (K + 1)) ^ (n + 1) := by
      dsimp only [T]; rw [(hs_T (hqk_lt K)).of_norm.tsum_eq_zero_add,
        show t 0 * (q ^ (K + 1)) ^ 0 = 0 by simp [t], zero_add]
    have hsK_shift : Summable fun n : ℕ ↦ ‖t (n + 1) * (q ^ (K + 1)) ^ (n + 1)‖ :=
      (summable_nat_add_iff 1).2 (hs_T (hqk_lt K))
    rw [hT_shift]
    refine (norm_tsum_le_tsum_norm hsK_shift).trans ?_
    have hbd : ∀ n : ℕ, ‖t (n + 1) * (q ^ (K + 1)) ^ (n + 1)‖ ≤
        (r * ‖q‖ ^ (K + 1)) * (C' * ((n + 1 : ℝ) ^ (d + 1) * (r * ‖q‖) ^ n)) := fun n ↦ by
      rw [norm_mul, norm_pow, norm_pow]
      have hqpow : ‖q‖ ^ (K + 1) ≤ ‖q‖ :=
        pow_le_of_le_one (norm_nonneg q) hq.le (Nat.succ_ne_zero K)
      calc ‖t (n + 1)‖ * (‖q‖ ^ (K + 1)) ^ (n + 1)
          ≤ (C' * ((n + 1 : ℝ) ^ (d + 1)) * r ^ (n + 1)) *
              (‖q‖ ^ (K + 1) * (‖q‖ ^ (K + 1)) ^ n) := by
            rw [pow_succ' (‖q‖ ^ (K + 1)) n]
            gcongr
            exact (ht_bd (n + 1)).trans_eq (by push_cast; rfl)
        _ ≤ (C' * ((n + 1 : ℝ) ^ (d + 1)) * r ^ (n + 1)) * (‖q‖ ^ (K + 1) * ‖q‖ ^ n) := by gcongr
        _ = (r * ‖q‖ ^ (K + 1)) * (C' * ((n + 1 : ℝ) ^ (d + 1) * (r * ‖q‖) ^ n)) := by
            rw [pow_succ' r n, mul_pow]; ring
    exact (hsK_shift.tsum_le_tsum hbd ((hsumM.mul_left C').mul_left (r * ‖q‖ ^ (K + 1)))).trans_eq
      (by rw [tsum_mul_left, tsum_mul_left])
  obtain ⟨CA, ρ, hCA, hρ0, hρ1, hA⟩ := prodSubPow_norm_bound ha hq
  let Cq : ℝ := 2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  have hbd_fac : ∀ K : ℕ, ‖prodSubPow a q K / TauCeti.qPochhammer q q K‖ ≤ CA * Cq := fun K ↦ by
    rw [div_eq_mul_inv, norm_mul]
    have hCq : 0 ≤ Cq := by dsimp only [Cq]; positivity
    calc ‖prodSubPow a q K‖ * ‖(TauCeti.qPochhammer q q K)⁻¹‖
        ≤ (CA * ρ ^ K) * Cq :=
          mul_le_mul (hA K) (norm_inv_qPochhammer_self_le hq K) (norm_nonneg _)
            (mul_nonneg hCA (pow_nonneg hρ0 K))
      _ = (CA * Cq) * ρ ^ K := by ring
      _ ≤ CA * Cq := mul_le_of_le_one_right (mul_nonneg hCA hCq) (pow_le_one₀ hρ0 hρ1.le)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun K ↦ ?_)
    (by simpa only [norm_zero, mul_zero] using (tendsto_const_nhds (x := CA * Cq)).mul hT0.norm))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hbd_fac K) (norm_nonneg _)

private lemma genAcs_limit_of_bound {f : ℕ → ℂ} {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1)
    {C r : ℝ} {d : ℕ} (hC0 : 0 ≤ C) (hr1 : 1 ≤ r) (hrq : r * ‖q‖ < 1) (ha_r : a = 0 ∨ r = 1)
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ d * r ^ n) :
    Summable (fun k : ℕ ↦ prodSubPow a q (k + 1) / TauCeti.qPochhammer q q (k + 1) *
      ∑' m : ℕ, f (m + 1) * (q ^ (k + 1)) ^ m) ∧
    Tendsto (fun l : ℕ ↦
      (∑ n ∈ Finset.Icc 1 l, f n) - a / (1 - a) * f (l + 1) -
        (1 - a * q ^ l) / (1 - a) * genAcsSeq f a q l) atTop
      (𝓝 (-∑' k : ℕ, prodSubPow a q (k + 1) / TauCeti.qPochhammer q q (k + 1) *
        ∑' m : ℕ, f (m + 1) * (q ^ (k + 1)) ^ m)) := by
  obtain ⟨C', hC', ht_bd⟩ := genAcsSeq_growth_bound ha hq hC0 hr1 hf
  let t := genAcsSeq f a q
  have hs_T : ∀ {z : ℂ}, r * ‖z‖ < 1 → Summable fun n : ℕ ↦ ‖t n * z ^ n‖ := fun {z} hrz ↦ by
    have hrz0 : 0 ≤ r * ‖z‖ := mul_nonneg (zero_le_one.trans hr1) (norm_nonneg z)
    have hrz' : ‖r * ‖z‖‖ < 1 := by rwa [Real.norm_of_nonneg hrz0]
    refine ((summable_pow_mul_geometric_of_norm_lt_one (d + 1) hrz').mul_left C').of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_right (ht_bd n) (pow_nonneg (norm_nonneg z) n)).trans_eq
      (by rw [mul_pow]; ring)
  have hs_F : ∀ {z : ℂ}, r * ‖z‖ < 1 → Summable fun m : ℕ ↦ ‖f (m + 1) * z ^ m‖ := fun {z} hrz ↦ by
    have hrz0 : 0 ≤ r * ‖z‖ := mul_nonneg (zero_le_one.trans hr1) (norm_nonneg z)
    refine ((summable_succ_pow_mul_geom hrz0 hrz d).mul_left (C * r)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    rw [norm_mul, norm_pow]
    have hfm : ‖f (m + 1)‖ ≤ C * (m + 1 : ℝ) ^ d * r ^ (m + 1) := by
      simpa using hf (m + 1) (Nat.succ_pos m)
    exact (mul_le_mul_of_nonneg_right hfm (pow_nonneg (norm_nonneg z) m)).trans_eq
      (by rw [pow_succ r m, mul_pow]; ring)
  let T : ℂ → ℂ := fun z ↦ ∑' n : ℕ, t n * z ^ n
  let F : ℂ → ℂ := fun z ↦ ∑' m : ℕ, f (m + 1) * z ^ m
  have hqk_lt : ∀ k : ℕ, r * ‖q ^ (k + 1)‖ < 1 := fun k ↦ by
    rw [norm_pow]
    have hqp : ‖q‖ ^ (k + 1) ≤ ‖q‖ :=
      pow_le_of_le_one (norm_nonneg q) hq.le (Nat.succ_ne_zero k)
    exact (mul_le_mul_of_nonneg_left hqp (zero_le_one.trans hr1)).trans_lt hrq
  have hR_lim := genAcs_gf_remainder_tendsto_zero ha hq hC' hr1 hrq ht_bd hs_T
  have hF_bd : ∀ k : ℕ, ‖F (q ^ (k + 1))‖ ≤
      C * r * ∑' m : ℕ, ((m + 1 : ℝ) ^ d * (r * ‖q‖) ^ m) := fun k ↦ by
    have hsm := hs_F (hqk_lt k)
    refine (norm_tsum_le_tsum_norm hsm).trans ?_
    have hrq0 : 0 ≤ r * ‖q‖ := mul_nonneg (zero_le_one.trans hr1) (norm_nonneg q)
    have hsum_m := (summable_succ_pow_mul_geom hrq0 hrq d).mul_left (C * r)
    refine (hsm.tsum_le_tsum (fun m ↦ ?_) hsum_m).trans_eq tsum_mul_left
    have hfm : ‖f (m + 1)‖ ≤ C * (m + 1 : ℝ) ^ d * r ^ (m + 1) := by
      simpa using hf (m + 1) (Nat.succ_pos m)
    have hqpow : ‖q ^ (k + 1)‖ ≤ ‖q‖ := by
      rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg q) hq.le (Nat.succ_ne_zero k)
    rw [norm_mul, norm_pow]
    calc ‖f (m + 1)‖ * ‖q ^ (k + 1)‖ ^ m
        ≤ (C * (m + 1 : ℝ) ^ d * r ^ (m + 1)) * ‖q‖ ^ m := by gcongr
      _ = C * r * ((m + 1 : ℝ) ^ d * (r * ‖q‖) ^ m) := by rw [pow_succ' r m, mul_pow]; ring
  let MF : ℝ := C * r * ∑' m : ℕ, ((m + 1 : ℝ) ^ d * (r * ‖q‖) ^ m)
  have hsum_F : Summable fun k : ℕ ↦
      prodSubPow a q (k + 1) / TauCeti.qPochhammer q q (k + 1) * F (q ^ (k + 1)) := by
    let Cq : ℝ := 2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
    rcases ha_r with rfl | rfl
    · have hs_eul := (QCalculus.summable_norm_euler_qPochhammerInf hq (q : ℂ)).comp_injective
        Nat.succ_injective
      refine Summable.of_norm_bounded (hs_eul.mul_left MF) fun k ↦ ?_
      rw [norm_mul, Function.comp_apply, mul_comm MF]
      refine mul_le_mul (le_of_eq ?_) (hF_bd k) (norm_nonneg _) (norm_nonneg _)
      congr 1
      rw [prodSubPow_zero_left, choose_two_succ (k + 1), pow_add q, ← mul_assoc]
    · obtain ⟨CA, ρ, hCA, hρ0, hρ1, hA⟩ := prodSubPow_norm_bound ha hq
      refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hρ0 hρ1).mul_left
        (CA * ρ * Cq * MF)) fun k ↦ ?_
      rw [norm_mul, div_eq_mul_inv, norm_mul]
      have hbd1 : ‖prodSubPow a q (k + 1)‖ * ‖(TauCeti.qPochhammer q q (k + 1))⁻¹‖ ≤
          CA * ρ * Cq * ρ ^ k := by
        calc ‖prodSubPow a q (k + 1)‖ * ‖(TauCeti.qPochhammer q q (k + 1))⁻¹‖
            ≤ (CA * ρ ^ (k + 1)) * Cq :=
              mul_le_mul (hA (k + 1)) (norm_inv_qPochhammer_self_le hq (k + 1)) (norm_nonneg _)
                (by positivity)
          _ = CA * ρ * Cq * ρ ^ k := by rw [pow_succ]; ring
      calc ‖prodSubPow a q (k + 1)‖ * ‖(TauCeti.qPochhammer q q (k + 1))⁻¹‖ * ‖F (q ^ (k + 1))‖
          ≤ (CA * ρ * Cq * ρ ^ k) * MF :=
            mul_le_mul hbd1 (hF_bd k) (norm_nonneg _) (by positivity)
        _ = CA * ρ * Cq * MF * ρ ^ k := by ring
  obtain ⟨hs_af1, hsum_af1⟩ := tsum_prodSubPow_div_qPochhammer ha hq
  let R : ℕ → ℂ := fun K ↦ prodSubPow a q K / TauCeti.qPochhammer q q K * T (q ^ (K + 1))
  have hpart : ∀ K : ℕ, T q - R K =
      a * f 1 * (∑ k ∈ Finset.range K, prodSubPow a q k / TauCeti.qPochhammer q q (k + 1)) -
        ∑ k ∈ Finset.range K, prodSubPow a q (k + 1) / TauCeti.qPochhammer q q (k + 1) *
          F (q ^ (k + 1)) := by
    intro K; induction K with
    | zero => simp [R]
    | succ K ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ← sub_add_sub_comm]
      have hdiff : R K - R (K + 1) =
          a * f 1 * (prodSubPow a q K / TauCeti.qPochhammer q q (K + 1)) -
            prodSubPow a q (K + 1) / TauCeti.qPochhammer q q (K + 1) * F (q ^ (K + 1)) := by
        have hqz : r * ‖q * q ^ (K + 1)‖ < 1 := by
          rw [show q * q ^ (K + 1) = q ^ (K + 1 + 1) by rw [pow_succ']; ring]; exact hqk_lt (K + 1)
        have hs := genAcs_gf_functional_eq ha hq (hs_T (hqk_lt K)).of_norm
          (hs_T hqz).of_norm (hs_F (hqk_lt K)).of_norm
        rw [show q * q ^ (K + 1) = q ^ (K + 1 + 1) by rw [pow_succ']; ring] at hs
        have hqk := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq K
        have h1k := one_sub_pow_succ_ne_zero hq K
        have hp := prodSubPow_succ a q K
        calc R K - R (K + 1)
            = prodSubPow a q K / TauCeti.qPochhammer q q (K + 1) *
                ((1 - q ^ (K + 1)) * T (q ^ (K + 1)) +
                  (q ^ (K + 1) - a) * T (q ^ (K + 1 + 1))) := by
              dsimp only [R]; rw [TauCeti.qPochhammer_succ, ← pow_succ' q K, hp]
              field_simp [hqk, h1k]; ring
          _ = prodSubPow a q K / TauCeti.qPochhammer q q (K + 1) *
                ((q ^ (K + 1) - a) * F (q ^ (K + 1)) + a * f 1) := by
              dsimp only [T, F] at *; rw [hs]; ring
          _ = a * f 1 * (prodSubPow a q K / TauCeti.qPochhammer q q (K + 1)) -
                prodSubPow a q (K + 1) / TauCeti.qPochhammer q q (K + 1) * F (q ^ (K + 1)) := by
              rw [hp]; field_simp [hqk, h1k]; ring
      linear_combination ih + hdiff
  have hT_eval : T q = a / (1 - a) * f 1 -
      ∑' k : ℕ, prodSubPow a q (k + 1) / TauCeti.qPochhammer q q (k + 1) * F (q ^ (k + 1)) := by
    have hL : Tendsto (fun K ↦ T q - R K) atTop (𝓝 (T q)) := by
      simpa using (tendsto_const_nhds (x := T q)).sub hR_lim
    have hR1 : Tendsto (fun K ↦ a * f 1 *
        ∑ k ∈ Finset.range K, prodSubPow a q k / TauCeti.qPochhammer q q (k + 1)) atTop
        (𝓝 (a * f 1 * (1 / (1 - a)))) := by
      simpa only [hsum_af1] using hs_af1.hasSum.tendsto_sum_nat.const_mul (a * f 1)
    have hR : Tendsto (fun K ↦ T q - R K) atTop
        (𝓝 (a * f 1 * (1 / (1 - a)) -
          ∑' k : ℕ, prodSubPow a q (k + 1) / TauCeti.qPochhammer q q (k + 1) *
            F (q ^ (k + 1)))) :=
      (hR1.sub hsum_F.hasSum.tendsto_sum_nat).congr fun K ↦ (hpart K).symm
    exact (tendsto_nhds_unique hL hR).trans (by ring_nf)
  refine ⟨hsum_F, ?_⟩
  have hsq : Summable fun k : ℕ ↦ q ^ k * t k :=
    (hs_T hrq).of_norm.congr fun k ↦ by dsimp only [t]; rw [mul_comm]
  have hlim := (hsq.hasSum.tendsto_sum_nat.const_add (-(a / (1 - a) * f 1))).congr fun l ↦
    (genAcs_telescoping f ha hq l).symm
  rw [show (∑' k : ℕ, q ^ k * t k) = T q from tsum_congr fun k ↦ mul_comm _ _, hT_eval] at hlim
  simpa [add_sub_cancel_left, neg_add_eq_sub, sub_sub_cancel_left] using hlim

/-! ### Bringmann--Jennings-Shaffer geometric, alternating, and polynomial-growth limits -/

/-- Bringmann--Jennings-Shaffer geometric limit theorem:
for $b \in \mathbb{C} \setminus \{1\}$ and $q \in \mathbb{C}$ with $\lVert q \rVert < 1$ and
$\lVert b q \rVert < 1$,
$$\lim_{n \to \infty} \left(\sum_{i = 1}^n b^i - t_n(q)\right) =
\frac{b}{1 - b} - \frac{b (q; q)_\infty}{(b; q)_\infty}.$$ -/
theorem tendsto_acsSeq_geom_sub {b q : ℂ} (hb1 : b ≠ 1) (hq : ‖q‖ < 1) (hbq : ‖b * q‖ < 1) :
    Tendsto
      (fun n : ℕ ↦ (∑ i ∈ Finset.Icc 1 n, b ^ i) - acsSeq (fun i ↦ b ^ i) q n)
      atTop
      (𝓝 (b / (1 - b) - b * TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf b q)) := by
  let r : ℝ := max 1 ‖b‖
  have hrq : r * ‖q‖ < 1 := by
    dsimp only [r]; rw [max_mul_of_nonneg _ _ (norm_nonneg q), one_mul, ← norm_mul]
    exact max_lt hq hbq
  have hmain := (genAcs_limit_of_bound (f := fun i ↦ b ^ i) (a := 0) (q := q) (by simp) hq
    zero_le_one (le_max_left 1 ‖b‖) hrq (Or.inl rfl) fun n _ ↦ by
      rw [pow_zero, mul_one, one_mul, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg b) (le_max_right 1 ‖b‖) n).2
  simp only [zero_mul, sub_zero, div_one, one_mul, genAcsSeq_zero_left] at hmain
  have heval : (-∑' k : ℕ, prodSubPow 0 q (k + 1) / TauCeti.qPochhammer q q (k + 1) *
        ∑' m : ℕ, b ^ (m + 1) * (q ^ (k + 1)) ^ m) =
      b / (1 - b) - b * TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf b q := by
    have hay : TauCeti.qPochhammerInf (b * q) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hbq
    have h1b : 1 - b ≠ 0 := sub_ne_zero.mpr hb1.symm
    have h1bqn : ∀ n : ℕ, 1 - b * q ^ n ≠ 0 := fun n ↦ by
      cases n with
      | zero => simpa using h1b
      | succ n =>
        have hlt : ‖b * q ^ (n + 1)‖ < 1 := by
          rw [pow_succ', ← mul_assoc, norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _)
            (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hbq
        exact sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
    have hterm_eq : ∀ n : ℕ, b / (1 - b) * ((-1 : ℂ) ^ n * q ^ (n.choose 2) *
          TauCeti.qPochhammer b q n /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (b * q) q n) * q ^ n) =
        (-1 : ℂ) ^ n * q ^ (n.choose 2) * (b * q ^ n) /
          ((1 - b * q ^ n) * TauCeti.qPochhammer q q n) := fun n ↦ by
      have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (b * q) n
      have hne_bq : TauCeti.qPochhammer (b * q) q n ≠ 0 := left_ne_zero_of_mul (hfac ▸ hay)
      have hrel : TauCeti.qPochhammer b q n * (1 - b * q ^ n) =
          (1 - b) * TauCeti.qPochhammer (b * q) q n := by
        rw [← TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ_left]
      have hqqn := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
      calc b / (1 - b) * ((-1 : ℂ) ^ n * q ^ (n.choose 2) * TauCeti.qPochhammer b q n /
              (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (b * q) q n) * q ^ n)
          = (-1 : ℂ) ^ n * q ^ (n.choose 2) * (b * q ^ n) *
              (TauCeti.qPochhammer b q n * (1 - b * q ^ n)) /
              ((1 - b) * (1 - b * q ^ n) * TauCeti.qPochhammer q q n *
                TauCeti.qPochhammer (b * q) q n) := by
            field_simp [h1b, h1bqn n, hne_bq, hqqn]
        _ = (-1 : ℂ) ^ n * q ^ (n.choose 2) * (b * q ^ n) /
              ((1 - b * q ^ n) * TauCeti.qPochhammer q q n) := by
            rw [hrel]; field_simp [h1b, h1bqn n, hne_bq, hqqn]
    have hs_qg : Summable fun n : ℕ ↦ (-1 : ℂ) ^ n * q ^ (n.choose 2) * (b * q ^ n) /
        ((1 - b * q ^ n) * TauCeti.qPochhammer q q n) := by
      have h0 :=
        ((QCalculus.summable_norm_confluent_qGauss_mul_qPochhammerInf b q hq).of_norm.div_const
          (TauCeti.qPochhammerInf (b * q) q)).mul_left (b / (1 - b))
      refine h0.congr fun n ↦ ?_
      have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (b * q) n
      have hne_bq : TauCeti.qPochhammer (b * q) q n ≠ 0 := left_ne_zero_of_mul (hfac ▸ hay)
      have hbq_inf : TauCeti.qPochhammerInf (b * q * q ^ n) q ≠ 0 :=
        right_ne_zero_of_mul (hfac ▸ hay)
      have hqqn := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
      rw [← hterm_eq n]; congr 1
      rw [hfac]; field_simp [hne_bq, hbq_inf, hqqn]
    have hqg_eq : (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n.choose 2) * (b * q ^ n) /
          ((1 - b * q ^ n) * TauCeti.qPochhammer q q n)) =
        b * TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf b q := by
      have hqg := congrArg (fun s ↦ b / (1 - b) * s) (QCalculus.tsum_confluent_qGauss b q hq hay)
      calc (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n.choose 2) * (b * q ^ n) /
              ((1 - b * q ^ n) * TauCeti.qPochhammer q q n))
          = b / (1 - b) * (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n.choose 2) *
              TauCeti.qPochhammer b q n /
              (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (b * q) q n) * q ^ n) := by
            rw [← tsum_mul_left]; exact tsum_congr fun n ↦ (hterm_eq n).symm
        _ = b / (1 - b) * (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (b * q) q) := hqg
        _ = b * TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf b q := by
            rw [TauCeti.qPochhammerInf_eq_mul_shift hq b]; field_simp [h1b, hay]
    rw [hs_qg.tsum_eq_zero_add] at hqg_eq
    simp only [pow_zero, Nat.choose_zero_succ, mul_one, TauCeti.qPochhammer_zero] at hqg_eq
    have hmatch : (-∑' k : ℕ, prodSubPow 0 q (k + 1) / TauCeti.qPochhammer q q (k + 1) *
          ∑' m : ℕ, b ^ (m + 1) * (q ^ (k + 1)) ^ m) =
        -(∑' k : ℕ, (-1 : ℂ) ^ (k + 1) * q ^ ((k + 1).choose 2) * (b * q ^ (k + 1)) /
          ((1 - b * q ^ (k + 1)) * TauCeti.qPochhammer q q (k + 1))) := by
      congr 1; refine tsum_congr fun k ↦ ?_
      have hbqk : ‖b * q ^ (k + 1)‖ < 1 := by
        rw [pow_succ', ← mul_assoc, norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _)
          (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hbq
      have hg : (∑' m : ℕ, b ^ (m + 1) * (q ^ (k + 1)) ^ m) = b / (1 - b * q ^ (k + 1)) := by
        have h := (hasSum_geometric_of_norm_lt_one hbqk).mul_left b
        rw [← div_eq_mul_inv] at h
        exact (h.congr_fun fun m ↦ by rw [mul_pow, pow_succ']; ring).tsum_eq
      rw [hg, prodSubPow_zero_left, choose_two_succ (k + 1), pow_add q]
      have hqk := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (k + 1)
      field_simp [h1bqn (k + 1), hqk]
    rw [hmatch]
    linear_combination -hqg_eq
  rwa [heval] at hmain

/-- Bringmann--Jennings-Shaffer geometric limit theorem under the radius hypothesis
$\lVert q \rVert < \min(1, \lVert b \rVert^{-1})$ for $b \ne 0$. -/
theorem tendsto_acsSeq_geom_sub_of_lt_min {b q : ℂ} (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    (hq : ‖q‖ < min 1 ‖b‖⁻¹) :
    Tendsto
      (fun n : ℕ ↦ (∑ i ∈ Finset.Icc 1 n, b ^ i) - acsSeq (fun i ↦ b ^ i) q n)
      atTop
      (𝓝 (b / (1 - b) - b * TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf b q)) :=
  tendsto_acsSeq_geom_sub hb1 (hq.trans_le (min_le_left _ _)) (by
    have hqb := hq.trans_le (min_le_right _ _)
    rw [← one_div, lt_div_iff₀ (norm_pos_iff.mpr hb0)] at hqb
    rwa [norm_mul, mul_comm])

/-- Andrews--Crippa--Simon alternating conjecture settled by Bringmann and Jennings-Shaffer:
for $\lVert q \rVert < 1$,
$$\lim_{n \to \infty} \left(\sum_{i = 1}^n (-1)^i - t_n(q)\right) =
\sum_{n = 1}^\infty (-1)^n q^{n^2}.$$ -/
theorem tendsto_acsSeq_alt_one_sub {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto
      (fun n : ℕ ↦ (∑ i ∈ Finset.Icc 1 n, (-1 : ℂ) ^ i) - acsSeq (fun i ↦ (-1 : ℂ) ^ i) q n)
      atTop
      (𝓝 (∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) ^ 2))) := by
  have hmain := tendsto_acsSeq_geom_sub (b := (-1 : ℂ)) (by norm_num) hq (by simpa using hq)
  suffices hlim : (-1 : ℂ) / (1 - (-1)) -
      (-1 : ℂ) * TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (-1) q =
      ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) ^ 2) by rwa [hlim] at hmain
  have hjtp_val : TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (-q) q =
      ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n ^ 2) := by
    by_cases hq0 : q = 0
    · subst hq0; simp only [neg_zero, TauCeti.qPochhammerInf_zero_right, sub_zero, div_one]
      rw [tsum_eq_single (0 : ℤ)]
      · simp
      · intro n hn; simp [zero_zpow _ (pow_ne_zero 2 hn)]
    · have hq2 : ‖q ^ 2‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
      have hjtp := QCalculus.tsum_jacobi_triple_product hq2 hq0
      rw [show q ^ 2 / q = q by field_simp [hq0]] at hjtp
      have hjtp_eq : (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n ^ 2)) =
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) *
            TauCeti.qPochhammerInf q (q ^ 2) := by
        rw [← hjtp]; refine tsum_congr fun n ↦ ?_
        have hexp : 2 * (n * (n - 1) / 2) + n = n ^ 2 := by
          obtain ⟨m, hm⟩ := (Int.even_mul_pred_self n).two_dvd
          rw [show n * (n - 1) / 2 = m by omega]; linear_combination -hm
        rw [← zpow_natCast q 2, ← zpow_mul, mul_assoc, ← zpow_add₀ hq0, Nat.cast_ofNat, hexp]
      have heul : TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf q (q ^ 2) = 1 := by
        rw [qPochhammerInf_eq_tprod_nat hq (-q), qPochhammerInf_eq_tprod_nat hq2 q]
        simpa [← pow_succ', ← pow_mul, mul_add] using
          TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd hq
      have heven := QCalculus.qPochhammerInf_eq_mul_even_odd q hq
      rw [show q * q = q ^ 2 by ring] at heven
      have hneg_ne : TauCeti.qPochhammerInf (-q) q ≠ 0 :=
        TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by simpa using hq)
      rw [hjtp_eq]
      refine div_eq_of_eq_mul hneg_ne ?_
      calc TauCeti.qPochhammerInf q q
          = TauCeti.qPochhammerInf q q *
              (TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf q (q ^ 2)) := by
            rw [heul, mul_one]
        _ = (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
              (TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf q (q ^ 2)) := by
            rw [heven]
        _ = TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) *
              TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (-q) q := by ring
  have hs_nat : Summable fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) ^ 2) :=
    Summable.of_norm <| (summable_geometric_of_lt_one (norm_nonneg q) hq).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ by
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
        exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
  have hpos_eq : ∀ n : ℕ,
      (-1 : ℂ) ^ ((n : ℤ) + 1) * q ^ (((n : ℤ) + 1) ^ 2) =
        (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) ^ 2) := fun n ↦ by
    have h1 : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
    have h2 : ((n : ℤ) + 1) ^ 2 = (((n + 1) ^ 2 : ℕ) : ℤ) := by push_cast; ring
    rw [h2, h1, zpow_natCast, zpow_natCast]
  have hneg_eq : ∀ n : ℕ,
      (-1 : ℂ) ^ (-((n : ℤ) + 1)) * q ^ ((-((n : ℤ) + 1)) ^ 2) =
        (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) ^ 2) := fun n ↦ by
    have h1 : -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) := by push_cast; rfl
    have h2 : (-((n : ℤ) + 1)) ^ 2 = (((n + 1) ^ 2 : ℕ) : ℤ) := by push_cast; ring
    rw [h2, h1, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, inv_neg, inv_one]
  have hsplitZ : (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n ^ 2)) =
      1 + 2 * ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) ^ 2) := by
    rw [tsum_of_add_one_of_neg_add_one
      (f := fun n : ℤ ↦ (-1 : ℂ) ^ n * q ^ (n ^ 2))
      (hs_nat.congr fun n ↦ (hpos_eq n).symm)
      (hs_nat.congr fun n ↦ (hneg_eq n).symm)]
    have h0 : (-1 : ℂ) ^ (0 : ℤ) * q ^ ((0 : ℤ) ^ 2) = 1 := by simp
    rw [h0, tsum_congr hpos_eq, tsum_congr hneg_eq]
    ring
  rw [TauCeti.qPochhammerInf_eq_mul_shift hq (-1 : ℂ),
    show (1 - (-1 : ℂ)) = 2 by norm_num, show (-1 : ℂ) * q = -q by ring]
  have hdiv : (-1 : ℂ) / 2 -
      (-1 : ℂ) * TauCeti.qPochhammerInf q q / (2 * TauCeti.qPochhammerInf (-q) q) =
      -(1 / 2 : ℂ) + (1 / 2) * (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (-q) q) := by
    ring
  rw [hdiv, hjtp_val, hsplitZ]; ring

/-- Master limit theorem for the generalized Andrews--Crippa--Simon recurrence: for
$\lVert a \rVert < 1$, $\lVert q \rVert < 1$, and any polynomial-growth sequence $f$,
$$\lim_{\ell \to \infty} \left(\sum_{n = 1}^\ell f(n) - \frac{a}{1 - a} f(\ell + 1) -
\frac{1 - a q^\ell}{1 - a} t_\ell(a, q)\right) =
-\sum_{n = 0}^\infty \frac{\prod_{m = 0}^n (a - q^{m + 1})}{(q; q)_{n + 1}}
\sum_{m = 0}^\infty f(m + 1) q^{(n + 1) m}.$$ -/
theorem tendsto_genAcsSeq_sub {f : ℕ → ℂ} {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1)
    (hf : ∃ C d, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ d) :
    Tendsto
      (fun l : ℕ ↦
        (∑ n ∈ Finset.Icc 1 l, f n) - a / (1 - a) * f (l + 1) -
          (1 - a * q ^ l) / (1 - a) * genAcsSeq f a q l)
      atTop
      (𝓝 (-∑' n : ℕ, prodSubPow a q (n + 1) / TauCeti.qPochhammer q q (n + 1) *
        ∑' m : ℕ, f (m + 1) * (q ^ (n + 1)) ^ m)) := by
  obtain ⟨C, d, hC0, hfC⟩ := hf
  simpa only [pow_one, mul_one] using (genAcs_limit_of_bound ha hq hC0 le_rfl
    (by simpa using hq) (Or.inr rfl) (fun n hn ↦ by simpa using hfC n hn)).2

/-- Infinite-product swapped master limit theorem for polynomial-growth sequences: for
$\lVert a \rVert < 1$, $\lVert q \rVert < 1$, and any polynomial-growth sequence $f$,
$$\lim_{\ell \to \infty} \left(\sum_{n = 1}^\ell f(n) - \frac{a}{1 - a} f(\ell + 1) -
\frac{1 - a q^\ell}{1 - a} t_\ell(a, q)\right) =
\sum_{m = 0}^\infty f(m + 1) \left(1 - \frac{(q^{m + 1}; q)_\infty}{(a q^m; q)_\infty}\right).$$ -/
theorem tendsto_genAcsSeq_sub_qPochhammer {f : ℕ → ℂ} {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1)
    (hf : ∃ C d, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ d) :
    Tendsto
      (fun l : ℕ ↦
        (∑ n ∈ Finset.Icc 1 l, f n) - a / (1 - a) * f (l + 1) -
          (1 - a * q ^ l) / (1 - a) * genAcsSeq f a q l)
      atTop
      (𝓝 (∑' m : ℕ, f (m + 1) *
        (1 - TauCeti.qPochhammerInf (q ^ (m + 1)) q / TauCeti.qPochhammerInf (a * q ^ m) q))) := by
  obtain ⟨C, d, hC0, hfC⟩ := hf
  have hmain := tendsto_genAcsSeq_sub ha hq ⟨C, d, hC0, hfC⟩
  let K : ℕ → ℕ → ℂ := fun n m ↦
    prodSubPow a q (n + 1) / TauCeti.qPochhammer q q (n + 1) * f (m + 1) * (q ^ (n + 1)) ^ m
  obtain ⟨CA, ρ, hCA, hρ0, hρ1, hA⟩ := prodSubPow_norm_bound ha hq
  let Cq : ℝ := 2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  have hK_sum : Summable (Function.uncurry K) := by
    have hA_sum : Summable fun n : ℕ ↦ CA * ρ * Cq * ρ ^ n :=
      (summable_geometric_of_lt_one hρ0 hρ1).mul_left _
    have hB_sum : Summable fun m : ℕ ↦ C * (m + 1 : ℝ) ^ d * ‖q‖ ^ m :=
      ((summable_succ_pow_mul_geom (norm_nonneg q) hq d).mul_left C).congr fun m ↦ by ring
    refine (hA_sum.mul_of_nonneg hB_sum (fun _ ↦ by positivity)
      (fun _ ↦ by positivity)).of_norm_bounded fun p ↦ ?_
    dsimp only [Function.uncurry, K]
    have h1 : ‖prodSubPow a q (p.1 + 1) / TauCeti.qPochhammer q q (p.1 + 1)‖ ≤
        CA * ρ * Cq * ρ ^ p.1 := by
      rw [div_eq_mul_inv, norm_mul]
      calc ‖prodSubPow a q (p.1 + 1)‖ * ‖(TauCeti.qPochhammer q q (p.1 + 1))⁻¹‖
          ≤ (CA * ρ ^ (p.1 + 1)) * Cq :=
            mul_le_mul (hA (p.1 + 1)) (norm_inv_qPochhammer_self_le hq (p.1 + 1)) (norm_nonneg _)
              (by positivity)
        _ = CA * ρ * Cq * ρ ^ p.1 := by rw [pow_succ]; ring
    have h2 : ‖f (p.2 + 1) * (q ^ (p.1 + 1)) ^ p.2‖ ≤ C * (p.2 + 1 : ℝ) ^ d * ‖q‖ ^ p.2 := by
      rw [norm_mul, norm_pow, norm_pow]
      have hqp : ‖q‖ ^ (p.1 + 1) ≤ ‖q‖ :=
        pow_le_of_le_one (norm_nonneg q) hq.le (Nat.succ_ne_zero p.1)
      have hfm : ‖f (p.2 + 1)‖ ≤ C * (p.2 + 1 : ℝ) ^ d := by
        simpa using hfC (p.2 + 1) (Nat.succ_pos p.2)
      exact mul_le_mul hfm (pow_le_pow_left₀ (by positivity) hqp p.2)
        (by positivity) (by positivity)
    rw [mul_assoc, norm_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  have hrow : ∀ n : ℕ, (∑' m : ℕ, K n m) =
      prodSubPow a q (n + 1) / TauCeti.qPochhammer q q (n + 1) *
        ∑' m : ℕ, f (m + 1) * (q ^ (n + 1)) ^ m := fun n ↦ by
    dsimp only [K]; simp_rw [mul_assoc, tsum_mul_left]
  have hcol : ∀ m : ℕ, -(∑' n : ℕ, K n m) = f (m + 1) *
      (1 - TauCeti.qPochhammerInf (q ^ (m + 1)) q /
        TauCeti.qPochhammerInf (a * q ^ m) q) := fun m ↦ by
    have hts := tsum_prodSubPow_mul_pow ha hq m
    rw [hts.1.tsum_eq_zero_add] at hts
    simp only [prodSubPow_zero, TauCeti.qPochhammer_zero, div_one, pow_zero, mul_one] at hts
    have hsum_k : (∑' n : ℕ, K n m) = f (m + 1) *
        ∑' n : ℕ, prodSubPow a q (n + 1) / TauCeti.qPochhammer q q (n + 1) * (q ^ m) ^ (n + 1) := by
      rw [← ((summable_nat_add_iff 1).2 hts.1).tsum_mul_left]
      exact tsum_congr fun n ↦ by
        dsimp only [K]; rw [← pow_mul, ← pow_mul, mul_comm (n + 1) m]; ring
    rw [hsum_k]; linear_combination -f (m + 1) * hts.2
  have hswap : (-∑' n : ℕ, prodSubPow a q (n + 1) / TauCeti.qPochhammer q q (n + 1) *
        ∑' m : ℕ, f (m + 1) * (q ^ (n + 1)) ^ m) =
      ∑' m : ℕ, f (m + 1) *
        (1 - TauCeti.qPochhammerInf (q ^ (m + 1)) q / TauCeti.qPochhammerInf (a * q ^ m) q) := by
    rw [← tsum_congr hrow, ← hK_sum.tsum_comm, ← tsum_neg, tsum_congr hcol]
  rwa [hswap] at hmain

end MasterLimits

end Papers.arxiv_2405_01877
