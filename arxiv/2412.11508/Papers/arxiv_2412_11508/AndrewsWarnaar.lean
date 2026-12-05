module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "Legendre theorems for certain overpartitions and overpartition pairs", arXiv:2412.11508,
   https://arxiv.org/abs/2412.11508. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11508.GeneratingSeries

import PaperLib.Analysis.QCalculus.QBinomial
import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.Analysis.QCalculus.Summation
import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Jacobi's Cube Identity, Gauss's Psi Function, Andrews–Warnaar, and Theorem 4

Analytic proofs over complete normed fields (`‖q‖ < 1`) of Jacobi's cube identity `(4.1)`, Gauss's
`\psi(q)` identity `(5.1)`, the Andrews–Warnaar identity `(4.3)` (with its `z = -1` and `z = 1`
specializations), and Section 6 Theorem 4 of George E. Andrews and Mohamed
El Bachraoui, *"Legendre theorems for certain overpartitions and overpartition pairs"*
(`arXiv:2412.11508v1`).

## Main declarations

- `Papers.arxiv_2412_11508.qPochhammerInf_cube_eq_tsum`: Jacobi's cube identity `(4.1)`.
- `Papers.arxiv_2412_11508.gaussPsi`, `gaussPsi_eq_div`, `gaussPsi_eq_tsum`: Gauss's `\psi(q)`
  identity `(5.1)`.
- `Papers.arxiv_2412_11508.tsum_andrews_warnaar`, `tsum_andrews_warnaar_neg_one`,
  `tsum_andrews_warnaar_one`: the Andrews–Warnaar identity `(4.3)` and its
  `z = -1` and `z = 1` specializations.
- `Papers.arxiv_2412_11508.tsum_B'_qPochhammer_eq_gaussPsi`, `tsum_B'_qPochhammer`,
  `thm_B'_tsum`: Theorem 4 over complete normed fields with `‖q‖ < 1`.

## Source correspondence

Corresponds to Theorem 4 (`\label{thm B'}`, `main.tex` lines 186–194), Equations `(4.1)`,
`(4.3)`, `(5.1)`, and Section 6 (`\label{sec proof B'}`, `main.tex` lines
630–656) of `main.tex` (`arXiv:2412.11508v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_11508

open TauCeti (qPochhammer qPochhammerInf)
open LaurentPolynomial (T)
open Filter (Tendsto atTop)

private noncomputable abbrev cL {R : Type*} [Semiring R] : R →+* LaurentPolynomial R :=
  LaurentPolynomial.C

/-! ### Bilateral-to-Unilateral Pairing and Dominated-Convergence Helpers -/

private def intBoolEquiv : ℕ × Bool ≃ ℤ where
  toFun p := if p.2 then ((p.1 + 1 : ℕ) : ℤ) else -(p.1 : ℤ)
  invFun | Int.ofNat 0 => (0, false) | Int.ofNat (n + 1) => (n, true)
         | Int.negSucc m => (m + 1, false)
  left_inv | (0, false) | (_ + 1, false) | (_, true) => rfl
  right_inv | Int.ofNat 0 | Int.ofNat (_ + 1) | Int.negSucc _ => rfl

private theorem tsum_int_pair {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : ℤ → E}
    (hf : Summable f) : (∑' k : ℤ, f k) = ∑' n : ℕ, (f (-(n : ℤ)) + f ((n + 1 : ℕ) : ℤ)) := by
  have hsum : Summable (fun p : ℕ × Bool ↦ f (intBoolEquiv p)) := intBoolEquiv.summable_iff.mpr hf
  rw [← intBoolEquiv.tsum_eq f, hsum.tsum_prod]
  exact tsum_congr fun n ↦ by rw [tsum_fintype, Fintype.sum_bool, add_comm]; rfl

private theorem int_ediv_two_succ (n : ℕ) :
    ((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 1) / 2 = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self n
  have heq : ((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 1) = 2 * (k : ℤ) := by
    calc ((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 1) = ((n * (n + 1) : ℕ) : ℤ) := by push_cast; ring
      _ = 2 * (k : ℤ) := by exact_mod_cast (show n * (n + 1) = 2 * k by omega)
  rw [show n * (n + 1) / 2 = k by omega, heq, Int.mul_ediv_cancel_left _ (by decide)]
private theorem int_ediv_two_neg (n : ℕ) :
    (-(n : ℤ)) * (-(n : ℤ) - 1) / 2 = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
  rw [show (-(n : ℤ)) * (-(n : ℤ) - 1) = ((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 1) by
    push_cast; ring, int_ediv_two_succ]

private theorem zpow_neg_sub_pow_succ {K : Type*} [Field K] {z : K} (hz : z ≠ 0) (n : ℕ) :
    z ^ (-(n : ℤ)) - z ^ (n + 1) =
      (1 - z) * ((∑ j ∈ Finset.range (2 * n + 1), z ^ j) * z ^ (-(n : ℤ))) := by
  rw [show (1 - z) * ((∑ j ∈ Finset.range (2 * n + 1), z ^ j) * z ^ (-(n : ℤ))) =
      ((∑ j ∈ Finset.range (2 * n + 1), z ^ j) * (1 - z)) * z ^ (-(n : ℤ)) by ring,
    geom_sum_mul_neg, sub_mul, one_mul]; congr 1
  rw [← zpow_natCast z (2 * n + 1), ← zpow_add₀ hz,
    show ((2 * n + 1 : ℕ) : ℤ) + -(n : ℤ) = ((n + 1 : ℕ) : ℤ) by omega, zpow_natCast]

section AnalyticHelpers
variable {𝕜 : Type*} [NormedField 𝕜]

private theorem tendsto_sum_range_pow {z : ℕ → 𝕜} {a : 𝕜} (hz : Tendsto z atTop (nhds a)) (k : ℕ) :
    Tendsto (fun m ↦ ∑ j ∈ Finset.range k, z m ^ j) atTop (nhds (∑ j ∈ Finset.range k, a ^ j)) := by
  induction k with
  | zero => simp
  | succ k ih => simp_rw [Finset.sum_range_succ]; exact ih.add (hz.pow k)

private noncomputable def invNegPochBound (q : 𝕜) : ℝ :=
  (1 + ‖-q‖) * Real.exp (‖-q‖ / (1 - ‖q‖)) / ‖qPochhammerInf (-q) q‖
private theorem invNegPochBound_nonneg (q : 𝕜) : 0 ≤ invNegPochBound q := by
  unfold invNegPochBound; positivity

private theorem one_sub_pow_succ_props {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∀ m : ℕ, 1 - ‖q‖ ≤ ‖(1 : 𝕜) - q ^ (m + 1)‖) ∧ (∀ m : ℕ, ‖(1 : 𝕜) - q ^ (m + 1)‖ ≤ 2) ∧
    (∀ m : ℕ, (1 : 𝕜) - q ^ (m + 1) ≠ 0) ∧ (∀ m : ℕ, (1 : 𝕜) - q ^ (m + 1) ≠ 1) ∧
    Tendsto (fun m : ℕ ↦ (1 : 𝕜) - q ^ (m + 1)) atTop (nhds 1) := by
  have hqm : ∀ m : ℕ, ‖q ^ (m + 1)‖ ≤ ‖q‖ := fun m ↦ by
    rw [norm_pow, pow_succ']
    exact mul_le_of_le_one_right (norm_nonneg q) (pow_le_one₀ (norm_nonneg q) hq.le)
  have hlb : ∀ m : ℕ, 1 - ‖q‖ ≤ ‖(1 : 𝕜) - q ^ (m + 1)‖ := fun m ↦ by
    have h1 := norm_sub_norm_le (1 : 𝕜) (q ^ (m + 1)); rw [norm_one] at h1; linarith [hqm m]
  have hub : ∀ m : ℕ, ‖(1 : 𝕜) - q ^ (m + 1)‖ ≤ 2 := fun m ↦ by
    have h1 := norm_sub_le (1 : 𝕜) (q ^ (m + 1)); rw [norm_one] at h1; linarith [hqm m]
  refine ⟨hlb, hub, fun m hm ↦ ?_, fun m hm ↦ pow_ne_zero (m + 1) hq0 (sub_eq_self.mp hm), ?_⟩
  · have hle := hlb m; rw [hm, norm_zero] at hle; linarith [sub_pos.mpr hq]
  · simpa using tendsto_const_nhds.sub
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (Filter.tendsto_add_atTop_nat 1))

variable [CompleteSpace 𝕜]

private theorem qPochhammer_ne_zero_of_inf {a q : 𝕜} (hq : ‖q‖ < 1) (ha : qPochhammerInf a q ≠ 0)
    (n : ℕ) : qPochhammer a q n ≠ 0 :=
  left_ne_zero_of_mul (TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a n ▸ ha)

private theorem norm_inv_qPochhammer_le {a q : 𝕜} (hq : ‖q‖ < 1) (ha : qPochhammerInf a q ≠ 0)
    (n : ℕ) :
    ‖(qPochhammer a q n)⁻¹‖ ≤ (1 + ‖a‖) * Real.exp (‖a‖ / (1 - ‖q‖)) / ‖qPochhammerInf a q‖ := by
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a n
  have heq : (qPochhammer a q n)⁻¹ = qPochhammerInf (a * q ^ n) q / qPochhammerInf a q := by
    rw [hfac]; field_simp [left_ne_zero_of_mul (hfac ▸ ha), right_ne_zero_of_mul (hfac ▸ ha)]
  rw [heq, norm_div]; refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  have hpow : ‖a * q ^ n‖ ≤ ‖a‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)
  have h1 : ‖1 - a * q ^ n‖ ≤ 1 + ‖a‖ :=
    (norm_sub_le (1 : 𝕜) (a * q ^ n)).trans (by rw [norm_one]; linarith)
  have h2 : ‖q‖ * ‖a * q ^ n‖ / (1 - ‖q‖) ≤ ‖a‖ / (1 - ‖q‖) :=
    div_le_div_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _) hq.le).trans hpow)
      (sub_pos.mpr hq).le
  exact (TauCeti.norm_qPochhammerInf_le hq (a * q ^ n)).trans
    (mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_nonneg _) (by positivity))
private theorem norm_inv_qPochhammer_neg_le {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    ‖(qPochhammer (-q) q k)⁻¹‖ ≤ invNegPochBound q :=
  norm_inv_qPochhammer_le hq
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by simpa using hq)) k

private theorem summable_pow_choose_two_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (B : ℝ)
    (hB : 0 ≤ B) : Summable fun k : ℕ ↦ r ^ (k.choose 2) * B ^ k := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((QCalculus.summable_norm_euler_qPochhammerInf hnorm B).mul_left (Real.exp (r / (1 - r))))
  have hne : ‖qPochhammer r r k‖ ≠ 0 := norm_ne_zero_iff.mpr
    (qPochhammer_ne_zero_of_inf hnorm (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hnorm hnorm) k)
  simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg hr0, Real.norm_of_nonneg hB]
  have hexp := QCalculus.norm_qPochhammer_le_exp r hnorm k; rw [Real.norm_of_nonneg hr0] at hexp
  have hle := mul_le_mul_of_nonneg_right hexp
    (div_nonneg (by positivity : 0 ≤ r ^ k.choose 2 * B ^ k) (norm_nonneg (qPochhammer r r k)))
  rwa [mul_div_cancel₀ _ hne] at hle

private theorem summable_two_mul_add_one_mul_pow_tri {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {R : ℝ}
    (hR : 0 ≤ R) : Summable fun n : ℕ ↦ (2 * (n : ℝ) + 1) * R ^ n * r ^ (n * (n + 1) / 2) := by
  have hlin : ∀ n : ℕ, (2 * (n : ℝ) + 1) ≤ 3 * (2 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_pow_choose_two_mul_pow hr0 hr1 (2 * R) (by positivity)).mul_left 3)
  have htri : n.choose 2 ≤ n * (n + 1) / 2 := by
    rw [Nat.choose_two_right]; exact Nat.div_le_div_right (Nat.mul_le_mul_left n (by omega))
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (hlin n) (pow_nonneg hR n))
    (pow_le_pow_of_le_one hr0 hr1.le htri) (pow_nonneg hr0 _) (by positivity)).trans_eq
    (by rw [mul_pow]; ring)

private theorem tendsto_tsum_geom_one_sub_pow {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (c : ℕ → 𝕜)
    (hc : ∀ n, ‖c n‖ ≤ 1) (e : ℕ → ℕ) (he : ∀ n, n * (n + 1) / 2 ≤ e n) :
    Tendsto (fun m : ℕ ↦ ∑' n : ℕ, c n * (∑ j ∈ Finset.range (2 * n + 1), (1 - q ^ (m + 1)) ^ j) *
      (1 - q ^ (m + 1)) ^ (-(n : ℤ)) * q ^ e n) atTop
      (nhds (∑' n : ℕ, c n * (2 * (n : 𝕜) + 1) * q ^ e n)) := by
  obtain ⟨hlb, hub, _, _, hlim⟩ := one_sub_pow_succ_props hq hq0
  set R : ℝ := 4 * (1 - ‖q‖)⁻¹
  rw [show (fun n : ℕ ↦ c n * (2 * (n : 𝕜) + 1) * q ^ e n) = fun n : ℕ ↦
      c n * (∑ j ∈ Finset.range (2 * n + 1), (1 : 𝕜) ^ j) * (1 : 𝕜) ^ (-(n : ℤ)) * q ^ e n by
    ext n; simp [Nat.cast_add, Nat.cast_mul]]
  refine tendsto_tsum_of_dominated_convergence
    (summable_two_mul_add_one_mul_pow_tri (norm_nonneg q) hq (by positivity : 0 ≤ R))
    (fun n ↦ ?_) (Filter.Eventually.of_forall fun m n ↦ ?_)
  · have hwinv : Tendsto (fun m : ℕ ↦ (1 - q ^ (m + 1)) ^ (-(n : ℤ))) atTop
        (nhds ((1 : 𝕜) ^ (-(n : ℤ)))) := by
      simp_rw [zpow_neg, zpow_natCast]; simpa using (hlim.pow n).inv₀ (by norm_num)
    exact ((tendsto_const_nhds.mul (tendsto_sum_range_pow hlim (2 * n + 1))).mul hwinv).mul_const _
  · rw [norm_mul, norm_mul, norm_mul, zpow_neg, zpow_natCast, norm_inv, norm_pow, norm_pow]
    have hsum_bd : ‖∑ j ∈ Finset.range (2 * n + 1), (1 - q ^ (m + 1)) ^ j‖ ≤
        (2 * (n : ℝ) + 1) * (4 : ℝ) ^ n := by
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ (2 : ℝ) ^ (2 * n)) fun j hj ↦ ?_).trans_eq ?_)
      · rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) (hub m) j).trans
          (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
      · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_mul]
        norm_num [Nat.cast_add, Nat.cast_mul]
    have hinv_bd : (‖(1 : 𝕜) - q ^ (m + 1)‖ ^ n)⁻¹ ≤ ((1 - ‖q‖)⁻¹) ^ n := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ (sub_pos.mpr hq) (hlb m)) n
    have hcs := (mul_le_of_le_one_left (norm_nonneg _) (hc n)).trans hsum_bd
    exact (mul_le_mul (mul_le_mul hcs hinv_bd (by positivity) (by positivity))
      (pow_le_pow_of_le_one (norm_nonneg q) hq.le (he n)) (pow_nonneg (norm_nonneg q) _)
      (by positivity)).trans_eq (by dsimp only [R]; rw [mul_pow]; ring)

private theorem tendsto_qPochhammerInf_seq {q : 𝕜} (hq : ‖q‖ < 1) {w : ℕ → 𝕜} {a : 𝕜}
    (hw : Tendsto w atTop (nhds a)) :
    Tendsto (fun m : ℕ ↦ qPochhammerInf (w m) q) atTop (nhds (qPochhammerInf a q)) := by
  simp_rw [show ∀ z : 𝕜, qPochhammerInf z q = ∑' k : ℕ,
      (-1 : 𝕜) ^ k * q ^ (k.choose 2) * z ^ k / qPochhammer q q k from
    fun z ↦ (QCalculus.hasSum_euler_qPochhammerInf hq z).tsum_eq.symm]
  have hqp_inf : qPochhammerInf q q ≠ 0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  set C_q : ℝ := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖qPochhammerInf q q‖
  have hev : ∀ᶠ m : ℕ in atTop, ‖w m‖ ≤ ‖a‖ + 1 := by
    filter_upwards [hw (Metric.ball_mem_nhds a zero_lt_one)] with m hm
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hm; linarith [norm_sub_norm_le (w m) a]
  refine tendsto_tsum_of_dominated_convergence
    ((summable_pow_choose_two_mul_pow (norm_nonneg q) hq (‖a‖ + 1) (by positivity)).mul_left C_q)
    (fun k ↦ (tendsto_const_nhds.mul (hw.pow k)).div_const _) ?_
  filter_upwards [hev] with m hm k
  rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, norm_pow]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hm k)
    (pow_nonneg (norm_nonneg q) _)) (norm_inv_qPochhammer_le hq hqp_inf k)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

private theorem jacobi_cancelled_of_ne {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) (hz1 : z ≠ 1) :
    (∑' n : ℕ, (-1 : 𝕜) ^ n * (∑ j ∈ Finset.range (2 * n + 1), z ^ j) * z ^ (-(n : ℤ)) *
      q ^ (n * (n + 1) / 2)) =
      qPochhammerInf q q * qPochhammerInf (z * q) q * qPochhammerInf (q / z) q := by
  have hjtp := QCalculus.tsum_jacobi_triple_product hq hz
  rw [tsum_int_pair (QCalculus.summable_norm_jacobi_triple_product hq hz).of_norm,
    TauCeti.qPochhammerInf_eq_mul_shift hq z] at hjtp
  refine mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hz1)) ?_
  rw [← tsum_mul_left]; refine (tsum_congr fun n ↦ ?_).symm.trans (hjtp.trans (by ring))
  rw [int_ediv_two_neg, int_ediv_two_succ, zpow_natCast q, zpow_neg (-1 : 𝕜),
    zpow_natCast (-1 : 𝕜), zpow_natCast (-1 : 𝕜), zpow_natCast z, ← inv_pow, inv_neg, inv_one,
    pow_succ (-1 : 𝕜) n, show (-1 : 𝕜) ^ n * q ^ (n * (n + 1) / 2) * z ^ (-(n : ℤ)) +
      (-1 : 𝕜) ^ n * -1 * q ^ (n * (n + 1) / 2) * z ^ (n + 1) =
      (-1 : 𝕜) ^ n * q ^ (n * (n + 1) / 2) * (z ^ (-(n : ℤ)) - z ^ (n + 1)) by ring,
    zpow_neg_sub_pow_succ hz n]; ring
end AnalyticHelpers

/-! ### Jacobi's Cube Identity — Equation `(4.1)` -/

/-- Jacobi's cube identity (`\label{Jacobi}`, Equation `(4.1)`): over any complete normed field `𝕜`
with `‖q‖ < 1`, `\sum_{n=0}^\infty (-1)^n (2n + 1) q^{n(n+1)/2} = (q; q)_\infty^3`. -/
theorem tsum_jacobi_cube {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (-1 : 𝕜) ^ n * (2 * (n : 𝕜) + 1) * q ^ (n * (n + 1) / 2)) =
      qPochhammerInf q q ^ 3 := by
  by_cases hq0 : q = 0
  · subst hq0; rw [TauCeti.qPochhammerInf_zero_right, sub_zero, one_pow, tsum_eq_single 0]
    · simp
    · intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [zero_pow (ne_of_gt (Nat.div_pos (by nlinarith) (by decide))), mul_zero]
  · obtain ⟨_, _, hz0, hz1, hz_lim⟩ := one_sub_pow_succ_props hq hq0
    have hLHS := tendsto_tsum_geom_one_sub_pow hq hq0 (fun n ↦ (-1 : 𝕜) ^ n) (fun _ ↦ by simp)
      (fun n ↦ n * (n + 1) / 2) (fun _ ↦ le_rfl)
    have hdiv_lim : Tendsto (fun m : ℕ ↦ q / (1 - q ^ (m + 1))) atTop (nhds q) := by
      have h := Tendsto.div (tendsto_const_nhds (x := q)) hz_lim one_ne_zero; rwa [div_one] at h
    have hRHS : Tendsto (fun m : ℕ ↦ qPochhammerInf q q *
        qPochhammerInf ((1 - q ^ (m + 1)) * q) q * qPochhammerInf (q / (1 - q ^ (m + 1))) q)
        atTop (nhds (qPochhammerInf q q ^ 3)) := by
      rw [show qPochhammerInf q q ^ 3 =
        qPochhammerInf q q * qPochhammerInf q q * qPochhammerInf q q by ring]
      exact (tendsto_const_nhds.mul
        (tendsto_qPochhammerInf_seq hq (by simpa using hz_lim.mul_const q))).mul
        (tendsto_qPochhammerInf_seq hq hdiv_lim)
    exact tendsto_nhds_unique hLHS
      (hRHS.congr fun m ↦ (jacobi_cancelled_of_ne hq (hz0 m) (hz1 m)).symm)

/-! ### Gauss's `\psi(q)` Identity — Equation `(5.1)` -/

/-- Gauss's theta series `\psi(q) = (-q; q)_\infty^2 (q; q)_\infty` (`\label{Gauss}`, `(5.1)`). -/
noncomputable def gaussPsi {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) : 𝕜 :=
  qPochhammerInf (-q) q ^ 2 * qPochhammerInf q q

/-- Defining product formula for `gaussPsi`. -/
theorem gaussPsi_def {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) :
    gaussPsi q = qPochhammerInf (-q) q ^ 2 * qPochhammerInf q q := by rfl

/-- Nonvanishing of `gaussPsi q` for `‖q‖ < 1`. -/
theorem gaussPsi_ne_zero {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) : gaussPsi q ≠ 0 :=
  mul_ne_zero (pow_ne_zero 2 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by simpa using hq)))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)

/-- Quotient-product form `\psi(q) = (q^2; q^2)_\infty / (q; q^2)_\infty`. -/
theorem gaussPsi_eq_div {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    gaussPsi q = qPochhammerInf (q ^ 2) (q ^ 2) / qPochhammerInf q (q ^ 2) := by
  have hodd := QCalculus.qPochhammerInf_neg_mul_odd_eq_one hq
  rw [eq_div_iff (right_ne_zero_of_mul_eq_one hodd), gaussPsi_def,
    QCalculus.qPochhammerInf_sq_eq_mul_neg q hq]
  linear_combination qPochhammerInf (-q) q * qPochhammerInf q q * hodd

/-- Triangular-number series form `\psi(q) = \sum_{n=0}^\infty q^{n(n+1)/2}`. -/
theorem gaussPsi_eq_tsum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) : gaussPsi q = ∑' n : ℕ, q ^ (n * (n + 1) / 2) := by
  have hjtp := QCalculus.tsum_jacobi_triple_product_pos hq (one_ne_zero : (1 : 𝕜) ≠ 0)
  have hsum : Summable (fun k : ℤ ↦ q ^ (k * (k - 1) / 2) * (1 : 𝕜) ^ k) := by
    refine (QCalculus.summable_norm_jacobi_triple_product hq
      (neg_ne_zero.mpr (one_ne_zero : (1 : 𝕜) ≠ 0))).of_norm.congr fun k ↦ ?_
    have hsq : (-1 : 𝕜) ^ k * (-1 : 𝕜) ^ k = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0), ← two_mul, zpow_mul, zpow_two, neg_mul_neg,
        one_mul, one_zpow]
    rw [one_zpow, mul_one]; linear_combination q ^ (k * (k - 1) / 2) * hsq
  rw [tsum_int_pair hsum, TauCeti.qPochhammerInf_eq_mul_shift hq (-1), div_one,
    show qPochhammerInf q q * ((1 - -1) * qPochhammerInf (-1 * q) q) * qPochhammerInf (-q) q =
      2 * gaussPsi q by rw [neg_one_mul, gaussPsi_def]; ring] at hjtp
  refine mul_left_cancel₀ (two_ne_zero : (2 : 𝕜) ≠ 0) (hjtp.symm.trans ?_)
  rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
  rw [int_ediv_two_neg, int_ediv_two_succ, zpow_natCast, one_zpow, one_zpow, mul_one, two_mul]

/-! ### Andrews–Warnaar Identity — Equation `(4.3)` -/

private noncomputable abbrev awTerm {K : Type*} [Field K] (q z : K) (n : ℕ) : K :=
  qPochhammer (-z * q) (q ^ 2) n * qPochhammer (-z⁻¹ * q) (q ^ 2) n * q ^ n /
    qPochhammer (-q) q (2 * n + 1)
private theorem coeff_add_laurent {R : Type*} [Semiring R] (p q : LaurentPolynomial R) (j : ℤ) :
    (p + q).coeff j = p.coeff j + q.coeff j := rfl
private theorem coeff_sub_laurent {R : Type*} [Ring R] (p q : LaurentPolynomial R) (j : ℤ) :
    (p - q).coeff j = p.coeff j - q.coeff j := rfl
private theorem coeff_one_sub_T_mul {R : Type*} [CommRing R] (p : LaurentPolynomial R) (j : ℤ) :
    ((1 - T 1) * p).coeff j = p.coeff j - p.coeff (j - 1) := by
  rw [sub_mul, one_mul, coeff_sub_laurent, LaurentPolynomial.coeff_T_mul]
private theorem coeff_rescale_laurent {K : Type*} [Field K] (u : Kˣ) (p : LaurentPolynomial K)
    (j : ℤ) : (LaurentPolynomial.rescale K u p).coeff j = ((u ^ j : Kˣ) : K) * p.coeff j := by
  induction p using LaurentPolynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [map_add, coeff_add_laurent, coeff_add_laurent, ih₁, ih₂, mul_add]
  | C_mul_T k a =>
    rw [map_mul, LaurentPolynomial.rescale_C, LaurentPolynomial.rescale_T, ← mul_assoc, ← map_mul,
      LaurentPolynomial.coeff_C_mul, LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply]
    split_ifs with hk
    · subst hk; ring
    · simp

private noncomputable def awBasePoly {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    LaurentPolynomial R :=
  qPochhammer (-cL q * T 1) (cL (q ^ 2)) n * qPochhammer (-cL q * T (-1)) (cL (q ^ 2)) n
private noncomputable def awPoly {K : Type*} [Field K] (q : K) (n : ℕ) : LaurentPolynomial K :=
  cL (q ^ n / qPochhammer (-q) q (2 * n + 1)) * awBasePoly q n
private noncomputable def awDelta {K : Type*} [Field K] (q : K) : ℕ → LaurentPolynomial K
  | 0 => cL 2 * T 1
  | m + 1 => cL (q ^ m / qPochhammer (-q) q (2 * m + 1)) * (1 + cL q * T 1) *
      qPochhammer (-cL q * T 1) (cL (q ^ 2)) (m + 1) * qPochhammer (-cL q * T (-1)) (cL (q ^ 2)) m

private theorem nat_add_two_mul_choose_two (m : ℕ) : m + 2 * (m * (m - 1) / 2) = m ^ 2 := by
  cases m with
  | zero => simp
  | succ d =>
    obtain ⟨k, hk⟩ := Nat.even_mul_succ_self d
    rw [show (d + 1) * (d + 1 - 1) = d * (d + 1) by simp [mul_comm],
      show d * (d + 1) / 2 = k by omega, show 2 * k = d * (d + 1) by omega]; ring
private theorem coeff_awBasePoly {R : Type*} [CommRing R] (q : R) (n : ℕ) (j : ℤ) :
    (awBasePoly q n).coeff j = if j ∈ Finset.Icc (-(n : ℤ)) n then
      QAnalogue.qBinom (q ^ 2) (2 * n) (n + j).toNat * q ^ (j.natAbs ^ 2) else 0 := by
  let a : LaurentPolynomial R := cL q * T 1
  let b : LaurentPolynomial R := cL q * T (-1)
  let d : ℤ → R := fun k ↦ QAnalogue.qBinom (q ^ 2) (2 * n) (n + k).toNat * q ^ (k.natAbs ^ 2)
  have hab : a * b = cL (q ^ 2) := by
    dsimp only [a, b]; rw [mul_mul_mul_comm, ← map_mul, ← sq, ← LaurentPolynomial.T_add]; simp
  have hjterm : ∀ k : ℤ, QAnalogue.jacobiTerm a b k = cL (q ^ (k.natAbs ^ 2)) * T k := fun k ↦ by
    rw [QAnalogue.jacobiTerm_eq_mul_pow, hab]; dsimp only [a, b]; split_ifs with hk
    · rw [show k.toNat = k.natAbs by omega, mul_pow, ← map_pow, LaurentPolynomial.T_pow, mul_one,
        show ((k.natAbs : ℕ) : ℤ) = k by omega, ← map_pow, ← pow_mul, mul_right_comm, ← map_mul,
        ← pow_add, nat_add_two_mul_choose_two]
    · rw [mul_pow, ← map_pow, LaurentPolynomial.T_pow, show (k.natAbs : ℤ) * (-1) = k by omega,
        ← map_pow, ← pow_mul, mul_right_comm, ← map_mul, ← pow_add, nat_add_two_mul_choose_two]
  have hprod : awBasePoly q n = ∑ k ∈ Finset.Icc (-(n : ℤ)) n, cL (d k) * T k := by
    rw [awBasePoly, TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, ← Finset.prod_mul_distrib,
      show (∏ x ∈ Finset.range n,
          (1 - -cL q * T 1 * cL (q ^ 2) ^ x) * (1 - -cL q * T (-1) * cL (q ^ 2) ^ x)) =
        ∏ x ∈ Finset.range n, (1 + a * (a * b) ^ x) * (1 + b * (a * b) ^ x) by
        rw [hab]; exact Finset.prod_congr rfl fun _ _ ↦ by dsimp only [a, b]; ring,
      QAnalogue.prod_one_add_mul_one_add_eq_sum_Icc a b n, hab]
    exact Finset.sum_congr rfl fun k _ ↦ by
      dsimp only [d]
      rw [← QAnalogue.map_qBinom cL (q ^ 2) (2 * n) (n + k).toNat, hjterm, ← mul_assoc, ← map_mul]
  let coeffHom : LaurentPolynomial R →+ R := AddMonoidHom.mk' (fun p ↦ p.coeff j) (fun _ _ ↦ rfl)
  change coeffHom (awBasePoly q n) = if _ then d j else 0; rw [hprod, map_sum]
  simp_rw [show ∀ k : ℤ, coeffHom (cL (d k) * T k) = if k = j then d k else 0 from fun k ↦ by
    change (cL (d k) * T k).coeff j = _
    rw [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply]; split_ifs <;> simp]
  split_ifs with hj
  · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (fun hnot ↦ absurd hj hnot)]; simp
  · exact Finset.sum_eq_zero fun k hk ↦ by simp [show k ≠ j from fun h ↦ hj (h ▸ hk)]

private theorem coeff_awPoly_neg {K : Type*} [Field K] (q : K) (n : ℕ) (k : ℤ) :
    (awPoly q n).coeff (-k) = (awPoly q n).coeff k := by
  have hinv : LaurentPolynomial.invert (awPoly q n) = awPoly q n := by
    dsimp only [awPoly, awBasePoly]
    rw [map_mul, map_mul, LaurentPolynomial.invert_C, ← AlgEquiv.coe_toRingEquiv,
      ← RingEquiv.coe_toRingHom, TauCeti.map_qPochhammer, TauCeti.map_qPochhammer]
    simp only [RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, map_mul, map_neg,
      LaurentPolynomial.invert_C, LaurentPolynomial.invert_T, neg_neg]; ring
  rw [← LaurentPolynomial.invert_apply, hinv]
private theorem laurentEval_awPoly {K : Type*} [Field K] {z : K} (hz : z ≠ 0) (q : K) (n : ℕ) :
    TauCeti.laurentEval (Units.mk0 z hz) (awPoly q n) = awTerm q z n := by
  dsimp only [awPoly, awBasePoly, awTerm]
  rw [map_mul, map_mul, AlgHom.apply_laurentPolynomial_C, Algebra.algebraMap_self,
    RingHom.id_apply, ← AlgHom.coe_toRingHom, TauCeti.map_qPochhammer, TauCeti.map_qPochhammer]
  simp only [AlgHom.coe_toRingHom, map_mul, map_neg, AlgHom.apply_laurentPolynomial_C,
    TauCeti.laurentEval_T, Algebra.algebraMap_self, RingHom.id_apply, zpow_one, zpow_neg_one,
    Units.val_mk0, Units.val_inv_eq_inv_val]
  rw [show -q * z = -z * q by ring, show -q * z⁻¹ = -z⁻¹ * q by ring]; ring
private theorem aw_core_ring_id {R : Type*} [CommRing R] (Q x Z W : R) (hZW : Z * W = 1) :
    (1 - Q ^ 2 * Z) * (1 + Q ^ 2 * x * Z) - Q * (1 - Z) * (1 + x * W) =
      (1 + Q * x) * (1 + Q ^ 2 * x) * (1 + Q * Z) -
        Q * (1 + Q * Z) * (1 + Q ^ 2 * x * Z) * (1 + x * W) := by
  linear_combination (Q * x + Q ^ 2 * x + Q ^ 3 * x ^ 2 + Q ^ 4 * x ^ 2 * Z) * hZW

section AndrewsWarnaarHelpers
variable {𝕜 : Type*} [NormedField 𝕜]

private theorem laurentEval_eq_tsum_coeff {z : 𝕜} (hz : z ≠ 0) (p : LaurentPolynomial 𝕜) :
    TauCeti.laurentEval (Units.mk0 z hz) p = ∑' j : ℤ, p.coeff j * z ^ j := by
  have hsupp : ∀ q : LaurentPolynomial 𝕜, Summable fun j : ℤ ↦ q.coeff j * z ^ j := fun q ↦
    summable_of_ne_finset_zero (s := q.coeff.support) fun j hj ↦ by
      rw [Finsupp.notMem_support_iff.mp hj, zero_mul]
  induction p using LaurentPolynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, ih₁, ih₂, ← (hsupp p₁).tsum_add (hsupp p₂)]
    exact tsum_congr fun j ↦ by rw [coeff_add_laurent, add_mul]
  | C_mul_T k a =>
    rw [map_mul, AlgHom.apply_laurentPolynomial_C, TauCeti.laurentEval_T,
      Algebra.algebraMap_self, RingHom.id_apply, Units.val_zpow_eq_zpow_val, Units.val_mk0,
      tsum_eq_single k]
    · simp [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply]
    · intro j hj; simp [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply, hj.symm]
private theorem norm_one_add_C_T_mul_coeff {u : 𝕜} (hu : ‖u‖ ≤ 1) {p : LaurentPolynomial 𝕜}
    {B : ℝ} (hp : ∀ k : ℤ, ‖p.coeff k‖ ≤ B) (k : ℤ) :
    ‖((1 + cL u * T 1) * p).coeff k‖ ≤ 2 * B := by
  rw [add_mul, one_mul, mul_assoc, coeff_add_laurent, LaurentPolynomial.coeff_C_mul,
    LaurentPolynomial.coeff_T_mul]
  have hup : ‖u * p.coeff (k - 1)‖ ≤ B := by
    rw [norm_mul]; exact (mul_le_mul hu (hp (k - 1)) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul B)
  linarith [norm_add_le (p.coeff k) (u * p.coeff (k - 1)), hp k]

variable [CompleteSpace 𝕜]

private theorem aw_laurent_telescope {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (n : ℕ) :
    T 1 * (1 - cL (q ^ 2) * T 1) *
        LaurentPolynomial.rescale 𝕜 (Units.mk0 (q ^ 2) (pow_ne_zero 2 hq0)) (awPoly q n) -
      (1 - T 1) * awPoly q n = awDelta q n - awDelta q (n + 1) := by
  let uq2 : 𝕜ˣ := Units.mk0 (q ^ 2) (pow_ne_zero 2 hq0)
  have hZW : (T 1 : LaurentPolynomial 𝕜) * T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  have hd_ne : ∀ k : ℕ, qPochhammer (-q) q k ≠ 0 := fun k ↦ qPochhammer_ne_zero_of_inf hq
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by simpa using hq)) k
  cases n with
  | zero =>
    dsimp only [awPoly, awBasePoly, awDelta, cL]
    simp only [pow_zero, mul_zero, zero_add, TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one,
      mul_one, sub_neg_eq_add, LaurentPolynomial.rescale_C, map_pow, map_ofNat]
    have h1q : 1 + q ≠ 0 := by have h := hd_ne 1; rwa [TauCeti.qPochhammer_one, sub_neg_eq_add] at h
    have hc1 : LaurentPolynomial.C (1 / (1 + q)) * (1 + LaurentPolynomial.C q) = 1 := by
      rw [← map_one LaurentPolynomial.C, ← map_add, ← map_mul, one_div_mul_cancel h1q, map_one]
    linear_combination (2 * T 1) * hc1
  | succ m =>
    have hresc : LaurentPolynomial.rescale 𝕜 uq2 (awPoly q (m + 1)) =
        cL (q ^ (m + 1) / qPochhammer (-q) q (2 * (m + 1) + 1)) *
          qPochhammer ((-cL q * T 1) * cL (q ^ 2)) (cL (q ^ 2)) (m + 1) *
          qPochhammer (-cL q⁻¹ * T (-1)) (cL (q ^ 2)) (m + 1) := by
      dsimp only [awPoly, awBasePoly, cL]
      rw [map_mul, map_mul, LaurentPolynomial.rescale_C, ← AlgHom.coe_toRingHom,
        TauCeti.map_qPochhammer, TauCeti.map_qPochhammer]
      simp only [AlgHom.coe_toRingHom, map_mul, map_neg, LaurentPolynomial.rescale_C,
        LaurentPolynomial.rescale_T, zpow_one, zpow_neg_one, uq2, Units.val_mk0,
        Units.val_inv_eq_inv_val]
      rw [show -LaurentPolynomial.C q * (LaurentPolynomial.C (q ^ 2)⁻¹ * T (-1)) =
          -(LaurentPolynomial.C q * LaurentPolynomial.C (q ^ 2)⁻¹) * T (-1) by ring,
        ← map_mul, show q * (q ^ 2)⁻¹ = q⁻¹ by field_simp [hq0],
        show -LaurentPolynomial.C q * (LaurentPolynomial.C (q ^ 2) * T 1) =
          -LaurentPolynomial.C q * T 1 * LaurentPolynomial.C (q ^ 2) by ring]; ring
    rw [hresc]; dsimp only [awPoly, awBasePoly, awDelta]
    have hQs : qPochhammer (-cL q⁻¹ * T (-1)) (cL (q ^ 2)) (m + 1) =
        (1 + cL q⁻¹ * T (-1)) * qPochhammer (-cL q * T (-1)) (cL (q ^ 2)) m := by
      rw [TauCeti.qPochhammer_succ_left,
        show -cL q⁻¹ * T (-1) * cL (q ^ 2) = -(cL q⁻¹ * cL (q ^ 2)) * T (-1) by ring,
        ← map_mul, show q⁻¹ * q ^ 2 = q by field_simp [hq0]]; ring
    rw [show m + 2 = (m + 1) + 1 from rfl,
      TauCeti.qPochhammer_succ (-cL q * T 1) (cL (q ^ 2)) (m + 1),
      TauCeti.qPochhammer_succ_left (-cL q * T 1) (cL (q ^ 2)) m,
      TauCeti.qPochhammer_succ ((-cL q * T 1) * cL (q ^ 2)) (cL (q ^ 2)) m,
      TauCeti.qPochhammer_succ (-cL q * T (-1)) (cL (q ^ 2)) m, hQs, pow_succ (cL (q ^ 2)) m]
    set P₀ : LaurentPolynomial 𝕜 := qPochhammer ((-cL q * T 1) * cL (q ^ 2)) (cL (q ^ 2)) m
    set Q₀ : LaurentPolynomial 𝕜 := qPochhammer (-cL q * T (-1)) (cL (q ^ 2)) m
    set E : LaurentPolynomial 𝕜 := cL (q ^ 2) ^ m
    have hd : qPochhammer (-q) q (2 * (m + 1) + 1) = qPochhammer (-q) q (2 * m + 1) *
        (1 + q * q ^ (2 * m + 1)) * (1 + q ^ 2 * q ^ (2 * m + 1)) := by
      rw [show 2 * (m + 1) + 1 = ((2 * m + 1) + 1) + 1 by omega,
        TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, pow_succ q (2 * m + 1)]; ring
    have hc_rel : cL (q ^ m / qPochhammer (-q) q (2 * m + 1)) =
        cL (q ^ m / qPochhammer (-q) q (2 * (m + 1) + 1)) * (1 + cL q * (cL q * E)) *
          (1 + cL q ^ 2 * (cL q * E)) := by
      have hsc : q ^ m / qPochhammer (-q) q (2 * m + 1) =
          q ^ m / qPochhammer (-q) q (2 * (m + 1) + 1) * (1 + q * q ^ (2 * m + 1)) *
            (1 + q ^ 2 * q ^ (2 * m + 1)) := by
        rw [div_eq_iff (hd_ne _), show q ^ m / qPochhammer (-q) q (2 * (m + 1) + 1) *
            (1 + q * q ^ (2 * m + 1)) * (1 + q ^ 2 * q ^ (2 * m + 1)) *
            qPochhammer (-q) q (2 * m + 1) = q ^ m / qPochhammer (-q) q (2 * (m + 1) + 1) *
            (qPochhammer (-q) q (2 * m + 1) * (1 + q * q ^ (2 * m + 1)) *
              (1 + q ^ 2 * q ^ (2 * m + 1))) by ring, ← hd, div_mul_cancel₀ _ (hd_ne _)]
      rw [hsc, map_mul, map_mul, map_add, map_add, map_one, map_mul, map_mul,
        show cL (q ^ (2 * m + 1)) = cL q * E by
          dsimp only [E]; rw [pow_add, pow_mul, pow_one, mul_comm, map_mul, map_pow],
        map_pow cL q 2]
    have hZ_inv : (T 1 : LaurentPolynomial 𝕜) * cL q * (1 + cL q⁻¹ * T (-1)) = 1 + cL q * T 1 := by
      rw [show (T 1 : LaurentPolynomial 𝕜) * cL q * (1 + cL q⁻¹ * T (-1)) =
          cL q * T 1 + (cL q * cL q⁻¹) * (T 1 * T (-1)) by ring,
        ← map_mul, mul_inv_cancel₀ hq0, map_one, hZW]; ring
    rw [hc_rel, show cL (q ^ (m + 1) / qPochhammer (-q) q (2 * (m + 1) + 1)) =
        cL (q ^ m / qPochhammer (-q) q (2 * (m + 1) + 1)) * cL q by
        rw [← map_mul, pow_succ, mul_div_right_comm], map_pow cL q 2]
    let S : LaurentPolynomial 𝕜 := cL (q ^ m / qPochhammer (-q) q (2 * (m + 1) + 1)) * P₀ * Q₀
    linear_combination
      S * ((1 - cL q ^ 2 * T 1) * (1 + cL q ^ 2 * (cL q * E) * T 1)) * hZ_inv +
        S * (1 + cL q * T 1) * aw_core_ring_id (cL q) (cL q * E) (T 1) (T (-1)) hZW

private theorem norm_awPoly_coeff_le {q : 𝕜} (hq : ‖q‖ < 1) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (n : ℕ) (j : ℤ), ‖(awPoly q n).coeff j‖ ≤ K * ‖q‖ ^ n * ‖q‖ ^ (j.natAbs ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hqp2_inf : qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  set M₁ : ℝ := Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖))
  set M₂ : ℝ := (1 + ‖q ^ 2‖) * Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) /
    ‖qPochhammerInf (q ^ 2) (q ^ 2)‖
  have hC0 := invNegPochBound_nonneg q
  refine ⟨invNegPochBound q * (M₁ * (M₂ * M₂)), by positivity, fun n j ↦ ?_⟩
  have hB : ‖(awBasePoly q n).coeff j‖ ≤ M₁ * (M₂ * M₂) * ‖q‖ ^ (j.natAbs ^ 2) := by
    rw [coeff_awBasePoly]; split_ifs with hj
    · rw [norm_mul, norm_pow]; refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) _)
      by_cases hlt : 2 * n < (n + j).toNat
      · rw [QAnalogue.qBinom_eq_zero_of_lt _ hlt, norm_zero]; positivity
      · rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq2 (Nat.le_of_not_lt hlt),
          div_eq_mul_inv, mul_inv, norm_mul, norm_mul]
        exact mul_le_mul (QCalculus.norm_qPochhammer_le_exp (q ^ 2) hq2 (2 * n))
          (mul_le_mul (norm_inv_qPochhammer_le hq2 hqp2_inf (n + j).toNat)
            (norm_inv_qPochhammer_le hq2 hqp2_inf (2 * n - (n + j).toNat))
            (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
    · rw [norm_zero]; positivity
  rw [awPoly, LaurentPolynomial.coeff_C_mul, div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (norm_inv_qPochhammer_neg_le hq (2 * n + 1))
    (pow_nonneg (norm_nonneg q) n)) hB (norm_nonneg _)
    (mul_nonneg (pow_nonneg (norm_nonneg q) n) hC0)).trans_eq (by ring)

private theorem tendsto_awDelta_coeff_zero {q : 𝕜} (hq : ‖q‖ < 1) (j : ℤ) :
    Tendsto (fun n : ℕ ↦ (awDelta q n).coeff j) atTop (nhds 0) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]; obtain ⟨K, hK0, hK⟩ := norm_awPoly_coeff_le hq
  refine squeeze_zero_norm (a := fun m : ℕ ↦ 4 * K * ‖q‖ ^ m) (fun m ↦ ?_) ?_
  · have hfac : awDelta q (m + 1) =
        (1 + cL q * T 1) * ((1 + cL (q ^ (2 * m + 1)) * T 1) * awPoly q m) := by
      dsimp only [awDelta, awPoly, awBasePoly]; rw [TauCeti.qPochhammer_succ (-cL q * T 1),
        show cL (q ^ (2 * m + 1)) = cL q * cL (q ^ 2) ^ m by
          rw [pow_add, pow_mul, pow_one, mul_comm, map_mul, map_pow]]; ring
    rw [hfac]
    have hb0 : ∀ k : ℤ, ‖(awPoly q m).coeff k‖ ≤ K * ‖q‖ ^ m := fun k ↦
      (hK m k).trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg q) hq.le))
    have hb1 : ∀ k : ℤ,
        ‖((1 + cL (q ^ (2 * m + 1)) * T 1) * awPoly q m).coeff k‖ ≤ 2 * (K * ‖q‖ ^ m) :=
      norm_one_add_C_T_mul_coeff (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le) hb0
    exact (norm_one_add_C_T_mul_coeff hq.le hb1 j).trans_eq (by ring)
  · simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq)

private theorem aw_tsum_diff_coeff_eval [CharZero 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∀ m : ℕ, (∑' n : ℕ, (((1 - T 1) * awPoly q n).coeff (-(m : ℤ)))) = q ^ (m * (m + 1))) ∧
    (∀ m : ℕ, (∑' n : ℕ, (((1 - T 1) * awPoly q n).coeff ((m + 1 : ℕ) : ℤ))) =
      -q ^ (m * (m + 1))) := by
  let uq2 : 𝕜ˣ := Units.mk0 (q ^ 2) (pow_ne_zero 2 hq0)
  let Qn : ℕ → LaurentPolynomial 𝕜 := fun n ↦ (1 - T 1) * awPoly q n
  let ell : ℕ → ℤ → 𝕜 := fun n j ↦ (Qn n).coeff j
  obtain ⟨K, _, hK⟩ := norm_awPoly_coeff_le hq
  have hsum_poly : ∀ k : ℤ, Summable fun n : ℕ ↦ (awPoly q n).coeff k := fun k ↦
    Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left K) fun n ↦
      (hK n k).trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg q) hq.le))
  have hsum_ell : ∀ j : ℤ, Summable fun n : ℕ ↦ ell n j := fun j ↦
    ((hsum_poly j).sub (hsum_poly (j - 1))).congr fun n ↦ (coeff_one_sub_T_mul _ j).symm
  let L : ℤ → 𝕜 := fun j ↦ ∑' n : ℕ, ell n j
  have htel_step : ∀ (n : ℕ) (j : ℤ), (q ^ 2) ^ (j - 1) * ell n (j - 1) - ell n j =
      (awDelta q n).coeff j - (awDelta q (n + 1)).coeff j := fun n j ↦ by
    have h1 := congrArg (fun p : LaurentPolynomial 𝕜 ↦ p.coeff j) (aw_laurent_telescope hq hq0 n)
    rw [coeff_sub_laurent, coeff_sub_laurent] at h1
    have hresc_Q : (1 - cL (q ^ 2) * T 1) * LaurentPolynomial.rescale 𝕜 uq2 (awPoly q n) =
        LaurentPolynomial.rescale 𝕜 uq2 (Qn n) := by
      dsimp only [Qn]; rw [map_mul, map_sub, map_one, LaurentPolynomial.rescale_T, zpow_one]; rfl
    rwa [mul_assoc, hresc_Q, LaurentPolynomial.coeff_T_mul, coeff_rescale_laurent,
      Units.val_zpow_eq_zpow_val, Units.val_mk0] at h1
  have hrec : ∀ j : ℤ, (q ^ 2) ^ (j - 1) * L (j - 1) - L j = if j = 1 then 2 else 0 := fun j ↦ by
    let f : ℕ → 𝕜 := fun n ↦ (awDelta q n).coeff j - (awDelta q (n + 1)).coeff j
    have hf_sum : Summable f := (((hsum_ell (j - 1)).mul_left ((q ^ 2) ^ (j - 1))).sub
      (hsum_ell j)).congr fun n ↦ htel_step n j
    have hsum_N : ∀ N : ℕ, (∑ n ∈ Finset.range N, f n) =
        (awDelta q 0).coeff j - (awDelta q N).coeff j := fun N ↦ by
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; dsimp only [f]; ring
    have htsum_f : (∑' n : ℕ, f n) = (awDelta q 0).coeff j :=
      tendsto_nhds_unique hf_sum.hasSum.tendsto_sum_nat
        (by simp_rw [hsum_N]; simpa using tendsto_const_nhds.sub (tendsto_awDelta_coeff_zero hq j))
    have hd0 : (awDelta q 0).coeff j = if j = 1 then 2 else 0 := by
      simp only [awDelta, LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply]
      by_cases hj : j = 1 <;> simp [hj, Ne.symm]
    rw [← hd0, ← htsum_f, tsum_congr fun n ↦ (htel_step n j).symm,
      ((hsum_ell (j - 1)).mul_left ((q ^ 2) ^ (j - 1))).tsum_sub (hsum_ell j), tsum_mul_left]
  have hsymm_L : L 1 = -L 0 := by
    dsimp only [L]; rw [tsum_congr (g := fun n ↦ -ell n 0) fun n ↦ by
      dsimp only [ell, Qn]; rw [coeff_one_sub_T_mul, coeff_one_sub_T_mul,
        show (1 : ℤ) - 1 = 0 from rfl, show (0 : ℤ) - 1 = -1 from rfl, coeff_awPoly_neg q n 1]
      ring, tsum_neg]
  have hL0 : L 0 = 1 := by
    have h1 := hrec 1; simp only [sub_self, zpow_zero, one_mul, ↓reduceIte, hsymm_L] at h1
    exact mul_left_cancel₀ (two_ne_zero : (2 : 𝕜) ≠ 0) (by linear_combination h1)
  refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
  · change L (-(m : ℤ)) = q ^ (m * (m + 1))
    induction m with
    | zero => simpa using hL0
    | succ m ih =>
      have hm := hrec (-(m : ℤ)); simp only [show -(m : ℤ) ≠ 1 by omega, ↓reduceIte,
        show -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) by omega, ih, zpow_neg, zpow_natCast,
        ← pow_mul] at hm
      rw [(inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hq0)).mp (sub_eq_zero.mp hm), ← pow_add]
      congr 1; ring
  · change L ((m + 1 : ℕ) : ℤ) = -q ^ (m * (m + 1))
    induction m with
    | zero => simpa [hL0] using hsymm_L
    | succ m ih =>
      have hm := hrec ((m + 1 + 1 : ℕ) : ℤ)
      simp only [show ((m + 1 + 1 : ℕ) : ℤ) ≠ 1 by omega, ↓reduceIte,
        show ((m + 1 + 1 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) by omega, ih, zpow_natCast,
        ← pow_mul] at hm
      rw [← sub_eq_zero.mp hm, mul_neg, ← pow_add]; congr 2; ring

private theorem norm_awTerm_le {q u v : 𝕜} (hq : ‖q‖ < 1) {U V : ℝ} (hu : ‖u‖ ≤ U) (hv : ‖v‖ ≤ V)
    (n : ℕ) :
    ‖qPochhammer u (q ^ 2) n * qPochhammer v (q ^ 2) n * q ^ n / qPochhammer (-q) q (2 * n + 1)‖ ≤
      Real.exp (U / (1 - ‖q ^ 2‖)) * Real.exp (V / (1 - ‖q ^ 2‖)) *
        invNegPochBound q * ‖q‖ ^ n := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hb1 := (QCalculus.norm_qPochhammer_le_exp u hq2 n).trans
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hu (sub_pos.mpr hq2).le))
  have hb2 := (QCalculus.norm_qPochhammer_le_exp v hq2 n).trans
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hv (sub_pos.mpr hq2).le))
  rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_pow]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity))
    (pow_nonneg (norm_nonneg q) n)) (norm_inv_qPochhammer_neg_le hq (2 * n + 1))
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

private theorem one_sub_mul_tsum_andrews_warnaar [CharZero 𝕜] {q z : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hz : z ≠ 0) : (1 - z) * (∑' n : ℕ, awTerm q z n) = (1 - z) *
      ∑' m : ℕ, (∑ j ∈ Finset.range (2 * m + 1), z ^ j) * z ^ (-(m : ℤ)) * q ^ (m * (m + 1)) := by
  let a : ℕ → ℤ → 𝕜 := fun n j ↦ (((1 - T 1) * awPoly q n).coeff j) * z ^ j
  obtain ⟨K, _, hK⟩ := norm_awPoly_coeff_le hq
  let g : ℤ → ℝ := fun j ↦ ‖q‖ ^ (j.natAbs ^ 2) * ‖z ^ j‖
  have hg_nat : ∀ w : 𝕜, Summable fun r : ℕ ↦ ‖q‖ ^ (r ^ 2) * ‖w‖ ^ r := fun w ↦
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by
        rw [Nat.choose_two_right, sq]
        exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left r (Nat.sub_le r 1))))
      (by positivity)) (summable_pow_choose_two_mul_pow (norm_nonneg q) hq ‖w‖ (norm_nonneg w))
  have hg_sum : Summable g := summable_int_iff_summable_nat_and_neg.mpr
    ⟨(hg_nat z).congr fun r ↦ by simp [g], (hg_nat z⁻¹).congr fun r ↦ by simp [g, zpow_neg]⟩
  let G : ℤ → ℝ := fun j ↦ g j + g (j - 1) * ‖z‖
  have hG_sum : Summable G :=
    hg_sum.add (((Equiv.subRight (1 : ℤ)).summable_iff.mpr hg_sum).mul_right ‖z‖)
  have ha_bd : ∀ (n : ℕ) (j : ℤ), ‖a n j‖ ≤ K * ‖q‖ ^ n * G j := fun n j ↦ by
    dsimp only [a, G, g]; rw [coeff_one_sub_T_mul, sub_mul]
    have hzj : z ^ j = z ^ (j - 1) * z := by
      conv_lhs => rw [show j = j - 1 + 1 by omega]
      exact zpow_add_one₀ hz (j - 1)
    have h1 : ‖(awPoly q n).coeff j * z ^ j‖ ≤ K * ‖q‖ ^ n * ‖q‖ ^ (j.natAbs ^ 2) * ‖z ^ j‖ := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hK n j) (norm_nonneg _)
    have h2 : ‖(awPoly q n).coeff (j - 1) * z ^ j‖ ≤
        K * ‖q‖ ^ n * ‖q‖ ^ ((j - 1).natAbs ^ 2) * ‖z ^ (j - 1)‖ * ‖z‖ := by
      rw [hzj, ← mul_assoc, norm_mul, norm_mul]; exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hK n (j - 1)) (norm_nonneg _)) (norm_nonneg z)
    exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq (by ring)))
  have hN_row : ∀ n : ℕ, Summable fun j : ℤ ↦ ‖a n j‖ := fun n ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (ha_bd n) (hG_sum.mul_left (K * ‖q‖ ^ n))
  have hN_prod : Summable fun p : ℕ × ℤ ↦ ‖a p.1 p.2‖ :=
    (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨hN_row, Summable.of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ((hN_row n).tsum_le_tsum (ha_bd n)
        (hG_sum.mul_left (K * ‖q‖ ^ n))).trans_eq tsum_mul_left)
      (((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left K).mul_right (∑' j : ℤ, G j))⟩
  obtain ⟨hN_col, hN_outer⟩ := (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp
    ((Equiv.prodComm ℤ ℕ).summable_iff.mpr hN_prod)
  have ha_outer : Summable fun j : ℤ ↦ ∑' n : ℕ, a n j :=
    Summable.of_norm_bounded hN_outer fun j ↦ norm_tsum_le_tsum_norm (hN_col j)
  obtain ⟨hcol_neg, hcol_pos⟩ := aw_tsum_diff_coeff_eval hq hq0
  calc (1 - z) * ∑' n : ℕ, awTerm q z n = ∑' n : ℕ, ∑' j : ℤ, a n j := by
        rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_; dsimp only [a]
        rw [← laurentEval_eq_tsum_coeff hz ((1 - T 1) * awPoly q n), map_mul, map_sub, map_one,
          TauCeti.laurentEval_T_one, Units.val_mk0, laurentEval_awPoly hz q n]
    _ = ∑' j : ℤ, ∑' n : ℕ, a n j := (Summable.tsum_comm' hN_prod.of_norm
        (fun n ↦ (hN_row n).of_norm) (fun j ↦ (hN_col j).of_norm)).symm
    _ = _ := by
        rw [tsum_int_pair ha_outer, ← tsum_mul_left]; refine tsum_congr fun m ↦ ?_; dsimp only [a]
        rw [tsum_mul_right, tsum_mul_right, hcol_neg m, hcol_pos m, zpow_natCast z (m + 1),
          show q ^ (m * (m + 1)) * z ^ (-(m : ℤ)) + -q ^ (m * (m + 1)) * z ^ (m + 1) =
            (z ^ (-(m : ℤ)) - z ^ (m + 1)) * q ^ (m * (m + 1)) by ring,
          zpow_neg_sub_pow_succ hz m]; ring
end AndrewsWarnaarHelpers

/-- Absolute summability of the Andrews–Warnaar `q`-hypergeometric series `(4.3)` for `‖q‖ < 1`. -/
theorem summable_norm_andrews_warnaar_lhs {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (z : 𝕜) : Summable fun n : ℕ ↦
      ‖qPochhammer (-z * q) (q ^ 2) n * qPochhammer (-z⁻¹ * q) (q ^ 2) n * q ^ n /
        qPochhammer (-q) q (2 * n + 1)‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ norm_awTerm_le hq le_rfl le_rfl n)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _)

/-- Polynomial-sum form of the Andrews–Warnaar identity (`\label{AW}`, Equation `(4.3)`), valid for
all `z ≠ 0` (including `z = 1`) over any complete characteristic-zero normed field `𝕜`. -/
theorem tsum_andrews_warnaar_geom {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]
    {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    (∑' n : ℕ, qPochhammer (-z * q) (q ^ 2) n * qPochhammer (-z⁻¹ * q) (q ^ 2) n * q ^ n /
        qPochhammer (-q) q (2 * n + 1)) =
      ∑' n : ℕ, (∑ j ∈ Finset.range (2 * n + 1), z ^ j) * z ^ (-(n : ℤ)) * q ^ (n * (n + 1)) := by
  by_cases hq0 : q = 0
  · subst hq0; rw [tsum_eq_single 0, tsum_eq_single 0]; · simp
    · intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [zero_pow (by positivity), mul_zero]
    · intro n hn; rw [zero_pow hn, mul_zero, zero_div]
  · by_cases hz1 : z = 1
    · subst hz1; obtain ⟨hw_lb, hw_ub, hw0, hw1, hw_lim⟩ := one_sub_pow_succ_props hq hq0
      have hstep : ∀ m : ℕ, (∑' n : ℕ, awTerm q (1 - q ^ (m + 1)) n) =
          ∑' n : ℕ, (∑ j ∈ Finset.range (2 * n + 1), (1 - q ^ (m + 1)) ^ j) *
            (1 - q ^ (m + 1)) ^ (-(n : ℤ)) * q ^ (n * (n + 1)) := fun m ↦
        mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm (hw1 m)))
          (one_sub_mul_tsum_andrews_warnaar hq hq0 (hw0 m))
      have ht_qp : ∀ (n : ℕ) {u : ℕ → 𝕜} {c : 𝕜}, Tendsto u atTop (nhds c) → Tendsto
          (fun m : ℕ ↦ qPochhammer (u m) (q ^ 2) n) atTop (nhds (qPochhammer c (q ^ 2) n)) := by
        intro n; induction n with
        | zero => intro _ _ _; simp
        | succ k ih =>
          intro u c hu; simp_rw [TauCeti.qPochhammer_succ]
          exact (ih hu).mul (tendsto_const_nhds.sub (hu.mul_const ((q ^ 2) ^ k)))
      have hLHS : Tendsto (fun m : ℕ ↦ ∑' n : ℕ, awTerm q (1 - q ^ (m + 1)) n) atTop
          (nhds (∑' n : ℕ, awTerm q 1 n)) := by
        refine tendsto_tsum_of_dominated_convergence
          ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _) (fun n ↦ ?_)
          (Filter.Eventually.of_forall fun m n ↦
            norm_awTerm_le (U := 2) (V := (1 - ‖q‖)⁻¹) hq ?_ ?_ n)
        · exact (((ht_qp n (hw_lim.neg.mul_const q)).mul
            (ht_qp n ((hw_lim.inv₀ one_ne_zero).neg.mul_const q))).mul_const (q ^ n)).div_const _
        · rw [norm_mul, norm_neg]
          exact (mul_le_of_le_one_right (norm_nonneg _) hq.le).trans (hw_ub m)
        · rw [norm_mul, norm_neg, norm_inv]
          exact (mul_le_of_le_one_right (inv_nonneg.mpr (norm_nonneg _)) hq.le).trans
            (inv_anti₀ (sub_pos.mpr hq) (hw_lb m))
      have hRHS := tendsto_tsum_geom_one_sub_pow hq hq0 (fun _ ↦ 1) (fun _ ↦ by simp)
        (fun n ↦ n * (n + 1)) (fun _ ↦ Nat.div_le_self _ 2)
      simp only [one_mul] at hRHS
      rw [show (∑' n : ℕ, (∑ j ∈ Finset.range (2 * n + 1), (1 : 𝕜) ^ j) * (1 : 𝕜) ^ (-(n : ℤ)) *
          q ^ (n * (n + 1))) = ∑' n : ℕ, (2 * (n : 𝕜) + 1) * q ^ (n * (n + 1)) from
        tsum_congr fun n ↦ by simp [Nat.cast_add, Nat.cast_mul]]
      exact tendsto_nhds_unique hLHS (hRHS.congr fun m ↦ (hstep m).symm)
    · exact mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hz1))
        (one_sub_mul_tsum_andrews_warnaar hq hq0 hz)

/-- Andrews–Warnaar identity (`\label{AW}`, Equation `(4.3)`): for `‖q‖ < 1`, `z ≠ 0`, and `z ≠ 1`,
`\sum_{n=0}^\infty \frac{(-z q; q^2)_n (-z^{-1} q; q^2)_n q^n}{(-q; q)_{2n+1}} =
\sum_{n=0}^\infty \frac{1 - z^{2n+1}}{1 - z} z^{-n} q^{n(n+1)}`. -/
theorem tsum_andrews_warnaar {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]
    {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) (hz1 : z ≠ 1) :
    (∑' n : ℕ, qPochhammer (-z * q) (q ^ 2) n * qPochhammer (-z⁻¹ * q) (q ^ 2) n * q ^ n /
        qPochhammer (-q) q (2 * n + 1)) =
      ∑' n : ℕ, ((1 - z ^ (2 * n + 1)) / (1 - z)) * z ^ (-(n : ℤ)) * q ^ (n * (n + 1)) :=
  (tsum_andrews_warnaar_geom hq hz).trans (tsum_congr fun n ↦ by
    rw [eq_div_of_mul_eq (sub_ne_zero.mpr (Ne.symm hz1)) (geom_sum_mul_neg z (2 * n + 1))])

/-- Specialization of the Andrews–Warnaar identity `(4.3)` at `z = -1` (`main.tex` line 562):
`\sum_{n=0}^\infty \frac{(q; q^2)_n^2 q^n}{(-q; q)_{2n+1}} = \sum_{n=0}^\infty (-1)^n q^{n^2+n}`. -/
theorem tsum_andrews_warnaar_neg_one {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, qPochhammer q (q ^ 2) n ^ 2 * q ^ n / qPochhammer (-q) q (2 * n + 1)) =
      ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n ^ 2 + n) := by
  have hz1 : (-1 : 𝕜) ≠ 1 := fun h ↦ (two_ne_zero : (2 : 𝕜) ≠ 0) (by linear_combination -h)
  refine (tsum_congr fun n ↦ ?_).trans
    ((tsum_andrews_warnaar hq (by norm_num : (-1 : 𝕜) ≠ 0) hz1).trans (tsum_congr fun n ↦ ?_))
  · rw [neg_neg, one_mul, inv_neg, inv_one, neg_neg, one_mul, sq]
  · rw [show (-1 : 𝕜) ^ (2 * n + 1) = -1 by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one],
      show (1 : 𝕜) - (-1) = 2 by ring, div_self (two_ne_zero : (2 : 𝕜) ≠ 0), one_mul,
      zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one, show n * (n + 1) = n ^ 2 + n by ring]

/-- Specialization of the Andrews–Warnaar identity `(4.3)` at `z = 1` (`main.tex` line 615):
`\sum_{n=0}^\infty \frac{(-q; q^2)_n^2 q^n}{(-q; q)_{2n+1}} =
\sum_{n=0}^\infty (2n + 1) q^{n(n+1)}`. -/
theorem tsum_andrews_warnaar_one {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, qPochhammer (-q) (q ^ 2) n ^ 2 * q ^ n / qPochhammer (-q) q (2 * n + 1)) =
      ∑' n : ℕ, (2 * (n : 𝕜) + 1) * q ^ (n * (n + 1)) :=
  (tsum_congr fun n ↦ by rw [inv_one, neg_one_mul, sq]).trans
    ((tsum_andrews_warnaar_geom hq (one_ne_zero : (1 : 𝕜) ≠ 0)).trans
      (tsum_congr fun n ↦ by simp [Nat.cast_add, Nat.cast_mul]))

/-! ### Section 6: Proof of Theorem 4 -/

/-- Infinite `q`-Pochhammer evaluation of the Section 6 series (`main.tex` lines 642–651). -/
theorem tsum_B'_qPochhammer_eq_gaussPsi {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    (∑' m : ℕ, q ^ (m + 1) * qPochhammerInf (-q ^ (m + 2)) q ^ 2 *
        qPochhammerInf (q ^ (m + 2)) q * qPochhammer (q ^ (m + 2)) q (m + 1)) =
      (qPochhammerInf (q ^ 2) (q ^ 2) / qPochhammerInf q (q ^ 2)) ^ 2 -
        qPochhammerInf (q ^ 2) (q ^ 2) / qPochhammerInf q (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hodd_ne := right_ne_zero_of_mul_eq_one (QCalculus.qPochhammerInf_neg_mul_odd_eq_one hq)
  have hterm : ∀ m : ℕ, q ^ (m + 1) * qPochhammerInf (-q ^ (m + 2)) q ^ 2 *
        qPochhammerInf (q ^ (m + 2)) q * qPochhammer (q ^ (m + 2)) q (m + 1) =
      (qPochhammerInf (q ^ 2) (q ^ 2) / qPochhammerInf q (q ^ 2)) *
        (qPochhammer q (q ^ 2) (m + 1) / qPochhammer (q ^ 2) (q ^ 2) (m + 1) * q ^ (m + 1)) := by
    intro m; rw [show m + 2 = (m + 1) + 1 from rfl]; set n : ℕ := m + 1; set a : 𝕜 := q ^ (n + 1)
    have hfac_neg := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (-q) n
    rw [show -q * q ^ n = -a by dsimp only [a]; rw [pow_succ]; ring] at hfac_neg
    have hfac_even := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (q ^ 2) n
    rw [show q ^ 2 * (q ^ 2) ^ n = a ^ 2 by
        dsimp only [a]; rw [← pow_succ', ← pow_mul, ← pow_mul, mul_comm 2 (n + 1)],
      QCalculus.qPochhammerInf_sq_eq_mul_neg a hq] at hfac_even
    have hadd := TauCeti.qPochhammer_add q q n n
    rw [← two_mul, show q * q ^ n = a by dsimp only [a]; rw [← pow_succ'],
      QCalculus.qPochhammer_two_mul q q n, ← sq] at hadd
    have hsq_fin := QCalculus.qPochhammer_sq_sq q q n
    have hqp_q : qPochhammer q q n ≠ 0 := qPochhammer_ne_zero_of_inf hq
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq) n
    have hqp_nq : qPochhammer (-q) q n ≠ 0 := qPochhammer_ne_zero_of_inf (a := -q) hq
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by simpa using hq)) n
    have h1 : qPochhammerInf a q * qPochhammerInf (-a) q =
        qPochhammerInf (q ^ 2) (q ^ 2) / qPochhammer (q ^ 2) (q ^ 2) n :=
      eq_div_of_mul_eq (hsq_fin ▸ mul_ne_zero hqp_q hqp_nq) (by linear_combination -hfac_even)
    have h2 : qPochhammerInf (-a) q = qPochhammerInf (-q) q / qPochhammer (-q) q n :=
      eq_div_of_mul_eq hqp_nq (by linear_combination -hfac_neg)
    have h3 : qPochhammer a q n =
        qPochhammer q (q ^ 2) n * qPochhammer (q ^ 2) (q ^ 2) n / qPochhammer q q n :=
      eq_div_of_mul_eq hqp_q (by linear_combination -hadd)
    rw [show q ^ n * qPochhammerInf (-a) q ^ 2 * qPochhammerInf a q * qPochhammer a q n =
        q ^ n * qPochhammerInf (-a) q * (qPochhammerInf a q * qPochhammerInf (-a) q) *
          qPochhammer a q n by ring,
      h1, h2, h3, QCalculus.qPochhammerInf_neg_eq_inv_odd hq, hsq_fin]
    field_simp [hodd_ne, hqp_q, hqp_nq]
  rw [tsum_congr hterm, tsum_mul_left]
  have h0 := (QCalculus.summable_qBinomial_term q hq2 hq).tsum_eq_zero_add
  have htsum := QCalculus.tsum_qBinomial q hq2 hq; rw [← sq] at htsum
  simp only [TauCeti.qPochhammer_zero, div_one, pow_zero, mul_one, htsum] at h0
  rw [show (∑' m : ℕ, qPochhammer q (q ^ 2) (m + 1) / qPochhammer (q ^ 2) (q ^ 2) (m + 1) *
        q ^ (m + 1)) = qPochhammerInf (q ^ 2) (q ^ 2) / qPochhammerInf q (q ^ 2) - 1 by
      linear_combination -h0]; ring

/-- Triangular-series evaluation of the Section 6 `q`-Pochhammer series (`main.tex` lines 189–192
and 642–653). -/
theorem tsum_B'_qPochhammer {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    (∑' m : ℕ, q ^ (m + 1) * qPochhammerInf (-q ^ (m + 2)) q ^ 2 *
        qPochhammerInf (q ^ (m + 2)) q * qPochhammer (q ^ (m + 2)) q (m + 1)) =
      (∑' n : ℕ, q ^ (n * (n + 1) / 2)) ^ 2 - ∑' n : ℕ, q ^ (n * (n + 1) / 2) := by
  rw [tsum_B'_qPochhammer_eq_gaussPsi hq, ← gaussPsi_eq_div hq, gaussPsi_eq_tsum hq]

/-- Analytic generating series identity for `B'` (`\label{thm B'}`, Theorem 4):
`\sum_{n=1}^\infty B'(n) q^n = (\sum_{n=0}^\infty q^{n(n+1)/2})^2 -
\sum_{n=0}^\infty q^{n(n+1)/2}`. -/
theorem thm_B'_tsum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) : (∑' n : ℕ, (B' (n + 1) : 𝕜) * q ^ (n + 1)) =
      (∑' n : ℕ, q ^ (n * (n + 1) / 2)) ^ 2 - ∑' n : ℕ, q ^ (n * (n + 1) / 2) := by
  rw [(tsum_B' hq).2, tsum_B'_qPochhammer hq]

end Papers.arxiv_2412_11508
