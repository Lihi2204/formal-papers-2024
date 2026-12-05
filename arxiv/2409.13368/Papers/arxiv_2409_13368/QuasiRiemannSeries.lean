module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Thu Nguyen, "Goldbach representations
   with several primes", arXiv:2409.13368, https://arxiv.org/abs/2409.13368, DOI:
   https://doi.org/10.1016/j.jnt.2025.07.008. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_13368.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Generating Power Series, Binomial Identities, and Major-Arc Root Bounds

This module formalizes the generating-series, binomial-difference, and major-arc $k$-th root
estimates of Section 3 of Thi Thu Nguyen, *Goldbach representations with several primes*
(`arXiv:2409.13368v1`):

1. **Generating power series**: $F(z) = \sum_{n \ge 1} \Lambda(n) z^n$ on $|z| < 1$ satisfies
   $F(z)^k = \sum_{n \ge 1} G_k(n) z^n = (1 - z) \sum_{n \ge 1} S_k(n) z^n$.
2. **Binomial-difference identity**: the alternating binomial power sums
   $f_{k, i} = \sum_{m=0}^{k-1} (-1)^m \binom{k}{m} (k - m)^i$ vanish for $1 \le i \le k - 1$
   and satisfy $f_{k, k} = k!$, yielding the asymptotic expansion
   $\sum_{n \ge 1} n^k z^n = k! (1 - z)^{-k-1} + O(|1 - z|^{-k})$ on $|z| < 1$.
3. **Major-arc $k$-th root extraction**: on $|z| = 1 - 1/N$ with
   $|1 - z| < N^{\delta/(k+1) - 1}$, continuity along the arc and polynomial separation give
   $|F(z) - (1 - z)^{-1}| \ll_k |1 - z|^k N^{k + 1 - \delta}$.

* **Source correspondence** (`arXiv:2409.13368v1`): Section 3 generating-series identities,
  Lemma `\label{lem1}`, `\eqref{F}`, major arc $\mathfrak{M}$, and `\eqref{F(z)}`.
* **Source discrepancies**: None.

All declarations are stated on canonical `Mathlib` types and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory Metric
open ArithmeticFunction (vonMangoldt)
open scoped Topology BigOperators

namespace Papers.arxiv_2409_13368

/-! ### Section 1: Generating Power Series for Goldbach Convolutions -/
/-- Generating power series `F(z) = ∑_{n ≥ 1} Λ(n) z^n` on the open unit disk `‖z‖ < 1`. -/
noncomputable def vonMangoldtSeries (z : ℂ) : ℂ :=
  ∑' n : ℕ, if n = 0 then 0 else (vonMangoldt n : ℂ) * z ^ n

/-- Unfolded series definition of `vonMangoldtSeries`. -/
theorem vonMangoldtSeries_def (z : ℂ) :
    vonMangoldtSeries z = ∑' n : ℕ, if n = 0 then 0 else (vonMangoldt n : ℂ) * z ^ n := rfl

/-- Since `Λ(0) = 0`, `vonMangoldtSeries z` equals the unguarded `tsum`. -/
theorem vonMangoldtSeries_eq_tsum (z : ℂ) :
    vonMangoldtSeries z = ∑' n : ℕ, (vonMangoldt n : ℂ) * z ^ n :=
  tsum_congr fun n ↦ by by_cases hn : n = 0 <;> simp [hn]

/-- Summability of `n * r^n` for `0 ≤ r < 1`. -/
theorem summable_natCast_mul_rpow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ (n : ℝ) * r ^ n) := by
  simpa [mul_comm] using summable_pow_mul_geometric_of_norm_lt_one (k := 1)
    (r := r) (by simpa [Real.norm_of_nonneg hr0] using hr1)

/-- Absolute summability of `Λ(n) z^n` on `‖z‖ < 1`. -/
theorem summable_norm_vonMangoldt_mul_pow {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(vonMangoldt n : ℂ) * z ^ n‖) := by
  refine (summable_natCast_mul_rpow (norm_nonneg z) hz).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    norm_pow]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact mul_le_mul_of_nonneg_right (ArithmeticFunction.vonMangoldt_le_log.trans
      ((Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).trans (by linarith)))
      (pow_nonneg (norm_nonneg z) n)

/-- Summability of the defining series of `vonMangoldtSeries z` on `‖z‖ < 1`. -/
theorem summable_vonMangoldtSeries {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ if n = 0 then 0 else (vonMangoldt n : ℂ) * z ^ n) :=
  (summable_norm_vonMangoldt_mul_pow hz).of_norm.congr fun n ↦ by by_cases hn : n = 0 <;> simp [hn]

/-- `vonMangoldtSeries r` is real for every real `r`. -/
theorem vonMangoldtSeries_ofReal_im (r : ℝ) : (vonMangoldtSeries r).im = 0 := by
  rw [vonMangoldtSeries_eq_tsum]
  simp_rw [show ∀ n : ℕ, (vonMangoldt n : ℂ) * (r : ℂ) ^ n = ((vonMangoldt n * r ^ n : ℝ) : ℂ)
    from fun _ ↦ by push_cast; rfl, ← Complex.ofReal_tsum, Complex.ofReal_im]

/-- `vonMangoldtSeries r` has nonnegative real part for `0 ≤ r`. -/
theorem vonMangoldtSeries_ofReal_re_nonneg {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ (vonMangoldtSeries r).re := by
  rw [vonMangoldtSeries_eq_tsum]
  simp_rw [show ∀ n : ℕ, (vonMangoldt n : ℂ) * (r : ℂ) ^ n = ((vonMangoldt n * r ^ n : ℝ) : ℂ)
    from fun _ ↦ by push_cast; rfl, ← Complex.ofReal_tsum, Complex.ofReal_re]
  exact tsum_nonneg fun n ↦ mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (pow_nonneg hr n)

private lemma tsum_mul_tsum_pow {a b : ℕ → ℂ} {z : ℂ}
    (ha : Summable fun n ↦ ‖a n‖ * ‖z‖ ^ n) (hb : Summable fun n ↦ ‖b n‖ * ‖z‖ ^ n) :
    Summable (fun n ↦ (∑ m ∈ Finset.range (n + 1), ‖a m‖ * ‖b (n - m)‖) * ‖z‖ ^ n) ∧
      (∑' n, a n * z ^ n) * (∑' n, b n * z ^ n) =
        ∑' n, (∑ m ∈ Finset.range (n + 1), a m * b (n - m)) * z ^ n := by
  have ha' : Summable fun n ↦ a n * z ^ n := .of_norm (by simpa [norm_mul, norm_pow] using ha)
  have hb' : Summable fun n ↦ b n * z ^ n := .of_norm (by simpa [norm_mul, norm_pow] using hb)
  have hpn := ha.mul_of_nonneg hb (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hp : Summable fun p : ℕ × ℕ ↦ (a p.1 * z ^ p.1) * (b p.2 * z ^ p.2) :=
    .of_norm (hpn.congr fun p ↦ by simp [norm_pow])
  let e := Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ ↦ p.1 + p.2)
  have hfib : ∀ (f g : ℕ → ℂ) (w : ℂ) (n : ℕ),
      (∑' q : {p : ℕ × ℕ // p.1 + p.2 = n}, (f q.1.1 * w ^ q.1.1) * (g q.1.2 * w ^ q.1.2)) =
        (∑ m ∈ Finset.range (n + 1), f m * g (n - m)) * w ^ n := fun f g w n ↦ by
    let φ : Finset.range (n + 1) → {p : ℕ × ℕ // p.1 + p.2 = n} :=
      fun m ↦ ⟨(m.1, n - m.1), Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp m.2))⟩
    have hφ_bij : Function.Bijective φ :=
      ⟨fun x y h ↦ Subtype.ext (Prod.mk.inj (Subtype.mk.inj h)).1,
       fun ⟨⟨i, j⟩, hij⟩ ↦ ⟨⟨i, Finset.mem_range.mpr (by omega)⟩,
         Subtype.ext (Prod.ext rfl (by dsimp only [φ]; omega))⟩⟩
    let eφ := Equiv.ofBijective φ hφ_bij
    rw [← eφ.tsum_eq, tsum_fintype, Finset.sum_mul]
    have hcoe : (∑ b : Finset.range (n + 1),
        f (eφ b).1.1 * w ^ (eφ b).1.1 * (g (eφ b).1.2 * w ^ (eφ b).1.2)) =
        ∑ m ∈ Finset.range (n + 1), f m * w ^ m * (g (n - m) * w ^ (n - m)) :=
      Finset.sum_coe_sort (Finset.range (n + 1))
        (fun m ↦ f m * w ^ m * (g (n - m) * w ^ (n - m)))
    rw [hcoe]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    calc f m * w ^ m * (g (n - m) * w ^ (n - m)) =
        f m * g (n - m) * (w ^ m * w ^ (n - m)) := by ring
      _ = f m * g (n - m) * w ^ n := by
          rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hm))]
  have hre_n : ∀ n : ℕ,
      (∑' c : {p : ℕ × ℕ // p.1 + p.2 = n}, ‖a c.1.1‖ * ‖z‖ ^ c.1.1 * (‖b c.1.2‖ * ‖z‖ ^ c.1.2)) =
        (∑ m ∈ Finset.range (n + 1), ‖a m‖ * ‖b (n - m)‖) * ‖z‖ ^ n := fun n ↦ by
    simpa [← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_tsum]
      using congrArg Complex.re (hfib (fun k ↦ (‖a k‖ : ℂ)) (fun k ↦ (‖b k‖ : ℂ)) (‖z‖ : ℂ) n)
  have he_hp : Summable (fun c ↦ a (e c).1 * z ^ (e c).1 * (b (e c).2 * z ^ (e c).2)) :=
    e.summable_iff.mpr hp
  refine ⟨(e.summable_iff.mpr hpn).sigma.congr hre_n, ?_⟩
  rw [ha'.tsum_mul_tsum hb' hp, ← e.tsum_eq (fun p ↦ a p.1 * z ^ p.1 * (b p.2 * z ^ p.2)),
    he_hp.tsum_sigma]
  exact tsum_congr (hfib a b z)

/-- Simultaneous norm-summability and generating-function identity
`F(z)^k = ∑_{n ≥ 0} G_k(n) z^n` for `‖z‖ < 1`. -/
theorem summable_and_vonMangoldtSeries_pow_eq (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(goldbachWeight k n : ℂ) * z ^ n‖) ∧
      vonMangoldtSeries z ^ k = ∑' n : ℕ, (goldbachWeight k n : ℂ) * z ^ n := by
  induction k with
  | zero =>
    have h0 : ∀ n : ℕ, n ≠ 0 → goldbachWeight 0 n = 0 := fun n hn ↦ by
      rw [goldbachWeight_zero]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hn
    exact ⟨(hasSum_single (f := fun n : ℕ ↦ ‖(goldbachWeight 0 n : ℂ) * z ^ n‖) 0
      (fun n hn ↦ by simp [h0 n hn])).summable,
      by rw [pow_zero, tsum_eq_single 0 (fun n hn ↦ by simp [h0 n hn])]; simp⟩
  | succ k ih =>
    obtain ⟨hsum_k, hpow_k⟩ := ih
    obtain ⟨hprod_sum, hprod_eq⟩ := tsum_mul_tsum_pow
      (a := fun n ↦ (goldbachWeight k n : ℂ)) (b := fun n ↦ (vonMangoldt n : ℂ)) (z := z)
      (hsum_k.congr fun n ↦ by rw [norm_mul, norm_pow])
      ((summable_norm_vonMangoldt_mul_pow hz).congr fun n ↦ by rw [norm_mul, norm_pow])
    refine ⟨hprod_sum.congr fun n ↦ ?_, by
      rw [pow_succ, hpow_k, vonMangoldtSeries_eq_tsum, hprod_eq]
      exact tsum_congr fun n ↦ by rw [goldbachWeight_succ]; push_cast; rfl⟩
    rw [goldbachWeight_succ, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (goldbachWeight_nonneg k _) ArithmeticFunction.vonMangoldt_nonneg)]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (goldbachWeight_nonneg k m),
        Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

/-- Generating series identity `F(z)^k = ∑_{n ≥ 0} G_k(n) z^n` on `‖z‖ < 1`. -/
theorem vonMangoldtSeries_pow_eq_tsum_goldbach (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    vonMangoldtSeries z ^ k = ∑' n : ℕ, (goldbachWeight k n : ℂ) * z ^ n :=
  (summable_and_vonMangoldtSeries_pow_eq k hz).2

/-- Norm-summability of `S_k(n) z^n` on `‖z‖ < 1`. -/
theorem summable_norm_goldbachAverage_mul_pow (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(goldbachAverage k n : ℂ) * z ^ n‖) := by
  set r : ℝ := (1 + ‖z‖) / 2
  have hr0 : 0 < r := by dsimp only [r]; linarith [norm_nonneg z]
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hr_div : ‖z‖ / r < 1 := (div_lt_one hr0).mpr (by dsimp only [r]; linarith)
  obtain ⟨hsum_r, _⟩ := summable_and_vonMangoldtSeries_pow_eq k
    (z := (r : ℂ)) (by simpa [Complex.norm_real, Real.norm_of_nonneg hr0.le] using hr1)
  refine ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg z) hr0.le) hr_div).mul_left
    (∑' m : ℕ, ‖(goldbachWeight k m : ℂ) * (r : ℂ) ^ m‖)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (goldbachAverage_nonneg k n), norm_pow]
  have hsum_eq : (∑ m ∈ Finset.Icc 1 n, goldbachWeight k m * r ^ m) =
      ∑ m ∈ Finset.Icc 1 n, ‖(goldbachWeight k m : ℂ) * (r : ℂ) ^ m‖ :=
    Finset.sum_congr rfl fun m _ ↦ by
      simp [Real.norm_of_nonneg (goldbachWeight_nonneg k m), Real.norm_of_nonneg hr0.le]
  have hS_le : goldbachAverage k n * r ^ n ≤
      ∑' m : ℕ, ‖(goldbachWeight k m : ℂ) * (r : ℂ) ^ m‖ := by
    rw [goldbachAverage_def, Nat.floor_natCast, Finset.sum_mul]
    exact (Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr0.le hr1.le (Finset.mem_Icc.mp hm).2)
      (goldbachWeight_nonneg k m)).trans (hsum_eq.symm ▸
      hsum_r.sum_le_tsum (Finset.Icc 1 n) (fun _ _ ↦ norm_nonneg _))
  exact (by rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hr0.ne'] :
    goldbachAverage k n * ‖z‖ ^ n = (goldbachAverage k n * r ^ n) * (‖z‖ / r) ^ n) ▸
    mul_le_mul_of_nonneg_right hS_le (pow_nonneg (div_nonneg (norm_nonneg z) hr0.le) n)

/-- Summation-by-parts identity `F(z)^k = (1 - z) ∑_{n ≥ 0} S_k(n) z^n` for `k ≥ 1`
and `‖z‖ < 1`. -/
theorem vonMangoldtSeries_pow_eq_one_sub_mul_tsum_average {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : ‖z‖ < 1) :
    vonMangoldtSeries z ^ k = (1 - z) * ∑' n : ℕ, (goldbachAverage k n : ℂ) * z ^ n := by
  rw [vonMangoldtSeries_pow_eq_tsum_goldbach k hz]
  have hsum := (summable_norm_goldbachAverage_mul_pow k hz).of_norm
  have hshift : Summable (fun n : ℕ ↦ (goldbachAverage k n : ℂ) * z ^ (n + 1)) := by
    simpa [pow_succ, mul_assoc] using hsum.mul_right z
  rw [sub_mul, one_mul, mul_comm z, ← tsum_mul_right,
    show (∑' n : ℕ, (goldbachAverage k n : ℂ) * z ^ n * z) =
      ∑' n : ℕ, (goldbachAverage k n : ℂ) * z ^ (n + 1) from tsum_congr fun n ↦ by ring,
    hsum.tsum_eq_zero_add, show (goldbachAverage k ((0 : ℕ) : ℝ) : ℂ) * z ^ 0 = 0 by simp,
    zero_add, ← ((summable_nat_add_iff 1).mpr hsum).tsum_sub hshift]
  simp_rw [show ∀ n : ℕ, (goldbachAverage k ((n + 1 : ℕ) : ℝ) : ℂ) * z ^ (n + 1) -
      (goldbachAverage k (n : ℝ) : ℂ) * z ^ (n + 1) =
    (goldbachWeight k (n + 1) : ℂ) * z ^ (n + 1) from fun n ↦ by
      rw [← sub_mul]; congr 1; exact_mod_cast goldbachAverage_natCast_sub k (Nat.succ_pos n)]
  rw [((summable_and_vonMangoldtSeries_pow_eq k hz).1.of_norm).tsum_eq_zero_add]
  simp [goldbachWeight_zero_right hk]

/-! ### Section 2: Alternating Binomial Power Sums and Expansion of `∑_{n ≥ 1} n^k z^n` -/

/-- Alternating binomial power sum `f_{k, i} = ∑_{m=0}^{k-1} (-1)^m \binom{k}{m} (k - m)^i`. -/
def altBinomPow (k i : ℕ) : ℤ :=
  ∑ m ∈ Finset.range k, (-1 : ℤ) ^ m * (k.choose m : ℤ) * ((k - m : ℕ) : ℤ) ^ i

/-- Unfolded definition of `altBinomPow`. -/
theorem altBinomPow_def (k i : ℕ) :
    altBinomPow k i =
      ∑ m ∈ Finset.range k, (-1 : ℤ) ^ m * (k.choose m : ℤ) * ((k - m : ℕ) : ℤ) ^ i := rfl

private lemma sub_mul_choose_succ (r m : ℕ) (hm : m ≤ r) :
    (r + 1 - m) * (r + 1).choose m = (r + 1) * r.choose m := by
  have h1 := Nat.choose_succ_right_eq (r + 1) m; have hsub : r + 1 - m = (r - m) + 1 := by omega
  rw [Nat.choose_succ_succ', add_mul, Nat.choose_succ_right_eq r m, hsub,
    mul_comm ((r + 1).choose m)] at h1
  have hsum : r - m + (m + 1) = r + 1 := by omega
  calc (r + 1 - m) * (r + 1).choose m = ((r - m) + 1) * (r + 1).choose m := by rw [hsub]
    _ = r.choose m * (m + 1) + r.choose m * (r - m) := h1.symm
    _ = r.choose m * (r - m + (m + 1)) := by ring
    _ = (r + 1) * r.choose m := by rw [hsum, mul_comm]

/-- Recurrence `f_{k+1, i+1} = (k + 1)(f_{k+1, i} + f_{k, i})`. -/
theorem altBinomPow_succ_succ (k i : ℕ) :
    altBinomPow (k + 1) (i + 1) = (k + 1 : ℤ) * (altBinomPow (k + 1) i + altBinomPow k i) := by
  have hsplit : altBinomPow (k + 1) i + altBinomPow k i =
      ∑ m ∈ Finset.range (k + 1), (-1 : ℤ) ^ m * (k.choose m : ℤ) * ((k + 1 - m : ℕ) : ℤ) ^ i := by
    rw [altBinomPow_def, altBinomPow_def, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
    have hrest :
        (∑ m ∈ Finset.range k,
          (-1 : ℤ) ^ (m + 1) * ((k + 1).choose (m + 1) : ℤ) * ((k + 1 - (m + 1) : ℕ) : ℤ) ^ i) +
        (∑ m ∈ Finset.range k, (-1 : ℤ) ^ m * (k.choose m : ℤ) * ((k - m : ℕ) : ℤ) ^ i) =
        ∑ m ∈ Finset.range k,
          (-1 : ℤ) ^ (m + 1) * (k.choose (m + 1) : ℤ) * ((k + 1 - (m + 1) : ℕ) : ℤ) ^ i := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [show k + 1 - (m + 1) = k - m by omega, Nat.choose_succ_succ', pow_succ]; push_cast; ring
    linarith
  rw [hsplit, altBinomPow_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hchooseZ : ((k + 1 - m : ℕ) : ℤ) * ((k + 1).choose m : ℤ) =
      ((k + 1 : ℕ) : ℤ) * (k.choose m : ℤ) := by
    exact_mod_cast sub_mul_choose_succ k m (Nat.le_of_lt_succ (Finset.mem_range.mp hm))
  rw [pow_succ', show (-1 : ℤ) ^ m * ((k + 1).choose m : ℤ) *
      (((k + 1 - m : ℕ) : ℤ) * ((k + 1 - m : ℕ) : ℤ) ^ i) =
    (-1 : ℤ) ^ m * (((k + 1 - m : ℕ) : ℤ) * ((k + 1).choose m : ℤ)) *
      ((k + 1 - m : ℕ) : ℤ) ^ i by ring, hchooseZ]
  push_cast; ring

/-- Base vanishing `f_{k, 1} = 0` for all `k ≥ 2`. -/
theorem altBinomPow_one {k : ℕ} (hk : 2 ≤ k) : altBinomPow k 1 = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  rw [altBinomPow_def, Finset.sum_congr rfl fun m hm ↦ show
      (-1 : ℤ) ^ m * ((r + 1).choose m : ℤ) * ((r + 1 - m : ℕ) : ℤ) ^ 1 =
        (r + 1 : ℤ) * ((-1 : ℤ) ^ m * (r.choose m : ℤ)) by
    have hchooseZ : ((r + 1 - m : ℕ) : ℤ) * ((r + 1).choose m : ℤ) =
        ((r + 1 : ℕ) : ℤ) * (r.choose m : ℤ) := by
      exact_mod_cast sub_mul_choose_succ r m (Nat.le_of_lt_succ (Finset.mem_range.mp hm))
    rw [pow_one, mul_assoc, mul_comm ((r + 1).choose m : ℤ), hchooseZ]; push_cast; ring,
    ← Finset.mul_sum]
  have hb := add_pow (-1 : ℤ) (1 : ℤ) r
  rw [show (-1 : ℤ) + 1 = 0 by norm_num, zero_pow (by omega)] at hb
  rw [show (∑ m ∈ Finset.range (r + 1), (-1 : ℤ) ^ m * (r.choose m : ℤ)) = 0 by
    simpa [mul_comm] using hb.symm, mul_zero]

/-- Vanishing `f_{k, i} = 0` for `1 ≤ i ≤ k - 1`. -/
theorem altBinomPow_eq_zero_of_lt {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k - 1) :
    altBinomPow k i = 0 := by
  induction i generalizing k with
  | zero => omega
  | succ i ih =>
    rcases eq_or_ne i 0 with rfl | hi0
    · exact altBinomPow_one (by omega)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [altBinomPow_succ_succ, ih (by omega) (by omega), ih (by omega) (by omega)]; ring

/-- Diagonal value `f_{k, k} = k!` for `1 ≤ k`. -/
theorem altBinomPow_diag {k : ℕ} (hk : 1 ≤ k) : altBinomPow k k = (k.factorial : ℤ) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [altBinomPow_def]
    · rw [altBinomPow_succ_succ, altBinomPow_eq_zero_of_lt (by omega) (by omega),
        ih (by omega), zero_add, Nat.factorial_succ]; push_cast; ring

/-- Rising binomial expansion `n^k = ∑_{j=0}^k \binom{n+j}{j} a_j` with `a_k = k!`. -/
theorem natPow_eq_sum_choose_add (k : ℕ) :
    ∃ a : ℕ → ℤ, a k = (k.factorial : ℤ) ∧
      ∀ n : ℕ, (∑ j ∈ Finset.range (k + 1), ((n + j).choose j : ℤ) * a j) = (n : ℤ) ^ k := by
  induction k with
  | zero => exact ⟨fun _ ↦ 1, by simp, fun n ↦ by simp⟩
  | succ k ih =>
    obtain ⟨a, hak, ha_eq⟩ := ih
    let a' : ℕ → ℤ := fun j ↦
      (if j = 0 then 0 else (j : ℤ) * a (j - 1)) - (if j ≤ k then ((j + 1 : ℕ) : ℤ) * a j else 0)
    refine ⟨a', by simp [a', hak, Nat.factorial_succ, mul_comm], fun n ↦ ?_⟩
    have hsum_split : (∑ j ∈ Finset.range (k + 2), ((n + j).choose j : ℤ) * a' j) =
        (∑ j ∈ Finset.range (k + 1), ((n + j + 1).choose (j + 1) : ℤ) * ((j + 1 : ℕ) : ℤ) * a j) -
        (∑ j ∈ Finset.range (k + 1), ((n + j).choose j : ℤ) * ((j + 1 : ℕ) : ℤ) * a j) := by
      simp only [a', mul_sub, Finset.sum_sub_distrib]; congr 1
      · rw [Finset.sum_range_succ']; simp only [↓reduceIte, mul_zero, add_zero]
        exact Finset.sum_congr rfl fun j _ ↦ by
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
            Nat.add_assoc]; ring
      · rw [Finset.sum_range_succ, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), mul_zero,
          add_zero]
        exact Finset.sum_congr rfl fun j hj ↦ by
          simp only [Nat.le_of_lt_succ (Finset.mem_range.mp hj), ↓reduceIte]; ring
    rw [hsum_split, ← Finset.sum_sub_distrib, pow_succ', ← ha_eq n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpasZ : ((n + j + 1).choose (j + 1) : ℤ) * ((j + 1 : ℕ) : ℤ) =
        ((n + j).choose j : ℤ) * ((j + 1 : ℕ) : ℤ) + (n : ℤ) * ((n + j).choose j : ℤ) := by
      exact_mod_cast show ((n + j + 1).choose (j + 1)) * (j + 1) =
          ((n + j).choose j) * (j + 1) + n * ((n + j).choose j) by
        have h2 : (n + j).choose (j + 1) * (j + 1) = (n + j).choose j * n := by
          simpa [Nat.add_sub_cancel] using Nat.choose_succ_right_eq (n + j) j
        rw [Nat.choose_succ_succ', add_mul, h2]; ring
    linear_combination a j * hpasZ

private lemma sum_range_choose_add (n j : ℕ) :
    (∑ m ∈ Finset.range (n + 1), (m + j).choose j) = (n + j + 1).choose (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show n + 1 + j = n + j + 1 by ring]
    symm; exact (Nat.choose_succ_succ' (n + j + 1) j).trans (add_comm _ _)

/-- Generating series `∑_{n ≥ 0} \binom{n+j}{j} z^n = (1 - z)^{-(j+1)}` on `‖z‖ < 1`. -/
theorem tsum_choose_add_mul_pow (j : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ((n + j).choose j : ℝ) * ‖z‖ ^ n) ∧
      (∑' n : ℕ, ((n + j).choose j : ℂ) * z ^ n) = (1 - z)⁻¹ ^ (j + 1) := by
  induction j with
  | zero =>
    exact ⟨by simpa using summable_geometric_of_lt_one (norm_nonneg z) hz,
      by simpa using tsum_geometric_of_norm_lt_one hz⟩
  | succ j ih =>
    obtain ⟨hsum_j, heq_j⟩ := ih
    obtain ⟨hprod_sum, hprod_eq⟩ := tsum_mul_tsum_pow
      (a := fun n ↦ ((n + j).choose j : ℂ)) (b := fun _ ↦ (1 : ℂ)) (z := z)
      (hsum_j.congr fun n ↦ by simp)
      ((summable_geometric_of_lt_one (norm_nonneg z) hz).congr fun n ↦ by simp)
    refine ⟨hprod_sum.congr fun n ↦ by
      simp only [Complex.norm_natCast, norm_one, mul_one, ← Nat.cast_sum, sum_range_choose_add,
        Nat.add_assoc], ?_⟩
    rw [pow_succ, ← heq_j, ← show (∑' n : ℕ, (1 : ℂ) * z ^ n) = (1 - z)⁻¹ by
      simpa using tsum_geometric_of_norm_lt_one hz, hprod_eq]
    exact tsum_congr fun n ↦ by
      simp only [mul_one, ← Nat.cast_sum, sum_range_choose_add, Nat.add_assoc]

/-- Asymptotic expansion `∑_{n ≥ 1} n^k z^n = k! / (1 - z)^{k+1} + O(|1 - z|^{-k})`
on `‖z‖ < 1` for `k ≥ 2`. -/
theorem tsum_natCast_pow_mul_pow_sub {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖z‖ < 1 →
      ‖(∑' n : ℕ, if n = 0 then 0 else ((n : ℂ) ^ k) * z ^ n) -
        (k.factorial : ℂ) / (1 - z) ^ (k + 1)‖ ≤ C / ‖1 - z‖ ^ k := by
  obtain ⟨a, hak, ha_eq⟩ := natPow_eq_sum_choose_add k
  set C : ℝ := (∑ j ∈ Finset.range k, |(a j : ℝ)| * (2 : ℝ) ^ (k - 1 - j)) + 1
  refine ⟨C, by positivity, fun z hz ↦ ?_⟩
  have h1z_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr <|
    sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at hz; exact lt_irrefl _ hz
  have h1z_lt2 : ‖1 - z‖ ≤ 2 := (norm_sub_le 1 z).trans (by rw [norm_one]; linarith)
  have hsum_j : ∀ j : ℕ,
      Summable (fun n : ℕ ↦ (((n + j).choose j : ℂ) * (a j : ℂ)) * z ^ n) := fun j ↦
    Summable.of_norm (((tsum_choose_add_mul_pow j hz).1.mul_right |(a j : ℝ)|).congr fun n ↦ by
      simp only [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_intCast]; ring)
  have htsum_eq : (∑' n : ℕ, if n = 0 then 0 else ((n : ℂ) ^ k) * z ^ n) =
      ∑ j ∈ Finset.range (k + 1), (a j : ℂ) * (1 - z)⁻¹ ^ (j + 1) := by
    rw [show (∑' n : ℕ, if n = 0 then 0 else ((n : ℂ) ^ k) * z ^ n) =
      ∑' n : ℕ, ((n : ℂ) ^ k) * z ^ n from tsum_congr fun n ↦ by
        by_cases hn : n = 0 <;> simp [hn, show k ≠ 0 by omega]]
    simp_rw [show ∀ n : ℕ, ((n : ℂ) ^ k) * z ^ n =
        ∑ j ∈ Finset.range (k + 1), (((n + j).choose j : ℂ) * (a j : ℂ)) * z ^ n from fun n ↦ by
      rw [← Finset.sum_mul]; congr 1
      simpa using (show ((∑ j ∈ Finset.range (k + 1), ((n + j).choose j : ℤ) * a j : ℤ) : ℂ) =
        (((n : ℤ) ^ k : ℤ) : ℂ) by exact_mod_cast ha_eq n).symm]
    rw [Summable.tsum_finsetSum fun j _ ↦ hsum_j j]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show (∑' n : ℕ, (((n + j).choose j : ℂ) * (a j : ℂ)) * z ^ n) =
        (a j : ℂ) * ∑' n : ℕ, ((n + j).choose j : ℂ) * z ^ n by
        rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by ring, (tsum_choose_add_mul_pow j hz).2]
  rw [htsum_eq, Finset.sum_range_succ, hak, Int.cast_natCast, inv_pow, div_eq_mul_inv,
    add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj ↦ ?_).trans
    ((Finset.sum_div (Finset.range k) (fun j ↦ |(a j : ℝ)| * (2 : ℝ) ^ (k - 1 - j))
      (‖1 - z‖ ^ k)).symm.trans_le
      (div_le_div_of_nonneg_right (by dsimp only [C]; linarith) (pow_nonneg h1z_pos.le k))))
  have hjk : j ≤ k - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hj)
  simp only [norm_mul, Complex.norm_intCast, norm_pow, norm_inv, inv_pow]
  rw [show |(a j : ℝ)| * (‖1 - z‖ ^ (j + 1))⁻¹ =
      (|(a j : ℝ)| * ‖1 - z‖ ^ (k - 1 - j)) / ‖1 - z‖ ^ k by
    rw [show ‖1 - z‖ ^ k = ‖1 - z‖ ^ (j + 1) * ‖1 - z‖ ^ (k - 1 - j) by
      rw [← pow_add]; congr 1; omega]; field_simp [h1z_pos.ne']]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1z_pos.le h1z_lt2 _) (abs_nonneg _))
    (pow_nonneg h1z_pos.le k)

/-! ### Section 3: Circle Asymptotic and Major-Arc `k`-th Root Bound -/

private lemma natPow_le_choose_mul_factorial (n M : ℕ) :
    n ^ M ≤ (n + M).choose M * M.factorial := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hch : (n + (M + 1)).choose (M + 1) * (M + 1) = (n + (M + 1)) * (n + M).choose M := by
      have h1 : (n + M + 1).choose (M + 1) = (n + M).choose (M + 1) + (n + M).choose M := by
        simpa [Nat.add_comm] using Nat.choose_succ_succ (n + M) M
      have h2 : (n + M).choose (M + 1) * (M + 1) = (n + M).choose M * n := by
        simpa [Nat.add_sub_cancel] using Nat.choose_succ_right_eq (n + M) M
      rw [← Nat.add_assoc, h1, add_mul, h2]; ring
    exact (by ring : n ^ (M + 1) = n * n ^ M).le.trans
      ((Nat.mul_le_mul (Nat.le_add_right n (M + 1)) ih).trans_eq
        (by rw [← mul_assoc, ← hch, mul_assoc, Nat.factorial_succ]))

private lemma sum_range_mul_block (f : ℕ → ℝ) (K B : ℕ) :
    (∑ n ∈ Finset.range (K * B), f n) =
      ∑ j ∈ Finset.range K, ∑ m ∈ Finset.range B, f (j * B + m) := by
  induction K with
  | zero => simp
  | succ K ih => rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]

/-- Real generating series `∑_{n ≥ 0} \binom{n+j}{j} r^n = (1 - r)^{-(j+1)}` for `0 ≤ r < 1`. -/
theorem real_tsum_choose_add_mul_pow (j : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ((n + j).choose j : ℝ) * r ^ n) ∧
      (∑' n : ℕ, ((n + j).choose j : ℝ) * r ^ n) = (1 - r)⁻¹ ^ (j + 1) := by
  obtain ⟨hsum, heq⟩ := tsum_choose_add_mul_pow j
    (z := (r : ℂ)) (by simpa [Complex.norm_real, Real.norm_of_nonneg hr0] using hr1)
  refine ⟨hsum.congr fun n ↦ by simp [Complex.norm_real, Real.norm_of_nonneg hr0], ?_⟩
  have hre := congrArg Complex.re heq
  simp_rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_tsum, Complex.ofReal_re] at hre
  exact hre.trans (by
    have : (1 - (r : ℂ))⁻¹ ^ (j + 1) = (((1 - r)⁻¹ ^ (j + 1) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re])

private lemma tsum_rpow_mul_pow_le {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun n : ℕ ↦ (n : ℝ) ^ α * r ^ n) ∧
        (∑' n : ℕ, (n : ℝ) ^ α * r ^ n) ≤ C * (1 - r) ^ (-α - 1) := by
  obtain ⟨M, hαM⟩ := exists_nat_ge α
  set q : ℝ := Real.exp (-1)
  have hq0 : 0 < q := Real.exp_pos _; have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hch_real := real_tsum_choose_add_mul_pow M hq0.le hq1
  set C₀ : ℝ := q⁻¹ * (M.factorial : ℝ) * (1 - q)⁻¹ ^ (M + 1) + 1
  have hsum_q : ∀ K : ℕ, ∑ j ∈ Finset.range K, ((j + 1 : ℕ) : ℝ) ^ α * q ^ j ≤ C₀ := fun K ↦ by
    have hterm : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) ^ α * q ^ j ≤
        (q⁻¹ * (M.factorial : ℝ)) * (((j + 1 + M).choose M : ℝ) * q ^ (j + 1)) := fun j ↦ by
      have h1 := (Real.rpow_le_rpow_of_exponent_le
        (Nat.one_le_cast.mpr (by omega : 1 ≤ j + 1)) hαM).trans_eq (Real.rpow_natCast _ M)
      have h2 : (((j + 1) ^ M : ℕ) : ℝ) ≤ (((j + 1 + M).choose M) * M.factorial : ℕ) :=
        Nat.cast_le.mpr (natPow_le_choose_mul_factorial (j + 1) M)
      push_cast at h1 h2 ⊢
      exact (by field_simp [hq0.ne']; rw [pow_succ] :
        (((j : ℝ) + 1) ^ α) * q ^ j = q⁻¹ * ((((j : ℝ) + 1) ^ α) * q ^ (j + 1))).le.trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity))
          (by positivity)).trans_eq (by ring))
    have hsub : Finset.image (· + 1) (Finset.range K) ⊆ Finset.range (K + 1) := by
      intro x hx; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
    exact ((Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (Finset.mul_sum _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_left
        ((by rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)] :
          ∑ j ∈ Finset.range K, ((j + 1 + M).choose M : ℝ) * q ^ (j + 1) =
            ∑ m ∈ Finset.image (· + 1) (Finset.range K), ((m + M).choose M : ℝ) * q ^ m) ▸
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
            (hch_real.1.sum_le_tsum _ fun _ _ ↦ by positivity)) (by positivity)).trans
        (by rw [hch_real.2]; dsimp only [C₀]; linarith))
  refine ⟨(2 : ℝ) ^ (α + 1) * C₀, by positivity, fun r hr0 hr1 ↦ ?_⟩
  have h1r_pos : 0 < 1 - r := by linarith
  set B : ℕ := ⌊(1 - r)⁻¹⌋₊ + 1
  have hB1 : 1 ≤ B := by dsimp only [B]; omega
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB1
  have hB_le : (B : ℝ) ≤ 2 * (1 - r)⁻¹ := by
    have := Nat.floor_le (by positivity : 0 ≤ (1 - r)⁻¹)
    have : (1 : ℝ) ≤ (1 - r)⁻¹ := (one_le_inv₀ h1r_pos).mpr (by linarith)
    dsimp only [B]; push_cast; linarith
  have hrB : r ^ B ≤ q := by
    have h1B : 1 ≤ (B : ℝ) * (1 - r) := (inv_mul_cancel₀ h1r_pos.ne').symm.trans_le
      (mul_le_mul_of_nonneg_right (by dsimp only [B]; push_cast; exact (Nat.lt_floor_add_one _).le)
        h1r_pos.le)
    exact (pow_le_pow_left₀ hr0 (by linarith [Real.add_one_le_exp (-(1 - r))]) B).trans
      ((by rw [← Real.exp_nat_mul]; congr 1; ring :
        (Real.exp (-(1 - r))) ^ B = Real.exp (-((B : ℝ) * (1 - r)))).le.trans
        (Real.exp_le_exp.mpr (by linarith)))
  have hB_rpow : (B : ℝ) ^ (α + 1) ≤ (2 : ℝ) ^ (α + 1) * (1 - r) ^ (-α - 1) :=
    (Real.rpow_le_rpow hB_pos.le hB_le (by positivity)).trans_eq (by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow h1r_pos.le,
        ← Real.rpow_neg h1r_pos.le]; congr 2; ring)
  have hpartial : ∀ N : ℕ, ∑ n ∈ Finset.range N, (n : ℝ) ^ α * r ^ n ≤
      ((2 : ℝ) ^ (α + 1) * C₀) * (1 - r) ^ (-α - 1) := fun N ↦ by
    have hblk : ∀ j : ℕ, ∑ m ∈ Finset.range B, ((j * B + m : ℕ) : ℝ) ^ α * r ^ (j * B + m) ≤
        (B : ℝ) ^ (α + 1) * (((j + 1 : ℕ) : ℝ) ^ α * q ^ j) := fun j ↦ by
      have hterm : ∀ m ∈ Finset.range B, ((j * B + m : ℕ) : ℝ) ^ α * r ^ (j * B + m) ≤
          ((j + 1 : ℕ) : ℝ) ^ α * (B : ℝ) ^ α * q ^ j := fun m hm ↦ by
        have hmB := Finset.mem_range.mp hm
        have hn_le : ((j * B + m : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (B : ℝ) := by
          exact_mod_cast (by nlinarith : j * B + m ≤ (j + 1) * B)
        exact mul_le_mul
          ((Real.rpow_le_rpow (by positivity) hn_le hα.le).trans_eq
            (Real.mul_rpow (by positivity) (by positivity)))
          ((pow_le_pow_of_le_one hr0 hr1.le (Nat.le_add_right (j * B) m)).trans
            ((by rw [mul_comm j B, pow_mul] : r ^ (j * B) = (r ^ B) ^ j) ▸
              pow_le_pow_left₀ (pow_nonneg hr0 B) hrB j)) (by positivity) (by positivity)
      exact (Finset.sum_le_sum hterm).trans_eq (by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.rpow_add_one hB_pos.ne']; ring)
    exact ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by nlinarith))
      fun _ _ _ ↦ by positivity).trans_eq (sum_range_mul_block _ (N + 1) B)).trans
      (((Finset.sum_le_sum fun j _ ↦ hblk j).trans_eq (Finset.mul_sum _ _ _).symm).trans
        ((mul_le_mul hB_rpow (hsum_q (N + 1)) (Finset.sum_nonneg fun _ _ ↦ by positivity)
          (by positivity)).trans_eq (by ring)))
  have hsumm := summable_of_sum_range_le (fun _ ↦ by positivity) hpartial
  exact ⟨hsumm, hsumm.tsum_le_of_sum_range_le hpartial⟩

/-- Generating series asymptotic for `S_k(n)` on `‖z‖ < 1`:
`∑_{n ≥ 1} S_k(n) z^n = (1 - z)^{-(k+1)} + O_k((1 - ‖z‖)^{δ - k - 1})`. -/
theorem tsum_goldbachAverage_sub_bound {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1)
    (hS : ∃ C > 0, ∀ X ≥ 1,
      |goldbachAverage k X - X ^ k / (k.factorial : ℝ)| ≤ C * X ^ ((k : ℝ) - δ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖z‖ < 1 →
      ‖(∑' n : ℕ, (goldbachAverage k n : ℂ) * z ^ n) - (1 - z)⁻¹ ^ (k + 1)‖ ≤
        C * (1 - ‖z‖) ^ (δ - (k : ℝ) - 1) := by
  obtain ⟨C_S, hCS, hS_bd⟩ := hS; obtain ⟨C_L, hCL, hL_bd⟩ := tsum_natCast_pow_mul_pow_sub hk
  have hα : 0 < (k : ℝ) - δ := by linarith [show (2 : ℝ) ≤ (k : ℝ) from Nat.cast_le.mpr hk]
  obtain ⟨C_R, hCR, hR_bd⟩ := tsum_rpow_mul_pow_le hα
  refine ⟨C_L / (k.factorial : ℝ) + C_S * C_R, by positivity, fun z hz ↦ ?_⟩
  have h1r_pos : 0 < 1 - ‖z‖ := by linarith
  have h1z_ge : 1 - ‖z‖ ≤ ‖1 - z‖ := by simpa [norm_one] using norm_sub_norm_le (1 : ℂ) z
  have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hsum_R := (hR_bd ‖z‖ (norm_nonneg z) hz).1
  have herr_pt : ∀ n : ℕ,
      ‖((goldbachAverage k n - (n : ℝ) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * z ^ n‖ ≤
        C_S * ((n : ℝ) ^ ((k : ℝ) - δ) * ‖z‖ ^ n) := fun n ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Real.zero_rpow hα.ne', show k ≠ 0 by omega]
    · have hSn := hS_bd (n : ℝ) (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn))
      simp only [goldbachAverage_def, Nat.floor_natCast] at hSn ⊢
      exact (mul_le_mul_of_nonneg_right hSn (pow_nonneg (norm_nonneg z) n)).trans_eq (by ring)
  have hsum_err : Summable (fun n : ℕ ↦
      ((goldbachAverage k n - (n : ℝ) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * z ^ n) :=
    .of_norm ((hsum_R.mul_left C_S).of_nonneg_of_le (fun _ ↦ norm_nonneg _) herr_pt)
  have hterm_eq : ∀ n : ℕ, (goldbachAverage k n : ℂ) * z ^ n =
      (if n = 0 then (0 : ℂ) else ((n : ℂ) ^ k) * z ^ n) / (k.factorial : ℂ) +
      ((goldbachAverage k n - (n : ℝ) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * z ^ n := fun n ↦ by
    by_cases hn : n = 0 <;> simp [hn, show k ≠ 0 by omega]; ring
  have hsum_pow : Summable (fun n : ℕ ↦
      (if n = 0 then (0 : ℂ) else ((n : ℂ) ^ k) * z ^ n) / (k.factorial : ℂ)) :=
    (((summable_norm_goldbachAverage_mul_pow k hz).of_norm).sub hsum_err).congr
      fun n ↦ by rw [hterm_eq n]; ring
  have hdecomp : (∑' n : ℕ, (goldbachAverage k n : ℂ) * z ^ n) - (1 - z)⁻¹ ^ (k + 1) =
      ((∑' n : ℕ, if n = 0 then 0 else ((n : ℂ) ^ k) * z ^ n) -
        (k.factorial : ℂ) / (1 - z) ^ (k + 1)) / (k.factorial : ℂ) +
      ∑' n : ℕ, ((goldbachAverage k n - (n : ℝ) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * z ^ n := by
    simp_rw [hterm_eq]; rw [hsum_pow.tsum_add hsum_err, sub_div, inv_pow,
      div_eq_mul_inv (k.factorial : ℂ) ((1 - z) ^ (k + 1)), mul_div_cancel_left₀ _ hfac_ne]
    simp_rw [div_eq_mul_inv _ (k.factorial : ℂ)]; rw [tsum_mul_right]; abel
  have h3 : (‖1 - z‖ ^ k)⁻¹ ≤ (1 - ‖z‖) ^ (δ - (k : ℝ) - 1) :=
    (inv_anti₀ (pow_pos h1r_pos k) (pow_le_pow_left₀ h1r_pos.le h1z_ge k)).trans
      ((by rw [Real.rpow_neg h1r_pos.le, Real.rpow_natCast] :
        ((1 - ‖z‖) ^ k)⁻¹ = (1 - ‖z‖) ^ (-(k : ℝ))).le.trans
        (Real.rpow_le_rpow_of_exponent_ge h1r_pos (by linarith [norm_nonneg z]) (by linarith)))
  have hb1 : ‖((∑' n : ℕ, if n = 0 then 0 else ((n : ℂ) ^ k) * z ^ n) -
      (k.factorial : ℂ) / (1 - z) ^ (k + 1)) / (k.factorial : ℂ)‖ ≤
        (C_L / (k.factorial : ℝ)) * (1 - ‖z‖) ^ (δ - (k : ℝ) - 1) := by
    rw [norm_div, Complex.norm_natCast]
    exact ((div_le_div_of_nonneg_right (hL_bd z hz) (Nat.cast_nonneg k.factorial)).trans_eq
      (by ring)).trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have hb2 :
      ‖∑' n : ℕ, ((goldbachAverage k n - (n : ℝ) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * z ^ n‖ ≤
        (C_S * C_R) * (1 - ‖z‖) ^ (δ - (k : ℝ) - 1) :=
    ((norm_tsum_le_tsum_norm hsum_err.norm).trans
      ((Summable.tsum_le_tsum herr_pt hsum_err.norm (hsum_R.mul_left C_S)).trans_eq
        tsum_mul_left)).trans ((mul_le_mul_of_nonneg_left
      (hR_bd ‖z‖ (norm_nonneg z) hz).2 hCS.le).trans_eq (by
      rw [show -((k : ℝ) - δ) - 1 = δ - (k : ℝ) - 1 by ring, mul_assoc]))
  rw [hdecomp]; exact (norm_add_le _ _).trans ((add_le_add hb1 hb2).trans_eq (by ring))

/-- Circle bound for `F(z)^k - (1 - z)^{-k}` on `|z| = 1 - 1/N` for `N ≥ 3`. -/
theorem vonMangoldtSeries_pow_sub_inv_pow_bound {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1)
    (hS : ∃ C > 0, ∀ X ≥ 1,
      |goldbachAverage k X - X ^ k / (k.factorial : ℝ)| ≤ C * X ^ ((k : ℝ) - δ)) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ N : ℕ, 3 ≤ N → ∀ θ : ℝ,
      let R : ℝ := 1 - 1 / (N : ℝ)
      let z : ℂ := (R : ℂ) * Complex.exp (Complex.I * θ)
      ‖vonMangoldtSeries z ^ k - (1 - z)⁻¹ ^ k‖ ≤ C₁ * ‖1 - z‖ * (N : ℝ) ^ ((k : ℝ) + 1 - δ) := by
  obtain ⟨C₁, hC₁, hbd⟩ := tsum_goldbachAverage_sub_bound hk hδ0 hδ1 hS
  refine ⟨C₁, hC₁, fun N hN θ ↦ ?_⟩
  dsimp only; set R : ℝ := 1 - 1 / (N : ℝ); set z : ℂ := (R : ℂ) * Complex.exp (Complex.I * θ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_pos : 0 < R := by
    have : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    dsimp only [R]; rw [sub_pos, div_lt_one hN_pos]; linarith
  have hz_norm : ‖z‖ = R := by
    dsimp only [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
      Complex.norm_exp_I_mul_ofReal, mul_one]
  have hz_lt1 : ‖z‖ < 1 := by
    rw [hz_norm]; dsimp only [R]; linarith [show (0 : ℝ) < 1 / (N : ℝ) by positivity]
  have h1z_ne : 1 - z ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at hz_lt1; exact lt_irrefl _ hz_lt1
  rw [vonMangoldtSeries_pow_eq_one_sub_mul_tsum_average (by omega) hz_lt1,
    show (1 - z)⁻¹ ^ k = (1 - z) * (1 - z)⁻¹ ^ (k + 1) by
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ h1z_ne, one_mul], ← mul_sub, norm_mul]
  exact (mul_le_mul_of_nonneg_left (hbd z hz_lt1) (norm_nonneg _)).trans_eq (by
    rw [show 1 - ‖z‖ = (N : ℝ)⁻¹ by rw [hz_norm]; dsimp only [R]; ring,
      Real.inv_rpow hN_pos.le, ← Real.rpow_neg (by positivity),
      show -(δ - (k : ℝ) - 1) = (k : ℝ) + 1 - δ by ring]; ring)

/-- Major arc condition `‖1 - z‖ < N^{δ / (k + 1) - 1}` on `|z| = 1 - 1/N`. -/
def isMajorArc (k N : ℕ) (δ : ℝ) (z : ℂ) : Prop :=
  ‖1 - z‖ < (N : ℝ) ^ (δ / ((k : ℝ) + 1) - 1)

/-- Unfolded definition of `isMajorArc`. -/
theorem isMajorArc_def (k N : ℕ) (δ : ℝ) (z : ℂ) :
    isMajorArc k N δ z ↔ ‖1 - z‖ < (N : ℝ) ^ (δ / ((k : ℝ) + 1) - 1) := Iff.rfl

/-- Point `R e^{iθ}` on the circle of radius `R`. -/
noncomputable def circlePt (R θ : ℝ) : ℂ := (R : ℂ) * Complex.exp (Complex.I * θ)

/-- Unfolded definition of `circlePt`. -/
theorem circlePt_def (R θ : ℝ) : circlePt R θ = (R : ℂ) * Complex.exp (Complex.I * θ) := rfl

/-- For `N ≥ 3`, the circle radius `R = 1 - 1 / N` lies strictly between `0` and `1`. -/
theorem circleRadius_pos_lt_one {N : ℕ} (hN : 3 ≤ N) :
    0 < 1 - 1 / (N : ℝ) ∧ 1 - 1 / (N : ℝ) < 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  exact ⟨by rw [sub_pos, div_lt_one hN_pos]; linarith, sub_lt_self 1 (by positivity)⟩

/-- Continuity of `θ ↦ circlePt R θ`. -/
theorem continuous_circlePt (R : ℝ) : Continuous (circlePt R) :=
  continuous_const.mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))

/-- Norm of `circlePt R θ` for `0 ≤ R`. -/
theorem norm_circlePt {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) : ‖circlePt R θ‖ = R := by
  dsimp only [circlePt]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR, Complex.norm_exp_I_mul_ofReal, mul_one]

/-- Summability of `(n + 1) * r^n` for `0 ≤ r < 1`. -/
theorem summable_nat_add_one_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * r ^ n) := by
  simpa [add_mul, one_mul, pow_one] using
    (summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hr0] : ‖r‖ < 1)).add
      (summable_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hr0]))

/-- Coefficient bound `‖c_n‖ ≤ n + 1` for `c_0 = -1` and `c_n = Λ(n) - 1` (`n ≥ 1`). -/
theorem norm_vonMangoldt_sub_one_le (n : ℕ) :
    ‖if n = 0 then (-1 : ℂ) else (vonMangoldt n : ℂ) - 1‖ ≤ (n : ℝ) + 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [hn, ↓reduceIte]
    have hvm : ‖(vonMangoldt n : ℂ)‖ ≤ (n : ℝ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_self (by positivity))
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)

/-- Continuity of `θ ↦ vonMangoldtSeries (R e^{iθ})` for `0 ≤ R < 1`. -/
theorem continuous_vonMangoldtSeries_circle {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    Continuous (fun θ : ℝ ↦ vonMangoldtSeries ((R : ℂ) * Complex.exp (Complex.I * θ))) := by
  simp_rw [vonMangoldtSeries_def]
  refine continuous_tsum (fun n ↦ ?_) (summable_natCast_mul_rpow hR0 hR1) fun n θ ↦ ?_
  · rcases eq_or_ne n 0 with rfl | hn
    · simp only [↓reduceIte]; exact continuous_const
    · simp only [hn, ↓reduceIte]; exact continuous_const.mul ((continuous_circlePt R).pow n)
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [hn, ↓reduceIte, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Real.norm_of_nonneg hR0,
        Complex.norm_exp_I_mul_ofReal, mul_one]
      exact mul_le_mul_of_nonneg_right (ArithmeticFunction.vonMangoldt_le_log.trans
        ((Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).trans
          (by linarith))) (pow_nonneg hR0 n)

/-- Power-series expansion of `F(z) - (1 - z)^{-1}` on the circle `z = R e^{iθ}` (`0 ≤ R < 1`). -/
theorem tsum_vonMangoldt_sub_one_circle {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) (θ : ℝ) :
    (∑' n : ℕ, (if n = 0 then (-1 : ℂ) else (vonMangoldt n : ℂ) - 1) * circlePt R θ ^ n) =
      vonMangoldtSeries (circlePt R θ) - (1 - circlePt R θ)⁻¹ := by
  have hnorm : ‖circlePt R θ‖ < 1 := by rw [norm_circlePt hR0]; exact hR1
  have h1' : Summable (fun n : ℕ ↦ (vonMangoldt n : ℂ) * circlePt R θ ^ n) :=
    (summable_vonMangoldtSeries hnorm).congr fun n ↦ by by_cases hn : n = 0 <;> simp [hn]
  rw [vonMangoldtSeries_eq_tsum, ← tsum_geometric_of_norm_lt_one hnorm,
    ← h1'.tsum_sub (summable_geometric_of_norm_lt_one hnorm)]
  exact tsum_congr fun n ↦ by by_cases hn : n = 0 <;> simp [hn, sub_mul]

private lemma exists_mem_Icc_pi_exp_eq (θ : ℝ) :
    ∃ θ' ∈ Set.Icc (-Real.pi) Real.pi,
      Complex.exp (Complex.I * θ') = Complex.exp (Complex.I * θ) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  set m : ℤ := ⌊(θ + Real.pi) / (2 * Real.pi)⌋
  refine ⟨θ - (m : ℝ) * (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
  · have := Int.floor_le ((θ + Real.pi) / (2 * Real.pi)); rw [le_div_iff₀ h2pi] at this; linarith
  · have := Int.lt_floor_add_one ((θ + Real.pi) / (2 * Real.pi)); rw [div_lt_iff₀ h2pi] at this
    linarith
  · rw [show Complex.I * (θ : ℂ) = Complex.I * ((θ - (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) +
      (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma norm_one_sub_circle_sq (R θ : ℝ) :
    ‖1 - (R : ℂ) * Complex.exp (Complex.I * θ)‖ ^ 2 =
      (1 - R) ^ 2 + 4 * R * Real.sin (θ / 2) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : (1 - (R : ℂ) * Complex.exp (Complex.I * θ)).re = 1 - R * Real.cos θ := by
    simp [mul_comm Complex.I (θ : ℂ)]
  have him : (1 - (R : ℂ) * Complex.exp (Complex.I * θ)).im = -(R * Real.sin θ) := by
    simp [mul_comm Complex.I (θ : ℂ)]
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (θ / 2); have h2 := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1; linarith
  rw [hre, him, ← sq, ← sq]
  calc (1 - R * Real.cos θ) ^ 2 + (-(R * Real.sin θ)) ^ 2
      = (1 - R) ^ 2 + 2 * R * (1 - Real.cos θ) + R ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2 - 1) := by
        ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq θ, hcos]; ring

/-- Lower bounds `1 / N ≤ ‖1 - z‖` and `|θ| / 4 ≤ ‖1 - z‖` for `z = (1 - 1/N) e^{iθ}`
with `θ ∈ [-π, π]` and `N ≥ 3`. -/
theorem norm_one_sub_circle_lower {N : ℕ} (hN : 3 ≤ N) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    let R : ℝ := 1 - 1 / (N : ℝ)
    let z : ℂ := (R : ℂ) * Complex.exp (Complex.I * θ)
    (1 : ℝ) / (N : ℝ) ≤ ‖1 - z‖ ∧ |θ| / 4 ≤ ‖1 - z‖ := by
  dsimp only; set R : ℝ := 1 - 1 / (N : ℝ); set z : ℂ := (R : ℂ) * Complex.exp (Complex.I * θ)
  have hR_ge : (2 : ℝ) / 3 ≤ R := by
    dsimp only [R]
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) (Nat.cast_le.mpr hN)
    linarith
  have hsq := norm_one_sub_circle_sq R θ
  refine ⟨(abs_le_of_sq_le_sq' (by
    rw [hsq, show 1 - R = 1 / (N : ℝ) by dsimp only [R]; ring]
    nlinarith [sq_nonneg (Real.sin (θ / 2))]) (norm_nonneg _)).2, ?_⟩
  have habs : |θ| / 2 ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
    ⟨by positivity, by linarith [abs_le.mpr hθ]⟩
  have hsin : |θ| / Real.pi ≤ |Real.sin (θ / 2)| := by
    have h1 := Real.mul_le_sin habs.1 habs.2
    have h2 : |Real.sin (θ / 2)| = Real.sin (|θ| / 2) := by
      rcases le_or_gt 0 θ with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg
          (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hθ.2]))]
      · rw [show θ / 2 = -(|θ| / 2) by rw [abs_of_neg h0]; ring, Real.sin_neg, abs_neg,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
            (by linarith [habs.2, Real.pi_pos]))]
    rw [h2]; linarith [show 2 / Real.pi * (|θ| / 2) = |θ| / Real.pi by ring]
  have hsin_sq : (|θ| / Real.pi) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (θ / 2))]; exact pow_le_pow_left₀ (by positivity) hsin 2
  have h1 : (|θ| / 4) ^ 2 ≤ (|θ| / Real.pi) ^ 2 := pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left (abs_nonneg θ) Real.pi_pos Real.pi_le_four) 2
  exact (abs_le_of_sq_le_sq' (by rw [hsq]; nlinarith [sq_nonneg (1 - R), sq_nonneg (|θ| / Real.pi)])
    (norm_nonneg _)).2

private lemma norm_one_sub_circle_le_of_mem_uIcc {R : ℝ} (hR : 0 ≤ R) {θ t : ℝ}
    (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) (ht : t ∈ Set.uIcc 0 θ) :
    ‖1 - (R : ℂ) * Complex.exp (Complex.I * t)‖ ≤ ‖1 - (R : ℂ) * Complex.exp (Complex.I * θ)‖ := by
  have habs_le : |t| ≤ |θ| := by
    rcases le_total 0 θ with h0 | h0
    · rw [Set.uIcc_of_le h0] at ht; rw [abs_of_nonneg ht.1, abs_of_nonneg h0]; exact ht.2
    · rw [Set.uIcc_of_ge h0] at ht; rw [abs_of_nonpos ht.2, abs_of_nonpos h0]; linarith [ht.1]
  have hsq_eq : ∀ u : ℝ, Real.sin (u / 2) ^ 2 = Real.sin (|u| / 2) ^ 2 := fun u ↦ by
    rcases le_or_gt 0 u with hu | hu <;> simp [abs_of_nonneg, abs_of_neg, neg_div, hu]
  have hsin_le : Real.sin (t / 2) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
    rw [hsq_eq t, hsq_eq θ]
    exact pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by linarith [habs_le, abs_le.mpr hθ, Real.pi_pos]))
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg t, Real.pi_pos])
        (by linarith [abs_le.mpr hθ]) (by linarith [habs_le])) 2
  exact (abs_le_of_sq_le_sq' (by rw [norm_one_sub_circle_sq, norm_one_sub_circle_sq]; nlinarith)
    (norm_nonneg _)).2

private lemma geom_sum_norm_lower {k : ℕ} (hk : 2 ≤ k) {w : ℂ}
    (hw : ‖w - 1‖ ≤ 1 / (2 * (k : ℝ) ^ 2)) :
    (k : ℝ) / 2 ≤ ‖∑ j ∈ Finset.range k, w ^ j‖ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hlog2_half : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2))⁻¹ := by
      rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr
      (by have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h1; rw [inv_inv] at this; linarith)
  have hw_pow : ∀ j ∈ Finset.range k, ‖w ^ j‖ ≤ 2 := fun j hj ↦ by
    have hw_exp : ‖w‖ ≤ Real.exp (1 / (2 * (k : ℝ) ^ 2)) :=
      (show ‖w‖ = ‖(w - 1) + 1‖ by congr 1; abel).le.trans
        ((by simpa using norm_add_le (w - 1) 1 : ‖(w - 1) + 1‖ ≤ ‖w - 1‖ + 1).trans
          (by linarith [Real.add_one_le_exp (1 / (2 * (k : ℝ) ^ 2))]))
    have harg : (j : ℝ) / (2 * (k : ℝ) ^ 2) ≤ Real.log 2 := by
      have hj_le : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hj).le
      have h1 : (j : ℝ) / (2 * (k : ℝ) ^ 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hw_exp j).trans
      ((by rw [← Real.exp_nat_mul]; congr 1; ring :
        (Real.exp (1 / (2 * (k : ℝ) ^ 2))) ^ j = Real.exp ((j : ℝ) / (2 * (k : ℝ) ^ 2))).le.trans
        ((Real.exp_le_exp.mpr harg).trans_eq (Real.exp_log (by norm_num))))
  have hw_j : ∀ j ∈ Finset.range k, ‖w ^ j - 1‖ ≤ 2 * (j : ℝ) * ‖w - 1‖ := fun j hj ↦ by
    induction j with
    | zero => simp
    | succ j ihj =>
      have hj' := Finset.mem_range.mpr (Nat.lt_of_succ_lt (Finset.mem_range.mp hj))
      have hstep : ‖(w - 1) * w ^ j + (w ^ j - 1)‖ ≤ ‖w - 1‖ * 2 + 2 * (j : ℝ) * ‖w - 1‖ :=
        (norm_add_le _ _).trans (add_le_add
          ((norm_mul (w - 1) (w ^ j)).le.trans (mul_le_mul_of_nonneg_left (hw_pow j hj')
            (norm_nonneg _)))
          (ihj hj'))
      calc ‖w ^ (j + 1) - 1‖ = ‖(w - 1) * w ^ j + (w ^ j - 1)‖ := by congr 1; rw [pow_succ']; ring
        _ ≤ 2 * ((j + 1 : ℕ) : ℝ) * ‖w - 1‖ := by push_cast; linarith [hstep]
  have hsum_diff : ‖(∑ j ∈ Finset.range k, w ^ j) - (k : ℂ)‖ ≤ 1 := by
    rw [show (k : ℂ) = ∑ _ ∈ Finset.range k, (1 : ℂ) by simp, ← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hw_j).trans ((Finset.sum_le_sum fun j hj ↦
      mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.mem_range.mp hj).le)
        (by norm_num)) hw (norm_nonneg _) (by positivity)).trans_eq (by simp; field_simp)))
  have hrev : (k : ℝ) - ‖∑ j ∈ Finset.range k, w ^ j‖ ≤ 1 := by
    rw [← Complex.norm_natCast k]
    exact (norm_sub_norm_le (k : ℂ) (∑ j ∈ Finset.range k, w ^ j)).trans
      (by rw [norm_sub_rev]; exact hsum_diff)
  linarith

/-- Major-arc `k`-th root bound: on `isMajorArc k N δ z`,
`‖F(z) - (1 - z)^{-1}‖ ≤ C₂ ‖1 - z‖^k N^{k + 1 - δ}`. -/
theorem vonMangoldtSeries_sub_inv_bound_on_majorArc {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1)
    (hS : ∃ C > 0, ∀ X ≥ 1,
      |goldbachAverage k X - X ^ k / (k.factorial : ℝ)| ≤ C * X ^ ((k : ℝ) - δ)) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ N : ℕ, 3 ≤ N → ∀ θ : ℝ,
      let R : ℝ := 1 - 1 / (N : ℝ)
      let z : ℂ := (R : ℂ) * Complex.exp (Complex.I * θ)
      isMajorArc k N δ z →
        ‖vonMangoldtSeries z - (1 - z)⁻¹‖ ≤ C₂ * ‖1 - z‖ ^ k * (N : ℝ) ^ ((k : ℝ) + 1 - δ) := by
  obtain ⟨C₁, hC₁, hF_bd⟩ := vonMangoldtSeries_pow_sub_inv_pow_bound hk hδ0 hδ1 hS
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  set B_const : ℝ := 4 * (k : ℝ) ^ 2 * C₁ + 2
  set c : ℝ := B_const ^ (-(1 : ℝ) / ((k : ℝ) + 1))
  have hc_pow : c ^ (k + 1) = B_const⁻¹ := by
    dsimp only [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (-(1 : ℝ) / ((k : ℝ) + 1)) * ((k + 1 : ℕ) : ℝ) = -1 by push_cast; field_simp,
      Real.rpow_neg (by positivity), Real.rpow_one]
  set C₂ : ℝ := max (2 * C₁ / (k : ℝ)) ((C₁ + 3) * B_const)
  refine ⟨C₂, by positivity, fun N hN θ_raw hmaj ↦ ?_⟩
  obtain ⟨θ, hθ_Icc, hexp_eq⟩ := exists_mem_Icc_pi_exp_eq θ_raw
  rw [show ((1 - 1 / (N : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * θ_raw) =
      ((1 - 1 / (N : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * θ) by rw [hexp_eq]] at hmaj ⊢
  set R : ℝ := 1 - 1 / (N : ℝ); set z : ℂ := (R : ℂ) * Complex.exp (Complex.I * θ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hR_pos, hR_lt1⟩ := circleRadius_pos_lt_one hN
  have h1z_pos : 0 < ‖1 - z‖ :=
    lt_of_lt_of_le (by positivity) (norm_one_sub_circle_lower hN hθ_Icc).1
  have h1z_ne : 1 - z ≠ 0 := norm_pos_iff.mp h1z_pos
  have hpow_exp :
      ((N : ℝ) ^ (δ / ((k : ℝ) + 1) - 1)) ^ (k + 1) * (N : ℝ) ^ ((k : ℝ) + 1 - δ) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos,
      show (δ / ((k : ℝ) + 1) - 1) * ((k + 1 : ℕ) : ℝ) + ((k : ℝ) + 1 - δ) = 0 by
        push_cast; field_simp; ring, Real.rpow_zero]
  by_cases hinner : ‖1 - z‖ < c * (N : ℝ) ^ (δ / ((k : ℝ) + 1) - 1)
  · let w : ℝ → ℂ := fun t ↦ vonMangoldtSeries (circlePt R t) * (1 - circlePt R t)
    have hw_geom : ∀ u : ℂ, u ^ k - 1 = (u - 1) * ∑ j ∈ Finset.range k, u ^ j := fun u ↦ by
      simpa [mul_comm] using (geom_sum₂_mul u 1 k).symm
    have hwk_bd : ∀ t ∈ Set.uIcc 0 θ, ‖w t ^ k - 1‖ < 1 / (4 * (k : ℝ) ^ 2) := fun t ht ↦ by
      have h1zt_le : ‖1 - circlePt R t‖ ≤ ‖1 - z‖ :=
        norm_one_sub_circle_le_of_mem_uIcc hR_pos.le hθ_Icc ht
      have ht_Icc : t ∈ Set.Icc (-Real.pi) Real.pi := by
        rcases le_total 0 θ with h0 | h0
        · rw [Set.uIcc_of_le h0] at ht; exact ⟨by linarith [ht.1, Real.pi_pos], ht.2.trans hθ_Icc.2⟩
        · rw [Set.uIcc_of_ge h0] at ht; exact ⟨hθ_Icc.1.trans ht.1, by linarith [ht.2, Real.pi_pos]⟩
      have h1zt_pos : 0 < ‖1 - circlePt R t‖ :=
        lt_of_lt_of_le (by positivity) (norm_one_sub_circle_lower hN ht_Icc).1
      have hfac : w t ^ k - 1 =
          (vonMangoldtSeries (circlePt R t) ^ k - (1 - circlePt R t)⁻¹ ^ k) *
            (1 - circlePt R t) ^ k := by
        dsimp only [w]
        rw [mul_pow, sub_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero k (norm_pos_iff.mp h1zt_pos))]
      calc ‖w t ^ k - 1‖
          = ‖vonMangoldtSeries (circlePt R t) ^ k - (1 - circlePt R t)⁻¹ ^ k‖ *
              ‖1 - circlePt R t‖ ^ k := by rw [hfac, norm_mul, norm_pow]
        _ ≤ C₁ * ‖1 - circlePt R t‖ ^ (k + 1) * (N : ℝ) ^ ((k : ℝ) + 1 - δ) :=
            (mul_le_mul_of_nonneg_right (hF_bd N hN t) (pow_nonneg h1zt_pos.le k)).trans_eq
              (by dsimp only [circlePt, R]; rw [pow_succ']; ring)
        _ ≤ C₁ * ‖1 - z‖ ^ (k + 1) * (N : ℝ) ^ ((k : ℝ) + 1 - δ) := by gcongr
        _ < C₁ * (c * (N : ℝ) ^ (δ / ((k : ℝ) + 1) - 1)) ^ (k + 1) *
              (N : ℝ) ^ ((k : ℝ) + 1 - δ) := by gcongr
        _ = C₁ * B_const⁻¹ := by
            rw [mul_pow, mul_assoc, hc_pow]; linear_combination C₁ * B_const⁻¹ * hpow_exp
        _ < 1 / (4 * (k : ℝ) ^ 2) := by
            rw [← div_eq_mul_inv, div_lt_div_iff₀ (by positivity) (by positivity)]
            dsimp only [B_const]; nlinarith
    have hw0 : ‖w 0 - 1‖ < 1 / (4 * (k : ℝ) ^ 2) := by
      have hw0k := hwk_bd 0 Set.left_mem_uIcc
      have hzt0 : circlePt R 0 = (R : ℂ) := by simp [circlePt]
      have hw0_im : (w 0).im = 0 := by dsimp only [w]; rw [hzt0]; simp [vonMangoldtSeries_ofReal_im]
      have hw0_re : 0 ≤ (w 0).re := by
        dsimp only [w]; rw [hzt0, Complex.mul_re, vonMangoldtSeries_ofReal_im]
        simp only [sub_im, one_im, ofReal_im, sub_zero, mul_zero, sub_re, one_re, ofReal_re]
        exact mul_nonneg (vonMangoldtSeries_ofReal_re_nonneg hR_pos.le)
          (by dsimp only [R]; linarith)
      have hsum_ge : 1 ≤ ∑ j ∈ Finset.range k, (w 0).re ^ j := (pow_zero (w 0).re).symm.trans_le
        (Finset.single_le_sum (fun j _ ↦ pow_nonneg hw0_re j) (Finset.mem_range.mpr (by omega)))
      have hw0_eq : w 0 = ((w 0).re : ℂ) := Complex.ext rfl hw0_im
      rw [show ‖w 0 - 1‖ = |(w 0).re - 1| by rw [hw0_eq]; norm_cast]
      rw [show ‖w 0 ^ k - 1‖ = |(w 0).re ^ k - 1| by rw [hw0_eq]; norm_cast,
        show (w 0).re ^ k - 1 = ((w 0).re - 1) * ∑ j ∈ Finset.range k, (w 0).re ^ j by
          simpa [mul_comm] using (geom_sum₂_mul (w 0).re 1 k).symm, abs_mul,
        abs_of_pos (by linarith [hsum_ge] : 0 < ∑ j ∈ Finset.range k, (w 0).re ^ j)] at hw0k
      nlinarith [abs_nonneg ((w 0).re - 1), hsum_ge]
    have hcont_w : Continuous w :=
      (continuous_vonMangoldtSeries_circle hR_pos.le hR_lt1).mul
        (continuous_const.sub (continuous_circlePt R))
    have hwθ : ‖w θ - 1‖ ≤ 1 / (2 * (k : ℝ) ^ 2) := by
      by_contra hgt; push Not at hgt
      have h42 : (1 : ℝ) / (4 * (k : ℝ) ^ 2) ≤ 1 / (2 * (k : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
      obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_uIcc (a := 0) (b := θ)
        (f := fun t ↦ ‖w t - 1‖) ((hcont_w.sub continuous_const).norm.continuousOn)
        (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hgt.le⟩))
      dsimp only at ht₀_eq
      have hbd₀ := hwk_bd t₀ ht₀_mem; rw [hw_geom, norm_mul, ht₀_eq] at hbd₀
      have h1 : 1 / (4 * (k : ℝ) ^ 2) ≤ (1 / (2 * (k : ℝ) ^ 2)) * ((k : ℝ) / 2) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have h2 := mul_le_mul_of_nonneg_left (geom_sum_norm_lower hk ht₀_eq.le)
        (by positivity : (0 : ℝ) ≤ 1 / (2 * (k : ℝ) ^ 2))
      linarith
    have hwkθ_le : ‖w θ ^ k - 1‖ ≤ C₁ * ‖1 - z‖ ^ (k + 1) * (N : ℝ) ^ ((k : ℝ) + 1 - δ) := by
      have hfac : w θ ^ k - 1 = (vonMangoldtSeries z ^ k - (1 - z)⁻¹ ^ k) * (1 - z) ^ k := by
        dsimp only [w, circlePt, z]
        rw [mul_pow, sub_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero k h1z_ne)]
      rw [hfac, norm_mul, norm_pow]
      exact (mul_le_mul_of_nonneg_right (hF_bd N hN θ) (pow_nonneg h1z_pos.le k)).trans_eq
        (by rw [pow_succ']; ring)
    have hwθ_le :
        ‖w θ - 1‖ ≤ (2 * C₁ / (k : ℝ)) * ‖1 - z‖ ^ (k + 1) * (N : ℝ) ^ ((k : ℝ) + 1 - δ) := by
      rw [hw_geom, norm_mul] at hwkθ_le
      have h1 := (mul_le_mul_of_nonneg_left (geom_sum_norm_lower hk hwθ)
        (norm_nonneg (w θ - 1))).trans hwkθ_le
      exact (by field_simp :
          ‖w θ - 1‖ = (‖w θ - 1‖ * ((k : ℝ) / 2)) * (2 / (k : ℝ))).le.trans
        ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by ring))
    have hdiff_z : vonMangoldtSeries z - (1 - z)⁻¹ = (w θ - 1) * (1 - z)⁻¹ := by
      dsimp only [w, circlePt, z]; rw [sub_mul, mul_assoc, mul_inv_cancel₀ h1z_ne, mul_one, one_mul]
    rw [hdiff_z, norm_mul, norm_inv]
    exact ((mul_le_mul_of_nonneg_right hwθ_le (by positivity)).trans_eq
      (by rw [pow_succ]; field_simp [h1z_pos.ne'])).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (by positivity))
  · push Not at hinner
    have hmaj' : ‖1 - z‖ ≤ (N : ℝ) ^ (δ / ((k : ℝ) + 1) - 1) := hmaj.le
    have hprod1 : ‖1 - z‖ ^ (k + 1) * (N : ℝ) ^ ((k : ℝ) + 1 - δ) ≤ 1 :=
      (by gcongr : ‖1 - z‖ ^ (k + 1) * (N : ℝ) ^ ((k : ℝ) + 1 - δ) ≤
        ((N : ℝ) ^ (δ / ((k : ℝ) + 1) - 1)) ^ (k + 1) *
          (N : ℝ) ^ ((k : ℝ) + 1 - δ)).trans_eq hpow_exp
    have hFk_le : ‖vonMangoldtSeries z‖ ^ k ≤ (1 + C₁) * ‖1 - z‖⁻¹ ^ k := by
      have h1 : ‖vonMangoldtSeries z ^ k‖ ≤
          ‖(1 - z)⁻¹ ^ k‖ + ‖vonMangoldtSeries z ^ k - (1 - z)⁻¹ ^ k‖ := by
        simpa using norm_add_le ((1 - z)⁻¹ ^ k) (vonMangoldtSeries z ^ k - (1 - z)⁻¹ ^ k)
      rw [norm_pow, norm_pow, norm_inv] at h1
      have h2 : C₁ * ‖1 - z‖ * (N : ℝ) ^ ((k : ℝ) + 1 - δ) ≤ C₁ * ‖1 - z‖⁻¹ ^ k := by
        rw [inv_pow]
        exact (by rw [pow_succ]; field_simp [h1z_pos.ne'] :
          C₁ * ‖1 - z‖ * (N : ℝ) ^ ((k : ℝ) + 1 - δ) =
            C₁ * (‖1 - z‖ ^ (k + 1) * (N : ℝ) ^ ((k : ℝ) + 1 - δ)) * (‖1 - z‖ ^ k)⁻¹).le.trans
          ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod1 hC₁.le)
            (by positivity)).trans_eq (by ring))
      linarith [hF_bd N hN θ]
    have hF_le : ‖vonMangoldtSeries z‖ ≤ (C₁ + 2) * ‖1 - z‖⁻¹ := by
      have hpow_ge : 1 + C₁ ≤ (C₁ + 2) ^ k := by
        have h1 : (C₁ + 2) ^ 2 ≤ (C₁ + 2) ^ k := pow_le_pow_right₀ (by linarith) hk; nlinarith
      exact le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (by positivity)
        (by rw [mul_pow]; exact hFk_le.trans (mul_le_mul_of_nonneg_right hpow_ge (by positivity)))
    have hscale : 1 ≤ B_const * ‖1 - z‖ ^ (k + 1) * (N : ℝ) ^ ((k : ℝ) + 1 - δ) := by
      have h1 : B_const⁻¹ ≤ ‖1 - z‖ ^ (k + 1) * (N : ℝ) ^ ((k : ℝ) + 1 - δ) :=
        (by rw [mul_pow, mul_assoc, hc_pow, hpow_exp, mul_one] :
          B_const⁻¹ = (c * (N : ℝ) ^ (δ / ((k : ℝ) + 1) - 1)) ^ (k + 1) *
            (N : ℝ) ^ ((k : ℝ) + 1 - δ)).le.trans (by gcongr)
      exact (mul_inv_cancel₀ (by positivity)).symm.trans_le
        ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring))
    exact ((norm_sub_le _ _).trans (by rw [norm_inv]; linarith)).trans
      (((mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ (C₁ + 3) * ‖1 - z‖⁻¹)).trans_eq
        (by rw [pow_succ]; field_simp [h1z_pos.ne'])).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
          (by positivity)))

end Papers.arxiv_2409_13368
