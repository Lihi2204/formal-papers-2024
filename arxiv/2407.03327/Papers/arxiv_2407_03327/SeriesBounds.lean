module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. V. Semenova, S. G. Solodky, "An optimal
   method for high order mixed derivatives of bivariate functions", arXiv:2407.03327,
   https://arxiv.org/abs/2407.03327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2407_03327/README.md.
-/

public import Papers.arxiv_2407_03327.LegendreDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Discrete `rpow` Series, Harmonic/Log Bounds, and Hyperbolic-Cross Cardinality

Proves, in Lean with standard axioms, the discrete power-series tail bounds, harmonic/logarithmic
sum inequalities, and two-sided hyperbolic-cross cardinality estimates used in the $L_2(Q)$ and
$C(Q)$ error bounds and minimal-radius optimality theorems.

## Main declarations

* `Papers.arxiv_2407_03327.summable_nat_rpow_neg`,
  `Papers.arxiv_2407_03327.summable_add_half_rpow_neg`,
  `Papers.arxiv_2407_03327.tsum_rpow_neg_of_le`,
  `Papers.arxiv_2407_03327.tsum_rpow_neg_of_add_le`,
  `Papers.arxiv_2407_03327.tsum_add_half_rpow_neg_of_le`,
  `Papers.arxiv_2407_03327.tsum_add_half_rpow_neg_le`.
* `Papers.arxiv_2407_03327.sum_Icc_inv_le_one_add_log`,
  `Papers.arxiv_2407_03327.sum_Icc_inv_le_three_mul_log`,
  `Papers.arxiv_2407_03327.sum_range_inv_add_half_le_log`,
  `Papers.arxiv_2407_03327.sum_hc_weights_le_sq_mul_log`.
* `Papers.arxiv_2407_03327.hyperbolicCrossFinset`,
  `Papers.arxiv_2407_03327.card_hyperbolicCrossFinset_le`,
  `Papers.arxiv_2407_03327.card_hyperbolicCrossFinset_ge`.

## Source correspondence

* `Cmam_Ver4_ForArxiv.tex` (`arXiv:2407.03327v1`), Section 2,
  eq. (2.1), p. 4 ($\mathrm{card}(\Gamma_n) \asymp n \ln n$), and the series/harmonic sum bounds in
  Lemmas 2.1–2.2 and 3.1–3.2.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_03327

private lemma rpow_le_rpow_of_le_of_nonpos {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hz : z ≤ 0) :
    y ^ z ≤ x ^ z :=
  Real.antitoneOn_rpow_Ioi_of_exponent_nonpos hz hx (hx.trans_le hxy) hxy

/-- Summability of $(k : \mathbb{R})^{-\alpha}$ for $\alpha > 1$. -/
theorem summable_nat_rpow_neg {α : ℝ} (hα : 1 < α) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ (-α)) := by
  rw [Real.summable_nat_rpow]; linarith

/-- Summability of $((m : \mathbb{R}) + 1 / 2)^{-\alpha}$ for $\alpha > 1$. -/
theorem summable_add_half_rpow_neg {α : ℝ} (hα : 1 < α) :
    Summable (fun m : ℕ ↦ ((m : ℝ) + 1 / 2) ^ (-α)) := by
  have htail : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (-α)) :=
    (summable_nat_add_iff 1).mpr (summable_nat_rpow_neg hα)
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) htail
  push_cast; exact rpow_le_rpow_of_le_of_nonpos (by positivity) (by linarith) (by linarith)

private theorem rpow_succ_neg_le_sub_div {α : ℝ} (hα : 1 < α) {k : ℕ} (hk : 1 ≤ k) :
    ((k + 1 : ℕ) : ℝ) ^ (-α) ≤
      ((k : ℝ) ^ (1 - α) - ((k + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1) := by
  let f : ℝ → ℝ := fun x ↦ -x ^ (1 - α) / (α - 1)
  let f' : ℝ → ℝ := fun x ↦ x ^ (-α)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hderiv : ∀ x ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ), HasDerivAt f (f' x) x := by
    intro x hx; have hx_pos : 0 < x := hk_pos.trans_le hx.1
    have hd := ((Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hx_pos.ne')).neg).div_const (α - 1)
    refine hd.congr_deriv ?_; dsimp [f']
    have hsub : 1 - α - 1 = -α := by ring
    have hne : α - 1 ≠ 0 := by linarith
    rw [hsub]; field_simp [hne]; ring
  have hlt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hderiv x ⟨hx.1.le, hx.2.le⟩)
  rw [show ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 by push_cast; ring, div_one] at hslope
  have hanti : ((k + 1 : ℕ) : ℝ) ^ (-α) ≤ f' c :=
    rpow_le_rpow_of_le_of_nonpos (hk_pos.trans hc.1) hc.2.le (by linarith)
  have hf_diff : f ((k + 1 : ℕ) : ℝ) - f (k : ℝ) =
      ((k : ℝ) ^ (1 - α) - ((k + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1) := by dsimp [f]; ring
  linarith

/-- Sharp tail bound for $\sum_{k \ge M} k^{-\alpha}$ when $\alpha > 1$ and $M \ge 1$:
$\sum_{k \ge M} k^{-\alpha} \le \frac{\alpha}{\alpha - 1}\, M^{1 - \alpha}$. -/
theorem tsum_rpow_neg_of_le {α : ℝ} (hα : 1 < α) {M : ℕ} (hM : 1 ≤ M) :
    (∑' k : ℕ, if M ≤ k then (k : ℝ) ^ (-α) else 0) ≤
      (α / (α - 1)) * (M : ℝ) ^ (1 - α) := by
  refine Real.tsum_le_of_sum_range_le (fun k ↦ by split_ifs <;> positivity) fun N ↦ ?_
  rcases le_or_gt N M with hNM | hMN
  · rw [Finset.sum_eq_zero fun k hk ↦ ite_eq_right (by have := Finset.mem_range.mp hk; omega)]
    exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (by positivity)
  · obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_lt hMN
    have hsplit : ∀ J : ℕ, ∑ k ∈ Finset.range (M + J + 1), (if M ≤ k then (k : ℝ) ^ (-α) else 0) =
        (M : ℝ) ^ (-α) + ∑ j ∈ Finset.range J, ((M + j + 1 : ℕ) : ℝ) ^ (-α) := by
      intro J; induction J with
      | zero =>
        rw [Nat.add_zero, Finset.sum_range_succ,
          Finset.sum_eq_zero fun k hk ↦
            ite_eq_right (by have := Finset.mem_range.mp hk; omega),
          zero_add, ite_eq_left le_rfl, Finset.range_zero, Finset.sum_empty, add_zero]
      | succ J ihJ =>
        rw [show M + (J + 1) + 1 = (M + J + 1) + 1 by omega, Finset.sum_range_succ, ihJ,
          Finset.sum_range_succ, ite_eq_left (by omega), add_assoc]
    rw [hsplit K]
    have hM_term : (M : ℝ) ^ (-α) ≤ (M : ℝ) ^ (1 - α) :=
      Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hM) (by linarith)
    have htail_le : ∑ j ∈ Finset.range K, ((M + j + 1 : ℕ) : ℝ) ^ (-α) ≤
        (M : ℝ) ^ (1 - α) / (α - 1) := by
      calc
        ∑ j ∈ Finset.range K, ((M + j + 1 : ℕ) : ℝ) ^ (-α)
          ≤ ∑ j ∈ Finset.range K,
              ((((M + j : ℕ) : ℝ) ^ (1 - α) - ((M + (j + 1) : ℕ) : ℝ) ^ (1 - α)) / (α - 1)) :=
            Finset.sum_le_sum fun j _ ↦ by
              simpa [Nat.add_assoc] using rpow_succ_neg_le_sub_div hα (by omega : 1 ≤ M + j)
        _ = (((M : ℝ) ^ (1 - α) - ((M + K : ℕ) : ℝ) ^ (1 - α)) / (α - 1)) := by
            rw [← Finset.sum_div]
            have htel := Finset.sum_range_sub' (fun j : ℕ ↦ ((M + j : ℕ) : ℝ) ^ (1 - α)) K
            simp only [Nat.add_zero] at htel; rw [htel]
        _ ≤ (M : ℝ) ^ (1 - α) / (α - 1) := by
            refine div_le_div_of_nonneg_right ?_ (by linarith)
            have hnn : 0 ≤ ((M + K : ℕ) : ℝ) ^ (1 - α) := by positivity
            linarith
    have hcomb : 1 + 1 / (α - 1) = α / (α - 1) := by
      have hne : α - 1 ≠ 0 := by linarith
      field_simp [hne]; ring
    calc
      (M : ℝ) ^ (-α) + ∑ j ∈ Finset.range K, ((M + j + 1 : ℕ) : ℝ) ^ (-α)
        ≤ (M : ℝ) ^ (1 - α) + (M : ℝ) ^ (1 - α) / (α - 1) := add_le_add hM_term htail_le
      _ = (α / (α - 1)) * (M : ℝ) ^ (1 - α) := by rw [← hcomb]; ring

/-- Shifted tail bound
$\sum_{j \ge m + r} j^{-\alpha} \le \frac{\alpha}{\alpha - 1} (m + 1/2)^{1 - \alpha}$
for $\alpha > 1$, $r \ge 1$, and $m \in \mathbb{N}$. -/
theorem tsum_rpow_neg_of_add_le {α : ℝ} (hα : 1 < α) {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    (∑' j : ℕ, if m + r ≤ j then (j : ℝ) ^ (-α) else 0) ≤
      (α / (α - 1)) * ((m : ℝ) + 1 / 2) ^ (1 - α) := by
  refine (tsum_rpow_neg_of_le hα (by omega : 1 ≤ m + r)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by linarith) (by linarith))
  refine rpow_le_rpow_of_le_of_nonpos (by positivity) ?_ (by linarith)
  push_cast; have : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr; linarith

/-- Shifted $(l + 1/2)^{-\alpha}$ tail bound from $M \ge 1$:
$\sum_{l \ge M} (l + 1/2)^{-\alpha} \le \frac{\alpha}{\alpha - 1} M^{1 - \alpha}$. -/
theorem tsum_add_half_rpow_neg_of_le {α : ℝ} (hα : 1 < α) {M : ℕ} (hM : 1 ≤ M) :
    (∑' l : ℕ, if M ≤ l then ((l : ℝ) + 1 / 2) ^ (-α) else 0) ≤
      (α / (α - 1)) * (M : ℝ) ^ (1 - α) := by
  have h1 : Summable (fun l : ℕ ↦ if M ≤ l then ((l : ℝ) + 1 / 2) ^ (-α) else 0) :=
    Summable.of_nonneg_of_le (fun l ↦ by split_ifs <;> positivity)
      (fun l ↦ by split_ifs <;> [exact le_rfl; positivity]) (summable_add_half_rpow_neg hα)
  have h2 : Summable (fun l : ℕ ↦ if M ≤ l then (l : ℝ) ^ (-α) else 0) :=
    Summable.of_nonneg_of_le (fun l ↦ by split_ifs <;> positivity)
      (fun l ↦ by split_ifs <;> [exact le_rfl; positivity]) (summable_nat_rpow_neg hα)
  refine (Summable.tsum_le_tsum (fun l ↦ ?_) h1 h2).trans (tsum_rpow_neg_of_le hα hM)
  split_ifs with hMl
  · exact rpow_le_rpow_of_le_of_nonpos (Nat.cast_pos.mpr (by omega)) (by linarith) (by linarith)
  · exact le_rfl

/-- Full series bound
$\sum_{m = 0}^\infty (m + 1 / 2)^{-\alpha} \le 2^\alpha + \frac{\alpha}{\alpha - 1}$ for
$\alpha > 1$. -/
theorem tsum_add_half_rpow_neg_le {α : ℝ} (hα : 1 < α) :
    (∑' m : ℕ, ((m : ℝ) + 1 / 2) ^ (-α)) ≤ (2 : ℝ) ^ α + α / (α - 1) := by
  have hsum := summable_add_half_rpow_neg hα
  rw [hsum.tsum_eq_zero_add]
  have h0 : (((0 : ℕ) : ℝ) + 1 / 2) ^ (-α) = (2 : ℝ) ^ α := by
    rw [Nat.cast_zero, zero_add, one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
      neg_neg]
  have htail : (∑' m : ℕ, (((m + 1 : ℕ) : ℝ) + 1 / 2) ^ (-α)) =
      ∑' l : ℕ, if 1 ≤ l then ((l : ℝ) + 1 / 2) ^ (-α) else 0 := by
    have hs : Summable (fun l : ℕ ↦ if 1 ≤ l then ((l : ℝ) + 1 / 2) ^ (-α) else 0) :=
      Summable.of_nonneg_of_le (fun l ↦ by split_ifs <;> positivity)
        (fun l ↦ by split_ifs <;> [exact le_rfl; positivity]) hsum
    rw [hs.tsum_eq_zero_add]; simp
  rw [h0, htail]
  have h1 := tsum_add_half_rpow_neg_of_le hα (le_rfl : 1 ≤ 1)
  rw [Nat.cast_one, Real.one_rpow, mul_one] at h1; linarith

private theorem one_le_two_mul_log_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ 2 * Real.log (n : ℝ) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hmono : Real.log (2 : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  linarith

/-- Harmonic sum upper bound on $[a, b] \subseteq [1, n]$:
$\sum_{k = a}^b \frac{1}{k} \le 1 + \ln n$. -/
theorem sum_Icc_inv_le_one_add_log {a b n : ℕ} (ha : 1 ≤ a) (hbn : b ≤ n) :
    ∑ k ∈ Finset.Icc a b, (1 / (k : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have : b = 0 := by omega
    subst this; simp [Finset.Icc_eq_empty (by omega : ¬ a ≤ 0)]
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hmain : ∀ m : ℕ,
      ∑ k ∈ Finset.Icc 1 (m + 1), (1 / (k : ℝ)) ≤ 1 + Real.log ((m + 1 : ℕ) : ℝ) := by
    intro m; induction m with
    | zero => simp
    | succ m ihm =>
      have hexp : Finset.Icc 1 (m + 1 + 1) = insert (m + 1 + 1) (Finset.Icc 1 (m + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hexp, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hpos1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((m + 1 + 1 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
      rw [Real.log_div hpos1.ne' hpos2.ne'] at hlog
      have hsub : 1 - ((m + 1 : ℕ) : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) =
          1 / ((m + 1 + 1 : ℕ) : ℝ) := by field_simp [hpos2.ne']; push_cast; ring
      linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc ha hbn)
    fun k _ _ ↦ by positivity).trans (hmain m)

/-- Logarithmic harmonic sum bound for $n \ge 2$:
$\sum_{k = a}^b \frac{1}{k} \le 3 \ln n$ whenever $1 \le a$ and $b \le n$. -/
theorem sum_Icc_inv_le_three_mul_log {a b n : ℕ} (ha : 1 ≤ a) (hbn : b ≤ n) (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc a b, (1 / (k : ℝ)) ≤ 3 * Real.log (n : ℝ) :=
  (sum_Icc_inv_le_one_add_log ha hbn).trans (by linarith [one_le_two_mul_log_of_two_le hn])

/-- Shifted harmonic sum bound $\sum_{l = 0}^{n - 1} \frac{1}{l + 1 / 2} \le 7 \ln n$ for
$n \ge 2$. -/
theorem sum_range_inv_add_half_le_log {n : ℕ} (hn : 2 ≤ n) :
    ∑ l ∈ Finset.range n, (1 / ((l : ℝ) + 1 / 2)) ≤ 7 * Real.log (n : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  rw [Finset.sum_range_succ']
  have h0 : (1 : ℝ) / (((0 : ℕ) : ℝ) + 1 / 2) = 2 := by norm_num
  have hrest : ∑ k ∈ Finset.range m, (1 / (((k + 1 : ℕ) : ℝ) + 1 / 2)) ≤
      ∑ j ∈ Finset.Icc 1 (m + 1), (1 / (j : ℝ)) := by
    have heq : Finset.Icc 1 m = (Finset.range m).image (fun k ↦ k + 1) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun _ ↦ ⟨j - 1, by omega, by omega⟩, by rintro ⟨k, _, rfl⟩; omega⟩
    rw [show ∑ k ∈ Finset.range m, (1 / (((k + 1 : ℕ) : ℝ) + 1 / 2)) =
        ∑ j ∈ Finset.Icc 1 m, (1 / ((j : ℝ) + 1 / 2)) by
      rw [heq, Finset.sum_image (fun i _ j _ hij ↦ by omega)]]
    exact (Finset.sum_le_sum fun j hj ↦
      one_div_le_one_div_of_le (Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1) (by linarith)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc le_rfl (Nat.le_succ m)) fun j _ _ ↦ by positivity)
  linarith [sum_Icc_inv_le_one_add_log le_rfl (le_rfl : m + 1 ≤ m + 1),
    one_le_two_mul_log_of_two_le hn]

/-- Hyperbolic-cross weighted double sum bound used in the perturbation error estimates:
for $r \ge 1$ and $n \ge 2$,
$\sum_{l = 0}^{n - 1} (l + 1/2) \sum_{m : (l + r)(m + r) + 1 \le r n} (m + 1/2)
  \le \frac{7}{2} r^2 n^2 \ln n$. -/
theorem sum_hc_weights_le_sq_mul_log {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) :
    ∑ l ∈ Finset.range n,
      ((l : ℝ) + 1 / 2) *
        (∑ m ∈ (Finset.range n).filter (fun m ↦ (l + r) * (m + r) + 1 ≤ r * n),
          ((m : ℝ) + 1 / 2)) ≤
      (7 / 2 : ℝ) * (r : ℝ) ^ 2 * (n : ℝ) ^ 2 * Real.log (n : ℝ) := by
  have hinner : ∀ l ∈ Finset.range n,
      ((l : ℝ) + 1 / 2) *
        (∑ m ∈ (Finset.range n).filter (fun m ↦ (l + r) * (m + r) + 1 ≤ r * n),
          ((m : ℝ) + 1 / 2)) ≤
        ((r : ℝ) ^ 2 * (n : ℝ) ^ 2 / 2) * (1 / ((l : ℝ) + 1 / 2)) := by
    intro l _
    let K : ℕ := (r * n) / (l + r)
    have hsub : (Finset.range n).filter (fun m ↦ (l + r) * (m + r) + 1 ≤ r * n) ⊆
        Finset.range K := by
      intro m hm
      have hcond : (l + r) * (m + r) + 1 ≤ r * n := (Finset.mem_filter.mp hm).2
      refine Finset.mem_range.mpr ((Nat.lt_div_iff_mul_lt (by omega : 0 < l + r)).mpr ?_)
      have h1 : (m + 1) * (l + r) ≤ (l + r) * (m + r) := by
        rw [mul_comm]; exact Nat.mul_le_mul_left (l + r) (by omega)
      have h2 : m * (l + r) + (l + r) ≤ r * n - 1 := by
        calc m * (l + r) + (l + r) = (m + 1) * (l + r) := by ring
          _ ≤ (l + r) * (m + r) := h1
          _ ≤ r * n - 1 := Nat.le_pred_of_lt (Nat.lt_of_succ_le hcond)
      have hlt : l + r - 1 < l + r := by omega
      omega
    have hsum_le : ∑ m ∈ (Finset.range n).filter (fun m ↦ (l + r) * (m + r) + 1 ≤ r * n),
        ((m : ℝ) + 1 / 2) ≤ (K : ℝ) ^ 2 / 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ by positivity).trans_eq
        (sum_range_add_half K)
    have hK_le : (K : ℝ) ≤ ((r : ℝ) * (n : ℝ)) / ((l : ℝ) + 1 / 2) := by
      have hcast : (K : ℝ) * ((l : ℝ) + (r : ℝ)) ≤ (r : ℝ) * (n : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (r * n) (l + r)
      rw [le_div_iff₀ (by positivity)]
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
      have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      nlinarith
    have hK_sq : (K : ℝ) ^ 2 ≤ ((r : ℝ) * (n : ℝ)) ^ 2 / ((l : ℝ) + 1 / 2) ^ 2 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg K) hK_le 2).trans_eq (div_pow _ _ 2)
    have hl_pos : (0 : ℝ) < (l : ℝ) + 1 / 2 := by positivity
    calc
      ((l : ℝ) + 1 / 2) *
          (∑ m ∈ (Finset.range n).filter (fun m ↦ (l + r) * (m + r) + 1 ≤ r * n),
            ((m : ℝ) + 1 / 2))
        ≤ ((l : ℝ) + 1 / 2) * ((K : ℝ) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hsum_le hl_pos.le
      _ ≤ ((l : ℝ) + 1 / 2) * ((((r : ℝ) * (n : ℝ)) ^ 2 / ((l : ℝ) + 1 / 2) ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hK_sq zero_le_two) hl_pos.le
      _ = ((r : ℝ) ^ 2 * (n : ℝ) ^ 2 / 2) * (1 / ((l : ℝ) + 1 / 2)) := by
          field_simp [hl_pos.ne']
  refine (Finset.sum_le_sum hinner).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_range_inv_add_half_le_log hn) (by positivity)).trans_eq
    (by ring)

/-- Finite hyperbolic-cross index set
$\Gamma_n = \{ (k, j) \in [r, n)^2 \mid k \cdot j \le r n - 1 \}$. -/
def hyperbolicCrossFinset (r n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Ico r n) ×ˢ (Finset.Ico r n)).filter (fun kj ↦ kj.1 * kj.2 + 1 ≤ r * n)

/-- Definitional unfolding of `hyperbolicCrossFinset`. -/
theorem hyperbolicCrossFinset_def (r n : ℕ) :
    hyperbolicCrossFinset r n =
      ((Finset.Ico r n) ×ˢ (Finset.Ico r n)).filter (fun kj ↦ kj.1 * kj.2 + 1 ≤ r * n) := rfl

/-- Membership characterization for `hyperbolicCrossFinset`. -/
@[simp, grind =]
theorem mem_hyperbolicCrossFinset {r n : ℕ} {kj : ℕ × ℕ} :
    kj ∈ hyperbolicCrossFinset r n ↔
      r ≤ kj.1 ∧ kj.1 < n ∧ r ≤ kj.2 ∧ kj.2 < n ∧ kj.1 * kj.2 + 1 ≤ r * n := by
  simp only [hyperbolicCrossFinset_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
  tauto

/-- Equivalence between membership in `hyperbolicCrossFinset r n` and the unclipped product
inequality $r \le k$, $r \le j$, and $k j + 1 \le r n$. -/
theorem mem_hyperbolicCrossFinset_iff_le {r n : ℕ} {kj : ℕ × ℕ} :
    kj ∈ hyperbolicCrossFinset r n ↔
      r ≤ kj.1 ∧ r ≤ kj.2 ∧ kj.1 * kj.2 + 1 ≤ r * n := by
  rw [mem_hyperbolicCrossFinset]
  refine ⟨fun h ↦ ⟨h.1, h.2.2.1, h.2.2.2.2⟩, fun ⟨hk, hj, hprod⟩ ↦ ⟨hk, ?_, hj, ?_, hprod⟩⟩
  · by_contra hkn
    have hle : n ≤ kj.1 := Nat.not_lt.mp hkn
    have h1 : r * n ≤ kj.1 * kj.2 := by
      calc r * n = n * r := Nat.mul_comm r n
        _ ≤ kj.1 * kj.2 := Nat.mul_le_mul hle hj
    omega
  · by_contra hjn
    have hle : n ≤ kj.2 := Nat.not_lt.mp hjn
    have h1 : r * n ≤ kj.1 * kj.2 := Nat.mul_le_mul hk hle
    omega

/-- Upper bound on the hyperbolic-cross cardinality:
for $r \ge 1$ and $n \ge 2$, $|\Gamma_n| \le 3 r n \ln n$. -/
theorem card_hyperbolicCrossFinset_le {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) :
    ((hyperbolicCrossFinset r n).card : ℝ) ≤ 3 * (r : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by
  have hbi : hyperbolicCrossFinset r n ⊆
      (Finset.Icc 1 n).biUnion
        (fun k ↦ (Finset.Icc 1 ((r * n - 1) / k)).image (fun j ↦ (k, j))) := by
    intro ⟨k, j⟩ hkj
    rw [mem_hyperbolicCrossFinset] at hkj; dsimp only at hkj
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, rfl⟩
    refine (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr ?_
    rw [mul_comm]; omega
  have hcard_nat : (hyperbolicCrossFinset r n).card ≤
      ∑ k ∈ Finset.Icc 1 n, ((r * n - 1) / k) :=
    (Finset.card_le_card hbi).trans <| Finset.card_biUnion_le.trans <|
      Finset.sum_le_sum fun k _ ↦ Finset.card_image_le.trans (by simp [Nat.card_Icc])
  have hcast : ((hyperbolicCrossFinset r n).card : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 n, ((r : ℝ) * (n : ℝ)) * (1 / (k : ℝ)) := by
    refine (Nat.cast_le.mpr hcard_nat).trans ?_; rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
    have hmul : ((r * n - 1) / k) * k ≤ r * n :=
      (Nat.div_mul_le_self (r * n - 1) k).trans (Nat.sub_le (r * n) 1)
    rw [mul_one_div]; exact (le_div_iff₀ hk1).mpr (by exact_mod_cast hmul)
  rw [← Finset.mul_sum] at hcast
  exact hcast.trans ((mul_le_mul_of_nonneg_left
    (sum_Icc_inv_le_three_mul_log le_rfl le_rfl hn) (by positivity)).trans_eq (by ring))

/-- Lower bound on the hyperbolic-cross cardinality:
for $r \ge 1$ and $n \ge 4 r^2$, $|\Gamma_n| \ge \frac{r}{4}\, n \ln n$. -/
theorem card_hyperbolicCrossFinset_ge {r n : ℕ} (hr : 1 ≤ r) (hn : 4 * r ^ 2 ≤ n) :
    ((r : ℝ) / 4) * (n : ℝ) * Real.log (n : ℝ) ≤ ((hyperbolicCrossFinset r n).card : ℝ) := by
  have hn4 : 4 ≤ n := by nlinarith [Nat.one_le_pow 2 r hr]
  let K : Finset ℕ := Finset.Icc r (n / 2)
  let fiber : ℕ → Finset (ℕ × ℕ) :=
    fun k ↦ (Finset.Icc r ((r * n - 1) / k)).image (fun j ↦ (k, j))
  have hdisj : (K : Set ℕ).PairwiseDisjoint fiber := by
    intro k₁ _ k₂ _ hne; refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨j₂, _, heq⟩ := Finset.mem_image.mp hp₂
    exact (Prod.mk.inj heq).1.symm
  have hsub : K.biUnion fiber ⊆ hyperbolicCrossFinset r n := by
    intro p hp; obtain ⟨k, hk, hp_fib⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp_fib
    obtain ⟨hkr, _⟩ := Finset.mem_Icc.mp hk
    obtain ⟨hjr, hj_div⟩ := Finset.mem_Icc.mp hj
    rw [mem_hyperbolicCrossFinset_iff_le]; dsimp only; refine ⟨hkr, hjr, ?_⟩
    have hmul : j * k ≤ r * n - 1 := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp hj_div
    have hpos : 1 ≤ r * n := Nat.mul_pos (by omega) (by omega)
    rw [mul_comm k j]; omega
  have hcard_ge : ∑ k ∈ K, ((r * n - 1) / k + 1 - r) ≤ (hyperbolicCrossFinset r n).card := by
    refine le_trans ?_ (Finset.card_le_card hsub)
    rw [Finset.card_biUnion hdisj]
    exact Finset.sum_le_sum fun k _ ↦ by
      rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ (Prod.mk.inj h).2), Nat.card_Icc]
  have hterm_ge : ∀ k ∈ K, ((r : ℝ) * (n : ℝ)) / (2 * (k : ℝ)) ≤
      (((r * n - 1) / k + 1 - r : ℕ) : ℝ) := by
    intro k hk; obtain ⟨hkr, hk2⟩ := Finset.mem_Icc.mp hk
    have hk_pos : 0 < k := by omega
    have hdiv_gt : r * n - 1 < k * ((r * n - 1) / k + 1) :=
      Nat.lt_mul_div_succ (r * n - 1) hk_pos
    have hpos_rn : 1 ≤ r * n := Nat.mul_pos (by omega) (by omega)
    have hrn_le : r * n ≤ k * ((r * n - 1) / k + 1) := by omega
    have hr_le : r ≤ (r * n - 1) / k + 1 := by
      have hkr_le : k * r ≤ r * n - 1 := by
        have h1 : 2 * (k * r) ≤ r * n := by
          calc 2 * (k * r) = r * (2 * k) := by ring
            _ ≤ r * n := Nat.mul_le_mul_left r (by omega)
        have h2 : 1 ≤ k * r := Nat.mul_pos hk_pos (by omega)
        omega
      exact Nat.le_succ_of_le
        ((Nat.le_div_iff_mul_le hk_pos).mpr (by rw [mul_comm]; exact hkr_le))
    have hkR_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    have hdivR : ((r : ℝ) * (n : ℝ)) / (k : ℝ) ≤ (((r * n - 1) / k : ℕ) : ℝ) + 1 :=
      (div_le_iff₀ hkR_pos).mpr (by exact_mod_cast hrn_le.trans_eq (mul_comm _ _))
    have hr_half : (r : ℝ) ≤ ((r : ℝ) * (n : ℝ)) / (2 * (k : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hcast2 : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * k ≤ n by omega)
      have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      nlinarith
    have hhalf_twice : 2 * (((r : ℝ) * (n : ℝ)) / (2 * (k : ℝ))) =
        ((r : ℝ) * (n : ℝ)) / (k : ℝ) := by field_simp [hkR_pos.ne']
    rw [Nat.cast_sub hr_le, Nat.cast_add, Nat.cast_one]; linarith
  have hlog_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ ∑ k ∈ K, (1 / (k : ℝ)) := by
    have hr_le_half : r ≤ n / 2 := by
      have : 2 * r ≤ 4 * r ^ 2 := by nlinarith [Nat.one_le_pow 2 r hr]
      omega
    have htel : ∀ m : ℕ, Real.log ((r + m + 1 : ℕ) : ℝ) - Real.log (r : ℝ) ≤
        ∑ k ∈ Finset.Icc r (r + m), (1 / (k : ℝ)) := by
      intro m; induction m with
      | zero =>
        simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton]
        have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
        have h := Real.log_le_sub_one_of_pos
          (div_pos (by positivity : (0 : ℝ) < ((r + 1 : ℕ) : ℝ)) hr_pos)
        rw [Real.log_div (by positivity) hr_pos.ne'] at h
        have hsub : (((r + 1 : ℕ) : ℝ) / (r : ℝ)) - 1 = 1 / (r : ℝ) := by
          field_simp [hr_pos.ne']; push_cast; ring
        linarith
      | succ m ihm =>
        have hexp : Finset.Icc r (r + (m + 1)) = insert (r + m + 1) (Finset.Icc r (r + m)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hexp, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        have hpos1 : (0 : ℝ) < ((r + m + 1 : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ((r + (m + 1) + 1 : ℕ) : ℝ) := by positivity
        have h := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
        rw [Real.log_div hpos2.ne' hpos1.ne'] at h
        have hsub : (((r + (m + 1) + 1 : ℕ) : ℝ) / ((r + m + 1 : ℕ) : ℝ)) - 1 =
            1 / ((r + m + 1 : ℕ) : ℝ) := by field_simp [hpos1.ne']; push_cast; ring
        linarith
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hr_le_half
    have hK_eq : K = Finset.Icc r (r + m) := by dsimp [K]; rw [hm]
    rw [hK_eq]; refine le_trans ?_ (htel m)
    have hnum : (n : ℝ) / 2 ≤ ((r + m + 1 : ℕ) : ℝ) := by
      have hcast : (n : ℝ) ≤ ((2 * (r + m + 1) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      rw [Nat.cast_mul, Nat.cast_ofNat] at hcast; linarith
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have hsq : Real.sqrt (n : ℝ) ≤ ((r + m + 1 : ℕ) : ℝ) / (r : ℝ) := by
      rw [le_div_iff₀ hr_pos]
      have h4r2 : 4 * (r : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn
      have h2r : 2 * (r : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (r : ℝ))]
        exact Real.sqrt_le_sqrt (by linarith)
      have hmul : Real.sqrt (n : ℝ) * (r : ℝ) ≤ (n : ℝ) / 2 := by
        have h1 := mul_le_mul_of_nonneg_left h2r (Real.sqrt_nonneg (n : ℝ))
        rw [← mul_assoc, mul_comm (Real.sqrt (n : ℝ)) 2, mul_assoc,
          Real.mul_self_sqrt (Nat.cast_nonneg n)] at h1
        linarith
      exact hmul.trans hnum
    have hlog_sq : Real.log (Real.sqrt (n : ℝ)) ≤
        Real.log (((r + m + 1 : ℕ) : ℝ) / (r : ℝ)) :=
      Real.log_le_log (Real.sqrt_pos.mpr (by positivity)) hsq
    rw [Real.log_sqrt (Nat.cast_nonneg n), Real.log_div (by positivity) hr_pos.ne'] at hlog_sq
    linarith
  have hsum_cast : (∑ k ∈ K, (((r * n - 1) / k + 1 - r : ℕ) : ℝ)) ≤
      ((hyperbolicCrossFinset r n).card : ℝ) := by exact_mod_cast hcard_ge
  refine le_trans ?_ ((Finset.sum_le_sum hterm_ge).trans hsum_cast)
  have hpull : ∑ k ∈ K, (((r : ℝ) * (n : ℝ)) / (2 * (k : ℝ))) =
      (((r : ℝ) * (n : ℝ)) / 2) * ∑ k ∈ K, (1 / (k : ℝ)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hpull]
  calc
    ((r : ℝ) / 4) * (n : ℝ) * Real.log (n : ℝ)
      = (((r : ℝ) * (n : ℝ)) / 2) * ((1 / 2 : ℝ) * Real.log (n : ℝ)) := by ring
    _ ≤ (((r : ℝ) * (n : ℝ)) / 2) * ∑ k ∈ K, (1 / (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_ge (by positivity)

end Papers.arxiv_2407_03327
