module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ende Pan, Ce Xu, "Mneimneh-type Binomial
   Sums of Multiple Harmonic-type Sums", arXiv:2403.17952, https://arxiv.org/abs/2403.17952.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.NumberTheory.MultipleZeta.Basic
public import PaperLib.NumberTheory.MultipleZeta.EulerSum
public import PaperLib.NumberTheory.MultipleZeta.MultipleHarmonic
public import Papers.arxiv_2403_17952.BinomialSumsHigher

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Toeplitz Principle and Multiple Polylogarithm Identities (Section 3.4)

This module formalizes Section 3.4 (Lemma 3.9, equation `\label{equ-special-casep=1}`, and
Theorem 1.4) of Ende Pan and Ce Xu, *Mneimneh-type Binomial Sums of Multiple Harmonic-type Sums*
(`arXiv:2403.17952`):

- Lemma 3.9: Knopp's Toeplitz limit theorem for triangular arrays;
- Binomial Bernstein averaging: `tendsto_binomial_sum_of_tendsto`;
- Equation `\label{equ-special-casep=1}`: $p = 1$, $x = 1 - y$ specialization of Theorem 1.3;
- Theorem 1.4: exact evaluations of
  $\zeta^\star(m + 2, \{1\}_{r-1})$ ($r \ge 2$, eq. `\label{equ:Mneimneh-type-mhtss-4}`) and
  $\zeta^\star(m + 2)$ ($r = 1$, eq. `\label{equ:Mneimneh-type-mhtss-4-2}`) as differences of
  multi-variable multiple polylogarithm star functions `MultipleZeta.mvPolylogStar`, with full
  unconditional proofs of absolute convergence of the polylogarithm series.

## Main declarations

- `Papers.arxiv_2403_17952.toeplitz_tendsto_zero`
- `Papers.arxiv_2403_17952.tendsto_binomial_sum_of_tendsto`
- `Papers.arxiv_2403_17952.summable_antitone_y_diff`
- `Papers.arxiv_2403_17952.antitoneCastEquiv`
- `Papers.arxiv_2403_17952.mvHarmonicStarSum_replicate_one_eq_sum_antitone`
- `Papers.arxiv_2403_17952.binomial_sum_unsignedHarmonicStar_one_sub_eq`
- `Papers.arxiv_2403_17952.multipleZetaStar_eq_mvPolylogStar_sub`
- `Papers.arxiv_2403_17952.multipleZetaStar_singleton_eq_mvPolylogStar_sub`

## Source correspondence

- Lemma 3.9: `toeplitz_tendsto_zero`
- Equation `\label{equ-special-casep=1}`: `binomial_sum_unsignedHarmonicStar_one_sub_eq`
- Theorem 1.4 (`\label{thm:Mneimneh-type-mhtss-4}`, eqs. `\label{equ:Mneimneh-type-mhtss-4}`):
  `multipleZetaStar_eq_mvPolylogStar_sub`,
  `multipleZetaStar_singleton_eq_mvPolylogStar_sub`

## Formalization Notes

None.
-/

@[expose] public section

namespace MultipleZeta

/-- Finite multi-variable multiple harmonic star sum. -/
noncomputable def mvHarmonicStarSum (n : ℕ) (k : List ℕ) (xs : List ℂ) : ℂ :=
  if hlen : k.length = xs.length then
    ∑ u : {u : Fin k.length → Fin n // Antitone u},
      ∏ i : Fin k.length,
        xs[i.cast hlen] ^ ((u.1 i : ℕ) + 1) /
          ((((((u.1 i : ℕ) : ℝ) + 1) ^ k[i] : ℝ) : ℂ))
  else 0

/-- Antitone-tuple expansion of `mvHarmonicStarSum`. -/
theorem mvHarmonicStarSum_eq_sum_antitone {n : ℕ} {k : List ℕ} {xs : List ℂ}
    (hlen : k.length = xs.length) :
    mvHarmonicStarSum n k xs =
      ∑ u : {u : Fin k.length → Fin n // Antitone u},
        ∏ i : Fin k.length,
          xs[i.cast hlen] ^ ((u.1 i : ℕ) + 1) /
            ((((((u.1 i : ℕ) : ℝ) + 1) ^ k[i] : ℝ) : ℂ)) :=
  dite_eq_left hlen

/-- Multi-variable multiple polylogarithm star function. -/
noncomputable def mvPolylogStar (k : List ℕ) (xs : List ℂ) : ℂ :=
  Filter.limUnder Filter.atTop (fun n ↦ mvHarmonicStarSum n k xs)

/-- Definitional unfolding of `mvPolylogStar`. -/
theorem mvPolylogStar_def (k : List ℕ) (xs : List ℂ) :
    mvPolylogStar k xs =
      Filter.limUnder Filter.atTop (fun n ↦ mvHarmonicStarSum n k xs) :=
  rfl

end MultipleZeta

namespace Papers.arxiv_2403_17952

open Filter Finset
open scoped Topology

section Helpers

/-- Reindexing equivalence on antitone maps `Fin a → α` along an equality `h : a = b`. -/
def antitoneCastEquiv {a b : ℕ} {α : Type*} [Preorder α] (h : a = b) :
    {u : Fin a → α // Antitone u} ≃ {u : Fin b → α // Antitone u} :=
  ⟨fun u ↦ ⟨fun i ↦ u.1 (i.cast h.symm), fun _ _ hij ↦ u.2 hij⟩,
   fun u ↦ ⟨fun i ↦ u.1 (i.cast h), fun _ _ hij ↦ u.2 hij⟩,
   fun _ ↦ Subtype.ext (funext fun _ ↦ rfl),
   fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)⟩

/-- Definitional unfolding of `antitoneCastEquiv`. -/
theorem antitoneCastEquiv_def {a b : ℕ} {α : Type*} [Preorder α] (h : a = b) :
    antitoneCastEquiv (α := α) h =
      ⟨fun u ↦ ⟨fun i ↦ u.1 (i.cast h.symm), fun _ _ hij ↦ u.2 hij⟩,
       fun u ↦ ⟨fun i ↦ u.1 (i.cast h), fun _ _ hij ↦ u.2 hij⟩,
       fun _ ↦ Subtype.ext (funext fun _ ↦ rfl),
       fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)⟩ :=
  rfl

/-- Evaluation of `antitoneCastEquiv` at any index. -/
@[simp, grind =]
theorem antitoneCastEquiv_apply {a b : ℕ} {α : Type*} [Preorder α] (h : a = b)
    (u : {u : Fin a → α // Antitone u}) (i : Fin b) :
    (antitoneCastEquiv h u).1 i = u.1 (i.cast h.symm) :=
  rfl

/-- Evaluation of `(antitoneCastEquiv h).symm` at any index. -/
@[simp, grind =]
theorem antitoneCastEquiv_symm_apply {a b : ℕ} {α : Type*} [Preorder α] (h : a = b)
    (u : {u : Fin b → α // Antitone u}) (i : Fin a) :
    ((antitoneCastEquiv h).symm u).1 i = u.1 (i.cast h) :=
  rfl

/-- For any $n, L \in \mathbb{N}_0$ and $\mathbf{x} \in \mathbb{C}^L$ with `xs.length = L`,
the multi-variable multiple harmonic star sum
`MultipleZeta.mvHarmonicStarSum n (List.replicate L 1) xs` equals the finite sum over antitone
functions `u : Fin L → Fin n` of
$\bigl(\prod_{i=0}^{L-1} x_i^{u_i + 1}\bigr) / \prod_{i=0}^{L-1} (u_i + 1)$. -/
theorem mvHarmonicStarSum_replicate_one_eq_sum_antitone (n L : ℕ) {xs : List ℂ}
    (hxs : xs.length = L) :
    MultipleZeta.mvHarmonicStarSum n (List.replicate L 1) xs =
      ∑ u : {u : Fin L → Fin n // Antitone u},
        (∏ i : Fin L, xs[i.cast hxs.symm] ^ ((u.1 i : ℕ) + 1)) /
          ((∏ i : Fin L, (((u.1 i : ℕ) + 1 : ℝ)) : ℝ) : ℂ) := by
  have hklen : (List.replicate L 1).length = L := List.length_replicate
  have hlen : (List.replicate L 1).length = xs.length := hklen.trans hxs.symm
  rw [MultipleZeta.mvHarmonicStarSum_eq_sum_antitone hlen]
  rw [← (antitoneCastEquiv hklen).symm.sum_comp]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [← (finCongr hklen.symm).prod_comp, prod_div_distrib, Complex.ofReal_prod]
  congr 1
  refine prod_congr rfl fun i _ ↦ ?_
  have hget : (List.replicate L 1)[(finCongr hklen.symm i : Fin _)] = 1 :=
    List.getElem_replicate ..
  rw [hget, pow_one]
  simp only [antitoneCastEquiv_symm_apply, finCongr_apply, Fin.cast_cast, Fin.cast_refl, id_eq,
    Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]

end Helpers

section Toeplitz

/-- Knopp's Toeplitz limit theorem for triangular arrays: if $x_k \to 0$,
$\lim_{n \to \infty} a_{n,k} = 0$ for each fixed $k$, and $\sum_{k=0}^n |a_{n,k}| < K$ uniformly
in $n$, then $\lim_{n \to \infty} \sum_{k=0}^n a_{n,k} x_k = 0$. -/
theorem toeplitz_tendsto_zero {a : ℕ → ℕ → ℝ} {x : ℕ → ℝ}
    (hx : Tendsto x atTop (𝓝 0))
    (hcol : ∀ k : ℕ, Tendsto (fun n ↦ a n k) atTop (𝓝 0))
    (hbound : ∃ K : ℝ, ∀ n : ℕ, ∑ k ∈ range (n + 1), |a n k| < K) :
    Tendsto (fun n ↦ ∑ k ∈ range (n + 1), a n k * x k) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := hbound
  have hK_pos : 0 < K := lt_of_le_of_lt (abs_nonneg (a 0 0)) (by simpa using hK 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε / (2 * K) := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx (ε / (2 * K)) hδ
  have hhead : Tendsto (fun n ↦ ∑ k ∈ range N, a n k * x k) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ k ∈ range N, (0 : ℝ) * x k := by simp
    rw [h0]
    exact tendsto_finsetSum (range N) fun k _ ↦ (hcol k).mul_const (x k)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hhead (ε / 2) (half_pos hε)
  refine ⟨max N M, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hnM : M ≤ n := le_trans (le_max_right _ _) hn
  rw [Real.dist_eq, sub_zero]
  have hsplit : (∑ k ∈ range (n + 1), a n k * x k) =
      (∑ k ∈ range N, a n k * x k) + ∑ k ∈ Ico N (n + 1), a n k * x k := by
    have hunion : range (n + 1) = range N ∪ Ico N (n + 1) := by
      ext k; simp only [mem_range, mem_union, mem_Ico]; omega
    have hdisj : Disjoint (range N) (Ico N (n + 1)) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [mem_range, mem_Ico] at h1 h2; omega
    rw [hunion, sum_union hdisj]
  have h1 : |∑ k ∈ range N, a n k * x k| < ε / 2 := by
    simpa [Real.dist_eq] using hM n hnM
  have h2 : |∑ k ∈ Ico N (n + 1), a n k * x k| ≤ ε / 2 := by
    calc |∑ k ∈ Ico N (n + 1), a n k * x k|
        ≤ ∑ k ∈ Ico N (n + 1), |a n k * x k| := abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Ico N (n + 1), |a n k| * |x k| := sum_congr rfl fun _ _ ↦ abs_mul _ _
      _ ≤ ∑ k ∈ Ico N (n + 1), |a n k| * (ε / (2 * K)) := by
          refine sum_le_sum fun k hk ↦ ?_
          have hxk : |x k| < ε / (2 * K) := by
            simpa [Real.dist_eq] using hN k (mem_Ico.mp hk).1
          exact mul_le_mul_of_nonneg_left hxk.le (abs_nonneg _)
      _ = (∑ k ∈ Ico N (n + 1), |a n k|) * (ε / (2 * K)) := (sum_mul _ _ _).symm
      _ ≤ (∑ k ∈ range (n + 1), |a n k|) * (ε / (2 * K)) := by
          refine mul_le_mul_of_nonneg_right ?_ hδ.le
          exact sum_le_sum_of_subset_of_nonneg
            (fun k hk ↦ mem_range.mpr (mem_Ico.mp hk).2) fun _ _ _ ↦ abs_nonneg _
      _ ≤ K * (ε / (2 * K)) := mul_le_mul_of_nonneg_right (hK n).le hδ.le
      _ = ε / 2 := by field_simp [hK_pos.ne']
  rw [hsplit]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- Binomial Bernstein averaging consequence of the Toeplitz limit theorem: if $f_k \to L$ and
$y \in (0, 1)$, then $\sum_{k=0}^n (1 - y)^k y^{n - k} \binom{n}{k} f_k \to L$ as $n \to \infty$. -/
theorem tendsto_binomial_sum_of_tendsto {f : ℕ → ℝ} {L y : ℝ}
    (hf : Tendsto f atTop (𝓝 L)) (hy0 : 0 < y) (hy1 : y < 1) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ range (n + 1), (1 - y) ^ k * y ^ (n - k) * (n.choose k : ℝ) * f k)
      atTop (𝓝 L) := by
  let a : ℕ → ℕ → ℝ := fun n k ↦ (1 - y) ^ k * y ^ (n - k) * (n.choose k : ℝ)
  have hrow : ∀ n : ℕ, ∑ k ∈ range (n + 1), a n k = 1 := fun n ↦ by
    have h := add_pow (1 - y) y n
    rw [sub_add_cancel, one_pow] at h
    rw [← h]
  have ha_nonneg : ∀ n k : ℕ, 0 ≤ a n k := fun n k ↦ by
    dsimp only [a]
    have h1y : 0 ≤ 1 - y := by linarith
    positivity
  have hcol : ∀ k : ℕ, Tendsto (fun n ↦ a n k) atTop (𝓝 0) := fun k ↦ by
    have hdom : Tendsto (fun n : ℕ ↦ ((1 - y) ^ k / y ^ k) * ((n : ℝ) ^ k * y ^ n))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * y ^ n) atTop (𝓝 0) := by
        simpa only [Nat.cast_pow] using
          (summable_pow_mul_geometric_of_norm_lt_one k (r := y)
            (by rwa [Real.norm_eq_abs, abs_of_pos hy0])).tendsto_atTop_zero
      simpa using h0.const_mul ((1 - y) ^ k / y ^ k)
    refine squeeze_zero' (Eventually.of_forall fun n ↦ ha_nonneg n k) ?_ hdom
    filter_upwards [eventually_ge_atTop k] with n hn
    dsimp only [a]
    have hchoose : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by
      exact_mod_cast Nat.choose_le_pow n k
    have hy_sub : y ^ (n - k) = y ^ n / y ^ k := by
      rw [eq_div_iff (pow_ne_zero k hy0.ne'), ← pow_add, Nat.sub_add_cancel hn]
    rw [hy_sub]
    have h1y : 0 ≤ (1 - y) ^ k := pow_nonneg (by linarith) k
    have hyn : 0 ≤ y ^ n / y ^ k := by positivity
    calc (1 - y) ^ k * (y ^ n / y ^ k) * (n.choose k : ℝ)
        ≤ (1 - y) ^ k * (y ^ n / y ^ k) * (n : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left hchoose (mul_nonneg h1y hyn)
      _ = (1 - y) ^ k / y ^ k * ((n : ℝ) ^ k * y ^ n) := by ring
  have hbound : ∃ K : ℝ, ∀ n : ℕ, ∑ k ∈ range (n + 1), |a n k| < K := by
    refine ⟨2, fun n ↦ ?_⟩
    have hsum : ∑ k ∈ range (n + 1), |a n k| = 1 := by
      rw [sum_congr rfl fun k _ ↦ abs_of_nonneg (ha_nonneg n k), hrow n]
    linarith
  have hx : Tendsto (fun k ↦ L - f k) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := L)).sub hf
  have hdiff := toeplitz_tendsto_zero hx hcol hbound
  have heq : (fun n : ℕ ↦ ∑ k ∈ range (n + 1), a n k * (L - f k)) =
      fun n : ℕ ↦ L - ∑ k ∈ range (n + 1), a n k * f k := by
    ext n
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hrow n, one_mul]
  rw [heq] at hdiff
  simpa using (tendsto_const_nhds (x := L)).sub hdiff

end Toeplitz

section Summability

/-- Absolute convergence of the multi-variable polylogarithm series
$\sum_{n_1 \ge \cdots \ge n_{m+2+s} \ge 1} \frac{y^{n_1 - n_{m+2}}}{n_1 \cdots n_{m+2+s}}$
for all $m, s \in \mathbb{N}_0$ and $y \in (0, 1)$. -/
theorem summable_antitone_y_diff (m s : ℕ) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    Summable (fun v : {v : Fin (m + 2 + s) → ℕ // Antitone v} ↦
      y ^ (v.1 ⟨0, by omega⟩ - v.1 ⟨m + 1, by omega⟩) /
        ∏ i : Fin (m + 2 + s), (((v.1 i : ℕ) + 1 : ℝ))) := by
  let A_idx := Σ d : ℕ, Fin m → Fin (d + 1)
  let B_idx := {t : Fin (s + 1) → ℕ // Antitone t}
  let fA : A_idx → ℝ := fun q ↦ y ^ q.1
  let fB : B_idx → ℝ := fun t ↦
    1 / ((((t.1 0 : ℕ) + 1 : ℝ) ^ (m + 2)) *
      ∏ j : Fin s, (((t.1 j.succ : ℕ) + 1 : ℝ)))
  have hA : Summable fA := by
    rw [summable_sigma_of_nonneg fun q ↦ pow_nonneg hy0.le q.1]
    refine ⟨fun _ ↦ Summable.of_finite, ?_⟩
    have hfiber : ∀ d : ℕ, (∑' _ : Fin m → Fin (d + 1), y ^ d) =
        ((d + 1 : ℕ) : ℝ) ^ m * y ^ d := fun d ↦ by
      rw [tsum_fintype, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]
    dsimp only [fA]
    simp_rw [hfiber]
    have hpow : Summable (fun n : ℕ ↦ (n : ℝ) ^ m * y ^ n) := by
      simpa only [Nat.cast_pow] using
        summable_pow_mul_geometric_of_norm_lt_one m (r := y)
          (by rwa [Real.norm_eq_abs, abs_of_pos hy0])
    have hshift := (hpow.comp_injective Nat.succ_injective).mul_right (y⁻¹)
    refine hshift.congr fun d ↦ ?_
    simp only [Function.comp_apply, Nat.succ_eq_add_one, pow_succ]
    field_simp [hy0.ne']
  have hB : Summable fB := by
    let ws : List ℕ := (m + 2) :: List.replicate s 1
    have hws_pos : ∀ c ∈ ws, 1 ≤ c := by
      intro c hc; simp only [ws, List.mem_cons, List.mem_replicate] at hc
      rcases hc with rfl | ⟨_, rfl⟩ <;> omega
    have hws_head : ∀ hne : ws ≠ [], 2 ≤ ws.head hne := fun _ ↦ by simp [ws]
    have hmzs := MultipleZeta.summable_multipleZetaStar hws_pos hws_head
    have hlen : ws.length = s + 1 := by simp [ws]
    let e := antitoneCastEquiv (α := ℕ) hlen.symm
    refine (e.summable_iff.mpr hmzs).congr fun t ↦ ?_
    dsimp only [Function.comp_apply, fB]
    rw [← (finCongr hlen.symm).prod_comp, Fin.prod_univ_succ, prod_div_distrib, prod_const_one]
    have hget0 : ws[(finCongr hlen.symm 0 : Fin _)] = m + 2 := rfl
    have hget_succ : ∀ j : Fin s, ws[(finCongr hlen.symm j.succ : Fin _)] = 1 := fun j ↦ by
      have h : ws[j.1 + 1]'(by simp [ws]) = 1 := by simp [ws]
      simpa using h
    rw [hget0]
    have htail : (∏ j : Fin s, (((e t).1 (finCongr hlen.symm j.succ) : ℕ) + 1 : ℝ) ^
          ws[(finCongr hlen.symm j.succ : Fin _)]) =
        ∏ j : Fin s, (((t.1 j.succ : ℕ) + 1 : ℝ)) :=
      prod_congr rfl fun j _ ↦ by
        rw [hget_succ j, pow_one]
        simp only [e, antitoneCastEquiv_apply, finCongr_apply, Fin.cast_cast, Fin.cast_refl, id_eq]
    rw [htail]
    have h0 : (e t).1 (finCongr hlen.symm 0) = t.1 0 := rfl
    rw [h0, one_div_mul_one_div]
  have hprod_sum : Summable (fun p : A_idx × B_idx ↦ fA p.1 * fB p.2) :=
    hA.mul_of_nonneg hB (fun q ↦ pow_nonneg hy0.le q.1) fun t ↦ by
      dsimp only [fB]; positivity
  let Φ : {v : Fin (m + 2 + s) → ℕ // Antitone v} → A_idx × B_idx := fun v ↦
    (⟨v.1 ⟨0, by omega⟩ - v.1 ⟨m + 1, by omega⟩,
      fun i ↦ ⟨v.1 ⟨i.1 + 1, by omega⟩ - v.1 ⟨m + 1, by omega⟩, by
        have h1 : v.1 ⟨i.1 + 1, by omega⟩ ≤ v.1 ⟨0, by omega⟩ :=
          v.2 (Fin.mk_le_mk.mpr (Nat.zero_le _))
        have h2 : v.1 ⟨m + 1, by omega⟩ ≤ v.1 ⟨i.1 + 1, by omega⟩ :=
          v.2 (Fin.mk_le_mk.mpr (by omega))
        omega⟩⟩,
     ⟨fun j ↦ v.1 ⟨m + 1 + j.1, by omega⟩,
      fun _ _ hij ↦ v.2 (Fin.mk_le_mk.mpr (by omega))⟩)
  have hΦ_inj : Function.Injective Φ := fun v₁ v₂ h ↦ by
    have hA_eq := congrArg Prod.fst h
    have hB_eq := congrArg Prod.snd h
    have htail : ∀ j : Fin (s + 1), v₁.1 ⟨m + 1 + j.1, by omega⟩ = v₂.1 ⟨m + 1 + j.1, by omega⟩ :=
      fun j ↦ congrFun (congrArg Subtype.val hB_eq) j
    have hm1 : v₁.1 ⟨m + 1, by omega⟩ = v₂.1 ⟨m + 1, by omega⟩ := by
      simpa using htail 0
    have hd_eq : v₁.1 ⟨0, by omega⟩ - v₁.1 ⟨m + 1, by omega⟩ =
        v₂.1 ⟨0, by omega⟩ - v₂.1 ⟨m + 1, by omega⟩ := congrArg Sigma.fst hA_eq
    have hmid_val : ∀ i : Fin m,
        v₁.1 ⟨i.1 + 1, by omega⟩ - v₁.1 ⟨m + 1, by omega⟩ =
        v₂.1 ⟨i.1 + 1, by omega⟩ - v₂.1 ⟨m + 1, by omega⟩ := fun i ↦ by
      have hheq : HEq
          (fun i : Fin m ↦ (⟨v₁.1 ⟨i.1 + 1, by omega⟩ - v₁.1 ⟨m + 1, by omega⟩, _⟩ :
            Fin (v₁.1 ⟨0, by omega⟩ - v₁.1 ⟨m + 1, by omega⟩ + 1)))
          (fun i : Fin m ↦ (⟨v₂.1 ⟨i.1 + 1, by omega⟩ - v₂.1 ⟨m + 1, by omega⟩, _⟩ :
            Fin (v₂.1 ⟨0, by omega⟩ - v₂.1 ⟨m + 1, by omega⟩ + 1))) :=
        (Sigma.mk.inj_iff.mp hA_eq).2
      have hval : ∀ (a b : ℕ) (hab : a = b) (g₁ : Fin m → Fin (a + 1)) (g₂ : Fin m → Fin (b + 1)),
          HEq g₁ g₂ → (g₁ i : ℕ) = (g₂ i : ℕ) := by
        rintro _ _ rfl _ _ hh; cases eq_of_heq hh; rfl
      exact hval _ _ hd_eq _ _ hheq
    refine Subtype.ext (funext fun k ↦ ?_)
    have hklt := k.2
    by_cases hk0 : k.1 = 0
    · have hk : k = ⟨0, by omega⟩ := Fin.ext hk0
      have hle1 : v₁.1 ⟨m + 1, by omega⟩ ≤ v₁.1 ⟨0, by omega⟩ := v₁.2 (Fin.mk_le_mk.mpr (by omega))
      have hle2 : v₂.1 ⟨m + 1, by omega⟩ ≤ v₂.1 ⟨0, by omega⟩ := v₂.2 (Fin.mk_le_mk.mpr (by omega))
      rw [hk]; omega
    · by_cases hkm : k.1 ≤ m
      · have hk : k = ⟨(k.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hle1 : v₁.1 ⟨m + 1, by omega⟩ ≤ v₁.1 ⟨(k.1 - 1) + 1, by omega⟩ :=
          v₁.2 (Fin.mk_le_mk.mpr (by omega))
        have hle2 : v₂.1 ⟨m + 1, by omega⟩ ≤ v₂.1 ⟨(k.1 - 1) + 1, by omega⟩ :=
          v₂.2 (Fin.mk_le_mk.mpr (by omega))
        have hm : v₁.1 ⟨(k.1 - 1) + 1, by omega⟩ - v₁.1 ⟨m + 1, by omega⟩ =
            v₂.1 ⟨(k.1 - 1) + 1, by omega⟩ - v₂.1 ⟨m + 1, by omega⟩ :=
          hmid_val ⟨k.1 - 1, by omega⟩
        rw [hk]; omega
      · have hk : k = ⟨m + 1 + (k.1 - (m + 1)), by omega⟩ := Fin.ext (by dsimp; omega)
        have htj : v₁.1 ⟨m + 1 + (k.1 - (m + 1)), by omega⟩ =
            v₂.1 ⟨m + 1 + (k.1 - (m + 1)), by omega⟩ :=
          htail ⟨k.1 - (m + 1), by omega⟩
        rw [hk]; exact htj
  refine Summable.of_nonneg_of_le (fun v ↦ by positivity) (fun v ↦ ?_)
    (hprod_sum.comp_injective hΦ_inj)
  dsimp only [Function.comp_apply, Φ, fA, fB]
  rw [mul_one_div]
  refine div_le_div_of_nonneg_left (pow_nonneg hy0.le _) (by positivity) ?_
  conv_rhs => rw [Fin.prod_univ_add]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · have h0eq : (⟨m + 1 + (0 : Fin (s + 1)).1, by omega⟩ : Fin (m + 2 + s)) =
        ⟨m + 1, by omega⟩ := Fin.ext (by simp)
    have hconst : (((v.1 ⟨m + 1, by omega⟩ : ℕ) + 1 : ℝ) ^ (m + 2)) =
        ∏ _ : Fin (m + 2), (((v.1 ⟨m + 1, by omega⟩ : ℕ) + 1 : ℝ)) := by
      rw [prod_const, card_univ, Fintype.card_fin]
    rw [h0eq, hconst]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
    have hle : v.1 ⟨m + 1, by omega⟩ ≤ v.1 (Fin.castAdd s i) :=
      v.2 (Fin.mk_le_mk.mpr (by have := i.2; omega))
    exact_mod_cast Nat.add_le_add_right hle 1
  · refine le_of_eq (prod_congr rfl fun j _ ↦ ?_)
    have hidx : (⟨m + 1 + j.succ.1, by omega⟩ : Fin (m + 2 + s)) = Fin.natAdd (m + 2) j :=
      Fin.ext (by simp; omega)
    rw [hidx]

end Summability

section Theorem14

/-- Weighted binomial sum identity for $\zeta_k^\star(m + 2, \{1\}_{r-1})$ at $x = 1 - y$:
for all $y \in \mathbb{R}$, $n, m \in \mathbb{N}_0$, and $1 \le r$,
$\sum_{k=0}^n (1 - y)^k y^{n-k} \binom{n}{k} \zeta_k^\star(m + 2, \{1\}_{r-1})
  = \sum_{n \ge n_1 \ge \cdots \ge n_{m+r+1} \ge 1}
      \frac{y^{n_1 - n_{m+2}} \bigl(1 - y^{n_{m+r+1}}\bigr)}{n_1 \cdots n_{m+r+1}}$. -/
theorem binomial_sum_unsignedHarmonicStar_one_sub_eq (n m : ℕ) {r : ℕ} (hr : 1 ≤ r) (y : ℝ) :
    (∑ k ∈ range (n + 1), (1 - y) ^ k * y ^ (n - k) * (n.choose k : ℝ) *
        MultipleZeta.unsignedHarmonicStar k ((m + 2) :: List.replicate (r - 1) 1)) =
      ∑ u : {u : Fin (m + r + 1) → Fin n // Antitone u},
        y ^ (((u.1 ⟨0, by omega⟩ : ℕ) + 1) - ((u.1 ⟨m + 1, by omega⟩ : ℕ) + 1)) *
          (1 - y ^ ((u.1 ⟨m + r, by omega⟩ : ℕ) + 1)) /
          ∏ i : Fin (m + r + 1), (((u.1 i : ℕ) + 1 : ℝ)) := by
  have h := binomial_sum_unsignedHarmonicStar_two_block_eq_cleared n (p := 1) le_rfl m hr (1 - y) y
  simp only [Nat.sub_self, List.replicate_zero, List.nil_append, List.singleton_append,
    sub_add_cancel, one_pow, one_mul] at h
  rw [h]
  have hdim : 1 + m + r = m + r + 1 := by omega
  let e := antitoneCastEquiv (α := Fin n) hdim
  rw [← e.symm.sum_comp]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [← (finCongr hdim.symm).prod_comp]
  have hprod : (∏ i : Fin (m + r + 1), ((((e.symm u).1 (finCongr hdim.symm i) : ℕ) + 1 : ℝ))) =
      ∏ i : Fin (m + r + 1), (((u.1 i : ℕ) + 1 : ℝ)) :=
    prod_congr rfl fun i _ ↦ by
      simp only [e, antitoneCastEquiv_symm_apply, finCongr_apply, Fin.cast_cast, Fin.cast_refl,
        id_eq]
  have h0 : ((e.symm u).1 ⟨0, by omega⟩ : ℕ) = (u.1 ⟨0, by omega⟩ : ℕ) := rfl
  have hm1 : ((e.symm u).1 ⟨1 + m, by omega⟩ : ℕ) = (u.1 ⟨m + 1, by omega⟩ : ℕ) := by
    simp only [e, antitoneCastEquiv_symm_apply, Fin.cast_mk]
    exact congrArg (fun idx ↦ (u.1 idx : ℕ)) (Fin.ext (by dsimp; omega))
  have hend : ((e.symm u).1 ⟨1 + m + r - 1, by omega⟩ : ℕ) = (u.1 ⟨m + r, by omega⟩ : ℕ) := by
    simp only [e, antitoneCastEquiv_symm_apply, Fin.cast_mk]
    exact congrArg (fun idx ↦ (u.1 idx : ℕ)) (Fin.ext (by dsimp; omega))
  rw [hprod, h0, hm1, hend]

private lemma mvHarmonicStarSum_y_list_eq_antitone (n m s : ℕ) {y : ℝ} (hy : y ≠ 0) :
    MultipleZeta.mvHarmonicStarSum n (List.replicate (m + 2 + s) 1)
        ((y : ℂ) :: List.replicate m 1 ++ [(y : ℂ)⁻¹] ++ List.replicate s 1) =
      ((∑ u : {u : Fin (m + 2 + s) → Fin n // Antitone u},
        y ^ ((u.1 ⟨0, by omega⟩ : ℕ) - (u.1 ⟨m + 1, by omega⟩ : ℕ)) /
          ∏ i : Fin (m + 2 + s), (((u.1 i : ℕ) + 1 : ℝ)) : ℝ) : ℂ) := by
  let xs : List ℂ := (y : ℂ) :: List.replicate m 1 ++ [(y : ℂ)⁻¹] ++ List.replicate s 1
  have hxs : xs.length = m + 2 + s := by simp [xs]; omega
  rw [mvHarmonicStarSum_replicate_one_eq_sum_antitone n (m + 2 + s) hxs, Complex.ofReal_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [Complex.ofReal_div]
  congr 1
  have hget_x : ∀ i : Fin (m + 2 + s),
      xs[i.cast hxs.symm] =
        if i.1 = 0 then (y : ℂ) else if i.1 = m + 1 then (y : ℂ)⁻¹ else 1 := fun i ↦ by
    rcases i with ⟨idx, hidx_lt⟩
    change xs[idx]'(by simp [xs]; omega) =
        if idx = 0 then (y : ℂ) else if idx = m + 1 then (y : ℂ)⁻¹ else 1
    dsimp only [xs]
    simp only [List.cons_append]
    cases idx with
    | zero => simp
    | succ k =>
      rw [List.getElem_cons_succ, ite_eq_right (by omega)]
      by_cases hm : k = m
      · subst hm
        rw [ite_eq_left rfl, List.getElem_append_left (by simp),
          List.getElem_append_right (by simp)]
        simp
      · rw [ite_eq_right (by omega)]
        by_cases hlt : k < m
        · rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_replicate]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
  have hval : ∀ i : Fin (m + 2 + s),
      xs[i.cast hxs.symm] ^ ((u.1 i : ℕ) + 1) =
        (if i = ⟨0, by omega⟩ then (y : ℂ) ^ ((u.1 ⟨0, by omega⟩ : ℕ) + 1) else 1) *
        (if i = ⟨m + 1, by omega⟩ then ((y : ℂ)⁻¹) ^ ((u.1 ⟨m + 1, by omega⟩ : ℕ) + 1)
          else 1) := fun i ↦ by
    rw [hget_x i]
    by_cases h0 : i = ⟨0, by omega⟩
    · have h0v : i.1 = 0 := congrArg Fin.val h0
      have hne : i ≠ ⟨m + 1, by omega⟩ := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp at hv; omega
      simp only [eq_true h0v, eq_true h0, eq_false hne, ite_true, ite_false, mul_one]
      exact congrArg (fun idx ↦ (y : ℂ) ^ ((u.1 idx : ℕ) + 1)) h0
    · have h0v : i.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
      simp only [eq_false h0v, eq_false h0, ite_false, one_mul]
      by_cases hm1 : i = ⟨m + 1, by omega⟩
      · have hm1v : i.1 = m + 1 := congrArg Fin.val hm1
        simp only [eq_true hm1v, eq_true hm1, ite_true]
        exact congrArg (fun idx ↦ ((y : ℂ)⁻¹) ^ ((u.1 idx : ℕ) + 1)) hm1
      · have hm1v : i.1 ≠ m + 1 := fun h ↦ hm1 (Fin.ext h)
        simp only [eq_false hm1v, eq_false hm1, ite_false, one_pow]
  simp_rw [hval, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
  have hle : (u.1 ⟨m + 1, by omega⟩ : ℕ) ≤ (u.1 ⟨0, by omega⟩ : ℕ) :=
    u.2 (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
  rw [inv_pow, Complex.ofReal_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hyc), ← pow_add,
    show (u.1 ⟨0, by omega⟩ : ℕ) - (u.1 ⟨m + 1, by omega⟩ : ℕ) +
      ((u.1 ⟨m + 1, by omega⟩ : ℕ) + 1) = (u.1 ⟨0, by omega⟩ : ℕ) + 1 by omega]

private lemma mvHarmonicStarSum_y_list_tail_y_eq_antitone (n m d : ℕ) {y : ℝ} (hy : y ≠ 0) :
    MultipleZeta.mvHarmonicStarSum n (List.replicate (m + 2 + (d + 1)) 1)
        ((y : ℂ) :: List.replicate m 1 ++ [(y : ℂ)⁻¹] ++ List.replicate d 1 ++ [(y : ℂ)]) =
      ((∑ u : {u : Fin (m + 2 + (d + 1)) → Fin n // Antitone u},
        y ^ ((u.1 ⟨0, by omega⟩ : ℕ) - (u.1 ⟨m + 1, by omega⟩ : ℕ)) *
          y ^ ((u.1 ⟨m + 2 + d, by omega⟩ : ℕ) + 1) /
          ∏ i : Fin (m + 2 + (d + 1)), (((u.1 i : ℕ) + 1 : ℝ)) : ℝ) : ℂ) := by
  let xs : List ℂ := (y : ℂ) :: List.replicate m 1 ++ [(y : ℂ)⁻¹] ++ List.replicate d 1 ++ [(y : ℂ)]
  have hxs : xs.length = m + 2 + (d + 1) := by simp [xs]; omega
  rw [mvHarmonicStarSum_replicate_one_eq_sum_antitone n (m + 2 + (d + 1)) hxs, Complex.ofReal_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [Complex.ofReal_div]
  congr 1
  have hget_x : ∀ i : Fin (m + 2 + (d + 1)),
      xs[i.cast hxs.symm] =
        if i.1 = 0 then (y : ℂ)
        else if i.1 = m + 1 then (y : ℂ)⁻¹
        else if i.1 = m + 2 + d then (y : ℂ) else 1 := fun i ↦ by
    rcases i with ⟨idx, hidx_lt⟩
    change xs[idx]'(by simp [xs]; omega) =
        if idx = 0 then (y : ℂ)
        else if idx = m + 1 then (y : ℂ)⁻¹
        else if idx = m + 2 + d then (y : ℂ) else 1
    dsimp only [xs]
    simp only [List.cons_append]
    cases idx with
    | zero => simp
    | succ k =>
      rw [List.getElem_cons_succ, ite_eq_right (by omega)]
      by_cases hend : k = m + 1 + d
      · subst hend
        rw [ite_eq_right (by omega), ite_eq_left (by omega),
          List.getElem_append_right (by simp; omega)]
        simp
      · have hklt : k < m + 1 + d := by omega
        rw [List.getElem_append_left (by simp; omega)]
        by_cases hm : k = m
        · subst hm
          rw [ite_eq_left rfl, List.getElem_append_left (by simp),
            List.getElem_append_right (by simp)]
          simp
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          by_cases hlt : k < m
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega), List.getElem_replicate]
          · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
  have hval : ∀ i : Fin (m + 2 + (d + 1)),
      xs[i.cast hxs.symm] ^ ((u.1 i : ℕ) + 1) =
        (if i = ⟨0, by omega⟩ then (y : ℂ) ^ ((u.1 ⟨0, by omega⟩ : ℕ) + 1) else 1) *
        (if i = ⟨m + 1, by omega⟩ then ((y : ℂ)⁻¹) ^ ((u.1 ⟨m + 1, by omega⟩ : ℕ) + 1) else 1) *
        (if i = ⟨m + 2 + d, by omega⟩ then (y : ℂ) ^ ((u.1 ⟨m + 2 + d, by omega⟩ : ℕ) + 1)
          else 1) := fun i ↦ by
    rw [hget_x i]
    by_cases h0 : i = ⟨0, by omega⟩
    · have h0v : i.1 = 0 := congrArg Fin.val h0
      have hne1 : i ≠ ⟨m + 1, by omega⟩ := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp at hv; omega
      have hne2 : i ≠ ⟨m + 2 + d, by omega⟩ := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp at hv; omega
      simp only [eq_true h0v, eq_true h0, eq_false hne1, eq_false hne2, ite_true, ite_false,
        mul_one]
      exact congrArg (fun idx ↦ (y : ℂ) ^ ((u.1 idx : ℕ) + 1)) h0
    · have h0v : i.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
      simp only [eq_false h0v, eq_false h0, ite_false, one_mul]
      by_cases hm1 : i = ⟨m + 1, by omega⟩
      · have hm1v : i.1 = m + 1 := congrArg Fin.val hm1
        have hne2 : i ≠ ⟨m + 2 + d, by omega⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        simp only [eq_true hm1v, eq_true hm1, eq_false hne2, ite_true, ite_false, mul_one]
        exact congrArg (fun idx ↦ ((y : ℂ)⁻¹) ^ ((u.1 idx : ℕ) + 1)) hm1
      · have hm1v : i.1 ≠ m + 1 := fun h ↦ hm1 (Fin.ext h)
        simp only [eq_false hm1v, eq_false hm1, ite_false, one_mul]
        by_cases hend : i = ⟨m + 2 + d, by omega⟩
        · have hendv : i.1 = m + 2 + d := congrArg Fin.val hend
          simp only [eq_true hendv, eq_true hend, ite_true]
          exact congrArg (fun idx ↦ (y : ℂ) ^ ((u.1 idx : ℕ) + 1)) hend
        · have hendv : i.1 ≠ m + 2 + d := fun h ↦ hend (Fin.ext h)
          simp only [eq_false hendv, eq_false hend, ite_false, one_pow]
  simp_rw [hval, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
  have hle : (u.1 ⟨m + 1, by omega⟩ : ℕ) ≤ (u.1 ⟨0, by omega⟩ : ℕ) :=
    u.2 (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
  rw [inv_pow, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow, mul_right_comm,
    ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hyc)]
  calc (y : ℂ) ^ ((u.1 ⟨0, by omega⟩ : ℕ) + 1) * (y : ℂ) ^ ((u.1 ⟨m + 2 + d, by omega⟩ : ℕ) + 1)
      = (y : ℂ) ^ ((u.1 ⟨0, by omega⟩ : ℕ) - (u.1 ⟨m + 1, by omega⟩ : ℕ) +
          ((u.1 ⟨m + 1, by omega⟩ : ℕ) + 1)) *
          (y : ℂ) ^ ((u.1 ⟨m + 2 + d, by omega⟩ : ℕ) + 1) := by
        congr 2; omega
    _ = _ := by rw [pow_add]; ring

private lemma mvHarmonicStarSum_y_singleton_eq_antitone (n m : ℕ) (y : ℝ) :
    MultipleZeta.mvHarmonicStarSum n (List.replicate (m + 2) 1)
        ((y : ℂ) :: List.replicate (m + 1) 1) =
      ((∑ u : {u : Fin (m + 2) → Fin n // Antitone u},
        y ^ ((u.1 ⟨0, by omega⟩ : ℕ) + 1) /
          ∏ i : Fin (m + 2), (((u.1 i : ℕ) + 1 : ℝ)) : ℝ) : ℂ) := by
  let xs : List ℂ := (y : ℂ) :: List.replicate (m + 1) 1
  have hxs : xs.length = m + 2 := by simp [xs]
  rw [mvHarmonicStarSum_replicate_one_eq_sum_antitone n (m + 2) hxs, Complex.ofReal_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [Complex.ofReal_div]
  congr 1
  rw [Fin.prod_univ_succ]
  have htail : (∏ i : Fin (m + 1),
        xs[i.succ.cast hxs.symm] ^ ((u.1 i.succ : ℕ) + 1)) = 1 := by
    refine prod_eq_one fun i _ ↦ ?_
    have hi : i.1 < m + 1 := i.2
    have hget : xs[i.succ.cast hxs.symm] = 1 := by
      change xs[i.1 + 1]'(by simp [xs]; omega) = 1
      simp [xs]
    rw [hget, one_pow]
  rw [htail, mul_one]
  have h0 : xs[(0 : Fin (m + 2)).cast hxs.symm] = (y : ℂ) := rfl
  rw [h0, Complex.ofReal_pow]
  rfl

/-- Evaluation of $\zeta^\star(m + 2, \{1\}_{r - 1})$ as a difference of multi-variable
multiple polylogarithm star functions: for $m \in \mathbb{N}_0$, $2 \le r$, and $y \in (0, 1)$,
$\zeta^\star(m + 2, \{1\}_{r - 1})
  = \mathrm{Li}_{\{1\}_{m+r+1}}^\star\bigl(y, \{1\}_m, y^{-1}, \{1\}_{r-1}\bigr)
    - \mathrm{Li}_{\{1\}_{m+r+1}}^\star\bigl(y, \{1\}_m, y^{-1}, \{1\}_{r-2}, y\bigr)$. -/
theorem multipleZetaStar_eq_mvPolylogStar_sub (m : ℕ) {r : ℕ} (hr : 2 ≤ r) {y : ℝ}
    (hy0 : 0 < y) (hy1 : y < 1) :
    (MultipleZeta.multipleZetaStar ((m + 2) :: List.replicate (r - 1) 1) : ℂ) =
      MultipleZeta.mvPolylogStar (List.replicate (m + r + 1) 1)
          ((y : ℂ) :: List.replicate m 1 ++ [(y : ℂ)⁻¹] ++ List.replicate (r - 1) 1) -
        MultipleZeta.mvPolylogStar (List.replicate (m + r + 1) 1)
          ((y : ℂ) :: List.replicate m 1 ++ [(y : ℂ)⁻¹] ++
            List.replicate (r - 2) 1 ++ [(y : ℂ)]) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hdim : m + (d + 2) + 1 = m + 2 + (d + 1) := by omega
  have hsub1 : d + 2 - 1 = d + 1 := by omega
  have hsub2 : d + 2 - 2 = d := by omega
  rw [hdim, hsub1, hsub2]
  have hs_pos : ∀ c ∈ (m + 2) :: List.replicate (d + 1) 1, 1 ≤ c := fun c hc ↦ by
    simp only [List.mem_cons, List.mem_replicate] at hc
    rcases hc with rfl | ⟨_, rfl⟩ <;> omega
  have hs_head : ∀ hne : ((m + 2) :: List.replicate (d + 1) 1) ≠ [],
      2 ≤ ((m + 2) :: List.replicate (d + 1) 1).head hne := fun _ ↦ by simp
  have hlim_lhs : Tendsto (fun n : ℕ ↦
        ((∑ k ∈ range (n + 1), (1 - y) ^ k * y ^ (n - k) * (n.choose k : ℝ) *
          MultipleZeta.unsignedHarmonicStar k ((m + 2) :: List.replicate (d + 1) 1) : ℝ) : ℂ))
      atTop (𝓝 (MultipleZeta.multipleZetaStar ((m + 2) :: List.replicate (d + 1) 1) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_binomial_sum_of_tendsto
        (MultipleZeta.tendsto_unsignedHarmonicStar hs_pos hs_head) hy0 hy1)
  have hsum1 := summable_antitone_y_diff m (d + 1) hy0 hy1
  have hsum2 : Summable (fun v : {v : Fin (m + 2 + (d + 1)) → ℕ // Antitone v} ↦
      y ^ (v.1 ⟨0, by omega⟩ - v.1 ⟨m + 1, by omega⟩) *
        y ^ (v.1 ⟨m + 2 + d, by omega⟩ + 1) /
        ∏ i : Fin (m + 2 + (d + 1)), (((v.1 i : ℕ) + 1 : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun v ↦ ?_) hsum1
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_of_le_one_right (pow_nonneg hy0.le _) (pow_le_one₀ hy0.le hy1.le)
  have hlim1 : Tendsto (fun n : ℕ ↦
        MultipleZeta.mvHarmonicStarSum n (List.replicate (m + 2 + (d + 1)) 1)
          ((y : ℂ) :: List.replicate m 1 ++ [(y : ℂ)⁻¹] ++ List.replicate (d + 1) 1))
      atTop (𝓝 ((∑' v : {v : Fin (m + 2 + (d + 1)) → ℕ // Antitone v},
        y ^ (v.1 ⟨0, by omega⟩ - v.1 ⟨m + 1, by omega⟩) /
          ∏ i : Fin (m + 2 + (d + 1)), (((v.1 i : ℕ) + 1 : ℝ)) : ℝ) : ℂ)) := by
    simp_rw [mvHarmonicStarSum_y_list_eq_antitone _ m (d + 1) hy0.ne']
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (MultipleZeta.tendsto_sum_finAntitone_tsum hsum1)
  have hlim2 : Tendsto (fun n : ℕ ↦
        MultipleZeta.mvHarmonicStarSum n (List.replicate (m + 2 + (d + 1)) 1)
          ((y : ℂ) :: List.replicate m 1 ++ [(y : ℂ)⁻¹] ++ List.replicate d 1 ++ [(y : ℂ)]))
      atTop (𝓝 ((∑' v : {v : Fin (m + 2 + (d + 1)) → ℕ // Antitone v},
        y ^ (v.1 ⟨0, by omega⟩ - v.1 ⟨m + 1, by omega⟩) *
          y ^ (v.1 ⟨m + 2 + d, by omega⟩ + 1) /
          ∏ i : Fin (m + 2 + (d + 1)), (((v.1 i : ℕ) + 1 : ℝ)) : ℝ) : ℂ)) := by
    simp_rw [mvHarmonicStarSum_y_list_tail_y_eq_antitone _ m d hy0.ne']
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (MultipleZeta.tendsto_sum_finAntitone_tsum hsum2)
  have hpoly1 : MultipleZeta.mvPolylogStar (List.replicate (m + 2 + (d + 1)) 1)
        ((y : ℂ) :: List.replicate m 1 ++ [(y : ℂ)⁻¹] ++ List.replicate (d + 1) 1) =
      ((∑' v : {v : Fin (m + 2 + (d + 1)) → ℕ // Antitone v},
        y ^ (v.1 ⟨0, by omega⟩ - v.1 ⟨m + 1, by omega⟩) /
          ∏ i : Fin (m + 2 + (d + 1)), (((v.1 i : ℕ) + 1 : ℝ)) : ℝ) : ℂ) := by
    rw [MultipleZeta.mvPolylogStar_def]
    exact hlim1.limUnder_eq
  have hpoly2 : MultipleZeta.mvPolylogStar (List.replicate (m + 2 + (d + 1)) 1)
        ((y : ℂ) :: List.replicate m 1 ++ [(y : ℂ)⁻¹] ++ List.replicate d 1 ++ [(y : ℂ)]) =
      ((∑' v : {v : Fin (m + 2 + (d + 1)) → ℕ // Antitone v},
        y ^ (v.1 ⟨0, by omega⟩ - v.1 ⟨m + 1, by omega⟩) *
          y ^ (v.1 ⟨m + 2 + d, by omega⟩ + 1) /
          ∏ i : Fin (m + 2 + (d + 1)), (((v.1 i : ℕ) + 1 : ℝ)) : ℝ) : ℂ) := by
    rw [MultipleZeta.mvPolylogStar_def]
    exact hlim2.limUnder_eq
  have hlim_rhs : Tendsto (fun n : ℕ ↦
        MultipleZeta.mvHarmonicStarSum n (List.replicate (m + 2 + (d + 1)) 1)
          ((y : ℂ) :: List.replicate m 1 ++ [(y : ℂ)⁻¹] ++ List.replicate (d + 1) 1) -
        MultipleZeta.mvHarmonicStarSum n (List.replicate (m + 2 + (d + 1)) 1)
          ((y : ℂ) :: List.replicate m 1 ++ [(y : ℂ)⁻¹] ++ List.replicate d 1 ++ [(y : ℂ)]))
      atTop (𝓝 (MultipleZeta.mvPolylogStar (List.replicate (m + 2 + (d + 1)) 1)
          ((y : ℂ) :: List.replicate m 1 ++ [(y : ℂ)⁻¹] ++ List.replicate (d + 1) 1) -
        MultipleZeta.mvPolylogStar (List.replicate (m + 2 + (d + 1)) 1)
          ((y : ℂ) :: List.replicate m 1 ++ [(y : ℂ)⁻¹] ++ List.replicate d 1 ++ [(y : ℂ)]))) := by
    rw [hpoly1, hpoly2]
    exact hlim1.sub hlim2
  have hfin : ∀ n : ℕ,
      ((∑ k ∈ range (n + 1), (1 - y) ^ k * y ^ (n - k) * (n.choose k : ℝ) *
        MultipleZeta.unsignedHarmonicStar k ((m + 2) :: List.replicate (d + 1) 1) : ℝ) : ℂ) =
      MultipleZeta.mvHarmonicStarSum n (List.replicate (m + 2 + (d + 1)) 1)
        ((y : ℂ) :: List.replicate m 1 ++ [(y : ℂ)⁻¹] ++ List.replicate (d + 1) 1) -
      MultipleZeta.mvHarmonicStarSum n (List.replicate (m + 2 + (d + 1)) 1)
        ((y : ℂ) :: List.replicate m 1 ++ [(y : ℂ)⁻¹] ++
          List.replicate d 1 ++ [(y : ℂ)]) := fun n ↦ by
    have h577 := binomial_sum_unsignedHarmonicStar_one_sub_eq n m (r := d + 2) (by omega) y
    simp only [hsub1] at h577
    rw [h577, mvHarmonicStarSum_y_list_eq_antitone n m (d + 1) hy0.ne',
      mvHarmonicStarSum_y_list_tail_y_eq_antitone n m d hy0.ne', ← Complex.ofReal_sub]
    congr 1
    rw [← sum_sub_distrib]
    let e := antitoneCastEquiv (α := Fin n) hdim
    rw [← e.symm.sum_comp]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [← (finCongr hdim.symm).prod_comp]
    have hprod : (∏ i : Fin (m + 2 + (d + 1)),
          ((((e.symm u).1 (finCongr hdim.symm i) : ℕ) + 1 : ℝ))) =
        ∏ i : Fin (m + 2 + (d + 1)), (((u.1 i : ℕ) + 1 : ℝ)) :=
      prod_congr rfl fun i _ ↦ by
        simp only [e, antitoneCastEquiv_symm_apply, finCongr_apply, Fin.cast_cast, Fin.cast_refl,
          id_eq]
    have h0 : ((e.symm u).1 ⟨0, by omega⟩ : ℕ) = (u.1 ⟨0, by omega⟩ : ℕ) := rfl
    have hm1 : ((e.symm u).1 ⟨m + 1, by omega⟩ : ℕ) = (u.1 ⟨m + 1, by omega⟩ : ℕ) := rfl
    have hend : ((e.symm u).1 ⟨m + (d + 2), by omega⟩ : ℕ) = (u.1 ⟨m + 2 + d, by omega⟩ : ℕ) := by
      simp only [e, antitoneCastEquiv_symm_apply, Fin.cast_mk]
      exact congrArg (fun idx ↦ (u.1 idx : ℕ)) (Fin.ext (by dsimp; omega))
    rw [hprod, h0, hm1, hend, Nat.succ_sub_succ_eq_sub]
    ring
  exact tendsto_nhds_unique (hlim_lhs.congr hfin) hlim_rhs

/-- Evaluation of $\zeta^\star(m + 2)$ as a difference of multi-variable multiple
polylogarithm star functions: for $m \in \mathbb{N}_0$ and $y \in (0, 1)$,
$\zeta^\star(m + 2)
  = \mathrm{Li}_{\{1\}_{m+2}}^\star\bigl(y, \{1\}_m, y^{-1}\bigr)
    - \mathrm{Li}_{\{1\}_{m+2}}^\star\bigl(y, \{1\}_{m+1}\bigr)$. -/
theorem multipleZetaStar_singleton_eq_mvPolylogStar_sub (m : ℕ) {y : ℝ}
    (hy0 : 0 < y) (hy1 : y < 1) :
    (MultipleZeta.multipleZetaStar [m + 2] : ℂ) =
      MultipleZeta.mvPolylogStar (List.replicate (m + 2) 1)
          ((y : ℂ) :: List.replicate m 1 ++ [(y : ℂ)⁻¹]) -
        MultipleZeta.mvPolylogStar (List.replicate (m + 2) 1)
          ((y : ℂ) :: List.replicate (m + 1) 1) := by
  have hs_pos : ∀ c ∈ [m + 2], 1 ≤ c := fun c hc ↦ by simp at hc; omega
  have hs_head : ∀ hne : [m + 2] ≠ [], 2 ≤ [m + 2].head hne := fun _ ↦ by simp
  have hlim_lhs : Tendsto (fun n : ℕ ↦
        ((∑ k ∈ range (n + 1), (1 - y) ^ k * y ^ (n - k) * (n.choose k : ℝ) *
          MultipleZeta.unsignedHarmonicStar k [m + 2] : ℝ) : ℂ))
      atTop (𝓝 (MultipleZeta.multipleZetaStar [m + 2] : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_binomial_sum_of_tendsto
        (MultipleZeta.tendsto_unsignedHarmonicStar hs_pos hs_head) hy0 hy1)
  have hsum1 := summable_antitone_y_diff m 0 hy0 hy1
  have hsum2 : Summable (fun v : {v : Fin (m + 2) → ℕ // Antitone v} ↦
      y ^ (v.1 ⟨0, by omega⟩ + 1) / ∏ i : Fin (m + 2), (((v.1 i : ℕ) + 1 : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun v ↦ ?_) hsum1
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hle : v.1 ⟨0, by omega⟩ - v.1 ⟨m + 1, by omega⟩ ≤ v.1 ⟨0, by omega⟩ + 1 := by omega
    exact pow_le_pow_of_le_one hy0.le hy1.le hle
  have hlim1 : Tendsto (fun n : ℕ ↦
        MultipleZeta.mvHarmonicStarSum n (List.replicate (m + 2) 1)
          ((y : ℂ) :: List.replicate m 1 ++ [(y : ℂ)⁻¹]))
      atTop (𝓝 ((∑' v : {v : Fin (m + 2) → ℕ // Antitone v},
        y ^ (v.1 ⟨0, by omega⟩ - v.1 ⟨m + 1, by omega⟩) /
          ∏ i : Fin (m + 2), (((v.1 i : ℕ) + 1 : ℝ)) : ℝ) : ℂ)) := by
    have heq := fun n ↦ mvHarmonicStarSum_y_list_eq_antitone n m 0 hy0.ne'
    simp only [Nat.add_zero, List.replicate_zero, List.append_nil] at heq
    simp_rw [heq]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (MultipleZeta.tendsto_sum_finAntitone_tsum hsum1)
  have hlim2 : Tendsto (fun n : ℕ ↦
        MultipleZeta.mvHarmonicStarSum n (List.replicate (m + 2) 1)
          ((y : ℂ) :: List.replicate (m + 1) 1))
      atTop (𝓝 ((∑' v : {v : Fin (m + 2) → ℕ // Antitone v},
        y ^ (v.1 ⟨0, by omega⟩ + 1) /
          ∏ i : Fin (m + 2), (((v.1 i : ℕ) + 1 : ℝ)) : ℝ) : ℂ)) := by
    simp_rw [mvHarmonicStarSum_y_singleton_eq_antitone _ m y]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (MultipleZeta.tendsto_sum_finAntitone_tsum hsum2)
  have hpoly1 := hlim1.limUnder_eq
  have hpoly2 := hlim2.limUnder_eq
  have hlim_rhs : Tendsto (fun n : ℕ ↦
        MultipleZeta.mvHarmonicStarSum n (List.replicate (m + 2) 1)
          ((y : ℂ) :: List.replicate m 1 ++ [(y : ℂ)⁻¹]) -
        MultipleZeta.mvHarmonicStarSum n (List.replicate (m + 2) 1)
          ((y : ℂ) :: List.replicate (m + 1) 1))
      atTop (𝓝 (MultipleZeta.mvPolylogStar (List.replicate (m + 2) 1)
          ((y : ℂ) :: List.replicate m 1 ++ [(y : ℂ)⁻¹]) -
        MultipleZeta.mvPolylogStar (List.replicate (m + 2) 1)
          ((y : ℂ) :: List.replicate (m + 1) 1))) := by
    rw [MultipleZeta.mvPolylogStar_def, MultipleZeta.mvPolylogStar_def, hpoly1, hpoly2]
    exact hlim1.sub hlim2
  have hfin : ∀ n : ℕ,
      ((∑ k ∈ range (n + 1), (1 - y) ^ k * y ^ (n - k) * (n.choose k : ℝ) *
        MultipleZeta.unsignedHarmonicStar k [m + 2] : ℝ) : ℂ) =
      MultipleZeta.mvHarmonicStarSum n (List.replicate (m + 2) 1)
        ((y : ℂ) :: List.replicate m 1 ++ [(y : ℂ)⁻¹]) -
      MultipleZeta.mvHarmonicStarSum n (List.replicate (m + 2) 1)
        ((y : ℂ) :: List.replicate (m + 1) 1) := fun n ↦ by
    have h577 := binomial_sum_unsignedHarmonicStar_one_sub_eq n m (r := 1) le_rfl y
    simp only [Nat.sub_self, List.replicate_zero] at h577
    have hmv1 := mvHarmonicStarSum_y_list_eq_antitone n m 0 hy0.ne'
    simp only [Nat.add_zero, List.replicate_zero, List.append_nil] at hmv1
    rw [h577, hmv1, mvHarmonicStarSum_y_singleton_eq_antitone n m y, ← Complex.ofReal_sub]
    congr 1
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun u _ ↦ ?_
    have hle : (u.1 ⟨m + 1, by omega⟩ : ℕ) ≤ (u.1 ⟨0, by omega⟩ : ℕ) :=
      u.2 (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hpow : y ^ ((u.1 ⟨0, by omega⟩ : ℕ) - (u.1 ⟨m + 1, by omega⟩ : ℕ)) *
        y ^ ((u.1 ⟨m + 1, by omega⟩ : ℕ) + 1) = y ^ ((u.1 ⟨0, by omega⟩ : ℕ) + 1) := by
      rw [← pow_add, show (u.1 ⟨0, by omega⟩ : ℕ) - (u.1 ⟨m + 1, by omega⟩ : ℕ) +
        ((u.1 ⟨m + 1, by omega⟩ : ℕ) + 1) = (u.1 ⟨0, by omega⟩ : ℕ) + 1 by omega]
    rw [Nat.succ_sub_succ_eq_sub, mul_sub, mul_one, hpow, sub_div]
  exact tendsto_nhds_unique (hlim_lhs.congr hfin) hlim_rhs

end Theorem14

end Papers.arxiv_2403_17952
