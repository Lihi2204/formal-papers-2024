module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayle Sigarreta, Hugo Cruz-Suarez, "Zagreb
   Connection indices on polyomino chains and random polyomino chains", arXiv:2405.12389 (v1),
   https://arxiv.org/abs/2405.12389. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12389.RandomMoments

import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Central Limit Theorems for Zagreb Connection Indices on Random Polyomino Chains

Building on the bounded $m$-dependent Central Limit Theorem in
`Papers.arxiv_2405_12389.DependentLimit` and the exact window autocovariance identities in
`Papers.arxiv_2405_12389.RandomMoments`, this module proves the asymptotic normality theorems
for the first and second Zagreb connection indices of random polyomino chains $RPC_n = RPC(n, p)$
from Section `\label{s2}` of Sigarreta and Cruz-Suárez under standard Lean axioms, together with
explicit counterexamples refuting the misprinted centering slope and asymptotic variance polynomial
in Theorem `\label{t2s2}`.

## Main declarations

* `Papers.arxiv_2405_12389.zc1AsymptoticVar_nonneg`,
  `Papers.arxiv_2405_12389.zc2AsymptoticVar_nonneg`: nonnegativity of the limiting variances
  $\sigma_1^2(p)$ and $\sigma_2^2(p)$ for $p \in (0, 1)$.
* `Papers.arxiv_2405_12389.tendstoInDistribution_randomZC1_norm`: **Theorem 3**,
  $$\frac{ZC_1(RPC_n) - (50 - 18p + 2p^2 - 2p^3)n}{\sqrt{n}} \xrightarrow{d}
    \mathcal{N}\!\left(0,\, 4p(1 - p)(5p^4 - 7p^3 + 56p^2 - 35p + 81)\right).$$
* `Papers.arxiv_2405_12389.tendstoInDistribution_randomZC2_norm`: **Theorem 4** (`\label{t2s2}`,
  repaired),
  $$\frac{ZC_2(RPC_n) - (75 - 20p - 8p^2 + 2p^3 - p^4)n}{\sqrt{n}} \xrightarrow{d}
    \mathcal{N}\!\left(0,\, p(1 - p)(400 + 704p - 78p^2 + 53p^3 + 93p^4 - 23p^5 + 7p^6)\right).$$
* `Papers.arxiv_2405_12389.printedZC2AsymptoticVar`,
  `Papers.arxiv_2405_12389.zc2AsymptoticVar_ne_printed_at_zero`,
  `Papers.arxiv_2405_12389.zc2AsymptoticVar_ne_printed_at_one`,
  `Papers.arxiv_2405_12389.zc2AsymptoticVar_ne_printed_at_half`,
  `Papers.arxiv_2405_12389.not_tendstoInDistribution_randomZC2_printed`: explicit counterexamples
  to the misprinted variance polynomial and centering slope in Theorem `\label{t2s2}`.

## Source correspondence

* `template.tex` (`arXiv:2405.12389v1`):
  * Section `\label{s2}`, Theorem `\label{t1s2}` (`L954–1002`):
    `tendstoInDistribution_randomZC1_norm`.
  * Section `\label{s2}`, Theorem `\label{t2s2}` (`L1009–1018`):
    `tendstoInDistribution_randomZC2_norm`, `printedZC2AsymptoticVar`,
    `zc2AsymptoticVar_ne_printed_at_zero`, `zc2AsymptoticVar_ne_printed_at_one`,
    `zc2AsymptoticVar_ne_printed_at_half`, `not_tendstoInDistribution_randomZC2_printed`.

## Formalization Notes

* In `arXiv:2405.12389v1`, Section `\label{s2}`, Theorem `\label{t2s2}` (`L1015–1017`), the
  printed centering slope `75 - 23p + 4p^2 - 13p^3 + 5p^4` differs from the true expectation slope
  `75 - 20p - 8p^2 + 2p^3 - p^4` by `3p(1 - p)^2(1 - 2p)` (so the normalized statistic diverges to
  $\pm\infty$ for $p \in (0, 1) \setminus \{1/2\}$), and the printed asymptotic variance
  `11250 - 6796p + 2176p^2 - 3690p^3 + 1820p^4 - 152p^5` fails to vanish at $p = 0, 1$ (`11250`
  and `4608`) and gives `32175/4` instead of `47637/256` at $p = 1/2$.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2405_12389

/-! ### Helper Lemmas for Block Variance Limits and $L^1$ Perturbations -/

private lemma tendstoInDistribution_of_tendsto_integral_abs_sub {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {S₁ S₂ : ℕ → Ω → ℝ}
    (hS₁ : ∀ n, Measurable (S₁ n)) (hS₂ : ∀ n, Measurable (S₂ n))
    (hint : ∀ n, Integrable (fun ω ↦ |S₁ n ω - S₂ n ω|) P)
    (hL1 : Tendsto (fun n ↦ ∫ ω, |S₁ n ω - S₂ n ω| ∂P) atTop (𝓝 0))
    {v : ℝ≥0} {Z : Ω' → ℝ} (hZ : HasLaw Z (ProbabilityTheory.gaussianReal 0 v) P')
    (hconv : MeasureTheory.TendstoInDistribution S₂ atTop Z (fun _ ↦ P) P') :
    MeasureTheory.TendstoInDistribution S₁ atTop Z (fun _ ↦ P) P' := by
  have hchar₂ : ∀ t : ℝ, Tendsto (fun n ↦ charFun (P.map (S₂ n)) t) atTop
      (𝓝 (charFun (ProbabilityTheory.gaussianReal 0 v) t)) := by
    intro t
    have hc := hconv.tendsto_charFun t
    rwa [hZ.map_eq] at hc
  refine MeasureTheory.TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ (hS₁ n).aemeasurable) hZ.aemeasurable fun t ↦ ?_
  rw [hZ.map_eq, Metric.tendsto_nhds]
  intro δ hδ
  have hchar_diff : Tendsto (fun n ↦ ‖charFun (P.map (S₁ n)) t - charFun (P.map (S₂ n)) t‖)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hL1.const_mul |t|) (.of_forall fun _ ↦ norm_nonneg _)
      (.of_forall fun n ↦ norm_charFun_map_sub_le_abs_mul_integral
        (hS₁ n).aemeasurable (hS₂ n).aemeasurable (hint n) t)
  filter_upwards [(tendsto_order.mp hchar_diff).2 (δ / 2) (half_pos hδ),
    (Metric.tendsto_nhds.mp (hchar₂ t)) (δ / 2) (half_pos hδ)] with n hn1 hn2
  rw [dist_eq_norm] at hn2 ⊢
  calc ‖charFun (P.map (S₁ n)) t - charFun (ProbabilityTheory.gaussianReal 0 v) t‖
      ≤ ‖charFun (P.map (S₁ n)) t - charFun (P.map (S₂ n)) t‖ +
          ‖charFun (P.map (S₂ n)) t - charFun (ProbabilityTheory.gaussianReal 0 v) t‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < δ / 2 + δ / 2 := add_lt_add hn1 hn2
    _ = δ := add_halves δ

private lemma tendsto_block_secondMoment_div {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : ℕ → Ω → α}
    (hL_indep : iIndepFun L P) (hL_ident : ∀ w, IdentDistrib (L w) (L 0) P P)
    (hL_meas : ∀ w, Measurable (L w)) {m : ℕ} {φ : (Fin (m + 1) → α) → ℝ}
    (hφ_meas : Measurable φ) {C : ℝ} (hφ_bd : ∀ x, |φ x| ≤ C)
    (hmean : ∫ ω, φ (fun r : Fin (m + 1) ↦ L (0 + r) ω) ∂P = 0) :
    Tendsto (fun b : ℕ ↦
      (∫ ω, (∑ j ∈ Finset.range b, φ (fun r : Fin (m + 1) ↦ L (j + r) ω)) ^ 2 ∂P) / (b : ℝ))
      atTop
      (𝓝 (∫ ω, φ (fun r : Fin (m + 1) ↦ L (0 + r) ω) *
        (φ (fun r : Fin (m + 1) ↦ L (0 + r) ω) +
          2 * ∑ r ∈ Finset.Icc 1 m, φ (fun s : Fin (m + 1) ↦ L (r + s) ω)) ∂P)) := by
  let Y : ℕ → Ω → ℝ := fun j ω ↦ φ (fun r : Fin (m + 1) ↦ L (j + r) ω)
  let M : ℝ := max C 0
  have hY_meas : ∀ j, Measurable (Y j) := fun j ↦
    hφ_meas.comp (measurable_pi_iff.mpr fun r ↦ hL_meas (j + r))
  have hY_bd : ∃ B, ∀ j ω, |Y j ω| ≤ B := ⟨M, fun j ω ↦ (hφ_bd _).trans (le_max_left C 0)⟩
  have hY_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P := fun j ↦ by
    simpa [Y] using identDistrib_window hL_indep hL_ident hL_meas hφ_meas j
  have hY_mean : ∀ j, ∫ ω, Y j ω ∂P = 0 := fun j ↦
    (hY_ident j).integral_eq.trans (by simpa [Y] using hmean)
  have hYY_indep : ∀ j k, m + 1 ≤ j - k ∨ m + 1 ≤ k - j → IndepFun (Y j) (Y k) P := by
    intro j k hjk
    let a : Fin 2 → ℕ := fun idx ↦ match idx with | ⟨0, _⟩ => j | ⟨1, _⟩ => k
    let b : Fin 2 → ℕ := fun idx ↦ match idx with
      | ⟨0, _⟩ => j + (m + 1)
      | ⟨1, _⟩ => k + (m + 1)
    let g : ∀ idx : Fin 2, (Fin (b idx - a idx) → α) → ℝ := fun idx u ↦
      φ (fun i : Fin (m + 1) ↦ u ⟨i.1, by fin_cases idx <;> dsimp [a, b] <;> omega⟩)
    have hg_meas : ∀ idx : Fin 2, Measurable (g idx) := fun idx ↦ by
      dsimp only [g]
      exact hφ_meas.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply
        (⟨i.1, by fin_cases idx <;> dsimp [a, b] <;> omega⟩ : Fin (b idx - a idx)))
    have hind := iIndepFun_of_comp_ico hL_indep hL_meas
      (a := a) (b := b) (fun i₁ i₂ hne ↦ by
        fin_cases i₁ <;> fin_cases i₂
        · exact absurd rfl hne
        · dsimp only [a, b]; rw [Finset.disjoint_left]; intro x hx₁ hx₂
          rw [Finset.mem_Ico] at hx₁ hx₂; omega
        · dsimp only [a, b]; rw [Finset.disjoint_left]; intro x hx₁ hx₂
          rw [Finset.mem_Ico] at hx₁ hx₂; omega
        · exact absurd rfl hne)
      (f := g) hg_meas
    exact hind.indepFun (show (0 : Fin 2) ≠ 1 by decide)
  have hshift_sq : ∀ j, ∫ ω, Y j ω ^ 2 ∂P = ∫ ω, Y 0 ω ^ 2 ∂P := fun j ↦
    ((hY_ident j).comp (measurable_id.pow_const 2)).integral_eq
  have hshift_cov : ∀ r j, ∫ ω, Y j ω * Y (j + r) ω ∂P = ∫ ω, Y 0 ω * Y r ω ∂P := by
    intro r j
    let ψr : (Fin (r + m + 1) → α) → ℝ := fun u ↦
      φ (fun s : Fin (m + 1) ↦ u ⟨s.1, by omega⟩) *
        φ (fun s : Fin (m + 1) ↦ u ⟨r + s.1, by omega⟩)
    have hψr_meas : Measurable ψr :=
      (hφ_meas.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)).mul
        (hφ_meas.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _))
    have hid := identDistrib_window hL_indep hL_ident hL_meas hψr_meas j
    have heq1 : (fun ω ↦ Y j ω * Y (j + r) ω) =
        fun ω ↦ ψr (fun s : Fin (r + m + 1) ↦ L (j + s) ω) := by
      ext ω; simp [Y, ψr, Nat.add_assoc]
    have heq0 : (fun ω ↦ Y 0 ω * Y r ω) =
        fun ω ↦ ψr (fun s : Fin (r + m + 1) ↦ L s ω) := by
      ext ω; simp [Y, ψr]
    rw [heq1, heq0]
    exact hid.integral_eq
  have hlim_cov (r : ℕ) :
      Tendsto (fun b : ℕ ↦ (((b - r : ℕ) : ℝ) / (b : ℝ)) * ∫ ω, Y 0 ω * Y r ω ∂P)
        atTop (𝓝 (1 * ∫ ω, Y 0 ω * Y r ω ∂P)) := by
    refine Tendsto.mul_const _ ?_
    have hr_div : Tendsto (fun b : ℕ ↦ (r : ℝ) / (b : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsub := (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)).sub hr_div
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (r + 1)] with b hb
    have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub (by omega), sub_div, div_self hb_ne]
  have hsum_lim :
      Tendsto (fun b : ℕ ↦
        (∫ ω, Y 0 ω ^ 2 ∂P) +
          2 * ∑ r ∈ Finset.Icc 1 m, (((b - r : ℕ) : ℝ) / (b : ℝ)) * ∫ ω, Y 0 ω * Y r ω ∂P)
        atTop
        (𝓝 ((∫ ω, Y 0 ω ^ 2 ∂P) + 2 * ∑ r ∈ Finset.Icc 1 m, ∫ ω, Y 0 ω * Y r ω ∂P)) := by
    have hicc_lim : Tendsto (fun b : ℕ ↦ ∑ r ∈ Finset.Icc 1 m,
        (((b - r : ℕ) : ℝ) / (b : ℝ)) * ∫ ω, Y 0 ω * Y r ω ∂P)
        atTop (𝓝 (∑ r ∈ Finset.Icc 1 m, ∫ ω, Y 0 ω * Y r ω ∂P)) := by
      induction Finset.Icc 1 m using Finset.induction with
      | empty => simp
      | insert r s hr ih =>
        simp only [Finset.sum_insert hr]
        have hr_lim : Tendsto (fun b : ℕ ↦ (((b - r : ℕ) : ℝ) / (b : ℝ)) *
            ∫ ω, Y 0 ω * Y r ω ∂P) atTop (𝓝 (∫ ω, Y 0 ω * Y r ω ∂P)) := by
          simpa using hlim_cov r
        exact hr_lim.add ih
    exact tendsto_const_nhds.add (hicc_lim.const_mul 2)
  have hint_eq :
      (∫ ω, Y 0 ω * (Y 0 ω + 2 * ∑ r ∈ Finset.Icc 1 m, Y r ω) ∂P) =
        (∫ ω, Y 0 ω ^ 2 ∂P) + 2 * ∑ r ∈ Finset.Icc 1 m, ∫ ω, Y 0 ω * Y r ω ∂P := by
    have hY_int : ∀ k, Integrable (fun ω ↦ Y 0 ω * Y k ω) P := fun k ↦
      Integrable.of_bound ((hY_meas 0).mul (hY_meas k)).aestronglyMeasurable (M * M)
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ((hφ_bd _).trans (le_max_left C 0)) ((hφ_bd _).trans (le_max_left C 0))
            (abs_nonneg _) (le_max_right C 0))
    have hpt : ∀ ω, Y 0 ω * (Y 0 ω + 2 * ∑ r ∈ Finset.Icc 1 m, Y r ω) =
        Y 0 ω ^ 2 + 2 * ∑ r ∈ Finset.Icc 1 m, Y 0 ω * Y r ω := by
      intro ω
      rw [mul_add, sq, ← mul_assoc, mul_comm (Y 0 ω) 2, mul_assoc, Finset.mul_sum]
    simp_rw [hpt]
    rw [integral_add (by simpa [sq] using hY_int 0)
      ((integrable_finsetSum _ fun r _ ↦ hY_int r).const_mul 2),
      integral_const_mul, integral_finsetSum _ fun r _ ↦ hY_int r]
  rw [hint_eq]
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_ge_atTop (m + 1)] with b hb
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  symm
  change (∫ ω, (∑ j ∈ Finset.range b, Y j ω) ^ 2 ∂P) / (b : ℝ) = _
  rw [integral_sq_sum_range_zero_mean hY_meas hY_bd hY_mean hYY_indep b]
  simp_rw [hshift_sq, hshift_cov]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [add_div, mul_div_cancel_left₀ _ hb_ne, Finset.mul_sum, Finset.sum_div]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

private lemma tendsto_nat_sub_div_self (k : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n - k : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  have hk_div : Tendsto (fun n : ℕ ↦ (k : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsub := (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)).sub hk_div
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop (k + 1)] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_sub (by omega), sub_div, div_self hn_ne]

/-! ### Theorem 3 (`\label{t1s2}`, `L954–1002`): Central Limit Theorem for $ZC_1(RPC_n)$ -/

/-- Nonnegativity of the asymptotic variance $\sigma_1^2(p)$ for $p \in (0, 1)$. -/
theorem zc1AsymptoticVar_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 ≤ zc1AsymptoticVar p := by
  let P := canonicalRandomPolyominoMeasure p hp0.le hp1.le
  have hL := isRandomPolyominoLinks_canonical hp0 hp1
  let φ : (Fin 3 → LinkType) → ℝ := fun u ↦ (g1 (u 0) (u 1) (u 2) : ℝ) - zc1MeanSlope p
  have hφ_bd : ∀ x, |φ x| ≤ 50 + |zc1MeanSlope p| := fun x ↦ by
    have hg : |(g1 (x 0) (x 1) (x 2) : ℝ)| ≤ 50 := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (g1_bounds (x 0) (x 1) (x 2)).2
    calc |φ x| ≤ |(g1 (x 0) (x 1) (x 2) : ℝ)| + |zc1MeanSlope p| := abs_sub _ _
      _ ≤ 50 + |zc1MeanSlope p| := by linarith
  have hmean : ∫ ω, φ (fun r : Fin 3 ↦ canonicalLinkSeq (0 + r) ω) ∂P = 0 := by
    have hg_int : Integrable (fun ω ↦
        (g1 (canonicalLinkSeq 0 ω) (canonicalLinkSeq 1 ω) (canonicalLinkSeq 2 ω) : ℝ)) P :=
      Integrable.of_bound
        ((Measurable.of_discrete (f := fun u : Fin 3 → LinkType ↦
          (g1 (u 0) (u 1) (u 2) : ℝ))).comp
          (measurable_pi_iff.mpr fun r : Fin 3 ↦ hL.measurable_link r)).aestronglyMeasurable
        50 (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast (g1_bounds (canonicalLinkSeq 0 ω) (canonicalLinkSeq 1 ω)
            (canonicalLinkSeq 2 ω)).2)
    have hrew_g : (fun ω ↦ φ (fun r : Fin 3 ↦ canonicalLinkSeq (0 + r) ω)) =
        fun ω ↦ (g1 (canonicalLinkSeq 0 ω) (canonicalLinkSeq 1 ω)
          (canonicalLinkSeq 2 ω) : ℝ) - zc1MeanSlope p := by
      ext ω; dsimp only [φ]; simp
    rw [hrew_g, integral_sub hg_int (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_g1_window hL, sub_self]
  have hlim := tendsto_block_secondMoment_div (m := 2) (φ := φ)
    hL.indep hL.identDistrib hL.measurable_link Measurable.of_discrete hφ_bd hmean
  have hlim_eq :
      (∫ ω, φ (fun r : Fin 3 ↦ canonicalLinkSeq (0 + r) ω) *
        (φ (fun r : Fin 3 ↦ canonicalLinkSeq (0 + r) ω) +
          2 * ∑ r ∈ Finset.Icc 1 2,
            φ (fun s : Fin 3 ↦ canonicalLinkSeq (r + s) ω)) ∂P) =
      zc1AsymptoticVar p := by
    simpa [φ] using integral_centered_g1_asymptoticVar hL
  rw [hlim_eq] at hlim
  exact ge_of_tendsto' hlim fun b ↦
    div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- **Theorem 3** (`\label{t1s2}`, `L954–963`): asymptotic normality of $ZC_1(RPC_n)$,
$$\frac{ZC_1(RPC_n) - (50 - 18p + 2p^2 - 2p^3)n}{\sqrt{n}} \xrightarrow{d}
  \mathcal{N}\!\left(0,\, 4p(1 - p)(5p^4 - 7p^3 + 56p^2 - 35p + 81)\right).$$ -/
theorem tendstoInDistribution_randomZC1_norm {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {p : ℝ} {L : ℕ → Ω → LinkType}
    (hL : IsRandomPolyominoLinks P p L) {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (ProbabilityTheory.gaussianReal 0
        (Real.toNNReal (4 * p * (1 - p) * (5 * p ^ 4 - 7 * p ^ 3 + 56 * p ^ 2 - 35 * p + 81))))
      P') :
    MeasureTheory.TendstoInDistribution
      (fun n ω ↦ (randomZC1 L n ω - (50 - 18 * p + 2 * p ^ 2 - 2 * p ^ 3) * (n : ℝ)) /
        Real.sqrt (n : ℝ))
      atTop Z (fun _ ↦ P) P' := by
  let v : ℝ≥0 := Real.toNNReal (zc1AsymptoticVar p)
  have hv_coe : (v : ℝ) = zc1AsymptoticVar p :=
    Real.coe_toNNReal _ (zc1AsymptoticVar_nonneg hL.prob_one_pos hL.prob_one_lt_one)
  have hZ' : HasLaw Z (ProbabilityTheory.gaussianReal 0 v) P' := by
    simpa [v, zc1AsymptoticVar_def] using hZ
  let φ : (Fin 3 → LinkType) → ℝ := fun u ↦ (g1 (u 0) (u 1) (u 2) : ℝ) - zc1MeanSlope p
  have hφ_bd : ∀ x, |φ x| ≤ 50 + |zc1MeanSlope p| := fun x ↦ by
    have hg : |(g1 (x 0) (x 1) (x 2) : ℝ)| ≤ 50 := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (g1_bounds (x 0) (x 1) (x 2)).2
    calc |φ x| ≤ |(g1 (x 0) (x 1) (x 2) : ℝ)| + |zc1MeanSlope p| := abs_sub _ _
      _ ≤ 50 + |zc1MeanSlope p| := by linarith
  have hmean : ∫ ω, φ (fun r : Fin 3 ↦ L (0 + r) ω) ∂P = 0 := by
    have hg_int : Integrable (fun ω ↦ (g1 (L 0 ω) (L 1 ω) (L 2 ω) : ℝ)) P :=
      Integrable.of_bound
        ((Measurable.of_discrete (f := fun u : Fin 3 → LinkType ↦
          (g1 (u 0) (u 1) (u 2) : ℝ))).comp
          (measurable_pi_iff.mpr fun r : Fin 3 ↦ hL.measurable_link r)).aestronglyMeasurable
        50 (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast (g1_bounds (L 0 ω) (L 1 ω) (L 2 ω)).2)
    have hrew_g : (fun ω ↦ φ (fun r : Fin 3 ↦ L (0 + r) ω)) =
        fun ω ↦ (g1 (L 0 ω) (L 1 ω) (L 2 ω) : ℝ) - zc1MeanSlope p := by
      ext ω; dsimp only [φ]; simp
    rw [hrew_g, integral_sub hg_int (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_g1_window hL, sub_self]
  have hv : Tendsto (fun b : ℕ ↦
      (∫ ω, (∑ j ∈ Finset.range b, φ (fun r : Fin 3 ↦ L (j + r) ω)) ^ 2 ∂P) / (b : ℝ))
      atTop (𝓝 (v : ℝ)) := by
    rw [hv_coe, ← integral_centered_g1_asymptoticVar hL]
    simpa [φ] using tendsto_block_secondMoment_div (m := 2) (φ := φ)
      hL.indep hL.identDistrib hL.measurable_link Measurable.of_discrete hφ_bd hmean
  let S₂ : ℕ → Ω → ℝ := fun n ω ↦
    (∑ j ∈ Finset.range (n - 4), φ (fun r : Fin 3 ↦ L (j + r) ω)) / Real.sqrt (n : ℝ)
  have hS₂_conv : MeasureTheory.TendstoInDistribution S₂ atTop Z (fun _ ↦ P) P' :=
    tendstoInDistribution_window_sum hL.indep hL.identDistrib hL.measurable_link
      Measurable.of_discrete hφ_bd hmean hv (tendsto_nat_sub_div_self 4) hZ'
  let S₁ : ℕ → Ω → ℝ := fun n ω ↦
    (randomZC1 L n ω - (50 - 18 * p + 2 * p ^ 2 - 2 * p ^ 3) * (n : ℝ)) / Real.sqrt (n : ℝ)
  have hS₁_meas (n : ℕ) : Measurable (S₁ n) :=
    ((measurable_randomZC1 hL.measurable_link n).sub measurable_const).div_const _
  have hS₂_meas (n : ℕ) : Measurable (S₂ n) :=
    (Finset.measurable_sum _ fun j _ ↦
      (Measurable.of_discrete (f := φ)).comp
        (measurable_pi_iff.mpr fun r : Fin 3 ↦ hL.measurable_link (j + r))).div_const _
  let C₀ : ℝ := 108 + 4 * |zc1MeanSlope p|
  have hdiff_bd : ∀ n ≥ 4, ∀ ω, |S₁ n ω - S₂ n ω| ≤ C₀ / Real.sqrt (n : ℝ) := by
    intro n hn ω
    dsimp only [S₁, S₂, φ]
    have hS₂_eq :
        (∑ j ∈ Finset.range (n - 4),
          ((g1 (L (j + ((0 : Fin 3) : ℕ)) ω) (L (j + ((1 : Fin 3) : ℕ)) ω)
            (L (j + ((2 : Fin 3) : ℕ)) ω) : ℝ) - zc1MeanSlope p)) =
          ∑ j ∈ Finset.range (n - 4),
            ((g1 (L j ω) (L (j + 1) ω) (L (j + 2) ω) : ℝ) - zc1MeanSlope p) :=
      Finset.sum_congr rfl fun j _ ↦ by simp
    rw [hS₂_eq, randomZC1_eq_sum_g1 L hn ω, ← zc1MeanSlope_def, ← sub_div, abs_div,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have hnum : zc1ChainReal [L 0 ω, L 1 ω] +
        (∑ j ∈ Finset.range (n - 4), (g1 (L j ω) (L (j + 1) ω) (L (j + 2) ω) : ℝ)) -
        zc1MeanSlope p * (n : ℝ) -
        ∑ j ∈ Finset.range (n - 4),
          ((g1 (L j ω) (L (j + 1) ω) (L (j + 2) ω) : ℝ) - zc1MeanSlope p) =
        zc1ChainReal [L 0 ω, L 1 ω] - 4 * zc1MeanSlope p := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_sub hn, Nat.cast_ofNat]
      ring
    rw [hnum]
    have hinit_bd : |zc1ChainReal [L 0 ω, L 1 ω]| ≤ 108 := by
      rw [← natCast_zc1Chain, abs_of_nonneg (Nat.cast_nonneg _)]
      cases L 0 ω <;> cases L 1 ω <;>
        simp only [zc1Chain_four_11, zc1Chain_four_12, zc1Chain_four_21, zc1Chain_four_22] <;>
        norm_num
    calc |zc1ChainReal [L 0 ω, L 1 ω] - 4 * zc1MeanSlope p|
        ≤ |zc1ChainReal [L 0 ω, L 1 ω]| + |4 * zc1MeanSlope p| := abs_sub _ _
      _ = |zc1ChainReal [L 0 ω, L 1 ω]| + 4 * |zc1MeanSlope p| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      _ ≤ C₀ := by dsimp only [C₀]; linarith
  have hint (n : ℕ) : Integrable (fun ω ↦ |S₁ n ω - S₂ n ω|) P := by
    by_cases hn : 4 ≤ n
    · exact Integrable.of_bound ((hS₁_meas n).sub (hS₂_meas n)).norm.aestronglyMeasurable
        (C₀ / Real.sqrt (n : ℝ)) (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          exact hdiff_bd n hn ω)
    · have hS₁_bd : ∃ B₁, ∀ ω, |S₁ n ω| ≤ B₁ := by
        refine ⟨(108 + |50 - 18 * p + 2 * p ^ 2 - 2 * p ^ 3| * (n : ℝ)) / Real.sqrt (n : ℝ),
          fun ω ↦ ?_⟩
        dsimp only [S₁]
        rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
        refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        have hlen : (randomLinks L n ω).length ≤ 1 := by simp [randomLinks_def]; omega
        have hzc_bd : |randomZC1 L n ω| ≤ 108 := by
          rw [randomZC1_def, ← natCast_zc1Chain, abs_of_nonneg (Nat.cast_nonneg _)]
          rcases hlist : randomLinks L n ω with _ | ⟨a, _ | ⟨b, tl⟩⟩
          · rw [zc1Chain_two]; norm_num
          · cases a <;>
              simp only [zc1Chain_three_1, zc1Chain_three_2] <;> norm_num
          · exfalso
            have hl := congrArg List.length hlist
            simp only [List.length_cons] at hl
            omega
        have hn_abs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
        have hmul_abs : |(50 - 18 * p + 2 * p ^ 2 - 2 * p ^ 3) * (n : ℝ)| =
            |50 - 18 * p + 2 * p ^ 2 - 2 * p ^ 3| * (n : ℝ) := by
          rw [abs_mul, hn_abs]
        calc |randomZC1 L n ω - (50 - 18 * p + 2 * p ^ 2 - 2 * p ^ 3) * (n : ℝ)|
            ≤ |randomZC1 L n ω| + |(50 - 18 * p + 2 * p ^ 2 - 2 * p ^ 3) * (n : ℝ)| := abs_sub _ _
          _ ≤ 108 + |50 - 18 * p + 2 * p ^ 2 - 2 * p ^ 3| * (n : ℝ) := by linarith
      obtain ⟨B₁, hB₁⟩ := hS₁_bd
      have hS₂_zero : ∀ ω, S₂ n ω = 0 := fun ω ↦ by
        dsimp only [S₂]
        rw [show n - 4 = 0 by omega, Finset.range_zero, Finset.sum_empty, zero_div]
      exact Integrable.of_bound ((hS₁_meas n).sub (hS₂_meas n)).norm.aestronglyMeasurable
        B₁ (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_abs, hS₂_zero, sub_zero]
          exact hB₁ ω)
  have hL1 : Tendsto (fun n ↦ ∫ ω, |S₁ n ω - S₂ n ω| ∂P) atTop (𝓝 0) := by
    have hc_tend : Tendsto (fun n : ℕ ↦ C₀ / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc_tend
      (.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 4] with n hn
    calc ∫ ω, |S₁ n ω - S₂ n ω| ∂P
        ≤ ∫ _ω, C₀ / Real.sqrt (n : ℝ) ∂P :=
          integral_mono (hint n) (integrable_const _) (hdiff_bd n hn)
      _ = C₀ / Real.sqrt (n : ℝ) := by rw [integral_const, probReal_univ, one_smul]
  exact tendstoInDistribution_of_tendsto_integral_abs_sub hS₁_meas hS₂_meas hint hL1 hZ' hS₂_conv

/-! ### Theorem 4 (`\label{t2s2}`, `L1009–1018`): Central Limit Theorem for $ZC_2(RPC_n)$ -/

/-- Nonnegativity of the asymptotic variance $\sigma_2^2(p)$ for $p \in (0, 1)$. -/
theorem zc2AsymptoticVar_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 ≤ zc2AsymptoticVar p := by
  let P := canonicalRandomPolyominoMeasure p hp0.le hp1.le
  have hL := isRandomPolyominoLinks_canonical hp0 hp1
  let φ : (Fin 4 → LinkType) → ℝ := fun u ↦ (g2 (u 0) (u 1) (u 2) (u 3) : ℝ) - zc2MeanSlope p
  have hφ_bd : ∀ x, |φ x| ≤ 75 + |zc2MeanSlope p| := fun x ↦ by
    have hg : |(g2 (x 0) (x 1) (x 2) (x 3) : ℝ)| ≤ 75 := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (g2_bounds (x 0) (x 1) (x 2) (x 3)).2
    calc |φ x| ≤ |(g2 (x 0) (x 1) (x 2) (x 3) : ℝ)| + |zc2MeanSlope p| := abs_sub _ _
      _ ≤ 75 + |zc2MeanSlope p| := by linarith
  have hmean : ∫ ω, φ (fun r : Fin 4 ↦ canonicalLinkSeq (0 + r) ω) ∂P = 0 := by
    have hg_int : Integrable (fun ω ↦
        (g2 (canonicalLinkSeq 0 ω) (canonicalLinkSeq 1 ω)
          (canonicalLinkSeq 2 ω) (canonicalLinkSeq 3 ω) : ℝ)) P :=
      Integrable.of_bound
        ((Measurable.of_discrete (f := fun u : Fin 4 → LinkType ↦
          (g2 (u 0) (u 1) (u 2) (u 3) : ℝ))).comp
          (measurable_pi_iff.mpr fun r : Fin 4 ↦ hL.measurable_link r)).aestronglyMeasurable
        75 (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast (g2_bounds (canonicalLinkSeq 0 ω) (canonicalLinkSeq 1 ω)
            (canonicalLinkSeq 2 ω) (canonicalLinkSeq 3 ω)).2)
    have hrew_g : (fun ω ↦ φ (fun r : Fin 4 ↦ canonicalLinkSeq (0 + r) ω)) =
        fun ω ↦ (g2 (canonicalLinkSeq 0 ω) (canonicalLinkSeq 1 ω)
          (canonicalLinkSeq 2 ω) (canonicalLinkSeq 3 ω) : ℝ) - zc2MeanSlope p := by
      ext ω; dsimp only [φ]; simp
    rw [hrew_g, integral_sub hg_int (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_g2_window hL, sub_self]
  have hlim := tendsto_block_secondMoment_div (m := 3) (φ := φ)
    hL.indep hL.identDistrib hL.measurable_link Measurable.of_discrete hφ_bd hmean
  have hlim_eq :
      (∫ ω, φ (fun r : Fin 4 ↦ canonicalLinkSeq (0 + r) ω) *
        (φ (fun r : Fin 4 ↦ canonicalLinkSeq (0 + r) ω) +
          2 * ∑ r ∈ Finset.Icc 1 3,
            φ (fun s : Fin 4 ↦ canonicalLinkSeq (r + s) ω)) ∂P) =
      zc2AsymptoticVar p := by
    simpa [φ] using integral_centered_g2_asymptoticVar hL
  rw [hlim_eq] at hlim
  exact ge_of_tendsto' hlim fun b ↦
    div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- **Theorem 4** (`\label{t2s2}`, repaired): asymptotic normality of $ZC_2(RPC_n)$,
$$\frac{ZC_2(RPC_n) - (75 - 20p - 8p^2 + 2p^3 - p^4)n}{\sqrt{n}} \xrightarrow{d}
  \mathcal{N}\!\left(0,\, p(1 - p)(400 + 704p - 78p^2 + 53p^3 + 93p^4 - 23p^5 + 7p^6)\right).$$ -/
theorem tendstoInDistribution_randomZC2_norm {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {p : ℝ} {L : ℕ → Ω → LinkType}
    (hL : IsRandomPolyominoLinks P p L) {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (ProbabilityTheory.gaussianReal 0
        (Real.toNNReal
          (p * (1 - p) * (400 + 704 * p - 78 * p ^ 2 + 53 * p ^ 3 + 93 * p ^ 4 - 23 * p ^ 5 +
            7 * p ^ 6))))
      P') :
    MeasureTheory.TendstoInDistribution
      (fun n ω ↦ (randomZC2 L n ω - (75 - 20 * p - 8 * p ^ 2 + 2 * p ^ 3 - p ^ 4) * (n : ℝ)) /
        Real.sqrt (n : ℝ))
      atTop Z (fun _ ↦ P) P' := by
  let v : ℝ≥0 := Real.toNNReal (zc2AsymptoticVar p)
  have hv_coe : (v : ℝ) = zc2AsymptoticVar p :=
    Real.coe_toNNReal _ (zc2AsymptoticVar_nonneg hL.prob_one_pos hL.prob_one_lt_one)
  have hZ' : HasLaw Z (ProbabilityTheory.gaussianReal 0 v) P' := by
    simpa [v, zc2AsymptoticVar_def] using hZ
  let φ : (Fin 4 → LinkType) → ℝ := fun u ↦ (g2 (u 0) (u 1) (u 2) (u 3) : ℝ) - zc2MeanSlope p
  have hφ_bd : ∀ x, |φ x| ≤ 75 + |zc2MeanSlope p| := fun x ↦ by
    have hg : |(g2 (x 0) (x 1) (x 2) (x 3) : ℝ)| ≤ 75 := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (g2_bounds (x 0) (x 1) (x 2) (x 3)).2
    calc |φ x| ≤ |(g2 (x 0) (x 1) (x 2) (x 3) : ℝ)| + |zc2MeanSlope p| := abs_sub _ _
      _ ≤ 75 + |zc2MeanSlope p| := by linarith
  have hmean : ∫ ω, φ (fun r : Fin 4 ↦ L (0 + r) ω) ∂P = 0 := by
    have hg_int : Integrable (fun ω ↦ (g2 (L 0 ω) (L 1 ω) (L 2 ω) (L 3 ω) : ℝ)) P :=
      Integrable.of_bound
        ((Measurable.of_discrete (f := fun u : Fin 4 → LinkType ↦
          (g2 (u 0) (u 1) (u 2) (u 3) : ℝ))).comp
          (measurable_pi_iff.mpr fun r : Fin 4 ↦ hL.measurable_link r)).aestronglyMeasurable
        75 (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast (g2_bounds (L 0 ω) (L 1 ω) (L 2 ω) (L 3 ω)).2)
    have hrew_g : (fun ω ↦ φ (fun r : Fin 4 ↦ L (0 + r) ω)) =
        fun ω ↦ (g2 (L 0 ω) (L 1 ω) (L 2 ω) (L 3 ω) : ℝ) - zc2MeanSlope p := by
      ext ω; dsimp only [φ]; simp
    rw [hrew_g, integral_sub hg_int (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_g2_window hL, sub_self]
  have hv : Tendsto (fun b : ℕ ↦
      (∫ ω, (∑ j ∈ Finset.range b, φ (fun r : Fin 4 ↦ L (j + r) ω)) ^ 2 ∂P) / (b : ℝ))
      atTop (𝓝 (v : ℝ)) := by
    rw [hv_coe, ← integral_centered_g2_asymptoticVar hL]
    simpa [φ] using tendsto_block_secondMoment_div (m := 3) (φ := φ)
      hL.indep hL.identDistrib hL.measurable_link Measurable.of_discrete hφ_bd hmean
  let S₂ : ℕ → Ω → ℝ := fun n ω ↦
    (∑ j ∈ Finset.range (n - 5), φ (fun r : Fin 4 ↦ L (j + r) ω)) / Real.sqrt (n : ℝ)
  have hS₂_conv : MeasureTheory.TendstoInDistribution S₂ atTop Z (fun _ ↦ P) P' :=
    tendstoInDistribution_window_sum hL.indep hL.identDistrib hL.measurable_link
      Measurable.of_discrete hφ_bd hmean hv (tendsto_nat_sub_div_self 5) hZ'
  let S₁ : ℕ → Ω → ℝ := fun n ω ↦
    (randomZC2 L n ω - (75 - 20 * p - 8 * p ^ 2 + 2 * p ^ 3 - p ^ 4) * (n : ℝ)) /
      Real.sqrt (n : ℝ)
  have hS₁_meas (n : ℕ) : Measurable (S₁ n) :=
    ((measurable_randomZC2 hL.measurable_link n).sub measurable_const).div_const _
  have hS₂_meas (n : ℕ) : Measurable (S₂ n) :=
    (Finset.measurable_sum _ fun j _ ↦
      (Measurable.of_discrete (f := φ)).comp
        (measurable_pi_iff.mpr fun r : Fin 4 ↦ hL.measurable_link (j + r))).div_const _
  let C₀ : ℝ := 216 + 5 * |zc2MeanSlope p|
  have hdiff_bd : ∀ n ≥ 5, ∀ ω, |S₁ n ω - S₂ n ω| ≤ C₀ / Real.sqrt (n : ℝ) := by
    intro n hn ω
    dsimp only [S₁, S₂, φ]
    have hS₂_eq :
        (∑ j ∈ Finset.range (n - 5),
          ((g2 (L (j + ((0 : Fin 4) : ℕ)) ω) (L (j + ((1 : Fin 4) : ℕ)) ω)
            (L (j + ((2 : Fin 4) : ℕ)) ω) (L (j + ((3 : Fin 4) : ℕ)) ω) : ℝ) -
            zc2MeanSlope p)) =
          ∑ j ∈ Finset.range (n - 5),
            ((g2 (L j ω) (L (j + 1) ω) (L (j + 2) ω) (L (j + 3) ω) : ℝ) - zc2MeanSlope p) :=
      Finset.sum_congr rfl fun j _ ↦ by simp
    rw [hS₂_eq, randomZC2_eq_sum_g2 L hn ω, ← zc2MeanSlope_def, ← sub_div, abs_div,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have hnum : zc2ChainReal [L 0 ω, L 1 ω, L 2 ω] +
        (∑ j ∈ Finset.range (n - 5),
          (g2 (L j ω) (L (j + 1) ω) (L (j + 2) ω) (L (j + 3) ω) : ℝ)) -
        zc2MeanSlope p * (n : ℝ) -
        ∑ j ∈ Finset.range (n - 5),
          ((g2 (L j ω) (L (j + 1) ω) (L (j + 2) ω) (L (j + 3) ω) : ℝ) - zc2MeanSlope p) =
        zc2ChainReal [L 0 ω, L 1 ω, L 2 ω] - 5 * zc2MeanSlope p := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_sub hn, Nat.cast_ofNat]
      ring
    rw [hnum]
    have hinit_bd : |zc2ChainReal [L 0 ω, L 1 ω, L 2 ω]| ≤ 216 := by
      rw [← natCast_zc2Chain, abs_of_nonneg (Nat.cast_nonneg _)]
      cases L 0 ω <;> cases L 1 ω <;> cases L 2 ω <;>
        simp only [zc2Chain_five_111, zc2Chain_five_112, zc2Chain_five_121, zc2Chain_five_122,
          zc2Chain_five_211, zc2Chain_five_212, zc2Chain_five_221, zc2Chain_five_222] <;>
        norm_num
    calc |zc2ChainReal [L 0 ω, L 1 ω, L 2 ω] - 5 * zc2MeanSlope p|
        ≤ |zc2ChainReal [L 0 ω, L 1 ω, L 2 ω]| + |5 * zc2MeanSlope p| := abs_sub _ _
      _ = |zc2ChainReal [L 0 ω, L 1 ω, L 2 ω]| + 5 * |zc2MeanSlope p| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
      _ ≤ C₀ := by dsimp only [C₀]; linarith
  have hint (n : ℕ) : Integrable (fun ω ↦ |S₁ n ω - S₂ n ω|) P := by
    by_cases hn : 5 ≤ n
    · exact Integrable.of_bound ((hS₁_meas n).sub (hS₂_meas n)).norm.aestronglyMeasurable
        (C₀ / Real.sqrt (n : ℝ)) (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          exact hdiff_bd n hn ω)
    · have hS₁_bd : ∃ B₁, ∀ ω, |S₁ n ω| ≤ B₁ := by
        refine ⟨(144 + |75 - 20 * p - 8 * p ^ 2 + 2 * p ^ 3 - p ^ 4| * (n : ℝ)) / Real.sqrt (n : ℝ),
          fun ω ↦ ?_⟩
        dsimp only [S₁]
        rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
        refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        have hlen : (randomLinks L n ω).length ≤ 2 := by simp [randomLinks_def]; omega
        have hzc_bd : |randomZC2 L n ω| ≤ 144 := by
          rw [randomZC2_def, ← natCast_zc2Chain, abs_of_nonneg (Nat.cast_nonneg _)]
          rcases hlist : randomLinks L n ω with _ | ⟨a, _ | ⟨b, _ | tl⟩⟩
          · rw [zc2Chain_two]; norm_num
          · cases a <;>
              simp only [zc2Chain_three_1, zc2Chain_three_2] <;> norm_num
          · cases a <;> cases b <;>
              simp only [zc2Chain_four_11, zc2Chain_four_12,
                zc2Chain_four_21, zc2Chain_four_22] <;> norm_num
          · exfalso
            have hl := congrArg List.length hlist
            simp only [List.length_cons] at hl
            omega
        have hn_abs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
        have hmul_abs : |(75 - 20 * p - 8 * p ^ 2 + 2 * p ^ 3 - p ^ 4) * (n : ℝ)| =
            |75 - 20 * p - 8 * p ^ 2 + 2 * p ^ 3 - p ^ 4| * (n : ℝ) := by
          rw [abs_mul, hn_abs]
        calc |randomZC2 L n ω - (75 - 20 * p - 8 * p ^ 2 + 2 * p ^ 3 - p ^ 4) * (n : ℝ)|
            ≤ |randomZC2 L n ω| +
                |(75 - 20 * p - 8 * p ^ 2 + 2 * p ^ 3 - p ^ 4) * (n : ℝ)| := abs_sub _ _
          _ ≤ 144 + |75 - 20 * p - 8 * p ^ 2 + 2 * p ^ 3 - p ^ 4| * (n : ℝ) := by linarith
      obtain ⟨B₁, hB₁⟩ := hS₁_bd
      have hS₂_zero : ∀ ω, S₂ n ω = 0 := fun ω ↦ by
        dsimp only [S₂]
        rw [show n - 5 = 0 by omega, Finset.range_zero, Finset.sum_empty, zero_div]
      exact Integrable.of_bound ((hS₁_meas n).sub (hS₂_meas n)).norm.aestronglyMeasurable
        B₁ (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_abs, hS₂_zero, sub_zero]
          exact hB₁ ω)
  have hL1 : Tendsto (fun n ↦ ∫ ω, |S₁ n ω - S₂ n ω| ∂P) atTop (𝓝 0) := by
    have hc_tend : Tendsto (fun n : ℕ ↦ C₀ / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc_tend
      (.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 5] with n hn
    calc ∫ ω, |S₁ n ω - S₂ n ω| ∂P
        ≤ ∫ _ω, C₀ / Real.sqrt (n : ℝ) ∂P :=
          integral_mono (hint n) (integrable_const _) (hdiff_bd n hn)
      _ = C₀ / Real.sqrt (n : ℝ) := by rw [integral_const, probReal_univ, one_smul]
  exact tendstoInDistribution_of_tendsto_integral_abs_sub hS₁_meas hS₂_meas hint hL1 hZ' hS₂_conv

/-! ### Errata Counterexamples for Theorem `\label{t2s2}` (`L1009–1018`) -/

/-- Verbatim printed asymptotic variance polynomial for Theorem `\label{t2s2}`
(`arXiv:2405.12389v1`, `L1017`). -/
def printedZC2AsymptoticVar (p : ℝ) : ℝ :=
  11250 - 6796 * p + 2176 * p ^ 2 - 3690 * p ^ 3 + 1820 * p ^ 4 - 152 * p ^ 5

theorem printedZC2AsymptoticVar_def (p : ℝ) :
    printedZC2AsymptoticVar p =
      11250 - 6796 * p + 2176 * p ^ 2 - 3690 * p ^ 3 + 1820 * p ^ 4 - 152 * p ^ 5 := by
  unfold printedZC2AsymptoticVar; rfl

/-- Erratum counterexample for Theorem `\label{t2s2}`: at $p = 0$, the exact asymptotic variance
vanishes (`0`), whereas the printed polynomial equals `11250`. -/
theorem zc2AsymptoticVar_ne_printed_at_zero :
    zc2AsymptoticVar 0 ≠ printedZC2AsymptoticVar 0 := by
  norm_num [zc2AsymptoticVar_def, printedZC2AsymptoticVar_def]

/-- Erratum counterexample for Theorem `\label{t2s2}`: at $p = 1$, the exact asymptotic variance
vanishes (`0`), whereas the printed polynomial equals `4608`. -/
theorem zc2AsymptoticVar_ne_printed_at_one :
    zc2AsymptoticVar 1 ≠ printedZC2AsymptoticVar 1 := by
  norm_num [zc2AsymptoticVar_def, printedZC2AsymptoticVar_def]

/-- Erratum counterexample for Theorem `\label{t2s2}`: at $p = 1/2$, the exact asymptotic variance
is `47637/256`, whereas the printed polynomial evaluates to `32175/4`. -/
theorem zc2AsymptoticVar_ne_printed_at_half :
    zc2AsymptoticVar (1 / 2) ≠ printedZC2AsymptoticVar (1 / 2) := by
  norm_num [zc2AsymptoticVar_def, printedZC2AsymptoticVar_def]

/-- Erratum counterexample for Theorem `\label{t2s2}`: at $p = 1/3$, the printed centering slope
`printedZC2MeanSlope (1 / 3) = 5456 / 81` differs from the true SLLN limit `5468 / 81`, so the
normalized sequence cannot converge in distribution to any Gaussian random variable. -/
theorem not_tendstoInDistribution_randomZC2_printed {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (v : ℝ≥0) {Z : Ω' → ℝ}
    (hZ : HasLaw Z (ProbabilityTheory.gaussianReal 0 v) P') :
    ¬ MeasureTheory.TendstoInDistribution
      (fun n ω ↦
        (randomZC2 canonicalLinkSeq n ω - printedZC2MeanSlope (1 / 3) * (n : ℝ)) /
          Real.sqrt (n : ℝ))
      atTop Z
      (fun _ ↦ canonicalRandomPolyominoMeasure (1 / 3) (by norm_num) (by norm_num))
      P' := by
  intro hconv
  let P := canonicalRandomPolyominoMeasure (1 / 3) (by norm_num) (by norm_num)
  have hL := isRandomPolyominoLinks_canonical (p := 1 / 3) (by norm_num) (by norm_num)
  have hslln := ae_tendsto_randomZC2_div_n hL
  let T : ℕ → _ → ℝ := fun n ω ↦
    (randomZC2 canonicalLinkSeq n ω - printedZC2MeanSlope (1 / 3) * (n : ℝ)) /
      Real.sqrt (n : ℝ)
  have hT_meas (n : ℕ) : Measurable (T n) :=
    ((measurable_randomZC2 hL.measurable_link n).sub measurable_const).div_const _
  let q : ℝ := zc2MeanSlope (1 / 3) - printedZC2MeanSlope (1 / 3)
  have hq_pos : 0 < q := by norm_num [q, zc2MeanSlope_def, printedZC2MeanSlope_def]
  let g : ℝ → ℝ := fun x ↦ max 0 (min 1 (x - 1))
  have hg_cont : Continuous g :=
    continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))
  have hg_bd : ∀ x, |g x| ≤ 1 := fun x ↦ by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (by norm_num) (min_le_left _ _)
  let f : BoundedContinuousFunction ℝ ℝ := ⟨⟨g, hg_cont⟩, 2, fun x y ↦ by
    have h1 := hg_bd x
    have h2 := hg_bd y
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (by linarith)⟩
  have hf_int_lim :
      Tendsto (fun n ↦ ∫ ω, f (T n ω) ∂P) atTop
        (𝓝 (∫ x, f x ∂(ProbabilityTheory.gaussianReal 0 v))) := by
    have hiff := (MeasureTheory.tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun n ↦ (hT_meas n).aemeasurable) hZ.aemeasurable).mp hconv f
    have hZ_int : ∫ ω', f (Z ω') ∂P' = ∫ x, f x ∂(ProbabilityTheory.gaussianReal 0 v) := by
      rw [← hZ.map_eq, integral_map hZ.aemeasurable f.continuous.aestronglyMeasurable]
    change Tendsto (fun n ↦ ∫ ω, f (T n ω) ∂P) atTop (𝓝 (∫ ω', f (Z ω') ∂P')) at hiff
    rwa [hZ_int] at hiff
  have hT_ae_atTop : ∀ᵐ ω ∂P, Tendsto (fun n ↦ T n ω) atTop atTop := by
    filter_upwards [hslln] with ω hω
    have hsub : Tendsto (fun n : ℕ ↦ randomZC2 canonicalLinkSeq n ω / (n : ℝ) -
        printedZC2MeanSlope (1 / 3)) atTop (𝓝 q) := by
      simpa [q] using hω.sub_const (printedZC2MeanSlope (1 / 3))
    have hmul := Tendsto.pos_mul_atTop hq_pos hsub
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) :=
      Real.sq_sqrt (Nat.cast_nonneg _)
    dsimp only [T, Function.comp_def]
    field_simp [hsqrt_pos.ne']
    rw [hsq]
    ring
  have hf_ae_one : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f (T n ω)) atTop (𝓝 1) := by
    filter_upwards [hT_ae_atTop] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_atTop.mp hω) 2] with n hn
    have hf0 : f (T n ω) = max 0 (min 1 (T n ω - 1)) := rfl
    rw [hf0, min_eq_left (by linarith), max_eq_right (by norm_num)]
  have hf_dom_lim : Tendsto (fun n ↦ ∫ ω, f (T n ω) ∂P) atTop (𝓝 1) := by
    have h1 : (1 : ℝ) = ∫ _ω, (1 : ℝ) ∂P := by
      rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
    rw [h1]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (f.continuous.measurable.comp (hT_meas n)).aestronglyMeasurable)
      (integrable_const _)
      (fun n ↦ .of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hg_bd (T n ω)) hf_ae_one
  have hZ_int_one : ∫ x, f x ∂(ProbabilityTheory.gaussianReal 0 v) = 1 :=
    tendsto_nhds_unique hf_int_lim hf_dom_lim
  have hsymm :
      (∫ x, f x ∂(ProbabilityTheory.gaussianReal 0 v)) =
        ∫ x, f (-x) ∂(ProbabilityTheory.gaussianReal 0 v) := by
    have hmap : Measure.map Neg.neg (ProbabilityTheory.gaussianReal 0 v) =
        ProbabilityTheory.gaussianReal 0 v := by
      simpa using (ProbabilityTheory.gaussianReal_map_neg (μ := (0 : ℝ)) (v := v))
    conv_lhs => rw [← hmap]
    exact integral_map measurable_neg.aemeasurable f.continuous.aestronglyMeasurable
  have hZ_int_le : ∫ x, f x ∂(ProbabilityTheory.gaussianReal 0 v) ≤ 1 / 2 := by
    have hint_f : Integrable (fun x ↦ f x) (ProbabilityTheory.gaussianReal 0 v) :=
      Integrable.of_bound f.continuous.aestronglyMeasurable 1
        (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hg_bd x)
    have hint_neg : Integrable (fun x ↦ f (-x)) (ProbabilityTheory.gaussianReal 0 v) :=
      Integrable.of_bound (f.continuous.comp continuous_neg).aestronglyMeasurable 1
        (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hg_bd (-x))
    have havg : ∫ x, (f x + f (-x)) ∂(ProbabilityTheory.gaussianReal 0 v) =
        2 * ∫ x, f x ∂(ProbabilityTheory.gaussianReal 0 v) := by
      rw [integral_add hint_f hint_neg]
      linarith [hsymm]
    have hsum_le : ∀ x : ℝ, f x + f (-x) ≤ 1 := fun x ↦ by
      have hfx : f x = max 0 (min 1 (x - 1)) := rfl
      have hfnx : f (-x) = max 0 (min 1 (-x - 1)) := rfl
      rw [hfx, hfnx]
      rcases le_total x 1 with hx1 | hx1
      · have : max 0 (min 1 (x - 1)) = 0 := max_eq_left (min_le_of_right_le (by linarith))
        rw [this, zero_add]
        exact max_le (by norm_num) (min_le_left _ _)
      · have : max 0 (min 1 (-x - 1)) = 0 := max_eq_left (min_le_of_right_le (by linarith))
        rw [this, add_zero]
        exact max_le (by norm_num) (min_le_left _ _)
    have h1_int : ∫ x, (f x + f (-x)) ∂(ProbabilityTheory.gaussianReal 0 v) ≤ 1 := by
      calc ∫ x, (f x + f (-x)) ∂(ProbabilityTheory.gaussianReal 0 v)
          ≤ ∫ _x, (1 : ℝ) ∂(ProbabilityTheory.gaussianReal 0 v) :=
            integral_mono (hint_f.add hint_neg) (integrable_const _) hsum_le
        _ = 1 := by rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
    linarith
  linarith

end Papers.arxiv_2405_12389
