module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Hoang-Chau Luong, Boris S.
   Mordukhovich, Dat Ba Tran, "Fundamental Convergence Analysis of Sharpness-Aware
   Minimization", arXiv:2401.08060, https://arxiv.org/abs/2401.08060. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_08060/README.md.
-/

public import Papers.arxiv_2401_08060.Algorithms
public import Papers.arxiv_2401_08060.DescentConvergence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Convergence of Relative-Error IGD, Unnormalized SAM, and Extragradient

Convergence analysis for Inexact Gradient Descent with relative errors (`IGDr`), Unnormalized
Sharpness-Aware Minimization (`USAM`), and the Extragradient (`EG`) method from Section 4,
Appendices C.3–C.4, and Remark E.4 of `arXiv:2401.08060` (*Fundamental Convergence Analysis of
Sharpness-Aware Minimization* by Pham Duy Khanh, Hoang-Chau Luong, Boris S. Mordukhovich, and
Dat Ba Tran), proved under standard Lean axioms.

## Main declarations

- **Relative-error IGD (`Theorem 4.1`, `Appendix C.3`)**:
  - `Papers.arxiv_2401_08060.theorem_4_1`
- **Repaired USAM and Extragradient convergence (`Theorem 4.2`, `Appendix C.4`)**:
  - `Papers.arxiv_2401_08060.theorem_4_2_usam`
  - `Papers.arxiv_2401_08060.theorem_4_2_eg`
- **Counterexample to unpatched Theorem 4.2 (`README.md#formalization-notes`)**:
  - `Papers.arxiv_2401_08060.exists_theorem_4_2_descentCondition_counterexample`
- **Non-vacuity and strict-generality witnesses (`Remark E.4`)**:
  - `Papers.arxiv_2401_08060.theorem_4_1_and_4_2_nonvacuity_witness`
  - `Papers.arxiv_2401_08060.remark_e_4_strict_generality_witness`

## Source correspondence

- `neurips_2024.tex` (`arXiv:2401.08060`):
  - Section 4 and Appendix C.3:
    `theorem_4_1`.
  - Section 4 and Appendix C.4:
    `theorem_4_2_usam`, `theorem_4_2_eg`, `exists_theorem_4_2_descentCondition_counterexample`.
  - Appendix E Remark E.4:
    `theorem_4_1_and_4_2_nonvacuity_witness`, `remark_e_4_strict_generality_witness`.

## Formalization Notes

- Theorem 4.2 states `SatisfiesDescentCondition L f`, whereas its
  proof in Appendix C.4 requires global `L`-Lipschitz continuity of
  `∇ f` (`IsC1LipschitzGrad L f`). The repaired statements are proved in `theorem_4_2_usam` and
  `theorem_4_2_eg`, and the original statement under `SatisfiesDescentCondition L f` alone is
  refuted by `exists_theorem_4_2_descentCondition_counterexample` (see
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2401_08060

open Filter Set
open scoped Topology RealInnerProductSpace Gradient

private abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Auxiliary lemmas for relative-error descent and antitone sequences -/

private lemma antitone_ge_of_succ_le {u : ℕ → ℝ} {N : ℕ}
    (hstep : ∀ k ≥ N, u (k + 1) ≤ u k) {j k : ℕ} (hj : N ≤ j) (hjk : j ≤ k) :
    u k ≤ u j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
  clear hjk
  induction m with
  | zero => simp
  | succ m ih =>
    exact (Nat.add_assoc j m 1 ▸ hstep (j + m) (hj.trans (Nat.le_add_right j m))).trans ih

private lemma exists_lower_bound_of_antitone_not_tendsto_atBot {u : ℕ → ℝ} {N : ℕ}
    (hanti : ∀ k ≥ N, u (k + 1) ≤ u k) (hnot : ¬ Tendsto u atTop atBot) :
    ∃ m : ℝ, ∀ k ≥ N, m ≤ u k := by
  by_contra hnb
  push Not at hnb
  apply hnot
  refine Filter.tendsto_atTop_atBot.2 fun M ↦ ?_
  obtain ⟨k₀, hk₀N, hk₀lt⟩ := hnb M
  exact ⟨k₀, fun k hk ↦ (antitone_ge_of_succ_le hanti hk₀N hk).trans hk₀lt.le⟩

private lemma tendsto_and_le_of_antitone_clusterPt {n : ℕ} {f : Rn n → ℝ} (hf : Continuous f)
    {x : ℕ → Rn n} {xBar : Rn n} (hxBar : MapClusterPt xBar atTop x) {N : ℕ}
    (hanti : ∀ k ≥ N, f (x (k + 1)) ≤ f (x k)) :
    (∀ k ≥ N, f xBar ≤ f (x k)) ∧ Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xBar)) := by
  have hf_freq : ∀ U ∈ 𝓝 (f xBar), ∃ᶠ k in atTop, f (x k) ∈ U := fun U hU ↦
    hxBar.frequently (hf.continuousAt.preimage_mem_nhds hU)
  have hge : ∀ k ≥ N, f xBar ≤ f (x k) := fun k hk ↦ by
    by_contra hlt
    push Not at hlt
    obtain ⟨m, hmk, hmgt⟩ := Filter.frequently_atTop.1
      (hf_freq (Ioi (f (x k))) (Ioi_mem_nhds hlt)) k
    linarith [antitone_ge_of_succ_le (u := fun j ↦ f (x j)) hanti hk hmk, mem_Ioi.1 hmgt]
  refine ⟨hge, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨K, hKN, hKlt⟩ := Filter.frequently_atTop.1
    (hf_freq (Iio (f xBar + ε)) (Iio_mem_nhds (lt_add_of_pos_right (f xBar) hε))) N
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hge k (hKN.trans hk)))]
  linarith [antitone_ge_of_succ_le (u := fun j ↦ f (x j)) hanti hKN hk, mem_Iio.1 hKlt]

private lemma igdr_norm_bounds {n : ℕ} {ν : ℝ} {v w : Rn n}
    (hrel : ‖w - v‖ ≤ ν * ‖v‖) :
    ‖w‖ ^ 2 ≤ -(1 - ν ^ 2) * ‖v‖ ^ 2 + 2 * ⟪v, w⟫ ∧
      ⟪v, w⟫ ≤ (1 + ν) * ‖v‖ ^ 2 ∧
      (1 - ν) * ‖v‖ ^ 2 ≤ ⟪v, w⟫ ∧
      (1 - ν) * ‖v‖ ≤ ‖w‖ ∧
      ‖w‖ ≤ (1 + ν) * ‖v‖ := by
  have hdiff_sq : ‖w - v‖ ^ 2 ≤ (ν * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hrel 2
  have hsq_id : ‖w - v‖ ^ 2 = ‖w‖ ^ 2 - 2 * ⟪w, v⟫ + ‖v‖ ^ 2 := norm_sub_sq_real w v
  have hinner_cs : |⟪v, w - v⟫| ≤ ‖v‖ * ‖w - v‖ := abs_real_inner_le_norm v (w - v)
  have hinner_mul : ‖v‖ * ‖w - v‖ ≤ ν * ‖v‖ ^ 2 := by
    calc ‖v‖ * ‖w - v‖ ≤ ‖v‖ * (ν * ‖v‖) := mul_le_mul_of_nonneg_left hrel (norm_nonneg v)
      _ = ν * ‖v‖ ^ 2 := by ring
  have hinner_split : ⟪v, w⟫ = ⟪v, w - v⟫ + ‖v‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
  have hnorm_tri_up : ‖w‖ ≤ ‖v‖ + ‖w - v‖ := by
    calc ‖w‖ = ‖v + (w - v)‖ := by abel_nf
      _ ≤ ‖v‖ + ‖w - v‖ := norm_add_le _ _
  have hnorm_tri_lo : ‖v‖ - ‖w‖ ≤ ‖w - v‖ := by
    rw [norm_sub_rev]
    exact norm_sub_norm_le v w
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [real_inner_comm] at hsq_id
    nlinarith
  · linarith [(abs_le.1 hinner_cs).2]
  · linarith [(abs_le.1 hinner_cs).1]
  · linarith
  · linarith

private lemma igdr_step_descent {n : ℕ} {L ν δ : ℝ} {f : Rn n → ℝ} {t : ℕ → ℝ} {x g : ℕ → Rn n}
    (hf : SatisfiesDescentCondition L f) (hseq : IsIGDrSeq f ν t x g)
    {k : ℕ} (htk : t k ≤ (2 - 2 * ν - δ) / (L * (1 + ν) ^ 2)) :
    (δ / 2) * t k * ‖gradient f (x k)‖ ^ 2 ≤ f (x k) - f (x (k + 1)) := by
  rcases isIGDrSeq_iff.1 hseq with ⟨hν_nn, ht_nn, hstep, herr⟩
  have hL : 0 < L := hf.pos
  have h1ν_pos : 0 < 1 + ν := by linarith
  have hLν_pos : 0 < L * (1 + ν) ^ 2 := by positivity
  have htk_nn : 0 ≤ t k := ht_nn k
  have htk_mul : L * t k * (1 + ν) ^ 2 ≤ 2 - 2 * ν - δ := by
    have h1 := (le_div_iff₀ hLν_pos).1 htk
    linarith
  obtain ⟨hg_sq, hinner_up, hinner_lo, _, _⟩ := igdr_norm_bounds (herr k)
  have hdesc := hf.apply_le (x k) (x (k + 1))
  have hdiff : x (k + 1) - x k = -(t k • g k) := by rw [hstep k]; abel
  rw [hdiff, inner_neg_right, inner_smul_right, norm_neg, norm_smul,
    Real.norm_of_nonneg htk_nn, mul_pow] at hdesc
  have h1 : (L / 2) * (t k ^ 2 * ‖g k‖ ^ 2) ≤
      L * t k ^ 2 * ⟪gradient f (x k), g k⟫ -
        (L * t k ^ 2 * (1 - ν ^ 2) / 2) * ‖gradient f (x k)‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hg_sq (by positivity : 0 ≤ (L / 2) * t k ^ 2)
    linarith
  have h2 : -(t k * ⟪gradient f (x k), g k⟫) ≤ -t k * (1 - ν) * ‖gradient f (x k)‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hinner_lo htk_nn]
  have h3 : L * t k ^ 2 * ⟪gradient f (x k), g k⟫ ≤
      L * t k ^ 2 * (1 + ν) * ‖gradient f (x k)‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hinner_up (by positivity : 0 ≤ L * t k ^ 2)]
  have hquad : f (x (k + 1)) ≤
      f (x k) - (t k / 2) * (2 - 2 * ν - L * t k * (1 + ν) ^ 2) * ‖gradient f (x k)‖ ^ 2 := by
    linarith
  have hcoef : (δ / 2) * t k * ‖gradient f (x k)‖ ^ 2 ≤
      (t k / 2) * (2 - 2 * ν - L * t k * (1 + ν) ^ 2) * ‖gradient f (x k)‖ ^ 2 := by
    have hcoeff : δ ≤ 2 - 2 * ν - L * t k * (1 + ν) ^ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcoeff (by positivity : 0 ≤ t k / 2))
      (sq_nonneg ‖gradient f (x k)‖)
    linarith
  linarith

private lemma eventually_bddAbove_of_nonneg {u : ℕ → ℝ} (hu_nn : ∀ k, 0 ≤ u k)
    {M : ℝ} (hle : ∀ᶠ k in atTop, u k ≤ M) : BddAbove (Set.range u) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hle
  refine ⟨max M (∑ i ∈ Finset.range N, u i), ?_⟩
  rintro _ ⟨k, rfl⟩
  by_cases hk : N ≤ k
  · exact (hN k hk).trans (le_max_left _ _)
  · push Not at hk
    exact (Finset.single_le_sum (fun i _ ↦ hu_nn i) (Finset.mem_range.2 hk)).trans
      (le_max_right _ _)

/-! ### Theorem 4.1: Convergence analysis of relative-error IGDr -/

/-- **Theorem 4.1**: Convergence dichotomy for Inexact Gradient Descent with relative errors
(`IGDr`) under the `L`-descent condition, relative error `ν ∈ [0, 1)`, nonsummable step sizes
`t`, and eventual bound `t k ≤ (2 - 2 * ν - δ) / (L * (1 + ν) ^ 2)` (`δ > 0`). Either
`f (x k) → -∞`, or all five assertions (i)–(v) hold: stationarity of accumulation points,
eventual monotone convergence of objective values, full gradient convergence when `f ∈ C^{1, L}`,
iterate convergence under `HasKLPropertyAt`, and finite termination or linear/sublinear rates
under a power KL profile when step sizes are bounded away from `0`. -/
theorem theorem_4_1 {n : ℕ} {L ν δ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {t : ℕ → ℝ}
    {x g : ℕ → EuclideanSpace ℝ (Fin n)} (hf : SatisfiesDescentCondition L f)
    (hseq : IsIGDrSeq f ν t x g) (hν : ν ∈ Ico (0 : ℝ) 1) (ht_div : ¬ Summable t)
    (hδ : 0 < δ) (ht_le : ∀ᶠ k in atTop, t k ≤ (2 - 2 * ν - δ) / (L * (1 + ν) ^ 2)) :
    Tendsto (fun k ↦ f (x k)) atTop atBot ∨
      (HasStationaryClusterPts f x ∧
        (∀ xBar, MapClusterPt xBar atTop x →
          (∀ᶠ k in atTop, f (x (k + 1)) ≤ f (x k)) ∧
          (∀ᶠ k in atTop, f xBar ≤ f (x k)) ∧
          Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xBar))) ∧
        (IsC1LipschitzGrad L f → HasTendstoZeroGrad f x) ∧
        (∀ xBar, MapClusterPt xBar atTop x → HasKLPropertyAt f xBar →
          Tendsto x atTop (𝓝 xBar)) ∧
        (∀ xBar η M q tBar, 0 < M → q ∈ Ioo (0 : ℝ) 1 →
          MapClusterPt xBar atTop x →
          SatisfiesKLAtWith f xBar η (klPowerProfile M q) →
          0 < tBar → (∀ᶠ k in atTop, tBar ≤ t k) →
          (∃ k₀, ∀ k ≥ k₀, x k = xBar ∧ IsStationaryPoint f xBar) ∨
            ((q ∈ Ioc (0 : ℝ) (1 / 2) →
                Optimization.ConvergesRLinearlyTo x xBar ∧
                Optimization.ConvergesRLinearlyTo (fun k ↦ f (x k)) (f xBar) ∧
                Optimization.ConvergesRLinearlyTo (fun k ↦ gradient f (x k)) 0) ∧
              (q ∈ Ioo (1 / 2 : ℝ) 1 →
                ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0,
                  (∀ᶠ k in atTop, ‖x k - xBar‖ ≤ C₁ * (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) ∧
                  (∀ᶠ k in atTop,
                    ‖gradient f (x k)‖ ≤ C₂ * (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) ∧
                  (∀ᶠ k in atTop,
                    |f (x k) - f xBar| ≤ C₃ * (k : ℝ) ^ (-((2 - 2 * q) / (2 * q - 1)))))))) := by
  by_cases hbot : Tendsto (fun k ↦ f (x k)) atTop atBot
  · exact Or.inl hbot
  right
  rcases isIGDrSeq_iff.1 hseq with ⟨hν_nn, ht_nn, hstep, herr⟩
  have h1ν_pos : 0 < 1 + ν := by linarith [hν.1]
  have h1mν_pos : 0 < 1 - ν := sub_pos.2 hν.2
  have hg_lo : ∀ k, (1 - ν) * ‖gradient f (x k)‖ ≤ ‖g k‖ := fun k ↦
    (igdr_norm_bounds (herr k)).2.2.2.1
  have hg_up : ∀ k, ‖g k‖ ≤ (1 + ν) * ‖gradient f (x k)‖ := fun k ↦
    (igdr_norm_bounds (herr k)).2.2.2.2
  have hstep_norm : ∀ k, ‖x (k + 1) - x k‖ = t k * ‖g k‖ := fun k ↦ by
    rw [show x (k + 1) - x k = -(t k • g k) by rw [hstep k]; abel,
      norm_neg, norm_smul, Real.norm_of_nonneg (ht_nn k)]
  obtain ⟨N, hN_le⟩ := eventually_atTop.1 ht_le
  have hdesc_ge : ∀ k ≥ N, (δ / 2) * t k * ‖gradient f (x k)‖ ^ 2 ≤ f (x k) - f (x (k + 1)) :=
    fun k hk ↦ igdr_step_descent hf hseq (hN_le k hk)
  have hanti : ∀ k ≥ N, f (x (k + 1)) ≤ f (x k) := fun k hk ↦ by
    have : 0 ≤ (δ / 2) * t k * ‖gradient f (x k)‖ ^ 2 := by
      have := ht_nn k; positivity
    linarith [hdesc_ge k hk]
  obtain ⟨m_lb, hm_lb⟩ := exists_lower_bound_of_antitone_not_tendsto_atBot hanti hbot
  have hsum_tgrad : Summable (fun k ↦ t k * ‖gradient f (x k)‖ ^ 2) := by
    have htail : Summable (fun j ↦ (δ / 2) * t (j + N) * ‖gradient f (x (j + N))‖ ^ 2) := by
      refine summable_of_sum_range_le (c := f (x N) - m_lb)
        (fun j ↦ by have := ht_nn (j + N); positivity) fun K ↦ ?_
      have htele : ∑ j ∈ Finset.range K, (f (x (j + N)) - f (x (j + N + 1))) =
          f (x N) - f (x (K + N)) := by
        induction K with
        | zero => simp
        | succ K ih =>
          rw [Finset.sum_range_succ, ih]
          have : K + N + 1 = K + 1 + N := by omega
          rw [this]; ring
      calc ∑ j ∈ Finset.range K, (δ / 2) * t (j + N) * ‖gradient f (x (j + N))‖ ^ 2
          ≤ ∑ j ∈ Finset.range K, (f (x (j + N)) - f (x (j + N + 1))) :=
            Finset.sum_le_sum fun j _ ↦ hdesc_ge (j + N) (Nat.le_add_left N j)
        _ = f (x N) - f (x (K + N)) := htele
        _ ≤ f (x N) - m_lb := by linarith [hm_lb (K + N) (Nat.le_add_left N K)]
    have htail' : Summable (fun j ↦ t (j + N) * ‖gradient f (x (j + N))‖ ^ 2) :=
      (htail.mul_left (δ / 2)⁻¹).congr fun j ↦ by
        rw [← mul_assoc, inv_mul_cancel_left₀ (by positivity : δ / 2 ≠ 0)]
    exact (summable_nat_add_iff N).1 htail'
  have hsum_tg : Summable (fun k ↦ t k * ‖g k‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (ht_nn k) (sq_nonneg _))
      (fun k ↦ by
        have hsq : ‖g k‖ ^ 2 ≤ ((1 + ν) * ‖gradient f (x k)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hg_up k) 2
        calc t k * ‖g k‖ ^ 2 ≤ t k * ((1 + ν) * ‖gradient f (x k)‖) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (ht_nn k)
          _ = (1 + ν) ^ 2 * (t k * ‖gradient f (x k)‖ ^ 2) := by ring)
      (hsum_tgrad.mul_left ((1 + ν) ^ 2))
  have hpart_i : HasStationaryClusterPts f x := by
    rw [hasStationaryClusterPts_iff]
    intro xBar hxBar
    have hg_zero : MapClusterPt (0 : Rn n) atTop g := by
      rw [mapClusterPt_iff_frequently]
      intro U hU
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
      have hfreq : ∃ᶠ k in atTop, ‖g k‖ < ε := by
        by_contra hnot
        rw [Filter.not_frequently] at hnot
        push Not at hnot
        obtain ⟨K, hK⟩ := eventually_atTop.1 hnot
        have hsum_tail : Summable (fun m ↦ ε ^ 2 * t (m + K)) :=
          Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (sq_nonneg ε) (ht_nn (m + K)))
            (fun m ↦ by
              have hsq : ε ^ 2 ≤ ‖g (m + K)‖ ^ 2 :=
                pow_le_pow_left₀ hε.le (hK (m + K) (Nat.le_add_left K m)) 2
              nlinarith [ht_nn (m + K)])
            ((summable_nat_add_iff K).2 hsum_tg)
        exact ht_div ((summable_nat_add_iff K).1
          ((hsum_tail.mul_left (ε ^ 2)⁻¹).congr fun m ↦
            inv_mul_cancel_left₀ (pow_ne_zero 2 hε.ne') (t (m + K))))
      exact hfreq.mono fun k hk ↦ hball (by simpa [Metric.mem_ball, dist_zero_right] using hk)
    have hsum_prod : Summable (fun k ↦ ‖x (k + 1) - x k‖ * ‖g k‖) :=
      hsum_tg.congr fun k ↦ by rw [hstep_norm k]; ring
    obtain ⟨φ, _, hxφ, hgφ⟩ := stationary_point_lemma hsum_prod hxBar hg_zero
    have hgradφ_zero : Tendsto (fun k ↦ ‖gradient f (x (φ k))‖) atTop (𝓝 0) := by
      have hlim_mul : Tendsto (fun k ↦ (1 - ν)⁻¹ * ‖g (φ k)‖) atTop (𝓝 0) := by
        simpa using (tendsto_zero_iff_norm_tendsto_zero.1 hgφ).const_mul (1 - ν)⁻¹
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim_mul
      have h1 : (1 - ν) * ‖gradient f (x (φ k))‖ ≤ ‖g (φ k)‖ := hg_lo (φ k)
      rw [← le_div_iff₀' h1mν_pos, div_eq_inv_mul] at h1
      exact h1
    have hgradφ_lim : Tendsto (fun k ↦ ‖gradient f (x (φ k))‖) atTop (𝓝 ‖gradient f xBar‖) :=
      (hf.continuous_gradient.norm.tendsto xBar).comp hxφ
    exact isStationaryPoint_iff.2 (norm_eq_zero.1 (tendsto_nhds_unique hgradφ_lim hgradφ_zero))
  have hpart_ii : ∀ xBar, MapClusterPt xBar atTop x →
      (∀ᶠ k in atTop, f (x (k + 1)) ≤ f (x k)) ∧
      (∀ᶠ k in atTop, f xBar ≤ f (x k)) ∧
      Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xBar)) := fun xBar hxBar ↦ by
    obtain ⟨hge, hlim⟩ := tendsto_and_le_of_antitone_clusterPt hf.continuous hxBar hanti
    exact ⟨eventually_atTop.2 ⟨N, hanti⟩, eventually_atTop.2 ⟨N, hge⟩, hlim⟩
  have hpart_iii : IsC1LipschitzGrad L f → HasTendstoZeroGrad f x := fun hlip ↦ by
    rw [hasTendstoZeroGrad_iff]
    refine three_sequences_lemma (α := fun k ↦ ‖gradient f (x k)‖)
      (β := fun k ↦ L * (1 + ν) * t k) (γ := fun _ ↦ 0)
      (fun _ ↦ norm_nonneg _) (fun k ↦ by have := ht_nn k; have := hf.pos; positivity)
      (fun _ ↦ le_rfl) ?_ ?_ ?_ summable_zero ?_
    · refine Filter.Eventually.of_forall fun k ↦ ?_
      rw [add_zero]
      calc ‖gradient f (x (k + 1))‖ - ‖gradient f (x k)‖
          ≤ ‖gradient f (x (k + 1)) - gradient f (x k)‖ := norm_sub_norm_le _ _
        _ ≤ L * ‖x (k + 1) - x k‖ := hlip.norm_gradient_sub_le _ _
        _ = L * (t k * ‖g k‖) := by rw [hstep_norm k]
        _ ≤ L * (t k * ((1 + ν) * ‖gradient f (x k)‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg_up k) (ht_nn k)) hf.pos.le
        _ = L * (1 + ν) * t k * ‖gradient f (x k)‖ := by ring
    · have ht_bdd : BddAbove (Set.range t) := eventually_bddAbove_of_nonneg ht_nn ht_le
      obtain ⟨B, hB⟩ := ht_bdd
      refine ⟨L * (1 + ν) * B, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact mul_le_mul_of_nonneg_left (hB (mem_range_self k)) (mul_pos hf.pos h1ν_pos).le
    · intro hsum_β
      have hc : L * (1 + ν) ≠ 0 := (mul_pos hf.pos h1ν_pos).ne'
      exact ht_div ((hsum_β.mul_left (L * (1 + ν))⁻¹).congr fun k ↦
        inv_mul_cancel_left₀ hc (t k))
    · exact (hsum_tgrad.mul_left (L * (1 + ν))).congr fun k ↦ by ring
  have hpart_iv : ∀ xBar, MapClusterPt xBar atTop x → HasKLPropertyAt f xBar →
      Tendsto x atTop (𝓝 xBar) := fun xBar hxBar hKL ↦ by
    refine tendsto_of_kl_descent hf.contDiff (σ := δ / (2 * (1 + ν))) (by positivity) ?_ ?_
      hxBar hKL
    · refine eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩
      rw [hstep_norm k]
      have hmul : (δ / (2 * (1 + ν))) * ‖gradient f (x k)‖ * (t k * ‖g k‖) ≤
          (δ / 2) * t k * ‖gradient f (x k)‖ ^ 2 := by
        calc (δ / (2 * (1 + ν))) * ‖gradient f (x k)‖ * (t k * ‖g k‖)
            ≤ (δ / (2 * (1 + ν))) * ‖gradient f (x k)‖ *
                (t k * ((1 + ν) * ‖gradient f (x k)‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hg_up k) (ht_nn k)) (by positivity)
          _ = (δ / 2) * t k * ‖gradient f (x k)‖ ^ 2 := by field_simp [h1ν_pos.ne']
      exact hmul.trans (hdesc_ge k hk)
    · refine eventually_atTop.2 ⟨N, fun k hk hfeq ↦ ?_⟩
      have hprod_le : (δ / 2) * t k * ‖gradient f (x k)‖ ^ 2 ≤ 0 := by
        linarith [hdesc_ge k hk]
      have hprod_eq : t k * ‖gradient f (x k)‖ ^ 2 = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right (by linarith) (half_pos hδ))
          (mul_nonneg (ht_nn k) (sq_nonneg _))
      rcases mul_eq_zero.1 hprod_eq with htk0 | hgrad0
      · rw [hstep k, htk0, zero_smul, sub_zero]
      · have hg0 : g k = 0 := by
          have : ‖g k‖ ≤ 0 := by
            simpa [sq_eq_zero_iff.1 hgrad0] using hg_up k
          exact norm_eq_zero.1 (le_antisymm this (norm_nonneg _))
        rw [hstep k, hg0, smul_zero, sub_zero]
  refine ⟨hpart_i, hpart_ii, hpart_iii, hpart_iv, ?_⟩
  intro xBar η M q tBar hM hq hxBar hKL htBar ht_ge
  by_cases hstop : ∃ k₀, gradient f (x k₀) = 0
  · left
    obtain ⟨k₀, hk₀⟩ := hstop
    have hconst : ∀ m : ℕ, x (k₀ + m) = x k₀ := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have hgm : g (k₀ + m) = 0 := by
          have hle : ‖g (k₀ + m)‖ ≤ (1 + ν) * ‖gradient f (x (k₀ + m))‖ := hg_up (k₀ + m)
          rw [ih, hk₀, norm_zero, mul_zero] at hle
          exact norm_eq_zero.1 (le_antisymm hle (norm_nonneg _))
        rw [← Nat.add_assoc, hstep (k₀ + m), hgm, smul_zero, sub_zero, ih]
    have hx_lim : Tendsto x atTop (𝓝 (x k₀)) := tendsto_const_nhds.congr'
      ((eventually_ge_atTop k₀).mono fun k hk ↦
        let ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk; hm ▸ (hconst m).symm)
    have hxBar_eq : xBar = x k₀ := mem_singleton_iff.1
      (Optimization.clusterSet_eq_singleton_of_tendsto hx_lim ▸
        Optimization.mem_clusterSet_iff.2 hxBar)
    refine ⟨k₀, fun k hk ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact ⟨(hconst m).trans hxBar_eq.symm, isStationaryPoint_iff.2 (hxBar_eq.symm ▸ hk₀)⟩
  · right
    have hx_lim : Tendsto x atTop (𝓝 xBar) :=
      hpart_iv xBar hxBar (hasKLPropertyAt_iff.2 ⟨η, klPowerProfile M q, hKL⟩)
    have hdec_step : ∀ᶠ k in atTop,
        (δ / (2 * (1 + ν) ^ 2)) * t k * ‖-g k‖ ^ 2 ≤ f (x k) - f (x (k + 1)) := by
      refine eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩
      rw [norm_neg]
      have hsq : ‖g k‖ ^ 2 ≤ (1 + ν) ^ 2 * ‖gradient f (x k)‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hg_up k) 2
      have h1 : (δ / (2 * (1 + ν) ^ 2)) * t k * ‖g k‖ ^ 2 ≤
          (δ / 2) * t k * ‖gradient f (x k)‖ ^ 2 := by
        calc (δ / (2 * (1 + ν) ^ 2)) * t k * ‖g k‖ ^ 2
            ≤ (δ / (2 * (1 + ν) ^ 2)) * t k * ((1 + ν) ^ 2 * ‖gradient f (x k)‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hsq (by have := ht_nn k; positivity)
          _ = (δ / 2) * t k * ‖gradient f (x k)‖ ^ 2 := by field_simp [h1ν_pos.ne']
      exact h1.trans (hdesc_ge k hk)
    have hgrad_step : ∀ᶠ k in atTop, ‖gradient f (x k)‖ ≤ (1 - ν)⁻¹ * ‖-g k‖ := by
      refine Filter.Eventually.of_forall fun k ↦ ?_
      rw [norm_neg, ← div_eq_inv_mul, le_div_iff₀' h1mν_pos]
      exact hg_lo k
    have hrate := kl_power_convergence_rate_of_step hf.contDiff ht_nn
      (d := fun k ↦ -g k) (fun k ↦ by rw [hstep k, smul_neg, sub_eq_add_neg])
      (inv_pos.2 h1mν_pos) (by positivity) htBar hdec_step hgrad_step ht_ge hxBar hM hq hKL
    have hdec_grad : ∀ᶠ k in atTop,
        ((δ / 2) * tBar) * ‖gradient f (x k)‖ ^ 2 ≤ f (x k) - f (x (k + 1)) := by
      filter_upwards [eventually_ge_atTop N, ht_ge] with k hkN hkt
      have h1 : (δ / 2) * tBar ≤ (δ / 2) * t k :=
        mul_le_mul_of_nonneg_left hkt (half_pos hδ).le
      exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans (hdesc_ge k hkN)
    refine ⟨fun hq_le ↦ ?_, fun hq_gt ↦ ?_⟩
    · have hx_lin := hrate.1 hq_le
      obtain ⟨hf_lin, hgrad_lin⟩ :=
        convergence_rate_deduce_linear hf (by positivity) hdec_grad hx_lin
      exact ⟨hx_lin, hf_lin, hgrad_lin⟩
    · obtain ⟨C₁, hC₁, hC₁_ev⟩ := hrate.2 hq_gt
      obtain ⟨⟨C₃, hC₃, hC₃_ev⟩, ⟨C₂, hC₂, hC₂_ev⟩⟩ :=
        convergence_rate_deduce_sublinear hf hx_lim (by positivity) hdec_grad
          (m := fun k ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) ⟨C₁, hC₁, hC₁_ev⟩
      refine ⟨C₁, hC₁, C₂, hC₂, C₃, hC₃, hC₁_ev, hC₂_ev, ?_⟩
      filter_upwards [hC₃_ev, eventually_ge_atTop 1] with k hk_f hk1
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hpow : ((k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) ^ 2 =
          (k : ℝ) ^ (-((2 - 2 * q) / (2 * q - 1))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk_nn]
        congr 1
        push_cast
        ring
      rwa [hpow] at hk_f

/-! ### Repaired Theorem 4.2: Convergence of USAM and Extragradient -/

/-- **Repaired Theorem 4.2 (`USAM`)**: Under `IsC1LipschitzGrad L f`, perturbation weights
`ρ k ≤ ν / L` (`ν ∈ [0, 1)`), nonsummable step sizes `t`, and eventual upper bound
`t k ≤ (2 - 2 * ν - δ) / (L * (1 + ν) ^ 2)` (`δ > 0`), every `USAM` sequence satisfies either
`f (x k) → -∞` or all five convergence assertions (i)–(v) of Theorem 4.1. -/
theorem theorem_4_2_usam {n : ℕ} {L ν δ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {t ρ : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hf : IsC1LipschitzGrad L f) (hseq : IsUSAMSeq f t ρ x)
    (hν : ν ∈ Ico (0 : ℝ) 1) (hρ_le : ∀ k, ρ k ≤ ν / L) (ht_div : ¬ Summable t) (hδ : 0 < δ)
    (ht_le : ∀ᶠ k in atTop, t k ≤ (2 - 2 * ν - δ) / (L * (1 + ν) ^ 2)) :
    Tendsto (fun k ↦ f (x k)) atTop atBot ∨
      (HasStationaryClusterPts f x ∧
        (∀ xBar, MapClusterPt xBar atTop x →
          (∀ᶠ k in atTop, f (x (k + 1)) ≤ f (x k)) ∧
          (∀ᶠ k in atTop, f xBar ≤ f (x k)) ∧
          Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xBar))) ∧
        HasTendstoZeroGrad f x ∧
        (∀ xBar, MapClusterPt xBar atTop x → HasKLPropertyAt f xBar →
          Tendsto x atTop (𝓝 xBar)) ∧
        (∀ xBar η M q tBar, 0 < M → q ∈ Ioo (0 : ℝ) 1 →
          MapClusterPt xBar atTop x →
          SatisfiesKLAtWith f xBar η (klPowerProfile M q) →
          0 < tBar → (∀ᶠ k in atTop, tBar ≤ t k) →
          (∃ k₀, ∀ k ≥ k₀, x k = xBar ∧ IsStationaryPoint f xBar) ∨
            ((q ∈ Ioc (0 : ℝ) (1 / 2) →
                Optimization.ConvergesRLinearlyTo x xBar ∧
                Optimization.ConvergesRLinearlyTo (fun k ↦ f (x k)) (f xBar) ∧
                Optimization.ConvergesRLinearlyTo (fun k ↦ gradient f (x k)) 0) ∧
              (q ∈ Ioo (1 / 2 : ℝ) 1 →
                ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0,
                  (∀ᶠ k in atTop, ‖x k - xBar‖ ≤ C₁ * (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) ∧
                  (∀ᶠ k in atTop,
                    ‖gradient f (x k)‖ ≤ C₂ * (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) ∧
                  (∀ᶠ k in atTop,
                    |f (x k) - f xBar| ≤ C₃ * (k : ℝ) ^ (-((2 - 2 * q) / (2 * q - 1)))))))) := by
  have h41 := theorem_4_1 hf.satisfiesDescentCondition (hseq.isIGDrSeq hf hν.1 hρ_le)
    hν ht_div hδ ht_le
  exact h41.imp_right fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3 hf, h4, h5⟩

/-- **Repaired Theorem 4.2 (`EG`)**: Under `IsC1LipschitzGrad L f`, extrapolation weights
`ρ k ≤ ν / L` (`ν ∈ [0, 1)`), nonsummable step sizes `t`, and eventual upper bound
`t k ≤ (2 - 2 * ν - δ) / (L * (1 + ν) ^ 2)` (`δ > 0`), every Extragradient (`EG`) sequence
satisfies either `f (x k) → -∞` or all five convergence assertions (i)–(v) of Theorem 4.1. -/
theorem theorem_4_2_eg {n : ℕ} {L ν δ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {t ρ : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hf : IsC1LipschitzGrad L f) (hseq : IsEGSeq f t ρ x)
    (hν : ν ∈ Ico (0 : ℝ) 1) (hρ_le : ∀ k, ρ k ≤ ν / L) (ht_div : ¬ Summable t) (hδ : 0 < δ)
    (ht_le : ∀ᶠ k in atTop, t k ≤ (2 - 2 * ν - δ) / (L * (1 + ν) ^ 2)) :
    Tendsto (fun k ↦ f (x k)) atTop atBot ∨
      (HasStationaryClusterPts f x ∧
        (∀ xBar, MapClusterPt xBar atTop x →
          (∀ᶠ k in atTop, f (x (k + 1)) ≤ f (x k)) ∧
          (∀ᶠ k in atTop, f xBar ≤ f (x k)) ∧
          Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xBar))) ∧
        HasTendstoZeroGrad f x ∧
        (∀ xBar, MapClusterPt xBar atTop x → HasKLPropertyAt f xBar →
          Tendsto x atTop (𝓝 xBar)) ∧
        (∀ xBar η M q tBar, 0 < M → q ∈ Ioo (0 : ℝ) 1 →
          MapClusterPt xBar atTop x →
          SatisfiesKLAtWith f xBar η (klPowerProfile M q) →
          0 < tBar → (∀ᶠ k in atTop, tBar ≤ t k) →
          (∃ k₀, ∀ k ≥ k₀, x k = xBar ∧ IsStationaryPoint f xBar) ∨
            ((q ∈ Ioc (0 : ℝ) (1 / 2) →
                Optimization.ConvergesRLinearlyTo x xBar ∧
                Optimization.ConvergesRLinearlyTo (fun k ↦ f (x k)) (f xBar) ∧
                Optimization.ConvergesRLinearlyTo (fun k ↦ gradient f (x k)) 0) ∧
              (q ∈ Ioo (1 / 2 : ℝ) 1 →
                ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0,
                  (∀ᶠ k in atTop, ‖x k - xBar‖ ≤ C₁ * (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) ∧
                  (∀ᶠ k in atTop,
                    ‖gradient f (x k)‖ ≤ C₂ * (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) ∧
                  (∀ᶠ k in atTop,
                    |f (x k) - f xBar| ≤ C₃ * (k : ℝ) ^ (-((2 - 2 * q) / (2 * q - 1)))))))) := by
  have h41 := theorem_4_1 hf.satisfiesDescentCondition (hseq.isIGDrSeq hf hν.1 hρ_le)
    hν ht_div hδ ht_le
  exact h41.imp_right fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3 hf, h4, h5⟩

/-! ### Counterexample to unpatched Theorem 4.2 under `SatisfiesDescentCondition` alone -/

private lemma convexOn_sqrt_norm_sq_add_one {n : ℕ} :
    ConvexOn ℝ Set.univ (fun x : Rn n ↦ Real.sqrt (‖x‖ ^ 2 + 1)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
    (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hcs : ‖x‖ * ‖y‖ + 1 ≤ Real.sqrt (‖x‖ ^ 2 + 1) * Real.sqrt (‖y‖ ^ 2 + 1) := by
    have hsq : (‖x‖ * ‖y‖ + 1) ^ 2 ≤
        (Real.sqrt (‖x‖ ^ 2 + 1) * Real.sqrt (‖y‖ ^ 2 + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (‖x‖ ^ 2 + 1)) (Real.sqrt_nonneg (‖y‖ ^ 2 + 1)),
      mul_nonneg (norm_nonneg x) (norm_nonneg y)]
  have hsq_all : ‖a • x + b • y‖ ^ 2 + 1 ≤
      (a * Real.sqrt (‖x‖ ^ 2 + 1) + b * Real.sqrt (‖y‖ ^ 2 + 1)) ^ 2 := by
    have hnorm_sq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hrhs : (a * Real.sqrt (‖x‖ ^ 2 + 1) + b * Real.sqrt (‖y‖ ^ 2 + 1)) ^ 2 =
        a ^ 2 * (‖x‖ ^ 2 + 1) + b ^ 2 * (‖y‖ ^ 2 + 1) +
          2 * a * b * (Real.sqrt (‖x‖ ^ 2 + 1) * Real.sqrt (‖y‖ ^ 2 + 1)) := by
      rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring
    have hab_sq : (a + b) ^ 2 = 1 := by rw [hab, one_pow]
    have hmul_ab : 0 ≤ 2 * a * b := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hcs hmul_ab]
  have hsr_nn : 0 ≤ a * Real.sqrt (‖x‖ ^ 2 + 1) + b * Real.sqrt (‖y‖ ^ 2 + 1) := by positivity
  simpa [Real.sqrt_sq hsr_nn] using Real.sqrt_le_sqrt hsq_all

private lemma not_summable_const_pos {c : ℝ} (hc : 0 < c) : ¬ Summable (fun _ : ℕ ↦ c) := by
  intro hsum
  have hlim : Tendsto (fun _ : ℕ ↦ c) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  exact hc.ne' (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- **Genuine-carrier counterexample to unpatched Theorem 4.2**: On `ℝ¹`, the smooth coercive
objective `f x = (1 / 2) * ‖x‖ ^ 2 - 15 * √(‖x‖ ^ 2 + 1)` satisfies `SatisfiesDescentCondition 1 f`
and is bounded below, yet with `ν = 1 / 4`, `ρ k = 1 / 4 ≤ ν / 1`, `δ = 1 / 2`, and constant
step size `t k = 1 / 4 ≤ (2 - 2 * ν - δ) / (1 * (1 + ν) ^ 2) = 16 / 25`, the `USAM` trajectory
from `x₀ = (4 / 3) • e₀` oscillates in a 2-cycle `x k = (-1) ^ k • x₀`. Consequently
`f (x k) ↛ -∞`, `x₀` is a nonstationary accumulation point (refuting Theorem 4.1(i)), and `f` has
the KL property at `x₀` while `x k ↛ x₀` (refuting Theorem 4.1(iv)). -/
theorem exists_theorem_4_2_descentCondition_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (L ν δ : ℝ) (t ρ : ℕ → ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 1)) (x₀ : EuclideanSpace ℝ (Fin 1)),
      SatisfiesDescentCondition L f ∧
      IsUSAMSeq f t ρ x ∧
      ν ∈ Ico (0 : ℝ) 1 ∧
      (∀ k, ρ k ≤ ν / L) ∧
      ¬ Summable t ∧
      0 < δ ∧
      (∀ᶠ k in atTop, t k ≤ (2 - 2 * ν - δ) / (L * (1 + ν) ^ 2)) ∧
      (∀ y, -(113 : ℝ) ≤ f y) ∧
      ¬ Tendsto (fun k ↦ f (x k)) atTop atBot ∧
      MapClusterPt x₀ atTop x ∧
      ¬ IsStationaryPoint f x₀ ∧
      ¬ HasStationaryClusterPts f x ∧
      HasKLPropertyAt f x₀ ∧
      ¬ Tendsto x atTop (𝓝 x₀) := by
  let f : Rn 1 → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 - 15 * Real.sqrt (‖y‖ ^ 2 + 1)
  let e₀ : Rn 1 := EuclideanSpace.single 0 1
  let x₀ : Rn 1 := (4 / 3 : ℝ) • e₀
  let t : ℕ → ℝ := fun _ ↦ 1 / 4
  let ρ : ℕ → ℝ := fun _ ↦ 1 / 4
  let x : ℕ → Rn 1 := generateUSAMSeq f t ρ x₀
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hx₀_norm : ‖x₀‖ = 4 / 3 := by
    simp [x₀, norm_smul, he₀]
  have hsqrt_cd : ContDiff ℝ 1 (fun y : Rn 1 ↦ Real.sqrt (‖y‖ ^ 2 + 1)) := by
    have hbase : ContDiff ℝ 1 (fun y : Rn 1 ↦ ‖y‖ ^ 2 + 1) :=
      (contDiff_norm_sq (𝕜 := ℝ)).add contDiff_const
    exact hbase.sqrt fun y ↦ by positivity
  have hh_cd : ContDiff ℝ 1 (fun y : Rn 1 ↦ 15 * Real.sqrt (‖y‖ ^ 2 + 1)) :=
    contDiff_const.mul hsqrt_cd
  have hh_conv : ConvexOn ℝ Set.univ (fun y : Rn 1 ↦ 15 * Real.sqrt (‖y‖ ^ 2 + 1)) :=
    convexOn_sqrt_norm_sq_add_one.smul (by norm_num : (0 : ℝ) ≤ 15)
  have hf_desc : SatisfiesDescentCondition 1 f := by
    have hId : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 1 := by
      rw [map_one]
      exact ContinuousLinearMap.norm_id_le
    have hdesc := satisfiesDescentCondition_quad_sub_convex
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 zero_lt_one hId hh_cd hh_conv
    have heq : (fun y : Rn 1 ↦ (1 / 2 : ℝ) *
        ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) y, y⟫ +
        ⟪(0 : Rn 1), y⟫ + 0 - 15 * Real.sqrt (‖y‖ ^ 2 + 1)) = f := by
      ext y; simp [f]
    rwa [heq] at hdesc
  have hgrad_f : ∀ y : Rn 1, gradient f y = (1 - 15 / Real.sqrt (‖y‖ ^ 2 + 1)) • y := fun y ↦ by
    have hnsq : HasFDerivAt (fun z : Rn 1 ↦ ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y := by
      refine (hasStrictFDerivAt_norm_sq y).hasFDerivAt.congr_fderiv ?_
      ext v; simp [two_smul]
    have h1 := hnsq.const_mul (1 / 2 : ℝ)
    have hinner_add : HasFDerivAt (fun z : Rn 1 ↦ ‖z‖ ^ 2 + 1) ((2 : ℝ) • innerSL ℝ y) y :=
      hnsq.add_const 1
    have hsq_pos : ‖y‖ ^ 2 + 1 ≠ 0 := by positivity
    have hsr : HasFDerivAt (fun z : Rn 1 ↦ Real.sqrt (‖z‖ ^ 2 + 1))
        ((1 / (2 * Real.sqrt (‖y‖ ^ 2 + 1))) • ((2 : ℝ) • innerSL ℝ y)) y :=
      (Real.hasDerivAt_sqrt hsq_pos).comp_hasFDerivAt y hinner_add
    have h2 := hsr.const_mul (15 : ℝ)
    have hfg : HasGradientAt f ((1 - 15 / Real.sqrt (‖y‖ ^ 2 + 1)) • y) y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (h1.sub h2).congr_fderiv ?_
      ext v
      have hsr_ne : Real.sqrt (‖y‖ ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      simp only [InnerProductSpace.toDual_apply_apply, sub_apply, smul_apply,
        innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
      field_simp [hsr_ne]
    exact hfg.gradient
  have hgrad_sign : ∀ s : ℝ, s ^ 2 = 1 → gradient f (s • x₀) = (-8 : ℝ) • (s • x₀) := fun s hs ↦ by
    rw [hgrad_f (s • x₀)]
    have hnsq : ‖s • x₀‖ ^ 2 + 1 = (5 / 3 : ℝ) ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hs, one_mul, hx₀_norm]; norm_num
    rw [hnsq, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 3)]
    norm_num
  have hstep_sign : ∀ s : ℝ, s ^ 2 = 1 → usamStep f (1 / 4) (1 / 4) (s • x₀) = (-s) • x₀ :=
    fun s hs ↦ by
      rw [usamStep_apply, hgrad_sign s hs]
      have h1 : (1 / 4 : ℝ) • ((-8 : ℝ) • (s • x₀)) = (-2 : ℝ) • (s • x₀) := by
        calc (1 / 4 : ℝ) • ((-8 : ℝ) • (s • x₀))
            = ((1 / 4 : ℝ) * (-8 : ℝ)) • (s • x₀) := smul_smul _ _ _
          _ = (-2 : ℝ) • (s • x₀) := by norm_num
      have hpert : s • x₀ + (1 / 4 : ℝ) • ((-8 : ℝ) • (s • x₀)) = (-s) • x₀ := by
        rw [h1, neg_smul]; module
      rw [hpert, hgrad_sign (-s) (by nlinarith)]
      have h2 : (1 / 4 : ℝ) • ((-8 : ℝ) • ((-s) • x₀)) = (2 : ℝ) • (s • x₀) := by
        calc (1 / 4 : ℝ) • ((-8 : ℝ) • ((-s) • x₀))
            = ((1 / 4 : ℝ) * (-8 : ℝ)) • ((-s) • x₀) := smul_smul _ _ _
          _ = (2 : ℝ) • (s • x₀) := by rw [neg_smul, smul_neg, ← neg_smul]; norm_num
      rw [h2, neg_smul]; module
  have hx_formula : ∀ k : ℕ, x k = ((-1 : ℝ) ^ k) • x₀ := fun k ↦ by
    induction k with
    | zero => simp [x]
    | succ k ih =>
      have hsq1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      calc x (k + 1) = usamStep f (1 / 4) (1 / 4) (x k) := generateUSAMSeq_succ f t ρ x₀ k
        _ = usamStep f (1 / 4) (1 / 4) (((-1 : ℝ) ^ k) • x₀) := by rw [ih]
        _ = (-((-1 : ℝ) ^ k)) • x₀ := hstep_sign ((-1 : ℝ) ^ k) hsq1
        _ = ((-1 : ℝ) ^ (k + 1)) • x₀ := by rw [pow_succ]; congr 1; ring
  have hfx_const : ∀ k : ℕ, f (x k) = f x₀ := fun k ↦ by
    rw [hx_formula k]
    have hnorm_eq : ‖((-1 : ℝ) ^ k) • x₀‖ = ‖x₀‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    dsimp [f]; rw [hnorm_eq]
  have hlb : ∀ y : Rn 1, -(113 : ℝ) ≤ f y := fun y ↦ by
    dsimp [f]
    have hsq : Real.sqrt (‖y‖ ^ 2 + 1) ^ 2 = ‖y‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
    linarith [hsq, sq_nonneg (Real.sqrt (‖y‖ ^ 2 + 1) - 15)]
  have hnot_bot : ¬ Tendsto (fun k ↦ f (x k)) atTop atBot := by
    intro hbot
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atBot.1 hbot (f x₀ - 1)
    linarith [hN N le_rfl, hfx_const N]
  have hclust : MapClusterPt x₀ atTop x := by
    rw [mapClusterPt_iff_frequently]
    intro U hU
    refine Filter.frequently_atTop.2 fun N ↦ ⟨2 * N, by omega, ?_⟩
    have h2N : x (2 * N) = x₀ := by
      rw [hx_formula (2 * N), pow_mul]; norm_num
    rw [h2N]
    exact mem_of_mem_nhds hU
  have hnot_stat : ¬ IsStationaryPoint f x₀ := by
    rw [isStationaryPoint_iff]
    intro h0
    have hg0 : gradient f x₀ = (-8 : ℝ) • x₀ := by
      simpa using hgrad_sign 1 (by norm_num)
    have hnorm0 : ‖(-8 : ℝ) • x₀‖ = 0 := by rw [← hg0, h0, norm_zero]
    rw [norm_smul, Real.norm_eq_abs, hx₀_norm] at hnorm0
    norm_num at hnorm0
  have hnot_tendsto : ¬ Tendsto x atTop (𝓝 x₀) := by
    intro hlim
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim 1 zero_lt_one
    have hodd := hN (2 * N + 1) (by omega)
    rw [dist_eq_norm, hx_formula (2 * N + 1)] at hodd
    have hpow_odd : (-1 : ℝ) ^ (2 * N + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hpow_odd, neg_one_smul, show -x₀ - x₀ = (-2 : ℝ) • x₀ by module,
      norm_smul, Real.norm_eq_abs, hx₀_norm] at hodd
    norm_num at hodd
  refine ⟨f, 1, 1 / 4, 1 / 2, t, ρ, x, x₀, hf_desc,
    isUSAMSeq_generateUSAMSeq f (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) x₀,
    ⟨by norm_num, by norm_num⟩, fun _ ↦ by norm_num,
    not_summable_const_pos (by norm_num), by norm_num,
    Filter.Eventually.of_forall fun _ ↦ by norm_num, hlb, hnot_bot, hclust, hnot_stat,
    fun hsc ↦ hnot_stat (hasStationaryClusterPts_iff.1 hsc x₀ hclust),
    hasKLPropertyAt_of_not_isStationaryPoint hf_desc.contDiff hnot_stat, hnot_tendsto⟩

/-! ### Non-vacuity witness and Remark E.4 strict-generality witness -/

private lemma quadratic_half_norm_sq_props {n : ℕ} :
    let f : Rn n → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
    IsC1LipschitzGrad 1 f ∧ (∀ y, gradient f y = y) ∧
      SatisfiesKLAtWith f 0 1 (klPowerProfile 2 (1 / 2)) := by
  intro f
  have hcd : ContDiff ℝ 1 f := contDiff_const.mul (contDiff_norm_sq (𝕜 := ℝ))
  have hgrad : ∀ y : Rn n, gradient f y = y := fun y ↦ by
    have hfg : HasGradientAt f y y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hnsq : HasFDerivAt (fun z : Rn n ↦ ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y := by
        refine (hasStrictFDerivAt_norm_sq y).hasFDerivAt.congr_fderiv ?_
        ext v; simp [two_smul]
      refine (hnsq.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      ext v; simp
    exact hfg.gradient
  have hlip : IsC1LipschitzGrad 1 f := by
    rw [isC1LipschitzGrad_iff]
    exact ⟨zero_lt_one, hcd, fun y z ↦ by rw [hgrad y, hgrad z, one_mul]⟩
  have hKL : SatisfiesKLAtWith f 0 1 (klPowerProfile 2 (1 / 2)) := by
    rw [satisfiesKLAtWith_iff]
    refine ⟨isDesingularizingOn_klPowerProfile zero_lt_one (by norm_num)
      ⟨by norm_num, by norm_num⟩, Set.univ, Filter.univ_mem, fun y _ hpos _ ↦ ?_⟩
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0, sub_zero] at hpos ⊢
    rw [deriv_klPowerProfile hpos, hgrad y]
    have hcoef : (2 : ℝ) * (1 - (1 / 2 : ℝ)) = 1 := by norm_num
    rw [hcoef, one_mul, Real.rpow_neg hpos.le]
    have hrpow_pos : 0 < (f y) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hpos (1 / 2)
    rw [← div_eq_inv_mul, one_le_div hrpow_pos, ← Real.sqrt_eq_rpow]
    have hle : f y ≤ ‖y‖ ^ 2 := by dsimp [f]; nlinarith [sq_nonneg ‖y‖]
    simpa [Real.sqrt_sq (norm_nonneg y)] using Real.sqrt_le_sqrt hle
  exact ⟨hlip, hgrad, hKL⟩

/-- **Joint non-vacuity witness for Theorems 4.1 and 4.2**: On `ℝ²`, `f x = (1 / 2) * ‖x‖ ^ 2`
satisfies `IsC1LipschitzGrad 1 f` and `SatisfiesKLAtWith f 0 1 (klPowerProfile 2 (1 / 2))`; with
constant `t k = 1 / 4`, `ρ k = 1 / 4`, `ν = 1 / 4`, `δ = 1 / 2`, and nonzero initial iterate
`x₀ = e₀`, both the `USAM` and `EG` trajectories jointly satisfy all hypotheses of Theorems 4.1
and 4.2 and converge R-linearly to `0` together with their objective values and gradients. -/
theorem theorem_4_1_and_4_2_nonvacuity_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (t ρ : ℕ → ℝ)
      (xUSAM xEG : ℕ → EuclideanSpace ℝ (Fin 2)),
      IsC1LipschitzGrad 1 f ∧
      IsUSAMSeq f t ρ xUSAM ∧
      IsEGSeq f t ρ xEG ∧
      xUSAM 0 ≠ 0 ∧
      xEG 0 ≠ 0 ∧
      (1 / 4 : ℝ) ∈ Ico (0 : ℝ) 1 ∧
      (∀ k, ρ k ≤ (1 / 4 : ℝ) / 1) ∧
      ¬ Summable t ∧
      (∀ᶠ k in atTop, t k ≤ (2 - 2 * (1 / 4 : ℝ) - 1 / 2) / (1 * (1 + 1 / 4 : ℝ) ^ 2)) ∧
      (∀ᶠ k in atTop, (1 / 4 : ℝ) ≤ t k) ∧
      SatisfiesKLAtWith f 0 1 (klPowerProfile 2 (1 / 2)) ∧
      Optimization.ConvergesRLinearlyTo xUSAM 0 ∧
      Optimization.ConvergesRLinearlyTo (fun k ↦ f (xUSAM k)) (f 0) ∧
      Optimization.ConvergesRLinearlyTo (fun k ↦ gradient f (xUSAM k)) 0 ∧
      Optimization.ConvergesRLinearlyTo xEG 0 ∧
      Optimization.ConvergesRLinearlyTo (fun k ↦ f (xEG k)) (f 0) ∧
      Optimization.ConvergesRLinearlyTo (fun k ↦ gradient f (xEG k)) 0 := by
  let f : Rn 2 → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
  let t : ℕ → ℝ := fun _ ↦ 1 / 4
  let ρ : ℕ → ℝ := fun _ ↦ 1 / 4
  let x₀ : Rn 2 := EuclideanSpace.single 0 1
  let xUSAM : ℕ → Rn 2 := generateUSAMSeq f t ρ x₀
  let xEG : ℕ → Rn 2 := generateEGSeq f t ρ x₀
  obtain ⟨hlip, hgrad, hKL⟩ := quadratic_half_norm_sq_props (n := 2)
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    have : ‖x₀‖ = 0 := by rw [h0, norm_zero]
    simp [x₀] at this
  have hxUSAM_eq : ∀ k, xUSAM k = ((11 / 16 : ℝ) ^ k) • x₀ := fun k ↦ by
    induction k with
    | zero => simp [xUSAM]
    | succ k ih =>
      calc xUSAM (k + 1) = usamStep f (1 / 4) (1 / 4) (xUSAM k) :=
            generateUSAMSeq_succ f t ρ x₀ k
        _ = xUSAM k - (1 / 4 : ℝ) • (xUSAM k + (1 / 4 : ℝ) • xUSAM k) := by
            rw [usamStep_apply, hgrad, hgrad]
        _ = (11 / 16 : ℝ) • xUSAM k := by
            rw [smul_add, smul_smul]
            module
        _ = ((11 / 16 : ℝ) ^ (k + 1)) • x₀ := by
            rw [ih, smul_smul, pow_succ']
  have hxEG_eq : ∀ k, xEG k = ((13 / 16 : ℝ) ^ k) • x₀ := fun k ↦ by
    induction k with
    | zero => simp [xEG]
    | succ k ih =>
      calc xEG (k + 1) = egStep f (1 / 4) (1 / 4) (xEG k) :=
            generateEGSeq_succ f t ρ x₀ k
        _ = xEG k - (1 / 4 : ℝ) • (xEG k - (1 / 4 : ℝ) • xEG k) := by
            rw [egStep_apply, hgrad, hgrad]
        _ = (13 / 16 : ℝ) • xEG k := by
            rw [smul_sub, smul_smul]
            module
        _ = ((13 / 16 : ℝ) ^ (k + 1)) • x₀ := by
            rw [ih, smul_smul, pow_succ']
  have hxUSAM_lim : Tendsto xUSAM atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ (11 / 16 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlim := hpow.smul_const x₀
    rw [zero_smul] at hlim
    exact hlim.congr fun k ↦ (hxUSAM_eq k).symm
  have hxEG_lim : Tendsto xEG atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ (13 / 16 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlim := hpow.smul_const x₀
    rw [zero_smul] at hlim
    exact hlim.congr fun k ↦ (hxEG_eq k).symm
  have hUSAM_seq : IsUSAMSeq f t ρ xUSAM :=
    isUSAMSeq_generateUSAMSeq f (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) x₀
  have hEG_seq : IsEGSeq f t ρ xEG :=
    isEGSeq_generateEGSeq f (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) x₀
  have ht_div : ¬ Summable t := not_summable_const_pos (by norm_num)
  have ht_le : ∀ᶠ k in atTop,
      t k ≤ (2 - 2 * (1 / 4 : ℝ) - 1 / 2) / (1 * (1 + 1 / 4 : ℝ) ^ 2) :=
    Filter.Eventually.of_forall fun _ ↦ by norm_num
  have ht_ge : ∀ᶠ k in atTop, (1 / 4 : ℝ) ≤ t k := Filter.Eventually.of_forall fun _ ↦ le_rfl
  have hUSAM_not_bot : ¬ Tendsto (fun k ↦ f (xUSAM k)) atTop atBot := by
    intro hbot
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atBot.1 hbot (-1)
    have : 0 ≤ f (xUSAM N) := by dsimp [f]; positivity
    linarith [hN N le_rfl]
  have hEG_not_bot : ¬ Tendsto (fun k ↦ f (xEG k)) atTop atBot := by
    intro hbot
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atBot.1 hbot (-1)
    have : 0 ≤ f (xEG N) := by dsimp [f]; positivity
    linarith [hN N le_rfl]
  have hUSAM_42 := (theorem_4_2_usam hlip hUSAM_seq ⟨by norm_num, by norm_num⟩
    (fun _ ↦ by norm_num) ht_div (by norm_num) ht_le).resolve_left hUSAM_not_bot
  have hEG_42 := (theorem_4_2_eg hlip hEG_seq ⟨by norm_num, by norm_num⟩
    (fun _ ↦ by norm_num) ht_div (by norm_num) ht_le).resolve_left hEG_not_bot
  have hUSAM_v := hUSAM_42.2.2.2.2 0 1 2 (1 / 2) (1 / 4) (by norm_num)
    ⟨by norm_num, by norm_num⟩ hxUSAM_lim.mapClusterPt hKL (by norm_num) ht_ge
  have hEG_v := hEG_42.2.2.2.2 0 1 2 (1 / 2) (1 / 4) (by norm_num)
    ⟨by norm_num, by norm_num⟩ hxEG_lim.mapClusterPt hKL (by norm_num) ht_ge
  have hUSAM_lin : Optimization.ConvergesRLinearlyTo xUSAM 0 ∧
      Optimization.ConvergesRLinearlyTo (fun k ↦ f (xUSAM k)) (f 0) ∧
      Optimization.ConvergesRLinearlyTo (fun k ↦ gradient f (xUSAM k)) 0 := by
    rcases hUSAM_v with ⟨k₀, hk₀⟩ | hrate
    · exfalso
      have h0 := (hk₀ k₀ le_rfl).1
      rw [hxUSAM_eq k₀, smul_eq_zero] at h0
      exact h0.elim (pow_ne_zero k₀ (by norm_num)) hx₀_ne
    · exact hrate.1 ⟨by norm_num, le_rfl⟩
  have hEG_lin : Optimization.ConvergesRLinearlyTo xEG 0 ∧
      Optimization.ConvergesRLinearlyTo (fun k ↦ f (xEG k)) (f 0) ∧
      Optimization.ConvergesRLinearlyTo (fun k ↦ gradient f (xEG k)) 0 := by
    rcases hEG_v with ⟨k₀, hk₀⟩ | hrate
    · exfalso
      have h0 := (hk₀ k₀ le_rfl).1
      rw [hxEG_eq k₀, smul_eq_zero] at h0
      exact h0.elim (pow_ne_zero k₀ (by norm_num)) hx₀_ne
    · exact hrate.1 ⟨by norm_num, le_rfl⟩
  exact ⟨f, t, ρ, xUSAM, xEG, hlip, hUSAM_seq, hEG_seq,
    (by simpa [xUSAM] using hx₀_ne), (by simpa [xEG] using hx₀_ne),
    ⟨by norm_num, by norm_num⟩, fun _ ↦ by norm_num, ht_div, ht_le, ht_ge, hKL,
    hUSAM_lin.1, hUSAM_lin.2.1, hUSAM_lin.2.2, hEG_lin.1, hEG_lin.2.1, hEG_lin.2.2⟩

/-- **Remark E.4 strict-generality witness**: Theorem 4.1 applies strictly beyond `C^{1, L}`
objectives and covers constant step sizes. On `ℝ¹`, `f x = (1 / 2) * ‖x‖ ^ 2 - ‖x‖ ^ 4` satisfies
`SatisfiesDescentCondition 1 f` while failing `IsC1LipschitzGrad L' f` for every `L' : ℝ`, yet
the constant-stepsize `IGDr` sequence (`t k = 1 / 4`, `ν = 0`, `x₀ = (1 / 4) • e₀`) satisfies all
hypotheses of Theorem 4.1, has `f (x k) ↛ -∞`, and converges to the stationary point `0`. -/
theorem remark_e_4_strict_generality_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (t : ℕ → ℝ)
      (x g : ℕ → EuclideanSpace ℝ (Fin 1)),
      SatisfiesDescentCondition 1 f ∧
      (∀ L' : ℝ, ¬ IsC1LipschitzGrad L' f) ∧
      IsIGDrSeq f 0 t x g ∧
      x 0 ≠ 0 ∧
      ¬ Summable t ∧
      (∀ᶠ k in atTop, t k ≤ (2 - 2 * (0 : ℝ) - 1) / (1 * (1 + (0 : ℝ)) ^ 2)) ∧
      ¬ Tendsto (fun k ↦ f (x k)) atTop atBot ∧
      Tendsto x atTop (𝓝 0) ∧
      IsStationaryPoint f 0 := by
  let f : Rn 1 → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 - (‖y‖ ^ 2) ^ 2
  let e₀ : Rn 1 := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hgrad_ray : ∀ r : ℝ, gradient f (r • e₀) = (r - 4 * r ^ 3) • e₀ := fun r ↦ by
    have hfg : HasGradientAt f ((r - 4 * r ^ 3) • e₀) (r • e₀) := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hnsq : HasFDerivAt (fun z : Rn 1 ↦ ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ (r • e₀)) (r • e₀) := by
        refine (hasStrictFDerivAt_norm_sq (r • e₀)).hasFDerivAt.congr_fderiv ?_
        ext v; simp [two_smul]
      have h1 := hnsq.const_mul (1 / 2 : ℝ)
      have h2 : HasFDerivAt (fun z : Rn 1 ↦ (‖z‖ ^ 2) ^ 2)
          ((‖r • e₀‖ ^ 2) • ((2 : ℝ) • innerSL ℝ (r • e₀)) +
            (‖r • e₀‖ ^ 2) • ((2 : ℝ) • innerSL ℝ (r • e₀))) (r • e₀) :=
        (hnsq.mul hnsq).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z ↦ sq (‖z‖ ^ 2))
      refine (h1.sub h2).congr_fderiv ?_
      ext v
      simp only [InnerProductSpace.toDual_apply_apply, sub_apply, add_apply, smul_apply,
        innerSL_apply_apply, norm_smul, Real.norm_eq_abs, he₀, mul_one, sq_abs,
        inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
      ring
    exact hfg.gradient
  have hf_desc : SatisfiesDescentCondition 1 f := by
    have hnorm_sq_cd : ContDiff ℝ 1 (fun y : Rn 1 ↦ ‖y‖ ^ 2) := contDiff_norm_sq (𝕜 := ℝ)
    have hh_conv : ConvexOn ℝ Set.univ (fun y : Rn 1 ↦ (‖y‖ ^ 2) ^ 2) := by
      refine ⟨convex_univ, fun y _ z _ a b ha hb hab ↦ ?_⟩
      have htri : ‖a • y + b • z‖ ≤ a * ‖y‖ + b * ‖z‖ :=
        (norm_add_le _ _).trans (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
      have hsq : ‖a • y + b • z‖ ^ 2 ≤ a * ‖y‖ ^ 2 + b * ‖z‖ ^ 2 := by
        have h1 : ‖a • y + b • z‖ ^ 2 ≤ (a * ‖y‖ + b * ‖z‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hd : a * ‖y‖ ^ 2 + b * ‖z‖ ^ 2 - (a * ‖y‖ + b * ‖z‖) ^ 2 =
            a * b * (‖y‖ - ‖z‖) ^ 2 := by
          calc a * ‖y‖ ^ 2 + b * ‖z‖ ^ 2 - (a * ‖y‖ + b * ‖z‖) ^ 2
              = (a + b) * (a * ‖y‖ ^ 2 + b * ‖z‖ ^ 2) - (a * ‖y‖ + b * ‖z‖) ^ 2 := by
                  rw [hab, one_mul]
            _ = a * b * (‖y‖ - ‖z‖) ^ 2 := by ring
        nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖y‖ - ‖z‖))]
      have h4 : (a * ‖y‖ ^ 2 + b * ‖z‖ ^ 2) ^ 2 ≤ a * (‖y‖ ^ 2) ^ 2 + b * (‖z‖ ^ 2) ^ 2 := by
        have hd : a * (‖y‖ ^ 2) ^ 2 + b * (‖z‖ ^ 2) ^ 2 - (a * ‖y‖ ^ 2 + b * ‖z‖ ^ 2) ^ 2 =
            a * b * (‖y‖ ^ 2 - ‖z‖ ^ 2) ^ 2 := by
          calc a * (‖y‖ ^ 2) ^ 2 + b * (‖z‖ ^ 2) ^ 2 - (a * ‖y‖ ^ 2 + b * ‖z‖ ^ 2) ^ 2
              = (a + b) * (a * (‖y‖ ^ 2) ^ 2 + b * (‖z‖ ^ 2) ^ 2) -
                  (a * ‖y‖ ^ 2 + b * ‖z‖ ^ 2) ^ 2 := by rw [hab, one_mul]
            _ = a * b * (‖y‖ ^ 2 - ‖z‖ ^ 2) ^ 2 := by ring
        nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖y‖ ^ 2 - ‖z‖ ^ 2))]
      exact (pow_le_pow_left₀ (sq_nonneg _) hsq 2).trans h4
    have hId : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 1 := by
      rw [map_one]; exact ContinuousLinearMap.norm_id_le
    have hdesc := satisfiesDescentCondition_quad_sub_convex
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 zero_lt_one hId (hnorm_sq_cd.pow 2) hh_conv
    have heq : (fun y : Rn 1 ↦ (1 / 2 : ℝ) *
        ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) y, y⟫ +
        ⟪(0 : Rn 1), y⟫ + 0 - (‖y‖ ^ 2) ^ 2) = f := by
      ext y; simp [f]
    rwa [heq] at hdesc
  have hf_not_lip : ∀ L' : ℝ, ¬ IsC1LipschitzGrad L' f := fun L' hL' ↦ by
    have hlip := hL'.norm_gradient_sub_le
    let R : ℝ := max 1 L'
    have hR1 : 1 ≤ R := le_max_left 1 L'
    have hRL : L' ≤ R := le_max_right 1 L'
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    have hstep := hlip (R • e₀) 0
    have h0 : gradient f 0 = 0 := by simpa using hgrad_ray 0
    rw [hgrad_ray R, h0] at hstep
    simp only [sub_zero, norm_smul, Real.norm_eq_abs, he₀, mul_one] at hstep
    have hR2 : R ≤ R ^ 2 := by nlinarith
    have hR3 : R ^ 2 ≤ R ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hR1 (sq_nonneg R)]
    have hneg : R - 4 * R ^ 3 < 0 := by linarith
    rw [abs_of_neg hneg, abs_of_pos hR_pos] at hstep
    nlinarith
  let r : ℕ → ℝ := Nat.rec (1 / 4) fun _ rk ↦ rk * (3 / 4 + rk ^ 2)
  have hr_bounds : ∀ k, 0 ≤ r k ∧ r k ≤ (13 / 16 : ℝ) ^ k * (1 / 4) := fun k ↦ by
    induction k with
    | zero => norm_num [r]
    | succ k ih =>
      have hpow_le : (13 / 16 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hrk_le : r k ≤ 1 / 4 := ih.2.trans (by nlinarith)
      have hrk_sq : r k ^ 2 ≤ 1 / 16 := by nlinarith [ih.1]
      have hfactor : 3 / 4 + r k ^ 2 ≤ 13 / 16 := by linarith
      refine ⟨mul_nonneg ih.1 (by nlinarith [ih.1]), ?_⟩
      calc r (k + 1) = r k * (3 / 4 + r k ^ 2) := rfl
        _ ≤ ((13 / 16 : ℝ) ^ k * (1 / 4)) * (13 / 16) :=
            mul_le_mul ih.2 hfactor (by nlinarith [ih.1]) (by positivity)
        _ = (13 / 16 : ℝ) ^ (k + 1) * (1 / 4) := by rw [pow_succ']; ring
  let t : ℕ → ℝ := fun _ ↦ 1 / 4
  let x : ℕ → Rn 1 := fun k ↦ r k • e₀
  let g : ℕ → Rn 1 := fun k ↦ gradient f (x k)
  have hx_step : ∀ k, x (k + 1) = x k - t k • g k := fun k ↦ by
    dsimp [x, g, t]
    rw [hgrad_ray (r k), smul_smul, ← sub_smul]
    congr 1
    change r k * (3 / 4 + r k ^ 2) = r k - (1 / 4 : ℝ) * (r k - 4 * r k ^ 3)
    ring
  have higdr : IsIGDrSeq f 0 t x g :=
    isIGDrSeq_iff.2 ⟨le_rfl, fun _ ↦ by norm_num, hx_step, fun k ↦ by simp [g]⟩
  have hx0_ne : x 0 ≠ 0 := by
    intro h0
    have : ‖x 0‖ = 0 := by rw [h0, norm_zero]
    simp [x, r, norm_smul, he₀] at this
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ (13 / 16 : ℝ) ^ k * (1 / 4)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ (13 / 16 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using h0.mul_const (1 / 4 : ℝ)
    exact squeeze_zero (fun k ↦ (hr_bounds k).1) (fun k ↦ (hr_bounds k).2) hpow
  have hx_lim : Tendsto x atTop (𝓝 0) := by
    simpa [x] using hr_lim.smul_const e₀
  have hnot_bot : ¬ Tendsto (fun k ↦ f (x k)) atTop atBot := by
    intro hbot
    have hflim : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f 0)) :=
      (hf_desc.continuous.tendsto 0).comp hx_lim
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hflim (Ioi_mem_nhds (sub_one_lt (f 0))))
    obtain ⟨N₂, hN₂⟩ := Filter.tendsto_atTop_atBot.1 hbot (f 0 - 2)
    linarith [mem_Ioi.1 (hN₁ (max N₁ N₂) (le_max_left _ _)),
      hN₂ (max N₁ N₂) (le_max_right _ _)]
  have hstat0 : IsStationaryPoint f 0 :=
    isStationaryPoint_iff.2 (by simpa using hgrad_ray 0)
  exact ⟨f, t, x, g, hf_desc, hf_not_lip, higdr, hx0_ne, not_summable_const_pos (by norm_num),
    Filter.Eventually.of_forall fun _ ↦ by norm_num, hnot_bot, hx_lim, hstat0⟩

end Papers.arxiv_2401_08060
