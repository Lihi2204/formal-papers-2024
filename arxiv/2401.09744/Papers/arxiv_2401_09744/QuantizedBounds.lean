module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhongxuan Yang, Xiaojun Huang, "A note on weak Banach mean equicoontinuity",
arXiv:2401.09744 (v1), https://arxiv.org/abs/2401.09744v1. Original paper copyright (c) 2024
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_09744.Replication

/-!
# Quantized Orbit Matching Bounds (Lemma 4.3, Claim 1, Lemma 4.4, Lemma 4.5)

This module proves the finite-window quantized permutation-matching estimates from Section 4 of
Yang and Huang, *A note on weak Banach mean equicontinuity* (`arXiv:2401.09744`, v1), used to
establish Theorem 4.2 (`UniformlyGeneric.lean`):

1. **Lemma 4.3 (`permMatchAvg_quantized_approx`)**: Upper bound on the matching average between an
   orbit segment `k ↦ T^[k] z` and its partition-quantized sequence
   `k ↦ quantizePt U rep z (T^[k] z)`.
2. **Claim 1 (`card_visits_ge_mul_truncated`)**: Lower bound `⌈(a - β)(n - m)⌉ * counts' r` on the
   number of visits of `T^[k] z` (`k ∈ [m, n)`) to each partition cell `U r`.
3. **Lemma 4.5 (`permMatchAvg_quantized_upper_bound`)**: Upper bound on `permMatchAvg m n xhat yhat`
   in terms of `(a - β)` times the template matching cost `D_template`.
4. **Lemma 4.4 (`permMatchAvg_quantized_lower_bound`)**: Matching lower bound on
   `permMatchAvg m n xhat yhat` via the Birkhoff–von Neumann subset-replication identity
   (`inf_bij_subset_replicate`).

## Main declarations

- `Papers.arxiv_2401_09744.permMatchAvg_quantized_approx` (Lemma 4.3).
- `Papers.arxiv_2401_09744.card_visits_ge_mul_truncated` (Claim 1).
- `Papers.arxiv_2401_09744.permMatchAvg_quantized_lower_bound` (Lemma 4.4).
- `Papers.arxiv_2401_09744.permMatchAvg_quantized_upper_bound` (Lemma 4.5).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.09744v1`), Section 4:
- Lemma 4.3 (`main.tex:621-656`): `permMatchAvg_quantized_approx`.
- Claim 1 (`main.tex:708-749`): `card_visits_ge_mul_truncated`.
- Lemma 4.4 (`main.tex:699-844`): `permMatchAvg_quantized_lower_bound`.
- Lemma 4.5 (`main.tex:846-898`): `permMatchAvg_quantized_upper_bound`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology

namespace Papers.arxiv_2401_09744

section Section4Bounds

/-- **Lemma 4.3**: Quantization approximation error on window `[m, n)`. If `U` is a pairwise
disjoint family of `r₀` cells of diameter `≤ ε` with total `μ`-measure `≥ 1 - ε` and visit
frequencies `> μ(U r) - β` on `[m, n)`, then the matching average between the quantized orbit and
the true orbit is at most `ε + diam(X) * ε + diam(X) * r₀ * β`. -/
theorem permMatchAvg_quantized_approx {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] {r₀ : ℕ} (T : X → X) {U : Fin r₀ → Set X}
    (hU_disj : Pairwise fun i j ↦ Disjoint (U i) (U j))
    (rep : Fin r₀ → X) (hrep : ∀ r, rep r ∈ U r)
    {ε β : ℝ} (hε : 0 < ε) (hU_diam : ∀ r, Metric.diam (U r) ≤ ε)
    (μ : ProbabilityMeasure X) (hU_sum : 1 - ε ≤ ∑ r : Fin r₀, ((μ : Measure X) (U r)).toReal)
    {m n : ℕ} (hmn : m < n) (z fallback : X)
    (hfreq : ∀ r : Fin r₀,
      ((μ : Measure X) (U r)).toReal - β <
        banachTimeAvg T ((U r).indicator 1) m n z) :
    permMatchAvg m n (fun k ↦ quantizePt U rep fallback (T^[k] z)) (fun k ↦ T^[k] z) ≤
      ε + Metric.diam (Set.univ : Set X) * ε + Metric.diam (Set.univ : Set X) * (r₀ : ℝ) * β := by
  classical
  set M : ℝ := Metric.diam (Set.univ : Set X)
  have hM : 0 ≤ M := Metric.diam_nonneg
  set L : ℕ := n - m
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  let zhat : ℕ → X := fun k ↦ quantizePt U rep fallback (T^[k] z)
  let good : Finset (Finset.Ico m n) :=
    Finset.univ.filter fun k : Finset.Ico m n ↦ ∃ r : Fin r₀, T^[k.1] z ∈ U r
  let bad : Finset (Finset.Ico m n) :=
    Finset.univ.filter fun k : Finset.Ico m n ↦ ¬ ∃ r : Fin r₀, T^[k.1] z ∈ U r
  have hgood_le : ∑ k ∈ good, dist (zhat k.1) (T^[k.1] z) ≤ (good.card : ℝ) * ε := by
    calc
      ∑ k ∈ good, dist (zhat k.1) (T^[k.1] z) ≤ ∑ _k ∈ good, ε :=
        Finset.sum_le_sum fun k hk ↦ by
          obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hk).2
          have hq : zhat k.1 = rep r := quantizePt_eq_of_mem hU_disj rep fallback hr
          rw [hq]
          exact (Metric.dist_le_diam_of_mem
            (isCompact_univ.isBounded.subset (subset_univ _)) (hrep r) hr).trans (hU_diam r)
      _ = (good.card : ℝ) * ε := by simp
  have hcard_add : good.card + bad.card = L := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Finset.Ico m n)))
      (p := fun k : Finset.Ico m n ↦ ∃ r : Fin r₀, T^[k.1] z ∈ U r)
    have huniv : (Finset.univ : Finset (Finset.Ico m n)).card = L := by
      simp [L, Nat.card_Ico]
    exact h1.trans huniv
  have hbad_card : (bad.card : ℝ) = (L : ℝ) - (good.card : ℝ) := by
    have hle : good.card ≤ L := by omega
    have hsub : bad.card = L - good.card := by omega
    rw [hsub, Nat.cast_sub hle]
  have hbad_le : ∑ k ∈ bad, dist (zhat k.1) (T^[k.1] z) ≤ ((L : ℝ) - (good.card : ℝ)) * M := by
    calc
      ∑ k ∈ bad, dist (zhat k.1) (T^[k.1] z) ≤ ∑ _k ∈ bad, M :=
        Finset.sum_le_sum fun _ _ ↦
          Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
      _ = (bad.card : ℝ) * M := by simp
      _ = ((L : ℝ) - (good.card : ℝ)) * M := by rw [hbad_card]
  have hgood_card_ge : ((1 - ε) - (r₀ : ℝ) * β) * (L : ℝ) ≤ (good.card : ℝ) := by
    have hdisj_f : Pairwise fun i j : Fin r₀ ↦
        Disjoint (Finset.univ.filter fun k : Finset.Ico m n ↦ T^[k.1] z ∈ U i)
          (Finset.univ.filter fun k : Finset.Ico m n ↦ T^[k.1] z ∈ U j) := fun i j hij ↦
      Finset.disjoint_left.mpr fun k hki hkj ↦
        Set.disjoint_left.mp (hU_disj hij)
          (Finset.mem_filter.mp hki).2 (Finset.mem_filter.mp hkj).2
    have hgood_eq : good = Finset.univ.biUnion
        (fun r : Fin r₀ ↦ Finset.univ.filter fun k : Finset.Ico m n ↦ T^[k.1] z ∈ U r) := by
      ext k; simp [good]
    have hcard_sum : (good.card : ℝ) =
        ∑ r : Fin r₀, ((Finset.univ.filter fun k : Finset.Ico m n ↦
          T^[k.1] z ∈ U r).card : ℝ) := by
      rw [hgood_eq, Finset.card_biUnion (fun i _ j _ hij ↦ hdisj_f hij), Nat.cast_sum]
    have hterm : ∀ r : Fin r₀,
        (((μ : Measure X) (U r)).toReal - β) * (L : ℝ) ≤
          ((Finset.univ.filter fun k : Finset.Ico m n ↦ T^[k.1] z ∈ U r).card : ℝ) := by
      intro r
      have havg_eq : ((Finset.univ.filter fun k : Finset.Ico m n ↦ T^[k.1] z ∈ U r).card : ℝ) =
          banachTimeAvg T ((U r).indicator 1) m n z * (L : ℝ) := by
        rw [banachTimeAvg_def, div_mul_cancel₀ _ hL_pos.ne', Finset.card_filter, Nat.cast_sum,
          ← Finset.sum_coe_sort (Finset.Ico m n)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : T^[k.1] z ∈ U r <;> simp [Set.indicator, hk]
      rw [havg_eq]
      exact (mul_lt_mul_of_pos_right (hfreq r) hL_pos).le
    rw [hcard_sum]
    calc
      ((1 - ε) - (r₀ : ℝ) * β) * (L : ℝ)
        ≤ (∑ r : Fin r₀, (((μ : Measure X) (U r)).toReal - β)) * (L : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ hL_pos.le
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          linarith
      _ = ∑ r : Fin r₀, (((μ : Measure X) (U r)).toReal - β) * (L : ℝ) := Finset.sum_mul _ _ _
      _ ≤ ∑ r : Fin r₀, ((Finset.univ.filter fun k : Finset.Ico m n ↦
            T^[k.1] z ∈ U r).card : ℝ) := Finset.sum_le_sum fun r _ ↦ hterm r
  have hgood_le_L : (good.card : ℝ) ≤ (L : ℝ) := by
    have : good.card ≤ (Finset.univ : Finset (Finset.Ico m n)).card := Finset.card_le_univ good
    simpa [L, Nat.card_Ico] using (Nat.cast_le (α := ℝ)).mpr this
  have h1 : (good.card : ℝ) * ε ≤ (L : ℝ) * ε := mul_le_mul_of_nonneg_right hgood_le_L hε.le
  have h2 : ((L : ℝ) - (good.card : ℝ)) * M ≤ (ε + (r₀ : ℝ) * β) * (L : ℝ) * M := by
    refine mul_le_mul_of_nonneg_right ?_ hM
    nlinarith
  rw [permMatchAvg_def, div_le_iff₀ hL_pos]
  refine (permMatchSum_le m n zhat (fun k ↦ T^[k] z) 1).trans ?_
  have hsplit : ∑ k : Finset.Ico m n, dist (zhat k.1) (T^[k.1] z) =
      ∑ k ∈ good, dist (zhat k.1) (T^[k.1] z) +
      ∑ k ∈ bad, dist (zhat k.1) (T^[k.1] z) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Finset.Ico m n ↦ ∃ r : Fin r₀, T^[k.1] z ∈ U r)
      (fun k : Finset.Ico m n ↦ dist (zhat k.1) (T^[k.1] z))).symm
  calc
    ∑ k : Finset.Ico m n, dist (zhat k.1) (T^[((1 : Equiv.Perm (Finset.Ico m n)) k).1] z)
      = ∑ k : Finset.Ico m n, dist (zhat k.1) (T^[k.1] z) := by simp
    _ = ∑ k ∈ good, dist (zhat k.1) (T^[k.1] z) +
        ∑ k ∈ bad, dist (zhat k.1) (T^[k.1] z) := hsplit
    _ ≤ (good.card : ℝ) * ε + ((L : ℝ) - (good.card : ℝ)) * M := add_le_add hgood_le hbad_le
    _ ≤ (L : ℝ) * ε + (ε + (r₀ : ℝ) * β) * (L : ℝ) * M := add_le_add h1 h2
    _ = (ε + M * ε + M * (r₀ : ℝ) * β) * (L : ℝ) := by ring

/-- **Claim 1**: For `n - m` large enough, each `U r` is visited at least `l * counts' r` times in
`[m, n)`, where `l = ⌈(a - β)(n - m)⌉`. -/
theorem card_visits_ge_mul_truncated {X : Type*} [MeasurableSpace X] {r₀ : ℕ} (T : X → X)
    {U : Fin r₀ → Set X} (μ : ProbabilityMeasure X) {a β : ℝ}
    (counts counts' : Fin r₀ → ℕ)
    (hcounts_pos : ∀ r, 1 ≤ counts r)
    (hcounts_lo : ∀ r, a * (counts r : ℝ) ≤ ((μ : Measure X) (U r)).toReal)
    (hcounts'_le : ∀ r, counts' r ≤ counts r)
    {m n : ℕ} (hmn : m < n) (z : X) {Nmax : ℕ}
    (hNmax_bd : ∀ r, counts r ≤ Nmax)
    (hNmax : (Nmax : ℝ) < β * ((n - m : ℕ) : ℝ))
    (hL_ab : (1 : ℝ) ≤ (a - β) * ((n - m : ℕ) : ℝ))
    (hfreq : ∀ r : Fin r₀,
      ((μ : Measure X) (U r)).toReal - β < banachTimeAvg T ((U r).indicator 1) m n z) :
    ∀ r : Fin r₀,
      Nat.ceil ((a - β) * ((n - m : ℕ) : ℝ)) * counts' r ≤
        (let _ := Classical.propDecidable
         Finset.univ.filter fun k : Finset.Ico m n ↦ T^[k.1] z ∈ U r).card := by
  classical
  intro r
  set L : ℕ := n - m
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  set l : ℕ := Nat.ceil ((a - β) * (L : ℝ))
  have hl_lt : (l : ℝ) < (a - β) * (L : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
  have havg_eq : ((Finset.univ.filter fun k : Finset.Ico m n ↦ T^[k.1] z ∈ U r).card : ℝ) =
      banachTimeAvg T ((U r).indicator 1) m n z * (L : ℝ) := by
    rw [banachTimeAvg_def, div_mul_cancel₀ _ hL_pos.ne', Finset.card_filter, Nat.cast_sum,
      ← Finset.sum_coe_sort (Finset.Ico m n)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : T^[k.1] z ∈ U r <;> simp [Set.indicator, hk]
  have hge : a * (counts r : ℝ) * (L : ℝ) - β * (L : ℝ) ≤
      ((Finset.univ.filter fun k : Finset.Ico m n ↦ T^[k.1] z ∈ U r).card : ℝ) := by
    rw [havg_eq]
    have h1 := (mul_lt_mul_of_pos_right (hfreq r) hL_pos).le
    have h2 := hcounts_lo r
    nlinarith
  rcases eq_or_lt_of_le (hcounts_pos r) with h1 | hgt1
  · have hle1 : counts' r ≤ 1 := (hcounts'_le r).trans_eq h1.symm
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1'
    · simp [h0]
    · rw [h1', mul_one]
      refine Nat.ceil_le.mpr ?_
      rw [← h1] at hge
      push_cast at hge
      linarith
  · have hc_ge2 : (1 : ℝ) ≤ (counts r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (counts r : ℝ) := by exact_mod_cast hgt1
      linarith
    have hc_le_N : (counts r : ℝ) ≤ (Nmax : ℝ) := by exact_mod_cast hNmax_bd r
    have hstep : (l : ℝ) * (counts r : ℝ) ≤
        ((Finset.univ.filter fun k : Finset.Ico m n ↦ T^[k.1] z ∈ U r).card : ℝ) := by
      have hdiff : (l : ℝ) - (a - β) * (L : ℝ) ≤ 1 := by linarith
      nlinarith
    have hnat : l * counts r ≤
        (Finset.univ.filter fun k : Finset.Ico m n ↦ T^[k.1] z ∈ U r).card := by
      exact_mod_cast hstep
    exact (Nat.mul_le_mul_left l (hcounts'_le r)).trans hnat

/-- **Lemma 4.5**: Upper bound on the quantized permutation-matching average
`permMatchAvg m n xhat yhat` on window `[m, n)`. -/
theorem permMatchAvg_quantized_upper_bound {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {s₀ K m n l : ℕ} (hmn : m < n) (hl_pos : 0 < l)
    {V : Fin s₀ → Set X} (hV_disj : Pairwise fun i j ↦ Disjoint (V i) (V j))
    (yrep : Fin s₀ → X) (y : X) (T : X → X)
    (xhat yhat : ℕ → X) (hyhat : ∀ k, yhat k = quantizePt V yrep y (T^[k] y))
    (xbar ybar : Fin K → X)
    (A : Finset (Finset.Ico m n)) (hA_card : A.card = K * l)
    (φA : ↥A → Fin K)
    (hφA_val : ∀ k : ↥A, xhat k.1.1 = xbar (φA k))
    (hφA_card : ∀ i : Fin K, (Finset.univ.filter fun k : ↥A ↦ φA k = i).card = l)
    (By : Fin s₀ → Finset (Finset.Ico m n))
    (hBy_mem : ∀ s k, k ∈ By s → T^[k.1] y ∈ V s)
    (hBy_disj : Pairwise fun i j ↦ Disjoint (By i) (By j))
    (ms' : Fin s₀ → ℕ) (hms'_sum : ∑ s : Fin s₀, ms' s = K)
    (hBy_card : ∀ s, (By s).card = l * ms' s)
    (fY : Fin K → Fin s₀) (hfY_ybar : ∀ i, ybar i = yrep (fY i))
    (hfY : ∀ s, (Finset.univ.filter fun i : Fin K ↦ fY i = s).card = ms' s)
    {a β ε : ℝ} (hab_nn : 0 ≤ a - β)
    (hl_lt : (l : ℝ) < (a - β) * ((n - m : ℕ) : ℝ) + 1)
    (h415 : (((n - m : ℕ) : ℝ) - (K : ℝ) * (l : ℝ)) ≤
      (2 * ε + (K : ℝ) * β) * ((n - m : ℕ) : ℝ)) :
    permMatchAvg m n xhat yhat ≤
      (a - β) * (⨅ τ : Equiv.Perm (Fin K), ∑ i : Fin K, dist (xbar i) (ybar (τ i))) +
        Metric.diam (Set.univ : Set X) * (K : ℝ) / ((n - m : ℕ) : ℝ) +
        2 * Metric.diam (Set.univ : Set X) * ε +
        Metric.diam (Set.univ : Set X) * (K : ℝ) * β := by
  classical
  set M : ℝ := Metric.diam (Set.univ : Set X)
  have hM : 0 ≤ M := Metric.diam_nonneg
  set L : ℕ := n - m
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  set D_template : ℝ := ⨅ τ : Equiv.Perm (Fin K), ∑ i : Fin K, dist (xbar i) (ybar (τ i))
  have hD_nn : 0 ≤ D_template := le_ciInf fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg
  let B0 : Finset (Finset.Ico m n) := Finset.univ.biUnion By
  have hB0_card : B0.card = K * l := by
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hBy_disj hij)]
    simp_rw [hBy_card]
    rw [← Finset.mul_sum, hms'_sum, mul_comm]
  have hKl_le_L : K * l ≤ L := by
    have h1 : A.card ≤ (Finset.univ : Finset (Finset.Ico m n)).card := Finset.card_le_univ A
    simpa [hA_card, L, Nat.card_Ico] using h1
  obtain ⟨ψB0, hψB0_val0, hψB0_card⟩ := exists_fiber_map_of_biUnion_card_eq
    hV_disj yrep y (fun k : Finset.Ico m n ↦ T^[k.1] y) By
    hBy_mem hBy_disj ms' hBy_card fY hfY
  have hψB0_val : ∀ k : ↥B0, yhat k.1.1 = ybar (ψB0 k) := fun k ↦
    (hyhat k.1.1).trans ((hψB0_val0 k).trans (hfY_ybar (ψB0 k)).symm)
  have hinf := inf_bij_subset_replicate hl_pos A B0 xhat yhat xbar ybar φA ψB0
    hφA_val hψB0_val hφA_card hψB0_card
  have hneAB : Nonempty (A ≃ B0) := ⟨Fintype.equivOfCardEq (by simp [hA_card, hB0_card])⟩
  obtain ⟨eAB, _, heAB_min⟩ := Finset.exists_min_image Finset.univ
    (fun e : A ≃ B0 ↦ ∑ k : A, dist (xhat k.1.1) (yhat (e k).1.1))
    (Finset.univ_nonempty_iff.mpr hneAB)
  have heAB_cost : ∑ k : A, dist (xhat k.1.1) (yhat (eAB k).1.1) = (l : ℝ) * D_template := by
    rw [← hinf]
    exact le_antisymm (le_ciInf fun e ↦ heAB_min e (Finset.mem_univ e))
      (ciInf_le (Set.finite_range _).bddBelow eAB)
  have hcompl_card : (Finset.univ \ A).card = (Finset.univ \ B0).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), hA_card, hB0_card]
  let eC : (Finset.univ \ A : Finset (Finset.Ico m n)) ≃
      (Finset.univ \ B0 : Finset (Finset.Ico m n)) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcompl_card)
  let σfun : Finset.Ico m n → Finset.Ico m n := fun k ↦
    if hk : k ∈ A then (eAB ⟨k, hk⟩).1
    else (eC ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩).1
  have hσ_inj : Injective σfun := by
    intro k₁ k₂ h
    by_cases h1 : k₁ ∈ A <;> by_cases h2 : k₂ ∈ A
    · simp only [σfun, dite_eq_left h1, dite_eq_left h2] at h
      exact congrArg Subtype.val (eAB.injective (Subtype.ext h))
    · exfalso
      have hm1 : σfun k₁ ∈ B0 := by
        simp only [σfun, dite_eq_left h1]; exact (eAB ⟨k₁, h1⟩).2
      have hm2 : σfun k₂ ∈ Finset.univ \ B0 := by
        simp only [σfun, dite_eq_right h2]
        exact (eC ⟨k₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k₂, h2⟩⟩).2
      exact (Finset.mem_sdiff.mp hm2).2 (h ▸ hm1)
    · exfalso
      have hm2 : σfun k₂ ∈ B0 := by
        simp only [σfun, dite_eq_left h2]; exact (eAB ⟨k₂, h2⟩).2
      have hm1 : σfun k₁ ∈ Finset.univ \ B0 := by
        simp only [σfun, dite_eq_right h1]
        exact (eC ⟨k₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k₁, h1⟩⟩).2
      exact (Finset.mem_sdiff.mp hm1).2 (h.symm ▸ hm2)
    · simp only [σfun, dite_eq_right h1, dite_eq_right h2] at h
      exact congrArg Subtype.val (eC.injective (Subtype.ext h))
  let σ : Equiv.Perm (Finset.Ico m n) :=
    Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσ_inj)
  rw [permMatchAvg_def, div_le_iff₀ hL_pos]
  refine (permMatchSum_le m n xhat yhat σ).trans ?_
  have hsplit : ∑ k : Finset.Ico m n, dist (xhat k.1) (yhat (σ k).1) =
      ∑ k ∈ A, dist (xhat k.1) (yhat (σ k).1) +
      ∑ k ∈ Finset.univ \ A, dist (xhat k.1) (yhat (σ k).1) := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ A)]
  rw [hsplit]
  have hA_sum : ∑ k ∈ A, dist (xhat k.1) (yhat (σ k).1) = (l : ℝ) * D_template := by
    rw [← heAB_cost, ← Finset.sum_coe_sort A]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change dist (xhat k.1.1) (yhat (σfun k.1).1) = _
    simp only [σfun, dite_eq_left k.2]
  have hC_sum : ∑ k ∈ Finset.univ \ A, dist (xhat k.1) (yhat (σ k).1) ≤
      ((L : ℝ) - (K : ℝ) * (l : ℝ)) * M := by
    have hC_card : ((Finset.univ \ A).card : ℝ) = (L : ℝ) - (K : ℝ) * (l : ℝ) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A)]
      have huniv : (Finset.univ : Finset (Finset.Ico m n)).card = L := by
        simp [L, Nat.card_Ico]
      rw [huniv, hA_card, Nat.cast_sub hKl_le_L, Nat.cast_mul]
    calc
      ∑ k ∈ Finset.univ \ A, dist (xhat k.1) (yhat (σ k).1)
        ≤ ∑ _k ∈ Finset.univ \ A, M :=
          Finset.sum_le_sum fun _ _ ↦
            Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
      _ = ((Finset.univ \ A).card : ℝ) * M := by simp
      _ = ((L : ℝ) - (K : ℝ) * (l : ℝ)) * M := by rw [hC_card]
  have hD_le : D_template ≤ (K : ℝ) * M := by
    refine (ciInf_le (Set.finite_range _).bddBelow 1).trans ?_
    calc
      ∑ i : Fin K, dist (xbar i) (ybar i) ≤ ∑ _i : Fin K, M :=
        Finset.sum_le_sum fun _ _ ↦
          Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
      _ = (K : ℝ) * M := by simp
  have hl_bound : (l : ℝ) * D_template ≤ (a - β) * (L : ℝ) * D_template + (K : ℝ) * M := by
    have h1 : (l : ℝ) * D_template ≤ ((a - β) * (L : ℝ) + 1) * D_template :=
      mul_le_mul_of_nonneg_right hl_lt.le hD_nn
    have _ := hab_nn
    nlinarith
  have hC_bound : ((L : ℝ) - (K : ℝ) * (l : ℝ)) * M ≤
      (2 * ε + (K : ℝ) * β) * (L : ℝ) * M :=
    mul_le_mul_of_nonneg_right h415 hM
  rw [hA_sum]
  have hrhs : ((a - β) * D_template + M * (K : ℝ) / (L : ℝ) + 2 * M * ε + M * (K : ℝ) * β) *
        (L : ℝ) =
      (a - β) * (L : ℝ) * D_template + M * (K : ℝ) +
        (2 * ε + (K : ℝ) * β) * (L : ℝ) * M := by
    field_simp [hL_pos.ne']
    ring
  linarith

/-- **Lemma 4.4**: Lower bound on the quantized permutation-matching average
`permMatchAvg m n xhat yhat` on window `[m, n)`. -/
theorem permMatchAvg_quantized_lower_bound {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] {s₀ K m n l : ℕ} (hmn : m < n) (hl_pos : 0 < l)
    {V : Fin s₀ → Set X} (hV_disj : Pairwise fun i j ↦ Disjoint (V i) (V j))
    (yrep : Fin s₀ → X) (y : X) (T : X → X) (μy : ProbabilityMeasure X)
    (xhat yhat : ℕ → X) (hyhat : ∀ k, yhat k = quantizePt V yrep y (T^[k] y))
    (xbar ybar : Fin K → X)
    (A : Finset (Finset.Ico m n)) (hA_card : A.card = K * l)
    (φA : ↥A → Fin K)
    (hφA_val : ∀ k : ↥A, xhat k.1.1 = xbar (φA k))
    (hφA_card : ∀ i : Fin K, (Finset.univ.filter fun k : ↥A ↦ φA k = i).card = l)
    (ms ms' : Fin s₀ → ℕ) {a β : ℝ}
    (hms_lo : ∀ s, a * (ms s : ℝ) ≤ ((μy : Measure X) (V s)).toReal)
    (hms'_le : ∀ s, ms' s ≤ ms s)
    (hms'_sum : ∑ s : Fin s₀, ms' s = K)
    (hfy : ∀ s : Fin s₀,
      ((μy : Measure X) (V s)).toReal - β < banachTimeAvg T ((V s).indicator 1) m n y)
    (hclaim1_y : ∀ s : Fin s₀,
      l * ms' s ≤
        (let _ := Classical.propDecidable
         Finset.univ.filter fun k : Finset.Ico m n ↦ T^[k.1] y ∈ V s).card)
    (fY : Fin K → Fin s₀) (hfY_ybar : ∀ i, ybar i = yrep (fY i))
    (hfY : ∀ s, (Finset.univ.filter fun i : Fin K ↦ fY i = s).card = ms' s)
    {ε : ℝ} (hβ : 0 < β)
    (hl_ge : (a - β) * ((n - m : ℕ) : ℝ) ≤ (l : ℝ))
    (hl_lt : (l : ℝ) < (a - β) * ((n - m : ℕ) : ℝ) + 1)
    (h415 : (((n - m : ℕ) : ℝ) - (K : ℝ) * (l : ℝ)) ≤
      (2 * ε + (K : ℝ) * β) * ((n - m : ℕ) : ℝ)) :
    (a - β) * (⨅ τ : Equiv.Perm (Fin K), ∑ i : Fin K, dist (xbar i) (ybar (τ i))) -
        Metric.diam (Set.univ : Set X) * (K : ℝ) / ((n - m : ℕ) : ℝ) -
        2 * Metric.diam (Set.univ : Set X) * ε -
        Metric.diam (Set.univ : Set X) * (K : ℝ) * β ≤
      permMatchAvg m n xhat yhat := by
  classical
  set M : ℝ := Metric.diam (Set.univ : Set X)
  have hM : 0 ≤ M := Metric.diam_nonneg
  set L : ℕ := n - m
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  set D_template : ℝ := ⨅ τ : Equiv.Perm (Fin K), ∑ i : Fin K, dist (xbar i) (ybar (τ i))
  have hD_nn : 0 ≤ D_template := le_ciInf fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg
  have hKl_le_L : K * l ≤ L := by
    have h1 : A.card ≤ (Finset.univ : Finset (Finset.Ico m n)).card := Finset.card_le_univ A
    simpa [hA_card, L, Nat.card_Ico] using h1
  obtain ⟨σ₁, hσ₁⟩ := exists_perm_eq_permMatchSum m n xhat yhat
  let Gy : Fin s₀ → Finset (Finset.Ico m n) := fun s ↦
    Finset.univ.filter fun k : Finset.Ico m n ↦ T^[k.1] y ∈ V s
  let GσA : Fin s₀ → Finset (Finset.Ico m n) := fun s ↦
    A.filter fun k : Finset.Ico m n ↦ T^[(σ₁ k).1] y ∈ V s
  let GσC : Fin s₀ → Finset (Finset.Ico m n) := fun s ↦
    (Finset.univ \ A).filter fun k : Finset.Ico m n ↦ T^[(σ₁ k).1] y ∈ V s
  have hGy_disj : Pairwise fun i j ↦ Disjoint (Gy i) (Gy j) := fun i j hij ↦
    Finset.disjoint_left.mpr fun k hki hkj ↦
      Set.disjoint_left.mp (hV_disj hij)
        (Finset.mem_filter.mp hki).2 (Finset.mem_filter.mp hkj).2
  have hGσA_disj : Pairwise fun i j ↦ Disjoint (GσA i) (GσA j) := fun i j hij ↦
    Finset.disjoint_left.mpr fun k hki hkj ↦
      Set.disjoint_left.mp (hV_disj hij)
        (Finset.mem_filter.mp hki).2 (Finset.mem_filter.mp hkj).2
  have hGσC_disj : Pairwise fun i j ↦ Disjoint (GσC i) (GσC j) := fun i j hij ↦
    Finset.disjoint_left.mpr fun k hki hkj ↦
      Set.disjoint_left.mp (hV_disj hij)
        (Finset.mem_filter.mp hki).2 (Finset.mem_filter.mp hkj).2
  have hb_sum_le : ∑ s : Fin s₀, (GσC s).card ≤ L - K * l := by
    have hsub : Finset.univ.biUnion GσC ⊆ Finset.univ \ A := fun k hk ↦ by
      obtain ⟨s, _, hks⟩ := Finset.mem_biUnion.mp hk
      exact (Finset.mem_filter.mp hks).1
    have h1 : ∑ s : Fin s₀, (GσC s).card = (Finset.univ.biUnion GσC).card :=
      (Finset.card_biUnion (fun i _ j _ hij ↦ hGσC_disj hij)).symm
    have h2 : (Finset.univ \ A).card = L - K * l := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A)]
      have huniv : (Finset.univ : Finset (Finset.Ico m n)).card = L := by
        simp [L, Nat.card_Ico]
      rw [huniv, hA_card]
    exact (h1 ▸ Finset.card_le_card hsub).trans_eq h2
  have hGsum_eq : ∀ s : Fin s₀, (GσA s).card + (GσC s).card = (Gy s).card := fun s ↦ by
    have h1 : (GσA s).card + (GσC s).card =
        (Finset.univ.filter fun k : Finset.Ico m n ↦ T^[(σ₁ k).1] y ∈ V s).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext k
        simp only [GσA, GσC, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
          Finset.mem_univ, true_and]
        by_cases hkA : k ∈ A <;> simp [hkA]
      · refine Finset.disjoint_left.mpr fun k h1 h2 ↦
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
    rw [h1]
    refine Finset.card_bij (fun k _ ↦ σ₁ k) ?_ ?_ ?_
    · intro k hk; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
    · intro _ _ _ _ h; exact σ₁.injective h
    · intro j hj
      exact ⟨σ₁.symm j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩
  have hKeep_ex : ∀ s : Fin s₀,
      ∃ K_s ⊆ GσA s, K_s.card = min (GσA s).card (l * ms' s) := fun s ↦
    Finset.exists_subset_card_eq (min_le_left _ _)
  choose Keep hKeep_sub hKeep_card using hKeep_ex
  have hExtraB_ex : ∀ s : Fin s₀,
      ∃ E_s ⊆ Gy s \ (Keep s).image σ₁, E_s.card = l * ms' s - (Keep s).card := fun s ↦ by
    refine Finset.exists_subset_card_eq ?_
    have hsub : (Keep s).image σ₁ ⊆ Gy s := fun j hj ↦ by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hKeep_sub s hk)).2⟩
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ σ₁.injective]
    have hcl : l * ms' s ≤ (Gy s).card := by
      simpa [Gy] using hclaim1_y s
    omega
  choose ExtraB hExtraB_sub hExtraB_card using hExtraB_ex
  let Bs : Fin s₀ → Finset (Finset.Ico m n) := fun s ↦ (Keep s).image σ₁ ∪ ExtraB s
  have hBs_sub : ∀ s, Bs s ⊆ Gy s := fun s ↦
    Finset.union_subset
      (fun j hj ↦ by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hKeep_sub s hk)).2⟩)
      ((hExtraB_sub s).trans Finset.sdiff_subset)
  have hBs_card : ∀ s, (Bs s).card = l * ms' s := fun s ↦ by
    rw [Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ σ₁.injective, hExtraB_card s]
      have : (Keep s).card ≤ l * ms' s := (hKeep_card s).le.trans (min_le_right _ _)
      omega
    · exact Finset.disjoint_right.mpr fun j hj ↦
        (Finset.mem_sdiff.mp (hExtraB_sub s hj)).2
  have hBs_disj : Pairwise fun i j ↦ Disjoint (Bs i) (Bs j) := fun i j hij ↦
    (hGy_disj hij).mono (hBs_sub i) (hBs_sub j)
  let B : Finset (Finset.Ico m n) := Finset.univ.biUnion Bs
  have hB_card : B.card = K * l := by
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hBs_disj hij)]
    simp_rw [hBs_card]
    rw [← Finset.mul_sum, hms'_sum, mul_comm]
  have hKeep_disj : Pairwise fun i j ↦ Disjoint (Keep i) (Keep j) := fun i j hij ↦
    (hGσA_disj hij).mono (hKeep_sub i) (hKeep_sub j)
  let KeepAll : Finset (Finset.Ico m n) := Finset.univ.biUnion Keep
  have hKeepAll_sub : KeepAll ⊆ A :=
    Finset.biUnion_subset.mpr fun s _ ↦
      (hKeep_sub s).trans (Finset.filter_subset _ _)
  let KeepImg : Finset (Finset.Ico m n) := KeepAll.image σ₁
  have hKeepImg_sub : KeepImg ⊆ B := fun j hj ↦ by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨s, _, hks⟩ := Finset.mem_biUnion.mp hk
    exact Finset.mem_biUnion.mpr
      ⟨s, Finset.mem_univ s, Finset.mem_union_left _ (Finset.mem_image_of_mem σ₁ hks)⟩
  have hRem_card : (A \ KeepAll).card = (B \ KeepImg).card := by
    rw [Finset.card_sdiff_of_subset hKeepAll_sub, Finset.card_sdiff_of_subset hKeepImg_sub,
      Finset.card_image_of_injective _ σ₁.injective, hA_card, hB_card]
  let eRem : (A \ KeepAll : Finset (Finset.Ico m n)) ≃
      (B \ KeepImg : Finset (Finset.Ico m n)) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hRem_card)
  let eABfun : A → B := fun k ↦
    if hk : k.1 ∈ KeepAll then
      ⟨σ₁ k.1, hKeepImg_sub (Finset.mem_image_of_mem σ₁ hk)⟩
    else
      ⟨(eRem ⟨k.1, Finset.mem_sdiff.mpr ⟨k.2, hk⟩⟩).1,
        (Finset.mem_sdiff.mp (eRem ⟨k.1, Finset.mem_sdiff.mpr ⟨k.2, hk⟩⟩).2).1⟩
  have heAB_inj : Injective eABfun := by
    intro k₁ k₂ h
    by_cases h1 : k₁.1 ∈ KeepAll <;> by_cases h2 : k₂.1 ∈ KeepAll
    · simp only [eABfun, dite_eq_left h1, dite_eq_left h2] at h
      exact Subtype.ext (σ₁.injective (congrArg Subtype.val h))
    · exfalso
      have hm1 : (eABfun k₁).1 ∈ KeepImg := by
        simp only [eABfun, dite_eq_left h1]; exact Finset.mem_image_of_mem σ₁ h1
      have hm2 : (eABfun k₂).1 ∈ B \ KeepImg := by
        simp only [eABfun, dite_eq_right h2]
        exact (eRem ⟨k₂.1, Finset.mem_sdiff.mpr ⟨k₂.2, h2⟩⟩).2
      exact (Finset.mem_sdiff.mp hm2).2 (h ▸ hm1)
    · exfalso
      have hm2 : (eABfun k₂).1 ∈ KeepImg := by
        simp only [eABfun, dite_eq_left h2]; exact Finset.mem_image_of_mem σ₁ h2
      have hm1 : (eABfun k₁).1 ∈ B \ KeepImg := by
        simp only [eABfun, dite_eq_right h1]
        exact (eRem ⟨k₁.1, Finset.mem_sdiff.mpr ⟨k₁.2, h1⟩⟩).2
      exact (Finset.mem_sdiff.mp hm1).2 (h.symm ▸ hm2)
    · simp only [eABfun, dite_eq_right h1, dite_eq_right h2] at h
      have h' : (eRem ⟨k₁.1, Finset.mem_sdiff.mpr ⟨k₁.2, h1⟩⟩).1 =
          (eRem ⟨k₂.1, Finset.mem_sdiff.mpr ⟨k₂.2, h2⟩⟩).1 :=
        Subtype.mk.inj h
      have hval : (⟨k₁.1, Finset.mem_sdiff.mpr ⟨k₁.2, h1⟩⟩ : ↥(A \ KeepAll)).1 =
          (⟨k₂.1, Finset.mem_sdiff.mpr ⟨k₂.2, h2⟩⟩ : ↥(A \ KeepAll)).1 :=
        congrArg Subtype.val (eRem.injective (Subtype.ext h'))
      exact Subtype.ext hval
  let eAB : A ≃ B := Equiv.ofBijective eABfun
    ((Fintype.bijective_iff_injective_and_card eABfun).mpr
      ⟨heAB_inj, by simp [hA_card, hB_card]⟩)
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl_pos
  have hab_pos : 0 < a - β := pos_of_mul_pos_left (by linarith) hL_pos.le
  have ha_pos : 0 < a := by linarith
  have hKeepAll_card_ge : ((K : ℝ) * (a - β) * (L : ℝ)) - ((L : ℝ) - (K : ℝ) * (l : ℝ)) ≤
      (KeepAll.card : ℝ) := by
    have hKeepAll_sum : (KeepAll.card : ℝ) = ∑ s : Fin s₀, ((Keep s).card : ℝ) := by
      rw [Finset.card_biUnion (fun i _ j _ hij ↦ hKeep_disj hij), Nat.cast_sum]
    have hterm : ∀ s : Fin s₀,
        (ms' s : ℝ) * (a - β) * (L : ℝ) - ((GσC s).card : ℝ) ≤ ((Keep s).card : ℝ) := by
      intro s
      rw [hKeep_card s, Nat.cast_min]
      refine le_min ?_ ?_
      · have hGy_ge : (ms' s : ℝ) * (a - β) * (L : ℝ) ≤ ((Gy s).card : ℝ) := by
          have havg_eq : ((Gy s).card : ℝ) =
              banachTimeAvg T ((V s).indicator 1) m n y * (L : ℝ) := by
            rw [banachTimeAvg_def, div_mul_cancel₀ _ hL_pos.ne', Finset.card_filter,
              Nat.cast_sum, ← Finset.sum_coe_sort (Finset.Ico m n)]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            by_cases hk : T^[k.1] y ∈ V s <;> simp [Set.indicator, hk]
          rw [havg_eq]
          have h1 := (mul_lt_mul_of_pos_right (hfy s) hL_pos).le
          have h2 := hms_lo s
          have h3 : (ms' s : ℝ) ≤ (ms s : ℝ) := by exact_mod_cast hms'_le s
          by_cases hm0 : ms' s = 0
          · simp only [hm0, Nat.cast_zero, zero_mul]
            exact mul_nonneg (banachTimeAvg_indicator_mem_Icc T (V s) m n y).1 hL_pos.le
          · have hms'_ge1 : (1 : ℝ) ≤ (ms' s : ℝ) := by
              exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
            have hstep1 : (ms' s : ℝ) * a ≤ (ms s : ℝ) * a :=
              mul_le_mul_of_nonneg_right h3 ha_pos.le
            have hstep2 : β ≤ (ms' s : ℝ) * β := by
              simpa using mul_le_mul_of_nonneg_right hms'_ge1 hβ.le
            have hstep3 : (ms' s : ℝ) * (a - β) ≤ ((μy : Measure X) (V s)).toReal - β := by
              linarith
            exact (mul_le_mul_of_nonneg_right hstep3 hL_pos.le).trans h1
        have hsum_cast : ((GσA s).card : ℝ) + ((GσC s).card : ℝ) = ((Gy s).card : ℝ) := by
          exact_mod_cast hGsum_eq s
        linarith
      · have h1 : (ms' s : ℝ) * (a - β) * (L : ℝ) ≤ ((l * ms' s : ℕ) : ℝ) := by
          rw [Nat.cast_mul, mul_comm (l : ℝ) (ms' s : ℝ), mul_assoc]
          exact mul_le_mul_of_nonneg_left hl_ge (Nat.cast_nonneg _)
        have : (0 : ℝ) ≤ ((GσC s).card : ℝ) := Nat.cast_nonneg _
        linarith
    rw [hKeepAll_sum]
    have hb_cast : ∑ s : Fin s₀, ((GσC s).card : ℝ) ≤ (L : ℝ) - (K : ℝ) * (l : ℝ) := by
      rw [← Nat.cast_sum]
      have h1 : ((∑ s : Fin s₀, (GσC s).card : ℕ) : ℝ) ≤ ((L - K * l : ℕ) : ℝ) := by
        exact_mod_cast hb_sum_le
      rw [Nat.cast_sub hKl_le_L, Nat.cast_mul] at h1
      exact h1
    have hms'_cast : ∑ s : Fin s₀, (ms' s : ℝ) * (a - β) * (L : ℝ) =
        (K : ℝ) * (a - β) * (L : ℝ) := by
      simp_rw [mul_assoc]
      rw [← Finset.sum_mul, ← Nat.cast_sum, hms'_sum]
    have hsum_le := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ hterm s
    rw [Finset.sum_sub_distrib, hms'_cast] at hsum_le
    linarith
  have hDiff_card_le :
      ((A \ KeepAll).card : ℝ) ≤ (K : ℝ) + ((L : ℝ) - (K : ℝ) * (l : ℝ)) := by
    have hsub : ((A \ KeepAll).card : ℝ) = (K : ℝ) * (l : ℝ) - (KeepAll.card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hKeepAll_sub, hA_card,
        Nat.cast_sub (hA_card ▸ Finset.card_le_card hKeepAll_sub), Nat.cast_mul]
    have hKl_lt : (K : ℝ) * (l : ℝ) ≤ (K : ℝ) * (a - β) * (L : ℝ) + (K : ℝ) := by
      have : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
      nlinarith
    linarith
  have hsum_eAB_le : ∑ k : A, dist (xhat k.1.1) (yhat (eAB k).1.1) ≤
      ∑ k ∈ A, dist (xhat k.1) (yhat (σ₁ k).1) +
        M * ((K : ℝ) + ((L : ℝ) - (K : ℝ) * (l : ℝ))) := by
    rw [← Finset.sum_coe_sort A (fun k ↦ dist (xhat k.1) (yhat (σ₁ k).1))]
    have hpt : ∀ k : A, dist (xhat k.1.1) (yhat (eAB k).1.1) ≤
        dist (xhat k.1.1) (yhat (σ₁ k.1).1) +
          if k.1 ∈ A \ KeepAll then M else 0 := fun k ↦ by
      by_cases hk : k.1 ∈ KeepAll
      · have hnot : k.1 ∉ A \ KeepAll := fun h ↦ (Finset.mem_sdiff.mp h).2 hk
        simp only [ite_eq_right hnot, add_zero]
        have heq : (eAB k).1 = σ₁ k.1 := by
          change (eABfun k).1 = σ₁ k.1
          simp [eABfun, dite_eq_left hk]
        rw [heq]
      · have hmem : k.1 ∈ A \ KeepAll := Finset.mem_sdiff.mpr ⟨k.2, hk⟩
        simp only [ite_eq_left hmem]
        have hd1 : dist (xhat k.1.1) (yhat (eAB k).1.1) ≤ M :=
          Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
        linarith [dist_nonneg (x := xhat k.1.1) (y := yhat (σ₁ k.1).1)]
    calc
      ∑ k : A, dist (xhat k.1.1) (yhat (eAB k).1.1)
        ≤ ∑ k : A, (dist (xhat k.1.1) (yhat (σ₁ k.1).1) +
            if k.1 ∈ A \ KeepAll then M else 0) :=
          Finset.sum_le_sum fun k _ ↦ hpt k
      _ = ∑ k : A, dist (xhat k.1.1) (yhat (σ₁ k.1).1) +
          ∑ k : A, (if k.1 ∈ A \ KeepAll then M else 0) := Finset.sum_add_distrib
      _ = ∑ k : A, dist (xhat k.1.1) (yhat (σ₁ k.1).1) + ((A \ KeepAll).card : ℝ) * M := by
          congr 1
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          congr 1
          norm_cast
          refine Finset.card_bij (fun k _ ↦ k.1) ?_ ?_ ?_
          · intro k hk; exact (Finset.mem_filter.mp hk).2
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro k hk
            exact ⟨⟨k, (Finset.mem_sdiff.mp hk).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
      _ ≤ ∑ k : A, dist (xhat k.1.1) (yhat (σ₁ k.1).1) +
          M * ((K : ℝ) + ((L : ℝ) - (K : ℝ) * (l : ℝ))) := by
          nlinarith
  obtain ⟨ψB, hψB_val0, hψB_card⟩ := exists_fiber_map_of_biUnion_card_eq
    hV_disj yrep y (fun k : Finset.Ico m n ↦ T^[k.1] y) Bs
    (fun s k hk ↦ (Finset.mem_filter.mp (hBs_sub s hk)).2)
    hBs_disj ms' hBs_card fY hfY
  have hψB_val : ∀ k : ↥B, yhat k.1.1 = ybar (ψB k) := fun k ↦
    (hyhat k.1.1).trans ((hψB_val0 k).trans (hfY_ybar (ψB k)).symm)
  have hinf := inf_bij_subset_replicate hl_pos A B xhat yhat xbar ybar φA ψB
    hφA_val hψB_val hφA_card hψB_card
  have hlD_le : (l : ℝ) * D_template ≤ ∑ k : A, dist (xhat k.1.1) (yhat (eAB k).1.1) := by
    rw [← hinf]
    exact ciInf_le (Set.finite_range _).bddBelow eAB
  have hA_le_all : ∑ k ∈ A, dist (xhat k.1) (yhat (σ₁ k).1) ≤ permMatchSum m n xhat yhat := by
    rw [← hσ₁]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ dist_nonneg
  rw [permMatchAvg_def, le_div_iff₀ hL_pos]
  have h1 : (a - β) * (L : ℝ) * D_template ≤ (l : ℝ) * D_template :=
    mul_le_mul_of_nonneg_right hl_ge hD_nn
  have h2 : M * ((L : ℝ) - (K : ℝ) * (l : ℝ)) ≤ M * (2 * ε + (K : ℝ) * β) * (L : ℝ) := by
    nlinarith
  have hlhs : ((a - β) * D_template - M * (K : ℝ) / (L : ℝ) - 2 * M * ε - M * (K : ℝ) * β) *
        (L : ℝ) =
      (a - β) * (L : ℝ) * D_template - M * (K : ℝ) - M * (2 * ε + (K : ℝ) * β) * (L : ℝ) := by
    field_simp [hL_pos.ne']
    ring
  linarith

end Section4Bounds

end Papers.arxiv_2401_09744
