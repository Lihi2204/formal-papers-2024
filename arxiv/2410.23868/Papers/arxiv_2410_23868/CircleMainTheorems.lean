module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sylwia Antoniuk and Christian Reiher,
"Sets and partitions minimising small differences", arXiv:2410.23868 (v1),
https://arxiv.org/abs/2410.23868. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See Papers/arxiv_2410_23868/README.md.
-/

public import Papers.arxiv_2410_23868.CircleIntervalUnionExcess

/-!
# Main Continuous Theorems: Density and Partition Lower Bounds on $\mathbb{R} / L\mathbb{Z}$

Proves the two main continuous theorems of Antoniuk and Reiher (`arXiv:2410.23868`) together with
the constructive sharpness examples of Section 1:

* **Density theorem (`Theorem~\ref{thm:main}`, `le_smallDiffMeasure_of_measurableSet` and
  `smallDiffExcess_nonneg_of_measurableSet`)**: for every real $L \ge 1$ and every measurable set
  $A \subseteq \mathrm{AddCircle}\ L$ with $\lambda(A) = \xi L$,
  $$\Phi(A) \ge \bigl(\xi + \sqrt{2\xi^2 - 2\xi + 1} - 1\bigr) L.$$
* **Colouring / partition theorem (`Theorem~\ref{thm:1}`, `le_sum_smallDiffMeasure_of_partition`)**:
  for every integer $k \ge 0$, every real $L \ge 1$, and every measurable partition
  $\mathrm{AddCircle}\ L = A_1 \sqcup \dots \sqcup A_{k+1}$,
  $$\sum_{i=1}^{k+1} \Phi(A_i) \ge \bigl(\sqrt{k^2 + 1} - k\bigr) L.$$
* **Sharpness constructions (`smallDiffMeasure_equidistantCircleIntervals`,
  `sum_smallDiffMeasure_cyclicEquidistantPartition`)**: $n$ equidistant intervals of length
  $\xi L / n$ achieve equality in `Theorem~\ref{thm:main}` when $n = \sqrt{2\xi^2 - 2\xi + 1}\,L$,
  and $k + 1$ cyclically alternating families of $n$ intervals of length $1/\sqrt{k^2 + 1}$
  achieve equality in `Theorem~\ref{thm:1}` when $n = \frac{\sqrt{k^2 + 1}\,L}{k + 1}$.

## Source correspondence

Formalizes `Theorem~\ref{thm:1}` (`main.tex`, lines 313–327,
397–416) and `Theorem~\ref{thm:main}` (`main.tex`, lines 369–379, 1292–1303).
-/

@[expose] public section

namespace Papers.arxiv_2410_23868

open MeasureTheory MeasureTheory.Measure Set AddCircle Function
open scoped ENNReal NNReal Pointwise symmDiff

/-! ### Theorem 1.2: Density lower bound on $\mathbb{R} / L\mathbb{Z}$ -/

/-- Excess nonnegativity (`Theorem~\ref{thm:main}`): for every real $L \ge 1$ and every measurable
set $A \subseteq \mathrm{AddCircle}\ L$, $\eta_L(A) \ge 0$. -/
theorem smallDiffExcess_nonneg_of_measurableSet {L : ℝ} [Fact (0 < L)] (hL : 1 ≤ L)
    {A : Set (AddCircle L)} (hA : MeasurableSet A) :
    0 ≤ smallDiffExcess L A := by
  have hL_pos : 0 < L := Fact.out
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hW_uc : UniformContinuousOn smallDiffWeight (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous continuous_smallDiffWeight.continuousOn
  obtain ⟨δ₁, hδ₁_pos, hδ₁_spec⟩ := Metric.uniformContinuousOn_iff.mp hW_uc (ε / (3 * L))
    (div_pos hε (by positivity))
  let δ := min (ε / (9 * L)) (δ₁ * L / 2)
  have hδ_pos : 0 < δ := lt_min (div_pos hε (by positivity)) (by positivity)
  obtain ⟨B, hB_union, hB_sd⟩ := exists_isFiniteCircleIntervalUnion_symmDiff_lt hA hδ_pos
  have hB_meas : MeasurableSet B := hB_union.measurableSet
  have hvol_B_le : volume.real B ≤ L := by
    rw [measureReal_def]
    calc
      (volume B).toReal ≤ (volume (Set.univ : Set (AddCircle L))).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ B))
      _ = L := by rw [AddCircle.measure_univ, ENNReal.toReal_ofReal hL_pos.le]
  have hvol_A_le : volume.real A ≤ L := by
    rw [measureReal_def]
    calc
      (volume A).toReal ≤ (volume (Set.univ : Set (AddCircle L))).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ A))
      _ = L := by rw [AddCircle.measure_univ, ENNReal.toReal_ofReal hL_pos.le]
  have hvol_diff : |volume.real B - volume.real A| ≤ volume.real (symmDiff B A) := by
    have h1 := measureReal_inter_add_sdiff hA (measure_ne_top volume B)
    have h2 := measureReal_inter_add_sdiff hB_meas (measure_ne_top volume A)
    rw [inter_comm A B] at h2
    have hsub : volume.real B - volume.real A =
        volume.real (B \ A) - volume.real (A \ B) := by linarith
    rw [hsub, measureReal_symmDiff_eq hB_meas hA, abs_le]
    have hnn1 : 0 ≤ volume.real (B \ A) := measureReal_nonneg
    have hnn2 : 0 ≤ volume.real (A \ B) := measureReal_nonneg
    exact ⟨by linarith, by linarith⟩
  let ξB := volume.real B / L
  let ξA := volume.real A / L
  have hξB_mem : ξB ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg measureReal_nonneg hL_pos.le, (div_le_one hL_pos).mpr hvol_B_le⟩
  have hξA_mem : ξA ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg measureReal_nonneg hL_pos.le, (div_le_one hL_pos).mpr hvol_A_le⟩
  have hξ_dist : dist ξB ξA < δ₁ := by
    rw [Real.dist_eq]
    calc
      |ξB - ξA| = |volume.real B - volume.real A| / L := by
        dsimp only [ξB, ξA]; rw [← sub_div, abs_div, abs_of_pos hL_pos]
      _ ≤ volume.real (symmDiff B A) / L := div_le_div_of_nonneg_right hvol_diff hL_pos.le
      _ < δ / L := div_lt_div_of_pos_right hB_sd hL_pos
      _ ≤ (δ₁ * L / 2) / L := div_le_div_of_nonneg_right (min_le_right _ _) hL_pos.le
      _ = δ₁ / 2 := by field_simp [hL_pos.ne']
      _ < δ₁ := half_lt_self hδ₁_pos
  have hW_diff : |smallDiffWeight ξB - smallDiffWeight ξA| < ε / (3 * L) := by
    simpa only [Real.dist_eq] using hδ₁_spec ξB hξB_mem ξA hξA_mem hξ_dist
  have hΦ_diff : |smallDiffMeasure B - smallDiffMeasure A| ≤ 2 * L * δ :=
    (abs_smallDiffMeasure_sub_le hB_meas hA).trans
      (mul_le_mul_of_nonneg_left hB_sd.le (by positivity))
  have h2Lδ : 2 * L * δ ≤ ε / 3 := by
    calc
      2 * L * δ ≤ 2 * L * (ε / (9 * L)) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = 2 / 9 * ε := by field_simp [hL_pos.ne']
      _ ≤ ε / 3 := by linarith
  have hvol_lt : |volume.real B - volume.real A| ≤ ε / 3 := by
    calc
      |volume.real B - volume.real A| ≤ volume.real (symmDiff B A) := hvol_diff
      _ ≤ δ := hB_sd.le
      _ ≤ ε / (9 * L) := min_le_left _ _
      _ ≤ ε / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
        nlinarith [hL, hε]
  have hW_mul : |(smallDiffWeight ξB - smallDiffWeight ξA) * L| ≤ ε / 3 := by
    rw [abs_mul, abs_of_pos hL_pos]
    calc
      |smallDiffWeight ξB - smallDiffWeight ξA| * L ≤ (ε / (3 * L)) * L :=
        mul_le_mul_of_nonneg_right hW_diff.le hL_pos.le
      _ = ε / 3 := by field_simp [hL_pos.ne']
  have hex_diff : smallDiffExcess L B - smallDiffExcess L A ≤ ε := by
    rw [smallDiffExcess_def, smallDiffExcess_def]
    dsimp only [ξB, ξA] at hW_mul ⊢
    rw [abs_le] at hΦ_diff hvol_lt hW_mul
    have hlin : (volume.real B / L + smallDiffWeight (volume.real B / L) - 1) * L -
        (volume.real A / L + smallDiffWeight (volume.real A / L) - 1) * L =
        (volume.real B - volume.real A) +
          (smallDiffWeight (volume.real B / L) - smallDiffWeight (volume.real A / L)) * L := by
      field_simp [hL_pos.ne']
      ring
    linarith
  have hB_nonneg : 0 ≤ smallDiffExcess L B :=
    smallDiffExcess_nonneg_of_isFiniteCircleIntervalUnion hL hB_union
  linarith

/-- Theorem 1.2 (`\label{thm:main}`): for every real $L \ge 1$ and every measurable set
$A \subseteq \mathrm{AddCircle}\ L$ with $\lambda(A) = \xi L$,
$$\Phi(A) \ge \bigl(\xi + \sqrt{2\xi^2 - 2\xi + 1} - 1\bigr) L.$$ -/
theorem le_smallDiffMeasure_of_measurableSet {L : ℝ} [Fact (0 < L)] (hL : 1 ≤ L)
    {A : Set (AddCircle L)} (hA : MeasurableSet A) {ξ : ℝ} (hvol : volume.real A = ξ * L) :
    (ξ + √(2 * ξ ^ 2 - 2 * ξ + 1) - 1) * L ≤ smallDiffMeasure A := by
  have hex := smallDiffExcess_nonneg_of_measurableSet hL hA
  rw [smallDiffExcess_nonneg_iff hvol, smallDiffWeight_def] at hex
  exact hex

/-! ### Theorem 1.1: Partition / colouring lower bound on $\mathbb{R} / L\mathbb{Z}$ -/

/-- Theorem 1.1 (`\label{thm:1}`): for every integer $k \ge 0$, every real $L \ge 1$, and every
measurable partition $\mathrm{AddCircle}\ L = A_1 \sqcup \dots \sqcup A_{k+1}$,
$$\sum_{i=1}^{k+1} \Phi(A_i) \ge \bigl(\sqrt{k^2 + 1} - k\bigr) L.$$ -/
theorem le_sum_smallDiffMeasure_of_partition (k : ℕ) {L : ℝ} [Fact (0 < L)] (hL : 1 ≤ L)
    {A : Fin (k + 1) → Set (AddCircle L)} (hA_meas : ∀ i, MeasurableSet (A i))
    (hA_disj : Pairwise (Disjoint on A)) (hA_univ : (⋃ i, A i) = Set.univ) :
    (√((k : ℝ) ^ 2 + 1) - (k : ℝ)) * L ≤ ∑ i : Fin (k + 1), smallDiffMeasure (A i) := by
  have hL_pos : 0 < L := Fact.out
  let ξ : Fin (k + 1) → ℝ := fun i ↦ volume.real (A i) / L
  have hvol_each : ∀ i : Fin (k + 1), volume.real (A i) = ξ i * L := fun i ↦ by
    dsimp only [ξ]
    exact (div_mul_cancel₀ _ hL_pos.ne').symm
  have hvol_sum : ∑ i : Fin (k + 1), volume.real (A i) = L := by
    have huniv_bi : (⋃ i ∈ (Finset.univ : Finset (Fin (k + 1))), A i) = Set.univ := by
      simpa only [Finset.mem_univ, iUnion_true] using hA_univ
    simp only [measureReal_def]
    rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _),
      ← measure_biUnion_finset (fun _ _ _ _ hij ↦ hA_disj hij) (fun i _ ↦ hA_meas i),
      huniv_bi, AddCircle.measure_univ, ENNReal.toReal_ofReal hL_pos.le]
  have hξ_sum : ∑ i : Fin (k + 1), ξ i = 1 := by
    dsimp only [ξ]
    rw [← Finset.sum_div, hvol_sum, div_self hL_pos.ne']
  have hterm : ∀ i : Fin (k + 1),
      (ξ i + smallDiffWeight (ξ i) - 1) * L ≤ smallDiffMeasure (A i) := fun i ↦ by
    have h := le_smallDiffMeasure_of_measurableSet hL (hA_meas i) (hvol_each i)
    rwa [smallDiffWeight_def]
  have hsum_ge : ∑ i : Fin (k + 1), (ξ i + smallDiffWeight (ξ i) - 1) * L ≤
      ∑ i : Fin (k + 1), smallDiffMeasure (A i) :=
    Finset.sum_le_sum fun i _ ↦ hterm i
  have hsum_id : ∑ i : Fin (k + 1), (ξ i + smallDiffWeight (ξ i) - 1) * L =
      ((∑ i : Fin (k + 1), smallDiffWeight (ξ i)) - (k : ℝ)) * L := by
    rw [← Finset.sum_mul]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      mul_one, hξ_sum]
    ring
  have hmink : √((k : ℝ) ^ 2 + 1) ≤ ∑ i : Fin (k + 1), smallDiffWeight (ξ i) :=
    sqrt_add_one_le_sum_smallDiffWeight hξ_sum
  calc
    (√((k : ℝ) ^ 2 + 1) - (k : ℝ)) * L
        ≤ ((∑ i : Fin (k + 1), smallDiffWeight (ξ i)) - (k : ℝ)) * L :=
          mul_le_mul_of_nonneg_right (sub_le_sub_right hmink _) hL_pos.le
    _ = ∑ i : Fin (k + 1), (ξ i + smallDiffWeight (ξ i) - 1) * L := hsum_id.symm
    _ ≤ ∑ i : Fin (k + 1), smallDiffMeasure (A i) := hsum_ge

/-! ### Constructive optimality examples for Theorems 1.1 and 1.2 -/

/-- The configuration of $n$ equidistant intervals of length $\xi L / n$ on $\mathrm{AddCircle}\ L$:
$\pi_L\bigl(\bigcup_{r < n} [r \frac{L}{n}, r \frac{L}{n} + \frac{\xi L}{n})\bigr)$. -/
noncomputable def equidistantCircleIntervals (n : ℕ) (L ξ : ℝ) : Set (AddCircle L) :=
  ((↑) : ℝ → AddCircle L) ''
    ⋃ r : Fin n, Set.Ico ((r.val : ℝ) * (L / (n : ℝ)))
      ((r.val : ℝ) * (L / (n : ℝ)) + ξ * (L / (n : ℝ)))

/-- Sharpness of `Theorem~\ref{thm:main}` (`main.tex`, lines 377–379): when
$n = \sqrt{2\xi^2 - 2\xi + 1}\,L$ for $\xi \in [0, 1]$ and $L \ge 1$, the set $A$ of $n$
equidistant intervals of length $\xi L / n$ has $\lambda(A) = \xi L$ and achieves equality
$\Phi(A) = (\xi + \sqrt{2\xi^2 - 2\xi + 1} - 1) L$. -/
theorem smallDiffMeasure_equidistantCircleIntervals {n : ℕ} (hn : 1 ≤ n)
    {L ξ : ℝ} [Fact (0 < L)] (hL : 1 ≤ L) (hξ : ξ ∈ Set.Icc (0 : ℝ) 1)
    (hn_eq : (n : ℝ) = √(2 * ξ ^ 2 - 2 * ξ + 1) * L) :
    volume.real (equidistantCircleIntervals n L ξ) = ξ * L ∧
    smallDiffMeasure (equidistantCircleIntervals n L ξ) =
      (ξ + √(2 * ξ ^ 2 - 2 * ξ + 1) - 1) * L := by
  have hL_pos : 0 < L := Fact.out
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let W := smallDiffWeight ξ
  have hW_pos : 0 < W := smallDiffWeight_pos ξ
  have hW_le1 : W ≤ 1 := smallDiffWeight_le_one hξ.1 hξ.2
  have hW_sq : W ^ 2 = 2 * ξ ^ 2 - 2 * ξ + 1 := smallDiffWeight_sq ξ
  have hnW : (n : ℝ) = W * L := hn_eq
  let s : ℝ := L / (n : ℝ)
  let w : ℝ := ξ * s
  have hs_eq : s = 1 / W := by
    dsimp only [s]; rw [hnW]; field_simp [hL_pos.ne', hW_pos.ne']
  have hs_ge1 : 1 ≤ s := by
    rw [hs_eq, one_le_div hW_pos]; exact hW_le1
  have hw_nn : 0 ≤ w := mul_nonneg hξ.1 (by positivity)
  have hw_le_s : w ≤ s := mul_le_of_le_one_left (by positivity) hξ.2
  let B : Set ℝ := ⋃ r : Fin n, Set.Ico ((r.val : ℝ) * s) ((r.val : ℝ) * s + w)
  have hB_meas : MeasurableSet B := MeasurableSet.iUnion fun _ ↦ measurableSet_Ico
  have hB_sub : B ⊆ Set.Ico 0 L := by
    rintro x hx
    obtain ⟨r, hr1, hr2⟩ := mem_iUnion.mp hx
    refine ⟨le_trans (by positivity) hr1, lt_of_lt_of_le hr2 ?_⟩
    have hrn : ((r.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr r.isLt
    calc
      (r.val : ℝ) * s + w ≤ (r.val : ℝ) * s + s := add_le_add_right hw_le_s _
      _ = ((r.val + 1 : ℕ) : ℝ) * s := by push_cast; ring
      _ ≤ (n : ℝ) * s := mul_le_mul_of_nonneg_right hrn (by positivity)
      _ = L := by dsimp only [s]; exact mul_div_cancel₀ _ hn_pos.ne'
  have hdisj_B :
      Pairwise (Disjoint on fun r : Fin n ↦ Set.Ico ((r.val : ℝ) * s) ((r.val : ℝ) * s + w)) := by
    intro r₁ r₂ hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
      have hr : ((r₁.val + 1 : ℕ) : ℝ) ≤ (r₂.val : ℝ) := Nat.cast_le.mpr hlt
      have hle : (r₁.val : ℝ) * s + w ≤ (r₂.val : ℝ) * s := by
        calc
          (r₁.val : ℝ) * s + w ≤ ((r₁.val + 1 : ℕ) : ℝ) * s := by
            push_cast; linarith [hw_le_s]
          _ ≤ (r₂.val : ℝ) * s := mul_le_mul_of_nonneg_right hr (by positivity)
      linarith [hx1.2, hx2.1]
    · refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
      have hr : ((r₂.val + 1 : ℕ) : ℝ) ≤ (r₁.val : ℝ) := Nat.cast_le.mpr hgt
      have hle : (r₂.val : ℝ) * s + w ≤ (r₁.val : ℝ) * s := by
        calc
          (r₂.val : ℝ) * s + w ≤ ((r₂.val + 1 : ℕ) : ℝ) * s := by
            push_cast; linarith [hw_le_s]
          _ ≤ (r₁.val : ℝ) * s := mul_le_mul_of_nonneg_right hr (by positivity)
      linarith [hx2.2, hx1.1]
  have hvol_B : volume.real B = ξ * L := by
    have hB_bi : B = ⋃ r ∈ (Finset.univ : Finset (Fin n)),
        Set.Ico ((r.val : ℝ) * s) ((r.val : ℝ) * s + w) := by
      simp [B]
    have hterm : ∀ r : Fin n,
        volume.real (Set.Ico ((r.val : ℝ) * s) ((r.val : ℝ) * s + w)) = w := fun r ↦ by
      rw [Real.volume_real_Ico_of_le (by linarith)]; ring
    rw [hB_bi, measureReal_def,
      measure_biUnion_finset (fun _ _ _ _ hij ↦ hdisj_B hij) (fun _ _ ↦ measurableSet_Ico),
      ENNReal.toReal_sum (fun _ _ ↦ measure_Ico_lt_top.ne)]
    simp_rw [← measureReal_def, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    dsimp only [w, s]
    field_simp [hn_pos.ne']
  have hA_eq : equidistantCircleIntervals n L ξ = ((↑) : ℝ → AddCircle L) '' B := rfl
  have hvol_A : volume.real (equidistantCircleIntervals n L ξ) = ξ * L := by
    rw [hA_eq, volume_real_coe_image_Ico hB_meas hB_sub, hvol_B]
  refine ⟨hvol_A, ?_⟩
  have hA_union : IsFiniteCircleIntervalUnion (equidistantCircleIntervals n L ξ) :=
    ⟨n, fun r ↦ ((↑) : ℝ → AddCircle L) '' Set.Ico ((r.val : ℝ) * s) ((r.val : ℝ) * s + w),
      fun _ ↦ ⟨Set.Ico _ _, Set.ordConnected_Ico, rfl⟩,
      by dsimp only [equidistantCircleIntervals]; rw [image_iUnion]⟩
  have hlower := le_smallDiffMeasure_of_measurableSet hL hA_union.measurableSet hvol_A
  refine le_antisymm ?_ hlower
  rw [hA_eq, smallDiffMeasure_coe_image_Ico_eq hL hB_meas hB_sub]
  let c : ℝ := max 0 (w + 1 - s)
  have hc_nn : 0 ≤ c := le_max_left _ _
  let diagTerm : Fin n → Set (ℝ × ℝ) := fun r ↦
    {p ∈ Set.Ico ((r.val : ℝ) * s) ((r.val : ℝ) * s + w) ×ˢ
          Set.Ico ((r.val : ℝ) * s) ((r.val : ℝ) * s + w) | p.1 ≤ p.2}
  let wrapTerm : Fin n → Set (ℝ × ℝ) := fun r ↦
    if r.val + 1 < n then
      {p ∈ Set.Ico ((r.val : ℝ) * s + (w - c)) ((r.val : ℝ) * s + w) ×ˢ
            Set.Ico (((r.val + 1 : ℕ) : ℝ) * s) (((r.val + 1 : ℕ) : ℝ) * s + c) |
          p.2 ≤ p.1 + 1}
    else ∅
  have hD1_sub : (B ×ˢ B) ∩ planarMainStrip L ⊆ ⋃ r : Fin n, (diagTerm r ∪ wrapTerm r) := by
    rintro ⟨x, y⟩ ⟨⟨hxB, hyB⟩, _, hxy, hxy1⟩
    obtain ⟨r₁, hx1, hx2⟩ := mem_iUnion.mp hxB
    obtain ⟨r₂, hy1, hy2⟩ := mem_iUnion.mp hyB
    refine mem_iUnion.mpr ⟨r₁, ?_⟩
    have hr12 : r₁.val ≤ r₂.val := by
      by_contra hlt
      have hr : ((r₂.val + 1 : ℕ) : ℝ) ≤ (r₁.val : ℝ) := Nat.cast_le.mpr (by omega)
      have hle : (r₂.val : ℝ) * s + w ≤ (r₁.val : ℝ) * s := by
        calc
          (r₂.val : ℝ) * s + w ≤ ((r₂.val + 1 : ℕ) : ℝ) * s := by push_cast; linarith [hw_le_s]
          _ ≤ (r₁.val : ℝ) * s := mul_le_mul_of_nonneg_right hr (by positivity)
      linarith
    rcases eq_or_lt_of_le hr12 with hreq | hrlt
    · have hr_eq : r₂ = r₁ := Fin.ext hreq.symm
      subst hr_eq
      exact Or.inl ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hxy⟩
    · have hr2_eq : r₂.val = r₁.val + 1 := by
        by_contra hne
        have hr : ((r₁.val + 2 : ℕ) : ℝ) ≤ (r₂.val : ℝ) := Nat.cast_le.mpr (by omega)
        have hgap : (r₁.val : ℝ) * s + w + 1 ≤ (r₂.val : ℝ) * s := by
          calc
            (r₁.val : ℝ) * s + w + 1 ≤ (r₁.val : ℝ) * s + s + s := by linarith [hw_le_s, hs_ge1]
            _ = ((r₁.val + 2 : ℕ) : ℝ) * s := by push_cast; ring
            _ ≤ (r₂.val : ℝ) * s := mul_le_mul_of_nonneg_right hr (by positivity)
        linarith
      have hr₁_lt : r₁.val + 1 < n := hr2_eq ▸ r₂.isLt
      have hy1' : ((r₁.val + 1 : ℕ) : ℝ) * s ≤ y := by
        have hcast : ((r₁.val + 1 : ℕ) : ℝ) = (r₂.val : ℝ) := by exact_mod_cast hr2_eq.symm
        rwa [hcast]
      have hy2' : y < ((r₁.val + 1 : ℕ) : ℝ) * s + c := by
        have h1 : ((r₁.val + 1 : ℕ) : ℝ) * s ≤ x + 1 := hy1'.trans hxy1
        have h3 : y < (r₁.val : ℝ) * s + w + 1 := by linarith
        have h4 : (r₁.val : ℝ) * s + w + 1 = ((r₁.val + 1 : ℕ) : ℝ) * s + (w + 1 - s) := by
          push_cast; ring
        have h5 : w + 1 - s ≤ c := le_max_right _ _
        linarith
      have hx1' : (r₁.val : ℝ) * s + (w - c) ≤ x := by
        have h1 : ((r₁.val + 1 : ℕ) : ℝ) * s ≤ x + 1 := hy1'.trans hxy1
        have h2 : ((r₁.val + 1 : ℕ) : ℝ) * s - 1 = (r₁.val : ℝ) * s + (w - (w + 1 - s)) := by
          push_cast; ring
        have h3 : w + 1 - s ≤ c := le_max_right _ _
        linarith
      refine Or.inr ?_
      dsimp only [wrapTerm]
      split_ifs
      exact ⟨⟨⟨hx1', hx2⟩, ⟨hy1', hy2'⟩⟩, hxy1⟩
  have hL_id : L = ((n - 1 : ℕ) : ℝ) * s + s := by
    have hn_split : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hn]; push_cast; ring
    calc
      L = (n : ℝ) * s := by dsimp only [s]; exact (mul_div_cancel₀ _ hn_pos.ne').symm
      _ = ((n - 1 : ℕ) : ℝ) * s + s := by rw [hn_split]; ring
  have hD2_sub : (B ×ˢ B) ∩ planarWrapStrip L ⊆
      {p ∈ Set.Ico (((n - 1 : ℕ) : ℝ) * s + (w - c)) (((n - 1 : ℕ) : ℝ) * s + w) ×ˢ
            Set.Ico (0 : ℝ) c |
        p.2 ≤ p.1 + 1 - L} := by
    rintro ⟨x, y⟩ ⟨⟨hxB, hyB⟩, ⟨⟨hxL1, _⟩, hy01⟩, hyxL⟩
    obtain ⟨r₁, hx1, hx2⟩ := mem_iUnion.mp hxB
    obtain ⟨r₂, hy1, hy2⟩ := mem_iUnion.mp hyB
    have hr₁_eq : r₁.val = n - 1 := by
      by_contra hne
      have hr : ((r₁.val + 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      have hle : (r₁.val : ℝ) * s + w ≤ L - 1 := by
        calc
          (r₁.val : ℝ) * s + w ≤ ((r₁.val + 1 : ℕ) : ℝ) * s := by push_cast; linarith [hw_le_s]
          _ ≤ ((n - 1 : ℕ) : ℝ) * s := mul_le_mul_of_nonneg_right hr (by positivity)
          _ ≤ L - 1 := by linarith [hL_id, hs_ge1]
      linarith
    have hr₂_eq : r₂.val = 0 := by
      by_contra hne
      have hr : (1 : ℝ) ≤ (r₂.val : ℝ) := Nat.one_le_cast.mpr (by omega)
      have hge : 1 ≤ (r₂.val : ℝ) * s := by
        calc
          (1 : ℝ) ≤ (r₂.val : ℝ) * 1 := by linarith
          _ ≤ (r₂.val : ℝ) * s := mul_le_mul_of_nonneg_left hs_ge1 (by positivity)
      have hx_hi : x < ((n - 1 : ℕ) : ℝ) * s + w := by
        have hcast : ((n - 1 : ℕ) : ℝ) = (r₁.val : ℝ) := by exact_mod_cast hr₁_eq.symm
        rwa [hcast]
      linarith [hx_hi, hyxL, hL_id, hw_le_s]
    have hx_hi : x < ((n - 1 : ℕ) : ℝ) * s + w := by
      have hcast : ((n - 1 : ℕ) : ℝ) = (r₁.val : ℝ) := by exact_mod_cast hr₁_eq.symm
      rwa [hcast]
    have hy_hi : y < w := by
      have hcast : (r₂.val : ℝ) = 0 := by exact_mod_cast hr₂_eq
      rw [hcast, zero_mul, zero_add] at hy2
      exact hy2
    have hc_ge : w + 1 - s ≤ c := le_max_right _ _
    refine ⟨⟨⟨?_, hx_hi⟩, ⟨hy01.1, ?_⟩⟩, hyxL⟩
    · linarith [hy01.1, hyxL, hL_id, hc_ge]
    · linarith [hx_hi, hyxL, hL_id, hc_ge]
  have hc_pos : w + 1 - s = (W + ξ - 1) / W := by
    dsimp only [w]; rw [hs_eq]; field_simp [hW_pos.ne']; ring
  have hc_nn' : 0 ≤ w + 1 - s := by
    rw [hc_pos]
    exact div_nonneg (by linarith [one_sub_le_smallDiffWeight ξ]) hW_pos.le
  have hc_eq : c = w + 1 - s := max_eq_right hc_nn'
  have htri_vol : ∀ (a b ℓ : ℝ), 0 ≤ ℓ →
      volume.real {p ∈ Set.Ico a (a + ℓ) ×ˢ Set.Ico b (b + ℓ) | p.2 - b ≤ p.1 - a} ≤ ℓ ^ 2 / 2 := by
    intro a b ℓ _
    let Q := Set.Icc (0 : ℝ) ℓ ×ˢ Set.Icc (0 : ℝ) ℓ
    let T₁ := {p ∈ Q | p.2 ≤ p.1}
    let T₂ := {p ∈ Q | p.1 ≤ p.2}
    have hQ_fin : volume Q ≠ ⊤ := by
      change (volume.prod volume) Q ≠ ⊤
      rw [prod_prod]; exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne
    have hT₁_meas : MeasurableSet T₁ :=
      (measurableSet_Icc.prod measurableSet_Icc).inter
        (isClosed_le continuous_snd continuous_fst).measurableSet
    have hT₂_meas : MeasurableSet T₂ :=
      (measurableSet_Icc.prod measurableSet_Icc).inter
        (isClosed_le continuous_fst continuous_snd).measurableSet
    have hT₁_fin : volume T₁ ≠ ⊤ := measure_ne_top_of_subset (fun _ h ↦ h.1) hQ_fin
    have hT₂_fin : volume T₂ ≠ ⊤ := measure_ne_top_of_subset (fun _ h ↦ h.1) hQ_fin
    have hT₂_eq : volume T₂ = volume T₁ := by
      have hswap : Prod.swap ⁻¹' T₁ = T₂ := by ext ⟨u, v⟩; simp [T₁, T₂, Q, and_comm]
      change (volume.prod volume) T₂ = (volume.prod volume) T₁
      rw [← hswap, Measure.measurePreserving_swap.measure_preimage hT₁_meas.nullMeasurableSet]
    have hdiag : volume (T₁ ∩ T₂) = 0 := by
      change (volume.prod volume) (T₁ ∩ T₂) = 0
      rw [Measure.prod_apply (hT₁_meas.inter hT₂_meas)]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left (hT₁_meas.inter hT₂_meas))).mpr
        (Filter.Eventually.of_forall fun u ↦ ?_)
      have hpt : Prod.mk u ⁻¹' (T₁ ∩ T₂) ⊆ {u} :=
        fun v ⟨⟨_, hvu⟩, ⟨_, huv⟩⟩ ↦ mem_singleton_iff.mpr (le_antisymm hvu huv)
      exact measure_mono_null hpt (measure_singleton u)
    have hunion : T₁ ∪ T₂ = Q := by
      ext ⟨u, v⟩; simp only [T₁, T₂, Q, mem_union, mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun hQ ↦ (le_total v u).elim (fun h ↦ Or.inl ⟨hQ, h⟩) (fun h ↦ Or.inr ⟨hQ, h⟩)⟩
    have hadd := measureReal_union_add_inter hT₂_meas hT₁_fin hT₂_fin
    have hQ_real : volume.real Q = ℓ ^ 2 := by
      change (volume.prod volume).real Q = ℓ ^ 2
      rw [measureReal_prod_prod, Real.volume_real_Icc_of_le (by linarith)]
      ring
    have hdiag_real : volume.real (T₁ ∩ T₂) = 0 := by simp [measureReal_def, hdiag]
    have hT₂_real : volume.real T₂ = volume.real T₁ := by simp [measureReal_def, hT₂_eq]
    have hT₁_real : volume.real T₁ = ℓ ^ 2 / 2 := by
      rw [hunion, hQ_real, hdiag_real, hT₂_real] at hadd; linarith
    have hsub_T₁ :
        {p ∈ Set.Ico a (a + ℓ) ×ˢ Set.Ico b (b + ℓ) | p.2 - b ≤ p.1 - a} ⊆
          (fun q : ℝ × ℝ ↦ (a + q.1, b + q.2)) '' T₁ := by
      rintro ⟨x, y⟩ ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hxy⟩
      refine ⟨(x - a, y - b), ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, hxy⟩,
        Prod.ext (add_sub_cancel a x) (add_sub_cancel b y)⟩
    have himg_eq : (fun q : ℝ × ℝ ↦ (a + q.1, b + q.2)) '' T₁ =
        (fun p : ℝ × ℝ ↦ (p.1 - a, p.2 - b)) ⁻¹' T₁ := by
      ext ⟨x, y⟩
      simp only [mem_image, mem_preimage, Prod.mk.injEq]
      exact ⟨fun ⟨⟨u, v⟩, hT, hu, hv⟩ ↦ by convert hT using 2 <;> linarith,
        fun hT ↦ ⟨(x - a, y - b), hT, add_sub_cancel a x, add_sub_cancel b y⟩⟩
    have hmp_sub : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 - a, p.2 - b)) volume volume :=
      (measurePreserving_sub_right volume a).prod (measurePreserving_sub_right volume b)
    have hfin_img : volume ((fun q : ℝ × ℝ ↦ (a + q.1, b + q.2)) '' T₁) ≠ ⊤ := by
      rw [himg_eq, hmp_sub.measure_preimage hT₁_meas.nullMeasurableSet]
      exact hT₁_fin
    calc
      volume.real {p ∈ Set.Ico a (a + ℓ) ×ˢ Set.Ico b (b + ℓ) | p.2 - b ≤ p.1 - a}
          ≤ volume.real ((fun q : ℝ × ℝ ↦ (a + q.1, b + q.2)) '' T₁) :=
            measureReal_mono (h₂ := hfin_img) hsub_T₁
      _ = volume.real T₁ := by
            rw [himg_eq, measureReal_def, hmp_sub.measure_preimage hT₁_meas.nullMeasurableSet,
              ← measureReal_def]
      _ = ℓ ^ 2 / 2 := hT₁_real
  have hfin_box : ∀ (a₁ b₁ a₂ b₂ : ℝ), volume (Set.Ico a₁ b₁ ×ˢ Set.Ico a₂ b₂) ≠ ⊤ :=
    fun _ _ _ _ ↦ by
      change (volume.prod volume) _ ≠ ⊤
      rw [prod_prod]; exact ENNReal.mul_ne_top measure_Ico_lt_top.ne measure_Ico_lt_top.ne
  have hdiag_vol : ∀ r : Fin n, volume.real (diagTerm r) ≤ w ^ 2 / 2 := by
    intro r
    have hswap_pre : Prod.swap ⁻¹'
        {p ∈ Set.Ico ((r.val : ℝ) * s) ((r.val : ℝ) * s + w) ×ˢ
            Set.Ico ((r.val : ℝ) * s) ((r.val : ℝ) * s + w) |
          p.2 - (r.val : ℝ) * s ≤ p.1 - (r.val : ℝ) * s} = diagTerm r := by
      ext ⟨x, y⟩; simp [diagTerm, and_comm]
    have hmeas_t : MeasurableSet
        {p ∈ Set.Ico ((r.val : ℝ) * s) ((r.val : ℝ) * s + w) ×ˢ
            Set.Ico ((r.val : ℝ) * s) ((r.val : ℝ) * s + w) |
          p.2 - (r.val : ℝ) * s ≤ p.1 - (r.val : ℝ) * s} :=
      (measurableSet_Ico.prod measurableSet_Ico).inter
        (isClosed_le (continuous_snd.sub continuous_const)
          (continuous_fst.sub continuous_const)).measurableSet
    have h1 : volume.real (diagTerm r) = volume.real (Prod.swap ⁻¹'
        {p ∈ Set.Ico ((r.val : ℝ) * s) ((r.val : ℝ) * s + w) ×ˢ
            Set.Ico ((r.val : ℝ) * s) ((r.val : ℝ) * s + w) |
          p.2 - (r.val : ℝ) * s ≤ p.1 - (r.val : ℝ) * s}) :=
      congrArg volume.real hswap_pre.symm
    rw [h1]
    change (volume.prod volume).real _ ≤ _
    rw [measureReal_def, Measure.measurePreserving_swap.measure_preimage hmeas_t.nullMeasurableSet,
      ← measureReal_def]
    exact htri_vol _ _ w hw_nn
  have hwrap_vol : ∀ r : Fin n,
      volume.real (wrapTerm r) ≤ if r.val + 1 < n then c ^ 2 / 2 else 0 := by
    intro r
    dsimp only [wrapTerm]
    split_ifs with hr
    · have h2_eq : {p ∈ Set.Ico ((r.val : ℝ) * s + (w - c)) ((r.val : ℝ) * s + w) ×ˢ
              Set.Ico (((r.val + 1 : ℕ) : ℝ) * s) (((r.val + 1 : ℕ) : ℝ) * s + c) |
            p.2 ≤ p.1 + 1} =
          {p ∈ Set.Ico ((r.val : ℝ) * s + (w - c)) ((r.val : ℝ) * s + (w - c) + c) ×ˢ
              Set.Ico (((r.val + 1 : ℕ) : ℝ) * s) (((r.val + 1 : ℕ) : ℝ) * s + c) |
            p.2 - ((r.val + 1 : ℕ) : ℝ) * s ≤ p.1 - ((r.val : ℝ) * s + (w - c))} := by
        ext ⟨x, y⟩
        simp only [mem_ofPred_eq, mem_prod, mem_Ico]
        have hdiff : (r.val : ℝ) * s + (w - c) + c = (r.val : ℝ) * s + w := by ring
        have hline : y - ((r.val + 1 : ℕ) : ℝ) * s ≤ x - ((r.val : ℝ) * s + (w - c)) ↔
            y ≤ x + 1 := by
          rw [hc_eq]
          push_cast
          constructor <;> intro h <;> linarith
        rw [hdiff, hline]
      rw [h2_eq]
      exact htri_vol _ _ c hc_nn
    · simp
  have hD1_vol : volume.real ((B ×ˢ B) ∩ planarMainStrip L) ≤
      (n : ℝ) * (w ^ 2 / 2) + ((n - 1 : ℕ) : ℝ) * (c ^ 2 / 2) := by
    have hterm_fin : ∀ r : Fin n, volume (diagTerm r ∪ wrapTerm r) ≠ ⊤ := fun r ↦ by
      refine measure_union_ne_top
        (measure_ne_top_of_subset (fun _ h ↦ h.1) (hfin_box _ _ _ _)) ?_
      dsimp only [wrapTerm]; split_ifs
      · exact measure_ne_top_of_subset (fun _ h ↦ h.1) (hfin_box _ _ _ _)
      · simp
    have hunion_fin : volume (⋃ r : Fin n, (diagTerm r ∪ wrapTerm r)) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_iUnion_fintype_le volume _)
        (ENNReal.sum_lt_top.mpr fun r _ ↦ (hterm_fin r).lt_top))
    have hsum_ite : ∑ r : Fin n, (if r.val + 1 < n then c ^ 2 / 2 else 0) =
        ((n - 1 : ℕ) : ℝ) * (c ^ 2 / 2) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard : (Finset.univ.filter fun r : Fin n ↦ r.val + 1 < n).card = n - 1 := by
        have hbi : (Finset.univ.filter fun r : Fin n ↦ r.val + 1 < n).image Fin.val =
            Finset.range (n - 1) := by
          ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          exact ⟨fun ⟨r, hr, hk_eq⟩ ↦ by omega, fun hk ↦ ⟨⟨k, by omega⟩, by dsimp; omega, rfl⟩⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, hbi, Finset.card_range]
      exact_mod_cast hcard
    have hunion_sum : volume.real (⋃ r : Fin n, (diagTerm r ∪ wrapTerm r)) ≤
        ∑ r : Fin n, volume.real (diagTerm r ∪ wrapTerm r) := by
      rw [measureReal_def]
      have hsum_top : ∑ r : Fin n, volume (diagTerm r ∪ wrapTerm r) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun r _ ↦ hterm_fin r
      exact ((ENNReal.toReal_le_toReal hunion_fin hsum_top).mpr
        (measure_iUnion_fintype_le volume _)).trans_eq (ENNReal.toReal_sum fun r _ ↦ hterm_fin r)
    calc
      volume.real ((B ×ˢ B) ∩ planarMainStrip L)
          ≤ volume.real (⋃ r : Fin n, (diagTerm r ∪ wrapTerm r)) :=
            measureReal_mono (h₂ := hunion_fin) hD1_sub
      _ ≤ ∑ r : Fin n, volume.real (diagTerm r ∪ wrapTerm r) := hunion_sum
      _ ≤ ∑ r : Fin n, (volume.real (diagTerm r) + volume.real (wrapTerm r)) :=
            Finset.sum_le_sum fun r _ ↦ measureReal_union_le _ _
      _ = (∑ r : Fin n, volume.real (diagTerm r)) + ∑ r : Fin n, volume.real (wrapTerm r) :=
            Finset.sum_add_distrib
      _ ≤ (n : ℝ) * (w ^ 2 / 2) + ((n - 1 : ℕ) : ℝ) * (c ^ 2 / 2) := by
            have h1 : ∑ r : Fin n, volume.real (diagTerm r) ≤ (n : ℝ) * (w ^ 2 / 2) := by
              calc
                ∑ r : Fin n, volume.real (diagTerm r)
                    ≤ ∑ _r : Fin n, (w ^ 2 / 2) := Finset.sum_le_sum fun r _ ↦ hdiag_vol r
                _ = (n : ℝ) * (w ^ 2 / 2) := by
                      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have h2 : ∑ r : Fin n, volume.real (wrapTerm r) ≤
                ((n - 1 : ℕ) : ℝ) * (c ^ 2 / 2) :=
              (Finset.sum_le_sum fun r _ ↦ hwrap_vol r).trans_eq hsum_ite
            linarith
  have hD2_vol : volume.real ((B ×ˢ B) ∩ planarWrapStrip L) ≤ c ^ 2 / 2 := by
    have h2_eq :
        {p ∈ Set.Ico (((n - 1 : ℕ) : ℝ) * s + (w - c)) (((n - 1 : ℕ) : ℝ) * s + w) ×ˢ
              Set.Ico (0 : ℝ) c |
          p.2 ≤ p.1 + 1 - L} =
        {p ∈ Set.Ico (((n - 1 : ℕ) : ℝ) * s + (w - c))
              (((n - 1 : ℕ) : ℝ) * s + (w - c) + c) ×ˢ
              Set.Ico (0 : ℝ) (0 + c) |
          p.2 - 0 ≤ p.1 - (((n - 1 : ℕ) : ℝ) * s + (w - c))} := by
      ext ⟨x, y⟩
      simp only [mem_ofPred_eq, mem_prod, mem_Ico, zero_add, sub_zero]
      have hdiff : ((n - 1 : ℕ) : ℝ) * s + (w - c) + c = ((n - 1 : ℕ) : ℝ) * s + w := by ring
      have hline : y ≤ x - (((n - 1 : ℕ) : ℝ) * s + (w - c)) ↔ y ≤ x + 1 - L := by
        rw [hc_eq, hL_id]
        constructor <;> intro h <;> linarith
      rw [hdiff, hline]
    have hfin_rhs : volume
        {p ∈ Set.Ico (((n - 1 : ℕ) : ℝ) * s + (w - c)) (((n - 1 : ℕ) : ℝ) * s + w) ×ˢ
              Set.Ico (0 : ℝ) c |
          p.2 ≤ p.1 + 1 - L} ≠ ⊤ :=
      measure_ne_top_of_subset (fun _ h ↦ h.1) (hfin_box _ _ _ _)
    calc
      volume.real ((B ×ˢ B) ∩ planarWrapStrip L)
          ≤ volume.real
              {p ∈ Set.Ico (((n - 1 : ℕ) : ℝ) * s + (w - c)) (((n - 1 : ℕ) : ℝ) * s + w) ×ˢ
                    Set.Ico (0 : ℝ) c |
                p.2 ≤ p.1 + 1 - L} := measureReal_mono (h₂ := hfin_rhs) hD2_sub
      _ ≤ c ^ 2 / 2 := by rw [h2_eq]; exact htri_vol _ _ c hc_nn
  have hunion_split :
      (B ×ˢ B) ∩ (planarMainStrip L ∪ planarWrapStrip L) =
        ((B ×ˢ B) ∩ planarMainStrip L) ∪ ((B ×ˢ B) ∩ planarWrapStrip L) :=
    inter_union_distrib_left _ _ _
  have halg_eq :
      (n : ℝ) * (w ^ 2 / 2) + ((n - 1 : ℕ) : ℝ) * (c ^ 2 / 2) + c ^ 2 / 2 =
        (ξ + √(2 * ξ ^ 2 - 2 * ξ + 1) - 1) * L := by
    have hc_val : c = (W + ξ - 1) / W := hc_eq.trans hc_pos
    have hw_val : w = ξ / W := by
      dsimp only [w]; rw [hs_eq]; ring
    have hn_split : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      rw [Nat.cast_sub hn]; push_cast; ring
    have hcombine :
        (n : ℝ) * (w ^ 2 / 2) + ((n - 1 : ℕ) : ℝ) * (c ^ 2 / 2) + c ^ 2 / 2 =
          (n : ℝ) * (w ^ 2 / 2 + c ^ 2 / 2) := by
      linear_combination (c ^ 2 / 2) * hn_split
    rw [hcombine, hnW, hw_val, hc_val]
    change W * L * ((ξ / W) ^ 2 / 2 + ((W + ξ - 1) / W) ^ 2 / 2) = (ξ + W - 1) * L
    have h1 : W * L * ((ξ / W) ^ 2 / 2 + ((W + ξ - 1) / W) ^ 2 / 2) =
        L * (ξ ^ 2 + (W + ξ - 1) ^ 2) / (2 * W) := by
      field_simp [hW_pos.ne']
    rw [h1, div_eq_iff (by positivity)]
    linear_combination (-L) * hW_sq
  calc
    volume.real ((B ×ˢ B) ∩ (planarMainStrip L ∪ planarWrapStrip L))
        ≤ volume.real ((B ×ˢ B) ∩ planarMainStrip L) +
            volume.real ((B ×ˢ B) ∩ planarWrapStrip L) := by
          rw [hunion_split]; exact measureReal_union_le _ _
    _ ≤ (n : ℝ) * (w ^ 2 / 2) + ((n - 1 : ℕ) : ℝ) * (c ^ 2 / 2) + c ^ 2 / 2 :=
          add_le_add hD1_vol hD2_vol
    _ = (ξ + √(2 * ξ ^ 2 - 2 * ξ + 1) - 1) * L := halg_eq

/-- Sharpness of `Theorem~\ref{thm:1}` (`main.tex`, lines 324–327): when
$n = \frac{\sqrt{k^2 + 1}\,L}{k + 1}$ for integers $k \ge 0$, $n \ge 1$ and real $L \ge 1$, the
$k + 1$ cyclically alternating families $A_i$ ($i \in \mathrm{Fin}(k + 1)$) of $n$ equidistant
intervals of length $1/\sqrt{k^2 + 1}$ form a measurable partition of $\mathrm{AddCircle}\ L$
achieving equality $\sum_{i=1}^{k+1} \Phi(A_i) = (\sqrt{k^2 + 1} - k) L$. -/
theorem sum_smallDiffMeasure_cyclicEquidistantPartition (k n : ℕ) (hn : 1 ≤ n)
    {L : ℝ} [Fact (0 < L)] (hL : 1 ≤ L)
    (hn_eq : (n : ℝ) = √((k : ℝ) ^ 2 + 1) * L / ((k + 1 : ℕ) : ℝ)) :
    let A : Fin (k + 1) → Set (AddCircle L) := fun i ↦
      (((i.val : ℝ) * (L / (((k + 1) * n : ℕ) : ℝ)) : ℝ) : AddCircle L) +ᵥ
        equidistantCircleIntervals n L (1 / ((k + 1 : ℕ) : ℝ))
    (∀ i, MeasurableSet (A i)) ∧
    Pairwise (Disjoint on A) ∧
    (⋃ i, A i) = Set.univ ∧
    ∑ i : Fin (k + 1), smallDiffMeasure (A i) = (√((k : ℝ) ^ 2 + 1) - (k : ℝ)) * L := by
  intro A
  have hL_pos : 0 < L := Fact.out
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let ξ : ℝ := 1 / ((k + 1 : ℕ) : ℝ)
  have hξ_mem : ξ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ k + 1)) hk1_pos.le⟩
  have hW_eq : √(2 * ξ ^ 2 - 2 * ξ + 1) = √((k : ℝ) ^ 2 + 1) / ((k + 1 : ℕ) : ℝ) := by
    have hrad : 2 * ξ ^ 2 - 2 * ξ + 1 = ((k : ℝ) ^ 2 + 1) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
      dsimp only [ξ]; field_simp [hk1_pos.ne']; push_cast; ring
    rw [hrad, Real.sqrt_div (by positivity), Real.sqrt_sq hk1_pos.le]
  have hn_eq' : (n : ℝ) = √(2 * ξ ^ 2 - 2 * ξ + 1) * L := by
    rw [hW_eq, hn_eq]; ring
  let A₀ := equidistantCircleIntervals n L ξ
  have hA₀_union : IsFiniteCircleIntervalUnion A₀ :=
    ⟨n, fun r ↦ ((↑) : ℝ → AddCircle L) ''
        Set.Ico ((r.val : ℝ) * (L / (n : ℝ)))
          ((r.val : ℝ) * (L / (n : ℝ)) + ξ * (L / (n : ℝ))),
      fun _ ↦ ⟨Set.Ico _ _, Set.ordConnected_Ico, rfl⟩,
      by dsimp only [A₀, equidistantCircleIntervals]; rw [image_iUnion]⟩
  have hA₀_meas : MeasurableSet A₀ := hA₀_union.measurableSet
  have hA_meas : ∀ i : Fin (k + 1), MeasurableSet (A i) := fun i ↦ by
    let c := (((i.val : ℝ) * (L / (((k + 1) * n : ℕ) : ℝ)) : ℝ) : AddCircle L)
    have heq : A i = (-c + ·) ⁻¹' A₀ := by
      ext y
      dsimp only [A, A₀, ξ, c]
      simp only [mem_vadd_set_iff_neg_vadd_mem, mem_preimage, vadd_eq_add]
    exact heq ▸ hA₀_meas.preimage (measurable_const_add (-c))
  let δ : ℝ := L / (((k + 1) * n : ℕ) : ℝ)
  have hδ_pos : 0 < δ := div_pos hL_pos (Nat.cast_pos.mpr (by positivity))
  have hcell_id : ∀ (r : Fin n) (i : Fin (k + 1)),
      (r.val : ℝ) * (L / (n : ℝ)) + (i.val : ℝ) * δ =
        ((r.val * (k + 1) + i.val : ℕ) : ℝ) * δ := fun r i ↦ by
    dsimp only [δ]; push_cast; field_simp [hn_pos.ne', hk1_pos.ne']
  have hw_eq_δ : ξ * (L / (n : ℝ)) = δ := by
    dsimp only [ξ, δ]; push_cast; field_simp [hn_pos.ne', hk1_pos.ne']
  have hA_mem_iff : ∀ (i : Fin (k + 1)) (t : ℝ), t ∈ Set.Ico 0 L →
      ((t : AddCircle L) ∈ A i ↔
        ∃ r : Fin n, t ∈ Set.Ico (((r.val * (k + 1) + i.val : ℕ) : ℝ) * δ)
          (((r.val * (k + 1) + i.val + 1 : ℕ) : ℝ) * δ)) := by
    intro i t ht
    have htQ : t ∈ Set.Ico 0 (0 + L) := by simpa only [zero_add] using ht
    dsimp only [A, equidistantCircleIntervals]
    simp only [mem_vadd_set_iff_neg_vadd_mem, mem_image, mem_iUnion, Set.mem_Ico, vadd_eq_add]
    constructor
    · rintro ⟨u, ⟨r, hu1, hu2⟩, hut⟩
      have hu2' : u < (r.val : ℝ) * (L / (n : ℝ)) + ξ * (L / (n : ℝ)) := hu2
      have huQ : u ∈ Set.Ico 0 (0 + L) := by
        rw [zero_add]
        refine ⟨le_trans (by positivity) hu1, lt_of_lt_of_le hu2' ?_⟩
        have hrn : ((r.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr r.isLt
        have hξ1 : ξ ≤ 1 := hξ_mem.2
        have hmul_le : ξ * (L / (n : ℝ)) ≤ 1 * (L / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hξ1 (by positivity)
        calc
          (r.val : ℝ) * (L / (n : ℝ)) + ξ * (L / (n : ℝ))
              ≤ (r.val : ℝ) * (L / (n : ℝ)) + 1 * (L / (n : ℝ)) := by linarith
          _ = ((r.val + 1 : ℕ) : ℝ) * (L / (n : ℝ)) := by push_cast; ring
          _ ≤ (n : ℝ) * (L / (n : ℝ)) := mul_le_mul_of_nonneg_right hrn (by positivity)
          _ = L := mul_div_cancel₀ _ hn_pos.ne'
      have hu_add_Q : u + (i.val : ℝ) * δ ∈ Set.Ico 0 (0 + L) := by
        rw [zero_add]
        have hu_nn : 0 ≤ u := le_trans (by positivity) hu1
        have hid_nn : 0 ≤ (i.val : ℝ) * δ := by positivity
        have hwd := hw_eq_δ
        dsimp only [ξ] at hwd
        have hcell' := hcell_id r i
        push_cast at hcell'
        have hu_hi : u + (i.val : ℝ) * δ < ((r.val * (k + 1) + i.val + 1 : ℕ) : ℝ) * δ := by
          push_cast; linarith [hu2', hcell', hwd]
        have hidx : ((r.val * (k + 1) + i.val + 1 : ℕ) : ℝ) ≤ (((k + 1) * n : ℕ) : ℝ) :=
          Nat.cast_le.mpr (by nlinarith [r.isLt, i.isLt])
        refine ⟨by linarith, lt_of_lt_of_le hu_hi ?_⟩
        calc
          ((r.val * (k + 1) + i.val + 1 : ℕ) : ℝ) * δ
              ≤ (((k + 1) * n : ℕ) : ℝ) * δ := mul_le_mul_of_nonneg_right hidx hδ_pos.le
          _ = L := by dsimp only [δ]; exact mul_div_cancel₀ _ (by positivity)
      have hcoe : ((u + (i.val : ℝ) * δ : ℝ) : AddCircle L) = (t : AddCircle L) := by
        dsimp only [δ] at hut ⊢
        rw [AddCircle.coe_add L, hut]
        abel
      have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico hu_add_Q htQ).mp hcoe
      have hwd := hw_eq_δ
      dsimp only [ξ] at hwd
      have hcell' := hcell_id r i
      push_cast at hcell'
      refine ⟨r, ?_, ?_⟩
      · push_cast; linarith [hu1, hcell']
      · push_cast; linarith [hu2', hcell', hwd]
    · rintro ⟨r, ht1, ht2⟩
      have hwd := hw_eq_δ
      dsimp only [ξ] at hwd
      have hcell' := hcell_id r i
      push_cast at hcell' ht1 ht2
      refine ⟨t - (i.val : ℝ) * δ, ⟨r, ?_, ?_⟩, ?_⟩
      · linarith [ht1, hcell']
      · linarith [ht2, hcell', hwd]
      · dsimp only [δ]; rw [AddCircle.coe_sub L]; abel
  have hA_disj : Pairwise (Disjoint on A) := by
    intro i j hij
    dsimp only [onFun]
    rw [Set.disjoint_left]
    intro y hyi hyj
    let e := AddCircle.measurableEquivIco L 0 y
    have he_mem : e.1 ∈ Set.Ico 0 L := by simpa only [zero_add] using e.2
    have he_eq : ((e : ℝ) : AddCircle L) = y :=
      (AddCircle.measurableEquivIco L 0).symm_apply_apply y
    rw [← he_eq] at hyi hyj
    obtain ⟨r₁, h1a, h1b⟩ := (hA_mem_iff i e.1 he_mem).mp hyi
    obtain ⟨r₂, h2a, h2b⟩ := (hA_mem_iff j e.1 he_mem).mp hyj
    have hidx_ne : r₁.val * (k + 1) + i.val ≠ r₂.val * (k + 1) + j.val := by
      intro heq
      have hmod1 : (r₁.val * (k + 1) + i.val) % (k + 1) = i.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]
      have hmod2 : (r₂.val * (k + 1) + j.val) % (k + 1) = j.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      have hij_val : i.val = j.val := hmod1.symm.trans ((congrArg (· % (k + 1)) heq).trans hmod2)
      exact hij (Fin.ext hij_val)
    rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
    · have hle : ((r₁.val * (k + 1) + i.val + 1 : ℕ) : ℝ) * δ ≤
          ((r₂.val * (k + 1) + j.val : ℕ) : ℝ) * δ :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt) hδ_pos.le
      linarith
    · have hle : ((r₂.val * (k + 1) + j.val + 1 : ℕ) : ℝ) * δ ≤
          ((r₁.val * (k + 1) + i.val : ℕ) : ℝ) * δ :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hgt) hδ_pos.le
      linarith
  have hA_univ : (⋃ i, A i) = Set.univ := by
    rw [eq_univ_iff_forall]
    intro y
    let e := AddCircle.measurableEquivIco L 0 y
    have he_mem : e.1 ∈ Set.Ico 0 L := by simpa only [zero_add] using e.2
    have he_eq : ((e : ℝ) : AddCircle L) = y :=
      (AddCircle.measurableEquivIco L 0).symm_apply_apply y
    rw [← he_eq, mem_iUnion]
    let q := Nat.floor (e.1 / δ)
    have hq_le : (q : ℝ) * δ ≤ e.1 :=
      (le_div_iff₀ hδ_pos).mp (Nat.floor_le (div_nonneg he_mem.1 hδ_pos.le))
    have hq_lt : e.1 < ((q + 1 : ℕ) : ℝ) * δ := by
      push_cast; exact (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one (e.1 / δ))
    have hq_lt_tot : q < (k + 1) * n := by
      have h1 : (q : ℝ) < (((k + 1) * n : ℕ) : ℝ) := by
        have h2 : (q : ℝ) * δ < (((k + 1) * n : ℕ) : ℝ) * δ := by
          have hL_eq : (((k + 1) * n : ℕ) : ℝ) * δ = L := by
            dsimp only [δ]; exact mul_div_cancel₀ _ (by positivity)
          linarith [he_mem.2]
        exact lt_of_mul_lt_mul_right h2 hδ_pos.le
      exact Nat.cast_lt.mp h1
    let i : Fin (k + 1) := ⟨q % (k + 1), Nat.mod_lt _ (by omega)⟩
    let r : Fin n := ⟨q / (k + 1), Nat.div_lt_of_lt_mul (by linarith [Nat.mul_comm (k + 1) n])⟩
    have hq_decomp : r.val * (k + 1) + i.val = q := by
      dsimp only [r, i]; linarith [Nat.div_add_mod q (k + 1)]
    refine ⟨i, (hA_mem_iff i e.1 he_mem).mpr ⟨r, ?_, ?_⟩⟩
    · rw [hq_decomp]; exact hq_le
    · rw [hq_decomp]; exact hq_lt
  have hA₀_Φ := (smallDiffMeasure_equidistantCircleIntervals hn hL hξ_mem hn_eq').2
  have hsum_eq : ∑ i : Fin (k + 1), smallDiffMeasure (A i) =
      (√((k : ℝ) ^ 2 + 1) - (k : ℝ)) * L := by
    have hterm : ∀ i : Fin (k + 1),
        smallDiffMeasure (A i) = (ξ + √(2 * ξ ^ 2 - 2 * ξ + 1) - 1) * L := fun i ↦ by
      dsimp only [A, A₀] at hA₀_Φ ⊢
      rw [smallDiffMeasure_vadd, hA₀_Φ]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hW_eq]
    dsimp only [ξ]
    field_simp [hk1_pos.ne']
    push_cast
    ring
  exact ⟨hA_meas, hA_disj, hA_univ, hsum_eq⟩

end Papers.arxiv_2410_23868
