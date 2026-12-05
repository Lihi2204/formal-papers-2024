module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \ the Gauss-Green Formula\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09214.AdaptedOpenSets

/-!
# Intersection and Union Bounds for Collar Weak-* Limit Measures

This module formalizes Section 7.1 (Lemma 7.3) of Gui-Qiang G. Chen, Christopher Irving, and
Monica Torres, *Extended Divergence-Measure Fields, the Gauss-Green Formula and Cauchy Fluxes*
(`arXiv:2410.09214v1`), under standard Lean axioms.

## Main declarations

- **Finite intersection and union bounds for collar weak-* limit measures**:
  `collarWeakStarLimit_biInter_le_sum`, `collarWeakStarLimit_biUnion_le_sum`,
  `collarWeakStarLimit_iInter_le_sum_of_nhdsWithin`, and
  `collarWeakStarLimit_iUnion_le_sum_of_nhdsWithin`.
- **Sequential counterexample at parallel-set boundary atoms**:
  `exists_collarWeakStarLimit_inter_gt_sum`.

## Source correspondence

- Lines 2602–2668, Lemma 7.3 (`\label{lem:eta_intersection}`, items
  `\label{item:upperbound_intersection}` and `\label{item:upperbound_union}`):
  `collarWeakStarLimit_biInter_le_sum`, `collarWeakStarLimit_biUnion_le_sum`,
  `collarWeakStarLimit_iInter_le_sum_of_nhdsWithin`,
  `collarWeakStarLimit_iUnion_le_sum_of_nhdsWithin`, and
  `exists_collarWeakStarLimit_inter_gt_sum`.

## Formalization notes

- In Lemma 7.3 (`arXiv:2410.09214v1`, Section 7.1, lines 2602–2668, `\label{lem:eta_intersection}`),
  the proof at line 2640 invokes the pointwise closed-collar inclusion
  $(U_1 \cap \dots \cap U_N) \setminus \overline{(U_1 \cap \dots \cap U_N)^\varepsilon} \subseteq
  \bigcup_{i=1}^N (U_i \setminus \overline{U_i^\varepsilon})$. Because $\overline{U^\varepsilon}$
  can be strictly smaller than $\{x \in \overline{U} : \mathrm{dist}(x, \partial U) \ge
  \varepsilon\}$ at interior local maxima of the boundary distance, this inclusion can fail at
  points of $\partial(U_i^\varepsilon)$. Along a sparse sequence $\varepsilon_k \to 0^+$ where
  $\mu$ places atoms on $\partial(U_1^{\varepsilon_k}) \cap \partial(U_2^{\varepsilon_k})$, the
  bound in Lemma 7.3(i) can fail (`exists_collarWeakStarLimit_inter_gt_sum`: on
  $\Omega = B_2(0) \subset \mathbb{R}^1$ there exist $U_1, U_2 \in \mathcal{O}_\mu$ with
  $U_1 \cap U_2 \in \mathcal{O}_\mu$ and $\varepsilon_k \to 0^+$ along which the collar measures
  of $U_1$ and $U_2$ converge weakly-* to $0$ while those of $U_1 \cap U_2$ converge weakly-* to
  $\delta_0$). Both bounds (i) and (ii) hold whenever for each $i$ either
  $\mu(\Omega \cap \partial(U_i^{\varepsilon_k})) = 0$ for all $k$ (which can always be arranged on
  a countable-avoiding subsequence via `exists_isCollarWeakStarLimit_avoiding_countable`) or the
  full continuous collar weak-* limit as $\varepsilon \to 0^+$ exists
  (`collarWeakStarLimit_biInter_le_sum`, `collarWeakStarLimit_biUnion_le_sum`,
  `collarWeakStarLimit_iInter_le_sum_of_nhdsWithin`,
  `collarWeakStarLimit_iUnion_le_sum_of_nhdsWithin`).
-/

public section

namespace Papers.arxiv_2410_09214

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

local notation "Euc" => EuclideanSpace ℝ

/-! ### 1. Finite intersection and union bounds for collar weak-* limit measures -/

section EtaIntersectionAndUnion

variable {n : ℕ}

private lemma sdiff_parallelSet_biInter_subset {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {U : ι → Set (Euc (Fin n))} (hU : ∀ i ∈ s, IsOpen (U i)) {ε : ℝ} (hε : 0 < ε) :
    (⋂ i ∈ s, U i) \ parallelSet (⋂ i ∈ s, U i) ε ⊆
      ⋃ i ∈ s, (U i \ parallelSet (U i) ε) := by
  intro x hx
  have hmin (t : Finset ι) (ht : t.Nonempty) :
      (t.inf' ht fun i ↦ Metric.infEDist x (U i)ᶜ) =
        Metric.infEDist x (⋃ i ∈ t, (U i)ᶜ) := by
    induction ht using Finset.Nonempty.cons_induction with
    | singleton a => simp
    | cons a r har hne ih =>
      rw [Finset.inf'_cons hne, ih]
      have hunion : (⋃ i ∈ Finset.cons a r har, (U i)ᶜ) = (U a)ᶜ ∪ ⋃ i ∈ r, (U i)ᶜ := by
        ext y; simp
      rw [hunion, Metric.infEDist_union]
  rw [sdiff_parallelSet_eq_setOf_infEDist_le _ hε] at hx
  obtain ⟨hx_mem, hx_le⟩ := hx
  have hopen_inter : IsOpen (⋂ i ∈ s, U i) := isOpen_biInter_finset hU
  rw [infEDist_frontier_eq_infEDist_compl hopen_inter hx_mem, Set.compl_iInter₂,
    ← hmin s hs, Finset.inf'_le_iff] at hx_le
  obtain ⟨i, his, hle_i⟩ := hx_le
  have hxi : x ∈ U i := Set.mem_iInter₂.mp hx_mem i his
  rw [← infEDist_frontier_eq_infEDist_compl (hU i his) hxi] at hle_i
  exact Set.mem_iUnion₂.mpr ⟨i, his,
    (sdiff_parallelSet_eq_setOf_infEDist_le (U i) hε).symm ▸ ⟨hxi, hle_i⟩⟩

private lemma sdiff_parallelSet_biUnion_subset {ι : Type*} (s : Finset ι)
    {U : ι → Set (Euc (Fin n))} (hU : ∀ i ∈ s, IsOpen (U i)) {ε : ℝ} (hε : 0 < ε) :
    (⋃ i ∈ s, U i) \ parallelSet (⋃ i ∈ s, U i) ε ⊆
      ⋃ i ∈ s, (U i \ parallelSet (U i) ε) := by
  intro x hx
  rw [sdiff_parallelSet_eq_setOf_infEDist_le _ hε] at hx
  obtain ⟨hx_mem, hx_le⟩ := hx
  have hopen_union : IsOpen (⋃ i ∈ s, U i) := isOpen_biUnion hU
  rw [infEDist_frontier_eq_infEDist_compl hopen_union hx_mem] at hx_le
  obtain ⟨i, his, hxi⟩ := Set.mem_iUnion₂.mp hx_mem
  have hle_i : Metric.infEDist x (frontier (U i)) ≤ ENNReal.ofReal ε := by
    rw [infEDist_frontier_eq_infEDist_compl (hU i his) hxi]
    exact (Metric.infEDist_anti (Set.compl_subset_compl.mpr
      (Set.subset_iUnion₂_of_subset i his subset_rfl))).trans hx_le
  exact Set.mem_iUnion₂.mpr ⟨i, his,
    (sdiff_parallelSet_eq_setOf_infEDist_le (U i) hε).symm ▸ ⟨hxi, hle_i⟩⟩

private lemma sdiff_parallelSet_subset_closure_union_frontier (W : Set (Euc (Fin n))) :
    ∀ ε : ℝ,
      W \ parallelSet W ε ⊆ (W \ closure (parallelSet W ε)) ∪ frontier (parallelSet W ε) := by
  intro ε x ⟨hxW, hxnot⟩
  by_cases hxcl : x ∈ closure (parallelSet W ε)
  · right
    rw [frontier]
    exact ⟨hxcl, fun hxint ↦ hxnot (interior_subset hxint)⟩
  · exact Or.inl ⟨hxW, hxcl⟩

private lemma sdiff_parallelSet_subset_scaled_sdiff_closure (W : Set (Euc (Fin n)))
    {ε r : ℝ} (hε : 0 < ε) (hr : 1 < r) :
    W \ parallelSet W ε ⊆ W \ closure (parallelSet W (r * ε)) := by
  have hrε : 0 < r * ε := mul_pos (zero_lt_one.trans hr) hε
  have hlt : ε < r * ε := lt_mul_of_one_lt_left hε hr
  rw [sdiff_parallelSet_eq_setOf_infEDist_le W hε]
  intro x hx
  exact setOf_infEDist_lt_subset_sdiff_closure_parallelSet W hrε
    ⟨hx.1, hx.2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hrε).mpr hlt)⟩

private lemma setIntegral_biUnion_finset_le {ι : Type*} (s : Finset ι)
    {B : ι → Set (Euc (Fin n))} (hB : ∀ i ∈ s, MeasurableSet (B i))
    {μ : Measure (Euc (Fin n))} {φ : Euc (Fin n) → ℝ} (hφ_int : Integrable φ μ)
    (hφ_nn : ∀ x, 0 ≤ φ x) :
    ∫ x in ⋃ i ∈ s, B i, φ x ∂μ ≤ ∑ i ∈ s, ∫ x in B i, φ x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    have hBa : MeasurableSet (B a) := hB a (Finset.mem_insert_self a t)
    have hBt : MeasurableSet (⋃ i ∈ t, B i) :=
      t.measurableSet_biUnion fun i hi ↦ hB i (Finset.mem_insert_of_mem hi)
    have hunion : (⋃ i ∈ insert a t, B i) = B a ∪ ((⋃ i ∈ t, B i) \ B a) := by
      rw [Finset.set_biUnion_insert, ← Set.union_sdiff_self]
    rw [hunion, setIntegral_union disjoint_sdiff_self_right (hBt.diff hBa)
      hφ_int.integrableOn hφ_int.integrableOn, Finset.sum_insert hat]
    refine add_le_add le_rfl ((setIntegral_mono_set hφ_int.integrableOn (ae_of_all _ hφ_nn)
      (Eventually.of_forall Set.sdiff_subset)).trans ?_)
    exact ih fun i hi ↦ hB i (Finset.mem_insert_of_mem hi)

private lemma measure_finset_sum_apply {ι : Type*} (s : Finset ι)
    (ν : ι → Measure (Euc (Fin n))) (B : Set (Euc (Fin n))) :
    (∑ i ∈ s, ν i) B = ∑ i ∈ s, ν i B := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, add_apply, Finset.sum_insert hat, ih]

private lemma integral_finset_sum_measure_eq {ι : Type*} (s : Finset ι)
    (ν : ι → Measure (Euc (Fin n))) (hfin : ∀ i ∈ s, IsFiniteMeasure (ν i))
    {φ : Euc (Fin n) → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∫ x, φ x ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫ x, φ x ∂(ν i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    let _ : IsFiniteMeasure (ν a) := hfin a (Finset.mem_insert_self a t)
    let _ : IsFiniteMeasure (∑ i ∈ t, ν i) := ⟨by
      rw [measure_finset_sum_apply]
      exact ENNReal.sum_lt_top.mpr fun i hi ↦
        @measure_lt_top _ _ (ν i) (hfin i (Finset.mem_insert_of_mem hi)) _⟩
    rw [Finset.sum_insert hat, Finset.sum_insert hat,
      integral_add_measure (hφ.integrable_of_hasCompactSupport hc)
        (hφ.integrable_of_hasCompactSupport hc),
      ih fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)]

private lemma collarWeakStarLimit_le_finset_sum_core {ι : Type*} {Ω W : Set (Euc (Fin n))}
    (hΩ : IsOpen Ω) {μ νW : Measure (Euc (Fin n))} [IsLocallyFiniteMeasure μ]
    (s : Finset ι) {U : ι → Set (Euc (Fin n))} (hU : ∀ i ∈ s, IsOpen (U i))
    (ν : ι → Measure (Euc (Fin n))) {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k)
    (hε_lim : Tendsto ε atTop (𝓝 0))
    (hW_lim : TendstoWeakStarOn Ω atTop (fun k ↦ collarScaledMeasure Ω μ W (ε k)) νW)
    (hU_seq : ∀ i ∈ s,
      TendstoWeakStarOn Ω atTop (fun k ↦ collarScaledMeasure Ω μ (U i) (ε k)) (ν i))
    (hU_reg : ∀ i ∈ s, (∀ k, μ (Ω ∩ frontier (parallelSet (U i) (ε k))) = 0) ∨
      TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (U i)) (ν i))
    (hcol_sub : ∀ k, W \ parallelSet W (ε k) ⊆ ⋃ i ∈ s, (U i \ parallelSet (U i) (ε k))) :
    νW ≤ ∑ i ∈ s, ν i := by
  let _ := hW_lim.isFiniteMeasure
  have hfin_i : ∀ i ∈ s, IsFiniteMeasure (ν i) := fun i hi ↦ (hU_seq i hi).isFiniteMeasure
  let _ : IsFiniteMeasure (∑ i ∈ s, ν i) := ⟨by
    rw [measure_finset_sum_apply]
    exact ENNReal.sum_lt_top.mpr fun i hi ↦ @measure_lt_top _ _ (ν i) (hfin_i i hi) _⟩
  refine (measure_le_restrict_of_forall_nonneg_integral_le hΩ hW_lim.isMeasureConcentratedOn
    fun φ hφ hc hs hφ_nn ↦ ?_).trans Measure.restrict_le_self
  have hφ_int : Integrable φ μ := hφ.integrable_of_hasCompactSupport hc
  have hscale_le : ∀ r : ℝ, 1 < r →
      ∫ x, φ x ∂νW ≤ r * ∑ i ∈ s, ∫ x, φ x ∂(ν i) := fun r hr ↦ by
    have hr_pos : 0 < r := zero_lt_one.trans hr
    classical
    let term : ι → ℕ → ℝ := fun i k ↦
      if TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (U i)) (ν i) then
        r * ∫ x, φ x ∂(collarScaledMeasure Ω μ (U i) (r * ε k))
      else
        r * ∫ x, φ x ∂(collarScaledMeasure Ω μ (U i) (ε k))
    have hstep (k : ℕ) : ∫ x, φ x ∂(collarScaledMeasure Ω μ W (ε k)) ≤
        ∑ i ∈ s, term i k := by
      have hk_inv : 0 ≤ (ε k)⁻¹ := inv_nonneg.mpr (hε_pos k).le
      rw [collarScaledMeasure_def, integral_smul_measure, smul_eq_mul,
        ENNReal.toReal_ofReal hk_inv]
      have hW_sub : Ω ∩ (W \ closure (parallelSet W (ε k))) ⊆
          ⋃ i ∈ s, (Ω ∩ (U i \ parallelSet (U i) (ε k))) := fun x ⟨hxΩ, hxW⟩ ↦ by
        obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp
          (hcol_sub k (Set.sdiff_subset_sdiff_right subset_closure hxW))
        exact Set.mem_iUnion₂.mpr ⟨i, hi, hxΩ, hxi⟩
      have hmeas_i : ∀ i ∈ s, MeasurableSet (Ω ∩ (U i \ parallelSet (U i) (ε k))) :=
        fun i hi ↦ hΩ.measurableSet.inter
          ((hU i hi).measurableSet.diff (isOpen_parallelSet (hU i hi) (ε k)).measurableSet)
      have h1 : (ε k)⁻¹ * ∫ x in Ω ∩ (W \ closure (parallelSet W (ε k))), φ x ∂μ ≤
          ∑ i ∈ s, (ε k)⁻¹ * ∫ x in Ω ∩ (U i \ parallelSet (U i) (ε k)), φ x ∂μ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          ((setIntegral_mono_set hφ_int.integrableOn (ae_of_all _ hφ_nn)
            (Eventually.of_forall hW_sub)).trans
            (setIntegral_biUnion_finset_le s hmeas_i hφ_int hφ_nn)) hk_inv
      refine h1.trans (Finset.sum_le_sum fun i hi ↦ ?_)
      by_cases hnhds : TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (U i)) (ν i)
      · simp only [term, hnhds, ↓reduceIte, collarScaledMeasure_def, integral_smul_measure,
          smul_eq_mul]
        have hrk_pos : 0 < r * ε k := mul_pos hr_pos (hε_pos k)
        rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hrk_pos.le), ← mul_assoc,
          mul_inv, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
        exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hφ_int.integrableOn
          (ae_of_all _ hφ_nn) (Eventually.of_forall (Set.inter_subset_inter_right Ω
            (sdiff_parallelSet_subset_scaled_sdiff_closure (U i) (hε_pos k) hr)))) hk_inv
      · simp only [term, hnhds, ↓reduceIte, collarScaledMeasure_def, integral_smul_measure,
          smul_eq_mul, ENNReal.toReal_ofReal hk_inv]
        have hfr0 : μ (Ω ∩ frontier (parallelSet (U i) (ε k))) = 0 :=
          (hU_reg i hi).resolve_right hnhds k
        let C₁ : Set (Euc (Fin n)) := Ω ∩ (U i \ closure (parallelSet (U i) (ε k)))
        let C₂ : Set (Euc (Fin n)) := Ω ∩ frontier (parallelSet (U i) (ε k))
        have hC₁_meas : MeasurableSet C₁ :=
          hΩ.measurableSet.inter ((hU i hi).sdiff isClosed_closure).measurableSet
        have hC₂_meas : MeasurableSet C₂ := hΩ.measurableSet.inter isClosed_frontier.measurableSet
        have hsub_part : Ω ∩ (U i \ parallelSet (U i) (ε k)) ⊆ C₁ ∪ (C₂ \ C₁) := by
          rw [Set.union_sdiff_self]
          rintro x ⟨hxΩ, hxU⟩
          exact (sdiff_parallelSet_subset_closure_union_frontier (U i) (ε k) hxU).imp
            (fun h ↦ ⟨hxΩ, h⟩) (fun h ↦ ⟨hxΩ, h⟩)
        have hint_le :
            ∫ x in Ω ∩ (U i \ parallelSet (U i) (ε k)), φ x ∂μ ≤ ∫ x in C₁, φ x ∂μ := by
          calc
            ∫ x in Ω ∩ (U i \ parallelSet (U i) (ε k)), φ x ∂μ
              ≤ ∫ x in C₁ ∪ (C₂ \ C₁), φ x ∂μ :=
                setIntegral_mono_set hφ_int.integrableOn (ae_of_all _ hφ_nn)
                  (Eventually.of_forall hsub_part)
            _ = ∫ x in C₁, φ x ∂μ + ∫ x in C₂ \ C₁, φ x ∂μ :=
                setIntegral_union disjoint_sdiff_self_right (hC₂_meas.diff hC₁_meas)
                  hφ_int.integrableOn hφ_int.integrableOn
            _ = ∫ x in C₁, φ x ∂μ := by
                rw [setIntegral_measure_zero _ (measure_mono_null Set.sdiff_subset hfr0), add_zero]
        have hnn_C₁ : 0 ≤ (ε k)⁻¹ * ∫ x in C₁, φ x ∂μ :=
          mul_nonneg hk_inv (integral_nonneg hφ_nn)
        calc
          (ε k)⁻¹ * ∫ x in Ω ∩ (U i \ parallelSet (U i) (ε k)), φ x ∂μ
            ≤ 1 * ((ε k)⁻¹ * ∫ x in C₁, φ x ∂μ) := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_left hint_le hk_inv
          _ ≤ r * ((ε k)⁻¹ * ∫ x in C₁, φ x ∂μ) :=
              mul_le_mul_of_nonneg_right hr.le hnn_C₁
    have hterm_lim : ∀ i ∈ s, Tendsto (term i) atTop (𝓝 (r * ∫ x, φ x ∂(ν i))) := fun i hi ↦ by
      by_cases hnhds : TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (U i)) (ν i)
      · simp only [term, hnhds, ↓reduceIte]
        have hrε : Tendsto (fun k ↦ r * ε k) atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa using hε_lim.const_mul r)
            (Eventually.of_forall fun k ↦ mul_pos hr_pos (hε_pos k))
        exact ((hnhds.comp_tendsto hrε).tendsto_integral hφ hc hs).const_mul r
      · simp only [term, hnhds, ↓reduceIte]
        exact ((hU_seq i hi).tendsto_integral hφ hc hs).const_mul r
    have hsum_lim : Tendsto (fun k ↦ ∑ i ∈ s, term i k) atTop
        (𝓝 (r * ∑ i ∈ s, ∫ x, φ x ∂(ν i))) := by
      rw [Finset.mul_sum]
      have hind (t : Finset ι) (ht : ∀ i ∈ t, Tendsto (term i) atTop (𝓝 (r * ∫ x, φ x ∂(ν i)))) :
          Tendsto (fun k ↦ ∑ i ∈ t, term i k) atTop (𝓝 (∑ i ∈ t, r * ∫ x, φ x ∂(ν i))) := by
        induction t using Finset.induction with
        | empty => simp
        | insert a u hau ih =>
          simp_rw [Finset.sum_insert hau]
          exact (ht a (Finset.mem_insert_self a u)).add
            (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
      exact hind s hterm_lim
    exact le_of_tendsto_of_tendsto (hW_lim.tendsto_integral hφ hc hs) hsum_lim
      (Eventually.of_forall hstep)
  rw [integral_finset_sum_measure_eq s ν hfin_i hφ hc]
  have htend_one : Tendsto (fun m : ℕ ↦ (1 + 1 / ((m : ℝ) + 1)) * ∑ i ∈ s, ∫ x, φ x ∂(ν i))
      atTop (𝓝 (∑ i ∈ s, ∫ x, φ x ∂(ν i))) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const _
  exact ge_of_tendsto htend_one (Eventually.of_forall fun m ↦
    hscale_le (1 + 1 / ((m : ℝ) + 1))
      (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]))

private lemma measure_eq_inter_of_concentrated {ν : Measure (Euc (Fin n))}
    {F : Set (Euc (Fin n))} (hν : IsMeasureConcentratedOn ν F) (S : Set (Euc (Fin n))) :
    ν S = ν (S ∩ F) := by
  refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
  calc
    ν S ≤ ν (S ∩ F) + ν Fᶜ := by
      refine (measure_mono ?_).trans (measure_union_le _ _)
      intro x hx; by_cases hxF : x ∈ F
      · exact Or.inl ⟨hx, hxF⟩
      · exact Or.inr hxF
    _ = ν (S ∩ F) := by rw [isMeasureConcentratedOn_iff.mp hν, add_zero]

/-- **Finite intersection upper bound for collar weak-* limit measures**: along a common sequence
`ε_k → 0^+`, if for each `i ∈ s` either `μ (Ω ∩ frontier (parallelSet (U i) (ε_k))) = 0` for all
`k` or the collar limit of `U i` exists along `𝓝[>] 0`, then `νU S` is bounded by the sum over
`i ∈ s` of `ν i (S ∩ frontier (U i) ∩ ⋂ j ∈ s.erase i, closure (U j))`. -/
theorem collarWeakStarLimit_biInter_le_sum {ι : Type*} [DecidableEq ι] {Ω : Set (Euc (Fin n))}
    (hΩ : IsOpen Ω) {μ νU : Measure (Euc (Fin n))} [IsLocallyFiniteMeasure μ]
    {s : Finset ι} (hs : s.Nonempty) {U : ι → Set (Euc (Fin n))}
    (hU : ∀ i ∈ s, IsOpen (U i)) (ν : ι → Measure (Euc (Fin n)))
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hU_lim : TendstoWeakStarOn Ω atTop
      (fun k ↦ collarScaledMeasure Ω μ (⋂ i ∈ s, U i) (ε k)) νU)
    (hUi_seq : ∀ i ∈ s,
      TendstoWeakStarOn Ω atTop (fun k ↦ collarScaledMeasure Ω μ (U i) (ε k)) (ν i))
    (hUi_reg : ∀ i ∈ s, (∀ k, μ (Ω ∩ frontier (parallelSet (U i) (ε k))) = 0) ∨
      TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (U i)) (ν i))
    (S : Set (Euc (Fin n))) :
    νU S ≤ ∑ i ∈ s, ν i (S ∩ frontier (U i) ∩ ⋂ j ∈ s.erase i, closure (U j)) := by
  let W : Set (Euc (Fin n)) := ⋂ i ∈ s, U i
  have hW_open : IsOpen W := isOpen_biInter_finset hU
  have hle_sum : νU ≤ ∑ i ∈ s, ν i :=
    collarWeakStarLimit_le_finset_sum_core hΩ s hU ν hε_pos hε_lim hU_lim hUi_seq hUi_reg
      fun k ↦ sdiff_parallelSet_biInter_subset hs hU (hε_pos k)
  have hνU_fr : IsMeasureConcentratedOn νU (frontier W) :=
    (IsCollarWeakStarLimit.isMeasureConcentratedOn_inter_frontier hΩ hW_open
      (isCollarWeakStarLimit_iff.mpr ⟨ε, hε_pos, hε_lim, hU_lim⟩)).mono Set.inter_subset_right
  rw [measure_eq_inter_of_concentrated hνU_fr S]
  refine (hle_sum (S ∩ frontier W)).trans ?_
  rw [measure_finset_sum_apply]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hνi_fr : IsMeasureConcentratedOn (ν i) (frontier (U i)) :=
    (IsCollarWeakStarLimit.isMeasureConcentratedOn_inter_frontier hΩ (hU i hi)
      (isCollarWeakStarLimit_iff.mpr ⟨ε, hε_pos, hε_lim, hUi_seq i hi⟩)).mono Set.inter_subset_right
  have hfr_sub : frontier W ⊆ ⋂ j ∈ s.erase i, closure (U j) :=
    frontier_subset_closure.trans (Set.subset_iInter₂ fun j hj ↦
      closure_mono (Set.iInter₂_subset j (Finset.mem_of_mem_erase hj)))
  rw [measure_eq_inter_of_concentrated hνi_fr (S ∩ frontier W)]
  exact measure_mono fun x ⟨⟨hxS, hxW⟩, hxi⟩ ↦ ⟨⟨hxS, hxi⟩, hfr_sub hxW⟩

/-- **Finite union upper bound for collar weak-* limit measures**: along a common sequence
`ε_k → 0^+`, if for each `i ∈ s` either `μ (Ω ∩ frontier (parallelSet (U i) (ε_k))) = 0` for all
`k` or the collar limit of `U i` exists along `𝓝[>] 0`, then `νV S` is bounded by the sum over
`i ∈ s` of `ν i (S ∩ (frontier (U i) \ ⋃ j ∈ s.erase i, U j))`. -/
theorem collarWeakStarLimit_biUnion_le_sum {ι : Type*} [DecidableEq ι] {Ω : Set (Euc (Fin n))}
    (hΩ : IsOpen Ω) {μ νV : Measure (Euc (Fin n))} [IsLocallyFiniteMeasure μ]
    (s : Finset ι) {U : ι → Set (Euc (Fin n))}
    (hU : ∀ i ∈ s, IsOpen (U i)) (ν : ι → Measure (Euc (Fin n)))
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hV_lim : TendstoWeakStarOn Ω atTop
      (fun k ↦ collarScaledMeasure Ω μ (⋃ i ∈ s, U i) (ε k)) νV)
    (hUi_seq : ∀ i ∈ s,
      TendstoWeakStarOn Ω atTop (fun k ↦ collarScaledMeasure Ω μ (U i) (ε k)) (ν i))
    (hUi_reg : ∀ i ∈ s, (∀ k, μ (Ω ∩ frontier (parallelSet (U i) (ε k))) = 0) ∨
      TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (U i)) (ν i))
    (S : Set (Euc (Fin n))) :
    νV S ≤ ∑ i ∈ s, ν i (S ∩ (frontier (U i) \ ⋃ j ∈ s.erase i, U j)) := by
  let V : Set (Euc (Fin n)) := ⋃ i ∈ s, U i
  have hV_open : IsOpen V := isOpen_biUnion hU
  have hle_sum : νV ≤ ∑ i ∈ s, ν i :=
    collarWeakStarLimit_le_finset_sum_core hΩ s hU ν hε_pos hε_lim hV_lim hUi_seq hUi_reg
      fun k ↦ sdiff_parallelSet_biUnion_subset s hU (hε_pos k)
  have hνV_fr : IsMeasureConcentratedOn νV (frontier V) :=
    (IsCollarWeakStarLimit.isMeasureConcentratedOn_inter_frontier hΩ hV_open
      (isCollarWeakStarLimit_iff.mpr ⟨ε, hε_pos, hε_lim, hV_lim⟩)).mono Set.inter_subset_right
  rw [measure_eq_inter_of_concentrated hνV_fr S]
  refine (hle_sum (S ∩ frontier V)).trans ?_
  rw [measure_finset_sum_apply]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hνi_fr : IsMeasureConcentratedOn (ν i) (frontier (U i)) :=
    (IsCollarWeakStarLimit.isMeasureConcentratedOn_inter_frontier hΩ (hU i hi)
      (isCollarWeakStarLimit_iff.mpr ⟨ε, hε_pos, hε_lim, hUi_seq i hi⟩)).mono Set.inter_subset_right
  have hfr_not_union : ∀ x ∈ frontier V, x ∉ ⋃ j ∈ s.erase i, U j := by
    rw [hV_open.frontier_eq]
    exact fun x hx hmem ↦ hx.2 (Set.iUnion₂_mono'
      (fun j hj ↦ ⟨j, Finset.mem_of_mem_erase hj, subset_rfl⟩) hmem)
  rw [measure_eq_inter_of_concentrated hνi_fr (S ∩ frontier V)]
  exact measure_mono fun x ⟨⟨hxS, hxV⟩, hxi⟩ ↦ ⟨hxS, hxi, hfr_not_union x hxV⟩

/-- **Finite intersection upper bound under full `𝓝[>] 0` collar limits**: when each `U i`
(`i : Fin (N + 1)`) admits a continuous `ε → 0^+` collar weak-* limit `ν i`, any sequential collar
weak-* limit `νU` of `⋂ i, U i` satisfies the intersection boundary upper bound. -/
theorem collarWeakStarLimit_iInter_le_sum_of_nhdsWithin {N : ℕ} {Ω : Set (Euc (Fin n))}
    (hΩ : IsOpen Ω) {μ νU : Measure (Euc (Fin n))} [IsLocallyFiniteMeasure μ]
    {U : Fin (N + 1) → Set (Euc (Fin n))} (hU : ∀ i, IsOpen (U i))
    {ν : Fin (N + 1) → Measure (Euc (Fin n))}
    (hνU : IsCollarWeakStarLimit Ω μ (⋂ i, U i) νU)
    (hν : ∀ i, TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (U i)) (ν i))
    (S : Set (Euc (Fin n))) :
    νU S ≤ ∑ i : Fin (N + 1),
      ν i (S ∩ frontier (U i) ∩ ⋂ (j : Fin (N + 1)) (_ : j ≠ i), closure (U j)) := by
  obtain ⟨ε, hε_pos, hε_lim, hweak⟩ := isCollarWeakStarLimit_iff.mp hνU
  have heps_nhds : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim
      (Eventually.of_forall hε_pos)
  have hinter : (⋂ i ∈ (Finset.univ : Finset (Fin (N + 1))), U i) = ⋂ i, U i := by simp
  have hle := collarWeakStarLimit_biInter_le_sum hΩ (s := (Finset.univ : Finset (Fin (N + 1))))
    Finset.univ_nonempty (fun i _ ↦ hU i) ν hε_pos hε_lim (hinter ▸ hweak)
    (fun i _ ↦ (hν i).comp_tendsto heps_nhds) (fun i _ ↦ Or.inr (hν i)) S
  refine hle.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  congr 2; ext x; simp [and_comm]

/-- **Finite union upper bound under full `𝓝[>] 0` collar limits**: when each `U i` (`i : Fin N`)
admits a continuous `ε → 0^+` collar weak-* limit `ν i`, any sequential collar weak-* limit `νV` of
`⋃ i, U i` satisfies the union boundary upper bound. -/
theorem collarWeakStarLimit_iUnion_le_sum_of_nhdsWithin {N : ℕ} {Ω : Set (Euc (Fin n))}
    (hΩ : IsOpen Ω) {μ νV : Measure (Euc (Fin n))} [IsLocallyFiniteMeasure μ]
    {U : Fin N → Set (Euc (Fin n))} (hU : ∀ i, IsOpen (U i))
    {ν : Fin N → Measure (Euc (Fin n))}
    (hνV : IsCollarWeakStarLimit Ω μ (⋃ i, U i) νV)
    (hν : ∀ i, TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (U i)) (ν i))
    (S : Set (Euc (Fin n))) :
    νV S ≤ ∑ i : Fin N, ν i (S ∩ (frontier (U i) \ ⋃ (j : Fin N) (_ : j ≠ i), U j)) := by
  obtain ⟨ε, hε_pos, hε_lim, hweak⟩ := isCollarWeakStarLimit_iff.mp hνV
  have heps_nhds : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim
      (Eventually.of_forall hε_pos)
  have hunion : (⋃ i ∈ (Finset.univ : Finset (Fin N)), U i) = ⋃ i, U i := by simp
  have hle := collarWeakStarLimit_biUnion_le_sum hΩ (Finset.univ : Finset (Fin N))
    (fun i _ ↦ hU i) ν hε_pos hε_lim (hunion ▸ hweak)
    (fun i _ ↦ (hν i).comp_tendsto heps_nhds) (fun i _ ↦ Or.inr (hν i)) S
  refine hle.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  congr 3; ext x; simp [and_comm]

/-! ### 2. Sequential boundary-atom counterexample in dimension one -/

private noncomputable def ceCenter (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 1)

private noncomputable def ceEps (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ ((k + 3) ^ 2)

private noncomputable def cePoint (k : ℕ) : Euc (Fin 1) := EuclideanSpace.single 0 (ceCenter k)

private def ceSet₁ : Set (Euc (Fin 1)) :=
  ⋃ k, {x | x 0 ∈ Set.Ioo (ceCenter k - ceEps k) (ceCenter k + 3 * ceEps k)}

private def ceSet₂ : Set (Euc (Fin 1)) :=
  ⋃ k, {x | x 0 ∈ Set.Ioo (ceCenter k - 3 * ceEps k) (ceCenter k + ceEps k)}

private noncomputable def ceMeasure : Measure (Euc (Fin 1)) :=
  Measure.sum fun k : ℕ ↦ ENNReal.ofReal (ceEps k) • Measure.dirac (cePoint k)

private lemma ceEps_pos (k : ℕ) : 0 < ceEps k := by
  rw [ceEps]; positivity

private lemma ceCenter_pos (k : ℕ) : 0 < ceCenter k := by
  rw [ceCenter]; positivity

private lemma ceEps_le_pow (k : ℕ) : ceEps k ≤ (1 / 2 : ℝ) ^ (k + 8) :=
  pow_right_anti₀ (by norm_num) (by norm_num) (by nlinarith : k + 8 ≤ (k + 3) ^ 2)

private lemma ceEps_strictAnti : StrictAnti ceEps := fun _ _ hjk ↦
  pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by nlinarith)

private lemma ceEps_tendsto_zero : Tendsto ceEps atTop (𝓝 0) :=
  squeeze_zero (fun k ↦ (ceEps_pos k).le)
    (fun k ↦ (ceEps_le_pow k).trans
      (pow_right_anti₀ (by norm_num) (by norm_num) (by omega : k ≤ k + 8)))
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

private lemma ceEps_summable : Summable ceEps :=
  Summable.of_nonneg_of_le (fun k ↦ (ceEps_pos k).le)
    (fun k ↦ (ceEps_le_pow k).trans
      (pow_right_anti₀ (by norm_num) (by norm_num) (by omega : k ≤ k + 8)))
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

private lemma ceWide_bounds (k : ℕ) :
    0 < ceCenter k - 3 * ceEps k ∧ ceCenter k + 3 * ceEps k < 1 := by
  have hek := ceEps_le_pow k
  have hpow8 : (1 / 2 : ℝ) ^ (k + 8) = (1 / 128 : ℝ) * ceCenter k := by
    have : k + 8 = (k + 1) + 7 := by omega
    rw [this, pow_add]; norm_num [ceCenter]; ring
  have hck_le : ceCenter k ≤ 1 / 2 := by
    rw [ceCenter]
    simpa using pow_right_anti₀ (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      (Nat.le_add_left 1 k)
  exact ⟨by linarith [ceCenter_pos k], by linarith [ceCenter_pos k]⟩

private lemma ceWide_disjoint :
    Pairwise (Disjoint on fun k : ℕ ↦ Set.Ioo (ceCenter k - 3 * ceEps k)
      (ceCenter k + 3 * ceEps k)) := by
  have hsep : ∀ {j k : ℕ}, j < k → ceCenter k + 3 * ceEps k < ceCenter j - 3 * ceEps j :=
    fun {j k} hjk ↦ by
      have hpow_anti : Antitone (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) :=
        pow_right_anti₀ (by norm_num) (by norm_num)
      have hck : ceCenter k ≤ (1 / 2 : ℝ) ^ (j + 2) := hpow_anti (by omega)
      have hej : ceEps j ≤ (1 / 2 : ℝ) ^ (j + 8) := ceEps_le_pow j
      have hek : ceEps k ≤ (1 / 2 : ℝ) ^ (j + 8) := (ceEps_strictAnti hjk).le.trans hej
      have hpow2 : (1 / 2 : ℝ) ^ (j + 2) = (1 / 2 : ℝ) * ceCenter j := by
        simp [ceCenter, pow_succ]; ring
      have hpow8 : (1 / 2 : ℝ) ^ (j + 8) = (1 / 128 : ℝ) * ceCenter j := by
        have : j + 8 = (j + 1) + 7 := by omega
        rw [this, pow_add]; norm_num [ceCenter]; ring
      linarith [ceCenter_pos j]
  intro j k hjk
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by linarith [hx₁.1, hx₂.2, hsep hlt]
  · exact (hjk rfl).elim
  · exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by linarith [hx₁.2, hx₂.1, hsep hgt]

private lemma ceSet_inter_eq :
    ceSet₁ ∩ ceSet₂ =
      ⋃ k, {x : Euc (Fin 1) | x 0 ∈ Set.Ioo (ceCenter k - ceEps k) (ceCenter k + ceEps k)} := by
  ext x; simp only [ceSet₁, ceSet₂, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
    Set.mem_Ioo]
  refine ⟨fun ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ ↦ ?_, fun ⟨k, hk₁, hk₂⟩ ↦
    ⟨⟨k, hk₁, by linarith [ceEps_pos k]⟩, ⟨k, by linarith [ceEps_pos k], hk₂⟩⟩⟩
  have hjk : j = k := by_contra fun hne ↦ Set.disjoint_left.mp (ceWide_disjoint hne)
    ⟨by linarith [ceEps_pos j], hj.2⟩ ⟨hk.1, by linarith [ceEps_pos k]⟩
  subst hjk; exact ⟨j, hj.1, hk.2⟩

private lemma euc1_dist_eq (x y : Euc (Fin 1)) : dist x y = |x 0 - y 0| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq, Real.sqrt_sq_eq_abs, abs_abs]

private lemma ball_subset_imp_mem_parallelSet {W : Set (Euc (Fin 1))} (hW : IsOpen W)
    {y : Euc (Fin 1)} {R r : ℝ} (hr : 0 < r) (hrR : r < R) (hball : Metric.ball y R ⊆ W) :
    y ∈ parallelSet W r := by
  rw [parallelSet_of_pos W hr]
  have hyW : y ∈ W := hball (Metric.mem_ball_self (hr.trans hrR))
  refine ⟨hyW, ?_⟩
  rw [infEDist_frontier_eq_infEDist_compl hW hyW]
  refine ((ENNReal.ofReal_lt_ofReal_iff (hr.trans hrR)).mpr hrR).trans_le ?_
  refine le_iInf₂ fun z hz ↦ ?_
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  by_contra hlt
  exact hz (hball (Metric.mem_ball.mpr (by rw [dist_comm]; exact not_le.mp hlt)))

private lemma cePoint_mem_closure_parallelSet₁ {m k : ℕ} (hmk : m ≤ k) :
    cePoint m ∈ closure (parallelSet ceSet₁ (ceEps k)) := by
  have hopen : IsOpen ceSet₁ :=
    isOpen_iUnion fun j ↦ isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous
  rw [Metric.mem_closure_iff]
  intro δ hδ
  let t : ℝ := min (ceEps m / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (half_pos (ceEps_pos m)) (half_pos hδ)
  let y : Euc (Fin 1) := EuclideanSpace.single 0 (ceCenter m + t)
  refine ⟨y, ball_subset_imp_mem_parallelSet hopen (ceEps_pos k)
    (lt_of_le_of_lt (ceEps_strictAnti.antitone hmk) (lt_add_of_pos_right (ceEps m) ht_pos))
    fun z hz ↦ ?_, ?_⟩
  · rw [Metric.mem_ball, euc1_dist_eq] at hz
    have hy0 : y 0 = ceCenter m + t := by simp [y]
    rw [hy0] at hz
    exact Set.mem_iUnion.mpr ⟨m, by
      simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
      have ht_le : t ≤ ceEps m / 2 := min_le_left _ _
      exact ⟨by linarith [(abs_lt.mp hz).1], by linarith [(abs_lt.mp hz).2]⟩⟩
  · rw [euc1_dist_eq]
    have hp0 : (cePoint m) 0 = ceCenter m := by simp [cePoint]
    have hy0 : y 0 = ceCenter m + t := by simp [y]
    rw [hp0, hy0, show ceCenter m - (ceCenter m + t) = -t by ring, abs_neg, abs_of_pos ht_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)

private lemma cePoint_mem_closure_parallelSet₂ {m k : ℕ} (hmk : m ≤ k) :
    cePoint m ∈ closure (parallelSet ceSet₂ (ceEps k)) := by
  have hopen : IsOpen ceSet₂ :=
    isOpen_iUnion fun j ↦ isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous
  rw [Metric.mem_closure_iff]
  intro δ hδ
  let t : ℝ := min (ceEps m / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (half_pos (ceEps_pos m)) (half_pos hδ)
  let y : Euc (Fin 1) := EuclideanSpace.single 0 (ceCenter m - t)
  refine ⟨y, ball_subset_imp_mem_parallelSet hopen (ceEps_pos k)
    (lt_of_le_of_lt (ceEps_strictAnti.antitone hmk) (lt_add_of_pos_right (ceEps m) ht_pos))
    fun z hz ↦ ?_, ?_⟩
  · rw [Metric.mem_ball, euc1_dist_eq] at hz
    have hy0 : y 0 = ceCenter m - t := by simp [y]
    rw [hy0] at hz
    exact Set.mem_iUnion.mpr ⟨m, by
      simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
      have ht_le : t ≤ ceEps m / 2 := min_le_left _ _
      exact ⟨by linarith [(abs_lt.mp hz).1], by linarith [(abs_lt.mp hz).2]⟩⟩
  · rw [euc1_dist_eq]
    have hp0 : (cePoint m) 0 = ceCenter m := by simp [cePoint]
    have hy0 : y 0 = ceCenter m - t := by simp [y]
    rw [hp0, hy0, show ceCenter m - (ceCenter m - t) = t by ring, abs_of_pos ht_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)

private lemma cePoint_notMem_closure_parallelSet_inter (k : ℕ) :
    cePoint k ∉ closure (parallelSet (ceSet₁ ∩ ceSet₂) (ceEps k)) := by
  have hopen : IsOpen (ceSet₁ ∩ ceSet₂) :=
    (isOpen_iUnion fun _ ↦ isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
      (isOpen_iUnion fun _ ↦ isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous)
  intro hcl
  obtain ⟨z, hz_par, hz_dist⟩ := Metric.mem_closure_iff.mp hcl (ceEps k) (ceEps_pos k)
  rw [parallelSet_of_pos _ (ceEps_pos k)] at hz_par
  obtain ⟨hz_mem, hz_gt⟩ := hz_par
  rw [infEDist_frontier_eq_infEDist_compl hopen hz_mem] at hz_gt
  have hp0 : (cePoint k) 0 = ceCenter k := by simp [cePoint]
  rw [euc1_dist_eq, hp0] at hz_dist
  let q : Euc (Fin 1) :=
    if ceCenter k ≤ z 0 then EuclideanSpace.single 0 (ceCenter k + ceEps k)
    else EuclideanSpace.single 0 (ceCenter k - ceEps k)
  have hq_not : q ∉ ceSet₁ ∩ ceSet₂ := by
    rw [ceSet_inter_eq, Set.mem_iUnion]; push Not; intro j hj
    have hq_wide : q 0 ∈ Set.Ioo (ceCenter k - 3 * ceEps k) (ceCenter k + 3 * ceEps k) := by
      by_cases hcz : ceCenter k ≤ z 0 <;> simp [q, hcz] <;> constructor <;> linarith [ceEps_pos k]
    have hj_wide : q 0 ∈ Set.Ioo (ceCenter j - 3 * ceEps j) (ceCenter j + 3 * ceEps j) :=
      ⟨by linarith [hj.1, ceEps_pos j], by linarith [hj.2, ceEps_pos j]⟩
    have hjk : j = k := by_contra fun hne ↦
      Set.disjoint_left.mp (ceWide_disjoint hne) hj_wide hq_wide
    subst hjk
    by_cases hcz : ceCenter j ≤ z 0 <;> simp [q, hcz] at hj
  have hle_q : Metric.infEDist z (ceSet₁ ∩ ceSet₂)ᶜ ≤ ENNReal.ofReal (ceEps k) := by
    refine (Metric.infEDist_le_edist_of_mem hq_not).trans ?_
    rw [edist_dist, euc1_dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hcz : ceCenter k ≤ z 0
    · have hq0 : q 0 = ceCenter k + ceEps k := by simp [q, hcz]
      rw [hq0, abs_of_nonpos (by linarith [(abs_lt.mp hz_dist).1])]; linarith
    · have hq0 : q 0 = ceCenter k - ceEps k := by simp [q, hcz]
      rw [hq0, abs_of_nonneg (by linarith [(abs_lt.mp hz_dist).2])]; linarith
  exact hz_gt.not_ge hle_q

private lemma ceTail_tendsto_zero :
    Tendsto (fun k : ℕ ↦ (ceEps k)⁻¹ * ∑' m : ℕ, ceEps (k + 1 + m)) atTop (𝓝 0) := by
  have hpow_anti : Antitone (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) :=
    pow_right_anti₀ (by norm_num) (by norm_num)
  refine squeeze_zero (fun k ↦ mul_nonneg (inv_nonneg.mpr (ceEps_pos k).le)
    (tsum_nonneg fun _ ↦ (ceEps_pos _).le)) (fun k ↦ ?_)
    (by
      rw [← zero_mul (2 : ℝ)]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).mul_const (2 : ℝ))
  have hterm_le : ∀ m : ℕ, ceEps (k + 1 + m) ≤ ceEps (k + 1) * (1 / 2 : ℝ) ^ m := fun m ↦ by
    simp only [ceEps, ← pow_add]
    refine hpow_anti ?_
    have hexp : (k + 1 + m + 3) ^ 2 = (k + 1 + 3) ^ 2 + m + (2 * k + 7) * m + m * m := by ring
    omega
  have htsum_le : ∑' m : ℕ, ceEps (k + 1 + m) ≤ 2 * ceEps (k + 1) := by
    calc
      ∑' m : ℕ, ceEps (k + 1 + m)
        ≤ ∑' m : ℕ, ceEps (k + 1) * (1 / 2 : ℝ) ^ m :=
          Summable.tsum_le_tsum hterm_le (ceEps_summable.comp_injective fun _ _ h ↦ by omega)
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
      _ = ceEps (k + 1) * (1 - 1 / 2 : ℝ)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = 2 * ceEps (k + 1) := by ring
  have hratio : (ceEps k)⁻¹ * ceEps (k + 1) ≤ (1 / 2 : ℝ) ^ k := by
    have heq_pow : ceEps (k + 1) = ceEps k * (1 / 2 : ℝ) ^ (2 * k + 7) := by
      simp only [ceEps, ← pow_add]; congr 1; ring
    rw [heq_pow, ← mul_assoc, inv_mul_cancel₀ (ceEps_pos k).ne', one_mul]
    exact hpow_anti (by omega)
  calc
    (ceEps k)⁻¹ * ∑' m : ℕ, ceEps (k + 1 + m)
      ≤ (ceEps k)⁻¹ * (2 * ceEps (k + 1)) :=
        mul_le_mul_of_nonneg_left htsum_le (inv_nonneg.mpr (ceEps_pos k).le)
    _ = 2 * ((ceEps k)⁻¹ * ceEps (k + 1)) := by ring
    _ ≤ (1 / 2 : ℝ) ^ k * 2 := by linarith

private lemma tendstoWeakStarOn_zero_of_mass_tendsto_zero {Ω : Set (Euc (Fin 1))}
    {μs : ℕ → Measure (Euc (Fin 1))}
    (hmass : Tendsto (fun k ↦ (μs k Set.univ).toReal) atTop (𝓝 0))
    (hfin_k : ∀ k, IsFiniteMeasure (μs k)) :
    TendstoWeakStarOn Ω atTop μs 0 := by
  refine tendstoWeakStarOn_iff.mpr
    ⟨isMeasureConcentratedOn_iff.mpr (by simp), inferInstance, fun φ hφ hc _ ↦ ?_⟩
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hc
  have hC_nn : 0 ≤ C := (norm_nonneg (φ 0)).trans (hC 0)
  rw [integral_zero_measure, Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [(Metric.tendsto_nhds.mp hmass) (δ / (C + 1)) (by positivity)] with k hk
  let _ := hfin_k k
  rw [Real.dist_eq, sub_zero] at hk ⊢
  calc
    |∫ x, φ x ∂(μs k)| ≤ ∫ x, ‖φ x‖ ∂(μs k) := norm_integral_le_integral_norm φ
    _ ≤ ∫ _, C ∂(μs k) :=
        integral_mono (hφ.integrable_of_hasCompactSupport hc).norm (integrable_const C) hC
    _ = C * (μs k Set.univ).toReal := by simp [Measure.real, mul_comm]
    _ ≤ (C + 1) * |(μs k Set.univ).toReal| := by
        nlinarith [ENNReal.toReal_nonneg (a := μs k Set.univ),
          le_abs_self (μs k Set.univ).toReal]
    _ < δ := by
        have := mul_lt_mul_of_pos_left hk (by positivity : 0 < C + 1)
        rwa [mul_div_cancel₀ _ (by positivity)] at this

private lemma collarLimInf_lt_top_of_eventually_le {Ω W : Set (Euc (Fin 1))}
    {μ : Measure (Euc (Fin 1))} (hW : IsOpen W) (hWΩ : W ⊆ Ω)
    {M : ℝ≥0∞} (hM : M < ⊤)
    (hev : ∀ᶠ k in atTop, collarScaledMeasure Ω μ W (ceEps k) Set.univ ≤ M) :
    collarLimInf μ W < ⊤ := by
  rw [← collarLimInf_restrict_eq_self μ hWΩ, collarLimInf_eq_liminf_sdiff_closure_parallelSet]
  have heps_nhds : Tendsto ceEps atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ceEps_tendsto_zero
      (Eventually.of_forall ceEps_pos)
  refine (Filter.liminf_le_of_frequently_le' ?_).trans_lt hM
  rw [Filter.frequently_iff]
  intro V hV
  obtain ⟨k, hkV, hkM⟩ := ((heps_nhds.eventually hV).and hev).exists
  exact ⟨ceEps k, hkV, (collarScaledMeasure_univ Ω μ hW (ceEps k)).symm.trans_le hkM⟩

/-- **Counterexample to the sequential collar intersection bound in the presence of parallel-set
boundary atoms**: on `Ω = B_2(0) ⊆ ℝ^1`, there exist a finite nonnegative Borel measure `μ`
concentrated on `Ω`, open sets `U₁, U₂ ∈ adaptedOpenClass Ω μ` with
`U₁ ∩ U₂ ∈ adaptedOpenClass Ω μ`, and a sequence `ε_k → 0^+` along which
`collarScaledMeasure Ω μ U₁ (ε_k) → 0`, `collarScaledMeasure Ω μ U₂ (ε_k) → 0`, and
`collarScaledMeasure Ω μ (U₁ ∩ U₂) (ε_k) → Measure.dirac 0` weakly-* on `Ω`, so
`ν₁ (S ∩ frontier U₁ ∩ closure U₂) + ν₂ (S ∩ frontier U₂ ∩ closure U₁) < ν₁₂ S` for `S = {0}`. -/
theorem exists_collarWeakStarLimit_inter_gt_sum :
    ∃ (Ω U₁ U₂ : Set (Euc (Fin 1))) (μ ν₁ ν₂ ν₁₂ : Measure (Euc (Fin 1)))
      (ε : ℕ → ℝ) (S : Set (Euc (Fin 1))),
      IsOpen Ω ∧ IsFiniteMeasure μ ∧ IsMeasureConcentratedOn μ Ω ∧
      U₁ ∈ adaptedOpenClass Ω μ ∧ U₂ ∈ adaptedOpenClass Ω μ ∧
      (U₁ ∩ U₂) ∈ adaptedOpenClass Ω μ ∧
      (∀ k, 0 < ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
      TendstoWeakStarOn Ω atTop (fun k ↦ collarScaledMeasure Ω μ U₁ (ε k)) ν₁ ∧
      TendstoWeakStarOn Ω atTop (fun k ↦ collarScaledMeasure Ω μ U₂ (ε k)) ν₂ ∧
      TendstoWeakStarOn Ω atTop (fun k ↦ collarScaledMeasure Ω μ (U₁ ∩ U₂) (ε k)) ν₁₂ ∧
      MeasurableSet S ∧ S ⊆ frontier (U₁ ∩ U₂) ∧
      ν₁ (S ∩ frontier U₁ ∩ closure U₂) + ν₂ (S ∩ frontier U₂ ∩ closure U₁) < ν₁₂ S := by
  let Ω : Set (Euc (Fin 1)) := Metric.ball 0 2
  have hp_val : ∀ k, (cePoint k) 0 = ceCenter k := fun k ↦ by simp [cePoint]
  have hU₁_open : IsOpen ceSet₁ :=
    isOpen_iUnion fun _ ↦ isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous
  have hU₂_open : IsOpen ceSet₂ :=
    isOpen_iUnion fun _ ↦ isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous
  have hcc_of_Ioo : ∀ W : Set (Euc (Fin 1)),
      (∀ x ∈ W, x 0 ∈ Set.Ioo (0 : ℝ) 1) → IsCompactlyContained W Ω := fun W hW ↦ by
    have hsub : W ⊆ Metric.closedBall 0 1 := fun x hx ↦ by
      rw [Metric.mem_closedBall, euc1_dist_eq, PiLp.zero_apply, sub_zero,
        abs_of_pos (hW x hx).1]
      exact (hW x hx).2.le
    exact isCompactlyContained_iff.mpr
      ⟨(isCompact_closedBall 0 1).of_isClosed_subset isClosed_closure
        (closure_minimal hsub isClosed_closedBall),
        (closure_minimal hsub isClosed_closedBall).trans
          (Metric.closedBall_subset_ball (by norm_num))⟩
  have hU₁_cc : IsCompactlyContained ceSet₁ Ω := hcc_of_Ioo ceSet₁ fun x hx ↦ by
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    exact ⟨by linarith [(ceWide_bounds k).1, hk.1, ceEps_pos k],
      by linarith [(ceWide_bounds k).2, hk.2]⟩
  have hU₂_cc : IsCompactlyContained ceSet₂ Ω := hcc_of_Ioo ceSet₂ fun x hx ↦ by
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    exact ⟨by linarith [(ceWide_bounds k).1, hk.1],
      by linarith [(ceWide_bounds k).2, hk.2, ceEps_pos k]⟩
  have hp_mem_Ω : ∀ k, cePoint k ∈ Ω := fun k ↦ by
    rw [Metric.mem_ball, euc1_dist_eq, hp_val, PiLp.zero_apply, sub_zero,
      abs_of_pos (ceCenter_pos k)]
    linarith [(ceWide_bounds k).2, ceEps_pos k]
  have hμ_univ : ceMeasure Set.univ < ⊤ := by
    rw [ceMeasure, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (ceEps_pos k).le) ceEps_summable]
    exact ENNReal.ofReal_lt_top
  have hμ_fin : IsFiniteMeasure ceMeasure := ⟨hμ_univ⟩
  have hμ_conc : IsMeasureConcentratedOn ceMeasure Ω := by
    rw [isMeasureConcentratedOn_iff, ceMeasure, Measure.sum_apply _ isOpen_ball.measurableSet.compl]
    refine tsum_eq_zero_iff.mpr fun k ↦ ?_
    have hnot : cePoint k ∉ Ωᶜ := fun hc ↦ hc (hp_mem_Ω k)
    rw [smul_apply, Measure.dirac_apply' _ isOpen_ball.measurableSet.compl,
      Set.indicator_of_notMem hnot, smul_zero]
  have hcol_fin : ∀ W k, IsFiniteMeasure (collarScaledMeasure Ω ceMeasure W (ceEps k)) :=
    fun W k ↦ ⟨by
      rw [collarScaledMeasure_def, smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((Measure.restrict_le_self _).trans_lt hμ_univ)⟩
  have htail_mass {W : Set (Euc (Fin 1))} (hW : IsOpen W)
      (hvanish : ∀ {m k : ℕ}, m ≤ k → cePoint m ∉ W \ closure (parallelSet W (ceEps k)))
      (k : ℕ) :
      collarScaledMeasure Ω ceMeasure W (ceEps k) Set.univ ≤
        ENNReal.ofReal ((ceEps k)⁻¹ * ∑' m : ℕ, ceEps (k + 1 + m)) := by
    have hmeas : MeasurableSet (Ω ∩ (W \ closure (parallelSet W (ceEps k)))) :=
      isOpen_ball.measurableSet.inter (hW.sdiff isClosed_closure).measurableSet
    rw [collarScaledMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ceMeasure, Measure.sum_apply _ hmeas]
    have hsplit : (∑' j : ℕ, (ENNReal.ofReal (ceEps j) • Measure.dirac (cePoint j))
        (Ω ∩ (W \ closure (parallelSet W (ceEps k))))) ≤
        ∑' m : ℕ, ENNReal.ofReal (ceEps (k + 1 + m)) := by
      rw [← CompleteLattice.summable.sum_add_tsum_nat_add' (k := k + 1)]
      have hzero_init : ∑ j ∈ Finset.range (k + 1),
          (ENNReal.ofReal (ceEps j) • Measure.dirac (cePoint j))
            (Ω ∩ (W \ closure (parallelSet W (ceEps k)))) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hnot : cePoint j ∉ Ω ∩ (W \ closure (parallelSet W (ceEps k))) :=
            fun hmem ↦ hvanish (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hmem.2
          simp [Measure.dirac_apply' _ hmeas, hnot]
      rw [hzero_init, zero_add]
      refine tsum_le_tsum fun m ↦ ?_
      simp only [Nat.add_comm m (k + 1), smul_apply, Measure.dirac_apply' _ hmeas, smul_eq_mul]
      exact mul_le_of_le_one_right zero_le (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _)
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr (ceEps_pos k).le),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (ceEps_pos _).le)
        (ceEps_summable.comp_injective fun _ _ h ↦ by omega)]
    exact mul_le_mul' le_rfl hsplit
  have htoReal_zero {W : Set (Euc (Fin 1))} (hW : IsOpen W)
      (hvanish : ∀ {m k : ℕ}, m ≤ k → cePoint m ∉ W \ closure (parallelSet W (ceEps k))) :
      Tendsto (fun k ↦ (collarScaledMeasure Ω ceMeasure W (ceEps k) Set.univ).toReal)
        atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (htail_mass hW hvanish k)).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (ceEps_pos k).le)
          (tsum_nonneg fun _ ↦ (ceEps_pos _).le)))) ceTail_tendsto_zero
  have hU₁_weak : TendstoWeakStarOn Ω atTop
      (fun k ↦ collarScaledMeasure Ω ceMeasure ceSet₁ (ceEps k)) 0 :=
    tendstoWeakStarOn_zero_of_mass_tendsto_zero
      (htoReal_zero hU₁_open fun hmk hmem ↦ hmem.2 (cePoint_mem_closure_parallelSet₁ hmk))
      (hcol_fin ceSet₁)
  have hU₂_weak : TendstoWeakStarOn Ω atTop
      (fun k ↦ collarScaledMeasure Ω ceMeasure ceSet₂ (ceEps k)) 0 :=
    tendstoWeakStarOn_zero_of_mass_tendsto_zero
      (htoReal_zero hU₂_open fun hmk hmem ↦ hmem.2 (cePoint_mem_closure_parallelSet₂ hmk))
      (hcol_fin ceSet₂)
  have hev_tail_le_one :
      ∀ᶠ k in atTop, (ceEps k)⁻¹ * ∑' m : ℕ, ceEps (k + 1 + m) ≤ 1 :=
    ((Metric.tendsto_nhds.mp ceTail_tendsto_zero) 1 zero_lt_one).mono fun _ hk ↦ by
      rw [Real.dist_eq, sub_zero] at hk; exact (le_abs_self _).trans hk.le
  have hU₁_adapt : ceSet₁ ∈ adaptedOpenClass Ω ceMeasure :=
    mem_adaptedOpenClass.mpr ⟨hU₁_open, hU₁_cc,
      collarLimInf_lt_top_of_eventually_le hU₁_open hU₁_cc.subset ENNReal.one_lt_top
        (hev_tail_le_one.mono fun k hk ↦ (htail_mass hU₁_open
          (fun hmk hmem ↦ hmem.2 (cePoint_mem_closure_parallelSet₁ hmk)) k).trans
            ((ENNReal.ofReal_le_ofReal hk).trans_eq ENNReal.ofReal_one))⟩
  have hU₂_adapt : ceSet₂ ∈ adaptedOpenClass Ω ceMeasure :=
    mem_adaptedOpenClass.mpr ⟨hU₂_open, hU₂_cc,
      collarLimInf_lt_top_of_eventually_le hU₂_open hU₂_cc.subset ENNReal.one_lt_top
        (hev_tail_le_one.mono fun k hk ↦ (htail_mass hU₂_open
          (fun hmk hmem ↦ hmem.2 (cePoint_mem_closure_parallelSet₂ hmk)) k).trans
            ((ENNReal.ofReal_le_ofReal hk).trans_eq ENNReal.ofReal_one))⟩
  let tailMeas : ℕ → Measure (Euc (Fin 1)) := fun k ↦
    ENNReal.ofReal (ceEps k)⁻¹ •
      (Measure.sum fun m : ℕ ↦
        ENNReal.ofReal (ceEps (k + 1 + m)) • Measure.dirac (cePoint (k + 1 + m))).restrict
        (Ω ∩ ((ceSet₁ ∩ ceSet₂) \ closure (parallelSet (ceSet₁ ∩ ceSet₂) (ceEps k))))
  have hp_cl_inter_lt : ∀ {m k : ℕ}, m < k →
      cePoint m ∈ closure (parallelSet (ceSet₁ ∩ ceSet₂) (ceEps k)) :=
    fun {m k} hmk ↦ subset_closure <| ball_subset_imp_mem_parallelSet (hU₁_open.inter hU₂_open)
      (ceEps_pos k) (ceEps_strictAnti hmk) fun z hz ↦ by
        rw [Metric.mem_ball, euc1_dist_eq, hp_val] at hz
        rw [ceSet_inter_eq]
        exact Set.mem_iUnion.mpr ⟨m, ⟨by linarith [(abs_lt.mp hz).1],
          by linarith [(abs_lt.mp hz).2]⟩⟩
  have hcol_inter_eq : ∀ k : ℕ,
      collarScaledMeasure Ω ceMeasure (ceSet₁ ∩ ceSet₂) (ceEps k) =
        Measure.dirac (cePoint k) + tailMeas k := fun k ↦ by
    ext B hB
    have hmeas :
        MeasurableSet (Ω ∩ ((ceSet₁ ∩ ceSet₂) \
          closure (parallelSet (ceSet₁ ∩ ceSet₂) (ceEps k)))) :=
      isOpen_ball.measurableSet.inter
        ((hU₁_open.inter hU₂_open).sdiff isClosed_closure).measurableSet
    rw [collarScaledMeasure_def, add_apply, smul_apply, smul_eq_mul,
      Measure.restrict_apply hB, ceMeasure, Measure.sum_apply _ (hB.inter hmeas),
      ← CompleteLattice.summable.sum_add_tsum_nat_add' (k := k + 1), Finset.sum_range_succ]
    have hzero_lt : ∑ j ∈ Finset.range k,
        (ENNReal.ofReal (ceEps j) • Measure.dirac (cePoint j))
          (B ∩ (Ω ∩ ((ceSet₁ ∩ ceSet₂) \
            closure (parallelSet (ceSet₁ ∩ ceSet₂) (ceEps k))))) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hnot : cePoint j ∉ B ∩ (Ω ∩ ((ceSet₁ ∩ ceSet₂) \
            closure (parallelSet (ceSet₁ ∩ ceSet₂) (ceEps k)))) :=
          fun hm ↦ hm.2.2.2 (hp_cl_inter_lt (Finset.mem_range.mp hj))
        simp [Measure.dirac_apply' _ (hB.inter hmeas), hnot]
    have hpk_in : cePoint k ∈
        Ω ∩ ((ceSet₁ ∩ ceSet₂) \ closure (parallelSet (ceSet₁ ∩ ceSet₂) (ceEps k))) := by
      refine ⟨hp_mem_Ω k, ?_, cePoint_notMem_closure_parallelSet_inter k⟩
      rw [ceSet_inter_eq]
      exact Set.mem_iUnion.mpr ⟨k, by
        simp only [Set.mem_ofPred_eq, Set.mem_Ioo, hp_val]
        exact ⟨by linarith [ceEps_pos k], by linarith [ceEps_pos k]⟩⟩
    have hpk_term : ENNReal.ofReal (ceEps k)⁻¹ *
        (ENNReal.ofReal (ceEps k) • Measure.dirac (cePoint k))
          (B ∩ (Ω ∩ ((ceSet₁ ∩ ceSet₂) \
            closure (parallelSet (ceSet₁ ∩ ceSet₂) (ceEps k))))) =
        Measure.dirac (cePoint k) B := by
      rw [smul_apply, smul_eq_mul, ← mul_assoc,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (ceEps_pos k).le),
        inv_mul_cancel₀ (ceEps_pos k).ne', ENNReal.ofReal_one, one_mul,
        Measure.dirac_apply' _ (hB.inter hmeas), Measure.dirac_apply' _ hB]
      by_cases hpB : cePoint k ∈ B <;> simp [hpB, hpk_in]
    rw [hzero_lt, zero_add, left_distrib, hpk_term]
    congr 1
    simp only [tailMeas, smul_apply, smul_eq_mul, Measure.restrict_apply hB,
      Measure.sum_apply _ (hB.inter hmeas), Nat.add_comm _ (k + 1)]
  have htail_fin : ∀ k, IsFiniteMeasure (tailMeas k) := fun k ↦ ⟨by
    have hle : tailMeas k Set.univ ≤
        collarScaledMeasure Ω ceMeasure (ceSet₁ ∩ ceSet₂) (ceEps k) Set.univ := by
      rw [hcol_inter_eq k]; exact le_add_self
    exact hle.trans_lt (hcol_fin (ceSet₁ ∩ ceSet₂) k).measure_univ_lt_top⟩
  have htail_univ_le : ∀ k, tailMeas k Set.univ ≤
      ENNReal.ofReal ((ceEps k)⁻¹ * ∑' m : ℕ, ceEps (k + 1 + m)) := fun k ↦ by
    have hmeas :
        MeasurableSet (Ω ∩ ((ceSet₁ ∩ ceSet₂) \
          closure (parallelSet (ceSet₁ ∩ ceSet₂) (ceEps k)))) :=
      isOpen_ball.measurableSet.inter
        ((hU₁_open.inter hU₂_open).sdiff isClosed_closure).measurableSet
    simp only [tailMeas, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      Measure.sum_apply _ hmeas]
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr (ceEps_pos k).le),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (ceEps_pos _).le)
        (ceEps_summable.comp_injective fun _ _ h ↦ by omega)]
    refine mul_le_mul' le_rfl (tsum_le_tsum fun m ↦ ?_)
    rw [Measure.dirac_apply' _ hmeas]
    exact mul_le_of_le_one_right zero_le (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _)
  have htail_weak : TendstoWeakStarOn Ω atTop tailMeas 0 :=
    tendstoWeakStarOn_zero_of_mass_tendsto_zero
      (squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top (htail_univ_le k)).trans_eq
          (ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (ceEps_pos k).le)
            (tsum_nonneg fun _ ↦ (ceEps_pos _).le)))) ceTail_tendsto_zero) htail_fin
  have hp_tend : Tendsto cePoint atTop (𝓝 0) := by
    have hc_lim : Tendsto ceCenter atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [(Metric.tendsto_nhds.mp hc_lim) δ hδ] with k hk
    rw [euc1_dist_eq, hp_val, PiLp.zero_apply]
    simpa [Real.dist_eq] using hk
  have hU₁₂_weak : TendstoWeakStarOn Ω atTop
      (fun k ↦ collarScaledMeasure Ω ceMeasure (ceSet₁ ∩ ceSet₂) (ceEps k))
      (Measure.dirac 0) := by
    refine tendstoWeakStarOn_iff.mpr ⟨by
      have h0not : (0 : Euc (Fin 1)) ∉ Ωᶜ :=
        fun hc ↦ hc (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 2))
      rw [isMeasureConcentratedOn_iff, Measure.dirac_apply' _ isOpen_ball.measurableSet.compl,
        Set.indicator_of_notMem h0not], inferInstance, fun φ hφ hc hs ↦ ?_⟩
    simp_rw [hcol_inter_eq]
    have hint_add : ∀ k, ∫ x, φ x ∂(Measure.dirac (cePoint k) + tailMeas k) =
        φ (cePoint k) + ∫ x, φ x ∂(tailMeas k) := fun k ↦ by
      let _ := htail_fin k
      rw [integral_add_measure (hφ.integrable_of_hasCompactSupport hc)
        (hφ.integrable_of_hasCompactSupport hc), integral_dirac]
    simp_rw [hint_add, integral_dirac]
    rw [← add_zero (φ 0)]
    exact ((hφ.tendsto 0).comp hp_tend).add
      (by simpa using htail_weak.tendsto_integral hφ hc hs)
  have hU₁₂_adapt : ceSet₁ ∩ ceSet₂ ∈ adaptedOpenClass Ω ceMeasure :=
    mem_adaptedOpenClass.mpr ⟨hU₁_open.inter hU₂_open, hU₁_cc.mono_left Set.inter_subset_left,
      collarLimInf_lt_top_of_eventually_le (hU₁_open.inter hU₂_open)
        (Set.inter_subset_left.trans hU₁_cc.subset) (M := 2) (by simp)
        (hev_tail_le_one.mono fun k hk ↦ by
          rw [hcol_inter_eq, add_apply, Measure.dirac_apply' _ MeasurableSet.univ]
          simp only [Set.indicator_univ, Pi.one_apply]
          have hle1 : tailMeas k Set.univ ≤ 1 :=
            (htail_univ_le k).trans ((ENNReal.ofReal_le_ofReal hk).trans_eq ENNReal.ofReal_one)
          exact (add_le_add le_rfl hle1).trans_eq one_add_one_eq_two)⟩
  have hzero_fr : (0 : Euc (Fin 1)) ∈ frontier (ceSet₁ ∩ ceSet₂) := by
    rw [(hU₁_open.inter hU₂_open).frontier_eq]
    refine ⟨mem_closure_iff_seq_limit.mpr ⟨cePoint, fun k ↦ ?_, hp_tend⟩, ?_⟩
    · rw [ceSet_inter_eq]
      exact Set.mem_iUnion.mpr ⟨k, by
        simp only [Set.mem_ofPred_eq, Set.mem_Ioo, hp_val]
        exact ⟨by linarith [ceEps_pos k], by linarith [ceEps_pos k]⟩⟩
    · rw [ceSet_inter_eq, Set.mem_iUnion]; push Not; intro k hk
      have h0 : ((0 : Euc (Fin 1)) 0) = 0 := rfl
      linarith [hk.1, (ceWide_bounds k).1, ceEps_pos k]
  refine ⟨Ω, ceSet₁, ceSet₂, ceMeasure, 0, 0, Measure.dirac 0, ceEps, {0}, isOpen_ball,
    hμ_fin, hμ_conc, hU₁_adapt, hU₂_adapt, hU₁₂_adapt, ceEps_pos, ceEps_tendsto_zero,
    hU₁_weak, hU₂_weak, hU₁₂_weak, measurableSet_singleton 0,
    Set.singleton_subset_iff.mpr hzero_fr, by simp⟩

end EtaIntersectionAndUnion

end Papers.arxiv_2410_09214
