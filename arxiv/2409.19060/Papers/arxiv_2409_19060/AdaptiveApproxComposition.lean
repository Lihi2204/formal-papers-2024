module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Payel Bhattacharjee, Ravi Tandon, "CURATE:
   Scaling-up Differentially Private Causal Graph Discovery", arXiv:2409.19060 (v1),
   https://arxiv.org/abs/2409.19060. Original paper copyright (c) 2024 Payel Bhattacharjee,
   Ravi Tandon, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19060.AdaptiveComposition

namespace Papers.arxiv_2409_19060

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

public section

/-!
# Approximate Adaptive Advanced Composition

Formalizes the `(ε, δ)`-differentially private adaptive Advanced Composition theorem used in
Section 3.1 (`main.tex:228–229, 293–310`) of Bhattacharjee and Tandon (2024), *CURATE: Scaling-up
Differentially Private Causal Graph Discovery* (`arXiv:2409.19060v1`):
- `adaptive_approxDP_advanced_composition`: `k`-fold adaptive composition of `(ε, δ)`-DP
  mechanisms satisfies `(orderCurateEps k ε δ', orderCurateDelta k δ δ')`-DP for every
  `0 < δ' ≤ 1`.
-/

section AdaptiveApproxAdvanced

private lemma one_sub_mul_le_one_sub_pow {δ : ℝ} (hδ1 : δ ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * δ ≤ (1 - δ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
    have hsq : 0 ≤ (k : ℝ) * δ ^ 2 := by positivity
    calc
      1 - ((k + 1 : ℕ) : ℝ) * δ = (1 - (k : ℝ) * δ) * (1 - δ) - (k : ℝ) * δ ^ 2 := by
        push_cast; ring
      _ ≤ (1 - (k : ℝ) * δ) * (1 - δ) := by linarith
      _ ≤ (1 - δ) ^ k * (1 - δ) := mul_le_mul_of_nonneg_right ih h1δ
      _ = (1 - δ) ^ (k + 1) := by rw [pow_succ]

private lemma isApproxIndistinguishable_of_one_le_beta {Y : Type*} [MeasurableSpace Y]
    {α β : ℝ} {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hβ : 1 ≤ β) : IsApproxIndistinguishable α β P Q := by
  rw [isApproxIndistinguishable_iff_forall]
  intro E _
  have h1 : P.real E ≤ Real.exp α * Q.real E + β := by
    have hP1 : P.real E ≤ 1 := (measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ
    have hQnn : 0 ≤ Real.exp α * Q.real E := mul_nonneg (Real.exp_pos α).le measureReal_nonneg
    linarith
  have h2 : Q.real E ≤ Real.exp α * P.real E + β := by
    have hQ1 : Q.real E ≤ 1 := (measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ
    have hPnn : 0 ≤ Real.exp α * P.real E := mul_nonneg (Real.exp_pos α).le measureReal_nonneg
    linarith
  exact ⟨h1, h2⟩

private lemma measurable_prodMk_left_kernel {α γ : Type*}
    [MeasurableSpace α] [MeasurableSpace γ] {κ : α → Measure γ} (hκ : Measurable κ)
    (hFin : ∀ a, IsFiniteMeasure (κ a)) {S : Set (α × γ)} (hS : MeasurableSet S) :
    Measurable fun a ↦ κ a (Prod.mk a ⁻¹' S) := by
  induction S, hS using MeasurableSpace.induction_on_inter generateFrom_prod.symm
      isPiSystem_prod with
  | empty => simp
  | basic s hs =>
    obtain ⟨A, hA, B, hB, rfl⟩ := hs
    classical
    have hEq : (fun a ↦ κ a (Prod.mk a ⁻¹' (A ×ˢ B))) = A.indicator (fun a ↦ κ a B) := by
      ext a; by_cases ha : a ∈ A <;> simp [ha]
    rw [hEq]
    exact ((Measure.measurable_coe hB).comp hκ).indicator hA
  | compl s hs ihs =>
    have hEq : (fun a ↦ κ a (Prod.mk a ⁻¹' sᶜ)) =
        fun a ↦ κ a Set.univ - κ a (Prod.mk a ⁻¹' s) := by
      ext a; have _ := hFin a
      rw [Set.preimage_compl,
        measure_compl (measurable_prodMk_left hs) (measure_ne_top (κ a) _)]
    rw [hEq]
    exact ((Measure.measurable_coe MeasurableSet.univ).comp hκ).sub ihs
  | iUnion f hfd hfm ihf =>
    have hEq : (fun a ↦ κ a (Prod.mk a ⁻¹' ⋃ i, f i)) =
        fun a ↦ ∑' i, κ a (Prod.mk a ⁻¹' f i) := by
      ext a; rw [Set.preimage_iUnion, measure_iUnion]
      · exact hfd.mono fun _ _ h ↦ h.preimage _
      · exact fun i ↦ measurable_prodMk_left (hfm i)
    rw [hEq]
    exact Measurable.tsum ihf

private lemma measurable_map_prodMk_kernel {α γ : Type*}
    [MeasurableSpace α] [MeasurableSpace γ] {κ : α → Measure γ} (hκ : Measurable κ)
    (hFin : ∀ a, IsFiniteMeasure (κ a)) :
    Measurable fun a ↦ (κ a).map (Prod.mk a) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  simp_rw [Measure.map_apply measurable_prodMk_left hS]
  exact measurable_prodMk_left_kernel hκ hFin hS

private lemma measureReal_bind_prodMk_eq_integral {α γ : Type*}
    [MeasurableSpace α] [MeasurableSpace γ] {P : Measure α} [IsProbabilityMeasure P]
    {κ : α → Measure γ} (hκ : Measurable κ) (hProb : ∀ a, IsProbabilityMeasure (κ a))
    {S : Set (α × γ)} (hS : MeasurableSet S) :
    (P.bind fun a ↦ (κ a).map (Prod.mk a)).real S =
      ∫ a, (κ a).real (Prod.mk a ⁻¹' S) ∂P := by
  have hFin : ∀ a, IsFiniteMeasure (κ a) := fun a ↦ by have _ := hProb a; infer_instance
  have ha_m : Measurable fun a ↦ (κ a).real (Prod.mk a ⁻¹' S) :=
    (measurable_prodMk_left_kernel hκ hFin hS).ennreal_toReal
  have ha_int : Integrable (fun a ↦ (κ a).real (Prod.mk a ⁻¹' S)) P := by
    refine Integrable.of_bound ha_m.aestronglyMeasurable 1 (ae_of_all P fun a ↦ ?_)
    have _ := hProb a
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hmap_m := measurable_map_prodMk_kernel hκ hFin
  have hof : ENNReal.ofReal (∫ a, (κ a).real (Prod.mk a ⁻¹' S) ∂P) =
      (P.bind fun a ↦ (κ a).map (Prod.mk a)) S := by
    rw [ofReal_integral_eq_lintegral_ofReal ha_int (ae_of_all P fun _ ↦ measureReal_nonneg),
      Measure.bind_apply hS hmap_m.aemeasurable]
    refine lintegral_congr fun a ↦ ?_
    have _ := hProb a
    rw [Measure.map_apply measurable_prodMk_left hS, ofReal_measureReal]
  rw [measureReal_def, ← hof,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]

private lemma integrable_unit_of_measurable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf_m : Measurable f)
    (hf_nn : ∀ a, 0 ≤ f a) (hf_le : ∀ a, f a ≤ 1) : Integrable f μ := by
  refine Integrable.of_bound hf_m.aestronglyMeasurable 1 (ae_of_all μ fun a ↦ ?_)
  rw [Real.norm_of_nonneg (hf_nn a)]
  exact hf_le a

private noncomputable def dyadicApprox {α : Type*} (f : α → ℝ) (N : ℕ) (a : α) : ℝ :=
  (1 / (2 : ℝ) ^ N) *
    ∑ m ∈ Finset.Icc (1 : ℕ) (2 ^ N), if (m : ℝ) / (2 : ℝ) ^ N ≤ f a then (1 : ℝ) else 0

private lemma measurable_dyadicApprox {α : Type*} [MeasurableSpace α]
    {f : α → ℝ} (hf : Measurable f) (N : ℕ) : Measurable (dyadicApprox f N) := by
  classical
  refine (Finset.measurable_sum (Finset.Icc (1 : ℕ) (2 ^ N)) fun m _ ↦ ?_).const_mul _
  exact Measurable.ite (measurableSet_le measurable_const hf) measurable_const measurable_const

private lemma dyadicApprox_bounds {α : Type*} {f : α → ℝ}
    (hf_nn : ∀ a, 0 ≤ f a) (hf_le : ∀ a, f a ≤ 1) (N : ℕ) (a : α) :
    0 ≤ dyadicApprox f N a ∧ dyadicApprox f N a ≤ f a ∧
      f a ≤ dyadicApprox f N a + 1 / (2 : ℝ) ^ N := by
  classical
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  let k : ℕ := Nat.floor (f a * (2 : ℝ) ^ N)
  have hk_le : k ≤ 2 ^ N := Nat.floor_le_of_le (by
    have hmul : f a * (2 : ℝ) ^ N ≤ 1 * (2 : ℝ) ^ N :=
      mul_le_mul_of_nonneg_right (hf_le a) h2pos.le
    simpa using hmul)
  have hfilter :
      (Finset.Icc (1 : ℕ) (2 ^ N)).filter (fun m : ℕ ↦ (m : ℝ) / (2 : ℝ) ^ N ≤ f a) =
        Finset.Icc (1 : ℕ) k := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc]
    rw [div_le_iff₀ h2pos, ← Nat.le_floor_iff (mul_nonneg (hf_nn a) h2pos.le)]
    exact ⟨fun ⟨⟨h1, _⟩, hmk⟩ ↦ ⟨h1, hmk⟩, fun ⟨h1, hmk⟩ ↦ ⟨⟨h1, le_trans hmk hk_le⟩, hmk⟩⟩
  have hsum :
      (∑ m ∈ Finset.Icc (1 : ℕ) (2 ^ N),
        if (m : ℝ) / (2 : ℝ) ^ N ≤ f a then (1 : ℝ) else 0) = (k : ℝ) := by
    rw [← Finset.sum_filter, hfilter, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
  have hval : dyadicApprox f N a = (k : ℝ) / (2 : ℝ) ^ N := by
    dsimp [dyadicApprox]; rw [hsum]; ring
  rw [hval]
  refine ⟨div_nonneg (Nat.cast_nonneg k) h2pos.le, ?_, ?_⟩
  · rw [div_le_iff₀ h2pos]; exact Nat.floor_le (mul_nonneg (hf_nn a) h2pos.le)
  · have hlt : f a * (2 : ℝ) ^ N < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [← add_div, le_div_iff₀ h2pos]; linarith

private lemma integral_dyadicApprox_eq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) (N : ℕ) :
    ∫ a, dyadicApprox f N a ∂μ =
      (1 / (2 : ℝ) ^ N) *
        ∑ m ∈ Finset.Icc (1 : ℕ) (2 ^ N), μ.real {a | (m : ℝ) / (2 : ℝ) ^ N ≤ f a} := by
  classical
  have hterm : ∀ m : ℕ,
      Integrable (fun a ↦ if (m : ℝ) / (2 : ℝ) ^ N ≤ f a then (1 : ℝ) else 0) μ ∧
      (∫ a, (if (m : ℝ) / (2 : ℝ) ^ N ≤ f a then (1 : ℝ) else 0) ∂μ) =
        μ.real {a | (m : ℝ) / (2 : ℝ) ^ N ≤ f a} := by
    intro m
    have hm_set : MeasurableSet {a | (m : ℝ) / (2 : ℝ) ^ N ≤ f a} :=
      measurableSet_le measurable_const hf
    have heq : (fun a ↦ if (m : ℝ) / (2 : ℝ) ^ N ≤ f a then (1 : ℝ) else 0) =
        {a | (m : ℝ) / (2 : ℝ) ^ N ≤ f a}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext a; simp [Set.indicator]
    rw [heq]
    refine ⟨(integrable_const (1 : ℝ)).indicator hm_set, ?_⟩
    rw [integral_indicator hm_set]; simp [measureReal_def]
  have hsum : ∀ s : Finset ℕ,
      Integrable (fun a ↦ ∑ m ∈ s, if (m : ℝ) / (2 : ℝ) ^ N ≤ f a then (1 : ℝ) else 0) μ ∧
      (∫ a, ∑ m ∈ s, (if (m : ℝ) / (2 : ℝ) ^ N ≤ f a then (1 : ℝ) else 0) ∂μ) =
        ∑ m ∈ s, μ.real {a | (m : ℝ) / (2 : ℝ) ^ N ≤ f a} := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert m s hm ih =>
      simp_rw [Finset.sum_insert hm]
      refine ⟨(hterm m).1.add ih.1, ?_⟩
      rw [integral_add (hterm m).1 ih.1, (hterm m).2, ih.2]
  dsimp [dyadicApprox]
  rw [integral_const_mul, (hsum _).2]

private lemma le_of_forall_le_add_div_two_pow {x y c : ℝ} (hc : 0 ≤ c)
    (h : ∀ N : ℕ, x ≤ y + c / (2 : ℝ) ^ N) : x ≤ y := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simpa using h 0
  · by_contra hlt
    push Not at hlt
    obtain ⟨N, hN_pow⟩ := exists_pow_lt_of_lt_one
      (div_pos (sub_pos.mpr hlt) hc_pos) (by norm_num : (1 / 2 : ℝ) < 1)
    have h12 : 1 / (2 : ℝ) ^ N = (1 / 2 : ℝ) ^ N := by simp only [one_div, inv_pow]
    have hcontra := h N
    have hc_pow := mul_lt_mul_of_pos_left hN_pow hc_pos
    rw [mul_div_cancel₀ _ hc_pos.ne'] at hc_pow
    have hc_div : c / (2 : ℝ) ^ N = c * (1 / 2 : ℝ) ^ N := by rw [← h12]; ring
    linarith

private lemma integral_le_of_dyadic_upper {α : Type*} [MeasurableSpace α]
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : α → ℝ} (hf : Measurable f) (hf_nn : ∀ a, 0 ≤ f a) (hf_le : ∀ a, f a ≤ 1)
    {c d : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ N m : ℕ,
      P.real {a | (m : ℝ) / (2 : ℝ) ^ N ≤ f a} ≤
        c * Q.real {a | (m : ℝ) / (2 : ℝ) ^ N ≤ f a} + d) :
    ∫ a, f a ∂P ≤ c * (∫ a, f a ∂Q) + d := by
  have hfP := integrable_unit_of_measurable (μ := P) hf hf_nn hf_le
  have hfQ := integrable_unit_of_measurable (μ := Q) hf hf_nn hf_le
  refine le_of_forall_le_add_div_two_pow zero_le_one fun N ↦ ?_
  have haP := integrable_unit_of_measurable (μ := P) (measurable_dyadicApprox hf N)
    (fun a ↦ (dyadicApprox_bounds hf_nn hf_le N a).1)
    (fun a ↦ ((dyadicApprox_bounds hf_nn hf_le N a).2.1).trans (hf_le a))
  have haQ := integrable_unit_of_measurable (μ := Q) (measurable_dyadicApprox hf N)
    (fun a ↦ (dyadicApprox_bounds hf_nn hf_le N a).1)
    (fun a ↦ ((dyadicApprox_bounds hf_nn hf_le N a).2.1).trans (hf_le a))
  have hcard : ((Finset.Icc (1 : ℕ) (2 ^ N)).card : ℝ) = (2 : ℝ) ^ N := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    norm_cast
  have h2pos : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ N := by positivity
  have hsum_le :
      ∫ a, dyadicApprox f N a ∂P ≤ c * (∫ a, dyadicApprox f N a ∂Q) + d := by
    rw [integral_dyadicApprox_eq P hf N, integral_dyadicApprox_eq Q hf N]
    calc
      (1 / (2 : ℝ) ^ N) *
          ∑ m ∈ Finset.Icc (1 : ℕ) (2 ^ N), P.real {a | (m : ℝ) / (2 : ℝ) ^ N ≤ f a}
        ≤ (1 / (2 : ℝ) ^ N) *
            ∑ m ∈ Finset.Icc (1 : ℕ) (2 ^ N),
              (c * Q.real {a | (m : ℝ) / (2 : ℝ) ^ N ≤ f a} + d) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hstep N m) h2pos
      _ = c * ((1 / (2 : ℝ) ^ N) *
            ∑ m ∈ Finset.Icc (1 : ℕ) (2 ^ N), Q.real {a | (m : ℝ) / (2 : ℝ) ^ N ≤ f a}) +
          ((1 / (2 : ℝ) ^ N) * ((Finset.Icc (1 : ℕ) (2 ^ N)).card : ℝ)) * d := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
      _ = c * ((1 / (2 : ℝ) ^ N) *
            ∑ m ∈ Finset.Icc (1 : ℕ) (2 ^ N), Q.real {a | (m : ℝ) / (2 : ℝ) ^ N ≤ f a}) + d := by
          rw [hcard]
          have hne : (2 : ℝ) ^ N ≠ 0 := by positivity
          field_simp [hne]
  have hP_up : ∫ a, f a ∂P ≤ (∫ a, dyadicApprox f N a ∂P) + 1 / (2 : ℝ) ^ N := by
    calc
      ∫ a, f a ∂P ≤ ∫ a, (dyadicApprox f N a + 1 / (2 : ℝ) ^ N) ∂P :=
        integral_mono hfP (haP.add (integrable_const _))
          (fun a ↦ (dyadicApprox_bounds hf_nn hf_le N a).2.2)
      _ = (∫ a, dyadicApprox f N a ∂P) + 1 / (2 : ℝ) ^ N := by
        rw [integral_add haP (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
          one_mul]
  have hQ_lo : ∫ a, dyadicApprox f N a ∂Q ≤ ∫ a, f a ∂Q :=
    integral_mono haQ hfQ (fun a ↦ (dyadicApprox_bounds hf_nn hf_le N a).2.1)
  have hcQ := mul_le_mul_of_nonneg_left hQ_lo hc
  linarith

private lemma integral_ge_of_dyadic_lower {α : Type*} [MeasurableSpace α]
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {g : α → ℝ} (hg : Measurable g) (hg_nn : ∀ a, 0 ≤ g a) (hg_le : ∀ a, g a ≤ 1)
    {c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ N m : ℕ,
      c * Q.real {a | (m : ℝ) / (2 : ℝ) ^ N ≤ g a} ≤
        P.real {a | (m : ℝ) / (2 : ℝ) ^ N ≤ g a}) :
    c * (∫ a, g a ∂Q) ≤ ∫ a, g a ∂P := by
  have hgP := integrable_unit_of_measurable (μ := P) hg hg_nn hg_le
  have hgQ := integrable_unit_of_measurable (μ := Q) hg hg_nn hg_le
  refine le_of_forall_le_add_div_two_pow hc fun N ↦ ?_
  have haP := integrable_unit_of_measurable (μ := P) (measurable_dyadicApprox hg N)
    (fun a ↦ (dyadicApprox_bounds hg_nn hg_le N a).1)
    (fun a ↦ ((dyadicApprox_bounds hg_nn hg_le N a).2.1).trans (hg_le a))
  have haQ := integrable_unit_of_measurable (μ := Q) (measurable_dyadicApprox hg N)
    (fun a ↦ (dyadicApprox_bounds hg_nn hg_le N a).1)
    (fun a ↦ ((dyadicApprox_bounds hg_nn hg_le N a).2.1).trans (hg_le a))
  have h2pos : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ N := by positivity
  have hsum_le : c * (∫ a, dyadicApprox g N a ∂Q) ≤ ∫ a, dyadicApprox g N a ∂P := by
    rw [integral_dyadicApprox_eq P hg N, integral_dyadicApprox_eq Q hg N]
    calc
      c * ((1 / (2 : ℝ) ^ N) *
          ∑ m ∈ Finset.Icc (1 : ℕ) (2 ^ N), Q.real {a | (m : ℝ) / (2 : ℝ) ^ N ≤ g a})
        = (1 / (2 : ℝ) ^ N) *
            ∑ m ∈ Finset.Icc (1 : ℕ) (2 ^ N), c * Q.real {a | (m : ℝ) / (2 : ℝ) ^ N ≤ g a} := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (1 / (2 : ℝ) ^ N) *
            ∑ m ∈ Finset.Icc (1 : ℕ) (2 ^ N), P.real {a | (m : ℝ) / (2 : ℝ) ^ N ≤ g a} :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hstep N m) h2pos
  have hQ_up : ∫ a, g a ∂Q ≤ (∫ a, dyadicApprox g N a ∂Q) + 1 / (2 : ℝ) ^ N := by
    calc
      ∫ a, g a ∂Q ≤ ∫ a, (dyadicApprox g N a + 1 / (2 : ℝ) ^ N) ∂Q :=
        integral_mono hgQ (haQ.add (integrable_const _))
          (fun a ↦ (dyadicApprox_bounds hg_nn hg_le N a).2.2)
      _ = (∫ a, dyadicApprox g N a ∂Q) + 1 / (2 : ℝ) ^ N := by
        rw [integral_add haQ (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
          one_mul]
  have hP_lo : ∫ a, dyadicApprox g N a ∂P ≤ ∫ a, g a ∂P :=
    integral_mono haP hgP (fun a ↦ (dyadicApprox_bounds hg_nn hg_le N a).2.1)
  have hcQ := mul_le_mul_of_nonneg_left hQ_up hc
  have hdiv : c * (1 / (2 : ℝ) ^ N) = c / (2 : ℝ) ^ N := by ring
  linarith

private lemma single_step_approx_coupling_countable
    {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {κ η : α → Measure γ} (hκm : Measurable κ) (hηm : Measurable η)
    (hκp : ∀ a, IsProbabilityMeasure (κ a)) (hηp : ∀ a, IsProbabilityMeasure (η a))
    {ε δ : ℝ} (hε : 0 ≤ ε) (_ : 0 ≤ δ) (hδ1 : δ < 1)
    (hκη : ∀ a, IsApproxIndistinguishable ε δ (κ a) (η a))
    (S : ℕ → Set (α × γ)) (hS : ∀ m, MeasurableSet (S m)) :
    ∃ κ₀ η₀ : α → Measure γ,
      Measurable κ₀ ∧ Measurable η₀ ∧
      (∀ a, IsProbabilityMeasure (κ₀ a)) ∧ (∀ a, IsProbabilityMeasure (η₀ a)) ∧
      (∀ a, IsApproxIndistinguishable ε 0 (κ₀ a) (η₀ a)) ∧
      (∀ m : ℕ, ∀ᵐ a ∂P,
        (κ a).real (Prod.mk a ⁻¹' S m) ≤ (1 - δ) * (κ₀ a).real (Prod.mk a ⁻¹' S m) + δ) ∧
      (∀ m : ℕ, ∀ᵐ a ∂Q,
        (1 - δ) * (η₀ a).real (Prod.mk a ⁻¹' S m) ≤ (η a).real (Prod.mk a ⁻¹' S m)) := by
  let M : Measure α := P + Q
  have hM_fin : IsFiniteMeasure M := ⟨by simp [M, measure_univ]⟩
  let lam : α → Measure γ := fun a ↦ κ a + η a
  have hlam_m : Measurable lam := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    simp only [lam, FunLike.coe_add, Pi.add_apply]
    exact ((Measure.measurable_coe hB).comp hκm).add ((Measure.measurable_coe hB).comp hηm)
  have hlam_fin : ∀ a, IsFiniteMeasure (lam a) := fun a ↦ by
    have _ := hκp a; have _ := hηp a
    exact ⟨by simp [lam, measure_univ]⟩
  have hm_κ := measurable_map_prodMk_kernel hκm (fun a ↦ by have _ := hκp a; infer_instance)
  have hm_η := measurable_map_prodMk_kernel hηm (fun a ↦ by have _ := hηp a; infer_instance)
  have hm_lam := measurable_map_prodMk_kernel hlam_m hlam_fin
  let P_1 : Measure (α × γ) := M.bind fun a ↦ (κ a).map (Prod.mk a)
  let P_2 : Measure (α × γ) := M.bind fun a ↦ (η a).map (Prod.mk a)
  let P_tot : Measure (α × γ) := M.bind fun a ↦ (lam a).map (Prod.mk a)
  have hP_eq : P_tot = P_1 + P_2 := by
    ext E hE
    rw [FunLike.coe_add, Pi.add_apply, Measure.bind_apply hE hm_lam.aemeasurable,
      Measure.bind_apply hE hm_κ.aemeasurable, Measure.bind_apply hE hm_η.aemeasurable]
    symm
    have hadd_lint := lintegral_add_left (μ := M) ((Measure.measurable_coe hE).comp hm_κ)
      (fun a ↦ ((η a).map (Prod.mk a)) E)
    refine hadd_lint.symm.trans (lintegral_congr fun a ↦ ?_)
    have _ := hκp a; have _ := hηp a
    simp [lam, Measure.map_apply measurable_prodMk_left hE]
  have hP_fin : IsFiniteMeasure P_tot := by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ hm_lam.aemeasurable]
    have huniv : ∀ a, ((lam a).map (Prod.mk a)) Set.univ = 2 := fun a ↦ by
      have _ := hκp a; have _ := hηp a
      rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ]
      simp [lam, one_add_one_eq_two]
    simp_rw [huniv]
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top M Set.univ)
  have hP1_le : P_1 ≤ P_tot := hP_eq ▸ Measure.le_add_right le_rfl
  have hP2_le : P_2 ≤ P_tot := hP_eq ▸ Measure.le_add_left le_rfl
  have hP1_fin : IsFiniteMeasure P_1 := isFiniteMeasure_of_le P_tot hP1_le
  have hP2_fin : IsFiniteMeasure P_2 := isFiniteMeasure_of_le P_tot hP2_le
  let fp : α × γ → ℝ := fun z ↦ min (P_1.rnDeriv P_tot z).toReal 1
  let fq : α × γ → ℝ := fun z ↦ min (P_2.rnDeriv P_tot z).toReal 1
  have hfp_m : Measurable fp :=
    (Measure.measurable_rnDeriv P_1 P_tot).ennreal_toReal.min measurable_const
  have hfq_m : Measurable fq :=
    (Measure.measurable_rnDeriv P_2 P_tot).ennreal_toReal.min measurable_const
  have hfp_nn : ∀ z, 0 ≤ fp z := fun z ↦ le_min ENNReal.toReal_nonneg zero_le_one
  have hfp_le1 : ∀ z, fp z ≤ 1 := fun z ↦ min_le_right _ _
  have hfq_nn : ∀ z, 0 ≤ fq z := fun z ↦ le_min ENNReal.toReal_nonneg zero_le_one
  have hfq_le1 : ∀ z, fq z ≤ 1 := fun z ↦ min_le_right _ _
  have hwd_P1 : P_tot.withDensity (fun z ↦ ENNReal.ofReal (fp z)) = P_1 := by
    have hae : (fun z ↦ ENNReal.ofReal (fp z)) =ᵐ[P_tot] P_1.rnDeriv P_tot := by
      filter_upwards [Measure.rnDeriv_le_one_of_le hP1_le,
        Measure.rnDeriv_lt_top P_1 P_tot] with z hz1 hztop
      have htr : (P_1.rnDeriv P_tot z).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top hz1
      dsimp [fp]; rw [min_eq_left htr, ENNReal.ofReal_toReal hztop.ne]
    rw [withDensity_congr_ae hae,
      Measure.withDensity_rnDeriv_eq P_1 P_tot (Measure.absolutelyContinuous_of_le hP1_le)]
  have hwd_P2 : P_tot.withDensity (fun z ↦ ENNReal.ofReal (fq z)) = P_2 := by
    have hae : (fun z ↦ ENNReal.ofReal (fq z)) =ᵐ[P_tot] P_2.rnDeriv P_tot := by
      filter_upwards [Measure.rnDeriv_le_one_of_le hP2_le,
        Measure.rnDeriv_lt_top P_2 P_tot] with z hz1 hztop
      have htr : (P_2.rnDeriv P_tot z).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top hz1
      dsimp [fq]; rw [min_eq_left htr, ENNReal.ofReal_toReal hztop.ne]
    rw [withDensity_congr_ae hae,
      Measure.withDensity_rnDeriv_eq P_2 P_tot (Measure.absolutelyContinuous_of_le hP2_le)]
  let fp₁ : α × γ → ℝ := fun z ↦ min (fp z) (Real.exp ε * fq z)
  let fq₁ : α × γ → ℝ := fun z ↦ min (fq z) (Real.exp ε * fp z)
  have hfp₁_m : Measurable fp₁ := hfp_m.min (hfq_m.const_mul (Real.exp ε))
  have hfq₁_m : Measurable fq₁ := hfq_m.min (hfp_m.const_mul (Real.exp ε))
  have hfp₁_nn : ∀ z, 0 ≤ fp₁ z :=
    fun z ↦ le_min (hfp_nn z) (mul_nonneg (Real.exp_pos ε).le (hfq_nn z))
  have hfq₁_nn : ∀ z, 0 ≤ fq₁ z :=
    fun z ↦ le_min (hfq_nn z) (mul_nonneg (Real.exp_pos ε).le (hfp_nn z))
  have hfp₁_le_exp_fq₁ : ∀ z, fp₁ z ≤ Real.exp ε * fq₁ z := by
    intro z
    have hexp1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
    have h1 : fp z ≤ Real.exp ε * fp z := by nlinarith [hfp_nn z]
    have h2 : fp z ≤ Real.exp ε * (Real.exp ε * fp z) := by nlinarith [Real.exp_pos ε, hfp_nn z]
    have hmin :
        min (fp z) (Real.exp ε * fq z) ≤
          min (Real.exp ε * fq z) (Real.exp ε * (Real.exp ε * fp z)) :=
      le_min (min_le_right _ _) ((min_le_left _ _).trans h2)
    simpa [fp₁, fq₁, mul_min_of_nonneg _ _ (Real.exp_pos ε).le] using hmin
  have hfq₁_le_exp_fp₁ : ∀ z, fq₁ z ≤ Real.exp ε * fp₁ z := by
    intro z
    have hexp1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
    have h1 : fq z ≤ Real.exp ε * fq z := by nlinarith [hfq_nn z]
    have h2 : fq z ≤ Real.exp ε * (Real.exp ε * fq z) := by nlinarith [Real.exp_pos ε, hfq_nn z]
    have hmin :
        min (fq z) (Real.exp ε * fp z) ≤
          min (Real.exp ε * fp z) (Real.exp ε * (Real.exp ε * fq z)) :=
      le_min (min_le_right _ _) ((min_le_left _ _).trans h2)
    simpa [fp₁, fq₁, mul_min_of_nonneg _ _ (Real.exp_pos ε).le] using hmin
  let L : Kernel α γ := ⟨lam, hlam_m⟩
  have _ : IsFiniteKernel L := ⟨⟨2, by norm_num, fun a ↦ by
    have _ := hκp a; have _ := hηp a
    simp [L, lam, measure_univ, one_add_one_eq_two]⟩⟩
  have hm_fp1_u : Measurable (Function.uncurry fun a y ↦ ENNReal.ofReal (fp₁ (a, y))) :=
    ENNReal.measurable_ofReal.comp hfp₁_m
  have hm_fq1_u : Measurable (Function.uncurry fun a y ↦ ENNReal.ofReal (fq₁ (a, y))) :=
    ENNReal.measurable_ofReal.comp hfq₁_m
  let mP : α → ℝ := fun a ↦ (∫⁻ y, ENNReal.ofReal (fp₁ (a, y)) ∂(lam a)).toReal
  let mQ : α → ℝ := fun a ↦ (∫⁻ y, ENNReal.ofReal (fq₁ (a, y)) ∂(lam a)).toReal
  have hmP_m : Measurable mP := (hm_fp1_u.lintegral_kernel_prod_right (κ := L)).ennreal_toReal
  have hmQ_m : Measurable mQ := (hm_fq1_u.lintegral_kernel_prod_right (κ := L)).ennreal_toReal
  let θP : α → ℝ := fun a ↦
    if mP a ≤ Real.exp (-ε) * mQ a then 1
    else (mQ a - Real.exp (-ε) * mQ a) / (mP a - Real.exp (-ε) * mQ a)
  let θQ : α → ℝ := fun a ↦
    if mQ a ≤ Real.exp (-ε) * mP a then 1
    else (mP a - Real.exp (-ε) * mP a) / (mQ a - Real.exp (-ε) * mP a)
  have hθP_m : Measurable θP :=
    Measurable.ite (measurableSet_le hmP_m (hmQ_m.const_mul (Real.exp (-ε)))) measurable_const
      ((hmQ_m.sub (hmQ_m.const_mul (Real.exp (-ε)))).div
        (hmP_m.sub (hmQ_m.const_mul (Real.exp (-ε)))))
  have hθQ_m : Measurable θQ :=
    Measurable.ite (measurableSet_le hmQ_m (hmP_m.const_mul (Real.exp (-ε)))) measurable_const
      ((hmP_m.sub (hmP_m.const_mul (Real.exp (-ε)))).div
        (hmQ_m.sub (hmP_m.const_mul (Real.exp (-ε)))))
  let fp₂ : α × γ → ℝ := fun z ↦
    if mQ z.1 ≤ mP z.1 then (1 - θP z.1) * (Real.exp (-ε) * fq₁ z) + θP z.1 * fp₁ z else fp₁ z
  let fq₂ : α × γ → ℝ := fun z ↦
    if mQ z.1 ≤ mP z.1 then fq₁ z else (1 - θQ z.1) * (Real.exp (-ε) * fp₁ z) + θQ z.1 * fq₁ z
  have hfp₂_m : Measurable fp₂ :=
    Measurable.ite (measurableSet_le (hmQ_m.comp measurable_fst) (hmP_m.comp measurable_fst))
      (((measurable_const.sub (hθP_m.comp measurable_fst)).mul
        (hfq₁_m.const_mul (Real.exp (-ε)))).add ((hθP_m.comp measurable_fst).mul hfp₁_m))
      hfp₁_m
  have hfq₂_m : Measurable fq₂ :=
    Measurable.ite (measurableSet_le (hmQ_m.comp measurable_fst) (hmP_m.comp measurable_fst))
      hfq₁_m
      (((measurable_const.sub (hθQ_m.comp measurable_fst)).mul
        (hfp₁_m.const_mul (Real.exp (-ε)))).add ((hθQ_m.comp measurable_fst).mul hfq₁_m))
  let mMin : α → ℝ := fun a ↦ min (mP a) (mQ a)
  let fp_core : α × γ → ℝ := fun z ↦ ((1 - δ) / mMin z.1) * fp₂ z
  let fq_core : α × γ → ℝ := fun z ↦ ((1 - δ) / mMin z.1) * fq₂ z
  have hfp_core_m : Measurable fp_core :=
    (measurable_const.div ((hmP_m.min hmQ_m).comp measurable_fst)).mul hfp₂_m
  have hfq_core_m : Measurable fq_core :=
    (measurable_const.div ((hmP_m.min hmQ_m).comp measurable_fst)).mul hfq₂_m
  let G : Set α := {a | 1 - δ ≤ mP a ∧ 1 - δ ≤ mQ a}
  have hG_m : MeasurableSet G :=
    (measurableSet_le measurable_const hmP_m).inter (measurableSet_le measurable_const hmQ_m)
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  have h_ae_mass_match :
      ∀ (f : α × γ → ℝ) (hf_m : Measurable f)
        (μ₀ : Measure (α × γ)) (hwd : P_tot.withDensity (fun z ↦ ENNReal.ofReal (f z)) = μ₀)
        (ν : α → Measure γ) (hν_m : Measurable ν) (hν_prob : ∀ a, IsProbabilityMeasure (ν a))
        (hμ₀_eq : μ₀ = M.bind fun a ↦ (ν a).map (Prod.mk a))
        (E₀ : Set (α × γ)) (hE₀ : MeasurableSet E₀),
        ∀ᵐ a ∂M,
          ((lam a).withDensity (fun y ↦ ENNReal.ofReal (f (a, y)))).real (Prod.mk a ⁻¹' E₀) =
            (ν a).real (Prod.mk a ⁻¹' E₀) := by
    intro f hf_m μ₀ hwd ν hν_m hν_prob hμ₀_eq E₀ hE₀
    have hm_ν := measurable_map_prodMk_kernel hν_m (fun a ↦ by have _ := hν_prob a; infer_instance)
    let lhsFn : α → ℝ≥0∞ := fun a ↦
      ((lam a).withDensity (fun y ↦ ENNReal.ofReal (f (a, y)))) (Prod.mk a ⁻¹' E₀)
    let rhsFn : α → ℝ≥0∞ := fun a ↦ (ν a) (Prod.mk a ⁻¹' E₀)
    have hlhs_m : Measurable lhsFn := by
      have heq : lhsFn = fun a ↦
          ∫⁻ y, E₀.indicator (fun z ↦ ENNReal.ofReal (f z)) (a, y) ∂(lam a) := by
        ext a; dsimp [lhsFn]
        rw [withDensity_apply _ (measurable_prodMk_left hE₀),
          ← lintegral_indicator (measurable_prodMk_left hE₀)]
        refine lintegral_congr fun y ↦ ?_; by_cases hy : (a, y) ∈ E₀ <;> simp [hy]
      have hm_ind_u : Measurable
          (Function.uncurry fun a y ↦ E₀.indicator (fun z ↦ ENNReal.ofReal (f z)) (a, y)) :=
        (ENNReal.measurable_ofReal.comp hf_m).indicator hE₀
      rw [heq]
      exact hm_ind_u.lintegral_kernel_prod_right (κ := L)
    have hrhs_m := measurable_prodMk_left_kernel hν_m
      (fun a ↦ by have _ := hν_prob a; infer_instance) hE₀
    have hae_enn : lhsFn =ᵐ[M] rhsFn := by
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hlhs_m hrhs_m fun A hA _ ↦ ?_
      have hset : MeasurableSet ((A ×ˢ Set.univ) ∩ E₀) := (hA.prod MeasurableSet.univ).inter hE₀
      have h1 : ∫⁻ a in A, lhsFn a ∂M = μ₀ ((A ×ˢ Set.univ) ∩ E₀) := by
        rw [← hwd, withDensity_apply _ hset, ← lintegral_indicator hset]
        have hbind_lam := Measure.lintegral_bind (m := M) hm_lam.aemeasurable
          ((ENNReal.measurable_ofReal.comp hf_m).indicator hset).aemeasurable
        change ∫⁻ a in A, lhsFn a ∂M =
          ∫⁻ x, ((A ×ˢ Set.univ) ∩ E₀).indicator (ENNReal.ofReal ∘ f) x
            ∂(M.bind fun a ↦ (lam a).map (Prod.mk a))
        rw [hbind_lam, ← lintegral_indicator hA]
        refine lintegral_congr fun a ↦ ?_
        have _ := hlam_fin a
        rw [lintegral_map ((ENNReal.measurable_ofReal.comp hf_m).indicator hset)
          measurable_prodMk_left]
        by_cases haA : a ∈ A
        · simp only [Set.indicator_of_mem haA, lhsFn,
            withDensity_apply _ (measurable_prodMk_left hE₀),
            ← lintegral_indicator (measurable_prodMk_left hE₀)]
          refine lintegral_congr fun y ↦ ?_; by_cases hy : (a, y) ∈ E₀ <;> simp [hy, haA]
        · simp only [Set.indicator_of_notMem haA]
          have hzero : (fun y ↦ ((A ×ˢ Set.univ) ∩ E₀).indicator
              (ENNReal.ofReal ∘ f) (a, y)) = 0 := funext fun y ↦ by simp [haA]
          exact ((congrArg (lintegral (lam a)) hzero).trans lintegral_zero).symm
      have h2 : ∫⁻ a in A, rhsFn a ∂M = μ₀ ((A ×ˢ Set.univ) ∩ E₀) := by
        rw [hμ₀_eq, Measure.bind_apply hset hm_ν.aemeasurable, ← lintegral_indicator hA]
        refine lintegral_congr fun a ↦ ?_
        have _ := hν_prob a
        rw [Measure.map_apply measurable_prodMk_left hset]
        by_cases haA : a ∈ A
        · have hpre : (Prod.mk a : γ → α × γ) ⁻¹' ((A ×ˢ Set.univ) ∩ E₀) =
              Prod.mk a ⁻¹' E₀ := by ext y; simp [haA]
          simp [haA, hpre, rhsFn]
        · have hpre : (Prod.mk a : γ → α × γ) ⁻¹' ((A ×ˢ Set.univ) ∩ E₀) = ∅ := by
            ext y; simp [haA]
          simp [haA, hpre]
      rw [h1, h2]
    filter_upwards [hae_enn] with a ha
    simp only [measureReal_def]; exact congrArg ENNReal.toReal ha
  let B₁ : Set (α × γ) := {z | Real.exp ε * fq z < fp z}
  let B₂ : Set (α × γ) := {z | Real.exp ε * fp z < fq z}
  have hB₁_m : MeasurableSet B₁ := measurableSet_lt (hfq_m.const_mul (Real.exp ε)) hfp_m
  have hB₂_m : MeasurableSet B₂ := measurableSet_lt (hfp_m.const_mul (Real.exp ε)) hfq_m
  have hwd_real_unit : ∀ (a : α) (g : γ → ℝ),
      Measurable g → (∀ y, 0 ≤ g y) → (∀ y, g y ≤ 1) →
      ∀ (U : Set γ), MeasurableSet U →
      ((lam a).withDensity (fun y ↦ ENNReal.ofReal (g y))).real U = ∫ y in U, g y ∂(lam a) := by
    intro a g hg_m hg_nn hg_le1 U hU
    have _ := hlam_fin a
    have hg_int := integrable_unit_of_measurable (μ := lam a) hg_m hg_nn hg_le1
    have hof := ofReal_integral_eq_lintegral_ofReal (hg_int.integrableOn (s := U))
      (ae_of_all _ fun y ↦ hg_nn y)
    rw [measureReal_def, withDensity_apply _ hU, ← hof,
      ENNReal.toReal_ofReal (setIntegral_nonneg hU fun y _ ↦ hg_nn y)]
  have hM_G : ∀ᵐ a ∂M, a ∈ G := by
    filter_upwards [h_ae_mass_match fp hfp_m P_1 hwd_P1 κ hκm hκp rfl Set.univ MeasurableSet.univ,
      h_ae_mass_match fq hfq_m P_2 hwd_P2 η hηm hηp rfl Set.univ MeasurableSet.univ,
      h_ae_mass_match fp hfp_m P_1 hwd_P1 κ hκm hκp rfl B₁ hB₁_m,
      h_ae_mass_match fq hfq_m P_2 hwd_P2 η hηm hηp rfl B₁ hB₁_m,
      h_ae_mass_match fp hfp_m P_1 hwd_P1 κ hκm hκp rfl B₂ hB₂_m,
      h_ae_mass_match fq hfq_m P_2 hwd_P2 η hηm hηp rfl B₂ hB₂_m] with
      a hfp_u hfq_u hfp_b1 hfq_b1 hfp_b2 hfq_b2
    have _ := hκp a; have _ := hηp a; have _ := hlam_fin a
    have hfp_int : Integrable (fun y ↦ fp (a, y)) (lam a) :=
      integrable_unit_of_measurable (μ := lam a)
        (hfp_m.comp measurable_prodMk_left) (fun y ↦ hfp_nn (a, y)) (fun y ↦ hfp_le1 (a, y))
    have hfq_int : Integrable (fun y ↦ fq (a, y)) (lam a) :=
      integrable_unit_of_measurable (μ := lam a)
        (hfq_m.comp measurable_prodMk_left) (fun y ↦ hfq_nn (a, y)) (fun y ↦ hfq_le1 (a, y))
    have hfp₁_int : Integrable (fun y ↦ fp₁ (a, y)) (lam a) :=
      integrable_unit_of_measurable (μ := lam a)
        (hfp₁_m.comp measurable_prodMk_left)
        (fun y ↦ hfp₁_nn (a, y)) (fun y ↦ (min_le_left _ _).trans (hfp_le1 (a, y)))
    have hfq₁_int : Integrable (fun y ↦ fq₁ (a, y)) (lam a) :=
      integrable_unit_of_measurable (μ := lam a)
        (hfq₁_m.comp measurable_prodMk_left)
        (fun y ↦ hfq₁_nn (a, y)) (fun y ↦ (min_le_left _ _).trans (hfq_le1 (a, y)))
    have hint_fp_u : ∫ y, fp (a, y) ∂(lam a) = 1 := by
      have h1 := hwd_real_unit a (fun y ↦ fp (a, y)) (hfp_m.comp measurable_prodMk_left)
        (fun y ↦ hfp_nn (a, y)) (fun y ↦ hfp_le1 (a, y)) Set.univ MeasurableSet.univ
      rw [setIntegral_univ] at h1
      rw [Set.preimage_univ, probReal_univ (μ := κ a)] at hfp_u
      linarith
    have hint_fq_u : ∫ y, fq (a, y) ∂(lam a) = 1 := by
      have h1 := hwd_real_unit a (fun y ↦ fq (a, y)) (hfq_m.comp measurable_prodMk_left)
        (fun y ↦ hfq_nn (a, y)) (fun y ↦ hfq_le1 (a, y)) Set.univ MeasurableSet.univ
      rw [setIntegral_univ] at h1
      rw [Set.preimage_univ, probReal_univ (μ := η a)] at hfq_u
      linarith
    have hmP_eq : mP a = ∫ y, fp₁ (a, y) ∂(lam a) := by
      have h1 := hwd_real_unit a (fun y ↦ fp₁ (a, y)) (hfp₁_m.comp measurable_prodMk_left)
        (fun y ↦ hfp₁_nn (a, y)) (fun y ↦ (min_le_left _ _).trans (hfp_le1 (a, y)))
        Set.univ MeasurableSet.univ
      rw [setIntegral_univ, measureReal_def, withDensity_apply _ MeasurableSet.univ,
        setLIntegral_univ] at h1; exact h1
    have hmQ_eq : mQ a = ∫ y, fq₁ (a, y) ∂(lam a) := by
      have h1 := hwd_real_unit a (fun y ↦ fq₁ (a, y)) (hfq₁_m.comp measurable_prodMk_left)
        (fun y ↦ hfq₁_nn (a, y)) (fun y ↦ (min_le_left _ _).trans (hfq_le1 (a, y)))
        Set.univ MeasurableSet.univ
      rw [setIntegral_univ, measureReal_def, withDensity_apply _ MeasurableSet.univ,
        setLIntegral_univ] at h1; exact h1
    have hdiff_P : (fun y ↦ fp (a, y) - fp₁ (a, y)) =
        (Prod.mk a ⁻¹' B₁).indicator (fun y ↦ fp (a, y) - Real.exp ε * fq (a, y)) := by
      ext y; by_cases hy : (a, y) ∈ B₁
      · have hlt : Real.exp ε * fq (a, y) < fp (a, y) := hy
        simp [hy, fp₁, min_eq_right hlt.le]
      · have hle : fp (a, y) ≤ Real.exp ε * fq (a, y) :=
          not_lt.mp (show ¬ (Real.exp ε * fq (a, y) < fp (a, y)) from hy)
        simp [hy, fp₁, min_eq_left hle]
    have hdiff_Q : (fun y ↦ fq (a, y) - fq₁ (a, y)) =
        (Prod.mk a ⁻¹' B₂).indicator (fun y ↦ fq (a, y) - Real.exp ε * fp (a, y)) := by
      ext y; by_cases hy : (a, y) ∈ B₂
      · have hlt : Real.exp ε * fp (a, y) < fq (a, y) := hy
        simp [hy, fq₁, min_eq_right hlt.le]
      · have hle : fq (a, y) ≤ Real.exp ε * fp (a, y) :=
          not_lt.mp (show ¬ (Real.exp ε * fp (a, y) < fq (a, y)) from hy)
        simp [hy, fq₁, min_eq_left hle]
    have h1mP : 1 - mP a ≤ δ := by
      have hsub : 1 - mP a = ∫ y, (fp (a, y) - fp₁ (a, y)) ∂(lam a) := by
        rw [integral_sub hfp_int hfp₁_int, hint_fp_u, hmP_eq]
      rw [hsub, hdiff_P, integral_indicator (measurable_prodMk_left hB₁_m),
        integral_sub (hfp_int.integrableOn (s := Prod.mk a ⁻¹' B₁))
          ((hfq_int.const_mul (Real.exp ε)).integrableOn (s := Prod.mk a ⁻¹' B₁)),
        integral_const_mul]
      have hB1_p := hwd_real_unit a (fun y ↦ fp (a, y)) (hfp_m.comp measurable_prodMk_left)
        (fun y ↦ hfp_nn (a, y)) (fun y ↦ hfp_le1 (a, y))
        (Prod.mk a ⁻¹' B₁) (measurable_prodMk_left hB₁_m)
      have hB1_q := hwd_real_unit a (fun y ↦ fq (a, y)) (hfq_m.comp measurable_prodMk_left)
        (fun y ↦ hfq_nn (a, y)) (fun y ↦ hfq_le1 (a, y))
        (Prod.mk a ⁻¹' B₁) (measurable_prodMk_left hB₁_m)
      have hdp := ((hκη a).approxIndistinguishableReal (measurable_prodMk_left (x := a) hB₁_m)).1
      rw [hB1_p] at hfp_b1
      rw [hB1_q] at hfq_b1
      rw [hfp_b1, hfq_b1]
      linarith
    have h1mQ : 1 - mQ a ≤ δ := by
      have hsub : 1 - mQ a = ∫ y, (fq (a, y) - fq₁ (a, y)) ∂(lam a) := by
        rw [integral_sub hfq_int hfq₁_int, hint_fq_u, hmQ_eq]
      rw [hsub, hdiff_Q, integral_indicator (measurable_prodMk_left hB₂_m),
        integral_sub (hfq_int.integrableOn (s := Prod.mk a ⁻¹' B₂))
          ((hfp_int.const_mul (Real.exp ε)).integrableOn (s := Prod.mk a ⁻¹' B₂)),
        integral_const_mul]
      have hB2_p := hwd_real_unit a (fun y ↦ fp (a, y)) (hfp_m.comp measurable_prodMk_left)
        (fun y ↦ hfp_nn (a, y)) (fun y ↦ hfp_le1 (a, y))
        (Prod.mk a ⁻¹' B₂) (measurable_prodMk_left hB₂_m)
      have hB2_q := hwd_real_unit a (fun y ↦ fq (a, y)) (hfq_m.comp measurable_prodMk_left)
        (fun y ↦ hfq_nn (a, y)) (fun y ↦ hfq_le1 (a, y))
        (Prod.mk a ⁻¹' B₂) (measurable_prodMk_left hB₂_m)
      have hdp := ((hκη a).symm.approxIndistinguishableReal (measurable_prodMk_left (x :=
        a) hB₂_m)).1
      rw [hB2_p] at hfp_b2
      rw [hB2_q] at hfq_b2
      rw [hfq_b2, hfp_b2]
      linarith
    exact ⟨by linarith, by linarith⟩
  have hG_props : ∀ a ∈ G,
      (∀ y, 0 ≤ fp_core (a, y) ∧ fp_core (a, y) ≤ fp (a, y)) ∧
      (∀ y, 0 ≤ fq_core (a, y) ∧ fq_core (a, y) ≤ fq (a, y)) ∧
      (∀ y, fp_core (a, y) ≤ Real.exp ε * fq_core (a, y)) ∧
      (∀ y, fq_core (a, y) ≤ Real.exp ε * fp_core (a, y)) ∧
      (∫⁻ y, ENNReal.ofReal (fp_core (a, y)) ∂(lam a) = ENNReal.ofReal (1 - δ)) ∧
      (∫⁻ y, ENNReal.ofReal (fq_core (a, y)) ∂(lam a) = ENNReal.ofReal (1 - δ)) := by
    intro a haG
    have _ := hlam_fin a
    have hmMin_ge : 1 - δ ≤ mMin a := le_min haG.1 haG.2
    have hmMin_pos : 0 < mMin a := h1δ_pos.trans_le hmMin_ge
    have hc_nn : 0 ≤ (1 - δ) / mMin a := div_nonneg h1δ_pos.le hmMin_pos.le
    have hc_le1 : (1 - δ) / mMin a ≤ 1 := (div_le_one hmMin_pos).mpr hmMin_ge
    have hfp₁_int : Integrable (fun y ↦ fp₁ (a, y)) (lam a) :=
      integrable_unit_of_measurable (μ := lam a)
        (hfp₁_m.comp measurable_prodMk_left)
        (fun y ↦ hfp₁_nn (a, y)) (fun y ↦ (min_le_left _ _).trans (hfp_le1 (a, y)))
    have hfq₁_int : Integrable (fun y ↦ fq₁ (a, y)) (lam a) :=
      integrable_unit_of_measurable (μ := lam a)
        (hfq₁_m.comp measurable_prodMk_left)
        (fun y ↦ hfq₁_nn (a, y)) (fun y ↦ (min_le_left _ _).trans (hfq_le1 (a, y)))
    have hmP_int : ∫ y, fp₁ (a, y) ∂(lam a) = mP a := by
      have hof := ofReal_integral_eq_lintegral_ofReal hfp₁_int
        (ae_of_all _ fun y ↦ hfp₁_nn (a, y))
      dsimp [mP]; rw [← hof, ENNReal.toReal_ofReal (integral_nonneg fun y ↦ hfp₁_nn (a, y))]
    have hmQ_int : ∫ y, fq₁ (a, y) ∂(lam a) = mQ a := by
      have hof := ofReal_integral_eq_lintegral_ofReal hfq₁_int
        (ae_of_all _ fun y ↦ hfq₁_nn (a, y))
      dsimp [mQ]; rw [← hof, ENNReal.toReal_ofReal (integral_nonneg fun y ↦ hfq₁_nn (a, y))]
    have hexp_neg_le1 : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hbranch : ∀ {u v : γ → ℝ} {mU mV : ℝ}
        (hu_int : Integrable u (lam a)) (hv_int : Integrable v (lam a))
        (hu_nn : ∀ y, 0 ≤ u y) (hv_nn : ∀ y, 0 ≤ v y)
        (huv : ∀ y, u y ≤ Real.exp ε * v y) (hvu : ∀ y, v y ≤ Real.exp ε * u y)
        (hmU : ∫ y, u y ∂(lam a) = mU) (hmV : ∫ y, v y ∂(lam a) = mV)
        (hmV_nn : 0 ≤ mV) (hVU : mV ≤ mU),
        let θ : ℝ := if mU ≤ Real.exp (-ε) * mV then 1
          else (mV - Real.exp (-ε) * mV) / (mU - Real.exp (-ε) * mV)
        let u' : γ → ℝ := fun y ↦ (1 - θ) * (Real.exp (-ε) * v y) + θ * u y
        (∀ y, 0 ≤ u' y ∧ u' y ≤ u y) ∧
        (∀ y, u' y ≤ Real.exp ε * v y) ∧
        (∀ y, v y ≤ Real.exp ε * u' y) ∧
        (∫ y, u' y ∂(lam a) = mV) := by
      intro u v mU mV hu_int hv_int hu_nn hv_nn huv hvu hmU hmV hmV_nn hVU θ u'
      have hlow_le : Real.exp (-ε) * mV ≤ mU := by nlinarith
      have hθ_b : 0 ≤ θ ∧ θ ≤ 1 ∧ (1 - θ) * (Real.exp (-ε) * mV) + θ * mU = mV := by
        dsimp [θ]; split_ifs with hle
        · have hm_eq : mU = Real.exp (-ε) * mV := le_antisymm hle hlow_le
          have hmV_eq : mV = mU := by nlinarith
          exact ⟨zero_le_one, le_rfl, by linarith⟩
        · have hden : 0 < mU - Real.exp (-ε) * mV := sub_pos.mpr (not_le.mp hle)
          have hnum : 0 ≤ mV - Real.exp (-ε) * mV := by nlinarith
          refine ⟨div_nonneg hnum hden.le, (div_le_one hden).mpr (by linarith), ?_⟩
          have hd : mU - Real.exp (-ε) * mV ≠ 0 := hden.ne'
          calc
            (1 - (mV - Real.exp (-ε) * mV) / (mU - Real.exp (-ε) * mV)) * (Real.exp (-ε) * mV) +
                (mV - Real.exp (-ε) * mV) / (mU - Real.exp (-ε) * mV) * mU
              = ((mU - Real.exp (-ε) * mV - (mV - Real.exp (-ε) * mV)) * (Real.exp (-ε) * mV) +
                  (mV - Real.exp (-ε) * mV) * mU) / (mU - Real.exp (-ε) * mV) := by
                  rw [one_sub_div hd, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
            _ = mV * (mU - Real.exp (-ε) * mV) / (mU - Real.exp (-ε) * mV) := by
                  congr 1; ring
            _ = mV := mul_div_cancel_right₀ mV hd
      rcases hθ_b with ⟨hθ0, hθ1, hθ_eq⟩
      have hlow_pt : ∀ y, Real.exp (-ε) * v y ≤ u y := fun y ↦ by
        calc
          Real.exp (-ε) * v y ≤ Real.exp (-ε) * (Real.exp ε * u y) :=
            mul_le_mul_of_nonneg_left (hvu y) (Real.exp_pos _).le
          _ = u y := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_, ?_⟩
      · dsimp [u']
        exact ⟨by positivity [hv_nn y, hu_nn y, sub_nonneg.mpr hθ1], by nlinarith [hlow_pt y]⟩
      · exact (show u' y ≤ u y by dsimp [u']; nlinarith [hlow_pt y]).trans (huv y)
      · have hge1 : Real.exp (-ε) * v y ≤ u' y := by dsimp [u']; nlinarith [hlow_pt y]
        calc
          v y = Real.exp ε * (Real.exp (-ε) * v y) := by
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
          _ ≤ Real.exp ε * u' y := mul_le_mul_of_nonneg_left hge1 (Real.exp_pos ε).le
      · dsimp [u']
        rw [integral_add (hv_int.const_mul _ |>.const_mul _) (hu_int.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul, hmV, hmU]
        exact hθ_eq
    have h2_bounds :
        (∀ y, 0 ≤ fp₂ (a, y) ∧ fp₂ (a, y) ≤ fp₁ (a, y)) ∧
        (∀ y, 0 ≤ fq₂ (a, y) ∧ fq₂ (a, y) ≤ fq₁ (a, y)) ∧
        (∀ y, fp₂ (a, y) ≤ Real.exp ε * fq₂ (a, y)) ∧
        (∀ y, fq₂ (a, y) ≤ Real.exp ε * fp₂ (a, y)) ∧
        (∫ y, fp₂ (a, y) ∂(lam a) = mMin a) ∧
        (∫ y, fq₂ (a, y) ∂(lam a) = mMin a) := by
      by_cases hQP : mQ a ≤ mP a
      · obtain ⟨hb, huv, hvu, hint⟩ := hbranch hfp₁_int hfq₁_int
          (fun y ↦ hfp₁_nn (a, y)) (fun y ↦ hfq₁_nn (a, y))
          (fun y ↦ hfp₁_le_exp_fq₁ (a, y)) (fun y ↦ hfq₁_le_exp_fp₁ (a, y))
          hmP_int hmQ_int ENNReal.toReal_nonneg hQP
        refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_, ?_, ?_⟩
        · simp only [fp₂, hQP, ↓reduceIte]; exact hb y
        · simp only [fq₂, hQP, ↓reduceIte]; exact ⟨hfq₁_nn (a, y), le_rfl⟩
        · simp only [fp₂, fq₂, hQP, ↓reduceIte]; exact huv y
        · simp only [fp₂, fq₂, hQP, ↓reduceIte]; exact hvu y
        · have hfp₂_eq : (fun y ↦ fp₂ (a, y)) = fun y ↦
              (1 - θP a) * (Real.exp (-ε) * fq₁ (a, y)) + θP a * fp₁ (a, y) :=
            funext fun y ↦ by simp only [fp₂, hQP, ↓reduceIte]
          rw [hfp₂_eq]; dsimp [mMin]; rw [hint, min_eq_right hQP]
        · have hfq₂_eq : (fun y ↦ fq₂ (a, y)) = fun y ↦ fq₁ (a, y) :=
            funext fun y ↦ by simp only [fq₂, hQP, ↓reduceIte]
          rw [hfq₂_eq]; dsimp [mMin]; rw [hmQ_int, min_eq_right hQP]
      · have hPQ : mP a ≤ mQ a := le_of_not_ge hQP
        obtain ⟨hb, huv, hvu, hint⟩ := hbranch hfq₁_int hfp₁_int
          (fun y ↦ hfq₁_nn (a, y)) (fun y ↦ hfp₁_nn (a, y))
          (fun y ↦ hfq₁_le_exp_fp₁ (a, y)) (fun y ↦ hfp₁_le_exp_fq₁ (a, y))
          hmQ_int hmP_int ENNReal.toReal_nonneg hPQ
        refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_, ?_, ?_⟩
        · simp only [fp₂, hQP, ↓reduceIte]; exact ⟨hfp₁_nn (a, y), le_rfl⟩
        · simp only [fq₂, hQP, ↓reduceIte]; exact hb y
        · simp only [fp₂, fq₂, hQP, ↓reduceIte]; exact hvu y
        · simp only [fp₂, fq₂, hQP, ↓reduceIte]; exact huv y
        · have hfp₂_eq : (fun y ↦ fp₂ (a, y)) = fun y ↦ fp₁ (a, y) :=
            funext fun y ↦ by simp only [fp₂, hQP, ↓reduceIte]
          rw [hfp₂_eq]; dsimp [mMin]; rw [hmP_int, min_eq_left hPQ]
        · have hfq₂_eq : (fun y ↦ fq₂ (a, y)) = fun y ↦
              (1 - θQ a) * (Real.exp (-ε) * fp₁ (a, y)) + θQ a * fq₁ (a, y) :=
            funext fun y ↦ by simp only [fq₂, hQP, ↓reduceIte]
          rw [hfq₂_eq]; dsimp [mMin]; rw [hint, min_eq_left hPQ]
    rcases h2_bounds with ⟨hfp₂_b, hfq₂_b, hfp₂_exp, hfq₂_exp, hint_fp₂, hint_fq₂⟩
    have hfp_core_int : Integrable (fun y ↦ fp_core (a, y)) (lam a) :=
      integrable_unit_of_measurable (μ := lam a)
        (hfp_core_m.comp measurable_prodMk_left)
        (fun y ↦ mul_nonneg hc_nn (hfp₂_b y).1)
        (fun y ↦ (mul_le_mul_of_nonneg_left ((hfp₂_b y).2.trans (min_le_left _ _)) hc_nn).trans
          (by nlinarith [hfp_le1 (a, y)]))
    have hfq_core_int : Integrable (fun y ↦ fq_core (a, y)) (lam a) :=
      integrable_unit_of_measurable (μ := lam a)
        (hfq_core_m.comp measurable_prodMk_left)
        (fun y ↦ mul_nonneg hc_nn (hfq₂_b y).1)
        (fun y ↦ (mul_le_mul_of_nonneg_left ((hfq₂_b y).2.trans (min_le_left _ _)) hc_nn).trans
          (by nlinarith [hfq_le1 (a, y)]))
    refine ⟨fun y ↦ ⟨mul_nonneg hc_nn (hfp₂_b y).1,
        (mul_le_mul_of_nonneg_left ((hfp₂_b y).2.trans (min_le_left _ _)) hc_nn).trans
          (by nlinarith [hfp_nn (a, y)])⟩,
      fun y ↦ ⟨mul_nonneg hc_nn (hfq₂_b y).1,
        (mul_le_mul_of_nonneg_left ((hfq₂_b y).2.trans (min_le_left _ _)) hc_nn).trans
          (by nlinarith [hfq_nn (a, y)])⟩,
      fun y ↦ by dsimp [fp_core, fq_core]; have :=
        mul_le_mul_of_nonneg_left (hfp₂_exp y) hc_nn; linarith,
      fun y ↦ by dsimp [fp_core, fq_core]; have :=
        mul_le_mul_of_nonneg_left (hfq₂_exp y) hc_nn; linarith,
      ?_, ?_⟩
    · rw [← ofReal_integral_eq_lintegral_ofReal hfp_core_int
        (ae_of_all _ fun y ↦ mul_nonneg hc_nn (hfp₂_b y).1)]
      congr 1; dsimp [fp_core]; rw [integral_const_mul,
        hint_fp₂]; exact div_mul_cancel₀ _ hmMin_pos.ne'
    · rw [← ofReal_integral_eq_lintegral_ofReal hfq_core_int
        (ae_of_all _ fun y ↦ mul_nonneg hc_nn (hfq₂_b y).1)]
      congr 1; dsimp [fq_core]; rw [integral_const_mul,
        hint_fq₂]; exact div_mul_cancel₀ _ hmMin_pos.ne'
  let κ₀ : α → Measure γ := fun a ↦
    if a ∈ G then
      ENNReal.ofReal (1 / (1 - δ)) •
        (lam a).withDensity (fun y ↦ ENNReal.ofReal (fp_core (a, y)))
    else κ a
  let η₀ : α → Measure γ := fun a ↦
    if a ∈ G then
      ENNReal.ofReal (1 / (1 - δ)) •
        (lam a).withDensity (fun y ↦ ENNReal.ofReal (fq_core (a, y)))
    else κ a
  have hmeas_core : ∀ (g : α × γ → ℝ), Measurable g →
      Measurable fun a ↦
        ENNReal.ofReal (1 / (1 - δ)) •
          (lam a).withDensity (fun y ↦ ENNReal.ofReal (g (a, y))) := by
    intro g hg_m
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, withDensity_apply _ hB,
      ← lintegral_indicator hB]
    have hkern : Measurable fun a ↦
        ∫⁻ y, B.indicator (fun y ↦ ENNReal.ofReal (g (a, y))) y ∂(lam a) := by
      have heq :
          (fun a ↦ ∫⁻ y, B.indicator (fun y ↦ ENNReal.ofReal (g (a, y))) y ∂(lam a)) =
            fun a ↦ ∫⁻ y, (Set.univ ×ˢ B).indicator
              (fun z ↦ ENNReal.ofReal (g z)) (a, y) ∂(lam a) := by
        ext a; refine lintegral_congr fun y ↦ ?_; by_cases hy : y ∈ B <;> simp [hy]
      have hm_ind_u : Measurable
          (Function.uncurry fun a y ↦
            (Set.univ ×ˢ B).indicator (fun z ↦ ENNReal.ofReal (g z)) (a, y)) :=
        (ENNReal.measurable_ofReal.comp hg_m).indicator (MeasurableSet.univ.prod hB)
      rw [heq]
      exact hm_ind_u.lintegral_kernel_prod_right (κ := L)
    exact hkern.const_mul _
  have hκ₀_m : Measurable κ₀ := Measurable.ite hG_m (hmeas_core fp_core hfp_core_m) hκm
  have hη₀_m : Measurable η₀ := Measurable.ite hG_m (hmeas_core fq_core hfq_core_m) hκm
  have hκ₀_prob : ∀ a, IsProbabilityMeasure (κ₀ a) := fun a ↦ by
    by_cases haG : a ∈ G
    · refine ⟨?_⟩
      simp only [κ₀, haG, ↓reduceIte, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, (hG_props a haG).2.2.2.2.1]
      rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel h1δ_pos.ne', ENNReal.ofReal_one]
    · simp only [κ₀, haG, ↓reduceIte]; exact hκp a
  have hη₀_prob : ∀ a, IsProbabilityMeasure (η₀ a) := fun a ↦ by
    by_cases haG : a ∈ G
    · refine ⟨?_⟩
      simp only [η₀, haG, ↓reduceIte, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, (hG_props a haG).2.2.2.2.2]
      rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel h1δ_pos.ne', ENNReal.ofReal_one]
    · simp only [η₀, haG, ↓reduceIte]; exact hκp a
  have hκ₀η₀_ind : ∀ a, IsApproxIndistinguishable ε 0 (κ₀ a) (η₀ a) := by
    intro a
    have _ := hκ₀_prob a; have _ := hη₀_prob a
    by_cases haG : a ∈ G
    · rw [isApproxIndistinguishable_iff_forall]
      intro B hB
      simp only [κ₀, η₀, haG, ↓reduceIte, measureReal_def, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (1 - δ))]
      have hwd_le : ∀ (g₁ g₂ : α × γ → ℝ), Measurable g₁ → Measurable g₂ →
          (∀ y, g₁ (a, y) ≤ Real.exp ε * g₂ (a, y)) →
          (∫⁻ y, ENNReal.ofReal (g₂ (a, y)) ∂(lam a) = ENNReal.ofReal (1 - δ)) →
          ((lam a).withDensity (fun y ↦ ENNReal.ofReal (g₁ (a, y)))).real B ≤
            Real.exp ε * ((lam a).withDensity (fun y ↦ ENNReal.ofReal (g₂ (a, y)))).real B := by
        intro g₁ g₂ _ hg₂_m hpt htot₂
        have hfin₂ : IsFiniteMeasure ((lam a).withDensity (fun y ↦ ENNReal.ofReal (g₂ (a, y)))) :=
          ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, htot₂]
              exact ENNReal.ofReal_lt_top⟩
        have henn :
            (lam a).withDensity (fun y ↦ ENNReal.ofReal (g₁ (a, y))) B ≤
              ENNReal.ofReal (Real.exp ε) *
                (lam a).withDensity (fun y ↦ ENNReal.ofReal (g₂ (a, y))) B := by
          rw [withDensity_apply _ hB, withDensity_apply _ hB]
          calc
            ∫⁻ y in B, ENNReal.ofReal (g₁ (a, y)) ∂(lam a)
              ≤ ∫⁻ y in B, ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (g₂ (a, y)) ∂(lam a) :=
                setLIntegral_mono' hB fun y _ ↦ by
                  rw [← ENNReal.ofReal_mul (Real.exp_pos ε).le]
                  exact ENNReal.ofReal_le_ofReal (hpt y)
            _ = ENNReal.ofReal (Real.exp ε) * ∫⁻ y in B, ENNReal.ofReal (g₂ (a, y)) ∂(lam a) :=
                lintegral_const_mul _
                  (ENNReal.measurable_ofReal.comp (hg₂_m.comp measurable_prodMk_left))
        have htr := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ B)) henn
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos ε).le] at htr
      have h1 := hwd_le fp_core fq_core hfp_core_m hfq_core_m
        (hG_props a haG).2.2.1 (hG_props a haG).2.2.2.2.2
      have h2 := hwd_le fq_core fp_core hfq_core_m hfp_core_m
        (hG_props a haG).2.2.2.1 (hG_props a haG).2.2.2.2.1
      have hc0 : (0 : ℝ) ≤ 1 / (1 - δ) := by positivity
      refine ⟨?_, ?_⟩
      · calc
          (1 / (1 - δ)) *
              ((lam a).withDensity (fun y ↦ ENNReal.ofReal (fp_core (a, y)))).real B
            ≤ (1 / (1 - δ)) * (Real.exp ε *
                ((lam a).withDensity (fun y ↦ ENNReal.ofReal (fq_core (a, y)))).real B) :=
              mul_le_mul_of_nonneg_left h1 hc0
          _ = Real.exp ε * ((1 / (1 - δ)) *
                ((lam a).withDensity (fun y ↦ ENNReal.ofReal (fq_core (a, y)))).real B) + 0 := by
              ring
      · calc
          (1 / (1 - δ)) *
              ((lam a).withDensity (fun y ↦ ENNReal.ofReal (fq_core (a, y)))).real B
            ≤ (1 / (1 - δ)) * (Real.exp ε *
                ((lam a).withDensity (fun y ↦ ENNReal.ofReal (fp_core (a, y)))).real B) :=
              mul_le_mul_of_nonneg_left h2 hc0
          _ = Real.exp ε * ((1 / (1 - δ)) *
                ((lam a).withDensity (fun y ↦ ENNReal.ofReal (fp_core (a, y)))).real B) + 0 := by
              ring
    · simp only [κ₀, η₀, haG, ↓reduceIte]
      exact isApproxIndistinguishable_refl (κ a) hε le_rfl
  refine ⟨κ₀, η₀, hκ₀_m, hη₀_m, hκ₀_prob, hη₀_prob, hκ₀η₀_ind, ?_, ?_⟩
  · intro m
    refine (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl : P ≤ M)) ?_
    filter_upwards [hM_G,
      h_ae_mass_match fp hfp_m P_1 hwd_P1 κ hκm hκp rfl Set.univ MeasurableSet.univ,
      h_ae_mass_match fp hfp_m P_1 hwd_P1 κ hκm hκp rfl (S m) (hS m)] with a haG hfp_u hSm
    have _ := hlam_fin a
    have _ := hκp a
    let Bm : Set γ := Prod.mk a ⁻¹' S m
    have hBm : MeasurableSet Bm := measurable_prodMk_left (hS m)
    have hfp_int : Integrable (fun y ↦ fp (a, y)) (lam a) :=
      integrable_unit_of_measurable (μ := lam a) (hfp_m.comp measurable_prodMk_left)
        (fun y ↦ hfp_nn (a, y)) (fun y ↦ hfp_le1 (a, y))
    have hcore_int : Integrable (fun y ↦ fp_core (a, y)) (lam a) :=
      integrable_unit_of_measurable (μ := lam a) (hfp_core_m.comp measurable_prodMk_left)
        (fun y ↦ ((hG_props a haG).1 y).1)
        (fun y ↦ (((hG_props a haG).1 y).2).trans (hfp_le1 (a, y)))
    have hwd_fp_Sm := hwd_real_unit a (fun y ↦ fp (a, y)) (hfp_m.comp measurable_prodMk_left)
      (fun y ↦ hfp_nn (a, y)) (fun y ↦ hfp_le1 (a, y)) Bm hBm
    have hwd_core_Sm := hwd_real_unit a (fun y ↦ fp_core (a, y))
      (hfp_core_m.comp measurable_prodMk_left)
      (fun y ↦ ((hG_props a haG).1 y).1)
      (fun y ↦ (((hG_props a haG).1 y).2).trans (hfp_le1 (a, y))) Bm hBm
    have hwd_fp_u : ∫ y, fp (a, y) ∂(lam a) = 1 := by
      have h1 := hwd_real_unit a (fun y ↦ fp (a, y)) (hfp_m.comp measurable_prodMk_left)
        (fun y ↦ hfp_nn (a, y)) (fun y ↦ hfp_le1 (a, y)) Set.univ MeasurableSet.univ
      rw [setIntegral_univ] at h1
      rw [Set.preimage_univ, probReal_univ (μ := κ a)] at hfp_u
      linarith
    have hwd_core_u : ∫ y, fp_core (a, y) ∂(lam a) = 1 - δ := by
      have hof := ofReal_integral_eq_lintegral_ofReal hcore_int
        (ae_of_all _ fun y ↦ ((hG_props a haG).1 y).1)
      rw [(hG_props a haG).2.2.2.2.1] at hof
      exact (ENNReal.ofReal_eq_ofReal_iff
        (integral_nonneg fun y ↦ ((hG_props a haG).1 y).1) h1δ_pos.le).mp hof
    have hrem_le : ∫ y in Bm, (fp (a, y) - fp_core (a, y)) ∂(lam a) ≤ δ := by
      calc
        ∫ y in Bm, (fp (a, y) - fp_core (a, y)) ∂(lam a)
          ≤ ∫ y, (fp (a, y) - fp_core (a, y)) ∂(lam a) :=
            setIntegral_le_integral (hfp_int.sub hcore_int)
              (ae_of_all _ fun y ↦ sub_nonneg.mpr ((hG_props a haG).1 y).2)
        _ = (∫ y, fp (a, y) ∂(lam a)) - ∫ y, fp_core (a, y) ∂(lam a) :=
          integral_sub hfp_int hcore_int
        _ = δ := by linarith
    have hκ₀_Sm : (1 - δ) * (κ₀ a).real Bm = ∫ y in Bm, fp_core (a, y) ∂(lam a) := by
      simp only [κ₀, haG, ↓reduceIte, measureReal_def, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (1 - δ))]
      rw [← measureReal_def, hwd_core_Sm, ← mul_assoc, mul_one_div_cancel h1δ_pos.ne', one_mul]
    have hsub_int : Integrable (fun y ↦ fp (a, y) - fp_core (a, y)) (lam a) :=
      hfp_int.sub hcore_int
    have hsplit : ∫ y in Bm, fp (a, y) ∂(lam a) =
        (∫ y in Bm, fp_core (a, y) ∂(lam a)) +
          ∫ y in Bm, (fp (a, y) - fp_core (a, y)) ∂(lam a) := by
      rw [← integral_add (hcore_int.integrableOn (s := Bm)) (hsub_int.integrableOn (s := Bm))]
      exact setIntegral_congr_fun hBm fun y _ ↦ by ring
    change ((lam a).withDensity fun y ↦ ENNReal.ofReal (fp (a, y))).real Bm = (κ a).real Bm at hSm
    rw [hwd_fp_Sm] at hSm
    linarith
  · intro m
    refine (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl : Q ≤ M)) ?_
    filter_upwards [hM_G,
      h_ae_mass_match fq hfq_m P_2 hwd_P2 η hηm hηp rfl (S m) (hS m)] with a haG hSm
    have _ := hlam_fin a
    let Bm : Set γ := Prod.mk a ⁻¹' S m
    have hBm : MeasurableSet Bm := measurable_prodMk_left (hS m)
    have hfq_int : Integrable (fun y ↦ fq (a, y)) (lam a) :=
      integrable_unit_of_measurable (μ := lam a) (hfq_m.comp measurable_prodMk_left)
        (fun y ↦ hfq_nn (a, y)) (fun y ↦ hfq_le1 (a, y))
    have hcore_int : Integrable (fun y ↦ fq_core (a, y)) (lam a) :=
      integrable_unit_of_measurable (μ := lam a) (hfq_core_m.comp measurable_prodMk_left)
        (fun y ↦ ((hG_props a haG).2.1 y).1)
        (fun y ↦ (((hG_props a haG).2.1 y).2).trans (hfq_le1 (a, y)))
    have hwd_fq_Sm := hwd_real_unit a (fun y ↦ fq (a, y)) (hfq_m.comp measurable_prodMk_left)
      (fun y ↦ hfq_nn (a, y)) (fun y ↦ hfq_le1 (a, y)) Bm hBm
    have hwd_core_Sm := hwd_real_unit a (fun y ↦ fq_core (a, y))
      (hfq_core_m.comp measurable_prodMk_left)
      (fun y ↦ ((hG_props a haG).2.1 y).1)
      (fun y ↦ (((hG_props a haG).2.1 y).2).trans (hfq_le1 (a, y))) Bm hBm
    have hη₀_Sm : (1 - δ) * (η₀ a).real Bm = ∫ y in Bm, fq_core (a, y) ∂(lam a) := by
      simp only [η₀, haG, ↓reduceIte, measureReal_def, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (1 - δ))]
      rw [← measureReal_def, hwd_core_Sm, ← mul_assoc, mul_one_div_cancel h1δ_pos.ne', one_mul]
    have hle_int := setIntegral_mono_on (hcore_int.integrableOn (s := Bm))
      (hfq_int.integrableOn (s := Bm)) hBm (fun y _ ↦ ((hG_props a haG).2.1 y).2)
    change ((lam a).withDensity fun y ↦ ENNReal.ofReal (fq (a, y))).real Bm = (η a).real Bm at hSm
    rw [hwd_fq_Sm] at hSm
    linarith

private lemma measurable_finSnoc_pair {Y : Type*} [MeasurableSpace Y] (k : ℕ) :
    Measurable (fun p : (Fin k → Y) × Y ↦
      (Fin.snoc (α := fun _ : Fin (k + 1) ↦ Y) p.1 p.2 : Fin (k + 1) → Y)) := by
  refine measurable_pi_iff.mpr fun r ↦ ?_
  refine Fin.lastCases ?_ ?_ r
  · simp only [Fin.snoc_last]; exact measurable_snd
  · intro j; simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst

private lemma composeAdaptiveK_real_eq_integral {Z Y : Type*} [MeasurableSpace Y] {n : ℕ}
    (k : ℕ) (K : (j : ℕ) → (Fin n → Z) → (Fin j → Y) → Measure Y)
    (hKm : ∀ j < k + 1, ∀ D, Measurable (K j D))
    (hProb : ∀ j < k + 1, ∀ D prev, IsProbabilityMeasure (K j D prev))
    (D : Fin n → Z) {E : Set (Fin (k + 1) → Y)} (hE : MeasurableSet E) :
    (composeAdaptiveK (k + 1) K D).real E =
      ∫ prev : Fin k → Y,
        (K k D prev).real (Prod.mk prev ⁻¹'
          {p : (Fin k → Y) × Y |
            (Fin.snoc (α := fun _ : Fin (k + 1) ↦ Y) p.1 p.2) ∈ E})
        ∂(composeAdaptiveK k K D) := by
  have _ := isProbabilityMeasure_composeAdaptiveK k K
    (fun j hj ↦ hKm j (Nat.lt_succ_of_lt hj))
    (fun j hj ↦ hProb j (Nat.lt_succ_of_lt hj)) D
  let snocPair : (Fin k → Y) × Y → (Fin (k + 1) → Y) :=
    fun p ↦ Fin.snoc (α := fun _ : Fin (k + 1) ↦ Y) p.1 p.2
  have hsnoc_m := measurable_finSnoc_pair (Y := Y) k
  have hm_prod := measurable_map_prodMk_kernel (hKm k (Nat.lt_succ_self k) D)
    (fun prev ↦ by have _ := hProb k (Nat.lt_succ_self k) D prev; infer_instance)
  have hmap_eq :
      composeAdaptiveK (k + 1) K D =
        ((composeAdaptiveK k K D).bind fun prev ↦ (K k D prev).map (Prod.mk prev)).map
          snocPair := by
    change composeAdaptiveOrders (fun _ ↦ Y) (k + 1) K D =
      ((composeAdaptiveOrders (fun _ ↦ Y) k K D).bind
        fun prev ↦ (K k D prev).map (Prod.mk prev)).map snocPair
    rw [composeAdaptiveOrders_succ,
      Measure.map_bind hm_prod.aemeasurable hsnoc_m.aemeasurable]
    congr 1; funext prev; rw [Measure.map_map hsnoc_m measurable_prodMk_left]; rfl
  rw [hmap_eq, measureReal_def, Measure.map_apply hsnoc_m hE, ← measureReal_def,
    measureReal_bind_prodMk_eq_integral (hKm k (Nat.lt_succ_self k) D)
      (hProb k (Nat.lt_succ_self k) D) (hsnoc_m hE)]
  rfl

private def boolKernelToFin1 {Y : Type*} [MeasurableSpace Y]
    (K₀ : (j : ℕ) → Bool → (Fin j → Y) → Measure Y)
    (j : ℕ) (v : Fin 1 → Bool) (prev : Fin j → Y) : Measure Y :=
  K₀ j (v 0) prev

private theorem composeAdaptiveK_approx_coupling_countable
    {Z Y : Type*} [MeasurableSpace Y] {n : ℕ} (k : ℕ)
    (K : (j : ℕ) → (Fin n → Z) → (Fin j → Y) → Measure Y)
    {ε δ : ℝ}
    (hKm : ∀ j < k, ∀ D, Measurable (K j D))
    (hProb : ∀ j < k, ∀ D prev, IsProbabilityMeasure (K j D prev))
    (hDP : ∀ j < k, ∀ prev, IsApproxDPMechanism (fun D ↦ K j D prev) ε δ)
    (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {D D' : Fin n → Z} (hAdj : AdjacentDatasets D D')
    (E : ℕ → Set (Fin k → Y)) (hE : ∀ m, MeasurableSet (E m)) :
    ∃ K₀ : (j : ℕ) → Bool → (Fin j → Y) → Measure Y,
      (∀ j < k, ∀ b, Measurable (K₀ j b)) ∧
      (∀ j < k, ∀ b prev, IsProbabilityMeasure (K₀ j b prev)) ∧
      (∀ j < k, ∀ prev, IsApproxIndistinguishable ε 0 (K₀ j true prev) (K₀ j false prev)) ∧
      (∀ m : ℕ,
        (composeAdaptiveK k K D).real (E m) ≤
          (1 - δ) ^ k *
            (composeAdaptiveK k (boolKernelToFin1 K₀) (fun _ : Fin 1 ↦ true)).real (E m) +
            (1 - (1 - δ) ^ k)) ∧
      (∀ m : ℕ,
        (1 - δ) ^ k *
          (composeAdaptiveK k (boolKernelToFin1 K₀) (fun _ : Fin 1 ↦ false)).real (E m) ≤
          (composeAdaptiveK k K D').real (E m)) := by
  induction k with
  | zero =>
    refine ⟨fun _ _ _ ↦ 0,
      fun _ hj ↦ absurd hj (Nat.not_lt_zero _),
      fun _ hj ↦ absurd hj (Nat.not_lt_zero _),
      fun _ hj ↦ absurd hj (Nat.not_lt_zero _),
      fun m ↦ ?_, fun m ↦ ?_⟩
    · have heq : composeAdaptiveK 0 K D =
          composeAdaptiveK 0 (boolKernelToFin1 (fun _ _ _ ↦ (0 : Measure Y)))
            (fun _ : Fin 1 ↦ true) := rfl
      simp [heq]
    · have heq : composeAdaptiveK 0 K D' =
          composeAdaptiveK 0 (boolKernelToFin1 (fun _ _ _ ↦ (0 : Measure Y)))
            (fun _ : Fin 1 ↦ false) := rfl
      simp [heq]
  | succ k ih =>
    have hKm_k : ∀ j < k, ∀ D₀, Measurable (K j D₀) := fun j hj ↦ hKm j (Nat.lt_succ_of_lt hj)
    have hProb_k : ∀ j < k, ∀ D₀ prev, IsProbabilityMeasure (K j D₀ prev) :=
      fun j hj ↦ hProb j (Nat.lt_succ_of_lt hj)
    have hDP_k : ∀ j < k, ∀ prev, IsApproxDPMechanism (fun D₀ ↦ K j D₀ prev) ε δ :=
      fun j hj ↦ hDP j (Nat.lt_succ_of_lt hj)
    have _ := isProbabilityMeasure_composeAdaptiveK k K hKm_k hProb_k D
    have _ := isProbabilityMeasure_composeAdaptiveK k K hKm_k hProb_k D'
    let S : ℕ → Set ((Fin k → Y) × Y) := fun m ↦
      {p | (Fin.snoc (α := fun _ : Fin (k + 1) ↦ Y) p.1 p.2) ∈ E m}
    have hS : ∀ m, MeasurableSet (S m) := fun m ↦ (measurable_finSnoc_pair (Y := Y) k) (hE m)
    obtain ⟨κ₀, η₀, hκ₀_m, hη₀_m, hκ₀_p, hη₀_p, hκ₀η₀_ind, hae_stepP, hae_stepQ⟩ :=
      single_step_approx_coupling_countable
        (P := composeAdaptiveK k K D) (Q := composeAdaptiveK k K D')
        (hKm k (Nat.lt_succ_self k) D) (hKm k (Nat.lt_succ_self k) D')
        (hProb k (Nat.lt_succ_self k) D) (hProb k (Nat.lt_succ_self k) D')
        hε hδ0 hδ1
        (fun prev ↦ ((isDifferentiallyPrivate_iff _ _ _).mp
          ((isApproxDPMechanism_iff _ _ _).mp (hDP k (Nat.lt_succ_self k) prev))) D D' hAdj)
        S hS
    let f₀ : ℕ → (Fin k → Y) → ℝ := fun m prev ↦ (κ₀ prev).real (Prod.mk prev ⁻¹' S m)
    let g₀ : ℕ → (Fin k → Y) → ℝ := fun m prev ↦ (η₀ prev).real (Prod.mk prev ⁻¹' S m)
    have hf₀_m : ∀ m, Measurable (f₀ m) := fun m ↦
      (measurable_prodMk_left_kernel hκ₀_m
        (fun prev ↦ by have _ := hκ₀_p prev; infer_instance) (hS m)).ennreal_toReal
    have hg₀_m : ∀ m, Measurable (g₀ m) := fun m ↦
      (measurable_prodMk_left_kernel hη₀_m
        (fun prev ↦ by have _ := hη₀_p prev; infer_instance) (hS m)).ennreal_toReal
    let levelSet₄ : ℕ × ℕ × ℕ × Bool → Set (Fin k → Y) := fun idx ↦
      if idx.2.2.2 then {prev | (idx.2.2.1 : ℝ) / (2 : ℝ) ^ idx.2.1 ≤ f₀ idx.1 prev}
      else {prev | (idx.2.2.1 : ℝ) / (2 : ℝ) ^ idx.2.1 ≤ g₀ idx.1 prev}
    let A_seq : ℕ → Set (Fin k → Y) := fun c ↦
      match Encodable.decode (α := ℕ × ℕ × ℕ × Bool) c with
      | some idx => levelSet₄ idx
      | none => ∅
    have hA_seq : ∀ c, MeasurableSet (A_seq c) := fun c ↦ by
      dsimp [A_seq]
      cases Encodable.decode (α := ℕ × ℕ × ℕ × Bool) c with
      | none => exact MeasurableSet.empty
      | some idx =>
        dsimp [levelSet₄]; split_ifs
        · exact measurableSet_le measurable_const (hf₀_m idx.1)
        · exact measurableSet_le measurable_const (hg₀_m idx.1)
    obtain ⟨K₀_init, hK₀_m, hK₀_p, hK₀_ind, hIH_P, hIH_Q⟩ := ih hKm_k hProb_k hDP_k A_seq hA_seq
    let K₀ : (j : ℕ) → Bool → (Fin j → Y) → Measure Y := fun j b prev ↦
      if hj : j = k then (if b then κ₀ else η₀) (hj ▸ prev) else K₀_init j b prev
    have hK₀_all_m : ∀ j < k + 1, ∀ b, Measurable (K₀ j b) := fun j hj b ↦ by
      by_cases hjk : j = k
      · subst hjk
        have h_eq : K₀ j b = fun prev ↦ (if b then κ₀ else η₀) prev := by
          funext prev; dsimp [K₀]
          exact dite_eq_left rfl
        rw [h_eq]; cases b <;> assumption
      · dsimp [K₀]; simp only [hjk, ↓reduceDIte]; exact hK₀_m j (by omega) b
    have hK₀_all_p : ∀ j < k + 1, ∀ b prev, IsProbabilityMeasure (K₀ j b prev) :=
      fun j hj b prev ↦ by
      by_cases hjk : j = k
      · subst hjk
        have h_eq : K₀ j b prev = (if b then κ₀ else η₀) prev := by
          dsimp [K₀]; exact dite_eq_left rfl
        rw [h_eq]; cases b
        · exact hη₀_p prev
        · exact hκ₀_p prev
      · dsimp [K₀]; simp only [hjk, ↓reduceDIte]; exact hK₀_p j (by omega) b prev
    have hK₀_all_ind : ∀ j < k + 1, ∀ prev,
        IsApproxIndistinguishable ε 0 (K₀ j true prev) (K₀ j false prev) := fun j hj prev ↦ by
      by_cases hjk : j = k
      · subst hjk
        have h_eq1 : K₀ j true prev = κ₀ prev := by
          dsimp [K₀]; exact dite_eq_left rfl
        have h_eq2 : K₀ j false prev = η₀ prev := by
          dsimp [K₀]; exact dite_eq_left rfl
        rw [h_eq1, h_eq2]; exact hκ₀η₀_ind prev
      · dsimp [K₀]; simp only [hjk, ↓reduceDIte]; exact hK₀_ind j (by omega) prev
    have hinit_eq : ∀ b : Bool,
        composeAdaptiveK k (boolKernelToFin1 K₀) (fun _ : Fin 1 ↦ b) =
          composeAdaptiveK k (boolKernelToFin1 K₀_init) (fun _ : Fin 1 ↦ b) := by
      intro b
      suffices hgen : ∀ r ≤ k,
          composeAdaptiveOrders (fun _ ↦ Y) r (boolKernelToFin1 K₀) (fun _ : Fin 1 ↦ b) =
            composeAdaptiveOrders (fun _ ↦ Y) r (boolKernelToFin1 K₀_init) (fun _ : Fin 1 ↦ b)
        from hgen k le_rfl
      intro r hr
      induction r with
      | zero => rfl
      | succ r ihr =>
        rw [composeAdaptiveOrders_succ, composeAdaptiveOrders_succ, ihr (by omega)]
        congr 1; funext prev; have hrk : r ≠ k := by omega
        dsimp [boolKernelToFin1, K₀]; simp [hrk]
    have _ := isProbabilityMeasure_composeAdaptiveK k (boolKernelToFin1 K₀_init)
      (fun j hj v ↦ hK₀_m j hj (v 0)) (fun j hj v prev ↦ hK₀_p j hj (v 0) prev)
      (fun _ : Fin 1 ↦ true)
    have _ := isProbabilityMeasure_composeAdaptiveK k (boolKernelToFin1 K₀_init)
      (fun j hj v ↦ hK₀_m j hj (v 0)) (fun j hj v prev ↦ hK₀_p j hj (v 0) prev)
      (fun _ : Fin 1 ↦ false)
    have h1δ_pow_nn : 0 ≤ (1 - δ) ^ k := pow_nonneg (sub_nonneg.mpr hδ1.le) k
    refine ⟨K₀, hK₀_all_m, hK₀_all_p, hK₀_all_ind, ?_, ?_⟩
    · intro m
      let f : (Fin k → Y) → ℝ := fun prev ↦ (K k D prev).real (Prod.mk prev ⁻¹' S m)
      have hf_m : Measurable f :=
        (measurable_prodMk_left_kernel (hKm k (Nat.lt_succ_self k) D)
          (fun prev ↦ by have _ := hProb k (Nat.lt_succ_self k) D prev; infer_instance)
          (hS m)).ennreal_toReal
      have hf_le1 : ∀ prev, f prev ≤ 1 := fun prev ↦ by
        have _ := hProb k (Nat.lt_succ_self k) D prev
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      have hf₀_le1 : ∀ prev, f₀ m prev ≤ 1 := fun prev ↦ by
        have _ := hκ₀_p prev
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      have hf_int := integrable_unit_of_measurable (μ := composeAdaptiveK k K D)
        hf_m (fun _ ↦ measureReal_nonneg) hf_le1
      have hf₀_int := integrable_unit_of_measurable (μ := composeAdaptiveK k K D)
        (hf₀_m m) (fun _ ↦ measureReal_nonneg) hf₀_le1
      have hdyad_P := integral_le_of_dyadic_upper (hf₀_m m) (fun _ ↦ measureReal_nonneg) hf₀_le1
        h1δ_pow_nn fun N r ↦ by
          have hdec := hIH_P (Encodable.encode (m, N, r, true))
          have hA_eq : A_seq (Encodable.encode (m, N, r, true)) =
              {prev | (r : ℝ) / (2 : ℝ) ^ N ≤ f₀ m prev} := by
            simp [A_seq, levelSet₄]
          rwa [hA_eq] at hdec
      have hstep_int :
          ∫ prev, f prev ∂(composeAdaptiveK k K D) ≤
            (1 - δ) * (∫ prev, f₀ m prev ∂(composeAdaptiveK k K D)) + δ := by
        calc
          ∫ prev, f prev ∂(composeAdaptiveK k K D)
            ≤ ∫ prev, ((1 - δ) * f₀ m prev + δ) ∂(composeAdaptiveK k K D) :=
              integral_mono_ae hf_int ((hf₀_int.const_mul (1 - δ)).add (integrable_const δ))
                (hae_stepP m)
          _ = (1 - δ) * (∫ prev, f₀ m prev ∂(composeAdaptiveK k K D)) + δ := by
              rw [integral_add (hf₀_int.const_mul (1 - δ)) (integrable_const δ),
                integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
      rw [composeAdaptiveK_real_eq_integral k K hKm hProb D (hE m),
        composeAdaptiveK_real_eq_integral k (boolKernelToFin1 K₀)
          (fun j hj v ↦ hK₀_all_m j hj (v 0)) (fun j hj v prev ↦ hK₀_all_p j hj (v 0) prev)
          (fun _ : Fin 1 ↦ true) (hE m),
        hinit_eq true]
      have h_rhs_eq :
          (∫ prev, (boolKernelToFin1 K₀ k (fun _ : Fin 1 ↦ true) prev).real
              (Prod.mk prev ⁻¹' S m)
              ∂(composeAdaptiveK k (boolKernelToFin1 K₀_init) (fun _ : Fin 1 ↦ true))) =
            ∫ prev, f₀ m prev
              ∂(composeAdaptiveK k (boolKernelToFin1 K₀_init) (fun _ : Fin 1 ↦ true)) :=
        integral_congr_ae
          (ae_of_all _ fun prev ↦ by dsimp [boolKernelToFin1, K₀, f₀]; simp)
      change ∫ prev, f prev ∂(composeAdaptiveK k K D) ≤
        (1 - δ) ^ (k + 1) *
            (∫ prev, (boolKernelToFin1 K₀ k (fun _ : Fin 1 ↦ true) prev).real
              (Prod.mk prev ⁻¹' S m)
              ∂(composeAdaptiveK k (boolKernelToFin1 K₀_init) (fun _ : Fin 1 ↦ true))) +
          (1 - (1 - δ) ^ (k + 1))
      rw [h_rhs_eq, pow_succ']; nlinarith
    · intro m
      let g : (Fin k → Y) → ℝ := fun prev ↦ (K k D' prev).real (Prod.mk prev ⁻¹' S m)
      have hg_m : Measurable g :=
        (measurable_prodMk_left_kernel (hKm k (Nat.lt_succ_self k) D')
          (fun prev ↦ by have _ := hProb k (Nat.lt_succ_self k) D' prev; infer_instance)
          (hS m)).ennreal_toReal
      have hg_le1 : ∀ prev, g prev ≤ 1 := fun prev ↦ by
        have _ := hProb k (Nat.lt_succ_self k) D' prev
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      have hg₀_le1 : ∀ prev, g₀ m prev ≤ 1 := fun prev ↦ by
        have _ := hη₀_p prev
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      have hg_int := integrable_unit_of_measurable (μ := composeAdaptiveK k K D')
        hg_m (fun _ ↦ measureReal_nonneg) hg_le1
      have hg₀_int := integrable_unit_of_measurable (μ := composeAdaptiveK k K D')
        (hg₀_m m) (fun _ ↦ measureReal_nonneg) hg₀_le1
      have hdyad_Q := integral_ge_of_dyadic_lower (hg₀_m m) (fun _ ↦ measureReal_nonneg) hg₀_le1
        h1δ_pow_nn fun N r ↦ by
          have hdec := hIH_Q (Encodable.encode (m, N, r, false))
          have hA_eq : A_seq (Encodable.encode (m, N, r, false)) =
              {prev | (r : ℝ) / (2 : ℝ) ^ N ≤ g₀ m prev} := by
            simp [A_seq, levelSet₄]
          rwa [hA_eq] at hdec
      have hstep_int :
          (1 - δ) * (∫ prev, g₀ m prev ∂(composeAdaptiveK k K D')) ≤
            ∫ prev, g prev ∂(composeAdaptiveK k K D') := by
        calc
          (1 - δ) * (∫ prev, g₀ m prev ∂(composeAdaptiveK k K D'))
            = ∫ prev, ((1 - δ) * g₀ m prev) ∂(composeAdaptiveK k K D') :=
              (integral_const_mul (1 - δ) _).symm
          _ ≤ ∫ prev, g prev ∂(composeAdaptiveK k K D') :=
              integral_mono_ae (hg₀_int.const_mul (1 - δ)) hg_int (hae_stepQ m)
      rw [composeAdaptiveK_real_eq_integral k K hKm hProb D' (hE m),
        composeAdaptiveK_real_eq_integral k (boolKernelToFin1 K₀)
          (fun j hj v ↦ hK₀_all_m j hj (v 0)) (fun j hj v prev ↦ hK₀_all_p j hj (v 0) prev)
          (fun _ : Fin 1 ↦ false) (hE m),
        hinit_eq false]
      have h_lhs_eq :
          (∫ prev, (boolKernelToFin1 K₀ k (fun _ : Fin 1 ↦ false) prev).real
              (Prod.mk prev ⁻¹' S m)
              ∂(composeAdaptiveK k (boolKernelToFin1 K₀_init) (fun _ : Fin 1 ↦ false))) =
            ∫ prev, g₀ m prev
              ∂(composeAdaptiveK k (boolKernelToFin1 K₀_init) (fun _ : Fin 1 ↦ false)) :=
        integral_congr_ae
          (ae_of_all _ fun prev ↦ by dsimp [boolKernelToFin1, K₀, g₀]; simp)
      change (1 - δ) ^ (k + 1) *
            (∫ prev, (boolKernelToFin1 K₀ k (fun _ : Fin 1 ↦ false) prev).real
              (Prod.mk prev ⁻¹' S m)
              ∂(composeAdaptiveK k (boolKernelToFin1 K₀_init) (fun _ : Fin 1 ↦ false))) ≤
          ∫ prev, g prev ∂(composeAdaptiveK k K D')
      rw [h_lhs_eq, pow_succ']; nlinarith

/-- **Adaptive Advanced Composition Theorem for Approximate Differential Privacy**
(Dwork–Rothblum–Vadhan 2010; Dwork–Roth 2014, Theorem 3.20; Bhattacharjee and Tandon 2024,
Section 3.1, `main.tex:228`):
if `k` adaptive measurable probability kernels `K_0, ..., K_{k-1}` each satisfy
`(ε, δ)`-differential privacy (`0 ≤ ε`, `0 ≤ δ`) conditioned on the realized history, then for
every `0 < δ' ≤ 1`, their `k`-fold sequential adaptive composition `composeAdaptiveK k K`
satisfies `(orderCurateEps k ε δ', orderCurateDelta k δ δ')`-differential privacy, where
`orderCurateEps k ε δ' = k * ε² + √(2 * log(1 / δ') * k * ε²)` and
`orderCurateDelta k δ δ' = δ' + k * δ`. -/
theorem adaptive_approxDP_advanced_composition
    {Z Y : Type*} [MeasurableSpace Y] {n : ℕ} (k : ℕ)
    (K : (j : ℕ) → (Fin n → Z) → (Fin j → Y) → Measure Y)
    {ε δ δ' : ℝ}
    (hKm : ∀ j < k, ∀ D, Measurable (K j D))
    (hProb : ∀ j < k, ∀ D prev, IsProbabilityMeasure (K j D prev))
    (hDP : ∀ j < k, ∀ prev, IsApproxDPMechanism (fun D ↦ K j D prev) ε δ)
    (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 1) :
    IsApproxDPMechanism (composeAdaptiveK k K)
      (orderCurateEps (k : ℝ) ε δ') (orderCurateDelta (k : ℝ) δ δ') := by
  rw [isApproxDPMechanism_iff, isDifferentiallyPrivate_iff]
  intro D D' hAdj
  have _ := isProbabilityMeasure_composeAdaptiveK k K hKm hProb D
  have _ := isProbabilityMeasure_composeAdaptiveK k K hKm hProb D'
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 : composeAdaptiveK 0 K D = composeAdaptiveK 0 K D' := rfl
    rw [h0]
    exact (isApproxIndistinguishable_zero_zero_refl _).mono
      (orderCurateEps_nonneg (Nat.cast_nonneg 0))
      (orderCurateDelta_nonneg (Nat.cast_nonneg 0) hδ0 hδ'0.le)
  · rcases le_or_gt 1 δ with hδ1 | hδ1
    · have hbeta1 : 1 ≤ orderCurateDelta (k : ℝ) δ δ' := by
        rw [orderCurateDelta_def]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith
      exact isApproxIndistinguishable_of_one_le_beta hbeta1
    · rw [isApproxIndistinguishable_iff_forall]
      intro E hE
      have hone_side :
          ∀ {S S' : Fin n → Z}, AdjacentDatasets S S' →
            (composeAdaptiveK k K S).real E ≤
              Real.exp (orderCurateEps (k : ℝ) ε δ') * (composeAdaptiveK k K S').real E +
                orderCurateDelta (k : ℝ) δ δ' := by
        intro S S' hAdjS
        have _ := isProbabilityMeasure_composeAdaptiveK k K hKm hProb S
        have _ := isProbabilityMeasure_composeAdaptiveK k K hKm hProb S'
        obtain ⟨K₀, hK₀_m, hK₀_p, hK₀_ind, hP_bound, hQ_bound⟩ :=
          composeAdaptiveK_approx_coupling_countable k K hKm hProb hDP hε hδ0 hδ1 hAdjS
            (fun _ ↦ E) (fun _ ↦ hE)
        have hK₀_pure :
            ∀ j < k, ∀ prev,
              IsPureDPMechanism (fun v : Fin 1 → Bool ↦ boolKernelToFin1 K₀ j v prev) ε := by
          intro j hj prev
          rw [isPureDPMechanism_iff, isDifferentiallyPrivate_iff]
          intro v v' _
          cases hb : v 0 <;> cases hb' : v' 0
          · have _ := hK₀_p j hj false prev
            simp [boolKernelToFin1, hb, hb',
              isApproxIndistinguishable_refl (K₀ j false prev) hε le_rfl]
          · simpa [boolKernelToFin1, hb, hb'] using (hK₀_ind j hj prev).symm
          · simpa [boolKernelToFin1, hb, hb'] using hK₀_ind j hj prev
          · have _ := hK₀_p j hj true prev
            simp [boolKernelToFin1, hb, hb',
              isApproxIndistinguishable_refl (K₀ j true prev) hε le_rfl]
        have hpure_adv :=
          adaptive_pureDP_advanced_composition (Z := Bool) (n := 1) k (boolKernelToFin1 K₀)
            (fun j hj v ↦ hK₀_m j hj (v 0))
            (fun j hj v prev ↦ hK₀_p j hj (v 0) prev)
            hK₀_pure hε hδ'0 hδ'1
        have hadj_bool : AdjacentDatasets (fun _ : Fin 1 ↦ true) (fun _ : Fin 1 ↦ false) := by
          rw [adjacentDatasets_iff]
          exact ⟨0, fun i hi ↦ absurd (Subsingleton.elim i 0) hi⟩
        have hpure_E :=
          (((isDifferentiallyPrivate_iff _ _ _).mp
            ((isApproxDPMechanism_iff _ _ _).mp hpure_adv))
            (fun _ : Fin 1 ↦ true) (fun _ : Fin 1 ↦ false) hadj_bool
            |>.approxIndistinguishableReal hE).1
        have h1δ_nn : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1.le
        have hpow_nn : 0 ≤ (1 - δ) ^ k := pow_nonneg h1δ_nn k
        have hpow_le1 : (1 - δ) ^ k ≤ 1 := pow_le_one₀ h1δ_nn (by linarith)
        have hbern : 1 - (1 - δ) ^ k ≤ (k : ℝ) * δ := by
          linarith [one_sub_mul_le_one_sub_pow hδ1.le k]
        have hP0 := hP_bound 0
        have hQ0 := hQ_bound 0
        rw [orderCurateDelta_def]
        have hmul1 := mul_le_mul_of_nonneg_left hpure_E hpow_nn
        have hmul2 := mul_le_mul_of_nonneg_left hQ0
          (Real.exp_pos (orderCurateEps (k : ℝ) ε δ')).le
        have hmul3 : (1 - δ) ^ k * δ' ≤ δ' := by nlinarith
        linarith
      exact ⟨hone_side hAdj, hone_side hAdj.symm⟩

end AdaptiveApproxAdvanced

end

end Papers.arxiv_2409_19060
