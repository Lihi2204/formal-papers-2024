module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David J. Aldous and Shi Feng,
"Markov chains and mappings of distributions on compact spaces", arXiv:2404.01348 (v1),
https://arxiv.org/abs/2404.01348v1. Original paper copyright (c) 2024 David J. Aldous and Shi Feng,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2404_01348.CaseKEqTwo
public import Papers.arxiv_2404_01348.Stationarity

/-!
# Classification of Invariant Distributions on $[0,1]$ for $k = 2$

This module formalizes Section 5 (Theorem `\ref{P:0122}`, Lemma `\ref{L:0122}`, and Lemma
`\ref{L:0123}`) of David J. Aldous and Shi Feng, *Markov chains and mappings of distributions on
compact spaces* (`arXiv:2404.01348v1`): on the unit interval $S = [0,1]$ (`unitInterval`), the
only probability distributions invariant under $\pi_{2,2}$ (and hence, by Theorem `\ref{P:k=2}`,
under $\pi_{1,2}$) are the Dirac masses $\delta_s$ and the uniform two-point distributions
$\delta_{s_1, s_2} = \frac{1}{2}(\delta_{s_1} + \delta_{s_2})$.

## Main declarations

- `Papers.arxiv_2404_01348.no_invariant_finTwo_one_zero_mem_support_measure_zero`: Lemma
  `\ref{L:0122}`, showing no $\pi_{2,2}$-invariant distribution on $[0,1]$ has
  $0 \in \mathrm{supp}(\theta)$ and $\theta(\{0\}) = 0$.
- `Papers.arxiv_2404_01348.eq_twoPointMeasure_zero_one_of_invariant_finTwo_one`: Lemma
  `\ref{L:0123}`, showing any $\pi_{2,2}$-invariant distribution on $[0,1]$ with
  $\theta(\{0\}) > 0$ and $\theta(\{1\}) > 0$ equals $\delta_{0,1}$.
- `eq_twoPointMeasure_zero_one_of_invariant_finTwo_one_of_zero_one_mem_support`:
  equivalent assertion that $\delta_{0,1}$ is the unique $\pi_{2,2}$-invariant distribution on
  $[0,1]$ whose support contains both $0$ and $1$.
- `Papers.arxiv_2404_01348.eq_dirac_or_twoPointMeasure_of_invariant_finTwo_one_unitInterval`:
  Theorem `\ref{P:0122}`, classifying all $\pi_{2,2}$-invariant distributions on $[0,1]$.
- `Papers.arxiv_2404_01348.eq_dirac_or_twoPointMeasure_of_invariant_finTwo_zero_unitInterval`:
  corollary classifying all $\pi_{1,2}$-invariant distributions on $[0,1]$.

## Source correspondence

`main.tex` (Section 5):
- Lines 476–484: Theorem `\ref{P:0122}` and the equivalent assertion for $\{0, 1\} \subseteq
  \mathrm{supp}(\theta)$.
- Lines 486–529: Lemma `\ref{L:0122}` and Equation `\eqref{F2F}`.
- Lines 533–567: Lemma `\ref{L:0123}` and Equations `\eqref{quadr}`, `\eqref{ttt1}`, `\eqref{ttt2}`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter ProbabilityTheory unitInterval
open scoped ENNReal NNReal ProbabilityTheory unitInterval

namespace Papers.arxiv_2404_01348

section UnitIntervalHelpers

private noncomputable def halfUnit : unitInterval := ⟨1 / 2, by norm_num⟩

private lemma halfUnit_val : (halfUnit : ℝ) = 1 / 2 := rfl

private lemma zero_lt_halfUnit : (0 : unitInterval) < halfUnit := by
  change (0 : ℝ) < 1 / 2
  norm_num

private lemma halfUnit_lt_one : halfUnit < (1 : unitInterval) := by
  change (1 / 2 : ℝ) < 1
  norm_num

private lemma unitInterval_zero_val : ((0 : unitInterval) : ℝ) = 0 := rfl

private lemma unitInterval_one_val : ((1 : unitInterval) : ℝ) = 1 := rfl

private lemma unitInterval_dist_eq (x y : unitInterval) :
    dist x y = |(x : ℝ) - (y : ℝ)| := by
  rw [Subtype.dist_eq, Real.dist_eq]

private lemma unitInterval_dist_zero (y : unitInterval) :
    dist (0 : unitInterval) y = (y : ℝ) := by
  simp [unitInterval_dist_eq, abs_of_nonneg y.2.1]

private lemma prod_measure_eval_finTwo_I (θ : Measure unitInterval) [IsProbabilityMeasure θ]
    {A : Set (unitInterval × unitInterval)} (hA : MeasurableSet A) :
    (Measure.pi fun _ : Fin 2 ↦ θ) {y : Fin 2 → unitInterval | (y 0, y 1) ∈ A} =
      (θ.prod θ) A := by
  let e : (Fin 2 → unitInterval) ≃ᵐ unitInterval × unitInterval := MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin 2 ↦ θ) (θ.prod θ) :=
    measurePreserving_finTwoArrow θ
  rw [← hmp.measure_preimage hA.nullMeasurableSet]
  rfl

private def reflectUnit : unitInterval ≃ᵢ unitInterval where
  toEquiv :=
    { toFun := fun x ↦ ⟨1 - (x : ℝ), by linarith [x.2.1, x.2.2], by linarith [x.2.1, x.2.2]⟩
      invFun := fun x ↦ ⟨1 - (x : ℝ), by linarith [x.2.1, x.2.2], by linarith [x.2.1, x.2.2]⟩
      left_inv := fun x ↦ by ext; dsimp; ring
      right_inv := fun x ↦ by ext; dsimp; ring }
  isometry_toFun := by
    intro x y
    rw [edist_dist, edist_dist, unitInterval_dist_eq, unitInterval_dist_eq]
    dsimp
    have heq : |(1 - (x : ℝ)) - (1 - (y : ℝ))| = |(x : ℝ) - (y : ℝ)| := by
      rw [show (1 - (x : ℝ)) - (1 - (y : ℝ)) = -((x : ℝ) - (y : ℝ)) by ring, abs_neg]
    rw [heq]

private lemma reflectUnit_val (x : unitInterval) :
    (reflectUnit x : ℝ) = 1 - (x : ℝ) := rfl

private lemma reflectUnit_involutive (x : unitInterval) :
    reflectUnit (reflectUnit x) = x := by
  ext
  simp [reflectUnit_val]

private lemma reflectUnit_zero : reflectUnit (0 : unitInterval) = 1 := by
  ext; simp [reflectUnit_val]

private lemma reflectUnit_one : reflectUnit (1 : unitInterval) = 0 := by
  ext; simp [reflectUnit_val]

private lemma reflectUnit_half : reflectUnit halfUnit = halfUnit := by
  ext; simp [reflectUnit_val, halfUnit_val]; norm_num

private lemma invariant_map_isometryEquiv {S : Type*} [PseudoMetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    (θ : Measure S) [IsProbabilityMeasure θ] {k : ℕ} (j : Fin k) (ι : S ≃ᵢ S)
    (hθ : (nearestOrderKernel θ j).Invariant θ) :
    (nearestOrderKernel (θ.map ι) j).Invariant (θ.map ι) := by
  have hι_meas : Measurable ι := ι.continuous.measurable
  rw [Kernel.Invariant]
  ext A hA
  rw [Measure.bind_apply hA (nearestOrderKernel (θ.map ι) j).aemeasurable,
    lintegral_map ((nearestOrderKernel (θ.map ι) j).measurable_coe hA) hι_meas]
  simp_rw [← map_nearestOrderKernel_isometryEquiv θ j ι, Measure.map_apply hι_meas hA]
  rw [← Measure.bind_apply (hA.preimage hι_meas) (nearestOrderKernel θ j).aemeasurable, hθ.def]

private lemma measure_pos_of_mem_support {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {x : X} (hx : x ∈ μ.support) {U : Set X} (hU : IsOpen U) (hxU : x ∈ U) :
    0 < μ U := by
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero] at h0
  have hnot : x ∉ μ.support :=
    Measure.notMem_support_iff.mpr
      (Filter.eventually_smallSets.mpr ⟨U, hU.mem_nhds hxU, fun V hVU ↦ measure_mono_null hVU h0⟩)
  exact hnot hx

private lemma mem_support_map_of_continuous {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure X} {f : X → Y}
    (hf_cont : Continuous f) (hf_meas : Measurable f) {x : X} (hx : x ∈ μ.support) :
    f x ∈ (μ.map f).support := by
  by_contra hnot
  obtain ⟨U, hU_nhds, hU_zero⟩ := Filter.eventually_smallSets.mp
    (Measure.notMem_support_iff.mp hnot)
  obtain ⟨V, hV_sub, hV_open, hfxV⟩ := mem_nhds_iff.mp hU_nhds
  have hV_pos : 0 < (μ.map f) V := by
    rw [Measure.map_apply hf_meas hV_open.measurableSet]
    exact measure_pos_of_mem_support hx (hV_open.preimage hf_cont) hfxV
  exact hV_pos.ne' (hU_zero V hV_sub)

private def dyadicBand (n : ℕ) : Set unitInterval :=
  {t : unitInterval | (2 / 3 : ℝ) ^ (n + 1) < (t : ℝ) ∧ (t : ℝ) ≤ (2 / 3 : ℝ) ^ n}

private lemma mem_iUnion_dyadicBand {t : unitInterval} (ht : 0 < (t : ℝ)) :
    t ∈ ⋃ n : ℕ, dyadicBand n := by
  classical
  have hlim : Tendsto (fun k : ℕ ↦ (2 / 3 : ℝ) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hev : ∀ᶠ k : ℕ in atTop, (2 / 3 : ℝ) ^ k < (t : ℝ) :=
    (tendsto_order.mp hlim).2 (t : ℝ) ht
  obtain ⟨K, hK⟩ := hev.exists
  have hex : ∃ k : ℕ, (2 / 3 : ℝ) ^ k < (t : ℝ) := ⟨K, hK⟩
  let m := Nat.find hex
  have hm : (2 / 3 : ℝ) ^ m < (t : ℝ) := Nat.find_spec hex
  have hm_ne : m ≠ 0 := by
    intro hm0
    have h1 : (1 : ℝ) < (t : ℝ) := by simpa [m, hm0] using hm
    linarith [t.2.2]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  rw [hn] at hm
  refine Set.mem_iUnion.mpr ⟨n, hm, ?_⟩
  by_contra hgt
  push Not at hgt
  have hn_lt : n < m := by omega
  exact Nat.find_min hex hn_lt hgt

private lemma dyadicBand_prod_subset (n : ℕ) :
    dyadicBand n ×ˢ dyadicBand n ⊆
      {p : unitInterval × unitInterval |
        (p.1 : ℝ) < 2 * (p.2 : ℝ) ∧ (p.2 : ℝ) < 2 * (p.1 : ℝ)} := by
  rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  have hr : 0 < (2 / 3 : ℝ) ^ n := pow_pos (by norm_num) n
  have hpow : (2 / 3 : ℝ) ^ (n + 1) = (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ n := by
    rw [pow_succ']
  rw [hpow] at hx1 hy1
  exact ⟨by linarith, by linarith⟩

private lemma measure_eq_zero_of_prod_ratio_null (θ : Measure unitInterval)
    [IsProbabilityMeasure θ] {B : Set unitInterval}
    (hB_pos : ∀ t ∈ B, 0 < (t : ℝ))
    (hnull : (θ.prod θ) {p : unitInterval × unitInterval |
      p.1 ∈ B ∧ p.2 ∈ B ∧ (p.1 : ℝ) < 2 * (p.2 : ℝ) ∧ (p.2 : ℝ) < 2 * (p.1 : ℝ)} = 0) :
    θ B = 0 := by
  have hsub : B ⊆ ⋃ n : ℕ, B ∩ dyadicBand n := by
    intro t ht
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (mem_iUnion_dyadicBand (hB_pos t ht))
    exact Set.mem_iUnion.mpr ⟨n, ht, hn⟩
  refine measure_mono_null hsub (measure_iUnion_null fun n ↦ ?_)
  have hprod_sub : (B ∩ dyadicBand n) ×ˢ (B ∩ dyadicBand n) ⊆
      {p : unitInterval × unitInterval |
        p.1 ∈ B ∧ p.2 ∈ B ∧ (p.1 : ℝ) < 2 * (p.2 : ℝ) ∧ (p.2 : ℝ) < 2 * (p.1 : ℝ)} := by
    rintro ⟨x, y⟩ ⟨⟨hxB, hxJ⟩, ⟨hyB, hyJ⟩⟩
    obtain ⟨h1, h2⟩ := dyadicBand_prod_subset n ⟨hxJ, hyJ⟩
    exact ⟨hxB, hyB, h1, h2⟩
  have hsq : θ (B ∩ dyadicBand n) * θ (B ∩ dyadicBand n) = 0 := by
    rw [← Measure.prod_prod]
    exact measure_mono_null hprod_sub hnull
  exact mul_self_eq_zero.mp hsq

private lemma two_mul_le_sum_of_abs_le {s a b : ℝ} (hab : a < b) (habs : |s - a| ≤ |s - b|) :
    2 * s ≤ a + b := by
  rcases le_total s a with hsa | has
  · have h1 : |s - a| = -(s - a) := abs_of_nonpos (sub_nonpos.mpr hsa)
    have h2 : |s - b| = -(s - b) := abs_of_nonpos (sub_nonpos.mpr (hsa.trans hab.le))
    linarith
  · rcases le_total s b with hsb | hbs
    · have h1 : |s - a| = s - a := abs_of_nonneg (sub_nonneg.mpr has)
      have h2 : |s - b| = -(s - b) := abs_of_nonpos (sub_nonpos.mpr hsb)
      linarith
    · have h1 : |s - a| = s - a := abs_of_nonneg (sub_nonneg.mpr has)
      have h2 : |s - b| = s - b := abs_of_nonneg (sub_nonneg.mpr hbs)
      linarith

private lemma nthNearest_finTwo_zero_le_iff_cases (s x : unitInterval) (y : Fin 2 → unitInterval) :
    nthNearest (0 : Fin 2) s y ≤ x →
      (y 0 ≤ x ∧ y 1 ≤ x) ∨
      (y 0 ≤ x ∧ 2 * (s : ℝ) ≤ (x : ℝ) + (y 1 : ℝ)) ∨
      (y 1 ≤ x ∧ 2 * (s : ℝ) ≤ (x : ℝ) + (y 0 : ℝ)) := by
  rw [nthNearest_finTwo_zero]
  split_ifs with hd
  · intro hy0
    rcases le_total (y 1) x with hy1 | hx1
    · exact Or.inl ⟨hy0, hy1⟩
    · rcases eq_or_lt_of_le hx1 with rfl | hlt
      · exact Or.inl ⟨hy0, le_rfl⟩
      · have hab : (y 0 : ℝ) < (y 1 : ℝ) := lt_of_le_of_lt hy0 hlt
        rw [unitInterval_dist_eq, unitInterval_dist_eq] at hd
        have hsum : 2 * (s : ℝ) ≤ (y 0 : ℝ) + (y 1 : ℝ) := two_mul_le_sum_of_abs_le hab hd
        exact Or.inr (Or.inl ⟨hy0, by linarith [show (y 0 : ℝ) ≤ (x : ℝ) from hy0]⟩)
  · intro hy1
    have hd' : dist s (y 1) < dist s (y 0) := lt_of_not_ge hd
    rcases le_total (y 0) x with hy0 | hx0
    · exact Or.inl ⟨hy0, hy1⟩
    · rcases eq_or_lt_of_le hx0 with rfl | hlt
      · exact Or.inl ⟨le_rfl, hy1⟩
      · have hab : (y 1 : ℝ) < (y 0 : ℝ) := lt_of_le_of_lt hy1 hlt
        rw [unitInterval_dist_eq, unitInterval_dist_eq] at hd'
        have hsum : 2 * (s : ℝ) ≤ (y 1 : ℝ) + (y 0 : ℝ) := two_mul_le_sum_of_abs_le hab hd'.le
        exact Or.inr (Or.inr ⟨hy1, by linarith [show (y 1 : ℝ) ≤ (x : ℝ) from hy1]⟩)

end UnitIntervalHelpers

section LemmaL0122

/-- **Lemma `\ref{L:0122}` (Section 5)**: There is no $\pi_{2,2}$-invariant probability
distribution $\theta$ on $[0,1]$ whose support contains $0$ and which assigns zero weight
to $\{0\}$. -/
theorem no_invariant_finTwo_one_zero_mem_support_measure_zero (θ : Measure unitInterval)
    [IsProbabilityMeasure θ]
    (hinv : (nearestOrderKernel θ (1 : Fin 2)).Invariant θ)
    (h0_supp : (0 : unitInterval) ∈ θ.support)
    (h0_zero : θ {0} = 0) : False := by
  have hinv0 : (nearestOrderKernel θ (0 : Fin 2)).Invariant θ :=
    (nearestOrderKernel_finTwo_zero_invariant_iff_one θ).mpr hinv
  have hquad : ∀ x : unitInterval, θ.real (Set.Iic x) ≤
      (θ.real (Set.Iic x)) ^ 2 + 2 * θ.real (Set.Iic x) *
        (θ.prod θ).real
          {p : unitInterval × unitInterval | 2 * (p.1 : ℝ) ≤ (x : ℝ) + (p.2 : ℝ)} := by
    intro x
    let W_x : Set (unitInterval × unitInterval) :=
      {p : unitInterval × unitInterval | 2 * (p.1 : ℝ) ≤ (x : ℝ) + (p.2 : ℝ)}
    have hm_Wx : MeasurableSet W_x :=
      measurableSet_le
        (measurable_const.mul (continuous_subtype_val.measurable.comp measurable_fst))
        (measurable_const.add (continuous_subtype_val.measurable.comp measurable_snd))
    have hstep : ∀ s : unitInterval,
        (Measure.pi fun _ : Fin 2 ↦ θ) {y : Fin 2 → unitInterval | nthNearest (0 : Fin 2) s y ≤ x} ≤
          θ (Set.Iic x) * θ (Set.Iic x) +
            2 * (θ (Set.Iic x) * θ {z : unitInterval | 2 * (s : ℝ) ≤ (x : ℝ) + (z : ℝ)}) := by
      intro s
      let B_s : Set unitInterval := {z : unitInterval | 2 * (s : ℝ) ≤ (x : ℝ) + (z : ℝ)}
      have hBs_meas : MeasurableSet B_s :=
        measurableSet_le measurable_const (measurable_const.add continuous_subtype_val.measurable)
      let E₁ : Set (unitInterval × unitInterval) := Set.Iic x ×ˢ Set.Iic x
      let E₂ : Set (unitInterval × unitInterval) := Set.Iic x ×ˢ B_s
      let E₃ : Set (unitInterval × unitInterval) := B_s ×ˢ Set.Iic x
      have hmE₁ : MeasurableSet E₁ := measurableSet_Iic.prod measurableSet_Iic
      have hmE₂ : MeasurableSet E₂ := measurableSet_Iic.prod hBs_meas
      have hmE₃ : MeasurableSet E₃ := hBs_meas.prod measurableSet_Iic
      have hsub : {y : Fin 2 → unitInterval | nthNearest (0 : Fin 2) s y ≤ x} ⊆
          {y : Fin 2 → unitInterval | (y 0, y 1) ∈ E₁ ∪ E₂ ∪ E₃} := by
        intro y hy
        rcases nthNearest_finTwo_zero_le_iff_cases s x y hy with h1 | h2 | h3
        · exact Or.inl (Or.inl ⟨h1.1, h1.2⟩)
        · exact Or.inl (Or.inr ⟨h2.1, h2.2⟩)
        · exact Or.inr ⟨h3.2, h3.1⟩
      calc
        (Measure.pi fun _ : Fin 2 ↦ θ) {y | nthNearest (0 : Fin 2) s y ≤ x}
          ≤ (Measure.pi fun _ : Fin 2 ↦ θ) {y | (y 0, y 1) ∈ E₁ ∪ E₂ ∪ E₃} :=
              measure_mono hsub
        _ = (θ.prod θ) (E₁ ∪ E₂ ∪ E₃) :=
              prod_measure_eval_finTwo_I θ ((hmE₁.union hmE₂).union hmE₃)
        _ ≤ (θ.prod θ) (E₁ ∪ E₂) + (θ.prod θ) E₃ := measure_union_le _ _
        _ ≤ (θ.prod θ) E₁ + (θ.prod θ) E₂ + (θ.prod θ) E₃ :=
              add_le_add_left (measure_union_le _ _) _
        _ = θ (Set.Iic x) * θ (Set.Iic x) +
              (θ (Set.Iic x) * θ B_s + θ B_s * θ (Set.Iic x)) := by
              rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, add_assoc]
        _ = θ (Set.Iic x) * θ (Set.Iic x) + 2 * (θ (Set.Iic x) * θ B_s) := by
              rw [mul_comm (θ B_s) (θ (Set.Iic x)), ← two_mul]
    have hlint : θ (Set.Iic x) ≤
        θ (Set.Iic x) * θ (Set.Iic x) + 2 * θ (Set.Iic x) * (θ.prod θ) W_x := by
      have hinv_x : θ (Set.Iic x) = (nearestOrderKernel θ (0 : Fin 2) ∘ₘ θ) (Set.Iic x) :=
        hinv0.def.symm ▸ rfl
      have hm_s : Measurable (fun s : unitInterval ↦
          θ {z : unitInterval | 2 * (s : ℝ) ≤ (x : ℝ) + (z : ℝ)}) := by
        change Measurable (fun s : unitInterval ↦ θ {z : unitInterval | (s, z) ∈ W_x})
        exact measurable_measure_prodMk_left hm_Wx
      conv_lhs => rw [hinv_x, comp_nearestOrderKernel_apply θ θ (0 : Fin 2) measurableSet_Iic]
      calc
        ∫⁻ s, (Measure.pi fun _ : Fin 2 ↦ θ) {y | nthNearest (0 : Fin 2) s y ∈ Set.Iic x} ∂θ
          ≤ ∫⁻ s, (θ (Set.Iic x) * θ (Set.Iic x) +
              2 * (θ (Set.Iic x) * θ {z | 2 * (s : ℝ) ≤ (x : ℝ) + (z : ℝ)})) ∂θ :=
              lintegral_mono hstep
        _ = (∫⁻ _s, θ (Set.Iic x) * θ (Set.Iic x) ∂θ) +
              ∫⁻ s, (2 * θ (Set.Iic x)) * θ {z | 2 * (s : ℝ) ≤ (x : ℝ) + (z : ℝ)} ∂θ := by
              rw [lintegral_add_left measurable_const]
              congr 1
              refine lintegral_congr fun s ↦ ?_
              rw [mul_assoc]
        _ = θ (Set.Iic x) * θ (Set.Iic x) +
              (2 * θ (Set.Iic x)) * ∫⁻ s, θ {z | 2 * (s : ℝ) ≤ (x : ℝ) + (z : ℝ)} ∂θ := by
              rw [lintegral_const, measure_univ, mul_one, lintegral_const_mul _ hm_s]
        _ = θ (Set.Iic x) * θ (Set.Iic x) + 2 * θ (Set.Iic x) * (θ.prod θ) W_x := by
              rw [Measure.prod_apply hm_Wx]
              rfl
    have htr := ENNReal.toReal_mono (by finiteness) hlint
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofNat, ← sq] at htr
    simpa [Measure.real, W_x] using htr
  let seq : ℕ → unitInterval := fun n ↦
    ⟨1 / ((n : ℝ) + 2), by positivity, by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact div_le_one_of_le₀ h1 (by positivity)⟩
  have hseq_pos : ∀ n : ℕ, 0 < (seq n : ℝ) := fun n ↦ by
    change 0 < 1 / ((n : ℝ) + 2)
    positivity
  have hseq_lim : Tendsto (fun n : ℕ ↦ (seq n : ℝ)) atTop (nhds 0) := by
    change Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (nhds 0)
    refine tendsto_const_nhds.div_atTop ?_
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hF_pos : ∀ n : ℕ, 0 < θ.real (Set.Iic (seq n)) := by
    intro n
    have h0_mem : (0 : unitInterval) ∈ Set.Iio (seq n) := by
      change (0 : ℝ) < (seq n : ℝ)
      exact hseq_pos n
    have hpos_io : 0 < θ (Set.Iio (seq n)) :=
      measure_pos_of_mem_support h0_supp isOpen_Iio h0_mem
    have hpos_ic : 0 < θ (Set.Iic (seq n)) :=
      hpos_io.trans_le (measure_mono Set.Iio_subset_Iic_self)
    exact ENNReal.toReal_pos hpos_ic.ne' (measure_ne_top θ _)
  have hF_lim : Tendsto (fun n : ℕ ↦ θ.real (Set.Iic (seq n))) atTop (nhds 0) := by
    have hanti : Antitone (fun n : ℕ ↦ Set.Iic (seq n)) := by
      intro m n hmn
      refine Set.Iic_subset_Iic.mpr ?_
      change 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2)
      have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
      exact one_div_le_one_div_of_le (by positivity) hle
    have hinter : (⋂ n : ℕ, Set.Iic (seq n)) = {0} := by
      ext t
      simp only [Set.mem_iInter, Set.mem_Iic, Set.mem_singleton_iff]
      constructor
      · intro ht
        have ht_le : (t : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hseq_lim
          (Eventually.of_forall fun n ↦ ht n)
        ext
        exact le_antisymm ht_le t.2.1
      · rintro rfl n
        change (0 : ℝ) ≤ (seq n : ℝ)
        exact (hseq_pos n).le
    have hmeas_lim := tendsto_measure_iInter_atTop (fun n ↦ measurableSet_Iic.nullMeasurableSet)
      hanti ⟨0, measure_ne_top θ _⟩
    rw [hinter, h0_zero] at hmeas_lim
    have htr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmeas_lim
    simpa [Measure.real, Function.comp_def] using htr
  let halfPlane : Set (unitInterval × unitInterval) :=
    {p : unitInterval × unitInterval | 2 * (p.1 : ℝ) ≤ (p.2 : ℝ)}
  have hhp_meas : MeasurableSet halfPlane :=
    measurableSet_le (measurable_const.mul (continuous_subtype_val.measurable.comp measurable_fst))
      (continuous_subtype_val.measurable.comp measurable_snd)
  let α : ℝ := (θ.prod θ).real halfPlane
  let Wseq : ℕ → Set (unitInterval × unitInterval) := fun n ↦
    {p : unitInterval × unitInterval | 2 * (p.1 : ℝ) ≤ (seq n : ℝ) + (p.2 : ℝ)}
  have hW_lim : Tendsto (fun n : ℕ ↦ (θ.prod θ).real (Wseq n)) atTop (nhds α) := by
    have hW_meas : ∀ n : ℕ, MeasurableSet (Wseq n) := fun n ↦
      measurableSet_le
        (measurable_const.mul (continuous_subtype_val.measurable.comp measurable_fst))
        (measurable_const.add (continuous_subtype_val.measurable.comp measurable_snd))
    have hW_anti : Antitone Wseq := by
      intro m n hmn p hp
      have hseq_le : (seq n : ℝ) ≤ (seq m : ℝ) := by
        change 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2)
        have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
        exact one_div_le_one_div_of_le (by positivity) hle
      dsimp [Wseq] at hp ⊢
      linarith
    have hW_inter : (⋂ n : ℕ, Wseq n) = halfPlane := by
      ext p
      simp only [Wseq, halfPlane, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro hp
        have hlim_rhs : Tendsto (fun n : ℕ ↦ (seq n : ℝ) + (p.2 : ℝ)) atTop
            (nhds (0 + (p.2 : ℝ))) := hseq_lim.add tendsto_const_nhds
        have hle := le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs
          (Eventually.of_forall fun n ↦ hp n)
        linarith
      · intro hp n
        linarith [hseq_pos n]
    have hmeas_lim := tendsto_measure_iInter_atTop (μ := θ.prod θ)
      (fun n ↦ (hW_meas n).nullMeasurableSet) hW_anti ⟨0, measure_ne_top _ _⟩
    rw [hW_inter] at hmeas_lim
    have htr := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hmeas_lim
    simpa [Measure.real, α, Function.comp_def] using htr
  have hα_ge : 1 / 2 ≤ α := by
    have hstep : ∀ n : ℕ, 1 ≤ θ.real (Set.Iic (seq n)) + 2 * (θ.prod θ).real (Wseq n) := by
      intro n
      have hqn := hquad (seq n)
      have hp := hF_pos n
      have hdiv : θ.real (Set.Iic (seq n)) * 1 ≤
          θ.real (Set.Iic (seq n)) *
            (θ.real (Set.Iic (seq n)) + 2 * (θ.prod θ).real (Wseq n)) := by
        linarith [sq (θ.real (Set.Iic (seq n)))]
      exact le_of_mul_le_mul_left hdiv hp
    have hlim_rhs : Tendsto (fun n : ℕ ↦ θ.real (Set.Iic (seq n)) + 2 * (θ.prod θ).real (Wseq n))
        atTop (nhds (0 + 2 * α)) :=
      hF_lim.add (tendsto_const_nhds.mul hW_lim)
    have hlim_le : 1 ≤ 0 + 2 * α := le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs
      (Eventually.of_forall hstep)
    linarith
  let swapPlane : Set (unitInterval × unitInterval) :=
    {p : unitInterval × unitInterval | 2 * (p.2 : ℝ) ≤ (p.1 : ℝ)}
  have hsp_meas : MeasurableSet swapPlane :=
    measurableSet_le (measurable_const.mul (continuous_subtype_val.measurable.comp measurable_snd))
      (continuous_subtype_val.measurable.comp measurable_fst)
  have hswap_eq : (θ.prod θ).real swapPlane = α := by
    have hpre : Prod.swap ⁻¹' swapPlane = halfPlane := rfl
    conv_lhs =>
      rw [Measure.real, ← Measure.prod_swap (μ := θ) (ν := θ),
        Measure.map_apply measurable_swap hsp_meas, hpre]
    rfl
  have hinter_eq : halfPlane ∩ swapPlane = ({(0, 0)} : Set (unitInterval × unitInterval)) := by
    ext ⟨x, y⟩
    simp only [halfPlane, swapPlane, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Prod.mk.injEq, Subtype.ext_iff, unitInterval_zero_val]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith [x.2.1, y.2.1], by linarith [x.2.1, y.2.1]⟩
    · rintro ⟨hx0, hy0⟩
      simp [hx0, hy0]
  have hinter_null : (θ.prod θ) (halfPlane ∩ swapPlane) = 0 := by
    rw [hinter_eq]
    have hsing :
        ({(0, 0)} : Set (unitInterval × unitInterval)) = ({0} : Set unitInterval) ×ˢ {0} := by
      ext ⟨x, y⟩
      simp
    rw [hsing, Measure.prod_prod, h0_zero, zero_mul]
  have hunion_one : (θ.prod θ) (halfPlane ∪ swapPlane) = 1 := by
    have hui := measure_union_add_inter (μ := θ.prod θ) halfPlane hsp_meas
    rw [hinter_null, add_zero] at hui
    have htr := congrArg ENNReal.toReal hui
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htr
    have hle1 : (θ.prod θ).real (halfPlane ∪ swapPlane) ≤ 1 := by
      have hm : (θ.prod θ) (halfPlane ∪ swapPlane) ≤ 1 := by
        simpa using measure_mono (μ := θ.prod θ) (Set.subset_univ (halfPlane ∪ swapPlane))
      exact ENNReal.toReal_mono ENNReal.one_ne_top hm
    have hge1 : 1 ≤ (θ.prod θ).real (halfPlane ∪ swapPlane) := by
      have : (θ.prod θ).real halfPlane + (θ.prod θ).real swapPlane =
          (θ.prod θ).real (halfPlane ∪ swapPlane) := htr.symm
      rw [hswap_eq] at this
      change α + α = (θ.prod θ).real (halfPlane ∪ swapPlane) at this
      linarith
    have heq1 : (θ.prod θ).real (halfPlane ∪ swapPlane) = 1 := le_antisymm hle1 hge1
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top, ENNReal.toReal_one]
    exact heq1
  have hcompl_null : (θ.prod θ) (halfPlane ∪ swapPlane)ᶜ = 0 := by
    have h1 := measure_add_measure_compl (μ := θ.prod θ) (hhp_meas.union hsp_meas)
    rw [hunion_one, measure_univ] at h1
    have htr := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_add ENNReal.one_ne_top (measure_ne_top _ _), ENNReal.toReal_one] at htr
    have hc0 : ((θ.prod θ) (halfPlane ∪ swapPlane)ᶜ).toReal = 0 := by linarith
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top,
      ENNReal.toReal_zero]
    exact hc0
  have hB_zero : θ (Set.Ioc (0 : unitInterval) 1) = 0 := by
    refine measure_eq_zero_of_prod_ratio_null θ (fun t ht ↦ ht.1) ?_
    refine measure_mono_null (fun p hp ↦ ?_) hcompl_null
    simp only [halfPlane, swapPlane, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or,
      not_le] at hp ⊢
    exact ⟨hp.2.2.2, hp.2.2.1⟩
  have huniv_split : (Set.univ : Set unitInterval) = {0} ∪ Set.Ioc (0 : unitInterval) 1 := by
    ext t
    simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc, true_iff]
    rcases eq_or_lt_of_le t.2.1 with h0 | hpos
    · exact Or.inl (Subtype.ext h0.symm)
    · exact Or.inr ⟨hpos, t.2.2⟩
  have hle0 : (1 : ℝ≥0∞) ≤ 0 := by
    calc
      (1 : ℝ≥0∞) = θ Set.univ := measure_univ.symm
      _ = θ ({0} ∪ Set.Ioc (0 : unitInterval) 1) := by rw [huniv_split]
      _ ≤ θ {0} + θ (Set.Ioc (0 : unitInterval) 1) := measure_union_le _ _
      _ = 0 := by rw [h0_zero, hB_zero, add_zero]
  exact not_le.mpr zero_lt_one hle0

end LemmaL0122

section LemmaL0123

private lemma le_half_of_quad_bound {x β : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (h : x ^ 2 + 2 * x * (1 - x) * β ≤ x) : β ≤ 1 / 2 := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hmul : 2 * x * (1 - x) * β ≤ 2 * x * (1 - x) * (1 / 2) := by nlinarith
  exact le_of_mul_le_mul_left hmul (by positivity)

private lemma nthNearest_finTwo_one_eq_zero_iff (s : unitInterval) (y : Fin 2 → unitInterval) :
    nthNearest (1 : Fin 2) s y = 0 ↔
      (y 0 = 0 ∧ y 1 = 0) ∨
      (y 0 = 0 ∧ 0 < (y 1 : ℝ) ∧ (y 1 : ℝ) < 2 * (s : ℝ)) ∨
      (y 1 = 0 ∧ 0 < (y 0 : ℝ) ∧ (y 0 : ℝ) ≤ 2 * (s : ℝ)) := by
  rw [nthNearest_finTwo_one]
  split_ifs with hd
  · constructor
    · intro hy1
      rcases eq_or_lt_of_le (y 0).2.1 with h0 | hpos0
      · exact Or.inl ⟨Subtype.ext h0.symm, hy1⟩
      · rw [hy1, dist_comm s 0, unitInterval_dist_zero, unitInterval_dist_eq] at hd
        have hle2 : (y 0 : ℝ) ≤ 2 * (s : ℝ) := by linarith [(abs_le.mp hd).1]
        exact Or.inr (Or.inr ⟨hy1, hpos0, hle2⟩)
    · rintro (⟨_, hy1⟩ | ⟨hy0, _, _⟩ | ⟨hy1, _, _⟩)
      · exact hy1
      · exfalso
        rw [hy0, dist_comm s 0, unitInterval_dist_zero, unitInterval_dist_eq] at hd
        rcases le_total (s : ℝ) (y 1 : ℝ) with hsy | hys
        · rw [abs_of_nonpos (sub_nonpos.mpr hsy)] at hd; linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr hys)] at hd; linarith [(y 1).2.1]
      · exact hy1
  · have hd' : dist s (y 1) < dist s (y 0) := lt_of_not_ge hd
    constructor
    · intro hy0
      rcases eq_or_lt_of_le (y 1).2.1 with h1 | hpos1
      · exact Or.inl ⟨hy0, Subtype.ext h1.symm⟩
      · rw [hy0, dist_comm s 0, unitInterval_dist_zero, unitInterval_dist_eq] at hd'
        have hlt2 : (y 1 : ℝ) < 2 * (s : ℝ) := by linarith [(abs_lt.mp hd').1]
        exact Or.inr (Or.inl ⟨hy0, hpos1, hlt2⟩)
    · rintro (⟨hy0, _⟩ | ⟨hy0, _, _⟩ | ⟨hy1, _, _⟩)
      · exact hy0
      · exact hy0
      · exfalso
        rw [hy1, dist_comm s 0, unitInterval_dist_zero, unitInterval_dist_eq] at hd'
        rcases le_total (s : ℝ) (y 0 : ℝ) with hsy | hys
        · rw [abs_of_nonpos (sub_nonpos.mpr hsy)] at hd'; linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr hys)] at hd'; linarith [(y 0).2.1]

private lemma zero_mass_quad_bound (θ : Measure unitInterval) [IsProbabilityMeasure θ]
    (hinv : (nearestOrderKernel θ (1 : Fin 2)).Invariant θ) :
    (θ.real {0}) ^ 2 +
        2 * θ.real {0} * (1 - θ.real {0}) *
          (θ.real (Set.Ioi halfUnit) + (1 / 2) * θ.real {halfUnit}) +
        θ.real {0} * θ.real {halfUnit} * θ.real (Set.Ioo (0 : unitInterval) 1) +
        2 * θ.real {0} * (θ.prod θ).real
          {p : unitInterval × unitInterval |
            p.1 ∈ Set.Iio halfUnit ∧ 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 2 * (p.1 : ℝ)} ≤
      θ.real {0} := by
  let g_lt : unitInterval → ℝ≥0∞ := fun s ↦
    θ {z : unitInterval | 0 < (z : ℝ) ∧ (z : ℝ) < 2 * (s : ℝ)}
  let g_eq : unitInterval → ℝ≥0∞ := fun s ↦
    θ {z : unitInterval | 0 < (z : ℝ) ∧ (z : ℝ) = 2 * (s : ℝ)}
  have hm_glt : Measurable g_lt := by
    have hms : MeasurableSet
        {p : unitInterval × unitInterval | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 2 * (p.1 : ℝ)} :=
      (measurableSet_lt measurable_const
          (continuous_subtype_val.measurable.comp measurable_snd)).inter
        (measurableSet_lt (continuous_subtype_val.measurable.comp measurable_snd)
          (measurable_const.mul (continuous_subtype_val.measurable.comp measurable_fst)))
    simpa [g_lt, Set.preimage] using measurable_measure_prodMk_left hms
  have hm_geq : Measurable g_eq := by
    have hms : MeasurableSet
        {p : unitInterval × unitInterval | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) = 2 * (p.1 : ℝ)} :=
      (measurableSet_lt measurable_const
          (continuous_subtype_val.measurable.comp measurable_snd)).inter
        (measurableSet_eq_fun (continuous_subtype_val.measurable.comp measurable_snd)
          (measurable_const.mul (continuous_subtype_val.measurable.comp measurable_fst)))
    simpa [g_eq, Set.preimage] using measurable_measure_prodMk_left hms
  have hrow : ∀ s : unitInterval,
      (Measure.pi fun _ : Fin 2 ↦ θ) {y : Fin 2 → unitInterval | nthNearest (1 : Fin 2) s y = 0} =
        θ {0} * θ {0} + θ {0} * (2 * g_lt s + g_eq s) := by
    intro s
    let B_lt : Set unitInterval := {z : unitInterval | 0 < (z : ℝ) ∧ (z : ℝ) < 2 * (s : ℝ)}
    let B_eq : Set unitInterval := {z : unitInterval | 0 < (z : ℝ) ∧ (z : ℝ) = 2 * (s : ℝ)}
    let B_le : Set unitInterval := {z : unitInterval | 0 < (z : ℝ) ∧ (z : ℝ) ≤ 2 * (s : ℝ)}
    have hm_Blt : MeasurableSet B_lt :=
      (measurableSet_lt measurable_const continuous_subtype_val.measurable).inter
        (measurableSet_lt continuous_subtype_val.measurable measurable_const)
    have hm_Beq : MeasurableSet B_eq :=
      (measurableSet_lt measurable_const continuous_subtype_val.measurable).inter
        (measurableSet_eq_fun continuous_subtype_val.measurable measurable_const)
    have hm_Ble : MeasurableSet B_le :=
      (measurableSet_lt measurable_const continuous_subtype_val.measurable).inter
        (measurableSet_le continuous_subtype_val.measurable measurable_const)
    let E₁ : Set (unitInterval × unitInterval) := {0} ×ˢ {0}
    let E₂ : Set (unitInterval × unitInterval) := {0} ×ˢ B_lt
    let E₃ : Set (unitInterval × unitInterval) := B_le ×ˢ {0}
    have hmE₁ : MeasurableSet E₁ := (measurableSet_singleton 0).prod (measurableSet_singleton 0)
    have hmE₂ : MeasurableSet E₂ := (measurableSet_singleton 0).prod hm_Blt
    have hmE₃ : MeasurableSet E₃ := hm_Ble.prod (measurableSet_singleton 0)
    have hd12 : Disjoint E₁ E₂ := by
      rw [Set.disjoint_left]
      rintro ⟨x, y⟩ ⟨_, hy0⟩ ⟨_, hpos, _⟩
      simp only [Set.mem_singleton_iff] at hy0
      rw [hy0] at hpos
      exact lt_irrefl _ hpos
    have hd123 : Disjoint (E₁ ∪ E₂) E₃ := by
      rw [Set.disjoint_left]
      rintro ⟨x, y⟩ h12 ⟨⟨hpos, _⟩, _⟩
      rcases h12 with ⟨hx0, _⟩ | ⟨hx0, _⟩ <;>
        (simp only [Set.mem_singleton_iff] at hx0; rw [hx0] at hpos; exact lt_irrefl _ hpos)
    have hset : {y : Fin 2 → unitInterval | nthNearest (1 : Fin 2) s y = 0} =
        {y : Fin 2 → unitInterval | (y 0, y 1) ∈ E₁ ∪ E₂ ∪ E₃} := by
      ext y
      simp only [Set.mem_ofPred_eq, nthNearest_finTwo_one_eq_zero_iff, Set.mem_union, E₁, E₂, E₃,
        B_lt, B_le, Set.mem_prod, Set.mem_singleton_iff]
      tauto
    have hBle_split : θ B_le = g_lt s + g_eq s := by
      have hB_u : B_le = B_lt ∪ B_eq := by
        ext z
        simp only [B_le, B_lt, B_eq, Set.mem_ofPred_eq, Set.mem_union]
        exact ⟨fun ⟨h1, h2⟩ ↦ (lt_or_eq_of_le h2).imp (fun h ↦ ⟨h1, h⟩) (fun h ↦ ⟨h1, h⟩),
          fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩) (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩)⟩
      have hd_lt_eq : Disjoint B_lt B_eq := by
        rw [Set.disjoint_left]
        intro z ⟨_, h1⟩ ⟨_, h2⟩
        exact h1.ne h2
      rw [hB_u]
      exact measure_union hd_lt_eq hm_Beq
    rw [hset, prod_measure_eval_finTwo_I θ ((hmE₁.union hmE₂).union hmE₃),
      measure_union hd123 hmE₃, measure_union hd12 hmE₂,
      Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, hBle_split]
    change θ {0} * θ {0} + θ {0} * g_lt s + (g_lt s + g_eq s) * θ {0} =
      θ {0} * θ {0} + θ {0} * (2 * g_lt s + g_eq s)
    ring
  let h_int : unitInterval → ℝ≥0∞ := fun s ↦ 2 * g_lt s + g_eq s
  have hm_hint : Measurable h_int := (hm_glt.const_mul 2).add hm_geq
  have hinv0 : θ {0} = θ {0} * θ {0} + θ {0} * ∫⁻ s, h_int s ∂θ := by
    have h0 : θ {0} = (nearestOrderKernel θ (1 : Fin 2) ∘ₘ θ) {0} := hinv.def.symm ▸ rfl
    nth_rw 1 [h0]
    rw [comp_nearestOrderKernel_apply θ θ (1 : Fin 2) (measurableSet_singleton 0)]
    dsimp [h_int]
    simp only [Set.mem_singleton_iff, hrow]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul (θ {0}) hm_hint]
  have hpart : (Set.univ : Set unitInterval) =
      Set.Ioi halfUnit ∪ {halfUnit} ∪ Set.Iio halfUnit := by
    ext s
    simp only [Set.mem_univ, Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff, Set.mem_Iio,
      true_iff]
    rcases lt_trichotomy s halfUnit with hlt | rfl | hgt
    · exact Or.inr hlt
    · exact Or.inl (Or.inr rfl)
    · exact Or.inl (Or.inl hgt)
  have hd_ioi_half : Disjoint (Set.Ioi halfUnit) {halfUnit} := by
    rw [Set.disjoint_left]
    intro s hs1 hs2
    rw [Set.mem_singleton_iff] at hs2
    subst hs2
    exact lt_irrefl _ hs1
  have hd_upper_iio : Disjoint (Set.Ioi halfUnit ∪ {halfUnit}) (Set.Iio halfUnit) := by
    rw [Set.disjoint_left]
    intro s hs1 hs2
    rcases hs1 with h1 | h2
    · exact h1.asymm hs2
    · rw [Set.mem_singleton_iff] at h2; subst h2; exact lt_irrefl _ hs2
  have hsplit_int : ∫⁻ s, h_int s ∂θ =
      (∫⁻ s in Set.Ioi halfUnit, h_int s ∂θ) +
      (∫⁻ s in ({halfUnit} : Set unitInterval), h_int s ∂θ) +
      (∫⁻ s in Set.Iio halfUnit, h_int s ∂θ) := by
    calc
      ∫⁻ s, h_int s ∂θ = ∫⁻ s in Set.univ, h_int s ∂θ := (setLIntegral_univ _).symm
      _ = ∫⁻ s in Set.Ioi halfUnit ∪ {halfUnit} ∪ Set.Iio halfUnit, h_int s ∂θ := by rw [hpart]
      _ = (∫⁻ s in Set.Ioi halfUnit ∪ {halfUnit}, h_int s ∂θ) +
            ∫⁻ s in Set.Iio halfUnit, h_int s ∂θ :=
            lintegral_union measurableSet_Iio hd_upper_iio
      _ = (∫⁻ s in Set.Ioi halfUnit, h_int s ∂θ) +
            (∫⁻ s in ({halfUnit} : Set unitInterval), h_int s ∂θ) +
            (∫⁻ s in Set.Iio halfUnit, h_int s ∂θ) := by
            rw [lintegral_union (measurableSet_singleton halfUnit) hd_ioi_half]
  let posSet : Set unitInterval := {z : unitInterval | 0 < (z : ℝ)}
  have h_ioi : ∫⁻ s in Set.Ioi halfUnit, h_int s ∂θ =
      θ (Set.Ioi halfUnit) * (2 * θ posSet) := by
    have hcongr : EqOn h_int (fun _ ↦ 2 * θ posSet) (Set.Ioi halfUnit) := by
      intro s hs
      have hs_gt : (1 / 2 : ℝ) < (s : ℝ) := hs
      have hgl : g_lt s = θ posSet := congrArg θ (by
        ext z
        simp only [Set.mem_ofPred_eq, posSet]
        exact ⟨fun ⟨h1, _⟩ ↦ h1, fun h1 ↦ ⟨h1, by linarith [z.2.2]⟩⟩)
      have hge : g_eq s = 0 := by
        have hemp : {z : unitInterval | 0 < (z : ℝ) ∧ (z : ℝ) = 2 * (s : ℝ)} = ∅ := by
          ext z
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro _
          linarith [z.2.2]
        dsimp [g_eq]
        rw [hemp, measure_empty]
      dsimp [h_int]
      rw [hgl, hge, add_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, setLIntegral_const, mul_comm]
  have h_half : ∫⁻ s in ({halfUnit} : Set unitInterval), h_int s ∂θ =
      θ {halfUnit} * (θ posSet + θ (Set.Ioo (0 : unitInterval) 1)) := by
    rw [lintegral_singleton]
    have hgl : g_lt halfUnit = θ (Set.Ioo (0 : unitInterval) 1) := congrArg θ (by
      ext z
      simp [halfUnit_val, Set.mem_Ioo])
    have hge : g_eq halfUnit = θ {1} := congrArg θ (by
      ext z
      simp only [Set.mem_ofPred_eq, halfUnit_val, Set.mem_singleton_iff, Subtype.ext_iff,
        unitInterval_one_val]
      norm_num
      rintro rfl
      norm_num)
    have hpos_split : θ posSet = θ (Set.Ioo (0 : unitInterval) 1) + θ {1} := by
      have hpu : posSet = Set.Ioo (0 : unitInterval) 1 ∪ {1} := by
        ext z
        simp only [posSet, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff,
          Subtype.ext_iff]
        change 0 < (z : ℝ) ↔ (0 < (z : ℝ) ∧ (z : ℝ) < 1) ∨ (z : ℝ) = 1
        rcases lt_or_eq_of_le z.2.2 with hlt | heq
        · exact ⟨fun h0 ↦ Or.inl ⟨h0, hlt⟩, fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ by linarith)⟩
        · exact ⟨fun _ ↦ Or.inr heq, fun _ ↦ by linarith⟩
      have hpd : Disjoint (Set.Ioo (0 : unitInterval) 1) {1} := by
        rw [Set.disjoint_left]
        intro z hz1 hz2
        rw [Set.mem_singleton_iff] at hz2
        subst hz2
        exact lt_irrefl _ hz1.2
      rw [hpu, measure_union hpd (measurableSet_singleton 1)]
    change (2 * g_lt halfUnit + g_eq halfUnit) * θ {halfUnit} = _
    rw [hgl, hge, hpos_split, mul_comm]
    ring
  let lowDiag : Set (unitInterval × unitInterval) :=
    {p : unitInterval × unitInterval |
      p.1 ∈ Set.Iio halfUnit ∧ 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 2 * (p.1 : ℝ)}
  have hm_lowDiag : MeasurableSet lowDiag :=
    (measurable_fst measurableSet_Iio).inter
      ((measurableSet_lt measurable_const
          (continuous_subtype_val.measurable.comp measurable_snd)).inter
        (measurableSet_lt (continuous_subtype_val.measurable.comp measurable_snd)
          (measurable_const.mul (continuous_subtype_val.measurable.comp measurable_fst))))
  have h_iio : 2 * (θ.prod θ) lowDiag ≤ ∫⁻ s in Set.Iio halfUnit, h_int s ∂θ := by
    have hprod_eq : (θ.prod θ) lowDiag = ∫⁻ s in Set.Iio halfUnit, g_lt s ∂θ := by
      rw [Measure.prod_apply hm_lowDiag, ← lintegral_indicator measurableSet_Iio]
      refine lintegral_congr fun s ↦ ?_
      by_cases hs : s ∈ Set.Iio halfUnit
      · rw [Set.indicator_of_mem hs]
        refine congrArg θ ?_
        ext z
        dsimp [lowDiag]
        simp [hs]
      · rw [Set.indicator_of_notMem hs]
        have hemp : Prod.mk s ⁻¹' lowDiag = ∅ := by
          ext z
          dsimp [lowDiag]
          simp [hs]
        rw [hemp, measure_empty]
    rw [hprod_eq, ← lintegral_const_mul _ hm_glt]
    refine setLIntegral_mono' measurableSet_Iio fun s _ ↦ ?_
    exact le_self_add
  have h_enn : θ {0} * θ {0} +
      θ {0} * (θ (Set.Ioi halfUnit) * (2 * θ posSet) +
        θ {halfUnit} * (θ posSet + θ (Set.Ioo (0 : unitInterval) 1)) +
        2 * (θ.prod θ) lowDiag) ≤ θ {0} := by
    have hle : θ {0} * θ {0} +
        θ {0} * (θ (Set.Ioi halfUnit) * (2 * θ posSet) +
          θ {halfUnit} * (θ posSet + θ (Set.Ioo (0 : unitInterval) 1)) +
          2 * (θ.prod θ) lowDiag) ≤
        θ {0} * θ {0} + θ {0} * ∫⁻ s, h_int s ∂θ := by
      refine add_le_add_right (mul_le_mul_right ?_ _) _
      rw [hsplit_int, h_ioi, h_half]
      exact add_le_add_right h_iio _
    exact hle.trans_eq hinv0.symm
  have hpos_real : θ.real posSet = 1 - θ.real {0} := by
    have hu : (Set.univ : Set unitInterval) = {0} ∪ posSet := by
      ext z
      simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, posSet, Set.mem_ofPred_eq,
        Subtype.ext_iff, unitInterval_zero_val, true_iff]
      rcases eq_or_lt_of_le z.2.1 with h0 | hpos
      · exact Or.inl h0.symm
      · exact Or.inr hpos
    have hd : Disjoint ({0} : Set unitInterval) posSet := by
      rw [Set.disjoint_left]
      intro z hz1 hz2
      simp only [Set.mem_singleton_iff] at hz1
      rw [hz1] at hz2
      exact lt_irrefl (0 : ℝ) hz2
    have hm_pos : MeasurableSet posSet :=
      measurableSet_lt measurable_const continuous_subtype_val.measurable
    have h1 := measure_union (μ := θ) hd hm_pos
    rw [← hu, measure_univ] at h1
    have htr := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htr
    change 1 = θ.real {0} + θ.real posSet at htr
    linarith
  have htr := ENNReal.toReal_mono (measure_ne_top θ {0}) h_enn
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htr
  simp only [ENNReal.toReal_ofNat] at htr
  change θ.real {0} * θ.real {0} +
      θ.real {0} * (θ.real (Set.Ioi halfUnit) * (2 * θ.real posSet) +
        θ.real {halfUnit} * (θ.real posSet + θ.real (Set.Ioo (0 : unitInterval) 1)) +
        2 * (θ.prod θ).real lowDiag) ≤ θ.real {0} at htr
  rw [hpos_real] at htr
  nlinarith [sq (θ.real {0}), measureReal_nonneg (μ := θ) (s := {0}),
    measureReal_nonneg (μ := θ) (s := Set.Ioi halfUnit),
    measureReal_nonneg (μ := θ) (s := {halfUnit}),
    measureReal_nonneg (μ := θ) (s := Set.Ioo (0 : unitInterval) 1),
    measureReal_nonneg (μ := θ.prod θ) (s := lowDiag)]

private lemma quad_tail_nonneg (θ : Measure unitInterval) :
    0 ≤ θ.real {0} * θ.real {halfUnit} * θ.real (Set.Ioo (0 : unitInterval) 1) ∧
    0 ≤ 2 * θ.real {0} * (θ.prod θ).real
      {p : unitInterval × unitInterval |
        p.1 ∈ Set.Iio halfUnit ∧ 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 2 * (p.1 : ℝ)} := by
  have h0 : 0 ≤ θ.real {0} := measureReal_nonneg
  have hh : 0 ≤ θ.real {halfUnit} := measureReal_nonneg
  have hi : 0 ≤ θ.real (Set.Ioo (0 : unitInterval) 1) := measureReal_nonneg
  have hp : 0 ≤ (θ.prod θ).real
      {p : unitInterval × unitInterval |
        p.1 ∈ Set.Iio halfUnit ∧ 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 2 * (p.1 : ℝ)} :=
    measureReal_nonneg
  exact ⟨by positivity, by positivity⟩

private lemma measure_Ioo_zero_half_eq_zero_of_upper_half (θ : Measure unitInterval)
    [IsProbabilityMeasure θ]
    (hinv : (nearestOrderKernel θ (1 : Fin 2)).Invariant θ)
    (h0_pos : 0 < θ {0})
    (hupper_eq : θ.real (Set.Ioi halfUnit) + (1 / 2) * θ.real {halfUnit} = 1 / 2) :
    θ (Set.Ioo (0 : unitInterval) halfUnit) = 0 := by
  have h0_rpos : 0 < θ.real {0} := ENNReal.toReal_pos h0_pos.ne' (measure_ne_top θ _)
  have hqb := zero_mass_quad_bound θ hinv
  rw [hupper_eq] at hqb
  have h1 : (θ.real {0}) ^ 2 + 2 * θ.real {0} * (1 - θ.real {0}) * (1 / 2) = θ.real {0} := by
    ring
  obtain ⟨hnonneg1, hnonneg2⟩ := quad_tail_nonneg θ
  have hmul0 : 2 * θ.real {0} * (θ.prod θ).real
      {p : unitInterval × unitInterval |
        p.1 ∈ Set.Iio halfUnit ∧ 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 2 * (p.1 : ℝ)} = 0 := by
    linarith
  have h_prod_low_real : (θ.prod θ).real
      {p : unitInterval × unitInterval |
        p.1 ∈ Set.Iio halfUnit ∧ 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 2 * (p.1 : ℝ)} = 0 :=
    (mul_eq_zero.mp hmul0).resolve_left (by positivity)
  refine measure_eq_zero_of_prod_ratio_null θ (fun t ht ↦ ht.1) ?_
  have hnull_full : (θ.prod θ)
      {p : unitInterval × unitInterval |
        p.1 ∈ Set.Iio halfUnit ∧ 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 2 * (p.1 : ℝ)} = 0 := by
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top,
      ENNReal.toReal_zero]
    exact h_prod_low_real
  refine measure_mono_null (fun p hp ↦ ?_) hnull_full
  exact ⟨hp.1.2, hp.2.1.1, hp.2.2.2⟩

/-- **Lemma `\ref{L:0123}` (Section 5)**: If $\theta$ is a $\pi_{2,2}$-invariant probability
distribution on $[0,1]$ with $\theta(\{0\}) > 0$ and $\theta(\{1\}) > 0$, then
$\theta = \delta_{0,1} = \frac{1}{2}(\delta_0 + \delta_1)$. -/
theorem eq_twoPointMeasure_zero_one_of_invariant_finTwo_one (θ : Measure unitInterval)
    [IsProbabilityMeasure θ]
    (hinv : (nearestOrderKernel θ (1 : Fin 2)).Invariant θ)
    (h0_pos : 0 < θ {0}) (h1_pos : 0 < θ {1}) :
    θ = twoPointMeasure 0 1 := by
  have h0_rpos : 0 < θ.real {0} := ENNReal.toReal_pos h0_pos.ne' (measure_ne_top θ _)
  have h1_rpos : 0 < θ.real {1} := ENNReal.toReal_pos h1_pos.ne' (measure_ne_top θ _)
  have h01_sum_le : θ.real {0} + θ.real {1} ≤ 1 := by
    have hd : Disjoint ({0} : Set unitInterval) {1} := by simp
    have hu := measure_union (μ := θ) hd (measurableSet_singleton 1)
    have hle : θ ({0} ∪ {1}) ≤ 1 := by simpa using measure_mono (μ := θ) (Set.subset_univ _)
    rw [hu] at hle
    have htr := ENNReal.toReal_mono ENNReal.one_ne_top hle
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at htr
    exact htr
  have h0_lt1 : θ.real {0} < 1 := by linarith
  have hqb0 := zero_mass_quad_bound θ hinv
  have hupper_le : θ.real (Set.Ioi halfUnit) + (1 / 2) * θ.real {halfUnit} ≤ 1 / 2 := by
    refine le_half_of_quad_bound h0_rpos h0_lt1 ?_
    obtain ⟨hnonneg1, hnonneg2⟩ := quad_tail_nonneg θ
    linarith
  let θ' : Measure unitInterval := θ.map reflectUnit
  have hinv' : (nearestOrderKernel θ' (1 : Fin 2)).Invariant θ' :=
    invariant_map_isometryEquiv θ (1 : Fin 2) reflectUnit hinv
  have h0'_pos : 0 < θ' {0} := by
    have hpre : reflectUnit ⁻¹' {0} = ({1} : Set unitInterval) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun hx ↦ by
        have h := congrArg reflectUnit hx
        rwa [reflectUnit_involutive, reflectUnit_zero] at h,
        fun hx ↦ hx ▸ reflectUnit_one⟩
    rw [Measure.map_apply reflectUnit.continuous.measurable (measurableSet_singleton 0), hpre]
    exact h1_pos
  have h0'_rpos : 0 < θ'.real {0} := ENNReal.toReal_pos h0'_pos.ne' (measure_ne_top θ' _)
  have h0'_lt1 : θ'.real {0} < 1 := by
    have h1'_pos : 0 < θ' {1} := by
      have hpre : reflectUnit ⁻¹' {1} = ({0} : Set unitInterval) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun hx ↦ by
          have h := congrArg reflectUnit hx
          rwa [reflectUnit_involutive, reflectUnit_one] at h,
          fun hx ↦ hx ▸ reflectUnit_zero⟩
      rw [Measure.map_apply reflectUnit.continuous.measurable (measurableSet_singleton 1), hpre]
      exact h0_pos
    have h1'_rpos : 0 < θ'.real {1} := ENNReal.toReal_pos h1'_pos.ne' (measure_ne_top θ' _)
    have hd : Disjoint ({0} : Set unitInterval) {1} := by simp
    have hu := measure_union (μ := θ') hd (measurableSet_singleton 1)
    have hle : θ' ({0} ∪ {1}) ≤ 1 := by simpa using measure_mono (μ := θ') (Set.subset_univ _)
    rw [hu] at hle
    have htr := ENNReal.toReal_mono ENNReal.one_ne_top hle
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at htr
    change θ'.real {0} + θ'.real {1} ≤ 1 at htr
    linarith
  have hqb1 := zero_mass_quad_bound θ' hinv'
  have hlower_le_prime : θ'.real (Set.Ioi halfUnit) + (1 / 2) * θ'.real {halfUnit} ≤ 1 / 2 := by
    refine le_half_of_quad_bound h0'_rpos h0'_lt1 ?_
    obtain ⟨hnonneg1, hnonneg2⟩ := quad_tail_nonneg θ'
    linarith
  have hmap_ioi : θ'.real (Set.Ioi halfUnit) = θ.real (Set.Iio halfUnit) := by
    have hpre : reflectUnit ⁻¹' Set.Ioi halfUnit = Set.Iio halfUnit := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
      change (1 / 2 : ℝ) < 1 - (x : ℝ) ↔ (x : ℝ) < 1 / 2
      constructor <;> intro h <;> linarith
    rw [Measure.real, Measure.map_apply reflectUnit.continuous.measurable measurableSet_Ioi, hpre]
    rfl
  have hmap_half : θ'.real {halfUnit} = θ.real {halfUnit} := by
    have hpre : reflectUnit ⁻¹' {halfUnit} = ({halfUnit} : Set unitInterval) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun hx ↦ by
        have h := congrArg reflectUnit hx
        rwa [reflectUnit_involutive, reflectUnit_half] at h,
        fun hx ↦ hx ▸ reflectUnit_half⟩
    rw [Measure.real, Measure.map_apply reflectUnit.continuous.measurable
      (measurableSet_singleton halfUnit), hpre]
    rfl
  have hlower_le : θ.real (Set.Iio halfUnit) + (1 / 2) * θ.real {halfUnit} ≤ 1 / 2 := by
    rwa [hmap_ioi, hmap_half] at hlower_le_prime
  have hpart_sum :
      θ.real (Set.Iio halfUnit) + θ.real {halfUnit} + θ.real (Set.Ioi halfUnit) = 1 := by
    have hu : (Set.univ : Set unitInterval) =
        Set.Iio halfUnit ∪ {halfUnit} ∪ Set.Ioi halfUnit := by
      ext s
      simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi,
        true_iff]
      rcases lt_trichotomy s halfUnit with hlt | rfl | hgt
      · exact Or.inl (Or.inl hlt)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hgt
    have hd1 : Disjoint (Set.Iio halfUnit) {halfUnit} := by
      rw [Set.disjoint_left]; intro s hs1 hs2
      rw [Set.mem_singleton_iff] at hs2; subst hs2; exact lt_irrefl _ hs1
    have hd2 : Disjoint (Set.Iio halfUnit ∪ {halfUnit}) (Set.Ioi halfUnit) := by
      rw [Set.disjoint_left]; intro s hs1 hs2
      rcases hs1 with h1 | h2
      · exact h1.asymm hs2
      · rw [Set.mem_singleton_iff] at h2; subst h2; exact lt_irrefl _ hs2
    have hm1 := measure_union (μ := θ) hd1 (measurableSet_singleton halfUnit)
    have hm2 := measure_union (μ := θ) hd2 measurableSet_Ioi
    rw [← hu, measure_univ, hm1] at hm2
    have htr := congrArg ENNReal.toReal hm2
    rw [ENNReal.toReal_one,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
        (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htr
    exact htr.symm
  have hupper_eq : θ.real (Set.Ioi halfUnit) + (1 / 2) * θ.real {halfUnit} = 1 / 2 := by
    linarith
  have hupper_eq' : θ'.real (Set.Ioi halfUnit) + (1 / 2) * θ'.real {halfUnit} = 1 / 2 := by
    rw [hmap_ioi, hmap_half]
    linarith
  have h_ioo_left : θ (Set.Ioo (0 : unitInterval) halfUnit) = 0 :=
    measure_Ioo_zero_half_eq_zero_of_upper_half θ hinv h0_pos hupper_eq
  have h_ioo_right : θ (Set.Ioo halfUnit 1) = 0 := by
    have h_ioo_left' : θ' (Set.Ioo (0 : unitInterval) halfUnit) = 0 :=
      measure_Ioo_zero_half_eq_zero_of_upper_half θ' hinv' h0'_pos hupper_eq'
    have hpre : reflectUnit ⁻¹' Set.Ioo (0 : unitInterval) halfUnit = Set.Ioo halfUnit 1 := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioo]
      change (0 : ℝ) < 1 - (x : ℝ) ∧ 1 - (x : ℝ) < 1 / 2 ↔ 1 / 2 < (x : ℝ) ∧ (x : ℝ) < 1
      constructor <;> intro h <;> constructor <;> linarith
    rwa [Measure.map_apply reflectUnit.continuous.measurable measurableSet_Ioo, hpre] at h_ioo_left'
  have h_ioo_eq_half : θ (Set.Ioo (0 : unitInterval) 1) = θ {halfUnit} := by
    have hu : Set.Ioo (0 : unitInterval) 1 =
        Set.Ioo (0 : unitInterval) halfUnit ∪ {halfUnit} ∪ Set.Ioo halfUnit 1 := by
      ext z
      simp only [Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hz0, hz1⟩
        rcases lt_trichotomy z halfUnit with hlt | rfl | hgt
        · exact Or.inl (Or.inl ⟨hz0, hlt⟩)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨hgt, hz1⟩
      · rintro ((⟨h1, h2⟩ | rfl) | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans halfUnit_lt_one⟩
        · exact ⟨zero_lt_halfUnit, halfUnit_lt_one⟩
        · exact ⟨zero_lt_halfUnit.trans h1, h2⟩
    have hd1 : Disjoint (Set.Ioo (0 : unitInterval) halfUnit) {halfUnit} := by
      rw [Set.disjoint_left]; intro z hz1 hz2
      rw [Set.mem_singleton_iff] at hz2; subst hz2; exact lt_irrefl _ hz1.2
    have hd2 :
        Disjoint (Set.Ioo (0 : unitInterval) halfUnit ∪ {halfUnit}) (Set.Ioo halfUnit 1) := by
      rw [Set.disjoint_left]; intro z hz1 hz2
      rcases hz1 with h1 | h2
      · exact h1.2.asymm hz2.1
      · rw [Set.mem_singleton_iff] at h2; subst h2; exact lt_irrefl _ hz2.1
    rw [hu, measure_union hd2 measurableSet_Ioo,
      measure_union hd1 (measurableSet_singleton halfUnit),
      h_ioo_left, h_ioo_right, zero_add, add_zero]
  have h_half_zero : θ {halfUnit} = 0 := by
    have h1 : (θ.real {0}) ^ 2 + 2 * θ.real {0} * (1 - θ.real {0}) * (1 / 2) = θ.real {0} := by
      ring
    rw [hupper_eq] at hqb0
    obtain ⟨hnonneg1, hnonneg2⟩ := quad_tail_nonneg θ
    have hmul0 : θ.real {0} * θ.real {halfUnit} * θ.real (Set.Ioo (0 : unitInterval) 1) = 0 := by
      linarith
    have hsq : θ.real {0} * (θ.real {halfUnit}) ^ 2 = 0 := by
      have heq_r : θ.real (Set.Ioo (0 : unitInterval) 1) = θ.real {halfUnit} :=
        congrArg ENNReal.toReal h_ioo_eq_half
      rw [heq_r, mul_assoc, ← sq] at hmul0
      exact hmul0
    have hsq0 : (θ.real {halfUnit}) ^ 2 = 0 := (mul_eq_zero.mp hsq).resolve_left h0_rpos.ne'
    have hr0 : θ.real {halfUnit} = 0 := sq_eq_zero_iff.mp hsq0
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top,
      ENNReal.toReal_zero]
    exact hr0
  have h_ioo_zero : θ (Set.Ioo (0 : unitInterval) 1) = 0 := h_ioo_eq_half.trans h_half_zero
  have h_ioi_eq_one : θ (Set.Ioi halfUnit) = θ {1} := by
    have hu : Set.Ioi halfUnit = Set.Ioo halfUnit 1 ∪ {1} := by
      ext z
      simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
      rcases lt_or_eq_of_le z.2.2 with hlt | heq
      · exact ⟨fun h ↦ Or.inl ⟨h, hlt⟩,
          fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ by rw [h2]; exact halfUnit_lt_one)⟩
      · have hz1 : z = 1 := Subtype.ext heq
        exact ⟨fun _ ↦ Or.inr hz1, fun _ ↦ by rw [hz1]; exact halfUnit_lt_one⟩
    have hd : Disjoint (Set.Ioo halfUnit 1) {1} := by
      rw [Set.disjoint_left]; intro z hz1 hz2
      rw [Set.mem_singleton_iff] at hz2; subst hz2; exact lt_irrefl _ hz1.2
    rw [hu, measure_union hd (measurableSet_singleton 1), h_ioo_right, zero_add]
  have h1_half : θ.real {1} = 1 / 2 := by
    have hioi_r : θ.real (Set.Ioi halfUnit) = θ.real {1} := congrArg ENNReal.toReal h_ioi_eq_one
    have hhf_r : θ.real {halfUnit} = 0 := congrArg ENNReal.toReal h_half_zero
    linarith
  have h0_half : θ.real {0} = 1 / 2 := by
    have hu : (Set.univ : Set unitInterval) = {0} ∪ Set.Ioo (0 : unitInterval) 1 ∪ {1} := by
      ext z
      simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioo, true_iff]
      rcases eq_or_lt_of_le z.2.1 with h0 | hpos
      · exact Or.inl (Or.inl (Subtype.ext h0.symm))
      · rcases lt_or_eq_of_le z.2.2 with hlt | heq
        · exact Or.inl (Or.inr ⟨hpos, hlt⟩)
        · exact Or.inr (Subtype.ext heq)
    have hd1 : Disjoint ({0} : Set unitInterval) (Set.Ioo 0 1) := by
      rw [Set.disjoint_left]; intro z hz1 hz2
      rw [Set.mem_singleton_iff] at hz1; subst hz1; exact lt_irrefl _ hz2.1
    have hd2 : Disjoint ({0} ∪ Set.Ioo (0 : unitInterval) 1) {1} := by
      rw [Set.disjoint_left]; intro z hz1 hz2
      rw [Set.mem_singleton_iff] at hz2; subst hz2
      rcases hz1 with h0 | hioo
      · rw [Set.mem_singleton_iff] at h0
        exact (zero_ne_one : (0 : unitInterval) ≠ 1) h0.symm
      · exact lt_irrefl _ hioo.2
    have hm1 := measure_union (μ := θ) hd1 measurableSet_Ioo
    have hm2 := measure_union (μ := θ) hd2 (measurableSet_singleton 1)
    rw [← hu, measure_univ, hm1, h_ioo_zero, add_zero] at hm2
    have htr := congrArg ENNReal.toReal hm2
    rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htr
    change 1 = θ.real {0} + θ.real {1} at htr
    linarith
  have h0_enn : θ {0} = 1 / 2 := by
    have hhalf_enn : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by finiteness), hhalf_enn]
    exact h0_half
  have h1_enn : θ {1} = 1 / 2 := by
    have hhalf_enn : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by finiteness), hhalf_enn]
    exact h1_half
  ext A hA
  have hA_split : A = (A ∩ {0}) ∪ (A ∩ Set.Ioo 0 1) ∪ (A ∩ {1}) := by
    ext z
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_Ioo]
    rcases eq_or_lt_of_le z.2.1 with h0 | hpos
    · have hz0 : z = 0 := Subtype.ext h0.symm
      exact ⟨fun hA ↦ Or.inl (Or.inl ⟨hA, hz0⟩),
        fun h ↦ h.elim (fun h1 ↦ h1.elim (fun h2 ↦ h2.1) (fun h2 ↦ h2.1)) (fun h1 ↦ h1.1)⟩
    · rcases lt_or_eq_of_le z.2.2 with hlt | heq
      · exact ⟨fun hA ↦ Or.inl (Or.inr ⟨hA, hpos, hlt⟩),
          fun h ↦ h.elim (fun h1 ↦ h1.elim (fun h2 ↦ h2.1) (fun h2 ↦ h2.1)) (fun h1 ↦ h1.1)⟩
      · have hz1 : z = 1 := Subtype.ext heq
        exact ⟨fun hA ↦ Or.inr ⟨hA, hz1⟩,
          fun h ↦ h.elim (fun h1 ↦ h1.elim (fun h2 ↦ h2.1) (fun h2 ↦ h2.1)) (fun h1 ↦ h1.1)⟩
  have hdA1 : Disjoint (A ∩ {0}) (A ∩ Set.Ioo 0 1) := by
    rw [Set.disjoint_left]; intro z hz1 hz2; rw [hz1.2] at hz2; exact lt_irrefl _ hz2.2.1
  have hdA2 : Disjoint ((A ∩ {0}) ∪ (A ∩ Set.Ioo 0 1)) (A ∩ {1}) := by
    rw [Set.disjoint_left]; intro z hz1 hz2; rw [hz2.2] at hz1
    rcases hz1 with h0 | hioo
    · exact (zero_ne_one : (0 : unitInterval) ≠ 1) h0.2.symm
    · exact lt_irrefl _ hioo.2.2
  have hmid : θ (A ∩ Set.Ioo 0 1) = 0 :=
    measure_mono_null Set.inter_subset_right h_ioo_zero
  conv_lhs => rw [hA_split]
  rw [measure_union hdA2 (hA.inter (measurableSet_singleton 1)),
    measure_union hdA1 (hA.inter measurableSet_Ioo), hmid, add_zero, twoPointMeasure_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hA]
  by_cases h0A : (0 : unitInterval) ∈ A <;> by_cases h1A : (1 : unitInterval) ∈ A
  · have hA0 : A ∩ {0} = {0} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr h0A)
    have hA1 : A ∩ {1} = {1} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr h1A)
    rw [hA0, hA1, h0_enn, h1_enn, Set.indicator_of_mem h0A, Set.indicator_of_mem h1A]
    simp
  · have hA0 : A ∩ {0} = {0} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr h0A)
    have hA1 : A ∩ {1} = ∅ := Set.inter_singleton_eq_empty.mpr h1A
    rw [hA0, hA1, h0_enn, measure_empty, Set.indicator_of_mem h0A, Set.indicator_of_notMem h1A]
    simp
  · have hA0 : A ∩ {0} = ∅ := Set.inter_singleton_eq_empty.mpr h0A
    have hA1 : A ∩ {1} = {1} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr h1A)
    rw [hA0, hA1, measure_empty, h1_enn, Set.indicator_of_notMem h0A, Set.indicator_of_mem h1A]
    simp
  · have hA0 : A ∩ {0} = ∅ := Set.inter_singleton_eq_empty.mpr h0A
    have hA1 : A ∩ {1} = ∅ := Set.inter_singleton_eq_empty.mpr h1A
    rw [hA0, hA1, measure_empty, Set.indicator_of_notMem h0A, Set.indicator_of_notMem h1A]
    simp

end LemmaL0123

section TheoremP0122

/-- **Equivalent assertion (Section 5)**: The unique $\pi_{2,2}$-invariant probability
distribution on $[0,1]$ whose support contains both $0$ and $1$ is
$\delta_{0,1} = \frac{1}{2}(\delta_0 + \delta_1)$. -/
theorem eq_twoPointMeasure_zero_one_of_invariant_finTwo_one_of_zero_one_mem_support
    (θ : Measure unitInterval) [IsProbabilityMeasure θ]
    (hinv : (nearestOrderKernel θ (1 : Fin 2)).Invariant θ)
    (h0_supp : (0 : unitInterval) ∈ θ.support)
    (h1_supp : (1 : unitInterval) ∈ θ.support) :
    θ = twoPointMeasure 0 1 := by
  have h0_pos : 0 < θ {0} := by
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    exact no_invariant_finTwo_one_zero_mem_support_measure_zero θ hinv h0_supp h0
  have h1_pos : 0 < θ {1} := by
    let θ' : Measure unitInterval := θ.map reflectUnit
    have hinv' : (nearestOrderKernel θ' (1 : Fin 2)).Invariant θ' :=
      invariant_map_isometryEquiv θ (1 : Fin 2) reflectUnit hinv
    have h0'_supp : (0 : unitInterval) ∈ θ'.support := by
      have hm := mem_support_map_of_continuous reflectUnit.continuous
        reflectUnit.continuous.measurable h1_supp
      rwa [reflectUnit_one] at hm
    by_contra h1
    rw [not_lt, nonpos_iff_eq_zero] at h1
    have h0'_zero : θ' {0} = 0 := by
      have hpre : reflectUnit ⁻¹' {0} = ({1} : Set unitInterval) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun hx ↦ by
          have h := congrArg reflectUnit hx
          rwa [reflectUnit_involutive, reflectUnit_zero] at h,
          fun hx ↦ hx ▸ reflectUnit_one⟩
      rw [Measure.map_apply reflectUnit.continuous.measurable (measurableSet_singleton 0), hpre]
      exact h1
    exact no_invariant_finTwo_one_zero_mem_support_measure_zero θ' hinv' h0'_supp h0'_zero
  exact eq_twoPointMeasure_zero_one_of_invariant_finTwo_one θ hinv h0_pos h1_pos

private noncomputable def rescaleToUnit (a b : unitInterval) : unitInterval → unitInterval :=
  fun x ↦ ⟨max 0 (min 1 (((x : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)))),
    le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩

private noncomputable def rescaleFromUnit (a b : unitInterval) (hab : a ≤ b) :
    unitInterval → unitInterval :=
  fun t ↦ ⟨(a : ℝ) + (t : ℝ) * ((b : ℝ) - (a : ℝ)),
    by
      have h1 : 0 ≤ (t : ℝ) * ((b : ℝ) - (a : ℝ)) :=
        mul_nonneg t.2.1 (sub_nonneg.mpr hab)
      linarith [a.2.1],
    by
      have h1 : (t : ℝ) * ((b : ℝ) - (a : ℝ)) ≤ 1 * ((b : ℝ) - (a : ℝ)) :=
        mul_le_mul_of_nonneg_right t.2.2 (sub_nonneg.mpr hab)
      linarith [b.2.2]⟩

private lemma continuous_rescaleToUnit (a b : unitInterval) : Continuous (rescaleToUnit a b) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_const.max (continuous_const.min
    ((continuous_subtype_val.sub continuous_const).div_const _))

private lemma continuous_rescaleFromUnit (a b : unitInterval) (hab : a ≤ b) :
    Continuous (rescaleFromUnit a b hab) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_const.add (continuous_subtype_val.mul continuous_const)

private lemma rescaleToUnit_val_of_mem_Icc {a b x : unitInterval} (hab : (a : ℝ) < (b : ℝ))
    (hx : x ∈ Set.Icc a b) :
    (rescaleToUnit a b x : ℝ) = ((x : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) := by
  have hba : 0 < (b : ℝ) - (a : ℝ) := sub_pos.mpr hab
  have h0 : 0 ≤ ((x : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) :=
    div_nonneg (sub_nonneg.mpr hx.1) hba.le
  have h1 : ((x : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) ≤ 1 :=
    div_le_one_of_le₀ (sub_le_sub_right (show (x : ℝ) ≤ (b : ℝ) from hx.2) (a : ℝ)) hba.le
  simp [rescaleToUnit, min_eq_right h1, max_eq_right h0]

private lemma rescaleToUnit_left {a b : unitInterval} (hab : (a : ℝ) < (b : ℝ)) :
    rescaleToUnit a b a = 0 := by
  ext
  rw [rescaleToUnit_val_of_mem_Icc hab ⟨le_rfl, hab.le⟩]
  simp

private lemma rescaleToUnit_right {a b : unitInterval} (hab : (a : ℝ) < (b : ℝ)) :
    rescaleToUnit a b b = 1 := by
  ext
  rw [rescaleToUnit_val_of_mem_Icc hab ⟨hab.le, le_rfl⟩]
  exact div_self (sub_pos.mpr hab).ne'

private lemma rescaleFromUnit_zero (a b : unitInterval) (hab : a ≤ b) :
    rescaleFromUnit a b hab 0 = a := by
  ext; simp [rescaleFromUnit]

private lemma rescaleFromUnit_one (a b : unitInterval) (hab : a ≤ b) :
    rescaleFromUnit a b hab 1 = b := by
  ext; simp [rescaleFromUnit]

private lemma rescaleFromUnit_rescaleToUnit {a b x : unitInterval} (hab : (a : ℝ) < (b : ℝ))
    (hx : x ∈ Set.Icc a b) :
    rescaleFromUnit a b hab.le (rescaleToUnit a b x) = x := by
  ext
  change (a : ℝ) + (rescaleToUnit a b x : ℝ) * ((b : ℝ) - (a : ℝ)) = (x : ℝ)
  rw [rescaleToUnit_val_of_mem_Icc hab hx, div_mul_cancel₀ _ (sub_pos.mpr hab).ne']
  ring

private lemma dist_rescaleToUnit_of_mem_Icc {a b x y : unitInterval} (hab : (a : ℝ) < (b : ℝ))
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    dist (rescaleToUnit a b x) (rescaleToUnit a b y) =
      ((b : ℝ) - (a : ℝ))⁻¹ * dist x y := by
  have hba : 0 < (b : ℝ) - (a : ℝ) := sub_pos.mpr hab
  rw [unitInterval_dist_eq, unitInterval_dist_eq,
    rescaleToUnit_val_of_mem_Icc hab hx, rescaleToUnit_val_of_mem_Icc hab hy]
  have hdiff : ((x : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) -
      ((y : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) =
      ((b : ℝ) - (a : ℝ))⁻¹ * ((x : ℝ) - (y : ℝ)) := by
    field_simp
    ring
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hba)]

private lemma nthNearest_finTwo_one_rescaleToUnit {a b s : unitInterval}
    (hab : (a : ℝ) < (b : ℝ)) (hs : s ∈ Set.Icc a b)
    (y : Fin 2 → unitInterval) (hy0 : y 0 ∈ Set.Icc a b) (hy1 : y 1 ∈ Set.Icc a b) :
    nthNearest (1 : Fin 2) (rescaleToUnit a b s) (fun i ↦ rescaleToUnit a b (y i)) =
      rescaleToUnit a b (nthNearest (1 : Fin 2) s y) := by
  have hinv_pos : 0 < ((b : ℝ) - (a : ℝ))⁻¹ := inv_pos.mpr (sub_pos.mpr hab)
  simp only [nthNearest_finTwo_one, dist_rescaleToUnit_of_mem_Icc hab hs hy0,
    dist_rescaleToUnit_of_mem_Icc hab hs hy1, mul_le_mul_iff_right₀ hinv_pos]
  split_ifs <;> rfl

/-- **Theorem `\ref{P:0122}` (Section 5)**: Every $\pi_{2,2}$-invariant probability distribution
$\theta$ on $[0,1]$ is either a point mass $\delta_s$ or a uniform two-point distribution
$\delta_{s_1, s_2} = \frac{1}{2}(\delta_{s_1} + \delta_{s_2})$. -/
theorem eq_dirac_or_twoPointMeasure_of_invariant_finTwo_one_unitInterval
    (θ : Measure unitInterval) [IsProbabilityMeasure θ]
    (hinv : (nearestOrderKernel θ (1 : Fin 2)).Invariant θ) :
    (∃ s : unitInterval, θ = Measure.dirac s) ∨
      (∃ s₁ s₂ : unitInterval, θ = twoPointMeasure s₁ s₂) := by
  let K : Set unitInterval := θ.support
  have hK_closed : IsClosed K := Measure.isClosed_support
  have hK_ne : K.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : θ Set.univ = 0 := by
      have hc : Kᶜ = Set.univ := by simp [hemp]
      rw [← hc]
      exact Measure.measure_compl_support
    rw [measure_univ] at h0
    exact one_ne_zero h0
  let a : unitInterval := sInf K
  let b : unitInterval := sSup K
  have ha_mem : a ∈ K := hK_closed.csInf_mem hK_ne (OrderBot.bddBelow K)
  have hb_mem : b ∈ K := hK_closed.csSup_mem hK_ne (OrderTop.bddAbove K)
  have hK_sub : K ⊆ Set.Icc a b := fun x hx ↦ ⟨csInf_le (OrderBot.bddBelow K) hx,
    le_csSup (OrderTop.bddAbove K) hx⟩
  have hIcc_compl : θ (Set.Icc a b)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hK_sub) Measure.measure_compl_support
  have hab_le : a ≤ b := (hK_sub ha_mem).2
  rcases eq_or_lt_of_le hab_le with hab_eq | hab_lt
  · refine Or.inl ⟨a, ?_⟩
    have hsing_compl : θ {a}ᶜ = 0 := by
      have heq_set : Set.Icc a b = {a} := by
        rw [← hab_eq, Set.Icc_self]
      rwa [heq_set] at hIcc_compl
    ext A hA
    rw [Measure.dirac_apply' _ hA]
    by_cases haA : a ∈ A
    · rw [Set.indicator_of_mem haA, Pi.one_apply]
      have ha_one : θ {a} = 1 := by
        have h1 := measure_add_measure_compl (μ := θ) (measurableSet_singleton a)
        rw [hsing_compl, add_zero, measure_univ] at h1
        exact h1
      have hA_eq : A = (A \ {a}) ∪ {a} := by
        ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨fun hx ↦ by
            by_cases hxa : x = a
            · exact Or.inr hxa
            · exact Or.inl ⟨hx, hxa⟩,
          fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2 ▸ haA)⟩
      have hd : Disjoint (A \ {a}) {a} := disjoint_sdiff_self_left
      have hdiff_zero : θ (A \ {a}) = 0 := by
        refine measure_mono_null (fun x hx ↦ ?_) hsing_compl
        rw [Set.mem_sdiff, Set.mem_singleton_iff] at hx
        exact hx.2
      rw [hA_eq, measure_union hd (measurableSet_singleton a), hdiff_zero, zero_add, ha_one]
    · rw [Set.indicator_of_notMem haA]
      refine measure_mono_null (fun x hxA ↦ ?_) hsing_compl
      intro hxa
      rw [Set.mem_singleton_iff] at hxa
      exact haA (hxa ▸ hxA)
  · refine Or.inr ⟨a, b, ?_⟩
    let φ := rescaleToUnit a b
    let ψ := rescaleFromUnit a b hab_le
    have hφ_meas : Measurable φ := (continuous_rescaleToUnit a b).measurable
    have hψ_meas : Measurable ψ := (continuous_rescaleFromUnit a b hab_le).measurable
    let θ' : Measure unitInterval := θ.map φ
    have hinv' : (nearestOrderKernel θ' (1 : Fin 2)).Invariant θ' := by
      rw [Kernel.Invariant]
      ext A hA
      rw [Measure.bind_apply hA (nearestOrderKernel θ' (1 : Fin 2)).aemeasurable,
        lintegral_map ((nearestOrderKernel θ' (1 : Fin 2)).measurable_coe hA) hφ_meas]
      have hae_s : ∀ᵐ s ∂θ,
          nearestOrderKernel θ' (1 : Fin 2) (φ s) A =
            nearestOrderKernel θ (1 : Fin 2) s (φ ⁻¹' A) := by
        filter_upwards [mem_ae_iff.mpr hIcc_compl] with s hs
        rw [nearestOrderKernel_apply_measurable θ' (1 : Fin 2) (φ s) hA,
          nearestOrderKernel_apply_measurable θ (1 : Fin 2) s (hA.preimage hφ_meas)]
        have h_prod : Measure.pi (fun _ : Fin 2 ↦ θ') =
            (Measure.pi fun _ : Fin 2 ↦ θ).map
              (fun (y : Fin 2 → unitInterval) (i : Fin 2) ↦ φ (y i)) :=
          (Measure.pi_map_pi (f := fun (_ : Fin 2) (x : unitInterval) ↦ φ x)
            fun _ ↦ hφ_meas.aemeasurable).symm
        have hcomp_m : Measurable (fun (y : Fin 2 → unitInterval) (i : Fin 2) ↦ φ (y i)) :=
          measurable_pi_iff.mpr fun i ↦ hφ_meas.comp (measurable_pi_apply i)
        rw [h_prod, Measure.map_apply hcomp_m ((measurable_nthNearest_apply (1 : Fin 2) (φ s)) hA)]
        refine measure_congr ?_
        rw [ae_eq_set]
        have hae_y : ∀ᵐ y ∂(Measure.pi fun _ : Fin 2 ↦ θ),
            y 0 ∈ Set.Icc a b ∧ y 1 ∈ Set.Icc a b := by
          rw [ae_iff]
          have hsub : {y : Fin 2 → unitInterval | ¬ (y 0 ∈ Set.Icc a b ∧ y 1 ∈ Set.Icc a b)} ⊆
              ((fun y : Fin 2 → unitInterval ↦ y 0) ⁻¹' (Set.Icc a b)ᶜ) ∪
              ((fun y : Fin 2 → unitInterval ↦ y 1) ⁻¹' (Set.Icc a b)ᶜ) := by
            intro y hy
            simp only [Set.mem_ofPred_eq, not_and_or, Set.mem_union, Set.mem_preimage,
              Set.mem_compl_iff] at hy ⊢
            exact hy
          refine measure_mono_null hsub (measure_union_null ?_ ?_)
          · have hmp0 := measurePreserving_eval (fun _ : Fin 2 ↦ θ) (0 : Fin 2)
            rw [← hmp0.measure_preimage measurableSet_Icc.compl.nullMeasurableSet] at hIcc_compl
            exact hIcc_compl
          · have hmp1 := measurePreserving_eval (fun _ : Fin 2 ↦ θ) (1 : Fin 2)
            rw [← hmp1.measure_preimage measurableSet_Icc.compl.nullMeasurableSet] at hIcc_compl
            exact hIcc_compl
        refine ⟨?_, ?_⟩
        · refine measure_mono_null (fun y ⟨hy1, hy2⟩ ↦ ?_) (ae_iff.mp hae_y)
          intro hyIcc
          have heq_y := nthNearest_finTwo_one_rescaleToUnit hab_lt hs y hyIcc.1 hyIcc.2
          simp only [Set.mem_preimage] at hy1 hy2
          rw [heq_y] at hy1
          exact hy2 hy1
        · refine measure_mono_null (fun y ⟨hy1, hy2⟩ ↦ ?_) (ae_iff.mp hae_y)
          intro hyIcc
          have heq_y := nthNearest_finTwo_one_rescaleToUnit hab_lt hs y hyIcc.1 hyIcc.2
          simp only [Set.mem_preimage] at hy1 hy2
          rw [heq_y] at hy2
          exact hy2 hy1
      rw [lintegral_congr_ae hae_s,
        ← Measure.bind_apply (hA.preimage hφ_meas) (nearestOrderKernel θ (1 : Fin 2)).aemeasurable,
        hinv.def, Measure.map_apply hφ_meas hA]
    have h0'_supp : (0 : unitInterval) ∈ θ'.support := by
      have hm := mem_support_map_of_continuous (continuous_rescaleToUnit a b) hφ_meas ha_mem
      rwa [rescaleToUnit_left hab_lt] at hm
    have h1'_supp : (1 : unitInterval) ∈ θ'.support := by
      have hm := mem_support_map_of_continuous (continuous_rescaleToUnit a b) hφ_meas hb_mem
      rwa [rescaleToUnit_right hab_lt] at hm
    have hθ'_eq : θ' = twoPointMeasure 0 1 :=
      eq_twoPointMeasure_zero_one_of_invariant_finTwo_one_of_zero_one_mem_support
        θ' hinv' h0'_supp h1'_supp
    have hmap_ψ_θ' : θ'.map ψ = θ := by
      rw [Measure.map_map hψ_meas hφ_meas]
      have hae_id : (ψ ∘ φ) =ᵐ[θ] id := by
        filter_upwards [mem_ae_iff.mpr hIcc_compl] with x hx
        exact rescaleFromUnit_rescaleToUnit hab_lt hx
      rw [Measure.map_congr hae_id, Measure.map_id]
    have hmap_ψ_tp : (twoPointMeasure 0 1).map ψ = twoPointMeasure a b := by
      ext A hA
      rw [Measure.map_apply hψ_meas hA]
      simp only [twoPointMeasure_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hA.preimage hψ_meas),
        Measure.dirac_apply' _ hA]
      have h0 : (ψ ⁻¹' A).indicator (1 : unitInterval → ℝ≥0∞) 0 = A.indicator 1 a := by
        by_cases h : a ∈ A <;> simp [Set.mem_preimage, ψ, rescaleFromUnit_zero, h]
      have h1 : (ψ ⁻¹' A).indicator (1 : unitInterval → ℝ≥0∞) 1 = A.indicator 1 b := by
        by_cases h : b ∈ A <;> simp [Set.mem_preimage, ψ, rescaleFromUnit_one, h]
      change 1 / 2 * (ψ ⁻¹' A).indicator 1 0 + 1 / 2 * (ψ ⁻¹' A).indicator 1 1 =
        1 / 2 * A.indicator 1 a + 1 / 2 * A.indicator 1 b
      rw [h0, h1]
    rw [← hmap_ψ_θ', hθ'_eq, hmap_ψ_tp]

/-- **Corollary to Theorem `\ref{P:0122}` and Theorem `\ref{P:k=2}` (Section 5)**: Every
$\pi_{1,2}$-invariant probability distribution $\theta$ on $[0,1]$ is either a point mass
$\delta_s$ or a uniform two-point distribution
$\delta_{s_1, s_2} = \frac{1}{2}(\delta_{s_1} + \delta_{s_2})$. -/
theorem eq_dirac_or_twoPointMeasure_of_invariant_finTwo_zero_unitInterval
    (θ : Measure unitInterval) [IsProbabilityMeasure θ]
    (hinv : (nearestOrderKernel θ (0 : Fin 2)).Invariant θ) :
    (∃ s : unitInterval, θ = Measure.dirac s) ∨
      (∃ s₁ s₂ : unitInterval, θ = twoPointMeasure s₁ s₂) :=
  eq_dirac_or_twoPointMeasure_of_invariant_finTwo_one_unitInterval θ
    ((nearestOrderKernel_finTwo_zero_invariant_iff_one θ).mp hinv)

end TheoremP0122

end Papers.arxiv_2404_01348
