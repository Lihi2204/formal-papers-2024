module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li, "A straightforward proof of
   the critical value in the Hegselmann-Krause model: up to one-half", arXiv:2408.03718,
   https://arxiv.org/abs/2408.03718. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_03718.CriticalValue

/-!
# Counterexamples for Proof-Step Errata in `arXiv:2408.03718`

Formalizes concrete counterexamples documenting the two proof-step errata recorded in
`README.md#formalization-notes` (neither affects the truth of
`Theorem \ref{thm:critical value}`):

1. **Lemma `\ref{connected initially}` intermediate tail bound**: the paper claims
   `P(𝒢(0) disconnected) ≤ (1 - ε)^{n - 2}` by fixing an arbitrary separation interval of length
   `ε`. Summing over multiple shifts of a gap of width `1/2` shows that for `ε = 1/2` and
   `n = 30`,
   `((1 : ℝ) - 1 / 2) ^ (30 - 2) <`
   `(uniformOpinionMeasure 30).real {x | ¬ (opinionGraph (1 / 2) x).Connected}`.
2. **Lemma `\ref{condition to preserve connectedness}` boundary `ε = 1/2`**: the single-midpoint
   event `ℋ_0` (`SingleMidpointConnWitness n (1/2) x₀`) requires `ε > 1/2` to hold with
   asymptotic probability `1`; at `ε = 1/2`, for `n = 3`,
   `(1 / 64 : ℝ) ≤ (uniformOpinionMeasure 3).real {x | ¬ SingleMidpointConnWitness 3 (1 / 2) x}`.

## Main declarations

- `Papers.arxiv_2408_03718.initial_disconnected_prob_gt_pow_sub_two`
- `Papers.arxiv_2408_03718.not_singleMidpointConnWitness_at_half_prob_pos`
-/

public section

namespace Papers.arxiv_2408_03718

open Filter MeasureTheory ProbabilityTheory Topology

section ErrataCounterexamples

/-- Measure of `[0, a) ∪ (b, 1]` for `0 ≤ a ≤ b ≤ 1` under `uniformUnitMeasure` equals
`a + (1 - b)`. -/
private lemma uniformUnitMeasure_real_Ico_union_Ioc {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    uniformUnitMeasure.real (Set.Ico 0 a ∪ Set.Ioc b 1) = a + (1 - b) := by
  have hdisj : Disjoint (Set.Ico (0 : ℝ) a) (Set.Ioc b 1) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [hx1.2, hx2.1]
  have hmeas_b : MeasurableSet (Set.Ioc b 1) := measurableSet_Ioc
  rw [MeasureTheory.measureReal_union hdisj hmeas_b]
  have h1 : uniformUnitMeasure.real (Set.Ico 0 a) = a := by
    rw [Measure.real, uniformUnitMeasure_def, Measure.restrict_apply measurableSet_Ico,
      Set.inter_eq_left.mpr
        (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl (hab.trans hb))),
      Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal ha]
  have h2 : uniformUnitMeasure.real (Set.Ioc b 1) = 1 - b := by
    rw [Measure.real, uniformUnitMeasure_def, Measure.restrict_apply measurableSet_Ioc,
      Set.inter_eq_left.mpr
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc (ha.trans hab) le_rfl)),
      Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hb)]
  rw [h1, h2]

/-- Product measure of `{x : Fin n → ℝ | ∀ i, x i ∈ S}` under `uniformOpinionMeasure n` equals
`(uniformUnitMeasure.real S) ^ n`. -/
private lemma uniformOpinionMeasure_real_pi_const (n : ℕ) (S : Set ℝ) :
    (uniformOpinionMeasure n).real {x : Fin n → ℝ | ∀ i : Fin n, x i ∈ S} =
      (uniformUnitMeasure.real S) ^ n := by
  have heq : {x : Fin n → ℝ | ∀ i : Fin n, x i ∈ S} = Set.univ.pi (fun _ : Fin n ↦ S) := by
    ext x; simp
  rw [heq, Measure.real, uniformOpinionMeasure_def, Measure.pi_pi]
  simp [Measure.real, ENNReal.toReal_pow]

/-- **Erratum 1 counterexample (`Lemma \ref{connected initially}` proof bound)**:
at `ε = 1/2` and `n = 30`, the probability that the initial opinion graph `opinionGraph (1/2) x`
is disconnected strictly exceeds `(1 - 1/2) ^ (30 - 2) = (1/2) ^ 28`. -/
theorem initial_disconnected_prob_gt_pow_sub_two :
    ((1 : ℝ) - 1 / 2) ^ (30 - 2) <
      (uniformOpinionMeasure 30).real
        {x : Fin 30 → ℝ | ¬ (opinionGraph (1 / 2) x).Connected} := by
  let U : Fin 7 → Set ℝ := fun k ↦
    Set.Ico 0 ((7 - (k.1 : ℝ)) / 16) ∪ Set.Ioc ((15 - (k.1 : ℝ)) / 16) 1
  let L : Fin 7 → Set ℝ := fun k ↦ Set.Ico 0 ((7 - (k.1 : ℝ)) / 16)
  let R : Fin 7 → Set ℝ := fun k ↦ Set.Ioc ((15 - (k.1 : ℝ)) / 16) 1
  let E : Fin 7 → Set (Fin 30 → ℝ) := fun k ↦
    {x : Fin 30 → ℝ | (∀ i, x i ∈ U k) ∧ (∃ i, x i ∈ L k) ∧ (∃ j, x j ∈ R k)}
  have hU_meas : ∀ k : Fin 7, MeasurableSet (U k) :=
    fun _ ↦ measurableSet_Ico.union measurableSet_Ioc
  have hL_meas : ∀ k : Fin 7, MeasurableSet (L k) := fun _ ↦ measurableSet_Ico
  have hR_meas : ∀ k : Fin 7, MeasurableSet (R k) := fun _ ↦ measurableSet_Ioc
  have hU_prob : ∀ k : Fin 7, uniformUnitMeasure.real (U k) = 1 / 2 := by
    intro k
    have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
    have hk : (k.1 : ℝ) ≤ 6 := by exact_mod_cast (by omega : k.1 ≤ 6)
    rw [uniformUnitMeasure_real_Ico_union_Ioc (by linarith) (by linarith) (by linarith)]
    ring
  have hL_prob : ∀ k : Fin 7, uniformUnitMeasure.real (L k) ≤ 7 / 16 := by
    intro k
    have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
    have hk6 : (k.1 : ℝ) ≤ 6 := by exact_mod_cast (by omega : k.1 ≤ 6)
    dsimp [L]
    rw [Measure.real, uniformUnitMeasure_def, Measure.restrict_apply measurableSet_Ico,
      Set.inter_eq_left.mpr (Set.Ico_subset_Icc_self.trans
        (Set.Icc_subset_Icc le_rfl (by linarith))),
      Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (by linarith)]
    linarith
  have hR_prob : ∀ k : Fin 7, uniformUnitMeasure.real (R k) ≤ 7 / 16 := by
    intro k
    have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
    have hk6 : (k.1 : ℝ) ≤ 6 := by exact_mod_cast (by omega : k.1 ≤ 6)
    dsimp [R]
    rw [Measure.real, uniformUnitMeasure_def, Measure.restrict_apply measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Icc_self.trans
        (Set.Icc_subset_Icc (by linarith) le_rfl)),
      Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
    linarith
  have hE_sub : (⋃ k : Fin 7, E k) ⊆
      {x : Fin 30 → ℝ | ¬ (opinionGraph (1 / 2) x).Connected} := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨k, hxU, ⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩
    intro hconn
    obtain ⟨w⟩ := hconn.preconnected i₀ j₀
    have hstay : ∀ {u v : Fin 30}, (opinionGraph (1 / 2) x).Walk u v →
        x u ∈ L k → x v ∈ L k := by
      intro u v w'
      induction w' with
      | nil => exact id
      | @cons a b c hadj _ ih =>
        intro ha
        rcases hxU b with hbL | hbR
        · exact ih hbL
        · exfalso
          rw [opinionGraph_adj, abs_le] at hadj
          linarith [ha.2, hbR.1]
    have hj₀L : x j₀ ∈ L k := hstay w hi₀
    linarith [hj₀L.2, hj₀.1]
  have hE_low : ∀ k : Fin 7,
      ((1 / 2 : ℝ) ^ 30 - 2 * (7 / 16 : ℝ) ^ 30) ≤ (uniformOpinionMeasure 30).real (E k) := by
    intro k
    let AllU := {x : Fin 30 → ℝ | ∀ i, x i ∈ U k}
    let AllL := {x : Fin 30 → ℝ | ∀ i, x i ∈ L k}
    let AllR := {x : Fin 30 → ℝ | ∀ i, x i ∈ R k}
    have hsub_all : AllU ⊆ E k ∪ AllL ∪ AllR := by
      intro x hx
      by_cases hexL : ∃ i, x i ∈ L k
      · by_cases hexR : ∃ j, x j ∈ R k
        · exact Or.inl (Or.inl ⟨hx, hexL, hexR⟩)
        · push Not at hexR
          refine Or.inl (Or.inr fun i ↦ ?_)
          rcases hx i with hL | hR
          · exact hL
          · exact absurd hR (hexR i)
      · push Not at hexL
        refine Or.inr fun i ↦ ?_
        rcases hx i with hL | hR
        · exact absurd hL (hexL i)
        · exact hR
    have hu1 :=
      MeasureTheory.measureReal_mono (h₂ := measure_ne_top (uniformOpinionMeasure 30) _) hsub_all
    have hu2 := MeasureTheory.measureReal_union_le (μ := uniformOpinionMeasure 30) (E k ∪ AllL) AllR
    have hu3 := MeasureTheory.measureReal_union_le (μ := uniformOpinionMeasure 30) (E k) AllL
    have hmU : (uniformOpinionMeasure 30).real AllU = (1 / 2 : ℝ) ^ 30 := by
      rw [uniformOpinionMeasure_real_pi_const 30 (U k), hU_prob k]
    have hmL : (uniformOpinionMeasure 30).real AllL ≤ (7 / 16 : ℝ) ^ 30 := by
      rw [uniformOpinionMeasure_real_pi_const 30 (L k)]
      exact pow_le_pow_left₀ MeasureTheory.measureReal_nonneg (hL_prob k) 30
    have hmR : (uniformOpinionMeasure 30).real AllR ≤ (7 / 16 : ℝ) ^ 30 := by
      rw [uniformOpinionMeasure_real_pi_const 30 (R k)]
      exact pow_le_pow_left₀ MeasureTheory.measureReal_nonneg (hR_prob k) 30
    linarith
  have hE_inter : ∀ j k : Fin 7, j.1 < k.1 →
      (uniformOpinionMeasure 30).real (E j ∩ E k) ≤ (7 / 16 : ℝ) ^ 30 := by
    intro j k hjk
    have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
    have hk6 : (k.1 : ℝ) ≤ 6 := by exact_mod_cast (by omega : k.1 ≤ 6)
    have hjk_real : (j.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast hjk
    have hsub_u : U j ∩ U k ⊆
        Set.Ico 0 ((7 - (k.1 : ℝ)) / 16) ∪ Set.Ioc ((15 - (j.1 : ℝ)) / 16) 1 := by
      intro y ⟨hyj, hyk⟩
      rcases hyj with hjL | hjR <;> rcases hyk with hkL | hkR
      · exact Or.inl hkL
      · exfalso; linarith [hjL.2, hkR.1]
      · exfalso; linarith [hkL.2, hjR.1]
      · exact Or.inr hjR
    have hsub_e : E j ∩ E k ⊆
        {x : Fin 30 → ℝ | ∀ i,
          x i ∈ Set.Ico 0 ((7 - (k.1 : ℝ)) / 16) ∪ Set.Ioc ((15 - (j.1 : ℝ)) / 16) 1} := by
      intro x ⟨hxj, hxk⟩ i
      exact hsub_u ⟨hxj.1 i, hxk.1 i⟩
    calc
      (uniformOpinionMeasure 30).real (E j ∩ E k) ≤
          (uniformOpinionMeasure 30).real {x : Fin 30 → ℝ | ∀ i,
            x i ∈ Set.Ico 0 ((7 - (k.1 : ℝ)) / 16) ∪ Set.Ioc ((15 - (j.1 : ℝ)) / 16) 1} :=
        MeasureTheory.measureReal_mono (h₂ := measure_ne_top (uniformOpinionMeasure 30) _) hsub_e
      _ = (uniformUnitMeasure.real
            (Set.Ico 0 ((7 - (k.1 : ℝ)) / 16) ∪ Set.Ioc ((15 - (j.1 : ℝ)) / 16) 1)) ^ 30 :=
        uniformOpinionMeasure_real_pi_const 30 _
      _ ≤ (7 / 16 : ℝ) ^ 30 := by
        refine pow_le_pow_left₀ MeasureTheory.measureReal_nonneg ?_ 30
        rw [uniformUnitMeasure_real_Ico_union_Ioc (by linarith) (by linarith) (by linarith)]
        linarith
  have hE_meas : ∀ k : Fin 7, MeasurableSet (E k) := by
    intro k
    have h1 : MeasurableSet {x : Fin 30 → ℝ | ∀ i, x i ∈ U k} := by
      have : {x : Fin 30 → ℝ | ∀ i, x i ∈ U k} =
          ⋂ i : Fin 30, (fun x : Fin 30 → ℝ ↦ x i) ⁻¹' U k := by
        ext x; simp
      rw [this]
      exact MeasurableSet.iInter fun i ↦ (hU_meas k).preimage (measurable_pi_apply i)
    have h2 : MeasurableSet {x : Fin 30 → ℝ | ∃ i, x i ∈ L k} := by
      have : {x : Fin 30 → ℝ | ∃ i, x i ∈ L k} =
          ⋃ i : Fin 30, (fun x : Fin 30 → ℝ ↦ x i) ⁻¹' L k := by
        ext x; simp
      rw [this]
      exact MeasurableSet.iUnion fun i ↦ (hL_meas k).preimage (measurable_pi_apply i)
    have h3 : MeasurableSet {x : Fin 30 → ℝ | ∃ j, x j ∈ R k} := by
      have : {x : Fin 30 → ℝ | ∃ j, x j ∈ R k} =
          ⋃ j : Fin 30, (fun x : Fin 30 → ℝ ↦ x j) ⁻¹' R k := by
        ext x; simp
      rw [this]
      exact MeasurableSet.iUnion fun j ↦ (hR_meas k).preimage (measurable_pi_apply j)
    have heq : E k = {x : Fin 30 → ℝ | ∀ i, x i ∈ U k} ∩
        ({x : Fin 30 → ℝ | ∃ i, x i ∈ L k} ∩ {x : Fin 30 → ℝ | ∃ j, x j ∈ R k}) := by
      ext x; simp [E]
    rw [heq]
    exact h1.inter (h2.inter h3)
  have hbonf : ∀ m ≤ 7,
      (∑ k ∈ Finset.univ.filter (fun k : Fin 7 ↦ k.1 < m),
          (uniformOpinionMeasure 30).real (E k)) -
        (∑ k ∈ Finset.univ.filter (fun k : Fin 7 ↦ k.1 < m),
          ∑ j ∈ Finset.univ.filter (fun j : Fin 7 ↦ j.1 < k.1),
            (uniformOpinionMeasure 30).real (E j ∩ E k)) ≤
        (uniformOpinionMeasure 30).real
          (⋃ k ∈ Finset.univ.filter (fun k : Fin 7 ↦ k.1 < m), E k) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      let km : Fin 7 := ⟨m, by omega⟩
      have hfilt : Finset.univ.filter (fun k : Fin 7 ↦ k.1 < m + 1) =
          insert km (Finset.univ.filter (fun k : Fin 7 ↦ k.1 < m)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, km]
        omega
      have hnotmem : km ∉ Finset.univ.filter (fun k : Fin 7 ↦ k.1 < m) := by simp [km]
      rw [hfilt, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, Finset.set_biUnion_insert]
      let Prev := ⋃ k ∈ Finset.univ.filter (fun k : Fin 7 ↦ k.1 < m), E k
      have hPrev_meas : MeasurableSet Prev :=
        Finset.measurableSet_biUnion _ fun k _ ↦ hE_meas k
      have hadd : (uniformOpinionMeasure 30).real (E km ∪ Prev) +
          (uniformOpinionMeasure 30).real (E km ∩ Prev) =
          (uniformOpinionMeasure 30).real (E km) + (uniformOpinionMeasure 30).real Prev :=
        MeasureTheory.measureReal_union_add_inter
          (h₂ := measure_ne_top (uniformOpinionMeasure 30) _) hPrev_meas
      have hinter_le : (uniformOpinionMeasure 30).real (E km ∩ Prev) ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin 7 ↦ j.1 < km.1),
            (uniformOpinionMeasure 30).real (E j ∩ E km) := by
        have heq_i : E km ∩ Prev =
            ⋃ j ∈ Finset.univ.filter (fun j : Fin 7 ↦ j.1 < km.1), (E j ∩ E km) := by
          ext x
          simp only [Prev, Set.mem_inter_iff, Set.mem_iUnion, exists_prop, Finset.mem_filter,
            Finset.mem_univ, true_and, km]
          constructor
          · rintro ⟨hxkm, j, hj, hxj⟩
            exact ⟨j, hj, hxj, hxkm⟩
          · rintro ⟨j, hj, hxj, hxkm⟩
            exact ⟨hxkm, j, hj, hxj⟩
        rw [heq_i]
        exact MeasureTheory.measureReal_biUnion_finset_le _ _
      linarith
  have hbonf7 := hbonf 7 le_rfl
  have hfilt7 : Finset.univ.filter (fun k : Fin 7 ↦ k.1 < 7) = Finset.univ := by
    ext k; simp
  have huniv_eq : (⋃ k ∈ (Finset.univ : Finset (Fin 7)), E k) = (⋃ k : Fin 7, E k) := by
    ext x; simp
  simp only [hfilt7, huniv_eq] at hbonf7
  have hsum1 : 7 * ((1 / 2 : ℝ) ^ 30 - 2 * (7 / 16 : ℝ) ^ 30) ≤
      ∑ k : Fin 7, (uniformOpinionMeasure 30).real (E k) := by
    calc
      7 * ((1 / 2 : ℝ) ^ 30 - 2 * (7 / 16 : ℝ) ^ 30) =
          ∑ _k : Fin 7, ((1 / 2 : ℝ) ^ 30 - 2 * (7 / 16 : ℝ) ^ 30) := by simp; ring
      _ ≤ ∑ k : Fin 7, (uniformOpinionMeasure 30).real (E k) :=
        Finset.sum_le_sum fun k _ ↦ hE_low k
  have hsum2 : ∑ k : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 ↦ j.1 < k.1),
      (uniformOpinionMeasure 30).real (E j ∩ E k) ≤ 21 * (7 / 16 : ℝ) ^ 30 := by
    calc
      ∑ k : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 ↦ j.1 < k.1),
          (uniformOpinionMeasure 30).real (E j ∩ E k) ≤
        ∑ k : Fin 7, ∑ _j ∈ Finset.univ.filter (fun j : Fin 7 ↦ j.1 < k.1), (7 / 16 : ℝ) ^ 30 :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j hj ↦
          hE_inter j k (Finset.mem_filter.mp hj).2
      _ = (∑ k : Fin 7, ((Finset.univ.filter (fun j : Fin 7 ↦ j.1 < k.1)).card : ℝ)) *
            (7 / 16 : ℝ) ^ 30 := by
        simp [Finset.sum_mul]
      _ = 21 * (7 / 16 : ℝ) ^ 30 := by
        have h21_nat :
            (∑ k : Fin 7, (Finset.univ.filter (fun j : Fin 7 ↦ j.1 < k.1)).card) = 21 := by
          decide
        have h21 :
            (∑ k : Fin 7, ((Finset.univ.filter (fun j : Fin 7 ↦ j.1 < k.1)).card : ℝ)) = 21 := by
          exact_mod_cast h21_nat
        rw [h21]
  have hmono :=
    MeasureTheory.measureReal_mono (h₂ := measure_ne_top (uniformOpinionMeasure 30) _) hE_sub
  have hnum : ((1 : ℝ) - 1 / 2) ^ (30 - 2) <
      7 * ((1 / 2 : ℝ) ^ 30 - 2 * (7 / 16 : ℝ) ^ 30) - 21 * (7 / 16 : ℝ) ^ 30 := by
    norm_num
  linarith

/-- **Erratum 2 counterexample (`Lemma \ref{condition to preserve connectedness}` at `ε = 1/2`)**:
for `n = 3` and `ε = 1/2`, the single-midpoint event `ℋ_0` (`SingleMidpointConnWitness 3 (1/2) x`)
fails on a set of probability at least `1 / 64 > 0`. -/
theorem not_singleMidpointConnWitness_at_half_prob_pos :
    (1 / 64 : ℝ) ≤
      (uniformOpinionMeasure 3).real
        {x : Fin 3 → ℝ | ¬ SingleMidpointConnWitness 3 (1 / 2) x} := by
  let Box : Set (Fin 3 → ℝ) :=
    {x : Fin 3 → ℝ | x 0 ∈ Set.Ico (0 : ℝ) (1 / 4) ∧
      x 1 ∈ Set.Ioc (3 / 4 : ℝ) 1 ∧ x 2 ∈ Set.Ioc (3 / 4 : ℝ) 1}
  have hsub : Box ⊆ {x : Fin 3 → ℝ | ¬ SingleMidpointConnWitness 3 (1 / 2) x} := by
    intro x ⟨hx0, hx1, hx2⟩ hw
    rcases singleMidpointConnWitness_iff.mp hw with ⟨_, h1, _⟩
    let u₀ : Fin 3 := Tuple.sort x ⟨0, by omega⟩
    let um : Fin 3 := Tuple.sort x ⟨(3 + 1) / 2 - 1, by omega⟩
    have hu₀_le : x u₀ ≤ x 0 := by
      have h := sortedOpinion_monotone x (a := ⟨0, by omega⟩) (b := (Tuple.sort x).symm 0)
        (Fin.mk_le_mk.mpr (Nat.zero_le _))
      simpa [sortedOpinion_def, u₀] using h
    have hum_gt : 3 / 4 < x um := by
      by_contra hle
      push Not at hle
      have h0_le : sortedOpinion x ⟨0, by omega⟩ ≤ 3 / 4 := by
        have hlt34 : x u₀ ≤ 3 / 4 := by linarith [hu₀_le, hx0.2]
        simpa [sortedOpinion_def, u₀] using hlt34
      have h1_le : sortedOpinion x ⟨1, by omega⟩ ≤ 3 / 4 := by
        simpa [sortedOpinion_def, um] using hle
      have hcard_ge :
          2 ≤ (Finset.univ.filter fun j : Fin 3 ↦ sortedOpinion x j ≤ 3 / 4).card := by
        have hsub2 : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin 3)) ⊆
            Finset.univ.filter fun j : Fin 3 ↦ sortedOpinion x j ≤ 3 / 4 := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;>
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
        calc
          2 = ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin 3)).card := by decide
          _ ≤ (Finset.univ.filter fun j : Fin 3 ↦ sortedOpinion x j ≤ 3 / 4).card :=
            Finset.card_le_card hsub2
      have hcard_eq : (Finset.univ.filter fun j : Fin 3 ↦ sortedOpinion x j ≤ 3 / 4).card =
          (Finset.univ.filter fun i : Fin 3 ↦ x i ≤ 3 / 4).card := by
        refine Finset.card_bij (fun j _ ↦ Tuple.sort x j) ?_ ?_ ?_
        · intro j hj
          have hjb : x (Tuple.sort x j) ≤ 3 / 4 := by
            simpa [sortedOpinion_def] using (Finset.mem_filter.mp hj).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjb⟩
        · intro _ _ _ _ h
          exact (Tuple.sort x).injective h
        · intro i hi
          refine ⟨(Tuple.sort x).symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            (Tuple.sort x).apply_symm_apply i⟩
          simpa [sortedOpinion_def] using (Finset.mem_filter.mp hi).2
      have hsub1 : (Finset.univ.filter fun i : Fin 3 ↦ x i ≤ 3 / 4) ⊆ ({0} : Finset (Fin 3)) := by
        intro i hi
        have hxi := (Finset.mem_filter.mp hi).2
        fin_cases i
        · simp
        · change x 1 ≤ 3 / 4 at hxi; linarith [hx1.1]
        · change x 2 ≤ 3 / 4 at hxi; linarith [hx2.1]
      have hle1 : (Finset.univ.filter fun i : Fin 3 ↦ x i ≤ 3 / 4).card ≤ 1 :=
        (Finset.card_le_card hsub1).trans (by simp)
      omega
    have hadj := (edgeOverlapGood_iff.mp h1).1
    rw [abs_le] at hadj
    linarith [hx0.2, hum_gt, hadj.1]
  have hbox_meas : (uniformOpinionMeasure 3).real Box = 1 / 64 := by
    let S : Fin 3 → Set ℝ := ![Set.Ico 0 (1 / 4), Set.Ioc (3 / 4) 1, Set.Ioc (3 / 4) 1]
    have heq : Box = Set.univ.pi S := by
      ext x
      constructor
      · rintro ⟨h0, h1, h2⟩ i _
        fin_cases i <;> assumption
      · intro h
        exact ⟨h 0 (Set.mem_univ _), h 1 (Set.mem_univ _), h 2 (Set.mem_univ _)⟩
    rw [heq, Measure.real, uniformOpinionMeasure_def, Measure.pi_pi]
    have h0 : (uniformUnitMeasure (Set.Ico (0 : ℝ) (1 / 4))).toReal = 1 / 4 := by
      rw [uniformUnitMeasure_def, Measure.restrict_apply measurableSet_Ico,
        Set.inter_eq_left.mpr
          (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl (by norm_num))),
        Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (by norm_num)]
    have h1 : (uniformUnitMeasure (Set.Ioc (3 / 4 : ℝ) 1)).toReal = 1 / 4 := by
      rw [uniformUnitMeasure_def, Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_left.mpr
          (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc (by norm_num) le_rfl)),
        Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    simp only [Fin.prod_univ_three, S, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, ENNReal.toReal_mul]
    rw [h0, h1]
    norm_num
  calc
    (1 / 64 : ℝ) = (uniformOpinionMeasure 3).real Box := hbox_meas.symm
    _ ≤ (uniformOpinionMeasure 3).real
          {x : Fin 3 → ℝ | ¬ SingleMidpointConnWitness 3 (1 / 2) x} :=
      MeasureTheory.measureReal_mono (h₂ := measure_ne_top (uniformOpinionMeasure 3) _) hsub

end ErrataCounterexamples

end Papers.arxiv_2408_03718
