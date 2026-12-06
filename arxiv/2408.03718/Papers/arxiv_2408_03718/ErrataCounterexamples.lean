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
`README.md#formalization-notes` (neither affects the truth of Theorem 1, `main.tex:94`):

1. **Lemma 9 (`main.tex:178`) intermediate tail bound**: the paper claims
   `P(𝒢(0) disconnected) ≤ (1 - ε)^{n - 2}` by fixing an arbitrary separation interval of length
   `ε`. Summing over multiple shifts of a gap of width `1/2` shows that for `ε = 1/2` and
   `n = 30`,
   `((1 : ℝ) - 1 / 2) ^ (30 - 2) <`
   `(uniformOpinionMeasure 30).real {x | ¬ (opinionGraph (1 / 2) x).Connected}`.
2. **Lemma 10 (`main.tex:185`) failure on `1/2 ≤ ε < 2/3`**: the
   single-midpoint event `ℋ_0` (`SingleMidpointConnWitness n ε x₀`) requires `ε > 2/3` to hold
   with asymptotic probability `1`:
   - For `n = 3` and `ε = 1/2`,
     `(1 / 64 : ℝ) ≤ (uniformOpinionMeasure 3).real {x | ¬ SingleMidpointConnWitness 3 (1 / 2) x}`.
   - Asymptotically, for every `ε < 2/3` (in particular all `1/2 ≤ ε < 2/3`),
     `P(¬ SingleMidpointConnWitness n ε x) → 1` and
     `P(¬ ∀ t, SingleMidpointConnWitness n ε (hkOrbit ε x₀ t)) → 1` as `n → ∞`.

## Main declarations

- `Papers.arxiv_2408_03718.initial_disconnected_prob_gt_pow_sub_two`
- `Papers.arxiv_2408_03718.not_singleMidpointConnWitness_at_half_prob_pos`
- `Papers.arxiv_2408_03718.tendsto_prob_not_singleMidpointConnWitness_of_lt_two_thirds`
- `Papers.arxiv_2408_03718.tendsto_prob_not_forall_singleMidpointConnWitness_of_lt_two_thirds`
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

/-- **Erratum 1 counterexample (Lemma 9 proof bound, `main.tex:182`)**:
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

/-- **Erratum 2 counterexample (Lemma 10 at `ε = 1/2`, `main.tex:185`)**:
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

/-- **Erratum 2 asymptotic counterexample (Lemma 10, `main.tex:185`)**:
for every `ε < 2/3` (in particular throughout `[1/2, 2/3)`), the single-midpoint event
`ℋ_0` (`SingleMidpointConnWitness n ε x`) fails with probability tending to `1` as `n → ∞`. -/
theorem tendsto_prob_not_singleMidpointConnWitness_of_lt_two_thirds {ε : ℝ} (hε : ε < 2 / 3) :
    Filter.Tendsto
      (fun n : ℕ ↦ (uniformOpinionMeasure n).real
        {x : Fin n → ℝ | ¬ SingleMidpointConnWitness n ε x})
      Filter.atTop (nhds 1) := by
  have hexp_zero : ∀ c : ℝ, 0 < c →
      Filter.Tendsto (fun n : ℕ ↦ Real.exp (-(c * (n : ℝ)))) Filter.atTop (nhds 0) := by
    intro c hc
    exact Real.tendsto_exp_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop))
  by_cases hε_half : ε < 1 / 2
  · let δ : ℝ := min (1 / 8) ((1 / 2 - ε) / 4)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ_le_eighth : δ ≤ 1 / 8 := min_le_left _ _
    have hδ_le_gap : δ ≤ (1 / 2 - ε) / 4 := min_le_right _ _
    let N₀ : ℕ := max 16 ⌈2 / δ⌉₊
    have hbound : ∀ n : ℕ, N₀ ≤ n →
        1 - (Real.exp (-(δ * n)) +
            Real.exp (-((1 / 2 - δ) * n) * ((δ / 2) / (1 / 2 - δ)) ^ 2 / 3)) ≤
          (uniformOpinionMeasure n).real
            {x : Fin n → ℝ | ¬ SingleMidpointConnWitness n ε x} := by
      intro n hnN
      have hn : 16 ≤ n := (le_max_left 16 _).trans hnN
      have hceil_n : ⌈2 / δ⌉₊ ≤ n := (le_max_right 16 _).trans hnN
      have hδn_ge2 : 2 ≤ δ * n := by
        have hceil_le : 2 / δ ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_n)
        rw [div_le_iff₀ hδ_pos] at hceil_le
        linarith
      let A := {x : Fin n → ℝ | ¬ SingleMidpointConnWitness n ε x}
      let B₀ := {x : Fin n → ℝ | ¬ ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1}
      let B₁ := {x : Fin n → ℝ | intervalCount 0 δ x = 0}
      let B₃ := {x : Fin n → ℝ | (1 + (δ / 2) / (1 / 2 - δ)) * ((1 / 2 - δ) * n) ≤
        (intervalCount 0 (1 / 2 - δ) x : ℝ)}
      have hcompl_sub : Aᶜ ⊆ B₀ ∪ B₁ ∪ B₃ := by
        intro x hx
        by_cases hx01 : ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1
        · by_cases h1 : intervalCount 0 δ x = 0
          · exact Or.inl (Or.inr h1)
          · by_cases h3 : (1 + (δ / 2) / (1 / 2 - δ)) * ((1 / 2 - δ) * n) ≤
                (intervalCount 0 (1 / 2 - δ) x : ℝ)
            · exact Or.inr h3
            · exfalso
              have hw : SingleMidpointConnWitness n ε x := by simpa [A] using hx
              rcases singleMidpointConnWitness_iff.mp hw with ⟨_, h12, _⟩
              push Not at h3
              let u₀ : Fin n := Tuple.sort x ⟨0, by omega⟩
              let um : Fin n := Tuple.sort x ⟨(n + 1) / 2 - 1, by omega⟩
              have hu₀_le : x u₀ ≤ δ := by
                simpa [sortedOpinion_def, u₀] using
                  sortedOpinion_le_of_lt_intervalCount hx01 (Nat.pos_of_ne_zero h1)
              have hcnt_low_le :
                  intervalCount 0 (1 / 2 - δ) x ≤
                    (⟨(n + 1) / 2 - 1, by omega⟩ : Fin n).1 := by
                have h1' : (intervalCount 0 (1 / 2 - δ) x : ℝ) < (1 / 2 - δ / 2) * n := by
                  have hden : 1 / 2 - δ ≠ 0 := by linarith
                  have heq : (1 + (δ / 2) / (1 / 2 - δ)) * ((1 / 2 - δ) * n) =
                      (1 / 2 - δ / 2) * n := by
                    rw [add_mul, one_mul, ← mul_assoc, div_mul_cancel₀ _ hden]
                    ring
                  linarith
                have h2' : (1 / 2 - δ / 2) * n ≤ ((n + 1) / 2 - 1 : ℕ) := by
                  have hnat : n - 2 ≤ 2 * ((n + 1) / 2 - 1) := by omega
                  have hcast : ((n - 2 : ℕ) : ℝ) ≤ 2 * (((n + 1) / 2 - 1 : ℕ) : ℝ) := by
                    exact_mod_cast hnat
                  have hnsub : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 :=
                    Nat.cast_sub (by omega : 2 ≤ n)
                  linarith
                exact Nat.cast_le.mp (h1'.le.trans h2')
              have hum_ge : 1 / 2 - δ ≤ x um := by
                simpa [sortedOpinion_def, um] using
                  le_sortedOpinion_of_intervalCount_le hx01 hcnt_low_le
              have hadj := (edgeOverlapGood_iff.mp h12).1
              rw [abs_le] at hadj
              dsimp only [u₀, um] at hu₀_le hum_ge
              linarith [hadj.1]
        · exact Or.inl (Or.inl hx01)
      have hmeas_compl : (uniformOpinionMeasure n).real Aᶜ ≤
          Real.exp (-(δ * n)) +
            Real.exp (-((1 / 2 - δ) * n) * ((δ / 2) / (1 / 2 - δ)) ^ 2 / 3) := by
        have hu1 := MeasureTheory.measureReal_mono
          (h₂ := measure_ne_top (uniformOpinionMeasure n) _) hcompl_sub
        have hu2 := MeasureTheory.measureReal_union_le (μ := uniformOpinionMeasure n) (B₀ ∪ B₁) B₃
        have hu3 := MeasureTheory.measureReal_union_le (μ := uniformOpinionMeasure n) B₀ B₁
        have hb0 : (uniformOpinionMeasure n).real B₀ = 0 :=
          uniformOpinionMeasure_real_not_all_mem_Icc n
        have hb1 : (uniformOpinionMeasure n).real B₁ ≤ Real.exp (-(δ * n)) := by
          simpa [B₁] using intervalCount_eq_zero_prob_le n le_rfl hδ_pos.le (by linarith)
        have hb3 : (uniformOpinionMeasure n).real B₃ ≤
            Real.exp (-((1 / 2 - δ) * n) * ((δ / 2) / (1 / 2 - δ)) ^ 2 / 3) := by
          have hhalf_sub : 0 < 1 / 2 - δ := by linarith
          have hd0 : 0 ≤ (δ / 2) / (1 / 2 - δ) := by positivity
          have hd1 : (δ / 2) / (1 / 2 - δ) ≤ 1 := by
            rw [div_le_one (by linarith)]
            linarith
          simpa [B₃] using intervalCount_ge_prob_le n le_rfl (by linarith) (by linarith) hd0 hd1
        linarith
      have huniv : (uniformOpinionMeasure n).real Set.univ ≤
          (uniformOpinionMeasure n).real A + (uniformOpinionMeasure n).real Aᶜ := by
        rw [← Set.union_compl_self A]
        exact MeasureTheory.measureReal_union_le _ _
      have huniv1 : (uniformOpinionMeasure n).real Set.univ = 1 := by simp
      linarith
    have hlim_low : Filter.Tendsto
        (fun n : ℕ ↦ 1 - (Real.exp (-(δ * n)) +
            Real.exp (-((1 / 2 - δ) * n) * ((δ / 2) / (1 / 2 - δ)) ^ 2 / 3)))
        Filter.atTop (nhds 1) := by
      have ht1 := hexp_zero δ hδ_pos
      have ht3 : Filter.Tendsto
          (fun n : ℕ ↦ Real.exp (-((1 / 2 - δ) * (n : ℝ)) * ((δ / 2) / (1 / 2 - δ)) ^ 2 / 3))
          Filter.atTop (nhds 0) := by
        have hhalf_sub : 0 < 1 / 2 - δ := by linarith
        have hc : 0 < (1 / 2 - δ) * ((δ / 2) / (1 / 2 - δ)) ^ 2 / 3 := by positivity
        convert hexp_zero _ hc using 2 with n
        ring_nf
      simpa using tendsto_const_nhds.sub (ht1.add ht3)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop N₀] with n hn using hbound n hn
    · filter_upwards with n
      have hle := MeasureTheory.measureReal_mono (h₂ := measure_ne_top (uniformOpinionMeasure n) _)
        (Set.subset_univ {x : Fin n → ℝ | ¬ SingleMidpointConnWitness n ε x})
      simp at hle
      simp
  · push Not at hε_half
    let δ : ℝ := min (1 / 16) ((2 / 3 - ε) / 8)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ_le_sixteenth : δ ≤ 1 / 16 := min_le_left _ _
    have hδ_le_gap : δ ≤ (2 / 3 - ε) / 8 := min_le_right _ _
    let d₁ : ℝ := δ / (ε + δ)
    let d₂ : ℝ := δ / (1 - 2 * δ)
    have hd₁_nonneg : 0 ≤ d₁ := by positivity
    have hd₁_le_one : d₁ ≤ 1 := by
      dsimp [d₁]
      rw [div_le_one (by linarith)]
      linarith
    have hd₂_nonneg : 0 ≤ d₂ := by
      dsimp [d₂]
      exact div_nonneg hδ_pos.le (by linarith)
    let N₀ : ℕ := max 16 ⌈2 / δ⌉₊
    have hbound : ∀ n : ℕ, N₀ ≤ n →
        1 - (Real.exp (-(δ * n)) +
            Real.exp (-((1 / 2 - δ) * n) * ((δ / 2) / (1 / 2 - δ)) ^ 2 / 3) +
            Real.exp (-((1 / 2 + δ) * n) * ((δ / 2) / (1 / 2 + δ)) ^ 2 / 2) +
            Real.exp (-((ε + δ) * n) * d₁ ^ 2 / 3) +
            Real.exp (-((1 - 2 * δ) * n) * d₂ ^ 2 / 2)) ≤
          (uniformOpinionMeasure n).real
            {x : Fin n → ℝ | ¬ SingleMidpointConnWitness n ε x} := by
      intro n hnN
      have hn : 16 ≤ n := (le_max_left 16 _).trans hnN
      have hceil_n : ⌈2 / δ⌉₊ ≤ n := (le_max_right 16 _).trans hnN
      have hδn_ge2 : 2 ≤ δ * n := by
        have hceil_le : 2 / δ ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_n)
        rw [div_le_iff₀ hδ_pos] at hceil_le
        linarith
      let A := {x : Fin n → ℝ | ¬ SingleMidpointConnWitness n ε x}
      let B₀ := {x : Fin n → ℝ | ¬ ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1}
      let B₁ := {x : Fin n → ℝ | intervalCount 0 δ x = 0}
      let B₃ := {x : Fin n → ℝ | (1 + (δ / 2) / (1 / 2 - δ)) * ((1 / 2 - δ) * n) ≤
        (intervalCount 0 (1 / 2 - δ) x : ℝ)}
      let B₄ := {x : Fin n → ℝ | (intervalCount 0 (1 / 2 + δ) x : ℝ) ≤
        (1 - (δ / 2) / (1 / 2 + δ)) * ((1 / 2 + δ) * n)}
      let B₅ := {x : Fin n → ℝ | (1 + d₁) * ((ε + δ) * n) ≤ (intervalCount 0 (ε + δ) x : ℝ)}
      let B₆ := {x : Fin n → ℝ | (intervalCount δ (1 - δ) x : ℝ) ≤ (1 - d₂) * ((1 - 2 * δ) * n)}
      have hcompl_sub : Aᶜ ⊆ B₀ ∪ B₁ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆ := by
        intro x hx
        by_cases hx01 : ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1
        · by_cases h1 : intervalCount 0 δ x = 0
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h1))))
          · by_cases h3 : (1 + (δ / 2) / (1 / 2 - δ)) * ((1 / 2 - δ) * n) ≤
                (intervalCount 0 (1 / 2 - δ) x : ℝ)
            · exact Or.inl (Or.inl (Or.inl (Or.inr h3)))
            · by_cases h4 : (intervalCount 0 (1 / 2 + δ) x : ℝ) ≤
                  (1 - (δ / 2) / (1 / 2 + δ)) * ((1 / 2 + δ) * n)
              · exact Or.inl (Or.inl (Or.inr h4))
              · by_cases h5 : (1 + d₁) * ((ε + δ) * n) ≤ (intervalCount 0 (ε + δ) x : ℝ)
                · exact Or.inl (Or.inr h5)
                · by_cases h6 : (intervalCount δ (1 - δ) x : ℝ) ≤
                      (1 - d₂) * ((1 - 2 * δ) * n)
                  · exact Or.inr h6
                  · exfalso
                    have hw : SingleMidpointConnWitness n ε x := by simpa [A] using hx
                    rcases singleMidpointConnWitness_iff.mp hw with ⟨_, h12, _⟩
                    push Not at h3 h4 h5 h6
                    let u₀ : Fin n := Tuple.sort x ⟨0, by omega⟩
                    let um : Fin n := Tuple.sort x ⟨(n + 1) / 2 - 1, by omega⟩
                    have hu₀_le : x u₀ ≤ δ := by
                      simpa [sortedOpinion_def, u₀] using
                        sortedOpinion_le_of_lt_intervalCount hx01 (Nat.pos_of_ne_zero h1)
                    have hcnt_low_le :
                        intervalCount 0 (1 / 2 - δ) x ≤
                          (⟨(n + 1) / 2 - 1, by omega⟩ : Fin n).1 := by
                      have h1' : (intervalCount 0 (1 / 2 - δ) x : ℝ) < (1 / 2 - δ / 2) * n := by
                        have hden : 1 / 2 - δ ≠ 0 := by linarith
                        have heq : (1 + (δ / 2) / (1 / 2 - δ)) * ((1 / 2 - δ) * n) =
                            (1 / 2 - δ / 2) * n := by
                          rw [add_mul, one_mul, ← mul_assoc, div_mul_cancel₀ _ hden]
                          ring
                        linarith
                      have h2' : (1 / 2 - δ / 2) * n ≤ ((n + 1) / 2 - 1 : ℕ) := by
                        have hnat : n - 2 ≤ 2 * ((n + 1) / 2 - 1) := by omega
                        have hcast : ((n - 2 : ℕ) : ℝ) ≤ 2 * (((n + 1) / 2 - 1 : ℕ) : ℝ) := by
                          exact_mod_cast hnat
                        have hnsub : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 :=
                          Nat.cast_sub (by omega : 2 ≤ n)
                        linarith
                      exact Nat.cast_le.mp (h1'.le.trans h2')
                    have hum_ge : 1 / 2 - δ ≤ x um := by
                      simpa [sortedOpinion_def, um] using
                        le_sortedOpinion_of_intervalCount_le hx01 hcnt_low_le
                    have hcnt_high_gt :
                        (⟨(n + 1) / 2 - 1, by omega⟩ : Fin n).1 <
                          intervalCount 0 (1 / 2 + δ) x := by
                      have h1' : (1 / 2 + δ / 2) * n < (intervalCount 0 (1 / 2 + δ) x : ℝ) := by
                        have hden : 1 / 2 + δ ≠ 0 := by linarith
                        have heq : (1 - (δ / 2) / (1 / 2 + δ)) * ((1 / 2 + δ) * n) =
                            (1 / 2 + δ / 2) * n := by
                          rw [sub_mul, one_mul, ← mul_assoc, div_mul_cancel₀ _ hden]
                          ring
                        linarith
                      have h2' : (((n + 1) / 2 - 1 : ℕ) : ℝ) < (1 / 2 + δ / 2) * n := by
                        have hcast : (((n + 1) / 2 - 1 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
                          have hle : 2 * ((n + 1) / 2 - 1) ≤ n := by omega
                          have hle' : ((2 * ((n + 1) / 2 - 1) : ℕ) : ℝ) ≤ (n : ℝ) :=
                            Nat.cast_le.mpr hle
                          push_cast at hle'
                          linarith
                        nlinarith
                      exact Nat.cast_lt.mp (h2'.trans h1')
                    have hum_le : x um ≤ 1 / 2 + δ := by
                      simpa [sortedOpinion_def, um] using
                        sortedOpinion_le_of_lt_intervalCount hx01 hcnt_high_gt
                    have hNu₀_sub : neighborSet ε x u₀ ⊆
                        Finset.univ.filter (fun j : Fin n ↦ x j ∈ Set.Icc (0 : ℝ) (ε + δ)) := by
                      intro j hj
                      rw [mem_neighborSet, abs_le] at hj
                      exact Finset.mem_filter.mpr
                        ⟨Finset.mem_univ _, (hx01 j).1, by linarith [hj.2]⟩
                    have hNu₀_lt : ((neighborSet ε x u₀).card : ℝ) < (ε + 2 * δ) * n := by
                      have hcard : (neighborSet ε x u₀).card ≤ intervalCount 0 (ε + δ) x := by
                        classical
                        rw [intervalCount_def]
                        exact Finset.card_le_card hNu₀_sub
                      have hcard_real :
                          ((neighborSet ε x u₀).card : ℝ) ≤ (intervalCount 0 (ε + δ) x : ℝ) :=
                        Nat.cast_le.mpr hcard
                      have heq : (1 + d₁) * ((ε + δ) * n) = (ε + 2 * δ) * n := by
                        dsimp [d₁]
                        have hden : ε + δ ≠ 0 := by linarith
                        rw [add_mul, one_mul, ← mul_assoc, div_mul_cancel₀ _ hden]
                        ring
                      linarith
                    have hNum_sup :
                        Finset.univ.filter (fun j : Fin n ↦ x j ∈ Set.Icc δ (1 - δ)) ⊆
                          neighborSet ε x um := by
                      intro j hj
                      have hjIcc := (Finset.mem_filter.mp hj).2
                      rw [mem_neighborSet, abs_le]
                      constructor <;> linarith [hjIcc.1, hjIcc.2, hum_ge, hum_le]
                    have hNum_gt : (1 - 3 * δ) * n < ((neighborSet ε x um).card : ℝ) := by
                      have hcard : intervalCount δ (1 - δ) x ≤ (neighborSet ε x um).card := by
                        classical
                        rw [intervalCount_def]
                        exact Finset.card_le_card hNum_sup
                      have hcard_real :
                          (intervalCount δ (1 - δ) x : ℝ) ≤ ((neighborSet ε x um).card : ℝ) :=
                        Nat.cast_le.mpr hcard
                      have heq : (1 - d₂) * ((1 - 2 * δ) * n) = (1 - 3 * δ) * n := by
                        dsimp [d₂]
                        have hden : 1 - 2 * δ ≠ 0 := by linarith
                        rw [sub_mul, one_mul, ← mul_assoc, div_mul_cancel₀ _ hden]
                        ring
                      linarith
                    have hoverlap := (edgeOverlapGood_iff.mp h12).2
                    have hright : 2 * (neighborSet ε x um \ neighborSet ε x u₀).card ≤
                        (neighborSet ε x u₀ ∩ neighborSet ε x um).card :=
                      (Nat.mul_le_mul_left 2 (le_max_right _ _)).trans hoverlap
                    have hinter_le :
                        (neighborSet ε x u₀ ∩ neighborSet ε x um).card ≤
                          (neighborSet ε x u₀).card :=
                      Finset.card_le_card Finset.inter_subset_left
                    have hsdiff_ge :
                        (neighborSet ε x um).card ≤
                          (neighborSet ε x um \ neighborSet ε x u₀).card +
                            (neighborSet ε x u₀).card := by
                      have hs := Finset.card_sdiff_add_card_inter
                        (neighborSet ε x um) (neighborSet ε x u₀)
                      have hi : (neighborSet ε x um ∩ neighborSet ε x u₀).card ≤
                          (neighborSet ε x u₀).card :=
                        Finset.card_le_card Finset.inter_subset_right
                      omega
                    have hreal_ineq :
                        2 * (((neighborSet ε x um).card : ℝ) - ((neighborSet ε x u₀).card : ℝ)) ≤
                          ((neighborSet ε x u₀).card : ℝ) := by
                      have h1' :
                          2 * ((neighborSet ε x um \ neighborSet ε x u₀).card : ℝ) ≤
                            ((neighborSet ε x u₀).card : ℝ) := by
                        exact_mod_cast hright.trans hinter_le
                      have h2' :
                          ((neighborSet ε x um).card : ℝ) - ((neighborSet ε x u₀).card : ℝ) ≤
                            ((neighborSet ε x um \ neighborSet ε x u₀).card : ℝ) := by
                        have hcast : ((neighborSet ε x um).card : ℝ) ≤
                            ((neighborSet ε x um \ neighborSet ε x u₀).card : ℝ) +
                              ((neighborSet ε x u₀).card : ℝ) := by
                          exact_mod_cast hsdiff_ge
                        linarith
                      linarith
                    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
                    have hgap : 0 < 2 - 3 * ε - 12 * δ := by linarith
                    nlinarith
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx01))))
      have hmeas_compl : (uniformOpinionMeasure n).real Aᶜ ≤
          Real.exp (-(δ * n)) +
            Real.exp (-((1 / 2 - δ) * n) * ((δ / 2) / (1 / 2 - δ)) ^ 2 / 3) +
            Real.exp (-((1 / 2 + δ) * n) * ((δ / 2) / (1 / 2 + δ)) ^ 2 / 2) +
            Real.exp (-((ε + δ) * n) * d₁ ^ 2 / 3) +
            Real.exp (-((1 - 2 * δ) * n) * d₂ ^ 2 / 2) := by
        have hu1 := MeasureTheory.measureReal_mono
          (h₂ := measure_ne_top (uniformOpinionMeasure n) _) hcompl_sub
        have hu2 := MeasureTheory.measureReal_union_le (μ := uniformOpinionMeasure n)
          (B₀ ∪ B₁ ∪ B₃ ∪ B₄ ∪ B₅) B₆
        have hu3 := MeasureTheory.measureReal_union_le (μ := uniformOpinionMeasure n)
          (B₀ ∪ B₁ ∪ B₃ ∪ B₄) B₅
        have hu4 := MeasureTheory.measureReal_union_le (μ := uniformOpinionMeasure n)
          (B₀ ∪ B₁ ∪ B₃) B₄
        have hu5 := MeasureTheory.measureReal_union_le (μ := uniformOpinionMeasure n)
          (B₀ ∪ B₁) B₃
        have hu6 := MeasureTheory.measureReal_union_le (μ := uniformOpinionMeasure n) B₀ B₁
        have hb0 : (uniformOpinionMeasure n).real B₀ = 0 :=
          uniformOpinionMeasure_real_not_all_mem_Icc n
        have hb1 : (uniformOpinionMeasure n).real B₁ ≤ Real.exp (-(δ * n)) := by
          simpa [B₁] using intervalCount_eq_zero_prob_le n le_rfl hδ_pos.le (by linarith)
        have hb3 : (uniformOpinionMeasure n).real B₃ ≤
            Real.exp (-((1 / 2 - δ) * n) * ((δ / 2) / (1 / 2 - δ)) ^ 2 / 3) := by
          have hhalf_sub : 0 < 1 / 2 - δ := by linarith
          have hd0 : 0 ≤ (δ / 2) / (1 / 2 - δ) := by positivity
          have hd1 : (δ / 2) / (1 / 2 - δ) ≤ 1 := by
            rw [div_le_one (by linarith)]
            linarith
          simpa [B₃] using intervalCount_ge_prob_le n le_rfl (by linarith) (by linarith) hd0 hd1
        have hb4 : (uniformOpinionMeasure n).real B₄ ≤
            Real.exp (-((1 / 2 + δ) * n) * ((δ / 2) / (1 / 2 + δ)) ^ 2 / 2) := by
          have hd0 : 0 ≤ (δ / 2) / (1 / 2 + δ) := by positivity
          simpa [B₄] using intervalCount_le_prob_le n le_rfl (by linarith) (by linarith) hd0
        have hb5 : (uniformOpinionMeasure n).real B₅ ≤ Real.exp (-((ε + δ) * n) * d₁ ^ 2 / 3) := by
          simpa [B₅] using intervalCount_ge_prob_le n le_rfl (by linarith) (by linarith)
            hd₁_nonneg hd₁_le_one
        have hb6 : (uniformOpinionMeasure n).real B₆ ≤
            Real.exp (-((1 - 2 * δ) * n) * d₂ ^ 2 / 2) := by
          have h := intervalCount_le_prob_le n (a := δ) (b := 1 - δ) (δ := d₂)
            hδ_pos.le (by linarith) (by linarith) hd₂_nonneg
          have hlen : 1 - δ - δ = 1 - 2 * δ := by ring
          rw [hlen] at h
          simpa [B₆] using h
        linarith
      have huniv : (uniformOpinionMeasure n).real Set.univ ≤
          (uniformOpinionMeasure n).real A + (uniformOpinionMeasure n).real Aᶜ := by
        rw [← Set.union_compl_self A]
        exact MeasureTheory.measureReal_union_le _ _
      have huniv1 : (uniformOpinionMeasure n).real Set.univ = 1 := by simp
      linarith
    have hlim_low : Filter.Tendsto
        (fun n : ℕ ↦ 1 - (Real.exp (-(δ * n)) +
            Real.exp (-((1 / 2 - δ) * n) * ((δ / 2) / (1 / 2 - δ)) ^ 2 / 3) +
            Real.exp (-((1 / 2 + δ) * n) * ((δ / 2) / (1 / 2 + δ)) ^ 2 / 2) +
            Real.exp (-((ε + δ) * n) * d₁ ^ 2 / 3) +
            Real.exp (-((1 - 2 * δ) * n) * d₂ ^ 2 / 2)))
        Filter.atTop (nhds 1) := by
      have ht1 := hexp_zero δ hδ_pos
      have ht3 : Filter.Tendsto
          (fun n : ℕ ↦ Real.exp (-((1 / 2 - δ) * (n : ℝ)) * ((δ / 2) / (1 / 2 - δ)) ^ 2 / 3))
          Filter.atTop (nhds 0) := by
        have hhalf_sub : 0 < 1 / 2 - δ := by linarith
        have hc : 0 < (1 / 2 - δ) * ((δ / 2) / (1 / 2 - δ)) ^ 2 / 3 := by positivity
        convert hexp_zero _ hc using 2 with n
        ring_nf
      have ht4 : Filter.Tendsto
          (fun n : ℕ ↦ Real.exp (-((1 / 2 + δ) * (n : ℝ)) * ((δ / 2) / (1 / 2 + δ)) ^ 2 / 2))
          Filter.atTop (nhds 0) := by
        have hc : 0 < (1 / 2 + δ) * ((δ / 2) / (1 / 2 + δ)) ^ 2 / 2 := by positivity
        convert hexp_zero _ hc using 2 with n
        ring_nf
      have ht5 : Filter.Tendsto
          (fun n : ℕ ↦ Real.exp (-((ε + δ) * (n : ℝ)) * d₁ ^ 2 / 3))
          Filter.atTop (nhds 0) := by
        have hc : 0 < (ε + δ) * d₁ ^ 2 / 3 := by
          have hd₁_pos : 0 < d₁ := by dsimp [d₁]; positivity
          positivity
        convert hexp_zero _ hc using 2 with n
        ring_nf
      have ht6 : Filter.Tendsto
          (fun n : ℕ ↦ Real.exp (-((1 - 2 * δ) * (n : ℝ)) * d₂ ^ 2 / 2))
          Filter.atTop (nhds 0) := by
        have hc : 0 < (1 - 2 * δ) * d₂ ^ 2 / 2 := by
          have h12d : 0 < 1 - 2 * δ := by linarith
          have hd₂_pos : 0 < d₂ := by dsimp [d₂]; exact div_pos hδ_pos h12d
          positivity
        convert hexp_zero _ hc using 2 with n
        ring_nf
      simpa using tendsto_const_nhds.sub ((((ht1.add ht3).add ht4).add ht5).add ht6)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop N₀] with n hn using hbound n hn
    · filter_upwards with n
      have hle := MeasureTheory.measureReal_mono (h₂ := measure_ne_top (uniformOpinionMeasure n) _)
        (Set.subset_univ {x : Fin n → ℝ | ¬ SingleMidpointConnWitness n ε x})
      simp at hle
      simp

/-- **Erratum 2 trajectory counterexample (Lemma 10, `main.tex:185`)**:
for every `ε < 2/3` (in particular throughout `[1/2, 2/3)`), the trajectory-wide
single-midpoint condition `∀ t, SingleMidpointConnWitness n ε (hkOrbit ε x₀ t)` fails with
probability tending to `1` as `n → ∞`. -/
theorem tendsto_prob_not_forall_singleMidpointConnWitness_of_lt_two_thirds {ε : ℝ}
    (hε : ε < 2 / 3) :
    Filter.Tendsto
      (fun n : ℕ ↦ (uniformOpinionMeasure n).real
        {x₀ : Fin n → ℝ | ∀ t : ℕ, SingleMidpointConnWitness n ε (hkOrbit ε x₀ t)}ᶜ)
      Filter.atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_prob_not_singleMidpointConnWitness_of_lt_two_thirds hε)
    tendsto_const_nhds ?_ ?_
  · filter_upwards with n
    refine MeasureTheory.measureReal_mono
      (h₂ := measure_ne_top (uniformOpinionMeasure n) _) fun x₀ hx₀ hforall ↦ ?_
    exact hx₀ (by simpa [hkOrbit_zero] using hforall 0)
  · filter_upwards with n
    have hle := MeasureTheory.measureReal_mono (h₂ := measure_ne_top (uniformOpinionMeasure n) _)
      (Set.subset_univ
        {x₀ : Fin n → ℝ | ∀ t : ℕ, SingleMidpointConnWitness n ε (hkOrbit ε x₀ t)}ᶜ)
    simp at hle
    simp

end ErrataCounterexamples

end Papers.arxiv_2408_03718
