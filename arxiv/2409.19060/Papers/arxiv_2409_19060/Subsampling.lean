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

public import PaperLib.Statistics.Resampling.Subsampling
public import Papers.arxiv_2409_19060.Defs

namespace Papers.arxiv_2409_19060

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal

public section

/-!
# Privacy Amplification by Without-Replacement Subsampling

Formalizes privacy amplification by without-replacement subsampling (Balle–Barthe–Gaboardi 2018,
Theorem 9), referenced in Section 3.1 (`main.tex:284, 289`) of Bhattacharjee and Tandon (2024),
*CURATE: Scaling-up Differentially Private Causal Graph Discovery* (`arXiv:2409.19060v1`):
applying an `(ε, δ)`-differentially private mechanism on `m`-sample subsets drawn uniformly without
replacement from an `n`-sample dataset (`m ≤ n`) satisfies `(log(1 + (m/n)(e^ε - 1)), (m/n) δ)`-DP.
-/

/-- Without-replacement subsampled mechanism
`(D : Fin n → Z) ↦ (subsampleSampleLaw (Fin m) D).bind M` drawing a uniform `m`-tuple without
replacement from `D` and applying `M`. -/
noncomputable def subsampledMechanism {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    {n : ℕ} (m : ℕ) (M : (Fin m → Z) → Measure Y) (D : Fin n → Z) : Measure Y :=
  (ProbabilityTheory.subsampleSampleLaw (Fin m) D).bind M

/-- Unfolding formula for `subsampledMechanism`. -/
lemma subsampledMechanism_def {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    {n : ℕ} (m : ℕ) (M : (Fin m → Z) → Measure Y) (D : Fin n → Z) :
    subsampledMechanism m M D = (ProbabilityTheory.subsampleSampleLaw (Fin m) D).bind M := by rfl

/-- For `m ≤ n`, if `M` is measurable and probability-valued, then `subsampledMechanism m M D` is
a probability measure. -/
theorem isProbabilityMeasure_subsampledMechanism {Z Y : Type*}
    [MeasurableSpace Z] [MeasurableSpace Y] {n m : ℕ} (hm : m ≤ n)
    {M : (Fin m → Z) → Measure Y} (hMm : Measurable M)
    (hProb : ∀ S, IsProbabilityMeasure (M S)) (D : Fin n → Z) :
    IsProbabilityMeasure (subsampledMechanism m M D) := by
  have _ := ProbabilityTheory.isProbabilityMeasure_subsampleSampleLaw
    (⟨⟨Fin.castLE hm, Fin.castLE_injective hm⟩⟩ : Nonempty (Fin m ↪ Fin n)) D
  rw [subsampledMechanism_def]
  refine ⟨?_⟩
  rw [Measure.bind_apply MeasurableSet.univ hMm.aemeasurable]
  simp [measure_univ]

private lemma measureReal_subsampledMechanism_eq {Z Y : Type*}
    [MeasurableSpace Z] [MeasurableSpace Y] {n m : ℕ} (hm : m ≤ n)
    {M : (Fin m → Z) → Measure Y} (hMm : Measurable M)
    (hProb : ∀ S, IsProbabilityMeasure (M S)) (D : Fin n → Z)
    {A : Set Y} (hA : MeasurableSet A) :
    (subsampledMechanism m M D).real A =
      ProbabilityTheory.orderedUStatistic (fun S : Fin m → Z ↦ (M S).real A) D := by
  have _ := ProbabilityTheory.isProbabilityMeasure_subsampleSampleLaw
    (⟨⟨Fin.castLE hm, Fin.castLE_injective hm⟩⟩ : Nonempty (Fin m ↪ Fin n)) D
  have hmeas : Measurable (fun S : Fin m → Z ↦ (M S).real A) :=
    ((Measure.measurable_coe hA).comp hMm).ennreal_toReal
  have hint : Integrable (fun S : Fin m → Z ↦ (M S).real A)
      (ProbabilityTheory.subsampleSampleLaw (Fin m) D) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun S ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ
  have heq : subsampledMechanism m M D A =
      ENNReal.ofReal (∫ S, (M S).real A ∂ProbabilityTheory.subsampleSampleLaw (Fin m) D) := by
    rw [subsampledMechanism_def, Measure.bind_apply hA hMm.aemeasurable,
      ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)]
    exact lintegral_congr fun S ↦ (ENNReal.ofReal_toReal (measure_ne_top (M S) A)).symm
  rw [measureReal_def, heq, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg),
    ProbabilityTheory.integral_subsampleSampleLaw hmeas.stronglyMeasurable D]

private lemma adjacentDatasets_comp_of_mem_range {Z : Type*} {n m : ℕ}
    {D D' : Fin n → Z} {i₀ : Fin n} (hi₀ : ∀ i : Fin n, i ≠ i₀ → D i = D' i)
    (e : Fin m ↪ Fin n) (he : i₀ ∈ Set.range e) :
    AdjacentDatasets (D ∘ e) (D' ∘ e) := by
  obtain ⟨r, hr⟩ := he; rw [adjacentDatasets_iff]
  exact ⟨r, fun j hj ↦ hi₀ (e j) (fun h ↦ hj (e.injective (h.trans hr.symm)))⟩

private lemma comp_eq_of_notMem_range {Z : Type*} {n m : ℕ}
    {D D' : Fin n → Z} {i₀ : Fin n} (hi₀ : ∀ i : Fin n, i ≠ i₀ → D i = D' i)
    (e : Fin m ↪ Fin n) (he : i₀ ∉ Set.range e) :
    D ∘ e = D' ∘ e :=
  funext fun j ↦ hi₀ (e j) (fun h ↦ he ⟨j, h⟩)

private def replaceAt {m n : ℕ} (e : Fin m ↪ Fin n) (r : Fin m) (y : Fin n)
    (hy : y ∉ Set.range e) : Fin m ↪ Fin n where
  toFun j := if j = r then y else e j
  inj' j₁ j₂ h := by
    by_cases h1 : j₁ = r <;> by_cases h2 : j₂ = r
    · exact h1.trans h2.symm
    · simp only [h1, h2, ↓reduceIte] at h; exact False.elim (hy ⟨j₂, h.symm⟩)
    · simp only [h1, h2, ↓reduceIte] at h; exact False.elim (hy ⟨j₁, h⟩)
    · simp only [h1, h2, ↓reduceIte] at h; exact e.injective h

private lemma replaceAt_apply {m n : ℕ} (e : Fin m ↪ Fin n) (r : Fin m) (y : Fin n)
    (hy : y ∉ Set.range e) (j : Fin m) :
    replaceAt e r y hy j = if j = r then y else e j := rfl

private def subsamplingRel {m n : ℕ} (i₀ : Fin n) (e₁ e₀ : Fin m ↪ Fin n) : Prop :=
  ∃ r : Fin m, e₁ r = i₀ ∧ ∀ j : Fin m, j ≠ r → e₀ j = e₁ j

private lemma card_fiber_right_eq {m n : ℕ} (i₀ : Fin n) {e₁ : Fin m ↪ Fin n}
    (he₁ : i₀ ∈ Set.range e₁) (E₀ : Finset (Fin m ↪ Fin n))
    (hE₀ : ∀ e, e ∈ E₀ ↔ i₀ ∉ Set.range e) :
    (let _ := Classical.propDecidable; (E₀.filter (subsamplingRel i₀ e₁)).card) = n - m := by
  classical
  obtain ⟨r, hr⟩ := he₁
  let K : Finset (Fin n) := Finset.univ \ Finset.univ.image e₁
  have hK_mem : ∀ k : Fin n, k ∈ K ↔ k ∉ Set.range e₁ := fun k ↦ by simp [K]
  have hK_card : K.card = n - m := by
    dsimp only [K]; simp [Finset.card_sdiff, Finset.card_image_of_injective _ e₁.injective]
  rw [← hK_card, eq_comm]
  refine Finset.card_bij (fun k hk ↦ replaceAt e₁ r k ((hK_mem k).mp hk)) ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_filter, hE₀]
    refine ⟨?_, ⟨r, hr, fun j hj ↦ by simp [replaceAt_apply, hj]⟩⟩
    rintro ⟨j, hj⟩; rw [replaceAt_apply] at hj; split_ifs at hj with hjr
    · exact (hK_mem k).mp hk ⟨r, hr.trans hj.symm⟩
    · exact hjr (e₁.injective (hj.trans hr.symm))
  · intro k₁ _ k₂ _ heq; simpa [replaceAt_apply] using DFunLike.congr_fun heq r
  · intro e₀ he₀; rw [Finset.mem_filter, hE₀] at he₀
    rcases he₀ with ⟨he₀_not, ⟨r', hr', he₀_eq⟩⟩
    have he₀_eq' : ∀ j : Fin m, j ≠ r → e₀ j = e₁ j :=
      fun j hj ↦ he₀_eq j ((e₁.injective (hr'.trans hr.symm)) ▸ hj)
    have he₀r_not : e₀ r ∉ Set.range e₁ := by
      rintro ⟨j, hj⟩; by_cases hjr : j = r
      · rw [hjr] at hj; exact he₀_not ⟨r, hj.symm.trans hr⟩
      · exact hjr (e₀.injective ((he₀_eq' j hjr).trans hj))
    refine ⟨e₀ r, (hK_mem (e₀ r)).mpr he₀r_not, DFunLike.coe_injective (funext fun j ↦ ?_)⟩
    rw [replaceAt_apply]; split_ifs with hjr <;> [exact hjr ▸ rfl; exact (he₀_eq' j hjr).symm]

private lemma card_fiber_left_eq {m n : ℕ} (i₀ : Fin n) {e₀ : Fin m ↪ Fin n}
    (he₀ : i₀ ∉ Set.range e₀) (E₁ : Finset (Fin m ↪ Fin n))
    (hE₁ : ∀ e, e ∈ E₁ ↔ i₀ ∈ Set.range e) :
    (let _ := Classical.propDecidable;
      (E₁.filter (fun e₁ ↦ subsamplingRel i₀ e₁ e₀)).card) = m := by
  classical
  suffices h : (Finset.univ : Finset (Fin m)).card =
      (E₁.filter (fun e₁ ↦ subsamplingRel i₀ e₁ e₀)).card by simpa using h.symm
  refine Finset.card_bij (fun r _ ↦ replaceAt e₀ r i₀ he₀) ?_ ?_ ?_
  · intro r _; rw [Finset.mem_filter, hE₁]
    exact ⟨⟨r, by simp [replaceAt_apply]⟩,
      ⟨r, by simp [replaceAt_apply], fun j hj ↦ by simp [replaceAt_apply, hj]⟩⟩
  · intro r₁ _ r₂ _ heq
    have hval := DFunLike.congr_fun heq r₁
    rw [replaceAt_apply, replaceAt_apply] at hval; simp only [↓reduceIte] at hval
    by_contra hne; simp only [hne, ↓reduceIte] at hval; exact he₀ ⟨r₁, hval.symm⟩
  · intro e₁ he₁; rw [Finset.mem_filter, hE₁] at he₁
    rcases he₁ with ⟨_, ⟨r, hr, he₁_eq⟩⟩
    refine ⟨r, Finset.mem_univ r, DFunLike.coe_injective (funext fun j ↦ ?_)⟩
    rw [replaceAt_apply]; split_ifs with hjr <;> [exact hjr ▸ hr.symm; exact he₁_eq j hjr]

private lemma subsampling_counts {m n : ℕ} (hm_lt : m < n) (hm_pos : 1 ≤ m) (i₀ : Fin n) :
    ∃ E₁ E₀ : Finset (Fin m ↪ Fin n), (∀ e, e ∈ E₁ ↔ i₀ ∈ Set.range e) ∧
      (∀ e, e ∈ E₀ ↔ i₀ ∉ Set.range e) ∧ E₀.card + E₁.card = Fintype.card (Fin m ↪ Fin n) ∧
      E₁.card * n = Fintype.card (Fin m ↪ Fin n) * m ∧ 0 < E₁.card ∧ 0 < E₀.card ∧
      ∀ (f g : (Fin m ↪ Fin n) → ℝ) (ε δ : ℝ),
        (∀ e₁ ∈ E₁, ∀ e₀ ∈ E₀, subsamplingRel i₀ e₁ e₀ → f e₁ ≤ Real.exp ε * g e₀ + δ) →
        (E₁.card : ℝ)⁻¹ * ∑ e₁ ∈ E₁, f e₁ ≤
          Real.exp ε * ((E₀.card : ℝ)⁻¹ * ∑ e₀ ∈ E₀, g e₀) + δ := by
  classical
  let E₁ : Finset (Fin m ↪ Fin n) := Finset.univ.filter fun e ↦ i₀ ∈ Set.range e
  let E₀ : Finset (Fin m ↪ Fin n) := Finset.univ.filter fun e ↦ i₀ ∉ Set.range e
  have hE₁ : ∀ e, e ∈ E₁ ↔ i₀ ∈ Set.range e := fun e ↦ by simp [E₁]
  have hE₀ : ∀ e, e ∈ E₀ ↔ i₀ ∉ Set.range e := fun e ↦ by simp [E₀]
  have hsum : E₀.card + E₁.card = Fintype.card (Fin m ↪ Fin n) := by
    rw [add_comm]; exact Finset.card_filter_add_card_filter_not (s := Finset.univ) _
  have hright : ∀ e₁ ∈ E₁, (E₀.filter (subsamplingRel i₀ e₁)).card = n - m := fun e₁ he₁ ↦
    card_fiber_right_eq i₀ ((hE₁ e₁).mp he₁) E₀ hE₀
  have hleft : ∀ e₀ ∈ E₀, (E₁.filter (fun e₁ ↦ subsamplingRel i₀ e₁ e₀)).card = m :=
    fun e₀ he₀ ↦ card_fiber_left_eq i₀ ((hE₀ e₀).mp he₀) E₁ hE₁
  have hdouble : E₁.card * (n - m) = E₀.card * m := by
    calc E₁.card * (n - m) = ∑ _e₁ ∈ E₁, (n - m) := by simp
      _ = ∑ e₁ ∈ E₁, (E₀.filter (subsamplingRel i₀ e₁)).card :=
          Finset.sum_congr rfl fun e₁ he₁ ↦ (hright e₁ he₁).symm
      _ = ∑ e₁ ∈ E₁, ∑ e₀ ∈ E₀, (if subsamplingRel i₀ e₁ e₀ then 1 else 0) :=
          Finset.sum_congr rfl fun e₁ _ ↦ Finset.card_filter (subsamplingRel i₀ e₁) E₀
      _ = ∑ e₀ ∈ E₀, ∑ e₁ ∈ E₁, (if subsamplingRel i₀ e₁ e₀ then 1 else 0) := Finset.sum_comm
      _ = E₀.card * m := by
          simp only [← Finset.card_filter (fun e₁ ↦ subsamplingRel i₀ e₁ _)]
          rw [Finset.sum_congr rfl hleft, Finset.sum_const, smul_eq_mul]
  have hE₁n : E₁.card * n = Fintype.card (Fin m ↪ Fin n) * m := by
    calc E₁.card * n = E₁.card * (m + (n - m)) := by rw [Nat.add_sub_of_le hm_lt.le]
      _ = Fintype.card (Fin m ↪ Fin n) * m := by
          rw [Nat.mul_add, hdouble, ← Nat.add_mul, add_comm, hsum]
  have hne : Nonempty (Fin m ↪ Fin n) := ⟨⟨Fin.castLE hm_lt.le, Fin.castLE_injective hm_lt.le⟩⟩
  have hE₁_pos : 0 < E₁.card := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_mul] at hE₁n
    have := Nat.mul_pos (Fintype.card_pos (α := Fin m ↪ Fin n)) hm_pos; omega
  have hE₀_pos : 0 < E₀.card := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_mul] at hdouble; have := Nat.mul_pos hE₁_pos (Nat.sub_pos_of_lt hm_lt); omega
  refine ⟨E₁, E₀, hE₁, hE₀, hsum, hE₁n, hE₁_pos, hE₀_pos, fun f g ε δ hfg ↦ ?_⟩
  have hsum_ineq :
      ∑ e₁ ∈ E₁, ∑ e₀ ∈ E₀, (if subsamplingRel i₀ e₁ e₀ then f e₁ else 0) ≤
        ∑ e₁ ∈ E₁, ∑ e₀ ∈ E₀, (if subsamplingRel i₀ e₁ e₀ then Real.exp ε * g e₀ + δ else 0) :=
    Finset.sum_le_sum fun e₁ he₁ ↦ Finset.sum_le_sum fun e₀ he₀ ↦ by
      split_ifs with hR
      · exact hfg e₁ he₁ e₀ he₀ hR
      · exact le_rfl
  have hLHS : ∑ e₁ ∈ E₁, ∑ e₀ ∈ E₀, (if subsamplingRel i₀ e₁ e₀ then f e₁ else 0) =
      ((n - m : ℕ) : ℝ) * ∑ e₁ ∈ E₁, f e₁ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e₁ he₁ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hright e₁ he₁]
  have hRHS : ∑ e₁ ∈ E₁, ∑ e₀ ∈ E₀, (if subsamplingRel i₀ e₁ e₀ then Real.exp ε * g e₀ + δ else 0) =
      (m : ℝ) * (Real.exp ε * ∑ e₀ ∈ E₀, g e₀) + ((E₀.card : ℝ) * (m : ℝ)) * δ := by
    rw [Finset.sum_comm]
    calc ∑ e₀ ∈ E₀, ∑ e₁ ∈ E₁, (if subsamplingRel i₀ e₁ e₀ then Real.exp ε * g e₀ + δ else 0)
        = ∑ e₀ ∈ E₀, (m : ℝ) * (Real.exp ε * g e₀ + δ) := Finset.sum_congr rfl fun e₀ he₀ ↦ by
          rw [← Finset.sum_filter (p := fun e₁ ↦ subsamplingRel i₀ e₁ e₀),
            Finset.sum_const, nsmul_eq_mul, hleft e₀ he₀]
      _ = _ := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const]
          simp only [nsmul_eq_mul]; ring
  rw [hLHS, hRHS] at hsum_ineq
  have hE₁_r : (0 : ℝ) < (E₁.card : ℝ) := Nat.cast_pos.mpr hE₁_pos
  have hE₀_r : (0 : ℝ) < (E₀.card : ℝ) := Nat.cast_pos.mpr hE₀_pos
  have hnm_r : (0 : ℝ) < ((n - m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hm_lt)
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hdouble_r : (E₁.card : ℝ) * ((n - m : ℕ) : ℝ) = (E₀.card : ℝ) * (m : ℝ) := by
    exact_mod_cast hdouble
  have hdiv := div_le_div_of_nonneg_right hsum_ineq (mul_pos hE₁_r hnm_r).le
  have hL : (((n - m : ℕ) : ℝ) * ∑ e₁ ∈ E₁, f e₁) / ((E₁.card : ℝ) * ((n - m : ℕ) : ℝ)) =
      (E₁.card : ℝ)⁻¹ * ∑ e₁ ∈ E₁, f e₁ := by field_simp [hE₁_r.ne', hnm_r.ne']
  have hR' : ((m : ℝ) * (Real.exp ε * ∑ e₀ ∈ E₀, g e₀) + ((E₀.card : ℝ) * (m : ℝ)) * δ) /
      ((E₁.card : ℝ) * ((n - m : ℕ) : ℝ)) =
      Real.exp ε * ((E₀.card : ℝ)⁻¹ * ∑ e₀ ∈ E₀, g e₀) + δ := by
    rw [hdouble_r, add_div, mul_div_cancel_left₀ _ (mul_pos hE₀_r hm_r).ne']
    field_simp [hE₀_r.ne', hm_r.ne']
  linarith [hdiv, hL, hR']

private lemma ustat_split_eq {n m : ℕ} (i₀ : Fin n) (E₀ E₁ : Finset (Fin m ↪ Fin n))
    (hE₁ : ∀ e, e ∈ E₁ ↔ i₀ ∈ Set.range e) (hE₀ : ∀ e, e ∈ E₀ ↔ i₀ ∉ Set.range e)
    (hE₀_pos : 0 < E₀.card) (hE₁_pos : 0 < E₁.card) {q : ℝ}
    (hq : (E₁.card : ℝ) / (Fintype.card (Fin m ↪ Fin n) : ℝ) = q)
    (h1q : (E₀.card : ℝ) / (Fintype.card (Fin m ↪ Fin n) : ℝ) = 1 - q)
    (h : (Fin m ↪ Fin n) → ℝ) :
    (Fintype.card (Fin m ↪ Fin n) : ℝ)⁻¹ * ∑ e, h e =
      (1 - q) * ((E₀.card : ℝ)⁻¹ * ∑ e ∈ E₀, h e) + q * ((E₁.card : ℝ)⁻¹ * ∑ e ∈ E₁, h e) := by
  classical
  have hC_ne : (Fintype.card (Fin m ↪ Fin n) : ℝ) ≠ 0 := by
    obtain ⟨e_wit, _⟩ := Finset.card_pos.mp hE₁_pos
    have _ : Nonempty (Fin m ↪ Fin n) := ⟨e_wit⟩; exact (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hsplit : ∑ e : Fin m ↪ Fin n, h e = (∑ e ∈ E₀, h e) + ∑ e ∈ E₁, h e := by
    rw [show E₀ = Finset.univ.filter (fun e : Fin m ↪ Fin n ↦ i₀ ∉ Set.range e) from
        Finset.ext fun e ↦ by simpa using hE₀ e,
      show E₁ = Finset.univ.filter (fun e : Fin m ↪ Fin n ↦ i₀ ∈ Set.range e) from
        Finset.ext fun e ↦ by simpa using hE₁ e, add_comm]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ _ h).symm
  rw [hsplit, ← h1q, ← hq]
  field_simp [(Nat.cast_pos.mpr hE₀_pos).ne', (Nat.cast_pos.mpr hE₁_pos).ne', hC_ne]

private lemma amp_convex_combine {q ε δ p₀ p₁ q₁ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hε : 0 ≤ ε)
    (hp0 : p₁ ≤ Real.exp ε * p₀ + δ) (hq1_le : p₁ ≤ Real.exp ε * q₁ + δ) :
    (1 - q) * p₀ + q * p₁ ≤ (1 + q * (Real.exp ε - 1)) * ((1 - q) * p₀ + q * q₁) + q * δ := by
  rw [show 1 + q * (Real.exp ε - 1) = 1 - q + q * Real.exp ε by ring]
  have hexp : 1 ≤ Real.exp ε := Real.one_le_exp hε
  rcases le_total q₁ p₀ with hqp | hpq
  · have h1 : (1 - q) * p₀ + q * p₁ ≤ (1 - q) * p₀ + q * (Real.exp ε * q₁ + δ) := by gcongr
    have hdiff : 0 ≤ q * (1 - q) * (Real.exp ε - 1) * (p₀ - q₁) :=
      mul_nonneg (mul_nonneg (mul_nonneg hq0 (sub_nonneg.mpr hq1)) (sub_nonneg.mpr hexp))
        (sub_nonneg.mpr hqp)
    have hid : (1 - q + q * Real.exp ε) * ((1 - q) * p₀ + q * q₁) -
        ((1 - q) * p₀ + q * (Real.exp ε * q₁)) =
        q * (1 - q) * (Real.exp ε - 1) * (p₀ - q₁) := by ring
    linarith
  · have h1 : (1 - q) * p₀ + q * p₁ ≤ (1 - q) * p₀ + q * (Real.exp ε * p₀ + δ) := by gcongr
    have h2 : p₀ ≤ (1 - q) * p₀ + q * q₁ := by
      have : 0 ≤ q * (q₁ - p₀) := mul_nonneg hq0 (sub_nonneg.mpr hpq); linarith
    have h3 := mul_le_mul_of_nonneg_left h2
      (add_nonneg (sub_nonneg.mpr hq1) (mul_nonneg hq0 (Real.exp_nonneg ε)))
    linarith

private lemma subsampledMechanism_measureReal_le {Z Y : Type*}
    [MeasurableSpace Z] [MeasurableSpace Y] {n m : ℕ} [NeZero n] (hm_pos : 1 ≤ m) (hm : m ≤ n)
    {M : (Fin m → Z) → Measure Y} (hMm : Measurable M)
    (hProb : ∀ S, IsProbabilityMeasure (M S)) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hDP : IsApproxDPMechanism M ε δ) {D D' : Fin n → Z} (hadj : AdjacentDatasets D D')
    {A : Set Y} (hA : MeasurableSet A) :
    (subsampledMechanism m M D).real A ≤
      Real.exp (Real.log (1 + ((m : ℝ) / (n : ℝ)) * (Real.exp ε - 1))) *
        (subsampledMechanism m M D').real A + ((m : ℝ) / (n : ℝ)) * δ := by
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  set q : ℝ := (m : ℝ) / (n : ℝ)
  have hq0 : 0 ≤ q := div_nonneg (Nat.cast_nonneg m) hn_r.le
  have hq1 : q ≤ 1 := (div_le_one hn_r).mpr (by exact_mod_cast hm)
  have hamp_pos : 0 < 1 + q * (Real.exp ε - 1) :=
    by linarith [mul_nonneg hq0 (sub_nonneg.mpr (Real.one_le_exp hε))]
  rw [Real.exp_log hamp_pos, measureReal_subsampledMechanism_eq hm hMm hProb D hA,
    measureReal_subsampledMechanism_eq hm hMm hProb D' hA]
  obtain ⟨i₀, hi₀⟩ := (adjacentDatasets_iff D D').mp hadj
  have hpair_le : ∀ S S' : Fin m → Z, AdjacentDatasets S S' →
      (M S).real A ≤ Real.exp ε * (M S').real A + δ := fun S S' hS ↦
    (((isDifferentiallyPrivate_iff M ε δ).mp ((isApproxDPMechanism_iff M ε δ).mp hDP)
      S S' hS).approxIndistinguishableReal hA).1
  rcases eq_or_lt_of_le hm with rfl | hm_lt
  · have hq_eq : q = 1 := div_self hn_r.ne'
    rw [show 1 + q * (Real.exp ε - 1) = Real.exp ε by rw [hq_eq]; ring, hq_eq, one_mul]
    have _ : Nonempty (Fin m ↪ Fin m) := ⟨Equiv.refl (Fin m)⟩
    have hcard_pos : (0 : ℝ) < (Fintype.card (Fin m ↪ Fin m) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hsum_le : ∑ e : Fin m ↪ Fin m, (M (D ∘ e)).real A ≤
        ∑ e : Fin m ↪ Fin m, (Real.exp ε * (M (D' ∘ e)).real A + δ) :=
      Finset.sum_le_sum fun e _ ↦ hpair_le (D ∘ e) (D' ∘ e)
        (adjacentDatasets_comp_of_mem_range hi₀ e
          (((Fintype.bijective_iff_injective_and_card e).mpr ⟨e.injective, rfl⟩).2 i₀))
    simp only [ProbabilityTheory.orderedUStatistic_def, smul_eq_mul]
    refine (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_add, mul_left_comm, ← mul_assoc _ _ δ, inv_mul_cancel₀ hcard_pos.ne', one_mul]
  · obtain ⟨E₁, E₀, hE₁, hE₀, hsum, hE₁n, hE₁_pos, hE₀_pos, hbipartite⟩ :=
      subsampling_counts hm_lt hm_pos i₀
    have _ : Nonempty (Fin m ↪ Fin n) := ⟨⟨Fin.castLE hm_lt.le, Fin.castLE_injective hm_lt.le⟩⟩
    have hEmb_r : (0 : ℝ) < (Fintype.card (Fin m ↪ Fin n) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hq_eq : (E₁.card : ℝ) / (Fintype.card (Fin m ↪ Fin n) : ℝ) = q := by
      have : (E₁.card : ℝ) * (n : ℝ) = (Fintype.card (Fin m ↪ Fin n) : ℝ) * (m : ℝ) := by
        exact_mod_cast hE₁n
      dsimp only [q]; field_simp [hEmb_r.ne', hn_r.ne']; linarith
    have h1q_eq : (E₀.card : ℝ) / (Fintype.card (Fin m ↪ Fin n) : ℝ) = 1 - q := by
      have : (E₀.card : ℝ) + (E₁.card : ℝ) = (Fintype.card (Fin m ↪ Fin n) : ℝ) := by
        exact_mod_cast hsum
      rw [← hq_eq]; field_simp [hEmb_r.ne']; linarith
    have hD_E₀ : ∑ e ∈ E₀, (M (D ∘ e)).real A = ∑ e ∈ E₀, (M (D' ∘ e)).real A :=
      Finset.sum_congr rfl fun e he ↦ by rw [comp_eq_of_notMem_range hi₀ e ((hE₀ e).mp he)]
    have hp₁_le_p₀ : (E₁.card : ℝ)⁻¹ * ∑ e ∈ E₁, (M (D ∘ e)).real A ≤
        Real.exp ε * ((E₀.card : ℝ)⁻¹ * ∑ e ∈ E₀, (M (D' ∘ e)).real A) + δ := by
      refine hbipartite (fun e ↦ (M (D ∘ e)).real A) (fun e ↦ (M (D' ∘ e)).real A) ε δ ?_
      rintro e₁ _ e₀ he₀ ⟨r, _, hre⟩
      rw [← comp_eq_of_notMem_range hi₀ e₀ ((hE₀ e₀).mp he₀)]
      exact hpair_le (D ∘ e₁) (D ∘ e₀)
        ((adjacentDatasets_iff _ _).mpr ⟨r, fun j hj ↦ congrArg D (hre j hj).symm⟩)
    have hp₁_le_q₁ : (E₁.card : ℝ)⁻¹ * ∑ e ∈ E₁, (M (D ∘ e)).real A ≤
        Real.exp ε * ((E₁.card : ℝ)⁻¹ * ∑ e ∈ E₁, (M (D' ∘ e)).real A) + δ := by
      have hsum_E₁ : ∑ e₁ ∈ E₁, (M (D ∘ e₁)).real A ≤
          ∑ e₁ ∈ E₁, (Real.exp ε * (M (D' ∘ e₁)).real A + δ) := Finset.sum_le_sum fun e₁ he₁ ↦
        hpair_le (D ∘ e₁) (D' ∘ e₁) (adjacentDatasets_comp_of_mem_range hi₀ e₁ ((hE₁ e₁).mp he₁))
      have hE₁_r : (0 : ℝ) < (E₁.card : ℝ) := Nat.cast_pos.mpr hE₁_pos
      refine (mul_le_mul_of_nonneg_left hsum_E₁ (inv_nonneg.mpr hE₁_r.le)).trans_eq ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
        mul_add, mul_left_comm, ← mul_assoc _ _ δ, inv_mul_cancel₀ hE₁_r.ne', one_mul]
    simp only [ProbabilityTheory.orderedUStatistic_def, smul_eq_mul]
    have hs := ustat_split_eq i₀ E₀ E₁ hE₁ hE₀ hE₀_pos hE₁_pos hq_eq h1q_eq
    rw [hs _, hs _, hD_E₀]
    exact amp_convex_combine hq0 hq1 hε hp₁_le_p₀ hp₁_le_q₁

/-- **Privacy Amplification by Without-Replacement Subsampling (Balle–Barthe–Gaboardi 2018,
Theorem 9)**: applying an `(ε, δ)`-differentially private mechanism `M : (Fin m → Z) → Measure Y`
to a uniform without-replacement `m`-subsample (`m ≤ n`, `n > 0`) yields an
`(log(1 + (m/n)(e^ε - 1)), (m/n) δ)`-differentially private mechanism on `Fin n → Z`. -/
theorem subsampledMechanism_isApproxDP {Z Y : Type*}
    [MeasurableSpace Z] [MeasurableSpace Y] {n m : ℕ} [NeZero n] (hm : m ≤ n)
    {M : (Fin m → Z) → Measure Y} (hMm : Measurable M)
    (hProb : ∀ S, IsProbabilityMeasure (M S)) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hDP : IsApproxDPMechanism M ε δ) :
    IsApproxDPMechanism (subsampledMechanism (n := n) m M)
      (Real.log (1 + ((m : ℝ) / (n : ℝ)) * (Real.exp ε - 1)))
      (((m : ℝ) / (n : ℝ)) * δ) := by
  rw [isApproxDPMechanism_iff, isDifferentiallyPrivate_iff]
  intro D D' hadj
  have _ := isProbabilityMeasure_subsampledMechanism hm hMm hProb D
  have _ := isProbabilityMeasure_subsampledMechanism hm hMm hProb D'
  by_cases hm0 : m = 0
  · have hq_nonneg : 0 ≤ (m : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)
    have hα : 0 ≤ Real.log (1 + ((m : ℝ) / (n : ℝ)) * (Real.exp ε - 1)) :=
      Real.log_nonneg (by linarith [mul_nonneg hq_nonneg (sub_nonneg.mpr (Real.one_le_exp hε))])
    have hβ : 0 ≤ ((m : ℝ) / (n : ℝ)) * δ := mul_nonneg hq_nonneg hδ
    have hD : subsampledMechanism m M D = subsampledMechanism m M D' := by
      subst hm0; refine Measure.ext fun A hA ↦ ?_
      rw [← ofReal_measureReal (measure_ne_top (subsampledMechanism 0 M D) A),
        ← ofReal_measureReal (measure_ne_top (subsampledMechanism 0 M D') A),
        measureReal_subsampledMechanism_eq hm hMm hProb D hA,
        measureReal_subsampledMechanism_eq hm hMm hProb D' hA]
      congr 1; simp only [ProbabilityTheory.orderedUStatistic_def, smul_eq_mul]
      congr 1; exact Finset.sum_congr rfl fun e _ ↦
        congrArg (fun S ↦ (M S).real A) (Subsingleton.elim (D ∘ e) (D' ∘ e))
    rw [hD]; exact isApproxIndistinguishable_refl _ hα hβ
  · have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    rw [isApproxIndistinguishable_iff_forall]
    intro A hA; rw [approxIndistinguishableReal_iff]
    exact ⟨subsampledMechanism_measureReal_le hm_pos hm hMm hProb hε hDP hadj hA,
      subsampledMechanism_measureReal_le hm_pos hm hMm hProb hε hDP hadj.symm hA⟩

end

end Papers.arxiv_2409_19060
