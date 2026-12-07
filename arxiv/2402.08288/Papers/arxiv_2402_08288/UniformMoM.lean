module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Abdalla, Shahar Mendelson,
   "Covariance estimation with direction dependence accuracy", arXiv:2402.08288,
   https://arxiv.org/abs/2402.08288, DOI: https://doi.org/10.1007/s00440-025-01376-7. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Symmetrization
public import PaperLib.Statistics.Nonparametric.MedianOfMeans

import PaperLib.Probability.Concentration.BoundedDifferences
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2402_08288.Defs
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Uniform Median-of-Means Estimation (Lugosi–Mendelson)

Formalization of Theorem `thm:uniform_MOM` (`main.tex`,
L1153–1170), originally due to Lugosi and Mendelson (2019, Theorem 2): uniform accuracy of the
median-of-means estimator over a function class `ℱ` under small-ball/Chebyshev control on an
`L₂(μ)` `η₁`-net and a Rademacher complexity bound on the centered difference class `W̄`.

## Main declarations

* `blockIndex`, `toBlocks`, `blockSampleMean`, `momFuncEst`: disjoint-block indexing and
  median-of-means mean estimator on `n` blocks of size `m` (`n * m ≤ N`).
* `centeredDiffClass`: the centered difference class `W̄ = {w - E w : w ∈ ℱ - ℱ}`.
* `uniform_median_of_means_of_finset_rademacher`: core uniform MoM concentration theorem assuming
  finite-subset Rademacher complexity control on `W̄`.
* `uniform_median_of_means`: Theorem `thm:uniform_MOM` stated directly with
  `absPopulationRademacherComplexity (Fin N) μ (centeredDiffClass μ ℱ)` for `1 ≤ n ≤ N` and
  `m = N / n`.

## Source correspondence

* `main.tex` (`arXiv:2402.08288`): Theorem `thm:uniform_MOM`
  at L1153–1170.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

namespace Papers.arxiv_2402_08288

section BlockEstimator

variable {α : Type*}

/-- Index of the `i`-th element in the `j`-th disjoint block of size `m` inside `Fin N`. -/
@[expose]
def blockIndex {N n m : ℕ} (hnm : n * m ≤ N) (j : Fin n) (i : Fin m) : Fin N :=
  ⟨j.1 * m + i.1, by
    have h1 : j.1 * m + i.1 < j.1 * m + m := Nat.add_lt_add_left i.2 _
    have h2 : j.1 * m + m = (j.1 + 1) * m := by ring
    have h3 : (j.1 + 1) * m ≤ n * m := Nat.mul_le_mul_right m j.2
    omega⟩

lemma blockIndex_injective {N n m : ℕ} (hnm : n * m ≤ N) :
    Function.Injective (fun p : Fin n × Fin m ↦ blockIndex hnm p.1 p.2) := by
  rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ h
  have hval : m * j₁.1 + i₁.1 = m * j₂.1 + i₂.1 := by
    have := congrArg Fin.val h; dsimp only [blockIndex] at this; linarith
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i₁)
  have hj : j₁.1 = j₂.1 := by
    have hdiv := congrArg (· / m) hval
    rw [Nat.mul_add_div hm, Nat.mul_add_div hm, Nat.div_eq_of_lt i₁.2, Nat.div_eq_of_lt i₂.2,
      add_zero, add_zero] at hdiv
    exact hdiv
  have hi : i₁.1 = i₂.1 := by rw [hj] at hval; omega
  exact Prod.ext (Fin.ext hj) (Fin.ext hi)

/-- Block-view restriction of a sample `x : Fin N → α` into `n` disjoint blocks of size `m`. -/
@[expose]
def toBlocks {N n m : ℕ} (hnm : n * m ≤ N) (x : Fin N → α) : Fin n → Fin m → α :=
  fun j i ↦ x (blockIndex hnm j i)

lemma toBlocks_def {N n m : ℕ} (hnm : n * m ≤ N) (x : Fin N → α) :
    toBlocks hnm x = fun j i ↦ x (blockIndex hnm j i) := rfl

/-- Sample mean of `f` on block `j` of a sample `x : Fin N → α`. -/
@[expose]
noncomputable def blockSampleMean {N n m : ℕ} (hnm : n * m ≤ N) (x : Fin N → α)
    (f : α → ℝ) (j : Fin n) : ℝ :=
  sampleMean (fun i : Fin m ↦ f (toBlocks hnm x j i))

lemma blockSampleMean_def {N n m : ℕ} (hnm : n * m ≤ N) (x : Fin N → α)
    (f : α → ℝ) (j : Fin n) :
    blockSampleMean hnm x f j = sampleMean (fun i : Fin m ↦ f (toBlocks hnm x j i)) := rfl

/-- Median-of-means estimator `F̂(f, x)` using `n` disjoint blocks of size `m` (`n * m ≤ N`). -/
@[expose]
noncomputable def momFuncEst {N n m : ℕ} [NeZero n] (hnm : n * m ≤ N) (x : Fin N → α)
    (f : α → ℝ) : ℝ :=
  medianOfMeans (fun j : Fin n ↦ fun i : Fin m ↦ f (toBlocks hnm x j i))

lemma momFuncEst_def {N n m : ℕ} [NeZero n] (hnm : n * m ≤ N) (x : Fin N → α) (f : α → ℝ) :
    momFuncEst hnm x f =
      medianOfMeans (fun j : Fin n ↦ fun i : Fin m ↦ f (toBlocks hnm x j i)) := rfl

lemma momFuncEst_smul {N n m : ℕ} [NeZero n] (hnm : n * m ≤ N) (x : Fin N → α)
    {a : ℝ} (ha : 0 ≤ a) (f : α → ℝ) :
    momFuncEst hnm x (fun z ↦ a * f z) = a * momFuncEst hnm x f := by
  rw [momFuncEst_def, momFuncEst_def]; exact medianOfMeans_smul ha _

lemma momFuncEst_neg {N n m : ℕ} [NeZero n] (hnm : n * m ≤ N) (x : Fin N → α) (f : α → ℝ) :
    momFuncEst hnm x (fun z ↦ -f z) = -momFuncEst hnm x f := by
  rw [momFuncEst_def, momFuncEst_def]; exact medianOfMeans_neg _

/-- The centered difference class `W̄ = {w - E w : w ∈ ℱ - ℱ}` (`main.tex:1164`). -/
@[expose]
noncomputable def centeredDiffClass [MeasurableSpace α] (μ : Measure α) (ℱ : Set (α → ℝ)) :
    Set (α → ℝ) :=
  {h : α → ℝ | ∃ f ∈ ℱ, ∃ g ∈ ℱ,
    h = fun a ↦ (f a - g a) - ∫ z, (f z - g z) ∂μ}

lemma centeredDiffClass_def [MeasurableSpace α] (μ : Measure α) (ℱ : Set (α → ℝ)) :
    centeredDiffClass μ ℱ =
      {h : α → ℝ | ∃ f ∈ ℱ, ∃ g ∈ ℱ,
        h = fun a ↦ (f a - g a) - ∫ z, (f z - g z) ∂μ} := rfl

@[simp]
lemma mem_centeredDiffClass_iff [MeasurableSpace α] {μ : Measure α} {ℱ : Set (α → ℝ)}
    {h : α → ℝ} :
    h ∈ centeredDiffClass μ ℱ ↔
      ∃ f ∈ ℱ, ∃ g ∈ ℱ, h = fun a ↦ (f a - g a) - ∫ z, (f z - g z) ∂μ := Iff.rfl

end BlockEstimator

/-! ### Auxiliary Measurability, Combinatorial, and Rademacher Lemmas -/

section Helpers

variable {α : Type*} [MeasurableSpace α]

private lemma measurable_sup'_finset {β ι : Type*} [MeasurableSpace β] (S : Finset ι)
    (hS : S.Nonempty) (g : ι → β → ℝ) (hg : ∀ j ∈ S, Measurable (g j)) :
    Measurable (fun x ↦ S.sup' hS fun j ↦ g j x) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a s _ hs ih =>
    simp_rw [Finset.sup'_cons hs]
    exact (hg a (Finset.mem_cons_self a s)).max (ih fun j hj ↦ hg j (Finset.mem_cons_of_mem hj))

private lemma integrable_sup'_finset {β ι : Type*} [MeasurableSpace β] {ν : Measure β}
    (S : Finset ι) (hS : S.Nonempty) (g : ι → β → ℝ)
    (hg_meas : ∀ j ∈ S, Measurable (g j)) (hg_int : ∀ j ∈ S, Integrable (g j) ν) :
    Integrable (fun x ↦ S.sup' hS fun j ↦ g j x) ν := by
  refine Integrable.mono' (integrable_finsetSum S fun j hj ↦ (hg_int j hj).norm)
    (measurable_sup'_finset S hS g hg_meas).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  obtain ⟨j₀, hj₀, hsup⟩ := S.exists_mem_eq_sup' hS fun j ↦ g j x
  rw [hsup]; exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (g j x)) hj₀

private lemma integral_comp_measurePreserving {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure β} {ν : Measure γ} {f : β → γ} (hf : MeasurePreserving f μ ν)
    {g : γ → ℝ} (hg : Measurable g) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  have h := integral_map (μ := μ) hf.measurable.aemeasurable hg.aestronglyMeasurable
  rw [hf.map_eq] at h
  exact h.symm

private lemma memLp_finset_sum_aux {β ι : Type*} [MeasurableSpace β] {ν : Measure β}
    (S : Finset ι) (f : ι → β → ℝ) (hf : ∀ i ∈ S, MemLp (f i) 2 ν) :
    MemLp (fun x ↦ ∑ i ∈ S, f i x) 2 ν := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : MemLp (fun x ↦ f a x + ∑ i ∈ s, f i x) 2 ν :=
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using h1

private lemma measurePreserving_toBlocks (μ : Measure α) [IsProbabilityMeasure μ]
    {N n m : ℕ} (hnm : n * m ≤ N) :
    MeasurePreserving (toBlocks (α := α) hnm)
      (Measure.pi fun _ : Fin N ↦ μ)
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ μ) := by
  let emb : (_ : Fin n) × Fin m ↪ Fin N :=
    ⟨fun p ↦ blockIndex hnm p.1 p.2, fun a b h ↦ by
      have h' := blockIndex_injective hnm (a₁ := (a.1, a.2)) (a₂ := (b.1, b.2)) h
      exact Sigma.ext (congrArg Prod.fst h') (heq_of_eq (congrArg Prod.snd h'))⟩
  have h1 := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin N ↦ μ) emb
  have h2 := TauCeti.measurePreserving_piCurry (fun (_ : Fin n) (_ : Fin m) ↦ μ)
  exact h2.comp h1

private lemma choose_le_exp_mul_div_pow {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set x : ℝ := (k : ℝ) / (n : ℝ)
  have hx_pos : 0 < x := div_pos hk_pos hn_pos
  have hterm : (n.choose k : ℝ) * x ^ k ≤ (1 + x) ^ n := by
    rw [add_comm, add_pow]
    have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      Finset.single_le_sum (f := fun i ↦ x ^ i * (1 : ℝ) ^ (n - i) * (n.choose i : ℝ))
        (fun _ _ ↦ by positivity) hmem
  have hexp : (1 + x) ^ n ≤ (Real.exp 1) ^ k := by
    calc (1 + x) ^ n ≤ (Real.exp x) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) n
      _ = Real.exp ((n : ℝ) * x) := (Real.exp_nat_mul x n).symm
      _ = Real.exp (k : ℝ) := by congr 1; dsimp only [x]; field_simp [hn_pos.ne']
      _ = (Real.exp 1) ^ k := by rw [← Real.exp_nat_mul, mul_one]
  calc (n.choose k : ℝ) = ((n.choose k : ℝ) * x ^ k) / x ^ k := by field_simp [hx_pos.ne']
    _ ≤ (Real.exp 1) ^ k / x ^ k := div_le_div_of_nonneg_right (hterm.trans hexp) (by positivity)
    _ = (Real.exp 1 / x) ^ k := (div_pow _ _ _).symm
    _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
        congr 1; dsimp only [x]; field_simp [hk_pos.ne', hn_pos.ne']

private lemma twenty_nine_div_ten_le_log_twenty : (29 / 10 : ℝ) ≤ Real.log 20 := by
  have he : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
  have hpow : (Real.exp 1) ^ 29 < (20 : ℝ) ^ 10 :=
    (pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide)).trans (by norm_num)
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma prob_quarter_exceedances_le {n : ℕ} (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Fin n → Set Ω}
    (hind : iIndepSets (fun j ↦ {s | s = E j ∨ s = Set.univ}) P)
    {p₀ : ℝ} (hp₀_pos : 0 < p₀) (hE : ∀ j, P.real (E j) ≤ p₀) :
    let k : ℕ := (n + 3) / 4
    P.real {ω | ∃ s : Finset (Fin n), s.card = k ∧ ∀ j ∈ s, ω ∈ E j} ≤
      (4 * Real.exp 1 * p₀) ^ k := by
  intro k
  have hk_ge1 : 1 ≤ k := by dsimp only [k]; omega
  have hk_len : k ≤ n := by dsimp only [k]; omega
  have hn_le4k : n ≤ 4 * k := by dsimp only [k]; omega
  let families : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  have hsub : {ω | ∃ s : Finset (Fin n), s.card = k ∧ ∀ j ∈ s, ω ∈ E j} ⊆
      ⋃ s ∈ families, ⋂ j ∈ s, E j := by
    rintro ω ⟨s, hs_card, hs_mem⟩
    exact Set.mem_iUnion₂.mpr ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs_card⟩,
      Set.mem_iInter₂.mpr hs_mem⟩
  have hinter : ∀ s ∈ families, P.real (⋂ j ∈ s, E j) ≤ p₀ ^ k := fun s hs ↦ by
    have hs_card : s.card = k := (Finset.mem_powersetCard.mp hs).2
    have hreal_inter : P.real (⋂ j ∈ s, E j) = ∏ j ∈ s, P.real (E j) := by
      simp only [measureReal_def, hind.meas_biInter s fun _ _ ↦ Or.inl rfl]
      exact ENNReal.toReal_prod s fun j ↦ P (E j)
    rw [hreal_inter]
    calc ∏ j ∈ s, P.real (E j)
        ≤ ∏ _j ∈ s, p₀ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun j _ ↦ hE j
      _ = p₀ ^ k := by simp [hs_card]
  have hfam_card : (families.card : ℝ) ≤ (4 * Real.exp 1) ^ k := by
    have hcard : families.card = n.choose k := by
      simp [families, Finset.card_powersetCard, Fintype.card_fin]
    rw [hcard]
    refine (choose_le_exp_mul_div_pow hk_ge1 hk_len).trans (pow_le_pow_left₀ (by positivity) ?_ k)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hk_pos]
    have h4 : (n : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast hn_le4k
    nlinarith [Real.exp_pos 1]
  calc P.real {ω | ∃ s : Finset (Fin n), s.card = k ∧ ∀ j ∈ s, ω ∈ E j}
      ≤ P.real (⋃ s ∈ families, ⋂ j ∈ s, E j) := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ s ∈ families, P.real (⋂ j ∈ s, E j) :=
        measureReal_biUnion_finset_le families (fun s ↦ ⋂ j ∈ s, E j)
    _ ≤ ∑ _s ∈ families, p₀ ^ k := Finset.sum_le_sum hinter
    _ = (families.card : ℝ) * p₀ ^ k := by simp
    _ ≤ (4 * Real.exp 1) ^ k * p₀ ^ k :=
        mul_le_mul_of_nonneg_right hfam_card (pow_nonneg hp₀_pos.le k)
    _ = (4 * Real.exp 1 * p₀) ^ k := (mul_pow _ _ _).symm

/-- Lipschitz ramp `φ(t) = min 1 (max 0 (2 * |t| / η - 1))`. -/
private noncomputable def rampFunc (η t : ℝ) : ℝ := min 1 (max 0 (2 * |t| / η - 1))

private lemma rampFunc_nonneg (η t : ℝ) : 0 ≤ rampFunc η t := le_min zero_le_one (le_max_left 0 _)
private lemma rampFunc_le_one (η t : ℝ) : rampFunc η t ≤ 1 := min_le_left 1 _

private lemma rampFunc_eq_one_of_le_abs {η t : ℝ} (hη : 0 < η) (ht : η ≤ |t|) :
    rampFunc η t = 1 := by
  unfold rampFunc
  have h1 : 1 ≤ 2 * |t| / η - 1 := by
    have : 2 ≤ 2 * |t| / η := by rw [le_div_iff₀ hη]; linarith
    linarith
  rw [max_eq_right (by linarith), min_eq_left h1]

private lemma rampFunc_eq_zero_of_abs_le {η t : ℝ} (hη : 0 < η) (ht : |t| ≤ η / 2) :
    rampFunc η t = 0 := by
  unfold rampFunc
  have h1 : 2 * |t| / η - 1 ≤ 0 := by
    have : 2 * |t| / η ≤ 1 := by rw [div_le_iff₀ hη]; linarith
    linarith
  rw [max_eq_left h1, min_eq_right zero_le_one]

private lemma rampFunc_lipschitz {η : ℝ} (hη : 0 < η) (a b : ℝ) :
    |rampFunc η a - rampFunc η b| ≤ (2 / η) * |a - b| := by
  unfold rampFunc
  have h1 : |min (1 : ℝ) (max 0 (2 * |a| / η - 1)) - min 1 (max 0 (2 * |b| / η - 1))| ≤
      |max (0 : ℝ) (2 * |a| / η - 1) - max 0 (2 * |b| / η - 1)| :=
    (abs_min_sub_min_le_max 1 _ 1 _).trans (by simp)
  have h2 : |max (0 : ℝ) (2 * |a| / η - 1) - max 0 (2 * |b| / η - 1)| ≤
      |(2 * |a| / η - 1) - (2 * |b| / η - 1)| :=
    (abs_max_sub_max_le_max 0 _ 0 _).trans (by simp)
  have h3 : |(2 * |a| / η - 1) - (2 * |b| / η - 1)| = (2 / η) * |(|a| - |b|)| := by
    rw [show (2 * |a| / η - 1) - (2 * |b| / η - 1) = (2 / η) * (|a| - |b|) by ring,
      abs_mul, abs_of_pos (div_pos two_pos hη)]
  exact h1.trans (h2.trans (h3.trans_le (mul_le_mul_of_nonneg_left
    (abs_abs_sub_abs_le_abs_sub a b) (by positivity))))

private lemma measurable_rampFunc (η : ℝ) : Measurable (rampFunc η) := by
  unfold rampFunc; fun_prop

private lemma integral_sq_sampleMean_centered (μ : Measure α) [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 1 ≤ m) {w : α → ℝ} (hmeas : Measurable w)
    (hmem2 : MemLp w 2 μ) (hmean : ∫ a, w a ∂μ = 0) :
    ∫ y : Fin m → α, (sampleMean (fun i : Fin m ↦ w (y i))) ^ 2
        ∂(Measure.pi fun _ : Fin m ↦ μ) =
      (m : ℝ)⁻¹ * ∫ a, (w a) ^ 2 ∂μ := by
  let ν : Measure (Fin m → α) := Measure.pi fun _ : Fin m ↦ μ
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmp_eval : ∀ i : Fin m, MeasurePreserving (Function.eval i) ν μ :=
    fun i ↦ measurePreserving_eval (fun _ : Fin m ↦ μ) i
  have hsq : ∀ y : Fin m → α,
      (sampleMean (fun i : Fin m ↦ w (y i))) ^ 2 =
        ((m : ℝ) ^ 2)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, w (y i) * w (y j) := fun y ↦ by
    rw [sampleMean_apply, div_pow, div_eq_inv_mul, sq (∑ i : Fin m, w (y i)),
      Finset.sum_mul_sum, Fintype.card_fin]
  simp_rw [hsq, integral_const_mul]
  have hint_prod : ∀ i j : Fin m, Integrable (fun y : Fin m → α ↦ w (y i) * w (y j)) ν :=
    fun i j ↦ (hmem2.comp_measurePreserving (hmp_eval i)).integrable_mul
      (hmem2.comp_measurePreserving (hmp_eval j))
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_prod i j]
  have hterm : ∀ i j : Fin m,
      ∫ y : Fin m → α, w (y i) * w (y j) ∂ν = if i = j then ∫ a, (w a) ^ 2 ∂μ else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp only [ite_true, ← sq]
      exact integral_comp_measurePreserving (hmp_eval i) (hmeas.pow_const 2)
    · simp only [hij, ite_false]
      have hind : IndepFun (fun y : Fin m → α ↦ w (y i)) (fun y : Fin m → α ↦ w (y j)) ν :=
        ((iIndepFun_pi (μ := fun _ : Fin m ↦ μ) (X := fun _ a ↦ a)
          (fun _ ↦ aemeasurable_id)).indepFun hij).comp hmeas hmeas
      rw [IndepFun.integral_fun_mul_eq_mul_integral hind
        (hmeas.comp (measurable_pi_apply i)).aestronglyMeasurable
        (hmeas.comp (measurable_pi_apply j)).aestronglyMeasurable,
        integral_comp_measurePreserving (hmp_eval i) hmeas, hmean, zero_mul]
  have hsum_eq : ∑ i : Fin m, ∫ y : Fin m → α, (∑ j : Fin m, w (y i) * w (y j)) ∂ν =
      (m : ℝ) * ∫ a, (w a) ^ 2 ∂μ := by
    calc _ = ∑ i : Fin m, ∑ j : Fin m, ∫ y : Fin m → α, w (y i) * w (y j) ∂ν :=
          Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint_prod i j
      _ = ∑ i : Fin m, ∑ j : Fin m, (if i = j then ∫ a, (w a) ^ 2 ∂μ else 0) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
      _ = (m : ℝ) * ∫ a, (w a) ^ 2 ∂μ := by simp
  rw [hsum_eq]; field_simp [hm_pos.ne']

private lemma integral_rampFunc_sampleMean_le (μ : Measure α) [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 1 ≤ m) {w : α → ℝ} (hmeas : Measurable w)
    (hmem2 : MemLp w 2 μ) (hmean : ∫ a, w a ∂μ = 0)
    {η₁ η₂ : ℝ} (hη₁ : 0 ≤ η₁) (hη₂ : 0 < η₂)
    (hl2 : ∫ a, (w a) ^ 2 ∂μ ≤ η₁ ^ 2) (hη_rel : 16 * η₁ / Real.sqrt (m : ℝ) ≤ η₂) :
    ∫ y : Fin m → α, rampFunc η₂ (sampleMean (fun i : Fin m ↦ w (y i)))
        ∂(Measure.pi fun _ : Fin m ↦ μ) ≤ 1 / 64 := by
  let ν : Measure (Fin m → α) := Measure.pi fun _ : Fin m ↦ μ
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hint_sq : Integrable (fun y : Fin m → α ↦ (sampleMean (fun i : Fin m ↦ w (y i))) ^ 2) ν := by
    have hsum := memLp_finset_sum_aux Finset.univ (fun i (y : Fin m → α) ↦ w (y i)) fun i _ ↦
      hmem2.comp_measurePreserving (measurePreserving_eval _ i)
    have hsm : MemLp (fun y : Fin m → α ↦ sampleMean (fun i : Fin m ↦ w (y i))) 2 ν := by
      simpa [sampleMean_apply, Fintype.card_fin, div_eq_inv_mul] using hsum.const_mul ((m : ℝ)⁻¹)
    exact hsm.integrable_sq
  have hpt : ∀ y : Fin m → α,
      rampFunc η₂ (sampleMean (fun i : Fin m ↦ w (y i))) ≤
        (4 / η₂ ^ 2) * (sampleMean (fun i : Fin m ↦ w (y i))) ^ 2 := fun y ↦ by
    set t : ℝ := sampleMean (fun i : Fin m ↦ w (y i))
    by_cases ht : |t| ≤ η₂ / 2
    · rw [rampFunc_eq_zero_of_abs_le hη₂ ht]; positivity
    · push Not at ht
      have hsq_ge : η₂ ^ 2 / 4 ≤ t ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) ht.le 2; rw [sq_abs] at h1; linarith
      exact (rampFunc_le_one η₂ t).trans (by
        rw [div_mul_eq_mul_div, one_le_div (by positivity)]; linarith)
  have hmeas_ramp : Measurable (fun y : Fin m → α ↦
      rampFunc η₂ (sampleMean (fun i : Fin m ↦ w (y i)))) :=
    (measurable_rampFunc η₂).comp (measurable_sampleMean_fin.comp
      (Measurable.of_eval fun i ↦ hmeas.comp (measurable_pi_apply i)))
  have hint_ramp : Integrable (fun y : Fin m → α ↦
      rampFunc η₂ (sampleMean (fun i : Fin m ↦ w (y i)))) ν :=
    Integrable.of_bound hmeas_ramp.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (rampFunc_nonneg _ _)]; exact rampFunc_le_one _ _)
  calc ∫ y : Fin m → α, rampFunc η₂ (sampleMean (fun i : Fin m ↦ w (y i))) ∂ν
      ≤ ∫ y : Fin m → α, (4 / η₂ ^ 2) * (sampleMean (fun i : Fin m ↦ w (y i))) ^ 2 ∂ν :=
        integral_mono hint_ramp (hint_sq.const_mul _) hpt
    _ = (4 / η₂ ^ 2) * ((m : ℝ)⁻¹ * ∫ a, (w a) ^ 2 ∂μ) := by
        rw [integral_const_mul, integral_sq_sampleMean_centered μ hm hmeas hmem2 hmean]
    _ ≤ (4 / η₂ ^ 2) * ((m : ℝ)⁻¹ * η₁ ^ 2) := by gcongr
    _ ≤ 1 / 64 := by
        have hsq_rel : 256 * η₁ ^ 2 / (m : ℝ) ≤ η₂ ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hη_rel 2
          rw [div_pow, mul_pow, Real.sq_sqrt hm_pos.le] at h1; linarith
        rw [show (4 / η₂ ^ 2) * ((m : ℝ)⁻¹ * η₁ ^ 2) = (4 * η₁ ^ 2 / (m : ℝ)) / η₂ ^ 2 by ring,
          div_le_iff₀ (by positivity)]
        have hdiv : 4 * η₁ ^ 2 / (m : ℝ) = (1 / 64 : ℝ) * (256 * η₁ ^ 2 / (m : ℝ)) := by ring
        linarith

omit [MeasurableSpace α] in
private lemma card_mul_absEmpiricalRademacher_finset {γ : Type*} [Fintype γ] [DecidableEq γ]
    (hγ : (0 : ℝ) < (Fintype.card γ : ℝ)) {T : Finset (α → ℝ)} (hT : T.Nonempty) (y : γ → α) :
    (Fintype.card γ : ℝ) * absEmpiricalRademacherComplexity (T : Set (α → ℝ)) y =
      𝔼 ε : γ → ℤˣ, T.sup' hT fun w ↦ |∑ i : γ, ((ε i : ℤ) : ℝ) * w (y i)| := by
  rw [absEmpiricalRademacherComplexity_def, Finset.mul_expect]
  refine Finset.expect_congr (by ext; simp) fun ε _ ↦ ?_
  rw [← Finset.sup'_eq_csSup_image _ hT, Finset.mul₀_sup' hγ.le _ T hT]
  refine Finset.sup'_congr hT rfl fun w _ ↦ ?_
  rw [abs_mul, abs_of_pos (inv_pos.mpr hγ), mul_inv_cancel_left₀ hγ.ne']

/-- Generic fixed-sign decoupling bound over any finite index type `ι`: for any fixed sign vector
`εlift : ι → ℤˣ` and finite centered integrable class `T`, the expected supremum of the
`εlift`-signed empirical averages is bounded by `2 * absPopulationRademacherComplexity ι μ T`. -/
private lemma integral_sup'_fixed_signs_le_two_mul_absPopRad {ι : Type*} [Fintype ι]
    (μ : Measure α) [IsProbabilityMeasure μ] (εlift : ι → ℤˣ)
    {T : Finset (α → ℝ)} (hT : T.Nonempty)
    (hmeas : ∀ w ∈ T, Measurable w) (hint : ∀ w ∈ T, Integrable w μ)
    (hmean : ∀ w ∈ T, ∫ a, w a ∂μ = 0) :
    ∫ z : ι → α, (T.sup' hT fun w ↦
        |(Fintype.card ι : ℝ)⁻¹ * ∑ p : ι, ((εlift p : ℤ) : ℝ) * w (z p)|)
      ∂(Measure.pi fun _ : ι ↦ μ) ≤
      2 * absPopulationRademacherComplexity ι μ (T : Set (α → ℝ)) := by
  classical
  let P_ι : Measure (ι → α) := Measure.pi fun _ : ι ↦ μ
  let c : ℝ := (Fintype.card ι : ℝ)⁻¹
  have hmp_eval : ∀ p : ι, MeasurePreserving (Function.eval p) P_ι μ :=
    fun p ↦ measurePreserving_eval (fun _ : ι ↦ μ) p
  let sumTerm (σ : ι → ℤˣ) (w : α → ℝ) (z : ι → α) : ℝ :=
    c * ∑ p : ι, ((σ p : ℤ) : ℝ) * w (z p)
  have hint_sumTerm : ∀ (σ : ι → ℤˣ) (w : α → ℝ), w ∈ T →
      Integrable (fun z ↦ sumTerm σ w z) P_ι := fun σ w hw ↦
    Integrable.const_mul (integrable_finsetSum Finset.univ fun p _ ↦
      Integrable.const_mul ((hmp_eval p).integrable_comp_of_integrable (hint w hw)) _) _
  have hmeas_sumTerm : ∀ (σ : ι → ℤˣ) (w : α → ℝ), w ∈ T →
      Measurable (fun z ↦ sumTerm σ w z) := fun σ w hw ↦
    measurable_const.mul (Finset.measurable_sum Finset.univ fun p _ ↦
      measurable_const.mul ((hmeas w hw).comp (measurable_pi_apply p)))
  have hint_supAbs : ∀ σ : ι → ℤˣ,
      Integrable (fun z ↦ T.sup' hT fun w ↦ |sumTerm σ w z|) P_ι := fun σ ↦
    integrable_sup'_finset T hT _ (fun w hw ↦ continuous_abs.measurable.comp (hmeas_sumTerm σ w hw))
      fun w hw ↦ (hint_sumTerm σ w hw).abs
  let diffSup (q : (ι → α) × (ι → α)) : ℝ :=
    T.sup' hT fun w ↦ |sumTerm εlift w q.1 - sumTerm εlift w q.2|
  have hdiff_meas : Measurable diffSup :=
    measurable_sup'_finset T hT _ fun w hw ↦ continuous_abs.measurable.comp
      (((hmeas_sumTerm εlift w hw).comp measurable_fst).sub
        ((hmeas_sumTerm εlift w hw).comp measurable_snd))
  have hdiff_int : Integrable diffSup (P_ι.prod P_ι) :=
    integrable_sup'_finset T hT _
      (fun w hw ↦ continuous_abs.measurable.comp
        (((hmeas_sumTerm εlift w hw).comp measurable_fst).sub
          ((hmeas_sumTerm εlift w hw).comp measurable_snd)))
      (fun w hw ↦ (((hint_sumTerm εlift w hw).comp_fst P_ι).sub
        ((hint_sumTerm εlift w hw).comp_snd P_ι)).abs)
  have hzero : ∀ w ∈ T, ∫ z', sumTerm εlift w z' ∂P_ι = 0 := fun w hw ↦ by
    simp only [sumTerm]
    have hint_p : ∀ p : ι, Integrable (fun z' ↦ ((εlift p : ℤ) : ℝ) * w (z' p)) P_ι := fun p ↦
      Integrable.const_mul ((hmp_eval p).integrable_comp_of_integrable (hint w hw)) _
    rw [integral_const_mul, integral_finsetSum Finset.univ fun p _ ↦ hint_p p]
    have h0 : ∀ p : ι, ∫ z', ((εlift p : ℤ) : ℝ) * w (z' p) ∂P_ι = 0 := fun p ↦ by
      rw [integral_const_mul, integral_comp_measurePreserving (hmp_eval p) (hmeas w hw),
        hmean w hw, mul_zero]
    simp [h0]
  have hdesym : ∫ z, (T.sup' hT fun w ↦ |sumTerm εlift w z|) ∂P_ι ≤
      ∫ q, diffSup q ∂(P_ι.prod P_ι) := by
    refine (integral_mono_ae (hint_supAbs εlift) hdiff_int.integral_prod_left ?_).trans_eq
      (integral_prod diffSup hdiff_int).symm
    filter_upwards [hdiff_int.prod_right_ae] with z hz_int
    refine (Finset.sup'_le_iff hT _).mpr fun w hw ↦ ?_
    have h1 : sumTerm εlift w z = ∫ z', (sumTerm εlift w z - sumTerm εlift w z') ∂P_ι := by
      rw [integral_sub (integrable_const _) (hint_sumTerm εlift w hw),
        integral_const, probReal_univ, one_smul, hzero w hw, sub_zero]
    rw [h1]
    exact abs_integral_le_integral_abs.trans
      (integral_mono ((integrable_const _).sub (hint_sumTerm εlift w hw)).abs hz_int fun z' ↦
        Finset.le_sup' (fun w ↦ |sumTerm εlift w z - sumTerm εlift w z'|) hw)
  have hswap : ∀ σ : ι → ℤˣ,
      ∫ q, diffSup q ∂(P_ι.prod P_ι) ≤
        2 * ∫ z, (T.sup' hT fun w ↦ |sumTerm σ w z|) ∂P_ι := fun σ ↦ by
    let τ : ι → ℤˣ := fun p ↦ εlift p * σ p
    let swapMap (q : (ι → α) × (ι → α)) :=
      (fun p ↦ if τ p = 1 then q.1 p else q.2 p, fun p ↦ if τ p = 1 then q.2 p else q.1 p)
    have hmp : MeasurePreserving swapMap (P_ι.prod P_ι) (P_ι.prod P_ι) := by
      let e1 := MeasurableEquiv.arrowProdEquivProdArrow α α ι
      let f (p : ι) : α × α → α × α := if τ p = 1 then id else Prod.swap
      have mp_f : ∀ p, MeasurePreserving (f p) (μ.prod μ) (μ.prod μ) := fun p ↦ by
        by_cases h : τ p = 1 <;> simp [f, h, MeasurePreserving.id, Measure.measurePreserving_swap]
      have mp2 := measurePreserving_arrowProdEquivProdArrow α α ι (fun _ ↦ μ) (fun _ ↦ μ)
      have heq : e1 ∘ (fun (z : ι → α × α) p ↦ f p (z p)) ∘ e1.symm = swapMap := by
        ext q p <;> by_cases h : τ p = 1 <;>
          simp [e1, f, swapMap, h, MeasurableEquiv.arrowProdEquivProdArrow,
            Equiv.arrowProdEquivProdArrow]
      rw [← heq]; exact mp2.comp ((measurePreserving_pi _ _ mp_f).comp mp2.symm)
    have hinv : ∫ q, diffSup q ∂(P_ι.prod P_ι) = ∫ q, diffSup (swapMap q) ∂(P_ι.prod P_ι) := by
      conv_lhs => rw [← hmp.map_eq]
      exact integral_map hmp.measurable.aemeasurable hdiff_meas.aestronglyMeasurable
    rw [hinv]
    have hi1 := (hint_supAbs σ).comp_fst P_ι
    have hi2 := (hint_supAbs σ).comp_snd P_ι
    have hpt_le : ∀ q, diffSup (swapMap q) ≤
        (T.sup' hT fun w ↦ |sumTerm σ w q.1|) + (T.sup' hT fun w ↦ |sumTerm σ w q.2|) := fun q ↦
      (Finset.sup'_le_iff hT _).mpr fun w hw ↦ by
        have hrew : sumTerm εlift w (swapMap q).1 - sumTerm εlift w (swapMap q).2 =
            sumTerm σ w q.1 - sumTerm σ w q.2 := by
          simp only [sumTerm, ← mul_sub, ← Finset.sum_sub_distrib]; congr 1
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rcases Int.units_eq_one_or (εlift p) with hε | hε <;>
            rcases Int.units_eq_one_or (σ p) with hσ | hσ <;>
            simp [swapMap, τ, hε, hσ]
        rw [hrew]
        exact (abs_sub _ _).trans (add_le_add
          (Finset.le_sup' (fun w ↦ |sumTerm σ w q.1|) hw)
          (Finset.le_sup' (fun w ↦ |sumTerm σ w q.2|) hw))
    have hint_swap : Integrable (fun q ↦ diffSup (swapMap q)) (P_ι.prod P_ι) :=
      (integrable_map_measure hdiff_meas.aestronglyMeasurable hmp.measurable.aemeasurable).mp
        (by rwa [hmp.map_eq])
    calc ∫ q, diffSup (swapMap q) ∂(P_ι.prod P_ι)
        ≤ ∫ q, ((T.sup' hT fun w ↦ |sumTerm σ w q.1|) +
            (T.sup' hT fun w ↦ |sumTerm σ w q.2|)) ∂(P_ι.prod P_ι) :=
          integral_mono hint_swap (hi1.add hi2) hpt_le
      _ = (∫ q, (T.sup' hT fun w ↦ |sumTerm σ w q.1|) ∂(P_ι.prod P_ι)) +
          (∫ q, (T.sup' hT fun w ↦ |sumTerm σ w q.2|) ∂(P_ι.prod P_ι)) :=
          integral_add hi1 hi2
      _ = 2 * ∫ z, (T.sup' hT fun w ↦ |sumTerm σ w z|) ∂P_ι := by
          rw [integral_prod _ hi1, integral_prod_symm _ hi2]; simp [two_mul]
  have havg : ∫ q, diffSup q ∂(P_ι.prod P_ι) ≤
      2 * 𝔼 σ : ι → ℤˣ, ∫ z, (T.sup' hT fun w ↦ |sumTerm σ w z|) ∂P_ι := by
    rw [Finset.mul_expect]; exact Finset.le_expect Finset.univ_nonempty fun σ _ ↦ hswap σ
  have hrhs_eq : (𝔼 σ : ι → ℤˣ, ∫ z, (T.sup' hT fun w ↦ |sumTerm σ w z|) ∂P_ι) =
      absPopulationRademacherComplexity ι μ (T : Set (α → ℝ)) := by
    rw [absPopulationRademacherComplexity_def, Fintype.expect_eq_sum_div_card,
      ← integral_finsetSum Finset.univ fun σ _ ↦ hint_supAbs σ, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [← Fintype.expect_eq_sum_div_card, absEmpiricalRademacherComplexity_def]
    refine Finset.expect_congr rfl fun σ _ ↦ ?_
    exact Finset.sup'_eq_csSup_image T hT _
  exact hdesym.trans (havg.trans_eq (congrArg (2 * ·) hrhs_eq))

/-- Block-level to sample-level Rademacher decoupling via ghost sample and coordinatewise swap
symmetry for any finite class `T` of centered integrable functions. -/
private lemma block_rademacher_decoupling_finset (μ : Measure α) [IsProbabilityMeasure μ]
    {n m : ℕ} {T : Finset (α → ℝ)} (hT : T.Nonempty)
    [DecidableEq ((Fin m → α) → ℝ)]
    (hmeas : ∀ w ∈ T, Measurable w) (hint : ∀ w ∈ T, Integrable w μ)
    (hmean : ∀ w ∈ T, ∫ a, w a ∂μ = 0) :
    let P_m : Measure (Fin m → α) := Measure.pi fun _ : Fin m ↦ μ
    let blockClass : Finset ((Fin m → α) → ℝ) :=
      T.image fun w y ↦ sampleMean (fun i : Fin m ↦ w (y i))
    absPopulationRademacherComplexity (Fin n) P_m (blockClass : Set ((Fin m → α) → ℝ)) ≤
      2 * absPopulationRademacherComplexity (Fin n × Fin m) μ (T : Set (α → ℝ)) := by
  intro P_m blockClass
  let P_sig : Measure ((_ : Fin n) × Fin m → α) := Measure.pi fun _ ↦ μ
  let c : ℝ := (Fintype.card ((_ : Fin n) × Fin m) : ℝ)⁻¹
  have hc_eq : c = ((n : ℝ) * (m : ℝ))⁻¹ := by simp [c, Fintype.card_sigma, Fintype.card_fin]
  have hcur := TauCeti.measurePreserving_piCurry (fun (_ : Fin n) (_ : Fin m) ↦ μ)
  have hmp_eval : ∀ p : (_ : Fin n) × Fin m, MeasurePreserving (Function.eval p) P_sig μ :=
    fun p ↦ measurePreserving_eval (fun _ ↦ μ) p
  let sumTerm (σ : (_ : Fin n) × Fin m → ℤˣ) (w : α → ℝ) (z : (_ : Fin n) × Fin m → α) : ℝ :=
    c * ∑ p : (_ : Fin n) × Fin m, ((σ p : ℤ) : ℝ) * w (z p)
  have hint_supAbs : ∀ σ : (_ : Fin n) × Fin m → ℤˣ,
      Integrable (fun z ↦ T.sup' hT fun w ↦ |sumTerm σ w z|) P_sig := fun σ ↦
    integrable_sup'_finset T hT _
      (fun w hw ↦ continuous_abs.measurable.comp (measurable_const.mul
        (Finset.measurable_sum Finset.univ fun p _ ↦
          measurable_const.mul ((hmeas w hw).comp (measurable_pi_apply p)))))
      (fun w hw ↦ (Integrable.const_mul (integrable_finsetSum Finset.univ fun p _ ↦
        Integrable.const_mul ((hmp_eval p).integrable_comp_of_integrable (hint w hw)) _) _).abs)
  have hlhs_eq :
      absPopulationRademacherComplexity (Fin n) P_m (blockClass : Set ((Fin m → α) → ℝ)) =
      𝔼 ε : Fin n → ℤˣ, ∫ z, (T.sup' hT fun w ↦ |sumTerm (fun p ↦ ε p.1) w z|) ∂P_sig := by
    have hpt : ∀ z : (_ : Fin n) × Fin m → α,
        absEmpiricalRademacherComplexity (blockClass : Set ((Fin m → α) → ℝ))
          (MeasurableEquiv.piCurry (fun _ _ ↦ α) z) =
        𝔼 ε : Fin n → ℤˣ, T.sup' hT fun w ↦ |sumTerm (fun p ↦ ε p.1) w z| := fun z ↦ by
      rw [absEmpiricalRademacherComplexity_def]
      refine Finset.expect_congr (by ext; simp) fun ε _ ↦ ?_
      rw [← Finset.sup'_eq_csSup_image _ (hT.image _), Finset.sup'_image]
      refine Finset.sup'_congr hT rfl fun w _ ↦ ?_
      change |(Fintype.card (Fin n) : ℝ)⁻¹ * ∑ j : Fin n, ((ε j : ℤ) : ℝ) *
          sampleMean (fun i : Fin m ↦ w (MeasurableEquiv.piCurry (fun _ _ ↦ α) z j i))| =
        |sumTerm (fun p ↦ ε p.1) w z|
      congr 1
      simp only [Fintype.card_fin, sampleMean_apply, div_eq_inv_mul, sumTerm, hc_eq,
        MeasurableEquiv.piCurry, Fintype.sum_sigma, mul_inv_rev]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by
        change (n : ℝ)⁻¹ * (((ε j : ℤ) : ℝ) * ((m : ℝ)⁻¹ * w (z ⟨j, i⟩))) =
          ((m : ℝ)⁻¹ * (n : ℝ)⁻¹) * (((ε j : ℤ) : ℝ) * w (z ⟨j, i⟩))
        ring
    rw [absPopulationRademacherComplexity_def, ← hcur.integral_comp' (g :=
      absEmpiricalRademacherComplexity (blockClass : Set ((Fin m → α) → ℝ)))]
    calc ∫ z, absEmpiricalRademacherComplexity (blockClass : Set ((Fin m → α) → ℝ))
            (MeasurableEquiv.piCurry (fun _ _ ↦ α) z) ∂P_sig
        = ∫ z, (𝔼 ε : Fin n → ℤˣ, T.sup' hT fun w ↦ |sumTerm (fun p ↦ ε p.1) w z|) ∂P_sig :=
            integral_congr_ae (ae_of_all _ hpt)
      _ = (∫ z, (∑ ε : Fin n → ℤˣ, T.sup' hT fun w ↦ |sumTerm (fun p ↦ ε p.1) w z|) ∂P_sig) /
            (Fintype.card (Fin n → ℤˣ) : ℝ) := by
            simp_rw [Fintype.expect_eq_sum_div_card]; rw [integral_div]
      _ = 𝔼 ε : Fin n → ℤˣ, ∫ z, (T.sup' hT fun w ↦ |sumTerm (fun p ↦ ε p.1) w z|) ∂P_sig := by
            rw [integral_finsetSum Finset.univ fun ε _ ↦ hint_supAbs (fun p ↦ ε p.1),
              ← Fintype.expect_eq_sum_div_card]
  have h_eqv := absPopulationRademacherComplexity_comp_equiv
    (Equiv.sigmaEquivProd (Fin n) (Fin m)) μ (T : Set (α → ℝ))
  rw [hlhs_eq, ← h_eqv]
  exact Finset.expect_le Finset.univ_nonempty fun ε _ ↦
    integral_sup'_fixed_signs_le_two_mul_absPopRad μ (fun p : (_ : Fin n) × Fin m ↦ ε p.1)
      hT hmeas hint hmean

/-- Sample-size monotonicity of unnormalized absolute Rademacher complexity along any injection
`e : κ ↪ ι`: `|κ| * R_κ(T) ≤ |ι| * R_ι(T)`. -/
private lemma card_mul_absPopulationRademacher_le_of_embedding (μ : Measure α)
    [IsProbabilityMeasure μ] {κ ι : Type*} [Fintype κ] [Fintype ι]
    (e : κ ↪ ι) {T : Finset (α → ℝ)} (hT : T.Nonempty)
    (hmeas : ∀ w ∈ T, Measurable w) (hint : ∀ w ∈ T, Integrable w μ) :
    (Fintype.card κ : ℝ) * absPopulationRademacherComplexity κ μ (T : Set (α → ℝ)) ≤
      (Fintype.card ι : ℝ) * absPopulationRademacherComplexity ι μ (T : Set (α → ℝ)) := by
  classical
  let S : Finset ι := Finset.univ.map e
  let eS : κ ≃ S :=
    { toFun := fun k ↦ ⟨e k, Finset.mem_map_of_mem e (Finset.mem_univ k)⟩
      invFun := fun s ↦ Classical.choose (Finset.mem_map.mp s.2)
      left_inv := fun k ↦ e.injective
        (Classical.choose_spec (Finset.mem_map.mp (Finset.mem_map_of_mem e (Finset.mem_univ k)))).2
      right_inv := fun s ↦ Subtype.ext (Classical.choose_spec (Finset.mem_map.mp s.2)).2 }
  have hpt : ∀ x : ι → α,
      (Fintype.card κ : ℝ) * absEmpiricalRademacherComplexity (T : Set (α → ℝ)) (fun k ↦ x (e k)) ≤
        (Fintype.card ι : ℝ) * absEmpiricalRademacherComplexity (T : Set (α → ℝ)) x := by
    intro x
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · simp only [Fintype.card_eq_zero, Nat.cast_zero, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (absEmpiricalRademacherComplexity_nonneg _ x)
    have hκ_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hι_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
      have : Nonempty ι := ⟨e (Classical.arbitrary κ)⟩
      exact Nat.cast_pos.mpr Fintype.card_pos
    rw [card_mul_absEmpiricalRademacher_finset hκ_pos hT,
      card_mul_absEmpiricalRademacher_finset hι_pos hT]
    let eSign : (ι → ℤˣ) ≃ (S → ℤˣ) × ({i : ι // i ∉ S} → ℤˣ) :=
      { toFun := fun ε ↦ (fun s ↦ ε s.1, fun t ↦ ε t.1)
        invFun := fun p i ↦ if hi : i ∈ S then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
        left_inv := fun ε ↦ by ext i; by_cases hi : i ∈ S <;> simp [hi]
        right_inv := fun p ↦ by ext i <;> simp [i.2] }
    rw [Fintype.expect_equiv eSign _ (fun p ↦ T.sup' hT fun w ↦
          |∑ i : ι, ((eSign.symm p i : ℤ) : ℝ) * w (x i)|) (fun ε ↦ by simp),
      ← Finset.univ_product_univ, Finset.expect_product,
      Fintype.expect_equiv (eS.arrowCongr (Equiv.refl ℤˣ)) _
        (fun ε₁ : S → ℤˣ ↦ T.sup' hT fun w ↦ |∑ s : S, ((ε₁ s : ℤ) : ℝ) * w (x s.1)|) (fun ε ↦ by
          refine Finset.sup'_congr hT rfl fun w _ ↦ ?_
          congr 1; rw [← eS.sum_comp]; refine Finset.sum_congr rfl fun k _ ↦ by simp [eS])]
    refine Finset.expect_le_expect fun ε₁ _ ↦ ?_
    have hsplit : ∀ (ε₂ : {i : ι // i ∉ S} → ℤˣ) (w : α → ℝ),
        ∑ i : ι, ((eSign.symm (ε₁, ε₂) i : ℤ) : ℝ) * w (x i) =
          (∑ s : S, ((ε₁ s : ℤ) : ℝ) * w (x s.1)) +
          (∑ t : {i : ι // i ∉ S}, ((ε₂ t : ℤ) : ℝ) * w (x t.1)) := fun ε₂ w ↦ by
      rw [← Finset.sum_add_sum_compl S]; congr 1
      · rw [← Finset.sum_attach S]; exact Finset.sum_congr rfl fun s _ ↦ by simp [eSign, s.2]
      · rw [← Finset.sum_coe_sort Sᶜ]
        exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl) _ _ fun t ↦ by
          have ht : (t : ι) ∉ S := Finset.mem_compl.mp t.2
          simp only [eSign, Equiv.coe_fn_symm_mk, ht, ↓reduceDIte]; rfl
    have havg_eq :
        (𝔼 ε₂ : {i : ι // i ∉ S} → ℤˣ,
          T.sup' hT fun w ↦ |∑ i : ι, ((eSign.symm (ε₁, ε₂) i : ℤ) : ℝ) * w (x i)|) =
        𝔼 ε₂ : {i : ι // i ∉ S} → ℤˣ, (2 : ℝ)⁻¹ *
          ((T.sup' hT fun w ↦ |∑ i : ι, ((eSign.symm (ε₁, ε₂) i : ℤ) : ℝ) * w (x i)|) +
           (T.sup' hT fun w ↦ |∑ i : ι, ((eSign.symm (ε₁, -ε₂) i : ℤ) : ℝ) * w (x i)|)) := by
      rw [← Finset.mul_expect, Finset.expect_add_distrib]
      have hneg : (𝔼 ε₂ : {i : ι // i ∉ S} → ℤˣ,
            T.sup' hT fun w ↦ |∑ i : ι, ((eSign.symm (ε₁, -ε₂) i : ℤ) : ℝ) * w (x i)|) =
          𝔼 ε₂ : {i : ι // i ∉ S} → ℤˣ,
            T.sup' hT fun w ↦ |∑ i : ι, ((eSign.symm (ε₁, ε₂) i : ℤ) : ℝ) * w (x i)| :=
        Fintype.expect_equiv (Equiv.neg _) _ _ fun _ ↦ rfl
      rw [hneg]; ring
    rw [havg_eq]
    refine Finset.le_expect Finset.univ_nonempty fun ε₂ _ ↦
      (Finset.sup'_le_iff hT _).mpr fun w hw ↦ ?_
    set A : ℝ := ∑ s : S, ((ε₁ s : ℤ) : ℝ) * w (x s.1)
    set B : ℝ := ∑ t : {i : ι // i ∉ S}, ((ε₂ t : ℤ) : ℝ) * w (x t.1)
    have htri : |A| ≤ (2 : ℝ)⁻¹ * (|A + B| + |A - B|) := by
      have h1 : |2 * A| = |(A + B) + (A - B)| := by congr 1; ring
      rw [abs_mul, abs_of_pos two_pos] at h1; linarith [abs_add_le (A + B) (A - B)]
    have hle1 : |A + B| ≤ T.sup' hT fun w ↦
        |∑ i : ι, ((eSign.symm (ε₁, ε₂) i : ℤ) : ℝ) * w (x i)| := by
      rw [← hsplit ε₂ w]
      exact Finset.le_sup' (fun w ↦ |∑ i : ι, ((eSign.symm (ε₁, ε₂) i : ℤ) : ℝ) * w (x i)|) hw
    have hle2 : |A - B| ≤ T.sup' hT fun w ↦
        |∑ i : ι, ((eSign.symm (ε₁, -ε₂) i : ℤ) : ℝ) * w (x i)| := by
      have hnegB : ∑ t : {i : ι // i ∉ S}, (((-ε₂) t : ℤ) : ℝ) * w (x t.1) = -B := by
        simp [B, Finset.sum_neg_distrib]
      rw [sub_eq_add_neg, ← hnegB, ← hsplit (-ε₂) w]
      exact Finset.le_sup' (fun w ↦ |∑ i : ι, ((eSign.symm (ε₁, -ε₂) i : ℤ) : ℝ) * w (x i)|) hw
    exact htri.trans (mul_le_mul_of_nonneg_left (add_le_add hle1 hle2) (by positivity))
  have hmp_e := TauCeti.measurePreserving_pi_comp_embedding (fun _ : ι ↦ μ) e
  have hmeas_rad : Measurable (fun y : κ → α ↦
      (Fintype.card κ : ℝ) * absEmpiricalRademacherComplexity (T : Set (α → ℝ)) y) :=
    measurable_const.mul (by
      have heq : absEmpiricalRademacherComplexity (T : Set (α → ℝ)) =
          fun y : κ → α ↦ 𝔼 ε : κ → ℤˣ, T.sup' hT fun w ↦
            |(Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ((ε i : ℤ) : ℝ) * w (y i)| := funext fun y ↦ by
        rw [absEmpiricalRademacherComplexity_def]
        refine Finset.expect_congr (by ext; simp) fun ε _ ↦
          (Finset.sup'_eq_csSup_image T hT _).symm
      rw [heq]; simp_rw [Fintype.expect_eq_sum_div_card]
      refine (Finset.measurable_sum Finset.univ fun ε _ ↦
        measurable_sup'_finset T hT _ fun w hw ↦ continuous_abs.measurable.comp
          (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
            measurable_const.mul ((hmeas w hw).comp (measurable_pi_apply i))))).div_const _)
  rw [absPopulationRademacherComplexity_def, absPopulationRademacherComplexity_def,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_comp_measurePreserving hmp_e hmeas_rad]
  exact integral_mono
    (Integrable.const_mul (hmp_e.integrable_comp_of_integrable
      (integrable_absEmpiricalRademacherComplexity_finset μ hmeas hint)) _)
    (Integrable.const_mul (integrable_absEmpiricalRademacherComplexity_finset μ hmeas hint) _) hpt

end Helpers

/-! ### Split Helpers for `thm:uniform_MOM` -/

section UniformMoMHelpers

variable {α : Type*} [MeasurableSpace α]

/-- Net union bound (Term A) for `uniform_median_of_means`: probability that some `g ∈ 𝒩` fails
on at least `k = (n + 3) / 4` blocks is at most `exp (-k / 4)`. -/
private lemma net_exceedance_prob_le (μ : Measure α) [IsProbabilityMeasure μ]
    {n m : ℕ} (hn : 1 ≤ n) {ℱ : Set (α → ℝ)} (hmeas : ∀ f ∈ ℱ, Measurable f)
    {η₀ p₀ : ℝ} (hp₀_pos : 0 < p₀) (hp₀_hi : p₀ ≤ 1 / 20)
    (hpm : ∀ f ∈ ℱ,
      (Measure.pi fun _ : Fin m ↦ μ).real
        {y : Fin m → α | η₀ < |sampleMean (fun i : Fin m ↦ f (y i)) - ∫ a, f a ∂μ|} ≤ p₀)
    {𝒩 : Finset (α → ℝ)} (h𝒩_sub : (𝒩 : Set (α → ℝ)) ⊆ ℱ)
    (h𝒩_card : Real.log (𝒩.card : ℝ) ≤ (1 / 100 : ℝ) * (n : ℝ) * Real.log (Real.exp 1 / p₀)) :
    let P_m : Measure (Fin m → α) := Measure.pi fun _ : Fin m ↦ μ
    let ν : Measure (Fin n → Fin m → α) := Measure.pi fun _ : Fin n ↦ P_m
    let k : ℕ := (n + 3) / 4
    ν.real (⋃ g ∈ 𝒩, {Y : Fin n → Fin m → α | ∃ s : Finset (Fin n), s.card = k ∧
      ∀ j ∈ s, η₀ < |sampleMean (fun i : Fin m ↦ g (Y j i)) - ∫ a, g a ∂μ|}) ≤
      Real.exp (-(k : ℝ) / 4) := by
  intro P_m ν k
  rcases 𝒩.eq_empty_or_nonempty with rfl | h𝒩_ne
  · simp [(Real.exp_pos _).le]
  have hk_ge1 : 1 ≤ k := by dsimp only [k]; omega
  have hn_le4k : n ≤ 4 * k := by dsimp only [k]; omega
  have hcard_pos : (0 : ℝ) < (𝒩.card : ℝ) := Nat.cast_pos.mpr h𝒩_ne.card_pos
  have hsingle : ∀ g ∈ 𝒩,
      ν.real {Y : Fin n → Fin m → α | ∃ s : Finset (Fin n), s.card = k ∧
        ∀ j ∈ s, η₀ < |sampleMean (fun i : Fin m ↦ g (Y j i)) - ∫ a, g a ∂μ|} ≤
      (4 * Real.exp 1 * p₀) ^ k := fun g hg𝒩 ↦ by
    have hgℱ : g ∈ ℱ := h𝒩_sub hg𝒩
    let base : Set (Fin m → α) :=
      {y | η₀ < |sampleMean (fun i : Fin m ↦ g (y i)) - ∫ a, g a ∂μ|}
    have hbase_meas : MeasurableSet base :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp
        ((measurable_sampleMean_fin.comp
          (Measurable.of_eval fun i ↦ (hmeas g hgℱ).comp (measurable_pi_apply i))).sub
          measurable_const))
    let E : Fin n → Set (Fin n → Fin m → α) := fun j ↦ (fun Y ↦ Y j) ⁻¹' base
    have hE_ind : iIndepSets (fun j ↦ {s | s = E j ∨ s = Set.univ}) ν := by
      have hind_coord : iIndepFun (fun (j : Fin n) (Y : Fin n → Fin m → α) ↦ Y j) ν :=
        iIndepFun_pi (μ := fun _ : Fin n ↦ P_m) (X := fun _ y ↦ y) (fun _ ↦ aemeasurable_id)
      have hind_sets := ProbabilityTheory.iIndep.iIndepSets' hind_coord
      rw [ProbabilityTheory.iIndepSets_iff] at hind_sets ⊢
      intro s f hf
      refine hind_sets s fun j hj ↦ ?_
      rcases hf j hj with h | h <;> rw [h]
      · exact ⟨base, hbase_meas, rfl⟩
      · exact ⟨Set.univ, MeasurableSet.univ, rfl⟩
    have hE_prob : ∀ j, ν.real (E j) ≤ p₀ := fun j ↦ by
      rw [(measurePreserving_eval (fun _ : Fin n ↦ P_m) j).measureReal_preimage
        hbase_meas.nullMeasurableSet]
      exact hpm g hgℱ
    exact prob_quarter_exceedances_le hn hE_ind hp₀_pos hE_prob
  have hunion : ν.real (⋃ g ∈ 𝒩, {Y : Fin n → Fin m → α | ∃ s : Finset (Fin n), s.card = k ∧
      ∀ j ∈ s, η₀ < |sampleMean (fun i : Fin m ↦ g (Y j i)) - ∫ a, g a ∂μ|}) ≤
      (𝒩.card : ℝ) * (4 * Real.exp 1 * p₀) ^ k :=
    (measureReal_biUnion_finset_le 𝒩 _).trans
      ((Finset.sum_le_sum hsingle).trans_eq (by simp))
  have hlog_inv : (29 / 10 : ℝ) ≤ Real.log (1 / p₀) := by
    have h20 : (20 : ℝ) ≤ 1 / p₀ := by rw [le_div_iff₀ hp₀_pos]; linarith
    exact twenty_nine_div_ten_le_log_twenty.trans (Real.log_le_log (by norm_num) h20)
  have hlog_bound : Real.log ((𝒩.card : ℝ) * (4 * Real.exp 1 * p₀) ^ k) ≤ -(k : ℝ) / 4 := by
    have hpos4 : 0 < 4 * Real.exp 1 * p₀ := by positivity
    rw [Real.log_mul hcard_pos.ne' (pow_pos hpos4 k).ne', Real.log_pow]
    have hlog4e : Real.log (4 * Real.exp 1 * p₀) = 2 * Real.log 2 + 1 - Real.log (1 / p₀) := by
      rw [Real.log_mul (by positivity) hp₀_pos.ne', Real.log_mul (by norm_num) (Real.exp_ne_zero 1),
        Real.log_exp, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow,
        Real.log_div one_ne_zero hp₀_pos.ne', Real.log_one]; push_cast; ring
    have hlog_ep : Real.log (Real.exp 1 / p₀) = 1 + Real.log (1 / p₀) := by
      rw [Real.log_div (Real.exp_ne_zero 1) hp₀_pos.ne', Real.log_exp,
        Real.log_div one_ne_zero hp₀_pos.ne', Real.log_one]; ring
    have hlog2_le : Real.log 2 < 0.694 := Real.log_two_lt_d9.trans (by norm_num)
    have hn4k_r : (n : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast hn_le4k
    have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcard_k : Real.log (𝒩.card : ℝ) ≤ (1 / 25 : ℝ) * (k : ℝ) * (1 + Real.log (1 / p₀)) := by
      rw [hlog_ep] at h𝒩_card; nlinarith
    rw [hlog4e]; nlinarith
  calc _ ≤ (𝒩.card : ℝ) * (4 * Real.exp 1 * p₀) ^ k := hunion
    _ = Real.exp (Real.log ((𝒩.card : ℝ) * (4 * Real.exp 1 * p₀) ^ k)) :=
        (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp (-(k : ℝ) / 4) := Real.exp_le_exp.mpr hlog_bound

/-- Expectation bound `E[Z] ≤ 1 / 32` for the block ramp supremum `Z` over a countable small-`L₂`
centered class `W₀`. -/
private lemma ramp_sup_expect_le (μ : Measure α) [IsProbabilityMeasure μ]
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {W₀ : Set (α → ℝ)} (hW₀_ne : W₀.Nonempty)
    (hW₀_count : W₀.Countable)
    {η₁ η₂ : ℝ} (hη₁ : 0 ≤ η₁) (hη₂ : 0 < η₂) (hη_rel : 16 * η₁ / Real.sqrt (m : ℝ) ≤ η₂)
    (hW₀_props : ∀ w ∈ W₀, Measurable w ∧ MemLp w 2 μ ∧ ∫ a, w a ∂μ = 0 ∧
      ∫ a, (w a) ^ 2 ∂μ ≤ η₁ ^ 2)
    (hrad : ∀ T : Finset (α → ℝ), (T : Set (α → ℝ)) ⊆ W₀ →
      absPopulationRademacherComplexity (Fin n × Fin m) μ (T : Set (α → ℝ)) ≤
        (1 / 512 : ℝ) * η₂) :
    let P_m : Measure (Fin m → α) := Measure.pi fun _ : Fin m ↦ μ
    let ν : Measure (Fin n → Fin m → α) := Measure.pi fun _ : Fin n ↦ P_m
    ∫ Y : Fin n → Fin m → α,
      sSup ((fun w : α → ℝ ↦
        (n : ℝ)⁻¹ * ∑ j : Fin n, rampFunc η₂ (sampleMean (fun i : Fin m ↦ w (Y j i)))) '' W₀)
      ∂ν ≤ 1 / 32 := by
  classical
  intro P_m ν
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let φY (Y : Fin n → Fin m → α) (w : α → ℝ) : ℝ :=
    (n : ℝ)⁻¹ * ∑ j : Fin n, rampFunc η₂ (sampleMean (fun i : Fin m ↦ w (Y j i)))
  have hφ_meas : ∀ w ∈ W₀, Measurable (fun Y ↦ φY Y w) := fun w hw ↦
    measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_rampFunc η₂).comp (measurable_sampleMean_fin.comp
        (Measurable.of_eval fun i ↦
          (hW₀_props w hw).1.comp ((measurable_pi_apply i).comp (measurable_pi_apply j)))))
  have hφ_nn : ∀ Y w, 0 ≤ φY Y w := fun Y w ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ rampFunc_nonneg _ _)
  have hφ_le1 : ∀ Y w, φY Y w ≤ 1 := fun Y w ↦ by
    dsimp only [φY]
    calc (n : ℝ)⁻¹ * ∑ j : Fin n, rampFunc η₂ (sampleMean (fun i : Fin m ↦ w (Y j i)))
        ≤ (n : ℝ)⁻¹ * ∑ _j : Fin n, (1 : ℝ) := by gcongr with j; exact rampFunc_le_one _ _
      _ = 1 := by simp [hn_pos.ne']
  obtain ⟨seq, hseq_eq⟩ := hW₀_count.exists_eq_range hW₀_ne
  let T_fin (M : ℕ) : Finset (α → ℝ) := (Finset.range (M + 1)).image seq
  let Z_fin (M : ℕ) (Y : Fin n → Fin m → α) : ℝ :=
    (T_fin M).sup' (Finset.nonempty_range_add_one.image seq) (φY Y)
  have hT_sub : ∀ M, (T_fin M : Set (α → ℝ)) ⊆ W₀ := fun M w hw ↦ by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hw; rw [hseq_eq]; exact Set.mem_range_self r
  have hZ_fin_meas : ∀ M, Measurable (Z_fin M) := fun M ↦
    measurable_sup'_finset (T_fin M) (Finset.nonempty_range_add_one.image seq)
      (fun w Y ↦ φY Y w) fun w hw ↦ hφ_meas w (hT_sub M hw)
  have hZ_fin_norm : ∀ M Y, ‖Z_fin M Y‖ ≤ 1 := fun M Y ↦ by
    have hT : (T_fin M).Nonempty := (Finset.nonempty_range_add_one (n := M)).image seq
    have ⟨w₀, hw₀⟩ := hT
    have hnn : 0 ≤ Z_fin M Y := (hφ_nn Y w₀).trans (Finset.le_sup' (φY Y) hw₀)
    have hle : Z_fin M Y ≤ 1 := (Finset.sup'_le_iff hT _).mpr fun w _ ↦ hφ_le1 Y w
    rw [Real.norm_of_nonneg hnn]; exact hle
  have hZ_fin_bound : ∀ M, ∫ Y, Z_fin M Y ∂ν ≤ 1 / 32 := fun M ↦ by
    let T : Finset (α → ℝ) := T_fin M
    have hT : T.Nonempty := Finset.nonempty_range_add_one.image seq
    let g_ramp (w : α → ℝ) (y : Fin m → α) : ℝ := rampFunc η₂ (sampleMean (fun i : Fin m ↦ w (y i)))
    let G : Finset ((Fin m → α) → ℝ) := T.image g_ramp
    have hG : G.Nonempty := hT.image g_ramp
    have hg_meas : ∀ g ∈ G, Measurable g := fun g hg ↦ by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hg
      exact (measurable_rampFunc η₂).comp (measurable_sampleMean_fin.comp
        (Measurable.of_eval fun i ↦ (hW₀_props w (hT_sub M hw)).1.comp (measurable_pi_apply i)))
    have hg_int : ∀ g ∈ G, Integrable g P_m := fun g hg ↦
      Integrable.of_bound (hg_meas g hg).aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hg
        rw [Real.norm_of_nonneg (rampFunc_nonneg _ _)]; exact rampFunc_le_one _ _)
    have hpt_split : ∀ Y, Z_fin M Y ≤ (1 / 64 : ℝ) +
        empiricalSupExcess P_m (G : Set ((Fin m → α) → ℝ)) Y := fun Y ↦
      (Finset.sup'_le_iff hT _).mpr fun w hw ↦ by
        have hw0 := hW₀_props w (hT_sub M hw)
        have hmean_le := integral_rampFunc_sampleMean_le μ hm hw0.1 hw0.2.1 hw0.2.2.1 hη₁ hη₂
          hw0.2.2.2 hη_rel
        have hexcess_le : empiricalExpectation Y (g_ramp w) - ∫ y, g_ramp w y ∂P_m ≤
            empiricalSupExcess P_m (G : Set ((Fin m → α) → ℝ)) Y := by
          rw [empiricalSupExcess_coe_finset_eq_sup' P_m hG]
          exact Finset.le_sup' (fun g ↦ empiricalExpectation Y g - ∫ y, g y ∂P_m)
            (Finset.mem_image_of_mem g_ramp hw)
        have hemp_eq : empiricalExpectation Y (g_ramp w) = φY Y w := by
          simp [empiricalExpectation_def, Fintype.card_fin, g_ramp, φY]
        linarith
    have hsym := integral_empiricalSupExcess_finset_le (κ := Fin n) P_m hG hg_meas hg_int
    let B : Finset ((Fin m → α) → ℝ) := T.image fun w y ↦ sampleMean (fun i : Fin m ↦ w (y i))
    have hcontr : populationRademacherComplexity (Fin n) P_m (G : Set ((Fin m → α) → ℝ)) ≤
        (2 / η₂) * absPopulationRademacherComplexity (Fin n) P_m (B : Set ((Fin m → α) → ℝ)) := by
      have hB_meas : ∀ b ∈ B, Measurable b := fun b hb ↦ by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hb
        exact measurable_sampleMean_fin.comp
          (Measurable.of_eval fun i ↦ (hW₀_props w (hT_sub M hw)).1.comp (measurable_pi_apply i))
      have hB_int : ∀ b ∈ B, Integrable b P_m := fun b hb ↦ by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hb
        have hw1 := (hW₀_props w (hT_sub M hw)).2.1.integrable one_le_two
        simpa [sampleMean_apply, Fintype.card_fin, div_eq_inv_mul] using
          (integrable_finsetSum Finset.univ fun (i : Fin m) _ ↦
            (measurePreserving_eval (fun _ : Fin m ↦ μ) i).integrable_comp_of_integrable
              hw1).const_mul ((m : ℝ)⁻¹)
      rw [populationRademacherComplexity_def, absPopulationRademacherComplexity_def,
        ← integral_const_mul]
      refine integral_mono (integrable_empiricalRademacherComplexity_finset P_m hg_meas hg_int)
        ((integrable_absEmpiricalRademacherComplexity_finset P_m hB_meas hB_int).const_mul _)
        fun Y ↦ ?_
      have hG_eq : (G : Set ((Fin m → α) → ℝ)) =
          (fun f y ↦ rampFunc η₂ (f y)) '' (B : Set ((Fin m → α) → ℝ)) := by
        ext g; simp only [G, B, Finset.coe_image, Set.mem_image]
        exact ⟨fun ⟨w, hw, h⟩ ↦ ⟨_, ⟨w, hw, rfl⟩, h⟩, fun ⟨_, ⟨w, hw, rfl⟩, h⟩ ↦ ⟨w, hw, h⟩⟩
      have hB_bdd : ∃ C, ∀ b ∈ (B : Set ((Fin m → α) → ℝ)), ∀ j : Fin n, |b (Y j)| ≤ C := by
        obtain ⟨p₀, _, hp₀⟩ := Finset.exists_max_image (B ×ˢ (Finset.univ : Finset (Fin n)))
          (fun p : ((Fin m → α) → ℝ) × Fin n ↦ |p.1 (Y p.2)|)
          ((hT.image _).product Finset.univ_nonempty)
        exact ⟨|p₀.1 (Y p₀.2)|, fun b hb j ↦
          hp₀ (b, j) (Finset.mem_product.mpr ⟨hb, Finset.mem_univ j⟩)⟩
      rw [hG_eq]
      exact (empiricalRademacherComplexity_comp_lipschitz_le hB_bdd (by positivity) (rampFunc η₂)
        (rampFunc_lipschitz hη₂)).trans (mul_le_mul_of_nonneg_left
          (empiricalRademacherComplexity_le_absEmpiricalRademacherComplexity hB_bdd)
          (by positivity))
    have hdec : absPopulationRademacherComplexity (Fin n) P_m (B : Set ((Fin m → α) → ℝ)) ≤
        2 * absPopulationRademacherComplexity (Fin n × Fin m) μ (T : Set (α → ℝ)) :=
      block_rademacher_decoupling_finset μ hT
        (fun w hw ↦ (hW₀_props w (hT_sub M hw)).1)
        (fun w hw ↦ (hW₀_props w (hT_sub M hw)).2.1.integrable one_le_two)
        (fun w hw ↦ (hW₀_props w (hT_sub M hw)).2.2.1)
    have hradT := hrad T (hT_sub M)
    have hZ_int : Integrable (Z_fin M) ν :=
      Integrable.of_bound (hZ_fin_meas M).aestronglyMeasurable 1 (ae_of_all _ (hZ_fin_norm M))
    have hint_rhs := (integrable_const (1 / 64 : ℝ)).add
      (integrable_empiricalSupExcess_finset (κ := Fin n) P_m hg_meas hg_int)
    calc ∫ Y, Z_fin M Y ∂ν
        ≤ ∫ Y, ((1 / 64 : ℝ) + empiricalSupExcess P_m (G : Set ((Fin m → α) → ℝ)) Y) ∂ν :=
          integral_mono hZ_int hint_rhs hpt_split
      _ = (1 / 64 : ℝ) + ∫ Y, empiricalSupExcess P_m (G : Set ((Fin m → α) → ℝ)) Y ∂ν := by
          rw [integral_add (integrable_const _)
            (integrable_empiricalSupExcess_finset (κ := Fin n) P_m hg_meas hg_int),
            integral_const, probReal_univ, one_smul]
      _ ≤ (1 / 64 : ℝ) + 2 * ((2 / η₂) * (2 * ((1 / 512 : ℝ) * η₂))) := by
          have h1 := hsym.trans (mul_le_mul_of_nonneg_left
            (hcontr.trans (mul_le_mul_of_nonneg_left (hdec.trans
              (mul_le_mul_of_nonneg_left hradT zero_le_two)) (by positivity))) zero_le_two)
          linarith
      _ = 1 / 32 := by field_simp [hη₂.ne']; ring
  have htend : Tendsto (fun M ↦ ∫ Y, Z_fin M Y ∂ν) atTop
      (𝓝 (∫ Y, sSup (φY Y '' W₀) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun M ↦ (hZ_fin_meas M).aestronglyMeasurable) (integrable_const 1)
      (fun M ↦ ae_of_all _ (hZ_fin_norm M)) (ae_of_all _ fun Y ↦ ?_)
    have hZ_eq : sSup (φY Y '' W₀) = sSup (range fun r : ℕ ↦ φY Y (seq r)) := by
      simp only [hseq_eq, ← Set.range_comp]; rfl
    have hZm_eq : ∀ M, Z_fin M Y =
        (Finset.range (M + 1)).sup' Finset.nonempty_range_add_one fun r ↦ φY Y (seq r) := fun M ↦ by
      simp [Z_fin, T_fin, Finset.sup'_image]
    simp_rw [hZm_eq, hZ_eq]
    have hbdd : BddAbove (range fun r : ℕ ↦ φY Y (seq r)) :=
      ⟨1, by rintro _ ⟨r, rfl⟩; exact hφ_le1 Y _⟩
    exact tendsto_atTop_isLUB
      (fun _ _ hmn ↦ Finset.sup'_mono (fun r ↦ φY Y (seq r))
        (Finset.range_mono (Nat.add_le_add_right hmn 1)) Finset.nonempty_range_add_one)
      ⟨by rintro _ ⟨M, rfl⟩; exact (Finset.sup'_le_iff _ _).mpr fun r _ ↦ le_csSup hbdd ⟨r, rfl⟩,
       fun _ hb ↦ csSup_le (range_nonempty _) fun _ ⟨r, h⟩ ↦
        h ▸ (Finset.le_sup' (fun m ↦ φY Y (seq m))
          (Finset.mem_range.mpr (Nat.lt_succ_self r))).trans (hb ⟨r, rfl⟩)⟩
  exact le_of_tendsto htend (Eventually.of_forall hZ_fin_bound)

/-- Markov and McDiarmid tail bounds (Term B) on the block ramp supremum `Z`. -/
private lemma ramp_sup_tail_le (μ : Measure α) [IsProbabilityMeasure μ]
    {n m : ℕ} (hn : 1 ≤ n) {W₀ : Set (α → ℝ)} (hW₀_ne : W₀.Nonempty) (hW₀_count : W₀.Countable)
    (hW₀_meas : ∀ w ∈ W₀, Measurable w) {η₂ : ℝ}
    (hZ_exp : ∫ Y : Fin n → Fin m → α,
      sSup ((fun w : α → ℝ ↦
        (n : ℝ)⁻¹ * ∑ j : Fin n, rampFunc η₂ (sampleMean (fun i : Fin m ↦ w (Y j i)))) '' W₀)
      ∂(Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ μ) ≤ 1 / 32) :
    let P_m : Measure (Fin m → α) := Measure.pi fun _ : Fin m ↦ μ
    let ν : Measure (Fin n → Fin m → α) := Measure.pi fun _ : Fin n ↦ P_m
    let Z : (Fin n → Fin m → α) → ℝ := fun Y ↦
      sSup ((fun w : α → ℝ ↦
        (n : ℝ)⁻¹ * ∑ j : Fin n, rampFunc η₂ (sampleMean (fun i : Fin m ↦ w (Y j i)))) '' W₀)
    ν.real {Y | (1 / 4 : ℝ) ≤ Z Y} ≤ 1 / 8 ∧
    ν.real {Y | (1 / 4 : ℝ) ≤ Z Y} ≤ Real.exp (-(n : ℝ) / 11) := by
  intro P_m ν Z
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hZ_meas : Measurable Z := by
    have heq : Z = fun Y ↦ sSup ((fun w : α → ℝ ↦
        (n : ℝ)⁻¹ * ∑ j : Fin n, rampFunc η₂ (sampleMean (fun i : Fin m ↦ w (Y j i)))) '' W₀) :=
      rfl
    rw [heq]
    exact Measurable.sSup hW₀_count fun w hw ↦
      measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
        (measurable_rampFunc η₂).comp (measurable_sampleMean_fin.comp
          (Measurable.of_eval fun i ↦
            (hW₀_meas w hw).comp ((measurable_pi_apply i).comp (measurable_pi_apply j)))))
  have hZ_nn : ∀ Y, 0 ≤ Z Y := fun Y ↦
    Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ rampFunc_nonneg _ _)
  have hZ_le1 : ∀ Y, Z Y ≤ 1 := fun Y ↦
    Real.sSup_le (by
      rintro _ ⟨w, _, rfl⟩
      calc (n : ℝ)⁻¹ * ∑ j : Fin n, rampFunc η₂ (sampleMean (fun i : Fin m ↦ w (Y j i)))
          ≤ (n : ℝ)⁻¹ * ∑ _j : Fin n, (1 : ℝ) := by gcongr with j; exact rampFunc_le_one _ _
        _ = 1 := by simp [hn_pos.ne']) zero_le_one
  have hZ_int : Integrable Z ν :=
    Integrable.of_bound hZ_meas.aestronglyMeasurable 1 (ae_of_all _ fun Y ↦ by
      rw [Real.norm_of_nonneg (hZ_nn Y)]; exact hZ_le1 Y)
  constructor
  · have hmul := mul_meas_ge_le_integral_of_nonneg (ae_of_all ν hZ_nn) hZ_int (1 / 4 : ℝ)
    have h1 : (1 / 4 : ℝ) * ν.real {Y | (1 / 4 : ℝ) ≤ Z Y} ≤ 1 / 32 :=
      (by simpa [measureReal_def] using hmul : (1 / 4 : ℝ) * _ ≤ ∫ Y, Z Y ∂ν).trans hZ_exp
    linarith
  · have hbd : HasBoundedDifferences Z (fun _ : Fin n ↦ (n : ℝ)⁻¹) := by
      rw [hasBoundedDifferences_iff]
      intro j₀ Y Y' hdiff
      have h1 : ∀ Y₁ Y₂ : Fin n → Fin m → α, (∀ j, j ≠ j₀ → Y₁ j = Y₂ j) →
          Z Y₁ - Z Y₂ ≤ (n : ℝ)⁻¹ := fun Y₁ Y₂ hd ↦ by
        have hbdd2 : BddAbove ((fun w : α → ℝ ↦
            (n : ℝ)⁻¹ * ∑ j : Fin n, rampFunc η₂ (sampleMean (fun i : Fin m ↦ w (Y₂ j i)))) ''
              W₀) := ⟨1, by
          rintro _ ⟨w', _, rfl⟩
          calc (n : ℝ)⁻¹ * ∑ j : Fin n, rampFunc η₂ (sampleMean (fun i : Fin m ↦ w' (Y₂ j i)))
              ≤ (n : ℝ)⁻¹ * ∑ _j : Fin n, (1 : ℝ) := by gcongr with j; exact rampFunc_le_one _ _
            _ = 1 := by simp [hn_pos.ne']⟩
        have hle : Z Y₁ ≤ Z Y₂ + (n : ℝ)⁻¹ := csSup_le (hW₀_ne.image _) fun _ ⟨w, hw, hEq⟩ ↦ by
          rw [← hEq]
          have hterm :
              (n : ℝ)⁻¹ * ∑ j : Fin n, rampFunc η₂ (sampleMean (fun i : Fin m ↦ w (Y₁ j i))) -
              (n : ℝ)⁻¹ * ∑ j : Fin n, rampFunc η₂ (sampleMean (fun i : Fin m ↦ w (Y₂ j i))) ≤
              (n : ℝ)⁻¹ := by
            rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single j₀
              (fun j _ hj ↦ by rw [hd j hj, sub_self]) (fun h ↦ (h (Finset.mem_univ j₀)).elim)]
            have hdiff1 : rampFunc η₂ (sampleMean (fun i : Fin m ↦ w (Y₁ j₀ i))) -
                rampFunc η₂ (sampleMean (fun i : Fin m ↦ w (Y₂ j₀ i))) ≤ 1 := by
              linarith [rampFunc_le_one η₂ (sampleMean (fun i : Fin m ↦ w (Y₁ j₀ i))),
                rampFunc_nonneg η₂ (sampleMean (fun i : Fin m ↦ w (Y₂ j₀ i)))]
            calc (n : ℝ)⁻¹ * _ ≤ (n : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hdiff1 (by positivity)
              _ = (n : ℝ)⁻¹ := mul_one _
          linarith [le_csSup hbdd2 ⟨w, hw, rfl⟩]
        linarith
      exact abs_sub_le_iff.mpr ⟨h1 Y Y' hdiff, h1 Y' Y (fun j hj ↦ (hdiff j hj).symm)⟩
    have hsub : {Y | (1 / 4 : ℝ) ≤ Z Y} ⊆ {Y | (7 / 32 : ℝ) ≤ Z Y - ∫ Y', Z Y' ∂ν} :=
      fun Y hY ↦ by simp only [Set.mem_ofPred_eq] at hY ⊢; linarith
    have hmcd := hbd.measureReal_sub_integral_ge_le (fun _ : Fin n ↦ P_m) hZ_meas
      (ε := (7 / 32 : ℝ)) (by norm_num)
    refine (measureReal_mono hsub (measure_ne_top ν _)).trans (hmcd.trans (Real.exp_le_exp.mpr ?_))
    have hsum_sq : ∑ _j : Fin n, ((n : ℝ)⁻¹) ^ 2 = (n : ℝ)⁻¹ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    rw [hsum_sq]; field_simp [hn_pos.ne']; linarith

end UniformMoMHelpers

/-! ### Main Theorem: Uniform Median-of-Means (`thm:uniform_MOM`) -/

section UniformMoMTheorem

variable {α : Type*} [MeasurableSpace α]

/-- Core uniform Median-of-Means concentration theorem (`thm:uniform_MOM`, finite-subset
Rademacher hypothesis form, requiring no uniform envelope bound on `ℱ`).

With explicit absolute constants `c₁ = 16`, `c₂ = 1 / 100`, `c₃ = 1 / 512`, `c = 1 / 100`, for any
countable class `ℱ` of `L²(μ)` measurable functions and `n * m ≤ N` (`1 ≤ n`, `1 ≤ m`):
1. Every `f ∈ ℱ` has block-mean deviation probability `≤ p₀ ≤ 1 / 20` at threshold `η₀`.
2. `ℱ` has a finite `L₂(μ)` `η₁`-net `𝒩 ⊆ ℱ` with `log |𝒩| ≤ (1 / 100) * n * log (e / p₀)`.
3. Every finite subset `T ⊆ centeredDiffClass μ ℱ` satisfies
   `absPopulationRademacherComplexity (Fin n × Fin m) μ T ≤ (1 / 512) * η₂`.
4. `16 * η₁ / √m ≤ η₂`.

Then with probability at least `1 - exp (-(1 / 100) * n)` under `μ^N`, simultaneously for all
`f ∈ ℱ`, `|momFuncEst hnm x f - ∫ a, f a ∂μ| ≤ η₀ + η₂`. -/
theorem uniform_median_of_means_of_finset_rademacher (μ : Measure α) [IsProbabilityMeasure μ]
    {N n m : ℕ} [NeZero n] (hm : 1 ≤ m) (hnm : n * m ≤ N)
    {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable)
    (hmeas : ∀ f ∈ ℱ, Measurable f) (hmem2 : ∀ f ∈ ℱ, MemLp f 2 μ)
    {η₀ η₁ η₂ p₀ : ℝ} (hη₁ : 0 ≤ η₁) (hη₂ : 0 < η₂) (hp₀_pos : 0 < p₀) (hp₀_hi : p₀ ≤ 1 / 20)
    (hη_rel : 16 * η₁ / Real.sqrt (m : ℝ) ≤ η₂)
    (hpm : ∀ f ∈ ℱ,
      (Measure.pi fun _ : Fin m ↦ μ).real
        {y : Fin m → α | η₀ < |sampleMean (fun i : Fin m ↦ f (y i)) - ∫ a, f a ∂μ|} ≤ p₀)
    {𝒩 : Finset (α → ℝ)} (h𝒩_sub : (𝒩 : Set (α → ℝ)) ⊆ ℱ)
    (h𝒩_cover : ∀ f ∈ ℱ, ∃ g ∈ 𝒩, ∫ a, (f a - g a) ^ 2 ∂μ ≤ η₁ ^ 2)
    (h𝒩_card : Real.log (𝒩.card : ℝ) ≤ (1 / 100 : ℝ) * (n : ℝ) * Real.log (Real.exp 1 / p₀))
    (hrad : ∀ T : Finset (α → ℝ), (T : Set (α → ℝ)) ⊆ centeredDiffClass μ ℱ →
      absPopulationRademacherComplexity (Fin n × Fin m) μ (T : Set (α → ℝ)) ≤
        (1 / 512 : ℝ) * η₂) :
    1 - Real.exp (-(1 / 100 : ℝ) * (n : ℝ)) ≤
      (Measure.pi fun _ : Fin N ↦ μ).real
        {x : Fin N → α | ∀ f ∈ ℱ, |momFuncEst hnm x f - ∫ a, f a ∂μ| ≤ η₀ + η₂} := by
  classical
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let P_m : Measure (Fin m → α) := Measure.pi fun _ : Fin m ↦ μ
  let ν : Measure (Fin n → Fin m → α) := Measure.pi fun _ : Fin n ↦ P_m
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ_ne
  · simp only [Set.mem_empty_iff_false, false_implies, implies_true, Set.ofPred_true, probReal_univ]
    linarith [Real.exp_pos (-(1 / 100 : ℝ) * (n : ℝ))]
  let goodBlocks : Set (Fin n → Fin m → α) :=
    {Y | ∀ f ∈ ℱ, |medianOfMeans (fun j i ↦ f (Y j i)) - ∫ a, f a ∂μ| ≤ η₀ + η₂}
  have hgood_meas : MeasurableSet goodBlocks := by
    have heq : goodBlocks = ⋂ f : ℱ,
        {Y : Fin n → Fin m → α |
          |medianOfMeans (fun j i ↦ f.1 (Y j i)) - ∫ a, f.1 a ∂μ| ≤ η₀ + η₂} := by
      ext Y; simp [goodBlocks]
    have : Countable ℱ := hcount.to_subtype
    rw [heq]
    refine MeasurableSet.iInter fun f ↦ measurableSet_le (continuous_abs.measurable.comp
      ((measurable_medianOfMeans.comp (Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
        (hmeas f.1 f.2).comp ((measurable_pi_apply i).comp (measurable_pi_apply j)))).sub
        measurable_const)) measurable_const
  have hpre : {x : Fin N → α | ∀ f ∈ ℱ, |momFuncEst hnm x f - ∫ a, f a ∂μ| ≤ η₀ + η₂} =
      toBlocks hnm ⁻¹' goodBlocks := by ext x; simp [goodBlocks, momFuncEst_def]
  rw [hpre, (measurePreserving_toBlocks μ hnm).measureReal_preimage hgood_meas.nullMeasurableSet]
  let W₀ : Set (α → ℝ) := {w ∈ centeredDiffClass μ ℱ | ∫ a, (w a) ^ 2 ∂μ ≤ η₁ ^ 2}
  have hW₀_count : W₀.Countable := by
    have hsub : centeredDiffClass μ ℱ ⊆
        (fun p : (α → ℝ) × (α → ℝ) ↦
          fun a ↦ (p.1 a - p.2 a) - ∫ z, (p.1 z - p.2 z) ∂μ) '' (ℱ ×ˢ ℱ) := by
      rintro h ⟨f, hf, g, hg, rfl⟩; exact ⟨(f, g), ⟨hf, hg⟩, rfl⟩
    exact (((hcount.prod hcount).image _).mono hsub).mono (fun _ h ↦ h.1)
  have hW₀_ne : W₀.Nonempty := by
    obtain ⟨f₀, hf₀⟩ := hℱ_ne
    refine ⟨0, ⟨f₀, hf₀, f₀, hf₀, by ext a; simp⟩, ?_⟩
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero]
    positivity
  have hW₀_props : ∀ w ∈ W₀, Measurable w ∧ MemLp w 2 μ ∧ ∫ a, w a ∂μ = 0 ∧
      ∫ a, (w a) ^ 2 ∂μ ≤ η₁ ^ 2 := by
    rintro w ⟨⟨f, hf, g, hg, rfl⟩, hl2⟩
    have hfg_2 : MemLp (fun a ↦ f a - g a) 2 μ := (hmem2 f hf).sub (hmem2 g hg)
    refine ⟨((hmeas f hf).sub (hmeas g hg)).sub measurable_const,
      hfg_2.sub (memLp_const _), ?_, hl2⟩
    rw [integral_sub (hfg_2.integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self]
  let k : ℕ := (n + 3) / 4
  have hk_ge1 : 1 ≤ k := by dsimp only [k]; omega
  have hn_le4k : n ≤ 4 * k := by dsimp only [k]; omega
  let badA : Set (Fin n → Fin m → α) :=
    ⋃ g ∈ 𝒩, {Y | ∃ s : Finset (Fin n), s.card = k ∧
      ∀ j ∈ s, η₀ < |sampleMean (fun i : Fin m ↦ g (Y j i)) - ∫ a, g a ∂μ|}
  let Z : (Fin n → Fin m → α) → ℝ := fun Y ↦
    sSup ((fun w : α → ℝ ↦
      (n : ℝ)⁻¹ * ∑ j : Fin n, rampFunc η₂ (sampleMean (fun i : Fin m ↦ w (Y j i)))) '' W₀)
  let badB : Set (Fin n → Fin m → α) := {Y | (1 / 4 : ℝ) ≤ Z Y}
  have hcompl_sub : goodBlocksᶜ ⊆ badA ∪ badB := by
    intro Y hY
    simp only [goodBlocks, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hY
    obtain ⟨f, hf, hgt⟩ := hY
    obtain ⟨g, hg𝒩, hfg_l2⟩ := h𝒩_cover f hf
    have hgℱ : g ∈ ℱ := h𝒩_sub hg𝒩
    let w : α → ℝ := fun a ↦ (f a - g a) - ∫ z, (f z - g z) ∂μ
    have hw_W₀ : w ∈ W₀ := by
      refine ⟨⟨f, hf, g, hgℱ, rfl⟩, ?_⟩
      have hfg2 : MemLp (fun a ↦ f a - g a) 2 μ := (hmem2 f hf).sub (hmem2 g hgℱ)
      have hint2 : Integrable (fun a ↦ (f a - g a) ^ 2) μ := hfg2.integrable_sq
      have hint1 : Integrable (fun a ↦ f a - g a) μ := hfg2.integrable one_le_two
      set c₀ : ℝ := ∫ z, (f z - g z) ∂μ
      have hexp : ∫ a, (w a) ^ 2 ∂μ = ∫ a, (f a - g a) ^ 2 ∂μ - c₀ ^ 2 := by
        have hsq : (fun a ↦ (w a) ^ 2) =
            fun a ↦ ((f a - g a) ^ 2 - 2 * c₀ * (f a - g a)) + c₀ ^ 2 := by
          ext a; simp only [w, c₀]; ring
        rw [hsq,
          integral_add (f := fun a ↦ (f a - g a) ^ 2 - 2 * c₀ * (f a - g a)) (g := fun _ ↦ c₀ ^ 2)
            (hint2.sub (hint1.const_mul _)) (integrable_const _),
          integral_sub hint2 (hint1.const_mul _), integral_const_mul, integral_const,
          probReal_univ, one_smul]
        dsimp only [c₀]; ring
      nlinarith [sq_nonneg c₀]
    have hcard_f := lt_abs_medianOfMeans_sub_imp_card_le
      (fun j i ↦ f (Y j i)) (∫ a, f a ∂μ) (η₀ + η₂) hgt
    let S_f := Finset.univ.filter fun j : Fin n ↦
      η₀ + η₂ < |sampleMean (fun i : Fin m ↦ f (Y j i)) - ∫ a, f a ∂μ|
    let S_g := Finset.univ.filter fun j : Fin n ↦
      η₀ < |sampleMean (fun i : Fin m ↦ g (Y j i)) - ∫ a, g a ∂μ|
    let S_w := Finset.univ.filter fun j : Fin n ↦
      η₂ ≤ |sampleMean (fun i : Fin m ↦ w (Y j i))|
    have hsub_S : S_f ⊆ S_g ∪ S_w := fun j hj ↦ by
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      have htri : |sampleMean (fun i : Fin m ↦ f (Y j i)) - ∫ a, f a ∂μ| ≤
          |sampleMean (fun i : Fin m ↦ g (Y j i)) - ∫ a, g a ∂μ| +
          |sampleMean (fun i : Fin m ↦ w (Y j i))| := by
        have hlin : sampleMean (fun i : Fin m ↦ f (Y j i)) - ∫ a, f a ∂μ =
            (sampleMean (fun i : Fin m ↦ g (Y j i)) - ∫ a, g a ∂μ) +
            sampleMean (fun i : Fin m ↦ w (Y j i)) := by
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
          simp only [sampleMean_apply, Fintype.card_fin, w]
          rw [integral_sub ((hmem2 f hf).integrable one_le_two)
            ((hmem2 g hgℱ).integrable one_le_two)]
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]; field_simp [hm_pos.ne']; ring
        rw [hlin]; exact abs_add_le _ _
      by_cases h1 : η₀ < |sampleMean (fun i : Fin m ↦ g (Y j i)) - ∫ a, g a ∂μ|
      · exact Or.inl ⟨Finset.mem_univ j, h1⟩
      · exact Or.inr ⟨Finset.mem_univ j, by linarith [hj.2]⟩
    have hcard_le : (n : ℝ) / 2 ≤ (S_g.card : ℝ) + (S_w.card : ℝ) :=
      hcard_f.trans (by
        exact_mod_cast (Finset.card_le_card hsub_S).trans (Finset.card_union_le _ _))
    by_cases hA : k ≤ S_g.card
    · obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hA
      exact Or.inl (Set.mem_iUnion₂.mpr ⟨g, hg𝒩, s, hs_card,
        fun j hj ↦ (Finset.mem_filter.mp (hs_sub hj)).2⟩)
    · right
      have hSg_lt : (S_g.card : ℝ) < (n : ℝ) / 4 := by
        have hnat : 4 * S_g.card < n := by dsimp only [k] at hA; omega
        have hr : 4 * (S_g.card : ℝ) < (n : ℝ) := by exact_mod_cast hnat
        linarith
      have hsum_ge : (S_w.card : ℝ) ≤
          ∑ j : Fin n, rampFunc η₂ (sampleMean (fun i : Fin m ↦ w (Y j i))) :=
        calc (S_w.card : ℝ) = ∑ _j ∈ S_w, (1 : ℝ) := by simp
          _ ≤ ∑ j ∈ S_w, rampFunc η₂ (sampleMean (fun i : Fin m ↦ w (Y j i))) :=
              Finset.sum_le_sum fun j hj ↦ by
                rw [rampFunc_eq_one_of_le_abs hη₂ (Finset.mem_filter.mp hj).2]
          _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ rampFunc_nonneg _ _
      have hramp_ge : (1 / 4 : ℝ) ≤
          (n : ℝ)⁻¹ * ∑ j : Fin n, rampFunc η₂ (sampleMean (fun i : Fin m ↦ w (Y j i))) := by
        rw [inv_mul_eq_div, le_div_iff₀ hn_pos]; linarith
      have hbdd : BddAbove ((fun w : α → ℝ ↦
          (n : ℝ)⁻¹ * ∑ j : Fin n, rampFunc η₂ (sampleMean (fun i : Fin m ↦ w (Y j i)))) '' W₀) :=
        ⟨1, by
          rintro _ ⟨w', _, rfl⟩
          calc (n : ℝ)⁻¹ * ∑ j : Fin n, rampFunc η₂ (sampleMean (fun i : Fin m ↦ w' (Y j i)))
              ≤ (n : ℝ)⁻¹ * ∑ _j : Fin n, (1 : ℝ) := by gcongr with j; exact rampFunc_le_one _ _
            _ = 1 := by simp [hn_pos.ne']⟩
      exact hramp_ge.trans (le_csSup hbdd ⟨w, hw_W₀, rfl⟩)
  have hbadA_le := net_exceedance_prob_le μ hn hmeas hp₀_pos hp₀_hi hpm h𝒩_sub h𝒩_card
  have hZ_exp := ramp_sup_expect_le μ hn hm hW₀_ne hW₀_count hη₁ hη₂ hη_rel hW₀_props
    fun T hT ↦ hrad T (fun w hw ↦ (hT hw).1)
  obtain ⟨hbadB_markov, hbadB_mcd⟩ := ramp_sup_tail_le μ hn hW₀_ne hW₀_count
    (fun w hw ↦ (hW₀_props w hw).1) hZ_exp
  have hsum : ν.real badA + ν.real badB ≤ Real.exp (-(1 / 100 : ℝ) * (n : ℝ)) := by
    by_cases hn4 : n ≤ 4
    · have hA1 : Real.exp (-(k : ℝ) / 4) ≤ 4 / 5 := by
        have hk1 : (1 / 4 : ℝ) ≤ (k : ℝ) / 4 := by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
          linarith
        calc Real.exp (-(k : ℝ) / 4)
            ≤ Real.exp (-(1 / 4 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp (1 / 4 : ℝ))⁻¹ := Real.exp_neg _
          _ ≤ (5 / 4 : ℝ)⁻¹ :=
              inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 4 : ℝ)])
          _ = 4 / 5 := by norm_num
      have hE : (96 / 100 : ℝ) ≤ Real.exp (-(1 / 100 : ℝ) * (n : ℝ)) := by
        have hn_r : (n : ℝ) ≤ 4 := by exact_mod_cast hn4
        linarith [Real.add_one_le_exp (-(1 / 100 : ℝ) * (n : ℝ))]
      linarith
    · by_cases hn15 : n ≤ 15
      · have hk2 : 2 ≤ k := by dsimp only [k]; omega
        have hA2 : Real.exp (-(k : ℝ) / 4) ≤ 2 / 3 := by
          have hk2' : (1 / 2 : ℝ) ≤ (k : ℝ) / 4 := by
            have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
            linarith
          calc Real.exp (-(k : ℝ) / 4)
              ≤ Real.exp (-(1 / 2 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
            _ = (Real.exp (1 / 2 : ℝ))⁻¹ := Real.exp_neg _
            _ ≤ (3 / 2 : ℝ)⁻¹ :=
                inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 2 : ℝ)])
            _ = 2 / 3 := by norm_num
        have hE : (85 / 100 : ℝ) ≤ Real.exp (-(1 / 100 : ℝ) * (n : ℝ)) := by
          have hn_r : (n : ℝ) ≤ 15 := by exact_mod_cast hn15
          linarith [Real.add_one_le_exp (-(1 / 100 : ℝ) * (n : ℝ))]
        linarith
      · have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 16 ≤ n)
        have hA3 : Real.exp (-(k : ℝ) / 4) ≤ Real.exp (-(n : ℝ) / 16) := by
          have hn4k : (n : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast hn_le4k
          exact Real.exp_le_exp.mpr (by linarith)
        have hB3 : Real.exp (-(n : ℝ) / 11) ≤ Real.exp (-(n : ℝ) / 16) :=
          Real.exp_le_exp.mpr (by linarith)
        have hlog2 : Real.log 2 < 0.7 := Real.log_two_lt_d9.trans (by norm_num)
        calc ν.real badA + ν.real badB
            ≤ Real.exp (-(n : ℝ) / 16) + Real.exp (-(n : ℝ) / 16) :=
              add_le_add (hbadA_le.trans hA3) (hbadB_mcd.trans hB3)
          _ = Real.exp (Real.log 2 + -(n : ℝ) / 16) := by
              rw [Real.exp_add, Real.exp_log two_pos, two_mul]
          _ ≤ Real.exp (-(1 / 100 : ℝ) * (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have hcompl_le : ν.real goodBlocksᶜ ≤ Real.exp (-(1 / 100 : ℝ) * (n : ℝ)) :=
    ((measureReal_mono hcompl_sub (measure_ne_top ν _)).trans (measureReal_union_le _ _)).trans hsum
  have hcompl_eq : ν.real goodBlocks = 1 - ν.real goodBlocksᶜ := by
    rw [measureReal_compl hgood_meas, probReal_univ]; ring
  linarith

/-- **Theorem `thm:uniform_MOM`** (`main.tex:1153-1170`, Lugosi–Mendelson 2019 Theorem 2):
for `1 ≤ n ≤ N`, `m = N / n`, countable `L²(μ)` class `ℱ` whose centered difference class
`W̄ = centeredDiffClass μ ℱ` is pointwise bounded and has integrable empirical Rademacher
complexity, under:
1. `p_m(η₀) ≤ p₀ ≤ 1 / 20`,
2. `log |𝒩| ≤ (1 / 100) * n * log (e / p₀)` for a finite `L₂(μ)` `η₁`-net `𝒩 ⊆ ℱ`,
3. `absPopulationRademacherComplexity (Fin N) μ W̄ ≤ (1 / 1024) * η₂`,
4. `16 * η₁ / √m ≤ η₂`,

with probability at least `1 - exp (-(1 / 100) * n)`, simultaneously for all `f ∈ ℱ`,
`|momFuncEst hnm x f - ∫ a, f a ∂μ| ≤ η₀ + η₂`. -/
theorem uniform_median_of_means (μ : Measure α) [IsProbabilityMeasure μ]
    {N n : ℕ} [NeZero n] (hnN : n ≤ N)
    {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable)
    (hmeas : ∀ f ∈ ℱ, Measurable f) (hmem2 : ∀ f ∈ ℱ, MemLp f 2 μ)
    (hbdd : ∀ x : Fin N → α, ∃ C, ∀ w ∈ centeredDiffClass μ ℱ, ∀ i : Fin N, |w (x i)| ≤ C)
    (hint_rad : Integrable (absEmpiricalRademacherComplexity (centeredDiffClass μ ℱ))
      (Measure.pi fun _ : Fin N ↦ μ))
    {η₀ η₁ η₂ p₀ : ℝ} (hη₁ : 0 ≤ η₁) (hη₂ : 0 < η₂) (hp₀_pos : 0 < p₀) (hp₀_hi : p₀ ≤ 1 / 20)
    (hη_rel : 16 * η₁ / Real.sqrt ((N / n : ℕ) : ℝ) ≤ η₂)
    (hpm : ∀ f ∈ ℱ,
      (Measure.pi fun _ : Fin (N / n) ↦ μ).real
        {y : Fin (N / n) → α | η₀ < |sampleMean (fun i : Fin (N / n) ↦ f (y i)) - ∫ a, f a ∂μ|}
        ≤ p₀)
    {𝒩 : Finset (α → ℝ)} (h𝒩_sub : (𝒩 : Set (α → ℝ)) ⊆ ℱ)
    (h𝒩_cover : ∀ f ∈ ℱ, ∃ g ∈ 𝒩, ∫ a, (f a - g a) ^ 2 ∂μ ≤ η₁ ^ 2)
    (h𝒩_card : Real.log (𝒩.card : ℝ) ≤ (1 / 100 : ℝ) * (n : ℝ) * Real.log (Real.exp 1 / p₀))
    (hrad : absPopulationRademacherComplexity (Fin N) μ (centeredDiffClass μ ℱ) ≤
      (1 / 1024 : ℝ) * η₂) :
    1 - Real.exp (-(1 / 100 : ℝ) * (n : ℝ)) ≤
      (Measure.pi fun _ : Fin N ↦ μ).real
        {x : Fin N → α | ∀ f ∈ ℱ,
          |momFuncEst (Nat.mul_div_le N n) x f - ∫ a, f a ∂μ| ≤ η₀ + η₂} := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  set m : ℕ := N / n
  have hm : 1 ≤ m := Nat.div_pos hnN (by omega)
  have hnm : n * m ≤ N := Nat.mul_div_le N n
  have hN_le2 : N ≤ 2 * (n * m) := by
    have hrem : N % n < n := Nat.mod_lt N (by omega)
    have hdiv : n * m + N % n = N := Nat.div_add_mod N n
    have hn_le_nm : n ≤ n * m := Nat.le_mul_of_pos_right n (by omega)
    omega
  refine uniform_median_of_means_of_finset_rademacher μ hm hnm hcount hmeas hmem2 hη₁ hη₂ hp₀_pos
    hp₀_hi hη_rel hpm h𝒩_sub h𝒩_cover h𝒩_card fun T hT_sub ↦ ?_
  rcases T.eq_empty_or_nonempty with rfl | hT_ne
  · simp only [Finset.coe_empty, absPopulationRademacherComplexity_empty]; positivity
  have hT_meas : ∀ w ∈ T, Measurable w := fun w hw ↦ by
    obtain ⟨f, hf, g, hg, rfl⟩ := hT_sub hw
    exact ((hmeas f hf).sub (hmeas g hg)).sub measurable_const
  have hT_int : ∀ w ∈ T, Integrable w μ := fun w hw ↦ by
    obtain ⟨f, hf, g, hg, rfl⟩ := hT_sub hw
    exact (((hmem2 f hf).sub (hmem2 g hg)).integrable one_le_two).sub (integrable_const _)
  let emb : Fin n × Fin m ↪ Fin N :=
    ⟨fun p ↦ blockIndex hnm p.1 p.2, blockIndex_injective hnm⟩
  have hmono_card := card_mul_absPopulationRademacher_le_of_embedding μ emb hT_ne hT_meas hT_int
  have hT_le_W : absPopulationRademacherComplexity (Fin N) μ (T : Set (α → ℝ)) ≤
      absPopulationRademacherComplexity (Fin N) μ (centeredDiffClass μ ℱ) := by
    rw [absPopulationRademacherComplexity_def, absPopulationRademacherComplexity_def]
    exact integral_mono (integrable_absEmpiricalRademacherComplexity_finset μ hT_meas hT_int)
      hint_rad fun x ↦ absEmpiricalRademacherComplexity_mono hT_sub (hbdd x)
  have hnm_pos : (0 : ℝ) < (n : ℝ) * (m : ℝ) := by positivity
  have hN_le2r : (N : ℝ) ≤ 2 * ((n : ℝ) * (m : ℝ)) := by exact_mod_cast hN_le2
  have hcard_prod : (Fintype.card (Fin n × Fin m) : ℝ) = (n : ℝ) * (m : ℝ) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  rw [hcard_prod, Fintype.card_fin] at hmono_card
  have hT_nn : 0 ≤ absPopulationRademacherComplexity (Fin N) μ (T : Set (α → ℝ)) := by
    rw [absPopulationRademacherComplexity_def]
    exact integral_nonneg fun x ↦ absEmpiricalRademacherComplexity_nonneg _ x
  calc absPopulationRademacherComplexity (Fin n × Fin m) μ (T : Set (α → ℝ))
      ≤ ((N : ℝ) / ((n : ℝ) * (m : ℝ))) *
          absPopulationRademacherComplexity (Fin N) μ (T : Set (α → ℝ)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hnm_pos, mul_comm]; exact hmono_card
    _ ≤ 2 * absPopulationRademacherComplexity (Fin N) μ (centeredDiffClass μ ℱ) := by
        have hratio : (N : ℝ) / ((n : ℝ) * (m : ℝ)) ≤ 2 := (div_le_iff₀ hnm_pos).mpr hN_le2r
        nlinarith
    _ ≤ (1 / 512 : ℝ) * η₂ := by linarith

end UniformMoMTheorem

end Papers.arxiv_2402_08288
