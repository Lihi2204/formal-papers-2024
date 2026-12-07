module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan P Williams, Yang Liu, "Decision
   theory via model-free generalized fiducial inference", arXiv:2405.10458v1,
   https://arxiv.org/abs/2405.10458v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SublinearExpectation.Capacity
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2405_10458.FocalCoverage

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Credal Sets and MFGF Upper Risk Reduction

Formalization of the MFGF upper probability `\umu(B)`, credal set `\cred(\mu)` and its exact
focal-set probability characterization (Eq. (4), `manuscript_mfgf_risk.tex:156-158`), Dirac-mixture
compatibility witnesses, and the reduction of the credal upper prevision risk
(Eq. (6), `manuscript_mfgf_risk.tex:175-177`) to the focal-set supremum average
(Eq. (7), `manuscript_mfgf_risk.tex:190-192`) in Sections 2–3 of `manuscript_mfgf_risk.tex`.

## Main declarations

- `mfgfFocalUpperProb`, `mfgfFocalUpperProb_focalSet`, `mfgfFocalUpperProb_eq_sum`: credal upper
  probability `\umu(B)` induced by hitting focal sets intersecting `B`.
- `mfgfCredalSet`, `mem_mfgfCredalSet_iff`, `mem_mfgfCredalSet_iff_focal`: credal set `\cred(\mu)`
  and the characterization `\Delta ∈ \cred(\mu) ↔ ∀ k ∈ Icc 1 (n + 1), \Delta.real (A_n(k)) =
  1 / (n + 1)` (Eq. (4), `manuscript_mfgf_risk.tex:156-158`).
- `mfgfFocalDiracMixture`, `mfgfFocalDiracMixture_mem_mfgfCredalSet`,
  `integral_mfgfFocalDiracMixture`: Dirac-mixture probability measures in `\cred(\mu)`
  concentrating mass `1 / (n + 1)` on one point from each focal set.
- `mfgfMeasureRisk`, `mfgfCredalUpperRisk`, `mfgfUpperRisk`,
  `mfgfCredalUpperRisk_eq_mfgfUpperRisk`: credal upper prevision risk
  `\risk_\mu(\vartheta) := sup_{\Delta ∈ \cred(\mu)} ∫ \ell(\vartheta, y) d\Delta(y)`
  (Eq. (6), `manuscript_mfgf_risk.tex:175-177`) and its exact equivalence to the focal-set supremum
  average `(n + 1)⁻¹ ∑_{v=1}^{n+1} sup_{y ∈ A_n(v)} \ell(\vartheta, y)`
  (Eq. (7), `manuscript_mfgf_risk.tex:190-192`).

## Source correspondence

- `manuscript_mfgf_risk.tex` (arXiv:2405.10458v1):
  - Section 2 (Eq. (4), `L156-158`): `mfgfFocalUpperProb`, `mfgfCredalSet`,
    `mem_mfgfCredalSet_iff_focal`.
  - Section 3 (Eq. (6), `L175-177`, and Eq. (7), `L190-192`): `mfgfMeasureRisk`,
    `mfgfCredalUpperRisk`, `mfgfUpperRisk`, `mfgfCredalUpperRisk_eq_mfgfUpperRisk`.
-/

public section

namespace Papers.arxiv_2405_10458

open ProbabilityTheory MeasureTheory Set Finset
open scoped ENNReal

section CredalSetAndUpperRisk

/-- The imprecise GF upper probability `\umu(B)` equal to the auxiliary probability of hitting a
focal set intersecting `B`. -/
@[expose] noncomputable def mfgfFocalUpperProb {n : ℕ} {𝒴 : Type*} (Ψ : (Fin n → 𝒴) → 𝒴 → ℝ)
    (yObs : Fin n → 𝒴) (B : Set 𝒴) : ℝ :=
  (mfgfAuxMeasure n).real {v : Fin (n + 1) | (mfgfFocalSet Ψ yObs (v.val + 1) ∩ B).Nonempty}

/-- Definitional unfolding of `mfgfFocalUpperProb`. -/
lemma mfgfFocalUpperProb_def {n : ℕ} {𝒴 : Type*} (Ψ : (Fin n → 𝒴) → 𝒴 → ℝ)
    (yObs : Fin n → 𝒴) (B : Set 𝒴) :
    mfgfFocalUpperProb Ψ yObs B =
      (mfgfAuxMeasure n).real
        {v : Fin (n + 1) | (mfgfFocalSet Ψ yObs (v.val + 1) ∩ B).Nonempty} := rfl

/-- On each focal set `A_n(k)` (`k ∈ {1, ..., n + 1}`), `mfgfFocalUpperProb Ψ yObs (A_n(k))` is
`1 / (n + 1)` whenever `A_n(k)` is nonempty. -/
lemma mfgfFocalUpperProb_focalSet {n : ℕ} {𝒴 : Type*} (Ψ : (Fin n → 𝒴) → 𝒴 → ℝ)
    (yObs : Fin n → 𝒴) {k : ℕ} (hk : k ∈ Finset.Icc 1 (n + 1))
    (hne : (mfgfFocalSet Ψ yObs k).Nonempty) :
    mfgfFocalUpperProb Ψ yObs (mfgfFocalSet Ψ yObs k) = 1 / ((n : ℝ) + 1) := by
  have hk_bd := Finset.mem_Icc.mp hk
  let v₀ : Fin (n + 1) := ⟨k - 1, by omega⟩
  have hset :
      {v : Fin (n + 1) |
          (mfgfFocalSet Ψ yObs (v.val + 1) ∩ mfgfFocalSet Ψ yObs k).Nonempty} = {v₀} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, hy₁, hy₂⟩
      have heq : v.val + 1 = k :=
        (mem_mfgfFocalSet_iff.mp hy₁).symm.trans (mem_mfgfFocalSet_iff.mp hy₂)
      ext
      dsimp [v₀]
      omega
    · rintro rfl
      have hv₀ : v₀.val + 1 = k := by dsimp [v₀]; omega
      rw [hv₀, Set.inter_self]
      exact hne
  rw [mfgfFocalUpperProb_def, hset, mfgfAuxMeasure_real_singleton]

/-- Sum representation of the credal upper probability `\umu(B)` over focal sets intersecting
`B`. -/
lemma mfgfFocalUpperProb_eq_sum {n : ℕ} {𝒴 : Type*} (Ψ : (Fin n → 𝒴) → 𝒴 → ℝ)
    (yObs : Fin n → 𝒴) (B : Set 𝒴) :
    mfgfFocalUpperProb Ψ yObs B =
      ∑ v : Fin (n + 1),
        Set.indicator {w : Fin (n + 1) | (mfgfFocalSet Ψ yObs (w.val + 1) ∩ B).Nonempty}
          (fun _ ↦ 1 / ((n : ℝ) + 1)) v := by
  classical
  let E : Set (Fin (n + 1)) :=
    {w : Fin (n + 1) | (mfgfFocalSet Ψ yObs (w.val + 1) ∩ B).Nonempty}
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun w : Fin (n + 1) ↦ w ∈ E
  have hset : E = (S : Set (Fin (n + 1))) := by
    ext v
    simp [S]
  rw [mfgfFocalUpperProb_def]
  change (mfgfAuxMeasure n).real E =
    ∑ v : Fin (n + 1), E.indicator (fun _ ↦ 1 / ((n : ℝ) + 1)) v
  rw [hset, mfgfAuxMeasure_real_eq_card_div, Finset.card_filter]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← hset]
  by_cases hv : v ∈ E
  · simp [hv]
  · simp [hv]

/-- **Credal set `\cred(\mu)` (Section 2).** Probability measures `\Delta` on `𝒴` dominated by
the MFGF upper probability on every measurable set `B`: `\Delta.real B ≤ \umu(B)`. -/
@[expose] def mfgfCredalSet {n : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (Ψ : (Fin n → 𝒴) → 𝒴 → ℝ) (yObs : Fin n → 𝒴) : Set (Measure 𝒴) :=
  {Δ : Measure 𝒴 | IsProbabilityMeasure Δ ∧ ∀ B : Set 𝒴, MeasurableSet B →
    Δ.real B ≤ mfgfFocalUpperProb Ψ yObs B}

/-- Definitional unfolding of `mfgfCredalSet`. -/
lemma mfgfCredalSet_def {n : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (Ψ : (Fin n → 𝒴) → 𝒴 → ℝ) (yObs : Fin n → 𝒴) :
    mfgfCredalSet Ψ yObs =
      {Δ : Measure 𝒴 | IsProbabilityMeasure Δ ∧ ∀ B : Set 𝒴, MeasurableSet B →
        Δ.real B ≤ mfgfFocalUpperProb Ψ yObs B} := rfl

/-- Membership characterization for `mfgfCredalSet`. -/
lemma mem_mfgfCredalSet_iff {n : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {Ψ : (Fin n → 𝒴) → 𝒴 → ℝ} {yObs : Fin n → 𝒴} {Δ : Measure 𝒴} :
    Δ ∈ mfgfCredalSet Ψ yObs ↔
      IsProbabilityMeasure Δ ∧ ∀ B : Set 𝒴, MeasurableSet B →
        Δ.real B ≤ mfgfFocalUpperProb Ψ yObs B := Iff.rfl

/-- **Section 2 / Eq. (4) (`manuscript_mfgf_risk.tex:156-158`).** When `Ψ` is jointly measurable
and every focal set `A_n(k)` (`k ∈ {1, ..., n + 1}`) is nonempty, a probability measure `Δ` lies
in `\cred(\mu)` if and only if `Δ.real (A_n(k)) = 1 / (n + 1)` for every `k ∈ {1, ..., n + 1}`.
-/
theorem mem_mfgfCredalSet_iff_focal {n : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {Ψ : (Fin n → 𝒴) → 𝒴 → ℝ} (hΨ : Measurable (Function.uncurry Ψ)) (yObs : Fin n → 𝒴)
    (hne : ∀ k ∈ Finset.Icc 1 (n + 1), (mfgfFocalSet Ψ yObs k).Nonempty)
    {Δ : Measure 𝒴} [IsProbabilityMeasure Δ] :
    Δ ∈ mfgfCredalSet Ψ yObs ↔
      ∀ k ∈ Finset.Icc 1 (n + 1), Δ.real (mfgfFocalSet Ψ yObs k) = 1 / ((n : ℝ) + 1) := by
  constructor
  · intro hΔ k hk
    have hupper : ∀ j ∈ Finset.Icc 1 (n + 1),
        Δ.real (mfgfFocalSet Ψ yObs j) ≤ 1 / ((n : ℝ) + 1) := by
      intro j hj
      have hm := measurableSet_mfgfFocalSet hΨ yObs j
      exact (hΔ.2 _ hm).trans_eq (mfgfFocalUpperProb_focalSet Ψ yObs hj (hne j hj))
    have hsum : ∑ j ∈ Finset.Icc 1 (n + 1), Δ.real (mfgfFocalSet Ψ yObs j) = 1 := by
      have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 (n + 1)) : Set ℕ) (mfgfFocalSet Ψ yObs) :=
        fun v₁ _ v₂ _ hne ↦ pairwiseDisjoint_mfgfFocalSet Ψ yObs trivial trivial hne
      rw [← measureReal_biUnion_finset hdisj (fun j _ ↦ measurableSet_mfgfFocalSet hΨ yObs j),
        biUnion_mfgfFocalSet_Icc, probReal_univ]
    have hsum_ub : ∑ j ∈ Finset.Icc 1 (n + 1), (1 / ((n : ℝ) + 1)) = 1 := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hsub : n + 1 + 1 - 1 = n + 1 := by omega
      rw [hsub]
      push_cast
      have hn_pos : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    have hle_sum : ∑ j ∈ Finset.Icc 1 (n + 1), Δ.real (mfgfFocalSet Ψ yObs j) ≤
        ∑ j ∈ Finset.Icc 1 (n + 1), (1 / ((n : ℝ) + 1)) :=
      Finset.sum_le_sum hupper
    have hall := (Finset.sum_eq_sum_iff_of_le hupper).mp
      (le_antisymm hle_sum (by linarith : ∑ j ∈ Finset.Icc 1 (n + 1), (1 / ((n : ℝ) + 1)) ≤
        ∑ j ∈ Finset.Icc 1 (n + 1), Δ.real (mfgfFocalSet Ψ yObs j)))
    exact hall k hk
  · intro hΔ
    refine ⟨inferInstance, fun B hB ↦ ?_⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 (n + 1)) : Set ℕ)
        (fun k ↦ mfgfFocalSet Ψ yObs k ∩ B) := by
      intro k₁ _ k₂ _ hne'
      exact (pairwiseDisjoint_mfgfFocalSet Ψ yObs trivial trivial hne').mono
        Set.inter_subset_left Set.inter_subset_left
    have hmeas : ∀ k ∈ Finset.Icc 1 (n + 1), MeasurableSet (mfgfFocalSet Ψ yObs k ∩ B) :=
      fun k _ ↦ (measurableSet_mfgfFocalSet hΨ yObs k).inter hB
    have hB_eq : (⋃ k ∈ Finset.Icc 1 (n + 1), (mfgfFocalSet Ψ yObs k ∩ B)) = B := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_and_right]
      constructor
      · rintro ⟨_, hyB⟩; exact hyB
      · intro hyB
        have huniv : y ∈ ⋃ k ∈ Finset.Icc 1 (n + 1), mfgfFocalSet Ψ yObs k := by
          rw [biUnion_mfgfFocalSet_Icc]; trivial
        exact ⟨Set.mem_iUnion₂.mp huniv, hyB⟩
    have hΔ_decomp :
        Δ.real B = ∑ k ∈ Finset.Icc 1 (n + 1), Δ.real (mfgfFocalSet Ψ yObs k ∩ B) := by
      conv_lhs => rw [← hB_eq]
      exact measureReal_biUnion_finset hdisj hmeas
    rw [hΔ_decomp, mfgfFocalUpperProb_eq_sum]
    have hterm :
        ∑ v : Fin (n + 1),
            Set.indicator {w : Fin (n + 1) | (mfgfFocalSet Ψ yObs (w.val + 1) ∩ B).Nonempty}
              (fun _ ↦ 1 / ((n : ℝ) + 1)) v =
          ∑ k ∈ Finset.Icc 1 (n + 1),
            Set.indicator {m : ℕ | (mfgfFocalSet Ψ yObs m ∩ B).Nonempty}
              (fun _ ↦ 1 / ((n : ℝ) + 1)) k := by
      refine Finset.sum_bij (fun (v : Fin (n + 1)) _ ↦ v.val + 1) ?_ ?_ ?_ ?_
      · intro v _
        exact Finset.mem_Icc.mpr ⟨by omega, v.isLt⟩
      · intro v₁ _ v₂ _ h
        ext
        omega
      · intro k hk
        have hk' := Finset.mem_Icc.mp hk
        exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · intro v _
        by_cases hv : (mfgfFocalSet Ψ yObs (v.val + 1) ∩ B).Nonempty
        · simp [hv]
        · simp [hv]
    rw [hterm]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    by_cases hne_k : (mfgfFocalSet Ψ yObs k ∩ B).Nonempty
    · have hmem : k ∈ {m : ℕ | (mfgfFocalSet Ψ yObs m ∩ B).Nonempty} := hne_k
      rw [Set.indicator_of_mem hmem]
      exact (measureReal_mono Set.inter_subset_left).trans_eq (hΔ k hk)
    · have hnot : k ∉ {m : ℕ | (mfgfFocalSet Ψ yObs m ∩ B).Nonempty} := hne_k
      have hempty : mfgfFocalSet Ψ yObs k ∩ B = ∅ := Set.not_nonempty_iff_eq_empty.mp hne_k
      rw [Set.indicator_of_notMem hnot, hempty, measureReal_empty]

/-- Explicit Dirac-mixture witness in `mfgfCredalSet Ψ yObs` concentrating mass `1 / (n + 1)` on an
arbitrary point `x v ∈ A_n(v.val + 1)` from each focal set. -/
@[expose] noncomputable def mfgfFocalDiracMixture {n : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (x : Fin (n + 1) → 𝒴) : Measure 𝒴 :=
  (((n : ℝ≥0∞) + 1)⁻¹) • ∑ v : Fin (n + 1), Measure.dirac (x v)

/-- Definitional unfolding of `mfgfFocalDiracMixture`. -/
lemma mfgfFocalDiracMixture_def {n : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴] (x : Fin (n + 1) → 𝒴) :
    mfgfFocalDiracMixture x = (((n : ℝ≥0∞) + 1)⁻¹) • ∑ v : Fin (n + 1), Measure.dirac (x v) :=
  rfl

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ v ∈ s, μ v) A = ∑ v ∈ s, μ v A := by
  classical
  refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
  simp [Finset.sum_insert ha, ih]

instance instIsProbabilityMeasureMfgfFocalDiracMixture {n : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (x : Fin (n + 1) → 𝒴) :
    IsProbabilityMeasure (mfgfFocalDiracMixture x) where
  measure_univ := by
    rw [mfgfFocalDiracMixture_def, smul_apply, finset_sum_measure_apply]
    simp only [measure_univ, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      smul_eq_mul]
    push_cast
    exact ENNReal.inv_mul_cancel (by positivity) (by simp)

/-- Every `mfgfFocalDiracMixture x` with `x v ∈ A_n(v.val + 1)` belongs to
`mfgfCredalSet Ψ yObs`. -/
theorem mfgfFocalDiracMixture_mem_mfgfCredalSet {n : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {Ψ : (Fin n → 𝒴) → 𝒴 → ℝ} (hΨ : Measurable (Function.uncurry Ψ))
    (yObs : Fin n → 𝒴)
    (hne : ∀ k ∈ Finset.Icc 1 (n + 1), (mfgfFocalSet Ψ yObs k).Nonempty)
    {x : Fin (n + 1) → 𝒴} (hx : ∀ v : Fin (n + 1), x v ∈ mfgfFocalSet Ψ yObs (v.val + 1)) :
    mfgfFocalDiracMixture x ∈ mfgfCredalSet Ψ yObs := by
  rw [mem_mfgfCredalSet_iff_focal hΨ yObs hne]
  intro k hk
  have hk' := Finset.mem_Icc.mp hk
  let v₀ : Fin (n + 1) := ⟨k - 1, by omega⟩
  have hm := measurableSet_mfgfFocalSet hΨ yObs k
  rw [measureReal_def, mfgfFocalDiracMixture_def, smul_apply,
    finset_sum_measure_apply, smul_eq_mul]
  have hsum : ∑ v : Fin (n + 1), Measure.dirac (x v) (mfgfFocalSet Ψ yObs k) = 1 := by
    rw [Finset.sum_eq_single v₀]
    · have hv₀ : v₀.val + 1 = k := by dsimp [v₀]; omega
      rw [Measure.dirac_apply' _ hm, Set.indicator_of_mem (hv₀ ▸ hx v₀)]
      rfl
    · intro v _ hv
      have hne_rank : v.val + 1 ≠ k := by
        intro heq
        apply hv
        ext
        dsimp [v₀]
        omega
      have hnot : x v ∉ mfgfFocalSet Ψ yObs k := fun hmem ↦
        hne_rank ((mem_mfgfFocalSet_iff.mp (hx v)).symm.trans (mem_mfgfFocalSet_iff.mp hmem))
      rw [Measure.dirac_apply' _ hm, Set.indicator_of_notMem hnot]
    · intro h
      exact False.elim (h (Finset.mem_univ v₀))
  rw [hsum, mul_one, ENNReal.toReal_inv,
    ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top,
    ENNReal.toReal_natCast, ENNReal.toReal_one, one_div]

/-- Integration of any measurable function `g : 𝒴 → ℝ` against `mfgfFocalDiracMixture x` equals
`(n + 1)⁻¹ * ∑ v, g (x v)`. -/
theorem integral_mfgfFocalDiracMixture {n : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (x : Fin (n + 1) → 𝒴) {g : 𝒴 → ℝ} (hg : Measurable g) :
    ∫ y, g y ∂(mfgfFocalDiracMixture x) = ((n : ℝ) + 1)⁻¹ * ∑ v : Fin (n + 1), g (x v) := by
  have h_dirac_int : ∀ y₀ : 𝒴, Integrable g (Measure.dirac y₀) := fun y₀ ↦
    ⟨hg.aestronglyMeasurable, by simp [HasFiniteIntegral, lintegral_dirac' _ hg.eNorm]⟩
  have hsum_int : ∀ s : Finset (Fin (n + 1)),
      ∫ y, g y ∂(∑ v ∈ s, Measure.dirac (x v)) = ∑ v ∈ s, g (x v) := by
    intro s
    classical
    refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
    have hint_s : Integrable g (∑ v ∈ s, Measure.dirac (x v)) := by
      refine Finset.induction_on s (by simp) fun b t hb iht ↦ ?_
      rw [Finset.sum_insert hb]
      exact (h_dirac_int (x b)).add_measure iht
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure (h_dirac_int (x a)) hint_s,
      integral_dirac' g (x a) hg.stronglyMeasurable, ih]
  rw [mfgfFocalDiracMixture_def, integral_smul_measure, hsum_int, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top,
    ENNReal.toReal_natCast, ENNReal.toReal_one]

/-- **Credal risk `\risk_\Delta(\vartheta) := \int \ell(\vartheta, y) d\Delta(y)` (Section 3).** -/
@[expose] noncomputable def mfgfMeasureRisk {Θ 𝒴 : Type*} [MeasurableSpace 𝒴]
    (ℓ : Θ → 𝒴 → ℝ) (Δ : Measure 𝒴) (ϑ : Θ) : ℝ :=
  ∫ y, ℓ ϑ y ∂Δ

/-- Definitional unfolding of `mfgfMeasureRisk`. -/
lemma mfgfMeasureRisk_def {Θ 𝒴 : Type*} [MeasurableSpace 𝒴]
    (ℓ : Θ → 𝒴 → ℝ) (Δ : Measure 𝒴) (ϑ : Θ) :
    mfgfMeasureRisk ℓ Δ ϑ = ∫ y, ℓ ϑ y ∂Δ := rfl

/-- **MFGF credal upper risk (Eq. (6), `manuscript_mfgf_risk.tex:175-177`).**
`\risk_\mu(\vartheta) := \sup_{\Delta \in \cred(\mu)} \risk_\Delta(\vartheta)`. -/
@[expose] noncomputable def mfgfCredalUpperRisk {n : ℕ} {Θ 𝒴 : Type*} [MeasurableSpace 𝒴]
    (Ψ : (Fin n → 𝒴) → 𝒴 → ℝ) (ℓ : Θ → 𝒴 → ℝ) (yObs : Fin n → 𝒴) (ϑ : Θ) : ℝ :=
  upperExpectation (mfgfCredalSet Ψ yObs) (ℓ ϑ)

/-- Definitional unfolding of `mfgfCredalUpperRisk`. -/
lemma mfgfCredalUpperRisk_def {n : ℕ} {Θ 𝒴 : Type*} [MeasurableSpace 𝒴]
    (Ψ : (Fin n → 𝒴) → 𝒴 → ℝ) (ℓ : Θ → 𝒴 → ℝ) (yObs : Fin n → 𝒴) (ϑ : Θ) :
    mfgfCredalUpperRisk Ψ ℓ yObs ϑ = upperExpectation (mfgfCredalSet Ψ yObs) (ℓ ϑ) := rfl

/-- **MFGF upper risk focal-average formula (Eq. (7), `manuscript_mfgf_risk.tex:190-192`).**
`\risk_\mu(\vartheta) = (n + 1)⁻¹ ∑_{v=1}^{n+1} \sup_{y \in A_n(v)} \ell(\vartheta, y)`. -/
@[expose] noncomputable def mfgfUpperRisk {n : ℕ} {Θ 𝒴 : Type*}
    (Ψ : (Fin n → 𝒴) → 𝒴 → ℝ) (ℓ : Θ → 𝒴 → ℝ) (yObs : Fin n → 𝒴) (ϑ : Θ) : ℝ :=
  ((n : ℝ) + 1)⁻¹ * ∑ v : Fin (n + 1), sSup (ℓ ϑ '' mfgfFocalSet Ψ yObs (v.val + 1))

/-- Definitional unfolding of `mfgfUpperRisk`. -/
lemma mfgfUpperRisk_def {n : ℕ} {Θ 𝒴 : Type*}
    (Ψ : (Fin n → 𝒴) → 𝒴 → ℝ) (ℓ : Θ → 𝒴 → ℝ) (yObs : Fin n → 𝒴) (ϑ : Θ) :
    mfgfUpperRisk Ψ ℓ yObs ϑ =
      ((n : ℝ) + 1)⁻¹ * ∑ v : Fin (n + 1), sSup (ℓ ϑ '' mfgfFocalSet Ψ yObs (v.val + 1)) := rfl

/-- **Exact equivalence between Eq. (6) and Eq. (7) (`manuscript_mfgf_risk.tex:175-192`).**
For any jointly measurable nonconformity measure `Ψ` whose `n + 1` focal sets are all nonempty,
and any nonnegative measurable bounded loss `ℓ ϑ : 𝒴 → ℝ`, the credal supremum
`\sup_{\Delta \in \cred(\mu)} \int \ell(\vartheta, y) d\Delta(y)` equals the focal-set supremum
average `(n + 1)⁻¹ ∑_{v=1}^{n+1} \sup_{y ∈ A_n(v)} \ell(\vartheta, y)`. -/
theorem mfgfCredalUpperRisk_eq_mfgfUpperRisk {n : ℕ} {Θ 𝒴 : Type*} [MeasurableSpace 𝒴]
    {Ψ : (Fin n → 𝒴) → 𝒴 → ℝ} (hΨ : Measurable (Function.uncurry Ψ)) (yObs : Fin n → 𝒴)
    (hne : ∀ k ∈ Finset.Icc 1 (n + 1), (mfgfFocalSet Ψ yObs k).Nonempty)
    {ℓ : Θ → 𝒴 → ℝ} (ϑ : Θ) (hℓ_meas : Measurable (ℓ ϑ))
    (hℓ_nonneg : ∀ y, 0 ≤ ℓ ϑ y) (hℓ_bdd : BddAbove (Set.range (ℓ ϑ))) :
    mfgfCredalUpperRisk Ψ ℓ yObs ϑ = mfgfUpperRisk Ψ ℓ yObs ϑ := by
  classical
  have hne_v : ∀ v : Fin (n + 1), (mfgfFocalSet Ψ yObs (v.val + 1)).Nonempty := fun v ↦
    hne (v.val + 1) (Finset.mem_Icc.mpr ⟨by omega, v.isLt⟩)
  have hcred_ne : (mfgfCredalSet Ψ yObs).Nonempty := by
    let x : Fin (n + 1) → 𝒴 := fun v ↦ (hne_v v).some
    exact ⟨mfgfFocalDiracMixture x,
      mfgfFocalDiracMixture_mem_mfgfCredalSet hΨ yObs hne fun v ↦ (hne_v v).some_mem⟩
  obtain ⟨B, hB⟩ := hℓ_bdd
  have hbdd_v : ∀ v : Fin (n + 1), BddAbove (ℓ ϑ '' mfgfFocalSet Ψ yObs (v.val + 1)) := fun v ↦
    ⟨B, by rintro _ ⟨y, _, rfl⟩; exact hB ⟨y, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · rw [mfgfCredalUpperRisk_def, upperExpectation_apply]
    refine csSup_le (hcred_ne.image _) ?_
    rintro _ ⟨Δ, hΔ, rfl⟩
    have : IsProbabilityMeasure Δ := hΔ.1
    have hfoc : ∀ k ∈ Finset.Icc 1 (n + 1), Δ.real (mfgfFocalSet Ψ yObs k) = 1 / ((n : ℝ) + 1) :=
      (mem_mfgfCredalSet_iff_focal hΨ yObs hne).mp hΔ
    have hint : Integrable (ℓ ϑ) Δ :=
      Integrable.of_bound hℓ_meas.aestronglyMeasurable B
        (ae_of_all Δ fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hℓ_nonneg y)]
          exact hB ⟨y, rfl⟩)
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 (n + 1)) : Set ℕ) (mfgfFocalSet Ψ yObs) :=
      fun v₁ _ v₂ _ hne' ↦ pairwiseDisjoint_mfgfFocalSet Ψ yObs trivial trivial hne'
    have hsplit :
        ∫ y, ℓ ϑ y ∂Δ =
          ∑ k ∈ Finset.Icc 1 (n + 1), ∫ y in mfgfFocalSet Ψ yObs k, ℓ ϑ y ∂Δ := by
      have hunion_int :
          ∫ y in ⋃ k ∈ Finset.Icc 1 (n + 1), mfgfFocalSet Ψ yObs k, ℓ ϑ y ∂Δ =
            ∑ k ∈ Finset.Icc 1 (n + 1), ∫ y in mfgfFocalSet Ψ yObs k, ℓ ϑ y ∂Δ :=
        integral_biUnion_finset (Finset.Icc 1 (n + 1))
          (fun k _ ↦ measurableSet_mfgfFocalSet hΨ yObs k) hdisj
          (fun _ _ ↦ hint.integrableOn)
      rw [← hunion_int, biUnion_mfgfFocalSet_Icc, setIntegral_univ]
    have hterm_le : ∀ k ∈ Finset.Icc 1 (n + 1),
        ∫ y in mfgfFocalSet Ψ yObs k, ℓ ϑ y ∂Δ ≤
          (1 / ((n : ℝ) + 1)) * sSup (ℓ ϑ '' mfgfFocalSet Ψ yObs k) := fun k hk ↦ by
      have hk' := Finset.mem_Icc.mp hk
      let v : Fin (n + 1) := ⟨k - 1, by omega⟩
      have hv_eq : v.val + 1 = k := by dsimp [v]; omega
      have hbdd_k : BddAbove (ℓ ϑ '' mfgfFocalSet Ψ yObs k) := hv_eq ▸ hbdd_v v
      have hle_const : ∀ y ∈ mfgfFocalSet Ψ yObs k,
          ℓ ϑ y ≤ sSup (ℓ ϑ '' mfgfFocalSet Ψ yObs k) := fun y hy ↦
        le_csSup hbdd_k ⟨y, hy, rfl⟩
      have hint_const : IntegrableOn (fun _ ↦ sSup (ℓ ϑ '' mfgfFocalSet Ψ yObs k))
          (mfgfFocalSet Ψ yObs k) Δ := integrableOn_const
      calc ∫ y in mfgfFocalSet Ψ yObs k, ℓ ϑ y ∂Δ
          ≤ ∫ _ in mfgfFocalSet Ψ yObs k, sSup (ℓ ϑ '' mfgfFocalSet Ψ yObs k) ∂Δ :=
            setIntegral_mono_on hint.integrableOn hint_const (measurableSet_mfgfFocalSet hΨ yObs k)
              hle_const
        _ = Δ.real (mfgfFocalSet Ψ yObs k) * sSup (ℓ ϑ '' mfgfFocalSet Ψ yObs k) := by
            simp [smul_eq_mul]
        _ = (1 / ((n : ℝ) + 1)) * sSup (ℓ ϑ '' mfgfFocalSet Ψ yObs k) := by rw [hfoc k hk]
    calc ∫ y, ℓ ϑ y ∂Δ
        = ∑ k ∈ Finset.Icc 1 (n + 1), ∫ y in mfgfFocalSet Ψ yObs k, ℓ ϑ y ∂Δ := hsplit
      _ ≤ ∑ k ∈ Finset.Icc 1 (n + 1),
            (1 / ((n : ℝ) + 1)) * sSup (ℓ ϑ '' mfgfFocalSet Ψ yObs k) :=
          Finset.sum_le_sum hterm_le
      _ = mfgfUpperRisk Ψ ℓ yObs ϑ := by
          rw [mfgfUpperRisk_def, ← Finset.mul_sum, one_div]
          congr 1
          refine (Finset.sum_bij (fun (v : Fin (n + 1)) _ ↦ v.val + 1) ?_ ?_ ?_ ?_).symm
          · intro v _; exact Finset.mem_Icc.mpr ⟨by omega, v.isLt⟩
          · intro v₁ _ v₂ _ h; ext; omega
          · intro k hk
            have hk' := Finset.mem_Icc.mp hk
            exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
          · intro _ _; rfl
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := by positivity
    have hx_ex : ∀ v : Fin (n + 1), ∃ y ∈ mfgfFocalSet Ψ yObs (v.val + 1),
        sSup (ℓ ϑ '' mfgfFocalSet Ψ yObs (v.val + 1)) - δ < ℓ ϑ y := fun v ↦ by
      obtain ⟨_, ⟨y, hy, rfl⟩, hgt⟩ :=
        exists_lt_of_lt_csSup ((hne_v v).image (ℓ ϑ)) (sub_lt_self _ hδ)
      exact ⟨y, hy, hgt⟩
    let x : Fin (n + 1) → 𝒴 := fun v ↦ (hx_ex v).choose
    have hx_mem : ∀ v, x v ∈ mfgfFocalSet Ψ yObs (v.val + 1) := fun v ↦ (hx_ex v).choose_spec.1
    have hx_gt : ∀ v, sSup (ℓ ϑ '' mfgfFocalSet Ψ yObs (v.val + 1)) - δ < ℓ ϑ (x v) :=
      fun v ↦ (hx_ex v).choose_spec.2
    let Δ := mfgfFocalDiracMixture x
    have hΔ_mem : Δ ∈ mfgfCredalSet Ψ yObs :=
      mfgfFocalDiracMixture_mem_mfgfCredalSet hΨ yObs hne hx_mem
    have hΔ_bdd : BddAbove ((fun P : Measure 𝒴 ↦ ∫ y, ℓ ϑ y ∂P) '' mfgfCredalSet Ψ yObs) := by
      refine ⟨B, ?_⟩
      rintro _ ⟨P, hP, rfl⟩
      have : IsProbabilityMeasure P := hP.1
      have hP_int : Integrable (ℓ ϑ) P :=
        Integrable.of_bound hℓ_meas.aestronglyMeasurable B
          (ae_of_all P fun y ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hℓ_nonneg y)]
            exact hB ⟨y, rfl⟩)
      calc ∫ y, ℓ ϑ y ∂P ≤ ∫ _ : 𝒴, B ∂P :=
            integral_mono hP_int (integrable_const B) (fun y ↦ hB ⟨y, rfl⟩)
        _ = B := by simp
    have hle_sup : ∫ y, ℓ ϑ y ∂Δ ≤ mfgfCredalUpperRisk Ψ ℓ yObs ϑ := by
      rw [mfgfCredalUpperRisk_def, upperExpectation_apply]
      exact le_csSup hΔ_bdd ⟨Δ, hΔ_mem, rfl⟩
    have hΔ_eval : ∫ y, ℓ ϑ y ∂Δ = ((n : ℝ) + 1)⁻¹ * ∑ v : Fin (n + 1), ℓ ϑ (x v) :=
      integral_mfgfFocalDiracMixture x hℓ_meas
    have hsum_gt :
        (∑ v : Fin (n + 1), sSup (ℓ ϑ '' mfgfFocalSet Ψ yObs (v.val + 1))) - ((n : ℝ) + 1) * δ <
          ∑ v : Fin (n + 1), ℓ ϑ (x v) := by
      have hs :
          ∑ v : Fin (n + 1), (sSup (ℓ ϑ '' mfgfFocalSet Ψ yObs (v.val + 1)) - δ) <
            ∑ v : Fin (n + 1), ℓ ϑ (x v) :=
        Finset.sum_lt_sum (fun v _ ↦ (hx_gt v).le) ⟨0, Finset.mem_univ 0, hx_gt 0⟩
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hs
      push_cast at hs
      exact hs
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hmul_gt : mfgfUpperRisk Ψ ℓ yObs ϑ - δ < ∫ y, ℓ ϑ y ∂Δ := by
      rw [mfgfUpperRisk_def, hΔ_eval]
      calc ((n : ℝ) + 1)⁻¹ *
            ∑ v : Fin (n + 1), sSup (ℓ ϑ '' mfgfFocalSet Ψ yObs (v.val + 1)) - δ
          = ((n : ℝ) + 1)⁻¹ *
              ((∑ v : Fin (n + 1), sSup (ℓ ϑ '' mfgfFocalSet Ψ yObs (v.val + 1))) -
                ((n : ℝ) + 1) * δ) := by
            rw [mul_sub, inv_mul_cancel_left₀ hn_pos.ne']
        _ < ((n : ℝ) + 1)⁻¹ * ∑ v : Fin (n + 1), ℓ ϑ (x v) :=
            mul_lt_mul_of_pos_left hsum_gt (inv_pos.mpr hn_pos)
    linarith [show δ < ε by dsimp [δ]; linarith]

end CredalSetAndUpperRisk

end Papers.arxiv_2405_10458
