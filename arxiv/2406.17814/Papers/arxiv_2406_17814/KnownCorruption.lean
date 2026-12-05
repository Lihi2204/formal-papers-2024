/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shai Ben-David, Alex Bie, Gautam Kamath,
   Tosca Lechner, "Distribution Learnability and Robustness", arXiv:2406.17814 (v1),
   https://arxiv.org/abs/2406.17814. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17814.Defs
public import Papers.arxiv_2406_17814.LowerBound

import PaperLib.Statistics.Robust.FiniteHypothesisSelection
import PaperLib.Statistics.Robust.YatracosSelection
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Papers.arxiv_2406_17814.SamplingKernels
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Learnability with Known Contamination Levels

This module formalizes Section 5 (`sec:knowncorruption`) and Appendix `sec:proof-subtractive-sequel`
of Shai Ben-David, Alex Bie, Gautam Kamath, and Tosca Lechner, *Distribution Learnability and
Robustness* (`arXiv:2406.17814v1`):

1. **Multi-slice sample splitting (`multiSliceSelectKernel`, `learnsDist_multiSliceSelectKernel`)**:
   splits an i.i.d. sample across heterogeneous slice sizes `nVec : Fin m₀ → ℕ` and a selection
   sample of size `n₀`, preserving `LearnsDist` from any successful slice `i₀` via `kernelFinPi`
   and `twoStageSelectKernel`.
2. **JOR22 known-to-unknown corruption adaptation (`thm_jor22_robust`, `thm_jor22_additive`,
   `thm_jor22_subtractive`)**: if `C` is learnable with known corruption level `η` at factor
   `α ≥ 1` for every `η ∈ (0, 1)`, then `C` is `3 * α`-robustly (respectively additively /
   subtractively `3 * α`-robustly) learnable.
3. **Realizable learnability does not imply known-corruption subtractive learnability
   (`knownCorrG`, `claim_known_corruption_Q_g`, `thm_known_corruption_subtractive`)**: for every
   `α > 0`, `Q_g (knownCorrG α)` is realizably learnable yet not `(η, α)`-subtractively robustly
   learnable for any `0 < η ≤ 1 / (16 * α)`.
4. **Known-corruption subtractive robustness implies known-corruption general robustness
   (`cor_general`)**: for nonempty `C` on a countably generated space, `(η, α)`-subtractive
   robustness implies `(η, 2 * α + 4)`-robustness.

All declarations are encapsulated inside `namespace Papers.«arxiv-2406.17814»`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_17814

open MeasureTheory ProbabilityTheory MeasurableSpace
open scoped BigOperators ENNReal NNReal

/-! ### 1. Prefix restriction, product TV subadditivity, and multi-slice sample splitting -/

section SliceAndTVHelpers

private def prefixKernel {X : Type*} [MeasurableSpace X]
    (N n : ℕ) (K : Kernel (Fin N → X) (ProbabilityMeasure X))
    (fallback : Kernel (Fin n → X) (ProbabilityMeasure X)) :
    Kernel (Fin n → X) (ProbabilityMeasure X) :=
  if h : N ≤ n then
    K.comap (fun (S : Fin n → X) (j : Fin N) ↦ S (Fin.castLE h j))
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castLE h j))
  else
    fallback

private lemma isMarkovKernel_prefixKernel {X : Type*} [MeasurableSpace X]
    (N n : ℕ) (K : Kernel (Fin N → X) (ProbabilityMeasure X)) [IsMarkovKernel K]
    (fallback : Kernel (Fin n → X) (ProbabilityMeasure X)) [IsMarkovKernel fallback] :
    IsMarkovKernel (prefixKernel N n K fallback) := by
  by_cases h : N ≤ n
  · simp only [prefixKernel, h, ↓reduceDIte]
    infer_instance
  · simp only [prefixKernel, h, ↓reduceDIte]
    infer_instance

private lemma learnsDist_prefixKernel {X : Type*} [MeasurableSpace X]
    {N n : ℕ} (h : N ≤ n) (K : Kernel (Fin N → X) (ProbabilityMeasure X))
    (fallback : Kernel (Fin n → X) (ProbabilityMeasure X))
    (p target : ProbabilityMeasure X) (r δ : ℝ)
    (hlearn : LearnsDist K p target r δ) :
    LearnsDist (prefixKernel N n K fallback) p target r δ := by
  let proj : (Fin n → X) → (Fin N → X) := fun S j ↦ S (Fin.castLE h j)
  have hproj : Measurable proj :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castLE h j)
  let e : Fin N ↪ Fin n := ⟨Fin.castLE h, fun a b hab ↦ Fin.ext (by
    simpa using Fin.ext_iff.mp hab)⟩
  have hmp : MeasurePreserving proj
      (Measure.pi fun _ : Fin n ↦ (p : Measure X))
      (Measure.pi fun _ : Fin N ↦ (p : Measure X)) :=
    measurePreserving_precomp_embedding e (fun _ : Fin n ↦ (p : Measure X))
  have hbind : (Measure.pi fun _ : Fin n ↦ (p : Measure X)).bind
        (prefixKernel N n K fallback ·) =
      (Measure.pi fun _ : Fin N ↦ (p : Measure X)).bind (K ·) := by
    simp only [prefixKernel, h, ↓reduceDIte]
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _),
      Measure.bind_apply hs K.aemeasurable,
      ← hmp.map_eq, lintegral_map (Kernel.measurable_coe K hs) hproj]
    rfl
  rw [learnsDist_iff, hbind]
  exact (learnsDist_iff K p target r δ).mp hlearn

private lemma etvDist_le_two_mul_probTvDist {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    etvDist μ ν ≤ 2 * ENNReal.ofReal (probTvDist μ ν) := by
  rw [← ofReal_tvDist, probTvDist_def, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num)]
  ring_nf
  exact le_rfl

private lemma probTvDist_le_of_etvDist_le {α : Type*} [MeasurableSpace α]
    (μ₁ ν₁ : Measure α) (r : ℝ) (hr : 0 ≤ r)
    (hetv : etvDist μ₁ ν₁ ≤ 2 * ENNReal.ofReal r) :
    probTvDist μ₁ ν₁ ≤ r := by
  have htv : tvDist μ₁ ν₁ ≤ 2 * r := by
    have hr' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv
    simpa [tvDist, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hr] using hr'
  rw [probTvDist_def]
  linarith

private lemma probTvDist_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    probTvDist (μ.map f) (ν.map f) ≤ probTvDist μ ν := by
  have _ : IsProbabilityMeasure (μ.map f) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure (ν.map f) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmem := (etvDist_le_two_mul_iff (by simp)).mp (etvDist_le_two_mul_probTvDist μ ν)
  refine probTvDist_le_of_etvDist_le (μ.map f) (ν.map f) (probTvDist μ ν)
    (probTvDist_nonneg μ ν) ((etvDist_le_two_mul_iff (by simp)).mpr fun A hA ↦ ?_)
  rw [Measure.map_apply hf hA, Measure.map_apply hf hA]
  exact hmem (f ⁻¹' A) (hA.preimage hf)

private lemma probTvDist_prod_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) (ρ : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    probTvDist (μ.prod ρ) (ν.prod ρ) ≤ probTvDist μ ν := by
  have hmem := (etvDist_le_two_mul_iff (by simp)).mp (etvDist_le_two_mul_probTvDist μ ν)
  refine probTvDist_le_of_etvDist_le (μ.prod ρ) (ν.prod ρ) (probTvDist μ ν)
    (probTvDist_nonneg μ ν) ((etvDist_le_two_mul_iff (by simp)).mpr fun A hA ↦ ?_)
  rw [Measure.prod_apply_symm hA, Measure.prod_apply_symm hA]
  calc ∫⁻ y, μ ((fun x : α ↦ (x, y)) ⁻¹' A) ∂ρ
      ≤ ∫⁻ y, (ν ((fun x : α ↦ (x, y)) ⁻¹' A) + ENNReal.ofReal (probTvDist μ ν)) ∂ρ :=
        lintegral_mono fun y ↦ hmem _ ((measurable_id.prodMk measurable_const) hA)
    _ = (∫⁻ y, ν ((fun x : α ↦ (x, y)) ⁻¹' A) ∂ρ) + ENNReal.ofReal (probTvDist μ ν) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

private lemma probTvDist_prod_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure α) (μ ν : Measure β)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    probTvDist (ρ.prod μ) (ρ.prod ν) ≤ probTvDist μ ν := by
  have hmem := (etvDist_le_two_mul_iff (by simp)).mp (etvDist_le_two_mul_probTvDist μ ν)
  refine probTvDist_le_of_etvDist_le (ρ.prod μ) (ρ.prod ν) (probTvDist μ ν)
    (probTvDist_nonneg μ ν) ((etvDist_le_two_mul_iff (by simp)).mpr fun A hA ↦ ?_)
  rw [Measure.prod_apply hA, Measure.prod_apply hA]
  calc ∫⁻ x, μ (Prod.mk x ⁻¹' A) ∂ρ
      ≤ ∫⁻ x, (ν (Prod.mk x ⁻¹' A) + ENNReal.ofReal (probTvDist μ ν)) ∂ρ :=
        lintegral_mono fun x ↦ hmem _ ((measurable_const.prodMk measurable_id) hA)
    _ = (∫⁻ x, ν (Prod.mk x ⁻¹' A) ∂ρ) + ENNReal.ofReal (probTvDist μ ν) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

private lemma probTvDist_prod_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ ν₁ : Measure α) (μ₂ ν₂ : Measure β)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    probTvDist (μ₁.prod μ₂) (ν₁.prod ν₂) ≤ probTvDist μ₁ ν₁ + probTvDist μ₂ ν₂ := by
  calc probTvDist (μ₁.prod μ₂) (ν₁.prod ν₂)
      ≤ probTvDist (μ₁.prod μ₂) (ν₁.prod μ₂) + probTvDist (ν₁.prod μ₂) (ν₁.prod ν₂) :=
        probTvDist_triangle _ _ _
    _ ≤ probTvDist μ₁ ν₁ + probTvDist μ₂ ν₂ :=
        add_le_add (probTvDist_prod_right μ₁ ν₁ μ₂) (probTvDist_prod_left ν₁ μ₂ ν₂)

/-- Subadditivity of normalized total variation distance on finite i.i.d. product measures. -/
lemma probTvDist_pi_le_sum {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∀ k : ℕ, probTvDist (Measure.pi fun _ : Fin k ↦ μ) (Measure.pi fun _ : Fin k ↦ ν) ≤
      (k : ℝ) * probTvDist μ ν
  | 0 => by
      have h : (Measure.pi fun _ : Fin 0 ↦ μ) = Measure.pi fun _ : Fin 0 ↦ ν := by
        rw [Measure.pi_of_empty, Measure.pi_of_empty]
      simp [h]
  | k + 1 => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ X) 0
      have hmp₁ := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ) 0
      have hmp₂ := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ν) 0
      have hmap₁ : (Measure.pi fun _ : Fin (k + 1) ↦ μ) =
          (μ.prod (Measure.pi fun _ : Fin k ↦ μ)).map e.symm := hmp₁.symm.map_eq.symm
      have hmap₂ : (Measure.pi fun _ : Fin (k + 1) ↦ ν) =
          (ν.prod (Measure.pi fun _ : Fin k ↦ ν)).map e.symm := hmp₂.symm.map_eq.symm
      calc probTvDist (Measure.pi fun _ : Fin (k + 1) ↦ μ)
            (Measure.pi fun _ : Fin (k + 1) ↦ ν)
          = probTvDist ((μ.prod (Measure.pi fun _ : Fin k ↦ μ)).map e.symm)
              ((ν.prod (Measure.pi fun _ : Fin k ↦ ν)).map e.symm) := by
              rw [hmap₁, hmap₂]
        _ ≤ probTvDist (μ.prod (Measure.pi fun _ : Fin k ↦ μ))
              (ν.prod (Measure.pi fun _ : Fin k ↦ ν)) :=
              probTvDist_map_le e.symm.measurable _ _
        _ ≤ probTvDist μ ν +
              probTvDist (Measure.pi fun _ : Fin k ↦ μ) (Measure.pi fun _ : Fin k ↦ ν) :=
              probTvDist_prod_le _ _ _ _
        _ ≤ probTvDist μ ν + (k : ℝ) * probTvDist μ ν :=
              add_le_add le_rfl (probTvDist_pi_le_sum μ ν k)
        _ = ((k + 1 : ℕ) : ℝ) * probTvDist μ ν := by push_cast; ring

/-- Multi-slice split-and-select Markov kernel: splits `n₀ + ∑ i, nVec i` i.i.d. samples into
`m₀` disjoint subsamples of sizes `nVec i` for `A_vec i` and a held-out sample of size `n₀` for
selector `sel`. -/
def multiSliceSelectKernel {X : Type*} [MeasurableSpace X] (m₀ n₀ : ℕ) (nVec : Fin m₀ → ℕ)
    (A_vec : (i : Fin m₀) → Kernel (Fin (nVec i) → X) (ProbabilityMeasure X))
    (sel : (Fin m₀ → ProbabilityMeasure X) → (Fin n₀ → X) → ProbabilityMeasure X)
    (hsel : Measurable (fun q : (Fin m₀ → ProbabilityMeasure X) × (Fin n₀ → X) ↦ sel q.1 q.2)) :
    Kernel (Fin (n₀ + ∑ i, nVec i) → X) (ProbabilityMeasure X) :=
  let stage1 : Kernel (Fin (∑ i, nVec i) → X) (Fin m₀ → ProbabilityMeasure X) :=
    kernelFinPi fun i ↦
      (A_vec i).comap
        (fun (S : Fin (∑ j, nVec j) → X) (j : Fin (nVec i)) ↦ S (finSigmaFinEquiv ⟨i, j⟩))
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (finSigmaFinEquiv ⟨i, j⟩))
  (twoStageSelectKernel stage1 sel hsel).comap
    (MeasurableEquiv.piCongrLeft (fun _ ↦ X) (finCongr (add_comm n₀ (∑ i, nVec i))))
    (MeasurableEquiv.measurable _)

private lemma multiSliceSelectKernel_def {X : Type*} [MeasurableSpace X] (m₀ n₀ : ℕ)
    (nVec : Fin m₀ → ℕ)
    (A_vec : (i : Fin m₀) → Kernel (Fin (nVec i) → X) (ProbabilityMeasure X))
    (sel : (Fin m₀ → ProbabilityMeasure X) → (Fin n₀ → X) → ProbabilityMeasure X)
    (hsel : Measurable (fun q : (Fin m₀ → ProbabilityMeasure X) × (Fin n₀ → X) ↦ sel q.1 q.2)) :
    multiSliceSelectKernel m₀ n₀ nVec A_vec sel hsel =
      (twoStageSelectKernel
        (kernelFinPi fun i ↦
          (A_vec i).comap
            (fun (S : Fin (∑ j, nVec j) → X) (j : Fin (nVec i)) ↦ S (finSigmaFinEquiv ⟨i, j⟩))
            (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (finSigmaFinEquiv ⟨i, j⟩)))
        sel hsel).comap
        (MeasurableEquiv.piCongrLeft (fun _ ↦ X) (finCongr (add_comm n₀ (∑ i, nVec i))))
        (MeasurableEquiv.measurable _) := by
  unfold multiSliceSelectKernel
  rfl

/-- `multiSliceSelectKernel` is a Markov kernel whenever each slice kernel `A_vec i` is Markov. -/
instance isMarkovKernel_multiSliceSelectKernel {X : Type*} [MeasurableSpace X]
    (m₀ n₀ : ℕ) (nVec : Fin m₀ → ℕ)
    (A_vec : (i : Fin m₀) → Kernel (Fin (nVec i) → X) (ProbabilityMeasure X))
    [∀ i, IsMarkovKernel (A_vec i)]
    (sel : (Fin m₀ → ProbabilityMeasure X) → (Fin n₀ → X) → ProbabilityMeasure X)
    (hsel : Measurable (fun q : (Fin m₀ → ProbabilityMeasure X) × (Fin n₀ → X) ↦ sel q.1 q.2)) :
    IsMarkovKernel (multiSliceSelectKernel m₀ n₀ nVec A_vec sel hsel) := by
  rw [multiSliceSelectKernel_def]
  infer_instance

/-- End-to-end `LearnsDist` transfer for `multiSliceSelectKernel`: if slice `i₀` achieves
`(r, δ₁)`-learning for `target` under `p` and `sel` is `(κ, ε_sel, δ₂)`-robust relative to
`H i₀`, then the combined kernel achieves `(κ * r + ε_sel, δ₁ + δ₂)`-learning. -/
lemma learnsDist_multiSliceSelectKernel {X : Type*} [MeasurableSpace X] [CountablyGenerated X]
    {m₀ n₀ : ℕ} (nVec : Fin m₀ → ℕ)
    (A_vec : (i : Fin m₀) → Kernel (Fin (nVec i) → X) (ProbabilityMeasure X))
    [∀ i, IsMarkovKernel (A_vec i)]
    (sel : (Fin m₀ → ProbabilityMeasure X) → (Fin n₀ → X) → ProbabilityMeasure X)
    (hsel : Measurable (fun q : (Fin m₀ → ProbabilityMeasure X) × (Fin n₀ → X) ↦ sel q.1 q.2))
    (p target : ProbabilityMeasure X) (i₀ : Fin m₀) {r κ ε_sel δ₁ δ₂ : ℝ}
    (hκ : 0 ≤ κ) (hδ1 : 0 ≤ δ₁) (hδ2 : 0 ≤ δ₂)
    (hA : LearnsDist (A_vec i₀) p target r δ₁)
    (hsel_conf : ∀ H : Fin m₀ → ProbabilityMeasure X,
      probTvDist (H i₀ : Measure X) (target : Measure X) ≤ r →
      1 - δ₂ ≤ (Measure.pi fun _ : Fin n₀ ↦ (p : Measure X)).real
        {S₀ : Fin n₀ → X |
          probTvDist (sel H S₀ : Measure X) (target : Measure X) ≤
            κ * probTvDist (H i₀ : Measure X) (target : Measure X) + ε_sel}) :
    LearnsDist (multiSliceSelectKernel m₀ n₀ nVec A_vec sel hsel)
      p target (κ * r + ε_sel) (δ₁ + δ₂) := by
  let stage1 : Kernel (Fin (∑ i, nVec i) → X) (Fin m₀ → ProbabilityMeasure X) :=
    kernelFinPi fun i ↦
      (A_vec i).comap
        (fun (S : Fin (∑ j, nVec j) → X) (j : Fin (nVec i)) ↦ S (finSigmaFinEquiv ⟨i, j⟩))
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (finSigmaFinEquiv ⟨i, j⟩))
  let e_comm : (Fin (n₀ + ∑ i, nVec i) → X) ≃ᵐ (Fin ((∑ i, nVec i) + n₀) → X) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ X) (finCongr (add_comm n₀ (∑ i, nVec i)))
  let μ_tot : Measure (Fin (n₀ + ∑ i, nVec i) → X) :=
    Measure.pi fun _ : Fin (n₀ + ∑ i, nVec i) ↦ (p : Measure X)
  let μ_sw : Measure (Fin ((∑ i, nVec i) + n₀) → X) :=
    Measure.pi fun _ : Fin ((∑ i, nVec i) + n₀) ↦ (p : Measure X)
  have hmp_comm : MeasurePreserving e_comm μ_tot μ_sw :=
    measurePreserving_piCongrLeft (fun _ : Fin ((∑ i, nVec i) + n₀) ↦ (p : Measure X))
      (finCongr (add_comm n₀ (∑ i, nVec i)))
  have hbind_eq :
      μ_tot.bind (multiSliceSelectKernel m₀ n₀ nVec A_vec sel hsel ·) =
        μ_sw.bind (twoStageSelectKernel stage1 sel hsel ·) := by
    rw [multiSliceSelectKernel_def]
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _),
      Measure.bind_apply hs (twoStageSelectKernel stage1 sel hsel).aemeasurable,
      ← hmp_comm.map_eq, lintegral_map (Kernel.measurable_coe _ hs) e_comm.measurable]
    rfl
  rw [learnsDist_iff, hbind_eq, ← learnsDist_iff]
  let E : Set (ProbabilityMeasure X) :=
    {q : ProbabilityMeasure X | probTvDist (q : Measure X) (target : Measure X) ≤ r}
  have hE : MeasurableSet E := measurableSet_ball_probTvDist target r
  let G₁ : Set (Fin m₀ → ProbabilityMeasure X) := Function.eval i₀ ⁻¹' E
  have hG₁ : MeasurableSet G₁ := (measurable_pi_apply i₀) hE
  let μ₁ : Measure (Fin (∑ i, nVec i) → X) :=
    Measure.pi fun _ : Fin (∑ i, nVec i) ↦ (p : Measure X)
  let μ_slice : Measure (Fin (nVec i₀) → X) :=
    Measure.pi fun _ : Fin (nVec i₀) ↦ (p : Measure X)
  let emb : Fin (nVec i₀) ↪ Fin (∑ j, nVec j) :=
    ⟨fun j ↦ finSigmaFinEquiv ⟨i₀, j⟩, fun a b hab ↦ by
      have hinj := finSigmaFinEquiv.injective hab
      exact eq_of_heq (Sigma.ext_iff.mp hinj).2⟩
  have hmp_slice : MeasurePreserving
      (fun (S : Fin (∑ j, nVec j) → X) (j : Fin (nVec i₀)) ↦ S (emb j)) μ₁ μ_slice :=
    measurePreserving_precomp_embedding emb (fun _ : Fin (∑ j, nVec j) ↦ (p : Measure X))
  have hm_proj : Measurable
      (fun (S : Fin (∑ j, nVec j) → X) (j : Fin (nVec i₀)) ↦ S (emb j)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (emb j)
  have hmarg_bind : (stage1 ∘ₘ μ₁).map (Function.eval i₀) = A_vec i₀ ∘ₘ μ_slice := by
    ext s hs
    rw [Measure.map_apply (measurable_pi_apply i₀) hs,
      Measure.bind_apply ((measurable_pi_apply i₀) hs) stage1.aemeasurable,
      Measure.bind_apply hs (A_vec i₀).aemeasurable,
      ← hmp_slice.map_eq, lintegral_map (Kernel.measurable_coe (A_vec i₀) hs) hm_proj]
    refine lintegral_congr fun S ↦ ?_
    have hmap_eval : stage1 S (Function.eval i₀ ⁻¹' s) =
        ((stage1 S).map (Function.eval i₀)) s :=
      (Measure.map_apply (measurable_pi_apply i₀) hs).symm
    rw [hmap_eval]
    simp only [stage1, kernelFinPi_map_eval, Kernel.comap_apply]
    rfl
  have h1 : 1 - δ₁ ≤ (stage1 ∘ₘ μ₁).real G₁ := by
    have hmap_real : (stage1 ∘ₘ μ₁).real G₁ =
        ((stage1 ∘ₘ μ₁).map (Function.eval i₀)).real E :=
      (map_measureReal_apply (measurable_pi_apply i₀) hE).symm
    rw [hmap_real, hmarg_bind]
    exact (learnsDist_iff (A_vec i₀) p target r δ₁).mp hA
  have h2 : ∀ H ∈ G₁, 1 - δ₂ ≤ (Measure.pi fun _ : Fin n₀ ↦ (p : Measure X)).real
      {S₀ : Fin n₀ → X |
        probTvDist (sel H S₀ : Measure X) (target : Measure X) ≤ κ * r + ε_sel} := by
    intro H hH
    have hi₀ : probTvDist (H i₀ : Measure X) (target : Measure X) ≤ r := hH
    refine (hsel_conf H hi₀).trans (measureReal_mono fun S₀ hS₀ ↦ ?_)
    have hmul : κ * probTvDist (H i₀ : Measure X) (target : Measure X) ≤ κ * r :=
      mul_le_mul_of_nonneg_left hi₀ hκ
    exact hS₀.trans (add_le_add hmul le_rfl)
  exact learnsDist_twoStageSelectKernel stage1 sel hsel p target hδ1 hδ2 G₁ hG₁ h1 h2

end SliceAndTVHelpers

/-! ### 2. JOR22 known-to-unknown corruption adaptation -/

section JOR22Adaptation

private lemma mixProb_reweight {X : Type*} [MeasurableSpace X] {η₁ η₀ : ℝ}
    (hη1_nonneg : 0 ≤ η₁) (hη1_le : η₁ ≤ η₀) (hη0_pos : 0 < η₀) (hη0_le : η₀ ≤ 1)
    (q p : ProbabilityMeasure X) :
    mixProb η₀ hη0_pos.le hη0_le
      (mixProb (η₁ / η₀) (div_nonneg hη1_nonneg hη0_pos.le)
        ((div_le_one hη0_pos).mpr hη1_le) q p) p =
      mixProb η₁ hη1_nonneg (hη1_le.trans hη0_le) q p := by
  apply ProbabilityMeasure.toMeasure_injective
  have hc1 : η₀ * (η₁ / η₀) = η₁ := by field_simp [hη0_pos.ne']
  have hc2 : η₀ * (1 - η₁ / η₀) + (1 - η₀) = 1 - η₁ := by
    field_simp [hη0_pos.ne']
    ring
  have h1_w : 0 ≤ 1 - η₁ / η₀ := sub_nonneg.mpr ((div_le_one hη0_pos).mpr hη1_le)
  rw [toMeasure_mixProb, toMeasure_mixProb, toMeasure_mixProb, smul_add, smul_smul, smul_smul,
    ← ENNReal.ofReal_mul hη0_pos.le, ← ENNReal.ofReal_mul hη0_pos.le, hc1, add_assoc, ← add_smul,
    ← ENNReal.ofReal_add (mul_nonneg hη0_pos.le h1_w) (sub_nonneg.mpr hη0_le), hc2]

private def jor22M (α ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (4 * α / ε))

private def jor22Grid (α ε : ℝ) (i : Fin (jor22M α ε)) : ℝ :=
  min (1 / 2 : ℝ) (((i.1 + 1 : ℕ) : ℝ) * ε / (8 * α))

private lemma jor22Grid_bounds {α ε : ℝ} (hα : 1 ≤ α) (hε : 0 < ε) (i : Fin (jor22M α ε)) :
    0 < jor22Grid α ε i ∧ jor22Grid α ε i < 1 := by
  have h1 : 0 < ((i.1 + 1 : ℕ) : ℝ) * ε / (8 * α) := by positivity
  exact ⟨lt_min (by norm_num) h1, (min_le_left _ _).trans_lt (by norm_num)⟩

private lemma jor22_grid_choice {α ε η : ℝ} (hα : 1 ≤ α) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη0 : 0 ≤ η) (hη_lt : η < 1 / 3) :
    ∃ i₀ : Fin (jor22M α ε), η ≤ jor22Grid α ε i₀ ∧ jor22Grid α ε i₀ ≤ η + ε / (8 * α) := by
  let step : ℝ := ε / (8 * α)
  have hstep_pos : 0 < step := div_pos hε0 (by positivity)
  have hstep_lt : step < 1 / 8 := by
    have h8α : (8 : ℝ) ≤ 8 * α := by linarith
    have h1 : ε / (8 * α) ≤ ε / 8 := div_le_div_of_nonneg_left hε0.le (by positivity) h8α
    linarith
  by_cases hη_zero : η = 0
  · subst hη_zero
    let i₀ : Fin (jor22M α ε) := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩
    refine ⟨i₀, ?_, ?_⟩
    · change 0 ≤ min (1 / 2 : ℝ) (((i₀.1 + 1 : ℕ) : ℝ) * ε / (8 * α))
      exact le_min (by norm_num) (by positivity)
    · change min (1 / 2 : ℝ) (((i₀.1 + 1 : ℕ) : ℝ) * ε / (8 * α)) ≤ 0 + step
      have hi₀_eq : (((i₀.1 + 1 : ℕ) : ℝ) * ε / (8 * α)) = step := by
        simp [i₀, step]
      exact (min_le_right _ _).trans_eq (by linarith)
  · have hη_pos : 0 < η := lt_of_le_of_ne hη0 (Ne.symm hη_zero)
    let k : ℕ := Nat.ceil (η / step)
    have hk_pos : 1 ≤ k := Nat.ceil_pos.mpr (div_pos hη_pos hstep_pos)
    have hk_lt_add : (k : ℝ) < η / step + 1 := Nat.ceil_lt_add_one (div_nonneg hη0 hstep_pos.le)
    have hkm1_lt_M : k - 1 < jor22M α ε := by
      have hreal : ((k - 1 : ℕ) : ℝ) < (jor22M α ε : ℝ) := by
        rw [Nat.cast_sub hk_pos, Nat.cast_one]
        have h1 : (k : ℝ) - 1 < η / step := by linarith
        have h2 : η / step < 4 * α / ε := by
          rw [show η / step = η * (8 * α) / ε by simp only [step]; field_simp]
          have h3 : η * (8 * α) < (1 / 3) * (8 * α) := by nlinarith
          have h4 : (1 / 3 : ℝ) * (8 * α) < 4 * α := by linarith
          exact div_lt_div_of_pos_right (h3.trans h4) hε0
        have h3 : 4 * α / ε ≤ (jor22M α ε : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).mpr (le_max_right _ _))
        linarith
      exact_mod_cast hreal
    let i₀ : Fin (jor22M α ε) := ⟨k - 1, hkm1_lt_M⟩
    have hi₀_succ : i₀.1 + 1 = k := Nat.sub_add_cancel hk_pos
    have hval_eq : (((i₀.1 + 1 : ℕ) : ℝ) * ε / (8 * α)) = (k : ℝ) * step := by
      rw [hi₀_succ]
      simp only [step]
      ring
    have hη_le_k : η ≤ (k : ℝ) * step := (div_le_iff₀ hstep_pos).mp (Nat.le_ceil (η / step))
    have hk_le_add : (k : ℝ) * step ≤ η + step := by
      have hmul := mul_le_mul_of_nonneg_right hk_lt_add.le hstep_pos.le
      have hdiv : (η / step + 1) * step = η + step := by field_simp [hstep_pos.ne']
      linarith
    have hk_lt_half : (k : ℝ) * step < 1 / 2 := by linarith
    have hgrid_eq : jor22Grid α ε i₀ = (k : ℝ) * step := by
      change min (1 / 2 : ℝ) (((i₀.1 + 1 : ℕ) : ℝ) * ε / (8 * α)) = (k : ℝ) * step
      rw [hval_eq, min_eq_right hk_lt_half.le]
    exact ⟨i₀, hgrid_eq ▸ hη_le_k, hgrid_eq ▸ hk_le_add⟩

private lemma jor22_stage_combine {X : Type*} [MeasurableSpace X] [CountablyGenerated X]
    {α ε δ η_true η₀ : ℝ} (hα : 1 ≤ α) (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη_le : η₀ ≤ η_true + ε / (8 * α))
    {M : ℕ} [NeZero M] (n_i : Fin M → ℕ)
    (A_vec : (i : Fin M) → Kernel (Fin (n_i i) → X) (ProbabilityMeasure X))
    [∀ i, IsMarkovKernel (A_vec i)] (i₀ : Fin M) (p : ProbabilityMeasure X)
    (hslice : LearnsDist (A_vec i₀) p p (α * η₀ + ε / 8) (δ / 2)) :
    let n₀ : ℕ := yatracosSampleComplexity M (ε / 4) (δ / 2)
    let sel : (Fin M → ProbabilityMeasure X) → (Fin n₀ → X) → ProbabilityMeasure X :=
      fun H S₀ ↦ yatracosSelection ((ε / 4) / 3) H S₀
    let hsel : Measurable (fun q : (Fin M → ProbabilityMeasure X) × (Fin n₀ → X) ↦ sel q.1 q.2) :=
      measurable_yatracosSelection ((ε / 4) / 3)
    LearnsDist (multiSliceSelectKernel M n₀ n_i A_vec sel hsel)
      p p (3 * α * η_true + ε) δ := by
  intro n₀ sel hsel
  have hαη : α * η₀ ≤ α * η_true + ε / 8 := by
    have hmul : α * η₀ ≤ α * (η_true + ε / (8 * α)) := mul_le_mul_of_nonneg_left hη_le (by linarith)
    have hdiv : α * (η_true + ε / (8 * α)) = α * η_true + ε / 8 := by
      field_simp [(by linarith : α ≠ 0)]
    linarith
  have hslice' : LearnsDist (A_vec i₀) p p (α * η_true + ε / 4) (δ / 2) :=
    hslice.mono (by linarith) le_rfl
  have hconf : ∀ H : Fin M → ProbabilityMeasure X,
      probTvDist (H i₀ : Measure X) (p : Measure X) ≤ α * η_true + ε / 4 →
      1 - δ / 2 ≤ (Measure.pi fun _ : Fin n₀ ↦ (p : Measure X)).real
        {S₀ : Fin n₀ → X |
          probTvDist (sel H S₀ : Measure X) (p : Measure X) ≤
            3 * probTvDist (H i₀ : Measure X) (p : Measure X) + ε / 4} := by
    intro H _
    have hy := yatracosSelection_tvDist_confidence H p (ε := ε / 4) (δ := δ / 2)
      (by linarith) (by linarith) (by linarith) le_rfl
    exact hy.trans (measureReal_mono fun S₀ hS₀ ↦ hS₀ i₀)
  have hcomb := learnsDist_multiSliceSelectKernel n_i A_vec sel hsel p p i₀
    (r := α * η_true + ε / 4) (κ := 3) (ε_sel := ε / 4) (δ₁ := δ / 2) (δ₂ := δ / 2)
    (by norm_num) (by linarith) (by linarith) hslice' hconf
  simpa only [show (3 : ℝ) * (α * η_true + ε / 4) + ε / 4 = 3 * α * η_true + ε by ring,
    show δ / 2 + δ / 2 = δ by ring] using hcomb

private def jor22Kernel {X : Type*} [MeasurableSpace X] [CountablyGenerated X]
    (α : ℝ) (hα : 1 ≤ α)
    (A_of : (η : ℝ) → 0 < η → η < 1 → ℝ → ℝ → (n : ℕ) →
      Kernel (Fin n → X) (ProbabilityMeasure X))
    (nC_of : (η : ℝ) → 0 < η → η < 1 → ℝ → ℝ → ℕ)
    (ε δ : ℝ) (n : ℕ) : Kernel (Fin n → X) (ProbabilityMeasure X) :=
  if hε : 0 < ε then
    let M := jor22M α ε
    have _ : NeZero M := ⟨(Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)).ne'⟩
    let n₀ := yatracosSampleComplexity M (ε / 4) (δ / 2)
    let sel : (Fin M → ProbabilityMeasure X) → (Fin n₀ → X) → ProbabilityMeasure X :=
      fun H S₀ ↦ yatracosSelection ((ε / 4) / 3) H S₀
    let hsel : Measurable
        (fun q : (Fin M → ProbabilityMeasure X) × (Fin n₀ → X) ↦ sel q.1 q.2) :=
      measurable_yatracosSelection ((ε / 4) / 3)
    let nVec : Fin M → ℕ := fun i ↦
      nC_of (jor22Grid α ε i) (jor22Grid_bounds hα hε i).1 (jor22Grid_bounds hα hε i).2
        (ε / 8) (δ / 2)
    let A_vec : (i : Fin M) → Kernel (Fin (nVec i) → X) (ProbabilityMeasure X) := fun i ↦
      A_of (jor22Grid α ε i) (jor22Grid_bounds hα hε i).1 (jor22Grid_bounds hα hε i).2
        (ε / 8) (δ / 2) (nVec i)
    prefixKernel (n₀ + ∑ i, nVec i) n (multiSliceSelectKernel M n₀ nVec A_vec sel hsel)
      (A_of (1 / 2) (by norm_num) (by norm_num) ε δ n)
  else
    A_of (1 / 2) (by norm_num) (by norm_num) ε δ n

private def jor22SampleComplexity (α : ℝ) (hα : 1 ≤ α)
    (nC_of : (η : ℝ) → 0 < η → η < 1 → ℝ → ℝ → ℕ) (ε δ : ℝ) : ℕ :=
  if hε : 0 < ε then
    let M := jor22M α ε
    let n₀ := yatracosSampleComplexity M (ε / 4) (δ / 2)
    let nVec : Fin M → ℕ := fun i ↦
      nC_of (jor22Grid α ε i) (jor22Grid_bounds hα hε i).1 (jor22Grid_bounds hα hε i).2
        (ε / 8) (δ / 2)
    n₀ + ∑ i, nVec i
  else
    0

private lemma isMarkovKernel_jor22Kernel {X : Type*} [MeasurableSpace X] [CountablyGenerated X]
    (α : ℝ) (hα : 1 ≤ α)
    (A_of : (η : ℝ) → 0 < η → η < 1 → ℝ → ℝ → (n : ℕ) →
      Kernel (Fin n → X) (ProbabilityMeasure X))
    (hK_of : ∀ (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (ε δ : ℝ) (n : ℕ),
      IsMarkovKernel (A_of η hη0 hη1 ε δ n))
    (nC_of : (η : ℝ) → 0 < η → η < 1 → ℝ → ℝ → ℕ)
    (ε δ : ℝ) (n : ℕ) :
    IsMarkovKernel (jor22Kernel α hα A_of nC_of ε δ n) := by
  by_cases hε : 0 < ε
  · simp only [jor22Kernel, hε, ↓reduceDIte]
    let _ : ∀ i : Fin (jor22M α ε), IsMarkovKernel
        (A_of (jor22Grid α ε i) (jor22Grid_bounds hα hε i).1 (jor22Grid_bounds hα hε i).2
          (ε / 8) (δ / 2)
          (nC_of (jor22Grid α ε i) (jor22Grid_bounds hα hε i).1
            (jor22Grid_bounds hα hε i).2 (ε / 8) (δ / 2))) :=
      fun i ↦ hK_of (jor22Grid α ε i) (jor22Grid_bounds hα hε i).1
        (jor22Grid_bounds hα hε i).2 (ε / 8) (δ / 2) _
    have _ := hK_of (1 / 2) (by norm_num) (by norm_num) ε δ n
    exact isMarkovKernel_prefixKernel _ _ _ _
  · simp only [jor22Kernel, hε, ↓reduceDIte]
    exact hK_of (1 / 2) (by norm_num) (by norm_num) ε δ n

private lemma jor22_learns_of_slice {X : Type*} [MeasurableSpace X] [CountablyGenerated X]
    (α : ℝ) (hα : 1 ≤ α)
    (A_of : (η : ℝ) → 0 < η → η < 1 → ℝ → ℝ → (n : ℕ) →
      Kernel (Fin n → X) (ProbabilityMeasure X))
    (hK_of : ∀ (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (ε δ : ℝ) (n : ℕ),
      IsMarkovKernel (A_of η hη0 hη1 ε δ n))
    (nC_of : (η : ℝ) → 0 < η → η < 1 → ℝ → ℝ → ℕ)
    (p : ProbabilityMeasure X) (η_true : ℝ) (hη0 : 0 ≤ η_true)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) {n : ℕ}
    (hn : jor22SampleComplexity α hα nC_of ε δ ≤ n)
    (h_small : η_true < 1 / 3 → ∀ (i₀ : Fin (jor22M α ε)),
      η_true ≤ jor22Grid α ε i₀ →
      LearnsDist
        (A_of (jor22Grid α ε i₀) (jor22Grid_bounds hα hε0 i₀).1
          (jor22Grid_bounds hα hε0 i₀).2 (ε / 8) (δ / 2)
          (nC_of (jor22Grid α ε i₀) (jor22Grid_bounds hα hε0 i₀).1
            (jor22Grid_bounds hα hε0 i₀).2 (ε / 8) (δ / 2)))
        p p (α * jor22Grid α ε i₀ + ε / 8) (δ / 2)) :
    LearnsDist (jor22Kernel α hα A_of nC_of ε δ n) p p (3 * α * η_true + ε) δ := by
  have _ := isMarkovKernel_jor22Kernel α hα A_of hK_of nC_of ε δ n
  by_cases hη_third : 1 / 3 ≤ η_true
  · have hge1 : 1 ≤ 3 * α * η_true + ε := by nlinarith
    exact learnsDist_of_one_le _ p p hge1 hδ0.le
  · have hη_lt : η_true < 1 / 3 := not_le.mp hη_third
    obtain ⟨i₀, hη_ge, hη_le⟩ := jor22_grid_choice hα hε0 hε1 hη0 hη_lt
    simp only [jor22Kernel, jor22SampleComplexity, hε0, ↓reduceDIte] at hn ⊢
    let M := jor22M α ε
    have _ : NeZero M := ⟨(Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)).ne'⟩
    let n₀ := yatracosSampleComplexity M (ε / 4) (δ / 2)
    let sel : (Fin M → ProbabilityMeasure X) → (Fin n₀ → X) → ProbabilityMeasure X :=
      fun H S₀ ↦ yatracosSelection ((ε / 4) / 3) H S₀
    let hsel : Measurable
        (fun q : (Fin M → ProbabilityMeasure X) × (Fin n₀ → X) ↦ sel q.1 q.2) :=
      measurable_yatracosSelection ((ε / 4) / 3)
    let nVec : Fin M → ℕ := fun i ↦
      nC_of (jor22Grid α ε i) (jor22Grid_bounds hα hε0 i).1 (jor22Grid_bounds hα hε0 i).2
        (ε / 8) (δ / 2)
    let A_vec : (i : Fin M) → Kernel (Fin (nVec i) → X) (ProbabilityMeasure X) := fun i ↦
      A_of (jor22Grid α ε i) (jor22Grid_bounds hα hε0 i).1 (jor22Grid_bounds hα hε0 i).2
        (ε / 8) (δ / 2) (nVec i)
    let _ : ∀ i : Fin M, IsMarkovKernel (A_vec i) := fun i ↦
      hK_of (jor22Grid α ε i) (jor22Grid_bounds hα hε0 i).1 (jor22Grid_bounds hα hε0 i).2
        (ε / 8) (δ / 2) _
    have hi₀_spec := h_small hη_lt i₀ hη_ge
    have hcomb := jor22_stage_combine hα hε0 hδ0 hδ1 hη_le nVec A_vec i₀ p hi₀_spec
    exact learnsDist_prefixKernel hn _
      (A_of (1 / 2) (by norm_num) (by norm_num) ε δ n) p p _ δ hcomb

/-- JOR22 known-to-unknown corruption adaptation, Part 1 (general robust learnability):
if `C` is `(η, α)`-robustly learnable for all `η ∈ (0, 1)` with `α ≥ 1`, then `C` is
`3 * α`-robustly learnable. -/
theorem thm_jor22_robust {X : Type*} [MeasurableSpace X] [CountablyGenerated X]
    {C : Set (ProbabilityMeasure X)} {α : ℝ} (hα : 1 ≤ α)
    (hknown : ∀ η : ℝ, 0 < η → η < 1 → IsKnownRobustlyLearnable C η α) :
    IsAlphaRobustlyLearnable C (3 * α) := by
  classical
  have hknown' : ∀ (η : ℝ), 0 < η → η < 1 →
      C.Nonempty ∧
        ∃ (A : ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
          (_ : ∀ ε δ n, IsMarkovKernel (A ε δ n)) (nC : ℝ → ℝ → ℕ),
          ∀ (p : ProbabilityMeasure X), distToClass p C ≤ η →
            ∀ ⦃ε δ : ℝ⦄, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
              ∀ ⦃n : ℕ⦄, nC ε δ ≤ n → LearnsDist (A ε δ n) p p (α * η + ε) δ := by
    intro η hη0 hη1
    obtain ⟨hC, _, _, _, h⟩ := (isKnownRobustlyLearnable_iff C η α).mp (hknown η hη0 hη1)
    exact ⟨hC, h⟩
  have hC : C.Nonempty := (hknown' (1 / 2) (by norm_num) (by norm_num)).1
  let A_of (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) := (hknown' η hη0 hη1).2.choose
  have hK_of : ∀ (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (ε δ : ℝ) (n : ℕ),
      IsMarkovKernel (A_of η hη0 hη1 ε δ n) :=
    fun η hη0 hη1 ↦ (hknown' η hη0 hη1).2.choose_spec.choose
  let nC_of (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :=
    (hknown' η hη0 hη1).2.choose_spec.choose_spec.choose
  have hspec_of : ∀ (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (p : ProbabilityMeasure X),
      distToClass p C ≤ η → ∀ ⦃ε δ : ℝ⦄, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
        ∀ ⦃n : ℕ⦄, nC_of η hη0 hη1 ε δ ≤ n →
          LearnsDist (A_of η hη0 hη1 ε δ n) p p (α * η + ε) δ :=
    fun η hη0 hη1 ↦ (hknown' η hη0 hη1).2.choose_spec.choose_spec.choose_spec
  refine (isAlphaRobustlyLearnable_iff C (3 * α)).mpr
    ⟨hC, jor22Kernel α hα A_of nC_of, isMarkovKernel_jor22Kernel α hα A_of hK_of nC_of,
      jor22SampleComplexity α hα nC_of, ?_⟩
  intro p ε δ hε0 hε1 hδ0 hδ1 n hn
  refine jor22_learns_of_slice α hα A_of hK_of nC_of p (distToClass p C)
    (distToClass_nonneg hC p) hε0 hε1 hδ0 hδ1 hn fun _ i₀ hη_ge ↦ ?_
  exact hspec_of (jor22Grid α ε i₀) (jor22Grid_bounds hα hε0 i₀).1
    (jor22Grid_bounds hα hε0 i₀).2 p hη_ge (by linarith) (by linarith)
    (by linarith) (by linarith) le_rfl

/-- JOR22 known-to-unknown corruption adaptation, Part 2 (additive robust learnability):
if `C` is `η`-additively `α`-robustly learnable for all `η ∈ (0, 1)` with `α ≥ 1`, then `C` is
additively `3 * α`-robustly learnable. -/
theorem thm_jor22_additive {X : Type*} [MeasurableSpace X] [CountablyGenerated X]
    {C : Set (ProbabilityMeasure X)} {α : ℝ} (hα : 1 ≤ α)
    (hknown : ∀ η : ℝ, 0 < η → η < 1 → IsKnownAdditivelyRobustlyLearnable C η α) :
    IsAlphaAdditivelyRobustlyLearnable C (3 * α) := by
  classical
  have hknown' : ∀ (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1),
      ∃ (A : ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
        (_ : ∀ ε δ n, IsMarkovKernel (A ε δ n)) (nC : ℝ → ℝ → ℕ),
        ∀ (q : ProbabilityMeasure X) ⦃p : ProbabilityMeasure X⦄, p ∈ C →
          ∀ ⦃ε δ : ℝ⦄, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
            ∀ ⦃n : ℕ⦄, nC ε δ ≤ n →
              LearnsDist (A ε δ n) (mixProb η hη0.le hη1.le q p)
                (mixProb η hη0.le hη1.le q p) (α * η + ε) δ := by
    intro η hη0 hη1
    obtain ⟨_, _, _, h⟩ := (isKnownAdditivelyRobustlyLearnable_iff C η α).mp (hknown η hη0 hη1)
    exact h
  let A_of (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) := (hknown' η hη0 hη1).choose
  have hK_of : ∀ (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (ε δ : ℝ) (n : ℕ),
      IsMarkovKernel (A_of η hη0 hη1 ε δ n) :=
    fun η hη0 hη1 ↦ (hknown' η hη0 hη1).choose_spec.choose
  let nC_of (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :=
    (hknown' η hη0 hη1).choose_spec.choose_spec.choose
  have hspec_of : ∀ (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (q : ProbabilityMeasure X)
      ⦃p : ProbabilityMeasure X⦄, p ∈ C → ∀ ⦃ε δ : ℝ⦄, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
        ∀ ⦃n : ℕ⦄, nC_of η hη0 hη1 ε δ ≤ n →
          LearnsDist (A_of η hη0 hη1 ε δ n) (mixProb η hη0.le hη1.le q p)
            (mixProb η hη0.le hη1.le q p) (α * η + ε) δ :=
    fun η hη0 hη1 ↦ (hknown' η hη0 hη1).choose_spec.choose_spec.choose_spec
  refine (isAlphaAdditivelyRobustlyLearnable_iff C (3 * α)).mpr
    ⟨jor22Kernel α hα A_of nC_of, isMarkovKernel_jor22Kernel α hα A_of hK_of nC_of,
      jor22SampleComplexity α hα nC_of, ?_⟩
  intro η hη0 hη1 q p hp ε δ hε0 hε1 hδ0 hδ1 n hn
  let u := mixProb η hη0.le hη1.le q p
  refine jor22_learns_of_slice α hα A_of hK_of nC_of u η hη0.le hε0 hε1 hδ0 hδ1 hn
    fun _ i₀ hη_ge ↦ ?_
  have hηi₀_pos : 0 < jor22Grid α ε i₀ := (jor22Grid_bounds hα hε0 i₀).1
  have hηi₀_lt : jor22Grid α ε i₀ < 1 := (jor22Grid_bounds hα hε0 i₀).2
  let q' : ProbabilityMeasure X :=
    mixProb (η / jor22Grid α ε i₀) (div_nonneg hη0.le hηi₀_pos.le)
      ((div_le_one hηi₀_pos).mpr hη_ge) q p
  have hu_eq : mixProb (jor22Grid α ε i₀) hηi₀_pos.le hηi₀_lt.le q' p = u :=
    mixProb_reweight hη0.le hη_ge hηi₀_pos hηi₀_lt.le q p
  simpa only [hu_eq] using hspec_of (jor22Grid α ε i₀) hηi₀_pos hηi₀_lt q' hp
    (by linarith) (by linarith) (by linarith) (by linarith) le_rfl

/-- JOR22 known-to-unknown corruption adaptation, Part 3 (subtractive robust learnability):
if `C` is `η`-subtractively `α`-robustly learnable for all `η ∈ (0, 1)` with `α ≥ 1`, then `C` is
subtractively `3 * α`-robustly learnable. -/
theorem thm_jor22_subtractive {X : Type*} [MeasurableSpace X] [CountablyGenerated X]
    {C : Set (ProbabilityMeasure X)} {α : ℝ} (hα : 1 ≤ α)
    (hknown : ∀ η : ℝ, 0 < η → η < 1 → IsKnownSubtractivelyRobustlyLearnable C η α) :
    IsAlphaSubtractivelyRobustlyLearnable C (3 * α) := by
  classical
  have hknown' : ∀ (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1),
      ∃ (A : ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
        (_ : ∀ ε δ n, IsMarkovKernel (A ε δ n)) (nC : ℝ → ℝ → ℕ),
        ∀ (p : ProbabilityMeasure X),
          (∃ q : ProbabilityMeasure X, mixProb η hη0.le hη1.le q p ∈ C) →
          ∀ ⦃ε δ : ℝ⦄, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
            ∀ ⦃n : ℕ⦄, nC ε δ ≤ n → LearnsDist (A ε δ n) p p (α * η + ε) δ := by
    intro η hη0 hη1
    obtain ⟨_, _, _, h⟩ := (isKnownSubtractivelyRobustlyLearnable_iff C η α).mp (hknown η hη0 hη1)
    exact h
  let A_of (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) := (hknown' η hη0 hη1).choose
  have hK_of : ∀ (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (ε δ : ℝ) (n : ℕ),
      IsMarkovKernel (A_of η hη0 hη1 ε δ n) :=
    fun η hη0 hη1 ↦ (hknown' η hη0 hη1).choose_spec.choose
  let nC_of (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :=
    (hknown' η hη0 hη1).choose_spec.choose_spec.choose
  have hspec_of : ∀ (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (p : ProbabilityMeasure X),
      (∃ q : ProbabilityMeasure X, mixProb η hη0.le hη1.le q p ∈ C) →
      ∀ ⦃ε δ : ℝ⦄, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
        ∀ ⦃n : ℕ⦄, nC_of η hη0 hη1 ε δ ≤ n →
          LearnsDist (A_of η hη0 hη1 ε δ n) p p (α * η + ε) δ :=
    fun η hη0 hη1 ↦ (hknown' η hη0 hη1).choose_spec.choose_spec.choose_spec
  refine (isAlphaSubtractivelyRobustlyLearnable_iff C (3 * α)).mpr
    ⟨jor22Kernel α hα A_of nC_of, isMarkovKernel_jor22Kernel α hα A_of hK_of nC_of,
      jor22SampleComplexity α hα nC_of, ?_⟩
  intro η hη0 hη1 p ⟨q, hqC⟩ ε δ hε0 hε1 hδ0 hδ1 n hn
  refine jor22_learns_of_slice α hα A_of hK_of nC_of p η hη0.le hε0 hε1 hδ0 hδ1 hn
    fun _ i₀ hη_ge ↦ ?_
  have hηi₀_pos : 0 < jor22Grid α ε i₀ := (jor22Grid_bounds hα hε0 i₀).1
  have hηi₀_lt : jor22Grid α ε i₀ < 1 := (jor22Grid_bounds hα hε0 i₀).2
  let q' : ProbabilityMeasure X :=
    mixProb (η / jor22Grid α ε i₀) (div_nonneg hη0.le hηi₀_pos.le)
      ((div_le_one hηi₀_pos).mpr hη_ge) q p
  have hmix_mem : mixProb (jor22Grid α ε i₀) hηi₀_pos.le hηi₀_lt.le q' p ∈ C := by
    have hre := mixProb_reweight hη0.le hη_ge hηi₀_pos hηi₀_lt.le q p
    exact hre ▸ hqC
  exact hspec_of (jor22Grid α ε i₀) hηi₀_pos hηi₀_lt p ⟨q', hmix_mem⟩
    (by linarith) (by linarith) (by linarith) (by linarith) le_rfl

end JOR22Adaptation

/-! ### 3. Realizable learnability does not imply known-corruption subtractive robustness
(`thm:knowncorruptionsubtractive`) -/

section KnownCorruptionSeparation

/-- Quadratic growth function `knownCorrG α t = max 1 ⌈32 * α⌉₊ * t ^ 2` used for the
known-corruption separation on `Q_g`. -/
def knownCorrG (α : ℝ) (t : ℕ) : ℕ :=
  max 1 (Nat.ceil (32 * α)) * t ^ 2

/-- Unfolding formula for `knownCorrG`. -/
lemma knownCorrG_def (α : ℝ) (t : ℕ) :
    knownCorrG α t = max 1 (Nat.ceil (32 * α)) * t ^ 2 := by
  unfold knownCorrG
  rfl

/-- Monotonicity of `knownCorrG α`. -/
lemma knownCorrG_monotone (α : ℝ) : Monotone (knownCorrG α) := fun _ _ hab ↦
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab 2)

/-- Lower bound `j ≤ knownCorrG α j` for all `j ≥ 1`. -/
lemma le_knownCorrG_self (α : ℝ) {j : ℕ} (hj : 1 ≤ j) : j ≤ knownCorrG α j := by
  rw [knownCorrG_def]
  calc j = 1 * (j * 1) := by ring
    _ ≤ 1 * (j * j) := Nat.mul_le_mul_left 1 (Nat.mul_le_mul_left j hj)
    _ ≤ max 1 (Nat.ceil (32 * α)) * j ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul_right _ (le_max_left 1 _)

/-- Non-subtractive-robustness claim for `Q_g (knownCorrG α)`: for any `α > 0` and any
`0 < η ≤ 1 / (16 * α)`, `Q_g (knownCorrG α)` is not `(η, α)`-subtractively robustly learnable. -/
theorem claim_known_corruption_Q_g {α : ℝ} (hα : 0 < α) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η ≤ 1 / (16 * α)) :
    ¬ IsKnownSubtractivelyRobustlyLearnable (Q_g (knownCorrG α)) η α := by
  intro hlearn
  rw [isKnownSubtractivelyRobustlyLearnable_iff] at hlearn
  rcases hlearn with ⟨_, hη_le1, _, A, hK, nC, hspec⟩
  let g := knownCorrG α
  let M : ℕ := max 1 (Nat.ceil (32 * α))
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left 1 (Nat.ceil (32 * α))
  have hM_ge32 : 32 * α ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (32 * α)))
  have h16αη_pos : 0 < 16 * α * η := by positivity
  have h16αη_le1 : 16 * α * η ≤ 1 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * α)).mp hη1
    linarith
  have hone_le_div : 1 ≤ 1 / (16 * α * η) := (one_le_div h16αη_pos).mpr h16αη_le1
  let j : ℕ := Nat.floor (1 / (16 * α * η))
  have hj1 : 1 ≤ j := Nat.le_floor (by exact_mod_cast hone_le_div)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
  have hj_le_div : (j : ℝ) ≤ 1 / (16 * α * η) := Nat.floor_le (by positivity)
  have hη_le_16αj : η ≤ 1 / (16 * α * (j : ℝ)) := by
    have hmul : (j : ℝ) * (16 * α * η) ≤ 1 := (le_div_iff₀ h16αη_pos).mp hj_le_div
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hdiv_lt_2j : 1 / (16 * α * η) < 2 * (j : ℝ) := by
    have hlt := Nat.lt_floor_add_one (1 / (16 * α * η))
    have hj_ge1_r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    linarith
  have h1_lt_Mjη : 1 < (M : ℝ) * (j : ℝ) * η := by
    have h1_lt_32 : 1 < 32 * α * η * (j : ℝ) := by
      have hmul := (div_lt_iff₀ h16αη_pos).mp hdiv_lt_2j
      linarith
    have hle : 32 * α * (η * (j : ℝ)) ≤ (M : ℝ) * (η * (j : ℝ)) :=
      mul_le_mul_of_nonneg_right hM_ge32 (mul_nonneg hη0.le hj_pos.le)
    linarith
  have hgj_pos_nat : 0 < g j := lt_of_lt_of_le hj1 (le_knownCorrG_self α hj1)
  have hgj_pos : (0 : ℝ) < (g j : ℝ) := by positivity
  let r₀ : ℝ := (j : ℝ) / (g j : ℝ)
  have hr₀_pos : 0 < r₀ := div_pos hj_pos hgj_pos
  have hr₀_lt_η : r₀ < η := by
    have hgj_eq : (g j : ℝ) = (M : ℝ) * (j : ℝ) ^ 2 := by
      rw [show g j = M * j ^ 2 from knownCorrG_def α j]
      push_cast
      rfl
    have hr₀_eq : r₀ = 1 / ((M : ℝ) * (j : ℝ)) := by
      rw [show r₀ = (j : ℝ) / (g j : ℝ) from rfl, hgj_eq]
      field_simp [hj_pos.ne', (by linarith : (M : ℝ) ≠ 0)]
    rw [hr₀_eq, div_lt_iff₀ (by positivity)]
    linarith
  have hr₀_lt_1 : r₀ < 1 := hr₀_lt_η.trans_le hη_le1
  have hjk : j ≤ g j := le_knownCorrG_self α hj1
  let γ : ℝ := 1 / (j : ℝ)
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hj1) hj_pos.le
  let ε : ℝ := 1 / (16 * (j : ℝ))
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [(by exact_mod_cast hj1 : (1 : ℝ) ≤ j)]
  let δ : ℝ := 1 / 7
  let k : ℕ := nC ε δ + 1
  have _ := hK ε δ (nC ε δ)
  obtain ⟨p, hp_mem, hp_fail⟩ :=
    lemma_lowerbound hγ0 hγ1 k j (Nat.lt_succ_self _) (A ε δ (nC ε δ))
  rcases (mem_lechnerClass_iff.mp hp_mem) with ⟨A₀, _, hAne, rfl⟩
  let i : ℕ := finSubsetCode A₀
  let s_ij : ProbabilityMeasure (ℕ × ℕ) :=
    mixProb γ hγ0.le hγ1 (diracNatPair (i, 2 * j + 2)) (diracNatPair (0, 0))
  have hw_nonneg : 0 ≤ (η - r₀) / η := div_nonneg (sub_nonneg.mpr hr₀_lt_η.le) hη0.le
  have hw_le1 : (η - r₀) / η ≤ 1 := (div_le_one hη0).mpr (by linarith)
  let Q : ProbabilityMeasure (ℕ × ℕ) :=
    mixProb ((η - r₀) / η) hw_nonneg hw_le1
      (mixProb γ hγ0.le hγ1 (uniformFinsetProb hAne (2 * j + 1)) (diracNatPair (0, 0))) s_ij
  have hq_mix :
      mixProb η hη0.le hη_le1 Q
        (mixProb γ hγ0.le hγ1 (uniformFinsetProb hAne (2 * j + 1)) (diracNatPair (0, 0))) ∈
        Q_g g := by
    let p_lechner := mixProb γ hγ0.le hγ1 (uniformFinsetProb hAne (2 * j + 1)) (diracNatPair (0, 0))
    have h_eq : mixProb η hη0.le hη_le1 Q p_lechner = qDist i j (g j) hj1 hjk := by
      apply ProbabilityMeasure.toMeasure_injective
      have hc_p : η * ((η - r₀) / η) + (1 - η) = 1 - r₀ := by
        field_simp [hη0.ne']; ring
      have hc_s : η * (1 - (η - r₀) / η) = r₀ := by
        field_simp [hη0.ne']; ring
      have hc_dirac0 : (1 - r₀) * (1 - γ) + r₀ * (1 - γ) = 1 - 1 / (j : ℝ) := by
        simp only [γ]; ring
      have hc_unif : (1 - r₀) * γ = 1 / (j : ℝ) - 1 / (g j : ℝ) := by
        simp only [r₀, γ]; field_simp [hj_pos.ne', hgj_pos.ne']
      have hc_ind : r₀ * γ = 1 / (g j : ℝ) := by
        simp only [r₀, γ]; field_simp [hj_pos.ne', hgj_pos.ne']
      have hu_eq : (uniformFinsetProb hAne (2 * j + 1) : Measure (ℕ × ℕ)) =
          (uniformFinsetProb (finSubsetEnum_nonempty i) (2 * j + 1) : Measure (ℕ × ℕ)) := by
        rw [toMeasure_uniformFinsetProb, toMeasure_uniformFinsetProb,
          finSubsetEnum_finSubsetCode hAne]
      have h_mix_mid : (mixProb η hη0.le hη_le1 Q p_lechner : Measure (ℕ × ℕ)) =
          ENNReal.ofReal (1 - r₀) • (p_lechner : Measure (ℕ × ℕ)) +
            ENNReal.ofReal r₀ • (s_ij : Measure (ℕ × ℕ)) := by
        rw [toMeasure_mixProb, show Q = mixProb ((η - r₀) / η) hw_nonneg hw_le1 p_lechner s_ij
            from rfl,
          toMeasure_mixProb, smul_add, smul_smul, smul_smul,
          ← ENNReal.ofReal_mul hη0.le, ← ENNReal.ofReal_mul hη0.le, hc_s]
        rw [add_assoc, add_comm (ENNReal.ofReal r₀ • (s_ij : Measure (ℕ × ℕ))), ← add_assoc,
          ← add_smul, ← ENNReal.ofReal_add (mul_nonneg hη0.le hw_nonneg) (sub_nonneg.mpr hη_le1),
          hc_p]
      rw [h_mix_mid, toMeasure_mixProb, toMeasure_mixProb, toMeasure_diracNatPair,
        toMeasure_diracNatPair, hu_eq, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
        smul_smul, ← ENNReal.ofReal_mul (sub_nonneg.mpr hr₀_lt_1.le),
        ← ENNReal.ofReal_mul (sub_nonneg.mpr hr₀_lt_1.le),
        ← ENNReal.ofReal_mul hr₀_pos.le, ← ENNReal.ofReal_mul hr₀_pos.le,
        hc_unif, hc_ind, toMeasure_qDist]
      have h_assoc :
          (ENNReal.ofReal (1 / (j : ℝ) - 1 / (g j : ℝ)) •
              (uniformFinsetProb (finSubsetEnum_nonempty i) (2 * j + 1) : Measure (ℕ × ℕ)) +
            ENNReal.ofReal ((1 - r₀) * (1 - γ)) • Measure.dirac (0, 0)) +
          (ENNReal.ofReal (1 / (g j : ℝ)) • Measure.dirac (i, 2 * j + 2) +
            ENNReal.ofReal (r₀ * (1 - γ)) • Measure.dirac (0, 0)) =
          (ENNReal.ofReal ((1 - r₀) * (1 - γ)) + ENNReal.ofReal (r₀ * (1 - γ))) •
              Measure.dirac (0, 0) +
            ENNReal.ofReal (1 / (j : ℝ) - 1 / (g j : ℝ)) •
              (uniformFinsetProb (finSubsetEnum_nonempty i) (2 * j + 1) : Measure (ℕ × ℕ)) +
            ENNReal.ofReal (1 / (g j : ℝ)) • Measure.dirac (i, 2 * j + 2) := by
        rw [add_smul]; abel
      have h1r₀ : 0 ≤ (1 - r₀) * (1 - γ) :=
        mul_nonneg (sub_nonneg.mpr hr₀_lt_1.le) (sub_nonneg.mpr hγ1)
      have hr₀g : 0 ≤ r₀ * (1 - γ) := mul_nonneg hr₀_pos.le (sub_nonneg.mpr hγ1)
      rw [h_assoc, ← ENNReal.ofReal_add h1r₀ hr₀g, hc_dirac0]
    rw [h_eq]
    exact qDist_mem_Q_g i j hj1 hjk
  have hlearn_p := hspec _ ⟨Q, hq_mix⟩ hε0 hε1 (by norm_num) (by norm_num) (n := nC ε δ) le_rfl
  have h_err_le : α * η + ε ≤ γ / 8 := by
    have hαη : α * η ≤ 1 / (16 * (j : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hη_le_16αj hα.le
      have heq : α * (1 / (16 * α * (j : ℝ))) = 1 / (16 * (j : ℝ)) := by
        field_simp [hα.ne', hj_pos.ne']
      linarith
    have hγ8 : γ / 8 = 1 / (8 * (j : ℝ)) := by simp only [γ]; ring
    linarith [show (1 : ℝ) / (16 * (j : ℝ)) + 1 / (16 * (j : ℝ)) = 1 / (8 * (j : ℝ)) by ring]
  exact hp_fail (hlearn_p.mono h_err_le le_rfl)

/-- Separation theorem (`thm:knowncorruptionsubtractive`): for every `α > 0`, there exists a
realizably learnable distribution class over `ℕ × ℕ` that is not `(η, α)`-subtractively robustly
learnable for any `0 < η ≤ 1 / (16 * α)`. -/
theorem thm_known_corruption_subtractive :
    ∀ α : ℝ, 0 < α →
      ∃ C : Set (ProbabilityMeasure (ℕ × ℕ)),
        IsRealizablyLearnable C ∧
          ∀ η : ℝ, 0 < η → η ≤ 1 / (16 * α) → ¬ IsKnownSubtractivelyRobustlyLearnable C η α :=
  fun α hα ↦
    ⟨Q_g (knownCorrG α),
      Q_g_isRealizablyLearnable (knownCorrG_monotone α),
      fun _ hη0 hη1 ↦ claim_known_corruption_Q_g hα hη0 hη1⟩

end KnownCorruptionSeparation

/-! ### 4. Known-corruption subtractive robustness implies known-corruption general robustness
(`cor:general`) -/

section KnownCorruptionGeneral

private def truncSampleKernel {X : Type*} [MeasurableSpace X] (n₁ : ℕ)
    (A_sub : (k : ℕ) → Kernel (Fin k → X) (ProbabilityMeasure X)) (k : ℕ) :
    Kernel (Fin k → X) (ProbabilityMeasure X) :=
  if k ≤ n₁ then
    A_sub k
  else
    prefixKernel n₁ k (A_sub n₁) (A_sub k)

private lemma isMarkovKernel_truncSampleKernel {X : Type*} [MeasurableSpace X] (n₁ : ℕ)
    (A_sub : (k : ℕ) → Kernel (Fin k → X) (ProbabilityMeasure X))
    [∀ k, IsMarkovKernel (A_sub k)] (k : ℕ) :
    IsMarkovKernel (truncSampleKernel n₁ A_sub k) := by
  by_cases h : k ≤ n₁
  · simp only [truncSampleKernel, h, ↓reduceIte]
    infer_instance
  · simp only [truncSampleKernel, h, ↓reduceIte]
    exact isMarkovKernel_prefixKernel _ _ _ _

private lemma integral_sub_integral_le_probTvDist_of_unit {α : Type*} [MeasurableSpace α]
    (μ₁ μ₂ : Measure α) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f : α → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    ∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂ ≤ probTvDist μ₁ μ₂ := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ₁ μ₂
  have hf_int₁ : Integrable f μ₁ :=
    Integrable.of_mem_Icc 0 1 hf.aemeasurable (Filter.Eventually.of_forall fun x ↦ ⟨hf0 x, hf1 x⟩)
  have hf_int₂ : Integrable f μ₂ :=
    Integrable.of_mem_Icc 0 1 hf.aemeasurable (Filter.Eventually.of_forall fun x ↦ ⟨hf0 x, hf1 x⟩)
  have hsplit₁ := integral_add_compl hs.measurableSet hf_int₁
  have hsplit₂ := integral_add_compl hs.measurableSet hf_int₂
  have hs_le : ∫ x in s, f x ∂μ₁ ≤ ∫ x in s, f x ∂μ₂ :=
    integral_mono_measure hs.le_on (Filter.Eventually.of_forall hf0) hf_int₂.integrableOn
  have hsc_le : ∫ x in sᶜ, (1 - f x) ∂μ₂ ≤ ∫ x in sᶜ, (1 - f x) ∂μ₁ :=
    integral_mono_measure hs.ge_on_compl
      (Filter.Eventually.of_forall fun x ↦ sub_nonneg.mpr (hf1 x))
      ((integrable_const (1 : ℝ)).sub hf_int₁.integrableOn)
  rw [integral_sub (integrable_const (1 : ℝ)) hf_int₂.integrableOn,
    setIntegral_one_eq_measureReal,
    integral_sub (integrable_const (1 : ℝ)) hf_int₁.integrableOn,
    setIntegral_one_eq_measureReal] at hsc_le
  have hμ₁c : μ₁.real sᶜ = 1 - μ₁.real s := by
    rw [measureReal_compl hs.measurableSet, probReal_univ]
  have hμ₂c : μ₂.real sᶜ = 1 - μ₂.real s := by
    rw [measureReal_compl hs.measurableSet, probReal_univ]
  have htv : probTvDist μ₁ μ₂ = μ₁.real sᶜ - μ₂.real sᶜ := by
    rw [probTvDist_def, hs.tvDist_eq, hμ₁c, hμ₂c]
    ring
  linarith

private lemma abs_integral_sub_integral_le_probTvDist_of_unit {α : Type*} [MeasurableSpace α]
    (μ₁ μ₂ : Measure α) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f : α → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    |∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂| ≤ probTvDist μ₁ μ₂ := by
  refine abs_sub_le_iff.mpr ⟨integral_sub_integral_le_probTvDist_of_unit μ₁ μ₂ hf hf0 hf1, ?_⟩
  rw [probTvDist_comm]
  exact integral_sub_integral_le_probTvDist_of_unit μ₂ μ₁ hf hf0 hf1

private lemma learnsDist_transfer_pi_measure {X : Type*} [MeasurableSpace X] [CountablyGenerated X]
    {k : ℕ} (K : Kernel (Fin k → X) (ProbabilityMeasure X)) [IsMarkovKernel K]
    (q₁ q₁' target : ProbabilityMeasure X) {r δ₁ δ_tv : ℝ}
    (htv : probTvDist (Measure.pi fun _ : Fin k ↦ (q₁ : Measure X))
      (Measure.pi fun _ : Fin k ↦ (q₁' : Measure X)) ≤ δ_tv)
    (hlearn : LearnsDist K q₁' target r δ₁) :
    LearnsDist K q₁ target r (δ₁ + δ_tv) := by
  let μ₁ : Measure (Fin k → X) := Measure.pi fun _ : Fin k ↦ (q₁ : Measure X)
  let μ₂ : Measure (Fin k → X) := Measure.pi fun _ : Fin k ↦ (q₁' : Measure X)
  let E : Set (ProbabilityMeasure X) :=
    {q : ProbabilityMeasure X | probTvDist (q : Measure X) (target : Measure X) ≤ r}
  have hE : MeasurableSet E := measurableSet_ball_probTvDist target r
  let f : (Fin k → X) → ℝ := fun S ↦ (K S).real E
  have hf_meas : Measurable f := (Measure.measurable_coe hE).ennreal_toReal.comp K.measurable
  have hdiff := abs_integral_sub_integral_le_probTvDist_of_unit μ₁ μ₂ hf_meas
    (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_le_one)
  have hdiff' : |∫ S, f S ∂μ₁ - ∫ S, f S ∂μ₂| ≤ δ_tv := hdiff.trans htv
  have hlow : ∫ S, f S ∂μ₂ - δ_tv ≤ ∫ S, f S ∂μ₁ := by
    linarith [(abs_le.mp hdiff').1]
  rw [learnsDist_iff_integral] at hlearn ⊢
  change 1 - δ₁ ≤ ∫ S, f S ∂μ₂ at hlearn
  change 1 - (δ₁ + δ_tv) ≤ ∫ S, f S ∂μ₁
  linarith

/-- Known-corruption subtractive-to-general robustness reduction (`cor:general`): if a nonempty
distribution class `C` on a countably generated measurable space is `(η, α)`-subtractively
robustly learnable, then `C` is `(η, 2 * α + 4)`-robustly learnable. -/
theorem cor_general {X : Type*} [MeasurableSpace X] [CountablyGenerated X]
    {C : Set (ProbabilityMeasure X)} (hC : C.Nonempty) {η α : ℝ}
    (hsub : IsKnownSubtractivelyRobustlyLearnable C η α) :
    IsKnownRobustlyLearnable C η (2 * α + 4) := by
  rw [isKnownSubtractivelyRobustlyLearnable_iff] at hsub
  rcases hsub with ⟨hη0, hη1, hα, A_sub, hK_sub, nC_sub, hlearn_sub⟩
  let n₀Of : ℝ → ℝ → ℕ := fun ε δ ↦ nC_sub (ε / 8) (δ / 4)
  let n₁Of : ℝ → ℝ → ℕ := fun ε δ ↦
    max (4 * n₀Of ε δ) ⌈16 * Real.log (1 / (δ / 4))⌉₊
  let mOf : ℝ → ℝ → ℕ := fun ε δ ↦ Fintype.card (Finset (Fin (n₁Of ε δ)))
  let gridOf : ℝ → ℝ → ℕ := fun ε δ ↦ improperCellGridSize (mOf ε δ) (ε / 2)
  let n₂Of : ℝ → ℝ → ℕ := fun ε δ ↦ improperCellSampleComplexity (mOf ε δ) (ε / 2) (δ / 4)
  let A_tr : ℝ → ℝ → (k : ℕ) → Kernel (Fin k → X) (ProbabilityMeasure X) :=
    fun ε δ k ↦ truncSampleKernel (n₁Of ε δ) (fun j ↦ A_sub (ε / 8) (δ / 4) j) k
  let K₁Of : (ε δ : ℝ) →
      Kernel (Fin (n₁Of ε δ) → X) (Fin (mOf ε δ) → ProbabilityMeasure X) :=
    fun ε δ ↦ subsetEvalKernel (A_tr ε δ) (n₁Of ε δ)
  have hm_neZero : ∀ ε δ, NeZero (mOf ε δ) := fun ε δ ↦ ⟨Fintype.card_pos.ne'⟩
  let selOf : (ε δ : ℝ) → (Fin (mOf ε δ) → ProbabilityMeasure X) →
      (Fin (n₂Of ε δ) → X) → ProbabilityMeasure X := fun ε δ H S₂ ↦
    have _ := hm_neZero ε δ
    have _ := instNeZero_improperCellGridSize (mOf ε δ) (ε / 2)
    improperCellSelect (gridOf ε δ) H S₂
  have hsel_meas : ∀ ε δ, Measurable (fun q :
      (Fin (mOf ε δ) → ProbabilityMeasure X) × (Fin (n₂Of ε δ) → X) ↦ selOf ε δ q.1 q.2) :=
    fun ε δ ↦
      have _ := hm_neZero ε δ
      have _ := instNeZero_improperCellGridSize (mOf ε δ) (ε / 2)
      measurable_improperCellSelect (gridOf ε δ)
  let stageKernel : (ε δ : ℝ) →
      Kernel (Fin (n₁Of ε δ + n₂Of ε δ) → X) (ProbabilityMeasure X) :=
    fun ε δ ↦ twoStageSelectKernel (K₁Of ε δ) (selOf ε δ) (hsel_meas ε δ)
  let A : ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X) :=
    fun ε δ n ↦ prefixKernel (n₁Of ε δ + n₂Of ε δ) n (stageKernel ε δ) (A_sub ε δ n)
  have hK_tr : ∀ ε δ k, IsMarkovKernel (A_tr ε δ k) := fun ε δ k ↦ by
    have _ : ∀ j, IsMarkovKernel (A_sub (ε / 8) (δ / 4) j) := fun j ↦ hK_sub _ _ _
    exact isMarkovKernel_truncSampleKernel _ _ k
  have hK_stage : ∀ ε δ, IsMarkovKernel (stageKernel ε δ) := fun ε δ ↦ by
    have _ := hK_tr ε δ
    have _ : IsMarkovKernel (K₁Of ε δ) := isMarkovKernel_subsetEvalKernel _ _
    exact isMarkovKernel_twoStageSelectKernel (K₁Of ε δ) (selOf ε δ) (hsel_meas ε δ)
  have hK_A : ∀ ε δ n, IsMarkovKernel (A ε δ n) := fun ε δ n ↦ by
    have _ := hK_stage ε δ
    have _ := hK_sub ε δ n
    exact isMarkovKernel_prefixKernel _ _ _ _
  refine (isKnownRobustlyLearnable_iff C η (2 * α + 4)).mpr
    ⟨hC, hη0, hη1, by linarith, A, hK_A, fun ε δ ↦ n₁Of ε δ + n₂Of ε δ, ?_⟩
  intro p hp_dist ε δ hε0 hε1 hδ0 hδ1 n hn
  have _ := hK_A ε δ n
  by_cases hη_third : 1 / 3 ≤ η
  · have hge1 : 1 ≤ (2 * α + 4) * η + ε := by nlinarith
    exact learnsDist_of_one_le (A ε δ n) p p hge1 hδ0.le
  · have hη_lt : η < 1 / 3 := not_le.mp hη_third
    have _ := hm_neZero ε δ
    have _ := hK_tr ε δ
    have _ : IsMarkovKernel (K₁Of ε δ) := isMarkovKernel_subsetEvalKernel _ _
    let n₁_pos : ℕ := max (n₁Of ε δ) 1
    have hn₁_pos_r : (0 : ℝ) < (n₁_pos : ℝ) := by exact_mod_cast le_max_right (n₁Of ε δ) 1
    let gap : ℝ := min ((1 / 3 - η) / 2)
      (min (ε / (24 * (2 * α + 4))) ((1 - η) * δ / (12 * (n₁_pos : ℝ))))
    have hgap_pos : 0 < gap :=
      lt_min (by linarith)
        (lt_min (div_pos hε0 (by linarith)) (div_pos (by nlinarith) (by positivity)))
    obtain ⟨q, hqC, hq_lt⟩ := exists_probTvDist_lt_distToClass_add hC hgap_pos
    have hpq_lt : probTvDist (p : Measure X) (q : Measure X) < η + gap :=
      hq_lt.trans_le (by linarith)
    let η' : ℝ := max η (probTvDist (p : Measure X) (q : Measure X))
    have hη_le_η' : η ≤ η' := le_max_left _ _
    have hpq_le_η' : probTvDist (p : Measure X) (q : Measure X) ≤ η' := le_max_right _ _
    have hη'_nonneg : 0 ≤ η' := hη0.trans hη_le_η'
    have hη'_lt_half : η' < 1 / 2 := by
      have h1 : probTvDist (p : Measure X) (q : Measure X) < η + (1 / 3 - η) / 2 :=
        hpq_lt.trans_le (add_le_add le_rfl (min_le_left _ _))
      exact max_lt (by linarith) (by linarith)
    have hη'_diff_le : η' - η ≤ gap := by
      change max η (probTvDist (p : Measure X) (q : Measure X)) - η ≤ gap
      exact sub_le_iff_le_add'.mpr (max_le (by linarith [hgap_pos]) hpq_lt.le)
    have hstage_core : ∀ (target : ProbabilityMeasure X) (r δ₁ : ℝ)
        (hδ1_0 : 0 ≤ δ₁) (hδ1_le : δ₁ ≤ 1) (hδ_sum : δ / 4 + δ₁ + δ / 4 ≤ δ)
        (η_m : ℝ) (hηm0 : 0 ≤ η_m) (hηm1 : η_m < 1 / 2)
        (q_noise q_clean : ProbabilityMeasure X)
        (hp_mix : p = mixProb η_m hηm0 (by linarith) q_noise q_clean)
        (h_core : ∀ ⦃k : ℕ⦄, n₀Of ε δ ≤ k → LearnsDist (A_tr ε δ k) q_clean target r δ₁)
        (h_tri : r + probTvDist (target : Measure X) (p : Measure X) ≤
          ((2 * α + 4) * η + ε - ε / 2) / 2),
        LearnsDist (A ε δ n) p p ((2 * α + 4) * η + ε) δ := by
      intro target r δ₁ hδ1_0 hδ1_le hδ_sum η_m hηm0 hηm1 q_noise q_clean hp_mix h_core h_tri
      let G₁ : Set (Fin (mOf ε δ) → ProbabilityMeasure X) :=
        {H | ∃ i, probTvDist (H i : Measure X) (target : Measure X) ≤ r}
      have hG₁ : MeasurableSet G₁ := by
        have heq : G₁ = ⋃ i : Fin (mOf ε δ), Function.eval i ⁻¹'
            {s : ProbabilityMeasure X | probTvDist (s : Measure X) (target : Measure X) ≤ r} := by
          ext H; simp [G₁]
        rw [heq]
        exact MeasurableSet.iUnion fun i ↦
          (measurable_pi_apply i) (measurableSet_ball_probTvDist target r)
      have h1 : 1 - (δ / 4 + δ₁) ≤
          (K₁Of ε δ ∘ₘ (Measure.pi fun _ : Fin (n₁Of ε δ) ↦ (p : Measure X))).real G₁ := by
        have hcand := exists_candidate_good_of_mixProb hηm0 hηm1 q_noise q_clean target
          (A_tr ε δ) (r := r) (δ₀ := δ / 4) (δ₁ := δ₁) (by linarith) hδ1_0 hδ1_le
          le_rfl h_core
        simpa only [← hp_mix] using hcand
      have h2 : ∀ H ∈ G₁, 1 - δ / 4 ≤
          (Measure.pi fun _ : Fin (n₂Of ε δ) ↦ (p : Measure X)).real
            {S₂ : Fin (n₂Of ε δ) → X |
              probTvDist (selOf ε δ H S₂ : Measure X) (p : Measure X) ≤
                (2 * α + 4) * η + ε} := by
        intro H ⟨iStar, hiStar⟩
        have hconf := improperCellSelect_tvDist_confidence H p (ε := ε / 2) (δ := δ / 4)
          (by linarith) (by linarith) (by linarith) le_rfl
        refine hconf.trans (measureReal_mono fun S₂ hS₂ ↦ ?_)
        have htri_H : probTvDist (H iStar : Measure X) (p : Measure X) ≤
            r + probTvDist (target : Measure X) (p : Measure X) :=
          (probTvDist_triangle (H iStar : Measure X) (target : Measure X) (p : Measure X)).trans
            (add_le_add hiStar le_rfl)
        have hsel_le : probTvDist (selOf ε δ H S₂ : Measure X) (p : Measure X) ≤
            2 * probTvDist (H iStar : Measure X) (p : Measure X) + ε / 2 := hS₂ iStar
        change probTvDist (selOf ε δ H S₂ : Measure X) (p : Measure X) ≤ (2 * α + 4) * η + ε
        linarith
      have hstage := learnsDist_twoStageSelectKernel (K₁Of ε δ) (selOf ε δ) (hsel_meas ε δ)
        p p (ε := (2 * α + 4) * η + ε) (δ₁ := δ / 4 + δ₁) (δ₂ := δ / 4)
        (by linarith) (by linarith) G₁ hG₁ h1 h2
      have _ := hK_stage ε δ
      have hstage' : LearnsDist (stageKernel ε δ) p p ((2 * α + 4) * η + ε) δ :=
        hstage.mono le_rfl hδ_sum
      exact learnsDist_prefixKernel hn (stageKernel ε δ) (A_sub ε δ n) p p _ δ hstage'
    have hn₀_le_n₁ : n₀Of ε δ ≤ n₁Of ε δ := by
      calc n₀Of ε δ ≤ 4 * n₀Of ε δ := by omega
        _ ≤ n₁Of ε δ := le_max_left _ _
    rcases hη'_nonneg.eq_or_lt with hη'_zero | hη'_pos
    · have hη'_eq0 : η' = 0 := hη'_zero.symm
      have hpq0 : probTvDist (p : Measure X) (q : Measure X) ≤ 0 := by linarith
      obtain ⟨q₁, _, _, hp_eq, hq_eq⟩ :=
        exists_commonCore_of_probTvDist_le le_rfl zero_lt_one hpq0
      have hp_eq_q : p = q := by
        rw [hp_eq, hq_eq]
        apply ProbabilityMeasure.toMeasure_injective
        simp
      have hpC : p ∈ C := hp_eq_q ▸ hqC
      have hp_mix_mem : ∃ q' : ProbabilityMeasure X, mixProb η hη0 hη1 q' p ∈ C :=
        ⟨p, by simpa using hpC⟩
      have h_core : ∀ ⦃k : ℕ⦄, n₀Of ε δ ≤ k →
          LearnsDist (A_tr ε δ k) p p (α * η + ε / 8) (δ / 4) := by
        intro k hk
        by_cases hk_le : k ≤ n₁Of ε δ
        · simp only [A_tr, truncSampleKernel, hk_le, ↓reduceIte]
          exact hlearn_sub p hp_mix_mem (by linarith) (by linarith) (by linarith)
            (by linarith) hk
        · have hn₁_lt_k : n₁Of ε δ < k := Nat.lt_of_not_ge hk_le
          simp only [A_tr, truncSampleKernel, hk_le, ↓reduceIte]
          have hsub_n1 := hlearn_sub p hp_mix_mem (by linarith) (by linarith) (by linarith)
            (by linarith) hn₀_le_n₁
          exact learnsDist_prefixKernel hn₁_lt_k.le _ (A_sub (ε / 8) (δ / 4) k) p p _ _ hsub_n1
      refine hstage_core p (α * η + ε / 8) (δ / 4) (by linarith) (by linarith) (by linarith)
        0 le_rfl (by norm_num) p p (mixProb_self 0 le_rfl zero_le_one p).symm h_core ?_
      have hη_eq0 : η = 0 := by linarith
      rw [hη_eq0, probTvDist_self, add_zero, mul_zero, mul_zero, zero_add, zero_add]
      linarith
    · have hη'_lt_one : η' < 1 := by linarith
      obtain ⟨q₁, q₂, q₃, hp_eq, hq_eq⟩ :=
        exists_commonCore_of_probTvDist_le hη'_pos.le hη'_lt_one hpq_le_η'
      let γ : ℝ := (η' - η) / (1 - η)
      have h1η_pos : 0 < 1 - η := by linarith
      have hγ0 : 0 ≤ γ := div_nonneg (sub_nonneg.mpr hη_le_η') h1η_pos.le
      have hγ1 : γ ≤ 1 := (div_le_one h1η_pos).mpr (by linarith)
      let q₁' : ProbabilityMeasure X := mixProb γ hγ0 hγ1 q₃ q₁
      have hq_mix : mixProb η hη0 hη1 q₃ q₁' = q := by
        rw [hq_eq]
        apply ProbabilityMeasure.toMeasure_injective
        have hc3 : η + (1 - η) * γ = η' := by
          simp only [γ]
          field_simp [h1η_pos.ne']
          ring
        have hc1 : (1 - η) * (1 - γ) = 1 - η' := by
          simp only [γ]
          field_simp [h1η_pos.ne']
          ring
        have h1η_nonneg : 0 ≤ 1 - η := h1η_pos.le
        have h1γ_nonneg : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
        rw [toMeasure_mixProb, toMeasure_mixProb, toMeasure_mixProb, smul_add, smul_smul,
          smul_smul, ← ENNReal.ofReal_mul h1η_nonneg, ← ENNReal.ofReal_mul h1η_nonneg,
          ← add_assoc, ← add_smul, ← ENNReal.ofReal_add hη0 (mul_nonneg h1η_nonneg hγ0), hc3, hc1]
      have hq₁'_mix : ∃ q' : ProbabilityMeasure X, mixProb η hη0 hη1 q' q₁' ∈ C :=
        ⟨q₃, hq_mix ▸ hqC⟩
      have htv_q1 : probTvDist (q₁ : Measure X) (q₁' : Measure X) ≤ γ := by
        rw [probTvDist_comm]
        exact probTvDist_mixProb_right_le hγ0 hγ1 q₃ q₁
      have hγ_le_gap : γ ≤ δ / (12 * (n₁_pos : ℝ)) := by
        have hgap_bd : gap ≤ (1 - η) * δ / (12 * (n₁_pos : ℝ)) :=
          (min_le_right _ _).trans (min_le_right _ _)
        have hdiff_bd : η' - η ≤ (1 - η) * δ / (12 * (n₁_pos : ℝ)) := hη'_diff_le.trans hgap_bd
        rw [show γ = (η' - η) / (1 - η) from rfl, div_le_iff₀ h1η_pos]
        linarith [show (1 - η) * δ / (12 * (n₁_pos : ℝ)) =
          δ / (12 * (n₁_pos : ℝ)) * (1 - η) by ring]
      have h_pi_tv : ∀ k : ℕ, k ≤ n₁Of ε δ →
          probTvDist (Measure.pi fun _ : Fin k ↦ (q₁ : Measure X))
            (Measure.pi fun _ : Fin k ↦ (q₁' : Measure X)) ≤ δ / 12 := by
        intro k hk_le
        have hsum := probTvDist_pi_le_sum (q₁ : Measure X) (q₁' : Measure X) k
        have hk_r : (k : ℝ) ≤ (n₁_pos : ℝ) := by
          exact_mod_cast hk_le.trans (le_max_left (n₁Of ε δ) 1)
        have h1 : (k : ℝ) * probTvDist (q₁ : Measure X) (q₁' : Measure X) ≤ (n₁_pos : ℝ) * γ := by
          exact mul_le_mul hk_r htv_q1 (probTvDist_nonneg _ _) (by positivity)
        have h2 : (n₁_pos : ℝ) * γ ≤ (n₁_pos : ℝ) * (δ / (12 * (n₁_pos : ℝ))) :=
          mul_le_mul_of_nonneg_left hγ_le_gap (by positivity)
        have h3 : (n₁_pos : ℝ) * (δ / (12 * (n₁_pos : ℝ))) = δ / 12 := by
          field_simp [hn₁_pos_r.ne']
        exact hsum.trans (h1.trans (h2.trans_eq h3))
      have h_core : ∀ ⦃k : ℕ⦄, n₀Of ε δ ≤ k →
          LearnsDist (A_tr ε δ k) q₁ q₁' (α * η + ε / 8) (δ / 3) := by
        intro k hk
        have _ : ∀ j, IsMarkovKernel (A_sub (ε / 8) (δ / 4) j) := fun j ↦ hK_sub _ _ _
        by_cases hk_le : k ≤ n₁Of ε δ
        · simp only [A_tr, truncSampleKernel, hk_le, ↓reduceIte]
          have hsub_k := hlearn_sub q₁' hq₁'_mix (by linarith) (by linarith) (by linarith)
            (by linarith) hk
          have htr := learnsDist_transfer_pi_measure (A_sub (ε / 8) (δ / 4) k) q₁ q₁' q₁'
            (h_pi_tv k hk_le) hsub_k
          exact htr.mono le_rfl (by linarith)
        · have hn₁_lt_k : n₁Of ε δ < k := Nat.lt_of_not_ge hk_le
          simp only [A_tr, truncSampleKernel, hk_le, ↓reduceIte]
          have hsub_n1 := hlearn_sub q₁' hq₁'_mix (by linarith) (by linarith) (by linarith)
            (by linarith) hn₀_le_n₁
          have htr := learnsDist_transfer_pi_measure (A_sub (ε / 8) (δ / 4) (n₁Of ε δ))
            q₁ q₁' q₁' (h_pi_tv (n₁Of ε δ) le_rfl) hsub_n1
          exact learnsDist_prefixKernel hn₁_lt_k.le _ (A_sub (ε / 8) (δ / 4) k)
            q₁ q₁' _ _ (htr.mono le_rfl (by linarith))
      refine hstage_core q₁' (α * η + ε / 8) (δ / 3) (by linarith) (by linarith) (by linarith)
        η' hη'_pos.le hη'_lt_half q₂ q₁ hp_eq h_core ?_
      have hq₁p : probTvDist (q₁ : Measure X) (p : Measure X) ≤ η' := by
        rw [hp_eq, probTvDist_comm]
        exact probTvDist_mixProb_right_le hη'_pos.le hη'_lt_one.le q₂ q₁
      have hq₁'p : probTvDist (q₁' : Measure X) (p : Measure X) ≤ γ + η' := by
        have htri := probTvDist_triangle (q₁' : Measure X) (q₁ : Measure X) (p : Measure X)
        rw [probTvDist_comm (q₁' : Measure X) (q₁ : Measure X)] at htri
        linarith
      have hdiff_eps : η' - η ≤ ε / 96 := by
        have h1 : gap ≤ ε / (24 * (2 * α + 4)) := (min_le_right _ _).trans (min_le_left _ _)
        have h2 : ε / (24 * (2 * α + 4)) ≤ ε / 96 := by
          exact div_le_div_of_nonneg_left hε0.le (by positivity) (by linarith)
        exact hη'_diff_le.trans (h1.trans h2)
      have hγ_eps : γ ≤ ε / 64 := by
        have h23 : (2 / 3 : ℝ) * γ ≤ (1 - η) * γ := by nlinarith
        have h1γ : (1 - η) * γ = η' - η := by
          simp only [γ]
          field_simp [h1η_pos.ne']
        linarith
      linarith

end KnownCorruptionGeneral

end Papers.arxiv_2406_17814

end
