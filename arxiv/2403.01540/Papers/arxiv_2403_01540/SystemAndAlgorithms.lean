/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Viktoria
   Fodor, "A Hierarchical Federated Learning Approach for the Internet of Things",
   arXiv:2403.01540 (v1), https://arxiv.org/abs/2403.01540. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_01540/README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Probability.StochasticApproximation.VarianceReduction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Hierarchical Federated Learning System, QSGD Quantization, and Algorithms

Formalizes the two-tier hierarchical federated learning system model, datasets, local and global
loss objectives, quantization and stochastic gradient assumptions, concrete QSGD quantizer `Q^s`,
and the `QHetFed` and `Hier-Local-QSGD` algorithms from `arXiv:2403.01540v1`.

## Main declarations

* `Papers.arxiv_2403_01540.totalDevices`, `Papers.arxiv_2403_01540.totalSamples`,
  `Papers.arxiv_2403_01540.localLoss`, `Papers.arxiv_2403_01540.localGrad`,
  `Papers.arxiv_2403_01540.globalLoss`, `Papers.arxiv_2403_01540.globalGrad`:
  hierarchical `C`-cluster, `N_l`-device system with local datasets `D_n^l` and global loss `F`.
* `Papers.arxiv_2403_01540.IsUnbiasedQuantizer`, `Papers.arxiv_2403_01540.qsgdMeasure`,
  `Papers.arxiv_2403_01540.qsgdQuantizer`, `Papers.arxiv_2403_01540.qsgdVarianceBound`,
  `Papers.arxiv_2403_01540.isUnbiasedQuantizer_qsgd`:
  unbiased variance-bounded quantizers and the explicit `s`-level QSGD operator `Q^s`.
* `Papers.arxiv_2403_01540.IsUnbiasedStochGrad`, `Papers.arxiv_2403_01540.miniBatchGrad`,
  `Papers.arxiv_2403_01540.isUnbiasedStochGrad_miniBatchGrad`,
  `Papers.arxiv_2403_01540.dataHeterogeneity`, `Papers.arxiv_2403_01540.HasHeterogeneityBound`,
  `Papers.arxiv_2403_01540.pl_const_le_smoothness`:
  mini-batch stochastic gradient variance bound, data heterogeneity metric `G^2`, and PL bound.
* `Papers.arxiv_2403_01540.qhetFedRound`, `Papers.arxiv_2403_01540.qhetFedIter`,
  `Papers.arxiv_2403_01540.hierLocalRound`, `Papers.arxiv_2403_01540.hierLocalIter`:
  one-round and `T`-round trajectories of `QHetFed` and `Hier-Local-QSGD`.

## Source correspondence

From `IEEEIoTJournal_QHetFed.tex`:

* `\label{localloss}`, `\label{globalopt}`: `localLoss`, `globalLoss`,
  `localGrad`, `globalGrad`, `hasLipschitzGrad_localLoss`, `hasLipschitzGrad_globalLoss`.
* Section II-A (`Assumption 1`, `Example for Quantizer`, `Algorithm 1`, `\label{localgrad}`–
  `\label{globalgrad}`): `IsUnbiasedQuantizer`, `qsgdQuantizer`, `isUnbiasedQuantizer_qsgd`,
  `qhetFedIntraTraj`, `qhetFedLocalTraj`, `qhetFedClusterModel`, `qhetFedRound`, `qhetFedIter`.
* Section II-B (`Definition 1`, `Assumption 2`, `Assumption 3`, `Assumption 4`):
  `dataHeterogeneity`, `HasHeterogeneityBound`, `IsUnbiasedStochGrad`,
  `TauCeti.IsPolyakLojasiewicz`, `pl_const_le_smoothness`.
* Section III (`Algorithm 2`): `hierLocalClusterTraj`, `hierLocalRound`, `hierLocalIter`.

## Formalization Notes

* Algorithm 2 line 592 prints `\frac{1}{N_l}` outside the outer sum over `l` in the cloud
  aggregation step; the intended `\frac{1}{N}` factor matching Eq. (10) is used in
  `hierLocalRound`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_01540

/-! ### Hierarchical network topology, datasets, and loss objectives -/

section SystemModel

/-- Total number of edge-connected devices `N = ∑ l, N_l` across `C` clusters. -/
def totalDevices {C : ℕ} (N : Fin C → ℕ) : ℕ :=
  ∑ l : Fin C, N l

/-- Definitional expansion of `totalDevices`. -/
theorem totalDevices_def {C : ℕ} (N : Fin C → ℕ) :
    totalDevices N = ∑ l : Fin C, N l := rfl

/-- Total devices across `0` clusters is `0`. -/
@[simp, grind =]
theorem totalDevices_zero (N : Fin 0 → ℕ) : totalDevices N = 0 := by
  simp [totalDevices_def]

/-- Total device count is positive when there is at least one cluster and every cluster is
nonempty. -/
theorem totalDevices_pos {C : ℕ} {N : Fin C → ℕ} (hC : 0 < C) (hN : ∀ l, 0 < N l) :
    0 < totalDevices N := by
  rw [totalDevices_def]
  exact Finset.sum_pos (fun l _ ↦ hN l) ⟨⟨0, hC⟩, Finset.mem_univ _⟩

/-- Every cluster size is bounded above by the total number of devices. -/
theorem le_totalDevices {C : ℕ} (N : Fin C → ℕ) (l : Fin C) :
    N l ≤ totalDevices N := by
  rw [totalDevices_def]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)

/-- Total number of data samples `∑ l, ∑ n, |D_n^l|` across all devices in all clusters. -/
def totalSamples {C : ℕ} {N : Fin C → ℕ} {Ξ : Type*}
    (dataset : ∀ l : Fin C, Fin (N l) → Finset Ξ) : ℕ :=
  ∑ l : Fin C, ∑ n : Fin (N l), #(dataset l n)

/-- Definitional expansion of `totalSamples`. -/
theorem totalSamples_def {C : ℕ} {N : Fin C → ℕ} {Ξ : Type*}
    (dataset : ∀ l : Fin C, Fin (N l) → Finset Ξ) :
    totalSamples dataset = ∑ l : Fin C, ∑ n : Fin (N l), #(dataset l n) := rfl

/-- Total sample count is positive when there is at least one nonempty cluster of nonempty
datasets. -/
theorem totalSamples_pos {C : ℕ} {N : Fin C → ℕ} {Ξ : Type*}
    {dataset : ∀ l : Fin C, Fin (N l) → Finset Ξ}
    (hC : 0 < C) (hN : ∀ l, 0 < N l) (hD : ∀ l n, (dataset l n).Nonempty) :
    0 < totalSamples dataset := by
  rw [totalSamples_def]
  refine Finset.sum_pos (fun l _ ↦ ?_) ⟨⟨0, hC⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun n _ ↦ (hD l n).card_pos) ⟨⟨0, hN l⟩, Finset.mem_univ _⟩

/-- Local empirical loss `F_n^l(w) = (1 / D_n^l) ∑_{ξ ∈ D_n^l} ℓ(w, ξ)` on dataset `D_n^l`. -/
def localLoss {d : ℕ} {Ξ : Type*}
    (sampleLoss : EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (dataset : Finset Ξ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (#dataset : ℝ)⁻¹ * ∑ ξ ∈ dataset, sampleLoss w ξ

/-- Definitional expansion of `localLoss`. -/
theorem localLoss_def {d : ℕ} {Ξ : Type*}
    (sampleLoss : EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (dataset : Finset Ξ) (w : EuclideanSpace ℝ (Fin d)) :
    localLoss sampleLoss dataset w = (#dataset : ℝ)⁻¹ * ∑ ξ ∈ dataset, sampleLoss w ξ := rfl

/-- Over the empty dataset, `localLoss` evaluates to `0`. -/
@[simp, grind =]
theorem localLoss_empty {d : ℕ} {Ξ : Type*}
    (sampleLoss : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    localLoss sampleLoss ∅ w = 0 := by
  simp [localLoss_def]

/-- Exact local gradient `∇F_n^l(w) = (1 / D_n^l) ∑_{ξ ∈ D_n^l} ∇_w ℓ(w, ξ)`. -/
def localGrad {d : ℕ} {Ξ : Type*}
    (sampleGrad : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (dataset : Finset Ξ) (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (#dataset : ℝ)⁻¹ • ∑ ξ ∈ dataset, sampleGrad w ξ

/-- Definitional expansion of `localGrad`. -/
theorem localGrad_def {d : ℕ} {Ξ : Type*}
    (sampleGrad : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (dataset : Finset Ξ) (w : EuclideanSpace ℝ (Fin d)) :
    localGrad sampleGrad dataset w = (#dataset : ℝ)⁻¹ • ∑ ξ ∈ dataset, sampleGrad w ξ := rfl

/-- Over the empty dataset, `localGrad` evaluates to `0`. -/
@[simp, grind =]
theorem localGrad_empty {d : ℕ} {Ξ : Type*}
    (sampleGrad : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    localGrad sampleGrad ∅ w = 0 := by
  simp [localGrad_def]

/-- Global dataset-weighted loss `F(w) = (∑_{l,n} D_n^l)⁻¹ ∑_{l,n} D_n^l F_n^l(w)`. -/
def globalLoss {d C : ℕ} {N : Fin C → ℕ} {Ξ : Type*}
    (sampleLoss : EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (dataset : ∀ l : Fin C, Fin (N l) → Finset Ξ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (totalSamples dataset : ℝ)⁻¹ *
    ∑ l : Fin C, ∑ n : Fin (N l),
      (#(dataset l n) : ℝ) * localLoss sampleLoss (dataset l n) w

/-- Definitional expansion of `globalLoss`. -/
theorem globalLoss_def {d C : ℕ} {N : Fin C → ℕ} {Ξ : Type*}
    (sampleLoss : EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (dataset : ∀ l : Fin C, Fin (N l) → Finset Ξ)
    (w : EuclideanSpace ℝ (Fin d)) :
    globalLoss sampleLoss dataset w =
      (totalSamples dataset : ℝ)⁻¹ *
        ∑ l : Fin C, ∑ n : Fin (N l),
          (#(dataset l n) : ℝ) * localLoss sampleLoss (dataset l n) w := rfl

/-- Exact global gradient `∇F(w) = (∑_{l,n} D_n^l)⁻¹ ∑_{l,n} D_n^l ∇F_n^l(w)`. -/
def globalGrad {d C : ℕ} {N : Fin C → ℕ} {Ξ : Type*}
    (sampleGrad : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (dataset : ∀ l : Fin C, Fin (N l) → Finset Ξ)
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (totalSamples dataset : ℝ)⁻¹ •
    ∑ l : Fin C, ∑ n : Fin (N l),
      (#(dataset l n) : ℝ) • localGrad sampleGrad (dataset l n) w

/-- Definitional expansion of `globalGrad`. -/
theorem globalGrad_def {d C : ℕ} {N : Fin C → ℕ} {Ξ : Type*}
    (sampleGrad : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (dataset : ∀ l : Fin C, Fin (N l) → Finset Ξ)
    (w : EuclideanSpace ℝ (Fin d)) :
    globalGrad sampleGrad dataset w =
      (totalSamples dataset : ℝ)⁻¹ •
        ∑ l : Fin C, ∑ n : Fin (N l),
          (#(dataset l n) : ℝ) • localGrad sampleGrad (dataset l n) w := rfl

/-- When all local datasets share the same positive cardinality `D₀`, the global loss reduces to
the unweighted mean `(1 / N) ∑_{l,n} F_n^l(w)` across all `N` devices. -/
theorem globalLoss_eq_inv_totalDevices_sum {d C : ℕ} {N : Fin C → ℕ} {Ξ : Type*}
    {sampleLoss : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {dataset : ∀ l : Fin C, Fin (N l) → Finset Ξ} {D₀ : ℕ} (hD₀ : 0 < D₀)
    (hcard : ∀ l n, #(dataset l n) = D₀) (w : EuclideanSpace ℝ (Fin d)) :
    globalLoss sampleLoss dataset w =
      (totalDevices N : ℝ)⁻¹ *
        ∑ l : Fin C, ∑ n : Fin (N l), localLoss sampleLoss (dataset l n) w := by
  have htot : totalSamples dataset = D₀ * totalDevices N := by
    rw [totalSamples_def, totalDevices_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [hcard, mul_comm]
  have hD0_ne : (D₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD₀.ne'
  rw [globalLoss_def, htot]
  have hsum :
      ∑ l : Fin C, ∑ n : Fin (N l),
        (#(dataset l n) : ℝ) * localLoss sampleLoss (dataset l n) w =
      (D₀ : ℝ) * ∑ l : Fin C, ∑ n : Fin (N l), localLoss sampleLoss (dataset l n) w := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [hcard l n]
  rw [hsum, Nat.cast_mul, mul_inv, mul_comm (D₀ : ℝ)⁻¹]
  calc ((totalDevices N : ℝ)⁻¹ * (D₀ : ℝ)⁻¹) *
        ((D₀ : ℝ) * ∑ l : Fin C, ∑ n : Fin (N l), localLoss sampleLoss (dataset l n) w)
      = (totalDevices N : ℝ)⁻¹ * (((D₀ : ℝ)⁻¹ * (D₀ : ℝ)) *
          ∑ l : Fin C, ∑ n : Fin (N l), localLoss sampleLoss (dataset l n) w) := by ring
    _ = (totalDevices N : ℝ)⁻¹ *
          ∑ l : Fin C, ∑ n : Fin (N l), localLoss sampleLoss (dataset l n) w := by
        rw [inv_mul_cancel₀ hD0_ne, one_mul]

/-- When all local datasets share the same positive cardinality `D₀`, the global gradient reduces to
the unweighted mean `(1 / N) ∑_{l,n} ∇F_n^l(w)` across all `N` devices. -/
theorem globalGrad_eq_inv_totalDevices_sum {d C : ℕ} {N : Fin C → ℕ} {Ξ : Type*}
    {sampleGrad : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {dataset : ∀ l : Fin C, Fin (N l) → Finset Ξ} {D₀ : ℕ} (hD₀ : 0 < D₀)
    (hcard : ∀ l n, #(dataset l n) = D₀) (w : EuclideanSpace ℝ (Fin d)) :
    globalGrad sampleGrad dataset w =
      (totalDevices N : ℝ)⁻¹ •
        ∑ l : Fin C, ∑ n : Fin (N l), localGrad sampleGrad (dataset l n) w := by
  have htot : totalSamples dataset = D₀ * totalDevices N := by
    rw [totalSamples_def, totalDevices_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [hcard, mul_comm]
  have hD0_ne : (D₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD₀.ne'
  rw [globalGrad_def, htot]
  have hsum :
      ∑ l : Fin C, ∑ n : Fin (N l),
        (#(dataset l n) : ℝ) • localGrad sampleGrad (dataset l n) w =
      (D₀ : ℝ) • ∑ l : Fin C, ∑ n : Fin (N l), localGrad sampleGrad (dataset l n) w := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [hcard l n]
  rw [hsum, Nat.cast_mul, mul_inv, mul_comm (D₀ : ℝ)⁻¹, smul_smul, mul_assoc,
    inv_mul_cancel₀ hD0_ne, mul_one]

private lemma hasFDerivAt_to_piLp {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {f' : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hf : HasFDerivAt f f' x) :
    @HasFDerivAt ℝ _ (EuclideanSpace ℝ (Fin d))
      (PiLp.normedAddCommGroup 2 (fun _ ↦ ℝ)).toAddCommGroup
      (PiLp.normedSpace 2 ℝ (fun _ ↦ ℝ)).toModule _
      ℝ _ _ _ f f' x := by
  rw [hasFDerivAt_iff_tendsto] at hf ⊢
  exact hf

private lemma hasFDerivAt_of_piLp {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {f' : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hf : @HasFDerivAt ℝ _ (EuclideanSpace ℝ (Fin d))
      (PiLp.normedAddCommGroup 2 (fun _ ↦ ℝ)).toAddCommGroup
      (PiLp.normedSpace 2 ℝ (fun _ ↦ ℝ)).toModule _
      ℝ _ _ _ f f' x) :
    HasFDerivAt f f' x := by
  rw [hasFDerivAt_iff_tendsto] at hf ⊢
  exact hf

/-- Local empirical loss inherits `L`-Lipschitz gradient smoothness from sample-wise `L`-smoothness
on any nonempty dataset. -/
theorem hasLipschitzGrad_localLoss {d : ℕ} {Ξ : Type*} {L : ℝ}
    {sampleLoss : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {sampleGrad : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {dataset : Finset Ξ} (hD : dataset.Nonempty)
    (hsmooth : ∀ ξ ∈ dataset,
      TauCeti.HasLipschitzGrad L (fun w ↦ sampleLoss w ξ) (fun w ↦ sampleGrad w ξ)) :
    TauCeti.HasLipschitzGrad L (localLoss sampleLoss dataset) (localGrad sampleGrad dataset) := by
  obtain ⟨ξ₀, hξ₀⟩ := id hD
  have hL : 0 ≤ L := (hsmooth ξ₀ hξ₀).nonneg
  refine TauCeti.hasLipschitzGrad_iff.mpr ⟨hL, fun w ↦ ?_, fun w₁ w₂ ↦ ?_⟩
  · have hsum := HasFDerivAt.fun_sum fun ξ hξ ↦ hasFDerivAt_to_piLp ((hsmooth ξ hξ).hasFDerivAt w)
    have hmul := hasFDerivAt_of_piLp (hsum.const_smul (#dataset : ℝ)⁻¹)
    have hlin : innerSL ℝ (localGrad sampleGrad dataset w) =
        (#dataset : ℝ)⁻¹ • ∑ ξ ∈ dataset, innerSL ℝ (sampleGrad w ξ) := by
      simp only [localGrad_def, map_smul, map_sum]
    have hfn : ((#dataset : ℝ)⁻¹ • fun x ↦ ∑ ξ ∈ dataset, sampleLoss x ξ) =
        localLoss sampleLoss dataset := by
      ext x
      simp [localLoss_def]
    rw [hlin, ← hfn]
    exact hmul
  · rw [localGrad_def, localGrad_def, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), ← Finset.sum_sub_distrib]
    calc (#dataset : ℝ)⁻¹ * ‖∑ ξ ∈ dataset, (sampleGrad w₁ ξ - sampleGrad w₂ ξ)‖
        ≤ (#dataset : ℝ)⁻¹ * ∑ ξ ∈ dataset, ‖sampleGrad w₁ ξ - sampleGrad w₂ ξ‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ (#dataset : ℝ)⁻¹ * ∑ _ξ ∈ dataset, L * ‖w₁ - w₂‖ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun ξ hξ ↦ (hsmooth ξ hξ).lipschitz w₁ w₂)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = L * ‖w₁ - w₂‖ := by
          have hcard : (#dataset : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.Nonempty.card_ne_zero hD)
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- Global dataset-weighted loss inherits `L`-Lipschitz gradient smoothness when each local loss is
`L`-smooth and at least one sample exists. -/
theorem hasLipschitzGrad_globalLoss {d C : ℕ} {N : Fin C → ℕ} {Ξ : Type*} {L : ℝ}
    {sampleLoss : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {sampleGrad : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {dataset : ∀ l : Fin C, Fin (N l) → Finset Ξ}
    (hpos : 0 < totalSamples dataset)
    (hloc : ∀ l n, TauCeti.HasLipschitzGrad L
      (localLoss sampleLoss (dataset l n)) (localGrad sampleGrad (dataset l n))) :
    TauCeti.HasLipschitzGrad L
      (globalLoss sampleLoss dataset) (globalGrad sampleGrad dataset) := by
  have hL : 0 ≤ L := by
    have hne : ∃ l n, 0 < #(dataset l n) := by
      by_contra hno
      push Not at hno
      have h0 : totalSamples dataset = 0 := by
        rw [totalSamples_def]
        exact Finset.sum_eq_zero fun l _ ↦
          Finset.sum_eq_zero fun n _ ↦ Nat.eq_zero_of_le_zero (hno l n)
      omega
    obtain ⟨l, n, _⟩ := hne
    exact (hloc l n).nonneg
  refine TauCeti.hasLipschitzGrad_iff.mpr ⟨hL, fun w ↦ ?_, fun w₁ w₂ ↦ ?_⟩
  · have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun l _ ↦
      HasFDerivAt.fun_sum (u := Finset.univ) fun n _ ↦
        (hasFDerivAt_to_piLp ((hloc l n).hasFDerivAt w)).const_smul (#(dataset l n) : ℝ)
    have hmul := hasFDerivAt_of_piLp (hsum.const_smul (totalSamples dataset : ℝ)⁻¹)
    have hlin : innerSL ℝ (globalGrad sampleGrad dataset w) =
        (totalSamples dataset : ℝ)⁻¹ •
          ∑ l : Fin C, ∑ n : Fin (N l),
            (#(dataset l n) : ℝ) • innerSL ℝ (localGrad sampleGrad (dataset l n) w) := by
      simp only [globalGrad_def, map_smul, map_sum]
    have hfn : ((totalSamples dataset : ℝ)⁻¹ • fun x ↦ ∑ l : Fin C, ∑ n : Fin (N l),
        (#(dataset l n) : ℝ) • localLoss sampleLoss (dataset l n) x) =
        globalLoss sampleLoss dataset := by
      ext x
      simp [globalLoss_def]
    rw [hlin, ← hfn]
    exact hmul
  · rw [globalGrad_def, globalGrad_def, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), ← Finset.sum_sub_distrib]
    have htri :
        ‖∑ l : Fin C,
          (∑ n : Fin (N l), (#(dataset l n) : ℝ) • localGrad sampleGrad (dataset l n) w₁ -
           ∑ n : Fin (N l), (#(dataset l n) : ℝ) • localGrad sampleGrad (dataset l n) w₂)‖ ≤
        ∑ l : Fin C, ∑ n : Fin (N l), (#(dataset l n) : ℝ) * (L * ‖w₁ - w₂‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left ((hloc l n).lipschitz w₁ w₂) (Nat.cast_nonneg _)
    calc (totalSamples dataset : ℝ)⁻¹ * _
        ≤ (totalSamples dataset : ℝ)⁻¹ *
            ∑ l : Fin C, ∑ n : Fin (N l), (#(dataset l n) : ℝ) * (L * ‖w₁ - w₂‖) :=
          mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = L * ‖w₁ - w₂‖ := by
          have htot_ne : (totalSamples dataset : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
          have hsum_eq :
              (∑ l : Fin C, ∑ n : Fin (N l), (#(dataset l n) : ℝ) * (L * ‖w₁ - w₂‖)) =
              (totalSamples dataset : ℝ) * (L * ‖w₁ - w₂‖) := by
            rw [totalSamples_def, Nat.cast_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Nat.cast_sum, Finset.sum_mul]
          rw [hsum_eq, ← mul_assoc, inv_mul_cancel₀ htot_ne, one_mul]

end SystemModel

/-! ### Stochastic quantizers and the concrete `s`-level QSGD operator `Q^s` -/

section Quantization

/-- Assumption 1 (Unbiased Quantization): `E[Q(x) | x] = x` and
`E[‖Q(x) - x‖^2 | x] ≤ q * ‖x‖^2` for all `x ∈ ℝ^d` with `q ≥ 0`. -/
def IsUnbiasedQuantizer {d : ℕ} {ΩQ : Type*} [MeasurableSpace ΩQ]
    (PQ : Measure ΩQ)
    (Q : EuclideanSpace ℝ (Fin d) → ΩQ → EuclideanSpace ℝ (Fin d))
    (q : ℝ) : Prop :=
  0 ≤ q ∧
  StronglyMeasurable (Function.uncurry Q) ∧
  (∀ x, Integrable (Q x) PQ) ∧
  (∀ x, Integrable (fun u ↦ ‖Q x u - x‖ ^ 2) PQ) ∧
  (∀ x, ∫ u, Q x u ∂PQ = x) ∧
  (∀ x, ∫ u, ‖Q x u - x‖ ^ 2 ∂PQ ≤ q * ‖x‖ ^ 2)

/-- Product uniform probability measure on `[0, 1]^d` driving the randomized QSGD quantizer. -/
def qsgdMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Definitional expansion of `qsgdMeasure`. -/
theorem qsgdMeasure_def (d : ℕ) :
    qsgdMeasure d = Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) 1) := rfl

private lemma isProbabilityMeasure_unitIcc :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

/-- `qsgdMeasure d` is a probability measure on `Fin d → ℝ`. -/
instance instIsProbabilityMeasureQsgdMeasure (d : ℕ) : IsProbabilityMeasure (qsgdMeasure d) := by
  let _inst : ∀ _ : Fin d, IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    fun _ ↦ isProbabilityMeasure_unitIcc
  rw [qsgdMeasure_def]
  infer_instance

/-- Lower quantization grid index `l ∈ {0, ..., s - 1}` for normalized magnitude `a ∈ [0, 1]`. -/
def qsgdLevel (s : ℕ) (a : ℝ) : ℕ :=
  min (Nat.floor ((s : ℝ) * a)) (s - 1)

/-- Definitional expansion of `qsgdLevel`. -/
theorem qsgdLevel_def (s : ℕ) (a : ℝ) :
    qsgdLevel s a = min (Nat.floor ((s : ℝ) * a)) (s - 1) := rfl

/-- Upper-grid rounding probability `v(a, s) = a * s - l` for normalized magnitude `a`. -/
def qsgdProb (s : ℕ) (a : ℝ) : ℝ :=
  a * (s : ℝ) - (qsgdLevel s a : ℝ)

/-- Definitional expansion of `qsgdProb`. -/
theorem qsgdProb_def (s : ℕ) (a : ℝ) :
    qsgdProb s a = a * (s : ℝ) - (qsgdLevel s a : ℝ) := rfl

private lemma qsgdProb_mem_Icc {s : ℕ} (hs : 1 ≤ s) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    0 ≤ qsgdProb s a ∧ qsgdProb s a ≤ 1 := by
  rw [qsgdProb_def, qsgdLevel_def]
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hsa0 : 0 ≤ (s : ℝ) * a := mul_nonneg hs_pos.le ha0
  rcases eq_or_lt_of_le ha1 with rfl | hlt
  · have hfl : Nat.floor ((s : ℝ) * 1) = s := by rw [mul_one, Nat.floor_natCast]
    rw [hfl, min_eq_right (Nat.sub_le s 1), one_mul]
    have hcast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by simp [hs]
    rw [hcast]
    exact ⟨by linarith, by linarith⟩
  · have hsa_lt : (s : ℝ) * a < s := by nlinarith
    have hfl_lt : Nat.floor ((s : ℝ) * a) < s := (Nat.floor_lt hsa0).mpr hsa_lt
    have hfl_le : Nat.floor ((s : ℝ) * a) ≤ s - 1 := Nat.le_pred_of_lt hfl_lt
    rw [min_eq_left hfl_le]
    have h1 : (Nat.floor ((s : ℝ) * a) : ℝ) ≤ (s : ℝ) * a := Nat.floor_le hsa0
    have h2 : (s : ℝ) * a < (Nat.floor ((s : ℝ) * a) : ℝ) + 1 := by
      simpa only [Nat.cast_succ] using Nat.lt_succ_floor ((s : ℝ) * a)
    rw [mul_comm a (s : ℝ)]
    exact ⟨by linarith, by linarith⟩

/-- Coordinate-wise randomized QSGD output for `x ∈ ℝ^d`, quantization levels `s`, and uniform
draw `u : Fin d → ℝ`. -/
def qsgdCoord {d : ℕ} (s : ℕ) (x : EuclideanSpace ℝ (Fin d)) (u : Fin d → ℝ) (i : Fin d) : ℝ :=
  if x = 0 then 0
  else
    let a := |x i| / ‖x‖
    let l := qsgdLevel s a
    let ζ := if u i ≤ qsgdProb s a then ((l + 1 : ℕ) : ℝ) / (s : ℝ) else (l : ℝ) / (s : ℝ)
    (if x i = 0 then (0 : ℝ) else if 0 < x i then 1 else -1) * ‖x‖ * ζ

/-- Definitional expansion of `qsgdCoord`. -/
theorem qsgdCoord_def {d : ℕ} (s : ℕ) (x : EuclideanSpace ℝ (Fin d)) (u : Fin d → ℝ)
    (i : Fin d) :
    qsgdCoord s x u i =
      if x = 0 then 0
      else
        let a := |x i| / ‖x‖
        let l := qsgdLevel s a
        let ζ := if u i ≤ qsgdProb s a then ((l + 1 : ℕ) : ℝ) / (s : ℝ) else (l : ℝ) / (s : ℝ)
        (if x i = 0 then (0 : ℝ) else if 0 < x i then 1 else -1) * ‖x‖ * ζ := rfl

/-- At `x = 0`, `qsgdCoord s 0 u i = 0`. -/
@[simp, grind =]
theorem qsgdCoord_zero {d : ℕ} (s : ℕ) (u : Fin d → ℝ) (i : Fin d) :
    qsgdCoord s (0 : EuclideanSpace ℝ (Fin d)) u i = 0 := by
  simp [qsgdCoord_def]

/-- At a zero coordinate `x i = 0`, `qsgdCoord s x u i = 0`. -/
@[simp, grind =]
theorem qsgdCoord_of_coord_zero {d : ℕ} (s : ℕ) (x : EuclideanSpace ℝ (Fin d)) (u : Fin d → ℝ)
    (i : Fin d) (hx : x i = 0) :
    qsgdCoord s x u i = 0 := by
  simp [qsgdCoord_def, hx]

/-- Randomized `s`-level QSGD quantizer `Q^s : ℝ^d → (Fin d → ℝ) → ℝ^d`. -/
def qsgdQuantizer (d s : ℕ) (x : EuclideanSpace ℝ (Fin d)) (u : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (qsgdCoord s x u)

/-- Coordinate evaluation of `qsgdQuantizer d s x u`. -/
@[simp, grind =]
theorem qsgdQuantizer_apply {d : ℕ} (s : ℕ) (x : EuclideanSpace ℝ (Fin d)) (u : Fin d → ℝ)
    (i : Fin d) :
    qsgdQuantizer d s x u i = qsgdCoord s x u i := rfl

/-- At `x = 0`, `qsgdQuantizer d s 0 u = 0`. -/
@[simp, grind =]
theorem qsgdQuantizer_zero (d s : ℕ) (u : Fin d → ℝ) :
    qsgdQuantizer d s 0 u = 0 := by
  ext i
  simp

private lemma euclideanSpace_eq_sum_single {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    y = ∑ i : Fin d, (y i) • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Pi.single_apply]

private lemma measurable_qsgdLevel (s : ℕ) : Measurable (qsgdLevel s) :=
  (Nat.measurable_floor.comp (measurable_const.mul measurable_id)).min measurable_const

private lemma measurable_qsgdProb (s : ℕ) : Measurable (qsgdProb s) :=
  (measurable_id.mul measurable_const).sub
    (measurable_from_top.comp (measurable_qsgdLevel s))

private lemma measurable_qsgdCoord (d s : ℕ) (i : Fin d) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ↦ qsgdCoord s p.1 p.2 i := by
  have hx0 : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) | p.1 = 0} :=
    (isClosed_singleton.preimage continuous_fst).measurableSet
  refine Measurable.ite hx0 measurable_const ?_
  have hcoord : Measurable fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ↦ p.1 i :=
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp continuous_fst).measurable
  have ha : Measurable fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ↦ |p.1 i| / ‖p.1‖ :=
    (continuous_abs.measurable.comp hcoord).div (continuous_norm.measurable.comp measurable_fst)
  have hl : Measurable fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ↦
      qsgdLevel s (|p.1 i| / ‖p.1‖) :=
    (measurable_qsgdLevel s).comp ha
  have hp : Measurable fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ↦
      qsgdProb s (|p.1 i| / ‖p.1‖) :=
    (measurable_qsgdProb s).comp ha
  have hu : Measurable fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ↦ p.2 i :=
    (measurable_pi_apply i).comp measurable_snd
  have hcond : MeasurableSet
      {p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) | p.2 i ≤ qsgdProb s (|p.1 i| / ‖p.1‖)} :=
    measurableSet_le hu hp
  have hnum1 : Measurable fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ↦
      ((qsgdLevel s (|p.1 i| / ‖p.1‖) + 1 : ℕ) : ℝ) :=
    measurable_from_top.comp (hl.add measurable_const)
  have hnum0 : Measurable fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ↦
      ((qsgdLevel s (|p.1 i| / ‖p.1‖) : ℕ) : ℝ) :=
    measurable_from_top.comp hl
  have hzeta : Measurable fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ↦
      if p.2 i ≤ qsgdProb s (|p.1 i| / ‖p.1‖) then
        ((qsgdLevel s (|p.1 i| / ‖p.1‖) + 1 : ℕ) : ℝ) / (s : ℝ)
      else ((qsgdLevel s (|p.1 i| / ‖p.1‖) : ℕ) : ℝ) / (s : ℝ) :=
    Measurable.ite hcond (hnum1.div measurable_const) (hnum0.div measurable_const)
  have hsign : Measurable fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ↦
      if p.1 i = 0 then (0 : ℝ) else if 0 < p.1 i then 1 else -1 :=
    Measurable.ite (hcoord (measurableSet_singleton 0)) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const hcoord) measurable_const measurable_const)
  exact (hsign.mul (continuous_norm.measurable.comp measurable_fst)).mul hzeta

private lemma stronglyMeasurable_qsgdQuantizer (d s : ℕ) :
    StronglyMeasurable (Function.uncurry (qsgdQuantizer d s)) := by
  have heq : Function.uncurry (qsgdQuantizer d s) =
      fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ↦
        ∑ i : Fin d, (qsgdCoord s p.1 p.2 i) • EuclideanSpace.single i (1 : ℝ) :=
    funext fun p ↦ euclideanSpace_eq_sum_single (qsgdQuantizer d s p.1 p.2)
  rw [heq]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    (measurable_qsgdCoord d s i).stronglyMeasurable.smul_const _

private lemma integral_unitIcc_ite_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c₁ c₂ : ℝ) :
    (∫ r : ℝ, (if r ≤ p then c₁ else c₂) ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) =
      p * c₁ + (1 - p) * c₂ := by
  have hs1 : MeasurableSet (Set.Iic p) := measurableSet_Iic
  have hs2 : MeasurableSet (Set.Ioi p) := measurableSet_Ioi
  have hpart :
      (fun r : ℝ ↦ if r ≤ p then c₁ else c₂) =
        fun r ↦ (Set.Iic p).indicator (fun _ ↦ c₁) r + (Set.Ioi p).indicator (fun _ ↦ c₂) r := by
    ext r
    by_cases hr : r ≤ p
    · have hr' : ¬ p < r := not_lt.mpr hr
      simp [hr, hr']
    · have hr' : p < r := not_le.mp hr
      simp [hr, hr']
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hint1 : Integrable ((Set.Iic p).indicator (fun _ ↦ c₁))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (integrable_const c₁).indicator hs1
  have hint2 : Integrable ((Set.Ioi p).indicator (fun _ ↦ c₂))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (integrable_const c₂).indicator hs2
  rw [hpart, integral_add hint1 hint2, integral_indicator hs1, integral_indicator hs2,
    integral_const, integral_const, Measure.restrict_restrict hs1, Measure.restrict_restrict hs2,
    smul_eq_mul, smul_eq_mul]
  have hinter1 : Set.Iic p ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 p := by
    ext r
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hp1⟩⟩
  have hinter2 : Set.Ioi p ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc p 1 := by
    ext r
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
    exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hp0.trans h1.le, h2⟩⟩
  rw [hinter1, hinter2]
  simp only [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Icc, Real.volume_Ioc,
    sub_zero, ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

private lemma sign_ite_mul_abs (t : ℝ) :
    (if t = 0 then (0 : ℝ) else if 0 < t then 1 else -1) * |t| = t := by
  split_ifs with h0 hpos
  · simp [h0]
  · rw [one_mul, abs_of_pos hpos]
  · have hneg : t < 0 := lt_of_le_of_ne (le_of_not_gt hpos) h0
    rw [abs_of_neg hneg]
    ring

private lemma sign_ite_sq_le_one (t : ℝ) :
    (if t = 0 then (0 : ℝ) else if 0 < t then 1 else -1) ^ 2 ≤ 1 := by
  split_ifs <;> norm_num

private lemma abs_sign_ite_le_one (t : ℝ) :
    |if t = 0 then (0 : ℝ) else if 0 < t then 1 else -1| ≤ 1 := by
  split_ifs <;> norm_num

private lemma integral_qsgdCoord {d s : ℕ} (hs : 1 ≤ s) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    ∫ u, qsgdCoord s x u i ∂(qsgdMeasure d) = x i := by
  by_cases hx : x = 0
  · subst hx; simp
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have ha0 : 0 ≤ |x i| / ‖x‖ := div_nonneg (abs_nonneg _) hx_pos.le
  have ha1 : |x i| / ‖x‖ ≤ 1 := (div_le_one hx_pos).mpr (PiLp.norm_apply_le x i)
  obtain ⟨hp0, hp1⟩ := qsgdProb_mem_Icc hs ha0 ha1
  let a := |x i| / ‖x‖
  let l := qsgdLevel s a
  let p := qsgdProb s a
  let φ : ℝ → ℝ := fun r ↦
    if r ≤ p then
      (if x i = 0 then (0 : ℝ) else if 0 < x i then 1 else -1) * ‖x‖ *
        (((l + 1 : ℕ) : ℝ) / (s : ℝ))
    else
      (if x i = 0 then (0 : ℝ) else if 0 < x i then 1 else -1) * ‖x‖ * ((l : ℝ) / (s : ℝ))
  have hcomp : (fun u : Fin d → ℝ ↦ qsgdCoord s x u i) = fun u : Fin d → ℝ ↦ φ (u i) := by
    ext u
    simp only [qsgdCoord_def, hx, ↓reduceIte, φ, a, l, p]
    split_ifs <;> rfl
  let instProb : ∀ _ : Fin d, IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    fun _ ↦ isProbabilityMeasure_unitIcc
  have hmp : MeasurePreserving (fun u : Fin d → ℝ ↦ u i) (qsgdMeasure d)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    @measurePreserving_eval (Fin d) (fun _ ↦ ℝ) _ _
      (fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) instProb i
  have hφ_meas : AEStronglyMeasurable φ (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable
  rw [hcomp, ← (integral_map hmp.measurable.aemeasurable (hmp.map_eq ▸ hφ_meas)), hmp.map_eq,
    integral_unitIcc_ite_le hp0 hp1]
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp_eq : p * (((l + 1 : ℕ) : ℝ) / (s : ℝ)) + (1 - p) * ((l : ℝ) / (s : ℝ)) = a := by
    have hp_def : p = a * (s : ℝ) - (l : ℝ) := rfl
    rw [hp_def, Nat.cast_add, Nat.cast_one]
    field_simp [hs_ne]
    ring
  calc p * ((if x i = 0 then (0 : ℝ) else if 0 < x i then 1 else -1) * ‖x‖ *
          (((l + 1 : ℕ) : ℝ) / (s : ℝ))) +
        (1 - p) * ((if x i = 0 then (0 : ℝ) else if 0 < x i then 1 else -1) * ‖x‖ *
          ((l : ℝ) / (s : ℝ)))
      = (if x i = 0 then (0 : ℝ) else if 0 < x i then 1 else -1) * ‖x‖ *
          (p * (((l + 1 : ℕ) : ℝ) / (s : ℝ)) + (1 - p) * ((l : ℝ) / (s : ℝ))) := by ring
    _ = (if x i = 0 then (0 : ℝ) else if 0 < x i then 1 else -1) * ‖x‖ * (|x i| / ‖x‖) := by
        rw [hp_eq]
    _ = (if x i = 0 then (0 : ℝ) else if 0 < x i then 1 else -1) * |x i| := by
        have hxnorm_ne : ‖x‖ ≠ 0 := hx_pos.ne'
        rw [mul_assoc, mul_div_cancel₀ _ hxnorm_ne]
    _ = x i := sign_ite_mul_abs (x i)

private lemma norm_qsgdCoord_le {d s : ℕ} (x : EuclideanSpace ℝ (Fin d)) (u : Fin d → ℝ)
    (i : Fin d) :
    ‖qsgdCoord s x u i‖ ≤ ‖x‖ * (((s + 1 : ℕ) : ℝ) / (s : ℝ)) := by
  by_cases hx : x = 0
  · subst hx; simp
  simp only [qsgdCoord_def, hx, ↓reduceIte, Real.norm_eq_abs, abs_mul]
  have hsign : |if x i = 0 then (0 : ℝ) else if 0 < x i then 1 else -1| ≤ 1 :=
    abs_sign_ite_le_one (x i)
  have hl_le : qsgdLevel s (|x i| / ‖x‖) ≤ s :=
    Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le s 1)
  have hζ : |if u i ≤ qsgdProb s (|x i| / ‖x‖) then
      ((qsgdLevel s (|x i| / ‖x‖) + 1 : ℕ) : ℝ) / (s : ℝ)
    else ((qsgdLevel s (|x i| / ‖x‖) : ℕ) : ℝ) / (s : ℝ)| ≤ ((s + 1 : ℕ) : ℝ) / (s : ℝ) := by
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hl_le)
        (Nat.cast_nonneg s)
    · rw [abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ_of_le hl_le)
        (Nat.cast_nonneg s)
  calc |if x i = 0 then (0 : ℝ) else if 0 < x i then 1 else -1| * |‖x‖| * _
      ≤ 1 * ‖x‖ * (((s + 1 : ℕ) : ℝ) / (s : ℝ)) := by
        rw [abs_of_nonneg (norm_nonneg x)]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hsign (norm_nonneg x)) hζ
          (abs_nonneg _) (mul_nonneg zero_le_one (norm_nonneg x))
    _ = ‖x‖ * (((s + 1 : ℕ) : ℝ) / (s : ℝ)) := by rw [one_mul]

private lemma integrable_qsgdCoord {d s : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    Integrable (fun u ↦ qsgdCoord s x u i) (qsgdMeasure d) := by
  refine Integrable.of_bound ?_ (‖x‖ * (((s + 1 : ℕ) : ℝ) / (s : ℝ)))
    (Eventually.of_forall fun u ↦ norm_qsgdCoord_le x u i)
  exact ((measurable_qsgdCoord d s i).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable

/-- Unbiasedness of the `s`-level QSGD quantizer `Q^s` (`1 ≤ s`). -/
theorem integral_qsgdQuantizer {d s : ℕ} (hs : 1 ≤ s) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ u, qsgdQuantizer d s x u ∂(qsgdMeasure d) = x := by
  have hdecomp : (fun u ↦ qsgdQuantizer d s x u) =
      fun u ↦ ∑ i : Fin d, (qsgdCoord s x u i) • EuclideanSpace.single i (1 : ℝ) :=
    funext fun u ↦ euclideanSpace_eq_sum_single (qsgdQuantizer d s x u)
  have hint_term : ∀ i : Fin d,
      Integrable (fun u ↦ (qsgdCoord s x u i) • EuclideanSpace.single i (1 : ℝ))
        (qsgdMeasure d) :=
    fun i ↦ (integrable_qsgdCoord x i).smul_const _
  rw [hdecomp, integral_finsetSum Finset.univ fun i _ ↦ hint_term i]
  have hsum :
      (∑ i : Fin d, ∫ u, (qsgdCoord s x u i) • EuclideanSpace.single i (1 : ℝ) ∂(qsgdMeasure d)) =
      ∑ i : Fin d, (x i) • EuclideanSpace.single i (1 : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_const, integral_qsgdCoord hs x i]
  rw [hsum, ← euclideanSpace_eq_sum_single x]

/-- Variance growth bound `q = min(d / s^2, √d / s)` for `s`-level QSGD quantization. -/
def qsgdVarianceBound (d s : ℕ) : ℝ :=
  min ((d : ℝ) / (s : ℝ) ^ 2) (Real.sqrt d / (s : ℝ))

/-- Definitional expansion of `qsgdVarianceBound`. -/
theorem qsgdVarianceBound_def (d s : ℕ) :
    qsgdVarianceBound d s = min ((d : ℝ) / (s : ℝ) ^ 2) (Real.sqrt d / (s : ℝ)) := rfl

/-- `qsgdVarianceBound d s` is nonnegative. -/
theorem qsgdVarianceBound_nonneg (d s : ℕ) : 0 ≤ qsgdVarianceBound d s := by
  rw [qsgdVarianceBound_def]
  exact le_min (by positivity) (by positivity)

/-- Increasing the quantization level parameter `s` decreases the QSGD variance bound `q`. -/
theorem qsgdVarianceBound_antitone (d : ℕ) {s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs : s₁ ≤ s₂) :
    qsgdVarianceBound d s₂ ≤ qsgdVarianceBound d s₁ := by
  rw [qsgdVarianceBound_def, qsgdVarianceBound_def]
  have hs₁_pos : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₁₂ : (s₁ : ℝ) ≤ s₂ := Nat.cast_le.mpr hs
  have h1 : (d : ℝ) / (s₂ : ℝ) ^ 2 ≤ (d : ℝ) / (s₁ : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg d) (sq_pos_of_pos hs₁_pos)
      (sq_le_sq' (by linarith) hs₁₂)
  have h2 : Real.sqrt d / (s₂ : ℝ) ≤ Real.sqrt d / (s₁ : ℝ) :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg d) hs₁_pos hs₁₂
  exact le_min (min_le_of_left_le h1) (min_le_of_right_le h2)

private lemma integral_qsgdCoord_sub_sq {d s : ℕ} (hs : 1 ≤ s) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    ∫ u, (qsgdCoord s x u i - x i) ^ 2 ∂(qsgdMeasure d) ≤
      ‖x‖ ^ 2 * min (1 / (s : ℝ) ^ 2) ((|x i| / ‖x‖) / (s : ℝ)) := by
  by_cases hx : x = 0
  · subst hx; simp
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have ha0 : 0 ≤ |x i| / ‖x‖ := div_nonneg (abs_nonneg _) hx_pos.le
  have ha1 : |x i| / ‖x‖ ≤ 1 := (div_le_one hx_pos).mpr (PiLp.norm_apply_le x i)
  obtain ⟨hp0, hp1⟩ := qsgdProb_mem_Icc hs ha0 ha1
  let a := |x i| / ‖x‖
  let l := qsgdLevel s a
  let p := qsgdProb s a
  let sg := if x i = 0 then (0 : ℝ) else if 0 < x i then 1 else -1
  let φ : ℝ → ℝ := fun r ↦
    if r ≤ p then (sg * ‖x‖ * (((l + 1 : ℕ) : ℝ) / (s : ℝ)) - x i) ^ 2
    else (sg * ‖x‖ * ((l : ℝ) / (s : ℝ)) - x i) ^ 2
  have hcomp : (fun u : Fin d → ℝ ↦ (qsgdCoord s x u i - x i) ^ 2) =
      fun u : Fin d → ℝ ↦ φ (u i) := by
    ext u
    simp only [qsgdCoord_def, hx, ↓reduceIte, φ, sg, a, l, p]
    split_ifs <;> rfl
  let instProb : ∀ _ : Fin d, IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    fun _ ↦ isProbabilityMeasure_unitIcc
  have hmp : MeasurePreserving (fun u : Fin d → ℝ ↦ u i) (qsgdMeasure d)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    @measurePreserving_eval (Fin d) (fun _ ↦ ℝ) _ _
      (fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) instProb i
  have hφ_meas : AEStronglyMeasurable φ (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable
  rw [hcomp, ← (integral_map hmp.measurable.aemeasurable (hmp.map_eq ▸ hφ_meas)), hmp.map_eq,
    integral_unitIcc_ite_le hp0 hp1]
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
  have hxnorm_ne : ‖x‖ ≠ 0 := hx_pos.ne'
  have hsign_sq : sg ^ 2 ≤ 1 := sign_ite_sq_le_one (x i)
  have hxi_eq : x i = sg * ‖x‖ * a := by
    rw [← sign_ite_mul_abs (x i)]
    change sg * |x i| = sg * ‖x‖ * (|x i| / ‖x‖)
    rw [mul_assoc, mul_div_cancel₀ _ hxnorm_ne]
  have ha_eq : a = ((l : ℝ) + p) / (s : ℝ) := by
    have hp_def : p = a * (s : ℝ) - (l : ℝ) := rfl
    rw [hp_def]
    field_simp [hs_ne]
    ring
  have hbernoulli :
      p * (sg * ‖x‖ * (((l + 1 : ℕ) : ℝ) / (s : ℝ)) - x i) ^ 2 +
        (1 - p) * (sg * ‖x‖ * ((l : ℝ) / (s : ℝ)) - x i) ^ 2 =
      sg ^ 2 * ‖x‖ ^ 2 * (p * (1 - p) / (s : ℝ) ^ 2) := by
    rw [hxi_eq, ha_eq, Nat.cast_add, Nat.cast_one]
    field_simp [hs_ne]
    ring
  rw [hbernoulli]
  have hvar1 : p * (1 - p) ≤ 1 := by nlinarith
  have hvar2 : p * (1 - p) ≤ a * (s : ℝ) := by
    have hp_le_as : p ≤ a * (s : ℝ) := by
      have hp_def : p = a * (s : ℝ) - (l : ℝ) := rfl
      have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      linarith
    nlinarith
  have hbound1 : p * (1 - p) / (s : ℝ) ^ 2 ≤ 1 / (s : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right hvar1 (sq_nonneg _)
  have hbound2 : p * (1 - p) / (s : ℝ) ^ 2 ≤ a / (s : ℝ) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hs_pos) hs_pos]
    calc p * (1 - p) * (s : ℝ) ≤ (a * (s : ℝ)) * (s : ℝ) :=
          mul_le_mul_of_nonneg_right hvar2 hs_pos.le
      _ = a * (s : ℝ) ^ 2 := by ring
  have hmin : p * (1 - p) / (s : ℝ) ^ 2 ≤ min (1 / (s : ℝ) ^ 2) (a / (s : ℝ)) :=
    le_min hbound1 hbound2
  have hlead : sg ^ 2 * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    calc sg ^ 2 * ‖x‖ ^ 2 ≤ 1 * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hsign_sq (sq_nonneg _)
      _ = ‖x‖ ^ 2 := one_mul _
  exact (mul_le_mul_of_nonneg_right hlead (by positivity)).trans
    (mul_le_mul_of_nonneg_left hmin (sq_nonneg _))

/-- Randomized `s`-level QSGD `Q^s` satisfies Assumption 1 with variance growth bound
`q = min(d / s^2, √d / s)` for every `s ≥ 1`. -/
theorem isUnbiasedQuantizer_qsgd (d : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    IsUnbiasedQuantizer (qsgdMeasure d) (qsgdQuantizer d s) (qsgdVarianceBound d s) := by
  have hint_sq : ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun u ↦ ‖qsgdQuantizer d s x u - x‖ ^ 2) (qsgdMeasure d) := by
    intro x
    have hpt : (fun u ↦ ‖qsgdQuantizer d s x u - x‖ ^ 2) =
        fun u ↦ ∑ i : Fin d, (qsgdCoord s x u i - x i) ^ 2 := by
      ext u
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs]
    rw [hpt]
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    have hcoord_memLp : MemLp (fun u ↦ qsgdCoord s x u i - x i) 2 (qsgdMeasure d) := by
      have hcoord_int := integrable_qsgdCoord (s := s) x i
      have hbound : ∀ᵐ u ∂(qsgdMeasure d), ‖qsgdCoord s x u i - x i‖ ≤
          ‖x‖ * (((s + 1 : ℕ) : ℝ) / (s : ℝ)) + |x i| := by
        refine Eventually.of_forall fun u ↦ ?_
        exact (norm_sub_le _ _).trans
          (add_le_add (norm_qsgdCoord_le x u i) (by rw [Real.norm_eq_abs]))
      exact MemLp.of_bound ((hcoord_int.sub (integrable_const (x i))).aestronglyMeasurable) _ hbound
    simpa [Real.norm_eq_abs] using hcoord_memLp.integrable_norm_pow (by norm_num)
  refine ⟨qsgdVarianceBound_nonneg d s, stronglyMeasurable_qsgdQuantizer d s, fun x ↦ ?_, hint_sq,
    integral_qsgdQuantizer hs, fun x ↦ ?_⟩
  · have hdecomp : (fun u ↦ qsgdQuantizer d s x u) =
        fun u ↦ ∑ i : Fin d, (qsgdCoord s x u i) • EuclideanSpace.single i (1 : ℝ) :=
      funext fun u ↦ euclideanSpace_eq_sum_single (qsgdQuantizer d s x u)
    change Integrable (fun u ↦ qsgdQuantizer d s x u) (qsgdMeasure d)
    rw [hdecomp]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_qsgdCoord x i).smul_const _
  · by_cases hx : x = 0
    · subst hx; simp
    have hpt : (fun u ↦ ‖qsgdQuantizer d s x u - x‖ ^ 2) =
        fun u ↦ ∑ i : Fin d, (qsgdCoord s x u i - x i) ^ 2 := by
      ext u
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs]
    have hint_coord_sq : ∀ i : Fin d,
        Integrable (fun u ↦ (qsgdCoord s x u i - x i) ^ 2) (qsgdMeasure d) := by
      intro i
      have hdom : ∀ u, ‖(qsgdCoord s x u i - x i) ^ 2‖ ≤ ‖qsgdQuantizer d s x u - x‖ ^ 2 := by
        intro u
        rw [Real.norm_of_nonneg (sq_nonneg _), EuclideanSpace.norm_sq_eq]
        simpa [Real.norm_eq_abs] using
          Finset.single_le_sum (fun j _ ↦ sq_nonneg (qsgdCoord s x u j - x j)) (Finset.mem_univ i)
      refine (hint_sq x).mono' ?_ (Eventually.of_forall hdom)
      exact ((integrable_qsgdCoord x i).sub (integrable_const (x i))).aestronglyMeasurable.pow 2
    rw [hpt, integral_finsetSum Finset.univ fun i _ ↦ hint_coord_sq i]
    have hsum_coord :
        ∑ i : Fin d, ∫ u, (qsgdCoord s x u i - x i) ^ 2 ∂(qsgdMeasure d) ≤
        ∑ i : Fin d, ‖x‖ ^ 2 * min (1 / (s : ℝ) ^ 2) ((|x i| / ‖x‖) / (s : ℝ)) :=
      Finset.sum_le_sum fun i _ ↦ integral_qsgdCoord_sub_sq hs x i
    refine hsum_coord.trans ?_
    rw [← Finset.mul_sum, qsgdVarianceBound_def, mul_comm (‖x‖ ^ 2)]
    refine mul_le_mul_of_nonneg_right (le_min ?_ ?_) (sq_nonneg _)
    · calc ∑ i : Fin d, min (1 / (s : ℝ) ^ 2) ((|x i| / ‖x‖) / (s : ℝ))
          ≤ ∑ _i : Fin d, (1 / (s : ℝ) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ min_le_left _ _
        _ = (d : ℝ) / (s : ℝ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one_div]
    · have hcs : (∑ i : Fin d, |x i|) ^ 2 ≤ (d : ℝ) * ‖x‖ ^ 2 := by
        have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin d ↦ |x i|)
        simp only [Finset.card_univ, Fintype.card_fin] at h
        simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs] using h
      have hsqrt_le : ∑ i : Fin d, |x i| ≤ Real.sqrt d * ‖x‖ := by
        rw [← Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)),
          ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul (Nat.cast_nonneg d)]
        exact Real.sqrt_le_sqrt hcs
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hdiv_le : ∑ i : Fin d, |x i| / ‖x‖ ≤ Real.sqrt d := by
        rw [← Finset.sum_div, div_le_iff₀ hx_pos]
        exact hsqrt_le
      calc ∑ i : Fin d, min (1 / (s : ℝ) ^ 2) ((|x i| / ‖x‖) / (s : ℝ))
          ≤ ∑ i : Fin d, (|x i| / ‖x‖) / (s : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ min_le_right _ _
        _ = (∑ i : Fin d, |x i| / ‖x‖) / (s : ℝ) := by rw [← Finset.sum_div]
        _ ≤ Real.sqrt d / (s : ℝ) := div_le_div_of_nonneg_right hdiv_le (Nat.cast_nonneg s)

end Quantization

/-! ### Stochastic gradients, data heterogeneity, and Polyak–Łojasiewicz inequality -/

section StochasticGradAndAssumptions

/-- Assumption 3 (Gradient Variance Bound): `stochGrad` is an unbiased estimator of `exactGrad`
whose variance `E[‖g(w, ξ) - ∇F_n^l(w)‖^2]` is bounded above by `varBound` (`= σ^2 / B`). -/
def IsUnbiasedStochGrad {d : ℕ} {Ωξ : Type*} [MeasurableSpace Ωξ]
    (Pξ : Measure Ωξ)
    (stochGrad : EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (exactGrad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (varBound : ℝ) : Prop :=
  0 ≤ varBound ∧
  StronglyMeasurable (Function.uncurry stochGrad) ∧
  (∀ w, Integrable (stochGrad w) Pξ) ∧
  (∀ w, Integrable (fun ξ ↦ ‖stochGrad w ξ - exactGrad w‖ ^ 2) Pξ) ∧
  (∀ w, ∫ ξ, stochGrad w ξ ∂Pξ = exactGrad w) ∧
  (∀ w, ∫ ξ, ‖stochGrad w ξ - exactGrad w‖ ^ 2 ∂Pξ ≤ varBound)

/-- Uniform counting probability measure on `B`-element mini-batches `D.powersetCard B`. -/
def miniBatchMeasure {Ξ : Type*} [MeasurableSpace (Finset Ξ)]
    (D : Finset Ξ) (B : ℕ) : Measure (Finset Ξ) :=
  ((Nat.choose #D B : ℝ≥0∞)⁻¹) • ∑ S ∈ D.powersetCard B, Measure.dirac S

/-- Definitional expansion of `miniBatchMeasure`. -/
theorem miniBatchMeasure_def {Ξ : Type*} [MeasurableSpace (Finset Ξ)]
    (D : Finset Ξ) (B : ℕ) :
    miniBatchMeasure D B =
      ((Nat.choose #D B : ℝ≥0∞)⁻¹) • ∑ S ∈ D.powersetCard B, Measure.dirac S := rfl

private lemma isProbabilityMeasure_miniBatchMeasure {Ξ : Type*}
    [MeasurableSpace (Finset Ξ)] {D : Finset Ξ} {B : ℕ} (hBD : B ≤ #D) :
    IsProbabilityMeasure (miniBatchMeasure D B) := by
  refine ⟨?_⟩
  rw [miniBatchMeasure_def, smul_apply, FunLike.coe_sum, Finset.sum_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one,
    smul_eq_mul]
  have hpos : 0 < Nat.choose #D B := Nat.choose_pos hBD
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)

private lemma integral_miniBatchMeasure {Ξ E : Type*}
    [MeasurableSpace (Finset Ξ)] [MeasurableSingletonClass (Finset Ξ)]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (D : Finset Ξ) (B : ℕ) (f : Finset Ξ → E) :
    ∫ S, f S ∂(miniBatchMeasure D B) =
      (Nat.choose #D B : ℝ)⁻¹ • ∑ S ∈ D.powersetCard B, f S := by
  rw [miniBatchMeasure_def, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    integral_finsetSum_measure fun S _ ↦ integrable_dirac (by simp)]
  simp only [integral_dirac]

/-- Mini-batch stochastic gradient estimator supported on `D.powersetCard B`. -/
def miniBatchGrad {d : ℕ} {Ξ : Type*} [DecidableEq Ξ]
    (sampleGrad : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (D : Finset Ξ) (B : ℕ) (w : EuclideanSpace ℝ (Fin d)) (S : Finset Ξ) :
    EuclideanSpace ℝ (Fin d) :=
  if S ∈ D.powersetCard B then ProbabilityTheory.miniBatchAvg (sampleGrad w) S else 0

/-- Definitional expansion of `miniBatchGrad`. -/
theorem miniBatchGrad_def {d : ℕ} {Ξ : Type*} [DecidableEq Ξ]
    (sampleGrad : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (D : Finset Ξ) (B : ℕ) (w : EuclideanSpace ℝ (Fin d)) (S : Finset Ξ) :
    miniBatchGrad sampleGrad D B w S =
      if S ∈ D.powersetCard B then ProbabilityTheory.miniBatchAvg (sampleGrad w) S else 0 := rfl

/-- On any `S ∈ D.powersetCard B`, `miniBatchGrad` evaluates to `miniBatchAvg (sampleGrad w) S`. -/
@[simp, grind =]
theorem miniBatchGrad_of_mem {d : ℕ} {Ξ : Type*} [DecidableEq Ξ]
    (sampleGrad : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    {D : Finset Ξ} {B : ℕ} {S : Finset Ξ} (hS : S ∈ D.powersetCard B)
    (w : EuclideanSpace ℝ (Fin d)) :
    miniBatchGrad sampleGrad D B w S = ProbabilityTheory.miniBatchAvg (sampleGrad w) S := by
  simp [miniBatchGrad_def, hS]

private lemma continuous_miniBatchAvg {d : ℕ} {Ξ : Type*}
    (sampleGrad : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (hcont : ∀ ξ, Continuous fun w ↦ sampleGrad w ξ) (S : Finset Ξ) :
    Continuous fun w ↦ ProbabilityTheory.miniBatchAvg (sampleGrad w) S := by
  classical
  simp only [ProbabilityTheory.miniBatchAvg_def]
  refine Continuous.smul
    (continuous_const (X := EuclideanSpace ℝ (Fin d)) (y := (#S : ℝ)⁻¹)) ?_
  induction S using Finset.induction_on with
  | empty =>
    simpa using continuous_const
      (X := EuclideanSpace ℝ (Fin d)) (y := (0 : EuclideanSpace ℝ (Fin d)))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hcont a).add ih

private lemma miniBatchAvg_sub_const {Ξ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Ξ → E) (c : E) {S : Finset Ξ} (hS : 1 ≤ #S) :
    ProbabilityTheory.miniBatchAvg (fun ξ ↦ f ξ - c) S =
      ProbabilityTheory.miniBatchAvg f S - c := by
  have hcard : (#S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [ProbabilityTheory.miniBatchAvg_def, Finset.sum_sub_distrib, Finset.sum_const,
    smul_sub]
  rw [← Nat.cast_smul_eq_nsmul ℝ (#S) c, smul_smul, inv_mul_cancel₀ hcard, one_smul]

/-- Uniform without-replacement mini-batch sampling over `B`-element subsets `D.powersetCard B`
satisfies `IsUnbiasedStochGrad` with variance bound `σ^2 / B` whenever every sample gradient
deviates from `localGrad sampleGrad D w` by at most `σ`. -/
theorem isUnbiasedStochGrad_miniBatchGrad {d : ℕ} {Ξ : Type*} [DecidableEq Ξ]
    [MeasurableSpace (Finset Ξ)] [MeasurableSingletonClass (Finset Ξ)]
    {D : Finset Ξ} {B : ℕ} (hB : 1 ≤ B) (hBD : B ≤ #D)
    (sampleGrad : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (hcont : ∀ ξ, Continuous fun w ↦ sampleGrad w ξ)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hbound : ∀ w, ∀ ξ ∈ D, ‖sampleGrad w ξ - localGrad sampleGrad D w‖ ≤ σ) :
    IsUnbiasedStochGrad (miniBatchMeasure D B)
      (miniBatchGrad sampleGrad D B)
      (localGrad sampleGrad D) (σ ^ 2 / (B : ℝ)) := by
  have hne_top : (Nat.choose #D B : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Nat.choose_pos hBD).ne')
  refine ⟨by positivity, ?_, fun w ↦ ?_, fun w ↦ ?_, fun w ↦ ?_, fun w ↦ ?_⟩
  · have hsum_eq : Function.uncurry (miniBatchGrad sampleGrad D B) =
        fun p : EuclideanSpace ℝ (Fin d) × Finset Ξ ↦
          ∑ S₀ ∈ D.powersetCard B, Set.indicator (Set.univ ×ˢ {S₀})
            (fun q : EuclideanSpace ℝ (Fin d) × Finset Ξ ↦
              ProbabilityTheory.miniBatchAvg (sampleGrad q.1) S₀) p := by
      ext ⟨w, S⟩
      simp only [Function.uncurry_apply_pair, miniBatchGrad_def]
      by_cases hS : S ∈ D.powersetCard B
      · simp only [hS, ↓reduceIte]
        rw [Finset.sum_eq_single S]
        · simp
        · intro S₀ _ hne
          rw [Set.indicator_of_notMem (by simp [hne.symm])]
        · intro hnot
          exact False.elim (hnot hS)
      · simp only [hS, ↓reduceIte]
        rw [Finset.sum_eq_zero]
        intro S₀ hS₀
        have hne : S ≠ S₀ := fun h ↦ hS (h ▸ hS₀)
        rw [Set.indicator_of_notMem (by simp [hne])]
    rw [hsum_eq]
    refine Finset.stronglyMeasurable_fun_sum (D.powersetCard B) fun S₀ _ ↦ ?_
    have hmeas_q : Measurable fun q : EuclideanSpace ℝ (Fin d) × Finset Ξ ↦
        ProbabilityTheory.miniBatchAvg (sampleGrad q.1) S₀ :=
      (continuous_miniBatchAvg sampleGrad hcont S₀).measurable.comp measurable_fst
    exact hmeas_q.stronglyMeasurable.indicator
      (MeasurableSet.univ.prod (measurableSet_singleton S₀))
  · rw [miniBatchMeasure_def]
    exact (integrable_finsetSum_measure.2
      fun S _ ↦ integrable_dirac (by simp)).smul_measure hne_top
  · rw [miniBatchMeasure_def]
    exact (integrable_finsetSum_measure.2
      fun S _ ↦ integrable_dirac (by simp)).smul_measure hne_top
  · rw [integral_miniBatchMeasure]
    have hsum_eq :
        ∑ S ∈ D.powersetCard B, miniBatchGrad sampleGrad D B w S =
        ∑ S ∈ D.powersetCard B, ProbabilityTheory.miniBatchAvg (sampleGrad w) S :=
      Finset.sum_congr rfl fun S hS ↦ miniBatchGrad_of_mem sampleGrad hS w
    rw [hsum_eq, ProbabilityTheory.miniBatchAvg_powersetCard_eq hB hBD,
      ProbabilityTheory.miniBatchAvg_def, localGrad_def]
  · rw [integral_miniBatchMeasure, smul_eq_mul]
    let c := localGrad sampleGrad D w
    let v : Ξ → EuclideanSpace ℝ (Fin d) := fun ξ ↦ sampleGrad w ξ - c
    have hc_eq : c = ProbabilityTheory.miniBatchAvg (sampleGrad w) D := by
      dsimp only [c]
      rw [localGrad_def, ProbabilityTheory.miniBatchAvg_def]
    have hvD : ProbabilityTheory.miniBatchAvg v D = 0 := by
      rw [miniBatchAvg_sub_const (sampleGrad w) c (le_trans hB hBD), ← hc_eq, sub_self]
    have hsum_eq :
        ∑ S ∈ D.powersetCard B,
          ‖miniBatchGrad sampleGrad D B w S - c‖ ^ 2 =
        ∑ S ∈ D.powersetCard B,
          ‖ProbabilityTheory.miniBatchAvg v S - ProbabilityTheory.miniBatchAvg v D‖ ^ 2 := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hScard : 1 ≤ #S := (Finset.mem_powersetCard.mp hS).2 ▸ hB
      rw [miniBatchGrad_of_mem sampleGrad hS w, miniBatchAvg_sub_const (sampleGrad w) c hScard,
        hvD, sub_zero]
    rw [hsum_eq]
    exact ProbabilityTheory.inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_le_of_norm_le
      hB hBD hσ (hbound w)

/-- Definition 1 (Data Heterogeneity):
`G^2 = sup_{l, n, w} ‖∇F(w) - ∇F_n^l(w)‖^2`. -/
def dataHeterogeneity {d C : ℕ} {N : Fin C → ℕ}
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradLoc : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ℝ :=
  sSup { r : ℝ | ∃ l n w, r = ‖gradF w - gradLoc l n w‖ ^ 2 }

/-- Definitional expansion of `dataHeterogeneity`. -/
theorem dataHeterogeneity_def {d C : ℕ} {N : Fin C → ℕ}
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradLoc : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    dataHeterogeneity gradF gradLoc =
      sSup { r : ℝ | ∃ l n w, r = ‖gradF w - gradLoc l n w‖ ^ 2 } := rfl

/-- Uniform gradient heterogeneity bound `‖∇F(w) - ∇F_n^l(w)‖^2 ≤ G^2` across all clusters `l`,
devices `n`, and models `w`. -/
def HasHeterogeneityBound {d C : ℕ} {N : Fin C → ℕ}
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradLoc : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Gsq : ℝ) : Prop :=
  0 ≤ Gsq ∧ ∀ l n w, ‖gradF w - gradLoc l n w‖ ^ 2 ≤ Gsq

/-- Whenever the squared gradient discrepancy set is bounded above, `dataHeterogeneity` satisfies
`HasHeterogeneityBound`. -/
theorem hasHeterogeneityBound_dataHeterogeneity {d C : ℕ} {N : Fin C → ℕ}
    (hC : 0 < C) (hN : ∀ l, 0 < N l)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradLoc : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hbdd : BddAbove { r : ℝ | ∃ l n w, r = ‖gradF w - gradLoc l n w‖ ^ 2 }) :
    HasHeterogeneityBound gradF gradLoc (dataHeterogeneity gradF gradLoc) := by
  let l₀ : Fin C := ⟨0, hC⟩
  let n₀ : Fin (N l₀) := ⟨0, hN l₀⟩
  have hmem₀ : ‖gradF 0 - gradLoc l₀ n₀ 0‖ ^ 2 ∈
      { r : ℝ | ∃ l n w, r = ‖gradF w - gradLoc l n w‖ ^ 2 } :=
    ⟨l₀, n₀, 0, rfl⟩
  refine ⟨(sq_nonneg _).trans (le_csSup hbdd hmem₀), fun l n w ↦ ?_⟩
  exact le_csSup hbdd ⟨l, n, w, rfl⟩

/-- On any non-constant `L`-smooth objective `F` attaining its global minimum at `wStar`, the
Polyak–Łojasiewicz constant `δ` satisfies `δ ≤ L`. -/
theorem pl_const_le_smoothness {d : ℕ} {L δ : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {wStar : EuclideanSpace ℝ (Fin d)}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hmin : IsMinOn F Set.univ wStar)
    (hpl : ∀ w, 2 * δ * (F w - F wStar) ≤ ‖gradF w‖ ^ 2)
    (hnonconst : ∃ w, F wStar < F w) :
    δ ≤ L := by
  obtain ⟨w, hw⟩ := hnonconst
  have h1 := hpl w
  have h2 := hsmooth.norm_grad_sq_le_two_mul_sub_of_isMin hmin w
  have hpos : 0 < 2 * (F w - F wStar) := by linarith
  have hmul : δ * (2 * (F w - F wStar)) ≤ L * (2 * (F w - F wStar)) := by linarith
  exact le_of_mul_le_mul_right hmul hpos

end StochasticGradAndAssumptions

/-! ### `QHetFed` (Algorithm 1) and `Hier-Local-QSGD` (Algorithm 2) trajectories -/

section Algorithms

/-- Intra-set state trajectory `w_{i,t}^l` (`i = 0, ..., τ`) for cluster `l` in round `t` of
`QHetFed` starting from `w₀`. -/
def qhetFedIntraTraj {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
    (stochGrad : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (τ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (ξIntra : ∀ l : Fin C, Fin (N l) → Fin τ → Ωξ)
    (uIntra : ∀ l : Fin C, Fin (N l) → Fin τ → ΩQ₁) :
    (l : Fin C) → (k : ℕ) → k ≤ τ → EuclideanSpace ℝ (Fin d)
  | _, 0, _ => w₀
  | l, i + 1, hi =>
      let wPrev := qhetFedIntraTraj stochGrad Q₁ μ τ w₀ ξIntra uIntra l i (Nat.le_of_succ_le hi)
      let gEdge : EuclideanSpace ℝ (Fin d) :=
        (N l : ℝ)⁻¹ • ∑ n : Fin (N l),
          Q₁ (stochGrad l n wPrev (ξIntra l n ⟨i, hi⟩)) (uIntra l n ⟨i, hi⟩)
      wPrev - μ • gEdge

/-- At step `0`, `qhetFedIntraTraj` equals `w₀`. -/
@[simp, grind =]
theorem qhetFedIntraTraj_zero {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
    (stochGrad : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (τ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (ξIntra : ∀ l : Fin C, Fin (N l) → Fin τ → Ωξ)
    (uIntra : ∀ l : Fin C, Fin (N l) → Fin τ → ΩQ₁)
    (l : Fin C) (h0 : 0 ≤ τ) :
    qhetFedIntraTraj stochGrad Q₁ μ τ w₀ ξIntra uIntra l 0 h0 = w₀ := rfl

/-- At step `i + 1`, `qhetFedIntraTraj` advances by one quantized intra-set gradient step. -/
theorem qhetFedIntraTraj_succ {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
    (stochGrad : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (τ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (ξIntra : ∀ l : Fin C, Fin (N l) → Fin τ → Ωξ)
    (uIntra : ∀ l : Fin C, Fin (N l) → Fin τ → ΩQ₁)
    (l : Fin C) (i : ℕ) (hi : i + 1 ≤ τ) :
    qhetFedIntraTraj stochGrad Q₁ μ τ w₀ ξIntra uIntra l (i + 1) hi =
      let wPrev := qhetFedIntraTraj stochGrad Q₁ μ τ w₀ ξIntra uIntra l i
        (Nat.le_of_succ_le hi)
      wPrev - μ • ((N l : ℝ)⁻¹ • ∑ n : Fin (N l),
        Q₁ (stochGrad l n wPrev (ξIntra l n ⟨i, hi⟩)) (uIntra l n ⟨i, hi⟩)) := rfl

/-- Local `γ`-step gradient descent trajectory `w_{n,τ,j,t}^l` for device `(l, n)` starting from
the intra-set model `w_{τ,t}^l` in `QHetFed`. -/
def qhetFedLocalTraj {d : ℕ} {Ωξ : Type*}
    (stochGrad : EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (γ : ℕ) (wStart : EuclideanSpace ℝ (Fin d))
    (ξLoc : Fin γ → Ωξ) : (k : ℕ) → k ≤ γ → EuclideanSpace ℝ (Fin d)
  | 0, _ => wStart
  | j + 1, hj =>
      let wPrev := qhetFedLocalTraj stochGrad μ γ wStart ξLoc j (Nat.le_of_succ_le hj)
      wPrev - μ • stochGrad wPrev (ξLoc ⟨j, hj⟩)

/-- At step `0`, `qhetFedLocalTraj` equals `wStart`. -/
@[simp, grind =]
theorem qhetFedLocalTraj_zero {d : ℕ} {Ωξ : Type*}
    (stochGrad : EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (γ : ℕ) (wStart : EuclideanSpace ℝ (Fin d))
    (ξLoc : Fin γ → Ωξ) (h0 : 0 ≤ γ) :
    qhetFedLocalTraj stochGrad μ γ wStart ξLoc 0 h0 = wStart := rfl

/-- At step `j + 1`, `qhetFedLocalTraj` advances by one local stochastic gradient step. -/
theorem qhetFedLocalTraj_succ {d : ℕ} {Ωξ : Type*}
    (stochGrad : EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (γ : ℕ) (wStart : EuclideanSpace ℝ (Fin d))
    (ξLoc : Fin γ → Ωξ) (j : ℕ) (hj : j + 1 ≤ γ) :
    qhetFedLocalTraj stochGrad μ γ wStart ξLoc (j + 1) hj =
      let wPrev := qhetFedLocalTraj stochGrad μ γ wStart ξLoc j (Nat.le_of_succ_le hj)
      wPrev - μ • stochGrad wPrev (ξLoc ⟨j, hj⟩) := rfl

/-- Edge-aggregated intra-set model `w_{t+1}^l` for cluster `l` in `QHetFed`:
`w_{t+1}^l = w_{τ,t}^l + (1 / N_l) ∑_{n ∈ C^l} Q_1(w_{n,τ,γ,t}^l - w_{τ,t}^l)`. -/
def qhetFedClusterModel {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
    (stochGrad : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (ξIntra : ∀ l : Fin C, Fin (N l) → Fin τ → Ωξ)
    (uIntra : ∀ l : Fin C, Fin (N l) → Fin τ → ΩQ₁)
    (ξLoc : ∀ l : Fin C, Fin (N l) → Fin γ → Ωξ)
    (uInter : ∀ l : Fin C, Fin (N l) → ΩQ₁)
    (l : Fin C) : EuclideanSpace ℝ (Fin d) :=
  let wTau := qhetFedIntraTraj stochGrad Q₁ μ τ w₀ ξIntra uIntra l τ le_rfl
  wTau + (N l : ℝ)⁻¹ • ∑ n : Fin (N l),
    let wEnd := qhetFedLocalTraj (stochGrad l n) μ γ wTau (ξLoc l n) γ le_rfl
    Q₁ (wEnd - wTau) (uInter l n)

/-- Definitional expansion of `qhetFedClusterModel`. -/
theorem qhetFedClusterModel_def {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
    (stochGrad : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (ξIntra : ∀ l : Fin C, Fin (N l) → Fin τ → Ωξ)
    (uIntra : ∀ l : Fin C, Fin (N l) → Fin τ → ΩQ₁)
    (ξLoc : ∀ l : Fin C, Fin (N l) → Fin γ → Ωξ)
    (uInter : ∀ l : Fin C, Fin (N l) → ΩQ₁)
    (l : Fin C) :
    qhetFedClusterModel stochGrad Q₁ μ τ γ w₀ ξIntra uIntra ξLoc uInter l =
      let wTau := qhetFedIntraTraj stochGrad Q₁ μ τ w₀ ξIntra uIntra l τ le_rfl
      wTau + (N l : ℝ)⁻¹ • ∑ n : Fin (N l),
        Q₁ (qhetFedLocalTraj (stochGrad l n) μ γ wTau (ξLoc l n) γ le_rfl - wTau)
          (uInter l n) := rfl

/-- Single global inter-set round `w_{t+1}` of `QHetFed`:
`w_{t+1} = w_t + (1 / N) ∑_{l=1}^C N_l Q_2(w_{t+1}^l - w_t)`. -/
def qhetFedRound {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    (stochGrad : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (ξIntra : ∀ l : Fin C, Fin (N l) → Fin τ → Ωξ)
    (uIntra : ∀ l : Fin C, Fin (N l) → Fin τ → ΩQ₁)
    (ξLoc : ∀ l : Fin C, Fin (N l) → Fin γ → Ωξ)
    (uInter : ∀ l : Fin C, Fin (N l) → ΩQ₁)
    (uCloud : Fin C → ΩQ₂) : EuclideanSpace ℝ (Fin d) :=
  w₀ + (totalDevices N : ℝ)⁻¹ • ∑ l : Fin C, (N l : ℝ) •
    Q₂ (qhetFedClusterModel stochGrad Q₁ μ τ γ w₀ ξIntra uIntra ξLoc uInter l - w₀) (uCloud l)

/-- Definitional expansion of `qhetFedRound`. -/
theorem qhetFedRound_def {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    (stochGrad : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (ξIntra : ∀ l : Fin C, Fin (N l) → Fin τ → Ωξ)
    (uIntra : ∀ l : Fin C, Fin (N l) → Fin τ → ΩQ₁)
    (ξLoc : ∀ l : Fin C, Fin (N l) → Fin γ → Ωξ)
    (uInter : ∀ l : Fin C, Fin (N l) → ΩQ₁)
    (uCloud : Fin C → ΩQ₂) :
    qhetFedRound stochGrad Q₁ Q₂ μ τ γ w₀ ξIntra uIntra ξLoc uInter uCloud =
      w₀ + (totalDevices N : ℝ)⁻¹ • ∑ l : Fin C, (N l : ℝ) •
        Q₂ (qhetFedClusterModel stochGrad Q₁ μ τ γ w₀ ξIntra uIntra ξLoc uInter l - w₀)
          (uCloud l) := rfl

/-- `T`-round global iterate sequence `w_T` of `QHetFed` starting from `w₀`. -/
def qhetFedIter {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    (stochGrad : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (ξIntra : ℕ → ∀ l : Fin C, Fin (N l) → Fin τ → Ωξ)
    (uIntra : ℕ → ∀ l : Fin C, Fin (N l) → Fin τ → ΩQ₁)
    (ξLoc : ℕ → ∀ l : Fin C, Fin (N l) → Fin γ → Ωξ)
    (uInter : ℕ → ∀ l : Fin C, Fin (N l) → ΩQ₁)
    (uCloud : ℕ → Fin C → ΩQ₂) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => w₀
  | t + 1 =>
      qhetFedRound stochGrad Q₁ Q₂ μ τ γ
        (qhetFedIter stochGrad Q₁ Q₂ μ τ γ w₀ ξIntra uIntra ξLoc uInter uCloud t)
        (ξIntra t) (uIntra t) (ξLoc t) (uInter t) (uCloud t)

/-- At `t = 0`, `qhetFedIter` equals the initial model `w₀`. -/
@[simp, grind =]
theorem qhetFedIter_zero {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    (stochGrad : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (ξIntra : ℕ → ∀ l : Fin C, Fin (N l) → Fin τ → Ωξ)
    (uIntra : ℕ → ∀ l : Fin C, Fin (N l) → Fin τ → ΩQ₁)
    (ξLoc : ℕ → ∀ l : Fin C, Fin (N l) → Fin γ → Ωξ)
    (uInter : ℕ → ∀ l : Fin C, Fin (N l) → ΩQ₁)
    (uCloud : ℕ → Fin C → ΩQ₂) :
    qhetFedIter stochGrad Q₁ Q₂ μ τ γ w₀ ξIntra uIntra ξLoc uInter uCloud 0 = w₀ := rfl

/-- At step `t + 1`, `qhetFedIter` advances via `qhetFedRound`. -/
theorem qhetFedIter_succ {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    (stochGrad : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (ξIntra : ℕ → ∀ l : Fin C, Fin (N l) → Fin τ → Ωξ)
    (uIntra : ℕ → ∀ l : Fin C, Fin (N l) → Fin τ → ΩQ₁)
    (ξLoc : ℕ → ∀ l : Fin C, Fin (N l) → Fin γ → Ωξ)
    (uInter : ℕ → ∀ l : Fin C, Fin (N l) → ΩQ₁)
    (uCloud : ℕ → Fin C → ΩQ₂) (t : ℕ) :
    qhetFedIter stochGrad Q₁ Q₂ μ τ γ w₀ ξIntra uIntra ξLoc uInter uCloud (t + 1) =
      qhetFedRound stochGrad Q₁ Q₂ μ τ γ
        (qhetFedIter stochGrad Q₁ Q₂ μ τ γ w₀ ξIntra uIntra ξLoc uInter uCloud t)
        (ξIntra t) (uIntra t) (ξLoc t) (uInter t) (uCloud t) := rfl

/-- Intra-set cluster trajectory `w_{i,t}^l` (`i = 0, ..., τ`) of `Hier-Local-QSGD`, where each
intra-set round runs `γ` local SGD steps per device and aggregates `Q_1`-quantized model deltas at
the edge server. -/
def hierLocalClusterTraj {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
    (stochGrad : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (ξBatch : ∀ l : Fin C, Fin (N l) → Fin τ → Fin γ → Ωξ)
    (uEdge : ∀ l : Fin C, Fin (N l) → Fin τ → ΩQ₁) :
    (l : Fin C) → (k : ℕ) → k ≤ τ → EuclideanSpace ℝ (Fin d)
  | _, 0, _ => w₀
  | l, i + 1, hi =>
      let wPrev := hierLocalClusterTraj stochGrad Q₁ μ τ γ w₀ ξBatch uEdge l i
        (Nat.le_of_succ_le hi)
      wPrev + (N l : ℝ)⁻¹ • ∑ n : Fin (N l),
        let wEnd := qhetFedLocalTraj (stochGrad l n) μ γ wPrev (ξBatch l n ⟨i, hi⟩) γ le_rfl
        Q₁ (wEnd - wPrev) (uEdge l n ⟨i, hi⟩)

/-- At step `0`, `hierLocalClusterTraj` equals `w₀`. -/
@[simp, grind =]
theorem hierLocalClusterTraj_zero {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
    (stochGrad : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (ξBatch : ∀ l : Fin C, Fin (N l) → Fin τ → Fin γ → Ωξ)
    (uEdge : ∀ l : Fin C, Fin (N l) → Fin τ → ΩQ₁)
    (l : Fin C) (h0 : 0 ≤ τ) :
    hierLocalClusterTraj stochGrad Q₁ μ τ γ w₀ ξBatch uEdge l 0 h0 = w₀ := rfl

/-- At step `i + 1`, `hierLocalClusterTraj` advances by one edge-aggregated `γ`-step round. -/
theorem hierLocalClusterTraj_succ {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
    (stochGrad : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (ξBatch : ∀ l : Fin C, Fin (N l) → Fin τ → Fin γ → Ωξ)
    (uEdge : ∀ l : Fin C, Fin (N l) → Fin τ → ΩQ₁)
    (l : Fin C) (i : ℕ) (hi : i + 1 ≤ τ) :
    hierLocalClusterTraj stochGrad Q₁ μ τ γ w₀ ξBatch uEdge l (i + 1) hi =
      let wPrev := hierLocalClusterTraj stochGrad Q₁ μ τ γ w₀ ξBatch uEdge l i
        (Nat.le_of_succ_le hi)
      wPrev + (N l : ℝ)⁻¹ • ∑ n : Fin (N l),
        Q₁ (qhetFedLocalTraj (stochGrad l n) μ γ wPrev (ξBatch l n ⟨i, hi⟩) γ le_rfl - wPrev)
          (uEdge l n ⟨i, hi⟩) := rfl

/-- Single global inter-set round `\bar{w}_{t+1}` of `Hier-Local-QSGD`. -/
def hierLocalRound {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    (stochGrad : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (ξBatch : ∀ l : Fin C, Fin (N l) → Fin τ → Fin γ → Ωξ)
    (uEdge : ∀ l : Fin C, Fin (N l) → Fin τ → ΩQ₁)
    (uCloud : Fin C → ΩQ₂) : EuclideanSpace ℝ (Fin d) :=
  w₀ + (totalDevices N : ℝ)⁻¹ • ∑ l : Fin C, (N l : ℝ) •
    Q₂ (hierLocalClusterTraj stochGrad Q₁ μ τ γ w₀ ξBatch uEdge l τ le_rfl - w₀) (uCloud l)

/-- Definitional expansion of `hierLocalRound`. -/
theorem hierLocalRound_def {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    (stochGrad : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (ξBatch : ∀ l : Fin C, Fin (N l) → Fin τ → Fin γ → Ωξ)
    (uEdge : ∀ l : Fin C, Fin (N l) → Fin τ → ΩQ₁)
    (uCloud : Fin C → ΩQ₂) :
    hierLocalRound stochGrad Q₁ Q₂ μ τ γ w₀ ξBatch uEdge uCloud =
      w₀ + (totalDevices N : ℝ)⁻¹ • ∑ l : Fin C, (N l : ℝ) •
        Q₂ (hierLocalClusterTraj stochGrad Q₁ μ τ γ w₀ ξBatch uEdge l τ le_rfl - w₀)
          (uCloud l) := rfl

/-- `T`-round global iterate sequence `\bar{w}_T` of `Hier-Local-QSGD` starting from `w₀`. -/
def hierLocalIter {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    (stochGrad : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (ξBatch : ℕ → ∀ l : Fin C, Fin (N l) → Fin τ → Fin γ → Ωξ)
    (uEdge : ℕ → ∀ l : Fin C, Fin (N l) → Fin τ → ΩQ₁)
    (uCloud : ℕ → Fin C → ΩQ₂) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => w₀
  | t + 1 =>
      hierLocalRound stochGrad Q₁ Q₂ μ τ γ
        (hierLocalIter stochGrad Q₁ Q₂ μ τ γ w₀ ξBatch uEdge uCloud t)
        (ξBatch t) (uEdge t) (uCloud t)

/-- At `t = 0`, `hierLocalIter` equals the initial model `w₀`. -/
@[simp, grind =]
theorem hierLocalIter_zero {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    (stochGrad : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (ξBatch : ℕ → ∀ l : Fin C, Fin (N l) → Fin τ → Fin γ → Ωξ)
    (uEdge : ℕ → ∀ l : Fin C, Fin (N l) → Fin τ → ΩQ₁)
    (uCloud : ℕ → Fin C → ΩQ₂) :
    hierLocalIter stochGrad Q₁ Q₂ μ τ γ w₀ ξBatch uEdge uCloud 0 = w₀ := rfl

/-- At step `t + 1`, `hierLocalIter` advances via `hierLocalRound`. -/
theorem hierLocalIter_succ {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    (stochGrad : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (ξBatch : ℕ → ∀ l : Fin C, Fin (N l) → Fin τ → Fin γ → Ωξ)
    (uEdge : ℕ → ∀ l : Fin C, Fin (N l) → Fin τ → ΩQ₁)
    (uCloud : ℕ → Fin C → ΩQ₂) (t : ℕ) :
    hierLocalIter stochGrad Q₁ Q₂ μ τ γ w₀ ξBatch uEdge uCloud (t + 1) =
      hierLocalRound stochGrad Q₁ Q₂ μ τ γ
        (hierLocalIter stochGrad Q₁ Q₂ μ τ γ w₀ ξBatch uEdge uCloud t)
        (ξBatch t) (uEdge t) (uCloud t) := rfl

end Algorithms

end Papers.arxiv_2403_01540
