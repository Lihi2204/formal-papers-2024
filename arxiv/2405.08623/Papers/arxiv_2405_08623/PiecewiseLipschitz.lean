module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sebastian Allmeier and Nicolas Gast,
"Accuracy of the Graphon Mean Field Approximation for Interacting Particle Systems",
arXiv:2405.08623 (v1), https://arxiv.org/abs/2405.08623v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2405_08623/README.md.
-/

public import Papers.arxiv_2405_08623.KernelOperator

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Piecewise Lipschitz Kernels, Deterministic Sampling, and Error Envelopes

Half-open `(0, 1]` partitions, piecewise Lipschitz regularity, deterministic graphon sampling,
the large-enough-`N` threshold, and stochastic sampling error envelopes for Allmeier and Gast
(`arXiv:2405.08623v1`).

## Main declarations

- `IocPartition`, `trivialIocPartition`, `IsPiecewiseLipschitzOn`, `IsPiecewiseLipschitz1D`,
  `IsPiecewiseLipschitzOn.aestronglyMeasurable`, `IsPiecewiseLipschitzOn.isBoundedKernelOnIoc`.
- `detSampleMatrix`, `detSampleKernel`, `IsLargeEnoughN`, `graphonPsi`, `graphonPsiHighProb`,
  `graphonPsi_two_div_eq`.

## Source correspondence

- `arXiv:2405.08623v1`, Section 3.1:
  `IocPartition`, `trivialIocPartition`, `IsPiecewiseLipschitzOn`, `IsPiecewiseLipschitz1D`.
- `arXiv:2405.08623v1`, Section 3.2:
  `detSampleMatrix`, `detSampleKernel`.
- `arXiv:2405.08623v1`, Section 3.3, and Corollary 2:
  `IsLargeEnoughN`, `graphonPsi`, `graphonPsiHighProb`, `graphonPsi_two_div_eq`.

## Formalization Notes

- In `arXiv:2405.08623v1`, Definition 1, the endpoint
  display writes `0 = a_0 < a_1 < ... < a_{K_G} = 0` while indexing blocks by `k_1, k_2 \in [K+1]`
  (and `{0..K_G}` in Definition 2, with `K = 0` denoting a single globally Lipschitz block on
  `(0, 1]` in Lemma 8). `IocPartition K` formalizes the intended partition into `K + 1` half-open
  subintervals `(a_i, a_{i+1}]` with `0 = a_0 < a_1 < ... < a_{K+1} = 1`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_08623

open Finset Function MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Partitions of `(0, 1]` and Piecewise Lipschitz Kernels -/

/-- A partition of `(0, 1]` into `K + 1` non-overlapping half-open subintervals
`(a_i, a_{i+1}]` with `0 = a_0 < a_1 < ... < a_{K+1} = 1`. -/
@[ext]
structure IocPartition (K : ℕ) where
  /-- Strictly increasing partition endpoints `a : Fin (K + 2) → ℝ`. -/
  a : Fin (K + 2) → ℝ
  /-- Left endpoint `a 0 = 0`. -/
  a_zero : a 0 = 0
  /-- Right endpoint `a (Fin.last (K + 1)) = 1`. -/
  a_last : a (Fin.last (K + 1)) = 1
  /-- Strict monotonicity of endpoints. -/
  strictMono : StrictMono a

namespace IocPartition

/-- The `i`-th half-open cell `(a_i, a_{i+1}]` of a partition `P : IocPartition K`. -/
def cell {K : ℕ} (P : IocPartition K) (i : Fin (K + 1)) : Set ℝ :=
  Set.Ioc (P.a i.castSucc) (P.a i.succ)

/-- Definitional unfolding of `IocPartition.cell`. -/
lemma cell_def {K : ℕ} (P : IocPartition K) (i : Fin (K + 1)) :
    P.cell i = Set.Ioc (P.a i.castSucc) (P.a i.succ) := rfl

@[simp, grind =]
lemma mem_cell {K : ℕ} (P : IocPartition K) (i : Fin (K + 1)) (u : ℝ) :
    u ∈ P.cell i ↔ P.a i.castSucc < u ∧ u ≤ P.a i.succ := Iff.rfl

@[measurability]
lemma measurableSet_cell {K : ℕ} (P : IocPartition K) (i : Fin (K + 1)) :
    MeasurableSet (P.cell i) := measurableSet_Ioc

lemma a_nonneg {K : ℕ} (P : IocPartition K) (i : Fin (K + 2)) : 0 ≤ P.a i := by
  simpa only [P.a_zero] using P.strictMono.monotone (Fin.zero_le i)

lemma a_le_one {K : ℕ} (P : IocPartition K) (i : Fin (K + 2)) : P.a i ≤ 1 := by
  simpa only [P.a_last] using P.strictMono.monotone (Fin.le_last i)

lemma cell_subset_Ioc {K : ℕ} (P : IocPartition K) (i : Fin (K + 1)) :
    P.cell i ⊆ Set.Ioc (0 : ℝ) 1 := fun _ ⟨h1, h2⟩ ↦
  ⟨(P.a_nonneg i.castSucc).trans_lt h1, h2.trans (P.a_le_one i.succ)⟩

lemma disjoint_cell {K : ℕ} (P : IocPartition K) {i j : Fin (K + 1)} (hij : i ≠ j) :
    Disjoint (P.cell i) (P.cell j) := by
  rw [Set.disjoint_left]; intro u ⟨hi1, hi2⟩ ⟨hj1, hj2⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hle : P.a i.succ ≤ P.a j.castSucc :=
      P.strictMono.monotone (by change i.1 + 1 ≤ j.1; omega)
    exact (hi2.trans hle).not_gt hj1
  · have hle : P.a j.succ ≤ P.a i.castSucc :=
      P.strictMono.monotone (by change j.1 + 1 ≤ i.1; omega)
    exact (hj2.trans hle).not_gt hi1

lemma pairwiseDisjoint_cell {K : ℕ} (P : IocPartition K) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin (K + 1))) P.cell :=
  fun _ _ _ _ hij ↦ P.disjoint_cell hij

private lemma iUnion_cell_exists {K : ℕ} (P : IocPartition K) {u : ℝ} (hu1 : u ≤ 1) :
    ∃ n : ℕ, ∃ _ : n < K + 2, u ≤ P.a ⟨n, by assumption⟩ :=
  ⟨K + 1, Nat.lt_succ_self _, by simpa only [Fin.last] using P.a_last ▸ hu1⟩

lemma iUnion_cell {K : ℕ} (P : IocPartition K) :
    (⋃ i : Fin (K + 1), P.cell i) = Set.Ioc (0 : ℝ) 1 := by
  ext u; simp only [Set.mem_iUnion]
  refine ⟨fun ⟨i, hi⟩ ↦ P.cell_subset_Ioc i hi, fun ⟨hu0, hu1⟩ ↦ ?_⟩
  classical
  have hex := iUnion_cell_exists P hu1
  have hj₀_spec := Nat.find_spec hex
  have hj₀_pos : 0 < Nat.find hex := by
    by_contra h0
    rcases hj₀_spec with ⟨hn, hle⟩
    have h0le : u ≤ P.a 0 := by
      have : (⟨Nat.find hex, hn⟩ : Fin (K + 2)) = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
      rwa [this] at hle
    exact hu0.not_ge (P.a_zero ▸ h0le)
  rcases hj₀_spec with ⟨hn, hle⟩
  let i : Fin (K + 1) := ⟨Nat.find hex - 1, by omega⟩
  refine ⟨i, ?_, ?_⟩
  · by_contra hnot
    have hlt_prev : Nat.find hex - 1 < Nat.find hex := Nat.sub_lt hj₀_pos zero_lt_one
    exact Nat.find_min hex hlt_prev ⟨Nat.lt_trans hlt_prev hn, le_of_not_gt hnot⟩
  · have hsucc : i.succ = ⟨Nat.find hex, hn⟩ := by
      ext; dsimp only [i, Fin.succ]; exact Nat.sub_add_cancel hj₀_pos
    simpa only [hsucc] using hle

/-- Minimum cell width `min_{i} (a_{i+1} - a_i)` of a partition `P : IocPartition K`. -/
def minWidth {K : ℕ} (P : IocPartition K) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i : Fin (K + 1) ↦ P.a i.succ - P.a i.castSucc

/-- Definitional unfolding of `IocPartition.minWidth`. -/
lemma minWidth_def {K : ℕ} (P : IocPartition K) :
    P.minWidth =
      Finset.univ.inf' Finset.univ_nonempty fun i : Fin (K + 1) ↦ P.a i.succ - P.a i.castSucc := rfl

lemma minWidth_pos {K : ℕ} (P : IocPartition K) : 0 < P.minWidth := by
  rw [minWidth_def, Finset.lt_inf'_iff]
  exact fun i _ ↦ sub_pos.mpr (P.strictMono i.castSucc_lt_succ)

lemma minWidth_le_width {K : ℕ} (P : IocPartition K) (i : Fin (K + 1)) :
    P.minWidth ≤ P.a i.succ - P.a i.castSucc := Finset.inf'_le _ (Finset.mem_univ i)

end IocPartition

/-- Canonical single-block trivial partition `0 = a₀ < a₁ = 1` on `(0, 1]`. -/
def trivialIocPartition : IocPartition 0 where
  a := ![0, 1]
  a_zero := rfl
  a_last := rfl
  strictMono := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all

@[simp, grind =]
lemma trivialIocPartition_cell : trivialIocPartition.cell 0 = Set.Ioc (0 : ℝ) 1 := rfl

@[simp, grind =]
lemma trivialIocPartition_minWidth : trivialIocPartition.minWidth = 1 := by
  rw [IocPartition.minWidth_def]; simp [trivialIocPartition]

/-- A kernel `B : ℝ → ℝ → ℝ` is piecewise Lipschitz with constant `L` on the partition `P`. -/
def IsPiecewiseLipschitzOn {K : ℕ} (P : IocPartition K) (L : ℝ) (B : ℝ → ℝ → ℝ) : Prop :=
  0 ≤ L ∧ ∀ i j : Fin (K + 1), ∀ u ∈ P.cell i, ∀ u' ∈ P.cell i,
    ∀ v ∈ P.cell j, ∀ v' ∈ P.cell j, |B u v - B u' v'| ≤ L * (|u - u'| + |v - v'|)

/-- Definitional unfolding of `IsPiecewiseLipschitzOn`. -/
lemma isPiecewiseLipschitzOn_def {K : ℕ} (P : IocPartition K) (L : ℝ) (B : ℝ → ℝ → ℝ) :
    IsPiecewiseLipschitzOn P L B ↔
      0 ≤ L ∧ ∀ i j : Fin (K + 1), ∀ u ∈ P.cell i, ∀ u' ∈ P.cell i,
        ∀ v ∈ P.cell j, ∀ v' ∈ P.cell j, |B u v - B u' v'| ≤ L * (|u - u'| + |v - v'|) := Iff.rfl

/-- One-dimensional piecewise Lipschitz regularity on a partition `P : IocPartition K`. -/
def IsPiecewiseLipschitz1D {K : ℕ} (P : IocPartition K) (L : ℝ) (g : ℝ → ℝ) : Prop :=
  0 ≤ L ∧ ∀ i : Fin (K + 1), ∀ u ∈ P.cell i, ∀ u' ∈ P.cell i, |g u - g u'| ≤ L * |u - u'|

/-- Definitional unfolding of `IsPiecewiseLipschitz1D`. -/
lemma isPiecewiseLipschitz1D_def {K : ℕ} (P : IocPartition K) (L : ℝ) (g : ℝ → ℝ) :
    IsPiecewiseLipschitz1D P L g ↔
      0 ≤ L ∧ ∀ i : Fin (K + 1), ∀ u ∈ P.cell i, ∀ u' ∈ P.cell i, |g u - g u'| ≤ L * |u - u'| :=
  Iff.rfl

private lemma continuousOn_of_lipschitz_prod {r : ℝ → ℝ → ℝ} {s t : Set ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ u ∈ s, ∀ u' ∈ s, ∀ v ∈ t, ∀ v' ∈ t,
      |r u v - r u' v'| ≤ L * (|u - u'| + |v - v'|)) :
    ContinuousOn (Function.uncurry r) (s ×ˢ t) := by
  rw [Metric.continuousOn_iff]
  intro ⟨u, v⟩ ⟨hu, hv⟩ ε hε
  refine ⟨ε / (2 * (L + 1)), by positivity, fun ⟨u', v'⟩ ⟨hu', hv'⟩ hdist ↦ ?_⟩
  have hu_d : |u' - u| ≤ dist (u', v') (u, v) := by rw [← Real.dist_eq]; exact le_max_left _ _
  have hv_d : |v' - v| ≤ dist (u', v') (u, v) := by rw [← Real.dist_eq]; exact le_max_right _ _
  have h2L : 2 * L * dist (u', v') (u, v) < ε := by
    have h2L1 : (0 : ℝ) < 2 * (L + 1) := by linarith
    have hnonneg : 0 ≤ dist (u', v') (u, v) := dist_nonneg
    calc 2 * L * dist (u', v') (u, v)
        ≤ 2 * (L + 1) * dist (u', v') (u, v) := by gcongr; linarith
      _ < 2 * (L + 1) * (ε / (2 * (L + 1))) := mul_lt_mul_of_pos_left hdist h2L1
      _ = ε := by field_simp [h2L1.ne']
  calc dist (r u' v') (r u v) = |r u' v' - r u v| := Real.dist_eq _ _
    _ ≤ L * (|u' - u| + |v' - v|) := hlip u' hu' u hu v' hv' v hv
    _ ≤ L * (dist (u', v') (u, v) + dist (u', v') (u, v)) := by gcongr
    _ = 2 * L * dist (u', v') (u, v) := by ring
    _ < ε := h2L

lemma IsPiecewiseLipschitzOn.aestronglyMeasurable {K : ℕ} {P : IocPartition K} {L : ℝ}
    {B : ℝ → ℝ → ℝ} (hB : IsPiecewiseLipschitzOn P L B) :
    AEStronglyMeasurable (Function.uncurry B) (unitIocMeasure.prod unitIocMeasure) := by
  have hpiece : ∀ p : Fin (K + 1) × Fin (K + 1),
      AEStronglyMeasurable (fun z : ℝ × ℝ ↦
        (P.cell p.1 ×ˢ P.cell p.2).indicator (Function.uncurry B) z)
        (unitIocMeasure.prod unitIocMeasure) := fun ⟨i, j⟩ ↦ by
    have hm := (P.measurableSet_cell i).prod (P.measurableSet_cell j)
    exact (aestronglyMeasurable_indicator_iff hm).mpr <|
      (continuousOn_of_lipschitz_prod hB.1
        (fun u hu u' hu' v hv v' hv' ↦ hB.2 i j u hu u' hu' v hv v' hv')).aestronglyMeasurable hm
  have hsum_meas : AEStronglyMeasurable
      (fun z : ℝ × ℝ ↦ ∑ p : Fin (K + 1) × Fin (K + 1),
        (P.cell p.1 ×ˢ P.cell p.2).indicator (Function.uncurry B) z)
      (unitIocMeasure.prod unitIocMeasure) :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun p _ ↦ hpiece p
  refine hsum_meas.congr ?_
  have hprod_ae : ∀ᵐ z ∂(unitIocMeasure.prod unitIocMeasure),
      z ∈ (Set.Ioc (0 : ℝ) 1) ×ˢ (Set.Ioc (0 : ℝ) 1) :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
      (ae_mem_Ioc_unitIocMeasure.mono fun u hu ↦
        ae_mem_Ioc_unitIocMeasure.mono fun v hv ↦ ⟨hu, hv⟩)
  refine hprod_ae.mono fun z hz ↦ ?_
  have hu := hz.1
  have hv := hz.2
  rw [← P.iUnion_cell, Set.mem_iUnion] at hu hv
  rcases hu with ⟨i, hi⟩; rcases hv with ⟨j, hj⟩
  dsimp only
  rw [Finset.sum_eq_single (i, j)]
  · exact Set.indicator_of_mem (Set.mk_mem_prod hi hj) _
  · intro pq _ hpq
    refine Set.indicator_of_notMem (s := P.cell pq.1 ×ˢ P.cell pq.2) (fun hp_mem ↦ hpq ?_) _
    have hi_eq : pq.1 = i := by
      by_contra h; exact Set.disjoint_left.mp (P.disjoint_cell h) hp_mem.1 hi
    have hj_eq : pq.2 = j := by
      by_contra h; exact Set.disjoint_left.mp (P.disjoint_cell h) hp_mem.2 hj
    exact Prod.ext hi_eq hj_eq
  · intro hij; exact absurd (Finset.mem_univ (i, j)) hij

/-- Any bounded piecewise Lipschitz kernel on `(0, 1]²` belongs to `IsBoundedKernelOnIoc`. -/
theorem IsPiecewiseLipschitzOn.isBoundedKernelOnIoc {K : ℕ} {P : IocPartition K} {L : ℝ}
    {B : ℝ → ℝ → ℝ} (hB : IsPiecewiseLipschitzOn P L B) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, |B u v| ≤ C) :
    IsBoundedKernelOnIoc B := ⟨hB.aestronglyMeasurable, C, hC, hbdd⟩

/-! ### 2. Deterministic Sampling, Large-Enough `N`, and Error Envelopes -/

/-- Deterministic sample matrix `(B (k / N) (l / N))_{k, l}` of a kernel `B`. -/
def detSampleMatrix (B : ℝ → ℝ → ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun k l ↦ B (gridPoint N k) (gridPoint N l)

/-- Definitional unfolding of `detSampleMatrix`. -/
lemma detSampleMatrix_def (B : ℝ → ℝ → ℝ) (N : ℕ) :
    detSampleMatrix B N = fun k l ↦ B (gridPoint N k) (gridPoint N l) := rfl

@[simp, grind =]
lemma detSampleMatrix_apply (B : ℝ → ℝ → ℝ) (N : ℕ) (k l : Fin N) :
    detSampleMatrix B N k l = B (gridPoint N k) (gridPoint N l) := rfl

/-- Deterministic step-kernel discretization `matrixStepKernel (detSampleMatrix B N)` on
`(0, 1]²`. -/
def detSampleKernel (B : ℝ → ℝ → ℝ) (N : ℕ) : ℝ → ℝ → ℝ :=
  matrixStepKernel (detSampleMatrix B N)

/-- Definitional unfolding of `detSampleKernel`. -/
lemma detSampleKernel_def (B : ℝ → ℝ → ℝ) (N : ℕ) :
    detSampleKernel B N = matrixStepKernel (detSampleMatrix B N) := rfl

lemma detSampleKernel_apply_of_mem (B : ℝ → ℝ → ℝ) {N : ℕ} {k l : Fin N} {u v : ℝ}
    (hu : u ∈ iocCell N k) (hv : v ∈ iocCell N l) :
    detSampleKernel B N u v = B (gridPoint N k) (gridPoint N l) :=
  matrixStepKernel_apply_of_mem (detSampleMatrix B N) hu hv

lemma isBoundedKernelOnIoc_detSampleKernel (B : ℝ → ℝ → ℝ) (N : ℕ) :
    IsBoundedKernelOnIoc (detSampleKernel B N) :=
  isBoundedKernelOnIoc_matrixStepKernel (detSampleMatrix B N)

/-- Large-`N` threshold predicate ensuring grid spacing `2 / N` resolves partition widths and
Bernstein concentration tolerances. -/
def IsLargeEnoughN {K_G : ℕ} (P : IocPartition K_G) (L_G : ℝ) (G : ℝ → ℝ → ℝ)
    (δ : ℝ) (N : ℕ) : Prop :=
  0 < N ∧ δ < Real.exp (-1) ∧ 2 / (N : ℝ) < P.minWidth ∧
    Real.log (2 * (N : ℝ) / δ) / (N : ℝ) + (2 * (K_G : ℝ) + 3 * L_G) / (N : ℝ) <
      sSup ((fun u ↦ ∫ v, G u v ∂unitIocMeasure) '' Set.Ioc (0 : ℝ) 1) ∧
    (N : ℝ) * Real.exp (-(N : ℝ) / 5) < δ

/-- Definitional unfolding of `IsLargeEnoughN`. -/
lemma isLargeEnoughN_def {K_G : ℕ} (P : IocPartition K_G) (L_G : ℝ) (G : ℝ → ℝ → ℝ)
    (δ : ℝ) (N : ℕ) :
    IsLargeEnoughN P L_G G δ N ↔
      0 < N ∧ δ < Real.exp (-1) ∧ 2 / (N : ℝ) < P.minWidth ∧
        Real.log (2 * (N : ℝ) / δ) / (N : ℝ) + (2 * (K_G : ℝ) + 3 * L_G) / (N : ℝ) <
          sSup ((fun u ↦ ∫ v, G u v ∂unitIocMeasure) '' Set.Ioc (0 : ℝ) 1) ∧
        (N : ℝ) * Real.exp (-(N : ℝ) / 5) < δ := Iff.rfl

/-- High-probability operator-norm error envelope `ψ_{δ, G}(N)` for stochastic graph sampling. -/
def graphonPsi (K_G : ℕ) (L_G δ : ℝ) (N : ℕ) : ℝ :=
  Real.sqrt (4 * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)) +
    2 * Real.sqrt ((L_G ^ 2 - (K_G : ℝ) ^ 2) / (N : ℝ) ^ 2 + (K_G : ℝ) / (N : ℝ))

/-- Definitional unfolding of `graphonPsi`. -/
lemma graphonPsi_def (K_G : ℕ) (L_G δ : ℝ) (N : ℕ) :
    graphonPsi K_G L_G δ N =
      Real.sqrt (4 * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)) +
        2 * Real.sqrt ((L_G ^ 2 - (K_G : ℝ) ^ 2) / (N : ℝ) ^ 2 + (K_G : ℝ) / (N : ℝ)) := rfl

/-- Specialized high-probability error envelope `ψ_G(N) = ψ_{2/N, G}(N)` at failure level
`2 / N`. -/
def graphonPsiHighProb (K_G : ℕ) (L_G : ℝ) (N : ℕ) : ℝ :=
  Real.sqrt (8 * Real.log (N : ℝ) / (N : ℝ)) +
    2 * Real.sqrt ((L_G ^ 2 - (K_G : ℝ) ^ 2) / (N : ℝ) ^ 2 + (K_G : ℝ) / (N : ℝ))

/-- Definitional unfolding of `graphonPsiHighProb`. -/
lemma graphonPsiHighProb_def (K_G : ℕ) (L_G : ℝ) (N : ℕ) :
    graphonPsiHighProb K_G L_G N =
      Real.sqrt (8 * Real.log (N : ℝ) / (N : ℝ)) +
        2 * Real.sqrt ((L_G ^ 2 - (K_G : ℝ) ^ 2) / (N : ℝ) ^ 2 + (K_G : ℝ) / (N : ℝ)) := rfl

/-- Substitution `δ = 2 / N` reduces `graphonPsi K_G L_G (2 / N) N` to `graphonPsiHighProb`. -/
theorem graphonPsi_two_div_eq (K_G : ℕ) (L_G : ℝ) {N : ℕ} (hN : 0 < N) :
    graphonPsi K_G L_G (2 / (N : ℝ)) N = graphonPsiHighProb K_G L_G N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [graphonPsi_def, graphonPsiHighProb_def]
  have hlog : 4 * Real.log (2 * (N : ℝ) / (2 / (N : ℝ))) / (N : ℝ) =
      8 * Real.log (N : ℝ) / (N : ℝ) := by
    rw [show 2 * (N : ℝ) / (2 / (N : ℝ)) = (N : ℝ) ^ 2 by field_simp [hNpos.ne'],
      Real.log_pow]; push_cast; ring
  rw [hlog]

lemma IsLargeEnoughN.pos_delta {K_G : ℕ} {P : IocPartition K_G} {L_G : ℝ} {G : ℝ → ℝ → ℝ}
    {δ : ℝ} {N : ℕ} (hN : IsLargeEnoughN P L_G G δ N) : 0 < δ :=
  (mul_pos (Nat.cast_pos.mpr hN.1) (Real.exp_pos _)).trans hN.2.2.2.2

lemma IsLargeEnoughN.two_mul_succ_lt {K_G : ℕ} {P : IocPartition K_G} {L_G : ℝ} {G : ℝ → ℝ → ℝ}
    {δ : ℝ} {N : ℕ} (hN : IsLargeEnoughN P L_G G δ N) : 2 * (K_G + 1) < N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN.1
  have htele (n : ℕ) (f : Fin (n + 1) → ℝ) :
      ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      have ih' := ih (fun k ↦ f k.castSucc)
      change (∑ i : Fin n, (f i.castSucc.succ - f i.castSucc.castSucc)) +
          (f (Fin.last n).succ - f (Fin.last n).castSucc) = f (Fin.last (n + 1)) - f 0
      have heq_sum : ∑ i : Fin n, (f i.castSucc.succ - f i.castSucc.castSucc) =
          ∑ i : Fin n, ((fun k ↦ f k.castSucc) i.succ - (fun k ↦ f k.castSucc) i.castSucc) :=
        Finset.sum_congr rfl fun i _ ↦ rfl
      rw [heq_sum, ih']
      change f (Fin.last n).castSucc - f (0 : Fin (n + 1)).castSucc +
          (f (Fin.last n).succ - f (Fin.last n).castSucc) = f (Fin.last (n + 1)) - f 0
      have hsucc : (Fin.last n).succ = Fin.last (n + 1) := Fin.succ_last n
      have hzero : (0 : Fin (n + 1)).castSucc = 0 := Fin.castSucc_zero
      rw [hsucc, hzero]
      ring
  have hsum : ((K_G : ℝ) + 1) * P.minWidth ≤ 1 := by
    calc ((K_G : ℝ) + 1) * P.minWidth
        = ∑ _i : Fin (K_G + 1), P.minWidth := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
      _ ≤ ∑ i : Fin (K_G + 1), (P.a i.succ - P.a i.castSucc) :=
          Finset.sum_le_sum fun i _ ↦ P.minWidth_le_width i
      _ = P.a (Fin.last (K_G + 1)) - P.a 0 := htele (K_G + 1) P.a
      _ = 1 := by rw [P.a_last, P.a_zero, sub_zero]
  have hmin_le : P.minWidth ≤ 1 / ((K_G : ℝ) + 1) :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < (K_G : ℝ) + 1)).mpr (by linarith)
  have hlt : 2 / (N : ℝ) < 1 / ((K_G : ℝ) + 1) := hN.2.2.1.trans_le hmin_le
  rw [div_lt_div_iff₀ hNpos (by positivity)] at hlt
  exact_mod_cast (by linarith : 2 * ((K_G : ℝ) + 1) < (N : ℝ))

lemma IsLargeEnoughN.radicand_nonneg {K_G : ℕ} {P : IocPartition K_G} {L_G : ℝ} {G : ℝ → ℝ → ℝ}
    {δ : ℝ} {N : ℕ} (hN : IsLargeEnoughN P L_G G δ N) :
    0 ≤ (L_G ^ 2 - (K_G : ℝ) ^ 2) / (N : ℝ) ^ 2 + (K_G : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN.1
  have hKltN : (K_G : ℝ) ≤ (N : ℝ) := by
    have h := hN.two_mul_succ_lt; exact_mod_cast (by omega : K_G ≤ N)
  have heq : (L_G ^ 2 - (K_G : ℝ) ^ 2) / (N : ℝ) ^ 2 + (K_G : ℝ) / (N : ℝ) =
      (L_G ^ 2 + (K_G : ℝ) * ((N : ℝ) - (K_G : ℝ))) / (N : ℝ) ^ 2 := by
    field_simp [hNpos.ne']; ring
  rw [heq]
  exact div_nonneg (add_nonneg (sq_nonneg L_G) (mul_nonneg (Nat.cast_nonneg _)
    (sub_nonneg.mpr hKltN))) (sq_nonneg _)


end Papers.arxiv_2405_08623
