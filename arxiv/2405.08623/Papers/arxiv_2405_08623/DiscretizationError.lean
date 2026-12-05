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

public import Papers.arxiv_2405_08623.PiecewiseLipschitz

import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Piecewise Lipschitz Discretization Error Bounds

One-dimensional and two-dimensional uniform-grid discretization error bounds for piecewise
Lipschitz functions, bounded kernels, and `[0, 1]`-valued weight graphons for Allmeier and Gast
(`arXiv:2405.08623v1`).

## Main declarations

- **1D step discretization**: `IsPiecewiseLipschitz1D.aestronglyMeasurable`, `detSampleVec`,
  `detSampleFun1D`, `abs_sub_detSampleFun1D_le_of_gridAligned`,
  `integral_sq_sub_detSampleFun1D_le_of_gridAligned`, `integral_sq_sub_detSampleFun1D_le`,
  `norm_toUnitIocL2_sub_vecStepL2_detSampleVec_le_of_gridAligned`,
  `norm_toUnitIocL2_sub_vecStepL2_detSampleVec_le`.
- **Grid alignment and bad-cell counting**: `IsGridAlignedPartition`,
  `isGridAlignedPartition_trivialIocPartition`, `exists_good_iocCells`.
- **2D kernel and graphon discretization bounds**: `abs_sub_detSampleKernel_le_of_gridAligned`,
  `kernelL2OpNorm_sub_detSampleKernel_le_of_gridAligned`,
  `integral_abs_integral_sub_detSampleKernel_mul_le_of_gridAligned`,
  `integral_abs_integral_sub_detSampleKernel_mul_le_of_trivialPartition`,
  `kernelL2OpNorm_sub_detSampleKernel_le`, `integral_sq_sub_detSampleKernel_le_of_two_mul_le`,
  `kernelL2OpNorm_sub_detSampleKernel_le_of_two_mul_le`,
  `integral_abs_integral_sub_detSampleKernel_mul_le_of_two_mul_le`,
  `integral_abs_integral_sub_detSampleKernel_mul_le_of_isLargeEnoughN`,
  `integral_sq_sub_detSampleKernel_le_of_isWeightGraphon`,
  `kernelL2OpNorm_sub_detSampleKernel_le_of_isWeightGraphon`.

## Source correspondence

- `arXiv:2405.08623v1`, Section 3.3, deterministic term:
  `integral_sq_sub_detSampleKernel_le_of_isWeightGraphon`,
  `kernelL2OpNorm_sub_detSampleKernel_le_of_isWeightGraphon`.
- `arXiv:2405.08623v1`, Section 4.4:
  `IsGridAlignedPartition`, `kernelL2OpNorm_sub_detSampleKernel_le_of_gridAligned`.
- `arXiv:2405.08623v1`, Appendix A.4:
  `exists_good_iocCells`, `integral_sq_sub_detSampleKernel_le_of_two_mul_le`,
  `kernelL2OpNorm_sub_detSampleKernel_le_of_two_mul_le`,
  `integral_abs_integral_sub_detSampleKernel_mul_le_of_two_mul_le`,
  `integral_abs_integral_sub_detSampleKernel_mul_le_of_isLargeEnoughN`,
  `integral_abs_integral_sub_detSampleKernel_mul_le_of_trivialPartition`.

## Formalization Notes

- In `arXiv:2405.08623v1`, Appendix A.4, the
  Cauchy–Schwarz display omits the outer square root on `L²((0, 1])`, writing the upper bound as
  `(2 L_B + 16 C_B^2 K) / N - 16 C_B^2 K^2 / N^2` rather than
  `√(4 L_B^2 / N^2 + 16 C_B^2 K / N - 16 C_B^2 K^2 / N^2)`. For `K = 0` both expressions coincide
  at `2 L_B / N`; for `K ≥ 1` we establish the squared Hilbert–Schmidt bound
  `4 L_B^2 / N^2 + 16 C_B^2 K / N - 16 C_B^2 K^2 / N^2` and its square-root `L²` operator-norm
  and `L¹`-of-`L²` consequences.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_08623

open Finset Function MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. 1D Piecewise Lipschitz Measurability and Step Discretization -/

private lemma continuousOn_of_lipschitz_1d {g : ℝ → ℝ} {s : Set ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ u ∈ s, ∀ u' ∈ s, |g u - g u'| ≤ L * |u - u'|) :
    ContinuousOn g s := by
  rw [Metric.continuousOn_iff]; intro u hu ε hε
  have hL1 : 0 < L + 1 := by linarith
  refine ⟨ε / (L + 1), div_pos hε hL1, fun u' hu' hdist ↦ ?_⟩
  calc dist (g u') (g u) = |g u' - g u| := Real.dist_eq _ _
    _ ≤ L * |u' - u| := hlip u' hu' u hu
    _ = L * dist u' u := by rw [← Real.dist_eq]
    _ ≤ (L + 1) * dist u' u := by gcongr; linarith
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hdist hL1
    _ = ε := by field_simp [hL1.ne']

/-- Any one-dimensional piecewise Lipschitz function on `(0, 1]` is almost everywhere strongly
measurable with respect to `unitIocMeasure`. -/
theorem IsPiecewiseLipschitz1D.aestronglyMeasurable {K : ℕ} {P : IocPartition K} {L : ℝ}
    {g : ℝ → ℝ} (hg : IsPiecewiseLipschitz1D P L g) :
    AEStronglyMeasurable g unitIocMeasure := by
  rcases (isPiecewiseLipschitz1D_def P L g).mp hg with ⟨hL, hlip⟩
  have hpiece (i : Fin (K + 1)) :
      AEStronglyMeasurable (fun u : ℝ ↦ (P.cell i).indicator g u) unitIocMeasure :=
    (aestronglyMeasurable_indicator_iff (P.measurableSet_cell i)).mpr <|
      (continuousOn_of_lipschitz_1d hL (hlip i)).aestronglyMeasurable (P.measurableSet_cell i)
  refine (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ hpiece i).congr
    (ae_mem_Ioc_unitIocMeasure.mono fun u hu ↦ ?_)
  rw [← P.iUnion_cell, Set.mem_iUnion] at hu; rcases hu with ⟨i, hi⟩; dsimp only
  rw [Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hi _
  · intro j _ hji
    exact Set.indicator_of_notMem
      (fun hj ↦ hji (by by_contra hne; exact Set.disjoint_left.mp (P.disjoint_cell hne) hj hi)) _
  · intro hi_univ; exact absurd (Finset.mem_univ i) hi_univ

private lemma exists_bound_of_isPiecewiseLipschitz1D {K : ℕ} {P : IocPartition K} {L : ℝ}
    {g : ℝ → ℝ} (hg : IsPiecewiseLipschitz1D P L g) :
    ∃ C ≥ 0, ∀ u ∈ Set.Ioc (0 : ℝ) 1, |g u| ≤ C := by
  rcases (isPiecewiseLipschitz1D_def P L g).mp hg with ⟨hL, hlip⟩
  refine ⟨L + ∑ i : Fin (K + 1), |g (P.a i.succ)|,
    add_nonneg hL (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), fun u hu ↦ ?_⟩
  have hu' := hu; rw [← P.iUnion_cell, Set.mem_iUnion] at hu'; rcases hu' with ⟨i, hi⟩
  have hsucc_mem : P.a i.succ ∈ P.cell i :=
    (P.mem_cell i (P.a i.succ)).mpr ⟨P.strictMono i.castSucc_lt_succ, le_rfl⟩
  have hsucc_Ioc := P.cell_subset_Ioc i hsucc_mem
  have hdist : |u - P.a i.succ| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨by linarith [hu.2, hsucc_Ioc.1], by linarith [hsucc_Ioc.2, hu.1]⟩
  have hdiff : |g u - g (P.a i.succ)| ≤ L :=
    (hlip i u hi (P.a i.succ) hsucc_mem).trans ((mul_le_mul_of_nonneg_left hdist hL).trans_eq
      (mul_one L))
  have hle_sum : |g (P.a i.succ)| ≤ ∑ j : Fin (K + 1), |g (P.a j.succ)| :=
    Finset.single_le_sum (f := fun j : Fin (K + 1) ↦ |g (P.a j.succ)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  calc |g u| = |(g u - g (P.a i.succ)) + g (P.a i.succ)| := by ring_nf
    _ ≤ |g u - g (P.a i.succ)| + |g (P.a i.succ)| := abs_add_le _ _
    _ ≤ L + ∑ j : Fin (K + 1), |g (P.a j.succ)| := add_le_add hdiff hle_sum

/-- Deterministic grid-sample vector `k ↦ g (gridPoint N k)` of a function `g : ℝ → ℝ`. -/
def detSampleVec (g : ℝ → ℝ) (N : ℕ) : Fin N → ℝ :=
  fun k ↦ g (gridPoint N k)

/-- Unapplied definitional equality for `detSampleVec`. -/
theorem detSampleVec_def (g : ℝ → ℝ) (N : ℕ) :
    detSampleVec g N = fun k ↦ g (gridPoint N k) := by rfl

/-- Evaluation of `detSampleVec` at grid index `k`. -/
@[simp, grind =]
theorem detSampleVec_apply (g : ℝ → ℝ) (N : ℕ) (k : Fin N) :
    detSampleVec g N k = g (gridPoint N k) := by rfl

/-- Piecewise-constant step discretization `vecStepFun (detSampleVec g N)` on `(0, 1]`. -/
def detSampleFun1D (g : ℝ → ℝ) (N : ℕ) : ℝ → ℝ :=
  vecStepFun (detSampleVec g N)

/-- Unapplied definitional equality for `detSampleFun1D`. -/
theorem detSampleFun1D_def (g : ℝ → ℝ) (N : ℕ) :
    detSampleFun1D g N = vecStepFun (detSampleVec g N) := by rfl

/-- Pointwise evaluation of `detSampleFun1D` via `vecStepFun`. -/
@[simp, grind =]
theorem detSampleFun1D_apply (g : ℝ → ℝ) (N : ℕ) (u : ℝ) :
    detSampleFun1D g N u = vecStepFun (detSampleVec g N) u := by rfl

/-- On `iocCell N k`, `detSampleFun1D g N` takes the constant value `g (gridPoint N k)`. -/
theorem detSampleFun1D_apply_of_mem (g : ℝ → ℝ) {N : ℕ} {k : Fin N} {u : ℝ}
    (hu : u ∈ iocCell N k) :
    detSampleFun1D g N u = g (gridPoint N k) := by
  rw [detSampleFun1D_apply, vecStepFun_apply_of_mem _ hu, detSampleVec_apply]

/-- At `gridPoint N k`, `detSampleFun1D g N` agrees with `g`. -/
theorem detSampleFun1D_gridPoint (g : ℝ → ℝ) {N : ℕ} (k : Fin N) :
    detSampleFun1D g N (gridPoint N k) = g (gridPoint N k) :=
  detSampleFun1D_apply_of_mem g (gridPoint_mem_iocCell k)

private lemma integrable_sq_sub_detSampleFun1D {K : ℕ} {P : IocPartition K} {L : ℝ}
    {g : ℝ → ℝ} (hg : IsPiecewiseLipschitz1D P L g) (N : ℕ) :
    Integrable (fun u ↦ (g u - detSampleFun1D g N u) ^ 2) unitIocMeasure := by
  rcases exists_bound_of_isPiecewiseLipschitz1D hg with ⟨C, hC, hbdd⟩
  have hstep : AEStronglyMeasurable (detSampleFun1D g N) unitIocMeasure := by
    rw [detSampleFun1D_def]; exact (measurable_vecStepFun _).aestronglyMeasurable
  let M : ℝ := C + ∑ k : Fin N, |detSampleVec g N k|
  refine Integrable.of_bound ((hg.aestronglyMeasurable.sub hstep).pow 2) (M ^ 2)
    (ae_mem_Ioc_unitIocMeasure.mono fun u hu ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  have hstep_le : |detSampleFun1D g N u| ≤ ∑ k : Fin N, |detSampleVec g N k| := by
    rw [detSampleFun1D_apply]; exact abs_vecStepFun_le _ u
  exact pow_le_pow_left₀ (abs_nonneg _)
    ((abs_sub _ _).trans (add_le_add (hbdd u hu) hstep_le)) 2

private lemma integral_unitIocMeasure_eq_sum_iocCell {N : ℕ} (hN : 0 < N) {f : ℝ → ℝ}
    (hf : Integrable f unitIocMeasure) :
    ∫ u, f u ∂unitIocMeasure = ∑ k : Fin N, ∫ u in iocCell N k, f u ∂unitIocMeasure := by
  have hres : ∫ u, f u ∂unitIocMeasure =
      ∫ u in ⋃ k : Fin N, iocCell N k, f u ∂unitIocMeasure := by
    rw [iUnion_iocCell hN, Measure.restrict_eq_self_of_ae_mem ae_mem_Ioc_unitIocMeasure]
  rw [hres, integral_iUnion_fintype (fun k ↦ measurableSet_iocCell N k)
    (fun _ _ h ↦ disjoint_iocCell h) (fun _ ↦ hf.integrableOn)]

private lemma setIntegral_iocCell_le_of_ae {N : ℕ} (k : Fin N) {f : ℝ → ℝ} {C : ℝ}
    (hf : Integrable f unitIocMeasure)
    (hle : ∀ᵐ u ∂(unitIocMeasure.restrict (iocCell N k)), f u ≤ C) :
    ∫ u in iocCell N k, f u ∂unitIocMeasure ≤ (N : ℝ)⁻¹ * C :=
  (integral_mono_ae hf.integrableOn (integrable_const C) hle).trans_eq
    (by simp [measureReal_iocCell])

private lemma sum_setIntegral_iocCell_le {N : ℕ} (s : Finset (Fin N)) {f : ℝ → ℝ} {C : ℝ}
    (hf : Integrable f unitIocMeasure)
    (hle : ∀ k ∈ s, ∀ᵐ u ∂(unitIocMeasure.restrict (iocCell N k)), f u ≤ C) :
    ∑ k ∈ s, ∫ u in iocCell N k, f u ∂unitIocMeasure ≤ (s.card : ℝ) * ((N : ℝ)⁻¹ * C) :=
  (Finset.sum_le_sum fun k hk ↦ setIntegral_iocCell_le_of_ae k hf (hle k hk)).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul])

/-! ### 2. Grid Alignment and Bad-Cell Counting -/

/-- A partition `P : IocPartition K` is aligned with the uniform grid of size `N` if every
uniform cell `iocCell N k` is contained in a single block `P.cell i`. -/
def IsGridAlignedPartition {K : ℕ} (P : IocPartition K) (N : ℕ) : Prop :=
  ∀ k : Fin N, ∃ i : Fin (K + 1), iocCell N k ⊆ P.cell i

/-- Unapplied definitional equality for `IsGridAlignedPartition`. -/
theorem isGridAlignedPartition_def {K : ℕ} (P : IocPartition K) (N : ℕ) :
    IsGridAlignedPartition P N = ∀ k : Fin N, ∃ i : Fin (K + 1), iocCell N k ⊆ P.cell i := by rfl

/-- Equivalence characterization of `IsGridAlignedPartition`. -/
@[simp, grind =]
theorem isGridAlignedPartition_iff {K : ℕ} (P : IocPartition K) (N : ℕ) :
    IsGridAlignedPartition P N ↔ ∀ k : Fin N, ∃ i : Fin (K + 1), iocCell N k ⊆ P.cell i := by rfl

/-- The single-block trivial partition `trivialIocPartition` is aligned with every grid size `N`. -/
theorem isGridAlignedPartition_trivialIocPartition (N : ℕ) :
    IsGridAlignedPartition trivialIocPartition N := by
  rw [isGridAlignedPartition_iff]
  exact fun k ↦ ⟨0, by simpa only [trivialIocPartition_cell] using iocCell_subset_Ioc k⟩

/-- For any partition `P : IocPartition K` and grid size `N`, at most `K` uniform cells
`iocCell N k` fail to lie inside a single block of `P`. -/
theorem exists_good_iocCells {K : ℕ} (P : IocPartition K) (N : ℕ) :
    ∃ good : Finset (Fin N),
      (Finset.univ \ good).card ≤ K ∧
        ∀ k ∈ good, ∃ i : Fin (K + 1), iocCell N k ⊆ P.cell i := by
  classical
  let good : Finset (Fin N) :=
    Finset.univ.filter fun k : Fin N ↦ ∃ i : Fin (K + 1), iocCell N k ⊆ P.cell i
  refine ⟨good, ?_, fun k hk ↦ (Finset.mem_filter.mp hk).2⟩
  let bad : Finset (Fin N) := Finset.univ \ good
  have hbad_wit : ∀ k ∈ bad, ∃ m : Fin K, P.a m.succ.castSucc ∈ iocCell N k := by
    intro k hk
    have hnot : ¬ ∃ i : Fin (K + 1), iocCell N k ⊆ P.cell i := fun hex ↦
      (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hex⟩)
    have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr k.pos
    have hgp_Ioc : gridPoint N k ∈ Set.Ioc (0 : ℝ) 1 := gridPoint_mem_Ioc k
    rw [← P.iUnion_cell, Set.mem_iUnion] at hgp_Ioc
    rcases hgp_Ioc with ⟨i, hi⟩
    rw [P.mem_cell] at hi
    have hlt_a : (k.1 : ℝ) / (N : ℝ) < P.a i.castSucc := by
      by_contra hle; push Not at hle
      refine hnot ⟨i, fun u hu ↦ ?_⟩
      rw [mem_iocCell] at hu; rw [P.mem_cell]
      exact ⟨hle.trans_lt hu.1, hu.2.trans (gridPoint_def N k ▸ hi.2)⟩
    have ha_pos : 0 < P.a i.castSucc := (div_nonneg (Nat.cast_nonneg k.1) hN.le).trans_lt hlt_a
    have hi_pos : 0 < i.1 := by
      by_contra hi0
      have hi_eq : i.castSucc = 0 := Fin.ext (by change i.1 = 0; omega)
      linarith [hi_eq ▸ ha_pos, P.a_zero]
    let m : Fin K := ⟨i.1 - 1, by omega⟩
    have hm_succ : m.succ = i := Fin.ext (by dsimp [m]; omega)
    exact ⟨m, by rw [mem_iocCell, hm_succ]; exact ⟨hlt_a, (hi.1.trans_eq (gridPoint_def N k)).le⟩⟩
  let φ : {k // k ∈ bad} → Fin K := fun x ↦ Classical.choose (hbad_wit x.1 x.2)
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    have hx := Classical.choose_spec (hbad_wit x.1 x.2)
    have hy := Classical.choose_spec (hbad_wit y.1 y.2)
    rw [show Classical.choose (hbad_wit x.1 x.2) = φ x from rfl, hxy] at hx
    exact Subtype.ext (eq_of_mem_iocCell hx hy)
  calc bad.card = Fintype.card {k // k ∈ bad} := (Fintype.card_coe bad).symm
    _ ≤ Fintype.card (Fin K) := Fintype.card_le_of_injective φ hφ_inj
    _ = K := Fintype.card_fin K

/-! ### 3. 1D Discretization Error Bounds -/

private lemma abs_sub_detSampleFun1D_le_on_good_cell {K : ℕ} {P : IocPartition K} {L_g : ℝ}
    {g : ℝ → ℝ} (hg : IsPiecewiseLipschitz1D P L_g g) {N : ℕ} {k : Fin N} {i : Fin (K + 1)}
    (hsub : iocCell N k ⊆ P.cell i) {u : ℝ} (hu : u ∈ iocCell N k) :
    |g u - detSampleFun1D g N u| ≤ L_g / (N : ℝ) := by
  rcases (isPiecewiseLipschitz1D_def P L_g g).mp hg with ⟨hL, hlip⟩
  rw [detSampleFun1D_apply_of_mem g hu]
  calc |g u - g (gridPoint N k)|
      ≤ L_g * |u - gridPoint N k| :=
        hlip i u (hsub hu) (gridPoint N k) (hsub (gridPoint_mem_iocCell k))
    _ ≤ L_g * (N : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (abs_sub_gridPoint_le_of_mem_iocCell hu) hL
    _ = L_g / (N : ℝ) := by ring

/-- Pointwise `O(1 / N)` discretization bound on `(0, 1]` for a one-dimensional piecewise Lipschitz
function on a grid-aligned partition. -/
theorem abs_sub_detSampleFun1D_le_of_gridAligned {K : ℕ} {P : IocPartition K} {L_g : ℝ}
    {g : ℝ → ℝ} (hg : IsPiecewiseLipschitz1D P L_g g) {N : ℕ} (hN : 0 < N)
    (halign : IsGridAlignedPartition P N) {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    |g u - detSampleFun1D g N u| ≤ L_g / (N : ℝ) := by
  rcases exists_mem_iocCell hN hu with ⟨k, hk⟩
  rcases (isGridAlignedPartition_iff P N).mp halign k with ⟨i, hi⟩
  exact abs_sub_detSampleFun1D_le_on_good_cell hg hi hk

/-- Squared `L²((0, 1])` discretization error bound for a one-dimensional piecewise Lipschitz
function on a grid-aligned partition. -/
theorem integral_sq_sub_detSampleFun1D_le_of_gridAligned {K : ℕ} {P : IocPartition K} {L_g : ℝ}
    {g : ℝ → ℝ} (hg : IsPiecewiseLipschitz1D P L_g g) {N : ℕ} (hN : 0 < N)
    (halign : IsGridAlignedPartition P N) :
    ∫ u, (g u - detSampleFun1D g N u) ^ 2 ∂unitIocMeasure ≤ (L_g / (N : ℝ)) ^ 2 := by
  have hae : ∀ᵐ u ∂unitIocMeasure, (g u - detSampleFun1D g N u) ^ 2 ≤ (L_g / (N : ℝ)) ^ 2 :=
    ae_mem_Ioc_unitIocMeasure.mono fun u hu ↦ by
      rw [← sq_abs (g u - detSampleFun1D g N u)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_sub_detSampleFun1D_le_of_gridAligned hg hN halign hu) 2
  exact (integral_mono_ae (integrable_sq_sub_detSampleFun1D hg N) (integrable_const _) hae).trans_eq
    (by simp)

/-- General squared `L²((0, 1])` discretization error bound for a bounded one-dimensional
piecewise Lipschitz function on an arbitrary `K`-breakpoint partition. -/
theorem integral_sq_sub_detSampleFun1D_le {K : ℕ} {P : IocPartition K} {L_g C_g : ℝ}
    {g : ℝ → ℝ} (hg : IsPiecewiseLipschitz1D P L_g g)
    (hbdd : ∀ u ∈ Set.Ioc (0 : ℝ) 1, |g u| ≤ C_g) {N : ℕ} (hN : 0 < N) :
    ∫ u, (g u - detSampleFun1D g N u) ^ 2 ∂unitIocMeasure ≤
      (L_g / (N : ℝ)) ^ 2 + 4 * C_g ^ 2 * (K : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hint := integrable_sq_sub_detSampleFun1D hg N
  rcases exists_good_iocCells P N with ⟨good, hbad_card, hgood⟩
  rw [integral_unitIocMeasure_eq_sum_iocCell hN hint, ← Finset.sum_sdiff (Finset.subset_univ good)]
  have hcard_good : (good.card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (good.card_le_univ.trans_eq (Fintype.card_fin N))
  have hcard_bad : ((Finset.univ \ good).card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hbad_card
  have hgood_sum :
      ∑ k ∈ good, ∫ u in iocCell N k, (g u - detSampleFun1D g N u) ^ 2 ∂unitIocMeasure ≤
        (L_g / (N : ℝ)) ^ 2 :=
    (sum_setIntegral_iocCell_le good hint (C := (L_g / (N : ℝ)) ^ 2) fun k hk ↦ by
      rcases hgood k hk with ⟨i, hi⟩
      refine (ae_restrict_mem (measurableSet_iocCell N k)).mono fun u hu ↦ ?_
      rw [← sq_abs (g u - detSampleFun1D g N u)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_sub_detSampleFun1D_le_on_good_cell hg hi hu) 2).trans
      ((mul_le_mul_of_nonneg_right hcard_good (by positivity)).trans_eq (by field_simp [hNpos.ne']))
  have hbad_sum :
      ∑ k ∈ Finset.univ \ good,
          ∫ u in iocCell N k, (g u - detSampleFun1D g N u) ^ 2 ∂unitIocMeasure ≤
        4 * C_g ^ 2 * (K : ℝ) / (N : ℝ) :=
    (sum_setIntegral_iocCell_le (Finset.univ \ good) hint (C := 4 * C_g ^ 2)
      fun k _ ↦ (ae_restrict_mem (measurableSet_iocCell N k)).mono fun u hu ↦ by
        rw [detSampleFun1D_apply_of_mem g hu]
        have habs : |g u - g (gridPoint N k)| ≤ 2 * C_g := by
          linarith [abs_sub (g u) (g (gridPoint N k)), hbdd u (iocCell_subset_Ioc k hu),
            hbdd (gridPoint N k) (gridPoint_mem_Ioc k)]
        have hsq : (g u - g (gridPoint N k)) ^ 2 ≤ (2 * C_g) ^ 2 :=
          (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) habs 2)
        linarith).trans
      ((mul_le_mul_of_nonneg_right hcard_bad (by positivity)).trans_eq (by ring))
  linarith

private lemma norm_sq_toUnitIocL2_sub_vecStepL2_detSampleVec (g : ℝ → ℝ)
    (hg_meas : AEStronglyMeasurable g unitIocMeasure) (C_g : ℝ)
    (hg_bdd : ∀ᵐ u ∂unitIocMeasure, ‖g u‖ ≤ C_g) (N : ℕ) :
    ‖toUnitIocL2 g hg_meas C_g hg_bdd - vecStepL2 (detSampleVec g N)‖ ^ 2 =
      ∫ u, (g u - detSampleFun1D g N u) ^ 2 ∂unitIocMeasure := by
  rw [norm_sq_unitIocL2]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (toUnitIocL2 g hg_meas C_g hg_bdd) (vecStepL2 (detSampleVec g N)),
    coeFn_toUnitIocL2 g hg_meas C_g hg_bdd,
    coeFn_vecStepL2 (detSampleVec g N)] with u hsub hg_u hstep_u
  rw [hsub, Pi.sub_apply, hg_u, hstep_u, detSampleFun1D_apply]

/-- `UnitIocL2` norm bound for one-dimensional step discretization on a grid-aligned partition. -/
theorem norm_toUnitIocL2_sub_vecStepL2_detSampleVec_le_of_gridAligned {K : ℕ}
    {P : IocPartition K} {L_g C_g : ℝ} {g : ℝ → ℝ} (hg : IsPiecewiseLipschitz1D P L_g g)
    (hg_meas : AEStronglyMeasurable g unitIocMeasure)
    (hg_bdd : ∀ᵐ u ∂unitIocMeasure, ‖g u‖ ≤ C_g) {N : ℕ} (hN : 0 < N)
    (halign : IsGridAlignedPartition P N) :
    ‖toUnitIocL2 g hg_meas C_g hg_bdd - vecStepL2 (detSampleVec g N)‖ ≤ L_g / (N : ℝ) := by
  have hL : 0 ≤ L_g := ((isPiecewiseLipschitz1D_def P L_g g).mp hg).1
  have hsq : ‖toUnitIocL2 g hg_meas C_g hg_bdd - vecStepL2 (detSampleVec g N)‖ ^ 2 ≤
      (L_g / (N : ℝ)) ^ 2 := by
    rw [norm_sq_toUnitIocL2_sub_vecStepL2_detSampleVec]
    exact integral_sq_sub_detSampleFun1D_le_of_gridAligned hg hN halign
  exact le_of_sq_le_sq hsq (div_nonneg hL (Nat.cast_nonneg N))

/-- General `UnitIocL2` norm bound for one-dimensional step discretization on an arbitrary
`K`-breakpoint partition. -/
theorem norm_toUnitIocL2_sub_vecStepL2_detSampleVec_le {K : ℕ} {P : IocPartition K}
    {L_g C_g : ℝ} {g : ℝ → ℝ} (hg : IsPiecewiseLipschitz1D P L_g g)
    (hg_meas : AEStronglyMeasurable g unitIocMeasure) (hC : 0 ≤ C_g)
    (hbdd : ∀ u ∈ Set.Ioc (0 : ℝ) 1, |g u| ≤ C_g)
    (hg_bdd : ∀ᵐ u ∂unitIocMeasure, ‖g u‖ ≤ C_g) {N : ℕ} (hN : 0 < N) :
    ‖toUnitIocL2 g hg_meas C_g hg_bdd - vecStepL2 (detSampleVec g N)‖ ≤
      L_g / (N : ℝ) + 2 * C_g * Real.sqrt ((K : ℝ) / (N : ℝ)) := by
  have hL : 0 ≤ L_g := ((isPiecewiseLipschitz1D_def P L_g g).mp hg).1
  have hA : 0 ≤ L_g / (N : ℝ) := div_nonneg hL (Nat.cast_nonneg N)
  have hB : 0 ≤ 2 * C_g * Real.sqrt ((K : ℝ) / (N : ℝ)) := by positivity
  have hsq : ‖toUnitIocL2 g hg_meas C_g hg_bdd - vecStepL2 (detSampleVec g N)‖ ^ 2 ≤
      (L_g / (N : ℝ) + 2 * C_g * Real.sqrt ((K : ℝ) / (N : ℝ))) ^ 2 := by
    rw [norm_sq_toUnitIocL2_sub_vecStepL2_detSampleVec]
    have hint := integral_sq_sub_detSampleFun1D_le hg hbdd hN
    have hBsq : (2 * C_g * Real.sqrt ((K : ℝ) / (N : ℝ))) ^ 2 =
        4 * C_g ^ 2 * (K : ℝ) / (N : ℝ) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (K : ℝ) / (N : ℝ))]; ring
    nlinarith [mul_nonneg hA hB, hBsq]
  exact le_of_sq_le_sq hsq (add_nonneg hA hB)

/-! ### 4. 2D Kernel and Graphon Discretization Bounds -/

private lemma isBoundedKernelOnIoc_of_isPiecewiseLipschitzOn {K : ℕ} {P : IocPartition K}
    {L : ℝ} {B : ℝ → ℝ → ℝ} (hB : IsPiecewiseLipschitzOn P L B) :
    IsBoundedKernelOnIoc B := by
  rcases (isPiecewiseLipschitzOn_def P L B).mp hB with ⟨hL, hlip⟩
  let S : ℝ := ∑ p : Fin (K + 1) × Fin (K + 1), |B (P.a p.1.succ) (P.a p.2.succ)|
  have hC : 0 ≤ 2 * L + S := add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  refine hB.isBoundedKernelOnIoc hC fun u hu v hv ↦ ?_
  have hu' := hu; have hv' := hv
  rw [← P.iUnion_cell, Set.mem_iUnion] at hu' hv'
  rcases hu' with ⟨i, hi⟩; rcases hv' with ⟨j, hj⟩
  have hisucc : P.a i.succ ∈ P.cell i :=
    (P.mem_cell i (P.a i.succ)).mpr ⟨P.strictMono i.castSucc_lt_succ, le_rfl⟩
  have hjsucc : P.a j.succ ∈ P.cell j :=
    (P.mem_cell j (P.a j.succ)).mpr ⟨P.strictMono j.castSucc_lt_succ, le_rfl⟩
  have hi_Ioc := P.cell_subset_Ioc i hisucc
  have hj_Ioc := P.cell_subset_Ioc j hjsucc
  have hdu : |u - P.a i.succ| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨by linarith [hu.2, hi_Ioc.1], by linarith [hi_Ioc.2, hu.1]⟩
  have hdv : |v - P.a j.succ| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨by linarith [hv.2, hj_Ioc.1], by linarith [hj_Ioc.2, hv.1]⟩
  have hdiff : |B u v - B (P.a i.succ) (P.a j.succ)| ≤ 2 * L :=
    (hlip i j u hi _ hisucc v hj _ hjsucc).trans
      ((mul_le_mul_of_nonneg_left (add_le_add hdu hdv) hL).trans_eq (by ring))
  have hle_sum : |B (P.a i.succ) (P.a j.succ)| ≤ S :=
    Finset.single_le_sum
      (f := fun p : Fin (K + 1) × Fin (K + 1) ↦ |B (P.a p.1.succ) (P.a p.2.succ)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (i, j))
  calc |B u v| = |(B u v - B (P.a i.succ) (P.a j.succ)) + B (P.a i.succ) (P.a j.succ)| := by ring_nf
    _ ≤ |B u v - B (P.a i.succ) (P.a j.succ)| + |B (P.a i.succ) (P.a j.succ)| := abs_add_le _ _
    _ ≤ 2 * L + S := add_le_add hdiff hle_sum

private lemma integral_abs_integral_mul_le_kernelL2OpNorm {E : ℝ → ℝ → ℝ}
    (hE : IsBoundedKernelOnIoc E) {f : UnitIocL2} (hf : ‖f‖ ≤ 1) :
    ∫ u, |∫ v, E u v * f v ∂unitIocMeasure| ∂unitIocMeasure ≤ kernelL2OpNorm E := by
  let Tf : UnitIocL2 := kernelIntegralCLM E hE f
  have hae : (fun u ↦ |∫ v, E u v * f v ∂unitIocMeasure|) =ᵐ[unitIocMeasure] fun u ↦ |Tf u| :=
    (coeFn_kernelIntegralCLM E hE f).mono fun u hu ↦ by dsimp only; rw [hu]
  rw [integral_congr_ae hae]
  calc ∫ u, |Tf u| ∂unitIocMeasure ≤ ‖Tf‖ := integral_abs_le_norm_unitIocL2 Tf
    _ ≤ kernelL2OpNorm E * ‖f‖ := norm_kernelIntegralCLM_apply_le hE f
    _ ≤ kernelL2OpNorm E * 1 := mul_le_mul_of_nonneg_left hf (kernelL2OpNorm_nonneg E)
    _ = kernelL2OpNorm E := mul_one _

private lemma abs_sub_detSampleKernel_le_on_good_cells {K : ℕ} {P : IocPartition K} {L_B : ℝ}
    {B : ℝ → ℝ → ℝ} (hB : IsPiecewiseLipschitzOn P L_B B) {N : ℕ} {k l : Fin N}
    {i j : Fin (K + 1)} (hsub_k : iocCell N k ⊆ P.cell i) (hsub_l : iocCell N l ⊆ P.cell j)
    {u v : ℝ} (hu : u ∈ iocCell N k) (hv : v ∈ iocCell N l) :
    |B u v - detSampleKernel B N u v| ≤ 2 * L_B / (N : ℝ) := by
  rcases (isPiecewiseLipschitzOn_def P L_B B).mp hB with ⟨hL, hlip⟩
  rw [detSampleKernel_apply_of_mem B hu hv]
  calc |B u v - B (gridPoint N k) (gridPoint N l)|
      ≤ L_B * (|u - gridPoint N k| + |v - gridPoint N l|) :=
        hlip i j u (hsub_k hu) (gridPoint N k) (hsub_k (gridPoint_mem_iocCell k))
          v (hsub_l hv) (gridPoint N l) (hsub_l (gridPoint_mem_iocCell l))
    _ ≤ L_B * ((N : ℝ)⁻¹ + (N : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left (add_le_add (abs_sub_gridPoint_le_of_mem_iocCell hu)
          (abs_sub_gridPoint_le_of_mem_iocCell hv)) hL
    _ = 2 * L_B / (N : ℝ) := by ring

/-- Pointwise `2 L_B / N` discretization error bound on `(0, 1]²` for a piecewise Lipschitz kernel
on a grid-aligned partition. -/
theorem abs_sub_detSampleKernel_le_of_gridAligned {K : ℕ} {P : IocPartition K} {L_B : ℝ}
    {B : ℝ → ℝ → ℝ} (hB : IsPiecewiseLipschitzOn P L_B B) {N : ℕ} (hN : 0 < N)
    (halign : IsGridAlignedPartition P N) {u v : ℝ}
    (hu : u ∈ Set.Ioc (0 : ℝ) 1) (hv : v ∈ Set.Ioc (0 : ℝ) 1) :
    |B u v - detSampleKernel B N u v| ≤ 2 * L_B / (N : ℝ) := by
  rcases exists_mem_iocCell hN hu with ⟨k, hk⟩
  rcases exists_mem_iocCell hN hv with ⟨l, hl⟩
  rcases (isGridAlignedPartition_iff P N).mp halign k with ⟨i, hi⟩
  rcases (isGridAlignedPartition_iff P N).mp halign l with ⟨j, hj⟩
  exact abs_sub_detSampleKernel_le_on_good_cells hB hi hj hk hl

/-- `L²((0, 1])` operator-norm bound `‖|B - B^N‖| ≤ 2 L_B / N` on a grid-aligned partition. -/
theorem kernelL2OpNorm_sub_detSampleKernel_le_of_gridAligned {K : ℕ} {P : IocPartition K}
    {L_B : ℝ} {B : ℝ → ℝ → ℝ} (hB : IsPiecewiseLipschitzOn P L_B B) {N : ℕ} (hN : 0 < N)
    (halign : IsGridAlignedPartition P N) :
    kernelL2OpNorm (fun u v ↦ B u v - detSampleKernel B N u v) ≤ 2 * L_B / (N : ℝ) := by
  have hL : 0 ≤ L_B := ((isPiecewiseLipschitzOn_def P L_B B).mp hB).1
  have hrhs : 0 ≤ 2 * L_B / (N : ℝ) := by positivity
  have hE : IsBoundedKernelOnIoc (fun u v ↦ B u v - detSampleKernel B N u v) :=
    (isBoundedKernelOnIoc_of_isPiecewiseLipschitzOn hB).sub
      (isBoundedKernelOnIoc_detSampleKernel B N)
  have hint_sq := integrable_sq_prod_of_isBoundedKernelOnIoc hE
  have hae_u : ∀ᵐ u ∂unitIocMeasure,
      ∫ v, (B u v - detSampleKernel B N u v) ^ 2 ∂unitIocMeasure ≤ (2 * L_B / (N : ℝ)) ^ 2 := by
    filter_upwards [ae_mem_Ioc_unitIocMeasure, hint_sq.prod_right_ae] with u hu hint_v
    refine (integral_mono_ae hint_v (integrable_const ((2 * L_B / (N : ℝ)) ^ 2))
      (ae_mem_Ioc_unitIocMeasure.mono fun v hv ↦ ?_)).trans_eq (by simp)
    dsimp only; rw [← sq_abs (B u v - detSampleKernel B N u v)]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_sub_detSampleKernel_le_of_gridAligned hB hN halign hu hv) 2
  have hhs : ∫ u, ∫ v, (B u v - detSampleKernel B N u v) ^ 2 ∂unitIocMeasure ∂unitIocMeasure ≤
      (2 * L_B / (N : ℝ)) ^ 2 :=
    (integral_mono_ae hint_sq.integral_prod_left (integrable_const ((2 * L_B / (N : ℝ)) ^ 2))
      hae_u).trans_eq (by simp)
  exact (kernelL2OpNorm_le_sqrt_integral_sq hE).trans
    ((Real.sqrt_le_sqrt hhs).trans_eq (Real.sqrt_sq hrhs))

/-- Iterated integral bound `∫ |∫ (B - B^N) f| ≤ 2 L_B / N` for `‖f‖ ≤ 1` on a grid-aligned
partition. -/
theorem integral_abs_integral_sub_detSampleKernel_mul_le_of_gridAligned {K : ℕ}
    {P : IocPartition K} {L_B : ℝ} {B : ℝ → ℝ → ℝ} (hB : IsPiecewiseLipschitzOn P L_B B)
    {N : ℕ} (hN : 0 < N) (halign : IsGridAlignedPartition P N) {f : UnitIocL2} (hf : ‖f‖ ≤ 1) :
    ∫ u, |∫ v, (B u v - detSampleKernel B N u v) * f v ∂unitIocMeasure| ∂unitIocMeasure ≤
      2 * L_B / (N : ℝ) :=
  (integral_abs_integral_mul_le_kernelL2OpNorm
    ((isBoundedKernelOnIoc_of_isPiecewiseLipschitzOn hB).sub
      (isBoundedKernelOnIoc_detSampleKernel B N)) hf).trans
    (kernelL2OpNorm_sub_detSampleKernel_le_of_gridAligned hB hN halign)

/-- Globally Lipschitz (`K = 0`) specialization giving `∫ |∫ (B - B^N) f| ≤ 2 L_B / N` for all
`0 < N` and `‖f‖ ≤ 1`. -/
theorem integral_abs_integral_sub_detSampleKernel_mul_le_of_trivialPartition {L_B : ℝ}
    {B : ℝ → ℝ → ℝ} (hB : IsPiecewiseLipschitzOn trivialIocPartition L_B B)
    {N : ℕ} (hN : 0 < N) {f : UnitIocL2} (hf : ‖f‖ ≤ 1) :
    ∫ u, |∫ v, (B u v - detSampleKernel B N u v) * f v ∂unitIocMeasure| ∂unitIocMeasure ≤
      2 * L_B / (N : ℝ) :=
  integral_abs_integral_sub_detSampleKernel_mul_le_of_gridAligned hB hN
    (isGridAlignedPartition_trivialIocPartition N) hf

private lemma integral_sq_sub_detSampleKernel_le_of_osc {K : ℕ} {P : IocPartition K}
    {L_B M : ℝ} {B : ℝ → ℝ → ℝ} (hB : IsPiecewiseLipschitzOn P L_B B)
    (hosc : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1,
      ∀ u' ∈ Set.Ioc (0 : ℝ) 1, ∀ v' ∈ Set.Ioc (0 : ℝ) 1, |B u v - B u' v'| ≤ M)
    {N : ℕ} (hN : 0 < N) :
    ∫ u, ∫ v, (B u v - detSampleKernel B N u v) ^ 2 ∂unitIocMeasure ∂unitIocMeasure ≤
      4 * L_B ^ 2 / (N : ℝ) ^ 2 + (2 * (K : ℝ) * (N : ℝ) / (N : ℝ) ^ 2) * M ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hint_sq := integrable_sq_prod_of_isBoundedKernelOnIoc
    ((isBoundedKernelOnIoc_of_isPiecewiseLipschitzOn hB).sub
      (isBoundedKernelOnIoc_detSampleKernel B N))
  have hint_outer : Integrable
      (fun u ↦ ∫ v, (B u v - detSampleKernel B N u v) ^ 2 ∂unitIocMeasure) unitIocMeasure :=
    hint_sq.integral_prod_left
  have hint_ae : ∀ᵐ u ∂unitIocMeasure,
      Integrable (fun v ↦ (B u v - detSampleKernel B N u v) ^ 2) unitIocMeasure :=
    hint_sq.prod_right_ae
  rcases exists_good_iocCells P N with ⟨good, hbad_K, hgood⟩
  let bad : Finset (Fin N) := Finset.univ \ good
  let b : ℕ := bad.card
  have hb_N : b ≤ N := bad.card_le_univ.trans_eq (Fintype.card_fin N)
  have hgood_card : good.card = N - b := by
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ good)
    rw [Finset.card_univ, Fintype.card_fin] at hsum; dsimp [b, bad]; omega
  have hbad_pt {u v : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) (hv : v ∈ Set.Ioc (0 : ℝ) 1) :
      (B u v - detSampleKernel B N u v) ^ 2 ≤ M ^ 2 := by
    rcases exists_mem_iocCell hN hu with ⟨k, hk⟩; rcases exists_mem_iocCell hN hv with ⟨l, hl⟩
    rw [detSampleKernel_apply_of_mem B hk hl, ← sq_abs (B u v - B (gridPoint N k) (gridPoint N l))]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (hosc u hu v hv (gridPoint N k) (gridPoint_mem_Ioc k) (gridPoint N l) (gridPoint_mem_Ioc l)) 2
  rw [integral_unitIocMeasure_eq_sum_iocCell hN hint_outer,
    ← Finset.sum_sdiff (Finset.subset_univ good)]
  have hsum_good :
      ∑ k ∈ good, ∫ u in iocCell N k,
          (∫ v, (B u v - detSampleKernel B N u v) ^ 2 ∂unitIocMeasure) ∂unitIocMeasure ≤
        (((N - b : ℕ) : ℝ) ^ 2 / (N : ℝ) ^ 2) * (4 * L_B ^ 2 / (N : ℝ) ^ 2) +
          ((((N - b : ℕ) : ℝ) * (b : ℝ)) / (N : ℝ) ^ 2) * M ^ 2 :=
    (sum_setIntegral_iocCell_le good hint_outer
      (C := (((N - b : ℕ) : ℝ) / (N : ℝ)) * (4 * L_B ^ 2 / (N : ℝ) ^ 2) +
        ((b : ℝ) / (N : ℝ)) * M ^ 2)
      fun k hk ↦ by
        rcases hgood k hk with ⟨i, hi⟩
        filter_upwards [ae_restrict_mem (measurableSet_iocCell N k),
          ae_restrict_of_ae hint_ae] with u hu hint_v
        rw [integral_unitIocMeasure_eq_sum_iocCell hN hint_v,
          ← Finset.sum_sdiff (Finset.subset_univ good)]
        have hgv :
            ∑ l ∈ good, ∫ v in iocCell N l, (B u v - detSampleKernel B N u v) ^ 2 ∂unitIocMeasure ≤
              (((N - b : ℕ) : ℝ) / (N : ℝ)) * (4 * L_B ^ 2 / (N : ℝ) ^ 2) :=
          (sum_setIntegral_iocCell_le good hint_v (C := 4 * L_B ^ 2 / (N : ℝ) ^ 2) fun l hl ↦ by
            rcases hgood l hl with ⟨j, hj⟩
            refine (ae_restrict_mem (measurableSet_iocCell N l)).mono fun v hv ↦ ?_
            have hsq := pow_le_pow_left₀ (abs_nonneg _)
              (abs_sub_detSampleKernel_le_on_good_cells hB hi hj hu hv) 2
            rw [sq_abs] at hsq; exact hsq.trans_eq (by ring)).trans_eq (by rw [hgood_card]; ring)
        have hbv :
            ∑ l ∈ bad, ∫ v in iocCell N l, (B u v - detSampleKernel B N u v) ^ 2 ∂unitIocMeasure ≤
              ((b : ℝ) / (N : ℝ)) * M ^ 2 :=
          (sum_setIntegral_iocCell_le bad hint_v (C := M ^ 2) fun l _ ↦
            (ae_restrict_mem (measurableSet_iocCell N l)).mono fun v hv ↦
              hbad_pt (iocCell_subset_Ioc k hu) (iocCell_subset_Ioc l hv)).trans_eq
            (by dsimp [b]; ring)
        linarith).trans_eq (by rw [hgood_card]; field_simp [hNpos.ne'])
  have hsum_bad :
      ∑ k ∈ bad, ∫ u in iocCell N k,
          (∫ v, (B u v - detSampleKernel B N u v) ^ 2 ∂unitIocMeasure) ∂unitIocMeasure ≤
        ((b : ℝ) / (N : ℝ)) * M ^ 2 :=
    (sum_setIntegral_iocCell_le bad hint_outer (C := M ^ 2) fun k _ ↦ by
      filter_upwards [ae_restrict_mem (measurableSet_iocCell N k),
        ae_restrict_of_ae hint_ae] with u hu hint_v
      exact (integral_mono_ae hint_v (integrable_const (M ^ 2))
        (ae_mem_Ioc_unitIocMeasure.mono fun v hv ↦ hbad_pt (iocCell_subset_Ioc k hu) hv)).trans_eq
        (by simp)).trans_eq (by dsimp [b]; ring)
  have halg : ((((N - b : ℕ) : ℝ) * (b : ℝ)) / (N : ℝ) ^ 2) * M ^ 2 +
      ((b : ℝ) / (N : ℝ)) * M ^ 2 =
      ((2 * (b : ℝ) * (N : ℝ) - (b : ℝ) ^ 2) / (N : ℝ) ^ 2) * M ^ 2 := by
    rw [Nat.cast_sub hb_N]; field_simp [hNpos.ne']; ring
  have hsub_le : (((N - b : ℕ) : ℝ) ^ 2 / (N : ℝ) ^ 2) ≤ 1 :=
    (div_le_one (pow_pos hNpos 2)).mpr
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le N b) 2)
  have hb_K_real : (b : ℝ) ≤ (K : ℝ) := by exact_mod_cast hbad_K
  have hbad_le : 2 * (b : ℝ) * (N : ℝ) - (b : ℝ) ^ 2 ≤ 2 * (K : ℝ) * (N : ℝ) := by
    nlinarith [sq_nonneg (b : ℝ)]
  have h1 := mul_le_mul_of_nonneg_right hsub_le (by positivity : 0 ≤ 4 * L_B ^ 2 / (N : ℝ) ^ 2)
  have h2 := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hbad_le (sq_nonneg (N : ℝ))) (sq_nonneg M)
  linarith

/-- General `L²((0, 1])` operator-norm bound for deterministic discretization of a bounded
piecewise Lipschitz kernel on `(0, 1]²`, valid for every `0 < N`. -/
theorem kernelL2OpNorm_sub_detSampleKernel_le {K : ℕ} {P : IocPartition K} {L_B C_B : ℝ}
    {B : ℝ → ℝ → ℝ} (hB : IsPiecewiseLipschitzOn P L_B B) (hC : 0 ≤ C_B)
    (hbdd : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, |B u v| ≤ C_B)
    {N : ℕ} (hN : 0 < N) :
    kernelL2OpNorm (fun u v ↦ B u v - detSampleKernel B N u v) ≤
      2 * L_B / (N : ℝ) + 2 * Real.sqrt 2 * C_B * Real.sqrt ((K : ℝ) / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hL : 0 ≤ L_B := ((isPiecewiseLipschitzOn_def P L_B B).mp hB).1
  have hE : IsBoundedKernelOnIoc (fun u v ↦ B u v - detSampleKernel B N u v) :=
    (hB.isBoundedKernelOnIoc hC hbdd).sub (isBoundedKernelOnIoc_detSampleKernel B N)
  have hosc : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1,
      ∀ u' ∈ Set.Ioc (0 : ℝ) 1, ∀ v' ∈ Set.Ioc (0 : ℝ) 1, |B u v - B u' v'| ≤ 2 * C_B :=
    fun u hu v hv u' hu' v' hv' ↦ by
      linarith [abs_sub (B u v) (B u' v'), hbdd u hu v hv, hbdd u' hu' v' hv']
  have hhs : ∫ u, ∫ v, (B u v - detSampleKernel B N u v) ^ 2 ∂unitIocMeasure ∂unitIocMeasure ≤
      4 * L_B ^ 2 / (N : ℝ) ^ 2 + 8 * C_B ^ 2 * ((K : ℝ) / (N : ℝ)) :=
    (integral_sq_sub_detSampleKernel_le_of_osc hB hosc hN).trans_eq
      (by field_simp [hNpos.ne']; ring)
  let R : ℝ := 2 * L_B / (N : ℝ) + 2 * Real.sqrt 2 * C_B * Real.sqrt ((K : ℝ) / (N : ℝ))
  have hR_sq : 4 * L_B ^ 2 / (N : ℝ) ^ 2 + 8 * C_B ^ 2 * ((K : ℝ) / (N : ℝ)) ≤ R ^ 2 := by
    have hA : 0 ≤ 2 * L_B / (N : ℝ) := by positivity
    have hB2 : 0 ≤ 2 * Real.sqrt 2 * C_B * Real.sqrt ((K : ℝ) / (N : ℝ)) := by positivity
    have hsq1 : (2 * L_B / (N : ℝ)) ^ 2 = 4 * L_B ^ 2 / (N : ℝ) ^ 2 := by ring
    have hsq2 : (2 * Real.sqrt 2 * C_B * Real.sqrt ((K : ℝ) / (N : ℝ))) ^ 2 =
        8 * C_B ^ 2 * ((K : ℝ) / (N : ℝ)) := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt (by positivity : 0 ≤ (K : ℝ) / (N : ℝ))]; ring
    dsimp only [R]; nlinarith [mul_nonneg hA hB2, hsq1, hsq2]
  exact (kernelL2OpNorm_le_sqrt_integral_sq hE).trans
    ((Real.sqrt_le_sqrt (hhs.trans hR_sq)).trans_eq (Real.sqrt_sq (by positivity)))

private lemma integral_sq_sub_detSampleKernel_le_of_osc_two_mul_le {K : ℕ} {P : IocPartition K}
    {L_B M : ℝ} {B : ℝ → ℝ → ℝ} (hB : IsPiecewiseLipschitzOn P L_B B)
    (hosc : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1,
      ∀ u' ∈ Set.Ioc (0 : ℝ) 1, ∀ v' ∈ Set.Ioc (0 : ℝ) 1, |B u v - B u' v'| ≤ M)
    {N : ℕ} (hN : 0 < N) (hKN : 2 * K ≤ N) :
    ∫ u, ∫ v, (B u v - detSampleKernel B N u v) ^ 2 ∂unitIocMeasure ∂unitIocMeasure ≤
      4 * L_B ^ 2 / (N : ℝ) ^ 2 +
        ((4 * (K : ℝ) * (N : ℝ) - 4 * (K : ℝ) ^ 2) / (N : ℝ) ^ 2) * M ^ 2 := by
  have h2KN_real : 2 * (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hKN
  have hle : 2 * (K : ℝ) * (N : ℝ) ≤ 4 * (K : ℝ) * (N : ℝ) - 4 * (K : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg K) (sub_nonneg.mpr h2KN_real)]
  linarith [integral_sq_sub_detSampleKernel_le_of_osc hB hosc hN,
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle (sq_nonneg (N : ℝ))) (sq_nonneg M)]

/-- Squared Hilbert–Schmidt discretization bound for a bounded piecewise Lipschitz kernel under
`0 < N` and `2 * K ≤ N`. -/
theorem integral_sq_sub_detSampleKernel_le_of_two_mul_le {K : ℕ} {P : IocPartition K}
    {L_B C_B : ℝ} {B : ℝ → ℝ → ℝ} (hB : IsPiecewiseLipschitzOn P L_B B)
    (hbdd : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, |B u v| ≤ C_B)
    {N : ℕ} (hN : 0 < N) (hKN : 2 * K ≤ N) :
    ∫ u, ∫ v, (B u v - detSampleKernel B N u v) ^ 2 ∂unitIocMeasure ∂unitIocMeasure ≤
      4 * L_B ^ 2 / (N : ℝ) ^ 2 + 16 * C_B ^ 2 * (K : ℝ) / (N : ℝ) -
        16 * C_B ^ 2 * (K : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hosc : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1,
      ∀ u' ∈ Set.Ioc (0 : ℝ) 1, ∀ v' ∈ Set.Ioc (0 : ℝ) 1, |B u v - B u' v'| ≤ 2 * C_B :=
    fun u hu v hv u' hu' v' hv' ↦ by
      linarith [abs_sub (B u v) (B u' v'), hbdd u hu v hv, hbdd u' hu' v' hv']
  exact (integral_sq_sub_detSampleKernel_le_of_osc_two_mul_le hB hosc hN hKN).trans_eq
    (by field_simp [hNpos.ne']; ring)

/-- `L²((0, 1])` operator-norm discretization bound for a bounded piecewise Lipschitz kernel under
`0 < N` and `2 * K ≤ N`. -/
theorem kernelL2OpNorm_sub_detSampleKernel_le_of_two_mul_le {K : ℕ} {P : IocPartition K}
    {L_B C_B : ℝ} {B : ℝ → ℝ → ℝ} (hB : IsPiecewiseLipschitzOn P L_B B) (hC : 0 ≤ C_B)
    (hbdd : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, |B u v| ≤ C_B)
    {N : ℕ} (hN : 0 < N) (hKN : 2 * K ≤ N) :
    kernelL2OpNorm (fun u v ↦ B u v - detSampleKernel B N u v) ≤
      Real.sqrt (4 * L_B ^ 2 / (N : ℝ) ^ 2 + 16 * C_B ^ 2 * (K : ℝ) / (N : ℝ) -
        16 * C_B ^ 2 * (K : ℝ) ^ 2 / (N : ℝ) ^ 2) :=
  (kernelL2OpNorm_le_sqrt_integral_sq
    ((hB.isBoundedKernelOnIoc hC hbdd).sub (isBoundedKernelOnIoc_detSampleKernel B N))).trans
    (Real.sqrt_le_sqrt (integral_sq_sub_detSampleKernel_le_of_two_mul_le hB hbdd hN hKN))

/-- Iterated `L¹`-of-`L²` discretization bound for `‖f‖ ≤ 1` and a bounded piecewise Lipschitz
kernel under `0 < N` and `2 * K ≤ N`. -/
theorem integral_abs_integral_sub_detSampleKernel_mul_le_of_two_mul_le {K : ℕ}
    {P : IocPartition K} {L_B C_B : ℝ} {B : ℝ → ℝ → ℝ} (hB : IsPiecewiseLipschitzOn P L_B B)
    (hC : 0 ≤ C_B) (hbdd : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, |B u v| ≤ C_B)
    {N : ℕ} (hN : 0 < N) (hKN : 2 * K ≤ N) {f : UnitIocL2} (hf : ‖f‖ ≤ 1) :
    ∫ u, |∫ v, (B u v - detSampleKernel B N u v) * f v ∂unitIocMeasure| ∂unitIocMeasure ≤
      Real.sqrt (4 * L_B ^ 2 / (N : ℝ) ^ 2 + 16 * C_B ^ 2 * (K : ℝ) / (N : ℝ) -
        16 * C_B ^ 2 * (K : ℝ) ^ 2 / (N : ℝ) ^ 2) :=
  (integral_abs_integral_mul_le_kernelL2OpNorm
    ((hB.isBoundedKernelOnIoc hC hbdd).sub (isBoundedKernelOnIoc_detSampleKernel B N)) hf).trans
    (kernelL2OpNorm_sub_detSampleKernel_le_of_two_mul_le hB hC hbdd hN hKN)

/-- Iterated `L¹`-of-`L²` discretization bound under `IsLargeEnoughN` on the partition `P`. -/
theorem integral_abs_integral_sub_detSampleKernel_mul_le_of_isLargeEnoughN {K : ℕ}
    {P : IocPartition K} {L_B C_B L₀ δ : ℝ} {B G₀ : ℝ → ℝ → ℝ}
    (hB : IsPiecewiseLipschitzOn P L_B B) (hC : 0 ≤ C_B)
    (hbdd : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1, |B u v| ≤ C_B)
    {N : ℕ} (hLarge : IsLargeEnoughN P L₀ G₀ δ N) {f : UnitIocL2} (hf : ‖f‖ ≤ 1) :
    ∫ u, |∫ v, (B u v - detSampleKernel B N u v) * f v ∂unitIocMeasure| ∂unitIocMeasure ≤
      Real.sqrt (4 * L_B ^ 2 / (N : ℝ) ^ 2 + 16 * C_B ^ 2 * (K : ℝ) / (N : ℝ) -
        16 * C_B ^ 2 * (K : ℝ) ^ 2 / (N : ℝ) ^ 2) := by
  have hlt := hLarge.two_mul_succ_lt
  exact integral_abs_integral_sub_detSampleKernel_mul_le_of_two_mul_le hB hC hbdd
    ((isLargeEnoughN_def P L₀ G₀ δ N).mp hLarge).1 (by omega) hf

/-- Squared Hilbert–Schmidt discretization bound for a `[0, 1]`-valued piecewise Lipschitz weight
graphon under `0 < N` and `2 * K_G ≤ N`. -/
theorem integral_sq_sub_detSampleKernel_le_of_isWeightGraphon {K_G : ℕ} {P : IocPartition K_G}
    {L_G : ℝ} {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G) (hLip : IsPiecewiseLipschitzOn P L_G G)
    {N : ℕ} (hN : 0 < N) (hKN : 2 * K_G ≤ N) :
    ∫ u, ∫ v, (G u v - detSampleKernel G N u v) ^ 2 ∂unitIocMeasure ∂unitIocMeasure ≤
      4 * ((L_G ^ 2 - (K_G : ℝ) ^ 2) / (N : ℝ) ^ 2 + (K_G : ℝ) / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hIcc := ((isWeightGraphon_def G).mp hG).2
  have hosc : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Ioc (0 : ℝ) 1,
      ∀ u' ∈ Set.Ioc (0 : ℝ) 1, ∀ v' ∈ Set.Ioc (0 : ℝ) 1, |G u v - G u' v'| ≤ 1 :=
    fun u hu v hv u' hu' v' hv' ↦
      abs_sub_le_iff.mpr ⟨by linarith [(hIcc u hu v hv).2, (hIcc u' hu' v' hv').1],
        by linarith [(hIcc u' hu' v' hv').2, (hIcc u hu v hv).1]⟩
  exact (integral_sq_sub_detSampleKernel_le_of_osc_two_mul_le hLip hosc hN hKN).trans_eq
    (by field_simp [hNpos.ne']; ring)

/-- `L²((0, 1])` operator-norm discretization bound
`‖|G - G^N‖| ≤ 2 √((L_G^2 - K_G^2) / N^2 + K_G / N)` for a `[0, 1]`-valued piecewise Lipschitz
weight graphon under `0 < N` and `2 * K_G ≤ N`. -/
theorem kernelL2OpNorm_sub_detSampleKernel_le_of_isWeightGraphon {K_G : ℕ} {P : IocPartition K_G}
    {L_G : ℝ} {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G) (hLip : IsPiecewiseLipschitzOn P L_G G)
    {N : ℕ} (hN : 0 < N) (hKN : 2 * K_G ≤ N) :
    kernelL2OpNorm (fun u v ↦ G u v - detSampleKernel G N u v) ≤
      2 * Real.sqrt ((L_G ^ 2 - (K_G : ℝ) ^ 2) / (N : ℝ) ^ 2 + (K_G : ℝ) / (N : ℝ)) := by
  have hE := hG.isBoundedKernelOnIoc.sub (isBoundedKernelOnIoc_detSampleKernel G N)
  have hhs := integral_sq_sub_detSampleKernel_le_of_isWeightGraphon hG hLip hN hKN
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact (kernelL2OpNorm_le_sqrt_integral_sq hE).trans
    ((Real.sqrt_le_sqrt hhs).trans_eq (by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]))

end Papers.arxiv_2405_08623
