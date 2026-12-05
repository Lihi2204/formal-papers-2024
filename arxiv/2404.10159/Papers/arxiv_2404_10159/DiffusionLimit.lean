module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory D. Hauck, Qiwei Sheng, Yulong Xing,
   "New Asymptotic Preserving, Hybrid Discontinuous Galerkin Methods the Radiation Transport
   Equation with Isotropic Scattering and Diffusive Scaling", arXiv:2404.10159,
   https://arxiv.org/abs/2404.10159. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10159.AsymptoticLimit

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Diffusion Limit Reductions and Cell-Averaged Gradient Equivalence

Formalizes Section 3.2 of `arXiv:2404.10159v1` (`asymp.tex:172-212`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Standard CG diffusion limit (`\eqref{eq:diff_fem}`)**: `IsDiffusionCG1Solution`, exact
   reduction `isDiffLimitSolution_iff_isDiffusionCG1Solution_one_one` for $k_0 = k_1 = 1$,
   simplicial $k_0 = 1, k_1 = 0$ reduction (`partialDerivSimplicialOneZero` and
   `isDiffLimitSolution_simplicial_one_zero_iff_isDiffusionCG1Solution`), uniqueness, and
   Lax--Milgram well-posedness.
2. **Cell-averaged diffusion limit (`\eqref{eq:diff_fem_avg}`, `\eqref{eq:diff_fem_avgnew}`)**:
   repaired cellwise average partial derivative `cellAvgPartialDeriv` (with the missing
   $|K|^{-1}$ normalization restored), $L^2$ projection orthogonality
   `setIntegral_cellOpen_const_mul_partialDerivBroken_eq`, equivalence and well-posedness of
   `IsAvgDiffusionCG1Solution` and `IsSymmAvgDiffusionCG1Solution`, and equivalence with
   `IsDiffLimitSolution` for $k_0 = 1, k_1 = 0$.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal ContDiff Matrix Real RealInnerProductSpace Topology

namespace Papers.arxiv_2404_10159

local notation "T3" => UnitAddTorus (Fin 3)

/-! ### Section 1: Standard CG Diffusion Limit (`\eqref{eq:diff_fem}`) -/

section DiffusionCG1

private lemma integrableOn_cellPoly_mul_dl {T : PeriodicPolyhedralPartition}
    {kind : PolyElementKind} {kA kB : ℕ} (K : T.Cell) (A : BrokenPoly T kind kA)
    (B : BrokenPoly T kind kB) :
    IntegrableOn (fun x : E3 ↦ (A.cellPoly K : E3 → ℝ) x * (B.cellPoly K : E3 → ℝ) x)
      (T.cellOpen K) volume :=
  (((contDiff_of_mem_localPolySpace (A.cellPoly K).2).continuous.mul
    (contDiff_of_mem_localPolySpace (B.cellPoly K).2).continuous).continuousOn.integrableOn_compact
      (T.isCompact_cellClosed K)).mono_set (T.closure_cellOpen_eq K ▸ subset_closure)

private lemma cellMul_add_right {T : PeriodicPolyhedralPartition} {kind : PolyElementKind}
    {k : ℕ} (K : T.Cell) (a b₁ b₂ : BrokenPoly T kind k) :
    ∫ x in T.cellOpen K, (a.cellPoly K : E3 → ℝ) x * ((b₁ + b₂).cellPoly K : E3 → ℝ) x =
      (∫ x in T.cellOpen K, (a.cellPoly K : E3 → ℝ) x * (b₁.cellPoly K : E3 → ℝ) x) +
        (∫ x in T.cellOpen K, (a.cellPoly K : E3 → ℝ) x * (b₂.cellPoly K : E3 → ℝ) x) := by
  rw [← integral_add (integrableOn_cellPoly_mul_dl K a b₁) (integrableOn_cellPoly_mul_dl K a b₂)]
  refine setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ ?_
  simp only [cellPoly_add, Submodule.coe_add, Pi.add_apply]; ring

private lemma cellMul_smul_right {T : PeriodicPolyhedralPartition} {kind : PolyElementKind}
    {k : ℕ} (K : T.Cell) (c : ℝ) (a b : BrokenPoly T kind k) :
    ∫ x in T.cellOpen K, (a.cellPoly K : E3 → ℝ) x * ((c • b).cellPoly K : E3 → ℝ) x =
      c * ∫ x in T.cellOpen K, (a.cellPoly K : E3 → ℝ) x * (b.cellPoly K : E3 → ℝ) x := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ ?_
  simp only [cellPoly_smul, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]; ring

private lemma cellMul_add_left {T : PeriodicPolyhedralPartition} {kind : PolyElementKind}
    {k : ℕ} (K : T.Cell) (a₁ a₂ b : BrokenPoly T kind k) :
    ∫ x in T.cellOpen K, ((a₁ + a₂).cellPoly K : E3 → ℝ) x * (b.cellPoly K : E3 → ℝ) x =
      (∫ x in T.cellOpen K, (a₁.cellPoly K : E3 → ℝ) x * (b.cellPoly K : E3 → ℝ) x) +
        (∫ x in T.cellOpen K, (a₂.cellPoly K : E3 → ℝ) x * (b.cellPoly K : E3 → ℝ) x) := by
  rw [← integral_add (integrableOn_cellPoly_mul_dl K a₁ b) (integrableOn_cellPoly_mul_dl K a₂ b)]
  refine setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ ?_
  simp only [cellPoly_add, Submodule.coe_add, Pi.add_apply]; ring

private lemma cellMul_smul_left {T : PeriodicPolyhedralPartition} {kind : PolyElementKind}
    {k : ℕ} (K : T.Cell) (c : ℝ) (a b : BrokenPoly T kind k) :
    ∫ x in T.cellOpen K, ((c • a).cellPoly K : E3 → ℝ) x * (b.cellPoly K : E3 → ℝ) x =
      c * ∫ x in T.cellOpen K, (a.cellPoly K : E3 → ℝ) x * (b.cellPoly K : E3 → ℝ) x := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ ?_
  simp only [cellPoly_smul, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]; ring

/-- Cell integrability of `angularAvg (f (toUnitAddTorus x)) * p x` on `T.cellOpen K`. -/
theorem integrableOn_angularAvg_mul_cellPoly {T : PeriodicPolyhedralPartition}
    {kind : PolyElementKind} {k : ℕ} (K : T.Cell) {f : T3 → S2 → ℝ}
    (hf : MemLp (Function.uncurry f) 2 (volume.prod sphereMeas)) (p : localPolySpace kind k) :
    IntegrableOn (fun x : E3 ↦ angularAvg (f (toUnitAddTorus x)) * (p : E3 → ℝ) x)
      (T.cellOpen K) volume := by
  have hc : (fun x : E3 ↦ angularAvg (f (toUnitAddTorus x)) * (p : E3 → ℝ) x) =
      fun x : E3 ↦ (Real.sqrt (4 * Real.pi))⁻¹ *
        (pnMomentF 0 f 0 (toUnitAddTorus x) * (p : E3 → ℝ) x) := by
    ext x; rw [pnMomentF_zero]
    have hne : Real.sqrt (4 * Real.pi) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)).ne'
    field_simp [hne]
  rw [hc]
  exact (integrableOn_pnMomentF_mul_cellPoly (N := 0) K hf 0 p).const_mul _

private def singleCellBrokenPoly {T : PeriodicPolyhedralPartition} {kind : PolyElementKind}
    {k : ℕ} (K : T.Cell) (p : localPolySpace kind k) : BrokenPoly T kind k where
  cellPoly K' := if K' = K then p else 0

private def singleCellVecBrokenPoly {T : PeriodicPolyhedralPartition} {kind : PolyElementKind}
    {k : ℕ} (i : Fin 3) (K : T.Cell) (p : localPolySpace kind k) :
    Fin 3 → BrokenPoly T kind k :=
  fun j ↦ if j = i then singleCellBrokenPoly K p else 0

private lemma cellPoly_eq_zero_of_test_vec_zero {T : PeriodicPolyhedralPartition}
    {kind : PolyElementKind} {k : ℕ} (F : Fin 3 → BrokenPoly T kind k)
    (htest : ∀ v₁ : Fin 3 → BrokenPoly T kind k,
      ∑ K : T.Cell, ∑ i : Fin 3, ∫ x in T.cellOpen K,
        ((F i).cellPoly K : E3 → ℝ) x * ((v₁ i).cellPoly K : E3 → ℝ) x = 0)
    (i : Fin 3) (K : T.Cell) : (F i).cellPoly K = 0 := by
  let u : BrokenPoly T kind k := singleCellBrokenPoly K ((F i).cellPoly K)
  have h := htest (singleCellVecBrokenPoly i K ((F i).cellPoly K))
  have hl2 : brokenL2Inner u u = 0 := by
    rw [brokenL2Inner_def, Finset.sum_eq_single K]
    · rw [Finset.sum_eq_single K] at h
      · rw [Finset.sum_eq_single i] at h
        · simpa [u, singleCellVecBrokenPoly, singleCellBrokenPoly] using h
        · intro j _ hj; simp [singleCellVecBrokenPoly, hj]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      · intro K' _ hK'; refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hj : j = i <;> simp [singleCellVecBrokenPoly, singleCellBrokenPoly, hj, hK']
      · intro hm; exact absurd (Finset.mem_univ K) hm
    · intro K' _ hK'; simp [u, singleCellBrokenPoly, hK']
    · intro hm; exact absurd (Finset.mem_univ K) hm
  have hu0 : u = 0 := (brokenL2Inner_self_eq_zero_iff u).mp hl2
  simpa [u, singleCellBrokenPoly] using congrArg (fun w : BrokenPoly T kind k ↦ w.cellPoly K) hu0

/-- Continuous Galerkin weak diffusion equation `\eqref{eq:diff_fem}` on
$C_0 \cap V^{h,1}$ with cellwise constant positive cross-sections
$\sigma_{\mathrm{t}, K}, \sigma_{\mathrm{a}, K}$. -/
def IsDiffusionCG1Solution (T : PeriodicPolyhedralPartition) (kind : PolyElementKind)
    (σ_t_K σ_a_K : T.Cell → ℝ) (f : T3 → S2 → ℝ)
    (φ₀ : continuousPeriodicSubmodule T kind 1) : Prop :=
  ∀ v₀ : continuousPeriodicSubmodule T kind 1,
    ∑ K : T.Cell,
      ((1 / (3 * σ_t_K K)) *
        (∑ i : Fin 3, ∫ x in T.cellOpen K,
          ((partialDerivBroken i φ₀.1).cellPoly K : E3 → ℝ) x *
            ((partialDerivBroken i v₀.1).cellPoly K : E3 → ℝ) x) +
        σ_a_K K * ∫ x in T.cellOpen K,
          (φ₀.1.cellPoly K : E3 → ℝ) x * (v₀.1.cellPoly K : E3 → ℝ) x) =
      (4 * Real.pi) * ∑ K : T.Cell, ∫ x in T.cellOpen K,
        angularAvg (f (toUnitAddTorus x)) * (v₀.1.cellPoly K : E3 → ℝ) x

/-- Explicit definitional expansion of `IsDiffusionCG1Solution`. -/
lemma isDiffusionCG1Solution_def (T : PeriodicPolyhedralPartition) (kind : PolyElementKind)
    (σ_t_K σ_a_K : T.Cell → ℝ) (f : T3 → S2 → ℝ)
    (φ₀ : continuousPeriodicSubmodule T kind 1) :
    IsDiffusionCG1Solution T kind σ_t_K σ_a_K f φ₀ =
      (∀ v₀ : continuousPeriodicSubmodule T kind 1,
        ∑ K : T.Cell,
          ((1 / (3 * σ_t_K K)) *
            (∑ i : Fin 3, ∫ x in T.cellOpen K,
              ((partialDerivBroken i φ₀.1).cellPoly K : E3 → ℝ) x *
                ((partialDerivBroken i v₀.1).cellPoly K : E3 → ℝ) x) +
            σ_a_K K * ∫ x in T.cellOpen K,
              (φ₀.1.cellPoly K : E3 → ℝ) x * (v₀.1.cellPoly K : E3 → ℝ) x) =
          (4 * Real.pi) * ∑ K : T.Cell, ∫ x in T.cellOpen K,
            angularAvg (f (toUnitAddTorus x)) * (v₀.1.cellPoly K : E3 → ℝ) x) := by rfl

/-- Characterization equivalence for `IsDiffusionCG1Solution`. -/
lemma isDiffusionCG1Solution_iff {T : PeriodicPolyhedralPartition} {kind : PolyElementKind}
    {σ_t_K σ_a_K : T.Cell → ℝ} {f : T3 → S2 → ℝ}
    {φ₀ : continuousPeriodicSubmodule T kind 1} :
    IsDiffusionCG1Solution T kind σ_t_K σ_a_K f φ₀ ↔
      ∀ v₀ : continuousPeriodicSubmodule T kind 1,
        ∑ K : T.Cell,
          ((1 / (3 * σ_t_K K)) *
            (∑ i : Fin 3, ∫ x in T.cellOpen K,
              ((partialDerivBroken i φ₀.1).cellPoly K : E3 → ℝ) x *
                ((partialDerivBroken i v₀.1).cellPoly K : E3 → ℝ) x) +
            σ_a_K K * ∫ x in T.cellOpen K,
              (φ₀.1.cellPoly K : E3 → ℝ) x * (v₀.1.cellPoly K : E3 → ℝ) x) =
          (4 * Real.pi) * ∑ K : T.Cell, ∫ x in T.cellOpen K,
            angularAvg (f (toUnitAddTorus x)) * (v₀.1.cellPoly K : E3 → ℝ) x := by rfl

private lemma diffLimit_iff_abstractCG1 {T : PeriodicPolyhedralPartition}
    {kind : PolyElementKind} {k₁ : ℕ} {σ_t σ_a : T3 → ℝ} {σ_t_K σ_a_K : T.Cell → ℝ}
    {f : T3 → S2 → ℝ} (hσt_pos : ∀ K, 0 < σ_t_K K)
    (hσt_eq : ∀ K, ∀ x ∈ T.cellOpen K, σ_t (toUnitAddTorus x) = σ_t_K K)
    (hσa_eq : ∀ K, ∀ x ∈ T.cellOpen K, σ_a (toUnitAddTorus x) = σ_a_K K)
    (D : Fin 3 → BrokenPoly T kind 1 →ₗ[ℝ] BrokenPoly T kind k₁)
    (hD_orth : ∀ (w : BrokenPoly T kind k₁) (u : BrokenPoly T kind 1) (K : T.Cell) (i : Fin 3),
      ∫ x in T.cellOpen K, (w.cellPoly K : E3 → ℝ) x *
          ((partialDerivBroken i u).cellPoly K : E3 → ℝ) x =
        ∫ x in T.cellOpen K, (w.cellPoly K : E3 → ℝ) x * ((D i u).cellPoly K : E3 → ℝ) x)
    (φ₀ : continuousPeriodicSubmodule T kind 1) (J₀ : Fin 3 → BrokenPoly T kind k₁) :
    IsDiffLimitSolution T kind 1 k₁ σ_t σ_a f φ₀ J₀ ↔
      (∀ v₀ : continuousPeriodicSubmodule T kind 1,
        ∑ K : T.Cell,
          ((1 / (3 * σ_t_K K)) *
            (∑ i : Fin 3, ∫ x in T.cellOpen K,
              ((D i φ₀.1).cellPoly K : E3 → ℝ) x * ((D i v₀.1).cellPoly K : E3 → ℝ) x) +
            σ_a_K K * ∫ x in T.cellOpen K,
              (φ₀.1.cellPoly K : E3 → ℝ) x * (v₀.1.cellPoly K : E3 → ℝ) x) =
          (4 * Real.pi) * ∑ K : T.Cell, ∫ x in T.cellOpen K,
            angularAvg (f (toUnitAddTorus x)) * (v₀.1.cellPoly K : E3 → ℝ) x) ∧
      ∀ (i : Fin 3) (K : T.Cell),
        (J₀ i).cellPoly K = -(3 * σ_t_K K)⁻¹ • (D i φ₀.1).cellPoly K := by
  have hσa_int (v₀ : continuousPeriodicSubmodule T kind 1) (K : T.Cell) :
      ∫ x in T.cellOpen K, σ_a (toUnitAddTorus x) * (φ₀.1.cellPoly K : E3 → ℝ) x *
          (v₀.1.cellPoly K : E3 → ℝ) x =
        σ_a_K K * ∫ x in T.cellOpen K,
          (φ₀.1.cellPoly K : E3 → ℝ) x * (v₀.1.cellPoly K : E3 → ℝ) x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x hx ↦ ?_
    rw [hσa_eq K x hx]; ring
  have hσt_int (v₁ : Fin 3 → BrokenPoly T kind k₁) (K : T.Cell) :
      ∫ x in T.cellOpen K, σ_t (toUnitAddTorus x) *
          ∑ i : Fin 3, ((J₀ i).cellPoly K : E3 → ℝ) x * ((v₁ i).cellPoly K : E3 → ℝ) x =
        ∑ i : Fin 3, σ_t_K K * ∫ x in T.cellOpen K,
          ((J₀ i).cellPoly K : E3 → ℝ) x * ((v₁ i).cellPoly K : E3 → ℝ) x := by
    have heq : Set.EqOn
        (fun x ↦ σ_t (toUnitAddTorus x) *
          ∑ i : Fin 3, ((J₀ i).cellPoly K : E3 → ℝ) x * ((v₁ i).cellPoly K : E3 → ℝ) x)
        (fun x ↦ ∑ i : Fin 3,
          σ_t_K K * (((J₀ i).cellPoly K : E3 → ℝ) x * ((v₁ i).cellPoly K : E3 → ℝ) x))
        (T.cellOpen K) := fun x hx ↦ by dsimp only; rw [hσt_eq K x hx, Finset.mul_sum]
    rw [setIntegral_congr_fun (T.measurableSet_cellOpen K) heq,
      integral_finsetSum Finset.univ fun i _ ↦
        (integrableOn_cellPoly_mul_dl K (J₀ i) (v₁ i)).const_mul (σ_t_K K)]
    exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  have hcomb_b (v₁ : Fin 3 → BrokenPoly T kind k₁) :
      ∑ K : T.Cell,
        ((1 / 3 : ℝ) * (∑ i : Fin 3, ∫ x in T.cellOpen K,
            ((partialDerivBroken i φ₀.1).cellPoly K : E3 → ℝ) x *
              ((v₁ i).cellPoly K : E3 → ℝ) x) +
          ∫ x in T.cellOpen K, σ_t (toUnitAddTorus x) *
            ∑ i : Fin 3, ((J₀ i).cellPoly K : E3 → ℝ) x * ((v₁ i).cellPoly K : E3 → ℝ) x) =
      ∑ K : T.Cell, ∑ i : Fin 3, ∫ x in T.cellOpen K,
        (((1 / 3 : ℝ) • D i φ₀.1 + σ_t_K K • J₀ i).cellPoly K : E3 → ℝ) x *
          ((v₁ i).cellPoly K : E3 → ℝ) x := by
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [hσt_int v₁ K, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hD_i : ∫ x in T.cellOpen K, ((partialDerivBroken i φ₀.1).cellPoly K : E3 → ℝ) x *
          ((v₁ i).cellPoly K : E3 → ℝ) x =
        ∫ x in T.cellOpen K, ((D i φ₀.1).cellPoly K : E3 → ℝ) x *
          ((v₁ i).cellPoly K : E3 → ℝ) x := by
      rw [setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ mul_comm _ _,
        hD_orth (v₁ i) φ₀.1 K i]
      exact setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ mul_comm _ _
    rw [hD_i, ← integral_const_mul, ← integral_const_mul, ← integral_add
      ((integrableOn_cellPoly_mul_dl K (D i φ₀.1) (v₁ i)).const_mul (1 / 3 : ℝ))
      ((integrableOn_cellPoly_mul_dl K (J₀ i) (v₁ i)).const_mul (σ_t_K K))]
    refine setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ ?_
    simp only [cellPoly_add, cellPoly_smul, Submodule.coe_add, Submodule.coe_smul_of_tower,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h_elim (hJ : ∀ (i : Fin 3) (K : T.Cell),
      (J₀ i).cellPoly K = -(3 * σ_t_K K)⁻¹ • (D i φ₀.1).cellPoly K)
      (v₀ : continuousPeriodicSubmodule T kind 1) :
      (∑ K : T.Cell,
        ((1 / (3 * σ_t_K K)) *
          (∑ i : Fin 3, ∫ x in T.cellOpen K,
            ((D i φ₀.1).cellPoly K : E3 → ℝ) x * ((D i v₀.1).cellPoly K : E3 → ℝ) x) +
          σ_a_K K * ∫ x in T.cellOpen K,
            (φ₀.1.cellPoly K : E3 → ℝ) x * (v₀.1.cellPoly K : E3 → ℝ) x)) =
      ∑ K : T.Cell,
        (-(∑ i : Fin 3, ∫ x in T.cellOpen K,
            ((J₀ i).cellPoly K : E3 → ℝ) x * ((partialDerivBroken i v₀.1).cellPoly K : E3 → ℝ) x) +
          ∫ x in T.cellOpen K, σ_a (toUnitAddTorus x) * (φ₀.1.cellPoly K : E3 → ℝ) x *
            (v₀.1.cellPoly K : E3 → ℝ) x) := by
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [hσa_int v₀ K, Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hD_orth (J₀ i) v₀.1 K i, ← integral_const_mul, ← integral_neg]
    refine setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ ?_
    have hJx : ((J₀ i).cellPoly K : E3 → ℝ) x =
        -(3 * σ_t_K K)⁻¹ * ((D i φ₀.1).cellPoly K : E3 → ℝ) x := by
      simpa using congrArg (fun p : localPolySpace kind k₁ ↦ (p : E3 → ℝ) x) (hJ i K)
    rw [hJx]; have ht_ne : σ_t_K K ≠ 0 := (hσt_pos K).ne'; field_simp [ht_ne]
  rw [isDiffLimitSolution_iff]
  constructor
  · rintro ⟨ha, hb⟩
    have hJ : ∀ (i : Fin 3) (K : T.Cell),
        (J₀ i).cellPoly K = -(3 * σ_t_K K)⁻¹ • (D i φ₀.1).cellPoly K := by
      have hzero : ∀ (i : Fin 3) (K : T.Cell),
          (1 / 3 : ℝ) • (D i φ₀.1).cellPoly K + σ_t_K K • (J₀ i).cellPoly K = 0 := by
        intro i K
        exact cellPoly_eq_zero_of_test_vec_zero
          (fun j ↦ ⟨fun K' ↦ ((1 / 3 : ℝ) • D j φ₀.1 + σ_t_K K' • J₀ j).cellPoly K'⟩)
          (fun v₁ ↦ by rw [← hcomb_b v₁]; exact hb v₁) i K
      intro i K; ext x
      have hx := congrArg (fun p : localPolySpace kind k₁ ↦ (p : E3 → ℝ) x) (hzero i K)
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_zero, Pi.add_apply,
        Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hx ⊢
      have ht_ne : σ_t_K K ≠ 0 := (hσt_pos K).ne'; field_simp [ht_ne] at hx ⊢; linarith
    exact ⟨fun v₀ ↦ (h_elim hJ v₀).trans (ha v₀), hJ⟩
  · rintro ⟨hCG, hJ⟩
    refine ⟨fun v₀ ↦ (h_elim hJ v₀).symm.trans (hCG v₀), fun v₁ ↦ ?_⟩
    rw [hcomb_b v₁]
    refine Finset.sum_eq_zero fun K _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    have hzero : ((1 / 3 : ℝ) • D i φ₀.1 + σ_t_K K • J₀ i).cellPoly K = 0 := by
      ext x
      have hJx : ((J₀ i).cellPoly K : E3 → ℝ) x =
          -(3 * σ_t_K K)⁻¹ * ((D i φ₀.1).cellPoly K : E3 → ℝ) x := by
        simpa using congrArg (fun p : localPolySpace kind k₁ ↦ (p : E3 → ℝ) x) (hJ i K)
      simp only [cellPoly_add, cellPoly_smul, Submodule.coe_add, Submodule.coe_smul_of_tower,
        Submodule.coe_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hJx]
      have ht_ne : σ_t_K K ≠ 0 := (hσt_pos K).ne'; field_simp [ht_ne]; ring
    rw [hzero]; simp

/-- Exact equivalence between `IsDiffLimitSolution` with $(k_0, k_1) = (1, 1)$ and
`IsDiffusionCG1Solution` (`\eqref{eq:diff_fem}`) for both rectangular ($\mathbb{Q}_1$) and
simplicial ($\mathbb{P}_1$) elements under cellwise constant positive cross-sections. -/
theorem isDiffLimitSolution_iff_isDiffusionCG1Solution_one_one
    {T : PeriodicPolyhedralPartition} {kind : PolyElementKind}
    {σ_t σ_a : T3 → ℝ} {σ_t_K σ_a_K : T.Cell → ℝ} {f : T3 → S2 → ℝ}
    (hσt_pos : ∀ K, 0 < σ_t_K K)
    (hσt_eq : ∀ K, ∀ x ∈ T.cellOpen K, σ_t (toUnitAddTorus x) = σ_t_K K)
    (hσa_eq : ∀ K, ∀ x ∈ T.cellOpen K, σ_a (toUnitAddTorus x) = σ_a_K K)
    (φ₀ : continuousPeriodicSubmodule T kind 1) (J₀ : Fin 3 → BrokenPoly T kind 1) :
    IsDiffLimitSolution T kind 1 1 σ_t σ_a f φ₀ J₀ ↔
      IsDiffusionCG1Solution T kind σ_t_K σ_a_K f φ₀ ∧
        ∀ (i : Fin 3) (K : T.Cell),
          (J₀ i).cellPoly K = -(3 * σ_t_K K)⁻¹ • (partialDerivBroken i φ₀.1).cellPoly K :=
  diffLimit_iff_abstractCG1 hσt_pos hσt_eq hσa_eq partialDerivBroken
    (fun _ _ _ _ ↦ rfl) φ₀ J₀

private lemma abstractDiffCG1_unique {T : PeriodicPolyhedralPartition}
    {kind : PolyElementKind} {k₁ : ℕ} {σ_t_K σ_a_K : T.Cell → ℝ} {f : T3 → S2 → ℝ}
    (hσt_pos : ∀ K, 0 < σ_t_K K) (hσa_pos : ∀ K, 0 < σ_a_K K)
    (D : Fin 3 → BrokenPoly T kind 1 →ₗ[ℝ] BrokenPoly T kind k₁)
    {φ₁ φ₂ : continuousPeriodicSubmodule T kind 1}
    (h₁ : ∀ v₀ : continuousPeriodicSubmodule T kind 1,
      ∑ K : T.Cell,
        ((1 / (3 * σ_t_K K)) *
          (∑ i : Fin 3, ∫ x in T.cellOpen K,
            ((D i φ₁.1).cellPoly K : E3 → ℝ) x * ((D i v₀.1).cellPoly K : E3 → ℝ) x) +
          σ_a_K K * ∫ x in T.cellOpen K,
            (φ₁.1.cellPoly K : E3 → ℝ) x * (v₀.1.cellPoly K : E3 → ℝ) x) =
        (4 * Real.pi) * ∑ K : T.Cell, ∫ x in T.cellOpen K,
          angularAvg (f (toUnitAddTorus x)) * (v₀.1.cellPoly K : E3 → ℝ) x)
    (h₂ : ∀ v₀ : continuousPeriodicSubmodule T kind 1,
      ∑ K : T.Cell,
        ((1 / (3 * σ_t_K K)) *
          (∑ i : Fin 3, ∫ x in T.cellOpen K,
            ((D i φ₂.1).cellPoly K : E3 → ℝ) x * ((D i v₀.1).cellPoly K : E3 → ℝ) x) +
          σ_a_K K * ∫ x in T.cellOpen K,
            (φ₂.1.cellPoly K : E3 → ℝ) x * (v₀.1.cellPoly K : E3 → ℝ) x) =
        (4 * Real.pi) * ∑ K : T.Cell, ∫ x in T.cellOpen K,
          angularAvg (f (toUnitAddTorus x)) * (v₀.1.cellPoly K : E3 → ℝ) x) :
    φ₁ = φ₂ := by
  let φ : continuousPeriodicSubmodule T kind 1 := φ₁ - φ₂
  have hsub : ∑ K : T.Cell,
      ((1 / (3 * σ_t_K K)) *
        (∑ i : Fin 3, ∫ x in T.cellOpen K, ((D i φ.1).cellPoly K : E3 → ℝ) x ^ 2) +
        σ_a_K K * ∫ x in T.cellOpen K, (φ.1.cellPoly K : E3 → ℝ) x ^ 2) = 0 := by
    have hd := congrArg₂ (· - ·) (h₁ φ) (h₂ φ)
    rw [sub_self, ← Finset.sum_sub_distrib] at hd
    refine Eq.trans ?_ hd
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    have hφ : φ.1 = φ₁.1 - φ₂.1 := rfl
    have hD_sub (i : Fin 3) :
        ∫ x in T.cellOpen K, ((D i φ.1).cellPoly K : E3 → ℝ) x ^ 2 =
          (∫ x in T.cellOpen K, ((D i φ₁.1).cellPoly K : E3 → ℝ) x *
              ((D i φ.1).cellPoly K : E3 → ℝ) x) -
            (∫ x in T.cellOpen K, ((D i φ₂.1).cellPoly K : E3 → ℝ) x *
              ((D i φ.1).cellPoly K : E3 → ℝ) x) := by
      have hsq : ∫ x in T.cellOpen K, ((D i φ.1).cellPoly K : E3 → ℝ) x ^ 2 =
          ∫ x in T.cellOpen K, ((D i φ.1).cellPoly K : E3 → ℝ) x *
            ((D i φ.1).cellPoly K : E3 → ℝ) x :=
        setIntegral_congr_fun (T.measurableSet_cellOpen K) fun _ _ ↦ sq _
      have hadd : D i φ₁.1 = D i φ.1 + D i φ₂.1 := by rw [← map_add, hφ, sub_add_cancel]
      rw [hsq, eq_sub_iff_add_eq, ← cellMul_add_left K (D i φ.1) (D i φ₂.1) (D i φ.1), ← hadd]
    have h0_sub :
        ∫ x in T.cellOpen K, (φ.1.cellPoly K : E3 → ℝ) x ^ 2 =
          (∫ x in T.cellOpen K, (φ₁.1.cellPoly K : E3 → ℝ) x * (φ.1.cellPoly K : E3 → ℝ) x) -
            (∫ x in T.cellOpen K, (φ₂.1.cellPoly K : E3 → ℝ) x * (φ.1.cellPoly K : E3 → ℝ) x) := by
      have hsq : ∫ x in T.cellOpen K, (φ.1.cellPoly K : E3 → ℝ) x ^ 2 =
          ∫ x in T.cellOpen K, (φ.1.cellPoly K : E3 → ℝ) x * (φ.1.cellPoly K : E3 → ℝ) x :=
        setIntegral_congr_fun (T.measurableSet_cellOpen K) fun _ _ ↦ sq _
      rw [hsq, eq_sub_iff_add_eq, ← cellMul_add_left K φ.1 φ₂.1 φ.1,
        show φ.1 + φ₂.1 = φ₁.1 from by rw [hφ]; abel]
    simp_rw [hD_sub, h0_sub, Finset.sum_sub_distrib]; ring
  have hK_nn (K : T.Cell) :
      0 ≤ (1 / (3 * σ_t_K K)) *
        (∑ i : Fin 3, ∫ x in T.cellOpen K, ((D i φ.1).cellPoly K : E3 → ℝ) x ^ 2) ∧
      0 ≤ σ_a_K K * ∫ x in T.cellOpen K, (φ.1.cellPoly K : E3 → ℝ) x ^ 2 :=
    ⟨mul_nonneg (div_nonneg zero_le_one (mul_pos (by norm_num) (hσt_pos K)).le)
      (Finset.sum_nonneg fun i _ ↦ setIntegral_nonneg (T.measurableSet_cellOpen K)
        fun _ _ ↦ sq_nonneg _),
     mul_nonneg (hσa_pos K).le
      (setIntegral_nonneg (T.measurableSet_cellOpen K) fun _ _ ↦ sq_nonneg _)⟩
  have hK0 := (Finset.sum_eq_zero_iff_of_nonneg fun K _ ↦
    add_nonneg (hK_nn K).1 (hK_nn K).2).mp hsub
  have hφ0 : φ.1 = 0 := by
    refine (brokenL2Inner_self_eq_zero_iff φ.1).mp ?_
    rw [brokenL2Inner_def]
    refine Finset.sum_eq_zero fun K _ ↦ ?_
    have hK := hK0 K (Finset.mem_univ K)
    have hzero_a : σ_a_K K * ∫ x in T.cellOpen K, (φ.1.cellPoly K : E3 → ℝ) x ^ 2 = 0 := by
      linarith [(hK_nn K).1, (hK_nn K).2]
    simpa [sq] using (mul_eq_zero.mp hzero_a).resolve_left (hσa_pos K).ne'
  exact Subtype.ext (sub_eq_zero.mp hφ0)

private lemma existsUnique_abstractDiffCG1 {T : PeriodicPolyhedralPartition}
    {kind : PolyElementKind} {k₁ : ℕ} {σ_t_K σ_a_K : T.Cell → ℝ} {f : T3 → S2 → ℝ}
    (hσt_pos : ∀ K, 0 < σ_t_K K) (hσa_pos : ∀ K, 0 < σ_a_K K)
    (hf : MemLp (Function.uncurry f) 2 (volume.prod sphereMeas))
    (D : Fin 3 → BrokenPoly T kind 1 →ₗ[ℝ] BrokenPoly T kind k₁) :
    ∃! φ₀ : continuousPeriodicSubmodule T kind 1,
      ∀ v₀ : continuousPeriodicSubmodule T kind 1,
        ∑ K : T.Cell,
          ((1 / (3 * σ_t_K K)) *
            (∑ i : Fin 3, ∫ x in T.cellOpen K,
              ((D i φ₀.1).cellPoly K : E3 → ℝ) x * ((D i v₀.1).cellPoly K : E3 → ℝ) x) +
            σ_a_K K * ∫ x in T.cellOpen K,
              (φ₀.1.cellPoly K : E3 → ℝ) x * (v₀.1.cellPoly K : E3 → ℝ) x) =
          (4 * Real.pi) * ∑ K : T.Cell, ∫ x in T.cellOpen K,
            angularAvg (f (toUnitAddTorus x)) * (v₀.1.cellPoly K : E3 → ℝ) x := by
  let V := continuousPeriodicSubmodule T kind 1
  have _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let B_lm : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ ∑ K : T.Cell,
            ((1 / (3 * σ_t_K K)) *
              (∑ i : Fin 3, ∫ x in T.cellOpen K,
                ((D i u.1).cellPoly K : E3 → ℝ) x * ((D i v.1).cellPoly K : E3 → ℝ) x) +
              σ_a_K K * ∫ x in T.cellOpen K,
                (u.1.cellPoly K : E3 → ℝ) x * (v.1.cellPoly K : E3 → ℝ) x)
          map_add' := fun v₁ v₂ ↦ by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun K _ ↦ ?_
            simp_rw [Submodule.coe_add, map_add, cellMul_add_right, Finset.sum_add_distrib]; ring
          map_smul' := fun c v ↦ by
            simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun K _ ↦ ?_
            simp_rw [SetLike.val_smul, map_smul, cellMul_smul_right, ← Finset.mul_sum]; ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun K _ ↦ ?_
        simp_rw [Submodule.coe_add, map_add, cellMul_add_left, Finset.sum_add_distrib]; ring
      map_smul' := fun c u ↦ by
        ext v; simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun K _ ↦ ?_
        simp_rw [SetLike.val_smul, map_smul, cellMul_smul_left, ← Finset.mul_sum]; ring }
  let B : V →L[ℝ] V →L[ℝ] ℝ :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp B_lm).toContinuousLinearMap
  let rhs_lm : V →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ (4 * Real.pi) * ∑ K : T.Cell, ∫ x in T.cellOpen K,
        angularAvg (f (toUnitAddTorus x)) * (v.1.cellPoly K : E3 → ℝ) x
      map_add' := fun v₁ v₂ ↦ by
        rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
        refine Finset.sum_congr rfl fun K _ ↦ ?_
        rw [← integral_add (integrableOn_angularAvg_mul_cellPoly K hf (v₁.1.cellPoly K))
          (integrableOn_angularAvg_mul_cellPoly K hf (v₂.1.cellPoly K))]
        refine setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ ?_
        simp only [Submodule.coe_add, cellPoly_add, Pi.add_apply]; ring
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        have hK (K : T.Cell) :
            ∫ x in T.cellOpen K, angularAvg (f (toUnitAddTorus x)) *
                ((c • v).1.cellPoly K : E3 → ℝ) x =
              c * ∫ x in T.cellOpen K, angularAvg (f (toUnitAddTorus x)) *
                (v.1.cellPoly K : E3 → ℝ) x := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ ?_
          simp only [SetLike.val_smul, cellPoly_smul, Pi.smul_apply, smul_eq_mul]; ring
        simp_rw [hK, ← Finset.mul_sum]; ring }
  have _ : Nonempty T.Cell := T.cellNonempty
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty σ_a_K
  have hc_pos : 0 < c := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun K _ ↦ hσa_pos K
  have hB : IsCoercive B := by
    refine ⟨c, hc_pos, fun u ↦ ?_⟩
    rw [mul_assoc, ← sq, show ‖u‖ = ‖(u : BrokenPoly T kind 1)‖ from rfl,
      norm_sq_brokenPoly_eq, Finset.mul_sum]
    change _ ≤ ∑ K : T.Cell,
      ((1 / (3 * σ_t_K K)) *
        (∑ i : Fin 3, ∫ x in T.cellOpen K,
          ((D i u.1).cellPoly K : E3 → ℝ) x * ((D i u.1).cellPoly K : E3 → ℝ) x) +
        σ_a_K K * ∫ x in T.cellOpen K,
          (u.1.cellPoly K : E3 → ℝ) x * (u.1.cellPoly K : E3 → ℝ) x)
    refine Finset.sum_le_sum fun K _ ↦ ?_
    have hd_nn : 0 ≤ (1 / (3 * σ_t_K K)) *
        (∑ i : Fin 3, ∫ x in T.cellOpen K,
          ((D i u.1).cellPoly K : E3 → ℝ) x * ((D i u.1).cellPoly K : E3 → ℝ) x) :=
      mul_nonneg (div_nonneg zero_le_one (mul_pos (by norm_num) (hσt_pos K)).le)
        (Finset.sum_nonneg fun i _ ↦ setIntegral_nonneg (T.measurableSet_cellOpen K)
          fun _ _ ↦ mul_self_nonneg _)
    have hsq : ∫ x in T.cellOpen K, (u.1.cellPoly K : E3 → ℝ) x ^ 2 =
        ∫ x in T.cellOpen K, (u.1.cellPoly K : E3 → ℝ) x * (u.1.cellPoly K : E3 → ℝ) x :=
      setIntegral_congr_fun (T.measurableSet_cellOpen K) fun _ _ ↦ sq _
    have hle_a : c * ∫ x in T.cellOpen K, (u.1.cellPoly K : E3 → ℝ) x ^ 2 ≤
        σ_a_K K * ∫ x in T.cellOpen K,
          (u.1.cellPoly K : E3 → ℝ) x * (u.1.cellPoly K : E3 → ℝ) x := by
      rw [← hsq]
      exact mul_le_mul_of_nonneg_right (Finset.inf'_le σ_a_K (Finset.mem_univ K))
        (setIntegral_nonneg (T.measurableSet_cellOpen K) fun _ _ ↦ sq_nonneg _)
    linarith
  exact hB.existsUnique_forall_eq rhs_lm.toContinuousLinearMap

/-- Uniqueness of solutions to `IsDiffusionCG1Solution` under cellwise positive
cross-sections $\sigma_{\mathrm{t}, K}, \sigma_{\mathrm{a}, K} > 0$. -/
theorem isDiffusionCG1Solution_unique {T : PeriodicPolyhedralPartition} {kind : PolyElementKind}
    {σ_t_K σ_a_K : T.Cell → ℝ} {f : T3 → S2 → ℝ}
    (hσt_pos : ∀ K, 0 < σ_t_K K) (hσa_pos : ∀ K, 0 < σ_a_K K)
    {φ₁ φ₂ : continuousPeriodicSubmodule T kind 1}
    (h₁ : IsDiffusionCG1Solution T kind σ_t_K σ_a_K f φ₁)
    (h₂ : IsDiffusionCG1Solution T kind σ_t_K σ_a_K f φ₂) : φ₁ = φ₂ :=
  abstractDiffCG1_unique hσt_pos hσa_pos partialDerivBroken h₁ h₂

/-- Existence and uniqueness of the CG diffusion solution `IsDiffusionCG1Solution` for any
cellwise positive cross-sections and $L^2(\mathbb{T}^3 \times \mathbb{S}^2)$ source $f$. -/
theorem existsUnique_isDiffusionCG1Solution (T : PeriodicPolyhedralPartition)
    (kind : PolyElementKind) {σ_t_K σ_a_K : T.Cell → ℝ} {f : T3 → S2 → ℝ}
    (hσt_pos : ∀ K, 0 < σ_t_K K) (hσa_pos : ∀ K, 0 < σ_a_K K)
    (hf : MemLp (Function.uncurry f) 2 (volume.prod sphereMeas)) :
    ∃! φ₀ : continuousPeriodicSubmodule T kind 1,
      IsDiffusionCG1Solution T kind σ_t_K σ_a_K f φ₀ :=
  existsUnique_abstractDiffCG1 hσt_pos hσa_pos hf partialDerivBroken

/-- Every partial derivative of a degree-$1$ total-degree polynomial ($\mathbb{P}_1$) is a
global constant, hence belongs to `localPolySpace .simplicial 0`. -/
theorem partialDeriv_mem_localPolySpace_zero_of_simplicial_one {p : E3 → ℝ}
    (hp : p ∈ localPolySpace .simplicial 1) (i : Fin 3) :
    (fun x : E3 ↦ fderiv ℝ p x (EuclideanSpace.single i (1 : ℝ))) ∈
      localPolySpace .simplicial 0 := by
  have hconst : ∀ q ∈ localPolySpace .simplicial 1,
      ∃ c : ℝ, (fun x : E3 ↦ fderiv ℝ q x (EuclideanSpace.single i (1 : ℝ))) = fun _ ↦ c := by
    intro q hq
    rw [localPolySpace_simplicial, FiniteElement.totalDegreePolySubmodule_def] at hq
    refine Submodule.span_induction ?_ ⟨0, by ext x; simp⟩ ?_ ?_ hq
    · rintro _ ⟨α, hα, rfl⟩
      rcases eq_or_ne (∑ j : Fin 3, α j) 0 with hsum0 | hsum_ne
      · have hα0 : ∀ j : Fin 3, α j = 0 := fun j ↦
          Finset.sum_eq_zero_iff.mp hsum0 j (Finset.mem_univ j)
        have hfun : FiniteElement.monomialFun α = fun _ : E3 ↦ (1 : ℝ) := by
          ext x; simp [FiniteElement.monomialFun_def, hα0]
        exact ⟨0, by ext x; simp [hfun]⟩
      · have hsum1 : ∑ j : Fin 3, α j = 1 := by omega
        obtain ⟨a, ha_ne⟩ : ∃ a : Fin 3, α a ≠ 0 := by
          by_contra hnone; push Not at hnone
          exact hsum_ne (Finset.sum_eq_zero fun j _ ↦ hnone j)
        have ha_le : α a ≤ 1 :=
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)).trans hα
        have ha1 : α a = 1 := by omega
        have hother : ∀ j : Fin 3, j ≠ a → α j = 0 := by
          intro j hja
          have hpair : α a + α j ≤ ∑ m : Fin 3, α m :=
            Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a) (Finset.mem_univ j)
              hja.symm
          omega
        have hfun : FiniteElement.monomialFun α = (EuclideanSpace.proj (𝕜 := ℝ) a : E3 → ℝ) := by
          ext x; rw [FiniteElement.monomialFun_def, ← Finset.mul_prod_erase Finset.univ _
            (Finset.mem_univ a), ha1, pow_one]
          have hprod : ∏ j ∈ Finset.univ.erase a, x j ^ α j = 1 :=
            Finset.prod_eq_one fun j hj ↦ by rw [hother j (Finset.ne_of_mem_erase hj), pow_zero]
          rw [hprod, mul_one]; rfl
        refine ⟨if a = i then 1 else 0, ?_⟩
        ext x; rw [hfun, ContinuousLinearMap.fderiv]
        simp [EuclideanSpace.single, eq_comm]
    · rintro f₁ f₂ hf₁ hf₂ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
      rw [← FiniteElement.totalDegreePolySubmodule_def] at hf₁ hf₂
      have hd₁ := (FiniteElement.contDiff_of_mem_totalDegreePolySubmodule hf₁).differentiable
        (by simp)
      have hd₂ := (FiniteElement.contDiff_of_mem_totalDegreePolySubmodule hf₂).differentiable
        (by simp)
      exact ⟨c₁ + c₂, by
        ext x; rw [fderiv_add (hd₁ x) (hd₂ x)]; simp [congrFun hc₁ x, congrFun hc₂ x]⟩
    · rintro r f₁ hf₁ ⟨c₁, hc₁⟩
      rw [← FiniteElement.totalDegreePolySubmodule_def] at hf₁
      have hd₁ := (FiniteElement.contDiff_of_mem_totalDegreePolySubmodule hf₁).differentiable
        (by simp)
      exact ⟨r * c₁, by ext x; rw [fderiv_const_smul (hd₁ x)]; simp [congrFun hc₁ x]⟩
  obtain ⟨c, hc⟩ := hconst p hp
  rw [hc]; exact const_mem_localPolySpace .simplicial 0 c

/-- Cellwise partial derivative from piecewise $\mathbb{P}_1$ to piecewise constant
$\mathbb{P}_0$ (`asymp.tex:192`). -/
def partialDerivSimplicialOneZero {T : PeriodicPolyhedralPartition} (i : Fin 3) :
    BrokenPoly T .simplicial 1 →ₗ[ℝ] BrokenPoly T .simplicial 0 where
  toFun v := ⟨fun K ↦
    ⟨fun x ↦ fderiv ℝ (v.cellPoly K : E3 → ℝ) x (EuclideanSpace.single i (1 : ℝ)),
      partialDeriv_mem_localPolySpace_zero_of_simplicial_one (v.cellPoly K).2 i⟩⟩
  map_add' u v := by
    ext K x
    have hu := (contDiff_of_mem_localPolySpace (u.cellPoly K).2).differentiable (by simp) x
    have hv := (contDiff_of_mem_localPolySpace (v.cellPoly K).2).differentiable (by simp) x
    simpa [cellPoly_add] using congrArg
      (fun L : E3 →L[ℝ] ℝ ↦ L (EuclideanSpace.single i (1 : ℝ))) (fderiv_add hu hv)
  map_smul' c u := by
    ext K x
    have hu := (contDiff_of_mem_localPolySpace (u.cellPoly K).2).differentiable (by simp) x
    simpa [cellPoly_smul] using congrArg
      (fun L : E3 →L[ℝ] ℝ ↦ L (EuclideanSpace.single i (1 : ℝ))) (fderiv_const_smul hu c)

/-- Pointwise evaluation of `partialDerivSimplicialOneZero` matches `partialDerivBroken`. -/
@[simp]
theorem cellPoly_partialDerivSimplicialOneZero_apply {T : PeriodicPolyhedralPartition}
    (i : Fin 3) (v : BrokenPoly T .simplicial 1) (K : T.Cell) (x : E3) :
    ((partialDerivSimplicialOneZero i v).cellPoly K : E3 → ℝ) x =
      fderiv ℝ (v.cellPoly K : E3 → ℝ) x (EuclideanSpace.single i (1 : ℝ)) := by rfl

/-- Exact equivalence on simplicial meshes for $(k_0, k_1) = (1, 0)$ (`asymp.tex:192`): since
$\nabla v_0 \in [V^{h,0}]^3$ for $v_0 \in \mathbb{P}_1$, `IsDiffLimitSolution T .simplicial 1 0`
recovers `IsDiffusionCG1Solution` (`\eqref{eq:diff_fem}`) without cell averaging. -/
theorem isDiffLimitSolution_simplicial_one_zero_iff_isDiffusionCG1Solution
    {T : PeriodicPolyhedralPartition} {σ_t σ_a : T3 → ℝ} {σ_t_K σ_a_K : T.Cell → ℝ}
    {f : T3 → S2 → ℝ} (hσt_pos : ∀ K, 0 < σ_t_K K)
    (hσt_eq : ∀ K, ∀ x ∈ T.cellOpen K, σ_t (toUnitAddTorus x) = σ_t_K K)
    (hσa_eq : ∀ K, ∀ x ∈ T.cellOpen K, σ_a (toUnitAddTorus x) = σ_a_K K)
    (φ₀ : continuousPeriodicSubmodule T .simplicial 1)
    (J₀ : Fin 3 → BrokenPoly T .simplicial 0) :
    IsDiffLimitSolution T .simplicial 1 0 σ_t σ_a f φ₀ J₀ ↔
      IsDiffusionCG1Solution T .simplicial σ_t_K σ_a_K f φ₀ ∧
        ∀ (i : Fin 3) (K : T.Cell), (J₀ i).cellPoly K =
          -(3 * σ_t_K K)⁻¹ • (partialDerivSimplicialOneZero i φ₀.1).cellPoly K := by
  have h := diffLimit_iff_abstractCG1 hσt_pos hσt_eq hσa_eq (f := f)
    partialDerivSimplicialOneZero (fun w u K i ↦ by
      simp only [cellPoly_partialDerivBroken_apply, cellPoly_partialDerivSimplicialOneZero_apply])
    φ₀ J₀
  simpa only [isDiffusionCG1Solution_iff, cellPoly_partialDerivBroken_apply,
    cellPoly_partialDerivSimplicialOneZero_apply] using h

end DiffusionCG1

/-! ### Section 2: Cell-Averaged Diffusion Limit (`\eqref{eq:diff_fem_avg}`,
`\eqref{eq:diff_fem_avgnew}`) -/

section AvgDiffusionCG1

/-- Strict positivity of the Lebesgue volume of every open mesh cell `T.cellOpen K`. -/
theorem volume_real_cellOpen_pos (T : PeriodicPolyhedralPartition) (K : T.Cell) :
    0 < (volume : Measure E3).real (T.cellOpen K) := by
  have hpos : 0 < volume (T.cellOpen K) :=
    (T.isOpen_cellOpen K).measure_pos volume (T.cellOpen_nonempty' K)
  have hlt : volume (T.cellOpen K) < ⊤ :=
    lt_of_le_of_lt (measure_mono (T.cellOpen_subset' K))
      (by rw [volume_unitCubeOpen]; exact ENNReal.one_lt_top)
  exact ENNReal.toReal_pos hpos.ne' hlt.ne

/-- Cell average value $|K|^{-1} \int_K v\,\mathrm{d}x$ of a broken polynomial on cell `K`. -/
def cellAvgVal (T : PeriodicPolyhedralPartition) {kind : PolyElementKind} {k : ℕ}
    (v : BrokenPoly T kind k) (K : T.Cell) : ℝ :=
  (volume.real (T.cellOpen K))⁻¹ * ∫ x in T.cellOpen K, (v.cellPoly K : E3 → ℝ) x

/-- Explicit definitional expansion of `cellAvgVal`. -/
lemma cellAvgVal_def (T : PeriodicPolyhedralPartition) {kind : PolyElementKind} {k : ℕ}
    (v : BrokenPoly T kind k) (K : T.Cell) :
    cellAvgVal T v K =
      (volume.real (T.cellOpen K))⁻¹ * ∫ x in T.cellOpen K, (v.cellPoly K : E3 → ℝ) x := by rfl

/-- Cell average of a function constant on cell `K` recovers that constant. -/
lemma cellAvgVal_eq_const {T : PeriodicPolyhedralPartition} {kind : PolyElementKind} {k : ℕ}
    (v : BrokenPoly T kind k) (K : T.Cell) {c : ℝ}
    (hc : ∀ x, (v.cellPoly K : E3 → ℝ) x = c) : cellAvgVal T v K = c := by
  rw [cellAvgVal_def, setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ hc x,
    setIntegral_const, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (volume_real_cellOpen_pos T K).ne', one_mul]

/-- Repaired cellwise average partial derivative $\overline{\partial_i v} \in V^{h,0}$
(`asymp.tex:197`), with the missing $|K|^{-1}$ normalization factor restored. -/
def cellAvgPartialDeriv (T : PeriodicPolyhedralPartition) (kind : PolyElementKind) (k : ℕ)
    (i : Fin 3) (v : BrokenPoly T kind k) : BrokenPoly T kind 0 where
  cellPoly K :=
    ⟨fun _ ↦ cellAvgVal T (partialDerivBroken i v) K, const_mem_localPolySpace kind 0 _⟩

/-- Pointwise evaluation of `cellAvgPartialDeriv`. -/
@[simp]
theorem cellPoly_cellAvgPartialDeriv_apply (T : PeriodicPolyhedralPartition)
    (kind : PolyElementKind) (k : ℕ) (i : Fin 3) (v : BrokenPoly T kind k) (K : T.Cell)
    (x : E3) :
    ((cellAvgPartialDeriv T kind k i v).cellPoly K : E3 → ℝ) x =
      cellAvgVal T (partialDerivBroken i v) K := by rfl

private def cellAvgPartialDerivLM (T : PeriodicPolyhedralPartition) (kind : PolyElementKind)
    (k : ℕ) (i : Fin 3) : BrokenPoly T kind k →ₗ[ℝ] BrokenPoly T kind 0 where
  toFun v := cellAvgPartialDeriv T kind k i v
  map_add' u v := by
    ext K x
    simp only [cellPoly_cellAvgPartialDeriv_apply, cellPoly_add, Submodule.coe_add, Pi.add_apply,
      cellAvgVal_def]
    have hu := integrableOn_cellOpen_of_continuous K
      (contDiff_of_mem_localPolySpace ((partialDerivBroken i u).cellPoly K).2).continuous
    have hv := integrableOn_cellOpen_of_continuous K
      (contDiff_of_mem_localPolySpace ((partialDerivBroken i v).cellPoly K).2).continuous
    have hi : ∫ y in T.cellOpen K, ((partialDerivBroken i (u + v)).cellPoly K : E3 → ℝ) y =
        (∫ y in T.cellOpen K, ((partialDerivBroken i u).cellPoly K : E3 → ℝ) y) +
          (∫ y in T.cellOpen K, ((partialDerivBroken i v).cellPoly K : E3 → ℝ) y) := by
      rw [← integral_add hu hv]
      exact setIntegral_congr_fun (T.measurableSet_cellOpen K) fun y _ ↦ by simp [map_add]
    rw [hi, mul_add]
  map_smul' c u := by
    ext K x
    simp only [cellPoly_cellAvgPartialDeriv_apply, cellPoly_smul, Submodule.coe_smul_of_tower,
      Pi.smul_apply, smul_eq_mul, cellAvgVal_def, RingHom.id_apply]
    have hi : ∫ y in T.cellOpen K, ((partialDerivBroken i (c • u)).cellPoly K : E3 → ℝ) y =
        c * ∫ y in T.cellOpen K, ((partialDerivBroken i u).cellPoly K : E3 → ℝ) y := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun (T.measurableSet_cellOpen K) fun y _ ↦ by simp [map_smul]
    rw [hi]; ring

/-- $L^2$ projection orthogonality (`asymp.tex:200`): every piecewise constant
`J : BrokenPoly T kind 0` has the same cell inner product against `partialDerivBroken i v₀` and
against `cellAvgPartialDeriv T kind k i v₀`. -/
theorem setIntegral_cellOpen_const_mul_partialDerivBroken_eq
    (T : PeriodicPolyhedralPartition) (kind : PolyElementKind) (k : ℕ)
    (J : BrokenPoly T kind 0) (v₀ : BrokenPoly T kind k) (K : T.Cell) (i : Fin 3) :
    ∫ x in T.cellOpen K, (J.cellPoly K : E3 → ℝ) x *
        ((partialDerivBroken i v₀).cellPoly K : E3 → ℝ) x =
      ∫ x in T.cellOpen K, (J.cellPoly K : E3 → ℝ) x *
        ((cellAvgPartialDeriv T kind k i v₀).cellPoly K : E3 → ℝ) x := by
  obtain ⟨c, hc⟩ := exists_eq_const_of_mem_localPolySpace_zero (J.cellPoly K).2
  rw [hc]
  simp only [cellPoly_cellAvgPartialDeriv_apply, integral_const_mul, setIntegral_const,
    smul_eq_mul, cellAvgVal_def]
  have hvol := (volume_real_cellOpen_pos T K).ne'
  field_simp [hvol]

/-- Cell-averaged asymmetric diffusion scheme `\eqref{eq:diff_fem_avg}` (`asymp.tex:204`). -/
def IsAvgDiffusionCG1Solution (T : PeriodicPolyhedralPartition) (kind : PolyElementKind)
    (σ_t_K σ_a_K : T.Cell → ℝ) (f : T3 → S2 → ℝ)
    (φ₀ : continuousPeriodicSubmodule T kind 1) : Prop :=
  ∀ v₀ : continuousPeriodicSubmodule T kind 1,
    ∑ K : T.Cell,
      ((1 / (3 * σ_t_K K)) *
        (∑ i : Fin 3, ∫ x in T.cellOpen K,
          ((partialDerivBroken i φ₀.1).cellPoly K : E3 → ℝ) x *
            ((cellAvgPartialDeriv T kind 1 i v₀.1).cellPoly K : E3 → ℝ) x) +
        σ_a_K K * ∫ x in T.cellOpen K,
          (φ₀.1.cellPoly K : E3 → ℝ) x * (v₀.1.cellPoly K : E3 → ℝ) x) =
      (4 * Real.pi) * ∑ K : T.Cell, ∫ x in T.cellOpen K,
        angularAvg (f (toUnitAddTorus x)) * (v₀.1.cellPoly K : E3 → ℝ) x

/-- Explicit definitional expansion of `IsAvgDiffusionCG1Solution`. -/
lemma isAvgDiffusionCG1Solution_def (T : PeriodicPolyhedralPartition) (kind : PolyElementKind)
    (σ_t_K σ_a_K : T.Cell → ℝ) (f : T3 → S2 → ℝ)
    (φ₀ : continuousPeriodicSubmodule T kind 1) :
    IsAvgDiffusionCG1Solution T kind σ_t_K σ_a_K f φ₀ =
      (∀ v₀ : continuousPeriodicSubmodule T kind 1,
        ∑ K : T.Cell,
          ((1 / (3 * σ_t_K K)) *
            (∑ i : Fin 3, ∫ x in T.cellOpen K,
              ((partialDerivBroken i φ₀.1).cellPoly K : E3 → ℝ) x *
                ((cellAvgPartialDeriv T kind 1 i v₀.1).cellPoly K : E3 → ℝ) x) +
            σ_a_K K * ∫ x in T.cellOpen K,
              (φ₀.1.cellPoly K : E3 → ℝ) x * (v₀.1.cellPoly K : E3 → ℝ) x) =
          (4 * Real.pi) * ∑ K : T.Cell, ∫ x in T.cellOpen K,
            angularAvg (f (toUnitAddTorus x)) * (v₀.1.cellPoly K : E3 → ℝ) x) := by rfl

/-- Characterization equivalence for `IsAvgDiffusionCG1Solution`. -/
lemma isAvgDiffusionCG1Solution_iff {T : PeriodicPolyhedralPartition} {kind : PolyElementKind}
    {σ_t_K σ_a_K : T.Cell → ℝ} {f : T3 → S2 → ℝ}
    {φ₀ : continuousPeriodicSubmodule T kind 1} :
    IsAvgDiffusionCG1Solution T kind σ_t_K σ_a_K f φ₀ ↔
      ∀ v₀ : continuousPeriodicSubmodule T kind 1,
        ∑ K : T.Cell,
          ((1 / (3 * σ_t_K K)) *
            (∑ i : Fin 3, ∫ x in T.cellOpen K,
              ((partialDerivBroken i φ₀.1).cellPoly K : E3 → ℝ) x *
                ((cellAvgPartialDeriv T kind 1 i v₀.1).cellPoly K : E3 → ℝ) x) +
            σ_a_K K * ∫ x in T.cellOpen K,
              (φ₀.1.cellPoly K : E3 → ℝ) x * (v₀.1.cellPoly K : E3 → ℝ) x) =
          (4 * Real.pi) * ∑ K : T.Cell, ∫ x in T.cellOpen K,
            angularAvg (f (toUnitAddTorus x)) * (v₀.1.cellPoly K : E3 → ℝ) x := by rfl

/-- Symmetric cell-averaged diffusion scheme `\eqref{eq:diff_fem_avgnew}` (`asymp.tex:208`). -/
def IsSymmAvgDiffusionCG1Solution (T : PeriodicPolyhedralPartition) (kind : PolyElementKind)
    (σ_t_K σ_a_K : T.Cell → ℝ) (f : T3 → S2 → ℝ)
    (φ₀ : continuousPeriodicSubmodule T kind 1) : Prop :=
  ∀ v₀ : continuousPeriodicSubmodule T kind 1,
    ∑ K : T.Cell,
      ((1 / (3 * σ_t_K K)) *
        (∑ i : Fin 3, ∫ x in T.cellOpen K,
          ((cellAvgPartialDeriv T kind 1 i φ₀.1).cellPoly K : E3 → ℝ) x *
            ((cellAvgPartialDeriv T kind 1 i v₀.1).cellPoly K : E3 → ℝ) x) +
        σ_a_K K * ∫ x in T.cellOpen K,
          (φ₀.1.cellPoly K : E3 → ℝ) x * (v₀.1.cellPoly K : E3 → ℝ) x) =
      (4 * Real.pi) * ∑ K : T.Cell, ∫ x in T.cellOpen K,
        angularAvg (f (toUnitAddTorus x)) * (v₀.1.cellPoly K : E3 → ℝ) x

/-- Explicit definitional expansion of `IsSymmAvgDiffusionCG1Solution`. -/
lemma isSymmAvgDiffusionCG1Solution_def (T : PeriodicPolyhedralPartition) (kind : PolyElementKind)
    (σ_t_K σ_a_K : T.Cell → ℝ) (f : T3 → S2 → ℝ)
    (φ₀ : continuousPeriodicSubmodule T kind 1) :
    IsSymmAvgDiffusionCG1Solution T kind σ_t_K σ_a_K f φ₀ =
      (∀ v₀ : continuousPeriodicSubmodule T kind 1,
        ∑ K : T.Cell,
          ((1 / (3 * σ_t_K K)) *
            (∑ i : Fin 3, ∫ x in T.cellOpen K,
              ((cellAvgPartialDeriv T kind 1 i φ₀.1).cellPoly K : E3 → ℝ) x *
                ((cellAvgPartialDeriv T kind 1 i v₀.1).cellPoly K : E3 → ℝ) x) +
            σ_a_K K * ∫ x in T.cellOpen K,
              (φ₀.1.cellPoly K : E3 → ℝ) x * (v₀.1.cellPoly K : E3 → ℝ) x) =
          (4 * Real.pi) * ∑ K : T.Cell, ∫ x in T.cellOpen K,
            angularAvg (f (toUnitAddTorus x)) * (v₀.1.cellPoly K : E3 → ℝ) x) := by rfl

/-- Characterization equivalence for `IsSymmAvgDiffusionCG1Solution`. -/
lemma isSymmAvgDiffusionCG1Solution_iff {T : PeriodicPolyhedralPartition}
    {kind : PolyElementKind} {σ_t_K σ_a_K : T.Cell → ℝ} {f : T3 → S2 → ℝ}
    {φ₀ : continuousPeriodicSubmodule T kind 1} :
    IsSymmAvgDiffusionCG1Solution T kind σ_t_K σ_a_K f φ₀ ↔
      ∀ v₀ : continuousPeriodicSubmodule T kind 1,
        ∑ K : T.Cell,
          ((1 / (3 * σ_t_K K)) *
            (∑ i : Fin 3, ∫ x in T.cellOpen K,
              ((cellAvgPartialDeriv T kind 1 i φ₀.1).cellPoly K : E3 → ℝ) x *
                ((cellAvgPartialDeriv T kind 1 i v₀.1).cellPoly K : E3 → ℝ) x) +
            σ_a_K K * ∫ x in T.cellOpen K,
              (φ₀.1.cellPoly K : E3 → ℝ) x * (v₀.1.cellPoly K : E3 → ℝ) x) =
          (4 * Real.pi) * ∑ K : T.Cell, ∫ x in T.cellOpen K,
            angularAvg (f (toUnitAddTorus x)) * (v₀.1.cellPoly K : E3 → ℝ) x := by rfl

/-- Equivalence between `\eqref{eq:diff_fem_avgnew}` and `\eqref{eq:diff_fem_avg}`
(`asymp.tex:204-208`). -/
theorem isSymmAvgDiffusionCG1Solution_iff_isAvgDiffusionCG1Solution
    {T : PeriodicPolyhedralPartition} {kind : PolyElementKind}
    {σ_t_K σ_a_K : T.Cell → ℝ} {f : T3 → S2 → ℝ}
    {φ₀ : continuousPeriodicSubmodule T kind 1} :
    IsSymmAvgDiffusionCG1Solution T kind σ_t_K σ_a_K f φ₀ ↔
      IsAvgDiffusionCG1Solution T kind σ_t_K σ_a_K f φ₀ := by
  have heq (v₀ : continuousPeriodicSubmodule T kind 1) (K : T.Cell) (i : Fin 3) :
      ∫ x in T.cellOpen K, ((partialDerivBroken i φ₀.1).cellPoly K : E3 → ℝ) x *
          ((cellAvgPartialDeriv T kind 1 i v₀.1).cellPoly K : E3 → ℝ) x =
        ∫ x in T.cellOpen K, ((cellAvgPartialDeriv T kind 1 i φ₀.1).cellPoly K : E3 → ℝ) x *
          ((cellAvgPartialDeriv T kind 1 i v₀.1).cellPoly K : E3 → ℝ) x := by
    rw [setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ mul_comm _ _,
      setIntegral_cellOpen_const_mul_partialDerivBroken_eq T kind 1
        (cellAvgPartialDeriv T kind 1 i v₀.1) φ₀.1 K i]
    exact setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ mul_comm _ _
  rw [isSymmAvgDiffusionCG1Solution_iff, isAvgDiffusionCG1Solution_iff]
  refine forall_congr' fun v₀ ↦ Eq.congr (Finset.sum_congr rfl fun K _ ↦ ?_) rfl
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ (heq v₀ K i).symm

/-- Uniqueness of solutions to `IsSymmAvgDiffusionCG1Solution`. -/
theorem isSymmAvgDiffusionCG1Solution_unique {T : PeriodicPolyhedralPartition}
    {kind : PolyElementKind} {σ_t_K σ_a_K : T.Cell → ℝ} {f : T3 → S2 → ℝ}
    (hσt_pos : ∀ K, 0 < σ_t_K K) (hσa_pos : ∀ K, 0 < σ_a_K K)
    {φ₁ φ₂ : continuousPeriodicSubmodule T kind 1}
    (h₁ : IsSymmAvgDiffusionCG1Solution T kind σ_t_K σ_a_K f φ₁)
    (h₂ : IsSymmAvgDiffusionCG1Solution T kind σ_t_K σ_a_K f φ₂) : φ₁ = φ₂ :=
  abstractDiffCG1_unique hσt_pos hσa_pos (cellAvgPartialDerivLM T kind 1) h₁ h₂

/-- Uniqueness of solutions to `IsAvgDiffusionCG1Solution`. -/
theorem isAvgDiffusionCG1Solution_unique {T : PeriodicPolyhedralPartition}
    {kind : PolyElementKind} {σ_t_K σ_a_K : T.Cell → ℝ} {f : T3 → S2 → ℝ}
    (hσt_pos : ∀ K, 0 < σ_t_K K) (hσa_pos : ∀ K, 0 < σ_a_K K)
    {φ₁ φ₂ : continuousPeriodicSubmodule T kind 1}
    (h₁ : IsAvgDiffusionCG1Solution T kind σ_t_K σ_a_K f φ₁)
    (h₂ : IsAvgDiffusionCG1Solution T kind σ_t_K σ_a_K f φ₂) : φ₁ = φ₂ :=
  isSymmAvgDiffusionCG1Solution_unique hσt_pos hσa_pos
    (isSymmAvgDiffusionCG1Solution_iff_isAvgDiffusionCG1Solution.mpr h₁)
    (isSymmAvgDiffusionCG1Solution_iff_isAvgDiffusionCG1Solution.mpr h₂)

/-- Existence and uniqueness of solutions to `IsSymmAvgDiffusionCG1Solution`
(`\eqref{eq:diff_fem_avgnew}`). -/
theorem existsUnique_isSymmAvgDiffusionCG1Solution (T : PeriodicPolyhedralPartition)
    (kind : PolyElementKind) {σ_t_K σ_a_K : T.Cell → ℝ} {f : T3 → S2 → ℝ}
    (hσt_pos : ∀ K, 0 < σ_t_K K) (hσa_pos : ∀ K, 0 < σ_a_K K)
    (hf : MemLp (Function.uncurry f) 2 (volume.prod sphereMeas)) :
    ∃! φ₀ : continuousPeriodicSubmodule T kind 1,
      IsSymmAvgDiffusionCG1Solution T kind σ_t_K σ_a_K f φ₀ :=
  existsUnique_abstractDiffCG1 hσt_pos hσa_pos hf (cellAvgPartialDerivLM T kind 1)

/-- Existence and uniqueness of solutions to `IsAvgDiffusionCG1Solution`
(`\eqref{eq:diff_fem_avg}`). -/
theorem existsUnique_isAvgDiffusionCG1Solution (T : PeriodicPolyhedralPartition)
    (kind : PolyElementKind) {σ_t_K σ_a_K : T.Cell → ℝ} {f : T3 → S2 → ℝ}
    (hσt_pos : ∀ K, 0 < σ_t_K K) (hσa_pos : ∀ K, 0 < σ_a_K K)
    (hf : MemLp (Function.uncurry f) 2 (volume.prod sphereMeas)) :
    ∃! φ₀ : continuousPeriodicSubmodule T kind 1,
      IsAvgDiffusionCG1Solution T kind σ_t_K σ_a_K f φ₀ := by
  obtain ⟨φ₀, hφ₀, huniq⟩ :=
    existsUnique_isSymmAvgDiffusionCG1Solution T kind hσt_pos hσa_pos hf
  exact ⟨φ₀, isSymmAvgDiffusionCG1Solution_iff_isAvgDiffusionCG1Solution.mp hφ₀,
    fun ψ hψ ↦ huniq ψ (isSymmAvgDiffusionCG1Solution_iff_isAvgDiffusionCG1Solution.mpr hψ)⟩

/-- Exact equivalence between `IsDiffLimitSolution T kind 1 0` and
`IsSymmAvgDiffusionCG1Solution` (`\eqref{eq:diff_fem_avgnew}`) under cellwise constant positive
cross-sections (`asymp.tex:197-208`). -/
theorem isDiffLimitSolution_one_zero_iff_isSymmAvgDiffusionCG1Solution
    {T : PeriodicPolyhedralPartition} {kind : PolyElementKind}
    {σ_t σ_a : T3 → ℝ} {σ_t_K σ_a_K : T.Cell → ℝ} {f : T3 → S2 → ℝ}
    (hσt_pos : ∀ K, 0 < σ_t_K K)
    (hσt_eq : ∀ K, ∀ x ∈ T.cellOpen K, σ_t (toUnitAddTorus x) = σ_t_K K)
    (hσa_eq : ∀ K, ∀ x ∈ T.cellOpen K, σ_a (toUnitAddTorus x) = σ_a_K K)
    (φ₀ : continuousPeriodicSubmodule T kind 1) (J₀ : Fin 3 → BrokenPoly T kind 0) :
    IsDiffLimitSolution T kind 1 0 σ_t σ_a f φ₀ J₀ ↔
      IsSymmAvgDiffusionCG1Solution T kind σ_t_K σ_a_K f φ₀ ∧
        ∀ (i : Fin 3) (K : T.Cell),
          (J₀ i).cellPoly K = -(3 * σ_t_K K)⁻¹ • (cellAvgPartialDeriv T kind 1 i φ₀.1).cellPoly K :=
  diffLimit_iff_abstractCG1 hσt_pos hσt_eq hσa_eq (cellAvgPartialDerivLM T kind 1)
    (fun w u K i ↦ setIntegral_cellOpen_const_mul_partialDerivBroken_eq T kind 1 w u K i) φ₀ J₀

/-- Exact equivalence between `IsDiffLimitSolution T kind 1 0` and
`IsAvgDiffusionCG1Solution` (`\eqref{eq:diff_fem_avg}`) under cellwise constant positive
cross-sections. -/
theorem isDiffLimitSolution_one_zero_iff_isAvgDiffusionCG1Solution
    {T : PeriodicPolyhedralPartition} {kind : PolyElementKind}
    {σ_t σ_a : T3 → ℝ} {σ_t_K σ_a_K : T.Cell → ℝ} {f : T3 → S2 → ℝ}
    (hσt_pos : ∀ K, 0 < σ_t_K K)
    (hσt_eq : ∀ K, ∀ x ∈ T.cellOpen K, σ_t (toUnitAddTorus x) = σ_t_K K)
    (hσa_eq : ∀ K, ∀ x ∈ T.cellOpen K, σ_a (toUnitAddTorus x) = σ_a_K K)
    (φ₀ : continuousPeriodicSubmodule T kind 1) (J₀ : Fin 3 → BrokenPoly T kind 0) :
    IsDiffLimitSolution T kind 1 0 σ_t σ_a f φ₀ J₀ ↔
      IsAvgDiffusionCG1Solution T kind σ_t_K σ_a_K f φ₀ ∧
        ∀ (i : Fin 3) (K : T.Cell),
          (J₀ i).cellPoly K =
            -(3 * σ_t_K K)⁻¹ • (cellAvgPartialDeriv T kind 1 i φ₀.1).cellPoly K := by
  rw [isDiffLimitSolution_one_zero_iff_isSymmAvgDiffusionCG1Solution hσt_pos hσt_eq hσa_eq,
    isSymmAvgDiffusionCG1Solution_iff_isAvgDiffusionCG1Solution]

end AvgDiffusionCG1

end Papers.arxiv_2404_10159
