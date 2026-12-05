module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samy Abbes, "Convergence of distributions
   on paths", arXiv:2410.01863, https://arxiv.org/abs/2410.01863, DOI:
   https://doi.org/10.1007/978-3-031-43587-4_1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01863.UmbrellaDigraphs.KernelSpan
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive

/-!
# Umbrella and Augmented Umbrella Digraphs: Spectral Decomposition and Residual Matrix

Formalizes Theorems 3.4 (`thr:2`), Remark 3.5, Theorem 3.6 (`thr:3`), and Corollary 3.7 (`cor:2`)
from `2024-FCT-arxiv.tex`.

## Main declarations

* Spectral projector and remainder: `WeightedDigraph.augmentedProjector`,
  `WeightedDigraph.augmentedRemainder`, `WeightedDigraph.augmentedProjector_mul_self`,
  `WeightedDigraph.rank_augmentedProjector`, `WeightedDigraph.augmentedProjector_pos_iff`,
  `WeightedDigraph.umbrella_augmentedProjector_pos_iff`.
* Theorem 3.4 (`thr:2`) & Remark 3.5:
  `WeightedDigraph.norm_lt_one_of_mem_spectrum_augmentedRemainder`,
  `WeightedDigraph.perronRoot_augmentedRemainder_lt_one`,
  `WeightedDigraph.tendsto_pow_inv_smul_adjMatrix_of_aperiodic`,
  `WeightedDigraph.isResidualTriple_augmentedProjector_of_aperiodic`,
  `WeightedDigraph.augmentedUmbrella_residualMatrix_of_aperiodic`,
  `WeightedDigraph.augmentedUmbrella_spectral_decomp_of_aperiodic`,
  `WeightedDigraph.augmentedUmbrella_biorthogonal_bases`,
  `WeightedDigraph.umbrella_pos_eigenvector_iff`.
* Theorem 3.6 (`thr:3`) & Remark 3.5:
  `WeightedDigraph.powDigraph_basicClassFinset_card`,
  `WeightedDigraph.augmentedUmbrella_power_decomp`,
  `WeightedDigraph.growthMatrix_eq_sum_pow_mul_powDigraph_growthMatrix`,
  `WeightedDigraph.augmentedUmbrella_subexpDegree_eq_zero`,
  `WeightedDigraph.augmentedUmbrella_residualOrder_eq_one`,
  `WeightedDigraph.augmentedUmbrella_residualMatrix_eq_augmentedProjector`,
  `WeightedDigraph.augmentedUmbrella_residualMatrix`,
  `WeightedDigraph.umbrella_residualMatrix_pos_iff`.
* Corollary 3.7 (`cor:2`):
  `WeightedDigraph.stronglyConnected_residualMatrix_eq_vecMulVec`,
  `WeightedDigraph.stronglyConnected_residualMatrix`,
  `WeightedDigraph.stronglyConnected_residualMatrix_of_ne_zero`.
-/

public section

open Filter Matrix Topology
open scoped BigOperators

namespace Papers.arxiv_2410_01863

namespace WeightedDigraph

/-! ### 1. Augmented-umbrella spectral projector and remainder -/

section ProjectorAndAperiodic

variable {V : Type*}

/-- Spectral projector `Π = ∑ D, r_D ℓ_Dᵀ` onto the `ρ(W)`-eigenspace of an augmented umbrella
digraph `W`. -/
noncomputable def augmentedProjector [Fintype V] [DecidableEq V] (W : WeightedDigraph V) :
    Matrix V V ℝ :=
  ∑ D ∈ W.basicClassFinset,
    Matrix.vecMulVec (W.rightBasicEigenvector D) (W.leftBasicEigenvector D)

theorem augmentedProjector_def [Fintype V] [DecidableEq V] (W : WeightedDigraph V) :
    W.augmentedProjector = ∑ D ∈ W.basicClassFinset,
      Matrix.vecMulVec (W.rightBasicEigenvector D) (W.leftBasicEigenvector D) := by rfl

@[simp]
theorem augmentedProjector_apply [Fintype V] [DecidableEq V] (W : WeightedDigraph V) (x y : V) :
    W.augmentedProjector x y =
      ∑ D ∈ W.basicClassFinset, W.rightBasicEigenvector D x * W.leftBasicEigenvector D y := by
  simp [augmentedProjector_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Spectral remainder `R = ρ(W)⁻¹ F - Π` of an augmented umbrella digraph `W`. -/
noncomputable def augmentedRemainder [Fintype V] [DecidableEq V] (W : WeightedDigraph V) :
    Matrix V V ℝ :=
  W.spectralRadius⁻¹ • W.adjMatrix - W.augmentedProjector

theorem augmentedRemainder_def [Fintype V] [DecidableEq V] (W : WeightedDigraph V) :
    W.augmentedRemainder = W.spectralRadius⁻¹ • W.adjMatrix - W.augmentedProjector := by rfl

theorem augmentedProjector_nonneg [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) (x y : V) : 0 ≤ W.augmentedProjector x y := by
  rw [augmentedProjector_apply]
  refine Finset.sum_nonneg fun D hD ↦ mul_nonneg ?_ ?_
  · exact rightBasicEigenvector_nonneg hρ ((W.mem_basicClassFinset_iff D).mp hD) x
  · exact leftBasicEigenvector_nonneg hρ ((W.mem_basicClassFinset_iff D).mp hD) y

theorem augmentedProjector_mul_self [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (haug : W.IsAugmentedUmbrella) :
    W.augmentedProjector * W.augmentedProjector = W.augmentedProjector := by
  classical
  rw [augmentedProjector_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun D₁ hD₁ ↦ ?_
  have hB₁ : W.IsBasicClass D₁ := (W.mem_basicClassFinset_iff D₁).mp hD₁
  rw [Finset.mul_sum]
  rw [Finset.sum_eq_single D₁]
  · rw [Matrix.vecMulVec_mul_vecMulVec,
      leftBasicEigenvector_dotProduct_rightBasicEigenvector haug hB₁ hB₁,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_smul]
  · intro D₂ hD₂ hne
    have hB₂ : W.IsBasicClass D₂ := (W.mem_basicClassFinset_iff D₂).mp hD₂
    rw [Matrix.vecMulVec_mul_vecMulVec,
      leftBasicEigenvector_dotProduct_rightBasicEigenvector haug hB₁ hB₂,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm), zero_smul]
    ext i j; simp
  · intro hmem; exact absurd hD₁ hmem

theorem adjMatrix_mul_augmentedProjector [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (haug : W.IsAugmentedUmbrella) :
    W.adjMatrix * W.augmentedProjector = W.spectralRadius • W.augmentedProjector := by
  rw [augmentedProjector_def, Matrix.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun D hD ↦ ?_
  have hB : W.IsBasicClass D := (W.mem_basicClassFinset_iff D).mp hD
  rw [Matrix.mul_vecMulVec, adjMatrix_mulVec_rightBasicEigenvector haug hB,
    Matrix.smul_vecMulVec]

theorem augmentedProjector_mul_adjMatrix [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (haug : W.IsAugmentedUmbrella) :
    W.augmentedProjector * W.adjMatrix = W.spectralRadius • W.augmentedProjector := by
  rw [augmentedProjector_def, Matrix.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun D hD ↦ ?_
  have hB : W.IsBasicClass D := (W.mem_basicClassFinset_iff D).mp hD
  rw [Matrix.vecMulVec_mul, leftBasicEigenvector_vecMul_adjMatrix haug hB,
    Matrix.vecMulVec_smul]

theorem adjMatrix_eq_smul_augmentedProjector_add_remainder [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) :
    W.adjMatrix = W.spectralRadius • (W.augmentedProjector + W.augmentedRemainder) := by
  rw [augmentedRemainder_def, add_sub_cancel, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]

theorem augmentedProjector_mul_augmentedRemainder [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (haug : W.IsAugmentedUmbrella) :
    W.augmentedProjector * W.augmentedRemainder = 0 := by
  have hρ : 0 < W.spectralRadius := ((W.isAugmentedUmbrella_def).mp haug).1
  rw [augmentedRemainder_def, Matrix.mul_sub, Matrix.mul_smul,
    augmentedProjector_mul_adjMatrix haug, augmentedProjector_mul_self haug, smul_smul,
    inv_mul_cancel₀ hρ.ne', one_smul, sub_self]

theorem augmentedRemainder_mul_augmentedProjector [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (haug : W.IsAugmentedUmbrella) :
    W.augmentedRemainder * W.augmentedProjector = 0 := by
  have hρ : 0 < W.spectralRadius := ((W.isAugmentedUmbrella_def).mp haug).1
  rw [augmentedRemainder_def, Matrix.sub_mul, Matrix.smul_mul,
    adjMatrix_mul_augmentedProjector haug, augmentedProjector_mul_self haug, smul_smul,
    inv_mul_cancel₀ hρ.ne', one_smul, sub_self]

theorem augmentedProjector_mulVec_rightBasicEigenvector [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (haug : W.IsAugmentedUmbrella) {D : Set V} (hD : W.IsBasicClass D) :
    W.augmentedProjector *ᵥ W.rightBasicEigenvector D = W.rightBasicEigenvector D := by
  classical
  have hDfin : D ∈ W.basicClassFinset := (W.mem_basicClassFinset_iff D).mpr hD
  rw [augmentedProjector_def, Matrix.sum_mulVec]
  rw [Finset.sum_eq_single D]
  · rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul,
      leftBasicEigenvector_dotProduct_rightBasicEigenvector haug hD hD,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_smul]
  · intro D' hD' hne
    have hB' : W.IsBasicClass D' := (W.mem_basicClassFinset_iff D').mp hD'
    rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul,
      leftBasicEigenvector_dotProduct_rightBasicEigenvector haug hB' hD,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_smul]
  · intro hmem; exact absurd hDfin hmem

theorem augmentedProjector_mulVec_of_mem_ker [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (haug : W.IsAugmentedUmbrella) {v : V → ℝ}
    (hv : W.adjMatrix *ᵥ v = W.spectralRadius • v) :
    W.augmentedProjector *ᵥ v = v := by
  have hv_ker : v ∈ LinearMap.ker
      (W.adjMatrix.toLin' - W.spectralRadius • (1 : Module.End ℝ (V → ℝ))) := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply, LinearMap.smul_apply,
      one_apply_eq_self, hv, sub_self]
  rw [← span_rightBasicEigenvector_eq_ker haug] at hv_ker
  refine Submodule.span_induction (p := fun u _ ↦ W.augmentedProjector *ᵥ u = u)
    ?_ (Matrix.mulVec_zero _) (fun x y _ _ hx hy ↦ by rw [Matrix.mulVec_add, hx, hy])
    (fun c x _ hx ↦ by rw [Matrix.mulVec_smul, hx]) hv_ker
  rintro _ ⟨D, rfl⟩
  exact augmentedProjector_mulVec_rightBasicEigenvector haug
    ((W.mem_basicClassFinset_iff D.1).mp D.2)

theorem rank_augmentedProjector [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (haug : W.IsAugmentedUmbrella) :
    Matrix.rank W.augmentedProjector = W.basicClassFinset.card ∧
      1 ≤ Matrix.rank W.augmentedProjector := by
  have hρ : 0 < W.spectralRadius := ((W.isAugmentedUmbrella_def).mp haug).1
  have hrange : LinearMap.range W.augmentedProjector.toLin' =
      Submodule.span ℝ (Set.range fun D : W.basicClassFinset ↦ W.rightBasicEigenvector D.1) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      rw [Matrix.toLin'_apply, augmentedProjector_def, Matrix.sum_mulVec]
      refine Submodule.sum_mem _ fun D hD ↦ ?_
      rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨D, hD⟩, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨D, rfl⟩
      have hB : W.IsBasicClass D.1 := (W.mem_basicClassFinset_iff D.1).mp D.2
      exact ⟨W.rightBasicEigenvector D.1, by
        rw [Matrix.toLin'_apply, augmentedProjector_mulVec_rightBasicEigenvector haug hB]⟩
  have hrank : Matrix.rank W.augmentedProjector = W.basicClassFinset.card := by
    rw [Matrix.rank_eq_finrank_range_toLin W.augmentedProjector (Pi.basisFun ℝ V)
      (Pi.basisFun ℝ V), Matrix.toLin_eq_toLin', hrange,
      finrank_span_eq_card (linearIndependent_rightBasicEigenvector haug),
      Fintype.card_coe]
  have hpos : 1 ≤ W.basicClassFinset.card := Finset.card_pos.mpr (basicClassFinset_nonempty hρ)
  exact ⟨hrank, hrank ▸ hpos⟩

theorem augmentedProjector_pos_iff [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (haug : W.IsAugmentedUmbrella) (x y : V) :
    0 < W.augmentedProjector x y ↔
      ∃ B : Set V, W.IsBasicClass B ∧
        (∃ b ∈ B, W.HasAccess x b) ∧ (∃ b' ∈ B, W.HasAccess b' y) := by
  have hρ : 0 < W.spectralRadius := ((W.isAugmentedUmbrella_def).mp haug).1
  rw [augmentedProjector_apply, Finset.sum_pos_iff_of_nonneg fun D hD ↦ mul_nonneg
    (rightBasicEigenvector_nonneg hρ ((W.mem_basicClassFinset_iff D).mp hD) x)
    (leftBasicEigenvector_nonneg hρ ((W.mem_basicClassFinset_iff D).mp hD) y)]
  constructor
  · rintro ⟨D, hD, hpos⟩
    have hB : W.IsBasicClass D := (W.mem_basicClassFinset_iff D).mp hD
    have hr : 0 < W.rightBasicEigenvector D x := lt_of_le_of_ne
      (rightBasicEigenvector_nonneg hρ hB x) fun h0 ↦ by
        rw [← h0, zero_mul] at hpos; exact lt_irrefl 0 hpos
    have hl : 0 < W.leftBasicEigenvector D y := lt_of_le_of_ne
      (leftBasicEigenvector_nonneg hρ hB y) fun h0 ↦ by
        rw [← h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
    exact ⟨D, hB, (rightBasicEigenvector_pos_iff haug hB x).mp hr,
      (leftBasicEigenvector_pos_iff haug hB y).mp hl⟩
  · rintro ⟨B, hB, hxb, hby⟩
    refine ⟨B, (W.mem_basicClassFinset_iff B).mpr hB, mul_pos ?_ ?_⟩
    · exact (rightBasicEigenvector_pos_iff haug hB x).mpr hxb
    · exact (leftBasicEigenvector_pos_iff haug hB y).mpr hby

theorem umbrella_augmentedProjector_pos_iff [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (hW : W.IsUmbrella) (x y : V) :
    0 < W.augmentedProjector x y ↔ W.HasAccess x y ∧ ∃ B : Set V, W.IsBasicClass B ∧ y ∈ B := by
  rw [augmentedProjector_pos_iff hW.isAugmentedUmbrella x y]
  constructor
  · rintro ⟨B, hB, ⟨b, hbB, hxb⟩, ⟨b', hb'B, hb'y⟩⟩
    have hBfin : W.IsFinalClass B := (((W.isUmbrella_def).mp hW).2 B).mp hB
    have hBacc := ((W.isBasicClass_def B).mp hB).1
    have hyB : y ∈ B := (W.isFinalSet_def B).mp (isFinalClass_iff_isFinalSet.mp hBfin).2
      b' hb'B y hb'y
    have hbb' : W.HasAccess b b' :=
      ((W.communicates_def b b').mp ((W.mem_accessClass_iff b b').mp
        (hBacc.eq_accessClass hbB ▸ hb'B))).1
    exact ⟨(hxb.trans hbb').trans hb'y, B, hB, hyB⟩
  · rintro ⟨hxy, B, hB, hyB⟩
    exact ⟨B, hB, ⟨y, hyB, hxy⟩, ⟨y, hyB, W.hasAccess_refl y⟩⟩

theorem norm_lt_one_of_mem_spectrum_augmentedRemainder [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (haug : W.IsAugmentedUmbrella)
    (haper : ∀ D : Set V, W.IsBasicClass D → W.IsAperiodicClass D)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (W.augmentedRemainder.map Complex.ofReal)) :
    ‖μ‖ < 1 := by
  by_cases hμ0 : μ = 0
  · simp [hμ0]
  have hρ : 0 < W.spectralRadius := ((W.isAugmentedUmbrella_def).mp haug).1
  set Pℂ := W.augmentedProjector.map Complex.ofReal
  set Rℂ := W.augmentedRemainder.map Complex.ofReal
  set Fℂ := W.adjMatrix.map Complex.ofReal
  obtain ⟨z, hz, hRz⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have hPR : Pℂ * Rℂ = 0 := by
    ext i j
    have hij := congrFun₂ (augmentedProjector_mul_augmentedRemainder haug) i j
    simpa [Pℂ, Rℂ, Matrix.mul_apply] using congrArg Complex.ofReal hij
  have hPz : Pℂ *ᵥ z = 0 := by
    have hmul : Pℂ *ᵥ (Rℂ *ᵥ z) = 0 := by rw [Matrix.mulVec_mulVec, hPR, Matrix.zero_mulVec]
    rw [hRz, Matrix.mulVec_smul, smul_eq_zero] at hmul
    exact hmul.resolve_left hμ0
  have hFz : Fℂ *ᵥ z = ((W.spectralRadius : ℂ) * μ) • z := by
    have hF_eq : Fℂ = (W.spectralRadius : ℂ) • (Pℂ + Rℂ) := by
      ext i j
      have hij := congrFun₂ (adjMatrix_eq_smul_augmentedProjector_add_remainder hρ) i j
      simpa [Fℂ, Pℂ, Rℂ] using congrArg Complex.ofReal hij
    rw [hF_eq, Matrix.smul_mulVec, Matrix.add_mulVec, hPz, zero_add, hRz, smul_smul]
  have hspecF : (W.spectralRadius : ℂ) * μ ∈ spectrum ℂ Fℂ :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨z, hz, hFz⟩
  have hle_ρ : ‖(W.spectralRadius : ℂ) * μ‖ ≤ W.spectralRadius := by
    have hle : (‖(W.spectralRadius : ℂ) * μ‖₊ : ENNReal) ≤ _root_.spectralRadius ℂ Fℂ := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun w (_ : w ∈ spectrum ℂ Fℂ) ↦ (‖w‖₊ : ENNReal)) _ hspecF
    rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot, ← spectralRadius_def] at hle
    have hnn : (‖(W.spectralRadius : ℂ) * μ‖₊ : ENNReal) =
        ENNReal.ofReal ‖(W.spectralRadius : ℂ) * μ‖ := by
      rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]; rfl
    exact (ENNReal.ofReal_le_ofReal_iff W.spectralRadius_nonneg).mp (hnn ▸ hle)
  have hnorm_le : ‖μ‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le] at hle_ρ
    exact (mul_le_iff_le_one_right hρ).mp hle_ρ
  refine lt_of_le_of_ne hnorm_le fun hnorm1 ↦ ?_
  have hnorm_eq : ‖(W.spectralRadius : ℂ) * μ‖ = W.spectralRadius := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le, hnorm1, mul_one]
  have hμ_eq_one : μ = 1 := by
    have hρμ := spectrum_eq_rho_of_norm_eq_of_aperiodic haper hspecF hnorm_eq
    have hrC : (W.spectralRadius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
    exact mul_left_cancel₀ hrC (by simpa using hρμ)
  rw [hμ_eq_one, mul_one] at hFz
  have hP_re : W.augmentedProjector *ᵥ (fun x ↦ (z x).re) = 0 := by
    ext x; simpa [Pℂ, Matrix.mulVec, dotProduct, Complex.re_sum] using congrArg Complex.re
      (congrFun hPz x)
  have hP_im : W.augmentedProjector *ᵥ (fun x ↦ (z x).im) = 0 := by
    ext x; simpa [Pℂ, Matrix.mulVec, dotProduct, Complex.im_sum] using congrArg Complex.im
      (congrFun hPz x)
  have hF_re : W.adjMatrix *ᵥ (fun x ↦ (z x).re) = W.spectralRadius • (fun x ↦ (z x).re) := by
    ext x; simpa [Fℂ, Matrix.mulVec, dotProduct, Complex.re_sum] using congrArg Complex.re
      (congrFun hFz x)
  have hF_im : W.adjMatrix *ᵥ (fun x ↦ (z x).im) = W.spectralRadius • (fun x ↦ (z x).im) := by
    ext x; simpa [Fℂ, Matrix.mulVec, dotProduct, Complex.im_sum] using congrArg Complex.im
      (congrFun hFz x)
  have hre0 : (fun x ↦ (z x).re) = 0 :=
    (augmentedProjector_mulVec_of_mem_ker haug hF_re).symm.trans hP_re
  have him0 : (fun x ↦ (z x).im) = 0 :=
    (augmentedProjector_mulVec_of_mem_ker haug hF_im).symm.trans hP_im
  exact hz (funext fun x ↦ Complex.ext (congrFun hre0 x) (congrFun him0 x))

theorem perronRoot_augmentedRemainder_lt_one [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (haug : W.IsAugmentedUmbrella)
    (haper : ∀ D : Set V, W.IsBasicClass D → W.IsAperiodicClass D) :
    Matrix.perronRoot W.augmentedRemainder < 1 := by
  let _ : NormedRing (Matrix V V ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix V V ℂ) := Matrix.linftyOpNormedAlgebra
  set Rℂ := W.augmentedRemainder.map Complex.ofReal
  have hsrad : _root_.spectralRadius ℂ Rℂ < ENNReal.ofReal 1 := by
    have hfin : (spectrum ℂ Rℂ).Finite := Matrix.finite_spectrum Rℂ
    by_cases hempty : (spectrum ℂ Rℂ).Nonempty
    · obtain ⟨μ₀, hμ₀, hmax⟩ := Finset.exists_max_image hfin.toFinset
        (fun μ ↦ (‖μ‖₊ : ENNReal)) (hfin.toFinset_nonempty.mpr hempty)
      have hsr_le : _root_.spectralRadius ℂ Rℂ ≤ (‖μ₀‖₊ : ENNReal) := by
        rw [spectralRadius_eq_of_unital]
        exact iSup₂_le fun μ hμ ↦ hmax μ (hfin.mem_toFinset.mpr hμ)
      have hμ₀_lt : ‖μ₀‖ < 1 :=
        norm_lt_one_of_mem_spectrum_augmentedRemainder haug haper (hfin.mem_toFinset.mp hμ₀)
      have hcoe : (‖μ₀‖₊ : ENNReal) = ENNReal.ofReal ‖μ₀‖ := by
        rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg μ₀)]; rfl
      exact lt_of_le_of_lt hsr_le (hcoe ▸ (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hμ₀_lt)
    · rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [spectralRadius_eq_of_unital, hempty]; simp
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot W.augmentedRemainder] at hsrad
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hsrad

private theorem inv_smul_adjMatrix_pow_eq [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (haug : W.IsAugmentedUmbrella) {k : ℕ} (hk : 1 ≤ k) :
    (W.spectralRadius⁻¹ • W.adjMatrix) ^ k =
      W.augmentedProjector + W.augmentedRemainder ^ k := by
  have hdecomp : W.spectralRadius⁻¹ • W.adjMatrix =
      W.augmentedProjector + W.augmentedRemainder := by
    rw [augmentedRemainder_def, add_sub_cancel]
  have hPP := augmentedProjector_mul_self haug
  have hPR := augmentedProjector_mul_augmentedRemainder haug
  have hRP := augmentedRemainder_mul_augmentedProjector haug
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
  rw [add_comm 1 m]
  induction m with
  | zero => rw [zero_add, pow_one, pow_one, hdecomp]
  | succ m ih =>
    have hpowRP : W.augmentedRemainder ^ (m + 1) * W.augmentedProjector = 0 := by
      rw [pow_succ, Matrix.mul_assoc, hRP, Matrix.mul_zero]
    rw [Nat.add_right_comm, pow_succ, ih, hdecomp, add_mul, mul_add, mul_add, hPP, hPR, hpowRP,
      add_zero, zero_add, ← pow_succ]

theorem tendsto_pow_inv_smul_adjMatrix_of_aperiodic [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (haug : W.IsAugmentedUmbrella)
    (haper : ∀ D : Set V, W.IsBasicClass D → W.IsAperiodicClass D) :
    Tendsto (fun n : ℕ ↦ (W.spectralRadius⁻¹ • W.adjMatrix) ^ n)
      atTop (𝓝 W.augmentedProjector) := by
  obtain ⟨C, hC, r, ⟨hr0, hr1⟩, hbound⟩ :=
    Matrix.exists_norm_pow_le_of_perronRoot_lt (perronRoot_augmentedRemainder_lt_one haug haper)
  refine tendsto_pi_nhds.mpr fun x ↦ tendsto_pi_nhds.mpr fun y ↦ ?_
  have hlim0 : Tendsto (fun n : ℕ ↦ C * r ^ n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim0)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [inv_smul_adjMatrix_pow_eq haug hn, Matrix.add_apply, add_sub_cancel_left, Real.norm_eq_abs]
  exact hbound n x y

theorem isResidualTriple_augmentedProjector_of_aperiodic [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (haug : W.IsAugmentedUmbrella)
    (haper : ∀ D : Set V, W.IsBasicClass D → W.IsAperiodicClass D) :
    W.IsResidualTriple W.spectralRadius⁻¹ 1 W.augmentedProjector := by
  classical
  have hρ : 0 < W.spectralRadius := ((W.isAugmentedUmbrella_def).mp haug).1
  have hP_nn : ∀ x y : V, 0 ≤ W.augmentedProjector x y := augmentedProjector_nonneg hρ
  have hP_ne : W.augmentedProjector ≠ 0 := by
    obtain ⟨D, hD⟩ := basicClassFinset_nonempty hρ
    have hB := (W.mem_basicClassFinset_iff D).mp hD
    obtain ⟨x, hxD⟩ := ((W.isBasicClass_def D).mp hB).1.nonempty
    intro h0
    have hpos : 0 < W.augmentedProjector x x := (augmentedProjector_pos_iff haug x x).mpr
      ⟨D, hB, ⟨x, hxD, W.hasAccess_refl x⟩, ⟨x, hxD, W.hasAccess_refl x⟩⟩
    rw [h0] at hpos; exact lt_irrefl 0 hpos
  obtain ⟨C, hC, r, ⟨hr0, hr1⟩, hbound⟩ :=
    Matrix.exists_norm_pow_le_of_perronRoot_lt (perronRoot_augmentedRemainder_lt_one haug haper)
  refine (W.isResidualTriple_def _ _ _).mpr ⟨inv_pos.mpr hρ, Nat.one_pos, hP_nn, hP_ne, ?_⟩
  refine tendsto_pi_nhds.mpr fun x ↦ tendsto_pi_nhds.mpr fun y ↦ ?_
  simp only [inv_inv, pow_one, Matrix.smul_apply, smul_eq_mul]
  have hdiff_tendsto : Tendsto (fun s : ℝ ↦
      (1 - W.spectralRadius * s) * W.growthMatrix s x y - W.augmentedProjector x y)
      (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹)) (𝓝 0) := by
    have hrem_bound : ∀ s ∈ Set.Ioo (0 : ℝ) W.spectralRadius⁻¹,
        |(1 - W.spectralRadius * s) * W.growthMatrix s x y - W.augmentedProjector x y| ≤
          (1 - W.spectralRadius * s) * ((1 : Matrix V V ℝ) x y + W.augmentedProjector x y +
            (C * r) / (1 - r)) := by
      intro s hs
      have hs0 : 0 ≤ s := hs.1.le
      have hs_lt : s * W.spectralRadius < 1 := by
        have h := mul_lt_mul_of_pos_right hs.2 hρ; rwa [inv_mul_cancel₀ hρ.ne'] at h
      have hsρ_pos : 0 < s * W.spectralRadius := mul_pos hs.1 hρ
      have h1sρ : 0 < 1 - W.spectralRadius * s := by linarith
      have hsum := W.summable_growthMatrix hs0 hs_lt
      let φ : Matrix V V ℝ →+ ℝ := AddMonoidHom.mk' (fun M : Matrix V V ℝ ↦ M x y) (fun _ _ ↦ rfl)
      have heval : Continuous (fun M : Matrix V V ℝ ↦ M x y) :=
        (continuous_apply y).comp (continuous_apply x)
      have hsum_xy : Summable fun k : ℕ ↦ (s ^ k • (W.adjMatrix ^ k)) x y :=
        (hsum.hasSum.map φ heval).summable
      have hHxy : W.growthMatrix s x y =
          (1 : Matrix V V ℝ) x y + ∑' k : ℕ, (s ^ (k + 1) • (W.adjMatrix ^ (k + 1))) x y := by
        have hsum_xy' : Summable fun k : ℕ ↦ (W.adjMatrix ^ k) x y * s ^ k :=
          hsum_xy.congr fun k ↦ by simp [Matrix.smul_apply, smul_eq_mul, mul_comm]
        rw [W.growthMatrix_apply_eq_tsum s hsum x y, hsum_xy'.tsum_eq_zero_add]
        simp only [pow_zero, mul_one]
        congr 1
        exact tsum_congr fun k ↦ by simp [Matrix.smul_apply, smul_eq_mul, mul_comm]
      have hterm : ∀ k : ℕ, (s ^ (k + 1) • (W.adjMatrix ^ (k + 1))) x y =
          (s * W.spectralRadius) ^ (k + 1) * W.augmentedProjector x y +
            (s * W.spectralRadius) ^ (k + 1) * (W.augmentedRemainder ^ (k + 1)) x y := by
        intro k
        have hF_pow : W.adjMatrix ^ (k + 1) =
            W.spectralRadius ^ (k + 1) • (W.spectralRadius⁻¹ • W.adjMatrix) ^ (k + 1) := by
          rw [← smul_pow, smul_inv_smul₀ hρ.ne']
        rw [hF_pow, inv_smul_adjMatrix_pow_eq haug (Nat.succ_pos k), smul_smul, ← mul_pow]
        simp [Matrix.smul_apply, Matrix.add_apply, mul_add]
      have hsum_geom : Summable fun k : ℕ ↦
          (s * W.spectralRadius) ^ (k + 1) * W.augmentedProjector x y := by
        have hg : Summable fun k : ℕ ↦ (s * W.spectralRadius) ^ k :=
          summable_geometric_of_lt_one hsρ_pos.le hs_lt
        refine ((hg.mul_left (s * W.spectralRadius)).mul_right
          (W.augmentedProjector x y)).congr fun k ↦ ?_
        rw [pow_succ']
      have htsum_geom : (∑' k : ℕ, (s * W.spectralRadius) ^ (k + 1) * W.augmentedProjector x y) =
          ((s * W.spectralRadius) / (1 - W.spectralRadius * s)) * W.augmentedProjector x y := by
        have h1 : (∑' k : ℕ, (s * W.spectralRadius) ^ (k + 1)) =
            (s * W.spectralRadius) / (1 - W.spectralRadius * s) := by
          calc (∑' k : ℕ, (s * W.spectralRadius) ^ (k + 1))
              = (s * W.spectralRadius) * ∑' k : ℕ, (s * W.spectralRadius) ^ k := by
                  rw [← tsum_mul_left]; refine tsum_congr fun k ↦ by rw [pow_succ']
            _ = (s * W.spectralRadius) * (1 - s * W.spectralRadius)⁻¹ := by
                  rw [tsum_geometric_of_lt_one hsρ_pos.le hs_lt]
            _ = (s * W.spectralRadius) / (1 - W.spectralRadius * s) := by
                  rw [div_eq_mul_inv, mul_comm s W.spectralRadius]
        rw [tsum_mul_right, h1]
      have hsum_rem : Summable fun k : ℕ ↦
          (s * W.spectralRadius) ^ (k + 1) * (W.augmentedRemainder ^ (k + 1)) x y := by
        refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0.le hr1).mul_left (C * r))
          fun k ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hsρ_pos.le _)]
        calc (s * W.spectralRadius) ^ (k + 1) * |(W.augmentedRemainder ^ (k + 1)) x y|
            ≤ 1 * (C * r ^ (k + 1)) := mul_le_mul (pow_le_one₀ hsρ_pos.le hs_lt.le)
                (hbound (k + 1) x y) (abs_nonneg _) zero_le_one
          _ = C * r * r ^ k := by rw [one_mul, pow_succ']; ring
      have hrem_abs : |∑' k : ℕ,
          (s * W.spectralRadius) ^ (k + 1) * (W.augmentedRemainder ^ (k + 1)) x y| ≤
          (C * r) / (1 - r) := by
        have hnorm_sum := norm_tsum_le_tsum_norm hsum_rem.norm
        have hle_sum : (∑' k : ℕ, ‖(s * W.spectralRadius) ^ (k + 1) *
            (W.augmentedRemainder ^ (k + 1)) x y‖) ≤ ∑' k : ℕ, (C * r) * r ^ k := by
          refine Summable.tsum_le_tsum (fun k ↦ ?_) hsum_rem.norm
            ((summable_geometric_of_lt_one hr0.le hr1).mul_left (C * r))
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hsρ_pos.le _)]
          calc (s * W.spectralRadius) ^ (k + 1) * |(W.augmentedRemainder ^ (k + 1)) x y|
              ≤ 1 * (C * r ^ (k + 1)) := mul_le_mul (pow_le_one₀ hsρ_pos.le hs_lt.le)
                  (hbound (k + 1) x y) (abs_nonneg _) zero_le_one
            _ = C * r * r ^ k := by rw [one_mul, pow_succ']; ring
        rw [Real.norm_eq_abs] at hnorm_sum
        refine hnorm_sum.trans (hle_sum.trans_eq ?_)
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1, div_eq_mul_inv]
      simp_rw [hterm] at hHxy
      rw [hHxy, hsum_geom.tsum_add hsum_rem, htsum_geom]
      have hsplit : (1 - W.spectralRadius * s) * ((1 : Matrix V V ℝ) x y +
          ((s * W.spectralRadius) / (1 - W.spectralRadius * s) * W.augmentedProjector x y +
            ∑' k : ℕ, (s * W.spectralRadius) ^ (k + 1) *
              (W.augmentedRemainder ^ (k + 1)) x y)) - W.augmentedProjector x y =
          (1 - W.spectralRadius * s) * ((1 : Matrix V V ℝ) x y - W.augmentedProjector x y +
            ∑' k : ℕ, (s * W.spectralRadius) ^ (k + 1) *
              (W.augmentedRemainder ^ (k + 1)) x y) := by
        have hne : 1 - W.spectralRadius * s ≠ 0 := h1sρ.ne'
        field_simp [hne]; ring
      rw [hsplit, abs_mul, abs_of_nonneg h1sρ.le]
      refine mul_le_mul_of_nonneg_left ?_ h1sρ.le
      have htri1 := abs_add_le ((1 : Matrix V V ℝ) x y - W.augmentedProjector x y)
        (∑' k : ℕ, (s * W.spectralRadius) ^ (k + 1) * (W.augmentedRemainder ^ (k + 1)) x y)
      have htri2 := abs_sub ((1 : Matrix V V ℝ) x y) (W.augmentedProjector x y)
      have h1xy : |(1 : Matrix V V ℝ) x y| = (1 : Matrix V V ℝ) x y := abs_of_nonneg (by
        rw [Matrix.one_apply]; split_ifs <;> norm_num)
      have hPxy : |W.augmentedProjector x y| = W.augmentedProjector x y := abs_of_nonneg (hP_nn x y)
      linarith
    have hzero : Tendsto (fun s : ℝ ↦ (1 - W.spectralRadius * s) *
        ((1 : Matrix V V ℝ) x y + W.augmentedProjector x y + (C * r) / (1 - r)))
        (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹)) (𝓝 0) := by
      have hc : Continuous fun s : ℝ ↦ (1 - W.spectralRadius * s) *
          ((1 : Matrix V V ℝ) x y + W.augmentedProjector x y + (C * r) / (1 - r)) :=
        (continuous_const.sub (continuous_const.mul continuous_id)).mul continuous_const
      simpa [mul_inv_cancel₀ hρ.ne'] using
        (hc.continuousAt (x := W.spectralRadius⁻¹)).tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero)
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa [Real.norm_eq_abs] using hrem_bound s hs
  simpa using hdiff_tendsto.add_const (W.augmentedProjector x y)

theorem augmentedUmbrella_residualMatrix_of_aperiodic [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (haug : W.IsAugmentedUmbrella)
    (haper : ∀ D : Set V, W.IsBasicClass D → W.IsAperiodicClass D) :
    W.subexpDegree = 0 ∧ W.residualOrder = 1 ∧ W.residualMatrix = W.augmentedProjector ∧
      (∀ x y : V, 0 < W.residualMatrix x y ↔
        ∃ B : Set V, W.IsBasicClass B ∧
          (∃ b ∈ B, W.HasAccess x b) ∧ (∃ b' ∈ B, W.HasAccess b' y)) := by
  have hρ : 0 < W.spectralRadius := ((W.isAugmentedUmbrella_def).mp haug).1
  obtain ⟨_, hp, hpu⟩ := existsUnique_isResidualTriple hρ
  have h1 := hpu (W.spectralRadius⁻¹, W.residualOrder, W.residualMatrix)
    (isResidualTriple_residualMatrix hρ)
  have h2 := hpu (W.spectralRadius⁻¹, 1, W.augmentedProjector)
    (isResidualTriple_augmentedProjector_of_aperiodic haug haper)
  have h12 := h1.trans h2.symm
  have hord : W.residualOrder = 1 := congrArg (fun q ↦ q.2.1) h12
  have hmat : W.residualMatrix = W.augmentedProjector := congrArg (fun q ↦ q.2.2) h12
  refine ⟨?_, hord, hmat, fun x y ↦ ?_⟩
  · rw [subexpDegree_def, hord]
  · rw [hmat]; exact augmentedProjector_pos_iff haug x y

/-- **Theorem 3.4 (`thr:2`, item 1)**: spectral decomposition `F = ρ (Π + R)` with `Π = Θ` a
projector of rank equal to the number of basic classes, `Π R = R Π = 0`, `ρ(R) < 1`, and
`(ρ⁻¹ F) ^ n → Π`. -/
theorem augmentedUmbrella_spectral_decomp_of_aperiodic [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (haug : W.IsAugmentedUmbrella)
    (haper : ∀ D : Set V, W.IsBasicClass D → W.IsAperiodicClass D) :
    let P := W.residualMatrix
    let R := W.spectralRadius⁻¹ • W.adjMatrix - P
    P * P = P ∧ Matrix.rank P = W.basicClassFinset.card ∧ 1 ≤ Matrix.rank P ∧
      W.adjMatrix = W.spectralRadius • (P + R) ∧ P * R = 0 ∧ R * P = 0 ∧
      Matrix.perronRoot R < 1 ∧
      Tendsto (fun n : ℕ ↦ (W.spectralRadius⁻¹ • W.adjMatrix) ^ n) atTop (𝓝 P) := by
  have hρ : 0 < W.spectralRadius := ((W.isAugmentedUmbrella_def).mp haug).1
  obtain ⟨_, _, hmat, _⟩ := augmentedUmbrella_residualMatrix_of_aperiodic haug haper
  have hrk := rank_augmentedProjector haug
  intro P R
  have hP : P = W.augmentedProjector := hmat
  have hR : R = W.augmentedRemainder := by rw [augmentedRemainder_def, ← hP]
  rw [hP, hR]
  exact ⟨augmentedProjector_mul_self haug, hrk.1, hrk.2,
    adjMatrix_eq_smul_augmentedProjector_add_remainder hρ,
    augmentedProjector_mul_augmentedRemainder haug,
    augmentedRemainder_mul_augmentedProjector haug,
    perronRoot_augmentedRemainder_lt_one haug haper,
    tendsto_pow_inv_smul_adjMatrix_of_aperiodic haug haper⟩

/-- **Theorem 3.4 (`thr:2`, items 2–3) & Theorem 3.6 (`thr:3`, items 2–3)**: biorthogonal
nonnegative eigenvector bases `(ℓ_D)` and `(r_D)` of the left and right `ρ(W)`-eigenspaces for
any augmented umbrella digraph (with or without aperiodicity), plus the umbrella positivity
criterion. -/
theorem augmentedUmbrella_biorthogonal_bases [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (haug : W.IsAugmentedUmbrella) :
    ∃ (r ℓ : W.basicClassFinset → V → ℝ),
      (∀ D x, 0 ≤ r D x) ∧ (∀ D x, 0 ≤ ℓ D x) ∧
      (∀ D₁ D₂, ℓ D₁ ⬝ᵥ r D₂ = if D₁ = D₂ then 1 else 0) ∧
      W.augmentedProjector = ∑ D : W.basicClassFinset, Matrix.vecMulVec (r D) (ℓ D) ∧
      (∀ D, W.adjMatrix *ᵥ r D = W.spectralRadius • r D) ∧
      (∀ D, ℓ D ᵥ* W.adjMatrix = W.spectralRadius • ℓ D) ∧
      LinearIndependent ℝ r ∧
      Submodule.span ℝ (Set.range r) =
        LinearMap.ker (W.adjMatrix.toLin' - W.spectralRadius • (1 : Module.End ℝ (V → ℝ))) ∧
      LinearIndependent ℝ ℓ ∧
      Submodule.span ℝ (Set.range ℓ) =
        LinearMap.ker (W.adjMatrixᵀ.toLin' - W.spectralRadius • (1 : Module.End ℝ (V → ℝ))) ∧
      (W.IsUmbrella → ∀ α : W.basicClassFinset → ℝ,
        (∀ x : V, 0 < (∑ D : W.basicClassFinset, α D • r D) x) ↔
          ∀ D : W.basicClassFinset, 0 < α D) := by
  have hρ : 0 < W.spectralRadius := ((W.isAugmentedUmbrella_def).mp haug).1
  refine ⟨fun D ↦ W.rightBasicEigenvector D.1, fun D ↦ W.leftBasicEigenvector D.1, ?_, ?_, ?_,
    ?_, ?_, ?_, linearIndependent_rightBasicEigenvector haug,
    span_rightBasicEigenvector_eq_ker haug, linearIndependent_leftBasicEigenvector haug,
    span_leftBasicEigenvector_eq_ker haug,
    fun hW α ↦ forall_pos_sum_smul_rightBasicEigenvector_iff hW α⟩
  · exact fun D x ↦ rightBasicEigenvector_nonneg hρ ((W.mem_basicClassFinset_iff D.1).mp D.2) x
  · exact fun D x ↦ leftBasicEigenvector_nonneg hρ ((W.mem_basicClassFinset_iff D.1).mp D.2) x
  · intro D₁ D₂
    have hD₁ := (W.mem_basicClassFinset_iff D₁.1).mp D₁.2
    have hD₂ := (W.mem_basicClassFinset_iff D₂.1).mp D₂.2
    rw [leftBasicEigenvector_dotProduct_rightBasicEigenvector haug hD₁ hD₂]
    by_cases h : D₁ = D₂
    · subst h; simp
    · have h' : D₁.1 ≠ D₂.1 := fun heq ↦ h (Subtype.ext heq)
      simp [h, h']
  · rw [augmentedProjector_def, ← Finset.sum_coe_sort W.basicClassFinset]
  · intro D
    dsimp only
    exact adjMatrix_mulVec_rightBasicEigenvector haug ((W.mem_basicClassFinset_iff D.1).mp D.2)
  · intro D
    dsimp only
    exact leftBasicEigenvector_vecMul_adjMatrix haug ((W.mem_basicClassFinset_iff D.1).mp D.2)

/-- **Theorem 3.4 (`thr:2`, item 3) & Theorem 3.6 (`thr:3`, item 3)**: in an umbrella digraph, a
linear combination `∑ α_D r_D` is entrywise strictly positive iff every `α_D > 0`. -/
theorem umbrella_pos_eigenvector_iff [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (hW : W.IsUmbrella) (α : W.basicClassFinset → ℝ) :
    (∀ x : V, 0 < (∑ D : W.basicClassFinset, α D • W.rightBasicEigenvector D.1) x) ↔
      ∀ D : W.basicClassFinset, 0 < α D :=
  forall_pos_sum_smul_rightBasicEigenvector_iff hW α

end ProjectorAndAperiodic

/-! ### 2. Theorem 3.6 (`thr:3`): General augmented umbrellas and umbrellas -/

section GeneralUmbrella

variable {V : Type*}

private theorem powDigraph_basicClassFinset_card_aux [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) {d : ℕ} (hd : 0 < d)
    (hd_dvd : ∀ D : Set V, W.IsBasicClass D →
      ∀ [Fintype D] [DecidableEq D], (W.subdigraph D).adjMatrix.matrixPeriod ∣ d) :
    (W.powDigraph d).basicClassFinset.card = ∑ D ∈ W.basicClassFinset, W.classPeriod D := by
  let x₀ : ∀ (D : Set V), W.IsBasicClass D → D := fun D hD ↦
    ((W.isBasicClass_def D).mp hD).1.nonempty.to_subtype.some
  let f : (Σ D : W.basicClassFinset, Fin (W.classPeriod D.1)) →
      (W.powDigraph d).basicClassFinset := fun p ↦
    ⟨W.basicClassPeriodicClass p.1.1 (x₀ p.1.1 ((W.mem_basicClassFinset_iff p.1.1).mp p.1.2))
      p.2.val, by
      rw [mem_basicClassFinset_iff]
      exact (powDigraph_isBasicClass_iff hρ hd hd_dvd _).mpr
        ⟨p.1.1, (W.mem_basicClassFinset_iff p.1.1).mp p.1.2,
          x₀ p.1.1 ((W.mem_basicClassFinset_iff p.1.1).mp p.1.2), p.2, rfl⟩⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · rintro ⟨D₁, j₁⟩ ⟨D₂, j₂⟩ heq
      have hB₁ : W.IsBasicClass D₁.1 := (W.mem_basicClassFinset_iff D₁.1).mp D₁.2
      have hB₂ : W.IsBasicClass D₂.1 := (W.mem_basicClassFinset_iff D₂.1).mp D₂.2
      have hset : W.basicClassPeriodicClass D₁.1 (x₀ D₁.1 hB₁) j₁.val =
          W.basicClassPeriodicClass D₂.1 (x₀ D₂.1 hB₂) j₂.val := congrArg Subtype.val heq
      have hC1 : (W.powDigraph d).IsBasicClass
          (W.basicClassPeriodicClass D₁.1 (x₀ D₁.1 hB₁) j₁.val) :=
        ((W.powDigraph d).mem_basicClassFinset_iff _).mp (f ⟨D₁, j₁⟩).2
      obtain ⟨y, hy1⟩ := ((W.powDigraph d).isBasicClass_def _).mp hC1 |>.1.nonempty
      have hy2 : y ∈ W.basicClassPeriodicClass D₂.1 (x₀ D₂.1 hB₂) j₂.val := hset ▸ hy1
      obtain ⟨hyD1, hy_per1⟩ :=
        (mem_basicClassPeriodicClass_iff (x₀ D₁.1 hB₁) j₁.val y).mp hy1
      obtain ⟨hyD2, hy_per2⟩ :=
        (mem_basicClassPeriodicClass_iff (x₀ D₂.1 hB₂) j₂.val y).mp hy2
      have hD_eq : D₁ = D₂ := Subtype.ext <|
        ((W.isBasicClass_def D₁.1).mp hB₁).1.eq_of_mem_of_mem
          ((W.isBasicClass_def D₂.1).mp hB₂).1 hyD1 hyD2
      subst hD_eq
      let _ : Fintype D₁.1 := Fintype.ofFinite D₁.1
      have hy_per1' :
          ⟨y, hyD1⟩ ∈ periodicClass (W.subdigraph D₁.1).adjMatrix (x₀ D₁.1 hB₁) j₁.val := by
        convert hy_per1
      have hy_per2' :
          ⟨y, hyD2⟩ ∈ periodicClass (W.subdigraph D₁.1).adjMatrix (x₀ D₁.1 hB₁) j₂.val := by
        convert hy_per2
      have h1 : Matrix.firstPassageTime (W.subdigraph D₁.1).adjMatrix (x₀ D₁.1 hB₁) ⟨y, hyD1⟩ %
          (W.subdigraph D₁.1).adjMatrix.matrixPeriod =
          j₁.val % (W.subdigraph D₁.1).adjMatrix.matrixPeriod := by
        simpa [mem_periodicClass_iff] using hy_per1'
      have h2 : Matrix.firstPassageTime (W.subdigraph D₁.1).adjMatrix (x₀ D₁.1 hB₁) ⟨y, hyD2⟩ %
          (W.subdigraph D₁.1).adjMatrix.matrixPeriod =
          j₂.val % (W.subdigraph D₁.1).adjMatrix.matrixPeriod := by
        simpa [mem_periodicClass_iff] using hy_per2'
      have hper := W.classPeriod_eq_matrixPeriod D₁.1
      have hj_mod : j₁.val % W.classPeriod D₁.1 = j₂.val % W.classPeriod D₁.1 := by
        rw [congrArg (j₁.val % ·) hper, congrArg (j₂.val % ·) hper]
        exact h1.symm.trans h2
      rw [Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at hj_mod
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hj_mod))
    · rintro ⟨C, hC⟩
      have hC_basic : (W.powDigraph d).IsBasicClass C :=
        ((W.powDigraph d).mem_basicClassFinset_iff C).mp hC
      obtain ⟨D, hD, x₁, j₁, hCeq⟩ := (powDigraph_isBasicClass_iff hρ hd hd_dvd C).mp hC_basic
      have hDfin : D ∈ W.basicClassFinset := (W.mem_basicClassFinset_iff D).mpr hD
      obtain ⟨y, hyC⟩ := ((W.powDigraph d).isBasicClass_def C).mp hC_basic |>.1.nonempty
      have hy_per : y ∈ W.basicClassPeriodicClass D x₁ j₁.val := hCeq ▸ hyC
      obtain ⟨hyD, _⟩ := (mem_basicClassPeriodicClass_iff x₁ j₁.val y).mp hy_per
      let _ : Fintype D := Fintype.ofFinite D
      have hDacc := ((W.isBasicClass_def D).mp hD).1
      have hDρ : (W.subdigraph D).spectralRadius = W.spectralRadius :=
        ((W.isBasicClass_iff_of_fintype D).mp hD).2
      have hirr := isIrreducible_subdigraph_of_pos_spectralRadius hDacc (hDρ.symm ▸ hρ)
      let _ : Nonempty D := ⟨x₀ D hD⟩
      have hper_pos : 0 < W.classPeriod D := by
        rw [W.classPeriod_eq_matrixPeriod D]
        exact Matrix.one_le_matrixPeriod_of_isIrreducible hirr
      let k := Matrix.firstPassageTime (W.subdigraph D).adjMatrix (x₀ D hD) ⟨y, hyD⟩ %
        W.classPeriod D
      have hk_lt : k < W.classPeriod D := Nat.mod_lt _ hper_pos
      refine ⟨⟨⟨D, hDfin⟩, ⟨k, hk_lt⟩⟩, Subtype.ext ?_⟩
      have hC' : (W.powDigraph d).IsBasicClass (W.basicClassPeriodicClass D (x₀ D hD) k) :=
        (powDigraph_isBasicClass_iff hρ hd hd_dvd _).mpr ⟨D, hD, x₀ D hD, ⟨k, hk_lt⟩, rfl⟩
      have hy' : y ∈ W.basicClassPeriodicClass D (x₀ D hD) k := by
        refine (mem_basicClassPeriodicClass_iff (x₀ D hD) k y).mpr ⟨hyD, ?_⟩
        have hper_mem : ⟨y, hyD⟩ ∈ periodicClass (W.subdigraph D).adjMatrix (x₀ D hD) k := by
          rw [mem_periodicClass_iff, ← W.classPeriod_eq_matrixPeriod D]
          simp [k]
        convert hper_mem
      exact (((W.powDigraph d).isBasicClass_def _).mp hC').1.eq_of_mem_of_mem
        (((W.powDigraph d).isBasicClass_def C).mp hC_basic).1 hy' hyC
  have hcard := Fintype.card_of_bijective hf_bij
  rw [Fintype.card_sigma, Fintype.card_coe] at hcard
  simp only [Fintype.card_fin] at hcard
  rw [Finset.sum_coe_sort W.basicClassFinset W.classPeriod] at hcard
  exact hcard.symm

theorem powDigraph_basicClassFinset_card [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) {d : ℕ} (hd : 0 < d)
    (hd_dvd : ∀ D : Set V, W.IsBasicClass D →
      ∀ [Fintype D] [DecidableEq D], (W.subdigraph D).adjMatrix.matrixPeriod ∣ d) :
    (W.powDigraph d).basicClassFinset.card = ∑ D ∈ W.basicClassFinset, W.classPeriod D :=
  powDigraph_basicClassFinset_card_aux hρ hd hd_dvd

/-- **Theorem 3.6 (`thr:3`, item 1)**: for a positive common multiple `d` of the basic-class
periods of an augmented umbrella (resp. umbrella) digraph `W`, `W^(d)` is an augmented umbrella
(resp. umbrella) of spectral radius `ρ(W)^d` with all basic classes aperiodic, count
`∑ D, classPeriod D`, and spectral decomposition `F^d = ρ^d (Π_d + R_d)`. -/
theorem augmentedUmbrella_power_decomp [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (haug : W.IsAugmentedUmbrella) {d : ℕ} (hd : 0 < d)
    (hd_dvd : ∀ D : Set V, W.IsBasicClass D →
      ∀ [Fintype D] [DecidableEq D], (W.subdigraph D).adjMatrix.matrixPeriod ∣ d) :
    let Wd := W.powDigraph d
    let Pd := Wd.residualMatrix
    let Rd := Wd.spectralRadius⁻¹ • Wd.adjMatrix - Pd
    Wd.IsAugmentedUmbrella ∧
      (W.IsUmbrella → Wd.IsUmbrella) ∧
      Wd.spectralRadius = W.spectralRadius ^ d ∧
      (∀ C : Set V, Wd.IsBasicClass C → Wd.IsAperiodicClass C) ∧
      Wd.basicClassFinset.card = ∑ D ∈ W.basicClassFinset, W.classPeriod D ∧
      Pd * Pd = Pd ∧ Matrix.rank Pd = Wd.basicClassFinset.card ∧
      W.adjMatrix ^ d = W.spectralRadius ^ d • (Pd + Rd) ∧
      Pd * Rd = 0 ∧ Rd * Pd = 0 ∧ Matrix.perronRoot Rd < 1 := by
  have hρ : 0 < W.spectralRadius := ((W.isAugmentedUmbrella_def).mp haug).1
  have hWd_aug := powDigraph_isAugmentedUmbrella haug hd hd_dvd
  have hWd_sr := powDigraph_spectralRadius W hd
  have hWd_aper : ∀ C : Set V, (W.powDigraph d).IsBasicClass C →
      (W.powDigraph d).IsAperiodicClass C :=
    fun _ hC ↦ powDigraph_isAperiodicClass_of_isBasicClass hρ hd hd_dvd hC
  obtain ⟨hPP, hrank, _, hF, hPR, hRP, hR_lt, _⟩ :=
    augmentedUmbrella_spectral_decomp_of_aperiodic hWd_aug hWd_aper
  refine ⟨hWd_aug, fun hW ↦ powDigraph_isUmbrella hW hd hd_dvd, hWd_sr, hWd_aper,
    powDigraph_basicClassFinset_card hρ hd hd_dvd, hPP, hrank, ?_, hPR, hRP, hR_lt⟩
  simpa [powDigraph_adjMatrix, hWd_sr] using hF

theorem growthMatrix_eq_sum_pow_mul_powDigraph_growthMatrix [Fintype V] [DecidableEq V]
    (W : WeightedDigraph V) {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s * W.spectralRadius < 1) :
    W.growthMatrix s =
      (∑ i ∈ Finset.range d, s ^ i • W.adjMatrix ^ i) * (W.powDigraph d).growthMatrix (s ^ d) := by
  have hsd0 : 0 ≤ s ^ d := pow_nonneg hs0 d
  have hsd_lt : s ^ d * (W.powDigraph d).spectralRadius < 1 := by
    rw [powDigraph_spectralRadius W hd, ← mul_pow]
    exact pow_lt_one₀ (mul_nonneg hs0 W.spectralRadius_nonneg) hs hd.ne'
  have htel : (1 - s • W.adjMatrix) * (∑ i ∈ Finset.range d, s ^ i • W.adjMatrix ^ i) =
      1 - s ^ d • (W.powDigraph d).adjMatrix := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    have hshift : (s • W.adjMatrix) * (∑ i ∈ Finset.range d, s ^ i • W.adjMatrix ^ i) =
        ∑ i ∈ Finset.range d, s ^ (i + 1) • W.adjMatrix ^ (i + 1) := by
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ', ← pow_succ']
    rw [hshift, ← Finset.sum_sub_distrib, Finset.sum_range_sub'
      (fun i ↦ s ^ i • W.adjMatrix ^ i) d, pow_zero, pow_zero, one_smul, powDigraph_adjMatrix]
  have hL := W.growthMatrix_mul_one_sub_smul hs0 hs
  have hR := (W.powDigraph d).one_sub_smul_mul_growthMatrix hsd0 hsd_lt
  calc W.growthMatrix s
      = W.growthMatrix s * ((1 - s ^ d • (W.powDigraph d).adjMatrix) *
          (W.powDigraph d).growthMatrix (s ^ d)) := by rw [hR, Matrix.mul_one]
    _ = W.growthMatrix s * (((1 - s • W.adjMatrix) *
          (∑ i ∈ Finset.range d, s ^ i • W.adjMatrix ^ i)) *
          (W.powDigraph d).growthMatrix (s ^ d)) := by rw [← htel]
    _ = (W.growthMatrix s * (1 - s • W.adjMatrix)) *
          ((∑ i ∈ Finset.range d, s ^ i • W.adjMatrix ^ i) *
          (W.powDigraph d).growthMatrix (s ^ d)) := by
          simp only [Matrix.mul_assoc]
    _ = (∑ i ∈ Finset.range d, s ^ i • W.adjMatrix ^ i) *
          (W.powDigraph d).growthMatrix (s ^ d) := by rw [hL, Matrix.one_mul]

private theorem exists_common_basicClass_period [Fintype V]
    {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) :
    ∃ d : ℕ, 0 < d ∧ ∀ D : Set V, W.IsBasicClass D →
      ∀ [Fintype D] [DecidableEq D], (W.subdigraph D).adjMatrix.matrixPeriod ∣ d := by
  classical
  let d : ℕ := ∏ D ∈ W.basicClassFinset, W.classPeriod D
  refine ⟨d, Finset.prod_pos fun D hD ↦ ?_, fun D hD _ _ ↦ ?_⟩
  · have hB := (W.mem_basicClassFinset_iff D).mp hD
    have hacc := ((W.isBasicClass_def D).mp hB).1
    have hDρ := ((W.isBasicClass_iff_of_fintype D).mp hB).2
    let _ : Nonempty D := hacc.nonempty.to_subtype
    rw [W.classPeriod_eq_matrixPeriod D]
    exact Matrix.one_le_matrixPeriod_of_isIrreducible
      (isIrreducible_subdigraph_of_pos_spectralRadius hacc (hDρ.symm ▸ hρ))
  · have hDfin : D ∈ W.basicClassFinset := (W.mem_basicClassFinset_iff D).mpr hD
    convert Finset.dvd_prod_of_mem W.classPeriod hDfin
    exact (W.classPeriod_eq_matrixPeriod D).symm

private theorem augmentedUmbrella_residual_eq_formula [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (haug : W.IsAugmentedUmbrella) {d : ℕ} (hd : 0 < d)
    (hd_dvd : ∀ D : Set V, W.IsBasicClass D →
      ∀ [Fintype D] [DecidableEq D], (W.subdigraph D).adjMatrix.matrixPeriod ∣ d) :
    W.subexpDegree = 0 ∧ W.residualOrder = 1 ∧
      W.residualMatrix = (d : ℝ)⁻¹ •
        (∑ i ∈ Finset.range d, W.spectralRadius ^ (-(i : ℤ)) • W.adjMatrix ^ i) *
          (W.powDigraph d).residualMatrix := by
  have hρ : 0 < W.spectralRadius := ((W.isAugmentedUmbrella_def).mp haug).1
  have hWd_sr := powDigraph_spectralRadius W hd
  have hWd_aug := powDigraph_isAugmentedUmbrella haug hd hd_dvd
  have hWd_aper : ∀ C : Set V, (W.powDigraph d).IsBasicClass C →
      (W.powDigraph d).IsAperiodicClass C :=
    fun _ hC ↦ powDigraph_isAperiodicClass_of_isBasicClass hρ hd hd_dvd hC
  obtain ⟨_, hWd_ord, _, _⟩ := augmentedUmbrella_residualMatrix_of_aperiodic hWd_aug hWd_aper
  set Pd := (W.powDigraph d).residualMatrix
  set Θ := (d : ℝ)⁻¹ •
    (∑ i ∈ Finset.range d, W.spectralRadius ^ (-(i : ℤ)) • W.adjMatrix ^ i) * Pd
  have hWd_lim :
      Tendsto (fun t : ℝ ↦ (1 - W.spectralRadius ^ d * t) • (W.powDigraph d).growthMatrix t)
        (nhdsWithin (W.spectralRadius ^ d)⁻¹ (Set.Ioo 0 (W.spectralRadius ^ d)⁻¹)) (𝓝 Pd) := by
    simpa [hWd_sr, hWd_ord, pow_one] using
      (W.powDigraph d).tendsto_residualMatrix (hWd_sr ▸ pow_pos hρ d)
  have hpow_lim : Tendsto (fun s : ℝ ↦ s ^ d)
      (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹))
      (nhdsWithin (W.spectralRadius ^ d)⁻¹ (Set.Ioo 0 (W.spectralRadius ^ d)⁻¹)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa [inv_pow] using
        ((continuous_pow d).continuousAt (x := W.spectralRadius⁻¹)).tendsto.mono_left
          nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ⟨pow_pos hs.1 d, by rw [← inv_pow]; exact pow_lt_pow_left₀ hs.2 hs.1.le hd.ne'⟩
  have hPd_comp := hWd_lim.comp hpow_lim
  have hgeom_lim : Tendsto (fun s : ℝ ↦ (∑ j ∈ Finset.range d, (W.spectralRadius * s) ^ j)⁻¹)
      (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹)) (𝓝 (d : ℝ)⁻¹) := by
    have hcont : Continuous fun s : ℝ ↦ ∑ j ∈ Finset.range d, (W.spectralRadius * s) ^ j :=
      continuous_finsetSum _ fun j _ ↦ (continuous_const.mul continuous_id).pow j
    have hat : Tendsto (fun s : ℝ ↦ ∑ j ∈ Finset.range d, (W.spectralRadius * s) ^ j)
        (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹)) (𝓝 (d : ℝ)) := by
      simpa [mul_inv_cancel₀ hρ.ne'] using
        (hcont.continuousAt (x := W.spectralRadius⁻¹)).tendsto.mono_left nhdsWithin_le_nhds
    exact hat.inv₀ (Nat.cast_ne_zero.mpr hd.ne')
  have hsumF_lim : Tendsto (fun s : ℝ ↦ ∑ i ∈ Finset.range d, s ^ i • W.adjMatrix ^ i)
      (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹))
      (𝓝 (∑ i ∈ Finset.range d, W.spectralRadius ^ (-(i : ℤ)) • W.adjMatrix ^ i)) := by
    have hcont : Continuous fun s : ℝ ↦ ∑ i ∈ Finset.range d, s ^ i • W.adjMatrix ^ i :=
      continuous_finsetSum _ fun i _ ↦ (continuous_pow i).smul continuous_const
    simpa [_root_.zpow_neg, zpow_natCast, inv_pow] using
      (hcont.continuousAt (x := W.spectralRadius⁻¹)).tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun s : ℝ ↦ (1 - (W.spectralRadius⁻¹)⁻¹ * s) ^ 1 • W.growthMatrix s)
      (nhdsWithin W.spectralRadius⁻¹ (Set.Ioo 0 W.spectralRadius⁻¹)) (𝓝 Θ) := by
    have hprod := hgeom_lim.smul (hsumF_lim.mul hPd_comp)
    have hΘ_eq : (d : ℝ)⁻¹ •
        ((∑ i ∈ Finset.range d, W.spectralRadius ^ (-(i : ℤ)) • W.adjMatrix ^ i) * Pd) = Θ := by
      simp [Θ]
    rw [hΘ_eq] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs_lt : s * W.spectralRadius < 1 := by
      have h := mul_lt_mul_of_pos_right hs.2 hρ; rwa [inv_mul_cancel₀ hρ.ne'] at h
    have hg_pos : 0 < ∑ j ∈ Finset.range d, (W.spectralRadius * s) ^ j :=
      Finset.sum_pos' (fun j _ ↦ pow_nonneg (mul_nonneg hρ.le hs.1.le) j)
        ⟨0, Finset.mem_range.mpr hd, by simp⟩
    have hg_id : 1 - W.spectralRadius ^ d * s ^ d =
        (1 - W.spectralRadius * s) * ∑ j ∈ Finset.range d, (W.spectralRadius * s) ^ j := by
      rw [← mul_pow, ← geom_sum_mul_neg (W.spectralRadius * s) d]; ring
    simp only [Function.comp_def, inv_inv, pow_one]
    rw [growthMatrix_eq_sum_pow_mul_powDigraph_growthMatrix W hd hs.1.le hs_lt,
      Matrix.mul_smul, smul_smul, hg_id, mul_left_comm, inv_mul_cancel₀ hg_pos.ne', mul_one]
  have hΘ_nn : ∀ x y : V, 0 ≤ Θ x y := fun x y ↦ by
    have hPd_nn : ∀ a b : V, 0 ≤ Pd a b :=
      (W.powDigraph d).residualMatrix_nonneg (hWd_sr ▸ pow_pos hρ d)
    have hS_nn : ∀ a b : V, 0 ≤
        (∑ i ∈ Finset.range d, W.spectralRadius ^ (-(i : ℤ)) • W.adjMatrix ^ i) a b := fun a b ↦ by
      rw [Matrix.sum_apply]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (_root_.zpow_nonneg hρ.le _)
        (pow_apply_nonneg W.adjMatrix_nonneg i a b)
    simp only [Θ, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun z _ ↦
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) (hS_nn x z)) (hPd_nn z y)
  have hΘ_ne : Θ ≠ 0 := by
    have hPd_ne := (W.powDigraph d).residualMatrix_ne_zero (hWd_sr ▸ pow_pos hρ d)
    have hPd_nn : ∀ a b : V, 0 ≤ Pd a b :=
      (W.powDigraph d).residualMatrix_nonneg (hWd_sr ▸ pow_pos hρ d)
    obtain ⟨x, y, hxy⟩ : ∃ x y : V, 0 < Pd x y := by
      by_contra hall; push Not at hall
      exact hPd_ne (Matrix.ext fun x y ↦ le_antisymm (hall x y) (hPd_nn x y))
    intro h0
    have hle : (d : ℝ)⁻¹ * Pd x y ≤ Θ x y := by
      have hterm0 : (1 : Matrix V V ℝ) x x * Pd x y ≤
          ((∑ i ∈ Finset.range d, W.spectralRadius ^ (-(i : ℤ)) • W.adjMatrix ^ i) * Pd) x y := by
        rw [Matrix.mul_apply]
        refine le_trans ?_ (Finset.single_le_sum (fun z _ ↦ mul_nonneg (by
          rw [Matrix.sum_apply]
          exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (_root_.zpow_nonneg hρ.le _)
            (pow_apply_nonneg W.adjMatrix_nonneg i x z)) (hPd_nn z y)) (Finset.mem_univ x))
        refine mul_le_mul_of_nonneg_right ?_ (hPd_nn x y)
        rw [Matrix.sum_apply]
        simpa using Finset.single_le_sum (f := fun i : ℕ ↦
          (W.spectralRadius ^ (-(i : ℤ)) • W.adjMatrix ^ i) x x)
          (fun i _ ↦ mul_nonneg (_root_.zpow_nonneg hρ.le _)
            (pow_apply_nonneg W.adjMatrix_nonneg i x x))
          (Finset.mem_range.mpr hd)
      simp only [Matrix.one_apply_eq, one_mul] at hterm0
      have hΘ_xy : Θ x y = (d : ℝ)⁻¹ *
          ((∑ i ∈ Finset.range d, W.spectralRadius ^ (-(i : ℤ)) • W.adjMatrix ^ i) * Pd) x y := by
        simp [Θ]
      rw [hΘ_xy]
      exact mul_le_mul_of_nonneg_left hterm0 (inv_nonneg.mpr (Nat.cast_nonneg d))
    rw [h0, Matrix.zero_apply] at hle
    linarith [mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hd)) hxy]
  have htrip : W.IsResidualTriple W.spectralRadius⁻¹ 1 Θ :=
    (W.isResidualTriple_def _ _ _).mpr ⟨inv_pos.mpr hρ, Nat.one_pos, hΘ_nn, hΘ_ne, hlim⟩
  obtain ⟨_, _, hpu⟩ := existsUnique_isResidualTriple hρ
  have h12 := (hpu (W.spectralRadius⁻¹, W.residualOrder, W.residualMatrix)
    (isResidualTriple_residualMatrix hρ)).trans (hpu (W.spectralRadius⁻¹, 1, Θ) htrip).symm
  have hord : W.residualOrder = 1 := congrArg (fun q ↦ q.2.1) h12
  exact ⟨by rw [subexpDegree_def, hord], hord, congrArg (fun q ↦ q.2.2) h12⟩

theorem augmentedUmbrella_residualOrder_eq_one [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (haug : W.IsAugmentedUmbrella) : W.residualOrder = 1 := by
  have hρ : 0 < W.spectralRadius := ((W.isAugmentedUmbrella_def).mp haug).1
  obtain ⟨d, hd, hd_dvd⟩ := exists_common_basicClass_period hρ
  exact (augmentedUmbrella_residual_eq_formula haug hd hd_dvd).2.1

theorem augmentedUmbrella_subexpDegree_eq_zero [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (haug : W.IsAugmentedUmbrella) : W.subexpDegree = 0 := by
  rw [subexpDegree_def, augmentedUmbrella_residualOrder_eq_one haug]

theorem augmentedUmbrella_residualMatrix_eq_augmentedProjector [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (haug : W.IsAugmentedUmbrella) :
    W.residualMatrix = W.augmentedProjector := by
  classical
  have hρ : 0 < W.spectralRadius := ((W.isAugmentedUmbrella_def).mp haug).1
  have hord := augmentedUmbrella_residualOrder_eq_one haug
  have hidx : W.genEigenspaceIndexRho = 1 :=
    (residualOrder_eq_genEigenspaceIndexRho hρ).symm.trans hord
  have hresℂ : W.residualMatrix.map Complex.ofReal = W.spectralProjRho := by
    rw [residualMatrix_map_ofReal hρ, hord, Nat.sub_self, pow_zero, Matrix.one_mul]
  suffices hmap : W.spectralProjRho = W.augmentedProjector.map Complex.ofReal by
    ext x y
    have hxy := congrFun₂ (hresℂ.trans hmap) x y
    simpa using Complex.ofReal_injective hxy
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun z ↦ ?_
  have hz_sup : z ∈ W.genEigenspaceRho ⊔ W.genEigenspaceCompl := by
    rw [W.isCompl_genEigenspaceRho.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp hz_sup
  have hP_z₁ : W.spectralProjRho *ᵥ z₁ = z₁ := by
    rw [spectralProjRho_def, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    exact Submodule.projection_apply_of_mem_left _ hz₁
  have hP_z₂ : W.spectralProjRho *ᵥ z₂ = 0 := by
    rw [spectralProjRho_def, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    exact Submodule.projection_apply_of_mem_right _ hz₂
  have hProj_z₁ : W.augmentedProjector.map Complex.ofReal *ᵥ z₁ = z₁ := by
    rw [genEigenspaceRho_def, Module.End.maxGenEigenspace_eq, ← genEigenspaceIndexRho_def, hidx,
      Module.End.mem_genEigenspace_nat, pow_one, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero, complexLin_apply] at hz₁
    have hF_re : W.adjMatrix *ᵥ (fun x ↦ (z₁ x).re) = W.spectralRadius • (fun x ↦ (z₁ x).re) := by
      ext x; simpa [Matrix.mulVec, dotProduct, Complex.re_sum] using congrArg Complex.re
        (congrFun hz₁ x)
    have hF_im : W.adjMatrix *ᵥ (fun x ↦ (z₁ x).im) = W.spectralRadius • (fun x ↦ (z₁ x).im) := by
      ext x; simpa [Matrix.mulVec, dotProduct, Complex.im_sum] using congrArg Complex.im
        (congrFun hz₁ x)
    have hre := augmentedProjector_mulVec_of_mem_ker haug hF_re
    have him := augmentedProjector_mulVec_of_mem_ker haug hF_im
    ext x
    apply Complex.ext
    · simpa [Matrix.mulVec, dotProduct, Complex.re_sum] using congrFun hre x
    · simpa [Matrix.mulVec, dotProduct, Complex.im_sum] using congrFun him x
  have hProj_z₂ : W.augmentedProjector.map Complex.ofReal *ᵥ z₂ = 0 := by
    have hle : W.genEigenspaceCompl ≤
        LinearMap.ker (Matrix.toLin' (W.augmentedProjector.map Complex.ofReal)) := by
      rw [genEigenspaceCompl_def]
      refine iSup₂_le fun μ hμ w hw ↦ ?_
      rw [Module.End.mem_maxGenEigenspace] at hw
      obtain ⟨k, hk⟩ := hw
      have hdot0 : ∀ D ∈ W.basicClassFinset,
          (fun x ↦ (W.leftBasicEigenvector D x : ℂ)) ⬝ᵥ w = 0 := by
        intro D hD
        have hB := (W.mem_basicClassFinset_iff D).mp hD
        let ℓℂ : V → ℂ := fun x ↦ (W.leftBasicEigenvector D x : ℂ)
        have hℓ_eig : ℓℂ ᵥ* (W.adjMatrix.map Complex.ofReal - (μ : ℂ) • 1) =
            ((W.spectralRadius : ℂ) - μ) • ℓℂ := by
          ext y
          have hy : ∑ x : V, ℓℂ x * (W.adjMatrix x y : ℂ) = (W.spectralRadius : ℂ) * ℓℂ y := by
            have h0 := congrArg Complex.ofReal
              (congrFun (leftBasicEigenvector_vecMul_adjMatrix haug hB) y)
            simpa [ℓℂ, Matrix.vecMul, dotProduct, Complex.ofReal_sum,
              Complex.ofReal_mul] using h0
          simp only [Matrix.vecMul, dotProduct, Matrix.sub_apply, Matrix.map_apply,
            Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
            Pi.smul_apply]
          rw [hy]; ring
        have hℓ_pow : ∀ j : ℕ, ℓℂ ᵥ* ((W.adjMatrix.map Complex.ofReal - (μ : ℂ) • 1) ^ j) =
            ((W.spectralRadius : ℂ) - μ) ^ j • ℓℂ := fun j ↦ by
          induction j with
          | zero => simp [pow_zero]
          | succ j ih =>
            rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul, hℓ_eig, smul_smul,
              ← pow_succ]
        have hw_pow : ((W.adjMatrix.map Complex.ofReal - (μ : ℂ) • 1) ^ k) *ᵥ w = 0 := by
          have hlin : Matrix.toLin' ((W.adjMatrix.map Complex.ofReal - (μ : ℂ) • 1) ^ k) =
              (W.complexLin - μ • (1 : Module.End ℂ (V → ℂ))) ^ k := by
            let e := Matrix.toLinAlgEquiv' (R := ℂ) (n := V)
            change e ((W.adjMatrix.map Complex.ofReal - (μ : ℂ) • 1) ^ k) = _
            rw [map_pow, map_sub, map_smul, map_one]
            change (Matrix.toLin' (W.adjMatrix.map Complex.ofReal) -
              μ • (1 : Module.End ℂ (V → ℂ))) ^ k = _
            rw [← complexLin_def]
          rw [← Matrix.toLin'_apply, hlin]; exact hk
        have h0 : (((W.spectralRadius : ℂ) - μ) ^ k) * (ℓℂ ⬝ᵥ w) = 0 := by
          calc (((W.spectralRadius : ℂ) - μ) ^ k) * (ℓℂ ⬝ᵥ w)
              = (((W.spectralRadius : ℂ) - μ) ^ k • ℓℂ) ⬝ᵥ w := by
                  rw [smul_dotProduct, smul_eq_mul]
            _ = (ℓℂ ᵥ* ((W.adjMatrix.map Complex.ofReal - (μ : ℂ) • 1) ^ k)) ⬝ᵥ w := by
                  rw [hℓ_pow k]
            _ = ℓℂ ⬝ᵥ (((W.adjMatrix.map Complex.ofReal - (μ : ℂ) • 1) ^ k) *ᵥ w) := by
                  rw [Matrix.dotProduct_mulVec]
            _ = 0 := by rw [hw_pow, dotProduct_zero]
        exact (mul_eq_zero.mp h0).resolve_left
          (pow_ne_zero k (sub_ne_zero.mpr (Ne.symm hμ)))
      rw [LinearMap.mem_ker, Matrix.toLin'_apply]
      ext x
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, augmentedProjector_apply,
        Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Pi.zero_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun D hD ↦ ?_
      have hdot := hdot0 D hD
      calc (∑ y : V, (W.rightBasicEigenvector D x : ℂ) * (W.leftBasicEigenvector D y : ℂ) * w y)
          = (W.rightBasicEigenvector D x : ℂ) *
              ∑ y : V, (W.leftBasicEigenvector D y : ℂ) * w y := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ by ring
        _ = 0 := by
            change _ * ((fun y ↦ (W.leftBasicEigenvector D y : ℂ)) ⬝ᵥ w) = 0
            rw [hdot, mul_zero]
    exact (LinearMap.mem_ker.mp (hle hz₂)).symm.symm
  simp only [Matrix.toLin'_apply, Matrix.mulVec_add, hP_z₁, hP_z₂, hProj_z₁, hProj_z₂, add_zero]

/-- **Theorem 3.6 (`thr:3`, item 4)**: for any augmented umbrella digraph `W` and positive common
multiple `d` of its basic-class periods, `W` has subexponential degree `0`, residual order `1`,
residual matrix equal to `(1/d) (∑_{i < d} ρ^{-i} F^i) Π_d = Π`, and `Θ_{x,y} > 0` iff there is a
basic class `B` with `x ⇒ B ⇒ y`. -/
theorem augmentedUmbrella_residualMatrix [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (haug : W.IsAugmentedUmbrella) {d : ℕ} (hd : 0 < d)
    (hd_dvd : ∀ D : Set V, W.IsBasicClass D →
      ∀ [Fintype D] [DecidableEq D], (W.subdigraph D).adjMatrix.matrixPeriod ∣ d) :
    W.subexpDegree = 0 ∧ W.residualOrder = 1 ∧
      W.residualMatrix = (d : ℝ)⁻¹ •
        (∑ i ∈ Finset.range d, W.spectralRadius ^ (-(i : ℤ)) • W.adjMatrix ^ i) *
          (W.powDigraph d).residualMatrix ∧
      W.residualMatrix = W.augmentedProjector ∧
      (∀ x y : V, 0 < W.residualMatrix x y ↔
        ∃ B : Set V, W.IsBasicClass B ∧
          (∃ b ∈ B, W.HasAccess x b) ∧ (∃ b' ∈ B, W.HasAccess b' y)) := by
  obtain ⟨hdeg, hord, hform⟩ := augmentedUmbrella_residual_eq_formula haug hd hd_dvd
  have hproj := augmentedUmbrella_residualMatrix_eq_augmentedProjector haug
  exact ⟨hdeg, hord, hform, hproj, fun x y ↦ by
    rw [hproj]; exact augmentedProjector_pos_iff haug x y⟩

/-- **Remark 3.5**: in any umbrella digraph `W` (without assuming aperiodicity), `Θ_{x,y} > 0` iff
`x ⇒ y` and `y` belongs to some basic access class. -/
theorem umbrella_residualMatrix_pos_iff [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (hW : W.IsUmbrella) (x y : V) :
    0 < W.residualMatrix x y ↔ W.HasAccess x y ∧ ∃ B : Set V, W.IsBasicClass B ∧ y ∈ B := by
  rw [augmentedUmbrella_residualMatrix_eq_augmentedProjector hW.isAugmentedUmbrella]
  exact umbrella_augmentedProjector_pos_iff hW x y

end GeneralUmbrella

/-! ### 3. Corollary 3.7 (`cor:2`): Strongly connected digraphs -/

section StronglyConnected

variable {V : Type*}

/-- **Corollary 3.7 (`cor:2`, algebraic uniqueness)**: for a strongly connected digraph of
positive spectral radius, any pair of left and right `ρ(W)`-eigenvectors `(ℓ, r)` normalized by
`ℓ ⬝ᵥ r = 1` satisfies `W.residualMatrix = r ⬝ ℓᵀ`. -/
theorem stronglyConnected_residualMatrix_eq_vecMulVec [Fintype V] [DecidableEq V] [Nonempty V]
    {W : WeightedDigraph V} (hconn : W.IsStronglyConnected) (hρ : 0 < W.spectralRadius)
    {ℓ r : V → ℝ} (hℓ_eig : ℓ ᵥ* W.adjMatrix = W.spectralRadius • ℓ)
    (hr_eig : W.adjMatrix *ᵥ r = W.spectralRadius • r) (hℓr : ℓ ⬝ᵥ r = 1) :
    W.residualMatrix = Matrix.vecMulVec r ℓ := by
  classical
  have hF_ne : W.adjMatrix ≠ 0 := (adjMatrix_ne_zero_of_pos_spectralRadius hρ).2
  have hirr : W.adjMatrix.IsIrreducible := isIrreducible_of_isStronglyConnected hconn hF_ne
  have hW_umb : W.IsUmbrella := IsStronglyConnected.isUmbrella hconn hF_ne
  have hU : W.IsBasicClass Set.univ :=
    (isBasicClass_iff_eq_univ_of_isStronglyConnected hconn Set.univ).mpr rfl
  have hU_fin : Set.univ ∈ W.basicClassFinset := (W.mem_basicClassFinset_iff Set.univ).mpr hU
  have hfin_eq : W.basicClassFinset = {Set.univ} := by
    ext D
    rw [Finset.mem_singleton, mem_basicClassFinset_iff]
    exact isBasicClass_iff_eq_univ_of_isStronglyConnected hconn D
  have hres_eq : W.residualMatrix =
      Matrix.vecMulVec (W.rightBasicEigenvector Set.univ) (W.leftBasicEigenvector Set.univ) := by
    rw [augmentedUmbrella_residualMatrix_eq_augmentedProjector hW_umb.isAugmentedUmbrella,
      augmentedProjector_def, hfin_eq, Finset.sum_singleton]
  let r₀ := W.rightBasicEigenvector Set.univ
  let ℓ₀ := W.leftBasicEigenvector Set.univ
  have hr₀_pos : ∀ x : V, 0 < r₀ x := fun x ↦
    rightBasicEigenvector_pos_of_mem hρ hU (Set.mem_univ x)
  have hℓ₀_pos : ∀ x : V, 0 < ℓ₀ x := fun x ↦
    leftBasicEigenvector_pos_of_mem hρ hU (Set.mem_univ x)
  have hr₀_eig : W.adjMatrix *ᵥ r₀ = W.spectralRadius • r₀ :=
    adjMatrix_mulVec_rightBasicEigenvector hW_umb.isAugmentedUmbrella hU
  have hℓ₀_eig : W.adjMatrixᵀ *ᵥ ℓ₀ = W.spectralRadius • ℓ₀ := by
    rw [Matrix.mulVec_transpose]
    exact leftBasicEigenvector_vecMul_adjMatrix hW_umb.isAugmentedUmbrella hU
  have hℓ_eig' : W.adjMatrixᵀ *ᵥ ℓ = W.spectralRadius • ℓ := by rwa [Matrix.mulVec_transpose]
  obtain ⟨c, hc⟩ := hirr.exists_eq_smul_of_mulVec_eq_smul hr₀_pos hr₀_eig hr_eig
  obtain ⟨d, hd⟩ := hirr.transpose.exists_eq_smul_of_mulVec_eq_smul hℓ₀_pos hℓ₀_eig hℓ_eig'
  have hℓ₀r₀ : ℓ₀ ⬝ᵥ r₀ = 1 := by
    have hdot := leftBasicEigenvector_dotProduct_rightBasicEigenvector
      hW_umb.isAugmentedUmbrella hU hU
    simpa using hdot
  have hcd : c * d = 1 := by
    have h1 : 1 = ℓ ⬝ᵥ r := hℓr.symm
    rw [hc, hd, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hℓ₀r₀, mul_one,
      mul_comm d c] at h1
    exact h1.symm
  rw [hres_eq, hc, hd, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul, hcd, one_smul]

/-- **Corollary 3.7 (`cor:2`)**: for a strongly connected digraph `W` of positive spectral radius
and any positive left and right Perron eigenvectors `(ℓ, r)` with `ℓ ⬝ᵥ r = 1`, `W` has
subexponential degree `0`, residual order `1`, and residual matrix `Θ = r ⬝ ℓᵀ`, which is an
entrywise strictly positive rank-`1` projector. -/
theorem stronglyConnected_residualMatrix [Fintype V] [DecidableEq V] [Nonempty V]
    {W : WeightedDigraph V} (hconn : W.IsStronglyConnected) (hρ : 0 < W.spectralRadius)
    {ℓ r : V → ℝ} (hℓ_pos : ∀ x : V, 0 < ℓ x) (hr_pos : ∀ x : V, 0 < r x)
    (hℓ_eig : ℓ ᵥ* W.adjMatrix = W.spectralRadius • ℓ)
    (hr_eig : W.adjMatrix *ᵥ r = W.spectralRadius • r) (hℓr : ℓ ⬝ᵥ r = 1) :
    W.subexpDegree = 0 ∧ W.residualOrder = 1 ∧
      W.residualMatrix = Matrix.vecMulVec r ℓ ∧
      Matrix.rank W.residualMatrix = 1 ∧
      W.residualMatrix * W.residualMatrix = W.residualMatrix ∧
      ∀ x y : V, 0 < W.residualMatrix x y := by
  have hF_ne : W.adjMatrix ≠ 0 := (adjMatrix_ne_zero_of_pos_spectralRadius hρ).2
  have hW_umb : W.IsUmbrella := IsStronglyConnected.isUmbrella hconn hF_ne
  have hfin_eq : W.basicClassFinset = {Set.univ} := by
    ext D
    rw [Finset.mem_singleton, mem_basicClassFinset_iff]
    exact isBasicClass_iff_eq_univ_of_isStronglyConnected hconn D
  have hres := stronglyConnected_residualMatrix_eq_vecMulVec hconn hρ hℓ_eig hr_eig hℓr
  have hproj := augmentedUmbrella_residualMatrix_eq_augmentedProjector hW_umb.isAugmentedUmbrella
  have hrank : Matrix.rank W.residualMatrix = 1 := by
    rw [hproj, (rank_augmentedProjector hW_umb.isAugmentedUmbrella).1, hfin_eq,
      Finset.card_singleton]
  have hidem : W.residualMatrix * W.residualMatrix = W.residualMatrix := by
    rw [hproj, augmentedProjector_mul_self hW_umb.isAugmentedUmbrella]
  have hpos : ∀ x y : V, 0 < W.residualMatrix x y := fun x y ↦ by
    rw [hres, Matrix.vecMulVec_apply]
    exact mul_pos (hr_pos x) (hℓ_pos y)
  exact ⟨augmentedUmbrella_subexpDegree_eq_zero hW_umb.isAugmentedUmbrella,
    augmentedUmbrella_residualOrder_eq_one hW_umb.isAugmentedUmbrella, hres, hrank, hidem, hpos⟩

/-- **Corollary 3.7 (`cor:2`)**, stated with `W.adjMatrix ≠ 0` on a nonempty finite vertex set. -/
theorem stronglyConnected_residualMatrix_of_ne_zero [Fintype V] [DecidableEq V] [Nonempty V]
    {W : WeightedDigraph V} (hconn : W.IsStronglyConnected) (hF : W.adjMatrix ≠ 0)
    {ℓ r : V → ℝ} (hℓ_pos : ∀ x : V, 0 < ℓ x) (hr_pos : ∀ x : V, 0 < r x)
    (hℓ_eig : ℓ ᵥ* W.adjMatrix = W.spectralRadius • ℓ)
    (hr_eig : W.adjMatrix *ᵥ r = W.spectralRadius • r) (hℓr : ℓ ⬝ᵥ r = 1) :
    W.subexpDegree = 0 ∧ W.residualOrder = 1 ∧
      W.residualMatrix = Matrix.vecMulVec r ℓ ∧
      Matrix.rank W.residualMatrix = 1 ∧
      W.residualMatrix * W.residualMatrix = W.residualMatrix ∧
      ∀ x y : V, 0 < W.residualMatrix x y :=
  stronglyConnected_residualMatrix hconn (spectralRadius_pos_of_isStronglyConnected hconn hF)
    hℓ_pos hr_pos hℓ_eig hr_eig hℓr

end StronglyConnected

end WeightedDigraph

end Papers.arxiv_2410_01863
