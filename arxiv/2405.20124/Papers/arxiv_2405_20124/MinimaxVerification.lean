module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Man-Chung Yue, Yves Rychener, Daniel Kuhn,
   Viet Anh Nguyen, "A Geometric Unification of Distributionally Robust Covariance Estimators:
   Shrinking the Spectrum by Inflating the Ambiguity Set", arXiv:2405.20124 (v3),
   https://arxiv.org/abs/2405.20124. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20124.MinimaxQuasiconvexity
public import Papers.arxiv_2405_20124.MinimaxGeometry
public import Papers.arxiv_2405_20124.Rearrangement

import PaperLib.Analysis.Matrix.WeightedGeometricMean
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Minimax Verification and Assumption Validation

This module validates the minimax strong duality, spectral rearrangement, generator smoothness
and convexity, and second-order differential inequality assumptions for all seven structured
covariance divergences in `DivergenceKind` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_20124.prop_minimax_assumption`:
  proof of `MinimaxProp (matrixDiv k) Shat ε` for all `k : DivergenceKind`, nominal covariance
  matrices `Shat`, and radii `ε`, using Euclidean Sion minimax (`kl`, `wasserstein`, `symmStein`,
  `quadratic`, `weightedQuadratic`) and Riemannian Hadamard Sion minimax (`fisherRao`,
  `inverseStein`).
- `Papers.arxiv_2405_20124.generatorConvexSmooth_genDiv`:
  validation of `GeneratorConvexSmooth (genDiv k)` for all `k : DivergenceKind`.
- `Papers.arxiv_2405_20124.generatorDiffIneq_genDiv`:
  validation of `GeneratorDiffIneq (genDiv k)` for all `k : DivergenceKind`.
- `Papers.arxiv_2405_20124.thm_verification`:
  combined validation of Assumptions 1, 2, 4, and 5 for every `k : DivergenceKind`.

## Source correspondence

- `Appendix D`: `prop_minimax_assumption`.
- `Section 2.3.3` &
  `Appendix E`: `generatorConvexSmooth_genDiv`,
  `generatorDiffIneq_genDiv`.
- `Theorem 2`: `thm_verification`.
-/

public section

namespace Papers.arxiv_2405_20124

noncomputable section

open Finset Filter Set Topology
open scoped BigOperators Matrix MatrixOrder

/-! ### 1. Verification of the Minimax Strong Duality Assumption -/

/-- Every structured matrix divergence `matrixDiv k` satisfies the minimax strong duality
property `MinimaxProp (matrixDiv k) Shat ε` for all `Shat` and `ε`. -/
theorem prop_minimax_assumption (k : DivergenceKind) {p : ℕ}
    (Shat : Matrix (Fin p) (Fin p) ℝ) (ε : ℝ) :
    MinimaxProp (matrixDiv k) Shat ε := by
  by_cases hne : (UncertaintySet (matrixDiv k) Shat ε).Nonempty
  · cases k
    · obtain ⟨hc, hv⟩ := kl_uncertaintySet_compact_convex Shat ε hne
      exact minimaxProp_of_compact_convex_euclidean .kl Shat ε hne hc hv
    · obtain ⟨hc, hv⟩ := wasserstein_uncertaintySet_compact_convex Shat ε hne
      exact minimaxProp_of_compact_convex_euclidean .wasserstein Shat ε hne hc hv
    · have ⟨S₀, hS₀⟩ := hne
      have hS₀_mem := mem_uncertaintySet_iff.mp hS₀
      have hdom₀ := (matrixDiv_ne_top_iff .fisherRao S₀ Shat).mp
        (ne_top_of_le_ne_top WithTop.coe_ne_top hS₀_mem.2)
      rw [matrixDivDomain_fisherRao] at hdom₀
      have hShat : Shat.PosDef := hdom₀.2
      have hε_nn : 0 ≤ ε := by
        have hle := (matrixDiv_nonneg .fisherRao hS₀_mem.1 hShat.posSemidef).trans hS₀_mem.2
        rwa [← WithTop.coe_zero, WithTop.coe_le_coe] at hle
      have hpd : ∀ S ∈ UncertaintySet (matrixDiv .fisherRao) Shat ε, S.PosDef := fun S hS ↦ by
        have hdom := (matrixDiv_ne_top_iff .fisherRao S Shat).mp
          (ne_top_of_le_ne_top WithTop.coe_ne_top (mem_uncertaintySet_iff.mp hS).2)
        exact (matrixDivDomain_fisherRao S Shat).mp hdom |>.1
      let Q' : Matrix.PosDefMatrix (Fin p) := ⟨Shat, hShat⟩
      have hset : {Q : Matrix.PosDefMatrix (Fin p) |
          matrixDiv .fisherRao (Q : Matrix (Fin p) (Fin p) ℝ) Shat ≤ (ε : WithTop ℝ)} =
          {Q : Matrix.PosDefMatrix (Fin p) |
            Matrix.forstnerDistSq (Q' : Matrix (Fin p) (Fin p) ℝ)
              (Q : Matrix (Fin p) (Fin p) ℝ) ≤ (Real.sqrt ε) ^ 2} := by
        ext Q
        simp only [Set.mem_ofPred_eq]
        rw [matrixDiv_fisherRao Q.prop hShat, WithTop.coe_le_coe, Real.sq_sqrt hε_nn]
      obtain ⟨hc, hg⟩ := lem_FR_compact_g_convex Q' (Real.sqrt ε)
      rw [← hset] at hc hg
      exact minimaxProp_of_compact_geodesic_hadamard .fisherRao Shat ε hne hpd hc hg
    · have ⟨S₀, hS₀⟩ := hne
      have hS₀_mem := mem_uncertaintySet_iff.mp hS₀
      have hdom₀ := (matrixDiv_ne_top_iff .inverseStein S₀ Shat).mp
        (ne_top_of_le_ne_top WithTop.coe_ne_top hS₀_mem.2)
      rw [matrixDivDomain_inverseStein] at hdom₀
      have hShat : Shat.PosDef := hdom₀.2
      have hε_nn : 0 ≤ ε := by
        have hle := (matrixDiv_nonneg .inverseStein hS₀_mem.1 hShat.posSemidef).trans hS₀_mem.2
        rwa [← WithTop.coe_zero, WithTop.coe_le_coe] at hle
      have hpd : ∀ S ∈ UncertaintySet (matrixDiv .inverseStein) Shat ε, S.PosDef := fun S hS ↦ by
        have hdom := (matrixDiv_ne_top_iff .inverseStein S Shat).mp
          (ne_top_of_le_ne_top WithTop.coe_ne_top (mem_uncertaintySet_iff.mp hS).2)
        exact (matrixDivDomain_inverseStein S Shat).mp hdom |>.1
      have hcomp_mat := inverseStein_uncertaintySet_compact Shat ε hShat hε_nn
      let Y_pd : Set (Matrix.PosDefMatrix (Fin p)) :=
        {Q | matrixDiv .inverseStein (Q : Matrix (Fin p) (Fin p) ℝ) Shat ≤ (ε : WithTop ℝ)}
      have him_eq : (Matrix.PosDefMatrix.val : Matrix.PosDefMatrix (Fin p) → _) '' Y_pd =
          UncertaintySet (matrixDiv .inverseStein) Shat ε := by
        ext S; constructor
        · rintro ⟨Q, hQ, rfl⟩; exact mem_uncertaintySet_iff.mpr ⟨Q.prop.posSemidef, hQ⟩
        · rintro hS; exact ⟨⟨S, hpd S hS⟩, (mem_uncertaintySet_iff.mp hS).2, rfl⟩
      have hcomp : IsCompact Y_pd := by
        rw [(rmk_manifold_topology p).isCompact_iff, him_eq]; exact hcomp_mat
      have hg : Metric.IsGeodesicallyConvex Y_pd := by
        let g : Matrix.PosDefMatrix (Fin p) → ℝ := fun Q ↦
          (1 / 2 : ℝ) * ((Shat * (Q : Matrix (Fin p) (Fin p) ℝ)⁻¹).trace - p +
            Real.log (Q : Matrix (Fin p) (Fin p) ℝ).det - Real.log Shat.det)
        obtain ⟨_, hinv, hlog, _⟩ := lem_convex_inner hShat.posSemidef
        have hg_conv : Metric.GeodesicConvexOn Set.univ g := by
          have hadd := ((hinv.add hlog).const_add (-(p : ℝ) - Real.log Shat.det)).smul
            (by norm_num : (0 : ℝ) ≤ 1 / 2)
          refine (Metric.geodesicConvexOn_iff.mpr ?_)
          have h1 := Metric.geodesicConvexOn_iff.mp hadd
          refine ⟨h1.1, fun γ P Q hγ hP hQ ↦ ?_⟩
          have hfn : (g ∘ γ) = fun t ↦ (1 / 2 : ℝ) * (-(p : ℝ) - Real.log Shat.det +
              ((Shat * (γ t : Matrix (Fin p) (Fin p) ℝ)⁻¹).trace +
                Real.log (γ t : Matrix (Fin p) (Fin p) ℝ).det)) := by
            funext t; simp only [Function.comp_def, g]; ring
          rw [hfn]; exact h1.2 hγ hP hQ
        have hsub : Y_pd = {Q : Matrix.PosDefMatrix (Fin p) | g Q ≤ ε} := by
          ext Q
          simp only [Y_pd, Set.mem_ofPred_eq]
          rw [matrixDiv_inverseStein_of_posDef Q.prop hShat, WithTop.coe_le_coe]
          simp only [g, Matrix.trace_mul_comm (Q : Matrix (Fin p) (Fin p) ℝ)⁻¹ Shat]
          ring_nf
        rw [hsub]; exact prop_level_set_geodesic_convex hg_conv.geodesicQuasiconvexOn ε
      exact minimaxProp_of_compact_geodesic_hadamard .inverseStein Shat ε hne hpd hcomp hg
    · obtain ⟨hc, hv⟩ := symmStein_uncertaintySet_compact_convex Shat ε hne
      exact minimaxProp_of_compact_convex_euclidean .symmStein Shat ε hne hc hv
    · have ⟨S₀, hS₀⟩ := hne
      have hS₀_mem := mem_uncertaintySet_iff.mp hS₀
      have hShat : Shat.PosSemidef :=
        ((matrixDivDomain_quadratic S₀ Shat).mp
          ((matrixDiv_ne_top_iff .quadratic S₀ Shat).mp
            (ne_top_of_le_ne_top WithTop.coe_ne_top hS₀_mem.2))).2
      have hShat_t : Shatᵀ = Shat := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hShat.1.eq
      let Y := UncertaintySet (matrixDiv .quadratic) Shat ε
      have hmem_iff : ∀ S, S ∈ Y ↔ S.PosSemidef ∧ frobNormSq (S - Shat) ≤ ε := fun S ↦ by
        refine ⟨fun hS ↦ ⟨(mem_uncertaintySet_iff.mp hS).1, ?_⟩,
          fun ⟨hS, hle⟩ ↦ mem_uncertaintySet_iff.mpr ⟨hS, ?_⟩⟩
        · have hSm := mem_uncertaintySet_iff.mp hS
          have hdiv := hSm.2
          have hSt : Sᵀ = S := by
            simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hSm.1.1.eq
          rw [matrixDiv_quadratic hSm.1 hShat, WithTop.coe_le_coe] at hdiv
          rwa [frobNormSq_def, Matrix.transpose_sub, hSt, hShat_t, ← sq]
        · have hSt : Sᵀ = S := by
            simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.1.eq
          rw [matrixDiv_quadratic hS hShat, WithTop.coe_le_coe]
          rwa [frobNormSq_def, Matrix.transpose_sub, hSt, hShat_t, ← sq] at hle
      have hclosed : IsClosed Y := by
        have hsub : Y = {S : Matrix (Fin p) (Fin p) ℝ | S.PosSemidef} ∩
            {S : Matrix (Fin p) (Fin p) ℝ | frobNormSq (S - Shat) ≤ ε} := by
          ext S; exact hmem_iff S
        rw [hsub]
        have hcont : Continuous (fun S : Matrix (Fin p) (Fin p) ℝ ↦ frobNormSq (S - Shat)) := by
          simp_rw [frobNormSq_eq_sum_sq]; fun_prop
        exact isClosed_setOfPred_posSemidef.inter (isClosed_le hcont continuous_const)
      have hbound : ∀ S ∈ Y, frobNormSq S ≤ 2 * ε + 2 * frobNormSq Shat := fun S hS ↦ by
        have hle := (hmem_iff S).mp hS |>.2
        have hadd := frobNormSq_add_le (S - Shat) Shat
        rw [sub_add_cancel] at hadd; linarith
      have hconv : Convex ℝ Y := fun S₁ hS₁ S₂ hS₂ a b ha hb hab ↦ by
        rw [hmem_iff] at hS₁ hS₂ ⊢
        refine ⟨(hS₁.1.smul ha).add (hS₂.1.smul hb), ?_⟩
        have hdiff : a • S₁ + b • S₂ - Shat = a • (S₁ - Shat) + b • (S₂ - Shat) := by
          ext i j
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          calc a * S₁ i j + b * S₂ i j - Shat i j
              = a * S₁ i j + b * S₂ i j - (a + b) * Shat i j := by rw [hab, one_mul]
            _ = a * (S₁ i j - Shat i j) + b * (S₂ i j - Shat i j) := by ring
        rw [hdiff]
        have hc := (convexOn_frobNormSq p).2 (Set.mem_univ (S₁ - Shat)) (Set.mem_univ (S₂ - Shat))
          ha hb hab
        rw [smul_eq_mul, smul_eq_mul] at hc
        calc frobNormSq (a • (S₁ - Shat) + b • (S₂ - Shat))
            ≤ a * frobNormSq (S₁ - Shat) + b * frobNormSq (S₂ - Shat) := hc
          _ ≤ a * ε + b * ε :=
              add_le_add (mul_le_mul_of_nonneg_left hS₁.2 ha) (mul_le_mul_of_nonneg_left hS₂.2 hb)
          _ = ε := by rw [← add_mul, hab, one_mul]
      exact minimaxProp_of_compact_convex_euclidean .quadratic Shat ε hne
        (isCompact_of_isClosed_frobNormSq_le hclosed hbound) hconv
    · have ⟨S₀, hS₀⟩ := hne
      have hS₀_mem := mem_uncertaintySet_iff.mp hS₀
      have hShat : Shat.PosDef :=
        ((matrixDivDomain_weightedQuadratic S₀ Shat).mp
          ((matrixDiv_ne_top_iff .weightedQuadratic S₀ Shat).mp
            (ne_top_of_le_ne_top WithTop.coe_ne_top hS₀_mem.2))).2
      have hShat_t : Shatᵀ = Shat := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hShat.1.eq
      let R := CFC.sqrt Shat⁻¹
      have hR : R.PosDef := by
        change (CFC.sqrt Shat⁻¹).PosDef; rw [CFC.sqrt_eq_rpow]; exact hShat.inv.rpow_posDef (1 / 2)
      have hRt : Rᵀ = R := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hR.1.eq
      have hRR : R * R = Shat⁻¹ := CFC.sqrt_mul_sqrt_self Shat⁻¹ hShat.inv.posSemidef.nonneg
      let Y := UncertaintySet (matrixDiv .weightedQuadratic) Shat ε
      have htr_frob : ∀ S : Matrix (Fin p) (Fin p) ℝ, S.PosSemidef →
          ((S - Shat) ^ 2 * Shat⁻¹).trace = frobNormSq ((S - Shat) * R) := fun S hS ↦ by
        have hSt : Sᵀ = S := by
          simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.1.eq
        have hsym : (S - Shat)ᵀ = S - Shat := by rw [Matrix.transpose_sub, hSt, hShat_t]
        rw [frobNormSq_def, Matrix.transpose_mul, hRt, hsym, sq, ← hRR]
        calc ((S - Shat) * (S - Shat) * (R * R)).trace
            = (((S - Shat) * (S - Shat) * R) * R).trace := by simp only [Matrix.mul_assoc]
          _ = (R * ((S - Shat) * (S - Shat) * R)).trace := Matrix.trace_mul_comm _ R
          _ = (R * (S - Shat) * ((S - Shat) * R)).trace := by simp only [Matrix.mul_assoc]
      have hmem_iff : ∀ S, S ∈ Y ↔ S.PosSemidef ∧ frobNormSq ((S - Shat) * R) ≤ ε := fun S ↦ by
        refine ⟨fun hS ↦ ⟨(mem_uncertaintySet_iff.mp hS).1, ?_⟩,
          fun ⟨hS, hle⟩ ↦ mem_uncertaintySet_iff.mpr ⟨hS, ?_⟩⟩
        · have hS_mem := mem_uncertaintySet_iff.mp hS
          have hdiv := hS_mem.2
          rw [matrixDiv_weightedQuadratic hS_mem.1 hShat, WithTop.coe_le_coe,
            htr_frob S hS_mem.1] at hdiv
          exact hdiv
        · rw [matrixDiv_weightedQuadratic hS hShat, WithTop.coe_le_coe, htr_frob S hS]; exact hle
      have hclosed : IsClosed Y := by
        have hsub : Y = {S : Matrix (Fin p) (Fin p) ℝ | S.PosSemidef} ∩
            {S : Matrix (Fin p) (Fin p) ℝ | frobNormSq ((S - Shat) * R) ≤ ε} := by
          ext S; exact hmem_iff S
        rw [hsub]
        have hcont : Continuous (fun S : Matrix (Fin p) (Fin p) ℝ ↦ frobNormSq ((S - Shat) * R)) :=
          by simp_rw [frobNormSq_eq_sum_sq]; fun_prop
        exact isClosed_setOfPred_posSemidef.inter (isClosed_le hcont continuous_const)
      have hbound : ∀ S ∈ Y,
          frobNormSq S ≤ 2 * (ε * frobNormSq R⁻¹) + 2 * frobNormSq Shat := fun S hS ↦ by
        have hle := (hmem_iff S).mp hS |>.2
        have hdiff : S - Shat = ((S - Shat) * R) * R⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv R
            ((Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit), Matrix.mul_one]
        have hf1 : frobNormSq (S - Shat) ≤ ε * frobNormSq R⁻¹ := by
          rw [hdiff]
          exact (frobNormSq_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right hle (frobNormSq_nonneg _))
        have hadd := frobNormSq_add_le (S - Shat) Shat
        rw [sub_add_cancel] at hadd; linarith
      have hconv : Convex ℝ Y := fun S₁ hS₁ S₂ hS₂ a b ha hb hab ↦ by
        rw [hmem_iff] at hS₁ hS₂ ⊢
        refine ⟨(hS₁.1.smul ha).add (hS₂.1.smul hb), ?_⟩
        have hdiff : (a • S₁ + b • S₂ - Shat) * R =
            a • ((S₁ - Shat) * R) + b • ((S₂ - Shat) * R) := by
          have : a • Shat + b • Shat = Shat := by rw [← add_smul, hab, one_smul]
          calc (a • S₁ + b • S₂ - Shat) * R
              = (a • S₁ + b • S₂ - (a • Shat + b • Shat)) * R := by rw [this]
            _ = a • ((S₁ - Shat) * R) + b • ((S₂ - Shat) * R) := by
                ext i j
                simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply,
                  Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hdiff]
        have hc := (convexOn_frobNormSq p).2 (Set.mem_univ ((S₁ - Shat) * R))
          (Set.mem_univ ((S₂ - Shat) * R)) ha hb hab
        rw [smul_eq_mul, smul_eq_mul] at hc
        calc frobNormSq (a • ((S₁ - Shat) * R) + b • ((S₂ - Shat) * R))
            ≤ a * frobNormSq ((S₁ - Shat) * R) + b * frobNormSq ((S₂ - Shat) * R) := hc
          _ ≤ a * ε + b * ε :=
              add_le_add (mul_le_mul_of_nonneg_left hS₁.2 ha) (mul_le_mul_of_nonneg_left hS₂.2 hb)
          _ = ε := by rw [← add_mul, hab, one_mul]
      exact minimaxProp_of_compact_convex_euclidean .weightedQuadratic Shat ε hne
        (isCompact_of_isClosed_frobNormSq_le hclosed hbound) hconv
  · have hY_empty : UncertaintySet (matrixDiv k) Shat ε = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hprimal : ∀ X : Matrix (Fin p) (Fin p) ℝ, primalObj (matrixDiv k) Shat ε X = 0 := by
      intro X; simp only [primalObj_def, hY_empty, Set.image_empty, Real.sSup_empty]
    have hlhs : sInf (primalObj (matrixDiv k) Shat ε '' {X | X.PosSemidef}) = 0 := by
      have him : primalObj (matrixDiv k) Shat ε '' {X | X.PosSemidef} = {0} := by
        ext r; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff, hprimal]
        exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, Matrix.PosSemidef.zero, h.symm⟩⟩
      rw [him, csInf_singleton]
    have hrhs : sSup (dualObj '' UncertaintySet (matrixDiv k) Shat ε) = 0 := by
      simp [hY_empty]
    rw [MinimaxProp_def, hlhs, hrhs]

/-! ### 2. Scalar Generator Calculus and Theorem 2 Verification -/

section GeneratorCalculus

private lemma dReal_eq_on_Ioi {k : DivergenceKind} {f : ℝ → ℝ → ℝ}
    (hf : ∀ a b : ℝ, 0 < a → 0 < b → genDiv k a b = (f a b : WithTop ℝ))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : dReal (genDiv k) a b = f a b := by
  rw [dReal_def, hf a b ha hb, WithTop.untopD_coe]

private lemma dReal_eventuallyEq_fst {k : DivergenceKind} {f : ℝ → ℝ → ℝ}
    (hf : ∀ a b : ℝ, 0 < a → 0 < b → genDiv k a b = (f a b : WithTop ℝ))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (fun x ↦ dReal (genDiv k) x b) =ᶠ[𝓝 a] (fun x ↦ f x b) :=
  Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ha) fun _ hx ↦ dReal_eq_on_Ioi hf hx hb

private lemma dReal_deriv_eq_of_Ioi {k : DivergenceKind} {f f' : ℝ → ℝ → ℝ}
    (hf : ∀ a b : ℝ, 0 < a → 0 < b → genDiv k a b = (f a b : WithTop ℝ))
    (hf' : ∀ x y : ℝ, 0 < x → 0 < y → HasDerivAt (fun z ↦ f z y) (f' x y) x)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    deriv (fun x ↦ dReal (genDiv k) x b) a = f' a b := by
  rw [(dReal_eventuallyEq_fst hf ha hb).deriv_eq, (hf' a b ha hb).deriv]

private lemma dReal_deriv2_aa_eq_of_Ioi {k : DivergenceKind} {f f' f'' : ℝ → ℝ → ℝ}
    (hf : ∀ a b : ℝ, 0 < a → 0 < b → genDiv k a b = (f a b : WithTop ℝ))
    (hf' : ∀ x y : ℝ, 0 < x → 0 < y → HasDerivAt (fun z ↦ f z y) (f' x y) x)
    (hf'' : ∀ x y : ℝ, 0 < x → 0 < y → HasDerivAt (fun z ↦ f' z y) (f'' x y) x)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    deriv (fun x ↦ deriv (fun y ↦ dReal (genDiv k) y b) x) a = f'' a b := by
  have hev : (fun x ↦ deriv (fun y ↦ dReal (genDiv k) y b) x) =ᶠ[𝓝 a] (fun x ↦ f' x b) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ha) fun x hx ↦
      dReal_deriv_eq_of_Ioi hf hf' hx hb
  rw [hev.deriv_eq, (hf'' a b ha hb).deriv]

private lemma dReal_deriv2_ab_eq_of_Ioi {k : DivergenceKind} {f f' f_ab : ℝ → ℝ → ℝ}
    (hf : ∀ a b : ℝ, 0 < a → 0 < b → genDiv k a b = (f a b : WithTop ℝ))
    (hf' : ∀ x y : ℝ, 0 < x → 0 < y → HasDerivAt (fun z ↦ f z y) (f' x y) x)
    (hf_ab : ∀ x y : ℝ, 0 < x → 0 < y → HasDerivAt (fun z ↦ f' x z) (f_ab x y) y)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    deriv (fun y ↦ deriv (fun x ↦ dReal (genDiv k) x y) a) b = f_ab a b := by
  have hev : (fun y ↦ deriv (fun x ↦ dReal (genDiv k) x y) a) =ᶠ[𝓝 b] (fun y ↦ f' a y) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hb) fun y hy ↦
      dReal_deriv_eq_of_Ioi hf hf' ha hy
  rw [hev.deriv_eq, (hf_ab a b ha hb).deriv]

private lemma convexOn_Ioc_of_hasDeriv {b : ℝ} (_hb : 0 < b) {f f' f'' : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ioc 0 b))
    (hf' : ∀ x ∈ Set.Ioo 0 b, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Set.Ioo 0 b, HasDerivAt f' (f'' x) x)
    (hnn : ∀ x ∈ Set.Ioo 0 b, 0 ≤ f'' x) : ConvexOn ℝ (Set.Ioc 0 b) f :=
  convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioc 0 b) hcont
    (fun x hx ↦ (hf' x (by simpa [interior_Ioc] using hx)).hasDerivWithinAt)
    (fun x hx ↦ (hf'' x (by simpa [interior_Ioc] using hx)).hasDerivWithinAt)
    (fun x hx ↦ hnn x (by simpa [interior_Ioc] using hx))

private lemma convexOn_Icc_of_hasDeriv {b : ℝ} (_hb : 0 < b) {f f' f'' : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc 0 b))
    (hf' : ∀ x ∈ Set.Ioo 0 b, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Set.Ioo 0 b, HasDerivAt f' (f'' x) x)
    (hnn : ∀ x ∈ Set.Ioo 0 b, 0 ≤ f'' x) : ConvexOn ℝ (Set.Icc 0 b) f :=
  convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 b) hcont
    (fun x hx ↦ (hf' x (by simpa [interior_Icc] using hx)).hasDerivWithinAt)
    (fun x hx ↦ (hf'' x (by simpa [interior_Icc] using hx)).hasDerivWithinAt)
    (fun x hx ↦ hnn x (by simpa [interior_Icc] using hx))

private lemma hasDerivAt_div_const (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun z : ℝ ↦ z / y) (1 / y) x := by
  convert (hasDerivAt_id' x).fun_div (hasDerivAt_const x y) hy using 1
  field_simp [hy]; ring

private lemma hasDerivAt_log_div_const {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun z : ℝ ↦ Real.log (z / y)) (1 / x) x := by
  convert (hasDerivAt_div_const x hy.ne').log (div_pos hx hy).ne' using 1
  field_simp [hx.ne', hy.ne']

private lemma kl_hasDeriv_fst {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun z ↦ (1 / 2 : ℝ) * (z / y - 1 - Real.log (z / y)))
      ((1 / 2 : ℝ) * (1 / y - 1 / x)) x := by
  have hdiv := hasDerivAt_div_const x hy.ne'
  have hlog := hasDerivAt_log_div_const hx hy
  convert (hasDerivAt_const x (1 / 2 : ℝ)).fun_mul
    ((hdiv.fun_sub (hasDerivAt_const x (1 : ℝ))).fun_sub hlog) using 1
  ring

private lemma kl_hasDeriv2_fst {x y : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z ↦ (1 / 2 : ℝ) * (1 / y - 1 / z)) ((1 / 2 : ℝ) * (1 / x ^ 2)) x := by
  have hinv : HasDerivAt (fun z : ℝ ↦ 1 / z) (-1 / x ^ 2) x := by
    convert (hasDerivAt_const x (1 : ℝ)).fun_div (hasDerivAt_id' x) hx.ne' using 1
    ring
  convert (hasDerivAt_const x (1 / 2 : ℝ)).fun_mul
    ((hasDerivAt_const x (1 / y)).fun_sub hinv) using 1
  ring

private lemma wass_hasDeriv_fst {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun z ↦ z + y - 2 * Real.sqrt (z * y)) (1 - Real.sqrt y / Real.sqrt x) x := by
  have hmul : HasDerivAt (fun z : ℝ ↦ z * y) y x := by
    convert (hasDerivAt_id' x).fun_mul (hasDerivAt_const x y) using 1
    ring
  have hsq : HasDerivAt (fun z : ℝ ↦ Real.sqrt (z * y)) (y / (2 * Real.sqrt (x * y))) x :=
    hmul.sqrt (mul_pos hx hy).ne'
  convert ((hasDerivAt_id' x).fun_add (hasDerivAt_const x y)).fun_sub
    ((hasDerivAt_const x (2 : ℝ)).fun_mul hsq) using 1
  rw [Real.sqrt_mul hx.le]
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  field_simp
  nlinarith [Real.sq_sqrt hy.le]

private lemma wass_hasDeriv2_fst {x y : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z ↦ 1 - Real.sqrt y / Real.sqrt z)
      (Real.sqrt y / (2 * x * Real.sqrt x)) x := by
  have hsq := Real.hasDerivAt_sqrt hx.ne'
  have hdiv : HasDerivAt (fun z : ℝ ↦ Real.sqrt y / Real.sqrt z)
      (-Real.sqrt y / (2 * x * Real.sqrt x)) x := by
    convert (hasDerivAt_const x (Real.sqrt y)).fun_div hsq (Real.sqrt_pos.mpr hx).ne' using 1
    rw [Real.sq_sqrt hx.le]
    field_simp [hx.ne', (Real.sqrt_pos.mpr hx).ne']; ring
  convert (hasDerivAt_const x (1 : ℝ)).fun_sub hdiv using 1
  ring

private lemma fr_hasDeriv_fst {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun z ↦ Real.log (z / y) ^ 2) (2 * Real.log (x / y) / x) x := by
  have hlog := hasDerivAt_log_div_const hx hy
  convert hlog.fun_pow 2 using 1
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

private lemma fr_hasDeriv2_fst {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun z ↦ 2 * Real.log (z / y) / z) (2 * (1 - Real.log (x / y)) / x ^ 2) x := by
  have hlog := hasDerivAt_log_div_const hx hy
  convert ((hasDerivAt_const x (2 : ℝ)).fun_mul hlog).fun_div (hasDerivAt_id' x) hx.ne' using 1
  field_simp [hx.ne']; ring

private lemma is_hasDeriv_fst {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun z ↦ (1 / 2 : ℝ) * (y / z - 1 - Real.log (y / z)))
      ((1 / 2 : ℝ) * (-y / x ^ 2 + 1 / x)) x := by
  have hdiv : HasDerivAt (fun z : ℝ ↦ y / z) (-y / x ^ 2) x := by
    convert (hasDerivAt_const x y).fun_div (hasDerivAt_id' x) hx.ne' using 1
    ring
  have hlog : HasDerivAt (fun z : ℝ ↦ Real.log (y / z)) (-1 / x) x := by
    convert hdiv.log (div_pos hy hx).ne' using 1
    field_simp [hx.ne', hy.ne']
  convert (hasDerivAt_const x (1 / 2 : ℝ)).fun_mul
    ((hdiv.fun_sub (hasDerivAt_const x (1 : ℝ))).fun_sub hlog) using 1
  ring

private lemma is_hasDeriv2_fst {x y : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z ↦ (1 / 2 : ℝ) * (-y / z ^ 2 + 1 / z)) ((2 * y - x) / (2 * x ^ 3)) x := by
  have h1 : HasDerivAt (fun z : ℝ ↦ -y / z ^ 2) (2 * y / x ^ 3) x := by
    have hp : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * x) x := by
      convert (hasDerivAt_id' x).fun_pow 2 using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    convert (hasDerivAt_const x (-y)).fun_div hp (pow_ne_zero 2 hx.ne') using 1
    field_simp [hx.ne']; ring
  have h2 : HasDerivAt (fun z : ℝ ↦ 1 / z) (-1 / x ^ 2) x := by
    convert (hasDerivAt_const x (1 : ℝ)).fun_div (hasDerivAt_id' x) hx.ne' using 1
    ring
  convert (hasDerivAt_const x (1 / 2 : ℝ)).fun_mul (h1.fun_add h2) using 1
  field_simp [hx.ne']; ring

private lemma ss_hasDeriv_fst {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun z ↦ (1 / 2 : ℝ) * (y / z + z / y - 2))
      ((1 / 2 : ℝ) * (-y / x ^ 2 + 1 / y)) x := by
  have h1 : HasDerivAt (fun z : ℝ ↦ y / z) (-y / x ^ 2) x := by
    convert (hasDerivAt_const x y).fun_div (hasDerivAt_id' x) hx.ne' using 1
    ring
  have h2 : HasDerivAt (fun z : ℝ ↦ z / y) (1 / y) x := by
    convert (hasDerivAt_id' x).fun_div (hasDerivAt_const x y) hy.ne' using 1
    field_simp [hy.ne']; ring
  convert (hasDerivAt_const x (1 / 2 : ℝ)).fun_mul
    ((h1.fun_add h2).fun_sub (hasDerivAt_const x (2 : ℝ))) using 1
  ring

private lemma ss_hasDeriv2_fst {x y : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z ↦ (1 / 2 : ℝ) * (-y / z ^ 2 + 1 / y)) (y / x ^ 3) x := by
  have h1 : HasDerivAt (fun z : ℝ ↦ -y / z ^ 2) (2 * y / x ^ 3) x := by
    have hp : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * x) x := by
      convert (hasDerivAt_id' x).fun_pow 2 using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    convert (hasDerivAt_const x (-y)).fun_div hp (pow_ne_zero 2 hx.ne') using 1
    field_simp [hx.ne']; ring
  convert (hasDerivAt_const x (1 / 2 : ℝ)).fun_mul
    (h1.fun_add (hasDerivAt_const x (1 / y))) using 1
  ring

end GeneratorCalculus

/-- Every scalar divergence generator `genDiv k` satisfies the convexity and smoothness
conditions `GeneratorConvexSmooth`. -/
theorem generatorConvexSmooth_genDiv (k : DivergenceKind) :
    GeneratorConvexSmooth (genDiv k) := by
  cases k
  · refine ⟨fun b hb a ha ↦ (genDiv_ne_top_iff .kl a b).mpr ⟨ha.1, hb⟩, ?_, ?_, ?_⟩
    · intro b hb
      have hf_cont : ContDiffOn ℝ 2
          (fun a ↦ (1 / 2 : ℝ) * (a / b - 1 - Real.log (a / b))) (Set.Ioi 0) :=
        contDiffOn_const.mul
          (((contDiffOn_id.div_const b).sub contDiffOn_const).sub
            ((contDiffOn_id.div_const b).log fun _ hx ↦ (div_pos hx hb).ne'))
      exact hf_cont.congr fun a ha ↦ dReal_eq_on_Ioi (fun _ _ hx hy ↦ genDiv_kl hx hy) ha hb
    · intro b hb
      have hcont : ContinuousOn (fun a ↦ (1 / 2 : ℝ) * (a / b - 1 - Real.log (a / b)))
          (Set.Ioc 0 b) :=
        continuousOn_const.mul
          (((continuousOn_id.div_const b).sub continuousOn_const).sub
            (Real.continuousOn_log.comp (continuousOn_id.div_const b)
              fun _ (hx : _ ∈ Set.Ioc 0 b) ↦ (div_pos hx.1 hb).ne'))
      have hconv : ConvexOn ℝ (Set.Ioc 0 b)
          (fun a ↦ (1 / 2 : ℝ) * (a / b - 1 - Real.log (a / b))) :=
        convexOn_Ioc_of_hasDeriv hb hcont
          (fun x hx ↦ kl_hasDeriv_fst hx.1 hb) (fun x hx ↦ kl_hasDeriv2_fst hx.1)
          (fun x hx ↦ by have hx1 := hx.1; positivity)
      exact hconv.congr fun a ha ↦ (dReal_eq_on_Ioi (fun _ _ hx hy ↦ genDiv_kl hx hy) ha.1 hb).symm
    · intro b hb h0; exfalso; apply h0; rw [genDiv_eq_top_iff]; simp [genDivDomain_kl]
  · refine ⟨fun b hb a ha ↦ (genDiv_ne_top_iff .wasserstein a b).mpr ⟨ha.1.le, hb.le⟩,
      ?_, ?_, ?_⟩
    · intro b hb
      have hf_cont : ContDiffOn ℝ 2 (fun a ↦ a + b - 2 * Real.sqrt (a * b)) (Set.Ioi 0) :=
        (contDiffOn_id.add contDiffOn_const).sub
          (contDiffOn_const.mul
            ((contDiffOn_id.mul contDiffOn_const).sqrt fun _ hx ↦ (mul_pos hx hb).ne'))
      exact hf_cont.congr fun a ha ↦
        dReal_eq_on_Ioi (fun _ _ hx hy ↦ genDiv_wasserstein hx.le hy.le) ha hb
    · intro b hb
      have hcont : ContinuousOn (fun a ↦ a + b - 2 * Real.sqrt (a * b)) (Set.Icc 0 b) :=
        (continuousOn_id.add continuousOn_const).sub
          (continuousOn_const.mul (Real.continuous_sqrt.continuousOn.comp
            (continuousOn_id.mul continuousOn_const) fun _ _ ↦ Set.mem_univ _))
      have hconv : ConvexOn ℝ (Set.Icc 0 b) (fun a ↦ a + b - 2 * Real.sqrt (a * b)) :=
        convexOn_Icc_of_hasDeriv hb hcont
          (fun x hx ↦ wass_hasDeriv_fst hx.1 hb) (fun x hx ↦ wass_hasDeriv2_fst hx.1)
          (fun x hx ↦ by have hx1 := hx.1; positivity)
      exact (hconv.subset Set.Ioc_subset_Icc_self (convex_Ioc 0 b)).congr fun a ha ↦
        (dReal_eq_on_Ioi (fun _ _ hx hy ↦ genDiv_wasserstein hx.le hy.le) ha.1 hb).symm
    · intro b hb _
      have hcont : ContinuousOn (fun a ↦ a + b - 2 * Real.sqrt (a * b)) (Set.Icc 0 b) :=
        (continuousOn_id.add continuousOn_const).sub
          (continuousOn_const.mul (Real.continuous_sqrt.continuousOn.comp
            (continuousOn_id.mul continuousOn_const) fun _ _ ↦ Set.mem_univ _))
      have hconv : ConvexOn ℝ (Set.Icc 0 b) (fun a ↦ a + b - 2 * Real.sqrt (a * b)) :=
        convexOn_Icc_of_hasDeriv hb hcont
          (fun x hx ↦ wass_hasDeriv_fst hx.1 hb) (fun x hx ↦ wass_hasDeriv2_fst hx.1)
          (fun x hx ↦ by have hx1 := hx.1; positivity)
      exact hconv.congr fun a ha ↦ by
        rw [dReal_def, genDiv_wasserstein ha.1 hb.le, WithTop.untopD_coe]
  · refine ⟨fun b hb a ha ↦ (genDiv_ne_top_iff .fisherRao a b).mpr ⟨ha.1, hb⟩, ?_, ?_, ?_⟩
    · intro b hb
      have hf_cont : ContDiffOn ℝ 2 (fun a ↦ Real.log (a / b) ^ 2) (Set.Ioi 0) :=
        ((contDiffOn_id.div_const b).log fun _ hx ↦ (div_pos hx hb).ne').pow 2
      exact hf_cont.congr fun a ha ↦
        dReal_eq_on_Ioi (fun _ _ hx hy ↦ genDiv_fisherRao hx hy) ha hb
    · intro b hb
      have hcont : ContinuousOn (fun a ↦ Real.log (a / b) ^ 2) (Set.Ioc 0 b) :=
        (Real.continuousOn_log.comp (continuousOn_id.div_const b)
          fun _ (hx : _ ∈ Set.Ioc 0 b) ↦ (div_pos hx.1 hb).ne').pow 2
      have hconv : ConvexOn ℝ (Set.Ioc 0 b) (fun a ↦ Real.log (a / b) ^ 2) :=
        convexOn_Ioc_of_hasDeriv hb hcont
          (fun x hx ↦ fr_hasDeriv_fst hx.1 hb) (fun x hx ↦ fr_hasDeriv2_fst hx.1 hb)
          fun x hx ↦ by
            have hx1 := hx.1
            have hlog_le : Real.log (x / b) ≤ 0 :=
              Real.log_nonpos (div_pos hx1 hb).le ((div_le_one hb).mpr hx.2.le)
            have h1 : 0 ≤ 1 - Real.log (x / b) := by linarith
            positivity
      exact hconv.congr fun a ha ↦
        (dReal_eq_on_Ioi (fun _ _ hx hy ↦ genDiv_fisherRao hx hy) ha.1 hb).symm
    · intro b hb h0; exfalso; apply h0; rw [genDiv_eq_top_iff]; simp [genDivDomain_fisherRao]
  · refine ⟨fun b hb a ha ↦ (genDiv_ne_top_iff .inverseStein a b).mpr ⟨ha.1, hb⟩, ?_, ?_, ?_⟩
    · intro b hb
      have hf_cont : ContDiffOn ℝ 2
          (fun a ↦ (1 / 2 : ℝ) * (b / a - 1 - Real.log (b / a))) (Set.Ioi 0) :=
        contDiffOn_const.mul
          (((contDiffOn_const.div contDiffOn_id fun _ (hx : _ ∈ Set.Ioi 0) ↦ hx.ne').sub
            contDiffOn_const).sub
            ((contDiffOn_const.div contDiffOn_id fun _ (hx : _ ∈ Set.Ioi 0) ↦ hx.ne').log
              fun _ (hx : _ ∈ Set.Ioi 0) ↦ (div_pos hb hx).ne'))
      exact hf_cont.congr fun a ha ↦
        dReal_eq_on_Ioi (fun _ _ hx hy ↦ genDiv_inverseStein hx hy) ha hb
    · intro b hb
      have hcont : ContinuousOn (fun a ↦ (1 / 2 : ℝ) * (b / a - 1 - Real.log (b / a)))
          (Set.Ioc 0 b) :=
        continuousOn_const.mul
          (((continuousOn_const.div continuousOn_id
            fun _ (hx : _ ∈ Set.Ioc 0 b) ↦ hx.1.ne').sub continuousOn_const).sub
            (Real.continuousOn_log.comp (continuousOn_const.div continuousOn_id
              fun _ (hx : _ ∈ Set.Ioc 0 b) ↦ hx.1.ne')
              fun _ (hx : _ ∈ Set.Ioc 0 b) ↦ (div_pos hb hx.1).ne'))
      have hconv : ConvexOn ℝ (Set.Ioc 0 b)
          (fun a ↦ (1 / 2 : ℝ) * (b / a - 1 - Real.log (b / a))) :=
        convexOn_Ioc_of_hasDeriv hb hcont
          (fun x hx ↦ is_hasDeriv_fst hx.1 hb) (fun x hx ↦ is_hasDeriv2_fst hx.1)
          fun x hx ↦ by
            have hx1 := hx.1
            have h2b : 0 ≤ 2 * b - x := by linarith [hx.2]
            positivity
      exact hconv.congr fun a ha ↦
        (dReal_eq_on_Ioi (fun _ _ hx hy ↦ genDiv_inverseStein hx hy) ha.1 hb).symm
    · intro b hb h0; exfalso; apply h0; rw [genDiv_eq_top_iff]; simp [genDivDomain_inverseStein]
  · refine ⟨fun b hb a ha ↦ (genDiv_ne_top_iff .symmStein a b).mpr ⟨ha.1, hb⟩, ?_, ?_, ?_⟩
    · intro b hb
      have hf_cont : ContDiffOn ℝ 2
          (fun a ↦ (1 / 2 : ℝ) * (b / a + a / b - 2)) (Set.Ioi 0) :=
        contDiffOn_const.mul
          (((contDiffOn_const.div contDiffOn_id fun _ (hx : _ ∈ Set.Ioi 0) ↦ hx.ne').add
            (contDiffOn_id.div_const b)).sub contDiffOn_const)
      exact hf_cont.congr fun a ha ↦
        dReal_eq_on_Ioi (fun _ _ hx hy ↦ genDiv_symmStein hx hy) ha hb
    · intro b hb
      have hcont : ContinuousOn (fun a ↦ (1 / 2 : ℝ) * (b / a + a / b - 2)) (Set.Ioc 0 b) :=
        continuousOn_const.mul
          (((continuousOn_const.div continuousOn_id
            fun _ (hx : _ ∈ Set.Ioc 0 b) ↦ hx.1.ne').add (continuousOn_id.div_const b)).sub
            continuousOn_const)
      have hconv : ConvexOn ℝ (Set.Ioc 0 b) (fun a ↦ (1 / 2 : ℝ) * (b / a + a / b - 2)) :=
        convexOn_Ioc_of_hasDeriv hb hcont
          (fun x hx ↦ ss_hasDeriv_fst hx.1 hb) (fun x hx ↦ ss_hasDeriv2_fst hx.1)
          (fun x hx ↦ by have hx1 := hx.1; positivity)
      exact hconv.congr fun a ha ↦
        (dReal_eq_on_Ioi (fun _ _ hx hy ↦ genDiv_symmStein hx hy) ha.1 hb).symm
    · intro b hb h0; exfalso; apply h0; rw [genDiv_eq_top_iff]; simp [genDivDomain_symmStein]
  · refine ⟨fun b hb a ha ↦ (genDiv_ne_top_iff .quadratic a b).mpr ⟨ha.1.le, hb.le⟩, ?_, ?_, ?_⟩
    · intro b hb
      exact ((contDiffOn_id.sub contDiffOn_const).pow 2).congr fun a ha ↦
        dReal_eq_on_Ioi (fun _ _ hx hy ↦ genDiv_quadratic hx.le hy.le) ha hb
    · intro b hb
      have hconv : ConvexOn ℝ (Set.Icc 0 b) (fun a ↦ (a - b) ^ 2) :=
        convexOn_Icc_of_hasDeriv (f' := fun x ↦ 2 * (x - b)) (f'' := fun _ ↦ 2) hb
          ((continuousOn_id.sub continuousOn_const).pow 2)
          (fun x _ ↦ by
            convert ((hasDerivAt_id' x).fun_sub (hasDerivAt_const x b)).fun_pow 2 using 1
            ring)
          (fun x _ ↦ by
            convert (hasDerivAt_const x (2 : ℝ)).fun_mul
              ((hasDerivAt_id' x).fun_sub (hasDerivAt_const x b)) using 1
            ring)
          (fun _ _ ↦ by norm_num)
      exact (hconv.subset Set.Ioc_subset_Icc_self (convex_Ioc 0 b)).congr fun a ha ↦
        (dReal_eq_on_Ioi (fun _ _ hx hy ↦ genDiv_quadratic hx.le hy.le) ha.1 hb).symm
    · intro b hb _
      have hconv : ConvexOn ℝ (Set.Icc 0 b) (fun a ↦ (a - b) ^ 2) :=
        convexOn_Icc_of_hasDeriv (f' := fun x ↦ 2 * (x - b)) (f'' := fun _ ↦ 2) hb
          ((continuousOn_id.sub continuousOn_const).pow 2)
          (fun x _ ↦ by
            convert ((hasDerivAt_id' x).fun_sub (hasDerivAt_const x b)).fun_pow 2 using 1
            ring)
          (fun x _ ↦ by
            convert (hasDerivAt_const x (2 : ℝ)).fun_mul
              ((hasDerivAt_id' x).fun_sub (hasDerivAt_const x b)) using 1
            ring)
          (fun _ _ ↦ by norm_num)
      exact hconv.congr fun a ha ↦ by
        rw [dReal_def, genDiv_quadratic ha.1 hb.le, WithTop.untopD_coe]
  · refine ⟨fun b hb a ha ↦ (genDiv_ne_top_iff .weightedQuadratic a b).mpr ⟨ha.1.le, hb⟩,
      ?_, ?_, ?_⟩
    · intro b hb
      exact (((contDiffOn_id.sub contDiffOn_const).pow 2).div_const b).congr fun a ha ↦
        dReal_eq_on_Ioi (fun _ _ hx hy ↦ genDiv_weightedQuadratic hx.le hy) ha hb
    · intro b hb
      have hconv : ConvexOn ℝ (Set.Icc 0 b) (fun a ↦ (a - b) ^ 2 / b) :=
        convexOn_Icc_of_hasDeriv (f' := fun x ↦ 2 * (x - b) / b) (f'' := fun _ ↦ 2 / b) hb
          (((continuousOn_id.sub continuousOn_const).pow 2).div_const b)
          (fun x _ ↦ by
            convert (((hasDerivAt_id' x).fun_sub (hasDerivAt_const x b)).fun_pow 2).fun_div
              (hasDerivAt_const x b) hb.ne' using 1
            field_simp [hb.ne']; ring)
          (fun x _ ↦ by
            convert ((hasDerivAt_const x (2 : ℝ)).fun_mul
              ((hasDerivAt_id' x).fun_sub (hasDerivAt_const x b))).fun_div
              (hasDerivAt_const x b) hb.ne' using 1
            field_simp [hb.ne']; ring)
          (fun _ _ ↦ by positivity)
      exact (hconv.subset Set.Ioc_subset_Icc_self (convex_Ioc 0 b)).congr fun a ha ↦
        (dReal_eq_on_Ioi (fun _ _ hx hy ↦ genDiv_weightedQuadratic hx.le hy) ha.1 hb).symm
    · intro b hb _
      have hconv : ConvexOn ℝ (Set.Icc 0 b) (fun a ↦ (a - b) ^ 2 / b) :=
        convexOn_Icc_of_hasDeriv (f' := fun x ↦ 2 * (x - b) / b) (f'' := fun _ ↦ 2 / b) hb
          (((continuousOn_id.sub continuousOn_const).pow 2).div_const b)
          (fun x _ ↦ by
            convert (((hasDerivAt_id' x).fun_sub (hasDerivAt_const x b)).fun_pow 2).fun_div
              (hasDerivAt_const x b) hb.ne' using 1
            field_simp [hb.ne']; ring)
          (fun x _ ↦ by
            convert ((hasDerivAt_const x (2 : ℝ)).fun_mul
              ((hasDerivAt_id' x).fun_sub (hasDerivAt_const x b))).fun_div
              (hasDerivAt_const x b) hb.ne' using 1
            field_simp [hb.ne']; ring)
          (fun _ _ ↦ by positivity)
      exact hconv.congr fun a ha ↦ by
        rw [dReal_def, genDiv_weightedQuadratic ha.1 hb, WithTop.untopD_coe]

/-- Every scalar divergence generator `genDiv k` satisfies the second-order differential
inequality `GeneratorDiffIneq`. -/
theorem generatorDiffIneq_genDiv (k : DivergenceKind) :
    GeneratorDiffIneq (genDiv k) := by
  cases k
  · refine ⟨?_, fun a b ha hab ↦ ?_⟩
    · have hc : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦
          (1 / 2 : ℝ) * (p.1 / p.2 - 1 - Real.log (p.1 / p.2))) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
        contDiffOn_const.mul
          (((contDiffOn_fst.div contDiffOn_snd fun _ (h : _ ∈ Set.Ioi 0 ×ˢ Set.Ioi 0) ↦
            h.2.ne').sub contDiffOn_const).sub
            ((contDiffOn_fst.div contDiffOn_snd fun _ (h : _ ∈ Set.Ioi 0 ×ˢ Set.Ioi 0) ↦
              h.2.ne').log fun _ (h : _ ∈ Set.Ioi 0 ×ˢ Set.Ioi 0) ↦ (div_pos h.1 h.2).ne'))
      exact hc.congr fun q hq ↦ dReal_eq_on_Ioi (fun _ _ hx hy ↦ genDiv_kl hx hy) hq.1 hq.2
    · have hfab : ∀ x y : ℝ, 0 < x → 0 < y →
          HasDerivAt (fun z ↦ (1 / 2 : ℝ) * (1 / z - 1 / x)) ((1 / 2 : ℝ) * (-1 / y ^ 2)) y :=
        fun x y _ hy ↦ by
          have hinv : HasDerivAt (fun z : ℝ ↦ 1 / z) (-1 / y ^ 2) y := by
            convert (hasDerivAt_const y (1 : ℝ)).fun_div (hasDerivAt_id' y) hy.ne' using 1
            ring
          convert (hasDerivAt_const y (1 / 2 : ℝ)).fun_mul
            (hinv.fun_sub (hasDerivAt_const y (1 / x))) using 1
          ring
      have hb : 0 < b := ha.trans hab
      rw [dReal_deriv_eq_of_Ioi (fun _ _ hx hy ↦ genDiv_kl hx hy)
          (fun _ _ hx hy ↦ kl_hasDeriv_fst hx hy) ha hb,
        dReal_deriv2_aa_eq_of_Ioi (fun _ _ hx hy ↦ genDiv_kl hx hy)
          (fun _ _ hx hy ↦ kl_hasDeriv_fst hx hy) (fun _ _ hx _ ↦ kl_hasDeriv2_fst hx) ha hb,
        dReal_deriv2_ab_eq_of_Ioi (fun _ _ hx hy ↦ genDiv_kl hx hy)
          (fun _ _ hx hy ↦ kl_hasDeriv_fst hx hy) hfab ha hb]
      have hdiff : a * ((1 / 2 : ℝ) * (1 / a ^ 2)) + b * ((1 / 2 : ℝ) * (-1 / b ^ 2)) -
          (1 / 2 : ℝ) * (1 / b - 1 / a) = 1 / a - 1 / b := by
        field_simp [ha.ne', hb.ne']; ring
      have hpos : 0 < 1 / a - 1 / b := sub_pos.mpr ((one_div_lt_one_div hb ha).mpr hab)
      linarith
  · refine ⟨?_, fun a b ha hab ↦ ?_⟩
    · have hc : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ p.1 + p.2 - 2 * Real.sqrt (p.1 * p.2))
          (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
        (contDiffOn_fst.add contDiffOn_snd).sub
          (contDiffOn_const.mul ((contDiffOn_fst.mul contDiffOn_snd).sqrt
            fun _ (h : _ ∈ Set.Ioi 0 ×ˢ Set.Ioi 0) ↦ (mul_pos h.1 h.2).ne'))
      exact hc.congr fun q hq ↦
        dReal_eq_on_Ioi (fun _ _ hx hy ↦ genDiv_wasserstein hx.le hy.le) hq.1 hq.2
    · have hfab : ∀ x y : ℝ, 0 < x → 0 < y →
          HasDerivAt (fun z ↦ 1 - Real.sqrt z / Real.sqrt x)
            (-1 / (2 * Real.sqrt x * Real.sqrt y)) y :=
        fun x y hx hy ↦ by
          have hsq : HasDerivAt (fun z : ℝ ↦ Real.sqrt z / Real.sqrt x)
              (1 / (2 * Real.sqrt x * Real.sqrt y)) y := by
            convert (Real.hasDerivAt_sqrt hy.ne').fun_div
              (hasDerivAt_const y (Real.sqrt x)) (Real.sqrt_pos.mpr hx).ne' using 1
            field_simp [(Real.sqrt_pos.mpr hx).ne', (Real.sqrt_pos.mpr hy).ne']; ring
          convert (hasDerivAt_const y (1 : ℝ)).fun_sub hsq using 1
          ring
      have hb : 0 < b := ha.trans hab
      rw [dReal_deriv_eq_of_Ioi (fun _ _ hx hy ↦ genDiv_wasserstein hx.le hy.le)
          (fun _ _ hx hy ↦ wass_hasDeriv_fst hx hy) ha hb,
        dReal_deriv2_aa_eq_of_Ioi (fun _ _ hx hy ↦ genDiv_wasserstein hx.le hy.le)
          (fun _ _ hx hy ↦ wass_hasDeriv_fst hx hy) (fun _ _ hx _ ↦ wass_hasDeriv2_fst hx) ha hb,
        dReal_deriv2_ab_eq_of_Ioi (fun _ _ hx hy ↦ genDiv_wasserstein hx.le hy.le)
          (fun _ _ hx hy ↦ wass_hasDeriv_fst hx hy) hfab ha hb]
      have hsq_b : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
      have hdiff : a * (Real.sqrt b / (2 * a * Real.sqrt a)) +
            b * (-1 / (2 * Real.sqrt a * Real.sqrt b)) - (1 - Real.sqrt b / Real.sqrt a) =
          Real.sqrt b / Real.sqrt a - 1 := by
        calc a * (Real.sqrt b / (2 * a * Real.sqrt a)) +
              b * (-1 / (2 * Real.sqrt a * Real.sqrt b)) - (1 - Real.sqrt b / Real.sqrt a)
            = a * (Real.sqrt b / (2 * a * Real.sqrt a)) +
              (Real.sqrt b ^ 2) * (-1 / (2 * Real.sqrt a * Real.sqrt b)) -
              (1 - Real.sqrt b / Real.sqrt a) := by rw [hsq_b]
          _ = Real.sqrt b / Real.sqrt a - 1 := by
              field_simp [ha.ne', (Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hb).ne']; ring
      have hpos : 0 < Real.sqrt b / Real.sqrt a - 1 :=
        sub_pos.mpr ((one_lt_div (Real.sqrt_pos.mpr ha)).mpr (Real.sqrt_lt_sqrt ha.le hab))
      linarith
  · refine ⟨?_, fun a b ha hab ↦ ?_⟩
    · have hc : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ Real.log (p.1 / p.2) ^ 2)
          (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
        ((contDiffOn_fst.div contDiffOn_snd fun _ (h : _ ∈ Set.Ioi 0 ×ˢ Set.Ioi 0) ↦
          h.2.ne').log fun _ (h : _ ∈ Set.Ioi 0 ×ˢ Set.Ioi 0) ↦ (div_pos h.1 h.2).ne').pow 2
      exact hc.congr fun q hq ↦
        dReal_eq_on_Ioi (fun _ _ hx hy ↦ genDiv_fisherRao hx hy) hq.1 hq.2
    · have hfab : ∀ x y : ℝ, 0 < x → 0 < y →
          HasDerivAt (fun z ↦ 2 * Real.log (x / z) / x) (-2 / (x * y)) y :=
        fun x y hx hy ↦ by
          have hdiv : HasDerivAt (fun z : ℝ ↦ x / z) (-x / y ^ 2) y := by
            convert (hasDerivAt_const y x).fun_div (hasDerivAt_id' y) hy.ne' using 1
            ring
          have hlog : HasDerivAt (fun z : ℝ ↦ Real.log (x / z)) (-1 / y) y := by
            convert hdiv.log (div_pos hx hy).ne' using 1
            field_simp [hx.ne', hy.ne']
          convert ((hasDerivAt_const y (2 : ℝ)).fun_mul hlog).fun_div
            (hasDerivAt_const y x) hx.ne' using 1
          field_simp [hx.ne', hy.ne']; ring
      have hb : 0 < b := ha.trans hab
      rw [dReal_deriv_eq_of_Ioi (fun _ _ hx hy ↦ genDiv_fisherRao hx hy)
          (fun _ _ hx hy ↦ fr_hasDeriv_fst hx hy) ha hb,
        dReal_deriv2_aa_eq_of_Ioi (fun _ _ hx hy ↦ genDiv_fisherRao hx hy)
          (fun _ _ hx hy ↦ fr_hasDeriv_fst hx hy)
          (fun _ _ hx hy ↦ fr_hasDeriv2_fst hx hy) ha hb,
        dReal_deriv2_ab_eq_of_Ioi (fun _ _ hx hy ↦ genDiv_fisherRao hx hy)
          (fun _ _ hx hy ↦ fr_hasDeriv_fst hx hy) hfab ha hb]
      have hdiff : a * (2 * (1 - Real.log (a / b)) / a ^ 2) + b * (-2 / (a * b)) -
          2 * Real.log (a / b) / a = -4 * Real.log (a / b) / a := by
        field_simp [ha.ne', hb.ne']; ring
      have hlog_neg : Real.log (a / b) < 0 := Real.log_neg (div_pos ha hb) ((div_lt_one hb).mpr hab)
      have hpos : 0 < -4 * Real.log (a / b) / a := div_pos (by linarith) ha
      linarith
  · refine ⟨?_, fun a b ha hab ↦ ?_⟩
    · have hc : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦
          (1 / 2 : ℝ) * (p.2 / p.1 - 1 - Real.log (p.2 / p.1))) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
        contDiffOn_const.mul
          (((contDiffOn_snd.div contDiffOn_fst fun _ (h : _ ∈ Set.Ioi 0 ×ˢ Set.Ioi 0) ↦
            h.1.ne').sub contDiffOn_const).sub
            ((contDiffOn_snd.div contDiffOn_fst fun _ (h : _ ∈ Set.Ioi 0 ×ˢ Set.Ioi 0) ↦
              h.1.ne').log fun _ (h : _ ∈ Set.Ioi 0 ×ˢ Set.Ioi 0) ↦ (div_pos h.2 h.1).ne'))
      exact hc.congr fun q hq ↦
        dReal_eq_on_Ioi (fun _ _ hx hy ↦ genDiv_inverseStein hx hy) hq.1 hq.2
    · have hfab : ∀ x y : ℝ, 0 < x → 0 < y →
          HasDerivAt (fun z ↦ (1 / 2 : ℝ) * (-z / x ^ 2 + 1 / x)) (-1 / (2 * x ^ 2)) y :=
        fun x y hx _ ↦ by
          have hdiv : HasDerivAt (fun z : ℝ ↦ -z / x ^ 2) (-1 / x ^ 2) y := by
            convert (hasDerivAt_id' y).neg.fun_div (hasDerivAt_const y (x ^ 2))
              (pow_ne_zero 2 hx.ne') using 1
            field_simp [hx.ne']; ring
          convert (hasDerivAt_const y (1 / 2 : ℝ)).fun_mul
            (hdiv.fun_add (hasDerivAt_const y (1 / x))) using 1
          ring
      have hb : 0 < b := ha.trans hab
      rw [dReal_deriv_eq_of_Ioi (fun _ _ hx hy ↦ genDiv_inverseStein hx hy)
          (fun _ _ hx hy ↦ is_hasDeriv_fst hx hy) ha hb,
        dReal_deriv2_aa_eq_of_Ioi (fun _ _ hx hy ↦ genDiv_inverseStein hx hy)
          (fun _ _ hx hy ↦ is_hasDeriv_fst hx hy) (fun _ _ hx _ ↦ is_hasDeriv2_fst hx) ha hb,
        dReal_deriv2_ab_eq_of_Ioi (fun _ _ hx hy ↦ genDiv_inverseStein hx hy)
          (fun _ _ hx hy ↦ is_hasDeriv_fst hx hy) hfab ha hb]
      have hdiff : a * ((2 * b - a) / (2 * a ^ 3)) + b * (-1 / (2 * a ^ 2)) -
          (1 / 2 : ℝ) * (-b / a ^ 2 + 1 / a) = (b - a) / a ^ 2 := by
        field_simp [ha.ne']; ring
      have hpos : 0 < (b - a) / a ^ 2 := div_pos (sub_pos.mpr hab) (sq_pos_of_pos ha)
      linarith
  · refine ⟨?_, fun a b ha hab ↦ ?_⟩
    · have hc : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦
          (1 / 2 : ℝ) * (p.2 / p.1 + p.1 / p.2 - 2)) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
        contDiffOn_const.mul
          (((contDiffOn_snd.div contDiffOn_fst fun _ (h : _ ∈ Set.Ioi 0 ×ˢ Set.Ioi 0) ↦
            h.1.ne').add
            (contDiffOn_fst.div contDiffOn_snd fun _ (h : _ ∈ Set.Ioi 0 ×ˢ Set.Ioi 0) ↦
              h.2.ne')).sub contDiffOn_const)
      exact hc.congr fun q hq ↦
        dReal_eq_on_Ioi (fun _ _ hx hy ↦ genDiv_symmStein hx hy) hq.1 hq.2
    · have hfab : ∀ x y : ℝ, 0 < x → 0 < y →
          HasDerivAt (fun z ↦ (1 / 2 : ℝ) * (-z / x ^ 2 + 1 / z))
            (-1 / (2 * x ^ 2) - 1 / (2 * y ^ 2)) y :=
        fun x y hx hy ↦ by
          have h1 : HasDerivAt (fun z : ℝ ↦ -z / x ^ 2) (-1 / x ^ 2) y := by
            convert (hasDerivAt_id' y).neg.fun_div (hasDerivAt_const y (x ^ 2))
              (pow_ne_zero 2 hx.ne') using 1
            field_simp [hx.ne']; ring
          have h2 : HasDerivAt (fun z : ℝ ↦ 1 / z) (-1 / y ^ 2) y := by
            convert (hasDerivAt_const y (1 : ℝ)).fun_div (hasDerivAt_id' y) hy.ne' using 1
            ring
          convert (hasDerivAt_const y (1 / 2 : ℝ)).fun_mul (h1.fun_add h2) using 1
          ring
      have hb : 0 < b := ha.trans hab
      rw [dReal_deriv_eq_of_Ioi (fun _ _ hx hy ↦ genDiv_symmStein hx hy)
          (fun _ _ hx hy ↦ ss_hasDeriv_fst hx hy) ha hb,
        dReal_deriv2_aa_eq_of_Ioi (fun _ _ hx hy ↦ genDiv_symmStein hx hy)
          (fun _ _ hx hy ↦ ss_hasDeriv_fst hx hy) (fun _ _ hx _ ↦ ss_hasDeriv2_fst hx) ha hb,
        dReal_deriv2_ab_eq_of_Ioi (fun _ _ hx hy ↦ genDiv_symmStein hx hy)
          (fun _ _ hx hy ↦ ss_hasDeriv_fst hx hy) hfab ha hb]
      have hdiff : a * (b / a ^ 3) + b * (-1 / (2 * a ^ 2) - 1 / (2 * b ^ 2)) -
          (1 / 2 : ℝ) * (-b / a ^ 2 + 1 / b) = (b ^ 2 - a ^ 2) / (a ^ 2 * b) := by
        field_simp [ha.ne', hb.ne']; ring
      have hpos : 0 < (b ^ 2 - a ^ 2) / (a ^ 2 * b) :=
        div_pos (sub_pos.mpr (sq_lt_sq' (by linarith) hab)) (mul_pos (sq_pos_of_pos ha) hb)
      linarith
  · refine ⟨?_, fun a b ha hab ↦ ?_⟩
    · exact ((contDiffOn_fst.sub contDiffOn_snd).pow 2).congr fun q hq ↦
        dReal_eq_on_Ioi (fun _ _ hx hy ↦ genDiv_quadratic hx.le hy.le) hq.1 hq.2
    · have hf' : ∀ x y : ℝ, 0 < x → 0 < y → HasDerivAt (fun z ↦ (z - y) ^ 2) (2 * (x - y)) x :=
        fun x y _ _ ↦ by
          convert ((hasDerivAt_id' x).fun_sub (hasDerivAt_const x y)).fun_pow 2 using 1
          simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
      have hf'' : ∀ x y : ℝ, 0 < x → 0 < y → HasDerivAt (fun z ↦ 2 * (z - y)) 2 x :=
        fun x y _ _ ↦ by
          convert (hasDerivAt_const x (2 : ℝ)).fun_mul
            ((hasDerivAt_id' x).fun_sub (hasDerivAt_const x y)) using 1
          ring
      have hfab : ∀ x y : ℝ, 0 < x → 0 < y → HasDerivAt (fun z ↦ 2 * (x - z)) (-2) y :=
        fun x y _ _ ↦ by
          convert (hasDerivAt_const y (2 : ℝ)).fun_mul
            ((hasDerivAt_const y x).fun_sub (hasDerivAt_id' y)) using 1
          ring
      have hb : 0 < b := ha.trans hab
      rw [dReal_deriv_eq_of_Ioi (fun _ _ hx hy ↦ genDiv_quadratic hx.le hy.le) hf' ha hb,
        dReal_deriv2_aa_eq_of_Ioi (fun _ _ hx hy ↦ genDiv_quadratic hx.le hy.le) hf' hf'' ha hb,
        dReal_deriv2_ab_eq_of_Ioi (fun _ _ hx hy ↦ genDiv_quadratic hx.le hy.le) hf' hfab ha hb]
      linarith
  · refine ⟨?_, fun a b ha hab ↦ ?_⟩
    · have hc : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 / p.2)
          (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
        ((contDiffOn_fst.sub contDiffOn_snd).pow 2).div contDiffOn_snd
          fun _ (h : _ ∈ Set.Ioi 0 ×ˢ Set.Ioi 0) ↦ h.2.ne'
      exact hc.congr fun q hq ↦
        dReal_eq_on_Ioi (fun _ _ hx hy ↦ genDiv_weightedQuadratic hx.le hy) hq.1 hq.2
    · have hf' : ∀ x y : ℝ, 0 < x → 0 < y →
          HasDerivAt (fun z ↦ (z - y) ^ 2 / y) (2 * (x - y) / y) x := fun x y _ hy ↦ by
        convert (((hasDerivAt_id' x).fun_sub (hasDerivAt_const x y)).fun_pow 2).fun_div
          (hasDerivAt_const x y) hy.ne' using 1
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        field_simp [hy.ne']; ring
      have hf'' : ∀ x y : ℝ, 0 < x → 0 < y →
          HasDerivAt (fun z ↦ 2 * (z - y) / y) (2 / y) x := fun x y _ hy ↦ by
        convert ((hasDerivAt_const x (2 : ℝ)).fun_mul
          ((hasDerivAt_id' x).fun_sub (hasDerivAt_const x y))).fun_div
          (hasDerivAt_const x y) hy.ne' using 1
        field_simp [hy.ne']; ring
      have hfab : ∀ x y : ℝ, 0 < x → 0 < y →
          HasDerivAt (fun z ↦ 2 * (x - z) / z) (-2 * x / y ^ 2) y := fun x y _ hy ↦ by
        convert ((hasDerivAt_const y (2 : ℝ)).fun_mul
          ((hasDerivAt_const y x).fun_sub (hasDerivAt_id' y))).fun_div
          (hasDerivAt_id' y) hy.ne' using 1
        ring
      have hb : 0 < b := ha.trans hab
      rw [dReal_deriv_eq_of_Ioi (fun _ _ hx hy ↦ genDiv_weightedQuadratic hx.le hy) hf' ha hb,
        dReal_deriv2_aa_eq_of_Ioi
          (fun _ _ hx hy ↦ genDiv_weightedQuadratic hx.le hy) hf' hf'' ha hb,
        dReal_deriv2_ab_eq_of_Ioi
          (fun _ _ hx hy ↦ genDiv_weightedQuadratic hx.le hy) hf' hfab ha hb]
      have hdiff : a * (2 / b) + b * (-2 * a / b ^ 2) - 2 * (a - b) / b = 2 * (1 - a / b) := by
        field_simp [hb.ne']; ring
      have hpos : 0 < 2 * (1 - a / b) := mul_pos two_pos (sub_pos.mpr ((div_lt_one hb).mpr hab))
      linarith

/-- All seven divergences in `DivergenceKind` satisfy the minimax, spectral rearrangement,
generator convexity/smoothness, and second-order differential inequality assumptions. -/
theorem thm_verification (k : DivergenceKind) {p : ℕ}
    (Shat : Matrix (Fin p) (Fin p) ℝ) (ε : ℝ) :
    MinimaxProp (matrixDiv k) Shat ε ∧
      SpectralDivergence (matrixDiv (p := p) k) (genDiv k) ∧
      GeneratorConvexSmooth (genDiv k) ∧
      GeneratorDiffIneq (genDiv k) :=
  ⟨prop_minimax_assumption k Shat ε, spectralDivergence_matrixDiv k,
    generatorConvexSmooth_genDiv k, generatorDiffIneq_genDiv k⟩

end

end Papers.arxiv_2405_20124
