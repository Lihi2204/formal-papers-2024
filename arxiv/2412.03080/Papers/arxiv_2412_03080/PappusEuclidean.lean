module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yunhi Cho and Hyounggyu Choi, "Uniqueness of non-Euclidean Mass Center System and Generalized
Pappus' Centroid Theorems in Three Geometries", arXiv:2412.03080 (v1),
https://arxiv.org/abs/2412.03080. Original paper copyright (c) 2024 Yunhi Cho and Hyounggyu Choi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2412_03080/README.md.
-/

public import Papers.arxiv_2412_03080.PappusEuclideanSolid

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Euclidean Pappus' Centroid Theorem and Unified Three-Geometry Theorem

Euclidean Pappus' centroid theorem (`totalMass_solid_eq_intervalIntegral` and
`totalMass_solid_eq_curveTotalMass`) proved via Fubini integration and change of variables on
`EuclideanPappusSolid`, together with the unified three-geometry inductive `PappusSolid` and
Theorem 5 across $\mathbb{E}^{m+1}, \mathbb{S}^{m+1}, \mathbb{H}^{m+1}$
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_03080.EuclideanPappusSolid`:
  `exists_lipschitz_and_bound_c_F`, `totalMass_solid_eq_intervalIntegral`,
  `totalMass_solid_eq_intervalIntegral_cos_slantAngleAt`,
  `totalMass_solid_eq_curveTotalMass`: Lipschitz/boundedness bounds for `(P.c, P.F)` and
  Euclidean Pappus' centroid theorem.
* `Papers.arxiv_2412_03080.PappusSolid`,
  `Papers.arxiv_2412_03080.PappusSolid.totalMass_solid_eq_curveTotalMass`,
  `Papers.arxiv_2412_03080.PappusSolid.totalMass_solid_eq_intervalIntegral`,
  `Papers.arxiv_2412_03080.PappusSolid.totalMass_solid_eq_intervalIntegral_cos_slantAngleAt`:
  unified three-geometry Pappus solid and Theorem 5.

## Source correspondence

* `Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`, Subsection
  5.1 (`\label{pappus}`, lines 1543–1585) and Subsection 5.3
  (lines 2255–2277).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2412_03080

open Bornology Filter Function Matrix MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Euclidean Pappus' Centroid Theorem -/

namespace EuclideanPappusSolid

variable {m : ℕ} (P : EuclideanPappusSolid m)

/-- Interior differentiability `HasDerivAt` of `fun s ↦ (P.c s).val` on `(a, b)`. -/
theorem hasDerivAt_c {t : ℝ} (ht : t ∈ Ioo P.a P.b) :
    HasDerivAt (fun s ↦ (P.c s).val) (P.cDeriv t) t :=
  (P.hc_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
/-- Interior differentiability `HasDerivAt` of every entry of `P.F` on `(a, b)`. -/
theorem hasDerivAt_F {t : ℝ} (ht : t ∈ Ioo P.a P.b) (i j : Fin (m + 2)) :
    HasDerivAt (fun s ↦ P.F s i j) (P.FDeriv t i j) t :=
  (P.hF_deriv t (Ioo_subset_Icc_self ht) i j).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
/-- Vanishing of the last column of `P.FDeriv t` on `(a, b)`. -/
theorem colVec_FDeriv_last_eq_zero {t : ℝ} (ht : t ∈ Ioo P.a P.b) :
    colVec (P.FDeriv t) (Fin.last (m + 1)) = 0 := by
  ext i
  have hconst : HasDerivAt (fun s ↦ P.F s i (Fin.last (m + 1))) 0 t := by
    refine (hasDerivAt_const t (eucLastBasis m i)).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    simpa only [colVec_apply] using congrArg (fun v : Ambient (m + 1) ↦ v i) (P.hF_last s hs)
  rw [colVec_apply]; change P.FDeriv t i (Fin.last (m + 1)) = 0
  exact (P.hasDerivAt_F ht i (Fin.last (m + 1))).unique hconst
/-- Skew-symmetry $(\Lambda_t)^T = -\Lambda_t$ of `P.frameConn t` on `(a, b)`. -/
theorem transpose_frameConn {t : ℝ} (ht : t ∈ Ioo P.a P.b) :
    (P.frameConn t)ᵀ = -P.frameConn t := by
  rw [P.frameConn_def]
  exact transpose_frameConnMatrix ht (isOpen_Ioo.uniqueDiffWithinAt ht)
    (fun s hs ↦ P.hF_orth s (Ioo_subset_Icc_self hs))
    (fun i j ↦ (P.hF_deriv t (Ioo_subset_Icc_self ht) i j).mono Ioo_subset_Icc_self)
/-- Lipschitz constants on $[a, b]$ for `P.c` and the entries of `P.F`, plus a uniform entrywise
bound on `P.F` along $[a, b]$. -/
theorem exists_lipschitz_and_bound_c_F :
    ∃ (K_c K_F B_F : ℝ≥0),
      LipschitzOnWith K_c (fun s ↦ (P.c s).val) (Icc P.a P.b) ∧
      (∀ i k, LipschitzOnWith K_F (fun s ↦ P.F s i k) (Icc P.a P.b)) ∧
      (∀ t ∈ Icc P.a P.b, ∀ i k, ‖P.F t i k‖ ≤ B_F) := by
  obtain ⟨Mc', hMc'⟩ := isCompact_Icc.exists_bound_of_continuousOn P.hcDeriv_cont
  have hcF' : ContinuousOn (fun t (p : Fin (m + 2) × Fin (m + 2)) ↦ P.FDeriv t p.1 p.2)
      (Icc P.a P.b) := continuousOn_pi.mpr fun p ↦ ((continuous_apply p.2).comp (continuous_apply
    p.1 : Continuous fun M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ ↦ M p.1)).comp_continuousOn
      P.hFDeriv_cont
  obtain ⟨MF', hMF'⟩ := isCompact_Icc.exists_bound_of_continuousOn hcF'
  obtain ⟨MF, hMF⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := fun t
      (p : Fin (m + 2) × Fin (m + 2)) ↦ P.F t p.1 p.2) <|
    continuousOn_pi.mpr fun p t ht ↦ (P.hF_deriv t ht p.1 p.2).continuousWithinAt
  refine ⟨Real.toNNReal Mc', Real.toNNReal MF', Real.toNNReal MF, ?_, fun i k ↦
    (convex_Icc P.a P.b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t ht ↦ P.hF_deriv t ht i k) fun t ht ↦ ?_, fun t ht i k ↦ ?_⟩
  · exact (convex_Icc P.a P.b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le P.hc_deriv
      fun t ht ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
        exact (hMc' t ht).trans (le_max_left _ _)
  · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
    exact ((norm_le_pi_norm (fun p : Fin (m + 2) × Fin (m + 2) ↦ P.FDeriv t p.1 p.2)
      (i, k)).trans (hMF' t ht)).trans (le_max_left _ _)
  · rw [Real.coe_toNNReal']
    exact ((norm_le_pi_norm (fun p : Fin (m + 2) × Fin (m + 2) ↦ P.F t p.1 p.2)
      (i, k)).trans (hMF t ht)).trans (le_max_left _ _)
private lemma volume_coord_zero_eq_zero_euc {k : ℕ} (c₀ : ℝ) :
    volume {u : Fin (k + 1) → ℝ | u 0 = c₀} = 0 := by
  let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
  have hmp := MeasurePreserving.symm e0 (volume_preserving_piFinSuccAbove _ 0)
  rw [← hmp.measure_preimage_equiv, show e0.symm ⁻¹' {u | u 0 = c₀} = {c₀} ×ˢ univ by
    ext ⟨t, φ⟩; simp [e0], Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton,
    zero_mul]
private lemma hausdorffMeasure_pappusParam_eq_zero_of_null {Z : Set (Fin (m + 1) → ℝ)}
    (hZ : volume (P.solidDomain ∩ Z) = 0) :
    μHE[m + 1] (P.pappusParam '' (P.solidDomain ∩ Z)) = 0 := by
  obtain ⟨K_c, K_F, B_F, hKc, hKF, hBF⟩ := P.exists_lipschitz_and_bound_c_F
  let e : (Fin (m + 2) → ℝ) →L[ℝ] Ambient (m + 1) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 2) ↦ ℝ)).symm.toContinuousLinearMap
  let τ (u : Fin (m + 1) → ℝ) : Fin m → ℝ := fun j ↦ u j.succ
  rw [show P.pappusParam '' (P.solidDomain ∩ Z) =
      ⋃ N : ℕ, P.pappusParam '' ((P.solidDomain ∩ Z) ∩ Metric.closedBall 0 N) by
    ext x; simp only [mem_image, mem_iUnion, mem_inter_iff, mem_closedBall_zero_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, rfl⟩; obtain ⟨N, hN⟩ := exists_nat_ge ‖u‖; exact ⟨N, u, ⟨hu, hN⟩, rfl⟩
    · rintro ⟨_, u, ⟨hu, _⟩, rfl⟩; exact ⟨u, hu, rfl⟩]
  refine measure_iUnion_null fun N ↦ ?_
  let S_N : Set (Fin (m + 1) → ℝ) := {u | u 0 ∈ Icc P.a P.b ∧ ‖τ u‖ ≤ N}
  let g (u : Fin (m + 1) → ℝ) : Fin (m + 2) → ℝ := eucLeafCoordVec (τ u)
  let B_s : ℝ≥0 := ⟨N, Nat.cast_nonneg N⟩
  have hg_bd : ∀ u ∈ S_N, ∀ k, ‖g u k‖ ≤ B_s := fun u hu k ↦
    Fin.cases (by simp [g]) (Fin.lastCases (by
        rw [Fin.succ_last]; simp only [g, eucLeafCoordVec_last, norm_zero]; exact B_s.2)
      fun a ↦ by simp only [g, eucLeafCoordVec_castSucc_succ]
                 exact (norm_le_pi_norm (τ u) a).trans hu.2) k
  have hg_lip : ∀ u ∈ S_N, ∀ v ∈ S_N, ∀ k, ‖g u k - g v k‖ ≤ 1 * dist u v :=
    fun u _ v _ k ↦ Fin.cases (by
        simp only [g, eucLeafCoordVec_zero, sub_self, norm_zero]; positivity)
      (Fin.lastCases (by
        rw [Fin.succ_last]; simp only [g, eucLeafCoordVec_last, sub_self, norm_zero]; positivity)
      fun a ↦ by simp only [g, eucLeafCoordVec_castSucc_succ, one_mul]
                 exact dist_le_pi_dist u v a.succ) k
  let C_raw : ℝ≥0 := (m + 2 : ℝ≥0) * (B_F * 1 + K_F * B_s)
  have hraw_lip : LipschitzOnWith C_raw (fun u ↦ P.F (u 0) *ᵥ g u) S_N :=
    LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦
      dist_pi_le_iff (by positivity) |>.mpr fun i ↦ by
        have hF_uv (k) : ‖P.F (u 0) i k - P.F (v 0) i k‖ ≤ K_F * dist u v := by
          rw [← dist_eq_norm]; exact ((hKF i k).dist_le_mul _ hu.1 _ hv.1).trans
            (mul_le_mul_of_nonneg_left (dist_le_pi_dist u v 0) K_F.2)
        calc dist ((P.F (u 0) *ᵥ g u) i) ((P.F (v 0) *ᵥ g v) i)
            = ‖∑ k : Fin (m + 2), (P.F (u 0) i k * g u k - P.F (v 0) i k * g v k)‖ := by
              rw [dist_eq_norm]; simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
          _ ≤ ∑ _k : Fin (m + 2), ((B_F : ℝ) * (1 * dist u v) + (K_F * dist u v) * B_s) :=
              (norm_sum_le _ _).trans <| Finset.sum_le_sum fun k _ ↦ by
                rw [show P.F (u 0) i k * g u k - P.F (v 0) i k * g v k = P.F (u 0) i k *
                  (g u k - g v k) + (P.F (u 0) i k - P.F (v 0) i k) * g v k by ring]
                refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
                · rw [norm_mul]; exact mul_le_mul (hBF _ hu.1 i k) (hg_lip u hu v hv k)
                    (norm_nonneg _) B_F.2
                · rw [norm_mul]; exact mul_le_mul (hF_uv k) (hg_bd v hv k) (norm_nonneg _)
                    (by positivity)
          _ = (C_raw : ℝ) * dist u v := by
              simp [C_raw, Finset.sum_const, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast]
              ring
  have hc_lip : LipschitzOnWith K_c (fun u : Fin (m + 1) → ℝ ↦ (P.c (u 0)).val) S_N :=
    LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦
      ((hKc).dist_le_mul _ hu.1 _ hv.1).trans
        (mul_le_mul_of_nonneg_left (dist_le_pi_dist u v 0) K_c.2)
  have heq_val (u) (hu : u ∈ S_N) :
      (P.pappusParam u).val = (P.c (u 0)).val + e (P.F (u 0) *ᵥ g u) := by
    rw [P.pappusParam_def, eucPappusSolidParam_def, val_eucLeafParam_of_isJOrthonormal (P.c (u 0))
      (P.hF_orth (u 0) hu.1) (P.hF_last (u 0) hu.1), eucLeafAmbientParam_def]; rfl
  have hval_lip : LipschitzOnWith (K_c + ‖e‖₊ * C_raw) (fun u ↦ (P.pappusParam u).val) S_N :=
    fun u hu v hv ↦ by
      dsimp only; rw [heq_val u hu, heq_val v hv]
      exact (hc_lip.add ((ContinuousLinearMap.lipschitzWith e).comp_lipschitzOnWith hraw_lip))
        hu hv
  have hsub : (P.solidDomain ∩ Z) ∩ Metric.closedBall 0 N ⊆ S_N := fun u ⟨⟨huD, _⟩, huB⟩ ↦ by
    rw [solidDomain_def] at huD
    exact ⟨huD.1, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg N) |>.mpr fun j ↦
      (norm_le_pi_norm u j.succ).trans (mem_closedBall_zero_iff.mp huB)⟩
  exact euclideanHausdorffMeasure_image_modelSpace_eq_zero_of_lipschitzOnWith hval_lip hsub
    (measure_mono_null inter_subset_left hZ)
private lemma solid_fubini_core :
    IntervalIntegrable (fun t ↦ manifoldCenteredMass .euclidean m (P.leaf t) P.ρ
      (P.rho_nonneg_leaf t) * P.cosSlant t) volume P.a P.b ∧
    manifoldTotalMass .euclidean (m + 1) P.solid P.ρ = ∫ t in P.a..P.b,
      manifoldCenteredMass .euclidean m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) * P.cosSlant t := by
  let τ (u : Fin (m + 1) → ℝ) : Fin m → ℝ := fun i ↦ u i.succ
  let Ω_int : Set (Fin (m + 1) → ℝ) := {u | u 0 ∈ Ioo P.a P.b ∧ τ u ∈ P.D (u 0)}
  let Z_tot : Set (Fin (m + 1) → ℝ) := P.Z_solid ∪ ({u | u 0 = P.a} ∪ {u | u 0 = P.b})
  have hZ_tot_meas : MeasurableSet Z_tot := P.hZ_solid_meas.union
    (((isClosed_eq (continuous_apply 0) continuous_const).union
      (isClosed_eq (continuous_apply 0) continuous_const)).measurableSet)
  have hZ_tot_vol : volume (P.solidDomain ∩ Z_tot) = 0 := by
    rw [inter_union_distrib_left]
    refine measure_union_null ?_ (measure_mono_null
      inter_subset_right (measure_union_null (volume_coord_zero_eq_zero_euc P.a)
        (volume_coord_zero_eq_zero_euc P.b)))
    rw [P.solidDomain_def]; exact P.hZ_solid_vol
  have hZ_tot_img := P.hausdorffMeasure_pappusParam_eq_zero_of_null hZ_tot_vol
  have hsdiff_eq : P.solidDomain \ Z_tot = Ω_int \ P.Z_solid := by
    ext u; simp only [solidDomain_def, Ω_int, Z_tot, Set.mem_sdiff, mem_union, mem_Icc, mem_Ioo]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨h1, h2⟩, hD⟩, hn⟩
      exact ⟨⟨⟨lt_of_le_of_ne h1 (Ne.symm fun h ↦ hn (Or.inr (Or.inl h))),
        lt_of_le_of_ne h2 fun h ↦ hn (Or.inr (Or.inr h))⟩, hD⟩, fun hZ ↦ hn (Or.inl hZ)⟩
    · rintro ⟨⟨⟨h1, h2⟩, hD⟩, hnZ⟩
      exact ⟨⟨⟨h1.le, h2.le⟩, hD⟩, by rintro (hZ | ha | hb); exacts [hnZ hZ, h1.ne' ha, h2.ne hb]⟩
  have hev_at (u) (hu : u ∈ Ω_int) :
      (fun v ↦ (P.pappusParam v).val) =ᶠ[𝓝 u] eucPappusAmbientParam P.c P.F := by
    filter_upwards [(continuous_apply 0).continuousAt.preimage_mem_nhds
      (Icc_mem_nhds hu.1.1 hu.1.2)] with v hv
    rw [P.pappusParam_def, eucPappusSolidParam_def,
      val_eucLeafParam_of_isJOrthonormal (P.c (v 0)) (P.hF_orth (v 0) hv) (P.hF_last (v 0) hv),
      eucPappusAmbientParam_def]
  have hd_solid : ∀ u ∈ P.solidDomain \ Z_tot,
      DifferentiableAt ℝ (fun v ↦ (P.pappusParam v).val) u := fun u hu ↦ by
    rw [hsdiff_eq] at hu; exact (hev_at u hu.1).differentiableAt_iff.mpr (Fin.cons_self_tail u ▸
      differentiableAt_eucPappusAmbientParam (P.hasDerivAt_c hu.1.1).differentiableAt
        (fun i k ↦ (P.hasDerivAt_F hu.1.1 i k).differentiableAt) _)
  have hinj_d_solid : ∀ u ∈ P.solidDomain \ Z_tot,
      Injective (fderiv ℝ (fun v ↦ (P.pappusParam v).val) u) := fun u hu ↦ by
    rw [hsdiff_eq] at hu; rw [(hev_at u hu.1).fderiv_eq]; exact P.hsolid_reg u hu
  have hinj_solid : InjOn P.pappusParam (P.solidDomain \ Z_tot) := by
    rw [hsdiff_eq, show P.pappusParam = eucPappusSolidParam P.c P.F from funext P.pappusParam_def]
    exact P.hsolid_inj
  have hΩ_meas' : MeasurableSet P.solidDomain := by
    rw [P.solidDomain_def]; exact P.hΩ_meas
  have hρ_img_int : IntegrableOn P.ρ (P.pappusParam '' P.solidDomain) μHE[m + 1] := by
    rw [← P.solid_eq_image_solidDomain, P.solid_def, iUnion₂_congr fun t _ ↦ by
      rw [show P.leafParam t = eucLeafParam (P.c t) (P.F t) from funext (P.leafParam_def t)]]
    exact P.hρ_solid_int
  have hpull_int := (integrableOn_image_modelSpace_iff_of_null_euc hΩ_meas' hZ_tot_meas hd_solid
    hinj_d_solid hinj_solid hZ_tot_vol hZ_tot_img P.ρ).mp hρ_img_int
  have hpull_eq := setIntegral_image_modelSpace_eq_of_null .euclidean hΩ_meas' hZ_tot_meas
    hd_solid hinj_d_solid hinj_solid hZ_tot_vol hZ_tot_img P.ρ
  let H_clean (u : Fin (m + 1) → ℝ) : ℝ :=
    P.ρ (P.leafParam (u 0) (τ u)) * |P.normalSpeed (u 0) (τ u)|
  have hdom_ae := ae_eq_sdiff_of_inter_null_euc hZ_tot_vol
  have hint_ae : (Ω_int : Set (Fin (m + 1) → ℝ)) =ᵐ[volume] Ω_int \ P.Z_solid := by
    refine ae_eq_sdiff_of_inter_null_euc (measure_mono_null ?_ P.hZ_solid_vol)
    exact fun u hu ↦ ⟨⟨Ioo_subset_Icc_self hu.1.1, hu.1.2⟩, hu.2⟩
  have hfun_eq : ∀ u ∈ P.solidDomain \ Z_tot,
      paramVolumeElem .euclidean (jacobianMatrix (fun v ↦ (P.pappusParam v).val) u) •
        P.ρ (P.pappusParam u) = H_clean u := fun u hu ↦ by
    rw [hsdiff_eq] at hu
    have hjac : jacobianMatrix (fun v ↦ (P.pappusParam v).val) u =
        jacobianMatrix (eucPappusAmbientParam P.c P.F) (Fin.cons (u 0) (τ u)) := by
      rw [show τ u = Fin.tail u from rfl, Fin.cons_self_tail u]
      exact jacobianMatrix_eq_of_eventuallyEq_euc (hev_at u hu.1)
    have ht0 := hu.1.1; have ht0_cc := Ioo_subset_Icc_self ht0
    have htrans := P.transpose_frameConn ht0
    rw [P.frameConn_def] at htrans
    rw [smul_eq_mul, hjac, paramVolumeElem_eucPappusAmbientParam_cons (P.hF_orth (u 0) ht0_cc)
      (P.hF_last (u 0) ht0_cc) htrans (P.hasDerivAt_c ht0)
      (P.ht_tan (u 0) ht0_cc) (fun i k ↦ P.hasDerivAt_F ht0 i k)
      (P.colVec_FDeriv_last_eq_zero ht0) (τ u), P.pappusParam_def, eucPappusSolidParam_def,
      ← P.leafParam_def, ← P.normalSpeed_eq_eucNormalSpeed]; ring
  have hΩ_int_meas : MeasurableSet Ω_int := by
    rw [show Ω_int = P.solidDomain ∩ {u | u 0 ∈ Ioo P.a P.b} by
      ext u; simp only [Ω_int, solidDomain_def, mem_inter_iff, mem_Ioo, mem_Icc]
      exact ⟨fun ⟨⟨ha, hb⟩, hD⟩ ↦ ⟨⟨⟨ha.le, hb.le⟩, hD⟩, ha, hb⟩,
        fun ⟨⟨_, hD⟩, ha, hb⟩ ↦ ⟨⟨ha, hb⟩, hD⟩⟩]
    exact hΩ_meas'.inter ((measurable_pi_apply 0) measurableSet_Ioo)
  have hH_int_Ω : IntegrableOn H_clean Ω_int volume :=
    (integrableOn_congr_set_ae (hsdiff_eq ▸ hint_ae.symm)).mp <|
      ((integrableOn_congr_set_ae hdom_ae).mp hpull_int).congr_fun hfun_eq
        (hΩ_meas'.diff hZ_tot_meas)
  have htot_eq_Ω : manifoldTotalMass .euclidean (m + 1) P.solid P.ρ =
      ∫ u in Ω_int, H_clean u := by
    rw [manifoldTotalMass_def, P.solid_eq_image_solidDomain, hpull_eq,
      setIntegral_congr_set hdom_ae, setIntegral_congr_fun (hΩ_meas'.diff hZ_tot_meas) hfun_eq,
      hsdiff_eq, ← setIntegral_congr_set hint_ae]
  let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  have hmp := MeasurePreserving.symm e0 (volume_preserving_piFinSuccAbove _ 0)
  let F_ind : ℝ × (Fin m → ℝ) → ℝ := (Ω_int.indicator H_clean) ∘ e0.symm
  have hF_ind_int : Integrable F_ind (volume.prod volume) :=
    (hmp.integrable_comp_emb e0.symm.measurableEmbedding).mpr
      ((integrable_indicator_iff hΩ_int_meas).mpr hH_int_Ω)
  let w (t : ℝ) : ℝ :=
    manifoldCenteredMass .euclidean m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) * P.cosSlant t
  have hslice : (fun t ↦ ∫ φ, F_ind (t, φ)) = (Ioo P.a P.b).indicator w := by
    ext t
    have hpt : (fun φ ↦ F_ind (t, φ)) = if t ∈ Ioo P.a P.b then
        (P.D t).indicator (fun φ ↦ P.ρ (P.leafParam t φ) * |P.normalSpeed t φ|) else 0 := by
      ext φ; simp only [F_ind, Function.comp_apply, e0,
        MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
      have hτ : τ (Fin.cons t φ) = φ := by ext i; simp [τ]
      have hmem : Fin.cons t φ ∈ Ω_int ↔ t ∈ Ioo P.a P.b ∧ φ ∈ P.D t := by simp [Ω_int, hτ]
      by_cases ht : t ∈ Ioo P.a P.b
      · by_cases hφ : φ ∈ P.D t
        · rw [indicator_of_mem (hmem.mpr ⟨ht, hφ⟩)]; simp [ht, hφ, H_clean, hτ]
        · rw [indicator_of_notMem (fun h ↦ hφ (hmem.mp h).2)]; simp [ht, hφ]
      · rw [indicator_of_notMem (fun h ↦ ht (hmem.mp h).1)]; simp [ht]
    rw [hpt]; by_cases ht : t ∈ Ioo P.a P.b
    · simp only [ht, ↓reduceIte, indicator_of_mem, w]
      rw [integral_indicator (P.measurableSet_D (Ioo_subset_Icc_self ht))]
      exact P.leaf_integral_abs_normalSpeed_eq ht
    · simp [ht]
  have hw_int_Ioo : IntegrableOn w (Ioo P.a P.b) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mp (hslice ▸ hF_ind_int.integral_prod_left)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le P.hab).mpr hw_int_Ioo, ?_⟩
  rw [htot_eq_Ω, ← integral_indicator hΩ_int_meas, ← hmp.integral_comp' (Ω_int.indicator H_clean)]
  change ∫ z : ℝ × (Fin m → ℝ), F_ind z ∂(volume.prod volume) = _
  rw [integral_prod F_ind hF_ind_int, hslice, integral_indicator measurableSet_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le P.hab]
/-- Interval integrability of $t \mapsto m_{\mathrm{cen}}(L_t, \rho) \cos \theta_t$ on $[a, b]$.
-/
theorem intervalIntegrable_centeredMass_mul_cosSlant : IntervalIntegrable (fun t ↦
    manifoldCenteredMass .euclidean m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) * P.cosSlant t)
    volume P.a P.b := P.solid_fubini_core.1
/-- **Euclidean Pappus' Centroid Theorem (interval-integral form)**:
$m_{\mathrm{tot}}(\mathcal{P}, \rho) = \int_a^b m_{\mathrm{cen}}(L_t, \rho) \cos\theta_t\,
\mathrm{d}t$. -/
theorem totalMass_solid_eq_intervalIntegral :
    manifoldTotalMass .euclidean (m + 1) P.solid P.ρ = ∫ t in P.a..P.b,
      manifoldCenteredMass .euclidean m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) * P.cosSlant t :=
  P.solid_fubini_core.2
/-- Interval-integral form of Euclidean Pappus' centroid theorem using
`Real.cos (P.slantAngleAt t)`. -/
theorem totalMass_solid_eq_intervalIntegral_cos_slantAngleAt :
    manifoldTotalMass .euclidean (m + 1) P.solid P.ρ = ∫ t in P.a..P.b,
      manifoldCenteredMass .euclidean m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) *
        Real.cos (P.slantAngleAt t) :=
  P.totalMass_solid_eq_intervalIntegral.trans <| intervalIntegral.integral_congr fun t ht ↦ by
    rw [P.cos_slantAngleAt (Set.uIcc_of_le P.hab ▸ ht)]
private lemma curve_area_core :
    IntegrableOn P.curveDensity (P.c '' Icc P.a P.b) μHE[1] ∧
    manifoldTotalMass .euclidean 1 (P.c '' Icc P.a P.b) P.curveDensity = ∫ t in P.a..P.b,
      manifoldCenteredMass .euclidean m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) * P.cosSlant t := by
  let r₁ (u : Fin 1 → ℝ) : ModelSpace .euclidean (m + 1) := P.c (u 0)
  let D₁ : Set (Fin 1 → ℝ) := {u | u 0 ∈ Icc P.a P.b}
  let Z₁ : Set (Fin 1 → ℝ) := {u | u 0 = P.a} ∪ {u | u 0 = P.b}
  have himg_D₁ : r₁ '' D₁ = P.c '' Icc P.a P.b := by
    ext x; exact ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨u 0, hu, rfl⟩,
      by rintro ⟨t, ht, rfl⟩; exact ⟨fun _ ↦ t, ht, rfl⟩⟩
  have hD₁_meas : MeasurableSet D₁ := (measurable_pi_apply 0) measurableSet_Icc
  have hZ₁_meas : MeasurableSet Z₁ := ((isClosed_eq (continuous_apply 0)
    continuous_const).union (isClosed_eq (continuous_apply 0) continuous_const)).measurableSet
  have hZ₁_vol : volume (D₁ ∩ Z₁) = 0 := measure_mono_null inter_subset_right
    (measure_union_null (volume_coord_zero_eq_zero_euc P.a) (volume_coord_zero_eq_zero_euc P.b))
  obtain ⟨K_c, _, _, hKc, _, _⟩ := P.exists_lipschitz_and_bound_c_F
  have hr₁_lip : LipschitzOnWith K_c (fun v ↦ (r₁ v).val) D₁ :=
    LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦
      (hKc.dist_le_mul _ hu _ hv).trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist u v 0) K_c.2)
  have hZ₁_img := euclideanHausdorffMeasure_image_modelSpace_eq_zero_of_lipschitzOnWith hr₁_lip
    inter_subset_left hZ₁_vol
  have hsdiff₁ : D₁ \ Z₁ = {u : Fin 1 → ℝ | u 0 ∈ Ioo P.a P.b} := by
    ext u; simp only [D₁, Z₁, Set.mem_sdiff, mem_union, mem_Icc, mem_Ioo]
    exact ⟨fun ⟨⟨h1, h2⟩, hn⟩ ↦ ⟨lt_of_le_of_ne h1 (Ne.symm fun h ↦ hn (Or.inl h)),
      lt_of_le_of_ne h2 fun h ↦ hn (Or.inr h)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2.le⟩, by rintro (ha | hb); exacts [h1.ne' ha, h2.ne hb]⟩⟩
  have hd₁ : ∀ u ∈ D₁ \ Z₁, DifferentiableAt ℝ (fun v ↦ (r₁ v).val) u := fun u hu ↦ by
    rw [hsdiff₁] at hu; exact ((P.hasDerivAt_c hu).differentiableAt.comp u
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).differentiableAt :
      DifferentiableAt ℝ ((fun s ↦ (P.c s).val) ∘ _) u)
  have hcol_jac (u) (hu : u ∈ D₁ \ Z₁) :
      jacobianCol (jacobianMatrix (fun v ↦ (r₁ v).val) u) 0 = P.tVec (u 0) := by
    have hu_oo : u 0 ∈ Ioo P.a P.b := by rwa [hsdiff₁] at hu
    ext i; rw [jacobianCol_apply, P.tVec_def]
    have hc0 : HasDerivAt (fun s ↦ (P.c s).val) (P.cDeriv (u 0)) (u 0 + 0) := by
      simpa using P.hasDerivAt_c hu_oo
    have h1 : HasDerivAt (fun s : ℝ ↦ (P.c (u 0 + s)).val) ((1 : ℝ) • P.cDeriv (u 0)) 0 :=
      hc0.scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (u 0))
    rw [one_smul] at h1
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i :
      Ambient (m + 1) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 h1
    have hjac_d := hasDerivAt_coord_jacobianMatrix (hd₁ u hu) i 0
    have hcurve : (fun s : ℝ ↦ (r₁ (u + s • Pi.single 0 1)).val i) =
        fun s ↦ (P.c (u 0 + s)).val i := by ext s; simp [r₁]
    exact (hcurve ▸ hjac_d).unique hproj
  have hvol₁ (u) (hu : u ∈ D₁ \ Z₁) :
      paramVolumeElem .euclidean (jacobianMatrix (fun v ↦ (r₁ v).val) u) = 1 := by
    rw [paramVolumeElem_def, Matrix.det_fin_one, paramGramMatrix_apply, hcol_jac u hu, P.tVec_def,
      ambientBilin_euclidean, P.ht_unit (u 0) (Ioo_subset_Icc_self (by rwa [hsdiff₁] at hu)),
      abs_one, Real.sqrt_one]
  have hinj_d₁ : ∀ u ∈ D₁ \ Z₁, Injective (fderiv ℝ (fun v ↦ (r₁ v).val) u) := fun u hu ↦
    linearIndependent_jacobianCol_iff_injective_fderiv_euc.mp <|
      Fintype.linearIndependent_iff.mpr fun c hc j ↦ by
        rw [Fin.sum_univ_one, hcol_jac u hu] at hc
        have h0 := congrArg (fun v ↦ ⟪v, P.tVec (u 0)⟫) hc
        rw [inner_smul_left, inner_zero_left, conj_trivial, P.tVec_def,
          P.ht_unit (u 0) (Ioo_subset_Icc_self (by rwa [hsdiff₁] at hu)), mul_one] at h0
        exact Subsingleton.elim j 0 ▸ h0
  have hinj₁ : InjOn r₁ (D₁ \ Z₁) := fun u₁ h₁ u₂ h₂ heq ↦ by
    rw [hsdiff₁] at h₁ h₂; ext j; rw [Subsingleton.elim j 0]; exact P.hc_inj h₁ h₂ heq
  let w (t : ℝ) : ℝ :=
    manifoldCenteredMass .euclidean m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) * P.cosSlant t
  have hmp₁ := volume_preserving_funUnique (Fin 1) ℝ
  have hw_Ioo : IntegrableOn w (Ioo P.a P.b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le P.hab).mp
      P.intervalIntegrable_centeredMass_mul_cosSlant
  have hcomp_ind : ((Ioo P.a P.b).indicator w) ∘ MeasurableEquiv.funUnique (Fin 1) ℝ =
      (D₁ \ Z₁).indicator (fun u ↦ w (u 0)) := by
    ext u; rw [hsdiff₁]; simp only [Function.comp_apply, MeasurableEquiv.funUnique_apply,
      Set.indicator_apply, Set.mem_ofPred_eq]; rfl
  have hw_D₁_sdiff : IntegrableOn (fun u : Fin 1 → ℝ ↦ w (u 0)) (D₁ \ Z₁) volume := by
    refine (integrable_indicator_iff (hD₁_meas.diff hZ₁_meas)).mp ?_; rw [← hcomp_ind]
    exact (hmp₁.integrable_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding).mpr
      ((integrable_indicator_iff measurableSet_Ioo).mpr hw_Ioo)
  have hdom₁_ae := ae_eq_sdiff_of_inter_null_euc hZ₁_vol
  have hfun₁_eq (u) (hu : u ∈ D₁ \ Z₁) :
      paramVolumeElem .euclidean (jacobianMatrix (fun v ↦ (r₁ v).val) u) • P.curveDensity (r₁ u) =
        w (u 0) := by
    rw [smul_eq_mul, hvol₁ u hu, one_mul, show r₁ u = P.c (u 0) from rfl,
      P.curveDensity_c_of_mem_Ioo (by rwa [hsdiff₁] at hu)]
  have hpull₁_int : IntegrableOn (fun u ↦
      paramVolumeElem .euclidean (jacobianMatrix (fun v ↦ (r₁ v).val) u) • P.curveDensity (r₁ u))
      D₁ volume := (integrableOn_congr_set_ae hdom₁_ae).mpr
    (hw_D₁_sdiff.congr_fun (fun u hu ↦ (hfun₁_eq u hu).symm) (hD₁_meas.diff hZ₁_meas))
  refine ⟨himg_D₁ ▸ (integrableOn_image_modelSpace_iff_of_null_euc hD₁_meas hZ₁_meas hd₁ hinj_d₁
      hinj₁ hZ₁_vol hZ₁_img P.curveDensity).mpr hpull₁_int, ?_⟩
  rw [manifoldTotalMass_def, ← himg_D₁, setIntegral_image_modelSpace_eq_of_null .euclidean
    hD₁_meas hZ₁_meas hd₁ hinj_d₁ hinj₁ hZ₁_vol hZ₁_img P.curveDensity,
    setIntegral_congr_set hdom₁_ae, setIntegral_congr_fun (hD₁_meas.diff hZ₁_meas) hfun₁_eq,
    ← integral_indicator (hD₁_meas.diff hZ₁_meas), ← hcomp_ind]
  refine (hmp₁.integral_comp' ((Ioo P.a P.b).indicator w)).trans ?_
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le P.hab]
/-- Integrability of `P.curveDensity` along the centroid curve $\mathbf{c}([a, b])$. -/
theorem integrableOn_curveDensity :
    IntegrableOn P.curveDensity (P.c '' Icc P.a P.b) μHE[1] := P.curve_area_core.1
/-- Line-integral formula for the total mass of `P.curveDensity` along $\mathbf{c}([a, b])$. -/
theorem curveTotalMass_eq_intervalIntegral :
    manifoldTotalMass .euclidean 1 (P.c '' Icc P.a P.b) P.curveDensity = ∫ t in P.a..P.b,
      manifoldCenteredMass .euclidean m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) * P.cosSlant t :=
  P.curve_area_core.2
/-- **Euclidean Pappus' Centroid Theorem (line-integral form)**:
$m_{\mathrm{tot}}(\mathcal{P}, \rho) = m_{\mathrm{tot}}(\mathbf{c}([a, b]), \tilde{\rho})$. -/
theorem totalMass_solid_eq_curveTotalMass :
    manifoldTotalMass .euclidean (m + 1) P.solid P.ρ =
      manifoldTotalMass .euclidean 1 (P.c '' Icc P.a P.b) P.curveDensity :=
  P.totalMass_solid_eq_intervalIntegral.trans P.curveTotalMass_eq_intervalIntegral.symm

end EuclideanPappusSolid

/-! ### 2. Unified Three-Geometry `PappusSolid` and Theorem 5 -/

/-- Unified three-geometry **Pappus solid** $\mathcal{P}[\mathbf{c}(t), L_t, \theta_t] \subseteq
\mathbb{X}^{m+1}$ (`G ∈ {.euclidean, .spherical, .hyperbolic}`), wrapping `EuclideanPappusSolid m`
for `G = .euclidean` and `NonEuclideanPappusSolid G m` for `G ∈ {.spherical, .hyperbolic}`. -/
inductive PappusSolid : GeometryKind → ℕ → Type
  | euclidean {m : ℕ} (P : EuclideanPappusSolid m) : PappusSolid .euclidean m
  | nonEuclidean {G : GeometryKind} {m : ℕ} (P : NonEuclideanPappusSolid G m) : PappusSolid G m

namespace PappusSolid

/-- Left endpoint $a$ of the arclength parameter interval $[a, b]$. -/
def a {G : GeometryKind} {m : ℕ} : PappusSolid G m → ℝ
  | .euclidean P => P.a | .nonEuclidean P => P.a
/-- Right endpoint $b$ of the arclength parameter interval $[a, b]$. -/
def b {G : GeometryKind} {m : ℕ} : PappusSolid G m → ℝ
  | .euclidean P => P.b | .nonEuclidean P => P.b
/-- Interval ordering $a \le b$. -/
theorem hab {G : GeometryKind} {m : ℕ} : (P : PappusSolid G m) → P.a ≤ P.b
  | .euclidean P => P.hab | .nonEuclidean P => P.hab
/-- Arclength-parametrized centroid curve $\mathbf{c} : \mathbb{R} \to \mathbb{X}^{m+1}$. -/
def c {G : GeometryKind} {m : ℕ} : PappusSolid G m → ℝ → ModelSpace G (m + 1)
  | .euclidean P => P.c | .nonEuclidean P => P.c
/-- Hyperplanar section $L_t \subseteq \mathbb{X}^{m+1}$ at parameter $t$. -/
def leaf {G : GeometryKind} {m : ℕ} : PappusSolid G m → ℝ → Set (ModelSpace G (m + 1))
  | .euclidean P => P.leaf | .nonEuclidean P => P.leaf
/-- The Pappus solid $\mathcal{P} = \bigcup_{t \in [a, b]} L_t \subseteq \mathbb{X}^{m+1}$. -/
def solid {G : GeometryKind} {m : ℕ} : PappusSolid G m → Set (ModelSpace G (m + 1))
  | .euclidean P => P.solid | .nonEuclidean P => P.solid
/-- Mass density $\rho : \mathbb{X}^{m+1} \to \mathbb{R}$. -/
def ρ {G : GeometryKind} {m : ℕ} : PappusSolid G m → ModelSpace G (m + 1) → ℝ
  | .euclidean P => P.ρ | .nonEuclidean P => P.ρ
/-- Slant cosine $\cos \theta_t$. -/
def cosSlant {G : GeometryKind} {m : ℕ} : PappusSolid G m → ℝ → ℝ
  | .euclidean P => P.cosSlant | .nonEuclidean P => P.cosSlant
/-- Slant angle $\theta_t \in [0, \pi/2]$. -/
def slantAngleAt {G : GeometryKind} {m : ℕ} : PappusSolid G m → ℝ → ℝ
  | .euclidean P => P.slantAngleAt | .nonEuclidean P => P.slantAngleAt
/-- Induced 1D density $\tilde{\rho}$ along the centroid curve $\mathbf{c}([a, b])$. -/
def curveDensity {G : GeometryKind} {m : ℕ} : PappusSolid G m → ModelSpace G (m + 1) → ℝ
  | .euclidean P => P.curveDensity | .nonEuclidean P => P.curveDensity
theorem rho_nonneg_leaf {G : GeometryKind} {m : ℕ} :
    (P : PappusSolid G m) → (t : ℝ) → ∀ x ∈ P.leaf t, 0 ≤ P.ρ x
  | .euclidean P => P.rho_nonneg_leaf | .nonEuclidean P => P.rho_nonneg_leaf
theorem cos_slantAngleAt {G : GeometryKind} {m : ℕ} :
    (P : PappusSolid G m) → ∀ {t : ℝ}, t ∈ Icc P.a P.b →
      Real.cos (P.slantAngleAt t) = P.cosSlant t
  | .euclidean P => fun ht ↦ P.cos_slantAngleAt ht
  | .nonEuclidean P => fun ht ↦ P.cos_slantAngleAt ht
theorem cosSlant_nonneg {G : GeometryKind} {m : ℕ} :
    (P : PappusSolid G m) → ∀ {t : ℝ}, t ∈ Icc P.a P.b → 0 ≤ P.cosSlant t
  | .euclidean P => fun ht ↦ P.cosSlant_nonneg ht
  | .nonEuclidean P => fun ht ↦ P.cosSlant_nonneg ht
theorem integrableOn_curveDensity {G : GeometryKind} {m : ℕ} :
    (P : PappusSolid G m) → IntegrableOn P.curveDensity (P.c '' Icc P.a P.b) μHE[1]
  | .euclidean P => P.integrableOn_curveDensity
  | .nonEuclidean P => P.integrableOn_curveDensity
theorem intervalIntegrable_centeredMass_mul_cosSlant {G : GeometryKind} {m : ℕ} :
    (P : PappusSolid G m) → IntervalIntegrable
      (fun t ↦ manifoldCenteredMass G m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) * P.cosSlant t)
      volume P.a P.b
  | .euclidean P => P.intervalIntegrable_centeredMass_mul_cosSlant
  | .nonEuclidean P => P.intervalIntegrable_centeredMass_mul_cosSlant
/-- **Theorem 5 (`\label{pappus}`, interval-integral form)** across all three geometries:
$m_{\mathrm{tot}}(\mathcal{P}, \rho) = \int_a^b m_{\mathrm{cen}}(L_t, \rho) \cos\theta_t\,
\mathrm{d}t$. -/
theorem totalMass_solid_eq_intervalIntegral {G : GeometryKind} {m : ℕ} :
    (P : PappusSolid G m) → manifoldTotalMass G (m + 1) P.solid P.ρ = ∫ t in P.a..P.b,
      manifoldCenteredMass G m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) * P.cosSlant t
  | .euclidean P => P.totalMass_solid_eq_intervalIntegral
  | .nonEuclidean P => P.totalMass_solid_eq_intervalIntegral
/-- **Theorem 5 (`\label{pappus}`, $\cos\theta_t$ slant-angle form)** across all three geometries:
$m_{\mathrm{tot}}(\mathcal{P}, \rho) = \int_a^b m_{\mathrm{cen}}(L_t, \rho) \cos(\theta_t)\,
\mathrm{d}t$. -/
theorem totalMass_solid_eq_intervalIntegral_cos_slantAngleAt {G : GeometryKind} {m : ℕ} :
    (P : PappusSolid G m) → manifoldTotalMass G (m + 1) P.solid P.ρ = ∫ t in P.a..P.b,
      manifoldCenteredMass G m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) *
        Real.cos (P.slantAngleAt t)
  | .euclidean P => P.totalMass_solid_eq_intervalIntegral_cos_slantAngleAt
  | .nonEuclidean P => P.totalMass_solid_eq_intervalIntegral_cos_slantAngleAt
/-- Line-integral formula for the total mass of `P.curveDensity` along $\mathbf{c}([a, b])$. -/
theorem curveTotalMass_eq_intervalIntegral {G : GeometryKind} {m : ℕ} :
    (P : PappusSolid G m) →
      manifoldTotalMass G 1 (P.c '' Icc P.a P.b) P.curveDensity = ∫ t in P.a..P.b,
        manifoldCenteredMass G m (P.leaf t) P.ρ (P.rho_nonneg_leaf t) * P.cosSlant t
  | .euclidean P => P.curveTotalMass_eq_intervalIntegral
  | .nonEuclidean P => P.curveTotalMass_eq_intervalIntegral
/-- **Theorem 5 (`\label{pappus}`, line-integral form)**
across all three geometries:
$m_{\mathrm{tot}}(\mathcal{P}[\mathbf{c}(t), L_t, \theta_t], \rho) =
m_{\mathrm{tot}}(\mathbf{c}([a, b]), \tilde{\rho})$ where
$\tilde{\rho}(\mathbf{c}(t)) = m_{\mathrm{cen}}(L_t, \rho) \cos \theta_t$. -/
theorem totalMass_solid_eq_curveTotalMass {G : GeometryKind} {m : ℕ} :
    (P : PappusSolid G m) → manifoldTotalMass G (m + 1) P.solid P.ρ =
      manifoldTotalMass G 1 (P.c '' Icc P.a P.b) P.curveDensity
  | .euclidean P => P.totalMass_solid_eq_curveTotalMass
  | .nonEuclidean P => P.totalMass_solid_eq_curveTotalMass

end PappusSolid

end Papers.arxiv_2412_03080
