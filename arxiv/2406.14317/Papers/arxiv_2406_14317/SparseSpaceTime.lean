module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Renac, "Maximum principle
   preserving time implicit DGSEM for nonlinear scalar conservation laws", arXiv:2406.14317,
   https://arxiv.org/abs/2406.14317. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14317.SparseSpaceTimeAlgebra
public import Papers.arxiv_2406_14317.SparseSpaceTimeExist
public import Papers.arxiv_2406_14317.SparseSpaceTimeUniq

import PaperLib.NumericalAnalysis.SummationByParts.GaussLobattoSBP
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sparse Low-Order Space-Time Implicit DGSEM: Well-Posedness, Maximum Principle, and Entropy

Formalizes the space-time portion of Remark `rk:sparse_low_order` (`arXiv:2406.14317`,
L1006–1009): when substituting the sparse low-order discrete stiffness matrices
`sparseStiffness p` (`Q̂^p`) and `sparseStiffness q` (`Q̂^q`) for `Q^p` and `Q^q` in the
space-time implicit DGSEM (`IsSparseSpaceTimeDGSEMSolution`), Theorems 4.2 and 4.4,
Corollary 4.3, and Kružkov entropy stability hold unconditionally under standard Lean axioms.

## Main declarations

- **Temporal M-matrix coercivity**: `sparse_temporal_mmatrix_coercivity`.
- **Theorem 4.2**: `exists_sparseSpaceTimeDGSEMSolution_mem_Icc`,
  `unique_sparseSpaceTimeDGSEMSolution_mem_Icc`, `existsUnique_sparseSpaceTimeDGSEMSolution`.
- **Corollary 4.3**: `sparseSpaceTime_mem_Icc_of_sub`, `sparseSpaceTime_min_max_fintype`.
- **Theorem 4.4 & Kružkov stability**: `sparseSpaceTime_entropy_ineq`,
  `sparseSpaceTime_entropy_ineq_global`, `sparseSpaceTime_kruzkov_ineq`,
  `sparseSpaceTime_kruzkov_ineq_of_consistent`, `sparseSpaceTime_kruzkov_ineq_global`.
-/

public section

namespace Papers.arxiv_2406_14317

open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace Topology
open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin
open NumericalAnalysis.FiniteVolume

/-! ### 5. Sparse Low-Order Well-Posedness, Maximum Principle, and Entropy Stability -/

section SparseMainTheorems

private lemma spTime_betaEC_entropy_collapse {q : ℕ} (hq : 1 ≤ q) {ϑ : ℝ → ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (dn : ℝ) (u ηu : Fin (q + 1) → ℝ) :
    ∑ r : Fin (q + 1), ∑ k : Fin (q + 1), gllRefWeights q r * (dn * gllRefWeights q k -
        4 * sparseDiffMatrix q r k * betaEC ϑ (u r) (u k)) * (ηu k - ηu r) =
      ηu 0 - ηu (Fin.last q) := by
  let Q := sparseStiffness q
  have hdn0 : ∑ r, ∑ k, dn * gllRefWeights q r * gllRefWeights q k * (ηu k - ηu r) = 0 :=
    sum_skew_eq_zero _ fun r k ↦ by ring
  have h4 : ∑ r, ∑ k, 2 * Q r k * ηu r = 0 := Finset.sum_eq_zero fun r _ ↦ by
    simp_rw [← Finset.sum_mul, Q, ← Finset.mul_sum, sparseStiffness_row_sum, mul_zero, zero_mul]
  have h12 : ∑ r, ∑ k, 4 * Q r k * betaEC ϑ (u r) (u k) * (ηu k - ηu r) =
      (ηu (Fin.last q) - ηu 0) - (∑ r, ∑ k, 2 * Q r k * ηu r) := by
    rw [show ηu (Fin.last q) - ηu 0 = ∑ r, ∑ k, sbpBoundaryOp (q + 1) r k *
        (4 * betaEC ϑ (u k) (u r) * ηu r) from by
      rw [spSum_sbpBoundary_diag_mul hq, betaEC_self, betaEC_self]; ring]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [show ∑ r, ∑ k, 4 * Q r k * betaEC ϑ (u r) (u k) * ηu k =
        ∑ r, ∑ k, 4 * Q k r * betaEC ϑ (u k) (u r) * ηu r from Finset.sum_comm]
    simp_rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    have hsbp : Q r k + Q k r = sbpBoundaryOp (q + 1) r k := by
      simpa [Q] using congrArg (fun M : Matrix _ _ ℝ ↦ M r k) (sparseStiffness_sbp hq)
    linear_combination (4 * betaEC ϑ (u k) (u r) * ηu r) * hsbp -
      (4 * Q r k * ηu r) * betaEC_symm_add hϑ (u r) (u k)
  trans (∑ r, ∑ k, dn * gllRefWeights q r * gllRefWeights q k * (ηu k - ηu r)) -
      ∑ r, ∑ k, 4 * Q r k * betaEC ϑ (u r) (u k) * (ηu k - ηu r)
  · simp_rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [Q]; rw [← stiffnessMatrix_sparseDiffMatrix hq, stiffnessMatrix_apply]; ring
  · rw [hdn0, h12, h4]; ring

private lemma spStDir_entropy_le {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {f qFlux : ℝ → SpVec2} {η : ℝ → ℝ} {m M Lf pref dk ωk maxRat D u uk : ℝ} (hmM : m < M)
    (hpref : 0 ≤ pref) (hdk : 0 ≤ dk) (hωk : 0 < ωk) (hLf : 0 ≤ Lf) (n : SpVec2)
    (hn_pos : 0 < ‖n‖) (hmax_nn : 0 ≤ maxRat) (hrat : |D| ≤ maxRat * ωk)
    (hd_ge : 4 * Lf * entropyRatioBound ϑ m M * maxRat ≤ dk) (hd0_or : dk = 0 → Lf = 0 ∨ D = 0)
    (hη_conv : ConvexOn ℝ (Set.Icc m M) η) (hη_cont : ContinuousOn η (Set.Icc m M))
    (hq_const : Lf = 0 → ∀ w ∈ Set.Icc m M, qFlux w = qFlux u) (hFan : ∀ α > 0, Lf ≤ α →
      ∀ nEff : SpVec2, nEff ≠ 0 → ‖nEff‖ = ‖n‖ → η (calU ϑ f u uk nEff α) ≤ (η u +
        olEta ϑ η u uk) / 2 - (qEC ϑ qFlux u uk nEff - ⟪qFlux u, nEff⟫_ℝ) / (2 * α * ‖nEff‖))
    (hu : u ∈ Set.Icc m M) (huk : uk ∈ Set.Icc m M) : (pref * spStDirFrac ϑ dk ωk ‖n‖ D u uk) *
      (η (spStDirPt ϑ f dk ωk D u uk n) - η u) ≤ pref * ((dk * ωk / 2) * ‖n‖ * (η uk - η u) -
        2 * D * (qEC ϑ qFlux u uk n - ⟪qFlux u, n⟫_ℝ)) := by
  by_cases hd0 : dk = 0
  · rw [spStDirFrac_def]; simp only [hd0, ↓reduceIte, mul_zero, zero_mul, zero_div]
    rcases hd0_or hd0 with rfl | rfl <;> [rw [sp_qEC_const_on_Icc hϑ
      (hq_const rfl) hu huk n]; skip] <;> simp
  by_cases hD0 : D = 0
  · rw [spStDirFrac_def, spStDirPt_def]; simp only [hd0, hD0, ↓reduceIte]; ring_nf; rfl
  obtain ⟨hα_pos, hLf_le⟩ := spStDir_cfl_bound hϑ hmM (lt_of_le_of_ne hdk (Ne.symm hd0)) hωk
    hLf hmax_nn hrat hd_ge hD0
  set s : ℝ := if 0 ≤ D then 1 else -1; set β := betaEC ϑ u uk; set α := dk * ωk / (8 * β * |D|)
  have hβ_pos := (betaEC_pos_and_le_half hϑ u uk).1
  obtain ⟨hDs, hs_ne, hns⟩ := sp_sgn_smul_props D (norm_pos_iff.mp hn_pos)
  have hfan := hFan α hα_pos hLf_le (s • n) hs_ne hns
  rw [show qEC ϑ qFlux u uk (s • n) - ⟪qFlux u, s • n⟫_ℝ = s * (qEC ϑ qFlux u uk n -
      ⟪qFlux u, n⟫_ℝ) by simp only [qEC_eq_ecFlux, ecFlux_smul_dir, inner_smul_right]; ring,
    hns] at hfan
  have hsub : η (calU ϑ f u uk (s • n) α) - η u ≤ β * (η uk - η u) -
      s * (qEC ϑ qFlux u uk n - ⟪qFlux u, n⟫_ℝ) / (2 * α * ‖n‖) := by
    linarith [olEta_sub_le hϑ hη_conv hη_cont hu huk]
  rw [spStDirFrac_def, spStDirPt_def]; simp only [hd0, hD0, ↓reduceIte]
  refine (mul_le_mul_of_nonneg_left hsub (mul_nonneg hpref
    (by positivity [hdk, hωk.le, hβ_pos.le, norm_nonneg n]))).trans_eq ?_
  dsimp only [α]; conv_rhs => rw [← hDs]
  field_simp [hd0, hωk.ne', hβ_pos.ne', hn_pos.ne', abs_ne_zero.mpr hD0]; ring

private lemma spSum_ec_volume_flux_diff {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    (q : ℝ → SpVec2) (qEc : ℝ → ℝ → SpVec2 → ℝ) (U : SpDGField K p) (κ : K)
    (hqEc_symm : ∀ a b n, qEc a b n = qEc b a n) (hqEc_cons : ∀ a n, qEc a a n = ⟪q a, n⟫_ℝ) :
    ∑ i, ∑ j, 2 * gllRefWeights p i * gllRefWeights p j *
        (∑ k, sparseDiffMatrix p i k * (qEc (U κ i j) (U κ k j) (mesh.nXi κ i k j) -
            ⟪q (U κ i j), mesh.nXi κ i k j⟫_ℝ) +
          ∑ k, sparseDiffMatrix p j k * (qEc (U κ i j) (U κ i k) (mesh.nEta κ i j k) -
            ⟪q (U κ i j), mesh.nEta κ i j k⟫_ℝ)) =
      ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
        ⟪q (U κ (edgeNode p e k).1 (edgeNode p e k).2), mesh.faceNormal κ e k⟫_ℝ := by
  rw [← sum_sparseDgsemResidual_eq mesh q qEc (fun a _ n ↦ ⟪q a, n⟫_ℝ) U κ
    (fun i k j ↦ by rw [mesh.nXi_symm κ i k j, hqEc_symm])
    (fun i j k ↦ by rw [mesh.nEta_symm κ i j k, hqEc_symm]) (fun i j n ↦ hqEc_cons (U κ i j) n)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hMet := congrArg (fun v ↦ ⟪q (U κ i j), v⟫_ℝ) (mesh.metric_id κ i j)
  simp only [inner_add_right, inner_zero_right, inner_sum, inner_smul_right] at hMet
  rw [sparseDgsemResidual_def]; simp only [sub_self, mul_zero, Finset.sum_const_zero, ite_self,
    add_zero, ← stiffnessMatrix_sparseDiffMatrix mesh.hp, stiffnessMatrix_apply, mul_sub,
    Finset.sum_sub_distrib]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  linear_combination -2 * gllRefWeights p i * gllRefWeights p j * hMet

private lemma spSum_face_const_flux_eq_zero {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    (v : SpVec2) (κ : K) : ∑ e : EdgeSide, ∑ k : Fin (p + 1),
      gllRefWeights p k * mesh.faceJac κ e k * ⟪v, mesh.faceNormal κ e k⟫_ℝ = 0 := by
  simpa using (spSum_ec_volume_flux_diff mesh (fun _ ↦ v) (fun _ _ n ↦ ⟪v, n⟫_ℝ)
    (fun _ _ _ ↦ 0) κ (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)).symm

private lemma spConvex_entropy_core {K : Type*} {p q : ℕ} (mesh : SparseDGSEMMesh K p)
    (hq : 1 ≤ q) {f qFlux : ℝ → SpVec2} {hIf QIf : ℝ → ℝ → SpVec2 → ℝ} {ϑ η : ℝ → ℝ}
    {m M Lf L₁ L₂ dt dn : ℝ} (hϑ : IsStrictConvexEntropy ϑ) (hf : IsFluxLipschitzOn f m M Lf)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (hdt : 0 ≤ dt) (d : K → ℝ)
    (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio p ≤ d κ)
    (hdn : 2 * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio q ≤ dn)
    (hη_conv : ConvexOn ℝ (Set.Icc m M) η) (hη_cont : ContinuousOn η (Set.Icc m M))
    (hq_const : Lf = 0 → ∀ u ∈ Set.Icc m M, ∀ w ∈ Set.Icc m M, qFlux w = qFlux u)
    (hQIf_self : ∀ u ∈ Set.Icc m M, ∀ n : SpVec2, ‖n‖ = 1 → QIf u u n = ⟪qFlux u, n⟫_ℝ)
    (hFan : ∀ uL ∈ Set.Icc m M, ∀ uR ∈ Set.Icc m M, ∀ α > 0, Lf ≤ α → ∀ n : SpVec2, n ≠ 0 →
      η (calU ϑ f uL uR n α) ≤ (η uL + olEta ϑ η uL uR) / 2 -
        (qEC ϑ qFlux uL uR n - ⟪qFlux uL, n⟫_ℝ) / (2 * α * ‖n‖))
    (hBdry : ∀ u ∈ Set.Icc m M, ∀ uExt ∈ Set.Icc m M, ∀ α > 0, L₁ + L₂ ≤ 2 * α → ∀ n : SpVec2,
      ‖n‖ = 1 → η (threePointStep hIf u u uExt n α) ≤ η u - (QIf u uExt n - QIf u u n) / (2 * α))
    {UPrev : SpDGField K p} {U : SpSTField K p q} (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M)
    (hU : ∀ κ i j r, U κ i j r ∈ Set.Icc m M)
    (hSol : IsSparseSpaceTimeDGSEMSolution mesh q f (ecFlux ϑ f) hIf (ecTimeFlux ϑ)
      dt dn d UPrev U) (κ : K) :
    sparseCellAverage mesh κ (fun κ' i j ↦ η (U κ' i j (Fin.last q))) ≤
      sparseCellAverage mesh κ (fun κ' i j ↦ η (UPrev κ' i j)) -
        (dt / sparseCellMeasure mesh κ) * ∑ r : Fin (q + 1), (gllRefWeights q r / 2) *
          ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
            QIf (U κ (edgeNode p e k).1 (edgeNode p e k).2 r)
              (sparseOuterTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k)
              (mesh.faceNormal κ e k) := by
  have hmM : m ≤ M := (hUPrev κ 0 0).1.trans (hUPrev κ 0 0).2; by_cases hm_eq : m = M
  · subst hm_eq
    have hQ : ∀ r e k, QIf (U κ (edgeNode p e k).1 (edgeNode p e k).2 r)
        (sparseOuterTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k) (mesh.faceNormal κ e k) =
        ⟪qFlux m, mesh.faceNormal κ e k⟫_ℝ := fun r e k ↦ by
      have h1 := le_antisymm (hU κ (edgeNode p e k).1 (edgeNode p e k).2 r).2 (hU _ _ _ _).1
      have h2 := sparseOuterTrace_mem_Icc mesh (fun κ' i j ↦ hU κ' i j r) κ e k
      rw [h1, le_antisymm h2.2 h2.1, hQIf_self m ⟨le_rfl, le_rfl⟩ _ (mesh.faceNormal_norm κ e k)]
    simp_rw [hQ, spSum_face_const_flux_eq_zero mesh (qFlux m) κ, mul_zero, Finset.sum_const_zero,
      mul_zero, sub_zero]
    rw [sparseCellAverage_def, sparseCellAverage_def]
    exact le_of_eq <| Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [(le_antisymm (hU κ i j (Fin.last q)).2 (hU _ _ _ _).1).trans
        (le_antisymm (hUPrev κ i j).2 (hUPrev _ _ _).1).symm]
  have hm_lt : m < M := lt_of_le_of_ne hmM hm_eq
  obtain ⟨βMin, hβ_pos, _, hβ_min⟩ := sp_exists_betaEC_lower_bound hϑ hmM
  let αIf : ℝ := max 1 ((L₁ + L₂) / 2)
  have hα_pos : 0 < αIf := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hCFL_If : L₁ + L₂ ≤ 2 * αIf := by linarith [le_max_right (1 : ℝ) ((L₁ + L₂) / 2)]
  have hLf_nn := ((isFluxLipschitzOn_iff f m M Lf).mp hf).1
  obtain ⟨hd_nn, hdn_nn, hd0_Lf⟩ := spStViscosity_nonneg_and_Lf_zero mesh hϑ hm_lt hLf_nn hd hdn
  have hfix := (spStStepOp_fixedPt_iff mesh hq hϑ hβ_pos hα_pos hdt hdn_nn hd_nn hMono
    UPrev U hU).mpr hSol
  have hrat_p : ∀ {k idx₀ : Fin (p + 1)}, k ≠ idx₀ →
      |sparseDiffMatrix p idx₀ k| ≤ sparseMaxOffDiagDiffRatio p * gllRefWeights p k := fun h ↦
    (div_le_iff₀ (gllRefWeights_pos mesh.hp _)).mp (div_sparseDiffMatrix_le mesh.hp (Ne.symm h))
  let tr r e k := sparseOuterTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k
  let vol (i j : Fin (p + 1)) := gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j
  let timeTerm i j r := ∑ k, gllRefWeights q r * (dn * gllRefWeights q k -
    4 * sparseDiffMatrix q r k * betaEC ϑ (U κ i j r) (U κ i j k)) * (η (U κ i j k) - η (U κ i j r))
  let dirV (uk : Fin (p + 1) → ℝ) (n : Fin (p + 1) → SpVec2) (u0 : ℝ) :=
    d κ * ∑ k, (gllRefWeights p k / 2) * ‖n k‖ * (η (uk k) - η u0)
  let dirQ (D uk : Fin (p + 1) → ℝ) (n : Fin (p + 1) → SpVec2) (u0 : ℝ) :=
    ∑ k, D k * (qEC ϑ qFlux u0 (uk k) (n k) - ⟪qFlux u0, n k⟫_ℝ)
  let viscTerm i j r := dirV (U κ · j r) (mesh.nXi κ i · j) (U κ i j r) +
    dirV (U κ i · r) (mesh.nEta κ i j) (U κ i j r)
  let qecTerm i j r := dirQ (sparseDiffMatrix p i) (U κ · j r) (mesh.nXi κ i · j) (U κ i j r) +
    dirQ (sparseDiffMatrix p j) (U κ i · r) (mesh.nEta κ i j) (U κ i j r)
  let bdryTerm i j r := ∑ e, ∑ k, if (i, j) = edgeNode p e k then gllRefWeights p k *
    mesh.faceJac κ e k * (QIf (U κ (edgeNode p e k).1 (edgeNode p e k).2 r) (tr r e k)
      (mesh.faceNormal κ e k) - ⟪qFlux (U κ (edgeNode p e k).1 (edgeNode p e k).2 r),
        mesh.faceNormal κ e k⟫_ℝ) else 0
  have hnode : ∀ i j : Fin (p + 1), ∀ r : Fin (q + 1), 0 ≤ (if r = 0 then vol i j *
      (η (UPrev κ i j) - η (U κ i j r)) else 0) + vol i j * timeTerm i j r +
      (gllRefWeights q r * dt / 2) * (gllRefWeights p i * gllRefWeights p j * viscTerm i j r -
        2 * gllRefWeights p i * gllRefWeights p j * qecTerm i j r - bdryTerm i j r) := by
    intro i j r; have hden : 0 < spStDenom mesh βMin αIf q dt dn d κ i j r :=
      zero_lt_one.trans_le (spStCoeff_nonneg mesh hq hβ_pos hα_pos hdt hdn_nn hd_nn κ i j r).2.2
    obtain ⟨hw_nn, hpt_mem, hw_sum, hw_pt⟩ := spSt_convex_decomp mesh hq hm_lt hϑ hf hMono
      hβ_pos hβ_min hα_pos hCFL_If hdt d hd hdn UPrev U hUPrev hU κ i j r
    have hjen := hη_conv.map_sum_le (fun t _ ↦ div_nonneg (hw_nn t) hden.le)
      (by rw [← Finset.sum_div, hw_sum, div_self hden.ne']) fun t _ ↦ hpt_mem t
    simp only [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div, hw_pt, hfix κ i j r] at hjen
    have hjen' := (le_div_iff₀ hden).mp hjen
    rw [← hw_sum, Finset.mul_sum, ← sub_nonneg, ← Finset.sum_sub_distrib] at hjen'
    simp_rw [mul_comm (η (U κ i j r)), ← mul_sub] at hjen'
    set u := U κ i j r; set pref := gllRefWeights q r * dt / (2 * mesh.jac κ i j)
    have hpref : 0 ≤ pref := div_nonneg (mul_nonneg (gllRefWeights_pos hq r).le hdt)
      (by linarith [sparse_jac_pos mesh κ i j])
    have hdir_sum : ∀ (idx₀ : Fin (p + 1)) (D uk : Fin (p + 1) → ℝ) (n : Fin (p + 1) → SpVec2),
        (∀ k ≠ idx₀, |D k| ≤ sparseMaxOffDiagDiffRatio p * gllRefWeights p k) → (∀ k, 0 < ‖n k‖) →
        (∀ k, uk k ∈ Set.Icc m M) → uk idx₀ = u →
        ∑ k, ((if k = idx₀ then (0 : ℝ) else spStDirWeight ϑ pref (d κ) (gllRefWeights p k) ‖n k‖
          (D k) βMin u (uk k) false) * (η u - η u) + (if k = idx₀ then (0 : ℝ) else
          spStDirWeight ϑ pref (d κ) (gllRefWeights p k) ‖n k‖ (D k) βMin u (uk k) true) *
          (η (if k = idx₀ then u else spStDirPt ϑ f (d κ) (gllRefWeights p k) (D k) u (uk k)
            (n k)) - η u)) ≤ pref * (dirV uk n u - 2 * dirQ D uk n u) := fun idx₀ D uk n hrat
        hn huk huk0 ↦ by
      rw [show pref * (dirV uk n u - 2 * dirQ D uk n u) = ∑ k, pref *
          (d κ * gllRefWeights p k / 2 * ‖n k‖ * (η (uk k) - η u) -
            2 * D k * (qEC ϑ qFlux u (uk k) (n k) - ⟪qFlux u, n k⟫_ℝ)) by
        dsimp only [dirV, dirQ]; simp_rw [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      refine Finset.sum_le_sum fun k _ ↦ ?_; by_cases hk : k = idx₀
      · rw [hk, huk0, qEC_self hϑ]; simp
      simp only [hk, ↓reduceIte, spStDirWeight_true, sub_self, mul_zero, zero_add]
      exact spStDir_entropy_le hϑ hm_lt hpref (hd_nn κ) (gllRefWeights_pos mesh.hp k) hLf_nn (n k)
        (hn k) (sparseMaxOffDiagDiffRatio_nonneg p) (hrat k hk) (hd κ)
        (fun h ↦ Or.inl (hd0_Lf κ h)) hη_conv hη_cont
        (fun h0 w hw ↦ hq_const h0 _ (hU κ i j r) w hw)
        (fun α hα hL nEff hnEff _ ↦ hFan _ (hU κ i j r) _ (huk k) α hα hL nEff hnEff)
        (hU κ i j r) (huk k)
    have hXY' := (add_le_add (hdir_sum i (sparseDiffMatrix p i) (U κ · j r) (mesh.nXi κ i · j)
        (fun _ h ↦ hrat_p h) (mesh.nXi_pos κ i · j) (hU κ · j r) rfl)
      (hdir_sum j (sparseDiffMatrix p j) (U κ i · r) (mesh.nEta κ i j) (fun _ h ↦ hrat_p h)
        (mesh.nEta_pos κ i j) (hU κ i · r) rfl)).trans_eq
      (c := pref * (viscTerm i j r - 2 * qecTerm i j r)) (by dsimp only [viscTerm, qecTerm]; ring)
    have hB : ∑ ek : EdgeSide × Fin (p + 1), spStCoeffB mesh αIf q dt κ i j r ek.1 ek.2 *
        (η (if (i, j) = edgeNode p ek.1 ek.2 then threePointStep hIf u u (tr r ek.1 ek.2)
          (mesh.faceNormal κ ek.1 ek.2) αIf else u) - η u) ≤
        -((gllRefWeights q r * dt / (2 * vol i j)) * bdryTerm i j r) := by
      rw [Fintype.sum_prod_type]; dsimp only [bdryTerm, vol]
      simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
      by_cases hbp : (i, j) = edgeNode p e k; swap; · simp [spStCoeffB_def, hbp]
      have ⟨h1, h2⟩ := Prod.ext_iff.mp hbp.symm
      have hb := hBdry u (hU κ i j r) (tr r e k) (sparseOuterTrace_mem_Icc mesh
        (fun κ' i j ↦ hU κ' i j r) κ e k) αIf hα_pos hCFL_If (mesh.faceNormal κ e k)
        (mesh.faceNormal_norm κ e k)
      rw [hQIf_self _ (hU κ i j r) _ (mesh.faceNormal_norm κ e k)] at hb
      have hm := mul_le_mul_of_nonneg_left (sub_le_sub_right hb (η u))
        ((spStCoeff_nonneg mesh hq hβ_pos hα_pos hdt hdn_nn hd_nn κ i j r).2.1 e k)
      simp only [spStCoeffB_def, hbp, h1, h2, ↓reduceIte] at hm ⊢
      exact hm.trans_eq (by field_simp [hα_pos.ne', (gllRefWeights_pos mesh.hp i).ne',
        (gllRefWeights_pos mesh.hp j).ne', (sparse_jac_pos mesh κ i j).ne']; ring)
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, sub_self,
      mul_zero, ite_mul, one_mul, zero_mul] at hjen'
    have hT' : (∑ k, (if k = r then (0 : ℝ) else gllRefWeights q r * (dn * gllRefWeights q k -
        4 * sparseDiffMatrix q r k * betaEC ϑ u (U κ i j k))) * (η (U κ i j k) - η u)) =
        timeTerm i j r := Finset.sum_congr rfl fun k _ ↦ by
      dsimp only [timeTerm, u]; split_ifs with h <;> simp [h]
    have hvp : vol i j * pref = gllRefWeights p i * gllRefWeights p j * (gllRefWeights q r * dt /
        2) := by dsimp only [vol, pref]; field_simp [(sparse_jac_pos mesh κ i j).ne']
    have hvb : vol i j * (gllRefWeights q r * dt / (2 * vol i j)) =
        gllRefWeights q r * dt / 2 := by
      dsimp only [vol]; rw [mul_div_assoc', mul_comm _ (gllRefWeights q r * dt),
        mul_div_mul_right _ _ (sparse_cellVol_pos mesh κ i j).ne']
    simp only [sub_self, mul_zero, zero_add, ite_mul, zero_mul] at hXY' hT'
    refine (mul_nonneg (sparse_cellVol_pos mesh κ i j).le (by linarith [hjen', hT', hXY', hB] :
        0 ≤ (if r = 0 then η (UPrev κ i j) - η u else 0) + timeTerm i j r +
          pref * (viscTerm i j r - 2 * qecTerm i j r) -
          (gllRefWeights q r * dt / (2 * vol i j)) * bdryTerm i j r)).trans_eq ?_
    rw [mul_sub, mul_add, mul_add, ← mul_assoc (vol i j) pref, hvp,
      ← mul_assoc (vol i j) (_ / _), hvb]; dsimp only [vol, u]; split_ifs <;> ring
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ Finset.sum_le_sum (s := Finset.univ)
    fun j _ ↦ Finset.sum_le_sum (s := Finset.univ) fun r _ ↦ hnode i j r
  simp only [Finset.sum_const_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at hsum
  have hT_all : (∑ i, ∑ j, vol i j * (η (UPrev κ i j) - η (U κ i j 0))) + (∑ i, ∑ j, ∑ r : Fin
        (q + 1), vol i j * timeTerm i j r) = sparseCellMeasure mesh κ * (sparseCellAverage mesh κ
        (fun κ' i j ↦ η (UPrev κ' i j)) - sparseCellAverage mesh κ (fun κ' i j ↦
        η (U κ' i j (Fin.last q)))) := by
    rw [sparseCellMeasure_mul_average_sub, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib.symm.trans
      (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [← Finset.mul_sum, spTime_betaEC_entropy_collapse hq hϑ]; dsimp only [vol]; ring
  have hS_all : ∑ i, ∑ j, ∑ r : Fin (q + 1), (gllRefWeights q r * dt / 2) * (gllRefWeights p i *
        gllRefWeights p j * viscTerm i j r - 2 * gllRefWeights p i * gllRefWeights p j *
        qecTerm i j r - bdryTerm i j r) = -(dt * ∑ r : Fin (q + 1), (gllRefWeights q r / 2) *
        ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
          QIf (U κ (edgeNode p e k).1 (edgeNode p e k).2 r) (tr r e k)
            (mesh.faceNormal κ e k)) := by
    rw [sp_sum_swap_3, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    have hV0 : ∑ i, ∑ j, gllRefWeights p i * gllRefWeights p j * viscTerm i j r = 0 := by
      have h0 := congrArg ((1 / 2 : ℝ) * ·)
        (sum_sparseGraphViscosity_skew_diff_eq_zero mesh d (fun i j ↦ η (U κ i j r)) κ)
      rw [mul_zero] at h0; dsimp only [viscTerm, dirV]
      simp_rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum] at h0 ⊢
      exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring).trans h0
    have hQ0 := spSum_ec_volume_flux_diff mesh qFlux (qEC ϑ qFlux) (fun κ' i j ↦ U κ' i j r) κ
      (fun _ _ _ ↦ qEC_symm ϑ qFlux _ _ _) (fun _ _ ↦ qEC_self hϑ qFlux _ _)
    dsimp only [qecTerm, dirQ, bdryTerm]; rw [hV0, hQ0]
    simp_rw [sum_ij_edgeSide_ite_eq, mul_sub, Finset.sum_sub_distrib]; ring
  rw [hT_all, hS_all] at hsum; have hvol := sparseCellMeasure_pos mesh κ
  refine (mul_le_mul_iff_of_pos_left hvol).mp ?_
  rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hvol.ne']; linarith

private lemma spSpaceTime_entropyRatioBound_mono {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    {m' M' m M : ℝ} (hsub : Set.Icc m' M' ⊆ Set.Icc m M) :
    entropyRatioBound ϑ m' M' ≤ entropyRatioBound ϑ m M := by
  by_cases hmM : m' < M'
  · rw [entropyRatioBound_def, entropyRatioBound_def]
    refine csSup_le ⟨_, M', Set.right_mem_Icc.mpr hmM.le, m', Set.left_mem_Icc.mpr hmM.le,
      hmM.ne', rfl⟩ fun r ⟨uR, huR, uL, huL, hne, hr⟩ ↦ hr ▸
      le_csSup (bddAbove_entropyRatioSet hϑ m M) ⟨uR, hsub huR, uL, hsub huL, hne, rfl⟩
  · have hempty : { r : ℝ | ∃ uR ∈ Set.Icc m' M', ∃ uL ∈ Set.Icc m' M', uR ≠ uL ∧
        r = deriv (deriv ϑ) uR * (uR - uL) / (entropyVar ϑ uR - entropyVar ϑ uL) } = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro uR huR uL huL hne _
      exact hne (le_antisymm (huR.2.trans ((not_lt.mp hmM).trans huL.1))
        (huL.2.trans ((not_lt.mp hmM).trans huR.1)))
    rw [entropyRatioBound_def, hempty, Real.sSup_empty]; exact entropyRatioBound_nonneg hϑ m M

private lemma spGlobal_sum_of_cell_ineq {K : Type*} [Fintype K] {p q : ℕ}
    (mesh : SparseDGSEMMesh K p) (dt : ℝ) (η : ℝ → ℝ) (QIf : ℝ → ℝ → SpVec2 → ℝ)
    (UPrev : SpDGField K p) (U : SpSTField K p q)
    (hcell : ∀ κ : K, sparseCellAverage mesh κ (fun κ' i j ↦ η (U κ' i j (Fin.last q))) ≤
      sparseCellAverage mesh κ (fun κ' i j ↦ η (UPrev κ' i j)) - (dt / sparseCellMeasure mesh κ) *
        ∑ r : Fin (q + 1), (gllRefWeights q r / 2) * ∑ e : EdgeSide, ∑ k : Fin (p + 1),
          gllRefWeights p k * mesh.faceJac κ e k * QIf (U κ (edgeNode p e k).1 (edgeNode p e k).2 r)
            (sparseOuterTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k) (mesh.faceNormal κ e k))
    (hcons : ∀ κ e k (r : Fin (q + 1)),
      QIf (sparseOuterTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k)
          (U κ (edgeNode p e k).1 (edgeNode p e k).2 r) (-mesh.faceNormal κ e k) =
        -QIf (U κ (edgeNode p e k).1 (edgeNode p e k).2 r)
          (sparseOuterTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k) (mesh.faceNormal κ e k)) :
    ∑ κ : K, sparseCellMeasure mesh κ *
        sparseCellAverage mesh κ (fun κ' i j ↦ η (U κ' i j (Fin.last q))) ≤
      ∑ κ : K, sparseCellMeasure mesh κ *
        sparseCellAverage mesh κ (fun κ' i j ↦ η (UPrev κ' i j)) := by
  have hsum := Finset.sum_le_sum fun κ (_ : κ ∈ Finset.univ) ↦ by
    have hv := sparseCellMeasure_pos mesh κ; have h := mul_le_mul_of_nonneg_left (hcell κ) hv.le
    rwa [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hv.ne'] at h
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hzero : ∑ κ : K, ∑ r : Fin (q + 1), (gllRefWeights q r / 2) *
      ∑ e, ∑ k, gllRefWeights p k * mesh.faceJac κ e k *
        QIf (U κ (edgeNode p e k).1 (edgeNode p e k).2 r)
          (sparseOuterTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k) (mesh.faceNormal κ e k) =
      0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun r _ ↦ ?_; rw [← Finset.mul_sum]
    have hswap : ∑ t : K × EdgeSide × Fin (p + 1), (fun κ e k ↦ gllRefWeights p k *
        mesh.faceJac κ e k * QIf (U κ (edgeNode p e k).1 (edgeNode p e k).2 r)
          (sparseOuterTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k)
          (mesh.faceNormal κ e k)) t.1 t.2.1 t.2.2 =
        ∑ t : K × EdgeSide × Fin (p + 1), -(fun κ e k ↦ gllRefWeights p k * mesh.faceJac κ e k *
          QIf (U κ (edgeNode p e k).1 (edgeNode p e k).2 r) (sparseOuterTrace mesh
            (fun κ' i' j' ↦ U κ' i' j' r) κ e k) (mesh.faceNormal κ e k)) t.1 t.2.1 t.2.2 := by
      conv_lhs => rw [← Equiv.sum_comp (Function.Involutive.toPerm mesh.opp mesh.opp_involutive)]
      refine Finset.sum_congr rfl fun ⟨κ, e, k⟩ _ ↦ ?_; let t := mesh.opp (κ, e, k)
      have ho : sparseOuterTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) t.1 t.2.1 t.2.2 =
          U κ (edgeNode p e k).1 (edgeNode p e k).2 r := by
        rw [sparseOuterTrace_def]; exact congrArg (fun s : K × EdgeSide × Fin (p + 1) ↦
          U s.1 (edgeNode p s.2.1 s.2.2).1 (edgeNode p s.2.1 s.2.2).2 r) (mesh.opp_involutive _)
      have h1 : U t.1 (edgeNode p t.2.1 t.2.2).1 (edgeNode p t.2.1 t.2.2).2 r =
          sparseOuterTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k :=
        (sparseOuterTrace_def mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k).symm
      simp only [Function.Involutive.coe_toPerm]
      rw [mesh.opp_weight, mesh.opp_faceJac, mesh.opp_faceNormal, ho, h1, hcons κ e k r]; ring
    simp only [Finset.sum_neg_distrib, Fintype.sum_prod_type] at hswap
    rw [show ∑ x : K, ∑ x_1 : EdgeSide, ∑ x_2 : Fin (p + 1), gllRefWeights p x_2 *
        mesh.faceJac x x_1 x_2 * QIf (U x (edgeNode p x_1 x_2).1 (edgeNode p x_1 x_2).2 r)
        (sparseOuterTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) x x_1 x_2)
        (mesh.faceNormal x x_1 x_2) = 0 from by linarith, mul_zero]
  rwa [hzero, mul_zero, sub_zero] at hsum

private lemma sp_kruzkov_outside_props (hIf : ℝ → ℝ → SpVec2 → ℝ) {m M Kval : ℝ} (hmM : m ≤ M)
    (hK : Kval ∉ Set.Icc m M) : let c : ℝ := if Kval < m then 1 else -1
    (∀ u ∈ Set.Icc m M, kruzkovEntropy Kval u = c * (u - Kval)) ∧ (∀ u₁ ∈ Set.Icc m M,
      ∀ u₂ ∈ Set.Icc m M, ∀ n : SpVec2, kruzkovNumericalFlux hIf Kval u₁ u₂ n =
        c * (hIf u₁ u₂ n - hIf Kval Kval n)) := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hK; rcases hK with hKm | hMK
  · simp only [hKm, ↓reduceIte, kruzkovEntropy_apply, kruzkovNumericalFlux_apply]
    refine ⟨fun u hu ↦ by rw [abs_of_nonneg (by linarith [hu.1]), one_mul],
      fun u₁ h1 u₂ h2 n ↦ ?_⟩
    rw [max_eq_left (by linarith [h1.1]), max_eq_left (by linarith [h2.1]),
      min_eq_right (by linarith [h1.1]), min_eq_right (by linarith [h2.1]), one_mul]
  · have hnot : ¬Kval < m := fun h ↦ by linarith
    simp only [hnot, ↓reduceIte, kruzkovEntropy_apply, kruzkovNumericalFlux_apply]
    refine ⟨fun u hu ↦ by rw [abs_sub_comm, abs_of_nonneg (by linarith [hu.2])]; ring,
      fun u₁ h1 u₂ h2 n ↦ ?_⟩
    rw [max_eq_right (by linarith [h1.2]), max_eq_right (by linarith [h2.2]),
      min_eq_left (by linarith [h1.2]), min_eq_left (by linarith [h2.2])]; ring

private lemma spSpaceTime_kruzkov_outside_Icc {K : Type*} {p q : ℕ} (mesh : SparseDGSEMMesh K p)
    (hq : 1 ≤ q) {f : ℝ → SpVec2} {hIf QIf : ℝ → ℝ → SpVec2 → ℝ} {ϑ : ℝ → ℝ} {m M dt dn : ℝ}
    {d : K → ℝ} (hϑ : IsStrictConvexEntropy ϑ) {UPrev : SpDGField K p} {U : SpSTField K p q}
    (hSol : IsSparseSpaceTimeDGSEMSolution mesh q f (ecFlux ϑ f) hIf (ecTimeFlux ϑ)
      dt dn d UPrev U) (κ : K) (Kval c : ℝ) (v : SpVec2)
    (hK_ord : ∀ u ∈ Set.Icc m M, kruzkovEntropy Kval u = c * (u - Kval))
    (hUPrev : ∀ κ' i j, UPrev κ' i j ∈ Set.Icc m M) (hU : ∀ κ' i j r, U κ' i j r ∈ Set.Icc m M)
    (hQ_eq : ∀ r e k, QIf (U κ (edgeNode p e k).1 (edgeNode p e k).2 r)
        (sparseOuterTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k) (mesh.faceNormal κ e k) =
        c * hIf (U κ (edgeNode p e k).1 (edgeNode p e k).2 r) (sparseOuterTrace mesh
          (fun κ' i' j' ↦ U κ' i' j' r) κ e k) (mesh.faceNormal κ e k) -
          ⟪v, mesh.faceNormal κ e k⟫_ℝ) :
    sparseCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (U κ' i j (Fin.last q))) ≤
      sparseCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (UPrev κ' i j)) -
        (dt / sparseCellMeasure mesh κ) * ∑ r : Fin (q + 1), (gllRefWeights q r / 2) *
          ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
            QIf (U κ (edgeNode p e k).1 (edgeNode p e k).2 r)
              (sparseOuterTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k)
              (mesh.faceNormal κ e k) := by
  have hsum : ∑ i, ∑ j, ∑ r, (gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j *
        sparseSpaceTimeTimeOp q (ecTimeFlux ϑ) dn (UPrev κ i j) (U κ i j) r +
      (gllRefWeights q r * dt / 2) * (sparseDgsemResidual mesh f (ecFlux ϑ f) hIf
        (fun κ' i' j' ↦ U κ' i' j' r) κ i j + sparseDgsemGraphViscosity mesh d
        (fun κ' i' j' ↦ U κ' i' j' r) κ i j)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun r _ ↦
      (isSparseSpaceTimeDGSEMSolution_iff mesh q f (ecFlux ϑ f) hIf (ecTimeFlux ϑ) dt dn d
        UPrev U).mp hSol κ i j r
  have hT : ∑ i, ∑ j, ∑ r, gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j *
        sparseSpaceTimeTimeOp q (ecTimeFlux ϑ) dn (UPrev κ i j) (U κ i j) r =
      sparseCellMeasure mesh κ * (sparseCellAverage mesh κ (fun κ' i j ↦ U κ' i j (Fin.last q)) -
        sparseCellAverage mesh κ UPrev) := by
    simp_rw [← Finset.mul_sum, sum_sparseSpaceTimeTimeOp_eq hq (ecTimeFlux ϑ) dn _ _
      (fun _ _ ↦ ecTimeFlux_symm ϑ _ _) (fun _ ↦ ecTimeFlux_self hϑ _)]
    exact (sparseCellMeasure_mul_average_sub mesh κ (fun κ' i j ↦ U κ' i j (Fin.last q)) UPrev).symm
  have hS : ∑ i, ∑ j, ∑ r, (gllRefWeights q r * dt / 2) * (sparseDgsemResidual mesh f (ecFlux ϑ f)
        hIf (fun κ' i' j' ↦ U κ' i' j' r) κ i j + sparseDgsemGraphViscosity mesh d
        (fun κ' i' j' ↦ U κ' i' j' r) κ i j) =
      dt * ∑ r, (gllRefWeights q r / 2) * ∑ e, ∑ k, gllRefWeights p k * mesh.faceJac κ e k *
        hIf (U κ (edgeNode p e k).1 (edgeNode p e k).2 r)
          (sparseOuterTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k)
          (mesh.faceNormal κ e k) := by
    rw [sp_sum_swap_3, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_sparseDgsemGraphViscosity_eq_zero,
      add_zero]
    rw [sum_sparseDgsemResidual_eq mesh f (ecFlux ϑ f) hIf (fun κ' i' j' ↦ U κ' i' j' r) κ
      (fun _ _ _ ↦ by rw [mesh.nXi_symm, ecFlux_symm]) (fun _ _ _ ↦ by
        rw [mesh.nEta_symm, ecFlux_symm]) (fun _ _ _ ↦ ecFlux_self hϑ _ _ _)]; ring
  simp_rw [Finset.sum_add_distrib] at hsum; rw [hT, hS] at hsum
  have hdiv := congrArg (· / sparseCellMeasure mesh κ) hsum
  rw [zero_div, add_div, mul_div_cancel_left₀ _ (sparseCellMeasure_pos mesh κ).ne',
    mul_div_right_comm] at hdiv
  have havg : ∀ A : SpDGField K p, (∀ i j, A κ i j ∈ Set.Icc m M) → sparseCellAverage mesh κ
      (fun κ' i j ↦ kruzkovEntropy Kval (A κ' i j)) = c * (sparseCellAverage mesh κ A - Kval) :=
    fun A hA ↦ (by
      rw [sparseCellAverage_def, sparseCellAverage_def]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [hK_ord _ (hA i j)] :
      sparseCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (A κ' i j)) =
        sparseCellAverage mesh κ (fun κ' i j ↦ c * (A κ' i j - Kval))).trans
      (sparseCellAverage_affine mesh κ c Kval A)
  rw [havg _ (fun i j ↦ hU κ i j (Fin.last q)), havg UPrev (fun i j ↦ hUPrev κ i j),
    show sparseCellAverage mesh κ (fun κ' i j ↦ U κ' i j (Fin.last q)) =
      sparseCellAverage mesh κ UPrev - (dt / sparseCellMeasure mesh κ) * ∑ r,
        (gllRefWeights q r / 2) * ∑ e, ∑ k, gllRefWeights p k * mesh.faceJac κ e k *
          hIf (U κ (edgeNode p e k).1 (edgeNode p e k).2 r) (sparseOuterTrace mesh
            (fun κ' i' j' ↦ U κ' i' j' r) κ e k) (mesh.faceNormal κ e k) by linarith]
  simp_rw [hQ_eq, mul_sub, Finset.sum_sub_distrib, spSum_face_const_flux_eq_zero mesh v κ,
    sub_zero, mul_left_comm (gllRefWeights p _ * mesh.faceJac κ _ _) c, ← Finset.mul_sum,
    mul_left_comm (gllRefWeights q _ / 2) c, ← Finset.mul_sum]; exact le_of_eq (by ring)

/-- **Theorem 4.2 (Sparse Low-Order Well-Posedness, `rk:sparse_low_order`,
`th:exist_uniq_sol_stDGSEM_GV`)**: for `0 < dt` and sparse graph viscosities `d, dn` satisfying
the admissibility thresholds, the sparse low-order space-time implicit DGSEM admits a unique
`[m, M]`-valued solution `U`. -/
theorem existsUnique_sparseSpaceTimeDGSEMSolution {K : Type*} {p q : ℕ}
    (mesh : SparseDGSEMMesh K p) (hq : 1 ≤ q) {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {ϑ : ℝ → ℝ}
    {m M Lf L₁ L₂ dt dn : ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    (hf : IsFluxLipschitzOn f m M Lf) (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    (hdt : 0 < dt) (d : K → ℝ)
    (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio p ≤ d κ)
    (hdn : 2 * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio q ≤ dn)
    (UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M) :
    ∃! U : K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ,
      (∀ κ i j r, U κ i j r ∈ Set.Icc m M) ∧
        IsSparseSpaceTimeDGSEMSolution mesh q f (ecFlux ϑ f) hIf (ecTimeFlux ϑ)
          dt dn d UPrev U := by
  obtain ⟨U, hU_mem, hU_sol⟩ := exists_sparseSpaceTimeDGSEMSolution_mem_Icc mesh hq hϑ hf hMono
    hdt.le d hd hdn UPrev hUPrev
  exact ⟨U, ⟨hU_mem, hU_sol⟩, fun W ⟨hW_mem, hW_sol⟩ ↦
    unique_sparseSpaceTimeDGSEMSolution_mem_Icc mesh hq hϑ hf hMono hdt d hd hdn UPrev W U hW_mem
      hU_mem hW_sol hU_sol⟩

/-- **Corollary 4.3 (`th:corollary_MP_st_DGSEM`, sub-interval form for sparse low-order
operators)**: if `[m', M'] ⊆ [m, M]` and `UPrev` takes all values in `[m', M']`, then any
`[m, M]`-valued solution `U` to the sparse low-order space-time DGSEM takes all values in
`[m', M']`. -/
theorem sparseSpaceTime_mem_Icc_of_sub {K : Type*} {p q : ℕ} (mesh : SparseDGSEMMesh K p)
    (hq : 1 ≤ q) {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {ϑ : ℝ → ℝ}
    {m M m' M' Lf L₁ L₂ dt dn : ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    (hf : IsFluxLipschitzOn f m M Lf) (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    (hdt : 0 < dt) (d : K → ℝ)
    (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio p ≤ d κ)
    (hdn : 2 * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio q ≤ dn)
    (hsub : Set.Icc m' M' ⊆ Set.Icc m M)
    {UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m' M')
    {U : K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ}
    (hU_mem : ∀ κ i j r, U κ i j r ∈ Set.Icc m M)
    (hSol : IsSparseSpaceTimeDGSEMSolution mesh q f (ecFlux ϑ f) hIf (ecTimeFlux ϑ)
      dt dn d UPrev U) :
    ∀ κ i j r, U κ i j r ∈ Set.Icc m' M' := by
  have hLf : 0 ≤ Lf := ((isFluxLipschitzOn_iff f m M Lf).mp hf).1
  have hLu_mono : entropyRatioBound ϑ m' M' ≤ entropyRatioBound ϑ m M :=
    spSpaceTime_entropyRatioBound_mono hϑ hsub
  have hd' : ∀ κ, 4 * Lf * entropyRatioBound ϑ m' M' * sparseMaxOffDiagDiffRatio p ≤ d κ :=
    fun κ ↦
      calc 4 * Lf * entropyRatioBound ϑ m' M' * sparseMaxOffDiagDiffRatio p
        _ ≤ 4 * Lf * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio p :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLu_mono (by positivity))
              (sparseMaxOffDiagDiffRatio_nonneg p)
        _ ≤ d κ := hd κ
  have hdn' : 2 * entropyRatioBound ϑ m' M' * sparseMaxOffDiagDiffRatio q ≤ dn :=
    calc 2 * entropyRatioBound ϑ m' M' * sparseMaxOffDiagDiffRatio q
      _ ≤ 2 * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio q :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLu_mono (by norm_num))
            (sparseMaxOffDiagDiffRatio_nonneg q)
      _ ≤ dn := hdn
  obtain ⟨W, hW_mem, hW_sol⟩ := exists_sparseSpaceTimeDGSEMSolution_mem_Icc mesh hq hϑ
    (hf.mono hsub) (hMono.mono hsub) hdt.le d hd' hdn' UPrev hUPrev
  have hUW := unique_sparseSpaceTimeDGSEMSolution_mem_Icc mesh hq hϑ hf hMono hdt d hd hdn UPrev U W
    hU_mem (fun κ i j r ↦ hsub (hW_mem κ i j r)) hSol hW_sol
  subst hUW; exact hW_mem

/-- **Corollary 4.3 (`th:corollary_MP_st_DGSEM`, finite-mesh global min/max form for sparse
low-order operators)**: on a finite nonempty mesh, every `[m, M]`-valued solution satisfies
`min_{κ', k, l} UPrev_{κ'}^{kl} ≤ U_κ^{ij, r} ≤ max_{κ', k, l} UPrev_{κ'}^{kl}`. -/
theorem sparseSpaceTime_min_max_fintype {K : Type*} [Fintype K] [Nonempty K]
    {p q : ℕ} (mesh : SparseDGSEMMesh K p) (hq : 1 ≤ q)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {ϑ : ℝ → ℝ}
    {m M Lf L₁ L₂ dt dn : ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    (hf : IsFluxLipschitzOn f m M Lf) (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    (hdt : 0 < dt) (d : K → ℝ)
    (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio p ≤ d κ)
    (hdn : 2 * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio q ≤ dn)
    {UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M)
    {U : K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ}
    (hU_mem : ∀ κ i j r, U κ i j r ∈ Set.Icc m M)
    (hSol : IsSparseSpaceTimeDGSEMSolution mesh q f (ecFlux ϑ f) hIf (ecTimeFlux ϑ)
      dt dn d UPrev U) :
    let m' : ℝ := Finset.univ.inf' Finset.univ_nonempty
      (fun t : K × Fin (p + 1) × Fin (p + 1) ↦ UPrev t.1 t.2.1 t.2.2)
    let M' : ℝ := Finset.univ.sup' Finset.univ_nonempty
      (fun t : K × Fin (p + 1) × Fin (p + 1) ↦ UPrev t.1 t.2.1 t.2.2)
    ∀ κ i j r, m' ≤ U κ i j r ∧ U κ i j r ≤ M' := by
  intro m' M'
  let fU : K × Fin (p + 1) × Fin (p + 1) → ℝ := fun t ↦ UPrev t.1 t.2.1 t.2.2
  have hsub : Set.Icc m' M' ⊆ Set.Icc m M := Set.Icc_subset_Icc
    (Finset.le_inf' Finset.univ_nonempty fU fun t _ ↦ (hUPrev t.1 t.2.1 t.2.2).1)
    (Finset.sup'_le Finset.univ_nonempty fU fun t _ ↦ (hUPrev t.1 t.2.1 t.2.2).2)
  have hUPrev' : ∀ κ i j, UPrev κ i j ∈ Set.Icc m' M' := fun κ i j ↦
    ⟨Finset.inf'_le fU (Finset.mem_univ (κ, i, j)), Finset.le_sup' fU (Finset.mem_univ (κ, i, j))⟩
  exact sparseSpaceTime_mem_Icc_of_sub mesh hq hϑ hf hMono hdt d hd hdn hsub hUPrev' hU_mem hSol

/-- **Theorem 4.4 (`th:ES_sol_st_DGSEM`, sparse low-order operators)**: every `[m, M]`-valued
solution to the sparse low-order space-time implicit DGSEM satisfies the discrete cellwise entropy
inequality for every smooth convex entropy pair `(η, qFlux)` on `[m, M]`. -/
theorem sparseSpaceTime_entropy_ineq {K : Type*} {p q : ℕ} (mesh : SparseDGSEMMesh K p)
    (hq : 1 ≤ q) {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {ϑ η : ℝ → ℝ}
    {qFlux : ℝ → EuclideanSpace ℝ (Fin 2)} {m M Lf L₁ L₂ dt dn : ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (hf : IsFluxLipschitzOn f m M Lf)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    (hPair : IsSmoothEntropyPair f m M η qFlux) (hdt : 0 ≤ dt) (d : K → ℝ)
    (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio p ≤ d κ)
    (hdn : 2 * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio q ≤ dn)
    {UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    {U : K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ}
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M)
    (hU : ∀ κ i j r, U κ i j r ∈ Set.Icc m M)
    (hSol : IsSparseSpaceTimeDGSEMSolution mesh q f (ecFlux ϑ f) hIf (ecTimeFlux ϑ)
      dt dn d UPrev U) (κ : K) :
    sparseCellAverage mesh κ (fun κ' i j ↦ η (U κ' i j (Fin.last q))) ≤
      sparseCellAverage mesh κ (fun κ' i j ↦ η (UPrev κ' i j)) -
        (dt / sparseCellMeasure mesh κ) *
          ∑ r : Fin (q + 1), (gllRefWeights q r / 2) *
            ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
              numericalEntropyFlux f qFlux hIf η m M
                (U κ (edgeNode p e k).1 (edgeNode p e k).2 r)
                (sparseOuterTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k)
                (mesh.faceNormal κ e k) := by
  obtain ⟨hη_conv, hη_cont⟩ := convexOn_of_isSmoothEntropyPair hPair
  obtain ⟨hcd, hη''_nn, hq_ibp⟩ := (isSmoothEntropyPair_iff f m M η qFlux).mp hPair
  have hcd1 : ContDiff ℝ 1 (deriv η) := (contDiff_succ_iff_deriv.mp hcd).2.2
  have hη''_cont : ContinuousOn (deriv (deriv η)) (Set.Icc m M) :=
    (hcd1.continuous_deriv le_rfl).continuousOn
  have hq_const : Lf = 0 → ∀ u ∈ Set.Icc m M, ∀ w ∈ Set.Icc m M, qFlux w = qFlux u := by
    rintro rfl u hu w hw
    have hqb := hq_ibp u hu w hw
    rw [sp_flux_const_on_Icc_of_Lf_zero hf hw hu, intervalIntegral.integral_congr
        (g := fun x ↦ deriv (deriv η) x • f u) fun x hx ↦ by
          rw [sp_flux_const_on_Icc_of_Lf_zero hf (Set.uIcc_subset_Icc hu hw hx) hu],
      intervalIntegral.integral_smul_const, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ (hcd1.differentiable one_ne_zero).differentiableAt.hasDerivAt)
        ((hcd1.continuous_deriv le_rfl).intervalIntegrable u w), sub_smul] at hqb
    exact sub_eq_zero.mp (by rw [hqb]; abel)
  refine spConvex_entropy_core mesh hq hϑ hf hMono hdt d hd hdn hη_conv hη_cont hq_const
    (fun u hu n hn ↦ numericalEntropyFlux_self_of_ibp (hMono.toScalar hn)
      (fun x _ ↦ (hcd1.differentiable one_ne_zero).differentiableAt.hasDerivAt.hasDerivWithinAt)
      hη''_cont hu ?_)
    (fun uL huL uR huR α hα hL n hn ↦ hec_over_fan_entropy hϑ hf hPair hn hα hL huL huR)
    (fun u hu uExt huExt α hα hCFL n hn ↦ threePointStep_entropy_le_of_contDiff
      (hMono.toScalar hn) hα hCFL hcd hη''_nn hu hu huExt) hUPrev hU hSol κ
  have hint : IntervalIntegrable (fun w ↦ deriv (deriv η) w • f w) volume m u :=
    ((hη''_cont.smul (continuousOn_of_isFluxLipschitzOn hf)).mono
      (Set.uIcc_subset_Icc ⟨le_rfl, hu.1.trans hu.2⟩ hu)).intervalIntegrable
  have hlin : ⟪∫ w in m..u, deriv (deriv η) w • f w, n⟫_ℝ =
      ∫ w in m..u, deriv (deriv η) w * ⟪f w, n⟫_ℝ := by
    have hcomp := (innerSL ℝ n).intervalIntegral_comp_comm hint
    simp only [innerSL_apply_apply] at hcomp; rw [real_inner_comm, ← hcomp]
    exact intervalIntegral.integral_congr fun _ _ ↦ by rw [real_inner_smul_right, real_inner_comm n]
  rw [hq_ibp m ⟨le_rfl, hu.1.trans hu.2⟩ u hu, inner_sub_left, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, hlin]

/-- Global discrete entropy stability for every smooth convex entropy pair `(η, qFlux)` on any
finite watertight mesh `[Fintype K]` for the sparse low-order space-time DGSEM. -/
theorem sparseSpaceTime_entropy_ineq_global {K : Type*} [Fintype K] {p q : ℕ}
    (mesh : SparseDGSEMMesh K p) (hq : 1 ≤ q) {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {ϑ η : ℝ → ℝ}
    {qFlux : ℝ → EuclideanSpace ℝ (Fin 2)} {m M Lf L₁ L₂ dt dn : ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (hf : IsFluxLipschitzOn f m M Lf)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    (hPair : IsSmoothEntropyPair f m M η qFlux) (hdt : 0 ≤ dt) (d : K → ℝ)
    (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio p ≤ d κ)
    (hdn : 2 * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio q ≤ dn)
    {UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    {U : K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ}
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M)
    (hU : ∀ κ i j r, U κ i j r ∈ Set.Icc m M)
    (hSol : IsSparseSpaceTimeDGSEMSolution mesh q f (ecFlux ϑ f) hIf (ecTimeFlux ϑ)
      dt dn d UPrev U) :
    ∑ κ : K, sparseCellMeasure mesh κ *
        sparseCellAverage mesh κ (fun κ' i j ↦ η (U κ' i j (Fin.last q))) ≤
      ∑ κ : K, sparseCellMeasure mesh κ *
        sparseCellAverage mesh κ (fun κ' i j ↦ η (UPrev κ' i j)) :=
  spGlobal_sum_of_cell_ineq mesh dt η (numericalEntropyFlux f qFlux hIf η m M) UPrev U
    (sparseSpaceTime_entropy_ineq mesh hq hϑ hf hMono hPair hdt d hd hdn hUPrev hU hSol)
    fun κ e k r ↦ numericalEntropyFlux_conservative (hMono.toScalar (mesh.faceNormal_norm κ e k))
      (hU _ _ _ r) (sparseOuterTrace_mem_Icc mesh (fun κ' i j ↦ hU κ' i j r) κ e k)

/-- **Kružkov entropy inequality (sparse low-order operators, Section 4 remark, L995–998 &
L1006–1009)**: for `Kval ∈ [m, M]`, any `[m, M]`-valued solution to the sparse low-order
space-time implicit DGSEM satisfies the discrete cellwise Kružkov entropy inequality. -/
theorem sparseSpaceTime_kruzkov_ineq {K : Type*} {p q : ℕ} (mesh : SparseDGSEMMesh K p)
    (hq : 1 ≤ q) {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {ϑ : ℝ → ℝ}
    {m M Lf L₁ L₂ dt dn : ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    (hf : IsFluxLipschitzOn f m M Lf) (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    (hdt : 0 ≤ dt) (d : K → ℝ)
    (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio p ≤ d κ)
    (hdn : 2 * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio q ≤ dn)
    {UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    {U : K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ}
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M)
    (hU : ∀ κ i j r, U κ i j r ∈ Set.Icc m M)
    (hSol : IsSparseSpaceTimeDGSEMSolution mesh q f (ecFlux ϑ f) hIf (ecTimeFlux ϑ)
      dt dn d UPrev U)
    {Kval : ℝ} (hK : Kval ∈ Set.Icc m M) (κ : K) :
    sparseCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (U κ' i j (Fin.last q))) ≤
      sparseCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (UPrev κ' i j)) -
        (dt / sparseCellMeasure mesh κ) *
          ∑ r : Fin (q + 1), (gllRefWeights q r / 2) *
            ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
              kruzkovNumericalFlux hIf Kval
                (U κ (edgeNode p e k).1 (edgeNode p e k).2 r)
                (sparseOuterTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k)
                (mesh.faceNormal κ e k) := by
  obtain ⟨hconv, hcont⟩ := convexOn_kruzkovEntropy m M Kval
  refine spConvex_entropy_core mesh hq hϑ hf hMono hdt d hd hdn hconv hcont
    (fun h0 u hu w hw ↦ by
      simp only [kruzkovFlux_apply, sp_flux_const_on_Icc_of_Lf_zero (h0 ▸ hf) hw hK,
        sp_flux_const_on_Icc_of_Lf_zero (h0 ▸ hf) hu hK, sub_self, smul_zero])
    (fun u hu n hn ↦ by
      simpa only [kruzkovFlux_apply] using kruzkovNumericalFlux_self (hMono.toScalar hn) hu hK)
    (fun uL huL uR huR α hα hL n hn ↦ hec_over_fan_kruzkov hϑ hf hn hα hL huL huR Kval)
    (fun u hu uExt huExt α hα hCFL n hn ↦ by
      simpa only [kruzkovEntropy_apply] using
        threePointStep_kruzkov_le (hMono.toScalar hn) hα hCFL hu hu huExt Kval) hUPrev hU hSol κ

/-- Arbitrary-threshold cellwise Kružkov entropy inequality for any `Kval : ℝ` on sparse
low-order operators, assuming diagonal consistency of `hIf` at `Kval`. -/
theorem sparseSpaceTime_kruzkov_ineq_of_consistent {K : Type*} {p q : ℕ}
    (mesh : SparseDGSEMMesh K p) (hq : 1 ≤ q) {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {ϑ : ℝ → ℝ}
    {m M Lf L₁ L₂ dt dn : ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    (hf : IsFluxLipschitzOn f m M Lf) (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    (hdt : 0 ≤ dt) (d : K → ℝ)
    (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio p ≤ d κ)
    (hdn : 2 * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio q ≤ dn)
    {UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    {U : K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ}
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M)
    (hU : ∀ κ i j r, U κ i j r ∈ Set.Icc m M)
    (hSol : IsSparseSpaceTimeDGSEMSolution mesh q f (ecFlux ϑ f) hIf (ecTimeFlux ϑ)
      dt dn d UPrev U)
    (Kval : ℝ)
    (hKcons : ∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 → hIf Kval Kval n = ⟪f Kval, n⟫_ℝ)
    (κ : K) :
    sparseCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (U κ' i j (Fin.last q))) ≤
      sparseCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (UPrev κ' i j)) -
        (dt / sparseCellMeasure mesh κ) *
          ∑ r : Fin (q + 1), (gllRefWeights q r / 2) *
            ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
              kruzkovNumericalFlux hIf Kval
                (U κ (edgeNode p e k).1 (edgeNode p e k).2 r)
                (sparseOuterTrace mesh (fun κ' i' j' ↦ U κ' i' j' r) κ e k)
                (mesh.faceNormal κ e k) := by
  by_cases hK : Kval ∈ Set.Icc m M
  · exact sparseSpaceTime_kruzkov_ineq mesh hq hϑ hf hMono hdt d hd hdn hUPrev hU hSol hK κ
  obtain ⟨hk1, hk2⟩ := sp_kruzkov_outside_props hIf ((hUPrev κ 0 0).1.trans (hUPrev κ 0 0).2) hK
  refine spSpaceTime_kruzkov_outside_Icc mesh hq hϑ hSol κ Kval (if Kval < m then 1 else -1)
    ((if Kval < m then (1 : ℝ) else -1) • f Kval) hk1 hUPrev hU fun r e k ↦ ?_
  rw [hk2 _ (hU κ (edgeNode p e k).1 (edgeNode p e k).2 r) _
      (sparseOuterTrace_mem_Icc mesh (fun κ' i j ↦ hU κ' i j r) κ e k),
    hKcons _ (mesh.faceNormal_norm κ e k), real_inner_smul_left]; ring

/-- Global Kružkov entropy stability for any threshold `Kval : ℝ` on any finite watertight mesh
`[Fintype K]` for the sparse low-order space-time DGSEM. -/
theorem sparseSpaceTime_kruzkov_ineq_global {K : Type*} [Fintype K] {p q : ℕ}
    (mesh : SparseDGSEMMesh K p) (hq : 1 ≤ q) {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {ϑ : ℝ → ℝ}
    {m M Lf L₁ L₂ dt dn : ℝ} (hϑ : IsStrictConvexEntropy ϑ)
    (hf : IsFluxLipschitzOn f m M Lf) (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    (hdt : 0 ≤ dt) (d : K → ℝ)
    (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio p ≤ d κ)
    (hdn : 2 * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio q ≤ dn)
    {UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    {U : K → Fin (p + 1) → Fin (p + 1) → Fin (q + 1) → ℝ}
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M)
    (hU : ∀ κ i j r, U κ i j r ∈ Set.Icc m M)
    (hSol : IsSparseSpaceTimeDGSEMSolution mesh q f (ecFlux ϑ f) hIf (ecTimeFlux ϑ)
      dt dn d UPrev U)
    (Kval : ℝ) :
    ∑ κ : K, sparseCellMeasure mesh κ *
        sparseCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (U κ' i j (Fin.last q))) ≤
      ∑ κ : K, sparseCellMeasure mesh κ *
        sparseCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (UPrev κ' i j)) := by
  by_cases hK_ne : Nonempty K; swap
  · have := not_nonempty_iff.mp hK_ne; simp only [Finset.univ_eq_empty, Finset.sum_empty, le_refl]
  obtain ⟨κ₀⟩ := hK_ne; have hmM : m ≤ M := (hUPrev κ₀ 0 0).1.trans (hUPrev κ₀ 0 0).2
  by_cases hK : Kval ∈ Set.Icc m M
  · exact spGlobal_sum_of_cell_ineq mesh dt (kruzkovEntropy Kval)
      (kruzkovNumericalFlux hIf Kval) UPrev U (sparseSpaceTime_kruzkov_ineq mesh hq hϑ hf
        hMono hdt d hd hdn hUPrev hU hSol hK) fun κ e k r ↦ kruzkovNumericalFlux_conservative
        (hMono.toScalar (mesh.faceNormal_norm κ e k)) (hU _ _ _ r)
        (sparseOuterTrace_mem_Icc mesh (fun κ' i j ↦ hU κ' i j r) κ e k) hK
  refine spGlobal_sum_of_cell_ineq mesh dt (kruzkovEntropy Kval)
    (fun a b n ↦ (if Kval < m then (1 : ℝ) else -1) * hIf a b n) UPrev U
    (fun κ ↦ spSpaceTime_kruzkov_outside_Icc mesh hq hϑ (QIf := fun a b n ↦
        (if Kval < m then (1 : ℝ) else -1) * hIf a b n) hSol κ Kval
      (if Kval < m then 1 else -1) 0 (sp_kruzkov_outside_props hIf hmM hK).1 hUPrev hU
      fun _ _ _ ↦ by rw [inner_zero_left, sub_zero]) fun κ e k r ↦ by
    rw [(hMono.toScalar (mesh.faceNormal_norm κ e k)).conservative (hU _ _ _ r)
      (sparseOuterTrace_mem_Icc mesh (fun κ' i j ↦ hU κ' i j r) κ e k)]; ring

end SparseMainTheorems

end Papers.arxiv_2406_14317
