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

public import Papers.arxiv_2406_14317.SparseBackwardEulerCore
public import Papers.arxiv_2406_14317.SparseBackwardEulerUniq

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Sparse Low-Order Backward Euler Implicit DGSEM

Formalizes the backward Euler part of Remark `rk:sparse_low_order` (`arXiv:2406.14317`,
L1006–1009), proving Theorem 3.2 (`sparseBackwardEuler_exist_uniq_mem_Icc`), Corollary 3.3
(`sparseBackwardEuler_mem_Icc_of_sub`, `sparseBackwardEuler_min_max_fintype`), Theorem 3.4
(`sparseBackwardEuler_entropy_ineq`, `sparseBackwardEuler_entropy_ineq_global`), and Kružkov
entropy stability (`sparseBackwardEuler_kruzkov_ineq`, `sparseBackwardEuler_kruzkov_ineq_global`)
when `sparseStiffness p` (`Q̂^p`) and `sparseDiffMatrix p` (`D̂^p`) replace `Q^p` and `D^p`. All
declarations rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2406_14317

open MeasureTheory Set Filter
open scoped InnerProductSpace RealInnerProductSpace Topology NNReal Matrix
open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin
open NumericalAnalysis.FiniteVolume

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)
private abbrev DGField (K : Type*) (p : ℕ) := K → Fin (p + 1) → Fin (p + 1) → ℝ

/-! ### Public Sparse Backward Euler Theorems (`rk:sparse_low_order`) -/

section SparseMainTheorems

private lemma sparse_global_sum_of_cell_ineq {K : Type*} [Fintype K] {p : ℕ}
    (mesh : SparseDGSEMMesh K p) {dt : ℝ} {η : ℝ → ℝ} {QIf : ℝ → ℝ → Vec2 → ℝ}
    {UPrev UNext : DGField K p}
    (hCell : ∀ κ : K, sparseCellAverage mesh κ (fun κ' i j ↦ η (UNext κ' i j)) ≤
      sparseCellAverage mesh κ (fun κ' i j ↦ η (UPrev κ' i j)) -
        (dt / sparseCellMeasure mesh κ) * ∑ e : EdgeSide, ∑ k : Fin (p + 1),
          gllRefWeights p k * mesh.faceJac κ e k *
            QIf (UNext κ (edgeNode p e k).1 (edgeNode p e k).2) (sparseOuterTrace mesh UNext κ e k)
              (mesh.faceNormal κ e k))
    (hCons : ∀ κ e k, QIf (sparseOuterTrace mesh UNext κ e k) (UNext κ (edgeNode p e k).1
        (edgeNode p e k).2) (-mesh.faceNormal κ e k) = -QIf (UNext κ (edgeNode p e k).1
        (edgeNode p e k).2) (sparseOuterTrace mesh UNext κ e k) (mesh.faceNormal κ e k)) :
    ∑ κ : K, sparseCellMeasure mesh κ *
        sparseCellAverage mesh κ (fun κ' i j ↦ η (UNext κ' i j)) ≤
      ∑ κ : K, sparseCellMeasure mesh κ *
        sparseCellAverage mesh κ (fun κ' i j ↦ η (UPrev κ' i j)) := by
  have hsum := Finset.sum_le_sum fun κ (_ : κ ∈ Finset.univ) ↦ by
    have hm := mul_le_mul_of_nonneg_left (hCell κ) (sparseCellMeasure_pos mesh κ).le
    rwa [mul_sub, ← mul_assoc, mul_div_cancel₀ _ (sparseCellMeasure_pos mesh κ).ne'] at hm
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  let g (t : K × EdgeSide × Fin (p + 1)) := gllRefWeights p t.2.2 * mesh.faceJac t.1 t.2.1 t.2.2 *
    QIf (UNext t.1 (edgeNode p t.2.1 t.2.2).1 (edgeNode p t.2.1 t.2.2).2)
      (sparseOuterTrace mesh UNext t.1 t.2.1 t.2.2) (mesh.faceNormal t.1 t.2.1 t.2.2)
  have hswap : ∑ t, g t = ∑ t, -g t := by
    conv_lhs =>
      rw [← Equiv.sum_comp (Function.Involutive.toPerm mesh.opp mesh.opp_involutive) g]
    refine Finset.sum_congr rfl fun ⟨κ, e, k⟩ _ ↦ ?_
    simp only [Function.Involutive.coe_toPerm, g, mesh.opp_weight, mesh.opp_faceJac,
      mesh.opp_faceNormal, show sparseOuterTrace mesh UNext (mesh.opp (κ, e, k)).1
        (mesh.opp (κ, e, k)).2.1 (mesh.opp (κ, e, k)).2.2 = UNext κ (edgeNode p e k).1
        (edgeNode p e k).2 by rw [sparseOuterTrace_def, mesh.opp_involutive],
      show UNext (mesh.opp (κ, e, k)).1 (edgeNode p (mesh.opp (κ, e, k)).2.1
        (mesh.opp (κ, e, k)).2.2).1 (edgeNode p (mesh.opp (κ, e, k)).2.1
        (mesh.opp (κ, e, k)).2.2).2 = sparseOuterTrace mesh UNext κ e k from
        (sparseOuterTrace_def mesh UNext κ e k).symm, hCons κ e k]; ring
  have h0 : ∑ t : K × EdgeSide × Fin (p + 1), g t = 0 := by
    rw [Finset.sum_neg_distrib] at hswap; linarith
  simp_rw [Fintype.sum_prod_type] at h0
  change _ ≤ _ - dt * (∑ t1, ∑ t2, ∑ t3, g (t1, t2, t3)) at hsum
  rwa [h0, mul_zero, sub_zero] at hsum

private lemma sparse_qEC_const {ϑ : ℝ → ℝ} (hϑ : IsStrictConvexEntropy ϑ) {q : ℝ → Vec2}
    {m M uL uR : ℝ} (hq : ∀ w ∈ Set.Icc m M, q w = q uL) (huL : uL ∈ Set.Icc m M)
    (huR : uR ∈ Set.Icc m M) (n : Vec2) : qEC ϑ q uL uR n = ⟪q uL, n⟫_ℝ := by
  rw [qEC_eq_ecFlux, ecFlux_apply]
  calc ∫ θ in (0 : ℝ)..1,
        ⟪q (entropyInv ϑ (θ * entropyVar ϑ uR + (1 - θ) * entropyVar ϑ uL)), n⟫_ℝ
      = ∫ _ in (0 : ℝ)..1, ⟪q uL, n⟫_ℝ := intervalIntegral.integral_congr fun θ hθ ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hθ
          rw [hq _ (Set.uIcc_subset_Icc huL huR (entropyInv_mem_uIcc hϑ hθ))]
    _ = ⟪q uL, n⟫_ℝ := by simp

private lemma sparse_hd_props {K : Type*} {p : ℕ} (hp : 1 ≤ p) {ϑ : ℝ → ℝ}
    {f : ℝ → Vec2} {m M Lf : ℝ} (hϑ : IsStrictConvexEntropy ϑ) (hf : IsFluxLipschitzOn f m M Lf)
    {d : K → ℝ} (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio p ≤ d κ) :
    (∀ κ, 0 ≤ d κ) ∧ (m < M → ∀ κ, d κ = 0 → Lf = 0) ∧
      (m < M → ∀ κ uL uR ωk D, uL ∈ Set.Icc m M → uR ∈ Set.Icc m M → 0 < ωk →
        |D| ≤ sparseMaxOffDiagDiffRatio p * ωk →
        Lf * (8 * betaEC ϑ uL uR * |D|) ≤ d κ * ωk) := by
  have hLf_nn := ((isFluxLipschitzOn_iff f m M Lf).mp hf).1
  have hRatio := entropyRatioBound_nonneg hϑ m M
  have hDiff := sparseMaxOffDiagDiffRatio_nonneg p
  refine ⟨fun κ ↦ le_trans (by positivity) (hd κ),
    fun hm κ h0 ↦ by
      have h4 := hd κ; rw [h0] at h4
      nlinarith [mul_pos (zero_lt_one.trans_le (one_le_entropyRatioBound hϑ hm))
        (sparseMaxOffDiagDiffRatio_pos hp)],
    fun hm κ uL uR ωk D _ _ hωk hD ↦ ?_⟩
  have hLu := one_le_entropyRatioBound hϑ hm; have hβ2 := (betaEC_pos_and_le_half hϑ uL uR).2
  have hbd1 : 8 * betaEC ϑ uL uR * |D| ≤ 4 * sparseMaxOffDiagDiffRatio p * ωk := by
    nlinarith [abs_nonneg D]
  have hbd2 : 4 * Lf * sparseMaxOffDiagDiffRatio p ≤ d κ := by
    nlinarith [mul_nonneg hLf_nn hDiff, hd κ]
  nlinarith [mul_le_mul_of_nonneg_left hbd1 hLf_nn, mul_le_mul_of_nonneg_right hbd2 hωk.le]

private lemma sparse_convex_entropy_of_threshold {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    {f qFlux : ℝ → Vec2} {hIf QIf : ℝ → ℝ → Vec2 → ℝ} {ϑ η : ℝ → ℝ} {m M Lf L₁ L₂ dt : ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (hf : IsFluxLipschitzOn f m M Lf)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (hdt : 0 < dt) {d : K → ℝ}
    (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio p ≤ d κ)
    (hη_conv : ConvexOn ℝ (Set.Icc m M) η) (hη_cont : ContinuousOn η (Set.Icc m M))
    (hq_const : Lf = 0 → ∀ u ∈ Set.Icc m M, ∀ w ∈ Set.Icc m M, qFlux w = qFlux u)
    (hQIf_self : ∀ u ∈ Set.Icc m M, ∀ n : Vec2, ‖n‖ = 1 → QIf u u n = ⟪qFlux u, n⟫_ℝ)
    (hFan : ∀ uL ∈ Set.Icc m M, ∀ uR ∈ Set.Icc m M, ∀ α > 0, Lf ≤ α → ∀ n : Vec2, n ≠ 0 →
      η (calU ϑ f uL uR n α) ≤ (η uL + olEta ϑ η uL uR) / 2 -
        (qEC ϑ qFlux uL uR n - ⟪qFlux uL, n⟫_ℝ) / (2 * α * ‖n‖))
    (hBdry : ∀ u ∈ Set.Icc m M, ∀ uExt ∈ Set.Icc m M, ∀ α > 0, L₁ + L₂ ≤ 2 * α → ∀ n : Vec2,
      ‖n‖ = 1 → η (threePointStep hIf u u uExt n α) ≤ η u - (QIf u uExt n - QIf u u n) / (2 * α))
    {UPrev U : DGField K p}
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M) (hU : ∀ κ i j, U κ i j ∈ Set.Icc m M)
    (hSol : IsSparseBackwardEulerDGSEMSolution mesh f (ecFlux ϑ f) hIf dt d UPrev U) (κ : K) :
    sparseCellAverage mesh κ (fun κ' i j ↦ η (U κ' i j)) ≤
      sparseCellAverage mesh κ (fun κ' i j ↦ η (UPrev κ' i j)) -
        (dt / sparseCellMeasure mesh κ) * ∑ e : EdgeSide, ∑ k : Fin (p + 1),
          gllRefWeights p k * mesh.faceJac κ e k * QIf (U κ (edgeNode p e k).1 (edgeNode p e k).2)
            (sparseOuterTrace mesh U κ e k) (mesh.faceNormal κ e k) := by
  have hmM : m ≤ M := (hUPrev κ 0 0).1.trans (hUPrev κ 0 0).2
  obtain ⟨hd_nn, hd0, hCFL_ec⟩ := sparse_hd_props mesh.hp hϑ hf hd
  obtain ⟨βMin, hβ_pos, _, hβ_min⟩ := exists_betaEC_pos_lower_bound hϑ hmM
  let αIf : ℝ := max 1 ((L₁ + L₂) / 2)
  have hα_pos : 0 < αIf := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hCFL_if : L₁ + L₂ ≤ 2 * αIf := by linarith [le_max_right (1 : ℝ) ((L₁ + L₂) / 2)]
  refine sparseBackwardEuler_entropy_gen mesh (q := qFlux) (Q := QIf) (qEc := qEC ϑ qFlux)
    hdt hd_nn hα_pos hβ_pos (fun u _ n ↦ ecFlux_self hϑ f u n) hMono hCFL_if hη_conv
    (qEC_symm ϑ qFlux) (fun u _ n ↦ qEC_self hϑ qFlux u n) (fun κ' J ωk D n hJ hωk hn hD uL huL
      uR huR ↦ ecTwoPt_vol hϑ hf hmM hdt hJ hωk hn (hd_nn κ') hβ_pos (hβ_min uL huL uR huR)
        (fun hm ↦ hCFL_ec hm κ' uL uR ωk D huL huR hωk hD) (fun hm ↦ hd0 hm κ') hη_conv
        hη_cont (fun _ h0 ↦ sparse_qEC_const hϑ (hq_const h0 uL huL) huL huR n)
        (fun c ↦ by rw [qEC_eq_ecFlux, ecFlux_smul_dir]) (fun u ↦ qEC_self hϑ qFlux u n)
        (fun α hα hL nEff hnEff _ ↦ hFan uL huL uR huR α hα hL nEff hnEff) huL huR)
    ?_ hUPrev hU hSol κ
  intro uL huL uR huR n hn
  rw [← hQIf_self uL huL n hn]
  exact hBdry uL huL uR huR αIf hα_pos hCFL_if n hn

/-- **Theorem 3.2 (Sparse Low-Order Existence and Uniqueness, `rk:sparse_low_order`)**: under
`d κ ≥ 4 L_f L_u max_{k ≠ l} |D̂^p_{kl}| / ω_l`, there exists a unique `[m, M]`-valued solution to
the sparse backward Euler DGSEM scheme. -/
theorem sparseBackwardEuler_exist_uniq_mem_Icc
    {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {ϑ : ℝ → ℝ} {m M Lf L₁ L₂ dt : ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (hf : IsFluxLipschitzOn f m M Lf)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (hdt : 0 < dt)
    (d : K → ℝ) (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio p ≤ d κ)
    (UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ)
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M) :
    ∃! U : K → Fin (p + 1) → Fin (p + 1) → ℝ,
      (∀ κ i j, U κ i j ∈ Set.Icc m M) ∧
        IsSparseBackwardEulerDGSEMSolution mesh f (ecFlux ϑ f) hIf dt d UPrev U := by
  have hUniq : ∀ U W : DGField K p, (∀ κ i j, U κ i j ∈ Set.Icc m M) →
      (∀ κ i j, W κ i j ∈ Set.Icc m M) →
      IsSparseBackwardEulerDGSEMSolution mesh f (ecFlux ϑ f) hIf dt d UPrev U →
      IsSparseBackwardEulerDGSEMSolution mesh f (ecFlux ϑ f) hIf dt d UPrev W → U = W :=
    fun U W hUm hWm hUs hWs ↦ unique_sparseBackwardEuler_gen mesh
      (mul_nonneg ((isFluxLipschitzOn_iff f m M Lf).mp hf).1 (entropyRatioBound_nonneg hϑ m M))
      (ecFlux_symm ϑ f) (fun u _ n ↦ ecFlux_self hϑ f u n)
      (fun b hb a₁ ha₁ a₂ ha₂ n ↦ abs_ecFlux_sub_left_le hϑ hf ha₁ ha₂ hb n)
      hMono hdt d (fun κ ↦ by simpa [mul_assoc] using hd κ) U W UPrev hUm hWm hUs hWs
  by_cases hK : Nonempty K; swap
  · exact ⟨fun _ _ _ ↦ 0, ⟨fun κ ↦ False.elim (hK ⟨κ⟩),
      (isSparseBackwardEulerDGSEMSolution_iff _ _ _ _ _ _ _ _).mpr fun κ ↦ False.elim (hK ⟨κ⟩)⟩,
      fun W _ ↦ funext fun κ ↦ False.elim (hK ⟨κ⟩)⟩
  obtain ⟨κ₀⟩ := hK; have hmM : m ≤ M := (hUPrev κ₀ 0 0).1.trans (hUPrev κ₀ 0 0).2
  obtain ⟨hd_nn, hd0, hCFL_ec⟩ := sparse_hd_props mesh.hp hϑ hf hd
  obtain ⟨βMin, hβ_pos, _, hβ_min⟩ := exists_betaEC_pos_lower_bound hϑ hmM
  let αIf : ℝ := max 1 ((L₁ + L₂) / 2)
  have hα_pos : 0 < αIf := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hCFL_if : L₁ + L₂ ≤ 2 * αIf := by linarith [le_max_right (1 : ℝ) ((L₁ + L₂) / 2)]
  have hf_cont := continuousOn_of_isFluxLipschitzOn hf
  obtain ⟨U, hU_mem, hU_sol⟩ := exists_sparseBackwardEuler_gen mesh hmM hdt hd_nn hα_pos hβ_pos
    hf_cont (fun n ↦ ecFlux_continuousOn hϑ hf_cont n) (fun u _ n ↦ ecFlux_self hϑ f u n) hMono
    hCFL_if (fun κ J ωk D n hJ hωk hn hD uL huL uR huR ↦ by
      obtain ⟨a, b, uStar, ha, hb, hab, huS, hEq, _⟩ := ecTwoPt_vol (η := fun _ ↦ (0 : ℝ))
        (q := fun _ ↦ (0 : Vec2)) (qEc := fun _ _ _ ↦ (0 : ℝ)) hϑ hf hmM hdt hJ hωk hn
        (hd_nn κ) hβ_pos (hβ_min uL huL uR huR) (fun hm ↦ hCFL_ec hm κ uL uR ωk D huL huR hωk hD)
        (fun hm ↦ hd0 hm κ) (convexOn_const _ (convex_Icc m M)) continuousOn_const
        (fun _ _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)
        (fun _ _ _ _ _ _ ↦ by simp) huL huR
      exact ⟨a, b, uStar, ha, hb, hab, huS, hEq⟩) hUPrev
  exact ⟨U, ⟨hU_mem, hU_sol⟩, fun W ⟨hW_mem, hW_sol⟩ ↦ hUniq W U hW_mem hU_mem hW_sol hU_sol⟩

/-- **Corollary 3.3 (Sparse Low-Order Invariant Subinterval, `rk:sparse_low_order`)**: if `UPrev`
takes values in `[m', M'] ⊆ [m, M]`, then any `[m, M]`-valued sparse backward Euler solution lies
in `[m', M']`. -/
theorem sparseBackwardEuler_mem_Icc_of_sub
    {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {ϑ : ℝ → ℝ} {m m' M' M Lf L₁ L₂ dt : ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (hf : IsFluxLipschitzOn f m M Lf)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (hdt : 0 < dt)
    (d : K → ℝ) (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio p ≤ d κ)
    (hsub : Set.Icc m' M' ⊆ Set.Icc m M)
    {UPrev U : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m' M')
    (hU_mem : ∀ κ i j, U κ i j ∈ Set.Icc m M)
    (hU_sol : IsSparseBackwardEulerDGSEMSolution mesh f (ecFlux ϑ f) hIf dt d UPrev U) :
    ∀ κ i j, U κ i j ∈ Set.Icc m' M' := by
  have hLf_nn := ((isFluxLipschitzOn_iff f m M Lf).mp hf).1
  have hnn := mul_nonneg hLf_nn (sparseMaxOffDiagDiffRatio_nonneg p)
  have hd' : ∀ κ, 4 * Lf * entropyRatioBound ϑ m' M' * sparseMaxOffDiagDiffRatio p ≤ d κ :=
    fun κ ↦ by have hrm := entropyRatioBound_mono hϑ hsub; nlinarith [hnn, hd κ]
  obtain ⟨W, ⟨hW_mem, hW_sol⟩, _⟩ := sparseBackwardEuler_exist_uniq_mem_Icc mesh hϑ
    (isFluxLipschitzOn_mono_Icc hf hsub) (isMonotoneInterfaceFlux_mono_Icc hMono hsub)
    hdt d hd' UPrev hUPrev
  have hEq : U = W := unique_sparseBackwardEuler_gen mesh
    (mul_nonneg hLf_nn (entropyRatioBound_nonneg hϑ m M)) (ecFlux_symm ϑ f)
    (fun u _ n ↦ ecFlux_self hϑ f u n)
    (fun b hb a₁ ha₁ a₂ ha₂ n ↦ abs_ecFlux_sub_left_le hϑ hf ha₁ ha₂ hb n)
    hMono hdt d (fun κ ↦ by simpa [mul_assoc] using hd κ) U W UPrev hU_mem
    (fun κ i j ↦ hsub (hW_mem κ i j)) hU_sol hW_sol
  simpa [hEq] using hW_mem

/-- **Corollary 3.3 (Sparse Low-Order Discrete Maximum Principle on Finite Meshes)**: on any finite
nonempty mesh, nodal values of any `[m, M]`-valued sparse backward Euler solution lie between the
minimum and maximum nodal values of `UPrev`. -/
theorem sparseBackwardEuler_min_max_fintype
    {K : Type*} [Fintype K] [Nonempty K] {p : ℕ} (mesh : SparseDGSEMMesh K p)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {ϑ : ℝ → ℝ} {m M Lf L₁ L₂ dt : ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (hf : IsFluxLipschitzOn f m M Lf)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (hdt : 0 < dt)
    (d : K → ℝ) (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio p ≤ d κ)
    {UPrev U : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M)
    (hU_mem : ∀ κ i j, U κ i j ∈ Set.Icc m M)
    (hU_sol : IsSparseBackwardEulerDGSEMSolution mesh f (ecFlux ϑ f) hIf dt d UPrev U)
    (κ : K) (i j : Fin (p + 1)) :
    (Finset.univ.inf' Finset.univ_nonempty
        fun t : K × Fin (p + 1) × Fin (p + 1) ↦ UPrev t.1 t.2.1 t.2.2) ≤ U κ i j ∧
      U κ i j ≤ Finset.univ.sup' Finset.univ_nonempty
        fun t : K × Fin (p + 1) × Fin (p + 1) ↦ UPrev t.1 t.2.1 t.2.2 := by
  let val (t : K × Fin (p + 1) × Fin (p + 1)) := UPrev t.1 t.2.1 t.2.2
  have hsub : Set.Icc (Finset.univ.inf' Finset.univ_nonempty val)
      (Finset.univ.sup' Finset.univ_nonempty val) ⊆ Set.Icc m M := Set.Icc_subset_Icc
    (Finset.le_inf' Finset.univ_nonempty val fun t _ ↦ (hUPrev t.1 t.2.1 t.2.2).1)
    (Finset.sup'_le Finset.univ_nonempty val fun t _ ↦ (hUPrev t.1 t.2.1 t.2.2).2)
  exact sparseBackwardEuler_mem_Icc_of_sub mesh hϑ hf hMono hdt d hd hsub
    (fun κ' i' j' ↦ ⟨Finset.inf'_le val (Finset.mem_univ (κ', i', j')),
      Finset.le_sup' val (Finset.mem_univ (κ', i', j'))⟩) hU_mem hU_sol κ i j

/-- **Theorem 3.4 (Sparse Low-Order Elementwise Entropy Inequality, `rk:sparse_low_order`)**:
every `[m, M]`-valued sparse backward Euler solution satisfies the discrete cellwise entropy
inequality for every smooth convex entropy pair `(η, qFlux)` on `[m, M]`. -/
theorem sparseBackwardEuler_entropy_ineq
    {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {ϑ η : ℝ → ℝ} {qFlux : ℝ → EuclideanSpace ℝ (Fin 2)} {m M Lf L₁ L₂ dt : ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (hf : IsFluxLipschitzOn f m M Lf)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    (hPair : IsSmoothEntropyPair f m M η qFlux) (hdt : 0 < dt)
    (d : K → ℝ) (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio p ≤ d κ)
    {UPrev U : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M)
    (hU : ∀ κ i j, U κ i j ∈ Set.Icc m M)
    (hSol : IsSparseBackwardEulerDGSEMSolution mesh f (ecFlux ϑ f) hIf dt d UPrev U) (κ : K) :
    sparseCellAverage mesh κ (fun κ' i j ↦ η (U κ' i j)) ≤
      sparseCellAverage mesh κ (fun κ' i j ↦ η (UPrev κ' i j)) -
        (dt / sparseCellMeasure mesh κ) *
          ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
            numericalEntropyFlux f qFlux hIf η m M
              (U κ (edgeNode p e k).1 (edgeNode p e k).2)
              (sparseOuterTrace mesh U κ e k) (mesh.faceNormal κ e k) := by
  obtain ⟨hη_conv, hη_cont⟩ := convexOn_of_isSmoothEntropyPair hPair
  obtain ⟨hcd, hη''_nn, hq_ibp⟩ := (isSmoothEntropyPair_iff f m M η qFlux).mp hPair
  have hcd1 : ContDiff ℝ 1 (deriv η) := (contDiff_succ_iff_deriv.mp hcd).2.2
  have hη''_cont : ContinuousOn (deriv (deriv η)) (Set.Icc m M) :=
    (hcd1.continuous_deriv le_rfl).continuousOn
  refine sparse_convex_entropy_of_threshold mesh hϑ hf hMono hdt hd hη_conv hη_cont
    (fun h0 u hu w hw ↦ smoothEntropy_q_eq_of_lipschitz_zero (h0 ▸ hf) hPair hw hu)
    (fun u hu n hn ↦ numericalEntropyFlux_self_of_ibp (hMono.toScalar hn)
      (fun x _ ↦ (hcd1.differentiable one_ne_zero).differentiableAt.hasDerivAt.hasDerivWithinAt)
      hη''_cont hu <| by
        have hint : IntervalIntegrable (fun w ↦ deriv (deriv η) w • f w) volume m u :=
          ((hη''_cont.smul (continuousOn_of_isFluxLipschitzOn hf)).mono
            (Set.uIcc_subset_Icc ⟨le_rfl, hu.1.trans hu.2⟩ hu)).intervalIntegrable
        have hcomp := (innerSL ℝ n).intervalIntegral_comp_comm hint
        simp only [innerSL_apply_apply] at hcomp
        have hlin : ⟪∫ w in m..u, deriv (deriv η) w • f w, n⟫_ℝ =
            ∫ w in m..u, deriv (deriv η) w * ⟪f w, n⟫_ℝ := by
          rw [real_inner_comm, ← hcomp]
          exact intervalIntegral.integral_congr fun _ _ ↦ by
            rw [real_inner_smul_right, real_inner_comm n]
        rw [hq_ibp m ⟨le_rfl, hu.1.trans hu.2⟩ u hu, inner_sub_left, inner_sub_left,
          real_inner_smul_left, real_inner_smul_left, hlin])
    (fun uL huL uR huR α hα hL n hn ↦ hec_over_fan_entropy hϑ hf hPair hn hα hL huL huR)
    (fun u hu uExt huExt α hα hCFL n hn ↦ threePointStep_entropy_le_of_contDiff
      (hMono.toScalar hn) hα hCFL hcd hη''_nn hu hu huExt) hUPrev hU hSol κ

/-- Global sparse discrete entropy stability for every smooth convex entropy pair `(η, qFlux)` on
any finite watertight mesh `[Fintype K]`. -/
theorem sparseBackwardEuler_entropy_ineq_global
    {K : Type*} [Fintype K] {p : ℕ} (mesh : SparseDGSEMMesh K p)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {ϑ η : ℝ → ℝ} {qFlux : ℝ → EuclideanSpace ℝ (Fin 2)} {m M Lf L₁ L₂ dt : ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (hf : IsFluxLipschitzOn f m M Lf)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    (hPair : IsSmoothEntropyPair f m M η qFlux) (hdt : 0 < dt)
    (d : K → ℝ) (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio p ≤ d κ)
    {UPrev U : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M)
    (hU : ∀ κ i j, U κ i j ∈ Set.Icc m M)
    (hSol : IsSparseBackwardEulerDGSEMSolution mesh f (ecFlux ϑ f) hIf dt d UPrev U) :
    ∑ κ : K, sparseCellMeasure mesh κ * sparseCellAverage mesh κ (fun κ' i j ↦ η (U κ' i j)) ≤
      ∑ κ : K, sparseCellMeasure mesh κ *
        sparseCellAverage mesh κ (fun κ' i j ↦ η (UPrev κ' i j)) :=
  sparse_global_sum_of_cell_ineq mesh
    (sparseBackwardEuler_entropy_ineq mesh hϑ hf hMono hPair hdt d hd hUPrev hU hSol)
    fun κ e k ↦ numericalEntropyFlux_conservative (hMono.toScalar (mesh.faceNormal_norm κ e k))
      (hU _ _ _) (sparseOuterTrace_mem_Icc mesh hU κ e k)

/-- **Sparse Low-Order Kružkov Entropy Inequality (`rk:sparse_low_order`)**: for `Kval ∈ [m, M]`,
any `[m, M]`-valued sparse backward Euler solution satisfies the discrete cellwise Kružkov entropy
inequality for `kruzkovEntropy Kval`. -/
theorem sparseBackwardEuler_kruzkov_ineq
    {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {ϑ : ℝ → ℝ} {m M Lf L₁ L₂ dt : ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (hf : IsFluxLipschitzOn f m M Lf)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (hdt : 0 < dt)
    (d : K → ℝ) (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio p ≤ d κ)
    {UPrev U : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M)
    (hU : ∀ κ i j, U κ i j ∈ Set.Icc m M)
    (hSol : IsSparseBackwardEulerDGSEMSolution mesh f (ecFlux ϑ f) hIf dt d UPrev U)
    {Kval : ℝ} (hK : Kval ∈ Set.Icc m M) (κ : K) :
    sparseCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (U κ' i j)) ≤
      sparseCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (UPrev κ' i j)) -
        (dt / sparseCellMeasure mesh κ) *
          ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
            kruzkovNumericalFlux hIf Kval (U κ (edgeNode p e k).1 (edgeNode p e k).2)
              (sparseOuterTrace mesh U κ e k) (mesh.faceNormal κ e k) := by
  obtain ⟨hconv, hcont⟩ := convexOn_kruzkovEntropy m M Kval
  refine sparse_convex_entropy_of_threshold mesh hϑ hf hMono hdt hd hconv hcont
    (fun h0 u hu w hw ↦ by
      simp only [kruzkovFlux_apply, flux_eq_of_lipschitz_zero (h0 ▸ hf) hw hK,
        flux_eq_of_lipschitz_zero (h0 ▸ hf) hu hK, sub_self, smul_zero])
    (fun u hu n hn ↦ by
      simpa only [kruzkovFlux_apply] using kruzkovNumericalFlux_self (hMono.toScalar hn) hu hK)
    (fun uL huL uR huR α hα hL n hn ↦ hec_over_fan_kruzkov hϑ hf hn hα hL huL huR Kval)
    (fun u hu uExt huExt α hα hCFL n hn ↦ by
      simpa only [kruzkovEntropy_apply] using
        threePointStep_kruzkov_le (hMono.toScalar hn) hα hCFL hu hu huExt Kval) hUPrev hU hSol κ

/-- Global sparse Kružkov entropy stability for any threshold `Kval : ℝ` on any finite watertight
mesh `[Fintype K]`. -/
theorem sparseBackwardEuler_kruzkov_ineq_global
    {K : Type*} [Fintype K] {p : ℕ} (mesh : SparseDGSEMMesh K p)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {ϑ : ℝ → ℝ} {m M Lf L₁ L₂ dt : ℝ}
    (hϑ : IsStrictConvexEntropy ϑ) (hf : IsFluxLipschitzOn f m M Lf)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (hdt : 0 < dt)
    (d : K → ℝ) (hd : ∀ κ, 4 * Lf * entropyRatioBound ϑ m M * sparseMaxOffDiagDiffRatio p ≤ d κ)
    {UPrev U : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M)
    (hU : ∀ κ i j, U κ i j ∈ Set.Icc m M)
    (hSol : IsSparseBackwardEulerDGSEMSolution mesh f (ecFlux ϑ f) hIf dt d UPrev U)
    (Kval : ℝ) :
    ∑ κ : K, sparseCellMeasure mesh κ *
        sparseCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (U κ' i j)) ≤
      ∑ κ : K, sparseCellMeasure mesh κ *
        sparseCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (UPrev κ' i j)) := by
  by_cases hK_ne : Nonempty K; swap; · have : IsEmpty K := not_nonempty_iff.mp hK_ne; simp
  obtain ⟨κ₀⟩ := hK_ne; have hmM : m ≤ M := (hUPrev κ₀ 0 0).1.trans (hUPrev κ₀ 0 0).2
  by_cases hK : Kval ∈ Set.Icc m M
  · exact sparse_global_sum_of_cell_ineq mesh
      (sparseBackwardEuler_kruzkov_ineq mesh hϑ hf hMono hdt d hd hUPrev hU hSol hK)
      fun κ e k ↦ kruzkovNumericalFlux_conservative (hMono.toScalar (mesh.faceNormal_norm κ e k))
        (hU _ _ _) (sparseOuterTrace_mem_Icc mesh hU κ e k) hK
  · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hK
    let c : ℝ := if Kval < m then 1 else -1
    have hc_ord : ∀ u ∈ Set.Icc m M, kruzkovEntropy Kval u = c * (u - Kval) := fun u hu ↦ by
      rcases hK with hKm | hMK
      · simp [c, hKm, kruzkovEntropy_apply, abs_of_nonneg (by linarith [hu.1] : 0 ≤ u - Kval)]
      · have hnot : ¬Kval < m := by linarith [hmM]
        simp [c, hnot, kruzkovEntropy_apply, abs_sub_comm,
          abs_of_nonneg (by linarith [hu.2] : 0 ≤ Kval - u)]
    let QOut : ℝ → ℝ → Vec2 → ℝ := fun a b n ↦ c * hIf a b n
    refine sparse_global_sum_of_cell_ineq mesh (dt := dt) (QIf := QOut) (fun κ ↦ ?_) fun κ e k ↦ by
      dsimp only [QOut]
      rw [(hMono.toScalar (mesh.faceNormal_norm κ e k)).conservative (hU _ _ _)
        (sparseOuterTrace_mem_Icc mesh hU κ e k)]; ring
    have hsum : ∑ i, ∑ j, (gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j *
        ((U κ i j - UPrev κ i j) / dt) + sparseDgsemResidual mesh f (ecFlux ϑ f) hIf U κ i j +
        sparseDgsemGraphViscosity mesh d U κ i j) = 0 := Finset.sum_eq_zero fun i _ ↦
      Finset.sum_eq_zero fun j _ ↦ (isSparseBackwardEulerDGSEMSolution_iff _ _ _ _ _ _ _ _).mp
        hSol κ i j
    simp_rw [Finset.sum_add_distrib] at hsum
    rw [sum_weights_jac_sub_div_dt_sparse, sum_sparseDgsemResidual_eq mesh f (ecFlux ϑ f) hIf U κ
      (fun i k j ↦ by rw [mesh.nXi_symm κ i k j, ecFlux_symm])
      (fun i j k ↦ by rw [mesh.nEta_symm κ i j k, ecFlux_symm])
      (fun _ _ n ↦ ecFlux_self hϑ f _ n), sum_sparseDgsemGraphViscosity_eq_zero, add_zero] at hsum
    have hmul := congrArg ((dt / sparseCellMeasure mesh κ) * ·) hsum
    rw [mul_zero, mul_add, ← mul_assoc, show (dt / sparseCellMeasure mesh κ) *
      (sparseCellMeasure mesh κ / dt) = 1 by
        field_simp [hdt.ne', (sparseCellMeasure_pos mesh κ).ne'], one_mul] at hmul
    have havg (A : DGField K p) (hA : ∀ i j, A κ i j ∈ Set.Icc m M) :
        sparseCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (A κ' i j)) =
          c * (sparseCellAverage mesh κ A - Kval) := by
      rw [show sparseCellAverage mesh κ (fun κ' i j ↦ kruzkovEntropy Kval (A κ' i j)) =
          sparseCellAverage mesh κ (fun κ' i j ↦ c * (A κ' i j - Kval)) by
        simp_rw [sparseCellAverage_def, hc_ord _ (hA _ _)], sparseCellAverage_affine]
    rw [havg U (fun i j ↦ hU κ i j), havg UPrev (fun i j ↦ hUPrev κ i j)]
    simp_rw [QOut, mul_left_comm (gllRefWeights p _ * mesh.faceJac κ _ _) c, ← Finset.mul_sum]
    have hmul' := congrArg (c * ·) hmul
    rw [mul_zero] at hmul'
    linarith [hmul']

end SparseMainTheorems

end Papers.arxiv_2406_14317
