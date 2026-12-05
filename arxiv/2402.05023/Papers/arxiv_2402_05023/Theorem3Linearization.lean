module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Hartl, Conrad Gstöttner, Bernd Kolar,
   Markus Schöberl, "On the Exact Linearization of Minimally Underactuated Configuration Flat
   Lagrangian Systems in Generalized State Representation", arXiv:2402.05023,
   https://arxiv.org/abs/2402.05023, DOI: https://doi.org/10.1016/j.ifacol.2024.10.176. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05023.FlatnessLinearization

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Theorem 3: Exact Linearization by Quasi-Static Generalized-State Feedback

This module develops the Jacobian regularity criterion and smooth Implicit Function Theorem
synthesis of linearizing quasi-static feedback laws (eqs. (22)–(23) `\label{y_kapp}`) together
with both necessity and sufficiency of Theorem 3 under standard Lean axioms.

## Main declarations

* **Jacobian regularity and IFT feedback synthesis**:
  `Papers.arxiv_2402_05023.flatParamStateSlice`,
  `Papers.arxiv_2402_05023.flatJacobianMatrix`,
  `Papers.arxiv_2402_05023.exists_implicitFlatStateSolver`,
  `Papers.arxiv_2402_05023.exists_quasiStaticFeedback_of_isUnit_jacobian`.
* **Theorem 3**:
  `Papers.arxiv_2402_05023.HasLinearlyIndependentOutputDiffs`,
  `Papers.arxiv_2402_05023.thm_3_necessity`,
  `Papers.arxiv_2402_05023.thm_3_sufficiency`,
  `Papers.arxiv_2402_05023.thm_3_iff`.

## Source correspondence

Corresponds to `main.tex`:
* Section 4: `HasLinearlyIndependentOutputDiffs`, `thm_3_necessity`,
  `thm_3_sufficiency`, `thm_3_iff`.
* Section 6 (eqs. (22)–(23) `\label{y_kapp}`): `flatParamStateSlice`, `flatJacobianMatrix`,
  `exists_implicitFlatStateSolver`, `exists_quasiStaticFeedback_of_isUnit_jacobian`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_05023

open Filter Set Topology
open scoped ContDiff Matrix

private lemma eventually_differentiableAt_of_contDiffAt_one {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x₀ : E} (hf : ContDiffAt ℝ ∞ f x₀) :
    ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ f x := by
  obtain ⟨u, hu_nhds, hu_cd⟩ := hf.contDiffOn (m := 1) (by decide) (by decide)
  obtain ⟨V, hVu, hV_open, hx₀V⟩ := mem_nhds_iff.mp hu_nhds
  filter_upwards [hV_open.mem_nhds hx₀V] with x hxV
  exact (hu_cd.contDiffAt (Filter.mem_of_superset (hV_open.mem_nhds hxV) hVu)).differentiableAt
    (by decide)

private def jetStepUp {m : ℕ} (B : MultiIndex m)
    (Y : JetSpace 0 (B + MultiIndex.const m 1)) : JetSpace 0 B :=
  fun idx ↦ Y ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega,
    by have := idx.2.2.2; simp only [Pi.add_apply, MultiIndex.const_apply]; omega⟩⟩

private lemma jetTotalDeriv_eq_mulVec {m : ℕ} {ι : Type*} {B : MultiIndex m}
    (F : JetSpace 0 B → (ι → ℝ)) (Y : JetSpace 0 (B + MultiIndex.const m 1)) :
    jetTotalDeriv F Y =
      AdjointSensitivity.coordJacobian F
        (jetRestrict le_rfl (MultiIndex.le_add_const B one_pos.le) Y) *ᵥ jetStepUp B Y := by
  classical
  ext i; simp [jetTotalDeriv_def, jetStepUp, Matrix.mulVec, dotProduct]

private lemma jetRestrict_jetSplice_le {m : ℕ} {κ S₁ S₂ C : MultiIndex m} (hκ : 0 ≤ κ)
    (hS : S₁ ≤ S₂) (h₁ : S₁ - κ ≤ C) (h₂ : S₂ - κ ≤ C)
    (Z : JetSpace 0 (κ - MultiIndex.const m 1)) (W : JetSpace 0 C) :
    jetRestrict le_rfl hS (jetSplice hκ S₂ Z (jetRestrict le_rfl h₂ W)) =
      jetSplice hκ S₁ Z (jetRestrict le_rfl h₁ W) := by
  ext ⟨j, ⟨α, h0, hα⟩⟩
  rw [jetRestrict_apply (hαA := h0) (hαB := hα), jetSplice_def, jetSplice_def]
  dsimp only; split_ifs <;> rfl

private def jetRestrictCLM {m : ℕ} {A A' B B' : MultiIndex m} (hA : A ≤ A') (hB : B' ≤ B) :
    JetSpace A B →L[ℝ] JetSpace A' B' where
  toFun Y := jetRestrict hA hB Y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (contDiff_jetRestrict hA hB).continuous

private def jetSpliceCLM {m : ℕ} {κ : MultiIndex m} (hκ : 0 ≤ κ) (S : MultiIndex m) :
    (JetSpace 0 (κ - MultiIndex.const m 1) × JetSpace 0 (S - κ)) →L[ℝ] JetSpace 0 S where
  toFun q := jetSplice hκ S q.1 q.2
  map_add' _ _ := by ext ⟨j, ⟨α, _, _⟩⟩; simp only [jetSplice_def, Pi.add_apply]; split_ifs <;> rfl
  map_smul' _ _ := by
    ext ⟨j, ⟨α, _, _⟩⟩; simp only [jetSplice_def, Pi.smul_apply, smul_eq_mul]; split_ifs <;> rfl
  cont := (contDiff_jetSplice hκ S).continuous

private lemma jetSplice_stepUp {m : ℕ} {κ S M_big C : MultiIndex m} (hκ : 0 ≤ κ)
    (hS : S + MultiIndex.const m 1 ≤ M_big) (hM : M_big - κ ≤ C)
    (hR_le : (κ - MultiIndex.const m 1) + MultiIndex.const m 1 ≤ M_big)
    (hSκ_le : (S - κ) + MultiIndex.const m 1 ≤ C)
    (Z : JetSpace 0 (κ - MultiIndex.const m 1)) (W : JetSpace 0 C) :
    jetSplice hκ S
      (jetStepUp (κ - MultiIndex.const m 1)
        (jetRestrict le_rfl hR_le (jetSplice hκ M_big Z (jetRestrict le_rfl hM W))))
      (jetStepUp (S - κ) (jetRestrict le_rfl hSκ_le W)) =
    jetStepUp S (jetRestrict le_rfl hS (jetSplice hκ M_big Z (jetRestrict le_rfl hM W))) := by
  ext ⟨j, ⟨α, hα0, hαS⟩⟩
  have hκj : 0 ≤ κ j := hκ j
  rw [jetSplice_def]
  dsimp only
  unfold jetStepUp
  dsimp only
  split_ifs with hlt
  · rfl
  · change W ⟨j, ⟨α - (κ j).toNat + 1, _⟩⟩ =
      if hlt : ↑(α + 1) < κ j then Z ⟨j, ⟨α + 1, _⟩⟩
      else W ⟨j, ⟨α + 1 - (κ j).toNat, _⟩⟩
    split_ifs with hlt2
    · omega
    · exact congrArg W (Sigma.ext rfl (heq_of_eq (JetOrderRange.ext (by
        dsimp only
        have hto : ((κ j).toNat : ℤ) = κ j := Int.toNat_of_nonneg hκj
        omega))))

private lemma fderiv_prod_in_left {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E × F → G} {x₁ : E} {x₂ : F} (hg : DifferentiableAt ℝ g (x₁, x₂)) (u₁ : E) :
    fderiv ℝ (fun z ↦ g (z, x₂)) x₁ u₁ = fderiv ℝ g (x₁, x₂) (u₁, 0) := by
  have hc := fderiv_comp (g := g) (f := fun z ↦ (z, x₂)) x₁ hg
    (differentiableAt_id.prodMk (differentiableAt_const x₂))
  have hpair : HasFDerivAt (fun z : E ↦ (z, x₂))
      ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] F)) x₁ :=
    (hasFDerivAt_id x₁).prodMk (hasFDerivAt_const x₂ x₁)
  rw [hpair.fderiv] at hc
  exact DFunLike.congr_fun hc u₁

private lemma fderiv_prod_in_right {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E × F → G} {x₁ : E} {x₂ : F} (hg : DifferentiableAt ℝ g (x₁, x₂)) (u₂ : F) :
    fderiv ℝ (fun w ↦ g (x₁, w)) x₂ u₂ = fderiv ℝ g (x₁, x₂) (0, u₂) := by
  have hc := fderiv_comp (g := g) (f := fun w ↦ (x₁, w)) x₂ hg
    ((differentiableAt_const x₁).prodMk differentiableAt_id)
  have hpair : HasFDerivAt (fun w : F ↦ (x₁, w))
      ((0 : F →L[ℝ] E).prod (ContinuousLinearMap.id ℝ F)) x₂ :=
    (hasFDerivAt_const x₁ x₂).prodMk (hasFDerivAt_id x₂)
  rw [hpair.fderiv] at hc
  exact DFunLike.congr_fun hc u₂

/-! ### 4. Jacobian Regularity and Smooth IFT Feedback Synthesis (Eqs. (22)–(23)) -/

section ImplicitFeedbackSynthesis

/-- Slice `Z ↦ F_{x̃}(Z, y_{0,[κ, R - 1]})` of the state parameterizing map with higher
derivatives frozen at the nominal trajectory. -/
@[expose] noncomputable def flatParamStateSlice {n m : ℕ} {sys : GeneralizedDynamics n m}
    (F : GeneralizedFlatOutput sys) {κ : MultiIndex m} (hκ : 0 ≤ κ) :
    JetSpace 0 (κ - MultiIndex.const m 1) → (Fin n → ℝ) :=
  fun Z ↦ F.paramState (jetSplice hκ (F.R - MultiIndex.const m 1) Z
    (jetOfSeq 0 ((F.R - MultiIndex.const m 1) - κ) (shiftedSeq κ F.ySeq₀)))

lemma flatParamStateSlice_def {n m : ℕ} {sys : GeneralizedDynamics n m}
    (F : GeneralizedFlatOutput sys) {κ : MultiIndex m} (hκ : 0 ≤ κ)
    (Z : JetSpace 0 (κ - MultiIndex.const m 1)) :
    flatParamStateSlice F hκ Z =
      F.paramState (jetSplice hκ (F.R - MultiIndex.const m 1) Z
        (jetOfSeq 0 ((F.R - MultiIndex.const m 1) - κ) (shiftedSeq κ F.ySeq₀))) := rfl

@[simp, grind =] lemma flatParamStateSlice_apply {n m : ℕ} {sys : GeneralizedDynamics n m}
    (F : GeneralizedFlatOutput sys) {κ : MultiIndex m} (hκ : 0 ≤ κ)
    (Z : JetSpace 0 (κ - MultiIndex.const m 1)) (i : Fin n) :
    flatParamStateSlice F hκ Z i =
      F.paramState (jetSplice hκ (F.R - MultiIndex.const m 1) Z
        (jetOfSeq 0 ((F.R - MultiIndex.const m 1) - κ) (shiftedSeq κ F.ySeq₀))) i := rfl

/-- The `n × n` Jacobian matrix `∂_{y_{[0, κ - 1]}} F_{x̃}|_{y₀}`. -/
@[expose] noncomputable def flatJacobianMatrix {n m : ℕ} {sys : GeneralizedDynamics n m}
    (F : GeneralizedFlatOutput sys) {κ : MultiIndex m} (hκ : 0 ≤ κ)
    (hweight : MultiIndex.weight κ = (n : ℤ)) : Matrix (Fin n) (Fin n) ℝ :=
  let eIdx := Fintype.equivFinOfCardEq ((card_jetIdx_zero_sub_one_eq_iff hκ).mpr hweight)
  (AdjointSensitivity.coordJacobian (flatParamStateSlice F hκ)
    (jetOfSeq 0 (κ - MultiIndex.const m 1) F.ySeq₀)).submatrix id eIdx.symm

lemma flatJacobianMatrix_def {n m : ℕ} {sys : GeneralizedDynamics n m}
    (F : GeneralizedFlatOutput sys) {κ : MultiIndex m} (hκ : 0 ≤ κ)
    (hweight : MultiIndex.weight κ = (n : ℤ)) :
    flatJacobianMatrix F hκ hweight =
      let eIdx := Fintype.equivFinOfCardEq ((card_jetIdx_zero_sub_one_eq_iff hκ).mpr hweight)
      (AdjointSensitivity.coordJacobian (flatParamStateSlice F hκ)
        (jetOfSeq 0 (κ - MultiIndex.const m 1) F.ySeq₀)).submatrix id eIdx.symm := rfl

private lemma isUnit_submatrix_conj {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ Fin n) {J : Matrix (Fin n) ι ℝ} (hJ : IsUnit (J.submatrix id e.symm)) :
    IsUnit (J.submatrix e id) := by
  classical
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hJ
  let Jinv := (J.submatrix id e.symm)⁻¹
  refine ⟨⟨J.submatrix e id, Jinv.submatrix e e, ?_, ?_⟩, rfl⟩
  · ext idx₁ idx₂
    have h := congr_fun (congr_fun (Matrix.mul_nonsing_inv _ hdet) (e idx₁)) (e idx₂)
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
      e.injective.eq_iff] at h ⊢
    rw [← h]; simpa only [Equiv.symm_apply_apply] using
      e.sum_comp fun k ↦ J (e idx₁) (e.symm k) * Jinv k (e idx₂)
  · ext idx₁ idx₂
    have h := congr_fun (congr_fun (Matrix.nonsing_inv_mul _ hdet) (e idx₁)) (e idx₂)
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
      e.injective.eq_iff] at h ⊢
    rw [← h]; simpa only [Equiv.symm_apply_apply] using
      e.sum_comp fun k ↦ Jinv (e idx₁) k * J k idx₂

/-- Local smooth Implicit Function Theorem solver `y_{[0, κ - 1]} = ψ̃(x̃, w_{[0, R - κ - 1]})`
(eq. (22) `\label{y_kapp}`) when the `n × n` Jacobian `∂_{y_{[0, κ - 1]}} F_{x̃}` is invertible. -/
theorem exists_implicitFlatStateSolver {n m : ℕ} {sys : GeneralizedDynamics n m}
    (F : GeneralizedFlatOutput sys) (κ : MultiIndex m) (hκ : 0 ≤ κ)
    (hweight : MultiIndex.weight κ = (n : ℤ))
    (hJ : IsUnit (flatJacobianMatrix F hκ hweight)) :
    ∃ ψ : (Fin n → ℝ) → JetSpace 0 ((F.R - MultiIndex.const m 1) - κ) →
        JetSpace 0 (κ - MultiIndex.const m 1),
      ψ F.x₀ (jetOfSeq 0 ((F.R - MultiIndex.const m 1) - κ) (shiftedSeq κ F.ySeq₀)) =
        jetOfSeq 0 (κ - MultiIndex.const m 1) F.ySeq₀ ∧
      ContDiffAt ℝ ∞ (Function.uncurry ψ)
        (F.x₀, jetOfSeq 0 ((F.R - MultiIndex.const m 1) - κ) (shiftedSeq κ F.ySeq₀)) ∧
      ∀ᶠ p in 𝓝 (F.x₀, jetOfSeq 0 ((F.R - MultiIndex.const m 1) - κ) (shiftedSeq κ F.ySeq₀)),
        F.paramState (jetSplice hκ (F.R - MultiIndex.const m 1) (ψ p.1 p.2) p.2) = p.1 := by
  classical
  let eIdx := Fintype.equivFinOfCardEq ((card_jetIdx_zero_sub_one_eq_iff hκ).mpr hweight)
  let UIdx := Fin n ⊕ JetIdx 0 ((F.R - MultiIndex.const m 1) - κ)
  let g : JetSpace 0 (κ - MultiIndex.const m 1) → (UIdx → ℝ) →
      JetSpace 0 (κ - MultiIndex.const m 1) :=
    fun Z u idx ↦ F.paramState (jetSplice hκ (F.R - MultiIndex.const m 1) Z (fun r ↦ u (Sum.inr r)))
      (eIdx idx) - u (Sum.inl (eIdx idx))
  let Z₀ := jetOfSeq 0 (κ - MultiIndex.const m 1) F.ySeq₀
  let W_R₀ := jetOfSeq 0 ((F.R - MultiIndex.const m 1) - κ) (shiftedSeq κ F.ySeq₀)
  let u₀ : UIdx → ℝ := Sum.elim F.x₀ W_R₀
  have hsplice₀ := jetSplice_jetOfSeq_shifted hκ (F.R - MultiIndex.const m 1) F.ySeq₀
  have hzero : g Z₀ u₀ = 0 := by ext idx; simp [g, u₀, Z₀, W_R₀, hsplice₀, F.paramState_base]
  have hJg : IsUnit (AdjointSensitivity.partialJacX g Z₀ u₀) := by
    have heq : AdjointSensitivity.partialJacX g Z₀ u₀ =
        (AdjointSensitivity.coordJacobian (flatParamStateSlice F hκ) Z₀).submatrix eIdx id := by
      ext idx₁ idx₂
      simp only [AdjointSensitivity.partialJacX_apply, Matrix.submatrix_apply, id_eq,
        AdjointSensitivity.coordJacobian_apply, flatParamStateSlice_def, g, u₀, W_R₀,
        Sum.elim_inr, Sum.elim_inl]
      rw [fderiv_sub_const]
    rw [heq]; exact isUnit_submatrix_conj eIdx hJ
  have hg_cd : ContDiffAt ℝ ∞ (Function.uncurry g) (Z₀, u₀) := by
    refine contDiffAt_pi.mpr fun idx ↦ ?_
    let harg := (contDiff_jetSplice hκ (F.R - MultiIndex.const m 1)).comp
      ((contDiff_fst (𝕜 := ℝ) (E := JetSpace 0 (κ - MultiIndex.const m 1))
        (F := UIdx → ℝ)).prodMk
        (contDiff_pi.mpr fun r ↦
          (contDiff_apply ℝ (fun _ : UIdx ↦ ℝ) (Sum.inr r)).comp contDiff_snd))
    have hps : ContDiffAt ℝ ∞ F.paramState
        (jetSplice hκ (F.R - MultiIndex.const m 1) Z₀ (fun r ↦ u₀ (Sum.inr r))) := by
      change ContDiffAt ℝ ∞ F.paramState (jetSplice hκ (F.R - MultiIndex.const m 1) Z₀ W_R₀)
      rw [hsplice₀]; exact F.smooth_paramState
    exact (ContDiffAt.comp
        (g := fun Y : JetSpace 0 (F.R - MultiIndex.const m 1) ↦ F.paramState Y (eIdx idx))
        (Z₀, u₀) ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) (eIdx idx)).contDiffAt.comp _ hps)
        harg.contDiffAt).sub
      ((contDiff_apply ℝ (fun _ : UIdx ↦ ℝ) (Sum.inl (eIdx idx))).comp contDiff_snd).contDiffAt
  obtain ⟨Ω₁, hΩ₁_nhds, hΩ₁_cd⟩ := hg_cd.contDiffOn (m := 1) (by decide) (by decide)
  obtain ⟨V₁, hV₁Ω, hV₁_open, hmem₁⟩ := mem_nhds_iff.mp hΩ₁_nhds
  obtain ⟨W_u, V_zu, ψ_raw, hWu_open, hVzu_open, _, _, hu₀Wu, hψ₀, _, hψ_sol, hψ_uniq⟩ :=
    AdjointSensitivity.exists_implicitStateMap hV₁_open (hΩ₁_cd.mono hV₁Ω)
      (by decide) hmem₁ hzero hJg
  have hψ_infty : ContDiffAt ℝ ∞ ψ_raw u₀ := by
    rw [contDiffAt_infty]; intro k
    obtain ⟨Ωk, hΩk_nhds, hΩk_cd⟩ :=
      hg_cd.contDiffOn (m := ((k + 1 : ℕ) : ℕ∞ω)) (by simp) (by simp)
    obtain ⟨Vk, hVkΩ, hVk_open, hmemk⟩ := mem_nhds_iff.mp hΩk_nhds
    obtain ⟨Wk, _, ψ_k, hWk_open, _, _, _, hu₀Wk, hψk₀, hψk_cd, hψk_sol, _⟩ :=
      AdjointSensitivity.exists_implicitStateMap hVk_open (hΩk_cd.mono hVkΩ)
        (by simp) hmemk hzero hJg
    have hψk_at : ContDiffAt ℝ (k : ℕ∞ω) ψ_k u₀ :=
      (hψk_cd.contDiffAt (hWk_open.mem_nhds hu₀Wk)).of_le (by exact_mod_cast Nat.le_succ k)
    refine hψk_at.congr_of_eventuallyEq ?_
    have hmem_at₀ : (ψ_k u₀, u₀) ∈ V_zu := by rwa [hψk₀]
    filter_upwards [hWk_open.mem_nhds hu₀Wk,
      (hψk_at.continuousAt.prodMk continuousAt_id).preimage_mem_nhds
        (hVzu_open.mem_nhds hmem_at₀)] with u huWk huV
    exact ((hψ_uniq (ψ_k u) u huV).mp (hψk_sol u huWk).2.1).2.symm
  have helim : ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × JetSpace 0 ((F.R - MultiIndex.const m 1) - κ) ↦
      (Sum.elim p.1 p.2 : UIdx → ℝ)) :=
    contDiff_pi.mpr fun u ↦ by
      cases u with
      | inl i => exact (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).comp contDiff_fst
      | inr r => exact (contDiff_apply ℝ (fun _ ↦ ℝ) r).comp contDiff_snd
  refine ⟨fun x W_R ↦ ψ_raw (Sum.elim x W_R), hψ₀,
    hψ_infty.comp (F.x₀, W_R₀) helim.contDiffAt, ?_⟩
  filter_upwards [helim.continuous.continuousAt.preimage_mem_nhds (hWu_open.mem_nhds hu₀Wu)]
    with p hp
  ext i; simpa [g, sub_eq_zero] using congr_fun (hψ_sol (Sum.elim p.1 p.2) hp).2.1 (eIdx.symm i)

/-- Helper exposing the invertible local Jacobian along `ψ̃` from
`exists_implicitFlatStateSolver`. -/
private lemma exists_implicitFlatStateSolver_with_jac {n m : ℕ} {sys : GeneralizedDynamics n m}
    (F : GeneralizedFlatOutput sys) (κ : MultiIndex m) (hκ : 0 ≤ κ)
    (hweight : MultiIndex.weight κ = (n : ℤ))
    (hJ : IsUnit (flatJacobianMatrix F hκ hweight)) :
    ∃ ψ : (Fin n → ℝ) → JetSpace 0 ((F.R - MultiIndex.const m 1) - κ) →
        JetSpace 0 (κ - MultiIndex.const m 1),
      ψ F.x₀ (jetOfSeq 0 ((F.R - MultiIndex.const m 1) - κ) (shiftedSeq κ F.ySeq₀)) =
        jetOfSeq 0 (κ - MultiIndex.const m 1) F.ySeq₀ ∧
      ContDiffAt ℝ ∞ (Function.uncurry ψ)
        (F.x₀, jetOfSeq 0 ((F.R - MultiIndex.const m 1) - κ) (shiftedSeq κ F.ySeq₀)) ∧
      ∀ᶠ p in 𝓝 (F.x₀, jetOfSeq 0 ((F.R - MultiIndex.const m 1) - κ) (shiftedSeq κ F.ySeq₀)),
        F.paramState (jetSplice hκ (F.R - MultiIndex.const m 1) (ψ p.1 p.2) p.2) = p.1 ∧
        Function.Injective
          (fderiv ℝ (fun Z ↦ F.paramState (jetSplice hκ (F.R - MultiIndex.const m 1) Z p.2))
            (ψ p.1 p.2)) := by
  classical
  obtain ⟨ψ, hψ₀, hψ_cd, hψ_sol⟩ := exists_implicitFlatStateSolver F κ hκ hweight hJ
  let eIdx := Fintype.equivFinOfCardEq ((card_jetIdx_zero_sub_one_eq_iff hκ).mpr hweight)
  let Z₀ := jetOfSeq 0 (κ - MultiIndex.const m 1) F.ySeq₀
  let W_R₀ := jetOfSeq 0 ((F.R - MultiIndex.const m 1) - κ) (shiftedSeq κ F.ySeq₀)
  let Φ : JetSpace 0 (κ - MultiIndex.const m 1) × JetSpace 0 ((F.R - MultiIndex.const m 1) - κ) →
      (Fin n → ℝ) := fun q ↦ F.paramState (jetSplice hκ (F.R - MultiIndex.const m 1) q.1 q.2)
  have hΦ_cd : ContDiffAt ℝ ∞ Φ (Z₀, W_R₀) :=
    (by rw [jetSplice_jetOfSeq_shifted]; exact F.smooth_paramState :
      ContDiffAt ℝ ∞ F.paramState _).comp (Z₀, W_R₀)
      (contDiff_jetSplice hκ (F.R - MultiIndex.const m 1)).contDiffAt
  have hmap : ContinuousAt
      (fun p : (Fin n → ℝ) × JetSpace 0 ((F.R - MultiIndex.const m 1) - κ) ↦ (ψ p.1 p.2, p.2))
      (F.x₀, W_R₀) := hψ_cd.continuousAt.prodMk continuousAt_snd
  have hΦ_diff_ev : ∀ᶠ p in 𝓝 (F.x₀, W_R₀), DifferentiableAt ℝ Φ (ψ p.1 p.2, p.2) :=
    hmap.eventually (by
      dsimp only; rw [hψ₀]; exact eventually_differentiableAt_of_contDiffAt_one hΦ_cd)
  let M_mat : (Fin n → ℝ) × JetSpace 0 ((F.R - MultiIndex.const m 1) - κ) →
      Matrix (Fin n) (Fin n) ℝ :=
    fun p ↦ (AdjointSensitivity.coordJacobian (fun Z ↦ Φ (Z, p.2)) (ψ p.1 p.2)).submatrix
      id eIdx.symm
  have hdet_cont : ContinuousAt (fun p ↦ (M_mat p).det) (F.x₀, W_R₀) := by
    have hentry : ∀ (i j : Fin n), ContinuousAt (fun p ↦ M_mat p i j) (F.x₀, W_R₀) := by
      intro i j
      have hcd₀ : ContinuousAt
          (fun q : JetSpace 0 (κ - MultiIndex.const m 1) ×
            JetSpace 0 ((F.R - MultiIndex.const m 1) - κ) ↦
            fderiv ℝ Φ q (Pi.single (eIdx.symm j) 1, 0) i) (ψ F.x₀ W_R₀, W_R₀) := by
        rw [hψ₀]; exact (contDiffAt_fderiv_uncurry_dir (g := fun Z W ↦ Φ (Z, W)) hΦ_cd i
          (Pi.single (eIdx.symm j) 1, 0)).continuousAt
      refine (ContinuousAt.comp
          (g := fun q : JetSpace 0 (κ - MultiIndex.const m 1) ×
            JetSpace 0 ((F.R - MultiIndex.const m 1) - κ) ↦
            fderiv ℝ Φ q (Pi.single (eIdx.symm j) 1, 0) i)
          (f := fun p : (Fin n → ℝ) × JetSpace 0 ((F.R - MultiIndex.const m 1) - κ) ↦
            (ψ p.1 p.2, p.2)) hcd₀ hmap).congr ?_
      filter_upwards [hΦ_diff_ev] with p hp
      have hvec := congr_fun (AdjointSensitivity.fderiv_uncurry_vec (r := fun Z W ↦ Φ (Z, W)) hp
        (Pi.single (eIdx.symm j) 1) 0) i
      change (fderiv ℝ Φ (ψ p.1 p.2, p.2)) (Pi.single (eIdx.symm j) 1, 0) i = _ at hvec
      have hmul : (AdjointSensitivity.partialJacX (fun Z W ↦ Φ (Z, W)) (ψ p.1 p.2) p.2 *ᵥ
          Pi.single (eIdx.symm j) 1) i =
          AdjointSensitivity.partialJacX (fun Z W ↦ Φ (Z, W)) (ψ p.1 p.2) p.2 i (eIdx.symm j) := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      simpa [M_mat, Matrix.submatrix_apply, AdjointSensitivity.partialJacX_def, hmul] using hvec
    simp_rw [Matrix.det_apply]
    have hsum : ∀ s : Finset (Equiv.Perm (Fin n)),
        ContinuousAt (fun p ↦ ∑ σ ∈ s, Equiv.Perm.sign σ • ∏ i : Fin n, M_mat p (σ i) i)
          (F.x₀, W_R₀) := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | @insert σ s hσ ih =>
        simp_rw [Finset.sum_insert hσ]
        refine ContinuousAt.add ?_ ih
        refine ContinuousAt.const_smul ?_ _
        have hprod : ∀ t : Finset (Fin n),
            ContinuousAt (fun p ↦ ∏ i ∈ t, M_mat p (σ i) i) (F.x₀, W_R₀) := by
          intro t; induction t using Finset.induction_on with
          | empty => simpa using continuousAt_const
          | @insert i t hi iht =>
            simp_rw [Finset.prod_insert hi]
            exact (hentry (σ i) i).mul iht
        exact hprod Finset.univ
    exact hsum Finset.univ
  have hdet₀ : (M_mat (F.x₀, W_R₀)).det ≠ 0 := by
    have h1 : M_mat (F.x₀, W_R₀) = flatJacobianMatrix F hκ hweight := by
      dsimp only [M_mat]; rw [hψ₀, flatJacobianMatrix_def]; rfl
    rw [h1]; exact ((Matrix.isUnit_iff_isUnit_det _).mp hJ).ne_zero
  refine ⟨ψ, hψ₀, hψ_cd, ?_⟩
  filter_upwards [hψ_sol, hdet_cont.eventually_ne hdet₀, hΦ_diff_ev] with p hp_sol hp_det hp
  refine ⟨hp_sol, fun Z₁ Z₂ hZ ↦ ?_⟩
  have hp_diff := DifferentiableAt.comp (g := Φ)
    (f := fun Z : JetSpace 0 (κ - MultiIndex.const m 1) ↦ (Z, p.2)) (ψ p.1 p.2) hp
    (differentiableAt_id.prodMk (differentiableAt_const p.2))
  have hsub : fderiv ℝ (fun Z ↦ Φ (Z, p.2)) (ψ p.1 p.2) (Z₁ - Z₂) = 0 := by
    rw [map_sub, sub_eq_zero]; exact hZ
  rw [← AdjointSensitivity.coordJacobian_mulVec (F := fun Z ↦ Φ (Z, p.2)) hp_diff] at hsub
  let w : Fin n → ℝ := fun k ↦ (Z₁ - Z₂) (eIdx.symm k)
  have hw_mul : M_mat p *ᵥ w = 0 := by
    ext i; rw [← congr_fun hsub i]
    simp only [Matrix.mulVec, dotProduct, M_mat, w, Matrix.submatrix_apply, id_eq]
    exact (eIdx.sum_comp fun k ↦
      AdjointSensitivity.coordJacobian (fun Z ↦ Φ (Z, p.2)) (ψ p.1 p.2) i (eIdx.symm k) *
        (Z₁ - Z₂) (eIdx.symm k)).symm.trans (Finset.sum_congr rfl fun idx _ ↦ by simp)
  have hw0 : w = 0 := by
    calc w = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ w := (Matrix.one_mulVec w).symm
      _ = ((M_mat p)⁻¹ * M_mat p) *ᵥ w := by rw [Matrix.nonsing_inv_mul _ hp_det.isUnit]
      _ = (M_mat p)⁻¹ *ᵥ (M_mat p *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hw_mul, Matrix.mulVec_zero]
  ext idx; simpa [w, sub_eq_zero] using congr_fun hw0 (eIdx idx)

/-- Bound-parameterized Implicit Function Theorem synthesis of a linearizing quasi-static
feedback `fb : QuasiStaticFeedback n m M` (eqs. (22)–(23)) exposing the local
state solver `ψ` and the exact feedback formula `F.paramInput ∘ jetSplice`. -/
theorem exists_quasiStaticFeedback_of_isUnit_jacobian_bound {n m : ℕ}
    {sys : GeneralizedDynamics n m}
    (F : GeneralizedFlatOutput sys) (κ : MultiIndex m) (hκ : 0 ≤ κ) (hκR : κ ≤ F.R)
    (hweight : MultiIndex.weight κ = (n : ℤ))
    (hJ : IsUnit (flatJacobianMatrix F hκ hweight)) (M : ℕ)
    (hRM : (F.R - MultiIndex.const m 1) - κ ≤ MultiIndex.const m (M : ℤ))
    (hSM : F.S - κ ≤ MultiIndex.const m (M : ℤ)) :
    ∃ (fb : QuasiStaticFeedback n m M)
      (ψ : (Fin n → ℝ) → JetSpace 0 ((F.R - MultiIndex.const m 1) - κ) →
        JetSpace 0 (κ - MultiIndex.const m 1)),
      IsLinearizingFeedback sys F.x₀ F.uSeq₀ F.ySeq₀ F.hB_le F.outputMap κ hκ M fb ∧
      ψ F.x₀ (jetOfSeq 0 ((F.R - MultiIndex.const m 1) - κ) (shiftedSeq κ F.ySeq₀)) =
        jetOfSeq 0 (κ - MultiIndex.const m 1) F.ySeq₀ ∧
      ContDiffAt ℝ ∞ (Function.uncurry ψ)
        (F.x₀, jetOfSeq 0 ((F.R - MultiIndex.const m 1) - κ) (shiftedSeq κ F.ySeq₀)) ∧
      (∀ᶠ p in 𝓝 (F.x₀, jetOfSeq 0 ((F.R - MultiIndex.const m 1) - κ) (shiftedSeq κ F.ySeq₀)),
        F.paramState (jetSplice hκ (F.R - MultiIndex.const m 1) (ψ p.1 p.2) p.2) = p.1) ∧
      (∀ x W, fb.feedback x W = F.paramInput (jetSplice hκ F.S
        (ψ x (jetRestrict le_rfl hRM W)) (jetRestrict le_rfl hSM W))) := by
  classical
  obtain ⟨ψ, hψ₀, hψ_cd, hψ_sol⟩ := exists_implicitFlatStateSolver_with_jac F κ hκ hweight hJ
  have hRM_L : ∀ L : ℕ,
      (F.R - MultiIndex.const m 1) - κ ≤ MultiIndex.const m ((M + L : ℕ) : ℤ) := fun L ↦
    hRM.trans (MultiIndex.const_nat_le (Nat.le_add_right M L))
  have hSM_γ : ∀ (L γ : ℕ), γ ≤ L →
      (F.S + MultiIndex.const m (γ : ℤ)) - κ ≤ MultiIndex.const m ((M + L : ℕ) : ℤ) := by
    intro L γ hγL j; have h1 := hSM j
    simp only [Pi.sub_apply, Pi.add_apply, MultiIndex.const_apply] at h1 ⊢; omega
  let fb : QuasiStaticFeedback n m M :=
    { feedback := fun x W ↦
        F.paramInput (jetSplice hκ F.S (ψ x (jetRestrict le_rfl hRM W)) (jetRestrict le_rfl hSM W))
      prolong := fun L x W ⟨j, ⟨γ, _, hγL⟩⟩ ↦
        jetIterTotalDeriv γ F.paramInput
          (jetSplice hκ (F.S + MultiIndex.const m (γ : ℤ))
            (ψ x (jetRestrict le_rfl (hRM_L L) W))
            (jetRestrict le_rfl (hSM_γ L γ (by
              simp only [MultiIndex.const_apply] at hγL; omega)) W)) j
      prolong_zero := fun x W j h0 hM ↦ by
        simp only [jetIterTotalDeriv_zero]
        congr 2
      prolong_restrict := fun {L₁ L₂} hL x W ↦ by
        ext ⟨j, ⟨γ, hγ0, hγL₁⟩⟩; simp only [jetRestrict_comp]; rfl }
  let wSeq₀ := shiftedSeq κ F.ySeq₀
  let rR (L : ℕ) := jetRestrict (A := 0) (A' := 0) le_rfl (hRM_L L)
  have hR_map_cd (L : ℕ) : ContDiff ℝ ∞
      (fun p : (Fin n → ℝ) × JetSpace 0 (MultiIndex.const m ((M + L : ℕ) : ℤ)) ↦
        (p.1, rR L p.2)) :=
    contDiff_fst.prodMk ((contDiff_jetRestrict le_rfl (hRM_L L)).comp contDiff_snd)
  have hψ_pull_cd (L : ℕ) : ContDiffAt ℝ ∞
      (fun p : (Fin n → ℝ) × JetSpace 0 (MultiIndex.const m ((M + L : ℕ) : ℤ)) ↦
        ψ p.1 (rR L p.2)) (F.x₀, jetOfSeq 0 (MultiIndex.const m ((M + L : ℕ) : ℤ)) wSeq₀) := by
    let W₀ := jetOfSeq 0 (MultiIndex.const m ((M + L : ℕ) : ℤ)) wSeq₀
    have hψ' : ContDiffAt ℝ ∞ (Function.uncurry ψ) (F.x₀, rR L W₀) := by
      dsimp only [rR]; rw [jetRestrict_jetOfSeq]; exact hψ_cd
    exact ContDiffAt.comp (g := Function.uncurry ψ) (F.x₀, W₀) hψ' (hR_map_cd L).contDiffAt
  have hY_splice : ∀ (L : ℕ) (M_L : MultiIndex m)
      (hML : M_L - κ ≤ MultiIndex.const m ((M + L : ℕ) : ℤ)),
      let W₀ := jetOfSeq 0 (MultiIndex.const m ((M + L : ℕ) : ℤ)) wSeq₀
      let Y_L : (Fin n → ℝ) × JetSpace 0 (MultiIndex.const m ((M + L : ℕ) : ℤ)) →
          JetSpace 0 M_L := fun p ↦ jetSplice hκ M_L (ψ p.1 (rR L p.2)) (jetRestrict le_rfl hML p.2)
      Y_L (F.x₀, W₀) = jetOfSeq 0 M_L F.ySeq₀ ∧ ContinuousAt Y_L (F.x₀, W₀) := by
    intro L M_L hML W₀ Y_L
    exact ⟨by dsimp only [Y_L, W₀, rR]; rw [jetRestrict_jetOfSeq, jetRestrict_jetOfSeq, hψ₀,
        jetSplice_jetOfSeq_shifted],
      (contDiff_jetSplice hκ M_L).continuous.continuousAt.comp ((hψ_pull_cd L).continuousAt.prodMk
        ((contDiff_jetRestrict le_rfl hML).continuous.continuousAt.comp continuousAt_snd))⟩
  have hbase : ∀ L : ℕ,
      fb.prolong L F.x₀ (jetOfSeq 0 (MultiIndex.const m ((M + L : ℕ) : ℤ)) wSeq₀) =
        jetOfSeq 0 (MultiIndex.const m (L : ℤ)) F.uSeq₀ := by
    intro L; ext ⟨j, ⟨γ, hγ0, hγL⟩⟩
    change jetIterTotalDeriv γ F.paramInput (jetSplice hκ (F.S + MultiIndex.const m (γ : ℤ))
      (ψ F.x₀ (jetRestrict le_rfl (hRM_L L) _)) (jetRestrict le_rfl _ _)) j = F.uSeq₀ γ j
    rw [jetRestrict_jetOfSeq, jetRestrict_jetOfSeq, hψ₀, jetSplice_jetOfSeq_shifted,
      F.paramInput_base γ]
  have hsmooth : ∀ L : ℕ, ContDiffAt ℝ ∞ (Function.uncurry (fb.prolong L))
      (F.x₀, jetOfSeq 0 (MultiIndex.const m ((M + L : ℕ) : ℤ)) wSeq₀) := by
    intro L; refine contDiffAt_pi.mpr fun idx ↦ ?_
    let W₀ := jetOfSeq 0 (MultiIndex.const m ((M + L : ℕ) : ℤ)) wSeq₀
    let Sγ := F.S + MultiIndex.const m (idx.2.1 : ℤ)
    have hSγ_le : Sγ - κ ≤ MultiIndex.const m ((M + L : ℕ) : ℤ) :=
      hSM_γ L idx.2.1 (by have h := idx.2.2.2; simp only [MultiIndex.const_apply] at h; omega)
    have hit_cd : ContDiffAt ℝ ∞ (jetIterTotalDeriv idx.2.1 F.paramInput)
        (jetSplice hκ Sγ (ψ F.x₀ (rR L W₀)) (jetRestrict le_rfl hSγ_le W₀)) := by
      have hY₀ := (hY_splice L Sγ hSγ_le).1
      dsimp only at hY₀; rw [hY₀]
      exact contDiffAt_jetIterTotalDeriv idx.2.1
        (by rw [jetRestrict_jetOfSeq]; exact F.smooth_paramInput)
    exact ((contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) idx.1).contDiffAt.comp _ hit_cd).comp (F.x₀, W₀)
      ((contDiff_jetSplice hκ Sγ).contDiffAt.comp (F.x₀, W₀)
        ((hψ_pull_cd L).prodMk ((contDiff_jetRestrict le_rfl hSγ_le).comp contDiff_snd).contDiffAt))
  have hlin_io : ∀ N : ℕ,
      let K := κ + MultiIndex.const m (N : ℤ)
      let L := F.l₀ + MultiIndex.natBound K
      ∀ᶠ p in 𝓝 (F.x₀, jetOfSeq 0 (MultiIndex.const m ((M + L : ℕ) : ℤ)) wSeq₀),
        ∀ (j : Fin m) (α : ℕ) (hκj : κ j ≤ (α : ℤ)) (hKj : (α : ℤ) ≤ K j),
          sysOutputJet sys F.hB_le F.outputMap K
            (fun j ↦ by have h := le_const_natBound_self K j; omega)
            (Nat.le_add_right F.l₀ _)
            p.1 (prolongFeedback sys fb L p.1 p.2) ⟨j, ⟨α, (hκ j).trans hκj, hKj⟩⟩ =
          p.2 ⟨j, ⟨α - (κ j).toNat, Nat.cast_nonneg _, by
            have h0 : (0 : ℤ) ≤ κ j := hκ j
            have hN_le : (N : ℤ) ≤ (K.natBound : ℤ) :=
              (by simp only [K, Pi.add_apply, MultiIndex.const_apply]; omega :
                (N : ℤ) ≤ K j).trans (MultiIndex.le_const_natBound K j)
            dsimp only [L]; simp only [K, Pi.add_apply, MultiIndex.const_apply] at hKj
            simp only [MultiIndex.const_apply]; omega⟩⟩ := by
    intro N K L
    let W₀ := jetOfSeq 0 (MultiIndex.const m ((M + L : ℕ) : ℤ)) wSeq₀
    let M_big := K ⊔ (F.R - MultiIndex.const m 1) ⊔ (F.S + MultiIndex.const m (L : ℤ))
    have hM_big : M_big - κ ≤ MultiIndex.const m ((M + L : ℕ) : ℤ) := by
      intro j; have h0 := hκ j; have hRj := F.nonneg_R j; have hSj := F.nonneg_S j
      have h1 := hRM j; have h2 := hSM j; have hK_le := le_const_natBound_self K j
      dsimp only [M_big, K, L] at hK_le ⊢
      simp only [Pi.zero_apply, Pi.sub_apply, Pi.sup_apply, Pi.add_apply,
        MultiIndex.const_apply] at h0 hRj hSj h1 h2 hK_le ⊢
      omega
    let Y_cand : (Fin n → ℝ) × JetSpace 0 (MultiIndex.const m ((M + L : ℕ) : ℤ)) →
        JetSpace 0 M_big := fun p ↦ jetSplice hκ M_big (ψ p.1 (rR L p.2))
      (jetRestrict le_rfl hM_big p.2)
    obtain ⟨hY_at₀, hY_cont⟩ := hY_splice L M_big hM_big
    have hψ_ev : ∀ᶠ p in 𝓝 (F.x₀, W₀),
        F.paramState (jetSplice hκ (F.R - MultiIndex.const m 1)
          (ψ p.1 (rR L p.2)) (rR L p.2)) = p.1 :=
      ((hR_map_cd L).continuous.continuousAt.eventually (by
        dsimp only [rR]; rw [jetRestrict_jetOfSeq]; exact hψ_sol)).mono fun _ (hp : _ ∧ _) ↦ hp.1
    have hrinv_all : ∀ idx : JetIdx κ K, ∀ᶠ p in 𝓝 (F.x₀, W₀),
        sysIterDeriv sys F.hB_le idx.2.1 F.outputMap
          (F.paramState (jetRestrict le_rfl (le_sup_right.trans le_sup_left) (Y_cand p)))
          (prolongMap F.paramInput (MultiIndex.const m ((F.l₀ + idx.2.1 : ℕ) : ℤ)) le_rfl
            (jetRestrict (A' := 0) (B' := M_big) le_rfl
              ((add_le_add_right (MultiIndex.const_nat_le (Nat.add_le_add_left
                (Int.ofNat_le.mp (idx.2.2.2.trans (MultiIndex.le_const_natBound K idx.1))) F.l₀))
                F.S).trans le_sup_right)
              (Y_cand p))) idx.1 =
        Y_cand p ⟨idx.1, ⟨idx.2.1, (hκ idx.1).trans idx.2.2.1,
          idx.2.2.2.trans (le_sup_left.trans le_sup_left)⟩⟩ := by
      intro idx
      let M_k := (F.R - MultiIndex.const m 1) ⊔
        (F.S + MultiIndex.const m ((F.l₀ + idx.2.1 : ℕ) : ℤ)) ⊔ MultiIndex.const m (idx.2.1 : ℤ)
      have hMk : M_k ≤ M_big := by
        intro j; have h0 := idx.2.2.2; have hSj := F.nonneg_S j
        have h2 := le_const_natBound_self K idx.1
        have hKj_bound := le_const_natBound_self K j
        dsimp only [M_k, M_big, L]
        simp only [Pi.zero_apply, Pi.sup_apply, Pi.add_apply,
          MultiIndex.const_apply] at h0 hSj h2 hKj_bound ⊢
        omega
      have hev := ((jetRestrictCLM le_rfl hMk).continuous.continuousAt.comp hY_cont).eventually
        (p := fun Y : JetSpace 0 M_k ↦
          sysIterDeriv sys F.hB_le idx.2.1 F.outputMap
            (F.paramState (jetRestrict le_rfl (le_sup_left.trans le_sup_left) Y))
            (prolongMap F.paramInput (MultiIndex.const m ((F.l₀ + idx.2.1 : ℕ) : ℤ)) le_rfl
              (jetRestrict le_rfl (le_sup_right.trans le_sup_left) Y)) idx.1 =
          Y ⟨idx.1, ⟨idx.2.1, (hκ idx.1).trans idx.2.2.1,
            (le_sup_right : MultiIndex.const m (idx.2.1 : ℤ) ≤ M_k) idx.1⟩⟩)
        (by
          change ∀ᶠ Y in 𝓝 (jetRestrict le_rfl hMk (Y_cand (F.x₀, W₀))), _
          rw [show jetRestrict le_rfl hMk (Y_cand (F.x₀, W₀)) = jetOfSeq 0 M_k F.ySeq₀ from
            (congr_arg (jetRestrict le_rfl hMk) hY_at₀).trans (jetRestrict_jetOfSeq _ _ _)]
          exact (F.right_inv idx.2.1).mono fun Y hY ↦ congr_fun hY idx.1)
      exact hev.mono fun p hp ↦ by
        have hp' : sysIterDeriv sys F.hB_le idx.2.1 F.outputMap
            (F.paramState (jetRestrict le_rfl (le_sup_left.trans le_sup_left)
              (jetRestrict le_rfl hMk (Y_cand p))))
            (prolongMap F.paramInput (MultiIndex.const m ((F.l₀ + idx.2.1 : ℕ) : ℤ)) le_rfl
              (jetRestrict le_rfl (le_sup_right.trans le_sup_left)
                (jetRestrict le_rfl hMk (Y_cand p)))) idx.1 =
            jetRestrict le_rfl hMk (Y_cand p) ⟨idx.1, ⟨idx.2.1, (hκ idx.1).trans idx.2.2.1,
              (le_sup_right : MultiIndex.const m (idx.2.1 : ℤ) ≤ M_k) idx.1⟩⟩ := hp
        rw [jetRestrict_comp, jetRestrict_comp] at hp'
        rw [jetRestrict_apply] at hp'
        · exact hp'
        · exact (hκ idx.1).trans idx.2.2.1
        · exact (le_sup_right : MultiIndex.const m (idx.2.1 : ℤ) ≤ M_k) idx.1
    filter_upwards [hψ_ev, Filter.eventually_all.mpr hrinv_all] with p hp_state hp_rinv j α hκj hKj
    rw [sysOutputJet_apply]
    · have hstate_eq :
          F.paramState (jetRestrict le_rfl (le_sup_right.trans le_sup_left) (Y_cand p)) = p.1 := by
        dsimp only [Y_cand]; rw [jetRestrict_jetSplice_le]; exact hp_state
      have hinput_eq :
          prolongMap F.paramInput (MultiIndex.const m ((F.l₀ + α : ℕ) : ℤ)) le_rfl
            (jetRestrict le_rfl ((add_le_add_right (MultiIndex.const_nat_le (Nat.add_le_add_left
              (Int.ofNat_le.mp (hKj.trans (MultiIndex.le_const_natBound K j))) F.l₀))
              F.S).trans le_sup_right) (Y_cand p)) =
          jetRestrict le_rfl (MultiIndex.const_nat_le (by
            have h := le_const_natBound_self K j; omega)) (prolongFeedback sys fb L p.1 p.2) := by
        ext ⟨i, ⟨γ, hγ0, hγL⟩⟩
        change jetIterTotalDeriv γ F.paramInput
          (jetRestrict le_rfl _ (jetRestrict le_rfl _ (Y_cand p))) i =
          jetIterTotalDeriv γ F.paramInput
            (jetSplice hκ (F.S + MultiIndex.const m (γ : ℤ))
              (ψ p.1 (jetRestrict le_rfl (hRM_L L) p.2))
              (jetRestrict le_rfl (hSM_γ L γ (by
                have h := le_const_natBound_self K j
                simp only [MultiIndex.const_apply] at hγL; omega)) p.2)) i
        rw [jetRestrict_comp]; congr 1
      have hout := hp_rinv ⟨j, ⟨α, hκj, hKj⟩⟩
      rw [hstate_eq, hinput_eq] at hout; rw [hout]
      · dsimp only [Y_cand]
        rw [jetSplice_apply_ge]
        · rfl
        · exact (hκ j).trans hκj
        · exact hKj.trans ((le_sup_left.trans le_sup_left : K ≤
            K ⊔ (F.R - MultiIndex.const m 1) ⊔ (F.S + MultiIndex.const m (L : ℤ))) j)
        · exact hκj
    · exact (hκ j).trans hκj
    · exact hKj
  refine ⟨fb, ψ, ⟨⟨hsmooth, ?_⟩, hbase, hlin_io⟩,
    hψ₀, hψ_cd, hψ_sol.mono fun _ h ↦ h.1, fun _ _ ↦ rfl⟩
  intro k
  let K_B := MultiIndex.natBound sys.B
  let L_k := max (k + 1) K_B
  let W₀ := jetOfSeq 0 (MultiIndex.const m ((M + L_k : ℕ) : ℤ)) wSeq₀
  let M_ode := F.R ⊔ (F.S + MultiIndex.const m (L_k : ℤ))
  have hM_ode : M_ode - κ ≤ MultiIndex.const m ((M + L_k : ℕ) : ℤ) := by
    intro j; have h1 := hRM j; have h2 := hSM j
    have hLk : 1 ≤ L_k := le_trans (Nat.le_add_left 1 k) (le_max_left (k + 1) K_B)
    dsimp only [M_ode]
    simp only [Pi.sub_apply, Pi.sup_apply, Pi.add_apply, MultiIndex.const_apply] at h1 h2 ⊢; omega
  let Y_ode : (Fin n → ℝ) × JetSpace 0 (MultiIndex.const m ((M + L_k : ℕ) : ℤ)) →
      JetSpace 0 M_ode := fun p ↦ jetSplice hκ M_ode (ψ p.1 (rR L_k p.2))
    (jetRestrict le_rfl hM_ode p.2)
  obtain ⟨hY_at₀, hY_cont⟩ := hY_splice L_k M_ode hM_ode
  have hR_le_Mode : (F.R - MultiIndex.const m 1) + MultiIndex.const m 1 ≤ M_ode :=
    Pi.le_def.mpr fun j ↦ by
      have h : F.R j ≤ M_ode j := le_sup_left
      simp only [Pi.add_apply, Pi.sub_apply, MultiIndex.const_apply]; omega
  have hR0_le_Mode : F.R - MultiIndex.const m 1 ≤ M_ode :=
    (MultiIndex.le_add_const _ one_pos.le).trans hR_le_Mode
  have hκ1_le_Mode : (κ - MultiIndex.const m 1) + MultiIndex.const m 1 ≤ M_ode :=
    Pi.le_def.mpr fun j ↦ by
      have h1 := hκR j; have h2 := hR_le_Mode j
      simp only [Pi.add_apply, Pi.sub_apply, MultiIndex.const_apply] at h1 h2 ⊢; omega
  let P_R (y : (Fin n → ℝ) × JetSpace 0 ((F.R - MultiIndex.const m 1) - κ)) : Prop :=
    (F.paramState (jetSplice hκ (F.R - MultiIndex.const m 1) (ψ y.1 y.2) y.2) = y.1 ∧
     Function.Injective
       (fderiv ℝ (fun Z ↦ F.paramState (jetSplice hκ (F.R - MultiIndex.const m 1) Z y.2))
         (ψ y.1 y.2))) ∧
    (∀ᶠ q in 𝓝 y,
      F.paramState (jetSplice hκ (F.R - MultiIndex.const m 1) (ψ q.1 q.2) q.2) = q.1) ∧
    DifferentiableAt ℝ (Function.uncurry ψ) y
  have hψ_R_ev : ∀ᶠ p in 𝓝 (F.x₀, W₀), P_R (p.1, rR L_k p.2) := by
    refine (hR_map_cd L_k).continuous.continuousAt.eventually (p := P_R) ?_
    dsimp only [P_R, rR]; rw [jetRestrict_jetOfSeq]
    exact hψ_sol.and ((eventually_eventually_nhds.mpr (hψ_sol.mono fun _ h ↦ h.1)).and
      (eventually_differentiableAt_of_contDiffAt_one hψ_cd))
  have hode_ev : ∀ᶠ p in 𝓝 (F.x₀, W₀),
      jetTotalDeriv F.paramState (jetRestrict le_rfl hR_le_Mode (Y_ode p)) =
      sys.rhs p.1 (jetRestrict le_rfl (MultiIndex.le_const_natBound sys.B)
        (jetRestrict le_rfl (MultiIndex.const_nat_le (le_max_right (k + 1) K_B))
          (fb.prolong L_k p.1 p.2))) := by
    have hMode₀ : F.R ⊔ (F.S + MultiIndex.const m (K_B : ℤ)) ≤ M_ode :=
      sup_le le_sup_left ((add_le_add_right (MultiIndex.const_nat_le (le_max_right (k + 1) K_B))
        F.S).trans le_sup_right)
    have h1 := ((jetRestrictCLM le_rfl hMode₀).continuous.continuousAt.comp hY_cont).eventually
      (p := fun Y : JetSpace 0 (F.R ⊔ (F.S + MultiIndex.const m (K_B : ℤ))) ↦
        jetTotalDeriv F.paramState (jetRestrict le_rfl (Pi.le_def.mpr fun j ↦ by
          have h : F.R j ≤ (F.R ⊔ (F.S + MultiIndex.const m (K_B : ℤ))) j := le_sup_left
          simp only [Pi.add_apply, Pi.sub_apply, MultiIndex.const_apply]; omega) Y) =
        sys.rhs (F.paramState (jetRestrict le_rfl (Pi.le_def.mpr fun j ↦ by
          have h : F.R j ≤ (F.R ⊔ (F.S + MultiIndex.const m (K_B : ℤ))) j := le_sup_left
          simp only [Pi.sub_apply, MultiIndex.const_apply]; omega) Y))
          (prolongMap F.paramInput sys.B (MultiIndex.le_const_natBound sys.B)
            (jetRestrict le_rfl le_sup_right Y)))
      (by
        change ∀ᶠ y in 𝓝 (jetRestrict le_rfl hMode₀ (Y_ode (F.x₀, W₀))), _
        rw [show jetRestrict le_rfl hMode₀ (Y_ode (F.x₀, W₀)) =
            jetOfSeq 0 (F.R ⊔ (F.S + MultiIndex.const m (K_B : ℤ))) F.ySeq₀ from
          (congr_arg (jetRestrict le_rfl hMode₀) hY_at₀).trans (jetRestrict_jetOfSeq _ _ _)]
        exact F.ode_compat)
    filter_upwards [h1, hψ_R_ev] with p hp_ode hp_ψ
    dsimp only [Function.comp_def] at hp_ode
    have hx_eq :
        F.paramState (jetRestrict le_rfl (Pi.le_def.mpr fun j ↦ by
          have h : F.R j ≤ (F.R ⊔ (F.S + MultiIndex.const m (K_B : ℤ))) j := le_sup_left
          simp only [Pi.sub_apply, MultiIndex.const_apply]; omega)
          (jetRestrictCLM le_rfl hMode₀ (Y_ode p))) = p.1 := by
      change F.paramState (jetRestrict le_rfl _ (jetRestrict le_rfl hMode₀ (Y_ode p))) = p.1
      dsimp only [Y_ode]; rw [jetRestrict_comp, jetRestrict_jetSplice_le]
      · exact hp_ψ.1.1
      · exact hRM_L L_k
    have hu_eq : prolongMap F.paramInput sys.B (MultiIndex.le_const_natBound sys.B)
          (jetRestrict le_rfl le_sup_right (jetRestrictCLM le_rfl hMode₀ (Y_ode p))) =
        jetRestrict le_rfl (MultiIndex.le_const_natBound sys.B)
          (jetRestrict le_rfl (MultiIndex.const_nat_le (le_max_right (k + 1) K_B))
            (fb.prolong L_k p.1 p.2)) := by
      ext ⟨i, ⟨γ, hγ0, hγB⟩⟩
      change jetIterTotalDeriv γ F.paramInput
        (jetRestrict le_rfl _ (jetRestrict le_rfl _ (jetRestrict le_rfl hMode₀ (Y_ode p)))) i = _
      simp only [fb, jetRestrict_comp]
      congr 1
    have hlhs_eq :
        jetTotalDeriv F.paramState (jetRestrict le_rfl (Pi.le_def.mpr fun j ↦ by
          have h : F.R j ≤ (F.R ⊔ (F.S + MultiIndex.const m (K_B : ℤ))) j := le_sup_left
          simp only [Pi.add_apply, Pi.sub_apply, MultiIndex.const_apply]; omega)
          (jetRestrictCLM le_rfl hMode₀ (Y_ode p))) =
        jetTotalDeriv F.paramState (jetRestrict le_rfl hR_le_Mode (Y_ode p)) := by
      change jetTotalDeriv F.paramState
        (jetRestrict le_rfl _ (jetRestrict le_rfl hMode₀ (Y_ode p))) = _
      rw [jetRestrict_comp]
    rw [hx_eq, hu_eq, hlhs_eq] at hp_ode; exact hp_ode
  let uk : (Fin n → ℝ) → JetSpace 0 (MultiIndex.const m ((M + k : ℕ) : ℤ)) → (Fin m → ℝ) :=
    fun x' W' j ↦ fb.prolong k x' W' ⟨j, ⟨k, Nat.cast_nonneg k, le_rfl⟩⟩
  have huk_cd : ContDiffAt ℝ ∞ (Function.uncurry uk)
      (F.x₀, jetOfSeq 0 (MultiIndex.const m ((M + k : ℕ) : ℤ)) wSeq₀) :=
    contDiffAt_pi.mpr fun j ↦ (contDiff_apply ℝ (fun _ : JetIdx 0 (MultiIndex.const m (k : ℤ)) ↦ ℝ)
      ⟨j, ⟨k, Nat.cast_nonneg k, le_rfl⟩⟩).contDiffAt.comp _ (hsmooth k)
  let Sk := F.S + MultiIndex.const m (k : ℤ)
  have hit_cd := contDiffAt_jetIterTotalDeriv k
    (by rw [jetRestrict_jetOfSeq]; exact F.smooth_paramInput)
  let hWk_le : MultiIndex.const m ((M + k : ℕ) : ℤ) ≤ MultiIndex.const m ((M + L_k : ℕ) : ℤ) :=
    MultiIndex.const_nat_le (Nat.add_le_add_left (Nat.le_of_succ_le (le_max_left (k + 1) K_B)) M)
  have hSk_le_Mode : Sk ≤ M_ode :=
    (add_le_add_right (MultiIndex.const_nat_le (Nat.le_of_succ_le (le_max_left (k + 1) K_B)))
      F.S).trans le_sup_right
  have hSk1_le_Mode : Sk + MultiIndex.const m 1 ≤ M_ode :=
    (MultiIndex.add_const_add_one_le F.S k).trans
      ((add_le_add_right (MultiIndex.const_nat_le (le_max_left (k + 1) K_B)) F.S).trans
        le_sup_right)
  filter_upwards [hode_ev, hψ_R_ev,
    ((contDiff_fst.prodMk ((contDiff_jetRestrict le_rfl hWk_le).comp contDiff_snd)).continuous
      |>.continuousAt.eventually (by
        dsimp only [Function.comp_def]; rw [jetRestrict_jetOfSeq]
        exact eventually_differentiableAt_of_contDiffAt_one huk_cd)),
    ((jetRestrictCLM le_rfl hR0_le_Mode).continuous.continuousAt.comp hY_cont).eventually
      (p := fun Y : JetSpace 0 (F.R - MultiIndex.const m 1) ↦ DifferentiableAt ℝ F.paramState Y)
      (by
        change ∀ᶠ Y in 𝓝 (jetRestrict le_rfl hR0_le_Mode (Y_ode (F.x₀, W₀))), _
        rw [show jetRestrict le_rfl hR0_le_Mode (Y_ode (F.x₀, W₀)) =
            jetOfSeq 0 (F.R - MultiIndex.const m 1) F.ySeq₀ from
          (congr_arg (jetRestrict le_rfl hR0_le_Mode) hY_at₀).trans (jetRestrict_jetOfSeq _ _ _)]
        exact eventually_differentiableAt_of_contDiffAt_one F.smooth_paramState),
    ((jetRestrictCLM le_rfl hSk_le_Mode).continuous.continuousAt.comp hY_cont).eventually
      (p := fun Y : JetSpace 0 Sk ↦ DifferentiableAt ℝ (jetIterTotalDeriv k F.paramInput) Y)
      (by
        change ∀ᶠ Y in 𝓝 (jetRestrict le_rfl hSk_le_Mode (Y_ode (F.x₀, W₀))), _
        rw [show jetRestrict le_rfl hSk_le_Mode (Y_ode (F.x₀, W₀)) = jetOfSeq 0 Sk F.ySeq₀ from
          (congr_arg (jetRestrict le_rfl hSk_le_Mode) hY_at₀).trans (jetRestrict_jetOfSeq _ _ _)]
        exact eventually_differentiableAt_of_contDiffAt_one hit_cd)]
    with p hp_ode hp_ψ huk_diff hps_diff hit_diff
  obtain ⟨hp_sol, hp_sol_nh, hψ_diff⟩ := hp_ψ
  let v_x := sys.rhs p.1 (jetRestrict le_rfl (MultiIndex.le_const_natBound sys.B)
    (jetRestrict le_rfl (MultiIndex.const_nat_le (le_max_right (k + 1) K_B))
      (fb.prolong L_k p.1 p.2)))
  let hWk1_le : MultiIndex.const m ((M + k : ℕ) : ℤ) + MultiIndex.const m 1 ≤
      MultiIndex.const m ((M + L_k : ℕ) : ℤ) :=
    MultiIndex.const_nat_le (by dsimp only [L_k, K_B]; omega)
  let hWR1_le : ((F.R - MultiIndex.const m 1) - κ) + MultiIndex.const m 1 ≤
      MultiIndex.const m ((M + L_k : ℕ) : ℤ) := by
    intro j; have h1 := hRM j
    have hLk : 1 ≤ L_k := le_trans (Nat.le_add_left 1 k) (le_max_left _ _)
    simp only [Pi.add_apply, MultiIndex.const_apply] at h1 ⊢; omega
  let hSkκ1_le : (Sk - κ) + MultiIndex.const m 1 ≤ MultiIndex.const m ((M + L_k : ℕ) : ℤ) := by
    intro j; have h1 := hSM j; have hLk : k + 1 ≤ L_k := le_max_left (k + 1) K_B
    dsimp only [Sk]; simp only [Pi.sub_apply, Pi.add_apply, MultiIndex.const_apply] at h1 ⊢; omega
  let v_W := jetStepUp (MultiIndex.const m ((M + k : ℕ) : ℤ)) (jetRestrict le_rfl hWk1_le p.2)
  let v_WR := jetStepUp ((F.R - MultiIndex.const m 1) - κ) (jetRestrict le_rfl hWR1_le p.2)
  let W_R_p := rR L_k p.2
  let Z_p := ψ p.1 W_R_p
  let dZ := fderiv ℝ (Function.uncurry ψ) (p.1, W_R_p) (v_x, v_WR)
  let dZ_true := jetStepUp (κ - MultiIndex.const m 1) (jetRestrict le_rfl hκ1_le_Mode (Y_ode p))
  have hdZ_eq : dZ = dZ_true := by
    refine hp_sol.2 ?_
    have hsp_R : jetRestrict le_rfl hR0_le_Mode (Y_ode p) =
        jetSplice hκ (F.R - MultiIndex.const m 1) Z_p W_R_p := by
      dsimp only [Y_ode, Z_p, W_R_p, rR]; exact jetRestrict_jetSplice_le hκ _ _ _ _ _
    have hps_diff' : DifferentiableAt ℝ F.paramState
        (jetSplice hκ (F.R - MultiIndex.const m 1) Z_p W_R_p) := by rw [← hsp_R]; exact hps_diff
    let Φ_R := F.paramState ∘ jetSpliceCLM hκ (F.R - MultiIndex.const m 1)
    have hΦ_R_diff := hps_diff'.comp (Z_p, W_R_p) (jetSpliceCLM hκ _).differentiableAt
    have hΦ_split : ∀ u1 u2,
        fderiv ℝ (fun Z ↦ Φ_R (Z, W_R_p)) Z_p u1 + fderiv ℝ (fun W' ↦ Φ_R (Z_p, W')) W_R_p u2 =
        fderiv ℝ Φ_R (Z_p, W_R_p) (u1, u2) := fun u1 u2 ↦ by
      rw [fderiv_prod_in_left hΦ_R_diff, fderiv_prod_in_right hΦ_R_diff, ← map_add]
      congr 1; ext <;> simp
    have htrue_val : fderiv ℝ Φ_R (Z_p, W_R_p) (dZ_true, v_WR) = v_x := by
      have hsp_shift : jetSplice hκ (F.R - MultiIndex.const m 1) dZ_true v_WR =
          jetStepUp (F.R - MultiIndex.const m 1) (jetRestrict le_rfl hR_le_Mode (Y_ode p)) :=
        jetSplice_stepUp hκ hR_le_Mode hM_ode hκ1_le_Mode hWR1_le _ p.2
      have hcomp_v := DFunLike.congr_fun
        (fderiv_comp (Z_p, W_R_p) hps_diff'
          (jetSpliceCLM hκ (F.R - MultiIndex.const m 1)).differentiableAt)
        (dZ_true, v_WR)
      rw [(jetSpliceCLM hκ (F.R - MultiIndex.const m 1)).fderiv, ContinuousLinearMap.comp_apply]
        at hcomp_v
      change fderiv ℝ Φ_R (Z_p, W_R_p) (dZ_true, v_WR) = _ at hcomp_v; rw [hcomp_v]
      change fderiv ℝ F.paramState (jetSplice hκ (F.R - MultiIndex.const m 1) Z_p W_R_p)
        (jetSplice hκ (F.R - MultiIndex.const m 1) dZ_true v_WR) = v_x
      rw [hsp_shift, ← AdjointSensitivity.coordJacobian_mulVec hps_diff', ← hsp_R,
        ← jetRestrict_comp (hA₁ := le_rfl) (hA₂ := le_rfl)
          (hB₁ := MultiIndex.le_add_const _ one_pos.le) (hB₂ := hR_le_Mode),
        ← jetTotalDeriv_eq_mulVec]
      exact hp_ode
    have hdZ_val : fderiv ℝ Φ_R (Z_p, W_R_p) (dZ, v_WR) = v_x := by
      have hchain_v := DFunLike.congr_fun
        (fderiv_comp (p.1, W_R_p) hΦ_R_diff (hψ_diff.prodMk differentiableAt_snd)) (v_x, v_WR)
      have hpair_d : fderiv ℝ (fun x ↦ (Function.uncurry ψ x, x.2)) (p.1, W_R_p) =
          (fderiv ℝ (Function.uncurry ψ) (p.1, W_R_p)).prod (ContinuousLinearMap.snd ℝ _ _) :=
        (hψ_diff.hasFDerivAt.prodMk hasFDerivAt_snd).fderiv
      have hcomp_id : fderiv ℝ (Φ_R ∘ fun q : (Fin n → ℝ) ×
          JetSpace 0 ((F.R - MultiIndex.const m 1) - κ) ↦ (ψ q.1 q.2, q.2))
          (p.1, W_R_p) (v_x, v_WR) = v_x := by
        have hfn_eq : (fun q : (Fin n → ℝ) × JetSpace 0 ((F.R - MultiIndex.const m 1) - κ) ↦
            Φ_R (ψ q.1 q.2, q.2)) =ᶠ[𝓝 (p.1, W_R_p)] Prod.fst := hp_sol_nh
        change fderiv ℝ (fun q : (Fin n → ℝ) × JetSpace 0 ((F.R - MultiIndex.const m 1) - κ) ↦
          Φ_R (ψ q.1 q.2, q.2)) (p.1, W_R_p) (v_x, v_WR) = v_x
        rw [hfn_eq.fderiv_eq, hasFDerivAt_fst.fderiv]; rfl
      rw [ContinuousLinearMap.comp_apply, hpair_d] at hchain_v
      exact hchain_v.symm.trans hcomp_id
    change fderiv ℝ (fun Z ↦ Φ_R (Z, W_R_p)) Z_p dZ = fderiv ℝ (fun Z ↦ Φ_R (Z, W_R_p)) Z_p dZ_true
    apply add_right_cancel (b := fderiv ℝ (fun W' ↦ Φ_R (Z_p, W')) W_R_p v_WR)
    rw [hΦ_split, hΦ_split]; exact hdZ_val.trans htrue_val.symm
  refine (AdjointSensitivity.fderiv_uncurry_vec huk_diff v_x v_W).symm.trans ?_
  have hSk1_eq : Sk + MultiIndex.const m 1 = F.S + MultiIndex.const m ((k + 1 : ℕ) : ℤ) := by
    ext j; simp only [Sk, Pi.add_apply, MultiIndex.const_apply]; omega
  have hSk1'_le_Mode : F.S + MultiIndex.const m ((k + 1 : ℕ) : ℤ) ≤ M_ode :=
    hSk1_eq ▸ hSk1_le_Mode
  have hchain_uk :
      fderiv ℝ (Function.uncurry uk) (p.1, jetRestrict le_rfl hWk_le p.2) (v_x, v_W) =
      jetIterTotalDeriv (k + 1) F.paramInput (jetRestrict le_rfl hSk1'_le_Mode (Y_ode p)) := by
    let L_r : ((Fin n → ℝ) × JetSpace 0 (MultiIndex.const m ((M + k : ℕ) : ℤ))) →L[ℝ]
        ((Fin n → ℝ) × JetSpace 0 ((F.R - MultiIndex.const m 1) - κ)) :=
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ)
        (JetSpace 0 (MultiIndex.const m ((M + k : ℕ) : ℤ)))).prod
        ((jetRestrictCLM le_rfl (hRM_L k)).comp (ContinuousLinearMap.snd ℝ (Fin n → ℝ) _))
    let L_r2 : ((Fin n → ℝ) × JetSpace 0 (MultiIndex.const m ((M + k : ℕ) : ℤ))) →L[ℝ]
        JetSpace 0 (Sk - κ) :=
      (jetRestrictCLM le_rfl (hSM_γ k k le_rfl)).comp (ContinuousLinearMap.snd ℝ (Fin n → ℝ) _)
    let Y_Sk_of : (Fin n → ℝ) × JetSpace 0 (MultiIndex.const m ((M + k : ℕ) : ℤ)) →
        JetSpace 0 Sk := fun q ↦ jetSpliceCLM hκ Sk (ψ (L_r q).1 (L_r q).2, L_r2 q)
    have hYSk_eq : Y_Sk_of (p.1, jetRestrict le_rfl hWk_le p.2) =
        jetRestrict le_rfl hSk_le_Mode (Y_ode p) := by
      dsimp only [Y_Sk_of, jetSpliceCLM, Y_ode, ContinuousLinearMap.coe_mk']
      change jetSplice hκ Sk _ _ = _
      rw [jetRestrict_jetSplice_le]
      · rfl
      · exact (hSM_γ k k le_rfl).trans hWk_le
    have hpt : L_r (p.1, jetRestrict le_rfl hWk_le p.2) = (p.1, W_R_p) := rfl
    have hψ_comp := DifferentiableAt.comp (g := Function.uncurry ψ)
      (p.1, jetRestrict le_rfl hWk_le p.2) (by rw [hpt]; exact hψ_diff) L_r.differentiableAt
    have hit_diff' : DifferentiableAt ℝ (jetIterTotalDeriv k F.paramInput)
        (Y_Sk_of (p.1, jetRestrict le_rfl hWk_le p.2)) := by rw [hYSk_eq]; exact hit_diff
    rw [show Function.uncurry uk = jetIterTotalDeriv k F.paramInput ∘ Y_Sk_of from rfl,
      fderiv_comp _ hit_diff'
        ((jetSpliceCLM hκ Sk).differentiableAt.comp _ (hψ_comp.prodMk L_r2.differentiableAt)),
      ContinuousLinearMap.comp_apply]
    have hlin_YSk : fderiv ℝ Y_Sk_of (p.1, jetRestrict le_rfl hWk_le p.2) (v_x, v_W) =
        jetStepUp Sk (jetRestrict le_rfl hSk1_le_Mode (Y_ode p)) := by
      have hd1 : fderiv ℝ (Function.uncurry ψ ∘ L_r)
          (p.1, jetRestrict le_rfl hWk_le p.2) (v_x, v_W) = dZ := by
        rw [fderiv_comp _ (by rw [hpt]; exact hψ_diff) L_r.differentiableAt,
          ContinuousLinearMap.comp_apply, L_r.fderiv, hpt]; rfl
      have hY_chain := DFunLike.congr_fun
        (fderiv_comp (p.1, jetRestrict le_rfl hWk_le p.2)
          (jetSpliceCLM hκ Sk).differentiableAt (hψ_comp.prodMk L_r2.differentiableAt)) (v_x, v_W)
      have hprod_der :
          fderiv ℝ (fun x ↦ ((Function.uncurry ψ ∘ ⇑L_r) x, L_r2 x))
            (p.1, jetRestrict le_rfl hWk_le p.2) =
          (fderiv ℝ (Function.uncurry ψ ∘ ⇑L_r) (p.1, jetRestrict le_rfl hWk_le p.2)).prod L_r2 :=
        (hψ_comp.hasFDerivAt.prodMk
          (L_r2.hasFDerivAt (x := (p.1, jetRestrict le_rfl hWk_le p.2)))).fderiv
      rw [(jetSpliceCLM hκ Sk).fderiv, ContinuousLinearMap.comp_apply,
        hprod_der, ContinuousLinearMap.prod_apply, hd1, hdZ_eq] at hY_chain
      refine hY_chain.trans ?_
      change jetSplice hκ Sk dZ_true
        (jetStepUp (Sk - κ) (jetRestrict le_rfl hSkκ1_le p.2)) = _
      exact jetSplice_stepUp hκ hSk1_le_Mode hM_ode hκ1_le_Mode hSkκ1_le _ p.2
    have hit_diff'' : DifferentiableAt ℝ (jetIterTotalDeriv k F.paramInput)
        (jetRestrict le_rfl hSk_le_Mode (Y_ode p)) := hYSk_eq ▸ hit_diff'
    rw [hYSk_eq, hlin_YSk, ← AdjointSensitivity.coordJacobian_mulVec hit_diff'',
      ← jetRestrict_comp (hA₁ := le_rfl) (hA₂ := le_rfl)
        (hB₁ := MultiIndex.le_add_const _ one_pos.le) (hB₂ := hSk1_le_Mode),
      ← jetTotalDeriv_eq_mulVec]
    rw [jetIterTotalDeriv_succ]
    congr 1
  dsimp only [Function.comp_def]; rw [hchain_uk]; ext j
  have hsp_k1 : jetRestrict le_rfl hSk1'_le_Mode (Y_ode p) =
      jetSplice hκ (F.S + MultiIndex.const m ((k + 1 : ℕ) : ℤ))
        (ψ p.1 (rR L_k p.2))
        (jetRestrict le_rfl (hSM_γ L_k (k + 1) (by
          have h := (le_max_left (k + 1) K_B : k + 1 ≤ L_k); omega)) p.2) := by
    dsimp only [Y_ode]; exact jetRestrict_jetSplice_le hκ _ _ _ _ _
  simp only [fb, jetIterTotalDeriv_succ, hsp_k1]
  rfl

/-- **Implicit Function Theorem Synthesis of Linearizing Quasi-Static Feedback** (eqs.
(22)–(23)): whenever the `n × n` Jacobian `∂_{y_{[0, κ - 1]}} F_{x̃}|_{y₀}` is invertible,
substituting `y_{[0, κ - 1]} = ψ̃(x̃, w_{[0, R - κ - 1]})` and `y_{[κ, S]} = w_{[0, S - κ]}` into
`F_u` yields a smooth linearizing quasi-static feedback law `u = α(x̃, w_{[0, M]})`. -/
theorem exists_quasiStaticFeedback_of_isUnit_jacobian {n m : ℕ} {sys : GeneralizedDynamics n m}
    (F : GeneralizedFlatOutput sys) (κ : MultiIndex m) (hκ : 0 ≤ κ) (hκR : κ ≤ F.R)
    (hweight : MultiIndex.weight κ = (n : ℤ))
    (hJ : IsUnit (flatJacobianMatrix F hκ hweight)) :
    ∃ (M : ℕ) (fb : QuasiStaticFeedback n m M),
      IsLinearizingFeedback sys F.x₀ F.uSeq₀ F.ySeq₀ F.hB_le F.outputMap κ hκ M fb := by
  let M : ℕ :=
    MultiIndex.natBound ((F.R - MultiIndex.const m 1) - κ) ⊔ MultiIndex.natBound (F.S - κ)
  have hRM : (F.R - MultiIndex.const m 1) - κ ≤ MultiIndex.const m (M : ℤ) :=
    (MultiIndex.le_const_natBound _).trans (MultiIndex.const_nat_le (le_max_left _ _))
  have hSM : F.S - κ ≤ MultiIndex.const m (M : ℤ) :=
    (MultiIndex.le_const_natBound _).trans (MultiIndex.const_nat_le (le_max_right _ _))
  obtain ⟨fb, _, hfb, _⟩ :=
    exists_quasiStaticFeedback_of_isUnit_jacobian_bound F κ hκ hκR hweight hJ M hRM hSM
  exact ⟨M, fb, hfb⟩

end ImplicitFeedbackSynthesis

/-! ### 5. Theorem 3: Necessary and Sufficient Condition for Quasi-Static Linearization -/

section Theorem3

/-- Linear independence of the differentials `dx̃, dφ_{[κ]}, dφ_{[κ + 1]}, ...` at
`(x₀, uSeq₀)`, expressed in coordinates by surjectivity of the joint Fréchet
derivative of `(x, U) ↦ (x, φ_{[κ, κ + N]}(x, U))` for every `N : ℕ`. -/
def HasLinearlyIndependentOutputDiffs {n m : ℕ} (sys : GeneralizedDynamics n m)
    (x₀ : Fin n → ℝ) (uSeq₀ : ℕ → Fin m → ℝ)
    {l₀ : ℕ} (hl₀ : sys.B ≤ MultiIndex.const m (l₀ : ℤ))
    (φ : (Fin n → ℝ) → JetSpace 0 (MultiIndex.const m (l₀ : ℤ)) → (Fin m → ℝ))
    (κ : MultiIndex m) (hκ : 0 ≤ κ) : Prop :=
  ∀ N : ℕ,
    let K := κ + MultiIndex.const m (N : ℤ)
    let L := l₀ + MultiIndex.natBound K
    Function.Surjective (fderiv ℝ
      (fun p : (Fin n → ℝ) × JetSpace 0 (MultiIndex.const m (L : ℤ)) ↦
        (p.1, jetRestrict hκ le_rfl (sysOutputJet sys hl₀ φ K
          (fun j ↦ by have h := le_const_natBound_self K j; omega)
          (Nat.le_add_right l₀ _) p.1 p.2)))
      (x₀, jetOfSeq 0 (MultiIndex.const m (L : ℤ)) uSeq₀))

/-- **Theorem 3, Necessity**: if an `m`-tuple `y_{[κ]} = φ_{[κ]}(x̃, u, ...)`
can be introduced as a new input `w` by a smooth quasi-static feedback law `u = α(x̃, w, ...)`,
then the differentials `dx̃, dφ_{[κ]}, dφ_{[κ + 1]}, ...` are linearly independent. -/
theorem thm_3_necessity {n m : ℕ} {sys : GeneralizedDynamics n m}
    (F : GeneralizedFlatOutput sys) (κ : MultiIndex m) (hκ : 0 ≤ κ)
    (hfb : ∃ (M : ℕ) (fb : QuasiStaticFeedback n m M),
      IsLinearizingFeedback sys F.x₀ F.uSeq₀ F.ySeq₀ F.hB_le F.outputMap κ hκ M fb) :
    HasLinearlyIndependentOutputDiffs sys F.x₀ F.uSeq₀ F.hB_le F.outputMap κ hκ := by
  classical
  obtain ⟨M, fb, ⟨hsmooth, _⟩, hbase, hlin_io⟩ := hfb
  intro N K L
  let W₀ := jetOfSeq 0 (MultiIndex.const m ((M + L : ℕ) : ℤ)) (shiftedSeq κ F.ySeq₀)
  let U₀ := jetOfSeq 0 (MultiIndex.const m (L : ℤ)) F.uSeq₀
  let Φ_K : (Fin n → ℝ) × JetSpace 0 (MultiIndex.const m (L : ℤ)) →
      (Fin n → ℝ) × JetSpace κ K :=
    fun p ↦ (p.1, jetRestrict hκ le_rfl (sysOutputJet sys F.hB_le F.outputMap K
      (fun j ↦ by have h := le_const_natBound_self K j; omega)
      (Nat.le_add_right F.l₀ _) p.1 p.2))
  let Ψ_L : (Fin n → ℝ) × JetSpace 0 (MultiIndex.const m ((M + L : ℕ) : ℤ)) →
      (Fin n → ℝ) × JetSpace 0 (MultiIndex.const m (L : ℤ)) :=
    fun p ↦ (p.1, fb.prolong L p.1 p.2)
  have hΨ₀ : Ψ_L (F.x₀, W₀) = (F.x₀, U₀) := by dsimp only [Ψ_L, W₀, U₀]; rw [hbase L]
  have hΦ_diff : DifferentiableAt ℝ Φ_K (F.x₀, U₀) := by
    have hout := contDiffAt_sysOutputJet sys F.hB_le K
      (fun j ↦ by
        have h := le_const_natBound_self K j; simp only [Nat.add_sub_cancel_left]; exact h)
      (Nat.le_add_right F.l₀ _)
      (by rw [jetRestrict_jetOfSeq]; exact F.mem_domain₀)
      (by rw [jetRestrict_jetOfSeq]; exact F.smooth_outputMap)
    exact differentiableAt_fst.prodMk
      ((jetRestrictCLM hκ le_rfl).differentiableAt.comp _ (hout.differentiableAt (by decide)))
  let proj : ((Fin n → ℝ) × JetSpace 0 (MultiIndex.const m ((M + L : ℕ) : ℤ))) →L[ℝ]
      ((Fin n → ℝ) × JetSpace κ K) :=
    { toFun := fun p ↦ (p.1, fun idx ↦
        p.2 ⟨idx.1, ⟨idx.2.1 - (κ idx.1).toNat, Nat.cast_nonneg _, by
          have h0 : (0 : ℤ) ≤ κ idx.1 := hκ idx.1; have hKj := idx.2.2.2
          have hN_le : (N : ℤ) ≤ (K.natBound : ℤ) :=
            (by simp only [K, Pi.add_apply, MultiIndex.const_apply]; omega :
              (N : ℤ) ≤ K idx.1).trans (MultiIndex.le_const_natBound K idx.1)
          simp only [K, Pi.add_apply, MultiIndex.const_apply] at hKj
          simp only [MultiIndex.const_apply]; omega⟩⟩)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hproj_surj : Function.Surjective proj := by
    intro ⟨vx, vw⟩
    refine ⟨(vx, fun ⟨j, ⟨γ, _⟩⟩ ↦
      if hγ : κ j ≤ ((γ + (κ j).toNat : ℕ) : ℤ) ∧ ((γ + (κ j).toNat : ℕ) : ℤ) ≤ K j then
        vw ⟨j, ⟨γ + (κ j).toNat, hγ.1, hγ.2⟩⟩
      else 0), ?_⟩
    ext
    · rfl
    · rename_i idx; obtain ⟨j, ⟨α, hκj, hKj⟩⟩ := idx
      have h0 : (0 : ℤ) ≤ κ j := hκ j; have hsub : α - (κ j).toNat + (κ j).toNat = α := by omega
      simp [proj, hsub, hκj, hKj]
  have hev : Φ_K ∘ Ψ_L =ᶠ[𝓝 (F.x₀, W₀)] proj := by
    filter_upwards [hlin_io N] with p hp
    ext
    · rfl
    · rename_i idx; obtain ⟨j, ⟨α, hκj, hKj⟩⟩ := idx; exact hp j α hκj hKj
  have hΨ_diff : DifferentiableAt ℝ Ψ_L (F.x₀, W₀) :=
    differentiableAt_fst.prodMk ((hsmooth L).differentiableAt (by decide))
  have hchain := fderiv_comp (F.x₀, W₀) (by rw [hΨ₀]; exact hΦ_diff) hΨ_diff
  rw [hev.fderiv_eq, proj.fderiv, hΨ₀] at hchain
  intro y; obtain ⟨v, hv⟩ := hproj_surj y
  refine ⟨fderiv ℝ Ψ_L (F.x₀, W₀) v, ?_⟩
  simpa [ContinuousLinearMap.comp_apply, hv] using (DFunLike.congr_fun hchain v).symm

/-- Regularity of the `n × n` flat Jacobian matrix `flatJacobianMatrix F hκ hweight` from
linear independence of `dx̃, dφ_{[κ]}, dφ_{[κ + 1]}, ...`. -/
theorem isUnit_flatJacobianMatrix_of_linearlyIndependentOutputDiffs {n m : ℕ}
    {sys : GeneralizedDynamics n m} (F : GeneralizedFlatOutput sys)
    (κ : MultiIndex m) (hκ : 0 ≤ κ) (hκR : κ ≤ F.R)
    (hweight : MultiIndex.weight κ = (n : ℤ))
    (hind : HasLinearlyIndependentOutputDiffs sys F.x₀ F.uSeq₀ F.hB_le F.outputMap κ hκ) :
    IsUnit (flatJacobianMatrix F hκ hweight) := by
  classical
  let N : ℕ := MultiIndex.natBound F.R
  let K := κ + MultiIndex.const m (N : ℤ)
  let L := F.l₀ + MultiIndex.natBound K
  have hRK : F.R - MultiIndex.const m 1 ≤ K := by
    intro j; have hκj := hκ j; have hN := MultiIndex.le_const_natBound F.R j
    simp only [Pi.zero_apply, MultiIndex.const_apply] at hκj hN
    dsimp only [K, N]; simp only [Pi.sub_apply, Pi.add_apply, MultiIndex.const_apply]; omega
  have hκK : κ - MultiIndex.const m 1 ≤ K := by
    intro j; have h1 := hκR j; have h2 := hRK j
    simp only [Pi.sub_apply, MultiIndex.const_apply] at h1 h2 ⊢; omega
  let U₀ := jetOfSeq 0 (MultiIndex.const m (L : ℤ)) F.uSeq₀
  let outK : (Fin n → ℝ) → JetSpace 0 (MultiIndex.const m (L : ℤ)) → JetSpace 0 K :=
    sysOutputJet sys F.hB_le F.outputMap K
      (fun j ↦ by have h := le_const_natBound_self K j; omega)
      (Nat.le_add_right F.l₀ _)
  have hout_diff : DifferentiableAt ℝ (Function.uncurry outK) (F.x₀, U₀) :=
    (contDiffAt_sysOutputJet sys F.hB_le K
      (fun j ↦ by
        have h := le_const_natBound_self K j; simp only [Nat.add_sub_cancel_left]; exact h)
      (Nat.le_add_right F.l₀ _)
      (by dsimp only [U₀]; rw [jetRestrict_jetOfSeq]; exact F.mem_domain₀)
      (by dsimp only [U₀]; rw [jetRestrict_jetOfSeq]; exact F.smooth_outputMap)).differentiableAt
      (by decide)
  let Z₀ := jetOfSeq 0 (κ - MultiIndex.const m 1) F.ySeq₀
  let W_R₀ := jetOfSeq 0 ((F.R - MultiIndex.const m 1) - κ) (shiftedSeq κ F.ySeq₀)
  have hZ₀_out : jetRestrict le_rfl hκK (outK F.x₀ U₀) = Z₀ := by
    funext ⟨j, ⟨α, hα0, hακ⟩⟩
    change sysOutputJet sys F.hB_le F.outputMap K
      (fun r ↦ by
        have h := le_const_natBound_self K r; simp only [Nat.add_sub_cancel_left]; exact h)
      (Nat.le_add_right F.l₀ _) F.x₀ U₀
      ⟨j, ⟨α, (le_rfl : (0 : MultiIndex m) ≤ 0) j |>.trans hα0, hακ.trans (hκK j)⟩⟩ = F.ySeq₀ α j
    rw [sysOutputJet_def]; dsimp only [U₀]; rw [jetRestrict_jetOfSeq, F.outputMap_base α]
  have hWR₀_out : jetRestrict hκ hRK (outK F.x₀ U₀) =
      fun idx : JetIdx κ (F.R - MultiIndex.const m 1) ↦
        W_R₀ (jetShiftEquiv hκ (F.R - MultiIndex.const m 1) idx) := by
    funext ⟨j, ⟨α, hκj, hαR⟩⟩
    have h0 : (0 : ℤ) ≤ κ j := hκ j; have hsub : α - (κ j).toNat + (κ j).toNat = α := by omega
    change sysOutputJet sys F.hB_le F.outputMap K
        (fun r ↦ by
          have h := le_const_natBound_self K r; simp only [Nat.add_sub_cancel_left]; exact h)
        (Nat.le_add_right F.l₀ _) F.x₀ U₀
        ⟨j, ⟨α, (hκ j).trans hκj, hαR.trans (hRK j)⟩⟩ = F.ySeq₀ (α - (κ j).toNat + (κ j).toNat) j
    rw [sysOutputJet_def]; dsimp only [U₀]
    rw [jetRestrict_jetOfSeq, F.outputMap_base α, hsub]
  have hsurj_slice : Function.Surjective
      (AdjointSensitivity.coordJacobian (flatParamStateSlice F hκ) Z₀).mulVec := by
    intro vx
    obtain ⟨⟨dx, dU⟩, hv⟩ := hind N (vx, 0)
    let Φ_K : (Fin n → ℝ) × JetSpace 0 (MultiIndex.const m (L : ℤ)) →
        (Fin n → ℝ) × JetSpace κ K := fun p ↦ (p.1, jetRestrict hκ le_rfl (outK p.1 p.2))
    have hΦ_diff : DifferentiableAt ℝ Φ_K (F.x₀, U₀) := differentiableAt_fst.prodMk
      (((contDiff_jetRestrict hκ le_rfl).differentiable (by decide)).differentiableAt.comp _
        hout_diff)
    have hdx : dx = vx := by
      have hfst : fderiv ℝ (Prod.fst ∘ Φ_K) (F.x₀, U₀) (dx, dU) = vx := by
        rw [fderiv_comp (F.x₀, U₀) differentiableAt_fst hΦ_diff, ContinuousLinearMap.comp_apply,
          hasFDerivAt_fst.fderiv]
        exact congr_arg Prod.fst hv
      rw [show Prod.fst ∘ Φ_K = Prod.fst from rfl, hasFDerivAt_fst.fderiv] at hfst; exact hfst
    have hsnd0 :
        fderiv ℝ (fun x ↦ jetRestrict hκ le_rfl (Function.uncurry outK x)) (F.x₀, U₀) (dx, dU) =
          0 := by
      have hsnd : fderiv ℝ (Prod.snd ∘ Φ_K) (F.x₀, U₀) (dx, dU) = 0 := by
        rw [fderiv_comp (F.x₀, U₀) differentiableAt_snd hΦ_diff, ContinuousLinearMap.comp_apply,
          hasFDerivAt_snd.fderiv]
        exact congr_arg Prod.snd hv
      exact hsnd
    have hr_high_diff := (contDiff_jetRestrict hκ hRK).differentiable (by decide)
    have hr_low_diff :=
      (contDiff_jetRestrict (le_rfl : (0 : MultiIndex m) ≤ 0) hκK).differentiable (by decide)
    have hhigh0 :
        fderiv ℝ (jetRestrict hκ hRK ∘ Function.uncurry outK) (F.x₀, U₀) (dx, dU) = 0 := by
      have h1 := DFunLike.congr_fun (fderiv_comp (F.x₀, U₀)
        ((contDiff_jetRestrict (le_rfl : κ ≤ κ) hRK).differentiable (by decide)).differentiableAt
        (((contDiff_jetRestrict hκ (le_rfl : K ≤ K)).differentiable
          (by decide)).differentiableAt.comp _ hout_diff)) (dx, dU)
      dsimp only [Function.comp_def] at h1 ⊢; simp_rw [jetRestrict_comp] at h1
      rw [h1, ContinuousLinearMap.comp_apply, hsnd0, map_zero]
    let dZ := fderiv ℝ (jetRestrict le_rfl hκK ∘ Function.uncurry outK) (F.x₀, U₀) (dx, dU)
    refine ⟨dZ, ?_⟩
    have hps_diff : DifferentiableAt ℝ F.paramState
        (jetSplice hκ (F.R - MultiIndex.const m 1) Z₀ W_R₀) := by
      rw [jetSplice_jetOfSeq_shifted]; exact F.smooth_paramState.differentiableAt (by decide)
    have hslice_diff : DifferentiableAt ℝ (flatParamStateSlice F hκ) Z₀ :=
      DifferentiableAt.comp (g := F.paramState) Z₀ hps_diff
        (((contDiff_jetSplice hκ (F.R - MultiIndex.const m 1)).comp
          (contDiff_id.prodMk (contDiff_const (c := W_R₀)))).differentiable
          (by decide)).differentiableAt
    rw [AdjointSensitivity.coordJacobian_mulVec hslice_diff]
    let K_R := MultiIndex.natBound (F.R - MultiIndex.const m 1)
    have hKR_le : K_R ≤ K.natBound := Finset.sum_le_sum fun j _ ↦ by
      have h1 := hRK j; have h2 := MultiIndex.le_const_natBound K j
      dsimp only [K] at h1 h2 ⊢; simp only [MultiIndex.const_apply] at h2; omega
    let trunc_R : (Fin n → ℝ) × JetSpace 0 (MultiIndex.const m (L : ℤ)) →
        (Fin n → ℝ) × JetSpace 0 (MultiIndex.const m ((F.l₀ + K_R : ℕ) : ℤ)) :=
      fun p ↦
        (p.1, jetRestrict le_rfl (MultiIndex.const_nat_le (Nat.add_le_add_left hKR_le F.l₀)) p.2)
    let pull_W : JetSpace κ (F.R - MultiIndex.const m 1) →
        JetSpace 0 ((F.R - MultiIndex.const m 1) - κ) :=
      fun Y idx ↦ Y ((jetShiftEquiv hκ (F.R - MultiIndex.const m 1)).symm idx)
    have hpull_diff : Differentiable ℝ pull_W :=
      differentiable_pi.mpr fun _ ↦ differentiable_apply _
    let L_sp : JetSpace 0 (κ - MultiIndex.const m 1) ×
        JetSpace 0 ((F.R - MultiIndex.const m 1) - κ) → JetSpace 0 (F.R - MultiIndex.const m 1) :=
      fun q ↦ jetSplice hκ (F.R - MultiIndex.const m 1) q.1 q.2
    let g_pair : (Fin n → ℝ) × JetSpace 0 (MultiIndex.const m (L : ℤ)) →
        JetSpace 0 (κ - MultiIndex.const m 1) × JetSpace 0 ((F.R - MultiIndex.const m 1) - κ) :=
      fun p ↦ (jetRestrict le_rfl hκK (outK p.1 p.2), pull_W (jetRestrict hκ hRK (outK p.1 p.2)))
    have hg0 : g_pair (F.x₀, U₀) = (Z₀, W_R₀) := by
      ext idx
      · exact congr_fun hZ₀_out idx
      · dsimp only [g_pair, pull_W]
        rw [congr_fun hWR₀_out ((jetShiftEquiv hκ (F.R - MultiIndex.const m 1)).symm idx),
          Equiv.apply_symm_apply]
    have hleft_ev : ((F.paramState ∘ L_sp) ∘ g_pair) =ᶠ[𝓝 (F.x₀, U₀)] Prod.fst := by
      have htr_at₀ : trunc_R (F.x₀, U₀) =
          (F.x₀, jetOfSeq 0 (MultiIndex.const m ((F.l₀ + K_R : ℕ) : ℤ)) F.uSeq₀) := by
        dsimp only [trunc_R, U₀]; rw [jetRestrict_jetOfSeq]
      have htr_cont : ContinuousAt trunc_R (F.x₀, U₀) :=
        continuousAt_fst.prodMk
          ((contDiff_jetRestrict (le_rfl : (0 : MultiIndex m) ≤ 0)
            (MultiIndex.const_nat_le
              (Nat.add_le_add_left hKR_le F.l₀))).continuous.continuousAt.comp continuousAt_snd)
      filter_upwards [htr_cont.eventually (by rw [htr_at₀]; exact F.left_inv_state)] with p hp
      refine (congr_arg F.paramState ?_).trans hp
      funext ⟨j, ⟨α, hα0, hαR⟩⟩
      have hcongr_out : ∀ {β : ℕ} (hβα : β = α)
          (h0β : (0 : MultiIndex m) j ≤ (β : ℤ)) (hKβ : (β : ℤ) ≤ K j)
          (h0α : (0 : MultiIndex m) j ≤ (α : ℤ)) (hRα : (α : ℤ) ≤ (F.R - MultiIndex.const m 1) j),
          outK p.1 p.2 ⟨j, ⟨β, h0β, hKβ⟩⟩ =
          sysOutputJet sys F.hB_le F.outputMap (F.R - MultiIndex.const m 1)
            (fun j ↦ by have h := le_const_natBound_self (F.R - MultiIndex.const m 1) j; omega)
            (Nat.le_add_right F.l₀ K_R)
            (trunc_R p).1 (trunc_R p).2 ⟨j, ⟨α, h0α, hRα⟩⟩ := by
        rintro β rfl _ _ _ _
        simp only [outK, trunc_R, sysOutputJet_def, jetRestrict_comp]
      dsimp only [Function.comp_def, L_sp, g_pair, pull_W]
      rw [jetSplice_def]; dsimp only
      split_ifs with hlt
      · rw [jetRestrict_apply (hαA := hα0)
          (hαB := by simp only [Pi.sub_apply, MultiIndex.const_apply] at hlt ⊢; omega)]
        exact hcongr_out rfl hα0 (hαR.trans (hRK j)) hα0 hαR
      · have hκj : 0 ≤ κ j := hκ j; have hsub : α - (κ j).toNat + (κ j).toNat = α := by omega
        have h_lo : κ j ≤ ((α - (κ j).toNat + (κ j).toNat : ℕ) : ℤ) := by rw [hsub]; omega
        have h_hi : ((α - (κ j).toNat + (κ j).toNat : ℕ) : ℤ) ≤ (F.R - MultiIndex.const m 1) j := by
          rw [hsub]; exact hαR
        change jetRestrict hκ hRK (outK p.1 p.2)
          ⟨j, ⟨α - (κ j).toNat + (κ j).toNat, h_lo, h_hi⟩⟩ = _
        rw [jetRestrict_apply (hαA := h_lo) (hαB := h_hi)]
        exact hcongr_out hsub ((hκ j).trans h_lo) (h_hi.trans (hRK j)) hα0 hαR
    have hg_diff : DifferentiableAt ℝ g_pair (F.x₀, U₀) :=
      (hr_low_diff.differentiableAt.comp _ hout_diff).prodMk
        (hpull_diff.differentiableAt.comp _ (hr_high_diff.differentiableAt.comp _ hout_diff))
    have hps_Lsp_diff : DifferentiableAt ℝ (F.paramState ∘ L_sp) (Z₀, W_R₀) :=
      DifferentiableAt.comp (g := F.paramState) (Z₀, W_R₀) hps_diff
        (((contDiff_jetSplice hκ (F.R - MultiIndex.const m 1)).differentiable
          (by decide)).differentiableAt (x := (Z₀, W_R₀)))
    have hchain := fderiv_comp (F.x₀, U₀) (by rw [hg0]; exact hps_Lsp_diff) hg_diff
    rw [hleft_ev.fderiv_eq, hg0] at hchain
    have hg_v : fderiv ℝ g_pair (F.x₀, U₀) (dx, dU) = (dZ, 0) := by
      have h1 : fderiv ℝ (Prod.fst ∘ g_pair) (F.x₀, U₀) (dx, dU) = dZ := rfl
      have h2 : fderiv ℝ (Prod.snd ∘ g_pair) (F.x₀, U₀) (dx, dU) = 0 := by
        have h1' := DFunLike.congr_fun (fderiv_comp (F.x₀, U₀) hpull_diff.differentiableAt
          (hr_high_diff.differentiableAt.comp _ hout_diff)) (dx, dU)
        rw [ContinuousLinearMap.comp_apply, hhigh0, map_zero] at h1'; exact h1'
      rw [← h1, ← h2,
        fderiv_comp _ differentiableAt_fst hg_diff, fderiv_comp _ differentiableAt_snd hg_diff]
      simp only [ContinuousLinearMap.comp_apply, hasFDerivAt_fst.fderiv, hasFDerivAt_snd.fderiv]
      rfl
    have hsp_v : fderiv ℝ (F.paramState ∘ L_sp) (Z₀, W_R₀) (dZ, 0) =
        fderiv ℝ (flatParamStateSlice F hκ) Z₀ dZ := by
      have hpair : HasFDerivAt (fun Z : JetSpace 0 (κ - MultiIndex.const m 1) ↦ (Z, W_R₀))
          ((ContinuousLinearMap.id ℝ _).prod (0 : _ →L[ℝ] _)) Z₀ :=
        (hasFDerivAt_id (𝕜 := ℝ) Z₀).prodMk (hasFDerivAt_const (𝕜 := ℝ) W_R₀ Z₀)
      rw [show flatParamStateSlice F hκ = (F.paramState ∘ L_sp) ∘ fun Z ↦ (Z, W_R₀) from rfl,
        fderiv_comp Z₀ hps_Lsp_diff hpair.differentiableAt,
        ContinuousLinearMap.comp_apply, hpair.fderiv]; rfl
    have hchain_v := DFunLike.congr_fun hchain (dx, dU)
    rw [ContinuousLinearMap.comp_apply, hg_v, hsp_v, hasFDerivAt_fst.fderiv] at hchain_v
    exact hchain_v.symm.trans hdx
  let eIdx := Fintype.equivFinOfCardEq ((card_jetIdx_zero_sub_one_eq_iff hκ).mpr hweight)
  have hsurj_sq : Function.Surjective (flatJacobianMatrix F hκ hweight).mulVec := by
    intro vx; obtain ⟨dZ, hdZ⟩ := hsurj_slice vx
    refine ⟨fun k ↦ dZ (eIdx.symm k), ?_⟩
    rw [← hdZ]; ext i
    simp only [Matrix.mulVec, dotProduct, flatJacobianMatrix_def, Matrix.submatrix_apply, id_eq]
    exact (eIdx.sum_comp fun k ↦
      AdjointSensitivity.coordJacobian (flatParamStateSlice F hκ) Z₀ i (eIdx.symm k) *
        dZ (eIdx.symm k)).symm.trans (Finset.sum_congr rfl fun idx _ ↦ by simp)
  rw [Matrix.isUnit_iff_isUnit_det]
  exact Matrix.isUnit_det_of_right_inverse (B := Matrix.of fun k j ↦
    Function.surjInv hsurj_sq (Pi.single j 1) k) (by
    ext i j
    have h1 := congr_fun (Function.surjInv_eq hsurj_sq (Pi.single j (1 : ℝ))) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
      eq_comm] using h1)

/-- **Theorem 3, Sufficiency**: if `κ ≤ R`, `#κ = n`, and the differentials
`dx̃, dφ_{[κ]}, dφ_{[κ + 1]}, ...` are linearly independent, then there exists a smooth
quasi-static feedback law `u = α(x̃, w, ...)` realizing `y_{[κ]} = w`. -/
theorem thm_3_sufficiency {n m : ℕ} {sys : GeneralizedDynamics n m}
    (F : GeneralizedFlatOutput sys) (κ : MultiIndex m) (hκ : 0 ≤ κ) (hκR : κ ≤ F.R)
    (hweight : MultiIndex.weight κ = (n : ℤ))
    (hind : HasLinearlyIndependentOutputDiffs sys F.x₀ F.uSeq₀ F.hB_le F.outputMap κ hκ) :
    ∃ (M : ℕ) (fb : QuasiStaticFeedback n m M),
      IsLinearizingFeedback sys F.x₀ F.uSeq₀ F.ySeq₀ F.hB_le F.outputMap κ hκ M fb :=
  exists_quasiStaticFeedback_of_isUnit_jacobian F κ hκ hκR hweight
    (isUnit_flatJacobianMatrix_of_linearlyIndependentOutputDiffs F κ hκ hκR hweight hind)

/-- **Theorem 3, Full Equivalence**: an `m`-tuple of time derivatives
`y_{[κ]} = φ_{[κ]}(x̃, u, ...)` with `κ ≤ R` and `#κ = n` can be introduced as a new input `w`
by a smooth quasi-static feedback law `u = α(x̃, w, ...)` if and only if the differentials
`dx̃, dφ_{[κ]}, dφ_{[κ + 1]}, ...` are linearly independent. -/
theorem thm_3_iff {n m : ℕ} {sys : GeneralizedDynamics n m}
    (F : GeneralizedFlatOutput sys) (κ : MultiIndex m) (hκ : 0 ≤ κ) (hκR : κ ≤ F.R)
    (hweight : MultiIndex.weight κ = (n : ℤ)) :
    (∃ (M : ℕ) (fb : QuasiStaticFeedback n m M),
      IsLinearizingFeedback sys F.x₀ F.uSeq₀ F.ySeq₀ F.hB_le F.outputMap κ hκ M fb) ↔
    HasLinearlyIndependentOutputDiffs sys F.x₀ F.uSeq₀ F.hB_le F.outputMap κ hκ :=
  ⟨thm_3_necessity F κ hκ, thm_3_sufficiency F κ hκ hκR hweight⟩

end Theorem3

end Papers.arxiv_2402_05023
