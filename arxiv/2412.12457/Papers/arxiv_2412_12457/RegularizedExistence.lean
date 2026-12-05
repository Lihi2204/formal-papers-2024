module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sultan Aitzhan, David M. Ambrose, "Local
   well-posedness of the Benjamin-Ono equation with spatially quasiperiodic data",
   arXiv:2412.12457, https://arxiv.org/abs/2412.12457. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.ODE.ExistUnique
public import Papers.arxiv_2412_12457.Equations

/-!
# Banach-Space Picard Theorem and Regularized Local Existence

This module formalizes Section 3.2 of Aitzhan–Ambrose (`arXiv:2412.12457v1`): the Banach-space
Picard local existence and uniqueness theorem, local existence and
uniqueness of solutions to the frequency-truncated regularized Benjamin–Ono equation, and the
infinite-mode Remark on $\chi_n$.

## Source correspondence

Formalizes Section 3.2 (Theorem `\label{PicardTheorem}`, Theorem `\label{LocalExistenceBad}`,
and the infinite-mode Remark, lines 676–703) of `arXiv:2412.12457v1` (2024-12-16).

## Formalization Notes

None.
-/

public section

open Filter Metric Set
open scoped NNReal Topology

noncomputable section

namespace Papers.arxiv_2412_12457

/-! ### Banach-Space Picard Theorem -/

section PicardTheorem

private lemma isClosed_eq_of_continuousOn_aux {B : Type*} [TopologicalSpace B] [T2Space B]
    {S : Set ℝ} {X Y : ℝ → B} (hS : IsClosed S) (hX : ContinuousOn X S)
    (hY : ContinuousOn Y S) :
    IsClosed {t ∈ S | X t = Y t} := by
  have hsub : {t ∈ S | X t = Y t} =
      Subtype.val '' {t : S | X t.1 = Y t.1} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_image, Subtype.exists, exists_and_right,
      exists_eq_right]
    tauto
  rw [hsub]
  refine hS.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp ?_
  exact isClosed_eq hX.domRestrict hY.domRestrict

/-- Right-sided uniqueness for an autonomous ODE `X' = F(X)` on `[t₀, T]` when `F` is locally
Lipschitz on an open set `O` containing both trajectories. -/
theorem eqOn_of_locally_lipschitz_ode_right {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {O : Set B} {F : B → B}
    (hF : ∀ x ∈ O, ∃ (lam : ℝ) (U : Set B), 0 < lam ∧ IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧
      ∀ y ∈ U, ∀ z ∈ U, ‖F y - F z‖ ≤ lam * ‖y - z‖)
    {t₀ T : ℝ} (_ht₀T : t₀ ≤ T) {X Y : ℝ → B}
    (hXO : ∀ t ∈ Icc t₀ T, X t ∈ O) (_hYO : ∀ t ∈ Icc t₀ T, Y t ∈ O)
    (hX : ∀ t ∈ Icc t₀ T, HasDerivWithinAt X (F (X t)) (Icc t₀ T) t)
    (hY : ∀ t ∈ Icc t₀ T, HasDerivWithinAt Y (F (Y t)) (Icc t₀ T) t)
    (hinit : X t₀ = Y t₀) :
    EqOn X Y (Icc t₀ T) := by
  let S : Set ℝ := {t ∈ Icc t₀ T | X t ≠ Y t}
  by_contra hne
  have hS_ne : S.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    apply hne
    intro t ht
    by_contra hneq
    have : t ∈ S := ⟨ht, hneq⟩
    rw [h_empty] at this
    exact this
  let tstar : ℝ := sInf S
  have hS_bdd : BddBelow S := ⟨t₀, fun _ ht ↦ ht.1.1⟩
  have htstar_ge : t₀ ≤ tstar := le_csInf hS_ne fun _ ht ↦ ht.1.1
  have htstar_le : tstar ≤ T := (csInf_le hS_bdd hS_ne.some_mem).trans hS_ne.some_mem.1.2
  have htstar_mem : tstar ∈ Icc t₀ T := ⟨htstar_ge, htstar_le⟩
  have hcontX : ContinuousOn X (Icc t₀ T) := fun t ht ↦ (hX t ht).continuousWithinAt
  have hcontY : ContinuousOn Y (Icc t₀ T) := fun t ht ↦ (hY t ht).continuousWithinAt
  have heq_lt : ∀ t ∈ Ico t₀ tstar, X t = Y t := by
    intro t ht
    by_contra hneq
    have ht_S : t ∈ S := ⟨⟨ht.1, ht.2.le.trans htstar_le⟩, hneq⟩
    exact (not_le_of_gt ht.2) (csInf_le hS_bdd ht_S)
  have heq_tstar : X tstar = Y tstar := by
    rcases eq_or_lt_of_le htstar_ge with h0 | hlt
    · rw [← h0]; exact hinit
    · have hmem : tstar ∈ closure (Ico t₀ tstar) := by
        rw [closure_Ico hlt.ne]; exact right_mem_Icc.mpr hlt.le
      have hsub : Ico t₀ tstar ⊆ Icc t₀ T := fun _ hz ↦ ⟨hz.1, hz.2.le.trans htstar_le⟩
      have hcl : IsClosed {t ∈ Icc t₀ T | X t = Y t} :=
        isClosed_eq_of_continuousOn_aux isClosed_Icc hcontX hcontY
      have ht_cl : tstar ∈ {t ∈ Icc t₀ T | X t = Y t} := by
        rw [← hcl.closure_eq]
        exact closure_mono (fun t ht ↦ Set.mem_ofPred_eq.mpr ⟨hsub ht, heq_lt t ht⟩) hmem
      exact ht_cl.2
  have hlt_T : tstar < T := by
    refine lt_of_le_of_ne htstar_le fun hT_eq ↦ ?_
    obtain ⟨t, htS⟩ := hS_ne
    have ht_ge : tstar ≤ t := csInf_le hS_bdd htS
    have ht_eq : t = tstar := le_antisymm (htS.1.2.trans_eq hT_eq.symm) ht_ge
    exact htS.2 (ht_eq ▸ heq_tstar)
  obtain ⟨lam, U, hlam, hU_open, hp_U, _, hLipU⟩ := hF (X tstar) (hXO tstar htstar_mem)
  obtain ⟨r, hr, hball_U⟩ := Metric.isOpen_iff.mp hU_open (X tstar) hp_U
  have hX_cont : ContinuousWithinAt X (Icc t₀ T) tstar := hcontX tstar htstar_mem
  have hY_cont : ContinuousWithinAt Y (Icc t₀ T) tstar := hcontY tstar htstar_mem
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ :=
    Metric.continuousWithinAt_iff.mp hX_cont (r / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ :=
    Metric.continuousWithinAt_iff.mp hY_cont (r / 2) (by positivity)
  let δ := min (min δ₁ δ₂) (T - tstar)
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (sub_pos.mpr hlt_T)
  have hIcc_sub : Icc tstar (tstar + δ) ⊆ Icc t₀ T := fun _ ht ↦
    ⟨htstar_ge.trans ht.1, ht.2.trans (by linarith [min_le_right (min δ₁ δ₂) (T - tstar)])⟩
  have hLipBall : LipschitzOnWith ⟨lam, hlam.le⟩ F U :=
    LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact hLipU y hy z hz
  have hmapsX : ∀ t ∈ Ico tstar (tstar + δ), X t ∈ U := by
    intro t ht
    have htI : t ∈ Icc t₀ T := hIcc_sub ⟨ht.1, ht.2.le⟩
    have hdist : dist t tstar < δ₁ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      have hlt_d : t - tstar < δ := sub_lt_iff_lt_add'.mpr ht.2
      exact hlt_d.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    exact hball_U (lt_trans (hδ₁_spec htI hdist) (half_lt_self hr))
  have hmapsY : ∀ t ∈ Ico tstar (tstar + δ), Y t ∈ U := by
    intro t ht
    have htI : t ∈ Icc t₀ T := hIcc_sub ⟨ht.1, ht.2.le⟩
    have hdist : dist t tstar < δ₂ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      have hlt_d : t - tstar < δ := sub_lt_iff_lt_add'.mpr ht.2
      exact hlt_d.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    refine hball_U ?_
    rw [heq_tstar]
    exact lt_trans (hδ₂_spec htI hdist) (half_lt_self hr)
  have hderivX : ∀ t ∈ Ico tstar (tstar + δ),
      HasDerivWithinAt X (F (X t)) (Ici t) t := fun t ht ↦ by
    have hsub : Icc t (tstar + δ) ⊆ Icc t₀ T :=
      (Icc_subset_Icc_left ht.1).trans hIcc_sub
    have hmem : Icc t (tstar + δ) ∈ 𝓝[≥] t := Icc_mem_nhdsGE ht.2
    exact ((hX t (hIcc_sub ⟨ht.1, ht.2.le⟩)).mono hsub).mono_of_mem_nhdsWithin hmem
  have hderivY : ∀ t ∈ Ico tstar (tstar + δ),
      HasDerivWithinAt Y (F (Y t)) (Ici t) t := fun t ht ↦ by
    have hsub : Icc t (tstar + δ) ⊆ Icc t₀ T :=
      (Icc_subset_Icc_left ht.1).trans hIcc_sub
    have hmem : Icc t (tstar + δ) ∈ 𝓝[≥] t := Icc_mem_nhdsGE ht.2
    exact ((hY t (hIcc_sub ⟨ht.1, ht.2.le⟩)).mono hsub).mono_of_mem_nhdsWithin hmem
  have heq_seg : EqOn X Y (Icc tstar (tstar + δ)) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ F) (s := fun _ ↦ U)
      (fun _ _ ↦ hLipBall) (hcontX.mono hIcc_sub) hderivX hmapsX
      (hcontY.mono hIcc_sub) hderivY hmapsY heq_tstar
  have hlower : tstar + δ ≤ tstar := by
    refine le_csInf hS_ne fun t ht ↦ ?_
    by_contra hlt
    push Not at hlt
    rcases lt_or_ge t tstar with h1 | h1
    · exact ht.2 (heq_lt t ⟨ht.1.1, h1⟩)
    · exact ht.2 (heq_seg ⟨h1, hlt.le⟩)
  linarith

private theorem eqOn_of_locally_lipschitz_ode_left {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] {O : Set B} {F : B → B}
    (hF : ∀ x ∈ O, ∃ (lam : ℝ) (U : Set B), 0 < lam ∧ IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧
      ∀ y ∈ U, ∀ z ∈ U, ‖F y - F z‖ ≤ lam * ‖y - z‖)
    {T : ℝ} (hT : 0 ≤ T) {X Y : ℝ → B}
    (hXO : ∀ t ∈ Icc (-T) 0, X t ∈ O) (hYO : ∀ t ∈ Icc (-T) 0, Y t ∈ O)
    (hX : ∀ t ∈ Icc (-T) 0, HasDerivWithinAt X (F (X t)) (Icc (-T) 0) t)
    (hY : ∀ t ∈ Icc (-T) 0, HasDerivWithinAt Y (F (Y t)) (Icc (-T) 0) t)
    (hinit : X 0 = Y 0) :
    EqOn X Y (Icc (-T) 0) := by
  let F' : B → B := fun x ↦ -F x
  have hF' : ∀ x ∈ O, ∃ (lam : ℝ) (U : Set B), 0 < lam ∧ IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧
      ∀ y ∈ U, ∀ z ∈ U, ‖F' y - F' z‖ ≤ lam * ‖y - z‖ := by
    intro x hx
    obtain ⟨lam, U, hlam, hU, hxU, hUO, hLip⟩ := hF x hx
    refine ⟨lam, U, hlam, hU, hxU, hUO, fun y hy z hz ↦ ?_⟩
    calc ‖F' y - F' z‖ = ‖-(F y - F z)‖ := by dsimp [F']; abel_nf
      _ = ‖F y - F z‖ := norm_neg _
      _ ≤ lam * ‖y - z‖ := hLip y hy z hz
  have hmaps : Set.MapsTo Neg.neg (Icc 0 T) (Icc (-T) 0) :=
    fun _ ht ↦ ⟨neg_le_neg ht.2, neg_nonpos.mpr ht.1⟩
  have heq_neg : EqOn (fun t ↦ X (-t)) (fun t ↦ Y (-t)) (Icc 0 T) := by
    refine eqOn_of_locally_lipschitz_ode_right hF' hT
      (fun t ht ↦ hXO (-t) (hmaps ht)) (fun t ht ↦ hYO (-t) (hmaps ht))
      (fun t ht ↦ ?_) (fun t ht ↦ ?_) (by simpa using hinit)
    · have hcomp := (hX (-t) (hmaps ht)).scomp t (hasDerivAt_neg t).hasDerivWithinAt hmaps
      simpa [Function.comp_def, F', neg_one_smul] using hcomp
    · have hcomp := (hY (-t) (hmaps ht)).scomp t (hasDerivAt_neg t).hasDerivWithinAt hmaps
      simpa [Function.comp_def, F', neg_one_smul] using hcomp
  intro t ht
  have hmem : -t ∈ Icc 0 T := ⟨neg_nonneg.mpr ht.2, neg_le.mp ht.1⟩
  simpa using heq_neg hmem

/-- **Picard Theorem**: for any Banach space `B`, open set `O ⊆ B`,
locally Lipschitz vector field `F : O → B`, and initial datum `X₀ ∈ O`, there exist `T > 0` and
a unique $C^1([-T, T]; O)$ solution `X` of `dX/dt = F(X)` with `X(0) = X₀`. -/
theorem picard_local_exists_unique {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] {O : Set B} (_hO : IsOpen O) {F : B → B}
    (hF : ∀ x ∈ O, ∃ (lam : ℝ) (U : Set B), 0 < lam ∧ IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧
      ∀ y ∈ U, ∀ z ∈ U, ‖F y - F z‖ ≤ lam * ‖y - z‖)
    {X₀ : B} (hX₀ : X₀ ∈ O) :
    ∃ T > (0 : ℝ), ∃ X : ℝ → B,
      X 0 = X₀ ∧
      (∀ t ∈ Icc (-T) T, X t ∈ O) ∧
      (∀ t ∈ Icc (-T) T, HasDerivWithinAt X (F (X t)) (Icc (-T) T) t) ∧
      ContinuousOn (fun t ↦ F (X t)) (Icc (-T) T) ∧
      (∀ Y : ℝ → B, Y 0 = X₀ → (∀ t ∈ Icc (-T) T, Y t ∈ O) →
        (∀ t ∈ Icc (-T) T, HasDerivWithinAt Y (F (Y t)) (Icc (-T) T) t) →
        EqOn Y X (Icc (-T) T)) := by
  obtain ⟨lam, U, hlam, hU_open, hX₀U, hUO, hLipU⟩ := hF X₀ hX₀
  obtain ⟨a, ha, ha_ball⟩ := Metric.isOpen_iff.mp hU_open X₀ hX₀U
  let r : ℝ := a / 2
  have hr : 0 < r := half_pos ha
  have hball_U : closedBall X₀ r ⊆ U :=
    (closedBall_subset_ball (half_lt_self ha)).trans ha_ball
  let K : ℝ≥0 := ⟨lam, hlam.le⟩
  have hLipBall : LipschitzOnWith K F (closedBall X₀ r) :=
    (LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact hLipU y hy z hz).mono hball_U
  let M : ℝ := lam * r + ‖F X₀‖ + 1
  have hM : 0 < M := by positivity [norm_nonneg (F X₀)]
  let L : ℝ≥0 := ⟨M, hM.le⟩
  have hnorm_le : ∀ x ∈ closedBall X₀ r, ‖F x‖ ≤ (L : ℝ) := fun x hx ↦ by
    have hx_norm : ‖x - X₀‖ ≤ r := by rwa [mem_closedBall, dist_eq_norm] at hx
    calc ‖F x‖ ≤ ‖F x - F X₀‖ + ‖F X₀‖ := norm_le_norm_sub_add _ _
      _ ≤ lam * ‖x - X₀‖ + ‖F X₀‖ :=
          add_le_add (hLipU x (hball_U hx) X₀ hX₀U) le_rfl
      _ ≤ lam * r + ‖F X₀‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hx_norm hlam.le) le_rfl
      _ ≤ M := le_add_of_nonneg_right zero_le_one
  let T : ℝ := r / M
  have hT : 0 < T := div_pos hr hM
  let aNN : ℝ≥0 := ⟨r, hr.le⟩
  have hmul : L * max (T - 0) (0 - (-T)) ≤ aNN - 0 := by
    change M * max (T - 0) (0 - (-T)) ≤ r - 0
    have hmax : max (T - 0) (0 - (-T)) = T := by simp [max_self]
    rw [hmax, sub_zero]
    dsimp [T]
    rw [mul_div_cancel₀ _ hM.ne']
  let t₀Icc : Icc (-T) T := ⟨0, ⟨neg_nonpos.mpr hT.le, hT.le⟩⟩
  have hPL : IsPicardLindelof (fun _ ↦ F) (tmin := -T) (tmax := T)
      t₀Icc X₀ aNN 0 L K :=
    IsPicardLindelof.of_time_independent hnorm_le hLipBall hmul
  obtain ⟨α, hα⟩ :=
    ODE.FunSpace.exists_isFixedPt_next hPL (mem_closedBall_self le_rfl)
  let X : ℝ → B := α.compProj
  have hX0 : X 0 = X₀ := by
    change α.compProj t₀Icc.1 = X₀
    rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  have hX_ball : ∀ t ∈ Icc (-T) T, X t ∈ closedBall X₀ r := fun _ _ ↦
    α.compProj_mem_closedBall hPL.mul_max_le
  have hX_O : ∀ t ∈ Icc (-T) T, X t ∈ O := fun t ht ↦ hUO (hball_U (hX_ball t ht))
  have hX_cont : ContinuousOn X (Icc (-T) T) := α.continuous_compProj.continuousOn
  have hX_deriv : ∀ t ∈ Icc (-T) T, HasDerivWithinAt X (F (X t)) (Icc (-T) T) t := by
    intro t ht
    have hpic := ODE.hasDerivWithinAt_picard_Icc t₀Icc.2
      hPL.continuousOn_uncurry hX_cont (fun τ _ ↦ α.compProj_mem_closedBall hPL.mul_max_le)
      X₀ ht
    refine hpic.congr_of_mem (fun τ hτ ↦ ?_) ht
    dsimp only [X]
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem hτ, ODE.FunSpace.next_apply]
  have hF_cont : ContinuousOn (fun t ↦ F (X t)) (Icc (-T) T) := by
    have hcont_F : ContinuousOn F (closedBall X₀ r) := hLipBall.continuousOn
    exact hcont_F.comp hX_cont hX_ball
  refine ⟨T, hT, X, hX0, hX_O, hX_deriv, hF_cont, fun Y hY0 hYO hY_deriv ↦ ?_⟩
  rw [← Icc_union_Icc_eq_Icc (neg_nonpos.mpr hT.le) hT.le]
  refine EqOn.union ?_ ?_
  · exact eqOn_of_locally_lipschitz_ode_left hF hT.le
      (fun t ht ↦ hYO t ⟨ht.1, ht.2.trans hT.le⟩)
      (fun t ht ↦ hX_O t ⟨ht.1, ht.2.trans hT.le⟩)
      (fun t ht ↦ (hY_deriv t ⟨ht.1, ht.2.trans hT.le⟩).mono
        (fun _ hτ ↦ ⟨hτ.1, hτ.2.trans hT.le⟩))
      (fun t ht ↦ (hX_deriv t ⟨ht.1, ht.2.trans hT.le⟩).mono
        (fun _ hτ ↦ ⟨hτ.1, hτ.2.trans hT.le⟩))
      (hY0.trans hX0.symm)
  · exact eqOn_of_locally_lipschitz_ode_right hF hT.le
      (fun t ht ↦ hYO t ⟨(neg_nonpos.mpr hT.le).trans ht.1, ht.2⟩)
      (fun t ht ↦ hX_O t ⟨(neg_nonpos.mpr hT.le).trans ht.1, ht.2⟩)
      (fun t ht ↦ (hY_deriv t ⟨(neg_nonpos.mpr hT.le).trans ht.1, ht.2⟩).mono
        (fun _ hτ ↦ ⟨(neg_nonpos.mpr hT.le).trans hτ.1, hτ.2⟩))
      (fun t ht ↦ (hX_deriv t ⟨(neg_nonpos.mpr hT.le).trans ht.1, ht.2⟩).mono
        (fun _ hτ ↦ ⟨(neg_nonpos.mpr hT.le).trans hτ.1, hτ.2⟩))
      (hY0.trans hX0.symm)

end PicardTheorem

/-! ### Local Existence, Uniqueness, and Infinite-Mode Property -/

section LocalExistenceRegularized

variable {N : ℕ}

private lemma regBOVectorField_locally_lipschitz {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (α : Fin N → ℝ) (n : ℝ) :
    ∀ x ∈ (Set.univ : Set (QPSobolev N s)),
      ∃ (lam : ℝ) (U : Set (QPSobolev N s)),
        0 < lam ∧ IsOpen U ∧ x ∈ U ∧ U ⊆ Set.univ ∧
        ∀ y ∈ U, ∀ z ∈ U,
          ‖regBOVectorField hs α n y - regBOVectorField hs α n z‖ ≤ lam * ‖y - z‖ := by
  intro x _
  let lam : ℝ := algebraConst N s * max n 0 * (2 * (‖x‖ + 1)) + max n 0 ^ 2 + 1
  have hlam : 0 < lam := by
    positivity [algebraConst_nonneg N s, norm_nonneg x, le_max_right n 0]
  refine ⟨lam, Metric.ball x 1, hlam, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one,
    Set.subset_univ _, fun y hy z hz ↦ ?_⟩
  have hLip := (lipschitzOnWith_regBOVectorField_closedBall hs α n x zero_le_one).dist_le_mul
    y (Metric.ball_subset_closedBall hy) z (Metric.ball_subset_closedBall hz)
  rw [dist_eq_norm, dist_eq_norm] at hLip
  refine hLip.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  change algebraConst N s * max n 0 * (2 * (‖x‖ + 1)) + max n 0 ^ 2 ≤ lam
  dsimp [lam]; linarith

/-- Global uniqueness on `[0, T]` for solutions of the regularized Benjamin–Ono equation
`\eqref{LWPeq1}` with the same initial datum (`s > N / 2`). -/
theorem isRegBOSolution_unique {s : ℝ} (hs : (N : ℝ) / 2 < s) (α : Fin N → ℝ) (n : ℝ)
    {u₀ : QPSobolev N s} {T : ℝ} {u v : ℝ → QPSobolev N s}
    (hu : IsRegBOSolution hs α n u₀ T u) (hv : IsRegBOSolution hs α n u₀ T v) :
    EqOn u v (Icc 0 T) := by
  by_cases hT : 0 ≤ T
  · exact eqOn_of_locally_lipschitz_ode_right (regBOVectorField_locally_lipschitz hs α n) hT
      (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)
      (fun t ht ↦ hu.hasDerivWithinAt ht) (fun t ht ↦ hv.hasDerivWithinAt ht)
      (hu.init.trans hv.init.symm)
  · intro t ht
    exfalso
    exact hT (ht.1.trans ht.2)

/-- Symmetric local existence and uniqueness (`\label{PicardTheorem}` + `\label{LocalExistenceBad}`)
for the regularized Benjamin–Ono equation `\eqref{LWPeq1}` on `[-Tₙ, Tₙ]`. -/
theorem exists_unique_isRegBOSolution_symm {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (α : Fin N → ℝ) (n : ℝ) (u₀ : QPSobolev N s) :
    ∃ Tₙ > (0 : ℝ), ∃ u : ℝ → QPSobolev N s,
      u 0 = u₀ ∧
      (∀ t ∈ Icc (-Tₙ) Tₙ, HasDerivWithinAt u (regBOVectorField hs α n (u t)) (Icc (-Tₙ) Tₙ) t) ∧
      (∀ v : ℝ → QPSobolev N s, v 0 = u₀ →
        (∀ t ∈ Icc (-Tₙ) Tₙ,
          HasDerivWithinAt v (regBOVectorField hs α n (v t)) (Icc (-Tₙ) Tₙ) t) →
        EqOn v u (Icc (-Tₙ) Tₙ)) := by
  obtain ⟨Tₙ, hTₙ, u, hu0, _, hu_deriv, _, huniq⟩ :=
    picard_local_exists_unique isOpen_univ (regBOVectorField_locally_lipschitz hs α n)
      (Set.mem_univ u₀)
  exact ⟨Tₙ, hTₙ, u, hu0, hu_deriv, fun v hv0 hv_deriv ↦
    huniq v hv0 (fun _ _ ↦ Set.mem_univ _) hv_deriv⟩

/-- Local existence and uniqueness of approximate solutions: for any
$s > N / 2 + 1$, parameter $n \in \mathbb{R}$, and initial datum $u_0 \in H^s_{qp}$, there exist
$T_n > 0$ and a unique solution $u_n \in C^1([0, T_n]; H^s_{qp})$ to `\eqref{LWPeq1}`. -/
theorem exists_unique_isRegBOSolution {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    (α : Fin N → ℝ) (n : ℝ) (u₀ : QPSobolev N s) :
    ∃ Tₙ > (0 : ℝ), ∃ u : ℝ → QPSobolev N s,
      IsRegBOSolution (lt_trans (lt_add_one _) hs) α n u₀ Tₙ u ∧
      (∀ v : ℝ → QPSobolev N s,
        IsRegBOSolution (lt_trans (lt_add_one _) hs) α n u₀ Tₙ v → EqOn v u (Icc 0 Tₙ)) := by
  let hs_alg : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  obtain ⟨Tₙ, hTₙ, u, hu0, hu_deriv, _⟩ := exists_unique_isRegBOSolution_symm hs_alg α n u₀
  have hu_sol : IsRegBOSolution hs_alg α n u₀ Tₙ u :=
    IsRegBOSolution.mk hu0 fun t ht ↦
      (hu_deriv t ⟨(neg_nonpos.mpr hTₙ.le).trans ht.1, ht.2⟩).mono
        (fun _ hτ ↦ ⟨(neg_nonpos.mpr hTₙ.le).trans hτ.1, hτ.2⟩)
  exact ⟨Tₙ, hTₙ, u, hu_sol, fun v hv ↦ isRegBOSolution_unique hs_alg α n hv hu_sol⟩

private lemma exists_nat_int_diff_from_lt (θ : ℝ) {ε : ℝ} (hε : 0 < ε) {K : ℕ}
    (hK : 1 / ε < (K : ℝ)) (hK_pos : 0 < K)
    {a b : ℕ} (hab : a < b)
    (heq : ⌊(K : ℝ) * Int.fract ((a : ℝ) * θ)⌋₊ = ⌊(K : ℝ) * Int.fract ((b : ℝ) * θ)⌋₊) :
    ∃ (q : ℕ) (p : ℤ), 0 < q ∧ |(q : ℝ) * θ - (p : ℝ)| < ε := by
  let q : ℕ := b - a
  have hq_pos : 0 < q := Nat.sub_pos_of_lt hab
  let p : ℤ := ⌊(b : ℝ) * θ⌋ - ⌊(a : ℝ) * θ⌋
  let m : ℕ := ⌊(K : ℝ) * Int.fract ((a : ℝ) * θ)⌋₊
  have hm_a : (m : ℝ) ≤ (K : ℝ) * Int.fract ((a : ℝ) * θ) ∧
      (K : ℝ) * Int.fract ((a : ℝ) * θ) < (m : ℝ) + 1 :=
    ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) (Int.fract_nonneg _)),
      Nat.lt_floor_add_one _⟩
  have hm_b : (m : ℝ) ≤ (K : ℝ) * Int.fract ((b : ℝ) * θ) ∧
      (K : ℝ) * Int.fract ((b : ℝ) * θ) < (m : ℝ) + 1 := by
    refine ⟨?_, ?_⟩
    · dsimp [m]; rw [heq]; exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) (Int.fract_nonneg _))
    · dsimp [m]; rw [heq]; exact Nat.lt_floor_add_one _
  have hK_diff : |(K : ℝ) * Int.fract ((b : ℝ) * θ) - (K : ℝ) * Int.fract ((a : ℝ) * θ)| < 1 :=
    abs_lt.mpr ⟨by linarith [hm_b.1, hm_a.2], by linarith [hm_b.2, hm_a.1]⟩
  have hK_real_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  have hfrac_diff : |Int.fract ((b : ℝ) * θ) - Int.fract ((a : ℝ) * θ)| < 1 / (K : ℝ) := by
    have hfac : |(K : ℝ) * Int.fract ((b : ℝ) * θ) - (K : ℝ) * Int.fract ((a : ℝ) * θ)| =
        (K : ℝ) * |Int.fract ((b : ℝ) * θ) - Int.fract ((a : ℝ) * θ)| := by
      rw [← mul_sub, abs_mul, abs_of_pos hK_real_pos]
    rw [hfac] at hK_diff
    rwa [lt_div_iff₀' hK_real_pos]
  have hlin : (q : ℝ) * θ - (p : ℝ) =
      Int.fract ((b : ℝ) * θ) - Int.fract ((a : ℝ) * θ) := by
    have hq_cast : (q : ℝ) = (b : ℝ) - (a : ℝ) := by
      simp [q, Nat.cast_sub hab.le]
    rw [hq_cast, Int.fract, Int.fract]
    push_cast [p]
    ring
  have hinv_lt : (1 : ℝ) / (K : ℝ) < ε := (one_div_lt hK_real_pos hε).mpr hK
  exact ⟨q, p, hq_pos, by rw [hlin]; exact hfrac_diff.trans hinv_lt⟩

private lemma exists_nat_int_abs_mul_sub_lt (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℕ) (p : ℤ), 0 < q ∧ |(q : ℝ) * θ - (p : ℝ)| < ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  have hK_pos : 0 < K := by
    have : (0 : ℝ) < K := (one_div_pos.mpr hε).trans hK
    exact Nat.cast_pos.mp this
  let f : Fin (K + 1) → Fin K := fun j ↦
    ⟨⌊(K : ℝ) * Int.fract ((j : ℝ) * θ)⌋₊, by
      have h0 : 0 ≤ (K : ℝ) * Int.fract ((j : ℝ) * θ) :=
        mul_nonneg (Nat.cast_nonneg K) (Int.fract_nonneg _)
      have hlt : (K : ℝ) * Int.fract ((j : ℝ) * θ) < K := by
        simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one ((j : ℝ) * θ))
          (Nat.cast_pos.mpr hK_pos)
      exact (Nat.floor_lt h0).mpr hlt⟩
  obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hij_ord : i.1 ≠ j.1 := fun h ↦ hij_ne (Fin.ext h)
  have hval : (f i).1 = (f j).1 := congrArg Fin.val hij_eq
  dsimp only [f] at hval
  rcases lt_or_gt_of_ne hij_ord with hij | hji
  · exact exists_nat_int_diff_from_lt θ hε hK hK_pos hij hval
  · exact exists_nat_int_diff_from_lt θ hε hK hK_pos hji hval.symm

private lemma abs_sub_round_le_int (x : ℝ) (p : ℤ) :
    |x - (round x : ℤ)| ≤ |x - (p : ℝ)| := by
  have hhalf := abs_sub_round x
  by_cases h : |x - (p : ℝ)| < 1 / 2
  · have hdiff : |((round x - p : ℤ) : ℝ)| < 1 := by
      have hid : ((round x - p : ℤ) : ℝ) = (x - (p : ℝ)) - (x - (round x : ℤ)) := by
        push_cast; ring
      rw [hid]
      exact (abs_sub _ _).trans_lt (by linarith)
    have hlt1 : |round x - p| < 1 := by exact_mod_cast hdiff
    rw [abs_lt] at hlt1
    have heq : round x = p := by omega
    rw [heq]
  · exact hhalf.trans (not_lt.mp h)

/-- Infinite-mode remark (Section 3.2, `L699–703`): for dimension $N \ge 2$, any frequency vector
$\alpha \in \mathbb{R}^N$, and any cutoff $n > 0$, infinitely many integer modes
$k \in \mathbb{Z}^N$ satisfy $|\alpha \cdot k| < n$, even though `chiDerivOp` and
`chiHilbertDeriv2Op` remain bounded operators on $H^s_{qp}$. -/
theorem infinite_freqDot_abs_lt {N : ℕ} (hN : 2 ≤ N) (α : Fin N → ℝ) {n : ℝ} (hn : 0 < n) :
    Set.Infinite {k : Fin N → ℤ | |freqDot α k| < n} := by
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    norm_num [i0, i1] at this
  let embed : ℤ × ℤ → (Fin N → ℤ) := fun pq i ↦
    if i = i0 then pq.1 else if i = i1 then pq.2 else 0
  have hfreq_embed (p q : ℤ) : freqDot α (embed (p, q)) = α i0 * p + α i1 * q := by
    rw [freqDot_def]
    have hsub : ∀ i ∈ (Finset.univ : Finset (Fin N)), i ∉ ({i0, i1} : Finset (Fin N)) →
        α i * (embed (p, q) i : ℝ) = 0 := by
      intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [embed, hi.1, hi.2]
    rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin N))) hsub,
      Finset.sum_insert (by simp [hi01]), Finset.sum_singleton]
    simp [embed, hi01.symm]
  by_cases hα0 : α i0 = 0
  · refine Set.infinite_of_injective_forall_mem (f := fun m : ℤ ↦ embed (m, 0)) ?_ ?_
    · intro a b hab
      have h0 := congrFun hab i0
      simpa [embed] using h0
    · intro m
      rw [Set.mem_ofPred_eq, hfreq_embed, hα0, zero_mul, zero_add, Int.cast_zero, mul_zero,
        abs_zero]
      exact hn
  · by_cases hzero : ∃ p q : ℤ, q ≠ 0 ∧ α i0 * p + α i1 * q = 0
    · obtain ⟨p, q, hq, hpq⟩ := hzero
      refine Set.infinite_of_injective_forall_mem (f := fun m : ℤ ↦ embed (m * p, m * q)) ?_ ?_
      · intro a b hab
        have h1 := congrFun hab i1
        simp only [embed, hi01.symm, ↓reduceIte] at h1
        exact mul_right_cancel₀ hq h1
      · intro m
        rw [Set.mem_ofPred_eq, hfreq_embed]
        have hlin : α i0 * ((m * p : ℤ) : ℝ) + α i1 * ((m * q : ℤ) : ℝ) =
            (m : ℝ) * (α i0 * p + α i1 * q) := by push_cast; ring
        rw [hlin, hpq, mul_zero, abs_zero]
        exact hn
    · push Not at hzero
      let θ : ℝ := -(α i1 / α i0)
      have hnz_dist : ∀ q : ℕ, 0 < q →
          0 < |(q : ℝ) * θ - (round ((q : ℝ) * θ) : ℤ)| := by
        intro q hq
        refine abs_pos.mpr fun heq ↦ ?_
        have hmul := congrArg (fun z : ℝ ↦ α i0 * z) heq
        have hcalc : α i0 * ((q : ℝ) * θ - (round ((q : ℝ) * θ) : ℤ)) =
            -(α i0 * (round ((q : ℝ) * θ) : ℤ) + α i1 * ((q : ℤ) : ℝ)) := by
          dsimp [θ]
          simp only [Int.cast_natCast]
          field_simp [hα0]
          ring
        rw [hcalc, mul_zero, neg_eq_zero] at hmul
        exact hzero (round ((q : ℝ) * θ)) (q : ℤ) (Int.ofNat_ne_zero.mpr hq.ne') hmul
      have hfind : ∀ M : ℕ, ∃ k : Fin N → ℤ, (M : ℤ) < k i1 ∧ |freqDot α k| < n := by
        intro M
        let S : Finset ℕ := Finset.Icc 1 (max M 1)
        have hS_ne : S.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_right M 1⟩⟩
        let d_min : ℝ := S.inf' hS_ne (fun q ↦ |(q : ℝ) * θ - (round ((q : ℝ) * θ) : ℤ)|)
        have hd_pos : 0 < d_min := by
          rw [Finset.lt_inf'_iff]
          intro q hq
          exact hnz_dist q (Finset.mem_Icc.mp hq).1
        let ε : ℝ := min (n / |α i0|) d_min
        have hε : 0 < ε := lt_min (div_pos hn (abs_pos.mpr hα0)) hd_pos
        obtain ⟨q, p, hq_pos, hq_lt⟩ := exists_nat_int_abs_mul_sub_lt θ hε
        have hq_gt : M < q := by
          by_contra hle
          push Not at hle
          have hmem : q ∈ S := Finset.mem_Icc.mpr ⟨hq_pos, hle.trans (le_max_left M 1)⟩
          have hd_le : d_min ≤ |(q : ℝ) * θ - (round ((q : ℝ) * θ) : ℤ)| :=
            Finset.inf'_le _ hmem
          have h1 : d_min ≤ |(q : ℝ) * θ - (p : ℝ)| := hd_le.trans (abs_sub_round_le_int _ p)
          have h2 : |(q : ℝ) * θ - (p : ℝ)| < d_min := hq_lt.trans_le (min_le_right _ _)
          linarith
        refine ⟨embed (p, (q : ℤ)), ?_, ?_⟩
        · simpa [embed, hi01.symm] using Int.ofNat_lt.mpr hq_gt
        · rw [hfreq_embed]
          have hfac : α i0 * (p : ℝ) + α i1 * (((q : ℤ) : ℝ)) =
              -α i0 * ((q : ℝ) * θ - (p : ℝ)) := by
            dsimp [θ]
            simp only [Int.cast_natCast]
            field_simp [hα0]
            ring
          rw [hfac, abs_mul, abs_neg]
          have hlt1 : |(q : ℝ) * θ - (p : ℝ)| < n / |α i0| := hq_lt.trans_le (min_le_left _ _)
          exact (mul_lt_mul_of_pos_left hlt1 (abs_pos.mpr hα0)).trans_eq
            (mul_div_cancel₀ n (abs_pos.mpr hα0).ne')
      refine Set.not_finite.mpr fun hfin ↦ ?_
      let S : Finset (Fin N → ℤ) := hfin.toFinset
      let M : ℕ := S.sup (fun k ↦ (k i1).natAbs)
      obtain ⟨k, hk_gt, hk_mem⟩ := hfind M
      have hkS : k ∈ S := hfin.mem_toFinset.mpr hk_mem
      have hle1 : (k i1).natAbs ≤ M := Finset.le_sup (f := fun k ↦ (k i1).natAbs) hkS
      have hle2 : k i1 ≤ (M : ℤ) := (Int.le_natAbs).trans (Int.ofNat_le.mpr hle1)
      linarith

end LocalExistenceRegularized

end Papers.arxiv_2412_12457

end
