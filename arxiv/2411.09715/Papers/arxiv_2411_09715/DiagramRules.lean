module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Yu, Shuqiang Zhu, "Two Colored
   Diagrams for Central Configurations of the Planar Five-vortex Problem", arXiv:2411.09715,
   https://arxiv.org/abs/2411.09715. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09715.SingularSequences

/-!
# Asymptotic Mutual-Distance Estimates and Two-Colored Diagram Rules

This module formalizes the second half of Section 3.3 (`\label{sec:rule}`, lines 390–435) of
Xiang Yu and Shuqiang Zhu, *Two Colored Diagrams for Central Configurations of the Planar
Five-vortex Problem* (`arXiv:2411.09715`):

* **Proposition 3.5** (`\label{Estimate1}`, lines 390–402), Clauses 1–6: mutual-distance and
  coordinate-difference asymptotic bounds characterizing strokes, maximal strokes, $z$-edges,
  $w$-edges, and $zw$-edges.
* **Remark 3.6** (lines 404–406): equivalence of maximal strokes and maximal edges, and
  non-maximality of strokes in $zw$-edges.
* **Rules I–VI** (lines 418–435) for the $z$-diagram (and by `swapZW` duality for the $w$-diagram)
  of any singular sequence with nonzero real vorticities.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_09715

open Filter Topology
open scoped BigOperators ComplexConjugate

/-! ### Proposition 3.5 and Remark 3.6 -/

/-- Reciprocal order helper: if $u_n \cdot v_n = 1$ for all $n$, then $u \approx \epsilon^{-2}
\iff v \approx \epsilon^2$. -/
theorem SingularSequence.asympApprox_epsSq_iff_of_mul_eq_one {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) {u v : ℕ → ℂ} (huv : ∀ n, u n * v n = 1) :
    AsympApprox u S.invEpsSq ↔ AsympApprox v S.epsSq := by
  have hv : ∀ n, v n = (u n)⁻¹ := fun n ↦ eq_inv_of_mul_eq_one_right (huv n)
  have himp : ∀ {a b : ℕ → ℂ}, (∀ n, a n ≠ 0) → (∀ n, b n ≠ 0) →
      AsympPrecEq a b → AsympPrecEq (fun n ↦ (b n)⁻¹) (fun n ↦ (a n)⁻¹) := by
    rintro a b ha hb ⟨C, hC0, hC⟩
    refine ⟨C, hC0, ?_⟩
    filter_upwards [hC] with n hn
    have han : 0 < ‖a n‖ := norm_pos_iff.mpr (ha n)
    have hbn : 0 < ‖b n‖ := norm_pos_iff.mpr (hb n)
    rw [norm_inv, norm_inv]
    have hstep : ‖b n‖⁻¹ * (‖a n‖ * ‖b n‖) ≤ (C * ‖a n‖⁻¹) * (‖a n‖ * ‖b n‖) := by
      have hl : ‖b n‖⁻¹ * (‖a n‖ * ‖b n‖) = ‖a n‖ := by field_simp [hbn.ne']
      have hr : (C * ‖a n‖⁻¹) * (‖a n‖ * ‖b n‖) = C * ‖b n‖ := by field_simp [han.ne']
      rw [hl, hr]; exact hn
    exact le_of_mul_le_mul_right hstep (mul_pos han hbn)
  have h1 : ∀ {a b : ℕ → ℂ}, (∀ n, a n ≠ 0) → (∀ n, b n ≠ 0) →
      (AsympPrecEq a b ↔ AsympPrecEq (fun n ↦ (b n)⁻¹) (fun n ↦ (a n)⁻¹)) := fun {a b} ha hb ↦
    ⟨himp ha hb, fun h ↦ by
      have hrev := himp (a := fun n ↦ (b n)⁻¹) (b := fun n ↦ (a n)⁻¹)
        (fun n ↦ inv_ne_zero (hb n)) (fun n ↦ inv_ne_zero (ha n)) h
      simpa only [inv_inv] using hrev⟩
  have hu_ne : ∀ n, u n ≠ 0 := fun n ↦ left_ne_zero_of_mul_eq_one (huv n)
  have heps : (fun n ↦ (S.invEpsSq n)⁻¹) = S.epsSq := by
    ext n; simp [SingularSequence.invEpsSq_apply, SingularSequence.epsSq_apply]
  have hinv_u : (fun n ↦ (u n)⁻¹) = v := funext fun n ↦ (hv n).symm
  simp only [AsympApprox_def]
  rw [h1 hu_ne S.invEpsSq_ne_zero, h1 S.invEpsSq_ne_zero hu_ne, heps, hinv_u, and_comm]

theorem SingularSequence.asympPrec_invEpsSq_iff_epsSq_prec {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) {u v : ℕ → ℂ} (huv : ∀ n, u n * v n = 1) :
    AsympPrec u S.invEpsSq ↔ AsympPrec S.epsSq v := by
  rw [AsympPrec_def, AsympPrec_def]
  refine tendsto_congr fun n ↦ ?_
  have hu : u n = (v n)⁻¹ := eq_inv_of_mul_eq_one_left (huv n)
  simp only [hu, SingularSequence.invEpsSq_apply, SingularSequence.epsSq_apply, Complex.ofReal_inv]
  field_simp [S.invEpsSq_ne_zero n, right_ne_zero_of_mul_eq_one (huv n)]

/-- Pointwise lower bounds $\epsilon_n^2 \le \|z_{kl}^{(n)}\|$ and $\epsilon_n^2 \le
\|w_{kl}^{(n)}\|$ for $k \neq l$. -/
theorem SingularSequence.inv_normZ_le_norm_diff {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) {k l : Fin N} (hkl : k ≠ l) (n : ℕ) :
    ((S.seq n).normZ)⁻¹ ≤ ‖(S.seq n).zDiff k l‖ ∧
      ((S.seq n).normZ)⁻¹ ≤ ‖(S.seq n).wDiff k l‖ := by
  constructor
  · have hW : ‖(S.seq n).W k l‖ ≤ (S.seq n).normZ :=
      S.normZ_eq_normW n ▸ (S.sol n).norm_W_le_normW k l
    have h1 : 1 = ‖(S.seq n).W k l‖ * ‖(S.seq n).zDiff k l‖ := by
      rw [← norm_mul, (S.sol n).mul_zDiff_of_ne hkl, norm_one]
    have hstep : ((S.seq n).normZ)⁻¹ * (S.seq n).normZ ≤
        ‖(S.seq n).zDiff k l‖ * (S.seq n).normZ := by
      rw [inv_mul_cancel₀ (S.normZ_pos n).ne', h1, mul_comm ‖(S.seq n).zDiff k l‖]
      exact mul_le_mul_of_nonneg_right hW (norm_nonneg _)
    exact le_of_mul_le_mul_right hstep (S.normZ_pos n)
  · have hZ : ‖(S.seq n).Z k l‖ ≤ (S.seq n).normZ := (S.sol n).norm_Z_le_normZ k l
    have h1 : 1 = ‖(S.seq n).Z k l‖ * ‖(S.seq n).wDiff k l‖ := by
      rw [← norm_mul, (S.sol n).mul_wDiff_of_ne hkl, norm_one]
    have hstep : ((S.seq n).normZ)⁻¹ * (S.seq n).normZ ≤
        ‖(S.seq n).wDiff k l‖ * (S.seq n).normZ := by
      rw [inv_mul_cancel₀ (S.normZ_pos n).ne', h1, mul_comm ‖(S.seq n).wDiff k l‖]
      exact mul_le_mul_of_nonneg_right hZ (norm_nonneg _)
    exact le_of_mul_le_mul_right hstep (S.normZ_pos n)

/-- **Proposition 3.5 (Clause 1)** (`\label{Estimate1}`, line 391): For any $k \neq l$,
$\epsilon^2 \preceq z_{kl} \preceq \epsilon^{-2}$,
$\epsilon^2 \preceq w_{kl} \preceq \epsilon^{-2}$, and
$\epsilon^2 \preceq r_{kl} \preceq \epsilon^{-2}$. -/
theorem SingularSequence.estimate_bounds {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) {k l : Fin N} (hkl : k ≠ l) :
    (AsympPrecEq S.epsSq (fun n ↦ (S.seq n).zDiff k l) ∧
      AsympPrecEq (fun n ↦ (S.seq n).zDiff k l) S.invEpsSq) ∧
    (AsympPrecEq S.epsSq (fun n ↦ (S.seq n).wDiff k l) ∧
      AsympPrecEq (fun n ↦ (S.seq n).wDiff k l) S.invEpsSq) ∧
    (AsympPrecEq S.epsSq (fun n ↦ ((S.seq n).distMod k l : ℂ)) ∧
      AsympPrecEq (fun n ↦ ((S.seq n).distMod k l : ℂ)) S.invEpsSq) := by
  have hz_lo : ∀ n, ((S.seq n).normZ)⁻¹ ≤ ‖(S.seq n).zDiff k l‖ :=
    fun n ↦ (S.inv_normZ_le_norm_diff hkl n).1
  have hw_lo : ∀ n, ((S.seq n).normZ)⁻¹ ≤ ‖(S.seq n).wDiff k l‖ :=
    fun n ↦ (S.inv_normZ_le_norm_diff hkl n).2
  have hz_hi : ∀ n, ‖(S.seq n).zDiff k l‖ ≤ 2 * (S.seq n).normZ := fun n ↦ by
    rw [ExtendedConfig.zDiff_apply]
    calc ‖(S.seq n).z l - (S.seq n).z k‖
      _ ≤ ‖(S.seq n).z l‖ + ‖(S.seq n).z k‖ := norm_sub_le _ _
      _ ≤ (S.seq n).normZ + (S.seq n).normZ :=
        add_le_add ((S.seq n).norm_z_le_normZ l) ((S.seq n).norm_z_le_normZ k)
      _ = 2 * (S.seq n).normZ := by ring
  have hw_hi : ∀ n, ‖(S.seq n).wDiff k l‖ ≤ 2 * (S.seq n).normZ := fun n ↦ by
    rw [ExtendedConfig.wDiff_apply, S.normZ_eq_normW n]
    calc ‖(S.seq n).w l - (S.seq n).w k‖
      _ ≤ ‖(S.seq n).w l‖ + ‖(S.seq n).w k‖ := norm_sub_le _ _
      _ ≤ (S.seq n).normW + (S.seq n).normW :=
        add_le_add ((S.seq n).norm_w_le_normW l) ((S.seq n).norm_w_le_normW k)
      _ = 2 * (S.seq n).normW := by ring
  refine ⟨⟨⟨1, zero_le_one, Eventually.of_forall fun n ↦ by
        rw [S.norm_epsSq n, one_mul]; exact hz_lo n⟩,
      ⟨2, zero_le_two, Eventually.of_forall fun n ↦ by
        rw [S.norm_invEpsSq n]; exact hz_hi n⟩⟩,
    ⟨⟨1, zero_le_one, Eventually.of_forall fun n ↦ by
        rw [S.norm_epsSq n, one_mul]; exact hw_lo n⟩,
      ⟨2, zero_le_two, Eventually.of_forall fun n ↦ by
        rw [S.norm_invEpsSq n]; exact hw_hi n⟩⟩,
    ⟨⟨1, zero_le_one, Eventually.of_forall fun n ↦ ?_⟩,
      ⟨2, zero_le_two, Eventually.of_forall fun n ↦ ?_⟩⟩⟩
  · simp only [S.norm_epsSq n, one_mul, ExtendedConfig.distMod_apply,
      Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hnn : 0 ≤ ((S.seq n).normZ)⁻¹ := inv_nonneg.mpr (S.normZ_pos n).le
    have hzlo := hz_lo n; have hwlo := hw_lo n
    rw [ExtendedConfig.zDiff_apply] at hzlo; rw [ExtendedConfig.wDiff_apply] at hwlo
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_mul hzlo hwlo hnn (norm_nonneg _))
  · simp only [S.norm_invEpsSq n, ExtendedConfig.distMod_apply,
      Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hnn : 0 ≤ 2 * (S.seq n).normZ := mul_nonneg zero_le_two (S.normZ_pos n).le
    have hzhi := hz_hi n; have hwhi := hw_hi n
    rw [ExtendedConfig.zDiff_apply] at hzhi; rw [ExtendedConfig.wDiff_apply] at hwhi
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_mul hzhi hwhi (norm_nonneg _) hnn)

/-- **Proposition 3.5 (Clause 2)** (`\label{Estimate1}`, line 393): For $k \neq l$, there is a
$z$-stroke between $k$ and $l$ iff $w_{kl} \approx \epsilon^2$, and in that case $r_{kl} \preceq 1$.
-/
theorem SingularSequence.estimate_zStroke {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) {k l : Fin N} (hkl : k ≠ l) :
    (S.diagram.zStroke k l = true ↔ AsympApprox (fun n ↦ (S.seq n).wDiff k l) S.epsSq) ∧
      (S.diagram.zStroke k l = true →
        AsympPrecEq (fun n ↦ ((S.seq n).distMod k l : ℂ)) constOneSeq) := by
  have hiff : S.diagram.zStroke k l = true ↔ AsympApprox (fun n ↦ (S.seq n).wDiff k l) S.epsSq :=
    (S.zStroke_iff_asympApprox k l).trans
      (S.asympApprox_epsSq_iff_of_mul_eq_one fun n ↦ (S.sol n).mul_wDiff_of_ne hkl)
  refine ⟨hiff, fun hst ↦ ?_⟩
  obtain ⟨⟨Cw, hCw0, hCw⟩, _⟩ := hiff.mp hst
  obtain ⟨⟨_, ⟨Cz, hCz0, hCz⟩⟩, _, _⟩ := S.estimate_bounds hkl
  refine ⟨Real.sqrt (Cz * Cw), Real.sqrt_nonneg _, ?_⟩
  filter_upwards [hCz, hCw] with n hzn hwn
  simp only [constOneSeq_apply, norm_one, mul_one, ExtendedConfig.distMod_apply,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [S.norm_invEpsSq n] at hzn
  rw [S.norm_epsSq n] at hwn
  apply Real.sqrt_le_sqrt
  calc ‖(S.seq n).z l - (S.seq n).z k‖ * ‖(S.seq n).w l - (S.seq n).w k‖
    _ ≤ (Cz * (S.seq n).normZ) * (Cw * ((S.seq n).normZ)⁻¹) :=
      mul_le_mul hzn hwn (norm_nonneg _) (mul_nonneg hCz0 (S.normZ_pos n).le)
    _ = Cz * Cw * ((S.seq n).normZ * ((S.seq n).normZ)⁻¹) := by ring
    _ = Cz * Cw := by rw [mul_inv_cancel₀ (S.normZ_pos n).ne', mul_one]

/-- **Proposition 3.5 (Clause 3)** (`\label{Estimate1}`, line 395): For $k \neq l$, there is a
maximal $z$-stroke between $k$ and $l$ iff $z_{kl} \approx \epsilon^{-2}$ and
$w_{kl} \approx \epsilon^2$, and then $r_{kl} \approx 1$. -/
theorem SingularSequence.estimate_maximalZStroke {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) {k l : Fin N} (hkl : k ≠ l) :
    (S.IsMaximalZStroke k l ↔
      AsympApprox (fun n ↦ (S.seq n).zDiff k l) S.invEpsSq ∧
        AsympApprox (fun n ↦ (S.seq n).wDiff k l) S.epsSq) ∧
    (S.IsMaximalZStroke k l →
      AsympApprox (fun n ↦ ((S.seq n).distMod k l : ℂ)) constOneSeq) := by
  have hiff : S.IsMaximalZStroke k l ↔
      AsympApprox (fun n ↦ (S.seq n).zDiff k l) S.invEpsSq ∧
        AsympApprox (fun n ↦ (S.seq n).wDiff k l) S.epsSq := by
    rw [S.isMaximalZStroke_def]
    rw [(S.estimate_zStroke hkl).1, and_comm]
  refine ⟨hiff, fun hmax ↦ ?_⟩
  refine ⟨(S.estimate_zStroke hkl).2 hmax.1, ?_⟩
  obtain ⟨⟨_, ⟨Cz, hCz0, hCz⟩⟩, ⟨_, ⟨Cw, hCw0, hCw⟩⟩⟩ := hiff.mp hmax
  refine ⟨Real.sqrt (Cz * Cw), Real.sqrt_nonneg _, ?_⟩
  filter_upwards [hCz, hCw] with n hzn hwn
  simp only [constOneSeq_apply, norm_one, ExtendedConfig.distMod_apply,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [S.norm_invEpsSq n] at hzn
  rw [S.norm_epsSq n] at hwn
  have hposZ : 0 < (S.seq n).normZ := S.normZ_pos n
  have h1 : 1 = ((S.seq n).normZ * ((S.seq n).normZ)⁻¹) :=
    (mul_inv_cancel₀ hposZ.ne').symm
  rw [← Real.sqrt_mul (mul_nonneg hCz0 hCw0), ← Real.sqrt_one, h1]
  have hmul : (S.seq n).normZ * ((S.seq n).normZ)⁻¹ ≤
      (Cz * Cw) * (‖(S.seq n).z l - (S.seq n).z k‖ * ‖(S.seq n).w l - (S.seq n).w k‖) := by
    calc (S.seq n).normZ * ((S.seq n).normZ)⁻¹
      _ ≤ (Cz * ‖(S.seq n).z l - (S.seq n).z k‖) * (Cw * ‖(S.seq n).w l - (S.seq n).w k‖) :=
        mul_le_mul hzn hwn (inv_nonneg.mpr hposZ.le) (mul_nonneg hCz0 (norm_nonneg _))
      _ = (Cz * Cw) * (‖(S.seq n).z l - (S.seq n).z k‖ * ‖(S.seq n).w l - (S.seq n).w k‖) := by ring
  simpa [Real.sqrt_mul (mul_nonneg hCz0 hCw0)] using Real.sqrt_le_sqrt hmul

/-- Absence of a $w$-stroke between $k \neq l$ is equivalent to $\epsilon^2 \prec z_{kl}$. -/
theorem SingularSequence.not_wStroke_iff_epsSq_prec_zDiff {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) {k l : Fin N} (hkl : k ≠ l) :
    S.diagram.wStroke k l = false ↔ AsympPrec S.epsSq (fun n ↦ (S.seq n).zDiff k l) := by
  simp only [SingularSequence.diagram_wStroke, decide_eq_false_iff_not, ne_eq, not_not]
  rw [← S.asympPrec_invEpsSq_iff_lim_eq_zero (S.tendsto_scaled_W k l)]
  exact S.asympPrec_invEpsSq_iff_epsSq_prec fun n ↦ (S.sol n).mul_zDiff_of_ne hkl

/-- **Proposition 3.5 (Clause 4)** (`\label{Estimate1}`, line 397): For $k \neq l$, there is a
$z$-edge between $k$ and $l$ iff $\epsilon^2 \prec z_{kl}$ and $w_{kl} \approx \epsilon^2$, and
then $\epsilon^2 \prec r_{kl} \preceq 1$. -/
theorem SingularSequence.estimate_zEdge {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) {k l : Fin N} (hkl : k ≠ l) :
    (S.diagram.isZEdge k l = true ↔
      AsympPrec S.epsSq (fun n ↦ (S.seq n).zDiff k l) ∧
        AsympApprox (fun n ↦ (S.seq n).wDiff k l) S.epsSq) ∧
    (S.diagram.isZEdge k l = true →
      AsympPrec S.epsSq (fun n ↦ ((S.seq n).distMod k l : ℂ)) ∧
        AsympPrecEq (fun n ↦ ((S.seq n).distMod k l : ℂ)) constOneSeq) := by
  have hiff : S.diagram.isZEdge k l = true ↔
      AsympPrec S.epsSq (fun n ↦ (S.seq n).zDiff k l) ∧
        AsympApprox (fun n ↦ (S.seq n).wDiff k l) S.epsSq := by
    simp only [TwoColoredDiagram.isZEdge_apply, Bool.and_eq_true, Bool.not_eq_true',
      (S.estimate_zStroke hkl).1, S.not_wStroke_iff_epsSq_prec_zDiff hkl, and_comm]
  refine ⟨hiff, fun hedge ↦ ?_⟩
  have hst : S.diagram.zStroke k l = true := by
    simp only [TwoColoredDiagram.isZEdge_apply, Bool.and_eq_true] at hedge; exact hedge.1
  refine ⟨?_, (S.estimate_zStroke hkl).2 hst⟩
  obtain ⟨hzprec, _⟩ := hiff.mp hedge
  rw [AsympPrec_def, Metric.tendsto_nhds]
  intro δ hδ
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hprec_norm : Tendsto (fun n ↦ ‖S.epsSq n / (S.seq n).zDiff k l‖) atTop (nhds 0) := by
    simpa using hzprec.norm
  filter_upwards [hprec_norm.eventually (gt_mem_nhds hδ2)] with n hzn
  have hwn : ((S.seq n).normZ)⁻¹ ≤ ‖(S.seq n).w l - (S.seq n).w k‖ := by
    simpa only [ExtendedConfig.wDiff_apply] using (S.inv_normZ_le_norm_diff hkl n).2
  simp only [dist_zero_right, norm_div, S.norm_epsSq n, ExtendedConfig.distMod_apply,
    ExtendedConfig.zDiff_apply,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _)] at hzn ⊢
  have hdist_pos :
      0 < Real.sqrt (‖(S.seq n).z l - (S.seq n).z k‖ * ‖(S.seq n).w l - (S.seq n).w k‖) := by
    apply Real.sqrt_pos.mpr
    apply mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ((S.sol n).isCollisionFree_z hkl).symm))
      (norm_pos_iff.mpr (sub_ne_zero.mpr ((S.sol n).isCollisionFree_w hkl).symm))
  rw [div_lt_iff₀ hdist_pos, ← Real.sqrt_sq (inv_nonneg.mpr (S.normZ_pos n).le),
    ← Real.sqrt_sq hδ.le, ← Real.sqrt_mul (sq_nonneg δ)]
  apply Real.sqrt_lt_sqrt (sq_nonneg _)
  have hzpos : 0 < ‖(S.seq n).z l - (S.seq n).z k‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr ((S.sol n).isCollisionFree_z hkl).symm)
  rw [div_lt_iff₀ hzpos] at hzn
  calc (((S.seq n).normZ)⁻¹) ^ 2
    _ = ((S.seq n).normZ)⁻¹ * ((S.seq n).normZ)⁻¹ := sq _
    _ < (δ ^ 2 * ‖(S.seq n).z l - (S.seq n).z k‖) * ‖(S.seq n).w l - (S.seq n).w k‖ :=
      mul_lt_mul_of_le_of_le' hzn hwn (inv_pos.mpr (S.normZ_pos n))
        (mul_nonneg (sq_nonneg δ) hzpos.le)
    _ = δ ^ 2 * (‖(S.seq n).z l - (S.seq n).z k‖ * ‖(S.seq n).w l - (S.seq n).w k‖) := by ring
where
  mul_lt_mul_of_le_of_le' {a b c d : ℝ} (hab : a < b) (hcd : c ≤ d) (hc : 0 < c) (hb : 0 ≤ b) :
      a * c < b * d :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right hab hc) (mul_le_mul_of_nonneg_left hcd hb)

/-- **Proposition 3.5 (Clause 6)** (`\label{Estimate1}`, line 401): For $k \neq l$, there is a
$zw$-edge between $k$ and $l$ iff $z_{kl} \approx \epsilon^2$ and $w_{kl} \approx \epsilon^2$,
which is in turn equivalent to $r_{kl} \approx \epsilon^2$. -/
theorem SingularSequence.estimate_zwEdge {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) {k l : Fin N} (hkl : k ≠ l) :
    (S.diagram.isZWEdge k l = true ↔
      AsympApprox (fun n ↦ (S.seq n).zDiff k l) S.epsSq ∧
        AsympApprox (fun n ↦ (S.seq n).wDiff k l) S.epsSq) ∧
    (S.diagram.isZWEdge k l = true ↔
      AsympApprox (fun n ↦ ((S.seq n).distMod k l : ℂ)) S.epsSq) := by
  have hwiff : S.diagram.wStroke k l = true ↔ AsympApprox (fun n ↦ (S.seq n).zDiff k l) S.epsSq :=
    (S.wStroke_iff_asympApprox k l).trans
      (S.asympApprox_epsSq_iff_of_mul_eq_one fun n ↦ (S.sol n).mul_zDiff_of_ne hkl)
  have hiff1 : S.diagram.isZWEdge k l = true ↔
      AsympApprox (fun n ↦ (S.seq n).zDiff k l) S.epsSq ∧
        AsympApprox (fun n ↦ (S.seq n).wDiff k l) S.epsSq := by
    simp only [TwoColoredDiagram.isZWEdge_apply, Bool.and_eq_true, hwiff,
      (S.estimate_zStroke hkl).1, and_comm]
  refine ⟨hiff1, hiff1.trans ⟨?_, ?_⟩⟩
  · rintro ⟨⟨⟨Cz, hCz0, hCz⟩, _⟩, ⟨⟨Cw, hCw0, hCw⟩, _⟩⟩
    refine ⟨⟨Real.sqrt (Cz * Cw), Real.sqrt_nonneg _, ?_⟩, (S.estimate_bounds hkl).2.2.1⟩
    filter_upwards [hCz, hCw] with n hzn hwn
    simp only [ExtendedConfig.distMod_apply, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
      S.norm_epsSq n] at hzn hwn ⊢
    have hnn : 0 ≤ ((S.seq n).normZ)⁻¹ := inv_nonneg.mpr (S.normZ_pos n).le
    rw [← Real.sqrt_sq hnn, ← Real.sqrt_mul (mul_nonneg hCz0 hCw0)]
    apply Real.sqrt_le_sqrt
    calc ‖(S.seq n).z l - (S.seq n).z k‖ * ‖(S.seq n).w l - (S.seq n).w k‖
      _ ≤ (Cz * ((S.seq n).normZ)⁻¹) * (Cw * ((S.seq n).normZ)⁻¹) :=
        mul_le_mul hzn hwn (norm_nonneg _) (mul_nonneg hCz0 hnn)
      _ = Cz * Cw * (((S.seq n).normZ)⁻¹) ^ 2 := by ring
  · rintro ⟨⟨Cr, hCr0, hCr⟩, _⟩
    obtain ⟨⟨hz_low, _⟩, ⟨hw_low, _⟩, _⟩ := S.estimate_bounds hkl
    have hprod_bound : ∀ n, ‖((S.seq n).distMod k l : ℂ)‖ ≤ Cr * ‖S.epsSq n‖ →
        ‖(S.seq n).zDiff k l‖ * ‖(S.seq n).wDiff k l‖ ≤ (Cr * ((S.seq n).normZ)⁻¹) ^ 2 := by
      intro n hrn
      simp only [ExtendedConfig.distMod_apply, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
        S.norm_epsSq n] at hrn
      rw [ExtendedConfig.zDiff_apply, ExtendedConfig.wDiff_apply]
      have hmul := mul_self_le_mul_self (Real.sqrt_nonneg _) hrn
      rwa [Real.mul_self_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _)), ← sq] at hmul
    refine ⟨⟨⟨Cr ^ 2, sq_nonneg Cr, ?_⟩, hz_low⟩, ⟨⟨Cr ^ 2, sq_nonneg Cr, ?_⟩, hw_low⟩⟩
    · filter_upwards [hCr] with n hrn
      have hprod := hprod_bound n hrn
      have hw_lo := (S.inv_normZ_le_norm_diff hkl n).2
      have hpos : 0 < ((S.seq n).normZ)⁻¹ := inv_pos.mpr (S.normZ_pos n)
      rw [S.norm_epsSq n]
      have hle : ‖(S.seq n).zDiff k l‖ * ((S.seq n).normZ)⁻¹ ≤
          (Cr ^ 2 * ((S.seq n).normZ)⁻¹) * ((S.seq n).normZ)⁻¹ := by
        calc ‖(S.seq n).zDiff k l‖ * ((S.seq n).normZ)⁻¹
          _ ≤ ‖(S.seq n).zDiff k l‖ * ‖(S.seq n).wDiff k l‖ :=
            mul_le_mul_of_nonneg_left hw_lo (norm_nonneg _)
          _ ≤ (Cr * ((S.seq n).normZ)⁻¹) ^ 2 := hprod
          _ = (Cr ^ 2 * ((S.seq n).normZ)⁻¹) * ((S.seq n).normZ)⁻¹ := by ring
      exact le_of_mul_le_mul_right hle hpos
    · filter_upwards [hCr] with n hrn
      have hprod := hprod_bound n hrn
      have hz_lo := (S.inv_normZ_le_norm_diff hkl n).1
      have hpos : 0 < ((S.seq n).normZ)⁻¹ := inv_pos.mpr (S.normZ_pos n)
      rw [S.norm_epsSq n]
      have hle : ((S.seq n).normZ)⁻¹ * ‖(S.seq n).wDiff k l‖ ≤
          ((S.seq n).normZ)⁻¹ * (Cr ^ 2 * ((S.seq n).normZ)⁻¹) := by
        calc ((S.seq n).normZ)⁻¹ * ‖(S.seq n).wDiff k l‖
          _ ≤ ‖(S.seq n).zDiff k l‖ * ‖(S.seq n).wDiff k l‖ :=
            mul_le_mul_of_nonneg_right hz_lo (norm_nonneg _)
          _ ≤ (Cr * ((S.seq n).normZ)⁻¹) ^ 2 := hprod
          _ = ((S.seq n).normZ)⁻¹ * (Cr ^ 2 * ((S.seq n).normZ)⁻¹) := by ring
      exact le_of_mul_le_mul_left hle hpos

/-- **Remark 3.6** (lines 404–406) and **Proposition 3.5 (Clause 5)** (line 399): The strokes in a
$zw$-edge are never maximal, and a maximal $z$-stroke is equivalent to a maximal $z$-edge. -/
theorem SingularSequence.maximalZStroke_iff_maximalZEdge {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) {k l : Fin N} (hkl : k ≠ l) :
    S.IsMaximalZStroke k l ↔ S.IsMaximalZEdge k l := by
  rw [S.isMaximalZStroke_def, S.isMaximalZEdge_def, TwoColoredDiagram.isZEdge_apply]
  constructor
  · rintro ⟨hst, hmax⟩
    refine ⟨Bool.and_eq_true_iff.mpr ⟨hst, ?_⟩, hmax⟩
    rw [Bool.not_eq_true', S.not_wStroke_iff_epsSq_prec_zDiff hkl]
    obtain ⟨_, ⟨Cz, hCz0, hCz⟩⟩ := hmax
    rw [AsympPrec_def, Metric.tendsto_nhds]
    intro δ hδ
    have h0 : Tendsto (fun n ↦ Cz * ((S.seq n).normZ⁻¹) ^ 2) atTop (nhds 0) := by
      simpa using (S.tendsto_epsSq_zero.pow 2).const_mul Cz
    filter_upwards [hCz, h0.eventually (gt_mem_nhds hδ)] with n hzn hn
    rw [S.norm_invEpsSq n] at hzn
    rw [dist_zero_right, norm_div, S.norm_epsSq n]
    have hzpos : 0 < ‖(S.seq n).zDiff k l‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr ((S.sol n).isCollisionFree_z hkl).symm)
    have hle : ((S.seq n).normZ)⁻¹ / ‖(S.seq n).zDiff k l‖ ≤ Cz * ((S.seq n).normZ⁻¹) ^ 2 := by
      rw [div_le_iff₀ hzpos]
      have hposZ : 0 < (S.seq n).normZ := S.normZ_pos n
      calc ((S.seq n).normZ)⁻¹
        _ = ((S.seq n).normZ)⁻¹ ^ 2 * (S.seq n).normZ := by field_simp [hposZ.ne']
        _ ≤ ((S.seq n).normZ)⁻¹ ^ 2 * (Cz * ‖(S.seq n).zDiff k l‖) :=
          mul_le_mul_of_nonneg_left hzn (sq_nonneg _)
        _ = Cz * ((S.seq n).normZ)⁻¹ ^ 2 * ‖(S.seq n).zDiff k l‖ := by ring
    exact lt_of_le_of_lt hle hn
  · rintro ⟨hedge, hmax⟩
    exact ⟨(Bool.and_eq_true_iff.mp hedge).1, hmax⟩

theorem SingularSequence.not_maximalZStroke_of_isZWEdge {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) {k l : Fin N} (hkl : k ≠ l)
    (hzw : S.diagram.isZWEdge k l = true) : ¬ S.IsMaximalZStroke k l := by
  rw [S.maximalZStroke_iff_maximalZEdge hkl]
  rintro ⟨hedge, _⟩
  simp only [TwoColoredDiagram.isZWEdge_apply, TwoColoredDiagram.isZEdge_apply, Bool.and_eq_true,
    Bool.not_eq_true'] at hzw hedge
  rw [hzw.2] at hedge
  exact Bool.noConfusion hedge.2

/-! ### Rules I–VI for Two-Colored Diagrams (Section 3.3, lines 418–435) -/

/-- **Rule I (Part 1)** (lines 420–421): A $z$-circle cannot be isolated; if vertex $k$ is
$z$-circled, there exists $j \neq k$ with a $z$-stroke between $j$ and $k$. -/
theorem SingularSequence.rule_I_circle_has_stroke {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) {k : Fin N} (hc : S.diagram.zCircle k = true) :
    ∃ j : Fin N, j ≠ k ∧ S.diagram.zStroke j k = true := by
  simp only [SingularSequence.diagram_zStroke, SingularSequence.diagram_zCircle,
    decide_eq_true_eq] at hc ⊢
  have hsum := S.eq_zLim k
  have hne : Λ * S.zLim k ≠ 0 := mul_ne_zero (S.sol 0).lambda_ne_zero hc
  rw [hsum] at hne
  obtain ⟨j, hj, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨j, Finset.ne_of_mem_erase hj, right_ne_zero_of_mul hjne⟩

/-- **Rule I (Part 2)** (lines 419–420): At each end of any $z$-stroke $(j, k)$, assuming $\Gamma_j
\neq 0$, there is either another $z$-stroke $m \notin \{j, k\}$ incident to $k$ or a $z$-circle at
$k$. -/
theorem SingularSequence.rule_I_stroke_end {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (hΓ : ∀ i, Γ i ≠ 0) {j k : Fin N}
    (hst : S.diagram.zStroke j k = true) :
    S.diagram.zCircle k = true ∨ ∃ m : Fin N, m ≠ k ∧ m ≠ j ∧ S.diagram.zStroke m k = true := by
  by_cases hother : ∃ m : Fin N, m ≠ k ∧ m ≠ j ∧ S.diagram.zStroke m k = true
  · exact Or.inr hother
  · left
    have hjk : j ≠ k := by
      rintro rfl
      have h := S.diagram.zStroke_irrefl j
      rw [hst] at h; exact Bool.noConfusion h
    have hst' : S.ZLim j k ≠ 0 := by simpa using hst
    simp only [SingularSequence.diagram_zCircle, decide_eq_true_eq]
    have hsum := S.eq_zLim k
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)] at hsum
    have hzero : ∑ m ∈ (Finset.univ.erase k).erase j, (Γ m : ℂ) * S.ZLim m k = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
      have hmk : m ≠ k := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1
      have hZm : S.ZLim m k = 0 := by_contra fun hne ↦
        hother ⟨m, hmk, hmj, by simp [hne]⟩
      simp [hZm]
    rw [hzero, add_zero] at hsum
    have hne : (Γ j : ℂ) * S.ZLim j k ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (hΓ j)) hst'
    intro hz0
    rw [hz0, mul_zero] at hsum
    exact hne hsum.symm

/-- **Rule I (Part 3)** (lines 421–422): There is at least one $z$-stroke in the $z$-diagram. -/
theorem SingularSequence.rule_I_exists_stroke {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) :
    ∃ j k : Fin N, j < k ∧ S.diagram.zStroke j k = true := by
  have hnorm1 := S.norm_limZ_maxIdxZ
  rcases hmax : S.maxIdxZ with k | ⟨⟨j, k⟩, hjk⟩
  · rw [hmax] at hnorm1
    have hne : S.zLim k ≠ 0 := norm_ne_zero_iff.mp (hnorm1.symm ▸ one_ne_zero)
    have hc : S.diagram.zCircle k = true := by simp [ hne]
    obtain ⟨j, hjk_ne, hst⟩ := S.rule_I_circle_has_stroke hc
    rcases lt_or_gt_of_ne hjk_ne with hlt | hgt
    · exact ⟨j, k, hlt, hst⟩
    · exact ⟨k, j, hgt, S.diagram.zStroke_symm j k ▸ hst⟩
  · rw [hmax] at hnorm1
    have hne : S.ZLim j k ≠ 0 := by
      rw [S.ZLim_of_lt hjk]
      exact norm_ne_zero_iff.mp (hnorm1.symm ▸ one_ne_zero)
    exact ⟨j, k, hjk, by simp [ hne]⟩

/-- **Rule II** (lines 423–425): If vertices $k$ and $l$ are $z$-close, they are both $z$-circled
or both not $z$-circled. -/
theorem SingularSequence.rule_II {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) {k l : Fin N} (hcl : S.IsZClose k l) :
    S.diagram.zCircle k = S.diagram.zCircle l := by
  have heq := (S.isZClose_iff_zLim_eq k l).mp hcl
  simp [ heq]

/-- Every $w$-stroke $(k, l)$ forces $k$ and $l$ to be $z$-close (by Proposition 3.5, since
$z_{kl} \approx \epsilon^2 \prec \epsilon^{-2}$), and therefore `zCircle k = zCircle l`. -/
theorem SingularSequence.isZClose_of_wStroke {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) {k l : Fin N} (hw : S.diagram.wStroke k l = true) :
    S.IsZClose k l := by
  by_cases hkl : k = l
  · subst hkl; rw [S.isZClose_iff_zLim_eq]
  · have happrox : AsympApprox (fun n ↦ (S.seq n).zDiff k l) S.epsSq :=
      ((S.wStroke_iff_asympApprox k l).trans
        (S.asympApprox_epsSq_iff_of_mul_eq_one fun n ↦ (S.sol n).mul_zDiff_of_ne hkl)).mp hw
    obtain ⟨⟨C, _, hC⟩, _⟩ := happrox
    rw [S.isZClose_def, AsympPrec_def, Metric.tendsto_nhds]
    intro δ hδ
    have h0 : Tendsto (fun n ↦ C * ((S.seq n).normZ⁻¹) ^ 2) atTop (nhds 0) := by
      simpa using (S.tendsto_epsSq_zero.pow 2).const_mul C
    filter_upwards [hC, h0.eventually (gt_mem_nhds hδ)] with n hzn hn
    rw [S.norm_epsSq n] at hzn
    rw [dist_zero_right, norm_div, S.norm_invEpsSq n]
    have hle : ‖(S.seq n).zDiff k l‖ / (S.seq n).normZ ≤ C * ((S.seq n).normZ⁻¹) ^ 2 := by
      rw [div_le_iff₀ (S.normZ_pos n)]
      calc ‖(S.seq n).zDiff k l‖ ≤ C * ((S.seq n).normZ)⁻¹ := hzn
        _ = C * ((S.seq n).normZ)⁻¹ ^ 2 * (S.seq n).normZ := by
          field_simp [(S.normZ_pos n).ne']
    exact lt_of_le_of_lt hle hn

/-- **Rule III** (line 426): The moment of vorticity $\sum_{k \in I} \Gamma_k z_k$ of an isolated
component $I$ of the $z$-diagram is $z$-close to the origin ($\prec \epsilon^{-2}$), equivalently
$\sum_{k \in I} \Gamma_k z_k^* = 0$. -/
theorem SingularSequence.rule_III_lim {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) {I : Finset (Fin N)}
    (hiso : S.diagram.IsIsolatedZComponent I) :
    (∑ k ∈ I, (Γ k : ℂ) * S.zLim k) = 0 := by
  have hlim : Tendsto (fun n ↦ (Λ * ∑ k ∈ I, (Γ k : ℂ) * (S.seq n).z k) / S.invEpsSq n)
      atTop (nhds (Λ * ∑ k ∈ I, (Γ k : ℂ) * S.zLim k)) := by
    have h :=
      (tendsto_finset_sum_complex I fun k _ ↦
        (S.tendsto_scaled_z k).const_mul (Γ k : ℂ)).const_mul Λ
    refine h.congr fun n ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hlim0 : Tendsto (fun n ↦ (Λ * ∑ k ∈ I, (Γ k : ℂ) * (S.seq n).z k) / S.invEpsSq n)
      atTop (nhds 0) := by
    have heq : ∀ n, (Λ * ∑ k ∈ I, (Γ k : ℂ) * (S.seq n).z k) / S.invEpsSq n =
        ∑ k ∈ I, ∑ j ∈ Finset.univ \ I,
          (Γ k : ℂ) * (Γ j : ℂ) * ((S.seq n).Z j k / S.invEpsSq n) := fun n ↦ by
      rw [(S.sol n).lambda_mul_sum_z_subset I, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ mul_div_assoc _ _ _
    simp_rw [heq]
    have h0 : (0 : ℂ) = ∑ k ∈ I, ∑ j ∈ Finset.univ \ I, (0 : ℂ) := by simp
    rw [h0]
    refine tendsto_finset_sum_complex I fun k hk ↦ tendsto_finset_sum_complex _ fun j hj ↦ ?_
    have hj_not : j ∉ I := (Finset.mem_sdiff.mp hj).2
    have hst_false : S.diagram.zStroke k j = false := hiso k hk j hj_not
    have hst_false' : S.diagram.zStroke j k = false := S.diagram.zStroke_symm k j ▸ hst_false
    simp only [SingularSequence.diagram_zStroke, decide_eq_false_iff_not, ne_eq,
      not_not] at hst_false'
    simpa [hst_false'] using (S.tendsto_scaled_Z j k).const_mul ((Γ k : ℂ) * (Γ j : ℂ))
  have hmul := tendsto_nhds_unique hlim hlim0
  exact (mul_eq_zero.mp hmul).resolve_left (S.sol 0).lambda_ne_zero

theorem SingularSequence.rule_III {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) {I : Finset (Fin N)}
    (hiso : S.diagram.IsIsolatedZComponent I) :
    AsympPrec (fun n ↦ ∑ k ∈ I, (Γ k : ℂ) * (S.seq n).z k) S.invEpsSq := by
  have hlim : Tendsto (fun n ↦ (∑ k ∈ I, (Γ k : ℂ) * (S.seq n).z k) / S.invEpsSq n)
      atTop (nhds (∑ k ∈ I, (Γ k : ℂ) * S.zLim k)) := by
    have h := tendsto_finset_sum_complex I fun k _ ↦ (S.tendsto_scaled_z k).const_mul (Γ k : ℂ)
    refine h.congr fun n ↦ ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ (mul_div_assoc (Γ k : ℂ) _ _).symm
  exact (S.asympPrec_invEpsSq_iff_lim_eq_zero hlim).mpr (S.rule_III_lim hiso)

/-- **Rule IV** (lines 427–429): In any isolated component $I$ of the $z$-diagram (including
$I = \mathrm{univ}$), assuming nonzero vorticities:
1. If $I$ contains a $z$-circled vertex $k_0 \in I$, it contains another distinct $z$-circled
   vertex $k_1 \in I$;
2. If the set $C = \{k \in I : \text{`zCircle k`}\}$ of $z$-circled vertices in $I$ is nonempty and
   all vertices in $C$ are pairwise $z$-close, then $\sum_{k \in C} \Gamma_k = 0$. -/
theorem SingularSequence.rule_IV {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (hΓ : ∀ i, Γ i ≠ 0) {I : Finset (Fin N)}
    (hiso : S.diagram.IsIsolatedZComponent I) :
    (∀ k₀ ∈ I, S.diagram.zCircle k₀ = true →
      ∃ k₁ ∈ I, k₁ ≠ k₀ ∧ S.diagram.zCircle k₁ = true) ∧
    ((I.filter fun k ↦ S.diagram.zCircle k = true).Nonempty →
      (∀ k ∈ I.filter (fun k ↦ S.diagram.zCircle k = true),
        ∀ l ∈ I.filter (fun k ↦ S.diagram.zCircle k = true), S.IsZClose k l) →
      subsetVorticity Γ (I.filter fun k ↦ S.diagram.zCircle k = true) = 0) := by
  let C := I.filter fun k ↦ S.diagram.zCircle k = true
  have hsumC : (∑ k ∈ C, (Γ k : ℂ) * S.zLim k) = 0 := by
    have h := S.rule_III_lim hiso
    rw [← Finset.sum_filter_add_sum_filter_not I (fun k ↦ S.diagram.zCircle k = true)] at h
    have hrest : (∑ k ∈ I.filter (fun k ↦ ¬ S.diagram.zCircle k = true),
        (Γ k : ℂ) * S.zLim k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hnc : S.zLim k = 0 := by
        have hfalse := (Finset.mem_filter.mp hk).2
        simpa using hfalse
      simp [hnc]
    rwa [hrest, add_zero] at h
  constructor
  · intro k₀ hk₀ hc₀
    by_contra hnone
    have hC_eq : C = {k₀} := by
      ext k
      simp only [C, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hkI, hck⟩ ↦ by_contra fun hne ↦ hnone ⟨k, hkI, hne, hck⟩,
        fun h ↦ h ▸ ⟨hk₀, hc₀⟩⟩
    rw [hC_eq, Finset.sum_singleton] at hsumC
    have hz_ne : S.zLim k₀ ≠ 0 := by simpa using hc₀
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (hΓ k₀)) hz_ne hsumC
  · intro hCne hclose
    obtain ⟨k₀, hk₀⟩ := hCne
    have hlim_eq : ∀ k ∈ C, S.zLim k = S.zLim k₀ := fun k hk ↦
      (S.isZClose_iff_zLim_eq k k₀).mp (hclose k hk k₀ hk₀)
    have hfact : (∑ k ∈ C, (Γ k : ℂ) * S.zLim k) =
        (subsetVorticity Γ C : ℂ) * S.zLim k₀ := by
      rw [subsetVorticity_apply, Complex.ofReal_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [hlim_eq k hk]
    rw [hfact] at hsumC
    have hz_ne : S.zLim k₀ ≠ 0 := by
      have hc₀ := (Finset.mem_filter.mp hk₀).2
      simpa using hc₀
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hsumC).resolve_right hz_ne)

/-- **Rule V** (lines 430–432): Any maximal $z$-stroke has a $z$-circle at at least one of its
endpoints; consequently, an isolated component of the $z$-diagram with no $z$-circled vertex has
no maximal $z$-stroke. -/
theorem SingularSequence.rule_V {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) {k l : Fin N} (hmax : S.IsMaximalZStroke k l) :
    S.diagram.zCircle k = true ∨ S.diagram.zCircle l = true := by
  have hnot_close : ¬ S.IsZClose k l :=
    (S.not_isZClose_iff_asympApprox_zDiff k l).mpr hmax.2
  rw [S.isZClose_iff_zLim_eq] at hnot_close
  by_contra hboth
  have hk0 : S.zLim k = 0 := by
    have hk : ¬ S.diagram.zCircle k = true := fun h ↦ hboth (Or.inl h)
    simpa using hk
  have hl0 : S.zLim l = 0 := by
    have hl : ¬ S.diagram.zCircle l = true := fun h ↦ hboth (Or.inr h)
    simpa using hl
  exact hnot_close (hk0.trans hl0.symm)

/-- **Rule VI** (lines 433–434): Transitivity of $z$-strokes — if $(j, k)$ and $(k, l)$ are
$z$-strokes with $j \neq l$, then $(j, l)$ is also a $z$-stroke closing the triangle. -/
theorem SingularSequence.rule_VI {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) {j k l : Fin N} (hjl : j ≠ l)
    (hjk : S.diagram.zStroke j k = true) (hkl : S.diagram.zStroke k l = true) :
    S.diagram.zStroke j l = true := by
  by_cases hjk_eq : j = k
  · subst hjk_eq; exact hkl
  by_cases hkl_eq : k = l
  · subst hkl_eq; exact hjk
  rw [(S.estimate_zStroke hjl).1]
  obtain ⟨⟨C₁, hC₁, h1⟩, _⟩ := ((S.estimate_zStroke hjk_eq).1.mp hjk)
  obtain ⟨⟨C₂, hC₂, h2⟩, _⟩ := ((S.estimate_zStroke hkl_eq).1.mp hkl)
  refine ⟨⟨C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩, (S.estimate_bounds hjl).2.1.1⟩
  filter_upwards [h1, h2] with n hn1 hn2
  have htri : (S.seq n).wDiff j l = (S.seq n).wDiff j k + (S.seq n).wDiff k l := by
    simp [ExtendedConfig.wDiff_apply]
  calc ‖(S.seq n).wDiff j l‖
    _ ≤ ‖(S.seq n).wDiff j k‖ + ‖(S.seq n).wDiff k l‖ := htri ▸ norm_add_le _ _
    _ ≤ C₁ * ‖S.epsSq n‖ + C₂ * ‖S.epsSq n‖ := add_le_add hn1 hn2
    _ = (C₁ + C₂) * ‖S.epsSq n‖ := by ring

end Papers.arxiv_2411_09715
