module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tobias Breiten, Shubhaditya Burela, and
Philipp Schulze, "Optimal control for a class of linear transport-dominated systems via the
shifted proper orthogonal decomposition", arXiv:2412.18950 (arXiv:2412.18950v1, 2024-12-25),
https://arxiv.org/abs/2412.18950v1. Original paper copyright (c) 2024 Tobias Breiten,
Shubhaditya Burela, and Philipp Schulze, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors or licensor is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2412_18950.SpodFrtoShiftVariational

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Basic

/-!
# FRTO Amplitude and Consolidated Lagrangian Stationarity for sPOD-Galerkin

Formalization of the amplitude-variation boundary bracket cancellation, amplitude directional
derivative, integration-by-parts identity, first adjoint stationarity equivalence, and consolidated
joint Lagrangian stationarity equivalence for the first-reduce-then-optimize (FRTO) Lagrangian of
the nonlinear sPOD-Galerkin method in Section 3.2 (`\label{ssec:sPOD-G}`, lines 409–488) of
Breiten, Burela, and Schulze (`arXiv:2412.18950v1`). Shift and control variations are proved in
`SpodFrtoShiftVariational.lean` and constrained cost sensitivity and first-order local-minimum
necessity (`hasDerivAt_spodCost_of_ode_curve`, `isSpodFrtoOptimality_of_isLocalMin`) are proved in
`SpodFrtoNecessity.lean`.

## Main declarations

- Boundary cancellation: `spodFrtoAmpBoundaryCancel`.
- Variational integrands & amplitude IBP: `spodFrtoConstrVal`, `spodFrtoAmpDhVal`,
  `spodFrtoAmpNoDhVal`, `continuousOn_spodFrtoConstrVal`, `continuousOn_spodFrtoAmpDhVal`,
  `continuousOn_spodFrtoAmpNoDhVal`, `spodFrto_amp_ibp_eq`.
- Amplitude variation & first adjoint stationarity: `hasDerivAt_spodFrtoLagrangian_amp`,
  `spodFrto_amp_stationarity_iff`.
- Consolidated Lagrangian stationarity: `spodFrto_lagrangian_stationarity_iff`.

## Source correspondence

Anchored to `template.tex` (`arXiv:2412.18950v1`, lines 409–488):
- Lines 428–429: `spodFrtoAmpBoundaryCancel`, `spodFrto_amp_ibp_eq`.
- `\label{eq_def:sPOD_galerkin_linear_adjoint_1}` &
  `\label{eq_def:sPOD_galerkin_linear_adjoint_boundcond_1}` (lines 426–437):
  `hasDerivAt_spodFrtoLagrangian_amp`, `spodFrto_amp_stationarity_iff`.
- `\label{eq_def:sPOD_galerkin_linear_adjoint}`, &
  `\label{eq_def:OC_FRTO_sPODG_1}`–`\label{eq_def:OC_FRTO_sPODG_5}` (lines 450–488):
  `spodFrto_lagrangian_stationarity_iff`.

## Formalization Notes

See `SpodFrtoOptimality.lean` and `README.md#formalization-notes` for the Section 3.2
display-equation typographical
notes; the variational identity `spodFrto_amp_ibp_eq` and `hasDerivAt_spodFrtoLagrangian_amp`
derive `spodFrtoAdjoint1Lhs` directly by parametric differentiation and integration by parts.
-/

public section

open MeasureTheory Set
open scoped Matrix BigOperators ContDiff Topology

namespace Papers.arxiv_2412_18950

/-! ### 0. Continuity, Parametric Integral, and Fundamental Variational Helpers -/

private lemma cDot {X ι : Type*} [TopologicalSpace X] [Fintype ι] {f g : X → ι → ℝ} {s : Set X}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun p ↦ dotProduct (f p) (g p)) s := by
  simp only [dotProduct]
  exact continuousOn_finsetSum _ fun i _ ↦
    ((continuousOn_pi.mp hf) i).mul ((continuousOn_pi.mp hg) i)

private lemma cMatTr {X α β : Type*} [TopologicalSpace X] {M : X → Matrix α β ℝ} {s : Set X}
    (hM : ContinuousOn M s) : ContinuousOn (fun p ↦ (M p)ᵀ) s :=
  continuousOn_pi.mpr fun j ↦ continuousOn_pi.mpr fun i ↦
    (continuousOn_pi.mp ((continuousOn_pi.mp hM) i)) j

private lemma cMatMul {X α β γ : Type*} [TopologicalSpace X] [Fintype β]
    {M : X → Matrix α β ℝ} {N : X → Matrix β γ ℝ} {s : Set X}
    (hM : ContinuousOn M s) (hN : ContinuousOn N s) : ContinuousOn (fun p ↦ M p * N p) s :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun k ↦ by
    simp only [Matrix.mul_apply]; exact continuousOn_finsetSum _ fun j _ ↦
      ((continuousOn_pi.mp ((continuousOn_pi.mp hM) i)) j).mul
        ((continuousOn_pi.mp ((continuousOn_pi.mp hN) j)) k)

private lemma cMulVec {X α β : Type*} [TopologicalSpace X] [Fintype β]
    {M : X → Matrix α β ℝ} {v : X → β → ℝ} {s : Set X}
    (hM : ContinuousOn M s) (hv : ContinuousOn v s) : ContinuousOn (fun p ↦ M p *ᵥ v p) s :=
  continuousOn_pi.mpr fun i ↦ by
    simp only [Matrix.mulVec, dotProduct]; exact continuousOn_finsetSum _ fun j _ ↦
      ((continuousOn_pi.mp ((continuousOn_pi.mp hM) i)) j).mul ((continuousOn_pi.mp hv) j)

private lemma cSpodBasis {X m κ : Type*} {ρ : κ → Type*} [TopologicalSpace X] [Fintype m]
    (T_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ) {z : X → κ → ℝ} {s : Set X}
    (hT : ∀ k x y, Continuous (fun ξ ↦ T_bar k ξ x y)) (hz : ContinuousOn z s) :
    ContinuousOn (fun p ↦ spodBasisMatrix T_bar U (z p)) s :=
  continuousOn_pi.mpr fun x ↦ continuousOn_pi.mpr fun idx ↦ by
    simp only [spodBasisMatrix_apply, Matrix.mulVec, dotProduct]
    exact continuousOn_finsetSum _ fun y _ ↦
      ((hT idx.1 x y).comp_continuousOn ((continuousOn_pi.mp hz) idx.1)).mul continuousOn_const

private lemma cAmpDiag {X κ : Type*} {ρ : κ → Type*} [TopologicalSpace X] [DecidableEq κ]
    {a : X → Sigma ρ → ℝ} {s : Set X} (ha : ContinuousOn a s) :
    ContinuousOn (fun p ↦ spodAmpBlockDiag (a p)) s :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun k ↦ by
    simp only [spodAmpBlockDiag_apply]
    split_ifs <;> [exact (continuousOn_pi.mp ha) i; exact continuousOn_const]

private lemma cContractParam {X α β γ : Type*} [TopologicalSpace X] [Fintype γ]
    {C' : X → α → β → γ → ℝ} {w : X → γ → ℝ} {s : Set X}
    (hC : ∀ i j k, ContinuousOn (fun p ↦ C' p i j k) s) (hw : ContinuousOn w s) :
    ContinuousOn (fun p ↦ spodTensorContractParam (C' p) (w p)) s :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ by
    simp only [spodTensorContractParam_apply]
    exact continuousOn_finsetSum _ fun k _ ↦ (hC i j k).mul ((continuousOn_pi.mp hw) k)

private lemma cContractMid {X α β γ : Type*} [TopologicalSpace X] [Fintype β]
    {C' : X → α → β → γ → ℝ} {v : X → β → ℝ} {s : Set X}
    (hC : ∀ i j k, ContinuousOn (fun p ↦ C' p i j k) s) (hv : ContinuousOn v s) :
    ContinuousOn (fun p ↦ spodTensorContractMid (C' p) (v p)) s :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun k ↦ by
    simp only [spodTensorContractMid_apply]
    exact continuousOn_finsetSum _ fun j _ ↦ (hC i j k).mul ((continuousOn_pi.mp hv) j)

private lemma cBilinEntry {X m κ : Type*} {ρ : κ → Type*} [TopologicalSpace X] [Fintype m]
    [DecidableEq κ] {L L' R R' : X → Matrix m (Sigma ρ) ℝ} {s : Set X}
    (hL : ContinuousOn L s) (hL' : ContinuousOn L' s)
    (hR : ContinuousOn R s) (hR' : ContinuousOn R' s) (i j : Sigma ρ) (k : κ) :
    ContinuousOn (fun p ↦ spodBilinDerivTensor (L p) (L' p) (R p) (R' p) i j k) s := by
  simp only [spodBilinDerivTensor_apply]; refine ContinuousOn.add ?_ ?_ <;> split_ifs
  · exact (continuousOn_pi.mp ((continuousOn_pi.mp (cMatMul (cMatTr hL') hR)) i)) j
  · exact continuousOn_const
  · exact (continuousOn_pi.mp ((continuousOn_pi.mp (cMatMul (cMatTr hL) hR')) i)) j
  · exact continuousOn_const

private lemma hasDerivAt_dotProduct {ι : Type*} [Fintype ι] {f g : ℝ → ι → ℝ}
    {df dg : ι → ℝ} {t : ℝ} (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun s ↦ dotProduct (f s) (g s)) (dotProduct df (g t) + dotProduct (f t) dg) t := by
  simp only [dotProduct]
  convert HasDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) ↦
    (hasDerivAt_pi.mp hf i).mul (hasDerivAt_pi.mp hg i)) using 1
  rw [Finset.sum_add_distrib]

private lemma hasDerivAt_dynBilin {α β : Type*} [Fintype β]
    {M : ℝ → Matrix α β ℝ} {dM : Matrix α β ℝ} {v : ℝ → β → ℝ} {dv : β → ℝ} {t : ℝ}
    (hM : ∀ v₀ : β → ℝ, HasDerivAt (fun s ↦ M s *ᵥ v₀) (dM *ᵥ v₀) t)
    (hv : HasDerivAt v dv t) :
    HasDerivAt (fun s ↦ M s *ᵥ v s) (dM *ᵥ v t + M t *ᵥ dv) t := by
  rw [hasDerivAt_pi]; intro i
  have hentry : ∀ j : β, HasDerivAt (fun s ↦ M s i j) (dM i j) t := fun j ↦ by
    classical
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hasDerivAt_pi.mp (hM (Pi.single j 1)) i
  rw [show (fun s ↦ (M s *ᵥ v s) i) = fun s ↦ ∑ j : β, M s i j * v s j by
    ext s; simp [Matrix.mulVec, dotProduct]]
  convert HasDerivAt.fun_sum (fun j (_ : j ∈ Finset.univ) ↦
    (hentry j).mul (hasDerivAt_pi.mp hv j)) using 1
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib]

private lemma dot_mulVec_tr {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (x : α → ℝ) (y : β → ℝ) :
    dotProduct x (M *ᵥ y) = dotProduct (Mᵀ *ᵥ x) y := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma eq_zero_on_Icc_of_smooth_cpt_variation {ι : Type*} [Fintype ι]
    {t_f : ℝ} (htf : 0 < t_f) {g : ℝ → ι → ℝ} (hg : ContinuousOn g (Icc 0 t_f))
    (hvar : ∀ h : ℝ → ι → ℝ, ContDiff ℝ ∞ h → h 0 = 0 → h t_f = 0 →
      ∫ t in (0 : ℝ)..t_f, dotProduct (g t) (h t) = 0) : ∀ t ∈ Icc 0 t_f, g t = 0 := by
  classical
  have hIoo : ∀ t₀ ∈ Ioo (0 : ℝ) t_f, g t₀ = 0 := fun t₀ ht₀ ↦ by
    ext i; simp only [Pi.zero_apply]; by_contra hgi
    have hpos0 : 0 < g t₀ i * g t₀ i := mul_self_pos.mpr hgi
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff_ball.mp
      ((continuousAt_const.mul (((continuousOn_pi.mp hg) i).continuousAt
        (Icc_mem_nhds ht₀.1 ht₀.2))).eventually (lt_mem_nhds hpos0))
    let δ := min (δ₁ / 2) (min (t₀ / 2) ((t_f - t₀) / 2))
    have hδ : 0 < δ :=
      lt_min (half_pos hδ₁) (lt_min (half_pos ht₀.1) (half_pos (sub_pos.mpr ht₀.2)))
    let φ : ContDiffBump t₀ := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
    let h : ℝ → ι → ℝ := fun s ↦ (φ s : ℝ) • Pi.single i (g t₀ i)
    have hh_smooth : ContDiff ℝ ∞ h := (φ.contDiff (n := (⊤ : ℕ∞))).smul contDiff_const
    have hh0 : h 0 = 0 := by
      have hd : φ.rOut ≤ dist (0 : ℝ) t₀ := by
        change δ ≤ |0 - t₀|; rw [zero_sub, abs_neg, abs_of_pos ht₀.1]
        linarith [min_le_right (δ₁ / 2) (min (t₀ / 2) ((t_f - t₀) / 2)),
          min_le_left (t₀ / 2) ((t_f - t₀) / 2)]
      simp [h, φ.zero_of_le_dist hd]
    have hhtf : h t_f = 0 := by
      have hd : φ.rOut ≤ dist t_f t₀ := by
        change δ ≤ |t_f - t₀|; rw [abs_of_pos (sub_pos.mpr ht₀.2)]
        linarith [min_le_right (δ₁ / 2) (min (t₀ / 2) ((t_f - t₀) / 2)),
          min_le_right (t₀ / 2) ((t_f - t₀) / 2)]
      simp [h, φ.zero_of_le_dist hd]
    have hdot_eq : ∀ s : ℝ, dotProduct (g s) (h s) = (φ s : ℝ) * (g t₀ i * g s i) := fun s ↦ by
      simp only [h, dotProduct_smul, dotProduct_single, smul_eq_mul]; ring
    have hnonneg : ∀ s ∈ Ioc (0 : ℝ) t_f, 0 ≤ dotProduct (g s) (h s) := fun s _ ↦ by
      rw [hdot_eq]; by_cases hsd : s ∈ Metric.ball t₀ δ
      · exact mul_nonneg φ.nonneg (hball₁ s (Metric.ball_subset_ball
          (by linarith [min_le_left (δ₁ / 2) (min (t₀ / 2) ((t_f - t₀) / 2))]) hsd)).le
      · rw [φ.zero_of_le_dist (not_lt.mp (by simpa [Metric.mem_ball] using hsd)), zero_mul]
    exact (intervalIntegral.integral_pos htf (cDot hg hh_smooth.continuous.continuousOn)
      hnonneg ⟨t₀, Ioo_subset_Icc_self ht₀, by
        rw [hdot_eq]; exact mul_pos (φ.pos_of_mem_ball (Metric.mem_ball_self hδ)) hpos0⟩).ne'
      (hvar h hh_smooth hh0 hhtf)
  intro t ht
  have : (𝓝[Ioo (0 : ℝ) t_f] t).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp ((closure_Ioo htf.ne).symm ▸ ht)
  exact tendsto_nhds_unique ((hg t ht).mono Ioo_subset_Icc_self)
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (hIoo s hs).symm))

private lemma eq_zero_and_boundary_of_smooth_variation {ι : Type*} [Fintype ι]
    {t_f : ℝ} (htf : 0 < t_f) {g : ℝ → ι → ℝ} (hg : ContinuousOn g (Icc 0 t_f)) {b : ι → ℝ} :
    (∀ h : ℝ → ι → ℝ, ContDiff ℝ ∞ h → h 0 = 0 →
      (∫ t in (0 : ℝ)..t_f, dotProduct (g t) (h t)) - dotProduct b (h t_f) = 0) ↔
      (∀ t ∈ Icc 0 t_f, g t = 0) ∧ b = 0 := by
  refine ⟨fun hvar ↦ ?_, fun ⟨hg0, hb0⟩ h _ _ ↦ ?_⟩
  · have hg0 : ∀ t ∈ Icc 0 t_f, g t = 0 :=
      eq_zero_on_Icc_of_smooth_cpt_variation htf hg fun h hh hh0 hhtf ↦ by
        have hv := hvar h hh hh0; rwa [hhtf, dotProduct_zero, sub_zero] at hv
    refine ⟨hg0, ?_⟩
    let h_b : ℝ → ι → ℝ := fun s ↦ (s / t_f) • b
    have hint0 : ∫ t in (0 : ℝ)..t_f, dotProduct (g t) (h_b t) = 0 := by
      trans ∫ _ in (0 : ℝ)..t_f, (0 : ℝ)
      · exact intervalIntegral.integral_congr fun t ht ↦ by
          rw [hg0 t (uIcc_of_le htf.le ▸ ht), zero_dotProduct]
      · exact intervalIntegral.integral_zero
    have hv := hvar h_b ((contDiff_id.div_const t_f).smul contDiff_const) (by simp [h_b])
    rw [hint0, show h_b t_f = b by simp [h_b, div_self htf.ne'], zero_sub, neg_eq_zero] at hv
    exact dotProduct_self_eq_zero.mp hv
  · have hint0 : ∫ t in (0 : ℝ)..t_f, dotProduct (g t) (h t) = 0 := by
      trans ∫ _ in (0 : ℝ)..t_f, (0 : ℝ)
      · exact intervalIntegral.integral_congr fun t ht ↦ by
          rw [hg0 t (uIcc_of_le htf.le ▸ ht), zero_dotProduct]
      · exact intervalIntegral.integral_zero
    rw [hint0, hb0, zero_dotProduct, sub_zero]

/-! ### 1. Boundary Bracket Cancellation Identities -/

section BoundaryCancellation

variable {m κ : Type*} {ρ : κ → Type*}
  [Fintype m] [Fintype κ] [∀ k, Fintype (ρ k)] [DecidableEq κ]

/-- Exact cancellation of the four repeated derivative-tensor boundary brackets in the amplitude
variation of the FRTO Lagrangian, leaving `-⟨M_{1,s}ᵀ a_sa + N_s D_s(a_s) z_sa, h⟩`. -/
theorem spodFrtoAmpBoundaryCancel [∀ k, DecidableEq (ρ k)]
    (V_s W_s : Matrix m (Sigma ρ) ℝ) (a_s : Sigma ρ → ℝ) (z_s : κ → ℝ)
    (a_sa : Sigma ρ → ℝ) (z_sa : κ → ℝ) (h : Sigma ρ → ℝ) :
    let D := spodAmpBlockDiag a_s
    let N := spodN V_s W_s;
    -(dotProduct a_sa
          (spodM1 V_s *ᵥ h + N *ᵥ (spodTensorContractMid spodAmpDerivTensor z_s *ᵥ h)) +
        dotProduct z_sa
          (spodTensorContractMid spodAmpTransposeDerivTensor (Nᵀ *ᵥ a_s) *ᵥ h +
            (Dᵀ * Nᵀ) *ᵥ h +
            spodTensorContractMid spodAmpTransposeDerivTensor (spodM2 W_s *ᵥ (D *ᵥ z_s)) *ᵥ h +
            (Dᵀ * spodM2 W_s) *ᵥ (spodTensorContractMid spodAmpDerivTensor z_s *ᵥ h))) +
      dotProduct a_sa (N *ᵥ (spodTensorContractMid spodAmpDerivTensor z_s *ᵥ h)) +
      dotProduct z_sa (spodTensorContractMid spodAmpTransposeDerivTensor (Nᵀ *ᵥ a_s) *ᵥ h) +
      dotProduct z_sa
        (spodTensorContractMid spodAmpTransposeDerivTensor (spodM2 W_s *ᵥ (D *ᵥ z_s)) *ᵥ h) +
      dotProduct z_sa
        ((Dᵀ * spodM2 W_s) *ᵥ (spodTensorContractMid spodAmpDerivTensor z_s *ᵥ h)) =
    -dotProduct ((spodM1 V_s)ᵀ *ᵥ a_sa + (N * D) *ᵥ z_sa) h := by
  intro D N
  have hcancel :
      -(dotProduct a_sa
            (spodM1 V_s *ᵥ h + N *ᵥ (spodTensorContractMid spodAmpDerivTensor z_s *ᵥ h)) +
          dotProduct z_sa
            (spodTensorContractMid spodAmpTransposeDerivTensor (Nᵀ *ᵥ a_s) *ᵥ h +
              (Dᵀ * Nᵀ) *ᵥ h +
              spodTensorContractMid spodAmpTransposeDerivTensor (spodM2 W_s *ᵥ (D *ᵥ z_s)) *ᵥ h +
              (Dᵀ * spodM2 W_s) *ᵥ (spodTensorContractMid spodAmpDerivTensor z_s *ᵥ h))) +
        dotProduct a_sa (N *ᵥ (spodTensorContractMid spodAmpDerivTensor z_s *ᵥ h)) +
        dotProduct z_sa (spodTensorContractMid spodAmpTransposeDerivTensor (Nᵀ *ᵥ a_s) *ᵥ h) +
        dotProduct z_sa
          (spodTensorContractMid spodAmpTransposeDerivTensor (spodM2 W_s *ᵥ (D *ᵥ z_s)) *ᵥ h) +
        dotProduct z_sa
          ((Dᵀ * spodM2 W_s) *ᵥ (spodTensorContractMid spodAmpDerivTensor z_s *ᵥ h)) =
      -(dotProduct a_sa (spodM1 V_s *ᵥ h) + dotProduct z_sa ((Dᵀ * Nᵀ) *ᵥ h)) := by
    simp only [dotProduct_add]; ring
  rw [hcancel, dot_mulVec_tr, dot_mulVec_tr, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose, ← add_dotProduct]

end BoundaryCancellation

/-! ### 2. Amplitude Variation and First Adjoint Stationarity Equivalence -/

section AmplitudeVariation

/-- State-equation constraint integrand pairing the nonlinear sPOD-Galerkin residual with the
adjoint multipliers `(a_sa, z_sa)` inside `spodFrtoLagrangian`. -/
def spodFrtoConstrVal {m n_c κ : Type*} {ρ : κ → Type*}
    [Fintype m] [Fintype n_c] [Fintype κ] [∀ k, Fintype (ρ k)] [DecidableEq κ]
    (V W : Matrix m (Sigma ρ) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    (u : n_c → ℝ) (a da : Sigma ρ → ℝ) (dz : κ → ℝ) (a_sa : Sigma ρ → ℝ) (z_sa : κ → ℝ) : ℝ :=
  let D := spodAmpBlockDiag a
  dotProduct a_sa (spodM1 V *ᵥ da + (spodN V W * D) *ᵥ dz - spodA1 A V *ᵥ a - Vᵀ *ᵥ (B *ᵥ u)) +
    dotProduct z_sa ((Dᵀ * (spodN V W)ᵀ) *ᵥ da + (Dᵀ * spodM2 W * D) *ᵥ dz -
      (Dᵀ * spodA2 A V W) *ᵥ a - Dᵀ *ᵥ (Wᵀ *ᵥ (B *ᵥ u)))

theorem spodFrtoConstrVal_def {m n_c κ : Type*} {ρ : κ → Type*}
    [Fintype m] [Fintype n_c] [Fintype κ] [∀ k, Fintype (ρ k)] [DecidableEq κ]
    (V W : Matrix m (Sigma ρ) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    (u : n_c → ℝ) (a da : Sigma ρ → ℝ) (dz : κ → ℝ) (a_sa : Sigma ρ → ℝ) (z_sa : κ → ℝ) :
    spodFrtoConstrVal V W A B u a da dz a_sa z_sa =
      let D := spodAmpBlockDiag a
      dotProduct a_sa
          (spodM1 V *ᵥ da + (spodN V W * D) *ᵥ dz - spodA1 A V *ᵥ a - Vᵀ *ᵥ (B *ᵥ u)) +
        dotProduct z_sa ((Dᵀ * (spodN V W)ᵀ) *ᵥ da + (Dᵀ * spodM2 W * D) *ᵥ dz -
          (Dᵀ * spodA2 A V W) *ᵥ a - Dᵀ *ᵥ (Wᵀ *ᵥ (B *ᵥ u))) := by
  rw [spodFrtoConstrVal]

/-- Velocity-variation (`dh`) linear contribution to the amplitude directional derivative of
`spodFrtoConstrVal`. -/
def spodFrtoAmpDhVal {m κ : Type*} {ρ : κ → Type*}
    [Fintype m] [Fintype κ] [∀ k, Fintype (ρ k)] [DecidableEq κ]
    (V W : Matrix m (Sigma ρ) ℝ) (a dh a_sa : Sigma ρ → ℝ) (z_sa : κ → ℝ) : ℝ :=
  dotProduct a_sa (spodM1 V *ᵥ dh) +
    dotProduct z_sa (((spodAmpBlockDiag a)ᵀ * (spodN V W)ᵀ) *ᵥ dh)

theorem spodFrtoAmpDhVal_def {m κ : Type*} {ρ : κ → Type*}
    [Fintype m] [Fintype κ] [∀ k, Fintype (ρ k)] [DecidableEq κ]
    (V W : Matrix m (Sigma ρ) ℝ) (a dh a_sa : Sigma ρ → ℝ) (z_sa : κ → ℝ) :
    spodFrtoAmpDhVal V W a dh a_sa z_sa =
      dotProduct a_sa (spodM1 V *ᵥ dh) +
        dotProduct z_sa (((spodAmpBlockDiag a)ᵀ * (spodN V W)ᵀ) *ᵥ dh) := by
  rw [spodFrtoAmpDhVal]

/-- Zero-order (`h`) linear contribution to the amplitude directional derivative of
`spodFrtoConstrVal`. -/
def spodFrtoAmpNoDhVal {m n_c κ : Type*} {ρ : κ → Type*}
    [Fintype m] [Fintype n_c] [Fintype κ] [∀ k, Fintype (ρ k)] [DecidableEq κ]
    (V W : Matrix m (Sigma ρ) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    (u : n_c → ℝ) (a da h : Sigma ρ → ℝ) (dz : κ → ℝ) (a_sa : Sigma ρ → ℝ) (z_sa : κ → ℝ) : ℝ :=
  let D := spodAmpBlockDiag a; let Dh := spodAmpBlockDiag h
  dotProduct a_sa ((spodN V W * Dh) *ᵥ dz - spodA1 A V *ᵥ h) +
    dotProduct z_sa ((Dhᵀ * (spodN V W)ᵀ) *ᵥ da + (Dhᵀ * spodM2 W * D) *ᵥ dz +
      (Dᵀ * spodM2 W * Dh) *ᵥ dz - (Dhᵀ * spodA2 A V W) *ᵥ a - (Dᵀ * spodA2 A V W) *ᵥ h -
      Dhᵀ *ᵥ (Wᵀ *ᵥ (B *ᵥ u)))

theorem spodFrtoAmpNoDhVal_def {m n_c κ : Type*} {ρ : κ → Type*}
    [Fintype m] [Fintype n_c] [Fintype κ] [∀ k, Fintype (ρ k)] [DecidableEq κ]
    (V W : Matrix m (Sigma ρ) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    (u : n_c → ℝ) (a da h : Sigma ρ → ℝ) (dz : κ → ℝ) (a_sa : Sigma ρ → ℝ) (z_sa : κ → ℝ) :
    spodFrtoAmpNoDhVal V W A B u a da h dz a_sa z_sa =
      let D := spodAmpBlockDiag a; let Dh := spodAmpBlockDiag h
      dotProduct a_sa ((spodN V W * Dh) *ᵥ dz - spodA1 A V *ᵥ h) +
        dotProduct z_sa ((Dhᵀ * (spodN V W)ᵀ) *ᵥ da + (Dhᵀ * spodM2 W * D) *ᵥ dz +
          (Dᵀ * spodM2 W * Dh) *ᵥ dz - (Dhᵀ * spodA2 A V W) *ᵥ a - (Dᵀ * spodA2 A V W) *ᵥ h -
          Dhᵀ *ᵥ (Wᵀ *ᵥ (B *ᵥ u))) := by
  rw [spodFrtoAmpNoDhVal]

/-- Continuity of `spodFrtoConstrVal` on any topological domain `s` given `ContinuousOn` inputs. -/
theorem continuousOn_spodFrtoConstrVal {Tsp m n_c κ : Type*} {ρ : κ → Type*}
    [TopologicalSpace Tsp] [Fintype m] [Fintype n_c] [Fintype κ] [∀ k, Fintype (ρ k)]
    [DecidableEq κ] {V W : Tsp → Matrix m (Sigma ρ) ℝ} (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    {u : Tsp → n_c → ℝ} {a da : Tsp → Sigma ρ → ℝ} {dz : Tsp → κ → ℝ}
    {a_sa : Tsp → Sigma ρ → ℝ} {z_sa : Tsp → κ → ℝ} {s : Set Tsp}
    (hV : ContinuousOn V s) (hW : ContinuousOn W s) (hu : ContinuousOn u s)
    (ha : ContinuousOn a s) (hda : ContinuousOn da s) (hdz : ContinuousOn dz s)
    (hasa : ContinuousOn a_sa s) (hzsa : ContinuousOn z_sa s) :
    ContinuousOn (fun p ↦
      spodFrtoConstrVal (V p) (W p) A B (u p) (a p) (da p) (dz p) (a_sa p) (z_sa p)) s := by
  have hD := cAmpDiag ha; have hBu := cMulVec (continuousOn_const (c := B)) hu
  have hN : ContinuousOn (fun p ↦ spodN (V p) (W p)) s := by
    simp only [spodN_def]; exact cMatMul (cMatTr hV) hW
  have hM1 : ContinuousOn (fun p ↦ spodM1 (V p)) s := by
    simp only [spodM1_def]; exact cMatMul (cMatTr hV) hV
  have hM2 : ContinuousOn (fun p ↦ spodM2 (W p)) s := by
    simp only [spodM2_def]; exact cMatMul (cMatTr hW) hW
  have hA1 : ContinuousOn (fun p ↦ spodA1 A (V p)) s := by
    simp only [spodA1_def]; exact cMatMul (cMatMul (cMatTr hV) (continuousOn_const (c := A))) hV
  have hA2 : ContinuousOn (fun p ↦ spodA2 A (V p) (W p)) s := by
    simp only [spodA2_def]; exact cMatMul (cMatMul (cMatTr hW) (continuousOn_const (c := A))) hV
  simp only [spodFrtoConstrVal_def]
  exact (cDot hasa ((((cMulVec hM1 hda).add (cMulVec (cMatMul hN hD) hdz)).sub
    (cMulVec hA1 ha)).sub (cMulVec (cMatTr hV) hBu))).add
    (cDot hzsa ((((cMulVec (cMatMul (cMatTr hD) (cMatTr hN)) hda).add
      (cMulVec (cMatMul (cMatMul (cMatTr hD) hM2) hD) hdz)).sub
      (cMulVec (cMatMul (cMatTr hD) hA2) ha)).sub
      (cMulVec (cMatTr hD) (cMulVec (cMatTr hW) hBu))))

/-- Continuity of `spodFrtoAmpDhVal` on any topological domain `s` given `ContinuousOn` inputs. -/
theorem continuousOn_spodFrtoAmpDhVal {Tsp m κ : Type*} {ρ : κ → Type*}
    [TopologicalSpace Tsp] [Fintype m] [Fintype κ] [∀ k, Fintype (ρ k)] [DecidableEq κ]
    {V W : Tsp → Matrix m (Sigma ρ) ℝ} {a dh a_sa : Tsp → Sigma ρ → ℝ} {z_sa : Tsp → κ → ℝ}
    {s : Set Tsp} (hV : ContinuousOn V s) (hW : ContinuousOn W s) (ha : ContinuousOn a s)
    (hdh : ContinuousOn dh s) (hasa : ContinuousOn a_sa s) (hzsa : ContinuousOn z_sa s) :
    ContinuousOn
      (fun p ↦ spodFrtoAmpDhVal (V p) (W p) (a p) (dh p) (a_sa p) (z_sa p)) s := by
  have hM1 : ContinuousOn (fun p ↦ spodM1 (V p)) s := by
    simp only [spodM1_def]; exact cMatMul (cMatTr hV) hV
  have hN : ContinuousOn (fun p ↦ spodN (V p) (W p)) s := by
    simp only [spodN_def]; exact cMatMul (cMatTr hV) hW
  simp only [spodFrtoAmpDhVal_def]
  exact (cDot hasa (cMulVec hM1 hdh)).add
    (cDot hzsa (cMulVec (cMatMul (cMatTr (cAmpDiag ha)) (cMatTr hN)) hdh))

/-- Continuity of `spodFrtoAmpNoDhVal` on any topological domain `s` given `ContinuousOn`
inputs. -/
theorem continuousOn_spodFrtoAmpNoDhVal {Tsp m n_c κ : Type*} {ρ : κ → Type*}
    [TopologicalSpace Tsp] [Fintype m] [Fintype n_c] [Fintype κ] [∀ k, Fintype (ρ k)]
    [DecidableEq κ] {V W : Tsp → Matrix m (Sigma ρ) ℝ} (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    {u : Tsp → n_c → ℝ} {a da h : Tsp → Sigma ρ → ℝ} {dz : Tsp → κ → ℝ}
    {a_sa : Tsp → Sigma ρ → ℝ} {z_sa : Tsp → κ → ℝ} {s : Set Tsp}
    (hV : ContinuousOn V s) (hW : ContinuousOn W s) (hu : ContinuousOn u s)
    (ha : ContinuousOn a s) (hda : ContinuousOn da s) (hh : ContinuousOn h s)
    (hdz : ContinuousOn dz s) (hasa : ContinuousOn a_sa s) (hzsa : ContinuousOn z_sa s) :
    ContinuousOn (fun p ↦
      spodFrtoAmpNoDhVal (V p) (W p) A B (u p) (a p) (da p) (h p) (dz p) (a_sa p) (z_sa p)) s := by
  have hD := cAmpDiag ha; have hDh := cAmpDiag hh
  have hM2 : ContinuousOn (fun p ↦ spodM2 (W p)) s := by
    simp only [spodM2_def]; exact cMatMul (cMatTr hW) hW
  have hN : ContinuousOn (fun p ↦ spodN (V p) (W p)) s := by
    simp only [spodN_def]; exact cMatMul (cMatTr hV) hW
  have hA1 : ContinuousOn (fun p ↦ spodA1 A (V p)) s := by
    simp only [spodA1_def]; exact cMatMul (cMatMul (cMatTr hV) (continuousOn_const (c := A))) hV
  have hA2 : ContinuousOn (fun p ↦ spodA2 A (V p) (W p)) s := by
    simp only [spodA2_def]; exact cMatMul (cMatMul (cMatTr hW) (continuousOn_const (c := A))) hV
  simp only [spodFrtoAmpNoDhVal_def]
  exact (cDot hasa ((cMulVec (cMatMul hN hDh) hdz).sub (cMulVec hA1 hh))).add
    (cDot hzsa ((((((cMulVec (cMatMul (cMatTr hDh) (cMatTr hN)) hda).add
      (cMulVec (cMatMul (cMatMul (cMatTr hDh) hM2) hD) hdz)).add
      (cMulVec (cMatMul (cMatMul (cMatTr hD) hM2) hDh) hdz)).sub
      (cMulVec (cMatMul (cMatTr hDh) hA2) ha)).sub
      (cMulVec (cMatMul (cMatTr hD) hA2) hh)).sub
      (cMulVec (cMatTr hDh) (cMulVec (cMatTr hW) (cMulVec (continuousOn_const (c := B)) hu)))))

private lemma amp_constr_quad_expand {m n_c r κ : Type*} [Fintype m] [Fintype n_c] [Fintype r]
    [Fintype κ] (M1 N M2 A1 A2 : Matrix r r ℝ) (V W : Matrix m r ℝ) (B : Matrix m n_c ℝ)
    (D Dh : Matrix r κ ℝ) (a da h dh a_sa : r → ℝ) (dz z_sa : κ → ℝ) (u : n_c → ℝ) (ε : ℝ) :
    let Dε := D + ε • Dh
    dotProduct a_sa (M1 *ᵥ (da + ε • dh) + (N * Dε) *ᵥ dz - A1 *ᵥ (a + ε • h) - Vᵀ *ᵥ (B *ᵥ u)) +
      dotProduct z_sa ((Dεᵀ * Nᵀ) *ᵥ (da + ε • dh) + (Dεᵀ * M2 * Dε) *ᵥ dz -
        (Dεᵀ * A2) *ᵥ (a + ε • h) - Dεᵀ *ᵥ (Wᵀ *ᵥ (B *ᵥ u))) =
    (dotProduct a_sa (M1 *ᵥ da + (N * D) *ᵥ dz - A1 *ᵥ a - Vᵀ *ᵥ (B *ᵥ u)) +
        dotProduct z_sa
          ((Dᵀ * Nᵀ) *ᵥ da + (Dᵀ * M2 * D) *ᵥ dz - (Dᵀ * A2) *ᵥ a - Dᵀ *ᵥ (Wᵀ *ᵥ (B *ᵥ u)))) +
      ε * ((dotProduct a_sa (M1 *ᵥ dh) + dotProduct z_sa ((Dᵀ * Nᵀ) *ᵥ dh)) +
        (dotProduct a_sa ((N * Dh) *ᵥ dz - A1 *ᵥ h) +
          dotProduct z_sa ((Dhᵀ * Nᵀ) *ᵥ da + (Dhᵀ * M2 * D) *ᵥ dz + (Dᵀ * M2 * Dh) *ᵥ dz -
            (Dhᵀ * A2) *ᵥ a - (Dᵀ * A2) *ᵥ h - Dhᵀ *ᵥ (Wᵀ *ᵥ (B *ᵥ u))))) +
      ε ^ 2 * (dotProduct z_sa ((Dhᵀ * Nᵀ) *ᵥ dh + (Dhᵀ * M2 * Dh) *ᵥ dz - (Dhᵀ * A2) *ᵥ h)) := by
  intro Dε
  simp only [Dε, Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_smul, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring

variable {m n_c p κ : Type*} {ρ : κ → Type*}
  [Fintype m] [Fintype n_c] [Fintype p] [Fintype κ] [∀ k, Fintype (ρ k)] [DecidableEq κ]

private lemma continuousOn_spodFrtoAdjoint1Lhs [∀ k, DecidableEq (ρ k)]
    (C : Matrix p m ℝ) (T_bar dT_bar ddT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    {q_d : ℝ → m → ℝ} {u : ℝ → n_c → ℝ} {a_s da_s : ℝ → Sigma ρ → ℝ} {z_s dz_s : ℝ → κ → ℝ}
    {a_sa da_sa : ℝ → Sigma ρ → ℝ} {z_sa dz_sa : ℝ → κ → ℝ} {s : Set ℝ}
    (hT_c : ∀ k x y, Continuous (fun z ↦ T_bar k z x y))
    (hdT_c : ∀ k x y, Continuous (fun z ↦ dT_bar k z x y))
    (hddT_c : ∀ k x y, Continuous (fun z ↦ ddT_bar k z x y))
    (hqd_c : ContinuousOn q_d s) (hu_c : ContinuousOn u s) (ha_c : ContinuousOn a_s s)
    (hda_c : ContinuousOn da_s s) (hz_c : ContinuousOn z_s s) (hdz_c : ContinuousOn dz_s s)
    (hasa_c : ContinuousOn a_sa s) (hdasa_c : ContinuousOn da_sa s)
    (hzsa_c : ContinuousOn z_sa s) (hdzsa_c : ContinuousOn dz_sa s) :
    ContinuousOn (fun t ↦ spodFrtoAdjoint1Lhs C T_bar dT_bar ddT_bar U A B
      (q_d t) (u t) (a_s t) (da_s t) (z_s t) (dz_s t) (a_sa t) (da_sa t) (z_sa t) (dz_sa t)) s := by
  have hVc := cSpodBasis T_bar U hT_c hz_c
  have hWc : ContinuousOn (fun t ↦ spodDerivBasisMatrix dT_bar U (z_s t)) s := by
    simpa only [spodDerivBasisMatrix_def, spodBasisMatrix_def] using cSpodBasis dT_bar U hdT_c hz_c
  have hXc : ContinuousOn (fun t ↦ spodSecondDerivBasisMatrix ddT_bar U (z_s t)) s := by
    simpa only [spodSecondDerivBasisMatrix_def, spodBasisMatrix_def] using
      cSpodBasis ddT_bar U hddT_c hz_c
  have hDc := cAmpDiag ha_c
  have hM1c : ContinuousOn (fun t ↦ spodM1 (spodBasisMatrix T_bar U (z_s t))) s := by
    simp only [spodM1_def]; exact cMatMul (cMatTr hVc) hVc
  have hM2c : ContinuousOn (fun t ↦ spodM2 (spodDerivBasisMatrix dT_bar U (z_s t))) s := by
    simp only [spodM2_def]; exact cMatMul (cMatTr hWc) hWc
  have hNc : ContinuousOn (fun t ↦ spodN (spodBasisMatrix T_bar U (z_s t))
      (spodDerivBasisMatrix dT_bar U (z_s t))) s := by
    simp only [spodN_def]; exact cMatMul (cMatTr hVc) hWc
  have hA1c : ContinuousOn (fun t ↦ spodA1 A (spodBasisMatrix T_bar U (z_s t))) s := by
    simp only [spodA1_def]; exact cMatMul (cMatMul (cMatTr hVc) (continuousOn_const (c := A))) hVc
  have hA2c : ContinuousOn (fun t ↦ spodA2 A (spodBasisMatrix T_bar U (z_s t))
      (spodDerivBasisMatrix dT_bar U (z_s t))) s := by
    simp only [spodA2_def]; exact cMatMul (cMatMul (cMatTr hWc) (continuousOn_const (c := A))) hVc
  have hM1' : ContinuousOn (fun t ↦ spodTensorContractParam (spodM1DerivTensor
      (spodBasisMatrix T_bar U (z_s t)) (spodDerivBasisMatrix dT_bar U (z_s t))) (dz_s t)) s := by
    simp only [spodM1DerivTensor_def]; exact cContractParam (cBilinEntry hVc hWc hVc hWc) hdz_c
  have hNt' : ContinuousOn (fun t ↦ spodTensorContractParam (spodNTransposeDerivTensor
      (spodBasisMatrix T_bar U (z_s t)) (spodDerivBasisMatrix dT_bar U (z_s t))
      (spodSecondDerivBasisMatrix ddT_bar U (z_s t))) (dz_s t)) s := by
    simp only [spodNTransposeDerivTensor_def]
    exact cContractParam (cBilinEntry hWc hXc hVc hWc) hdz_c
  have hD'_mid : ContinuousOn
      (fun t ↦ spodTensorContractMid (spodAmpDerivTensor (ρ := ρ)) (dz_s t)) s :=
    cContractMid (fun i j k ↦ continuousOn_const (c := spodAmpDerivTensor i j k)) hdz_c
  have hDt'_da : ContinuousOn
      (fun t ↦ spodTensorContractParam (spodAmpTransposeDerivTensor (ρ := ρ)) (da_s t)) s := by
    simpa only [spodTensorContractParam_spodAmpTransposeDerivTensor] using cMatTr (cAmpDiag hda_c)
  have hE11 : ContinuousOn (fun t ↦ spodFrtoE11 (spodBasisMatrix T_bar U (z_s t))
      (spodDerivBasisMatrix dT_bar U (z_s t)) A (dz_s t)) s := by
    simp only [spodFrtoE11_def]; exact (hM1'.sub (cMatMul hNc hD'_mid)).add hA1c
  have hE12 : ContinuousOn (fun t ↦ spodFrtoE12 (spodBasisMatrix T_bar U (z_s t))
      (spodDerivBasisMatrix dT_bar U (z_s t)) (spodSecondDerivBasisMatrix ddT_bar U (z_s t))
      A B (u t) (a_s t) (da_s t) (dz_s t)) s := by
    simp only [spodFrtoE12_def, spodTensorContractMid_spodAmpTransposeDerivTensor]
    exact (((((((cMatMul hDt'_da (cMatTr hNc)).add (cMatMul (cMatTr hDc) hNt')).sub
      (cMatTr (cAmpDiag (cMulVec (cMatTr hNc) hda_c)))).sub
      (cMatTr (cAmpDiag (cMulVec hM2c (cMulVec hDc hdz_c))))).sub
      (cMatMul (cMatMul (cMatTr hDc) hM2c) hD'_mid)).add
      (cMatTr (cAmpDiag (cMulVec hA2c ha_c)))).add (cMatMul (cMatTr hDc) hA2c)).add
      (cMatTr (cAmpDiag (cMulVec (cMatTr hWc) (cMulVec (continuousOn_const (c := B)) hu_c))))
  have hTrack : ContinuousOn (fun t ↦ (spodBasisMatrix T_bar U (z_s t))ᵀ *ᵥ
      (Cᵀ *ᵥ (C *ᵥ (spodLift (spodBasisMatrix T_bar U (z_s t)) (a_s t) - q_d t)))) s := by
    simp only [spodLift_def]
    exact cMulVec (cMatTr hVc) (cMulVec (continuousOn_const (c := Cᵀ))
      (cMulVec (continuousOn_const (c := C)) ((cMulVec hVc ha_c).sub hqd_c)))
  simp only [spodFrtoAdjoint1Lhs_def]
  exact ((((cMulVec (cMatTr hM1c) hdasa_c).add (cMulVec (cMatMul hNc hDc) hdzsa_c)).add
    (cMulVec (cMatTr hE11) hasa_c)).add (cMulVec (cMatTr hE12) hzsa_c)).add hTrack

/-- Amplitude-variation integration-by-parts identity pairing the tracking-error residual
with the `dh`-linear and `h`-linear amplitude variations of the FRTO Lagrangian constraint
against the first adjoint operator `spodFrtoAdjoint1Lhs` and terminal boundary bracket. -/
theorem spodFrto_amp_ibp_eq [∀ k, DecidableEq (ρ k)]
    (C : Matrix p m ℝ) (T_bar dT_bar ddT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    (q_d : ℝ → m → ℝ) {t_f : ℝ} (htf : 0 ≤ t_f)
    {a da h dh : ℝ → Sigma ρ → ℝ} {z dz : ℝ → κ → ℝ} {u : ℝ → n_c → ℝ}
    {a_sa da_sa : ℝ → Sigma ρ → ℝ} {z_sa dz_sa : ℝ → κ → ℝ}
    (hT : ∀ k z x y, HasDerivAt (fun ξ ↦ T_bar k ξ x y) (dT_bar k z x y) z)
    (hdT : ∀ k z x y, HasDerivAt (fun ξ ↦ dT_bar k ξ x y) (ddT_bar k z x y) z)
    (hT_c : ∀ k x y, Continuous (fun z ↦ T_bar k z x y))
    (hdT_c : ∀ k x y, Continuous (fun z ↦ dT_bar k z x y))
    (hddT_c : ∀ k x y, Continuous (fun z ↦ ddT_bar k z x y))
    (hqd_c : ContinuousOn q_d (Icc 0 t_f)) (hu_c : ContinuousOn u (Icc 0 t_f))
    (ha_c : ContinuousOn a (Icc 0 t_f)) (hda_c : ContinuousOn da (Icc 0 t_f))
    (hh_c : ContinuousOn h (Icc 0 t_f)) (hdh_c : ContinuousOn dh (Icc 0 t_f))
    (hz_c : ContinuousOn z (Icc 0 t_f)) (hdz_c : ContinuousOn dz (Icc 0 t_f))
    (hasa_c : ContinuousOn a_sa (Icc 0 t_f)) (hdasa_c : ContinuousOn da_sa (Icc 0 t_f))
    (hzsa_c : ContinuousOn z_sa (Icc 0 t_f)) (hdzsa_c : ContinuousOn dz_sa (Icc 0 t_f))
    (ha : ∀ t ∈ Icc 0 t_f, HasDerivAt a (da t) t) (hh : ∀ t ∈ Icc 0 t_f, HasDerivAt h (dh t) t)
    (hz : ∀ t ∈ Icc 0 t_f, HasDerivAt z (dz t) t)
    (hasa : ∀ t ∈ Icc 0 t_f, HasDerivAt a_sa (da_sa t) t)
    (hzsa : ∀ t ∈ Icc 0 t_f, HasDerivAt z_sa (dz_sa t) t) :
    (∫ t in (0 : ℝ)..t_f, dotProduct (C *ᵥ (spodLift (spodBasisMatrix T_bar U (z t)) (a t) - q_d t))
        (C *ᵥ (spodBasisMatrix T_bar U (z t) *ᵥ h t))) -
      ((∫ t in (0 : ℝ)..t_f, spodFrtoAmpDhVal (spodBasisMatrix T_bar U (z t))
          (spodDerivBasisMatrix dT_bar U (z t)) (a t) (dh t) (a_sa t) (z_sa t)) +
        ∫ t in (0 : ℝ)..t_f, spodFrtoAmpNoDhVal (spodBasisMatrix T_bar U (z t))
          (spodDerivBasisMatrix dT_bar U (z t)) A B (u t) (a t) (da t) (h t) (dz t)
          (a_sa t) (z_sa t)) =
      (∫ t in (0 : ℝ)..t_f, dotProduct (spodFrtoAdjoint1Lhs C T_bar dT_bar ddT_bar U A B (q_d t)
          (u t) (a t) (da t) (z t) (dz t) (a_sa t) (da_sa t) (z_sa t) (dz_sa t)) (h t)) -
        (dotProduct ((spodM1 (spodBasisMatrix T_bar U (z t_f)))ᵀ *ᵥ a_sa t_f +
            (spodN (spodBasisMatrix T_bar U (z t_f)) (spodDerivBasisMatrix dT_bar U (z t_f)) *
              spodAmpBlockDiag (a t_f)) *ᵥ z_sa t_f) (h t_f) -
         dotProduct ((spodM1 (spodBasisMatrix T_bar U (z 0)))ᵀ *ᵥ a_sa 0 +
            (spodN (spodBasisMatrix T_bar U (z 0)) (spodDerivBasisMatrix dT_bar U (z 0)) *
              spodAmpBlockDiag (a 0)) *ᵥ z_sa 0) (h 0)) := by
  have hVc := cSpodBasis T_bar U hT_c hz_c
  have hWc : ContinuousOn (fun t ↦ spodDerivBasisMatrix dT_bar U (z t)) (Icc 0 t_f) := by
    simpa only [spodDerivBasisMatrix_def, spodBasisMatrix_def] using cSpodBasis dT_bar U hdT_c hz_c
  have hXc : ContinuousOn (fun t ↦ spodSecondDerivBasisMatrix ddT_bar U (z t)) (Icc 0 t_f) := by
    simpa only [spodSecondDerivBasisMatrix_def, spodBasisMatrix_def] using
      cSpodBasis ddT_bar U hddT_c hz_c
  let e₀ := fun t ↦ C *ᵥ (spodLift (spodBasisMatrix T_bar U (z t)) (a t) - q_d t)
  let e₁ := fun t ↦ C *ᵥ (spodBasisMatrix T_bar U (z t) *ᵥ h t)
  have he₀_c : ContinuousOn e₀ (Icc 0 t_f) := by
    dsimp only [e₀]; simp only [spodLift_def]
    exact cMulVec (continuousOn_const (c := C)) ((cMulVec hVc ha_c).sub hqd_c)
  have he_i : IntervalIntegrable (fun t ↦ dotProduct (e₀ t) (e₁ t)) volume 0 t_f :=
    (cDot he₀_c (cMulVec (continuousOn_const (c := C))
      (cMulVec hVc hh_c))).intervalIntegrable_of_Icc (μ := volume) htf
  have hc_dh_i :=
    (continuousOn_spodFrtoAmpDhVal hVc hWc ha_c hdh_c hasa_c hzsa_c).intervalIntegrable_of_Icc
      (μ := volume) htf
  have hc_nodh_i := (continuousOn_spodFrtoAmpNoDhVal A B hVc hWc hu_c ha_c hda_c hh_c hdz_c hasa_c
    hzsa_c).intervalIntegrable_of_Icc (μ := volume) htf
  let ibp_val : ℝ → ℝ := fun t ↦
    let V := spodBasisMatrix T_bar U (z t); let W := spodDerivBasisMatrix dT_bar U (z t)
    let X := spodSecondDerivBasisMatrix ddT_bar U (z t); let D := spodAmpBlockDiag (a t)
    dotProduct (da_sa t) (spodM1 V *ᵥ h t) +
      dotProduct (a_sa t) (spodTensorContractParam (spodM1DerivTensor V W) (dz t) *ᵥ h t) +
      dotProduct (dz_sa t) ((Dᵀ * (spodN V W)ᵀ) *ᵥ h t) +
      dotProduct (z_sa t)
        ((spodTensorContractParam spodAmpTransposeDerivTensor (da t) * (spodN V W)ᵀ) *ᵥ h t) +
      dotProduct (z_sa t)
        ((Dᵀ * spodTensorContractParam (spodNTransposeDerivTensor V W X) (dz t)) *ᵥ h t)
  have hc_ibp_i : IntervalIntegrable ibp_val volume 0 t_f := by
    have hM1 : ContinuousOn (fun t ↦ spodM1 (spodBasisMatrix T_bar U (z t))) (Icc 0 t_f) := by
      simp only [spodM1_def]; exact cMatMul (cMatTr hVc) hVc
    have hN : ContinuousOn (fun t ↦ spodN (spodBasisMatrix T_bar U (z t))
        (spodDerivBasisMatrix dT_bar U (z t))) (Icc 0 t_f) := by
      simp only [spodN_def]; exact cMatMul (cMatTr hVc) hWc
    have hM1' : ContinuousOn (fun t ↦ spodTensorContractParam (spodM1DerivTensor
        (spodBasisMatrix T_bar U (z t)) (spodDerivBasisMatrix dT_bar U (z t))) (dz t))
        (Icc 0 t_f) := by
      simp only [spodM1DerivTensor_def]; exact cContractParam (cBilinEntry hVc hWc hVc hWc) hdz_c
    have hNt' : ContinuousOn (fun t ↦ spodTensorContractParam (spodNTransposeDerivTensor
        (spodBasisMatrix T_bar U (z t)) (spodDerivBasisMatrix dT_bar U (z t))
        (spodSecondDerivBasisMatrix ddT_bar U (z t))) (dz t)) (Icc 0 t_f) := by
      simp only [spodNTransposeDerivTensor_def]
      exact cContractParam (cBilinEntry hWc hXc hVc hWc) hdz_c
    have hDt' : ContinuousOn
        (fun t ↦ spodTensorContractParam (spodAmpTransposeDerivTensor (ρ := ρ)) (da t))
        (Icc 0 t_f) := by
      simpa only [spodTensorContractParam_spodAmpTransposeDerivTensor] using cMatTr (cAmpDiag hda_c)
    exact (((((cDot hdasa_c (cMulVec hM1 hh_c)).add (cDot hasa_c (cMulVec hM1' hh_c))).add
      (cDot hdzsa_c (cMulVec (cMatMul (cMatTr (cAmpDiag ha_c)) (cMatTr hN)) hh_c))).add
      (cDot hzsa_c (cMulVec (cMatMul hDt' (cMatTr hN)) hh_c))).add
      (cDot hzsa_c (cMulVec (cMatMul (cMatTr (cAmpDiag ha_c)) hNt')
        hh_c))).intervalIntegrable_of_Icc (μ := volume) htf
  let B_amp := fun t ↦
    dotProduct (a_sa t) (spodM1 (spodBasisMatrix T_bar U (z t)) *ᵥ h t) +
      dotProduct (z_sa t) (((spodAmpBlockDiag (a t))ᵀ *
        (spodN (spodBasisMatrix T_bar U (z t))
          (spodDerivBasisMatrix dT_bar U (z t)))ᵀ) *ᵥ h t)
  have hB_deriv : ∀ t ∈ uIcc 0 t_f, HasDerivAt B_amp (ibp_val t + spodFrtoAmpDhVal
      (spodBasisMatrix T_bar U (z t)) (spodDerivBasisMatrix dT_bar U (z t))
      (a t) (dh t) (a_sa t) (z_sa t)) t := fun t ht ↦ by
    have ht' : t ∈ Icc 0 t_f := uIcc_of_le htf ▸ ht
    have hM1h := hasDerivAt_dynBilin
      (hasDerivAt_spodM1_mulVec T_bar dT_bar U (hz t ht') (fun k ↦ hT k (z t k))) (hh t ht')
    have hNth := hasDerivAt_dynBilin (hasDerivAt_spodN_transpose_mulVec T_bar dT_bar ddT_bar U
      (hz t ht') (fun k ↦ hT k (z t k)) (fun k ↦ hdT k (z t k))) (hh t ht')
    have hDt_mv : ∀ v₀ : Sigma ρ → ℝ, HasDerivAt (fun s ↦ (spodAmpBlockDiag (a s))ᵀ *ᵥ v₀)
        (spodTensorContractParam spodAmpTransposeDerivTensor (da t) *ᵥ v₀) t := fun v₀ ↦ by
      rw [spodTensorContractParam_spodAmpTransposeDerivTensor]
      exact hasDerivAt_transpose_spodAmpBlockDiag_mulVec (ha t ht') v₀
    have hfn : B_amp = fun s ↦
        dotProduct (a_sa s) (spodM1 (spodBasisMatrix T_bar U (z s)) *ᵥ h s) +
          dotProduct (z_sa s) ((spodAmpBlockDiag (a s))ᵀ *ᵥ
            ((spodN (spodBasisMatrix T_bar U (z s))
              (spodDerivBasisMatrix dT_bar U (z s)))ᵀ *ᵥ h s)) := by
      ext s; simp only [B_amp, Matrix.mulVec_mulVec]
    rw [hfn]
    refine ((hasDerivAt_dotProduct (hasa t ht') hM1h).add
      (hasDerivAt_dotProduct (hzsa t ht') (hasDerivAt_dynBilin hDt_mv hNth))).congr_deriv ?_
    dsimp only [ibp_val]; rw [spodFrtoAmpDhVal_def]
    simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, dotProduct_add]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hB_deriv (hc_ibp_i.add hc_dh_i)
  rw [intervalIntegral.integral_add hc_ibp_i hc_dh_i] at hftc
  have hbnd : ∀ t : ℝ, B_amp t =
      dotProduct ((spodM1 (spodBasisMatrix T_bar U (z t)))ᵀ *ᵥ a_sa t +
        (spodN (spodBasisMatrix T_bar U (z t)) (spodDerivBasisMatrix dT_bar U (z t)) *
          spodAmpBlockDiag (a t)) *ᵥ z_sa t) (h t) := fun t ↦ by
    simp only [B_amp, dot_mulVec_tr, Matrix.transpose_mul, Matrix.transpose_transpose,
      add_dotProduct]
  have hpomb : ∫ t in (0 : ℝ)..t_f, (dotProduct (e₀ t) (e₁ t) + ibp_val t -
      spodFrtoAmpNoDhVal (spodBasisMatrix T_bar U (z t)) (spodDerivBasisMatrix dT_bar U (z t))
        A B (u t) (a t) (da t) (h t) (dz t) (a_sa t) (z_sa t)) =
      ∫ t in (0 : ℝ)..t_f, dotProduct (spodFrtoAdjoint1Lhs C T_bar dT_bar ddT_bar U A B (q_d t)
        (u t) (a t) (da t) (z t) (dz t) (a_sa t) (da_sa t) (z_sa t) (dz_sa t)) (h t) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [e₀, e₁, ibp_val]
    rw [spodFrtoAmpNoDhVal_def, spodFrtoAdjoint1Lhs_def]
    simp only [add_dotProduct, ← dot_mulVec_tr]
    have hdz_tr : dotProduct (dz_sa t) (((spodAmpBlockDiag (a t))ᵀ *
          (spodN (spodBasisMatrix T_bar U (z t))
            (spodDerivBasisMatrix dT_bar U (z t)))ᵀ) *ᵥ h t) =
        dotProduct ((spodN (spodBasisMatrix T_bar U (z t)) (spodDerivBasisMatrix dT_bar U (z t)) *
          spodAmpBlockDiag (a t)) *ᵥ dz_sa t) (h t) := by
      rw [dot_mulVec_tr, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_transpose]
    rw [hdz_tr, dot_mulVec_tr C, dot_mulVec_tr (spodBasisMatrix T_bar U (z t)),
      spodFrtoE11_def, spodFrtoE12_def]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
      spodTensorContractMid_spodAmpDerivTensor_mulVec,
      spodTensorContractMid_spodAmpTransposeDerivTensor_mulVec, dotProduct_add, dotProduct_sub]
    ring
  rw [← hpomb, ← hbnd t_f, ← hbnd 0, intervalIntegral.integral_sub (he_i.add hc_ibp_i) hc_nodh_i,
    intervalIntegral.integral_add he_i hc_ibp_i]
  linarith [hftc]

private lemma hasDerivAt_integral_quad {t_f : ℝ} {f₀ f₁ f₂ : ℝ → ℝ}
    (h₀ : IntervalIntegrable f₀ volume 0 t_f)
    (h₁ : IntervalIntegrable f₁ volume 0 t_f)
    (h₂ : IntervalIntegrable f₂ volume 0 t_f) :
    HasDerivAt (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..t_f, (f₀ t + ε * f₁ t + ε ^ 2 * f₂ t))
      (∫ t in (0 : ℝ)..t_f, f₁ t) 0 := by
  have hfn : (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..t_f, (f₀ t + ε * f₁ t + ε ^ 2 * f₂ t)) =
      fun ε : ℝ ↦ (∫ t in (0 : ℝ)..t_f, f₀ t) + ε * (∫ t in (0 : ℝ)..t_f, f₁ t) +
        ε ^ 2 * (∫ t in (0 : ℝ)..t_f, f₂ t) := by
    ext ε
    rw [intervalIntegral.integral_add (h₀.add (h₁.const_mul ε)) (h₂.const_mul (ε ^ 2)),
      intervalIntegral.integral_add h₀ (h₁.const_mul ε),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hfn]
  have hd0 := hasDerivAt_const (0 : ℝ) (∫ t in (0 : ℝ)..t_f, f₀ t)
  have hd1 := (hasDerivAt_id (0 : ℝ)).mul_const (∫ t in (0 : ℝ)..t_f, f₁ t)
  have hd2 := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (∫ t in (0 : ℝ)..t_f, f₂ t))
  exact ((hd0.add hd1).add hd2).congr_deriv (by ring)

/-- Directional derivative of `spodFrtoLagrangian` with respect to amplitude variations
`(a_s + ε • h, da_s + ε • dh)` at `ε = 0`. -/
theorem hasDerivAt_spodFrtoLagrangian_amp [∀ k, DecidableEq (ρ k)]
    (C : Matrix p m ℝ) (T_bar dT_bar ddT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    (q_d : ℝ → m → ℝ) (μ : ℝ) {t_f : ℝ} (htf : 0 ≤ t_f)
    {a_s da_s h dh : ℝ → Sigma ρ → ℝ} {z_s dz_s : ℝ → κ → ℝ} {u : ℝ → n_c → ℝ}
    {a_sa da_sa : ℝ → Sigma ρ → ℝ} {z_sa dz_sa : ℝ → κ → ℝ}
    (hddT_c : ∀ k x y, Continuous (fun z ↦ ddT_bar k z x y))
    (hT : ∀ k z x y, HasDerivAt (fun ξ ↦ T_bar k ξ x y) (dT_bar k z x y) z)
    (hdT : ∀ k z x y, HasDerivAt (fun ξ ↦ dT_bar k ξ x y) (ddT_bar k z x y) z)
    (hqd_c : ContinuousOn q_d (Icc 0 t_f)) (hu_c : ContinuousOn u (Icc 0 t_f))
    (hda_c : ContinuousOn da_s (Icc 0 t_f)) (hdh_c : ContinuousOn dh (Icc 0 t_f))
    (hdz_c : ContinuousOn dz_s (Icc 0 t_f))
    (hdasa_c : ContinuousOn da_sa (Icc 0 t_f)) (hdzsa_c : ContinuousOn dz_sa (Icc 0 t_f))
    (ha : ∀ t ∈ Icc 0 t_f, HasDerivAt a_s (da_s t) t)
    (hh : ∀ t ∈ Icc 0 t_f, HasDerivAt h (dh t) t)
    (hz : ∀ t ∈ Icc 0 t_f, HasDerivAt z_s (dz_s t) t)
    (hasa : ∀ t ∈ Icc 0 t_f, HasDerivAt a_sa (da_sa t) t)
    (hzsa : ∀ t ∈ Icc 0 t_f, HasDerivAt z_sa (dz_sa t) t) :
    HasDerivAt (fun ε : ℝ ↦ spodFrtoLagrangian C T_bar dT_bar U A B q_d μ t_f
        (a_s + ε • h) (da_s + ε • dh) z_s dz_s u a_sa z_sa)
      ((∫ t in (0 : ℝ)..t_f,
          dotProduct (spodFrtoAdjoint1Lhs C T_bar dT_bar ddT_bar U A B (q_d t) (u t)
            (a_s t) (da_s t) (z_s t) (dz_s t) (a_sa t) (da_sa t) (z_sa t) (dz_sa t)) (h t)) -
        (dotProduct ((spodM1 (spodBasisMatrix T_bar U (z_s t_f)))ᵀ *ᵥ a_sa t_f +
            (spodN (spodBasisMatrix T_bar U (z_s t_f))
              (spodDerivBasisMatrix dT_bar U (z_s t_f)) *
              spodAmpBlockDiag (a_s t_f)) *ᵥ z_sa t_f) (h t_f) -
         dotProduct ((spodM1 (spodBasisMatrix T_bar U (z_s 0)))ᵀ *ᵥ a_sa 0 +
            (spodN (spodBasisMatrix T_bar U (z_s 0))
              (spodDerivBasisMatrix dT_bar U (z_s 0)) *
              spodAmpBlockDiag (a_s 0)) *ᵥ z_sa 0) (h 0))) 0 := by
  have hT_c : ∀ k x y, Continuous (fun z ↦ T_bar k z x y) := fun k x y ↦
    continuous_iff_continuousAt.mpr fun z ↦ (hT k z x y).continuousAt
  have hdT_c : ∀ k x y, Continuous (fun z ↦ dT_bar k z x y) := fun k x y ↦
    continuous_iff_continuousAt.mpr fun z ↦ (hdT k z x y).continuousAt
  have ha_c : ContinuousOn a_s (Icc 0 t_f) := fun t ht ↦ (ha t ht).continuousAt.continuousWithinAt
  have hh_c : ContinuousOn h (Icc 0 t_f) := fun t ht ↦ (hh t ht).continuousAt.continuousWithinAt
  have hz_c : ContinuousOn z_s (Icc 0 t_f) := fun t ht ↦ (hz t ht).continuousAt.continuousWithinAt
  have hasa_c : ContinuousOn a_sa (Icc 0 t_f) :=
    fun t ht ↦ (hasa t ht).continuousAt.continuousWithinAt
  have hzsa_c : ContinuousOn z_sa (Icc 0 t_f) :=
    fun t ht ↦ (hzsa t ht).continuousAt.continuousWithinAt
  have hVc := cSpodBasis T_bar U hT_c hz_c
  have hWc : ContinuousOn (fun t ↦ spodDerivBasisMatrix dT_bar U (z_s t)) (Icc 0 t_f) := by
    simpa only [spodDerivBasisMatrix_def, spodBasisMatrix_def] using cSpodBasis dT_bar U hdT_c hz_c
  let e₀ := fun t ↦ C *ᵥ (spodLift (spodBasisMatrix T_bar U (z_s t)) (a_s t) - q_d t)
  let e₁ := fun t ↦ C *ᵥ (spodBasisMatrix T_bar U (z_s t) *ᵥ h t)
  have he₀_c : ContinuousOn e₀ (Icc 0 t_f) := by
    dsimp only [e₀]; simp only [spodLift_def]
    exact cMulVec (continuousOn_const (c := C)) ((cMulVec hVc ha_c).sub hqd_c)
  have he₁_c : ContinuousOn e₁ (Icc 0 t_f) :=
    cMulVec (continuousOn_const (c := C)) (cMulVec hVc hh_c)
  have hcost_deriv : HasDerivAt
      (fun ε : ℝ ↦ spodCost C T_bar U q_d μ t_f (a_s + ε • h) z_s u)
      (∫ t in (0 : ℝ)..t_f, dotProduct (e₀ t) (e₁ t)) 0 := by
    have hfn : (fun ε : ℝ ↦ spodCost C T_bar U q_d μ t_f (a_s + ε • h) z_s u) =
        fun ε : ℝ ↦ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t_f,
          ((dotProduct (e₀ t) (e₀ t) + μ * dotProduct (u t) (u t)) +
            ε * (2 * dotProduct (e₀ t) (e₁ t)) + ε ^ 2 * dotProduct (e₁ t) (e₁ t)) := by
      ext ε; rw [spodCost_def]; congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hl : C *ᵥ (spodLift (spodBasisMatrix T_bar U (z_s t)) ((a_s + ε • h) t) - q_d t) =
          e₀ t + ε • e₁ t := by
        simp only [e₀, e₁, Pi.add_apply, Pi.smul_apply, spodLift_def, Matrix.mulVec_add,
          Matrix.mulVec_smul, add_sub_right_comm]
      rw [hl, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul, dotProduct_smul,
        smul_dotProduct, smul_dotProduct, dotProduct_comm (e₁ t) (e₀ t)]
      simp only [smul_eq_mul]; ring
    rw [hfn]
    have hd := (hasDerivAt_integral_quad
      (((cDot he₀_c he₀_c).add ((cDot hu_c hu_c).const_mul μ)).intervalIntegrable_of_Icc
        (μ := volume) htf)
      (((cDot he₀_c he₁_c).const_mul 2).intervalIntegrable_of_Icc (μ := volume) htf)
      ((cDot he₁_c he₁_c).intervalIntegrable_of_Icc (μ := volume) htf)).const_mul (1 / 2 : ℝ)
    rw [intervalIntegral.integral_const_mul] at hd; exact hd.congr_deriv (by ring)
  have hc_dh_i : IntervalIntegrable (fun t ↦ spodFrtoAmpDhVal (spodBasisMatrix T_bar U (z_s t))
      (spodDerivBasisMatrix dT_bar U (z_s t)) (a_s t) (dh t) (a_sa t) (z_sa t)) volume 0 t_f :=
    (continuousOn_spodFrtoAmpDhVal hVc hWc ha_c hdh_c hasa_c hzsa_c).intervalIntegrable_of_Icc
      (μ := volume) htf
  have hc_nodh_i : IntervalIntegrable (fun t ↦ spodFrtoAmpNoDhVal (spodBasisMatrix T_bar U (z_s t))
      (spodDerivBasisMatrix dT_bar U (z_s t)) A B (u t) (a_s t) (da_s t) (h t) (dz_s t)
      (a_sa t) (z_sa t)) volume 0 t_f :=
    (continuousOn_spodFrtoAmpNoDhVal A B hVc hWc hu_c ha_c hda_c hh_c hdz_c hasa_c
      hzsa_c).intervalIntegrable_of_Icc (μ := volume) htf
  have hconstr_deriv : HasDerivAt
      (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..t_f,
        spodFrtoConstrVal (spodBasisMatrix T_bar U (z_s t)) (spodDerivBasisMatrix dT_bar U (z_s t))
          A B (u t) ((a_s + ε • h) t) ((da_s + ε • dh) t) (dz_s t) (a_sa t) (z_sa t))
      ((∫ t in (0 : ℝ)..t_f, spodFrtoAmpDhVal (spodBasisMatrix T_bar U (z_s t))
          (spodDerivBasisMatrix dT_bar U (z_s t)) (a_s t) (dh t) (a_sa t) (z_sa t)) +
        ∫ t in (0 : ℝ)..t_f, spodFrtoAmpNoDhVal (spodBasisMatrix T_bar U (z_s t))
          (spodDerivBasisMatrix dT_bar U (z_s t)) A B (u t) (a_s t) (da_s t) (h t) (dz_s t)
          (a_sa t) (z_sa t)) 0 := by
    have hc₀_i : IntervalIntegrable (fun t ↦ spodFrtoConstrVal (spodBasisMatrix T_bar U (z_s t))
        (spodDerivBasisMatrix dT_bar U (z_s t)) A B (u t) (a_s t) (da_s t) (dz_s t)
        (a_sa t) (z_sa t)) volume 0 t_f :=
      (continuousOn_spodFrtoConstrVal A B hVc hWc hu_c ha_c hda_c hdz_c hasa_c
        hzsa_c).intervalIntegrable_of_Icc (μ := volume) htf
    have hDhc := cAmpDiag hh_c
    have hNc : ContinuousOn (fun t ↦ spodN (spodBasisMatrix T_bar U (z_s t))
        (spodDerivBasisMatrix dT_bar U (z_s t))) (Icc 0 t_f) := by
      simp only [spodN_def]; exact cMatMul (cMatTr hVc) hWc
    have hM2c : ContinuousOn (fun t ↦ spodM2 (spodDerivBasisMatrix dT_bar U (z_s t)))
        (Icc 0 t_f) := by
      simp only [spodM2_def]; exact cMatMul (cMatTr hWc) hWc
    have hA2c : ContinuousOn (fun t ↦ spodA2 A (spodBasisMatrix T_bar U (z_s t))
        (spodDerivBasisMatrix dT_bar U (z_s t))) (Icc 0 t_f) := by
      simp only [spodA2_def]; exact cMatMul (cMatMul (cMatTr hWc) (continuousOn_const (c := A))) hVc
    let c₂ := fun t ↦
      let V := spodBasisMatrix T_bar U (z_s t); let W := spodDerivBasisMatrix dT_bar U (z_s t)
      let Dh := spodAmpBlockDiag (h t)
      dotProduct (z_sa t) ((Dhᵀ * (spodN V W)ᵀ) *ᵥ dh t +
        (Dhᵀ * spodM2 W * Dh) *ᵥ dz_s t - (Dhᵀ * spodA2 A V W) *ᵥ h t)
    have hc₂_i : IntervalIntegrable c₂ volume 0 t_f :=
      ((cDot hzsa_c (((cMulVec (cMatMul (cMatTr hDhc) (cMatTr hNc)) hdh_c).add
        (cMulVec (cMatMul (cMatMul (cMatTr hDhc) hM2c) hDhc) hdz_c)).sub
        (cMulVec (cMatMul (cMatTr hDhc) hA2c) hh_c))).intervalIntegrable_of_Icc (μ := volume) htf)
    have hq := hasDerivAt_integral_quad hc₀_i (hc_dh_i.add hc_nodh_i) hc₂_i
    rw [intervalIntegral.integral_add hc_dh_i hc_nodh_i] at hq
    refine hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ ?_)
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [spodFrtoConstrVal_def, spodFrtoAmpDhVal_def, spodFrtoAmpNoDhVal_def]
    dsimp only [c₂, Pi.add_apply, Pi.smul_apply]
    rw [spodAmpBlockDiag_add, spodAmpBlockDiag_smul]
    exact amp_constr_quad_expand _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ε
  have hlagr : (fun ε : ℝ ↦ spodFrtoLagrangian C T_bar dT_bar U A B q_d μ t_f
      (a_s + ε • h) (da_s + ε • dh) z_s dz_s u a_sa z_sa) =
      fun ε : ℝ ↦ spodCost C T_bar U q_d μ t_f (a_s + ε • h) z_s u -
        ∫ t in (0 : ℝ)..t_f,
          spodFrtoConstrVal (spodBasisMatrix T_bar U (z_s t))
            (spodDerivBasisMatrix dT_bar U (z_s t))
            A B (u t) ((a_s + ε • h) t) ((da_s + ε • dh) t) (dz_s t) (a_sa t) (z_sa t) := by
    ext ε; exact spodFrtoLagrangian_def C T_bar dT_bar U A B q_d μ t_f _ _ _ _ _ _ _
  rw [hlagr]
  exact (hcost_deriv.sub hconstr_deriv).congr_deriv
    (spodFrto_amp_ibp_eq C T_bar dT_bar ddT_bar U A B q_d htf hT hdT hT_c hdT_c hddT_c
      hqd_c hu_c ha_c hda_c hh_c hdh_c hz_c hdz_c hasa_c hdasa_c hzsa_c hdzsa_c
      ha hh hz hasa hzsa)

/-- **Amplitude Stationarity Equivalence**: for `0 < t_f`, `spodFrtoLagrangian` is stationary at
`ε = 0` along all smooth amplitude perturbations `h` with `h 0 = 0` if and only if
`IsSpodFrtoAdjoint1At` holds on `[0, t_f]` and `IsSpodFrtoTerminal1` holds at `t_f`. -/
theorem spodFrto_amp_stationarity_iff [∀ k, DecidableEq (ρ k)]
    (C : Matrix p m ℝ) (T_bar dT_bar ddT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    (q_d : ℝ → m → ℝ) (μ : ℝ) {t_f : ℝ} (htf : 0 < t_f)
    {a_s da_s : ℝ → Sigma ρ → ℝ} {z_s dz_s : ℝ → κ → ℝ} {u : ℝ → n_c → ℝ}
    {a_sa da_sa : ℝ → Sigma ρ → ℝ} {z_sa dz_sa : ℝ → κ → ℝ}
    (hddT_c : ∀ k x y, Continuous (fun z ↦ ddT_bar k z x y))
    (hT : ∀ k z x y, HasDerivAt (fun ξ ↦ T_bar k ξ x y) (dT_bar k z x y) z)
    (hdT : ∀ k z x y, HasDerivAt (fun ξ ↦ dT_bar k ξ x y) (ddT_bar k z x y) z)
    (hqd_c : ContinuousOn q_d (Icc 0 t_f)) (hu_c : ContinuousOn u (Icc 0 t_f))
    (hda_c : ContinuousOn da_s (Icc 0 t_f)) (hdz_c : ContinuousOn dz_s (Icc 0 t_f))
    (hdasa_c : ContinuousOn da_sa (Icc 0 t_f)) (hdzsa_c : ContinuousOn dz_sa (Icc 0 t_f))
    (ha : ∀ t ∈ Icc 0 t_f, HasDerivAt a_s (da_s t) t)
    (hz : ∀ t ∈ Icc 0 t_f, HasDerivAt z_s (dz_s t) t)
    (hasa : ∀ t ∈ Icc 0 t_f, HasDerivAt a_sa (da_sa t) t)
    (hzsa : ∀ t ∈ Icc 0 t_f, HasDerivAt z_sa (dz_sa t) t) :
    (∀ h : ℝ → Sigma ρ → ℝ, ContDiff ℝ ∞ h → h 0 = 0 →
      HasDerivAt (fun ε : ℝ ↦ spodFrtoLagrangian C T_bar dT_bar U A B q_d μ t_f
          (a_s + ε • h) (da_s + ε • deriv h) z_s dz_s u a_sa z_sa) 0 0) ↔
      (∀ t ∈ Icc 0 t_f, IsSpodFrtoAdjoint1At C T_bar dT_bar ddT_bar U A B (q_d t) (u t)
        (a_s t) (da_s t) (z_s t) (dz_s t) (a_sa t) (da_sa t) (z_sa t) (dz_sa t)) ∧
        IsSpodFrtoTerminal1 T_bar dT_bar U (a_s t_f) (z_s t_f) (a_sa t_f) (z_sa t_f) := by
  have hT_c : ∀ k x y, Continuous (fun z ↦ T_bar k z x y) := fun k x y ↦
    continuous_iff_continuousAt.mpr fun z ↦ (hT k z x y).continuousAt
  have hdT_c : ∀ k x y, Continuous (fun z ↦ dT_bar k z x y) := fun k x y ↦
    continuous_iff_continuousAt.mpr fun z ↦ (hdT k z x y).continuousAt
  have hg_c := continuousOn_spodFrtoAdjoint1Lhs C T_bar dT_bar ddT_bar U A B hT_c hdT_c hddT_c
    hqd_c hu_c (fun t ht ↦ (ha t ht).continuousAt.continuousWithinAt) hda_c
    (fun t ht ↦ (hz t ht).continuousAt.continuousWithinAt) hdz_c
    (fun t ht ↦ (hasa t ht).continuousAt.continuousWithinAt) hdasa_c
    (fun t ht ↦ (hzsa t ht).continuousAt.continuousWithinAt) hdzsa_c
  have hderiv_for_smooth : ∀ h : ℝ → Sigma ρ → ℝ, ContDiff ℝ ∞ h → h 0 = 0 →
      HasDerivAt (fun ε : ℝ ↦ spodFrtoLagrangian C T_bar dT_bar U A B q_d μ t_f
          (a_s + ε • h) (da_s + ε • deriv h) z_s dz_s u a_sa z_sa)
        ((∫ t in (0 : ℝ)..t_f,
            dotProduct (spodFrtoAdjoint1Lhs C T_bar dT_bar ddT_bar U A B (q_d t) (u t)
              (a_s t) (da_s t) (z_s t) (dz_s t) (a_sa t) (da_sa t) (z_sa t) (dz_sa t)) (h t)) -
          dotProduct ((spodM1 (spodBasisMatrix T_bar U (z_s t_f)))ᵀ *ᵥ a_sa t_f +
              (spodN (spodBasisMatrix T_bar U (z_s t_f))
                (spodDerivBasisMatrix dT_bar U (z_s t_f)) *
                spodAmpBlockDiag (a_s t_f)) *ᵥ z_sa t_f) (h t_f)) 0 := fun h hh hh0 ↦ by
    have hd := hasDerivAt_spodFrtoLagrangian_amp C T_bar dT_bar ddT_bar U A B q_d μ htf.le
      hddT_c hT hdT hqd_c hu_c hda_c (hh.continuous_deriv (by simp)).continuousOn hdz_c hdasa_c
      hdzsa_c ha (fun t _ ↦ (hh.differentiable (by simp) t).hasDerivAt) hz hasa hzsa
    rw [hh0, dotProduct_zero, sub_zero] at hd; exact hd
  have hiff : (∀ h : ℝ → Sigma ρ → ℝ, ContDiff ℝ ∞ h → h 0 = 0 →
      HasDerivAt (fun ε : ℝ ↦ spodFrtoLagrangian C T_bar dT_bar U A B q_d μ t_f
          (a_s + ε • h) (da_s + ε • deriv h) z_s dz_s u a_sa z_sa) 0 0) ↔
      (∀ h : ℝ → Sigma ρ → ℝ, ContDiff ℝ ∞ h → h 0 = 0 →
        (∫ t in (0 : ℝ)..t_f,
            dotProduct (spodFrtoAdjoint1Lhs C T_bar dT_bar ddT_bar U A B (q_d t) (u t)
              (a_s t) (da_s t) (z_s t) (dz_s t) (a_sa t) (da_sa t) (z_sa t) (dz_sa t)) (h t)) -
          dotProduct ((spodM1 (spodBasisMatrix T_bar U (z_s t_f)))ᵀ *ᵥ a_sa t_f +
              (spodN (spodBasisMatrix T_bar U (z_s t_f))
                (spodDerivBasisMatrix dT_bar U (z_s t_f)) *
                spodAmpBlockDiag (a_s t_f)) *ᵥ z_sa t_f) (h t_f) = 0) :=
    ⟨fun H h hh hh0 ↦ (hderiv_for_smooth h hh hh0).unique (H h hh hh0),
     fun H h hh hh0 ↦ (hderiv_for_smooth h hh hh0).congr_deriv (H h hh hh0)⟩
  rw [hiff, eq_zero_and_boundary_of_smooth_variation htf hg_c]
  simp only [isSpodFrtoAdjoint1At_iff, isSpodFrtoTerminal1_iff, add_eq_zero_iff_eq_neg]

end AmplitudeVariation

/-! ### 3. Consolidated Lagrangian Stationarity -/

section ConsolidatedStationarity

variable {m n_c p κ : Type*} {ρ : κ → Type*}
  [Fintype m] [Fintype p] [Fintype κ] [∀ k, Fintype (ρ k)] [DecidableEq κ]

/-- **Consolidated Lagrangian Stationarity Equivalence**: for `0 < t_f`, joint stationarity
of `spodFrtoLagrangian` with respect to smooth amplitude (`h_a 0 = 0`), shift (`h_z 0 = 0`),
and control (`h_u`) variations holds if and only if `(a_sa, z_sa)` satisfies
`IsSpodFrtoAdjointSol` and `spodFrtoGrad` vanishes identically on `[0, t_f]`. -/
theorem spodFrto_lagrangian_stationarity_iff [Fintype n_c] [∀ k, DecidableEq (ρ k)]
    (C : Matrix p m ℝ) (T_bar dT_bar ddT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    (q_d : ℝ → m → ℝ) (μ : ℝ) {t_f : ℝ} (htf : 0 < t_f)
    {a_s : ℝ → Sigma ρ → ℝ} {z_s : ℝ → κ → ℝ} {u : ℝ → n_c → ℝ}
    {a_sa : ℝ → Sigma ρ → ℝ} {z_sa : ℝ → κ → ℝ}
    (hddT_c : ∀ k x y, Continuous (fun z ↦ ddT_bar k z x y))
    (hT : ∀ k z x y, HasDerivAt (fun ξ ↦ T_bar k ξ x y) (dT_bar k z x y) z)
    (hdT : ∀ k z x y, HasDerivAt (fun ξ ↦ dT_bar k ξ x y) (ddT_bar k z x y) z)
    (hqd_c : ContinuousOn q_d (Icc 0 t_f)) (hu_c : ContinuousOn u (Icc 0 t_f))
    (hda_c : ContinuousOn (deriv a_s) (Icc 0 t_f))
    (hdz_c : ContinuousOn (deriv z_s) (Icc 0 t_f))
    (hdasa_c : ContinuousOn (deriv a_sa) (Icc 0 t_f))
    (hdzsa_c : ContinuousOn (deriv z_sa) (Icc 0 t_f))
    (ha : ∀ t ∈ Icc 0 t_f, DifferentiableAt ℝ a_s t)
    (hz : ∀ t ∈ Icc 0 t_f, DifferentiableAt ℝ z_s t)
    (hasa : ∀ t ∈ Icc 0 t_f, DifferentiableAt ℝ a_sa t)
    (hzsa : ∀ t ∈ Icc 0 t_f, DifferentiableAt ℝ z_sa t) :
    ((∀ h : ℝ → Sigma ρ → ℝ, ContDiff ℝ ∞ h → h 0 = 0 →
        HasDerivAt (fun ε : ℝ ↦ spodFrtoLagrangian C T_bar dT_bar U A B q_d μ t_f
            (a_s + ε • h) (deriv a_s + ε • deriv h) z_s (deriv z_s) u a_sa z_sa) 0 0) ∧
      (∀ h : ℝ → κ → ℝ, ContDiff ℝ ∞ h → h 0 = 0 →
        HasDerivAt (fun ε : ℝ ↦ spodFrtoLagrangian C T_bar dT_bar U A B q_d μ t_f
            a_s (deriv a_s) (z_s + ε • h) (deriv z_s + ε • deriv h) u a_sa z_sa) 0 0) ∧
      (∀ h : ℝ → n_c → ℝ, ContDiff ℝ ∞ h →
        HasDerivAt (fun ε : ℝ ↦ spodFrtoLagrangian C T_bar dT_bar U A B q_d μ t_f
            a_s (deriv a_s) z_s (deriv z_s) (u + ε • h) a_sa z_sa) 0 0)) ↔
      IsSpodFrtoAdjointSol C T_bar dT_bar ddT_bar U A B q_d u t_f a_s z_s a_sa z_sa ∧
        ∀ t ∈ Icc 0 t_f, spodFrtoGrad T_bar dT_bar U B μ a_s z_s u a_sa z_sa t = 0 := by
  have hT_c : ∀ k x y, Continuous (fun z ↦ T_bar k z x y) := fun k x y ↦
    continuous_iff_continuousAt.mpr fun z ↦ (hT k z x y).continuousAt
  have hdT_c : ∀ k x y, Continuous (fun z ↦ dT_bar k z x y) := fun k x y ↦
    continuous_iff_continuousAt.mpr fun z ↦ (hdT k z x y).continuousAt
  have ha_d : ∀ t ∈ Icc 0 t_f, HasDerivAt a_s (deriv a_s t) t := fun t ht ↦ (ha t ht).hasDerivAt
  have hz_d : ∀ t ∈ Icc 0 t_f, HasDerivAt z_s (deriv z_s t) t := fun t ht ↦ (hz t ht).hasDerivAt
  have hasa_d : ∀ t ∈ Icc 0 t_f, HasDerivAt a_sa (deriv a_sa t) t :=
    fun t ht ↦ (hasa t ht).hasDerivAt
  have hzsa_d : ∀ t ∈ Icc 0 t_f, HasDerivAt z_sa (deriv z_sa t) t :=
    fun t ht ↦ (hzsa t ht).hasDerivAt
  have h1 := spodFrto_amp_stationarity_iff C T_bar dT_bar ddT_bar U A B q_d μ htf
    hddT_c hT hdT hqd_c hu_c hda_c hdz_c hdasa_c hdzsa_c ha_d hz_d hasa_d hzsa_d
  have h2 := spodFrto_shift_stationarity_iff C T_bar dT_bar ddT_bar U A B q_d μ htf
    hddT_c hT hdT hqd_c hu_c hda_c hdz_c hdasa_c hdzsa_c ha_d hz_d hasa_d hzsa_d
  have h3 := spodFrto_control_stationarity_iff C T_bar dT_bar U A B q_d μ htf
    hT_c hdT_c hqd_c (fun t ht ↦ (ha_d t ht).continuousAt.continuousWithinAt) hda_c
    (fun t ht ↦ (hz_d t ht).continuousAt.continuousWithinAt) hdz_c hu_c
    (fun t ht ↦ (hasa_d t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hzsa_d t ht).continuousAt.continuousWithinAt)
  rw [h1, h2, h3, isSpodFrtoAdjointSol_iff, isSpodFrtoAdjointTerminal_iff_components]
  refine ⟨fun ⟨⟨hadj1, ht1⟩, ⟨hadj2, ht2⟩, hgrad⟩ ↦ ⟨⟨fun t ht ↦ ?_, ⟨ht1, ht2⟩⟩, hgrad⟩,
    fun ⟨⟨hode, ⟨ht1, ht2⟩⟩, hgrad⟩ ↦ ⟨⟨fun t ht ↦ ?_, ht1⟩, ⟨fun t ht ↦ ?_, ht2⟩, hgrad⟩⟩
  · exact ⟨hasa t ht, hzsa t ht, (isSpodFrtoAdjointODEAt_iff_components C T_bar dT_bar ddT_bar U A B
      (q_d t) (u t) (a_s t) (deriv a_s t) (z_s t) (deriv z_s t) (a_sa t) (deriv a_sa t)
      (z_sa t) (deriv z_sa t)).mpr ⟨hadj1 t ht, hadj2 t ht⟩⟩
  · exact ((isSpodFrtoAdjointODEAt_iff_components C T_bar dT_bar ddT_bar U A B (q_d t) (u t)
      (a_s t) (deriv a_s t) (z_s t) (deriv z_s t) (a_sa t) (deriv a_sa t)
      (z_sa t) (deriv z_sa t)).mp (hode t ht).2.2).1
  · exact ((isSpodFrtoAdjointODEAt_iff_components C T_bar dT_bar ddT_bar U A B (q_d t) (u t)
      (a_s t) (deriv a_s t) (z_s t) (deriv z_s t) (a_sa t) (deriv a_sa t)
      (z_sa t) (deriv z_sa t)).mp (hode t ht).2.2).2

end ConsolidatedStationarity

end Papers.arxiv_2412_18950
