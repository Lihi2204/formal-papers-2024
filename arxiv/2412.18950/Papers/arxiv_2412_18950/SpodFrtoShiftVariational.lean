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
public import Papers.arxiv_2412_18950.SpodFrtoOptimality

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Basic

/-!
# FRTO Shift and Control Variations for sPOD-Galerkin

Formalization of the shift-trajectory and control directional derivatives, shift boundary bracket
cancellation, and second adjoint and control stationarity equivalences for the
first-reduce-then-optimize (FRTO) Lagrangian of the nonlinear sPOD-Galerkin method in Section 3.2
(`\label{ssec:sPOD-G}`, lines 438–449 and 474–477) of Breiten, Burela, and Schulze
(`arXiv:2412.18950v1`).

## Main declarations

- Shift boundary cancellation: `spodFrtoShiftBoundaryCancel`.
- Shift directional derivative & second adjoint stationarity:
  `hasDerivAt_spodFrtoLagrangian_shift`, `spodFrto_shift_stationarity_iff`.
- Control directional derivative & gradient stationarity:
  `hasDerivAt_spodFrtoLagrangian_control`, `spodFrto_control_stationarity_iff`.

## Source correspondence

Anchored to `template.tex` (`arXiv:2412.18950v1`):
- Lines 440–441: `spodFrtoShiftBoundaryCancel`.
- `\label{eq_def:sPOD_galerkin_linear_adjoint_2}` &
  `\label{eq_def:sPOD_galerkin_linear_adjoint_boundcond_2}` (lines 438–449):
  `hasDerivAt_spodFrtoLagrangian_shift`, `spodFrto_shift_stationarity_iff`.
- `\label{eq_def:sPOD_galerkin_linear_dldu}` (lines 474–477):
  `hasDerivAt_spodFrtoLagrangian_control`, `spodFrto_control_stationarity_iff`.

## Formalization Notes

See `SpodFrtoOptimality.lean` and `README.md#formalization-notes` for the Section 3.2
display-equation typographical
notes; `hasDerivAt_spodFrtoLagrangian_shift` derives `spodFrtoAdjoint2Lhs` (matching lines 440,
463, and 466 via `spodFrtoE21` and `spodFrtoE22`) directly by parametric differentiation under the
integral sign and integration by parts.
-/

public section

open MeasureTheory Set
open scoped Matrix BigOperators ContDiff Topology

namespace Papers.arxiv_2412_18950

/-! ### 0. Continuity, Parametric Integral, and Shift Variational Helpers -/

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
    simp only [Matrix.mul_apply]
    exact continuousOn_finsetSum _ fun j _ ↦
      ((continuousOn_pi.mp ((continuousOn_pi.mp hM) i)) j).mul
        ((continuousOn_pi.mp ((continuousOn_pi.mp hN) j)) k)

private lemma cMulVec {X α β : Type*} [TopologicalSpace X] [Fintype β]
    {M : X → Matrix α β ℝ} {v : X → β → ℝ} {s : Set X}
    (hM : ContinuousOn M s) (hv : ContinuousOn v s) : ContinuousOn (fun p ↦ M p *ᵥ v p) s :=
  continuousOn_pi.mpr fun i ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact continuousOn_finsetSum _ fun j _ ↦
      ((continuousOn_pi.mp ((continuousOn_pi.mp hM) i)) j).mul ((continuousOn_pi.mp hv) j)

private lemma cSpodBasis {X m κ : Type*} {ρ : κ → Type*} [TopologicalSpace X] [Fintype m]
    (T_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ) {z : X → κ → ℝ} {s : Set X}
    (hT : ∀ k x y, Continuous (fun ξ ↦ T_bar k ξ x y)) (hz : ContinuousOn z s) :
    ContinuousOn (fun p ↦ spodBasisMatrix T_bar U (z p)) s :=
  continuousOn_pi.mpr fun x ↦ continuousOn_pi.mpr fun idx ↦ by
    simp only [spodBasisMatrix_apply, Matrix.mulVec, dotProduct]
    exact continuousOn_finsetSum _ fun y _ ↦
      ((hT idx.1 x y).comp_continuousOn ((continuousOn_pi.mp hz) idx.1)).mul
        (continuousOn_const (c := U idx.1 y idx.2))

private lemma cSpodDerivBasis {X m κ : Type*} {ρ : κ → Type*} [TopologicalSpace X] [Fintype m]
    (dT_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ) {z : X → κ → ℝ} {s : Set X}
    (hdT : ∀ k x y, Continuous (fun ξ ↦ dT_bar k ξ x y)) (hz : ContinuousOn z s) :
    ContinuousOn (fun p ↦ spodDerivBasisMatrix dT_bar U (z p)) s := by
  simpa only [spodDerivBasisMatrix_def, spodBasisMatrix_def] using cSpodBasis dT_bar U hdT hz

private lemma cSpodSecondDerivBasis {X m κ : Type*} {ρ : κ → Type*}
    [TopologicalSpace X] [Fintype m]
    (ddT_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ) {z : X → κ → ℝ} {s : Set X}
    (hddT : ∀ k x y, Continuous (fun ξ ↦ ddT_bar k ξ x y)) (hz : ContinuousOn z s) :
    ContinuousOn (fun p ↦ spodSecondDerivBasisMatrix ddT_bar U (z p)) s := by
  simpa only [spodSecondDerivBasisMatrix_def, spodBasisMatrix_def] using
    cSpodBasis ddT_bar U hddT hz

private lemma cAmpDiag {X κ : Type*} {ρ : κ → Type*} [TopologicalSpace X] [DecidableEq κ]
    {a : X → Sigma ρ → ℝ} {s : Set X} (ha : ContinuousOn a s) :
    ContinuousOn (fun p ↦ spodAmpBlockDiag (a p)) s :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun k ↦ by
    simp only [spodAmpBlockDiag_apply]
    split_ifs <;> [exact (continuousOn_pi.mp ha) i; exact continuousOn_const (c := (0 : ℝ))]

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
  simp only [spodBilinDerivTensor_apply]
  refine ContinuousOn.add ?_ ?_ <;> split_ifs
  · exact (continuousOn_pi.mp ((continuousOn_pi.mp (cMatMul (cMatTr hL') hR)) i)) j
  · exact continuousOn_const (c := (0 : ℝ))
  · exact (continuousOn_pi.mp ((continuousOn_pi.mp (cMatMul (cMatTr hL) hR')) i)) j
  · exact continuousOn_const (c := (0 : ℝ))

private lemma cBasisTrEntry {X m κ : Type*} {ρ : κ → Type*} [TopologicalSpace X] [DecidableEq κ]
    {W : X → Matrix m (Sigma ρ) ℝ} {s : Set X} (hW : ContinuousOn W s)
    (idx : Sigma ρ) (x : m) (k : κ) :
    ContinuousOn (fun p ↦ spodBasisTransposeDerivTensor (W p) idx x k) s := by
  simp only [spodBasisTransposeDerivTensor_apply]
  split_ifs
  · exact (continuousOn_pi.mp ((continuousOn_pi.mp hW) x)) idx
  · exact continuousOn_const (c := (0 : ℝ))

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
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using
      hasDerivAt_pi.mp (hM (Pi.single j 1)) i
  rw [show (fun s ↦ (M s *ᵥ v s) i) = fun s ↦ ∑ j : β, M s i j * v s j by
    ext s; simp [Matrix.mulVec, dotProduct]]
  convert HasDerivAt.fun_sum (fun j (_ : j ∈ Finset.univ) ↦
    (hentry j).mul (hasDerivAt_pi.mp hv j)) using 1
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib]

private lemma hasDerivAt_const_mulVec {α β : Type*} [Fintype β]
    (M : Matrix α β ℝ) {v : ℝ → β → ℝ} {dv : β → ℝ} {t : ℝ} (hv : HasDerivAt v dv t) :
    HasDerivAt (fun s ↦ M *ᵥ v s) (M *ᵥ dv) t := by
  rw [hasDerivAt_pi]; intro i
  have hfn : (fun s ↦ (M *ᵥ v s) i) = fun s ↦ ∑ j : β, M i j * v s j := by
    ext s; simp [Matrix.mulVec, dotProduct]
  rw [hfn]
  convert HasDerivAt.fun_sum (fun j (_ : j ∈ Finset.univ) ↦
    (hasDerivAt_pi.mp hv j).const_mul (M i j)) using 1
  simp [Matrix.mulVec, dotProduct]

private lemma cSnd {α : Type*} [TopologicalSpace α] {f : ℝ → α} {I : Set ℝ}
    (hf : ContinuousOn f I) (B : Set ℝ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ f q.2) (B ×ˢ I) :=
  hf.comp continuous_snd.continuousOn (mapsTo_snd_prod)

private lemma cPerturb2D {ι : Type*} {z h : ℝ → ι → ℝ} {I : Set ℝ}
    (hz : ContinuousOn z I) (hh : ContinuousOn h I) (B : Set ℝ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ z q.2 + q.1 • h q.2) (B ×ˢ I) :=
  continuousOn_pi.mpr fun k ↦
    ((continuousOn_pi.mp (cSnd hz B)) k).add
      (continuous_fst.continuousOn.mul ((continuousOn_pi.mp (cSnd hh B)) k))

private lemma hasDerivAt_affine_perturb {ι : Type*} (z h : ι → ℝ) (ε : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ z + ξ • h) h ε := by
  rw [hasDerivAt_pi]; intro k
  refine (((hasDerivAt_const ε (z k)).add
    ((hasDerivAt_id ε).mul_const (h k))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ξ ↦ ?_)).congr_deriv (by ring)
  simp [smul_eq_mul]

private lemma dot_mulVec_tr {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (x : α → ℝ) (y : β → ℝ) :
    dotProduct x (M *ᵥ y) = dotProduct (Mᵀ *ᵥ x) y := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma hasDerivAt_intervalIntegral_zero {t_f : ℝ} (htf : 0 ≤ t_f)
    {F F' : ℝ → ℝ → ℝ}
    (hF : ∀ ε ∈ Metric.closedBall (0 : ℝ) 1, ContinuousOn (F ε) (Icc 0 t_f))
    (hF' : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2) (Metric.closedBall (0 : ℝ) 1 ×ˢ Icc 0 t_f))
    (hd : ∀ ε ∈ Metric.closedBall (0 : ℝ) 1, ∀ t ∈ Icc 0 t_f,
      HasDerivAt (fun ξ ↦ F ξ t) (F' ε t) ε) :
    HasDerivAt (fun ε ↦ ∫ t in (0 : ℝ)..t_f, F ε t) (∫ t in (0 : ℝ)..t_f, F' 0 t) 0 := by
  have hK : IsCompact (Metric.closedBall (0 : ℝ) 1 ×ˢ Icc 0 t_f) :=
    (isCompact_closedBall 0 1).prod isCompact_Icc
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hF'
  have hs : Metric.closedBall (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.closedBall_mem_nhds 0 one_pos
  have h0_mem : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) 1 := Metric.mem_closedBall_self zero_le_one
  have hF0_i : IntervalIntegrable (F 0) volume 0 t_f :=
    (hF 0 h0_mem).intervalIntegrable_of_Icc (μ := volume) htf
  have hF'0_c : ContinuousOn (F' 0) (Icc 0 t_f) :=
    hF'.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨h0_mem, ht⟩
  have hF'0_m : AEStronglyMeasurable (F' 0) (volume.restrict (uIoc 0 t_f)) :=
    uIoc_of_le htf ▸ (hF'0_c.intervalIntegrable_of_Icc (μ := volume) htf).aestronglyMeasurable
  have hF_m : ∀ᶠ ε in 𝓝 (0 : ℝ), AEStronglyMeasurable (F ε) (volume.restrict (uIoc 0 t_f)) :=
    Filter.eventually_of_mem hs fun ε hε ↦
      uIoc_of_le htf ▸ ((hF ε hε).intervalIntegrable_of_Icc (μ := volume) htf).aestronglyMeasurable
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ C₀)
    hs hF_m hF0_i hF'0_m
    (Filter.Eventually.of_forall fun t ht ε hε ↦
      hC₀ (ε, t) ⟨hε, Ioc_subset_Icc_self (uIoc_of_le htf ▸ ht)⟩)
    (intervalIntegrable_const (c := C₀))
    (Filter.Eventually.of_forall fun t ht ε hε ↦
      hd ε hε t (Ioc_subset_Icc_self (uIoc_of_le htf ▸ ht)))).2

private lemma eq_zero_on_Icc_of_smooth_cpt_variation {ι : Type*} [Fintype ι]
    {t_f : ℝ} (htf : 0 < t_f) {g : ℝ → ι → ℝ} (hg : ContinuousOn g (Icc 0 t_f))
    (hvar : ∀ h : ℝ → ι → ℝ, ContDiff ℝ ∞ h → h 0 = 0 → h t_f = 0 →
      ∫ t in (0 : ℝ)..t_f, dotProduct (g t) (h t) = 0) :
    ∀ t ∈ Icc 0 t_f, g t = 0 := by
  classical
  have hIoo : ∀ t₀ ∈ Ioo (0 : ℝ) t_f, g t₀ = 0 := fun t₀ ht₀ ↦ by
    ext i; simp only [Pi.zero_apply]
    by_contra hgi
    have hpos0 : 0 < g t₀ i * g t₀ i := mul_self_pos.mpr hgi
    have hcont_i : ContinuousAt (fun s ↦ g t₀ i * g s i) t₀ :=
      continuousAt_const.mul
        (((continuousOn_pi.mp hg) i).continuousAt (Icc_mem_nhds ht₀.1 ht₀.2))
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff_ball.mp
      (hcont_i.eventually (lt_mem_nhds hpos0))
    let δ := min (δ₁ / 2) (min (t₀ / 2) ((t_f - t₀) / 2))
    have hδ : 0 < δ :=
      lt_min (half_pos hδ₁) (lt_min (half_pos ht₀.1) (half_pos (sub_pos.mpr ht₀.2)))
    let φ : ContDiffBump t₀ := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
    let h : ℝ → ι → ℝ := fun s ↦ (φ s : ℝ) • Pi.single i (g t₀ i)
    have hh_smooth : ContDiff ℝ ∞ h :=
      (φ.contDiff (n := (⊤ : ℕ∞))).smul contDiff_const
    have hh0 : h 0 = 0 := by
      have hdist : φ.rOut ≤ dist (0 : ℝ) t₀ := by
        change δ ≤ |0 - t₀|; rw [zero_sub, abs_neg, abs_of_pos ht₀.1]
        linarith [min_le_right (δ₁ / 2) (min (t₀ / 2) ((t_f - t₀) / 2)),
          min_le_left (t₀ / 2) ((t_f - t₀) / 2)]
      simp [h, φ.zero_of_le_dist hdist]
    have hhtf : h t_f = 0 := by
      have hdist : φ.rOut ≤ dist t_f t₀ := by
        change δ ≤ |t_f - t₀|; rw [abs_of_pos (sub_pos.mpr ht₀.2)]
        linarith [min_le_right (δ₁ / 2) (min (t₀ / 2) ((t_f - t₀) / 2)),
          min_le_right (t₀ / 2) ((t_f - t₀) / 2)]
      simp [h, φ.zero_of_le_dist hdist]
    have hdot_eq : ∀ s : ℝ, dotProduct (g s) (h s) = (φ s : ℝ) * (g t₀ i * g s i) := fun s ↦ by
      simp only [h, dotProduct_smul, dotProduct_single, smul_eq_mul]; ring
    have hnonneg : ∀ s ∈ Ioc (0 : ℝ) t_f, 0 ≤ dotProduct (g s) (h s) := fun s _ ↦ by
      rw [hdot_eq]
      by_cases hsd : s ∈ Metric.ball t₀ δ
      · have hsd₁ : s ∈ Metric.ball t₀ δ₁ := Metric.ball_subset_ball
          (by linarith [min_le_left (δ₁ / 2) (min (t₀ / 2) ((t_f - t₀) / 2))]) hsd
        exact mul_nonneg φ.nonneg (hball₁ s hsd₁).le
      · have hle : φ.rOut ≤ dist s t₀ := not_lt.mp (by simpa [Metric.mem_ball] using hsd)
        rw [φ.zero_of_le_dist hle, zero_mul]
    have hpos_t₀ : 0 < dotProduct (g t₀) (h t₀) := by
      rw [hdot_eq]
      exact mul_pos (φ.pos_of_mem_ball (Metric.mem_ball_self hδ)) hpos0
    have hint_pos : 0 < ∫ s in (0 : ℝ)..t_f, dotProduct (g s) (h s) :=
      intervalIntegral.integral_pos htf
        ((cDot hg hh_smooth.continuous.continuousOn))
        hnonneg ⟨t₀, Ioo_subset_Icc_self ht₀, hpos_t₀⟩
    exact hint_pos.ne' (hvar h hh_smooth hh0 hhtf)
  have hcl : Icc (0 : ℝ) t_f = closure (Ioo (0 : ℝ) t_f) := (closure_Ioo htf.ne).symm
  intro t ht
  have : (𝓝[Ioo (0 : ℝ) t_f] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hcl ▸ ht)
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
    have hhb_smooth : ContDiff ℝ ∞ h_b := (contDiff_id.div_const t_f).smul contDiff_const
    have hhb0 : h_b 0 = 0 := by simp [h_b]
    have hhbtf : h_b t_f = b := by simp [h_b, div_self htf.ne']
    have hint0 : ∫ t in (0 : ℝ)..t_f, dotProduct (g t) (h_b t) = 0 := by
      trans ∫ _ in (0 : ℝ)..t_f, (0 : ℝ)
      · refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [hg0 t (uIcc_of_le htf.le ▸ ht), zero_dotProduct]
      · exact intervalIntegral.integral_zero
    have hv := hvar h_b hhb_smooth hhb0
    rw [hint0, hhbtf, zero_sub, neg_eq_zero] at hv
    exact dotProduct_self_eq_zero.mp hv
  · have hint0 : ∫ t in (0 : ℝ)..t_f, dotProduct (g t) (h t) = 0 := by
      trans ∫ _ in (0 : ℝ)..t_f, (0 : ℝ)
      · refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [hg0 t (uIcc_of_le htf.le ▸ ht), zero_dotProduct]
      · exact intervalIntegral.integral_zero
    rw [hint0, hb0, zero_dotProduct, sub_zero]

/-! ### 1. Shift Boundary Bracket Cancellation Identity -/

section ShiftBoundaryCancellation

variable {m κ : Type*} {ρ : κ → Type*}
  [Fintype m] [Fintype κ] [∀ k, Fintype (ρ k)] [DecidableEq κ]

/-- Exact cancellation of the four repeated derivative-tensor boundary brackets in the shift
variation of the FRTO Lagrangian, leaving
`-⟨D_s(a_s)ᵀ N_sᵀ a_sa + D_s(a_s)ᵀ M_{2,s}ᵀ D_s(a_s) z_sa, h⟩`. -/
theorem spodFrtoShiftBoundaryCancel
    (V_s W_s X_s : Matrix m (Sigma ρ) ℝ) (a_s : Sigma ρ → ℝ) (z_s : κ → ℝ)
    (a_sa : Sigma ρ → ℝ) (z_sa : κ → ℝ) (h : κ → ℝ) :
    let D := spodAmpBlockDiag a_s
    let N := spodN V_s W_s;
    -(dotProduct a_sa
          (spodTensorContractParam (spodM1DerivTensor V_s W_s) h *ᵥ a_s +
            spodTensorContractParam (spodNDerivTensor V_s W_s X_s) h *ᵥ (D *ᵥ z_s) +
            (N * D) *ᵥ h) +
        dotProduct z_sa
          (Dᵀ *ᵥ (spodTensorContractParam (spodNTransposeDerivTensor V_s W_s X_s) h *ᵥ a_s) +
            Dᵀ *ᵥ (spodTensorContractParam (spodM2DerivTensor W_s X_s) h *ᵥ (D *ᵥ z_s)) +
            (Dᵀ * spodM2 W_s * D) *ᵥ h)) +
      dotProduct a_sa (spodTensorContractParam (spodM1DerivTensor V_s W_s) h *ᵥ a_s) +
      dotProduct a_sa (spodTensorContractParam (spodNDerivTensor V_s W_s X_s) h *ᵥ (D *ᵥ z_s)) +
      dotProduct z_sa
        (Dᵀ *ᵥ (spodTensorContractParam (spodNTransposeDerivTensor V_s W_s X_s) h *ᵥ a_s)) +
      dotProduct z_sa
        (Dᵀ *ᵥ (spodTensorContractParam (spodM2DerivTensor W_s X_s) h *ᵥ (D *ᵥ z_s))) =
    -dotProduct ((Dᵀ * Nᵀ) *ᵥ a_sa + (Dᵀ * (spodM2 W_s)ᵀ * D) *ᵥ z_sa) h := by
  intro D N
  have hcancel :
      -(dotProduct a_sa
            (spodTensorContractParam (spodM1DerivTensor V_s W_s) h *ᵥ a_s +
              spodTensorContractParam (spodNDerivTensor V_s W_s X_s) h *ᵥ (D *ᵥ z_s) +
              (N * D) *ᵥ h) +
          dotProduct z_sa
            (Dᵀ *ᵥ (spodTensorContractParam (spodNTransposeDerivTensor V_s W_s X_s) h *ᵥ a_s) +
              Dᵀ *ᵥ (spodTensorContractParam (spodM2DerivTensor W_s X_s) h *ᵥ (D *ᵥ z_s)) +
              (Dᵀ * spodM2 W_s * D) *ᵥ h)) +
        dotProduct a_sa (spodTensorContractParam (spodM1DerivTensor V_s W_s) h *ᵥ a_s) +
        dotProduct a_sa (spodTensorContractParam (spodNDerivTensor V_s W_s X_s) h *ᵥ (D *ᵥ z_s)) +
        dotProduct z_sa
          (Dᵀ *ᵥ (spodTensorContractParam (spodNTransposeDerivTensor V_s W_s X_s) h *ᵥ a_s)) +
        dotProduct z_sa
          (Dᵀ *ᵥ (spodTensorContractParam (spodM2DerivTensor W_s X_s) h *ᵥ (D *ᵥ z_s))) =
      -(dotProduct a_sa ((N * D) *ᵥ h) + dotProduct z_sa ((Dᵀ * spodM2 W_s * D) *ᵥ h)) := by
    simp only [dotProduct_add]; ring
  rw [hcancel, dot_mulVec_tr, dot_mulVec_tr, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc, ← add_dotProduct]

end ShiftBoundaryCancellation

/-! ### 2. Shift Variation and Second Adjoint Stationarity Equivalence -/

section ShiftVariation

variable {m n_c p κ : Type*} {ρ : κ → Type*}
  [Fintype m] [Fintype n_c] [Fintype p] [Fintype κ] [∀ k, Fintype (ρ k)] [DecidableEq κ]

private lemma continuousOn_spodFrtoAdjoint2Lhs [∀ k, DecidableEq (ρ k)]
    (C : Matrix p m ℝ) (T_bar dT_bar ddT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    {q_d : ℝ → m → ℝ} {u : ℝ → n_c → ℝ} {a_s da_s : ℝ → Sigma ρ → ℝ} {z_s dz_s : ℝ → κ → ℝ}
    {a_sa da_sa : ℝ → Sigma ρ → ℝ} {z_sa dz_sa : ℝ → κ → ℝ} {s : Set ℝ}
    (hT_c : ∀ k x y, Continuous (fun z ↦ T_bar k z x y))
    (hdT_c : ∀ k x y, Continuous (fun z ↦ dT_bar k z x y))
    (hddT_c : ∀ k x y, Continuous (fun z ↦ ddT_bar k z x y))
    (hqd_c : ContinuousOn q_d s) (hu_c : ContinuousOn u s)
    (ha_c : ContinuousOn a_s s) (hda_c : ContinuousOn da_s s)
    (hz_c : ContinuousOn z_s s) (hdz_c : ContinuousOn dz_s s)
    (hasa_c : ContinuousOn a_sa s) (hdasa_c : ContinuousOn da_sa s)
    (hzsa_c : ContinuousOn z_sa s) (hdzsa_c : ContinuousOn dz_sa s) :
    ContinuousOn (fun t ↦ spodFrtoAdjoint2Lhs C T_bar dT_bar ddT_bar U A B
      (q_d t) (u t) (a_s t) (da_s t) (z_s t) (dz_s t)
      (a_sa t) (da_sa t) (z_sa t) (dz_sa t)) s := by
  have hVc := cSpodBasis T_bar U hT_c hz_c
  have hWc := cSpodDerivBasis dT_bar U hdT_c hz_c
  have hXc := cSpodSecondDerivBasis ddT_bar U hddT_c hz_c
  have hDc := cAmpDiag ha_c
  have hDac := cAmpDiag hda_c
  have hM2c : ContinuousOn (fun t ↦ spodM2 (spodDerivBasisMatrix dT_bar U (z_s t))) s := by
    simp only [spodM2_def]; exact cMatMul (cMatTr hWc) hWc
  have hNc : ContinuousOn (fun t ↦ spodN (spodBasisMatrix T_bar U (z_s t))
      (spodDerivBasisMatrix dT_bar U (z_s t))) s := by
    simp only [spodN_def]; exact cMatMul (cMatTr hVc) hWc
  have hBuc := cMulVec (continuousOn_const (c := B)) hu_c
  have hN'_dz : ContinuousOn (fun t ↦ spodTensorContractParam
      (spodNDerivTensor (spodBasisMatrix T_bar U (z_s t))
        (spodDerivBasisMatrix dT_bar U (z_s t))
        (spodSecondDerivBasisMatrix ddT_bar U (z_s t))) (dz_s t)) s := by
    simp only [spodNDerivTensor_def]; exact cContractParam (cBilinEntry hVc hWc hWc hXc) hdz_c
  have hM2'_dz : ContinuousOn (fun t ↦ spodTensorContractParam
      (spodM2DerivTensor (spodDerivBasisMatrix dT_bar U (z_s t))
        (spodSecondDerivBasisMatrix ddT_bar U (z_s t))) (dz_s t)) s := by
    simp only [spodM2DerivTensor_def]; exact cContractParam (cBilinEntry hWc hXc hWc hXc) hdz_c
  have hM1'_da : ContinuousOn (fun t ↦ spodTensorContractMid
      (spodM1DerivTensor (spodBasisMatrix T_bar U (z_s t))
        (spodDerivBasisMatrix dT_bar U (z_s t))) (da_s t)) s := by
    simp only [spodM1DerivTensor_def]; exact cContractMid (cBilinEntry hVc hWc hVc hWc) hda_c
  have hN'_Ddz : ContinuousOn (fun t ↦ spodTensorContractMid
      (spodNDerivTensor (spodBasisMatrix T_bar U (z_s t))
        (spodDerivBasisMatrix dT_bar U (z_s t))
        (spodSecondDerivBasisMatrix ddT_bar U (z_s t)))
      (spodAmpBlockDiag (a_s t) *ᵥ dz_s t)) s := by
    simp only [spodNDerivTensor_def]
    exact cContractMid (cBilinEntry hVc hWc hWc hXc) (cMulVec hDc hdz_c)
  have hNt'_da : ContinuousOn (fun t ↦ spodTensorContractMid
      (spodNTransposeDerivTensor (spodBasisMatrix T_bar U (z_s t))
        (spodDerivBasisMatrix dT_bar U (z_s t))
        (spodSecondDerivBasisMatrix ddT_bar U (z_s t))) (da_s t)) s := by
    simp only [spodNTransposeDerivTensor_def]
    exact cContractMid (cBilinEntry hWc hXc hVc hWc) hda_c
  have hM2'_Ddz : ContinuousOn (fun t ↦ spodTensorContractMid
      (spodM2DerivTensor (spodDerivBasisMatrix dT_bar U (z_s t))
        (spodSecondDerivBasisMatrix ddT_bar U (z_s t)))
      (spodAmpBlockDiag (a_s t) *ᵥ dz_s t)) s := by
    simp only [spodM2DerivTensor_def]
    exact cContractMid (cBilinEntry hWc hXc hWc hXc) (cMulVec hDc hdz_c)
  have hA1'_a : ContinuousOn (fun t ↦ spodTensorContractMid
      (spodA1DerivTensor A (spodBasisMatrix T_bar U (z_s t))
        (spodDerivBasisMatrix dT_bar U (z_s t))) (a_s t)) s := by
    simp only [spodA1DerivTensor_def]
    exact cContractMid
      (cBilinEntry hVc hWc (cMatMul (continuousOn_const (c := A)) hVc)
        (cMatMul (continuousOn_const (c := A)) hWc)) ha_c
  have hA2'_a : ContinuousOn (fun t ↦ spodTensorContractMid
      (spodA2DerivTensor A (spodBasisMatrix T_bar U (z_s t))
        (spodDerivBasisMatrix dT_bar U (z_s t))
        (spodSecondDerivBasisMatrix ddT_bar U (z_s t))) (a_s t)) s := by
    simp only [spodA2DerivTensor_def]
    exact cContractMid
      (cBilinEntry hWc hXc (cMatMul (continuousOn_const (c := A)) hVc)
        (cMatMul (continuousOn_const (c := A)) hWc)) ha_c
  have hD'_da : ContinuousOn
      (fun t ↦ spodTensorContractParam (spodAmpDerivTensor (ρ := ρ)) (da_s t)) s := by
    simpa only [spodTensorContractParam_spodAmpDerivTensor] using hDac
  have hDt'_da : ContinuousOn
      (fun t ↦ spodTensorContractParam (spodAmpTransposeDerivTensor (ρ := ρ)) (da_s t)) s := by
    simpa only [spodTensorContractParam_spodAmpTransposeDerivTensor] using cMatTr hDac
  have hVt'_Bu : ContinuousOn (fun t ↦ spodTensorContractMid
      (spodBasisTransposeDerivTensor (spodDerivBasisMatrix dT_bar U (z_s t)))
      (B *ᵥ u t)) s := by
    simp only [spodTensorContractMid_spodBasisTransposeDerivTensor]
    exact cAmpDiag (cMulVec (cMatTr hWc) hBuc)
  have hWt'_Bu : ContinuousOn (fun t ↦ spodTensorContractMid
      (spodDerivBasisTransposeDerivTensor (spodSecondDerivBasisMatrix ddT_bar U (z_s t)))
      (B *ᵥ u t)) s := by
    simp only [spodTensorContractMid_spodDerivBasisTransposeDerivTensor]
    exact cAmpDiag (cMulVec (cMatTr hXc) hBuc)
  have hE21 : ContinuousOn (fun t ↦ spodFrtoE21 (spodBasisMatrix T_bar U (z_s t))
      (spodDerivBasisMatrix dT_bar U (z_s t)) (spodSecondDerivBasisMatrix ddT_bar U (z_s t))
      A B (u t) (a_s t) (da_s t) (dz_s t)) s := by
    simp only [spodFrtoE21_def]
    exact (((((cMatMul hN'_dz hDc).add (cMatMul hNc hD'_da)).sub hM1'_da).sub hN'_Ddz).add
      hA1'_a).add hVt'_Bu
  have hE22 : ContinuousOn (fun t ↦ spodFrtoE22 (spodBasisMatrix T_bar U (z_s t))
      (spodDerivBasisMatrix dT_bar U (z_s t)) (spodSecondDerivBasisMatrix ddT_bar U (z_s t))
      A B (u t) (a_s t) (da_s t) (dz_s t)) s := by
    simp only [spodFrtoE22_def]
    exact ((((((cMatMul (cMatMul hDt'_da hM2c) hDc).add
      (cMatMul (cMatMul (cMatTr hDc) hM2'_dz) hDc)).add
      (cMatMul (cMatMul (cMatTr hDc) hM2c) hD'_da)).sub
      (cMatMul (cMatTr hDc) hNt'_da)).sub
      (cMatMul (cMatTr hDc) hM2'_Ddz)).add
      (cMatMul (cMatTr hDc) hA2'_a)).add
      (cMatMul (cMatTr hDc) hWt'_Bu)
  have hTrack : ContinuousOn (fun t ↦
      (C * spodTensorContractMid
          (spodBasisDerivTensor (spodDerivBasisMatrix dT_bar U (z_s t))) (a_s t))ᵀ *ᵥ
        (C *ᵥ (spodLift (spodBasisMatrix T_bar U (z_s t)) (a_s t) - q_d t))) s := by
    simp only [spodTensorContractMid_spodBasisDerivTensor, spodLift_def]
    exact cMulVec (cMatTr (cMatMul (continuousOn_const (c := C)) (cMatMul hWc hDc)))
      (cMulVec (continuousOn_const (c := C)) ((cMulVec hVc ha_c).sub hqd_c))
  simp only [spodFrtoAdjoint2Lhs_def]
  exact ((((cMulVec (cMatMul (cMatTr hDc) (cMatTr hNc)) hdasa_c).add
    (cMulVec (cMatMul (cMatMul (cMatTr hDc) (cMatTr hM2c)) hDc) hdzsa_c)).add
    (cMulVec (cMatTr hE21) hasa_c)).add (cMulVec (cMatTr hE22) hzsa_c)).add hTrack

private lemma hasDerivAt_spodCost_shift
    (C : Matrix p m ℝ) (T_bar dT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (q_d : ℝ → m → ℝ) (μ : ℝ) {t_f : ℝ} (htf : 0 ≤ t_f)
    {a_s : ℝ → Sigma ρ → ℝ} {z_s h : ℝ → κ → ℝ} {u : ℝ → n_c → ℝ}
    (hdT_c : ∀ k x y, Continuous (fun z ↦ dT_bar k z x y))
    (hT : ∀ k z x y, HasDerivAt (fun ξ ↦ T_bar k ξ x y) (dT_bar k z x y) z)
    (hqd_c : ContinuousOn q_d (Icc 0 t_f)) (hu_c : ContinuousOn u (Icc 0 t_f))
    (ha_c : ContinuousOn a_s (Icc 0 t_f))
    (hz_c : ContinuousOn z_s (Icc 0 t_f)) (hh_c : ContinuousOn h (Icc 0 t_f)) :
    HasDerivAt (fun ε : ℝ ↦ spodCost C T_bar U q_d μ t_f a_s (z_s + ε • h) u)
      (∫ t in (0 : ℝ)..t_f,
        dotProduct
          (C *ᵥ (spodLift (spodBasisMatrix T_bar U (z_s t)) (a_s t) - q_d t))
          (C *ᵥ (spodDerivBasisMatrix dT_bar U (z_s t) *ᵥ
            (spodAmpBlockDiag (a_s t) *ᵥ h t)))) 0 := by
  have hT_c : ∀ k x y, Continuous (fun z ↦ T_bar k z x y) := fun k x y ↦
    continuous_iff_continuousAt.mpr fun z ↦ (hT k z x y).continuousAt
  let F : ℝ → ℝ → ℝ := fun ε t ↦
    let Vε := spodBasisMatrix T_bar U (z_s t + ε • h t)
    dotProduct (C *ᵥ (spodLift Vε (a_s t) - q_d t)) (C *ᵥ (spodLift Vε (a_s t) - q_d t)) +
      μ * dotProduct (u t) (u t)
  let F' : ℝ → ℝ → ℝ := fun ε t ↦
    let Vε := spodBasisMatrix T_bar U (z_s t + ε • h t)
    let Wε := spodDerivBasisMatrix dT_bar U (z_s t + ε • h t)
    2 * dotProduct (C *ᵥ (spodLift Vε (a_s t) - q_d t))
      (C *ᵥ (Wε *ᵥ (spodAmpBlockDiag (a_s t) *ᵥ h t)))
  have hF_c : ∀ ε ∈ Metric.closedBall (0 : ℝ) 1, ContinuousOn (F ε) (Icc 0 t_f) := fun ε _ ↦ by
    have hzε := hz_c.add (hh_c.const_smul ε)
    have heε : ContinuousOn
        (fun t ↦ C *ᵥ (spodLift (spodBasisMatrix T_bar U (z_s t + ε • h t)) (a_s t) - q_d t))
        (Icc 0 t_f) := by
      simp only [spodLift_def]
      exact cMulVec (continuousOn_const (c := C))
        ((cMulVec (cSpodBasis T_bar U hT_c hzε) ha_c).sub hqd_c)
    exact (cDot heε heε).add ((cDot hu_c hu_c).const_mul μ)
  have hF'_c : ContinuousOn (fun q : ℝ × ℝ ↦ F' q.1 q.2)
      (Metric.closedBall (0 : ℝ) 1 ×ˢ Icc 0 t_f) := by
    let B₀ := Metric.closedBall (0 : ℝ) 1
    let S := B₀ ×ˢ Icc 0 t_f
    have hz_p := cPerturb2D hz_c hh_c B₀
    have hV_p := cSpodBasis T_bar U hT_c hz_p
    have hW_p := cSpodDerivBasis dT_bar U hdT_c hz_p
    have he_p : ContinuousOn
        (fun q : ℝ × ℝ ↦
          C *ᵥ (spodLift (spodBasisMatrix T_bar U (z_s q.2 + q.1 • h q.2)) (a_s q.2) - q_d q.2))
        S := by
      simp only [spodLift_def]
      exact cMulVec (continuousOn_const (c := C))
        ((cMulVec hV_p (cSnd ha_c B₀)).sub (cSnd hqd_c B₀))
    have hde_p := cMulVec (continuousOn_const (c := C))
      (cMulVec hW_p (cMulVec (cAmpDiag (cSnd ha_c B₀)) (cSnd hh_c B₀)))
    exact (cDot he_p hde_p).const_mul 2
  have hd_F : ∀ ε ∈ Metric.closedBall (0 : ℝ) 1, ∀ t ∈ Icc 0 t_f,
      HasDerivAt (fun ξ ↦ F ξ t) (F' ε t) ε := fun ε _ t _ ↦ by
    have hz_d := hasDerivAt_affine_perturb (z_s t) (h t) ε
    have hlift_d : HasDerivAt
        (fun ξ : ℝ ↦ spodLift (spodBasisMatrix T_bar U (z_s t + ξ • h t)) (a_s t))
        (spodDerivBasisMatrix dT_bar U (z_s t + ε • h t) *ᵥ
          (spodAmpBlockDiag (a_s t) *ᵥ h t)) ε := by
      simp only [spodLift_def]
      exact hasDerivAt_spodBasisMatrix_mulVec T_bar dT_bar U (a_s t) hz_d
        (fun k ↦ hT k ((z_s t + ε • h t) k))
    have he_d := hasDerivAt_const_mulVec C (hlift_d.sub_const (q_d t))
    have hsq_d := (hasDerivAt_dotProduct he_d he_d).add_const (μ * dotProduct (u t) (u t))
    refine hsq_d.congr_deriv ?_
    dsimp only [F']
    rw [dotProduct_comm
      (C *ᵥ (spodDerivBasisMatrix dT_bar U (z_s t + ε • h t) *ᵥ
        (spodAmpBlockDiag (a_s t) *ᵥ h t)))]
    ring
  have hint := (hasDerivAt_intervalIntegral_zero htf hF_c hF'_c hd_F).const_mul (1 / 2 : ℝ)
  have hfn : (fun ε : ℝ ↦ spodCost C T_bar U q_d μ t_f a_s (z_s + ε • h) u) =
      fun ε : ℝ ↦ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t_f, F ε t := by
    ext ε; rw [spodCost_def]; rfl
  rw [hfn]
  refine hint.congr_deriv ?_
  dsimp only [F']
  simp only [zero_smul, add_zero, intervalIntegral.integral_const_mul]
  ring

private def shiftConstrIntegrandDeriv
    (V W X : Matrix m (Sigma ρ) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    (u : n_c → ℝ) (a_s da_s : Sigma ρ → ℝ) (dz h dh : κ → ℝ)
    (a_sa : Sigma ρ → ℝ) (z_sa : κ → ℝ) : ℝ :=
  let D := spodAmpBlockDiag a_s
  dotProduct a_sa
      (spodTensorContractParam (spodM1DerivTensor V W) h *ᵥ da_s +
        (spodTensorContractParam (spodNDerivTensor V W X) h *ᵥ (D *ᵥ dz) +
          spodN V W *ᵥ (D *ᵥ dh)) -
        spodTensorContractParam (spodA1DerivTensor A V W) h *ᵥ a_s -
        spodTensorContractParam (spodBasisTransposeDerivTensor W) h *ᵥ (B *ᵥ u)) +
    dotProduct z_sa
      (Dᵀ *ᵥ (spodTensorContractParam (spodNTransposeDerivTensor V W X) h *ᵥ da_s) +
        Dᵀ *ᵥ (spodTensorContractParam (spodM2DerivTensor W X) h *ᵥ (D *ᵥ dz) +
          spodM2 W *ᵥ (D *ᵥ dh)) -
        Dᵀ *ᵥ (spodTensorContractParam (spodA2DerivTensor A V W X) h *ᵥ a_s) -
        Dᵀ *ᵥ (spodTensorContractParam (spodDerivBasisTransposeDerivTensor X) h *ᵥ (B *ᵥ u)))

private lemma hasDerivAt_spodConstr_shift
    (T_bar dT_bar ddT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ) {t_f : ℝ} (htf : 0 ≤ t_f)
    {a_s da_s : ℝ → Sigma ρ → ℝ} {z_s dz_s h dh : ℝ → κ → ℝ} {u : ℝ → n_c → ℝ}
    {a_sa : ℝ → Sigma ρ → ℝ} {z_sa : ℝ → κ → ℝ}
    (hddT_c : ∀ k x y, Continuous (fun z ↦ ddT_bar k z x y))
    (hT : ∀ k z x y, HasDerivAt (fun ξ ↦ T_bar k ξ x y) (dT_bar k z x y) z)
    (hdT : ∀ k z x y, HasDerivAt (fun ξ ↦ dT_bar k ξ x y) (ddT_bar k z x y) z)
    (hu_c : ContinuousOn u (Icc 0 t_f))
    (ha_c : ContinuousOn a_s (Icc 0 t_f)) (hda_c : ContinuousOn da_s (Icc 0 t_f))
    (hz_c : ContinuousOn z_s (Icc 0 t_f)) (hdz_c : ContinuousOn dz_s (Icc 0 t_f))
    (hh_c : ContinuousOn h (Icc 0 t_f)) (hdh_c : ContinuousOn dh (Icc 0 t_f))
    (hasa_c : ContinuousOn a_sa (Icc 0 t_f)) (hzsa_c : ContinuousOn z_sa (Icc 0 t_f)) :
    HasDerivAt
      (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..t_f,
        (let Vε := spodBasisMatrix T_bar U ((z_s + ε • h) t)
         let Wε := spodDerivBasisMatrix dT_bar U ((z_s + ε • h) t)
         let D := spodAmpBlockDiag (a_s t)
         dotProduct (a_sa t) (spodM1 Vε *ᵥ da_s t + (spodN Vε Wε * D) *ᵥ (dz_s + ε • dh) t -
            spodA1 A Vε *ᵥ a_s t - Vεᵀ *ᵥ (B *ᵥ u t)) +
          dotProduct (z_sa t) ((Dᵀ * (spodN Vε Wε)ᵀ) *ᵥ da_s t +
            (Dᵀ * spodM2 Wε * D) *ᵥ (dz_s + ε • dh) t -
            (Dᵀ * spodA2 A Vε Wε) *ᵥ a_s t - Dᵀ *ᵥ (Wεᵀ *ᵥ (B *ᵥ u t)))))
      (∫ t in (0 : ℝ)..t_f,
        shiftConstrIntegrandDeriv
          (spodBasisMatrix T_bar U (z_s t))
          (spodDerivBasisMatrix dT_bar U (z_s t))
          (spodSecondDerivBasisMatrix ddT_bar U (z_s t))
          A B (u t) (a_s t) (da_s t) (dz_s t) (h t) (dh t) (a_sa t) (z_sa t)) 0 := by
  have hT_c : ∀ k x y, Continuous (fun z ↦ T_bar k z x y) := fun k x y ↦
    continuous_iff_continuousAt.mpr fun z ↦ (hT k z x y).continuousAt
  have hdT_c : ∀ k x y, Continuous (fun z ↦ dT_bar k z x y) := fun k x y ↦
    continuous_iff_continuousAt.mpr fun z ↦ (hdT k z x y).continuousAt
  let G : ℝ → ℝ → ℝ := fun ε t ↦
    let Vε := spodBasisMatrix T_bar U (z_s t + ε • h t)
    let Wε := spodDerivBasisMatrix dT_bar U (z_s t + ε • h t)
    let D := spodAmpBlockDiag (a_s t)
    dotProduct (a_sa t) (spodM1 Vε *ᵥ da_s t + (spodN Vε Wε * D) *ᵥ (dz_s t + ε • dh t) -
        spodA1 A Vε *ᵥ a_s t - Vεᵀ *ᵥ (B *ᵥ u t)) +
      dotProduct (z_sa t) ((Dᵀ * (spodN Vε Wε)ᵀ) *ᵥ da_s t +
        (Dᵀ * spodM2 Wε * D) *ᵥ (dz_s t + ε • dh t) -
        (Dᵀ * spodA2 A Vε Wε) *ᵥ a_s t - Dᵀ *ᵥ (Wεᵀ *ᵥ (B *ᵥ u t)))
  let G' : ℝ → ℝ → ℝ := fun ε t ↦
    shiftConstrIntegrandDeriv
      (spodBasisMatrix T_bar U (z_s t + ε • h t))
      (spodDerivBasisMatrix dT_bar U (z_s t + ε • h t))
      (spodSecondDerivBasisMatrix ddT_bar U (z_s t + ε • h t))
      A B (u t) (a_s t) (da_s t) (dz_s t + ε • dh t) (h t) (dh t) (a_sa t) (z_sa t)
  have hG_c : ∀ ε ∈ Metric.closedBall (0 : ℝ) 1, ContinuousOn (G ε) (Icc 0 t_f) := fun ε _ ↦ by
    have hzε := hz_c.add (hh_c.const_smul ε)
    have hdzε := hdz_c.add (hdh_c.const_smul ε)
    have hVε := cSpodBasis T_bar U hT_c hzε
    have hWε := cSpodDerivBasis dT_bar U hdT_c hzε
    have hDc := cAmpDiag ha_c
    have hM1c : ContinuousOn
        (fun t ↦ spodM1 (spodBasisMatrix T_bar U (z_s t + ε • h t))) (Icc 0 t_f) := by
      simp only [spodM1_def]; exact cMatMul (cMatTr hVε) hVε
    have hM2c : ContinuousOn
        (fun t ↦ spodM2 (spodDerivBasisMatrix dT_bar U (z_s t + ε • h t))) (Icc 0 t_f) := by
      simp only [spodM2_def]; exact cMatMul (cMatTr hWε) hWε
    have hNc : ContinuousOn (fun t ↦ spodN (spodBasisMatrix T_bar U (z_s t + ε • h t))
        (spodDerivBasisMatrix dT_bar U (z_s t + ε • h t))) (Icc 0 t_f) := by
      simp only [spodN_def]; exact cMatMul (cMatTr hVε) hWε
    have hA1c : ContinuousOn
        (fun t ↦ spodA1 A (spodBasisMatrix T_bar U (z_s t + ε • h t))) (Icc 0 t_f) := by
      simp only [spodA1_def]; exact cMatMul (cMatMul (cMatTr hVε) (continuousOn_const (c := A))) hVε
    have hA2c : ContinuousOn (fun t ↦ spodA2 A (spodBasisMatrix T_bar U (z_s t + ε • h t))
        (spodDerivBasisMatrix dT_bar U (z_s t + ε • h t))) (Icc 0 t_f) := by
      simp only [spodA2_def]; exact cMatMul (cMatMul (cMatTr hWε) (continuousOn_const (c := A))) hVε
    have hBuc := cMulVec (continuousOn_const (c := B)) hu_c
    exact (cDot hasa_c ((((cMulVec hM1c hda_c).add (cMulVec (cMatMul hNc hDc) hdzε)).sub
      (cMulVec hA1c ha_c)).sub (cMulVec (cMatTr hVε) hBuc))).add
      (cDot hzsa_c ((((cMulVec (cMatMul (cMatTr hDc) (cMatTr hNc)) hda_c).add
        (cMulVec (cMatMul (cMatMul (cMatTr hDc) hM2c) hDc) hdzε)).sub
        (cMulVec (cMatMul (cMatTr hDc) hA2c) ha_c)).sub
        (cMulVec (cMatTr hDc) (cMulVec (cMatTr hWε) hBuc))))
  have hG'_c : ContinuousOn (fun q : ℝ × ℝ ↦ G' q.1 q.2)
      (Metric.closedBall (0 : ℝ) 1 ×ˢ Icc 0 t_f) := by
    let B₀ := Metric.closedBall (0 : ℝ) 1
    let S := B₀ ×ˢ Icc 0 t_f
    have hz_p := cPerturb2D hz_c hh_c B₀
    have hdz_p := cPerturb2D hdz_c hdh_c B₀
    have hV_p := cSpodBasis T_bar U hT_c hz_p
    have hW_p := cSpodDerivBasis dT_bar U hdT_c hz_p
    have hX_p := cSpodSecondDerivBasis ddT_bar U hddT_c hz_p
    have hD_p := cAmpDiag (cSnd ha_c B₀)
    have hBu_p := cMulVec (continuousOn_const (c := B)) (cSnd hu_c B₀)
    have hNc_p : ContinuousOn (fun q : ℝ × ℝ ↦
        spodN (spodBasisMatrix T_bar U (z_s q.2 + q.1 • h q.2))
          (spodDerivBasisMatrix dT_bar U (z_s q.2 + q.1 • h q.2))) S := by
      simp only [spodN_def]; exact cMatMul (cMatTr hV_p) hW_p
    have hM2c_p : ContinuousOn (fun q : ℝ × ℝ ↦
        spodM2 (spodDerivBasisMatrix dT_bar U (z_s q.2 + q.1 • h q.2))) S := by
      simp only [spodM2_def]; exact cMatMul (cMatTr hW_p) hW_p
    have hM1' : ContinuousOn (fun q : ℝ × ℝ ↦ spodTensorContractParam
        (spodM1DerivTensor (spodBasisMatrix T_bar U (z_s q.2 + q.1 • h q.2))
          (spodDerivBasisMatrix dT_bar U (z_s q.2 + q.1 • h q.2))) (h q.2)) S := by
      simp only [spodM1DerivTensor_def]
      exact cContractParam (cBilinEntry hV_p hW_p hV_p hW_p) (cSnd hh_c B₀)
    have hN' : ContinuousOn (fun q : ℝ × ℝ ↦ spodTensorContractParam
        (spodNDerivTensor (spodBasisMatrix T_bar U (z_s q.2 + q.1 • h q.2))
          (spodDerivBasisMatrix dT_bar U (z_s q.2 + q.1 • h q.2))
          (spodSecondDerivBasisMatrix ddT_bar U (z_s q.2 + q.1 • h q.2))) (h q.2)) S := by
      simp only [spodNDerivTensor_def]
      exact cContractParam (cBilinEntry hV_p hW_p hW_p hX_p) (cSnd hh_c B₀)
    have hA1' : ContinuousOn (fun q : ℝ × ℝ ↦ spodTensorContractParam
        (spodA1DerivTensor A (spodBasisMatrix T_bar U (z_s q.2 + q.1 • h q.2))
          (spodDerivBasisMatrix dT_bar U (z_s q.2 + q.1 • h q.2))) (h q.2)) S := by
      simp only [spodA1DerivTensor_def]
      exact cContractParam
        (cBilinEntry hV_p hW_p (cMatMul (continuousOn_const (c := A)) hV_p)
          (cMatMul (continuousOn_const (c := A)) hW_p)) (cSnd hh_c B₀)
    have hVt' : ContinuousOn (fun q : ℝ × ℝ ↦ spodTensorContractParam
        (spodBasisTransposeDerivTensor (spodDerivBasisMatrix dT_bar U (z_s q.2 + q.1 • h q.2)))
        (h q.2)) S :=
      cContractParam (cBasisTrEntry hW_p) (cSnd hh_c B₀)
    have hNt' : ContinuousOn (fun q : ℝ × ℝ ↦ spodTensorContractParam
        (spodNTransposeDerivTensor (spodBasisMatrix T_bar U (z_s q.2 + q.1 • h q.2))
          (spodDerivBasisMatrix dT_bar U (z_s q.2 + q.1 • h q.2))
          (spodSecondDerivBasisMatrix ddT_bar U (z_s q.2 + q.1 • h q.2))) (h q.2)) S := by
      simp only [spodNTransposeDerivTensor_def]
      exact cContractParam (cBilinEntry hW_p hX_p hV_p hW_p) (cSnd hh_c B₀)
    have hM2' : ContinuousOn (fun q : ℝ × ℝ ↦ spodTensorContractParam
        (spodM2DerivTensor (spodDerivBasisMatrix dT_bar U (z_s q.2 + q.1 • h q.2))
          (spodSecondDerivBasisMatrix ddT_bar U (z_s q.2 + q.1 • h q.2))) (h q.2)) S := by
      simp only [spodM2DerivTensor_def]
      exact cContractParam (cBilinEntry hW_p hX_p hW_p hX_p) (cSnd hh_c B₀)
    have hA2' : ContinuousOn (fun q : ℝ × ℝ ↦ spodTensorContractParam
        (spodA2DerivTensor A (spodBasisMatrix T_bar U (z_s q.2 + q.1 • h q.2))
          (spodDerivBasisMatrix dT_bar U (z_s q.2 + q.1 • h q.2))
          (spodSecondDerivBasisMatrix ddT_bar U (z_s q.2 + q.1 • h q.2))) (h q.2)) S := by
      simp only [spodA2DerivTensor_def]
      exact cContractParam
        (cBilinEntry hW_p hX_p (cMatMul (continuousOn_const (c := A)) hV_p)
          (cMatMul (continuousOn_const (c := A)) hW_p)) (cSnd hh_c B₀)
    have hWt' : ContinuousOn (fun q : ℝ × ℝ ↦ spodTensorContractParam
        (spodDerivBasisTransposeDerivTensor
          (spodSecondDerivBasisMatrix ddT_bar U (z_s q.2 + q.1 • h q.2)))
        (h q.2)) S := by
      simp only [spodDerivBasisTransposeDerivTensor_def, ← spodBasisTransposeDerivTensor_def]
      exact cContractParam (cBasisTrEntry hX_p) (cSnd hh_c B₀)
    dsimp only [G', shiftConstrIntegrandDeriv]
    exact (cDot (cSnd hasa_c B₀)
      ((((cMulVec hM1' (cSnd hda_c B₀)).add
        ((cMulVec hN' (cMulVec hD_p hdz_p)).add
          (cMulVec hNc_p (cMulVec hD_p (cSnd hdh_c B₀))))).sub
        (cMulVec hA1' (cSnd ha_c B₀))).sub (cMulVec hVt' hBu_p))).add
      (cDot (cSnd hzsa_c B₀)
        ((((cMulVec (cMatTr hD_p) (cMulVec hNt' (cSnd hda_c B₀))).add
          (cMulVec (cMatTr hD_p)
            ((cMulVec hM2' (cMulVec hD_p hdz_p)).add
              (cMulVec hM2c_p (cMulVec hD_p (cSnd hdh_c B₀)))))).sub
          (cMulVec (cMatTr hD_p) (cMulVec hA2' (cSnd ha_c B₀)))).sub
          (cMulVec (cMatTr hD_p) (cMulVec hWt' hBu_p))))
  have hd_G : ∀ ε ∈ Metric.closedBall (0 : ℝ) 1, ∀ t ∈ Icc 0 t_f,
      HasDerivAt (fun ξ ↦ G ξ t) (G' ε t) ε := fun ε _ t _ ↦ by
    let D := spodAmpBlockDiag (a_s t)
    have hz_d := hasDerivAt_affine_perturb (z_s t) (h t) ε
    have hdz_d := hasDerivAt_affine_perturb (dz_s t) (dh t) ε
    have hDdz_d := hasDerivAt_const_mulVec D hdz_d
    have hT_ε := fun k ↦ hT k ((z_s t + ε • h t) k)
    have hdT_ε := fun k ↦ hdT k ((z_s t + ε • h t) k)
    have hd1 := hasDerivAt_spodM1_mulVec T_bar dT_bar U hz_d hT_ε (da_s t)
    have hd2 := hasDerivAt_dynBilin
      (hasDerivAt_spodN_mulVec T_bar dT_bar ddT_bar U hz_d hT_ε hdT_ε) hDdz_d
    have hd3 := hasDerivAt_spodA1_mulVec A T_bar dT_bar U hz_d hT_ε (a_s t)
    have hd4 := hasDerivAt_spodBasisMatrix_transpose_mulVec T_bar dT_bar U hz_d hT_ε (B *ᵥ u t)
    have hd5 := hasDerivAt_const_mulVec Dᵀ
      (hasDerivAt_spodN_transpose_mulVec T_bar dT_bar ddT_bar U hz_d hT_ε hdT_ε (da_s t))
    have hd6 := hasDerivAt_const_mulVec Dᵀ
      (hasDerivAt_dynBilin (hasDerivAt_spodM2_mulVec dT_bar ddT_bar U hz_d hdT_ε) hDdz_d)
    have hd7 := hasDerivAt_const_mulVec Dᵀ
      (hasDerivAt_spodA2_mulVec A T_bar dT_bar ddT_bar U hz_d hT_ε hdT_ε (a_s t))
    have hd8 := hasDerivAt_const_mulVec Dᵀ
      (hasDerivAt_spodDerivBasisMatrix_transpose_mulVec dT_bar ddT_bar U hz_d hdT_ε (B *ᵥ u t))
    have hrow1 := ((hd1.add hd2).sub hd3).sub hd4
    have hrow2 := ((hd5.add hd6).sub hd7).sub hd8
    have hfn : (fun ξ ↦ G ξ t) = fun ξ ↦
        let Vξ := spodBasisMatrix T_bar U (z_s t + ξ • h t)
        let Wξ := spodDerivBasisMatrix dT_bar U (z_s t + ξ • h t)
        dotProduct (a_sa t) (spodM1 Vξ *ᵥ da_s t + spodN Vξ Wξ *ᵥ (D *ᵥ (dz_s t + ξ • dh t)) -
            spodA1 A Vξ *ᵥ a_s t - Vξᵀ *ᵥ (B *ᵥ u t)) +
          dotProduct (z_sa t) (Dᵀ *ᵥ ((spodN Vξ Wξ)ᵀ *ᵥ da_s t) +
            Dᵀ *ᵥ (spodM2 Wξ *ᵥ (D *ᵥ (dz_s t + ξ • dh t))) -
            Dᵀ *ᵥ (spodA2 A Vξ Wξ *ᵥ a_s t) - Dᵀ *ᵥ (Wξᵀ *ᵥ (B *ᵥ u t))) := by
      ext ξ; dsimp only [G, D]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hfn]
    refine ((hasDerivAt_dotProduct (hasDerivAt_const ε (a_sa t)) hrow1).add
      (hasDerivAt_dotProduct (hasDerivAt_const ε (z_sa t)) hrow2)).congr_deriv ?_
    simp only [zero_dotProduct, zero_add]; rfl
  have hint := hasDerivAt_intervalIntegral_zero htf hG_c hG'_c hd_G
  simpa only [G, G', Pi.add_apply, Pi.smul_apply, zero_smul, add_zero] using hint

/-- Directional derivative of `spodFrtoLagrangian` with respect to shift-trajectory variations
`(z_s + ε • h, dz_s + ε • dh)` at `ε = 0`. -/
theorem hasDerivAt_spodFrtoLagrangian_shift [∀ k, DecidableEq (ρ k)]
    (C : Matrix p m ℝ) (T_bar dT_bar ddT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    (q_d : ℝ → m → ℝ) (μ : ℝ) {t_f : ℝ} (htf : 0 ≤ t_f)
    {a_s da_s : ℝ → Sigma ρ → ℝ} {z_s dz_s h dh : ℝ → κ → ℝ} {u : ℝ → n_c → ℝ}
    {a_sa da_sa : ℝ → Sigma ρ → ℝ} {z_sa dz_sa : ℝ → κ → ℝ}
    (hddT_c : ∀ k x y, Continuous (fun z ↦ ddT_bar k z x y))
    (hT : ∀ k z x y, HasDerivAt (fun ξ ↦ T_bar k ξ x y) (dT_bar k z x y) z)
    (hdT : ∀ k z x y, HasDerivAt (fun ξ ↦ dT_bar k ξ x y) (ddT_bar k z x y) z)
    (hqd_c : ContinuousOn q_d (Icc 0 t_f)) (hu_c : ContinuousOn u (Icc 0 t_f))
    (hda_c : ContinuousOn da_s (Icc 0 t_f))
    (hdz_c : ContinuousOn dz_s (Icc 0 t_f)) (hdh_c : ContinuousOn dh (Icc 0 t_f))
    (hdasa_c : ContinuousOn da_sa (Icc 0 t_f)) (hdzsa_c : ContinuousOn dz_sa (Icc 0 t_f))
    (ha : ∀ t ∈ Icc 0 t_f, HasDerivAt a_s (da_s t) t)
    (hz : ∀ t ∈ Icc 0 t_f, HasDerivAt z_s (dz_s t) t)
    (hh : ∀ t ∈ Icc 0 t_f, HasDerivAt h (dh t) t)
    (hasa : ∀ t ∈ Icc 0 t_f, HasDerivAt a_sa (da_sa t) t)
    (hzsa : ∀ t ∈ Icc 0 t_f, HasDerivAt z_sa (dz_sa t) t) :
    HasDerivAt (fun ε : ℝ ↦ spodFrtoLagrangian C T_bar dT_bar U A B q_d μ t_f
        a_s da_s (z_s + ε • h) (dz_s + ε • dh) u a_sa z_sa)
      ((∫ t in (0 : ℝ)..t_f,
          dotProduct (spodFrtoAdjoint2Lhs C T_bar dT_bar ddT_bar U A B (q_d t) (u t)
            (a_s t) (da_s t) (z_s t) (dz_s t) (a_sa t) (da_sa t) (z_sa t) (dz_sa t)) (h t)) -
        (dotProduct (((spodAmpBlockDiag (a_s t_f))ᵀ *
              (spodN (spodBasisMatrix T_bar U (z_s t_f))
                (spodDerivBasisMatrix dT_bar U (z_s t_f)))ᵀ) *ᵥ a_sa t_f +
            ((spodAmpBlockDiag (a_s t_f))ᵀ *
              (spodM2 (spodDerivBasisMatrix dT_bar U (z_s t_f)))ᵀ *
              spodAmpBlockDiag (a_s t_f)) *ᵥ z_sa t_f) (h t_f) -
         dotProduct (((spodAmpBlockDiag (a_s 0))ᵀ *
              (spodN (spodBasisMatrix T_bar U (z_s 0))
                (spodDerivBasisMatrix dT_bar U (z_s 0)))ᵀ) *ᵥ a_sa 0 +
            ((spodAmpBlockDiag (a_s 0))ᵀ *
              (spodM2 (spodDerivBasisMatrix dT_bar U (z_s 0)))ᵀ *
              spodAmpBlockDiag (a_s 0)) *ᵥ z_sa 0) (h 0))) 0 := by
  have hT_c : ∀ k x y, Continuous (fun z ↦ T_bar k z x y) := fun k x y ↦
    continuous_iff_continuousAt.mpr fun z ↦ (hT k z x y).continuousAt
  have hdT_c : ∀ k x y, Continuous (fun z ↦ dT_bar k z x y) := fun k x y ↦
    continuous_iff_continuousAt.mpr fun z ↦ (hdT k z x y).continuousAt
  have ha_c : ContinuousOn a_s (Icc 0 t_f) := fun t ht ↦ (ha t ht).continuousAt.continuousWithinAt
  have hz_c : ContinuousOn z_s (Icc 0 t_f) := fun t ht ↦ (hz t ht).continuousAt.continuousWithinAt
  have hh_c : ContinuousOn h (Icc 0 t_f) := fun t ht ↦ (hh t ht).continuousAt.continuousWithinAt
  have hasa_c : ContinuousOn a_sa (Icc 0 t_f) :=
    fun t ht ↦ (hasa t ht).continuousAt.continuousWithinAt
  have hzsa_c : ContinuousOn z_sa (Icc 0 t_f) :=
    fun t ht ↦ (hzsa t ht).continuousAt.continuousWithinAt
  have hVc := cSpodBasis T_bar U hT_c hz_c
  have hWc := cSpodDerivBasis dT_bar U hdT_c hz_c
  have hXc := cSpodSecondDerivBasis ddT_bar U hddT_c hz_c
  have hDc := cAmpDiag ha_c
  have hDac := cAmpDiag hda_c
  have hM2c :
      ContinuousOn (fun t ↦ spodM2 (spodDerivBasisMatrix dT_bar U (z_s t))) (Icc 0 t_f) := by
    simp only [spodM2_def]; exact cMatMul (cMatTr hWc) hWc
  have hNc : ContinuousOn (fun t ↦ spodN (spodBasisMatrix T_bar U (z_s t))
      (spodDerivBasisMatrix dT_bar U (z_s t))) (Icc 0 t_f) := by
    simp only [spodN_def]; exact cMatMul (cMatTr hVc) hWc
  have hcost_d := hasDerivAt_spodCost_shift C T_bar dT_bar U q_d μ htf
    hdT_c hT hqd_c hu_c ha_c hz_c hh_c
  have hconstr_d := hasDerivAt_spodConstr_shift T_bar dT_bar ddT_bar U A B htf
    hddT_c hT hdT hu_c ha_c hda_c hz_c hdz_c hh_c hdh_c hasa_c hzsa_c
  let e_s := fun t ↦
    dotProduct (C *ᵥ (spodLift (spodBasisMatrix T_bar U (z_s t)) (a_s t) - q_d t))
      (C *ᵥ (spodDerivBasisMatrix dT_bar U (z_s t) *ᵥ (spodAmpBlockDiag (a_s t) *ᵥ h t)))
  let c_dh := fun t ↦
    let V := spodBasisMatrix T_bar U (z_s t); let W := spodDerivBasisMatrix dT_bar U (z_s t)
    let D := spodAmpBlockDiag (a_s t)
    dotProduct (a_sa t) ((spodN V W * D) *ᵥ dh t) +
      dotProduct (z_sa t) ((Dᵀ * spodM2 W * D) *ᵥ dh t)
  let c_nodh := fun t ↦
    let V := spodBasisMatrix T_bar U (z_s t); let W := spodDerivBasisMatrix dT_bar U (z_s t)
    let X := spodSecondDerivBasisMatrix ddT_bar U (z_s t); let D := spodAmpBlockDiag (a_s t)
    dotProduct (a_sa t)
        (spodTensorContractParam (spodM1DerivTensor V W) (h t) *ᵥ da_s t +
          spodTensorContractParam (spodNDerivTensor V W X) (h t) *ᵥ (D *ᵥ dz_s t) -
          spodTensorContractParam (spodA1DerivTensor A V W) (h t) *ᵥ a_s t -
          spodTensorContractParam (spodBasisTransposeDerivTensor W) (h t) *ᵥ (B *ᵥ u t)) +
      dotProduct (z_sa t)
        (Dᵀ *ᵥ (spodTensorContractParam (spodNTransposeDerivTensor V W X) (h t) *ᵥ da_s t) +
          Dᵀ *ᵥ (spodTensorContractParam (spodM2DerivTensor W X) (h t) *ᵥ (D *ᵥ dz_s t)) -
          Dᵀ *ᵥ (spodTensorContractParam (spodA2DerivTensor A V W X) (h t) *ᵥ a_s t) -
          Dᵀ *ᵥ (spodTensorContractParam (spodDerivBasisTransposeDerivTensor X) (h t) *ᵥ
            (B *ᵥ u t)))
  let B_shift := fun t ↦
    let V := spodBasisMatrix T_bar U (z_s t); let W := spodDerivBasisMatrix dT_bar U (z_s t)
    let D := spodAmpBlockDiag (a_s t)
    dotProduct (a_sa t) ((spodN V W * D) *ᵥ h t) +
      dotProduct (z_sa t) ((Dᵀ * spodM2 W * D) *ᵥ h t)
  let c_ibp := fun t ↦
    let V := spodBasisMatrix T_bar U (z_s t); let W := spodDerivBasisMatrix dT_bar U (z_s t)
    let X := spodSecondDerivBasisMatrix ddT_bar U (z_s t); let D := spodAmpBlockDiag (a_s t)
    dotProduct (da_sa t) ((spodN V W * D) *ᵥ h t) +
      dotProduct (a_sa t)
        ((spodTensorContractParam (spodNDerivTensor V W X) (dz_s t) * D) *ᵥ h t) +
      dotProduct (a_sa t)
        ((spodN V W * spodTensorContractParam spodAmpDerivTensor (da_s t)) *ᵥ h t) +
      dotProduct (dz_sa t) ((Dᵀ * spodM2 W * D) *ᵥ h t) +
      dotProduct (z_sa t)
        ((spodTensorContractParam spodAmpTransposeDerivTensor (da_s t) * spodM2 W * D) *ᵥ h t) +
      dotProduct (z_sa t)
        ((Dᵀ * spodTensorContractParam (spodM2DerivTensor W X) (dz_s t) * D) *ᵥ h t) +
      dotProduct (z_sa t)
        ((Dᵀ * spodM2 W * spodTensorContractParam spodAmpDerivTensor (da_s t)) *ᵥ h t)
  have he_i : IntervalIntegrable e_s volume 0 t_f := by
    have he₀_c : ContinuousOn
        (fun t ↦ C *ᵥ (spodLift (spodBasisMatrix T_bar U (z_s t)) (a_s t) - q_d t))
        (Icc 0 t_f) := by
      simp only [spodLift_def]
      exact cMulVec (continuousOn_const (c := C)) ((cMulVec hVc ha_c).sub hqd_c)
    exact (cDot he₀_c (cMulVec (continuousOn_const (c := C))
      (cMulVec hWc (cMulVec hDc hh_c)))).intervalIntegrable_of_Icc (μ := volume) htf
  have hc_dh_i : IntervalIntegrable c_dh volume 0 t_f :=
    ((cDot hasa_c (cMulVec (cMatMul hNc hDc) hdh_c)).add
      (cDot hzsa_c (cMulVec (cMatMul (cMatMul (cMatTr hDc) hM2c) hDc)
        hdh_c))).intervalIntegrable_of_Icc (μ := volume) htf
  have hc_nodh_i : IntervalIntegrable c_nodh volume 0 t_f := by
    have hBuc := cMulVec (continuousOn_const (c := B)) hu_c
    have hM1' : ContinuousOn (fun t ↦ spodTensorContractParam
        (spodM1DerivTensor (spodBasisMatrix T_bar U (z_s t))
          (spodDerivBasisMatrix dT_bar U (z_s t))) (h t)) (Icc 0 t_f) := by
      simp only [spodM1DerivTensor_def]; exact cContractParam (cBilinEntry hVc hWc hVc hWc) hh_c
    have hN' : ContinuousOn (fun t ↦ spodTensorContractParam
        (spodNDerivTensor (spodBasisMatrix T_bar U (z_s t))
          (spodDerivBasisMatrix dT_bar U (z_s t))
          (spodSecondDerivBasisMatrix ddT_bar U (z_s t))) (h t)) (Icc 0 t_f) := by
      simp only [spodNDerivTensor_def]; exact cContractParam (cBilinEntry hVc hWc hWc hXc) hh_c
    have hA1' : ContinuousOn (fun t ↦ spodTensorContractParam
        (spodA1DerivTensor A (spodBasisMatrix T_bar U (z_s t))
          (spodDerivBasisMatrix dT_bar U (z_s t))) (h t)) (Icc 0 t_f) := by
      simp only [spodA1DerivTensor_def]
      exact cContractParam (cBilinEntry hVc hWc (cMatMul (continuousOn_const (c := A)) hVc)
        (cMatMul (continuousOn_const (c := A)) hWc)) hh_c
    have hVt' := cContractParam (cBasisTrEntry hWc) hh_c
    have hNt' : ContinuousOn (fun t ↦ spodTensorContractParam
        (spodNTransposeDerivTensor (spodBasisMatrix T_bar U (z_s t))
          (spodDerivBasisMatrix dT_bar U (z_s t))
          (spodSecondDerivBasisMatrix ddT_bar U (z_s t))) (h t)) (Icc 0 t_f) := by
      simp only [spodNTransposeDerivTensor_def]
      exact cContractParam (cBilinEntry hWc hXc hVc hWc) hh_c
    have hM2' : ContinuousOn (fun t ↦ spodTensorContractParam
        (spodM2DerivTensor (spodDerivBasisMatrix dT_bar U (z_s t))
          (spodSecondDerivBasisMatrix ddT_bar U (z_s t))) (h t)) (Icc 0 t_f) := by
      simp only [spodM2DerivTensor_def]; exact cContractParam (cBilinEntry hWc hXc hWc hXc) hh_c
    have hA2' : ContinuousOn (fun t ↦ spodTensorContractParam
        (spodA2DerivTensor A (spodBasisMatrix T_bar U (z_s t))
          (spodDerivBasisMatrix dT_bar U (z_s t))
          (spodSecondDerivBasisMatrix ddT_bar U (z_s t))) (h t)) (Icc 0 t_f) := by
      simp only [spodA2DerivTensor_def]
      exact cContractParam (cBilinEntry hWc hXc (cMatMul (continuousOn_const (c := A)) hVc)
        (cMatMul (continuousOn_const (c := A)) hWc)) hh_c
    have hWt' : ContinuousOn (fun t ↦ spodTensorContractParam
        (spodDerivBasisTransposeDerivTensor (spodSecondDerivBasisMatrix ddT_bar U (z_s t)))
        (h t)) (Icc 0 t_f) := by
      simp only [spodDerivBasisTransposeDerivTensor_def, ← spodBasisTransposeDerivTensor_def]
      exact cContractParam (cBasisTrEntry hXc) hh_c
    exact ((cDot hasa_c ((((cMulVec hM1' hda_c).add (cMulVec hN' (cMulVec hDc hdz_c))).sub
        (cMulVec hA1' ha_c)).sub (cMulVec hVt' hBuc))).add
      (cDot hzsa_c ((((cMulVec (cMatTr hDc) (cMulVec hNt' hda_c)).add
        (cMulVec (cMatTr hDc) (cMulVec hM2' (cMulVec hDc hdz_c)))).sub
        (cMulVec (cMatTr hDc) (cMulVec hA2' ha_c))).sub
        (cMulVec (cMatTr hDc) (cMulVec hWt' hBuc))))).intervalIntegrable_of_Icc (μ := volume) htf
  have hc_ibp_i : IntervalIntegrable c_ibp volume 0 t_f := by
    have hN'_dz : ContinuousOn (fun t ↦ spodTensorContractParam
        (spodNDerivTensor (spodBasisMatrix T_bar U (z_s t))
          (spodDerivBasisMatrix dT_bar U (z_s t))
          (spodSecondDerivBasisMatrix ddT_bar U (z_s t))) (dz_s t)) (Icc 0 t_f) := by
      simp only [spodNDerivTensor_def]; exact cContractParam (cBilinEntry hVc hWc hWc hXc) hdz_c
    have hM2'_dz : ContinuousOn (fun t ↦ spodTensorContractParam
        (spodM2DerivTensor (spodDerivBasisMatrix dT_bar U (z_s t))
          (spodSecondDerivBasisMatrix ddT_bar U (z_s t))) (dz_s t)) (Icc 0 t_f) := by
      simp only [spodM2DerivTensor_def]; exact cContractParam (cBilinEntry hWc hXc hWc hXc) hdz_c
    have hD' : ContinuousOn
        (fun t ↦ spodTensorContractParam (spodAmpDerivTensor (ρ := ρ)) (da_s t)) (Icc 0 t_f) := by
      simpa only [spodTensorContractParam_spodAmpDerivTensor] using hDac
    have hDt' : ContinuousOn
        (fun t ↦ spodTensorContractParam (spodAmpTransposeDerivTensor (ρ := ρ)) (da_s t))
        (Icc 0 t_f) := by
      simpa only [spodTensorContractParam_spodAmpTransposeDerivTensor] using cMatTr hDac
    exact (((((((cDot hdasa_c (cMulVec (cMatMul hNc hDc) hh_c)).add
      (cDot hasa_c (cMulVec (cMatMul hN'_dz hDc) hh_c))).add
      (cDot hasa_c (cMulVec (cMatMul hNc hD') hh_c))).add
      (cDot hdzsa_c (cMulVec (cMatMul (cMatMul (cMatTr hDc) hM2c) hDc) hh_c))).add
      (cDot hzsa_c (cMulVec (cMatMul (cMatMul hDt' hM2c) hDc) hh_c))).add
      (cDot hzsa_c (cMulVec (cMatMul (cMatMul (cMatTr hDc) hM2'_dz) hDc) hh_c))).add
      (cDot hzsa_c (cMulVec (cMatMul (cMatMul (cMatTr hDc) hM2c) hD')
        hh_c))).intervalIntegrable_of_Icc (μ := volume) htf
  have hB_deriv : ∀ t ∈ uIcc 0 t_f, HasDerivAt B_shift (c_ibp t + c_dh t) t := fun t ht ↦ by
    have ht' : t ∈ Icc 0 t_f := uIcc_of_le htf ▸ ht
    let dD := spodTensorContractParam (spodAmpDerivTensor (ρ := ρ)) (da_s t)
    let dDt := spodTensorContractParam (spodAmpTransposeDerivTensor (ρ := ρ)) (da_s t)
    have hDh : HasDerivAt (fun s ↦ spodAmpBlockDiag (a_s s) *ᵥ h s)
        (dD *ᵥ h t + spodAmpBlockDiag (a_s t) *ᵥ dh t) t := by
      have hdD_eq : spodAmpBlockDiag (da_s t) = dD :=
        (spodTensorContractParam_spodAmpDerivTensor (da_s t)).symm
      rw [← hdD_eq]
      exact hasDerivAt_dynBilin (fun v₀ ↦ hasDerivAt_spodAmpBlockDiag_mulVec (ha t ht') v₀)
        (hh t ht')
    have hDt_mv : ∀ v₀ : Sigma ρ → ℝ,
        HasDerivAt (fun s ↦ (spodAmpBlockDiag (a_s s))ᵀ *ᵥ v₀) (dDt *ᵥ v₀) t := fun v₀ ↦ by
      have hdDt_eq : (spodAmpBlockDiag (da_s t))ᵀ = dDt :=
        (spodTensorContractParam_spodAmpTransposeDerivTensor (da_s t)).symm
      rw [← hdDt_eq]; exact hasDerivAt_transpose_spodAmpBlockDiag_mulVec (ha t ht') v₀
    have hNDh := hasDerivAt_dynBilin
      (hasDerivAt_spodN_mulVec T_bar dT_bar ddT_bar U (hz t ht')
        (fun k ↦ hT k (z_s t k)) (fun k ↦ hdT k (z_s t k))) hDh
    have hM2Dh := hasDerivAt_dynBilin
      (hasDerivAt_spodM2_mulVec dT_bar ddT_bar U (hz t ht') (fun k ↦ hdT k (z_s t k))) hDh
    have hDM2Dh := hasDerivAt_dynBilin hDt_mv hM2Dh
    have hfn : B_shift = fun s ↦
        dotProduct (a_sa s) (spodN (spodBasisMatrix T_bar U (z_s s))
            (spodDerivBasisMatrix dT_bar U (z_s s)) *ᵥ (spodAmpBlockDiag (a_s s) *ᵥ h s)) +
          dotProduct (z_sa s) ((spodAmpBlockDiag (a_s s))ᵀ *ᵥ
            (spodM2 (spodDerivBasisMatrix dT_bar U (z_s s)) *ᵥ
              (spodAmpBlockDiag (a_s s) *ᵥ h s))) := by
      ext s; simp only [B_shift, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hfn]
    refine ((hasDerivAt_dotProduct (hasa t ht') hNDh).add
      (hasDerivAt_dotProduct (hzsa t ht') hDM2Dh)).congr_deriv ?_
    dsimp only [c_ibp, c_dh, dD, dDt]
    simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc, dotProduct_add]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hB_deriv (hc_ibp_i.add hc_dh_i)
  rw [intervalIntegral.integral_add hc_ibp_i hc_dh_i] at hftc
  have hconstr_split :
      (∫ t in (0 : ℝ)..t_f,
        shiftConstrIntegrandDeriv
          (spodBasisMatrix T_bar U (z_s t))
          (spodDerivBasisMatrix dT_bar U (z_s t))
          (spodSecondDerivBasisMatrix ddT_bar U (z_s t))
          A B (u t) (a_s t) (da_s t) (dz_s t) (h t) (dh t) (a_sa t) (z_sa t)) =
      (∫ t in (0 : ℝ)..t_f, c_dh t) + ∫ t in (0 : ℝ)..t_f, c_nodh t := by
    rw [← intervalIntegral.integral_add hc_dh_i hc_nodh_i]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [shiftConstrIntegrandDeriv, c_dh, c_nodh]
    simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc, dotProduct_add,
      dotProduct_sub]
    ring
  have hbnd : ∀ t : ℝ, B_shift t =
      dotProduct (((spodAmpBlockDiag (a_s t))ᵀ *
            (spodN (spodBasisMatrix T_bar U (z_s t))
              (spodDerivBasisMatrix dT_bar U (z_s t)))ᵀ) *ᵥ a_sa t +
          ((spodAmpBlockDiag (a_s t))ᵀ *
            (spodM2 (spodDerivBasisMatrix dT_bar U (z_s t)))ᵀ *
            spodAmpBlockDiag (a_s t)) *ᵥ z_sa t) (h t) := fun t ↦ by
    simp only [B_shift, dot_mulVec_tr, Matrix.transpose_mul, Matrix.transpose_transpose,
      ← Matrix.mul_assoc, add_dotProduct]
  have hpomb : ∫ t in (0 : ℝ)..t_f, (e_s t + c_ibp t - c_nodh t) =
      ∫ t in (0 : ℝ)..t_f,
        dotProduct (spodFrtoAdjoint2Lhs C T_bar dT_bar ddT_bar U A B (q_d t) (u t)
          (a_s t) (da_s t) (z_s t) (dz_s t) (a_sa t) (da_sa t) (z_sa t) (dz_sa t)) (h t) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [e_s, c_ibp, c_nodh]
    rw [spodFrtoAdjoint2Lhs_def]
    have hda_tr :
        dotProduct (da_sa t)
          ((spodN (spodBasisMatrix T_bar U (z_s t))
              (spodDerivBasisMatrix dT_bar U (z_s t)) *
            spodAmpBlockDiag (a_s t)) *ᵥ h t) =
        dotProduct
          (((spodAmpBlockDiag (a_s t))ᵀ *
            (spodN (spodBasisMatrix T_bar U (z_s t))
              (spodDerivBasisMatrix dT_bar U (z_s t)))ᵀ) *ᵥ da_sa t) (h t) := by
      rw [dot_mulVec_tr, Matrix.transpose_mul]
    have hdz_tr :
        dotProduct (dz_sa t)
          (((spodAmpBlockDiag (a_s t))ᵀ *
            spodM2 (spodDerivBasisMatrix dT_bar U (z_s t)) *
            spodAmpBlockDiag (a_s t)) *ᵥ h t) =
        dotProduct
          (((spodAmpBlockDiag (a_s t))ᵀ *
            (spodM2 (spodDerivBasisMatrix dT_bar U (z_s t)))ᵀ *
            spodAmpBlockDiag (a_s t)) *ᵥ dz_sa t) (h t) := by
      rw [dot_mulVec_tr, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        ← Matrix.mul_assoc]
    rw [hda_tr, hdz_tr]
    simp only [add_dotProduct, ← dot_mulVec_tr]
    rw [spodFrtoE21_def, spodFrtoE22_def, spodTensorContractMid_spodBasisDerivTensor]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
      ← spodTensorContractMid_mulVec, dotProduct_add, dotProduct_sub]
    ring
  have hint_split : (∫ t in (0 : ℝ)..t_f, e_s t) -
      ((∫ t in (0 : ℝ)..t_f, c_dh t) + ∫ t in (0 : ℝ)..t_f, c_nodh t) =
      (∫ t in (0 : ℝ)..t_f, (e_s t + c_ibp t - c_nodh t)) - (B_shift t_f - B_shift 0) := by
    rw [intervalIntegral.integral_sub (he_i.add hc_ibp_i) hc_nodh_i,
      intervalIntegral.integral_add he_i hc_ibp_i]
    linarith [hftc]
  have hlagr : (fun ε : ℝ ↦ spodFrtoLagrangian C T_bar dT_bar U A B q_d μ t_f
      a_s da_s (z_s + ε • h) (dz_s + ε • dh) u a_sa z_sa) =
      fun ε : ℝ ↦ spodCost C T_bar U q_d μ t_f a_s (z_s + ε • h) u -
        ∫ t in (0 : ℝ)..t_f,
          (let Vε := spodBasisMatrix T_bar U ((z_s + ε • h) t)
           let Wε := spodDerivBasisMatrix dT_bar U ((z_s + ε • h) t)
           let D := spodAmpBlockDiag (a_s t)
           dotProduct (a_sa t) (spodM1 Vε *ᵥ da_s t + (spodN Vε Wε * D) *ᵥ (dz_s + ε • dh) t -
              spodA1 A Vε *ᵥ a_s t - Vεᵀ *ᵥ (B *ᵥ u t)) +
            dotProduct (z_sa t) ((Dᵀ * (spodN Vε Wε)ᵀ) *ᵥ da_s t +
              (Dᵀ * spodM2 Wε * D) *ᵥ (dz_s + ε • dh) t -
              (Dᵀ * spodA2 A Vε Wε) *ᵥ a_s t - Dᵀ *ᵥ (Wεᵀ *ᵥ (B *ᵥ u t)))) := by
    ext ε; exact spodFrtoLagrangian_def C T_bar dT_bar U A B q_d μ t_f _ _ _ _ _ _ _
  rw [hlagr]
  exact (hcost_d.sub hconstr_d).congr_deriv
    (by rw [hconstr_split, hint_split, hpomb, hbnd t_f, hbnd 0])

/-- **Shift Stationarity Equivalence**: for `0 < t_f`, `spodFrtoLagrangian` is stationary at
`ε = 0` along all smooth shift perturbations `h` with `h 0 = 0` if and only if
`IsSpodFrtoAdjoint2At` holds on `[0, t_f]` and `IsSpodFrtoTerminal2` holds at `t_f`. -/
theorem spodFrto_shift_stationarity_iff [∀ k, DecidableEq (ρ k)]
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
    (∀ h : ℝ → κ → ℝ, ContDiff ℝ ∞ h → h 0 = 0 →
      HasDerivAt (fun ε : ℝ ↦ spodFrtoLagrangian C T_bar dT_bar U A B q_d μ t_f
          a_s da_s (z_s + ε • h) (dz_s + ε • deriv h) u a_sa z_sa) 0 0) ↔
      (∀ t ∈ Icc 0 t_f, IsSpodFrtoAdjoint2At C T_bar dT_bar ddT_bar U A B (q_d t) (u t)
        (a_s t) (da_s t) (z_s t) (dz_s t) (a_sa t) (da_sa t) (z_sa t) (dz_sa t)) ∧
        IsSpodFrtoTerminal2 T_bar dT_bar U (a_s t_f) (z_s t_f) (a_sa t_f) (z_sa t_f) := by
  have hT_c : ∀ k x y, Continuous (fun z ↦ T_bar k z x y) := fun k x y ↦
    continuous_iff_continuousAt.mpr fun z ↦ (hT k z x y).continuousAt
  have hdT_c : ∀ k x y, Continuous (fun z ↦ dT_bar k z x y) := fun k x y ↦
    continuous_iff_continuousAt.mpr fun z ↦ (hdT k z x y).continuousAt
  have hg_c : ContinuousOn (fun t ↦ spodFrtoAdjoint2Lhs C T_bar dT_bar ddT_bar U A B
      (q_d t) (u t) (a_s t) (da_s t) (z_s t) (dz_s t)
      (a_sa t) (da_sa t) (z_sa t) (dz_sa t)) (Icc 0 t_f) :=
    continuousOn_spodFrtoAdjoint2Lhs C T_bar dT_bar ddT_bar U A B hT_c hdT_c hddT_c
      hqd_c hu_c (fun t ht ↦ (ha t ht).continuousAt.continuousWithinAt) hda_c
      (fun t ht ↦ (hz t ht).continuousAt.continuousWithinAt) hdz_c
      (fun t ht ↦ (hasa t ht).continuousAt.continuousWithinAt) hdasa_c
      (fun t ht ↦ (hzsa t ht).continuousAt.continuousWithinAt) hdzsa_c
  have hderiv_for_smooth : ∀ h : ℝ → κ → ℝ, ContDiff ℝ ∞ h → h 0 = 0 →
      HasDerivAt (fun ε : ℝ ↦ spodFrtoLagrangian C T_bar dT_bar U A B q_d μ t_f
          a_s da_s (z_s + ε • h) (dz_s + ε • deriv h) u a_sa z_sa)
        ((∫ t in (0 : ℝ)..t_f,
            dotProduct (spodFrtoAdjoint2Lhs C T_bar dT_bar ddT_bar U A B (q_d t) (u t)
              (a_s t) (da_s t) (z_s t) (dz_s t) (a_sa t) (da_sa t) (z_sa t) (dz_sa t)) (h t)) -
          dotProduct (((spodAmpBlockDiag (a_s t_f))ᵀ *
              (spodN (spodBasisMatrix T_bar U (z_s t_f))
                (spodDerivBasisMatrix dT_bar U (z_s t_f)))ᵀ) *ᵥ a_sa t_f +
            ((spodAmpBlockDiag (a_s t_f))ᵀ *
              (spodM2 (spodDerivBasisMatrix dT_bar U (z_s t_f)))ᵀ *
              spodAmpBlockDiag (a_s t_f)) *ᵥ z_sa t_f) (h t_f)) 0 := fun h hh hh0 ↦ by
    have hdh_c : ContinuousOn (deriv h) (Icc 0 t_f) :=
      (hh.continuous_deriv (by simp)).continuousOn
    have hh_d : ∀ t ∈ Icc 0 t_f, HasDerivAt h (deriv h t) t := fun t _ ↦
      (hh.differentiable (by simp) t).hasDerivAt
    have hd := hasDerivAt_spodFrtoLagrangian_shift C T_bar dT_bar ddT_bar U A B q_d μ htf.le
      hddT_c hT hdT hqd_c hu_c hda_c hdz_c hdh_c hdasa_c hdzsa_c ha hz hh_d hasa hzsa
    rw [hh0, dotProduct_zero, sub_zero] at hd; exact hd
  have hiff : (∀ h : ℝ → κ → ℝ, ContDiff ℝ ∞ h → h 0 = 0 →
      HasDerivAt (fun ε : ℝ ↦ spodFrtoLagrangian C T_bar dT_bar U A B q_d μ t_f
          a_s da_s (z_s + ε • h) (dz_s + ε • deriv h) u a_sa z_sa) 0 0) ↔
      (∀ h : ℝ → κ → ℝ, ContDiff ℝ ∞ h → h 0 = 0 →
        (∫ t in (0 : ℝ)..t_f,
            dotProduct (spodFrtoAdjoint2Lhs C T_bar dT_bar ddT_bar U A B (q_d t) (u t)
              (a_s t) (da_s t) (z_s t) (dz_s t) (a_sa t) (da_sa t) (z_sa t) (dz_sa t)) (h t)) -
          dotProduct (((spodAmpBlockDiag (a_s t_f))ᵀ *
              (spodN (spodBasisMatrix T_bar U (z_s t_f))
                (spodDerivBasisMatrix dT_bar U (z_s t_f)))ᵀ) *ᵥ a_sa t_f +
            ((spodAmpBlockDiag (a_s t_f))ᵀ *
              (spodM2 (spodDerivBasisMatrix dT_bar U (z_s t_f)))ᵀ *
              spodAmpBlockDiag (a_s t_f)) *ᵥ z_sa t_f) (h t_f) = 0) :=
    ⟨fun H h hh hh0 ↦ (hderiv_for_smooth h hh hh0).unique (H h hh hh0),
     fun H h hh hh0 ↦ (hderiv_for_smooth h hh hh0).congr_deriv (H h hh hh0)⟩
  rw [hiff, eq_zero_and_boundary_of_smooth_variation htf hg_c]
  simp only [isSpodFrtoAdjoint2At_iff, isSpodFrtoTerminal2_iff, add_eq_zero_iff_eq_neg]

end ShiftVariation

/-! ### 3. Control Variation and Fundamental Variational Lemma -/

section ControlVariation

variable {m n_c p κ : Type*} {ρ : κ → Type*}
  [Fintype m] [Fintype p] [Fintype κ] [∀ k, Fintype (ρ k)] [DecidableEq κ]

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

private lemma eq_zero_of_smooth_variation {ι : Type*} [Fintype ι]
    {t_f : ℝ} (htf : 0 < t_f) {g : ℝ → ι → ℝ} (hg : ContinuousOn g (Icc 0 t_f)) :
    (∀ h : ℝ → ι → ℝ, ContDiff ℝ ∞ h →
      ∫ t in (0 : ℝ)..t_f, dotProduct (g t) (h t) = 0) ↔
      ∀ t ∈ Icc 0 t_f, g t = 0 := by
  refine ⟨fun hvar ↦ eq_zero_on_Icc_of_smooth_cpt_variation htf hg
    (fun h hh _ _ ↦ hvar h hh), fun hg0 h _ ↦ ?_⟩
  trans ∫ _ in (0 : ℝ)..t_f, (0 : ℝ)
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [hg0 t (uIcc_of_le htf.le ▸ ht), zero_dotProduct]
  · exact intervalIntegral.integral_zero

private lemma continuousOn_spodFrtoGrad
    (T_bar dT_bar : κ → ℝ → Matrix m m ℝ) (U : ∀ k, Matrix m (ρ k) ℝ)
    (B : Matrix m n_c ℝ) (μ : ℝ)
    {a_s : ℝ → Sigma ρ → ℝ} {z_s : ℝ → κ → ℝ} {u : ℝ → n_c → ℝ}
    {a_sa : ℝ → Sigma ρ → ℝ} {z_sa : ℝ → κ → ℝ} {s : Set ℝ}
    (hT_c : ∀ k x y, Continuous (fun z ↦ T_bar k z x y))
    (hdT_c : ∀ k x y, Continuous (fun z ↦ dT_bar k z x y))
    (ha_c : ContinuousOn a_s s) (hz_c : ContinuousOn z_s s) (hu_c : ContinuousOn u s)
    (hasa_c : ContinuousOn a_sa s) (hzsa_c : ContinuousOn z_sa s) :
    ContinuousOn (spodFrtoGrad T_bar dT_bar U B μ a_s z_s u a_sa z_sa) s := by
  have hVc := cSpodBasis T_bar U hT_c hz_c
  have hWc := cSpodDerivBasis dT_bar U hdT_c hz_c
  have hDc := cAmpDiag ha_c
  have hfn : spodFrtoGrad T_bar dT_bar U B μ a_s z_s u a_sa z_sa = fun t ↦
      μ • u t + Bᵀ *ᵥ (spodBasisMatrix T_bar U (z_s t) *ᵥ a_sa t) +
        Bᵀ *ᵥ (spodDerivBasisMatrix dT_bar U (z_s t) *ᵥ
          (spodAmpBlockDiag (a_s t) *ᵥ z_sa t)) := by
    ext t i; simp only [spodFrtoGrad_apply]
  rw [hfn]
  exact ((continuousOn_const (c := μ).smul hu_c).add
    (cMulVec (continuousOn_const (c := Bᵀ)) (cMulVec hVc hasa_c))).add
    (cMulVec (continuousOn_const (c := Bᵀ)) (cMulVec hWc (cMulVec hDc hzsa_c)))

/-- Directional derivative of `spodFrtoLagrangian` with respect to control perturbations
`u + ε • h` at `ε = 0`. -/
theorem hasDerivAt_spodFrtoLagrangian_control [Fintype n_c]
    (C : Matrix p m ℝ) (T_bar dT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    (q_d : ℝ → m → ℝ) (μ : ℝ) {t_f : ℝ} (htf : 0 ≤ t_f)
    {a_s da_s : ℝ → Sigma ρ → ℝ} {z_s dz_s : ℝ → κ → ℝ} {u h : ℝ → n_c → ℝ}
    {a_sa : ℝ → Sigma ρ → ℝ} {z_sa : ℝ → κ → ℝ}
    (hT_c : ∀ k x y, Continuous (fun z ↦ T_bar k z x y))
    (hdT_c : ∀ k x y, Continuous (fun z ↦ dT_bar k z x y))
    (hqd_c : ContinuousOn q_d (Icc 0 t_f)) (ha_c : ContinuousOn a_s (Icc 0 t_f))
    (hda_c : ContinuousOn da_s (Icc 0 t_f)) (hz_c : ContinuousOn z_s (Icc 0 t_f))
    (hdz_c : ContinuousOn dz_s (Icc 0 t_f)) (hu_c : ContinuousOn u (Icc 0 t_f))
    (hh_c : ContinuousOn h (Icc 0 t_f)) (hasa_c : ContinuousOn a_sa (Icc 0 t_f))
    (hzsa_c : ContinuousOn z_sa (Icc 0 t_f)) :
    HasDerivAt (fun ε : ℝ ↦ spodFrtoLagrangian C T_bar dT_bar U A B q_d μ t_f
        a_s da_s z_s dz_s (u + ε • h) a_sa z_sa)
      (∫ t in (0 : ℝ)..t_f,
        dotProduct (spodFrtoGrad T_bar dT_bar U B μ a_s z_s u a_sa z_sa t) (h t)) 0 := by
  have hVc := cSpodBasis T_bar U hT_c hz_c
  have hWc := cSpodDerivBasis dT_bar U hdT_c hz_c
  have hDc := cAmpDiag ha_c
  have hM1c : ContinuousOn (fun t ↦ spodM1 (spodBasisMatrix T_bar U (z_s t))) (Icc 0 t_f) := by
    simp only [spodM1_def]; exact cMatMul (cMatTr hVc) hVc
  have hM2c :
      ContinuousOn (fun t ↦ spodM2 (spodDerivBasisMatrix dT_bar U (z_s t))) (Icc 0 t_f) := by
    simp only [spodM2_def]; exact cMatMul (cMatTr hWc) hWc
  have hNc : ContinuousOn (fun t ↦ spodN (spodBasisMatrix T_bar U (z_s t))
      (spodDerivBasisMatrix dT_bar U (z_s t))) (Icc 0 t_f) := by
    simp only [spodN_def]; exact cMatMul (cMatTr hVc) hWc
  have hA1c : ContinuousOn (fun t ↦ spodA1 A (spodBasisMatrix T_bar U (z_s t))) (Icc 0 t_f) := by
    simp only [spodA1_def]; exact cMatMul (cMatMul (cMatTr hVc) (continuousOn_const (c := A))) hVc
  have hA2c : ContinuousOn (fun t ↦ spodA2 A (spodBasisMatrix T_bar U (z_s t))
      (spodDerivBasisMatrix dT_bar U (z_s t))) (Icc 0 t_f) := by
    simp only [spodA2_def]; exact cMatMul (cMatMul (cMatTr hWc) (continuousOn_const (c := A))) hVc
  have hBuc := cMulVec (continuousOn_const (c := B)) hu_c
  have hBhc := cMulVec (continuousOn_const (c := B)) hh_c
  let e₀ := fun t ↦ C *ᵥ (spodLift (spodBasisMatrix T_bar U (z_s t)) (a_s t) - q_d t)
  have he₀_c : ContinuousOn e₀ (Icc 0 t_f) := by
    dsimp only [e₀]; simp only [spodLift_def]
    exact cMulVec (continuousOn_const (c := C)) ((cMulVec hVc ha_c).sub hqd_c)
  let c₀ := fun t ↦
    let V := spodBasisMatrix T_bar U (z_s t); let W := spodDerivBasisMatrix dT_bar U (z_s t)
    let D := spodAmpBlockDiag (a_s t)
    dotProduct (a_sa t) (spodM1 V *ᵥ da_s t + (spodN V W * D) *ᵥ dz_s t -
        spodA1 A V *ᵥ a_s t - Vᵀ *ᵥ (B *ᵥ u t)) +
      dotProduct (z_sa t) ((Dᵀ * (spodN V W)ᵀ) *ᵥ da_s t + (Dᵀ * spodM2 W * D) *ᵥ dz_s t -
        (Dᵀ * spodA2 A V W) *ᵥ a_s t - Dᵀ *ᵥ (Wᵀ *ᵥ (B *ᵥ u t)))
  let c₁ := fun t ↦
    let V := spodBasisMatrix T_bar U (z_s t); let W := spodDerivBasisMatrix dT_bar U (z_s t)
    let D := spodAmpBlockDiag (a_s t);
    -dotProduct (a_sa t) (Vᵀ *ᵥ (B *ᵥ h t)) - dotProduct (z_sa t) (Dᵀ *ᵥ (Wᵀ *ᵥ (B *ᵥ h t)))
  have hc₀_i : IntervalIntegrable c₀ volume 0 t_f :=
    (((cDot hasa_c ((((cMulVec hM1c hda_c).add (cMulVec (cMatMul hNc hDc) hdz_c)).sub
      (cMulVec hA1c ha_c)).sub (cMulVec (cMatTr hVc) hBuc))).add
      (cDot hzsa_c ((((cMulVec (cMatMul (cMatTr hDc) (cMatTr hNc)) hda_c).add
        (cMulVec (cMatMul (cMatMul (cMatTr hDc) hM2c) hDc) hdz_c)).sub
        (cMulVec (cMatMul (cMatTr hDc) hA2c) ha_c)).sub
        (cMulVec (cMatTr hDc) (cMulVec (cMatTr hWc) hBuc))))).intervalIntegrable_of_Icc
      (μ := volume) htf)
  have hc₁_i : IntervalIntegrable c₁ volume 0 t_f :=
    (((cDot hasa_c (cMulVec (cMatTr hVc) hBhc)).neg).sub
      (cDot hzsa_c (cMulVec (cMatTr hDc)
        (cMulVec (cMatTr hWc) hBhc)))).intervalIntegrable_of_Icc (μ := volume) htf
  have hcost_d : HasDerivAt
      (fun ε : ℝ ↦ spodCost C T_bar U q_d μ t_f a_s z_s (u + ε • h))
      (∫ t in (0 : ℝ)..t_f, μ * dotProduct (u t) (h t)) 0 := by
    have hfn : (fun ε : ℝ ↦ spodCost C T_bar U q_d μ t_f a_s z_s (u + ε • h)) =
        fun ε : ℝ ↦ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t_f,
          ((dotProduct (e₀ t) (e₀ t) + μ * dotProduct (u t) (u t)) +
            ε * (2 * (μ * dotProduct (u t) (h t))) + ε ^ 2 * (μ * dotProduct (h t) (h t))) := by
      ext ε; rw [spodCost_def]; congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [e₀, Pi.add_apply, Pi.smul_apply]
      rw [dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul, dotProduct_smul,
        smul_dotProduct, smul_dotProduct, dotProduct_comm (h t) (u t)]
      simp only [smul_eq_mul]; ring
    rw [hfn]
    have hd := (hasDerivAt_integral_quad
      (((cDot he₀_c he₀_c).add ((cDot hu_c hu_c).const_mul μ)).intervalIntegrable_of_Icc
        (μ := volume) htf)
      ((((cDot hu_c hh_c).const_mul μ).const_mul 2).intervalIntegrable_of_Icc (μ := volume) htf)
      (((cDot hh_c hh_c).const_mul μ).intervalIntegrable_of_Icc (μ := volume) htf)).const_mul
        (1 / 2 : ℝ)
    rw [intervalIntegral.integral_const_mul] at hd
    exact hd.congr_deriv (by ring)
  have hconstr_d : HasDerivAt
      (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..t_f,
        (let V := spodBasisMatrix T_bar U (z_s t); let W := spodDerivBasisMatrix dT_bar U (z_s t)
         let D := spodAmpBlockDiag (a_s t)
         dotProduct (a_sa t) (spodM1 V *ᵥ da_s t + (spodN V W * D) *ᵥ dz_s t -
            spodA1 A V *ᵥ a_s t - Vᵀ *ᵥ (B *ᵥ (u + ε • h) t)) +
          dotProduct (z_sa t) ((Dᵀ * (spodN V W)ᵀ) *ᵥ da_s t + (Dᵀ * spodM2 W * D) *ᵥ dz_s t -
            (Dᵀ * spodA2 A V W) *ᵥ a_s t - Dᵀ *ᵥ (Wᵀ *ᵥ (B *ᵥ (u + ε • h) t)))))
      (∫ t in (0 : ℝ)..t_f, c₁ t) 0 := by
    have hq := hasDerivAt_integral_quad hc₀_i hc₁_i (intervalIntegrable_const (c := (0 : ℝ)))
    refine hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ ?_)
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [c₀, c₁, Pi.add_apply, Pi.smul_apply]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    ring
  have hlagr : (fun ε : ℝ ↦ spodFrtoLagrangian C T_bar dT_bar U A B q_d μ t_f
      a_s da_s z_s dz_s (u + ε • h) a_sa z_sa) =
      fun ε : ℝ ↦ spodCost C T_bar U q_d μ t_f a_s z_s (u + ε • h) -
        ∫ t in (0 : ℝ)..t_f,
          (let V := spodBasisMatrix T_bar U (z_s t); let W := spodDerivBasisMatrix dT_bar U (z_s t)
           let D := spodAmpBlockDiag (a_s t)
           dotProduct (a_sa t) (spodM1 V *ᵥ da_s t + (spodN V W * D) *ᵥ dz_s t -
              spodA1 A V *ᵥ a_s t - Vᵀ *ᵥ (B *ᵥ (u + ε • h) t)) +
            dotProduct (z_sa t) ((Dᵀ * (spodN V W)ᵀ) *ᵥ da_s t +
              (Dᵀ * spodM2 W * D) *ᵥ dz_s t -
              (Dᵀ * spodA2 A V W) *ᵥ a_s t - Dᵀ *ᵥ (Wᵀ *ᵥ (B *ᵥ (u + ε • h) t)))) := by
    ext ε; exact spodFrtoLagrangian_def C T_bar dT_bar U A B q_d μ t_f _ _ _ _ _ _ _
  rw [hlagr]
  refine (hcost_d.sub hconstr_d).congr_deriv ?_
  have hmu_i : IntervalIntegrable (fun t ↦ μ * dotProduct (u t) (h t)) volume 0 t_f :=
    ((cDot hu_c hh_c).const_mul μ).intervalIntegrable_of_Icc (μ := volume) htf
  rw [← intervalIntegral.integral_sub hmu_i hc₁_i]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  dsimp only [c₁]
  rw [spodFrtoGrad_apply]
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [dot_mulVec_tr (spodBasisMatrix T_bar U (z_s t))ᵀ, Matrix.transpose_transpose,
    dot_mulVec_tr B, dot_mulVec_tr (spodAmpBlockDiag (a_s t))ᵀ, Matrix.transpose_transpose,
    dot_mulVec_tr (spodDerivBasisMatrix dT_bar U (z_s t))ᵀ, Matrix.transpose_transpose,
    dot_mulVec_tr B]
  ring

/-- **Control Stationarity Equivalence**: for `0 < t_f`, `spodFrtoLagrangian` is stationary at
`ε = 0` along all smooth control perturbations `h` if and only if `spodFrtoGrad ... t = 0`
for all `t ∈ [0, t_f]`. -/
theorem spodFrto_control_stationarity_iff [Fintype n_c]
    (C : Matrix p m ℝ) (T_bar dT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    (q_d : ℝ → m → ℝ) (μ : ℝ) {t_f : ℝ} (htf : 0 < t_f)
    {a_s da_s : ℝ → Sigma ρ → ℝ} {z_s dz_s : ℝ → κ → ℝ} {u : ℝ → n_c → ℝ}
    {a_sa : ℝ → Sigma ρ → ℝ} {z_sa : ℝ → κ → ℝ}
    (hT_c : ∀ k x y, Continuous (fun z ↦ T_bar k z x y))
    (hdT_c : ∀ k x y, Continuous (fun z ↦ dT_bar k z x y))
    (hqd_c : ContinuousOn q_d (Icc 0 t_f)) (ha_c : ContinuousOn a_s (Icc 0 t_f))
    (hda_c : ContinuousOn da_s (Icc 0 t_f)) (hz_c : ContinuousOn z_s (Icc 0 t_f))
    (hdz_c : ContinuousOn dz_s (Icc 0 t_f)) (hu_c : ContinuousOn u (Icc 0 t_f))
    (hasa_c : ContinuousOn a_sa (Icc 0 t_f)) (hzsa_c : ContinuousOn z_sa (Icc 0 t_f)) :
    (∀ h : ℝ → n_c → ℝ, ContDiff ℝ ∞ h →
      HasDerivAt (fun ε : ℝ ↦ spodFrtoLagrangian C T_bar dT_bar U A B q_d μ t_f
          a_s da_s z_s dz_s (u + ε • h) a_sa z_sa) 0 0) ↔
      ∀ t ∈ Icc 0 t_f, spodFrtoGrad T_bar dT_bar U B μ a_s z_s u a_sa z_sa t = 0 := by
  have hg_c := continuousOn_spodFrtoGrad T_bar dT_bar U B μ hT_c hdT_c ha_c hz_c hu_c hasa_c hzsa_c
  have hderiv : ∀ h : ℝ → n_c → ℝ, ContDiff ℝ ∞ h →
      HasDerivAt (fun ε : ℝ ↦ spodFrtoLagrangian C T_bar dT_bar U A B q_d μ t_f
          a_s da_s z_s dz_s (u + ε • h) a_sa z_sa)
        (∫ t in (0 : ℝ)..t_f,
          dotProduct (spodFrtoGrad T_bar dT_bar U B μ a_s z_s u a_sa z_sa t) (h t)) 0 :=
    fun h hh ↦ hasDerivAt_spodFrtoLagrangian_control C T_bar dT_bar U A B q_d μ htf.le
      hT_c hdT_c hqd_c ha_c hda_c hz_c hdz_c hu_c hh.continuous.continuousOn hasa_c hzsa_c
  have hiff : (∀ h : ℝ → n_c → ℝ, ContDiff ℝ ∞ h →
      HasDerivAt (fun ε : ℝ ↦ spodFrtoLagrangian C T_bar dT_bar U A B q_d μ t_f
          a_s da_s z_s dz_s (u + ε • h) a_sa z_sa) 0 0) ↔
      (∀ h : ℝ → n_c → ℝ, ContDiff ℝ ∞ h →
        ∫ t in (0 : ℝ)..t_f,
          dotProduct (spodFrtoGrad T_bar dT_bar U B μ a_s z_s u a_sa z_sa t) (h t) = 0) :=
    ⟨fun H h hh ↦ (hderiv h hh).unique (H h hh),
     fun H h hh ↦ (hderiv h hh).congr_deriv (H h hh)⟩
  rw [hiff, eq_zero_of_smooth_variation htf hg_c]

end ControlVariation

end Papers.arxiv_2412_18950
