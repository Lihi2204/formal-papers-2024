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
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2412_18950.SpodFrtoVariational

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Basic

/-!
# FRTO Constrained Cost Sensitivity and Local-Minimum Optimality Necessity

Formalization of constrained cost sensitivity along `C^2` feasible sPOD-Galerkin state-control
curves and first-order local-minimum optimality necessity (`OC^{FRTO}_{sPOD-G}`) in Section 3.2
(`\label{ssec:sPOD-G}`, lines 409–488) of Breiten, Burela, and Schulze (`arXiv:2412.18950v1`).

## Main declarations

- Constrained cost sensitivity: `hasDerivAt_spodCost_of_ode_curve`.
- Constrained first-order optimality necessity: `isSpodFrtoOptimality_of_isLocalMin`.

## Source correspondence

Anchored to `template.tex` (`arXiv:2412.18950v1`, lines 409–488):
- `\label{eq_def:sPOD_galerkin_linear_Lagr}`–`\label{eq_def:OC_FRTO_sPODG_5}`:
  `hasDerivAt_spodCost_of_ode_curve`, `isSpodFrtoOptimality_of_isLocalMin`.

## Formalization Notes

See `SpodFrtoOptimality.lean` and `README.md#formalization-notes` for the Section 3.2
display-equation typographical
notes; the variational identities `spodFrto_amp_ibp_eq` (from `SpodFrtoVariational.lean`) and the
shift integration-by-parts identity derive `spodFrtoAdjoint1Lhs` and `spodFrtoAdjoint2Lhs` directly,
yielding exact cancellation of state variations along feasible curves in
`hasDerivAt_spodCost_of_ode_curve`.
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

private lemma cSnd {α : Type*} [TopologicalSpace α] {f : ℝ → α} {I : Set ℝ}
    (hf : ContinuousOn f I) (B : Set ℝ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ f q.2) (B ×ˢ I) :=
  hf.comp continuous_snd.continuousOn mapsTo_snd_prod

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

private lemma cBasisTrEntry {X m κ : Type*} {ρ : κ → Type*} [TopologicalSpace X] [DecidableEq κ]
    {W : X → Matrix m (Sigma ρ) ℝ} {s : Set X} (hW : ContinuousOn W s)
    (idx : Sigma ρ) (x : m) (k : κ) :
    ContinuousOn (fun p ↦ spodBasisTransposeDerivTensor (W p) idx x k) s := by
  simp only [spodBasisTransposeDerivTensor_apply]; split_ifs
  · exact (continuousOn_pi.mp ((continuousOn_pi.mp hW) x)) idx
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

private lemma hasDerivAt_const_mulVec {α β : Type*} [Fintype β] (M : Matrix α β ℝ)
    {v : ℝ → β → ℝ} {dv : β → ℝ} {t : ℝ} (hv : HasDerivAt v dv t) :
    HasDerivAt (fun s ↦ M *ᵥ v s) (M *ᵥ dv) t := by
  rw [hasDerivAt_pi]; intro i
  rw [show (fun s ↦ (M *ᵥ v s) i) = fun s ↦ ∑ j : β, M i j * v s j by
    ext s; simp [Matrix.mulVec, dotProduct]]
  convert HasDerivAt.fun_sum (fun j (_ : j ∈ Finset.univ) ↦
    (hasDerivAt_pi.mp hv j).const_mul (M i j)) using 1
  simp [Matrix.mulVec, dotProduct]

private lemma dot_mulVec_tr {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (x : α → ℝ) (y : β → ℝ) :
    dotProduct x (M *ᵥ y) = dotProduct (Mᵀ *ᵥ x) y := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma hasDerivAt_intervalIntegral_zero {t_f : ℝ} (htf : 0 ≤ t_f) {F F' : ℝ → ℝ → ℝ}
    (hF : ∀ ε ∈ Metric.closedBall (0 : ℝ) 1, ContinuousOn (F ε) (Icc 0 t_f))
    (hF' : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2) (Metric.closedBall (0 : ℝ) 1 ×ˢ Icc 0 t_f))
    (hd : ∀ ε ∈ Metric.closedBall (0 : ℝ) 1, ∀ t ∈ Icc 0 t_f,
      HasDerivAt (fun ξ ↦ F ξ t) (F' ε t) ε) :
    HasDerivAt (fun ε ↦ ∫ t in (0 : ℝ)..t_f, F ε t) (∫ t in (0 : ℝ)..t_f, F' 0 t) 0 := by
  obtain ⟨C₀, hC₀⟩ :=
    ((isCompact_closedBall (0 : ℝ) 1).prod isCompact_Icc).exists_bound_of_continuousOn hF'
  have hs : Metric.closedBall (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.closedBall_mem_nhds 0 one_pos
  have h0_mem : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) 1 := Metric.mem_closedBall_self zero_le_one
  have hF0_i := (hF 0 h0_mem).intervalIntegrable_of_Icc (μ := volume) htf
  have hF'0_m : AEStronglyMeasurable (F' 0) (volume.restrict (uIoc 0 t_f)) :=
    uIoc_of_le htf ▸ ((hF'.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht ↦ ⟨h0_mem, ht⟩).intervalIntegrable_of_Icc (μ := volume) htf).aestronglyMeasurable
  have hF_m : ∀ᶠ ε in 𝓝 (0 : ℝ), AEStronglyMeasurable (F ε) (volume.restrict (uIoc 0 t_f)) :=
    Filter.eventually_of_mem hs fun ε hε ↦
      uIoc_of_le htf ▸ ((hF ε hε).intervalIntegrable_of_Icc (μ := volume) htf).aestronglyMeasurable
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ C₀)
    hs hF_m hF0_i hF'0_m (Filter.Eventually.of_forall fun t ht ε hε ↦
      hC₀ (ε, t) ⟨hε, Ioc_subset_Icc_self (uIoc_of_le htf ▸ ht)⟩)
    (intervalIntegrable_const (c := C₀)) (Filter.Eventually.of_forall fun t ht ε hε ↦
      hd ε hε t (Ioc_subset_Icc_self (uIoc_of_le htf ▸ ht)))).2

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

private lemma eq_zero_of_smooth_variation {ι : Type*} [Fintype ι]
    {t_f : ℝ} (htf : 0 < t_f) {g : ℝ → ι → ℝ} (hg : ContinuousOn g (Icc 0 t_f)) :
    (∀ h : ℝ → ι → ℝ, ContDiff ℝ ∞ h → ∫ t in (0 : ℝ)..t_f, dotProduct (g t) (h t) = 0) ↔
      ∀ t ∈ Icc 0 t_f, g t = 0 := by
  refine ⟨fun hvar ↦ eq_zero_on_Icc_of_smooth_cpt_variation htf hg (fun h hh _ _ ↦ hvar h hh),
    fun hg0 h _ ↦ ?_⟩
  trans ∫ _ in (0 : ℝ)..t_f, (0 : ℝ)
  · exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [hg0 t (uIcc_of_le htf.le ▸ ht), zero_dotProduct]
  · exact intervalIntegral.integral_zero

/-! ### 1. Constrained Cost Sensitivity and First-Order Local-Minimum Necessity -/

section ConstrainedNecessity

variable {m n_c p κ : Type*} {ρ : κ → Type*}
  [Fintype m] [Fintype n_c] [Fintype p] [Fintype κ] [∀ k, Fintype (ρ k)] [DecidableEq κ]

private lemma contDiff2_partials {ι : Type*} [Fintype ι] (F : ℝ × ℝ → ι → ℝ)
    (hF : ContDiff ℝ 2 F) :
    let dt : ℝ → ℝ → ι → ℝ := fun ε t ↦ fderiv ℝ F (ε, t) (0, 1)
    let dε : ℝ → ℝ → ι → ℝ := fun ε t ↦ fderiv ℝ F (ε, t) (1, 0)
    let dtdε : ℝ → ℝ → ι → ℝ := fun ε t ↦ fderiv ℝ (fun q ↦ dε q.1 q.2) (ε, t) (0, 1)
    (∀ ε t, HasDerivAt (fun s ↦ F (ε, s)) (dt ε t) t) ∧
    (∀ ε t, HasDerivAt (fun ξ ↦ F (ξ, t)) (dε ε t) ε) ∧
    (∀ ε t, HasDerivAt (fun ξ ↦ dt ξ t) (dtdε ε t) ε) ∧
    (∀ t, HasDerivAt (fun s ↦ dε 0 s) (dtdε 0 t) t) ∧
    ContDiff ℝ 1 (Function.uncurry dt) ∧
    ContDiff ℝ 1 (Function.uncurry dε) ∧
    Continuous (Function.uncurry dtdε) := by
  intro dt dε dtdε
  have hFd : Differentiable ℝ F := hF.differentiable (by decide)
  have hdF : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (m := 1) (by norm_num)
  have hdt : ContDiff ℝ 1 (Function.uncurry dt) := hdF.clm_apply contDiff_const
  have hdε : ContDiff ℝ 1 (Function.uncurry dε) := hdF.clm_apply contDiff_const
  refine ⟨fun ε t ↦ ?_, fun ε t ↦ ?_, fun ε t ↦ ?_, fun t ↦ ?_, hdt, hdε,
    (hdε.continuous_fderiv one_ne_zero).clm_apply continuous_const⟩
  · exact ((hFd (ε, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t ε).prodMk (hasDerivAt_id t))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
  · exact ((hFd (ε, t)).hasFDerivAt.comp_hasDerivAt ε
      ((hasDerivAt_id ε).prodMk (hasDerivAt_const ε t))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
  · have hl := congrArg (fun φ : ℝ × ℝ →L[ℝ] ι → ℝ ↦ φ (1, 0))
      (fderiv_clm_apply (hdF.differentiable (by decide) (ε, t)) (differentiableAt_const (0, 1)))
    have hr := congrArg (fun φ : ℝ × ℝ →L[ℝ] ι → ℝ ↦ φ (0, 1))
      (fderiv_clm_apply (hdF.differentiable (by decide) (ε, t)) (differentiableAt_const (1, 0)))
    have hc0 : fderiv ℝ (fun _ : ℝ × ℝ ↦ ((0 : ℝ), (1 : ℝ))) (ε, t) = 0 := by ext <;> simp
    have hc1 : fderiv ℝ (fun _ : ℝ × ℝ ↦ ((1 : ℝ), (0 : ℝ))) (ε, t) = 0 := by ext <;> simp
    simp only [hc0, hc1, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply] at hl hr
    have heq : fderiv ℝ (Function.uncurry dt) (ε, t) (1, 0) = dtdε ε t := by
      change fderiv ℝ (fun q : ℝ × ℝ ↦ fderiv ℝ F q (0, 1)) (ε, t) (1, 0) =
        fderiv ℝ (fun q : ℝ × ℝ ↦ fderiv ℝ F q (1, 0)) (ε, t) (0, 1)
      rw [hl, hr]
      exact ((hF.contDiffAt (x := (ε, t))).isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, 1)
    rw [← heq]
    exact (((hdt.differentiable (by decide) (ε, t)).hasFDerivAt.comp_hasDerivAt ε
      ((hasDerivAt_id ε).prodMk (hasDerivAt_const ε t)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
  · exact (((hdε.differentiable (by decide) (0, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)

private def frtoShiftNoDhVal
    (V W X : Matrix m (Sigma ρ) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    (u : n_c → ℝ) (a da : Sigma ρ → ℝ) (dz h : κ → ℝ) (a_sa : Sigma ρ → ℝ) (z_sa : κ → ℝ) : ℝ :=
  let D := spodAmpBlockDiag a
  dotProduct a_sa
      (spodTensorContractParam (spodM1DerivTensor V W) h *ᵥ da +
        spodTensorContractParam (spodNDerivTensor V W X) h *ᵥ (D *ᵥ dz) -
        spodTensorContractParam (spodA1DerivTensor A V W) h *ᵥ a -
        spodTensorContractParam (spodBasisTransposeDerivTensor W) h *ᵥ (B *ᵥ u)) +
    dotProduct z_sa
      (Dᵀ *ᵥ (spodTensorContractParam (spodNTransposeDerivTensor V W X) h *ᵥ da) +
        Dᵀ *ᵥ (spodTensorContractParam (spodM2DerivTensor W X) h *ᵥ (D *ᵥ dz)) -
        Dᵀ *ᵥ (spodTensorContractParam (spodA2DerivTensor A V W X) h *ᵥ a) -
        Dᵀ *ᵥ (spodTensorContractParam (spodDerivBasisTransposeDerivTensor X) h *ᵥ (B *ᵥ u)))

private lemma cFrtoShiftDh {Tsp : Type*} [TopologicalSpace Tsp]
    {V W : Tsp → Matrix m (Sigma ρ) ℝ} {a : Tsp → Sigma ρ → ℝ} {dh : Tsp → κ → ℝ}
    {a_sa : Tsp → Sigma ρ → ℝ} {z_sa : Tsp → κ → ℝ} {s : Set Tsp}
    (hV : ContinuousOn V s) (hW : ContinuousOn W s) (ha : ContinuousOn a s)
    (hdh : ContinuousOn dh s) (hasa : ContinuousOn a_sa s) (hzsa : ContinuousOn z_sa s) :
    ContinuousOn (fun p ↦ dotProduct (a_sa p) ((spodN (V p) (W p) * spodAmpBlockDiag (a p)) *ᵥ
        dh p) + dotProduct (z_sa p) (((spodAmpBlockDiag (a p))ᵀ * spodM2 (W p) *
        spodAmpBlockDiag (a p)) *ᵥ dh p)) s := by
  have hN : ContinuousOn (fun p ↦ spodN (V p) (W p)) s := by
    simp only [spodN_def]; exact cMatMul (cMatTr hV) hW
  have hM2 : ContinuousOn (fun p ↦ spodM2 (W p)) s := by
    simp only [spodM2_def]; exact cMatMul (cMatTr hW) hW
  exact (cDot hasa (cMulVec (cMatMul hN (cAmpDiag ha)) hdh)).add
    (cDot hzsa (cMulVec (cMatMul (cMatMul (cMatTr (cAmpDiag ha)) hM2) (cAmpDiag ha)) hdh))

private lemma cFrtoShiftNoDh {Tsp : Type*} [TopologicalSpace Tsp]
    {V W X : Tsp → Matrix m (Sigma ρ) ℝ} (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    {u : Tsp → n_c → ℝ} {a da : Tsp → Sigma ρ → ℝ} {dz h : Tsp → κ → ℝ}
    {a_sa : Tsp → Sigma ρ → ℝ} {z_sa : Tsp → κ → ℝ} {s : Set Tsp}
    (hV : ContinuousOn V s) (hW : ContinuousOn W s) (hX : ContinuousOn X s)
    (hu : ContinuousOn u s) (ha : ContinuousOn a s) (hda : ContinuousOn da s)
    (hdz : ContinuousOn dz s) (hh : ContinuousOn h s)
    (hasa : ContinuousOn a_sa s) (hzsa : ContinuousOn z_sa s) :
    ContinuousOn (fun p ↦ frtoShiftNoDhVal (V p) (W p) (X p) A B (u p) (a p) (da p)
      (dz p) (h p) (a_sa p) (z_sa p)) s := by
  have hD := cAmpDiag ha; have hBu := cMulVec (continuousOn_const (c := B)) hu
  have hM1' : ContinuousOn (fun p ↦ spodTensorContractParam
      (spodM1DerivTensor (V p) (W p)) (h p)) s := by
    simp only [spodM1DerivTensor_def]; exact cContractParam (cBilinEntry hV hW hV hW) hh
  have hN' : ContinuousOn (fun p ↦ spodTensorContractParam
      (spodNDerivTensor (V p) (W p) (X p)) (h p)) s := by
    simp only [spodNDerivTensor_def]; exact cContractParam (cBilinEntry hV hW hW hX) hh
  have hA1' : ContinuousOn (fun p ↦ spodTensorContractParam
      (spodA1DerivTensor A (V p) (W p)) (h p)) s := by
    simp only [spodA1DerivTensor_def]
    exact cContractParam (cBilinEntry hV hW (cMatMul (continuousOn_const (c := A)) hV)
      (cMatMul (continuousOn_const (c := A)) hW)) hh
  have hVt' := cContractParam (cBasisTrEntry hW) hh
  have hNt' : ContinuousOn (fun p ↦ spodTensorContractParam
      (spodNTransposeDerivTensor (V p) (W p) (X p)) (h p)) s := by
    simp only [spodNTransposeDerivTensor_def]; exact cContractParam (cBilinEntry hW hX hV hW) hh
  have hM2' : ContinuousOn (fun p ↦ spodTensorContractParam
      (spodM2DerivTensor (W p) (X p)) (h p)) s := by
    simp only [spodM2DerivTensor_def]; exact cContractParam (cBilinEntry hW hX hW hX) hh
  have hA2' : ContinuousOn (fun p ↦ spodTensorContractParam
      (spodA2DerivTensor A (V p) (W p) (X p)) (h p)) s := by
    simp only [spodA2DerivTensor_def]
    exact cContractParam (cBilinEntry hW hX (cMatMul (continuousOn_const (c := A)) hV)
      (cMatMul (continuousOn_const (c := A)) hW)) hh
  have hWt' : ContinuousOn (fun p ↦ spodTensorContractParam
      (spodDerivBasisTransposeDerivTensor (X p)) (h p)) s := by
    simp only [spodDerivBasisTransposeDerivTensor_def, ← spodBasisTransposeDerivTensor_def]
    exact cContractParam (cBasisTrEntry hX) hh
  exact (cDot hasa ((((cMulVec hM1' hda).add (cMulVec hN' (cMulVec hD hdz))).sub
      (cMulVec hA1' ha)).sub (cMulVec hVt' hBu))).add
    (cDot hzsa ((((cMulVec (cMatTr hD) (cMulVec hNt' hda)).add
      (cMulVec (cMatTr hD) (cMulVec hM2' (cMulVec hD hdz)))).sub
      (cMulVec (cMatTr hD) (cMulVec hA2' ha))).sub (cMulVec (cMatTr hD) (cMulVec hWt' hBu))))

private lemma shift_ibp_identity [∀ k, DecidableEq (ρ k)]
    (C : Matrix p m ℝ) (T_bar dT_bar ddT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    (q_d : ℝ → m → ℝ) {t_f : ℝ} (htf : 0 ≤ t_f)
    {a da : ℝ → Sigma ρ → ℝ} {z dz h dh : ℝ → κ → ℝ} {u : ℝ → n_c → ℝ}
    {a_sa da_sa : ℝ → Sigma ρ → ℝ} {z_sa dz_sa : ℝ → κ → ℝ}
    (hT : ∀ k z x y, HasDerivAt (fun ξ ↦ T_bar k ξ x y) (dT_bar k z x y) z)
    (hdT : ∀ k z x y, HasDerivAt (fun ξ ↦ dT_bar k ξ x y) (ddT_bar k z x y) z)
    (hT_c : ∀ k x y, Continuous (fun z ↦ T_bar k z x y))
    (hdT_c : ∀ k x y, Continuous (fun z ↦ dT_bar k z x y))
    (hddT_c : ∀ k x y, Continuous (fun z ↦ ddT_bar k z x y))
    (hqd_c : ContinuousOn q_d (Icc 0 t_f)) (hu_c : ContinuousOn u (Icc 0 t_f))
    (ha_c : ContinuousOn a (Icc 0 t_f)) (hda_c : ContinuousOn da (Icc 0 t_f))
    (hz_c : ContinuousOn z (Icc 0 t_f)) (hdz_c : ContinuousOn dz (Icc 0 t_f))
    (hh_c : ContinuousOn h (Icc 0 t_f)) (hdh_c : ContinuousOn dh (Icc 0 t_f))
    (hasa_c : ContinuousOn a_sa (Icc 0 t_f)) (hdasa_c : ContinuousOn da_sa (Icc 0 t_f))
    (hzsa_c : ContinuousOn z_sa (Icc 0 t_f)) (hdzsa_c : ContinuousOn dz_sa (Icc 0 t_f))
    (ha : ∀ t ∈ Icc 0 t_f, HasDerivAt a (da t) t) (hz : ∀ t ∈ Icc 0 t_f, HasDerivAt z (dz t) t)
    (hh : ∀ t ∈ Icc 0 t_f, HasDerivAt h (dh t) t)
    (hasa : ∀ t ∈ Icc 0 t_f, HasDerivAt a_sa (da_sa t) t)
    (hzsa : ∀ t ∈ Icc 0 t_f, HasDerivAt z_sa (dz_sa t) t) :
    (∫ t in (0 : ℝ)..t_f,
        dotProduct (C *ᵥ (spodLift (spodBasisMatrix T_bar U (z t)) (a t) - q_d t))
          (C *ᵥ (spodDerivBasisMatrix dT_bar U (z t) *ᵥ (spodAmpBlockDiag (a t) *ᵥ h t)))) -
      ((∫ t in (0 : ℝ)..t_f,
          dotProduct (a_sa t) ((spodN (spodBasisMatrix T_bar U (z t))
              (spodDerivBasisMatrix dT_bar U (z t)) * spodAmpBlockDiag (a t)) *ᵥ dh t) +
            dotProduct (z_sa t) (((spodAmpBlockDiag (a t))ᵀ *
              spodM2 (spodDerivBasisMatrix dT_bar U (z t)) * spodAmpBlockDiag (a t)) *ᵥ dh t)) +
        ∫ t in (0 : ℝ)..t_f, frtoShiftNoDhVal (spodBasisMatrix T_bar U (z t))
          (spodDerivBasisMatrix dT_bar U (z t)) (spodSecondDerivBasisMatrix ddT_bar U (z t))
          A B (u t) (a t) (da t) (dz t) (h t) (a_sa t) (z_sa t)) =
      (∫ t in (0 : ℝ)..t_f,
          dotProduct (spodFrtoAdjoint2Lhs C T_bar dT_bar ddT_bar U A B (q_d t) (u t)
            (a t) (da t) (z t) (dz t) (a_sa t) (da_sa t) (z_sa t) (dz_sa t)) (h t)) -
        (dotProduct (((spodAmpBlockDiag (a t_f))ᵀ *
              (spodN (spodBasisMatrix T_bar U (z t_f))
                (spodDerivBasisMatrix dT_bar U (z t_f)))ᵀ) *ᵥ a_sa t_f +
            ((spodAmpBlockDiag (a t_f))ᵀ *
              (spodM2 (spodDerivBasisMatrix dT_bar U (z t_f)))ᵀ *
              spodAmpBlockDiag (a t_f)) *ᵥ z_sa t_f) (h t_f) -
         dotProduct (((spodAmpBlockDiag (a 0))ᵀ *
              (spodN (spodBasisMatrix T_bar U (z 0))
                (spodDerivBasisMatrix dT_bar U (z 0)))ᵀ) *ᵥ a_sa 0 +
            ((spodAmpBlockDiag (a 0))ᵀ *
              (spodM2 (spodDerivBasisMatrix dT_bar U (z 0)))ᵀ *
              spodAmpBlockDiag (a 0)) *ᵥ z_sa 0) (h 0)) := by
  have hVc := cSpodBasis T_bar U hT_c hz_c
  have hWc : ContinuousOn (fun t ↦ spodDerivBasisMatrix dT_bar U (z t)) (Icc 0 t_f) := by
    simpa only [spodDerivBasisMatrix_def, spodBasisMatrix_def] using cSpodBasis dT_bar U hdT_c hz_c
  have hXc : ContinuousOn (fun t ↦ spodSecondDerivBasisMatrix ddT_bar U (z t)) (Icc 0 t_f) := by
    simpa only [spodSecondDerivBasisMatrix_def, spodBasisMatrix_def] using
      cSpodBasis ddT_bar U hddT_c hz_c
  let e₀ := fun t ↦ C *ᵥ (spodLift (spodBasisMatrix T_bar U (z t)) (a t) - q_d t)
  let e_z := fun t ↦
    C *ᵥ (spodDerivBasisMatrix dT_bar U (z t) *ᵥ (spodAmpBlockDiag (a t) *ᵥ h t))
  have he₀_c : ContinuousOn e₀ (Icc 0 t_f) := by
    dsimp only [e₀]; simp only [spodLift_def]
    exact cMulVec (continuousOn_const (c := C)) ((cMulVec hVc ha_c).sub hqd_c)
  have he_i : IntervalIntegrable (fun t ↦ dotProduct (e₀ t) (e_z t)) volume 0 t_f :=
    (cDot he₀_c (cMulVec (continuousOn_const (c := C))
      (cMulVec hWc (cMulVec (cAmpDiag ha_c) hh_c)))).intervalIntegrable_of_Icc (μ := volume) htf
  have hc_dh_i :=
    (cFrtoShiftDh hVc hWc ha_c hdh_c hasa_c hzsa_c).intervalIntegrable_of_Icc (μ := volume) htf
  have hc_nodh_i := (cFrtoShiftNoDh A B hVc hWc hXc hu_c ha_c hda_c hdz_c hh_c hasa_c
    hzsa_c).intervalIntegrable_of_Icc (μ := volume) htf
  let sibp : ℝ → ℝ := fun t ↦
    let V := spodBasisMatrix T_bar U (z t); let W := spodDerivBasisMatrix dT_bar U (z t)
    let X := spodSecondDerivBasisMatrix ddT_bar U (z t); let D := spodAmpBlockDiag (a t)
    dotProduct (da_sa t) ((spodN V W * D) *ᵥ h t) +
      dotProduct (a_sa t) ((spodTensorContractParam (spodNDerivTensor V W X) (dz t) * D) *ᵥ h t) +
      dotProduct (a_sa t) ((spodN V W * spodTensorContractParam spodAmpDerivTensor (da t)) *ᵥ h t) +
      dotProduct (dz_sa t) ((Dᵀ * spodM2 W * D) *ᵥ h t) +
      dotProduct (z_sa t)
        ((spodTensorContractParam spodAmpTransposeDerivTensor (da t) * spodM2 W * D) *ᵥ h t) +
      dotProduct (z_sa t)
        ((Dᵀ * spodTensorContractParam (spodM2DerivTensor W X) (dz t) * D) *ᵥ h t) +
      dotProduct (z_sa t)
        ((Dᵀ * spodM2 W * spodTensorContractParam spodAmpDerivTensor (da t)) *ᵥ h t)
  have hc_ibp_i : IntervalIntegrable sibp volume 0 t_f := by
    have hD := cAmpDiag ha_c
    have hN : ContinuousOn (fun t ↦ spodN (spodBasisMatrix T_bar U (z t))
        (spodDerivBasisMatrix dT_bar U (z t))) (Icc 0 t_f) := by
      simp only [spodN_def]; exact cMatMul (cMatTr hVc) hWc
    have hM2 : ContinuousOn (fun t ↦ spodM2 (spodDerivBasisMatrix dT_bar U (z t)))
        (Icc 0 t_f) := by
      simp only [spodM2_def]; exact cMatMul (cMatTr hWc) hWc
    have hN' : ContinuousOn (fun t ↦ spodTensorContractParam (spodNDerivTensor
        (spodBasisMatrix T_bar U (z t)) (spodDerivBasisMatrix dT_bar U (z t))
        (spodSecondDerivBasisMatrix ddT_bar U (z t))) (dz t)) (Icc 0 t_f) := by
      simp only [spodNDerivTensor_def]; exact cContractParam (cBilinEntry hVc hWc hWc hXc) hdz_c
    have hM2' : ContinuousOn (fun t ↦ spodTensorContractParam (spodM2DerivTensor
        (spodDerivBasisMatrix dT_bar U (z t)) (spodSecondDerivBasisMatrix ddT_bar U (z t))) (dz t))
        (Icc 0 t_f) := by
      simp only [spodM2DerivTensor_def]; exact cContractParam (cBilinEntry hWc hXc hWc hXc) hdz_c
    have hD' : ContinuousOn (fun t ↦
        spodTensorContractParam (spodAmpDerivTensor (ρ := ρ)) (da t)) (Icc 0 t_f) := by
      simpa only [spodTensorContractParam_spodAmpDerivTensor] using cAmpDiag hda_c
    have hDt' : ContinuousOn (fun t ↦
        spodTensorContractParam (spodAmpTransposeDerivTensor (ρ := ρ)) (da t)) (Icc 0 t_f) := by
      simpa only [spodTensorContractParam_spodAmpTransposeDerivTensor] using cMatTr (cAmpDiag hda_c)
    exact (((((((cDot hdasa_c (cMulVec (cMatMul hN hD) hh_c)).add
      (cDot hasa_c (cMulVec (cMatMul hN' hD) hh_c))).add
      (cDot hasa_c (cMulVec (cMatMul hN hD') hh_c))).add
      (cDot hdzsa_c (cMulVec (cMatMul (cMatMul (cMatTr hD) hM2) hD) hh_c))).add
      (cDot hzsa_c (cMulVec (cMatMul (cMatMul hDt' hM2) hD) hh_c))).add
      (cDot hzsa_c (cMulVec (cMatMul (cMatMul (cMatTr hD) hM2') hD) hh_c))).add
      (cDot hzsa_c (cMulVec (cMatMul (cMatMul (cMatTr hD) hM2) hD')
        hh_c))).intervalIntegrable_of_Icc (μ := volume) htf
  let B_shift := fun t ↦
    let V := spodBasisMatrix T_bar U (z t); let W := spodDerivBasisMatrix dT_bar U (z t)
    let D := spodAmpBlockDiag (a t)
    dotProduct (a_sa t) ((spodN V W * D) *ᵥ h t) +
      dotProduct (z_sa t) ((Dᵀ * spodM2 W * D) *ᵥ h t)
  have hB_deriv : ∀ t ∈ uIcc 0 t_f, HasDerivAt B_shift (sibp t +
      (dotProduct (a_sa t) ((spodN (spodBasisMatrix T_bar U (z t))
          (spodDerivBasisMatrix dT_bar U (z t)) * spodAmpBlockDiag (a t)) *ᵥ dh t) +
        dotProduct (z_sa t) (((spodAmpBlockDiag (a t))ᵀ *
          spodM2 (spodDerivBasisMatrix dT_bar U (z t)) * spodAmpBlockDiag (a t)) *ᵥ dh t))) t :=
    fun t ht ↦ by
      have ht' : t ∈ Icc 0 t_f := uIcc_of_le htf ▸ ht
      have hDh : HasDerivAt (fun s ↦ spodAmpBlockDiag (a s) *ᵥ h s)
          (spodTensorContractParam (spodAmpDerivTensor (ρ := ρ)) (da t) *ᵥ h t +
            spodAmpBlockDiag (a t) *ᵥ dh t) t := by
        rw [spodTensorContractParam_spodAmpDerivTensor]
        exact hasDerivAt_dynBilin (fun v₀ ↦ hasDerivAt_spodAmpBlockDiag_mulVec (ha t ht') v₀)
          (hh t ht')
      have hDt_mv : ∀ v₀ : Sigma ρ → ℝ, HasDerivAt (fun s ↦ (spodAmpBlockDiag (a s))ᵀ *ᵥ v₀)
          (spodTensorContractParam (spodAmpTransposeDerivTensor (ρ := ρ)) (da t) *ᵥ v₀) t :=
        fun v₀ ↦ by
          rw [spodTensorContractParam_spodAmpTransposeDerivTensor]
          exact hasDerivAt_transpose_spodAmpBlockDiag_mulVec (ha t ht') v₀
      have hNDh := hasDerivAt_dynBilin (hasDerivAt_spodN_mulVec T_bar dT_bar ddT_bar U (hz t ht')
        (fun k ↦ hT k (z t k)) (fun k ↦ hdT k (z t k))) hDh
      have hM2Dh := hasDerivAt_dynBilin
        (hasDerivAt_spodM2_mulVec dT_bar ddT_bar U (hz t ht') (fun k ↦ hdT k (z t k))) hDh
      have hfn : B_shift = fun s ↦
          dotProduct (a_sa s) (spodN (spodBasisMatrix T_bar U (z s))
              (spodDerivBasisMatrix dT_bar U (z s)) *ᵥ (spodAmpBlockDiag (a s) *ᵥ h s)) +
            dotProduct (z_sa s) ((spodAmpBlockDiag (a s))ᵀ *ᵥ
              (spodM2 (spodDerivBasisMatrix dT_bar U (z s)) *ᵥ
                (spodAmpBlockDiag (a s) *ᵥ h s))) := by
        ext s; simp only [B_shift, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hfn]
      refine ((hasDerivAt_dotProduct (hasa t ht') hNDh).add
        (hasDerivAt_dotProduct (hzsa t ht') (hasDerivAt_dynBilin hDt_mv hM2Dh))).congr_deriv ?_
      dsimp only [sibp]
      simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc, dotProduct_add]
      ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hB_deriv (hc_ibp_i.add hc_dh_i)
  rw [intervalIntegral.integral_add hc_ibp_i hc_dh_i] at hftc
  have hbnd : ∀ t : ℝ, B_shift t =
      dotProduct (((spodAmpBlockDiag (a t))ᵀ *
            (spodN (spodBasisMatrix T_bar U (z t))
              (spodDerivBasisMatrix dT_bar U (z t)))ᵀ) *ᵥ a_sa t +
          ((spodAmpBlockDiag (a t))ᵀ *
            (spodM2 (spodDerivBasisMatrix dT_bar U (z t)))ᵀ *
            spodAmpBlockDiag (a t)) *ᵥ z_sa t) (h t) := fun t ↦ by
    simp only [B_shift, dot_mulVec_tr, Matrix.transpose_mul, Matrix.transpose_transpose,
      ← Matrix.mul_assoc, add_dotProduct]
  have hpomb : ∫ t in (0 : ℝ)..t_f, (dotProduct (e₀ t) (e_z t) + sibp t -
      frtoShiftNoDhVal (spodBasisMatrix T_bar U (z t)) (spodDerivBasisMatrix dT_bar U (z t))
        (spodSecondDerivBasisMatrix ddT_bar U (z t))
        A B (u t) (a t) (da t) (dz t) (h t) (a_sa t) (z_sa t)) =
      ∫ t in (0 : ℝ)..t_f,
        dotProduct (spodFrtoAdjoint2Lhs C T_bar dT_bar ddT_bar U A B (q_d t) (u t)
          (a t) (da t) (z t) (dz t) (a_sa t) (da_sa t) (z_sa t) (dz_sa t)) (h t) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [e₀, e_z, sibp, frtoShiftNoDhVal]; rw [spodFrtoAdjoint2Lhs_def]
    have hda_tr : dotProduct (da_sa t) ((spodN (spodBasisMatrix T_bar U (z t))
          (spodDerivBasisMatrix dT_bar U (z t)) * spodAmpBlockDiag (a t)) *ᵥ h t) =
        dotProduct (((spodAmpBlockDiag (a t))ᵀ * (spodN (spodBasisMatrix T_bar U (z t))
          (spodDerivBasisMatrix dT_bar U (z t)))ᵀ) *ᵥ da_sa t) (h t) := by
      rw [dot_mulVec_tr, Matrix.transpose_mul]
    have hdz_tr : dotProduct (dz_sa t) (((spodAmpBlockDiag (a t))ᵀ *
          spodM2 (spodDerivBasisMatrix dT_bar U (z t)) * spodAmpBlockDiag (a t)) *ᵥ h t) =
        dotProduct (((spodAmpBlockDiag (a t))ᵀ * (spodM2 (spodDerivBasisMatrix dT_bar U (z t)))ᵀ *
          spodAmpBlockDiag (a t)) *ᵥ dz_sa t) (h t) := by
      rw [dot_mulVec_tr, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        ← Matrix.mul_assoc]
    rw [hda_tr, hdz_tr]; simp only [add_dotProduct, ← dot_mulVec_tr]
    rw [spodFrtoE21_def, spodFrtoE22_def, spodTensorContractMid_spodBasisDerivTensor]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
      ← spodTensorContractMid_mulVec, dotProduct_add, dotProduct_sub]
    ring
  rw [← hpomb, ← hbnd t_f, ← hbnd 0, intervalIntegral.integral_sub (he_i.add hc_ibp_i) hc_nodh_i,
    intervalIntegral.integral_add he_i hc_ibp_i]
  linarith [hftc]

omit [Fintype n_c] in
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
  have hWc : ContinuousOn (fun t ↦ spodDerivBasisMatrix dT_bar U (z_s t)) s := by
    simpa only [spodDerivBasisMatrix_def, spodBasisMatrix_def] using cSpodBasis dT_bar U hdT_c hz_c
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

private lemma hasDerivAt_spodFrtoLagrangian_general [∀ k, DecidableEq (ρ k)] {t_f : ℝ}
    (htf : 0 ≤ t_f) (C : Matrix p m ℝ) (T_bar dT_bar ddT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    (q_d : ℝ → m → ℝ) (μ : ℝ)
    {a_fam da_fam δa_fam dδa_fam : ℝ → ℝ → Sigma ρ → ℝ}
    {z_fam dz_fam δz_fam dδz_fam : ℝ → ℝ → κ → ℝ}
    {u δu : ℝ → n_c → ℝ} {a_sa da_sa : ℝ → Sigma ρ → ℝ} {z_sa dz_sa : ℝ → κ → ℝ}
    (hddT_c : ∀ k x y, Continuous (fun z ↦ ddT_bar k z x y))
    (hT : ∀ k z x y, HasDerivAt (fun ξ ↦ T_bar k ξ x y) (dT_bar k z x y) z)
    (hdT : ∀ k z x y, HasDerivAt (fun ξ ↦ dT_bar k ξ x y) (ddT_bar k z x y) z)
    (hqd_c : ContinuousOn q_d (Icc 0 t_f)) (hu_c : ContinuousOn u (Icc 0 t_f))
    (hδu_c : ContinuousOn δu (Icc 0 t_f))
    (hdasa_c : ContinuousOn da_sa (Icc 0 t_f)) (hdzsa_c : ContinuousOn dz_sa (Icc 0 t_f))
    (ha_c : ContinuousOn (fun q : ℝ × ℝ ↦ a_fam q.1 q.2) (Metric.closedBall 0 1 ×ˢ Icc 0 t_f))
    (hda_c : ContinuousOn (fun q : ℝ × ℝ ↦ da_fam q.1 q.2) (Metric.closedBall 0 1 ×ˢ Icc 0 t_f))
    (hδa_c : ContinuousOn (fun q : ℝ × ℝ ↦ δa_fam q.1 q.2) (Metric.closedBall 0 1 ×ˢ Icc 0 t_f))
    (hdδa_c : ContinuousOn (fun q : ℝ × ℝ ↦ dδa_fam q.1 q.2) (Metric.closedBall 0 1 ×ˢ Icc 0 t_f))
    (hz_c : ContinuousOn (fun q : ℝ × ℝ ↦ z_fam q.1 q.2) (Metric.closedBall 0 1 ×ˢ Icc 0 t_f))
    (hdz_c : ContinuousOn (fun q : ℝ × ℝ ↦ dz_fam q.1 q.2) (Metric.closedBall 0 1 ×ˢ Icc 0 t_f))
    (hδz_c : ContinuousOn (fun q : ℝ × ℝ ↦ δz_fam q.1 q.2) (Metric.closedBall 0 1 ×ˢ Icc 0 t_f))
    (hdδz_c : ContinuousOn (fun q : ℝ × ℝ ↦ dδz_fam q.1 q.2) (Metric.closedBall 0 1 ×ˢ Icc 0 t_f))
    (ha_d : ∀ ε ∈ Metric.closedBall (0 : ℝ) 1, ∀ t ∈ Icc 0 t_f,
      HasDerivAt (fun ξ ↦ a_fam ξ t) (δa_fam ε t) ε)
    (hda_d : ∀ ε ∈ Metric.closedBall (0 : ℝ) 1, ∀ t ∈ Icc 0 t_f,
      HasDerivAt (fun ξ ↦ da_fam ξ t) (dδa_fam ε t) ε)
    (hz_d : ∀ ε ∈ Metric.closedBall (0 : ℝ) 1, ∀ t ∈ Icc 0 t_f,
      HasDerivAt (fun ξ ↦ z_fam ξ t) (δz_fam ε t) ε)
    (hdz_d : ∀ ε ∈ Metric.closedBall (0 : ℝ) 1, ∀ t ∈ Icc 0 t_f,
      HasDerivAt (fun ξ ↦ dz_fam ξ t) (dδz_fam ε t) ε)
    (ha_t0 : ∀ t ∈ Icc 0 t_f, HasDerivAt (a_fam 0) (da_fam 0 t) t)
    (hz_t0 : ∀ t ∈ Icc 0 t_f, HasDerivAt (z_fam 0) (dz_fam 0 t) t)
    (hasa : ∀ t ∈ Icc 0 t_f, HasDerivAt a_sa (da_sa t) t)
    (hzsa : ∀ t ∈ Icc 0 t_f, HasDerivAt z_sa (dz_sa t) t)
    (hδa_t0 : ∀ t ∈ Icc 0 t_f, HasDerivAt (δa_fam 0) (dδa_fam 0 t) t)
    (hδz_t0 : ∀ t ∈ Icc 0 t_f, HasDerivAt (δz_fam 0) (dδz_fam 0 t) t) :
    HasDerivAt (fun ε : ℝ ↦ spodFrtoLagrangian C T_bar dT_bar U A B q_d μ t_f
        (a_fam ε) (da_fam ε) (z_fam ε) (dz_fam ε) (u + ε • δu) a_sa z_sa)
      (((∫ t in (0 : ℝ)..t_f,
            dotProduct (spodFrtoAdjoint1Lhs C T_bar dT_bar ddT_bar U A B (q_d t) (u t)
              (a_fam 0 t) (da_fam 0 t) (z_fam 0 t) (dz_fam 0 t)
              (a_sa t) (da_sa t) (z_sa t) (dz_sa t)) (δa_fam 0 t)) -
          (dotProduct ((spodM1 (spodBasisMatrix T_bar U (z_fam 0 t_f)))ᵀ *ᵥ a_sa t_f +
              (spodN (spodBasisMatrix T_bar U (z_fam 0 t_f))
                (spodDerivBasisMatrix dT_bar U (z_fam 0 t_f)) *
                spodAmpBlockDiag (a_fam 0 t_f)) *ᵥ z_sa t_f) (δa_fam 0 t_f) -
           dotProduct ((spodM1 (spodBasisMatrix T_bar U (z_fam 0 0)))ᵀ *ᵥ a_sa 0 +
              (spodN (spodBasisMatrix T_bar U (z_fam 0 0))
                (spodDerivBasisMatrix dT_bar U (z_fam 0 0)) *
                spodAmpBlockDiag (a_fam 0 0)) *ᵥ z_sa 0) (δa_fam 0 0))) +
        ((∫ t in (0 : ℝ)..t_f,
            dotProduct (spodFrtoAdjoint2Lhs C T_bar dT_bar ddT_bar U A B (q_d t) (u t)
              (a_fam 0 t) (da_fam 0 t) (z_fam 0 t) (dz_fam 0 t)
              (a_sa t) (da_sa t) (z_sa t) (dz_sa t)) (δz_fam 0 t)) -
          (dotProduct (((spodAmpBlockDiag (a_fam 0 t_f))ᵀ *
                (spodN (spodBasisMatrix T_bar U (z_fam 0 t_f))
                  (spodDerivBasisMatrix dT_bar U (z_fam 0 t_f)))ᵀ) *ᵥ a_sa t_f +
              ((spodAmpBlockDiag (a_fam 0 t_f))ᵀ *
                (spodM2 (spodDerivBasisMatrix dT_bar U (z_fam 0 t_f)))ᵀ *
                spodAmpBlockDiag (a_fam 0 t_f)) *ᵥ z_sa t_f) (δz_fam 0 t_f) -
           dotProduct (((spodAmpBlockDiag (a_fam 0 0))ᵀ *
                (spodN (spodBasisMatrix T_bar U (z_fam 0 0))
                  (spodDerivBasisMatrix dT_bar U (z_fam 0 0)))ᵀ) *ᵥ a_sa 0 +
              ((spodAmpBlockDiag (a_fam 0 0))ᵀ *
                (spodM2 (spodDerivBasisMatrix dT_bar U (z_fam 0 0)))ᵀ *
                spodAmpBlockDiag (a_fam 0 0)) *ᵥ z_sa 0) (δz_fam 0 0))) +
        (∫ t in (0 : ℝ)..t_f,
          dotProduct (spodFrtoGrad T_bar dT_bar U B μ (a_fam 0) (z_fam 0) u a_sa z_sa t)
            (δu t))) 0 := by
  let B₀ := Metric.closedBall (0 : ℝ) 1; let S := B₀ ×ˢ Icc 0 t_f
  have hT_c : ∀ k x y, Continuous (fun z ↦ T_bar k z x y) := fun k x y ↦
    continuous_iff_continuousAt.mpr fun z ↦ (hT k z x y).continuousAt
  have hdT_c : ∀ k x y, Continuous (fun z ↦ dT_bar k z x y) := fun k x y ↦
    continuous_iff_continuousAt.mpr fun z ↦ (hdT k z x y).continuousAt
  have hinj : ContinuousOn (fun t ↦ ((0 : ℝ), t)) (Icc 0 t_f) :=
    continuousOn_const.prodMk continuousOn_id
  have hmap : MapsTo (fun t ↦ ((0 : ℝ), t)) (Icc 0 t_f) S :=
    fun t ht ↦ ⟨Metric.mem_closedBall_self zero_le_one, ht⟩
  have ha0_c : ContinuousOn (a_fam 0) (Icc 0 t_f) := ha_c.comp hinj hmap
  have hda0_c : ContinuousOn (da_fam 0) (Icc 0 t_f) := hda_c.comp hinj hmap
  have hδa0_c : ContinuousOn (δa_fam 0) (Icc 0 t_f) := hδa_c.comp hinj hmap
  have hdδa0_c : ContinuousOn (dδa_fam 0) (Icc 0 t_f) := hdδa_c.comp hinj hmap
  have hz0_c : ContinuousOn (z_fam 0) (Icc 0 t_f) := hz_c.comp hinj hmap
  have hdz0_c : ContinuousOn (dz_fam 0) (Icc 0 t_f) := hdz_c.comp hinj hmap
  have hδz0_c : ContinuousOn (δz_fam 0) (Icc 0 t_f) := hδz_c.comp hinj hmap
  have hdδz0_c : ContinuousOn (dδz_fam 0) (Icc 0 t_f) := hdδz_c.comp hinj hmap
  have hasa_c : ContinuousOn a_sa (Icc 0 t_f) :=
    fun t ht ↦ (hasa t ht).continuousAt.continuousWithinAt
  have hzsa_c : ContinuousOn z_sa (Icc 0 t_f) :=
    fun t ht ↦ (hzsa t ht).continuousAt.continuousWithinAt
  let u_p : ℝ → ℝ → n_c → ℝ := fun ε t ↦ (u + ε • δu) t
  have hu_p_c : ContinuousOn (fun q : ℝ × ℝ ↦ u_p q.1 q.2) S :=
    continuousOn_pi.mpr fun j ↦
      ((continuousOn_pi.mp (cSnd hu_c B₀)) j).add
        (continuous_fst.continuousOn.mul ((continuousOn_pi.mp (cSnd hδu_c B₀)) j))
  have hV_p := cSpodBasis T_bar U hT_c hz_c
  have hW_p : ContinuousOn (fun q : ℝ × ℝ ↦ spodDerivBasisMatrix dT_bar U (z_fam q.1 q.2)) S := by
    simpa only [spodDerivBasisMatrix_def, spodBasisMatrix_def] using cSpodBasis dT_bar U hdT_c hz_c
  have hX_p : ContinuousOn (fun q : ℝ × ℝ ↦
      spodSecondDerivBasisMatrix ddT_bar U (z_fam q.1 q.2)) S := by
    simpa only [spodSecondDerivBasisMatrix_def, spodBasisMatrix_def] using
      cSpodBasis ddT_bar U hddT_c hz_c
  let res : ℝ → ℝ → p → ℝ := fun ε t ↦
    C *ᵥ (spodLift (spodBasisMatrix T_bar U (z_fam ε t)) (a_fam ε t) - q_d t)
  let res' : ℝ → ℝ → p → ℝ := fun ε t ↦
    C *ᵥ (spodBasisMatrix T_bar U (z_fam ε t) *ᵥ δa_fam ε t +
      spodDerivBasisMatrix dT_bar U (z_fam ε t) *ᵥ (spodAmpBlockDiag (a_fam ε t) *ᵥ δz_fam ε t))
  have hcost_d : HasDerivAt
      (fun ε : ℝ ↦ spodCost C T_bar U q_d μ t_f (a_fam ε) (z_fam ε) (u + ε • δu))
      (∫ t in (0 : ℝ)..t_f, dotProduct (res 0 t) (res' 0 t) + μ * dotProduct (u t) (δu t)) 0 := by
    let F : ℝ → ℝ → ℝ := fun ε t ↦
      dotProduct (res ε t) (res ε t) + μ * dotProduct (u_p ε t) (u_p ε t)
    let F' : ℝ → ℝ → ℝ := fun ε t ↦
      2 * (dotProduct (res ε t) (res' ε t) + μ * dotProduct (u_p ε t) (δu t))
    have hres_c : ContinuousOn (fun q : ℝ × ℝ ↦ res q.1 q.2) S := by
      dsimp only [res]; simp only [spodLift_def]
      exact cMulVec (continuousOn_const (c := C)) ((cMulVec hV_p ha_c).sub (cSnd hqd_c B₀))
    have hres'_c : ContinuousOn (fun q : ℝ × ℝ ↦ res' q.1 q.2) S :=
      cMulVec (continuousOn_const (c := C))
        ((cMulVec hV_p hδa_c).add (cMulVec hW_p (cMulVec (cAmpDiag ha_c) hδz_c)))
    have hF_c : ∀ ε ∈ B₀, ContinuousOn (F ε) (Icc 0 t_f) := fun ε hε ↦ by
      have hi : ContinuousOn (fun t ↦ (ε, t)) (Icc 0 t_f) :=
        continuousOn_const.prodMk continuousOn_id
      have hm : MapsTo (fun t ↦ (ε, t)) (Icc 0 t_f) S := fun t ht ↦ ⟨hε, ht⟩
      exact (cDot (hres_c.comp hi hm) (hres_c.comp hi hm)).add
        ((cDot (hu_p_c.comp hi hm) (hu_p_c.comp hi hm)).const_mul μ)
    have hF'_c : ContinuousOn (fun q : ℝ × ℝ ↦ F' q.1 q.2) S :=
      ((cDot hres_c hres'_c).add ((cDot hu_p_c (cSnd hδu_c B₀)).const_mul μ)).const_mul 2
    have hd_F : ∀ ε ∈ B₀, ∀ t ∈ Icc 0 t_f, HasDerivAt (fun ξ ↦ F ξ t) (F' ε t) ε :=
      fun ε hε t ht ↦ by
        have hres_d := hasDerivAt_const_mulVec C
          ((hasDerivAt_spodLift T_bar dT_bar U (ha_d ε hε t ht) (hz_d ε hε t ht)
            (fun k ↦ hT k (z_fam ε t k))).sub_const (q_d t))
        have hu_d : HasDerivAt (fun ξ ↦ u_p ξ t) (δu t) ε := by
          rw [hasDerivAt_pi]; intro j
          refine (((hasDerivAt_const ε (u t j)).add
            ((hasDerivAt_id ε).mul_const (δu t j))).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun ξ ↦ ?_)).congr_deriv (by ring)
          simp [u_p, smul_eq_mul]
        refine ((hasDerivAt_dotProduct hres_d hres_d).add
          ((hasDerivAt_dotProduct hu_d hu_d).const_mul μ)).congr_deriv ?_
        dsimp only [F']
        rw [dotProduct_comm (res' ε t) (res ε t), dotProduct_comm (δu t) (u_p ε t)]; ring
    have hint := (hasDerivAt_intervalIntegral_zero htf hF_c hF'_c hd_F).const_mul (1 / 2 : ℝ)
    have hfn : (fun ε : ℝ ↦ spodCost C T_bar U q_d μ t_f (a_fam ε) (z_fam ε) (u + ε • δu)) =
        fun ε : ℝ ↦ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..t_f, F ε t := by
      ext ε; rw [spodCost_def]
    rw [hfn]; refine hint.congr_deriv ?_; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [F', u_p, Pi.add_apply, Pi.smul_apply]; rw [zero_smul, add_zero]; ring
  let G : ℝ → ℝ → ℝ := fun ε t ↦
    spodFrtoConstrVal (spodBasisMatrix T_bar U (z_fam ε t))
      (spodDerivBasisMatrix dT_bar U (z_fam ε t)) A B (u_p ε t)
      (a_fam ε t) (da_fam ε t) (dz_fam ε t) (a_sa t) (z_sa t)
  let G' : ℝ → ℝ → ℝ := fun ε t ↦
    let V := spodBasisMatrix T_bar U (z_fam ε t)
    let W := spodDerivBasisMatrix dT_bar U (z_fam ε t)
    let X := spodSecondDerivBasisMatrix ddT_bar U (z_fam ε t)
    (spodFrtoAmpDhVal V W (a_fam ε t) (dδa_fam ε t) (a_sa t) (z_sa t) +
      spodFrtoAmpNoDhVal V W A B (u_p ε t) (a_fam ε t) (da_fam ε t) (δa_fam ε t) (dz_fam ε t)
        (a_sa t) (z_sa t)) +
      ((dotProduct (a_sa t) ((spodN V W * spodAmpBlockDiag (a_fam ε t)) *ᵥ dδz_fam ε t) +
        dotProduct (z_sa t) (((spodAmpBlockDiag (a_fam ε t))ᵀ * spodM2 W *
          spodAmpBlockDiag (a_fam ε t)) *ᵥ dδz_fam ε t)) +
      frtoShiftNoDhVal V W X A B (u_p ε t) (a_fam ε t) (da_fam ε t) (dz_fam ε t) (δz_fam ε t)
        (a_sa t) (z_sa t)) +
      -(dotProduct (a_sa t) (Vᵀ *ᵥ (B *ᵥ δu t)) +
        dotProduct (z_sa t) ((spodAmpBlockDiag (a_fam ε t))ᵀ *ᵥ (Wᵀ *ᵥ (B *ᵥ δu t))))
  have hG_p : ContinuousOn (fun q : ℝ × ℝ ↦ G q.1 q.2) S :=
    continuousOn_spodFrtoConstrVal A B hV_p hW_p hu_p_c ha_c hda_c hdz_c
      (cSnd hasa_c B₀) (cSnd hzsa_c B₀)
  have hG_c : ∀ ε ∈ B₀, ContinuousOn (G ε) (Icc 0 t_f) := fun ε hε ↦
    hG_p.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht ↦ ⟨hε, ht⟩)
  have hG'_c : ContinuousOn (fun q : ℝ × ℝ ↦ G' q.1 q.2) S :=
    (((continuousOn_spodFrtoAmpDhVal hV_p hW_p ha_c hdδa_c (cSnd hasa_c B₀) (cSnd hzsa_c B₀)).add
      (continuousOn_spodFrtoAmpNoDhVal A B hV_p hW_p hu_p_c ha_c hda_c hδa_c hdz_c (cSnd hasa_c B₀)
        (cSnd hzsa_c B₀))).add
      ((cFrtoShiftDh hV_p hW_p ha_c hdδz_c (cSnd hasa_c B₀) (cSnd hzsa_c B₀)).add
      (cFrtoShiftNoDh A B hV_p hW_p hX_p hu_p_c ha_c hda_c hdz_c hδz_c
        (cSnd hasa_c B₀) (cSnd hzsa_c B₀)))).add
      ((cDot (cSnd hasa_c B₀) (cMulVec (cMatTr hV_p)
          (cMulVec (continuousOn_const (c := B)) (cSnd hδu_c B₀)))).add
        (cDot (cSnd hzsa_c B₀) (cMulVec (cMatTr (cAmpDiag ha_c)) (cMulVec (cMatTr hW_p)
          (cMulVec (continuousOn_const (c := B)) (cSnd hδu_c B₀)))))).neg
  have hd_G : ∀ ε ∈ B₀, ∀ t ∈ Icc 0 t_f, HasDerivAt (fun ξ ↦ G ξ t) (G' ε t) ε :=
    fun ε hε t ht ↦ by
      have ha_ε := ha_d ε hε t ht; have hda_ε := hda_d ε hε t ht
      have hz_ε := hz_d ε hε t ht; have hdz_ε := hdz_d ε hε t ht
      have hT_ε := fun k ↦ hT k (z_fam ε t k); have hdT_ε := fun k ↦ hdT k (z_fam ε t k)
      have hu_ε : HasDerivAt (fun ξ ↦ B *ᵥ u_p ξ t) (B *ᵥ δu t) ε :=
        hasDerivAt_const_mulVec B (by
          rw [hasDerivAt_pi]; intro j
          refine (((hasDerivAt_const ε (u t j)).add
            ((hasDerivAt_id ε).mul_const (δu t j))).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun ξ ↦ ?_)).congr_deriv (by ring)
          simp [u_p, smul_eq_mul])
      have hD_mv : ∀ v₀ : κ → ℝ, HasDerivAt (fun ξ ↦ spodAmpBlockDiag (a_fam ξ t) *ᵥ v₀)
          (spodAmpBlockDiag (δa_fam ε t) *ᵥ v₀) ε :=
        fun v₀ ↦ hasDerivAt_spodAmpBlockDiag_mulVec ha_ε v₀
      have hDt_mv : ∀ v₀ : Sigma ρ → ℝ, HasDerivAt
          (fun ξ ↦ (spodAmpBlockDiag (a_fam ξ t))ᵀ *ᵥ v₀)
          ((spodAmpBlockDiag (δa_fam ε t))ᵀ *ᵥ v₀) ε :=
        fun v₀ ↦ hasDerivAt_transpose_spodAmpBlockDiag_mulVec ha_ε v₀
      have hDdz_ε := hasDerivAt_dynBilin hD_mv hdz_ε
      have hrow1 := (((hasDerivAt_dynBilin
          (hasDerivAt_spodM1_mulVec T_bar dT_bar U hz_ε hT_ε) hda_ε).add
        (hasDerivAt_dynBilin
          (hasDerivAt_spodN_mulVec T_bar dT_bar ddT_bar U hz_ε hT_ε hdT_ε) hDdz_ε)).sub
        (hasDerivAt_dynBilin
          (hasDerivAt_spodA1_mulVec A T_bar dT_bar U hz_ε hT_ε) ha_ε)).sub
        (hasDerivAt_dynBilin
          (hasDerivAt_spodBasisMatrix_transpose_mulVec T_bar dT_bar U hz_ε hT_ε) hu_ε)
      have hrow2 := (((hasDerivAt_dynBilin hDt_mv (hasDerivAt_dynBilin
          (hasDerivAt_spodN_transpose_mulVec T_bar dT_bar ddT_bar U hz_ε hT_ε hdT_ε) hda_ε)).add
        (hasDerivAt_dynBilin hDt_mv (hasDerivAt_dynBilin
          (hasDerivAt_spodM2_mulVec dT_bar ddT_bar U hz_ε hdT_ε) hDdz_ε))).sub
        (hasDerivAt_dynBilin hDt_mv (hasDerivAt_dynBilin
          (hasDerivAt_spodA2_mulVec A T_bar dT_bar ddT_bar U hz_ε hT_ε hdT_ε) ha_ε))).sub
        (hasDerivAt_dynBilin hDt_mv (hasDerivAt_dynBilin
          (hasDerivAt_spodDerivBasisMatrix_transpose_mulVec dT_bar ddT_bar U hz_ε hdT_ε) hu_ε))
      have hfn : (fun ξ ↦ G ξ t) = fun ξ ↦
          let Vξ := spodBasisMatrix T_bar U (z_fam ξ t)
          let Wξ := spodDerivBasisMatrix dT_bar U (z_fam ξ t)
          let Dξ := spodAmpBlockDiag (a_fam ξ t)
          dotProduct (a_sa t) (spodM1 Vξ *ᵥ da_fam ξ t +
              spodN Vξ Wξ *ᵥ (Dξ *ᵥ dz_fam ξ t) - spodA1 A Vξ *ᵥ a_fam ξ t -
              Vξᵀ *ᵥ (B *ᵥ u_p ξ t)) +
            dotProduct (z_sa t) (Dξᵀ *ᵥ ((spodN Vξ Wξ)ᵀ *ᵥ da_fam ξ t) +
              Dξᵀ *ᵥ (spodM2 Wξ *ᵥ (Dξ *ᵥ dz_fam ξ t)) -
              Dξᵀ *ᵥ (spodA2 A Vξ Wξ *ᵥ a_fam ξ t) - Dξᵀ *ᵥ (Wξᵀ *ᵥ (B *ᵥ u_p ξ t))) := by
        ext ξ; dsimp only [G]; rw [spodFrtoConstrVal_def]
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hfn]
      refine ((hasDerivAt_dotProduct (hasDerivAt_const ε (a_sa t)) hrow1).add
        (hasDerivAt_dotProduct (hasDerivAt_const ε (z_sa t)) hrow2)).congr_deriv ?_
      dsimp only [G', frtoShiftNoDhVal]
      rw [spodFrtoAmpDhVal_def, spodFrtoAmpNoDhVal_def]
      simp only [zero_dotProduct, zero_add, Matrix.mulVec_add,
        Matrix.mulVec_mulVec, Matrix.mul_assoc, dotProduct_add, dotProduct_sub]; abel
  have hconstr_d := hasDerivAt_intervalIntegral_zero htf hG_c hG'_c hd_G
  have hlagr : (fun ε : ℝ ↦ spodFrtoLagrangian C T_bar dT_bar U A B q_d μ t_f
      (a_fam ε) (da_fam ε) (z_fam ε) (dz_fam ε) (u + ε • δu) a_sa z_sa) =
      fun ε : ℝ ↦ spodCost C T_bar U q_d μ t_f (a_fam ε) (z_fam ε) (u + ε • δu) -
        ∫ t in (0 : ℝ)..t_f, G ε t := by
    ext ε; rw [spodFrtoLagrangian_def]; simp only [G, u_p, spodFrtoConstrVal_def]
  have hVc := cSpodBasis T_bar U hT_c hz0_c
  have hWc : ContinuousOn (fun t ↦ spodDerivBasisMatrix dT_bar U (z_fam 0 t)) (Icc 0 t_f) := by
    simpa only [spodDerivBasisMatrix_def, spodBasisMatrix_def] using cSpodBasis dT_bar U hdT_c hz0_c
  have hXc : ContinuousOn (fun t ↦
      spodSecondDerivBasisMatrix ddT_bar U (z_fam 0 t)) (Icc 0 t_f) := by
    simpa only [spodSecondDerivBasisMatrix_def, spodBasisMatrix_def] using
      cSpodBasis ddT_bar U hddT_c hz0_c
  let e₀ := fun t ↦ C *ᵥ (spodLift (spodBasisMatrix T_bar U (z_fam 0 t)) (a_fam 0 t) - q_d t)
  let e_a := fun t ↦ C *ᵥ (spodBasisMatrix T_bar U (z_fam 0 t) *ᵥ δa_fam 0 t)
  let e_z := fun t ↦ C *ᵥ (spodDerivBasisMatrix dT_bar U (z_fam 0 t) *ᵥ
    (spodAmpBlockDiag (a_fam 0 t) *ᵥ δz_fam 0 t))
  have he₀_c : ContinuousOn e₀ (Icc 0 t_f) := by
    dsimp only [e₀]; simp only [spodLift_def]
    exact cMulVec (continuousOn_const (c := C)) ((cMulVec hVc ha0_c).sub hqd_c)
  have he_a_i := (cDot he₀_c (cMulVec (continuousOn_const (c := C))
    (cMulVec hVc hδa0_c))).intervalIntegrable_of_Icc (μ := volume) htf
  have he_z_i := (cDot he₀_c (cMulVec (continuousOn_const (c := C))
    (cMulVec hWc (cMulVec (cAmpDiag ha0_c) hδz0_c)))).intervalIntegrable_of_Icc (μ := volume) htf
  have hmu_i := ((cDot hu_c hδu_c).const_mul μ).intervalIntegrable_of_Icc (μ := volume) htf
  have ha_dh_i :=
    (continuousOn_spodFrtoAmpDhVal hVc hWc ha0_c hdδa0_c hasa_c hzsa_c).intervalIntegrable_of_Icc
      (μ := volume) htf
  have ha_nodh_i := (continuousOn_spodFrtoAmpNoDhVal A B hVc hWc hu_c ha0_c hda0_c hδa0_c hdz0_c
    hasa_c hzsa_c).intervalIntegrable_of_Icc (μ := volume) htf
  have hz_dh_i :=
    (cFrtoShiftDh hVc hWc ha0_c hdδz0_c hasa_c hzsa_c).intervalIntegrable_of_Icc (μ := volume) htf
  have hz_nodh_i := (cFrtoShiftNoDh A B hVc hWc hXc hu_c ha0_c hda0_c hdz0_c hδz0_c hasa_c
    hzsa_c).intervalIntegrable_of_Icc (μ := volume) htf
  have hu_i : IntervalIntegrable (fun t ↦ -(dotProduct (a_sa t)
        ((spodBasisMatrix T_bar U (z_fam 0 t))ᵀ *ᵥ (B *ᵥ δu t)) +
      dotProduct (z_sa t) ((spodAmpBlockDiag (a_fam 0 t))ᵀ *ᵥ
        ((spodDerivBasisMatrix dT_bar U (z_fam 0 t))ᵀ *ᵥ (B *ᵥ δu t))))) volume 0 t_f :=
    ((((cDot hasa_c (cMulVec (cMatTr hVc)
        (cMulVec (continuousOn_const (c := B)) hδu_c))).add
      (cDot hzsa_c (cMulVec (cMatTr (cAmpDiag ha0_c)) (cMulVec (cMatTr hWc)
        (cMulVec (continuousOn_const (c := B)) hδu_c))))).neg).congr
      (fun _ _ ↦ rfl)).intervalIntegrable_of_Icc (μ := volume) htf
  have hamp_id := spodFrto_amp_ibp_eq C T_bar dT_bar ddT_bar U A B q_d htf hT hdT hT_c hdT_c hddT_c
    hqd_c hu_c ha0_c hda0_c hδa0_c hdδa0_c hz0_c hdz0_c hasa_c hdasa_c hzsa_c hdzsa_c
    ha_t0 hδa_t0 hz_t0 hasa hzsa
  have hshift_id := shift_ibp_identity C T_bar dT_bar ddT_bar U A B q_d htf hT hdT hT_c hdT_c
    hddT_c hqd_c hu_c ha0_c hda0_c hz0_c hdz0_c hδz0_c hdδz0_c hasa_c hdasa_c hzsa_c hdzsa_c
    ha_t0 hz_t0 hδz_t0 hasa hzsa
  have hpomb_u : (∫ t in (0 : ℝ)..t_f, μ * dotProduct (u t) (δu t)) -
      (∫ t in (0 : ℝ)..t_f, -(dotProduct (a_sa t)
          ((spodBasisMatrix T_bar U (z_fam 0 t))ᵀ *ᵥ (B *ᵥ δu t)) +
        dotProduct (z_sa t) ((spodAmpBlockDiag (a_fam 0 t))ᵀ *ᵥ
          ((spodDerivBasisMatrix dT_bar U (z_fam 0 t))ᵀ *ᵥ (B *ᵥ δu t))))) =
      ∫ t in (0 : ℝ)..t_f,
        dotProduct (spodFrtoGrad T_bar dT_bar U B μ (a_fam 0) (z_fam 0) u a_sa z_sa t) (δu t) := by
    rw [← intervalIntegral.integral_sub hmu_i hu_i]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [spodFrtoGrad_apply]; simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [dot_mulVec_tr (spodBasisMatrix T_bar U (z_fam 0 t))ᵀ, Matrix.transpose_transpose,
      dot_mulVec_tr B, dot_mulVec_tr (spodAmpBlockDiag (a_fam 0 t))ᵀ, Matrix.transpose_transpose,
      dot_mulVec_tr (spodDerivBasisMatrix dT_bar U (z_fam 0 t))ᵀ, Matrix.transpose_transpose,
      dot_mulVec_tr B]
    ring
  have hcost_split : (∫ t in (0 : ℝ)..t_f,
        dotProduct (res 0 t) (res' 0 t) + μ * dotProduct (u t) (δu t)) =
      (∫ t in (0 : ℝ)..t_f, dotProduct (e₀ t) (e_a t)) +
        (∫ t in (0 : ℝ)..t_f, dotProduct (e₀ t) (e_z t)) +
        (∫ t in (0 : ℝ)..t_f, μ * dotProduct (u t) (δu t)) := by
    rw [← intervalIntegral.integral_add he_a_i he_z_i,
      ← intervalIntegral.integral_add (he_a_i.add he_z_i) hmu_i]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [res, res', e₀, e_a, e_z]; rw [Matrix.mulVec_add, dotProduct_add]
  have hconstr_split : (∫ t in (0 : ℝ)..t_f, G' 0 t) =
      ((∫ t in (0 : ℝ)..t_f, spodFrtoAmpDhVal (spodBasisMatrix T_bar U (z_fam 0 t))
          (spodDerivBasisMatrix dT_bar U (z_fam 0 t)) (a_fam 0 t) (dδa_fam 0 t)
          (a_sa t) (z_sa t)) +
        ∫ t in (0 : ℝ)..t_f, spodFrtoAmpNoDhVal (spodBasisMatrix T_bar U (z_fam 0 t))
          (spodDerivBasisMatrix dT_bar U (z_fam 0 t)) A B (u t) (a_fam 0 t) (da_fam 0 t)
          (δa_fam 0 t) (dz_fam 0 t) (a_sa t) (z_sa t)) +
      ((∫ t in (0 : ℝ)..t_f, dotProduct (a_sa t) ((spodN (spodBasisMatrix T_bar U (z_fam 0 t))
          (spodDerivBasisMatrix dT_bar U (z_fam 0 t)) * spodAmpBlockDiag (a_fam 0 t)) *ᵥ
          dδz_fam 0 t) + dotProduct (z_sa t) (((spodAmpBlockDiag (a_fam 0 t))ᵀ *
          spodM2 (spodDerivBasisMatrix dT_bar U (z_fam 0 t)) * spodAmpBlockDiag (a_fam 0 t)) *ᵥ
          dδz_fam 0 t)) +
        ∫ t in (0 : ℝ)..t_f, frtoShiftNoDhVal (spodBasisMatrix T_bar U (z_fam 0 t))
          (spodDerivBasisMatrix dT_bar U (z_fam 0 t))
          (spodSecondDerivBasisMatrix ddT_bar U (z_fam 0 t)) A B (u t)
          (a_fam 0 t) (da_fam 0 t) (dz_fam 0 t) (δz_fam 0 t) (a_sa t) (z_sa t)) +
      ∫ t in (0 : ℝ)..t_f, -(dotProduct (a_sa t)
          ((spodBasisMatrix T_bar U (z_fam 0 t))ᵀ *ᵥ (B *ᵥ δu t)) +
        dotProduct (z_sa t) ((spodAmpBlockDiag (a_fam 0 t))ᵀ *ᵥ
          ((spodDerivBasisMatrix dT_bar U (z_fam 0 t))ᵀ *ᵥ (B *ᵥ δu t)))) := by
    rw [← intervalIntegral.integral_add ha_dh_i ha_nodh_i,
      ← intervalIntegral.integral_add hz_dh_i hz_nodh_i,
      ← intervalIntegral.integral_add (ha_dh_i.add ha_nodh_i) (hz_dh_i.add hz_nodh_i),
      ← intervalIntegral.integral_add
        ((ha_dh_i.add ha_nodh_i).add (hz_dh_i.add hz_nodh_i)) hu_i]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [G', u_p, Pi.add_apply, Pi.smul_apply]; rw [zero_smul, add_zero]
  rw [hlagr]; refine (hcost_d.sub hconstr_d).congr_deriv ?_
  rw [hcost_split, hconstr_split]; linarith [hamp_id, hshift_id, hpomb_u]

/-- **Constrained Cost Sensitivity along Feasible ODE Curves**: along a `C^2` 1-parameter
feasible state-control curve `(a_fam ε, z_fam ε, u + ε • δu)` satisfying `IsSpodGalerkinODEAt`
on `[0, t_f]` for `ε ∈ closedBall 0 1` with `a_fam 0 = a_s`, `z_fam 0 = z_s`, and vanishing
initial state variations `(∂_ε a_fam|_{ε=0}) 0 = 0`, `(∂_ε z_fam|_{ε=0}) 0 = 0`, if
`(a_sa, z_sa)` solves `IsSpodFrtoAdjointSol`, then the directional derivative of the cost
`spodCost` at `ε = 0` equals `∫ t in 0..t_f, ⟨spodFrtoGrad ... t, δu t⟩`. -/
theorem hasDerivAt_spodCost_of_ode_curve [∀ k, DecidableEq (ρ k)]
    (C : Matrix p m ℝ) (T_bar dT_bar ddT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    (q_d : ℝ → m → ℝ) (μ : ℝ) {t_f : ℝ} (htf : 0 ≤ t_f)
    {a_s : ℝ → Sigma ρ → ℝ} {z_s : ℝ → κ → ℝ} {u δu : ℝ → n_c → ℝ}
    {a_sa : ℝ → Sigma ρ → ℝ} {z_sa : ℝ → κ → ℝ}
    {a_fam : ℝ → ℝ → Sigma ρ → ℝ} {z_fam : ℝ → ℝ → κ → ℝ}
    (hddT_c : ∀ k x y, Continuous (fun z ↦ ddT_bar k z x y))
    (hT : ∀ k z x y, HasDerivAt (fun ξ ↦ T_bar k ξ x y) (dT_bar k z x y) z)
    (hdT : ∀ k z x y, HasDerivAt (fun ξ ↦ dT_bar k ξ x y) (ddT_bar k z x y) z)
    (hqd_c : ContinuousOn q_d (Icc 0 t_f)) (hu_c : ContinuousOn u (Icc 0 t_f))
    (hδu_c : ContinuousOn δu (Icc 0 t_f))
    (hdasa_c : ContinuousOn (deriv a_sa) (Icc 0 t_f))
    (hdzsa_c : ContinuousOn (deriv z_sa) (Icc 0 t_f))
    (ha_smooth : ContDiff ℝ 2 (Function.uncurry a_fam))
    (hz_smooth : ContDiff ℝ 2 (Function.uncurry z_fam))
    (ha_0 : a_fam 0 = a_s) (hz_0 : z_fam 0 = z_s)
    (hδa_0 : deriv (fun ε ↦ a_fam ε 0) 0 = 0)
    (hδz_0 : deriv (fun ε ↦ z_fam ε 0) 0 = 0)
    (hode : ∀ ε ∈ Metric.closedBall (0 : ℝ) 1, ∀ t ∈ Icc 0 t_f,
      IsSpodGalerkinODEAt T_bar dT_bar U A B ((u + ε • δu) t)
        (a_fam ε t) (deriv (a_fam ε) t) (z_fam ε t) (deriv (z_fam ε) t))
    (hadj : IsSpodFrtoAdjointSol C T_bar dT_bar ddT_bar U A B q_d u t_f a_s z_s a_sa z_sa) :
    HasDerivAt (fun ε : ℝ ↦ spodCost C T_bar U q_d μ t_f (a_fam ε) (z_fam ε) (u + ε • δu))
      (∫ t in (0 : ℝ)..t_f,
        dotProduct (spodFrtoGrad T_bar dT_bar U B μ a_s z_s u a_sa z_sa t) (δu t)) 0 := by
  obtain ⟨ha_t_d, ha_e_d, hda_e_d, hδa_t0, hda_cd, hδa_cd, hdδa_c⟩ :=
    contDiff2_partials (Function.uncurry a_fam) ha_smooth
  obtain ⟨hz_t_d, hz_e_d, hdz_e_d, hδz_t0, hdz_cd, hδz_cd, hdδz_c⟩ :=
    contDiff2_partials (Function.uncurry z_fam) hz_smooth
  have hL_d := hasDerivAt_spodFrtoLagrangian_general htf C T_bar dT_bar ddT_bar U A B q_d μ
    hddT_c hT hdT hqd_c hu_c hδu_c hdasa_c hdzsa_c
    ha_smooth.continuous.continuousOn hda_cd.continuous.continuousOn
    hδa_cd.continuous.continuousOn hdδa_c.continuousOn
    hz_smooth.continuous.continuousOn hdz_cd.continuous.continuousOn
    hδz_cd.continuous.continuousOn hdδz_c.continuousOn
    (fun ε _ t _ ↦ ha_e_d ε t) (fun ε _ t _ ↦ hda_e_d ε t)
    (fun ε _ t _ ↦ hz_e_d ε t) (fun ε _ t _ ↦ hdz_e_d ε t)
    (fun t _ ↦ ha_t_d 0 t) (fun t _ ↦ hz_t_d 0 t)
    (fun t ht ↦ (hadj.1 t ht).1.hasDerivAt) (fun t ht ↦ (hadj.1 t ht).2.1.hasDerivAt)
    (fun t _ ↦ hδa_t0 t) (fun t _ ↦ hδz_t0 t)
  have hL_eq_cost : ∀ ε ∈ Metric.closedBall (0 : ℝ) 1,
      spodCost C T_bar U q_d μ t_f (a_fam ε) (z_fam ε) (u + ε • δu) =
      spodFrtoLagrangian C T_bar dT_bar U A B q_d μ t_f
        (a_fam ε) (fun t ↦ fderiv ℝ (Function.uncurry a_fam) (ε, t) (0, 1))
        (z_fam ε) (fun t ↦ fderiv ℝ (Function.uncurry z_fam) (ε, t) (0, 1))
        (u + ε • δu) a_sa z_sa := fun ε hε ↦ by
    refine (spodFrtoLagrangian_eq_spodCost_of_ode C T_bar dT_bar U A B q_d μ htf ?_
      a_sa z_sa).symm
    intro t ht; have ho := hode ε hε t ht
    have hda_eq : deriv (a_fam ε) t = fderiv ℝ (Function.uncurry a_fam) (ε, t) (0, 1) :=
      (ha_t_d ε t).deriv
    have hdz_eq : deriv (z_fam ε) t = fderiv ℝ (Function.uncurry z_fam) (ε, t) (0, 1) :=
      (hz_t_d ε t).deriv
    rwa [← hda_eq, ← hdz_eq]
  have hL_congr := hL_d.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Metric.closedBall_mem_nhds 0 one_pos) hL_eq_cost)
  have hδa00 : fderiv ℝ (Function.uncurry a_fam) (0, 0) (1, 0) = 0 := by
    have hd0 : HasDerivAt (fun ξ ↦ a_fam ξ 0) (fderiv ℝ (Function.uncurry a_fam) (0, 0) (1, 0)) 0 :=
      ha_e_d 0 0
    rw [← hd0.deriv]; exact hδa_0
  have hδz00 : fderiv ℝ (Function.uncurry z_fam) (0, 0) (1, 0) = 0 := by
    have hd0 : HasDerivAt (fun ξ ↦ z_fam ξ 0) (fderiv ℝ (Function.uncurry z_fam) (0, 0) (1, 0)) 0 :=
      hz_e_d 0 0
    rw [← hd0.deriv]; exact hδz_0
  have hadj_comp := fun t ht ↦ (isSpodFrtoAdjointODEAt_iff_components C T_bar dT_bar ddT_bar U A B
    (q_d t) (u t) (a_s t) (deriv a_s t) (z_s t) (deriv z_s t)
    (a_sa t) (deriv a_sa t) (z_sa t) (deriv z_sa t)).mp (hadj.1 t ht).2.2
  have hterm_comp := (isSpodFrtoAdjointTerminal_iff_components T_bar dT_bar U
    (a_s t_f) (z_s t_f) (a_sa t_f) (z_sa t_f)).mp hadj.2
  have hda0_eq : (fun t ↦ fderiv ℝ (Function.uncurry a_fam) (0, t) (0, 1)) = deriv a_s := by
    ext t; have ht0 : HasDerivAt (a_fam 0) (fderiv ℝ (Function.uncurry a_fam) (0, t) (0, 1)) t :=
      ha_t_d 0 t
    rw [← ht0.deriv, ha_0]
  have hdz0_eq : (fun t ↦ fderiv ℝ (Function.uncurry z_fam) (0, t) (0, 1)) = deriv z_s := by
    ext t; have ht0 : HasDerivAt (z_fam 0) (fderiv ℝ (Function.uncurry z_fam) (0, t) (0, 1)) t :=
      hz_t_d 0 t
    rw [← ht0.deriv, hz_0]
  have hamp_zero_bulk : ∫ t in (0 : ℝ)..t_f,
      dotProduct (spodFrtoAdjoint1Lhs C T_bar dT_bar ddT_bar U A B (q_d t) (u t)
        (a_fam 0 t) (fderiv ℝ (Function.uncurry a_fam) (0, t) (0, 1))
        (z_fam 0 t) (fderiv ℝ (Function.uncurry z_fam) (0, t) (0, 1))
        (a_sa t) (deriv a_sa t) (z_sa t) (deriv z_sa t))
        (fderiv ℝ (Function.uncurry a_fam) (0, t) (1, 0)) = 0 := by
    trans ∫ _ in (0 : ℝ)..t_f, (0 : ℝ)
    · refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have ht' := uIcc_of_le htf ▸ ht
      change dotProduct (spodFrtoAdjoint1Lhs C T_bar dT_bar ddT_bar U A B (q_d t) (u t)
        (a_fam 0 t) ((fun s ↦ fderiv ℝ (Function.uncurry a_fam) (0, s) (0, 1)) t)
        (z_fam 0 t) ((fun s ↦ fderiv ℝ (Function.uncurry z_fam) (0, s) (0, 1)) t)
        (a_sa t) (deriv a_sa t) (z_sa t) (deriv z_sa t)) _ = 0
      rw [ha_0, hz_0, hda0_eq, hdz0_eq,
        (isSpodFrtoAdjoint1At_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp (hadj_comp t ht').1,
        zero_dotProduct]
    · exact intervalIntegral.integral_zero
  have hshift_zero_bulk : ∫ t in (0 : ℝ)..t_f,
      dotProduct (spodFrtoAdjoint2Lhs C T_bar dT_bar ddT_bar U A B (q_d t) (u t)
        (a_fam 0 t) (fderiv ℝ (Function.uncurry a_fam) (0, t) (0, 1))
        (z_fam 0 t) (fderiv ℝ (Function.uncurry z_fam) (0, t) (0, 1))
        (a_sa t) (deriv a_sa t) (z_sa t) (deriv z_sa t))
        (fderiv ℝ (Function.uncurry z_fam) (0, t) (1, 0)) = 0 := by
    trans ∫ _ in (0 : ℝ)..t_f, (0 : ℝ)
    · refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have ht' := uIcc_of_le htf ▸ ht
      change dotProduct (spodFrtoAdjoint2Lhs C T_bar dT_bar ddT_bar U A B (q_d t) (u t)
        (a_fam 0 t) ((fun s ↦ fderiv ℝ (Function.uncurry a_fam) (0, s) (0, 1)) t)
        (z_fam 0 t) ((fun s ↦ fderiv ℝ (Function.uncurry z_fam) (0, s) (0, 1)) t)
        (a_sa t) (deriv a_sa t) (z_sa t) (deriv z_sa t)) _ = 0
      rw [ha_0, hz_0, hda0_eq, hdz0_eq,
        (isSpodFrtoAdjoint2At_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp (hadj_comp t ht').2,
        zero_dotProduct]
    · exact intervalIntegral.integral_zero
  have ht1 := (isSpodFrtoTerminal1_iff T_bar dT_bar U (a_s t_f) (z_s t_f)
    (a_sa t_f) (z_sa t_f)).mp hterm_comp.1
  have ht2 := (isSpodFrtoTerminal2_iff T_bar dT_bar U (a_s t_f) (z_s t_f)
    (a_sa t_f) (z_sa t_f)).mp hterm_comp.2
  refine hL_congr.congr_deriv ?_
  rw [hamp_zero_bulk, hshift_zero_bulk, hδa00, hδz00, ha_0, hz_0, dotProduct_zero, dotProduct_zero,
    sub_zero, sub_zero]
  rw [show (spodM1 (spodBasisMatrix T_bar U (z_s t_f)))ᵀ *ᵥ a_sa t_f +
      (spodN (spodBasisMatrix T_bar U (z_s t_f)) (spodDerivBasisMatrix dT_bar U (z_s t_f)) *
        spodAmpBlockDiag (a_s t_f)) *ᵥ z_sa t_f = 0 by rw [ht1, neg_add_cancel]]
  rw [show ((spodAmpBlockDiag (a_s t_f))ᵀ *
        (spodN (spodBasisMatrix T_bar U (z_s t_f))
          (spodDerivBasisMatrix dT_bar U (z_s t_f)))ᵀ) *ᵥ a_sa t_f +
      ((spodAmpBlockDiag (a_s t_f))ᵀ *
        (spodM2 (spodDerivBasisMatrix dT_bar U (z_s t_f)))ᵀ *
        spodAmpBlockDiag (a_s t_f)) *ᵥ z_sa t_f = 0 by rw [ht2, neg_add_cancel]]
  simp

/-- **Constrained First-Order Necessary Optimality (`OC^{FRTO}_{sPOD-G}`)**: for `0 < t_f`, if
`(a_s, z_s, u)` solves `IsSpodGalerkinSol`, `(a_sa, z_sa)` solves `IsSpodFrtoAdjointSol`, and
every smooth control direction `δu` embeds into a local-minimizing `C^2` 1-parameter feasible
state-control curve around `ε = 0` with fixed initial state variation, then
`IsSpodFrtoOptimality` holds (all 5 equations of the FRTO optimality system). -/
theorem isSpodFrtoOptimality_of_isLocalMin [∀ k, DecidableEq (ρ k)]
    (C : Matrix p m ℝ) (T_bar dT_bar ddT_bar : κ → ℝ → Matrix m m ℝ)
    (U : ∀ k, Matrix m (ρ k) ℝ) (A : Matrix m m ℝ) (B : Matrix m n_c ℝ)
    (q₀ : m → ℝ) (z₀ : κ → ℝ) (q_d : ℝ → m → ℝ) (μ : ℝ) {t_f : ℝ} (htf : 0 < t_f)
    {a_s : ℝ → Sigma ρ → ℝ} {z_s : ℝ → κ → ℝ} {u : ℝ → n_c → ℝ}
    {a_sa : ℝ → Sigma ρ → ℝ} {z_sa : ℝ → κ → ℝ}
    (hddT_c : ∀ k x y, Continuous (fun z ↦ ddT_bar k z x y))
    (hT : ∀ k z x y, HasDerivAt (fun ξ ↦ T_bar k ξ x y) (dT_bar k z x y) z)
    (hdT : ∀ k z x y, HasDerivAt (fun ξ ↦ dT_bar k ξ x y) (ddT_bar k z x y) z)
    (hqd_c : ContinuousOn q_d (Icc 0 t_f)) (hu_c : ContinuousOn u (Icc 0 t_f))
    (hdasa_c : ContinuousOn (deriv a_sa) (Icc 0 t_f))
    (hdzsa_c : ContinuousOn (deriv z_sa) (Icc 0 t_f))
    (hstate : IsSpodGalerkinSol T_bar dT_bar U A B q₀ z₀ u t_f a_s z_s)
    (hadj : IsSpodFrtoAdjointSol C T_bar dT_bar ddT_bar U A B q_d u t_f a_s z_s a_sa z_sa)
    (hmin : ∀ δu : ℝ → n_c → ℝ, ContDiff ℝ ∞ δu →
      ∃ (a_fam : ℝ → ℝ → Sigma ρ → ℝ) (z_fam : ℝ → ℝ → κ → ℝ),
        ContDiff ℝ 2 (Function.uncurry a_fam) ∧ ContDiff ℝ 2 (Function.uncurry z_fam) ∧
        a_fam 0 = a_s ∧ z_fam 0 = z_s ∧
        deriv (fun ε ↦ a_fam ε 0) 0 = 0 ∧ deriv (fun ε ↦ z_fam ε 0) 0 = 0 ∧
        (∀ ε ∈ Metric.closedBall (0 : ℝ) 1, ∀ t ∈ Icc 0 t_f,
          IsSpodGalerkinODEAt T_bar dT_bar U A B ((u + ε • δu) t)
            (a_fam ε t) (deriv (a_fam ε) t) (z_fam ε t) (deriv (z_fam ε) t)) ∧
        IsLocalMin (fun ε : ℝ ↦ spodCost C T_bar U q_d μ t_f (a_fam ε) (z_fam ε) (u + ε • δu))
          0) :
    IsSpodFrtoOptimality C T_bar dT_bar ddT_bar U A B q₀ z₀ q_d μ t_f a_s z_s u a_sa z_sa := by
  have hT_c : ∀ k x y, Continuous (fun z ↦ T_bar k z x y) := fun k x y ↦
    continuous_iff_continuousAt.mpr fun z ↦ (hT k z x y).continuousAt
  have hdT_c : ∀ k x y, Continuous (fun z ↦ dT_bar k z x y) := fun k x y ↦
    continuous_iff_continuousAt.mpr fun z ↦ (hdT k z x y).continuousAt
  have hg_c := continuousOn_spodFrtoGrad T_bar dT_bar U B μ hT_c hdT_c
    (fun t ht ↦ (hstate.1 t ht).1.continuousAt.continuousWithinAt)
    (fun t ht ↦ (hstate.1 t ht).2.1.continuousAt.continuousWithinAt) hu_c
    (fun t ht ↦ (hadj.1 t ht).1.continuousAt.continuousWithinAt)
    (fun t ht ↦ (hadj.1 t ht).2.1.continuousAt.continuousWithinAt)
  refine ⟨hstate, hadj, (eq_zero_of_smooth_variation htf hg_c).mp fun δu hδu ↦ ?_⟩
  obtain ⟨a_fam, z_fam, ha_sm, hz_sm, ha0, hz0, hda0, hdz0, hode_fam, hloc⟩ := hmin δu hδu
  exact hloc.hasDerivAt_eq_zero (hasDerivAt_spodCost_of_ode_curve C T_bar dT_bar ddT_bar U A B q_d
    μ htf.le hddT_c hT hdT hqd_c hu_c hδu.continuous.continuousOn hdasa_c hdzsa_c
    ha_sm hz_sm ha0 hz0 hda0 hdz0 hode_fam hadj)

end ConstrainedNecessity

end Papers.arxiv_2412_18950
