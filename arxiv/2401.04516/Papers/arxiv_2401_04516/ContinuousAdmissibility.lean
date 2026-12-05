module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davor Dragičević,
   "Hyers-Ulam stability for finite-dimensional nonautonomous dynamics",
   arXiv:2401.04516 (v1), https://arxiv.org/abs/2401.04516. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied.
   See README.md. -/
public import Papers.arxiv_2401_04516.ContinuousDefs
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Continuous-Time Half-Line Admissibility and Time-Reversal Symmetries
Half-line admissibility for continuous linear differential equations $x' = A(t)x$ on a real
finite-dimensional normed space $E$ (covering $\mathbb{R}^d$ with any norm and operator norm):
bounded Green operator construction via the closed graph theorem, cutoff approximation of
coordinate integrals, time-reversal symmetries between $[0, \infty)$ and $(-\infty, 0]$, and
Coppel's half-line admissibility theorem yielding summable dichotomies on $[0, \infty)$ and
$(-\infty, 0]$ from continuous-time Hyers–Ulam stability.

## Main declarations

- **Time-reversal symmetries**: `linearODEEvol_timeRev`, `contStableSubspace_timeRev`,
  `contUnstableSubspace_timeRev`, `isContHyersUlamStable_timeRev`,
  `hasSummableDichotomyOn_Ici_timeRev_iff`.
- **Half-line admissibility**: `hasSummableDichotomyOn_Ici_of_contHyersUlam`,
  `hasSummableDichotomyOn_Iic_of_contHyersUlam`.

## Source correspondence

Used in the proof of Section 3 of Davor Dragičević, "Hyers-Ulam
stability for finite-dimensional nonautonomous dynamics", arXiv:2401.04516v1, formalizing
Coppel's half-line admissibility theorem (W. A. Coppel, *Stability and Asymptotic Behavior of
Differential Equations*, Heath, 1965, Theorem 1, p. 131).

## Formalization Notes

None (works with any complement $Z \subseteq \mathcal{U}$ of $\mathcal{S}$ and $Z' \subseteq
\mathcal{S}$ of $\mathcal{U}$, compatible with the repaired subspace sum in `ContinuousDefs.lean`).
-/

@[expose] public section
namespace Papers.arxiv_2401_04516
open Dynamics Filter Function MeasureTheory Set
open scoped Topology ENNReal

/-! ### 1. Bounded Green operator on $[0, \infty)$ and cutoff approximation -/

section HalfLineGreen
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def IsHalfLineGreenSol (A : ℝ → E →L[ℝ] E) (Z : Submodule ℝ E) (z x : ℝ → E) : Prop :=
  x 0 ∈ Z ∧
    (∀ t ≥ (0 : ℝ), x t = linearODEEvol A t 0 (x 0) +
      ∫ s in (0 : ℝ)..t, linearODEEvol A t s (z s)) ∧
    (∀ t ≤ (0 : ℝ), x t = linearODEEvol A t 0 (x 0))

private lemma isHalfLineGreenSol_unique {A : ℝ → E →L[ℝ] E} {Z : Submodule ℝ E}
    (hdisj : Disjoint (contStableSubspace A) Z) {z x₁ x₂ : ℝ → E}
    (hx₁ : IsHalfLineGreenSol A Z z x₁) (hx₂ : IsHalfLineGreenSol A Z z x₂)
    {M₁ M₂ : ℝ} (hb₁ : ∀ t ≥ (0 : ℝ), ‖x₁ t‖ ≤ M₁) (hb₂ : ∀ t ≥ (0 : ℝ), ‖x₂ t‖ ≤ M₂) :
    x₁ = x₂ := by
  have hdiff_nonneg : ∀ t ≥ (0 : ℝ), x₁ t - x₂ t = linearODEEvol A t 0 (x₁ 0 - x₂ 0) :=
    fun t ht ↦ by rw [hx₁.2.1 t ht, hx₂.2.1 t ht, map_sub]; abel
  have hmemS : x₁ 0 - x₂ 0 ∈ contStableSubspace A := ⟨M₁ + M₂, fun t ht ↦ by
    rw [← hdiff_nonneg t ht]; exact (norm_sub_le _ _).trans (add_le_add (hb₁ t ht) (hb₂ t ht))⟩
  have h0 : x₁ 0 = x₂ 0 := sub_eq_zero.mp <|
    Submodule.disjoint_def.mp hdisj (x₁ 0 - x₂ 0) hmemS (Z.sub_mem hx₁.1 hx₂.1)
  funext t; rcases le_total 0 t with ht | ht
  · exact sub_eq_zero.mp ((hdiff_nonneg t ht).trans (by simp [h0]))
  · rw [hx₁.2.2 t ht, hx₂.2.2 t ht, h0]

private lemma exists_halfLineGreenSol_bcf [CompleteSpace E] {A : ℝ → E →L[ℝ] E}
    (hA : Continuous A) {L : ℝ} (hHU : IsContHyersUlamStableWith A L)
    {Z : Submodule ℝ E} (hZ_le : Z ≤ contUnstableSubspace A)
    (hcompl : IsCompl (contStableSubspace A) Z)
    (htc : Submodule.IsTopCompl (contStableSubspace A) Z) (z : BoundedContinuousFunction ℝ E) :
    ∃! x : BoundedContinuousFunction ℝ E, IsHalfLineGreenSol A Z z x := by
  let P₀ : E →L[ℝ] E := (contStableSubspace A).projectionL Z htc
  have hP₀_idem : IsIdempotentElem P₀ := Submodule.isIdempotentElem_projectionL htc
  have hP₀_range : LinearMap.range (P₀ : E →ₗ[ℝ] E) = contStableSubspace A :=
    Submodule.range_projectionL htc
  have hP₀_ker : LinearMap.ker (P₀ : E →ₗ[ℝ] E) = Z := Submodule.ker_projectionL htc
  obtain ⟨x₀, hx₀_c1, hx₀_eq, hx₀_bd⟩ := exists_bounded_inhomogeneous_Ici_of_contHyersUlam
    hA hHU z.continuous.continuousOn (norm_nonneg z) fun t _ ↦ z.norm_coe_le_norm t
  set s₀ : E := P₀ (x₀ 0); set u₀ : E := x₀ 0 - s₀
  have hu₀_mem : u₀ ∈ Z := by
    rw [← hP₀_ker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    have hPP : P₀ (P₀ (x₀ 0)) = P₀ (x₀ 0) :=
      DFunLike.congr_fun (comp_self_of_idem hP₀_idem) (x₀ 0)
    simp [u₀, s₀, hPP]
  obtain ⟨Cs, hCs⟩ := (hP₀_range ▸ ⟨x₀ 0, rfl⟩ : s₀ ∈ contStableSubspace A)
  obtain ⟨Cu, hCu⟩ := hZ_le hu₀_mem
  have hT := isLinearODEEvol_linearODEEvol hA
  have hx₀_voc : ∀ t ≥ (0 : ℝ),
      x₀ t = linearODEEvol A t 0 (x₀ 0) + ∫ s in (0 : ℝ)..t, linearODEEvol A t s (z s) := by
    intro t ht
    let z' : ℝ → E := fun r ↦ if 0 ≤ r then z r else deriv x₀ r - A r (x₀ r)
    have hz'_cont : Continuous z' := by
      refine Continuous.if_le z.continuous
        ((contDiff_one_iff_deriv.mp hx₀_c1).2.sub (hA.clm_apply hx₀_c1.continuous))
        continuous_const continuous_id fun r hr ↦ ?_
      rw [← hr, hx₀_eq 0 le_rfl]; abel
    have hx₀_all : ∀ r : ℝ, HasDerivAt x₀ (A r (x₀ r) + z' r) r := fun r ↦ by
      refine ((hx₀_c1.differentiable one_ne_zero r).hasDerivAt).congr_deriv ?_
      dsimp only [z']
      split_ifs with hr
      · exact hx₀_eq r hr
      · abel
    have hvoc := eq_linearODEEvol_add_integral hA hz'_cont hx₀_all 0 t
    have hint_eq : ∫ s in (0 : ℝ)..t, linearODEEvol A t s (z' s) =
        ∫ s in (0 : ℝ)..t, linearODEEvol A t s (z s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht] at hs; dsimp only [z']; split_ifs <;> [rfl; linarith [hs.1]]
    rwa [hint_eq] at hvoc
  let f : ℝ → E := fun t ↦ if 0 ≤ t then x₀ t - linearODEEvol A t 0 s₀ else linearODEEvol A t 0 u₀
  have hf_cont : Continuous f := by
    refine Continuous.if_le
      (hx₀_c1.continuous.sub ((continuous_linearODEEvol_fst hA 0).clm_apply continuous_const))
      ((continuous_linearODEEvol_fst hA 0).clm_apply continuous_const)
      continuous_const continuous_id fun t ht ↦ ?_
    rw [← ht, DFunLike.congr_fun (hT.diag 0) s₀, DFunLike.congr_fun (hT.diag 0) u₀,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]
  have hf_bd : ∀ t : ℝ, ‖f t‖ ≤ max (L * ‖z‖ + Cs) Cu := fun t ↦ by
    dsimp only [f]; split_ifs with ht
    · exact ((norm_sub_le _ _).trans (add_le_add (hx₀_bd t) (hCs t ht))).trans (le_max_left _ _)
    · exact (hCu t (not_le.mp ht).le).trans (le_max_right _ _)
  let x : BoundedContinuousFunction ℝ E :=
    BoundedContinuousFunction.ofNormedAddCommGroup f hf_cont _ hf_bd
  have hx_green : IsHalfLineGreenSol A Z z x := by
    have hx0_eq_u0 : x 0 = u₀ := by
      change f 0 = u₀; dsimp only [f]; split_ifs
      · rw [DFunLike.congr_fun (hT.diag 0) s₀, ContinuousLinearMap.id_apply]
      · linarith
    refine ⟨hx0_eq_u0 ▸ hu₀_mem, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · change f t = linearODEEvol A t 0 (x 0) + ∫ s in (0 : ℝ)..t, linearODEEvol A t s (z s)
      dsimp only [f]; split_ifs
      · rw [hx₀_voc t ht, hx0_eq_u0]; dsimp only [u₀]; rw [map_sub]; abel
      · linarith
    · change f t = linearODEEvol A t 0 (x 0); dsimp only [f]; split_ifs with ht0
      · rw [le_antisymm ht ht0, hx0_eq_u0, DFunLike.congr_fun (hT.diag 0) s₀,
          DFunLike.congr_fun (hT.diag 0) u₀, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.id_apply]
      · rw [hx0_eq_u0]
  refine ⟨x, hx_green, fun y hy ↦ ?_⟩
  ext t; exact congrFun (isHalfLineGreenSol_unique hcompl.disjoint hy hx_green
    (fun s _ ↦ y.norm_coe_le_norm s) (fun s _ ↦ x.norm_coe_le_norm s)) t

private lemma halfLineGreen_seqClosedGraph [CompleteSpace E] {A : ℝ → E →L[ℝ] E}
    (hA : Continuous A) {Z : Submodule ℝ E} (hZ_closed : IsClosed (Z : Set E))
    (hdisj : Disjoint (contStableSubspace A) Z)
    (g : BoundedContinuousFunction ℝ E →ₗ[ℝ] BoundedContinuousFunction ℝ E)
    (hg : ∀ z : BoundedContinuousFunction ℝ E, IsHalfLineGreenSol A Z z (g z))
    (u : ℕ → BoundedContinuousFunction ℝ E) (z x : BoundedContinuousFunction ℝ E)
    (hu : Tendsto u atTop (𝓝 z)) (hgu : Tendsto (g ∘ u) atTop (𝓝 x)) : x = g z := by
  have hpt : ∀ t : ℝ, Tendsto (fun n ↦ (g (u n)) t) atTop (𝓝 (x t)) := fun t ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hgu ⊢
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (g (u n) - x).norm_coe_le_norm t) hgu
  have hx0 : x 0 ∈ Z := hZ_closed.mem_of_tendsto (hpt 0) (Eventually.of_forall fun n ↦ (hg (u n)).1)
  have hx_nonpos : ∀ t ≤ (0 : ℝ), x t = linearODEEvol A t 0 (x 0) := fun t ht ↦ by
    have hpt_t := hpt t
    rw [show (fun n ↦ (g (u n)) t) = fun n ↦ linearODEEvol A t 0 ((g (u n)) 0) from
      funext fun n ↦ (hg (u n)).2.2 t ht] at hpt_t
    exact tendsto_nhds_unique hpt_t (((linearODEEvol A t 0).continuous.tendsto (x 0)).comp (hpt 0))
  have hx_nonneg : ∀ t ≥ (0 : ℝ),
      x t = linearODEEvol A t 0 (x 0) + ∫ s in (0 : ℝ)..t, linearODEEvol A t s (z s) := by
    intro t ht
    obtain ⟨Mt, hMt⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_linearODEEvol_snd hA t).norm.continuousOn (s := Icc 0 t)
    set M : ℝ := max Mt 0
    have hMt' : ∀ s ∈ Icc (0 : ℝ) t, ‖linearODEEvol A t s‖ ≤ M := fun s hs ↦
      ((Real.norm_of_nonneg (norm_nonneg _)).symm.trans_le (hMt s hs)).trans (le_max_left _ _)
    have hint_tendsto : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t, linearODEEvol A t s (u n s))
        atTop (𝓝 (∫ s in (0 : ℝ)..t, linearODEEvol A t s (z s))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero] at hu ⊢
      have hbd_n : ∀ n : ℕ, ‖(∫ s in (0 : ℝ)..t, linearODEEvol A t s (u n s)) -
          ∫ s in (0 : ℝ)..t, linearODEEvol A t s (z s)‖ ≤ (M * ‖u n - z‖) * |t - 0| := fun n ↦ by
        have hc1 : Continuous fun s : ℝ ↦ linearODEEvol A t s (u n s) :=
          (continuous_linearODEEvol_snd hA t).clm_apply (u n).continuous
        have hc2 : Continuous fun s : ℝ ↦ linearODEEvol A t s (z s) :=
          (continuous_linearODEEvol_snd hA t).clm_apply z.continuous
        rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 t)
          (hc2.intervalIntegrable 0 t)]
        refine intervalIntegral.norm_integral_le_of_norm_le_const (C := M * ‖u n - z‖) fun s hs ↦ ?_
        rw [uIoc_of_le ht] at hs; rw [← map_sub]
        exact (ContinuousLinearMap.le_opNorm _ _).trans <|
          mul_le_mul (hMt' s ⟨hs.1.le, hs.2⟩) ((u n - z).norm_coe_le_norm s)
            (norm_nonneg _) (le_max_right _ _)
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd_n
        (by simpa using ((tendsto_const_nhds (x := M)).mul hu).mul_const |t - 0|)
    have hpt_t := hpt t
    rw [show (fun n ↦ (g (u n)) t) = fun n ↦ linearODEEvol A t 0 ((g (u n)) 0) +
        ∫ s in (0 : ℝ)..t, linearODEEvol A t s (u n s) from
      funext fun n ↦ (hg (u n)).2.1 t ht] at hpt_t
    exact tendsto_nhds_unique hpt_t
      ((((linearODEEvol A t 0).continuous.tendsto (x 0)).comp (hpt 0)).add hint_tendsto)
  ext t; exact congrFun (isHalfLineGreenSol_unique hdisj ⟨hx0, hx_nonneg, hx_nonpos⟩ (hg z)
    (fun s _ ↦ x.norm_coe_le_norm s) (fun s _ ↦ (g z).norm_coe_le_norm s)) t

private noncomputable def halfLineGreenCLM [CompleteSpace E] {A : ℝ → E →L[ℝ] E}
    (hA : Continuous A) {L : ℝ} (hHU : IsContHyersUlamStableWith A L)
    {Z : Submodule ℝ E} (hZ_closed : IsClosed (Z : Set E))
    (hZ_le : Z ≤ contUnstableSubspace A) (hcompl : IsCompl (contStableSubspace A) Z)
    (htc : Submodule.IsTopCompl (contStableSubspace A) Z) :
    BoundedContinuousFunction ℝ E →L[ℝ] BoundedContinuousFunction ℝ E :=
  let huniq := fun z ↦ exists_halfLineGreenSol_bcf hA hHU hZ_le hcompl htc z
  let g : BoundedContinuousFunction ℝ E →ₗ[ℝ] BoundedContinuousFunction ℝ E :=
    { toFun := fun z ↦ (huniq z).choose
      map_add' := fun z₁ z₂ ↦ by
        have hx1 := (huniq z₁).choose_spec.1; have hx2 := (huniq z₂).choose_spec.1
        refine (huniq (z₁ + z₂)).unique (huniq (z₁ + z₂)).choose_spec.1
          ⟨Z.add_mem hx1.1 hx2.1, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
        · have hc1 := ((continuous_linearODEEvol_snd hA t).clm_apply
              z₁.continuous).intervalIntegrable (μ := volume) 0 t
          have hc2 := ((continuous_linearODEEvol_snd hA t).clm_apply
              z₂.continuous).intervalIntegrable (μ := volume) 0 t
          change (huniq z₁).choose t + (huniq z₂).choose t =
            linearODEEvol A t 0 ((huniq z₁).choose 0 + (huniq z₂).choose 0) +
              ∫ s in (0 : ℝ)..t, linearODEEvol A t s ((z₁ + z₂) s)
          rw [show (fun s : ℝ ↦ linearODEEvol A t s ((z₁ + z₂) s)) =
              fun s ↦ linearODEEvol A t s (z₁ s) + linearODEEvol A t s (z₂ s) from
            funext fun s ↦ by rw [FunLike.coe_add, Pi.add_apply, map_add],
            intervalIntegral.integral_add hc1 hc2, map_add, hx1.2.1 t ht, hx2.2.1 t ht]; abel
        · change (huniq z₁).choose t + (huniq z₂).choose t =
            linearODEEvol A t 0 ((huniq z₁).choose 0 + (huniq z₂).choose 0)
          rw [map_add, hx1.2.2 t ht, hx2.2.2 t ht]
      map_smul' := fun c z ↦ by
        have hx := (huniq z).choose_spec.1
        refine (huniq (c • z)).unique (huniq (c • z)).choose_spec.1
          ⟨Z.smul_mem c hx.1, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
        · change c • (huniq z).choose t =
            linearODEEvol A t 0 (c • (huniq z).choose 0) +
              ∫ s in (0 : ℝ)..t, linearODEEvol A t s ((c • z) s)
          rw [show (fun s : ℝ ↦ linearODEEvol A t s ((c • z) s)) =
              fun s ↦ c • linearODEEvol A t s (z s) from
            funext fun s ↦ by rw [FunLike.coe_smul, Pi.smul_apply, map_smul],
            intervalIntegral.integral_smul, map_smul, hx.2.1 t ht, smul_add]
        · change c • (huniq z).choose t = linearODEEvol A t 0 (c • (huniq z).choose 0)
          rw [map_smul, hx.2.2 t ht] }
  ContinuousLinearMap.ofSeqClosedGraph fun u z x hu hgu ↦
    halfLineGreen_seqClosedGraph hA hZ_closed hcompl.disjoint g
      (fun w ↦ (huniq w).choose_spec.1) u z x hu hgu

private lemma halfLineGreenCLM_spec [CompleteSpace E] {A : ℝ → E →L[ℝ] E}
    (hA : Continuous A) {L : ℝ} (hHU : IsContHyersUlamStableWith A L)
    {Z : Submodule ℝ E} (hZ_closed : IsClosed (Z : Set E))
    (hZ_le : Z ≤ contUnstableSubspace A) (hcompl : IsCompl (contStableSubspace A) Z)
    (htc : Submodule.IsTopCompl (contStableSubspace A) Z) (z : BoundedContinuousFunction ℝ E) :
    IsHalfLineGreenSol A Z z (halfLineGreenCLM hA hHU hZ_closed hZ_le hcompl htc z) :=
  (exists_halfLineGreenSol_bcf hA hHU hZ_le hcompl htc z).choose_spec.1

private lemma halfLineGreen_formula_of_eq_zero_Ici [CompleteSpace E] {A : ℝ → E →L[ℝ] E}
    (hA : Continuous A) {Z : Submodule ℝ E}
    (htc : Submodule.IsTopCompl (contStableSubspace A) Z)
    {R : ℝ} (hR : 0 < R) {z x : BoundedContinuousFunction ℝ E}
    (hx : IsHalfLineGreenSol A Z z x) (hz_zero : ∀ s ≥ R, z s = 0)
    {t : ℝ} (ht0 : 0 ≤ t) (htR : t ≤ R) :
    let P₀ : E →L[ℝ] E := (contStableSubspace A).projectionL Z htc
    let P_pos : ℝ → E →L[ℝ] E := fun r ↦ (linearODEEvol A r 0).comp (P₀.comp (linearODEEvol A 0 r))
    x t = (∫ s in (0 : ℝ)..t, linearODEEvol A t s (P_pos s (z s))) -
      ∫ s in t..R, linearODEEvol A t s ((ContinuousLinearMap.id ℝ E - P_pos s) (z s)) := by
  intro P₀ P_pos
  have hT := isLinearODEEvol_linearODEEvol hA
  have hP₀_idem : P₀.comp P₀ = P₀ := comp_self_of_idem (Submodule.isIdempotentElem_projectionL htc)
  have hP₀_range : LinearMap.range (P₀ : E →ₗ[ℝ] E) = contStableSubspace A :=
    Submodule.range_projectionL htc
  have hP₀_ker : LinearMap.ker (P₀ : E →ₗ[ℝ] E) = Z := Submodule.ker_projectionL htc
  have hP_comm : ∀ r₁ r₂ : ℝ,
      (linearODEEvol A r₁ r₂).comp (P_pos r₂) = (P_pos r₁).comp (linearODEEvol A r₁ r₂) :=
    fun r₁ r₂ ↦ conj_proj_intertwining hA P₀ r₁ r₂
  have hP_zero : P_pos 0 = P₀ := by
    dsimp only [P_pos]; rw [hT.diag 0, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  have hcont_int : ∀ r : ℝ, Continuous fun s : ℝ ↦ linearODEEvol A r s (z s) := fun r ↦
    (continuous_linearODEEvol_snd hA r).clm_apply z.continuous
  have hshift : ∀ r₁ r₂ : ℝ, 0 ≤ r₁ → r₁ ≤ r₂ →
      x r₂ = linearODEEvol A r₂ r₁ (x r₁) + ∫ s in r₁..r₂, linearODEEvol A r₂ s (z s) := by
    intro r₁ r₂ hr₁ hr₁₂
    rw [hx.2.1 r₂ (hr₁.trans hr₁₂), hx.2.1 r₁ hr₁,
      ← intervalIntegral.integral_add_adjacent_intervals
        ((hcont_int r₂).intervalIntegrable 0 r₁) ((hcont_int r₂).intervalIntegrable r₁ r₂),
      map_add, hT.comp_apply hA r₂ r₁ 0, ← add_assoc]
    congr 1; simp_rw [fun s : ℝ ↦ (hT.comp_apply hA r₂ r₁ s (z s)).symm]
    rw [← (linearODEEvol A r₂ r₁).intervalIntegral_comp_comm
      ((hcont_int r₁).intervalIntegrable 0 r₁)]
  have hx_geR : ∀ τ ≥ R, x τ = linearODEEvol A τ R (x R) := fun τ hτ ↦ by
    rw [hshift R τ hR.le hτ, (intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hτ] at hs; simp [hz_zero s hs.1]).trans intervalIntegral.integral_zero,
      add_zero]
  have hmemS : linearODEEvol A 0 R (x R) ∈ contStableSubspace A := by
    obtain ⟨M0R, hM0R⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_linearODEEvol_fst hA 0).norm.continuousOn (s := Icc 0 R)
    refine ⟨max (M0R * ‖linearODEEvol A 0 R (x R)‖) ‖x‖, fun τ hτ ↦ ?_⟩
    rcases le_or_gt τ R with hτR | hτR
    · exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        ((Real.norm_of_nonneg (norm_nonneg _)).symm.trans_le (hM0R τ ⟨hτ, hτR⟩))
        (norm_nonneg _))).trans (le_max_left _ _)
    · rw [hT.comp_apply hA τ 0 R, ← hx_geR τ hτR.le]
      exact (x.norm_coe_le_norm τ).trans (le_max_right _ _)
  have hPR_xR : (ContinuousLinearMap.id ℝ E - P_pos R) (x R) = 0 := by
    obtain ⟨w, hw⟩ := hP₀_range.symm.le hmemS
    change P₀ w = linearODEEvol A 0 R (x R) at hw
    have hP₀_fix : P₀ (linearODEEvol A 0 R (x R)) = linearODEEvol A 0 R (x R) := by
      rw [← hw]; exact DFunLike.congr_fun hP₀_idem w
    dsimp only [P_pos]
    rw [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hP₀_fix, hT.comp_apply hA R 0 R (x R), hT.diag R,
      ContinuousLinearMap.id_apply, sub_self]
  have hPt_xt : P_pos t (x t) = ∫ s in (0 : ℝ)..t, linearODEEvol A t s (P_pos s (z s)) := by
    rw [hx.2.1 t ht0, map_add,
      ← (P_pos t).intervalIntegral_comp_comm ((hcont_int t).intervalIntegrable 0 t)]
    have h1 : P_pos t (linearODEEvol A t 0 (x 0)) = 0 := by
      have h0 := DFunLike.congr_fun (hP_comm t 0) (x 0)
      have hx0_ker : P₀ (x 0) = 0 :=
        (LinearMap.mem_ker (f := (P₀ : E →ₗ[ℝ] E))).mp (hP₀_ker.symm ▸ hx.1)
      rw [ContinuousLinearMap.comp_apply, hP_zero, hx0_ker, map_zero,
        ContinuousLinearMap.comp_apply] at h0
      exact h0.symm
    rw [h1, zero_add]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    exact (DFunLike.congr_fun (hP_comm t s) (z s)).symm
  have hQt_xt : (ContinuousLinearMap.id ℝ E - P_pos t) (x t) =
      - ∫ s in t..R, linearODEEvol A t s ((ContinuousLinearMap.id ℝ E - P_pos s) (z s)) := by
    set Q_t : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - P_pos t
    have h0_eq : Q_t (linearODEEvol A t R (x R)) = 0 := by
      have hc := DFunLike.congr_fun
        (id_sub_proj_intertwining (J := Set.univ) (fun r₁ _ r₂ _ ↦ hP_comm r₁ r₂)
          (mem_univ t) (mem_univ R)) (x R)
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hPR_xR, map_zero] at hc
      exact hc.symm
    have happ := congrArg (fun v ↦ Q_t (linearODEEvol A t R v)) (hshift t R ht0 htR)
    have hcont_comp : Continuous fun s : ℝ ↦ linearODEEvol A t R (linearODEEvol A R s (z s)) :=
      (linearODEEvol A t R).continuous.comp (hcont_int R)
    rw [h0_eq, map_add, map_add, hT.comp_symm_apply hA t R (x t),
      ← (linearODEEvol A t R).intervalIntegral_comp_comm ((hcont_int R).intervalIntegrable t R),
      ← Q_t.intervalIntegral_comp_comm (hcont_comp.intervalIntegrable t R)] at happ
    have hint_eq : ∫ s in t..R, Q_t (linearODEEvol A t R (linearODEEvol A R s (z s))) =
        ∫ s in t..R, linearODEEvol A t s ((ContinuousLinearMap.id ℝ E - P_pos s) (z s)) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [hT.comp_apply hA t R s (z s)]
      exact (DFunLike.congr_fun
        (id_sub_proj_intertwining (J := Set.univ) (fun r₁ _ r₂ _ ↦ hP_comm r₁ r₂)
          (mem_univ t) (mem_univ s)) (z s)).symm
    rw [hint_eq] at happ
    exact eq_neg_of_add_eq_zero_left happ.symm
  calc x t = P_pos t (x t) + (ContinuousLinearMap.id ℝ E - P_pos t) (x t) := by simp
    _ = (∫ s in (0 : ℝ)..t, linearODEEvol A t s (P_pos s (z s))) -
          ∫ s in t..R, linearODEEvol A t s ((ContinuousLinearMap.id ℝ E - P_pos s) (z s)) := by
        rw [hPt_xt, hQt_xt, sub_eq_add_neg]

private lemma intervalIntegrable_abs_ite_le {t R : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂) :
    IntervalIntegrable (fun s : ℝ ↦ |if s ≤ t then φ₁ s else φ₂ s|) volume 0 R :=
  ((hφ₁.abs.add hφ₂.abs).intervalIntegrable 0 R).mono_fun'
    (Measurable.ite measurableSet_Iic hφ₁.measurable hφ₂.measurable).norm.aestronglyMeasurable
    (Eventually.of_forall fun s ↦ by
      simp only [Real.norm_eq_abs, abs_abs, Pi.add_apply]
      split_ifs <;> linarith [abs_nonneg (φ₁ s), abs_nonneg (φ₂ s)])

private lemma cutoffApprox_tendsto_abs {R t : ℝ} (hR : 0 < R) (htR : t ≤ R)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂) :
    let φ : ℝ → ℝ := fun s ↦ if s ≤ t then φ₁ s else φ₂ s
    let distZero : ℝ → ℝ := fun s ↦ min (max 0 s) (min (max 0 (R - s)) |s - t|)
    let χ : ℕ → ℝ → ℝ := fun k s ↦ min 1 ((k + 1 : ℝ) * distZero s)
    let ψ : ℕ → ℝ → ℝ := fun k s ↦ χ k s * (φ s / (|φ s| + 1 / (k + 1 : ℝ)))
    (∀ k : ℕ, Continuous (ψ k) ∧ (∀ s : ℝ, |ψ k s| ≤ 1) ∧
      (∀ s : ℝ, s ≤ 0 ∨ R ≤ s → ψ k s = 0)) ∧
      Tendsto (fun k : ℕ ↦ ∫ s in (0 : ℝ)..R, ψ k s * φ s) atTop
        (𝓝 (∫ s in (0 : ℝ)..R, |φ s|)) := by
  intro φ distZero χ ψ
  have hdist_nn : ∀ s : ℝ, 0 ≤ distZero s := fun _ ↦
    le_min (le_max_left _ _) (le_min (le_max_left _ _) (abs_nonneg _))
  have hdist_cont : Continuous distZero :=
    (continuous_const.max continuous_id).min
      ((continuous_const.max (continuous_const.sub continuous_id)).min
        (continuous_id.sub continuous_const).abs)
  have hχ_cont : ∀ k : ℕ, Continuous (χ k) := fun k ↦
    continuous_const.min (continuous_const.mul hdist_cont)
  have hχ_nn : ∀ k s, 0 ≤ χ k s := fun k s ↦
    le_min zero_le_one (mul_nonneg (by positivity) (hdist_nn s))
  have hχ_le1 : ∀ k s, χ k s ≤ 1 := fun _ _ ↦ min_le_left _ _
  have hχ_zero : ∀ k s, s ≤ 0 ∨ R ≤ s ∨ s = t → χ k s = 0 := by
    intro k s hs
    have hd0 : distZero s = 0 := by
      rcases hs with hs0 | hsR | rfl
      · exact le_antisymm ((min_le_left _ _).trans (max_le le_rfl hs0)) (hdist_nn s)
      · exact le_antisymm ((min_le_right _ _).trans
          ((min_le_left _ _).trans (max_le le_rfl (sub_nonpos.mpr hsR)))) (hdist_nn s)
      · exact le_antisymm ((min_le_right _ _).trans
          ((min_le_right _ _).trans (by simp))) (hdist_nn s)
    dsimp only [χ]
    rw [hd0, mul_zero, min_eq_right zero_le_one]
  have hquot_cont : ∀ (k : ℕ) (g : ℝ → ℝ), Continuous g →
      Continuous fun s : ℝ ↦ χ k s * (g s / (|g s| + 1 / (k + 1 : ℝ))) := fun k g hg ↦
    (hχ_cont k).mul (hg.div (hg.abs.add continuous_const) fun s ↦ by
      have hden : 0 < |g s| + 1 / (k + 1 : ℝ) := by positivity
      exact hden.ne')
  have hψ_bd_all : ∀ (k : ℕ) (s : ℝ), |ψ k s| ≤ 1 := fun k s ↦ by
    have hden : 0 < |φ s| + 1 / (k + 1 : ℝ) := by positivity
    dsimp only [ψ]
    rw [abs_mul, abs_of_nonneg (hχ_nn k s), abs_div, abs_of_pos hden]
    have hq_le1 : |φ s| / (|φ s| + 1 / (k + 1 : ℝ)) ≤ 1 :=
      (div_le_one hden).mpr (le_add_of_nonneg_right (by positivity))
    exact ((mul_le_mul_of_nonneg_left hq_le1 (hχ_nn k s)).trans_eq (mul_one (χ k s))).trans
      (hχ_le1 k s)
  refine ⟨fun k ↦ ?_, ?_⟩
  · have hψ_cont : Continuous (ψ k) := by
      have heq_if : ψ k = fun s : ℝ ↦
          if s ≤ t then χ k s * (φ₁ s / (|φ₁ s| + 1 / (k + 1 : ℝ)))
          else χ k s * (φ₂ s / (|φ₂ s| + 1 / (k + 1 : ℝ))) := by
        ext s; dsimp only [ψ, φ]; split_ifs <;> rfl
      rw [heq_if]
      refine Continuous.if_le (hquot_cont k φ₁ hφ₁) (hquot_cont k φ₂ hφ₂)
        continuous_id continuous_const fun s hs ↦ ?_
      rw [hχ_zero k s (Or.inr (Or.inr hs)), zero_mul, zero_mul]
    have hψ_bnd : ∀ s : ℝ, s ≤ 0 ∨ R ≤ s → ψ k s = 0 := fun s hs ↦ by
      dsimp only [ψ]; rw [hχ_zero k s (hs.imp_right Or.inl), zero_mul]
    exact ⟨hψ_cont, hψ_bd_all k, hψ_bnd⟩
  · have hφ_meas : Measurable φ :=
      Measurable.ite measurableSet_Iic hφ₁.measurable hφ₂.measurable
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun s ↦ |φ s|) (Eventually.of_forall fun k ↦ ?_)
      (Eventually.of_forall fun k ↦ Eventually.of_forall fun s _ ↦ ?_)
      (intervalIntegrable_abs_ite_le hφ₁ hφ₂) ?_
    · have heq_if : ψ k = fun s : ℝ ↦
          if s ≤ t then χ k s * (φ₁ s / (|φ₁ s| + 1 / (k + 1 : ℝ)))
          else χ k s * (φ₂ s / (|φ₂ s| + 1 / (k + 1 : ℝ))) := by
        ext s; dsimp only [ψ, φ]; split_ifs <;> rfl
      have hψ_meas : Measurable (ψ k) := by
        rw [heq_if]
        exact Measurable.ite measurableSet_Iic
          (hquot_cont k φ₁ hφ₁).measurable (hquot_cont k φ₂ hφ₂).measurable
      exact (hψ_meas.mul hφ_meas).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hψ_bd_all k s)
    · have hne_t : ∀ᵐ s : ℝ ∂volume, s ≠ t := by
        rw [ae_iff]; push Not; exact measure_singleton t
      have hne_R : ∀ᵐ s : ℝ ∂volume, s ≠ R := by
        rw [ae_iff]; push Not; exact measure_singleton R
      refine (hne_t.and hne_R).mono fun s ⟨hst, hsR⟩ hs_ioc ↦ ?_
      rw [uIoc_of_le hR.le] at hs_ioc
      have hdist_pos : 0 < distZero s :=
        lt_min (lt_max_of_lt_right hs_ioc.1)
          (lt_min (lt_max_of_lt_right (sub_pos.mpr (lt_of_le_of_ne hs_ioc.2 hsR)))
            (abs_pos.mpr (sub_ne_zero.mpr hst)))
      have hχ_ev : ∀ᶠ k : ℕ in atTop, χ k s = 1 := by
        have htend : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ) * distZero s) atTop atTop :=
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hdist_pos
        exact (htend.eventually (eventually_ge_atTop 1)).mono fun k hk ↦ min_eq_left hk
      have hquot_tendsto :
          Tendsto (fun k : ℕ ↦ (φ s / (|φ s| + 1 / (k + 1 : ℝ))) * φ s) atTop (𝓝 |φ s|) := by
        by_cases hφ0 : φ s = 0
        · simp [hφ0]
        · have habs_pos : 0 < |φ s| := abs_pos.mpr hφ0
          have h1k : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + 1 : ℝ)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have hden : Tendsto (fun k : ℕ ↦ |φ s| + 1 / (k + 1 : ℝ)) atTop (𝓝 |φ s|) := by
            simpa using tendsto_const_nhds.add h1k
          have hlim := ((tendsto_const_nhds (x := φ s)).div hden habs_pos.ne').mul
            (tendsto_const_nhds (x := φ s))
          refine hlim.congr' (Eventually.of_forall fun _ ↦ rfl) |>.trans_eq ?_
          rw [div_mul_eq_mul_div, ← sq, ← sq_abs, sq, mul_div_cancel_right₀ _ habs_pos.ne']
      refine Tendsto.congr' (hχ_ev.mono fun k hk ↦ ?_) hquot_tendsto
      dsimp only [ψ]
      rw [hk, one_mul]
end HalfLineGreen

/-! ### 2. Time-reversal symmetries between $[0, \infty)$ and $(-\infty, 0]$ -/

section TimeReversal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Time reversal $r \mapsto -A(-r)$ negates both time arguments of `linearODEEvol A`. -/
lemma linearODEEvol_timeRev [CompleteSpace E] {A : ℝ → E →L[ℝ] E}
    (hA : Continuous A) (t s : ℝ) :
    linearODEEvol (fun r : ℝ ↦ -A (-r)) t s = linearODEEvol A (-t) (-s) := by
  let A_rev : ℝ → E →L[ℝ] E := fun r ↦ -A (-r)
  have hA_rev_cont : Continuous A_rev := (hA.comp continuous_neg).neg
  have hevol : IsLinearODEEvol A_rev (fun τ σ ↦ linearODEEvol A (-τ) (-σ)) :=
    ⟨fun τ ↦ by simpa using (isLinearODEEvol_linearODEEvol hA).diag (-τ), fun τ σ ↦ by
      have hd1 := ((isLinearODEEvol_linearODEEvol hA).hasDerivAt_fst (-τ) (-σ)).scomp τ
        (hasDerivAt_neg τ)
      refine hd1.congr_deriv ?_
      dsimp only [A_rev]
      rw [neg_one_smul, ContinuousLinearMap.neg_comp]⟩
  exact congrFun (congrFun (hevol.eq_linearODEEvol hA_rev_cont).symm t) s

/-- The forward-bounded subspace of the time-reversed generator equals the backward-bounded
subspace of $A$. -/
lemma contStableSubspace_timeRev [CompleteSpace E] {A : ℝ → E →L[ℝ] E}
    (hA : Continuous A) :
    contStableSubspace (fun r : ℝ ↦ -A (-r)) = contUnstableSubspace A := by
  ext v
  simp only [mem_contStableSubspace_iff, mem_contUnstableSubspace_iff,
    linearODEEvol_timeRev hA, neg_zero]
  exact ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun t ht ↦ by simpa using hC (-t) (neg_nonneg.mpr ht)⟩,
    fun ⟨C, hC⟩ ↦ ⟨C, fun t ht ↦ hC (-t) (neg_nonpos.mpr ht)⟩⟩

/-- The backward-bounded subspace of the time-reversed generator equals the forward-bounded
subspace of $A$. -/
lemma contUnstableSubspace_timeRev [CompleteSpace E] {A : ℝ → E →L[ℝ] E}
    (hA : Continuous A) :
    contUnstableSubspace (fun r : ℝ ↦ -A (-r)) = contStableSubspace A := by
  ext v
  simp only [mem_contStableSubspace_iff, mem_contUnstableSubspace_iff,
    linearODEEvol_timeRev hA, neg_zero]
  exact ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun t ht ↦ by simpa using hC (-t) (neg_nonpos.mpr ht)⟩,
    fun ⟨C, hC⟩ ↦ ⟨C, fun t ht ↦ hC (-t) (neg_nonneg.mpr ht)⟩⟩

/-- Continuous-time Hyers–Ulam stability is preserved under time reversal $r \mapsto -A(-r)$. -/
lemma isContHyersUlamStable_timeRev {A : ℝ → E →L[ℝ] E}
    (hHU : IsContHyersUlamStable A) :
    IsContHyersUlamStable (fun r : ℝ ↦ -A (-r)) := by
  obtain ⟨L, hLpos, hL⟩ := hHU
  refine ⟨L, hLpos, fun δ hδ y hy hres ↦ ?_⟩
  let y' : ℝ → E := fun t ↦ y (-t)
  have hy'_c1 : ContDiff ℝ 1 y' := hy.comp contDiff_neg
  have hy'_d : ∀ t : ℝ, HasDerivAt y' (-deriv y (-t)) t := fun t ↦ by
    have hd := ((hy.differentiable one_ne_zero (-t)).hasDerivAt).scomp t (hasDerivAt_neg t)
    rwa [neg_one_smul] at hd
  obtain ⟨x', hx'_sol, hx'_bd⟩ := hL δ hδ y' hy'_c1 fun t ↦ by
    dsimp only [y']
    rw [(hy'_d t).deriv,
      show -deriv y (-t) - A t (y (-t)) = -(deriv y (-t) - (-A (-(-t))) (y (-t))) by
        simp [sub_eq_add_neg]; abel,
      norm_neg]
    exact hres (-t)
  let x : ℝ → E := fun t ↦ x' (-t)
  have hx_c1 : ContDiff ℝ 1 x := hx'_sol.1.comp contDiff_neg
  have hx_d : ∀ t : ℝ, HasDerivAt x (-A (-t) (x t)) t := fun t ↦ by
    have hd := (hx'_sol.2 (-t) ▸ (hx'_sol.1.differentiable one_ne_zero (-t)).hasDerivAt).scomp t
      (hasDerivAt_neg t)
    rwa [neg_one_smul] at hd
  exact ⟨x, ⟨hx_c1, fun t ↦ (hx_d t).deriv⟩, fun t ↦ by simpa [x, y'] using hx'_bd (-t)⟩

/-- A summable dichotomy for the time-reversed generator on $[0, \infty)$ with projections
$r \mapsto \mathrm{Id} - P^-(-r)$ is equivalent to a summable dichotomy for $A$ on $(-\infty, 0]$
with projections $P^-$. -/
lemma hasSummableDichotomyOn_Ici_timeRev_iff [CompleteSpace E]
    {A P_neg : ℝ → E →L[ℝ] E} (hA : Continuous A) {K : ℝ} :
    HasSummableDichotomyOnWith (Ici 0) (fun r : ℝ ↦ -A (-r))
        (fun r : ℝ ↦ ContinuousLinearMap.id ℝ E - P_neg (-r)) K ↔
      HasSummableDichotomyOnWith (Iic 0) A P_neg K := by
  have hnorm1 : ∀ t : ℝ, (fun s : ℝ ↦
        ‖(linearODEEvol (fun r : ℝ ↦ -A (-r)) t s).comp
          ((fun r : ℝ ↦ ContinuousLinearMap.id ℝ E - P_neg (-r)) s)‖) =
      fun s : ℝ ↦ ‖(linearODEEvol A (-t) (-s)).comp
        (ContinuousLinearMap.id ℝ E - P_neg (-s))‖ := fun t ↦ by
    ext s; simp only [linearODEEvol_timeRev hA]
  have hnorm2 : ∀ t : ℝ, (fun s : ℝ ↦
        ‖(linearODEEvol (fun r : ℝ ↦ -A (-r)) t s).comp
          (ContinuousLinearMap.id ℝ E -
            (fun r : ℝ ↦ ContinuousLinearMap.id ℝ E - P_neg (-r)) s)‖) =
      fun s : ℝ ↦ ‖(linearODEEvol A (-t) (-s)).comp (P_neg (-s))‖ := fun t ↦ by
    ext s; simp only [linearODEEvol_timeRev hA, sub_sub_cancel]
  have himg1 : ∀ t : ℝ, Neg.neg ⁻¹' (Iic (0 : ℝ) ∩ Ici (-t)) = Ici 0 ∩ Iic t := fun t ↦ by
    ext s; simp only [mem_preimage, mem_inter_iff, mem_Iic, mem_Ici]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have himg2 : ∀ t : ℝ, Neg.neg ⁻¹' (Iic (0 : ℝ) ∩ Iic (-t)) = Ici 0 ∩ Ici t := fun t ↦ by
    ext s; simp only [mem_preimage, mem_inter_iff, mem_Iic, mem_Ici]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmp (g : ℝ → ℝ) (s : Set ℝ) :
      IntegrableOn (g ∘ Neg.neg) (Neg.neg ⁻¹' s) volume ↔ IntegrableOn g s volume :=
    (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding
  have hsi (g : ℝ → ℝ) (s : Set ℝ) :
      (∫ x in Neg.neg ⁻¹' s, g (-x)) = ∫ x in s, g x :=
    (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding g s
  refine ⟨fun ⟨hK, hidem, hcomm, hint⟩ ↦ ⟨hK, fun t ht ↦ ?_, fun t ht s hs ↦ ?_, fun t ht ↦ ?_⟩,
    fun ⟨hK, hidem, hcomm, hint⟩ ↦ ⟨hK, fun t ht ↦ ?_, fun t ht s hs ↦ ?_, fun t ht ↦ ?_⟩⟩
  · simpa only [ContinuousLinearMap.one_def, sub_sub_cancel, neg_neg] using
      (hidem (-t) (neg_nonneg.mpr ht)).one_sub
  · have h1 := id_sub_proj_intertwining hcomm (neg_nonneg.mpr ht) (neg_nonneg.mpr hs)
    simpa only [linearODEEvol_timeRev hA, neg_neg, sub_sub_cancel] using h1
  · obtain ⟨hi1, hi2, hleK⟩ := hint (-t) (neg_nonneg.mpr ht)
    rw [hnorm1 (-t), ← himg1 (-t)] at hi1
    rw [hnorm2 (-t), ← himg2 (-t)] at hi2
    rw [hnorm1 (-t), hnorm2 (-t), ← himg1 (-t), ← himg2 (-t)] at hleK
    simp only [neg_neg] at hi1 hi2 hleK
    have hsi1 := hsi (fun r ↦ ‖(linearODEEvol A t r).comp
      (ContinuousLinearMap.id ℝ E - P_neg r)‖) (Iic 0 ∩ Ici t)
    have hsi2 := hsi (fun r ↦ ‖(linearODEEvol A t r).comp (P_neg r)‖) (Iic 0 ∩ Iic t)
    exact ⟨(hmp _ _).mp hi2, (hmp _ _).mp hi1, by rw [hsi1, hsi2] at hleK; linarith⟩
  · simpa only [ContinuousLinearMap.one_def] using (hidem (-t) (neg_nonpos.mpr ht)).one_sub
  · have h1 := id_sub_proj_intertwining hcomm (neg_nonpos.mpr ht) (neg_nonpos.mpr hs)
    simpa only [linearODEEvol_timeRev hA, neg_neg] using h1
  · obtain ⟨hi1, hi2, hleK⟩ := hint (-t) (neg_nonpos.mpr ht)
    rw [hnorm1 t, hnorm2 t, ← himg1 t, ← himg2 t]
    have hsi1 := hsi (fun r ↦ ‖(linearODEEvol A (-t) r).comp
      (ContinuousLinearMap.id ℝ E - P_neg r)‖) (Iic 0 ∩ Ici (-t))
    have hsi2 := hsi (fun r ↦ ‖(linearODEEvol A (-t) r).comp (P_neg r)‖) (Iic 0 ∩ Iic (-t))
    exact ⟨(hmp _ _).mpr hi2, (hmp _ _).mpr hi1, by rw [hsi1, hsi2]; linarith⟩
end TimeReversal

/-! ### 3. Half-line admissibility theorems on $[0, \infty)$ and $(-\infty, 0]$ -/

section CoppelAdmissibility
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma finiteDim_opNorm_le_sum_repr :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℝ E) (C_op : ℝ), 0 < C_op ∧
      ∀ M : E →L[ℝ] E, ‖M‖ ≤ C_op * ∑ i : Fin n, ∑ j : Fin n, |b.repr (M (b i)) j| := by
  let n : ℕ := Module.finrank ℝ E
  let b : Module.Basis (Fin n) ℝ E := Module.finBasis ℝ E
  let coordCLM : Fin n → E →L[ℝ] ℝ := fun i ↦ (b.coord i).toContinuousLinearMap
  set Cb : ℝ := max 1 (∑ i : Fin n, ‖coordCLM i‖)
  set Bb : ℝ := max 1 (∑ i : Fin n, ‖b i‖)
  refine ⟨n, b, Cb * Bb, by positivity, fun M ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound M (by positivity) fun v ↦ ?_
  have hv_sum : v = ∑ i : Fin n, b.repr v i • b i := (b.sum_repr v).symm
  have hMv : M v = ∑ i : Fin n, ∑ j : Fin n, (b.repr v i * b.repr (M (b i)) j) • b j := by
    calc M v = M (∑ i : Fin n, b.repr v i • b i) := congrArg M hv_sum
      _ = ∑ i : Fin n, b.repr v i • M (b i) := by rw [map_sum]; simp_rw [map_smul]
      _ = ∑ i : Fin n, b.repr v i • ∑ j : Fin n, b.repr (M (b i)) j • b j := by
          congr with i; rw [b.sum_repr]
      _ = ∑ i : Fin n, ∑ j : Fin n, (b.repr v i * b.repr (M (b i)) j) • b j := by
          congr with i; rw [Finset.smul_sum]; congr with j; rw [smul_smul]
  have hcoord_le : ∀ (w : E) (i : Fin n), |b.repr w i| ≤ Cb * ‖w‖ := fun w i ↦ by
    have h1 : |b.repr w i| = ‖coordCLM i w‖ := rfl
    rw [h1]
    exact (ContinuousLinearMap.le_opNorm _ _).trans <|
      mul_le_mul_of_nonneg_right
        ((Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)).trans
          (le_max_right _ _)) (norm_nonneg w)
  have hbj_le : ∀ j : Fin n, ‖b j‖ ≤ Bb := fun j ↦
    (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)).trans (le_max_right _ _)
  calc ‖M v‖
      ≤ ∑ i : Fin n, ‖∑ j : Fin n, (b.repr v i * b.repr (M (b i)) j) • b j‖ := by
        rw [hMv]; exact norm_sum_le _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖(b.repr v i * b.repr (M (b i)) j) • b j‖ :=
        Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, (Cb * ‖v‖) * |b.repr (M (b i)) j| * Bb := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (hcoord_le v i) (abs_nonneg _))
          (hbj_le j) (norm_nonneg _) (by positivity)
    _ = (Cb * Bb * ∑ i : Fin n, ∑ j : Fin n, |b.repr (M (b i)) j|) * ‖v‖ := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- If $x' = A(t)x$ is Hyers–Ulam stable on $\mathbb{R}$ with continuous $A$ and $Z \subseteq
\mathcal{U}$ is a complement to $\mathcal{S}$ in a finite-dimensional space $E$, then
$x' = A(t)x$ admits a summable dichotomy on $[0, \infty)$ with projections $P^+(t)$ satisfying
$\mathrm{Im}\, P^+(0) = \mathcal{S}$ and $\ker P^+(0) = Z$. -/
theorem hasSummableDichotomyOn_Ici_of_contHyersUlam {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    (hHU : IsContHyersUlamStable A) {Z : Submodule ℝ E} (hZ_le : Z ≤ contUnstableSubspace A)
    (hcompl : IsCompl (contStableSubspace A) Z) :
    ∃ P_pos : ℝ → E →L[ℝ] E, HasSummableDichotomyOn (Ici 0) A P_pos ∧
      LinearMap.range (P_pos 0 : E →ₗ[ℝ] E) = contStableSubspace A ∧
      LinearMap.ker (P_pos 0 : E →ₗ[ℝ] E) = Z := by
  have _ := FiniteDimensional.proper ℝ E
  obtain ⟨L, hHU_with⟩ := hHU
  have htc : Submodule.IsTopCompl (contStableSubspace A) Z :=
    Submodule.IsCompl.isTopCompl_of_isClosed hcompl
      (contStableSubspace A).isClosed_of_finiteDimensional Z.isClosed_of_finiteDimensional
  let P₀ : E →L[ℝ] E := (contStableSubspace A).projectionL Z htc
  let P_pos : ℝ → E →L[ℝ] E := fun t ↦ (linearODEEvol A t 0).comp (P₀.comp (linearODEEvol A 0 t))
  have hT := isLinearODEEvol_linearODEEvol hA
  have hP_zero : P_pos 0 = P₀ := by
    dsimp only [P_pos]; rw [hT.diag 0, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  have hP_idem : ∀ t : ℝ, IsIdempotentElem (P_pos t) :=
    fun t ↦ conj_proj_idempotent hA (Submodule.isIdempotentElem_projectionL htc) t
  have hP_comm : ∀ t s : ℝ,
      (linearODEEvol A t s).comp (P_pos s) = (P_pos t).comp (linearODEEvol A t s) :=
    fun t s ↦ conj_proj_intertwining hA P₀ t s
  let Γ := halfLineGreenCLM hA hHU_with Z.isClosed_of_finiteDimensional hZ_le hcompl htc
  set C : ℝ := max ‖Γ‖ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hΓ_bd : ∀ (z : BoundedContinuousFunction ℝ E) (t : ℝ), ‖Γ z t‖ ≤ C * ‖z‖ := fun z t ↦
    (Γ z).norm_coe_le_norm t |>.trans <| (ContinuousLinearMap.le_opNorm Γ z).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z))
  obtain ⟨n, b, C_op, hCop_pos, h_opNorm⟩ := finiteDim_opNorm_le_sum_repr (E := E)
  let coordCLM : Fin n → E →L[ℝ] ℝ := fun j ↦ (b.coord j).toContinuousLinearMap
  set Cb : ℝ := max 1 (∑ j : Fin n, ‖coordCLM j‖)
  have hcoord_le : ∀ (w : E) (j : Fin n), |b.repr w j| ≤ Cb * ‖w‖ := fun w j ↦
    (ContinuousLinearMap.le_opNorm (coordCLM j) w).trans <|
      mul_le_mul_of_nonneg_right
        ((Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)).trans
          (le_max_right _ _)) (norm_nonneg w)
  have hP_cont : Continuous P_pos :=
    continuousOn_univ.mp (continuousOn_proj_of_intertwining hA fun t _ s _ ↦ hP_comm t s)
  have hc_op1 : ∀ t : ℝ, Continuous fun s : ℝ ↦ ‖(linearODEEvol A t s).comp (P_pos s)‖ :=
    fun t ↦ ((ContinuousLinearMap.compL ℝ E E E).continuous₂.comp
      ((continuous_linearODEEvol_snd hA t).prodMk hP_cont)).norm
  have hc_op2 : ∀ t : ℝ, Continuous fun s : ℝ ↦
      ‖(linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ E - P_pos s)‖ :=
    fun t ↦ ((ContinuousLinearMap.compL ℝ E E E).continuous₂.comp
      ((continuous_linearODEEvol_snd hA t).prodMk (continuous_const.sub hP_cont))).norm
  have hentry_bd : ∀ (t R : ℝ) (ht0 : 0 ≤ t) (htR : t ≤ R) (hR : 0 < R) (i j : Fin n),
      (∫ s in (0 : ℝ)..t, |b.repr (linearODEEvol A t s (P_pos s (b i))) j|) +
        (∫ s in t..R,
          |b.repr (linearODEEvol A t s ((ContinuousLinearMap.id ℝ E - P_pos s) (b i))) j|) ≤
        Cb * C * ‖b i‖ := by
    intro t R ht0 htR hR i j
    let φ₁ : ℝ → ℝ := fun s ↦ b.repr (linearODEEvol A t s (P_pos s (b i))) j
    let φ₂ : ℝ → ℝ := fun s ↦
      -b.repr (linearODEEvol A t s ((ContinuousLinearMap.id ℝ E - P_pos s) (b i))) j
    have hφ₁ : Continuous φ₁ := (coordCLM j).continuous.comp <|
      (continuous_linearODEEvol_snd hA t).clm_apply (hP_cont.clm_apply continuous_const)
    have hφ₂ : Continuous φ₂ := ((coordCLM j).continuous.comp <|
      (continuous_linearODEEvol_snd hA t).clm_apply
        ((continuous_const.sub hP_cont).clm_apply continuous_const)).neg
    obtain ⟨hψ_props, hψ_lim⟩ := cutoffApprox_tendsto_abs hR htR hφ₁ hφ₂
    set φ : ℝ → ℝ := fun s ↦ if s ≤ t then φ₁ s else φ₂ s
    set distZero : ℝ → ℝ := fun s ↦ min (max 0 s) (min (max 0 (R - s)) |s - t|)
    set χ : ℕ → ℝ → ℝ := fun k s ↦ min 1 ((k + 1 : ℝ) * distZero s)
    set ψ : ℕ → ℝ → ℝ := fun k s ↦ χ k s * (φ s / (|φ s| + 1 / (k + 1 : ℝ)))
    have ht_mem : t ∈ uIcc (0 : ℝ) R := by rw [uIcc_of_le hR.le]; exact ⟨ht0, htR⟩
    have hstep_bd : ∀ k : ℕ, |∫ s in (0 : ℝ)..R, ψ k s * φ s| ≤ Cb * C * ‖b i‖ := by
      intro k
      obtain ⟨hψk_cont, hψk_le1, hψk_zero⟩ := hψ_props k
      let zk_fun : ℝ → E := fun s ↦ ψ k s • b i
      have hzk_cont : Continuous zk_fun := hψk_cont.smul continuous_const
      have hzk_bd : ∀ s : ℝ, ‖zk_fun s‖ ≤ ‖b i‖ := fun s ↦ by
        dsimp only [zk_fun]; rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (hψk_le1 s)
      let zk : BoundedContinuousFunction ℝ E :=
        BoundedContinuousFunction.ofNormedAddCommGroup zk_fun hzk_cont _ hzk_bd
      have hzk_norm : ‖zk‖ ≤ ‖b i‖ := (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr hzk_bd
      have hzk_geR : ∀ s ≥ R, zk s = 0 := fun s hs ↦ by
        change ψ k s • b i = 0; rw [hψk_zero s (Or.inr hs), zero_smul]
      have hx_form := halfLineGreen_formula_of_eq_zero_Ici hA htc hR
        (halfLineGreenCLM_spec hA hHU_with Z.isClosed_of_finiteDimensional hZ_le hcompl htc zk)
        hzk_geR ht0 htR
      dsimp only at hx_form; change Γ zk t = _ at hx_form
      have hc_int1 : Continuous fun s : ℝ ↦ linearODEEvol A t s (P_pos s (zk s)) :=
        (continuous_linearODEEvol_snd hA t).clm_apply (hP_cont.clm_apply zk.continuous)
      have hc_int2 : Continuous fun s : ℝ ↦
          linearODEEvol A t s ((ContinuousLinearMap.id ℝ E - P_pos s) (zk s)) :=
        (continuous_linearODEEvol_snd hA t).clm_apply
          ((continuous_const.sub hP_cont).clm_apply zk.continuous)
      have hcoord_eq : coordCLM j (Γ zk t) = ∫ s in (0 : ℝ)..R, ψ k s * φ s := by
        have hint_prod : IntervalIntegrable (fun s : ℝ ↦ ψ k s * φ s) volume 0 R :=
          (intervalIntegrable_abs_ite_le (t := t) hφ₁ hφ₂).mono_fun'
            (hψk_cont.measurable.mul
              (Measurable.ite measurableSet_Iic hφ₁.measurable hφ₂.measurable)).aestronglyMeasurable
            (Eventually.of_forall fun s ↦ by
              dsimp only; rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_of_le_one_left (abs_nonneg _) (hψk_le1 s))
        rw [hx_form, map_sub,
          ← (coordCLM j).intervalIntegral_comp_comm (hc_int1.intervalIntegrable 0 t),
          ← (coordCLM j).intervalIntegral_comp_comm (hc_int2.intervalIntegrable t R),
          ← intervalIntegral.integral_add_adjacent_intervals
            (hint_prod.mono_set (uIcc_subset_uIcc_left ht_mem))
            (hint_prod.mono_set (uIcc_subset_uIcc_right ht_mem))]
        have h1_eq : (∫ s in (0 : ℝ)..t, coordCLM j (linearODEEvol A t s (P_pos s (zk s)))) =
            ∫ s in (0 : ℝ)..t, ψ k s * φ₁ s :=
          intervalIntegral.integral_congr fun s _ ↦ by
            change b.repr (linearODEEvol A t s (P_pos s (ψ k s • b i))) j = ψ k s * φ₁ s
            rw [map_smul, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
        have h2_eq : -(∫ s in t..R, coordCLM j (linearODEEvol A t s
            ((ContinuousLinearMap.id ℝ E - P_pos s) (zk s)))) = ∫ s in t..R, ψ k s * φ₂ s := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          change -(b.repr (linearODEEvol A t s
            ((ContinuousLinearMap.id ℝ E - P_pos s) (ψ k s • b i))) j) = ψ k s * φ₂ s
          dsimp only [φ₂]
          rw [map_smul, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_neg]
        rw [h1_eq, sub_eq_add_neg, h2_eq]; congr 1
        · refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le ht0] at hs; dsimp only [φ]; split_ifs <;> [rfl; linarith [hs.2]]
        · rw [intervalIntegral.integral_of_le htR, intervalIntegral.integral_of_le htR]
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          dsimp only [φ]; split_ifs <;> [linarith [hs.1]; rfl]
      have hcoord_abs : |coordCLM j (Γ zk t)| ≤ Cb * C * ‖b i‖ :=
        (hcoord_le (Γ zk t) j).trans <|
          (mul_le_mul_of_nonneg_left ((hΓ_bd zk t).trans
            (mul_le_mul_of_nonneg_left hzk_norm hC_pos.le)) (by positivity)).trans_eq (by ring)
      rwa [hcoord_eq] at hcoord_abs
    have habs_le : |∫ s in (0 : ℝ)..R, (|φ s|)| ≤ Cb * C * ‖b i‖ :=
      le_of_tendsto' hψ_lim.abs hstep_bd
    have hφ_abs_int := intervalIntegrable_abs_ite_le (t := t) (R := R) hφ₁ hφ₂
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg hR.le fun _ _ ↦ abs_nonneg _),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hφ_abs_int.mono_set (uIcc_subset_uIcc_left ht_mem))
        (hφ_abs_int.mono_set (uIcc_subset_uIcc_right ht_mem))] at habs_le
    have hpart1 : (∫ s in (0 : ℝ)..t, |φ s|) = ∫ s in (0 : ℝ)..t, |φ₁ s| :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht0] at hs; dsimp only [φ]; split_ifs <;> [rfl; linarith [hs.2]]
    have hpart2 : (∫ s in t..R, |φ s|) = ∫ s in t..R, |φ₂ s| := by
      rw [intervalIntegral.integral_of_le htR, intervalIntegral.integral_of_le htR]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      dsimp only [φ]; split_ifs <;> [linarith [hs.1]; rfl]
    rw [hpart1, hpart2] at habs_le
    simpa only [φ₁, φ₂, abs_neg] using habs_le
  set K_half : ℝ := C_op * ∑ i : Fin n, ∑ j : Fin n, Cb * C * ‖b i‖
  have hbound_R : ∀ (t R : ℝ), 0 ≤ t → t ≤ R → 0 < R →
      (∫ s in (0 : ℝ)..t, ‖(linearODEEvol A t s).comp (P_pos s)‖) +
        (∫ s in t..R, ‖(linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ E - P_pos s)‖) ≤
        K_half := by
    intro t R ht0 htR hR
    have hsum_int : ∀ (a b₀ : ℝ) (hab : a ≤ b₀) (Q : ℝ → E →L[ℝ] E), Continuous Q →
        (∫ s in a..b₀, ‖(linearODEEvol A t s).comp (Q s)‖) ≤
          C_op * ∑ i : Fin n, ∑ j : Fin n,
            ∫ s in a..b₀, |b.repr (linearODEEvol A t s (Q s (b i))) j| := by
      intro a b₀ hab Q hQ
      have hcQ : Continuous fun s : ℝ ↦ ‖(linearODEEvol A t s).comp (Q s)‖ :=
        ((ContinuousLinearMap.compL ℝ E E E).continuous₂.comp
          ((continuous_linearODEEvol_snd hA t).prodMk hQ)).norm
      have hce : ∀ i j : Fin n,
          Continuous fun s : ℝ ↦ |b.repr (linearODEEvol A t s (Q s (b i))) j| :=
        fun i j ↦ ((coordCLM j).continuous.comp <|
          (continuous_linearODEEvol_snd hA t).clm_apply (hQ.clm_apply continuous_const)).abs
      have hfin_int : ∀ (S : Finset (Fin n)) (g : Fin n → ℝ → ℝ),
          (∀ k ∈ S, IntervalIntegrable (g k) volume a b₀) →
          IntervalIntegrable (fun s : ℝ ↦ ∑ k ∈ S, g k s) volume a b₀ ∧
            (∫ s in a..b₀, ∑ k ∈ S, g k s) = ∑ k ∈ S, ∫ s in a..b₀, g k s := by
        intro S g hg
        classical
        induction S using Finset.induction_on with
        | empty => simp [intervalIntegrable_const]
        | @insert x S' hx ih =>
            obtain ⟨hi1, heq1⟩ := ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)
            have hx_int := hg x (Finset.mem_insert_self x S')
            refine ⟨?_, ?_⟩
            · simp_rw [Finset.sum_insert hx]; exact hx_int.add hi1
            · simp_rw [Finset.sum_insert hx]
              rw [intervalIntegral.integral_add hx_int hi1, heq1]
      have hinner : ∀ i : Fin n,
          IntervalIntegrable
            (fun s : ℝ ↦ ∑ j : Fin n, |b.repr (linearODEEvol A t s (Q s (b i))) j|) volume a b₀ ∧
          (∫ s in a..b₀, ∑ j : Fin n, |b.repr (linearODEEvol A t s (Q s (b i))) j|) =
            ∑ j : Fin n, ∫ s in a..b₀, |b.repr (linearODEEvol A t s (Q s (b i))) j| :=
        fun i ↦ hfin_int Finset.univ _ fun j _ ↦ (hce i j).intervalIntegrable a b₀
      obtain ⟨houter_int, houter_eq⟩ := hfin_int Finset.univ _ fun i _ ↦ (hinner i).1
      refine (intervalIntegral.integral_mono_on hab (hcQ.intervalIntegrable a b₀)
        (houter_int.const_mul C_op) fun s _ ↦ h_opNorm _).trans_eq ?_
      rw [intervalIntegral.integral_const_mul, houter_eq]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ (hinner i).2
    refine (add_le_add (hsum_int 0 t ht0 P_pos hP_cont)
      (hsum_int t R htR _ (continuous_const.sub hP_cont))).trans ?_
    rw [← mul_add, ← Finset.sum_add_distrib]; simp_rw [← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry_bd t R ht0 htR hR i j)
      hCop_pos.le
  refine ⟨P_pos, ⟨K_half + 1, (hasSummableDichotomyOnWith_iff_lintegral
      measurableSet_Ici hA).mpr ⟨by
        have : 0 ≤ K_half := mul_nonneg hCop_pos.le
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
        linarith, fun t _ ↦ hP_idem t, fun t _ s _ ↦ hP_comm t s, fun t ht ↦ ?_⟩⟩, ?_, ?_⟩
  · have ht0 : 0 ≤ t := ht
    have hdom1 : Ici (0 : ℝ) ∩ Iic t = Icc 0 t := rfl
    have hdom2 : Ici (0 : ℝ) ∩ Ici t = Ici t := inter_eq_right.mpr (Ici_subset_Ici.mpr ht0)
    rw [hdom1, hdom2]
    have hlint1 : (∫⁻ s in Icc 0 t, ENNReal.ofReal ‖(linearODEEvol A t s).comp (P_pos s)‖) ≤
        ENNReal.ofReal (∫ s in (0 : ℝ)..t, ‖(linearODEEvol A t s).comp (P_pos s)‖) := by
      rw [← ofReal_integral_eq_lintegral_ofReal ((hc_op1 t).integrableOn_Icc)
        (Eventually.of_forall fun _ ↦ norm_nonneg _), integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le ht0]
    let g2 : ℝ → ℝ≥0∞ := fun s ↦
      ENNReal.ofReal ‖(linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ E - P_pos s)‖
    let f2 : ℕ → ℝ → ℝ≥0∞ := fun k s ↦ (Ioc t (t + (k : ℝ) + 1)).indicator g2 s
    have hf2_meas : ∀ k : ℕ, Measurable (f2 k) := fun k ↦
      (ENNReal.measurable_ofReal.comp (hc_op2 t).measurable).indicator measurableSet_Ioc
    have hf2_mono : Monotone f2 := fun k m hkm s ↦ indicator_le_indicator_of_subset
      (Ioc_subset_Ioc_right (by have : (k : ℝ) ≤ m := Nat.cast_le.mpr hkm; linarith))
      (fun _ ↦ bot_le) s
    have hf2_sup : (⨆ k : ℕ, f2 k) = (Ioi t).indicator g2 := by
      ext s; rw [iSup_apply]
      by_cases hs : s ∈ Ioi t
      · rw [indicator_of_mem hs]
        obtain ⟨k, hk⟩ := exists_nat_ge (s - t)
        have hs_mem : s ∈ Ioc t (t + (k : ℝ) + 1) := ⟨hs, by linarith⟩
        refine le_antisymm (iSup_le fun m ↦ indicator_le_self _ _ s) ?_
        calc g2 s = f2 k s := (indicator_of_mem hs_mem g2).symm
          _ ≤ ⨆ m : ℕ, f2 m s := le_iSup (fun m ↦ f2 m s) k
      · rw [indicator_of_notMem hs]
        have hf0 : ∀ m : ℕ, f2 m s = 0 := fun m ↦
          indicator_of_notMem (fun hm : s ∈ Ioc t (t + (m : ℝ) + 1) ↦ hs hm.1) g2
        simp [hf0]
    have hlint2_le : (∫⁻ s in Ici t, g2 s) ≤
        ENNReal.ofReal (K_half - ∫ s in (0 : ℝ)..t, ‖(linearODEEvol A t s).comp (P_pos s)‖) := by
      rw [← setLIntegral_congr Ioi_ae_eq_Ici, ← lintegral_indicator measurableSet_Ioi, ← hf2_sup]
      simp_rw [iSup_apply]
      rw [lintegral_iSup hf2_meas hf2_mono]
      refine iSup_le fun k ↦ ?_
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hk_le : t ≤ t + (k : ℝ) + 1 := by linarith
      have hk_pos : 0 < t + (k : ℝ) + 1 := by positivity
      rw [lintegral_indicator measurableSet_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal ((hc_op2 t).integrableOn_Ioc)
          (Eventually.of_forall fun _ ↦ norm_nonneg _), ← intervalIntegral.integral_of_le hk_le]
      exact ENNReal.ofReal_le_ofReal (by linarith [hbound_R t (t + (k : ℝ) + 1) ht0 hk_le hk_pos])
    have hint1_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ‖(linearODEEvol A t s).comp (P_pos s)‖ :=
      intervalIntegral.integral_nonneg ht0 fun _ _ ↦ norm_nonneg _
    have hrem_nn : 0 ≤ K_half - ∫ s in (0 : ℝ)..t, ‖(linearODEEvol A t s).comp (P_pos s)‖ := by
      have hb0 := hbound_R t (t + 1) ht0 (by linarith) (by linarith)
      have hnn2 : 0 ≤ ∫ s in t..(t + 1),
          ‖(linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ E - P_pos s)‖ :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _
      linarith
    calc (∫⁻ s in Icc 0 t, ENNReal.ofReal ‖(linearODEEvol A t s).comp (P_pos s)‖) +
          (∫⁻ s in Ici t, g2 s)
        ≤ ENNReal.ofReal (∫ s in (0 : ℝ)..t, ‖(linearODEEvol A t s).comp (P_pos s)‖) +
            ENNReal.ofReal (K_half - ∫ s in (0 : ℝ)..t, ‖(linearODEEvol A t s).comp (P_pos s)‖) :=
          add_le_add hlint1 hlint2_le
      _ = ENNReal.ofReal K_half := by rw [← ENNReal.ofReal_add hint1_nn hrem_nn, add_sub_cancel]
      _ ≤ ENNReal.ofReal (K_half + 1) := ENNReal.ofReal_le_ofReal (by linarith)
  · rw [hP_zero]; exact Submodule.range_projectionL htc
  · rw [hP_zero]; exact Submodule.ker_projectionL htc

/-- If $x' = A(t)x$ is Hyers–Ulam stable on $\mathbb{R}$ with continuous $A$ and $Z' \subseteq
\mathcal{S}$ is a complement to $\mathcal{U}$ in a finite-dimensional space $E$, then
$x' = A(t)x$ admits a summable dichotomy on $(-\infty, 0]$ with projections $P^-(t)$ satisfying
$\mathrm{Im}\, P^-(0) = Z'$ and $\ker P^-(0) = \mathcal{U}$. -/
theorem hasSummableDichotomyOn_Iic_of_contHyersUlam {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    (hHU : IsContHyersUlamStable A) {Z' : Submodule ℝ E} (hZ'_le : Z' ≤ contStableSubspace A)
    (hcompl : IsCompl Z' (contUnstableSubspace A)) :
    ∃ P_neg : ℝ → E →L[ℝ] E, HasSummableDichotomyOn (Iic 0) A P_neg ∧
      LinearMap.range (P_neg 0 : E →ₗ[ℝ] E) = Z' ∧
      LinearMap.ker (P_neg 0 : E →ₗ[ℝ] E) = contUnstableSubspace A := by
  let A_rev : ℝ → E →L[ℝ] E := fun r ↦ -A (-r)
  have hA_rev_cont : Continuous A_rev := (hA.comp continuous_neg).neg
  have hZ'_le' : Z' ≤ contUnstableSubspace A_rev := by rwa [contUnstableSubspace_timeRev hA]
  have hcompl' : IsCompl (contStableSubspace A_rev) Z' := by
    rw [contStableSubspace_timeRev hA]; exact hcompl.symm
  obtain ⟨P_tilde, ⟨K, hPK_rev⟩, hrange, hker⟩ :=
    hasSummableDichotomyOn_Ici_of_contHyersUlam hA_rev_cont (isContHyersUlamStable_timeRev hHU)
      hZ'_le' hcompl'
  let P_neg : ℝ → E →L[ℝ] E := fun t ↦ ContinuousLinearMap.id ℝ E - P_tilde (-t)
  have hP0_idem : (P_tilde 0).comp (P_tilde 0) = P_tilde 0 :=
    comp_self_of_idem (hPK_rev.2.1 0 le_rfl)
  have hPK_rev' : HasSummableDichotomyOnWith (Ici 0) (fun r : ℝ ↦ -A (-r))
      (fun r : ℝ ↦ ContinuousLinearMap.id ℝ E - P_neg (-r)) K := by
    refine ⟨hPK_rev.1, fun t ht ↦ ?_, fun t ht s hs ↦ ?_, fun t ht ↦ ?_⟩
    · dsimp only [P_neg]; simpa using hPK_rev.2.1 t ht
    · dsimp only [P_neg]; simpa using hPK_rev.2.2.1 t ht s hs
    · dsimp only [P_neg]; simpa using hPK_rev.2.2.2 t ht
  refine ⟨P_neg, ⟨K, (hasSummableDichotomyOn_Ici_timeRev_iff hA).mp hPK_rev'⟩, ?_, ?_⟩
  · ext v
    simp only [P_neg, neg_zero, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      sub_apply, ContinuousLinearMap.id_apply]
    rw [← hker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hv ↦ ⟨v, by rw [hv, sub_zero]⟩⟩
    rw [← hu, map_sub]
    have hPP : P_tilde 0 (P_tilde 0 u) = P_tilde 0 u := DFunLike.congr_fun hP0_idem u
    rw [hPP, sub_self]
  · ext v
    simp only [P_neg, neg_zero, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
    rw [← contStableSubspace_timeRev hA, ← hrange, LinearMap.mem_range,
      ContinuousLinearMap.coe_coe]
    refine ⟨fun hv ↦ ⟨v, hv.symm⟩, fun ⟨u, hu⟩ ↦ ?_⟩
    rw [← hu]
    exact (DFunLike.congr_fun hP0_idem u).symm
end CoppelAdmissibility

end Papers.arxiv_2401_04516
