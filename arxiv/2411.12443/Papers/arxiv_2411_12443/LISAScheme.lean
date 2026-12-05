module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Yu, Tailong Jin, Yanfeng Shen, Lei
   Zhang, "Local interaction simulation approach for the acoustic wave equation with perfectly
   matched layer", arXiv:2411.12443, https://arxiv.org/abs/2411.12443. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12443.HomogeneousScheme

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Local Interaction Simulation Approach (LISA) Cross-Point Scheme (`arXiv:2411.12443`)

Formalization of the heterogeneous four-quadrant Local Interaction Simulation Approach (LISA)
derivation and reductions from Section 2 (`\label{condition1}` through `\label{LISA}`, Remarks 1–2,
lines 71–182) of `main.tex` (`arXiv:2411.12443`):

1. **Continuity Condition I & II** (`\label{condition1}`–`\label{condition15}`, lines 79–137):
   auxiliary interior quadrant points `quadAuxPt`, asymptotic limit `lisaConditionI_limit`,
   and interface normal-flux cancellation `lisaFluxMismatch_eq_zero_of_fluxContinuity`.
2. **Exact algebraic elimination and quantitative consistency** (`\label{sumation equation}`,
lines 138–168): `lisaSpatialOp`, `lisaStep`, exact cancellation of all eight
   one-sided first derivatives, $O(h)$ spatial consistency across material interfaces
   (`lisaSpatialOp_consistency`), and $O(\tau^2 + h)$ space-time truncation consistency
   (`lisaStep_spacetime_consistency`).
3. **Homogeneous and multilayer reductions** (Remarks 1 & 2, lines 169–182): algebraic reduction
   of `lisaStep` to the classical central-difference formula (`lisaStep_homogeneous`,
   `lisaStep_homogeneous_eq_homogCentralDiffEqualStep`) and to the two-layer vertical-interface
   formula (`lisaStep_multilayer`), instantiated on `ex3InterfaceMedium` and `fourDistinctMedium`.

## Main declarations

* `Papers.arxiv_2411_12443.quadAuxPt`,
  `Papers.arxiv_2411_12443.tendsto_quadAuxPt_zero`,
  `Papers.arxiv_2411_12443.lisaConditionI_limit`,
  `Papers.arxiv_2411_12443.lisaFluxMismatch`,
  `Papers.arxiv_2411_12443.lisaFluxMismatch_eq_zero_of_fluxContinuity`,
  `Papers.arxiv_2411_12443.lisaSpatialOp`,
  `Papers.arxiv_2411_12443.lisaStep`,
  `Papers.arxiv_2411_12443.lisaSpatialOp_consistency`,
  `Papers.arxiv_2411_12443.lisaStep_spacetime_consistency`.
* `Papers.arxiv_2411_12443.lisaStep_homogeneous`,
  `Papers.arxiv_2411_12443.lisaStep_homogeneous_eq_homogCentralDiffEqualStep`,
  `Papers.arxiv_2411_12443.lisaStep_multilayer`,
  `Papers.arxiv_2411_12443.lisaStep_ex3InterfaceMedium`,
  `Papers.arxiv_2411_12443.lisaStep_fourDistinctMedium_nondeg`.

## Source correspondence

* `main.tex` (`arXiv:2411.12443`), Section 2:
  * Continuity conditions I–II (`\label{condition1}`–`\label{sumation equation}`,
    lines 71–168): `quadAuxPt`, `lisaFluxMismatch`, `lisaSpatialOp`, `lisaStep`,
    `lisaConditionI_limit`, `lisaFluxMismatch_eq_zero_of_fluxContinuity`,
    `lisaSpatialOp_consistency`, `lisaStep_spacetime_consistency`.
  * Remark 1 & Remark 2 (lines 169–182): `lisaStep_homogeneous`, `lisaStep_multilayer`,
    `lisaStep_ex3InterfaceMedium`.

## Formalization Notes

None. (Note: in the informal intermediate expansion on line 85, the auxiliary displacement offset
from $P_1 = P + (\eta, \eta)$ to $Q_5 = P + (h, 0)$ has $y$-increment $-\eta$ rather than
$+\eta$; both agree in the limit $\eta \to 0^+$ and do not affect any formal statement.)
-/

@[expose] public section

namespace Papers.arxiv_2411_12443

open NumericalAnalysis
open Filter InnerProductSpace MeasureTheory Set
open scoped ContDiff Laplacian Topology

noncomputable section

section LISADerivation

/-- Auxiliary interior point `P_k(η)` inside quadrant `k ∈ Fin 4` (`1..4`: NE, NW, SW, SE) at
offset `η` from cross point `P` (Section 2, lines 79–113). -/
def quadAuxPt (P : Space2D) (η : ℝ) (k : Fin 4) : Space2D :=
  match k with
  | 0 => P + pt2D η η
  | 1 => P + pt2D (-η) η
  | 2 => P + pt2D (-η) (-η)
  | 3 => P + pt2D η (-η)

/-- Definitional unfolding of `quadAuxPt`. -/
theorem quadAuxPt_def (P : Space2D) (η : ℝ) (k : Fin 4) :
    quadAuxPt P η k = match k with
      | 0 => P + pt2D η η
      | 1 => P + pt2D (-η) η
      | 2 => P + pt2D (-η) (-η)
      | 3 => P + pt2D η (-η) := rfl

private theorem pt2D_eq_smul_add_smul (x y : ℝ) : pt2D x y = x • eX + y • eY := by
  ext i
  fin_cases i <;> simp

/-- As `η → 0`, `quadAuxPt P η k → P` in `Space2D`. -/
theorem tendsto_quadAuxPt_zero (P : Space2D) (k : Fin 4) :
    Tendsto (fun η ↦ quadAuxPt P η k) (𝓝[>] 0) (𝓝 P) := by
  have hpt : ∀ s₁ s₂ : ℝ, Continuous (fun η : ℝ ↦ P + pt2D (s₁ * η) (s₂ * η)) := by
    intro s₁ s₂
    simp_rw [pt2D_eq_smul_add_smul]
    fun_prop
  have hcont : Continuous (fun η ↦ quadAuxPt P η k) := by
    fin_cases k
    · simpa only [quadAuxPt_def, one_mul] using hpt 1 1
    · simpa only [quadAuxPt_def, neg_mul, one_mul] using hpt (-1) 1
    · simpa only [quadAuxPt_def, neg_mul, one_mul] using hpt (-1) (-1)
    · simpa only [quadAuxPt_def, neg_mul, one_mul] using hpt 1 (-1)
  have h0 : quadAuxPt P 0 k = P := by
    fin_cases k <;> simp [quadAuxPt_def, pt2D_eq_smul_add_smul]
  exact (h0 ▸ hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds

/-- Continuity Condition I limit (Section 2, lines 79–113): if in quadrant `k`, `u_k` is `C²` in
space near `P`, satisfies the wave equation `∂_t^2 u_k = c_k^2 Δ u_k` at `quadAuxPt P η k` for
small `η > 0`, and `∂_t^2 u_k(t, quadAuxPt P η k) → Ω` as `η → 0^+`, then
`c_k^2 (∂_x^2 u_k(t, P) + ∂_y^2 u_k(t, P)) = Ω`. -/
theorem lisaConditionI_limit {m : QuadMedium} {k : Fin 4} {u : ℝ → Space2D → ℝ}
    {t Ω : ℝ} {P : Space2D} (hu : ContDiff ℝ 2 (u t))
    (hpde : ∀ᶠ η in 𝓝[>] 0,
      iteratedDeriv 2 (fun s ↦ u s (quadAuxPt P η k)) t =
        m.waveSpeedSq k * Δ (u t) (quadAuxPt P η k))
    (hlim : Tendsto (fun η ↦ iteratedDeriv 2 (fun s ↦ u s (quadAuxPt P η k)) t)
      (𝓝[>] 0) (𝓝 Ω)) :
    m.waveSpeedSq k * (secondPartialX (u t) P + secondPartialY (u t) P) = Ω := by
  have hΔ_cont : Continuous (fun q ↦ m.waveSpeedSq k * Δ (u t) q) := by
    refine continuous_const.mul ?_
    have hΔ_eq : Δ (u t) = fun q ↦ secondPartialX (u t) q + secondPartialY (u t) q :=
      funext fun q ↦ laplacian_eq_secondPartialX_add_secondPartialY hu.contDiffAt
    rw [hΔ_eq]
    have h1 : Continuous (secondPartialX (u t)) := by
      have hfd : ContDiff ℝ 1 (fderiv ℝ (u t)) := hu.fderiv_right (by norm_num)
      have hpx_cd : ContDiff ℝ 1 (partialX (u t)) := by
        change ContDiff ℝ 1 (fun q ↦ fderiv ℝ (u t) q eX)
        exact hfd.clm_apply contDiff_const
      change Continuous (fun q ↦ fderiv ℝ (partialX (u t)) q eX)
      exact (hpx_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have h2 : Continuous (secondPartialY (u t)) := by
      have hfd : ContDiff ℝ 1 (fderiv ℝ (u t)) := hu.fderiv_right (by norm_num)
      have hpy_cd : ContDiff ℝ 1 (partialY (u t)) := by
        change ContDiff ℝ 1 (fun q ↦ fderiv ℝ (u t) q eY)
        exact hfd.clm_apply contDiff_const
      change Continuous (fun q ↦ fderiv ℝ (partialY (u t)) q eY)
      exact (hpy_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact h1.add h2
  have hlim_rhs : Tendsto (fun η ↦ m.waveSpeedSq k * Δ (u t) (quadAuxPt P η k))
      (𝓝[>] 0) (𝓝 (m.waveSpeedSq k * Δ (u t) P)) :=
    (hΔ_cont.continuousAt.tendsto.comp (tendsto_quadAuxPt_zero P k))
  have heq : m.waveSpeedSq k * Δ (u t) P = Ω :=
    tendsto_nhds_unique (hlim_rhs.congr' (hpde.mono fun _ h ↦ h.symm)) hlim
  rwa [laplacian_eq_secondPartialX_add_secondPartialY hu.contDiffAt] at heq

/-- First-derivative interface flux mismatch sum from Continuity Condition II
(`\label{condition15}`, lines 134–137). -/
def lisaFluxMismatch (m : QuadMedium) (u₀ u₁ u₂ u₃ : Space2D → ℝ) (P : Space2D) : ℝ :=
  -(m.ρ 0)⁻¹ * partialX u₀ P - (m.ρ 0)⁻¹ * partialY u₀ P +
    (m.ρ 1)⁻¹ * partialX u₁ P - (m.ρ 1)⁻¹ * partialY u₁ P +
    (m.ρ 2)⁻¹ * partialX u₂ P + (m.ρ 2)⁻¹ * partialY u₂ P -
    (m.ρ 3)⁻¹ * partialX u₃ P + (m.ρ 3)⁻¹ * partialY u₃ P

/-- Definitional unfolding of `lisaFluxMismatch`. -/
theorem lisaFluxMismatch_def (m : QuadMedium) (u₀ u₁ u₂ u₃ : Space2D → ℝ) (P : Space2D) :
    lisaFluxMismatch m u₀ u₁ u₂ u₃ P =
      -(m.ρ 0)⁻¹ * partialX u₀ P - (m.ρ 0)⁻¹ * partialY u₀ P +
        (m.ρ 1)⁻¹ * partialX u₁ P - (m.ρ 1)⁻¹ * partialY u₁ P +
        (m.ρ 2)⁻¹ * partialX u₂ P + (m.ρ 2)⁻¹ * partialY u₂ P -
        (m.ρ 3)⁻¹ * partialX u₃ P + (m.ρ 3)⁻¹ * partialY u₃ P := rfl

/-- Continuity Condition II (`\label{condition2}`–`\label{condition15}`): when normal fluxes
`ρ⁻¹ ∂_n u` match across the four interfaces meeting at `P`, `lisaFluxMismatch` vanishes
identically. -/
theorem lisaFluxMismatch_eq_zero_of_fluxContinuity {m : QuadMedium} {u₀ u₁ u₂ u₃ : Space2D → ℝ}
    {P : Space2D}
    (hf12 : (m.ρ 1)⁻¹ * partialX u₁ P = (m.ρ 0)⁻¹ * partialX u₀ P)
    (hf34 : (m.ρ 2)⁻¹ * partialX u₂ P = (m.ρ 3)⁻¹ * partialX u₃ P)
    (hf41 : (m.ρ 3)⁻¹ * partialY u₃ P = (m.ρ 0)⁻¹ * partialY u₀ P)
    (hf32 : (m.ρ 2)⁻¹ * partialY u₂ P = (m.ρ 1)⁻¹ * partialY u₁ P) :
    lisaFluxMismatch m u₀ u₁ u₂ u₃ P = 0 := by
  rw [lisaFluxMismatch_def]
  linarith

/-- Spatial LISA difference operator `(α h²)⁻¹ (-β⁻¹ uC + ∑_{k=5}^8 ρ_k⁻¹ u_k)` approximating
`Ω` (or equivalently `α⁻¹` times the RHS of eq. (158)). -/
def lisaSpatialOp (m : QuadMedium) (h uC u₅ u₆ u₇ u₈ : ℝ) : ℝ :=
  (m.lisaAlpha * h ^ 2)⁻¹ *
    (-(m.lisaBeta)⁻¹ * uC + (m.lisaRho5)⁻¹ * u₅ + (m.lisaRho6)⁻¹ * u₆ +
      (m.lisaRho7)⁻¹ * u₇ + (m.lisaRho8)⁻¹ * u₈)

/-- LISA explicit time-marching formula (`\label{LISA}`, eq. (167)):
`u^{t+1} = 2 u - u^{t-1} + τ² / (h² α) (-u/β + ∑_{k=5}^8 u_k / ρ_k)`. -/
def lisaStep (m : QuadMedium) (h τ uPrev uC u₅ u₆ u₇ u₈ : ℝ) : ℝ :=
  2 * uC - uPrev + τ ^ 2 * lisaSpatialOp m h uC u₅ u₆ u₇ u₈

/-- Definitional unfolding of `lisaSpatialOp`. -/
theorem lisaSpatialOp_def (m : QuadMedium) (h uC u₅ u₆ u₇ u₈ : ℝ) :
    lisaSpatialOp m h uC u₅ u₆ u₇ u₈ =
      (m.lisaAlpha * h ^ 2)⁻¹ *
        (-(m.lisaBeta)⁻¹ * uC + (m.lisaRho5)⁻¹ * u₅ + (m.lisaRho6)⁻¹ * u₆ +
          (m.lisaRho7)⁻¹ * u₇ + (m.lisaRho8)⁻¹ * u₈) := rfl

/-- Definitional unfolding of `lisaStep`. -/
theorem lisaStep_def (m : QuadMedium) (h τ uPrev uC u₅ u₆ u₇ u₈ : ℝ) :
    lisaStep m h τ uPrev uC u₅ u₆ u₇ u₈ =
      2 * uC - uPrev + τ ^ 2 * lisaSpatialOp m h uC u₅ u₆ u₇ u₈ := rfl

private theorem iteratedDeriv_two_line {f : Space2D → ℝ} (hf : ContDiff ℝ 2 f) (p v : Space2D) :
    iteratedDeriv 2 (fun s : ℝ ↦ f (p + s • v)) 0 = fderiv ℝ (fun q ↦ fderiv ℝ f q v) p v := by
  have hγ : ContDiffAt ℝ 2 (fun s : ℝ ↦ p + s • v) 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have h := TauCeti.iteratedDeriv_two_comp (𝕜 := ℝ) hf.contDiffAt hγ
  rw [zero_smul, add_zero, TauCeti.deriv_const_add_smul,
    TauCeti.iteratedDeriv_two_const_add_smul, Pi.zero_apply, map_zero, add_zero] at h
  have happ : fderiv ℝ (fun q ↦ fderiv ℝ f q v) p = (fderiv ℝ (fderiv ℝ f) p).flip v :=
    (hf.contDiffAt.hasFDerivAt_fderiv_apply le_rfl v).fderiv
  rw [happ, ContinuousLinearMap.flip_apply]
  exact h

private theorem taylor_lagrange_degree2_ray {f : Space2D → ℝ} {P v : Space2D} {s M : ℝ}
    (hs : s ≠ 0) (hf : ContDiff ℝ 3 f)
    (hM : ∀ r ∈ uIcc 0 s, |iteratedDeriv 3 (fun ξ ↦ f (P + ξ • v)) r| ≤ M) :
    |f (P + s • v) - (f P + s * fderiv ℝ f P v + (s ^ 2 / 2) *
        fderiv ℝ (fun q ↦ fderiv ℝ f q v) P v)| ≤ M * |s| ^ 3 / 6 := by
  let g : ℝ → ℝ := fun ξ ↦ f (P + ξ • v)
  have hg : ContDiff ℝ 3 g := hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hs.symm
    ((hg.of_le (by norm_num)).contDiffOn)
  have hu : UniqueDiffOn ℝ (uIcc 0 s) := uniqueDiffOn_uIcc hs.symm
  have hm0 : (0 : ℝ) ∈ uIcc 0 s := left_mem_uIcc
  have h1 : iteratedDeriv 1 g 0 = fderiv ℝ f P v := by
    rw [iteratedDeriv_one]
    have hline : HasDerivAt (fun ξ : ℝ ↦ P + ξ • v) v 0 := by
      convert ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add P using 1
      · ext ξ; simp
    have hfp : HasFDerivAt f (fderiv ℝ f P) (P + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using (hf.differentiable (by norm_num) P).hasFDerivAt
    exact (hfp.comp_hasDerivAt 0 hline).deriv
  have h2 : iteratedDeriv 2 g 0 = fderiv ℝ (fun q ↦ fderiv ℝ f q v) P v :=
    iteratedDeriv_two_line (hf.of_le (by norm_num)) P v
  have htay : taylorWithinEval g 2 (uIcc 0 s) 0 s =
      f P + s * fderiv ℝ f P v + (s ^ 2 / 2) * fderiv ℝ (fun q ↦ fderiv ℝ f q v) P v := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
    have hi0 : g 0 = f P := by simp [g]
    have hi1 : iteratedDerivWithin 1 g (uIcc 0 s) 0 = iteratedDeriv 1 g 0 :=
      iteratedDerivWithin_eq_iteratedDeriv hu ((hg.of_le (by norm_num)).contDiffAt) hm0
    have hi2 : iteratedDerivWithin 2 g (uIcc 0 s) 0 = iteratedDeriv 2 g 0 :=
      iteratedDerivWithin_eq_iteratedDeriv hu ((hg.of_le (by norm_num)).contDiffAt) hm0
    rw [hi0, hi1, hi2, h1, h2]
    simp only [sub_zero, Nat.factorial_one, Nat.cast_one, smul_eq_mul]
    ring
  rw [htay] at hξ_eq
  change |f (P + s • v) - _| ≤ _
  rw [hξ_eq, sub_zero, abs_div, abs_mul, abs_pow]
  have hfac : |((2 + 1 : ℕ).factorial : ℝ)| = 6 := by norm_num [Nat.factorial]
  rw [hfac]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hM ξ (uIoo_subset_uIcc_self hξ_mem))
      (pow_nonneg (abs_nonneg _) 3))
    (by norm_num)

private theorem central_second_diff_error_time {g : ℝ → ℝ} {s δ M : ℝ} (hδ : 0 < δ)
    (hg : ContDiff ℝ 4 g) (hM : ∀ y ∈ Icc (s - δ) (s + δ), |iteratedDeriv 4 g y| ≤ M) :
    |(g (s + δ) - 2 * g s + g (s - δ)) / δ ^ 2 - iteratedDeriv 2 g s| ≤ M / 12 * δ ^ 2 := by
  have hne_p : s ≠ s + δ := by linarith
  have hne_m : s ≠ s - δ := by linarith
  obtain ⟨ξp, hξp_mem, hξp_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hne_p
    ((hg.of_le le_rfl).contDiffOn)
  obtain ⟨ξm, hξm_mem, hξm_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hne_m
    ((hg.of_le le_rfl).contDiffOn)
  have hup : UniqueDiffOn ℝ (uIcc s (s + δ)) := uniqueDiffOn_uIcc hne_p
  have hum : UniqueDiffOn ℝ (uIcc s (s - δ)) := uniqueDiffOn_uIcc hne_m
  have htp : taylorWithinEval g 3 (uIcc s (s + δ)) s (s + δ) =
      g s + δ * iteratedDeriv 1 g s + (δ ^ 2 / 2) * iteratedDeriv 2 g s +
        (δ ^ 3 / 6) * iteratedDeriv 3 g s := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylorWithinEval_succ,
      taylor_within_zero_eval]
    have h1 : iteratedDerivWithin 1 g (uIcc s (s + δ)) s = iteratedDeriv 1 g s :=
      iteratedDerivWithin_eq_iteratedDeriv hup ((hg.of_le (by norm_num)).contDiffAt) left_mem_uIcc
    have h2 : iteratedDerivWithin 2 g (uIcc s (s + δ)) s = iteratedDeriv 2 g s :=
      iteratedDerivWithin_eq_iteratedDeriv hup ((hg.of_le (by norm_num)).contDiffAt) left_mem_uIcc
    have h3 : iteratedDerivWithin 3 g (uIcc s (s + δ)) s = iteratedDeriv 3 g s :=
      iteratedDerivWithin_eq_iteratedDeriv hup ((hg.of_le (by norm_num)).contDiffAt) left_mem_uIcc
    rw [h1, h2, h3]
    simp only [add_sub_cancel_left, smul_eq_mul]
    norm_num [Nat.factorial]
    ring
  have htm : taylorWithinEval g 3 (uIcc s (s - δ)) s (s - δ) =
      g s - δ * iteratedDeriv 1 g s + (δ ^ 2 / 2) * iteratedDeriv 2 g s -
        (δ ^ 3 / 6) * iteratedDeriv 3 g s := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylorWithinEval_succ,
      taylor_within_zero_eval]
    have h1 : iteratedDerivWithin 1 g (uIcc s (s - δ)) s = iteratedDeriv 1 g s :=
      iteratedDerivWithin_eq_iteratedDeriv hum ((hg.of_le (by norm_num)).contDiffAt) left_mem_uIcc
    have h2 : iteratedDerivWithin 2 g (uIcc s (s - δ)) s = iteratedDeriv 2 g s :=
      iteratedDerivWithin_eq_iteratedDeriv hum ((hg.of_le (by norm_num)).contDiffAt) left_mem_uIcc
    have h3 : iteratedDerivWithin 3 g (uIcc s (s - δ)) s = iteratedDeriv 3 g s :=
      iteratedDerivWithin_eq_iteratedDeriv hum ((hg.of_le (by norm_num)).contDiffAt) left_mem_uIcc
    rw [h1, h2, h3]
    simp only [sub_sub_cancel_left, smul_eq_mul]
    norm_num [Nat.factorial]
    ring
  rw [htp] at hξp_eq
  rw [htm] at hξm_eq
  have hξp_icc : ξp ∈ Icc (s - δ) (s + δ) := by
    have h1 : ξp ∈ Icc s (s + δ) := by
      rw [← uIcc_of_le (by linarith : s ≤ s + δ)]
      exact uIoo_subset_uIcc_self hξp_mem
    exact ⟨by linarith [h1.1], h1.2⟩
  have hξm_icc : ξm ∈ Icc (s - δ) (s + δ) := by
    have h1 : ξm ∈ Icc (s - δ) s := by
      rw [← uIcc_of_ge (by linarith : s - δ ≤ s)]
      exact uIoo_subset_uIcc_self hξm_mem
    exact ⟨h1.1, by linarith [h1.2]⟩
  have hfac : |((3 + 1 : ℕ).factorial : ℝ)| = 24 := by norm_num [Nat.factorial]
  have hp_b : |g (s + δ) - (g s + δ * iteratedDeriv 1 g s + δ ^ 2 / 2 * iteratedDeriv 2 g s +
        δ ^ 3 / 6 * iteratedDeriv 3 g s)| ≤ M * δ ^ 4 / 24 := by
    rw [hξp_eq, add_sub_cancel_left, abs_div, abs_mul, abs_pow, hfac, abs_of_pos hδ]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hM ξp hξp_icc) (pow_nonneg hδ.le 4)) (by norm_num)
  have hm_b : |g (s - δ) - (g s - δ * iteratedDeriv 1 g s + δ ^ 2 / 2 * iteratedDeriv 2 g s -
        δ ^ 3 / 6 * iteratedDeriv 3 g s)| ≤ M * δ ^ 4 / 24 := by
    rw [hξm_eq, sub_sub_cancel_left, abs_div, abs_mul, abs_pow, hfac, abs_neg, abs_of_pos hδ]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hM ξm hξm_icc) (pow_nonneg hδ.le 4)) (by norm_num)
  have hdiv : (g (s + δ) - 2 * g s + g (s - δ)) / δ ^ 2 - iteratedDeriv 2 g s =
      ((g (s + δ) - (g s + δ * iteratedDeriv 1 g s + δ ^ 2 / 2 * iteratedDeriv 2 g s +
          δ ^ 3 / 6 * iteratedDeriv 3 g s)) +
        (g (s - δ) - (g s - δ * iteratedDeriv 1 g s + δ ^ 2 / 2 * iteratedDeriv 2 g s -
          δ ^ 3 / 6 * iteratedDeriv 3 g s))) / δ ^ 2 := by
    field_simp [pow_ne_zero 2 hδ.ne']
    ring
  rw [hdiv, abs_div, abs_of_pos (sq_pos_of_pos hδ)]
  have htri : |(g (s + δ) - (g s + δ * iteratedDeriv 1 g s + δ ^ 2 / 2 * iteratedDeriv 2 g s +
          δ ^ 3 / 6 * iteratedDeriv 3 g s)) +
        (g (s - δ) - (g s - δ * iteratedDeriv 1 g s + δ ^ 2 / 2 * iteratedDeriv 2 g s -
          δ ^ 3 / 6 * iteratedDeriv 3 g s))| ≤ M * δ ^ 4 / 12 := by
    calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
      _ ≤ M * δ ^ 4 / 24 + M * δ ^ 4 / 24 := add_le_add hp_b hm_b
      _ = M * δ ^ 4 / 12 := by ring
  calc |_ + _| / δ ^ 2 ≤ (M * δ ^ 4 / 12) / δ ^ 2 :=
        div_le_div_of_nonneg_right htri (sq_pos_of_pos hδ).le
    _ = M / 12 * δ ^ 2 := by field_simp [pow_ne_zero 2 hδ.ne']

private theorem lisa_cancellation_algebra (m : QuadMedium) (hm : m.IsPositive)
    (h uC u₅ u₆ u₇ u₈ Ω : ℝ) (hh : h ≠ 0)
    (px₀ py₀ px₁ py₁ px₂ py₂ px₃ py₃ : ℝ)
    (sxx₀ syy₀ sxx₁ syy₁ sxx₂ syy₂ sxx₃ syy₃ : ℝ)
    (r1x r1y r2x r2y r3x r3y r4x r4y : ℝ)
    (h1x : u₅ - (uC + h * px₀ + h ^ 2 / 2 * sxx₀) = r1x)
    (h1y : u₆ - (uC + h * py₀ + h ^ 2 / 2 * syy₀) = r1y)
    (h2x : u₇ - (uC - h * px₁ + h ^ 2 / 2 * sxx₁) = r2x)
    (h2y : u₆ - (uC + h * py₁ + h ^ 2 / 2 * syy₁) = r2y)
    (h3x : u₇ - (uC - h * px₂ + h ^ 2 / 2 * sxx₂) = r3x)
    (h3y : u₈ - (uC - h * py₂ + h ^ 2 / 2 * syy₂) = r3y)
    (h4x : u₅ - (uC + h * px₃ + h ^ 2 / 2 * sxx₃) = r4x)
    (h4y : u₈ - (uC - h * py₃ + h ^ 2 / 2 * syy₃) = r4y)
    (hc1 : (m.μ 0 / m.ρ 0) * (sxx₀ + syy₀) = Ω)
    (hc2 : (m.μ 1 / m.ρ 1) * (sxx₁ + syy₁) = Ω)
    (hc3 : (m.μ 2 / m.ρ 2) * (sxx₂ + syy₂) = Ω)
    (hc4 : (m.μ 3 / m.ρ 3) * (sxx₃ + syy₃) = Ω)
    (hflux : -(m.ρ 0)⁻¹ * px₀ - (m.ρ 0)⁻¹ * py₀ + (m.ρ 1)⁻¹ * px₁ - (m.ρ 1)⁻¹ * py₁ +
      (m.ρ 2)⁻¹ * px₂ + (m.ρ 2)⁻¹ * py₂ - (m.ρ 3)⁻¹ * px₃ + (m.ρ 3)⁻¹ * py₃ = 0) :
    lisaSpatialOp m h uC u₅ u₆ u₇ u₈ - Ω =
      (2 * m.lisaAlpha * h ^ 2)⁻¹ *
        ((m.ρ 0)⁻¹ * (r1x + r1y) + (m.ρ 1)⁻¹ * (r2x + r2y) +
          (m.ρ 2)⁻¹ * (r3x + r3y) + (m.ρ 3)⁻¹ * (r4x + r4y)) := by
  have hρ0 : m.ρ 0 ≠ 0 := (hm.1 0).ne'
  have hρ1 : m.ρ 1 ≠ 0 := (hm.1 1).ne'
  have hρ2 : m.ρ 2 ≠ 0 := (hm.1 2).ne'
  have hρ3 : m.ρ 3 ≠ 0 := (hm.1 3).ne'
  have hμ0 : m.μ 0 ≠ 0 := (hm.2 0).ne'
  have hμ1 : m.μ 1 ≠ 0 := (hm.2 1).ne'
  have hμ2 : m.μ 2 ≠ 0 := (hm.2 2).ne'
  have hμ3 : m.μ 3 ≠ 0 := (hm.2 3).ne'
  have hα_pos : 0 < m.lisaAlpha := hm.lisaAlpha_pos
  have hα_ne : m.lisaAlpha ≠ 0 := hα_pos.ne'
  have hs0 : (m.ρ 0)⁻¹ * (sxx₀ + syy₀) = Ω / m.μ 0 := by
    field_simp [hμ0, hρ0] at hc1 ⊢; linarith
  have hs1 : (m.ρ 1)⁻¹ * (sxx₁ + syy₁) = Ω / m.μ 1 := by
    field_simp [hμ1, hρ1] at hc2 ⊢; linarith
  have hs2 : (m.ρ 2)⁻¹ * (sxx₂ + syy₂) = Ω / m.μ 2 := by
    field_simp [hμ2, hρ2] at hc3 ⊢; linarith
  have hs3 : (m.ρ 3)⁻¹ * (sxx₃ + syy₃) = Ω / m.μ 3 := by
    field_simp [hμ3, hρ3] at hc4 ⊢; linarith
  have hcomb :
      2 * (-(m.lisaBeta)⁻¹ * uC + (m.lisaRho5)⁻¹ * u₅ + (m.lisaRho6)⁻¹ * u₆ +
        (m.lisaRho7)⁻¹ * u₇ + (m.lisaRho8)⁻¹ * u₈) =
      ((m.ρ 0)⁻¹ * (u₅ - uC) + (m.ρ 0)⁻¹ * (u₆ - uC)) +
      ((m.ρ 1)⁻¹ * (u₇ - uC) + (m.ρ 1)⁻¹ * (u₆ - uC)) +
      ((m.ρ 2)⁻¹ * (u₇ - uC) + (m.ρ 2)⁻¹ * (u₈ - uC)) +
      ((m.ρ 3)⁻¹ * (u₅ - uC) + (m.ρ 3)⁻¹ * (u₈ - uC)) := by
    rw [QuadMedium.lisaBeta_def, QuadMedium.lisaRho5_def, QuadMedium.lisaRho6_def,
      QuadMedium.lisaRho7_def, QuadMedium.lisaRho8_def, Fin.sum_univ_four]
    simp only [inv_inv, Fin.isValue]
    ring
  have hq0 : (m.ρ 0)⁻¹ * (u₅ - uC) + (m.ρ 0)⁻¹ * (u₆ - uC) =
      (m.ρ 0)⁻¹ * (h * px₀ + h ^ 2 / 2 * sxx₀ + r1x) +
        (m.ρ 0)⁻¹ * (h * py₀ + h ^ 2 / 2 * syy₀ + r1y) := by
    rw [← h1x, ← h1y]; ring
  have hq1 : (m.ρ 1)⁻¹ * (u₇ - uC) + (m.ρ 1)⁻¹ * (u₆ - uC) =
      (m.ρ 1)⁻¹ * (-h * px₁ + h ^ 2 / 2 * sxx₁ + r2x) +
        (m.ρ 1)⁻¹ * (h * py₁ + h ^ 2 / 2 * syy₁ + r2y) := by
    rw [← h2x, ← h2y]; ring
  have hq2 : (m.ρ 2)⁻¹ * (u₇ - uC) + (m.ρ 2)⁻¹ * (u₈ - uC) =
      (m.ρ 2)⁻¹ * (-h * px₂ + h ^ 2 / 2 * sxx₂ + r3x) +
        (m.ρ 2)⁻¹ * (-h * py₂ + h ^ 2 / 2 * syy₂ + r3y) := by
    rw [← h3x, ← h3y]; ring
  have hq3 : (m.ρ 3)⁻¹ * (u₅ - uC) + (m.ρ 3)⁻¹ * (u₈ - uC) =
      (m.ρ 3)⁻¹ * (h * px₃ + h ^ 2 / 2 * sxx₃ + r4x) +
        (m.ρ 3)⁻¹ * (-h * py₃ + h ^ 2 / 2 * syy₃ + r4y) := by
    rw [← h4x, ← h4y]; ring
  have hsum_id :
      ((m.ρ 0)⁻¹ * (u₅ - uC) + (m.ρ 0)⁻¹ * (u₆ - uC)) +
      ((m.ρ 1)⁻¹ * (u₇ - uC) + (m.ρ 1)⁻¹ * (u₆ - uC)) +
      ((m.ρ 2)⁻¹ * (u₇ - uC) + (m.ρ 2)⁻¹ * (u₈ - uC)) +
      ((m.ρ 3)⁻¹ * (u₅ - uC) + (m.ρ 3)⁻¹ * (u₈ - uC)) =
      2 * m.lisaAlpha * h ^ 2 * Ω +
        ((m.ρ 0)⁻¹ * (r1x + r1y) + (m.ρ 1)⁻¹ * (r2x + r2y) +
          (m.ρ 2)⁻¹ * (r3x + r3y) + (m.ρ 3)⁻¹ * (r4x + r4y)) := by
    have hα_sum : 4 * m.lisaAlpha = (m.μ 0)⁻¹ + (m.μ 1)⁻¹ + (m.μ 2)⁻¹ + (m.μ 3)⁻¹ := by
      rw [QuadMedium.lisaAlpha_def, Fin.sum_univ_four]; ring
    calc ((m.ρ 0)⁻¹ * (u₅ - uC) + (m.ρ 0)⁻¹ * (u₆ - uC)) +
          ((m.ρ 1)⁻¹ * (u₇ - uC) + (m.ρ 1)⁻¹ * (u₆ - uC)) +
          ((m.ρ 2)⁻¹ * (u₇ - uC) + (m.ρ 2)⁻¹ * (u₈ - uC)) +
          ((m.ρ 3)⁻¹ * (u₅ - uC) + (m.ρ 3)⁻¹ * (u₈ - uC))
        = (m.ρ 0)⁻¹ * (h * px₀ + h ^ 2 / 2 * sxx₀ + r1x) +
            (m.ρ 0)⁻¹ * (h * py₀ + h ^ 2 / 2 * syy₀ + r1y) +
          ((m.ρ 1)⁻¹ * (-h * px₁ + h ^ 2 / 2 * sxx₁ + r2x) +
            (m.ρ 1)⁻¹ * (h * py₁ + h ^ 2 / 2 * syy₁ + r2y)) +
          ((m.ρ 2)⁻¹ * (-h * px₂ + h ^ 2 / 2 * sxx₂ + r3x) +
            (m.ρ 2)⁻¹ * (-h * py₂ + h ^ 2 / 2 * syy₂ + r3y)) +
          ((m.ρ 3)⁻¹ * (h * px₃ + h ^ 2 / 2 * sxx₃ + r4x) +
            (m.ρ 3)⁻¹ * (-h * py₃ + h ^ 2 / 2 * syy₃ + r4y)) := by
          rw [hq0, hq1, hq2, hq3]
      _ = -h * (-(m.ρ 0)⁻¹ * px₀ - (m.ρ 0)⁻¹ * py₀ + (m.ρ 1)⁻¹ * px₁ - (m.ρ 1)⁻¹ * py₁ +
              (m.ρ 2)⁻¹ * px₂ + (m.ρ 2)⁻¹ * py₂ - (m.ρ 3)⁻¹ * px₃ + (m.ρ 3)⁻¹ * py₃) +
            (h ^ 2 / 2) * ((m.ρ 0)⁻¹ * (sxx₀ + syy₀) + (m.ρ 1)⁻¹ * (sxx₁ + syy₁) +
              (m.ρ 2)⁻¹ * (sxx₂ + syy₂) + (m.ρ 3)⁻¹ * (sxx₃ + syy₃)) +
            ((m.ρ 0)⁻¹ * (r1x + r1y) + (m.ρ 1)⁻¹ * (r2x + r2y) +
              (m.ρ 2)⁻¹ * (r3x + r3y) + (m.ρ 3)⁻¹ * (r4x + r4y)) := by ring
      _ = (h ^ 2 / 2) * (Ω / m.μ 0 + Ω / m.μ 1 + Ω / m.μ 2 + Ω / m.μ 3) +
            ((m.ρ 0)⁻¹ * (r1x + r1y) + (m.ρ 1)⁻¹ * (r2x + r2y) +
              (m.ρ 2)⁻¹ * (r3x + r3y) + (m.ρ 3)⁻¹ * (r4x + r4y)) := by
          rw [hflux, mul_zero, zero_add, hs0, hs1, hs2, hs3]
      _ = 2 * m.lisaAlpha * h ^ 2 * Ω +
            ((m.ρ 0)⁻¹ * (r1x + r1y) + (m.ρ 1)⁻¹ * (r2x + r2y) +
              (m.ρ 2)⁻¹ * (r3x + r3y) + (m.ρ 3)⁻¹ * (r4x + r4y)) := by
          have : Ω / m.μ 0 + Ω / m.μ 1 + Ω / m.μ 2 + Ω / m.μ 3 = 4 * m.lisaAlpha * Ω := by
            rw [hα_sum]; ring
          rw [this]; ring
  rw [lisaSpatialOp_def]
  have h2αh2 : 2 * m.lisaAlpha * h ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hα_ne)
    (pow_ne_zero 2 hh)
  have hαh2 : m.lisaAlpha * h ^ 2 ≠ 0 := mul_ne_zero hα_ne (pow_ne_zero 2 hh)
  calc (m.lisaAlpha * h ^ 2)⁻¹ *
        (-(m.lisaBeta)⁻¹ * uC + (m.lisaRho5)⁻¹ * u₅ + (m.lisaRho6)⁻¹ * u₆ +
          (m.lisaRho7)⁻¹ * u₇ + (m.lisaRho8)⁻¹ * u₈) - Ω
      = (2 * m.lisaAlpha * h ^ 2)⁻¹ *
          (2 * (-(m.lisaBeta)⁻¹ * uC + (m.lisaRho5)⁻¹ * u₅ + (m.lisaRho6)⁻¹ * u₆ +
            (m.lisaRho7)⁻¹ * u₇ + (m.lisaRho8)⁻¹ * u₈)) - Ω := by
          field_simp [h2αh2, hαh2]
    _ = (2 * m.lisaAlpha * h ^ 2)⁻¹ * (2 * m.lisaAlpha * h ^ 2 * Ω +
          ((m.ρ 0)⁻¹ * (r1x + r1y) + (m.ρ 1)⁻¹ * (r2x + r2y) +
            (m.ρ 2)⁻¹ * (r3x + r3y) + (m.ρ 3)⁻¹ * (r4x + r4y))) - Ω := by
          rw [hcomb, hsum_id]
    _ = (2 * m.lisaAlpha * h ^ 2)⁻¹ *
          ((m.ρ 0)⁻¹ * (r1x + r1y) + (m.ρ 1)⁻¹ * (r2x + r2y) +
            (m.ρ 2)⁻¹ * (r3x + r3y) + (m.ρ 3)⁻¹ * (r4x + r4y)) := by
          field_simp [h2αh2]; ring

private theorem quad_weighted_bound (w0 w1 w2 w3 e0 e1 e2 e3 B : ℝ)
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3)
    (he0 : |e0| ≤ B) (he1 : |e1| ≤ B) (he2 : |e2| ≤ B) (he3 : |e3| ≤ B) :
    |w0 * e0 + w1 * e1 + w2 * e2 + w3 * e3| ≤ (w0 + w1 + w2 + w3) * B := by
  have htri : |w0 * e0 + w1 * e1 + w2 * e2 + w3 * e3| ≤
      |w0 * e0| + |w1 * e1| + |w2 * e2| + |w3 * e3| := by
    calc |w0 * e0 + w1 * e1 + w2 * e2 + w3 * e3|
        ≤ |w0 * e0 + w1 * e1 + w2 * e2| + |w3 * e3| := abs_add_le _ _
      _ ≤ (|w0 * e0 + w1 * e1| + |w2 * e2|) + |w3 * e3| := by gcongr; exact abs_add_le _ _
      _ ≤ (|w0 * e0| + |w1 * e1|) + |w2 * e2| + |w3 * e3| := by gcongr; exact abs_add_le _ _
  calc |w0 * e0 + w1 * e1 + w2 * e2 + w3 * e3|
      ≤ |w0 * e0| + |w1 * e1| + |w2 * e2| + |w3 * e3| := htri
    _ = w0 * |e0| + w1 * |e1| + w2 * |e2| + w3 * |e3| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg hw1,
          abs_of_nonneg hw2, abs_of_nonneg hw3]
    _ ≤ w0 * B + w1 * B + w2 * B + w3 * B := by gcongr
    _ = (w0 + w1 + w2 + w3) * B := by ring

/-- **Main LISA Spatial Consistency Theorem (`\label{sumation equation}` / eq. (158))**:
For any positive four-quadrant medium `m`, step `0 < h`, cross point `P`, and four `C³` quadrant
displacement fields `u₀, u₁, u₂, u₃` matching at `P` (`u_k P = uC`) and on the four interface axes
(`u₅, u₆, u₇, u₈`), satisfying Continuity Condition I (`waveSpeedSq k * Δ u_k P = Ω`) and
Continuity Condition II (normal flux continuity across the four interfaces), the LISA spatial
operator approximates `Ω` to first order `O(h)` even across discontinuous material interfaces. -/
theorem lisaSpatialOp_consistency {m : QuadMedium} (hm : m.IsPositive) {h M Ω uC u₅ u₆ u₇ u₈ : ℝ}
    (hh : 0 < h) {P : Space2D} {u₀ u₁ u₂ u₃ : Space2D → ℝ}
    (hcd0 : ContDiff ℝ 3 u₀) (hcd1 : ContDiff ℝ 3 u₁) (hcd2 : ContDiff ℝ 3 u₂)
    (hcd3 : ContDiff ℝ 3 u₃)
    (hp0 : u₀ P = uC) (hp1 : u₁ P = uC) (hp2 : u₂ P = uC) (hp3 : u₃ P = uC)
    (h5_0 : u₀ (P + h • eX) = u₅) (h5_3 : u₃ (P + h • eX) = u₅)
    (h6_0 : u₀ (P + h • eY) = u₆) (h6_1 : u₁ (P + h • eY) = u₆)
    (h7_1 : u₁ (P + (-h) • eX) = u₇) (h7_2 : u₂ (P + (-h) • eX) = u₇)
    (h8_2 : u₂ (P + (-h) • eY) = u₈) (h8_3 : u₃ (P + (-h) • eY) = u₈)
    (hc0 : m.waveSpeedSq 0 * (secondPartialX u₀ P + secondPartialY u₀ P) = Ω)
    (hc1 : m.waveSpeedSq 1 * (secondPartialX u₁ P + secondPartialY u₁ P) = Ω)
    (hc2 : m.waveSpeedSq 2 * (secondPartialX u₂ P + secondPartialY u₂ P) = Ω)
    (hc3 : m.waveSpeedSq 3 * (secondPartialX u₃ P + secondPartialY u₃ P) = Ω)
    (hf12 : (m.ρ 1)⁻¹ * partialX u₁ P = (m.ρ 0)⁻¹ * partialX u₀ P)
    (hf34 : (m.ρ 2)⁻¹ * partialX u₂ P = (m.ρ 3)⁻¹ * partialX u₃ P)
    (hf41 : (m.ρ 3)⁻¹ * partialY u₃ P = (m.ρ 0)⁻¹ * partialY u₀ P)
    (hf32 : (m.ρ 2)⁻¹ * partialY u₂ P = (m.ρ 1)⁻¹ * partialY u₁ P)
    (hM0x : ∀ r ∈ Icc 0 h, |iteratedDeriv 3 (fun ξ ↦ u₀ (P + ξ • eX)) r| ≤ M)
    (hM0y : ∀ r ∈ Icc 0 h, |iteratedDeriv 3 (fun ξ ↦ u₀ (P + ξ • eY)) r| ≤ M)
    (hM1x : ∀ r ∈ Icc (-h) 0, |iteratedDeriv 3 (fun ξ ↦ u₁ (P + ξ • eX)) r| ≤ M)
    (hM1y : ∀ r ∈ Icc 0 h, |iteratedDeriv 3 (fun ξ ↦ u₁ (P + ξ • eY)) r| ≤ M)
    (hM2x : ∀ r ∈ Icc (-h) 0, |iteratedDeriv 3 (fun ξ ↦ u₂ (P + ξ • eX)) r| ≤ M)
    (hM2y : ∀ r ∈ Icc (-h) 0, |iteratedDeriv 3 (fun ξ ↦ u₂ (P + ξ • eY)) r| ≤ M)
    (hM3x : ∀ r ∈ Icc 0 h, |iteratedDeriv 3 (fun ξ ↦ u₃ (P + ξ • eX)) r| ≤ M)
    (hM3y : ∀ r ∈ Icc (-h) 0, |iteratedDeriv 3 (fun ξ ↦ u₃ (P + ξ • eY)) r| ≤ M) :
    |lisaSpatialOp m h uC u₅ u₆ u₇ u₈ - Ω| ≤
      (6 * m.lisaAlpha * m.lisaBeta)⁻¹ * M * h := by
  have hflux := lisaFluxMismatch_eq_zero_of_fluxContinuity hf12 hf34 hf41 hf32
  rw [lisaFluxMismatch_def] at hflux
  have hr1x := taylor_lagrange_degree2_ray (f := u₀) (P := P) (v := eX) hh.ne' hcd0
    (by simpa only [uIcc_of_le hh.le] using hM0x)
  have hr1y := taylor_lagrange_degree2_ray (f := u₀) (P := P) (v := eY) hh.ne' hcd0
    (by simpa only [uIcc_of_le hh.le] using hM0y)
  have hr2x := taylor_lagrange_degree2_ray (f := u₁) (P := P) (v := eX) (neg_ne_zero.mpr hh.ne')
    hcd1 (by simpa only [uIcc_of_ge (neg_nonpos.mpr hh.le)] using hM1x)
  have hr2y := taylor_lagrange_degree2_ray (f := u₁) (P := P) (v := eY) hh.ne' hcd1
    (by simpa only [uIcc_of_le hh.le] using hM1y)
  have hr3x := taylor_lagrange_degree2_ray (f := u₂) (P := P) (v := eX) (neg_ne_zero.mpr hh.ne')
    hcd2 (by simpa only [uIcc_of_ge (neg_nonpos.mpr hh.le)] using hM2x)
  have hr3y := taylor_lagrange_degree2_ray (f := u₂) (P := P) (v := eY) (neg_ne_zero.mpr hh.ne')
    hcd2 (by simpa only [uIcc_of_ge (neg_nonpos.mpr hh.le)] using hM2y)
  have hr4x := taylor_lagrange_degree2_ray (f := u₃) (P := P) (v := eX) hh.ne' hcd3
    (by simpa only [uIcc_of_le hh.le] using hM3x)
  have hr4y := taylor_lagrange_degree2_ray (f := u₃) (P := P) (v := eY) (neg_ne_zero.mpr hh.ne')
    hcd3 (by simpa only [uIcc_of_ge (neg_nonpos.mpr hh.le)] using hM3y)
  rw [h5_0, hp0] at hr1x
  rw [h6_0, hp0] at hr1y
  rw [h7_1, hp1] at hr2x
  rw [h6_1, hp1] at hr2y
  rw [h7_2, hp2] at hr3x
  rw [h8_2, hp2] at hr3y
  rw [h5_3, hp3] at hr4x
  rw [h8_3, hp3] at hr4y
  let r1x := u₅ - (uC + h * partialX u₀ P + h ^ 2 / 2 * secondPartialX u₀ P)
  let r1y := u₆ - (uC + h * partialY u₀ P + h ^ 2 / 2 * secondPartialY u₀ P)
  let r2x := u₇ - (uC - h * partialX u₁ P + h ^ 2 / 2 * secondPartialX u₁ P)
  let r2y := u₆ - (uC + h * partialY u₁ P + h ^ 2 / 2 * secondPartialY u₁ P)
  let r3x := u₇ - (uC - h * partialX u₂ P + h ^ 2 / 2 * secondPartialX u₂ P)
  let r3y := u₈ - (uC - h * partialY u₂ P + h ^ 2 / 2 * secondPartialY u₂ P)
  let r4x := u₅ - (uC + h * partialX u₃ P + h ^ 2 / 2 * secondPartialX u₃ P)
  let r4y := u₈ - (uC - h * partialY u₃ P + h ^ 2 / 2 * secondPartialY u₃ P)
  change |r1x| ≤ M * |h| ^ 3 / 6 at hr1x
  change |r1y| ≤ M * |h| ^ 3 / 6 at hr1y
  change |u₇ - (uC + -h * partialX u₁ P + (-h) ^ 2 / 2 * secondPartialX u₁ P)| ≤
      M * |(-h)| ^ 3 / 6 at hr2x
  change |r2y| ≤ M * |h| ^ 3 / 6 at hr2y
  change |u₇ - (uC + -h * partialX u₂ P + (-h) ^ 2 / 2 * secondPartialX u₂ P)| ≤
      M * |(-h)| ^ 3 / 6 at hr3x
  change |u₈ - (uC + -h * partialY u₂ P + (-h) ^ 2 / 2 * secondPartialY u₂ P)| ≤
      M * |(-h)| ^ 3 / 6 at hr3y
  change |r4x| ≤ M * |h| ^ 3 / 6 at hr4x
  change |u₈ - (uC + -h * partialY u₃ P + (-h) ^ 2 / 2 * secondPartialY u₃ P)| ≤
      M * |(-h)| ^ 3 / 6 at hr4y
  have h1x' : |r1x| ≤ M * h ^ 3 / 6 := by
    simpa only [abs_of_pos hh] using hr1x
  have h1y' : |r1y| ≤ M * h ^ 3 / 6 := by
    simpa only [abs_of_pos hh] using hr1y
  have h2x' : |r2x| ≤ M * h ^ 3 / 6 := by
    have h2' : |u₇ - (uC + -h * partialX u₁ P + (-h) ^ 2 / 2 * secondPartialX u₁ P)| ≤
        M * h ^ 3 / 6 := by
      simpa only [abs_neg, abs_of_pos hh] using hr2x
    rwa [show r2x = u₇ - (uC + -h * partialX u₁ P + (-h) ^ 2 / 2 * secondPartialX u₁ P) by
      dsimp only [r2x]; ring]
  have h2y' : |r2y| ≤ M * h ^ 3 / 6 := by
    simpa only [abs_of_pos hh] using hr2y
  have h3x' : |r3x| ≤ M * h ^ 3 / 6 := by
    have h3' : |u₇ - (uC + -h * partialX u₂ P + (-h) ^ 2 / 2 * secondPartialX u₂ P)| ≤
        M * h ^ 3 / 6 := by
      simpa only [abs_neg, abs_of_pos hh] using hr3x
    rwa [show r3x = u₇ - (uC + -h * partialX u₂ P + (-h) ^ 2 / 2 * secondPartialX u₂ P) by
      dsimp only [r3x]; ring]
  have h3y' : |r3y| ≤ M * h ^ 3 / 6 := by
    have h3' : |u₈ - (uC + -h * partialY u₂ P + (-h) ^ 2 / 2 * secondPartialY u₂ P)| ≤
        M * h ^ 3 / 6 := by
      simpa only [abs_neg, abs_of_pos hh] using hr3y
    rwa [show r3y = u₈ - (uC + -h * partialY u₂ P + (-h) ^ 2 / 2 * secondPartialY u₂ P) by
      dsimp only [r3y]; ring]
  have h4x' : |r4x| ≤ M * h ^ 3 / 6 := by
    simpa only [abs_of_pos hh] using hr4x
  have h4y' : |r4y| ≤ M * h ^ 3 / 6 := by
    have h4' : |u₈ - (uC + -h * partialY u₃ P + (-h) ^ 2 / 2 * secondPartialY u₃ P)| ≤
        M * h ^ 3 / 6 := by
      simpa only [abs_neg, abs_of_pos hh] using hr4y
    rwa [show r4y = u₈ - (uC + -h * partialY u₃ P + (-h) ^ 2 / 2 * secondPartialY u₃ P) by
      dsimp only [r4y]; ring]
  rw [QuadMedium.waveSpeedSq_def] at hc0 hc1 hc2 hc3
  have halg := lisa_cancellation_algebra m hm h uC u₅ u₆ u₇ u₈ Ω hh.ne'
    (partialX u₀ P) (partialY u₀ P) (partialX u₁ P) (partialY u₁ P)
    (partialX u₂ P) (partialY u₂ P) (partialX u₃ P) (partialY u₃ P)
    (secondPartialX u₀ P) (secondPartialY u₀ P) (secondPartialX u₁ P) (secondPartialY u₁ P)
    (secondPartialX u₂ P) (secondPartialY u₂ P) (secondPartialX u₃ P) (secondPartialY u₃ P)
    r1x r1y r2x r2y r3x r3y r4x r4y
    rfl rfl rfl rfl rfl rfl rfl rfl hc0 hc1 hc2 hc3 hflux
  have hc_pos : 0 < 2 * m.lisaAlpha * h ^ 2 :=
    mul_pos (mul_pos two_pos hm.lisaAlpha_pos) (sq_pos_of_pos hh)
  rw [halg, abs_mul, abs_of_pos (inv_pos.mpr hc_pos)]
  have hb0 : |r1x + r1y| ≤ M * h ^ 3 / 3 := by
    calc |r1x + r1y| ≤ |r1x| + |r1y| := abs_add_le _ _
      _ ≤ M * h ^ 3 / 6 + M * h ^ 3 / 6 := add_le_add h1x' h1y'
      _ = M * h ^ 3 / 3 := by ring
  have hb1 : |r2x + r2y| ≤ M * h ^ 3 / 3 := by
    calc |r2x + r2y| ≤ |r2x| + |r2y| := abs_add_le _ _
      _ ≤ M * h ^ 3 / 6 + M * h ^ 3 / 6 := add_le_add h2x' h2y'
      _ = M * h ^ 3 / 3 := by ring
  have hb2 : |r3x + r3y| ≤ M * h ^ 3 / 3 := by
    calc |r3x + r3y| ≤ |r3x| + |r3y| := abs_add_le _ _
      _ ≤ M * h ^ 3 / 6 + M * h ^ 3 / 6 := add_le_add h3x' h3y'
      _ = M * h ^ 3 / 3 := by ring
  have hb3 : |r4x + r4y| ≤ M * h ^ 3 / 3 := by
    calc |r4x + r4y| ≤ |r4x| + |r4y| := abs_add_le _ _
      _ ≤ M * h ^ 3 / 6 + M * h ^ 3 / 6 := add_le_add h4x' h4y'
      _ = M * h ^ 3 / 3 := by ring
  have hβ_inv : (m.lisaBeta)⁻¹ = (m.ρ 0)⁻¹ + (m.ρ 1)⁻¹ + (m.ρ 2)⁻¹ + (m.ρ 3)⁻¹ := by
    rw [QuadMedium.lisaBeta_def, inv_inv, Fin.sum_univ_four]
  have hbound : |(m.ρ 0)⁻¹ * (r1x + r1y) + (m.ρ 1)⁻¹ * (r2x + r2y) +
      (m.ρ 2)⁻¹ * (r3x + r3y) + (m.ρ 3)⁻¹ * (r4x + r4y)| ≤
      (m.lisaBeta)⁻¹ * (M * h ^ 3 / 3) := by
    rw [hβ_inv]
    exact quad_weighted_bound (m.ρ 0)⁻¹ (m.ρ 1)⁻¹ (m.ρ 2)⁻¹ (m.ρ 3)⁻¹
      (r1x + r1y) (r2x + r2y) (r3x + r3y) (r4x + r4y) (M * h ^ 3 / 3)
      (inv_nonneg.mpr (hm.1 0).le) (inv_nonneg.mpr (hm.1 1).le)
      (inv_nonneg.mpr (hm.1 2).le) (inv_nonneg.mpr (hm.1 3).le) hb0 hb1 hb2 hb3
  have halg2 : (2 * m.lisaAlpha * h ^ 2)⁻¹ * ((m.lisaBeta)⁻¹ * (M * h ^ 3 / 3)) =
      (6 * m.lisaAlpha * m.lisaBeta)⁻¹ * M * h := by
    have hα_ne := hm.lisaAlpha_pos.ne'
    have hβ_ne := hm.lisaBeta_pos.ne'
    field_simp [hh.ne', hα_ne, hβ_ne]
    ring
  calc (2 * m.lisaAlpha * h ^ 2)⁻¹ *
        |(m.ρ 0)⁻¹ * (r1x + r1y) + (m.ρ 1)⁻¹ * (r2x + r2y) +
          (m.ρ 2)⁻¹ * (r3x + r3y) + (m.ρ 3)⁻¹ * (r4x + r4y)|
      ≤ (2 * m.lisaAlpha * h ^ 2)⁻¹ * ((m.lisaBeta)⁻¹ * (M * h ^ 3 / 3)) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hc_pos.le)
    _ = (6 * m.lisaAlpha * m.lisaBeta)⁻¹ * M * h := halg2

/-- **Full Space-Time LISA Truncation Error Bound (`\label{LISA}`, eq. (167))**:
combining `lisaSpatialOp_consistency` with the `C⁴` central second-difference in time yields
the sharp `O(τ² + h)` local truncation error of the LISA time-stepping algorithm at cross-point
interfaces. -/
theorem lisaStep_spacetime_consistency {m : QuadMedium} (hm : m.IsPositive)
    {h τ Mt Mx t : ℝ} (hh : 0 < h) (hτ : 0 < τ) {P : Space2D}
    {uP : ℝ → ℝ} {u₀ u₁ u₂ u₃ : Space2D → ℝ} {u₅ u₆ u₇ u₈ : ℝ}
    (huP : ContDiff ℝ 4 uP)
    (hMt : ∀ s ∈ Icc (t - τ) (t + τ), |iteratedDeriv 4 uP s| ≤ Mt)
    (hcd0 : ContDiff ℝ 3 u₀) (hcd1 : ContDiff ℝ 3 u₁) (hcd2 : ContDiff ℝ 3 u₂)
    (hcd3 : ContDiff ℝ 3 u₃)
    (hp0 : u₀ P = uP t) (hp1 : u₁ P = uP t) (hp2 : u₂ P = uP t) (hp3 : u₃ P = uP t)
    (h5_0 : u₀ (P + h • eX) = u₅) (h5_3 : u₃ (P + h • eX) = u₅)
    (h6_0 : u₀ (P + h • eY) = u₆) (h6_1 : u₁ (P + h • eY) = u₆)
    (h7_1 : u₁ (P + (-h) • eX) = u₇) (h7_2 : u₂ (P + (-h) • eX) = u₇)
    (h8_2 : u₂ (P + (-h) • eY) = u₈) (h8_3 : u₃ (P + (-h) • eY) = u₈)
    (hc0 : m.waveSpeedSq 0 * (secondPartialX u₀ P + secondPartialY u₀ P) = iteratedDeriv 2 uP t)
    (hc1 : m.waveSpeedSq 1 * (secondPartialX u₁ P + secondPartialY u₁ P) = iteratedDeriv 2 uP t)
    (hc2 : m.waveSpeedSq 2 * (secondPartialX u₂ P + secondPartialY u₂ P) = iteratedDeriv 2 uP t)
    (hc3 : m.waveSpeedSq 3 * (secondPartialX u₃ P + secondPartialY u₃ P) = iteratedDeriv 2 uP t)
    (hf12 : (m.ρ 1)⁻¹ * partialX u₁ P = (m.ρ 0)⁻¹ * partialX u₀ P)
    (hf34 : (m.ρ 2)⁻¹ * partialX u₂ P = (m.ρ 3)⁻¹ * partialX u₃ P)
    (hf41 : (m.ρ 3)⁻¹ * partialY u₃ P = (m.ρ 0)⁻¹ * partialY u₀ P)
    (hf32 : (m.ρ 2)⁻¹ * partialY u₂ P = (m.ρ 1)⁻¹ * partialY u₁ P)
    (hM0x : ∀ r ∈ Icc 0 h, |iteratedDeriv 3 (fun ξ ↦ u₀ (P + ξ • eX)) r| ≤ Mx)
    (hM0y : ∀ r ∈ Icc 0 h, |iteratedDeriv 3 (fun ξ ↦ u₀ (P + ξ • eY)) r| ≤ Mx)
    (hM1x : ∀ r ∈ Icc (-h) 0, |iteratedDeriv 3 (fun ξ ↦ u₁ (P + ξ • eX)) r| ≤ Mx)
    (hM1y : ∀ r ∈ Icc 0 h, |iteratedDeriv 3 (fun ξ ↦ u₁ (P + ξ • eY)) r| ≤ Mx)
    (hM2x : ∀ r ∈ Icc (-h) 0, |iteratedDeriv 3 (fun ξ ↦ u₂ (P + ξ • eX)) r| ≤ Mx)
    (hM2y : ∀ r ∈ Icc (-h) 0, |iteratedDeriv 3 (fun ξ ↦ u₂ (P + ξ • eY)) r| ≤ Mx)
    (hM3x : ∀ r ∈ Icc 0 h, |iteratedDeriv 3 (fun ξ ↦ u₃ (P + ξ • eX)) r| ≤ Mx)
    (hM3y : ∀ r ∈ Icc (-h) 0, |iteratedDeriv 3 (fun ξ ↦ u₃ (P + ξ • eY)) r| ≤ Mx) :
    |(lisaStep m h τ (uP (t - τ)) (uP t) u₅ u₆ u₇ u₈ - uP (t + τ)) / τ ^ 2| ≤
      Mt / 12 * τ ^ 2 + (6 * m.lisaAlpha * m.lisaBeta)⁻¹ * Mx * h := by
  have ht := central_second_diff_error_time hτ huP hMt
  have hx := lisaSpatialOp_consistency hm hh hcd0 hcd1 hcd2 hcd3 hp0 hp1 hp2 hp3
    h5_0 h5_3 h6_0 h6_1 h7_1 h7_2 h8_2 h8_3 hc0 hc1 hc2 hc3 hf12 hf34 hf41 hf32
    hM0x hM0y hM1x hM1y hM2x hM2y hM3x hM3y
  have hstep : (lisaStep m h τ (uP (t - τ)) (uP t) u₅ u₆ u₇ u₈ - uP (t + τ)) / τ ^ 2 =
      (lisaSpatialOp m h (uP t) u₅ u₆ u₇ u₈ - iteratedDeriv 2 uP t) -
        ((uP (t + τ) - 2 * uP t + uP (t - τ)) / τ ^ 2 - iteratedDeriv 2 uP t) := by
    rw [lisaStep_def]
    field_simp [pow_ne_zero 2 hτ.ne']
    ring
  rw [hstep]
  calc |_ - _| ≤ |_| + |_| := abs_sub _ _
    _ ≤ (6 * m.lisaAlpha * m.lisaBeta)⁻¹ * Mx * h + Mt / 12 * τ ^ 2 := add_le_add hx ht
    _ = Mt / 12 * τ ^ 2 + (6 * m.lisaAlpha * m.lisaBeta)⁻¹ * Mx * h := by ring

end LISADerivation

section RemarksAndInstances

/-- **Remark 1 (Homogeneous Case, lines 169–175)**: for a homogeneous medium `ρ₀ ≠ 0`, `μ₀ ≠ 0`,
`lisaStep` reduces algebraically to the classical second-order explicit central-difference
formula. -/
theorem lisaStep_homogeneous {ρ₀ μ₀ : ℝ} (hρ : ρ₀ ≠ 0) (hμ : μ₀ ≠ 0)
    (h τ uPrev uC u₅ u₆ u₇ u₈ : ℝ) :
    lisaStep (QuadMedium.homog ρ₀ μ₀) h τ uPrev uC u₅ u₆ u₇ u₈ =
      2 * uC - uPrev + (τ ^ 2 / h ^ 2) * (μ₀ / ρ₀) * (u₅ + u₇ + u₆ + u₈ - 4 * uC) := by
  rw [lisaStep_def, lisaSpatialOp_def, QuadMedium.homog_def, QuadMedium.lisaAlpha_def,
    QuadMedium.lisaBeta_def, QuadMedium.lisaRho5_def, QuadMedium.lisaRho6_def,
    QuadMedium.lisaRho7_def, QuadMedium.lisaRho8_def, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [inv_inv]
  have hα : ((1 / 4 : ℝ) * (μ₀⁻¹ + μ₀⁻¹ + μ₀⁻¹ + μ₀⁻¹)) * μ₀ = 1 := by
    field_simp [hμ]; ring
  rw [eq_inv_of_mul_eq_one_left hα]
  field_simp [hρ]
  ring

/-- Exact equivalence between `lisaStep (QuadMedium.homog ρ₀ μ₀)` and `homogCentralDiffEqualStep`
on a 2D integer grid (`c² = μ₀ / ρ₀`). -/
theorem lisaStep_homogeneous_eq_homogCentralDiffEqualStep {ρ₀ μ₀ c : ℝ}
    (hρ : ρ₀ ≠ 0) (hμ : μ₀ ≠ 0) (hc : c ^ 2 = μ₀ / ρ₀) (h τ : ℝ)
    (uPrev uCurr : ℤ × ℤ → ℝ) (i j : ℤ) :
    lisaStep (QuadMedium.homog ρ₀ μ₀) h τ (uPrev (i, j)) (uCurr (i, j))
        (uCurr (i + 1, j)) (uCurr (i, j + 1)) (uCurr (i - 1, j)) (uCurr (i, j - 1)) =
      homogCentralDiffEqualStep c h τ uPrev uCurr i j := by
  rw [lisaStep_homogeneous hρ hμ, homogCentralDiffEqualStep_def, gridAxisEvenDiff_one, hc]
  ring

/-- **Remark 2 (Multilayer Case, lines 176–182)**: for a vertical interface separating left media
`(ρ_l, μ_l)` and right media `(ρ_r, μ_r)`, `lisaStep` reduces identically to the paper's
multilayer update formula. -/
theorem lisaStep_multilayer {ρl μl ρr μr : ℝ} (hρl : ρl ≠ 0) (hρr : ρr ≠ 0)
    (hμl : μl ≠ 0) (hμr : μr ≠ 0) (hμ_sum : μl + μr ≠ 0)
    (h τ uPrev uC u₅ u₆ u₇ u₈ : ℝ) :
    lisaStep (QuadMedium.multilayer ρl μl ρr μr) h τ uPrev uC u₅ u₆ u₇ u₈ =
      2 * uC - uPrev +
        (τ ^ 2 / h ^ 2) * (μl * μr / (μl + μr)) * (ρl * ρr)⁻¹ *
          (-4 * (ρl + ρr) * uC + 2 * ρl * u₅ + 2 * ρr * u₇ + (ρl + ρr) * (u₆ + u₈)) := by
  rw [lisaStep_def, lisaSpatialOp_def, QuadMedium.multilayer_def, QuadMedium.lisaAlpha_def,
    QuadMedium.lisaBeta_def, QuadMedium.lisaRho5_def, QuadMedium.lisaRho6_def,
    QuadMedium.lisaRho7_def, QuadMedium.lisaRho8_def, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    inv_inv]
  have hα : (1 / 4 : ℝ) * (μr⁻¹ + μl⁻¹ + μl⁻¹ + μr⁻¹) = (μl + μr) / (2 * μl * μr) := by
    field_simp [hμl, hμr]; ring
  rw [hα]
  field_simp [hρl, hρr, hμl, hμr, hμ_sum]
  ring

/-- Concrete instantiation of Remark 2 on the Example 3 / Example 5 vertical interface medium
`ex3InterfaceMedium` (`ρ_l = μ_l = 1`, `ρ_r = μ_r = 2`). -/
theorem lisaStep_ex3InterfaceMedium (h τ uPrev uC u₅ u₆ u₇ u₈ : ℝ) :
    lisaStep ex3InterfaceMedium h τ uPrev uC u₅ u₆ u₇ u₈ =
      2 * uC - uPrev +
        (τ ^ 2 / h ^ 2) * (1 / 3 : ℝ) *
          (-12 * uC + 2 * u₅ + 4 * u₇ + 3 * (u₆ + u₈)) := by
  have hm := lisaStep_multilayer (ρl := 1) (μl := 1) (ρr := 2) (μr := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h τ uPrev uC u₅ u₆ u₇ u₈
  rw [← ex3InterfaceMedium_def] at hm
  rw [hm]
  ring

/-- Concrete non-degenerate evaluation on `fourDistinctMedium` (`ρ = ![1,2,3,4]`,
`μ = ![2,3,5,7]`), confirming positive `lisaAlpha`, `lisaBeta`, and exact step value. -/
theorem lisaStep_fourDistinctMedium_nondeg :
    fourDistinctMedium.lisaAlpha = 247 / 840 ∧
    fourDistinctMedium.lisaBeta = 12 / 25 ∧
    lisaStep fourDistinctMedium 1 1 0 1 0 0 0 0 = 2 - (25 * 840) / (12 * 247) := by
  have hα : fourDistinctMedium.lisaAlpha = 247 / 840 := by
    rw [QuadMedium.lisaAlpha_def, fourDistinctMedium_def, Fin.sum_univ_four]
    norm_num
  have hβ : fourDistinctMedium.lisaBeta = 12 / 25 := by
    rw [QuadMedium.lisaBeta_def, fourDistinctMedium_def, Fin.sum_univ_four]
    norm_num
  refine ⟨hα, hβ, ?_⟩
  rw [lisaStep_def, lisaSpatialOp_def, hα, hβ]
  norm_num

end RemarksAndInstances

end

end Papers.arxiv_2411_12443
