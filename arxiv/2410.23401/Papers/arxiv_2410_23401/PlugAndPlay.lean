module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jon Henshaw, Aviv Gibali, and Thomas Humphries,
"Plug-and-play superiorization", arXiv:2410.23401 (v2), https://arxiv.org/abs/2410.23401.
Original paper copyright (c) 2024-2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Papers.arxiv_2410_23401.PerturbationResilience
public import Papers.arxiv_2410_23401.TomographySIRT
public import Papers.arxiv_2410_23401.TotalVariationMetrics

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Plug-and-Play Superiorization and End-to-End Computed Tomography Convergence

Formalizes the plug-and-play superiorization (PnP-sup) methodology, delayed/periodic and hybrid
unrolled schedules, residual neural network denoisers, and end-to-end computed tomography (CT)
convergence and finite-termination guarantees from Sections 2.2, 2.4, 3.2, 3.3, and 5 of Jon
Henshaw, Aviv Gibali, and Thomas Humphries, *Plug-and-play superiorization* (`arXiv:2410.23401v2`),
under standard Lean axioms.

## Main declarations

- **Uncontrolled vs controlled Plug-and-Play superiorization** (Section 2.2):
  `Papers.arxiv_2410_23401.pnpDisp`, `Papers.arxiv_2410_23401.apply_comp_eq_add_sub`,
  `Papers.arxiv_2410_23401.uncontrolledPnPIter`,
  `Papers.arxiv_2410_23401.uncontrolledPnPIter_succ_eq_add_pnpDisp`,
  `Papers.arxiv_2410_23401.exists_uncontrolledPnP_fails_compatibility`,
  `Papers.arxiv_2410_23401.pnpDir`, `Papers.arxiv_2410_23401.pnpUnitDir`,
  `Papers.arxiv_2410_23401.norm_pnpUnitDir_eq_one`, `Papers.arxiv_2410_23401.pnpStepSize`,
  `Papers.arxiv_2410_23401.pnpStepSize_smul_pnpUnitDir_eq`,
  `Papers.arxiv_2410_23401.pnpPerturbedPoint`,
  `Papers.arxiv_2410_23401.pnpPerturbedPoint_eq_add_div_smul`,
  `Papers.arxiv_2410_23401.pnpPerturbedPoint_eq_apply_of_le`,
  `Papers.arxiv_2410_23401.pnpPerturbedPoint_eq_damped_of_lt`,
  `Papers.arxiv_2410_23401.norm_pnpPerturbedPoint_sub_eq`,
  `Papers.arxiv_2410_23401.pnpPerturbedPoint_mem_segment`.
- **PnP-sup trajectories, admissibility, convergence, and post-processing** (Section 2.2):
  `Papers.arxiv_2410_23401.pnpSupIter`, `Papers.arxiv_2410_23401.pnpSupGeomIter`,
  `Papers.arxiv_2410_23401.pnpTrajBeta`, `Papers.arxiv_2410_23401.pnpTrajDir`,
  `Papers.arxiv_2410_23401.pnpSupIter_eq_perturbedIter`,
  `Papers.arxiv_2410_23401.isAdmissiblePerturbation_pnpSup`,
  `Papers.arxiv_2410_23401.isAdmissiblePerturbation_pnpSupGeom`,
  `Papers.arxiv_2410_23401.exists_pnpSupGeom_tsum_eq`,
  `Papers.arxiv_2410_23401.tendsto_pnpSupIter_of_isBoundedPerturbationResilient`,
  `Papers.arxiv_2410_23401.tendsto_pnpSupGeomIter_of_isBoundedPerturbationResilient`,
  `Papers.arxiv_2410_23401.hasIterOutput_pnpSupGeomIter_of_isStronglyPerturbationResilient`,
  `Papers.arxiv_2410_23401.exists_pos_step_lt_pnpSupGeomIter`,
  `Papers.arxiv_2410_23401.exists_postProcessing_violates_compatibility`.
- **Delayed/periodic PnP-sup and hybrid unrolled warm-start schedules** (Sections 3.3 and 5):
  `Papers.arxiv_2410_23401.isPeriodicSupStep`, `Papers.arxiv_2410_23401.periodicSupCount`,
  `Papers.arxiv_2410_23401.periodicSupCount_lt_of_lt`,
  `Papers.arxiv_2410_23401.injOn_periodicSupCount`, `Papers.arxiv_2410_23401.periodicPnPSupIter`,
  `Papers.arxiv_2410_23401.periodicPnPSupIter_eq_basicIter_of_le`,
  `Papers.arxiv_2410_23401.periodicPnPSupIter_adaptive_first_step`,
  `Papers.arxiv_2410_23401.periodicPnPSupIter_eq_perturbedIter`,
  `Papers.arxiv_2410_23401.isAdmissiblePerturbation_periodicPnPSup`,
  `Papers.arxiv_2410_23401.tendsto_periodicPnPSupIter_of_isBoundedPerturbationResilient`,
  `Papers.arxiv_2410_23401.exists_pos_step_lt_periodicPnPSupIter`,
  `Papers.arxiv_2410_23401.hybridUnrolledPnPSupIter`,
  `Papers.arxiv_2410_23401.hybridUnrolledPnPSupIter_add_eq_pnpSupGeomIter`,
  `Papers.arxiv_2410_23401.hybridUnrolledPnPSupIter_eq_perturbedIter`,
  `Papers.arxiv_2410_23401.isAdmissiblePerturbation_hybridUnrolledPnPSup`,
  `Papers.arxiv_2410_23401.tendsto_hybridUnrolledPnPSupIter_of_isBoundedPerturbationResilient`,
  `Papers.arxiv_2410_23401.exists_pos_step_lt_hybridUnrolledPnPSupIter`.
- **Residual ReLU neural network denoisers and CT headlines** (Sections 2.4, 3.1, and 3.2):
  `Papers.arxiv_2410_23401.residualDenoiser`, `Papers.arxiv_2410_23401.pnpDisp_residualDenoiser`,
  `Papers.arxiv_2410_23401.annResidualDenoiser`,
  `Papers.arxiv_2410_23401.continuous_annResidualDenoiser`,
  `Papers.arxiv_2410_23401.isEquivNormNonexpansive_sirtStep`,
  `Papers.arxiv_2410_23401.isBoundedlyConvergent_sirtStep`,
  `Papers.arxiv_2410_23401.isBoundedPerturbationResilient_sirtStep`,
  `Papers.arxiv_2410_23401.isStronglyPerturbationResilient_sirtStep`,
  `Papers.arxiv_2410_23401.not_isStronglyPerturbationResilient_biSartCounterexample`,
  `Papers.arxiv_2410_23401.isEquivNormNonexpansive_globalBiSartUniform`,
  `Papers.arxiv_2410_23401.isBoundedPerturbationResilient_globalBiSartUniform`,
  `Papers.arxiv_2410_23401.isStronglyPerturbationResilient_globalBiSartUniform`,
  `Papers.arxiv_2410_23401.tendsto_and_terminates_sirt_pnpSup`,
  `Papers.arxiv_2410_23401.tendsto_and_terminates_sirt_annPnPSup`,
  `Papers.arxiv_2410_23401.tendsto_and_terminates_sirt_periodicPnPSup`,
  `Papers.arxiv_2410_23401.tendsto_and_terminates_globalBiSart_pnpSup`,
  `Papers.arxiv_2410_23401.ct2x2SystemMatrix`, `Papers.arxiv_2410_23401.ct2x2Subsets`,
  `Papers.arxiv_2410_23401.exists_nondegenerate_ct_pnpSup_witness`.

## Source correspondence

- `arXiv:2410.23401v2`, Section 2.2 (Eqs. (4)–(7), Algorithm 3): uncontrolled vs controlled PnP-sup
  iterations, admissibility, convergence, positive-step termination, and post-processing
  non-compatibility.
- `arXiv:2410.23401v2`, Section 2.4: bounded and strong perturbation resilience of SIRT and
  global-weight BI-SART, refutation of strong perturbation resilience for subset-reweighted
  multi-subset BI-SART, and end-to-end CT PnP-sup convergence.
- `arXiv:2410.23401v2`, Section 3.2: residual ReLU neural network denoisers and `PnP-sup-NN`
  convergence.
- `arXiv:2410.23401v2`, Section 3.3 (Eq. (21)): delayed/periodic `PnP-sup-BM3D` schedule and
  adaptive initial step size $\alpha = \|v^{k_{\min}}\|$.
- `arXiv:2410.23401v2`, Section 5: hybrid finite unrolled warm-start + PnP-sup.

## Formalization notes

1. In Section 2.2 (`arXiv:2410.23401v2`, line 354), the prose bound writes
   $\sum \beta_k < \sum \alpha \gamma^k < \infty$. When $\|\Psi(x^k) - x^k\| \ge \alpha \gamma^k$
   for all $k \ge 0$, equality $\sum_{k=0}^\infty \beta_k = \sum_{k=0}^\infty \alpha \gamma^k =
   \alpha / (1 - \gamma)$ holds (`exists_pnpSupGeom_tsum_eq`), with strict inequality iff
   $\|\Psi(x^k) - x^k\| < \alpha \gamma^k$ at some step $k$ (`isAdmissiblePerturbation_pnpSupGeom`);
   summability $\sum_{k=0}^\infty \beta_k < \infty$ and convergence are unaffected.
2. Subset-reweighted multi-subset BI-SART (Eqs. (12)–(13)) is not strongly perturbation resilient
   (`not_isStronglyPerturbationResilient_biSartCounterexample`), whereas SIRT and global-weight
   BI-SART satisfy both bounded and strong perturbation resilience
   (`isStronglyPerturbationResilient_sirtStep`,
   `isStronglyPerturbationResilient_globalBiSartUniform`).
-/

set_option linter.style.longFile 1700

@[expose] public section

open Filter Set Topology
open scoped BigOperators NNReal

namespace Papers.arxiv_2410_23401

/-! ### 1. Uncontrolled vs Controlled Plug-and-Play Superiorization -/

section UncontrolledPnP

/-- Implicit perturbation vector `v = Ψ x - x` induced by a plug-and-play procedure `Ψ` at `x`. -/
def pnpDisp {E : Type*} [Sub E] (Ψ : E → E) (x : E) : E := Ψ x - x

theorem pnpDisp_def {E : Type*} [Sub E] (Ψ : E → E) (x : E) : pnpDisp Ψ x = Ψ x - x := rfl

@[simp, grind =]
theorem pnpDisp_apply {E : Type*} [Sub E] (Ψ : E → E) (x : E) : pnpDisp Ψ x = Ψ x - x := rfl

/-- Additive perturbation representation `P (Ψ x) = P (x + (Ψ x - x))` of an uncontrolled step. -/
theorem apply_comp_eq_add_sub {E : Type*} [AddCommGroup E] (P Ψ : E → E) (x : E) :
    P (Ψ x) = P (x + (Ψ x - x)) := by rw [add_sub_cancel]

/-- Uncontrolled plug-and-play iterate sequence `x^{k+1} = P (Ψ x^k)` starting from `x₀`. -/
def uncontrolledPnPIter {E : Type*} (P Ψ : E → E) (x₀ : E) (k : ℕ) : E :=
  basicIter (fun x ↦ P (Ψ x)) x₀ k

theorem uncontrolledPnPIter_def {E : Type*} (P Ψ : E → E) (x₀ : E) (k : ℕ) :
    uncontrolledPnPIter P Ψ x₀ k = basicIter (fun x ↦ P (Ψ x)) x₀ k := rfl

@[simp, grind =]
theorem uncontrolledPnPIter_zero {E : Type*} (P Ψ : E → E) (x₀ : E) :
    uncontrolledPnPIter P Ψ x₀ 0 = x₀ := by rw [uncontrolledPnPIter_def, basicIter_zero]

@[simp, grind =]
theorem uncontrolledPnPIter_succ {E : Type*} (P Ψ : E → E) (x₀ : E) (k : ℕ) :
    uncontrolledPnPIter P Ψ x₀ (k + 1) = P (Ψ (uncontrolledPnPIter P Ψ x₀ k)) := by
  rw [uncontrolledPnPIter_def, basicIter_succ, ← uncontrolledPnPIter_def]

/-- Additive displacement form `x^{k+1} = P (x^k + pnpDisp Ψ x^k)` of uncontrolled PnP. -/
theorem uncontrolledPnPIter_succ_eq_add_pnpDisp {E : Type*} [AddCommGroup E] (P Ψ : E → E)
    (x₀ : E) (k : ℕ) :
    uncontrolledPnPIter P Ψ x₀ (k + 1) =
      P (uncontrolledPnPIter P Ψ x₀ k + pnpDisp Ψ (uncontrolledPnPIter P Ψ x₀ k)) := by
  rw [uncontrolledPnPIter_succ, pnpDisp_def, add_sub_cancel]

/-- **Failure of uncontrolled PnP without step-size damping**: on `EuclideanSpace ℝ (Fin 1)`,
`P x = (1 / 2) • x` with `Pr x = ‖x‖` is `1`-Lipschitz, converges to `0` everywhere, and is both
bounded and strongly perturbation resilient; yet an uncontrolled shift `Ψ x = x + c` (`c ≠ 0`)
drives `uncontrolledPnPIter P Ψ 0` to `c ≠ 0` with no positive-step `ε`-compatible iterate for
`ε < ‖c‖ / 2`, and drives `uncontrolledPnPIter P Ψ ((2 : ℝ) • c)` to `c` while failing
`HasIterOutput` for all `ε ≤ ‖c‖`. -/
theorem exists_uncontrolledPnP_fails_compatibility :
    let P : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ (1 / 2 : ℝ) • x
    let Pr : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖
    LipschitzWith 1 P ∧
      (∀ x₀, Tendsto (basicIter P x₀) atTop (𝓝 0)) ∧
      IsBoundedPerturbationResilient P {0} ∧
      IsStronglyPerturbationResilient P Pr ∧
      ∃ (c x₀ : EuclideanSpace ℝ (Fin 1)), c ≠ 0 ∧ x₀ ≠ c ∧
        let Ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ x + c
        Tendsto (uncontrolledPnPIter P Ψ 0) atTop (𝓝 c) ∧
        (∀ ⦃ε : ℝ⦄, ε < ‖c‖ / 2 →
          ¬ HasIterOutput (fun k ↦ uncontrolledPnPIter P Ψ 0 (k + 1)) Pr ε) ∧
        Tendsto (uncontrolledPnPIter P Ψ x₀) atTop (𝓝 c) ∧
        (∀ ⦃ε : ℝ⦄, ε ≤ ‖c‖ → ¬ HasIterOutput (uncontrolledPnPIter P Ψ x₀) Pr ε) := by
  intro P Pr
  have hlip : LipschitzWith 1 P := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [norm_nonneg (x - y)]
  have hbasic_eq : ∀ x₀ : EuclideanSpace ℝ (Fin 1),
      basicIter P x₀ = fun k ↦ ((1 / 2 : ℝ) ^ k) • x₀ := fun x₀ ↦ by
    funext k
    induction k with
    | zero => simp
    | succ k ih => rw [basicIter_succ, ih]; dsimp [P]; rw [smul_smul, pow_succ']
  have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hconv : ∀ x₀ : EuclideanSpace ℝ (Fin 1), Tendsto (basicIter P x₀) atTop (𝓝 0) := fun x₀ ↦ by
    have hsmul := hpow.smul_const x₀; rw [zero_smul] at hsmul; rwa [hbasic_eq x₀]
  have hBC : IsBoundedlyConvergent P Pr := by
    rw [isBoundedlyConvergent_iff]
    refine ⟨fun x₀ ↦ ⟨0, hconv x₀⟩, 0, le_rfl, fun x₀ xStar hx ↦ ?_⟩
    simp [Pr, tendsto_nhds_unique hx (hconv x₀)]
  have hBPR : IsBoundedPerturbationResilient P {0} :=
    isBoundedPerturbationResilient_of_lipschitzWith_one hlip isClosed_singleton
  have hSPR : IsStronglyPerturbationResilient P Pr :=
    isStronglyPerturbationResilient_of_lipschitzWith_one hlip hBC
      lipschitzWith_one_norm.uniformContinuous
  let c : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hc_norm : ‖c‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc_norm]; exact one_ne_zero)
  let x₀ : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • c
  have hx₀_ne_c : x₀ ≠ c := fun h ↦ by
    have hn : ‖x₀‖ = ‖c‖ := congrArg norm h
    rw [norm_smul, Real.norm_eq_abs, hc_norm] at hn; norm_num at hn
  let Ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ x + c
  have hstep_smul : ∀ a : ℝ, P (Ψ (a • c)) = ((a + 1) / 2) • c := fun a ↦ by
    dsimp [P, Ψ]
    have hadd : a • c + c = (a + 1) • c := by rw [add_smul, one_smul]
    rw [hadd, smul_smul]; congr 1; ring
  have hiter0 : ∀ k : ℕ, uncontrolledPnPIter P Ψ 0 k = (1 - (1 / 2 : ℝ) ^ k) • c := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [uncontrolledPnPIter_succ, ih, hstep_smul]; congr 1; ring
  have hiter2 : ∀ k : ℕ, uncontrolledPnPIter P Ψ x₀ k = (1 + (1 / 2 : ℝ) ^ k) • c := fun k ↦ by
    induction k with
    | zero => simp only [uncontrolledPnPIter_zero, pow_zero, x₀]; norm_num
    | succ k ih => rw [uncontrolledPnPIter_succ, ih, hstep_smul]; congr 1; ring
  have hlim0 : Tendsto (uncontrolledPnPIter P Ψ 0) atTop (𝓝 c) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 - (1 / 2 : ℝ) ^ k) • c) atTop (𝓝 ((1 - 0 : ℝ) • c)) :=
      (tendsto_const_nhds.sub hpow).smul_const c
    simpa [sub_zero, one_smul, funext hiter0] using h1
  have hlim2 : Tendsto (uncontrolledPnPIter P Ψ x₀) atTop (𝓝 c) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 + (1 / 2 : ℝ) ^ k) • c) atTop (𝓝 ((1 + 0 : ℝ) • c)) :=
      (tendsto_const_nhds.add hpow).smul_const c
    simpa [add_zero, one_smul, funext hiter2] using h1
  refine ⟨hlip, hconv, hBPR, hSPR, c, x₀, hc_ne, hx₀_ne_c, hlim0, ?_, hlim2, ?_⟩
  · intro ε hε hOut
    obtain ⟨k, hk⟩ := hasIterOutput_iff.mp hOut
    rw [isEpsCompatible_iff] at hk
    have hle : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos k)
    have hnorm : ‖uncontrolledPnPIter P Ψ 0 (k + 1)‖ = 1 - (1 / 2 : ℝ) ^ (k + 1) := by
      rw [hiter0 (k + 1), norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith),
        hc_norm, mul_one]
    dsimp [Pr] at hk; rw [hnorm] at hk; rw [hc_norm] at hε; linarith
  · intro ε hε hOut
    obtain ⟨k, hk⟩ := hasIterOutput_iff.mp hOut
    rw [isEpsCompatible_iff] at hk
    have hpos_pow : 0 < (1 / 2 : ℝ) ^ k := pow_pos (by norm_num) k
    have hnorm : ‖uncontrolledPnPIter P Ψ x₀ k‖ = 1 + (1 / 2 : ℝ) ^ k := by
      rw [hiter2 k, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), hc_norm, mul_one]
    dsimp [Pr] at hk; rw [hnorm] at hk; rw [hc_norm] at hε; linarith

end UncontrolledPnP

section ControlledPnPStep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normalized PnP perturbation direction `ν = ‖pnpDisp Ψ x‖⁻¹ • pnpDisp Ψ x` (`0` if `Ψ x = x`). -/
noncomputable def pnpDir (Ψ : E → E) (x : E) : E := ‖pnpDisp Ψ x‖⁻¹ • pnpDisp Ψ x

theorem pnpDir_def (Ψ : E → E) (x : E) : pnpDir Ψ x = ‖pnpDisp Ψ x‖⁻¹ • pnpDisp Ψ x := rfl

@[simp]
theorem pnpDir_of_eq {Ψ : E → E} {x : E} (h : Ψ x = x) : pnpDir Ψ x = 0 := by
  rw [pnpDir_def, pnpDisp_def, h, sub_self, norm_zero, inv_zero, zero_smul]

/-- Whenever `Ψ x ≠ x`, `pnpDir Ψ x` has unit norm. -/
theorem norm_pnpDir_eq_one {Ψ : E → E} {x : E} (h : Ψ x ≠ x) : ‖pnpDir Ψ x‖ = 1 := by
  have hne : ‖pnpDisp Ψ x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  rw [pnpDir_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ hne]

/-- `pnpDir Ψ x` always has norm at most `1`. -/
theorem norm_pnpDir_le_one (Ψ : E → E) (x : E) : ‖pnpDir Ψ x‖ ≤ 1 := by
  by_cases h : Ψ x = x
  · rw [pnpDir_of_eq h, norm_zero]; exact zero_le_one
  · exact (norm_pnpDir_eq_one h).le

/-- Unit-sphere completion of `pnpDir Ψ` substituting `u₀` at fixed points `Ψ x = x`. -/
noncomputable def pnpUnitDir (Ψ : E → E) (u₀ x : E) : E := by
  classical exact if Ψ x = x then u₀ else pnpDir Ψ x

theorem pnpUnitDir_def (Ψ : E → E) (u₀ x : E) :
    pnpUnitDir Ψ u₀ x = (by classical exact if Ψ x = x then u₀ else pnpDir Ψ x) := rfl

/-- Given any unit vector `u₀` (`‖u₀‖ = 1`), `pnpUnitDir Ψ u₀ x` has norm `1` for every `x : E`. -/
theorem norm_pnpUnitDir_eq_one {u₀ : E} (hu₀ : ‖u₀‖ = 1) (Ψ : E → E) (x : E) :
    ‖pnpUnitDir Ψ u₀ x‖ = 1 := by
  classical rw [pnpUnitDir_def]; split_ifs with h
  · exact hu₀
  · exact norm_pnpDir_eq_one h

/-- Controlled PnP-sup step size `β_k = min (μ k) ‖pnpDisp Ψ x‖` bounded above by `μ k`. -/
noncomputable def pnpStepSize {F : Type*} [NormedAddCommGroup F] (Ψ : F → F) (μ : ℕ → ℝ) (k : ℕ)
    (x : F) : ℝ := min (μ k) ‖pnpDisp Ψ x‖

theorem pnpStepSize_def {F : Type*} [NormedAddCommGroup F] (Ψ : F → F) (μ : ℕ → ℝ) (k : ℕ)
    (x : F) : pnpStepSize Ψ μ k x = min (μ k) ‖pnpDisp Ψ x‖ := rfl

@[simp, grind =]
theorem pnpStepSize_apply {F : Type*} [NormedAddCommGroup F] (Ψ : F → F) (μ : ℕ → ℝ) (k : ℕ)
    (x : F) : pnpStepSize Ψ μ k x = min (μ k) ‖pnpDisp Ψ x‖ := rfl

/-- When `0 ≤ μ k`, `pnpStepSize Ψ μ k x` is nonnegative. -/
theorem pnpStepSize_nonneg {F : Type*} [NormedAddCommGroup F] {μ : ℕ → ℝ} {k : ℕ} (hμ : 0 ≤ μ k)
    (Ψ : F → F) (x : F) : 0 ≤ pnpStepSize Ψ μ k x := le_min hμ (norm_nonneg _)

/-- `pnpStepSize Ψ μ k x` never exceeds the prescribed bound `μ k`. -/
theorem pnpStepSize_le_bound {F : Type*} [NormedAddCommGroup F] (Ψ : F → F) (μ : ℕ → ℝ) (k : ℕ)
    (x : F) : pnpStepSize Ψ μ k x ≤ μ k := min_le_left _ _

/-- `pnpStepSize Ψ μ k x` never exceeds the raw perturbation norm `‖pnpDisp Ψ x‖`. -/
theorem pnpStepSize_le_norm_pnpDisp {F : Type*} [NormedAddCommGroup F] (Ψ : F → F) (μ : ℕ → ℝ)
    (k : ℕ) (x : F) : pnpStepSize Ψ μ k x ≤ ‖pnpDisp Ψ x‖ := min_le_right _ _

/-- For `0 ≤ μ k`, scaling `pnpUnitDir Ψ u₀ x` by `pnpStepSize` coincides with scaling `pnpDir`. -/
theorem pnpStepSize_smul_pnpUnitDir_eq {μ : ℕ → ℝ} {k : ℕ} (hμ : 0 ≤ μ k) (Ψ : E → E)
    (u₀ x : E) : pnpStepSize Ψ μ k x • pnpUnitDir Ψ u₀ x = pnpStepSize Ψ μ k x • pnpDir Ψ x := by
  classical rw [pnpUnitDir_def]; split_ifs with h
  · have h0 : pnpStepSize Ψ μ k x = 0 := by
      rw [pnpStepSize_def, pnpDisp_def, h, sub_self, norm_zero, min_eq_right hμ]
    rw [h0, zero_smul, zero_smul]
  · rfl

/-- Intermediate perturbed point `x_+^k = x + pnpStepSize Ψ μ k x • pnpDir Ψ x` in PnP-sup. -/
noncomputable def pnpPerturbedPoint (Ψ : E → E) (μ : ℕ → ℝ) (k : ℕ) (x : E) : E :=
  x + pnpStepSize Ψ μ k x • pnpDir Ψ x

theorem pnpPerturbedPoint_def (Ψ : E → E) (μ : ℕ → ℝ) (k : ℕ) (x : E) :
    pnpPerturbedPoint Ψ μ k x = x + pnpStepSize Ψ μ k x • pnpDir Ψ x := rfl

/-- Quotient-scalar representation `x + (β_k / ‖v^k‖) • v^k` of `pnpPerturbedPoint`. -/
theorem pnpPerturbedPoint_eq_add_div_smul (Ψ : E → E) (μ : ℕ → ℝ) (k : ℕ) (x : E) :
    pnpPerturbedPoint Ψ μ k x = x + (pnpStepSize Ψ μ k x / ‖pnpDisp Ψ x‖) • pnpDisp Ψ x := by
  rw [pnpPerturbedPoint_def, pnpDir_def, smul_smul, div_eq_mul_inv]

/-- **Exact pass-through for small perturbations**: if `‖pnpDisp Ψ x‖ ≤ μ k`,
`pnpPerturbedPoint Ψ μ k x = Ψ x`. -/
theorem pnpPerturbedPoint_eq_apply_of_le {Ψ : E → E} {μ : ℕ → ℝ} {k : ℕ} {x : E}
    (h : ‖pnpDisp Ψ x‖ ≤ μ k) : pnpPerturbedPoint Ψ μ k x = Ψ x := by
  rw [pnpPerturbedPoint_def, pnpStepSize_def, min_eq_right h, pnpDir_def,
    norm_smul_inv_norm_smul_eq, pnpDisp_def, add_sub_cancel]

/-- **Radial damping for large perturbations**: if `μ k < ‖pnpDisp Ψ x‖`, the perturbation is
damped by `μ k / ‖pnpDisp Ψ x‖`. -/
theorem pnpPerturbedPoint_eq_damped_of_lt {Ψ : E → E} {μ : ℕ → ℝ} {k : ℕ} {x : E}
    (h : μ k < ‖pnpDisp Ψ x‖) :
    pnpPerturbedPoint Ψ μ k x = x + (μ k / ‖pnpDisp Ψ x‖) • pnpDisp Ψ x := by
  rw [pnpPerturbedPoint_eq_add_div_smul, pnpStepSize_def, min_eq_left h.le]

/-- For `0 ≤ μ k`, `‖pnpPerturbedPoint Ψ μ k x - x‖ = pnpStepSize Ψ μ k x`. -/
theorem norm_pnpPerturbedPoint_sub_eq {μ : ℕ → ℝ} {k : ℕ} (hμ : 0 ≤ μ k) (Ψ : E → E) (x : E) :
    ‖pnpPerturbedPoint Ψ μ k x - x‖ = pnpStepSize Ψ μ k x := by
  rw [pnpPerturbedPoint_def, add_sub_cancel_left]
  by_cases h : Ψ x = x
  · rw [pnpDir_of_eq h, smul_zero, norm_zero, pnpStepSize_def, pnpDisp_def, h, sub_self,
      norm_zero, min_eq_right hμ]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pnpStepSize_nonneg hμ Ψ x),
      norm_pnpDir_eq_one h, mul_one]

/-- For `0 ≤ μ k`, `pnpPerturbedPoint Ψ μ k x` lies on `segment ℝ x (Ψ x)`. -/
theorem pnpPerturbedPoint_mem_segment {μ : ℕ → ℝ} {k : ℕ} (hμ : 0 ≤ μ k) (Ψ : E → E) (x : E) :
    pnpPerturbedPoint Ψ μ k x ∈ segment ℝ x (Ψ x) := by
  by_cases h : Ψ x = x
  · rw [pnpPerturbedPoint_def, pnpDir_of_eq h, smul_zero, add_zero]
    exact left_mem_segment ℝ x (Ψ x)
  · have hpos : 0 < ‖pnpDisp Ψ x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    let t : ℝ := pnpStepSize Ψ μ k x / ‖pnpDisp Ψ x‖
    have ht₀ : 0 ≤ t := div_nonneg (pnpStepSize_nonneg hμ Ψ x) hpos.le
    have ht₁ : t ≤ 1 := (div_le_one hpos).mpr (pnpStepSize_le_norm_pnpDisp Ψ μ k x)
    refine ⟨1 - t, t, sub_nonneg.mpr ht₁, ht₀, sub_add_cancel 1 t, ?_⟩
    rw [pnpPerturbedPoint_eq_add_div_smul, pnpDisp_def]
    change (1 - t) • x + t • Ψ x = x + t • (Ψ x - x)
    rw [sub_smul, one_smul, smul_sub]; abel

end ControlledPnPStep

/-! ### 2. PnP-sup Trajectories, Admissibility, and Main Convergence Theorems -/

section PnPSupConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Controlled PnP-sup iterate sequence `x^0 = x₀`, `x^{k+1} = P (pnpPerturbedPoint Ψ μ k x^k)`. -/
noncomputable def pnpSupIter (P Ψ : E → E) (μ : ℕ → ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => P (pnpPerturbedPoint Ψ μ k (pnpSupIter P Ψ μ x₀ k))

theorem pnpSupIter_def (P Ψ : E → E) (μ : ℕ → ℝ) (x₀ : E) :
    pnpSupIter P Ψ μ x₀ 0 = x₀ ∧
      ∀ k, pnpSupIter P Ψ μ x₀ (k + 1) = P (pnpPerturbedPoint Ψ μ k (pnpSupIter P Ψ μ x₀ k)) :=
  ⟨rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem pnpSupIter_zero (P Ψ : E → E) (μ : ℕ → ℝ) (x₀ : E) : pnpSupIter P Ψ μ x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem pnpSupIter_succ (P Ψ : E → E) (μ : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    pnpSupIter P Ψ μ x₀ (k + 1) = P (pnpPerturbedPoint Ψ μ k (pnpSupIter P Ψ μ x₀ k)) := rfl

/-- Geometric-schedule PnP-sup iterate sequence (`μ k = α * γ ^ k`). -/
noncomputable def pnpSupGeomIter (P Ψ : E → E) (α γ : ℝ) (x₀ : E) : ℕ → E :=
  pnpSupIter P Ψ (fun k ↦ α * γ ^ k) x₀

theorem pnpSupGeomIter_def (P Ψ : E → E) (α γ : ℝ) (x₀ : E) :
    pnpSupGeomIter P Ψ α γ x₀ = pnpSupIter P Ψ (fun k ↦ α * γ ^ k) x₀ := rfl

@[simp, grind =]
theorem pnpSupGeomIter_zero (P Ψ : E → E) (α γ : ℝ) (x₀ : E) :
    pnpSupGeomIter P Ψ α γ x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem pnpSupGeomIter_succ (P Ψ : E → E) (α γ : ℝ) (x₀ : E) (k : ℕ) :
    pnpSupGeomIter P Ψ α γ x₀ (k + 1) =
      P (pnpPerturbedPoint Ψ (fun j ↦ α * γ ^ j) k (pnpSupGeomIter P Ψ α γ x₀ k)) := rfl

/-- Realized step-size sequence `β_k = pnpStepSize Ψ μ k (pnpSupIter P Ψ μ x₀ k)`. -/
noncomputable def pnpTrajBeta (P Ψ : E → E) (μ : ℕ → ℝ) (x₀ : E) (k : ℕ) : ℝ :=
  pnpStepSize Ψ μ k (pnpSupIter P Ψ μ x₀ k)

theorem pnpTrajBeta_def (P Ψ : E → E) (μ : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    pnpTrajBeta P Ψ μ x₀ k = pnpStepSize Ψ μ k (pnpSupIter P Ψ μ x₀ k) := rfl

@[simp, grind =]
theorem pnpTrajBeta_apply (P Ψ : E → E) (μ : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    pnpTrajBeta P Ψ μ x₀ k = pnpStepSize Ψ μ k (pnpSupIter P Ψ μ x₀ k) := rfl

/-- Realized unit/zero direction sequence `ν^k = pnpDir Ψ (pnpSupIter P Ψ μ x₀ k)`. -/
noncomputable def pnpTrajDir (P Ψ : E → E) (μ : ℕ → ℝ) (x₀ : E) (k : ℕ) : E :=
  pnpDir Ψ (pnpSupIter P Ψ μ x₀ k)

theorem pnpTrajDir_def (P Ψ : E → E) (μ : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    pnpTrajDir P Ψ μ x₀ k = pnpDir Ψ (pnpSupIter P Ψ μ x₀ k) := rfl

@[simp, grind =]
theorem pnpTrajDir_apply (P Ψ : E → E) (μ : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    pnpTrajDir P Ψ μ x₀ k = pnpDir Ψ (pnpSupIter P Ψ μ x₀ k) := rfl

/-- **Trajectory bridge**: `pnpSupIter P Ψ μ x₀` equals `perturbedIter P` along
`(pnpTrajBeta P Ψ μ x₀, pnpTrajDir P Ψ μ x₀)`. -/
theorem pnpSupIter_eq_perturbedIter (P Ψ : E → E) (μ : ℕ → ℝ) (x₀ : E) :
    pnpSupIter P Ψ μ x₀ =
      perturbedIter P (pnpTrajBeta P Ψ μ x₀) (pnpTrajDir P Ψ μ x₀) x₀ := by
  funext k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pnpSupIter_succ, perturbedIter_succ, ← ih, pnpPerturbedPoint_def,
      pnpTrajBeta_def, pnpTrajDir_def]

/-- **Admissibility of general PnP-sup**: for nonnegative summable `μ` and any `Ψ : E → E`, the
realized PnP-sup perturbations satisfy `IsAdmissiblePerturbation` and `∑' k, β_k ≤ ∑' k, μ_k`. -/
theorem isAdmissiblePerturbation_pnpSup {μ : ℕ → ℝ} (hμ₀ : ∀ k, 0 ≤ μ k) (hμ : Summable μ)
    (P Ψ : E → E) (x₀ : E) :
    IsAdmissiblePerturbation (pnpTrajBeta P Ψ μ x₀) (pnpTrajDir P Ψ μ x₀) ∧
      ∑' k, pnpTrajBeta P Ψ μ x₀ k ≤ ∑' k, μ k := by
  have hβ₀ : ∀ k, 0 ≤ pnpTrajBeta P Ψ μ x₀ k := fun k ↦
    pnpStepSize_nonneg (hμ₀ k) Ψ (pnpSupIter P Ψ μ x₀ k)
  have hβ_le : ∀ k, pnpTrajBeta P Ψ μ x₀ k ≤ μ k := fun k ↦
    pnpStepSize_le_bound Ψ μ k (pnpSupIter P Ψ μ x₀ k)
  have hβ_sum : Summable (pnpTrajBeta P Ψ μ x₀) := Summable.of_nonneg_of_le hβ₀ hβ_le hμ
  have hν_le : ∀ k, ‖pnpTrajDir P Ψ μ x₀ k‖ ≤ 1 := fun k ↦
    norm_pnpDir_le_one Ψ (pnpSupIter P Ψ μ x₀ k)
  exact ⟨isAdmissiblePerturbation_of_norm_le hβ₀ hβ_sum hν_le, hβ_sum.tsum_le_tsum hβ_le hμ⟩

/-- **Admissibility and sharp geometric series comparison for `pnpSupGeomIter`**: for `0 < α` and
`γ ∈ Set.Ioo 0 1`, `IsAdmissiblePerturbation` holds with `∑' k, β_k ≤ ∑' k, α * γ ^ k = α / (1 - γ)`
and strict inequality iff `∃ k, ‖pnpDisp Ψ (pnpSupGeomIter P Ψ α γ x₀ k)‖ < α * γ ^ k`. -/
theorem isAdmissiblePerturbation_pnpSupGeom {α γ : ℝ} (hα : 0 < α) (hγ : γ ∈ Set.Ioo 0 1)
    (P Ψ : E → E) (x₀ : E) :
    let μ : ℕ → ℝ := fun k ↦ α * γ ^ k
    IsAdmissiblePerturbation (pnpTrajBeta P Ψ μ x₀) (pnpTrajDir P Ψ μ x₀) ∧
      ∑' k, pnpTrajBeta P Ψ μ x₀ k ≤ ∑' k, μ k ∧
      ∑' k, μ k = α / (1 - γ) ∧
      (∑' k, pnpTrajBeta P Ψ μ x₀ k < ∑' k, μ k ↔
        ∃ k, ‖pnpDisp Ψ (pnpSupGeomIter P Ψ α γ x₀ k)‖ < α * γ ^ k) := by
  intro μ
  have hμ₀ : ∀ k, 0 ≤ μ k := fun k ↦ mul_nonneg hα.le (pow_nonneg hγ.1.le k)
  have hμ_sum : Summable μ := (summable_geometric_of_lt_one hγ.1.le hγ.2).mul_left α
  have hμ_tsum : ∑' k, μ k = α / (1 - γ) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hγ.1.le hγ.2, div_eq_mul_inv]
  obtain ⟨hAdm, hle⟩ := isAdmissiblePerturbation_pnpSup hμ₀ hμ_sum P Ψ x₀
  have hβ_sum : Summable (pnpTrajBeta P Ψ μ x₀) := (isAdmissiblePerturbation_iff.mp hAdm).2.1
  have hβ_le : ∀ k, pnpTrajBeta P Ψ μ x₀ k ≤ μ k := fun k ↦
    pnpStepSize_le_bound Ψ μ k (pnpSupIter P Ψ μ x₀ k)
  refine ⟨hAdm, hle, hμ_tsum, ⟨fun hlt ↦ ?_, ?_⟩⟩
  · by_contra! hge
    have heq : pnpTrajBeta P Ψ μ x₀ = μ := funext fun k ↦ by
      rw [pnpTrajBeta_def, pnpStepSize_def, ← pnpSupGeomIter_def]
      exact min_eq_left (hge k)
    rw [heq] at hlt; exact lt_irrefl _ hlt
  · rintro ⟨k₀, hk₀⟩
    have hk₀_lt : pnpTrajBeta P Ψ μ x₀ k₀ < μ k₀ := by
      rw [pnpTrajBeta_def, pnpStepSize_def, ← pnpSupGeomIter_def, min_eq_right hk₀.le]
      exact hk₀
    exact hβ_sum.tsum_lt_tsum hβ_le hk₀_lt hμ_sum

/-- **Sharpness of the geometric series bound**: for a constant-shift operator `Ψ x = x + c` with
`‖c‖ = α > 0` on the strongly perturbation resilient contraction `P x = (1 / 2) • x`, equality
`∑' k, β_k = ∑' k, α * γ ^ k` holds rather than strict inequality. -/
theorem exists_pnpSupGeom_tsum_eq {α γ : ℝ} (hα : 0 < α) (hγ : γ ∈ Set.Ioo 0 1) :
    let P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (1 / 2 : ℝ) • x
    let c : EuclideanSpace ℝ (Fin 2) := α • EuclideanSpace.single 0 1
    let Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x + c
    let μ : ℕ → ℝ := fun k ↦ α * γ ^ k
    IsStronglyPerturbationResilient P (fun x ↦ ‖x‖) ∧
      ∑' k, pnpTrajBeta P Ψ μ 0 k = ∑' k, μ k := by
  intro P c Ψ μ
  obtain ⟨_, _, _, _, hSPR⟩ := exists_perturbationResilient_contraction_fin2
  obtain ⟨-, hle, -, hlt_iff⟩ := isAdmissiblePerturbation_pnpSupGeom hα hγ P Ψ 0
  have hnlt : ¬ ∑' k, pnpTrajBeta P Ψ μ 0 k < ∑' k, μ k := by
    rw [hlt_iff]; push Not; intro k
    have hc : ‖pnpDisp Ψ (pnpSupGeomIter P Ψ α γ 0 k)‖ = α := by
      rw [pnpDisp_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hα,
        (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0, mul_one]
    rw [hc]; exact mul_le_of_le_one_right hα.le (pow_le_one₀ hγ.1.le hγ.2.le)
  exact ⟨hSPR, le_antisymm hle (not_lt.mp hnlt)⟩

/-- **Bounded perturbation resilience convergence for general PnP-sup**. -/
theorem tendsto_pnpSupIter_of_isBoundedPerturbationResilient {P : E → E} {S : Set E}
    (hBPR : IsBoundedPerturbationResilient P S)
    (hBasic : ∀ x₀ : E, ∃ xStar ∈ S, Tendsto (basicIter P x₀) atTop (𝓝 xStar))
    {μ : ℕ → ℝ} (hμ₀ : ∀ k, 0 ≤ μ k) (hμ : Summable μ) (Ψ : E → E) (x₀ : E) :
    ∃ yStar ∈ S, Tendsto (pnpSupIter P Ψ μ x₀) atTop (𝓝 yStar) := by
  rw [pnpSupIter_eq_perturbedIter]
  exact (isBoundedPerturbationResilient_iff.mp hBPR) hBasic _ _
    (isAdmissiblePerturbation_pnpSup hμ₀ hμ P Ψ x₀).1 x₀

/-- **Bounded perturbation resilience convergence for geometric PnP-sup** (`0 < α`). -/
theorem tendsto_pnpSupGeomIter_of_isBoundedPerturbationResilient {P : E → E} {S : Set E}
    (hBPR : IsBoundedPerturbationResilient P S)
    (hBasic : ∀ x₀ : E, ∃ xStar ∈ S, Tendsto (basicIter P x₀) atTop (𝓝 xStar))
    {α γ : ℝ} (hα : 0 < α) (hγ : γ ∈ Set.Ioo 0 1) (Ψ : E → E) (x₀ : E) :
    ∃ yStar ∈ S, Tendsto (pnpSupGeomIter P Ψ α γ x₀) atTop (𝓝 yStar) := by
  rw [pnpSupGeomIter_def]
  exact tendsto_pnpSupIter_of_isBoundedPerturbationResilient hBPR hBasic
    (fun k ↦ mul_nonneg hα.le (pow_nonneg hγ.1.le k))
    ((summable_geometric_of_lt_one hγ.1.le hγ.2).mul_left α) Ψ x₀

/-- **Strong perturbation resilience compatibility for geometric PnP-sup**. -/
theorem hasIterOutput_pnpSupGeomIter_of_isStronglyPerturbationResilient {P : E → E} {Pr : E → ℝ}
    (hSPR : IsStronglyPerturbationResilient P Pr) {ε : ℝ} (hε : 0 < ε)
    (hBasic : ∀ x : E, HasIterOutput (basicIter P x) Pr ε)
    {α γ : ℝ} (hα : 0 < α) (hγ : γ ∈ Set.Ioo 0 1) (Ψ : E → E) (x₀ : E)
    {ε' : ℝ} (hε' : ε < ε') :
    HasIterOutput (pnpSupGeomIter P Ψ α γ x₀) Pr ε' ∧
      (iterOutput (pnpSupGeomIter P Ψ α γ x₀) Pr ε').isSome = true := by
  have hOut : HasIterOutput (pnpSupGeomIter P Ψ α γ x₀) Pr ε' := by
    rw [pnpSupGeomIter_def, pnpSupIter_eq_perturbedIter]
    exact (isStronglyPerturbationResilient_iff.mp hSPR).2 ε hε hBasic _ _
      (isAdmissiblePerturbation_pnpSupGeom hα hγ P Ψ x₀).1 x₀ hε'
  exact ⟨hOut, isSome_iterOutput_iff.mpr hOut⟩

/-- **Strict positive-step termination for `pnpSupGeomIter`**: under
`IsStronglyPerturbationResilient P Pr`, `∃ k, Pr (pnpSupGeomIter P Ψ α γ x₀ (k + 1)) < ε'`. -/
theorem exists_pos_step_lt_pnpSupGeomIter {P : E → E} {Pr : E → ℝ}
    (hSPR : IsStronglyPerturbationResilient P Pr) {ε : ℝ} (hε : 0 < ε)
    (hBasic : ∀ x : E, HasIterOutput (basicIter P x) Pr ε)
    {α γ : ℝ} (hα : 0 < α) (hγ : γ ∈ Set.Ioo 0 1) (Ψ : E → E) (x₀ : E)
    {ε' : ℝ} (hε' : ε < ε') :
    ∃ k : ℕ, Pr (pnpSupGeomIter P Ψ α γ x₀ (k + 1)) < ε' := by
  have hEq : ∀ n, pnpSupGeomIter P Ψ α γ x₀ n =
      perturbedIter P (pnpTrajBeta P Ψ (fun j ↦ α * γ ^ j) x₀)
        (pnpTrajDir P Ψ (fun j ↦ α * γ ^ j) x₀) x₀ n := fun n ↦ by
    rw [pnpSupGeomIter_def, pnpSupIter_eq_perturbedIter]
  obtain ⟨k, hk⟩ := exists_pos_step_lt_of_isStronglyPerturbationResilient hSPR hε hBasic
    (isAdmissiblePerturbation_pnpSupGeom hα hγ P Ψ x₀).1 x₀ hε'
  exact ⟨k, (hEq (k + 1)).symm ▸ hk⟩

/-- **Post-processing non-compatibility vs PnP-sup compatibility**: on `EuclideanSpace ℝ (Fin 2)`,
`P x = (1 / 2) • x` is strongly perturbation resilient with `Pr x = ‖x‖` and produces an
`ε`-compatible output `xOut`, post-processing `Ψ xOut` violates `(2 * ε)`-compatibility, yet
`pnpSupGeomIter P Ψ α γ x₀` reaches `ε'`-compatibility and positive-step termination for every
`ε' > ε`, `0 < α`, and `γ ∈ Set.Ioo 0 1`. -/
theorem exists_postProcessing_violates_compatibility :
    let P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (1 / 2 : ℝ) • x
    let Pr : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖
    IsStronglyPerturbationResilient P Pr ∧
      ∃ (ε : ℝ) (x₀ xOut : EuclideanSpace ℝ (Fin 2))
        (Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        0 < ε ∧
        iterOutput (basicIter P x₀) Pr ε = some xOut ∧
        IsEpsCompatible Pr ε xOut ∧
        ¬ IsEpsCompatible Pr (2 * ε) (Ψ xOut) ∧
        ∀ ⦃α γ ε' : ℝ⦄, 0 < α → γ ∈ Set.Ioo 0 1 → ε < ε' →
          HasIterOutput (pnpSupGeomIter P Ψ α γ x₀) Pr ε' ∧
          ∃ k : ℕ, Pr (pnpSupGeomIter P Ψ α γ x₀ (k + 1)) < ε' := by
  intro P Pr
  obtain ⟨_, _, _, _, hSPR⟩ := exists_perturbationResilient_contraction_fin2
  have hBasic1 : ∀ x : EuclideanSpace ℝ (Fin 2), HasIterOutput (basicIter P x) Pr 1 := fun x ↦ by
    have hiter : basicIter P x = fun k ↦ ((1 / 2 : ℝ) ^ k) • x := by
      funext k
      induction k with
      | zero => simp
      | succ k ih => rw [basicIter_succ, ih]; dsimp [P]; rw [smul_smul, pow_succ']
    have hlim0 : Tendsto (basicIter P x) atTop (𝓝 0) := by
      have hs := (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).smul_const x
      rw [zero_smul] at hs; rwa [hiter]
    have hPrLim : Tendsto (fun k ↦ Pr (basicIter P x k)) atTop (𝓝 (Pr 0)) :=
      lipschitzWith_one_norm.continuous.continuousAt.tendsto.comp hlim0
    have h01 : Pr 0 < 1 := by dsimp [Pr]; rw [norm_zero]; exact zero_lt_one
    obtain ⟨k, hk⟩ := (hPrLim.eventually (Iio_mem_nhds h01)).exists
    exact hasIterOutput_iff.mpr ⟨k, isEpsCompatible_iff.mpr hk.le⟩
  let x₀ : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • EuclideanSpace.single 0 1
  let shift : EuclideanSpace ℝ (Fin 2) := (4 : ℝ) • EuclideanSpace.single 1 1
  let Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x + shift
  have hshift_norm : ‖shift‖ = 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1, mul_one]
  obtain ⟨xOut, hxOut⟩ := Option.isSome_iff_exists.mp (isSome_iterOutput_iff.mpr (hBasic1 x₀))
  have hxCompat : IsEpsCompatible Pr 1 xOut := isEpsCompatible_of_iterOutput_eq_some hxOut
  have hNotCompat : ¬ IsEpsCompatible Pr (2 * 1) (Ψ xOut) := by
    rw [isEpsCompatible_iff]
    have hx_le : ‖xOut‖ ≤ 1 := isEpsCompatible_iff.mp hxCompat
    have htri : ‖shift‖ ≤ ‖Ψ xOut‖ + ‖xOut‖ := by
      have h1 : ‖shift‖ = ‖Ψ xOut - xOut‖ := by dsimp [Ψ]; rw [add_sub_cancel_left]
      rw [h1]; exact norm_sub_le (Ψ xOut) xOut
    dsimp [Pr]; linarith [hshift_norm]
  refine ⟨hSPR, 1, x₀, xOut, Ψ, zero_lt_one, hxOut, hxCompat, hNotCompat, ?_⟩
  intro α γ ε' hα hγ hε'
  exact ⟨(hasIterOutput_pnpSupGeomIter_of_isStronglyPerturbationResilient hSPR zero_lt_one
      hBasic1 hα hγ Ψ x₀ hε').1,
    exists_pos_step_lt_pnpSupGeomIter hSPR zero_lt_one hBasic1 hα hγ Ψ x₀ hε'⟩

end PnPSupConvergence

/-! ### 3. Delayed/Periodic PnP-sup and Hybrid Unrolled Warm-Start Schedules -/

section PeriodicAndHybridPnP

/-- Active-step predicate `(kMin ≤ k) ∧ ((k - kMin) % kStep = 0)` for delayed/periodic PnP-sup. -/
def isPeriodicSupStep (kMin kStep k : ℕ) : Prop := kMin ≤ k ∧ (k - kMin) % kStep = 0

theorem isPeriodicSupStep_def (kMin kStep k : ℕ) :
    isPeriodicSupStep kMin kStep k = (kMin ≤ k ∧ (k - kMin) % kStep = 0) := rfl

@[grind =]
theorem isPeriodicSupStep_iff {kMin kStep k : ℕ} :
    isPeriodicSupStep kMin kStep k ↔ kMin ≤ k ∧ (k - kMin) % kStep = 0 := Iff.rfl

/-- Decidability of `Papers.arxiv_2410_23401.isPeriodicSupStep`. -/
instance instDecidableIsPeriodicSupStep (kMin kStep k : ℕ) :
    Decidable (isPeriodicSupStep kMin kStep k) :=
  inferInstanceAs (Decidable (kMin ≤ k ∧ (k - kMin) % kStep = 0))

@[simp]
theorem isPeriodicSupStep_self (kMin kStep : ℕ) : isPeriodicSupStep kMin kStep kMin :=
  ⟨le_rfl, by simp⟩

/-- Before `kMin`, no iteration index `k < kMin` is an active periodic superiorization step. -/
theorem not_isPeriodicSupStep_of_lt {kMin kStep k : ℕ} (hk : k < kMin) :
    ¬ isPeriodicSupStep kMin kStep k := fun h ↦ not_le_of_gt hk h.1

/-- Cumulative count of active periodic superiorization steps strictly preceding iteration `k`. -/
def periodicSupCount (kMin kStep k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun j ↦ decide (isPeriodicSupStep kMin kStep j))).card

theorem periodicSupCount_def (kMin kStep k : ℕ) :
    periodicSupCount kMin kStep k =
      ((Finset.range k).filter (fun j ↦ decide (isPeriodicSupStep kMin kStep j))).card := rfl

/-- For `k ≤ kMin`, `periodicSupCount kMin kStep k = 0`. -/
@[simp]
theorem periodicSupCount_eq_zero_of_le {kMin kStep k : ℕ} (hk : k ≤ kMin) :
    periodicSupCount kMin kStep k = 0 := by
  rw [periodicSupCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j hj; simp only [decide_eq_true_eq]
  exact not_isPeriodicSupStep_of_lt ((Finset.mem_range.mp hj).trans_le hk)

/-- At the initial activation step `kMin`, zero periodic steps have strictly preceded `kMin`. -/
theorem periodicSupCount_self (kMin kStep : ℕ) : periodicSupCount kMin kStep kMin = 0 :=
  periodicSupCount_eq_zero_of_le le_rfl

/-- Monotonicity of `Papers.arxiv_2410_23401.periodicSupCount` in `k`. -/
theorem periodicSupCount_mono {kMin kStep k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    periodicSupCount kMin kStep k₁ ≤ periodicSupCount kMin kStep k₂ :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

/-- One-step recursion for `Papers.arxiv_2410_23401.periodicSupCount`. -/
theorem periodicSupCount_succ (kMin kStep k : ℕ) :
    periodicSupCount kMin kStep (k + 1) =
      if isPeriodicSupStep kMin kStep k then periodicSupCount kMin kStep k + 1
      else periodicSupCount kMin kStep k := by
  rw [periodicSupCount_def, periodicSupCount_def, Finset.range_add_one, Finset.filter_insert]
  by_cases h : isPeriodicSupStep kMin kStep k
  · have hd : decide (isPeriodicSupStep kMin kStep k) = true := decide_eq_true h
    rw [ite_eq_left h, ite_eq_left hd, Finset.card_insert_of_notMem (by simp)]
  · have hd : ¬ decide (isPeriodicSupStep kMin kStep k) = true := by simp [h]
    rw [ite_eq_right h, ite_eq_right hd]

/-- Whenever `k₁` is an active periodic step and `k₁ < k₂`, `periodicSupCount` strictly grows. -/
theorem periodicSupCount_lt_of_lt {kMin kStep k₁ k₂ : ℕ}
    (h₁ : isPeriodicSupStep kMin kStep k₁) (hlt : k₁ < k₂) :
    periodicSupCount kMin kStep k₁ < periodicSupCount kMin kStep k₂ := by
  have hsucc : periodicSupCount kMin kStep (k₁ + 1) = periodicSupCount kMin kStep k₁ + 1 := by
    rw [periodicSupCount_succ, ite_eq_left h₁]
  calc
    periodicSupCount kMin kStep k₁ < periodicSupCount kMin kStep k₁ + 1 := Nat.lt_succ_self _
    _ = periodicSupCount kMin kStep (k₁ + 1) := hsucc.symm
    _ ≤ periodicSupCount kMin kStep k₂ := periodicSupCount_mono hlt

/-- `periodicSupCount kMin kStep` is injective on active periodic step indices. -/
theorem injOn_periodicSupCount (kMin kStep : ℕ) :
    Set.InjOn (periodicSupCount kMin kStep) {k : ℕ | isPeriodicSupStep kMin kStep k} := by
  intro k₁ hk₁ k₂ hk₂ heq
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd heq (periodicSupCount_lt_of_lt hk₁ hlt).ne
  · rfl
  · exact absurd heq.symm (periodicSupCount_lt_of_lt hk₂ hgt).ne

section NormedPeriodicAndHybrid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Delayed and periodic PnP-sup iterate sequence (`PnP-sup-BM3D` schedule). -/
noncomputable def periodicPnPSupIter (P Ψ : E → E) (α γ : ℝ) (kMin kStep : ℕ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 =>
    if isPeriodicSupStep kMin kStep k then
      P (pnpPerturbedPoint Ψ (fun l ↦ α * γ ^ l) (periodicSupCount kMin kStep k)
        (periodicPnPSupIter P Ψ α γ kMin kStep x₀ k))
    else
      P (periodicPnPSupIter P Ψ α γ kMin kStep x₀ k)

theorem periodicPnPSupIter_def (P Ψ : E → E) (α γ : ℝ) (kMin kStep : ℕ) (x₀ : E) :
    periodicPnPSupIter P Ψ α γ kMin kStep x₀ 0 = x₀ ∧
      ∀ k, periodicPnPSupIter P Ψ α γ kMin kStep x₀ (k + 1) =
        if isPeriodicSupStep kMin kStep k then
          P (pnpPerturbedPoint Ψ (fun l ↦ α * γ ^ l) (periodicSupCount kMin kStep k)
            (periodicPnPSupIter P Ψ α γ kMin kStep x₀ k))
        else
          P (periodicPnPSupIter P Ψ α γ kMin kStep x₀ k) := ⟨rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem periodicPnPSupIter_zero (P Ψ : E → E) (α γ : ℝ) (kMin kStep : ℕ) (x₀ : E) :
    periodicPnPSupIter P Ψ α γ kMin kStep x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem periodicPnPSupIter_succ (P Ψ : E → E) (α γ : ℝ) (kMin kStep : ℕ) (x₀ : E) (k : ℕ) :
    periodicPnPSupIter P Ψ α γ kMin kStep x₀ (k + 1) =
      if isPeriodicSupStep kMin kStep k then
        P (pnpPerturbedPoint Ψ (fun l ↦ α * γ ^ l) (periodicSupCount kMin kStep k)
          (periodicPnPSupIter P Ψ α γ kMin kStep x₀ k))
      else
        P (periodicPnPSupIter P Ψ α γ kMin kStep x₀ k) := rfl

/-- Up to iteration `kMin`, `periodicPnPSupIter` coincides with `basicIter P x₀`. -/
theorem periodicPnPSupIter_eq_basicIter_of_le (P Ψ : E → E) (α γ : ℝ) (kMin kStep : ℕ)
    (x₀ : E) {k : ℕ} (hk : k ≤ kMin) :
    periodicPnPSupIter P Ψ α γ kMin kStep x₀ k = basicIter P x₀ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < kMin := Nat.lt_of_succ_le hk
    rw [periodicPnPSupIter_succ, ite_eq_right (not_isPeriodicSupStep_of_lt hk_lt),
      ih hk_lt.le, basicIter_succ]

/-- **Adaptive initial full-step theorem**: setting `α = ‖pnpDisp Ψ (basicIter P x₀ kMin)‖`
applies an exact undamped denoiser step `P (Ψ (basicIter P x₀ kMin))` at `kMin + 1`. -/
theorem periodicPnPSupIter_adaptive_first_step (P Ψ : E → E) (γ : ℝ) (kMin kStep : ℕ) (x₀ : E) :
    let α := ‖pnpDisp Ψ (basicIter P x₀ kMin)‖
    periodicPnPSupIter P Ψ α γ kMin kStep x₀ (kMin + 1) = P (Ψ (basicIter P x₀ kMin)) := by
  intro α
  rw [periodicPnPSupIter_succ, ite_eq_left (isPeriodicSupStep_self kMin kStep),
    periodicSupCount_self, periodicPnPSupIter_eq_basicIter_of_le P Ψ α γ kMin kStep x₀ le_rfl,
    pnpPerturbedPoint_eq_apply_of_le (by simp [α])]

/-- Realized step-size schedule along `periodicPnPSupIter` (`0` on inactive iterations). -/
noncomputable def periodicPnPTrajBeta (P Ψ : E → E) (α γ : ℝ) (kMin kStep : ℕ) (x₀ : E)
    (k : ℕ) : ℝ :=
  if isPeriodicSupStep kMin kStep k then
    pnpStepSize Ψ (fun l ↦ α * γ ^ l) (periodicSupCount kMin kStep k)
      (periodicPnPSupIter P Ψ α γ kMin kStep x₀ k)
  else 0

theorem periodicPnPTrajBeta_def (P Ψ : E → E) (α γ : ℝ) (kMin kStep : ℕ) (x₀ : E) (k : ℕ) :
    periodicPnPTrajBeta P Ψ α γ kMin kStep x₀ k =
      if isPeriodicSupStep kMin kStep k then
        pnpStepSize Ψ (fun l ↦ α * γ ^ l) (periodicSupCount kMin kStep k)
          (periodicPnPSupIter P Ψ α γ kMin kStep x₀ k)
      else 0 := rfl

/-- Realized direction schedule along `periodicPnPSupIter` (`0` on inactive iterations). -/
noncomputable def periodicPnPTrajDir (P Ψ : E → E) (α γ : ℝ) (kMin kStep : ℕ) (x₀ : E)
    (k : ℕ) : E :=
  if isPeriodicSupStep kMin kStep k then
    pnpDir Ψ (periodicPnPSupIter P Ψ α γ kMin kStep x₀ k)
  else 0

theorem periodicPnPTrajDir_def (P Ψ : E → E) (α γ : ℝ) (kMin kStep : ℕ) (x₀ : E) (k : ℕ) :
    periodicPnPTrajDir P Ψ α γ kMin kStep x₀ k =
      if isPeriodicSupStep kMin kStep k then
        pnpDir Ψ (periodicPnPSupIter P Ψ α γ kMin kStep x₀ k)
      else 0 := rfl

/-- **Trajectory bridge for periodic PnP-sup**. -/
theorem periodicPnPSupIter_eq_perturbedIter (P Ψ : E → E) (α γ : ℝ) (kMin kStep : ℕ) (x₀ : E) :
    periodicPnPSupIter P Ψ α γ kMin kStep x₀ =
      perturbedIter P (periodicPnPTrajBeta P Ψ α γ kMin kStep x₀)
        (periodicPnPTrajDir P Ψ α γ kMin kStep x₀) x₀ := by
  funext k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [periodicPnPSupIter_succ, perturbedIter_succ, ← ih, periodicPnPTrajBeta_def,
      periodicPnPTrajDir_def]
    by_cases h : isPeriodicSupStep kMin kStep k
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, pnpPerturbedPoint_def]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, zero_smul, add_zero]

/-- **Admissibility and geometric bound for periodic PnP-sup** (`0 ≤ α`, `γ ∈ Set.Ioo 0 1`). -/
theorem isAdmissiblePerturbation_periodicPnPSup {α γ : ℝ} (hα : 0 ≤ α) (hγ : γ ∈ Set.Ioo 0 1)
    (P Ψ : E → E) (kMin kStep : ℕ) (x₀ : E) :
    IsAdmissiblePerturbation (periodicPnPTrajBeta P Ψ α γ kMin kStep x₀)
        (periodicPnPTrajDir P Ψ α γ kMin kStep x₀) ∧
      ∑' k, periodicPnPTrajBeta P Ψ α γ kMin kStep x₀ k ≤ α / (1 - γ) := by
  let g : ℕ → ℝ := fun l ↦ α * γ ^ l
  have hg₀ : ∀ l, 0 ≤ g l := fun l ↦ mul_nonneg hα (pow_nonneg hγ.1.le l)
  have hg_sum : Summable g := (summable_geometric_of_lt_one hγ.1.le hγ.2).mul_left α
  have hg_tsum : ∑' l : ℕ, g l = α / (1 - γ) := by
    dsimp [g]; rw [tsum_mul_left, tsum_geometric_of_lt_one hγ.1.le hγ.2, div_eq_mul_inv]
  have hβ₀ : ∀ k, 0 ≤ periodicPnPTrajBeta P Ψ α γ kMin kStep x₀ k := fun k ↦ by
    rw [periodicPnPTrajBeta_def]
    split_ifs
    · exact pnpStepSize_nonneg (μ := g) (hg₀ _) Ψ _
    · exact le_rfl
  have hfin_bound : ∀ s : Finset ℕ,
      ∑ k ∈ s, periodicPnPTrajBeta P Ψ α γ kMin kStep x₀ k ≤ α / (1 - γ) := fun s ↦ by
    let sAct := s.filter (fun k ↦ decide (isPeriodicSupStep kMin kStep k))
    have hsplit : ∑ k ∈ s, periodicPnPTrajBeta P Ψ α γ kMin kStep x₀ k =
        ∑ k ∈ sAct, periodicPnPTrajBeta P Ψ α γ kMin kStep x₀ k := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ s) fun k hks hknot ↦ ?_
      have hnot : ¬ isPeriodicSupStep kMin kStep k := by simpa [sAct, hks] using hknot
      rw [periodicPnPTrajBeta_def, ite_eq_right hnot]
    have hinj : ∀ k₁ ∈ sAct, ∀ k₂ ∈ sAct,
        periodicSupCount kMin kStep k₁ = periodicSupCount kMin kStep k₂ → k₁ = k₂ :=
      fun k₁ hk₁ k₂ hk₂ heq ↦ injOn_periodicSupCount kMin kStep
        (by simpa [sAct] using (Finset.mem_filter.mp hk₁).2)
        (by simpa [sAct] using (Finset.mem_filter.mp hk₂).2) heq
    calc
      ∑ k ∈ s, periodicPnPTrajBeta P Ψ α γ kMin kStep x₀ k
        = ∑ k ∈ sAct, periodicPnPTrajBeta P Ψ α γ kMin kStep x₀ k := hsplit
      _ ≤ ∑ k ∈ sAct, g (periodicSupCount kMin kStep k) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hact : isPeriodicSupStep kMin kStep k := by
          simpa [sAct] using (Finset.mem_filter.mp hk).2
        rw [periodicPnPTrajBeta_def, ite_eq_left hact]
        exact pnpStepSize_le_bound Ψ g _ _
      _ = ∑ l ∈ sAct.image (periodicSupCount kMin kStep), g l :=
        (Finset.sum_image (f := g) hinj).symm
      _ ≤ ∑' l : ℕ, g l := hg_sum.sum_le_tsum _ (fun l _ ↦ hg₀ l)
      _ = α / (1 - γ) := hg_tsum
  have hβ_sum : Summable (periodicPnPTrajBeta P Ψ α γ kMin kStep x₀) :=
    summable_of_sum_le hβ₀ hfin_bound
  have hν_le : ∀ k, ‖periodicPnPTrajDir P Ψ α γ kMin kStep x₀ k‖ ≤ 1 := fun k ↦ by
    rw [periodicPnPTrajDir_def]; split_ifs
    · exact norm_pnpDir_le_one Ψ _
    · rw [norm_zero]; exact zero_le_one
  exact ⟨isAdmissiblePerturbation_of_norm_le hβ₀ hβ_sum hν_le,
    Real.tsum_le_of_sum_le hβ₀ hfin_bound⟩

/-- **Bounded perturbation resilience convergence for periodic PnP-sup**. -/
theorem tendsto_periodicPnPSupIter_of_isBoundedPerturbationResilient {P : E → E} {S : Set E}
    (hBPR : IsBoundedPerturbationResilient P S)
    (hBasic : ∀ x₀ : E, ∃ xStar ∈ S, Tendsto (basicIter P x₀) atTop (𝓝 xStar))
    {α γ : ℝ} (hα : 0 ≤ α) (hγ : γ ∈ Set.Ioo 0 1) (Ψ : E → E) (kMin kStep : ℕ) (x₀ : E) :
    ∃ yStar ∈ S, Tendsto (periodicPnPSupIter P Ψ α γ kMin kStep x₀) atTop (𝓝 yStar) := by
  rw [periodicPnPSupIter_eq_perturbedIter]
  exact (isBoundedPerturbationResilient_iff.mp hBPR) hBasic _ _
    (isAdmissiblePerturbation_periodicPnPSup hα hγ P Ψ kMin kStep x₀).1 x₀

/-- **Strict positive-step termination for periodic PnP-sup**. -/
theorem exists_pos_step_lt_periodicPnPSupIter {P : E → E} {Pr : E → ℝ}
    (hSPR : IsStronglyPerturbationResilient P Pr) {ε : ℝ} (hε : 0 < ε)
    (hBasic : ∀ x : E, HasIterOutput (basicIter P x) Pr ε)
    {α γ : ℝ} (hα : 0 ≤ α) (hγ : γ ∈ Set.Ioo 0 1) (Ψ : E → E) (kMin kStep : ℕ) (x₀ : E)
    {ε' : ℝ} (hε' : ε < ε') :
    ∃ k : ℕ, Pr (periodicPnPSupIter P Ψ α γ kMin kStep x₀ (k + 1)) < ε' := by
  have hEq := congr_fun (periodicPnPSupIter_eq_perturbedIter P Ψ α γ kMin kStep x₀)
  obtain ⟨k, hk⟩ := exists_pos_step_lt_of_isStronglyPerturbationResilient hSPR hε hBasic
    (isAdmissiblePerturbation_periodicPnPSup hα hγ P Ψ kMin kStep x₀).1 x₀ hε'
  exact ⟨k, (hEq (k + 1)).symm ▸ hk⟩

/-- Hybrid unrolled warm-start + PnP-sup iterate sequence (`K₀` unrolled steps then PnP-sup). -/
noncomputable def hybridUnrolledPnPSupIter (P : E → E) {K₀ : ℕ} (unrolled : Fin K₀ → E → E)
    (Ψ : E → E) (α γ : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 =>
    if hk : k < K₀ then
      P (unrolled ⟨k, hk⟩ (hybridUnrolledPnPSupIter P unrolled Ψ α γ x₀ k))
    else
      P (pnpPerturbedPoint Ψ (fun l ↦ α * γ ^ l) (k - K₀)
        (hybridUnrolledPnPSupIter P unrolled Ψ α γ x₀ k))

theorem hybridUnrolledPnPSupIter_def (P : E → E) {K₀ : ℕ} (unrolled : Fin K₀ → E → E)
    (Ψ : E → E) (α γ : ℝ) (x₀ : E) :
    hybridUnrolledPnPSupIter P unrolled Ψ α γ x₀ 0 = x₀ ∧
      ∀ k, hybridUnrolledPnPSupIter P unrolled Ψ α γ x₀ (k + 1) =
        if hk : k < K₀ then
          P (unrolled ⟨k, hk⟩ (hybridUnrolledPnPSupIter P unrolled Ψ α γ x₀ k))
        else
          P (pnpPerturbedPoint Ψ (fun l ↦ α * γ ^ l) (k - K₀)
            (hybridUnrolledPnPSupIter P unrolled Ψ α γ x₀ k)) := ⟨rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem hybridUnrolledPnPSupIter_zero (P : E → E) {K₀ : ℕ} (unrolled : Fin K₀ → E → E)
    (Ψ : E → E) (α γ : ℝ) (x₀ : E) : hybridUnrolledPnPSupIter P unrolled Ψ α γ x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem hybridUnrolledPnPSupIter_succ (P : E → E) {K₀ : ℕ} (unrolled : Fin K₀ → E → E)
    (Ψ : E → E) (α γ : ℝ) (x₀ : E) (k : ℕ) :
    hybridUnrolledPnPSupIter P unrolled Ψ α γ x₀ (k + 1) =
      if hk : k < K₀ then
        P (unrolled ⟨k, hk⟩ (hybridUnrolledPnPSupIter P unrolled Ψ α γ x₀ k))
      else
        P (pnpPerturbedPoint Ψ (fun l ↦ α * γ ^ l) (k - K₀)
          (hybridUnrolledPnPSupIter P unrolled Ψ α γ x₀ k)) := rfl

/-- **Two-stage warm-start equivalence**: from step `K₀` onward, `hybridUnrolledPnPSupIter`
coincides with `pnpSupGeomIter` warm-started at the `K₀`-th unrolled iterate. -/
theorem hybridUnrolledPnPSupIter_add_eq_pnpSupGeomIter (P : E → E) {K₀ : ℕ}
    (unrolled : Fin K₀ → E → E) (Ψ : E → E) (α γ : ℝ) (x₀ : E) (m : ℕ) :
    hybridUnrolledPnPSupIter P unrolled Ψ α γ x₀ (K₀ + m) =
      pnpSupGeomIter P Ψ α γ (hybridUnrolledPnPSupIter P unrolled Ψ α γ x₀ K₀) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hnot : ¬ K₀ + m < K₀ := Nat.not_lt.mpr (Nat.le_add_right K₀ m)
    rw [← Nat.add_assoc, hybridUnrolledPnPSupIter_succ, dite_eq_right hnot,
      Nat.add_sub_cancel_left, ih, pnpSupGeomIter_succ]

/-- Realized step-size schedule for `hybridUnrolledPnPSupIter`. -/
noncomputable def hybridUnrolledTrajBeta (P : E → E) {K₀ : ℕ} (unrolled : Fin K₀ → E → E)
    (Ψ : E → E) (α γ : ℝ) (x₀ : E) (k : ℕ) : ℝ :=
  if hk : k < K₀ then
    ‖pnpDisp (unrolled ⟨k, hk⟩) (hybridUnrolledPnPSupIter P unrolled Ψ α γ x₀ k)‖
  else
    pnpStepSize Ψ (fun l ↦ α * γ ^ l) (k - K₀)
      (hybridUnrolledPnPSupIter P unrolled Ψ α γ x₀ k)

theorem hybridUnrolledTrajBeta_def (P : E → E) {K₀ : ℕ} (unrolled : Fin K₀ → E → E)
    (Ψ : E → E) (α γ : ℝ) (x₀ : E) (k : ℕ) :
    hybridUnrolledTrajBeta P unrolled Ψ α γ x₀ k =
      if hk : k < K₀ then
        ‖pnpDisp (unrolled ⟨k, hk⟩) (hybridUnrolledPnPSupIter P unrolled Ψ α γ x₀ k)‖
      else
        pnpStepSize Ψ (fun l ↦ α * γ ^ l) (k - K₀)
          (hybridUnrolledPnPSupIter P unrolled Ψ α γ x₀ k) := rfl

/-- Realized unit/zero direction schedule for `hybridUnrolledPnPSupIter`. -/
noncomputable def hybridUnrolledTrajDir (P : E → E) {K₀ : ℕ} (unrolled : Fin K₀ → E → E)
    (Ψ : E → E) (α γ : ℝ) (x₀ : E) (k : ℕ) : E :=
  if hk : k < K₀ then
    pnpDir (unrolled ⟨k, hk⟩) (hybridUnrolledPnPSupIter P unrolled Ψ α γ x₀ k)
  else
    pnpDir Ψ (hybridUnrolledPnPSupIter P unrolled Ψ α γ x₀ k)

theorem hybridUnrolledTrajDir_def (P : E → E) {K₀ : ℕ} (unrolled : Fin K₀ → E → E)
    (Ψ : E → E) (α γ : ℝ) (x₀ : E) (k : ℕ) :
    hybridUnrolledTrajDir P unrolled Ψ α γ x₀ k =
      if hk : k < K₀ then
        pnpDir (unrolled ⟨k, hk⟩) (hybridUnrolledPnPSupIter P unrolled Ψ α γ x₀ k)
      else
        pnpDir Ψ (hybridUnrolledPnPSupIter P unrolled Ψ α γ x₀ k) := rfl

/-- **Unified superiorized-trajectory representation** of `hybridUnrolledPnPSupIter`. -/
theorem hybridUnrolledPnPSupIter_eq_perturbedIter (P : E → E) {K₀ : ℕ}
    (unrolled : Fin K₀ → E → E) (Ψ : E → E) (α γ : ℝ) (x₀ : E) :
    hybridUnrolledPnPSupIter P unrolled Ψ α γ x₀ =
      perturbedIter P (hybridUnrolledTrajBeta P unrolled Ψ α γ x₀)
        (hybridUnrolledTrajDir P unrolled Ψ α γ x₀) x₀ := by
  funext k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hybridUnrolledPnPSupIter_succ, perturbedIter_succ, ← ih, hybridUnrolledTrajBeta_def,
      hybridUnrolledTrajDir_def]
    by_cases hk : k < K₀
    · rw [dite_eq_left hk, dite_eq_left hk, dite_eq_left hk, pnpDir_def,
        norm_smul_inv_norm_smul_eq, pnpDisp_def, add_sub_cancel]
    · rw [dite_eq_right hk, dite_eq_right hk, dite_eq_right hk, pnpPerturbedPoint_def]

/-- **Admissibility of hybrid unrolled + PnP-sup schedules** (`0 < α`, `γ ∈ Set.Ioo 0 1`). -/
theorem isAdmissiblePerturbation_hybridUnrolledPnPSup {α γ : ℝ} (hα : 0 < α)
    (hγ : γ ∈ Set.Ioo 0 1) (P : E → E) {K₀ : ℕ} (unrolled : Fin K₀ → E → E)
    (Ψ : E → E) (x₀ : E) :
    IsAdmissiblePerturbation (hybridUnrolledTrajBeta P unrolled Ψ α γ x₀)
      (hybridUnrolledTrajDir P unrolled Ψ α γ x₀) := by
  let g : ℕ → ℝ := fun l ↦ α * γ ^ l
  have hg₀ : ∀ l, 0 ≤ g l := fun l ↦ mul_nonneg hα.le (pow_nonneg hγ.1.le l)
  let βTail : ℕ → ℝ := fun k ↦
    if k < K₀ then 0 else hybridUnrolledTrajBeta P unrolled Ψ α γ x₀ k
  have hβTail₀ : ∀ k, 0 ≤ βTail k := fun k ↦ by
    dsimp [βTail]
    split_ifs with hk
    · exact le_rfl
    · rw [hybridUnrolledTrajBeta_def, dite_eq_right hk]
      exact pnpStepSize_nonneg (μ := g) (hg₀ _) Ψ _
  have hβTail_shift_le : ∀ j : ℕ, βTail (j + K₀) ≤ g j := fun j ↦ by
    have hnot : ¬ j + K₀ < K₀ := Nat.not_lt.mpr (Nat.le_add_left K₀ j)
    dsimp [βTail]
    rw [ite_eq_right hnot, hybridUnrolledTrajBeta_def, dite_eq_right hnot, Nat.add_sub_cancel]
    exact pnpStepSize_le_bound Ψ g j _
  have hβTail_sum : Summable βTail := (summable_nat_add_iff K₀).mp <|
    Summable.of_nonneg_of_le (fun j ↦ hβTail₀ (j + K₀)) hβTail_shift_le
      ((summable_geometric_of_lt_one hγ.1.le hγ.2).mul_left α)
  have hν'_le : ∀ k, ‖hybridUnrolledTrajDir P unrolled Ψ α γ x₀ k‖ ≤ 1 := fun k ↦ by
    rw [hybridUnrolledTrajDir_def]; split_ifs <;> exact norm_pnpDir_le_one _ _
  have hTailAdm : IsAdmissiblePerturbation βTail (hybridUnrolledTrajDir P unrolled Ψ α γ x₀) :=
    isAdmissiblePerturbation_of_norm_le hβTail₀ hβTail_sum hν'_le
  have hβ'₀ : ∀ k, 0 ≤ hybridUnrolledTrajBeta P unrolled Ψ α γ x₀ k := fun k ↦ by
    rw [hybridUnrolledTrajBeta_def]; split_ifs
    · exact norm_nonneg _
    · exact pnpStepSize_nonneg (μ := g) (hg₀ _) Ψ _
  exact hTailAdm.of_cofinite_eq hβ'₀
    (fun k hk ↦ by dsimp [βTail]; rw [ite_eq_right (Nat.not_lt.mpr hk)]) (fun _ _ ↦ rfl)

/-- **Bounded perturbation resilience convergence for hybrid unrolled PnP-sup**. -/
theorem tendsto_hybridUnrolledPnPSupIter_of_isBoundedPerturbationResilient {P : E → E} {S : Set E}
    (hBPR : IsBoundedPerturbationResilient P S)
    (hBasic : ∀ x₀ : E, ∃ xStar ∈ S, Tendsto (basicIter P x₀) atTop (𝓝 xStar))
    {α γ : ℝ} (hα : 0 < α) (hγ : γ ∈ Set.Ioo 0 1) {K₀ : ℕ}
    (unrolled : Fin K₀ → E → E) (Ψ : E → E) (x₀ : E) :
    ∃ yStar ∈ S, Tendsto (hybridUnrolledPnPSupIter P unrolled Ψ α γ x₀) atTop (𝓝 yStar) := by
  rw [hybridUnrolledPnPSupIter_eq_perturbedIter]
  exact (isBoundedPerturbationResilient_iff.mp hBPR) hBasic _ _
    (isAdmissiblePerturbation_hybridUnrolledPnPSup hα hγ P unrolled Ψ x₀) x₀

/-- **Strict positive-step termination for hybrid unrolled PnP-sup**. -/
theorem exists_pos_step_lt_hybridUnrolledPnPSupIter {P : E → E} {Pr : E → ℝ}
    (hSPR : IsStronglyPerturbationResilient P Pr) {ε : ℝ} (hε : 0 < ε)
    (hBasic : ∀ x : E, HasIterOutput (basicIter P x) Pr ε)
    {α γ : ℝ} (hα : 0 < α) (hγ : γ ∈ Set.Ioo 0 1) {K₀ : ℕ}
    (unrolled : Fin K₀ → E → E) (Ψ : E → E) (x₀ : E) {ε' : ℝ} (hε' : ε < ε') :
    ∃ k : ℕ, Pr (hybridUnrolledPnPSupIter P unrolled Ψ α γ x₀ (k + 1)) < ε' := by
  have hEq := congr_fun (hybridUnrolledPnPSupIter_eq_perturbedIter P unrolled Ψ α γ x₀)
  obtain ⟨k, hk⟩ := exists_pos_step_lt_of_isStronglyPerturbationResilient hSPR hε hBasic
    (isAdmissiblePerturbation_hybridUnrolledPnPSup hα hγ P unrolled Ψ x₀) x₀ hε'
  exact ⟨k, (hEq (k + 1)).symm ▸ hk⟩

end NormedPeriodicAndHybrid

end PeriodicAndHybridPnP

/-! ### 4. Residual Neural Network Denoisers and CT Perturbation-Resilience Headlines -/

section ResidualNeuralNetworkDenoiser

/-- Residual denoiser `x ↦ x - R x` subtracting predicted noise/artifacts `R x` from `x`. -/
def residualDenoiser {E : Type*} [Sub E] (R : E → E) (x : E) : E := x - R x

theorem residualDenoiser_def {E : Type*} [Sub E] (R : E → E) (x : E) :
    residualDenoiser R x = x - R x := rfl

/-- The implicit PnP perturbation of `residualDenoiser R` at `x` equals `-R x`. -/
@[grind =]
theorem pnpDisp_residualDenoiser {E : Type*} [AddCommGroup E] (R : E → E) (x : E) :
    pnpDisp (residualDenoiser R) x = -R x := by
  rw [pnpDisp_def, residualDenoiser_def, sub_sub_cancel_left]

/-- Feedforward ReLU ANN residual denoiser
`x ↦ x - net.realizeEuclidVec NeuralNetwork.relu hIn hOut x`. -/
noncomputable def annResidualDenoiser {J : ℕ} (net : NeuralNetwork.ANN)
    (hIn : net.inDim = J) (hOut : net.outDim = J)
    (x : EuclideanSpace ℝ (Fin J)) : EuclideanSpace ℝ (Fin J) :=
  residualDenoiser (net.realizeEuclidVec NeuralNetwork.relu hIn hOut) x

theorem annResidualDenoiser_def {J : ℕ} (net : NeuralNetwork.ANN)
    (hIn : net.inDim = J) (hOut : net.outDim = J) (x : EuclideanSpace ℝ (Fin J)) :
    annResidualDenoiser net hIn hOut x =
      residualDenoiser (net.realizeEuclidVec NeuralNetwork.relu hIn hOut) x := rfl

/-- Implicit PnP perturbation of `annResidualDenoiser` equals minus the ReLU realization. -/
@[grind =]
theorem pnpDisp_annResidualDenoiser {J : ℕ} (net : NeuralNetwork.ANN)
    (hIn : net.inDim = J) (hOut : net.outDim = J) (x : EuclideanSpace ℝ (Fin J)) :
    pnpDisp (annResidualDenoiser net hIn hOut) x =
      -(net.realizeEuclidVec NeuralNetwork.relu hIn hOut x) := by
  rw [funext (annResidualDenoiser_def net hIn hOut), pnpDisp_residualDenoiser]

/-- Every ReLU neural network residual denoiser `annResidualDenoiser` is continuous. -/
theorem continuous_annResidualDenoiser {J : ℕ} (net : NeuralNetwork.ANN)
    (hIn : net.inDim = J) (hOut : net.outDim = J) :
    Continuous (annResidualDenoiser net hIn hOut) := by
  have hfn : annResidualDenoiser net hIn hOut =
      fun x ↦ x - net.realizeEuclidVec NeuralNetwork.relu hIn hOut x := by
    ext x; rw [annResidualDenoiser_def, residualDenoiser_def]
  rw [hfn]
  exact continuous_id.sub (net.continuous_realizeEuclidVec NeuralNetwork.continuous_relu hIn hOut)

end ResidualNeuralNetworkDenoiser

section CTPerturbationResilience

/-- Under `HasPosRowColSums A` and `ω ∈ Set.Icc 0 2`, `sirtStep A b ω` is equivalent-norm
nonexpansive via `diagWeightedDist (colAbsSum A)`. -/
theorem isEquivNormNonexpansive_sirtStep {I J : ℕ} {A : Matrix (Fin I) (Fin J) ℝ}
    (hA : HasPosRowColSums A) (b : EuclideanSpace ℝ (Fin I)) {ω : ℝ} (hω : ω ∈ Set.Icc 0 2) :
    IsEquivNormNonexpansive (sirtStep A b ω) := by
  have hcol : ∀ j : Fin J, 0 < colAbsSum A j := fun j ↦ by
    rw [colAbsSum_def]; exact (hasPosRowColSums_iff.mp hA).2 j
  obtain ⟨c₁, c₂, hc₁, hc₂, hequiv⟩ := exists_equiv_bounds_diagWeightedDist hcol
  rw [isEquivNormNonexpansive_def]
  exact ⟨diagWeightedDist (colAbsSum A), c₁, c₂, hc₁, hc₂, diagWeightedDist_self _,
    diagWeightedDist_comm _, diagWeightedDist_triangle hcol, hequiv,
    diagWeightedDist_sirtStep_le hA b hω⟩

/-- Under `HasPosRowColSums A` and `ω ∈ Set.Ioo 0 2`, `sirtStep A b ω` is boundedly convergent
with respect to `residualProximity A b`. -/
theorem isBoundedlyConvergent_sirtStep {I J : ℕ} {A : Matrix (Fin I) (Fin J) ℝ}
    (hA : HasPosRowColSums A) (b : EuclideanSpace ℝ (Fin I)) {ω : ℝ} (hω : ω ∈ Set.Ioo 0 2) :
    IsBoundedlyConvergent (sirtStep A b ω) (residualProximity A b) := by
  obtain ⟨hconv, B, hB₀, hB⟩ := tendsto_sirtStep_weightedLeastSquares hA b hω
  have hiter : ∀ x₀, basicIter (sirtStep A b ω) x₀ = fun k ↦ (sirtStep A b ω)^[k] x₀ :=
    fun x₀ ↦ funext (basicIter_def (sirtStep A b ω) x₀)
  rw [isBoundedlyConvergent_iff]
  refine ⟨fun x₀ ↦ ?_, B, hB₀, fun x₀ xStar hlim ↦ hB x₀ xStar (hiter x₀ ▸ hlim)⟩
  obtain ⟨xStar, hlim, _⟩ := hconv x₀
  exact ⟨xStar, (hiter x₀).symm ▸ hlim⟩

private lemma isClosed_weightedLeastSquaresMinimizers {I J : ℕ} (A : Matrix (Fin I) (Fin J) ℝ)
    (b : EuclideanSpace ℝ (Fin I)) :
    IsClosed {x : EuclideanSpace ℝ (Fin J) |
      ∀ y, weightedLeastSquaresObj A b x ≤ weightedLeastSquaresObj A b y} := by
  have hproj : ∀ i : Fin I, Continuous (fun y : EuclideanSpace ℝ (Fin I) ↦ y i) :=
    fun i ↦ (EuclideanSpace.proj i).continuous
  have hlin : Continuous (Matrix.toEuclideanLin A) :=
    (Matrix.toEuclideanLin A).continuous_of_finiteDimensional
  have hcont : Continuous (weightedLeastSquaresObj A b) := by
    rw [show weightedLeastSquaresObj A b = fun x ↦
        (1 / 2 : ℝ) * ∑ i : Fin I, (rowAbsSum A i)⁻¹ * (Matrix.toEuclideanLin A x i - b i) ^ 2
      from funext (weightedLeastSquaresObj_def A b)]
    fun_prop
  have hset : {x : EuclideanSpace ℝ (Fin J) |
      ∀ y, weightedLeastSquaresObj A b x ≤ weightedLeastSquaresObj A b y} =
      ⋂ y : EuclideanSpace ℝ (Fin J),
        {x | weightedLeastSquaresObj A b x ≤ weightedLeastSquaresObj A b y} := by ext x; simp
  rw [hset]
  exact isClosed_iInter fun _ ↦ isClosed_le hcont continuous_const

/-- **SIRT bounded perturbation resilience** relative to weighted least-squares minimizers. -/
theorem isBoundedPerturbationResilient_sirtStep {I J : ℕ} {A : Matrix (Fin I) (Fin J) ℝ}
    (hA : HasPosRowColSums A) (b : EuclideanSpace ℝ (Fin I)) {ω : ℝ} (hω : ω ∈ Set.Icc 0 2) :
    IsBoundedPerturbationResilient (sirtStep A b ω)
      {x | ∀ y, weightedLeastSquaresObj A b x ≤ weightedLeastSquaresObj A b y} :=
  isBoundedPerturbationResilient_of_isEquivNormNonexpansive
    (isEquivNormNonexpansive_sirtStep hA b hω) (isClosed_weightedLeastSquaresMinimizers A b)

/-- **SIRT strong perturbation resilience** with respect to `residualProximity A b`. -/
theorem isStronglyPerturbationResilient_sirtStep {I J : ℕ} {A : Matrix (Fin I) (Fin J) ℝ}
    (hA : HasPosRowColSums A) (b : EuclideanSpace ℝ (Fin I)) {ω : ℝ} (hω : ω ∈ Set.Ioo 0 2) :
    IsStronglyPerturbationResilient (sirtStep A b ω) (residualProximity A b) :=
  isStronglyPerturbationResilient_of_isEquivNormNonexpansive
    (isEquivNormNonexpansive_sirtStep hA b ⟨hω.1.le, hω.2.le⟩)
    (isBoundedlyConvergent_sirtStep hA b hω) (uniformContinuous_residualProximity A b)

/-- **Failure of strong perturbation resilience for subset-reweighted multi-subset BI-SART**. -/
theorem not_isStronglyPerturbationResilient_biSartCounterexample :
    ¬ IsStronglyPerturbationResilient
        (biSartUniform biSartCounterexampleMatrix 0 biSartCounterexampleSubsets (19 / 10))
        (residualProximity biSartCounterexampleMatrix 0) := by
  intro hSPR
  obtain ⟨⟨ε, hε, hOut⟩, _⟩ := isStronglyPerturbationResilient_iff.mp hSPR
  obtain ⟨x₀, hx₀⟩ := biSart_counterexample_no_uniform_eps_output ε hε
  obtain ⟨k, hk⟩ := hasIterOutput_iff.mp (hOut x₀)
  rw [isEpsCompatible_iff, basicIter_def] at hk
  exact not_lt_of_ge hk (hx₀ k)

/-- Under `HasPosRowColSums A`, injective subsets, and `ω ∈ Set.Icc 0 2`,
`globalBiSartUniform A b subsets ω` is equivalent-norm nonexpansive. -/
theorem isEquivNormNonexpansive_globalBiSartUniform {I J W m : ℕ} {A : Matrix (Fin I) (Fin J) ℝ}
    (hA : HasPosRowColSums A) (b : EuclideanSpace ℝ (Fin I))
    {subsets : Fin W → Fin m → Fin I} (hsub : ∀ w, Function.Injective (subsets w))
    {ω : ℝ} (hω : ω ∈ Set.Icc 0 2) :
    IsEquivNormNonexpansive (globalBiSartUniform A b subsets ω) := by
  have hcol : ∀ j : Fin J, 0 < colAbsSum A j := fun j ↦ by
    rw [colAbsSum_def]; exact (hasPosRowColSums_iff.mp hA).2 j
  obtain ⟨c₁, c₂, hc₁, hc₂, hequiv⟩ := exists_equiv_bounds_diagWeightedDist hcol
  rw [isEquivNormNonexpansive_def]
  exact ⟨diagWeightedDist (colAbsSum A), c₁, c₂, hc₁, hc₂, diagWeightedDist_self _,
    diagWeightedDist_comm _, diagWeightedDist_triangle hcol, hequiv,
    diagWeightedDist_globalBiSartUniform_le hA b hsub hω⟩

private lemma isClosed_nonnegLinearSolSet {I J : ℕ} (A : Matrix (Fin I) (Fin J) ℝ)
    (b : EuclideanSpace ℝ (Fin I)) :
    IsClosed {x : EuclideanSpace ℝ (Fin J) |
      (∀ j, 0 ≤ x j) ∧ Matrix.toEuclideanLin A x = b} := by
  have h1 : IsClosed {x : EuclideanSpace ℝ (Fin J) | ∀ j, 0 ≤ x j} := by
    have heq : {x : EuclideanSpace ℝ (Fin J) | ∀ j, 0 ≤ x j} =
        ⋂ j : Fin J, {x | 0 ≤ x j} := by ext x; simp
    rw [heq]
    exact isClosed_iInter fun j ↦ isClosed_le continuous_const (EuclideanSpace.proj j).continuous
  exact h1.inter (isClosed_eq (Matrix.toEuclideanLin A).continuous_of_finiteDimensional
    continuous_const)

/-- **Global-weight BI-SART bounded perturbation resilience** on the nonnegative solution set. -/
theorem isBoundedPerturbationResilient_globalBiSartUniform {I J W m : ℕ}
    {A : Matrix (Fin I) (Fin J) ℝ} (hA : HasPosRowColSums A) (b : EuclideanSpace ℝ (Fin I))
    {subsets : Fin W → Fin m → Fin I} (hsub : ∀ w, Function.Injective (subsets w))
    {ω : ℝ} (hω : ω ∈ Set.Icc 0 2) :
    IsBoundedPerturbationResilient (globalBiSartUniform A b subsets ω)
      {x | (∀ j, 0 ≤ x j) ∧ Matrix.toEuclideanLin A x = b} :=
  isBoundedPerturbationResilient_of_isEquivNormNonexpansive
    (isEquivNormNonexpansive_globalBiSartUniform hA b hsub hω) (isClosed_nonnegLinearSolSet A b)

/-- **Global-weight BI-SART strong perturbation resilience** on consistent nonnegative CT
systems. -/
theorem isStronglyPerturbationResilient_globalBiSartUniform {I J W m : ℕ}
    {A : Matrix (Fin I) (Fin J) ℝ} (hA : HasPosRowColSums A) (b : EuclideanSpace ℝ (Fin I))
    {subsets : Fin W → Fin m → Fin I} (hsub : ∀ w, Function.Injective (subsets w))
    (hcov : ∀ i : Fin I, ∃ w r, subsets w r = i) {ω : ℝ} (hω : ω ∈ Set.Ioo 0 2)
    (hcons : {x : EuclideanSpace ℝ (Fin J) |
      (∀ j, 0 ≤ x j) ∧ Matrix.toEuclideanLin A x = b}.Nonempty) :
    IsStronglyPerturbationResilient (globalBiSartUniform A b subsets ω)
      (residualProximity A b) := by
  have hconv := tendsto_globalBiSartUniform_consistent hA b hsub hcov hω hcons
  have hiter : ∀ x₀, basicIter (globalBiSartUniform A b subsets ω) x₀ =
      fun k ↦ (globalBiSartUniform A b subsets ω)^[k] x₀ :=
    fun x₀ ↦ funext (basicIter_def (globalBiSartUniform A b subsets ω) x₀)
  have hBC : IsBoundedlyConvergent (globalBiSartUniform A b subsets ω) (residualProximity A b) := by
    rw [isBoundedlyConvergent_iff]
    refine ⟨fun x₀ ↦ ?_, 0, le_rfl, fun x₀ xStar hlim ↦ ?_⟩
    · obtain ⟨xStar, hlim, _⟩ := hconv x₀
      exact ⟨xStar, (hiter x₀).symm ▸ hlim⟩
    · obtain ⟨xStar', hlim', _, hsol'⟩ := hconv x₀
      have hlim_eq : Tendsto (fun k ↦ (globalBiSartUniform A b subsets ω)^[k] x₀)
          atTop (𝓝 xStar) := (hiter x₀) ▸ hlim
      rw [tendsto_nhds_unique hlim_eq hlim', residualProximity_eq_zero_iff.mpr hsol']
  exact isStronglyPerturbationResilient_of_isEquivNormNonexpansive
    (isEquivNormNonexpansive_globalBiSartUniform hA b hsub ⟨hω.1.le, hω.2.le⟩)
    hBC (uniformContinuous_residualProximity A b)

end CTPerturbationResilience

/-! ### 5. End-to-End CT PnP-sup Headlines and Intended-Domain Non-Vacuity Witness -/

section CTHeadlinesAndWitness

private lemma hasIterOutput_basicIter_sirtStep_of_minimizer_lt {I J : ℕ}
    {A : Matrix (Fin I) (Fin J) ℝ} (hA : HasPosRowColSums A) (b : EuclideanSpace ℝ (Fin I))
    {ω : ℝ} (hω : ω ∈ Set.Ioo 0 2) {xStar : EuclideanSpace ℝ (Fin J)}
    (hxMin : ∀ y, weightedLeastSquaresObj A b xStar ≤ weightedLeastSquaresObj A b y)
    {ε : ℝ} (hε : residualProximity A b xStar < ε) (x : EuclideanSpace ℝ (Fin J)) :
    HasIterOutput (basicIter (sirtStep A b ω) x) (residualProximity A b) ε := by
  obtain ⟨xStar_x, hlim_x, hxMin_x⟩ := (tendsto_sirtStep_weightedLeastSquares hA b hω).1 x
  have hres_eq : residualProximity A b xStar_x = residualProximity A b xStar := by
    rw [residualProximity_def, residualProximity_def,
      toEuclideanLin_eq_of_weightedLeastSquares_minimizer hA hxMin_x hxMin]
  have hlt : residualProximity A b xStar_x < ε := hres_eq ▸ hε
  have hlim_basic : Tendsto (basicIter (sirtStep A b ω) x) atTop (𝓝 xStar_x) :=
    (funext (basicIter_def (sirtStep A b ω) x)).symm ▸ hlim_x
  have hPr_lim : Tendsto (fun k ↦ residualProximity A b (basicIter (sirtStep A b ω) x k))
      atTop (𝓝 (residualProximity A b xStar_x)) :=
    (uniformContinuous_residualProximity A b).continuous.continuousAt.tendsto.comp hlim_basic
  obtain ⟨k, hk⟩ := (hPr_lim.eventually (Iio_mem_nhds hlt)).exists
  exact hasIterOutput_iff.mpr ⟨k, isEpsCompatible_iff.mpr hk.le⟩

/-- **End-to-end SIRT PnP-sup convergence and finite termination** for arbitrary denoiser `Ψ`. -/
theorem tendsto_and_terminates_sirt_pnpSup {I J : ℕ} {A : Matrix (Fin I) (Fin J) ℝ}
    (hA : HasPosRowColSums A) (b : EuclideanSpace ℝ (Fin I)) {ω : ℝ} (hω : ω ∈ Set.Ioo 0 2)
    {α γ : ℝ} (hα : 0 < α) (hγ : γ ∈ Set.Ioo 0 1)
    (Ψ : EuclideanSpace ℝ (Fin J) → EuclideanSpace ℝ (Fin J))
    (x₀ : EuclideanSpace ℝ (Fin J)) :
    (∃ yStar : EuclideanSpace ℝ (Fin J),
      Tendsto (pnpSupGeomIter (sirtStep A b ω) Ψ α γ x₀) atTop (𝓝 yStar) ∧
      ∀ y, weightedLeastSquaresObj A b yStar ≤ weightedLeastSquaresObj A b y) ∧
    (∀ ⦃ε' : ℝ⦄,
      (∃ xStar : EuclideanSpace ℝ (Fin J),
        (∀ y, weightedLeastSquaresObj A b xStar ≤ weightedLeastSquaresObj A b y) ∧
        residualProximity A b xStar < ε') →
      ∃ k : ℕ,
        residualProximity A b (pnpSupGeomIter (sirtStep A b ω) Ψ α γ x₀ (k + 1)) < ε') := by
  have hBasicConv : ∀ u : EuclideanSpace ℝ (Fin J),
      ∃ xStar ∈ {x | ∀ y, weightedLeastSquaresObj A b x ≤ weightedLeastSquaresObj A b y},
        Tendsto (basicIter (sirtStep A b ω) u) atTop (𝓝 xStar) := fun u ↦ by
    obtain ⟨xStar, hlim, hmin⟩ := (tendsto_sirtStep_weightedLeastSquares hA b hω).1 u
    exact ⟨xStar, hmin, (funext (basicIter_def (sirtStep A b ω) u)).symm ▸ hlim⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨yStar, hyMin, hyLim⟩ := tendsto_pnpSupGeomIter_of_isBoundedPerturbationResilient
      (isBoundedPerturbationResilient_sirtStep hA b ⟨hω.1.le, hω.2.le⟩) hBasicConv hα hγ Ψ x₀
    exact ⟨yStar, hyLim, hyMin⟩
  · rintro ε' ⟨xStar, hxMin, hxLt⟩
    have hnn : 0 ≤ residualProximity A b xStar := residualProximity_nonneg A b xStar
    have hε_pos : 0 < (residualProximity A b xStar + ε') / 2 := by linarith
    have hx_lt_ε : residualProximity A b xStar < (residualProximity A b xStar + ε') / 2 := by
      linarith
    have hε_lt_ε' : (residualProximity A b xStar + ε') / 2 < ε' := by linarith
    exact exists_pos_step_lt_pnpSupGeomIter (isStronglyPerturbationResilient_sirtStep hA b hω)
      hε_pos (hasIterOutput_basicIter_sirtStep_of_minimizer_lt hA b hω hxMin hx_lt_ε)
      hα hγ Ψ x₀ hε_lt_ε'

/-- **End-to-end SIRT + ReLU neural network PnP-sup (`PnP-sup-NN`)**. -/
theorem tendsto_and_terminates_sirt_annPnPSup {I J : ℕ} {A : Matrix (Fin I) (Fin J) ℝ}
    (hA : HasPosRowColSums A) (b : EuclideanSpace ℝ (Fin I)) {ω : ℝ} (hω : ω ∈ Set.Ioo 0 2)
    {α γ : ℝ} (hα : 0 < α) (hγ : γ ∈ Set.Ioo 0 1)
    (net : NeuralNetwork.ANN) (hIn : net.inDim = J) (hOut : net.outDim = J)
    (x₀ : EuclideanSpace ℝ (Fin J)) :
    (∃ yStar : EuclideanSpace ℝ (Fin J),
      Tendsto (pnpSupGeomIter (sirtStep A b ω) (annResidualDenoiser net hIn hOut) α γ x₀)
        atTop (𝓝 yStar) ∧
      ∀ y, weightedLeastSquaresObj A b yStar ≤ weightedLeastSquaresObj A b y) ∧
    (∀ ⦃ε' : ℝ⦄,
      (∃ xStar : EuclideanSpace ℝ (Fin J),
        (∀ y, weightedLeastSquaresObj A b xStar ≤ weightedLeastSquaresObj A b y) ∧
        residualProximity A b xStar < ε') →
      ∃ k : ℕ,
        residualProximity A b
          (pnpSupGeomIter (sirtStep A b ω) (annResidualDenoiser net hIn hOut) α γ x₀ (k + 1)) <
            ε') :=
  tendsto_and_terminates_sirt_pnpSup hA b hω hα hγ (annResidualDenoiser net hIn hOut) x₀

/-- **End-to-end SIRT delayed/periodic PnP-sup (`PnP-sup-BM3D`)** (`0 ≤ α`, `γ ∈ Set.Ioo 0 1`). -/
theorem tendsto_and_terminates_sirt_periodicPnPSup {I J : ℕ} {A : Matrix (Fin I) (Fin J) ℝ}
    (hA : HasPosRowColSums A) (b : EuclideanSpace ℝ (Fin I)) {ω : ℝ} (hω : ω ∈ Set.Ioo 0 2)
    {α γ : ℝ} (hα : 0 ≤ α) (hγ : γ ∈ Set.Ioo 0 1)
    (Ψ : EuclideanSpace ℝ (Fin J) → EuclideanSpace ℝ (Fin J)) (kMin kStep : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin J)) :
    (∃ yStar : EuclideanSpace ℝ (Fin J),
      Tendsto (periodicPnPSupIter (sirtStep A b ω) Ψ α γ kMin kStep x₀) atTop (𝓝 yStar) ∧
      ∀ y, weightedLeastSquaresObj A b yStar ≤ weightedLeastSquaresObj A b y) ∧
    (∀ ⦃ε' : ℝ⦄,
      (∃ xStar : EuclideanSpace ℝ (Fin J),
        (∀ y, weightedLeastSquaresObj A b xStar ≤ weightedLeastSquaresObj A b y) ∧
        residualProximity A b xStar < ε') →
      ∃ k : ℕ,
        residualProximity A b
          (periodicPnPSupIter (sirtStep A b ω) Ψ α γ kMin kStep x₀ (k + 1)) < ε') := by
  have hBasicConv : ∀ u : EuclideanSpace ℝ (Fin J),
      ∃ xStar ∈ {x | ∀ y, weightedLeastSquaresObj A b x ≤ weightedLeastSquaresObj A b y},
        Tendsto (basicIter (sirtStep A b ω) u) atTop (𝓝 xStar) := fun u ↦ by
    obtain ⟨xStar, hlim, hmin⟩ := (tendsto_sirtStep_weightedLeastSquares hA b hω).1 u
    exact ⟨xStar, hmin, (funext (basicIter_def (sirtStep A b ω) u)).symm ▸ hlim⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨yStar, hyMin, hyLim⟩ := tendsto_periodicPnPSupIter_of_isBoundedPerturbationResilient
      (isBoundedPerturbationResilient_sirtStep hA b ⟨hω.1.le, hω.2.le⟩) hBasicConv
      hα hγ Ψ kMin kStep x₀
    exact ⟨yStar, hyLim, hyMin⟩
  · rintro ε' ⟨xStar, hxMin, hxLt⟩
    have hnn : 0 ≤ residualProximity A b xStar := residualProximity_nonneg A b xStar
    have hε_pos : 0 < (residualProximity A b xStar + ε') / 2 := by linarith
    have hx_lt_ε : residualProximity A b xStar < (residualProximity A b xStar + ε') / 2 := by
      linarith
    have hε_lt_ε' : (residualProximity A b xStar + ε') / 2 < ε' := by linarith
    exact exists_pos_step_lt_periodicPnPSupIter (isStronglyPerturbationResilient_sirtStep hA b hω)
      hε_pos (hasIterOutput_basicIter_sirtStep_of_minimizer_lt hA b hω hxMin hx_lt_ε)
      hα hγ Ψ kMin kStep x₀ hε_lt_ε'

/-- **End-to-end global-weight BI-SART PnP-sup convergence and finite termination**. -/
theorem tendsto_and_terminates_globalBiSart_pnpSup {I J W m : ℕ} {A : Matrix (Fin I) (Fin J) ℝ}
    (hA : HasPosRowColSums A) (b : EuclideanSpace ℝ (Fin I))
    {subsets : Fin W → Fin m → Fin I} (hsub : ∀ w, Function.Injective (subsets w))
    (hcov : ∀ i : Fin I, ∃ w r, subsets w r = i) {ω : ℝ} (hω : ω ∈ Set.Ioo 0 2)
    (hcons : {x : EuclideanSpace ℝ (Fin J) |
      (∀ j, 0 ≤ x j) ∧ Matrix.toEuclideanLin A x = b}.Nonempty)
    {α γ : ℝ} (hα : 0 < α) (hγ : γ ∈ Set.Ioo 0 1)
    (Ψ : EuclideanSpace ℝ (Fin J) → EuclideanSpace ℝ (Fin J))
    (x₀ : EuclideanSpace ℝ (Fin J)) :
    (∃ yStar : EuclideanSpace ℝ (Fin J),
      Tendsto (pnpSupGeomIter (globalBiSartUniform A b subsets ω) Ψ α γ x₀) atTop (𝓝 yStar) ∧
      (∀ j, 0 ≤ yStar j) ∧ Matrix.toEuclideanLin A yStar = b) ∧
    (∀ ⦃ε' : ℝ⦄, 0 < ε' →
      ∃ k : ℕ,
        residualProximity A b
          (pnpSupGeomIter (globalBiSartUniform A b subsets ω) Ψ α γ x₀ (k + 1)) < ε') := by
  have hconv := tendsto_globalBiSartUniform_consistent hA b hsub hcov hω hcons
  have hBasicConv : ∀ u : EuclideanSpace ℝ (Fin J),
      ∃ xStar ∈ {x | (∀ j, 0 ≤ x j) ∧ Matrix.toEuclideanLin A x = b},
        Tendsto (basicIter (globalBiSartUniform A b subsets ω) u) atTop (𝓝 xStar) := fun u ↦ by
    obtain ⟨xStar, hlim, hnn, hsol⟩ := hconv u
    exact ⟨xStar, ⟨hnn, hsol⟩,
      (funext (basicIter_def (globalBiSartUniform A b subsets ω) u)).symm ▸ hlim⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨yStar, ⟨hy_nn, hy_sol⟩, hy_lim⟩ :=
      tendsto_pnpSupGeomIter_of_isBoundedPerturbationResilient
        (isBoundedPerturbationResilient_globalBiSartUniform hA b hsub ⟨hω.1.le, hω.2.le⟩)
        hBasicConv hα hγ Ψ x₀
    exact ⟨yStar, hy_lim, hy_nn, hy_sol⟩
  · intro ε' hε'
    have hε_pos : 0 < ε' / 2 := half_pos hε'
    have hBasicOut : ∀ x : EuclideanSpace ℝ (Fin J),
        HasIterOutput (basicIter (globalBiSartUniform A b subsets ω) x)
          (residualProximity A b) (ε' / 2) := fun x ↦ by
      obtain ⟨xStar, ⟨_, hsol⟩, hlim⟩ := hBasicConv x
      have hlt : residualProximity A b xStar < ε' / 2 :=
        (residualProximity_eq_zero_iff.mpr hsol) ▸ hε_pos
      have hPr_lim : Tendsto
          (fun k ↦ residualProximity A b (basicIter (globalBiSartUniform A b subsets ω) x k))
          atTop (𝓝 (residualProximity A b xStar)) :=
        (uniformContinuous_residualProximity A b).continuous.continuousAt.tendsto.comp hlim
      obtain ⟨k, hk⟩ := (hPr_lim.eventually (Iio_mem_nhds hlt)).exists
      exact hasIterOutput_iff.mpr ⟨k, isEpsCompatible_iff.mpr hk.le⟩
    exact exists_pos_step_lt_pnpSupGeomIter
      (isStronglyPerturbationResilient_globalBiSartUniform hA b hsub hcov hω hcons)
      hε_pos hBasicOut hα hγ Ψ x₀ (half_lt_self hε')

/-- Concrete $2 \times 2$-pixel (`J = 4`) CT projection matrix with `I = 4` horizontal and vertical
ray integrals across the two rows and two columns of the pixel grid. -/
def ct2x2SystemMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 | 0, 1 | 1, 2 | 1, 3 | 2, 0 | 2, 2 | 3, 1 | 3, 3 => 1
    | _, _ => 0

/-- Partition of the `4` CT rays of `ct2x2SystemMatrix` into `W = 2` ordered subsets of `m = 2`
parallel views each (horizontal `{0, 1}` and vertical `{2, 3}`). -/
def ct2x2Subsets : Fin 2 → Fin 2 → Fin 4 :=
  fun w r ↦ ⟨2 * w.val + r.val, by omega⟩

/-- **Joint intended-domain non-vacuity witness**: on the non-degenerate $2 \times 2$ pixel CT
geometry (`ct2x2SystemMatrix`, `ct2x2Subsets`) with strictly positive non-constant phantom
`xTrue = (1, 2, 3, 4)`, consistent sinogram `b = A xTrue`, depth-2 positive-width ReLU network
`net = NeuralNetwork.ANN.idRelu 4`, and smoothed 2D total variation (`ϵ = 10⁻⁶`), all hypotheses
and end-to-end PnP-sup convergence and termination guarantees hold simultaneously. -/
theorem exists_nondegenerate_ct_pnpSup_witness :
    let A := ct2x2SystemMatrix
    let subsets := ct2x2Subsets
    let xTrue : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 2, 3, 4]
    let b : EuclideanSpace ℝ (Fin 4) := Matrix.toEuclideanLin A xTrue
    let net : NeuralNetwork.ANN := NeuralNetwork.ANN.idRelu 4
    let hIn : net.inDim = 4 := NeuralNetwork.ANN.inDim_idRelu 4
    let hOut : net.outDim = 4 := NeuralNetwork.ANN.outDim_idRelu 4
    let Ψ := annResidualDenoiser net hIn hOut
    HasPosRowColSums A ∧
      (∀ w, Function.Injective (subsets w)) ∧
      (∀ i : Fin 4, ∃ w r, subsets w r = i) ∧
      (∀ j : Fin 4, 0 < xTrue j) ∧
      xTrue 0 ≠ xTrue 1 ∧
      {x : EuclideanSpace ℝ (Fin 4) |
        (∀ j, 0 ≤ x j) ∧ Matrix.toEuclideanLin A x = b}.Nonempty ∧
      net.HasPosDims ∧
      2 ≤ net.length ∧
      ContDiff ℝ (⊤ : WithTop ℕ∞) (smoothedTVEuclid (M := 1) (N := 1) (1e-6 : ℝ)) ∧
      ConvexOn ℝ Set.univ (smoothedTVEuclid (M := 1) (N := 1) (1e-6 : ℝ)) ∧
      (∃ yStar : EuclideanSpace ℝ (Fin 4),
        Tendsto (pnpSupGeomIter (sirtStep A b 1) Ψ 1 (95 / 100) 0) atTop (𝓝 yStar) ∧
        ∀ y, weightedLeastSquaresObj A b yStar ≤ weightedLeastSquaresObj A b y) ∧
      (∃ zStar : EuclideanSpace ℝ (Fin 4),
        Tendsto (pnpSupGeomIter (globalBiSartUniform A b subsets 1) Ψ 1 (95 / 100) 0)
          atTop (𝓝 zStar) ∧
        (∀ j, 0 ≤ zStar j) ∧ Matrix.toEuclideanLin A zStar = b) ∧
      (∀ ⦃ε' : ℝ⦄, 0 < ε' →
        (∃ k₁ : ℕ, residualProximity A b
          (pnpSupGeomIter (sirtStep A b 1) Ψ 1 (95 / 100) 0 (k₁ + 1)) < ε') ∧
        (∃ k₂ : ℕ, residualProximity A b
          (pnpSupGeomIter (globalBiSartUniform A b subsets 1) Ψ 1 (95 / 100) 0 (k₂ + 1)) <
            ε')) := by
  intro A subsets xTrue b net hIn hOut Ψ
  have hA : HasPosRowColSums A := by
    rw [hasPosRowColSums_iff]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> simp only [Fin.sum_univ_four, A, ct2x2SystemMatrix, Matrix.of_apply] <;>
        norm_num
    · fin_cases j <;> simp only [Fin.sum_univ_four, A, ct2x2SystemMatrix, Matrix.of_apply] <;>
        norm_num
  have hsub : ∀ w, Function.Injective (subsets w) := fun w r₁ r₂ heq ↦ by
    have hval := congrArg Fin.val heq; dsimp [subsets, ct2x2Subsets] at hval
    exact Fin.ext (by omega)
  have hcov : ∀ i : Fin 4, ∃ w r, subsets w r = i := fun i ↦
    ⟨⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩,
      Fin.ext (by dsimp [subsets, ct2x2Subsets]; omega)⟩
  have hxTrue_pos : ∀ j : Fin 4, 0 < xTrue j := fun j ↦ by fin_cases j <;> simp [xTrue]
  have hxTrue_nonconst : xTrue 0 ≠ xTrue 1 := by simp [xTrue]
  have hcons : {x : EuclideanSpace ℝ (Fin 4) |
      (∀ j, 0 ≤ x j) ∧ Matrix.toEuclideanLin A x = b}.Nonempty :=
    ⟨xTrue, fun j ↦ (hxTrue_pos j).le, rfl⟩
  have hnet_pos : net.HasPosDims := NeuralNetwork.ANN.hasPosDims_idRelu (by decide : 0 < 4)
  have hnet_len : 2 ≤ net.length := by
    rw [show net.length = 2 from NeuralNetwork.ANN.length_idRelu 4]
  have hω : (1 : ℝ) ∈ Set.Ioo 0 2 := ⟨by norm_num, by norm_num⟩
  have hγ : (95 / 100 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hSirtConv, hSirtTerm⟩ :=
    tendsto_and_terminates_sirt_annPnPSup hA b hω zero_lt_one hγ net hIn hOut 0
  obtain ⟨hBiSartConv, hBiSartTerm⟩ :=
    tendsto_and_terminates_globalBiSart_pnpSup hA b hsub hcov hω hcons zero_lt_one hγ Ψ 0
  have hxTrue_min : ∀ y, weightedLeastSquaresObj A b xTrue ≤ weightedLeastSquaresObj A b y :=
    fun y ↦ by
      have h0 : weightedLeastSquaresObj A b xTrue = 0 := by
        rw [weightedLeastSquaresObj_def]; have hres0 : Matrix.toEuclideanLin A xTrue = b := rfl
        simp [hres0]
      rw [h0]; exact weightedLeastSquaresObj_nonneg hA b y
  have hxTrue_res0 : residualProximity A b xTrue = 0 := residualProximity_eq_zero_iff.mpr rfl
  refine ⟨hA, hsub, hcov, hxTrue_pos, hxTrue_nonconst, hcons, hnet_pos, hnet_len,
    contDiff_smoothedTVEuclid (by norm_num), convexOn_smoothedTVEuclid _,
    hSirtConv, hBiSartConv, fun _ hε' ↦
      ⟨hSirtTerm ⟨xTrue, hxTrue_min, hxTrue_res0 ▸ hε'⟩, hBiSartTerm hε'⟩⟩

end CTHeadlinesAndWitness

end Papers.arxiv_2410_23401
