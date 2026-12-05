module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Guigues, Jiaming Liang, Renato D.
   C. Monteiro, "Universal subgradient and proximal bundle methods for convex and strongly
   convex hybrid composite optimization", arXiv:2407.10073 (v4),
   https://arxiv.org/abs/2407.10073. Original paper copyright (c) 2024-2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10073.BundleCycle
public import Papers.arxiv_2407_10073.CompositeSubgradient

/-!
# U-PB Outer Execution, FSCO Reduction, and Primal Iteration Complexity

Outer-level analysis of the Universal Proximal Bundle (`U-PB`) method on
`EuclideanSpace ℝ (Fin n)`, connecting the inner-cycle theory of
`Papers.arxiv_2407_10073.BundleCycle` with the `FSCO` complexity framework and `U-CS`:

1. **Inner-cycle proximal-gap certificate and `FSCO` step bridge**: proximal subproblem optimality
   gap bound at `yIter` (`IsUPBCycle.prox_gap_yIter`, `IsUPBCycle.prox_gap_yIter_of_tGap_le`) and
   reduction of any serious inner step (`tGap ≤ (1 - χ) * εBar / 2`) to `IsFSCOStep` /
   `IsBlackBoxOutput` (`IsUPBCycle.isFSCOStep_of_tGap_le`).
2. **Single-cut specialization (`NBar = 1`) and `U-CS` embedding**: exact identity between `tGap 0`
   on a linearization model and the `U-CS` Step-2 line-search residual
   (`tGap_zero_eq_of_linearization`, `tGap_zero_le_iff_ucsStepAccepted`), embedding every
   `IsUCSExecution` as an `IsUPBExecution` with `NBar = 1` (`IsUCSExecution.isUPBExecution`).
3. **Scalar complexity parameters**: `upbU`, `upbLamLowerBound`, reciprocal step-size inequality
   `(NBar : ℝ) * εBar / upbU ≤ upbLamLowerBound`, and `upbComplexityBound` with regime expansions.
4. **Outer `U-PB` execution guarantees**: constant stepsize and absence of reset cycles below the
   serious threshold (`IsUPBExecution.no_reset_and_const_lam_of_lam₀_le`), cycle length, step-size
   lower bounds, reset-cycle count bound (`IsUPBExecution.reset_cycles_le_ceil_log`), reduction to
   `IsFSCOExecution` (`IsUPBExecution.isFSCOExecution`), and total inner-iteration complexity
   (`IsUPBExecution.nonterminating_inner_steps_le`,
   `IsUPBExecution.completed_cycles_inner_steps_le`).

## Main declarations

* `IsUPBCycle.prox_gap_yIter`, `IsUPBCycle.prox_gap_yIter_of_tGap_le`,
  `IsUPBCycle.isFSCOStep_of_tGap_le`, `IsUPBCycle.isBlackBoxOutput_of_tGap_le`.
* `tGap_zero_eq_of_linearization`, `tGap_zero_le_iff_ucsStepAccepted`.
* `upbU`, `upbU_def`, `upbU_pos`, `upbLamLowerBound`, `upbLamLowerBound_def`,
  `upbLamLowerBound_pos`, `mul_div_upbU_le_upbLamLowerBound`.
* `upbComplexityBound`, `upbComplexityBound_def`, `upbComplexityBound_nonneg`,
  `upbComplexityBound_of_pos_pos`, `upbComplexityBound_of_le_zero`,
  `upbComplexityBound_of_chi_pos`, `upbComplexityBound_of_nu_pos`.
* `IsUPBExecution`, `isUPBExecution_def`, `isUPBExecution_iff`,
  `IsUCSExecution.isUPBExecution`, `IsUPBExecution.no_reset_and_const_lam_of_lam₀_le`,
  `IsUPBExecution.serious_cycle_inner_iters_le`, `IsUPBExecution.lamSeq_ge_upbLamLowerBound`,
  `IsUPBExecution.lamSeq_ge_div_upbU`, `IsUPBExecution.reset_cycles_le_ceil_log`,
  `IsUPBExecution.isFSCOExecution_of_subgradOracle`, `IsUPBExecution.isFSCOExecution`,
  `IsUPBExecution.isFSCOExecution_upbU`, `exists_lamLow_isFSCOExecution_of_isUPBExecution`,
  `IsUPBExecution.nonterminating_inner_steps_le`,
  `IsUPBExecution.completed_cycles_inner_steps_le`.

## Source correspondence

Read against `version4-JOTA_revision.tex` (`arXiv:2407.10073v4`):

* `\label{sec:bundle}` (lines 1203–1429): `U-PB` outer algorithm (`IsUPBExecution`), first remark
  at lines 1370–1371 (`tGap_zero_eq_of_linearization`, `tGap_zero_le_iff_ucsStepAccepted`,
  `IsUCSExecution.isUPBExecution`), second remark at lines 1372–1374
  (`IsUPBCycle.prox_gap_yIter`, `IsUPBCycle.prox_gap_yIter_of_tGap_le`), `\label{defU}` (`upbU`),
  `\label{complprimal-2U-PBt}` & `\label{complprimal-2ag}` (`upbComplexityBound`,
  `IsUPBExecution.nonterminating_inner_steps_le`,
  `IsUPBExecution.completed_cycles_inner_steps_le`).
* `\label{sec:proofupb}` (lines 2360–2565): `\label{lemserious}` outer consequence at lines
  2360–2362 (`IsUPBExecution.no_reset_and_const_lam_of_lam₀_le`), `\label{upperlambda}`
  (`IsUPBExecution.serious_cycle_inner_iters_le`,
  `IsUPBExecution.lamSeq_ge_upbLamLowerBound`, `IsUPBExecution.lamSeq_ge_div_upbU`,
  `IsUPBExecution.reset_cycles_le_ceil_log`), and `\label{lem1:U-PB1}`
  (`IsUPBCycle.isFSCOStep_of_tGap_le`, `IsUPBExecution.isFSCOExecution_of_subgradOracle`,
  `IsUPBExecution.isFSCOExecution`, `IsUPBExecution.isFSCOExecution_upbU`,
  `exists_lamLow_isFSCOExecution_of_isUPBExecution`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_10073

open Filter PaperLib.Optimization Set Topology
open scoped NNReal InnerProductSpace RealInnerProductSpace

/-! ### Inner-cycle proximal-gap certificate and serious-step `FSCO` reduction -/

section InnerCycleProxGapAndFSCO

variable {n : ℕ}

/-- **Proximal subproblem gap bound at `yIter`.** At any inner iteration `k ≤ m` of an
`IsUPBCycle` under `IsSubgradOracleOn f h f'`, the primal gap of the composite proximal subproblem
`u ↦ (f + h) u + ‖u - xc‖^2 / (2 * lam)` at `yIter k` is bounded above by
`tGap k + (1 - χ) * ‖yIter k - xc‖^2 / (2 * lam)`. -/
theorem IsUPBCycle.prox_gap_yIter {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (horacle : IsSubgradOracleOn f h f')
    {xc : EuclideanSpace ℝ (Fin n)} {lam χ εBar : ℝ} {m k : ℕ}
    {fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {xIter : ℕ → EuclideanSpace ℝ (Fin n)}
    (hcyc : IsUPBCycle f h f' xc lam χ εBar m fModel xIter) (hk : k ≤ m)
    {u : EuclideanSpace ℝ (Fin n)} (hu : (f + h) u ≠ ⊤) :
    let y := yIter f h xc lam χ xIter k
    (((f + h) y).toReal + ‖y - xc‖ ^ 2 / (2 * lam)) -
        (((f + h) u).toReal + ‖u - xc‖ ^ 2 / (2 * lam)) ≤
      tGap f h xc lam χ fModel xIter k + (1 - χ) * ‖y - xc‖ ^ 2 / (2 * lam) := by
  dsimp only
  obtain ⟨hf, hh, hdom, _⟩ := isSubgradOracleOn_iff.mp horacle
  obtain ⟨hf_cpc, hf_le⟩ := hcyc.isClosedProperConvex_and_le hk
  have hxk_h : h (xIter k) ≠ ⊤ := hcyc.xIter_ne_top horacle hk
  have hxk_fk : fModel k (xIter k) ≠ ⊤ := ne_top_of_le_ne_top (hdom hxk_h) (hf_le (xIter k))
  let Γ : EuclideanSpace ℝ (Fin n) → EReal := fModel k + h
  have hΓ_cpc : IsClosedProperConvex Γ := hf_cpc.add hh ⟨xIter k, hxk_fk, hxk_h⟩
  have hΓ_le : ∀ w, Γ w ≤ (f + h) w := fun w ↦ add_le_add_left (hf_le w) (h w)
  have hΓu_top : Γ u ≠ ⊤ := ne_top_of_le_ne_top hu (hΓ_le u)
  have hΓx_top : Γ (xIter k) ≠ ⊤ := EReal.add_ne_top hxk_fk hxk_h
  have hmin := (isUPBCycle_iff.mp hcyc).2.2.2.2.2.2.2.2.1 k hk u
  change Γ (xIter k) + ((‖xIter k - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≤
    Γ u + ((‖u - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal) at hmin
  rw [← EReal.coe_toReal hΓx_top (hΓ_cpc.ne_bot _), ← EReal.coe_toReal hΓu_top (hΓ_cpc.ne_bot _),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
  have hle_phi : (Γ u).toReal ≤ ((f + h) u).toReal :=
    EReal.toReal_le_toReal (hΓ_le u) (hΓ_cpc.ne_bot u) hu
  have ht : tGap f h xc lam χ fModel xIter k =
      ((f + h) (yIter f h xc lam χ xIter k)).toReal +
        χ / (2 * lam) * ‖yIter f h xc lam χ xIter k - xc‖ ^ 2 -
      ((Γ (xIter k)).toReal + ‖xIter k - xc‖ ^ 2 / (2 * lam)) := by
    rw [tGap_apply, phiBar_eq_eval_yIter, mVal_apply]
  have hquad : ‖yIter f h xc lam χ xIter k - xc‖ ^ 2 / (2 * lam) -
      χ / (2 * lam) * ‖yIter f h xc lam χ xIter k - xc‖ ^ 2 =
      (1 - χ) * ‖yIter f h xc lam χ xIter k - xc‖ ^ 2 / (2 * lam) := by ring
  linarith

/-- **Approximate proximal optimality of `yIter` at a serious step.** Whenever
`tGap k ≤ (1 - χ) * εBar / 2` along an `IsUPBCycle`, `yIter k` is an
`((1 - χ) * (εBar / 2 + ‖yIter k - xc‖^2 / (2 * lam)))`-solution of the composite proximal
subproblem across `dom (f + h)`. -/
theorem IsUPBCycle.prox_gap_yIter_of_tGap_le {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (horacle : IsSubgradOracleOn f h f')
    {xc : EuclideanSpace ℝ (Fin n)} {lam χ εBar : ℝ} {m k : ℕ}
    {fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {xIter : ℕ → EuclideanSpace ℝ (Fin n)}
    (hcyc : IsUPBCycle f h f' xc lam χ εBar m fModel xIter) (hk : k ≤ m)
    (ht : tGap f h xc lam χ fModel xIter k ≤ (1 - χ) * εBar / 2)
    {u : EuclideanSpace ℝ (Fin n)} (hu : (f + h) u ≠ ⊤) :
    let y := yIter f h xc lam χ xIter k
    (((f + h) y).toReal + ‖y - xc‖ ^ 2 / (2 * lam)) -
        (((f + h) u).toReal + ‖u - xc‖ ^ 2 / (2 * lam)) ≤
      (1 - χ) * (εBar / 2 + ‖y - xc‖ ^ 2 / (2 * lam)) := by
  dsimp only
  have hgap := hcyc.prox_gap_yIter horacle hk hu
  dsimp only at hgap
  have hdist : (1 - χ) * (εBar / 2 + ‖yIter f h xc lam χ xIter k - xc‖ ^ 2 / (2 * lam)) =
      (1 - χ) * εBar / 2 + (1 - χ) * ‖yIter f h xc lam χ xIter k - xc‖ ^ 2 / (2 * lam) := by ring
  linarith

/-- **Serious-step `FSCO` bridge.** Any inner iteration `k ≤ m` of an `IsUPBCycle` satisfying the
serious-step condition `tGap k ≤ (1 - χ) * εBar / 2` yields a valid `IsFSCOStep` on `f + h` with
next center `xIter k`, candidate `yIter k`, bundle `fModel k + h`, and stepsize `lam`. -/
theorem IsUPBCycle.isFSCOStep_of_tGap_le {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (horacle : IsSubgradOracleOn f h f')
    {xc : EuclideanSpace ℝ (Fin n)} {lam χ εBar : ℝ} {m k : ℕ}
    {fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {xIter : ℕ → EuclideanSpace ℝ (Fin n)}
    (hcyc : IsUPBCycle f h f' xc lam χ εBar m fModel xIter) (hk : k ≤ m)
    (ht : tGap f h xc lam χ fModel xIter k ≤ (1 - χ) * εBar / 2) :
    IsFSCOStep (f + h) χ εBar xc (xIter k) (yIter f h xc lam χ xIter k) (fModel k + h) lam := by
  obtain ⟨hf, hh, hdom, _⟩ := isSubgradOracleOn_iff.mp horacle
  obtain ⟨hf_cpc, hf_le⟩ := hcyc.isClosedProperConvex_and_le hk
  have hxc_phi : (f + h) xc ≠ ⊤ := EReal.add_ne_top (hdom hcyc.xc_ne_top) hcyc.xc_ne_top
  have hxk_h : h (xIter k) ≠ ⊤ := hcyc.xIter_ne_top horacle hk
  have hxk_phi : (f + h) (xIter k) ≠ ⊤ := EReal.add_ne_top (hdom hxk_h) hxk_h
  have hyk_h : h (yIter f h xc lam χ xIter k) ≠ ⊤ := hcyc.yIter_ne_top horacle hk
  have hyk_phi : (f + h) (yIter f h xc lam χ xIter k) ≠ ⊤ := EReal.add_ne_top (hdom hyk_h) hyk_h
  have hΓ_cpc : IsClosedProperConvex (fModel k + h) :=
    hf_cpc.add hh ⟨xIter k, ne_top_of_le_ne_top (hdom hxk_h) (hf_le _), hxk_h⟩
  have h1χ : 0 < 1 - χ := sub_pos.mpr hcyc.chi_lt_one
  have hε_pos : 0 < (1 - χ) * εBar / 2 := by have := hcyc.epsBar_pos; positivity
  rw [isFSCOStep_iff]
  refine IsBlackBoxOutput.of_eps_pos hxc_phi hcyc.chi_nonneg hcyc.chi_lt_one hε_pos
    hxk_phi hyk_phi hΓ_cpc hcyc.lam_pos (fun u ↦ add_le_add_left (hf_le u) (h u))
    ((isUPBCycle_iff.mp hcyc).2.2.2.2.2.2.2.2.1 k hk) ?_
  simpa only [tGap_apply, phiBar_eq_eval_yIter, mVal_apply] using ht

/-- Underlying `IsBlackBoxOutput` certificate produced at a serious step of an `IsUPBCycle`. -/
theorem IsUPBCycle.isBlackBoxOutput_of_tGap_le {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (horacle : IsSubgradOracleOn f h f')
    {xc : EuclideanSpace ℝ (Fin n)} {lam χ εBar : ℝ} {m k : ℕ}
    {fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {xIter : ℕ → EuclideanSpace ℝ (Fin n)}
    (hcyc : IsUPBCycle f h f' xc lam χ εBar m fModel xIter) (hk : k ≤ m)
    (ht : tGap f h xc lam χ fModel xIter k ≤ (1 - χ) * εBar / 2) :
    IsBlackBoxOutput (f + h) xc χ ((1 - χ) * εBar / 2) (xIter k)
      (yIter f h xc lam χ xIter k) (fModel k + h) lam :=
  (hcyc.isFSCOStep_of_tGap_le horacle hk ht).isBlackBoxOutput

end InnerCycleProxGapAndFSCO

/-! ### Single-cut specialization (`NBar = 1`) and `U-CS` line-search equivalence -/

section LinearizationSingleStepBridge

variable {n : ℕ}

/-- On a cycle whose initial model `fModel 0` is the exact linearization at `xc`, the initial
optimality gap `tGap 0` coincides with the `U-CS` Step-2 line-search residual. -/
theorem tGap_zero_eq_of_linearization {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (horacle : IsSubgradOracleOn f h f')
    {xc : EuclideanSpace ℝ (Fin n)} {lam χ : ℝ}
    {fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {xIter : ℕ → EuclideanSpace ℝ (Fin n)}
    (hf0 : fModel 0 = fun u ↦ ((linearization f (f' xc) xc u : ℝ) : EReal))
    (hx0 : h (xIter 0) ≠ ⊤) :
    tGap f h xc lam χ fModel xIter 0 =
      (f (xIter 0)).toReal - linearization f (f' xc) xc (xIter 0) -
        ((1 - χ) / (2 * lam)) * ‖xIter 0 - xc‖ ^ 2 := by
  obtain ⟨hf, hh, hdom, _⟩ := isSubgradOracleOn_iff.mp horacle
  rw [tGap_apply, phiBar_zero, mVal_apply]
  have hfh : ((f + h) (xIter 0)).toReal = (f (xIter 0)).toReal + (h (xIter 0)).toReal :=
    EReal.toReal_add (hdom hx0) (hf.ne_bot _) hx0 (hh.ne_bot _)
  have hmod : ((fModel 0 + h) (xIter 0)).toReal =
      linearization f (f' xc) xc (xIter 0) + (h (xIter 0)).toReal := by
    simp only [Pi.add_apply, hf0]
    rw [EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _) hx0 (hh.ne_bot _),
      EReal.toReal_coe]
  rw [hfh, hmod]
  ring

/-- When `fModel 0` is the linearization of `f` at `xc`, the `U-PB` serious-step test
`tGap 0 ≤ (1 - χ) * εBar / 2` is equivalent to `ucsStepAccepted f f' xc (xIter 0) χ εBar lam`. -/
theorem tGap_zero_le_iff_ucsStepAccepted {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (horacle : IsSubgradOracleOn f h f')
    {xc : EuclideanSpace ℝ (Fin n)} {lam χ εBar : ℝ}
    {fModel : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {xIter : ℕ → EuclideanSpace ℝ (Fin n)}
    (hf0 : fModel 0 = fun u ↦ ((linearization f (f' xc) xc u : ℝ) : EReal))
    (hx0 : h (xIter 0) ≠ ⊤) :
    tGap f h xc lam χ fModel xIter 0 ≤ (1 - χ) * εBar / 2 ↔
      ucsStepAccepted f f' xc (xIter 0) χ εBar lam := by
  rw [tGap_zero_eq_of_linearization horacle hf0 hx0, ucsStepAccepted_def]

end LinearizationSingleStepBridge

/-! ### `U-PB` complexity parameters `upbU`, `upbLamLowerBound`, and `upbComplexityBound` -/

section UPBComplexityParameters

/-- Curvature-and-stepsize parameter
$U(\bar{\varepsilon}) = \frac{4(M_f^2 + \bar{\varepsilon} L_f) B}{(1 - \chi)^2} +
\frac{\overline{N}\bar{\varepsilon}}{\lambda_0}$ governing the stepsize lower bound, reset-cycle
budget, and primal iteration complexity of `U-PB`. -/
def upbU (χ lam₀ Mf Lf D : ℝ) (NBar : ℕ) (εBar : ℝ) : ℝ :=
  4 * (Mf ^ 2 + εBar * Lf) * upbB Mf Lf D NBar / (1 - χ) ^ 2 + (NBar : ℝ) * εBar / lam₀

/-- Definitional unfolding of `upbU`. -/
theorem upbU_def (χ lam₀ Mf Lf D : ℝ) (NBar : ℕ) (εBar : ℝ) :
    upbU χ lam₀ Mf Lf D NBar εBar =
      4 * (Mf ^ 2 + εBar * Lf) * upbB Mf Lf D NBar / (1 - χ) ^ 2 +
        (NBar : ℝ) * εBar / lam₀ := by rfl

/-- Strict positivity of `upbU` whenever `0 < lam₀`, `0 ≤ Lf`, `0 < εBar`, and `1 ≤ NBar`. -/
theorem upbU_pos {lam₀ Lf εBar : ℝ} {NBar : ℕ}
    (hlam₀ : 0 < lam₀) (hLf : 0 ≤ Lf) (hε : 0 < εBar) (hN : 1 ≤ NBar) (χ Mf D : ℝ) :
    0 < upbU χ lam₀ Mf Lf D NBar εBar := by
  rw [upbU_def]
  have hB : 0 < upbB Mf Lf D NBar := upbB_pos Mf Lf D NBar
  have hN_pos : 0 < (NBar : ℝ) := Nat.cast_pos.mpr hN
  have h1 : 0 ≤ 4 * (Mf ^ 2 + εBar * Lf) * upbB Mf Lf D NBar / (1 - χ) ^ 2 :=
    div_nonneg (mul_nonneg (by nlinarith [sq_nonneg Mf, mul_nonneg hε.le hLf]) hB.le) (sq_nonneg _)
  have h2 : 0 < (NBar : ℝ) * εBar / lam₀ := div_pos (mul_pos hN_pos hε) hlam₀
  linarith

/-- Uniform stepsize lower bound
$\min\left\{\frac{(1 - \chi)^2 \overline{N} \bar{\varepsilon}}{4(M_f^2 + \bar{\varepsilon} L_f) B},
\lambda_0\right\}$ guaranteed along outer executions of `U-PB`. -/
def upbLamLowerBound (χ lam₀ Mf Lf D : ℝ) (NBar : ℕ) (εBar : ℝ) : ℝ :=
  min ((1 - χ) ^ 2 * (NBar : ℝ) * εBar / (4 * (Mf ^ 2 + εBar * Lf) * upbB Mf Lf D NBar)) lam₀

/-- Definitional unfolding of `upbLamLowerBound`. -/
theorem upbLamLowerBound_def (χ lam₀ Mf Lf D : ℝ) (NBar : ℕ) (εBar : ℝ) :
    upbLamLowerBound χ lam₀ Mf Lf D NBar εBar =
      min ((1 - χ) ^ 2 * (NBar : ℝ) * εBar /
        (4 * (Mf ^ 2 + εBar * Lf) * upbB Mf Lf D NBar)) lam₀ := by rfl

/-- Strict positivity of `upbLamLowerBound` when `χ < 1`, `0 < lam₀`, `0 < Mf`, `0 ≤ Lf`,
`0 < εBar`, and `1 ≤ NBar`. -/
theorem upbLamLowerBound_pos {χ lam₀ Mf Lf D εBar : ℝ} {NBar : ℕ}
    (hχ1 : χ < 1) (hlam₀ : 0 < lam₀) (hMf : 0 < Mf) (hLf : 0 ≤ Lf)
    (hε : 0 < εBar) (hN : 1 ≤ NBar) :
    0 < upbLamLowerBound χ lam₀ Mf Lf D NBar εBar := by
  rw [upbLamLowerBound_def, lt_min_iff]
  have h1χ : 0 < 1 - χ := sub_pos.mpr hχ1
  have hN_pos : 0 < (NBar : ℝ) := Nat.cast_pos.mpr hN
  have hB : 0 < upbB Mf Lf D NBar := upbB_pos Mf Lf D NBar
  have hden : 0 < 4 * (Mf ^ 2 + εBar * Lf) * upbB Mf Lf D NBar :=
    mul_pos (by nlinarith [mul_nonneg hε.le hLf]) hB
  exact ⟨div_pos (by positivity) hden, hlam₀⟩

private lemma upbU_div_mul_eq {χ lam₀ εBar : ℝ} {NBar : ℕ}
    (hχ1 : χ < 1) (hlam₀ : 0 < lam₀) (hε : 0 < εBar) (hN : 1 ≤ NBar) (Mf Lf D : ℝ) :
    upbU χ lam₀ Mf Lf D NBar εBar / ((NBar : ℝ) * εBar) =
      4 * (Mf ^ 2 + εBar * Lf) * upbB Mf Lf D NBar /
        ((1 - χ) ^ 2 * (NBar : ℝ) * εBar) + lam₀⁻¹ := by
  have h1χ : 1 - χ ≠ 0 := (sub_pos.mpr hχ1).ne'
  have hN_ne : (NBar : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [upbU_def]
  field_simp [h1χ, hlam₀.ne', hε.ne', hN_ne]

private lemma lam₀_mul_upbU_div_eq {χ lam₀ εBar : ℝ} {NBar : ℕ}
    (hχ1 : χ < 1) (hlam₀ : 0 < lam₀) (hε : 0 < εBar) (hN : 1 ≤ NBar) (Mf Lf D : ℝ) :
    lam₀ * upbU χ lam₀ Mf Lf D NBar εBar / ((NBar : ℝ) * εBar) =
      1 + 4 * lam₀ * (Mf ^ 2 + εBar * Lf) * upbB Mf Lf D NBar /
        ((1 - χ) ^ 2 * (NBar : ℝ) * εBar) := by
  rw [mul_div_assoc, upbU_div_mul_eq hχ1 hlam₀ hε hN Mf Lf D, mul_add,
    mul_inv_cancel₀ hlam₀.ne', add_comm]
  ring

/-- Lower bound $\frac{\overline{N}\bar{\varepsilon}}{U(\bar{\varepsilon})} \le
\mathrm{upbLamLowerBound}$ when `χ < 1`, `0 < lam₀`, `0 < Mf`, `0 ≤ Lf`, `0 < εBar`, and
`1 ≤ NBar`. -/
theorem mul_div_upbU_le_upbLamLowerBound {χ lam₀ Mf Lf D εBar : ℝ} {NBar : ℕ}
    (hχ1 : χ < 1) (hlam₀ : 0 < lam₀) (hMf : 0 < Mf) (hLf : 0 ≤ Lf)
    (hε : 0 < εBar) (hN : 1 ≤ NBar) :
    (NBar : ℝ) * εBar / upbU χ lam₀ Mf Lf D NBar εBar ≤
      upbLamLowerBound χ lam₀ Mf Lf D NBar εBar := by
  have h1χ : 0 < 1 - χ := sub_pos.mpr hχ1
  have hN_pos : 0 < (NBar : ℝ) := Nat.cast_pos.mpr hN
  have hB : 0 < upbB Mf Lf D NBar := upbB_pos Mf Lf D NBar
  have hden : 0 < 4 * (Mf ^ 2 + εBar * Lf) * upbB Mf Lf D NBar :=
    mul_pos (by nlinarith [mul_nonneg hε.le hLf]) hB
  have hterm_pos : 0 < 4 * (Mf ^ 2 + εBar * Lf) * upbB Mf Lf D NBar /
      ((1 - χ) ^ 2 * (NBar : ℝ) * εBar) := div_pos hden (by positivity)
  rw [upbLamLowerBound_def, le_min_iff]
  constructor
  · have hinv : 4 * (Mf ^ 2 + εBar * Lf) * upbB Mf Lf D NBar /
        ((1 - χ) ^ 2 * (NBar : ℝ) * εBar) ≤
        upbU χ lam₀ Mf Lf D NBar εBar / ((NBar : ℝ) * εBar) := by
      rw [upbU_div_mul_eq hχ1 hlam₀ hε hN Mf Lf D]
      linarith [inv_pos.mpr hlam₀]
    simpa only [inv_div] using inv_anti₀ hterm_pos hinv
  · have hinv : lam₀⁻¹ ≤ upbU χ lam₀ Mf Lf D NBar εBar / ((NBar : ℝ) * εBar) := by
      rw [upbU_div_mul_eq hχ1 hlam₀ hε hN Mf Lf D]
      linarith
    simpa only [inv_inv, inv_div] using inv_anti₀ (inv_pos.mpr hlam₀) hinv

/-- Total primal inner-iteration complexity bound of the `U-PB` method. -/
def upbComplexityBound (χ lam₀ Mf Lf D : ℝ) (NBar : ℕ) (μPhi μH d₀ εBar : ℝ) : ℝ :=
  (NBar : ℝ) * fscoComplexityBound χ
      ((NBar : ℝ) * εBar / upbU χ lam₀ Mf Lf D NBar εBar) μPhi μH d₀ εBar +
    (NBar : ℝ) *
      (Nat.ceil (2 * Real.log (lam₀ * upbU χ lam₀ Mf Lf D NBar εBar / ((NBar : ℝ) * εBar))) : ℝ)

/-- Definitional unfolding of `upbComplexityBound`. -/
theorem upbComplexityBound_def (χ lam₀ Mf Lf D : ℝ) (NBar : ℕ) (μPhi μH d₀ εBar : ℝ) :
    upbComplexityBound χ lam₀ Mf Lf D NBar μPhi μH d₀ εBar =
      (NBar : ℝ) * fscoComplexityBound χ
          ((NBar : ℝ) * εBar / upbU χ lam₀ Mf Lf D NBar εBar) μPhi μH d₀ εBar +
        (NBar : ℝ) * (Nat.ceil (2 * Real.log
          (lam₀ * upbU χ lam₀ Mf Lf D NBar εBar / ((NBar : ℝ) * εBar))) : ℝ) := by rfl

/-- Nonnegativity of `upbComplexityBound` whenever `0 < lam₀`, `0 ≤ Lf`, `0 < εBar`, and
`1 ≤ NBar`. -/
theorem upbComplexityBound_nonneg {lam₀ Lf εBar : ℝ} {NBar : ℕ}
    (hlam₀ : 0 < lam₀) (hLf : 0 ≤ Lf) (hε : 0 < εBar) (hN : 1 ≤ NBar)
    (χ Mf D μPhi μH d₀ : ℝ) :
    0 ≤ upbComplexityBound χ lam₀ Mf Lf D NBar μPhi μH d₀ εBar := by
  rw [upbComplexityBound_def]
  have hN_pos : 0 < (NBar : ℝ) := Nat.cast_pos.mpr hN
  have hlam_pos : 0 < (NBar : ℝ) * εBar / upbU χ lam₀ Mf Lf D NBar εBar :=
    div_pos (mul_pos hN_pos hε) (upbU_pos hlam₀ hLf hε hN χ Mf D)
  have hfsco := fscoComplexityBound_nonneg hlam_pos hε χ μPhi μH d₀
  positivity

private lemma nbar_mul_one_add_inv_eq {NBar : ℕ} (hN : 1 ≤ NBar) (U μ εBar : ℝ) :
    (NBar : ℝ) * (1 + 1 / (((NBar : ℝ) * εBar / U) * μ)) =
      (NBar : ℝ) + U / (εBar * μ) := by
  have hN_ne : (NBar : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [mul_add, mul_one]
  congr 1
  simp only [div_eq_mul_inv, mul_inv, inv_inv, one_mul]
  calc (NBar : ℝ) * (((NBar : ℝ)⁻¹ * εBar⁻¹ * U) * μ⁻¹)
      = ((NBar : ℝ) * (NBar : ℝ)⁻¹) * (U * (εBar⁻¹ * μ⁻¹)) := by ring
    _ = U * (εBar⁻¹ * μ⁻¹) := by rw [mul_inv_cancel₀ hN_ne, one_mul]

private lemma nbar_mul_sq_div_eq {NBar : ℕ} (hN : 1 ≤ NBar) (d₀ U εBar : ℝ) :
    (NBar : ℝ) * (d₀ ^ 2 / (((NBar : ℝ) * εBar / U) * εBar)) =
      d₀ ^ 2 * U / εBar ^ 2 := by
  have hN_ne : (NBar : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  simp only [div_eq_mul_inv, mul_inv, inv_inv, sq]
  calc (NBar : ℝ) * (d₀ * d₀ * (((NBar : ℝ)⁻¹ * εBar⁻¹ * U) * εBar⁻¹))
      = ((NBar : ℝ) * (NBar : ℝ)⁻¹) * (d₀ * d₀ * U * (εBar⁻¹ * εBar⁻¹)) := by ring
    _ = d₀ * d₀ * U * (εBar⁻¹ * εBar⁻¹) := by rw [mul_inv_cancel₀ hN_ne, one_mul]

/-- Explicit expansion of `upbComplexityBound` when `0 < μPhi`, `0 < χ`, `0 < μH`, and
`1 ≤ NBar`. -/
theorem upbComplexityBound_of_pos_pos {χ μPhi μH : ℝ} {NBar : ℕ}
    (hμPhi : 0 < μPhi) (hχ : 0 < χ) (hμH : 0 < μH) (hN : 1 ≤ NBar)
    (lam₀ Mf Lf D d₀ εBar : ℝ) :
    let U := upbU χ lam₀ Mf Lf D NBar εBar
    upbComplexityBound χ lam₀ Mf Lf D NBar μPhi μH d₀ εBar =
      min (min ((1 / χ) * ((NBar : ℝ) + U / (εBar * μPhi)))
            ((NBar : ℝ) + U / (εBar * μH)) *
          Real.log (1 + μPhi * d₀ ^ 2 / εBar))
        (d₀ ^ 2 * U / εBar ^ 2) +
      (NBar : ℝ) * (Nat.ceil (2 * Real.log (lam₀ * U / ((NBar : ℝ) * εBar))) : ℝ) := by
  dsimp only
  have hN0 : 0 ≤ (NBar : ℝ) := Nat.cast_nonneg NBar
  rw [upbComplexityBound_def, fscoComplexityBound_of_pos_pos hμPhi hχ hμH,
    mul_min_of_nonneg _ _ hN0, ← mul_assoc, mul_min_of_nonneg _ _ hN0,
    mul_left_comm (NBar : ℝ) (1 / χ), nbar_mul_one_add_inv_eq hN, nbar_mul_one_add_inv_eq hN,
    nbar_mul_sq_div_eq hN]

/-- Explicit expansion of `upbComplexityBound` when `μPhi ≤ 0` and `1 ≤ NBar`. -/
theorem upbComplexityBound_of_le_zero {μPhi : ℝ} {NBar : ℕ}
    (hμPhi : μPhi ≤ 0) (hN : 1 ≤ NBar) (χ lam₀ Mf Lf D μH d₀ εBar : ℝ) :
    let U := upbU χ lam₀ Mf Lf D NBar εBar
    upbComplexityBound χ lam₀ Mf Lf D NBar μPhi μH d₀ εBar =
      d₀ ^ 2 * U / εBar ^ 2 +
        (NBar : ℝ) * (Nat.ceil (2 * Real.log (lam₀ * U / ((NBar : ℝ) * εBar))) : ℝ) := by
  dsimp only
  rw [upbComplexityBound_def, fscoComplexityBound_of_le_zero hμPhi, nbar_mul_sq_div_eq hN]

/-- Explicit expansion of `upbComplexityBound` when `0 < μPhi`, `0 < χ`, `μH ≤ 0`, and
`1 ≤ NBar`. -/
theorem upbComplexityBound_of_chi_pos {χ μPhi μH : ℝ} {NBar : ℕ}
    (hμPhi : 0 < μPhi) (hχ : 0 < χ) (hμH : μH ≤ 0) (hN : 1 ≤ NBar)
    (lam₀ Mf Lf D d₀ εBar : ℝ) :
    let U := upbU χ lam₀ Mf Lf D NBar εBar
    upbComplexityBound χ lam₀ Mf Lf D NBar μPhi μH d₀ εBar =
      min (((1 / χ) * ((NBar : ℝ) + U / (εBar * μPhi))) *
          Real.log (1 + μPhi * d₀ ^ 2 / εBar))
        (d₀ ^ 2 * U / εBar ^ 2) +
      (NBar : ℝ) * (Nat.ceil (2 * Real.log (lam₀ * U / ((NBar : ℝ) * εBar))) : ℝ) := by
  dsimp only
  have hN0 : 0 ≤ (NBar : ℝ) := Nat.cast_nonneg NBar
  rw [upbComplexityBound_def, fscoComplexityBound_of_chi_pos hμPhi hχ hμH,
    mul_min_of_nonneg _ _ hN0, ← mul_assoc, mul_left_comm (NBar : ℝ) (1 / χ),
    nbar_mul_one_add_inv_eq hN, nbar_mul_sq_div_eq hN]

/-- Explicit expansion of `upbComplexityBound` when `0 < μPhi`, `χ ≤ 0`, `0 < μH`, and
`1 ≤ NBar`. -/
theorem upbComplexityBound_of_nu_pos {χ μPhi μH : ℝ} {NBar : ℕ}
    (hμPhi : 0 < μPhi) (hχ : χ ≤ 0) (hμH : 0 < μH) (hN : 1 ≤ NBar)
    (lam₀ Mf Lf D d₀ εBar : ℝ) :
    let U := upbU χ lam₀ Mf Lf D NBar εBar
    upbComplexityBound χ lam₀ Mf Lf D NBar μPhi μH d₀ εBar =
      min (((NBar : ℝ) + U / (εBar * μH)) *
          Real.log (1 + μPhi * d₀ ^ 2 / εBar))
        (d₀ ^ 2 * U / εBar ^ 2) +
      (NBar : ℝ) * (Nat.ceil (2 * Real.log (lam₀ * U / ((NBar : ℝ) * εBar))) : ℝ) := by
  dsimp only
  have hN0 : 0 ≤ (NBar : ℝ) := Nat.cast_nonneg NBar
  rw [upbComplexityBound_def, fscoComplexityBound_of_nu_pos hμPhi hχ hμH,
    mul_min_of_nonneg _ _ hN0, ← mul_assoc, nbar_mul_one_add_inv_eq hN, nbar_mul_sq_div_eq hN]

end UPBComplexityParameters

/-! ### Outer `U-PB` executions, `FSCO` reduction, and total inner-iteration complexity -/

section OuterUPBExecution

variable {n : ℕ}

/-- Outer `K`-serious-cycle execution of `U-PB` with inner-iteration cap `1 ≤ NBar`, initial
prox-center `xHat 0 ∈ dom h`, initial stepsize `0 < lam₀`, damping `χ ∈ [0, 1)`, and tolerance
`0 < εBar`: before serious cycle `k ∈ Finset.Icc 1 K`, `rSeq k` reset cycles of full length `NBar`
halve the stepsize from `lamSeq (k - 1)` to `lamSeq k = lamSeq (k - 1) / 2 ^ (rSeq k)`, and serious
cycle `k` performs `mSeq k + 1 ≤ NBar` inner iterations terminating at `tGap (mSeq k) ≤
(1 - χ) * εBar / 2` with outputs `(xHat k, yHat k, ΓHat k, lamSeq k)`. -/
def IsUPBExecution (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (χ εBar lam₀ : ℝ) (NBar K : ℕ)
    (xHat yHat : ℕ → EuclideanSpace ℝ (Fin n))
    (ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal)
    (lamSeq : ℕ → ℝ) (rSeq mSeq : ℕ → ℕ) : Prop :=
  h (xHat 0) ≠ ⊤ ∧ 0 ≤ χ ∧ χ < 1 ∧ 0 < lam₀ ∧ 0 < εBar ∧ 1 ≤ NBar ∧ lamSeq 0 = lam₀ ∧
    ∀ k ∈ Finset.Icc 1 K,
      (∀ q < rSeq k, ∃ (fRes : ℕ → EuclideanSpace ℝ (Fin n) → EReal)
          (xRes : ℕ → EuclideanSpace ℝ (Fin n)),
        IsUPBCycle f h f' (xHat (k - 1)) (lamSeq (k - 1) / (2 : ℝ) ^ q) χ εBar
          (NBar - 1) fRes xRes ∧
        ∀ j < NBar,
          (1 - χ) * εBar / 2 <
            tGap f h (xHat (k - 1)) (lamSeq (k - 1) / (2 : ℝ) ^ q) χ fRes xRes j) ∧
      lamSeq k = lamSeq (k - 1) / (2 : ℝ) ^ rSeq k ∧
      mSeq k < NBar ∧
      ∃ (fSer : ℕ → EuclideanSpace ℝ (Fin n) → EReal)
          (xSer : ℕ → EuclideanSpace ℝ (Fin n)),
        IsUPBCycle f h f' (xHat (k - 1)) (lamSeq k) χ εBar (mSeq k) fSer xSer ∧
        tGap f h (xHat (k - 1)) (lamSeq k) χ fSer xSer (mSeq k) ≤ (1 - χ) * εBar / 2 ∧
        xHat k = xSer (mSeq k) ∧
        yHat k = yIter f h (xHat (k - 1)) (lamSeq k) χ xSer (mSeq k) ∧
        ΓHat k = fSer (mSeq k) + h

/-- Definitional unfolding of `IsUPBExecution`. -/
theorem isUPBExecution_def (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (χ εBar lam₀ : ℝ) (NBar K : ℕ)
    (xHat yHat : ℕ → EuclideanSpace ℝ (Fin n))
    (ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal)
    (lamSeq : ℕ → ℝ) (rSeq mSeq : ℕ → ℕ) :
    IsUPBExecution f h f' χ εBar lam₀ NBar K xHat yHat ΓHat lamSeq rSeq mSeq =
      (h (xHat 0) ≠ ⊤ ∧ 0 ≤ χ ∧ χ < 1 ∧ 0 < lam₀ ∧ 0 < εBar ∧ 1 ≤ NBar ∧ lamSeq 0 = lam₀ ∧
        ∀ k ∈ Finset.Icc 1 K,
          (∀ q < rSeq k, ∃ (fRes : ℕ → EuclideanSpace ℝ (Fin n) → EReal)
              (xRes : ℕ → EuclideanSpace ℝ (Fin n)),
            IsUPBCycle f h f' (xHat (k - 1)) (lamSeq (k - 1) / (2 : ℝ) ^ q) χ εBar
              (NBar - 1) fRes xRes ∧
            ∀ j < NBar,
              (1 - χ) * εBar / 2 <
                tGap f h (xHat (k - 1)) (lamSeq (k - 1) / (2 : ℝ) ^ q) χ fRes xRes j) ∧
          lamSeq k = lamSeq (k - 1) / (2 : ℝ) ^ rSeq k ∧
          mSeq k < NBar ∧
          ∃ (fSer : ℕ → EuclideanSpace ℝ (Fin n) → EReal)
              (xSer : ℕ → EuclideanSpace ℝ (Fin n)),
            IsUPBCycle f h f' (xHat (k - 1)) (lamSeq k) χ εBar (mSeq k) fSer xSer ∧
            tGap f h (xHat (k - 1)) (lamSeq k) χ fSer xSer (mSeq k) ≤ (1 - χ) * εBar / 2 ∧
            xHat k = xSer (mSeq k) ∧
            yHat k = yIter f h (xHat (k - 1)) (lamSeq k) χ xSer (mSeq k) ∧
            ΓHat k = fSer (mSeq k) + h) := by rfl

@[simp, grind =]
theorem isUPBExecution_iff {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {χ εBar lam₀ : ℝ} {NBar K : ℕ}
    {xHat yHat : ℕ → EuclideanSpace ℝ (Fin n)}
    {ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {lamSeq : ℕ → ℝ} {rSeq mSeq : ℕ → ℕ} :
    IsUPBExecution f h f' χ εBar lam₀ NBar K xHat yHat ΓHat lamSeq rSeq mSeq ↔
      h (xHat 0) ≠ ⊤ ∧ 0 ≤ χ ∧ χ < 1 ∧ 0 < lam₀ ∧ 0 < εBar ∧ 1 ≤ NBar ∧ lamSeq 0 = lam₀ ∧
        ∀ k ∈ Finset.Icc 1 K,
          (∀ q < rSeq k, ∃ (fRes : ℕ → EuclideanSpace ℝ (Fin n) → EReal)
              (xRes : ℕ → EuclideanSpace ℝ (Fin n)),
            IsUPBCycle f h f' (xHat (k - 1)) (lamSeq (k - 1) / (2 : ℝ) ^ q) χ εBar
              (NBar - 1) fRes xRes ∧
            ∀ j < NBar,
              (1 - χ) * εBar / 2 <
                tGap f h (xHat (k - 1)) (lamSeq (k - 1) / (2 : ℝ) ^ q) χ fRes xRes j) ∧
          lamSeq k = lamSeq (k - 1) / (2 : ℝ) ^ rSeq k ∧
          mSeq k < NBar ∧
          ∃ (fSer : ℕ → EuclideanSpace ℝ (Fin n) → EReal)
              (xSer : ℕ → EuclideanSpace ℝ (Fin n)),
            IsUPBCycle f h f' (xHat (k - 1)) (lamSeq k) χ εBar (mSeq k) fSer xSer ∧
            tGap f h (xHat (k - 1)) (lamSeq k) χ fSer xSer (mSeq k) ≤ (1 - χ) * εBar / 2 ∧
            xHat k = xSer (mSeq k) ∧
            yHat k = yIter f h (xHat (k - 1)) (lamSeq k) χ xSer (mSeq k) ∧
            ΓHat k = fSer (mSeq k) + h := by rfl

private lemma isUPBCycle_zero_linearization {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (horacle : IsSubgradOracleOn f h f')
    {xc : EuclideanSpace ℝ (Fin n)} (hxc : h xc ≠ ⊤)
    {lam χ εBar : ℝ} (hlam : 0 < lam) (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hε : 0 < εBar) :
    let fMod : ℕ → EuclideanSpace ℝ (Fin n) → EReal :=
      fun _ u ↦ ((linearization f (f' xc) xc u : ℝ) : EReal)
    let xIt : ℕ → EuclideanSpace ℝ (Fin n) := fun _ ↦ ucsTrialPoint f h f' xc lam
    IsUPBCycle f h f' xc lam χ εBar 0 fMod xIt := by
  dsimp only
  have hh := (isSubgradOracleOn_iff.mp horacle).2.1
  let fLin : EuclideanSpace ℝ (Fin n) → EReal :=
    fun u ↦ ((linearization f (f' xc) xc u : ℝ) : EReal)
  have hfLin_eq : fLin = multiCutModel f f' {xc} (Finset.singleton_nonempty xc) := by
    ext u; simp [fLin, multiCutModel_apply]
  have hfLin_cpc : IsClosedProperConvex fLin :=
    hfLin_eq ▸ isClosedProperConvex_multiCutModel f f' {xc} (Finset.singleton_nonempty xc)
  have hfLin_le : ∀ u, fLin u ≤ f u := fun u ↦ by
    rw [hfLin_eq]
    exact multiCutModel_le horacle (Finset.singleton_nonempty xc)
      (fun z hz ↦ (Finset.mem_singleton.mp hz) ▸ hxc) u
  have hsum_eq : fLin + h = ucsLinearModel f h f' xc := by
    ext u; simp [fLin, ucsLinearModel_apply, linearization_apply]
  rw [isUPBCycle_iff]
  refine ⟨hxc, hlam, hχ0, hχ1, hε, hfLin_cpc, fun _ ↦ le_rfl, hfLin_le, ?_, ?_⟩
  · intro k hk u
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    change (fLin + h) (ucsTrialPoint f h f' xc lam) +
        ((‖ucsTrialPoint f h f' xc lam - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≤
      (fLin + h) u + ((‖u - xc‖ ^ 2 / (2 * lam) : ℝ) : EReal)
    rw [hsum_eq]
    exact ucsTrialPoint_isMin f hh f' xc hlam u
  · intro k hk; exact False.elim (Nat.not_lt_zero k hk)

/-- **`U-CS` as a special case of `U-PB` with `NBar = 1`.** Under `IsSubgradOracleOn f h f'`, every
`IsUCSExecution` embeds as an `IsUPBExecution` with `NBar = 1`, `yHat = xHat`, models
`ΓHat k = ucsLinearModel f h f' (xHat (k - 1))`, reset counts `rSeq = bSeq`, and single-step
serious cycles `mSeq = fun _ ↦ 0`. -/
theorem IsUCSExecution.isUPBExecution {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {χ εBar lam₀ : ℝ} {K : ℕ}
    {xHat : ℕ → EuclideanSpace ℝ (Fin n)} {lamSeq : ℕ → ℝ} {bSeq : ℕ → ℕ}
    (hexec : IsUCSExecution f h f' χ εBar lam₀ K xHat lamSeq bSeq)
    (horacle : IsSubgradOracleOn f h f') :
    IsUPBExecution f h f' χ εBar lam₀ 1 K xHat xHat
      (fun k ↦ ucsLinearModel f h f' (xHat (k - 1))) lamSeq bSeq (fun _ ↦ 0) := by
  obtain ⟨hx0, hχ0, hχ1, hlam₀, hε, hlam0, hsteps⟩ := isUCSExecution_iff.mp hexec
  have hlam_pos : ∀ k ≤ K, 0 < lamSeq k := fun k hk ↦ by
    rw [hexec.lamSeq_eq_div_pow hk]; positivity
  have hxHat_dom : ∀ k ≤ K, h (xHat k) ≠ ⊤ := fun k hk ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact hx0
    · have hmem : k ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hk_pos, hk⟩
      rw [(hsteps k hmem).2.2.1]
      exact h_ucsTrialPoint_ne_top horacle (xHat (k - 1)) (hlam_pos k hk)
  rw [isUPBExecution_iff]
  refine ⟨hx0, hχ0, hχ1, hlam₀, hε, le_rfl, hlam0, fun k hk ↦ ?_⟩
  obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
  have hk_prev : k - 1 ≤ K := Nat.sub_le_of_le_add (by omega)
  have hxc_dom : h (xHat (k - 1)) ≠ ⊤ := hxHat_dom (k - 1) hk_prev
  obtain ⟨hrej, hlam_eq, hx_eq, hacc⟩ := hsteps k hk
  let fMod : ℕ → EuclideanSpace ℝ (Fin n) → EReal :=
    fun _ u ↦ ((linearization f (f' (xHat (k - 1))) (xHat (k - 1)) u : ℝ) : EReal)
  refine ⟨?_, hlam_eq, zero_lt_one, fMod,
    fun _ ↦ ucsTrialPoint f h f' (xHat (k - 1)) (lamSeq k), ?_⟩
  · intro q hq
    let lamQ := lamSeq (k - 1) / (2 : ℝ) ^ q
    have hlamQ : 0 < lamQ := div_pos (hlam_pos (k - 1) hk_prev) (by positivity)
    refine ⟨fMod, fun _ ↦ ucsTrialPoint f h f' (xHat (k - 1)) lamQ,
      isUPBCycle_zero_linearization horacle hxc_dom hlamQ hχ0 hχ1 hε, fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := by omega
    refine lt_of_not_ge fun hle ↦ hrej q hq ?_
    exact (tGap_zero_le_iff_ucsStepAccepted horacle rfl
      (h_ucsTrialPoint_ne_top horacle (xHat (k - 1)) hlamQ)).mp hle
  · have hlamk : 0 < lamSeq k := hlam_pos k hkK
    refine ⟨isUPBCycle_zero_linearization horacle hxc_dom hlamk hχ0 hχ1 hε, ?_, hx_eq,
      by simp [hx_eq], ?_⟩
    · rw [tGap_zero_le_iff_ucsStepAccepted horacle rfl
        (h_ucsTrialPoint_ne_top horacle (xHat (k - 1)) hlamk), ← hx_eq]
      exact hacc
    · ext u; simp [fMod, ucsLinearModel_apply, linearization_apply]

section ExecutionInvariants

variable {f h : EuclideanSpace ℝ (Fin n) → EReal}
  {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {χ εBar lam₀ : ℝ} {NBar K : ℕ}
  {xHat yHat : ℕ → EuclideanSpace ℝ (Fin n)}
  {ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
  {lamSeq : ℕ → ℝ} {rSeq mSeq : ℕ → ℕ}

/-- Cumulative halving formula `lamSeq k = lam₀ / 2 ^ (∑ i ∈ Finset.Icc 1 k, rSeq i)` along any
`IsUPBExecution`. -/
theorem IsUPBExecution.lamSeq_eq_div_pow
    (hexec : IsUPBExecution f h f' χ εBar lam₀ NBar K xHat yHat ΓHat lamSeq rSeq mSeq)
    {k : ℕ} (hk : k ≤ K) :
    lamSeq k = lam₀ / (2 : ℝ) ^ (∑ i ∈ Finset.Icc 1 k, rSeq i) := by
  obtain ⟨_, _, _, _, _, _, hlam0, hsteps⟩ := isUPBExecution_iff.mp hexec
  induction k with
  | zero => simp [hlam0]
  | succ m ih =>
    have hm : m ≤ K := Nat.le_of_succ_le hk
    have hstep := (hsteps (m + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 m, hk⟩)).2.1
    rw [Nat.add_sub_cancel] at hstep
    rw [hstep, ih hm, Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), pow_add, div_div]

private lemma IsUPBExecution.lamSeq_pos
    (hexec : IsUPBExecution f h f' χ εBar lam₀ NBar K xHat yHat ΓHat lamSeq rSeq mSeq)
    {k : ℕ} (hk : k ≤ K) : 0 < lamSeq k := by
  have hlam₀ := (isUPBExecution_iff.mp hexec).2.2.2.1
  rw [hexec.lamSeq_eq_div_pow hk]; positivity

/-- One-step stepsize monotonicity `lamSeq k ≤ lamSeq (k - 1)` along `IsUPBExecution`. -/
theorem IsUPBExecution.lamSeq_le_pred
    (hexec : IsUPBExecution f h f' χ εBar lam₀ NBar K xHat yHat ΓHat lamSeq rSeq mSeq)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 K) :
    lamSeq k ≤ lamSeq (k - 1) := by
  have hk_prev : k - 1 ≤ K := Nat.sub_le_of_le_add (by linarith [(Finset.mem_Icc.mp hk).2])
  have hstep := ((isUPBExecution_iff.mp hexec).2.2.2.2.2.2.2 k hk).2.1
  rw [hstep]
  exact div_le_self (hexec.lamSeq_pos hk_prev).le (one_le_pow₀ (by norm_num))

/-- `AntitoneOn` monotonicity of `lamSeq` on `{0, ..., K}` along `IsUPBExecution`. -/
theorem IsUPBExecution.antitoneOn_lamSeq
    (hexec : IsUPBExecution f h f' χ εBar lam₀ NBar K xHat yHat ΓHat lamSeq rSeq mSeq) :
    AntitoneOn lamSeq (Set.Iic K) := by
  have hlam₀ := (isUPBExecution_iff.mp hexec).2.2.2.1
  intro i hi j hj hij
  rw [Set.mem_Iic] at hi hj
  rw [hexec.lamSeq_eq_div_pow hi, hexec.lamSeq_eq_div_pow hj]
  have hsum : ∑ l ∈ Finset.Icc 1 i, rSeq l ≤ ∑ l ∈ Finset.Icc 1 j, rSeq l :=
    Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hij)
  exact div_le_div_of_nonneg_left hlam₀.le (by positivity) (pow_le_pow_right₀ (by norm_num) hsum)

/-- **Serious-cycle inner-iteration cap: every serious cycle performs at most `NBar` inner
iterations.** -/
theorem IsUPBExecution.serious_cycle_inner_iters_le
    (hexec : IsUPBExecution f h f' χ εBar lam₀ NBar K xHat yHat ΓHat lamSeq rSeq mSeq)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 K) :
    mSeq k + 1 ≤ NBar :=
  Nat.succ_le_of_lt ((isUPBExecution_iff.mp hexec).2.2.2.2.2.2.2 k hk).2.2.1

/-- **Constant stepsize and zero reset cycles below the serious-cycle threshold.** Under
`IsSubgradOracleOn f h f'`, `IsHybridOracleOn h f' Mf Lf`, `0 < Mf`, and `HasDomDiameter h D`,
whenever `lam₀ ≤ (1 - χ)^2 * NBar * εBar / (2 * (Mf^2 + εBar * Lf) * upbB Mf Lf D NBar)`, any
`IsUPBExecution` (plus `rTail` trailing reset cycles at `xHat K`) performs zero reset cycles
(`rSeq k = 0` for `1 ≤ k ≤ K` and `rTail = 0`) and keeps `lamSeq k = lam₀` for all `k ≤ K`. -/
theorem IsUPBExecution.no_reset_and_const_lam_of_lam₀_le {Mf Lf D : ℝ} {rTail : ℕ}
    (hexec : IsUPBExecution f h f' χ εBar lam₀ NBar K xHat yHat ΓHat lamSeq rSeq mSeq)
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    (hMf : 0 < Mf) (hdom : HasDomDiameter h D)
    (hlam₀_le : lam₀ ≤ (1 - χ) ^ 2 * (NBar : ℝ) * εBar /
      (2 * (Mf ^ 2 + εBar * Lf) * upbB Mf Lf D NBar))
    (htail : ∀ q < rTail, ∃ (fRes : ℕ → EuclideanSpace ℝ (Fin n) → EReal)
        (xRes : ℕ → EuclideanSpace ℝ (Fin n)),
      IsUPBCycle f h f' (xHat K) (lamSeq K / (2 : ℝ) ^ q) χ εBar (NBar - 1) fRes xRes ∧
      ∀ j < NBar,
        (1 - χ) * εBar / 2 < tGap f h (xHat K) (lamSeq K / (2 : ℝ) ^ q) χ fRes xRes j) :
    (∀ k ≤ K, lamSeq k = lam₀) ∧ (∀ k ∈ Finset.Icc 1 K, rSeq k = 0) ∧ rTail = 0 := by
  obtain ⟨_, _, _, hlam₀_pos, _, hN, hlam0, hsteps⟩ := isUPBExecution_iff.mp hexec
  have hlam_le_lam₀ : ∀ k ≤ K, lamSeq k ≤ lam₀ := fun k hk ↦ by
    rw [hexec.lamSeq_eq_div_pow hk]
    exact div_le_self hlam₀_pos.le (one_le_pow₀ (by norm_num))
  have hr_zero : ∀ k ∈ Finset.Icc 1 K, rSeq k = 0 := fun k hk ↦ by
    by_contra hr_ne
    have hr_pos : 0 < rSeq k := Nat.pos_of_ne_zero hr_ne
    obtain ⟨fRes, xRes, hcyc, hall⟩ := (hsteps k hk).1 0 hr_pos
    have hk_prev : k - 1 ≤ K := Nat.sub_le_of_le_add (by linarith [(Finset.mem_Icc.mp hk).2])
    have hlam_cond : lamSeq (k - 1) / (2 : ℝ) ^ (0 : ℕ) ≤
        (1 - χ) ^ 2 * (NBar : ℝ) * εBar / (2 * (Mf ^ 2 + εBar * Lf) * upbB Mf Lf D NBar) := by
      rw [pow_zero, div_one]
      exact (hlam_le_lam₀ (k - 1) hk_prev).trans hlam₀_le
    exact not_forall_lt_tGap_of_isUPBCycle_of_lam_le horacle hhyb hMf hdom hN hcyc hlam_cond hall
  have hlam_const : ∀ k ≤ K, lamSeq k = lam₀ := fun k hk ↦ by
    rw [hexec.lamSeq_eq_div_pow hk,
      Finset.sum_eq_zero (fun i hi ↦ hr_zero i (Finset.Icc_subset_Icc_right hk hi)),
      pow_zero, div_one]
  have htail_zero : rTail = 0 := by
    by_contra ht_ne
    obtain ⟨fRes, xRes, hcyc, hall⟩ := htail 0 (Nat.pos_of_ne_zero ht_ne)
    have hlam_cond : lamSeq K / (2 : ℝ) ^ (0 : ℕ) ≤
        (1 - χ) ^ 2 * (NBar : ℝ) * εBar / (2 * (Mf ^ 2 + εBar * Lf) * upbB Mf Lf D NBar) := by
      rw [pow_zero, div_one, hlam_const K le_rfl]
      exact hlam₀_le
    exact not_forall_lt_tGap_of_isUPBCycle_of_lam_le horacle hhyb hMf hdom hN hcyc hlam_cond hall
  exact ⟨hlam_const, hr_zero, htail_zero⟩

/-- **Uniform stepsize lower bound along `IsUPBExecution` (min-form).** -/
theorem IsUPBExecution.lamSeq_ge_upbLamLowerBound {Mf Lf D : ℝ}
    (hexec : IsUPBExecution f h f' χ εBar lam₀ NBar K xHat yHat ΓHat lamSeq rSeq mSeq)
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    (hMf : 0 < Mf) (hdom : HasDomDiameter h D)
    {k : ℕ} (hk : k ≤ K) :
    upbLamLowerBound χ lam₀ Mf Lf D NBar εBar ≤ lamSeq k := by
  obtain ⟨_, _, _, _, _, hN, hlam0, hsteps⟩ := isUPBExecution_iff.mp hexec
  induction k with
  | zero => rw [hlam0, upbLamLowerBound_def]; exact min_le_right _ _
  | succ m ih =>
    have hm : m ≤ K := Nat.le_of_succ_le hk
    obtain ⟨hres, hlam_eq, _, _⟩ :=
      hsteps (m + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 m, hk⟩)
    rw [Nat.add_sub_cancel] at hres hlam_eq
    rcases Nat.eq_zero_or_pos (rSeq (m + 1)) with hr0 | hr_pos
    · rw [hlam_eq, hr0, pow_zero, div_one]; exact ih hm
    · let q := rSeq (m + 1) - 1
      obtain ⟨fRes, xRes, hcyc, hall⟩ := hres q (Nat.sub_lt hr_pos zero_lt_one)
      have hgt : (1 - χ) ^ 2 * (NBar : ℝ) * εBar /
          (2 * (Mf ^ 2 + εBar * Lf) * upbB Mf Lf D NBar) < lamSeq m / (2 : ℝ) ^ q := by
        by_contra hle; push Not at hle
        exact not_forall_lt_tGap_of_isUPBCycle_of_lam_le horacle hhyb hMf hdom hN hcyc hle hall
      have hhalf : lamSeq (m + 1) = (lamSeq m / (2 : ℝ) ^ q) / 2 := by
        rw [hlam_eq, div_div, ← pow_succ, Nat.sub_add_cancel hr_pos]
      rw [upbLamLowerBound_def]
      refine (min_le_left _ _).trans ?_
      rw [hhalf]
      have hdiv2 : ((1 - χ) ^ 2 * (NBar : ℝ) * εBar /
            (2 * (Mf ^ 2 + εBar * Lf) * upbB Mf Lf D NBar)) / 2 =
          (1 - χ) ^ 2 * (NBar : ℝ) * εBar /
            (4 * (Mf ^ 2 + εBar * Lf) * upbB Mf Lf D NBar) := by
        rw [div_div]; congr 1; ring
      linarith

/-- **Stepsize lower bound along `IsUPBExecution` in terms of `upbU`.** -/
theorem IsUPBExecution.lamSeq_ge_div_upbU {Mf Lf D : ℝ}
    (hexec : IsUPBExecution f h f' χ εBar lam₀ NBar K xHat yHat ΓHat lamSeq rSeq mSeq)
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    (hMf : 0 < Mf) (hdom : HasDomDiameter h D)
    {k : ℕ} (hk : k ≤ K) :
    (NBar : ℝ) * εBar / upbU χ lam₀ Mf Lf D NBar εBar ≤ lamSeq k := by
  obtain ⟨_, _, hχ1, hlam₀, hε, hN, _, _⟩ := isUPBExecution_iff.mp hexec
  exact (mul_div_upbU_le_upbLamLowerBound hχ1 hlam₀ hMf hhyb.2.1 hε hN).trans
    (hexec.lamSeq_ge_upbLamLowerBound horacle hhyb hMf hdom hk)

private lemma exists_reset_cycle_of_sum_pos
    (hexec : IsUPBExecution f h f' χ εBar lam₀ NBar K xHat yHat ΓHat lamSeq rSeq mSeq) :
    ∀ {m : ℕ}, m ≤ K → 0 < ∑ k ∈ Finset.Icc 1 m, rSeq k →
      ∃ (xc : EuclideanSpace ℝ (Fin n)) (fRes : ℕ → EuclideanSpace ℝ (Fin n) → EReal)
        (xRes : ℕ → EuclideanSpace ℝ (Fin n)),
        IsUPBCycle f h f' xc (lam₀ / (2 : ℝ) ^ ((∑ k ∈ Finset.Icc 1 m, rSeq k) - 1)) χ εBar
          (NBar - 1) fRes xRes ∧
        ∀ j < NBar, (1 - χ) * εBar / 2 <
          tGap f h xc (lam₀ / (2 : ℝ) ^ ((∑ k ∈ Finset.Icc 1 m, rSeq k) - 1)) χ fRes xRes j
  | 0, _, hpos => by simp at hpos
  | l + 1, hl, hpos => by
    have hsteps := (isUPBExecution_iff.mp hexec).2.2.2.2.2.2.2
    rcases Nat.eq_zero_or_pos (rSeq (l + 1)) with hr0 | hr_pos
    · have hsum_eq : ∑ k ∈ Finset.Icc 1 (l + 1), rSeq k = ∑ k ∈ Finset.Icc 1 l, rSeq k := by
        rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 l), hr0, add_zero]
      rw [hsum_eq] at hpos ⊢
      exact exists_reset_cycle_of_sum_pos hexec (Nat.le_of_succ_le hl) hpos
    · have hsub_eq : (∑ k ∈ Finset.Icc 1 (l + 1), rSeq k) - 1 =
          (∑ k ∈ Finset.Icc 1 l, rSeq k) + (rSeq (l + 1) - 1) := by
        rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 l)]; omega
      obtain ⟨fRes, xRes, hcyc, hall⟩ :=
        (hsteps (l + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 l, hl⟩)).1 (rSeq (l + 1) - 1)
          (Nat.sub_lt hr_pos zero_lt_one)
      rw [Nat.add_sub_cancel] at hcyc hall
      refine ⟨xHat l, fRes, xRes, ?_, ?_⟩
      · rwa [hsub_eq, pow_add, ← div_div, ← hexec.lamSeq_eq_div_pow (Nat.le_of_succ_le hl)]
      · rwa [hsub_eq, pow_add, ← div_div, ← hexec.lamSeq_eq_div_pow (Nat.le_of_succ_le hl)]

private lemma one_lt_two_mul_log_two_aux : 1 < 2 * Real.log 2 := by
  have h1 : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)]
  have hprod : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h2 : Real.exp (1 / 2 : ℝ) < 2 := by
    linarith [mul_lt_mul_of_pos_right h1 (mul_pos zero_lt_two (Real.exp_pos (1 / 2 : ℝ)))]
  have hexp1 : Real.exp 1 < (2 : ℝ) ^ 2 := by
    have hsq : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_add, add_halves]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  simpa only [Real.log_exp, Real.log_pow, Nat.cast_ofNat] using
    Real.log_lt_log (Real.exp_pos 1) hexp1

/-- **Logarithmic upper bound on total reset cycles along `IsUPBExecution`.** Under
`IsSubgradOracleOn f h f'`, `IsHybridOracleOn h f' Mf Lf`, `0 < Mf`, and `HasDomDiameter h D`, the
total number `R = (∑ k ∈ Finset.Icc 1 K, rSeq k) + rTail` of reset cycles satisfies
`R + 1 ≤ ⌈2 log (lam₀ * upbU / (NBar * εBar))⌉₊` (and hence `R ≤ ⌈...⌉₊`). -/
theorem IsUPBExecution.reset_cycles_le_ceil_log {Mf Lf D : ℝ} {rTail : ℕ}
    (hexec : IsUPBExecution f h f' χ εBar lam₀ NBar K xHat yHat ΓHat lamSeq rSeq mSeq)
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    (hMf : 0 < Mf) (hdom : HasDomDiameter h D)
    (htail : ∀ q < rTail, ∃ (fRes : ℕ → EuclideanSpace ℝ (Fin n) → EReal)
        (xRes : ℕ → EuclideanSpace ℝ (Fin n)),
      IsUPBCycle f h f' (xHat K) (lamSeq K / (2 : ℝ) ^ q) χ εBar (NBar - 1) fRes xRes ∧
      ∀ j < NBar,
        (1 - χ) * εBar / 2 < tGap f h (xHat K) (lamSeq K / (2 : ℝ) ^ q) χ fRes xRes j) :
    let R := (∑ k ∈ Finset.Icc 1 K, rSeq k) + rTail
    let C := Nat.ceil (2 * Real.log
      (lam₀ * upbU χ lam₀ Mf Lf D NBar εBar / ((NBar : ℝ) * εBar)))
    R ≤ C ∧ R + 1 ≤ C := by
  dsimp only
  obtain ⟨_, _, hχ1, hlam₀, hε, hN, _, _⟩ := isUPBExecution_iff.mp hexec
  have h1χ : 0 < 1 - χ := sub_pos.mpr hχ1
  have hN_pos : 0 < (NBar : ℝ) := Nat.cast_pos.mpr hN
  have hB : 0 < upbB Mf Lf D NBar := upbB_pos Mf Lf D NBar
  have hden : 0 < 2 * (Mf ^ 2 + εBar * Lf) * upbB Mf Lf D NBar :=
    mul_pos (by nlinarith [mul_nonneg hε.le hhyb.2.1]) hB
  set R := (∑ k ∈ Finset.Icc 1 K, rSeq k) + rTail
  suffices hsucc : R + 1 ≤ Nat.ceil (2 * Real.log
      (lam₀ * upbU χ lam₀ Mf Lf D NBar εBar / ((NBar : ℝ) * εBar))) from
    ⟨Nat.le_of_succ_le hsucc, hsucc⟩
  rcases Nat.eq_zero_or_pos R with hR0 | hR_pos
  · rw [hR0, zero_add]
    refine Nat.succ_le_of_lt (Nat.lt_ceil.mpr ?_)
    rw [Nat.cast_zero, lam₀_mul_upbU_div_eq hχ1 hlam₀ hε hN Mf Lf D]
    have hrat : 0 < 4 * lam₀ * (Mf ^ 2 + εBar * Lf) * upbB Mf Lf D NBar /
        ((1 - χ) ^ 2 * (NBar : ℝ) * εBar) :=
      div_pos (by nlinarith [mul_pos hlam₀ hden]) (by positivity)
    linarith [Real.log_pos (by linarith :
      1 < 1 + 4 * lam₀ * (Mf ^ 2 + εBar * Lf) * upbB Mf Lf D NBar /
        ((1 - χ) ^ 2 * (NBar : ℝ) * εBar))]
  · have hex_res : ∃ (xc : EuclideanSpace ℝ (Fin n))
        (fRes : ℕ → EuclideanSpace ℝ (Fin n) → EReal)
        (xRes : ℕ → EuclideanSpace ℝ (Fin n)),
        IsUPBCycle f h f' xc (lam₀ / (2 : ℝ) ^ (R - 1)) χ εBar (NBar - 1) fRes xRes ∧
        ∀ j < NBar, (1 - χ) * εBar / 2 <
          tGap f h xc (lam₀ / (2 : ℝ) ^ (R - 1)) χ fRes xRes j := by
      rcases Nat.eq_zero_or_pos rTail with rfl | hrt_pos
      · have hR_eq : R = ∑ k ∈ Finset.Icc 1 K, rSeq k := by omega
        rw [hR_eq] at hR_pos ⊢
        exact exists_reset_cycle_of_sum_pos hexec le_rfl hR_pos
      · have hR_sub : R - 1 = (∑ k ∈ Finset.Icc 1 K, rSeq k) + (rTail - 1) := by omega
        obtain ⟨fRes, xRes, hcyc, hall⟩ := htail (rTail - 1) (Nat.sub_lt hrt_pos zero_lt_one)
        refine ⟨xHat K, fRes, xRes, ?_, ?_⟩
        · rwa [hR_sub, pow_add, ← div_div, ← hexec.lamSeq_eq_div_pow le_rfl]
        · rwa [hR_sub, pow_add, ← div_div, ← hexec.lamSeq_eq_div_pow le_rfl]
    obtain ⟨xc, fRes, xRes, hcyc, hall⟩ := hex_res
    have hgt : (1 - χ) ^ 2 * (NBar : ℝ) * εBar /
        (2 * (Mf ^ 2 + εBar * Lf) * upbB Mf Lf D NBar) < lam₀ / (2 : ℝ) ^ (R - 1) := by
      by_contra hle; push Not at hle
      exact not_forall_lt_tGap_of_isUPBCycle_of_lam_le horacle hhyb hMf hdom hN hcyc hle hall
    have hpow_lt : (2 : ℝ) ^ R < 4 * lam₀ * (Mf ^ 2 + εBar * Lf) * upbB Mf Lf D NBar /
        ((1 - χ) ^ 2 * (NBar : ℝ) * εBar) := by
      rw [lt_div_iff₀ (by positivity : 0 < (1 - χ) ^ 2 * (NBar : ℝ) * εBar)]
      rw [div_lt_iff₀ hden] at hgt
      have hmul := mul_lt_mul_of_pos_right hgt (by positivity : (0 : ℝ) < 2 * (2 : ℝ) ^ (R - 1))
      have hlhs : (1 - χ) ^ 2 * (NBar : ℝ) * εBar * (2 * (2 : ℝ) ^ (R - 1)) =
          (2 : ℝ) ^ R * ((1 - χ) ^ 2 * (NBar : ℝ) * εBar) := by
        conv_rhs => rw [← Nat.sub_add_cancel (Nat.succ_le_of_lt hR_pos), pow_succ]
        ring
      have hrhs : lam₀ / (2 : ℝ) ^ (R - 1) * (2 * (Mf ^ 2 + εBar * Lf) * upbB Mf Lf D NBar) *
          (2 * (2 : ℝ) ^ (R - 1)) =
          4 * lam₀ * (Mf ^ 2 + εBar * Lf) * upbB Mf Lf D NBar := by
        field_simp; ring
      linarith
    have h1_lt : (2 : ℝ) ^ R < lam₀ * upbU χ lam₀ Mf Lf D NBar εBar / ((NBar : ℝ) * εBar) := by
      rw [lam₀_mul_upbU_div_eq hχ1 hlam₀ hε hN Mf Lf D]; linarith
    have hlog := Real.log_lt_log (by positivity) h1_lt
    rw [Real.log_pow] at hlog
    have hlt_log : (R : ℝ) <
        2 * Real.log (lam₀ * upbU χ lam₀ Mf Lf D NBar εBar / ((NBar : ℝ) * εBar)) := by
      linarith [mul_lt_mul_of_pos_left one_lt_two_mul_log_two_aux (Nat.cast_pos.mpr hR_pos)]
    exact Nat.succ_le_of_lt (Nat.lt_ceil.mpr hlt_log)

/-- **Black-box `FSCO` step structure of `IsUPBExecution`.** Under `IsSubgradOracleOn f h f'`
alone, any `IsUPBExecution` forms an `IsFSCOExecution` on `f + h` with model strong convexity
`intrinsicConvexity h ≤ fscoModelNu (f + h) K ΓHat`. -/
theorem IsUPBExecution.isFSCOExecution_of_subgradOracle
    (hexec : IsUPBExecution f h f' χ εBar lam₀ NBar K xHat yHat ΓHat lamSeq rSeq mSeq)
    (horacle : IsSubgradOracleOn f h f') :
    IsFSCOExecution (f + h) χ εBar K xHat yHat ΓHat lamSeq ∧
      intrinsicConvexity h ≤ fscoModelNu (f + h) K ΓHat := by
  obtain ⟨hf, hh, hdom_sub, _⟩ := isSubgradOracleOn_iff.mp horacle
  obtain ⟨hx0, hχ0, hχ1, _, hε, _, _, hsteps⟩ := isUPBExecution_iff.mp hexec
  have hadd0 : (f + h) (xHat 0) ≠ ⊤ := EReal.add_ne_top (hdom_sub hx0) hx0
  refine ⟨⟨hadd0, hχ0, hχ1, hε.le, fun k hk ↦ ?_⟩,
    le_fscoModelNu (intrinsicConvexity_le_add_of_dom_subset hf hh hdom_sub) fun k hk ↦ ?_⟩
  · obtain ⟨_, _, _, fSer, xSer, hcyc, ht, hxk, hyk, hΓk⟩ := hsteps k hk
    rw [hxk, hyk, hΓk]
    exact hcyc.isFSCOStep_of_tGap_le horacle le_rfl ht
  · obtain ⟨_, _, _, fSer, xSer, hcyc, _, _, _, hΓk⟩ := hsteps k hk
    obtain ⟨hfSer_cpc, hfSer_le⟩ := hcyc.isClosedProperConvex_and_le le_rfl
    rw [hΓk]
    exact intrinsicConvexity_le_add_of_dom_subset hfSer_cpc hh
      (fun x hx ↦ ne_top_of_le_ne_top (hdom_sub hx) (hfSer_le x))

/-- **Quantitative `upbU` reduction of `IsUPBExecution` to `IsFSCOExecution`.** Under
`IsSubgradOracleOn f h f'`, `IsHybridOracleOn h f' Mf Lf`, `0 < Mf`, and `HasDomDiameter h D`, any
`IsUPBExecution` forms an `IsFSCOExecution` on `f + h` with
`0 < (NBar : ℝ) * εBar / upbU ≤ lamSeq k` and model strong convexity
`intrinsicConvexity h ≤ fscoModelNu (f + h) K ΓHat`. -/
theorem IsUPBExecution.isFSCOExecution_upbU {Mf Lf D : ℝ}
    (hexec : IsUPBExecution f h f' χ εBar lam₀ NBar K xHat yHat ΓHat lamSeq rSeq mSeq)
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    (hMf : 0 < Mf) (hdom : HasDomDiameter h D) :
    IsFSCOExecution (f + h) χ εBar K xHat yHat ΓHat lamSeq ∧
      0 < (NBar : ℝ) * εBar / upbU χ lam₀ Mf Lf D NBar εBar ∧
      (∀ k ∈ Finset.Icc 1 K, (NBar : ℝ) * εBar / upbU χ lam₀ Mf Lf D NBar εBar ≤ lamSeq k) ∧
      intrinsicConvexity h ≤ fscoModelNu (f + h) K ΓHat := by
  obtain ⟨hfsco, hν⟩ := hexec.isFSCOExecution_of_subgradOracle horacle
  obtain ⟨_, _, _, hlam₀, hε, hN, _, _⟩ := isUPBExecution_iff.mp hexec
  have hlamLow_pos : 0 < (NBar : ℝ) * εBar / upbU χ lam₀ Mf Lf D NBar εBar :=
    div_pos (mul_pos (Nat.cast_pos.mpr hN) hε) (upbU_pos hlam₀ hhyb.2.1 hε hN χ Mf D)
  exact ⟨hfsco, hlamLow_pos,
    fun k hk ↦ hexec.lamSeq_ge_div_upbU horacle hhyb hMf hdom (Finset.mem_Icc.mp hk).2, hν⟩

/-- **Reduction of `IsUPBExecution` to `IsFSCOExecution` for arbitrary `0 ≤ Mf`.** Under
`IsSubgradOracleOn f h f'`, `IsHybridOracleOn h f' Mf Lf`, and `HasDomDiameter h D` (including
smooth instances with `Mf = 0`), any `IsUPBExecution` forms an `IsFSCOExecution` on `f + h` with
the horizon- and trace-independent positive stepsize lower bound
`0 < (NBar : ℝ) * εBar / upbU χ lam₀ (max Mf 1) Lf D NBar εBar ≤ lamSeq k` for all `k ≤ K` and
model strong convexity `intrinsicConvexity h ≤ fscoModelNu (f + h) K ΓHat`. -/
theorem IsUPBExecution.isFSCOExecution {Mf Lf D : ℝ}
    (hexec : IsUPBExecution f h f' χ εBar lam₀ NBar K xHat yHat ΓHat lamSeq rSeq mSeq)
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    (hdom : HasDomDiameter h D) :
    let lamLow := (NBar : ℝ) * εBar / upbU χ lam₀ (max Mf 1) Lf D NBar εBar
    IsFSCOExecution (f + h) χ εBar K xHat yHat ΓHat lamSeq ∧
      0 < lamLow ∧
      (∀ k ≤ K, lamLow ≤ lamSeq k) ∧
      intrinsicConvexity h ≤ fscoModelNu (f + h) K ΓHat := by
  dsimp only
  obtain ⟨hfsco, hν⟩ := hexec.isFSCOExecution_of_subgradOracle horacle
  obtain ⟨_, _, _, hlam₀, hε, hN, _, _⟩ := isUPBExecution_iff.mp hexec
  obtain ⟨_, hLf0, hlip⟩ := isHybridOracleOn_iff.mp hhyb
  let Mf' : ℝ := max Mf 1
  have hMf'_pos : 0 < Mf' := lt_max_of_lt_right zero_lt_one
  have hhyb' : IsHybridOracleOn h f' Mf' Lf := by
    refine isHybridOracleOn_iff.mpr ⟨hMf'_pos.le, hLf0, fun x y hx hy ↦ ?_⟩
    have h1 := hlip x y hx hy
    have h2 : Mf ≤ Mf' := le_max_left Mf 1
    linarith
  exact ⟨hfsco, div_pos (mul_pos (Nat.cast_pos.mpr hN) hε) (upbU_pos hlam₀ hLf0 hε hN χ Mf' D),
    fun k hk ↦ hexec.lamSeq_ge_div_upbU horacle hhyb' hMf'_pos hdom hk, hν⟩

/-- **Total inner-iteration complexity of `U-PB`.** Under `IsSubgradOracleOn f h f'`,
`IsHybridOracleOn h f' Mf Lf`, `0 < Mf`, nonempty `optSolutionSet (f + h)`, and
`HasDomDiameter h D`, for any `IsUPBExecution` in which none of `yHat 1, ..., yHat K` has achieved
`εBar`-optimality, followed by `rTail` trailing reset cycles and `nOngoing ≤ NBar` inner iterations
in the current cycle, the total inner-iteration count is bounded by `upbComplexityBound`. -/
theorem IsUPBExecution.nonterminating_inner_steps_le {Mf Lf D : ℝ} {rTail nOngoing : ℕ}
    (hexec : IsUPBExecution f h f' χ εBar lam₀ NBar K xHat yHat ΓHat lamSeq rSeq mSeq)
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    (hMf : 0 < Mf) (hopt : (optSolutionSet (f + h)).Nonempty) (hdom : HasDomDiameter h D)
    (hnot_stop : ∀ k ∈ Finset.Icc 1 K, εBar < ((f + h) (yHat k)).toReal - optValue (f + h))
    (htail : ∀ q < rTail, ∃ (fRes : ℕ → EuclideanSpace ℝ (Fin n) → EReal)
        (xRes : ℕ → EuclideanSpace ℝ (Fin n)),
      IsUPBCycle f h f' (xHat K) (lamSeq K / (2 : ℝ) ^ q) χ εBar (NBar - 1) fRes xRes ∧
      ∀ j < NBar,
        (1 - χ) * εBar / 2 < tGap f h (xHat K) (lamSeq K / (2 : ℝ) ^ q) χ fRes xRes j)
    (hong : nOngoing ≤ NBar) :
    let totalInner := (∑ k ∈ Finset.Icc 1 K, (mSeq k + 1)) +
      ((∑ k ∈ Finset.Icc 1 K, rSeq k) + rTail) * NBar + nOngoing
    (totalInner : ℝ) ≤ upbComplexityBound χ lam₀ Mf Lf D NBar
      (intrinsicConvexity (f + h)) (intrinsicConvexity h) (initOptDist (f + h) (xHat 0)) εBar := by
  dsimp only
  have hε := (isUPBExecution_iff.mp hexec).2.2.2.2.1
  obtain ⟨hfsco, hlamLow_pos, hlam_low, hν⟩ :=
    hexec.isFSCOExecution_upbU horacle hhyb hMf hdom
  have hK_bound : (K : ℝ) ≤ fscoComplexityBound χ
      ((NBar : ℝ) * εBar / upbU χ lam₀ Mf Lf D NBar εBar)
      (intrinsicConvexity (f + h)) (intrinsicConvexity h)
      (initOptDist (f + h) (xHat 0)) εBar :=
    fsco_nonterminating_steps_le_of_le_fscoModelNu horacle.isClosedProperConvex_add hopt hε
      hlamLow_pos (isFSCOExecution_iff.mp hfsco).2.2.2.2 hlam_low hnot_stop hν
  have hser_nat : ∑ k ∈ Finset.Icc 1 K, (mSeq k + 1) ≤ K * NBar := by
    calc ∑ k ∈ Finset.Icc 1 K, (mSeq k + 1)
        ≤ ∑ _k ∈ Finset.Icc 1 K, NBar :=
          Finset.sum_le_sum fun k hk ↦ hexec.serious_cycle_inner_iters_le hk
      _ = K * NBar := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
  have hser_real : ((∑ k ∈ Finset.Icc 1 K, (mSeq k + 1) : ℕ) : ℝ) ≤
      (NBar : ℝ) * fscoComplexityBound χ
        ((NBar : ℝ) * εBar / upbU χ lam₀ Mf Lf D NBar εBar)
        (intrinsicConvexity (f + h)) (intrinsicConvexity h)
        (initOptDist (f + h) (xHat 0)) εBar := by
    calc ((∑ k ∈ Finset.Icc 1 K, (mSeq k + 1) : ℕ) : ℝ)
        ≤ ((K * NBar : ℕ) : ℝ) := Nat.cast_le.mpr hser_nat
      _ = (NBar : ℝ) * (K : ℝ) := by rw [Nat.cast_mul, mul_comm]
      _ ≤ (NBar : ℝ) * fscoComplexityBound χ
            ((NBar : ℝ) * εBar / upbU χ lam₀ Mf Lf D NBar εBar)
            (intrinsicConvexity (f + h)) (intrinsicConvexity h)
            (initOptDist (f + h) (xHat 0)) εBar :=
          mul_le_mul_of_nonneg_left hK_bound (Nat.cast_nonneg NBar)
  have hR_succ := (hexec.reset_cycles_le_ceil_log horacle hhyb hMf hdom htail).2
  set R := (∑ k ∈ Finset.Icc 1 K, rSeq k) + rTail
  set C := Nat.ceil (2 * Real.log
    (lam₀ * upbU χ lam₀ Mf Lf D NBar εBar / ((NBar : ℝ) * εBar)))
  have hres_nat : R * NBar + nOngoing ≤ NBar * C := by
    calc R * NBar + nOngoing ≤ R * NBar + NBar := Nat.add_le_add_left hong _
      _ = (R + 1) * NBar := by ring
      _ ≤ C * NBar := Nat.mul_le_mul_right NBar hR_succ
      _ = NBar * C := Nat.mul_comm C NBar
  have hres_real : ((R * NBar + nOngoing : ℕ) : ℝ) ≤ (NBar : ℝ) * (C : ℝ) := by
    simpa only [Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hres_nat
  rw [upbComplexityBound_def, Nat.add_assoc, Nat.cast_add]
  exact add_le_add hser_real hres_real

/-- Specialization of `IsUPBExecution.nonterminating_inner_steps_le` to completed cycles
(`rTail = 0` and `nOngoing = 0`). -/
theorem IsUPBExecution.completed_cycles_inner_steps_le {Mf Lf D : ℝ}
    (hexec : IsUPBExecution f h f' χ εBar lam₀ NBar K xHat yHat ΓHat lamSeq rSeq mSeq)
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    (hMf : 0 < Mf) (hopt : (optSolutionSet (f + h)).Nonempty) (hdom : HasDomDiameter h D)
    (hnot_stop : ∀ k ∈ Finset.Icc 1 K, εBar < ((f + h) (yHat k)).toReal - optValue (f + h)) :
    (((∑ k ∈ Finset.Icc 1 K, (mSeq k + 1)) +
        (∑ k ∈ Finset.Icc 1 K, rSeq k) * NBar : ℕ) : ℝ) ≤
      upbComplexityBound χ lam₀ Mf Lf D NBar
        (intrinsicConvexity (f + h)) (intrinsicConvexity h)
        (initOptDist (f + h) (xHat 0)) εBar := by
  simpa only [add_zero] using hexec.nonterminating_inner_steps_le horacle hhyb hMf hopt hdom
    hnot_stop (rTail := 0) (fun q hq ↦ False.elim (Nat.not_lt_zero q hq)) (Nat.zero_le NBar)

end ExecutionInvariants

/-- **Uniform horizon-independent stepsize lower bound and `FSCO` reduction for `U-PB`.** Under
`IsSubgradOracleOn f h f'`, `IsHybridOracleOn h f' Mf Lf`, and `HasDomDiameter h D` (for arbitrary
`0 ≤ Mf`), for any valid algorithm parameters `0 < lam₀`, `0 < εBar`, and `1 ≤ NBar`, there exists
a single positive stepsize lower bound `0 < lamLow` independent of the horizon `K` and execution
trace such that every `IsUPBExecution` forms an `IsFSCOExecution` on `f + h` with
`∀ k ≤ K, lamLow ≤ lamSeq k` and `intrinsicConvexity h ≤ fscoModelNu (f + h) K ΓHat`. -/
theorem exists_lamLow_isFSCOExecution_of_isUPBExecution
    {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Mf Lf D χ εBar lam₀ : ℝ}
    {NBar : ℕ} (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    (hdom : HasDomDiameter h D) (hlam₀ : 0 < lam₀) (hε : 0 < εBar) (hN : 1 ≤ NBar) :
    ∃ lamLow : ℝ, 0 < lamLow ∧
      ∀ {K : ℕ} {xHat yHat : ℕ → EuclideanSpace ℝ (Fin n)}
        {ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal} {lamSeq : ℕ → ℝ} {rSeq mSeq : ℕ → ℕ},
        IsUPBExecution f h f' χ εBar lam₀ NBar K xHat yHat ΓHat lamSeq rSeq mSeq →
          IsFSCOExecution (f + h) χ εBar K xHat yHat ΓHat lamSeq ∧
            (∀ k ≤ K, lamLow ≤ lamSeq k) ∧
            intrinsicConvexity h ≤ fscoModelNu (f + h) K ΓHat := by
  refine ⟨(NBar : ℝ) * εBar / upbU χ lam₀ (max Mf 1) Lf D NBar εBar,
    div_pos (mul_pos (Nat.cast_pos.mpr hN) hε)
      (upbU_pos hlam₀ (isHybridOracleOn_iff.mp hhyb).2.1 hε hN χ (max Mf 1) D),
    fun hexec ↦ ?_⟩
  obtain ⟨hfsco, _, hlam, hν⟩ := hexec.isFSCOExecution horacle hhyb hdom
  exact ⟨hfsco, hlam, hν⟩

end OuterUPBExecution

end Papers.arxiv_2407_10073

end

end
