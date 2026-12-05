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

public import Papers.arxiv_2407_10073.FSCO

/-!
# Universal Composite Subgradient Method (U-CS)

Formalization of the Universal Composite Subgradient (U-CS) method and its universality analysis
for convex and strongly convex hybrid composite optimization on `EuclideanSpace ℝ (Fin n)`:

1. **Composite linearization model, proximal trial point, line search, and state machine**:
   `ucsLinearModel`, `ucsTrialPoint` (with single-resolvent reduction to
   `VariationalAnalysis.proximalOp h`), `ucsStepAccepted`, and executable transitions (`UCSState`,
   `ucsInitState`, `ucsNextState`, `ucsIterState`).
2. **Sufficient step-size acceptance and constant-step regime**: `ucsStepAccepted_of_mul_lam_le`,
   `ucsStepAccepted_of_lam_le`, `ucsIterState_const_of_mul_lam_le`, and
   `ucsIterState_const_of_lam_eq`.
3. **Reduction of U-CS to FSCO**: `ucsLamLowerBound`, general traces `IsUCSExecution`, and
   extracted `ucsIterState` histories (`ucsAcceptedIter`, `ucsAcceptedLam`), establishing step-size
   antitonicity, subproblem optimality, line-search acceptance, positive step-size lower bounds,
   and `IsFSCOExecution`.
4. **Primal iteration-complexity bound and executable termination**: `ucsQ` and
   `ucsComplexityBound` with regime expansions, general trace bounds
   (`IsUCSExecution.nonterminating_steps_le`, `ucsIterState_nonterminating_steps_le`), and
   executable termination (`exists_ucsIterState_eps_solution`,
   `exists_ucsIterState_eps_solution_of_pos`).

## Main declarations

* `ucsLinearModel`, `ucsLinearModel_def`, `ucsLinearModel_apply`,
  `isClosedProperConvex_ucsLinearModel`, `ucsLinearModel_le_add`,
  `intrinsicConvexity_ucsLinearModel`.
* `ucsTrialPoint`, `ucsTrialPoint_def`, `ucsTrialPoint_of_pos`, `h_ucsTrialPoint_ne_top`,
  `ucsTrialPoint_isMin`, `ucsTrialPoint_eq_proximalOp`, `eq_ucsTrialPoint_of_isMin`.
* `ucsStepAccepted`, `ucsStepAccepted_def`, `ucsStepAccepted_iff`,
  `isFSCOStep_of_ucsStepAccepted`.
* `UCSState`, `ucsInitState`, `ucsNextState`, `ucsIterState`, `ucsAcceptedIter`, `ucsAcceptedLam`,
  `IsUCSExecution`.
* `ucsStepAccepted_of_mul_lam_le`, `ucsStepAccepted_of_lam_le`,
  `ucsIterState_const_of_mul_lam_le`, `ucsIterState_const_of_lam_eq`.
* `ucsLamLowerBound`, `ucsLamLowerBound_def`, `ucsLamLowerBound_of_pos`, `ucsLamLowerBound_pos`,
  `IsUCSExecution.lamSeq_le_pred`, `IsUCSExecution.antitoneOn_lamSeq`,
  `IsUCSExecution.subproblem_and_lam_bounds`, `IsUCSExecution.isFSCOExecution`,
  `ucsAcceptedLam_antitone`, `ucsIterState_lam_ge_ucsLamLowerBound`,
  `ucsAcceptedIter_subproblem_and_lam_bounds`, `isFSCOExecution_ucsIterState`.
* `ucsQ`, `ucsQ_def`, `ucsQ_pos`, `div_ucsQ_le_ucsLamLowerBound`,
  `inv_ucsLamLowerBound_le_ucsQ_div`, `ucsComplexityBound`, `ucsComplexityBound_def`,
  `ucsComplexityBound_of_pos_pos`,
  `ucsComplexityBound_of_le_zero`, `ucsComplexityBound_of_chi_pos`, `ucsComplexityBound_of_nu_pos`.
* `IsUCSExecution.nonterminating_steps_le`, `IsUCSExecution.accepted_add_backtracks_le`,
  `ucsIterState_nonterminating_steps_le`, `exists_ucsIterState_eps_solution`,
  `exists_ucsIterState_eps_solution_of_pos`.

## Source correspondence

Read against `version4-JOTA_revision.tex` (`arXiv:2407.10073v4`):

* `\label{subsec:U-CS}` (lines 706–931): `\label{def:x}` (`ucsLinearModel`, `ucsTrialPoint`,
  `ucsTrialPoint_isMin`, `ucsTrialPoint_eq_proximalOp`, `ucsStepAccepted`, `UCSState`,
  `ucsInitState`, `ucsNextState`, `ucsIterState`), `\label{ineq:lam}`
  (`ucsStepAccepted_of_mul_lam_le`, `ucsStepAccepted_of_lam_le`,
  `ucsIterState_const_of_mul_lam_le`, `ucsIterState_const_of_lam_eq`), `\label{defQf}` (`ucsQ`,
  `ucsComplexityBound`, `ucsComplexityBound_of_pos_pos`, `exists_ucsIterState_eps_solution`,
  `exists_ucsIterState_eps_solution_of_pos`).
* `\label{subsec:proof-CS}` (lines 2189–2278): `\label{lem:ACSCS}`, `\label{ineq:lamj2}`
  (`ucsLamLowerBound`, `IsUCSExecution`,
  `IsUCSExecution.lamSeq_le_pred`, `IsUCSExecution.subproblem_and_lam_bounds`,
  `IsUCSExecution.isFSCOExecution`, `ucsAcceptedLam_antitone`,
  `ucsAcceptedIter_subproblem_and_lam_bounds`, `isFSCOExecution_ucsIterState`),
  `\label{upperlbar}` (`inv_ucsLamLowerBound_le_ucsQ_div`,
  `IsUCSExecution.nonterminating_steps_le`, `ucsIterState_nonterminating_steps_le`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_10073

open Filter PaperLib.Optimization Set Topology
open scoped NNReal InnerProductSpace RealInnerProductSpace

/-! ### Composite linearization model, proximal trial point, and line-search predicate -/

section SubproblemDefs

variable {n : ℕ} (f h : EuclideanSpace ℝ (Fin n) → EReal)
  (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))

/-- The composite first-order model `u ↦ ℓ_f(u; xPrev) + h(u)` used in the proximal subproblem of
the U-CS method at proximal center `xPrev`. -/
def ucsLinearModel (xPrev : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) → EReal :=
  compositeLinearModel h (f xPrev).toReal (f' xPrev) xPrev

/-- Definitional unfolding of `ucsLinearModel`. -/
theorem ucsLinearModel_def (xPrev : EuclideanSpace ℝ (Fin n)) :
    ucsLinearModel f h f' xPrev =
      compositeLinearModel h (f xPrev).toReal (f' xPrev) xPrev := rfl

@[simp, grind =]
theorem ucsLinearModel_apply (xPrev u : EuclideanSpace ℝ (Fin n)) :
    ucsLinearModel f h f' xPrev u =
      (((f xPrev).toReal + ⟪f' xPrev, u - xPrev⟫_ℝ : ℝ) : EReal) + h u := rfl

private lemma ucsLinearModel_eq_linearization_add (xPrev u : EuclideanSpace ℝ (Fin n)) :
    ucsLinearModel f h f' xPrev u = ((linearization f (f' xPrev) xPrev u : ℝ) : EReal) + h u := by
  simp

private lemma ucsLinearModel_ne_top_iff (xPrev u : EuclideanSpace ℝ (Fin n)) :
    ucsLinearModel f h f' xPrev u ≠ ⊤ ↔ h u ≠ ⊤ :=
  ucsLinearModel_def f h f' xPrev ▸ compositeLinearModel_ne_top_iff h _ _ _ u

/-- The intrinsic convexity parameter of `ucsLinearModel f h f' xPrev` coincides with
`intrinsicConvexity h`. -/
@[simp]
theorem intrinsicConvexity_ucsLinearModel (xPrev : EuclideanSpace ℝ (Fin n)) :
    intrinsicConvexity (ucsLinearModel f h f' xPrev) = intrinsicConvexity h := by
  rw [ucsLinearModel_def, intrinsicConvexity_compositeLinearModel]

/-- Proximal trial point computed in the first step of U-CS at center `xPrev` and positive step
size `lam` (defaulting to `xPrev` when `lam ≤ 0`). -/
def ucsTrialPoint (xPrev : EuclideanSpace ℝ (Fin n)) (lam : ℝ) : EuclideanSpace ℝ (Fin n) :=
  if hlam : 0 < lam then
    VariationalAnalysis.proximalOp (ucsLinearModel f h f' xPrev) ⟨lam, hlam.le⟩ xPrev
  else xPrev

/-- Definitional unfolding of `ucsTrialPoint`. -/
theorem ucsTrialPoint_def (xPrev : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    ucsTrialPoint f h f' xPrev lam =
      if hlam : 0 < lam then
        VariationalAnalysis.proximalOp (ucsLinearModel f h f' xPrev) ⟨lam, hlam.le⟩ xPrev
      else xPrev := rfl

/-- For `0 < lam`, `ucsTrialPoint` evaluates `VariationalAnalysis.proximalOp` on
`ucsLinearModel f h f' xPrev`. -/
theorem ucsTrialPoint_of_pos (xPrev : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam) :
    ucsTrialPoint f h f' xPrev lam =
      VariationalAnalysis.proximalOp (ucsLinearModel f h f' xPrev) ⟨lam, hlam.le⟩ xPrev := by
  simp only [ucsTrialPoint_def, hlam, ↓reduceDIte]

/-- Line-search acceptance inequality tested in Step 2 of U-CS at proximal center `xPrev`, trial
point `x`, damping parameter `χ`, target tolerance `εBar`, and step size `lam`. -/
def ucsStepAccepted (xPrev x : EuclideanSpace ℝ (Fin n)) (χ εBar lam : ℝ) : Prop :=
  (f x).toReal - linearization f (f' xPrev) xPrev x - ((1 - χ) / (2 * lam)) * ‖x - xPrev‖ ^ 2 ≤
    (1 - χ) * εBar / 2

/-- Definitional unfolding of `ucsStepAccepted`. -/
theorem ucsStepAccepted_def (xPrev x : EuclideanSpace ℝ (Fin n)) (χ εBar lam : ℝ) :
    ucsStepAccepted f f' xPrev x χ εBar lam =
      ((f x).toReal - linearization f (f' xPrev) xPrev x -
        ((1 - χ) / (2 * lam)) * ‖x - xPrev‖ ^ 2 ≤ (1 - χ) * εBar / 2) := rfl

end SubproblemDefs

section SubproblemProps

variable {n : ℕ}

/-- Whenever `h` is closed, proper, and convex, `ucsLinearModel f h f' xPrev` is closed, proper,
and convex. -/
theorem isClosedProperConvex_ucsLinearModel (f : EuclideanSpace ℝ (Fin n) → EReal)
    {h : EuclideanSpace ℝ (Fin n) → EReal} (hh : IsClosedProperConvex h)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (xPrev : EuclideanSpace ℝ (Fin n)) :
    IsClosedProperConvex (ucsLinearModel f h f' xPrev) :=
  ucsLinearModel_def f h f' xPrev ▸
    isClosedProperConvex_compositeLinearModel hh (f xPrev).toReal (f' xPrev) xPrev

/-- Single-resolvent reduction: for closed proper convex `h` and `0 < lam`,
`ucsTrialPoint f h f' xPrev lam` equals `proximalOp h ⟨lam, hlam.le⟩ (xPrev - lam • f' xPrev)`. -/
theorem ucsTrialPoint_eq_proximalOp (f : EuclideanSpace ℝ (Fin n) → EReal)
    {h : EuclideanSpace ℝ (Fin n) → EReal} (hh : IsClosedProperConvex h)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xPrev : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam) :
    ucsTrialPoint f h f' xPrev lam =
      VariationalAnalysis.proximalOp h ⟨lam, hlam.le⟩ (xPrev - lam • f' xPrev) := by
  have hprop : VariationalAnalysis.IsProperPotential h :=
    VariationalAnalysis.isProperPotential_iff.2 ⟨hh.ne_bot, hh.exists_ne_top⟩
  have hτ : (0 : ℝ≥0) < ⟨lam, hlam.le⟩ := NNReal.coe_pos.1 hlam
  rw [ucsTrialPoint_of_pos f h f' xPrev hlam, ucsLinearModel_def,
    proximalOp_compositeLinearModel hprop hh.convex_epigraph hh.lowerSemicontinuous hτ]
  rfl

/-- For closed proper convex `h` and `0 < lam`, `ucsTrialPoint f h f' xPrev lam` globally minimizes
`u ↦ ucsLinearModel f h f' xPrev u + ‖u - xPrev‖ ^ 2 / (2 * lam)`. -/
theorem ucsTrialPoint_isMin (f : EuclideanSpace ℝ (Fin n) → EReal)
    {h : EuclideanSpace ℝ (Fin n) → EReal} (hh : IsClosedProperConvex h)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xPrev : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam)
    (u : EuclideanSpace ℝ (Fin n)) :
    ucsLinearModel f h f' xPrev (ucsTrialPoint f h f' xPrev lam) +
        ((‖ucsTrialPoint f h f' xPrev lam - xPrev‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≤
      ucsLinearModel f h f' xPrev u + ((‖u - xPrev‖ ^ 2 / (2 * lam) : ℝ) : EReal) := by
  have hmod := isClosedProperConvex_ucsLinearModel f hh f' xPrev
  have hprop : VariationalAnalysis.IsProperPotential (ucsLinearModel f h f' xPrev) :=
    VariationalAnalysis.isProperPotential_iff.2 ⟨hmod.ne_bot, hmod.exists_ne_top⟩
  have hτ : (0 : ℝ≥0) < ⟨lam, hlam.le⟩ := NNReal.coe_pos.1 hlam
  have hmem := VariationalAnalysis.proximalOp_mem_moreauYosidaResolvent hprop
    hmod.convex_epigraph hmod.lowerSemicontinuous hτ xPrev
  have hmin := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτ hmem u
  rw [ucsTrialPoint_of_pos f h f' xPrev hlam]
  rwa [dist_eq_norm, dist_eq_norm, norm_sub_rev xPrev _, norm_sub_rev xPrev u] at hmin

/-- Uniqueness of the U-CS Step-1 minimizer: any global minimizer `x` of
`u ↦ ucsLinearModel f h f' xPrev u + ‖u - xPrev‖ ^ 2 / (2 * lam)` equals
`ucsTrialPoint f h f' xPrev lam`. -/
theorem eq_ucsTrialPoint_of_isMin (f : EuclideanSpace ℝ (Fin n) → EReal)
    {h : EuclideanSpace ℝ (Fin n) → EReal} (hh : IsClosedProperConvex h)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xPrev x : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam)
    (hmin : ∀ u : EuclideanSpace ℝ (Fin n),
      ucsLinearModel f h f' xPrev x + ((‖x - xPrev‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≤
        ucsLinearModel f h f' xPrev u + ((‖u - xPrev‖ ^ 2 / (2 * lam) : ℝ) : EReal)) :
    x = ucsTrialPoint f h f' xPrev lam := by
  have hmod := isClosedProperConvex_ucsLinearModel f hh f' xPrev
  have hprop : VariationalAnalysis.IsProperPotential (ucsLinearModel f h f' xPrev) :=
    VariationalAnalysis.isProperPotential_iff.2 ⟨hmod.ne_bot, hmod.exists_ne_top⟩
  let τ : ℝ≥0 := ⟨lam, hlam.le⟩
  have hτ : 0 < τ := NNReal.coe_pos.1 hlam
  have hmem : x ∈ TauCeti.moreauYosidaResolvent (ucsLinearModel f h f' xPrev) τ xPrev := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]; intro u
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ xPrev x,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ xPrev u,
      dist_eq_norm, dist_eq_norm, norm_sub_rev xPrev x, norm_sub_rev xPrev u]
    exact hmin u
  rw [ucsTrialPoint_of_pos f h f' xPrev hlam]
  exact (VariationalAnalysis.eq_proximalOp_iff_mem_moreauYosidaResolvent hprop
    hmod.convex_epigraph hmod.lowerSemicontinuous hτ).2 hmem

variable {f h : EuclideanSpace ℝ (Fin n) → EReal}
  {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

@[simp, grind =]
theorem ucsStepAccepted_iff {xPrev x : EuclideanSpace ℝ (Fin n)} {χ εBar lam : ℝ} :
    ucsStepAccepted f f' xPrev x χ εBar lam ↔
      (f x).toReal - (f xPrev).toReal - ⟪f' xPrev, x - xPrev⟫_ℝ -
        ((1 - χ) / (2 * lam)) * ‖x - xPrev‖ ^ 2 ≤ (1 - χ) * εBar / 2 := by
  rw [ucsStepAccepted_def, linearization_apply, sub_add_eq_sub_sub]

private lemma toReal_ucsLinearModel (xPrev : EuclideanSpace ℝ (Fin n))
    {u : EuclideanSpace ℝ (Fin n)} (hbot : h u ≠ ⊥) (htop : h u ≠ ⊤) :
    (ucsLinearModel f h f' xPrev u).toReal =
      linearization f (f' xPrev) xPrev u + (h u).toReal := by
  rw [ucsLinearModel_def, toReal_compositeLinearModel hbot htop, linearization_apply]

/-- Under `IsSubgradOracleOn f h f'` and `h xPrev ≠ ⊤`, `ucsLinearModel f h f' xPrev ≤ f + h`. -/
theorem ucsLinearModel_le_add (horacle : IsSubgradOracleOn f h f')
    {xPrev : EuclideanSpace ℝ (Fin n)} (hxPrev : h xPrev ≠ ⊤) (u : EuclideanSpace ℝ (Fin n)) :
    ucsLinearModel f h f' xPrev u ≤ (f + h) u := by
  obtain ⟨hf, _, hdom, _⟩ := isSubgradOracleOn_iff.mp horacle
  change ucsLinearModel f h f' xPrev u ≤ f u + h u
  rcases eq_or_ne (h u) ⊤ with hu | hu
  · rw [hu, EReal.add_top_of_ne_bot (hf.ne_bot u)]; exact le_top
  · have hfu : f u ≠ ⊤ := hdom hu
    rw [ucsLinearModel_eq_linearization_add]
    have hcoe : ((linearization f (f' xPrev) xPrev u : ℝ) : EReal) ≤ f u := by
      rw [← EReal.coe_toReal hfu (hf.ne_bot u), EReal.coe_le_coe_iff]
      exact horacle.linearization_le_toReal hfu hxPrev
    exact add_le_add hcoe le_rfl

/-- Under `IsSubgradOracleOn f h f'` and `0 < lam`, `h (ucsTrialPoint f h f' xPrev lam) ≠ ⊤`. -/
theorem h_ucsTrialPoint_ne_top (horacle : IsSubgradOracleOn f h f')
    (xPrev : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam) :
    h (ucsTrialPoint f h f' xPrev lam) ≠ ⊤ := by
  have hmod := isClosedProperConvex_ucsLinearModel f (isSubgradOracleOn_iff.mp horacle).2.1 f' xPrev
  have hprop : VariationalAnalysis.IsProperPotential (ucsLinearModel f h f' xPrev) :=
    VariationalAnalysis.isProperPotential_iff.2 ⟨hmod.ne_bot, hmod.exists_ne_top⟩
  have hτ : (0 : ℝ≥0) < ⟨lam, hlam.le⟩ := NNReal.coe_pos.1 hlam
  have htop := VariationalAnalysis.apply_proximalOp_ne_top hprop hmod.convex_epigraph
    hmod.lowerSemicontinuous hτ xPrev
  rwa [← ucsTrialPoint_of_pos f h f' xPrev hlam, ucsLinearModel_ne_top_iff] at htop

/-- Every accepted U-CS step `x = ucsTrialPoint f h f' xPrev lam` forms a valid outer step
`IsFSCOStep (f + h) χ εBar xPrev x x (ucsLinearModel f h f' xPrev) lam` of the FSCO framework. -/
theorem isFSCOStep_of_ucsStepAccepted (horacle : IsSubgradOracleOn f h f')
    {xPrev : EuclideanSpace ℝ (Fin n)} (hxPrev : h xPrev ≠ ⊤) {χ εBar lam : ℝ}
    (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hε : 0 ≤ εBar) (hlam : 0 < lam)
    (hacc : ucsStepAccepted f f' xPrev (ucsTrialPoint f h f' xPrev lam) χ εBar lam) :
    let x := ucsTrialPoint f h f' xPrev lam
    IsFSCOStep (f + h) χ εBar xPrev x x (ucsLinearModel f h f' xPrev) lam := by
  dsimp only
  obtain ⟨hf, hh, hdom, _⟩ := isSubgradOracleOn_iff.mp horacle
  set x := ucsTrialPoint f h f' xPrev lam
  have hhx : h x ≠ ⊤ := h_ucsTrialPoint_ne_top horacle xPrev hlam
  have hfx : f x ≠ ⊤ := hdom hhx
  have hε_bb : 0 ≤ (1 - χ) * εBar / 2 := by linarith [mul_nonneg (sub_nonneg.2 hχ1.le) hε]
  rw [isFSCOStep_iff, isBlackBoxOutput_iff]
  refine ⟨EReal.add_ne_top (hdom hxPrev) hxPrev, hχ0, hχ1, hε_bb, EReal.add_ne_top hfx hhx,
    EReal.add_ne_top hfx hhx, isClosedProperConvex_ucsLinearModel f hh f' xPrev, hlam,
    ucsLinearModel_le_add horacle hxPrev, ucsTrialPoint_isMin f hh f' xPrev hlam, ?_⟩
  rw [Pi.add_apply, EReal.toReal_add hfx (hf.ne_bot x) hhx (hh.ne_bot x),
    toReal_ucsLinearModel xPrev (hh.ne_bot x) hhx]
  rw [ucsStepAccepted_def] at hacc
  linarith [show χ / (2 * lam) * ‖x - xPrev‖ ^ 2 - ‖x - xPrev‖ ^ 2 / (2 * lam) =
    -((1 - χ) / (2 * lam)) * ‖x - xPrev‖ ^ 2 by ring]

end SubproblemProps

/-! ### Executable U-CS state machine -/

section StateMachine

/-- Concrete algorithmic state of the U-CS method tracking the current proximal center `xCenter`,
current step size `lam`, number of accepted outer steps `acceptedCount`, and number of step-size
halvings `backtrackCount`. -/
@[ext]
structure UCSState (n : ℕ) where
  /-- Current proximal center `xHat_{k-1}`. -/
  xCenter : EuclideanSpace ℝ (Fin n)
  /-- Current candidate proximal step size `lam`. -/
  lam : ℝ
  /-- Number of accepted outer iterations completed so far. -/
  acceptedCount : ℕ
  /-- Number of step-size halving (backtracking) steps performed so far. -/
  backtrackCount : ℕ

variable {n : ℕ}

/-- Initial state `(x₀, lam₀, 0, 0)` of the U-CS method. -/
def ucsInitState (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ : ℝ) : UCSState n := ⟨x₀, lam₀, 0, 0⟩

@[simp, grind =] theorem ucsInitState_xCenter (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ : ℝ) :
    (ucsInitState x₀ lam₀).xCenter = x₀ := rfl

@[simp, grind =] theorem ucsInitState_lam (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ : ℝ) :
    (ucsInitState x₀ lam₀).lam = lam₀ := rfl

@[simp, grind =] theorem ucsInitState_acceptedCount (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ : ℝ) :
    (ucsInitState x₀ lam₀).acceptedCount = 0 := rfl

@[simp, grind =] theorem ucsInitState_backtrackCount (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ : ℝ) :
    (ucsInitState x₀ lam₀).backtrackCount = 0 := rfl

section TransitionDefs

variable (f h : EuclideanSpace ℝ (Fin n) → EReal)
  (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (χ εBar : ℝ)

/-- Single Step-1 + Step-2 transition of U-CS: computes `x = ucsTrialPoint f h f' s.xCenter s.lam`
and either accepts `(x, s.lam)` (incrementing `acceptedCount`) or halves `s.lam` to `s.lam / 2`
(incrementing `backtrackCount`). -/
def ucsNextState (s : UCSState n) : UCSState n := by
  classical
  let x := ucsTrialPoint f h f' s.xCenter s.lam
  exact if ucsStepAccepted f f' s.xCenter x χ εBar s.lam then
    ⟨x, s.lam, s.acceptedCount + 1, s.backtrackCount⟩
  else ⟨s.xCenter, s.lam / 2, s.acceptedCount, s.backtrackCount + 1⟩

/-- State of U-CS after `t` transitions starting from `ucsInitState x₀ lam₀`. -/
def ucsIterState (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ : ℝ) (t : ℕ) : UCSState n :=
  (ucsNextState f h f' χ εBar)^[t] (ucsInitState x₀ lam₀)

@[simp] theorem ucsIterState_zero (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ : ℝ) :
    ucsIterState f h f' χ εBar x₀ lam₀ 0 = ucsInitState x₀ lam₀ := rfl

/-- One-step recurrence for `ucsIterState`. -/
theorem ucsIterState_succ (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ : ℝ) (t : ℕ) :
    ucsIterState f h f' χ εBar x₀ lam₀ (t + 1) =
      ucsNextState f h f' χ εBar (ucsIterState f h f' χ εBar x₀ lam₀ t) :=
  Function.iterate_succ_apply' (ucsNextState f h f' χ εBar) t (ucsInitState x₀ lam₀)

end TransitionDefs

/-- Transition behavior of `ucsNextState` when the line-search condition holds. -/
theorem ucsNextState_of_accepted {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {χ εBar : ℝ} {s : UCSState n}
    (hacc : ucsStepAccepted f f' s.xCenter (ucsTrialPoint f h f' s.xCenter s.lam) χ εBar s.lam) :
    ucsNextState f h f' χ εBar s =
      ⟨ucsTrialPoint f h f' s.xCenter s.lam, s.lam, s.acceptedCount + 1, s.backtrackCount⟩ := by
  dsimp only [ucsNextState]; simp only [hacc, ↓reduceIte]

/-- Transition behavior of `ucsNextState` when the line-search condition fails. -/
theorem ucsNextState_of_not_accepted {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {χ εBar : ℝ} {s : UCSState n}
    (hrej : ¬ ucsStepAccepted f f' s.xCenter (ucsTrialPoint f h f' s.xCenter s.lam) χ εBar s.lam) :
    ucsNextState f h f' χ εBar s =
      ⟨s.xCenter, s.lam / 2, s.acceptedCount, s.backtrackCount + 1⟩ := by
  dsimp only [ucsNextState]; simp only [hrej, ↓reduceIte]

section IterStateBasic

variable (f h : EuclideanSpace ℝ (Fin n) → EReal)
  (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (χ εBar : ℝ)
  (x₀ : EuclideanSpace ℝ (Fin n))

/-- Partition `acceptedCount + backtrackCount = t` at every step `t` of `ucsIterState`. -/
theorem ucsIterState_counts_sum (lam₀ : ℝ) (t : ℕ) :
    (ucsIterState f h f' χ εBar x₀ lam₀ t).acceptedCount +
      (ucsIterState f h f' χ εBar x₀ lam₀ t).backtrackCount = t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [ucsIterState_succ]; set s := ucsIterState f h f' χ εBar x₀ lam₀ t
    by_cases hacc :
        ucsStepAccepted f f' s.xCenter (ucsTrialPoint f h f' s.xCenter s.lam) χ εBar s.lam
    · rw [ucsNextState_of_accepted hacc]; dsimp only; omega
    · rw [ucsNextState_of_not_accepted hacc]; dsimp only; omega

/-- Exact halving formula `(ucsIterState ... t).lam = lam₀ / 2 ^ backtrackCount`. -/
theorem ucsIterState_lam_eq_div_pow (lam₀ : ℝ) (t : ℕ) :
    (ucsIterState f h f' χ εBar x₀ lam₀ t).lam =
      lam₀ / (2 : ℝ) ^ (ucsIterState f h f' χ εBar x₀ lam₀ t).backtrackCount := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [ucsIterState_succ]; set s := ucsIterState f h f' χ εBar x₀ lam₀ t
    by_cases hacc :
        ucsStepAccepted f f' s.xCenter (ucsTrialPoint f h f' s.xCenter s.lam) χ εBar s.lam
    · rw [ucsNextState_of_accepted hacc]; exact ih
    · rw [ucsNextState_of_not_accepted hacc]; dsimp only; rw [ih, pow_succ, div_div]

/-- Positivity of `(ucsIterState ... t).lam` whenever `0 < lam₀`. -/
theorem ucsIterState_lam_pos {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (t : ℕ) :
    0 < (ucsIterState f h f' χ εBar x₀ lam₀ t).lam := by
  rw [ucsIterState_lam_eq_div_pow]; positivity

/-- Antitonicity of `(ucsIterState ... t).lam` across transitions when `0 < lam₀`. -/
theorem ucsIterState_lam_antitone {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    Antitone (fun t ↦ (ucsIterState f h f' χ εBar x₀ lam₀ t).lam) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  rw [ucsIterState_succ]; set s := ucsIterState f h f' χ εBar x₀ lam₀ t
  have hlam : 0 < s.lam := ucsIterState_lam_pos f h f' χ εBar x₀ hlam₀ t
  by_cases hacc :
      ucsStepAccepted f f' s.xCenter (ucsTrialPoint f h f' s.xCenter s.lam) χ εBar s.lam
  · rw [ucsNextState_of_accepted hacc]
  · rw [ucsNextState_of_not_accepted hacc]; dsimp only; linarith

end IterStateBasic

/-- Effective-domain preservation `h (ucsIterState ... t).xCenter ≠ ⊤` along `ucsIterState`. -/
theorem h_ucsIterState_xCenter_ne_top {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (horacle : IsSubgradOracleOn f h f') (χ εBar : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : h x₀ ≠ ⊤)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (t : ℕ) :
    h (ucsIterState f h f' χ εBar x₀ lam₀ t).xCenter ≠ ⊤ := by
  induction t with
  | zero => exact hx₀
  | succ t ih =>
    rw [ucsIterState_succ]; set s := ucsIterState f h f' χ εBar x₀ lam₀ t
    have hlam : 0 < s.lam := ucsIterState_lam_pos f h f' χ εBar x₀ hlam₀ t
    by_cases hacc :
        ucsStepAccepted f f' s.xCenter (ucsTrialPoint f h f' s.xCenter s.lam) χ εBar s.lam
    · rw [ucsNextState_of_accepted hacc]; exact h_ucsTrialPoint_ne_top horacle s.xCenter hlam
    · rw [ucsNextState_of_not_accepted hacc]; exact ih

end StateMachine

/-! ### Sufficient step-size acceptance condition and constant-step regime -/

section SufficientStepSize

variable {n : ℕ} {f h : EuclideanSpace ℝ (Fin n) → EReal}
  {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Mf Lf : ℝ}

/-- **Cleared-denominator sufficient step-size condition for U-CS line-search acceptance.**
Under `IsSubgradOracleOn f h f'` and `IsHybridOracleOn h f' Mf Lf` (for arbitrary `0 ≤ Mf` and
`0 ≤ Lf`, including `Mf = Lf = 0`), whenever `0 ≤ χ < 1`, `0 < εBar`, `0 < lam`, and
`(4 * Mf ^ 2 + εBar * Lf) * lam ≤ (1 - χ) ^ 2 * εBar`, every `x ∈ dom h` from `xPrev ∈ dom h`
satisfies `ucsStepAccepted f f' xPrev x χ εBar lam`. -/
theorem ucsStepAccepted_of_mul_lam_le
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    {xPrev x : EuclideanSpace ℝ (Fin n)} (hxPrev : h xPrev ≠ ⊤) (hx : h x ≠ ⊤)
    {χ εBar lam : ℝ} (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hε : 0 < εBar) (hlam : 0 < lam)
    (hle : (4 * Mf ^ 2 + εBar * Lf) * lam ≤ (1 - χ) ^ 2 * εBar) :
    ucsStepAccepted f f' xPrev x χ εBar lam := by
  obtain ⟨hMf, hLf, _⟩ := isHybridOracleOn_iff.mp hhyb
  have h1χ : 0 < 1 - χ := sub_pos.2 hχ1
  have hub := toReal_sub_linearization_le_of_isHybridOracleOn horacle hhyb hx hxPrev
  let Δ : ℝ := ‖x - xPrev‖
  let a : ℝ := 1 - χ - lam * Lf
  have ha_bound : 4 * Mf ^ 2 * lam ≤ (1 - χ) * εBar * a := by
    have hextra : 0 ≤ χ * εBar * Lf * lam := by positivity
    linarith [show (1 - χ) * εBar * a - 4 * Mf ^ 2 * lam =
      ((1 - χ) ^ 2 * εBar - (4 * Mf ^ 2 + εBar * Lf) * lam) + χ * εBar * Lf * lam by
        dsimp only [a]; ring]
  have h1χε_pos : 0 < (1 - χ) * εBar := mul_pos h1χ hε
  have hscaled : 4 * lam * Mf * Δ - a * Δ ^ 2 ≤ lam * (1 - χ) * εBar := by
    rcases eq_or_lt_of_le hMf with rfl | hMf_pos
    · have ha_nonneg : 0 ≤ a := nonneg_of_mul_nonneg_right (by simpa using ha_bound) h1χε_pos
      linarith [mul_nonneg ha_nonneg (sq_nonneg Δ), show 0 ≤ lam * (1 - χ) * εBar by positivity]
    · have ha_pos : 0 < a :=
        pos_of_mul_pos_right ((by positivity : 0 < 4 * Mf ^ 2 * lam).trans_le ha_bound) h1χε_pos.le
      have hsos : a * (4 * lam * Mf * Δ - a * Δ ^ 2) ≤ 4 * lam ^ 2 * Mf ^ 2 := by
        nlinarith [sq_nonneg (a * Δ - 2 * lam * Mf)]
      have hrhs_mul : 4 * lam ^ 2 * Mf ^ 2 ≤ a * (lam * (1 - χ) * εBar) := by
        nlinarith [mul_le_mul_of_nonneg_left ha_bound hlam.le]
      exact le_of_mul_le_mul_left (hsos.trans hrhs_mul) ha_pos
  rw [ucsStepAccepted_def]
  have hdiv : (4 * lam * Mf * Δ - a * Δ ^ 2) / (2 * lam) ≤ (1 - χ) * εBar / 2 := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * lam)]
    linarith [show (1 - χ) * εBar / 2 * (2 * lam) = lam * (1 - χ) * εBar by ring]
  have hlhs_eq : (4 * lam * Mf * Δ - a * Δ ^ 2) / (2 * lam) =
      2 * Mf * Δ + (Lf / 2) * Δ ^ 2 - ((1 - χ) / (2 * lam)) * Δ ^ 2 := by
    dsimp only [a]; field_simp [hlam.ne']; ring
  rw [hlhs_eq] at hdiv; dsimp only [Δ] at hdiv; linarith

private lemma four_mul_sq_add_mul_pos {εBar : ℝ}
    (hLf : 0 ≤ Lf) (hε : 0 < εBar) (hpos : 0 < Mf ∨ 0 < Lf) :
    0 < 4 * Mf ^ 2 + εBar * Lf := by
  rcases hpos with hMf_pos | hLf_pos
  · linarith [show 0 < 4 * Mf ^ 2 by positivity, mul_nonneg hε.le hLf]
  · linarith [show 0 ≤ 4 * Mf ^ 2 by positivity, mul_pos hε hLf_pos]

/-- **Fraction-form sufficient step-size condition for U-CS Step-2 acceptance.** When
`0 < Mf ∨ 0 < Lf`, any positive step size `lam ≤ (1 - χ) ^ 2 * εBar / (4 * Mf ^ 2 + εBar * Lf)`
guarantees that `ucsTrialPoint f h f' xPrev lam` passes `ucsStepAccepted`. -/
theorem ucsStepAccepted_of_lam_le
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    {xPrev : EuclideanSpace ℝ (Fin n)} (hxPrev : h xPrev ≠ ⊤)
    {χ εBar lam : ℝ} (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hε : 0 < εBar) (hlam : 0 < lam)
    (hpos : 0 < Mf ∨ 0 < Lf)
    (hle : lam ≤ (1 - χ) ^ 2 * εBar / (4 * Mf ^ 2 + εBar * Lf)) :
    ucsStepAccepted f f' xPrev (ucsTrialPoint f h f' xPrev lam) χ εBar lam := by
  have hden := four_mul_sq_add_mul_pos (isHybridOracleOn_iff.mp hhyb).2.1 hε hpos
  exact ucsStepAccepted_of_mul_lam_le horacle hhyb hxPrev
    (h_ucsTrialPoint_ne_top horacle xPrev hlam) hχ0 hχ1 hε hlam
    (mul_comm (4 * Mf ^ 2 + εBar * Lf) lam ▸ (le_div_iff₀ hden).mp hle)

/-- **Constant-step regime of U-CS (cleared-denominator form).** Under `IsSubgradOracleOn f h f'`
and `IsHybridOracleOn h f' Mf Lf`, whenever `(4 * Mf ^ 2 + εBar * Lf) * lam₀ ≤ (1 - χ) ^ 2 * εBar`,
every step of `ucsIterState` accepts with `lam = lam₀` and `backtrackCount = 0`. -/
theorem ucsIterState_const_of_mul_lam_le
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : h x₀ ≠ ⊤)
    {χ εBar lam₀ : ℝ} (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hε : 0 < εBar) (hlam₀ : 0 < lam₀)
    (hle : (4 * Mf ^ 2 + εBar * Lf) * lam₀ ≤ (1 - χ) ^ 2 * εBar) (t : ℕ) :
    (ucsIterState f h f' χ εBar x₀ lam₀ t).lam = lam₀ ∧
      (ucsIterState f h f' χ εBar x₀ lam₀ t).backtrackCount = 0 ∧
      (ucsIterState f h f' χ εBar x₀ lam₀ t).acceptedCount = t := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨hlam_eq, hbt_eq, hacc_eq⟩ := ih
    rw [ucsIterState_succ]
    set s := ucsIterState f h f' χ εBar x₀ lam₀ t
    have hacc : ucsStepAccepted f f' s.xCenter
        (ucsTrialPoint f h f' s.xCenter s.lam) χ εBar s.lam := by
      rw [hlam_eq]
      exact ucsStepAccepted_of_mul_lam_le horacle hhyb
        (h_ucsIterState_xCenter_ne_top horacle χ εBar hx₀ hlam₀ t)
        (h_ucsTrialPoint_ne_top horacle s.xCenter hlam₀) hχ0 hχ1 hε hlam₀ hle
    rw [ucsNextState_of_accepted hacc]
    exact ⟨hlam_eq, hbt_eq, congrArg (· + 1) hacc_eq⟩

/-- **Constant-step regime of U-CS at the threshold step size.** When `0 < Mf ∨ 0 < Lf` and
`lam₀ = (1 - χ) ^ 2 * εBar / (4 * Mf ^ 2 + εBar * Lf)`, `ucsIterState` keeps `lam = lam₀` and
`backtrackCount = 0` for all `t : ℕ`. -/
theorem ucsIterState_const_of_lam_eq
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : h x₀ ≠ ⊤)
    {χ εBar lam₀ : ℝ} (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hε : 0 < εBar)
    (hpos : 0 < Mf ∨ 0 < Lf)
    (hlam₀_eq : lam₀ = (1 - χ) ^ 2 * εBar / (4 * Mf ^ 2 + εBar * Lf)) (t : ℕ) :
    (ucsIterState f h f' χ εBar x₀ lam₀ t).lam = lam₀ ∧
      (ucsIterState f h f' χ εBar x₀ lam₀ t).backtrackCount = 0 ∧
      (ucsIterState f h f' χ εBar x₀ lam₀ t).acceptedCount = t := by
  have hden := four_mul_sq_add_mul_pos (isHybridOracleOn_iff.mp hhyb).2.1 hε hpos
  have h1χ : 0 < 1 - χ := sub_pos.2 hχ1
  have hlam₀ : 0 < lam₀ := by rw [hlam₀_eq]; positivity
  have hle : (4 * Mf ^ 2 + εBar * Lf) * lam₀ ≤ (1 - χ) ^ 2 * εBar := by
    rw [hlam₀_eq, mul_div_cancel₀ _ hden.ne']
  exact ucsIterState_const_of_mul_lam_le horacle hhyb hx₀ hχ0 hχ1 hε hlam₀ hle t

end SufficientStepSize

/-! ### Step-size lower bound and FSCO specialization of U-CS -/

section FSCOInstance

variable {n : ℕ}

/-- Uniform step-size lower bound `lam₀` (when `4 * Mf ^ 2 + εBar * Lf ≤ 0`) or
`min ((1 - χ) ^ 2 * εBar / (8 * Mf ^ 2 + 2 * εBar * Lf)) lam₀` guaranteed along U-CS. -/
def ucsLamLowerBound (χ εBar Mf Lf lam₀ : ℝ) : ℝ :=
  if 4 * Mf ^ 2 + εBar * Lf ≤ 0 then lam₀
  else min ((1 - χ) ^ 2 * εBar / (8 * Mf ^ 2 + 2 * εBar * Lf)) lam₀

/-- Definitional unfolding of `ucsLamLowerBound`. -/
theorem ucsLamLowerBound_def (χ εBar Mf Lf lam₀ : ℝ) :
    ucsLamLowerBound χ εBar Mf Lf lam₀ =
      if 4 * Mf ^ 2 + εBar * Lf ≤ 0 then lam₀
      else min ((1 - χ) ^ 2 * εBar / (8 * Mf ^ 2 + 2 * εBar * Lf)) lam₀ := rfl

/-- When `0 ≤ Lf`, `0 < εBar`, and `0 < Mf ∨ 0 < Lf`, `ucsLamLowerBound` equals
`min ((1 - χ) ^ 2 * εBar / (8 * Mf ^ 2 + 2 * εBar * Lf)) lam₀`. -/
theorem ucsLamLowerBound_of_pos {Mf Lf εBar : ℝ}
    (hLf : 0 ≤ Lf) (hε : 0 < εBar) (hpos : 0 < Mf ∨ 0 < Lf) (χ lam₀ : ℝ) :
    ucsLamLowerBound χ εBar Mf Lf lam₀ =
      min ((1 - χ) ^ 2 * εBar / (8 * Mf ^ 2 + 2 * εBar * Lf)) lam₀ := by
  simp only [ucsLamLowerBound_def, not_le.mpr (four_mul_sq_add_mul_pos hLf hε hpos), ↓reduceIte]

private lemma ucsLamLowerBound_le_lam₀ (χ εBar Mf Lf lam₀ : ℝ) :
    ucsLamLowerBound χ εBar Mf Lf lam₀ ≤ lam₀ := by
  rw [ucsLamLowerBound_def]; split_ifs; exacts [le_rfl, min_le_right _ _]

/-- Strict positivity of `ucsLamLowerBound` whenever `χ < 1`, `0 < εBar`, and `0 < lam₀`. -/
theorem ucsLamLowerBound_pos {χ εBar lam₀ : ℝ}
    (hχ1 : χ < 1) (hε : 0 < εBar) (hlam₀ : 0 < lam₀) (Mf Lf : ℝ) :
    0 < ucsLamLowerBound χ εBar Mf Lf lam₀ := by
  rw [ucsLamLowerBound_def]
  split_ifs with hle
  · exact hlam₀
  · have hden : 0 < 8 * Mf ^ 2 + 2 * εBar * Lf := by linarith [lt_of_not_ge hle]
    have h1χ : 0 < 1 - χ := sub_pos.2 hχ1
    exact lt_min (by positivity) hlam₀

private lemma ucsLamLowerBound_le_half_of_not_accepted
    {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Mf Lf : ℝ}
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    {xPrev : EuclideanSpace ℝ (Fin n)} (hxPrev : h xPrev ≠ ⊤)
    {χ εBar lam : ℝ} (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hε : 0 < εBar) (hlam : 0 < lam)
    (lam₀ : ℝ)
    (hrej : ¬ ucsStepAccepted f f' xPrev (ucsTrialPoint f h f' xPrev lam) χ εBar lam) :
    ucsLamLowerBound χ εBar Mf Lf lam₀ ≤ lam / 2 := by
  have hgt : (1 - χ) ^ 2 * εBar < (4 * Mf ^ 2 + εBar * Lf) * lam := by
    by_contra hle; push Not at hle
    exact hrej (ucsStepAccepted_of_mul_lam_le horacle hhyb hxPrev
      (h_ucsTrialPoint_ne_top horacle xPrev hlam) hχ0 hχ1 hε hlam hle)
  have h1χ : 0 < 1 - χ := sub_pos.2 hχ1
  have hden4_pos : 0 < 4 * Mf ^ 2 + εBar * Lf :=
    pos_of_mul_pos_left ((by positivity : 0 < (1 - χ) ^ 2 * εBar).trans hgt) hlam.le
  have hden8_pos : 0 < 8 * Mf ^ 2 + 2 * εBar * Lf := by linarith
  have hdiv_lt : (1 - χ) ^ 2 * εBar / (8 * Mf ^ 2 + 2 * εBar * Lf) < lam / 2 := by
    rw [div_lt_div_iff₀ hden8_pos zero_lt_two]; linarith
  simp only [ucsLamLowerBound_def, not_le.mpr hden4_pos, ↓reduceIte]
  exact (min_le_left _ _).trans hdiv_lt.le

/-- Specification of a `K`-iteration accepted-step sequence `(xHat, lamSeq)` with per-iteration
backtracking counts `bSeq` produced by U-CS from `(xHat 0, lam₀)`. -/
def IsUCSExecution (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (χ εBar lam₀ : ℝ) (K : ℕ)
    (xHat : ℕ → EuclideanSpace ℝ (Fin n)) (lamSeq : ℕ → ℝ) (bSeq : ℕ → ℕ) : Prop :=
  h (xHat 0) ≠ ⊤ ∧ 0 ≤ χ ∧ χ < 1 ∧ 0 < lam₀ ∧ 0 < εBar ∧ lamSeq 0 = lam₀ ∧
    ∀ k ∈ Finset.Icc 1 K,
      (∀ j < bSeq k, ¬ ucsStepAccepted f f' (xHat (k - 1))
        (ucsTrialPoint f h f' (xHat (k - 1)) (lamSeq (k - 1) / (2 : ℝ) ^ j))
        χ εBar (lamSeq (k - 1) / (2 : ℝ) ^ j)) ∧
      lamSeq k = lamSeq (k - 1) / (2 : ℝ) ^ bSeq k ∧
      xHat k = ucsTrialPoint f h f' (xHat (k - 1)) (lamSeq k) ∧
      ucsStepAccepted f f' (xHat (k - 1)) (xHat k) χ εBar (lamSeq k)

/-- Definitional unfolding of `IsUCSExecution`. -/
theorem isUCSExecution_def (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (χ εBar lam₀ : ℝ) (K : ℕ)
    (xHat : ℕ → EuclideanSpace ℝ (Fin n)) (lamSeq : ℕ → ℝ) (bSeq : ℕ → ℕ) :
    IsUCSExecution f h f' χ εBar lam₀ K xHat lamSeq bSeq =
      (h (xHat 0) ≠ ⊤ ∧ 0 ≤ χ ∧ χ < 1 ∧ 0 < lam₀ ∧ 0 < εBar ∧ lamSeq 0 = lam₀ ∧
        ∀ k ∈ Finset.Icc 1 K,
          (∀ j < bSeq k, ¬ ucsStepAccepted f f' (xHat (k - 1))
            (ucsTrialPoint f h f' (xHat (k - 1)) (lamSeq (k - 1) / (2 : ℝ) ^ j))
            χ εBar (lamSeq (k - 1) / (2 : ℝ) ^ j)) ∧
          lamSeq k = lamSeq (k - 1) / (2 : ℝ) ^ bSeq k ∧
          xHat k = ucsTrialPoint f h f' (xHat (k - 1)) (lamSeq k) ∧
          ucsStepAccepted f f' (xHat (k - 1)) (xHat k) χ εBar (lamSeq k)) := rfl

@[simp, grind =]
theorem isUCSExecution_iff {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {χ εBar lam₀ : ℝ} {K : ℕ}
    {xHat : ℕ → EuclideanSpace ℝ (Fin n)} {lamSeq : ℕ → ℝ} {bSeq : ℕ → ℕ} :
    IsUCSExecution f h f' χ εBar lam₀ K xHat lamSeq bSeq ↔
      h (xHat 0) ≠ ⊤ ∧ 0 ≤ χ ∧ χ < 1 ∧ 0 < lam₀ ∧ 0 < εBar ∧ lamSeq 0 = lam₀ ∧
        ∀ k ∈ Finset.Icc 1 K,
          (∀ j < bSeq k, ¬ ucsStepAccepted f f' (xHat (k - 1))
            (ucsTrialPoint f h f' (xHat (k - 1)) (lamSeq (k - 1) / (2 : ℝ) ^ j))
            χ εBar (lamSeq (k - 1) / (2 : ℝ) ^ j)) ∧
          lamSeq k = lamSeq (k - 1) / (2 : ℝ) ^ bSeq k ∧
          xHat k = ucsTrialPoint f h f' (xHat (k - 1)) (lamSeq k) ∧
          ucsStepAccepted f f' (xHat (k - 1)) (xHat k) χ εBar (lamSeq k) := Iff.rfl

section ExecutionProps

variable {f h : EuclideanSpace ℝ (Fin n) → EReal}
  {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {χ εBar lam₀ : ℝ} {K : ℕ}
  {xHat : ℕ → EuclideanSpace ℝ (Fin n)} {lamSeq : ℕ → ℝ} {bSeq : ℕ → ℕ}

/-- Closed-form cumulative halving identity `lamSeq k = lam₀ / 2 ^ (∑ i ∈ Icc 1 k, bSeq i)` along
any `IsUCSExecution`. -/
theorem IsUCSExecution.lamSeq_eq_div_pow
    (hexec : IsUCSExecution f h f' χ εBar lam₀ K xHat lamSeq bSeq) {k : ℕ} (hk : k ≤ K) :
    lamSeq k = lam₀ / (2 : ℝ) ^ (∑ i ∈ Finset.Icc 1 k, bSeq i) := by
  have ⟨_, _, _, _, _, hlam0, hsteps⟩ := hexec
  induction k with
  | zero => simp [hlam0]
  | succ m ih =>
    have hm : m ≤ K := Nat.le_of_succ_le hk
    have hstep := (hsteps (m + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 m, hk⟩)).2.1
    rw [Nat.add_sub_cancel] at hstep
    rw [hstep, ih hm, Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), pow_add, div_div]

private lemma IsUCSExecution.lamSeq_pos
    (hexec : IsUCSExecution f h f' χ εBar lam₀ K xHat lamSeq bSeq) {k : ℕ} (hk : k ≤ K) :
    0 < lamSeq k := by
  rw [hexec.lamSeq_eq_div_pow hk]; have := hexec.2.2.2.1; positivity

private lemma IsUCSExecution.h_xHat_ne_top
    (hexec : IsUCSExecution f h f' χ εBar lam₀ K xHat lamSeq bSeq)
    (horacle : IsSubgradOracleOn f h f') {k : ℕ} (hk : k ≤ K) :
    h (xHat k) ≠ ⊤ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact hexec.1
  · have hmem : k ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hk_pos, hk⟩
    rw [(hexec.2.2.2.2.2.2 k hmem).2.2.1]
    exact h_ucsTrialPoint_ne_top horacle (xHat (k - 1)) (hexec.lamSeq_pos hk)

/-- **Accepted step-size monotonicity (one-step form).** Along any `IsUCSExecution`,
`lamSeq k ≤ lamSeq (k - 1)` for all `k ∈ Finset.Icc 1 K`. -/
theorem IsUCSExecution.lamSeq_le_pred
    (hexec : IsUCSExecution f h f' χ εBar lam₀ K xHat lamSeq bSeq)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 K) :
    lamSeq k ≤ lamSeq (k - 1) := by
  have hk_prev : k - 1 ≤ K := Nat.sub_le_of_le_add (by linarith [(Finset.mem_Icc.mp hk).2])
  rw [(hexec.2.2.2.2.2.2 k hk).2.1]
  exact div_le_self (hexec.lamSeq_pos hk_prev).le (one_le_pow₀ (by norm_num))

/-- **Accepted step-size monotonicity (`AntitoneOn` form).** Along any `IsUCSExecution`, `lamSeq`
is non-increasing on `{0, ..., K}`. -/
theorem IsUCSExecution.antitoneOn_lamSeq
    (hexec : IsUCSExecution f h f' χ εBar lam₀ K xHat lamSeq bSeq) :
    AntitoneOn lamSeq (Set.Iic K) := by
  intro i hi j hj hij
  rw [Set.mem_Iic] at hi hj
  rw [hexec.lamSeq_eq_div_pow hi, hexec.lamSeq_eq_div_pow hj]
  have hsum : ∑ l ∈ Finset.Icc 1 i, bSeq l ≤ ∑ l ∈ Finset.Icc 1 j, bSeq l :=
    Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hij)
  exact div_le_div_of_nonneg_left hexec.2.2.2.1.le (by positivity)
    (pow_le_pow_right₀ (by norm_num) hsum)

/-- **Subproblem optimality, line-search acceptance, and uniform step-size lower bound along
`IsUCSExecution`.** Under `IsSubgradOracleOn f h f'` and `IsHybridOracleOn h f' Mf Lf`, every
accepted iteration `k ∈ Finset.Icc 1 K` satisfies subproblem global minimality,
`ucsStepAccepted`, and `ucsLamLowerBound χ εBar Mf Lf lam₀ ≤ lamSeq k`. -/
theorem IsUCSExecution.subproblem_and_lam_bounds {Mf Lf : ℝ}
    (hexec : IsUCSExecution f h f' χ εBar lam₀ K xHat lamSeq bSeq)
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf) :
    (∀ k ≤ K, ucsLamLowerBound χ εBar Mf Lf lam₀ ≤ lamSeq k) ∧
      ∀ k ∈ Finset.Icc 1 K,
        (∀ u : EuclideanSpace ℝ (Fin n),
          ucsLinearModel f h f' (xHat (k - 1)) (xHat k) +
              ((‖xHat k - xHat (k - 1)‖ ^ 2 / (2 * lamSeq k) : ℝ) : EReal) ≤
            ucsLinearModel f h f' (xHat (k - 1)) u +
              ((‖u - xHat (k - 1)‖ ^ 2 / (2 * lamSeq k) : ℝ) : EReal)) ∧
        ucsStepAccepted f f' (xHat (k - 1)) (xHat k) χ εBar (lamSeq k) ∧
        ucsLamLowerBound χ εBar Mf Lf lam₀ ≤ lamSeq k := by
  have hh := (isSubgradOracleOn_iff.mp horacle).2.1
  have ⟨_, hχ0, hχ1, _, hε, hlam0, hsteps⟩ := hexec
  have hlow_all : ∀ k ≤ K, ucsLamLowerBound χ εBar Mf Lf lam₀ ≤ lamSeq k := by
    intro k hk
    induction k with
    | zero => rw [hlam0]; exact ucsLamLowerBound_le_lam₀ χ εBar Mf Lf lam₀
    | succ m ih =>
      have hm : m ≤ K := Nat.le_of_succ_le hk
      obtain ⟨hrej_all, hlam_eq, _, _⟩ :=
        hsteps (m + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 m, hk⟩)
      rw [Nat.add_sub_cancel] at hrej_all hlam_eq
      rcases Nat.eq_zero_or_pos (bSeq (m + 1)) with hb0 | hb_pos
      · rw [hlam_eq, hb0, pow_zero, div_one]; exact ih hm
      · let j := bSeq (m + 1) - 1
        let lamPrev := lamSeq m / (2 : ℝ) ^ j
        have hlamPrev_pos : 0 < lamPrev := div_pos (hexec.lamSeq_pos hm) (by positivity)
        have hlam_half : lamSeq (m + 1) = lamPrev / 2 := by
          dsimp only [lamPrev]; rw [hlam_eq, div_div, ← pow_succ, Nat.sub_add_cancel hb_pos]
        rw [hlam_half]
        exact ucsLamLowerBound_le_half_of_not_accepted horacle hhyb
          (hexec.h_xHat_ne_top horacle hm) hχ0 hχ1 hε hlamPrev_pos lam₀
          (hrej_all j (Nat.sub_lt hb_pos zero_lt_one))
  refine ⟨hlow_all, fun k hk ↦ ?_⟩
  obtain ⟨_, _, hx_eq, hacc⟩ := hsteps k hk
  have hk_le : k ≤ K := (Finset.mem_Icc.mp hk).2
  refine ⟨fun u ↦ ?_, hacc, hlow_all k hk_le⟩
  rw [hx_eq]
  exact ucsTrialPoint_isMin f hh f' (xHat (k - 1)) (hexec.lamSeq_pos hk_le) u

/-- **U-CS as a special case of FSCO (`IsUCSExecution` form).** Under `IsSubgradOracleOn f h f'`
and `IsHybridOracleOn h f' Mf Lf`, any `IsUCSExecution` forms an `IsFSCOExecution` on `f + h` with
`yHat = xHat`, models `ΓHat k = ucsLinearModel f h f' (xHat (k - 1))`, and step-size lower bound
`ucsLamLowerBound χ εBar Mf Lf lam₀ ≤ lamSeq k`. -/
theorem IsUCSExecution.isFSCOExecution {Mf Lf : ℝ}
    (hexec : IsUCSExecution f h f' χ εBar lam₀ K xHat lamSeq bSeq)
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf) :
    IsFSCOExecution (f + h) χ εBar K xHat xHat
        (fun k ↦ ucsLinearModel f h f' (xHat (k - 1))) lamSeq ∧
      ∀ k ∈ Finset.Icc 1 K, ucsLamLowerBound χ εBar Mf Lf lam₀ ≤ lamSeq k := by
  obtain ⟨hlow_all, _⟩ := hexec.subproblem_and_lam_bounds horacle hhyb
  have ⟨hx0, hχ0, hχ1, _, hε, _, hsteps⟩ := hexec
  have hadd0 : (f + h) (xHat 0) ≠ ⊤ :=
    EReal.add_ne_top ((isSubgradOracleOn_iff.mp horacle).2.2.1 hx0) hx0
  refine ⟨⟨hadd0, hχ0, hχ1, hε.le, fun k hk ↦ ?_⟩, fun k hk ↦ hlow_all k (Finset.mem_Icc.mp hk).2⟩
  obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
  have hk_prev : k - 1 ≤ K := Nat.sub_le_of_le_add (by omega)
  obtain ⟨_, _, hx_eq, hacc⟩ := hsteps k hk
  rw [hx_eq] at hacc ⊢
  exact isFSCOStep_of_ucsStepAccepted horacle (hexec.h_xHat_ne_top horacle hk_prev)
    hχ0 hχ1 hε.le (hexec.lamSeq_pos hkK) hacc

end ExecutionProps

section IterStateTraceDefs

variable (f h : EuclideanSpace ℝ (Fin n) → EReal)
  (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  (χ εBar : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ : ℝ)

/-- Accepted proximal centers `xHat 0, ..., xHat K` (`K = (ucsIterState ... t).acceptedCount`)
extracted from the first `t` transitions of `ucsIterState`, extended by
`(ucsIterState ... t).xCenter` for indices `≥ K`. -/
def ucsAcceptedIter : ℕ → ℕ → EuclideanSpace ℝ (Fin n)
  | 0, _ => x₀
  | t + 1, k => by
    classical
    let s := ucsIterState f h f' χ εBar x₀ lam₀ t
    let x := ucsTrialPoint f h f' s.xCenter s.lam
    exact if ucsStepAccepted f f' s.xCenter x χ εBar s.lam then
      if k ≤ s.acceptedCount then ucsAcceptedIter t k else x
    else ucsAcceptedIter t k

/-- Accepted proximal step sizes `lamSeq 1, ..., lamSeq K`
(`K = (ucsIterState ... t).acceptedCount`) extracted from the first `t` transitions of
`ucsIterState`, with `lamSeq 0 = lam₀` and extended by `(ucsIterState ... t).lam` for `k > K`. -/
def ucsAcceptedLam : ℕ → ℕ → ℝ
  | 0, _ => lam₀
  | t + 1, k => by
    classical
    let s := ucsIterState f h f' χ εBar x₀ lam₀ t
    let x := ucsTrialPoint f h f' s.xCenter s.lam
    exact if ucsStepAccepted f f' s.xCenter x χ εBar s.lam then ucsAcceptedLam t k
    else if k ≤ s.acceptedCount then ucsAcceptedLam t k else s.lam / 2

private def ucsTrailingBacktracks : ℕ → ℕ
  | 0 => 0
  | t + 1 => by
    classical
    let s := ucsIterState f h f' χ εBar x₀ lam₀ t
    let x := ucsTrialPoint f h f' s.xCenter s.lam
    exact if ucsStepAccepted f f' s.xCenter x χ εBar s.lam then 0
    else ucsTrailingBacktracks t + 1

private def ucsAcceptedBacktracks : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, k => by
    classical
    let s := ucsIterState f h f' χ εBar x₀ lam₀ t
    let x := ucsTrialPoint f h f' s.xCenter s.lam
    exact if ucsStepAccepted f f' s.xCenter x χ εBar s.lam then
      if k = s.acceptedCount + 1 then ucsTrailingBacktracks f h f' χ εBar x₀ lam₀ t
      else ucsAcceptedBacktracks t k
    else ucsAcceptedBacktracks t k

private lemma ucsIterState_trace_invariants (t : ℕ) :
    let s := ucsIterState f h f' χ εBar x₀ lam₀ t
    let K := s.acceptedCount
    let xHat := ucsAcceptedIter f h f' χ εBar x₀ lam₀ t
    let lamSeq := ucsAcceptedLam f h f' χ εBar x₀ lam₀ t
    let bSeq := ucsAcceptedBacktracks f h f' χ εBar x₀ lam₀ t
    let bTail := ucsTrailingBacktracks f h f' χ εBar x₀ lam₀ t
    xHat 0 = x₀ ∧ lamSeq 0 = lam₀ ∧ (∀ k ≥ K, xHat k = s.xCenter) ∧
      (∀ k > K, lamSeq k = s.lam) ∧ (∑ k ∈ Finset.Icc 1 K, bSeq k) + bTail = s.backtrackCount ∧
      s.lam = lamSeq K / (2 : ℝ) ^ bTail ∧
      (∀ j < bTail, ¬ ucsStepAccepted f f' (xHat K)
        (ucsTrialPoint f h f' (xHat K) (lamSeq K / (2 : ℝ) ^ j)) χ εBar (lamSeq K / (2 : ℝ) ^ j)) ∧
      (∀ k ∈ Finset.Icc 1 K,
        (∃ u < t, xHat k = ucsTrialPoint f h f'
          (ucsIterState f h f' χ εBar x₀ lam₀ u).xCenter
          (ucsIterState f h f' χ εBar x₀ lam₀ u).lam) ∧
        (∀ j < bSeq k, ¬ ucsStepAccepted f f' (xHat (k - 1))
          (ucsTrialPoint f h f' (xHat (k - 1)) (lamSeq (k - 1) / (2 : ℝ) ^ j))
          χ εBar (lamSeq (k - 1) / (2 : ℝ) ^ j)) ∧
        lamSeq k = lamSeq (k - 1) / (2 : ℝ) ^ bSeq k ∧
        xHat k = ucsTrialPoint f h f' (xHat (k - 1)) (lamSeq k) ∧
        ucsStepAccepted f f' (xHat (k - 1)) (xHat k) χ εBar (lamSeq k)) := by
  induction t with
  | zero => simp [ucsAcceptedIter, ucsAcceptedLam, ucsAcceptedBacktracks, ucsTrailingBacktracks]
  | succ t ih =>
    dsimp only at ih ⊢
    set s := ucsIterState f h f' χ εBar x₀ lam₀ t with hs_def
    set K := s.acceptedCount with hK_def
    set x := ucsTrialPoint f h f' s.xCenter s.lam with hx_def
    set xHat := ucsAcceptedIter f h f' χ εBar x₀ lam₀ t with hxHat_def
    set lamSeq := ucsAcceptedLam f h f' χ εBar x₀ lam₀ t with hlamSeq_def
    set bSeq := ucsAcceptedBacktracks f h f' χ εBar x₀ lam₀ t with hbSeq_def
    set bTail := ucsTrailingBacktracks f h f' χ εBar x₀ lam₀ t with hbTail_def
    obtain ⟨hx0, hlam0, hx_ge, hlam_gt, hbt_sum, hslam, htail_rej, hsteps⟩ := ih
    by_cases hacc : ucsStepAccepted f f' s.xCenter x χ εBar s.lam
    · rw [show ucsIterState f h f' χ εBar x₀ lam₀ (t + 1) = ⟨x, s.lam, K + 1, s.backtrackCount⟩ by
          rw [ucsIterState_succ, ← hs_def, ucsNextState_of_accepted hacc],
        show ucsAcceptedIter f h f' χ εBar x₀ lam₀ (t + 1) =
            fun k ↦ if k ≤ K then xHat k else x by
          ext k; dsimp only [ucsAcceptedIter]
          rw [← hs_def, ← hx_def, ← hK_def, ← hxHat_def]; simp only [hacc, ↓reduceIte],
        show ucsAcceptedLam f h f' χ εBar x₀ lam₀ (t + 1) = lamSeq by
          ext k; dsimp only [ucsAcceptedLam]
          rw [← hs_def, ← hx_def, ← hlamSeq_def]; simp only [hacc, ↓reduceIte],
        show ucsTrailingBacktracks f h f' χ εBar x₀ lam₀ (t + 1) = 0 by
          dsimp only [ucsTrailingBacktracks]; rw [← hs_def, ← hx_def]; simp only [hacc, ↓reduceIte],
        show ucsAcceptedBacktracks f h f' χ εBar x₀ lam₀ (t + 1) =
            fun k ↦ if k = K + 1 then bTail else bSeq k by
          ext k; dsimp only [ucsAcceptedBacktracks]
          rw [← hs_def, ← hx_def, ← hK_def, ← hbTail_def, ← hbSeq_def]
          simp only [hacc, ↓reduceIte]]
      dsimp only
      refine ⟨by simp only [Nat.zero_le, ↓reduceIte, hx0], hlam0, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k hk; simp only [show ¬ k ≤ K by omega, ↓reduceIte]
      · intro k hk; exact hlam_gt k (by omega)
      · rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 K), add_zero]; simp only [↓reduceIte]
        have hsum_congr : ∑ k ∈ Finset.Icc 1 K, (if k = K + 1 then bTail else bSeq k) =
            ∑ k ∈ Finset.Icc 1 K, bSeq k := Finset.sum_congr rfl fun k hk ↦ by
          simp only [show k ≠ K + 1 by linarith [(Finset.mem_Icc.mp hk).2], ↓reduceIte]
        rw [hsum_congr]; exact hbt_sum
      · rw [pow_zero, div_one, hlam_gt (K + 1) (by omega)]
      · intro j hj; exact False.elim (Nat.not_lt_zero j hj)
      · intro k hk
        obtain ⟨hk1, hk_le⟩ := Finset.mem_Icc.mp hk
        rcases lt_or_eq_of_le hk_le with hk_lt | rfl
        · have hkK : k ≤ K := Nat.le_of_lt_succ hk_lt
          simp only [show k ≠ K + 1 by omega, hkK, show k - 1 ≤ K by omega, ↓reduceIte]
          obtain ⟨⟨u, hu, hxu⟩, hrest⟩ := hsteps k (Finset.mem_Icc.mpr ⟨hk1, hkK⟩)
          exact ⟨⟨u, Nat.lt_succ_of_lt hu, hxu⟩, hrest⟩
        · simp only [Nat.add_sub_cancel, le_rfl, show ¬ K + 1 ≤ K by omega, ↓reduceIte]
          have hxK : xHat K = s.xCenter := hx_ge K le_rfl
          have hlamK1 : lamSeq (K + 1) = s.lam := hlam_gt (K + 1) (by omega)
          exact ⟨⟨t, Nat.lt_succ_self t, by rw [← hs_def, ← hx_def]⟩,
            htail_rej, hlamK1.trans hslam, by rw [hxK, hlamK1], by rw [hxK, hlamK1]; exact hacc⟩
    · rw [show ucsIterState f h f' χ εBar x₀ lam₀ (t + 1) =
            ⟨s.xCenter, s.lam / 2, K, s.backtrackCount + 1⟩ by
          rw [ucsIterState_succ, ← hs_def, ucsNextState_of_not_accepted hacc],
        show ucsAcceptedIter f h f' χ εBar x₀ lam₀ (t + 1) = xHat by
          ext k; dsimp only [ucsAcceptedIter]
          rw [← hs_def, ← hx_def, ← hxHat_def]; simp only [hacc, ↓reduceIte],
        show ucsAcceptedLam f h f' χ εBar x₀ lam₀ (t + 1) =
            fun k ↦ if k ≤ K then lamSeq k else s.lam / 2 by
          ext k; dsimp only [ucsAcceptedLam]
          rw [← hs_def, ← hx_def, ← hK_def, ← hlamSeq_def]; simp only [hacc, ↓reduceIte],
        show ucsTrailingBacktracks f h f' χ εBar x₀ lam₀ (t + 1) = bTail + 1 by
          dsimp only [ucsTrailingBacktracks]
          rw [← hs_def, ← hx_def, ← hbTail_def]; simp only [hacc, ↓reduceIte],
        show ucsAcceptedBacktracks f h f' χ εBar x₀ lam₀ (t + 1) = bSeq by
          ext k; dsimp only [ucsAcceptedBacktracks]
          rw [← hs_def, ← hx_def, ← hbSeq_def]; simp only [hacc, ↓reduceIte]]
      dsimp only
      refine ⟨hx0, by simp only [Nat.zero_le, ↓reduceIte, hlam0], hx_ge, ?_, by omega, ?_, ?_, ?_⟩
      · intro k hk; simp only [show ¬ k ≤ K by omega, ↓reduceIte]
      · simp only [le_rfl, ↓reduceIte, pow_succ, ← div_div, ← hslam]
      · intro j hj; simp only [le_rfl, ↓reduceIte]
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj_lt | rfl
        · exact htail_rej j hj_lt
        · rw [hx_ge K le_rfl, ← hslam]; exact hacc
      · intro k hk
        obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
        simp only [hkK, show k - 1 ≤ K by omega, ↓reduceIte]
        obtain ⟨⟨u, hu, hxu⟩, hrest⟩ := hsteps k hk
        exact ⟨⟨u, Nat.lt_succ_of_lt hu, hxu⟩, hrest⟩

end IterStateTraceDefs

/-- **Global antitonicity of `ucsAcceptedLam` across all indices `k : ℕ`** whenever `0 < lam₀`. -/
theorem ucsAcceptedLam_antitone (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (χ εBar : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (t : ℕ) :
    Antitone (ucsAcceptedLam f h f' χ εBar x₀ lam₀ t) := by
  have hinv := ucsIterState_trace_invariants f h f' χ εBar x₀ lam₀ t
  dsimp only at hinv
  set K := (ucsIterState f h f' χ εBar x₀ lam₀ t).acceptedCount
  set lamSeq := ucsAcceptedLam f h f' χ εBar x₀ lam₀ t
  obtain ⟨_, hlam0, _, hlam_gt, _, hslam, _, hsteps⟩ := hinv
  have hpos : ∀ k ≤ K, 0 < lamSeq k := fun k hk ↦ by
    induction k with
    | zero => rw [hlam0]; exact hlam₀
    | succ m ih =>
      have heq := (hsteps (m + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 m, hk⟩)).2.2.1
      rw [Nat.add_sub_cancel] at heq; rw [heq]
      exact div_pos (ih (Nat.le_of_succ_le hk)) (by positivity)
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rcases lt_trichotomy k K with hk_lt | rfl | hk_gt
  · have heq := (hsteps (k + 1)
      (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 k, Nat.succ_le_of_lt hk_lt⟩)).2.2.1
    rw [Nat.add_sub_cancel] at heq; rw [heq]
    exact div_le_self (hpos k hk_lt.le).le (one_le_pow₀ (by norm_num))
  · rw [hlam_gt (K + 1) (Nat.lt_succ_self K), hslam]
    exact div_le_self (hpos K le_rfl).le (one_le_pow₀ (by norm_num))
  · rw [hlam_gt (k + 1) (Nat.lt_succ_of_lt hk_gt), hlam_gt k hk_gt]

section IterStateFSCO

variable {f h : EuclideanSpace ℝ (Fin n) → EReal}
  {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Mf Lf : ℝ}

private theorem isUCSExecution_ucsIterState_aux {χ εBar lam₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : h x₀ ≠ ⊤) (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hlam₀ : 0 < lam₀) (hε : 0 < εBar) (t : ℕ) :
    IsUCSExecution f h f' χ εBar lam₀
      (ucsIterState f h f' χ εBar x₀ lam₀ t).acceptedCount
      (ucsAcceptedIter f h f' χ εBar x₀ lam₀ t)
      (ucsAcceptedLam f h f' χ εBar x₀ lam₀ t)
      (ucsAcceptedBacktracks f h f' χ εBar x₀ lam₀ t) := by
  obtain ⟨hx0, hlam0, _, _, _, _, _, hsteps⟩ :=
    ucsIterState_trace_invariants f h f' χ εBar x₀ lam₀ t
  exact ⟨hx0.symm ▸ hx₀, hχ0, hχ1, hlam₀, hε, hlam0, fun k hk ↦ (hsteps k hk).2⟩

/-- At every step `t`, there exist backtracking counts `bSeq` witnessing that the extracted
`(ucsAcceptedIter, ucsAcceptedLam)` prefix of `ucsIterState` satisfies `IsUCSExecution`. -/
theorem exists_isUCSExecution_ucsIterState {χ εBar lam₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : h x₀ ≠ ⊤) (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hlam₀ : 0 < lam₀) (hε : 0 < εBar) (t : ℕ) :
    ∃ bSeq : ℕ → ℕ, IsUCSExecution f h f' χ εBar lam₀
      (ucsIterState f h f' χ εBar x₀ lam₀ t).acceptedCount
      (ucsAcceptedIter f h f' χ εBar x₀ lam₀ t)
      (ucsAcceptedLam f h f' χ εBar x₀ lam₀ t) bSeq :=
  ⟨ucsAcceptedBacktracks f h f' χ εBar x₀ lam₀ t,
    isUCSExecution_ucsIterState_aux hx₀ hχ0 hχ1 hlam₀ hε t⟩

/-- **Uniform positive step-size lower bound along `ucsIterState`.** At every transition `t : ℕ`,
`ucsLamLowerBound χ εBar Mf Lf lam₀ ≤ (ucsIterState f h f' χ εBar x₀ lam₀ t).lam`. -/
theorem ucsIterState_lam_ge_ucsLamLowerBound
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : h x₀ ≠ ⊤)
    {χ εBar lam₀ : ℝ} (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hε : 0 < εBar) (hlam₀ : 0 < lam₀) (t : ℕ) :
    ucsLamLowerBound χ εBar Mf Lf lam₀ ≤ (ucsIterState f h f' χ εBar x₀ lam₀ t).lam := by
  induction t with
  | zero => simpa using ucsLamLowerBound_le_lam₀ χ εBar Mf Lf lam₀
  | succ t ih =>
    rw [ucsIterState_succ]
    set s := ucsIterState f h f' χ εBar x₀ lam₀ t
    have hlam_pos : 0 < s.lam := ucsIterState_lam_pos f h f' χ εBar x₀ hlam₀ t
    have hs_dom : h s.xCenter ≠ ⊤ := h_ucsIterState_xCenter_ne_top horacle χ εBar hx₀ hlam₀ t
    by_cases hacc :
        ucsStepAccepted f f' s.xCenter (ucsTrialPoint f h f' s.xCenter s.lam) χ εBar s.lam
    · rw [ucsNextState_of_accepted hacc]; exact ih
    · rw [ucsNextState_of_not_accepted hacc]
      exact ucsLamLowerBound_le_half_of_not_accepted horacle hhyb hs_dom
        hχ0 hχ1 hε hlam_pos lam₀ hacc

/-- **Subproblem optimality, line-search acceptance, and step-size lower bound along
`ucsIterState`.** -/
theorem ucsAcceptedIter_subproblem_and_lam_bounds
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : h x₀ ≠ ⊤)
    {χ εBar lam₀ : ℝ} (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hε : 0 < εBar) (hlam₀ : 0 < lam₀) (t : ℕ) :
    let K := (ucsIterState f h f' χ εBar x₀ lam₀ t).acceptedCount
    let xHat := ucsAcceptedIter f h f' χ εBar x₀ lam₀ t
    let lamSeq := ucsAcceptedLam f h f' χ εBar x₀ lam₀ t
    ∀ k ∈ Finset.Icc 1 K,
      (∀ u : EuclideanSpace ℝ (Fin n),
        ucsLinearModel f h f' (xHat (k - 1)) (xHat k) +
            ((‖xHat k - xHat (k - 1)‖ ^ 2 / (2 * lamSeq k) : ℝ) : EReal) ≤
          ucsLinearModel f h f' (xHat (k - 1)) u +
            ((‖u - xHat (k - 1)‖ ^ 2 / (2 * lamSeq k) : ℝ) : EReal)) ∧
      ucsStepAccepted f f' (xHat (k - 1)) (xHat k) χ εBar (lamSeq k) ∧
      ucsLamLowerBound χ εBar Mf Lf lam₀ ≤ lamSeq k :=
  ((isUCSExecution_ucsIterState_aux hx₀ hχ0 hχ1 hlam₀ hε t).subproblem_and_lam_bounds
    horacle hhyb).2

/-- **Concrete FSCO instantiation by `ucsIterState`.** At every step `t`, the accepted iterates
and step sizes extracted from `ucsIterState` form an `IsFSCOExecution` on `f + h` with uniform
step-size lower bound `ucsLamLowerBound χ εBar Mf Lf lam₀`. -/
theorem isFSCOExecution_ucsIterState
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : h x₀ ≠ ⊤)
    {χ εBar lam₀ : ℝ} (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hε : 0 < εBar) (hlam₀ : 0 < lam₀) (t : ℕ) :
    let K := (ucsIterState f h f' χ εBar x₀ lam₀ t).acceptedCount
    let xHat := ucsAcceptedIter f h f' χ εBar x₀ lam₀ t
    let lamSeq := ucsAcceptedLam f h f' χ εBar x₀ lam₀ t
    IsFSCOExecution (f + h) χ εBar K xHat xHat
        (fun k ↦ ucsLinearModel f h f' (xHat (k - 1))) lamSeq ∧
      ∀ k ∈ Finset.Icc 1 K, ucsLamLowerBound χ εBar Mf Lf lam₀ ≤ lamSeq k :=
  (isUCSExecution_ucsIterState_aux hx₀ hχ0 hχ1 hlam₀ hε t).isFSCOExecution horacle hhyb

end IterStateFSCO

end FSCOInstance

/-! ### Iteration-complexity formula and universal termination of U-CS -/

section ComplexityAndTermination

variable {n : ℕ}

/-- Hybrid curvature-and-stepsize parameter
`Q(εBar) = 8 * Mf ^ 2 / (1 - χ) ^ 2 + εBar * (lam₀⁻¹ + 2 * Lf / (1 - χ) ^ 2)` governing the
reciprocal step-size lower bound and backtracking budget of U-CS. -/
def ucsQ (χ lam₀ Mf Lf εBar : ℝ) : ℝ :=
  8 * Mf ^ 2 / (1 - χ) ^ 2 + εBar * (lam₀⁻¹ + 2 * Lf / (1 - χ) ^ 2)

/-- Definitional unfolding of `ucsQ`. -/
theorem ucsQ_def (χ lam₀ Mf Lf εBar : ℝ) :
    ucsQ χ lam₀ Mf Lf εBar =
      8 * Mf ^ 2 / (1 - χ) ^ 2 + εBar * (lam₀⁻¹ + 2 * Lf / (1 - χ) ^ 2) := rfl

/-- Strict positivity of `ucsQ` whenever `0 < lam₀`, `0 ≤ Lf`, and `0 < εBar`. -/
theorem ucsQ_pos {lam₀ Lf εBar : ℝ} (hlam₀ : 0 < lam₀) (hLf : 0 ≤ Lf) (hε : 0 < εBar)
    (χ Mf : ℝ) :
    0 < ucsQ χ lam₀ Mf Lf εBar := by
  rw [ucsQ_def]
  have h1 : 0 ≤ 8 * Mf ^ 2 / (1 - χ) ^ 2 := div_nonneg (by positivity) (sq_nonneg _)
  have h2 : 0 < lam₀⁻¹ := inv_pos.2 hlam₀
  have h3 : 0 ≤ 2 * Lf / (1 - χ) ^ 2 := div_nonneg (mul_nonneg zero_le_two hLf) (sq_nonneg _)
  linarith [mul_pos hε (add_pos_of_pos_of_nonneg h2 h3)]

private lemma ucsQ_div_eq {χ lam₀ εBar : ℝ} (hχ1 : χ < 1) (hε : 0 < εBar) (Mf Lf : ℝ) :
    ucsQ χ lam₀ Mf Lf εBar / εBar =
      (8 * Mf ^ 2 + 2 * εBar * Lf) / ((1 - χ) ^ 2 * εBar) + lam₀⁻¹ := by
  rw [ucsQ_def]; field_simp [(sub_pos.2 hχ1).ne', hε.ne']; ring

private lemma lam₀_mul_ucsQ_div_eq {χ lam₀ εBar : ℝ}
    (hχ1 : χ < 1) (hlam₀ : 0 < lam₀) (hε : 0 < εBar) (Mf Lf : ℝ) :
    lam₀ * ucsQ χ lam₀ Mf Lf εBar / εBar =
      1 + lam₀ * (8 * Mf ^ 2 + 2 * εBar * Lf) / ((1 - χ) ^ 2 * εBar) := by
  rw [mul_div_assoc, ucsQ_div_eq hχ1 hε Mf Lf, mul_add, mul_inv_cancel₀ hlam₀.ne',
    add_comm, mul_div_assoc]

/-- Lower bound `εBar / ucsQ χ lam₀ Mf Lf εBar ≤ ucsLamLowerBound χ εBar Mf Lf lam₀` for
`χ < 1`, `0 < lam₀`, `0 ≤ Lf`, and `0 < εBar`. -/
theorem div_ucsQ_le_ucsLamLowerBound {χ lam₀ Lf εBar : ℝ}
    (hχ1 : χ < 1) (hlam₀ : 0 < lam₀) (hLf : 0 ≤ Lf) (hε : 0 < εBar) (Mf : ℝ) :
    εBar / ucsQ χ lam₀ Mf Lf εBar ≤ ucsLamLowerBound χ εBar Mf Lf lam₀ := by
  have h1χ : 0 < 1 - χ := sub_pos.2 hχ1
  have hnum_nonneg : 0 ≤ (8 * Mf ^ 2 + 2 * εBar * Lf) / ((1 - χ) ^ 2 * εBar) :=
    div_nonneg (by positivity) (by positivity)
  have hle_lam₀ : εBar / ucsQ χ lam₀ Mf Lf εBar ≤ lam₀ := by
    have hinv : lam₀⁻¹ ≤ ucsQ χ lam₀ Mf Lf εBar / εBar := by
      rw [ucsQ_div_eq hχ1 hε Mf Lf]; linarith
    simpa only [inv_inv, inv_div] using inv_anti₀ (inv_pos.2 hlam₀) hinv
  rw [ucsLamLowerBound_def]; split_ifs with hle
  · exact hle_lam₀
  · refine le_min ?_ hle_lam₀
    have hden_pos : 0 < 8 * Mf ^ 2 + 2 * εBar * Lf := by linarith [lt_of_not_ge hle]
    have hinv : (8 * Mf ^ 2 + 2 * εBar * Lf) / ((1 - χ) ^ 2 * εBar) ≤
        ucsQ χ lam₀ Mf Lf εBar / εBar := by
      rw [ucsQ_div_eq hχ1 hε Mf Lf]; linarith [inv_pos.2 hlam₀]
    simpa only [inv_div] using inv_anti₀ (by positivity) hinv

/-- Reciprocal step-size upper bound
`(ucsLamLowerBound χ εBar Mf Lf lam₀)⁻¹ ≤ ucsQ χ lam₀ Mf Lf εBar / εBar`. -/
theorem inv_ucsLamLowerBound_le_ucsQ_div {χ lam₀ Lf εBar : ℝ}
    (hχ1 : χ < 1) (hlam₀ : 0 < lam₀) (hLf : 0 ≤ Lf) (hε : 0 < εBar) (Mf : ℝ) :
    (ucsLamLowerBound χ εBar Mf Lf lam₀)⁻¹ ≤ ucsQ χ lam₀ Mf Lf εBar / εBar := by
  simpa only [inv_div] using inv_anti₀ (div_pos hε (ucsQ_pos hlam₀ hLf hε χ Mf))
    (div_ucsQ_le_ucsLamLowerBound hχ1 hlam₀ hLf hε Mf)

/-- Primal iteration-complexity upper bound of the U-CS method. -/
def ucsComplexityBound (χ lam₀ Mf Lf μPhi μH d₀ εBar : ℝ) : ℝ :=
  fscoComplexityBound χ (εBar / ucsQ χ lam₀ Mf Lf εBar) μPhi μH d₀ εBar +
    (Nat.ceil (2 * Real.log (lam₀ * ucsQ χ lam₀ Mf Lf εBar / εBar)) : ℝ)

/-- Definitional unfolding of `ucsComplexityBound`. -/
theorem ucsComplexityBound_def (χ lam₀ Mf Lf μPhi μH d₀ εBar : ℝ) :
    ucsComplexityBound χ lam₀ Mf Lf μPhi μH d₀ εBar =
      fscoComplexityBound χ (εBar / ucsQ χ lam₀ Mf Lf εBar) μPhi μH d₀ εBar +
        (Nat.ceil (2 * Real.log (lam₀ * ucsQ χ lam₀ Mf Lf εBar / εBar)) : ℝ) := rfl

private lemma inv_eps_div_ucsQ_mul_eq (Q μ εBar : ℝ) :
    1 / ((εBar / Q) * μ) = Q / (εBar * μ) := by
  simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring

private lemma sq_div_eps_div_ucsQ_mul_eq (d₀ Q εBar : ℝ) :
    d₀ ^ 2 / ((εBar / Q) * εBar) = d₀ ^ 2 * Q / εBar ^ 2 := by
  simp only [div_eq_mul_inv, mul_inv, inv_inv, sq]; ring

/-- Explicit expansion of `ucsComplexityBound` when `0 < μPhi`, `0 < χ`, and `0 < μH`. -/
theorem ucsComplexityBound_of_pos_pos {χ μPhi μH : ℝ}
    (hμPhi : 0 < μPhi) (hχ : 0 < χ) (hμH : 0 < μH) (lam₀ Mf Lf d₀ εBar : ℝ) :
    ucsComplexityBound χ lam₀ Mf Lf μPhi μH d₀ εBar =
      min (min ((1 / χ) * (1 + ucsQ χ lam₀ Mf Lf εBar / (εBar * μPhi)))
            (1 + ucsQ χ lam₀ Mf Lf εBar / (εBar * μH)) *
          Real.log (1 + μPhi * d₀ ^ 2 / εBar))
        (d₀ ^ 2 * ucsQ χ lam₀ Mf Lf εBar / εBar ^ 2) +
      (Nat.ceil (2 * Real.log (lam₀ * ucsQ χ lam₀ Mf Lf εBar / εBar)) : ℝ) := by
  rw [ucsComplexityBound_def, fscoComplexityBound_of_pos_pos hμPhi hχ hμH,
    inv_eps_div_ucsQ_mul_eq, inv_eps_div_ucsQ_mul_eq, sq_div_eps_div_ucsQ_mul_eq]

/-- Explicit expansion of `ucsComplexityBound` when `μPhi ≤ 0`. -/
theorem ucsComplexityBound_of_le_zero {μPhi : ℝ} (hμPhi : μPhi ≤ 0)
    (χ lam₀ Mf Lf μH d₀ εBar : ℝ) :
    ucsComplexityBound χ lam₀ Mf Lf μPhi μH d₀ εBar =
      d₀ ^ 2 * ucsQ χ lam₀ Mf Lf εBar / εBar ^ 2 +
        (Nat.ceil (2 * Real.log (lam₀ * ucsQ χ lam₀ Mf Lf εBar / εBar)) : ℝ) := by
  rw [ucsComplexityBound_def, fscoComplexityBound_of_le_zero hμPhi, sq_div_eps_div_ucsQ_mul_eq]

/-- Explicit expansion of `ucsComplexityBound` when `0 < μPhi`, `0 < χ`, and `μH ≤ 0`. -/
theorem ucsComplexityBound_of_chi_pos {χ μPhi μH : ℝ}
    (hμPhi : 0 < μPhi) (hχ : 0 < χ) (hμH : μH ≤ 0) (lam₀ Mf Lf d₀ εBar : ℝ) :
    ucsComplexityBound χ lam₀ Mf Lf μPhi μH d₀ εBar =
      min (((1 / χ) * (1 + ucsQ χ lam₀ Mf Lf εBar / (εBar * μPhi))) *
          Real.log (1 + μPhi * d₀ ^ 2 / εBar))
        (d₀ ^ 2 * ucsQ χ lam₀ Mf Lf εBar / εBar ^ 2) +
      (Nat.ceil (2 * Real.log (lam₀ * ucsQ χ lam₀ Mf Lf εBar / εBar)) : ℝ) := by
  rw [ucsComplexityBound_def, fscoComplexityBound_of_chi_pos hμPhi hχ hμH,
    inv_eps_div_ucsQ_mul_eq, sq_div_eps_div_ucsQ_mul_eq]

/-- Explicit expansion of `ucsComplexityBound` when `0 < μPhi`, `χ ≤ 0`, and `0 < μH`. -/
theorem ucsComplexityBound_of_nu_pos {χ μPhi μH : ℝ}
    (hμPhi : 0 < μPhi) (hχ : χ ≤ 0) (hμH : 0 < μH) (lam₀ Mf Lf d₀ εBar : ℝ) :
    ucsComplexityBound χ lam₀ Mf Lf μPhi μH d₀ εBar =
      min ((1 + ucsQ χ lam₀ Mf Lf εBar / (εBar * μH)) *
          Real.log (1 + μPhi * d₀ ^ 2 / εBar))
        (d₀ ^ 2 * ucsQ χ lam₀ Mf Lf εBar / εBar ^ 2) +
      (Nat.ceil (2 * Real.log (lam₀ * ucsQ χ lam₀ Mf Lf εBar / εBar)) : ℝ) := by
  rw [ucsComplexityBound_def, fscoComplexityBound_of_nu_pos hμPhi hχ hμH,
    inv_eps_div_ucsQ_mul_eq, sq_div_eps_div_ucsQ_mul_eq]

private lemma one_lt_two_mul_log_two : 1 < 2 * Real.log 2 := by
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

section TerminationProofs

variable {f h : EuclideanSpace ℝ (Fin n) → EReal}
  {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Mf Lf : ℝ}

private lemma pow_two_lt_ratio_of_backtrack
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    {xPrev : EuclideanSpace ℝ (Fin n)} (hxPrev : h xPrev ≠ ⊤)
    {χ εBar lam₀ : ℝ} (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hlam₀ : 0 < lam₀) (hε : 0 < εBar) {m : ℕ}
    (hrej : ¬ ucsStepAccepted f f' xPrev
      (ucsTrialPoint f h f' xPrev (lam₀ / (2 : ℝ) ^ m)) χ εBar (lam₀ / (2 : ℝ) ^ m)) :
    (2 : ℝ) ^ (m + 1) < lam₀ * (8 * Mf ^ 2 + 2 * εBar * Lf) / ((1 - χ) ^ 2 * εBar) := by
  let lamPrev := lam₀ / (2 : ℝ) ^ m
  have hlamPrev_pos : 0 < lamPrev := div_pos hlam₀ (by positivity)
  have hgt : (1 - χ) ^ 2 * εBar < (4 * Mf ^ 2 + εBar * Lf) * lamPrev := by
    by_contra hle; push Not at hle
    exact hrej (ucsStepAccepted_of_mul_lam_le horacle hhyb hxPrev
      (h_ucsTrialPoint_ne_top horacle xPrev hlamPrev_pos) hχ0 hχ1 hε hlamPrev_pos hle)
  have h1χ : 0 < 1 - χ := sub_pos.2 hχ1
  rw [lt_div_iff₀ (by positivity : 0 < (1 - χ) ^ 2 * εBar), pow_succ]
  linarith [mul_lt_mul_of_pos_right hgt (by positivity : (0 : ℝ) < 2 * (2 : ℝ) ^ m),
    show (4 * Mf ^ 2 + εBar * Lf) * lamPrev * (2 * (2 : ℝ) ^ m) =
      lam₀ * (8 * Mf ^ 2 + 2 * εBar * Lf) by dsimp only [lamPrev]; field_simp; ring]

private lemma exists_rej_of_sum_backtracks_pos {χ εBar lam₀ : ℝ}
    {xHat : ℕ → EuclideanSpace ℝ (Fin n)} {lamSeq : ℕ → ℝ} {bSeq : ℕ → ℕ}
    (horacle : IsSubgradOracleOn f h f') :
    ∀ {K : ℕ}, IsUCSExecution f h f' χ εBar lam₀ K xHat lamSeq bSeq →
      0 < ∑ k ∈ Finset.Icc 1 K, bSeq k →
      ∃ xPrev : EuclideanSpace ℝ (Fin n), h xPrev ≠ ⊤ ∧
        ¬ ucsStepAccepted f f' xPrev
          (ucsTrialPoint f h f' xPrev (lam₀ / (2 : ℝ) ^ ((∑ k ∈ Finset.Icc 1 K, bSeq k) - 1)))
          χ εBar (lam₀ / (2 : ℝ) ^ ((∑ k ∈ Finset.Icc 1 K, bSeq k) - 1))
  | 0, _, hpos => by simp at hpos
  | m + 1, hexec, hpos => by
    have ⟨hx0, hχ0, hχ1, hlam₀, hε, hlam0, hsteps⟩ := hexec
    rcases Nat.eq_zero_or_pos (bSeq (m + 1)) with hb0 | hb_pos
    · have hsum_eq : ∑ k ∈ Finset.Icc 1 (m + 1), bSeq k = ∑ k ∈ Finset.Icc 1 m, bSeq k := by
        rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), hb0, add_zero]
      rw [hsum_eq] at hpos ⊢
      exact exists_rej_of_sum_backtracks_pos horacle
        ⟨hx0, hχ0, hχ1, hlam₀, hε, hlam0, fun k hk ↦
          hsteps k (Finset.Icc_subset_Icc_right (Nat.le_succ m) hk)⟩ hpos
    · have hsub_eq : (∑ k ∈ Finset.Icc 1 (m + 1), bSeq k) - 1 =
          (∑ k ∈ Finset.Icc 1 m, bSeq k) + (bSeq (m + 1) - 1) := by
        rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]; omega
      refine ⟨xHat m, hexec.h_xHat_ne_top horacle (Nat.le_succ m), ?_⟩
      rw [hsub_eq, pow_add, ← div_div, ← hexec.lamSeq_eq_div_pow (Nat.le_succ m)]
      have hmem : m + 1 ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 m, le_rfl⟩
      simpa only [Nat.add_sub_cancel] using
        (hsteps (m + 1) hmem).1 (bSeq (m + 1) - 1) (Nat.sub_lt hb_pos zero_lt_one)

/-- Backtracking count upper bound along any `IsUCSExecution` with `bTail` trailing rejections. -/
theorem IsUCSExecution.backtracks_le_ceil_log {χ εBar lam₀ : ℝ} {K bTail : ℕ}
    {xHat : ℕ → EuclideanSpace ℝ (Fin n)} {lamSeq : ℕ → ℝ} {bSeq : ℕ → ℕ}
    (hexec : IsUCSExecution f h f' χ εBar lam₀ K xHat lamSeq bSeq)
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    (htail : ∀ j < bTail, ¬ ucsStepAccepted f f' (xHat K)
      (ucsTrialPoint f h f' (xHat K) (lamSeq K / (2 : ℝ) ^ j)) χ εBar (lamSeq K / (2 : ℝ) ^ j)) :
    let B := (∑ k ∈ Finset.Icc 1 K, bSeq k) + bTail
    B ≤ Nat.ceil (2 * Real.log (lam₀ * ucsQ χ lam₀ Mf Lf εBar / εBar)) ∧
      ((0 < Mf ∨ 0 < Lf) →
        B + 1 ≤ Nat.ceil (2 * Real.log (lam₀ * ucsQ χ lam₀ Mf Lf εBar / εBar))) := by
  dsimp only
  set B := (∑ k ∈ Finset.Icc 1 K, bSeq k) + bTail
  have hLf := (isHybridOracleOn_iff.mp hhyb).2.1
  have ⟨_, hχ0, hχ1, hlam₀, hε, _, _⟩ := hexec
  rcases Nat.eq_zero_or_pos B with hB0 | hB_pos
  · refine ⟨by rw [hB0]; exact Nat.zero_le _, fun hpos ↦ ?_⟩
    rw [hB0, zero_add]; refine Nat.succ_le_of_lt (Nat.lt_ceil.mpr ?_)
    rw [Nat.cast_zero, lam₀_mul_ucsQ_div_eq hχ1 hlam₀ hε Mf Lf]
    have hden8 : 0 < 8 * Mf ^ 2 + 2 * εBar * Lf := by
      linarith [four_mul_sq_add_mul_pos hLf hε hpos]
    have h1χ : 0 < 1 - χ := sub_pos.2 hχ1
    have hrat : 0 < lam₀ * (8 * Mf ^ 2 + 2 * εBar * Lf) / ((1 - χ) ^ 2 * εBar) := by positivity
    linarith [Real.log_pos (by linarith :
      1 < 1 + lam₀ * (8 * Mf ^ 2 + 2 * εBar * Lf) / ((1 - χ) ^ 2 * εBar))]
  · have hexists_rej : ∃ xPrev : EuclideanSpace ℝ (Fin n), h xPrev ≠ ⊤ ∧
        ¬ ucsStepAccepted f f' xPrev (ucsTrialPoint f h f' xPrev (lam₀ / (2 : ℝ) ^ (B - 1)))
          χ εBar (lam₀ / (2 : ℝ) ^ (B - 1)) := by
      rcases Nat.eq_zero_or_pos bTail with rfl | hbTail_pos
      · have hB_sum : B = ∑ k ∈ Finset.Icc 1 K, bSeq k := by omega
        rw [hB_sum] at hB_pos ⊢; exact exists_rej_of_sum_backtracks_pos horacle hexec hB_pos
      · have hB_eq : B - 1 = (∑ k ∈ Finset.Icc 1 K, bSeq k) + (bTail - 1) := by omega
        refine ⟨xHat K, hexec.h_xHat_ne_top horacle le_rfl, ?_⟩
        rw [hB_eq, pow_add, ← div_div, ← hexec.lamSeq_eq_div_pow le_rfl]
        exact htail (bTail - 1) (Nat.sub_lt hbTail_pos zero_lt_one)
    obtain ⟨xPrev, hxPrev, hrej⟩ := hexists_rej
    have hpow_lt := pow_two_lt_ratio_of_backtrack horacle hhyb hxPrev hχ0 hχ1 hlam₀ hε hrej
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hB_pos)] at hpow_lt
    have hlt_log : (B : ℝ) < 2 * Real.log (lam₀ * ucsQ χ lam₀ Mf Lf εBar / εBar) := by
      have h1_lt : (2 : ℝ) ^ B < lam₀ * ucsQ χ lam₀ Mf Lf εBar / εBar := by
        rw [lam₀_mul_ucsQ_div_eq hχ1 hlam₀ hε Mf Lf]; linarith
      have hlog := Real.log_lt_log (by positivity) h1_lt; rw [Real.log_pow] at hlog
      linarith [mul_lt_mul_of_pos_left one_lt_two_mul_log_two (Nat.cast_pos.mpr hB_pos)]
    have hsucc_le := Nat.succ_le_of_lt (Nat.lt_ceil.mpr hlt_log)
    exact ⟨Nat.le_of_succ_le hsucc_le, fun _ ↦ hsucc_le⟩

/-- **General U-CS non-terminating trace complexity bound.** Under `IsSubgradOracleOn f h f'`,
`IsHybridOracleOn h f' Mf Lf`, and nonempty `optSolutionSet (f + h)`, any `IsUCSExecution` whose
accepted iterates have not yet achieved `εBar`-optimality followed by `bTail` rejected halvings
satisfies `(total : ℝ) ≤ ucsComplexityBound` (and `((total + 1 : ℕ) : ℝ) ≤ ucsComplexityBound`
when `0 < Mf ∨ 0 < Lf`). -/
theorem IsUCSExecution.nonterminating_steps_le {χ εBar lam₀ : ℝ} {K bTail : ℕ}
    {xHat : ℕ → EuclideanSpace ℝ (Fin n)} {lamSeq : ℕ → ℝ} {bSeq : ℕ → ℕ}
    (hexec : IsUCSExecution f h f' χ εBar lam₀ K xHat lamSeq bSeq)
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    (hopt : (optSolutionSet (f + h)).Nonempty)
    (hnot_stop : ∀ k ∈ Finset.Icc 1 K, εBar < ((f + h) (xHat k)).toReal - optValue (f + h))
    (htail : ∀ j < bTail, ¬ ucsStepAccepted f f' (xHat K)
      (ucsTrialPoint f h f' (xHat K) (lamSeq K / (2 : ℝ) ^ j)) χ εBar (lamSeq K / (2 : ℝ) ^ j)) :
    let total := K + ((∑ k ∈ Finset.Icc 1 K, bSeq k) + bTail)
    let bound := ucsComplexityBound χ lam₀ Mf Lf (intrinsicConvexity (f + h))
      (intrinsicConvexity h) (initOptDist (f + h) (xHat 0)) εBar
    (total : ℝ) ≤ bound ∧ ((0 < Mf ∨ 0 < Lf) → ((total + 1 : ℕ) : ℝ) ≤ bound) := by
  dsimp only
  obtain ⟨hf, hh, hdom, _⟩ := isSubgradOracleOn_iff.mp horacle
  have hLf := (isHybridOracleOn_iff.mp hhyb).2.1
  have ⟨_, _, hχ1, hlam₀, hε, _, _⟩ := hexec
  obtain ⟨hfsco, hlam_low⟩ := hexec.isFSCOExecution horacle hhyb
  let ΓHat : ℕ → EuclideanSpace ℝ (Fin n) → EReal :=
    fun k ↦ ucsLinearModel f h f' (xHat (k - 1))
  have hν : intrinsicConvexity h ≤ fscoModelNu (f + h) K ΓHat :=
    le_fscoModelNu (intrinsicConvexity_le_add_of_dom_subset hf hh hdom) fun k _ ↦ by simp [ΓHat]
  have hK_low := fsco_nonterminating_steps_le_of_le_fscoModelNu
    horacle.isClosedProperConvex_add hopt hε (ucsLamLowerBound_pos hχ1 hε hlam₀ Mf Lf)
    hfsco.2.2.2.2 hlam_low hnot_stop hν
  have hK_bound := hK_low.trans (fscoComplexityBound_anti_lam
    (div_pos hε (ucsQ_pos hlam₀ hLf hε χ Mf))
    (div_ucsQ_le_ucsLamLowerBound hχ1 hlam₀ hLf hε Mf) hε)
  obtain ⟨hB_le, hB_succ_le⟩ := hexec.backtracks_le_ceil_log horacle hhyb htail
  rw [ucsComplexityBound_def]
  refine ⟨by rw [Nat.cast_add]; exact add_le_add hK_bound (Nat.cast_le.mpr hB_le), fun hpos ↦ ?_⟩
  rw [Nat.add_assoc, Nat.cast_add]
  exact add_le_add hK_bound (Nat.cast_le.mpr (hB_succ_le hpos))

/-- Specialization of `IsUCSExecution.nonterminating_steps_le` with `bTail = 0`, bounding
`K + ∑ k ∈ Finset.Icc 1 K, bSeq k` by `ucsComplexityBound`. -/
theorem IsUCSExecution.accepted_add_backtracks_le {χ εBar lam₀ : ℝ} {K : ℕ}
    {xHat : ℕ → EuclideanSpace ℝ (Fin n)} {lamSeq : ℕ → ℝ} {bSeq : ℕ → ℕ}
    (hexec : IsUCSExecution f h f' χ εBar lam₀ K xHat lamSeq bSeq)
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    (hopt : (optSolutionSet (f + h)).Nonempty)
    (hnot_stop : ∀ k ∈ Finset.Icc 1 K, εBar < ((f + h) (xHat k)).toReal - optValue (f + h)) :
    ((K + ∑ k ∈ Finset.Icc 1 K, bSeq k : ℕ) : ℝ) ≤
      ucsComplexityBound χ lam₀ Mf Lf (intrinsicConvexity (f + h))
        (intrinsicConvexity h) (initOptDist (f + h) (xHat 0)) εBar := by
  simpa only [add_zero] using (hexec.nonterminating_steps_le horacle hhyb hopt hnot_stop
    (bTail := 0) (fun j hj ↦ False.elim (Nat.not_lt_zero j hj))).1

/-- **Non-terminating transition bound for `ucsIterState`.** When none of iterations `0, ..., T - 1`
satisfies the Step-1 `εBar`-optimality check, `(T : ℝ) ≤ ucsComplexityBound` (and
`((T + 1 : ℕ) : ℝ) ≤ ucsComplexityBound` whenever `0 < Mf ∨ 0 < Lf`). -/
theorem ucsIterState_nonterminating_steps_le
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    (hopt : (optSolutionSet (f + h)).Nonempty)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : h x₀ ≠ ⊤)
    {χ εBar lam₀ : ℝ} (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hlam₀ : 0 < lam₀) (hε : 0 < εBar) {T : ℕ}
    (hnot_stop : ∀ t < T,
      let st := ucsIterState f h f' χ εBar x₀ lam₀ t
      let x := ucsTrialPoint f h f' st.xCenter st.lam
      εBar < ((f + h) x).toReal - optValue (f + h)) :
    let bound := ucsComplexityBound χ lam₀ Mf Lf (intrinsicConvexity (f + h))
      (intrinsicConvexity h) (initOptDist (f + h) x₀) εBar
    (T : ℝ) ≤ bound ∧ ((0 < Mf ∨ 0 < Lf) → ((T + 1 : ℕ) : ℝ) ≤ bound) := by
  dsimp only
  have hexec := isUCSExecution_ucsIterState_aux (f := f) (h := h) (f' := f') hx₀ hχ0 hχ1 hlam₀ hε T
  obtain ⟨hx0, _, _, _, hbt_sum, _, htail_rej, hsteps⟩ :=
    ucsIterState_trace_invariants f h f' χ εBar x₀ lam₀ T
  have hnot_acc :
      ∀ k ∈ Finset.Icc 1 (ucsIterState f h f' χ εBar x₀ lam₀ T).acceptedCount,
        εBar < ((f + h) (ucsAcceptedIter f h f' χ εBar x₀ lam₀ T k)).toReal -
          optValue (f + h) := fun k hk ↦ by
    obtain ⟨u, hu, hxu⟩ := (hsteps k hk).1; rw [hxu]; exact hnot_stop u hu
  have hmain := hexec.nonterminating_steps_le horacle hhyb hopt hnot_acc htail_rej
  have htotal_eq :
      (ucsIterState f h f' χ εBar x₀ lam₀ T).acceptedCount +
        ((∑ k ∈ Finset.Icc 1 (ucsIterState f h f' χ εBar x₀ lam₀ T).acceptedCount,
          ucsAcceptedBacktracks f h f' χ εBar x₀ lam₀ T k) +
          ucsTrailingBacktracks f h f' χ εBar x₀ lam₀ T) = T := by
    rw [hbt_sum, ucsIterState_counts_sum]
  rwa [htotal_eq, hx0] at hmain

/-- **Executable U-CS termination and iteration-complexity bound.** Under
`IsSubgradOracleOn f h f'`, `IsHybridOracleOn h f' Mf Lf`, `(optSolutionSet (f + h)).Nonempty`,
`h x₀ ≠ ⊤`, `0 ≤ χ < 1`, `0 < lam₀`, and `0 < εBar`, there exists `T : ℕ` bounded by
`ucsComplexityBound` (with `T + 1` bounded by `ucsComplexityBound` when `0 < Mf ∨ 0 < Lf`) whose
Step-1 trial point is `εBar`-optimal. -/
theorem exists_ucsIterState_eps_solution
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    (hopt : (optSolutionSet (f + h)).Nonempty)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : h x₀ ≠ ⊤)
    {χ εBar lam₀ : ℝ} (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hlam₀ : 0 < lam₀) (hε : 0 < εBar) :
    ∃ T : ℕ,
      (T : ℝ) ≤ ucsComplexityBound χ lam₀ Mf Lf (intrinsicConvexity (f + h))
          (intrinsicConvexity h) (initOptDist (f + h) x₀) εBar ∧
        ((0 < Mf ∨ 0 < Lf) →
          ((T + 1 : ℕ) : ℝ) ≤ ucsComplexityBound χ lam₀ Mf Lf (intrinsicConvexity (f + h))
            (intrinsicConvexity h) (initOptDist (f + h) x₀) εBar) ∧
        let state := ucsIterState f h f' χ εBar x₀ lam₀ T
        let x := ucsTrialPoint f h f' state.xCenter state.lam
        ((f + h) x).toReal - optValue (f + h) ≤ εBar := by
  classical
  let P : ℕ → Prop := fun t ↦
    let state := ucsIterState f h f' χ εBar x₀ lam₀ t
    let x := ucsTrialPoint f h f' state.xCenter state.lam
    ((f + h) x).toReal - optValue (f + h) ≤ εBar
  have hex : ∃ t : ℕ, P t := by
    by_contra hnone; push Not at hnone
    obtain ⟨N, hN⟩ := exists_nat_gt (ucsComplexityBound χ lam₀ Mf Lf (intrinsicConvexity (f + h))
      (intrinsicConvexity h) (initOptDist (f + h) x₀) εBar)
    exact hN.not_ge (ucsIterState_nonterminating_steps_le horacle hhyb hopt hx₀
      hχ0 hχ1 hlam₀ hε (T := N) fun t _ ↦ lt_of_not_ge (hnone t)).1
  let T := Nat.find hex
  obtain ⟨hle1, hle2⟩ := ucsIterState_nonterminating_steps_le horacle hhyb hopt hx₀
    hχ0 hχ1 hlam₀ hε (T := T) fun t ht ↦ lt_of_not_ge (Nat.find_min hex ht)
  exact ⟨T, hle1, hle2, Nat.find_spec hex⟩

/-- **Total proximal-evaluation complexity of executable U-CS when `0 < Mf ∨ 0 < Lf`.** Under the
hypotheses of `exists_ucsIterState_eps_solution` and `0 < Mf ∨ 0 < Lf`, `((T + 1 : ℕ) : ℝ)` is
bounded above by `ucsComplexityBound`. -/
theorem exists_ucsIterState_eps_solution_of_pos
    (horacle : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    (hopt : (optSolutionSet (f + h)).Nonempty)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : h x₀ ≠ ⊤)
    {χ εBar lam₀ : ℝ} (hχ0 : 0 ≤ χ) (hχ1 : χ < 1) (hlam₀ : 0 < lam₀) (hε : 0 < εBar)
    (hpos : 0 < Mf ∨ 0 < Lf) :
    ∃ T : ℕ,
      ((T + 1 : ℕ) : ℝ) ≤ ucsComplexityBound χ lam₀ Mf Lf (intrinsicConvexity (f + h))
          (intrinsicConvexity h) (initOptDist (f + h) x₀) εBar ∧
        let state := ucsIterState f h f' χ εBar x₀ lam₀ T
        let x := ucsTrialPoint f h f' state.xCenter state.lam
        ((f + h) x).toReal - optValue (f + h) ≤ εBar := by
  obtain ⟨T, _, hle_succ, hstop⟩ :=
    exists_ucsIterState_eps_solution horacle hhyb hopt hx₀ hχ0 hχ1 hlam₀ hε
  exact ⟨T, hle_succ hpos, hstop⟩

end TerminationProofs

end ComplexityAndTermination

end Papers.arxiv_2407_10073

end

end
