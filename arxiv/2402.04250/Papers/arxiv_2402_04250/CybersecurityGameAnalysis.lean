module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aloïs Duguet, Margarida Carvalho, Gabriele
   Dragotto, Sandra Ulrich Ngueveu, "Computing Approximate Nash Equilibria for Integer
   Programming Games", arXiv:2402.04250, https://arxiv.org/abs/2402.04250, DOI:
   https://doi.org/10.1007/s11590-025-02221-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_04250.CybersecurityGame
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.FinCases

/-!
# Piecewise-Linear Approximation, Equilibrium Transfer, and Instance Bounds for CIG

This module completes the formalization of Section 4 ("Experiments and Computational Results") of
Duguet, Carvalho, Dragotto, and Ngueveu, *Computing Approximate Nash Equilibria for Integer
Programming Games* (`arXiv:2402.04250`):

1. **Separable decomposition, continuity, and measurability of CIG payoffs**:
   `cigQuadPayoffVec`, `cigPayoffVec_eq_decomp`, `continuous_cigQuadPayoffVec`,
   `continuous_cigPayoffVec_of_continuous`, `stronglyMeasurable_cigPayoffVec`, and global
   measurability of `invSqrtSecCost`, `logSecCost`, and `nonconvexSecCost`.
2. **End-to-end PWL approximation and equilibrium transfer on CIG**:
   `CybersecurityInvestmentGame.exists_pwl_approx`,
   `CybersecurityInvestmentGame.isMixedEpsNashEquilibrium_of_pwl_approx`,
   `CybersecurityInvestmentGame.directApprox_isMixedEpsNashEquilibrium`, and
   `CybersecurityInvestmentGame.twoLevelApprox_isMixedEpsNashEquilibrium`.
3. **Table 1 instance parameter domain and security cap bounds**:
   `IsTable1CigParams`, `IsTable1CigParams.invSqrtSecCap_mem_Icc`,
   `IsTable1CigParams.logSecCap_mem_Icc`, and
   `IsTable1CigParams.nonconvexSecCap_existsUnique_mem_Ioo`.
4. **Dolan–Moré performance profile ratios and geometric mean (`main.tex` line 482)**:
   `perfRatio`, `one_le_perfRatio`, `exists_perfRatio_eq_one`, `geomMean`, `geomMean_pos`,
   `geomMean_const`, `le_geomMean`, and `geomMean_le`.
5. **Multi-player multi-market CIG non-vacuity witness**:
   `twoPlayerTwoMarketCig` and `twoPlayerTwoMarketCig_witness`.

## Main declarations

Inside `namespace Papers.arxiv_2402_04250`:
- `cigQuadPayoffVec`, `cigPayoffVec_eq_decomp`, `continuous_cigQuadPayoffVec`,
  `continuous_cigPayoffVec_of_continuous`, `stronglyMeasurable_cigPayoffVec`,
  `measurable_invSqrtSecCost`, `measurable_logSecCost`, `measurable_nonconvexSecCost`.
- `CybersecurityInvestmentGame.exists_pwl_approx`,
  `CybersecurityInvestmentGame.isMixedEpsNashEquilibrium_of_pwl_approx`,
  `CybersecurityInvestmentGame.directApprox_isMixedEpsNashEquilibrium`,
  `CybersecurityInvestmentGame.twoLevelApprox_isMixedEpsNashEquilibrium`.
- `IsTable1CigParams`, `IsTable1CigParams.invSqrtSecCap_mem_Icc`,
  `IsTable1CigParams.logSecCap_mem_Icc`,
  `IsTable1CigParams.nonconvexSecCap_existsUnique_mem_Ioo`.
- `perfRatio`, `one_le_perfRatio`, `exists_perfRatio_eq_one`, `geomMean`, `geomMean_pos`,
  `geomMean_const`, `le_geomMean`, `geomMean_le`.
- `twoPlayerTwoMarketCig`, `twoPlayerTwoMarketCig_witness`.

## Source correspondence

Formalizes `main.tex`:
- Section 3 (`\label{prop}`, lines 211–311) instantiated on the CIG model
  (`\label{Program:Game}`, `\eqref{opt_problem}`–`\eqref{opt_problem_c}`, lines 325–365):
  `cigPayoffVec_eq_decomp`, `CybersecurityInvestmentGame.exists_pwl_approx`,
  `CybersecurityInvestmentGame.isMixedEpsNashEquilibrium_of_pwl_approx`,
  `CybersecurityInvestmentGame.directApprox_isMixedEpsNashEquilibrium`,
  `CybersecurityInvestmentGame.twoLevelApprox_isMixedEpsNashEquilibrium`.
- Section 4.2 (`\label{subsection_numerical}`, Table 1 `\label{table_intervals}`, lines 380–405,
  and performance profile / geometric mean formulas at line 482): `IsTable1CigParams`,
  `perfRatio`, `geomMean`, and `twoPlayerTwoMarketCig_witness`.

## Formalization Notes

None in this module; see `Papers/arxiv_2402_04250/Basic.lean`,
`Papers/arxiv_2402_04250/ApproximationEquilibrium.lean`, and
`Papers/arxiv_2402_04250/CybersecurityCosts.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2402_04250

open MeasureTheory
open scoped Matrix Topology

/-! ### Separable decomposition, continuity, and measurability of CIG payoffs -/

section CigPayoffRegularity

variable {M J : Type*} [Fintype M] [Fintype J]

/-- Packed-coordinate quadratic-bilinear and damage part `G.cigQuadPayoff p` on profile
vectors. -/
noncomputable def cigQuadPayoffVec (G : CybersecurityInvestmentGame M J) (p : M)
    (x : ∀ _q : M, Fin (Fintype.card J + 1) ⊕ Fin (Fintype.card J) → ℝ) : ℝ :=
  G.cigQuadPayoff p (fun q ↦ cigSec (x q)) (fun q ↦ cigQty (x q)) (fun q ↦ cigBin (x q))

/-- Definitional equality for `cigQuadPayoffVec`. -/
lemma cigQuadPayoffVec_def (G : CybersecurityInvestmentGame M J) (p : M) :
    cigQuadPayoffVec G p =
      fun x : ∀ _q : M, Fin (Fintype.card J + 1) ⊕ Fin (Fintype.card J) → ℝ ↦
        G.cigQuadPayoff p (fun q ↦ cigSec (x q)) (fun q ↦ cigQty (x q)) (fun q ↦ cigBin (x q)) :=
  rfl

/-- Evaluation formula for `cigQuadPayoffVec`. -/
@[simp, grind =] lemma cigQuadPayoffVec_apply (G : CybersecurityInvestmentGame M J) (p : M)
    (x : ∀ _q : M, Fin (Fintype.card J + 1) ⊕ Fin (Fintype.card J) → ℝ) :
    cigQuadPayoffVec G p x =
      G.cigQuadPayoff p (fun q ↦ cigSec (x q)) (fun q ↦ cigQty (x q)) (fun q ↦ cigBin (x q)) :=
  rfl

/-- Separable decomposition of `cigPayoffVec G p` into `-G.secCost p (cigSec (x p))` (depending
only on player `p`'s continuous security variable) plus `cigQuadPayoffVec G p x`. -/
theorem cigPayoffVec_eq_decomp (G : CybersecurityInvestmentGame M J) (p : M)
    (x : ∀ _q : M, Fin (Fintype.card J + 1) ⊕ Fin (Fintype.card J) → ℝ) :
    cigPayoffVec G p x = (-G.secCost p (cigSec (x p))) + cigQuadPayoffVec G p x := by
  rw [cigPayoffVec_apply, cigQuadPayoffVec_apply, G.cigPayoff_eq_decomp]

/-- Continuity of `cigQuadPayoffVec G p` on the profile space. -/
@[fun_prop] theorem continuous_cigQuadPayoffVec (G : CybersecurityInvestmentGame M J) (p : M) :
    Continuous (cigQuadPayoffVec G p) := by
  rw [cigQuadPayoffVec_def]
  simp_rw [G.cigQuadPayoff_def, G.marketPrice_def, damageProb_def, avgSec_def]
  fun_prop

/-- Continuity of `cigPayoffVec G p` when each player's cybersecurity cost function `G.secCost p`
is continuous on `ℝ`. -/
theorem continuous_cigPayoffVec_of_continuous (G : CybersecurityInvestmentGame M J)
    (hcont : ∀ p, Continuous (G.secCost p)) (p : M) :
    Continuous (cigPayoffVec G p) := by
  have heq : cigPayoffVec G p =
      fun x ↦ (-G.secCost p (cigSec (x p))) + cigQuadPayoffVec G p x :=
    funext (cigPayoffVec_eq_decomp G p)
  rw [heq]
  have hsec : Continuous
      (fun x : ∀ _q : M, Fin (Fintype.card J + 1) ⊕ Fin (Fintype.card J) → ℝ ↦
        -G.secCost p (cigSec (x p))) :=
    ((hcont p).comp (continuous_cigSec.comp (continuous_apply p))).neg
  exact hsec.add (continuous_cigQuadPayoffVec G p)

/-- Strong measurability of `cigPayoffVec G p` whenever `G.secCost p` is Borel measurable on
`ℝ` (requiring no continuity outside `[0, 1)`). -/
theorem stronglyMeasurable_cigPayoffVec (G : CybersecurityInvestmentGame M J)
    (hmeas : ∀ p, Measurable (G.secCost p)) (p : M) :
    StronglyMeasurable (cigPayoffVec G p) := by
  have heq : cigPayoffVec G p =
      fun x ↦ (-G.secCost p (cigSec (x p))) + cigQuadPayoffVec G p x :=
    funext (cigPayoffVec_eq_decomp G p)
  rw [heq]
  have hsec : Measurable
      (fun x : ∀ _q : M, Fin (Fintype.card J + 1) ⊕ Fin (Fintype.card J) → ℝ ↦
        -G.secCost p (cigSec (x p))) :=
    ((hmeas p).comp (continuous_cigSec.measurable.comp (measurable_pi_apply p))).neg
  exact (hsec.add (continuous_cigQuadPayoffVec G p).measurable).stronglyMeasurable

/-- Global Borel measurability of `invSqrtSecCost α` on `ℝ`. -/
theorem measurable_invSqrtSecCost (α : ℝ) : Measurable (invSqrtSecCost α) := by
  rw [invSqrtSecCost_def]
  exact measurable_const.mul
    ((measurable_const.div
      (Real.continuous_sqrt.measurable.comp (measurable_const.sub measurable_id))).sub
      measurable_const)

/-- Global Borel measurability of `logSecCost α` on `ℝ`. -/
theorem measurable_logSecCost (α : ℝ) : Measurable (logSecCost α) := by
  rw [logSecCost_def]
  exact measurable_const.mul (Real.measurable_log.comp (measurable_const.sub measurable_id))

/-- Global Borel measurability of `nonconvexSecCost α` on `ℝ`. -/
theorem measurable_nonconvexSecCost (α : ℝ) : Measurable (nonconvexSecCost α) := by
  rw [nonconvexSecCost_def]
  have h1 : Measurable (fun s : ℝ ↦ 1 / Real.sqrt (1 - s)) :=
    measurable_const.div
      (Real.continuous_sqrt.measurable.comp (measurable_const.sub measurable_id))
  have h2 : Measurable (fun s : ℝ ↦ 2 / (1 + Real.exp (-20 * s))) :=
    measurable_const.div
      (measurable_const.add (Real.measurable_exp.comp (measurable_const.mul measurable_id)))
  exact measurable_const.mul ((h1.add h2).sub measurable_const)

end CigPayoffRegularity

/-! ### PWL approximation and approximate Nash equilibrium theorems for CIG -/

section CigPwlAndEquilibrium

variable {M J : Type*} [Fintype M] [Fintype J]

/-- **Univariate PWL approximation for CIG (`main.tex` lines 255–274, 347)**: whenever each
player `p` has `0 ≤ G.sBar p` and `G.secCost p` continuous on `[0, G.sBar p]`, for every `δ > 0`
there exist globally continuous, globally piecewise-affine univariate functions `hHat p`
(piecewise linear on `[0, G.sBar p]`) approximating `-G.secCost p (cigSec y)` within `δ` on
`G.toMixedIntLinearGame.strategySet p` and `cigPayoffVec G p` within `δ` on
`G.toMixedIntLinearGame.profileSet`. -/
theorem CybersecurityInvestmentGame.exists_pwl_approx (G : CybersecurityInvestmentGame M J)
    (hsBar : ∀ p, 0 ≤ G.sBar p)
    (hcont : ∀ p, ContinuousOn (G.secCost p) (Set.Icc 0 (G.sBar p)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ hHat : M → ℝ → ℝ,
      (∀ p, Continuous (hHat p) ∧
        TauCeti.IsPiecewiseAffineOn (hHat p) Set.univ ∧
        TauCeti.IsPLOn (hHat p) (Set.Icc 0 (G.sBar p))) ∧
      (∀ p, HasStrictAbsApproxOn (fun y ↦ -G.secCost p (cigSec y))
        (fun y ↦ -hHat p (cigSec y)) (G.toMixedIntLinearGame.strategySet p) δ) ∧
      (∀ p, HasStrictAbsApproxOn (cigPayoffVec G p)
        (cigPayoffVec { G with secCost := hHat } p) G.toMixedIntLinearGame.profileSet δ) := by
  have hplayer : ∀ p : M, ∃ fHat : ℝ → ℝ,
      Continuous fHat ∧
      TauCeti.IsPiecewiseAffineOn fHat Set.univ ∧
      TauCeti.IsPLOn fHat (Set.Icc 0 (G.sBar p)) ∧
      Optimization.IsAbsApproxOn (G.secCost p) fHat (Set.Icc 0 (G.sBar p)) δ :=
    fun p ↦ Optimization.exists_pwl_isAbsApproxOn_Icc (hsBar p) (hcont p) hδ
  choose hHat hcontHat haffHat hplHat happrox1d using hplayer
  have happrox_strat : ∀ p, HasStrictAbsApproxOn (fun y ↦ -G.secCost p (cigSec y))
      (fun y ↦ -hHat p (cigSec y)) (G.toMixedIntLinearGame.strategySet p) δ := by
    intro p
    rw [hasStrictAbsApproxOn_def]
    refine ⟨hδ, ((happrox1d p).neg).comp
      (φ := fun z : Fin (Fintype.card J + 1) ⊕ Fin (Fintype.card J) → ℝ ↦ cigSec z)
      (s := G.toMixedIntLinearGame.strategySet p)
      (fun z hz ↦ ((G.mem_strategySet_toMixedIntLinearGame_iff p).mp hz).1)⟩
  refine ⟨hHat, fun p ↦ ⟨hcontHat p, haffHat p, hplHat p⟩, happrox_strat, fun p ↦ ?_⟩
  have htransfer := hasStrictAbsApproxOn_decomp_payoff G.toMixedIntLinearGame
    (fun q x _ ↦ cigPayoffVec_eq_decomp G q x) happrox_strat p
  have heq_fn :
      (fun x : ∀ _q : M, Fin (Fintype.card J + 1) ⊕ Fin (Fintype.card J) → ℝ ↦
        (-hHat p (cigSec (x p))) + cigQuadPayoffVec G p x) =
      cigPayoffVec { G with secCost := hHat } p := by
    funext x
    symm
    exact cigPayoffVec_eq_decomp { G with secCost := hHat } p x
  rwa [heq_fn] at htransfer

section EquilibriumTransfer

variable [DecidableEq M]

/-- **Proposition 1 instantiated on CIG**: if `hHat p` are continuous univariate approximations
within `δ` of `G.secCost p` on `[0, G.sBar p]`, then any mixed `δ_M`-Nash equilibrium `σ` of
`{ G with secCost := hHat }.toMixedIntLinearGame` is a mixed `(2 * δ + δ_M)`-Nash equilibrium
of `G.toMixedIntLinearGame`. -/
theorem CybersecurityInvestmentGame.isMixedEpsNashEquilibrium_of_pwl_approx
    (G : CybersecurityInvestmentGame M J)
    (hq : ∀ p j, 0 ≤ G.qBar p j)
    (hmeas : ∀ p, Measurable (G.secCost p))
    {hHat : M → ℝ → ℝ} (hcontHat : ∀ p, Continuous (hHat p))
    {δ δM : ℝ}
    (happrox : ∀ p, HasStrictAbsApproxOn (fun y ↦ -G.secCost p (cigSec y))
      (fun y ↦ -hHat p (cigSec y)) (G.toMixedIntLinearGame.strategySet p) δ)
    {σ : ∀ _q, ProbabilityMeasure (Fin (Fintype.card J + 1) ⊕ Fin (Fintype.card J) → ℝ)}
    (heq : ({ G with secCost := hHat }).toMixedIntLinearGame.IsMixedEpsNashEquilibrium δM σ) :
    G.toMixedIntLinearGame.IsMixedEpsNashEquilibrium (2 * δ + δM) σ := by
  have hbox : ∀ p, G.toMixedIntLinearGame.strategySet p ⊆
      Set.pi Set.univ fun c ↦ Set.Icc (0 : ℝ) (match c with
        | Sum.inl j => Fin.cases (G.sBar p) (fun k ↦ G.qBar p ((Fintype.equivFin J).symm k)) j
        | Sum.inr _ => 1) := fun p ↦ G.strategySet_subset_box (hq p)
  have hcomp_p : ∀ p, IsCompact (G.toMixedIntLinearGame.strategySet p) :=
    fun p ↦ G.toMixedIntLinearGame.isCompact_strategySet_of_subset_box p (hbox p)
  have hcomp : IsCompact G.toMixedIntLinearGame.profileSet := by
    rw [G.toMixedIntLinearGame.profileSet_def]
    exact isCompact_univ_pi hcomp_p
  let fHat : ∀ p, (Fin (Fintype.card J + 1) ⊕ Fin (Fintype.card J) → ℝ) → ℝ :=
    fun p y ↦ -hHat p (cigSec y)
  have hpay_eq :
      (fun p (x : ∀ _q : M, Fin (Fintype.card J + 1) ⊕ Fin (Fintype.card J) → ℝ) ↦
        fHat p (x p) + cigQuadPayoffVec G p x) =
      cigPayoffVec { G with secCost := hHat } := by
    funext p x
    symm
    exact cigPayoffVec_eq_decomp { G with secCost := hHat } p x
  have hbdd : ∀ p, ∃ C : ℝ, ∀ x ∈ G.toMixedIntLinearGame.profileSet,
      |fHat p (x p) + cigQuadPayoffVec G p x| ≤ C := by
    intro p
    have hp_eq :
        (fun x : ∀ _q : M, Fin (Fintype.card J + 1) ⊕ Fin (Fintype.card J) → ℝ ↦
          fHat p (x p) + cigQuadPayoffVec G p x) =
        cigPayoffVec { G with secCost := hHat } p :=
      congrFun hpay_eq p
    have hcont_p : Continuous (fun x ↦ fHat p (x p) + cigQuadPayoffVec G p x) := by
      rw [hp_eq]
      exact continuous_cigPayoffVec_of_continuous { G with secCost := hHat } hcontHat p
    rcases G.toMixedIntLinearGame.profileSet.eq_empty_or_nonempty with hemp | _
    · exact ⟨0, fun x hx ↦ by simp [hemp] at hx⟩
    · obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont_p.continuousOn
      exact ⟨C, fun x hx ↦ by simpa only [Real.norm_eq_abs] using hC x hx⟩
  have hsm_hat : ∀ p, StronglyMeasurable
      (fun x : ∀ _q : M, Fin (Fintype.card J + 1) ⊕ Fin (Fintype.card J) → ℝ ↦
        fHat p (x p) + cigQuadPayoffVec G p x) := by
    intro p
    have hp_eq :
        (fun x : ∀ _q : M, Fin (Fintype.card J + 1) ⊕ Fin (Fintype.card J) → ℝ ↦
          fHat p (x p) + cigQuadPayoffVec G p x) =
        cigPayoffVec { G with secCost := hHat } p :=
      congrFun hpay_eq p
    rw [hp_eq]
    exact (continuous_cigPayoffVec_of_continuous { G with secCost := hHat } hcontHat p).measurable
      |>.stronglyMeasurable
  have heq' : (G.toMixedIntLinearGame.withPayoff
      (fun p x ↦ fHat p (x p) + cigQuadPayoffVec G p x)).IsMixedEpsNashEquilibrium δM σ := by
    rw [hpay_eq]
    exact heq
  exact G.toMixedIntLinearGame.isMixedEpsNashEquilibrium_of_approx
    (fun p x _ ↦ cigPayoffVec_eq_decomp G p x)
    happrox
    (stronglyMeasurable_cigPayoffVec G hmeas)
    hsm_hat
    hbdd
    heq'

/-- **Direct approximation procedure instantiated on CIG**: solving the
`(μ * (δf / 2))`-approximated game `{ G with secCost := hHat }` to mixed
`((1 - μ) * δf)`-Nash equilibrium produces a mixed `δf`-Nash equilibrium of `G`. -/
theorem CybersecurityInvestmentGame.directApprox_isMixedEpsNashEquilibrium
    (G : CybersecurityInvestmentGame M J)
    (hq : ∀ p j, 0 ≤ G.qBar p j)
    (hmeas : ∀ p, Measurable (G.secCost p))
    {hHat : M → ℝ → ℝ} (hcontHat : ∀ p, Continuous (hHat p))
    {δf μ : ℝ}
    (happrox : ∀ p, HasStrictAbsApproxOn (fun y ↦ -G.secCost p (cigSec y))
      (fun y ↦ -hHat p (cigSec y)) (G.toMixedIntLinearGame.strategySet p) (μ * (δf / 2)))
    {σ : ∀ _q, ProbabilityMeasure (Fin (Fintype.card J + 1) ⊕ Fin (Fintype.card J) → ℝ)}
    (heq : ({ G with secCost := hHat }).toMixedIntLinearGame.IsMixedEpsNashEquilibrium
      ((1 - μ) * δf) σ) :
    G.toMixedIntLinearGame.IsMixedEpsNashEquilibrium δf σ := by
  have h := G.isMixedEpsNashEquilibrium_of_pwl_approx hq hmeas hcontHat happrox heq
  rwa [directApprox_tolerance_eq] at h

/-- **Algorithm 1 (`2`-level approximation) instantiated on CIG**: any mixed
`((1 - μ) * δf)`-Nash equilibrium of the refined `(μ * (δf / 2))`-approximated CIG
`{ G with secCost := hHat }` is a mixed `δf`-Nash equilibrium of `G`. -/
theorem CybersecurityInvestmentGame.twoLevelApprox_isMixedEpsNashEquilibrium
    (G : CybersecurityInvestmentGame M J)
    (hq : ∀ p j, 0 ≤ G.qBar p j)
    (hmeas : ∀ p, Measurable (G.secCost p))
    {hHat : M → ℝ → ℝ} (hcontHat : ∀ p, Continuous (hHat p))
    {δf μ : ℝ}
    (happrox : ∀ p, HasStrictAbsApproxOn (fun y ↦ -G.secCost p (cigSec y))
      (fun y ↦ -hHat p (cigSec y)) (G.toMixedIntLinearGame.strategySet p) (μ * (δf / 2)))
    {σ : ∀ _q, ProbabilityMeasure (Fin (Fintype.card J + 1) ⊕ Fin (Fintype.card J) → ℝ)}
    (heq : ({ G with secCost := hHat }).toMixedIntLinearGame.IsMixedEpsNashEquilibrium
      ((1 - μ) * δf) σ) :
    G.toMixedIntLinearGame.IsMixedEpsNashEquilibrium δf σ :=
  G.directApprox_isMixedEpsNashEquilibrium hq hmeas hcontHat happrox heq

end EquilibriumTransfer

end CigPwlAndEquilibrium

/-! ### Table 1 instance parameter domain and security cap bounds -/

section TableOne

variable {M J : Type*}

/-- Parameter intervals from Table 1 (`\label{table_intervals}`, `main.tex` lines 383–405) for a
Cybersecurity Investment Game `G` with cost scale parameters `α` and budgets `B`. -/
structure IsTable1CigParams (G : CybersecurityInvestmentGame M J) (α B : M → ℝ) : Prop where
  /-- Market demand intercepts `q_j ∈ [100, 200]`. -/
  q_mem : ∀ j, G.q j ∈ Set.Icc (100 : ℝ) 200
  /-- Market price slopes `m_j ∈ [0.5, 2]`. -/
  marketSlope_mem : ∀ j, G.marketSlope j ∈ Set.Icc (1 / 2 : ℝ) 2
  /-- Market cybersecurity sensitivities `r_j ∈ [0.1, 0.5]`. -/
  secSensitivity_mem : ∀ j, G.secSensitivity j ∈ Set.Icc (1 / 10 : ℝ) (1 / 2)
  /-- Unit production costs `c^p_prod ∈ [1, 10]`. -/
  cProd_mem : ∀ p, G.cProd p ∈ Set.Icc (1 : ℝ) 10
  /-- Market setup costs `c^p_{j,setup} ∈ [500, 2000]`. -/
  cSetup_mem : ∀ p j, G.cSetup p j ∈ Set.Icc (500 : ℝ) 2000
  /-- Linear transaction costs `c^p_{j,lin} ∈ [1, 4]`. -/
  cLin_mem : ∀ p j, G.cLin p j ∈ Set.Icc (1 : ℝ) 4
  /-- Quadratic transaction costs `c^p_{j,quad} ∈ [0.25, 1]`. -/
  cQuad_mem : ∀ p j, G.cQuad p j ∈ Set.Icc (1 / 4 : ℝ) 1
  /-- Cybersecurity cost scale parameters `α^p ∈ [1, 10]`. -/
  alpha_mem : ∀ p, α p ∈ Set.Icc (1 : ℝ) 10
  /-- Expected cyberattack damages `D^p ∈ [50, 100]`. -/
  damageCost_mem : ∀ p, G.damageCost p ∈ Set.Icc (50 : ℝ) 100
  /-- Market sales upper bounds `Qbar^p_j ∈ [50, 200]`. -/
  qBar_mem : ∀ p j, G.qBar p j ∈ Set.Icc (50 : ℝ) 200
  /-- Cybersecurity budgets `B^p ∈ [0.5, 5]`. -/
  budget_mem : ∀ p, B p ∈ Set.Icc (1 / 2 : ℝ) 5

/-- Uniform bounds `[41 / 441, 35 / 36] ⊆ (0, 1)` on the inverse-square-root security cap
`invSqrtSecCap (α p) (B p)` across all Table 1 instances. -/
theorem IsTable1CigParams.invSqrtSecCap_mem_Icc {G : CybersecurityInvestmentGame M J}
    {α B : M → ℝ} (h : IsTable1CigParams G α B) (p : M) :
    invSqrtSecCap (α p) (B p) ∈ Set.Icc (41 / 441 : ℝ) (35 / 36) := by
  obtain ⟨hα_lo, hα_hi⟩ := h.alpha_mem p
  obtain ⟨hB_lo, hB_hi⟩ := h.budget_mem p
  have hα_pos : 0 < α p := by linarith
  have hB_pos : 0 < B p := by linarith
  have hden_pos : 0 < α p + B p := by linarith
  rw [invSqrtSecCap_apply, Set.mem_Icc]
  constructor
  · have hr1 : α p / (α p + B p) ≤ 20 / 21 := by
      rw [div_le_iff₀ hden_pos]
      linarith
    have hr0 : 0 ≤ α p / (α p + B p) := div_nonneg hα_pos.le hden_pos.le
    nlinarith
  · have hr1 : 1 / 6 ≤ α p / (α p + B p) := by
      rw [le_div_iff₀ hden_pos]
      linarith
    nlinarith

/-- Uniform bounds `[1 - exp(-1 / 20), 1 - exp(-5)] ⊆ (0, 1)` on the logarithmic security cap
`logSecCap (α p) (B p)` across all Table 1 instances. -/
theorem IsTable1CigParams.logSecCap_mem_Icc {G : CybersecurityInvestmentGame M J}
    {α B : M → ℝ} (h : IsTable1CigParams G α B) (p : M) :
    logSecCap (α p) (B p) ∈ Set.Icc (1 - Real.exp (-1 / 20)) (1 - Real.exp (-5)) := by
  obtain ⟨hα_lo, hα_hi⟩ := h.alpha_mem p
  obtain ⟨hB_lo, hB_hi⟩ := h.budget_mem p
  have hα_pos : 0 < α p := by linarith
  have hB_pos : 0 < B p := by linarith
  rw [logSecCap_apply, Set.mem_Icc]
  have h1 : -5 ≤ -B p / α p := by
    rw [le_div_iff₀ hα_pos]
    linarith
  have h2 : -B p / α p ≤ -1 / 20 := by
    rw [div_le_iff₀ hα_pos]
    linarith
  exact ⟨by linarith [Real.exp_le_exp.mpr h2], by linarith [Real.exp_le_exp.mpr h1]⟩

/-- Across all Table 1 instances, `nonconvexSecCost (α p) sBar = B p` has a unique solution
`sBar ∈ [0, 1)` for every player `p`, and every solution lies strictly in `(0, 1)`. -/
theorem IsTable1CigParams.nonconvexSecCap_existsUnique_mem_Ioo
    {G : CybersecurityInvestmentGame M J} {α B : M → ℝ} (h : IsTable1CigParams G α B) (p : M) :
    (∃! sBar ∈ Set.Ico (0 : ℝ) 1, nonconvexSecCost (α p) sBar = B p) ∧
      ∀ sBar ∈ Set.Ico (0 : ℝ) 1, nonconvexSecCost (α p) sBar = B p → sBar ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨hα_lo, _⟩ := h.alpha_mem p
  obtain ⟨hB_lo, _⟩ := h.budget_mem p
  have hα_pos : 0 < α p := by linarith
  have hB_pos : 0 < B p := by linarith
  refine ⟨existsUnique_nonconvexSecCap hα_pos hB_pos.le, fun sBar hsBar heq ↦ ⟨?_, hsBar.2⟩⟩
  refine lt_of_le_of_ne hsBar.1 fun hs0 ↦ ?_
  rw [← hs0, nonconvexSecCost_zero] at heq
  linarith

end TableOne

/-! ### Dolan–Moré performance ratios and geometric mean (`main.tex` line 482) -/

section Metrics

/-- Dolan–Moré performance ratio `t_{i,s} / min_{s' ∈ S} t_{i,s'}` (`main.tex` line 482) on a
nonempty finite solver family `S`. -/
noncomputable def perfRatio {S : Type*} [Fintype S] [Nonempty S] (t : S → ℝ) (s : S) : ℝ :=
  t s / Finset.univ.inf' Finset.univ_nonempty t

/-- Every solver with strictly positive runtimes has Dolan–Moré performance ratio at least `1`. -/
theorem one_le_perfRatio {S : Type*} [Fintype S] [Nonempty S] {t : S → ℝ}
    (ht : ∀ s', 0 < t s') (s : S) :
    1 ≤ perfRatio t s := by
  have hmin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty t := by
    rw [Finset.lt_inf'_iff]
    exact fun s' _ ↦ ht s'
  have hmin_le : Finset.univ.inf' Finset.univ_nonempty t ≤ t s :=
    Finset.inf'_le t (Finset.mem_univ s)
  rw [perfRatio, one_le_div hmin_pos]
  exact hmin_le

/-- At least one solver in `S` attains performance ratio `1`. -/
theorem exists_perfRatio_eq_one {S : Type*} [Fintype S] [Nonempty S] {t : S → ℝ}
    (ht : ∀ s', 0 < t s') :
    ∃ s : S, perfRatio t s = 1 := by
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty t
  refine ⟨s, ?_⟩
  rw [perfRatio, ← hs]
  exact div_self (hs ▸ ht s).ne'

/-- Geometric mean `(∏ i, t_i) ^ (1 / n)` (`main.tex` line 482) over a finite instance set `ι`. -/
noncomputable def geomMean {ι : Type*} [Fintype ι] (t : ι → ℝ) : ℝ :=
  (∏ i : ι, t i) ^ ((1 : ℝ) / (Fintype.card ι : ℝ))

/-- The geometric mean of strictly positive numbers is strictly positive. -/
theorem geomMean_pos {ι : Type*} [Fintype ι] {t : ι → ℝ} (ht : ∀ i, 0 < t i) :
    0 < geomMean t :=
  Real.rpow_pos_of_pos (Finset.prod_pos fun i _ ↦ ht i) _

/-- The geometric mean of a constant positive family `fun _ ↦ c` equals `c`. -/
theorem geomMean_const {ι : Type*} [Fintype ι] [Nonempty ι] {c : ℝ} (hc : 0 < c) :
    geomMean (fun _ : ι ↦ c) = c := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [geomMean, Finset.prod_const, Finset.card_univ, ← Real.rpow_natCast,
    ← Real.rpow_mul hc.le, mul_one_div_cancel hcard_pos.ne', Real.rpow_one]

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
      ((hf0 a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Every positive family is bounded below by its minimum in geometric mean:
`min_i t_i ≤ geomMean t`. -/
theorem le_geomMean {ι : Type*} [Fintype ι] [Nonempty ι] {t : ι → ℝ} (ht : ∀ i, 0 < t i) :
    Finset.univ.inf' Finset.univ_nonempty t ≤ geomMean t := by
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty t
  have hm_pos : 0 < m := by
    rw [Finset.lt_inf'_iff]
    exact fun i _ ↦ ht i
  have hm_le : ∀ i ∈ (Finset.univ : Finset ι), m ≤ t i :=
    fun i _ ↦ Finset.inf'_le t (Finset.mem_univ i)
  have hprod : m ^ Fintype.card ι ≤ ∏ i : ι, t i := by
    calc
      m ^ Fintype.card ι = ∏ _i : ι, m := by rw [Finset.prod_const, Finset.card_univ]
      _ ≤ ∏ i : ι, t i := finset_prod_le_prod Finset.univ (fun _ _ ↦ hm_pos.le) hm_le
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hrpow := Real.rpow_le_rpow (pow_nonneg hm_pos.le _) hprod (one_div_nonneg.mpr hcard_pos.le)
  have hlhs : (m ^ Fintype.card ι) ^ ((1 : ℝ) / (Fintype.card ι : ℝ)) = m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le, mul_one_div_cancel hcard_pos.ne',
      Real.rpow_one]
  rwa [hlhs] at hrpow

/-- Every positive family is bounded above by its maximum in geometric mean:
`geomMean t ≤ max_i t_i`. -/
theorem geomMean_le {ι : Type*} [Fintype ι] [Nonempty ι] {t : ι → ℝ} (ht : ∀ i, 0 < t i) :
    geomMean t ≤ Finset.univ.sup' Finset.univ_nonempty t := by
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty t
  have hle_M : ∀ i ∈ (Finset.univ : Finset ι), t i ≤ M :=
    fun i _ ↦ Finset.le_sup' t (Finset.mem_univ i)
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (ht i₀).le.trans (hle_M i₀ (Finset.mem_univ i₀))
  have hprod : ∏ i : ι, t i ≤ M ^ Fintype.card ι := by
    calc
      ∏ i : ι, t i ≤ ∏ _i : ι, M :=
        finset_prod_le_prod Finset.univ (fun i _ ↦ (ht i).le) hle_M
      _ = M ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hrpow := Real.rpow_le_rpow (Finset.prod_nonneg fun i _ ↦ (ht i).le) hprod
    (one_div_nonneg.mpr hcard_pos.le)
  have hrhs : (M ^ Fintype.card ι) ^ ((1 : ℝ) / (Fintype.card ι : ℝ)) = M := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM_nonneg, mul_one_div_cancel hcard_pos.ne',
      Real.rpow_one]
  rwa [hrhs] at hrpow

end Metrics

/-! ### Concrete two-player, two-market CIG non-vacuity witness -/

section CigWitness

/-- Concrete two-player (`Fin 2`), two-market (`Fin 2`) Cybersecurity Investment Game with
inverse-square-root cybersecurity cost (`α = 2`, `B = 2`, rational cap `sBar = 3 / 4`) and
parameters inside Table 1. -/
noncomputable def twoPlayerTwoMarketCig : CybersecurityInvestmentGame (Fin 2) (Fin 2) where
  q := ![100, 120]
  marketSlope := ![1, 1]
  secSensitivity := ![1 / 5, 2 / 5]
  cProd := ![2, 3]
  cSetup _ _ := 500
  cLin _ _ := 1
  cQuad _ _ := 1 / 4
  secCost _ s := invSqrtSecCost 2 s
  damageCost := ![50, 60]
  qBar _ _ := 50
  sBar _ := 3 / 4

/-- Comprehensive non-vacuity witness for `twoPlayerTwoMarketCig`: verifies Table 1 parameter
membership, exact budget cap `invSqrtSecCap 2 2 = 3 / 4`, rational `IntegerProgrammingGame`
embedding, strategy-set compactness, nonlinear budget equivalence, feasible market-entry strategies,
and existence of a continuous PWL `1 / 8`-approximation on the full profile space. -/
theorem twoPlayerTwoMarketCig_witness :
    let xActive : Fin (Fintype.card (Fin 2) + 1) ⊕ Fin (Fintype.card (Fin 2)) → ℝ :=
      cigVec (Fin 2) (1 / 2) ![10, 0] ![1, 0]
    let xZero : Fin (Fintype.card (Fin 2) + 1) ⊕ Fin (Fintype.card (Fin 2)) → ℝ :=
      cigVec (Fin 2) 0 ![0, 0] ![0, 0]
    IsTable1CigParams twoPlayerTwoMarketCig (fun _ ↦ 2) (fun _ ↦ 2) ∧
      (∀ p, twoPlayerTwoMarketCig.sBar p = invSqrtSecCap 2 2) ∧
      (twoPlayerTwoMarketCig.toIntegerProgrammingGame (fun _ _ ↦ (50 : ℚ))
        (fun _ ↦ (3 / 4 : ℚ))).toMixedIntLinearGame =
        twoPlayerTwoMarketCig.toMixedIntLinearGame ∧
      (∀ p, IsCompact (twoPlayerTwoMarketCig.toMixedIntLinearGame.strategySet p)) ∧
      (∀ p, xActive ∈ twoPlayerTwoMarketCig.toMixedIntLinearGame.strategySet p) ∧
      (∀ p, xZero ∈ twoPlayerTwoMarketCig.toMixedIntLinearGame.strategySet p) ∧
      (∃ hHat : Fin 2 → ℝ → ℝ,
        (∀ p, Continuous (hHat p)) ∧
        ∀ p, HasStrictAbsApproxOn (cigPayoffVec twoPlayerTwoMarketCig p)
          (cigPayoffVec { twoPlayerTwoMarketCig with secCost := hHat } p)
          twoPlayerTwoMarketCig.toMixedIntLinearGame.profileSet (1 / 8)) := by
  intro xActive xZero
  have htab : IsTable1CigParams twoPlayerTwoMarketCig (fun _ ↦ 2) (fun _ ↦ 2) := {
    q_mem := fun j ↦ by fin_cases j <;> simp [twoPlayerTwoMarketCig] <;> norm_num
    marketSlope_mem := fun j ↦ by fin_cases j <;> simp [twoPlayerTwoMarketCig] <;> norm_num
    secSensitivity_mem := fun j ↦ by fin_cases j <;> simp [twoPlayerTwoMarketCig] <;> norm_num
    cProd_mem := fun p ↦ by fin_cases p <;> simp [twoPlayerTwoMarketCig] <;> norm_num
    cSetup_mem := fun _ _ ↦ by simp [twoPlayerTwoMarketCig]; norm_num
    cLin_mem := fun _ _ ↦ by simp [twoPlayerTwoMarketCig]
    cQuad_mem := fun _ _ ↦ by simp [twoPlayerTwoMarketCig]; norm_num
    alpha_mem := fun _ ↦ by norm_num
    damageCost_mem := fun p ↦ by fin_cases p <;> simp [twoPlayerTwoMarketCig] <;> norm_num
    qBar_mem := fun _ _ ↦ by simp [twoPlayerTwoMarketCig]; norm_num
    budget_mem := fun _ ↦ by norm_num
  }
  have hsCap : ∀ p, twoPlayerTwoMarketCig.sBar p = invSqrtSecCap 2 2 := fun _ ↦ by
    simp only [twoPlayerTwoMarketCig, invSqrtSecCap_apply]
    norm_num
  have hrat :
      (twoPlayerTwoMarketCig.toIntegerProgrammingGame (fun _ _ ↦ (50 : ℚ))
        (fun _ ↦ (3 / 4 : ℚ))).toMixedIntLinearGame =
        twoPlayerTwoMarketCig.toMixedIntLinearGame :=
    twoPlayerTwoMarketCig.toMixedIntLinearGame_toIntegerProgrammingGame
      (fun _ _ ↦ by simp [twoPlayerTwoMarketCig])
      (fun _ ↦ by simp [twoPlayerTwoMarketCig])
  have hcomp : ∀ p, IsCompact (twoPlayerTwoMarketCig.toMixedIntLinearGame.strategySet p) :=
    fun p ↦ twoPlayerTwoMarketCig.isCompact_strategySet_toMixedIntLinearGame
      (fun _ ↦ by simp [twoPlayerTwoMarketCig])
  have hxActive : ∀ p, xActive ∈ twoPlayerTwoMarketCig.toMixedIntLinearGame.strategySet p := by
    intro p
    rw [twoPlayerTwoMarketCig.mem_strategySet_toMixedIntLinearGame_iff p]
    refine ⟨⟨by simp [xActive, cigSec_cigVec],
      by simp [xActive, cigSec_cigVec, twoPlayerTwoMarketCig]; norm_num⟩, fun j ↦ ?_⟩
    fin_cases j
    · simp [xActive, cigQty_cigVec, cigBin_cigVec, twoPlayerTwoMarketCig]; norm_num
    · simp [xActive, cigQty_cigVec, cigBin_cigVec, twoPlayerTwoMarketCig]
  have hxZero : ∀ p, xZero ∈ twoPlayerTwoMarketCig.toMixedIntLinearGame.strategySet p := by
    intro p
    rw [twoPlayerTwoMarketCig.mem_strategySet_toMixedIntLinearGame_iff p]
    refine ⟨⟨by simp [xZero, cigSec_cigVec],
      by simp [xZero, cigSec_cigVec, twoPlayerTwoMarketCig]; norm_num⟩, fun j ↦ ?_⟩
    fin_cases j <;>
      simp [xZero, cigQty_cigVec, cigBin_cigVec, twoPlayerTwoMarketCig]
  obtain ⟨hHat, hpwl, _, happrox⟩ := twoPlayerTwoMarketCig.exists_pwl_approx
    (fun _ ↦ by simp [twoPlayerTwoMarketCig]; norm_num)
    (fun _ ↦ (continuousOn_invSqrtSecCost 2).mono
      (fun s hs ↦ ⟨hs.1, by simp [twoPlayerTwoMarketCig] at hs; linarith [hs.2]⟩))
    (by norm_num : (0 : ℝ) < 1 / 8)
  exact ⟨htab, hsCap, hrat, hcomp, hxActive, hxZero,
    ⟨hHat, fun p ↦ (hpwl p).1, happrox⟩⟩

end CigWitness

end Papers.arxiv_2402_04250
