module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aloïs Duguet, Margarida Carvalho, Gabriele
   Dragotto, Sandra Ulrich Ngueveu, "Computing Approximate Nash Equilibria for Integer
   Programming Games", arXiv:2402.04250v1, https://arxiv.org/abs/2402.04250v1, DOI:
   https://doi.org/10.1007/s11590-025-02221-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_04250.Basic

import Mathlib.Tactic.FinCases

/-!
# Payoff Approximation, Equilibrium Transfer, SGM Stopping, and Algorithm 1

This module formalizes Section 3 ("Our Methodology") of Duguet, Carvalho, Dragotto, and Ngueveu,
*Computing Approximate Nash Equilibria for Integer Programming Games* (`arXiv:2402.04250v1`),
together with the solver absolute-gap stopping criterion (Section 4.2 and Appendix) and the
tangent-envelope geometry of piecewise-linear approximations:

1. **Separable payoff decomposition and game update**: `MixedIntLinearGame.withPayoff` and
   `IntegerProgrammingGame.withPayoff` replacing `Π^p` while preserving feasible strategy sets,
   together with `HasStrictAbsApproxOn` transfer for decompositions
   `Π^p(x^p; x^{-p}) = f^p(x^p) + g^p(x^p; x^{-p})`.
2. **Equilibrium transfer (Proposition 1)**: mixed `(2δ + δ_M)`-equilibrium transfer under
   integrability, strong measurability + boundedness, and compact-box continuity, specialization to
   `2δ`-equilibria (`δ_M = 0`), and pure-strategy transfer.
3. **SGM stopping criterion and inner approximations**: feasibility under inner approximations
   `Xhat^p ⊆ X^p` and exact `(ε - δ_gap)`-best-response stopping criteria.
4. **Separable PWL approximation and piecewise tangent envelopes**: existence of continuous
   separable PWL `δ`-approximations on compact coordinate boxes, possibly discontinuous PWL
   sandwiches, and concrete tangent-secant verification on `x ↦ x ^ 3`.
5. **Direct and 2-level procedures (Algorithm 1)**: exact `δ_f`-equilibrium guarantees for direct
   approximation and the two-level warm-started procedure, plus a sharpness counterexample showing
   why scaling the inner SGM stopping tolerance by `(1 - μ)` is necessary.
6. **Concrete nonlinear mixed-integer IPG approximation witness**.

## Main declarations

Inside `namespace Papers.arxiv_2402_04250`:
- `MixedIntLinearGame.withPayoff`, `IntegerProgrammingGame.withPayoff`,
  `hasStrictAbsApproxOn_decomp_payoff`.
- `MixedIntLinearGame.isMixedEpsNashEquilibrium_of_approx_of_integrable`,
  `MixedIntLinearGame.isMixedEpsNashEquilibrium_of_approx`,
  `MixedIntLinearGame.isMixedEpsNashEquilibrium_of_approx_of_subset_box`,
  `MixedIntLinearGame.isMixedEpsNashEquilibrium_two_mul_of_nash`,
  `MixedIntLinearGame.isEpsNashEquilibriumOn_of_approx_pure`, and `IntegerProgrammingGame.*`
  versions.
- `MixedIntLinearGame.mixedStrategySet_mono_of_subset`,
  `MixedIntLinearGame.isMixedEpsNashEquilibrium_iff_sgm_stopping_of_integrable`,
  `MixedIntLinearGame.isMixedEpsNashEquilibrium_iff_sgm_stopping`,
  `MixedIntLinearGame.isMixedEpsNashEquilibrium_of_sgm_stopping_of_integrable`,
  `MixedIntLinearGame.isMixedEpsNashEquilibrium_of_sgm_stopping`,
  `MixedIntLinearGame.sgm_stopping_of_isMixedEpsNashEquilibrium_of_integrable`,
  `MixedIntLinearGame.sgm_stopping_of_isMixedEpsNashEquilibrium`.
- `MixedIntLinearGame.exists_separable_pwl_approx_of_subset_box`,
  `IntegerProgrammingGame.exists_separable_pwl_approx_of_subset_box`,
  `hasStrictAbsApproxOn_piecewise_of_sandwiched`, `cube_first_piece_tangent_witness`.
- `directApprox_tolerance_eq`, `MixedIntLinearGame.directApprox_isMixedEpsNashEquilibrium`,
  `IntegerProgrammingGame.directApprox_isMixedEpsNashEquilibrium`,
  `MixedIntLinearGame.directApprox_of_sgm_absGap`,
  `MixedIntLinearGame.twoLevelApprox_stage1_guarantee`,
  `MixedIntLinearGame.twoLevelApprox_isMixedEpsNashEquilibrium`,
  `IntegerProgrammingGame.twoLevelApprox_isMixedEpsNashEquilibrium`,
  `twoLevelApprox_experimental_stage1_ratio`, `unscaledGapGame`,
  `sgm_unscaled_stopping_exceeds_target_counterexample`, `nonlinearPwlApproxWitness`.

## Source correspondence

Formalizes `main.tex`:
- Payoff decomposition (`main.tex` lines 211–215): `withPayoff`,
  `hasStrictAbsApproxOn_decomp_payoff`.
- Proposition 1 (Section 3.1, `main.tex` lines 221–239):
  `isMixedEpsNashEquilibrium_of_approx*`, `isMixedEpsNashEquilibrium_two_mul_of_nash*`,
  `isEpsNashEquilibriumOn_of_approx_pure`.
- SGM stopping and inner approximation (`main.tex` lines 248–251, 417–419, 569):
  `mixedStrategySet_mono_of_subset`, `isMixedEpsNashEquilibrium_iff_sgm_stopping*`,
  `isMixedEpsNashEquilibrium_of_sgm_stopping*`, `sgm_stopping_of_isMixedEpsNashEquilibrium*`,
  `sgm_unscaled_stopping_exceeds_target_counterexample`.
- PWL approximations (`main.tex` lines 255–274, Figures 1a–1b):
  `exists_separable_pwl_approx_of_subset_box`, `hasStrictAbsApproxOn_piecewise_of_sandwiched`,
  `cube_first_piece_tangent_witness`.
- Direct and 2-level approximation (Algorithm 1, `main.tex` lines 281–311, 421):
  `directApprox_isMixedEpsNashEquilibrium`, `directApprox_of_sgm_absGap`,
  `twoLevelApprox_stage1_guarantee`, `twoLevelApprox_isMixedEpsNashEquilibrium`,
  `twoLevelApprox_experimental_stage1_ratio`.
-/

public section

namespace Papers.arxiv_2402_04250

open MeasureTheory
open GameTheory (prodMixedMeasure)

/-! ### Game payoff replacement and separable approximation transfer -/

section PayoffUpdate

variable {M : Type*} [Fintype M]

/-- Replace the payoff family of a `MixedIntLinearGame` while keeping dimensions and linear
mixed-integer constraints unchanged. -/
abbrev MixedIntLinearGame.withPayoff (G : MixedIntLinearGame M)
    (payoff' : M → (∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ) → ℝ) :
    MixedIntLinearGame M where
  nCont := G.nCont
  nInt := G.nInt
  nCons := G.nCons
  A := G.A
  b := G.b
  payoff := payoff'

/-- Replace the payoff family of an `IntegerProgrammingGame` while keeping dimensions and
rational linear mixed-integer constraints unchanged. -/
abbrev IntegerProgrammingGame.withPayoff (G : IntegerProgrammingGame M)
    (payoff' : M → (∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ) → ℝ) :
    IntegerProgrammingGame M where
  nCont := G.nCont
  nInt := G.nInt
  nCons := G.nCons
  A := G.A
  b := G.b
  payoff := payoff'

end PayoffUpdate

section PayoffTransfer

variable {M : Type*} [Fintype M]

/-- Payoff evaluation on `MixedIntLinearGame.withPayoff`. -/
theorem MixedIntLinearGame.withPayoff_payoff (G : MixedIntLinearGame M)
    (payoff' : M → (∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ) → ℝ) :
    (G.withPayoff payoff').payoff = payoff' := rfl

/-- Strategy sets are preserved by `MixedIntLinearGame.withPayoff`. -/
theorem MixedIntLinearGame.strategySet_withPayoff (G : MixedIntLinearGame M)
    (payoff' : M → (∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ) → ℝ) (p : M) :
    (G.withPayoff payoff').strategySet p = G.strategySet p := rfl

/-- Profile sets are preserved by `MixedIntLinearGame.withPayoff`. -/
theorem MixedIntLinearGame.profileSet_withPayoff (G : MixedIntLinearGame M)
    (payoff' : M → (∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ) → ℝ) :
    (G.withPayoff payoff').profileSet = G.profileSet := rfl

/-- Mixed strategy sets are preserved by `MixedIntLinearGame.withPayoff`. -/
theorem MixedIntLinearGame.mixedStrategySet_withPayoff (G : MixedIntLinearGame M)
    (payoff' : M → (∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ) → ℝ) (p : M) :
    (G.withPayoff payoff').mixedStrategySet p = G.mixedStrategySet p := rfl

/-- Coercion to `MixedIntLinearGame` commutes with `IntegerProgrammingGame.withPayoff`. -/
theorem IntegerProgrammingGame.toMixedIntLinearGame_withPayoff
    (G : IntegerProgrammingGame M)
    (payoff' : M → (∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ) → ℝ) :
    (G.withPayoff payoff').toMixedIntLinearGame = G.toMixedIntLinearGame.withPayoff payoff' := rfl

/-- Payoff evaluation on `IntegerProgrammingGame.withPayoff`. -/
theorem IntegerProgrammingGame.withPayoff_payoff (G : IntegerProgrammingGame M)
    (payoff' : M → (∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ) → ℝ) :
    (G.withPayoff payoff').payoff = payoff' := rfl

/-- Strategy sets are preserved by `IntegerProgrammingGame.withPayoff`. -/
theorem IntegerProgrammingGame.strategySet_withPayoff (G : IntegerProgrammingGame M)
    (payoff' : M → (∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ) → ℝ) (p : M) :
    (G.withPayoff payoff').strategySet p = G.strategySet p := rfl

/-- Profile sets are preserved by `IntegerProgrammingGame.withPayoff`. -/
theorem IntegerProgrammingGame.profileSet_withPayoff (G : IntegerProgrammingGame M)
    (payoff' : M → (∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ) → ℝ) :
    (G.withPayoff payoff').profileSet = G.profileSet := rfl

/-- Mixed strategy sets are preserved by `IntegerProgrammingGame.withPayoff`. -/
theorem IntegerProgrammingGame.mixedStrategySet_withPayoff (G : IntegerProgrammingGame M)
    (payoff' : M → (∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ) → ℝ) (p : M) :
    (G.withPayoff payoff').mixedStrategySet p = G.mixedStrategySet p := rfl

/-- Approximating the individual component `f p` within `δ` on `G.strategySet p` approximates
`Π^p(x^p; x^{-p}) = f^p(x^p) + g^p(x^p; x^{-p})` by `fHat^p(x^p) + g^p(x^p; x^{-p})` within
`δ` on `G.profileSet`. -/
theorem isAbsApproxOn_decomp_payoff (G : MixedIntLinearGame M)
    {f fHat : ∀ p, (Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ) → ℝ}
    {g : M → (∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ) → ℝ} {δ : ℝ}
    (hdecomp : ∀ p, ∀ x ∈ G.profileSet, G.payoff p x = f p (x p) + g p x)
    (happrox : ∀ p, Optimization.IsAbsApproxOn (f p) (fHat p) (G.strategySet p) δ) (p : M) :
    Optimization.IsAbsApproxOn (G.payoff p) (fun x ↦ fHat p (x p) + g p x) G.profileSet δ := by
  rw [Optimization.isAbsApproxOn_iff]
  intro x hx
  have hxp : x p ∈ G.strategySet p := (G.mem_profileSet_iff.mp hx) p
  rw [hdecomp p x hx]
  simpa only [add_sub_add_right_eq_sub] using
    (Optimization.isAbsApproxOn_iff (f p) (fHat p) (G.strategySet p) δ).mp (happrox p) (x p) hxp

/-- Strict `δ`-absolute approximation transfer for decomposed IPG payoffs
`Π^p(x^p; x^{-p}) = f^p(x^p) + g^p(x^p; x^{-p})`. -/
theorem hasStrictAbsApproxOn_decomp_payoff (G : MixedIntLinearGame M)
    {f fHat : ∀ p, (Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ) → ℝ}
    {g : M → (∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ) → ℝ} {δ : ℝ}
    (hdecomp : ∀ p, ∀ x ∈ G.profileSet, G.payoff p x = f p (x p) + g p x)
    (happrox : ∀ p, HasStrictAbsApproxOn (f p) (fHat p) (G.strategySet p) δ) (p : M) :
    HasStrictAbsApproxOn (G.payoff p) (fun x ↦ fHat p (x p) + g p x) G.profileSet δ := by
  rcases happrox p with ⟨hδ, ha⟩
  rw [hasStrictAbsApproxOn_def]
  exact ⟨hδ, isAbsApproxOn_decomp_payoff G hdecomp (fun q ↦ (happrox q).isAbsApproxOn) p⟩

end PayoffTransfer

/-! ### Equilibrium transfer under payoff approximation (Proposition 1) -/

section BoxBoundedness

variable {M : Type*} [Fintype M]

private lemma boundedOn_profileSet_of_subset_box (G : MixedIntLinearGame M)
    {ℓ u : ∀ p, Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ}
    (hbox : ∀ p, G.strategySet p ⊆ Set.pi Set.univ fun j ↦ Set.Icc (ℓ p j) (u p j))
    {φ : (∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ) → ℝ}
    (hcont : ContinuousOn φ G.profileSet) :
    ∃ C : ℝ, ∀ x ∈ G.profileSet, |φ x| ≤ C := by
  rcases G.profileSet.eq_empty_or_nonempty with hemp | hne
  · exact ⟨0, fun x hx ↦ by simp [hemp] at hx⟩
  · have hcomp_p : ∀ p, IsCompact (G.strategySet p) :=
      fun p ↦ G.isCompact_strategySet_of_subset_box p (hbox p)
    have hcomp : IsCompact G.profileSet := by
      rw [G.profileSet_def]
      exact isCompact_univ_pi hcomp_p
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont
    exact ⟨C, fun x hx ↦ by simpa only [Real.norm_eq_abs] using hC x hx⟩

end BoxBoundedness

section PropositionOne

variable {M : Type*} [Fintype M] [DecidableEq M]

namespace MixedIntLinearGame

/-- **Proposition 1(ii) (integrability form)**: if `G.payoff p = f p + g p` on `G.profileSet`
and `fHat p` strictly `δ`-absolutely approximates `f p` on `G.strategySet p`, then any mixed
`δ_M`-Nash equilibrium of the approximated game `Ghat` is a mixed `(2 * δ + δ_M)`-Nash
equilibrium of `G`. -/
theorem isMixedEpsNashEquilibrium_of_approx_of_integrable (G : MixedIntLinearGame M)
    {f fHat : ∀ p, (Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ) → ℝ}
    {g : M → (∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ) → ℝ} {δ δM : ℝ}
    {σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)}
    (hdecomp : ∀ p, ∀ x ∈ G.profileSet, G.payoff p x = f p (x p) + g p x)
    (happrox : ∀ p, HasStrictAbsApproxOn (f p) (fHat p) (G.strategySet p) δ)
    (hu : ∀ p, ∀ τ ∈ G.mixedStrategySet p,
      Integrable (G.payoff p) (prodMixedMeasure (Function.update σ p τ)))
    (huHat : ∀ p, ∀ τ ∈ G.mixedStrategySet p,
      Integrable (fun x ↦ fHat p (x p) + g p x) (prodMixedMeasure (Function.update σ p τ)))
    (heq : (G.withPayoff (fun p x ↦ fHat p (x p) + g p x)).IsMixedEpsNashEquilibrium δM σ) :
    G.IsMixedEpsNashEquilibrium (2 * δ + δM) σ := by
  have happ : ∀ p, ∀ x ∈ Set.pi Set.univ G.strategySet,
      |G.payoff p x - (fHat p (x p) + g p x)| ≤ δ := by
    intro p x hx
    rw [← G.profileSet_def] at hx
    exact ((hasStrictAbsApproxOn_iff _ _ _ _).mp
      (hasStrictAbsApproxOn_decomp_payoff G hdecomp happrox p)).2 x hx
  exact GameTheory.isMixedEpsNashEquilibriumOn_of_approx_of_integrable happ hu huHat heq

/-- **Proposition 1(ii) (strongly measurable and bounded form)**: under strong measurability of
payoffs and boundedness of the approximated payoff on `G.profileSet`, any mixed `δ_M`-Nash
equilibrium of `Ghat` is a mixed `(2 * δ + δ_M)`-Nash equilibrium of `G`. -/
theorem isMixedEpsNashEquilibrium_of_approx (G : MixedIntLinearGame M)
    {f fHat : ∀ p, (Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ) → ℝ}
    {g : M → (∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ) → ℝ} {δ δM : ℝ}
    {σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)}
    (hdecomp : ∀ p, ∀ x ∈ G.profileSet, G.payoff p x = f p (x p) + g p x)
    (happrox : ∀ p, HasStrictAbsApproxOn (f p) (fHat p) (G.strategySet p) δ)
    (hu_meas : ∀ p, StronglyMeasurable (G.payoff p))
    (huHat_meas : ∀ p, StronglyMeasurable (fun x ↦ fHat p (x p) + g p x))
    (hbdd : ∀ p, ∃ C : ℝ, ∀ x ∈ G.profileSet, |fHat p (x p) + g p x| ≤ C)
    (heq : (G.withPayoff (fun p x ↦ fHat p (x p) + g p x)).IsMixedEpsNashEquilibrium δM σ) :
    G.IsMixedEpsNashEquilibrium (2 * δ + δM) σ := by
  have happ : ∀ p, ∀ x ∈ Set.pi Set.univ G.strategySet,
      |G.payoff p x - (fHat p (x p) + g p x)| ≤ δ := by
    intro p x hx
    rw [← G.profileSet_def] at hx
    exact ((hasStrictAbsApproxOn_iff _ _ _ _).mp
      (hasStrictAbsApproxOn_decomp_payoff G hdecomp happrox p)).2 x hx
  have hbdd' : ∀ p, ∃ C : ℝ, ∀ x ∈ Set.pi Set.univ G.strategySet, |fHat p (x p) + g p x| ≤ C := by
    intro p
    simpa only [← G.profileSet_def] using hbdd p
  exact GameTheory.isMixedEpsNashEquilibriumOn_of_approx happ hu_meas huHat_meas hbdd' heq

/-- **Proposition 1(ii) (compact-box continuous form)**: when every strategy set `G.strategySet p`
lies in a compact coordinate box and both payoffs are continuous, boundedness and strong
measurability hold automatically. -/
theorem isMixedEpsNashEquilibrium_of_approx_of_subset_box (G : MixedIntLinearGame M)
    {ℓ u : ∀ p, Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ}
    (hbox : ∀ p, G.strategySet p ⊆ Set.pi Set.univ fun j ↦ Set.Icc (ℓ p j) (u p j))
    {f fHat : ∀ p, (Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ) → ℝ}
    {g : M → (∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ) → ℝ} {δ δM : ℝ}
    {σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)}
    (hdecomp : ∀ p, ∀ x ∈ G.profileSet, G.payoff p x = f p (x p) + g p x)
    (happrox : ∀ p, HasStrictAbsApproxOn (f p) (fHat p) (G.strategySet p) δ)
    (hu_cont : ∀ p, Continuous (G.payoff p))
    (huHat_cont : ∀ p, Continuous (fun x ↦ fHat p (x p) + g p x))
    (heq : (G.withPayoff (fun p x ↦ fHat p (x p) + g p x)).IsMixedEpsNashEquilibrium δM σ) :
    G.IsMixedEpsNashEquilibrium (2 * δ + δM) σ :=
  G.isMixedEpsNashEquilibrium_of_approx hdecomp happrox
    (fun p ↦ (hu_cont p).measurable.stronglyMeasurable)
    (fun p ↦ (huHat_cont p).measurable.stronglyMeasurable)
    (fun p ↦ boundedOn_profileSet_of_subset_box G hbox (huHat_cont p).continuousOn)
    heq

/-- **Proposition 1(i)**: an exact mixed Nash equilibrium of the `δ`-approximated game `Ghat`
is a mixed `(2 * δ)`-Nash equilibrium of `G`. -/
theorem isMixedEpsNashEquilibrium_two_mul_of_nash (G : MixedIntLinearGame M)
    {f fHat : ∀ p, (Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ) → ℝ}
    {g : M → (∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ) → ℝ} {δ : ℝ}
    {σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)}
    (hdecomp : ∀ p, ∀ x ∈ G.profileSet, G.payoff p x = f p (x p) + g p x)
    (happrox : ∀ p, HasStrictAbsApproxOn (f p) (fHat p) (G.strategySet p) δ)
    (hu_meas : ∀ p, StronglyMeasurable (G.payoff p))
    (huHat_meas : ∀ p, StronglyMeasurable (fun x ↦ fHat p (x p) + g p x))
    (hbdd : ∀ p, ∃ C : ℝ, ∀ x ∈ G.profileSet, |fHat p (x p) + g p x| ≤ C)
    (heq : (G.withPayoff (fun p x ↦ fHat p (x p) + g p x)).IsMixedNashEquilibrium σ) :
    G.IsMixedEpsNashEquilibrium (2 * δ) σ := by
  simpa only [add_zero] using G.isMixedEpsNashEquilibrium_of_approx hdecomp happrox
    hu_meas huHat_meas hbdd
    ((G.withPayoff (fun p x ↦ fHat p (x p) + g p x)).isMixedEpsNashEquilibrium_zero_iff σ |>.mpr
      heq)

/-- **Proposition 1(i) (compact-box continuous form)**. -/
theorem isMixedEpsNashEquilibrium_two_mul_of_nash_of_subset_box (G : MixedIntLinearGame M)
    {ℓ u : ∀ p, Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ}
    (hbox : ∀ p, G.strategySet p ⊆ Set.pi Set.univ fun j ↦ Set.Icc (ℓ p j) (u p j))
    {f fHat : ∀ p, (Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ) → ℝ}
    {g : M → (∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ) → ℝ} {δ : ℝ}
    {σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)}
    (hdecomp : ∀ p, ∀ x ∈ G.profileSet, G.payoff p x = f p (x p) + g p x)
    (happrox : ∀ p, HasStrictAbsApproxOn (f p) (fHat p) (G.strategySet p) δ)
    (hu_cont : ∀ p, Continuous (G.payoff p))
    (huHat_cont : ∀ p, Continuous (fun x ↦ fHat p (x p) + g p x))
    (heq : (G.withPayoff (fun p x ↦ fHat p (x p) + g p x)).IsMixedNashEquilibrium σ) :
    G.IsMixedEpsNashEquilibrium (2 * δ) σ := by
  simpa only [add_zero] using G.isMixedEpsNashEquilibrium_of_approx_of_subset_box hbox hdecomp
    happrox hu_cont huHat_cont
    ((G.withPayoff (fun p x ↦ fHat p (x p) + g p x)).isMixedEpsNashEquilibrium_zero_iff σ |>.mpr
      heq)

/-- **Proposition 1(ii) (pure-strategy form)** without measurability or boundedness hypotheses. -/
theorem isEpsNashEquilibriumOn_of_approx_pure (G : MixedIntLinearGame M)
    {f fHat : ∀ p, (Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ) → ℝ}
    {g : M → (∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ) → ℝ} {δ δM : ℝ}
    {x : ∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ}
    (hdecomp : ∀ p, ∀ z ∈ G.profileSet, G.payoff p z = f p (z p) + g p z)
    (happrox : ∀ p, HasStrictAbsApproxOn (f p) (fHat p) (G.strategySet p) δ)
    (heq : GameTheory.IsEpsNashEquilibriumOn G.strategySet
      (fun p z ↦ fHat p (z p) + g p z) δM x) :
    GameTheory.IsEpsNashEquilibriumOn G.strategySet G.payoff (2 * δ + δM) x := by
  have happ : ∀ p, ∀ z ∈ Set.pi Set.univ G.strategySet,
      |G.payoff p z - (fHat p (z p) + g p z)| ≤ δ := by
    intro p z hz
    rw [← G.profileSet_def] at hz
    exact ((hasStrictAbsApproxOn_iff _ _ _ _).mp
      (hasStrictAbsApproxOn_decomp_payoff G hdecomp happrox p)).2 z hz
  exact GameTheory.isEpsNashEquilibriumOn_of_approx happ heq

end MixedIntLinearGame

namespace IntegerProgrammingGame

/-- **Proposition 1(ii)** specialized to an `IntegerProgrammingGame`. -/
theorem isMixedEpsNashEquilibrium_of_approx (G : IntegerProgrammingGame M)
    {f fHat : ∀ p, (Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ) → ℝ}
    {g : M → (∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ) → ℝ} {δ δM : ℝ}
    {σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)}
    (hdecomp : ∀ p, ∀ x ∈ G.profileSet, G.payoff p x = f p (x p) + g p x)
    (happrox : ∀ p, HasStrictAbsApproxOn (f p) (fHat p) (G.strategySet p) δ)
    (hu_meas : ∀ p, StronglyMeasurable (G.payoff p))
    (huHat_meas : ∀ p, StronglyMeasurable (fun x ↦ fHat p (x p) + g p x))
    (hbdd : ∀ p, ∃ C : ℝ, ∀ x ∈ G.profileSet, |fHat p (x p) + g p x| ≤ C)
    (heq : (G.withPayoff (fun p x ↦ fHat p (x p) + g p x)).IsMixedEpsNashEquilibrium δM σ) :
    G.IsMixedEpsNashEquilibrium (2 * δ + δM) σ :=
  G.toMixedIntLinearGame.isMixedEpsNashEquilibrium_of_approx
    hdecomp happrox hu_meas huHat_meas hbdd heq

/-- **Proposition 1(ii)** for compact-box continuous `IntegerProgrammingGame`s. -/
theorem isMixedEpsNashEquilibrium_of_approx_of_subset_box (G : IntegerProgrammingGame M)
    {ℓ u : ∀ p, Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ}
    (hbox : ∀ p, G.strategySet p ⊆ Set.pi Set.univ fun j ↦ Set.Icc (ℓ p j) (u p j))
    {f fHat : ∀ p, (Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ) → ℝ}
    {g : M → (∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ) → ℝ} {δ δM : ℝ}
    {σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)}
    (hdecomp : ∀ p, ∀ x ∈ G.profileSet, G.payoff p x = f p (x p) + g p x)
    (happrox : ∀ p, HasStrictAbsApproxOn (f p) (fHat p) (G.strategySet p) δ)
    (hu_cont : ∀ p, Continuous (G.payoff p))
    (huHat_cont : ∀ p, Continuous (fun x ↦ fHat p (x p) + g p x))
    (heq : (G.withPayoff (fun p x ↦ fHat p (x p) + g p x)).IsMixedEpsNashEquilibrium δM σ) :
    G.IsMixedEpsNashEquilibrium (2 * δ + δM) σ :=
  G.toMixedIntLinearGame.isMixedEpsNashEquilibrium_of_approx_of_subset_box
    hbox hdecomp happrox hu_cont huHat_cont heq

/-- **Proposition 1(i)** for compact-box continuous `IntegerProgrammingGame`s. -/
theorem isMixedEpsNashEquilibrium_two_mul_of_nash_of_subset_box (G : IntegerProgrammingGame M)
    {ℓ u : ∀ p, Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ}
    (hbox : ∀ p, G.strategySet p ⊆ Set.pi Set.univ fun j ↦ Set.Icc (ℓ p j) (u p j))
    {f fHat : ∀ p, (Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ) → ℝ}
    {g : M → (∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ) → ℝ} {δ : ℝ}
    {σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)}
    (hdecomp : ∀ p, ∀ x ∈ G.profileSet, G.payoff p x = f p (x p) + g p x)
    (happrox : ∀ p, HasStrictAbsApproxOn (f p) (fHat p) (G.strategySet p) δ)
    (hu_cont : ∀ p, Continuous (G.payoff p))
    (huHat_cont : ∀ p, Continuous (fun x ↦ fHat p (x p) + g p x))
    (heq : (G.withPayoff (fun p x ↦ fHat p (x p) + g p x)).IsMixedNashEquilibrium σ) :
    G.IsMixedEpsNashEquilibrium (2 * δ) σ :=
  G.toMixedIntLinearGame.isMixedEpsNashEquilibrium_two_mul_of_nash_of_subset_box
    hbox hdecomp happrox hu_cont huHat_cont heq

end IntegerProgrammingGame

end PropositionOne

/-! ### SGM stopping criterion, solver absolute gap, and inner approximations -/

section InnerApproxMono

variable {M : Type*} [Fintype M]

/-- Any mixed strategy supported on an inner approximation `Xhat p ⊆ G.strategySet p` belongs
to `G.mixedStrategySet p`. -/
theorem MixedIntLinearGame.mixedStrategySet_mono_of_subset (G : MixedIntLinearGame M)
    {Xhat : ∀ p, Set (Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ)}
    (hsub : ∀ p, Xhat p ⊆ G.strategySet p) {p : M}
    {μ : ProbabilityMeasure (Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ)}
    (hμ : μ ∈ ProbabilityMeasure.SupportedOn (Xhat p)) :
    μ ∈ G.mixedStrategySet p :=
  ProbabilityMeasure.supportedOn_mono (hsub p) hμ

end InnerApproxMono

section SGMStopping

variable {M : Type*} [Fintype M] [DecidableEq M]

namespace MixedIntLinearGame

/-- **Exact SGM stopping equivalence (integrable form, `main.tex` line 248)**: given a feasible
best response `xBar p ∈ G.strategySet p` for each player `p`, `σ` is a mixed `ε`-Nash equilibrium
of `G` if and only if every `σ p` is feasible and `xBar p` improves `p`'s expected payoff by at
most `ε`. -/
theorem isMixedEpsNashEquilibrium_iff_sgm_stopping_of_integrable (G : MixedIntLinearGame M)
    {ε : ℝ} {σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)}
    {xBar : ∀ p, Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ}
    (hxBar_mem : ∀ p, xBar p ∈ G.strategySet p)
    (hxBar_br : ∀ p, ∀ y ∈ G.strategySet p,
      G.expectedPayoff p (Function.update σ p (diracProba y)) ≤
        G.expectedPayoff p (Function.update σ p (diracProba (xBar p))))
    (hint : ∀ p, ∀ τ ∈ G.mixedStrategySet p,
      Integrable (G.payoff p) (prodMixedMeasure (Function.update σ p τ))) :
    G.IsMixedEpsNashEquilibrium ε σ ↔
      (∀ p, σ p ∈ G.mixedStrategySet p) ∧
        ∀ p, G.expectedPayoff p (Function.update σ p (diracProba (xBar p))) -
          G.expectedPayoff p σ ≤ ε := by
  rw [G.isMixedEpsNashEquilibrium_iff_eq_equilibrium_of_integrable hint]
  refine and_congr_right fun _ ↦ ⟨fun h p ↦ by linarith [h p (xBar p) (hxBar_mem p)],
    fun h p y hy ↦ by linarith [hxBar_br p y hy, h p]⟩

/-- **Exact SGM stopping equivalence** (strongly measurable and bounded form). -/
theorem isMixedEpsNashEquilibrium_iff_sgm_stopping (G : MixedIntLinearGame M)
    {ε : ℝ} {σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)}
    {xBar : ∀ p, Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ}
    (hxBar_mem : ∀ p, xBar p ∈ G.strategySet p)
    (hxBar_br : ∀ p, ∀ y ∈ G.strategySet p,
      G.expectedPayoff p (Function.update σ p (diracProba y)) ≤
        G.expectedPayoff p (Function.update σ p (diracProba (xBar p))))
    (hmeas : ∀ p, StronglyMeasurable (G.payoff p))
    (hbdd : ∀ p, ∃ C : ℝ, ∀ x ∈ G.profileSet, |G.payoff p x| ≤ C) :
    G.IsMixedEpsNashEquilibrium ε σ ↔
      (∀ p, σ p ∈ G.mixedStrategySet p) ∧
        ∀ p, G.expectedPayoff p (Function.update σ p (diracProba (xBar p))) -
          G.expectedPayoff p σ ≤ ε := by
  rw [G.isMixedEpsNashEquilibrium_iff_eq_equilibrium hmeas hbdd]
  refine and_congr_right fun _ ↦ ⟨fun h p ↦ by linarith [h p (xBar p) (hxBar_mem p)],
    fun h p y hy ↦ by linarith [hxBar_br p y hy, h p]⟩

/-- **SGM stopping criterion with solver absolute gap** (integrable form): if each player `p`
plays a mixed strategy supported on `G.strategySet p` and `xBar p` bounds all `G.strategySet p`
deviations within `δ_gap` while improving over `σ` by at most `ε - δ_gap`, then `σ` is a mixed
`ε`-Nash equilibrium of `G`. -/
theorem isMixedEpsNashEquilibrium_of_sgm_stopping_of_integrable (G : MixedIntLinearGame M)
    {ε δgap : ℝ} {σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)}
    {xBar : ∀ p, Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ}
    (hmem : ∀ p, σ p ∈ G.mixedStrategySet p)
    (hxBar_gap : ∀ p, ∀ y ∈ G.strategySet p,
      G.expectedPayoff p (Function.update σ p (diracProba y)) ≤
        G.expectedPayoff p (Function.update σ p (diracProba (xBar p))) + δgap)
    (hstop : ∀ p,
      G.expectedPayoff p (Function.update σ p (diracProba (xBar p))) - G.expectedPayoff p σ ≤
        ε - δgap)
    (hint : ∀ p, ∀ τ ∈ G.mixedStrategySet p,
      Integrable (G.payoff p) (prodMixedMeasure (Function.update σ p τ))) :
    G.IsMixedEpsNashEquilibrium ε σ := by
  rw [G.isMixedEpsNashEquilibrium_iff_eq_equilibrium_of_integrable hint]
  refine ⟨hmem, fun p y hy ↦ ?_⟩
  have h1 := hxBar_gap p y hy
  have h2 := hstop p
  linarith

/-- **SGM stopping criterion with solver absolute gap** (strongly measurable and bounded form). -/
theorem isMixedEpsNashEquilibrium_of_sgm_stopping (G : MixedIntLinearGame M)
    {ε δgap : ℝ} {σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)}
    {xBar : ∀ p, Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ}
    (hmem : ∀ p, σ p ∈ G.mixedStrategySet p)
    (hxBar_gap : ∀ p, ∀ y ∈ G.strategySet p,
      G.expectedPayoff p (Function.update σ p (diracProba y)) ≤
        G.expectedPayoff p (Function.update σ p (diracProba (xBar p))) + δgap)
    (hstop : ∀ p,
      G.expectedPayoff p (Function.update σ p (diracProba (xBar p))) - G.expectedPayoff p σ ≤
        ε - δgap)
    (hmeas : ∀ p, StronglyMeasurable (G.payoff p))
    (hbdd : ∀ p, ∃ C : ℝ, ∀ x ∈ G.profileSet, |G.payoff p x| ≤ C) :
    G.IsMixedEpsNashEquilibrium ε σ := by
  rw [G.isMixedEpsNashEquilibrium_iff_eq_equilibrium hmeas hbdd]
  refine ⟨hmem, fun p y hy ↦ ?_⟩
  have h1 := hxBar_gap p y hy
  have h2 := hstop p
  linarith

/-- **Necessity of the SGM stopping criterion with solver gap (integrable form)**: any mixed
`(ε - δ_gap)`-Nash equilibrium `σ` satisfies the solver-gap stopping bound for every feasible
point `xBar p ∈ G.strategySet p`. -/
theorem sgm_stopping_of_isMixedEpsNashEquilibrium_of_integrable (G : MixedIntLinearGame M)
    {ε δgap : ℝ} {σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)}
    {xBar : ∀ p, Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ}
    (hxBar_mem : ∀ p, xBar p ∈ G.strategySet p)
    (heq : G.IsMixedEpsNashEquilibrium (ε - δgap) σ)
    (hint : ∀ p, ∀ τ ∈ G.mixedStrategySet p,
      Integrable (G.payoff p) (prodMixedMeasure (Function.update σ p τ))) (p : M) :
    G.expectedPayoff p (Function.update σ p (diracProba (xBar p))) - G.expectedPayoff p σ ≤
      ε - δgap := by
  have h := (G.isMixedEpsNashEquilibrium_iff_eq_equilibrium_of_integrable hint).mp heq
  linarith [h.2 p (xBar p) (hxBar_mem p)]

/-- **Necessity of the SGM stopping criterion with solver gap** (strongly measurable and bounded
form). -/
theorem sgm_stopping_of_isMixedEpsNashEquilibrium (G : MixedIntLinearGame M)
    {ε δgap : ℝ} {σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)}
    {xBar : ∀ p, Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ}
    (hxBar_mem : ∀ p, xBar p ∈ G.strategySet p)
    (heq : G.IsMixedEpsNashEquilibrium (ε - δgap) σ)
    (hmeas : ∀ p, StronglyMeasurable (G.payoff p))
    (hbdd : ∀ p, ∃ C : ℝ, ∀ x ∈ G.profileSet, |G.payoff p x| ≤ C) (p : M) :
    G.expectedPayoff p (Function.update σ p (diracProba (xBar p))) - G.expectedPayoff p σ ≤
      ε - δgap := by
  have h := (G.isMixedEpsNashEquilibrium_iff_eq_equilibrium hmeas hbdd).mp heq
  linarith [h.2 p (xBar p) (hxBar_mem p)]

end MixedIntLinearGame

end SGMStopping

/-! ### Separable PWL approximation and piecewise tangent-envelope geometry -/

section PwlApproximation

variable {M : Type*} [Fintype M]

/-- If `G.strategySet p` lies inside a compact coordinate box `∏ j, [ℓ p j, u p j]` and `f p` is
a separable sum `∑ j, phi p j (y j)` of coordinatewise continuous functions, then for every `δ > 0`
there exist globally continuous, globally piecewise-affine coordinate approximations `phiHat p j`
whose sum `fHat p` strictly `δ`-absolutely approximates `f p` on `G.strategySet p`. -/
theorem MixedIntLinearGame.exists_separable_pwl_approx_of_subset_box (G : MixedIntLinearGame M)
    {ℓ u : ∀ p, Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ}
    (hlu : ∀ p j, ℓ p j ≤ u p j)
    (hbox : ∀ p, G.strategySet p ⊆ Set.pi Set.univ fun j ↦ Set.Icc (ℓ p j) (u p j))
    (phi : ∀ p, Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ → ℝ)
    (hcont : ∀ p j, ContinuousOn (phi p j) (Set.Icc (ℓ p j) (u p j)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ phiHat : ∀ p, Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ → ℝ,
      (∀ p j, Continuous (phiHat p j) ∧
        TauCeti.IsPiecewiseAffineOn (phiHat p j) Set.univ ∧
        TauCeti.IsPLOn (phiHat p j) (Set.Icc (ℓ p j) (u p j))) ∧
      (∀ p, HasStrictAbsApproxOn
        (fun y ↦ ∑ j, phi p j (y j))
        (fun y ↦ ∑ j, phiHat p j (y j))
        (G.strategySet p) δ) := by
  have hplayer : ∀ p : M, ∃ phiHat_p : Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ → ℝ,
      (∀ j, Continuous (phiHat_p j) ∧
        TauCeti.IsPiecewiseAffineOn (phiHat_p j) Set.univ ∧
        TauCeti.IsPLOn (phiHat_p j) (Set.Icc (ℓ p j) (u p j))) ∧
      Optimization.IsAbsApproxOn
        (fun y ↦ ∑ j, phi p j (y j))
        (fun y ↦ ∑ j, phiHat_p j (y j))
        (Set.pi Set.univ fun j ↦ Set.Icc (ℓ p j) (u p j)) δ :=
    fun p ↦ Optimization.exists_separable_pwl_isAbsApproxOn_box (hlu p) (hcont p) hδ
  choose phiHat hpwl hboxApprox using hplayer
  refine ⟨phiHat, hpwl, fun p ↦ ?_⟩
  rw [hasStrictAbsApproxOn_def]
  exact ⟨hδ, (hboxApprox p).mono (hbox p)⟩

/-- Separable continuous PWL `δ`-approximation existence for compact-box
`IntegerProgrammingGame`s. -/
theorem IntegerProgrammingGame.exists_separable_pwl_approx_of_subset_box
    (G : IntegerProgrammingGame M) {ℓ u : ∀ p, Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ}
    (hlu : ∀ p j, ℓ p j ≤ u p j)
    (hbox : ∀ p, G.strategySet p ⊆ Set.pi Set.univ fun j ↦ Set.Icc (ℓ p j) (u p j))
    (phi : ∀ p, Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ → ℝ)
    (hcont : ∀ p j, ContinuousOn (phi p j) (Set.Icc (ℓ p j) (u p j)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ phiHat : ∀ p, Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ → ℝ,
      (∀ p j, Continuous (phiHat p j) ∧
        TauCeti.IsPiecewiseAffineOn (phiHat p j) Set.univ ∧
        TauCeti.IsPLOn (phiHat p j) (Set.Icc (ℓ p j) (u p j))) ∧
      (∀ p, HasStrictAbsApproxOn
        (fun y ↦ ∑ j, phi p j (y j))
        (fun y ↦ ∑ j, phiHat p j (y j))
        (G.strategySet p) δ) :=
  G.toMixedIntLinearGame.exists_separable_pwl_approx_of_subset_box hlu hbox phi hcont hδ

/-- Any piecewise function (possibly discontinuous at piece boundaries, as produced by Codsi et
al.'s general-case PWL algorithm) sandwiched within `[f x - δ, f x + δ]` on each piece of a finite
cover of `[a, b]` strictly `δ`-absolutely approximates `f` on `[a, b]`. -/
theorem hasStrictAbsApproxOn_piecewise_of_sandwiched {ι : Type*} (pieces : Finset ι)
    (S : ι → Set ℝ) (f fHat : ℝ → ℝ) {a b δ : ℝ} (hδ : 0 < δ)
    (hcov : Set.Icc a b ⊆ ⋃ i ∈ pieces, S i)
    (hsand : ∀ i ∈ pieces, ∀ x ∈ S i, f x - δ ≤ fHat x ∧ fHat x ≤ f x + δ) :
    HasStrictAbsApproxOn f fHat (Set.Icc a b) δ := by
  rw [hasStrictAbsApproxOn_iff]
  refine ⟨hδ, fun x hx ↦ ?_⟩
  have hx' := hcov hx
  simp only [Set.mem_iUnion, exists_prop] at hx'
  obtain ⟨i, hi, hxi⟩ := hx'
  obtain ⟨hlo, hhi⟩ := hsand i hi x hxi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Concrete tangent-envelope verification illustrating Figure 1(a): for `f(x) = x ^ 3` and
`δ = 1 / 10`, the tangent line `L(x) = (-3 / 4) ^ 3 - 1 / 10 + 3 * (-3 / 4) ^ 2 * (x + 3 / 4)` to
`x ^ 3 - 1 / 10` at `x₀ = -3 / 4` stays above `x ^ 3 - 1 / 10` on `[-1, 1]`, attains tangency at
`x₀`, and yields an exact `(1 / 10)`-absolute approximation of `x ^ 3` on `[-1, -9 / 20]`. -/
theorem cube_first_piece_tangent_witness :
    let f : ℝ → ℝ := fun x ↦ x ^ 3
    let L : ℝ → ℝ := fun x ↦ (-3 / 4 : ℝ) ^ 3 - 1 / 10 + 3 * (-3 / 4) ^ 2 * (x + 3 / 4)
    L (-3 / 4) = f (-3 / 4) - 1 / 10 ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, f x - 1 / 10 ≤ L x) ∧
      HasStrictAbsApproxOn f L (Set.Icc (-1 : ℝ) (-9 / 20)) (1 / 10) := by
  intro f L
  have hid : ∀ x : ℝ, L x - (f x - 1 / 10) = -(x + 3 / 4) ^ 2 * (x - 3 / 2) := fun x ↦ by
    dsimp only [f, L]; ring
  have hlow : ∀ x ∈ Set.Icc (-1 : ℝ) 1, f x - 1 / 10 ≤ L x := fun x hx ↦ by
    have hge : 0 ≤ -(x + 3 / 4) ^ 2 * (x - 3 / 2) := by
      have hsq : 0 ≤ (x + 3 / 4) ^ 2 := sq_nonneg _
      have hlin : x - 3 / 2 ≤ 0 := by linarith [hx.2]
      nlinarith
    linarith [hid x]
  refine ⟨by dsimp only [f, L]; ring, hlow, ?_⟩
  rw [hasStrictAbsApproxOn_iff]
  refine ⟨by norm_num, fun x hx ↦ ?_⟩
  have hge := hlow x ⟨hx.1, by linarith [hx.2]⟩
  have hub : -(x + 3 / 4) ^ 2 * (x - 3 / 2) ≤ 1 / 5 := by
    have h1 : (x + 3 / 4) ^ 2 ≤ (3 / 10 : ℝ) ^ 2 := by
      have ha : -(3 / 10 : ℝ) ≤ x + 3 / 4 := by linarith [hx.1]
      have hb : x + 3 / 4 ≤ 3 / 10 := by linarith [hx.2]
      nlinarith
    have h2 : 0 ≤ -(x - 3 / 2) := by linarith [hx.2]
    have h3 : -(x - 3 / 2) ≤ 5 / 2 := by linarith [hx.1]
    have hprod : (x + 3 / 4) ^ 2 * -(x - 3 / 2) ≤ (3 / 10 : ℝ) ^ 2 * (5 / 2) :=
      mul_le_mul h1 h3 h2 (by positivity)
    nlinarith
  have hle : L x ≤ f x + 1 / 10 := by linarith [hid x]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end PwlApproximation

/-! ### Direct and 2-level approximation procedures (Algorithm 1) -/

section Algorithms

/-- Arithmetic tolerance decomposition: `2 * (μ * (δ_f / 2)) + (1 - μ) * δ_f = δ_f`. -/
theorem directApprox_tolerance_eq (μ δf : ℝ) :
    2 * (μ * (δf / 2)) + (1 - μ) * δf = δf := by ring

section ProcedureGuarantees

variable {M : Type*} [Fintype M] [DecidableEq M]

namespace MixedIntLinearGame

/-- **Direct approximation procedure**: approximating `f p` within `μ * (δf / 2)` on
`G.strategySet p` and solving the approximated game to mixed `((1 - μ) * δf)`-Nash equilibrium
produces a mixed `δf`-Nash equilibrium of `G`. -/
theorem directApprox_isMixedEpsNashEquilibrium (G : MixedIntLinearGame M)
    {f fHat : ∀ p, (Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ) → ℝ}
    {g : M → (∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ) → ℝ} {δf μ : ℝ}
    {σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)}
    (hdecomp : ∀ p, ∀ x ∈ G.profileSet, G.payoff p x = f p (x p) + g p x)
    (happrox : ∀ p, HasStrictAbsApproxOn (f p) (fHat p) (G.strategySet p) (μ * (δf / 2)))
    (hu_meas : ∀ p, StronglyMeasurable (G.payoff p))
    (huHat_meas : ∀ p, StronglyMeasurable (fun x ↦ fHat p (x p) + g p x))
    (hbdd : ∀ p, ∃ C : ℝ, ∀ x ∈ G.profileSet, |fHat p (x p) + g p x| ≤ C)
    (heq : (G.withPayoff (fun p x ↦ fHat p (x p) + g p x)).IsMixedEpsNashEquilibrium
      ((1 - μ) * δf) σ) :
    G.IsMixedEpsNashEquilibrium δf σ := by
  have h := G.isMixedEpsNashEquilibrium_of_approx hdecomp happrox hu_meas huHat_meas hbdd heq
  rwa [directApprox_tolerance_eq] at h

/-- **Direct approximation combined with SGM solver-gap stopping**: when SGM on the
`μ * (δf / 2)`-approximated game terminates with `δgap`-optimal best responses `xBar` satisfying
`improvement ≤ (1 - μ) * δf - δgap` (e.g., `δgap = (1 - μ) * (4 * δf / 5)`), the returned
profile `σ` is a mixed `δf`-Nash equilibrium of `G`. -/
theorem directApprox_of_sgm_absGap (G : MixedIntLinearGame M)
    {f fHat : ∀ p, (Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ) → ℝ}
    {g : M → (∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ) → ℝ} {δf μ δgap : ℝ}
    {σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)}
    {xBar : ∀ p, Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ}
    (hdecomp : ∀ p, ∀ x ∈ G.profileSet, G.payoff p x = f p (x p) + g p x)
    (happrox : ∀ p, HasStrictAbsApproxOn (f p) (fHat p) (G.strategySet p) (μ * (δf / 2)))
    (hu_meas : ∀ p, StronglyMeasurable (G.payoff p))
    (huHat_meas : ∀ p, StronglyMeasurable (fun x ↦ fHat p (x p) + g p x))
    (hbdd : ∀ p, ∃ C : ℝ, ∀ x ∈ G.profileSet, |fHat p (x p) + g p x| ≤ C)
    (hmem : ∀ p, σ p ∈ G.mixedStrategySet p)
    (hxBar_gap : ∀ p, ∀ y ∈ G.strategySet p,
      (G.withPayoff (fun p x ↦ fHat p (x p) + g p x)).expectedPayoff p
          (Function.update σ p (diracProba y)) ≤
        (G.withPayoff (fun p x ↦ fHat p (x p) + g p x)).expectedPayoff p
          (Function.update σ p (diracProba (xBar p))) + δgap)
    (hstop : ∀ p,
      (G.withPayoff (fun p x ↦ fHat p (x p) + g p x)).expectedPayoff p
          (Function.update σ p (diracProba (xBar p))) -
        (G.withPayoff (fun p x ↦ fHat p (x p) + g p x)).expectedPayoff p σ ≤
        (1 - μ) * δf - δgap) :
    G.IsMixedEpsNashEquilibrium δf σ := by
  let Ghat := G.withPayoff (fun p x ↦ fHat p (x p) + g p x)
  have hbdd' : ∀ p, ∃ C : ℝ, ∀ x ∈ Ghat.profileSet, |Ghat.payoff p x| ≤ C := hbdd
  have heq : Ghat.IsMixedEpsNashEquilibrium ((1 - μ) * δf) σ :=
    Ghat.isMixedEpsNashEquilibrium_of_sgm_stopping hmem hxBar_gap hstop huHat_meas hbdd'
  exact G.directApprox_isMixedEpsNashEquilibrium hdecomp happrox hu_meas huHat_meas hbdd heq

/-- **Algorithm 1 (Stage 1 tolerance bound)**: solving the coarse `δ₀`-approximated game `Ghat₀`
to tolerance `(1 - μ) * δf` yields a `(2 * δ₀ + (1 - μ) * δf)`-mixed Nash equilibrium of `G`,
strictly coarser than `δf` whenever `μ * (δf / 2) < δ₀`. -/
theorem twoLevelApprox_stage1_guarantee (G : MixedIntLinearGame M)
    {f fHat₀ : ∀ p, (Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ) → ℝ}
    {g : M → (∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ) → ℝ} {δ₀ δf μ : ℝ}
    {σ₀ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)}
    (hδ₀ : μ * (δf / 2) < δ₀)
    (hdecomp : ∀ p, ∀ x ∈ G.profileSet, G.payoff p x = f p (x p) + g p x)
    (happrox₀ : ∀ p, HasStrictAbsApproxOn (f p) (fHat₀ p) (G.strategySet p) δ₀)
    (hu_meas : ∀ p, StronglyMeasurable (G.payoff p))
    (huHat₀_meas : ∀ p, StronglyMeasurable (fun x ↦ fHat₀ p (x p) + g p x))
    (hbdd₀ : ∀ p, ∃ C : ℝ, ∀ x ∈ G.profileSet, |fHat₀ p (x p) + g p x| ≤ C)
    (heq₀ : (G.withPayoff (fun p x ↦ fHat₀ p (x p) + g p x)).IsMixedEpsNashEquilibrium
      ((1 - μ) * δf) σ₀) :
    G.IsMixedEpsNashEquilibrium (2 * δ₀ + (1 - μ) * δf) σ₀ ∧
      δf < 2 * δ₀ + (1 - μ) * δf :=
  ⟨G.isMixedEpsNashEquilibrium_of_approx hdecomp happrox₀ hu_meas huHat₀_meas hbdd₀ heq₀,
    by linarith⟩

/-- **Algorithm 1 (2-level approximation output guarantee)**: regardless of the warm-start profile
`σ₀`, solving the refined `(μ * (δf / 2))`-approximated game `Ghat` to mixed
`((1 - μ) * δf)`-Nash equilibrium produces a mixed `δf`-Nash equilibrium `σ` of `G`. -/
theorem twoLevelApprox_isMixedEpsNashEquilibrium (G : MixedIntLinearGame M)
    {f fHat : ∀ p, (Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ) → ℝ}
    {g : M → (∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ) → ℝ} {δf μ : ℝ}
    {σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)}
    (hdecomp : ∀ p, ∀ x ∈ G.profileSet, G.payoff p x = f p (x p) + g p x)
    (happrox : ∀ p, HasStrictAbsApproxOn (f p) (fHat p) (G.strategySet p) (μ * (δf / 2)))
    (hu_meas : ∀ p, StronglyMeasurable (G.payoff p))
    (huHat_meas : ∀ p, StronglyMeasurable (fun x ↦ fHat p (x p) + g p x))
    (hbdd : ∀ p, ∃ C : ℝ, ∀ x ∈ G.profileSet, |fHat p (x p) + g p x| ≤ C)
    (heq : (G.withPayoff (fun p x ↦ fHat p (x p) + g p x)).IsMixedEpsNashEquilibrium
      ((1 - μ) * δf) σ) :
    G.IsMixedEpsNashEquilibrium δf σ :=
  G.directApprox_isMixedEpsNashEquilibrium hdecomp happrox hu_meas huHat_meas hbdd heq

end MixedIntLinearGame

namespace IntegerProgrammingGame

/-- **Direct approximation procedure** for an `IntegerProgrammingGame`. -/
theorem directApprox_isMixedEpsNashEquilibrium (G : IntegerProgrammingGame M)
    {f fHat : ∀ p, (Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ) → ℝ}
    {g : M → (∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ) → ℝ} {δf μ : ℝ}
    {σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)}
    (hdecomp : ∀ p, ∀ x ∈ G.profileSet, G.payoff p x = f p (x p) + g p x)
    (happrox : ∀ p, HasStrictAbsApproxOn (f p) (fHat p) (G.strategySet p) (μ * (δf / 2)))
    (hu_meas : ∀ p, StronglyMeasurable (G.payoff p))
    (huHat_meas : ∀ p, StronglyMeasurable (fun x ↦ fHat p (x p) + g p x))
    (hbdd : ∀ p, ∃ C : ℝ, ∀ x ∈ G.profileSet, |fHat p (x p) + g p x| ≤ C)
    (heq : (G.withPayoff (fun p x ↦ fHat p (x p) + g p x)).IsMixedEpsNashEquilibrium
      ((1 - μ) * δf) σ) :
    G.IsMixedEpsNashEquilibrium δf σ :=
  G.toMixedIntLinearGame.directApprox_isMixedEpsNashEquilibrium
    hdecomp happrox hu_meas huHat_meas hbdd heq

/-- **Algorithm 1 (2-level approximation output guarantee)** for an `IntegerProgrammingGame`. -/
theorem twoLevelApprox_isMixedEpsNashEquilibrium (G : IntegerProgrammingGame M)
    {f fHat : ∀ p, (Fin (G.nCont p) ⊕ Fin (G.nInt p) → ℝ) → ℝ}
    {g : M → (∀ q, Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ) → ℝ} {δf μ : ℝ}
    {σ : ∀ q, ProbabilityMeasure (Fin (G.nCont q) ⊕ Fin (G.nInt q) → ℝ)}
    (hdecomp : ∀ p, ∀ x ∈ G.profileSet, G.payoff p x = f p (x p) + g p x)
    (happrox : ∀ p, HasStrictAbsApproxOn (f p) (fHat p) (G.strategySet p) (μ * (δf / 2)))
    (hu_meas : ∀ p, StronglyMeasurable (G.payoff p))
    (huHat_meas : ∀ p, StronglyMeasurable (fun x ↦ fHat p (x p) + g p x))
    (hbdd : ∀ p, ∃ C : ℝ, ∀ x ∈ G.profileSet, |fHat p (x p) + g p x| ≤ C)
    (heq : (G.withPayoff (fun p x ↦ fHat p (x p) + g p x)).IsMixedEpsNashEquilibrium
      ((1 - μ) * δf) σ) :
    G.IsMixedEpsNashEquilibrium δf σ :=
  G.toMixedIntLinearGame.twoLevelApprox_isMixedEpsNashEquilibrium
    hdecomp happrox hu_meas huHat_meas hbdd heq

end IntegerProgrammingGame

/-- Numerical specialization of Stage 1 in Section 4.2 (`δ_f = 10⁻⁴`, `μ = 0.5`, `δ₀ = 0.05`):
the coarse-level equilibrium guarantee `2 * δ₀ + (1 - μ) * δf` exceeds `1000 * δ_f = 0.1`. -/
theorem twoLevelApprox_experimental_stage1_ratio :
    let δf : ℝ := 1e-4
    let μ : ℝ := 1 / 2
    let δ₀ : ℝ := 5 / 100
    μ * (δf / 2) < δ₀ ∧ 1000 * δf ≤ 2 * δ₀ + (1 - μ) * δf := by
  norm_num

end ProcedureGuarantees

end Algorithms

/-! ### Counterexample for unscaled SGM stopping tolerance and nonlinear IPG witness -/

section CounterexampleAndWitness

/-- Two-player continuous interval game on `[0, 1]` used to demonstrate that the unscaled
stopping threshold `δf - δgap` in `main.tex` line 418 can fail to yield a `δf`-equilibrium of `G`
even at the Appendix solver gap `δgap = (1 - μ) * (4 * δf / 5)`. -/
noncomputable abbrev unscaledGapGame : IntegerProgrammingGame (Fin 2) where
  nCont _ := 1; nInt _ := 0; nCons _ := 2
  A _ := Matrix.of fun i _ ↦ if i = 0 then -1 else 1
  b _ i := if i = 0 then 0 else 1
  payoff p x := if p = 0 then (27 / 50) * x 0 (Sum.inl 0) else x 0 (Sum.inl 0)

private lemma unscaledGapGame_mem_iff (p : Fin 2) {y : Fin 1 ⊕ Fin 0 → ℝ} :
    y ∈ unscaledGapGame.strategySet p ↔ 0 ≤ y (Sum.inl 0) ∧ y (Sum.inl 0) ≤ 1 := by
  rw [IntegerProgrammingGame.mem_strategySet_iff]
  refine ⟨fun ⟨hle, _⟩ ↦ ?_, fun ⟨h0, h1⟩ ↦ ⟨fun i ↦ ?_, fun j ↦ j.elim0⟩⟩
  · have hb0 : -y (Sum.inl 0) ≤ 0 := by
      simpa [unscaledGapGame, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hle 0
    have hb1 : y (Sum.inl 0) ≤ 1 := by
      simpa [unscaledGapGame, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hle 1
    exact ⟨by linarith, hb1⟩
  · fin_cases i <;> simp [unscaledGapGame, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] <;>
      linarith

/-- **Erratum counterexample for `main.tex` line 418**: with `δf = 1 / 2`, `μ = 1 / 2`, and the
Appendix solver gap `δgap = (1 - μ) * (4 * δf / 5) = 1 / 5`, the profile `σBad` (point mass at
`0`) has an exact feasible best response `xBar` on the `(μ * (δf / 2))`-approximated game `Ghat`
satisfying the strict unscaled stopping condition
`Ghat.expectedPayoff p (update σBad p (diracProba (xBar p))) - Ghat.expectedPayoff p σBad <`
`δf - δgap` for all `p` (as well as `Ghat.IsMixedEpsNashEquilibrium (δf - δgap) σBad`), yet
fails `unscaledGapGame.IsMixedEpsNashEquilibrium δf σBad` (`27 / 50 > 1 / 2`). -/
theorem sgm_unscaled_stopping_exceeds_target_counterexample :
    let δf : ℝ := 1 / 2
    let μ : ℝ := 1 / 2
    let δgap : ℝ := (1 - μ) * (4 * δf / 5)
    let f : Fin 2 → (Fin 1 ⊕ Fin 0 → ℝ) → ℝ := fun p y ↦
      if p = 0 then (27 / 50) * y (Sum.inl 0) else 0
    let fHat : Fin 2 → (Fin 1 ⊕ Fin 0 → ℝ) → ℝ := fun p y ↦
      if p = 0 then (29 / 100) * y (Sum.inl 0) + 1 / 8 else 0
    let g : Fin 2 → (Fin 2 → Fin 1 ⊕ Fin 0 → ℝ) → ℝ := fun p x ↦
      if p = 0 then 0 else x 0 (Sum.inl 0)
    let Ghat := unscaledGapGame.withPayoff (fun p x ↦ fHat p (x p) + g p x)
    let σBad : Fin 2 → ProbabilityMeasure (Fin 1 ⊕ Fin 0 → ℝ) :=
      fun _ ↦ diracProba (Sum.elim (fun _ ↦ (0 : ℝ)) Fin.elim0)
    let xBar : Fin 2 → Fin 1 ⊕ Fin 0 → ℝ := fun p ↦
      if p = 0 then Sum.elim (fun _ ↦ (1 : ℝ)) Fin.elim0
      else Sum.elim (fun _ ↦ (0 : ℝ)) Fin.elim0
    (∀ p, ∀ x ∈ unscaledGapGame.profileSet, unscaledGapGame.payoff p x = f p (x p) + g p x) ∧
      (∀ p, HasStrictAbsApproxOn (f p) (fHat p) (unscaledGapGame.strategySet p) (μ * (δf / 2))) ∧
      (∀ p, xBar p ∈ Ghat.strategySet p) ∧
      (∀ p, ∀ y ∈ Ghat.strategySet p,
        Ghat.expectedPayoff p (Function.update σBad p (diracProba y)) ≤
          Ghat.expectedPayoff p (Function.update σBad p (diracProba (xBar p)))) ∧
      (∀ p, Ghat.expectedPayoff p (Function.update σBad p (diracProba (xBar p))) -
        Ghat.expectedPayoff p σBad < δf - δgap) ∧
      Ghat.IsMixedEpsNashEquilibrium (δf - δgap) σBad ∧
      ¬ unscaledGapGame.IsMixedEpsNashEquilibrium δf σBad := by
  intro δf μ δgap f fHat g Ghat σBad xBar
  have hmeas_G : ∀ p, StronglyMeasurable (unscaledGapGame.payoff p) := fun p ↦ by
    have hcont : Continuous (unscaledGapGame.payoff p) := by
      dsimp only [unscaledGapGame]; split_ifs <;> fun_prop
    exact hcont.measurable.stronglyMeasurable
  have hbdd_G : ∀ p, ∃ C : ℝ, ∀ x ∈ unscaledGapGame.profileSet,
      |unscaledGapGame.payoff p x| ≤ C := fun p ↦ by
    refine ⟨1, fun x hx ↦ ?_⟩
    rw [IntegerProgrammingGame.mem_profileSet_iff] at hx
    obtain ⟨h0, h1⟩ := (unscaledGapGame_mem_iff 0).mp (hx 0)
    fin_cases p <;> dsimp [unscaledGapGame] <;> rw [abs_le] <;> constructor <;> linarith
  have hmeas_Ghat : ∀ p, StronglyMeasurable (Ghat.payoff p) := fun p ↦ by
    have hcont : Continuous (Ghat.payoff p) := by
      fin_cases p <;> dsimp [Ghat, fHat, g] <;> fun_prop
    exact hcont.measurable.stronglyMeasurable
  have hbdd_Ghat : ∀ p, ∃ C : ℝ, ∀ x ∈ Ghat.profileSet, |Ghat.payoff p x| ≤ C := fun p ↦ by
    refine ⟨2, fun x hx ↦ ?_⟩
    dsimp only [Ghat] at hx ⊢
    rw [IntegerProgrammingGame.profileSet_withPayoff, IntegerProgrammingGame.mem_profileSet_iff]
      at hx
    obtain ⟨h0, h1⟩ := (unscaledGapGame_mem_iff 0).mp (hx 0)
    fin_cases p <;> dsimp [fHat, g] <;> rw [abs_le] <;> constructor <;> linarith
  have hdecomp : ∀ p, ∀ x ∈ unscaledGapGame.profileSet,
      unscaledGapGame.payoff p x = f p (x p) + g p x := fun p x _ ↦ by
    fin_cases p <;> simp [f, g]
  have happrox : ∀ p,
      HasStrictAbsApproxOn (f p) (fHat p) (unscaledGapGame.strategySet p) (μ * (δf / 2)) := by
    intro p; rw [hasStrictAbsApproxOn_iff]; refine ⟨by norm_num [μ, δf], fun y hy ↦ ?_⟩
    fin_cases p
    · obtain ⟨h0, h1⟩ := (unscaledGapGame_mem_iff 0).mp hy
      dsimp [f, fHat, μ, δf]; rw [abs_le]; constructor <;> linarith
    · simp [f, fHat]; norm_num [μ, δf]
  have hx0_mem : ∀ p, Sum.elim (fun _ ↦ (0 : ℝ)) Fin.elim0 ∈ unscaledGapGame.strategySet p :=
    fun p ↦ (unscaledGapGame_mem_iff p).mpr ⟨le_rfl, zero_le_one⟩
  have hxBar_mem : ∀ p, xBar p ∈ Ghat.strategySet p := fun p ↦ by
    dsimp only [Ghat]
    rw [IntegerProgrammingGame.strategySet_withPayoff, unscaledGapGame_mem_iff]
    fin_cases p <;> simp [xBar]
  let x₀ : ∀ _q : Fin 2, Fin 1 ⊕ Fin 0 → ℝ :=
    fun _ ↦ Sum.elim (fun _ ↦ (0 : ℝ)) Fin.elim0
  have hupd : ∀ p (z : Fin 1 ⊕ Fin 0 → ℝ), Function.update σBad p (diracProba z) =
      fun q ↦ diracProba (Function.update x₀ p z q) := by
    intro p z; ext q; by_cases hqp : q = p <;> simp [σBad, x₀, hqp]
  have hxBar_br : ∀ p, ∀ y ∈ Ghat.strategySet p,
      Ghat.expectedPayoff p (Function.update σBad p (diracProba y)) ≤
        Ghat.expectedPayoff p (Function.update σBad p (diracProba (xBar p))) := by
    intro p y hy
    dsimp only [Ghat] at hy ⊢
    rw [IntegerProgrammingGame.strategySet_withPayoff] at hy
    obtain ⟨h0, h1⟩ := (unscaledGapGame_mem_iff p).mp hy
    rw [hupd p y, hupd p (xBar p), IntegerProgrammingGame.expectedPayoff_diracProba,
      IntegerProgrammingGame.expectedPayoff_diracProba]
    fin_cases p <;> dsimp [fHat, g, xBar, x₀] <;> simp
    linarith
  have hstrict_stop : ∀ p,
      Ghat.expectedPayoff p (Function.update σBad p (diracProba (xBar p))) -
        Ghat.expectedPayoff p σBad < δf - δgap := by
    intro p
    dsimp only [Ghat]
    rw [hupd p (xBar p), IntegerProgrammingGame.expectedPayoff_diracProba]
    change (unscaledGapGame.withPayoff (fun p x ↦ fHat p (x p) + g p x)).payoff p
        (Function.update x₀ p (xBar p)) -
      (unscaledGapGame.withPayoff (fun p x ↦ fHat p (x p) + g p x)).expectedPayoff p
        (fun q ↦ diracProba (x₀ q)) < δf - δgap
    rw [IntegerProgrammingGame.expectedPayoff_diracProba]
    fin_cases p <;> dsimp [fHat, g, xBar, x₀, δf, δgap, μ] <;> simp <;> norm_num
  have hσBad_mem : ∀ p, σBad p ∈ Ghat.mixedStrategySet p := fun p ↦ by
    dsimp only [Ghat, σBad]
    rw [IntegerProgrammingGame.mixedStrategySet_withPayoff,
      IntegerProgrammingGame.mixedStrategySet_def,
      MixedIntLinearGame.mixedStrategySet_def]
    exact ProbabilityMeasure.diracProba_mem_supportedOn_iff'.mpr (hx0_mem p)
  have heq_bad : Ghat.IsMixedEpsNashEquilibrium (δf - δgap) σBad :=
    (Ghat.toMixedIntLinearGame.isMixedEpsNashEquilibrium_iff_sgm_stopping
      hxBar_mem hxBar_br hmeas_Ghat hbdd_Ghat).mpr ⟨hσBad_mem, fun p ↦ (hstrict_stop p).le⟩
  have hnot : ¬ unscaledGapGame.IsMixedEpsNashEquilibrium δf σBad := by
    intro hbad
    rw [unscaledGapGame.isMixedEpsNashEquilibrium_diracProba_iff hmeas_G hbdd_G,
      GameTheory.isEpsNashEquilibriumOn_iff] at hbad
    let x1 : Fin 1 ⊕ Fin 0 → ℝ := Sum.elim (fun _ ↦ (1 : ℝ)) Fin.elim0
    have hx1_mem : x1 ∈ unscaledGapGame.strategySet 0 :=
      (unscaledGapGame_mem_iff 0).mpr ⟨zero_le_one, le_rfl⟩
    have hle := hbad.2 0 x1 hx1_mem
    simp [unscaledGapGame, x1, δf] at hle
    norm_num at hle
  exact ⟨hdecomp, happrox, hxBar_mem, hxBar_br, hstrict_stop, heq_bad, hnot⟩

/-- Concrete nonlinear mixed-integer IPG approximation witness combining `twoPlayerMixedIntGame`
with a cubic nonlinear univariate payoff term and an explicit PWL `δf / 4`-approximation
satisfying Proposition 1 and the direct / 2-level approximation tolerance guarantees. -/
theorem nonlinearPwlApproxWitness :
    let δf : ℝ := 1 / 2
    let μ : ℝ := 1 / 2
    let cube : (Fin 1 ⊕ Fin 1 → ℝ) → ℝ := fun y ↦ (y (Sum.inl 0)) ^ 3 / 27
    let f : ∀ _p : Fin 2, (Fin 1 ⊕ Fin 1 → ℝ) → ℝ := fun _ y ↦ cube y
    let fHat : ∀ _p : Fin 2, (Fin 1 ⊕ Fin 1 → ℝ) → ℝ := fun _ y ↦ y (Sum.inl 0) / 12
    let g : Fin 2 → (∀ _q, Fin 1 ⊕ Fin 1 → ℝ) → ℝ := twoPlayerMixedIntGame.payoff
    let G := twoPlayerMixedIntGame.withPayoff (fun p x ↦ f p (x p) + g p x)
    ∀ p, HasStrictAbsApproxOn (f p) (fHat p) (G.strategySet p) (μ * (δf / 2)) := by
  intro δf μ cube f fHat g G p
  dsimp only [G]
  rw [IntegerProgrammingGame.strategySet_withPayoff, hasStrictAbsApproxOn_iff]
  refine ⟨by norm_num [μ, δf], fun y hy ↦ ?_⟩
  rw [IntegerProgrammingGame.mem_strategySet_iff] at hy
  have hb0 : -y (Sum.inl 0) ≤ 0 := by
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hy.1 0
  have hb1 : y (Sum.inl 0) ≤ 3 / 2 := by
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hy.1 1
  have h0 : 0 ≤ y (Sum.inl 0) := by linarith
  have hc : y (Sum.inl 0) ^ 3 / 27 - y (Sum.inl 0) / 12 =
      y (Sum.inl 0) * (y (Sum.inl 0) - 3 / 2) * (y (Sum.inl 0) + 3 / 2) / 27 := by ring
  dsimp only [f, fHat, cube, μ, δf]
  rw [abs_le]
  constructor
  · have hquad : y (Sum.inl 0) * (3 / 2 - y (Sum.inl 0)) ≤ 9 / 16 := by
      nlinarith [sq_nonneg (y (Sum.inl 0) - 3 / 4)]
    have hub : y (Sum.inl 0) * (3 / 2 - y (Sum.inl 0)) * (y (Sum.inl 0) + 3 / 2) ≤
        (9 / 16) * 3 :=
      mul_le_mul hquad (by linarith) (by linarith) (by positivity)
    linarith [hc]
  · have hnonpos : y (Sum.inl 0) * (y (Sum.inl 0) - 3 / 2) * (y (Sum.inl 0) + 3 / 2) ≤ 0 := by
      have h1 : 0 ≤ y (Sum.inl 0) * (y (Sum.inl 0) + 3 / 2) := by positivity
      have h2 : y (Sum.inl 0) - 3 / 2 ≤ 0 := by linarith
      nlinarith
    linarith [hc]

end CounterexampleAndWitness

end Papers.arxiv_2402_04250
