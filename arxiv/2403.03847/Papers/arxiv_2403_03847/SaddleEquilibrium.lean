module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Andrea Simonetto, "Flexible Optimization for Cyber-Physical and Human Systems",
   arXiv:2403.03847 (v1), https://arxiv.org/abs/2403.03847. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03847.Formulation
public import PaperLib.Optimization.Performative.PrimalDualContraction

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.MeasureTheory.Constructions.Polish.GDelta

/-!
# Performative Saddle-Point Equilibria, Standing Regularity, and Deterministic Primal–Dual Map

Formalizes the decision-dependent stochastic saddle-point problem (`st.sp`), performative
saddle-point equilibria, standing regularity and sensitivity assumptions (`Assumption1`),
nonemptiness and compactness of the equilibrium set, uniqueness and quantitative approximation
bounds, and the deterministic primal–dual operator `\mathcal{G}(p; q)` with its contraction and
distribution-shift estimates from Section 2.3 and Appendix B of Andrea Simonetto, *Flexible
Optimization for Cyber-Physical and Human Systems*
(`main-arXiv.tex`, `arXiv:2403.03847v1`).

## Main declarations

- **Uncertainty carrier `↥(unitHyperbox n)`**:
  `Papers.arxiv_2403_03847.instNonemptyUnitHyperbox`,
  `Papers.arxiv_2403_03847.instCompactSpaceUnitHyperbox`,
  `Papers.arxiv_2403_03847.instPolishSpaceUnitHyperbox`,
  `Papers.arxiv_2403_03847.instStandardBorelSpaceUnitHyperbox`,
  `Papers.arxiv_2403_03847.measurable_edist_unitHyperbox`.
- **Decision-dependent saddle problem and equilibrium set**:
  `Papers.arxiv_2403_03847.expectedSaddlePayoff`,
  `Papers.arxiv_2403_03847.IsFlexibleSaddleEquilibrium`,
  `Papers.arxiv_2403_03847.projFlexDomain`,
  `Papers.arxiv_2403_03847.isEpsilonSensitive_comp_projFlexDomain`,
  `Papers.arxiv_2403_03847.nonempty_and_isCompact_equilibriumSet`.
- **Partial gradients, saddle gradient `ψ`, and `Assumption1`**:
  `Papers.arxiv_2403_03847.partialGradY`,
  `Papers.arxiv_2403_03847.partialGradLam`,
  `Papers.arxiv_2403_03847.stochSaddleGrad`,
  `Papers.arxiv_2403_03847.Assumption1`,
  `Papers.arxiv_2403_03847.Assumption1.L_nonneg`,
  `Papers.arxiv_2403_03847.Assumption1.eps_nonneg`,
  `Papers.arxiv_2403_03847.Assumption1.stochSaddleGrad_lip_p`,
  `Papers.arxiv_2403_03847.Assumption1.stochSaddleGrad_lip_z`,
  `Papers.arxiv_2403_03847.Assumption1.wasserstein_le`,
  `Papers.arxiv_2403_03847.Assumption1.integrable_phi`,
  `Papers.arxiv_2403_03847.Assumption1.integrable_partialGradY`,
  `Papers.arxiv_2403_03847.Assumption1.integrable_partialGradLam`,
  `Papers.arxiv_2403_03847.Assumption1.integrable_sq_partialGradY`,
  `Papers.arxiv_2403_03847.Assumption1.integrable_sq_partialGradLam`,
  `Papers.arxiv_2403_03847.Assumption1.integrable_stochSaddleGrad`,
  `Papers.arxiv_2403_03847.Assumption1.continuousOn_stochSaddleGrad`,
  `Papers.arxiv_2403_03847.Assumption1.hasFDerivAt_integral_y`,
  `Papers.arxiv_2403_03847.Assumption1.hasFDerivAt_integral_lam`,
  `Papers.arxiv_2403_03847.Assumption1.isStronglyMonotone_expectedSaddleGrad`,
  `Papers.arxiv_2403_03847.Assumption1.norm_expectedSaddleGrad_sub_le`,
  `Papers.arxiv_2403_03847.Assumption1.mu_le_L`.
- **Uniqueness, VI characterization, and approximation bound**:
  `Papers.arxiv_2403_03847.equilibrium_iff_vi`,
  `Papers.arxiv_2403_03847.existsUnique_equilibrium_of_assumption1`,
  `Papers.arxiv_2403_03847.norm_equilibrium_sub_reference_saddle_le`.
- **Deterministic primal–dual operator `\mathcal{G}(p; q)`**:
  `Papers.arxiv_2403_03847.detPrimalDualMap`,
  `Papers.arxiv_2403_03847.detPrimalDualMap_fst`,
  `Papers.arxiv_2403_03847.detPrimalDualMap_snd`,
  `Papers.arxiv_2403_03847.detPrimalDualMap_fixed_iff_equilibrium`,
  `Papers.arxiv_2403_03847.norm_detPrimalDualMap_sub_at_eqm_le`,
  `Papers.arxiv_2403_03847.norm_detPrimalDualMap_shift_le`.

## Source correspondence

Anchored to `main-arXiv.tex` (`arXiv:2403.03847v1`):
- Section 2.3 (`\label{st.sp}`, equilibrium equations and Wood–Dall'Anese existence/compactness):
  `expectedSaddlePayoff`, `IsFlexibleSaddleEquilibrium`, `nonempty_and_isCompact_equilibriumSet`.
- Section 2.3: `partialGradY`, `partialGradLam`, `stochSaddleGrad`, `Assumption1`,
  `Assumption1.hasFDerivAt_integral_y`, `Assumption1.hasFDerivAt_integral_lam`,
  `Assumption1.isStronglyMonotone_expectedSaddleGrad`, `Assumption1.mu_le_L`.
- Section 2.3 (equilibrium uniqueness under `ε * L / μ < 1` and reference approximation bound):
  `existsUnique_equilibrium_of_assumption1`, `norm_equilibrium_sub_reference_saddle_le`.
- Appendix B (`\label{pd-d}`, deterministic primal–dual operator `\mathcal{G}(p; q)`, fixed-point
  equivalence, contraction estimate, and Wasserstein shift bound): `detPrimalDualMap`,
  `detPrimalDualMap_fst`, `detPrimalDualMap_snd`, `detPrimalDualMap_fixed_iff_equilibrium`,
  `norm_detPrimalDualMap_sub_at_eqm_le`, `norm_detPrimalDualMap_shift_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2403_03847

/-! ### Uncertainty carrier `↥(unitHyperbox n)` -/

section UnitHyperboxSpace

/-- The subtype `↥(unitHyperbox n)` is nonempty, inhabited by `0`. -/
instance instNonemptyUnitHyperbox (n : ℕ) : Nonempty ↥(unitHyperbox n) :=
  ⟨⟨0, zero_mem_unitHyperbox n⟩⟩

/-- The subtype `↥(unitHyperbox n)` is a compact topological space. -/
instance instCompactSpaceUnitHyperbox (n : ℕ) : CompactSpace ↥(unitHyperbox n) :=
  isCompact_iff_compactSpace.mp (isCompact_unitHyperbox n)

/-- The subtype `↥(unitHyperbox n)` is a Polish space. -/
instance instPolishSpaceUnitHyperbox (n : ℕ) : PolishSpace ↥(unitHyperbox n) :=
  (isClosed_unitHyperbox n).polishSpace

/-- The subtype `↥(unitHyperbox n)` is a standard Borel space. -/
instance instStandardBorelSpaceUnitHyperbox (n : ℕ) : StandardBorelSpace ↥(unitHyperbox n) :=
  (isClosed_unitHyperbox n).isGδ.standardBorelSpace

/-- The extended metric `edist` on `↥(unitHyperbox n)` is jointly measurable. -/
theorem measurable_edist_unitHyperbox (n : ℕ) :
    Measurable fun zz : ↥(unitHyperbox n) × ↥(unitHyperbox n) ↦ edist zz.1 zz.2 :=
  measurable_edist

end UnitHyperboxSpace

/-! ### Decision-dependent saddle problem and equilibrium set -/

section SaddleEquilibriumSet

/-- Expected saddle-point payoff `Φ(y, λ) = ∫ z, φ y lam z ∂(D y)`. -/
noncomputable def expectedSaddlePayoff {n m : ℕ}
    (D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      Measure ↥(unitHyperbox n))
    (φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ)
    (y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ z, φ y lam z ∂(D y)

/-- Definitional unfolding of `expectedSaddlePayoff`. -/
theorem expectedSaddlePayoff_def {n m : ℕ}
    (D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      Measure ↥(unitHyperbox n))
    (φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ)
    (y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (lam : EuclideanSpace ℝ (Fin m)) :
    expectedSaddlePayoff D φ y lam = ∫ z, φ y lam z ∂(D y) := by rfl

/-- Evaluation lemma for `expectedSaddlePayoff`. -/
@[simp, grind =]
theorem expectedSaddlePayoff_apply {n m : ℕ}
    (D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      Measure ↥(unitHyperbox n))
    (φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ)
    (y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (lam : EuclideanSpace ℝ (Fin m)) :
    expectedSaddlePayoff D φ y lam = ∫ z, φ y lam z ∂(D y) := by rfl

/-- Performative saddle-point equilibrium on `(Yset, Mset)` for the flexible optimization saddle
problem, coinciding with `Performative.IsPerformativeSaddleEquilibrium`. -/
def IsFlexibleSaddleEquilibrium {n m : ℕ}
    (Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))))
    (Mset : Set (EuclideanSpace ℝ (Fin m)))
    (D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      Measure ↥(unitHyperbox n))
    (φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ)
    (yBar : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (lamBar : EuclideanSpace ℝ (Fin m)) : Prop :=
  Performative.IsPerformativeSaddleEquilibrium Yset Mset D φ yBar lamBar

/-- Definitional unfolding of `IsFlexibleSaddleEquilibrium`. -/
theorem isFlexibleSaddleEquilibrium_def {n m : ℕ}
    (Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))))
    (Mset : Set (EuclideanSpace ℝ (Fin m)))
    (D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      Measure ↥(unitHyperbox n))
    (φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ)
    (yBar : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (lamBar : EuclideanSpace ℝ (Fin m)) :
    IsFlexibleSaddleEquilibrium Yset Mset D φ yBar lamBar =
      Performative.IsPerformativeSaddleEquilibrium Yset Mset D φ yBar lamBar := by rfl

/-- Equivalence characterization of `IsFlexibleSaddleEquilibrium`. -/
@[simp, grind =]
theorem isFlexibleSaddleEquilibrium_iff {n m : ℕ}
    {Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))}
    {Mset : Set (EuclideanSpace ℝ (Fin m))}
    {D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      Measure ↥(unitHyperbox n)}
    {φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ}
    {yBar : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {lamBar : EuclideanSpace ℝ (Fin m)} :
    IsFlexibleSaddleEquilibrium Yset Mset D φ yBar lamBar ↔
      Performative.IsPerformativeSaddleEquilibrium Yset Mset D φ yBar lamBar := by rfl

/-- Hilbert projection onto the flexible decision domain `flexDomain n = ℝ^n × ℝ_+^n`. -/
noncomputable def projFlexDomain (n : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  GameTheory.hilbertProjection (flexDomain n) (nonempty_flexDomain n)
    (isClosed_flexDomain n).isComplete (convex_flexDomain n)

/-- Definitional unfolding of `projFlexDomain`. -/
theorem projFlexDomain_def (n : ℕ) :
    projFlexDomain n =
      GameTheory.hilbertProjection (flexDomain n) (nonempty_flexDomain n)
        (isClosed_flexDomain n).isComplete (convex_flexDomain n) := by rfl

/-- Evaluation of `projFlexDomain`. -/
@[simp, grind =]
theorem projFlexDomain_apply (n : ℕ)
    (y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    projFlexDomain n y =
      GameTheory.hilbertProjection (flexDomain n) (nonempty_flexDomain n)
        (isClosed_flexDomain n).isComplete (convex_flexDomain n) y := by rfl

/-- The image of `projFlexDomain n` lies in `flexDomain n`. -/
theorem projFlexDomain_mem (n : ℕ)
    (y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    projFlexDomain n y ∈ flexDomain n :=
  GameTheory.hilbertProjection_mem (flexDomain n) (nonempty_flexDomain n)
    (isClosed_flexDomain n).isComplete (convex_flexDomain n) y

/-- `projFlexDomain n` acts as the identity on `flexDomain n`. -/
theorem projFlexDomain_eq_self {n : ℕ}
    {y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hy : y ∈ flexDomain n) :
    projFlexDomain n y = y :=
  GameTheory.hilbertProjection_eq_self (nonempty_flexDomain n)
    (isClosed_flexDomain n).isComplete (convex_flexDomain n) hy

/-- `projFlexDomain n` is nonexpansive (`1`-Lipschitz). -/
theorem lipschitzWith_one_projFlexDomain (n : ℕ) :
    LipschitzWith 1 (projFlexDomain n) :=
  GameTheory.lipschitzWith_one_hilbertProjection (flexDomain n) (nonempty_flexDomain n)
    (isClosed_flexDomain n).isComplete (convex_flexDomain n)

/-- Norm nonexpansiveness of `projFlexDomain n`. -/
theorem norm_projFlexDomain_sub_le (n : ℕ)
    (y₁ y₂ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    ‖projFlexDomain n y₁ - projFlexDomain n y₂‖ ≤ ‖y₁ - y₂‖ := by
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
    (lipschitzWith_one_projFlexDomain n).dist_le_mul y₁ y₂

/-- Extending a distribution map `D` that is `ε`-Lipschitz in `W_1` on `flexDomain n` by
precomposition with `projFlexDomain n` yields a globally `ε`-sensitive map agreeing with `D` on
`flexDomain n`. -/
theorem isEpsilonSensitive_comp_projFlexDomain {n : ℕ}
    {D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      Measure ↥(unitHyperbox n)}
    {ε : ℝ} (hε : 0 ≤ ε)
    (hD : ∀ y ∈ flexDomain n, ∀ y' ∈ flexDomain n,
      TauCeti.wassersteinEDist 1 (D y) (D y') ≤ ENNReal.ofReal (ε * ‖y - y'‖)) :
    Performative.IsEpsilonSensitive (fun y ↦ D (projFlexDomain n y)) ε ∧
      ∀ y ∈ flexDomain n, D (projFlexDomain n y) = D y := by
  refine ⟨⟨hε, fun y y' ↦ ?_⟩, fun y hy ↦ congrArg D (projFlexDomain_eq_self hy)⟩
  calc
    TauCeti.wassersteinEDist 1 (D (projFlexDomain n y)) (D (projFlexDomain n y'))
        ≤ ENNReal.ofReal (ε * ‖projFlexDomain n y - projFlexDomain n y'‖) :=
      hD _ (projFlexDomain_mem n y) _ (projFlexDomain_mem n y')
    _ ≤ ENNReal.ofReal (ε * dist y y') := by
      rw [dist_eq_norm]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (norm_projFlexDomain_sub_le n y y') hε)

private lemma isPerformativeSaddleEquilibrium_congr_D {n m : ℕ}
    {Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))}
    {Mset : Set (EuclideanSpace ℝ (Fin m))}
    {D₁ D₂ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      Measure ↥(unitHyperbox n)}
    {φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ}
    {yBar : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {lamBar : EuclideanSpace ℝ (Fin m)}
    (hD : ∀ y ∈ Yset, D₁ y = D₂ y) :
    Performative.IsPerformativeSaddleEquilibrium Yset Mset D₁ φ yBar lamBar ↔
      Performative.IsPerformativeSaddleEquilibrium Yset Mset D₂ φ yBar lamBar := by
  rw [Performative.isPerformativeSaddleEquilibrium_iff,
    Performative.isPerformativeSaddleEquilibrium_iff]
  refine and_congr_right fun hy ↦ ?_
  rw [hD yBar hy]

/-- **Nonemptiness and compactness of the performative saddle-point equilibrium set**
(Wood–Dall'Anese Theorem 2.5 as cited in Section 2.3): on nonempty compact convex subsets
`Yset` and `Mset`, if `D` is `W₁`-continuous on `Yset` and `φ` is jointly continuous on
`Yset ×ˢ Mset ×ˢ Set.univ`, convex in `y` on `Yset`, and concave in `λ` on `Mset`, then the
equilibrium set is nonempty and compact. -/
theorem nonempty_and_isCompact_equilibriumSet {n m : ℕ}
    {Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))}
    {Mset : Set (EuclideanSpace ℝ (Fin m))}
    (hY_ne : Yset.Nonempty) (hY_comp : IsCompact Yset) (hY_conv : Convex ℝ Yset)
    (hM_ne : Mset.Nonempty) (hM_comp : IsCompact Mset) (hM_conv : Convex ℝ Mset)
    {D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      Measure ↥(unitHyperbox n)}
    [∀ y, IsProbabilityMeasure (D y)]
    (hD_cont : ∀ y₀ ∈ Yset, ∀ r > 0, ∃ δ > 0, ∀ y ∈ Yset, dist y y₀ < δ →
      TauCeti.wassersteinEDist 1 (D y) (D y₀) < ENNReal.ofReal r)
    {φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ}
    (hφ_cont : ContinuousOn (fun q :
      (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
        EuclideanSpace ℝ (Fin m) × ↥(unitHyperbox n) ↦ φ q.1 q.2.1 q.2.2)
      (Yset ×ˢ Mset ×ˢ Set.univ))
    (hconv : ∀ z : ↥(unitHyperbox n), ∀ lam ∈ Mset, ConvexOn ℝ Yset (fun y ↦ φ y lam z))
    (hconc : ∀ z : ↥(unitHyperbox n), ∀ y ∈ Yset, ConcaveOn ℝ Mset (fun lam ↦ φ y lam z)) :
    let Eset : Set (WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n))) × EuclideanSpace ℝ (Fin m))) :=
      {p | Performative.IsPerformativeSaddleEquilibrium Yset Mset D φ p.fst p.snd}
    Eset.Nonempty ∧ IsCompact Eset := by
  intro Eset
  have hslice : ∀ y ∈ Yset, ∀ lam ∈ Mset, Continuous (φ y lam) := fun y hy lam hlam ↦
    continuousOn_univ.mp (hφ_cont.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
      fun z _ ↦ ⟨hy, hlam, Set.mem_univ z⟩)
  have hint_φ : ∀ y₀ (y) (_ : y ∈ Yset) (lam) (_ : lam ∈ Mset), Integrable (φ y lam) (D y₀) :=
    fun _ y hy lam hlam ↦
      (hslice y hy lam hlam).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hφ_uncurry : ContinuousOn
      (Function.uncurry (fun q : (WithLp 2 (EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n))) × EuclideanSpace ℝ (Fin m) ↦ φ q.1 q.2))
      ((Yset ×ˢ Mset) ×ˢ Set.univ) :=
    hφ_cont.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)).continuousOn
      fun ⟨⟨_, _⟩, _⟩ ⟨⟨hy, hlam⟩, hz⟩ ↦ ⟨hy, hlam, hz⟩
  have hjoint : ContinuousOn
      (fun r : (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
        ((WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
          EuclideanSpace ℝ (Fin m)) ↦ ∫ z, φ r.2.1 r.2.2 z ∂(D r.1))
      (Yset ×ˢ (Yset ×ˢ Mset)) :=
    Performative.continuousOn_integral_of_wassersteinEDist_continuous hD_cont hφ_uncurry
  have hcont_int : ∀ y₀ ∈ Yset, ContinuousOn
      (fun q : (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
        EuclideanSpace ℝ (Fin m) ↦ ∫ z, φ q.1 q.2 z ∂(D y₀)) (Yset ×ˢ Mset) :=
    fun y₀ hy₀ ↦ hjoint.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hq ↦ ⟨hy₀, hq⟩
  have hconv_int : ∀ y₀ ∈ Yset, ∀ lam ∈ Mset,
      ConvexOn ℝ Yset (fun y ↦ ∫ z, φ y lam z ∂(D y₀)) := fun y₀ _ lam hlam ↦
    strongConvexOn_zero.mp (Performative.strongConvexOn_integral hY_conv
      (fun z ↦ strongConvexOn_zero.mpr (hconv z lam hlam))
      (fun y hy ↦ hint_φ y₀ y hy lam hlam))
  have hconc_int : ∀ y₀ ∈ Yset, ∀ y ∈ Yset,
      ConcaveOn ℝ Mset (fun lam ↦ ∫ z, φ y lam z ∂(D y₀)) := fun y₀ _ y hy ↦ by
    have hsc := Performative.strongConvexOn_integral hM_conv
      (fun z ↦ strongConvexOn_zero.mpr (hconc z y hy).neg)
      (fun lam hlam ↦ (hint_φ y₀ y hy lam hlam).neg)
    have hneg_conv : ConvexOn ℝ Mset (fun lam ↦ -(∫ z, φ y lam z ∂(D y₀))) := by
      have heq : (fun lam ↦ ∫ z, -φ y lam z ∂(D y₀)) = fun lam ↦ -(∫ z, φ y lam z ∂(D y₀)) :=
        funext fun lam ↦ MeasureTheory.integral_neg _
      rw [← heq]; exact strongConvexOn_zero.mp hsc
    have heq2 : (-fun lam ↦ -(∫ z, φ y lam z ∂(D y₀))) = fun lam ↦ ∫ z, φ y lam z ∂(D y₀) :=
      funext fun lam ↦ neg_neg _
    rw [← heq2]; exact hneg_conv.neg
  have hne : Eset.Nonempty := by
    obtain ⟨yBar, _, lamBar, _, hEq⟩ :=
      Performative.exists_isPerformativeSaddleEquilibrium_of_compact_convex
        hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv hD_cont hφ_cont hconv_int hconc_int
    exact ⟨WithLp.toLp 2 (yBar, lamBar), hEq⟩
  have hE_sub : Eset ⊆ Optimization.prodSetLp Yset Mset := fun p hp ↦ ⟨hp.1, hp.2.1⟩
  have hK_comp : IsCompact (Optimization.prodSetLp Yset Mset) :=
    Optimization.isCompact_prodSetLp hY_comp hM_comp
  have hE_eq : Eset = ⋂ u ∈ Yset, ⋂ v ∈ Mset,
      {p ∈ Optimization.prodSetLp Yset Mset |
        (∫ z, φ p.fst v z ∂(D p.fst)) ≤ (∫ z, φ u p.snd z ∂(D p.fst))} := by
    ext p
    simp only [Eset, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hp u hu v hv
      have hp_mem : p.fst ∈ Yset ∧ p.snd ∈ Mset := ⟨hp.1, hp.2.1⟩
      have hsaddle := (Performative.isPerformativeSaddleEquilibrium_iff_isSaddlePointOn
        hY_ne hY_comp hM_ne hM_comp
        (fun lam hlam ↦ (hcont_int p.fst hp_mem.1).comp
          (continuousOn_id.prodMk continuousOn_const) fun _ hy ↦ ⟨hy, hlam⟩)
        (hconv_int p.fst hp_mem.1)
        (fun y hy ↦ (hcont_int p.fst hp_mem.1).comp
          (continuousOn_const.prodMk continuousOn_id) fun _ hlam ↦ ⟨hy, hlam⟩)
        (hconc_int p.fst hp_mem.1)).mp hp
      exact ⟨hp_mem, hsaddle.2.2 u hu v hv⟩
    · intro hall
      have ⟨u₀, hu₀⟩ := hY_ne
      have ⟨v₀, hv₀⟩ := hM_ne
      have hp_mem : p.fst ∈ Yset ∧ p.snd ∈ Mset := (hall u₀ hu₀ v₀ hv₀).1
      exact (Performative.isPerformativeSaddleEquilibrium_iff_isSaddlePointOn
        hY_ne hY_comp hM_ne hM_comp
        (fun lam hlam ↦ (hcont_int p.fst hp_mem.1).comp
          (continuousOn_id.prodMk continuousOn_const) fun _ hy ↦ ⟨hy, hlam⟩)
        (hconv_int p.fst hp_mem.1)
        (fun y hy ↦ (hcont_int p.fst hp_mem.1).comp
          (continuousOn_const.prodMk continuousOn_id) fun _ hlam ↦ ⟨hy, hlam⟩)
        (hconc_int p.fst hp_mem.1)).mpr
        ⟨hp_mem.1, hp_mem.2, fun u hu v hv ↦ (hall u hu v hv).2⟩
  have hE_closed : IsClosed Eset := by
    rw [hE_eq]
    have hfst_cont : Continuous (fun p : WithLp 2
        ((WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
          EuclideanSpace ℝ (Fin m)) ↦ p.fst) :=
      (WithLp.fstL 2 ℝ _ _).continuous
    have hsnd_cont : Continuous (fun p : WithLp 2
        ((WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
          EuclideanSpace ℝ (Fin m)) ↦ p.snd) :=
      (WithLp.sndL 2 ℝ _ _).continuous
    refine isClosed_biInter fun u hu ↦ isClosed_biInter fun v hv ↦ ?_
    have h1 : ContinuousOn (fun p : WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n))) × EuclideanSpace ℝ (Fin m)) ↦
        ∫ z, φ p.fst v z ∂(D p.fst)) (Optimization.prodSetLp Yset Mset) :=
      hjoint.comp (hfst_cont.prodMk (hfst_cont.prodMk continuous_const)).continuousOn
        fun _ hp ↦ ⟨hp.1, hp.1, hv⟩
    have h2 : ContinuousOn (fun p : WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n))) × EuclideanSpace ℝ (Fin m)) ↦
        ∫ z, φ u p.snd z ∂(D p.fst)) (Optimization.prodSetLp Yset Mset) :=
      hjoint.comp (hfst_cont.prodMk (continuous_const.prodMk hsnd_cont)).continuousOn
        fun _ hp ↦ ⟨hp.1, hu, hp.2⟩
    have heq_img : {p ∈ Optimization.prodSetLp Yset Mset |
        (∫ z, φ p.fst v z ∂(D p.fst)) ≤ (∫ z, φ u p.snd z ∂(D p.fst))} =
        Subtype.val '' {p : ↥(Optimization.prodSetLp Yset Mset) |
          (∫ z, φ p.1.fst v z ∂(D p.1.fst)) ≤ (∫ z, φ u p.1.snd z ∂(D p.1.fst))} := by
      ext p; simp [and_comm]
    rw [heq_img]
    exact hK_comp.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _
      (isClosed_le h1.domRestrict h2.domRestrict)
  exact ⟨hne, hK_comp.of_isClosed_subset hE_closed hE_sub⟩

end SaddleEquilibriumSet

/-! ### Partial gradients, saddle gradient `ψ`, and standing regularity `Assumption1` -/

section PartialGradientsAndAssumption1

/-- Primal partial gradient `∇_y φ(y, λ, z)` extracted from `φ` via the Riesz representation of
the Fréchet derivative in `y`. -/
noncomputable def partialGradY {n m : ℕ}
    (φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ)
    (y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (lam : EuclideanSpace ℝ (Fin m)) (z : ↥(unitHyperbox n)) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fun y' ↦ φ y' lam z) y)

/-- Definitional unfolding of `partialGradY`. -/
theorem partialGradY_def {n m : ℕ}
    (φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ)
    (y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (lam : EuclideanSpace ℝ (Fin m)) (z : ↥(unitHyperbox n)) :
    partialGradY φ y lam z =
      (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fun y' ↦ φ y' lam z) y) := by rfl

/-- Identification of `partialGradY` from an explicit `HasFDerivAt` gradient witness. -/
theorem partialGradY_eq_of_hasFDerivAt {n m : ℕ}
    {φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ}
    {y v : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {lam : EuclideanSpace ℝ (Fin m)} {z : ↥(unitHyperbox n)}
    (hf : HasFDerivAt (fun y' ↦ φ y' lam z) (innerSL ℝ v) y) :
    partialGradY φ y lam z = v := by
  rw [partialGradY_def]
  have heq : fderiv ℝ (fun y' ↦ φ y' lam z) y = (InnerProductSpace.toDual ℝ _) v := by
    rw [hf.fderiv]; ext w; simp
  rw [heq, LinearIsometryEquiv.symm_apply_apply]

/-- A differentiable primal slice has Fréchet derivative given by `innerSL ℝ (partialGradY ...)`.
-/
theorem hasFDerivAt_of_differentiableAt_partialGradY {n m : ℕ}
    {φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ}
    {y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {lam : EuclideanSpace ℝ (Fin m)} {z : ↥(unitHyperbox n)}
    (hd : DifferentiableAt ℝ (fun y' ↦ φ y' lam z) y) :
    HasFDerivAt (fun y' ↦ φ y' lam z) (innerSL ℝ (partialGradY φ y lam z)) y := by
  have heq : innerSL ℝ (partialGradY φ y lam z) = fderiv ℝ (fun y' ↦ φ y' lam z) y := by
    rw [partialGradY_def]; ext w; simp [InnerProductSpace.toDual_symm_apply]
  rw [heq]; exact hd.hasFDerivAt

/-- Dual partial gradient `∇_λ φ(y, λ, z)` extracted from `φ` via the Riesz representation of the
Fréchet derivative in `λ`. -/
noncomputable def partialGradLam {n m : ℕ}
    (φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ)
    (y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (lam : EuclideanSpace ℝ (Fin m)) (z : ↥(unitHyperbox n)) :
    EuclideanSpace ℝ (Fin m) :=
  (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fun lam' ↦ φ y lam' z) lam)

/-- Definitional unfolding of `partialGradLam`. -/
theorem partialGradLam_def {n m : ℕ}
    (φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ)
    (y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (lam : EuclideanSpace ℝ (Fin m)) (z : ↥(unitHyperbox n)) :
    partialGradLam φ y lam z =
      (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fun lam' ↦ φ y lam' z) lam) := by rfl

/-- Identification of `partialGradLam` from an explicit `HasFDerivAt` gradient witness. -/
theorem partialGradLam_eq_of_hasFDerivAt {n m : ℕ}
    {φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ}
    {y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {lam w : EuclideanSpace ℝ (Fin m)} {z : ↥(unitHyperbox n)}
    (hf : HasFDerivAt (fun lam' ↦ φ y lam' z) (innerSL ℝ w) lam) :
    partialGradLam φ y lam z = w := by
  rw [partialGradLam_def]
  have heq : fderiv ℝ (fun lam' ↦ φ y lam' z) lam = (InnerProductSpace.toDual ℝ _) w := by
    rw [hf.fderiv]; ext u; simp
  rw [heq, LinearIsometryEquiv.symm_apply_apply]

/-- A differentiable dual slice has Fréchet derivative given by `innerSL ℝ (partialGradLam ...)`.
-/
theorem hasFDerivAt_of_differentiableAt_partialGradLam {n m : ℕ}
    {φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ}
    {y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {lam : EuclideanSpace ℝ (Fin m)} {z : ↥(unitHyperbox n)}
    (hd : DifferentiableAt ℝ (fun lam' ↦ φ y lam' z) lam) :
    HasFDerivAt (fun lam' ↦ φ y lam' z) (innerSL ℝ (partialGradLam φ y lam z)) lam := by
  have heq : innerSL ℝ (partialGradLam φ y lam z) = fderiv ℝ (fun lam' ↦ φ y lam' z) lam := by
    rw [partialGradLam_def]; ext u; simp [InnerProductSpace.toDual_symm_apply]
  rw [heq]; exact hd.hasFDerivAt

/-- Stochastic saddle gradient map `ψ(y, λ, z) = (∇_y φ(y, λ, z), -∇_λ φ(y, λ, z))`. -/
noncomputable def stochSaddleGrad {n m : ℕ}
    (φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ)
    (p : WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
      EuclideanSpace ℝ (Fin m)))
    (z : ↥(unitHyperbox n)) :
    WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
      EuclideanSpace ℝ (Fin m)) :=
  Optimization.saddleGradOp (fun y lam ↦ partialGradY φ y lam z)
    (fun y lam ↦ partialGradLam φ y lam z) p

/-- Definitional unfolding of `stochSaddleGrad`. -/
theorem stochSaddleGrad_def {n m : ℕ}
    (φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ)
    (p : WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
      EuclideanSpace ℝ (Fin m)))
    (z : ↥(unitHyperbox n)) :
    stochSaddleGrad φ p z =
      Optimization.saddleGradOp (fun y lam ↦ partialGradY φ y lam z)
        (fun y lam ↦ partialGradLam φ y lam z) p := by rfl

/-- First coordinate of `stochSaddleGrad φ p z`. -/
@[simp, grind =]
theorem stochSaddleGrad_fst {n m : ℕ}
    (φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ)
    (p : WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
      EuclideanSpace ℝ (Fin m)))
    (z : ↥(unitHyperbox n)) :
    (stochSaddleGrad φ p z).fst = partialGradY φ p.fst p.snd z := by rfl

/-- Second coordinate of `stochSaddleGrad φ p z`. -/
@[simp, grind =]
theorem stochSaddleGrad_snd {n m : ℕ}
    (φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ)
    (p : WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
      EuclideanSpace ℝ (Fin m)))
    (z : ↥(unitHyperbox n)) :
    (stochSaddleGrad φ p z).snd = -partialGradLam φ p.fst p.snd z := by rfl

/-- Squared norm decomposition of the difference of two stochastic saddle gradients. -/
theorem norm_stochSaddleGrad_sub_sq {n m : ℕ}
    (φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ)
    (p₁ p₂ : WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
      EuclideanSpace ℝ (Fin m)))
    (z₁ z₂ : ↥(unitHyperbox n)) :
    ‖stochSaddleGrad φ p₁ z₁ - stochSaddleGrad φ p₂ z₂‖ ^ 2 =
      ‖partialGradY φ p₁.fst p₁.snd z₁ - partialGradY φ p₂.fst p₂.snd z₂‖ ^ 2 +
        ‖partialGradLam φ p₁.fst p₁.snd z₁ - partialGradLam φ p₂.fst p₂.snd z₂‖ ^ 2 :=
  Optimization.norm_saddleGradOp_sub_sq _ _ _ _ p₁ p₂

/-- Standing regularity, strong convexity-concavity, gradient Lipschitzness, and Wasserstein-`1`
distribution sensitivity assumptions (`\label{as.1}` in Section 2.3): continuous differentiability
of `φ` uniformly in `z` is scoped to an open neighborhood `W` of
`flexDomain n ×ˢ Performative.nonnegOrthant m`. -/
def Assumption1 {n m : ℕ}
    (Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))))
    (Mset : Set (EuclideanSpace ℝ (Fin m)))
    (D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      Measure ↥(unitHyperbox n))
    (φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ)
    (μ L ε : ℝ) : Prop :=
  (∃ W : Set ((WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
        EuclideanSpace ℝ (Fin m)),
      IsOpen W ∧ flexDomain n ×ˢ Performative.nonnegOrthant m ⊆ W ∧
      ContinuousOn (fun q : ((WithLp 2 (EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n))) × EuclideanSpace ℝ (Fin m)) × ↥(unitHyperbox n) ↦
        φ q.1.1 q.1.2 q.2) (W ×ˢ Set.univ) ∧
      (∀ y lam, (y, lam) ∈ W → ∀ z : ↥(unitHyperbox n),
        DifferentiableAt ℝ (fun y' ↦ φ y' lam z) y ∧
          DifferentiableAt ℝ (fun lam' ↦ φ y lam' z) lam) ∧
      ContinuousOn (fun q : ((WithLp 2 (EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n))) × EuclideanSpace ℝ (Fin m)) × ↥(unitHyperbox n) ↦
        partialGradY φ q.1.1 q.1.2 q.2) (W ×ˢ Set.univ) ∧
      ContinuousOn (fun q : ((WithLp 2 (EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n))) × EuclideanSpace ℝ (Fin m)) × ↥(unitHyperbox n) ↦
        partialGradLam φ q.1.1 q.1.2 q.2) (W ×ˢ Set.univ)) ∧
    (∀ z : ↥(unitHyperbox n),
      (∀ lam ∈ Performative.nonnegOrthant m,
        StrongConvexOn (flexDomain n) μ (fun y ↦ φ y lam z)) ∧
      (∀ y ∈ flexDomain n,
        StrongConcaveOn (Performative.nonnegOrthant m) μ (fun lam ↦ φ y lam z))) ∧
    0 ≤ L ∧
    (∀ z : ↥(unitHyperbox n),
      ∀ p₁ ∈ Optimization.prodSetLp Yset Mset, ∀ p₂ ∈ Optimization.prodSetLp Yset Mset,
        ‖stochSaddleGrad φ p₁ z - stochSaddleGrad φ p₂ z‖ ≤ L * ‖p₁ - p₂‖) ∧
    (∀ p ∈ Optimization.prodSetLp Yset Mset, ∀ z₁ z₂ : ↥(unitHyperbox n),
      ‖stochSaddleGrad φ p z₁ - stochSaddleGrad φ p z₂‖ ≤ L * dist z₁ z₂) ∧
    0 ≤ ε ∧
    ∀ y ∈ flexDomain n, ∀ y' ∈ flexDomain n,
      TauCeti.wassersteinEDist 1 (D y) (D y') ≤ ENNReal.ofReal (ε * ‖y - y'‖)

/-- Definitional unfolding of `Assumption1`. -/
theorem assumption1_def {n m : ℕ}
    (Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))))
    (Mset : Set (EuclideanSpace ℝ (Fin m)))
    (D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      Measure ↥(unitHyperbox n))
    (φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ)
    (μ L ε : ℝ) :
    Assumption1 Yset Mset D φ μ L ε =
      ((∃ W : Set ((WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
            EuclideanSpace ℝ (Fin m)),
          IsOpen W ∧ flexDomain n ×ˢ Performative.nonnegOrthant m ⊆ W ∧
          ContinuousOn (fun q : ((WithLp 2 (EuclideanSpace ℝ (Fin n) ×
              EuclideanSpace ℝ (Fin n))) × EuclideanSpace ℝ (Fin m)) × ↥(unitHyperbox n) ↦
            φ q.1.1 q.1.2 q.2) (W ×ˢ Set.univ) ∧
          (∀ y lam, (y, lam) ∈ W → ∀ z : ↥(unitHyperbox n),
            DifferentiableAt ℝ (fun y' ↦ φ y' lam z) y ∧
              DifferentiableAt ℝ (fun lam' ↦ φ y lam' z) lam) ∧
          ContinuousOn (fun q : ((WithLp 2 (EuclideanSpace ℝ (Fin n) ×
              EuclideanSpace ℝ (Fin n))) × EuclideanSpace ℝ (Fin m)) × ↥(unitHyperbox n) ↦
            partialGradY φ q.1.1 q.1.2 q.2) (W ×ˢ Set.univ) ∧
          ContinuousOn (fun q : ((WithLp 2 (EuclideanSpace ℝ (Fin n) ×
              EuclideanSpace ℝ (Fin n))) × EuclideanSpace ℝ (Fin m)) × ↥(unitHyperbox n) ↦
            partialGradLam φ q.1.1 q.1.2 q.2) (W ×ˢ Set.univ)) ∧
        (∀ z : ↥(unitHyperbox n),
          (∀ lam ∈ Performative.nonnegOrthant m,
            StrongConvexOn (flexDomain n) μ (fun y ↦ φ y lam z)) ∧
          (∀ y ∈ flexDomain n,
            StrongConcaveOn (Performative.nonnegOrthant m) μ (fun lam ↦ φ y lam z))) ∧
        0 ≤ L ∧
        (∀ z : ↥(unitHyperbox n),
          ∀ p₁ ∈ Optimization.prodSetLp Yset Mset, ∀ p₂ ∈ Optimization.prodSetLp Yset Mset,
            ‖stochSaddleGrad φ p₁ z - stochSaddleGrad φ p₂ z‖ ≤ L * ‖p₁ - p₂‖) ∧
        (∀ p ∈ Optimization.prodSetLp Yset Mset, ∀ z₁ z₂ : ↥(unitHyperbox n),
          ‖stochSaddleGrad φ p z₁ - stochSaddleGrad φ p z₂‖ ≤ L * dist z₁ z₂) ∧
        0 ≤ ε ∧
        ∀ y ∈ flexDomain n, ∀ y' ∈ flexDomain n,
          TauCeti.wassersteinEDist 1 (D y) (D y') ≤ ENNReal.ofReal (ε * ‖y - y'‖)) := by rfl

/-- Equivalence characterization of `Assumption1`. -/
@[simp, grind =]
theorem assumption1_iff {n m : ℕ}
    {Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))}
    {Mset : Set (EuclideanSpace ℝ (Fin m))}
    {D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      Measure ↥(unitHyperbox n)}
    {φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ}
    {μ L ε : ℝ} :
    Assumption1 Yset Mset D φ μ L ε ↔
      (∃ W : Set ((WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
            EuclideanSpace ℝ (Fin m)),
          IsOpen W ∧ flexDomain n ×ˢ Performative.nonnegOrthant m ⊆ W ∧
          ContinuousOn (fun q : ((WithLp 2 (EuclideanSpace ℝ (Fin n) ×
              EuclideanSpace ℝ (Fin n))) × EuclideanSpace ℝ (Fin m)) × ↥(unitHyperbox n) ↦
            φ q.1.1 q.1.2 q.2) (W ×ˢ Set.univ) ∧
          (∀ y lam, (y, lam) ∈ W → ∀ z : ↥(unitHyperbox n),
            DifferentiableAt ℝ (fun y' ↦ φ y' lam z) y ∧
              DifferentiableAt ℝ (fun lam' ↦ φ y lam' z) lam) ∧
          ContinuousOn (fun q : ((WithLp 2 (EuclideanSpace ℝ (Fin n) ×
              EuclideanSpace ℝ (Fin n))) × EuclideanSpace ℝ (Fin m)) × ↥(unitHyperbox n) ↦
            partialGradY φ q.1.1 q.1.2 q.2) (W ×ˢ Set.univ) ∧
          ContinuousOn (fun q : ((WithLp 2 (EuclideanSpace ℝ (Fin n) ×
              EuclideanSpace ℝ (Fin n))) × EuclideanSpace ℝ (Fin m)) × ↥(unitHyperbox n) ↦
            partialGradLam φ q.1.1 q.1.2 q.2) (W ×ˢ Set.univ)) ∧
        (∀ z : ↥(unitHyperbox n),
          (∀ lam ∈ Performative.nonnegOrthant m,
            StrongConvexOn (flexDomain n) μ (fun y ↦ φ y lam z)) ∧
          (∀ y ∈ flexDomain n,
            StrongConcaveOn (Performative.nonnegOrthant m) μ (fun lam ↦ φ y lam z))) ∧
        0 ≤ L ∧
        (∀ z : ↥(unitHyperbox n),
          ∀ p₁ ∈ Optimization.prodSetLp Yset Mset, ∀ p₂ ∈ Optimization.prodSetLp Yset Mset,
            ‖stochSaddleGrad φ p₁ z - stochSaddleGrad φ p₂ z‖ ≤ L * ‖p₁ - p₂‖) ∧
        (∀ p ∈ Optimization.prodSetLp Yset Mset, ∀ z₁ z₂ : ↥(unitHyperbox n),
          ‖stochSaddleGrad φ p z₁ - stochSaddleGrad φ p z₂‖ ≤ L * dist z₁ z₂) ∧
        0 ≤ ε ∧
        ∀ y ∈ flexDomain n, ∀ y' ∈ flexDomain n,
          TauCeti.wassersteinEDist 1 (D y) (D y') ≤ ENNReal.ofReal (ε * ‖y - y'‖) := by rfl

section Assumption1Accessors

variable {n m : ℕ}
  {Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))}
  {Mset : Set (EuclideanSpace ℝ (Fin m))}
  {D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
    Measure ↥(unitHyperbox n)}
  {φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
    EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ}
  {μ L ε : ℝ}

/-- Nonnegativity of `L` from `Assumption1`. -/
theorem Assumption1.L_nonneg (hA : Assumption1 Yset Mset D φ μ L ε) : 0 ≤ L := hA.2.2.1

/-- Nonnegativity of `ε` from `Assumption1`. -/
theorem Assumption1.eps_nonneg (hA : Assumption1 Yset Mset D φ μ L ε) : 0 ≤ ε :=
  hA.2.2.2.2.2.1

/-- `L`-Lipschitzness of `stochSaddleGrad φ` in `p ∈ Optimization.prodSetLp Yset Mset`. -/
theorem Assumption1.stochSaddleGrad_lip_p (hA : Assumption1 Yset Mset D φ μ L ε) :
    ∀ z : ↥(unitHyperbox n),
      ∀ p₁ ∈ Optimization.prodSetLp Yset Mset, ∀ p₂ ∈ Optimization.prodSetLp Yset Mset,
        ‖stochSaddleGrad φ p₁ z - stochSaddleGrad φ p₂ z‖ ≤ L * ‖p₁ - p₂‖ :=
  hA.2.2.2.1

/-- `L`-Lipschitzness of `stochSaddleGrad φ` in `z : ↥(unitHyperbox n)`. -/
theorem Assumption1.stochSaddleGrad_lip_z (hA : Assumption1 Yset Mset D φ μ L ε) :
    ∀ p ∈ Optimization.prodSetLp Yset Mset, ∀ z₁ z₂ : ↥(unitHyperbox n),
      ‖stochSaddleGrad φ p z₁ - stochSaddleGrad φ p z₂‖ ≤ L * dist z₁ z₂ :=
  hA.2.2.2.2.1

/-- Wasserstein-`1` sensitivity of `D` on `flexDomain n` from `Assumption1`. -/
theorem Assumption1.wasserstein_le (hA : Assumption1 Yset Mset D φ μ L ε) :
    ∀ y ∈ flexDomain n, ∀ y' ∈ flexDomain n,
      TauCeti.wassersteinEDist 1 (D y) (D y') ≤ ENNReal.ofReal (ε * ‖y - y'‖) :=
  hA.2.2.2.2.2.2

/-- Under `Assumption1`, `z ↦ φ y lam z` is integrable against any finite measure on
`↥(unitHyperbox n)` whenever `y ∈ flexDomain n` and `lam ∈ Performative.nonnegOrthant m`. -/
theorem Assumption1.integrable_phi (hA : Assumption1 Yset Mset D φ μ L ε)
    (ν : Measure ↥(unitHyperbox n)) [IsFiniteMeasure ν]
    (y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (lam : EuclideanSpace ℝ (Fin m))
    (hy : y ∈ flexDomain n) (hlam : lam ∈ Performative.nonnegOrthant m) :
    Integrable (φ y lam) ν := by
  obtain ⟨_, _, hW, hφ_c, _, _, _⟩ := hA.1
  have hc : Continuous (φ y lam) := continuousOn_univ.mp <|
    hφ_c.comp ((continuous_const (y := (y, lam))).prodMk continuous_id).continuousOn
      fun z _ ↦ ⟨hW ⟨hy, hlam⟩, Set.mem_univ z⟩
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Under `Assumption1`, `z ↦ partialGradY φ y lam z` is Bochner integrable against any finite
measure on `↥(unitHyperbox n)` whenever `y ∈ flexDomain n` and `lam ∈ Performative.nonnegOrthant m`.
-/
theorem Assumption1.integrable_partialGradY (hA : Assumption1 Yset Mset D φ μ L ε)
    (ν : Measure ↥(unitHyperbox n)) [IsFiniteMeasure ν]
    (y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (lam : EuclideanSpace ℝ (Fin m))
    (hy : y ∈ flexDomain n) (hlam : lam ∈ Performative.nonnegOrthant m) :
    Integrable (partialGradY φ y lam) ν := by
  obtain ⟨_, _, hW, _, _, hgy_c, _⟩ := hA.1
  have hc : Continuous (partialGradY φ y lam) := continuousOn_univ.mp <|
    hgy_c.comp ((continuous_const (y := (y, lam))).prodMk continuous_id).continuousOn
      fun z _ ↦ ⟨hW ⟨hy, hlam⟩, Set.mem_univ z⟩
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Under `Assumption1`, `z ↦ partialGradLam φ y lam z` is Bochner integrable against any finite
measure on `↥(unitHyperbox n)` whenever `y ∈ flexDomain n` and `lam ∈ Performative.nonnegOrthant m`.
-/
theorem Assumption1.integrable_partialGradLam (hA : Assumption1 Yset Mset D φ μ L ε)
    (ν : Measure ↥(unitHyperbox n)) [IsFiniteMeasure ν]
    (y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (lam : EuclideanSpace ℝ (Fin m))
    (hy : y ∈ flexDomain n) (hlam : lam ∈ Performative.nonnegOrthant m) :
    Integrable (partialGradLam φ y lam) ν := by
  obtain ⟨_, _, hW, _, _, _, hglam_c⟩ := hA.1
  have hc : Continuous (partialGradLam φ y lam) := continuousOn_univ.mp <|
    hglam_c.comp ((continuous_const (y := (y, lam))).prodMk continuous_id).continuousOn
      fun z _ ↦ ⟨hW ⟨hy, hlam⟩, Set.mem_univ z⟩
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Under `Assumption1`, `z ↦ ‖partialGradY φ y lam z‖ ^ 2` is integrable against any finite
measure on `↥(unitHyperbox n)` whenever `y ∈ flexDomain n` and `lam ∈ Performative.nonnegOrthant m`.
-/
theorem Assumption1.integrable_sq_partialGradY (hA : Assumption1 Yset Mset D φ μ L ε)
    (ν : Measure ↥(unitHyperbox n)) [IsFiniteMeasure ν]
    (y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (lam : EuclideanSpace ℝ (Fin m))
    (hy : y ∈ flexDomain n) (hlam : lam ∈ Performative.nonnegOrthant m) :
    Integrable (fun z ↦ ‖partialGradY φ y lam z‖ ^ 2) ν := by
  obtain ⟨_, _, hW, _, _, hgy_c, _⟩ := hA.1
  have hc : Continuous (partialGradY φ y lam) := continuousOn_univ.mp <|
    hgy_c.comp ((continuous_const (y := (y, lam))).prodMk continuous_id).continuousOn
      fun z _ ↦ ⟨hW ⟨hy, hlam⟩, Set.mem_univ z⟩
  exact (hc.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Under `Assumption1`, `z ↦ ‖partialGradLam φ y lam z‖ ^ 2` is integrable against any finite
measure on `↥(unitHyperbox n)` whenever `y ∈ flexDomain n` and `lam ∈ Performative.nonnegOrthant m`.
-/
theorem Assumption1.integrable_sq_partialGradLam (hA : Assumption1 Yset Mset D φ μ L ε)
    (ν : Measure ↥(unitHyperbox n)) [IsFiniteMeasure ν]
    (y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (lam : EuclideanSpace ℝ (Fin m))
    (hy : y ∈ flexDomain n) (hlam : lam ∈ Performative.nonnegOrthant m) :
    Integrable (fun z ↦ ‖partialGradLam φ y lam z‖ ^ 2) ν := by
  obtain ⟨_, _, hW, _, _, _, hglam_c⟩ := hA.1
  have hc : Continuous (partialGradLam φ y lam) := continuousOn_univ.mp <|
    hglam_c.comp ((continuous_const (y := (y, lam))).prodMk continuous_id).continuousOn
      fun z _ ↦ ⟨hW ⟨hy, hlam⟩, Set.mem_univ z⟩
  exact (hc.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Under `Assumption1`, `z ↦ stochSaddleGrad φ p z` is Bochner integrable against any finite
measure on `↥(unitHyperbox n)` whenever `p.fst ∈ flexDomain n` and
`p.snd ∈ Performative.nonnegOrthant m`. -/
theorem Assumption1.integrable_stochSaddleGrad (hA : Assumption1 Yset Mset D φ μ L ε)
    (ν : Measure ↥(unitHyperbox n)) [IsFiniteMeasure ν]
    (p : WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
      EuclideanSpace ℝ (Fin m)))
    (hp₁ : p.fst ∈ flexDomain n) (hp₂ : p.snd ∈ Performative.nonnegOrthant m) :
    Integrable (stochSaddleGrad φ p) ν :=
  Performative.integrable_toLp_prod (hA.integrable_partialGradY ν p.fst p.snd hp₁ hp₂)
    (hA.integrable_partialGradLam ν p.fst p.snd hp₁ hp₂).neg

/-- Under `Assumption1` on `Yset ⊆ flexDomain n` and `Mset ⊆ Performative.nonnegOrthant m`,
`stochSaddleGrad φ` is jointly continuous on `Optimization.prodSetLp Yset Mset ×ˢ Set.univ`. -/
theorem Assumption1.continuousOn_stochSaddleGrad (hA : Assumption1 Yset Mset D φ μ L ε)
    (hY_sub : Yset ⊆ flexDomain n) (hM_sub : Mset ⊆ Performative.nonnegOrthant m) :
    ContinuousOn (fun qz : WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n))) × EuclideanSpace ℝ (Fin m)) × ↥(unitHyperbox n) ↦
      stochSaddleGrad φ qz.1 qz.2) (Optimization.prodSetLp Yset Mset ×ˢ Set.univ) := by
  obtain ⟨W, _, hW, _, _, hgy_c, hglam_c⟩ := hA.1
  have hmap : Continuous (fun qz : WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n))) × EuclideanSpace ℝ (Fin m)) × ↥(unitHyperbox n) ↦
      ((qz.1.fst, qz.1.snd), qz.2)) :=
    (((WithLp.fstL 2 ℝ _ _).continuous.comp continuous_fst).prodMk
      ((WithLp.sndL 2 ℝ _ _).continuous.comp continuous_fst)).prodMk continuous_snd
  have hmapsTo : MapsTo (fun qz : WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n))) × EuclideanSpace ℝ (Fin m)) × ↥(unitHyperbox n) ↦
      ((qz.1.fst, qz.1.snd), qz.2))
      (Optimization.prodSetLp Yset Mset ×ˢ Set.univ) (W ×ˢ Set.univ) :=
    fun _ ⟨hp, _⟩ ↦ ⟨hW ⟨hY_sub hp.1, hM_sub hp.2⟩, Set.mem_univ _⟩
  rw [show (fun qz : WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n))) × EuclideanSpace ℝ (Fin m)) × ↥(unitHyperbox n) ↦
      stochSaddleGrad φ qz.1 qz.2) = fun qz ↦ WithLp.toLp 2
      (partialGradY φ qz.1.fst qz.1.snd qz.2, -partialGradLam φ qz.1.fst qz.1.snd qz.2) from
      funext fun qz ↦ by rw [stochSaddleGrad_def, Optimization.saddleGradOp_apply]; rfl]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp_continuousOn
    ((hgy_c.comp hmap.continuousOn hmapsTo).prodMk (hglam_c.comp hmap.continuousOn hmapsTo).neg)

end Assumption1Accessors

private lemma hasFDerivAt_integral_of_continuous_grad {E Z : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {ν : Measure Z} [IsFiniteMeasure ν] {F : E → Z → ℝ} {u : Set E} {x₀ : E}
    (hu : IsOpen u) (hx₀ : x₀ ∈ u)
    (hcont : ContinuousOn (Function.uncurry F) (u ×ˢ Set.univ))
    (hdiff : ∀ x ∈ u, ∀ z, DifferentiableAt ℝ (fun x' ↦ F x' z) x)
    (hgrad_cont : ContinuousOn (fun p : E × Z ↦
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun x' ↦ F x' p.2) p.1)) (u ×ˢ Set.univ)) :
    HasFDerivAt (fun x ↦ ∫ z, F x z ∂ν)
      (innerSL ℝ (∫ z, (InnerProductSpace.toDual ℝ E).symm
        (fderiv ℝ (fun x' ↦ F x' z) x₀) ∂ν)) x₀ := by
  have hfderiv_cont : ContinuousOn (fun p : E × Z ↦ fderiv ℝ (fun x' ↦ F x' p.2) p.1)
      (u ×ˢ Set.univ) := by
    have hcomp := (InnerProductSpace.toDual ℝ E).continuous.comp_continuousOn hgrad_cont
    refine hcomp.congr fun p _ ↦ ?_
    simp
  have hparam := hasFDerivAt_integral_of_continuousOn_fderiv (μ := ν) (𝕜 := ℝ)
    (F := F) (x₀ := x₀) (u := u) (k := Set.univ) (s := Set.univ) (hu.mem_nhds hx₀)
    isCompact_univ MeasurableSet.univ (measure_ne_top ν Set.univ) (Subset.refl _)
    hcont (fun z _ x hx ↦ (hdiff x hx z).differentiableWithinAt) hfderiv_cont
  simp only [Measure.restrict_univ] at hparam
  have heq : (∫ z, fderiv ℝ (fun x' ↦ F x' z) x₀ ∂ν) =
      innerSL ℝ (∫ z, (InnerProductSpace.toDual ℝ E).symm
        (fderiv ℝ (fun x' ↦ F x' z) x₀) ∂ν) := by
    have hcomm := (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.integral_comp_comm
      (μ := ν) (fun z ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun x' ↦ F x' z) x₀))
    simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.apply_symm_apply] at hcomm
    rw [hcomm]; ext w; simp
  rwa [heq] at hparam

/-- Under `Assumption1`, differentiating `y' ↦ ∫ z, φ y' lam z ∂ν` commutes with integration
against any finite measure `ν` on `↥(unitHyperbox n)` when `y ∈ flexDomain n` and
`lam ∈ Performative.nonnegOrthant m`. -/
theorem Assumption1.hasFDerivAt_integral_y {n m : ℕ}
    {Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))}
    {Mset : Set (EuclideanSpace ℝ (Fin m))}
    {D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      Measure ↥(unitHyperbox n)}
    {φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ}
    {μ L ε : ℝ} (hA : Assumption1 Yset Mset D φ μ L ε)
    (ν : Measure ↥(unitHyperbox n)) [IsFiniteMeasure ν]
    (y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (lam : EuclideanSpace ℝ (Fin m))
    (hy : y ∈ flexDomain n) (hlam : lam ∈ Performative.nonnegOrthant m) :
    HasFDerivAt (fun y' ↦ ∫ z, φ y' lam z ∂ν)
      (innerSL ℝ (∫ z, partialGradY φ y lam z ∂ν)) y := by
  obtain ⟨W, hW_open, hW_sub, hφ_c, hdiff, hgy_c, _⟩ := hA.1
  let u := (fun y' ↦ (y', lam)) ⁻¹' W
  have hu : IsOpen u := hW_open.preimage (continuous_id.prodMk continuous_const)
  have hmap : Continuous (fun q : (WithLp 2 (EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n))) × ↥(unitHyperbox n) ↦ ((q.1, lam), q.2)) :=
    (continuous_fst.prodMk continuous_const).prodMk continuous_snd
  exact hasFDerivAt_integral_of_continuous_grad hu (hW_sub ⟨hy, hlam⟩)
    (F := fun y' z ↦ φ y' lam z)
    (hφ_c.comp hmap.continuousOn fun _ ⟨hy', _⟩ ↦ ⟨hy', Set.mem_univ _⟩)
    (fun y' hy' z ↦ (hdiff y' lam hy' z).1)
    (hgy_c.comp hmap.continuousOn fun _ ⟨hy', _⟩ ↦ ⟨hy', Set.mem_univ _⟩)

/-- Under `Assumption1`, differentiating `lam' ↦ ∫ z, φ y lam' z ∂ν` commutes with integration
against any finite measure `ν` on `↥(unitHyperbox n)` when `y ∈ flexDomain n` and
`lam ∈ Performative.nonnegOrthant m`. -/
theorem Assumption1.hasFDerivAt_integral_lam {n m : ℕ}
    {Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))}
    {Mset : Set (EuclideanSpace ℝ (Fin m))}
    {D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      Measure ↥(unitHyperbox n)}
    {φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ}
    {μ L ε : ℝ} (hA : Assumption1 Yset Mset D φ μ L ε)
    (ν : Measure ↥(unitHyperbox n)) [IsFiniteMeasure ν]
    (y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (lam : EuclideanSpace ℝ (Fin m))
    (hy : y ∈ flexDomain n) (hlam : lam ∈ Performative.nonnegOrthant m) :
    HasFDerivAt (fun lam' ↦ ∫ z, φ y lam' z ∂ν)
      (innerSL ℝ (∫ z, partialGradLam φ y lam z ∂ν)) lam := by
  obtain ⟨W, hW_open, hW_sub, hφ_c, hdiff, _, hglam_c⟩ := hA.1
  let v := (fun lam' ↦ (y, lam')) ⁻¹' W
  have hv : IsOpen v := hW_open.preimage (continuous_const.prodMk continuous_id)
  have hmap : Continuous (fun q : EuclideanSpace ℝ (Fin m) × ↥(unitHyperbox n) ↦
      ((y, q.1), q.2)) :=
    (continuous_const.prodMk continuous_fst).prodMk continuous_snd
  exact hasFDerivAt_integral_of_continuous_grad hv (hW_sub ⟨hy, hlam⟩)
    (F := fun lam' z ↦ φ y lam' z)
    (hφ_c.comp hmap.continuousOn fun _ ⟨hlam', _⟩ ↦ ⟨hlam', Set.mem_univ _⟩)
    (fun lam' hlam' z ↦ (hdiff y lam' hlam' z).2)
    (hglam_c.comp hmap.continuousOn fun _ ⟨hlam', _⟩ ↦ ⟨hlam', Set.mem_univ _⟩)

private lemma strongConvexOn_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t : Set E} {μ : ℝ} {f : E → ℝ} (hst : s ⊆ t) (hs : Convex ℝ s)
    (hf : StrongConvexOn t μ f) : StrongConvexOn s μ f :=
  ⟨hs, fun _ hx _ hy _ _ ha hb hab ↦ hf.2 (hst hx) (hst hy) ha hb hab⟩

private lemma strongConcaveOn_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t : Set E} {μ : ℝ} {f : E → ℝ} (hst : s ⊆ t) (hs : Convex ℝ s)
    (hf : StrongConcaveOn t μ f) : StrongConcaveOn s μ f :=
  ⟨hs, fun _ hx _ hy _ _ ha hb hab ↦ hf.2 (hst hx) (hst hy) ha hb hab⟩

/-- Under `Assumption1`, for any probability measure `ν` on `↥(unitHyperbox n)`, the expected
saddle gradient `p ↦ ∫ z, stochSaddleGrad φ p z ∂ν` is `μ`-strongly monotone on
`Optimization.prodSetLp Yset Mset`. -/
theorem Assumption1.isStronglyMonotone_expectedSaddleGrad {n m : ℕ}
    {Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))}
    {Mset : Set (EuclideanSpace ℝ (Fin m))}
    (hY_sub : Yset ⊆ flexDomain n) (hY_conv : Convex ℝ Yset)
    (hM_sub : Mset ⊆ Performative.nonnegOrthant m) (hM_conv : Convex ℝ Mset)
    {D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      Measure ↥(unitHyperbox n)}
    {φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ}
    {μ L ε : ℝ} (hA : Assumption1 Yset Mset D φ μ L ε)
    (ν : Measure ↥(unitHyperbox n)) [IsProbabilityMeasure ν] :
    GameTheory.IsStronglyMonotoneOperatorOn (Optimization.prodSetLp Yset Mset) μ
      (fun p ↦ ∫ z, stochSaddleGrad φ p z ∂ν) := by
  obtain ⟨_, _, hW_sub, _, hdiff, _, _⟩ := hA.1
  have hpt : ∀ z : ↥(unitHyperbox n),
      GameTheory.IsStronglyMonotoneOperatorOn (Optimization.prodSetLp Yset Mset) μ
        (fun p ↦ stochSaddleGrad φ p z) := fun z ↦
    Performative.isStronglyMonotoneOperatorOn_saddleGradOp
      (fun lam hlam ↦ strongConvexOn_subset hY_sub hY_conv ((hA.2.1 z).1 lam (hM_sub hlam)))
      (fun y hy ↦ strongConcaveOn_subset hM_sub hM_conv ((hA.2.1 z).2 y (hY_sub hy)))
      (fun y hy lam hlam ↦ hasFDerivAt_of_differentiableAt_partialGradY
        (hdiff y lam (hW_sub ⟨hY_sub hy, hM_sub hlam⟩) z).1)
      (fun y hy lam hlam ↦ hasFDerivAt_of_differentiableAt_partialGradLam
        (hdiff y lam (hW_sub ⟨hY_sub hy, hM_sub hlam⟩) z).2)
  exact Performative.isStronglyMonotoneOperatorOn_integral hpt
    (fun p hp ↦ hA.integrable_stochSaddleGrad ν p (hY_sub hp.1) (hM_sub hp.2))

/-- Under `Assumption1`, for any probability measure `ν` on `↥(unitHyperbox n)`, the expected
saddle gradient `p ↦ ∫ z, stochSaddleGrad φ p z ∂ν` is `L`-Lipschitz on
`Optimization.prodSetLp Yset Mset` whenever `Yset ⊆ flexDomain n` and
`Mset ⊆ Performative.nonnegOrthant m`. -/
theorem Assumption1.norm_expectedSaddleGrad_sub_le {n m : ℕ}
    {Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))}
    {Mset : Set (EuclideanSpace ℝ (Fin m))}
    (hY_sub : Yset ⊆ flexDomain n) (hM_sub : Mset ⊆ Performative.nonnegOrthant m)
    {D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      Measure ↥(unitHyperbox n)}
    {φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ}
    {μ L ε : ℝ} (hA : Assumption1 Yset Mset D φ μ L ε)
    (ν : Measure ↥(unitHyperbox n)) [IsProbabilityMeasure ν]
    {p₁ p₂ : WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
      EuclideanSpace ℝ (Fin m))}
    (hp₁ : p₁ ∈ Optimization.prodSetLp Yset Mset)
    (hp₂ : p₂ ∈ Optimization.prodSetLp Yset Mset) :
    ‖(∫ z, stochSaddleGrad φ p₁ z ∂ν) - (∫ z, stochSaddleGrad φ p₂ z ∂ν)‖ ≤ L * ‖p₁ - p₂‖ :=
  (Performative.norm_integral_saddleGradOp_sub_le_of_pointwise
    (fun z ↦ hA.stochSaddleGrad_lip_p z p₁ hp₁ p₂ hp₂)
    (hA.integrable_partialGradY ν p₁.fst p₁.snd (hY_sub hp₁.1) (hM_sub hp₁.2))
    (hA.integrable_partialGradLam ν p₁.fst p₁.snd (hY_sub hp₁.1) (hM_sub hp₁.2))
    (hA.integrable_partialGradY ν p₂.fst p₂.snd (hY_sub hp₂.1) (hM_sub hp₂.2))
    (hA.integrable_partialGradLam ν p₂.fst p₂.snd (hY_sub hp₂.1) (hM_sub hp₂.2))).1

/-- Under `Assumption1` on convex domains `Yset ⊆ flexDomain n` and
`Mset ⊆ Performative.nonnegOrthant m`, if `Optimization.prodSetLp Yset Mset` is nontrivial then
`μ ≤ L`. -/
theorem Assumption1.mu_le_L {n m : ℕ}
    {Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))}
    {Mset : Set (EuclideanSpace ℝ (Fin m))}
    (hY_sub : Yset ⊆ flexDomain n) (hY_conv : Convex ℝ Yset)
    (hM_sub : Mset ⊆ Performative.nonnegOrthant m) (hM_conv : Convex ℝ Mset)
    (hnt : (Optimization.prodSetLp Yset Mset).Nontrivial)
    {D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      Measure ↥(unitHyperbox n)}
    {φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ}
    {μ L ε : ℝ} (hA : Assumption1 Yset Mset D φ μ L ε) :
    μ ≤ L := by
  let z₀ : ↥(unitHyperbox n) := ⟨0, zero_mem_unitHyperbox n⟩
  obtain ⟨_, _, hW_sub, _, hdiff, _, _⟩ := hA.1
  have hstrong : GameTheory.IsStronglyMonotoneOperatorOn (Optimization.prodSetLp Yset Mset) μ
      (fun p ↦ stochSaddleGrad φ p z₀) :=
    Performative.isStronglyMonotoneOperatorOn_saddleGradOp
      (fun lam hlam ↦ strongConvexOn_subset hY_sub hY_conv ((hA.2.1 z₀).1 lam (hM_sub hlam)))
      (fun y hy ↦ strongConcaveOn_subset hM_sub hM_conv ((hA.2.1 z₀).2 y (hY_sub hy)))
      (fun y hy lam hlam ↦ hasFDerivAt_of_differentiableAt_partialGradY
        (hdiff y lam (hW_sub ⟨hY_sub hy, hM_sub hlam⟩) z₀).1)
      (fun y hy lam hlam ↦ hasFDerivAt_of_differentiableAt_partialGradLam
        (hdiff y lam (hW_sub ⟨hY_sub hy, hM_sub hlam⟩) z₀).2)
  obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := hnt
  have hpos : 0 < ‖p₁ - p₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hsq_pos : 0 < ‖p₁ - p₂‖ ^ 2 := sq_pos_of_pos hpos
  have h1 := hstrong p₁ hp₁ p₂ hp₂
  have hcs := real_inner_le_norm (stochSaddleGrad φ p₁ z₀ - stochSaddleGrad φ p₂ z₀) (p₁ - p₂)
  have h2 := hA.stochSaddleGrad_lip_p z₀ p₁ hp₁ p₂ hp₂
  have hmul : ‖stochSaddleGrad φ p₁ z₀ - stochSaddleGrad φ p₂ z₀‖ * ‖p₁ - p₂‖ ≤
      L * ‖p₁ - p₂‖ ^ 2 := by
    calc ‖stochSaddleGrad φ p₁ z₀ - stochSaddleGrad φ p₂ z₀‖ * ‖p₁ - p₂‖
        ≤ (L * ‖p₁ - p₂‖) * ‖p₁ - p₂‖ := mul_le_mul_of_nonneg_right h2 hpos.le
      _ = L * ‖p₁ - p₂‖ ^ 2 := by ring
  exact le_of_mul_le_mul_right (h1.trans (hcs.trans hmul)) hsq_pos

end PartialGradientsAndAssumption1

/-! ### Equilibrium uniqueness, VI characterization, and approximation bound -/

section UniquenessAndApproximation

/-- Variational inequality characterization of a performative saddle-point equilibrium under
`Assumption1` on nonempty closed convex sets `Yset ⊆ flexDomain n` and
`Mset ⊆ Performative.nonnegOrthant m`. -/
theorem equilibrium_iff_vi {n m : ℕ}
    {Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))}
    {Mset : Set (EuclideanSpace ℝ (Fin m))}
    (hY_sub : Yset ⊆ flexDomain n) (hM_sub : Mset ⊆ Performative.nonnegOrthant m)
    (hY_ne : Yset.Nonempty) (hY_closed : IsClosed Yset) (hY_conv : Convex ℝ Yset)
    (hM_ne : Mset.Nonempty) (hM_closed : IsClosed Mset) (hM_conv : Convex ℝ Mset)
    {D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      Measure ↥(unitHyperbox n)}
    [∀ y, IsProbabilityMeasure (D y)]
    {φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ}
    {μ L ε : ℝ} (hμ : 0 < μ) (hA : Assumption1 Yset Mset D φ μ L ε)
    {pBar : WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
      EuclideanSpace ℝ (Fin m))} :
    Performative.IsPerformativeSaddleEquilibrium Yset Mset D φ pBar.fst pBar.snd ↔
      GameTheory.IsVariationalInequalitySol (Optimization.prodSetLp Yset Mset)
        (fun p ↦ ∫ z, stochSaddleGrad φ p z ∂(D pBar.fst)) pBar := by
  have heq : WithLp.toLp 2 (pBar.fst, pBar.snd) = pBar := rfl
  rw [← heq]
  exact Performative.isPerformativeSaddleEquilibrium_iff_vi_of_stronglyMonotone
    hY_ne hY_closed hY_conv hM_ne hM_closed hM_conv hμ
    (fun z lam hlam ↦ strongConvexOn_subset hY_sub hY_conv ((hA.2.1 z).1 lam (hM_sub hlam)))
    (fun z y hy ↦ strongConcaveOn_subset hM_sub hM_conv ((hA.2.1 z).2 y (hY_sub hy)))
    (fun y hy lam hlam ↦ hA.integrable_phi (D pBar.fst) y lam (hY_sub hy) (hM_sub hlam))
    (fun y hy lam hlam ↦
      hA.integrable_partialGradY (D pBar.fst) y lam (hY_sub hy) (hM_sub hlam))
    (fun y hy lam hlam ↦
      hA.integrable_partialGradLam (D pBar.fst) y lam (hY_sub hy) (hM_sub hlam))
    (fun y hy lam hlam ↦
      hA.hasFDerivAt_integral_y (D pBar.fst) y lam (hY_sub hy) (hM_sub hlam))
    (fun y hy lam hlam ↦
      hA.hasFDerivAt_integral_lam (D pBar.fst) y lam (hY_sub hy) (hM_sub hlam))
    hA.stochSaddleGrad_lip_p

/-- **Unique performative saddle-point equilibrium** (Wood–Dall'Anese Theorem 2.10 as cited in
Section 2.3): under `Assumption1`, `0 < μ`, and `ε * L / μ < 1` on nonempty closed convex sets
`Yset ⊆ flexDomain n` and `Mset ⊆ Performative.nonnegOrthant m`, there exists a unique
performative saddle-point equilibrium `pBar`. -/
theorem existsUnique_equilibrium_of_assumption1 {n m : ℕ}
    {Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))}
    {Mset : Set (EuclideanSpace ℝ (Fin m))}
    (hY_sub : Yset ⊆ flexDomain n) (hM_sub : Mset ⊆ Performative.nonnegOrthant m)
    (hY_ne : Yset.Nonempty) (hY_closed : IsClosed Yset) (hY_conv : Convex ℝ Yset)
    (hM_ne : Mset.Nonempty) (hM_closed : IsClosed Mset) (hM_conv : Convex ℝ Mset)
    {D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      Measure ↥(unitHyperbox n)}
    [∀ y, IsProbabilityMeasure (D y)]
    {φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ}
    {μ L ε : ℝ} (hμ : 0 < μ) (hA : Assumption1 Yset Mset D φ μ L ε)
    (hcontract : ε * L / μ < 1) :
    ∃! pBar : WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
      EuclideanSpace ℝ (Fin m)),
      Performative.IsPerformativeSaddleEquilibrium Yset Mset D φ pBar.fst pBar.snd := by
  let D' : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      Measure ↥(unitHyperbox n) := fun y ↦ D (projFlexDomain n y)
  have hD'_prob : ∀ y, IsProbabilityMeasure (D' y) := fun y ↦ inferInstance
  obtain ⟨hD'_sens, hD'_eq⟩ :=
    isEpsilonSensitive_comp_projFlexDomain hA.eps_nonneg hA.wasserstein_le
  have hD'_eqY : ∀ y ∈ Yset, D' y = D y := fun y hy ↦ hD'_eq y (hY_sub hy)
  obtain ⟨pBar, hpBar, huniq⟩ :=
    Performative.existsUnique_isPerformativeSaddleEquilibrium_of_stronglyMonotone
      hY_ne hY_closed hY_conv hM_ne hM_closed hM_conv hμ hA.L_nonneg hD'_sens
      (fun z lam hlam ↦ strongConvexOn_subset hY_sub hY_conv ((hA.2.1 z).1 lam (hM_sub hlam)))
      (fun z y hy ↦ strongConcaveOn_subset hM_sub hM_conv ((hA.2.1 z).2 y (hY_sub hy)))
      (fun y₀ _ y hy lam hlam ↦ hA.integrable_phi (D' y₀) y lam (hY_sub hy) (hM_sub hlam))
      (fun y₀ _ y hy lam hlam ↦ hA.integrable_partialGradY (D' y₀) y lam (hY_sub hy) (hM_sub hlam))
      (fun y₀ _ y hy lam hlam ↦
        hA.integrable_partialGradLam (D' y₀) y lam (hY_sub hy) (hM_sub hlam))
      (fun y₀ _ y hy lam hlam ↦
        hA.hasFDerivAt_integral_y (D' y₀) y lam (hY_sub hy) (hM_sub hlam))
      (fun y₀ _ y hy lam hlam ↦
        hA.hasFDerivAt_integral_lam (D' y₀) y lam (hY_sub hy) (hM_sub hlam))
      hA.stochSaddleGrad_lip_p hA.stochSaddleGrad_lip_z (measurable_edist_unitHyperbox n)
      ((div_lt_one hμ).mp hcontract)
  exact ⟨pBar, (isPerformativeSaddleEquilibrium_congr_D hD'_eqY).mp hpBar,
    fun pAlt hpAlt ↦ huniq pAlt ((isPerformativeSaddleEquilibrium_congr_D hD'_eqY).mpr hpAlt)⟩

/-- **Quantitative approximation bound between a performative saddle equilibrium and any fixed-
distribution reference saddle point** (Section 2.3): if `pBar` is a performative saddle
equilibrium and `pStar` solves the variational inequality for the distribution `D y₀` (`y₀ ∈ Yset`),
then `‖pBar - pStar‖ ≤ (ε * L / μ) * ‖pBar.fst - y₀‖`. -/
theorem norm_equilibrium_sub_reference_saddle_le {n m : ℕ}
    {Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))}
    {Mset : Set (EuclideanSpace ℝ (Fin m))}
    (hY_sub : Yset ⊆ flexDomain n) (hM_sub : Mset ⊆ Performative.nonnegOrthant m)
    (hY_ne : Yset.Nonempty) (hY_closed : IsClosed Yset) (hY_conv : Convex ℝ Yset)
    (hM_ne : Mset.Nonempty) (hM_closed : IsClosed Mset) (hM_conv : Convex ℝ Mset)
    {D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      Measure ↥(unitHyperbox n)}
    [∀ y, IsProbabilityMeasure (D y)]
    {φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ}
    {μ L ε : ℝ} (hμ : 0 < μ) (hA : Assumption1 Yset Mset D φ μ L ε)
    {pBar pStar : WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
      EuclideanSpace ℝ (Fin m))}
    {y₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (hy₀ : y₀ ∈ Yset)
    (hpBar : Performative.IsPerformativeSaddleEquilibrium Yset Mset D φ pBar.fst pBar.snd)
    (hpStar : GameTheory.IsVariationalInequalitySol (Optimization.prodSetLp Yset Mset)
      (fun p ↦ ∫ z, stochSaddleGrad φ p z ∂(D y₀)) pStar) :
    ‖pBar - pStar‖ ≤ (ε * L / μ) * ‖pBar.fst - y₀‖ := by
  have hpBar_vi := (equilibrium_iff_vi hY_sub hM_sub hY_ne hY_closed hY_conv
    hM_ne hM_closed hM_conv hμ hA).mp hpBar
  have hstrong := hA.isStronglyMonotone_expectedSaddleGrad hY_sub hY_conv hM_sub hM_conv
    (D pBar.fst)
  have hdafer := GameTheory.norm_sub_le_of_isVariationalInequalitySol_of_stronglyMonotone
    hμ hpBar_vi hpStar hstrong
  obtain ⟨hD'_sens, hD'_eq⟩ :=
    isEpsilonSensitive_comp_projFlexDomain hA.eps_nonneg hA.wasserstein_le
  have hkr : ‖(∫ z, stochSaddleGrad φ pStar z ∂(D pBar.fst)) -
      (∫ z, stochSaddleGrad φ pStar z ∂(D y₀))‖ ≤ L * ε * ‖pBar.fst - y₀‖ := by
    rw [← hD'_eq pBar.fst (hY_sub hpBar.1), ← hD'_eq y₀ (hY_sub hy₀)]
    simp_rw [stochSaddleGrad_def]
    simpa only [dist_eq_norm] using
      Performative.norm_integral_saddleGradOp_sub_le_of_isEpsilonSensitive hD'_sens hA.L_nonneg
        (by simpa only [← stochSaddleGrad_def] using hA.stochSaddleGrad_lip_z pStar hpStar.mem)
        (measurable_edist_unitHyperbox n)
        (hA.integrable_stochSaddleGrad (D (projFlexDomain n pBar.fst)) pStar
          (hY_sub hpStar.mem.1) (hM_sub hpStar.mem.2))
        (hA.integrable_stochSaddleGrad (D (projFlexDomain n y₀)) pStar
          (hY_sub hpStar.mem.1) (hM_sub hpStar.mem.2))
  calc
    ‖pBar - pStar‖
        ≤ ‖(∫ z, stochSaddleGrad φ pStar z ∂(D pBar.fst)) -
            (∫ z, stochSaddleGrad φ pStar z ∂(D y₀))‖ / μ := hdafer
    _ ≤ (L * ε * ‖pBar.fst - y₀‖) / μ := div_le_div_of_nonneg_right hkr hμ.le
    _ = (ε * L / μ) * ‖pBar.fst - y₀‖ := by ring

end UniquenessAndApproximation

/-! ### Deterministic primal–dual operator `\mathcal{G}(p; q)` -/

section DeterministicPrimalDual

/-- The deterministic primal–dual operator `\mathcal{G}(p; q)` from Appendix B,
taking one projected gradient-descent-ascent step from `p` under the distribution `D q.fst`. -/
noncomputable def detPrimalDualMap {n m : ℕ}
    (Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))))
    (Mset : Set (EuclideanSpace ℝ (Fin m)))
    (hY_ne : Yset.Nonempty) (hY_comp : IsComplete Yset) (hY_conv : Convex ℝ Yset)
    (hM_ne : Mset.Nonempty) (hM_comp : IsComplete Mset) (hM_conv : Convex ℝ Mset)
    (D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      Measure ↥(unitHyperbox n))
    (φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ)
    (η : ℝ)
    (p q : WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
      EuclideanSpace ℝ (Fin m))) :
    WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
      EuclideanSpace ℝ (Fin m)) :=
  GameTheory.hilbertProjection (Optimization.prodSetLp Yset Mset)
    (Optimization.nonempty_prodSetLp hY_ne hM_ne)
    (Optimization.isComplete_prodSetLp hY_comp hM_comp)
    (Optimization.convex_prodSetLp hY_conv hM_conv)
    (p - η • ∫ z, stochSaddleGrad φ p z ∂(D q.fst))

/-- Definitional unfolding of `detPrimalDualMap`. -/
theorem detPrimalDualMap_def {n m : ℕ}
    (Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))))
    (Mset : Set (EuclideanSpace ℝ (Fin m)))
    (hY_ne : Yset.Nonempty) (hY_comp : IsComplete Yset) (hY_conv : Convex ℝ Yset)
    (hM_ne : Mset.Nonempty) (hM_comp : IsComplete Mset) (hM_conv : Convex ℝ Mset)
    (D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      Measure ↥(unitHyperbox n))
    (φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ)
    (η : ℝ)
    (p q : WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
      EuclideanSpace ℝ (Fin m))) :
    detPrimalDualMap Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv D φ η p q =
      GameTheory.hilbertProjection (Optimization.prodSetLp Yset Mset)
        (Optimization.nonempty_prodSetLp hY_ne hM_ne)
        (Optimization.isComplete_prodSetLp hY_comp hM_comp)
        (Optimization.convex_prodSetLp hY_conv hM_conv)
        (p - η • ∫ z, stochSaddleGrad φ p z ∂(D q.fst)) := by rfl

/-- Evaluation of `detPrimalDualMap` always lies in `Optimization.prodSetLp Yset Mset`. -/
theorem detPrimalDualMap_mem {n m : ℕ}
    (Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))))
    (Mset : Set (EuclideanSpace ℝ (Fin m)))
    (hY_ne : Yset.Nonempty) (hY_comp : IsComplete Yset) (hY_conv : Convex ℝ Yset)
    (hM_ne : Mset.Nonempty) (hM_comp : IsComplete Mset) (hM_conv : Convex ℝ Mset)
    (D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      Measure ↥(unitHyperbox n))
    (φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ)
    (η : ℝ)
    (p q : WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
      EuclideanSpace ℝ (Fin m))) :
    detPrimalDualMap Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv D φ η p q ∈
      Optimization.prodSetLp Yset Mset :=
  GameTheory.hilbertProjection_mem (Optimization.prodSetLp Yset Mset)
    (Optimization.nonempty_prodSetLp hY_ne hM_ne)
    (Optimization.isComplete_prodSetLp hY_comp hM_comp)
    (Optimization.convex_prodSetLp hY_conv hM_conv) _

/-- Coordinatewise primal update of `detPrimalDualMap`, matching Appendix B. -/
theorem detPrimalDualMap_fst {n m : ℕ}
    {Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))}
    {Mset : Set (EuclideanSpace ℝ (Fin m))}
    (hY_ne : Yset.Nonempty) (hY_comp : IsComplete Yset) (hY_conv : Convex ℝ Yset)
    (hM_ne : Mset.Nonempty) (hM_comp : IsComplete Mset) (hM_conv : Convex ℝ Mset)
    {D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      Measure ↥(unitHyperbox n)}
    {φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ}
    {η : ℝ}
    {p q : WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
      EuclideanSpace ℝ (Fin m))}
    (hgy : Integrable (partialGradY φ p.fst p.snd) (D q.fst))
    (hglam : Integrable (partialGradLam φ p.fst p.snd) (D q.fst)) :
    (detPrimalDualMap Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv D φ η p q).fst =
      GameTheory.hilbertProjection Yset hY_ne hY_comp hY_conv
        (p.fst - η • ∫ z, partialGradY φ p.fst p.snd z ∂(D q.fst)) := by
  rw [detPrimalDualMap_def]
  have hint := Performative.integral_saddleGradOp_eq hgy hglam
  have hstep : p - η • ∫ z, stochSaddleGrad φ p z ∂(D q.fst) =
      WithLp.toLp 2 (p.fst - η • ∫ z, partialGradY φ p.fst p.snd z ∂(D q.fst),
        p.snd + η • ∫ z, partialGradLam φ p.fst p.snd z ∂(D q.fst)) := by
    apply WithLp.ofLp_injective 2
    ext <;> simp [stochSaddleGrad_def, hint, sub_eq_add_neg]
  rw [hstep, Optimization.hilbertProjection_prodSetLp
    hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv]
  rfl

/-- Coordinatewise dual update of `detPrimalDualMap`, matching Appendix B. -/
theorem detPrimalDualMap_snd {n m : ℕ}
    {Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))}
    {Mset : Set (EuclideanSpace ℝ (Fin m))}
    (hY_ne : Yset.Nonempty) (hY_comp : IsComplete Yset) (hY_conv : Convex ℝ Yset)
    (hM_ne : Mset.Nonempty) (hM_comp : IsComplete Mset) (hM_conv : Convex ℝ Mset)
    {D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      Measure ↥(unitHyperbox n)}
    {φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ}
    {η : ℝ}
    {p q : WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
      EuclideanSpace ℝ (Fin m))}
    (hgy : Integrable (partialGradY φ p.fst p.snd) (D q.fst))
    (hglam : Integrable (partialGradLam φ p.fst p.snd) (D q.fst)) :
    (detPrimalDualMap Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv D φ η p q).snd =
      GameTheory.hilbertProjection Mset hM_ne hM_comp hM_conv
        (p.snd + η • ∫ z, partialGradLam φ p.fst p.snd z ∂(D q.fst)) := by
  rw [detPrimalDualMap_def]
  have hint := Performative.integral_saddleGradOp_eq hgy hglam
  have hstep : p - η • ∫ z, stochSaddleGrad φ p z ∂(D q.fst) =
      WithLp.toLp 2 (p.fst - η • ∫ z, partialGradY φ p.fst p.snd z ∂(D q.fst),
        p.snd + η • ∫ z, partialGradLam φ p.fst p.snd z ∂(D q.fst)) := by
    apply WithLp.ofLp_injective 2
    ext <;> simp [stochSaddleGrad_def, hint, sub_eq_add_neg]
  rw [hstep, Optimization.hilbertProjection_prodSetLp
    hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv]
  rfl

/-- **Fixed-point characterization of performative saddle equilibria** (Wood–Dall'Anese Prop. 2.12
as cited in Appendix B): for any step size `0 < η`, `detPrimalDualMap ... η pBar pBar = pBar` if
and only if `pBar` is a performative saddle-point equilibrium. -/
theorem detPrimalDualMap_fixed_iff_equilibrium {n m : ℕ}
    {Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))}
    {Mset : Set (EuclideanSpace ℝ (Fin m))}
    (hY_sub : Yset ⊆ flexDomain n) (hM_sub : Mset ⊆ Performative.nonnegOrthant m)
    (hY_ne : Yset.Nonempty) (hY_closed : IsClosed Yset) (hY_conv : Convex ℝ Yset)
    (hM_ne : Mset.Nonempty) (hM_closed : IsClosed Mset) (hM_conv : Convex ℝ Mset)
    {D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      Measure ↥(unitHyperbox n)}
    [∀ y, IsProbabilityMeasure (D y)]
    {φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ}
    {μ L ε η : ℝ} (hμ : 0 < μ) (hη : 0 < η) (hA : Assumption1 Yset Mset D φ μ L ε)
    {pBar : WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
      EuclideanSpace ℝ (Fin m))} :
    detPrimalDualMap Yset Mset hY_ne hY_closed.isComplete hY_conv
        hM_ne hM_closed.isComplete hM_conv D φ η pBar pBar = pBar ↔
      Performative.IsPerformativeSaddleEquilibrium Yset Mset D φ pBar.fst pBar.snd := by
  rw [detPrimalDualMap_def]
  have hfix := GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq
    (Optimization.nonempty_prodSetLp hY_ne hM_ne)
    (Optimization.isComplete_prodSetLp hY_closed.isComplete hM_closed.isComplete)
    (Optimization.convex_prodSetLp hY_conv hM_conv) hη
    (G := fun p ↦ ∫ z, stochSaddleGrad φ p z ∂(D pBar.fst)) (x := pBar)
  rw [← hfix, ← equilibrium_iff_vi hY_sub hM_sub hY_ne hY_closed hY_conv hM_ne hM_closed hM_conv
    hμ hA]

/-- **Contraction bound at fixed distribution `D pBar.fst`** (Appendix B):
`‖𝒢(p; p̄) - 𝒢(p̄; p̄)‖ ≤ √(1 - 2ημ + η²L²) ‖p - p̄‖`. -/
theorem norm_detPrimalDualMap_sub_at_eqm_le {n m : ℕ}
    {Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))}
    {Mset : Set (EuclideanSpace ℝ (Fin m))}
    (hY_sub : Yset ⊆ flexDomain n) (hM_sub : Mset ⊆ Performative.nonnegOrthant m)
    (hY_ne : Yset.Nonempty) (hY_comp : IsComplete Yset) (hY_conv : Convex ℝ Yset)
    (hM_ne : Mset.Nonempty) (hM_comp : IsComplete Mset) (hM_conv : Convex ℝ Mset)
    {D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      Measure ↥(unitHyperbox n)}
    [∀ y, IsProbabilityMeasure (D y)]
    {φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ}
    {μ L ε η : ℝ} (hη : 0 ≤ η) (hrho : 0 ≤ 1 - 2 * η * μ + η ^ 2 * L ^ 2)
    (hA : Assumption1 Yset Mset D φ μ L ε)
    {p pBar : WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
      EuclideanSpace ℝ (Fin m))}
    (hp : p ∈ Optimization.prodSetLp Yset Mset)
    (hpBar : pBar ∈ Optimization.prodSetLp Yset Mset) :
    ‖detPrimalDualMap Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv D φ η p pBar -
        detPrimalDualMap Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv D φ η pBar pBar‖ ≤
      Real.sqrt (1 - 2 * η * μ + η ^ 2 * L ^ 2) * ‖p - pBar‖ := by
  rw [detPrimalDualMap_def, detPrimalDualMap_def]
  exact Performative.norm_hilbertProjection_sub_smul_le_of_stepsize
    (Optimization.nonempty_prodSetLp hY_ne hM_ne)
    (Optimization.isComplete_prodSetLp hY_comp hM_comp)
    (Optimization.convex_prodSetLp hY_conv hM_conv) hA.L_nonneg hη hrho
    (hA.isStronglyMonotone_expectedSaddleGrad hY_sub hY_conv hM_sub hM_conv (D pBar.fst))
    (fun _ hq₁ _ hq₂ ↦ hA.norm_expectedSaddleGrad_sub_le hY_sub hM_sub (D pBar.fst) hq₁ hq₂)
    hp hpBar

/-- **Distribution-shift bound for `detPrimalDualMap`** (Appendix B):
`‖𝒢(p; p) - 𝒢(p; p̄)‖ ≤ η * ε * L * ‖p - p̄‖`. -/
theorem norm_detPrimalDualMap_shift_le {n m : ℕ}
    {Yset : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))}
    {Mset : Set (EuclideanSpace ℝ (Fin m))}
    (hY_sub : Yset ⊆ flexDomain n) (hM_sub : Mset ⊆ Performative.nonnegOrthant m)
    (hY_ne : Yset.Nonempty) (hY_comp : IsComplete Yset) (hY_conv : Convex ℝ Yset)
    (hM_ne : Mset.Nonempty) (hM_comp : IsComplete Mset) (hM_conv : Convex ℝ Mset)
    {D : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      Measure ↥(unitHyperbox n)}
    [∀ y, IsProbabilityMeasure (D y)]
    {φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin m) → ↥(unitHyperbox n) → ℝ}
    {μ L ε η : ℝ} (hη : 0 ≤ η) (hA : Assumption1 Yset Mset D φ μ L ε)
    {p pBar : WithLp 2 ((WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ×
      EuclideanSpace ℝ (Fin m))}
    (hp : p ∈ Optimization.prodSetLp Yset Mset)
    (hpBar : pBar ∈ Optimization.prodSetLp Yset Mset) :
    ‖detPrimalDualMap Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv D φ η p p -
        detPrimalDualMap Yset Mset hY_ne hY_comp hY_conv hM_ne hM_comp hM_conv D φ η p pBar‖ ≤
      η * ε * L * ‖p - pBar‖ := by
  rw [detPrimalDualMap_def, detPrimalDualMap_def]
  have hproj := (GameTheory.lipschitzWith_one_hilbertProjection (Optimization.prodSetLp Yset Mset)
    (Optimization.nonempty_prodSetLp hY_ne hM_ne)
    (Optimization.isComplete_prodSetLp hY_comp hM_comp)
    (Optimization.convex_prodSetLp hY_conv hM_conv)).dist_le_mul
    (p - η • ∫ z, stochSaddleGrad φ p z ∂(D p.fst))
    (p - η • ∫ z, stochSaddleGrad φ p z ∂(D pBar.fst))
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hproj
  have hdiff : (p - η • ∫ z, stochSaddleGrad φ p z ∂(D p.fst)) -
      (p - η • ∫ z, stochSaddleGrad φ p z ∂(D pBar.fst)) =
      -η • ((∫ z, stochSaddleGrad φ p z ∂(D p.fst)) -
        (∫ z, stochSaddleGrad φ p z ∂(D pBar.fst))) := by
    rw [neg_smul, smul_sub]; abel
  rw [hdiff, norm_smul, norm_neg, Real.norm_of_nonneg hη] at hproj
  obtain ⟨hD'_sens, hD'_eq⟩ :=
    isEpsilonSensitive_comp_projFlexDomain hA.eps_nonneg hA.wasserstein_le
  have hkr : ‖(∫ z, stochSaddleGrad φ p z ∂(D p.fst)) -
      (∫ z, stochSaddleGrad φ p z ∂(D pBar.fst))‖ ≤ L * ε * ‖p - pBar‖ := by
    have h1 := Performative.norm_integral_saddleGradOp_sub_le_of_isEpsilonSensitive
      hD'_sens hA.L_nonneg (hA.stochSaddleGrad_lip_z p hp) (measurable_edist_unitHyperbox n)
      (hA.integrable_stochSaddleGrad (D (projFlexDomain n p.fst)) p (hY_sub hp.1) (hM_sub hp.2))
      (hA.integrable_stochSaddleGrad (D (projFlexDomain n pBar.fst)) p (hY_sub hp.1) (hM_sub hp.2))
    rw [hD'_eq p.fst (hY_sub hp.1), hD'_eq pBar.fst (hY_sub hpBar.1)] at h1
    have hdist : dist p.fst pBar.fst ≤ ‖p - pBar‖ := by
      simpa only [dist_eq_norm] using WithLp.dist_fst_le p pBar
    exact h1.trans (mul_le_mul_of_nonneg_left hdist (mul_nonneg hA.L_nonneg hD'_sens.nonneg))
  calc
    ‖GameTheory.hilbertProjection (Optimization.prodSetLp Yset Mset)
          (Optimization.nonempty_prodSetLp hY_ne hM_ne)
          (Optimization.isComplete_prodSetLp hY_comp hM_comp)
          (Optimization.convex_prodSetLp hY_conv hM_conv)
          (p - η • ∫ z, stochSaddleGrad φ p z ∂(D p.fst)) -
        GameTheory.hilbertProjection (Optimization.prodSetLp Yset Mset)
          (Optimization.nonempty_prodSetLp hY_ne hM_ne)
          (Optimization.isComplete_prodSetLp hY_comp hM_comp)
          (Optimization.convex_prodSetLp hY_conv hM_conv)
          (p - η • ∫ z, stochSaddleGrad φ p z ∂(D pBar.fst))‖
        ≤ η * ‖(∫ z, stochSaddleGrad φ p z ∂(D p.fst)) -
            (∫ z, stochSaddleGrad φ p z ∂(D pBar.fst))‖ := hproj
    _ ≤ η * (L * ε * ‖p - pBar‖) := mul_le_mul_of_nonneg_left hkr hη
    _ = η * ε * L * ‖p - pBar‖ := by ring

end DeterministicPrimalDual

end Papers.arxiv_2403_03847
