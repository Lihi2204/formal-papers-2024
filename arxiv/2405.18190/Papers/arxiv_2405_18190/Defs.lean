module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johann Bauer, Sheldon West, Eduardo Alonso,
   Mark Broom, "Mutation-Bias Learning in Games", arXiv:2405.18190 (v1),
   https://arxiv.org/abs/2405.18190. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.ReplicatorMutator.Defs
public import PaperLib.Optimization.GameTheory.ReplicatorMutator.Flow
public import PaperLib.Optimization.GameTheory.ReplicatorMutator.GlobalStability
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Kernel.Defs
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mutation-Bias Learning in Games: Preliminaries, Algorithms, and Markov Kernels

This module formalizes the game-theoretic preliminaries and the two mutation-bias learning
algorithms from Bauer, West, Alonso, and Broom, *Mutation-Bias Learning in Games*
(`arXiv:2405.18190v1`):

- **Equilibrium notions and payoff-shift invariance**: strict mixed Nash equilibria
  (`IsStrictMixedNashEquilibrium`), $\varepsilon$-equilibria (`IsEpsilonEquilibrium`), the
  $\varepsilon$-equilibrium bound for mutation equilibria of the replicator–mutator dynamics
  (`isEpsilonEquilibrium_of_isRMDEquilibrium`), and invariance of mixed Nash equilibria,
  replicator–mutator flows, and attracting mutation limits under player-dependent constant
  payoff shifts (`isMixedNashEquilibrium_add_const_iff`, `rmdFlow_expectedPayoffFitness_add_const`,
  `isAttractingMutationLimit_add_const_iff`).
- **MBL with direct policy update (MBL-DPU)**: the rescaled update increment (`mblDPUIncrement`),
  one-step update (`mblDPUStep`), simplex preservation under small learning rates
  (`mblDPUStep_mem_jointSimplex`), reduction to Cross learning at zero mutation
  (`mblDPUStep_zero_mutation`), and the induced time-homogeneous Markov transition kernels on
  $\prod_i \mathbb{R}^{A_i}$ (`mblDPUKernel`) and on `EuclideanSpace ℝ (Σ i, A i)`
  (`mblDPUKernelEuclid`), together with their Bochner-integral evaluation formulas.
- **MBL with logistic choice (MBL-LC)**: Boltzmann softmax policies (`boltzmannPolicy`),
  action-value updates (`mblLCQUpdate`), effective transformed payoffs (`mblLCEffectivePayoff`),
  and the exact algebraic equivalence expressing logistic-choice updates as modified policy
  updates (`boltzmannPolicy_update_eq_modified_cross`,
  `boltzmannPolicy_mblLCQUpdate_eq_modified_cross`).

## Main declarations

- `IsStrictMixedNashEquilibrium`, `IsEpsilonEquilibrium`,
  `isEpsilonEquilibrium_of_isRMDEquilibrium`: strict Nash equilibria, $\varepsilon$-equilibria,
  and the mutation-equilibrium $\varepsilon$-optimality bound.
- `isMixedNashEquilibrium_add_const_iff`, `rmdFlow_expectedPayoffFitness_add_const`,
  `isAttractingMutationLimit_add_const_iff`, `exists_nonneg_payoff_shift`: invariance under
  player-dependent constant payoff shifts.
- `mblDPUIncrement`, `mblDPUStep`, `mblDPUStep_mem_jointSimplex`, `mblDPUKernel`,
  `mblDPUKernelEuclid`, `integral_mblDPUKernel`, `integral_mblDPUKernelEuclid`: MBL-DPU update
  rule, simplex invariance, and Markov kernels.
- `boltzmannPolicy`, `mblLCQUpdate`, `mblLCEffectivePayoff`,
  `boltzmannPolicy_update_eq_modified_cross`: MBL-LC algorithm and modified-payoff equivalence.

## Source correspondence

Anchored to `article_arxiv.tex` (`arXiv:2405.18190v1`):

- Section 2 (Preliminaries, L434–484): `IsStrictMixedNashEquilibrium`, `IsEpsilonEquilibrium`,
  `isEpsilonEquilibrium_zero_ofStdSimplex_iff`.
- Section 2 Remark (L524–527): `expectedPayoffFitness_sub_avg_lt_of_isRMDEquilibrium`,
  `isEpsilonEquilibrium_of_isRMDEquilibrium`.
- Section 3 Algorithm 1 `\label{alg:MBL-DPU}` (L541–570) and Appendix A.2
  `\label{eq:defSimpleMBL}` (L1846–1862, L1897–1926): `mblDPUIncrement`, `mblDPUStep`,
  `mblDPUStep_apply_eq`, `mblDPUStep_apply_ne`, `mblDPUStep_mem_jointSimplex`,
  `mblDPUStep_zero_mutation`, `mblDPUKernel`, `mblDPUKernelEuclid`.
- Section 3 payoff-shift note (L625–626): `isMixedNashEquilibrium_add_const_iff`,
  `rmdFlow_expectedPayoffFitness_add_const`, `isAttractingMutationLimit_add_const_iff`,
  `exists_nonneg_payoff_shift`.
- Section 3 Algorithm 2 `\label{alg:MBL-LC}` (L630–659) and display identity (L677–693):
  `boltzmannPolicy`, `boltzmannPolicy_mem_jointSimplexInterior`, `mblLCQDelta`, `mblLCQUpdate`,
  `mblLCEffectivePayoff`, `boltzmannPolicy_update_eq_modified_cross`,
  `boltzmannPolicy_mblLCQUpdate_eq_modified_cross`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter GameTheory MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_18190

/-! ### 1. Strict Nash equilibria, ε-equilibria, and mutation equilibria -/

section EquilibriumPreliminaries

/-- A mixed strategy profile `σ` is a **strict mixed Nash equilibrium** of the finite normal-form
game `r` if every unilateral deviation to a distinct mixed strategy strictly lowers the deviating
player's expected payoff. -/
def IsStrictMixedNashEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (r : ι → (∀ j, A j) → ℝ)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) : Prop :=
  ∀ (i : ι) (τ : Convexity.StdSimplex ℝ (A i)),
    τ ≠ σ i → mixedPayoff r i (Function.update σ i τ) < mixedPayoff r i σ

/-- Definitional equality for `IsStrictMixedNashEquilibrium`. -/
theorem isStrictMixedNashEquilibrium_def {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (r : ι → (∀ j, A j) → ℝ)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) :
    IsStrictMixedNashEquilibrium r σ =
      ∀ (i : ι) (τ : Convexity.StdSimplex ℝ (A i)),
        τ ≠ σ i → mixedPayoff r i (Function.update σ i τ) < mixedPayoff r i σ :=
  rfl

/-- Logical characterization of `IsStrictMixedNashEquilibrium`. -/
@[simp, grind =]
theorem isStrictMixedNashEquilibrium_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] {r : ι → (∀ j, A j) → ℝ}
    {σ : ∀ j, Convexity.StdSimplex ℝ (A j)} :
    IsStrictMixedNashEquilibrium r σ ↔
      ∀ (i : ι) (τ : Convexity.StdSimplex ℝ (A i)),
        τ ≠ σ i → mixedPayoff r i (Function.update σ i τ) < mixedPayoff r i σ :=
  Iff.rfl

/-- Every strict mixed Nash equilibrium is a mixed Nash equilibrium. -/
theorem IsStrictMixedNashEquilibrium.isMixedNashEquilibrium {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)] {r : ι → (∀ j, A j) → ℝ}
    {σ : ∀ j, Convexity.StdSimplex ℝ (A j)} (h : IsStrictMixedNashEquilibrium r σ) :
    IsMixedNashEquilibrium r σ := by
  rw [GameTheory.isMixedNashEquilibrium_iff]
  intro i τ
  by_cases hτ : τ = σ i
  · subst hτ
    simp
  · exact (h i τ hτ).le

/-- A joint mixed strategy profile `x ∈ JointSimplex A` is an **$\varepsilon$-equilibrium** of the
finite normal-form game `r` if no pure deviation of any player improves expected payoff by more
than $\varepsilon$. -/
def IsEpsilonEquilibrium {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (r : ι → (∀ j, A j) → ℝ) (ε : ℝ) (x : ∀ i, A i → ℝ) : Prop :=
  x ∈ JointSimplex A ∧
    ∀ (i : ι) (h : A i),
      expectedPayoffFitness r x i h - ε ≤ ∑ k, x i k * expectedPayoffFitness r x i k

/-- Definitional equality for `IsEpsilonEquilibrium`. -/
theorem isEpsilonEquilibrium_def {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (r : ι → (∀ j, A j) → ℝ) (ε : ℝ) (x : ∀ i, A i → ℝ) :
    IsEpsilonEquilibrium r ε x =
      (x ∈ JointSimplex A ∧
        ∀ (i : ι) (h : A i),
          expectedPayoffFitness r x i h - ε ≤ ∑ k, x i k * expectedPayoffFitness r x i k) :=
  rfl

/-- Logical characterization of `IsEpsilonEquilibrium`. -/
@[simp, grind =]
theorem isEpsilonEquilibrium_iff {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    {r : ι → (∀ j, A j) → ℝ} {ε : ℝ} {x : ∀ i, A i → ℝ} :
    IsEpsilonEquilibrium r ε x ↔
      x ∈ JointSimplex A ∧
        ∀ (i : ι) (h : A i),
          expectedPayoffFitness r x i h - ε ≤ ∑ k, x i k * expectedPayoffFitness r x i k :=
  Iff.rfl

/-- Monotonicity of `IsEpsilonEquilibrium` in the tolerance $\varepsilon$. -/
theorem IsEpsilonEquilibrium.mono {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    {r : ι → (∀ j, A j) → ℝ} {ε₁ ε₂ : ℝ} {x : ∀ i, A i → ℝ}
    (h : IsEpsilonEquilibrium r ε₁ x) (hle : ε₁ ≤ ε₂) :
    IsEpsilonEquilibrium r ε₂ x :=
  ⟨h.1, fun i a ↦ by linarith [h.2 i a]⟩

/-- A `0`-equilibrium at `ofStdSimplex σ` is equivalent to a mixed Nash equilibrium. -/
theorem isEpsilonEquilibrium_zero_ofStdSimplex_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] {r : ι → (∀ j, A j) → ℝ}
    {σ : ∀ j, Convexity.StdSimplex ℝ (A j)} :
    IsEpsilonEquilibrium r 0 (ofStdSimplex σ) ↔ IsMixedNashEquilibrium r σ := by
  rw [isEpsilonEquilibrium_iff, GameTheory.isMixedNashEquilibrium_iff_pure]
  have hsum : ∀ i, ∑ k, ofStdSimplex σ i k * expectedPayoffFitness r (ofStdSimplex σ) i k =
      mixedPayoff r i σ := fun i ↦ by
    rw [sum_self_mul_expectedPayoffFitness_eq, mixedPayoff_eq_multilinearPayoff]
    rfl
  constructor
  · intro h i b
    have hb := h.2 i b
    rwa [sub_zero, expectedPayoffFitness_ofStdSimplex, hsum i] at hb
  · intro h
    refine ⟨ofStdSimplex_mem_jointSimplex σ, fun i b ↦ ?_⟩
    rw [sub_zero, expectedPayoffFitness_ofStdSimplex, hsum i]
    exact h i b

/-- At any replicator–mutator equilibrium `x` with positive mutation rates $M_i > 0$ and interior
target distribution $c \in \mathrm{JointSimplexInterior}\,A$, every pure deviation gain is strictly
bounded by $M_i$. -/
theorem expectedPayoffFitness_sub_avg_lt_of_isRMDEquilibrium {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] {r : ι → (∀ j, A j) → ℝ} {M : ι → ℝ}
    {c x : ∀ i, A i → ℝ} (hx : IsRMDEquilibrium M c (expectedPayoffFitness r) x)
    (hM : ∀ i, 0 < M i) (hc : c ∈ JointSimplexInterior A) (i : ι) (h : A i) :
    expectedPayoffFitness r x i h - ∑ k, x i k * expectedPayoffFitness r x i k < M i := by
  have hx_int : x ∈ JointSimplexInterior A := hx.mem_jointSimplexInterior hM hc
  have hxh : 0 < x i h := JointSimplexInterior.pos hx_int i h
  have hch : 0 < c i h := JointSimplexInterior.pos hc i h
  have hzero := hx.rmdField_apply_eq_zero i h
  simp only [rmdField_apply] at hzero
  have hmul :
      x i h * (expectedPayoffFitness r x i h - ∑ k, x i k * expectedPayoffFitness r x i k)
        = M i * x i h - M i * c i h := by
    linarith
  have hlt :
      x i h * (expectedPayoffFitness r x i h - ∑ k, x i k * expectedPayoffFitness r x i k)
        < x i h * M i := by
    have hMc : 0 < M i * c i h := mul_pos (hM i) hch
    linarith
  exact lt_of_mul_lt_mul_left hlt hxh.le

/-- Every replicator–mutator equilibrium with $0 < M_i \le \varepsilon$ and interior mutation
target $c \in \mathrm{JointSimplexInterior}\,A$ is an $\varepsilon$-equilibrium of `r`. -/
theorem isEpsilonEquilibrium_of_isRMDEquilibrium {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] {r : ι → (∀ j, A j) → ℝ} {M : ι → ℝ} {c x : ∀ i, A i → ℝ} {ε : ℝ}
    (hx : IsRMDEquilibrium M c (expectedPayoffFitness r) x) (hM : ∀ i, 0 < M i)
    (hc : c ∈ JointSimplexInterior A) (hMε : ∀ i, M i ≤ ε) :
    IsEpsilonEquilibrium r ε x := by
  refine ⟨hx.mem_jointSimplex, fun i h ↦ ?_⟩
  have hlt := expectedPayoffFitness_sub_avg_lt_of_isRMDEquilibrium hx hM hc i h
  linarith [hMε i]

end EquilibriumPreliminaries

/-! ### 2. Payoff-shift invariance for Nash equilibria, RMD flows, and mutation limits -/

section PayoffShiftInvariance

/-- Adding a player-dependent constant `C i` to player `i`'s payoff shifts `mixedPayoff` by
`C i`. -/
theorem mixedPayoff_add_const {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (r : ι → (∀ j, A j) → ℝ) (C : ι → ℝ) (i : ι) (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) :
    mixedPayoff (fun k a ↦ r k a + C k) i σ = mixedPayoff r i σ + C i := by
  classical
  simp only [mixedPayoff_apply, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hprod : ∑ a : ∀ j, A j, ∏ j, (σ j).weights (a j) = 1 := by
    rw [← Fintype.prod_sum (fun j h ↦ (σ j).weights h)]
    exact Finset.prod_eq_one fun j _ ↦
      JointSimplex.sum_eq_one (ofStdSimplex_mem_jointSimplex σ) j
  rw [hprod, one_mul]

/-- Adding player-dependent constants `C i` to the payoffs preserves mixed Nash equilibria. -/
theorem isMixedNashEquilibrium_add_const_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (r : ι → (∀ j, A j) → ℝ) (C : ι → ℝ)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) :
    IsMixedNashEquilibrium (fun k a ↦ r k a + C k) σ ↔ IsMixedNashEquilibrium r σ := by
  simp only [GameTheory.isMixedNashEquilibrium_iff, mixedPayoff_add_const, add_le_add_iff_right]

/-- Adding player-dependent constants `C i` to the payoffs preserves strict mixed Nash
equilibria. -/
theorem isStrictMixedNashEquilibrium_add_const_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (r : ι → (∀ j, A j) → ℝ) (C : ι → ℝ)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) :
    IsStrictMixedNashEquilibrium (fun k a ↦ r k a + C k) σ ↔
      IsStrictMixedNashEquilibrium r σ := by
  simp only [isStrictMixedNashEquilibrium_iff, mixedPayoff_add_const, add_lt_add_iff_right]

/-- Adding player-dependent constants `C i` to the payoffs preserves the projected global
replicator–mutator vector field `rmdExt` everywhere on $\prod_i \mathbb{R}^{A_i}$. -/
theorem rmdExt_expectedPayoffFitness_add_const {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : ι → ℝ) (c : ∀ i, A i → ℝ)
    (r : ι → (∀ j, A j) → ℝ) (C : ι → ℝ) :
    rmdExt M c (expectedPayoffFitness (fun k a ↦ r k a + C k)) =
      rmdExt M c (expectedPayoffFitness r) := by
  funext x
  simp only [rmdExt_apply]
  exact rmdField_expectedPayoffFitness_add_const M c r C (jointSimplexProj_mem x)

/-- Adding player-dependent constants `C i` to the payoffs leaves the global replicator–mutator
flow `rmdFlow` unchanged. -/
theorem rmdFlow_expectedPayoffFitness_add_const {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : ι → ℝ) (c : ∀ i, A i → ℝ)
    (r : ι → (∀ j, A j) → ℝ) (C : ι → ℝ)
    (h1 : ∃ L : ℝ≥0, LipschitzOnWith L (expectedPayoffFitness (fun k a ↦ r k a + C k))
      (JointSimplex A))
    (h2 : ∃ L : ℝ≥0, LipschitzOnWith L (expectedPayoffFitness r) (JointSimplex A))
    (t : ℝ) (x : ∀ i, A i → ℝ) :
    rmdFlow M c (expectedPayoffFitness (fun k a ↦ r k a + C k)) h1 t x =
      rmdFlow M c (expectedPayoffFitness r) h2 t x := by
  have hext :
      rmdExt M c (expectedPayoffFitness (fun k a ↦ r k a + C k)) =
        rmdExt M c (expectedPayoffFitness r) :=
    rmdExt_expectedPayoffFitness_add_const M c r C
  have hcurv :
      IsIntegralCurveOn
        (fun s ↦ rmdFlow M c (expectedPayoffFitness (fun k a ↦ r k a + C k)) h1 s x)
        (fun _ y ↦ rmdExt M c (expectedPayoffFitness r) y) (Set.uIcc 0 t) := by
    intro s _
    rw [← hext]
    exact (hasDerivAt_rmdExtFlow M c (expectedPayoffFitness (fun k a ↦ r k a + C k)) h1 x s)
      |>.hasDerivWithinAt
  have huniq := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn
    (exists_lipschitzWith_rmdExt M c (expectedPayoffFitness r) h2).choose_spec
    hcurv Set.Subset.rfl
  change rmdFlow M c (expectedPayoffFitness (fun k a ↦ r k a + C k)) h1 t x =
    rmdFlow M c (expectedPayoffFitness r) h2 t
      (rmdFlow M c (expectedPayoffFitness (fun k a ↦ r k a + C k)) h1 0 x) at huniq
  rwa [rmdFlow_zero] at huniq

/-- Adding player-dependent constants `C i` to the payoffs preserves `IsRMDEquilibrium`. -/
theorem isRMDEquilibrium_expectedPayoffFitness_add_const_iff {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (M : ι → ℝ) (c : ∀ i, A i → ℝ)
    (r : ι → (∀ j, A j) → ℝ) (C : ι → ℝ) (x : ∀ i, A i → ℝ) :
    IsRMDEquilibrium M c (expectedPayoffFitness (fun k a ↦ r k a + C k)) x ↔
      IsRMDEquilibrium M c (expectedPayoffFitness r) x := by
  constructor <;> rintro ⟨hx, h0⟩
  · exact ⟨hx, by rwa [rmdField_expectedPayoffFitness_add_const M c r C hx] at h0⟩
  · exact ⟨hx, by rwa [rmdField_expectedPayoffFitness_add_const M c r C hx]⟩

/-- Adding player-dependent constants `C i` to the payoffs preserves
`IsRMDGloballyAsympStable`. -/
theorem isRMDGloballyAsympStable_expectedPayoffFitness_add_const_iff {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : ι → ℝ) (c : ∀ i, A i → ℝ)
    (r : ι → (∀ j, A j) → ℝ) (C : ι → ℝ)
    (h1 : ∃ L : ℝ≥0, LipschitzOnWith L (expectedPayoffFitness (fun k a ↦ r k a + C k))
      (JointSimplex A))
    (h2 : ∃ L : ℝ≥0, LipschitzOnWith L (expectedPayoffFitness r) (JointSimplex A))
    (xstar : ∀ i, A i → ℝ) :
    IsRMDGloballyAsympStable M c (expectedPayoffFitness (fun k a ↦ r k a + C k)) h1 xstar ↔
      IsRMDGloballyAsympStable M c (expectedPayoffFitness r) h2 xstar := by
  have hflow :
      ∀ t x, rmdFlow M c (expectedPayoffFitness (fun k a ↦ r k a + C k)) h1 t x =
        rmdFlow M c (expectedPayoffFitness r) h2 t x :=
    fun t x ↦ rmdFlow_expectedPayoffFitness_add_const M c r C h1 h2 t x
  simp only [isRMDGloballyAsympStable_iff, isRMDLyapunovStable_iff,
    isRMDEquilibrium_expectedPayoffFitness_add_const_iff, hflow]

/-- Adding player-dependent constants `C i` to the payoffs preserves
`IsAttractingMutationLimit`. -/
theorem isAttractingMutationLimit_add_const_iff {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (r : ι → (∀ j, A j) → ℝ) (C : ι → ℝ)
    (xstar : ∀ i, A i → ℝ) :
    IsAttractingMutationLimit (fun k a ↦ r k a + C k) xstar ↔
      IsAttractingMutationLimit r xstar := by
  have hlip1 :
      ∃ L : ℝ≥0, LipschitzOnWith L (expectedPayoffFitness (fun k a ↦ r k a + C k))
        (JointSimplex A) :=
    lipschitzOnWith_expectedPayoffFitness (fun k a ↦ r k a + C k)
  have hlip2 : ∃ L : ℝ≥0, LipschitzOnWith L (expectedPayoffFitness r) (JointSimplex A) :=
    lipschitzOnWith_expectedPayoffFitness r
  simp only [isAttractingMutationLimit_def]
  constructor
  · rintro ⟨hx, hlim⟩
    refine ⟨hx, fun c hc ε hε ↦ ?_⟩
    obtain ⟨M₀, hM₀, hM⟩ := hlim c hc ε hε
    refine ⟨M₀, hM₀, fun M hMpos hMlt ↦ ?_⟩
    obtain ⟨xM, hfc, heq, hdist, hgas⟩ := hM M hMpos hMlt
    refine ⟨xM, hlip2, (isRMDEquilibrium_expectedPayoffFitness_add_const_iff _ _ _ _ _).1 heq,
      hdist, (isRMDGloballyAsympStable_expectedPayoffFitness_add_const_iff _ _ _ _ hfc hlip2 xM).1
        hgas⟩
  · rintro ⟨hx, hlim⟩
    refine ⟨hx, fun c hc ε hε ↦ ?_⟩
    obtain ⟨M₀, hM₀, hM⟩ := hlim c hc ε hε
    refine ⟨M₀, hM₀, fun M hMpos hMlt ↦ ?_⟩
    obtain ⟨xM, hfc, heq, hdist, hgas⟩ := hM M hMpos hMlt
    refine ⟨xM, hlip1, (isRMDEquilibrium_expectedPayoffFitness_add_const_iff _ _ _ _ _).2 heq,
      hdist, (isRMDGloballyAsympStable_expectedPayoffFitness_add_const_iff _ _ _ _ hlip1 hfc xM).2
        hgas⟩

/-- Every finite normal-form game admits a player-dependent constant shift making all payoffs
nonnegative. -/
theorem exists_nonneg_payoff_shift {ι : Type*} [Finite ι] {A : ι → Type*}
    [∀ i, Finite (A i)] (r : ι → (∀ j, A j) → ℝ) :
    ∃ C : ι → ℝ, ∀ i a, 0 ≤ r i a + C i := by
  classical
  have := Fintype.ofFinite ι
  have := fun i ↦ Fintype.ofFinite (A i)
  refine ⟨fun i ↦ ∑ a : ∀ j, A j, |r i a|, fun i a ↦ ?_⟩
  have hle : |r i a| ≤ ∑ b : ∀ j, A j, |r i b| :=
    Finset.single_le_sum (fun b _ ↦ abs_nonneg (r i b)) (Finset.mem_univ a)
  linarith [neg_abs_le (r i a)]

end PayoffShiftInvariance

/-! ### 3. MBL-DPU update rule and induced Markov kernels -/

section MBLDPU

private lemma finset_sum_measure_apply {α β : Type*} [MeasurableSpace β]
    (s : Finset α) (μ : α → Measure β) (t : Set β) :
    (∑ a ∈ s, μ a) t = ∑ a ∈ s, μ a t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]

private lemma integrable_finset_sum_measure' {α β F : Type*} [MeasurableSpace β]
    [NormedAddCommGroup F] (s : Finset α) (μ : α → Measure β) (g : β → F)
    (h : ∀ a ∈ s, Integrable g (μ a)) :
    Integrable g (∑ a ∈ s, μ a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using integrable_zero_measure
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact integrable_add_measure.2
      ⟨h a (Finset.mem_insert_self a s),
        ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)⟩

private lemma integral_finset_sum_measure' {α β F : Type*} [MeasurableSpace β]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset α) (μ : α → Measure β) (g : β → F)
    (h : ∀ a ∈ s, Integrable g (μ a)) :
    ∫ y, g y ∂(∑ a ∈ s, μ a) = ∑ a ∈ s, ∫ y, g y ∂(μ a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure (h a (Finset.mem_insert_self a s))
        (integrable_finset_sum_measure' s μ g fun b hb ↦ h b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)]

private lemma continuous_finset_prod' {α β : Type*} [TopologicalSpace α]
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun x ↦ ∏ b ∈ s, f b x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using continuous_const
  | insert b s hb ih =>
    have hfun : (fun x ↦ ∏ c ∈ insert b s, f c x) =
        fun x ↦ f b x * ∏ c ∈ s, f c x := funext fun x ↦ Finset.prod_insert hb
    rw [hfun]
    exact (hf b (Finset.mem_insert_self b s)).mul
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

/-- Rescaled one-step increment $H_{ih}(x, a)$ of MBL-DPU when the realized pure action profile is
`a`. Notice this expression is independent of the learning rate $\theta$. -/
noncomputable def mblDPUIncrement {ι : Type*} {A : ι → Type*} (r : ι → (∀ j, A j) → ℝ)
    (M : ι → ℝ) (c : ∀ i, A i → ℝ) (x : ∀ i, A i → ℝ) (a : ∀ j, A j) (i : ι) (h : A i) : ℝ :=
  by
    classical
    exact (if h = a i then (1 - x i h) * r i a else -x i h * r i a) + M i * (c i h - x i h)

/-- Evaluation of `mblDPUIncrement` on the selected action `h = a i`. -/
@[simp]
theorem mblDPUIncrement_apply_eq {ι : Type*} {A : ι → Type*} (r : ι → (∀ j, A j) → ℝ)
    (M : ι → ℝ) (c x : ∀ i, A i → ℝ) (a : ∀ j, A j) (i : ι) :
    mblDPUIncrement r M c x a i (a i) =
      (1 - x i (a i)) * r i a + M i * (c i (a i) - x i (a i)) := by
  classical
  simp [mblDPUIncrement]

/-- Evaluation of `mblDPUIncrement` on an unselected action `h ≠ a i`. -/
theorem mblDPUIncrement_apply_ne {ι : Type*} {A : ι → Type*} (r : ι → (∀ j, A j) → ℝ)
    (M : ι → ℝ) (c x : ∀ i, A i → ℝ) (a : ∀ j, A j) {i : ι} {h : A i} (hh : h ≠ a i) :
    mblDPUIncrement r M c x a i h =
      -x i h * r i a + M i * (c i h - x i h) := by
  classical
  simp [mblDPUIncrement, hh]

/-- Unified indicator expression for `mblDPUIncrement`. -/
theorem mblDPUIncrement_apply {ι : Type*} {A : ι → Type*} [∀ i, DecidableEq (A i)]
    (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) (c x : ∀ i, A i → ℝ) (a : ∀ j, A j)
    (i : ι) (h : A i) :
    mblDPUIncrement r M c x a i h =
      ((if h = a i then (1 : ℝ) else 0) - x i h) * r i a + M i * (c i h - x i h) := by
  by_cases hh : h = a i
  · subst hh
    simp [mblDPUIncrement_apply_eq]
  · simp [mblDPUIncrement_apply_ne r M c x a hh, hh]

/-- Mass conservation for `mblDPUIncrement`: for any `x, c ∈ JointSimplex A`, the coordinate
increments of each player sum to $0$. -/
theorem sum_mblDPUIncrement_eq_zero {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) {c x : ∀ i, A i → ℝ}
    (hc : c ∈ JointSimplex A) (hx : x ∈ JointSimplex A) (a : ∀ j, A j) (i : ι) :
    ∑ h : A i, mblDPUIncrement r M c x a i h = 0 := by
  classical
  have hsum :
      ∑ h : A i, mblDPUIncrement r M c x a i h =
        (∑ h : A i, (if h = a i then (1 : ℝ) else 0) - ∑ h : A i, x i h) * r i a +
          M i * (∑ h : A i, c i h - ∑ h : A i, x i h) := by
    simp only [mblDPUIncrement_apply, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hsum, Finset.sum_ite_eq' Finset.univ (a i), ite_eq_left (Finset.mem_univ _),
    JointSimplex.sum_eq_one hx i, JointSimplex.sum_eq_one hc i]
  ring

/-- Continuity of `mblDPUIncrement` in the mixed strategy profile `x` for each fixed pure action
profile `a`. -/
theorem continuous_mblDPUIncrement {ι : Type*} {A : ι → Type*} (r : ι → (∀ j, A j) → ℝ)
    (M : ι → ℝ) (c : ∀ i, A i → ℝ) (a : ∀ j, A j) :
    Continuous (fun x : ∀ i, A i → ℝ ↦ mblDPUIncrement r M c x a) := by
  classical
  refine continuous_pi fun i ↦ continuous_pi fun h ↦ ?_
  have hcoord : Continuous (fun x : ∀ j, A j → ℝ ↦ x i h) :=
    (continuous_apply h).comp (continuous_apply i : Continuous fun x : ∀ j, A j → ℝ ↦ x i)
  by_cases hh : h = a i
  · subst hh
    simp only [mblDPUIncrement_apply_eq]
    exact ((continuous_const.sub hcoord).mul continuous_const).add
      (continuous_const.mul (continuous_const.sub hcoord))
  · simp only [mblDPUIncrement_apply_ne r M c _ a hh]
    exact (hcoord.neg.mul continuous_const).add
      (continuous_const.mul (continuous_const.sub hcoord))

/-- One-step direct policy update of MBL-DPU for learning rate `θ`, state `x`, and realized pure
action profile `a`. -/
noncomputable def mblDPUStep {ι : Type*} {A : ι → Type*} (r : ι → (∀ j, A j) → ℝ)
    (M : ι → ℝ) (c : ∀ i, A i → ℝ) (θ : ℝ) (x : ∀ i, A i → ℝ) (a : ∀ j, A j) :
    ∀ i, A i → ℝ :=
  x + θ • mblDPUIncrement r M c x a

/-- Definitional equality for `mblDPUStep`. -/
theorem mblDPUStep_def {ι : Type*} {A : ι → Type*} (r : ι → (∀ j, A j) → ℝ)
    (M : ι → ℝ) (c : ∀ i, A i → ℝ) (θ : ℝ) (x : ∀ i, A i → ℝ) (a : ∀ j, A j) :
    mblDPUStep r M c θ x a = x + θ • mblDPUIncrement r M c x a :=
  rfl

/-- Coordinate evaluation of `mblDPUStep` on the chosen action `h = a i`. -/
@[simp]
theorem mblDPUStep_apply_eq {ι : Type*} {A : ι → Type*} (r : ι → (∀ j, A j) → ℝ)
    (M : ι → ℝ) (c x : ∀ i, A i → ℝ) (θ : ℝ) (a : ∀ j, A j) (i : ι) :
    mblDPUStep r M c θ x a i (a i) =
      x i (a i) + θ * (1 - x i (a i)) * r i a + θ * M i * (c i (a i) - x i (a i)) := by
  simp only [mblDPUStep, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mblDPUIncrement_apply_eq]
  ring

/-- Coordinate evaluation of `mblDPUStep` on an unchosen action `h ≠ a i`. -/
theorem mblDPUStep_apply_ne {ι : Type*} {A : ι → Type*} (r : ι → (∀ j, A j) → ℝ)
    (M : ι → ℝ) (c x : ∀ i, A i → ℝ) (θ : ℝ) (a : ∀ j, A j) {i : ι} {h : A i}
    (hh : h ≠ a i) :
    mblDPUStep r M c θ x a i h =
      x i h - θ * x i h * r i a + θ * M i * (c i h - x i h) := by
  simp only [mblDPUStep, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mblDPUIncrement_apply_ne r M c x a hh]
  ring

/-- For $\theta \neq 0$, the rescaled one-step displacement of `mblDPUStep` recovers
`mblDPUIncrement`, independently of $\theta$. -/
theorem inv_smul_mblDPUStep_sub {ι : Type*} {A : ι → Type*} (r : ι → (∀ j, A j) → ℝ)
    (M : ι → ℝ) (c x : ∀ i, A i → ℝ) {θ : ℝ} (hθ : θ ≠ 0) (a : ∀ j, A j) :
    θ⁻¹ • (mblDPUStep r M c θ x a - x) = mblDPUIncrement r M c x a := by
  simp only [mblDPUStep, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hθ, one_smul]

/-- At zero mutation (`M = 0`), MBL-DPU reduces identically to Cross learning. -/
theorem mblDPUStep_zero_mutation {ι : Type*} {A : ι → Type*} [∀ i, DecidableEq (A i)]
    (r : ι → (∀ j, A j) → ℝ) (c x : ∀ i, A i → ℝ) (θ : ℝ) (a : ∀ j, A j) (i : ι) (h : A i) :
    mblDPUStep r (fun _ ↦ 0) c θ x a i h =
      if h = a i then x i h + θ * (1 - x i h) * r i a else x i h - θ * x i h * r i a := by
  by_cases hh : h = a i
  · subst hh
    simp [mblDPUStep_apply_eq]
  · simp [mblDPUStep_apply_ne r _ c x θ a hh, hh]

/-- Continuity of `mblDPUStep` in `x` for each fixed action profile `a`. -/
theorem continuous_mblDPUStep {ι : Type*} {A : ι → Type*} (r : ι → (∀ j, A j) → ℝ)
    (M : ι → ℝ) (c : ∀ i, A i → ℝ) (θ : ℝ) (a : ∀ j, A j) :
    Continuous (fun x : ∀ i, A i → ℝ ↦ mblDPUStep r M c θ x a) :=
  continuous_id.add
    (Continuous.const_smul (continuous_mblDPUIncrement r M c a) θ)

/-- Simplex invariance of MBL-DPU: if payoffs satisfy $0 \le r_i(a) \le C$, mutation rates satisfy
$0 \le M_i \le \overline{M}$, and $0 \le \theta$ satisfies $\theta (C + \overline{M}) \le 1$, then
`mblDPUStep` maps `JointSimplex A` into itself. -/
theorem mblDPUStep_mem_jointSimplex {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    {r : ι → (∀ j, A j) → ℝ} {M : ι → ℝ} {c x : ∀ i, A i → ℝ} {C Mbar θ : ℝ}
    (hr_nonneg : ∀ i a, 0 ≤ r i a) (hr_le : ∀ i a, r i a ≤ C)
    (hM_nonneg : ∀ i, 0 ≤ M i) (hM_le : ∀ i, M i ≤ Mbar)
    (hθ_nonneg : 0 ≤ θ) (hθ_le : θ * (C + Mbar) ≤ 1)
    (hc : c ∈ JointSimplex A) (hx : x ∈ JointSimplex A) (a : ∀ j, A j) :
    mblDPUStep r M c θ x a ∈ JointSimplex A := by
  intro i
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hxh0 : 0 ≤ x i h := JointSimplex.nonneg hx i h
    have hxh1 : x i h ≤ 1 := JointSimplex.le_one hx i h
    have hch0 : 0 ≤ c i h := JointSimplex.nonneg hc i h
    have hr0 : 0 ≤ r i a := hr_nonneg i a
    have hM0 : 0 ≤ M i := hM_nonneg i
    have hC0 : 0 ≤ C := hr0.trans (hr_le i a)
    by_cases hh : h = a i
    · subst hh
      rw [mblDPUStep_apply_eq]
      have hθM : θ * M i ≤ 1 := by
        calc
          θ * M i ≤ θ * (C + Mbar) :=
            mul_le_mul_of_nonneg_left (by linarith [hM_le i]) hθ_nonneg
          _ ≤ 1 := hθ_le
      have hdecomp :
          x i (a i) + θ * (1 - x i (a i)) * r i a + θ * M i * (c i (a i) - x i (a i)) =
            x i (a i) * (1 - θ * M i) + θ * (1 - x i (a i)) * r i a + θ * M i * c i (a i) := by
        ring
      rw [hdecomp]
      have h1 : 0 ≤ x i (a i) * (1 - θ * M i) := mul_nonneg hxh0 (by linarith)
      have h2 : 0 ≤ θ * (1 - x i (a i)) * r i a :=
        mul_nonneg (mul_nonneg hθ_nonneg (by linarith)) hr0
      have h3 : 0 ≤ θ * M i * c i (a i) := mul_nonneg (mul_nonneg hθ_nonneg hM0) hch0
      linarith
    · rw [mblDPUStep_apply_ne r M c x θ a hh]
      have hθrM : θ * (r i a + M i) ≤ 1 := by
        calc
          θ * (r i a + M i) ≤ θ * (C + Mbar) :=
            mul_le_mul_of_nonneg_left (add_le_add (hr_le i a) (hM_le i)) hθ_nonneg
          _ ≤ 1 := hθ_le
      have hdecomp :
          x i h - θ * x i h * r i a + θ * M i * (c i h - x i h) =
            x i h * (1 - θ * (r i a + M i)) + θ * M i * c i h := by
        ring
      rw [hdecomp]
      have h1 : 0 ≤ x i h * (1 - θ * (r i a + M i)) := mul_nonneg hxh0 (by linarith)
      have h2 : 0 ≤ θ * M i * c i h := mul_nonneg (mul_nonneg hθ_nonneg hM0) hch0
      linarith
  · simp only [mblDPUStep, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, JointSimplex.sum_eq_one hx i, sum_mblDPUIncrement_eq_zero r M hc hx a i,
      mul_zero, add_zero]

/-- Product sampling probability of pure action profile `a` under the projected mixed strategy
profile `jointSimplexProj x`. On `JointSimplex A`, this equals `∏ j, x j (a j)` verbatim. -/
noncomputable def actionProfileProb {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (x : ∀ i, A i → ℝ) (a : ∀ j, A j) : ℝ :=
  ∏ j : ι, jointSimplexProj x j (a j)

/-- Definitional equality for `actionProfileProb`. -/
theorem actionProfileProb_def {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (x : ∀ i, A i → ℝ) (a : ∀ j, A j) :
    actionProfileProb x a = ∏ j : ι, jointSimplexProj x j (a j) :=
  rfl

/-- On `JointSimplex A`, `actionProfileProb x a` equals the exact product `∏ j, x j (a j)`. -/
@[simp]
theorem actionProfileProb_eq_of_mem {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {x : ∀ i, A i → ℝ}
    (hx : x ∈ JointSimplex A) (a : ∀ j, A j) :
    actionProfileProb x a = ∏ j : ι, x j (a j) := by
  simp only [actionProfileProb, jointSimplexProj_eq_self hx]

/-- Nonnegativity of `actionProfileProb` everywhere on $\prod_i \mathbb{R}^{A_i}$. -/
theorem actionProfileProb_nonneg {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (x : ∀ i, A i → ℝ) (a : ∀ j, A j) :
    0 ≤ actionProfileProb x a :=
  Finset.prod_nonneg fun j _ ↦ JointSimplex.nonneg (jointSimplexProj_mem x) j (a j)

/-- Unit total probability mass of `actionProfileProb` over all pure action profiles. -/
@[simp]
theorem sum_actionProfileProb_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (x : ∀ i, A i → ℝ) :
    ∑ a : ∀ j, A j, actionProfileProb x a = 1 := by
  simp only [actionProfileProb]
  rw [← Fintype.prod_sum (fun j h ↦ jointSimplexProj x j h)]
  exact Finset.prod_eq_one fun j _ ↦ JointSimplex.sum_eq_one (jointSimplexProj_mem x) j

/-- Continuity of `actionProfileProb` in `x`. -/
theorem continuous_actionProfileProb {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (a : ∀ j, A j) :
    Continuous (fun x : ∀ i, A i → ℝ ↦ actionProfileProb x a) :=
  continuous_finset_prod' Finset.univ (fun j x ↦ jointSimplexProj x j (a j)) fun j _ ↦
    ((continuous_apply (a j)).comp
      (continuous_apply j : Continuous fun y : ∀ i, A i → ℝ ↦ y j)).comp
        (lipschitzWith_jointSimplexProj (ι := ι) (A := A)).continuous

/-- Time-homogeneous Markov transition kernel of MBL-DPU on
$\prod_{i \in \iota} \mathbb{R}^{A_i}$. At every `x ∈ JointSimplex A`, each pure action profile `a`
is sampled with exact product probability `∏ j, x j (a j)` and transitions to
`mblDPUStep r M c θ x a`. -/
noncomputable def mblDPUKernel {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) (c : ∀ i, A i → ℝ) (θ : ℝ) :
    Kernel (∀ i, A i → ℝ) (∀ i, A i → ℝ) where
  toFun x :=
    ∑ a : ∀ j, A j,
      ENNReal.ofReal (actionProfileProb x a) • Measure.dirac (mblDPUStep r M c θ x a)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hfun :
        (fun x : ∀ i, A i → ℝ ↦
            (∑ a : ∀ j, A j,
              ENNReal.ofReal (actionProfileProb x a) • Measure.dirac (mblDPUStep r M c θ x a)) s) =
          fun x ↦ ∑ a : ∀ j, A j,
            ENNReal.ofReal (actionProfileProb x a) * s.indicator 1 (mblDPUStep r M c θ x a) := by
      ext x
      rw [finset_sum_measure_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [Measure.dirac_apply' _ hs]
    rw [hfun]
    refine Finset.measurable_sum _ fun a _ ↦ ?_
    have hm1 : Measurable fun x : ∀ i, A i → ℝ ↦ ENNReal.ofReal (actionProfileProb x a) :=
      ENNReal.measurable_ofReal.comp (continuous_actionProfileProb a).measurable
    have hm2 : Measurable fun x : ∀ i, A i → ℝ ↦ s.indicator (1 : (∀ i, A i → ℝ) → ℝ≥0∞)
        (mblDPUStep r M c θ x a) :=
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator hs).comp
        (continuous_mblDPUStep r M c θ a).measurable
    exact hm1.mul hm2

/-- Evaluation of `mblDPUKernel` at any `x`. -/
@[simp]
theorem mblDPUKernel_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) (c : ∀ i, A i → ℝ) (θ : ℝ) (x : ∀ i, A i → ℝ) :
    mblDPUKernel r M c θ x =
      ∑ a : ∀ j, A j,
        ENNReal.ofReal (actionProfileProb x a) • Measure.dirac (mblDPUStep r M c θ x a) :=
  rfl

/-- On `JointSimplex A`, `mblDPUKernel` uses the exact product weights `∏ j, x j (a j)`. -/
theorem mblDPUKernel_apply_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) (c : ∀ i, A i → ℝ) (θ : ℝ) {x : ∀ i, A i → ℝ}
    (hx : x ∈ JointSimplex A) :
    mblDPUKernel r M c θ x =
      ∑ a : ∀ j, A j,
        ENNReal.ofReal (∏ j : ι, x j (a j)) • Measure.dirac (mblDPUStep r M c θ x a) := by
  simp only [mblDPUKernel_apply, actionProfileProb_eq_of_mem hx]

/-- `mblDPUKernel` is a Markov kernel. -/
instance instIsMarkovKernelMblDPUKernel {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) (c : ∀ i, A i → ℝ) (θ : ℝ) :
    IsMarkovKernel (mblDPUKernel r M c θ) where
  isProbabilityMeasure x := by
    refine ⟨?_⟩
    rw [mblDPUKernel_apply, finset_sum_measure_apply]
    have hterms :
        ∑ a : ∀ j, A j,
            (ENNReal.ofReal (actionProfileProb x a) • Measure.dirac (mblDPUStep r M c θ x a))
              Set.univ =
          ∑ a : ∀ j, A j, ENNReal.ofReal (actionProfileProb x a) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp
    rw [hterms, ← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ actionProfileProb_nonneg x a),
      sum_actionProfileProb_eq_one, ENNReal.ofReal_one]

/-- Almost-sure simplex preservation of `mblDPUKernel` under the small-step bound
$\theta (C + \overline{M}) \le 1$. -/
theorem mblDPUKernel_ae_mem_jointSimplex {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {r : ι → (∀ j, A j) → ℝ} {M : ι → ℝ} {c : ∀ i, A i → ℝ} {C Mbar θ : ℝ}
    (hr_nonneg : ∀ i a, 0 ≤ r i a) (hr_le : ∀ i a, r i a ≤ C)
    (hM_nonneg : ∀ i, 0 ≤ M i) (hM_le : ∀ i, M i ≤ Mbar)
    (hθ_nonneg : 0 ≤ θ) (hθ_le : θ * (C + Mbar) ≤ 1)
    (hc : c ∈ JointSimplex A) {x : ∀ i, A i → ℝ} (hx : x ∈ JointSimplex A) :
    ∀ᵐ y ∂(mblDPUKernel r M c θ x), y ∈ JointSimplex A := by
  rw [ae_iff, mblDPUKernel_apply]
  have hmeas : MeasurableSet {y : ∀ i, A i → ℝ | y ∉ JointSimplex A} :=
    (isClosed_jointSimplex A).measurableSet.compl
  rw [finset_sum_measure_apply]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have hmem : mblDPUStep r M c θ x a ∈ JointSimplex A :=
    mblDPUStep_mem_jointSimplex hr_nonneg hr_le hM_nonneg hM_le hθ_nonneg hθ_le hc hx a
  have hnot : mblDPUStep r M c θ x a ∉ {y : ∀ i, A i → ℝ | y ∉ JointSimplex A} := by
    simpa only [Set.mem_ofPred_eq, not_not] using hmem
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hmeas,
    Set.indicator_of_notMem hnot, mul_zero]

/-- Every function into a normed space is integrable against the finitely supported measure
`mblDPUKernel r M c θ x`. -/
theorem integrable_mblDPUKernel {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {F : Type*} [NormedAddCommGroup F]
    (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) (c : ∀ i, A i → ℝ) (θ : ℝ)
    (x : ∀ i, A i → ℝ) (g : (∀ i, A i → ℝ) → F) :
    Integrable g (mblDPUKernel r M c θ x) := by
  rw [mblDPUKernel_apply]
  refine integrable_finset_sum_measure' Finset.univ _ g fun a _ ↦ ?_
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Exact finite-sum evaluation of Bochner integrals against `mblDPUKernel r M c θ x`. -/
theorem integral_mblDPUKernel {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) (c : ∀ i, A i → ℝ) (θ : ℝ)
    (x : ∀ i, A i → ℝ) (g : (∀ i, A i → ℝ) → F) :
    ∫ y, g y ∂(mblDPUKernel r M c θ x) =
      ∑ a : ∀ j, A j, actionProfileProb x a • g (mblDPUStep r M c θ x a) := by
  rw [mblDPUKernel_apply, integral_finset_sum_measure' Finset.univ _ g
    (fun a _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (actionProfileProb_nonneg x a),
    integral_dirac]

/-- The Euclidean-space image of `JointSimplex A` inside `EuclideanSpace ℝ (Σ i, A i)` under the
canonical continuous linear equivalence `toEuclideanJoint`. -/
noncomputable def euclidJointSimplex {ι : Type*} (A : ι → Type*) [∀ i, Fintype (A i)] :
    Set (EuclideanSpace ℝ (Σ i, A i)) :=
  toEuclideanJoint '' JointSimplex A

/-- Membership characterization for `euclidJointSimplex`. -/
@[simp, grind =]
theorem mem_euclidJointSimplex_iff {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    {u : EuclideanSpace ℝ (Σ i, A i)} :
    u ∈ euclidJointSimplex A ↔ toEuclideanJoint.symm u ∈ JointSimplex A := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hx
  · intro hx
    exact ⟨toEuclideanJoint.symm u, hx, toEuclideanJoint.apply_symm_apply u⟩

/-- The MBL-DPU transition kernel conjugated onto `EuclideanSpace ℝ (Σ i, A i)` via
`toEuclideanJoint`. -/
noncomputable def mblDPUKernelEuclid {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) (c : ∀ i, A i → ℝ) (θ : ℝ) :
    Kernel (EuclideanSpace ℝ (Σ i, A i)) (EuclideanSpace ℝ (Σ i, A i)) :=
  ((mblDPUKernel r M c θ).comap toEuclideanJoint.symm
      toEuclideanJoint.symm.continuous.measurable).map toEuclideanJoint

/-- `mblDPUKernelEuclid` is a Markov kernel. -/
instance instIsMarkovKernelMblDPUKernelEuclid {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) (c : ∀ i, A i → ℝ) (θ : ℝ) :
    IsMarkovKernel (mblDPUKernelEuclid r M c θ) := by
  dsimp only [mblDPUKernelEuclid]
  exact Kernel.IsMarkovKernel.map _ toEuclideanJoint.continuous.measurable

/-- Explicit finite-sum Dirac formula for `mblDPUKernelEuclid`. -/
theorem mblDPUKernelEuclid_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) (c : ∀ i, A i → ℝ) (θ : ℝ)
    (u : EuclideanSpace ℝ (Σ i, A i)) :
    mblDPUKernelEuclid r M c θ u =
      ∑ a : ∀ j, A j,
        ENNReal.ofReal (actionProfileProb (toEuclideanJoint.symm u) a) •
          Measure.dirac (toEuclideanJoint (mblDPUStep r M c θ (toEuclideanJoint.symm u) a)) := by
  have hm : Measurable (toEuclideanJoint : (∀ i, A i → ℝ) → EuclideanSpace ℝ (Σ i, A i)) :=
    toEuclideanJoint.continuous.measurable
  rw [mblDPUKernelEuclid, Kernel.map_apply _ hm, Kernel.comap_apply, mblDPUKernel_apply]
  ext s hs
  rw [Measure.map_apply hm hs, finset_sum_measure_apply, finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hmem : toEuclideanJoint (mblDPUStep r M c θ (toEuclideanJoint.symm u) a) ∈ s
  · simp [Measure.dirac_apply' _ (hm hs), Measure.dirac_apply' _ hs, hmem]
  · simp [Measure.dirac_apply' _ (hm hs), Measure.dirac_apply' _ hs, hmem]

/-- Almost-sure preservation of `euclidJointSimplex A` by `mblDPUKernelEuclid`. -/
theorem mblDPUKernelEuclid_ae_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {r : ι → (∀ j, A j) → ℝ} {M : ι → ℝ} {c : ∀ i, A i → ℝ} {C Mbar θ : ℝ}
    (hr_nonneg : ∀ i a, 0 ≤ r i a) (hr_le : ∀ i a, r i a ≤ C)
    (hM_nonneg : ∀ i, 0 ≤ M i) (hM_le : ∀ i, M i ≤ Mbar)
    (hθ_nonneg : 0 ≤ θ) (hθ_le : θ * (C + Mbar) ≤ 1)
    (hc : c ∈ JointSimplex A) {u : EuclideanSpace ℝ (Σ i, A i)}
    (hu : u ∈ euclidJointSimplex A) :
    ∀ᵐ v ∂(mblDPUKernelEuclid r M c θ u), v ∈ euclidJointSimplex A := by
  rw [ae_iff, mblDPUKernelEuclid_apply]
  have hmeas : MeasurableSet {v : EuclideanSpace ℝ (Σ i, A i) | v ∉ euclidJointSimplex A} :=
    ((isCompact_jointSimplex A).image toEuclideanJoint.continuous).isClosed.measurableSet.compl
  rw [finset_sum_measure_apply]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have hmem_x : toEuclideanJoint.symm u ∈ JointSimplex A := (mem_euclidJointSimplex_iff).1 hu
  have hmem : toEuclideanJoint (mblDPUStep r M c θ (toEuclideanJoint.symm u) a) ∈
      euclidJointSimplex A :=
    ⟨_, mblDPUStep_mem_jointSimplex hr_nonneg hr_le hM_nonneg hM_le hθ_nonneg hθ_le hc hmem_x a,
      rfl⟩
  have hnot : toEuclideanJoint (mblDPUStep r M c θ (toEuclideanJoint.symm u) a) ∉
      {v : EuclideanSpace ℝ (Σ i, A i) | v ∉ euclidJointSimplex A} := by
    simpa only [Set.mem_ofPred_eq, not_not] using hmem
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hmeas,
    Set.indicator_of_notMem hnot, mul_zero]

/-- Every function into a normed space is integrable against `mblDPUKernelEuclid r M c θ u`. -/
theorem integrable_mblDPUKernelEuclid {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {F : Type*} [NormedAddCommGroup F]
    (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) (c : ∀ i, A i → ℝ) (θ : ℝ)
    (u : EuclideanSpace ℝ (Σ i, A i)) (g : EuclideanSpace ℝ (Σ i, A i) → F) :
    Integrable g (mblDPUKernelEuclid r M c θ u) := by
  rw [mblDPUKernelEuclid_apply]
  refine integrable_finset_sum_measure' Finset.univ _ g fun a _ ↦ ?_
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Exact finite-sum evaluation of Bochner integrals against `mblDPUKernelEuclid r M c θ u`. -/
theorem integral_mblDPUKernelEuclid {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) (c : ∀ i, A i → ℝ) (θ : ℝ)
    (u : EuclideanSpace ℝ (Σ i, A i)) (g : EuclideanSpace ℝ (Σ i, A i) → F) :
    ∫ v, g v ∂(mblDPUKernelEuclid r M c θ u) =
      ∑ a : ∀ j, A j,
        actionProfileProb (toEuclideanJoint.symm u) a •
          g (toEuclideanJoint (mblDPUStep r M c θ (toEuclideanJoint.symm u) a)) := by
  rw [mblDPUKernelEuclid_apply, integral_finset_sum_measure' Finset.univ _ g
    (fun a _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_smul_measure,
    ENNReal.toReal_ofReal (actionProfileProb_nonneg (toEuclideanJoint.symm u) a),
    integral_dirac]

end MBLDPU

/-! ### 4. MBL with logistic choice (MBL-LC) and modified-payoff equivalence -/

section MBLLC

/-- Boltzmann (multinomial logistic choice) policy induced by action-value vector `Q` and inverse
temperature $\tau$. -/
noncomputable def boltzmannPolicy {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    (τ : ℝ) (Q : ∀ i, A i → ℝ) (i : ι) (h : A i) : ℝ :=
  Real.exp (τ * Q i h) / ∑ k : A i, Real.exp (τ * Q i k)

/-- Definitional equality for `boltzmannPolicy`. -/
theorem boltzmannPolicy_def {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    (τ : ℝ) (Q : ∀ i, A i → ℝ) (i : ι) (h : A i) :
    boltzmannPolicy τ Q i h = Real.exp (τ * Q i h) / ∑ k : A i, Real.exp (τ * Q i k) :=
  rfl

/-- Coordinate evaluation of `boltzmannPolicy`. -/
@[simp]
theorem boltzmannPolicy_apply {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    (τ : ℝ) (Q : ∀ i, A i → ℝ) (i : ι) (h : A i) :
    boltzmannPolicy τ Q i h = Real.exp (τ * Q i h) / ∑ k : A i, Real.exp (τ * Q i k) :=
  rfl

/-- For every $\tau \in \mathbb{R}$ and action-value profile `Q`, `boltzmannPolicy τ Q` belongs to
the relative interior `JointSimplexInterior A`. -/
theorem boltzmannPolicy_mem_jointSimplexInterior {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (τ : ℝ) (Q : ∀ i, A i → ℝ) :
    boltzmannPolicy τ Q ∈ JointSimplexInterior A := by
  have hZpos : ∀ i, 0 < ∑ k : A i, Real.exp (τ * Q i k) := fun i ↦
    Finset.sum_pos (fun k _ ↦ Real.exp_pos _) Finset.univ_nonempty
  refine ⟨fun i ↦ ⟨fun h ↦ div_nonneg (Real.exp_pos _).le (hZpos i).le, ?_⟩,
    fun i h ↦ div_pos (Real.exp_pos _) (hZpos i)⟩
  simp only [boltzmannPolicy_apply, ← Finset.sum_div]
  exact div_self (hZpos i).ne'

/-- Single-action Q-value increment $\Delta Q_{i a_i}$ of MBL-LC. -/
noncomputable def mblLCQDelta {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) (c : ∀ i, A i → ℝ) (θ β τ : ℝ)
    (Q : ∀ i, A i → ℝ) (a : ∀ j, A j) (i : ι) : ℝ :=
  let xih := boltzmannPolicy τ Q i (a i)
  min (β / xih) 1 * θ * (r i a + M i * (c i (a i) / xih))

/-- One-step action-value update of MBL-LC: only the chosen action `a i` of each player `i` is
updated by `mblLCQDelta`. -/
noncomputable def mblLCQUpdate {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) (c : ∀ i, A i → ℝ) (θ β τ : ℝ)
    (Q : ∀ i, A i → ℝ) (a : ∀ j, A j) (i : ι) (h : A i) : ℝ :=
  by
    classical
    exact if h = a i then Q i h + mblLCQDelta r M c θ β τ Q a i else Q i h

/-- Effective modified payoff
$\tilde{r} = \frac{x (e^{\tau \Delta} - 1)}{x (e^{\tau \Delta} - 1) + 1}$ associated with a
single-action Boltzmann update. -/
noncomputable def mblLCEffectivePayoff (τ x Δ : ℝ) : ℝ :=
  x * (Real.exp (τ * Δ) - 1) / (x * (Real.exp (τ * Δ) - 1) + 1)

/-- Definitional equality for `mblLCEffectivePayoff`. -/
theorem mblLCEffectivePayoff_def (τ x Δ : ℝ) :
    mblLCEffectivePayoff τ x Δ =
      x * (Real.exp (τ * Δ) - 1) / (x * (Real.exp (τ * Δ) - 1) + 1) :=
  rfl

/-- Algebraic equivalence between a single-action Q-value update under Boltzmann logistic choice and
a direct Cross-type policy update with effective payoff `mblLCEffectivePayoff`. -/
theorem boltzmannPolicy_update_eq_modified_cross {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (τ : ℝ) (Q : ∀ i, A i → ℝ) (a : ∀ j, A j) (Δ : ι → ℝ) :
    let Q' : ∀ i, A i → ℝ := fun i h ↦ by classical exact if h = a i then Q i h + Δ i else Q i h
    let x := boltzmannPolicy τ Q
    let rTilde : ι → ℝ := fun i ↦ mblLCEffectivePayoff τ (x i (a i)) (Δ i)
    ∀ (i : ι) (h : A i),
      (h = a i → boltzmannPolicy τ Q' i h = x i h + (1 - x i h) * rTilde i) ∧
      (h ≠ a i → boltzmannPolicy τ Q' i h = x i h - x i h * rTilde i) := by
  classical
  intro Q' x rTilde i h
  set Z : ℝ := ∑ k : A i, Real.exp (τ * Q i k)
  have hZpos : 0 < Z := Finset.sum_pos (fun k _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hZne : Z ≠ 0 := hZpos.ne'
  set p : ℝ := x i (a i)
  have hp_eq : p = Real.exp (τ * Q i (a i)) / Z := rfl
  have hx_int : boltzmannPolicy τ Q ∈ JointSimplexInterior A :=
    boltzmannPolicy_mem_jointSimplexInterior τ Q
  have hp_pos : 0 < p := JointSimplexInterior.pos hx_int i (a i)
  have hp_le : p ≤ 1 := JointSimplex.le_one (JointSimplexInterior.mem_jointSimplex hx_int) i (a i)
  set E : ℝ := Real.exp (τ * Δ i)
  have hEpos : 0 < E := Real.exp_pos _
  have hDpos : 0 < p * (E - 1) + 1 := by
    have h1 : p * (E - 1) + 1 = (1 - p) + p * E := by ring
    rw [h1]
    have h2 : 0 ≤ 1 - p := by linarith
    have h3 : 0 < p * E := mul_pos hp_pos hEpos
    linarith
  have hDne : p * (E - 1) + 1 ≠ 0 := hDpos.ne'
  have hZ' : ∑ k : A i, Real.exp (τ * Q' i k) = Z * (p * (E - 1) + 1) := by
    have hsplit :
        ∑ k : A i, Real.exp (τ * Q' i k) =
          Real.exp (τ * Q' i (a i)) + ∑ k ∈ Finset.univ.erase (a i), Real.exp (τ * Q' i k) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ (a i))).symm
    have hsplit0 :
        Z = Real.exp (τ * Q i (a i)) + ∑ k ∈ Finset.univ.erase (a i), Real.exp (τ * Q i k) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ (a i))).symm
    have herase :
        ∑ k ∈ Finset.univ.erase (a i), Real.exp (τ * Q' i k) =
          ∑ k ∈ Finset.univ.erase (a i), Real.exp (τ * Q i k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : k ≠ a i := (Finset.mem_erase.1 hk).1
      simp [Q', hne]
    have hmain : Real.exp (τ * Q' i (a i)) = Real.exp (τ * Q i (a i)) * E := by
      simp only [Q', ↓reduceIte, mul_add, Real.exp_add, E]
    have hZp : Z * p = Real.exp (τ * Q i (a i)) := by
      rw [hp_eq, mul_div_cancel₀ _ hZne]
    rw [hsplit, herase, hmain]
    have hrhs : Z * (p * (E - 1) + 1) = (Z * p) * (E - 1) + Z := by ring
    rw [hrhs, hZp, hsplit0]
    ring
  have hDne' : x i (a i) * (Real.exp (τ * Δ i) - 1) + 1 ≠ 0 := hDne
  constructor
  · intro hh
    subst hh
    simp only [boltzmannPolicy_apply, hZ', rTilde, mblLCEffectivePayoff, p, E]
    have hnum : Real.exp (τ * Q' i (a i)) = Real.exp (τ * Q i (a i)) * Real.exp (τ * Δ i) := by
      simp only [Q', ↓reduceIte, mul_add, Real.exp_add]
    rw [hnum]
    have hZeq : Real.exp (τ * Q i (a i)) = x i (a i) * Z := by
      simp only [x, boltzmannPolicy_apply, Z]
      exact (div_mul_cancel₀ _ hZne).symm
    rw [hZeq]
    have hZ'eq : Z * (x i (a i) * (Real.exp (τ * Δ i) - 1) + 1) ≠ 0 := mul_ne_zero hZne hDne'
    rw [div_eq_iff hZ'eq]
    have hmul :
        (x i (a i) +
            (1 - x i (a i)) *
              (x i (a i) * (Real.exp (τ * Δ i) - 1) /
                (x i (a i) * (Real.exp (τ * Δ i) - 1) + 1))) *
          (Z * (x i (a i) * (Real.exp (τ * Δ i) - 1) + 1)) =
          Z * (x i (a i) * (x i (a i) * (Real.exp (τ * Δ i) - 1) + 1) +
            (1 - x i (a i)) * (x i (a i) * (Real.exp (τ * Δ i) - 1))) := by
      field_simp [hDne']
    rw [hmul]
    ring
  · intro hh
    simp only [boltzmannPolicy_apply, hZ', rTilde, mblLCEffectivePayoff, p, E]
    have hnum : Real.exp (τ * Q' i h) = Real.exp (τ * Q i h) := by
      simp [Q', hh]
    rw [hnum]
    have hZeq : Real.exp (τ * Q i h) = x i h * Z := by
      simp only [x, boltzmannPolicy_apply, Z]
      exact (div_mul_cancel₀ _ hZne).symm
    rw [hZeq]
    have hZ'eq : Z * (x i (a i) * (Real.exp (τ * Δ i) - 1) + 1) ≠ 0 := mul_ne_zero hZne hDne'
    rw [div_eq_iff hZ'eq]
    have hmul :
        (x i h -
            x i h *
              (x i (a i) * (Real.exp (τ * Δ i) - 1) /
                (x i (a i) * (Real.exp (τ * Δ i) - 1) + 1))) *
          (Z * (x i (a i) * (Real.exp (τ * Δ i) - 1) + 1)) =
          Z * (x i h * (x i (a i) * (Real.exp (τ * Δ i) - 1) + 1) -
            x i h * (x i (a i) * (Real.exp (τ * Δ i) - 1))) := by
      field_simp [hDne']
    rw [hmul]
    ring

/-- Specialization of `boltzmannPolicy_update_eq_modified_cross` to `mblLCQUpdate`. -/
theorem boltzmannPolicy_mblLCQUpdate_eq_modified_cross {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (r : ι → (∀ j, A j) → ℝ) (M : ι → ℝ) (c : ∀ i, A i → ℝ) (θ β τ : ℝ)
    (Q : ∀ i, A i → ℝ) (a : ∀ j, A j) (i : ι) (h : A i) :
    let x := boltzmannPolicy τ Q
    let rTilde := mblLCEffectivePayoff τ (x i (a i)) (mblLCQDelta r M c θ β τ Q a i)
    (h = a i → boltzmannPolicy τ (mblLCQUpdate r M c θ β τ Q a) i h =
      x i h + (1 - x i h) * rTilde) ∧
    (h ≠ a i → boltzmannPolicy τ (mblLCQUpdate r M c θ β τ Q a) i h =
      x i h - x i h * rTilde) :=
  boltzmannPolicy_update_eq_modified_cross τ Q a (mblLCQDelta r M c θ β τ Q a) i h

end MBLLC

end Papers.arxiv_2405_18190

end
