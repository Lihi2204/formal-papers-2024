module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Legacci, Panayotis Mertikopoulos,
   Christos H. Papadimitriou, Georgios Piliouras, Bary S. R. Pradelski, "No-regret learning in
   harmonic games: Extrapolation in the face of conflicting interests", arXiv:2412.20203 (v1),
   https://arxiv.org/abs/2412.20203. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.NashEquilibrium
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.Convex.NormedConvexDuality
public import TauCeti.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Definitions for `arXiv:2412.20203v1` (No-Regret Learning in Harmonic Games)

This module defines the foundational game-theoretic, normed-space, and harmonic-game primitives
shared across the formalization of Legacci, Mertikopoulos, Papadimitriou, Piliouras, and
Pradelski (2024), *"No-regret learning in harmonic games: Extrapolation in the face of conflicting
interests"* (`arXiv:2412.20203v1`).

All declarations live strictly in `namespace Papers.«arxiv-2412.20203»` and build directly on
canonical upstream carriers (`GameTheory`, `Convexity.StdSimplex`, `TauCeti.IsDualNormPair`, and
`PiLp 2`).

## Main declarations

- **Simplex and Euclidean strategy profiles**: `simplexSet`, `simplexSet_nonempty`,
  `simplexSet_convex`, `simplexSet_isClosed`, `simplexSet_isCompact`, `strategySpace`,
  `stdSimplexOfMemSimplexSet`, `weights_stdSimplexOfMemSimplexSet`.
- **Payoff fields and multilinear expectations** (`Body/Prelims.tex`, `eq:payfield`, `eq:payv`,
  `eq:Lips`): `playerPayoffField`, `payoffField`, `mixedPayoffVec`,
  `mixedPayoffVec_eq_inner_payoffField`, `mixedPayoff_eq_inner_payoffField`,
  `exists_payoffField_lipschitz`.
- **Nash equilibrium and variational inequality equivalence** (`eq:Nash`, `eq:VI`,
  `Prelims.tex:93`): `IsStrategyMixedNE`, `isStrategyMixedNE_iff_vi`,
  `isStrategyMixedNE_iff_support`, `isStrategyMixedNE_iff_isMixedNashEquilibrium`.
- **Dual norm profiles** (`App-Mirror.tex`, `Body/Prelims.tex`): `DualNormProfile`,
  `dualNormProfileEuclidean`, `l1Norm`, `lInfNorm`, `isDualNormPair_l1_lInf`,
  `dualNormProfileL1LInf`.
- **Harmonic games and strategic centers** (`def:harmonic`, `eq:harmonic`, `prop:harmonic-center`,
  `eq:harmonic-center`): `GameMeasure`, `measureMass`, `IsHarmonicWith`, `IsHarmonic`,
  `IsUniformHarmonic`, `IsStrategicCenter`.

## Source correspondence

- `Body/Prelims.tex:12-66` (`eq:payfield`, `eq:payv`, `eq:Lips`): `simplexSet`,
  `strategySpace`, `playerPayoffField`, `payoffField`, `mixedPayoffVec`,
  `mixedPayoff_eq_inner_payoffField`, `exists_payoffField_lipschitz`.
- `Body/Prelims.tex:73-94` (`eq:Nash`, `eq:VI`, support criterion): `IsStrategyMixedNE`,
  `isStrategyMixedNE_iff_vi`, `isStrategyMixedNE_iff_support`.
- `Body/Prelims.tex:115-141`, `Appendix/App-Harmonic.tex:28-36` (`def:harmonic`, `eq:harmonic`,
  `def:meas-comeas`): `GameMeasure`, `measureMass`, `IsHarmonicWith`, `IsHarmonic`,
  `IsUniformHarmonic`, `IsStrategicCenter`.
-/

public section

noncomputable section

open Finset Function Set
open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2412_20203

section SimplexStrategySpace

/-- Player $i$'s mixed strategy space $\mathcal{X}_i = \Delta(\mathcal{A}_i)$ embedded in
`EuclideanSpace ℝ (A i)`. -/
@[expose] def simplexSet (α : Type*) [Fintype α] : Set (EuclideanSpace ℝ α) :=
  {x | (∀ a, 0 ≤ x a) ∧ ∑ a, x a = 1}

/-- Unfolding formula for `simplexSet`. -/
theorem simplexSet_def (α : Type*) [Fintype α] :
    simplexSet α = {x | (∀ a, 0 ≤ x a) ∧ ∑ a, x a = 1} :=
  rfl

/-- Membership characterization for `simplexSet`. -/
@[simp, grind =]
theorem mem_simplexSet_iff {α : Type*} [Fintype α] {x : EuclideanSpace ℝ α} :
    x ∈ simplexSet α ↔ (∀ a, 0 ≤ x a) ∧ ∑ a, x a = 1 :=
  Iff.rfl

/-- Relative interior $\mathrm{relint}\Delta(\mathcal{A}_i)$ consisting of strictly positive
mixed strategies. -/
@[expose] def simplexInt (α : Type*) [Fintype α] : Set (EuclideanSpace ℝ α) :=
  {x ∈ simplexSet α | ∀ a, 0 < x a}

/-- Unfolding formula for `simplexInt`. -/
theorem simplexInt_def (α : Type*) [Fintype α] :
    simplexInt α = {x ∈ simplexSet α | ∀ a, 0 < x a} :=
  rfl

/-- Membership characterization for `simplexInt`. -/
@[simp, grind =]
theorem mem_simplexInt_iff {α : Type*} [Fintype α] {x : EuclideanSpace ℝ α} :
    x ∈ simplexInt α ↔ x ∈ simplexSet α ∧ ∀ a, 0 < x a :=
  Iff.rfl

/-- `simplexInt α ⊆ simplexSet α`. -/
theorem simplexInt_subset_simplexSet (α : Type*) [Fintype α] :
    simplexInt α ⊆ simplexSet α :=
  fun _ h ↦ h.1

/-- Every coordinate of `x ∈ simplexSet α` is bounded above by `1`. -/
theorem coord_le_one_of_mem_simplexSet {α : Type*} [Fintype α] {x : EuclideanSpace ℝ α}
    (hx : x ∈ simplexSet α) (a : α) : x a ≤ 1 := by
  have hle := Finset.single_le_sum (fun b _ ↦ hx.1 b) (Finset.mem_univ a)
  linarith [hx.2]

/-- Convexity of `simplexSet α`. -/
theorem simplexSet_convex (α : Type*) [Fintype α] : Convex ℝ (simplexSet α) := by
  intro x hx y hy a b ha hb hab
  rw [mem_simplexSet_iff] at hx hy ⊢
  refine ⟨fun c ↦ add_nonneg (mul_nonneg ha (hx.1 c)) (mul_nonneg hb (hy.1 c)), ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]

/-- Closedness of `simplexSet α`. -/
theorem simplexSet_isClosed (α : Type*) [Fintype α] : IsClosed (simplexSet α) := by
  have heq : simplexSet α =
      (⋂ a : α, {x : EuclideanSpace ℝ α | 0 ≤ x a}) ∩ {x | ∑ a, x a = 1} := by
    ext x; simp [mem_simplexSet_iff]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun a ↦ isClosed_le continuous_const (by fun_prop)) ?_
  refine isClosed_eq ?_ continuous_const
  exact continuous_finsetSum Finset.univ fun a _ ↦ PiLp.continuous_apply 2 _ a

/-- Boundedness and compactness of `simplexSet α`. -/
theorem simplexSet_isCompact (α : Type*) [Fintype α] : IsCompact (simplexSet α) := by
  refine Metric.isCompact_of_isClosed_isBounded (simplexSet_isClosed α) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨√(Fintype.card α : ℝ), fun x hx ↦ ?_⟩
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc
    ∑ a : α, ‖x a‖ ^ 2
      ≤ ∑ _a : α, (1 : ℝ) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have ha0 : 0 ≤ x a := hx.1 a
        have ha1 : x a ≤ 1 := coord_le_one_of_mem_simplexSet hx a
        rw [Real.norm_eq_abs, abs_of_nonneg ha0]
        nlinarith
    _ = (Fintype.card α : ℝ) := by simp

/-- Nonemptiness of `simplexSet α` when `α` is nonempty (via a pure vertex). -/
theorem simplexSet_nonempty (α : Type*) [Fintype α] [Nonempty α] :
    (simplexSet α).Nonempty := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty α›
  refine ⟨WithLp.toLp 2 (fun a ↦ if a = a₀ then (1 : ℝ) else 0), ?_⟩
  rw [mem_simplexSet_iff]
  refine ⟨fun a ↦ ?_, by simp [Finset.sum_ite_eq']⟩
  change 0 ≤ (if a = a₀ then (1 : ℝ) else 0)
  split_ifs <;> positivity

/-- Canonical `Convexity.StdSimplex ℝ α` corresponding to `x ∈ simplexSet α`. -/
@[expose] def stdSimplexOfMemSimplexSet {α : Type*} [Fintype α] {x : EuclideanSpace ℝ α}
    (hx : x ∈ simplexSet α) : Convexity.StdSimplex ℝ α where
  weights := Finsupp.equivFunOnFinite.symm x.ofLp
  nonneg a := by simpa using hx.1 a
  total := by
    classical
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simpa using hx.2

/-- Coordinate weight identity for `stdSimplexOfMemSimplexSet`. -/
@[simp]
theorem weights_stdSimplexOfMemSimplexSet {α : Type*} [Fintype α] {x : EuclideanSpace ℝ α}
    (hx : x ∈ simplexSet α) (a : α) :
    (stdSimplexOfMemSimplexSet hx).weights a = x a :=
  rfl

/-- Canonical `EuclideanSpace ℝ α` embedding of `s : Convexity.StdSimplex ℝ α`. -/
@[expose] def simplexVecOfStdSimplex {α : Type*} (s : Convexity.StdSimplex ℝ α) :
    EuclideanSpace ℝ α :=
  WithLp.toLp 2 (fun a ↦ s.weights a)

/-- Coordinate evaluation for `simplexVecOfStdSimplex`. -/
@[simp]
theorem simplexVecOfStdSimplex_apply {α : Type*} (s : Convexity.StdSimplex ℝ α)
    (a : α) : simplexVecOfStdSimplex s a = s.weights a :=
  rfl

/-- `simplexVecOfStdSimplex s` belongs to `simplexSet α`. -/
theorem simplexVecOfStdSimplex_mem {α : Type*} [Fintype α] (s : Convexity.StdSimplex ℝ α) :
    simplexVecOfStdSimplex s ∈ simplexSet α :=
  ⟨fun a ↦ s.weights_nonneg a, by simp [simplexVecOfStdSimplex, s.total_of_fintype]⟩

/-- Round-trip identity `simplexVecOfStdSimplex (stdSimplexOfMemSimplexSet hx) = x`. -/
@[simp]
theorem simplexVecOfStdSimplex_stdSimplexOfMemSimplexSet {α : Type*} [Fintype α]
    {x : EuclideanSpace ℝ α} (hx : x ∈ simplexSet α) :
    simplexVecOfStdSimplex (stdSimplexOfMemSimplexSet hx) = x := by
  ext a; rfl

/-- Round-trip identity `stdSimplexOfMemSimplexSet (simplexVecOfStdSimplex_mem s) = s`. -/
@[simp]
theorem stdSimplexOfMemSimplexSet_simplexVecOfStdSimplex {α : Type*} [Fintype α]
    (s : Convexity.StdSimplex ℝ α) :
    stdSimplexOfMemSimplexSet (simplexVecOfStdSimplex_mem s) = s := by
  rw [← Convexity.StdSimplex.weights_inj]
  ext a; rfl

/-- Pure action vertex $e_a \in \Delta(\mathcal{A}_i)$ in `EuclideanSpace ℝ α`. -/
@[expose] def pureVec {α : Type*} [DecidableEq α] (a : α) : EuclideanSpace ℝ α :=
  WithLp.toLp 2 (fun b ↦ if b = a then (1 : ℝ) else 0)

/-- Coordinate evaluation of `pureVec`. -/
@[simp]
theorem pureVec_apply {α : Type*} [DecidableEq α] (a b : α) :
    pureVec a b = if b = a then 1 else 0 :=
  rfl

/-- `pureVec a` lies in `simplexSet α`. -/
theorem pureVec_mem_simplexSet {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    pureVec a ∈ simplexSet α :=
  ⟨fun b ↦ by simp only [pureVec_apply]; split_ifs <;> positivity, by simp [pureVec]⟩

variable {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]

/-- Ambient product strategy/payoff space $\prod_i \mathbb{R}^{\mathcal{A}_i}$ equipped with
the $L^2$ product norm so `‖x‖ ^ 2 = ∑ i, ‖x i‖ ^ 2` holds natively. -/
abbrev StrategyAmbient (A : ι → Type*) := PiLp 2 (fun i : ι ↦ EuclideanSpace ℝ (A i))

/-- Joint strategy space $\mathcal{X} = \prod_{i \in \mathcal{N}} \Delta(\mathcal{A}_i)$ inside
`StrategyAmbient A`. -/
@[expose] def strategySpace (A : ι → Type*) [∀ i, Fintype (A i)] : Set (StrategyAmbient A) :=
  {x | ∀ i, x i ∈ simplexSet (A i)}

/-- Unfolding formula for `strategySpace`. -/
theorem strategySpace_def (A : ι → Type*) [∀ i, Fintype (A i)] :
    strategySpace A = {x | ∀ i, x i ∈ simplexSet (A i)} :=
  rfl

/-- Membership characterization for `strategySpace`. -/
@[simp, grind =]
theorem mem_strategySpace_iff {x : StrategyAmbient A} :
    x ∈ strategySpace A ↔ ∀ i, x i ∈ simplexSet (A i) :=
  Iff.rfl

/-- Interior (relative interior) of `strategySpace A`: all profiles with strictly positive action
weights for every player. -/
@[expose] def strategySpaceInt (A : ι → Type*) [∀ i, Fintype (A i)] : Set (StrategyAmbient A) :=
  {x | ∀ i, x i ∈ simplexInt (A i)}

/-- Unfolding formula for `strategySpaceInt`. -/
theorem strategySpaceInt_def (A : ι → Type*) [∀ i, Fintype (A i)] :
    strategySpaceInt A = {x | ∀ i, x i ∈ simplexInt (A i)} :=
  rfl

/-- Membership characterization for `strategySpaceInt`. -/
@[simp, grind =]
theorem mem_strategySpaceInt_iff {x : StrategyAmbient A} :
    x ∈ strategySpaceInt A ↔ ∀ i, x i ∈ simplexInt (A i) :=
  Iff.rfl

/-- `strategySpaceInt A ⊆ strategySpace A`. -/
theorem strategySpaceInt_subset_strategySpace (A : ι → Type*) [∀ i, Fintype (A i)] :
    strategySpaceInt A ⊆ strategySpace A :=
  fun _ hx i ↦ (hx i).1

/-- `strategySpace A` is convex. -/
theorem strategySpace_convex (A : ι → Type*) [∀ i, Fintype (A i)] :
    Convex ℝ (strategySpace A) := by
  intro x hx y hy a b ha hb hab i
  exact simplexSet_convex (A i) (hx i) (hy i) ha hb hab

/-- Updating one coordinate in `strategySpace A` stays in `strategySpace A`. -/
theorem update_mem_strategySpace [DecidableEq ι] {x : StrategyAmbient A}
    (hx : x ∈ strategySpace A) {i : ι} {p : EuclideanSpace ℝ (A i)} (hp : p ∈ simplexSet (A i)) :
    WithLp.toLp 2 (Function.update x.ofLp i p) ∈ strategySpace A := by
  intro j
  by_cases hji : j = i
  · subst hji; simpa using hp
  · simpa [hji] using hx j

/-- Profile of `Convexity.StdSimplex` induced by `x ∈ strategySpace A`. -/
@[expose] def stdSimplexProfile {x : StrategyAmbient A} (hx : x ∈ strategySpace A) :
    ∀ i, Convexity.StdSimplex ℝ (A i) :=
  fun i ↦ stdSimplexOfMemSimplexSet (hx i)

/-- Coordinate weight identity for `stdSimplexProfile`. -/
@[simp]
theorem stdSimplexProfile_weights {x : StrategyAmbient A} (hx : x ∈ strategySpace A)
    (i : ι) (a : A i) : (stdSimplexProfile hx i).weights a = x i a :=
  rfl

end SimplexStrategySpace

section PayoffFieldAndNE

variable {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]

/-- Player $i$'s individual payoff field $v_i(x) = (u_i(\alpha_i; x_{-i}))_{\alpha_i}$ defined
via `GameTheory.multilinearPayoff` (`Body/Prelims.tex`, `eq:payv`). -/
@[expose] def playerPayoffField [DecidableEq ι] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (i : ι) (x : StrategyAmbient A) : EuclideanSpace ℝ (A i) :=
  WithLp.toLp 2 fun b : A i ↦
    GameTheory.multilinearPayoff u i
      (Function.update (fun j (c : A j) ↦ x j c) i (Pi.single b (1 : ℝ)))

/-- Coordinate evaluation of `playerPayoffField` (`eq:payv`). -/
@[simp]
theorem playerPayoffField_apply [DecidableEq ι] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (i : ι) (x : StrategyAmbient A) (b : A i) :
    playerPayoffField u i x b =
      GameTheory.multilinearPayoff u i
        (Function.update (fun j (c : A j) ↦ x j c) i (Pi.single b (1 : ℝ))) :=
  rfl

/-- Explicit summation expansion of `playerPayoffField u i x b` in pure payoffs. -/
theorem playerPayoffField_apply_eq_sum [DecidableEq ι] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (i : ι) (x : StrategyAmbient A) (b : A i) :
    playerPayoffField u i x b =
      ∑ a : (∀ j, A j) with a i = b,
        (∏ j ∈ Finset.univ.erase i, x j (a j)) * u i a := by
  rw [playerPayoffField_apply, GameTheory.multilinearPayoff_apply]
  have hzero : ∀ a : (∀ j, A j), a i ≠ b →
      (∏ j : ι, Function.update (fun j (c : A j) ↦ x j c) i (Pi.single b (1 : ℝ)) j (a j)) *
        u i a = 0 := by
    intro a ha
    have hprod : ∏ j : ι, Function.update (fun j (c : A j) ↦ x j c) i
        (Pi.single b (1 : ℝ)) j (a j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [Function.update_self, Pi.single_eq_of_ne ha])
    rw [hprod, zero_mul]
  rw [← Finset.sum_filter_of_ne (fun a _ hne ↦ by
    by_contra hai
    exact hne (hzero a hai))]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hai : a i = b := (Finset.mem_filter.mp ha).2
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Function.update_self, hai, Pi.single_eq_same, one_mul]
  exact Finset.prod_congr rfl fun j hj ↦ by
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- `playerPayoffField u i x` is independent of player $i$'s own strategy `x i`. -/
theorem playerPayoffField_update_self [DecidableEq ι] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (i : ι) (x : StrategyAmbient A) (p : EuclideanSpace ℝ (A i)) :
    playerPayoffField u i (WithLp.toLp 2 (Function.update x.ofLp i p)) =
      playerPayoffField u i x := by
  ext b
  rw [playerPayoffField_apply_eq_sum, playerPayoffField_apply_eq_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  simp [hji]

/-- Joint payoff field $v(x) = (v_1(x), \dots, v_N(x))$ (`eq:payv`). -/
@[expose] def payoffField [DecidableEq ι] [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ)
    (x : StrategyAmbient A) : StrategyAmbient A :=
  WithLp.toLp 2 fun i ↦ playerPayoffField u i x

/-- Coordinate evaluation of `payoffField`. -/
@[simp]
theorem payoffField_apply [DecidableEq ι] [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ)
    (x : StrategyAmbient A) (i : ι) :
    payoffField u x i = playerPayoffField u i x :=
  rfl

/-- Mixed expected payoff $u_i(x)$ on `StrategyAmbient A` via `GameTheory.multilinearPayoff`
(`eq:payfield`). -/
@[expose] def mixedPayoffVec (u : ι → (∀ j, A j) → ℝ) (i : ι) (x : StrategyAmbient A) : ℝ :=
  GameTheory.multilinearPayoff u i (fun j c ↦ x j c)

/-- Unfolding formula for `mixedPayoffVec`. -/
theorem mixedPayoffVec_def (u : ι → (∀ j, A j) → ℝ) (i : ι) (x : StrategyAmbient A) :
    mixedPayoffVec u i x = GameTheory.multilinearPayoff u i (fun j c ↦ x j c) :=
  rfl

/-- Inner-product identity $u_i(x) = \langle v_i(x), x_i \rangle$ (`eq:payfield`–`eq:payv`). -/
theorem mixedPayoffVec_eq_inner_payoffField [DecidableEq ι] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (i : ι) (x : StrategyAmbient A) :
    mixedPayoffVec u i x = ⟪playerPayoffField u i x, x i⟫_ℝ := by
  rw [mixedPayoffVec_def]
  have hupd : (fun j (c : A j) ↦ x j c) =
      Function.update (fun j (c : A j) ↦ x j c) i (fun c ↦ x i c) := by
    ext j c
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  conv_lhs => rw [hupd, GameTheory.multilinearPayoff_update_eq_sum]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial]
  simp [playerPayoffField_apply]

/-- Compatibility of `mixedPayoffVec` with `GameTheory.mixedPayoff`. -/
theorem mixedPayoff_stdSimplexProfile (u : ι → (∀ j, A j) → ℝ) (i : ι)
    {x : StrategyAmbient A} (hx : x ∈ strategySpace A) :
    GameTheory.mixedPayoff u i (stdSimplexProfile hx) = mixedPayoffVec u i x :=
  rfl

/-- `GameTheory.mixedPayoff u i (stdSimplexProfile hx)` equals
`⟪playerPayoffField u i x, x i⟫_ℝ`. -/
theorem mixedPayoff_eq_inner_payoffField [DecidableEq ι] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (i : ι) {x : StrategyAmbient A} (hx : x ∈ strategySpace A) :
    GameTheory.mixedPayoff u i (stdSimplexProfile hx) = ⟪playerPayoffField u i x, x i⟫_ℝ :=
  mixedPayoffVec_eq_inner_payoffField u i x

/-- Unilateral mixed payoff equals `⟪playerPayoffField u i x, p⟫_ℝ`. -/
theorem mixedPayoffVec_update_eq_inner [DecidableEq ι] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (i : ι) (x : StrategyAmbient A) (p : EuclideanSpace ℝ (A i)) :
    mixedPayoffVec u i (WithLp.toLp 2 (Function.update x.ofLp i p)) =
      ⟪playerPayoffField u i x, p⟫_ℝ := by
  rw [mixedPayoffVec_eq_inner_payoffField, playerPayoffField_update_self]
  simp

/-- Continuity of `playerPayoffField u i`. -/
@[fun_prop]
theorem continuous_playerPayoffField [DecidableEq ι] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (i : ι) :
    Continuous (playerPayoffField u i) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun b ↦ ?_)
  have hfun : (fun x : StrategyAmbient A ↦ playerPayoffField u i x b) =
      fun x ↦ ∑ a : (∀ j, A j) with a i = b,
        (∏ j ∈ Finset.univ.erase i, x j (a j)) * u i a :=
    funext fun x ↦ playerPayoffField_apply_eq_sum u i x b
  change Continuous (fun x : StrategyAmbient A ↦ playerPayoffField u i x b)
  rw [hfun]
  refine continuous_finsetSum _ fun a _ ↦ Continuous.mul ?_ continuous_const
  refine continuous_finsetProd _ fun j _ ↦ ?_
  exact (PiLp.continuous_apply 2 _ (a j)).comp (PiLp.continuous_apply 2 _ j)

/-- Continuity of the joint payoff field `payoffField u`. -/
@[fun_prop]
theorem continuous_payoffField [DecidableEq ι] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) :
    Continuous (payoffField u) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  exact continuous_playerPayoffField u i

/-- Multilinear payoff difference as a finite sum over `a : ∀ j, A j` with `a i = b`. -/
private lemma prod_sub_prod_le_sum {κ : Type*} (s : Finset κ) (f g : κ → ℝ)
    (hf : ∀ k ∈ s, |f k| ≤ 1) (hg : ∀ k ∈ s, |g k| ≤ 1) :
    |∏ k ∈ s, f k - ∏ k ∈ s, g k| ≤ ∑ k ∈ s, |f k - g k| := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert k s hks ih =>
    rw [Finset.prod_insert hks, Finset.prod_insert hks, Finset.sum_insert hks]
    have hfk : |f k| ≤ 1 := hf k (Finset.mem_insert_self _ _)
    have hgs : |∏ j ∈ s, g j| ≤ 1 := by
      have hg' : ∀ m ∈ s, |g m| ≤ 1 := fun m hm ↦ hg m (Finset.mem_insert_of_mem hm)
      clear ih hf hg hfk hks
      induction s using Finset.induction with
      | empty => simp
      | @insert j s' hjs' ih' =>
        rw [Finset.prod_insert hjs', abs_mul]
        have hgj : |g j| ≤ 1 := hg' j (Finset.mem_insert_self _ _)
        have ih'' := ih' (fun m hm ↦ hg' m (Finset.mem_insert_of_mem hm))
        simpa only [one_mul] using mul_le_mul hgj ih'' (abs_nonneg _) zero_le_one
    have ihs := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
    calc
      |f k * ∏ j ∈ s, f j - g k * ∏ j ∈ s, g j|
        = |f k * (∏ j ∈ s, f j - ∏ j ∈ s, g j) + (f k - g k) * ∏ j ∈ s, g j| := by ring_nf
      _ ≤ |f k * (∏ j ∈ s, f j - ∏ j ∈ s, g j)| + |(f k - g k) * ∏ j ∈ s, g j| :=
          abs_add_le _ _
      _ = |f k| * |∏ j ∈ s, f j - ∏ j ∈ s, g j| + |f k - g k| * |∏ j ∈ s, g j| := by
          rw [abs_mul, abs_mul]
      _ ≤ 1 * (∑ j ∈ s, |f j - g j|) + |f k - g k| * 1 := by
          refine add_le_add (mul_le_mul hfk ihs (abs_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left hgs (abs_nonneg _))
      _ = |f k - g k| + ∑ j ∈ s, |f j - g j| := by ring

/-- Dual-norm pair profile assigning a primal/dual norm pair `(primalNorm i, dualNorm i)` on each
player's space `EuclideanSpace ℝ (A i)`, together with a primal ambient norm `jointNorm` on
`StrategyAmbient A` dominating each player's primal norm (`‖x i‖_i ≤ jointNorm x` or arbitrary
compatible product norm). -/
structure DualNormProfile (A : ι → Type*) [∀ i, Fintype (A i)] where
  /-- Player $i$'s primal norm on $\mathbb{R}^{\mathcal{A}_i}$. -/
  primalNorm : ∀ i, EuclideanSpace ℝ (A i) → ℝ
  /-- Player $i$'s dual norm on $(\mathbb{R}^{\mathcal{A}_i})^*$. -/
  dualNorm : ∀ i, EuclideanSpace ℝ (A i) → ℝ
  /-- Proof that `(primalNorm i, dualNorm i)` is a `TauCeti.IsDualNormPair` for every `i`. -/
  isDualPair : ∀ i, TauCeti.IsDualNormPair (primalNorm i) (dualNorm i)
  /-- Joint ambient primal norm on $\prod_i \mathbb{R}^{\mathcal{A}_i}$. -/
  jointNorm : StrategyAmbient A → ℝ
  /-- Joint norm is nonnegative. -/
  jointNorm_nonneg : ∀ x, 0 ≤ jointNorm x
  /-- Joint norm satisfies `primalNorm i (x i) ≤ jointNorm x` for every player `i`. -/
  primalNorm_le_jointNorm : ∀ x i, primalNorm i (x i) ≤ jointNorm x
  /-- `jointNorm` dominates the ambient Hilbert norm up to a positive constant. -/
  norm_le_jointNorm : ∃ C > 0, ∀ x : StrategyAmbient A, ‖x‖ ≤ C * jointNorm x

/-- Canonical Euclidean ($L^2$/$L^2$) dual-norm profile using Mathlib's Hilbert norm on every
coordinate and on `StrategyAmbient A = PiLp 2 _`. -/
def dualNormProfileEuclidean (A : ι → Type*) [∀ i, Fintype (A i)] :
    DualNormProfile A where
  primalNorm _ := norm
  dualNorm _ := norm
  isDualPair _ := TauCeti.isDualNormPair_norm
  jointNorm := norm
  jointNorm_nonneg := norm_nonneg
  primalNorm_le_jointNorm x i := PiLp.norm_apply_le x i
  norm_le_jointNorm := ⟨1, one_pos, fun x ↦ by rw [one_mul]⟩

/-- $L^1$ norm on `EuclideanSpace ℝ α`: `∑ a, |x a|`. -/
@[expose] def l1Norm {α : Type*} [Fintype α] (x : EuclideanSpace ℝ α) : ℝ :=
  ∑ a, |x a|

/-- Unfolding formula for `l1Norm`. -/
theorem l1Norm_def {α : Type*} [Fintype α] (x : EuclideanSpace ℝ α) :
    l1Norm x = ∑ a, |x a| :=
  rfl

/-- $L^\infty$ norm on `EuclideanSpace ℝ α`: `⨆ a, |x a|` (or `0` if empty). -/
@[expose] def lInfNorm {α : Type*} [Fintype α] (x : EuclideanSpace ℝ α) : ℝ :=
  Finset.univ.fold max (0 : ℝ) (fun a ↦ |x a|)

/-- `lInfNorm x` when `α` is nonempty equals
`Finset.univ.sup' Finset.univ_nonempty (fun a ↦ |x a|)`. -/
theorem lInfNorm_def {α : Type*} [Fintype α] [Nonempty α] (x : EuclideanSpace ℝ α) :
    lInfNorm x = Finset.univ.sup' Finset.univ_nonempty (fun a ↦ |x a|) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [lInfNorm, Finset.fold_max_le]
    obtain ⟨a₀⟩ := ‹Nonempty α›
    refine ⟨(abs_nonneg (x a₀)).trans
      (Finset.le_sup' (fun b : α ↦ |x b|) (Finset.mem_univ a₀)), fun a _ ↦ ?_⟩
    exact Finset.le_sup' (fun b : α ↦ |x b|) (Finset.mem_univ a)
  · rw [lInfNorm, Finset.sup'_le_iff]
    intro a _
    rw [Finset.le_fold_max]
    exact Or.inr ⟨a, Finset.mem_univ a, le_rfl⟩

/-- `lInfNorm x = 0` when `α` is empty. -/
theorem lInfNorm_eq_zero_of_isEmpty {α : Type*} [Fintype α] (h : ¬Nonempty α)
    (x : EuclideanSpace ℝ α) : lInfNorm x = 0 := by
  have hem : (Finset.univ : Finset α) = ∅ := by
    rw [Finset.univ_eq_empty_iff]
    exact not_nonempty_iff.mp h
  simp [lInfNorm, hem]

/-- Every coordinate satisfies `|x a| ≤ lInfNorm x`. -/
theorem abs_le_lInfNorm {α : Type*} [Fintype α] (x : EuclideanSpace ℝ α) (a : α) :
    |x a| ≤ lInfNorm x := by
  have hne : Nonempty α := ⟨a⟩
  rw [lInfNorm_def]
  exact Finset.le_sup' (fun b : α ↦ |x b|) (Finset.mem_univ a)

/-- `lInfNorm` is nonneg. -/
theorem lInfNorm_nonneg {α : Type*} [Fintype α] (x : EuclideanSpace ℝ α) : 0 ≤ lInfNorm x := by
  by_cases h : Nonempty α
  · obtain ⟨a⟩ := h; exact (abs_nonneg (x a)).trans (abs_le_lInfNorm x a)
  · rw [lInfNorm_eq_zero_of_isEmpty h]

/-- `lInfNorm x ≤ l1Norm x`. -/
theorem lInfNorm_le_l1Norm {α : Type*} [Fintype α] (x : EuclideanSpace ℝ α) :
    lInfNorm x ≤ l1Norm x := by
  by_cases h : Nonempty α
  · rw [lInfNorm_def, Finset.sup'_le_iff]
    intro a _
    exact Finset.single_le_sum (fun b _ ↦ abs_nonneg (x b)) (Finset.mem_univ a)
  · rw [lInfNorm_eq_zero_of_isEmpty h]
    exact Finset.sum_nonneg fun a _ ↦ abs_nonneg (x a)

/-- `‖x‖ ≤ l1Norm x` for the Euclidean norm on `EuclideanSpace ℝ α`. -/
theorem norm_le_l1Norm {α : Type*} [Fintype α] (x : EuclideanSpace ℝ α) :
    ‖x‖ ≤ l1Norm x := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun a _ ↦ abs_nonneg (x a), ?_⟩
  have hle : ∑ a : α, ‖x a‖ ^ 2 ≤ (∑ a : α, |x a|) ^ 2 := by
    have hsq : ∀ a : α, ‖x a‖ ^ 2 = |x a| ^ 2 := fun a ↦ by rw [Real.norm_eq_abs]
    simp_rw [hsq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun a _ ↦ abs_nonneg (x a)
  simpa [l1Norm] using hle

/-- `(l1Norm, lInfNorm)` is a `TauCeti.IsDualNormPair` on `EuclideanSpace ℝ α`
(`Body/Prelims.tex:68`). -/
theorem isDualNormPair_l1_lInf (α : Type*) [Fintype α] :
    TauCeti.IsDualNormPair (l1Norm (α := α)) (lInfNorm (α := α)) := by
  classical
  refine TauCeti.IsDualNormPair.of_exists_dual_eq ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x; exact Finset.sum_nonneg fun a _ ↦ abs_nonneg (x a)
  · intro v; exact lInfNorm_nonneg v
  · intro c x
    simp only [l1Norm, PiLp.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]
  · intro c v
    by_cases h : Nonempty α
    · rw [lInfNorm_def, lInfNorm_def]
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]
        intro a _
        simpa [PiLp.smul_apply, smul_eq_mul, abs_mul] using
          mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun b : α ↦ |v b|) (Finset.mem_univ a)) (abs_nonneg c)
      · obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := α))
          (fun b : α ↦ |v b|)
        rw [ha]
        have ha' : |c| * |v a| = |(c • v) a| := by simp [abs_mul]
        rw [ha']
        exact Finset.le_sup' (fun b : α ↦ |(c • v) b|) (Finset.mem_univ a)
    · rw [lInfNorm_eq_zero_of_isEmpty h, lInfNorm_eq_zero_of_isEmpty h, mul_zero]
  · intro x v
    rw [PiLp.inner_apply]
    calc
      ∑ a : α, ⟪x a, v a⟫_ℝ
        = ∑ a : α, v a * x a := by simp [RCLike.inner_apply]
      _ ≤ ∑ a : α, |v a * x a| := Finset.sum_le_sum fun a _ ↦ le_abs_self _
      _ = ∑ a : α, |x a| * |v a| := by
          refine Finset.sum_congr rfl fun a _ ↦ by rw [abs_mul, mul_comm]
      _ ≤ ∑ a : α, |x a| * lInfNorm v :=
          Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (abs_le_lInfNorm v a) (abs_nonneg (x a))
      _ = l1Norm x * lInfNorm v := by rw [← Finset.sum_mul]; rfl
  · intro x
    refine ⟨WithLp.toLp 2 (fun a ↦ if 0 ≤ x a then (1 : ℝ) else -1), ?_, ?_⟩
    · by_cases h : Nonempty α
      · rw [lInfNorm_def, Finset.sup'_le_iff]
        intro a _
        change |if 0 ≤ x a then (1 : ℝ) else -1| ≤ 1
        split_ifs <;> simp
      · rw [lInfNorm_eq_zero_of_isEmpty h]; exact zero_le_one
    · rw [PiLp.inner_apply]
      simp only [l1Norm, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs with h0
      · simp [abs_of_nonneg h0]
      · simp [abs_of_neg (lt_of_not_ge h0)]
  · intro v
    by_cases h : Nonempty α
    · obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := α))
        (fun a : α ↦ |v a|)
      let sgn : ℝ := if 0 ≤ v a₀ then 1 else -1
      refine ⟨WithLp.toLp 2 (fun a ↦ if a = a₀ then sgn else 0), ?_, ?_⟩
      · simp only [l1Norm]
        rw [Finset.sum_eq_single a₀]
        · simp [sgn]; split_ifs <;> norm_num
        · intro a _ ha; simp [ha]
        · intro ha; exact (ha (Finset.mem_univ a₀)).elim
      · rw [PiLp.inner_apply, Finset.sum_eq_single a₀]
        · simp only [RCLike.inner_apply, conj_trivial]
          change v a₀ * (if True then sgn else 0) = lInfNorm v
          simp only [↓reduceIte, lInfNorm_def, ha₀]
          rw [mul_comm]
          dsimp [sgn]
          split_ifs with h0
          · simp [abs_of_nonneg h0]
          · simp [abs_of_neg (lt_of_not_ge h0)]
        · intro a _ ha; simp [ha]
        · intro ha; exact (ha (Finset.mem_univ a₀)).elim
    · refine ⟨0, by simp [l1Norm], ?_⟩
      rw [inner_zero_left, lInfNorm_eq_zero_of_isEmpty h]

/-- Joint product $L^1$ norm on `StrategyAmbient A` (`∑ i, l1Norm (x i)`) with coordinate
dual pairs `(l1Norm, lInfNorm)`. -/
def dualNormProfileL1LInf (A : ι → Type*) [∀ i, Fintype (A i)] : DualNormProfile A where
  primalNorm _ := l1Norm
  dualNorm _ := lInfNorm
  isDualPair i := isDualNormPair_l1_lInf (A i)
  jointNorm x := ∑ i, l1Norm (x i)
  jointNorm_nonneg x := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  primalNorm_le_jointNorm x i := by
    change l1Norm (x i) ≤ ∑ j, l1Norm (x j)
    exact Finset.single_le_sum
      (f := fun j ↦ l1Norm (x j)) (fun j _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ i)
  norm_le_jointNorm := ⟨1, one_pos, fun x ↦ by
    rw [one_mul]
    have hnorm : ‖x‖ ≤ ∑ i, ‖x i‖ := by
      rw [PiLp.norm_eq_of_L2, Real.sqrt_le_iff]
      exact ⟨Finset.sum_nonneg fun i _ ↦ norm_nonneg (x i),
        Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg (x i)⟩
    exact hnorm.trans (Finset.sum_le_sum fun i _ ↦ norm_le_l1Norm (x i))⟩

/-- `HasPayoffLipschitz u np G` records that player $i$'s payoff field `playerPayoffField u i`
has Lipschitz modulus `G i ≥ 0` on `strategySpace A` relative to `np.dualNorm i` and
`np.jointNorm` (`eq:Lips`). -/
def HasPayoffLipschitz [DecidableEq ι] [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ)
    (np : DualNormProfile A) (G : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ G i) ∧ ∀ i, ∀ x ∈ strategySpace A, ∀ y ∈ strategySpace A,
    np.dualNorm i (playerPayoffField u i y - playerPayoffField u i x) ≤
      G i * np.jointNorm (y - x)

/-- Uniform bound on `np.dualNorm i` in terms of the Euclidean norm on `A i`. -/
private lemma exists_dualNorm_bound (np : DualNormProfile A) (i : ι) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ v : EuclideanSpace ℝ (A i), np.dualNorm i v ≤ D * ‖v‖ := by
  classical
  let f := np.dualNorm i
  have hd := np.isDualPair i
  have htri : ∀ u w : EuclideanSpace ℝ (A i), f (u + w) ≤ f u + f w := by
    intro u w
    refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    have hpos : 0 < c - (f u + f w) := by linarith
    obtain ⟨x, hx, hlin⟩ := hd.exists_dual_right (u + w) hpos
    have hx_u : ⟪x, u⟫_ℝ ≤ f u :=
      (hd.inner_le x u).trans (by
        simpa using mul_le_mul_of_nonneg_right hx (hd.nonneg_right u))
    have hx_w : ⟪x, w⟫_ℝ ≤ f w :=
      (hd.inner_le x w).trans (by
        simpa using mul_le_mul_of_nonneg_right hx (hd.nonneg_right w))
    rw [inner_add_right] at hlin
    dsimp [f] at hlin hx_u hx_w ⊢
    linarith
  let e : A i → EuclideanSpace ℝ (A i) := fun a ↦ WithLp.toLp 2 (Pi.single a (1 : ℝ))
  let K : ℝ := ∑ a : A i, f (e a)
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun a _ ↦ hd.nonneg_right (e a)
  have hK : ∀ a : A i, f (e a) ≤ K :=
    fun a ↦ Finset.single_le_sum (fun b _ ↦ hd.nonneg_right (e b)) (Finset.mem_univ a)
  have hunit : ∀ v : EuclideanSpace ℝ (A i), ‖v‖ ≤ 1 → f v ≤ (Fintype.card (A i) : ℝ) * K := by
    intro v hv
    have hcard : ∀ a : A i, |v a| ≤ 1 := fun a ↦
      (Real.norm_eq_abs (v a)).symm.le.trans ((PiLp.norm_apply_le v a).trans hv)
    have hrep : v = ∑ a : A i, v a • e a := by
      ext b
      rw [WithLp.ofLp_sum]
      simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single b]
      · simp [e]
      · intro a _ hab
        simp [e, hab.symm]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    have hsubadd : ∀ s : Finset (A i),
        f (∑ a ∈ s, v a • e a) ≤ ∑ a ∈ s, f (v a • e a) := by
      intro s
      induction s using Finset.induction with
      | empty => simp [f, hd.map_zero_right]
      | @insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has]
        exact (htri _ _).trans (add_le_add_right ih _)
    calc
      f v = f (∑ a : A i, v a • e a) := congrArg f hrep
      _ ≤ ∑ a : A i, f (v a • e a) := hsubadd Finset.univ
      _ = ∑ a : A i, |v a| * f (e a) :=
          Finset.sum_congr rfl fun a _ ↦ hd.smul_right (v a) (e a)
      _ ≤ ∑ _a : A i, 1 * K :=
          Finset.sum_le_sum fun a _ ↦
            mul_le_mul (hcard a) (hK a) (hd.nonneg_right (e a)) zero_le_one
      _ = (Fintype.card (A i) : ℝ) * K := by simp
  refine ⟨(Fintype.card (A i) : ℝ) * K, mul_nonneg (Nat.cast_nonneg _) hK0, fun v ↦ ?_⟩
  by_cases hv : v = 0
  · simp [hv, hd.map_zero_right]
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have h1 := hunit (‖v‖⁻¹ • v) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnv.le),
        inv_mul_cancel₀ hnv.ne'])
    rw [show f (‖v‖⁻¹ • v) = |‖v‖⁻¹| * f v from hd.smul_right _ _,
      abs_of_nonneg (inv_nonneg.mpr hnv.le)] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hnv.le
    rw [← mul_assoc, mul_inv_cancel₀ hnv.ne', one_mul] at h2
    linarith [mul_comm ‖v‖ ((Fintype.card (A i) : ℝ) * K)]

/-- Existence of finite Lipschitz moduli `G_i ≥ 0` for `playerPayoffField u i` on
`strategySpace A` relative to any `DualNormProfile` (`Body/Prelims.tex:59-65`, `eq:Lips`). -/
theorem exists_payoffField_lipschitz [DecidableEq ι] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (np : DualNormProfile A) :
    ∃ G : ι → ℝ, HasPayoffLipschitz u np G := by
  classical
  obtain ⟨C, hC_pos, hC⟩ := np.norm_le_jointNorm
  choose D hD0 hD using fun i ↦ exists_dualNorm_bound np i
  let M : ι → ℝ := fun i ↦ ∑ a : (∀ j, A j), |u i a|
  let G : ι → ℝ := fun i ↦ D i * (Fintype.card (A i) : ℝ) * (Fintype.card ι : ℝ) * M i * C
  refine ⟨G, fun i ↦ by
    have hM0 : 0 ≤ M i := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hD0 i) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) hM0) hC_pos.le, fun i x hx y hy ↦ ?_⟩
  have hcoord : ∀ b : A i, |playerPayoffField u i y b - playerPayoffField u i x b| ≤
      M i * (Fintype.card ι : ℝ) * ‖y - x‖ := by
    intro b
    rw [playerPayoffField_apply_eq_sum, playerPayoffField_apply_eq_sum, ← Finset.sum_sub_distrib]
    calc
      |∑ a : (∀ j, A j) with a i = b,
          ((∏ j ∈ Finset.univ.erase i, y j (a j)) * u i a -
           (∏ j ∈ Finset.univ.erase i, x j (a j)) * u i a)|
        ≤ ∑ a : (∀ j, A j) with a i = b,
            |∏ j ∈ Finset.univ.erase i, y j (a j) - ∏ j ∈ Finset.univ.erase i, x j (a j)| *
              |u i a| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
          rw [← sub_mul, abs_mul]
      _ ≤ ∑ a : (∀ j, A j) with a i = b,
            ((Fintype.card ι : ℝ) * ‖y - x‖) * |u i a| := by
          refine Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_right ?_ (abs_nonneg (u i a))
          have hprod_le :
              |∏ j ∈ Finset.univ.erase i, y j (a j) - ∏ j ∈ Finset.univ.erase i, x j (a j)| ≤
                ∑ j ∈ Finset.univ.erase i, |y j (a j) - x j (a j)| := by
            refine prod_sub_prod_le_sum (Finset.univ.erase i)
              (fun j ↦ y j (a j)) (fun j ↦ x j (a j)) ?_ ?_
            · intro j _
              rw [abs_of_nonneg ((hy j).1 (a j))]
              exact coord_le_one_of_mem_simplexSet (hy j) (a j)
            · intro j _
              rw [abs_of_nonneg ((hx j).1 (a j))]
              exact coord_le_one_of_mem_simplexSet (hx j) (a j)
          refine hprod_le.trans ?_
          calc
            ∑ j ∈ Finset.univ.erase i, |y j (a j) - x j (a j)|
              ≤ ∑ j ∈ Finset.univ.erase i, ‖y - x‖ := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                have h1 : |y j (a j) - x j (a j)| = ‖(y - x) j (a j)‖ := by
                  simp [Real.norm_eq_abs]
                rw [h1]
                exact (PiLp.norm_apply_le ((y - x) j) (a j)).trans (PiLp.norm_apply_le (y - x) j)
            _ ≤ ∑ _j : ι, ‖y - x‖ :=
                Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ norm_nonneg _)
            _ = (Fintype.card ι : ℝ) * ‖y - x‖ := by simp
      _ ≤ ∑ a : (∀ j, A j), ((Fintype.card ι : ℝ) * ‖y - x‖) * |u i a| :=
          Finset.sum_le_univ_sum_of_nonneg
            (fun a ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (abs_nonneg _))
      _ = M i * (Fintype.card ι : ℝ) * ‖y - x‖ := by
          rw [← Finset.mul_sum]; dsimp [M]; ring
  have hnorm_diff : ‖playerPayoffField u i y - playerPayoffField u i x‖ ≤
      (Fintype.card (A i) : ℝ) * (M i * (Fintype.card ι : ℝ) * ‖y - x‖) := by
    have hnorm : ‖playerPayoffField u i y - playerPayoffField u i x‖ ≤
        ∑ b : A i, ‖(playerPayoffField u i y - playerPayoffField u i x) b‖ := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
      exact ⟨Finset.sum_nonneg fun b _ ↦ norm_nonneg _,
        Finset.sum_sq_le_sq_sum_of_nonneg fun b _ ↦ norm_nonneg _⟩
    refine hnorm.trans ?_
    calc
      ∑ b : A i, ‖(playerPayoffField u i y - playerPayoffField u i x) b‖
        ≤ ∑ _b : A i, M i * (Fintype.card ι : ℝ) * ‖y - x‖ :=
          Finset.sum_le_sum fun b _ ↦ by simpa [Real.norm_eq_abs] using hcoord b
      _ = (Fintype.card (A i) : ℝ) * (M i * (Fintype.card ι : ℝ) * ‖y - x‖) := by simp
  calc
    np.dualNorm i (playerPayoffField u i y - playerPayoffField u i x)
      ≤ D i * ‖playerPayoffField u i y - playerPayoffField u i x‖ := hD i _
    _ ≤ D i * ((Fintype.card (A i) : ℝ) * (M i * (Fintype.card ι : ℝ) * ‖y - x‖)) :=
        mul_le_mul_of_nonneg_left hnorm_diff (hD0 i)
    _ ≤ D i * ((Fintype.card (A i) : ℝ) *
          (M i * (Fintype.card ι : ℝ) * (C * np.jointNorm (y - x)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hC (y - x)) (mul_nonneg
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)))
          (Nat.cast_nonneg _)) (hD0 i)
    _ = G i * np.jointNorm (y - x) := by dsimp [G]; ring

/-- Mixed Nash equilibrium on `strategySpace A` (`eq:Nash`). -/
@[expose] def IsStrategyMixedNE [DecidableEq ι] (u : ι → (∀ j, A j) → ℝ)
    (x : StrategyAmbient A) : Prop :=
  x ∈ strategySpace A ∧ ∀ i, ∀ p ∈ simplexSet (A i),
    mixedPayoffVec u i (WithLp.toLp 2 (Function.update x.ofLp i p)) ≤ mixedPayoffVec u i x

/-- Equivalence between `IsStrategyMixedNE` and `GameTheory.IsMixedNashEquilibrium` on the
corresponding `Convexity.StdSimplex` profile. -/
theorem isStrategyMixedNE_iff_isMixedNashEquilibrium [DecidableEq ι]
    (u : ι → (∀ j, A j) → ℝ) {x : StrategyAmbient A} (hx : x ∈ strategySpace A) :
    IsStrategyMixedNE u x ↔ GameTheory.IsMixedNashEquilibrium u (stdSimplexProfile hx) := by
  rw [IsStrategyMixedNE, GameTheory.isMixedNashEquilibrium_iff]
  refine ⟨fun h i τ ↦ ?_, fun h ↦ ⟨hx, fun i p hp ↦ ?_⟩⟩
  · have hmem : simplexVecOfStdSimplex τ ∈ simplexSet (A i) := simplexVecOfStdSimplex_mem τ
    have hle := h.2 i (simplexVecOfStdSimplex τ) hmem
    have hlhs : GameTheory.mixedPayoff u i (Function.update (stdSimplexProfile hx) i τ) =
        mixedPayoffVec u i
          (WithLp.toLp 2 (Function.update x.ofLp i (simplexVecOfStdSimplex τ))) := by
      rw [GameTheory.mixedPayoff_eq_multilinearPayoff, mixedPayoffVec_def]
      congr 1; ext j c
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    rw [hlhs, mixedPayoff_stdSimplexProfile]
    exact hle
  · have hle := h i (stdSimplexOfMemSimplexSet hp)
    have hlhs : GameTheory.mixedPayoff u i
          (Function.update (stdSimplexProfile hx) i (stdSimplexOfMemSimplexSet hp)) =
        mixedPayoffVec u i (WithLp.toLp 2 (Function.update x.ofLp i p)) := by
      rw [GameTheory.mixedPayoff_eq_multilinearPayoff, mixedPayoffVec_def]
      congr 1; ext j c
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    rwa [hlhs, mixedPayoff_stdSimplexProfile] at hle

/-- Variational inequality characterization of Nash equilibrium (`Body/Prelims.tex:83-91`,
`eq:VI`): `x ∈ strategySpace A` is a mixed NE iff
`⟪payoffField u x, y - x⟫_ℝ ≤ 0` for all `y ∈ strategySpace A`, equivalently
`GameTheory.IsVariationalInequalitySol (strategySpace A) (fun z ↦ -payoffField u z) x`. -/
theorem isStrategyMixedNE_iff_vi [DecidableEq ι] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (x : StrategyAmbient A) :
    IsStrategyMixedNE u x ↔
      x ∈ strategySpace A ∧ ∀ y ∈ strategySpace A, ⟪payoffField u x, y - x⟫_ℝ ≤ 0 := by
  constructor
  · intro ⟨hx, hne⟩
    refine ⟨hx, fun y hy ↦ ?_⟩
    rw [PiLp.inner_apply]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    rw [PiLp.sub_apply, payoffField_apply, inner_sub_right]
    have hle := hne i (y i) (hy i)
    rw [mixedPayoffVec_update_eq_inner, mixedPayoffVec_eq_inner_payoffField] at hle
    linarith
  · intro ⟨hx, hvi⟩
    refine ⟨hx, fun i p hp ↦ ?_⟩
    rw [mixedPayoffVec_update_eq_inner, mixedPayoffVec_eq_inner_payoffField]
    let y : StrategyAmbient A := WithLp.toLp 2 (Function.update x.ofLp i p)
    have hy : y ∈ strategySpace A := update_mem_strategySpace hx hp
    have hle := hvi y hy
    rw [PiLp.inner_apply, Finset.sum_eq_single i] at hle
    · simp only [PiLp.sub_apply, payoffField_apply, y,
        Function.update_self, inner_sub_right] at hle
      linarith
    · intro j _ hji
      simp [y, hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Bridge to canonical `GameTheory.IsVariationalInequalitySol`. -/
theorem isStrategyMixedNE_iff_isVariationalInequalitySol [DecidableEq ι] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (x : StrategyAmbient A) :
    IsStrategyMixedNE u x ↔
      GameTheory.IsVariationalInequalitySol (strategySpace A) (fun z ↦ -payoffField u z) x := by
  rw [isStrategyMixedNE_iff_vi, GameTheory.isVariationalInequalitySol_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  simp only [inner_neg_left, neg_nonneg]

/-- Support characterization of Nash equilibrium (`Body/Prelims.tex:93`): `x ∈ strategySpace A` is
a mixed NE iff for every `i` and every `a ∈ supp (x i)` (i.e. `x i a > 0`) and `b : A i`,
`playerPayoffField u i x b ≤ playerPayoffField u i x a`. -/
theorem isStrategyMixedNE_iff_support [DecidableEq ι] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) {x : StrategyAmbient A} (hx : x ∈ strategySpace A) :
    IsStrategyMixedNE u x ↔
      ∀ i (a b : A i), 0 < x i a →
        playerPayoffField u i x b ≤ playerPayoffField u i x a := by
  rw [isStrategyMixedNE_iff_isMixedNashEquilibrium u hx,
    GameTheory.isMixedNashEquilibrium_iff_support]
  have hsingle (i : ι) (c : A i) :
      GameTheory.mixedPayoff u i (Function.update (stdSimplexProfile hx) i (.single c)) =
        playerPayoffField u i x c := by
    rw [GameTheory.mixedPayoff_eq_multilinearPayoff, playerPayoffField_apply]
    congr 1; ext j d
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self, Convexity.StdSimplex.weights_single, Pi.single_apply,
        Finsupp.single_apply]
      by_cases hdc : d = c <;> simp [hdc, eq_comm]
    · simp [hji]
  refine forall₃_congr fun i a b ↦ ?_
  rw [stdSimplexProfile_weights, hsingle, hsingle]

end PayoffFieldAndNE

section HarmonicPrimitives

variable {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]

/-- Player-action game measure $\mu = (\mu_{i \alpha_i})$ with positive entries
$\mu_{i \alpha_i} > 0$ (`Body/Prelims.tex:117`, `Appendix/App-Harmonic.tex:28-36`). -/
structure GameMeasure (A : ι → Type*) where
  /-- Positive weight assigned to each player $i$ and pure action $\alpha_i \in \mathcal{A}_i$. -/
  weights : ∀ i, A i → ℝ
  /-- Strict positivity $\mu_{i \alpha_i} > 0$. -/
  pos : ∀ i a, 0 < weights i a

/-- Player comeasure $\gamma = (\gamma_{i, \alpha_{-i}})$ with positive entries
(`Appendix/App-Harmonic.tex:28-36`). -/
structure GameComeasure (A : ι → Type*) where
  /-- Positive weight assigned to each player $i$ and opponents' profile $\alpha$. -/
  weights : ι → (∀ j, A j) → ℝ
  /-- Strict positivity $\gamma_{i, \alpha_{-i}} > 0$. -/
  pos : ∀ i a, 0 < weights i a
  /-- Independence from player $i$'s own action $\alpha_i$. -/
  indep : ∀ [DecidableEq ι] (j : ι) (a : ∀ k, A k) (b : A j),
    weights j (Function.update a j b) = weights j a

/-- Total mass $m_i = \lvert \mu_i \rvert = \sum_{\alpha_i \in \mathcal{A}_i} \mu_{i \alpha_i}$ of
player $i$'s measure (`Body/Prelims.tex:139`, `Appendix/App-Harmonic.tex:31`). -/
@[expose] def measureMass (μ : GameMeasure A) (i : ι) : ℝ :=
  ∑ a : A i, μ.weights i a

/-- Unfolding formula for `measureMass`. -/
theorem measureMass_def (μ : GameMeasure A) (i : ι) :
    measureMass μ i = ∑ a : A i, μ.weights i a :=
  rfl

/-- Strict positivity of `measureMass μ i` when `A i` is nonempty. -/
theorem measureMass_pos (μ : GameMeasure A) (i : ι) [Nonempty (A i)] :
    0 < measureMass μ i := by
  obtain ⟨a₀⟩ := ‹Nonempty (A i)›
  exact lt_of_lt_of_le (μ.pos i a₀)
    (Finset.single_le_sum (fun a _ ↦ (μ.pos i a).le) (Finset.mem_univ a₀))

/-- Nonnegativity of `measureMass μ i`. -/
theorem measureMass_nonneg (μ : GameMeasure A) (i : ι) : 0 ≤ measureMass μ i :=
  Finset.sum_nonneg fun a _ ↦ (μ.pos i a).le

/-- Normalized probability strategy $\hat{q}_i = \mu_i / m_i$ in
$\mathrm{relint}\Delta(\mathcal{A}_i)$ (`Appendix/App-Harmonic.tex:182`). -/
@[expose] def normalizedMeasureVec (μ : GameMeasure A) :
    StrategyAmbient A :=
  WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun a : A i ↦ μ.weights i a / measureMass μ i

/-- Coordinate evaluation of `normalizedMeasureVec`. -/
@[simp]
theorem normalizedMeasureVec_apply (μ : GameMeasure A) (i : ι) (a : A i) :
    normalizedMeasureVec μ i a = μ.weights i a / measureMass μ i :=
  rfl

/-- `normalizedMeasureVec μ` lies in `strategySpaceInt A`. -/
theorem normalizedMeasureVec_mem_strategySpaceInt (μ : GameMeasure A) [∀ i, Nonempty (A i)] :
    normalizedMeasureVec μ ∈ strategySpaceInt A := by
  intro i
  have hm : 0 < measureMass μ i := measureMass_pos μ i
  refine ⟨⟨fun a ↦ div_nonneg (μ.pos i a).le hm.le, ?_⟩, fun a ↦ div_pos (μ.pos i a) hm⟩
  simp only [normalizedMeasureVec_apply, ← Finset.sum_div]
  exact div_self hm.ne'

section HarmonicDefs

variable [Fintype ι] [DecidableEq ι]

/-- A finite game `u` is harmonic with measure `μ` (`def:harmonic`, `eq:harmonic`):
`∑ i, ∑ b, μ.weights i b * (u i a - u i (Function.update a i b)) = 0` for all pure profiles `a`. -/
@[expose] def IsHarmonicWith (u : ι → (∀ j, A j) → ℝ) (μ : GameMeasure A) : Prop :=
  ∀ a : ∀ j, A j, ∑ i : ι, ∑ b : A i, μ.weights i b * (u i a - u i (Function.update a i b)) = 0

/-- Unfolding formula for `IsHarmonicWith`. -/
theorem isHarmonicWith_def (u : ι → (∀ j, A j) → ℝ) (μ : GameMeasure A) :
    IsHarmonicWith u μ ↔
      ∀ a : ∀ j, A j,
        ∑ i : ι, ∑ b : A i, μ.weights i b * (u i a - u i (Function.update a i b)) = 0 :=
  Iff.rfl

/-- A finite game `u` is harmonic (`def:harmonic`) if it admits some `GameMeasure` `μ`
with `IsHarmonicWith u μ`. -/
@[expose] def IsHarmonic (u : ι → (∀ j, A j) → ℝ) : Prop :=
  ∃ μ : GameMeasure A, IsHarmonicWith u μ

/-- The uniform game measure `μ_{i α_i} = 1` (`Body/Prelims.tex:130`,
`Appendix/App-Harmonic.tex:34`). -/
@[expose] def uniformMeasure (A : ι → Type*) : GameMeasure A where
  weights _ _ := 1
  pos _ _ := one_pos

/-- A finite game `u` is a **uniformly harmonic game** (UHG) (`Body/Prelims.tex:130`,
`eq:harmonic-uniform`) if it is harmonic with respect to `uniformMeasure A`. -/
@[expose] def IsUniformHarmonic (u : ι → (∀ j, A j) → ℝ) : Prop :=
  IsHarmonicWith u (uniformMeasure A)

/-- Unfolding formula for `IsUniformHarmonic` (`eq:harmonic-uniform`). -/
theorem isUniformHarmonic_iff (u : ι → (∀ j, A j) → ℝ) :
    IsUniformHarmonic u ↔
      ∀ a : ∀ j, A j, ∑ i : ι, ∑ b : A i, (u i a - u i (Function.update a i b)) = 0 := by
  simp [IsUniformHarmonic, IsHarmonicWith, uniformMeasure]

/-- Every uniformly harmonic game is harmonic. -/
theorem IsUniformHarmonic.isHarmonic {u : ι → (∀ j, A j) → ℝ} (h : IsUniformHarmonic u) :
    IsHarmonic u :=
  ⟨uniformMeasure A, h⟩

/-- `(m, q)` is a **strategic center** of finite game `u` (`prop:harmonic-center`,
`eq:harmonic-center`) if `∀ i, 0 < m i`, `q ∈ strategySpaceInt A` (fully mixed), and
`∑ i, m i * ⟪playerPayoffField u i x, x i - q i⟫_ℝ = 0` for all `x ∈ strategySpace A`. -/
@[expose] def IsStrategicCenter [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ)
    (m : ι → ℝ) (q : StrategyAmbient A) : Prop :=
  (∀ i, 0 < m i) ∧ q ∈ strategySpaceInt A ∧
    ∀ x ∈ strategySpace A, ∑ i : ι, m i * ⟪playerPayoffField u i x, x i - q i⟫_ℝ = 0

/-- Unfolding formula for `IsStrategicCenter`. -/
theorem isStrategicCenter_iff [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ)
    (m : ι → ℝ) (q : StrategyAmbient A) :
    IsStrategicCenter u m q ↔
      (∀ i, 0 < m i) ∧ q ∈ strategySpaceInt A ∧
        ∀ x ∈ strategySpace A, ∑ i : ι, m i * ⟪playerPayoffField u i x, x i - q i⟫_ℝ = 0 :=
  Iff.rfl

end HarmonicDefs

end HarmonicPrimitives

end Papers.arxiv_2412_20203
