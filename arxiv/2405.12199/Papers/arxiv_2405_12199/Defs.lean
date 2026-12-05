module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Bhasin, Sayar Karmakar, Moumanti
   Podder, Souvik Roy, "Generalized percolation games on the $2$-dimensional square lattice, and
   ergodicity of associated probabilistic cellular automata", arXiv:2405.12199,
   https://arxiv.org/abs/2405.12199. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Metrizable.Basic

/-!
# State Alphabets, Parameter Regimes, and Cellular Automata Foundations

Foundational alphabets, parameter-regime predicates, and general cellular-automaton definitions for
generalized percolation games and bond percolation games on $\mathbb{Z}^2$ (`arXiv:2405.12199`):

1. **State alphabets and orders**: `GameState` ($\mathcal{A} = \{L, W\}$), `EnvelopeState`
   ($\hat{\mathcal{A}} = \{L, D, W\}$), `GameState.swap`, `GameState.toEnvelope`,
   `EnvelopeState.Refines`, and `envelopeEncode`.
2. **Parameter spaces and regime predicates**: `GenProbBounds`, `InGenParamSpace` ($\Theta$),
   `BondProbBounds`, `InBondParamSpace` ($\Theta'$), `GenUniversalCond`, `GenRegime1`–`GenRegime4`,
   `BondRegime1Ineq`, `BondRegime2`, and `BondRegime3`.
3. **General $d$-dimensional CAs and 1D `{0, 1}` PCAs**: `DeterministicCA`, `ProbCellularAutomaton`
   (defined via `MeasureTheory.Measure.infinitePi` and `ProbabilityTheory.Kernel`), `OneDimPCA`,
   and the topological/measure-theoretic bridge `OneDimPCA.isErgodic_toProbCA_iff`.

## Main declarations

- `Papers.«arxiv-2405.12199».GameState`, `Papers.«arxiv-2405.12199».EnvelopeState`,
  `Papers.«arxiv-2405.12199».envelopeEncode`.
- `Papers.«arxiv-2405.12199».InGenParamSpace`, `Papers.«arxiv-2405.12199».InBondParamSpace`,
  `Papers.«arxiv-2405.12199».GenUniversalCond`, `Papers.«arxiv-2405.12199».GenRegime1`–`GenRegime4`,
  `Papers.«arxiv-2405.12199».BondRegime1Ineq`, `Papers.«arxiv-2405.12199».BondRegime2`,
  `Papers.«arxiv-2405.12199».BondRegime3`.
- `Papers.«arxiv-2405.12199».DeterministicCA`, `Papers.«arxiv-2405.12199».ProbCellularAutomaton`,
  `Papers.«arxiv-2405.12199».OneDimPCA`,
  `Papers.«arxiv-2405.12199».OneDimPCA.isErgodic_toProbCA_iff`.

## Source correspondence

- `Revised_version_25th_August_2025.tex`:
  `\label{sec:formal_defns_main_results}`, `\label{subsubsec:general_PCAs}`,
  `\label{subsec:relation}`.
-/

@[expose] public section

open Function MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_12199

/-! ### 1. State Alphabets and Orders -/

/-- Binary alphabet $\mathcal{A} = \{L, W\}$ of decisive outcomes in a percolation game. -/
inductive GameState : Type | L | W deriving DecidableEq, Repr

namespace GameState

/-- Finite enumeration of `GameState`. -/
instance instFintype : Fintype GameState := ⟨{.L, .W}, fun x ↦ by cases x <;> simp⟩
/-- Default state `L` on `GameState`. -/
instance instInhabited : Inhabited GameState := ⟨.L⟩
/-- Numerical rank encoding `L ↦ 0`, `W ↦ 1` inducing `L < W`. -/
def rank : GameState → ℕ | .L => 0 | .W => 1
/-- Linear order on `GameState` with `L < W`. -/
instance instLinearOrder : LinearOrder GameState :=
  LinearOrder.lift' rank (by intro a b h; cases a <;> cases b <;> simp [rank] at h ⊢)

@[simp, grind =] lemma le_L_iff (a : GameState) : a ≤ .L ↔ a = .L := by cases a <;> decide
@[simp, grind =] lemma W_le_iff (a : GameState) : .W ≤ a ↔ a = .W := by cases a <;> decide
@[simp] lemma L_le (a : GameState) : .L ≤ a := by cases a <;> decide
@[simp] lemma le_W (a : GameState) : a ≤ .W := by cases a <;> decide
@[simp] lemma L_lt_W : (.L : GameState) < .W := by decide

/-- Discrete topology on `GameState`. -/
instance instTopologicalSpace : TopologicalSpace GameState := ⊥
/-- `GameState` carries the discrete topology. -/
instance instDiscreteTopology : DiscreteTopology GameState := ⟨rfl⟩
/-- `GameState` is compact. -/
instance instCompactSpace : CompactSpace GameState := Finite.compactSpace
/-- `GameState` is second-countable. -/
instance instSecondCountableTopology : SecondCountableTopology GameState :=
  Finite.toSecondCountableTopology
/-- `GameState` is metrizable. -/
instance instMetrizableSpace : TopologicalSpace.MetrizableSpace GameState :=
  TopologicalSpace.DiscreteTopology.metrizableSpace
/-- Discrete measurable space on `GameState`. -/
instance instMeasurableSpace : MeasurableSpace GameState := ⊤
/-- Every subset of `GameState` is measurable. -/
instance instDiscreteMeasurableSpace : DiscreteMeasurableSpace GameState := inferInstance
/-- `GameState` is a Borel space. -/
instance instBorelSpace : BorelSpace GameState := DiscreteMeasurableSpace.toBorelSpace
/-- Open sets in `GameState` are measurable. -/
instance instOpensMeasurableSpace : OpensMeasurableSpace GameState := BorelSpace.opensMeasurable

/-- Involution swapping losing state `L` and winning state `W`. -/
def swap : GameState → GameState | .L => .W | .W => .L

@[simp, grind =] lemma swap_L : swap .L = .W := rfl
@[simp, grind =] lemma swap_W : swap .W = .L := rfl
@[simp, grind =] lemma swap_swap (a : GameState) : swap (swap a) = a := by cases a <;> rfl

lemma sum_univ {M : Type*} [AddCommMonoid M] (f : GameState → M) :
    ∑ a : GameState, f a = f .W + f .L := by
  change (Finset.univ : Finset GameState).sum f = f .W + f .L
  rw [show (Finset.univ : Finset GameState) = {.W, .L} by decide, Finset.sum_pair (by decide)]

end GameState

/-- Three-state alphabet $\hat{\mathcal{A}} = \{L, D, W\}$ of game outcomes and envelope PCAs. -/
inductive EnvelopeState : Type | L | D | W deriving DecidableEq, Repr

namespace EnvelopeState

/-- Finite enumeration of `EnvelopeState`. -/
instance instFintype : Fintype EnvelopeState := ⟨{.L, .D, .W}, fun x ↦ by cases x <;> simp⟩
/-- Default state `D` on `EnvelopeState`. -/
instance instInhabited : Inhabited EnvelopeState := ⟨.D⟩
/-- Numerical rank encoding `L ↦ 0`, `D ↦ 1`, `W ↦ 2` inducing `L < D < W`. -/
def rank : EnvelopeState → ℕ | .L => 0 | .D => 1 | .W => 2
/-- Linear order on `EnvelopeState` with `L < D < W`. -/
instance instLinearOrder : LinearOrder EnvelopeState :=
  LinearOrder.lift' rank (by intro a b h; cases a <;> cases b <;> simp [rank] at h ⊢)

@[simp] lemma L_lt_D : (.L : EnvelopeState) < .D := by decide
@[simp] lemma D_lt_W : (.D : EnvelopeState) < .W := by decide
@[simp] lemma L_lt_W : (.L : EnvelopeState) < .W := by decide
@[simp] lemma L_le (a : EnvelopeState) : .L ≤ a := by cases a <;> decide
@[simp] lemma le_W (a : EnvelopeState) : a ≤ .W := by cases a <;> decide

/-- Discrete topology on `EnvelopeState`. -/
instance instTopologicalSpace : TopologicalSpace EnvelopeState := ⊥
/-- `EnvelopeState` carries the discrete topology. -/
instance instDiscreteTopology : DiscreteTopology EnvelopeState := ⟨rfl⟩
/-- `EnvelopeState` is compact. -/
instance instCompactSpace : CompactSpace EnvelopeState := Finite.compactSpace
/-- `EnvelopeState` is second-countable. -/
instance instSecondCountableTopology : SecondCountableTopology EnvelopeState :=
  Finite.toSecondCountableTopology
/-- `EnvelopeState` is metrizable. -/
instance instMetrizableSpace : TopologicalSpace.MetrizableSpace EnvelopeState :=
  TopologicalSpace.DiscreteTopology.metrizableSpace
/-- Discrete measurable space on `EnvelopeState`. -/
instance instMeasurableSpace : MeasurableSpace EnvelopeState := ⊤
/-- Every subset of `EnvelopeState` is measurable. -/
instance instDiscreteMeasurableSpace : DiscreteMeasurableSpace EnvelopeState := inferInstance
/-- `EnvelopeState` is a Borel space. -/
instance instBorelSpace : BorelSpace EnvelopeState := DiscreteMeasurableSpace.toBorelSpace
/-- Open sets in `EnvelopeState` are measurable. -/
instance instOpensMeasurableSpace : OpensMeasurableSpace EnvelopeState := BorelSpace.opensMeasurable

lemma sum_univ {M : Type*} [AddCommMonoid M] (f : EnvelopeState → M) :
    ∑ a : EnvelopeState, f a = f .W + f .D + f .L := by
  change (Finset.univ : Finset EnvelopeState).sum f = f .W + f .D + f .L
  rw [show (Finset.univ : Finset EnvelopeState) = {.W, .D, .L} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]

/-- Information-refinement relation on `EnvelopeState` (`b = D ∨ a = b`). -/
def Refines (a b : EnvelopeState) : Prop := b = .D ∨ a = b

lemma refines_def (a b : EnvelopeState) : Refines a b ↔ b = .D ∨ a = b := Iff.rfl
@[simp] lemma refines_D (a : EnvelopeState) : Refines a .D := Or.inl rfl
@[simp] lemma refines_refl (a : EnvelopeState) : Refines a a := Or.inr rfl
@[simp, grind =] lemma refines_L_iff (a : EnvelopeState) : Refines a .L ↔ a = .L := by
  simp [Refines]
@[simp, grind =] lemma refines_W_iff (a : EnvelopeState) : Refines a .W ↔ a = .W := by
  simp [Refines]

end EnvelopeState

/-- Canonical inclusion $\mathcal{A} = \{L, W\} \hookrightarrow \hat{\mathcal{A}} = \{L, D, W\}$. -/
def GameState.toEnvelope : GameState → EnvelopeState | .L => .L | .W => .W

namespace GameState

@[simp, grind =] lemma toEnvelope_L : GameState.toEnvelope .L = .L := rfl
@[simp, grind =] lemma toEnvelope_W : GameState.toEnvelope .W = .W := rfl
lemma toEnvelope_injective : Injective toEnvelope := by
  intro a b h; cases a <;> cases b <;> simp [toEnvelope] at h ⊢
lemma continuous_toEnvelope : Continuous toEnvelope := continuous_of_discreteTopology
lemma measurable_toEnvelope : Measurable toEnvelope := Measurable.of_discrete
lemma strictMono_toEnvelope : StrictMono toEnvelope := by
  intro a b hab; cases a <;> cases b <;> revert hab <;> decide
@[simp] lemma toEnvelope_ne_D (a : GameState) : a.toEnvelope ≠ .D := by cases a <;> decide

end GameState

/-- Encodes a pair of `GameState` outcomes into `EnvelopeState` (`D` when distinct). -/
def envelopeEncode : GameState → GameState → EnvelopeState
  | .L, .L => .L | .W, .W => .W | _, _ => .D

@[simp, grind =] lemma envelopeEncode_L_L : envelopeEncode .L .L = .L := rfl
@[simp, grind =] lemma envelopeEncode_W_W : envelopeEncode .W .W = .W := rfl
@[simp, grind =] lemma envelopeEncode_L_W : envelopeEncode .L .W = .D := rfl
@[simp, grind =] lemma envelopeEncode_W_L : envelopeEncode .W .L = .D := rfl
@[simp] lemma envelopeEncode_self (a : GameState) : envelopeEncode a a = a.toEnvelope := by
  cases a <;> rfl
lemma envelopeEncode_eq_D_iff {a b : GameState} (hab : a ≤ b) :
    envelopeEncode a b = .D ↔ a = .L ∧ b = .W := by cases a <;> cases b <;> simp at hab ⊢

/-! ### 2. Parameter Spaces and Regime Predicates -/

/-- Probability bounds $p \ge 0$, $q \ge 0$, $p + q \le 1$, and $0 \le r \le 1$ for
$\widehat{G}_{p,q,r}$. -/
def GenProbBounds (p q r : ℝ) : Prop := 0 ≤ p ∧ 0 ≤ q ∧ p + q ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1

@[simp, grind =] lemma genProbBounds_iff (p q r : ℝ) :
    GenProbBounds p q r ↔ 0 ≤ p ∧ 0 ≤ q ∧ p + q ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1 := Iff.rfl
lemma genProbBounds_def (p q r : ℝ) :
    GenProbBounds p q r ↔ 0 ≤ p ∧ 0 ≤ q ∧ p + q ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1 := Iff.rfl

namespace GenProbBounds

lemma p_nonneg {p q r : ℝ} (h : GenProbBounds p q r) : 0 ≤ p := h.1
lemma q_nonneg {p q r : ℝ} (h : GenProbBounds p q r) : 0 ≤ q := h.2.1
lemma add_le_one {p q r : ℝ} (h : GenProbBounds p q r) : p + q ≤ 1 := h.2.2.1
lemma r_nonneg {p q r : ℝ} (h : GenProbBounds p q r) : 0 ≤ r := h.2.2.2.1
lemma r_le_one {p q r : ℝ} (h : GenProbBounds p q r) : r ≤ 1 := h.2.2.2.2
lemma p_le_one {p q r : ℝ} (h : GenProbBounds p q r) : p ≤ 1 := by
  linarith [h.q_nonneg, h.add_le_one]
lemma q_le_one {p q r : ℝ} (h : GenProbBounds p q r) : q ≤ 1 := by
  linarith [h.p_nonneg, h.add_le_one]
lemma one_sub_p_sub_q_nonneg {p q r : ℝ} (h : GenProbBounds p q r) : 0 ≤ 1 - p - q := by
  linarith [h.add_le_one]
lemma one_sub_r_nonneg {p q r : ℝ} (h : GenProbBounds p q r) : 0 ≤ 1 - r := by
  linarith [h.r_le_one]

end GenProbBounds

/-- Parameter space $\Theta = \{(p, q, r) \in [0, 1]^3 : p + q + r > 0,\; p + q \le 1\}$. -/
def InGenParamSpace (p q r : ℝ) : Prop :=
  0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1 ∧ 0 < p + q + r ∧ p + q ≤ 1

@[simp, grind =] lemma inGenParamSpace_iff (p q r : ℝ) :
    InGenParamSpace p q r ↔
      0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1 ∧ 0 < p + q + r ∧ p + q ≤ 1 := Iff.rfl
lemma InGenParamSpace.genProbBounds {p q r : ℝ} (h : InGenParamSpace p q r) :
    GenProbBounds p q r := ⟨h.1, h.2.2.1, h.2.2.2.2.2.2.2, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- Probability bounds $r' \ge 0$, $s' \ge 0$, and $r' + s' \le 1$ for $\widehat{E}_{r',s'}$. -/
def BondProbBounds (r' s' : ℝ) : Prop := 0 ≤ r' ∧ 0 ≤ s' ∧ r' + s' ≤ 1

@[simp, grind =] lemma bondProbBounds_iff (r' s' : ℝ) :
    BondProbBounds r' s' ↔ 0 ≤ r' ∧ 0 ≤ s' ∧ r' + s' ≤ 1 := Iff.rfl
lemma bondProbBounds_def (r' s' : ℝ) :
    BondProbBounds r' s' ↔ 0 ≤ r' ∧ 0 ≤ s' ∧ r' + s' ≤ 1 := Iff.rfl

namespace BondProbBounds

lemma r'_nonneg {r' s' : ℝ} (h : BondProbBounds r' s') : 0 ≤ r' := h.1
lemma s'_nonneg {r' s' : ℝ} (h : BondProbBounds r' s') : 0 ≤ s' := h.2.1
lemma add_le_one {r' s' : ℝ} (h : BondProbBounds r' s') : r' + s' ≤ 1 := h.2.2
lemma r'_le_one {r' s' : ℝ} (h : BondProbBounds r' s') : r' ≤ 1 := by
  linarith [h.s'_nonneg, h.add_le_one]
lemma s'_le_one {r' s' : ℝ} (h : BondProbBounds r' s') : s' ≤ 1 := by
  linarith [h.r'_nonneg, h.add_le_one]
lemma one_sub_add_nonneg {r' s' : ℝ} (h : BondProbBounds r' s') : 0 ≤ 1 - r' - s' := by
  linarith [h.add_le_one]

end BondProbBounds

/-- Parameter space $\Theta' = \{(r', s') \in [0, 1]^2 : 0 < r' + s' \le 1\}$. -/
def InBondParamSpace (r' s' : ℝ) : Prop :=
  0 ≤ r' ∧ r' ≤ 1 ∧ 0 ≤ s' ∧ s' ≤ 1 ∧ 0 < r' + s' ∧ r' + s' ≤ 1

@[simp, grind =] lemma inBondParamSpace_iff (r' s' : ℝ) :
    InBondParamSpace r' s' ↔
      0 ≤ r' ∧ r' ≤ 1 ∧ 0 ≤ s' ∧ s' ≤ 1 ∧ 0 < r' + s' ∧ r' + s' ≤ 1 := Iff.rfl
lemma InBondParamSpace.bondProbBounds {r' s' : ℝ} (h : InBondParamSpace r' s') :
    BondProbBounds r' s' := ⟨h.1, h.2.2.1, h.2.2.2.2.2⟩

/-- Universal polynomial inequality $2(p+q) + 6r^2 + 3r(p+2q) \ge 4r + (p+q)^2$. -/
def GenUniversalCond (p q r : ℝ) : Prop :=
  4 * r + (p + q) ^ 2 ≤ 2 * (p + q) + 6 * r ^ 2 + 3 * r * (p + 2 * q)

@[simp, grind =] lemma genUniversalCond_iff (p q r : ℝ) :
    GenUniversalCond p q r ↔
      4 * r + (p + q) ^ 2 ≤ 2 * (p + q) + 6 * r ^ 2 + 3 * r * (p + 2 * q) := Iff.rfl
lemma genUniversalCond_def (p q r : ℝ) :
    GenUniversalCond p q r ↔
      4 * r + (p + q) ^ 2 ≤ 2 * (p + q) + 6 * r ^ 2 + 3 * r * (p + 2 * q) := Iff.rfl

/-- First parameter sub-regime $p(1-p) \le q(1 - q - r(1 - p - q))$. -/
def GenRegime1 (p q r : ℝ) : Prop := p * (1 - p) ≤ q * (1 - q - r * (1 - p - q))

@[simp, grind =] lemma genRegime1_iff (p q r : ℝ) :
    GenRegime1 p q r ↔ p * (1 - p) ≤ q * (1 - q - r * (1 - p - q)) := Iff.rfl
lemma genRegime1_def (p q r : ℝ) :
    GenRegime1 p q r ↔ p * (1 - p) ≤ q * (1 - q - r * (1 - p - q)) := Iff.rfl

/-- Second parameter sub-regime for generalized percolation games. -/
def GenRegime2 (p q r : ℝ) : Prop :=
  q * (1 - q - r * (1 - p - q)) < p * (1 - p) ∧
    p * (1 - p) ≤ (q + r * (1 - p - q)) * (1 - q - r * (1 - p - q)) ∧
    p - 2 * q + p * q + q * r - 3 * p * r - 2 * p ^ 2 + 3 * q ^ 2 ≤ 0

@[simp, grind =] lemma genRegime2_iff (p q r : ℝ) :
    GenRegime2 p q r ↔
      q * (1 - q - r * (1 - p - q)) < p * (1 - p) ∧
        p * (1 - p) ≤ (q + r * (1 - p - q)) * (1 - q - r * (1 - p - q)) ∧
        p - 2 * q + p * q + q * r - 3 * p * r - 2 * p ^ 2 + 3 * q ^ 2 ≤ 0 := Iff.rfl
lemma genRegime2_def (p q r : ℝ) :
    GenRegime2 p q r ↔
      q * (1 - q - r * (1 - p - q)) < p * (1 - p) ∧
        p * (1 - p) ≤ (q + r * (1 - p - q)) * (1 - q - r * (1 - p - q)) ∧
        p - 2 * q + p * q + q * r - 3 * p * r - 2 * p ^ 2 + 3 * q ^ 2 ≤ 0 := Iff.rfl

/-- Third parameter sub-regime for generalized percolation games. -/
def GenRegime3 (p q r : ℝ) : Prop :=
  q * (1 - q - r * (1 - p - q)) < p * (1 - p) ∧
    p * (1 - p) ≤ (q + r * (1 - p - q)) * (1 - q - r * (1 - p - q)) ∧
    0 < p - 2 * q + p * q + q * r - 3 * p * r - 2 * p ^ 2 + 3 * q ^ 2 ∧
    4 * r + p ^ 2 + 4 * q ^ 2 + 5 * p * q ≤
      p + 4 * q + 9 * p * r + 5 * q * r + 6 * r ^ 2

@[simp, grind =] lemma genRegime3_iff (p q r : ℝ) :
    GenRegime3 p q r ↔
      q * (1 - q - r * (1 - p - q)) < p * (1 - p) ∧
        p * (1 - p) ≤ (q + r * (1 - p - q)) * (1 - q - r * (1 - p - q)) ∧
        0 < p - 2 * q + p * q + q * r - 3 * p * r - 2 * p ^ 2 + 3 * q ^ 2 ∧
        4 * r + p ^ 2 + 4 * q ^ 2 + 5 * p * q ≤
          p + 4 * q + 9 * p * r + 5 * q * r + 6 * r ^ 2 := Iff.rfl
lemma genRegime3_def (p q r : ℝ) :
    GenRegime3 p q r ↔
      q * (1 - q - r * (1 - p - q)) < p * (1 - p) ∧
        p * (1 - p) ≤ (q + r * (1 - p - q)) * (1 - q - r * (1 - p - q)) ∧
        0 < p - 2 * q + p * q + q * r - 3 * p * r - 2 * p ^ 2 + 3 * q ^ 2 ∧
        4 * r + p ^ 2 + 4 * q ^ 2 + 5 * p * q ≤
          p + 4 * q + 9 * p * r + 5 * q * r + 6 * r ^ 2 := Iff.rfl

/-- Fourth parameter sub-regime for generalized percolation games. -/
def GenRegime4 (p q r : ℝ) : Prop :=
  q + r * (1 - p - q) < p ∧
    4 * r + 6 * p * q + 7 * q ^ 2 ≤ 6 * q + 10 * p * r + 4 * q * r + p ^ 2 + 6 * r ^ 2

@[simp, grind =] lemma genRegime4_iff (p q r : ℝ) :
    GenRegime4 p q r ↔
      q + r * (1 - p - q) < p ∧
        4 * r + 6 * p * q + 7 * q ^ 2 ≤
          6 * q + 10 * p * r + 4 * q * r + p ^ 2 + 6 * r ^ 2 := Iff.rfl
lemma genRegime4_def (p q r : ℝ) :
    GenRegime4 p q r ↔
      q + r * (1 - p - q) < p ∧
        4 * r + 6 * p * q + 7 * q ^ 2 ≤
          6 * q + 10 * p * r + 4 * q * r + p ^ 2 + 6 * r ^ 2 := Iff.rfl

/-- Rational inequality defining the small-parameter zero-draw regime `(B1)` for bond games. -/
def BondRegime1Ineq (r' s' : ℝ) : Prop :=
  2 * r' / (1 - s') + 9 * (2 * s' - s' ^ 2) ^ 3 / 2 +
      16 * (2 * s' - s' ^ 2) ^ 2 * r' / (1 - s') +
      43 * (2 * s' - s' ^ 2) * r' ^ 2 / (2 * (1 - s') ^ 2) +
      5 * r' ^ 3 / (1 - s') ^ 3 ≤
    3 * (2 * s' - s' ^ 2) ^ 2 / 2 + 8 * (2 * s' - s' ^ 2) * r' / (1 - s') +
      11 * r' ^ 2 / (2 * (1 - s') ^ 2)

@[simp, grind =] lemma bondRegime1Ineq_iff (r' s' : ℝ) :
    BondRegime1Ineq r' s' ↔
      2 * r' / (1 - s') + 9 * (2 * s' - s' ^ 2) ^ 3 / 2 +
          16 * (2 * s' - s' ^ 2) ^ 2 * r' / (1 - s') +
          43 * (2 * s' - s' ^ 2) * r' ^ 2 / (2 * (1 - s') ^ 2) +
          5 * r' ^ 3 / (1 - s') ^ 3 ≤
        3 * (2 * s' - s' ^ 2) ^ 2 / 2 + 8 * (2 * s' - s' ^ 2) * r' / (1 - s') +
          11 * r' ^ 2 / (2 * (1 - s') ^ 2) := Iff.rfl
lemma bondRegime1Ineq_def (r' s' : ℝ) :
    BondRegime1Ineq r' s' ↔
      2 * r' / (1 - s') + 9 * (2 * s' - s' ^ 2) ^ 3 / 2 +
          16 * (2 * s' - s' ^ 2) ^ 2 * r' / (1 - s') +
          43 * (2 * s' - s' ^ 2) * r' ^ 2 / (2 * (1 - s') ^ 2) +
          5 * r' ^ 3 / (1 - s') ^ 3 ≤
        3 * (2 * s' - s' ^ 2) ^ 2 / 2 + 8 * (2 * s' - s' ^ 2) * r' / (1 - s') +
          11 * r' ^ 2 / (2 * (1 - s') ^ 2) := Iff.rfl

/-- Second zero-draw regime `(B2)` for bond percolation games ($s' = 0$, $r' > 0.157175$). -/
def BondRegime2 (r' s' : ℝ) : Prop := s' = 0 ∧ (157175 : ℝ) / 1000000 < r'

@[simp, grind =] lemma bondRegime2_iff (r' s' : ℝ) :
    BondRegime2 r' s' ↔ s' = 0 ∧ (157175 : ℝ) / 1000000 < r' := Iff.rfl
lemma bondRegime2_def (r' s' : ℝ) :
    BondRegime2 r' s' ↔ s' = 0 ∧ (157175 : ℝ) / 1000000 < r' := Iff.rfl

/-- Third zero-draw regime `(B3)` for bond percolation games ($r' = s' \ge 0.10883$). -/
def BondRegime3 (r' s' : ℝ) : Prop := r' = s' ∧ (10883 : ℝ) / 100000 ≤ r'

@[simp, grind =] lemma bondRegime3_iff (r' s' : ℝ) :
    BondRegime3 r' s' ↔ r' = s' ∧ (10883 : ℝ) / 100000 ≤ r' := Iff.rfl
lemma bondRegime3_def (r' s' : ℝ) :
    BondRegime3 r' s' ↔ r' = s' ∧ (10883 : ℝ) / 100000 ≤ r' := Iff.rfl

/-! ### 3. General $d$-Dimensional Cellular Automata and 1D `{0, 1}` PCAs -/

/-- A $d$-dimensional deterministic cellular automaton on $\mathcal{A}^{\mathbb{Z}^d}$. -/
structure DeterministicCA (d : ℕ) (A : Type*) (m : ℕ) where
  /-- Neighborhood displacement vectors $\mathbf{y}_1, \ldots, \mathbf{y}_m \in \mathbb{Z}^d$. -/
  nbhd : Fin m → (Fin d → ℤ)
  /-- Local deterministic update map $f : \mathcal{A}^m \to \mathcal{A}$. -/
  rule : (Fin m → A) → A

/-- Synchronous global update map of a deterministic cellular automaton. -/
def DeterministicCA.step {d m : ℕ} {A : Type*} (C : DeterministicCA d A m)
    (η : (Fin d → ℤ) → A) : (Fin d → ℤ) → A :=
  fun x ↦ C.rule (fun i ↦ η (x + C.nbhd i))

@[simp, grind =] lemma DeterministicCA.step_apply {d m : ℕ} {A : Type*} (C : DeterministicCA d A m)
    (η : (Fin d → ℤ) → A) (x : Fin d → ℤ) :
    C.step η x = C.rule (fun i ↦ η (x + C.nbhd i)) := rfl

private lemma measurable_infinitePi_of_measurable {Ω ι A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] (μ : Ω → ι → Measure A)
    [∀ η x, IsProbabilityMeasure (μ η x)]
    (hm : ∀ (x : ι) (t : Set A), MeasurableSet t → Measurable (fun η ↦ μ η x t)) :
    Measurable (fun η ↦ Measure.infinitePi (μ η)) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (generateFrom_measurableCylinders (α := fun _ : ι ↦ A)).symm isPiSystem_measurableCylinders ?_
  intro s hs
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders s).mp hs
  have hmeas_pi : Measurable (fun η : Ω ↦ Measure.pi (fun i : I ↦ μ η i.1)) := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (generateFrom_pi (α := fun _ : I ↦ A)).symm isPiSystem_pi ?_
    intro B hB
    rcases hB with ⟨t, ht_meas, rfl⟩
    have hprod : (fun η : Ω ↦ Measure.pi (fun i : I ↦ μ η i.1) (Set.univ.pi t)) =
        fun η ↦ ∏ i : I, μ η i.1 (t i) := funext fun η ↦ Measure.pi_pi (fun i : I ↦ μ η i.1) t
    rw [hprod]
    exact Finset.measurable_prod Finset.univ (fun i _ ↦ hm i.1 (t i) (ht_meas i (Set.mem_univ i)))
  have hmeas : Measurable (fun η : Ω ↦ Measure.pi (fun i : I ↦ μ η i.1) S) :=
    (Measure.measurable_coe hS).comp hmeas_pi
  have hcyl : (fun η : Ω ↦ Measure.infinitePi (μ η) (cylinder I S)) =
      fun η ↦ Measure.pi (fun i : I ↦ μ η i.1) S :=
    funext fun η ↦ Measure.infinitePi_cylinder (μ η) hS
  rwa [hcyl]

/-- A $d$-dimensional probabilistic cellular automaton on $\Omega = \mathcal{A}^{\mathbb{Z}^d}$. -/
structure ProbCellularAutomaton (d : ℕ) (A : Type*) [Fintype A] (m : ℕ) where
  /-- Neighborhood displacement vectors $\mathbf{y}_1, \ldots, \mathbf{y}_m \in \mathbb{Z}^d$. -/
  nbhd : Fin m → (Fin d → ℤ)
  /-- Local stochastic transition matrix $\varphi : \mathcal{A}^m \times \mathcal{A} \to [0, 1]$. -/
  φ : (Fin m → A) → A → ℝ
  /-- Nonnegativity of local transition probabilities. -/
  φ_nonneg : ∀ u b, 0 ≤ φ u b
  /-- Normalization $\sum_{b \in \mathcal{A}} \varphi(u, b) = 1$. -/
  φ_sum_one : ∀ u, ∑ b, φ u b = 1

namespace ProbCellularAutomaton

section GeneralAlphabet
variable {d m : ℕ} {A : Type*} [Fintype A]

/-- Local transition probability mass function $\varphi(u, \cdot)$ for $u \in \mathcal{A}^m$. -/
noncomputable def localPMF (F : ProbCellularAutomaton d A m) (u : Fin m → A) : PMF A :=
  PMF.ofFintype (fun b ↦ ENNReal.ofReal (F.φ u b)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ F.φ_nonneg u b), F.φ_sum_one u,
      ENNReal.ofReal_one])

@[simp, grind =] lemma localPMF_apply (F : ProbCellularAutomaton d A m) (u : Fin m → A) (b : A) :
    F.localPMF u b = ENNReal.ofReal (F.φ u b) := rfl

lemma φ_le_one (F : ProbCellularAutomaton d A m) (u : Fin m → A) (b : A) : F.φ u b ≤ 1 := by
  rw [← F.φ_sum_one u]
  exact Finset.single_le_sum (fun a _ ↦ F.φ_nonneg u a) (Finset.mem_univ b)

section MeasurableOnly
variable [MeasurableSpace A] [DiscreteMeasurableSpace A]

/-- Independent product distribution of $F\eta \in \mathcal{A}^{\mathbb{Z}^d}$ given $\eta$. -/
noncomputable def nextMeasure (F : ProbCellularAutomaton d A m)
    (η : (Fin d → ℤ) → A) : Measure ((Fin d → ℤ) → A) :=
  Measure.infinitePi (fun x ↦ (F.localPMF (fun i ↦ η (x + F.nbhd i))).toMeasure)

/-- `F.nextMeasure η` is a probability measure on $\mathcal{A}^{\mathbb{Z}^d}$. -/
instance instIsProbabilityMeasureNextMeasure (F : ProbCellularAutomaton d A m)
    (η : (Fin d → ℤ) → A) : IsProbabilityMeasure (F.nextMeasure η) := by
  unfold nextMeasure; infer_instance

/-- Finite-cylinder product formula for one-step updates of a $d$-dimensional PCA. -/
lemma nextMeasure_pi (F : ProbCellularAutomaton d A m) (η : (Fin d → ℤ) → A)
    (s : Finset (Fin d → ℤ)) (t : (Fin d → ℤ) → Set A) :
    F.nextMeasure η ((s : Set (Fin d → ℤ)).pi t) =
      ∏ x ∈ s, (F.localPMF (fun i ↦ η (x + F.nbhd i))).toMeasure (t x) :=
  Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)

/-- Finite-cylinder singleton product formula for one-step updates of a $d$-dimensional PCA. -/
lemma nextMeasure_pi_singleton (F : ProbCellularAutomaton d A m) (η : (Fin d → ℤ) → A)
    (s : Finset (Fin d → ℤ)) (b : (Fin d → ℤ) → A) :
    F.nextMeasure η ((s : Set (Fin d → ℤ)).pi (fun x ↦ {b x})) =
      ENNReal.ofReal (∏ x ∈ s, F.φ (fun i ↦ η (x + F.nbhd i)) (b x)) := by
  rw [F.nextMeasure_pi]
  have hsing : ∀ (u : Fin m → A) (a : A), (F.localPMF u).toMeasure {a} = ENNReal.ofReal (F.φ u a) :=
    fun u a ↦ ((F.localPMF u).toMeasure_apply_singleton a MeasurableSet.of_discrete).trans rfl
  simp_rw [hsing]
  rw [ENNReal.ofReal_prod_of_nonneg (fun x _ ↦ F.φ_nonneg _ _)]

/-- Measurability of `η ↦ F.nextMeasure η`. -/
lemma measurable_nextMeasure (F : ProbCellularAutomaton d A m) : Measurable F.nextMeasure := by
  refine measurable_infinitePi_of_measurable _ (fun x t _ ↦ ?_)
  have hproj : Measurable (fun η : (Fin d → ℤ) → A ↦ fun i : Fin m ↦ η (x + F.nbhd i)) :=
    Measurable.of_eval (fun i ↦ measurable_pi_apply (x + F.nbhd i))
  exact (Measurable.of_discrete (f := fun u : Fin m → A ↦ (F.localPMF u).toMeasure t)).comp hproj

/-- Markov transition kernel of a $d$-dimensional PCA on $\mathcal{A}^{\mathbb{Z}^d}$. -/
noncomputable def kernel (F : ProbCellularAutomaton d A m) :
    Kernel ((Fin d → ℤ) → A) ((Fin d → ℤ) → A) := ⟨F.nextMeasure, F.measurable_nextMeasure⟩

@[simp, grind =] lemma kernel_apply (F : ProbCellularAutomaton d A m) (η : (Fin d → ℤ) → A) :
    F.kernel η = F.nextMeasure η := rfl

/-- The PCA transition kernel is a Markov kernel. -/
instance instIsMarkovKernel (F : ProbCellularAutomaton d A m) : IsMarkovKernel F.kernel :=
  ⟨fun η ↦ F.instIsProbabilityMeasureNextMeasure η⟩

/-- Pushforward operator $\mu \mapsto F\mu$ on probability measures over
$\mathcal{A}^{\mathbb{Z}^d}$. -/
noncomputable def step (F : ProbCellularAutomaton d A m)
    (μ : ProbabilityMeasure ((Fin d → ℤ) → A)) : ProbabilityMeasure ((Fin d → ℤ) → A) :=
  ⟨(μ : Measure ((Fin d → ℤ) → A)).bind F.kernel, isProbabilityMeasure_bind F.kernel.aemeasurable
    (Eventually.of_forall fun η ↦ F.instIsProbabilityMeasureNextMeasure η)⟩

@[simp, grind =] lemma coe_step (F : ProbCellularAutomaton d A m)
    (μ : ProbabilityMeasure ((Fin d → ℤ) → A)) :
    ((F.step μ : ProbabilityMeasure ((Fin d → ℤ) → A)) : Measure ((Fin d → ℤ) → A)) =
      (μ : Measure ((Fin d → ℤ) → A)).bind F.kernel := rfl

lemma step_apply (F : ProbCellularAutomaton d A m)
    (μ : ProbabilityMeasure ((Fin d → ℤ) → A)) {s : Set ((Fin d → ℤ) → A)} (hs : MeasurableSet s) :
    (F.step μ : Measure ((Fin d → ℤ) → A)) s =
      ∫⁻ η, F.nextMeasure η s ∂(μ : Measure ((Fin d → ℤ) → A)) := by
  rw [coe_step, Measure.bind_apply hs F.kernel.aemeasurable]; rfl

/-- Stationarity predicate $F\mu = \mu$ on $\mathcal{A}^{\mathbb{Z}^d}$. -/
def IsStationary (F : ProbCellularAutomaton d A m)
    (μ : ProbabilityMeasure ((Fin d → ℤ) → A)) : Prop := F.step μ = μ

@[simp, grind =] lemma isStationary_iff (F : ProbCellularAutomaton d A m)
    (μ : ProbabilityMeasure ((Fin d → ℤ) → A)) : F.IsStationary μ ↔ F.step μ = μ := Iff.rfl

/-- Ergodicity of a $d$-dimensional PCA: unique stationary measure $\mu$ and weak convergence
$F^t \nu \to \mu$ from every initial probability measure $\nu$. -/
def IsErgodic [TopologicalSpace A] [SecondCountableTopology A] [BorelSpace A]
    (F : ProbCellularAutomaton d A m) : Prop :=
  ∃ μ : ProbabilityMeasure ((Fin d → ℤ) → A),
    F.IsStationary μ ∧ (∀ μ', F.IsStationary μ' → μ' = μ) ∧
      ∀ ν : ProbabilityMeasure ((Fin d → ℤ) → A), Tendsto (fun t ↦ F.step^[t] ν) atTop (𝓝 μ)

lemma isErgodic_def [TopologicalSpace A] [SecondCountableTopology A] [BorelSpace A]
    (F : ProbCellularAutomaton d A m) :
    F.IsErgodic ↔
      ∃ μ : ProbabilityMeasure ((Fin d → ℤ) → A),
        F.IsStationary μ ∧ (∀ μ', F.IsStationary μ' → μ' = μ) ∧
          ∀ ν : ProbabilityMeasure ((Fin d → ℤ) → A),
            Tendsto (fun t ↦ F.step^[t] ν) atTop (𝓝 μ) := Iff.rfl

end MeasurableOnly
end GeneralAlphabet
end ProbCellularAutomaton

/-- Specialization of a $1$-dimensional PCA on $\mathcal{A}^{\mathbb{Z}}$ with neighborhood
$\mathcal{N} = \{0, 1\}$. -/
@[ext]
structure OneDimPCA (A : Type*) [Fintype A] where
  /-- Local stochastic transition rule $\varphi : \mathcal{A}^2 \times \mathcal{A} \to [0, 1]$. -/
  φ : A → A → A → ℝ
  /-- Nonnegativity of transition probabilities. -/
  φ_nonneg : ∀ a₀ a₁ b, 0 ≤ φ a₀ a₁ b
  /-- Row-sum normalization $\sum_{b \in \mathcal{A}} \varphi(a_0, a_1, b) = 1$. -/
  φ_sum_one : ∀ a₀ a₁, ∑ b, φ a₀ a₁ b = 1

namespace OneDimPCA

/-- Canonical coordinate equivalence `(Fin 1 → ℤ) ≃ ℤ`. -/
def finOneIntEquiv : (Fin 1 → ℤ) ≃ ℤ where
  toFun x := x 0
  invFun z _ := z
  left_inv x := by ext i; rw [Subsingleton.elim i 0]
  right_inv _ := rfl

/-- Homeomorphism `((Fin 1 → ℤ) → A) ≃ₜ (ℤ → A)` identifying 1D CA configurations with sequences. -/
def configHomeomorph1D {A : Type*} [TopologicalSpace A] : ((Fin 1 → ℤ) → A) ≃ₜ (ℤ → A) :=
  Homeomorph.piCongrLeft (Y := fun _ : ℤ ↦ A) finOneIntEquiv

@[simp] lemma configHomeomorph1D_apply {A : Type*} [TopologicalSpace A]
    (η : (Fin 1 → ℤ) → A) (z : ℤ) :
    configHomeomorph1D η z = η (fun _ ↦ z) :=
  Homeomorph.piCongrLeft_apply_apply (Y := fun _ : ℤ ↦ A) finOneIntEquiv η (fun _ ↦ z)

@[simp] lemma configHomeomorph1D_symm_apply {A : Type*} [TopologicalSpace A]
    (η : ℤ → A) (x : Fin 1 → ℤ) :
    configHomeomorph1D.symm η x = η (x 0) := rfl

section GeneralAlphabet
variable {A : Type*} [Fintype A]

/-- Local transition probability mass function $\varphi(a_0, a_1, \cdot)$ on $\mathcal{A}$. -/
noncomputable def localPMF (F : OneDimPCA A) (a₀ a₁ : A) : PMF A :=
  PMF.ofFintype (fun b ↦ ENNReal.ofReal (F.φ a₀ a₁ b)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ F.φ_nonneg a₀ a₁ b), F.φ_sum_one a₀ a₁,
      ENNReal.ofReal_one])

@[simp, grind =] lemma localPMF_apply (F : OneDimPCA A) (a₀ a₁ b : A) :
    F.localPMF a₀ a₁ b = ENNReal.ofReal (F.φ a₀ a₁ b) := rfl

lemma φ_le_one (F : OneDimPCA A) (a₀ a₁ b : A) : F.φ a₀ a₁ b ≤ 1 := by
  rw [← F.φ_sum_one a₀ a₁]
  exact Finset.single_le_sum (fun c _ ↦ F.φ_nonneg a₀ a₁ c) (Finset.mem_univ b)

/-- Representation of `OneDimPCA` as a `ProbCellularAutomaton 1 A 2` with neighborhood `{0, 1}`. -/
def toProbCA (F : OneDimPCA A) : ProbCellularAutomaton 1 A 2 :=
  ⟨![fun _ ↦ 0, fun _ ↦ 1], fun u b ↦ F.φ (u 0) (u 1) b,
    fun u b ↦ F.φ_nonneg (u 0) (u 1) b, fun u ↦ F.φ_sum_one (u 0) (u 1)⟩

@[simp, grind =] lemma toProbCA_φ (F : OneDimPCA A) (u : Fin 2 → A) (b : A) :
    F.toProbCA.φ u b = F.φ (u 0) (u 1) b := rfl

section MeasurableOnly
variable [MeasurableSpace A] [DiscreteMeasurableSpace A]

/-- Product transition measure of $F\eta$ on $\mathcal{A}^{\mathbb{Z}}$ given $\eta$. -/
noncomputable def nextMeasure (F : OneDimPCA A) (η : ℤ → A) : Measure (ℤ → A) :=
  Measure.infinitePi (fun x ↦ (F.localPMF (η x) (η (x + 1))).toMeasure)

/-- `F.nextMeasure η` is a probability measure on $\mathcal{A}^{\mathbb{Z}}$. -/
instance instIsProbabilityMeasureNextMeasure (F : OneDimPCA A) (η : ℤ → A) :
    IsProbabilityMeasure (F.nextMeasure η) := by unfold nextMeasure; infer_instance

/-- Finite-cylinder product formula for `OneDimPCA.nextMeasure`. -/
lemma nextMeasure_pi (F : OneDimPCA A) (η : ℤ → A) (s : Finset ℤ) (t : ℤ → Set A) :
    F.nextMeasure η ((s : Set ℤ).pi t) =
      ∏ x ∈ s, (F.localPMF (η x) (η (x + 1))).toMeasure (t x) :=
  Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)

/-- Finite-cylinder singleton product formula for `OneDimPCA.nextMeasure`. -/
lemma nextMeasure_pi_singleton (F : OneDimPCA A) (η : ℤ → A) (s : Finset ℤ) (b : ℤ → A) :
    F.nextMeasure η ((s : Set ℤ).pi (fun x ↦ {b x})) =
      ENNReal.ofReal (∏ x ∈ s, F.φ (η x) (η (x + 1)) (b x)) := by
  rw [F.nextMeasure_pi]
  have hsing : ∀ a₀ a₁ a : A, (F.localPMF a₀ a₁).toMeasure {a} = ENNReal.ofReal (F.φ a₀ a₁ a) :=
    fun a₀ a₁ a ↦ ((F.localPMF a₀ a₁).toMeasure_apply_singleton a MeasurableSet.of_discrete).trans
      rfl
  simp_rw [hsing]
  rw [ENNReal.ofReal_prod_of_nonneg (fun x _ ↦ F.φ_nonneg _ _ _)]

/-- Measurability of `η ↦ F.nextMeasure η` on $\mathcal{A}^{\mathbb{Z}}$. -/
lemma measurable_nextMeasure (F : OneDimPCA A) : Measurable F.nextMeasure := by
  classical
  refine @measurable_infinitePi_of_measurable (ℤ → A) ℤ A _ _
    (fun η x ↦ (F.localPMF (η x) (η (x + 1))).toMeasure)
    (fun η x ↦ PMF.toMeasure.isProbabilityMeasure _) (fun x t _ ↦ ?_)
  let c : A → A → ℝ≥0∞ := fun a₀ a₁ ↦ (F.localPMF a₀ a₁).toMeasure t
  have hfn : (fun η : ℤ → A ↦ (F.localPMF (η x) (η (x + 1))).toMeasure t) =
      fun η ↦ ∑ p : A × A,
        (((fun ξ : ℤ → A ↦ ξ x) ⁻¹' {p.1}) ∩ ((fun ξ : ℤ → A ↦ ξ (x + 1)) ⁻¹' {p.2})).indicator
          (fun _ ↦ c p.1 p.2) η := by
    ext η
    rw [Finset.sum_eq_single (η x, η (x + 1))]
    · simp [c]
    · rintro ⟨a₀, a₁⟩ _ hne
      refine Set.indicator_of_notMem ?_ _
      rintro ⟨rfl, rfl⟩
      exact hne rfl
    · intro habs; exact absurd (Finset.mem_univ _) habs
  rw [hfn]
  refine Finset.measurable_sum Finset.univ fun p _ ↦ measurable_const.indicator ?_
  exact (measurable_pi_apply x (MeasurableSet.of_discrete (s := {p.1}))).inter
    (measurable_pi_apply (x + 1) (MeasurableSet.of_discrete (s := {p.2})))

/-- Markov transition kernel of a `OneDimPCA` on $\mathcal{A}^{\mathbb{Z}}$. -/
noncomputable def kernel (F : OneDimPCA A) : Kernel (ℤ → A) (ℤ → A) :=
  ⟨F.nextMeasure, F.measurable_nextMeasure⟩

@[simp, grind =] lemma kernel_apply (F : OneDimPCA A) (η : ℤ → A) :
    F.kernel η = F.nextMeasure η := rfl

/-- `F.kernel` is a Markov kernel on $\mathcal{A}^{\mathbb{Z}}$. -/
instance instIsMarkovKernel (F : OneDimPCA A) : IsMarkovKernel F.kernel :=
  ⟨fun η ↦ F.instIsProbabilityMeasureNextMeasure η⟩

/-- Pushforward operator $\mu \mapsto F\mu$ on `ProbabilityMeasure (ℤ → A)`. -/
noncomputable def step (F : OneDimPCA A)
    (μ : ProbabilityMeasure (ℤ → A)) : ProbabilityMeasure (ℤ → A) :=
  ⟨(μ : Measure (ℤ → A)).bind F.kernel, isProbabilityMeasure_bind F.kernel.aemeasurable
    (Eventually.of_forall fun η ↦ F.instIsProbabilityMeasureNextMeasure η)⟩

@[simp, grind =] lemma coe_step (F : OneDimPCA A) (μ : ProbabilityMeasure (ℤ → A)) :
    ((F.step μ : ProbabilityMeasure (ℤ → A)) : Measure (ℤ → A)) =
      (μ : Measure (ℤ → A)).bind F.kernel := rfl

lemma step_apply (F : OneDimPCA A) (μ : ProbabilityMeasure (ℤ → A))
    {s : Set (ℤ → A)} (hs : MeasurableSet s) :
    (F.step μ : Measure (ℤ → A)) s =
      ∫⁻ η, F.nextMeasure η s ∂(μ : Measure (ℤ → A)) := by
  rw [coe_step, Measure.bind_apply hs F.kernel.aemeasurable]; rfl

/-- Stationarity predicate $F\mu = \mu$ for a 1D PCA on $\mathcal{A}^{\mathbb{Z}}$. -/
def IsStationary (F : OneDimPCA A) (μ : ProbabilityMeasure (ℤ → A)) : Prop := F.step μ = μ

@[simp, grind =] lemma isStationary_iff (F : OneDimPCA A) (μ : ProbabilityMeasure (ℤ → A)) :
    F.IsStationary μ ↔ F.step μ = μ := Iff.rfl

/-- Ergodicity of a 1D PCA on $\mathcal{A}^{\mathbb{Z}}$. -/
def IsErgodic [TopologicalSpace A] [SecondCountableTopology A] [BorelSpace A]
    (F : OneDimPCA A) : Prop :=
  ∃ μ : ProbabilityMeasure (ℤ → A),
    F.IsStationary μ ∧ (∀ μ', F.IsStationary μ' → μ' = μ) ∧
      ∀ ν : ProbabilityMeasure (ℤ → A), Tendsto (fun t ↦ F.step^[t] ν) atTop (𝓝 μ)

lemma isErgodic_def [TopologicalSpace A] [SecondCountableTopology A] [BorelSpace A]
    (F : OneDimPCA A) :
    F.IsErgodic ↔
      ∃ μ : ProbabilityMeasure (ℤ → A),
        F.IsStationary μ ∧ (∀ μ', F.IsStationary μ' → μ' = μ) ∧
          ∀ ν : ProbabilityMeasure (ℤ → A), Tendsto (fun t ↦ F.step^[t] ν) atTop (𝓝 μ) :=
  Iff.rfl

section TopologicalBridge
variable [TopologicalSpace A] [SecondCountableTopology A] [BorelSpace A]

private noncomputable def probMeasureHomeomorph1D :
    ProbabilityMeasure ((Fin 1 → ℤ) → A) ≃ₜ ProbabilityMeasure (ℤ → A) := by
  have hm1 : Measurable (configHomeomorph1D (A := A)) := configHomeomorph1D.continuous.measurable
  have hm2 : Measurable (configHomeomorph1D (A := A)).symm :=
    configHomeomorph1D.symm.continuous.measurable
  refine
    { toFun := fun μ ↦ μ.map configHomeomorph1D
      invFun := fun ν ↦ ν.map configHomeomorph1D.symm
      left_inv := fun μ ↦ ?_
      right_inv := fun ν ↦ ?_
      continuous_toFun := ProbabilityMeasure.continuous_map configHomeomorph1D.continuous
      continuous_invFun := ProbabilityMeasure.continuous_map configHomeomorph1D.symm.continuous }
  · apply Subtype.ext
    change (((μ : Measure ((Fin 1 → ℤ) → A)).map configHomeomorph1D).map
      configHomeomorph1D.symm) = (μ : Measure ((Fin 1 → ℤ) → A))
    rw [Measure.map_map hm2 hm1,
      show (configHomeomorph1D (A := A)).symm ∘ configHomeomorph1D = id by
        funext η; funext x; rw [Function.comp_apply, configHomeomorph1D_symm_apply,
          configHomeomorph1D_apply]; congr 1; funext i; rw [Subsingleton.elim i 0],
      Measure.map_id]
  · apply Subtype.ext
    change (((ν : Measure (ℤ → A)).map configHomeomorph1D.symm).map
      configHomeomorph1D) = (ν : Measure (ℤ → A))
    rw [Measure.map_map hm1 hm2,
      show (configHomeomorph1D (A := A)) ∘ (configHomeomorph1D (A := A)).symm = id by
        funext η; funext z; rw [Function.comp_apply, configHomeomorph1D_apply,
          configHomeomorph1D_symm_apply]; rfl,
      Measure.map_id]

omit [DiscreteMeasurableSpace A] [SecondCountableTopology A] [BorelSpace A] in
private lemma map_toProbCA_nextMeasure (F : OneDimPCA A) (η : (Fin 1 → ℤ) → A) :
    (F.toProbCA.nextMeasure η).map configHomeomorph1D =
      F.nextMeasure (configHomeomorph1D η) := by
  have hlocal : (fun i : Fin 1 → ℤ ↦
      (F.toProbCA.localPMF (fun j ↦ η (i + F.toProbCA.nbhd j))).toMeasure) =
      fun i : Fin 1 → ℤ ↦
        (F.localPMF (configHomeomorph1D η (finOneIntEquiv i))
          (configHomeomorph1D η (finOneIntEquiv i + 1))).toMeasure := by
    funext i
    congr 1
    ext b
    have h0 : η (i + F.toProbCA.nbhd 0) = configHomeomorph1D η (finOneIntEquiv i) := by
      rw [configHomeomorph1D_apply]; congr 1; funext k; rw [Subsingleton.elim k 0]
      simp [toProbCA, finOneIntEquiv]
    have h1 : η (i + F.toProbCA.nbhd 1) = configHomeomorph1D η (finOneIntEquiv i + 1) := by
      rw [configHomeomorph1D_apply]; congr 1; funext k; rw [Subsingleton.elim k 0]
      simp [toProbCA, finOneIntEquiv]
    simp only [ProbCellularAutomaton.localPMF_apply, OneDimPCA.localPMF_apply, toProbCA_φ]
    rw [h0, h1]
  change (Measure.infinitePi _).map (MeasurableEquiv.piCongrLeft (fun _ : ℤ ↦ A) finOneIntEquiv) =
    Measure.infinitePi _
  rw [hlocal]
  exact Measure.infinitePi_map_piCongrLeft (X := fun _ : ℤ ↦ A)
    (fun x ↦ (F.localPMF (configHomeomorph1D η x) (configHomeomorph1D η (x + 1))).toMeasure)
    finOneIntEquiv

private lemma probMeasureHomeomorph1D_step (F : OneDimPCA A)
    (μ : ProbabilityMeasure ((Fin 1 → ℤ) → A)) :
    probMeasureHomeomorph1D (F.toProbCA.step μ) = F.step (probMeasureHomeomorph1D μ) := by
  have hm : Measurable (configHomeomorph1D (A := A)) := configHomeomorph1D.continuous.measurable
  apply Subtype.ext; ext s hs
  change ((F.toProbCA.step μ : Measure _).map configHomeomorph1D) s =
    (F.step (μ.map configHomeomorph1D) : Measure _) s
  rw [Measure.map_apply hm hs, F.toProbCA.step_apply μ (hm hs), F.step_apply _ hs,
    ProbabilityMeasure.toMeasure_map,
    lintegral_map (f := fun ξ : ℤ → A ↦ F.nextMeasure ξ s)
      ((Measure.measurable_coe hs).comp F.measurable_nextMeasure) hm]
  refine lintegral_congr fun η ↦ ?_
  rw [← F.map_toProbCA_nextMeasure η, Measure.map_apply hm hs]

private lemma probMeasureHomeomorph1D_iterate_step (F : OneDimPCA A)
    (t : ℕ) (μ : ProbabilityMeasure ((Fin 1 → ℤ) → A)) :
    probMeasureHomeomorph1D (F.toProbCA.step^[t] μ) =
      F.step^[t] (probMeasureHomeomorph1D μ) := by
  induction t generalizing μ with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      F.probMeasureHomeomorph1D_step, ih]

/-- Equivalence between ergodicity of `F.toProbCA` on $\mathcal{A}^{\mathbb{Z}^1}$ and `F` on
$\mathcal{A}^{\mathbb{Z}}$. -/
theorem isErgodic_toProbCA_iff (F : OneDimPCA A) : F.toProbCA.IsErgodic ↔ F.IsErgodic := by
  let e := probMeasureHomeomorph1D (A := A)
  have hstat : ∀ μ, F.toProbCA.IsStationary μ ↔ F.IsStationary (e μ) := fun μ ↦ by
    rw [ProbCellularAutomaton.isStationary_iff, OneDimPCA.isStationary_iff,
      ← e.injective.eq_iff, F.probMeasureHomeomorph1D_step]
  constructor
  · rintro ⟨μ, hμ_stat, hμ_uniq, hμ_tendsto⟩
    refine ⟨e μ, (hstat μ).mp hμ_stat, fun ν hν ↦ ?_, fun ν ↦ ?_⟩
    · have hν' : F.toProbCA.IsStationary (e.symm ν) := by
        rw [hstat, e.apply_symm_apply]; exact hν
      simpa using congrArg e (hμ_uniq (e.symm ν) hν')
    · have hconv := e.continuous.continuousAt.tendsto.comp (hμ_tendsto (e.symm ν))
      have hiter : (fun t ↦ e (F.toProbCA.step^[t] (e.symm ν))) = fun t ↦ F.step^[t] ν :=
        funext fun t ↦ by
          change probMeasureHomeomorph1D (F.toProbCA.step^[t] (e.symm ν)) = F.step^[t] ν
          rw [F.probMeasureHomeomorph1D_iterate_step]
          exact congrArg (F.step^[t]) (e.apply_symm_apply ν)
      simpa only [Function.comp_def, hiter] using hconv
  · rintro ⟨μ, hμ_stat, hμ_uniq, hμ_tendsto⟩
    refine ⟨e.symm μ, by rw [hstat, e.apply_symm_apply]; exact hμ_stat,
      fun μ' hμ' ↦ e.injective (by simpa using hμ_uniq (e μ') ((hstat μ').mp hμ')), fun ν ↦ ?_⟩
    have hconv := e.symm.continuous.continuousAt.tendsto.comp (hμ_tendsto (e ν))
    have hiter : (fun t ↦ e.symm (F.step^[t] (e ν))) = fun t ↦ F.toProbCA.step^[t] ν :=
      funext fun t ↦ by
        have hstep := F.probMeasureHomeomorph1D_iterate_step t ν
        change e.symm (F.step^[t] (probMeasureHomeomorph1D ν)) = _
        rw [← hstep]; exact e.symm_apply_apply _
    simpa only [Function.comp_def, hiter] using hconv

end TopologicalBridge
end MeasurableOnly
end GeneralAlphabet
end OneDimPCA

end Papers.arxiv_2405_12199
