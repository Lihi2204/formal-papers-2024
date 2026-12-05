module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Legacci, Panayotis Mertikopoulos,
   Bary Pradelski, "A geometric decomposition of finite games: Convergence vs. recurrence under
   exponential weights", arXiv:2405.07224, https://arxiv.org/abs/2405.07224v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.NashEquilibrium
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Primitives, Effective Coordinates, and Payoff Fields

This module sets up the mixed strategy spaces, effective "corner-of-cube" coordinates, multilinear
extensions, and individual/effective payoff fields for `arXiv:2405.07224v1`.

## Main results

- `Papers.arxiv_2405_07224.piZero`, `Papers.arxiv_2405_07224.iotaZero`: global effective chart
  between `interiorSimplexWeights` ($\mathcal{X}^\circ$) and
  `openCornerOfCube` ($\mathcal{C}^\circ$).
- `Papers.arxiv_2405_07224.hasFDerivAt_effFun_of_hasFDerivAt`,
  `Papers.arxiv_2405_07224.hasDerivAt_effFun_basis`: Lemma B.1 (`eq:eff-chain-rule`).
- `Papers.arxiv_2405_07224.multilinearExt_eq_zero_iff`,
  `Papers.arxiv_2405_07224.multilinearExt_eq_zero_of_interior`: Lemma B.2
  (`lemma:multilinear-extension-zero`) plus its interior-density extension.
- `Papers.arxiv_2405_07224.payoffField_update_self`,
  `Papers.arxiv_2405_07224.effPayoffField_update_self`: Lemma B.3
  (`lemma:payfield-independent-strat`).
- `Papers.arxiv_2405_07224.hasDerivAt_effPayoffField_basis`: Lemma B.1 Jacobian formula
  (`lemma:chain-derivative-eff-payfield`).
- `Papers.arxiv_2405_07224.isMixedNashEquilibrium_iff_payoffField`: Nash equilibrium (`eq:Nash`)
  equivalence in payoff-field inner-product form.
-/

@[expose] public section

namespace Papers.arxiv_2405_07224

open scoped Topology

section StrategySpaces

/-- Ambient real weight space $\prod_i \mathbb{R}^{\mathcal{A}_i}$ for mixed strategy profiles. -/
abbrev Weights (ι : Type*) (A : ι → Type*) : Type _ := ∀ i, A i → ℝ

/-- Product of standard simplices $\mathcal{X} = \prod_i \Delta(\mathcal{A}_i)$
over `StdSimplex`. -/
abbrev StrategyProfile (ι : Type*) (A : ι → Type*) : Type _ :=
  ∀ i, Convexity.StdSimplex ℝ (A i)

/-- Embed a canonical `StrategyProfile` into ambient `Weights`. -/
def profileWeights {ι : Type*} {A : ι → Type*} (σ : StrategyProfile ι A) : Weights ι A :=
  fun i a ↦ (σ i).weights a

@[simp]
theorem profileWeights_apply {ι : Type*} {A : ι → Type*} (σ : StrategyProfile ι A) (i : ι)
    (a : A i) :
    profileWeights σ i a = (σ i).weights a :=
  rfl

/-- Effective pure actions $\tilde{\mathcal{A}}_i = \mathcal{A}_i \setminus \{0_i\}$ relative to
base action $a_0(i) \in \mathcal{A}_i$. -/
abbrev EffAction {ι : Type*} (A : ι → Type*) (a₀ : ∀ i, A i) (i : ι) : Type _ :=
  {a : A i // a ≠ a₀ i}

/-- Ambient effective coordinate space $\prod_i \mathbb{R}^{\tilde{\mathcal{A}}_i}$. -/
abbrev EffWeights {ι : Type*} (A : ι → Type*) (a₀ : ∀ i, A i) : Type _ :=
  ∀ i, EffAction A a₀ i → ℝ

/-- Open positive orthant $\prod_i \mathbb{R}_{++}^{\mathcal{A}_i}$. -/
def posOrthant {ι : Type*} {A : ι → Type*} : Set (Weights ι A) :=
  {x | ∀ i a, 0 < x i a}

@[simp]
theorem mem_posOrthant_iff {ι : Type*} {A : ι → Type*} {x : Weights ι A} :
    x ∈ posOrthant (ι := ι) (A := A) ↔ ∀ i a, 0 < x i a :=
  Iff.rfl

/-- Embedded mixed strategy simplex $\mathcal{X} \subset \prod_i \mathbb{R}^{\mathcal{A}_i}$. -/
def simplexWeights {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)] : Set (Weights ι A) :=
  {x | ∀ i, (∀ a, 0 ≤ x i a) ∧ ∑ a, x i a = 1}

@[simp]
theorem mem_simplexWeights_iff {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    {x : Weights ι A} :
    x ∈ simplexWeights (ι := ι) (A := A) ↔ ∀ i, (∀ a, 0 ≤ x i a) ∧ ∑ a, x i a = 1 :=
  Iff.rfl

/-- Relative interior $\mathcal{X}^\circ$ of the mixed strategy space as a subset of `Weights`. -/
def interiorSimplexWeights {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)] :
    Set (Weights ι A) :=
  {x | ∀ i, (∀ a, 0 < x i a) ∧ ∑ a, x i a = 1}

@[simp]
theorem mem_interiorSimplexWeights_iff {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    {x : Weights ι A} :
    x ∈ interiorSimplexWeights (ι := ι) (A := A) ↔
      ∀ i, (∀ a, 0 < x i a) ∧ ∑ a, x i a = 1 :=
  Iff.rfl

/-- Closed corner-of-cube simplex $\mathcal{C} = \prod_i \mathcal{C}_i$. -/
def cornerOfCube {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i) : Set (EffWeights A a₀) :=
  {xe | ∀ i, (∀ μ, 0 ≤ xe i μ) ∧ ∑ μ, xe i μ ≤ 1}

@[simp]
theorem mem_cornerOfCube_iff {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i) {xe : EffWeights A a₀} :
    xe ∈ cornerOfCube a₀ ↔ ∀ i, (∀ μ, 0 ≤ xe i μ) ∧ ∑ μ, xe i μ ≤ 1 :=
  Iff.rfl

/-- Open corner-of-cube $\mathcal{C}^\circ = \prod_i \mathcal{C}_i^\circ$. -/
def openCornerOfCube {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i) : Set (EffWeights A a₀) :=
  {xe | ∀ i, (∀ μ, 0 < xe i μ) ∧ ∑ μ, xe i μ < 1}

@[simp]
theorem mem_openCornerOfCube_iff {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i) {xe : EffWeights A a₀} :
    xe ∈ openCornerOfCube a₀ ↔ ∀ i, (∀ μ, 0 < xe i μ) ∧ ∑ μ, xe i μ < 1 :=
  Iff.rfl

theorem isOpen_posOrthant {ι : Type*} {A : ι → Type*} [Finite ι] [∀ i, Finite (A i)] :
    IsOpen (posOrthant (ι := ι) (A := A)) := by
  have heq : posOrthant (ι := ι) (A := A) =
      ⋂ i : ι, ⋂ a : A i, {x : Weights ι A | 0 < x i a} := by
    ext x; simp [posOrthant]
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun a ↦ ?_
  exact isOpen_lt continuous_const ((continuous_apply a).comp (continuous_apply i))

theorem isOpen_openCornerOfCube {ι : Type*} {A : ι → Type*} [Finite ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i) :
    IsOpen (openCornerOfCube a₀) := by
  have heq : openCornerOfCube a₀ =
      ⋂ i : ι, (⋂ μ : EffAction A a₀ i, {xe : EffWeights A a₀ | 0 < xe i μ}) ∩
        {xe : EffWeights A a₀ | ∑ μ, xe i μ < 1} := by
    ext xe; simp [openCornerOfCube]
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ IsOpen.inter ?_ ?_
  · refine isOpen_iInter_of_finite fun μ ↦ ?_
    exact isOpen_lt continuous_const ((continuous_apply μ).comp (continuous_apply i))
  · exact isOpen_lt (by fun_prop) continuous_const

theorem interiorSimplexWeights_subset_posOrthant {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] :
    interiorSimplexWeights (ι := ι) (A := A) ⊆ posOrthant :=
  fun _ hx i a ↦ (hx i).1 a

theorem interiorSimplexWeights_subset_simplexWeights {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] :
    interiorSimplexWeights (ι := ι) (A := A) ⊆ simplexWeights :=
  fun _ hx i ↦ ⟨fun a ↦ ((hx i).1 a).le, (hx i).2⟩

theorem simplexWeights_eq_pi_range {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)] :
    simplexWeights (ι := ι) (A := A) =
      Set.pi Set.univ fun i ↦ Set.range fun s : Convexity.StdSimplex ℝ (A i) ↦ ⇑s.weights := by
  ext x
  simp only [simplexWeights, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left,
    Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]

/-- Map `profileWeights` sends any `StrategyProfile` into `simplexWeights`. -/
theorem profileWeights_mem_simplexWeights {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    (σ : StrategyProfile ι A) :
    profileWeights σ ∈ simplexWeights :=
  fun i ↦ ⟨(σ i).weights_nonneg, (σ i).total_of_fintype⟩

/-- Convert an arbitrary weight vector in `simplexWeights` back to a `StrategyProfile`. -/
noncomputable def simplexWeightsToProfile {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    {x : Weights ι A} (hx : x ∈ simplexWeights) : StrategyProfile ι A :=
  fun i ↦ (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr (hx i)).choose

@[simp]
theorem profileWeights_simplexWeightsToProfile {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] {x : Weights ι A} (hx : x ∈ simplexWeights) :
    profileWeights (simplexWeightsToProfile hx) = x := by
  ext i a
  exact congrFun (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr (hx i)).choose_spec a

/-- Barycenter profile $b_i(\alpha_i) = 1/|\mathcal{A}_i|$ when every $\mathcal{A}_i$ is
nonempty. -/
noncomputable def barycenterProfile {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] : StrategyProfile ι A :=
  fun _ ↦ Convexity.StdSimplex.barycenter

theorem barycenterProfile_weights_apply {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (i : ι) (a : A i) :
    (barycenterProfile (ι := ι) (A := A) i).weights a = (Fintype.card (A i) : ℝ)⁻¹ :=
  Convexity.StdSimplex.weights_barycenter_apply _

theorem profileWeights_barycenter_mem_interior {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] :
    profileWeights (barycenterProfile (ι := ι) (A := A)) ∈ interiorSimplexWeights := by
  intro i
  refine ⟨fun a ↦ ?_, (barycenterProfile (ι := ι) (A := A) i).total_of_fintype⟩
  rw [profileWeights_apply, barycenterProfile_weights_apply]
  exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

end StrategySpaces

section ProjectionChart

variable {ι : Type*} {A : ι → Type*}

/-- Projection chart $\pi_0(x)_{i,\mu} = x_{i,\mu}$ dropping base action $a_0(i)$. -/
def piZero (a₀ : ∀ i, A i) (x : Weights ι A) : EffWeights A a₀ :=
  fun i μ ↦ x i μ.1

@[simp]
theorem piZero_apply (a₀ : ∀ i, A i) (x : Weights ι A) (i : ι) (μ : EffAction A a₀ i) :
    piZero a₀ x i μ = x i μ.1 :=
  rfl

/-- Continuous linear map form of `piZero` for differential calculus. -/
def piZeroCLM (a₀ : ∀ i, A i) : Weights ι A →L[ℝ] EffWeights A a₀ where
  toFun := piZero a₀
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun i ↦ continuous_pi fun μ ↦
    (continuous_apply μ.1).comp (continuous_apply i)

@[simp]
theorem coe_piZeroCLM (a₀ : ∀ i, A i) :
    (piZeroCLM a₀ : Weights ι A → EffWeights A a₀) = piZero a₀ :=
  rfl

theorem hasFDerivAt_piZero (a₀ : ∀ i, A i) (x : Weights ι A) :
    HasFDerivAt (piZero a₀) (piZeroCLM a₀) x :=
  (piZeroCLM a₀).hasFDerivAt

end ProjectionChart

section EffectiveReduction

variable {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

/-- Parametrization inclusion $\iota_0(\tilde{x})$ setting
$\iota_0(\tilde{x})_{i,a_0(i)} = 1 - \sum_\mu \tilde{x}_{i,\mu}$ and
$\iota_0(\tilde{x})_{i,\mu} = \tilde{x}_{i,\mu}$. -/
def iotaZero (a₀ : ∀ i, A i) (xe : EffWeights A a₀) : Weights ι A :=
  fun i a ↦ if h : a = a₀ i then 1 - ∑ μ : EffAction A a₀ i, xe i μ else xe i ⟨a, h⟩

@[simp]
theorem iotaZero_apply_base (a₀ : ∀ i, A i) (xe : EffWeights A a₀) (i : ι) :
    iotaZero a₀ xe i (a₀ i) = 1 - ∑ μ : EffAction A a₀ i, xe i μ :=
  dite_eq_left rfl

@[simp]
theorem iotaZero_apply_ne (a₀ : ∀ i, A i) (xe : EffWeights A a₀) {i : ι} {a : A i}
    (ha : a ≠ a₀ i) :
    iotaZero a₀ xe i a = xe i ⟨a, ha⟩ :=
  dite_eq_right ha

@[simp]
theorem iotaZero_apply_eff (a₀ : ∀ i, A i) (xe : EffWeights A a₀) {i : ι}
    (μ : EffAction A a₀ i) :
    iotaZero a₀ xe i μ.1 = xe i μ :=
  iotaZero_apply_ne a₀ xe μ.2

@[simp]
theorem piZero_iotaZero (a₀ : ∀ i, A i) (xe : EffWeights A a₀) :
    piZero a₀ (iotaZero a₀ xe) = xe := by
  ext i μ
  exact iotaZero_apply_eff a₀ xe μ

/-- Sum over all actions $a \in \mathcal{A}_i$ splits into $a_0(i)$ and `EffAction A a₀ i`. -/
theorem sum_eq_base_add_sum_eff {M : Type*} [AddCommMonoid M] (a₀ : ∀ i, A i)
    (i : ι) (f : A i → M) :
    (∑ a : A i, f a) = f (a₀ i) + ∑ μ : EffAction A a₀ i, f μ.1 := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (a₀ i))]
  congr 1
  refine Finset.sum_bij (fun (a : A i) (ha : a ∈ Finset.univ.erase (a₀ i)) ↦
      (⟨a, Finset.ne_of_mem_erase ha⟩ : EffAction A a₀ i))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun μ _ ↦ ⟨μ.1, Finset.mem_erase.mpr ⟨μ.2, Finset.mem_univ _⟩, rfl⟩)
    (fun _ _ ↦ rfl)

@[simp]
theorem sum_iotaZero_eq_one (a₀ : ∀ i, A i) (xe : EffWeights A a₀) (i : ι) :
    ∑ a : A i, iotaZero a₀ xe i a = 1 := by
  rw [sum_eq_base_add_sum_eff a₀ i, iotaZero_apply_base]
  have heq : (∑ μ : EffAction A a₀ i, iotaZero a₀ xe i μ.1) =
      ∑ μ : EffAction A a₀ i, xe i μ :=
    Finset.sum_congr rfl fun μ _ ↦ iotaZero_apply_eff a₀ xe μ
  rw [heq]
  ring

theorem iotaZero_piZero_eq_self (a₀ : ∀ i, A i) {x : Weights ι A}
    (hx : ∀ i, ∑ a : A i, x i a = 1) :
    iotaZero a₀ (piZero a₀ x) = x := by
  ext i a
  by_cases ha : a = a₀ i
  · subst ha
    rw [iotaZero_apply_base]
    have hsum := sum_eq_base_add_sum_eff a₀ i (x i)
    rw [hx i] at hsum
    change 1 - ∑ μ : EffAction A a₀ i, x i μ.1 = x i (a₀ i)
    linarith
  · exact iotaZero_apply_ne a₀ (piZero a₀ x) ha

theorem iotaZero_mem_interiorSimplexWeights_iff (a₀ : ∀ i, A i) (xe : EffWeights A a₀) :
    iotaZero a₀ xe ∈ interiorSimplexWeights ↔ xe ∈ openCornerOfCube a₀ := by
  constructor
  · intro hx i
    refine ⟨fun μ ↦ ?_, ?_⟩
    · simpa only [iotaZero_apply_eff] using (hx i).1 μ.1
    · have hpos := (hx i).1 (a₀ i)
      rw [iotaZero_apply_base] at hpos
      linarith
  · intro hxe i
    refine ⟨fun a ↦ ?_, sum_iotaZero_eq_one a₀ xe i⟩
    by_cases ha : a = a₀ i
    · subst ha
      rw [iotaZero_apply_base]
      exact sub_pos.mpr (hxe i).2
    · rw [iotaZero_apply_ne a₀ xe ha]
      exact (hxe i).1 ⟨a, ha⟩

theorem iotaZero_mem_simplexWeights_iff (a₀ : ∀ i, A i) (xe : EffWeights A a₀) :
    iotaZero a₀ xe ∈ simplexWeights ↔ xe ∈ cornerOfCube a₀ := by
  constructor
  · intro hx i
    refine ⟨fun μ ↦ ?_, ?_⟩
    · simpa only [iotaZero_apply_eff] using (hx i).1 μ.1
    · have hnn := (hx i).1 (a₀ i)
      rw [iotaZero_apply_base] at hnn
      linarith
  · intro hxe i
    refine ⟨fun a ↦ ?_, sum_iotaZero_eq_one a₀ xe i⟩
    by_cases ha : a = a₀ i
    · subst ha
      rw [iotaZero_apply_base]
      exact sub_nonneg.mpr (hxe i).2
    · rw [iotaZero_apply_ne a₀ xe ha]
      exact (hxe i).1 ⟨a, ha⟩

theorem piZero_mem_openCornerOfCube_of_mem (a₀ : ∀ i, A i) {x : Weights ι A}
    (hx : x ∈ interiorSimplexWeights) :
    piZero a₀ x ∈ openCornerOfCube a₀ := by
  rw [← iotaZero_mem_interiorSimplexWeights_iff a₀,
    iotaZero_piZero_eq_self a₀ fun i ↦ (hx i).2]
  exact hx

/-- Effective representation $\tilde{f} = f \circ \iota_0$ of a function on `Weights`. -/
def effFun {β : Type*} (a₀ : ∀ i, A i) (f : Weights ι A → β) (xe : EffWeights A a₀) : β :=
  f (iotaZero a₀ xe)

@[simp]
theorem effFun_apply {β : Type*} (a₀ : ∀ i, A i) (f : Weights ι A → β) (xe : EffWeights A a₀) :
    effFun a₀ f xe = f (iotaZero a₀ xe) :=
  rfl

/-- Standard unit coordinate vector $\tilde{e}_{i,\mu}$ in `EffWeights A a₀`. -/
def effBasisVec [DecidableEq ι] (a₀ : ∀ i, A i) (i : ι) (μ : EffAction A a₀ i) :
    EffWeights A a₀ :=
  Pi.single i (Pi.single μ 1)

omit [∀ i, Fintype (A i)] in
theorem effBasisVec_apply [DecidableEq ι] (a₀ : ∀ i, A i) (i : ι) (μ : EffAction A a₀ i)
    (j : ι) (ν : EffAction A a₀ j) :
    effBasisVec a₀ i μ j ν = (Pi.single i (Pi.single μ (1 : ℝ)) : EffWeights A a₀) j ν :=
  rfl

/-- Simplex tangent basis vector $e_{i,\mu} - e_{i,a_0(i)}$ in `Weights ι A`. -/
def iotaZeroBasisVec [DecidableEq ι] (a₀ : ∀ i, A i) (i : ι) (μ : EffAction A a₀ i) :
    Weights ι A :=
  Pi.single i (Pi.single μ.1 1 - Pi.single (a₀ i) 1)

/-- Linear difference part of `iotaZero` (dropping the affine shift at $a_0(i)$). -/
def iotaZeroLinear (a₀ : ∀ i, A i) : EffWeights A a₀ →ₗ[ℝ] Weights ι A where
  toFun v i a := if h : a = a₀ i then - ∑ μ : EffAction A a₀ i, v i μ else v i ⟨a, h⟩
  map_add' v w := by
    ext i a
    by_cases ha : a = a₀ i
    · subst ha; simp [Finset.sum_add_distrib]; ring
    · simp [ha]
  map_smul' c v := by
    ext i a
    by_cases ha : a = a₀ i
    · subst ha; simp [Finset.mul_sum]
    · simp [ha]

@[simp]
theorem iotaZeroLinear_apply_base (a₀ : ∀ i, A i) (v : EffWeights A a₀) (i : ι) :
    iotaZeroLinear a₀ v i (a₀ i) = - ∑ μ : EffAction A a₀ i, v i μ :=
  dite_eq_left rfl

@[simp]
theorem iotaZeroLinear_apply_ne (a₀ : ∀ i, A i) (v : EffWeights A a₀) {i : ι} {a : A i}
    (ha : a ≠ a₀ i) :
    iotaZeroLinear a₀ v i a = v i ⟨a, ha⟩ :=
  dite_eq_right ha

@[simp]
theorem iotaZeroLinear_apply_eff (a₀ : ∀ i, A i) (v : EffWeights A a₀) {i : ι}
    (μ : EffAction A a₀ i) :
    iotaZeroLinear a₀ v i μ.1 = v i μ :=
  iotaZeroLinear_apply_ne a₀ v μ.2

@[simp]
theorem iotaZeroLinear_apply_single [DecidableEq ι] (a₀ : ∀ i, A i) (i : ι)
    (μ : EffAction A a₀ i) :
    iotaZeroLinear a₀ (effBasisVec a₀ i μ) = iotaZeroBasisVec a₀ i μ := by
  ext j b
  simp only [effBasisVec, iotaZeroBasisVec]
  by_cases hji : j = i
  · subst hji
    by_cases hb : b = a₀ j
    · subst hb
      simp [Pi.single_eq_of_ne μ.2.symm]
    · rw [iotaZeroLinear_apply_ne a₀ _ hb]
      simp only [Pi.single_eq_same, Pi.sub_apply, Pi.single_eq_of_ne hb, sub_zero]
      by_cases hbm : (⟨b, hb⟩ : EffAction A a₀ j) = μ
      · have hval : b = μ.1 := congrArg Subtype.val hbm
        subst hval
        simp
      · have hval : b ≠ μ.1 := fun h ↦ hbm (Subtype.ext h)
        simp [Pi.single_eq_of_ne hbm, Pi.single_eq_of_ne hval]
  · simp only [Pi.single_eq_of_ne hji, Pi.zero_apply]
    by_cases hb : b = a₀ j
    · subst hb
      rw [iotaZeroLinear_apply_base]
      simp [Pi.single_eq_of_ne hji]
    · rw [iotaZeroLinear_apply_ne a₀ _ hb]
      simp [Pi.single_eq_of_ne hji]

theorem iotaZero_eq_base_add_linear (a₀ : ∀ i, A i) (xe : EffWeights A a₀) :
    iotaZero a₀ xe = (fun i a ↦ if a = a₀ i then 1 else 0) + iotaZeroLinear a₀ xe := by
  ext i a
  by_cases ha : a = a₀ i
  · subst ha; simp [iotaZero, iotaZeroLinear, sub_eq_add_neg]
  · simp [iotaZero, iotaZeroLinear, ha]

/-- Continuous linear map form of `iotaZeroLinear` for differential calculus. -/
def iotaZeroCLM (a₀ : ∀ i, A i) : EffWeights A a₀ →L[ℝ] Weights ι A where
  toLinearMap := iotaZeroLinear a₀
  cont := by
    refine continuous_pi fun i ↦ continuous_pi fun a ↦ ?_
    by_cases ha : a = a₀ i
    · have hfn : (fun v : EffWeights A a₀ ↦ (iotaZeroLinear a₀).toFun v i a) =
          fun v ↦ - ∑ μ : EffAction A a₀ i, v i μ := by
        ext v; simp [iotaZeroLinear, ha]
      rw [hfn]
      fun_prop
    · have hfn : (fun v : EffWeights A a₀ ↦ (iotaZeroLinear a₀).toFun v i a) =
          fun v ↦ v i ⟨a, ha⟩ := by
        ext v; simp [iotaZeroLinear, ha]
      rw [hfn]
      exact (continuous_apply (⟨a, ha⟩ : EffAction A a₀ i)).comp (continuous_apply i)

@[simp]
theorem iotaZeroCLM_apply (a₀ : ∀ i, A i) (v : EffWeights A a₀) :
    iotaZeroCLM a₀ v = iotaZeroLinear a₀ v := rfl

section Calculus

theorem hasFDerivAt_iotaZero [Finite ι] (a₀ : ∀ i, A i) (xe : EffWeights A a₀) :
    HasFDerivAt (iotaZero a₀) (iotaZeroCLM a₀) xe := by
  let _ := Fintype.ofFinite ι
  have heq : (iotaZero a₀ : EffWeights A a₀ → Weights ι A) =
      fun ye ↦ (fun i a ↦ if a = a₀ i then 1 else 0) + iotaZeroCLM a₀ ye :=
    funext fun ye ↦ iotaZero_eq_base_add_linear a₀ ye
  rw [heq]
  exact (iotaZeroCLM a₀).hasFDerivAt.const_add _

theorem contDiff_iotaZero [Fintype ι] (a₀ : ∀ i, A i) {n : WithTop ℕ∞} :
    ContDiff ℝ n (iotaZero a₀) := by
  have heq : (iotaZero a₀ : EffWeights A a₀ → Weights ι A) =
      fun ye ↦ (fun i a ↦ if a = a₀ i then 1 else 0) + iotaZeroCLM a₀ ye :=
    funext fun ye ↦ iotaZero_eq_base_add_linear a₀ ye
  rw [heq]
  exact contDiff_const.add (iotaZeroCLM a₀).contDiff

theorem contDiff_piZero [Fintype ι] (a₀ : ∀ i, A i) {n : WithTop ℕ∞} :
    ContDiff ℝ n (piZero a₀) :=
  (piZeroCLM a₀).contDiff

/-- Chain rule for the effective representation $\tilde{f} = f \circ \iota_0$ (Lemma B.1). -/
theorem hasFDerivAt_effFun_of_hasFDerivAt [Finite ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (a₀ : ∀ i, A i) {f : Weights ι A → E} {f' : Weights ι A →L[ℝ] E}
    {xe : EffWeights A a₀} (hf : HasFDerivAt f f' (iotaZero a₀ xe)) :
    HasFDerivAt (effFun a₀ f) (f'.comp (iotaZeroCLM a₀)) xe := by
  let _ := Fintype.ofFinite ι
  exact hf.comp xe (hasFDerivAt_iotaZero a₀ xe)

/-- Coordinate directional derivative formula $\partial_{\tilde{x}_{i,\mu}} \tilde{f}(\tilde{x})
= (\partial_{x_{i,\mu}} - \partial_{x_{i,a_0(i)}}) f(\iota_0(\tilde{x}))$ (Lemma B.1). -/
theorem hasDerivAt_effFun_basis [Finite ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq ι] (a₀ : ∀ i, A i) {f : Weights ι A → E} {f' : Weights ι A →L[ℝ] E}
    {xe : EffWeights A a₀} (hf : HasFDerivAt f f' (iotaZero a₀ xe))
    (i : ι) (μ : EffAction A a₀ i) :
    HasDerivAt (fun t : ℝ ↦ effFun a₀ f (xe + t • effBasisVec a₀ i μ))
      (f' (iotaZeroBasisVec a₀ i μ)) 0 := by
  let _ := Fintype.ofFinite ι
  have hdir := ((hasDerivAt_id' (0 : ℝ)).smul_const (effBasisVec a₀ i μ)).const_add xe
  rw [one_smul] at hdir
  have hf0 : HasFDerivAt (effFun a₀ f) (f'.comp (iotaZeroCLM a₀)) xe :=
    hasFDerivAt_effFun_of_hasFDerivAt a₀ hf
  have hpt : xe + (0 : ℝ) • effBasisVec a₀ i μ = xe := by simp
  have hf' : HasFDerivAt (effFun a₀ f) (f'.comp (iotaZeroCLM a₀))
      (xe + (0 : ℝ) • effBasisVec a₀ i μ) :=
    Eq.ndrec (motive := fun z ↦ HasFDerivAt (effFun a₀ f) (f'.comp (iotaZeroCLM a₀)) z)
      hf0 hpt.symm
  refine (hf'.comp_hasDerivAt 0 hdir).congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, iotaZeroCLM_apply, iotaZeroLinear_apply_single]

/-- Partial derivative along updating effective coordinate `xe i μ` (`eq:eff-chain-rule`). -/
theorem hasDerivAt_effFun_update [Finite ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq ι] (a₀ : ∀ i, A i) {f : Weights ι A → E} {f' : Weights ι A →L[ℝ] E}
    {xe : EffWeights A a₀} (hf : HasFDerivAt f f' (iotaZero a₀ xe))
    (i : ι) (μ : EffAction A a₀ i) :
    HasDerivAt (fun t : ℝ ↦ effFun a₀ f (Function.update xe i (Function.update (xe i) μ t)))
      (f' (iotaZeroBasisVec a₀ i μ)) (xe i μ) := by
  let _ := Fintype.ofFinite ι
  have heq : (fun t : ℝ ↦ effFun a₀ f (Function.update xe i (Function.update (xe i) μ t))) =
      fun t : ℝ ↦ effFun a₀ f (xe + (t - xe i μ) • effBasisVec a₀ i μ) := by
    ext t
    congr 1
    ext j ν
    by_cases hji : j = i
    · subst hji
      by_cases hν : ν = μ
      · subst hν; simp [effBasisVec]
      · simp [effBasisVec, hν]
    · simp [effBasisVec, hji]
  rw [heq]
  have hpath := (((hasDerivAt_id' (xe i μ)).sub_const (xe i μ)).smul_const
    (effBasisVec a₀ i μ)).const_add xe
  rw [one_smul] at hpath
  have hf0 : HasFDerivAt (effFun a₀ f) (f'.comp (iotaZeroCLM a₀)) xe :=
    hasFDerivAt_effFun_of_hasFDerivAt a₀ hf
  have hpt : xe + (xe i μ - xe i μ) • effBasisVec a₀ i μ = xe := by simp
  have hf' : HasFDerivAt (effFun a₀ f) (f'.comp (iotaZeroCLM a₀))
      (xe + (xe i μ - xe i μ) • effBasisVec a₀ i μ) :=
    Eq.ndrec (motive := fun z ↦ HasFDerivAt (effFun a₀ f) (f'.comp (iotaZeroCLM a₀)) z)
      hf0 hpt.symm
  refine (hf'.comp_hasDerivAt (xe i μ) hpath).congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, iotaZeroCLM_apply, iotaZeroLinear_apply_single]

end Calculus

end EffectiveReduction

section MultilinearAndPayoffFields

/-- Multilinear extension $\bar{F}(x) = \sum_{a \in \mathcal{A}} F(a) \prod_j x_{j,a_j}$
for an arbitrary real function $F$ of pure strategy profiles. -/
noncomputable def multilinearExt {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (F : (∀ j, A j) → ℝ) (x : Weights ι A) : ℝ :=
  let _ : DecidableEq ι := Classical.decEq ι
  ∑ a : (∀ j, A j), F a * ∏ j, x j (a j)

theorem multilinearExt_def {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (F : (∀ j, A j) → ℝ) (x : Weights ι A) :
    multilinearExt F x = ∑ a : (∀ j, A j), F a * ∏ j, x j (a j) := by
  dsimp only [multilinearExt]
  exact congrArg (fun inst : Fintype (∀ j, A j) ↦
    @Finset.sum (∀ j, A j) ℝ _ (@Finset.univ _ inst)
      (fun a ↦ F a * ∏ j, x j (a j))) (Subsingleton.elim _ _)

theorem multilinearPayoff_eq_multilinearExt {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ) (i : ι) (x : Weights ι A) :
    GameTheory.multilinearPayoff u i x = multilinearExt (u i) x := by
  classical
  rw [GameTheory.multilinearPayoff_apply, multilinearExt_def]
  exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

theorem contDiff_multilinearExt {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (F : (∀ j, A j) → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (multilinearExt F) := by
  classical
  have heq : multilinearExt F = fun x : Weights ι A ↦ ∑ a : (∀ j, A j), F a * ∏ j, x j (a j) :=
    funext fun x ↦ multilinearExt_def F x
  rw [heq]
  refine ContDiff.sum fun a _ ↦ ContDiff.const_smul (c := F a) ?_
  refine contDiff_prod fun j _ ↦ ?_
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A j ↦ ℝ) (a j)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun k ↦ A k → ℝ) j)).contDiff

@[simp]
theorem multilinearExt_pi_single {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ j, DecidableEq (A j)] (F : (∀ j, A j) → ℝ) (a : ∀ j, A j) :
    multilinearExt F (fun j ↦ Pi.single (a j) (1 : ℝ)) = F a := by
  classical
  rw [multilinearExt_def, Finset.sum_eq_single a]
  · simp
  · intro c _ hca
    have ⟨j, hj⟩ : ∃ j, c j ≠ a j := by
      by_contra hall; push Not at hall; exact hca (funext hall)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Pi.single_eq_of_ne hj]), mul_zero]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

/-- Interior-density extension of Lemma B.2 (`lemma:multilinear-extension-zero`):
a multilinear extension $\bar{F}$ vanishing on $\mathcal{X}^\circ$ must come from $F \equiv 0$. -/
theorem multilinearExt_eq_zero_of_interior {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] {F : (∀ j, A j) → ℝ}
    (h : ∀ x ∈ interiorSimplexWeights, multilinearExt F x = 0) (a : ∀ j, A j) :
    F a = 0 := by
  classical
  have hne : ∀ j, Nonempty (A j) := fun j ↦ ⟨a j⟩
  let b : Weights ι A := profileWeights (barycenterProfile (ι := ι) (A := A))
  let p : Weights ι A := fun j ↦ Pi.single (a j) (1 : ℝ)
  let ray : ℝ → Weights ι A := fun t j c ↦ (1 - t) * p j c + t * b j c
  have hmem : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ray t ∈ interiorSimplexWeights := by
    intro t ⟨ht0, ht1⟩ j
    refine ⟨fun c ↦ ?_, ?_⟩
    · have hp_nn : 0 ≤ p j c := by
        by_cases hca : c = a j <;> simp [p, hca]
      have hb_pos : 0 < b j c := profileWeights_barycenter_mem_interior j |>.1 c
      nlinarith
    · have hp_sum : ∑ c : A j, p j c = 1 := by simp [p]
      have hb_sum : ∑ c : A j, b j c = 1 := (profileWeights_barycenter_mem_interior j).2
      calc
        ∑ c : A j, ray t j c = (1 - t) * ∑ c, p j c + t * ∑ c, b j c := by
          simp only [ray, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = 1 := by rw [hp_sum, hb_sum]; ring
  have hcont : Continuous (fun t : ℝ ↦ multilinearExt F (ray t)) := by
    refine (contDiff_multilinearExt F (n := 0)).continuous.comp ?_
    exact continuous_pi fun j ↦ continuous_pi fun c ↦
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
  have hlim : Filter.Tendsto (fun t : ℝ ↦ multilinearExt F (ray t)) (𝓝[>] 0)
      (𝓝 (multilinearExt F (ray 0))) :=
    hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : (fun t : ℝ ↦ multilinearExt F (ray t)) =ᶠ[𝓝[>] 0] 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact h (ray t) (hmem t ht)
  have hzero : multilinearExt F (ray 0) = 0 :=
    tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
  have hray0 : ray 0 = p := by
    ext j c
    simp [ray]
  rw [hray0, multilinearExt_pi_single] at hzero
  exact hzero

/-- Vanishing of multilinear extension (`lemma:multilinear-extension-zero`). -/
theorem multilinearExt_eq_zero_iff {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (F : (∀ j, A j) → ℝ) :
    (∀ a, F a = 0) ↔ ∀ x ∈ simplexWeights, multilinearExt F x = 0 := by
  constructor
  · intro hF x _
    classical
    rw [multilinearExt_def]
    simp [hF]
  · intro hx a
    exact multilinearExt_eq_zero_of_interior
      (fun x hx_int ↦ hx x (interiorSimplexWeights_subset_simplexWeights hx_int)) a

theorem multilinearExt_eq_zero_iff_interior {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (F : (∀ j, A j) → ℝ) :
    (∀ a, F a = 0) ↔ ∀ x ∈ interiorSimplexWeights, multilinearExt F x = 0 :=
  ⟨fun hF x _ ↦ by
      classical
      rw [multilinearExt_def]
      simp [hF],
    fun hx a ↦ multilinearExt_eq_zero_of_interior hx a⟩

/-- Individual payoff field (`eq:payv-mixed`): $v_{i,\alpha}(x) = u_i(\alpha; x_{-i})$. -/
noncomputable def payoffField {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ)
    (x : Weights ι A) : Weights ι A :=
  fun i a ↦ GameTheory.multilinearPayoff u i (Function.update x i (Pi.single a 1))

theorem payoffField_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ)
    (x : Weights ι A) (i : ι) (a : A i) :
    payoffField u x i a = GameTheory.multilinearPayoff u i (Function.update x i (Pi.single a 1)) :=
  rfl

theorem payoffField_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ)
    (x : Weights ι A) (i : ι) (a : A i) :
    payoffField u x i a =
      ∑ b : (∀ j, A j) with b i = a, u i b * ∏ j ∈ Finset.univ.erase i, x j (b j) := by
  rw [payoffField_apply, GameTheory.multilinearPayoff_apply, ← Finset.sum_filter_add_sum_filter_not
    Finset.univ (fun b : ∀ j, A j ↦ b i = a)]
  have hzero : (∑ b ∈ Finset.univ with ¬b i = a,
      (∏ j, Function.update x i (Pi.single a (1 : ℝ)) j (b j)) * u i b) = 0 := by
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hne : b i ≠ a := (Finset.mem_filter.mp hb).2
    have hprod : ∏ j, Function.update x i (Pi.single a (1 : ℝ)) j (b j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Pi.single_eq_of_ne hne])
    rw [hprod, zero_mul]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hbi : b i = a := (Finset.mem_filter.mp hb).2
  rw [mul_comm, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  simp only [Function.update_self, hbi, Pi.single_eq_same, one_mul]
  exact Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]

@[simp]
theorem payoffField_pure {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ)
    (b : ∀ j, A j) (i : ι) (a : A i) :
    payoffField u (fun j ↦ Pi.single (b j) (1 : ℝ)) i a = u i (Function.update b i a) := by
  rw [payoffField_apply]
  have hupd : Function.update (fun j ↦ Pi.single (b j) (1 : ℝ)) i (Pi.single a 1) =
      (fun j ↦ (Pi.single (Function.update b i a j) (1 : ℝ) : A j → ℝ)) := by
    ext j c
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [hupd, GameTheory.multilinearPayoff_pi_single]

theorem multilinearPayoff_eq_sum_payoffField {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (x : Weights ι A) (i : ι) :
    GameTheory.multilinearPayoff u i x = ∑ a : A i, x i a * payoffField u x i a := by
  simpa only [Function.update_eq_self, payoffField] using
    GameTheory.multilinearPayoff_update_eq_sum u i x (x i)

theorem multilinearPayoff_update_eq_sum_payoffField {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (x : Weights ι A) (i : ι) (v : A i → ℝ) :
    GameTheory.multilinearPayoff u i (Function.update x i v) =
      ∑ a : A i, v a * payoffField u x i a :=
  GameTheory.multilinearPayoff_update_eq_sum u i x v

/-- Full payoff field $v_{i,\alpha}(x)$ is independent of player $i$'s strategy $x_i$
(Lemma B.3). -/
@[simp]
theorem payoffField_update_self {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ)
    (x : Weights ι A) (i : ι) (v : A i → ℝ) (a : A i) :
    payoffField u (Function.update x i v) i a = payoffField u x i a := by
  simp only [payoffField_apply, Function.update_idem]

theorem contDiff_payoffField {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ)
    {n : WithTop ℕ∞} :
    ContDiff ℝ n (payoffField u) := by
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun a ↦ ?_
  have heq : (fun x : Weights ι A ↦ payoffField u x i a) =
      fun x ↦ ∑ b : (∀ j, A j) with b i = a, u i b * ∏ j ∈ Finset.univ.erase i, x j (b j) :=
    funext fun x ↦ payoffField_eq_sum u x i a
  rw [heq]
  refine ContDiff.sum fun b _ ↦ ContDiff.const_smul (c := u i b) ?_
  refine contDiff_prod fun j _ ↦ ?_
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A j ↦ ℝ) (b j)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun k ↦ A k → ℝ) j)).contDiff

theorem hasDerivAt_payoffField_self {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ)
    (x : Weights ι A) (i : ι) (a b : A i) :
    HasDerivAt
      (fun t : ℝ ↦ payoffField u (Function.update x i (Function.update (x i) b t)) i a)
      0 (x i b) := by
  have heq :
      (fun t : ℝ ↦ payoffField u (Function.update x i (Function.update (x i) b t)) i a) =
      fun _ ↦ payoffField u x i a :=
    funext fun t ↦ payoffField_update_self u x i _ a
  rw [heq]
  exact hasDerivAt_const (x i b) (payoffField u x i a)

theorem hasDerivAt_multilinearPayoff_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ)
    (x : Weights ι A) (i : ι) (a : A i) :
    HasDerivAt
      (fun t : ℝ ↦
        GameTheory.multilinearPayoff u i (Function.update x i (Function.update (x i) a t)))
      (payoffField u x i a) (x i a) := by
  have heq : (fun t : ℝ ↦
        GameTheory.multilinearPayoff u i (Function.update x i (Function.update (x i) a t))) =
      fun t : ℝ ↦ t * payoffField u x i a +
        ∑ c ∈ Finset.univ.erase a, x i c * payoffField u x i c := by
    ext t
    rw [multilinearPayoff_update_eq_sum_payoffField,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun c hc ↦ ?_
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hc)]
  rw [heq]
  have hd := ((hasDerivAt_id (x i a)).mul_const (payoffField u x i a)).add_const
    (∑ c ∈ Finset.univ.erase a, x i c * payoffField u x i c)
  simpa only [id_eq, one_mul] using hd

/-- Nash equilibrium (`eq:Nash`) equivalence in inner-product payoff-field form. -/
theorem isMixedNashEquilibrium_iff_payoffField {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ)
    (σ : StrategyProfile ι A) :
    GameTheory.IsMixedNashEquilibrium u σ ↔
      ∀ i, ∀ y ∈ simplexWeights,
        ∑ a : A i, payoffField u (profileWeights σ) i a * y i a ≤
          ∑ a : A i, payoffField u (profileWeights σ) i a * (σ i).weights a := by
  rw [GameTheory.isMixedNashEquilibrium_iff]
  constructor
  · intro h i y hy
    let τ : Convexity.StdSimplex ℝ (A i) := simplexWeightsToProfile hy i
    have hτ : ∀ a, τ.weights a = y i a := fun a ↦
      congrFun (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr (hy i)).choose_spec a
    have hle := h i τ
    rw [GameTheory.mixedPayoff_eq_multilinearPayoff, GameTheory.mixedPayoff_eq_multilinearPayoff]
      at hle
    have hself : (fun j ↦ (⇑(σ j).weights : A j → ℝ)) = profileWeights σ := rfl
    have hupd : (fun j ↦ (⇑(Function.update σ i τ j).weights : A j → ℝ)) =
        Function.update (profileWeights σ) i (⇑τ.weights) := by
      ext j c
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, profileWeights]
    rw [hupd, hself, multilinearPayoff_update_eq_sum_payoffField,
      multilinearPayoff_eq_sum_payoffField] at hle
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ ↦ ?_))
      (hle.trans (le_of_eq (Finset.sum_congr rfl fun a _ ↦ mul_comm _ _)))
    rw [← hτ a, mul_comm]
  · intro h i τ
    rw [GameTheory.mixedPayoff_eq_multilinearPayoff, GameTheory.mixedPayoff_eq_multilinearPayoff]
    have hself : (fun j ↦ (⇑(σ j).weights : A j → ℝ)) = profileWeights σ := rfl
    have hupd : (fun j ↦ (⇑(Function.update σ i τ j).weights : A j → ℝ)) =
        Function.update (profileWeights σ) i (⇑τ.weights) := by
      ext j c
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, profileWeights]
    rw [hupd, hself, multilinearPayoff_update_eq_sum_payoffField,
      multilinearPayoff_eq_sum_payoffField]
    have hy := h i (profileWeights (Function.update σ i τ))
      (profileWeights_mem_simplexWeights (Function.update σ i τ))
    have hleft : (∑ a : A i, τ.weights a * payoffField u (profileWeights σ) i a) =
        ∑ a : A i, payoffField u (profileWeights σ) i a *
          profileWeights (Function.update σ i τ) i a :=
      Finset.sum_congr rfl fun a _ ↦ by simp [profileWeights, mul_comm]
    have hright : (∑ a : A i, payoffField u (profileWeights σ) i a * (σ i).weights a) =
        ∑ a : A i, (σ i).weights a * payoffField u (profileWeights σ) i a :=
      Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
    exact hleft ▸ hright ▸ hy

/-- Effective payoff field $\tilde{v}_{i,\mu}(\tilde{x}) =
v_{i,\mu}(\iota_0(\tilde{x})) - v_{i,a_0(i)}(\iota_0(\tilde{x}))$ (`eq:eff-rep-payfield`). -/
noncomputable def effPayoffField {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    (xe : EffWeights A a₀) : EffWeights A a₀ :=
  fun i μ ↦ payoffField u (iotaZero a₀ xe) i μ.1 - payoffField u (iotaZero a₀ xe) i (a₀ i)

theorem effPayoffField_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    (xe : EffWeights A a₀) (i : ι) (μ : EffAction A a₀ i) :
    effPayoffField u a₀ xe i μ =
      payoffField u (iotaZero a₀ xe) i μ.1 - payoffField u (iotaZero a₀ xe) i (a₀ i) :=
  rfl

theorem effPayoffField_eq_of_piZero {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    {x : Weights ι A} (hx : ∀ i, ∑ a : A i, x i a = 1) (i : ι) (μ : EffAction A a₀ i) :
    effPayoffField u a₀ (piZero a₀ x) i μ = payoffField u x i μ.1 - payoffField u x i (a₀ i) := by
  rw [effPayoffField_apply, iotaZero_piZero_eq_self a₀ hx]

/-- Effective payoff field $\tilde{v}_{i,\mu}(\tilde{x})$ does not depend on player $i$'s
effective strategy $\tilde{x}_i$ (Lemma B.3). -/
@[simp]
theorem effPayoffField_update_self {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    (xe : EffWeights A a₀) (i : ι) (w : EffAction A a₀ i → ℝ) (μ : EffAction A a₀ i) :
    effPayoffField u a₀ (Function.update xe i w) i μ = effPayoffField u a₀ xe i μ := by
  have hupd : iotaZero a₀ (Function.update xe i w) =
      Function.update (iotaZero a₀ xe) i (iotaZero a₀ (Function.update xe i w) i) := by
    ext j b
    by_cases hji : j = i
    · subst hji; simp
    · by_cases hb : b = a₀ j
      · subst hb; simp [Function.update_of_ne hji]
      · simp [Function.update_of_ne hji, hb]
  rw [effPayoffField_apply, effPayoffField_apply, hupd, payoffField_update_self,
    payoffField_update_self]

theorem contDiff_effPayoffField {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    {n : WithTop ℕ∞} :
    ContDiff ℝ n (effPayoffField u a₀) := by
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun μ ↦ ContDiff.sub ?_ ?_
  · exact (contDiff_apply ℝ (fun _ : A i ↦ ℝ) μ.1).comp
      ((contDiff_apply ℝ (fun j ↦ A j → ℝ) i).comp
        ((contDiff_payoffField u).comp (contDiff_iotaZero a₀)))
  · exact (contDiff_apply ℝ (fun _ : A i ↦ ℝ) (a₀ i)).comp
      ((contDiff_apply ℝ (fun j ↦ A j → ℝ) i).comp
        ((contDiff_payoffField u).comp (contDiff_iotaZero a₀)))

/-- Partial derivative of effective payoff function $\tilde{u}_i$ equals the effective payoff
field $\tilde{v}_{i,\mu}$ (`eq:eff-payfield-is-eff-individual-differential`). -/
theorem hasDerivAt_effFun_multilinearPayoff_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ)
    (a₀ : ∀ i, A i) (xe : EffWeights A a₀) (i : ι) (μ : EffAction A a₀ i) :
    HasDerivAt
      (fun t : ℝ ↦ effFun a₀ (GameTheory.multilinearPayoff u i)
        (Function.update xe i (Function.update (xe i) μ t)))
      (effPayoffField u a₀ xe i μ) (xe i μ) := by
  let x := iotaZero a₀ xe
  let rest : ℝ :=
    (1 - ∑ ν ∈ Finset.univ.erase μ, xe i ν) * payoffField u x i (a₀ i) +
      ∑ ν ∈ Finset.univ.erase μ, xe i ν * payoffField u x i ν.1
  have heq : (fun t : ℝ ↦ effFun a₀ (GameTheory.multilinearPayoff u i)
        (Function.update xe i (Function.update (xe i) μ t))) =
      fun t : ℝ ↦ (t * payoffField u x i μ.1 - t * payoffField u x i (a₀ i)) + rest := by
    ext t
    have hiota : iotaZero a₀ (Function.update xe i (Function.update (xe i) μ t)) =
        Function.update x i
          (iotaZero a₀ (Function.update xe i (Function.update (xe i) μ t)) i) := by
      ext j b
      by_cases hji : j = i
      · subst hji; simp
      · by_cases hb : b = a₀ j
        · subst hb; simp [x, Function.update_of_ne hji]
        · simp [x, Function.update_of_ne hji, hb]
    rw [effFun, hiota, multilinearPayoff_update_eq_sum_payoffField,
      sum_eq_base_add_sum_eff a₀ i, iotaZero_apply_base]
    have hsum_eff : (∑ ν : EffAction A a₀ i,
          iotaZero a₀ (Function.update xe i (Function.update (xe i) μ t)) i ν.1 *
            payoffField u x i ν.1) =
        t * payoffField u x i μ.1 +
          ∑ ν ∈ Finset.univ.erase μ, xe i ν * payoffField u x i ν.1 := by
      have hcongr : (∑ ν : EffAction A a₀ i,
            iotaZero a₀ (Function.update xe i (Function.update (xe i) μ t)) i ν.1 *
              payoffField u x i ν.1) =
          ∑ ν : EffAction A a₀ i, Function.update (xe i) μ t ν * payoffField u x i ν.1 :=
        Finset.sum_congr rfl fun ν _ ↦ by rw [iotaZero_apply_eff, Function.update_self]
      rw [hcongr, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun ν hν ↦ ?_
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hν)]
    have hsum_upd : ∑ ν : EffAction A a₀ i, Function.update (xe i) μ t ν =
        t + ∑ ν ∈ Finset.univ.erase μ, xe i ν := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun ν hν ↦ ?_
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hν)]
    have hsimp : (∑ ν : EffAction A a₀ i,
          Function.update xe i (Function.update (xe i) μ t) i ν) =
        ∑ ν : EffAction A a₀ i, Function.update (xe i) μ t ν :=
      Finset.sum_congr rfl fun ν _ ↦ by simp
    rw [hsum_eff, hsimp, hsum_upd]
    dsimp only [rest]
    ring
  rw [heq]
  have hd1 := (hasDerivAt_id (xe i μ)).mul_const (payoffField u x i μ.1)
  have hd2 := (hasDerivAt_id (xe i μ)).mul_const (payoffField u x i (a₀ i))
  have hd := (hd1.fun_sub hd2).add_const rest
  refine hd.congr_deriv ?_
  simp [effPayoffField_apply, x]

/-- Effective payoff field Jacobian formula (`lemma:chain-derivative-eff-payfield`). -/
theorem hasDerivAt_effPayoffField_basis {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    (xe : EffWeights A a₀) (i j : ι) (μ : EffAction A a₀ i) (ν : EffAction A a₀ j) :
    HasDerivAt
      (fun t : ℝ ↦ effPayoffField u a₀ (xe + t • effBasisVec a₀ j ν) i μ)
      ((fderiv ℝ (fun x : Weights ι A ↦ payoffField u x i μ.1 - payoffField u x i (a₀ i))
        (iotaZero a₀ xe)) (iotaZeroBasisVec a₀ j ν)) 0 := by
  let g : Weights ι A → ℝ := fun x ↦ payoffField u x i μ.1 - payoffField u x i (a₀ i)
  have hg_cd : ContDiff ℝ 1 g :=
    ((contDiff_apply ℝ (fun _ : A i ↦ ℝ) μ.1).comp
      ((contDiff_apply ℝ (fun k ↦ A k → ℝ) i).comp (contDiff_payoffField u))).sub
      ((contDiff_apply ℝ (fun _ : A i ↦ ℝ) (a₀ i)).comp
        ((contDiff_apply ℝ (fun k ↦ A k → ℝ) i).comp (contDiff_payoffField u)))
  have hg_fd : HasFDerivAt g (fderiv ℝ g (iotaZero a₀ xe)) (iotaZero a₀ xe) :=
    (hg_cd.differentiable one_ne_zero (iotaZero a₀ xe)).hasFDerivAt
  simpa only [effFun, g, effPayoffField_apply] using hasDerivAt_effFun_basis a₀ hg_fd j ν

end MultilinearAndPayoffFields

end Papers.arxiv_2405_07224
