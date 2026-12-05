module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaqib Ayoub Bhat, Asif Khan, "Boundary
   Interpolation on Triangles via Neural Network Operators", arXiv:2410.02793,
   https://arxiv.org/abs/2410.02793. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Algebra.Support

/-!
# Sigmoidal Activation Kernels, Univariate Neural Network Operators, and Ramp Examples

This module formalizes under standard Lean axioms the foundational univariate activation theory,
partition-of-unity kernel localization, single-variable neural network interpolation operators,
modulus of continuity estimates, and concrete ramp activation examples from Aaqib Ayoub Bhat and
Asif Khan, *Boundary Interpolation on Triangles via Neural Network Operators* (`arXiv:2410.02793v1`,
`Triangle_arXiv_1.tex`).

## Main declarations

* `Papers.arxiv_2410_02793.supNormOn`: uniform supremum norm of a real-valued function on a set.
* `Papers.arxiv_2410_02793.feedForwardNN`: single-hidden-layer feed-forward neural network on
  Euclidean space `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2410_02793.IsSigmoidal`: measurable real-valued function tending to `1` at `+∞`
  and to `0` at `-∞`.
* `Papers.arxiv_2410_02793.InActivationClass`, `Papers.arxiv_2410_02793.activationClass`:
  nondecreasing sigmoidal activation functions `ξ ∈ 𝒜(m)` with `m > 0`, `ξ(x) = 1` for `x ≥ m`,
  and `ξ(x) = 0` for `x ≤ -m`.
* `Papers.arxiv_2410_02793.psiKernel`: symmetric difference kernel `Ψ(x) = ξ(x + m) - ξ(x - m)`
  together with its nonnegativity, piecewise monotonicity, compact support in `[-2m, 2m]`,
  two-term translation identity, and discrete partition-of-unity and localization bounds
  (`sum_psiKernel_sub_natCast`, `abs_sum_mul_psiKernel_sub_le`).
* `Papers.arxiv_2410_02793.univariateOp`, `Papers.arxiv_2410_02793.modulusOfContinuity`:
  Qian–Yu univariate neural network operator `𝒮_{n,ξ}` on `[a, b]`, endpoint interpolation,
  constant reproduction, modulus of continuity `ω(f, δ)`, and quantitative error bound
  `abs_univariateOp_sub_le`.
* `Papers.arxiv_2410_02793.rhoR`, `Papers.arxiv_2410_02793.phiR`,
  `Papers.arxiv_2410_02793.sigmaR`, `Papers.arxiv_2410_02793.psiR`,
  `Papers.arxiv_2410_02793.sigmaUnit`, `Papers.arxiv_2410_02793.phiUnit`:
  concrete smooth and piecewise-linear ramp activations in `𝒜(1/2)` and `𝒜(1)` and the piecewise
  formulas for their associated kernels.

## Source correspondence

* Section 1, Equations (1.1)–(1.2): `feedForwardNN`, `continuous_feedForwardNN`.
* Section 2, Definition 1: `IsSigmoidal`, `isSigmoidal_of_monotone_of_eq`.
* Section 2, Definition 2: `InActivationClass`, `activationClass`, `inActivationClass_of_monotone`.
* Section 2, Equation (2.1) and Lemma 1: `psiKernel`, `not_monotone_psiKernel`,
  `psiKernel_nonneg`, `psiKernel_monoOn_Iic`, `psiKernel_antiOn_Ici`,
  `support_psiKernel_subset_Ioo`, `support_psiKernel_subset`, `tsupport_psiKernel_subset`,
  `psiKernel_add_sub_two_mul`.
* Section 3, Equation (3.1) and Equations (3.5)–(3.6): `univariateOp`,
  `univariateOp_const_one`, `univariateOp_left`, `univariateOp_right`, `modulusOfContinuity`,
  `modulusOfContinuity_eq_shift`, `abs_univariateOp_sub_le`.
* Section 6, Examples 1–3, Equations (6.1)–(6.6): `rhoR`, `phiR`,
  `rhoR_inActivationClass`, `phiR_eq_piecewise`, `sigmaR`, `psiR`, `sigmaR_inActivationClass`,
  `psiR_eq_piecewise`, `sigmaUnit`, `phiUnit`, `sigmaUnit_inActivationClass`,
  `phiUnit_eq_piecewise`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2410_02793

/-! ### Uniform supremum norm on a set -/

/-- Uniform supremum norm `sup_{x ∈ X} |g x|` of a real-valued function `g` on a subset `X`. -/
noncomputable def supNormOn {α : Type*} (X : Set α) (g : α → ℝ) : ℝ :=
  sSup ((fun x ↦ |g x|) '' X)

/-- Unfolding identity for `supNormOn`. -/
theorem supNormOn_def {α : Type*} (X : Set α) (g : α → ℝ) :
    supNormOn X g = sSup ((fun x ↦ |g x|) '' X) := by
  rfl

/-- Pointwise values `|g x|` for `x ∈ X` are bounded above by `supNormOn X g` when the image of
`|g|` on `X` is bounded above. -/
theorem le_supNormOn {α : Type*} {X : Set α} {g : α → ℝ} {x : α} (hx : x ∈ X)
    (hb : BddAbove ((fun x ↦ |g x|) '' X)) :
    |g x| ≤ supNormOn X g :=
  le_csSup hb ⟨x, hx, rfl⟩

/-- If `X` is nonempty and `|g x| ≤ M` for all `x ∈ X`, then `supNormOn X g ≤ M`. -/
theorem supNormOn_le {α : Type*} {X : Set α} {g : α → ℝ} {M : ℝ} (hne : X.Nonempty)
    (hM : ∀ x ∈ X, |g x| ≤ M) :
    supNormOn X g ≤ M :=
  csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hM x hx)

/-- If `0 ≤ M` and `|g x| ≤ M` for all `x ∈ X`, then `supNormOn X g ≤ M`. -/
theorem supNormOn_le_of_nonneg {α : Type*} {X : Set α} {g : α → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ X, |g x| ≤ M) :
    supNormOn X g ≤ M :=
  Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact hM x hx) hM0

/-- The uniform supremum norm `supNormOn X g` is nonnegative. -/
theorem supNormOn_nonneg {α : Type*} (X : Set α) (g : α → ℝ) :
    0 ≤ supNormOn X g :=
  Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact abs_nonneg (g x))

/-- Nonnegativity of `supNormOn X g` witnessed directly from a point of `X` and upper boundedness
without invoking totalized empty/unbounded supremum defaults. -/
theorem supNormOn_nonneg_of_bddAbove {α : Type*} {X : Set α} {g : α → ℝ} (hne : X.Nonempty)
    (hb : BddAbove ((fun x ↦ |g x|) '' X)) :
    0 ≤ supNormOn X g :=
  (abs_nonneg (g hne.some)).trans (le_supNormOn hne.some_mem hb)

/-- On a compact set `X`, any function `g` continuous on `X` has bounded `|g|`-image. -/
theorem bddAbove_abs_image_of_isCompact {α : Type*} [TopologicalSpace α] {X : Set α}
    (hX : IsCompact X) {g : α → ℝ} (hg : ContinuousOn g X) :
    BddAbove ((fun x ↦ |g x|) '' X) :=
  (hX.image_of_continuousOn hg.abs).bddAbove

/-! ### Single-hidden-layer feed-forward neural networks -/

/-- Single-hidden-layer feed-forward neural network `∑ k, c k * ξ (⟪a k, x⟫_ℝ + b k)` with `n`
hidden neurons, activation `ξ : ℝ → ℝ`, output weights `c`, input weights `a`, and biases `b` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def feedForwardNN {d : ℕ} (n : ℕ) (ξ : ℝ → ℝ) (c : Fin n → ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin n, c k * ξ (⟪a k, x⟫_ℝ + b k)

/-- Unfolding identity for `feedForwardNN`. -/
theorem feedForwardNN_def {d : ℕ} (n : ℕ) (ξ : ℝ → ℝ) (c : Fin n → ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    feedForwardNN n ξ c a b x = ∑ k : Fin n, c k * ξ (⟪a k, x⟫_ℝ + b k) := by
  rfl

/-- A feed-forward neural network with zero hidden neurons vanishes identically. -/
@[simp, grind =]
theorem feedForwardNN_zero {d : ℕ} (ξ : ℝ → ℝ) (c : Fin 0 → ℝ)
    (a : Fin 0 → EuclideanSpace ℝ (Fin d)) (b : Fin 0 → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    feedForwardNN 0 ξ c a b x = 0 := by
  simp [feedForwardNN]

/-- A single-hidden-layer feed-forward neural network with continuous activation is continuous. -/
theorem continuous_feedForwardNN {d : ℕ} (n : ℕ) {ξ : ℝ → ℝ} (hξ : Continuous ξ)
    (c : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) :
    Continuous (feedForwardNN n ξ c a b) := by
  unfold feedForwardNN
  change Continuous fun x ↦ ∑ k ∈ (Finset.univ : Finset (Fin n)), c k * ξ (⟪a k, x⟫_ℝ + b k)
  refine Finset.induction_on Finset.univ ?_ ?_
  · simpa using continuous_const
  · intro k s hks ih
    simp_rw [Finset.sum_insert hks]
    exact (continuous_const.mul
      (hξ.comp ((continuous_const.inner continuous_id).add continuous_const))).add ih

/-! ### Sigmoidal functions, activation class `𝒜(m)`, and kernel `Ψ` -/

/-- A function `ξ : ℝ → ℝ` is sigmoidal if it is Borel measurable and satisfies
`lim_{x → +∞} ξ(x) = 1` and `lim_{x → -∞} ξ(x) = 0`. -/
def IsSigmoidal (ξ : ℝ → ℝ) : Prop :=
  Measurable ξ ∧ Tendsto ξ atTop (𝓝 1) ∧ Tendsto ξ atBot (𝓝 0)

/-- Characterization of `IsSigmoidal`. -/
@[simp, grind =]
theorem isSigmoidal_iff (ξ : ℝ → ℝ) :
    IsSigmoidal ξ ↔ Measurable ξ ∧ Tendsto ξ atTop (𝓝 1) ∧ Tendsto ξ atBot (𝓝 0) :=
  Iff.rfl

/-- Borel measurability of a sigmoidal function. -/
theorem IsSigmoidal.measurable {ξ : ℝ → ℝ} (h : IsSigmoidal ξ) : Measurable ξ :=
  h.1

/-- Limit `1` at `+∞` of a sigmoidal function. -/
theorem IsSigmoidal.tendsto_atTop {ξ : ℝ → ℝ} (h : IsSigmoidal ξ) : Tendsto ξ atTop (𝓝 1) :=
  h.2.1

/-- Limit `0` at `-∞` of a sigmoidal function. -/
theorem IsSigmoidal.tendsto_atBot {ξ : ℝ → ℝ} (h : IsSigmoidal ξ) : Tendsto ξ atBot (𝓝 0) :=
  h.2.2

/-- Any monotone function equal to `1` on `[m, ∞)` and equal to `0` on `(-∞, -m]` is sigmoidal. -/
theorem isSigmoidal_of_monotone_of_eq {m : ℝ} {ξ : ℝ → ℝ} (hmono : Monotone ξ)
    (h1 : ∀ x, m ≤ x → ξ x = 1) (h0 : ∀ x, x ≤ -m → ξ x = 0) :
    IsSigmoidal ξ := by
  refine ⟨hmono.measurable, ?_, ?_⟩
  · exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨m, fun x hx ↦ (h1 x hx).symm⟩)
  · exact tendsto_const_nhds.congr' (eventually_atBot.mpr ⟨-m, fun x hx ↦ (h0 x hx).symm⟩)

/-- Membership predicate for the Qian–Yu sigmoidal activation class `𝒜(m)`: `0 < m`, `ξ` is
sigmoidal and nondecreasing, `ξ(x) = 1` for `x ≥ m`, and `ξ(x) = 0` for `x ≤ -m`. -/
def InActivationClass (m : ℝ) (ξ : ℝ → ℝ) : Prop :=
  0 < m ∧ IsSigmoidal ξ ∧ Monotone ξ ∧ (∀ x, m ≤ x → ξ x = 1) ∧ (∀ x, x ≤ -m → ξ x = 0)

/-- The set `𝒜(m)` of nondecreasing compactly-transitioning sigmoidal activations. -/
def activationClass (m : ℝ) : Set (ℝ → ℝ) :=
  {ξ | InActivationClass m ξ}

/-- Unfolding equivalence for `InActivationClass`. -/
theorem inActivationClass_def (m : ℝ) (ξ : ℝ → ℝ) :
    InActivationClass m ξ ↔
      0 < m ∧ IsSigmoidal ξ ∧ Monotone ξ ∧ (∀ x, m ≤ x → ξ x = 1) ∧ (∀ x, x ≤ -m → ξ x = 0) :=
  Iff.rfl

/-- Membership in `activationClass m` unfolds to `InActivationClass m ξ`. -/
@[simp, grind =]
theorem mem_activationClass_iff (m : ℝ) (ξ : ℝ → ℝ) :
    ξ ∈ activationClass m ↔ InActivationClass m ξ :=
  Iff.rfl

/-- Positivity of the width parameter `m` for `InActivationClass m ξ`. -/
theorem InActivationClass.pos {m : ℝ} {ξ : ℝ → ℝ} (h : InActivationClass m ξ) : 0 < m :=
  h.1

/-- Every `ξ` in `InActivationClass m ξ` is sigmoidal. -/
theorem InActivationClass.isSigmoidal {m : ℝ} {ξ : ℝ → ℝ} (h : InActivationClass m ξ) :
    IsSigmoidal ξ :=
  h.2.1

/-- Every `ξ` in `InActivationClass m ξ` is monotone (nondecreasing). -/
theorem InActivationClass.monotone {m : ℝ} {ξ : ℝ → ℝ} (h : InActivationClass m ξ) :
    Monotone ξ :=
  h.2.2.1

/-- For `ξ` in `InActivationClass m ξ`, `ξ x = 1` whenever `m ≤ x`. -/
theorem InActivationClass.eq_one_of_le {m : ℝ} {ξ : ℝ → ℝ} (h : InActivationClass m ξ) {x : ℝ}
    (hx : m ≤ x) :
    ξ x = 1 :=
  h.2.2.2.1 x hx

/-- For `ξ` in `InActivationClass m ξ`, `ξ x = 0` whenever `x ≤ -m`. -/
theorem InActivationClass.eq_zero_of_le {m : ℝ} {ξ : ℝ → ℝ} (h : InActivationClass m ξ) {x : ℝ}
    (hx : x ≤ -m) :
    ξ x = 0 :=
  h.2.2.2.2 x hx

/-- Every `ξ` in `InActivationClass m ξ` takes nonnegative values. -/
theorem InActivationClass.nonneg {m : ℝ} {ξ : ℝ → ℝ} (h : InActivationClass m ξ) (x : ℝ) :
    0 ≤ ξ x := by
  rcases le_total x (-m) with hx | hx
  · rw [h.eq_zero_of_le hx]
  · calc
      0 = ξ (-m) := (h.eq_zero_of_le le_rfl).symm
      _ ≤ ξ x := h.monotone hx

/-- Every `ξ` in `InActivationClass m ξ` is bounded above by `1`. -/
theorem InActivationClass.le_one {m : ℝ} {ξ : ℝ → ℝ} (h : InActivationClass m ξ) (x : ℝ) :
    ξ x ≤ 1 := by
  rcases le_total m x with hx | hx
  · rw [h.eq_one_of_le hx]
  · calc
      ξ x ≤ ξ m := h.monotone hx
      _ = 1 := h.eq_one_of_le le_rfl

/-- Constructor for `InActivationClass m ξ` from monotonicity and saturation outside `(-m, m)`. -/
theorem inActivationClass_of_monotone {m : ℝ} {ξ : ℝ → ℝ} (hm : 0 < m) (hmono : Monotone ξ)
    (h1 : ∀ x, m ≤ x → ξ x = 1) (h0 : ∀ x, x ≤ -m → ξ x = 0) :
    InActivationClass m ξ :=
  ⟨hm, isSigmoidal_of_monotone_of_eq hmono h1 h0, hmono, h1, h0⟩

/-- Symmetric translation-difference kernel `Ψ(x) = ξ(x + m) - ξ(x - m)` associated with an
activation function `ξ` and parameter `m`. -/
noncomputable def psiKernel (m : ℝ) (ξ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ξ (x + m) - ξ (x - m)

/-- Unfolding identity for `psiKernel`. -/
theorem psiKernel_def (m : ℝ) (ξ : ℝ → ℝ) (x : ℝ) :
    psiKernel m ξ x = ξ (x + m) - ξ (x - m) := by
  rfl

/-- At the origin, `psiKernel m ξ 0 = 1` for every `ξ` in `InActivationClass m ξ`. -/
theorem psiKernel_zero {m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) :
    psiKernel m ξ 0 = 1 := by
  simp [psiKernel, hξ.eq_one_of_le le_rfl, hξ.eq_zero_of_le le_rfl]

/-- `psiKernel m ξ x = 0` whenever `2 * m ≤ x`. -/
theorem psiKernel_eq_zero_of_two_mul_le {m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ)
    {x : ℝ} (hx : 2 * m ≤ x) :
    psiKernel m ξ x = 0 := by
  have hm : 0 < m := hξ.pos
  have h1 : ξ (x + m) = 1 := hξ.eq_one_of_le (by linarith)
  have h2 : ξ (x - m) = 1 := hξ.eq_one_of_le (by linarith)
  simp [psiKernel, h1, h2]

/-- `psiKernel m ξ x = 0` whenever `x ≤ -(2 * m)`. -/
theorem psiKernel_eq_zero_of_le_neg_two_mul {m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ)
    {x : ℝ} (hx : x ≤ -(2 * m)) :
    psiKernel m ξ x = 0 := by
  have hm : 0 < m := hξ.pos
  have h1 : ξ (x + m) = 0 := hξ.eq_zero_of_le (by linarith)
  have h2 : ξ (x - m) = 0 := hξ.eq_zero_of_le (by linarith)
  simp [psiKernel, h1, h2]

/-- `psiKernel m ξ x = 0` whenever `2 * m ≤ |x|`. -/
theorem psiKernel_eq_zero_of_two_mul_le_abs {m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ)
    {x : ℝ} (hx : 2 * m ≤ |x|) :
    psiKernel m ξ x = 0 := by
  rcases le_abs.mp hx with h | h
  · exact psiKernel_eq_zero_of_two_mul_le hξ h
  · exact psiKernel_eq_zero_of_le_neg_two_mul hξ (by linarith)

/-- `psiKernel m ξ x ≤ 1` for all `x : ℝ`. -/
theorem psiKernel_le_one {m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) (x : ℝ) :
    psiKernel m ξ x ≤ 1 := by
  have h1 : ξ (x + m) ≤ 1 := hξ.le_one (x + m)
  have h0 : 0 ≤ ξ (x - m) := hξ.nonneg (x - m)
  linarith [psiKernel_def m ξ x]

/-- Continuity of `psiKernel m ξ` when `ξ` is continuous. -/
theorem continuous_psiKernel (m : ℝ) {ξ : ℝ → ℝ} (hξ : Continuous ξ) :
    Continuous (psiKernel m ξ) := by
  unfold psiKernel
  exact (hξ.comp (continuous_id.add continuous_const)).sub
    (hξ.comp (continuous_id.sub continuous_const))

/-- Universal refutation of global monotonicity of `psiKernel m ξ`: for every `ξ` in
`InActivationClass m ξ`, `psiKernel m ξ` is not monotone on `ℝ` since `0 ≤ 2 * m`,
`psiKernel m ξ 0 = 1`, and `psiKernel m ξ (2 * m) = 0`. -/
theorem not_monotone_psiKernel {m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) :
    ¬ Monotone (psiKernel m ξ) := by
  intro hmono
  have hm : 0 ≤ 2 * m := by linarith [hξ.pos]
  have hle : psiKernel m ξ 0 ≤ psiKernel m ξ (2 * m) := hmono hm
  rw [psiKernel_zero hξ, psiKernel_eq_zero_of_two_mul_le hξ le_rfl] at hle
  linarith

/-- Nonnegativity of `psiKernel m ξ` across `ℝ`. -/
theorem psiKernel_nonneg {m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) (x : ℝ) :
    0 ≤ psiKernel m ξ x := by
  have hm : x - m ≤ x + m := by linarith [hξ.pos]
  exact sub_nonneg.mpr (hξ.monotone hm)

/-- `psiKernel m ξ` is nondecreasing on `(-∞, 0]`. -/
theorem psiKernel_monoOn_Iic {m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) :
    MonotoneOn (psiKernel m ξ) (Iic 0) := by
  intro x hx y hy hxy
  have hx0 : ξ (x - m) = 0 := hξ.eq_zero_of_le (by linarith [mem_Iic.mp hx])
  have hy0 : ξ (y - m) = 0 := hξ.eq_zero_of_le (by linarith [mem_Iic.mp hy])
  simp only [psiKernel, hx0, hy0, sub_zero]
  exact hξ.monotone (by linarith)

/-- `psiKernel m ξ` is nonincreasing on `[0, ∞)`. -/
theorem psiKernel_antiOn_Ici {m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) :
    AntitoneOn (psiKernel m ξ) (Ici 0) := by
  intro x hx y hy hxy
  have hx1 : ξ (x + m) = 1 := hξ.eq_one_of_le (by linarith [mem_Ici.mp hx])
  have hy1 : ξ (y + m) = 1 := hξ.eq_one_of_le (by linarith [mem_Ici.mp hy])
  simp only [psiKernel, hx1, hy1]
  exact sub_le_sub_left (hξ.monotone (by linarith)) 1

/-- The open support of `psiKernel m ξ` is contained in `(-(2 * m), 2 * m)`. -/
theorem support_psiKernel_subset_Ioo {m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) :
    Function.support (psiKernel m ξ) ⊆ Ioo (-(2 * m)) (2 * m) := by
  intro x hx
  rw [Function.mem_support] at hx
  refine ⟨?_, ?_⟩
  · by_contra hle
    exact hx (psiKernel_eq_zero_of_le_neg_two_mul hξ (not_lt.mp hle))
  · by_contra hge
    exact hx (psiKernel_eq_zero_of_two_mul_le hξ (not_lt.mp hge))

/-- The support of `psiKernel m ξ` is contained in `[-(2 * m), 2 * m]`. -/
theorem support_psiKernel_subset {m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) :
    Function.support (psiKernel m ξ) ⊆ Icc (-(2 * m)) (2 * m) :=
  (support_psiKernel_subset_Ioo hξ).trans Ioo_subset_Icc_self

/-- The topological support (closure of support) of `psiKernel m ξ` is contained in
`[-(2 * m), 2 * m]`. -/
theorem tsupport_psiKernel_subset {m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) :
    tsupport (psiKernel m ξ) ⊆ Icc (-(2 * m)) (2 * m) :=
  closure_minimal (support_psiKernel_subset hξ) isClosed_Icc

/-- Two-term translation identity `Ψ(x) + Ψ(x - 2m) = 1` for `x ∈ [0, 2m]`. -/
theorem psiKernel_add_sub_two_mul {m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) {x : ℝ}
    (hx : x ∈ Icc 0 (2 * m)) :
    psiKernel m ξ x + psiKernel m ξ (x - 2 * m) = 1 := by
  have h1 : ξ (x + m) = 1 := hξ.eq_one_of_le (by linarith [hx.1])
  have h0 : ξ (x - 2 * m - m) = 0 := hξ.eq_zero_of_le (by linarith [hx.2])
  have hmid : x - 2 * m + m = x - m := by ring
  unfold psiKernel
  rw [h1, h0, hmid]
  ring

/-! ### Partition-of-unity and localization bounds -/

/-- Discrete partition-of-unity identity: for `1 ≤ n` and `u ∈ [0, n]`, the shifted kernels
`Ψ(2m(u - k))` for `0 ≤ k ≤ n` sum to `1`. -/
theorem sum_psiKernel_sub_natCast {m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) {n : ℕ}
    (hn : 1 ≤ n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (n : ℝ)) :
    ∑ k ∈ Finset.range (n + 1), psiKernel m ξ (2 * m * (u - (k : ℝ))) = 1 := by
  let i : ℕ := min ⌊u⌋₊ (n - 1)
  have hi_n : i + 1 ≤ n := by
    have : i ≤ n - 1 := min_le_right _ _
    exact (Nat.add_le_add_right this 1).trans_eq (Nat.sub_add_cancel hn)
  have hi_le : (i : ℝ) ≤ u := by
    have : (i : ℝ) ≤ (⌊u⌋₊ : ℝ) := Nat.cast_le.mpr (min_le_left _ _)
    exact this.trans (Nat.floor_le hu.1)
  have hu_le : u ≤ ((i + 1 : ℕ) : ℝ) := by
    rcases le_total ⌊u⌋₊ (n - 1) with hfloor | hfloor
    · have hi_eq : i = ⌊u⌋₊ := min_eq_left hfloor
      rw [hi_eq, Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one u).le
    · have hi_eq : i = n - 1 := min_eq_right hfloor
      have hsub : i + 1 = n := by rw [hi_eq]; exact Nat.sub_add_cancel hn
      rw [hsub]
      exact hu.2
  have hpair_sub : ({i, i + 1} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_range]
    omega
  have hzero : ∀ k ∈ Finset.range (n + 1), k ∉ ({i, i + 1} : Finset ℕ) →
      psiKernel m ξ (2 * m * (u - (k : ℝ))) = 0 := by
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have habs : 1 ≤ |u - (k : ℝ)| := by
      rcases lt_or_gt_of_ne hk.1 with hlt | hgt
      · have hk_le : (k : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hlt
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have hk_ge : ((i + 1 : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by
          have : i + 2 ≤ k := by omega
          exact_mod_cast this
        rw [abs_of_nonpos (by linarith)]
        linarith
    apply psiKernel_eq_zero_of_two_mul_le_abs hξ
    rw [abs_mul, abs_of_pos (by linarith [hξ.pos])]
    nlinarith [hξ.pos]
  rw [← Finset.sum_subset hpair_sub hzero,
    Finset.sum_pair (by omega : i ≠ i + 1)]
  have hx_mem : 2 * m * (u - (i : ℝ)) ∈ Icc 0 (2 * m) := by
    have hm : 0 < m := hξ.pos
    have hu_le' : u ≤ (i : ℝ) + 1 := by simpa [Nat.cast_add, Nat.cast_one] using hu_le
    exact ⟨by nlinarith, by nlinarith⟩
  have hshift : 2 * m * (u - ((i + 1 : ℕ) : ℝ)) = 2 * m * (u - (i : ℝ)) - 2 * m := by
    push_cast
    ring
  rw [hshift]
  exact psiKernel_add_sub_two_mul hξ hx_mem

/-- Kernel localization bound: if `|g k - v| ≤ M` whenever `k ≤ n` and `|u - k| ≤ 1`, then
`|∑_{k=0}^n g(k) Ψ(2m(u - k)) - v| ≤ M`. -/
theorem abs_sum_mul_psiKernel_sub_le {m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) {n : ℕ}
    (hn : 1 ≤ n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (n : ℝ)) (g : ℕ → ℝ) (v : ℝ) {M : ℝ}
    (hM0 : 0 ≤ M) (hbound : ∀ k ≤ n, |u - (k : ℝ)| ≤ 1 → |g k - v| ≤ M) :
    |∑ k ∈ Finset.range (n + 1), g k * psiKernel m ξ (2 * m * (u - (k : ℝ))) - v| ≤ M := by
  classical
  let w : ℕ → ℝ := fun k ↦ psiKernel m ξ (2 * m * (u - (k : ℝ)))
  let s : Finset ℕ := (Finset.range (n + 1)).filter (fun k ↦ |u - (k : ℝ)| ≤ 1)
  have hw_sum : ∑ k ∈ Finset.range (n + 1), w k = 1 := sum_psiKernel_sub_natCast hξ hn hu
  have hv_eq : v = ∑ k ∈ Finset.range (n + 1), v * w k := by
    rw [← Finset.mul_sum, hw_sum, mul_one]
  have hdiff : ∑ k ∈ Finset.range (n + 1), g k * w k - v =
      ∑ k ∈ s, (g k - v) * w k := by
    conv_lhs => rw [hv_eq, ← Finset.sum_sub_distrib]
    have hsub_eq : ∀ k, g k * w k - v * w k = (g k - v) * w k := fun k ↦ (sub_mul _ _ _).symm
    simp_rw [hsub_eq]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro k hk hks
    simp only [s, Finset.mem_filter, hk, true_and, not_le] at hks
    have hw0 : w k = 0 := by
      apply psiKernel_eq_zero_of_two_mul_le_abs hξ
      rw [abs_mul, abs_of_pos (by linarith [hξ.pos])]
      nlinarith [hξ.pos]
    simp [hw0]
  rw [hdiff]
  calc
    |∑ k ∈ s, (g k - v) * w k|
        ≤ ∑ k ∈ s, |(g k - v) * w k| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ s, |g k - v| * w k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (psiKernel_nonneg hξ _)]
    _ ≤ ∑ k ∈ s, M * w k := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        simp only [s, Finset.mem_filter, Finset.mem_range] at hk
        exact mul_le_mul_of_nonneg_right (hbound k (by omega) hk.2) (psiKernel_nonneg hξ _)
    _ = M * ∑ k ∈ s, w k := (Finset.mul_sum _ _ _).symm
    _ ≤ M := by
        refine mul_le_of_le_one_right hM0 ?_
        calc
          ∑ k ∈ s, w k ≤ ∑ k ∈ Finset.range (n + 1), w k :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun k _ _ ↦ psiKernel_nonneg hξ _)
          _ = 1 := hw_sum

/-! ### Univariate neural network operator and modulus of continuity -/

/-- Qian–Yu single-variable neural network operator `𝒮_{n,ξ}(f, x)` on `[a, b]` with step size
`h = (b - a) / n` and nodes `x_k = a + k h`. -/
noncomputable def univariateOp (m : ℝ) (ξ : ℝ → ℝ) (a b : ℝ) (n : ℕ) (f : ℝ → ℝ)
    (x : ℝ) : ℝ :=
  let h := (b - a) / (n : ℝ)
  ∑ k ∈ Finset.range (n + 1),
    f (a + (k : ℝ) * h) * psiKernel m ξ ((2 * m / h) * (x - (a + (k : ℝ) * h)))

/-- Unfolding identity for `univariateOp`. -/
theorem univariateOp_def (m : ℝ) (ξ : ℝ → ℝ) (a b : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    univariateOp m ξ a b n f x =
      ∑ k ∈ Finset.range (n + 1),
        f (a + (k : ℝ) * ((b - a) / (n : ℝ))) *
          psiKernel m ξ
            ((2 * m / ((b - a) / (n : ℝ))) *
              (x - (a + (k : ℝ) * ((b - a) / (n : ℝ))))) := by
  rfl

private theorem univariateOp_arg_eq {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n) (m x : ℝ)
    (k : ℕ) :
    let h := (b - a) / (n : ℝ)
    (2 * m / h) * (x - (a + (k : ℝ) * h)) = 2 * m * ((x - a) / h - (k : ℝ)) := by
  intro h
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hh : h ≠ 0 := div_ne_zero (sub_ne_zero_of_ne hab.ne') hn0
  field_simp [hh]
  ring

private theorem div_step_mem_Icc {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Icc a b) :
    (x - a) / ((b - a) / (n : ℝ)) ∈ Icc (0 : ℝ) (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh_pos : 0 < (b - a) / (n : ℝ) := div_pos (sub_pos.mpr hab) hn_pos
  refine ⟨div_nonneg (sub_nonneg.mpr hx.1) hh_pos.le, ?_⟩
  rw [div_le_iff₀ hh_pos]
  have hnh : (n : ℝ) * ((b - a) / (n : ℝ)) = b - a := mul_div_cancel₀ _ hn_pos.ne'
  linarith [hx.2]

/-- Constant-one reproduction: `𝒮_{n,ξ}(1, x) = 1` for all `x ∈ [a, b]` when `a < b` and
`1 ≤ n`. -/
theorem univariateOp_const_one {m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) {a b : ℝ}
    (hab : a < b) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Icc a b) :
    univariateOp m ξ a b n (fun _ ↦ 1) x = 1 := by
  unfold univariateOp
  simp only [one_mul, univariateOp_arg_eq hab hn m x]
  exact sum_psiKernel_sub_natCast hξ hn (div_step_mem_Icc hab hn hx)

/-- Left-endpoint interpolation: `𝒮_{n,ξ}(f, a) = f(a)` when `a < b` and `1 ≤ n`. -/
theorem univariateOp_left {m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) {a b : ℝ}
    (hab : a < b) {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) :
    univariateOp m ξ a b n f a = f a := by
  unfold univariateOp
  simp only [univariateOp_arg_eq hab hn m a, sub_self, zero_div, zero_sub]
  rw [Finset.sum_eq_single 0]
  · simp [psiKernel_zero hξ]
  · intro k _ hk0
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk0)
    have hz : psiKernel m ξ (2 * m * -(k : ℝ)) = 0 :=
      psiKernel_eq_zero_of_le_neg_two_mul hξ (by nlinarith [hξ.pos])
    rw [hz, mul_zero]
  · simp

/-- Right-endpoint interpolation: `𝒮_{n,ξ}(f, b) = f(b)` when `a < b` and `1 ≤ n`. -/
theorem univariateOp_right {m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) {a b : ℝ}
    (hab : a < b) {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) :
    univariateOp m ξ a b n f b = f b := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : (b - a) / ((b - a) / (n : ℝ)) = (n : ℝ) :=
    div_div_cancel₀ (sub_ne_zero_of_ne hab.ne')
  unfold univariateOp
  simp only [univariateOp_arg_eq hab hn m b, hdiv]
  rw [Finset.sum_eq_single n]
  · have hnode : a + (n : ℝ) * ((b - a) / (n : ℝ)) = b := by
      rw [mul_div_cancel₀ _ hn0]
      ring
    simp [hnode, psiKernel_zero hξ]
  · intro k hk hkn
    have hlt : k < n := by
      rw [Finset.mem_range] at hk
      omega
    have h1 : (1 : ℝ) ≤ (n : ℝ) - (k : ℝ) := by
      have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
      linarith
    have hz : psiKernel m ξ (2 * m * ((n : ℝ) - (k : ℝ))) = 0 :=
      psiKernel_eq_zero_of_two_mul_le hξ (by nlinarith [hξ.pos])
    rw [hz, mul_zero]
  · simp

/-- Modulus of continuity `ω(f, δ) = sup { |f x - f y| : x, y ∈ [a, b], |x - y| ≤ δ }` of a
function `f` on `[a, b]`. -/
noncomputable def modulusOfContinuity (a b : ℝ) (f : ℝ → ℝ) (δ : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ Icc a b, ∃ y ∈ Icc a b, |x - y| ≤ δ ∧ r = |f x - f y|}

/-- Unfolding identity for `modulusOfContinuity`. -/
theorem modulusOfContinuity_def (a b : ℝ) (f : ℝ → ℝ) (δ : ℝ) :
    modulusOfContinuity a b f δ =
      sSup {r : ℝ | ∃ x ∈ Icc a b, ∃ y ∈ Icc a b, |x - y| ≤ δ ∧ r = |f x - f y|} := by
  rfl

/-- For `f` continuous on `[a, b]`, the defining set of `modulusOfContinuity a b f δ` is bounded
above. -/
theorem bddAbove_modulusOfContinuity_set {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (δ : ℝ) :
    BddAbove {r : ℝ | ∃ x ∈ Icc a b, ∃ y ∈ Icc a b, |x - y| ≤ δ ∧ r = |f x - f y|} := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hf.abs).bddAbove
  refine ⟨2 * C, ?_⟩
  rintro r ⟨x, hx, y, hy, _, rfl⟩
  have hxC : |f x| ≤ C := hC ⟨x, hx, rfl⟩
  have hyC : |f y| ≤ C := hC ⟨y, hy, rfl⟩
  have htri : |f x - f y| ≤ |f x| + |f y| := abs_sub (f x) (f y)
  linarith

private theorem zero_mem_modulusOfContinuity_set {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    (0 : ℝ) ∈ {r : ℝ | ∃ x ∈ Icc a b, ∃ y ∈ Icc a b, |x - y| ≤ δ ∧ r = |f x - f y|} :=
  ⟨a, left_mem_Icc.mpr hab, a, left_mem_Icc.mpr hab, by simpa using hδ, by simp⟩

/-- Nonnegativity of `modulusOfContinuity a b f δ` for `a ≤ b` and `0 ≤ δ`. -/
theorem modulusOfContinuity_nonneg {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ modulusOfContinuity a b f δ := by
  by_cases hb : BddAbove {r : ℝ | ∃ x ∈ Icc a b, ∃ y ∈ Icc a b, |x - y| ≤ δ ∧ r = |f x - f y|}
  · exact le_csSup hb (zero_mem_modulusOfContinuity_set hab f hδ)
  · rw [modulusOfContinuity, Real.sSup_of_not_bddAbove hb]

/-- Pointwise difference bound `|f x - f y| ≤ modulusOfContinuity a b f δ` for `x, y ∈ [a, b]` with
`|x - y| ≤ δ` when `f` is continuous on `[a, b]`. -/
theorem abs_sub_le_modulusOfContinuity {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    {x y δ : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : |x - y| ≤ δ) :
    |f x - f y| ≤ modulusOfContinuity a b f δ :=
  le_csSup (bddAbove_modulusOfContinuity_set hf δ) ⟨x, hx, y, hy, hxy, rfl⟩

/-- Monotonicity of `modulusOfContinuity a b f δ` in `δ ≥ 0` on a nonempty interval `[a, b]`. -/
theorem modulusOfContinuity_mono {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ ≤ δ₂) :
    modulusOfContinuity a b f δ₁ ≤ modulusOfContinuity a b f δ₂ := by
  refine csSup_le_csSup (bddAbove_modulusOfContinuity_set hf δ₂)
    ⟨0, zero_mem_modulusOfContinuity_set hab f hδ₁⟩ ?_
  rintro r ⟨x, hx, y, hy, hxy, hr⟩
  exact ⟨x, hx, y, hy, hxy.trans hδ, hr⟩

/-- Equivalence between the two-point definition and the increment-shift formulation of the modulus
of continuity on `[a, b]`. -/
theorem modulusOfContinuity_eq_shift (a b : ℝ) (f : ℝ → ℝ) (δ : ℝ) :
    modulusOfContinuity a b f δ =
      sSup {r : ℝ | ∃ x ∈ Icc a b, ∃ h : ℝ, x + h ∈ Icc a b ∧ |h| ≤ δ ∧ r = |f (x + h) - f x|} := by
  unfold modulusOfContinuity
  congr 1
  ext r
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    refine ⟨y, hy, x - y, ?_, hxy, ?_⟩
    · simpa using hx
    · ring_nf
  · rintro ⟨x, hx, h, hxh, hh, rfl⟩
    refine ⟨x + h, hxh, x, hx, ?_, rfl⟩
    simpa using hh

/-- Quantitative approximation bound for the univariate neural network operator:
`|𝒮_{n,ξ}(f, x) - f(x)| ≤ ω(f, (b - a) / n)` for all `x ∈ [a, b]`. -/
theorem abs_univariateOp_sub_le {m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ) {a b : ℝ}
    (hab : a < b) {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) {x : ℝ}
    (hx : x ∈ Icc a b) :
    |univariateOp m ξ a b n f x - f x| ≤ modulusOfContinuity a b f ((b - a) / (n : ℝ)) := by
  let h : ℝ := (b - a) / (n : ℝ)
  let u : ℝ := (x - a) / h
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) hn_pos
  have hu : u ∈ Icc (0 : ℝ) (n : ℝ) := div_step_mem_Icc hab hn hx
  have hM0 : 0 ≤ modulusOfContinuity a b f h :=
    modulusOfContinuity_nonneg hab.le f hh_pos.le
  unfold univariateOp
  simp only [univariateOp_arg_eq hab hn m x]
  refine abs_sum_mul_psiKernel_sub_le hξ hn hu (fun k ↦ f (a + (k : ℝ) * h)) (f x) hM0 ?_
  intro k hkn huk
  have hnh : (n : ℝ) * h = b - a := mul_div_cancel₀ _ hn_pos.ne'
  have hxk_mem : a + (k : ℝ) * h ∈ Icc a b := by
    have hk_le : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
    have hkh_nonneg : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh_pos.le
    have hkh_le : (k : ℝ) * h ≤ b - a :=
      (mul_le_mul_of_nonneg_right hk_le hh_pos.le).trans_eq hnh
    exact ⟨by linarith, by linarith⟩
  have hdist : |(a + (k : ℝ) * h) - x| ≤ h := by
    have heq : (a + (k : ℝ) * h) - x = -(h * (u - (k : ℝ))) := by
      have huh : h * u = x - a := mul_div_cancel₀ _ hh_pos.ne'
      calc
        (a + (k : ℝ) * h) - x = (k : ℝ) * h - (x - a) := by ring
        _ = (k : ℝ) * h - h * u := by rw [huh]
        _ = -(h * (u - (k : ℝ))) := by ring
    rw [heq, abs_neg, abs_mul, abs_of_pos hh_pos]
    exact mul_le_of_le_one_right hh_pos.le huk
  exact abs_sub_le_modulusOfContinuity hf hxk_mem hx hdist

/-- Uniform-norm approximation bound for the univariate neural network operator on `[a, b]`. -/
theorem supNormOn_univariateOp_sub_le {m : ℝ} {ξ : ℝ → ℝ} (hξ : InActivationClass m ξ)
    {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    supNormOn (Icc a b) (fun x ↦ univariateOp m ξ a b n f x - f x) ≤
      modulusOfContinuity a b f ((b - a) / (n : ℝ)) :=
  supNormOn_le (nonempty_Icc.mpr hab.le) fun _ hx ↦ abs_univariateOp_sub_le hξ hab hn hf hx

/-! ### Concrete ramp activations and associated kernels -/

/-- Yu's smooth quintic ramp activation `ρ_R` on `ℝ`, transitioning from `0` to `1` on
`[-1/2, 1/2]`. -/
noncomputable def rhoR (x : ℝ) : ℝ :=
  if x ≤ -(1 / 2) then 0
  else if x ≤ 1 / 2 then
    10 * (x + 1 / 2) ^ 3 - 15 * (x + 1 / 2) ^ 4 + 6 * (x + 1 / 2) ^ 5
  else 1

/-- Symmetric difference kernel `φ_R(x) = ρ_R(x + 1/2) - ρ_R(x - 1/2)` associated with `rhoR`. -/
noncomputable def phiR (x : ℝ) : ℝ :=
  psiKernel (1 / 2) rhoR x

/-- Unfolding identity for `phiR`. -/
theorem phiR_def (x : ℝ) : phiR x = psiKernel (1 / 2) rhoR x := by rfl

private theorem rhoR_of_le_neg_half {x : ℝ} (hx : x ≤ -(1 / 2)) : rhoR x = 0 := by
  unfold rhoR
  split_ifs with h1
  · rfl
  · exact absurd hx h1

private theorem rhoR_of_half_le {x : ℝ} (hx : 1 / 2 ≤ x) : rhoR x = 1 := by
  unfold rhoR
  split_ifs with h1 h2
  · linarith
  · have hxeq : x = 1 / 2 := le_antisymm h2 hx
    rw [hxeq]
    norm_num
  · rfl

private theorem rhoR_eq_poly_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (-(1 / 2)) (1 / 2)) :
    rhoR x = 10 * (x + 1 / 2) ^ 3 - 15 * (x + 1 / 2) ^ 4 + 6 * (x + 1 / 2) ^ 5 := by
  unfold rhoR
  split_ifs with h1 h2
  · have hxeq : x = -(1 / 2) := le_antisymm h1 hx.1
    rw [hxeq]
    norm_num
  · rfl
  · exact absurd hx.2 h2

/-- Continuity of the smooth quintic ramp activation `rhoR`. -/
theorem continuous_rhoR : Continuous rhoR := by
  unfold rhoR
  refine continuous_if_le continuous_id' continuous_const continuousOn_const ?_ ?_
  · refine (continuous_if_le continuous_id' continuous_const ?_ continuousOn_const ?_).continuousOn
    · fun_prop
    · intro x hx
      rw [hx]
      norm_num
  · intro x hx
    rw [hx]
    norm_num

private theorem rhoR_monoOn_Icc : MonotoneOn rhoR (Icc (-(1 / 2)) (1 / 2)) := by
  intro x hx y hy hxy
  rw [rhoR_eq_poly_of_mem_Icc hx, rhoR_eq_poly_of_mem_Icc hy]
  have ha : 0 ≤ x + 1 / 2 := by linarith [hx.1]
  have hd : 0 ≤ (y + 1 / 2) - (x + 1 / 2) := by linarith
  have hc : 0 ≤ 1 - (y + 1 / 2) := by linarith [hy.2]
  set a : ℝ := x + 1 / 2
  set b : ℝ := y + 1 / 2
  have hdiff :
      (10 * b ^ 3 - 15 * b ^ 4 + 6 * b ^ 5) - (10 * a ^ 3 - 15 * a ^ 4 + 6 * a ^ 5) =
        (b - a) ^ 5 + 5 * a * (b - a) ^ 4 + 10 * a ^ 2 * (b - a) ^ 3 +
          (5 * (b - a) ^ 4 + 20 * a * (b - a) ^ 3 + 30 * a ^ 2 * (b - a) ^ 2) * (1 - b) +
          (10 * (b - a) ^ 3 + 30 * a * (b - a) ^ 2 + 30 * a ^ 2 * (b - a)) * (1 - b) ^ 2 := by
    ring
  have hnonneg :
      0 ≤ (10 * b ^ 3 - 15 * b ^ 4 + 6 * b ^ 5) - (10 * a ^ 3 - 15 * a ^ 4 + 6 * a ^ 5) := by
    rw [hdiff]
    positivity
  linarith

/-- The smooth quintic ramp `rhoR` belongs to the activation class `𝒜(1/2)`. -/
theorem rhoR_inActivationClass : InActivationClass (1 / 2) rhoR := by
  refine inActivationClass_of_monotone (by norm_num) ?_ (fun _ hx ↦ rhoR_of_half_le hx)
    (fun _ hx ↦ rhoR_of_le_neg_half hx)
  intro x y hxy
  rcases le_total x (-(1 / 2)) with hx_lo | hx_lo
  · rw [rhoR_of_le_neg_half hx_lo]
    rcases le_total y (-(1 / 2)) with hy_lo | hy_lo
    · rw [rhoR_of_le_neg_half hy_lo]
    · rcases le_total y (1 / 2) with hy_hi | hy_hi
      · calc
          (0 : ℝ) = rhoR (-(1 / 2)) := (rhoR_of_le_neg_half le_rfl).symm
          _ ≤ rhoR y := rhoR_monoOn_Icc ⟨le_rfl, by norm_num⟩ ⟨hy_lo, hy_hi⟩ hy_lo
      · rw [rhoR_of_half_le hy_hi]
        norm_num
  · rcases le_total (1 / 2) y with hy_hi | hy_hi
    · rw [rhoR_of_half_le hy_hi]
      rcases le_total (1 / 2) x with hx_hi | hx_hi
      · rw [rhoR_of_half_le hx_hi]
      · calc
          rhoR x ≤ rhoR (1 / 2) := rhoR_monoOn_Icc ⟨hx_lo, hx_hi⟩ ⟨by norm_num, le_rfl⟩ hx_hi
          _ = 1 := rhoR_of_half_le le_rfl
    · exact rhoR_monoOn_Icc ⟨hx_lo, hxy.trans hy_hi⟩ ⟨hx_lo.trans hxy, hy_hi⟩ hxy

/-- Piecewise polynomial representation of the kernel `phiR` on `(-∞, -1]`, `[-1, 0]`, `[0, 1]`,
and `[1, ∞)`. -/
theorem phiR_eq_piecewise (x : ℝ) :
    (x ≤ -1 → phiR x = 0) ∧
    (x ∈ Icc (-1) 0 → phiR x = 10 * (x + 1) ^ 3 - 15 * (x + 1) ^ 4 + 6 * (x + 1) ^ 5) ∧
    (x ∈ Icc 0 1 → phiR x = 1 - (10 * x ^ 3 - 15 * x ^ 4 + 6 * x ^ 5)) ∧
    (1 ≤ x → phiR x = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hx
    exact psiKernel_eq_zero_of_le_neg_two_mul rhoR_inActivationClass (by linarith)
  · intro hx
    unfold phiR psiKernel
    rw [rhoR_eq_poly_of_mem_Icc ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      rhoR_of_le_neg_half (by linarith [hx.2])]
    ring
  · intro hx
    unfold phiR psiKernel
    rw [rhoR_of_half_le (by linarith [hx.1]),
      rhoR_eq_poly_of_mem_Icc ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    ring
  · intro hx
    exact psiKernel_eq_zero_of_two_mul_le rhoR_inActivationClass (by linarith)

/-- Costarelli's piecewise-linear ramp activation `σ_R` on `ℝ`, transitioning linearly from `0`
to `1` on `[-1/2, 1/2]`. -/
noncomputable def sigmaR (x : ℝ) : ℝ :=
  if x ≤ -(1 / 2) then 0
  else if x ≤ 1 / 2 then x + 1 / 2
  else 1

/-- Hat kernel `Ψ_R(x) = σ_R(x + 1/2) - σ_R(x - 1/2)` associated with `sigmaR`. -/
noncomputable def psiR (x : ℝ) : ℝ :=
  psiKernel (1 / 2) sigmaR x

/-- Unfolding identity for `psiR`. -/
theorem psiR_def (x : ℝ) : psiR x = psiKernel (1 / 2) sigmaR x := by rfl

private theorem sigmaR_of_le_neg_half {x : ℝ} (hx : x ≤ -(1 / 2)) : sigmaR x = 0 := by
  unfold sigmaR
  split_ifs with h1
  · rfl
  · exact absurd hx h1

private theorem sigmaR_of_half_le {x : ℝ} (hx : 1 / 2 ≤ x) : sigmaR x = 1 := by
  unfold sigmaR
  split_ifs with h1 h2
  · linarith
  · linarith
  · rfl

private theorem sigmaR_eq_linear_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (-(1 / 2)) (1 / 2)) :
    sigmaR x = x + 1 / 2 := by
  unfold sigmaR
  split_ifs with h1 h2
  · linarith [hx.1]
  · rfl
  · exact absurd hx.2 h2

/-- Continuity of the piecewise-linear ramp activation `sigmaR`. -/
theorem continuous_sigmaR : Continuous sigmaR := by
  unfold sigmaR
  refine continuous_if_le continuous_id' continuous_const continuousOn_const ?_ ?_
  · refine (continuous_if_le continuous_id' continuous_const ?_ continuousOn_const ?_).continuousOn
    · fun_prop
    · intro x hx
      linarith
  · intro x hx
    rw [hx]
    norm_num

/-- Costarelli's ramp `sigmaR` belongs to the activation class `𝒜(1/2)`. -/
theorem sigmaR_inActivationClass : InActivationClass (1 / 2) sigmaR := by
  refine inActivationClass_of_monotone (by norm_num) ?_ (fun _ hx ↦ sigmaR_of_half_le hx)
    (fun _ hx ↦ sigmaR_of_le_neg_half hx)
  intro x y hxy
  unfold sigmaR
  split_ifs <;> linarith

/-- Concrete refutation witness: the hat kernel `psiR` associated with `sigmaR ∈ 𝒜(1/2)` is not
monotone on `ℝ`. -/
theorem not_monotone_psiR : ¬ Monotone psiR :=
  not_monotone_psiKernel sigmaR_inActivationClass

/-- Piecewise linear representation of the hat kernel `psiR` on `(-∞, -1]`, `[-1, 0]`, `[0, 1]`,
and `[1, ∞)`. -/
theorem psiR_eq_piecewise (x : ℝ) :
    (x ≤ -1 → psiR x = 0) ∧
    (x ∈ Icc (-1) 0 → psiR x = x + 1) ∧
    (x ∈ Icc 0 1 → psiR x = 1 - x) ∧
    (1 ≤ x → psiR x = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hx
    exact psiKernel_eq_zero_of_le_neg_two_mul sigmaR_inActivationClass (by linarith)
  · intro hx
    unfold psiR psiKernel
    rw [sigmaR_eq_linear_of_mem_Icc ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      sigmaR_of_le_neg_half (by linarith [hx.2])]
    ring
  · intro hx
    unfold psiR psiKernel
    rw [sigmaR_of_half_le (by linarith [hx.1]),
      sigmaR_eq_linear_of_mem_Icc ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    ring
  · intro hx
    exact psiKernel_eq_zero_of_two_mul_le sigmaR_inActivationClass (by linarith)

/-- Piecewise-linear ramp activation `σ` on `ℝ` transitioning linearly from `0` to `1` on
`[-1, 1]`. -/
noncomputable def sigmaUnit (x : ℝ) : ℝ :=
  if x ≤ -1 then 0
  else if x ≤ 1 then (1 / 2) * x + 1 / 2
  else 1

/-- Symmetric difference kernel `φ(x) = σ(x + 1) - σ(x - 1)` associated with `sigmaUnit`. -/
noncomputable def phiUnit (x : ℝ) : ℝ :=
  psiKernel 1 sigmaUnit x

/-- Unfolding identity for `phiUnit`. -/
theorem phiUnit_def (x : ℝ) : phiUnit x = psiKernel 1 sigmaUnit x := by rfl

private theorem sigmaUnit_of_le_neg_one {x : ℝ} (hx : x ≤ -1) : sigmaUnit x = 0 := by
  unfold sigmaUnit
  split_ifs
  rfl

private theorem sigmaUnit_of_one_le {x : ℝ} (hx : 1 ≤ x) : sigmaUnit x = 1 := by
  unfold sigmaUnit
  split_ifs with h1 h2
  · linarith
  · linarith
  · rfl

private theorem sigmaUnit_eq_linear_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    sigmaUnit x = (1 / 2) * x + 1 / 2 := by
  unfold sigmaUnit
  split_ifs with h1 h2
  · linarith [hx.1]
  · rfl
  · exact absurd hx.2 h2

/-- Continuity of the unit-width ramp activation `sigmaUnit`. -/
theorem continuous_sigmaUnit : Continuous sigmaUnit := by
  unfold sigmaUnit
  refine continuous_if_le continuous_id' continuous_const continuousOn_const ?_ ?_
  · refine (continuous_if_le continuous_id' continuous_const ?_ continuousOn_const ?_).continuousOn
    · fun_prop
    · intro x hx
      linarith
  · intro x hx
    rw [hx]
    norm_num

/-- The unit-width ramp `sigmaUnit` belongs to the activation class `𝒜(1)`. -/
theorem sigmaUnit_inActivationClass : InActivationClass 1 sigmaUnit := by
  refine inActivationClass_of_monotone (by norm_num) ?_ (fun _ hx ↦ sigmaUnit_of_one_le hx)
    (fun _ hx ↦ sigmaUnit_of_le_neg_one hx)
  intro x y hxy
  unfold sigmaUnit
  split_ifs <;> linarith

/-- Evaluation `phiUnit (-1) = 1 / 2`. -/
theorem phiUnit_neg_one : phiUnit (-1) = 1 / 2 := by
  unfold phiUnit psiKernel sigmaUnit
  norm_num

/-- Evaluation `phiUnit 1 = 1 / 2`. -/
theorem phiUnit_one : phiUnit 1 = 1 / 2 := by
  unfold phiUnit psiKernel sigmaUnit
  norm_num

/-- Concrete witness showing that `phiUnit` differs at `x = -1` and `x = 1` from the sign-transposed
linear expressions `-(1 / 2) * x + 1` on `[-2, 0]` and `(1 / 2) * x + 1` on `[0, 2]`. -/
theorem phiUnit_ne_swapped_formula :
    phiUnit (-1) ≠ -(1 / 2) * (-1 : ℝ) + 1 ∧ phiUnit 1 ≠ (1 / 2) * (1 : ℝ) + 1 := by
  rw [phiUnit_neg_one, phiUnit_one]
  constructor <;> norm_num

/-- Piecewise linear representation of `phiUnit` on `(-∞, -2]`, `[-2, 0]`, `[0, 2]`, and
`[2, ∞)`. -/
theorem phiUnit_eq_piecewise (x : ℝ) :
    (x ≤ -2 → phiUnit x = 0) ∧
    (x ∈ Icc (-2) 0 → phiUnit x = (1 / 2) * x + 1) ∧
    (x ∈ Icc 0 2 → phiUnit x = -(1 / 2) * x + 1) ∧
    (2 ≤ x → phiUnit x = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hx
    exact psiKernel_eq_zero_of_le_neg_two_mul sigmaUnit_inActivationClass (by linarith)
  · intro hx
    unfold phiUnit psiKernel
    rw [sigmaUnit_eq_linear_of_mem_Icc ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      sigmaUnit_of_le_neg_one (by linarith [hx.2])]
    ring
  · intro hx
    unfold phiUnit psiKernel
    rw [sigmaUnit_of_one_le (by linarith [hx.1]),
      sigmaUnit_eq_linear_of_mem_Icc ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    ring
  · intro hx
    exact psiKernel_eq_zero_of_two_mul_le sigmaUnit_inActivationClass (by linarith)

end Papers.arxiv_2410_02793
