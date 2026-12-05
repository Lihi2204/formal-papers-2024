module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Boufelja Y., Anthony Quinn, Robert
   Shorten, "Randomized Transport Plans via Hierarchical Fully Probabilistic Design",
   arXiv:2408.02701 (v1), https://arxiv.org/abs/2408.02701. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Parametric Simplex Hyperprior, Marginals, and Full Conditionals

Finite-dimensional parametric specialization of Hierarchical Fully Probabilistic Design for
Optimal Transport (`arXiv:2408.02701v1`) on `openStdSimplex` and `openCornerSimplex`, verified
under standard Lean axioms.

## Main declarations
* `openStdSimplex`, `openCornerSimplex`, `scaledOpenCornerSimplex`, `rowMarginal`, `colMarginal`,
  `parametricGibbsIdeal`, `conjugateParametricIdeal`, `parametricHyperpriorKernel`,
  `literalParametricHyperpriorKernel`.
* `cornerToSimplex`, `cornerToPlan`, `simplexNormalizedDensity`, `parametricSimplexKernel`,
  `parametricSimplexDensity`, `blockMarginalDensity`, `univariateMarginalDensity`,
  `fullConditionalDensity`, `parametricHyperprior2x2`.

## Source correspondence
Read against `main.tex` (`arXiv:2408.02701v1`):
* Lines 204, 629–652:
  `openStdSimplex`, `openCornerSimplex`, `parametricGibbsIdeal`, `conjugateParametricIdeal`,
  `parametricHyperpriorKernel_eq_gibbs_boltzmann`, `parametricHyperpriorKernel_eq_double_prod`,
  `literalParametricHyperpriorKernel_eq_scaled`, `parametricHyperprior_parameter_count`,
  `parametricHyperprior_dof_excess_over_dirichlet`.
* Lines 654–685:
  `cornerToSimplex_bijOn`, `parametricSimplexKernel_setIntegral_pos`,
  `fin_append_mem_openCornerSimplex_iff`, `blockMarginalDensity_eq_setIntegral_of_mem`,
  `univariateMarginalDensity_eq_setIntegral_of_mem`, `integral_fullConditionalDensity_eq_one`.
* Lines 686–710: `parametricHyperprior2x2`,
  `parametricHyperpriorKernel_two_by_two_eq`, `blockMarginalDensity_two_by_two_eq_intervalIntegral`.

## Formalization Notes
* Placing row and column factors inside `∏_{i=1}^m ∏_{j=1}^n` in `\label{eq:parametric_hyperprior}`
  inflates `λ_{I,1} + λ_1^o` by `n` and `λ_{I,2} + λ_2^o` by `m`
  (`literalParametricHyperpriorKernel_eq_scaled`); separating the products or using inner exponents
  `π_{i,j}` (`parametricHyperpriorKernel_eq_double_prod`) matches `\label{eq:hyperprior}`.
-/

public section
noncomputable section

namespace Papers.arxiv_2408_02701

open MeasureTheory InformationTheory Set Convexity
open scoped ENNReal

/-! ### 1. Open probability simplex, reduced corner simplex, marginals, and Gibbs ideal -/

/-- Open probability simplex of strictly positive weight vectors of `Convexity.StdSimplex ℝ ι`. -/
def openStdSimplex (ι : Type*) : Set (ι → ℝ) :=
  { p ∈ Set.range (fun s : StdSimplex ℝ ι ↦ ⇑s.weights) | ∀ i, 0 < p i }
theorem openStdSimplex_def (ι : Type*) : openStdSimplex ι =
    { p ∈ Set.range (fun s : StdSimplex ℝ ι ↦ ⇑s.weights) | ∀ i, 0 < p i } := by rfl
@[simp] theorem mem_openStdSimplex_iff {ι : Type*} [Fintype ι] {p : ι → ℝ} :
    p ∈ openStdSimplex ι ↔ (∀ i, 0 < p i) ∧ ∑ i, p i = 1 := by
  rw [openStdSimplex_def, mem_ofPred_eq, StdSimplex.mem_range_toFun_comp_weights_iff]
  exact ⟨fun ⟨⟨_, hs⟩, hp⟩ ↦ ⟨hp, hs⟩, fun ⟨hp, hs⟩ ↦ ⟨⟨fun i ↦ (hp i).le, hs⟩, hp⟩⟩

/-- Scaled `r`-dimensional open corner simplex `{ v : Fin r → ℝ | (∀ j, 0 < v j) ∧ ∑ v < s }`. -/
def scaledOpenCornerSimplex (r : ℕ) (s : ℝ) : Set (Fin r → ℝ) :=
  { v | (∀ j, 0 < v j) ∧ ∑ j, v j < s }
theorem scaledOpenCornerSimplex_def (r : ℕ) (s : ℝ) :
    scaledOpenCornerSimplex r s = { v | (∀ j, 0 < v j) ∧ ∑ j, v j < s } := by rfl
@[simp] theorem mem_scaledOpenCornerSimplex_iff {r : ℕ} {s : ℝ} {v : Fin r → ℝ} :
    v ∈ scaledOpenCornerSimplex r s ↔ (∀ j, 0 < v j) ∧ ∑ j, v j < s := by rfl

theorem isOpen_scaledOpenCornerSimplex (r : ℕ) (s : ℝ) :
    IsOpen (scaledOpenCornerSimplex r s) := by
  suffices scaledOpenCornerSimplex r s =
      (⋂ j, { v : Fin r → ℝ | 0 < v j }) ∩ { v | ∑ j, v j < s } from this ▸
    (isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (continuous_apply j)).inter
      (isOpen_lt (by fun_prop) continuous_const)
  ext v; simp [scaledOpenCornerSimplex_def]

theorem measurableSet_scaledOpenCornerSimplex (r : ℕ) (s : ℝ) :
    MeasurableSet (scaledOpenCornerSimplex r s) :=
  (isOpen_scaledOpenCornerSimplex r s).measurableSet

/-- Reduced `q`-dimensional open corner simplex `{ u : Fin q → ℝ | (∀ r, 0 < u r) ∧ ∑ u < 1 }`. -/
def openCornerSimplex (q : ℕ) : Set (Fin q → ℝ) := { u | (∀ r, 0 < u r) ∧ ∑ r, u r < 1 }
theorem openCornerSimplex_def (q : ℕ) :
    openCornerSimplex q = { u | (∀ r, 0 < u r) ∧ ∑ r, u r < 1 } := by rfl
@[simp] theorem mem_openCornerSimplex_iff {q : ℕ} {u : Fin q → ℝ} :
    u ∈ openCornerSimplex q ↔ (∀ r, 0 < u r) ∧ ∑ r, u r < 1 := by rfl

/-- `openCornerSimplex q` is open, convex, nonempty, and has positive finite Lebesgue volume. -/
theorem isOpen_openCornerSimplex (q : ℕ) : IsOpen (openCornerSimplex q) :=
  isOpen_scaledOpenCornerSimplex q 1
theorem measurableSet_openCornerSimplex (q : ℕ) : MeasurableSet (openCornerSimplex q) :=
  (isOpen_openCornerSimplex q).measurableSet

theorem convex_openCornerSimplex (q : ℕ) : Convex ℝ (openCornerSimplex q) := by
  intro u hu v hv a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab; subst hab; simpa using hv
  · rw [mem_openCornerSimplex_iff] at hu hv ⊢
    refine ⟨fun r ↦ add_pos_of_pos_of_nonneg (mul_pos ha' (hu.1 r))
      (mul_nonneg hb (hv.1 r).le), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith [mul_lt_mul_of_pos_left hu.2 ha', mul_le_mul_of_nonneg_left hv.2.le hb]

theorem nonempty_openCornerSimplex (q : ℕ) : (openCornerSimplex q).Nonempty := by
  have hd : (0 : ℝ) < (q : ℝ) + 2 := by positivity
  refine ⟨fun _ ↦ 1 / ((q : ℝ) + 2), fun _ ↦ div_pos one_pos hd, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_one_div, div_lt_one hd]; linarith

theorem volume_openCornerSimplex_pos (q : ℕ) : 0 < volume (openCornerSimplex q) :=
  (isOpen_openCornerSimplex q).measure_pos volume (nonempty_openCornerSimplex q)
theorem volume_openCornerSimplex_lt_top (q : ℕ) : volume (openCornerSimplex q) < ∞ :=
  (measure_mono (s := openCornerSimplex q) (t := Set.Icc (0 : Fin q → ℝ) 1) fun _ hu ↦
    ⟨fun r ↦ (hu.1 r).le, fun r ↦ (Finset.single_le_sum (fun s _ ↦ (hu.1 s).le)
      (Finset.mem_univ r)).trans hu.2.le⟩).trans_lt (by simp [Real.volume_Icc_pi])

/-- Source (row) marginal `μ_i = ∑_j π_{i,j}` of a discrete transport matrix `π`. -/
def rowMarginal {m n : ℕ} (π : Fin m × Fin n → ℝ) (i : Fin m) : ℝ := ∑ j : Fin n, π (i, j)
theorem rowMarginal_def {m n : ℕ} (π : Fin m × Fin n → ℝ) :
    rowMarginal π = fun i ↦ ∑ j : Fin n, π (i, j) := by rfl
@[simp] theorem rowMarginal_apply {m n : ℕ} (π : Fin m × Fin n → ℝ) (i : Fin m) :
    rowMarginal π i = ∑ j : Fin n, π (i, j) := by rfl

/-- Target (column) marginal `ν_j = ∑_i π_{i,j}` of a discrete transport matrix `π`. -/
def colMarginal {m n : ℕ} (π : Fin m × Fin n → ℝ) (j : Fin n) : ℝ := ∑ i : Fin m, π (i, j)
theorem colMarginal_def {m n : ℕ} (π : Fin m × Fin n → ℝ) :
    colMarginal π = fun j ↦ ∑ i : Fin m, π (i, j) := by rfl
@[simp] theorem colMarginal_apply {m n : ℕ} (π : Fin m × Fin n → ℝ) (j : Fin n) :
    colMarginal π j = ∑ i : Fin m, π (i, j) := by rfl

/-- Row and column marginalization preserve membership in `openStdSimplex`. -/
theorem rowMarginal_mem_openStdSimplex {m n : ℕ} [NeZero n] {π : Fin m × Fin n → ℝ}
    (hπ : π ∈ openStdSimplex (Fin m × Fin n)) : rowMarginal π ∈ openStdSimplex (Fin m) := by
  rw [mem_openStdSimplex_iff] at hπ ⊢
  exact ⟨fun i ↦ Finset.sum_pos (fun j _ ↦ hπ.1 (i, j)) Finset.univ_nonempty,
    (Fintype.sum_prod_type π).symm.trans hπ.2⟩

theorem colMarginal_mem_openStdSimplex {m n : ℕ} [NeZero m] {π : Fin m × Fin n → ℝ}
    (hπ : π ∈ openStdSimplex (Fin m × Fin n)) : colMarginal π ∈ openStdSimplex (Fin n) := by
  rw [mem_openStdSimplex_iff] at hπ ⊢
  refine ⟨fun j ↦ Finset.sum_pos (fun i _ ↦ hπ.1 (i, j)) Finset.univ_nonempty, ?_⟩
  simp only [colMarginal_apply]; rw [Finset.sum_comm]
  exact (Fintype.sum_prod_type π).symm.trans hπ.2

/-- Normalized Gibbs base-level ideal probability mass function on `Fin m × Fin n`. -/
def parametricGibbsIdeal {m n : ℕ} (C : Fin m × Fin n → ℝ) (ε : ℝ) (p : Fin m × Fin n) : ℝ :=
  Real.exp (-C p / ε) / ∑ q : Fin m × Fin n, Real.exp (-C q / ε)
theorem parametricGibbsIdeal_def {m n : ℕ} (C : Fin m × Fin n → ℝ) (ε : ℝ)
    (p : Fin m × Fin n) : parametricGibbsIdeal C ε p =
      Real.exp (-C p / ε) / ∑ q : Fin m × Fin n, Real.exp (-C q / ε) := by rfl

theorem parametricGibbsIdeal_mem_openStdSimplex {m n : ℕ} [NeZero m] [NeZero n]
    (C : Fin m × Fin n → ℝ) (ε : ℝ) :
    parametricGibbsIdeal C ε ∈ openStdSimplex (Fin m × Fin n) := by
  have hZ : 0 < ∑ q : Fin m × Fin n, Real.exp (-C q / ε) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  refine mem_openStdSimplex_iff.mpr ⟨fun _ ↦ div_pos (Real.exp_pos _) hZ, ?_⟩
  simp_rw [parametricGibbsIdeal_def, ← Finset.sum_div]; exact div_self hZ.ne'

theorem parametricGibbsIdeal_le_iff_of_pos {m n : ℕ} [NeZero m] [NeZero n]
    (C : Fin m × Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) (p q : Fin m × Fin n) :
    parametricGibbsIdeal C ε p ≤ parametricGibbsIdeal C ε q ↔ C q ≤ C p := by
  have hZ : 0 < ∑ r : Fin m × Fin n, Real.exp (-C r / ε) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  rw [parametricGibbsIdeal_def, parametricGibbsIdeal_def, div_le_div_iff_of_pos_right hZ,
    Real.exp_le_exp, div_le_div_iff_of_pos_right hε, neg_le_neg_iff]

/-! ### 2. Conjugate ideal, repaired parametric hyperprior kernel, and DOF identities -/

private theorem neZero_of_mem_openStdSimplex {k : ℕ} {p : Fin k → ℝ}
    (hp : p ∈ openStdSimplex (Fin k)) : NeZero k :=
  ⟨fun h ↦ by subst h; have hs := (mem_openStdSimplex_iff.mp hp).2; simp at hs⟩
private theorem prod_rpow_ratio_eq_exp_neg_mul_discreteKLDiv {ι : Type*} [Fintype ι]
    {p q : ι → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (a : ℝ) :
    (∏ i : ι, (p i / q i) ^ (-a * p i)) = Real.exp (-a * discreteKLDiv p q) := by
  have ht : ∀ i : ι, (p i / q i) ^ (-a * p i) = Real.exp (-a * (p i * Real.log (p i / q i))) :=
    fun i ↦ by rw [Real.rpow_def_of_pos (div_pos (hp i) (hq i))]; congr 1; ring
  simp_rw [ht, ← Real.exp_sum, ← Finset.mul_sum, discreteKLDiv_eq_sum]
private theorem prod_rpow_of_pos {ι : Type*} [Fintype ι] {r : ℝ} (hr : 0 < r) (f : ι → ℝ) :
    (∏ i : ι, r ^ f i) = r ^ (∑ i : ι, f i) := by
  simp_rw [Real.rpow_def_of_pos hr, ← Real.exp_sum, ← Finset.mul_sum]
private theorem discreteKLDiv_nonneg_of_mem_openStdSimplex {ι : Type*} [Fintype ι]
    {p q : ι → ℝ} (hp : p ∈ openStdSimplex ι) (hq : q ∈ openStdSimplex ι) :
    0 ≤ discreteKLDiv p q := by
  rw [mem_openStdSimplex_iff] at hp hq
  exact discreteKLDiv_nonneg (fun i ↦ (hp.1 i).le) (fun i ↦ (hq.1 i).le) hp.2 hq.2
    fun i hqi ↦ absurd hqi (hq.1 i).ne'

/-- Conjugate hierarchical ideal kernel on transport plans `π : Fin m × Fin n → ℝ`. -/
def conjugateParametricIdeal {m n : ℕ} (μ₀ : Fin m → ℝ) (ν₀ : Fin n → ℝ)
    (lamI₁ lamI₂ : ℝ) (π : Fin m × Fin n → ℝ) : ℝ :=
  (∏ i : Fin m, (rowMarginal π i / μ₀ i) ^ (-lamI₁ * rowMarginal π i)) *
    (∏ j : Fin n, (colMarginal π j / ν₀ j) ^ (-lamI₂ * colMarginal π j))
theorem conjugateParametricIdeal_def {m n : ℕ} (μ₀ : Fin m → ℝ) (ν₀ : Fin n → ℝ)
    (lamI₁ lamI₂ : ℝ) (π : Fin m × Fin n → ℝ) : conjugateParametricIdeal μ₀ ν₀ lamI₁ lamI₂ π =
      (∏ i : Fin m, (rowMarginal π i / μ₀ i) ^ (-lamI₁ * rowMarginal π i)) *
        (∏ j : Fin n, (colMarginal π j / ν₀ j) ^ (-lamI₂ * colMarginal π j)) := by rfl

/-- Repaired unnormalized parametric HFPD-OT hyperprior kernel separating row, column, and joint
products. -/
def parametricHyperpriorKernel {m n : ℕ} (μ₀ : Fin m → ℝ) (ν₀ : Fin n → ℝ)
    (π_I : Fin m × Fin n → ℝ) (lam₁ lam₂ lamI₁ lamI₂ : ℝ) (π : Fin m × Fin n → ℝ) : ℝ :=
  (∏ i : Fin m, (rowMarginal π i / μ₀ i) ^ (-(lamI₁ + lam₁) * rowMarginal π i)) *
    (∏ j : Fin n, (colMarginal π j / ν₀ j) ^ (-(lamI₂ + lam₂) * colMarginal π j)) *
    (∏ i : Fin m, ∏ j : Fin n, (π (i, j) / π_I (i, j)) ^ (-π (i, j)))
theorem parametricHyperpriorKernel_def {m n : ℕ} (μ₀ : Fin m → ℝ) (ν₀ : Fin n → ℝ)
    (π_I : Fin m × Fin n → ℝ) (lam₁ lam₂ lamI₁ lamI₂ : ℝ) (π : Fin m × Fin n → ℝ) :
    parametricHyperpriorKernel μ₀ ν₀ π_I lam₁ lam₂ lamI₁ lamI₂ π =
      (∏ i : Fin m, (rowMarginal π i / μ₀ i) ^ (-(lamI₁ + lam₁) * rowMarginal π i)) *
        (∏ j : Fin n, (colMarginal π j / ν₀ j) ^ (-(lamI₂ + lam₂) * colMarginal π j)) *
        (∏ i : Fin m, ∏ j : Fin n, (π (i, j) / π_I (i, j)) ^ (-π (i, j))) := by rfl

/-- Literal nested double-product formula carrying marginal exponents inside `∏_i ∏_j`. -/
def literalParametricHyperpriorKernel {m n : ℕ} (μ₀ : Fin m → ℝ) (ν₀ : Fin n → ℝ)
    (π_I : Fin m × Fin n → ℝ) (lam₁ lam₂ lamI₁ lamI₂ : ℝ) (π : Fin m × Fin n → ℝ) : ℝ :=
  ∏ i : Fin m, ∏ j : Fin n,
    (rowMarginal π i / μ₀ i) ^ (-(lamI₁ + lam₁) * rowMarginal π i) *
      (colMarginal π j / ν₀ j) ^ (-(lamI₂ + lam₂) * colMarginal π j) *
      (π (i, j) / π_I (i, j)) ^ (-π (i, j))
theorem literalParametricHyperpriorKernel_def {m n : ℕ} (μ₀ : Fin m → ℝ) (ν₀ : Fin n → ℝ)
    (π_I : Fin m × Fin n → ℝ) (lam₁ lam₂ lamI₁ lamI₂ : ℝ) (π : Fin m × Fin n → ℝ) :
    literalParametricHyperpriorKernel μ₀ ν₀ π_I lam₁ lam₂ lamI₁ lamI₂ π =
      ∏ i : Fin m, ∏ j : Fin n,
        (rowMarginal π i / μ₀ i) ^ (-(lamI₁ + lam₁) * rowMarginal π i) *
          (colMarginal π j / ν₀ j) ^ (-(lamI₂ + lam₂) * colMarginal π j) *
          (π (i, j) / π_I (i, j)) ^ (-π (i, j)) := by rfl

section ParametricIdentities
variable {m n : ℕ} {μ₀ : Fin m → ℝ} {ν₀ : Fin n → ℝ} {π_I π : Fin m × Fin n → ℝ}

/-- `conjugateParametricIdeal` equals `exp(-lamI₁ * D_KL(μ ‖ μ₀) - lamI₂ * D_KL(ν ‖ ν₀))`. -/
theorem conjugateParametricIdeal_eq_exp_neg_discreteKLDiv
    (hμ₀ : μ₀ ∈ openStdSimplex (Fin m)) (hν₀ : ν₀ ∈ openStdSimplex (Fin n))
    (hπ : π ∈ openStdSimplex (Fin m × Fin n)) (lamI₁ lamI₂ : ℝ) :
    conjugateParametricIdeal μ₀ ν₀ lamI₁ lamI₂ π = Real.exp
      (-lamI₁ * discreteKLDiv (rowMarginal π) μ₀ - lamI₂ * discreteKLDiv (colMarginal π) ν₀) := by
  have := neZero_of_mem_openStdSimplex hμ₀; have := neZero_of_mem_openStdSimplex hν₀
  rw [conjugateParametricIdeal_def,
    prod_rpow_ratio_eq_exp_neg_mul_discreteKLDiv
      (mem_openStdSimplex_iff.mp (rowMarginal_mem_openStdSimplex hπ)).1
      (mem_openStdSimplex_iff.mp hμ₀).1,
    prod_rpow_ratio_eq_exp_neg_mul_discreteKLDiv
      (mem_openStdSimplex_iff.mp (colMarginal_mem_openStdSimplex hπ)).1
      (mem_openStdSimplex_iff.mp hν₀).1, ← Real.exp_add, sub_eq_add_neg, neg_mul, neg_mul]

/-- Agreement between `parametricHyperpriorKernel` and the Gibbs–Boltzmann KL hyperprior. -/
theorem parametricHyperpriorKernel_eq_gibbs_boltzmann
    (hμ₀ : μ₀ ∈ openStdSimplex (Fin m)) (hν₀ : ν₀ ∈ openStdSimplex (Fin n))
    (hπ_I : π_I ∈ openStdSimplex (Fin m × Fin n)) (hπ : π ∈ openStdSimplex (Fin m × Fin n))
    (lam₁ lam₂ lamI₁ lamI₂ : ℝ) :
    parametricHyperpriorKernel μ₀ ν₀ π_I lam₁ lam₂ lamI₁ lamI₂ π =
      conjugateParametricIdeal μ₀ ν₀ lamI₁ lamI₂ π * Real.exp (-discreteKLDiv π π_I) *
        Real.exp (-lam₁ * discreteKLDiv (rowMarginal π) μ₀ -
          lam₂ * discreteKLDiv (colMarginal π) ν₀) := by
  have hjoint : (∏ i : Fin m, ∏ j : Fin n, (π (i, j) / π_I (i, j)) ^ (-π (i, j))) =
      Real.exp (-discreteKLDiv π π_I) := by
    rw [← Fintype.prod_prod_type fun p : Fin m × Fin n ↦ (π p / π_I p) ^ (-π p)]
    simpa using prod_rpow_ratio_eq_exp_neg_mul_discreteKLDiv
      (mem_openStdSimplex_iff.mp hπ).1 (mem_openStdSimplex_iff.mp hπ_I).1 1
  have hconj := conjugateParametricIdeal_eq_exp_neg_discreteKLDiv hμ₀ hν₀ hπ
    (lamI₁ + lam₁) (lamI₂ + lam₂)
  rw [conjugateParametricIdeal_def] at hconj
  rw [parametricHyperpriorKernel_def, hconj, hjoint,
    conjugateParametricIdeal_eq_exp_neg_discreteKLDiv hμ₀ hν₀ hπ,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

theorem parametricHyperpriorKernel_pos (hμ₀ : μ₀ ∈ openStdSimplex (Fin m))
    (hν₀ : ν₀ ∈ openStdSimplex (Fin n)) (hπ_I : π_I ∈ openStdSimplex (Fin m × Fin n))
    (hπ : π ∈ openStdSimplex (Fin m × Fin n)) (lam₁ lam₂ lamI₁ lamI₂ : ℝ) :
    0 < parametricHyperpriorKernel μ₀ ν₀ π_I lam₁ lam₂ lamI₁ lamI₂ π := by
  rw [parametricHyperpriorKernel_eq_gibbs_boltzmann hμ₀ hν₀ hπ_I hπ,
    conjugateParametricIdeal_eq_exp_neg_discreteKLDiv hμ₀ hν₀ hπ]; positivity
theorem parametricHyperpriorKernel_le_one (hμ₀ : μ₀ ∈ openStdSimplex (Fin m))
    (hν₀ : ν₀ ∈ openStdSimplex (Fin n)) (hπ_I : π_I ∈ openStdSimplex (Fin m × Fin n))
    (hπ : π ∈ openStdSimplex (Fin m × Fin n)) {lam₁ lam₂ lamI₁ lamI₂ : ℝ}
    (hlam₁ : 0 ≤ lamI₁ + lam₁) (hlam₂ : 0 ≤ lamI₂ + lam₂) :
    parametricHyperpriorKernel μ₀ ν₀ π_I lam₁ lam₂ lamI₁ lamI₂ π ≤ 1 := by
  have := neZero_of_mem_openStdSimplex hμ₀; have := neZero_of_mem_openStdSimplex hν₀
  rw [parametricHyperpriorKernel_eq_gibbs_boltzmann hμ₀ hν₀ hπ_I hπ,
    conjugateParametricIdeal_eq_exp_neg_discreteKLDiv hμ₀ hν₀ hπ,
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
  nlinarith [discreteKLDiv_nonneg_of_mem_openStdSimplex (rowMarginal_mem_openStdSimplex hπ) hμ₀,
    discreteKLDiv_nonneg_of_mem_openStdSimplex (colMarginal_mem_openStdSimplex hπ) hν₀,
    discreteKLDiv_nonneg_of_mem_openStdSimplex hπ hπ_I]

/-- Nested double-product form of `parametricHyperpriorKernel` with inner exponents `π_{i,j}`. -/
theorem parametricHyperpriorKernel_eq_double_prod (hμ₀ : μ₀ ∈ openStdSimplex (Fin m))
    (hν₀ : ν₀ ∈ openStdSimplex (Fin n)) (hπ : π ∈ openStdSimplex (Fin m × Fin n))
    (π_I : Fin m × Fin n → ℝ) (lam₁ lam₂ lamI₁ lamI₂ : ℝ) :
    parametricHyperpriorKernel μ₀ ν₀ π_I lam₁ lam₂ lamI₁ lamI₂ π =
      ∏ i : Fin m, ∏ j : Fin n,
        (rowMarginal π i / μ₀ i) ^ (-(lamI₁ + lam₁) * π (i, j)) *
          (colMarginal π j / ν₀ j) ^ (-(lamI₂ + lam₂) * π (i, j)) *
          (π (i, j) / π_I (i, j)) ^ (-π (i, j)) := by
  have := neZero_of_mem_openStdSimplex hμ₀; have := neZero_of_mem_openStdSimplex hν₀
  simp_rw [Finset.prod_mul_distrib]; rw [parametricHyperpriorKernel_def]; congr 1; congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [prod_rpow_of_pos (div_pos ((mem_openStdSimplex_iff.mp
      (rowMarginal_mem_openStdSimplex hπ)).1 i) ((mem_openStdSimplex_iff.mp hμ₀).1 i)),
      ← Finset.mul_sum, rowMarginal_apply]
  · rw [Finset.prod_comm]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [prod_rpow_of_pos (div_pos ((mem_openStdSimplex_iff.mp
      (colMarginal_mem_openStdSimplex hπ)).1 j) ((mem_openStdSimplex_iff.mp hν₀).1 j)),
      ← Finset.mul_sum, colMarginal_apply]

/-- The literal nested double product inflates `lamI₁ + lam₁` by `n` and `lamI₂ + lam₂` by `m`. -/
theorem literalParametricHyperpriorKernel_eq_scaled (hμ₀ : μ₀ ∈ openStdSimplex (Fin m))
    (hν₀ : ν₀ ∈ openStdSimplex (Fin n)) (hπ : π ∈ openStdSimplex (Fin m × Fin n))
    (π_I : Fin m × Fin n → ℝ) (lam₁ lam₂ lamI₁ lamI₂ : ℝ) :
    literalParametricHyperpriorKernel μ₀ ν₀ π_I lam₁ lam₂ lamI₁ lamI₂ π =
      parametricHyperpriorKernel μ₀ ν₀ π_I ((n : ℝ) * lam₁ + ((n : ℝ) - 1) * lamI₁)
        ((m : ℝ) * lam₂ + ((m : ℝ) - 1) * lamI₂) lamI₁ lamI₂ π := by
  have := neZero_of_mem_openStdSimplex hμ₀; have := neZero_of_mem_openStdSimplex hν₀
  rw [literalParametricHyperpriorKernel_def, parametricHyperpriorKernel_def]
  simp_rw [Finset.prod_mul_distrib]; congr 1; congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hr := div_pos ((mem_openStdSimplex_iff.mp (rowMarginal_mem_openStdSimplex hπ)).1 i)
      ((mem_openStdSimplex_iff.mp hμ₀).1 i)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
      ← Real.rpow_mul hr.le]; congr 1; ring
  · rw [Finset.prod_comm]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hc := div_pos ((mem_openStdSimplex_iff.mp (colMarginal_mem_openStdSimplex hπ)).1 j)
      ((mem_openStdSimplex_iff.mp hν₀).1 j)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
      ← Real.rpow_mul hc.le]; congr 1; ring
end ParametricIdentities

/-- Prior parameter count `(m - 1) + (n - 1) + (m * n - 1) + 4 = (m + 1) * (n + 1)`. -/
theorem parametricHyperprior_parameter_count {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (m - 1) + (n - 1) + (m * n - 1) + 4 = (m + 1) * (n + 1) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm; obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h : (m' + 1) * (n' + 1) = (m' * n' + m' + n') + 1 := by ring
  rw [h, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel]; ring

/-- Excess degrees of freedom `(m + 1) * (n + 1) - m * n = m + n + 1` over Dirichlet. -/
theorem parametricHyperprior_dof_excess_over_dirichlet (m n : ℕ) :
    (m + 1) * (n + 1) - m * n = m + n + 1 := by
  have h : (m + 1) * (n + 1) = m * n + (m + n + 1) := by ring
  rw [h, Nat.add_sub_cancel_left]

/-! ### 3. Simplex chart, normalizing constant positivity, marginals, and full conditionals -/

/-- Affine chart completion mapping `u : Fin q → ℝ` to `(u_0, …, u_{q-1}, 1 - ∑_r u_r)`. -/
def cornerToSimplex {q : ℕ} (u : Fin q → ℝ) : Fin (q + 1) → ℝ := Fin.snoc u (1 - ∑ r : Fin q, u r)
theorem cornerToSimplex_def {q : ℕ} (u : Fin q → ℝ) :
    cornerToSimplex u = Fin.snoc u (1 - ∑ r : Fin q, u r) := by rfl
@[simp] theorem cornerToSimplex_castSucc {q : ℕ} (u : Fin q → ℝ) (r : Fin q) :
    cornerToSimplex u (Fin.castSucc r) = u r := by rw [cornerToSimplex_def, Fin.snoc_castSucc]
@[simp] theorem cornerToSimplex_last {q : ℕ} (u : Fin q → ℝ) :
    cornerToSimplex u (Fin.last q) = 1 - ∑ r : Fin q, u r := by
  rw [cornerToSimplex_def, Fin.snoc_last]

theorem cornerToSimplex_mem_openStdSimplex_iff {q : ℕ} {u : Fin q → ℝ} :
    cornerToSimplex u ∈ openStdSimplex (Fin (q + 1)) ↔ u ∈ openCornerSimplex q := by
  have hs : ∑ k : Fin (q + 1), cornerToSimplex u k = 1 := by rw [Fin.sum_univ_castSucc]; simp
  rw [mem_openStdSimplex_iff, mem_openCornerSimplex_iff, Fin.forall_fin_succ']
  simp [hs, sub_pos, and_comm]

@[fun_prop] theorem continuous_cornerToSimplex (q : ℕ) :
    Continuous (cornerToSimplex (q := q)) := by
  refine continuous_pi fun k ↦ ?_; induction k using Fin.lastCases with
  | last => simp_rw [cornerToSimplex_last]; fun_prop
  | cast r => simp_rw [cornerToSimplex_castSucc]; exact continuous_apply r

/-- `cornerToSimplex` maps `openCornerSimplex q` bijectively onto `openStdSimplex (Fin (q + 1))`. -/
theorem cornerToSimplex_bijOn (q : ℕ) : Set.BijOn (cornerToSimplex (q := q))
    (openCornerSimplex q) (openStdSimplex (Fin (q + 1))) := by
  have hinit : ∀ {p : Fin (q + 1) → ℝ}, p ∈ openStdSimplex (Fin (q + 1)) →
      cornerToSimplex (Fin.init p) = p := fun hp ↦ by
    ext k; induction k using Fin.lastCases with
    | last =>
      have hs := (mem_openStdSimplex_iff.mp hp).2
      rw [Fin.sum_univ_castSucc] at hs; rw [cornerToSimplex_last]; simp only [Fin.init]; linarith
    | cast r => simp [Fin.init]
  exact ⟨fun _ hu ↦ cornerToSimplex_mem_openStdSimplex_iff.mpr hu,
    fun _ _ _ _ heq ↦ funext fun r ↦ by simpa using congrFun heq (Fin.castSucc r),
    fun p hp ↦ ⟨Fin.init p, cornerToSimplex_mem_openStdSimplex_iff.mp ((hinit hp).symm ▸ hp),
      hinit hp⟩⟩

/-- Matrix chart completion mapping `u ∈ openCornerSimplex (m * n - 1)` to `Fin m × Fin n → ℝ`. -/
def cornerToPlan {m n : ℕ} [NeZero m] [NeZero n]
    (u : Fin (m * n - 1) → ℝ) (p : Fin m × Fin n) : ℝ :=
  cornerToSimplex u ((finCongr
    (Nat.sub_add_cancel (Nat.mul_pos (NeZero.pos m) (NeZero.pos n)))).symm (finProdFinEquiv p))
theorem cornerToPlan_def {m n : ℕ} [NeZero m] [NeZero n]
    (u : Fin (m * n - 1) → ℝ) (p : Fin m × Fin n) : cornerToPlan u p =
      cornerToSimplex u ((finCongr
        (Nat.sub_add_cancel (Nat.mul_pos (NeZero.pos m) (NeZero.pos n)))).symm
        (finProdFinEquiv p)) := by rfl

theorem cornerToPlan_mem_openStdSimplex_iff {m n : ℕ} [NeZero m] [NeZero n]
    {u : Fin (m * n - 1) → ℝ} :
    cornerToPlan u ∈ openStdSimplex (Fin m × Fin n) ↔ u ∈ openCornerSimplex (m * n - 1) := by
  let e : Fin m × Fin n ≃ Fin (m * n - 1 + 1) := finProdFinEquiv.trans
    (finCongr (Nat.sub_add_cancel (Nat.mul_pos (NeZero.pos m) (NeZero.pos n)))).symm
  have hcoe : ∀ p, cornerToPlan u p = cornerToSimplex u (e p) := fun _ ↦ rfl
  rw [← cornerToSimplex_mem_openStdSimplex_iff, mem_openStdSimplex_iff, mem_openStdSimplex_iff]
  simp_rw [hcoe]
  exact ⟨fun ⟨hp, hs⟩ ↦ ⟨fun k ↦ by simpa using hp (e.symm k),
      (Equiv.sum_comp e (cornerToSimplex u)).symm.trans hs⟩,
    fun ⟨hp, hs⟩ ↦ ⟨fun p ↦ hp (e p), (Equiv.sum_comp e (cornerToSimplex u)).trans hs⟩⟩

@[fun_prop] theorem continuous_cornerToPlan (m n : ℕ) [NeZero m] [NeZero n] :
    Continuous (cornerToPlan (m := m) (n := n)) := by
  refine continuous_pi fun p ↦ ?_
  simp_rw [cornerToPlan_def]; exact (continuous_apply _).comp (continuous_cornerToSimplex _)

/-- Any continuous, positive, bounded-above kernel `g` on `openCornerSimplex q` is integrable and
has strictly positive normalizing constant `Z = ∫ u in openCornerSimplex q, g u`. -/
theorem setIntegral_pos_of_continuousOn_pos_bdd {q : ℕ} {g : (Fin q → ℝ) → ℝ}
    (hcont : ContinuousOn g (openCornerSimplex q)) (hpos : ∀ u ∈ openCornerSimplex q, 0 < g u)
    (hbdd : ∃ M : ℝ, ∀ u ∈ openCornerSimplex q, g u ≤ M) :
    IntegrableOn g (openCornerSimplex q) volume ∧ 0 < ∫ u in openCornerSimplex q, g u := by
  obtain ⟨M, hM⟩ := hbdd
  have hint : IntegrableOn g (openCornerSimplex q) volume := by
    refine (integrableOn_const (C := M) (hs := (volume_openCornerSimplex_lt_top q).ne)).mono'
      (hcont.aestronglyMeasurable (measurableSet_openCornerSimplex q)) ?_
    rw [ae_restrict_iff' (measurableSet_openCornerSimplex q)]
    exact Filter.Eventually.of_forall fun u hu ↦ by
      rw [Real.norm_of_nonneg (hpos u hu).le]; exact hM u hu
  refine ⟨hint, (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint).mpr ?_⟩
  · rw [Filter.EventuallyLE, ae_restrict_iff' (measurableSet_openCornerSimplex q)]
    exact Filter.Eventually.of_forall fun u hu ↦ (hpos u hu).le
  · rw [Set.inter_eq_self_of_subset_right fun u hu ↦ (hpos u hu).ne']
    exact volume_openCornerSimplex_pos q

/-- Normalized Lebesgue density `(openCornerSimplex q).indicator (fun u ↦ g u / Z)`. -/
def simplexNormalizedDensity {q : ℕ} (g : (Fin q → ℝ) → ℝ) (u : Fin q → ℝ) : ℝ :=
  (openCornerSimplex q).indicator (fun v ↦ g v / ∫ w in openCornerSimplex q, g w) u
theorem simplexNormalizedDensity_def {q : ℕ} (g : (Fin q → ℝ) → ℝ) (u : Fin q → ℝ) :
    simplexNormalizedDensity g u =
      (openCornerSimplex q).indicator (fun v ↦ g v / ∫ w in openCornerSimplex q, g w) u := by rfl

theorem integral_simplexNormalizedDensity_eq_one {q : ℕ} {g : (Fin q → ℝ) → ℝ}
    (hcont : ContinuousOn g (openCornerSimplex q)) (hpos : ∀ u ∈ openCornerSimplex q, 0 < g u)
    (hbdd : ∃ M : ℝ, ∀ u ∈ openCornerSimplex q, g u ≤ M) :
    Integrable (simplexNormalizedDensity g) volume ∧ ∫ u, simplexNormalizedDensity g u = 1 := by
  obtain ⟨hint, hZ⟩ := setIntegral_pos_of_continuousOn_pos_bdd hcont hpos hbdd
  have hfn : simplexNormalizedDensity g =
      (openCornerSimplex q).indicator (fun v ↦ g v / ∫ w in openCornerSimplex q, g w) := rfl
  exact ⟨hfn ▸ (integrable_indicator_iff (measurableSet_openCornerSimplex q)).mpr
      (hint.div_const _),
    by rw [hfn, integral_indicator (measurableSet_openCornerSimplex q),
      MeasureTheory.integral_div, div_self hZ.ne']⟩

private theorem continuousOn_prod_rpow_ratio {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {S : Set X} {f : X → ι → ℝ} {q : ι → ℝ} (a : ℝ) (hfc : ∀ i, Continuous (fun u ↦ f u i))
    (hfp : ∀ u ∈ S, ∀ i, 0 < f u i) (hqp : ∀ i, 0 < q i) :
    ContinuousOn (fun u ↦ ∏ i, (f u i / q i) ^ (-a * f u i)) S := by
  have ht : ∀ i, ContinuousOn (fun u ↦ (f u i / q i) ^ (-a * f u i)) S := fun i ↦
    ContinuousOn.rpow ((hfc i).continuousOn.div_const _)
      (continuousOn_const.mul (hfc i).continuousOn)
      fun u hu ↦ Or.inl (div_pos (hfp u hu i) (hqp i)).ne'
  fun_prop

section ParametricNormalizer
variable {m n : ℕ} [NeZero m] [NeZero n]

/-- Unnormalized parametric HFPD-OT hyperprior kernel in reduced corner coordinates. -/
def parametricSimplexKernel (μ₀ : Fin m → ℝ) (ν₀ : Fin n → ℝ) (π_I : Fin m × Fin n → ℝ)
    (lam₁ lam₂ lamI₁ lamI₂ : ℝ) (u : Fin (m * n - 1) → ℝ) : ℝ :=
  parametricHyperpriorKernel μ₀ ν₀ π_I lam₁ lam₂ lamI₁ lamI₂ (cornerToPlan u)
theorem parametricSimplexKernel_def (μ₀ : Fin m → ℝ) (ν₀ : Fin n → ℝ) (π_I : Fin m × Fin n → ℝ)
    (lam₁ lam₂ lamI₁ lamI₂ : ℝ) (u : Fin (m * n - 1) → ℝ) :
    parametricSimplexKernel μ₀ ν₀ π_I lam₁ lam₂ lamI₁ lamI₂ u =
      parametricHyperpriorKernel μ₀ ν₀ π_I lam₁ lam₂ lamI₁ lamI₂ (cornerToPlan u) := by rfl

/-- Normalized parametric HFPD-OT hyperprior density on `openCornerSimplex (m * n - 1)`. -/
def parametricSimplexDensity (μ₀ : Fin m → ℝ) (ν₀ : Fin n → ℝ) (π_I : Fin m × Fin n → ℝ)
    (lam₁ lam₂ lamI₁ lamI₂ : ℝ) (u : Fin (m * n - 1) → ℝ) : ℝ :=
  simplexNormalizedDensity (parametricSimplexKernel μ₀ ν₀ π_I lam₁ lam₂ lamI₁ lamI₂) u
theorem parametricSimplexDensity_def (μ₀ : Fin m → ℝ) (ν₀ : Fin n → ℝ) (π_I : Fin m × Fin n → ℝ)
    (lam₁ lam₂ lamI₁ lamI₂ : ℝ) (u : Fin (m * n - 1) → ℝ) :
    parametricSimplexDensity μ₀ ν₀ π_I lam₁ lam₂ lamI₁ lamI₂ u = simplexNormalizedDensity
      (parametricSimplexKernel μ₀ ν₀ π_I lam₁ lam₂ lamI₁ lamI₂) u := by rfl

variable {μ₀ : Fin m → ℝ} {ν₀ : Fin n → ℝ} {π_I : Fin m × Fin n → ℝ}

private theorem continuousOn_parametricSimplexKernel
    (hμ₀ : μ₀ ∈ openStdSimplex (Fin m)) (hν₀ : ν₀ ∈ openStdSimplex (Fin n))
    (hπ_I : π_I ∈ openStdSimplex (Fin m × Fin n)) (lam₁ lam₂ lamI₁ lamI₂ : ℝ) :
    ContinuousOn (parametricSimplexKernel μ₀ ν₀ π_I lam₁ lam₂ lamI₁ lamI₂)
      (openCornerSimplex (m * n - 1)) := by
  change ContinuousOn (fun u ↦ parametricSimplexKernel μ₀ ν₀ π_I lam₁ lam₂ lamI₁ lamI₂ u)
    (openCornerSimplex (m * n - 1))
  have hp : ∀ u : Fin (m * n - 1) → ℝ,
      (∏ i : Fin m, ∏ j : Fin n,
          (cornerToPlan u (i, j) / π_I (i, j)) ^ (-cornerToPlan u (i, j))) =
        ∏ p : Fin m × Fin n, (cornerToPlan u p / π_I p) ^ (-cornerToPlan u p) := fun u ↦
    (Fintype.prod_prod_type fun p ↦ (cornerToPlan u p / π_I p) ^ (-cornerToPlan u p)).symm
  simp_rw [parametricSimplexKernel_def, parametricHyperpriorKernel_def, hp]
  refine ((continuousOn_prod_rpow_ratio (f := fun u i ↦ rowMarginal (cornerToPlan u) i)
      (lamI₁ + lam₁) (fun _ ↦ by simp_rw [rowMarginal_apply]; fun_prop)
      (fun _ hu i ↦ (mem_openStdSimplex_iff.mp
        (rowMarginal_mem_openStdSimplex (cornerToPlan_mem_openStdSimplex_iff.mpr hu))).1 i)
      (mem_openStdSimplex_iff.mp hμ₀).1).mul
    (continuousOn_prod_rpow_ratio (f := fun u j ↦ colMarginal (cornerToPlan u) j)
      (lamI₂ + lam₂) (fun _ ↦ by simp_rw [colMarginal_apply]; fun_prop)
      (fun _ hu j ↦ (mem_openStdSimplex_iff.mp
        (colMarginal_mem_openStdSimplex (cornerToPlan_mem_openStdSimplex_iff.mpr hu))).1 j)
      (mem_openStdSimplex_iff.mp hν₀).1)).mul ?_
  have h1 := continuousOn_prod_rpow_ratio (S := openCornerSimplex (m * n - 1))
    (f := fun u p ↦ cornerToPlan (m := m) (n := n) u p) (q := π_I) 1 (fun _ ↦ by fun_prop)
    (fun _ hu p ↦ (mem_openStdSimplex_iff.mp (cornerToPlan_mem_openStdSimplex_iff.mpr hu)).1 p)
    (mem_openStdSimplex_iff.mp hπ_I).1
  simp_rw [neg_mul, one_mul] at h1; exact h1

/-- `parametricSimplexKernel` is integrable with positive normalizer on `openCornerSimplex` and
`parametricSimplexDensity` integrates to `1` when `0 ≤ lamI₁ + lam₁` and `0 ≤ lamI₂ + lam₂`. -/
theorem parametricSimplexKernel_setIntegral_pos
    (hμ₀ : μ₀ ∈ openStdSimplex (Fin m)) (hν₀ : ν₀ ∈ openStdSimplex (Fin n))
    (hπ_I : π_I ∈ openStdSimplex (Fin m × Fin n))
    {lam₁ lam₂ lamI₁ lamI₂ : ℝ} (hlam₁ : 0 ≤ lamI₁ + lam₁) (hlam₂ : 0 ≤ lamI₂ + lam₂) :
    IntegrableOn (parametricSimplexKernel μ₀ ν₀ π_I lam₁ lam₂ lamI₁ lamI₂)
        (openCornerSimplex (m * n - 1)) volume ∧
      0 < ∫ u in openCornerSimplex (m * n - 1),
        parametricSimplexKernel μ₀ ν₀ π_I lam₁ lam₂ lamI₁ lamI₂ u :=
  setIntegral_pos_of_continuousOn_pos_bdd
    (continuousOn_parametricSimplexKernel hμ₀ hν₀ hπ_I lam₁ lam₂ lamI₁ lamI₂)
    (fun _ hu ↦ parametricHyperpriorKernel_pos hμ₀ hν₀ hπ_I
      (cornerToPlan_mem_openStdSimplex_iff.mpr hu) lam₁ lam₂ lamI₁ lamI₂)
    ⟨1, fun _ hu ↦ parametricHyperpriorKernel_le_one hμ₀ hν₀ hπ_I
      (cornerToPlan_mem_openStdSimplex_iff.mpr hu) hlam₁ hlam₂⟩
theorem integral_parametricSimplexDensity_eq_one
    (hμ₀ : μ₀ ∈ openStdSimplex (Fin m)) (hν₀ : ν₀ ∈ openStdSimplex (Fin n))
    (hπ_I : π_I ∈ openStdSimplex (Fin m × Fin n))
    {lam₁ lam₂ lamI₁ lamI₂ : ℝ} (hlam₁ : 0 ≤ lamI₁ + lam₁) (hlam₂ : 0 ≤ lamI₂ + lam₂) :
    Integrable (parametricSimplexDensity μ₀ ν₀ π_I lam₁ lam₂ lamI₁ lamI₂) volume ∧
      ∫ u, parametricSimplexDensity μ₀ ν₀ π_I lam₁ lam₂ lamI₁ lamI₂ u = 1 :=
  integral_simplexNormalizedDensity_eq_one
    (continuousOn_parametricSimplexKernel hμ₀ hν₀ hπ_I lam₁ lam₂ lamI₁ lamI₂)
    (fun _ hu ↦ parametricHyperpriorKernel_pos hμ₀ hν₀ hπ_I
      (cornerToPlan_mem_openStdSimplex_iff.mpr hu) lam₁ lam₂ lamI₁ lamI₂)
    ⟨1, fun _ hu ↦ parametricHyperpriorKernel_le_one hμ₀ hν₀ hπ_I
      (cornerToPlan_mem_openStdSimplex_iff.mpr hu) hlam₁ hlam₂⟩
end ParametricNormalizer

/-- For `0 < s`, `scaledOpenCornerSimplex r s` equals `(fun v ↦ s • v) '' openCornerSimplex r`. -/
theorem scaledOpenCornerSimplex_eq_smul_image (r : ℕ) {s : ℝ} (hs : 0 < s) :
    (fun v : Fin r → ℝ ↦ s • v) '' openCornerSimplex r = scaledOpenCornerSimplex r s := by
  ext w; simp only [mem_image, mem_openCornerSimplex_iff, mem_scaledOpenCornerSimplex_iff]
  refine ⟨?_, fun ⟨hwp, hws⟩ ↦ ⟨s⁻¹ • w, ⟨fun j ↦ mul_pos (inv_pos.mpr hs) (hwp j), ?_⟩, ?_⟩⟩
  · rintro ⟨v, ⟨hvp, hvs⟩, rfl⟩; refine ⟨fun j ↦ mul_pos hs (hvp j), ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    simpa using mul_lt_mul_of_pos_left hvs hs
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact (mul_lt_mul_of_pos_left hws (inv_pos.mpr hs)).trans_eq (inv_mul_cancel₀ hs.ne')
  · rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

/-- Geometric slice identities on `openCornerSimplex (p + r)`. -/
theorem fin_append_mem_openCornerSimplex_iff {p r : ℕ} {u₁ : Fin p → ℝ} {u₂ : Fin r → ℝ} :
    Fin.append u₁ u₂ ∈ openCornerSimplex (p + r) ↔
      u₁ ∈ openCornerSimplex p ∧ u₂ ∈ scaledOpenCornerSimplex r (1 - ∑ i, u₁ i) := by
  rw [mem_openCornerSimplex_iff, mem_openCornerSimplex_iff, mem_scaledOpenCornerSimplex_iff,
    Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]
  refine ⟨fun ⟨hp, hs⟩ ↦ ?_, fun ⟨⟨hp₁, _⟩, ⟨hp₂, hs₂⟩⟩ ↦ ?_⟩
  · have hu₁ : ∀ i, 0 < u₁ i := fun i ↦ by simpa using hp (Fin.castAdd r i)
    have hu₂ : ∀ j, 0 < u₂ j := fun j ↦ by simpa using hp (Fin.natAdd p j)
    have hnn : 0 ≤ ∑ j, u₂ j := Finset.sum_nonneg fun j _ ↦ (hu₂ j).le
    exact ⟨⟨hu₁, by linarith⟩, ⟨hu₂, by linarith⟩⟩
  · exact ⟨Fin.addCases (fun i ↦ by simpa using hp₁ i) (fun j ↦ by simpa using hp₂ j), by linarith⟩
theorem fin_append_mem_openCornerSimplex_iff_smul_image {p r : ℕ}
    {u₁ : Fin p → ℝ} {u₂ : Fin r → ℝ} :
    Fin.append u₁ u₂ ∈ openCornerSimplex (p + r) ↔
      u₁ ∈ openCornerSimplex p ∧
        u₂ ∈ (fun v : Fin r → ℝ ↦ (1 - ∑ i, u₁ i) • v) '' openCornerSimplex r := by
  rw [fin_append_mem_openCornerSimplex_iff]
  exact and_congr_right fun hu₁ ↦ by
    rw [scaledOpenCornerSimplex_eq_smul_image r (sub_pos.mpr hu₁.2)]

private def appendFinMeasurableEquiv (p r : ℕ) :
    (Fin p → ℝ) × (Fin r → ℝ) ≃ᵐ (Fin (p + r) → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin p ⊕ Fin r ↦ ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (p + r) ↦ ℝ) finSumFinEquiv)
private theorem appendFinMeasurableEquiv_apply {p r : ℕ} (z : (Fin p → ℝ) × (Fin r → ℝ)) :
    appendFinMeasurableEquiv p r z = Fin.append z.1 z.2 := by
  ext k; obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective k
  rw [appendFinMeasurableEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_apply]; cases x <;> simp <;> rfl

/-- Block marginal density `u₁ ↦ ∫ u₂, S_dens (Fin.append u₁ u₂)` on `Fin p → ℝ`. -/
def blockMarginalDensity {p r : ℕ} (S_dens : (Fin (p + r) → ℝ) → ℝ) (u₁ : Fin p → ℝ) : ℝ :=
  ∫ u₂ : Fin r → ℝ, S_dens (Fin.append u₁ u₂)
theorem blockMarginalDensity_def {p r : ℕ} (S_dens : (Fin (p + r) → ℝ) → ℝ) (u₁ : Fin p → ℝ) :
    blockMarginalDensity S_dens u₁ = ∫ u₂ : Fin r → ℝ, S_dens (Fin.append u₁ u₂) := by rfl

/-- Fubini total-mass conservation and slice integral for `blockMarginalDensity`. -/
theorem integral_blockMarginalDensity {p r : ℕ} {S_dens : (Fin (p + r) → ℝ) → ℝ}
    (hint : Integrable S_dens volume) :
    Integrable (blockMarginalDensity S_dens) volume ∧
      ∫ u₁ : Fin p → ℝ, blockMarginalDensity S_dens u₁ = ∫ w : Fin (p + r) → ℝ, S_dens w := by
  have hmp : MeasurePreserving (appendFinMeasurableEquiv p r) volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin (p + r) ↦ ℝ) finSumFinEquiv).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin p ⊕ Fin r ↦ ℝ))
  have hint_prod : Integrable (fun z : (Fin p → ℝ) × (Fin r → ℝ) ↦ S_dens (Fin.append z.1 z.2))
      (volume.prod volume) := by
    simpa [Function.comp_def, appendFinMeasurableEquiv_apply, Measure.volume_eq_prod] using
      (hmp.integrable_comp_emb (appendFinMeasurableEquiv p r).measurableEmbedding).mpr hint
  refine ⟨hint_prod.integral_prod_left, (MeasureTheory.integral_prod _ hint_prod).symm.trans ?_⟩
  have heq : (∫ z : (Fin p → ℝ) × (Fin r → ℝ), S_dens (Fin.append z.1 z.2) ∂volume.prod volume) =
      ∫ z : (Fin p → ℝ) × (Fin r → ℝ), S_dens (appendFinMeasurableEquiv p r z) := by
    simp_rw [appendFinMeasurableEquiv_apply, Measure.volume_eq_prod]
  exact heq.trans (hmp.integral_comp (appendFinMeasurableEquiv p r).measurableEmbedding S_dens)
theorem blockMarginalDensity_eq_setIntegral_of_mem {p r : ℕ} {S_dens : (Fin (p + r) → ℝ) → ℝ}
    (hsupp : ∀ w ∉ openCornerSimplex (p + r), S_dens w = 0) (u₁ : Fin p → ℝ) :
    blockMarginalDensity S_dens u₁ =
      ∫ u₂ in scaledOpenCornerSimplex r (1 - ∑ i, u₁ i), S_dens (Fin.append u₁ u₂) := by
  rw [blockMarginalDensity_def,
    ← integral_indicator (measurableSet_scaledOpenCornerSimplex r (1 - ∑ i, u₁ i))]
  congr 1 with u₂; by_cases hu₂ : u₂ ∈ scaledOpenCornerSimplex r (1 - ∑ i, u₁ i)
  · simp [hu₂]
  · rw [Set.indicator_of_notMem hu₂]
    exact hsupp _ fun hm ↦ hu₂ (fin_append_mem_openCornerSimplex_iff.mp hm).2

/-- Coordinate constructor placing contract `t` before `u : Fin r → ℝ` in `Fin (1 + r) → ℝ`. -/
def consFirstCoord {r : ℕ} (t : ℝ) (u : Fin r → ℝ) : Fin (1 + r) → ℝ := Fin.append (fun _ ↦ t) u
theorem consFirstCoord_def {r : ℕ} (t : ℝ) (u : Fin r → ℝ) :
    consFirstCoord t u = Fin.append (fun _ : Fin 1 ↦ t) u := by rfl

/-- Univariate contract marginal density `t ↦ ∫ u₂, S_dens (consFirstCoord t u₂)`. -/
def univariateMarginalDensity {r : ℕ} (S_dens : (Fin (1 + r) → ℝ) → ℝ) (t : ℝ) : ℝ :=
  blockMarginalDensity S_dens fun _ : Fin 1 ↦ t
theorem univariateMarginalDensity_def {r : ℕ} (S_dens : (Fin (1 + r) → ℝ) → ℝ) (t : ℝ) :
    univariateMarginalDensity S_dens t = ∫ u₂ : Fin r → ℝ, S_dens (consFirstCoord t u₂) := by rfl
theorem univariateMarginalDensity_eq_setIntegral_of_mem {r : ℕ} {S_dens : (Fin (1 + r) → ℝ) → ℝ}
    (hsupp : ∀ w ∉ openCornerSimplex (1 + r), S_dens w = 0) (t : ℝ) :
    univariateMarginalDensity S_dens t =
      ∫ u₂ in scaledOpenCornerSimplex r (1 - t), S_dens (consFirstCoord t u₂) := by
  simpa [univariateMarginalDensity, consFirstCoord_def] using
    blockMarginalDensity_eq_setIntegral_of_mem hsupp (fun _ : Fin 1 ↦ t)

/-- Full conditional support equivalence: `consFirstCoord t u₀ ∈ openCornerSimplex (1 + r)` iff
`t ∈ Set.Ioo 0 (1 - ∑ j, u₀ j)` whenever `u₀ ∈ openCornerSimplex r`. -/
theorem consFirstCoord_mem_openCornerSimplex_iff_mem_Ioo {r : ℕ}
    {u₀ : Fin r → ℝ} (hu₀ : u₀ ∈ openCornerSimplex r) {t : ℝ} :
    consFirstCoord t u₀ ∈ openCornerSimplex (1 + r) ↔ t ∈ Set.Ioo 0 (1 - ∑ j, u₀ j) := by
  rw [consFirstCoord_def, fin_append_mem_openCornerSimplex_iff, mem_openCornerSimplex_iff,
    mem_scaledOpenCornerSimplex_iff, Set.mem_Ioo, Fin.sum_univ_one]
  rw [mem_openCornerSimplex_iff] at hu₀
  have hnn : 0 ≤ ∑ j, u₀ j := Finset.sum_nonneg fun j _ ↦ (hu₀.1 j).le
  exact ⟨fun ⟨⟨ht0, _⟩, _, hsum⟩ ↦ ⟨ht0 0, by linarith⟩,
    fun ⟨ht0, _⟩ ↦ ⟨⟨fun _ ↦ ht0, by linarith⟩, hu₀.1, by linarith⟩⟩

/-- Normalized full conditional density of active contract `t` given `u₀ : Fin r → ℝ`. -/
def fullConditionalDensity {r : ℕ} (S_dens : (Fin (1 + r) → ℝ) → ℝ)
    (u₀ : Fin r → ℝ) (t : ℝ) : ℝ :=
  (S_dens (consFirstCoord t u₀) * (Set.Ioo 0 (1 - ∑ j, u₀ j)).indicator 1 t) /
    ∫ s in Set.Ioo 0 (1 - ∑ j, u₀ j), S_dens (consFirstCoord s u₀)
theorem fullConditionalDensity_def {r : ℕ} (S_dens : (Fin (1 + r) → ℝ) → ℝ)
    (u₀ : Fin r → ℝ) (t : ℝ) : fullConditionalDensity S_dens u₀ t =
      (S_dens (consFirstCoord t u₀) * (Set.Ioo 0 (1 - ∑ j, u₀ j)).indicator 1 t) /
        ∫ s in Set.Ioo 0 (1 - ∑ j, u₀ j), S_dens (consFirstCoord s u₀) := by rfl

/-- Full conditional normalizer positivity and total integral `= 1` on `(0, 1 - ∑ u₀)`. -/
theorem integral_fullConditionalDensity_eq_one {r : ℕ}
    {S_dens : (Fin (1 + r) → ℝ) → ℝ} {u₀ : Fin r → ℝ} (hu₀ : u₀ ∈ openCornerSimplex r)
    (hint : IntegrableOn (fun s ↦ S_dens (consFirstCoord s u₀))
      (Set.Ioo 0 (1 - ∑ j, u₀ j)) volume)
    (hpos : ∀ s ∈ Set.Ioo 0 (1 - ∑ j, u₀ j), 0 < S_dens (consFirstCoord s u₀)) :
    (0 < ∫ s in Set.Ioo 0 (1 - ∑ j, u₀ j), S_dens (consFirstCoord s u₀)) ∧
      ∫ t : ℝ, fullConditionalDensity S_dens u₀ t = 1 := by
  let I := Set.Ioo (0 : ℝ) (1 - ∑ j, u₀ j)
  have hc : 0 < 1 - ∑ j, u₀ j := sub_pos.mpr hu₀.2
  have hZ : 0 < ∫ s in I, S_dens (consFirstCoord s u₀) := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint).mpr ?_
    · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
      exact Filter.Eventually.of_forall fun s hs ↦ (hpos s hs).le
    · rw [Set.inter_eq_self_of_subset_right fun s hs ↦ (hpos s hs).ne']
      exact isOpen_Ioo.measure_pos volume ⟨(1 - ∑ j, u₀ j) / 2, half_pos hc, half_lt_self hc⟩
  have hind : (fun t ↦ fullConditionalDensity S_dens u₀ t) = I.indicator
      (fun s ↦ S_dens (consFirstCoord s u₀) / ∫ w in I, S_dens (consFirstCoord w u₀)) := by
    ext t; by_cases ht : t ∈ I <;> simp [fullConditionalDensity_def, I, ht]
  exact ⟨hZ, by rw [hind, integral_indicator measurableSet_Ioo, MeasureTheory.integral_div,
    div_self hZ.ne']⟩

/-! ### 4. Two-by-two (`m = n = 2`) specialization and 1D bivariate marginal -/

/-- Explicit 8-factor unnormalized `2 × 2` parametric hyperprior kernel (`lamI₁ = lamI₂ = 0`). -/
def parametricHyperprior2x2 (μ₀₁ ν₀₁ πI₁₁ πI₁₂ πI₂₁ lam₁ lam₂ π₁₁ π₁₂ π₂₁ : ℝ) : ℝ :=
  ((π₁₁ + π₁₂) / μ₀₁) ^ (-lam₁ * (π₁₁ + π₁₂)) *
    ((1 - π₁₁ - π₁₂) / (1 - μ₀₁)) ^ (-lam₁ * (1 - π₁₁ - π₁₂)) *
    ((π₁₁ + π₂₁) / ν₀₁) ^ (-lam₂ * (π₁₁ + π₂₁)) *
    ((1 - π₁₁ - π₂₁) / (1 - ν₀₁)) ^ (-lam₂ * (1 - π₁₁ - π₂₁)) *
    (π₁₁ / πI₁₁) ^ (-π₁₁) * (π₁₂ / πI₁₂) ^ (-π₁₂) * (π₂₁ / πI₂₁) ^ (-π₂₁) *
    ((1 - π₁₁ - π₁₂ - π₂₁) / (1 - πI₁₁ - πI₁₂ - πI₂₁)) ^ (-(1 - π₁₁ - π₁₂ - π₂₁))
theorem parametricHyperprior2x2_def (μ₀₁ ν₀₁ πI₁₁ πI₁₂ πI₂₁ lam₁ lam₂ π₁₁ π₁₂ π₂₁ : ℝ) :
    parametricHyperprior2x2 μ₀₁ ν₀₁ πI₁₁ πI₁₂ πI₂₁ lam₁ lam₂ π₁₁ π₁₂ π₂₁ =
      ((π₁₁ + π₁₂) / μ₀₁) ^ (-lam₁ * (π₁₁ + π₁₂)) *
        ((1 - π₁₁ - π₁₂) / (1 - μ₀₁)) ^ (-lam₁ * (1 - π₁₁ - π₁₂)) *
        ((π₁₁ + π₂₁) / ν₀₁) ^ (-lam₂ * (π₁₁ + π₂₁)) *
        ((1 - π₁₁ - π₂₁) / (1 - ν₀₁)) ^ (-lam₂ * (1 - π₁₁ - π₂₁)) *
        (π₁₁ / πI₁₁) ^ (-π₁₁) * (π₁₂ / πI₁₂) ^ (-π₁₂) * (π₂₁ / πI₂₁) ^ (-π₂₁) *
        ((1 - π₁₁ - π₁₂ - π₂₁) / (1 - πI₁₁ - πI₁₂ - πI₂₁)) ^ (-(1 - π₁₁ - π₁₂ - π₂₁)) := by rfl

private theorem cornerToPlan_two_by_two_entries (a b c : ℝ) :
    cornerToPlan (m := 2) (n := 2) ![a, b, c] (0, 0) = a ∧
      cornerToPlan (m := 2) (n := 2) ![a, b, c] (0, 1) = b ∧
      cornerToPlan (m := 2) (n := 2) ![a, b, c] (1, 0) = c ∧
      cornerToPlan (m := 2) (n := 2) ![a, b, c] (1, 1) = 1 - a - b - c := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  change cornerToSimplex (![a, b, c] : Fin 3 → ℝ) (Fin.last 3) = 1 - a - b - c
  rw [cornerToSimplex_last, Fin.sum_univ_three]; dsimp; ring

/-- In the `m = n = 2` knowledge-dominated regime (`lamI₁ = lamI₂ = 0`),
`parametricHyperpriorKernel` on `Fin 2 × Fin 2` equals `parametricHyperprior2x2`. -/
theorem parametricHyperpriorKernel_two_by_two_eq
    (μ₀₁ ν₀₁ πI₁₁ πI₁₂ πI₂₁ lam₁ lam₂ π₁₁ π₁₂ π₂₁ : ℝ) :
    parametricHyperpriorKernel ![μ₀₁, 1 - μ₀₁] ![ν₀₁, 1 - ν₀₁]
        (cornerToPlan (m := 2) (n := 2) ![πI₁₁, πI₁₂, πI₂₁]) lam₁ lam₂ 0 0
        (cornerToPlan (m := 2) (n := 2) ![π₁₁, π₁₂, π₂₁]) =
      parametricHyperprior2x2 μ₀₁ ν₀₁ πI₁₁ πI₁₂ πI₂₁ lam₁ lam₂ π₁₁ π₁₂ π₂₁ := by
  obtain ⟨h00, h01, h10, h11⟩ := cornerToPlan_two_by_two_entries π₁₁ π₁₂ π₂₁
  obtain ⟨hI00, hI01, hI10, hI11⟩ := cornerToPlan_two_by_two_entries πI₁₁ πI₁₂ πI₂₁
  rw [parametricHyperpriorKernel_def, parametricHyperprior2x2_def]
  simp only [Fin.prod_univ_two, rowMarginal_apply, colMarginal_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, h00, h01, h10, h11, hI00, hI01, hI10, hI11, zero_add]
  have hr1 : π₂₁ + (1 - π₁₁ - π₁₂ - π₂₁) = 1 - π₁₁ - π₁₂ := by ring
  have hc1 : π₁₂ + (1 - π₁₁ - π₁₂ - π₂₁) = 1 - π₁₁ - π₂₁ := by ring
  rw [hr1, hc1]; ring

/-- On `![π₁₁, π₁₂] ∈ openCornerSimplex 2`, the bivariate first-row marginal integrates over
`Set.Ioo 0 (1 - π₁₁ - π₁₂)` and equals `∫ π₂₁ in 0..(1 - π₁₁ - π₁₂), S_dens ![π₁₁, π₁₂, π₂₁]`. -/
theorem blockMarginalDensity_two_by_two_eq_intervalIntegral
    {S_dens : (Fin 3 → ℝ) → ℝ} (hsupp : ∀ w ∉ openCornerSimplex 3, S_dens w = 0)
    {π₁₁ π₁₂ : ℝ} (hu : ![π₁₁, π₁₂] ∈ openCornerSimplex 2) :
    blockMarginalDensity (p := 2) (r := 1) S_dens ![π₁₁, π₁₂] =
        (∫ π₂₁ in Set.Ioo 0 (1 - π₁₁ - π₁₂), S_dens ![π₁₁, π₁₂, π₂₁]) ∧
      blockMarginalDensity (p := 2) (r := 1) S_dens ![π₁₁, π₁₂] =
        ∫ π₂₁ in (0 : ℝ)..(1 - π₁₁ - π₁₂), S_dens ![π₁₁, π₁₂, π₂₁] := by
  have hb : 0 ≤ 1 - π₁₁ - π₁₂ := by
    have hlt := hu.2; rw [Fin.sum_univ_two] at hlt; dsimp at hlt; linarith
  have happ : ∀ v : Fin 1 → ℝ, Fin.append (m := 2) (n := 1) ![π₁₁, π₁₂] v = ![π₁₁, π₁₂, v 0] :=
    fun v ↦ by ext k; fin_cases k <;> rfl
  have hmp := volume_preserving_funUnique (Fin 1) ℝ
  have hset : blockMarginalDensity (p := 2) (r := 1) S_dens ![π₁₁, π₁₂] =
      ∫ π₂₁ in Set.Ioo 0 (1 - π₁₁ - π₁₂), S_dens ![π₁₁, π₁₂, π₂₁] := by
    rw [blockMarginalDensity_eq_setIntegral_of_mem hsupp ![π₁₁, π₁₂], Fin.sum_univ_two]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hsub : 1 - (π₁₁ + π₁₂) = 1 - π₁₁ - π₁₂ := by ring
    have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ioo 0 (1 - π₁₁ - π₁₂) =
        scaledOpenCornerSimplex 1 (1 - π₁₁ - π₁₂) := by ext v; simp [scaledOpenCornerSimplex_def]
    rw [hsub, ← hmp.setIntegral_preimage_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
      (fun π₂₁ ↦ S_dens ![π₁₁, π₁₂, π₂₁]) (Set.Ioo 0 (1 - π₁₁ - π₁₂)), hpre]
    exact setIntegral_congr_fun (measurableSet_scaledOpenCornerSimplex 1 _) fun v _ ↦ by simp [happ]
  exact ⟨hset, by rw [hset, intervalIntegral.integral_of_le hb, integral_Ioc_eq_integral_Ioo]⟩

/-- Normalized `2 × 2` bivariate-marginal formula integrating `parametricHyperprior2x2` over
`0..(1 - π₁₁ - π₁₂)`. -/
theorem parametricSimplexDensity_two_by_two_marginal_eq
    (μ₀₁ ν₀₁ πI₁₁ πI₁₂ πI₂₁ lam₁ lam₂ : ℝ) {π₁₁ π₁₂ : ℝ} (hu : ![π₁₁, π₁₂] ∈ openCornerSimplex 2) :
    let π_I := cornerToPlan (m := 2) (n := 2) ![πI₁₁, πI₁₂, πI₂₁]
    blockMarginalDensity (p := 2) (r := 1)
        (parametricSimplexDensity ![μ₀₁, 1 - μ₀₁] ![ν₀₁, 1 - ν₀₁] π_I lam₁ lam₂ 0 0) ![π₁₁, π₁₂] =
      (∫ u in openCornerSimplex 3,
          parametricSimplexKernel ![μ₀₁, 1 - μ₀₁] ![ν₀₁, 1 - ν₀₁] π_I lam₁ lam₂ 0 0 u)⁻¹ *
        ∫ π₂₁ in (0 : ℝ)..(1 - π₁₁ - π₁₂),
          parametricHyperprior2x2 μ₀₁ ν₀₁ πI₁₁ πI₁₂ πI₂₁ lam₁ lam₂ π₁₁ π₁₂ π₂₁ := by
  intro π_I
  have hsupp : ∀ w ∉ openCornerSimplex 3,
      parametricSimplexDensity ![μ₀₁, 1 - μ₀₁] ![ν₀₁, 1 - ν₀₁] π_I lam₁ lam₂ 0 0 w = 0 :=
    fun _ hw ↦ by simp [parametricSimplexDensity_def, simplexNormalizedDensity_def, hw]
  have hb : 0 ≤ 1 - π₁₁ - π₁₂ := by
    have hlt := hu.2; rw [Fin.sum_univ_two] at hlt; dsimp at hlt; linarith
  rw [(blockMarginalDensity_two_by_two_eq_intervalIntegral hsupp hu).1,
    intervalIntegral.integral_of_le hb, integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun π₂₁ hπ₂₁ ↦ ?_
  have hmem3 : (![π₁₁, π₁₂, π₂₁] : Fin 3 → ℝ) ∈ openCornerSimplex 3 := by
    refine mem_openCornerSimplex_iff.mpr ⟨fun r ↦ ?_, ?_⟩
    · fin_cases r
      · exact hu.1 0
      · exact hu.1 1
      · exact hπ₂₁.1
    · rw [Fin.sum_univ_three]; dsimp; linarith [hπ₂₁.2]
  rw [parametricSimplexDensity_def, simplexNormalizedDensity_def, Set.indicator_of_mem hmem3,
    parametricSimplexKernel_def, parametricHyperpriorKernel_two_by_two_eq, div_eq_inv_mul]

end Papers.arxiv_2408_02701
