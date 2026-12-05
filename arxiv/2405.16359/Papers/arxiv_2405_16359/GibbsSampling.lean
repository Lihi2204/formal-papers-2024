module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Sanz-Alonso, Omar Al-Ghattas, "A
   First Course in Monte Carlo Methods", arXiv:2405.16359 (v1),
   https://arxiv.org/abs/2405.16359. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.WithDensity
public import Papers.arxiv_2405_16359.MarkovChainBasics

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Full Conditionals, the Gibbs Sampler, and Finite-State Convergence

Formalizes Chapter 5 (§§5.1–5.3.1) of Sanz-Alonso and Al-Ghattas (*A First Course in Monte Carlo
Methods*, `arXiv:2405.16359v1`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

* **Full conditionals**: discrete (`gibbsMarginalExcept`, `gibbsFullCondPMF`) and general-measure
  (`gibbsMarginalExceptDensity`, `gibbsFullCondDensity`) definitions and normalization.
* **Hammersley–Clifford (Theorem 5.1)**: `hammersleyClifford_2d` and `hammersleyClifford_2d_fin`.
* **Gibbs as Metropolis–Hastings (Theorem 5.2)**: `gibbs_mh_acceptProb_eq_one_discrete` and
  `gibbs_mh_acceptProb_eq_one_density`.
* **Detailed balance & invariance (Proposition 5.3)**: discrete (`gibbsCoordMatrix`,
  `gibbsSweepMatrix`) and continuous (`gibbsCoordKernel`, `gibbsSweepKernel`) reversibility and
  stationarity.
* **2D slice sampler (Example 5.2)**: `sliceJointDensity`, `sliceJointDensity_xMarginal`, and
  `sliceJointDensity_uConditional`.
* **Positivity & reducibility (Lemma 5.4, Example 5.3)**:
  `gibbsSweepMatrix_pos_of_positivityCondition`, `gibbsSweep_continuous_irreducible`,
  `twoSquareDensity`, `twoSquareDensity_fails_positivity`, and `twoSquareDensity_reducible`.
* **Finite-state convergence (Theorem 5.5)**: `gibbs_finite_ergodicity`,
  `gibbs_finite_ergodicity_kernel`, and `correlatedTwoBitPMF_gibbs_witness`.
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix NNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2405_16359

/-! ### Full Conditionals (Discrete and General Measure Cases) -/

section FullConditionals

section DiscreteFullConditionals
variable {d : ℕ} {E : Type*} [Fintype E]

/-- Discrete leave-one-out marginal $f(x_{-j}) = \sum_{\xi \in E} f(x^{j \leftarrow \xi})$. -/
def gibbsMarginalExcept (f : (Fin d → E) → ℝ) (j : Fin d) (x : Fin d → E) : ℝ :=
  ∑ ξ : E, f (Function.update x j ξ)
/-- Discrete $j$-th full conditional p.m.f. $f(x^{j \leftarrow \xi}) / f(x_{-j})$. -/
noncomputable def gibbsFullCondPMF (f : (Fin d → E) → ℝ) (j : Fin d)
    (x : Fin d → E) (ξ : E) : ℝ :=
  f (Function.update x j ξ) / gibbsMarginalExcept f j x
/-- Updating coordinate $j$ leaves `gibbsMarginalExcept` unchanged. -/
@[simp] theorem gibbsMarginalExcept_update (f : (Fin d → E) → ℝ) (j : Fin d)
    (x : Fin d → E) (ξ : E) :
    gibbsMarginalExcept f j (Function.update x j ξ) = gibbsMarginalExcept f j x := by
  simp only [gibbsMarginalExcept, Function.update_idem]
/-- Two states agreeing outside coordinate $j$ have equal leave-one-out marginals. -/
theorem gibbsMarginalExcept_congr_of_ne (f : (Fin d → E) → ℝ) {j : Fin d}
    {x z : Fin d → E} (hxz : ∀ i ≠ j, x i = z i) :
    gibbsMarginalExcept f j x = gibbsMarginalExcept f j z := by
  have hz : z = Function.update x j (z j) := by
    ext i; rcases eq_or_ne i j with rfl | hi
    · simp
    · rw [Function.update_of_ne hi, hxz i hi]
  rw [hz, gibbsMarginalExcept_update]
/-- Nonnegativity of `gibbsMarginalExcept` when $f \ge 0$. -/
theorem gibbsMarginalExcept_nonneg {f : (Fin d → E) → ℝ} (hf : ∀ y, 0 ≤ f y)
    (j : Fin d) (x : Fin d → E) : 0 ≤ gibbsMarginalExcept f j x :=
  Finset.sum_nonneg fun _ _ ↦ hf _
/-- If $f \ge 0$ everywhere and $f(x) > 0$, then $f(x_{-j}) > 0$. -/
theorem gibbsMarginalExcept_pos_of_pos {f : (Fin d → E) → ℝ} (hf : ∀ y, 0 ≤ f y)
    (j : Fin d) {x : Fin d → E} (hx : 0 < f x) : 0 < gibbsMarginalExcept f j x :=
  lt_of_lt_of_le hx (by
    simpa [gibbsMarginalExcept] using Finset.single_le_sum
      (f := fun ξ ↦ f (Function.update x j ξ)) (fun _ _ ↦ hf _) (Finset.mem_univ (x j)))
/-- Updating coordinate $j$ of the conditioning state leaves `gibbsFullCondPMF` unchanged. -/
@[simp] theorem gibbsFullCondPMF_update (f : (Fin d → E) → ℝ) (j : Fin d)
    (x : Fin d → E) (η ξ : E) :
    gibbsFullCondPMF f j (Function.update x j η) ξ = gibbsFullCondPMF f j x ξ := by
  simp only [gibbsFullCondPMF, Function.update_idem, gibbsMarginalExcept_update]
/-- Nonnegativity of `gibbsFullCondPMF` when $f \ge 0$. -/
theorem gibbsFullCondPMF_nonneg {f : (Fin d → E) → ℝ} (hf : ∀ y, 0 ≤ f y)
    (j : Fin d) (x : Fin d → E) (ξ : E) : 0 ≤ gibbsFullCondPMF f j x ξ :=
  div_nonneg (hf _) (gibbsMarginalExcept_nonneg hf j x)
/-- Normalization of `gibbsFullCondPMF` whenever $f(x_{-j}) \neq 0$. -/
theorem gibbsFullCondPMF_sum_eq_one {f : (Fin d → E) → ℝ} {j : Fin d} {x : Fin d → E}
    (hm : gibbsMarginalExcept f j x ≠ 0) : ∑ ξ : E, gibbsFullCondPMF f j x ξ = 1 := by
  simp only [gibbsFullCondPMF, ← Finset.sum_div]; exact div_self hm
end DiscreteFullConditionals

section ContinuousFullConditionals
variable {d : ℕ} {E : Type*} [MeasurableSpace E]

/-- General-measure leave-one-out marginal density $\int_E f(x^{j \leftarrow \xi})\,d\nu(\xi)$. -/
noncomputable def gibbsMarginalExceptDensity (ν : Measure E) (f : (Fin d → E) → ℝ)
    (j : Fin d) (x : Fin d → E) : ℝ :=
  ∫ ξ, f (Function.update x j ξ) ∂ν
/-- General-measure $j$-th full conditional density $f(x^{j \leftarrow \xi}) / f(x_{-j})$. -/
noncomputable def gibbsFullCondDensity (ν : Measure E) (f : (Fin d → E) → ℝ)
    (j : Fin d) (x : Fin d → E) (ξ : E) : ℝ :=
  f (Function.update x j ξ) / gibbsMarginalExceptDensity ν f j x
/-- Updating coordinate $j$ leaves `gibbsMarginalExceptDensity` unchanged. -/
@[simp] theorem gibbsMarginalExceptDensity_update (ν : Measure E) (f : (Fin d → E) → ℝ)
    (j : Fin d) (x : Fin d → E) (ξ : E) :
    gibbsMarginalExceptDensity ν f j (Function.update x j ξ) =
      gibbsMarginalExceptDensity ν f j x := by
  simp only [gibbsMarginalExceptDensity, Function.update_idem]
/-- Nonnegativity of `gibbsMarginalExceptDensity` when $f \ge 0$. -/
theorem gibbsMarginalExceptDensity_nonneg (ν : Measure E) {f : (Fin d → E) → ℝ}
    (hf : ∀ y, 0 ≤ f y) (j : Fin d) (x : Fin d → E) :
    0 ≤ gibbsMarginalExceptDensity ν f j x := integral_nonneg fun _ ↦ hf _
/-- Nonnegativity of `gibbsFullCondDensity` when $f \ge 0$. -/
theorem gibbsFullCondDensity_nonneg (ν : Measure E) {f : (Fin d → E) → ℝ}
    (hf : ∀ y, 0 ≤ f y) (j : Fin d) (x : Fin d → E) (ξ : E) :
    0 ≤ gibbsFullCondDensity ν f j x ξ :=
  div_nonneg (hf _) (gibbsMarginalExceptDensity_nonneg ν hf j x)
/-- Normalization of `gibbsFullCondDensity` whenever $f(x_{-j}) \neq 0$. -/
theorem gibbsFullCondDensity_integral_eq_one {ν : Measure E} {f : (Fin d → E) → ℝ}
    {j : Fin d} {x : Fin d → E} (hm : gibbsMarginalExceptDensity ν f j x ≠ 0) :
    ∫ ξ, gibbsFullCondDensity ν f j x ξ ∂ν = 1 := by
  simp only [gibbsFullCondDensity, integral_div]; exact div_self hm
end ContinuousFullConditionals
end FullConditionals

/-! ### Theorem 5.1: Two-Dimensional Hammersley–Clifford Theorem -/

section HammersleyClifford

/-- First marginal density $f_1(x_1) = \int_{E_2} f(x_1, x_2)\,d\mu_2(x_2)$. -/
noncomputable def bivariateMarginal₁ {E₁ E₂ : Type*} [MeasurableSpace E₂]
    (μ₂ : Measure E₂) (f : E₁ × E₂ → ℝ) (x₁ : E₁) : ℝ := ∫ x₂, f (x₁, x₂) ∂μ₂
/-- Second marginal density $f_2(x_2) = \int_{E_1} f(x_1, x_2)\,d\mu_1(x_1)$. -/
noncomputable def bivariateMarginal₂ {E₁ E₂ : Type*} [MeasurableSpace E₁]
    (μ₁ : Measure E₁) (f : E₁ × E₂ → ℝ) (x₂ : E₂) : ℝ := ∫ x₁, f (x₁, x₂) ∂μ₁
/-- Conditional density $f(x_2 \mid x_1) = f(x_1, x_2) / f_1(x_1)$. -/
noncomputable def bivariateCond₂₁ {E₁ E₂ : Type*} [MeasurableSpace E₂]
    (μ₂ : Measure E₂) (f : E₁ × E₂ → ℝ) (x₁ : E₁) (x₂ : E₂) : ℝ :=
  f (x₁, x₂) / bivariateMarginal₁ μ₂ f x₁
/-- Conditional density $f(x_1 \mid x_2) = f(x_1, x_2) / f_2(x_2)$. -/
noncomputable def bivariateCond₁₂ {E₁ E₂ : Type*} [MeasurableSpace E₁]
    (μ₁ : Measure E₁) (f : E₁ × E₂ → ℝ) (x₂ : E₂) (x₁ : E₁) : ℝ :=
  f (x₁, x₂) / bivariateMarginal₂ μ₁ f x₂

/-- Two-dimensional Hammersley–Clifford theorem (general measure case): recovers the joint
density $f(x_1, x_2)$ from its two conditionals $f(x_2 \mid x_1)$ and $f(x_1 \mid x_2)$. -/
theorem hammersleyClifford_2d {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    {μ₁ : Measure E₁} {μ₂ : Measure E₂} {f : E₁ × E₂ → ℝ} {x₁ : E₁}
    (hf₁ : 0 < bivariateMarginal₁ μ₂ f x₁) (hf_pos : ∀ y₂, 0 < f (x₁, y₂))
    (hf₂_int : ∫ y₂, bivariateMarginal₂ μ₁ f y₂ ∂μ₂ = 1) :
    (∫ y₂, bivariateCond₂₁ μ₂ f x₁ y₂ / bivariateCond₁₂ μ₁ f y₂ x₁ ∂μ₂ =
      (bivariateMarginal₁ μ₂ f x₁)⁻¹) ∧
    ∀ x₂, f (x₁, x₂) = bivariateCond₂₁ μ₂ f x₁ x₂ /
      ∫ y₂, bivariateCond₂₁ μ₂ f x₁ y₂ / bivariateCond₁₂ μ₁ f y₂ x₁ ∂μ₂ := by
  have hr (y₂ : E₂) : bivariateCond₂₁ μ₂ f x₁ y₂ / bivariateCond₁₂ μ₁ f y₂ x₁ =
      bivariateMarginal₂ μ₁ f y₂ / bivariateMarginal₁ μ₂ f x₁ := by
    simp only [bivariateCond₂₁, bivariateCond₁₂, div_div_div_eq]
    rw [mul_comm (bivariateMarginal₁ μ₂ f x₁) (f (x₁, y₂)), mul_div_mul_left _ _ (hf_pos y₂).ne']
  have hint : ∫ y₂, bivariateCond₂₁ μ₂ f x₁ y₂ / bivariateCond₁₂ μ₁ f y₂ x₁ ∂μ₂ =
      (bivariateMarginal₁ μ₂ f x₁)⁻¹ := by simp_rw [hr]; rw [integral_div, hf₂_int, one_div]
  exact ⟨hint, fun x₂ ↦ by rw [hint, bivariateCond₂₁, div_inv_eq_mul, div_mul_cancel₀ _ hf₁.ne']⟩

/-- Two-dimensional Hammersley–Clifford theorem (finite discrete case). -/
theorem hammersleyClifford_2d_fin {E₁ E₂ : Type*} [Fintype E₁] [Fintype E₂]
    {f : E₁ × E₂ → ℝ} {x₁ : E₁} (hf₁ : 0 < ∑ x₂ : E₂, f (x₁, x₂))
    (hf_pos : ∀ y₂ : E₂, 0 < f (x₁, y₂)) (hf_sum : ∑ p : E₁ × E₂, f p = 1) :
    (∑ y₂ : E₂, (f (x₁, y₂) / ∑ z₂ : E₂, f (x₁, z₂)) /
        (f (x₁, y₂) / ∑ z₁ : E₁, f (z₁, y₂)) = (∑ z₂ : E₂, f (x₁, z₂))⁻¹) ∧
    ∀ x₂ : E₂, f (x₁, x₂) = (f (x₁, x₂) / ∑ z₂ : E₂, f (x₁, z₂)) /
      ∑ y₂ : E₂, (f (x₁, y₂) / ∑ z₂ : E₂, f (x₁, z₂)) /
        (f (x₁, y₂) / ∑ z₁ : E₁, f (z₁, y₂)) := by
  have hr (y₂ : E₂) : (f (x₁, y₂) / ∑ z₂ : E₂, f (x₁, z₂)) /
      (f (x₁, y₂) / ∑ z₁ : E₁, f (z₁, y₂)) = (∑ z₁ : E₁, f (z₁, y₂)) / ∑ z₂ : E₂, f (x₁, z₂) := by
    rw [div_div_div_eq, mul_comm (∑ z₂ : E₂, f (x₁, z₂)) (f (x₁, y₂)),
      mul_div_mul_left _ _ (hf_pos y₂).ne']
  have hsum : ∑ y₂ : E₂, (f (x₁, y₂) / ∑ z₂ : E₂, f (x₁, z₂)) /
      (f (x₁, y₂) / ∑ z₁ : E₁, f (z₁, y₂)) = (∑ z₂ : E₂, f (x₁, z₂))⁻¹ := by
    simp_rw [hr]; rw [← Finset.sum_div, Finset.sum_comm, ← Fintype.sum_prod_type', hf_sum, one_div]
  exact ⟨hsum, fun x₂ ↦ by rw [hsum, div_inv_eq_mul, div_mul_cancel₀ _ hf₁.ne']⟩

end HammersleyClifford

/-! ### Theorem 5.2: Gibbs Sampler as a Metropolis–Hastings Algorithm -/

section GibbsAsMH

/-- Discrete Gibbs update as a Metropolis–Hastings move: proposing coordinate $j$ from its full
conditional p.m.f. yields acceptance probability $1$. -/
theorem gibbs_mh_acceptProb_eq_one_discrete {d : ℕ} {E : Type*} [Fintype E]
    {f : (Fin d → E) → ℝ} {j : Fin d} {x : Fin d → E} {ξ : E}
    (hfx : 0 < f x) (hfz : 0 < f (Function.update x j ξ))
    (hm : 0 < gibbsMarginalExcept f j x) :
    let z := Function.update x j ξ
    min 1 ((f z / f x) * (gibbsFullCondPMF f j z (x j) / gibbsFullCondPMF f j x ξ)) = 1 := by
  intro z
  have hback : Function.update z j (x j) = x := by simp [z, Function.update_idem]
  have hr : (f z / f x) * (gibbsFullCondPMF f j z (x j) / gibbsFullCondPMF f j x ξ) = 1 := by
    simp only [gibbsFullCondPMF, hback, z, gibbsMarginalExcept_update]
    have h1 := hfx.ne'; have h2 := hfz.ne'; have h3 := hm.ne'; field_simp
  rw [hr, min_self]

/-- General-measure Gibbs update as a Metropolis–Hastings move: proposing coordinate $j$ from its
full conditional density yields acceptance probability $1$. -/
theorem gibbs_mh_acceptProb_eq_one_density {d : ℕ} {E : Type*} [MeasurableSpace E]
    {ν : Measure E} {f : (Fin d → E) → ℝ} {j : Fin d} {x : Fin d → E} {ξ : E}
    (hfx : 0 < f x) (hfz : 0 < f (Function.update x j ξ))
    (hm : 0 < gibbsMarginalExceptDensity ν f j x) :
    let z := Function.update x j ξ
    min 1 ((f z / f x) *
      (gibbsFullCondDensity ν f j z (x j) / gibbsFullCondDensity ν f j x ξ)) = 1 := by
  intro z
  have hback : Function.update z j (x j) = x := by simp [z, Function.update_idem]
  have hr : (f z / f x) *
      (gibbsFullCondDensity ν f j z (x j) / gibbsFullCondDensity ν f j x ξ) = 1 := by
    simp only [gibbsFullCondDensity, hback, z, gibbsMarginalExceptDensity_update]
    have h1 := hfx.ne'; have h2 := hfz.ne'; have h3 := hm.ne'; field_simp
  rw [hr, min_self]

end GibbsAsMH

/-! ### Proposition 5.3: Detailed Balance and Invariance of Gibbs Transitions -/

section DiscreteDetailedBalance
variable {d : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- Discrete coordinate-$j$ Gibbs transition matrix. -/
noncomputable def gibbsCoordMatrix (f : (Fin d → E) → ℝ) (j : Fin d) :
    Matrix (Fin d → E) (Fin d → E) ℝ :=
  fun x z ↦ if ∀ i ≠ j, x i = z i then gibbsFullCondPMF f j x (z j) else 0
/-- Entrywise evaluation of `gibbsCoordMatrix`. -/
theorem gibbsCoordMatrix_apply (f : (Fin d → E) → ℝ) (j : Fin d) (x z : Fin d → E) :
    gibbsCoordMatrix f j x z =
      if ∀ i ≠ j, x i = z i then gibbsFullCondPMF f j x (z j) else 0 := rfl
/-- Entry of `gibbsCoordMatrix` at a single-coordinate update $z = x^{j \leftarrow \xi}$. -/
@[simp] theorem gibbsCoordMatrix_update (f : (Fin d → E) → ℝ) (j : Fin d)
    (x : Fin d → E) (ξ : E) :
    gibbsCoordMatrix f j x (Function.update x j ξ) = gibbsFullCondPMF f j x ξ := by
  have hne : ∀ i ≠ j, x i = Function.update x j ξ i :=
    fun i hi ↦ (Function.update_of_ne hi ξ x).symm
  rw [gibbsCoordMatrix_apply]; split_ifs; simp
/-- Entrywise nonnegativity of `gibbsCoordMatrix` when $f \ge 0$. -/
theorem gibbsCoordMatrix_nonneg {f : (Fin d → E) → ℝ} (hf : ∀ y, 0 ≤ f y)
    (j : Fin d) (x z : Fin d → E) : 0 ≤ gibbsCoordMatrix f j x z := by
  rw [gibbsCoordMatrix_apply]; split_ifs
  · exact gibbsFullCondPMF_nonneg hf j x (z j)
  · exact le_rfl
/-- Row-stochasticity of `gibbsCoordMatrix` when $f \ge 0$ and $f(x_{-j}) > 0$. -/
theorem isStochasticMatrix_gibbsCoordMatrix {f : (Fin d → E) → ℝ} (j : Fin d)
    (hf : ∀ y, 0 ≤ f y) (hm : ∀ x, 0 < gibbsMarginalExcept f j x) :
    IsStochasticMatrix (gibbsCoordMatrix f j) := by
  refine (isStochasticMatrix_iff _).mpr ⟨gibbsCoordMatrix_nonneg hf j, fun x ↦ ?_⟩
  simp only [gibbsCoordMatrix_apply, ← Finset.sum_filter]
  have hbij : ∑ z ∈ Finset.univ.filter (fun z : Fin d → E ↦ ∀ i ≠ j, x i = z i),
      gibbsFullCondPMF f j x (z j) = ∑ ξ : E, gibbsFullCondPMF f j x ξ := by
    symm; refine Finset.sum_nbij' (fun ξ ↦ Function.update x j ξ) (fun z ↦ z j)
      (fun ξ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ by simp [hi]⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ by simp) (fun z hz ↦ by
        ext i; rcases eq_or_ne i j with rfl | hi
        · simp
        · rw [Function.update_of_ne hi, (Finset.mem_filter.mp hz).2 i hi]) (fun _ _ ↦ by simp)
  rw [hbij, gibbsFullCondPMF_sum_eq_one (hm x).ne']
/-- Detailed balance of `gibbsCoordMatrix f j` with respect to $f$. -/
theorem gibbsCoordMatrix_detailedBalance (f : (Fin d → E) → ℝ) (j : Fin d) :
    IsReversibleMeasure (gibbsCoordMatrix f j) f := by
  rw [isReversibleMeasure_iff]; intro x z; simp only [gibbsCoordMatrix_apply]
  have hupd : ∀ {u v : Fin d → E}, (∀ i ≠ j, u i = v i) → Function.update u j (v j) = v := by
    intro u v huv; ext i; rcases eq_or_ne i j with rfl | hi
    · simp
    · rw [Function.update_of_ne hi, huv i hi]
  split_ifs with hxz hzx hzx
  · rw [gibbsFullCondPMF, gibbsFullCondPMF, hupd hxz, hupd hzx,
      gibbsMarginalExcept_congr_of_ne f hxz]; ring
  · exact absurd (fun i hi ↦ (hxz i hi).symm) hzx
  · exact absurd (fun i hi ↦ (hzx i hi).symm) hxz
  · ring
/-- Invariance of $f$ under the coordinate-$j$ Gibbs transition matrix: $f P_j = f$. -/
theorem gibbsCoordMatrix_invariant {f : (Fin d → E) → ℝ} (j : Fin d)
    (hf : ∀ y, 0 ≤ f y) (hm : ∀ x, 0 < gibbsMarginalExcept f j x) :
    f ᵥ* gibbsCoordMatrix f j = f :=
  detailedBalance_implies_stationary_matrix (isStochasticMatrix_gibbsCoordMatrix j hf hm)
    (gibbsCoordMatrix_detailedBalance f j)

/-- Sequential-sweep discrete Gibbs transition matrix updating coordinates $0, \ldots, d - 1$. -/
noncomputable def gibbsSweepMatrix (f : (Fin d → E) → ℝ) : Matrix (Fin d → E) (Fin d → E) ℝ :=
  (List.finRange d).foldl (fun M j ↦ M * gibbsCoordMatrix f j) 1
private lemma foldl_gibbsCoordMatrix_nonneg {f : (Fin d → E) → ℝ} (hf : ∀ y, 0 ≤ f y)
    (l : List (Fin d)) (M : Matrix (Fin d → E) (Fin d → E) ℝ) (hM : ∀ x z, 0 ≤ M x z) :
    ∀ x z, 0 ≤ (l.foldl (fun A j ↦ A * gibbsCoordMatrix f j) M) x z := by
  induction l generalizing M with
  | nil => exact hM
  | cons j js ih =>
    exact ih _ fun x z ↦ Finset.sum_nonneg fun y _ ↦
      mul_nonneg (hM x y) (gibbsCoordMatrix_nonneg hf j y z)
/-- Row-stochasticity of `gibbsSweepMatrix` when $f \ge 0$ and all $f(x_{-j}) > 0$. -/
theorem isStochasticMatrix_gibbsSweepMatrix {f : (Fin d → E) → ℝ}
    (hf : ∀ y, 0 ≤ f y) (hm : ∀ j x, 0 < gibbsMarginalExcept f j x) :
    IsStochasticMatrix (gibbsSweepMatrix f) := by
  suffices ∀ (l : List (Fin d)) (M : Matrix (Fin d → E) (Fin d → E) ℝ), IsStochasticMatrix M →
      IsStochasticMatrix (l.foldl (fun A j ↦ A * gibbsCoordMatrix f j) M) from
    this (List.finRange d) 1 isStochasticMatrix_one
  intro l; induction l with
  | nil => exact fun _ hM ↦ hM
  | cons j js ih =>
    exact fun M hM ↦ ih _ (hM.mul (isStochasticMatrix_gibbsCoordMatrix j hf (hm j)))
/-- Invariance of $f$ under one full sequential Gibbs sweep: $f P_{\mathrm{GS}} = f$. -/
theorem gibbsSweepMatrix_invariant {f : (Fin d → E) → ℝ}
    (hf : ∀ y, 0 ≤ f y) (hm : ∀ j x, 0 < gibbsMarginalExcept f j x) :
    f ᵥ* gibbsSweepMatrix f = f := by
  suffices ∀ (l : List (Fin d)) (M : Matrix (Fin d → E) (Fin d → E) ℝ), f ᵥ* M = f →
      f ᵥ* (l.foldl (fun A j ↦ A * gibbsCoordMatrix f j) M) = f from
    this (List.finRange d) 1 (Matrix.vecMul_one f)
  intro l; induction l with
  | nil => exact fun _ hM ↦ hM
  | cons j js ih =>
    exact fun M hM ↦ ih _
      (by rw [← Matrix.vecMul_vecMul, hM, gibbsCoordMatrix_invariant j hf (hm j)])
end DiscreteDetailedBalance

section ContinuousDetailedBalance
variable {d : ℕ} {E : Type*} [MeasurableSpace E]

private lemma measurable_update_prod (j : Fin d) :
    Measurable (fun p : (Fin d → E) × E ↦ Function.update p.1 j p.2) :=
  Measurable.of_eval fun i ↦ by
    by_cases hi : i = j
    · subst hi; simpa using measurable_snd
    · simp only [Function.update_of_ne hi]; exact (measurable_pi_apply i).comp measurable_fst
private lemma measurable_update_at (j : Fin d) (x : Fin d → E) :
    Measurable (Function.update x j) :=
  (measurable_update_prod j).comp (measurable_const.prodMk measurable_id)
private lemma measurable_uncurry_gibbsFullCondDensity {ν : Measure E} [SFinite ν]
    {f : (Fin d → E) → ℝ} (hf : Measurable f) (j : Fin d) :
    Measurable (Function.uncurry (gibbsFullCondDensity ν f j)) :=
  (hf.comp (measurable_update_prod j)).div
    (((hf.comp (measurable_update_prod j)).stronglyMeasurable.integral_prod_right'.measurable).comp
      measurable_fst)

/-- General-measure coordinate-$j$ Gibbs transition kernel. -/
noncomputable def gibbsCoordKernel (ν : Measure E) [SFinite ν]
    (f : (Fin d → E) → ℝ) (j : Fin d) : Kernel (Fin d → E) (Fin d → E) :=
  (Kernel.id ×ₖ Kernel.withDensity (Kernel.const (Fin d → E) ν)
    (fun x ξ ↦ (Real.toNNReal (gibbsFullCondDensity ν f j x ξ) : ℝ≥0∞))).map
    (fun p : (Fin d → E) × E ↦ Function.update p.1 j p.2)
/-- Pointwise evaluation of `gibbsCoordKernel` as pushforward of the $j$-th full conditional. -/
theorem gibbsCoordKernel_apply {ν : Measure E} [SFinite ν] {f : (Fin d → E) → ℝ}
    (hf : Measurable f) (j : Fin d) (x : Fin d → E) :
    gibbsCoordKernel ν f j x =
      (ν.withDensity (fun ξ ↦ ENNReal.ofReal (gibbsFullCondDensity ν f j x ξ))).map
        (Function.update x j) := by
  have hfc := (measurable_uncurry_gibbsFullCondDensity (ν := ν) hf j).ennreal_ofReal
  ext A hA
  rw [gibbsCoordKernel, Kernel.map_apply' _ (measurable_update_prod j) x hA, Kernel.prod_apply,
    Kernel.id_apply, Kernel.withDensity_apply _ hfc, Kernel.const_apply,
    Measure.prod_apply (measurable_update_prod j hA),
    lintegral_dirac' _ (measurable_measure_prodMk_left (measurable_update_prod j hA)),
    Measure.map_apply (measurable_update_at j x) hA]; rfl
/-- Lebesgue integral evaluation against `gibbsCoordKernel`. -/
theorem lintegral_gibbsCoordKernel {ν : Measure E} [SFinite ν] {f : (Fin d → E) → ℝ}
    (hf : Measurable f) (j : Fin d) (x : Fin d → E) {g : (Fin d → E) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂(gibbsCoordKernel ν f j x) =
      ∫⁻ ξ, ENNReal.ofReal (gibbsFullCondDensity ν f j x ξ) * g (Function.update x j ξ) ∂ν := by
  have hfc_x : Measurable (fun ξ ↦ ENNReal.ofReal (gibbsFullCondDensity ν f j x ξ)) :=
    ((measurable_uncurry_gibbsFullCondDensity (ν := ν) hf j).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [gibbsCoordKernel_apply hf j x, lintegral_map hg (measurable_update_at j x)]
  exact lintegral_withDensity_eq_lintegral_mul _ hfc_x (hg.comp (measurable_update_at j x))
/-- `gibbsCoordKernel` is Markov when $f \ge 0$ has integrable slices with $f(x_{-j}) > 0$. -/
theorem isMarkovKernel_gibbsCoordKernel {ν : Measure E} [SFinite ν] {f : (Fin d → E) → ℝ}
    (hf : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x) (j : Fin d)
    (hint : ∀ x, Integrable (fun ξ ↦ f (Function.update x j ξ)) ν)
    (hm : ∀ x, 0 < gibbsMarginalExceptDensity ν f j x) :
    IsMarkovKernel (gibbsCoordKernel ν f j) := ⟨fun x ↦ ⟨by
  rw [show gibbsCoordKernel ν f j x Set.univ = ∫⁻ _, (1 : ℝ≥0∞) ∂(gibbsCoordKernel ν f j x) by simp,
    lintegral_gibbsCoordKernel hf j x measurable_const]
  simp only [mul_one]
  rw [← ofReal_integral_eq_lintegral_ofReal (f := gibbsFullCondDensity ν f j x)
      ((hint x).div_const _) (ae_of_all _ (gibbsFullCondDensity_nonneg ν hf_nonneg j x)),
    gibbsFullCondDensity_integral_eq_one (hm x).ne', ENNReal.ofReal_one]⟩⟩

private noncomputable def splitCoordEquiv (j : Fin d) :
    (Fin d → E) ≃ᵐ E × ({k : Fin d // k ≠ j} → E) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d ↦ E) (· = j)).trans
    ((MeasurableEquiv.funUnique {k : Fin d // k = j} E).prodCongr (MeasurableEquiv.refl _))
private lemma splitCoordEquiv_symm_apply (j : Fin d) (a : E) (y : {k : Fin d // k ≠ j} → E)
    (k : Fin d) :
    (splitCoordEquiv (E := E) j).symm (a, y) k = if h : k = j then a else y ⟨k, h⟩ := by
  change (Equiv.piEquivPiSubtypeProd (· = j) (fun _ : Fin d ↦ E)).symm (fun _ ↦ a, y) k = _
  by_cases hk : k = j <;> simp [Equiv.piEquivPiSubtypeProd_symm_apply, hk]
private lemma update_splitCoordEquiv_symm (j : Fin d) (a ξ : E) (y : {k : Fin d // k ≠ j} → E) :
    Function.update ((splitCoordEquiv (E := E) j).symm (a, y)) j ξ =
      (splitCoordEquiv (E := E) j).symm (ξ, y) := by
  ext k; by_cases hk : k = j
  · subst hk; simp [splitCoordEquiv_symm_apply]
  · simp [splitCoordEquiv_symm_apply, hk]
private lemma measurePreserving_splitCoordEquiv_symm (ν : Measure E) [SigmaFinite ν] (j : Fin d) :
    MeasurePreserving (splitCoordEquiv (E := E) j).symm
      (ν.prod (Measure.pi fun _ : {k : Fin d // k ≠ j} ↦ ν)) (Measure.pi fun _ : Fin d ↦ ν) := by
  set e := (splitCoordEquiv (E := E) j).symm
  refine ⟨e.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  have hpre : e ⁻¹' Set.univ.pi s = s j ×ˢ Set.univ.pi (fun k : {k : Fin d // k ≠ j} ↦ s k.1) := by
    ext ⟨a, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, e,
      splitCoordEquiv_symm_apply]
    refine ⟨fun h ↦ ⟨by simpa using h j, fun k ↦ by simpa [k.2] using h k.1⟩, fun ⟨hj, hk⟩ k ↦ ?_⟩
    by_cases h : k = j
    · subst h; simpa using hj
    · simpa [h] using hk ⟨k, h⟩
  rw [e.map_apply, hpre, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ (fun k : Fin d ↦ ν (s k)) (Finset.mem_univ j)]
  congr 1; exact (Finset.prod_subtype (Finset.univ.erase j) (p := (· ≠ j))
    (fun _ ↦ by simp) (fun k ↦ ν (s k))).symm

/-- Measure-theoretic detailed balance (Proposition 5.3): `gibbsCoordKernel ν f j` is reversible
with respect to $\pi = \nu^{\otimes d}.\mathrm{withDensity}(f)$. -/
theorem gibbsCoordKernel_isReversible {ν : Measure E} [SigmaFinite ν] {f : (Fin d → E) → ℝ}
    (hf : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x) (j : Fin d) :
    (gibbsCoordKernel ν f j).IsReversible
      ((Measure.pi fun _ : Fin d ↦ ν).withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  intro A B hA hB
  set μ : Measure (Fin d → E) := Measure.pi fun _ : Fin d ↦ ν
  set μ' : Measure ({k : Fin d // k ≠ j} → E) := Measure.pi fun _ : {k : Fin d // k ≠ j} ↦ ν
  set e := splitCoordEquiv (E := E) j
  let M : ({k : Fin d // k ≠ j} → E) → ℝ := fun y ↦ ∫ ξ, f (e.symm (ξ, y)) ∂ν
  have heval (S T : Set (Fin d → E)) (hS : MeasurableSet S) (hT : MeasurableSet T) :
      ∫⁻ x in S, gibbsCoordKernel ν f j x T ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) =
        ∫⁻ y, ∫⁻ a, ∫⁻ b, S.indicator (1 : (Fin d → E) → ℝ≥0∞) (e.symm (a, y)) *
          T.indicator (1 : (Fin d → E) → ℝ≥0∞) (e.symm (b, y)) *
          ENNReal.ofReal (f (e.symm (a, y)) * (f (e.symm (b, y)) / M y)) ∂ν ∂ν ∂μ' := by
    rw [restrict_withDensity hS, lintegral_withDensity_eq_lintegral_mul (μ.restrict S)
        hf.ennreal_ofReal ((gibbsCoordKernel ν f j).measurable_coe hT), ← lintegral_indicator hS,
      ← (measurePreserving_splitCoordEquiv_symm ν j).lintegral_comp_emb e.symm.measurableEmbedding,
      lintegral_prod_symm]
    swap
    · exact (((hf.ennreal_ofReal.mul
        ((gibbsCoordKernel ν f j).measurable_coe hT)).indicator hS).comp
        e.symm.measurable).aemeasurable
    refine lintegral_congr fun y ↦ lintegral_congr fun a ↦ ?_
    have hmy : Measurable (fun b : E ↦ e.symm (b, y)) :=
      e.symm.measurable.comp (measurable_id.prodMk measurable_const)
    have hT_ind : gibbsCoordKernel ν f j (e.symm (a, y)) T =
        ∫⁻ b, T.indicator (1 : (Fin d → E) → ℝ≥0∞) (e.symm (b, y)) *
          ENNReal.ofReal (f (e.symm (b, y)) / M y) ∂ν := by
      rw [← lintegral_indicator_one hT, lintegral_gibbsCoordKernel hf j (e.symm (a, y))
        (g := T.indicator 1) (measurable_const.indicator hT)]
      exact lintegral_congr fun b ↦ by
        simp only [gibbsFullCondDensity, gibbsMarginalExceptDensity, M, e,
          update_splitCoordEquiv_symm, mul_comm]
    have hind : S.indicator ((fun x ↦ ENNReal.ofReal (f x)) * fun x ↦ gibbsCoordKernel ν f j x T)
        (e.symm (a, y)) = S.indicator (1 : (Fin d → E) → ℝ≥0∞) (e.symm (a, y)) *
          ENNReal.ofReal (f (e.symm (a, y))) * gibbsCoordKernel ν f j (e.symm (a, y)) T := by
      by_cases h : e.symm (a, y) ∈ S <;> simp [h]
    rw [hind, hT_ind, ← lintegral_const_mul]
    swap
    · exact ((measurable_const.indicator hT).comp hmy).mul
        (((hf.comp hmy).div measurable_const).ennreal_ofReal)
    refine lintegral_congr fun b ↦ ?_
    rw [mul_assoc, mul_left_comm (ENNReal.ofReal (f (e.symm (a, y)))), ← mul_assoc,
      ← ENNReal.ofReal_mul (hf_nonneg _)]
  rw [heval A B hA hB, heval B A hB hA]
  refine lintegral_congr fun y ↦ ?_
  have hfa : Measurable (fun p : E × E ↦ e.symm (p.1, y)) :=
    e.symm.measurable.comp (measurable_fst.prodMk measurable_const)
  have hfb : Measurable (fun p : E × E ↦ e.symm (p.2, y)) :=
    e.symm.measurable.comp (measurable_snd.prodMk measurable_const)
  have hsw : Measurable (Function.uncurry fun a b : E ↦
      A.indicator (1 : (Fin d → E) → ℝ≥0∞) (e.symm (a, y)) *
      B.indicator (1 : (Fin d → E) → ℝ≥0∞) (e.symm (b, y)) *
      ENNReal.ofReal (f (e.symm (a, y)) * (f (e.symm (b, y)) / M y))) :=
    (((measurable_const.indicator hA).comp hfa).mul ((measurable_const.indicator hB).comp hfb)).mul
      (((hf.comp hfa).mul ((hf.comp hfb).div measurable_const)).ennreal_ofReal)
  rw [lintegral_lintegral_swap hsw.aemeasurable]
  refine lintegral_congr fun b ↦ lintegral_congr fun a ↦ ?_
  rw [show f (e.symm (a, y)) * (f (e.symm (b, y)) / M y) =
    f (e.symm (b, y)) * (f (e.symm (a, y)) / M y) by ring]; ring

/-- Invariance of the target density measure under each coordinate-$j$ Gibbs kernel. -/
theorem gibbsCoordKernel_invariant {ν : Measure E} [SigmaFinite ν] {f : (Fin d → E) → ℝ}
    (hf : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x) (j : Fin d)
    (hint : ∀ x, Integrable (fun ξ ↦ f (Function.update x j ξ)) ν)
    (hm : ∀ x, 0 < gibbsMarginalExceptDensity ν f j x) :
    (gibbsCoordKernel ν f j).Invariant
      ((Measure.pi fun _ : Fin d ↦ ν).withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  have _ := isMarkovKernel_gibbsCoordKernel hf hf_nonneg j hint hm
  exact detailedBalance_implies_invariant (gibbsCoordKernel_isReversible hf hf_nonneg j)

/-- Sequential-sweep continuous Gibbs kernel updating coordinates $0, \ldots, d - 1$. -/
noncomputable def gibbsSweepKernel (ν : Measure E) [SFinite ν]
    (f : (Fin d → E) → ℝ) : Kernel (Fin d → E) (Fin d → E) :=
  (List.finRange d).foldl (fun κ j ↦ gibbsCoordKernel ν f j ∘ₖ κ) Kernel.id
/-- `gibbsSweepKernel` is Markov when $f \ge 0$ has integrable slices with $f(x_{-j}) > 0$. -/
theorem isMarkovKernel_gibbsSweepKernel {ν : Measure E} [SFinite ν] {f : (Fin d → E) → ℝ}
    (hf : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hint : ∀ j x, Integrable (fun ξ ↦ f (Function.update x j ξ)) ν)
    (hm : ∀ j x, 0 < gibbsMarginalExceptDensity ν f j x) :
    IsMarkovKernel (gibbsSweepKernel ν f) := by
  suffices ∀ (l : List (Fin d)) (κ : Kernel (Fin d → E) (Fin d → E)), IsMarkovKernel κ →
      IsMarkovKernel (l.foldl (fun η j ↦ gibbsCoordKernel ν f j ∘ₖ η) κ) from
    this (List.finRange d) Kernel.id inferInstance
  intro l; induction l with
  | nil => exact fun _ hκ ↦ hκ
  | cons j js ih =>
    intro κ _; have _ := isMarkovKernel_gibbsCoordKernel hf hf_nonneg j (hint j) (hm j)
    exact ih _ inferInstance
/-- Invariance of the target density measure under one full sequential Gibbs sweep. -/
theorem gibbsSweepKernel_invariant {ν : Measure E} [SigmaFinite ν] {f : (Fin d → E) → ℝ}
    (hf : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hint : ∀ j x, Integrable (fun ξ ↦ f (Function.update x j ξ)) ν)
    (hm : ∀ j x, 0 < gibbsMarginalExceptDensity ν f j x) :
    (gibbsSweepKernel ν f).Invariant
      ((Measure.pi fun _ : Fin d ↦ ν).withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  suffices ∀ (l : List (Fin d)) (κ : Kernel (Fin d → E) (Fin d → E)),
      κ.Invariant ((Measure.pi fun _ : Fin d ↦ ν).withDensity (fun x ↦ ENNReal.ofReal (f x))) →
      (l.foldl (fun η j ↦ gibbsCoordKernel ν f j ∘ₖ η) κ).Invariant
        ((Measure.pi fun _ : Fin d ↦ ν).withDensity (fun x ↦ ENNReal.ofReal (f x))) from
    this (List.finRange d) Kernel.id Measure.id_comp
  intro l; induction l with
  | nil => exact fun _ hκ ↦ hκ
  | cons j js ih =>
    exact fun κ hκ ↦ ih _ ((gibbsCoordKernel_invariant hf hf_nonneg j (hint j) (hm j)).comp hκ)
end ContinuousDetailedBalance

/-! ### Example 5.2: Two-Dimensional Slice Sampler -/

section SliceSampler

/-- Joint slice-sampler density $f(x, u) = \mathbf{1}_{\{0 < u < f(x)\}}$ on $\mathbb{R}^2$. -/
noncomputable def sliceJointDensity (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 < p.2 ∧ p.2 < f p.1 then 1 else 0
/-- Marginalizing `sliceJointDensity f (x, u)` over $u \in \mathbb{R}$ recovers $f(x)$. -/
theorem sliceJointDensity_xMarginal {f : ℝ → ℝ} {x : ℝ} (hfx : 0 ≤ f x) :
    ∫ u : ℝ, sliceJointDensity f (x, u) = f x := by
  have hind : (fun u : ℝ ↦ sliceJointDensity f (x, u)) = (Set.Ioo (0 : ℝ) (f x)).indicator 1 := by
    ext u; simp [sliceJointDensity, Set.indicator, Set.mem_Ioo]
  rw [hind, integral_indicator_one measurableSet_Ioo, Measure.real, Real.volume_Ioo,
    sub_zero, ENNReal.toReal_ofReal hfx]
/-- Given $f(x) > 0$, the conditional density of $u \mid x$ is $\mathrm{Uniform}(0, f(x))$. -/
theorem sliceJointDensity_uConditional {f : ℝ → ℝ} {x : ℝ} (hfx : 0 < f x) :
    (∀ u : ℝ, sliceJointDensity f (x, u) / (∫ v : ℝ, sliceJointDensity f (x, v)) =
      if 0 < u ∧ u < f x then (f x)⁻¹ else 0) ∧
    (∫ u : ℝ, sliceJointDensity f (x, u) / (∫ v : ℝ, sliceJointDensity f (x, v)) = 1) := by
  refine ⟨fun u ↦ ?_, by rw [integral_div, sliceJointDensity_xMarginal hfx.le, div_self hfx.ne']⟩
  rw [sliceJointDensity_xMarginal hfx.le, sliceJointDensity]; split_ifs <;> simp [one_div]
end SliceSampler

/-! ### Lemma 5.4 (Positivity Condition) and Example 5.3 (Reducible Two-Square Gibbs Sampler) -/

section PositivityAndReducibility

section DiscretePositivity
variable {d : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- Discrete univariate $i$-th marginal $f_i(a) = \sum_{x : x_i = a} f(x)$. -/
def gibbsCoordMarginal (f : (Fin d → E) → ℝ) (i : Fin d) (a : E) : ℝ :=
  ∑ x : Fin d → E, if x i = a then f x else 0
/-- If $f \ge 0$ everywhere and $f(x) > 0$, then every univariate marginal $f_i(x_i) > 0$. -/
theorem gibbsCoordMarginal_pos_of_pos {f : (Fin d → E) → ℝ} (hf : ∀ y, 0 ≤ f y)
    {x : Fin d → E} (hx : 0 < f x) (i : Fin d) : 0 < gibbsCoordMarginal f i (x i) :=
  lt_of_lt_of_le hx (by
    simpa [gibbsCoordMarginal] using Finset.single_le_sum
      (f := fun y : Fin d → E ↦ if y i = x i then f y else 0)
      (fun y _ ↦ by split_ifs <;> [exact hf y; exact le_rfl]) (Finset.mem_univ x))
/-- Positivity condition implies one-sweep irreducibility (discrete Lemma 5.4). -/
theorem gibbsSweepMatrix_pos_of_positivityCondition {f : (Fin d → E) → ℝ} (hf : ∀ y, 0 ≤ f y)
    (hpos : ∀ y, (∀ i : Fin d, 0 < gibbsCoordMarginal f i (y i)) → 0 < f y)
    {x z : Fin d → E} (hx : 0 < f x) (hz : 0 < f z) : 0 < gibbsSweepMatrix f x z := by
  let w : ℕ → (Fin d → E) := fun k i ↦ if i.val < k then z i else x i
  have hw_pos (k : ℕ) : 0 < f (w k) := hpos (w k) fun i ↦ by
    simp only [w]; split_ifs
    · exact gibbsCoordMarginal_pos_of_pos hf hz i
    · exact gibbsCoordMarginal_pos_of_pos hf hx i
  have hstep : ∀ k : ℕ, k ≤ d → 0 < (((List.finRange d).take k).foldl
      (fun M j ↦ M * gibbsCoordMatrix f j) (1 : Matrix (Fin d → E) (Fin d → E) ℝ)) x (w k) := by
    intro k hk; induction k with
    | zero => simp [show w 0 = x by ext i; simp [w]]
    | succ k ih =>
      have hk' : k < d := hk
      have htake : (List.finRange d).take (k + 1) = (List.finRange d).take k ++ [⟨k, hk'⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hk']), List.getElem_finRange]; rfl
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, Matrix.mul_apply]
      set Mk := ((List.finRange d).take k).foldl (fun M j ↦ M * gibbsCoordMatrix f j)
        (1 : Matrix (Fin d → E) (Fin d → E) ℝ)
      have hMk : ∀ u v, 0 ≤ Mk u v := foldl_gibbsCoordMatrix_nonneg hf _ 1 fun u v ↦ by
        by_cases huv : u = v <;> simp [Matrix.one_apply, huv]
      have hw_upd : w (k + 1) = Function.update (w k) ⟨k, hk'⟩ (z ⟨k, hk'⟩) := by
        ext i; by_cases hi : i = ⟨k, hk'⟩
        · subst hi; simp [w]
        · have : i.val ≠ k := fun h ↦ hi (Fin.ext h)
          have hlt : i.val < k + 1 ↔ i.val < k := by omega
          simp [Function.update_of_ne hi, w, hlt]
      have hc : 0 < gibbsCoordMatrix f ⟨k, hk'⟩ (w k) (w (k + 1)) := by
        rw [hw_upd, gibbsCoordMatrix_update, gibbsFullCondPMF, ← hw_upd]
        exact div_pos (hw_pos (k + 1)) (gibbsMarginalExcept_pos_of_pos hf ⟨k, hk'⟩ (hw_pos k))
      exact lt_of_lt_of_le (mul_pos (ih (Nat.le_of_succ_le hk)) hc) (Finset.single_le_sum
        (fun y _ ↦ mul_nonneg (hMk x y) (gibbsCoordMatrix_nonneg hf ⟨k, hk'⟩ y (w (k + 1))))
        (Finset.mem_univ (w k)))
  have hwd : w d = z := by ext i; simp [w, i.isLt]
  simpa [gibbsSweepMatrix, List.take_of_length_le (by simp : (List.finRange d).length ≤ d), hwd]
    using hstep d le_rfl
end DiscretePositivity

section ContinuousPositivity
variable {d : ℕ} {E : Type*} [MeasurableSpace E]

/-- General-measure univariate $i$-th marginal density
$f_i(a) = \int_{E^{d-1}} f(x^{i \leftarrow a})\,d\nu^{\otimes (d-1)}$. -/
noncomputable def gibbsCoordMarginalDensity (ν : Measure E) (f : (Fin d → E) → ℝ)
    (i : Fin d) (a : E) : ℝ :=
  ∫ y : {k : Fin d // k ≠ i} → E,
    f (fun k ↦ if h : k = i then a else y ⟨k, h⟩) ∂(Measure.pi fun _ ↦ ν)
private lemma gibbsCoordMarginalDensity_eq_split (ν : Measure E) (f : (Fin d → E) → ℝ)
    (i : Fin d) (a : E) : gibbsCoordMarginalDensity ν f i a = ∫ y : {k : Fin d // k ≠ i} → E,
      f ((splitCoordEquiv (E := E) i).symm (a, y)) ∂(Measure.pi fun _ ↦ ν) :=
  integral_congr_ae (ae_of_all _ fun y ↦
    congrArg f (funext fun k ↦ (splitCoordEquiv_symm_apply i a y k).symm))
private lemma measurable_gibbsCoordMarginalDensity {ν : Measure E} [SigmaFinite ν]
    {f : (Fin d → E) → ℝ} (hf : Measurable f) (i : Fin d) :
    Measurable (gibbsCoordMarginalDensity ν f i) := by
  rw [funext (gibbsCoordMarginalDensity_eq_split ν f i)]
  exact (hf.comp (splitCoordEquiv (E := E) i).symm.measurable).stronglyMeasurable
    |>.integral_prod_right'.measurable
private def splicePrefix (k : ℕ) (x : Fin d → E) (u : Fin k → E) : Fin d → E :=
  fun i ↦ if h : i.val < k then u ⟨i.val, h⟩ else x i
private lemma measurable_splicePrefix (k : ℕ) (x : Fin d → E) : Measurable (splicePrefix k x) :=
  Measurable.of_eval fun i ↦ by
    by_cases h : i.val < k
    · simpa [splicePrefix, h] using measurable_pi_apply (⟨i.val, h⟩ : Fin k)
    · simp [splicePrefix, h]
private noncomputable def sweepDensityWeight (ν : Measure E) (f : (Fin d → E) → ℝ)
    (x : Fin d → E) : (k : ℕ) → k ≤ d → (Fin k → E) → ℝ≥0∞
  | 0, _, _ => 1
  | k + 1, hk, u => sweepDensityWeight ν f x k (Nat.le_of_succ_le hk) (fun i ↦ u i.castSucc) *
      ENNReal.ofReal (gibbsFullCondDensity ν f ⟨k, hk⟩
        (splicePrefix k x (fun i ↦ u i.castSucc)) (u (Fin.last k)))
private lemma measurable_sweepDensityWeight {ν : Measure E} [SFinite ν]
    {f : (Fin d → E) → ℝ} (hf : Measurable f) (x : Fin d → E) (k : ℕ) (hk : k ≤ d) :
    Measurable (sweepDensityWeight ν f x k hk) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hinit : Measurable (fun u : Fin (k + 1) → E ↦ fun i : Fin k ↦ u i.castSucc) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc
    exact ((ih (Nat.le_of_succ_le hk)).comp hinit).mul
      (((measurable_uncurry_gibbsFullCondDensity hf ⟨k, hk⟩).comp
        (((measurable_splicePrefix k x).comp hinit).prodMk
          (measurable_pi_apply (Fin.last k)))).ennreal_ofReal)
private lemma lintegral_partialSweep {ν : Measure E} [SigmaFinite ν] {f : (Fin d → E) → ℝ}
    (hf : Measurable f) (x : Fin d → E) (k : ℕ) (hk : k ≤ d) {g : (Fin d → E) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ z, g z ∂(((List.finRange d).take k).foldl
        (fun κ j ↦ gibbsCoordKernel ν f j ∘ₖ κ) Kernel.id x) =
      ∫⁻ u : Fin k → E,
        sweepDensityWeight ν f x k hk u * g (splicePrefix k x u) ∂(Measure.pi fun _ ↦ ν) := by
  induction k generalizing g with
  | zero =>
    have hsp : ∀ u : Fin 0 → E, splicePrefix 0 x u = x := fun u ↦ by ext i; simp [splicePrefix]
    simp [sweepDensityWeight, hsp, Kernel.id_apply, lintegral_dirac' _ hg]
  | succ k ih =>
    have hk' : k < d := hk
    have htake : (List.finRange d).take (k + 1) = (List.finRange d).take k ++ [⟨k, hk'⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp [hk']), List.getElem_finRange]; rfl
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, Kernel.comp_apply,
      Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable,
      ih (Nat.le_of_succ_le hk) hg.lintegral_kernel]
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ν) (Fin.last k)).symm
    set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ E) (Fin.last k)).symm
    rw [← hmp.lintegral_comp_emb e.measurableEmbedding, lintegral_prod_symm]
    swap
    · exact (((measurable_sweepDensityWeight hf x (k + 1) hk).mul
        (hg.comp (measurable_splicePrefix (k + 1) x))).comp e.measurable).aemeasurable
    refine lintegral_congr fun u ↦ ?_
    rw [lintegral_gibbsCoordKernel hf ⟨k, hk'⟩ (splicePrefix k x u) hg, ← lintegral_const_mul]
    swap
    · exact (((measurable_uncurry_gibbsFullCondDensity hf ⟨k, hk'⟩).comp
        (measurable_const.prodMk measurable_id)).ennreal_ofReal).mul
        (hg.comp (measurable_update_at ⟨k, hk'⟩ (splicePrefix k x u)))
    refine lintegral_congr fun ξ ↦ ?_
    have he_cast : (fun i : Fin k ↦ e (ξ, u) i.castSucc) = u := by ext i; simp [e]
    have he_last : e (ξ, u) (Fin.last k) = ξ :=
      Fin.insertNth_apply_same (α := fun _ : Fin (k + 1) ↦ E) (Fin.last k) ξ u
    have hsp_eq : splicePrefix (k + 1) x (e (ξ, u)) =
        Function.update (splicePrefix k x u) ⟨k, hk'⟩ ξ := by
      ext i; by_cases hi : i = ⟨k, hk'⟩
      · subst hi; simp only [splicePrefix, Nat.lt_succ_self, ↓reduceDIte, Function.update_self]
        exact he_last
      · have : i.val ≠ k := fun h ↦ hi (Fin.ext h)
        by_cases hik : i.val < k
        · simpa [splicePrefix, hik, Nat.lt_succ_of_lt hik, Function.update_of_ne hi]
            using congrFun he_cast ⟨i.val, hik⟩
        · simp [splicePrefix, hik, show ¬ i.val < k + 1 by omega, Function.update_of_ne hi]
    simp only [sweepDensityWeight, he_cast, he_last, hsp_eq, mul_assoc]

/-- Positivity condition implies one-sweep $\mu_f$-irreducibility (continuous Lemma 5.4): under
$(\forall i, f_i(y_i) > 0) \implies f(y) > 0$ and slice integrability on the product support
$S = \{y \mid \forall i, f_i(y_i) > 0\}$, one sequential Gibbs sweep from any $x \in S$ assigns
strictly positive probability to every measurable set $A$ with $\mu_f(A) > 0$. -/
theorem gibbsSweep_continuous_irreducible {ν : Measure E} [SigmaFinite ν]
    {f : (Fin d → E) → ℝ} (hf : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y)
    (hf_int : Integrable f (Measure.pi fun _ : Fin d ↦ ν))
    (hslice_int : ∀ y, (∀ i : Fin d, 0 < gibbsCoordMarginalDensity ν f i (y i)) →
      ∀ j : Fin d, Integrable (fun ξ ↦ f (Function.update y j ξ)) ν)
    (hpos : ∀ y, (∀ i : Fin d, 0 < gibbsCoordMarginalDensity ν f i (y i)) → 0 < f y)
    {x : Fin d → E} (hx : ∀ i : Fin d, 0 < gibbsCoordMarginalDensity ν f i (x i))
    {A : Set (Fin d → E)} (hA : MeasurableSet A)
    (hμA : 0 < ((Measure.pi fun _ : Fin d ↦ ν).withDensity
      (fun y ↦ ENNReal.ofReal (f y))) A) :
    0 < gibbsSweepKernel ν f x A := by
  set μ : Measure (Fin d → E) := Measure.pi fun _ : Fin d ↦ ν
  set S : Set (Fin d → E) := {y | ∀ i : Fin d, 0 < gibbsCoordMarginalDensity ν f i (y i)}
  have hS_meas : MeasurableSet S := by
    rw [show S = ⋂ i : Fin d, {y | 0 < gibbsCoordMarginalDensity ν f i (y i)} by ext y; simp [S]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const
      ((measurable_gibbsCoordMarginalDensity hf i).comp (measurable_pi_apply i))
  have hμf_compl : (μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) Sᶜ = 0 := by
    rw [show Sᶜ = ⋃ i : Fin d, {y | gibbsCoordMarginalDensity ν f i (y i) ≤ 0} by ext y; simp [S],
      measure_iUnion_null_iff]
    intro i; set Bi : Set E := {a | gibbsCoordMarginalDensity ν f i a ≤ 0}
    set Ni : Set (Fin d → E) := {y | y i ∈ Bi}
    have hNi_meas : MeasurableSet Ni :=
      (measurableSet_le (measurable_gibbsCoordMarginalDensity hf i) measurable_const).preimage
        (measurable_pi_apply i)
    have hmp := measurePreserving_splitCoordEquiv_symm ν i
    have hint_Ni : ∫ y in Ni, f y ∂μ = 0 := by
      have hpre : (splitCoordEquiv (E := E) i).symm ⁻¹' Ni = Bi ×ˢ Set.univ := by
        ext ⟨a, y⟩; simp [Ni, splitCoordEquiv_symm_apply]
      rw [← hmp.setIntegral_preimage_emb (splitCoordEquiv (E := E) i).symm.measurableEmbedding f Ni,
        hpre, ← Measure.prod_restrict, Measure.restrict_univ, integral_prod]
      · exact setIntegral_eq_zero_of_forall_eq_zero fun a ha ↦ by
          rw [← gibbsCoordMarginalDensity_eq_split]
          exact le_antisymm ha (integral_nonneg fun _ ↦ hf_nonneg _)
      · exact ((hmp.integrable_comp_emb
          (splitCoordEquiv (E := E) i).symm.measurableEmbedding).mpr hf_int).mono_measure
          (Measure.prod_mono Measure.restrict_le_self le_rfl)
    change (μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) Ni = 0
    rw [withDensity_apply _ hNi_meas,
      ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (ae_of_all _ hf_nonneg),
      hint_Ni, ENNReal.ofReal_zero]
  have hμ_AS_pos : 0 < μ (A ∩ S) := by
    have hμf_AS : 0 < (μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) (A ∩ S) :=
      pos_iff_ne_zero.mpr fun h0 ↦ (not_le_of_gt hμA)
        ((measure_mono (show A ⊆ (A ∩ S) ∪ Sᶜ from fun y hy ↦ by
          by_cases hyS : y ∈ S <;> [exact Or.inl ⟨hy, hyS⟩; exact Or.inr hyS])).trans
          ((measure_union_le _ _).trans_eq (by rw [h0, hμf_compl, add_zero])))
    exact pos_iff_ne_zero.mpr fun h0 ↦ hμf_AS.ne' (by
      rw [withDensity_apply _ (hA.inter hS_meas), Measure.restrict_eq_zero.mpr h0,
        lintegral_zero_measure])
  have hν_Sj_pos (j : Fin d) : 0 < ν {a | 0 < gibbsCoordMarginalDensity ν f j a} :=
    pos_iff_ne_zero.mpr fun h0 ↦ by
      have hmp := measurePreserving_splitCoordEquiv_symm ν j
      set Sj : Set E := {a | 0 < gibbsCoordMarginalDensity ν f j a}
      have hpre : (splitCoordEquiv (E := E) j).symm ⁻¹' {y | y j ∈ Sj} = Sj ×ˢ Set.univ := by
        ext ⟨a, y⟩; simp [splitCoordEquiv_symm_apply]
      have hzero : μ {y | y j ∈ Sj} = 0 := by
        rw [← hmp.measure_preimage_emb (splitCoordEquiv (E := E) j).symm.measurableEmbedding,
          hpre, Measure.prod_prod, h0, zero_mul]
      exact (not_le_of_gt hμ_AS_pos)
        ((measure_mono (fun (y : Fin d → E) (hy : y ∈ A ∩ S) ↦ hy.2 j)).trans hzero.le)
  have hm_pos (y : Fin d → E) (hy : y ∈ S) (j : Fin d) :
      0 < gibbsMarginalExceptDensity ν f j y := by
    have hlint : 0 < ∫⁻ ξ, ENNReal.ofReal (f (Function.update y j ξ)) ∂ν := by
      rw [lintegral_pos_iff_support (f := fun ξ ↦ ENNReal.ofReal (f (Function.update y j ξ)))
        ((hf.comp (measurable_update_at j y)).ennreal_ofReal)]
      refine lt_of_lt_of_le (hν_Sj_pos j) (measure_mono fun ξ hξ ↦
        (ENNReal.ofReal_pos.mpr (hpos _ fun i ↦ by
          by_cases hi : i = j
          · subst hi; simpa using hξ
          · simpa [Function.update_of_ne hi] using hy i)).ne')
    rw [← ofReal_integral_eq_lintegral_ofReal (hslice_int y hy j)
      (ae_of_all _ fun _ ↦ hf_nonneg _)] at hlint
    exact ENNReal.ofReal_pos.mp hlint
  have hw_pos : ∀ z ∈ S, 0 < sweepDensityWeight ν f x d le_rfl z := fun z hz ↦ by
    suffices ∀ k : ℕ, (hk : k ≤ d) →
        0 < sweepDensityWeight ν f x k hk (fun i : Fin k ↦ z ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) by
      simpa using this d le_rfl
    intro k hk; induction k with
    | zero => simp [sweepDensityWeight]
    | succ k ih =>
      simp only [sweepDensityWeight]
      have hsp_S : splicePrefix k x
          (fun i : Fin k ↦ z ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩) ∈ S :=
        fun i ↦ by simp only [splicePrefix]; split_ifs <;> [exact hz _; exact hx _]
      have hupd_S : Function.update (splicePrefix k x
          (fun i : Fin k ↦ z ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩))
          ⟨k, hk⟩ (z ⟨k, hk⟩) ∈ S := fun i ↦ by
        by_cases hi : i = ⟨k, hk⟩
        · subst hi; simpa using hz ⟨k, hk⟩
        · simpa [Function.update_of_ne hi] using hsp_S i
      exact ENNReal.mul_pos (ih (Nat.le_of_succ_le hk)).ne'
        (ENNReal.ofReal_pos.mpr (div_pos (hpos _ hupd_S) (hm_pos _ hsp_S ⟨k, hk⟩))).ne'
  set gA : (Fin d → E) → ℝ≥0∞ := A.indicator 1
  have hsp_id : ∀ u : Fin d → E, splicePrefix d x u = u := fun u ↦ by
    ext i; simp [splicePrefix, i.isLt]
  rw [← lintegral_indicator_one hA, gibbsSweepKernel,
    ← List.take_of_length_le (by simp : (List.finRange d).length ≤ d),
    lintegral_partialSweep hf x d le_rfl (g := gA) (measurable_const.indicator hA)]
  simp_rw [hsp_id]
  rw [lintegral_pos_iff_support (f := fun u ↦ sweepDensityWeight ν f x d le_rfl u * gA u)
    ((measurable_sweepDensityWeight hf x d le_rfl).mul (measurable_const.indicator hA))]
  refine lt_of_lt_of_le hμ_AS_pos (measure_mono fun z hz ↦ ?_)
  simpa [Function.mem_support, gA, hz.1] using (hw_pos z hz.2).ne'
end ContinuousPositivity

section ReducibleTwoSquareExample

/-- Bivariate density supported on $[0, 1]^2 \cup [-1, 0]^2$, each square carrying mass $1 / 2$. -/
noncomputable def twoSquareDensity (p : ℝ × ℝ) : ℝ :=
  (1 / 2) * (if 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 then 1 else 0) +
    (1 / 2) * (if -1 ≤ p.1 ∧ p.1 ≤ 0 ∧ -1 ≤ p.2 ∧ p.2 ≤ 0 then 1 else 0)
/-- `twoSquareDensity` is symmetric in its two coordinates. -/
theorem twoSquareDensity_swap (x₁ x₂ : ℝ) :
    twoSquareDensity (x₁, x₂) = twoSquareDensity (x₂, x₁) := by
  simp only [twoSquareDensity]; congr 1 <;> congr 1 <;> refine if_congr ?_ rfl rfl <;> tauto
/-- `twoSquareDensity` integrates to $1$ on $\mathbb{R}^2$. -/
theorem twoSquareDensity_integral_eq_one : ∫ p : ℝ × ℝ, twoSquareDensity p = 1 := by
  let Q : ℝ → Set (ℝ × ℝ) := fun a ↦ Set.Icc a (a + 1) ×ˢ Set.Icc a (a + 1)
  have hQm (a : ℝ) : MeasurableSet (Q a) := measurableSet_Icc.prod measurableSet_Icc
  have hvol (a : ℝ) : (volume : Measure (ℝ × ℝ)) (Q a) = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, add_sub_cancel_left,
      ENNReal.ofReal_one, mul_one]
  have hint (a : ℝ) : Integrable (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * (Q a).indicator 1 p) :=
    ((integrable_indicator_iff (hQm a)).mpr (integrableOn_const (by rw [hvol a]; simp))).const_mul _
  have hfn : twoSquareDensity =
      fun p ↦ (1 / 2 : ℝ) * (Q 0).indicator 1 p + (1 / 2 : ℝ) * (Q (-1)).indicator 1 p := by
    ext ⟨x, y⟩
    simp only [twoSquareDensity, Q, Set.indicator, Set.mem_prod, Set.mem_Icc, Pi.one_apply,
      zero_add, neg_add_cancel]
    congr 1 <;> congr 1 <;> refine if_congr ?_ rfl rfl <;> tauto
  rw [hfn, integral_add (hint 0) (hint (-1)), integral_const_mul, integral_const_mul,
    integral_indicator_one (hQm 0), integral_indicator_one (hQm (-1)),
    Measure.real, Measure.real, hvol 0, hvol (-1)]; norm_num
/-- First marginal density of `twoSquareDensity`: for $x_1 \neq 0$,
$f_1(x_1) = \frac{1}{2} \mathbf{1}_{[-1, 1]}(x_1)$. -/
theorem twoSquareDensity_marginal1 {x₁ : ℝ} (hx₁ : x₁ ≠ 0) :
    ∫ x₂ : ℝ, twoSquareDensity (x₁, x₂) = if -1 ≤ x₁ ∧ x₁ ≤ 1 then 1 / 2 else 0 := by
  have hunit (a : ℝ) : ∫ x₂ : ℝ, (1 / 2 : ℝ) * (Set.Icc a (a + 1)).indicator 1 x₂ = 1 / 2 := by
    rw [integral_const_mul, integral_indicator_one measurableSet_Icc, Measure.real,
      Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one, ENNReal.toReal_one, mul_one]
  by_cases hpos : 0 < x₁ ∧ x₁ ≤ 1
  · have hfn : (fun x₂ : ℝ ↦ twoSquareDensity (x₁, x₂)) =
        fun x₂ ↦ (1 / 2 : ℝ) * (Set.Icc (0 : ℝ) (0 + 1)).indicator 1 x₂ := by
      ext x₂; have hnot : ¬ (-1 ≤ x₁ ∧ x₁ ≤ 0 ∧ -1 ≤ x₂ ∧ x₂ ≤ 0) := fun h ↦ by linarith [hpos.1]
      simp [twoSquareDensity, hnot, hpos.1.le, hpos.2, Set.indicator, Set.mem_Icc]
    rw [hfn, hunit 0]; simp [show -1 ≤ x₁ ∧ x₁ ≤ 1 from ⟨by linarith [hpos.1], hpos.2⟩]
  · by_cases hneg : -1 ≤ x₁ ∧ x₁ < 0
    · have hfn : (fun x₂ : ℝ ↦ twoSquareDensity (x₁, x₂)) =
          fun x₂ ↦ (1 / 2 : ℝ) * (Set.Icc (-1 : ℝ) (-1 + 1)).indicator 1 x₂ := by
        ext x₂; have hnot : ¬ (0 ≤ x₁ ∧ x₁ ≤ 1 ∧ 0 ≤ x₂ ∧ x₂ ≤ 1) := fun h ↦ by linarith [hneg.2]
        simp [twoSquareDensity, hnot, hneg.1, hneg.2.le, Set.indicator, Set.mem_Icc]
      rw [hfn, hunit (-1)]; simp [show -1 ≤ x₁ ∧ x₁ ≤ 1 from ⟨hneg.1, by linarith [hneg.2]⟩]
    · have hout : ¬ (-1 ≤ x₁ ∧ x₁ ≤ 1) := fun ⟨h1, h2⟩ ↦
        (lt_or_gt_of_ne hx₁).elim (fun h ↦ hneg ⟨h1, h⟩) (fun h ↦ hpos ⟨h, h2⟩)
      have hfn : (fun x₂ : ℝ ↦ twoSquareDensity (x₁, x₂)) = fun _ ↦ 0 := by
        ext x₂
        have h1 : ¬ (0 ≤ x₁ ∧ x₁ ≤ 1 ∧ 0 ≤ x₂ ∧ x₂ ≤ 1) := fun h ↦ hout ⟨by linarith, h.2.1⟩
        have h2 : ¬ (-1 ≤ x₁ ∧ x₁ ≤ 0 ∧ -1 ≤ x₂ ∧ x₂ ≤ 0) := fun h ↦ hout ⟨h.1, by linarith⟩
        simp [twoSquareDensity, h1, h2]
      rw [hfn, integral_zero]; simp only [hout, ↓reduceIte]
/-- Second marginal density of `twoSquareDensity`: for $x_2 \neq 0$,
$f_2(x_2) = \frac{1}{2} \mathbf{1}_{[-1, 1]}(x_2)$. -/
theorem twoSquareDensity_marginal2 {x₂ : ℝ} (hx₂ : x₂ ≠ 0) :
    ∫ x₁ : ℝ, twoSquareDensity (x₁, x₂) = if -1 ≤ x₂ ∧ x₂ ≤ 1 then 1 / 2 else 0 := by
  simp_rw [twoSquareDensity_swap]; exact twoSquareDensity_marginal1 hx₂
/-- `twoSquareDensity` fails the positivity condition at $(-1/2, 1/2)$: both marginals equal
$1 / 2 > 0$, yet $f(-1/2, 1/2) = 0$. -/
theorem twoSquareDensity_fails_positivity :
    twoSquareDensity (-1 / 2, 1 / 2) = 0 ∧
      (∫ x₂ : ℝ, twoSquareDensity (-1 / 2, x₂) = 1 / 2) ∧
      (∫ x₁ : ℝ, twoSquareDensity (x₁, 1 / 2) = 1 / 2) :=
  ⟨by norm_num [twoSquareDensity], by rw [twoSquareDensity_marginal1 (by norm_num)]; norm_num,
    by rw [twoSquareDensity_marginal2 (by norm_num)]; norm_num⟩

/-- Reducibility of the Gibbs sampler for `twoSquareDensity` (Example 5.3): starting from any
$x \in (0, 1)^2$, after any $n \in \mathbb{N}$ sequential Gibbs sweeps the chain assigns
probability $0$ to $[-1, 0)^2$, while the target assigns it probability $1 / 2 > 0$. -/
theorem twoSquareDensity_reducible :
    let f₂ : (Fin 2 → ℝ) → ℝ := fun x ↦ twoSquareDensity (x 0, x 1)
    let κ : Kernel (Fin 2 → ℝ) (Fin 2 → ℝ) := gibbsSweepKernel (volume : Measure ℝ) f₂
    let π : Measure (Fin 2 → ℝ) :=
      (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)).withDensity (fun x ↦ ENNReal.ofReal (f₂ x))
    let Qneg : Set (Fin 2 → ℝ) := {y | -1 ≤ y 0 ∧ y 0 < 0 ∧ -1 ≤ y 1 ∧ y 1 < 0}
    π Qneg = ENNReal.ofReal (1 / 2) ∧
      ∀ x : Fin 2 → ℝ, 0 < x 0 → x 0 < 1 → 0 < x 1 → x 1 < 1 →
        ∀ n : ℕ, (κ ^ n) x Qneg = 0 := by
  intro f₂ κ π Qneg
  set Qpos : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1
  have hQpos_m : MeasurableSet Qpos := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hQneg_eq : Qneg = Set.univ.pi fun _ : Fin 2 ↦ Set.Ico (-1 : ℝ) 0 := by
    ext y; simp [Qneg, Set.mem_pi, Fin.forall_fin_two, Set.mem_Ico, and_assoc]
  have hQneg_m : MeasurableSet Qneg := hQneg_eq ▸ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hf₂_m : Measurable f₂ := by
    have hbox (a b : ℝ) :
        MeasurableSet {x : Fin 2 → ℝ | a ≤ x 0 ∧ x 0 ≤ b ∧ a ≤ x 1 ∧ x 1 ≤ b} := by
      rw [show {x : Fin 2 → ℝ | a ≤ x 0 ∧ x 0 ≤ b ∧ a ≤ x 1 ∧ x 1 ≤ b} =
          Set.univ.pi fun _ : Fin 2 ↦ Set.Icc a b by
        ext x; simp [Pi.le_def, Fin.forall_fin_two]; tauto]
      exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    exact (measurable_const.mul (measurable_const.ite (hbox 0 1) measurable_const)).add
      (measurable_const.mul (measurable_const.ite (hbox (-1) 0) measurable_const))
  have hπ_Qneg : π Qneg = ENNReal.ofReal (1 / 2) := by
    rw [withDensity_apply _ hQneg_m]
    have hconst : ∀ y ∈ Qneg, ENNReal.ofReal (f₂ y) = ENNReal.ofReal (1 / 2) := fun y hy ↦ by
      have h1 : ¬ (0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1) := fun h ↦ by linarith [h.1, hy.2.1]
      have h2 : -1 ≤ y 0 ∧ y 0 ≤ 0 ∧ -1 ≤ y 1 ∧ y 1 ≤ 0 := ⟨hy.1, hy.2.1.le, hy.2.2.1, hy.2.2.2.le⟩
      simp [f₂, twoSquareDensity, h1, h2]
    rw [setLIntegral_congr_fun hQneg_m hconst, setLIntegral_const, hQneg_eq, Measure.pi_pi,
      Fin.prod_univ_two, Real.volume_Ico, sub_neg_eq_add, zero_add, ENNReal.ofReal_one,
      mul_one, mul_one]
  have hK_trap (j : Fin 2) (y : Fin 2 → ℝ) (hy : y ∈ Qpos) :
      gibbsCoordKernel (volume : Measure ℝ) f₂ j y Qposᶜ = 0 := by
    set gC : (Fin 2 → ℝ) → ℝ≥0∞ := Qposᶜ.indicator 1
    rw [← lintegral_indicator_one hQpos_m.compl, lintegral_gibbsCoordKernel hf₂_m j y (g := gC)
      (measurable_const.indicator hQpos_m.compl), lintegral_eq_zero_iff]
    swap
    · exact (((measurable_uncurry_gibbsFullCondDensity hf₂_m j).comp
        (measurable_const.prodMk measurable_id)).ennreal_ofReal).mul
        ((measurable_const.indicator hQpos_m.compl).comp (measurable_update_at j y))
    have hy0 : 0 < y 0 ∧ y 0 < 1 := hy 0 trivial
    have hy1 : 0 < y 1 ∧ y 1 < 1 := hy 1 trivial
    have hne (c : ℝ) : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ c :=
      mem_ae_iff.mpr (by rw [show ({ξ : ℝ | ξ ≠ c})ᶜ = {c} by ext; simp]; exact measure_singleton c)
    filter_upwards [hne 0, hne 1] with ξ hξ0 hξ1
    by_cases hξ : 0 < ξ ∧ ξ < 1
    · have hmem : Function.update y j ξ ∈ Qpos := fun i _ ↦ by
        by_cases hi : i = j
        · subst hi; simpa [Set.mem_Ioo] using hξ
        · simpa [Function.update_of_ne hi] using hy i trivial
      simp [gC, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem)]
    · have hf0 : f₂ (Function.update y j ξ) = 0 := by
        fin_cases j
        · have hn1 : ¬ (0 ≤ ξ ∧ ξ ≤ 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1) :=
            fun h ↦ hξ ⟨lt_of_le_of_ne h.1 hξ0.symm, lt_of_le_of_ne h.2.1 hξ1⟩
          have hn2 : ¬ (-1 ≤ ξ ∧ ξ ≤ 0 ∧ -1 ≤ y 1 ∧ y 1 ≤ 0) := fun h ↦ by linarith [hy1.1]
          simp [f₂, twoSquareDensity, hn1, hn2]
        · have hn1 : ¬ (0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ ξ ∧ ξ ≤ 1) :=
            fun h ↦ hξ ⟨lt_of_le_of_ne h.2.2.1 hξ0.symm, lt_of_le_of_ne h.2.2.2 hξ1⟩
          have hn2 : ¬ (-1 ≤ y 0 ∧ y 0 ≤ 0 ∧ -1 ≤ ξ ∧ ξ ≤ 0) := fun h ↦ by linarith [hy0.1]
          simp [f₂, twoSquareDensity, hn1, hn2]
      simp [gibbsFullCondDensity, hf0]
  have hκ_trap (y : Fin 2 → ℝ) (hy : y ∈ Qpos) : κ y Qposᶜ = 0 := by
    rw [show κ = gibbsCoordKernel (volume : Measure ℝ) f₂ 1 ∘ₖ
          gibbsCoordKernel (volume : Measure ℝ) f₂ 0 by
          simp [κ, gibbsSweepKernel, List.finRange_succ],
      Kernel.comp_apply' _ _ y hQpos_m.compl, lintegral_eq_zero_iff
      ((gibbsCoordKernel (volume : Measure ℝ) f₂ 1).measurable_coe hQpos_m.compl)]
    filter_upwards [mem_ae_iff.mpr (hK_trap 0 y hy)] with z hz; exact hK_trap 1 z hz
  have hκ_pow (n : ℕ) : ∀ y ∈ Qpos, (κ ^ n) y Qposᶜ = 0 := by
    induction n with
    | zero => intro y hy; rw [pow_zero, Kernel.one_def, Kernel.id_apply,
        Measure.dirac_apply' _ hQpos_m.compl, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy)]
    | succ n ih =>
      intro y hy; rw [pow_succ]; change ((κ ^ n) ∘ₖ κ) y Qposᶜ = 0
      rw [Kernel.comp_apply' _ _ y hQpos_m.compl,
        lintegral_eq_zero_iff ((κ ^ n).measurable_coe hQpos_m.compl)]
      filter_upwards [mem_ae_iff.mpr (hκ_trap y hy)] with z hz; exact ih z hz
  refine ⟨hπ_Qneg, fun x hx0 hx0' hx1 hx1' n ↦ ?_⟩
  have hxQ : x ∈ Qpos := fun i _ ↦ by fin_cases i <;> exact ⟨‹_›, ‹_›⟩
  have hsub : Qneg ⊆ Qposᶜ := fun y hy hpos ↦ by linarith [hy.2.1, (hpos 0 trivial).1]
  exact le_antisymm ((measure_mono hsub).trans (hκ_pow n x hxQ).le) bot_le
end ReducibleTwoSquareExample
end PositivityAndReducibility

/-! ### Theorem 5.5: Convergence of the Gibbs Sampler in Finite State Space -/

section FiniteConvergence
variable {d : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- If $f(x) > 0$ for all $x \in E^d$, then every entry of `gibbsSweepMatrix f` is positive. -/
theorem gibbsSweepMatrix_pos_of_pos {f : (Fin d → E) → ℝ} (hf_pos : ∀ x, 0 < f x)
    (x z : Fin d → E) : 0 < gibbsSweepMatrix f x z :=
  gibbsSweepMatrix_pos_of_positivityCondition (fun y ↦ (hf_pos y).le) (fun y _ ↦ hf_pos y)
    (hf_pos x) (hf_pos z)
private lemma gibbsSweepMatrix_irr_aper {f : (Fin d → E) → ℝ} (hf_pos : ∀ x, 0 < f x) :
    (∀ x z : Fin d → E, ∃ n : ℕ, 0 < (gibbsSweepMatrix f ^ n) x z) ∧
      ∀ x : Fin d → E, Matrix.statePeriod (gibbsSweepMatrix f) x = 1 :=
  ⟨fun x z ↦ ⟨1, by simpa using gibbsSweepMatrix_pos_of_pos hf_pos x z⟩,
    fun x ↦ Nat.dvd_one.mp (Matrix.statePeriod_dvd_of_pow_pos le_rfl
      (by simpa using gibbsSweepMatrix_pos_of_pos hf_pos x x))⟩

/-- Convergence of the Gibbs sampler in finite state space (Theorem 5.5, vector form):
$d_{\mathrm{TV}}(P_{\mathrm{GS}}^n(x, \cdot), f) \le (1 - \varepsilon)^n$. -/
theorem gibbs_finite_ergodicity [Nonempty E] {f : (Fin d → E) → ℝ}
    (hf_pos : ∀ x, 0 < f x) (hf_sum : ∑ x, f x = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ (x : Fin d → E) (n : ℕ), tvDistVec ((gibbsSweepMatrix f ^ n) x) f ≤ (1 - ε) ^ n := by
  have hf_nonneg : ∀ y, 0 ≤ f y := fun y ↦ (hf_pos y).le
  have hm : ∀ j x, 0 < gibbsMarginalExcept f j x :=
    fun j x ↦ gibbsMarginalExcept_pos_of_pos hf_nonneg j (hf_pos x)
  obtain ⟨hirr, haper⟩ := gibbsSweepMatrix_irr_aper hf_pos
  have hdisc : @MeasurableSingletonClass (Fin d → E) ⊤ :=
    @MeasurableSingletonClass.mk (Fin d → E) ⊤ (fun _ ↦ trivial)
  obtain ⟨ε, π, hε0, hε1, _, _, huniq, hbound⟩ :=
    @finite_markovChain_ergodicity_vec (Fin d → E) _ _ ⊤ hdisc _ (gibbsSweepMatrix f)
      (isStochasticMatrix_gibbsSweepMatrix hf_nonneg hm) hirr haper
  have hπ_eq : f = π := huniq f ⟨hf_nonneg, hf_sum⟩ (gibbsSweepMatrix_invariant hf_nonneg hm)
  refine ⟨ε, hε0, hε1, fun x n ↦ ?_⟩
  have hdirac : IsProbDist (Pi.single x (1 : ℝ) : (Fin d → E) → ℝ) :=
    ⟨fun y ↦ by by_cases hy : y = x <;> simp [hy], by simp⟩
  have hrow : (Pi.single x (1 : ℝ) : (Fin d → E) → ℝ) ᵥ* (gibbsSweepMatrix f ^ n) =
      (gibbsSweepMatrix f ^ n) x := by ext z; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  calc tvDistVec ((gibbsSweepMatrix f ^ n) x) f
      = tvDistVec ((Pi.single x (1 : ℝ) : (Fin d → E) → ℝ) ᵥ* (gibbsSweepMatrix f ^ n)) π := by
        rw [hrow, hπ_eq]
    _ ≤ (1 - ε) ^ n := hbound _ hdirac n

/-- Convergence of the Gibbs sampler in finite state space (Theorem 5.5, Markov kernel form):
$d_{\mathrm{TV}}(P_{\mathrm{GS}}^n \circ_m \pi_0, \pi_f) \le (1 - \varepsilon)^n$. -/
theorem gibbs_finite_ergodicity_kernel [Nonempty E] [MeasurableSpace E]
    [MeasurableSingletonClass E] {f : (Fin d → E) → ℝ}
    (hf_pos : ∀ x, 0 < f x) (hf_sum : ∑ x, f x = 1) :
    let hf_nonneg : ∀ y, 0 ≤ f y := fun y ↦ (hf_pos y).le
    let hP : IsStochasticMatrix (gibbsSweepMatrix f) :=
      isStochasticMatrix_gibbsSweepMatrix hf_nonneg
        (fun j x ↦ gibbsMarginalExcept_pos_of_pos hf_nonneg j (hf_pos x))
    let hf_prob : IsProbDist f := ⟨hf_nonneg, hf_sum⟩
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ (π₀ : Measure (Fin d → E)) [IsProbabilityMeasure π₀] (n : ℕ),
        probTvDist ((hP.toKernel ^ n : Kernel (Fin d → E) (Fin d → E)) ∘ₘ π₀)
          hf_prob.toPMF.toMeasure ≤ (1 - ε) ^ n := by
  intro hf_nonneg hP hf_prob
  have hm : ∀ j x, 0 < gibbsMarginalExcept f j x :=
    fun j x ↦ gibbsMarginalExcept_pos_of_pos hf_nonneg j (hf_pos x)
  obtain ⟨hirr, haper⟩ := gibbsSweepMatrix_irr_aper hf_pos
  obtain ⟨ε, π, hε0, hε1, _, _, huniq, hbound⟩ := finite_markovChain_ergodicity hP hirr haper
  have hπ_eq : hf_prob.toPMF.toMeasure = π := huniq _ inferInstance
    ((hP.invariant_toKernel_iff hf_prob).mpr (gibbsSweepMatrix_invariant hf_nonneg hm))
  exact ⟨ε, hε0, hε1, fun π₀ _ n ↦ by rw [hπ_eq]; exact hbound π₀ n⟩
end FiniteConvergence

/-! ### Non-Vacuity Witness: Correlated Two-Bit Gibbs Sampler -/

section CorrelatedTwoBitWitness

/-- Correlated two-bit p.m.f. on $\{0, 1\}^2$ assigning $3 / 8$ to agreeing states and $1 / 8$
otherwise. -/
noncomputable def correlatedTwoBitPMF (x : Fin 2 → Bool) : ℝ :=
  if x 0 = x 1 then 3 / 8 else 1 / 8

/-- Joint non-vacuity witness for finite-state Gibbs sampling on $\mathrm{Bool}^2$. -/
theorem correlatedTwoBitPMF_gibbs_witness :
    (∀ x, 0 < correlatedTwoBitPMF x) ∧
      (∑ x : Fin 2 → Bool, correlatedTwoBitPMF x = 1) ∧
      (correlatedTwoBitPMF ᵥ* gibbsSweepMatrix correlatedTwoBitPMF = correlatedTwoBitPMF) ∧
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
        ∀ (x : Fin 2 → Bool) (n : ℕ),
          tvDistVec ((gibbsSweepMatrix correlatedTwoBitPMF ^ n) x)
            correlatedTwoBitPMF ≤ (1 - ε) ^ n := by
  have hpos : ∀ x : Fin 2 → Bool, 0 < correlatedTwoBitPMF x := fun x ↦ by
    simp only [correlatedTwoBitPMF]; split_ifs <;> norm_num
  have hsum : ∑ x : Fin 2 → Bool, correlatedTwoBitPMF x = 1 := by
    let e : (Fin 2 → Bool) ≃ Bool × Bool :=
      ⟨fun x ↦ (x 0, x 1), fun p i ↦ if i = 0 then p.1 else p.2,
        fun x ↦ funext fun i ↦ by fin_cases i <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩
    rw [Fintype.sum_equiv e correlatedTwoBitPMF
      (fun p : Bool × Bool ↦ if p.1 = p.2 then (3 / 8 : ℝ) else 1 / 8) (fun _ ↦ rfl)]
    simp [Fintype.sum_prod_type]; norm_num
  have hm : ∀ j x, 0 < gibbsMarginalExcept correlatedTwoBitPMF j x :=
    fun j x ↦ gibbsMarginalExcept_pos_of_pos (fun y ↦ (hpos y).le) j (hpos x)
  exact ⟨hpos, hsum, gibbsSweepMatrix_invariant (fun y ↦ (hpos y).le) hm,
    gibbs_finite_ergodicity hpos hsum⟩
end CorrelatedTwoBitWitness

end Papers.arxiv_2405_16359
