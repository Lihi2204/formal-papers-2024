module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yekun Ke, Xiaoyu Li, Yingyu Liang, Zhenmei
   Shi, Zhao Song, "Advancing the Understanding of Fixed Point Iterations in Deep Neural
   Networks: A Detailed Analytical Study", arXiv:2410.11279 (v1),
   https://arxiv.org/abs/2410.11279. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Banach Fixed-Point Tools in Banach, Vector, Scalar, and Matrix Spaces

Formalizes the fixed-point definitions, Banach contraction results in Banach spaces, $\mathbb{R}^d$,
$\mathbb{R}$, and $\mathbb{R}^{n \times d}$, benchmark examples, and quadratic non-existence lemma
from Section 3 (`3_preli.tex`) and Appendix A (`10_tools.tex`) of `arXiv:2410.11279v1`.

## Main declarations

- `Papers.«arxiv-2410.11279».IsFixedPtOn`, `Papers.«arxiv-2410.11279».IsContractiveOn`:
  fixed points and contractive mappings on subsets of normed spaces.
- `Papers.«arxiv-2410.11279».banach_fixed_point`,
  `Papers.«arxiv-2410.11279».banach_fixed_point_rd`:
  Banach fixed-point theorem on closed subsets of complete and finite-dimensional real normed
  spaces with convergence and all three error estimates.
- `Papers.«arxiv-2410.11279».vector_banach_fixed_point`,
  `Papers.«arxiv-2410.11279».vector_banach_fixed_point_neZero`,
  `Papers.«arxiv-2410.11279».scalar_banach_fixed_point`,
  `Papers.«arxiv-2410.11279».matrix_banach_fixed_point`:
  differentiable Banach fixed-point theorems on nonempty closed convex subsets of $\mathbb{R}^d$,
  $\mathbb{R}$, and $\mathbb{R}^{n \times d}$.
- `Papers.«arxiv-2410.11279».brouwer_1d_Icc`, `Papers.«arxiv-2410.11279».banach_1d_Icc`,
  `Papers.«arxiv-2410.11279».success_case_quadratic`,
  `Papers.«arxiv-2410.11279».failed_case_one_quadratic`,
  `Papers.«arxiv-2410.11279».failed_case_two_exp`,
  `Papers.«arxiv-2410.11279».quadratic_not_two_attracting_fixedPoints`:
  1D interval fixed-point criteria, illustrative examples, and impossibility of two attracting
  fixed points for a quadratic polynomial.

## Source correspondence

- `\label{def:fixed_point_rd}` (`3_preli.tex`), Banach-space fixed point (`10_tools.tex`):
  `IsFixedPtOn`.
- `\label{def:contractive_rd}` (`3_preli.tex`), `\label{def:contractive}` (`10_tools.tex`):
  `IsContractiveOn`.
- `\label{lem:banach_fixed_point}` (`10_tools.tex`): `banach_fixed_point`.
- `\label{lem:banach_fixed_point_rd}` (`3_preli.tex`): `banach_fixed_point_rd`.
- `\label{lem:fix_point_thm_vec:formal}` (`10_tools.tex`),
  `\label{lem:fix_point_thm_vec:informal}` (`3_preli.tex`):
  `vector_banach_fixed_point`, `vector_banach_fixed_point_neZero`.
- `\label{lem:fix_point_thm_sca:informal}` (`10_tools.tex`): `scalar_banach_fixed_point`.
- Matrix Banach fixed-point lemma (`10_tools.tex`): `matrix_banach_fixed_point`.
- `\label{the:fpt}` (`10_tools.tex`): `brouwer_1d_Icc`, `banach_1d_Icc`.
- Success Case, Failed Case 1, Failed Case 2 (`10_tools.tex`): `success_case_quadratic`,
  `failed_case_one_quadratic`, `failed_case_two_exp`.
- `\label{sec:quadratic_func_unavailable}` (`10_tools.tex`):
  `quadratic_not_two_attracting_fixedPoints`.
-/

open Filter Function Metric Set
open scoped NNReal Topology

public section

namespace Papers.arxiv_2410_11279

/-! ### Fixed Points and Contractive Mappings -/

section FixedPtDef

variable {V : Type*}

/-- A point `p` is a fixed point of `f` on `D` if `p ∈ D` and `f p = p`. -/
def IsFixedPtOn (D : Set V) (f : V → V) (p : V) : Prop :=
  p ∈ D ∧ IsFixedPt f p

lemma isFixedPtOn_def (D : Set V) (f : V → V) (p : V) :
    IsFixedPtOn D f p ↔ p ∈ D ∧ f p = p :=
  Iff.rfl

@[simp]
lemma isFixedPtOn_iff (D : Set V) (f : V → V) (p : V) :
    IsFixedPtOn D f p ↔ p ∈ D ∧ f p = p :=
  Iff.rfl

lemma IsFixedPtOn.mem {D : Set V} {f : V → V} {p : V} (hp : IsFixedPtOn D f p) : p ∈ D :=
  hp.1

lemma IsFixedPtOn.eq {D : Set V} {f : V → V} {p : V} (hp : IsFixedPtOn D f p) : f p = p :=
  hp.2

end FixedPtDef

section ContractiveDef

variable {V : Type*} [NormedAddCommGroup V]

/-- A map `f` is contractive on `D` with contractivity constant `K ∈ [0, 1)` if
`‖f x - f y‖ ≤ K * ‖x - y‖` for all `x, y ∈ D`. -/
def IsContractiveOn (D : Set V) (K : ℝ) (f : V → V) : Prop :=
  0 ≤ K ∧ K < 1 ∧ ∀ x ∈ D, ∀ y ∈ D, ‖f x - f y‖ ≤ K * ‖x - y‖

lemma isContractiveOn_def (D : Set V) (K : ℝ) (f : V → V) :
    IsContractiveOn D K f ↔ 0 ≤ K ∧ K < 1 ∧ ∀ x ∈ D, ∀ y ∈ D, ‖f x - f y‖ ≤ K * ‖x - y‖ :=
  Iff.rfl

@[simp]
lemma isContractiveOn_iff (D : Set V) (K : ℝ) (f : V → V) :
    IsContractiveOn D K f ↔ 0 ≤ K ∧ K < 1 ∧ ∀ x ∈ D, ∀ y ∈ D, ‖f x - f y‖ ≤ K * ‖x - y‖ :=
  Iff.rfl

lemma IsContractiveOn.nonneg {D : Set V} {K : ℝ} {f : V → V} (hf : IsContractiveOn D K f) :
    0 ≤ K :=
  hf.1

lemma IsContractiveOn.lt_one {D : Set V} {K : ℝ} {f : V → V} (hf : IsContractiveOn D K f) :
    K < 1 :=
  hf.2.1

lemma IsContractiveOn.norm_sub_le {D : Set V} {K : ℝ} {f : V → V}
    (hf : IsContractiveOn D K f) {x y : V} (hx : x ∈ D) (hy : y ∈ D) :
    ‖f x - f y‖ ≤ K * ‖x - y‖ :=
  hf.2.2 x hx y hy

end ContractiveDef

/-! ### Banach Fixed-Point Theorem in Banach and Euclidean Spaces -/

section BanachSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [NormedSpace ℝ V] [CompleteSpace V] in
private lemma isContractiveOn_to_contractingWith {D : Set V} {K : ℝ} {f : V → V}
    (hfMap : MapsTo f D D) (hfCon : IsContractiveOn D K f) :
    ContractingWith ⟨K, hfCon.nonneg⟩ (hfMap.restrict f D D) := by
  refine ⟨Subtype.mk_lt_mk.mpr hfCon.lt_one, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  simp only [Subtype.dist_eq, dist_eq_norm]
  exact hfCon.norm_sub_le x.2 y.2

omit [NormedSpace ℝ V] in
/-- Banach fixed-point theorem on a nonempty closed subset `D` of a complete real normed space `V`:
gives a unique fixed point `p ∈ D`, convergence of `f^[t] x₀` to `p` for all `x₀ ∈ D`, and the
three standard error estimates. -/
theorem banach_fixed_point {D : Set V} (hDne : D.Nonempty) (hDcl : IsClosed D)
    {f : V → V} {K : ℝ} (hfMap : MapsTo f D D) (hfCon : IsContractiveOn D K f) :
    (∃! p, IsFixedPtOn D f p) ∧
      ∀ p, IsFixedPtOn D f p → ∀ x₀ ∈ D,
        (∀ t : ℕ, f^[t] x₀ ∈ D) ∧
        Tendsto (fun t ↦ f^[t] x₀) atTop (𝓝 p) ∧
        (∀ t : ℕ, ‖f^[t] x₀ - p‖ ≤ K ^ t / (1 - K) * ‖f x₀ - x₀‖) ∧
        (∀ t : ℕ, 1 ≤ t → ‖f^[t] x₀ - p‖ ≤ K / (1 - K) * ‖f^[t] x₀ - f^[t - 1] x₀‖) ∧
        (∀ t : ℕ, 1 ≤ t → ‖f^[t] x₀ - p‖ ≤ K * ‖f^[t - 1] x₀ - p‖) := by
  have hK₀ : 0 ≤ K := hfCon.nonneg
  have hK₁ : K < 1 := hfCon.lt_one
  have h1K : 0 < 1 - K := sub_pos.mpr hK₁
  let Knn : ℝ≥0 := ⟨K, hK₀⟩
  have hc : ContractingWith Knn (hfMap.restrict f D D) :=
    isContractiveOn_to_contractingWith hfMap hfCon
  obtain ⟨x₀, hx₀⟩ := hDne
  obtain ⟨p, hpD, hpFix, _, _⟩ :=
    hc.exists_fixedPoint' hDcl.isComplete hfMap hx₀ (edist_ne_top x₀ (f x₀))
  have hpOn : IsFixedPtOn D f p := ⟨hpD, hpFix⟩
  have hUnique : ∀ q, IsFixedPtOn D f q → q = p := by
    intro q hq
    have hle : ‖q - p‖ ≤ K * ‖q - p‖ := by
      simpa [hq.eq, hpOn.eq] using hfCon.norm_sub_le hq.mem hpOn.mem
    have h0 : (1 - K) * ‖q - p‖ ≤ 0 := by linarith
    have hnorm : ‖q - p‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h0 h1K) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  refine ⟨⟨p, hpOn, hUnique⟩, fun q hq y₀ hy₀ ↦ ?_⟩
  obtain rfl := hUnique q hq
  have hIterMem : ∀ t : ℕ, f^[t] y₀ ∈ D := fun t ↦ hfMap.iterate t hy₀
  have hStep : ∀ t : ℕ, 1 ≤ t → ‖f^[t] y₀ - q‖ ≤ K * ‖f^[t - 1] y₀ - q‖ := by
    intro t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [Nat.add_sub_cancel, iterate_succ_apply']
    conv_lhs => rw [← hpOn.eq]
    exact hfCon.norm_sub_le (hIterMem m) hpOn.mem
  have hApriori : ∀ t : ℕ, ‖f^[t] y₀ - q‖ ≤ K ^ t / (1 - K) * ‖f y₀ - y₀‖ := by
    intro t
    have hrec : ∀ s : ℕ, ‖f^[s] y₀ - q‖ ≤ K ^ s * ‖y₀ - q‖ := by
      intro s
      induction s with
      | zero => simp
      | succ s ih =>
        calc ‖f^[s + 1] y₀ - q‖
            ≤ K * ‖f^[s] y₀ - q‖ := hStep (s + 1) (Nat.succ_pos s)
          _ ≤ K * (K ^ s * ‖y₀ - q‖) := mul_le_mul_of_nonneg_left ih hK₀
          _ = K ^ (s + 1) * ‖y₀ - q‖ := by ring
    have hy₀p : ‖y₀ - q‖ ≤ ‖f y₀ - y₀‖ / (1 - K) := by
      have htri : ‖y₀ - q‖ ≤ ‖y₀ - f y₀‖ + ‖f y₀ - q‖ := by
        simpa [sub_eq_add_neg, add_assoc] using norm_add_le (y₀ - f y₀) (f y₀ - q)
      have hfp : ‖f y₀ - q‖ ≤ K * ‖y₀ - q‖ := by
        simpa [hpOn.eq] using hfCon.norm_sub_le hy₀ hpOn.mem
      have hnorm : ‖y₀ - f y₀‖ = ‖f y₀ - y₀‖ := norm_sub_rev y₀ (f y₀)
      rw [le_div_iff₀ h1K]
      linarith
    calc ‖f^[t] y₀ - q‖
        ≤ K ^ t * ‖y₀ - q‖ := hrec t
      _ ≤ K ^ t * (‖f y₀ - y₀‖ / (1 - K)) :=
          mul_le_mul_of_nonneg_left hy₀p (pow_nonneg hK₀ t)
      _ = K ^ t / (1 - K) * ‖f y₀ - y₀‖ := by ring
  have hApost : ∀ t : ℕ, 1 ≤ t → ‖f^[t] y₀ - q‖ ≤ K / (1 - K) * ‖f^[t] y₀ - f^[t - 1] y₀‖ := by
    intro t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [Nat.add_sub_cancel]
    have h1 : ‖f^[m + 1] y₀ - q‖ ≤ K * ‖f^[m] y₀ - q‖ := hStep (m + 1) (Nat.succ_pos m)
    have htri : ‖f^[m] y₀ - q‖ ≤ ‖f^[m] y₀ - f^[m + 1] y₀‖ + ‖f^[m + 1] y₀ - q‖ := by
      simpa [sub_eq_add_neg, add_assoc] using
        norm_add_le (f^[m] y₀ - f^[m + 1] y₀) (f^[m + 1] y₀ - q)
    have hrev : ‖f^[m] y₀ - f^[m + 1] y₀‖ = ‖f^[m + 1] y₀ - f^[m] y₀‖ := norm_sub_rev _ _
    rw [div_mul_eq_mul_div, le_div_iff₀ h1K]
    nlinarith
  have hTendsto : Tendsto (fun t ↦ f^[t] y₀) atTop (𝓝 q) := by
    have hpow : Tendsto (fun t : ℕ ↦ K ^ t / (1 - K) * ‖f y₀ - y₀‖) atTop (𝓝 0) := by
      have hKpow : Tendsto (fun t : ℕ ↦ K ^ t) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hK₀ hK₁
      simpa using (hKpow.div_const (1 - K)).mul_const ‖f y₀ - y₀‖
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hApriori hpow
  exact ⟨hIterMem, hTendsto, hApriori, hApost, hStep⟩

/-- Finite-dimensional real normed space specialization of `banach_fixed_point` (corresponding to
$\mathbb{R}^d$ equipped with an arbitrary norm). -/
theorem banach_fixed_point_rd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {D : Set E} (hDne : D.Nonempty) (hDcl : IsClosed D)
    {f : E → E} {K : ℝ} (hfMap : MapsTo f D D) (hfCon : IsContractiveOn D K f) :
    (∃! p, IsFixedPtOn D f p) ∧
      ∀ p, IsFixedPtOn D f p → ∀ x₀ ∈ D,
        (∀ t : ℕ, f^[t] x₀ ∈ D) ∧
        Tendsto (fun t ↦ f^[t] x₀) atTop (𝓝 p) ∧
        (∀ t : ℕ, ‖f^[t] x₀ - p‖ ≤ K ^ t / (1 - K) * ‖f x₀ - x₀‖) ∧
        (∀ t : ℕ, 1 ≤ t → ‖f^[t] x₀ - p‖ ≤ K / (1 - K) * ‖f^[t] x₀ - f^[t - 1] x₀‖) ∧
        (∀ t : ℕ, 1 ≤ t → ‖f^[t] x₀ - p‖ ≤ K * ‖f^[t - 1] x₀ - p‖) :=
  banach_fixed_point hDne hDcl hfMap hfCon

end BanachSpace

/-! ### Differentiable Contraction Criteria in Vector, Scalar, and Matrix Spaces -/

section VectorAndScalar

private lemma opNorm_le_of_row_sum_le {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    {K : ℝ} (hK : 0 ≤ K) (hRow : ∀ i : Fin d, ∑ j : Fin d, |(L (Pi.single j 1)) i| ≤ K) :
    ‖L‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound L hK fun v ↦ ?_
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hK (norm_nonneg v))]
  intro i
  have hv : v = ∑ j : Fin d, v j • Pi.single j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hLv : (L v) i = ∑ j : Fin d, v j * (L (Pi.single j 1)) i := by
    conv_lhs => rw [hv]
    simp [map_sum, map_smul, Finset.sum_apply, smul_eq_mul]
  rw [Real.norm_eq_abs, hLv]
  calc |∑ j : Fin d, v j * (L (Pi.single j 1)) i|
      ≤ ∑ j : Fin d, |v j * (L (Pi.single j 1)) i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin d, |v j| * |(L (Pi.single j 1)) i| := by
        refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j : Fin d, ‖v‖ * |(L (Pi.single j 1)) i| := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        simpa [Real.norm_eq_abs] using norm_le_pi_norm v j
    _ = ‖v‖ * ∑ j : Fin d, |(L (Pi.single j 1)) i| := by rw [← Finset.mul_sum]
    _ ≤ ‖v‖ * K := mul_le_mul_of_nonneg_left (hRow i) (norm_nonneg v)
    _ = K * ‖v‖ := mul_comm _ _

/-- A differentiable map on a convex subset `D ⊆ ℝ^d` whose Jacobian row $\ell_1$-norms are
uniformly bounded by `K ∈ [0, 1)` is contractive on `D` in the $\ell^\infty$ norm. -/
theorem vector_isContractiveOn_of_row_sum_le {d : ℕ} {D : Set (Fin d → ℝ)}
    (hDconv : Convex ℝ D) {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {df : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    (hf : ∀ x ∈ D, HasFDerivWithinAt f (df x) D x)
    {K : ℝ} (hK₀ : 0 ≤ K) (hK₁ : K < 1)
    (hBound : ∀ x ∈ D, ∀ i : Fin d, ∑ j : Fin d, |(df x (Pi.single j 1)) i| ≤ K) :
    IsContractiveOn D K f := by
  refine ⟨hK₀, hK₁, fun x hx y hy ↦ ?_⟩
  exact hDconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hf
    (fun z hz ↦ opNorm_le_of_row_sum_le (df z) hK₀ (hBound z hz)) hy hx

/-- Vector-valued Banach fixed-point theorem on a nonempty closed convex subset `D ⊆ ℝ^d` under
uniform row-sum Jacobian bounds `∑ j, |∂f_i/∂x_j(x)| ≤ K < 1`. -/
theorem vector_banach_fixed_point {d : ℕ} {D : Set (Fin d → ℝ)}
    (hDne : D.Nonempty) (hDcl : IsClosed D) (hDconv : Convex ℝ D)
    {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {df : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    (hf : ∀ x ∈ D, HasFDerivWithinAt f (df x) D x) (hfMap : MapsTo f D D)
    {K : ℝ} (hK₀ : 0 ≤ K) (hK₁ : K < 1)
    (hBound : ∀ x ∈ D, ∀ i : Fin d, ∑ j : Fin d, |(df x (Pi.single j 1)) i| ≤ K) :
    (∃! p, IsFixedPtOn D f p) ∧
      ∀ p, IsFixedPtOn D f p → ∀ x₀ ∈ D,
        (∀ t : ℕ, f^[t] x₀ ∈ D) ∧
        Tendsto (fun t ↦ f^[t] x₀) atTop (𝓝 p) ∧
        (∀ t : ℕ, ‖f^[t] x₀ - p‖ ≤ K ^ t / (1 - K) * ‖f x₀ - x₀‖) ∧
        (∀ t : ℕ, 1 ≤ t → ‖f^[t] x₀ - p‖ ≤ K / (1 - K) * ‖f^[t] x₀ - f^[t - 1] x₀‖) ∧
        (∀ t : ℕ, 1 ≤ t → ‖f^[t] x₀ - p‖ ≤ K * ‖f^[t - 1] x₀ - p‖) :=
  banach_fixed_point hDne hDcl hfMap
    (vector_isContractiveOn_of_row_sum_le hDconv hf hK₀ hK₁ hBound)

/-- Positive-dimension specialization of `vector_banach_fixed_point` where `0 ≤ K` is inferred
automatically from nonemptiness of `D`. -/
theorem vector_banach_fixed_point_neZero {d : ℕ} [NeZero d] {D : Set (Fin d → ℝ)}
    (hDne : D.Nonempty) (hDcl : IsClosed D) (hDconv : Convex ℝ D)
    {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {df : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    (hf : ∀ x ∈ D, HasFDerivWithinAt f (df x) D x) (hfMap : MapsTo f D D)
    {K : ℝ} (hK₁ : K < 1)
    (hBound : ∀ x ∈ D, ∀ i : Fin d, ∑ j : Fin d, |(df x (Pi.single j 1)) i| ≤ K) :
    (∃! p, IsFixedPtOn D f p) ∧
      ∀ p, IsFixedPtOn D f p → ∀ x₀ ∈ D,
        (∀ t : ℕ, f^[t] x₀ ∈ D) ∧
        Tendsto (fun t ↦ f^[t] x₀) atTop (𝓝 p) ∧
        (∀ t : ℕ, ‖f^[t] x₀ - p‖ ≤ K ^ t / (1 - K) * ‖f x₀ - x₀‖) ∧
        (∀ t : ℕ, 1 ≤ t → ‖f^[t] x₀ - p‖ ≤ K / (1 - K) * ‖f^[t] x₀ - f^[t - 1] x₀‖) ∧
        (∀ t : ℕ, 1 ≤ t → ‖f^[t] x₀ - p‖ ≤ K * ‖f^[t - 1] x₀ - p‖) := by
  have ⟨x₀, hx₀⟩ := hDne
  have hK₀ : 0 ≤ K :=
    le_trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (hBound x₀ hx₀ 0)
  exact vector_banach_fixed_point hDne hDcl hDconv hf hfMap hK₀ hK₁ hBound

/-- Scalar Banach fixed-point theorem on a nonempty closed convex subset `D ⊆ ℝ` with
`|f'(x)| ≤ K < 1`. -/
theorem scalar_banach_fixed_point {D : Set ℝ}
    (hDne : D.Nonempty) (hDcl : IsClosed D) (hDconv : Convex ℝ D)
    {f f' : ℝ → ℝ} (hf : ∀ x ∈ D, HasDerivWithinAt f (f' x) D x) (hfMap : MapsTo f D D)
    {K : ℝ} (hK₁ : K < 1) (hBound : ∀ x ∈ D, |f' x| ≤ K) :
    (∃! p, IsFixedPtOn D f p) ∧
      ∀ p, IsFixedPtOn D f p → ∀ x₀ ∈ D,
        (∀ t : ℕ, f^[t] x₀ ∈ D) ∧
        Tendsto (fun t ↦ f^[t] x₀) atTop (𝓝 p) ∧
        (∀ t : ℕ, |f^[t] x₀ - p| ≤ K ^ t / (1 - K) * |f x₀ - x₀|) ∧
        (∀ t : ℕ, 1 ≤ t → |f^[t] x₀ - p| ≤ K / (1 - K) * |f^[t] x₀ - f^[t - 1] x₀|) ∧
        (∀ t : ℕ, 1 ≤ t → |f^[t] x₀ - p| ≤ K * |f^[t - 1] x₀ - p|) := by
  have ⟨x₀, hx₀⟩ := hDne
  have hK₀ : 0 ≤ K := le_trans (abs_nonneg (f' x₀)) (hBound x₀ hx₀)
  have hCon : IsContractiveOn D K f := by
    refine ⟨hK₀, hK₁, fun x hx y hy ↦ ?_⟩
    simpa only [Real.norm_eq_abs] using
      hDconv.norm_image_sub_le_of_norm_hasDerivWithin_le hf
        (fun z hz ↦ by simpa only [Real.norm_eq_abs] using hBound z hz) hy hx
  simpa only [Real.norm_eq_abs] using banach_fixed_point hDne hDcl hfMap hCon

end VectorAndScalar

section MatrixCase

private lemma matrix_opNorm_le_of_entry_le {n d : ℕ}
    (L : (Fin n → Fin d → ℝ) →L[ℝ] (Fin n → Fin d → ℝ))
    {K : ℝ} (hK : 0 ≤ K)
    (hEntry : ∀ i k : Fin n, ∀ j l : Fin d,
      |(L (Pi.single k (Pi.single l 1))) i j| ≤ K / ((n : ℝ) * (d : ℝ))) :
    ‖L‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound L hK fun V ↦ ?_
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hK (norm_nonneg V))]
  intro i
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hK (norm_nonneg V))]
  intro j
  have hV : V = ∑ k : Fin n, ∑ l : Fin d, V k l • Pi.single k (Pi.single l (1 : ℝ)) := by
    ext r c
    simp [Finset.sum_apply, Pi.single_apply, ite_apply]
  have hLV : (L V) i j =
      ∑ k : Fin n, ∑ l : Fin d, V k l * (L (Pi.single k (Pi.single l 1))) i j := by
    conv_lhs => rw [hV]
    simp [map_sum, map_smul, Finset.sum_apply, smul_eq_mul]
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos i)
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Fin.pos j)
  have hnd : (n : ℝ) * (d : ℝ) ≠ 0 := mul_ne_zero hn.ne' hd.ne'
  rw [Real.norm_eq_abs, hLV]
  calc |∑ k : Fin n, ∑ l : Fin d, V k l * (L (Pi.single k (Pi.single l 1))) i j|
      ≤ ∑ k : Fin n, |∑ l : Fin d, V k l * (L (Pi.single k (Pi.single l 1))) i j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin n, ∑ l : Fin d, |V k l * (L (Pi.single k (Pi.single l 1))) i j| :=
        Finset.sum_le_sum fun k _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin n, ∑ l : Fin d, |V k l| * |(L (Pi.single k (Pi.single l 1))) i j| := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ abs_mul _ _
    _ ≤ ∑ _k : Fin n, ∑ _l : Fin d, ‖V‖ * (K / ((n : ℝ) * (d : ℝ))) := by
        refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
        have hVkl : |V k l| ≤ ‖V‖ := by
          have h1 : ‖V k l‖ ≤ ‖V k‖ := norm_le_pi_norm (V k) l
          have h2 : ‖V k‖ ≤ ‖V‖ := norm_le_pi_norm V k
          simpa [Real.norm_eq_abs] using h1.trans h2
        exact mul_le_mul hVkl (hEntry i k j l) (abs_nonneg _) (norm_nonneg V)
    _ = (n : ℝ) * (d : ℝ) * (‖V‖ * (K / ((n : ℝ) * (d : ℝ)))) := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    _ = K * ‖V‖ := by
        field_simp

/-- Matrix-valued Banach fixed-point theorem on a nonempty closed convex subset `D ⊆ ℝ^{n × d}`
equipped with the elementwise maximum norm `‖X‖ = max_{i,j} |X i j|` under entrywise derivative
bounds `K / (n * d)`. -/
theorem matrix_banach_fixed_point {n d : ℕ} {D : Set (Fin n → Fin d → ℝ)}
    (hDne : D.Nonempty) (hDcl : IsClosed D) (hDconv : Convex ℝ D)
    {f : (Fin n → Fin d → ℝ) → (Fin n → Fin d → ℝ)}
    {df : (Fin n → Fin d → ℝ) → (Fin n → Fin d → ℝ) →L[ℝ] (Fin n → Fin d → ℝ)}
    (hf : ∀ X ∈ D, HasFDerivWithinAt f (df X) D X) (hfMap : MapsTo f D D)
    {K : ℝ} (hK₀ : 0 ≤ K) (hK₁ : K < 1)
    (hBound : ∀ X ∈ D, ∀ i k : Fin n, ∀ j l : Fin d,
      |(df X (Pi.single k (Pi.single l 1))) i j| ≤ K / ((n : ℝ) * (d : ℝ))) :
    (∃! P, IsFixedPtOn D f P) ∧
      ∀ P, IsFixedPtOn D f P → ∀ X₀ ∈ D,
        (∀ t : ℕ, f^[t] X₀ ∈ D) ∧
        Tendsto (fun t ↦ f^[t] X₀) atTop (𝓝 P) ∧
        (∀ t : ℕ, ‖f^[t] X₀ - P‖ ≤ K ^ t / (1 - K) * ‖f X₀ - X₀‖) ∧
        (∀ t : ℕ, 1 ≤ t → ‖f^[t] X₀ - P‖ ≤ K / (1 - K) * ‖f^[t] X₀ - f^[t - 1] X₀‖) ∧
        (∀ t : ℕ, 1 ≤ t → ‖f^[t] X₀ - P‖ ≤ K * ‖f^[t - 1] X₀ - P‖) := by
  have hCon : IsContractiveOn D K f := by
    refine ⟨hK₀, hK₁, fun X hX Y hY ↦ ?_⟩
    exact hDconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hf
      (fun Z hZ ↦ matrix_opNorm_le_of_entry_le (df Z) hK₀ (hBound Z hZ)) hY hX
  exact banach_fixed_point hDne hDcl hfMap hCon

/-- Positive-dimensions specialization of `matrix_banach_fixed_point` where `0 ≤ K` is inferred
from nonemptiness of `D`. -/
theorem matrix_banach_fixed_point_neZero {n d : ℕ} [NeZero n] [NeZero d]
    {D : Set (Fin n → Fin d → ℝ)}
    (hDne : D.Nonempty) (hDcl : IsClosed D) (hDconv : Convex ℝ D)
    {f : (Fin n → Fin d → ℝ) → (Fin n → Fin d → ℝ)}
    {df : (Fin n → Fin d → ℝ) → (Fin n → Fin d → ℝ) →L[ℝ] (Fin n → Fin d → ℝ)}
    (hf : ∀ X ∈ D, HasFDerivWithinAt f (df X) D X) (hfMap : MapsTo f D D)
    {K : ℝ} (hK₁ : K < 1)
    (hBound : ∀ X ∈ D, ∀ i k : Fin n, ∀ j l : Fin d,
      |(df X (Pi.single k (Pi.single l 1))) i j| ≤ K / ((n : ℝ) * (d : ℝ))) :
    (∃! P, IsFixedPtOn D f P) ∧
      ∀ P, IsFixedPtOn D f P → ∀ X₀ ∈ D,
        (∀ t : ℕ, f^[t] X₀ ∈ D) ∧
        Tendsto (fun t ↦ f^[t] X₀) atTop (𝓝 P) ∧
        (∀ t : ℕ, ‖f^[t] X₀ - P‖ ≤ K ^ t / (1 - K) * ‖f X₀ - X₀‖) ∧
        (∀ t : ℕ, 1 ≤ t → ‖f^[t] X₀ - P‖ ≤ K / (1 - K) * ‖f^[t] X₀ - f^[t - 1] X₀‖) ∧
        (∀ t : ℕ, 1 ≤ t → ‖f^[t] X₀ - P‖ ≤ K * ‖f^[t - 1] X₀ - P‖) := by
  have ⟨X₀, hX₀⟩ := hDne
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hnd : (0 : ℝ) < (n : ℝ) * (d : ℝ) := mul_pos hn hd
  have h0le : 0 ≤ K / ((n : ℝ) * (d : ℝ)) :=
    le_trans (abs_nonneg _) (hBound X₀ hX₀ 0 0 0 0)
  have hK₀ : 0 ≤ K := by
    rw [← div_mul_cancel₀ K hnd.ne']
    exact mul_nonneg h0le hnd.le
  exact matrix_banach_fixed_point hDne hDcl hDconv hf hfMap hK₀ hK₁ hBound

end MatrixCase

/-! ### One-Dimensional Interval Theorems, Examples, and Quadratic Impossibility -/

section ExamplesAndQuadratic

/-- Brouwer fixed-point theorem on a closed interval `[a, b]`: a continuous self-map of `[a, b]`
has at least one fixed point in `[a, b]`. -/
theorem brouwer_1d_Icc {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hgCont : ContinuousOn g (Icc a b)) (hgMap : MapsTo g (Icc a b) (Icc a b)) :
    ∃ p ∈ Icc a b, IsFixedPt g p := by
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb_mem : b ∈ Icc a b := right_mem_Icc.mpr hab
  have ha : a ≤ g a := (hgMap ha_mem).1
  have hb : g b ≤ b := (hgMap hb_mem).2
  have hCont : ContinuousOn (fun x ↦ g x - x) (Icc a b) := hgCont.sub continuousOn_id
  have hZero : (0 : ℝ) ∈ Icc (g b - b) (g a - a) := ⟨sub_nonpos.mpr hb, sub_nonneg.mpr ha⟩
  obtain ⟨p, hp, hpEq⟩ :=
    isPreconnected_Icc.intermediate_value hb_mem ha_mem hCont hZero
  exact ⟨p, hp, sub_eq_zero.mp hpEq⟩

/-- Banach fixed-point theorem on a closed interval `[a, b]`: a differentiable self-map of `[a, b]`
with `|g'(x)| ≤ k < 1` has a unique fixed point in `[a, b]`. -/
theorem banach_1d_Icc {a b : ℝ} (hab : a ≤ b) {g g' : ℝ → ℝ}
    (hg : ∀ x ∈ Icc a b, HasDerivWithinAt g (g' x) (Icc a b) x)
    (hgMap : MapsTo g (Icc a b) (Icc a b))
    {k : ℝ} (hk : k < 1) (hkBound : ∀ x ∈ Icc a b, |g' x| ≤ k) :
    ∃! p, IsFixedPtOn (Icc a b) g p :=
  (scalar_banach_fixed_point (nonempty_Icc.mpr hab) isClosed_Icc (convex_Icc a b)
    hg hgMap hk hkBound).1

/-- Success Case: `g x = (x ^ 2 - 1) / 3` has a unique fixed point in `[-1, 1]`. -/
theorem success_case_quadratic :
    ∃! p, IsFixedPtOn (Icc (-1 : ℝ) 1) (fun x ↦ (x ^ 2 - 1) / 3) p := by
  refine banach_1d_Icc (by norm_num) (g' := fun x ↦ 2 * x / 3) (fun x _ ↦ ?_) ?_
    (k := 2 / 3) (by norm_num) ?_
  · simpa using (((hasDerivAt_pow 2 x).sub_const 1).div_const 3).hasDerivWithinAt
  · intro x hx
    rw [mem_Icc] at hx ⊢
    constructor <;> nlinarith
  · intro x hx
    rw [mem_Icc] at hx
    rw [abs_le]
    constructor <;> linarith

/-- Failed Case 1: `g x = (x ^ 2 - 1) / 3` has a unique fixed point in `[3, 4]`, even though
`g 4 ∉ [3, 4]` and `deriv g 4 > 1`. -/
theorem failed_case_one_quadratic :
    let g : ℝ → ℝ := fun x ↦ (x ^ 2 - 1) / 3
    (∃! p, IsFixedPtOn (Icc (3 : ℝ) 4) g p) ∧ g 4 ∉ Icc (3 : ℝ) 4 ∧ 1 < deriv g 4 := by
  intro g
  let p₀ : ℝ := (3 + Real.sqrt 13) / 2
  have hs13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have h3_lt : (3 : ℝ) < Real.sqrt 13 := by
    nlinarith [Real.sqrt_nonneg 13]
  have hlt_4 : Real.sqrt 13 < 4 := by
    nlinarith [Real.sqrt_nonneg 13]
  have hp₀_mem : p₀ ∈ Icc (3 : ℝ) 4 := by
    dsimp [p₀]
    exact ⟨by linarith, by linarith⟩
  have hp₀_fix : g p₀ = p₀ := by
    dsimp [g, p₀]
    nlinarith
  have hUniq : ∃! p, IsFixedPtOn (Icc (3 : ℝ) 4) g p := by
    refine ⟨p₀, ⟨hp₀_mem, hp₀_fix⟩, fun q ⟨hqmem, hqfix⟩ ↦ ?_⟩
    have hq_eq : q ^ 2 - 3 * q - 1 = 0 := by
      change (q ^ 2 - 1) / 3 = q at hqfix
      linarith
    have hp_eq : p₀ ^ 2 - 3 * p₀ - 1 = 0 := by
      dsimp [p₀]
      nlinarith
    have hfac : (q - p₀) * (q + p₀ - 3) = 0 := by linear_combination hq_eq - hp_eq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact sub_eq_zero.mp h1
    · exfalso
      have hq3 : 3 ≤ q := hqmem.1
      have hp3 : 3 ≤ p₀ := hp₀_mem.1
      linarith
  have hg4 : g 4 ∉ Icc (3 : ℝ) 4 := by
    dsimp [g]
    norm_num
  have hderiv4 : 1 < deriv g 4 := by
    have hd : HasDerivAt g (2 * (4 : ℝ) / 3) 4 := by
      simpa [g] using ((hasDerivAt_pow 2 (4 : ℝ)).sub_const 1).div_const 3
    rw [hd.deriv]
    norm_num
  exact ⟨hUniq, hg4, hderiv4⟩

/-- Failed Case 2: `g x = (3 : ℝ) ^ (-x)` has a unique fixed point in `[0, 1]`, even though
`|deriv g 0| > 1`. -/
theorem failed_case_two_exp :
    let g : ℝ → ℝ := fun x ↦ (3 : ℝ) ^ (-x)
    (∃! p, IsFixedPtOn (Icc (0 : ℝ) 1) g p) ∧ 1 < |deriv g 0| := by
  intro g
  have hgCont : Continuous g := continuous_const.rpow continuous_neg (fun _ ↦ Or.inl (by norm_num))
  have hgMap : MapsTo g (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
    intro x hx
    rw [mem_Icc] at hx ⊢
    refine ⟨(Real.rpow_pos_of_pos (by norm_num) (-x)).le, ?_⟩
    calc (3 : ℝ) ^ (-x)
        ≤ (3 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 := Real.rpow_zero 3
  obtain ⟨p, hpMem, hpFix⟩ := brouwer_1d_Icc (by norm_num) hgCont.continuousOn hgMap
  have hUniq : ∃! q, IsFixedPtOn (Icc (0 : ℝ) 1) g q := by
    refine ⟨p, ⟨hpMem, hpFix⟩, fun q ⟨_, hqFix⟩ ↦ ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (3 : ℝ) ^ (-p) < (3 : ℝ) ^ (-q) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3) (neg_lt_neg hlt)
      change g p < g q at h1
      rw [hpFix, hqFix] at h1
      exact hlt.not_gt h1
    · have h1 : (3 : ℝ) ^ (-q) < (3 : ℝ) ^ (-p) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3) (neg_lt_neg hgt)
      change g q < g p at h1
      rw [hpFix, hqFix] at h1
      exact hgt.not_gt h1
  have hderiv0 : 1 < |deriv g 0| := by
    have hcomp : HasDerivAt g (Real.log 3 * (-1) * (3 : ℝ) ^ (-0 : ℝ)) 0 :=
      (hasDerivAt_neg (0 : ℝ)).const_rpow (by norm_num : (0 : ℝ) < 3)
    rw [hcomp.deriv]
    simp only [neg_zero, Real.rpow_zero, mul_neg, mul_one, abs_neg]
    have hlog3 : 1 < Real.log 3 := lt_trans (by norm_num) Real.log_three_gt_d9
    rwa [abs_of_pos (lt_trans zero_lt_one hlog3)]
  exact ⟨hUniq, hderiv0⟩

/-- No quadratic polynomial `f x = a * x ^ 2 + b * x + c` (`a ≠ 0`) admits two distinct fixed
points `p₁ ≠ p₂` such that points in neighborhoods of `p₁` and `p₂` both converge to their
respective fixed points under iteration. -/
theorem quadratic_not_two_attracting_fixedPoints {a b c : ℝ} (ha : a ≠ 0) :
    let f : ℝ → ℝ := fun x ↦ a * x ^ 2 + b * x + c
    ¬ ∃ p₁ p₂ : ℝ, p₁ ≠ p₂ ∧ IsFixedPt f p₁ ∧ IsFixedPt f p₂ ∧
        (∃ ε₁ > 0, ∀ x₀, |x₀ - p₁| < ε₁ → Tendsto (fun t ↦ f^[t] x₀) atTop (𝓝 p₁)) ∧
        (∃ ε₂ > 0, ∀ x₀, |x₀ - p₂| < ε₂ → Tendsto (fun t ↦ f^[t] x₀) atTop (𝓝 p₂)) := by
  intro f ⟨p₁, p₂, hne, hp₁, hp₂, ⟨ε₁, hε₁, hConv₁⟩, ⟨ε₂, hε₂, hConv₂⟩⟩
  have hsum : a * (p₁ + p₂) + (b - 1) = 0 := by
    have h1 : a * p₁ ^ 2 + b * p₁ + c = p₁ := hp₁
    have h2 : a * p₂ ^ 2 + b * p₂ + c = p₂ := hp₂
    have hdiff : (p₁ - p₂) * (a * (p₁ + p₂) + (b - 1)) = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
  have hdsum : (2 * a * p₁ + b) + (2 * a * p₂ + b) = 2 := by linear_combination 2 * hsum
  have hdne : 2 * a * p₁ + b ≠ 2 * a * p₂ + b := by
    intro heq
    have hmul : 2 * a * (p₁ - p₂) = 0 := by linear_combination heq
    rcases mul_eq_zero.mp hmul with h2a | hpdiff
    · exact ha ((mul_eq_zero.mp h2a).resolve_left two_ne_zero)
    · exact hne (sub_eq_zero.mp hpdiff)
  have hex : ∃ p ε : ℝ, IsFixedPt f p ∧ 0 < ε ∧ 1 < 2 * a * p + b ∧
      ∀ x₀, |x₀ - p| < ε → Tendsto (fun t ↦ f^[t] x₀) atTop (𝓝 p) := by
    rcases lt_or_gt_of_ne hdne with hlt | hgt
    · exact ⟨p₂, ε₂, hp₂, hε₂, by linarith, hConv₂⟩
    · exact ⟨p₁, ε₁, hp₁, hε₁, by linarith, hConv₁⟩
  obtain ⟨p, ε, hp, hε, hderiv, hConv⟩ := hex
  set δ : ℝ := (2 * a * p + b) - 1
  have hδ : 0 < δ := sub_pos.mpr hderiv
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · set x₀ : ℝ := p - ε / 2
    have hx₀_lt : |x₀ - p| < ε := by
      have : x₀ - p = -(ε / 2) := by ring
      rw [this, abs_neg, abs_of_pos (half_pos hε)]
      linarith
    have hstep : ∀ t : ℕ, f^[t] x₀ ≤ p - ε / 2 := by
      intro t
      induction t with
      | zero => simp [x₀]
      | succ t ih =>
        rw [iterate_succ_apply']
        have hfp : a * p ^ 2 + b * p + c = p := hp
        have hd_eq : 2 * a * p + b = 1 + δ := by ring
        set u : ℝ := p - f^[t] x₀
        have hu : ε / 2 ≤ u := by linarith
        have hval : f (f^[t] x₀) = p - ((1 + δ) * u + (-a) * u ^ 2) := by
          dsimp [f]
          linear_combination hfp - u * hd_eq
        have hquad : 0 ≤ (-a) * u ^ 2 := mul_nonneg (by linarith) (sq_nonneg u)
        have hdu : 0 ≤ δ * u := mul_nonneg hδ.le (by linarith)
        rw [hval]
        linarith
    have hlim : p ≤ p - ε / 2 :=
      le_of_tendsto_of_tendsto (hConv x₀ hx₀_lt) tendsto_const_nhds (Eventually.of_forall hstep)
    linarith
  · set x₀ : ℝ := p + ε / 2
    have hx₀_lt : |x₀ - p| < ε := by
      have : x₀ - p = ε / 2 := by ring
      rw [this, abs_of_pos (half_pos hε)]
      linarith
    have hstep : ∀ t : ℕ, p + ε / 2 ≤ f^[t] x₀ := by
      intro t
      induction t with
      | zero => simp [x₀]
      | succ t ih =>
        rw [iterate_succ_apply']
        have hfp : a * p ^ 2 + b * p + c = p := hp
        have hd_eq : 2 * a * p + b = 1 + δ := by ring
        set u : ℝ := f^[t] x₀ - p
        have hu : ε / 2 ≤ u := by linarith
        have hval : f (f^[t] x₀) = p + ((1 + δ) * u + a * u ^ 2) := by
          dsimp [f]
          linear_combination hfp + u * hd_eq
        have hquad : 0 ≤ a * u ^ 2 := mul_nonneg ha_pos.le (sq_nonneg u)
        have hdu : 0 ≤ δ * u := mul_nonneg hδ.le (by linarith)
        rw [hval]
        linarith
    have hlim : p + ε / 2 ≤ p :=
      le_of_tendsto_of_tendsto tendsto_const_nhds (hConv x₀ hx₀_lt) (Eventually.of_forall hstep)
    linarith

end ExamplesAndQuadratic

end Papers.arxiv_2410_11279
