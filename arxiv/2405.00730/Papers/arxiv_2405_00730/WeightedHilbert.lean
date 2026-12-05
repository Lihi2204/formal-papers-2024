module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vina Apriliani, Masato Kimura, Hiroshi
   Ohtsuka, "Two-step minimization approach to an $L^\infty$-constrained variational problem
   with a generalized potential", arXiv:2405.00730, https://arxiv.org/abs/2405.00730. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.RealLineLocal
public import Papers.arxiv_2405_00730.Decomposition
public import Papers.arxiv_2405_00730.Defs

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Real.Sign
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Bounded Positive Potentials and First-Step Minimizers

This module formalizes Section 3 (`\label{sec:2.1}`) of *Two-step minimization approach to an
$L^\infty$-constrained variational problem with a generalized potential* (`arXiv:2405.00730`),
proved unconditionally under standard Lean axioms:

1. The weighted inner product `weightedInner` and weighted norm `weightedNorm` on $H^1(\mathbb{R})$
   induced by a bounded positive potential $V_0 \in L^\infty(\mathbb{R})$ with
   $\mathrm{ess\,inf}_{\mathbb{R}} V_0 > 0$, the identity `energy_ofLp_top_eq`, and equivalence
   with the standard $H^1(\mathbb{R})$ norm (`weightedNorm_equiv`).
2. Existence, uniqueness, $W^{2,\infty}(\mathbb{R} \setminus \{a\})$ Euler–Lagrange regularity,
   and two-sided exponential and derivative estimates for the first-step minimizer $u_a \in K_a$
   (`existsUnique_boundedPositive_firstStepMin`, Theorem `\ref{th1}`).
3. Asymptotics, strict monotonicity of $a \mapsto F(a; V)$, and characterization of $M(V)$ for
   bounded measurable nondecreasing potentials (`nondecreasing_potential_properties`,
   Theorem `\ref{nondecreasingV}`).

## Main declarations

* `Papers.«arxiv-2405.00730».weightedInner`, `Papers.«arxiv-2405.00730».weightedNorm`,
  `Papers.«arxiv-2405.00730».energy_ofLp_top_eq`, `Papers.«arxiv-2405.00730».weightedNorm_equiv`.
* `Papers.«arxiv-2405.00730».existsUnique_boundedPositive_firstStepMin`: Theorem `\ref{th1}`
  (`\eqref{uaua}`, `\eqref{p1}`–`\eqref{p3}`).
* `Papers.«arxiv-2405.00730».nondecreasing_potential_properties`: Theorem `\ref{nondecreasingV}`.

## Source correspondence

* Section 3 (`\label{sec:2.1}`, `\eqref{bddV}`, `\eqref{Fa}`, Theorem `\ref{th1}`,
  `\eqref{uaua}`, `\eqref{p1}`–`\eqref{p3}`, Theorem `\ref{nondecreasingV}`) of
  `main.tex` (`arXiv:2405.00730`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2405_00730

open TauCeti TauCeti.W1p

/-! ### Weighted inner product, weighted norm, and norm equivalence -/

/-- Weighted inner product $(u, v)_{V_0} := \int_{\mathbb{R}} (u'(x) v'(x) + V_0(x) u(x) v(x))\,dx$
on $H^1(\mathbb{R})$ for $V_0 \in L^\infty(\mathbb{R})$. -/
def weightedInner (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) (u v : H1R) : ℝ :=
  ∫ x, ((h1DerivL u : ℝ → ℝ) x * (h1DerivL v : ℝ → ℝ) x +
    (V₀ : ℝ → ℝ) x * realLineEval u x * realLineEval v x)

/-- Definitional formula for `weightedInner`. -/
theorem weightedInner_def (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) (u v : H1R) :
    weightedInner V₀ u v =
      ∫ x, ((h1DerivL u : ℝ → ℝ) x * (h1DerivL v : ℝ → ℝ) x +
        (V₀ : ℝ → ℝ) x * realLineEval u x * realLineEval v x) := by
  rw [weightedInner]

private lemma integrable_h1DerivL_mul (u v : H1R) :
    Integrable (fun x ↦ (h1DerivL u : ℝ → ℝ) x * (h1DerivL v : ℝ → ℝ) x) volume :=
  (Lp.memLp (h1DerivL u)).integrable_mul (Lp.memLp (h1DerivL v))

private lemma integrable_weightedInner_integrand (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) (u v : H1R) :
    Integrable (fun x ↦ (h1DerivL u : ℝ → ℝ) x * (h1DerivL v : ℝ → ℝ) x +
      (V₀ : ℝ → ℝ) x * realLineEval u x * realLineEval v x) volume :=
  (integrable_h1DerivL_mul u v).add (integrable_lp_mul_realLineEval V₀ u v)

/-- Symmetry of `weightedInner V₀`. -/
theorem weightedInner_symm (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) (u v : H1R) :
    weightedInner V₀ u v = weightedInner V₀ v u := by
  rw [weightedInner_def, weightedInner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  ring

/-- Left additivity of `weightedInner V₀`. -/
theorem weightedInner_add_left (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) (u₁ u₂ v : H1R) :
    weightedInner V₀ (u₁ + u₂) v = weightedInner V₀ u₁ v + weightedInner V₀ u₂ v := by
  rw [weightedInner_def, weightedInner_def, weightedInner_def,
    ← integral_add (integrable_weightedInner_integrand V₀ u₁ v)
      (integrable_weightedInner_integrand V₀ u₂ v)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (h1DerivL u₁) (h1DerivL u₂)] with x hx
  have hd : (h1DerivL (u₁ + u₂) : ℝ → ℝ) x =
      (h1DerivL u₁ : ℝ → ℝ) x + (h1DerivL u₂ : ℝ → ℝ) x := by
    rw [map_add, hx, Pi.add_apply]
  simp only [hd, realLineEval_add]
  ring

/-- Left homogeneity of `weightedInner V₀`. -/
theorem weightedInner_smul_left (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) (c : ℝ) (u v : H1R) :
    weightedInner V₀ (c • u) v = c * weightedInner V₀ u v := by
  rw [weightedInner_def, weightedInner_def, ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c (h1DerivL u)] with x hx
  have hd : (h1DerivL (c • u) : ℝ → ℝ) x = c * (h1DerivL u : ℝ → ℝ) x := by
    rw [map_smul, hx, Pi.smul_apply, smul_eq_mul]
  simp only [hd, realLineEval_smul]
  ring

private lemma weightedInner_sub_left (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) (u₁ u₂ v : H1R) :
    weightedInner V₀ (u₁ - u₂) v = weightedInner V₀ u₁ v - weightedInner V₀ u₂ v := by
  rw [sub_eq_add_neg, weightedInner_add_left, ← neg_one_smul ℝ u₂, weightedInner_smul_left]
  ring

private lemma weightedInner_midpoint_identity (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) (u v : H1R) :
    weightedInner V₀ ((1 / 2 : ℝ) • (u + v)) ((1 / 2 : ℝ) • (u + v)) =
      (1 / 2 : ℝ) * weightedInner V₀ u u + (1 / 2 : ℝ) * weightedInner V₀ v v -
        (1 / 4 : ℝ) * weightedInner V₀ (u - v) (u - v) := by
  have h1 : weightedInner V₀ (u + v) (u + v) =
      weightedInner V₀ u u + 2 * weightedInner V₀ u v + weightedInner V₀ v v := by
    rw [weightedInner_add_left, weightedInner_symm V₀ u (u + v), weightedInner_add_left,
      weightedInner_symm V₀ v (u + v), weightedInner_add_left, weightedInner_symm V₀ v u]
    ring
  have h2 : weightedInner V₀ (u - v) (u - v) =
      weightedInner V₀ u u - 2 * weightedInner V₀ u v + weightedInner V₀ v v := by
    rw [weightedInner_sub_left, weightedInner_symm V₀ u (u - v), weightedInner_sub_left,
      weightedInner_symm V₀ v (u - v), weightedInner_sub_left, weightedInner_symm V₀ v u]
    ring
  rw [weightedInner_smul_left, weightedInner_symm V₀ _ ((1 / 2 : ℝ) • (u + v)),
    weightedInner_smul_left, h1, h2]
  ring

/-- Weighted norm $\|u\|_{V_0} := (u, u)_{V_0}^{1/2}$ on $H^1(\mathbb{R})$. -/
def weightedNorm (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) (u : H1R) : ℝ :=
  Real.sqrt (weightedInner V₀ u u)

/-- Definitional formula for `weightedNorm`. -/
theorem weightedNorm_def (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) (u : H1R) :
    weightedNorm V₀ u = Real.sqrt (weightedInner V₀ u u) := by
  rw [weightedNorm]

/-- Nonnegativity of `weightedNorm`. -/
theorem weightedNorm_nonneg (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) (u : H1R) :
    0 ≤ weightedNorm V₀ u :=
  Real.sqrt_nonneg _

/-- Identity $I(u; V_0) = (u, u)_{V_0}$ for $V_0 \in L^\infty(\mathbb{R})$. -/
theorem energy_ofLp_top_eq (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) (u : H1R) :
    energy u (ofLp ⊤ V₀) = weightedInner V₀ u u := by
  rw [energy_def, ofLp_apply, weightedInner_def,
    integral_add (integrable_h1DerivL_mul u u) (integrable_lp_mul_realLineEval V₀ u u)]
  congr 1
  rw [← Lp.integral_norm_sq_eq_norm_sq (h1DerivL u)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, sq_abs, sq]

theorem ae_essInf_le_of_memLp_top (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      essInf (V₀ : ℝ → ℝ) (volume : Measure ℝ) ≤ (V₀ : ℝ → ℝ) x := by
  have hae_bd : ∀ᵐ x ∂(volume : Measure ℝ), |(V₀ : ℝ → ℝ) x| ≤ ‖V₀‖ := by
    filter_upwards [Lp.ae_norm_le_norm_top V₀] with x hx
    rwa [← Real.norm_eq_abs]
  have hbd_lo : IsBoundedUnder (· ≥ ·) (ae (volume : Measure ℝ)) (V₀ : ℝ → ℝ) :=
    ⟨-‖V₀‖, eventually_map.mpr (hae_bd.mono fun _ hx ↦ (abs_le.mp hx).1)⟩
  exact ae_essInf_le hbd_lo

theorem ae_le_essSup_of_memLp_top (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      (V₀ : ℝ → ℝ) x ≤ essSup (V₀ : ℝ → ℝ) (volume : Measure ℝ) := by
  have hae_bd : ∀ᵐ x ∂(volume : Measure ℝ), |(V₀ : ℝ → ℝ) x| ≤ ‖V₀‖ := by
    filter_upwards [Lp.ae_norm_le_norm_top V₀] with x hx
    rwa [← Real.norm_eq_abs]
  have hbd_hi : IsBoundedUnder (· ≤ ·) (ae (volume : Measure ℝ)) (V₀ : ℝ → ℝ) :=
    ⟨‖V₀‖, eventually_map.mpr (hae_bd.mono fun _ hx ↦ (abs_le.mp hx).2)⟩
  exact ae_le_essSup hbd_hi

theorem zero_lt_essSup_of_isBoundedPositive {V₀ : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hV₀ : IsBoundedPositive V₀) :
    0 < essSup (V₀ : ℝ → ℝ) (volume : Measure ℝ) :=
  lt_of_lt_of_le (isBoundedPositive_iff.mp hV₀) (essInf_le_essSup_of_memLp_top V₀)

private lemma integral_realLineEval_sq_eq_norm_sq (u : H1R) :
    ∫ x, (realLineEval u x) ^ 2 = ‖h1ValueL u‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (h1ValueL u)]
  refine integral_congr_ae ?_
  filter_upwards [h1ValueL_ae_eq_realLineEval u] with x hx
  rw [Real.norm_eq_abs, sq_abs, hx]

private lemma integral_h1DerivL_sq_eq_norm_sq (u : H1R) :
    ∫ x, (h1DerivL u : ℝ → ℝ) x * (h1DerivL u : ℝ → ℝ) x = ‖h1DerivL u‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (h1DerivL u)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, sq_abs, sq]

private lemma integrable_realLineEval_sq (u : H1R) :
    Integrable (fun x ↦ (realLineEval u x) ^ 2) volume :=
  (integrable_realLineEval_mul u u).congr (Eventually.of_forall fun _ ↦ (sq _).symm)

/-- Coercive lower bound $(u, u)_{V_0} \ge \min(1, v_0) \|u\|_{H^1(\mathbb{R})}^2$ when
$V_0 \in L^\infty(\mathbb{R})$ satisfies $v_0 := \mathrm{ess\,inf}_{\mathbb{R}} V_0 > 0$. -/
theorem min_one_essInf_mul_norm_sq_le_weightedInner {V₀ : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hV₀ : IsBoundedPositive V₀) (u : H1R) :
    min 1 (essInf (V₀ : ℝ → ℝ) (volume : Measure ℝ)) * ‖u‖ ^ 2 ≤
      weightedInner V₀ u u := by
  set v₀ : ℝ := essInf (V₀ : ℝ → ℝ) (volume : Measure ℝ)
  have hv₀ : 0 < v₀ := isBoundedPositive_iff.mp hV₀
  rw [norm_sq_h1_eq u, weightedInner_def,
    integral_add (integrable_h1DerivL_mul u u) (integrable_lp_mul_realLineEval V₀ u u),
    integral_h1DerivL_sq_eq_norm_sq u]
  have hint_le : v₀ * ‖h1ValueL u‖ ^ 2 ≤
      ∫ x, (V₀ : ℝ → ℝ) x * realLineEval u x * realLineEval u x := by
    rw [← integral_realLineEval_sq_eq_norm_sq u, ← MeasureTheory.integral_const_mul]
    refine integral_mono_ae ((integrable_realLineEval_sq u).const_mul v₀)
      (integrable_lp_mul_realLineEval V₀ u u) ?_
    filter_upwards [ae_essInf_le_of_memLp_top V₀] with x hx
    calc v₀ * (realLineEval u x) ^ 2 ≤ (V₀ : ℝ → ℝ) x * (realLineEval u x) ^ 2 :=
          mul_le_mul_of_nonneg_right hx (sq_nonneg _)
      _ = (V₀ : ℝ → ℝ) x * realLineEval u x * realLineEval u x := by ring
  calc min 1 v₀ * (‖h1ValueL u‖ ^ 2 + ‖h1DerivL u‖ ^ 2)
      = min 1 v₀ * ‖h1DerivL u‖ ^ 2 + min 1 v₀ * ‖h1ValueL u‖ ^ 2 := by ring
    _ ≤ 1 * ‖h1DerivL u‖ ^ 2 + v₀ * ‖h1ValueL u‖ ^ 2 := by
        gcongr
        · exact min_le_left 1 v₀
        · exact min_le_right 1 v₀
    _ ≤ ‖h1DerivL u‖ ^ 2 + ∫ x, (V₀ : ℝ → ℝ) x * realLineEval u x * realLineEval u x := by
        linarith

/-- Coercive upper bound $(u, u)_{V_0} \le \max(1, v_1) \|u\|_{H^1(\mathbb{R})}^2$ for
$V_0 \in L^\infty(\mathbb{R})$ with $v_1 := \mathrm{ess\,sup}_{\mathbb{R}} V_0$. -/
theorem weightedInner_le_max_one_essSup_mul_norm_sq (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) (u : H1R) :
    weightedInner V₀ u u ≤
      max 1 (essSup (V₀ : ℝ → ℝ) (volume : Measure ℝ)) * ‖u‖ ^ 2 := by
  set v₁ : ℝ := essSup (V₀ : ℝ → ℝ) (volume : Measure ℝ)
  rw [norm_sq_h1_eq u, weightedInner_def,
    integral_add (integrable_h1DerivL_mul u u) (integrable_lp_mul_realLineEval V₀ u u),
    integral_h1DerivL_sq_eq_norm_sq u]
  have hint_le : ∫ x, (V₀ : ℝ → ℝ) x * realLineEval u x * realLineEval u x ≤
      v₁ * ‖h1ValueL u‖ ^ 2 := by
    rw [← integral_realLineEval_sq_eq_norm_sq u, ← MeasureTheory.integral_const_mul]
    refine integral_mono_ae (integrable_lp_mul_realLineEval V₀ u u)
      ((integrable_realLineEval_sq u).const_mul v₁) ?_
    filter_upwards [ae_le_essSup_of_memLp_top V₀] with x hx
    calc (V₀ : ℝ → ℝ) x * realLineEval u x * realLineEval u x
        = (V₀ : ℝ → ℝ) x * (realLineEval u x) ^ 2 := by ring
      _ ≤ v₁ * (realLineEval u x) ^ 2 := mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  calc ‖h1DerivL u‖ ^ 2 + ∫ x, (V₀ : ℝ → ℝ) x * realLineEval u x * realLineEval u x
      ≤ 1 * ‖h1DerivL u‖ ^ 2 + v₁ * ‖h1ValueL u‖ ^ 2 := by linarith
    _ ≤ max 1 v₁ * ‖h1DerivL u‖ ^ 2 + max 1 v₁ * ‖h1ValueL u‖ ^ 2 := by
        gcongr
        · exact le_max_left 1 v₁
        · exact le_max_right 1 v₁
    _ = max 1 v₁ * (‖h1ValueL u‖ ^ 2 + ‖h1DerivL u‖ ^ 2) := by ring

/-- Equivalence between the weighted norm $\|u\|_{V_0}$ and the standard $H^1(\mathbb{R})$ norm
$\|u\|_{H^1(\mathbb{R})}$ under `IsBoundedPositive V₀`. -/
theorem weightedNorm_equiv {V₀ : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hV₀ : IsBoundedPositive V₀) (u : H1R) :
    Real.sqrt (min 1 (essInf (V₀ : ℝ → ℝ) (volume : Measure ℝ))) * ‖u‖ ≤
        weightedNorm V₀ u ∧
      weightedNorm V₀ u ≤
        Real.sqrt (max 1 (essSup (V₀ : ℝ → ℝ) (volume : Measure ℝ))) * ‖u‖ := by
  set v₀ : ℝ := essInf (V₀ : ℝ → ℝ) (volume : Measure ℝ)
  set v₁ : ℝ := essSup (V₀ : ℝ → ℝ) (volume : Measure ℝ)
  have hmin : 0 < min 1 v₀ := lt_min zero_lt_one (isBoundedPositive_iff.mp hV₀)
  have hmax : 0 < max 1 v₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 v₁)
  rw [weightedNorm_def]
  refine ⟨?_, ?_⟩
  · have h := Real.sqrt_le_sqrt (min_one_essInf_mul_norm_sq_le_weightedInner hV₀ u)
    rwa [Real.sqrt_mul hmin.le, Real.sqrt_sq (norm_nonneg u)] at h
  · have h := Real.sqrt_le_sqrt (weightedInner_le_max_one_essSup_mul_norm_sq V₀ u)
    rwa [Real.sqrt_mul hmax.le, Real.sqrt_sq (norm_nonneg u)] at h

/-! ### Existence, uniqueness, nonnegativity, and convexity of first-step minimizers -/

private lemma continuous_energy_ofLp_top (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) :
    Continuous (fun u : H1R ↦ energy u (ofLp ⊤ V₀)) := by
  have h1 : Continuous (fun u : H1R ↦ ‖h1DerivL u‖ ^ 2) :=
    (continuous_norm.comp h1DerivL.continuous).pow 2
  have h2 : Continuous (fun u : H1R ↦ (ofLp ⊤ V₀).val u u) := by
    have hbilin : Continuous (fun p : H1R × H1R ↦ (ofLp ⊤ V₀).val p.1 p.2) :=
      (ofLp ⊤ V₀).val.isBoundedBilinearMap.continuous
    exact hbilin.comp (continuous_id.prodMk continuous_id)
  simp only [energy_def]
  exact h1.add h2

private lemma convexOn_energy_ofLp_top {V₀ : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hV₀ : IsBoundedPositive V₀) :
    ConvexOn ℝ univ (fun u : H1R ↦ energy u (ofLp ⊤ V₀)) := by
  refine ⟨convex_univ, fun u _ v _ c d hc hd hcd ↦ ?_⟩
  simp only [energy_ofLp_top_eq, smul_eq_mul]
  have hquad : weightedInner V₀ (c • u + d • v) (c • u + d • v) =
      c ^ 2 * weightedInner V₀ u u + 2 * c * d * weightedInner V₀ u v +
        d ^ 2 * weightedInner V₀ v v := by
    rw [weightedInner_add_left, weightedInner_symm V₀ (c • u) (c • u + d • v),
      weightedInner_add_left, weightedInner_symm V₀ (d • v) (c • u + d • v),
      weightedInner_add_left, weightedInner_smul_left, weightedInner_symm V₀ u (c • u),
      weightedInner_smul_left, weightedInner_symm V₀ (d • v) (c • u),
      weightedInner_smul_left, weightedInner_symm V₀ u (d • v), weightedInner_smul_left,
      weightedInner_smul_left, weightedInner_symm V₀ v (d • v), weightedInner_smul_left,
      weightedInner_symm V₀ v u]
    ring
  have hdiff_nonneg : 0 ≤ weightedInner V₀ (u - v) (u - v) := by
    have hmin : 0 ≤ min 1 (essInf (V₀ : ℝ → ℝ) (volume : Measure ℝ)) * ‖u - v‖ ^ 2 :=
      mul_nonneg (le_min zero_le_one (isBoundedPositive_iff.mp hV₀).le) (sq_nonneg _)
    exact hmin.trans (min_one_essInf_mul_norm_sq_le_weightedInner hV₀ (u - v))
  have hdiff_exp : weightedInner V₀ (u - v) (u - v) =
      weightedInner V₀ u u - 2 * weightedInner V₀ u v + weightedInner V₀ v v := by
    rw [weightedInner_sub_left, weightedInner_symm V₀ u (u - v), weightedInner_sub_left,
      weightedInner_symm V₀ v (u - v), weightedInner_sub_left, weightedInner_symm V₀ v u]
    ring
  have hcd_nonneg : 0 ≤ c * d * weightedInner V₀ (u - v) (u - v) :=
    mul_nonneg (mul_nonneg hc hd) hdiff_nonneg
  have hc_sub : c - c ^ 2 = c * d := by
    calc c - c ^ 2 = c * (c + d) - c ^ 2 := by rw [hcd, mul_one]
      _ = c * d := by ring
  have hd_sub : d - d ^ 2 = c * d := by
    calc d - d ^ 2 = d * (c + d) - d ^ 2 := by rw [hcd, mul_one]
      _ = c * d := by ring
  rw [hquad]
  linarith [show c * d * weightedInner V₀ (u - v) (u - v) =
      (c - c ^ 2) * weightedInner V₀ u u - 2 * c * d * weightedInner V₀ u v +
        (d - d ^ 2) * weightedInner V₀ v v by rw [hc_sub, hd_sub, hdiff_exp]; ring]

private lemma midpoint_strong_convex_energy {V₀ : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hV₀ : IsBoundedPositive V₀) (u v : H1R) :
    energy ((1 / 2 : ℝ) • (u + v)) (ofLp ⊤ V₀) ≤
      (1 / 2 : ℝ) * energy u (ofLp ⊤ V₀) + (1 / 2 : ℝ) * energy v (ofLp ⊤ V₀) -
        ((2 * min 1 (essInf (V₀ : ℝ → ℝ) (volume : Measure ℝ))) / 8) * ‖u - v‖ ^ 2 := by
  rw [energy_ofLp_top_eq, energy_ofLp_top_eq, energy_ofLp_top_eq, weightedInner_midpoint_identity]
  have hcoerc := min_one_essInf_mul_norm_sq_le_weightedInner hV₀ (u - v)
  linarith

theorem existsUnique_firstStepMin_minimizer {V₀ : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hV₀ : IsBoundedPositive V₀) (a : ℝ) :
    ∃! u_a : H1R, u_a ∈ constraintSet a ∧
      ∀ u ∈ constraintSet a, energy u_a (ofLp ⊤ V₀) ≤ energy u (ofLp ⊤ V₀) := by
  let V : PotentialSpace := ofLp ⊤ V₀
  let v₀ : ℝ := essInf (V₀ : ℝ → ℝ) (volume : Measure ℝ)
  let α : ℝ := min 1 v₀
  have hα : 0 < α := lt_min zero_lt_one (isBoundedPositive_iff.mp hV₀)
  have hcoerc : TauCeti.IsNormCoerciveOn
      (fun u : H1R ↦ (energy u V : EReal)) (constraintSet a) := by
    refine TauCeti.isNormCoerciveOn_of_rpow_norm_le (β := 0) hα (by norm_num : (1 : ℝ) ≤ 2)
      fun u _ ↦ ?_
    rw [EReal.coe_le_coe_iff, sub_zero, energy_ofLp_top_eq]
    exact_mod_cast min_one_essInf_mul_norm_sq_le_weightedInner hV₀ u
  have hlsc : TauCeti.IsWeakSeqLowerSemicontinuousOn
      (fun u : H1R ↦ (energy u V : EReal)) (constraintSet a) :=
    ((convexOn_energy_ofLp_top hV₀).subset (subset_univ _)
      (convex_constraintSet a)).isWeakSeqLowerSemicontinuousOn_coe
      (isClosed_constraintSet a)
      ((continuous_energy_ofLp_top V₀).lowerSemicontinuous.lowerSemicontinuousOn _)
  obtain ⟨u_a, hu_mem, hu_min, _⟩ := TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
    ⟨realLineExp a 1 zero_lt_one, realLineExp_mem_constraintSet a 1 zero_lt_one⟩
    (isWeakSeqClosed_constraintSet a) hlsc (Or.inr hcoerc)
  have hu_min_real : IsMinOn (fun u : H1R ↦ energy u V) (constraintSet a) u_a := by
    intro u hu
    have h := hu_min hu
    rwa [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at h
  have hquad := TauCeti.quadratic_growth_of_midpoint_strong_convex (convex_constraintSet a)
    (fun x _ y _ ↦ midpoint_strong_convex_energy hV₀ x y) hu_mem hu_min_real
  have hquad' : ∀ x ∈ constraintSet a, (α / 2) * ‖x - u_a‖ ^ 2 ≤
      energy x V - energy u_a V := by
    intro x hx
    have h := hquad x hx
    linarith
  refine ⟨u_a, ⟨hu_mem, fun u hu ↦ hu_min_real hu⟩, fun y ⟨hy_mem, hy_min⟩ ↦ ?_⟩
  have hle0 : (α / 2) * ‖y - u_a‖ ^ 2 ≤ 0 := by
    linarith [hquad' y hy_mem, hy_min u_a hu_mem]
  have hsq0 : ‖y - u_a‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle0 (half_pos hα)
  have hnorm0 : ‖y - u_a‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (y - u_a)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

theorem nonneg_realLineEval_of_isMinOn {V₀ : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hV₀ : IsBoundedPositive V₀) {a : ℝ} {u_a : H1R} (hu_mem : u_a ∈ constraintSet a)
    (hu_min : ∀ u ∈ constraintSet a, energy u_a (ofLp ⊤ V₀) ≤ energy u (ofLp ⊤ V₀))
    (x : ℝ) : 0 ≤ realLineEval u_a x := by
  let v : H1R := TauCeti.W1p.abs ENNReal.ofNat_ne_top u_a
  have hv_eval : ∀ t : ℝ, realLineEval v t = |realLineEval u_a t| := fun t ↦
    TauCeti.W1p.realLineEval_abs u_a t
  have hv_mem : v ∈ constraintSet a := by
    rw [mem_constraintSet_iff] at hu_mem ⊢
    refine ⟨?_, ?_⟩
    · rw [hv_eval a, hu_mem.1, _root_.abs_one]
    · rw [realLineSupNorm_def, ← hu_mem.2, realLineSupNorm_def]
      congr 1
      ext r
      simp [hv_eval]
  have hv_energy : energy v (ofLp ⊤ V₀) = energy u_a (ofLp ⊤ V₀) := by
    rw [energy_ofLp_top_eq, energy_ofLp_top_eq, weightedInner_def, weightedInner_def,
      integral_add (integrable_h1DerivL_mul v v) (integrable_lp_mul_realLineEval V₀ v v),
      integral_add (integrable_h1DerivL_mul u_a u_a) (integrable_lp_mul_realLineEval V₀ u_a u_a),
      integral_h1DerivL_sq_eq_norm_sq v, integral_h1DerivL_sq_eq_norm_sq u_a]
    have hgrad : ‖h1DerivL v‖ ^ 2 = ‖h1DerivL u_a‖ ^ 2 := by
      rw [← integral_h1DerivL_sq_eq_norm_sq v, ← integral_h1DerivL_sq_eq_norm_sq u_a]
      refine integral_congr_ae ?_
      have h := TauCeti.W1p.norm_gradient_abs_ae ENNReal.ofNat_ne_top u_a
      filter_upwards [h.filter_mono (ae_mono (by simp))] with t ht
      simp only [coeFn_h1DerivL, ← sq]
      rw [← sq_abs ((W1p.gradient v : ℝ → ℝ) t), ← sq_abs ((W1p.gradient u_a : ℝ → ℝ) t),
        ← Real.norm_eq_abs, ← Real.norm_eq_abs, ht]
    rw [hgrad]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [hv_eval, mul_assoc, ← sq, sq_abs]
  obtain ⟨_, _, huniq⟩ := existsUnique_firstStepMin_minimizer hV₀ a
  have hveq : v = u_a :=
    (huniq v ⟨hv_mem, fun u hu ↦ hv_energy.le.trans (hu_min u hu)⟩).trans
      (huniq u_a ⟨hu_mem, hu_min⟩).symm
  rw [← hveq, hv_eval]
  exact abs_nonneg _

theorem realLineEval_le_one_of_mem_constraintSet {a : ℝ} {u : H1R}
    (hu : u ∈ constraintSet a) (x : ℝ) : realLineEval u x ≤ 1 := by
  calc realLineEval u x ≤ |realLineEval u x| := le_abs_self _
    _ ≤ realLineSupNorm u := abs_realLineEval_le_realLineSupNorm u x
    _ = 1 := (mem_constraintSet_iff.mp hu).2

private lemma convexOn_Ici_of_isMinOn {V₀ : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hV₀ : IsBoundedPositive V₀) {a : ℝ} {u_a : H1R} (hu_mem : u_a ∈ constraintSet a)
    (hu_min : ∀ u ∈ constraintSet a, energy u_a (ofLp ⊤ V₀) ≤ energy u (ofLp ⊤ V₀)) :
    ConvexOn ℝ (Ici a) (realLineEval u_a) := by
  refine ⟨convex_Ici a, fun x₁ hx₁ x₂ hx₂ α β hα hβ hαβ ↦ ?_⟩
  rcases eq_or_ne x₁ x₂ with rfl | hne
  · simp only [smul_eq_mul]
    have hx_eq : α * x₁ + β * x₁ = x₁ := by
      calc α * x₁ + β * x₁ = (α + β) * x₁ := by ring
        _ = x₁ := by rw [hαβ, one_mul]
    have hy_eq : α * realLineEval u_a x₁ + β * realLineEval u_a x₁ = realLineEval u_a x₁ := by
      calc α * realLineEval u_a x₁ + β * realLineEval u_a x₁ =
          (α + β) * realLineEval u_a x₁ := by ring
        _ = realLineEval u_a x₁ := by rw [hαβ, one_mul]
    rw [hx_eq, hy_eq]
  suffices hchord : ∀ {y₁ y₂ : ℝ}, a ≤ y₁ → y₁ < y₂ → ∀ z ∈ Icc y₁ y₂,
      realLineEval u_a z ≤
        realLineEval u_a y₁ +
          ((realLineEval u_a y₂ - realLineEval u_a y₁) / (y₂ - y₁)) * (z - y₁) by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hz_mem : α * x₁ + β * x₂ ∈ Icc x₁ x₂ := by
        have h1 : α * x₁ + β * x₁ = x₁ := by rw [← add_mul, hαβ, one_mul]
        have h2 : α * x₂ + β * x₂ = x₂ := by rw [← add_mul, hαβ, one_mul]
        exact ⟨by nlinarith, by nlinarith⟩
      have h := hchord (mem_Ici.mp hx₁) hlt (α * x₁ + β * x₂) hz_mem
      have hlin : realLineEval u_a x₁ +
          ((realLineEval u_a x₂ - realLineEval u_a x₁) / (x₂ - x₁)) * ((α * x₁ + β * x₂) - x₁) =
          α * realLineEval u_a x₁ + β * realLineEval u_a x₂ := by
        have hsub : (α * x₁ + β * x₂) - x₁ = β * (x₂ - x₁) := by
          calc (α * x₁ + β * x₂) - x₁ = (α * x₁ + β * x₂) - (α + β) * x₁ := by rw [hαβ, one_mul]
            _ = β * (x₂ - x₁) := by ring
        have hne' : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hlt.ne'
        have hdiv : ((realLineEval u_a x₂ - realLineEval u_a x₁) / (x₂ - x₁)) * (β * (x₂ - x₁)) =
            β * (realLineEval u_a x₂ - realLineEval u_a x₁) := by
          field_simp [hne']
        rw [hsub, hdiv]
        calc realLineEval u_a x₁ + β * (realLineEval u_a x₂ - realLineEval u_a x₁)
            = (α + β) * realLineEval u_a x₁ + β * (realLineEval u_a x₂ - realLineEval u_a x₁) := by
                rw [hαβ, one_mul]
          _ = α * realLineEval u_a x₁ + β * realLineEval u_a x₂ := by ring
      simpa only [smul_eq_mul, hlin] using h
    · have hz_mem : α * x₁ + β * x₂ ∈ Icc x₂ x₁ := by
        have h1 : α * x₂ + β * x₂ = x₂ := by rw [← add_mul, hαβ, one_mul]
        have h2 : α * x₁ + β * x₁ = x₁ := by rw [← add_mul, hαβ, one_mul]
        exact ⟨by nlinarith, by nlinarith⟩
      have h := hchord (mem_Ici.mp hx₂) hgt (α * x₁ + β * x₂) hz_mem
      have hlin : realLineEval u_a x₂ +
          ((realLineEval u_a x₁ - realLineEval u_a x₂) / (x₁ - x₂)) * ((α * x₁ + β * x₂) - x₂) =
          α * realLineEval u_a x₁ + β * realLineEval u_a x₂ := by
        have hsub : (α * x₁ + β * x₂) - x₂ = α * (x₁ - x₂) := by
          calc (α * x₁ + β * x₂) - x₂ = (α * x₁ + β * x₂) - (α + β) * x₂ := by rw [hαβ, one_mul]
            _ = α * (x₁ - x₂) := by ring
        have hne' : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hgt.ne'
        have hdiv : ((realLineEval u_a x₁ - realLineEval u_a x₂) / (x₁ - x₂)) * (α * (x₁ - x₂)) =
            α * (realLineEval u_a x₁ - realLineEval u_a x₂) := by
          field_simp [hne']
        rw [hsub, hdiv]
        calc realLineEval u_a x₂ + α * (realLineEval u_a x₁ - realLineEval u_a x₂)
            = (α + β) * realLineEval u_a x₂ + α * (realLineEval u_a x₁ - realLineEval u_a x₂) := by
                rw [hαβ, one_mul]
          _ = α * realLineEval u_a x₁ + β * realLineEval u_a x₂ := by ring
      simpa only [smul_eq_mul, hlin] using h
  intro x₁ x₂ hax₁ hx₁₂
  let f : ℝ → ℝ := realLineEval u_a
  let c : ℝ := (f x₂ - f x₁) / (x₂ - x₁)
  let ℓ : ℝ → ℝ := fun x ↦ f x₁ + c * (x - x₁)
  have hℓ_x₁ : ℓ x₁ = f x₁ := by simp [ℓ]
  have hℓ_x₂ : ℓ x₂ = f x₂ := by
    dsimp only [ℓ, c]
    have hne' : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx₁₂.ne'
    field_simp [hne']
    ring
  let ηf : ℝ → ℝ := fun x ↦
    Real.smoothTransition (x - (x₁ - 1)) * Real.smoothTransition ((x₂ + 1) - x)
  have hη_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ηf :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  have hη_supp : HasCompactSupport ηf := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := x₁ - 1) (b := x₂ + 1)) fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    by_contra hnot
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt1 | hgt2
    · have h0 : Real.smoothTransition (x - (x₁ - 1)) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      exact hx (by simp [ηf, h0])
    · have h0 : Real.smoothTransition ((x₂ + 1) - x) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      exact hx (by simp [ηf, h0])
  let φ : ℝ → ℝ := fun x ↦ ηf x * ℓ x
  have hφ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) φ :=
    hη_cd.mul (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  obtain ⟨w_aff, hw_aff⟩ := exists_h1R_of_contDiff_hasCompactSupport hφ_cd hη_supp.mul_right
  have hw_aff_Icc : ∀ x ∈ Icc x₁ x₂, realLineEval w_aff x = ℓ x := by
    intro x hx
    rw [hw_aff x]
    have h1 : Real.smoothTransition (x - (x₁ - 1)) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith [hx.1])
    have h2 : Real.smoothTransition ((x₂ + 1) - x) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith [hx.2])
    simp [φ, ηf, h1, h2]
  have hw_aff_deriv : (h1DerivL w_aff : ℝ → ℝ) =ᵐ[volume.restrict (Ioo x₁ x₂)] fun _ ↦ c := by
    have h1 : HasWeakLineDerivOn volume ⟨Ioo x₁ x₂, isOpen_Ioo⟩
        (realLineEval w_aff) (h1DerivL w_aff : ℝ → ℝ) 1 :=
      ((hasWeakLineDerivOn_h1ValueL w_aff).mono (Ω' := ⟨Ioo x₁ x₂, isOpen_Ioo⟩) le_top).congr_ae
        (ae_restrict_of_ae (h1ValueL_ae_eq_realLineEval w_aff))
    have h2 : HasWeakLineDerivOn volume ⟨Ioo x₁ x₂, isOpen_Ioo⟩ ℓ (fun _ ↦ c) 1 := by
      refine hasWeakLineDerivOn_of_hasLineDerivAt
        ((continuous_const.add (continuous_const.mul
          (continuous_id.sub continuous_const))).locallyIntegrable.locallyIntegrableOn _)
        ((locallyIntegrable_const c).locallyIntegrableOn _) fun x _ ↦ ?_
      have hd : HasDerivAt ℓ c x := by
        simpa [ℓ] using (((hasDerivAt_id' x).sub_const x₁).const_mul c).const_add (f x₁)
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        hd.hasFDerivAt.hasLineDerivAt (1 : ℝ)
    have h2' : HasWeakLineDerivOn volume ⟨Ioo x₁ x₂, isOpen_Ioo⟩
        (realLineEval w_aff) (fun _ ↦ c) 1 := by
      refine h2.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact (hw_aff_Icc x (Ioo_subset_Icc_self hx)).symm
    exact h1.ae_eq h2'
  let m : H1R := TauCeti.W1p.inf ENNReal.ofNat_ne_top u_a w_aff
  have hm_eval : ∀ x : ℝ, realLineEval m x = min (f x) (realLineEval w_aff x) :=
    TauCeti.W1p.realLineEval_inf u_a w_aff
  let v₁₂ : H1R := glueAtPointRealLine (x₀ := x₁)
    (f₁ := realLineEval u_a) (g₁ := (h1DerivL u_a : ℝ → ℝ))
    (f₂ := realLineEval m) (g₂ := (h1DerivL m : ℝ → ℝ))
    (continuous_realLineEval u_a).continuousOn (continuous_realLineEval m).continuousOn
    (by simp [hm_eval, hw_aff_Icc x₁ (left_mem_Icc.mpr hx₁₂.le), hℓ_x₁, f])
    ((Lp.memLp (h1ValueL u_a)).ae_eq (h1ValueL_ae_eq_realLineEval u_a) |>.mono_measure
      Measure.restrict_le_self)
    ((Lp.memLp (h1DerivL u_a)).mono_measure Measure.restrict_le_self)
    ((Lp.memLp (h1ValueL m)).ae_eq (h1ValueL_ae_eq_realLineEval m) |>.mono_measure
      Measure.restrict_le_self)
    ((Lp.memLp (h1DerivL m)).mono_measure Measure.restrict_le_self)
    (fun s t hst _ ↦ realLineEval_sub_eq_integral_h1DerivL u_a s t)
    (fun s t _ hst ↦ realLineEval_sub_eq_integral_h1DerivL m s t)
  let v : H1R := glueAtPointRealLine (x₀ := x₂)
    (f₁ := realLineEval v₁₂) (g₁ := (h1DerivL v₁₂ : ℝ → ℝ))
    (f₂ := realLineEval u_a) (g₂ := (h1DerivL u_a : ℝ → ℝ))
    (continuous_realLineEval v₁₂).continuousOn (continuous_realLineEval u_a).continuousOn
    (by
      rw [realLineEval_glueAtPointRealLine_of_ge (hx := hx₁₂.le)]
      simp [hm_eval, hw_aff_Icc x₂ (right_mem_Icc.mpr hx₁₂.le), hℓ_x₂, f])
    ((Lp.memLp (h1ValueL v₁₂)).ae_eq (h1ValueL_ae_eq_realLineEval v₁₂) |>.mono_measure
      Measure.restrict_le_self)
    ((Lp.memLp (h1DerivL v₁₂)).mono_measure Measure.restrict_le_self)
    ((Lp.memLp (h1ValueL u_a)).ae_eq (h1ValueL_ae_eq_realLineEval u_a) |>.mono_measure
      Measure.restrict_le_self)
    ((Lp.memLp (h1DerivL u_a)).mono_measure Measure.restrict_le_self)
    (fun s t hst _ ↦ realLineEval_sub_eq_integral_h1DerivL v₁₂ s t)
    (fun s t _ hst ↦ realLineEval_sub_eq_integral_h1DerivL u_a s t)
  have hv_le_Icc : ∀ x ∈ Icc x₁ x₂, realLineEval v x = min (f x) (ℓ x) := by
    intro x hx
    dsimp only [v, v₁₂]
    rw [realLineEval_glueAtPointRealLine_of_le (hx := hx.2),
      realLineEval_glueAtPointRealLine_of_ge (hx := hx.1), hm_eval, hw_aff_Icc x hx]
  have hv_out_left : ∀ x ≤ x₁, realLineEval v x = f x := by
    intro x hx
    dsimp only [v, v₁₂]
    rw [realLineEval_glueAtPointRealLine_of_le (hx := hx.trans hx₁₂.le),
      realLineEval_glueAtPointRealLine_of_le (hx := hx)]
  have hv_out_right : ∀ x, x₂ ≤ x → realLineEval v x = f x := by
    intro x hx
    dsimp only [v]
    rw [realLineEval_glueAtPointRealLine_of_ge (hx := hx)]
  have hv_nonneg : ∀ x : ℝ, 0 ≤ realLineEval v x := by
    intro x
    by_cases hx : x ∈ Icc x₁ x₂
    · rw [hv_le_Icc x hx]
      refine le_min (nonneg_realLineEval_of_isMinOn hV₀ hu_mem hu_min x) ?_
      have hℓ_conv : ℓ x = ((x₂ - x) / (x₂ - x₁)) * f x₁ + ((x - x₁) / (x₂ - x₁)) * f x₂ := by
        dsimp only [ℓ, c]
        have hne' : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx₁₂.ne'
        field_simp [hne']
        ring
      rw [hℓ_conv]
      exact add_nonneg
        (mul_nonneg (div_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx₁₂.le))
          (nonneg_realLineEval_of_isMinOn hV₀ hu_mem hu_min x₁))
        (mul_nonneg (div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx₁₂.le))
          (nonneg_realLineEval_of_isMinOn hV₀ hu_mem hu_min x₂))
    · rcases lt_or_gt_of_ne (fun h : x = x₁ ↦ hx ⟨h.ge, h.le.trans hx₁₂.le⟩) with hlt | hgt
      · rw [hv_out_left x (le_of_lt hlt)]
        exact nonneg_realLineEval_of_isMinOn hV₀ hu_mem hu_min x
      · have hx₂_le : x₂ ≤ x := not_lt.mp fun hlt2 ↦ hx ⟨le_of_lt hgt, hlt2.le⟩
        rw [hv_out_right x hx₂_le]; exact nonneg_realLineEval_of_isMinOn hV₀ hu_mem hu_min x
  have hv_le_f : ∀ x : ℝ, realLineEval v x ≤ f x := by
    intro x
    by_cases hx : x ∈ Icc x₁ x₂
    · rw [hv_le_Icc x hx]; exact min_le_left _ _
    · rcases lt_or_gt_of_ne (fun h : x = x₁ ↦ hx ⟨h.ge, h.le.trans hx₁₂.le⟩) with hlt | hgt
      · rw [hv_out_left x (le_of_lt hlt)]
      · have hx₂_le : x₂ ≤ x := not_lt.mp fun hlt2 ↦ hx ⟨le_of_lt hgt, hlt2.le⟩
        rw [hv_out_right x hx₂_le]
  have hv_mem : v ∈ constraintSet a := by
    rw [mem_constraintSet_iff]
    refine ⟨?_, le_antisymm ?_ ?_⟩
    · rw [hv_out_left a hax₁]
      exact (mem_constraintSet_iff.mp hu_mem).1
    · rw [realLineSupNorm_le_iff]
      intro x
      rw [abs_of_nonneg (hv_nonneg x)]
      exact (hv_le_f x).trans (realLineEval_le_one_of_mem_constraintSet hu_mem x)
    · have ha1 : realLineEval v a = 1 := by
        rw [hv_out_left a hax₁]; exact (mem_constraintSet_iff.mp hu_mem).1
      calc (1 : ℝ) = |realLineEval v a| := by rw [ha1, _root_.abs_one]
        _ ≤ realLineSupNorm v := abs_realLineEval_le_realLineSupNorm v a
  have hv_deriv_Iio : (h1DerivL v : ℝ → ℝ) =ᵐ[volume.restrict (Iio x₁)]
      (h1DerivL u_a : ℝ → ℝ) := by
    have h1 := h1DerivL_glueAtPointRealLine_Iio_ae (x₀ := x₂)
      (f₁ := realLineEval v₁₂) (g₁ := (h1DerivL v₁₂ : ℝ → ℝ))
      (f₂ := realLineEval u_a) (g₂ := (h1DerivL u_a : ℝ → ℝ))
      (continuous_realLineEval v₁₂).continuousOn (continuous_realLineEval u_a).continuousOn
      (by
        rw [realLineEval_glueAtPointRealLine_of_ge (hx := hx₁₂.le)]
        simp [hm_eval, hw_aff_Icc x₂ (right_mem_Icc.mpr hx₁₂.le), hℓ_x₂, f])
      ((Lp.memLp (h1ValueL v₁₂)).ae_eq (h1ValueL_ae_eq_realLineEval v₁₂) |>.mono_measure
        Measure.restrict_le_self)
      ((Lp.memLp (h1DerivL v₁₂)).mono_measure Measure.restrict_le_self)
      ((Lp.memLp (h1ValueL u_a)).ae_eq (h1ValueL_ae_eq_realLineEval u_a) |>.mono_measure
        Measure.restrict_le_self)
      ((Lp.memLp (h1DerivL u_a)).mono_measure Measure.restrict_le_self)
      (fun s t hst _ ↦ realLineEval_sub_eq_integral_h1DerivL v₁₂ s t)
      (fun s t _ hst ↦ realLineEval_sub_eq_integral_h1DerivL u_a s t)
    have h2 := h1DerivL_glueAtPointRealLine_Iio_ae (x₀ := x₁)
      (f₁ := realLineEval u_a) (g₁ := (h1DerivL u_a : ℝ → ℝ))
      (f₂ := realLineEval m) (g₂ := (h1DerivL m : ℝ → ℝ))
      (continuous_realLineEval u_a).continuousOn (continuous_realLineEval m).continuousOn
      (by simp [hm_eval, hw_aff_Icc x₁ (left_mem_Icc.mpr hx₁₂.le), hℓ_x₁, f])
      ((Lp.memLp (h1ValueL u_a)).ae_eq (h1ValueL_ae_eq_realLineEval u_a) |>.mono_measure
        Measure.restrict_le_self)
      ((Lp.memLp (h1DerivL u_a)).mono_measure Measure.restrict_le_self)
      ((Lp.memLp (h1ValueL m)).ae_eq (h1ValueL_ae_eq_realLineEval m) |>.mono_measure
        Measure.restrict_le_self)
      ((Lp.memLp (h1DerivL m)).mono_measure Measure.restrict_le_self)
      (fun s t hst _ ↦ realLineEval_sub_eq_integral_h1DerivL u_a s t)
      (fun s t _ hst ↦ realLineEval_sub_eq_integral_h1DerivL m s t)
    exact Filter.EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset (Iio_subset_Iio hx₁₂.le) h1) h2
  have hv_deriv_Ioi : (h1DerivL v : ℝ → ℝ) =ᵐ[volume.restrict (Ioi x₂)]
      (h1DerivL u_a : ℝ → ℝ) :=
    h1DerivL_glueAtPointRealLine_Ioi_ae (x₀ := x₂)
      (f₁ := realLineEval v₁₂) (g₁ := (h1DerivL v₁₂ : ℝ → ℝ))
      (f₂ := realLineEval u_a) (g₂ := (h1DerivL u_a : ℝ → ℝ))
      (continuous_realLineEval v₁₂).continuousOn (continuous_realLineEval u_a).continuousOn
      (by
        rw [realLineEval_glueAtPointRealLine_of_ge (hx := hx₁₂.le)]
        simp [hm_eval, hw_aff_Icc x₂ (right_mem_Icc.mpr hx₁₂.le), hℓ_x₂, f])
      ((Lp.memLp (h1ValueL v₁₂)).ae_eq (h1ValueL_ae_eq_realLineEval v₁₂) |>.mono_measure
        Measure.restrict_le_self)
      ((Lp.memLp (h1DerivL v₁₂)).mono_measure Measure.restrict_le_self)
      ((Lp.memLp (h1ValueL u_a)).ae_eq (h1ValueL_ae_eq_realLineEval u_a) |>.mono_measure
        Measure.restrict_le_self)
      ((Lp.memLp (h1DerivL u_a)).mono_measure Measure.restrict_le_self)
      (fun s t hst _ ↦ realLineEval_sub_eq_integral_h1DerivL v₁₂ s t)
      (fun s t _ hst ↦ realLineEval_sub_eq_integral_h1DerivL u_a s t)
  let z : H1R := TauCeti.W1p.posPart ENNReal.ofNat_ne_top (u_a - w_aff)
  have hm_eq_sub : m = u_a - z := by
    apply realLineEval_injective
    ext t
    rw [hm_eval, realLineEval_sub, TauCeti.W1p.realLineEval_posPart, realLineEval_sub]
    dsimp only [f] at *
    rcases le_total (realLineEval u_a t) (realLineEval w_aff t) with h | h
    · simp [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
    · simp [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
  have hz_deriv_Ioo : (h1DerivL z : ℝ → ℝ) =ᵐ[volume.restrict (Ioo x₁ x₂)]
      fun t ↦ {y : ℝ | ℓ y < f y}.indicator (fun y ↦ (h1DerivL u_a : ℝ → ℝ) y - c) t := by
    have hgz := TauCeti.W1p.gradient_posPart_ae ENNReal.ofNat_ne_top (u_a - w_aff)
    have hle_top : volume.restrict (Ioo x₁ x₂) ≤ volume.restrict ((⊤ : Opens ℝ) : Set ℝ) := by
      rw [Opens.coe_top, Measure.restrict_univ]
      exact Measure.restrict_le_self
    filter_upwards [hgz.filter_mono (ae_mono hle_top),
      value_ae_eq_realLineEval (u_a - w_aff) |>.filter_mono (ae_mono Measure.restrict_le_self),
      Lp.coeFn_sub (h1DerivL u_a) (h1DerivL w_aff) |>.filter_mono
        (ae_mono Measure.restrict_le_self),
      hw_aff_deriv, ae_restrict_mem measurableSet_Ioo] with t ht hval hsub hwc hmem
    have hsub_grad : (W1p.gradient (u_a - w_aff) : ℝ → ℝ) t =
        (h1DerivL u_a : ℝ → ℝ) t - (h1DerivL w_aff : ℝ → ℝ) t := by
      rw [← coeFn_h1DerivL, map_sub, hsub, Pi.sub_apply]
    rw [coeFn_h1DerivL, ht]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hval, realLineEval_sub,
      hw_aff_Icc t (Ioo_subset_Icc_self hmem), sub_pos, hsub_grad, hwc]
    rfl
  have hv_deriv_Ioo : (h1DerivL v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo x₁ x₂)]
      fun t ↦ if ℓ t < f t then c else (h1DerivL u_a : ℝ → ℝ) t := by
    have hvm : HasWeakLineDerivOn volume ⟨Ioo x₁ x₂, isOpen_Ioo⟩
        (realLineEval m) (h1DerivL v : ℝ → ℝ) 1 := by
      refine (((hasWeakLineDerivOn_h1ValueL v).mono (Ω' := ⟨Ioo x₁ x₂, isOpen_Ioo⟩)
        le_top).congr_ae (ae_restrict_of_ae (h1ValueL_ae_eq_realLineEval v))).congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [hv_le_Icc t (Ioo_subset_Icc_self ht), hm_eval t, hw_aff_Icc t (Ioo_subset_Icc_self ht)]
    have hmm : HasWeakLineDerivOn volume ⟨Ioo x₁ x₂, isOpen_Ioo⟩
        (realLineEval m) (h1DerivL m : ℝ → ℝ) 1 :=
      ((hasWeakLineDerivOn_h1ValueL m).mono (Ω' := ⟨Ioo x₁ x₂, isOpen_Ioo⟩) le_top).congr_ae
        (ae_restrict_of_ae (h1ValueL_ae_eq_realLineEval m))
    filter_upwards [hvm.ae_eq hmm, hz_deriv_Ioo,
      Lp.coeFn_sub (h1DerivL u_a) (h1DerivL z) |>.filter_mono
        (ae_mono Measure.restrict_le_self)] with t hvt hzt hsub
    have hmz : (h1DerivL m : ℝ → ℝ) t =
        (h1DerivL u_a : ℝ → ℝ) t - (h1DerivL z : ℝ → ℝ) t := by
      rw [hm_eq_sub, map_sub, hsub, Pi.sub_apply]
    rw [hvt, hmz, hzt]
    by_cases hlt : ℓ t < f t
    · simp [hlt]
    · simp [hlt]
  have hv_energy_le : energy v (ofLp ⊤ V₀) ≤ energy u_a (ofLp ⊤ V₀) := by
    rw [energy_ofLp_top_eq, energy_ofLp_top_eq, weightedInner_def, weightedInner_def,
      integral_add (integrable_h1DerivL_mul v v) (integrable_lp_mul_realLineEval V₀ v v),
      integral_add (integrable_h1DerivL_mul u_a u_a) (integrable_lp_mul_realLineEval V₀ u_a u_a)]
    have hpot_le : ∫ t, (V₀ : ℝ → ℝ) t * realLineEval v t * realLineEval v t ≤
        ∫ t, (V₀ : ℝ → ℝ) t * realLineEval u_a t * realLineEval u_a t := by
      refine integral_mono_ae (integrable_lp_mul_realLineEval V₀ v v)
        (integrable_lp_mul_realLineEval V₀ u_a u_a) ?_
      filter_upwards [ae_essInf_le_of_memLp_top V₀] with t ht
      have hV_nonneg : 0 ≤ (V₀ : ℝ → ℝ) t := (isBoundedPositive_iff.mp hV₀).le.trans ht
      have hsq : (realLineEval v t) ^ 2 ≤ (realLineEval u_a t) ^ 2 :=
        pow_le_pow_left₀ (hv_nonneg t) (hv_le_f t) 2
      calc (V₀ : ℝ → ℝ) t * realLineEval v t * realLineEval v t
          = (V₀ : ℝ → ℝ) t * (realLineEval v t) ^ 2 := by ring
        _ ≤ (V₀ : ℝ → ℝ) t * (realLineEval u_a t) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq hV_nonneg
        _ = (V₀ : ℝ → ℝ) t * realLineEval u_a t * realLineEval u_a t := by ring
    have hkin_le : ∫ t, (h1DerivL v : ℝ → ℝ) t * (h1DerivL v : ℝ → ℝ) t ≤
        ∫ t, (h1DerivL u_a : ℝ → ℝ) t * (h1DerivL u_a : ℝ → ℝ) t := by
      rw [← sub_nonneg, ← integral_sub (integrable_h1DerivL_mul u_a u_a)
        (integrable_h1DerivL_mul v v)]
      let diff : ℝ → ℝ := fun t ↦
        (h1DerivL u_a : ℝ → ℝ) t * (h1DerivL u_a : ℝ → ℝ) t -
          (h1DerivL v : ℝ → ℝ) t * (h1DerivL v : ℝ → ℝ) t
      have hdiff_int : Integrable diff volume :=
        (integrable_h1DerivL_mul u_a u_a).sub (integrable_h1DerivL_mul v v)
      have hsplit : ∫ t, diff t =
          (∫ t in Iio x₁, diff t) + (∫ t in Ioo x₁ x₂, diff t) + (∫ t in Ioi x₂, diff t) := by
        have hvol : (volume : Measure ℝ) =
            volume.restrict (Iio x₁) + volume.restrict (Ioo x₁ x₂) + volume.restrict (Ioi x₂) := by
          have hunion : (volume : Measure ℝ) =
              volume.restrict ((Iio x₁ ∪ Ioo x₁ x₂) ∪ Ioi x₂) := by
            have hcongr : (volume : Measure ℝ).restrict univ =
                (volume : Measure ℝ).restrict ((Iio x₁ ∪ Ioo x₁ x₂) ∪ Ioi x₂) := by
              refine Measure.restrict_congr_set (ae_eq_set.mpr ⟨?_, ?_⟩)
              · refine measure_mono_null (fun t ht ↦ ?_)
                  (measure_union_null (measure_singleton x₁) (measure_singleton x₂))
                simp only [Set.mem_sdiff, mem_univ, mem_union, mem_Iio, mem_Ioo, mem_Ioi,
                  not_or, not_lt, true_and] at ht
                rcases eq_or_lt_of_le ht.1.1 with rfl | hgt1
                · exact Or.inl rfl
                · exact Or.inr (le_antisymm ht.2 (not_lt.mp fun hlt2 ↦ ht.1.2 ⟨hgt1, hlt2⟩))
              · simp
            rwa [Measure.restrict_univ] at hcongr
          rw [Measure.restrict_union (Set.disjoint_iff.mpr fun t ⟨h1, h2⟩ ↦ by
              rcases h1 with h1 | h1
              · linarith [mem_Iio.mp h1, mem_Ioi.mp h2]
              · linarith [(mem_Ioo.mp h1).2, mem_Ioi.mp h2]) measurableSet_Ioi,
            Measure.restrict_union (Set.disjoint_iff.mpr fun t ⟨h1, h2⟩ ↦
              not_lt_of_ge (mem_Ioo.mp h2).1.le (mem_Iio.mp h1)) measurableSet_Ioo] at hunion
          exact hunion
        have hint12 : Integrable diff (volume.restrict (Iio x₁) + volume.restrict (Ioo x₁ x₂)) :=
          (hdiff_int.mono_measure Measure.restrict_le_self).add_measure
            (hdiff_int.mono_measure Measure.restrict_le_self)
        conv_lhs => rw [hvol]
        rw [integral_add_measure hint12 (hdiff_int.mono_measure Measure.restrict_le_self),
          integral_add_measure (hdiff_int.mono_measure Measure.restrict_le_self)
            (hdiff_int.mono_measure Measure.restrict_le_self)]
      have hIio0 : ∫ t in Iio x₁, diff t = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hv_deriv_Iio] with t ht
        simp [diff, ht]
      have hIoi0 : ∫ t in Ioi x₂, diff t = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hv_deriv_Ioi] with t ht
        simp [diff, ht]
      rw [hsplit, hIio0, hIoi0, zero_add, add_zero]
      have hz_x₁ : realLineEval z x₁ = 0 := by
        rw [TauCeti.W1p.realLineEval_posPart, realLineEval_sub,
          hw_aff_Icc x₁ (left_mem_Icc.mpr hx₁₂.le), hℓ_x₁, sub_self, max_self]
      have hz_x₂ : realLineEval z x₂ = 0 := by
        rw [TauCeti.W1p.realLineEval_posPart, realLineEval_sub,
          hw_aff_Icc x₂ (right_mem_Icc.mpr hx₁₂.le), hℓ_x₂, sub_self, max_self]
      have hz_int0 : ∫ t in Ioo x₁ x₂,
          {y : ℝ | ℓ y < f y}.indicator (fun y ↦ (h1DerivL u_a : ℝ → ℝ) y - c) t = 0 := by
        have hftc := realLineEval_sub_eq_integral_h1DerivL z x₁ x₂
        rw [hz_x₁, hz_x₂, sub_self, intervalIntegral.integral_of_le hx₁₂.le,
          integral_Ioc_eq_integral_Ioo] at hftc
        rw [← integral_congr_ae hz_deriv_Ioo, ← hftc]
      have hquad_ae : diff =ᵐ[volume.restrict (Ioo x₁ x₂)]
          fun t ↦ {y : ℝ | ℓ y < f y}.indicator
              (fun y ↦ ((h1DerivL u_a : ℝ → ℝ) y - c) ^ 2) t +
            2 * c * {y : ℝ | ℓ y < f y}.indicator
              (fun y ↦ (h1DerivL u_a : ℝ → ℝ) y - c) t := by
        filter_upwards [hv_deriv_Ioo] with t ht
        dsimp only [diff]
        rw [ht]
        by_cases hlt : ℓ t < f t
        · simp only [hlt, ↓reduceIte, Set.indicator_of_mem (show t ∈ {y | ℓ y < f y} from hlt)]
          ring
        · simp [hlt, show t ∉ {y | ℓ y < f y} from hlt]
      have hterm1_int : IntegrableOn
          ({y : ℝ | ℓ y < f y}.indicator (fun y ↦ ((h1DerivL u_a : ℝ → ℝ) y - c) ^ 2))
          (Ioo x₁ x₂) volume := by
        have hsq_int : IntegrableOn (fun y ↦ ((h1DerivL u_a : ℝ → ℝ) y - c) ^ 2)
            (Ioo x₁ x₂) volume := by
          have : IsFiniteMeasure (volume.restrict (Ioo x₁ x₂)) :=
            ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
          have hmem : MemLp (fun y ↦ (h1DerivL u_a : ℝ → ℝ) y - c) 2
              (volume.restrict (Ioo x₁ x₂)) :=
            ((Lp.memLp (h1DerivL u_a)).mono_measure Measure.restrict_le_self).sub
              (memLp_const c)
          simpa only [IntegrableOn, Real.norm_eq_abs, sq_abs] using hmem.norm.integrable_sq
        exact hsq_int.indicator
          (measurableSet_lt (by fun_prop) (continuous_realLineEval u_a).measurable)
      have hterm2_int : IntegrableOn
          (fun t ↦ 2 * c * {y : ℝ | ℓ y < f y}.indicator
            (fun y ↦ (h1DerivL u_a : ℝ → ℝ) y - c) t)
          (Ioo x₁ x₂) volume := by
        have hlin_int : IntegrableOn (fun y ↦ (h1DerivL u_a : ℝ → ℝ) y - c)
            (Ioo x₁ x₂) volume := by
          have : IsFiniteMeasure (volume.restrict (Ioo x₁ x₂)) :=
            ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
          exact (((Lp.memLp (h1DerivL u_a)).mono_measure Measure.restrict_le_self).sub
            (memLp_const c)).integrable one_le_two
        exact (hlin_int.indicator (measurableSet_lt (by fun_prop)
          (continuous_realLineEval u_a).measurable)).const_mul (2 * c)
      rw [integral_congr_ae hquad_ae, integral_add hterm1_int hterm2_int,
        MeasureTheory.integral_const_mul, hz_int0, mul_zero, add_zero]
      exact integral_nonneg fun t ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) t
    linarith
  obtain ⟨_, _, huniq⟩ := existsUnique_firstStepMin_minimizer hV₀ a
  have hveq : v = u_a :=
    (huniq v ⟨hv_mem, fun u hu ↦ hv_energy_le.trans (hu_min u hu)⟩).trans
      (huniq u_a ⟨hu_mem, hu_min⟩).symm
  intro z hz
  have hzv : realLineEval v z = realLineEval u_a z := by rw [hveq]
  rw [hv_le_Icc z hz] at hzv
  calc realLineEval u_a z = min (f z) (ℓ z) := hzv.symm
    _ ≤ ℓ z := min_le_right _ _

/-- Spatial reflection $x \mapsto V_0(-x)$ in $L^\infty(\mathbb{R})$. -/
def reflLpTop (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) : Lp ℝ ⊤ (volume : Measure ℝ) :=
  ((Lp.memLp V₀).comp_measurePreserving (Measure.measurePreserving_neg volume)).toLp
    (fun x ↦ (V₀ : ℝ → ℝ) (-x))

theorem reflLpTop_ae (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) :
    (reflLpTop V₀ : ℝ → ℝ) =ᵐ[volume] fun x ↦ (V₀ : ℝ → ℝ) (-x) :=
  MemLp.coeFn_toLp _

private lemma reflLpTop_reflLpTop (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) :
    reflLpTop (reflLpTop V₀) = V₀ := by
  apply Lp.ext
  have h1 := reflLpTop_ae (reflLpTop V₀)
  have h2 := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    (reflLpTop_ae V₀)
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2, neg_neg]

theorem essInf_reflLpTop (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) :
    essInf (reflLpTop V₀ : ℝ → ℝ) (volume : Measure ℝ) =
      essInf (V₀ : ℝ → ℝ) (volume : Measure ℝ) := by
  have hle : ∀ W : Lp ℝ ⊤ (volume : Measure ℝ),
      essInf (W : ℝ → ℝ) (volume : Measure ℝ) ≤
        essInf (reflLpTop W : ℝ → ℝ) (volume : Measure ℝ) := by
    intro W
    have hae_bd : ∀ᵐ x ∂(volume : Measure ℝ), |(reflLpTop W : ℝ → ℝ) x| ≤ ‖reflLpTop W‖ := by
      filter_upwards [Lp.ae_norm_le_norm_top (reflLpTop W)] with x hx
      rwa [← Real.norm_eq_abs]
    have hcobdd : IsCoboundedUnder (· ≥ ·) (ae (volume : Measure ℝ)) (reflLpTop W : ℝ → ℝ) :=
      IsBoundedUnder.isCoboundedUnder_ge
        ⟨‖reflLpTop W‖, eventually_map.mpr (hae_bd.mono fun _ hx ↦ (abs_le.mp hx).2)⟩
    refine le_essInf_of_ae_le _ ?_ hcobdd
    have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
      (ae_essInf_le_of_memLp_top W)
    filter_upwards [reflLpTop_ae W, h1] with x hx1 hx2
    rwa [hx1]
  refine le_antisymm ?_ (hle V₀)
  calc essInf (reflLpTop V₀ : ℝ → ℝ) (volume : Measure ℝ)
      ≤ essInf (reflLpTop (reflLpTop V₀) : ℝ → ℝ) (volume : Measure ℝ) := hle (reflLpTop V₀)
    _ = essInf (V₀ : ℝ → ℝ) (volume : Measure ℝ) := by rw [reflLpTop_reflLpTop]

theorem essSup_reflLpTop (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) :
    essSup (reflLpTop V₀ : ℝ → ℝ) (volume : Measure ℝ) =
      essSup (V₀ : ℝ → ℝ) (volume : Measure ℝ) := by
  have hle : ∀ W : Lp ℝ ⊤ (volume : Measure ℝ),
      essSup (reflLpTop W : ℝ → ℝ) (volume : Measure ℝ) ≤
        essSup (W : ℝ → ℝ) (volume : Measure ℝ) := by
    intro W
    have hae_bd : ∀ᵐ x ∂(volume : Measure ℝ), |(reflLpTop W : ℝ → ℝ) x| ≤ ‖reflLpTop W‖ := by
      filter_upwards [Lp.ae_norm_le_norm_top (reflLpTop W)] with x hx
      rwa [← Real.norm_eq_abs]
    have hcobdd : IsCoboundedUnder (· ≤ ·) (ae (volume : Measure ℝ)) (reflLpTop W : ℝ → ℝ) :=
      IsBoundedUnder.isCoboundedUnder_le
        ⟨-‖reflLpTop W‖, eventually_map.mpr (hae_bd.mono fun _ hx ↦ (abs_le.mp hx).1)⟩
    refine essSup_le_of_ae_le _ ?_ hcobdd
    have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
      (ae_le_essSup_of_memLp_top W)
    filter_upwards [reflLpTop_ae W, h1] with x hx1 hx2
    rwa [hx1]
  refine le_antisymm (hle V₀) ?_
  calc essSup (V₀ : ℝ → ℝ) (volume : Measure ℝ)
      = essSup (reflLpTop (reflLpTop V₀) : ℝ → ℝ) (volume : Measure ℝ) := by
          rw [reflLpTop_reflLpTop]
    _ ≤ essSup (reflLpTop V₀ : ℝ → ℝ) (volume : Measure ℝ) := hle (reflLpTop V₀)

theorem isBoundedPositive_reflLpTop {V₀ : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hV₀ : IsBoundedPositive V₀) : IsBoundedPositive (reflLpTop V₀) := by
  rw [isBoundedPositive_iff, essInf_reflLpTop]
  exact isBoundedPositive_iff.mp hV₀

/-- Spatial reflection $x \mapsto u(-x)$ in $H^1(\mathbb{R})$. -/
def reflH1 (u : H1R) : H1R :=
  ofRealLineFTC (f := fun x ↦ realLineEval u (-x))
    (g := fun x ↦ -(h1DerivL u : ℝ → ℝ) (-x))
    ((continuous_realLineEval u).comp continuous_neg)
    (((Lp.memLp (h1ValueL u)).ae_eq (h1ValueL_ae_eq_realLineEval u)).comp_measurePreserving
      (Measure.measurePreserving_neg volume))
    ((Lp.memLp (h1DerivL u)).comp_measurePreserving (Measure.measurePreserving_neg volume)).neg
    (fun a b _ ↦ by
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg,
        ← realLineEval_sub_eq_integral_h1DerivL u (-b) (-a)]
      ring)

theorem realLineEval_reflH1 (u : H1R) (x : ℝ) :
    realLineEval (reflH1 u) x = realLineEval u (-x) :=
  realLineEval_ofRealLineFTC _ _ _ _ x

theorem h1DerivL_reflH1_ae (u : H1R) :
    (h1DerivL (reflH1 u) : ℝ → ℝ) =ᵐ[volume] fun x ↦ -(h1DerivL u : ℝ → ℝ) (-x) :=
  h1DerivL_ofRealLineFTC_ae _ _ _ _

private lemma reflH1_reflH1 (u : H1R) : reflH1 (reflH1 u) = u := by
  apply realLineEval_injective
  ext x
  simp [realLineEval_reflH1]

private lemma realLineSupNorm_reflH1 (u : H1R) :
    realLineSupNorm (reflH1 u) = realLineSupNorm u := by
  refine le_antisymm ((realLineSupNorm_le_iff _).mpr fun x ↦ ?_)
    ((realLineSupNorm_le_iff _).mpr fun x ↦ ?_)
  · rw [realLineEval_reflH1]; exact abs_realLineEval_le_realLineSupNorm u (-x)
  · rw [show x = -(-x) by ring, ← realLineEval_reflH1 u (-x)]
    exact abs_realLineEval_le_realLineSupNorm (reflH1 u) (-x)

private lemma reflH1_mem_constraintSet_iff (u : H1R) (a : ℝ) :
    reflH1 u ∈ constraintSet (-a) ↔ u ∈ constraintSet a := by
  simp [mem_constraintSet_iff, realLineEval_reflH1, realLineSupNorm_reflH1]

private lemma energy_reflH1_reflLpTop (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) (u : H1R) :
    energy (reflH1 u) (ofLp ⊤ (reflLpTop V₀)) = energy u (ofLp ⊤ V₀) := by
  rw [energy_ofLp_top_eq, energy_ofLp_top_eq, weightedInner_def, weightedInner_def]
  have hae : (fun x ↦ (h1DerivL (reflH1 u) : ℝ → ℝ) x * (h1DerivL (reflH1 u) : ℝ → ℝ) x +
      (reflLpTop V₀ : ℝ → ℝ) x * realLineEval (reflH1 u) x * realLineEval (reflH1 u) x) =ᵐ[volume]
      fun x ↦ (h1DerivL u : ℝ → ℝ) (-x) * (h1DerivL u : ℝ → ℝ) (-x) +
        (V₀ : ℝ → ℝ) (-x) * realLineEval u (-x) * realLineEval u (-x) := by
    filter_upwards [h1DerivL_reflH1_ae u, reflLpTop_ae V₀] with x hdu hV
    simp only [hdu, hV, realLineEval_reflH1]
    ring
  rw [integral_congr_ae hae]
  exact integral_neg_eq_self (fun x ↦ (h1DerivL u : ℝ → ℝ) x * (h1DerivL u : ℝ → ℝ) x +
    (V₀ : ℝ → ℝ) x * realLineEval u x * realLineEval u x) volume

theorem reflH1_isMinOn {V₀ : Lp ℝ ⊤ (volume : Measure ℝ)}
    {a : ℝ} {u_a : H1R} (hu_mem : u_a ∈ constraintSet a)
    (hu_min : ∀ u ∈ constraintSet a, energy u_a (ofLp ⊤ V₀) ≤ energy u (ofLp ⊤ V₀)) :
    reflH1 u_a ∈ constraintSet (-a) ∧
      ∀ v ∈ constraintSet (-a),
        energy (reflH1 u_a) (ofLp ⊤ (reflLpTop V₀)) ≤ energy v (ofLp ⊤ (reflLpTop V₀)) := by
  refine ⟨(reflH1_mem_constraintSet_iff u_a a).mpr hu_mem, fun v hv ↦ ?_⟩
  have hv_mem : reflH1 v ∈ constraintSet a := by
    rwa [← reflH1_mem_constraintSet_iff, reflH1_reflH1]
  calc energy (reflH1 u_a) (ofLp ⊤ (reflLpTop V₀))
      = energy u_a (ofLp ⊤ V₀) := energy_reflH1_reflLpTop V₀ u_a
    _ ≤ energy (reflH1 v) (ofLp ⊤ V₀) := hu_min (reflH1 v) hv_mem
    _ = energy (reflH1 (reflH1 v)) (ofLp ⊤ (reflLpTop V₀)) :=
        (energy_reflH1_reflLpTop V₀ (reflH1 v)).symm
    _ = energy v (ofLp ⊤ (reflLpTop V₀)) := by rw [reflH1_reflH1]

private lemma convexOn_Iic_of_isMinOn {V₀ : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hV₀ : IsBoundedPositive V₀) {a : ℝ} {u_a : H1R} (hu_mem : u_a ∈ constraintSet a)
    (hu_min : ∀ u ∈ constraintSet a, energy u_a (ofLp ⊤ V₀) ≤ energy u (ofLp ⊤ V₀)) :
    ConvexOn ℝ (Iic a) (realLineEval u_a) := by
  obtain ⟨hrefl_mem, hrefl_min⟩ := reflH1_isMinOn hu_mem hu_min
  have hconv := convexOn_Ici_of_isMinOn (isBoundedPositive_reflLpTop hV₀) hrefl_mem hrefl_min
  refine ⟨convex_Iic a, fun x₁ hx₁ x₂ hx₂ α β hα hβ hαβ ↦ ?_⟩
  have hx₁' : -x₁ ∈ Ici (-a) := neg_le_neg (mem_Iic.mp hx₁)
  have hx₂' : -x₂ ∈ Ici (-a) := neg_le_neg (mem_Iic.mp hx₂)
  have h := hconv.2 hx₁' hx₂' hα hβ hαβ
  simp only [smul_eq_mul, realLineEval_reflH1, neg_neg] at h ⊢
  rwa [show -(α * -x₁ + β * -x₂) = α * x₁ + β * x₂ by ring] at h

private lemma realLineEval_lt_one_of_ne {V₀ : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hV₀ : IsBoundedPositive V₀) {a : ℝ} {u_a : H1R} (hu_mem : u_a ∈ constraintSet a)
    (hu_min : ∀ u ∈ constraintSet a, energy u_a (ofLp ⊤ V₀) ≤ energy u (ofLp ⊤ V₀))
    {x : ℝ} (hxa : x ≠ a) : realLineEval u_a x < 1 := by
  have ha1 : realLineEval u_a a = 1 := (mem_constraintSet_iff.mp hu_mem).1
  rcases lt_or_gt_of_ne hxa with hlt | hgt
  · by_contra hnot
    have hge1 : 1 ≤ realLineEval u_a x := not_lt.mp hnot
    have hconv := convexOn_Iic_of_isMinOn hV₀ hu_mem hu_min
    have hcontra : ∀ y < x, 1 ≤ realLineEval u_a y := by
      intro y hy
      set t : ℝ := (a - x) / (a - y)
      have ht0 : 0 < t := div_pos (sub_pos.mpr hlt) (sub_pos.mpr (hy.trans hlt))
      have ht1 : t < 1 := (div_lt_one (sub_pos.mpr (hy.trans hlt))).mpr (by linarith)
      have hx_eq : t * y + (1 - t) * a = x := by
        dsimp only [t]
        have hne : a - y ≠ 0 := sub_ne_zero.mpr (hy.trans hlt).ne'
        field_simp [hne]
        ring
      have h := hconv.2 (mem_Iic.mpr (hy.trans hlt).le) (mem_Iic.mpr le_rfl)
        ht0.le (sub_nonneg.mpr ht1.le) (add_sub_cancel t 1)
      simp only [smul_eq_mul, hx_eq, ha1, mul_one] at h
      have hmul : t * 1 ≤ t * realLineEval u_a y := by linarith
      exact le_of_mul_le_mul_left hmul ht0
    obtain ⟨M, hM⟩ := eventually_atBot.mp
      ((tendsto_realLineEval_atBot u_a).eventually (Iio_mem_nhds zero_lt_one))
    have hy : min (x - 1) (M - 1) < x := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hyM : min (x - 1) (M - 1) ≤ M := (min_le_right _ _).trans (by linarith)
    linarith [hcontra _ hy, hM _ hyM]
  · by_contra hnot
    have hge1 : 1 ≤ realLineEval u_a x := not_lt.mp hnot
    have hconv := convexOn_Ici_of_isMinOn hV₀ hu_mem hu_min
    have hcontra : ∀ y > x, 1 ≤ realLineEval u_a y := by
      intro y hy
      set t : ℝ := (x - a) / (y - a)
      have ht0 : 0 < t := div_pos (sub_pos.mpr hgt) (sub_pos.mpr (hgt.trans hy))
      have ht1 : t < 1 := (div_lt_one (sub_pos.mpr (hgt.trans hy))).mpr (by linarith)
      have hx_eq : (1 - t) * a + t * y = x := by
        dsimp only [t]
        have hne : y - a ≠ 0 := sub_ne_zero.mpr (hgt.trans hy).ne'
        field_simp [hne]
        ring
      have h := hconv.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr (hgt.trans hy).le)
        (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul, hx_eq, ha1, mul_one] at h
      have hmul : t * 1 ≤ t * realLineEval u_a y := by linarith
      exact le_of_mul_le_mul_left hmul ht0
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      ((tendsto_realLineEval_atTop u_a).eventually (Iio_mem_nhds zero_lt_one))
    have hy : x < max (x + 1) (M + 1) := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hyM : M ≤ max (x + 1) (M + 1) :=
      le_trans (by linarith) (le_max_right (x + 1) (M + 1))
    linarith [hcontra _ hy, hM _ hyM]

/-! ### Euler–Lagrange equation and $W^{2,\infty}(\mathbb{R}\setminus\{a\})$ regularity -/

theorem memLp_top_mul_realLineEval (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) (u : H1R) :
    MemLp (fun x ↦ (V₀ : ℝ → ℝ) x * realLineEval u x) ⊤ volume := by
  refine memLp_top_of_bound
    ((Lp.aestronglyMeasurable V₀).mul (continuous_realLineEval u).aestronglyMeasurable)
    (‖V₀‖ * realLineSupNorm u) ?_
  filter_upwards [Lp.ae_norm_le_norm_top V₀] with x hx
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (by rwa [← Real.norm_eq_abs]) (abs_realLineEval_le_realLineSupNorm u x)
    (abs_nonneg _) (norm_nonneg _)

private lemma weightedInner_eq_zero_of_testFunction_ne {V₀ : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hV₀ : IsBoundedPositive V₀) {a : ℝ} {u_a : H1R} (hu_mem : u_a ∈ constraintSet a)
    (hu_min : ∀ u ∈ constraintSet a, energy u_a (ofLp ⊤ V₀) ≤ energy u (ofLp ⊤ V₀))
    (φ : 𝓓(⟨{x : ℝ | x ≠ a}, isOpen_ne⟩, ℝ)) :
    ∃ ψ : H1R, (∀ x : ℝ, realLineEval ψ x = (φ : ℝ → ℝ) x) ∧
      (h1DerivL ψ : ℝ → ℝ) =ᵐ[volume] (fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1) ∧
      weightedInner V₀ u_a ψ = 0 := by
  obtain ⟨ψ, hψ⟩ := exists_h1R_of_contDiff_hasCompactSupport φ.contDiff φ.hasCompactSupport
  have hψ_deriv : (h1DerivL ψ : ℝ → ℝ) =ᵐ[volume] fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1 := by
    have h1 : HasWeakLineDerivOn volume ⊤ (realLineEval ψ) (h1DerivL ψ : ℝ → ℝ) 1 :=
      (hasWeakLineDerivOn_h1ValueL ψ).congr_ae (ae_restrict_of_ae (h1ValueL_ae_eq_realLineEval ψ))
    have h2 : HasWeakLineDerivOn volume ⊤ (φ : ℝ → ℝ)
        (fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1) 1 := by
      have hcont : Continuous (fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1) := by
        have hcd := (φ.contDiff.continuous_fderiv (by simp)).clm_apply
          (continuous_const : Continuous (fun _ : ℝ ↦ (1 : ℝ)))
        refine hcd.congr fun x ↦ ?_
        exact ((φ.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt.hasLineDerivAt
          1).lineDeriv.symm
      refine hasWeakLineDerivOn_of_hasLineDerivAt
        (φ.contDiff.continuous.locallyIntegrable.locallyIntegrableOn _)
        (hcont.locallyIntegrable.locallyIntegrableOn _) fun x _ ↦ ?_
      have hd := ((φ.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt
        (x := x)).hasLineDerivAt 1
      rwa [← hd.lineDeriv] at hd
    have hae := (h1.congr_ae (ae_restrict_of_ae (Eventually.of_forall hψ))).ae_eq h2
    simpa only [Opens.coe_top, Measure.restrict_univ] using hae
  refine ⟨ψ, hψ, hψ_deriv, ?_⟩
  let K : Set ℝ := tsupport (φ : ℝ → ℝ)
  have hK_comp : IsCompact K := φ.hasCompactSupport.isCompact
  have hK_sub : K ⊆ {x : ℝ | x ≠ a} := φ.tsupport_subset
  have hφ_a : (φ : ℝ → ℝ) a = 0 := by
    by_contra hne
    have haK : a ∈ K := subset_tsupport _ (Function.mem_support.mpr hne)
    exact hK_sub haK rfl
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → u_a + t • ψ ∈ constraintSet a := by
    by_cases hK_ne : K.Nonempty
    · obtain ⟨x₀, hx₀K, hx₀_max⟩ := hK_comp.exists_isMaxOn hK_ne
        (continuous_realLineEval u_a).continuousOn
      let M : ℝ := realLineEval u_a x₀
      have hM_nonneg : 0 ≤ M := nonneg_realLineEval_of_isMinOn hV₀ hu_mem hu_min x₀
      have hM_lt : M < 1 := realLineEval_lt_one_of_ne hV₀ hu_mem hu_min (hK_sub hx₀K)
      let C : ℝ := realLineSupNorm ψ + 1
      have hC_pos : 0 < C := by linarith [realLineSupNorm_nonneg ψ]
      refine ⟨(1 - M) / C, div_pos (sub_pos.mpr hM_lt) hC_pos, fun t ht ↦ ?_⟩
      rw [mem_constraintSet_iff]
      have ha_eval : realLineEval (u_a + t • ψ) a = 1 := by
        rw [realLineEval_add, realLineEval_smul, (mem_constraintSet_iff.mp hu_mem).1, hψ a,
          hφ_a, mul_zero, add_zero]
      refine ⟨ha_eval, le_antisymm ((realLineSupNorm_le_iff _).mpr fun x ↦ ?_) ?_⟩
      · by_cases hxK : x ∈ K
        · have hxM : realLineEval u_a x ≤ M := hx₀_max hxK
          have hx0 : 0 ≤ realLineEval u_a x := nonneg_realLineEval_of_isMinOn hV₀ hu_mem hu_min x
          have hψx : |realLineEval ψ x| ≤ C :=
            (abs_realLineEval_le_realLineSupNorm ψ x).trans (by linarith)
          have hmul : |t * realLineEval ψ x| ≤ 1 - M := by
            rw [abs_mul]
            calc |t| * |realLineEval ψ x| ≤ ((1 - M) / C) * C :=
                  mul_le_mul ht.le hψx (abs_nonneg _) (div_pos (sub_pos.mpr hM_lt) hC_pos).le
              _ = 1 - M := div_mul_cancel₀ _ hC_pos.ne'
          rw [realLineEval_add, realLineEval_smul, abs_le]
          obtain ⟨hlo, hhi⟩ := abs_le.mp hmul
          exact ⟨by linarith, by linarith⟩
        · have hφx : (φ : ℝ → ℝ) x = 0 := by
            by_contra hne
            exact hxK (subset_tsupport _ (Function.mem_support.mpr hne))
          rw [realLineEval_add, realLineEval_smul, hψ x, hφx, mul_zero, add_zero]
          exact abs_realLineEval_le_realLineSupNorm u_a x |>.trans_eq
            (mem_constraintSet_iff.mp hu_mem).2
      · calc (1 : ℝ) = |realLineEval (u_a + t • ψ) a| := by rw [ha_eval, _root_.abs_one]
          _ ≤ realLineSupNorm (u_a + t • ψ) := abs_realLineEval_le_realLineSupNorm _ a
    · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
      refine ⟨1, zero_lt_one, fun t _ ↦ ?_⟩
      have hψ0 : ψ = 0 := by
        apply realLineEval_injective
        ext x
        rw [hψ x, realLineEval_zero]
        by_contra hne
        have hxK : x ∈ K := subset_tsupport _ (Function.mem_support.mpr hne)
        rw [hK_ne] at hxK
        exact hxK
      simpa [hψ0] using hu_mem
  obtain ⟨δ, hδ_pos, hδ_mem⟩ := hex_δ
  have hquad : ∀ t : ℝ, 0 ≤ energy (u_a + t • ψ) (ofLp ⊤ V₀) - energy u_a (ofLp ⊤ V₀) →
      0 ≤ 2 * t * weightedInner V₀ u_a ψ + t ^ 2 * weightedInner V₀ ψ ψ := by
    intro t hge
    rw [energy_ofLp_top_eq, energy_ofLp_top_eq, weightedInner_add_left,
      weightedInner_symm V₀ u_a (u_a + t • ψ), weightedInner_add_left,
      weightedInner_symm V₀ (t • ψ) (u_a + t • ψ), weightedInner_add_left,
      weightedInner_smul_left, weightedInner_symm V₀ u_a (t • ψ),
      weightedInner_smul_left, weightedInner_smul_left, weightedInner_symm V₀ ψ (t • ψ),
      weightedInner_smul_left, weightedInner_symm V₀ ψ u_a] at hge
    linarith [show 2 * t * weightedInner V₀ u_a ψ + t ^ 2 * weightedInner V₀ ψ ψ =
        (weightedInner V₀ u_a u_a + t * weightedInner V₀ u_a ψ +
          (t * weightedInner V₀ u_a ψ + t * (t * weightedInner V₀ ψ ψ))) -
          weightedInner V₀ u_a u_a by ring]
  have hinner_nonneg : 0 ≤ weightedInner V₀ ψ ψ := by
    have h := min_one_essInf_mul_norm_sq_le_weightedInner hV₀ ψ
    exact (mul_nonneg (le_min zero_le_one (isBoundedPositive_iff.mp hV₀).le) (sq_nonneg _)).trans h
  have hle_eps : ∀ ε : ℝ, 0 < ε → ε < δ →
      |2 * weightedInner V₀ u_a ψ| ≤ ε * weightedInner V₀ ψ ψ := by
    intro ε hε0 hεδ
    have hpos := hquad ε (sub_nonneg.mpr (hu_min _ (hδ_mem ε (by rwa [abs_of_pos hε0]))))
    have hneg := hquad (-ε) (sub_nonneg.mpr (hu_min _ (hδ_mem (-ε)
      (by rwa [_root_.abs_neg, abs_of_pos hε0]))))
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have : 0 ≤ ε * (2 * weightedInner V₀ u_a ψ + ε * weightedInner V₀ ψ ψ) := by linarith
      have := nonneg_of_mul_nonneg_right this hε0
      linarith
    · have : 0 ≤ ε * (-2 * weightedInner V₀ u_a ψ + ε * weightedInner V₀ ψ ψ) := by linarith
      have := nonneg_of_mul_nonneg_right this hε0
      linarith
  have htwo0 : 2 * weightedInner V₀ u_a ψ = 0 := by
    by_contra hne
    have habs : 0 < |2 * weightedInner V₀ u_a ψ| := abs_pos.mpr hne
    let ε : ℝ := min (δ / 2) (|2 * weightedInner V₀ u_a ψ| / (2 * (weightedInner V₀ ψ ψ + 1)))
    have hε0 : 0 < ε := lt_min (half_pos hδ_pos)
      (div_pos habs (by linarith))
    have hεδ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    have h1 := hle_eps ε hε0 hεδ
    have h2 : ε * weightedInner V₀ ψ ψ < |2 * weightedInner V₀ u_a ψ| := by
      have hle_r : ε ≤ |2 * weightedInner V₀ u_a ψ| / (2 * (weightedInner V₀ ψ ψ + 1)) :=
        min_le_right _ _
      calc ε * weightedInner V₀ ψ ψ
          ≤ (|2 * weightedInner V₀ u_a ψ| / (2 * (weightedInner V₀ ψ ψ + 1))) *
              weightedInner V₀ ψ ψ :=
            mul_le_mul_of_nonneg_right hle_r hinner_nonneg
        _ < |2 * weightedInner V₀ u_a ψ| := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
            nlinarith
    linarith
  linarith

theorem hasWeakLineDerivOn_h1DerivL_ne {V₀ : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hV₀ : IsBoundedPositive V₀) {a : ℝ} {u_a : H1R} (hu_mem : u_a ∈ constraintSet a)
    (hu_min : ∀ u ∈ constraintSet a, energy u_a (ofLp ⊤ V₀) ≤ energy u (ofLp ⊤ V₀)) :
    HasWeakLineDerivOn volume ⟨{x : ℝ | x ≠ a}, isOpen_ne⟩ (h1DerivL u_a : ℝ → ℝ)
      (fun x ↦ (V₀ : ℝ → ℝ) x * realLineEval u_a x) 1 := by
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance,
    ((Lp.memLp (h1DerivL u_a)).locallyIntegrable one_le_two).locallyIntegrableOn _,
    ((memLp_top_mul_realLineEval V₀ u_a).locallyIntegrable le_top).locallyIntegrableOn _,
    fun φ ↦ ?_⟩
  obtain ⟨ψ, hψ, hψ_deriv, h0⟩ :=
    weightedInner_eq_zero_of_testFunction_ne hV₀ hu_mem hu_min φ
  rw [weightedInner_def, integral_add (integrable_h1DerivL_mul u_a ψ)
    (integrable_lp_mul_realLineEval V₀ u_a ψ)] at h0
  have h1 : ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • (h1DerivL u_a : ℝ → ℝ) x =
      ∫ x, (h1DerivL u_a : ℝ → ℝ) x * (h1DerivL ψ : ℝ → ℝ) x := by
    refine integral_congr_ae ?_
    filter_upwards [hψ_deriv] with x hx
    simp only [smul_eq_mul, hx]
    ring
  have h2 : ∫ x, (φ : ℝ → ℝ) x • ((V₀ : ℝ → ℝ) x * realLineEval u_a x) =
      ∫ x, (V₀ : ℝ → ℝ) x * realLineEval u_a x * realLineEval ψ x := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul, hψ x]
    ring
  rw [h1, h2]
  linarith


end Papers.arxiv_2405_00730
