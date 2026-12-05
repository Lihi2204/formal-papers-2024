module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzhen Qin, Ahmed El-Gazzar,
   Danielle S. Bassett, Fabio Pasqualetti, and Marcel van Gerven, "Analytical Characterization
   of Epileptic Dynamics in a Bistable System", arXiv:2404.03409 (v1),
   https://arxiv.org/abs/2404.03409v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2404_03409.IndividualOscillator

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Separatrix Partition, Parameter Dependence, and Four-Regime Bifurcation Classification

Formalizes the separatrix partition of $\mathbb{R}^2$, parameter dependence on $\sigma$, radial
linearization derivatives, and the full nonlinear stability classification across all four regimes
(Lemma 1 `\label{local_stability}`) from Sections II and III-A of Qin et al.,
*"Analytical Characterization of Epileptic Dynamics in a Bistable System"* (`arXiv:2404.03409v1`):

1. **Separatrix partition and $\sigma$-monotonicity**: disjoint union
   $\mathbb{R}^2 = \mathcal{A}_e \cup \mathcal{C}_2 \cup \mathcal{A}_\ell$, strict antitonicity
   of $\sigma \mapsto a - \gamma_0(\sigma)$ on $[-a^2 b, 0]$, and limits at $\sigma \to 0$ and
   $\sigma \to -a^2 b$.
2. **Radial linearization derivatives**: exact derivatives of `radialRHS` at $r = 0$,
   $r_1 = \sqrt{a + \gamma_0}$, and $r_2 = \sqrt{a - \gamma_0}$ with their signs across regimes.
3. **Four-regime phase-portrait classification**:
   - Case (i) ($\sigma < -a^2 b$): unique equilibrium $0$, global exponential convergence,
     `equilibriumBasin (bistableFlow ω a b σ) 0 = Set.univ`.
   - Case (ii) ($\sigma = -a^2 b$): stable equilibrium $0$ with basin $\{z : \|z\|^2 < a\}$ and
     semi-stable limit cycle $\mathcal{C}_1$ (outer attractive, inner repulsive).
   - Case (iii) ($-a^2 b < \sigma < 0$): bistability with unstable separatrix $\mathcal{C}_2$
     whose basin is strictly $\mathcal{C}_2$.
   - Case (iv) ($\sigma \ge 0$): unstable origin with `equilibriumBasin = {0}` and globally
     attractive outer limit cycle $\mathcal{C}_1$ on `{0}ᶜ`, plus finite-time escape from
     arbitrarily small perturbations when `0 < σ` (`exists_bistableFlow_escape_of_pos_sigma`).

## Main declarations (in `Papers.arxiv_2404_03409`)

* `regionOfAttractionEq_union_innerLimitCycle_union_regionOfAttractionCycle`,
  `strictAntiOn_sub_bistableGammaZero_Icc`, `tendsto_sub_bistableGammaZero_zero`,
  `tendsto_sub_bistableGammaZero_neg_sq_mul`
* `hasDerivAt_radialRHS`, `hasDerivAt_radialRHS_zero`,
  `hasDerivAt_radialRHS_sqrt_add_bistableGammaZero`,
  `hasDerivAt_radialRHS_sqrt_sub_bistableGammaZero`
* `equilibriumBasin_bistableFlow_of_lt_neg_sq`,
  `equilibriumBasin_bistableFlow_neg_sq_mul`, `limitCycleBasin_bistableFlow_neg_sq_mul`,
  `tendsto_infDist_outerLimitCycle_neg_sq_mul_of_lt`,
  `limitCycleBasin_innerLimitCycle_bistableFlow`,
  `equilibriumBasin_bistableFlow_of_nonneg`, `limitCycleBasin_bistableFlow_of_nonneg`,
  `exists_bistableFlow_escape_of_pos_sigma`, `exists_bistableFlow_escape_of_nonneg`

## Source correspondence (`main.tex`, `arXiv:2404.03409v1`)

* Section II, Lemma 1 (`\label{local_stability}`, lines 153–161): Section 2 and Section 3.
* Section III-A, separatrix discussion (lines 250–255): Section 1.

## Formalization Notes

* In Lemma 1 (line 159), the fourth regime ($\sigma \ge 0$) is misnumbered `(iii)`.
-/

@[expose] public section

namespace Papers.arxiv_2404_03409

open Filter Function Metric Real Set
open scoped NNReal Topology InnerProductSpace RealInnerProductSpace

/-! ## 1. Separatrix Partition of $\mathbb{R}^2$ and Parameter Dependence on $\sigma$ -/

/-- Pointwise trichotomy of $\mathbb{R}^2$ across the separatrix $\mathcal{C}_2$. -/
theorem mem_regionOfAttractionEq_or_innerLimitCycle_or_regionOfAttractionCycle
    (a b σ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ regionOfAttractionEq a b σ ∨ z ∈ innerLimitCycle a b σ ∨
      z ∈ regionOfAttractionCycle a b σ :=
  lt_trichotomy (‖z‖ ^ 2) (a - bistableGammaZero a b σ)

/-- **Separatrix partition of $\mathbb{R}^2$**:
$\mathcal{A}_e \cup \mathcal{C}_2 \cup \mathcal{A}_\ell = \mathbb{R}^2$. -/
theorem regionOfAttractionEq_union_innerLimitCycle_union_regionOfAttractionCycle (a b σ : ℝ) :
    regionOfAttractionEq a b σ ∪ innerLimitCycle a b σ ∪ regionOfAttractionCycle a b σ =
      Set.univ := by
  ext z; simp only [mem_union, mem_univ, iff_true]
  rcases mem_regionOfAttractionEq_or_innerLimitCycle_or_regionOfAttractionCycle a b σ z with
    h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/-- `regionOfAttractionEq a b σ` and `innerLimitCycle a b σ` are disjoint. -/
theorem disjoint_regionOfAttractionEq_innerLimitCycle (a b σ : ℝ) :
    Disjoint (regionOfAttractionEq a b σ) (innerLimitCycle a b σ) :=
  Set.disjoint_left.mpr fun _ (hlt : _ < _) (heq : _ = _) ↦ hlt.ne heq

/-- `regionOfAttractionEq a b σ` and `regionOfAttractionCycle a b σ` are disjoint. -/
theorem disjoint_regionOfAttractionEq_regionOfAttractionCycle (a b σ : ℝ) :
    Disjoint (regionOfAttractionEq a b σ) (regionOfAttractionCycle a b σ) :=
  Set.disjoint_left.mpr fun _ (hlt : _ < _) (hgt : _ < _) ↦ hlt.not_gt hgt

/-- `innerLimitCycle a b σ` and `regionOfAttractionCycle a b σ` are disjoint. -/
theorem disjoint_innerLimitCycle_regionOfAttractionCycle (a b σ : ℝ) :
    Disjoint (innerLimitCycle a b σ) (regionOfAttractionCycle a b σ) :=
  Set.disjoint_left.mpr fun _ (heq : _ = _) (hgt : _ < _) ↦ hgt.ne' heq

/-- When `b > 0`, `σ ↦ bistableGammaZero a b σ` is strictly increasing on `[-a ^ 2 * b, ∞)`. -/
theorem strictMonoOn_bistableGammaZero_Ici {a b : ℝ} (hb : 0 < b) :
    StrictMonoOn (bistableGammaZero a b) (Ici (-a ^ 2 * b)) := by
  intro σ₁ hσ₁ σ₂ _ hlt; simp only [bistableGammaZero_def]
  refine Real.sqrt_lt_sqrt ?_ (add_lt_add_right ((div_lt_div_iff_of_pos_right hb).mpr hlt) (a ^ 2))
  have hdiv : -a ^ 2 ≤ σ₁ / b := (le_div_iff₀ hb).mpr (by linarith [mem_Ici.mp hσ₁]); linarith

/-- When `b > 0`, `σ ↦ bistableGammaZero a b σ` is strictly increasing on `[-a ^ 2 * b, 0]`. -/
theorem strictMonoOn_bistableGammaZero_Icc {a b : ℝ} (hb : 0 < b) :
    StrictMonoOn (bistableGammaZero a b) (Icc (-a ^ 2 * b) 0) :=
  (strictMonoOn_bistableGammaZero_Ici hb).mono Icc_subset_Ici_self

/-- **Strict antitonicity of `σ ↦ a - γ₀(σ)` on `[-a ^ 2 * b, ∞)`** (`b > 0`). -/
theorem strictAntiOn_sub_bistableGammaZero_Ici {a b : ℝ} (hb : 0 < b) :
    StrictAntiOn (fun σ ↦ a - bistableGammaZero a b σ) (Ici (-a ^ 2 * b)) :=
  fun _ hσ₁ _ hσ₂ hlt ↦ sub_lt_sub_left (strictMonoOn_bistableGammaZero_Ici hb hσ₁ hσ₂ hlt) a

/-- **Strict antitonicity of `σ ↦ a - γ₀(σ)` on `[-a ^ 2 * b, 0]`** (`b > 0`). -/
theorem strictAntiOn_sub_bistableGammaZero_Icc {a b : ℝ} (hb : 0 < b) :
    StrictAntiOn (fun σ ↦ a - bistableGammaZero a b σ) (Icc (-a ^ 2 * b) 0) :=
  (strictAntiOn_sub_bistableGammaZero_Ici hb).mono Icc_subset_Ici_self

/-- Increasing `σ` on `[-a ^ 2 * b, ∞)` (`b > 0`) shrinks `regionOfAttractionEq`. -/
theorem regionOfAttractionEq_anti_sigma {a b σ₁ σ₂ : ℝ} (hb : 0 < b)
    (hσ₁ : -a ^ 2 * b ≤ σ₁) (hle : σ₁ ≤ σ₂) :
    regionOfAttractionEq a b σ₂ ⊆ regionOfAttractionEq a b σ₁ := fun _ hz ↦
  hz.trans_le ((strictAntiOn_sub_bistableGammaZero_Ici hb).antitoneOn hσ₁ (hσ₁.trans hle) hle)

/-- Increasing `σ` on `[-a ^ 2 * b, ∞)` (`b > 0`) expands `regionOfAttractionCycle`. -/
theorem regionOfAttractionCycle_mono_sigma {a b σ₁ σ₂ : ℝ} (hb : 0 < b)
    (hσ₁ : -a ^ 2 * b ≤ σ₁) (hle : σ₁ ≤ σ₂) :
    regionOfAttractionCycle a b σ₁ ⊆ regionOfAttractionCycle a b σ₂ := fun _ hz ↦
  ((strictAntiOn_sub_bistableGammaZero_Ici hb).antitoneOn hσ₁ (hσ₁.trans hle) hle).trans_lt hz

/-- At `σ = 0` (`a ≥ 0`), `bistableGammaZero a b 0 = a`. -/
theorem bistableGammaZero_zero_of_nonneg {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    bistableGammaZero a b 0 = a := by
  rw [bistableGammaZero_def, zero_div, add_zero, Real.sqrt_sq ha]

/-- At `σ = 0` (`a ≥ 0`), `a - bistableGammaZero a b 0 = 0`. -/
theorem sub_bistableGammaZero_zero {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    a - bistableGammaZero a b 0 = 0 := by rw [bistableGammaZero_zero_of_nonneg ha b, sub_self]

/-- At `σ = -a ^ 2 * b` (`b > 0`), `a - bistableGammaZero a b (-a ^ 2 * b) = a`. -/
theorem sub_bistableGammaZero_neg_sq_mul {a b : ℝ} (hb : 0 < b) :
    a - bistableGammaZero a b (-a ^ 2 * b) = a := by
  rw [bistableGammaZero_neg_sq_mul hb, sub_zero]

/-- Continuity of `σ ↦ bistableGammaZero a b σ`. -/
theorem continuous_bistableGammaZero (a b : ℝ) : Continuous (bistableGammaZero a b) := by
  have heq : bistableGammaZero a b = fun σ ↦ √(a ^ 2 + σ / b) := funext (bistableGammaZero_def a b)
  rw [heq]; exact Real.continuous_sqrt.comp (continuous_const.add (continuous_id.div_const b))

/-- As `σ → 0` (`a ≥ 0`), `a - bistableGammaZero a b σ → 0`. -/
theorem tendsto_sub_bistableGammaZero_zero {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    Filter.Tendsto (fun σ ↦ a - bistableGammaZero a b σ) (nhds 0) (nhds 0) := by
  have hcont : Continuous (fun σ ↦ a - bistableGammaZero a b σ) :=
    continuous_const.sub (continuous_bistableGammaZero a b)
  have h := hcont.tendsto 0; rwa [sub_bistableGammaZero_zero ha b] at h

/-- As `σ → -a ^ 2 * b` (`b > 0`), `a - bistableGammaZero a b σ → a`. -/
theorem tendsto_sub_bistableGammaZero_neg_sq_mul {a b : ℝ} (hb : 0 < b) :
    Filter.Tendsto (fun σ ↦ a - bistableGammaZero a b σ) (nhds (-a ^ 2 * b)) (nhds a) := by
  have hcont : Continuous (fun σ ↦ a - bistableGammaZero a b σ) :=
    continuous_const.sub (continuous_bistableGammaZero a b)
  have h := hcont.tendsto (-a ^ 2 * b); rwa [sub_bistableGammaZero_neg_sq_mul hb] at h

/-! ## 2. Radial Linearization Derivatives -/

/-- Derivative of `r ↦ radialRHS a b σ r`:
$\partial_r(r(\sigma + 2 a b r^2 - b r^4)) = \sigma + 6 a b r^2 - 5 b r^4$. -/
theorem hasDerivAt_radialRHS (a b σ r : ℝ) :
    HasDerivAt (radialRHS a b σ) (σ + 6 * a * b * r ^ 2 - 5 * b * r ^ 4) r := by
  have heq : radialRHS a b σ = fun x ↦ σ * x + 2 * a * b * x ^ 3 - b * x ^ 5 := by
    ext x; rw [radialRHS_def]; ring
  rw [heq]
  have h1 : HasDerivAt (fun x : ℝ ↦ σ * x) (σ * 1) r := (hasDerivAt_id r).const_mul σ
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * a * b * x ^ 3) (2 * a * b * ((3 : ℕ) * r ^ (3 - 1))) r :=
    (hasDerivAt_pow 3 r).const_mul (2 * a * b)
  have h3 : HasDerivAt (fun x : ℝ ↦ b * x ^ 5) (b * ((5 : ℕ) * r ^ (5 - 1))) r :=
    (hasDerivAt_pow 5 r).const_mul b
  refine ((h1.add h2).sub h3).congr_deriv ?_; push_cast; ring

/-- Radial linearization at $r = 0$: $(\partial_r \mathrm{radialRHS})(a, b, \sigma, 0) = \sigma$. -/
theorem hasDerivAt_radialRHS_zero (a b σ : ℝ) : HasDerivAt (radialRHS a b σ) σ 0 := by
  simpa using hasDerivAt_radialRHS a b σ 0

/-- Radial linearization at $r_1 = \sqrt{a + \gamma_0}$ (`a ≥ 0`, `b > 0`, `-a ^ 2 * b ≤ σ`). -/
theorem hasDerivAt_radialRHS_sqrt_add_bistableGammaZero {a b σ : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hσ : -a ^ 2 * b ≤ σ) :
    HasDerivAt (radialRHS a b σ)
      (-4 * b * (a + bistableGammaZero a b σ) * bistableGammaZero a b σ)
      √(a + bistableGammaZero a b σ) := by
  let r₁ := √(a + bistableGammaZero a b σ)
  have hr₁_sq : r₁ ^ 2 = a + bistableGammaZero a b σ :=
    Real.sq_sqrt (add_nonneg ha (bistableGammaZero_nonneg a b σ))
  have hr₁_pow4 : r₁ ^ 4 = (a + bistableGammaZero a b σ) ^ 2 := by
    calc r₁ ^ 4 = (r₁ ^ 2) ^ 2 := by ring
      _ = (a + bistableGammaZero a b σ) ^ 2 := by rw [hr₁_sq]
  have hgain := radialGain_add_bistableGammaZero hb hσ; rw [radialGain_def] at hgain
  refine (hasDerivAt_radialRHS a b σ r₁).congr_deriv ?_; rw [hr₁_sq, hr₁_pow4]; linarith

/-- When `a > 0`, `b > 0`, and `-a ^ 2 * b < σ`, the radial Jacobian at
$r_1 = \sqrt{a + \gamma_0}$ is strictly negative (`< 0`). -/
theorem radialRHS_deriv_sqrt_add_bistableGammaZero_neg {a b σ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ : -a ^ 2 * b < σ) :
    -4 * b * (a + bistableGammaZero a b σ) * bistableGammaZero a b σ < 0 := by
  have hγ := bistableGammaZero_pos hb hσ; have hadd := add_bistableGammaZero_pos ha b σ
  have hpos : 0 < 4 * b * (a + bistableGammaZero a b σ) * bistableGammaZero a b σ := by positivity
  linarith

/-- At `σ = -a ^ 2 * b` (`b > 0`), the radial Jacobian at $r_1 = \sqrt{a}$ vanishes. -/
theorem radialRHS_deriv_sqrt_add_bistableGammaZero_neg_sq_mul {a b : ℝ} (hb : 0 < b) :
    -4 * b * (a + bistableGammaZero a b (-a ^ 2 * b)) *
      bistableGammaZero a b (-a ^ 2 * b) = 0 := by rw [bistableGammaZero_neg_sq_mul hb, mul_zero]

/-- Radial linearization at $r_2 = \sqrt{a - \gamma_0}$ (`a ≥ 0`, `b > 0`,
`-a ^ 2 * b ≤ σ ≤ 0`). -/
theorem hasDerivAt_radialRHS_sqrt_sub_bistableGammaZero {a b σ : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hσ₁ : -a ^ 2 * b ≤ σ) (hσ₂ : σ ≤ 0) :
    HasDerivAt (radialRHS a b σ)
      (4 * b * (a - bistableGammaZero a b σ) * bistableGammaZero a b σ)
      √(a - bistableGammaZero a b σ) := by
  let r₂ := √(a - bistableGammaZero a b σ)
  have hr₂_sq : r₂ ^ 2 = a - bistableGammaZero a b σ :=
    Real.sq_sqrt (sub_bistableGammaZero_nonneg ha hb hσ₂)
  have hr₂_pow4 : r₂ ^ 4 = (a - bistableGammaZero a b σ) ^ 2 := by
    calc r₂ ^ 4 = (r₂ ^ 2) ^ 2 := by ring
      _ = (a - bistableGammaZero a b σ) ^ 2 := by rw [hr₂_sq]
  have hgain := radialGain_sub_bistableGammaZero hb hσ₁; rw [radialGain_def] at hgain
  refine (hasDerivAt_radialRHS a b σ r₂).congr_deriv ?_; rw [hr₂_sq, hr₂_pow4]; linarith

/-- When `a > 0`, `b > 0`, and `-a ^ 2 * b < σ < 0`, the radial Jacobian at
$r_2 = \sqrt{a - \gamma_0}$ is strictly positive (`> 0`). -/
theorem radialRHS_deriv_sqrt_sub_bistableGammaZero_pos {a b σ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ₁ : -a ^ 2 * b < σ) (hσ₂ : σ < 0) :
    0 < 4 * b * (a - bistableGammaZero a b σ) * bistableGammaZero a b σ := by
  have hγ := bistableGammaZero_pos hb hσ₁; have hsub := sub_bistableGammaZero_pos ha hb hσ₂
  positivity

/-! ## 3. Stability Classification Across All Four Regimes of $\sigma$ -/

/-! ### Case (i): Subcritical Regime `σ < -a ^ 2 * b` -/

/-- For any nonzero frequency `ω ≠ 0`, `0` is the unique equilibrium of
`bistableVectorField ω a b σ`. -/
theorem bistableVectorField_eq_zero_iff_of_ne_zero {ω a b σ : ℝ} (hω : ω ≠ 0)
    {z : EuclideanSpace ℝ (Fin 2)} : bistableVectorField ω a b σ z = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, bistableVectorField_zero]⟩
  have hrot : ⟪planarRot90 z, bistableVectorField ω a b σ z⟫_ℝ = 0 := by rw [h, inner_zero_right]
  rw [bistableVectorField_eq_rot_add_radialGain, inner_add_right, inner_smul_right,
    inner_smul_right, inner_planarRot90_self, mul_zero, add_zero,
    real_inner_self_eq_norm_sq, norm_planarRot90] at hrot
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hrot).resolve_left hω))

/-- **Unique equilibrium in the subcritical regime**: when `σ < -a ^ 2 * b` (`b > 0`), `0` is the
unique equilibrium of `bistableVectorField ω a b σ`. -/
theorem bistableVectorField_eq_zero_iff_of_lt_neg_sq {ω a b σ : ℝ}
    (hb : 0 < b) (hσ : σ < -a ^ 2 * b) {z : EuclideanSpace ℝ (Fin 2)} :
    bistableVectorField ω a b σ z = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, bistableVectorField_zero]⟩
  have hinn : ⟪z, bistableVectorField ω a b σ z⟫_ℝ = 0 := by rw [h, inner_zero_right]
  rw [inner_self_bistableVectorField] at hinn
  have hnsq := (mul_eq_zero.mp hinn).resolve_right (radialGain_neg_of_lt_neg_sq hb hσ (‖z‖ ^ 2)).ne
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq)

/-- **Global exponential stability for `b > 0` when `σ < -a ^ 2 * b`**:
$\|z(t)\|^2 \le \|z_0\|^2 e^{2 (\sigma + a^2 b) t}$ for all `t ≥ 0`. -/
theorem norm_sq_le_mul_exp_of_lt_neg_sq {ω a b σ : ℝ} (hb : 0 < b)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz : ODE.IsGlobalForwardODESol (bistableVectorField ω a b σ) univ z₀ z)
    {t : ℝ} (ht : 0 ≤ t) : ‖z t‖ ^ 2 ≤ ‖z₀‖ ^ 2 * Real.exp (2 * (σ + a ^ 2 * b) * t) := by
  have hle : ∀ s ∈ Ici 0,
      2 * ‖z s‖ ^ 2 * radialGain a b σ (‖z s‖ ^ 2) ≤
        -(-2 * (σ + a ^ 2 * b)) * ‖z s‖ ^ 2 := fun s _ ↦ by
    have hgain : radialGain a b σ (‖z s‖ ^ 2) ≤ σ + a ^ 2 * b := by
      rw [radialGain_eq_complete_sq]
      have : 0 ≤ b * (‖z s‖ ^ 2 - a) ^ 2 := mul_nonneg hb.le (sq_nonneg _); linarith
    have hnsq : 0 ≤ ‖z s‖ ^ 2 := sq_nonneg _; nlinarith
  simpa [hz.apply_zero, sub_zero] using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
    (continuousOn_norm_sq_Ici_of_bistable hz)
    (fun _ hs ↦ hasDerivWithinAt_norm_sq_Ici_of_bistable hz hs) hle ht

/-- **Global asymptotic convergence in the subcritical regime**: when `σ < -a ^ 2 * b` (`b > 0`),
every global forward solution `z` converges to `0`. -/
theorem tendsto_zero_of_lt_neg_sq {ω a b σ : ℝ} (hb : 0 < b) (hσ : σ < -a ^ 2 * b)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz : ODE.IsGlobalForwardODESol (bistableVectorField ω a b σ) univ z₀ z) :
    Filter.Tendsto z Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let c : ℝ := -2 * (σ + a ^ 2 * b)
  have hc : 0 < c := by dsimp [c]; linarith
  have hkl : Filter.Tendsto (fun t ↦ ‖z₀‖ ^ 2 * Real.exp (-c * t)) Filter.atTop (nhds 0) := by
    simpa only [one_mul] using (ODE.isClassKL_mul_exp one_pos hc).tendsto_right (sq_nonneg ‖z₀‖)
  have hsq : Filter.Tendsto (fun t ↦ ‖z t‖ ^ 2) Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun t ↦ sq_nonneg ‖z t‖)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_) hkl
    have hbound := norm_sq_le_mul_exp_of_lt_neg_sq hb hz ht
    have heq : 2 * (σ + a ^ 2 * b) * t = -c * t := by dsimp [c]; ring
    rw [← heq]; exact hbound
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg (z t))

/-- **Global equilibrium basin in the subcritical regime**: when `σ < -a ^ 2 * b`
(`a > 0`, `b > 0`), `equilibriumBasin (bistableFlow ω a b σ) 0 = Set.univ`. -/
theorem equilibriumBasin_bistableFlow_of_lt_neg_sq {ω a b σ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ : σ < -a ^ 2 * b) :
    equilibriumBasin (bistableFlow ω a b σ) 0 = Set.univ := by
  ext z₀; simp only [mem_equilibriumBasin_iff, mem_univ, iff_true]
  exact tendsto_zero_of_lt_neg_sq hb hσ (isGlobalForwardODESol_bistableFlow ω σ ha hb z₀)

/-! ### Case (ii): Saddle-Node Bifurcation Regime `σ = -a ^ 2 * b` -/

/-- At `σ = -a ^ 2 * b` (`b > 0`), `outerLimitCycle a b (-a ^ 2 * b) = {z | ‖z‖ ^ 2 = a}`. -/
theorem outerLimitCycle_neg_sq_mul {a b : ℝ} (hb : 0 < b) :
    outerLimitCycle a b (-a ^ 2 * b) = {z | ‖z‖ ^ 2 = a} := by
  ext z; change ‖z‖ ^ 2 = a + bistableGammaZero a b (-a ^ 2 * b) ↔ ‖z‖ ^ 2 = a
  rw [bistableGammaZero_neg_sq_mul hb, add_zero]

/-- At `σ = -a ^ 2 * b` (`b > 0`), `innerLimitCycle a b (-a ^ 2 * b) = {z | ‖z‖ ^ 2 = a}`. -/
theorem innerLimitCycle_neg_sq_mul {a b : ℝ} (hb : 0 < b) :
    innerLimitCycle a b (-a ^ 2 * b) = {z | ‖z‖ ^ 2 = a} := by
  ext z; change ‖z‖ ^ 2 = a - bistableGammaZero a b (-a ^ 2 * b) ↔ ‖z‖ ^ 2 = a
  rw [bistableGammaZero_neg_sq_mul hb, sub_zero]

/-- At `σ = -a ^ 2 * b` (`b > 0`), the outer and inner limit cycles coalesce. -/
theorem outerLimitCycle_eq_innerLimitCycle_neg_sq_mul {a b : ℝ} (hb : 0 < b) :
    outerLimitCycle a b (-a ^ 2 * b) = innerLimitCycle a b (-a ^ 2 * b) := by
  rw [outerLimitCycle_neg_sq_mul hb, innerLimitCycle_neg_sq_mul hb]

/-- **Equilibrium basin at the saddle-node threshold `σ = -a ^ 2 * b`** (`a > 0`, `b > 0`):
`equilibriumBasin (bistableFlow ω a b (-a ^ 2 * b)) 0 = {z | ‖z‖ ^ 2 < a}`. -/
theorem equilibriumBasin_bistableFlow_neg_sq_mul {ω a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    equilibriumBasin (bistableFlow ω a b (-a ^ 2 * b)) 0 = {z | ‖z‖ ^ 2 < a} := by
  have hσ_neg : -a ^ 2 * b < 0 := by have : 0 < a ^ 2 * b := mul_pos (sq_pos_of_pos ha) hb; linarith
  have hreg : regionOfAttractionEq a b (-a ^ 2 * b) = {z | ‖z‖ ^ 2 < a} := by
    ext z; change ‖z‖ ^ 2 < a - bistableGammaZero a b (-a ^ 2 * b) ↔ ‖z‖ ^ 2 < a
    rw [bistableGammaZero_neg_sq_mul hb, sub_zero]
  rw [← hreg]; ext z₀; rw [mem_equilibriumBasin_iff]
  have hz := isGlobalForwardODESol_bistableFlow ω (-a ^ 2 * b) ha hb z₀
  refine ⟨fun hlim ↦ ?_, tendsto_zero_of_mem_regionOfAttractionEq hb le_rfl hz⟩
  by_contra hnot
  exact not_tendsto_zero_of_notMem_regionOfAttractionEq ha hb le_rfl hσ_neg hz hnot hlim

/-- **Quadratic differential inequality decay helper**: if `u ≥ 0` on `[0, ∞)` has right-hand
derivative `u' s ≤ -c * u s ^ 2` (`c > 0`), then `u t → 0` as `t → ∞`. -/
theorem tendsto_zero_of_hasDerivWithinAt_le_neg_mul_sq {u u' : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hu : ContinuousOn u (Ici 0))
    (hud : ∀ s ∈ Ici 0, HasDerivWithinAt u (u' s) (Ici s) s)
    (hnn : ∀ s ∈ Ici 0, 0 ≤ u s) (hle : ∀ s ∈ Ici 0, u' s ≤ -c * u s ^ 2) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  have hant : AntitoneOn u (Ici 0) := fun t₁ ht₁ t₂ _ h12 ↦ by
    have hcont_sub : ContinuousOn u (Icc t₁ t₂) := hu.mono (fun s hs ↦ ht₁.trans hs.1)
    have hd_sub : ∀ s ∈ Ico t₁ t₂, HasDerivWithinAt u (u' s) (Ici s) s :=
      fun s hs ↦ hud s (ht₁.trans hs.1)
    have hle_sub : ∀ s ∈ Ico t₁ t₂, u' s ≤ -0 * u s := fun s hs ↦ by
      rw [neg_zero, zero_mul]; have : 0 ≤ c * u s ^ 2 := mul_nonneg hc.le (sq_nonneg _)
      linarith [hle s (ht₁.trans hs.1)]
    simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
      hcont_sub hd_sub hle_sub ⟨h12, le_rfl⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  have hex : ∃ T ≥ (0 : ℝ), u T < ε := by
    by_contra hnot
    have hnot' : ∀ s ≥ (0 : ℝ), ε ≤ u s := fun s hs ↦ not_lt.mp fun h ↦ hnot ⟨s, hs, h⟩
    have hlin : ∀ s ∈ Ici 0, u' s ≤ -(c * ε) * u s := fun s hs ↦ by
      have h1 : (c * ε) * u s ≤ c * u s ^ 2 := by
        calc (c * ε) * u s = c * (ε * u s) := by ring
          _ ≤ c * (u s * u s) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hnot' s hs) (hnn s hs)) hc.le
          _ = c * u s ^ 2 := by ring
      linarith [hle s hs]
    have hexp_bound : ∀ t ≥ 0, u t ≤ u 0 * Real.exp (-(c * ε) * t) := fun t ht ↦ by
      simpa [sub_zero] using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hu hud hlin ht
    have hkl : Filter.Tendsto (fun t ↦ u 0 * Real.exp (-(c * ε) * t)) Filter.atTop (nhds 0) := by
      simpa only [one_mul] using
        (ODE.isClassKL_mul_exp one_pos (mul_pos hc hε)).tendsto_right (hnn 0 le_rfl)
    rw [Metric.tendsto_atTop] at hkl; obtain ⟨N, hN⟩ := hkl ε hε
    let t₀ : ℝ := max N 0
    have ht₀_nn : 0 ≤ t₀ := le_max_right N 0; have hdist := hN t₀ (le_max_left N 0)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (hnn 0 le_rfl) (Real.exp_nonneg _))] at hdist
    exact (hnot' t₀ ht₀_nn).not_gt ((hexp_bound t₀ ht₀_nn).trans_lt hdist)
  obtain ⟨T, hT0, hTε⟩ := hex
  refine ⟨T, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := hT0.trans ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn t ht0)]; exact (hant hT0 ht0 ht).trans_lt hTε

/-- At `σ = -a ^ 2 * b` (`a > 0`, `b > 0`), for any `z₀` with `a ≤ ‖z₀‖ ^ 2`, `‖z t‖ ^ 2 → a`. -/
theorem tendsto_norm_sq_a_of_ge_neg_sq_mul {ω a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz : ODE.IsGlobalForwardODESol (bistableVectorField ω a b (-a ^ 2 * b)) univ z₀ z)
    (hz₀ : a ≤ ‖z₀‖ ^ 2) : Filter.Tendsto (fun t ↦ ‖z t‖ ^ 2) Filter.atTop (nhds a) := by
  have hz₀_mem : z₀ ∈ regionOfAttractionCycleOuter a b (-a ^ 2 * b) := by
    rw [mem_regionOfAttractionCycleOuter_iff, bistableGammaZero_neg_sq_mul hb, add_zero]; exact hz₀
  let u : ℝ → ℝ := fun t ↦ ‖z t‖ ^ 2 - a
  let u' : ℝ → ℝ := fun t ↦ 2 * ‖z t‖ ^ 2 * radialGain a b (-a ^ 2 * b) (‖z t‖ ^ 2)
  have hu_cont : ContinuousOn u (Ici 0) :=
    (continuousOn_norm_sq_Ici_of_bistable hz).sub continuousOn_const
  have hud : ∀ s ∈ Ici 0, HasDerivWithinAt u (u' s) (Ici s) s :=
    fun _ hs ↦ (hasDerivWithinAt_norm_sq_Ici_of_bistable hz hs).sub_const a
  have hnn : ∀ s ∈ Ici 0, 0 ≤ u s := fun s hs ↦ by
    have hmem := mem_regionOfAttractionCycleOuter_of_mem hb le_rfl hz hz₀_mem hs
    rw [mem_regionOfAttractionCycleOuter_iff, bistableGammaZero_neg_sq_mul hb, add_zero] at hmem
    exact sub_nonneg.mpr hmem
  have hle : ∀ s ∈ Ici 0, u' s ≤ -(2 * b * a) * u s ^ 2 := fun s hs ↦ by
    have hge : a ≤ ‖z s‖ ^ 2 := sub_nonneg.mp (hnn s hs)
    have hfac : u' s = -2 * b * ‖z s‖ ^ 2 * u s ^ 2 := by
      dsimp [u', u]; rw [radialGain_eq_complete_sq]; ring
    rw [hfac]
    have h1 : 2 * b * a ≤ 2 * b * ‖z s‖ ^ 2 := mul_le_mul_of_nonneg_left hge (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (u s)); linarith
  have hu_lim := tendsto_zero_of_hasDerivWithinAt_le_neg_mul_sq (by positivity) hu_cont hud hnn hle
  have hadd := (tendsto_const_nhds (x := a)).add hu_lim
  rw [add_zero] at hadd; exact hadd.congr fun t ↦ by dsimp [u]; ring

/-- **Semi-stability of $\mathcal{C}_1$ (outer attractivity)** at `σ = -a ^ 2 * b`
(`a > 0`, `b > 0`): the basin of `outerLimitCycle a b (-a ^ 2 * b)` is `{z | a ≤ ‖z‖ ^ 2}`. -/
theorem limitCycleBasin_bistableFlow_neg_sq_mul {ω a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    limitCycleBasin (bistableFlow ω a b (-a ^ 2 * b))
      (outerLimitCycle a b (-a ^ 2 * b)) = {z | a ≤ ‖z‖ ^ 2} := by
  ext z₀; rw [mem_limitCycleBasin_iff, outerLimitCycle_neg_sq_mul hb]
  change Filter.Tendsto (fun t ↦ Metric.infDist (bistableFlow ω a b (-a ^ 2 * b) t z₀)
    {w | ‖w‖ ^ 2 = a}) Filter.atTop (nhds 0) ↔ a ≤ ‖z₀‖ ^ 2
  have hz := isGlobalForwardODESol_bistableFlow ω (-a ^ 2 * b) ha hb z₀
  constructor
  · intro hlim; by_contra hnot; rw [not_le] at hnot
    have hmem : z₀ ∈ regionOfAttractionEq a b (-a ^ 2 * b) := by
      rw [mem_regionOfAttractionEq_iff, bistableGammaZero_neg_sq_mul hb, sub_zero]; exact hnot
    have hsq_zero := tendsto_norm_sq_zero_of_mem_regionOfAttractionEq hb le_rfl hz hmem
    have hsq_a := tendsto_norm_sq_of_tendsto_infDist_circle_zero ha hlim
    exact ha.ne' (tendsto_nhds_unique hsq_a hsq_zero)
  · intro hz₀
    simpa using tendsto_infDist_circle_of_tendsto_norm_sq ha
      (tendsto_norm_sq_a_of_ge_neg_sq_mul ha hb hz hz₀)

/-- **Semi-stability of $\mathcal{C}_1$ (inner repulsion)** at `σ = -a ^ 2 * b`: for
`‖z₀‖ ^ 2 < a`, distance to $\mathcal{C}_1$ converges to `√a > 0`. -/
theorem tendsto_infDist_outerLimitCycle_neg_sq_mul_of_lt {ω a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {z₀ : EuclideanSpace ℝ (Fin 2)} (hz₀ : ‖z₀‖ ^ 2 < a) :
    Filter.Tendsto
      (fun t ↦ Metric.infDist (bistableFlow ω a b (-a ^ 2 * b) t z₀)
        (outerLimitCycle a b (-a ^ 2 * b)))
      Filter.atTop (nhds √a) := by
  have hz := isGlobalForwardODESol_bistableFlow ω (-a ^ 2 * b) ha hb z₀
  have hmem : z₀ ∈ regionOfAttractionEq a b (-a ^ 2 * b) := by
    rw [mem_regionOfAttractionEq_iff, bistableGammaZero_neg_sq_mul hb, sub_zero]; exact hz₀
  have hsq := tendsto_norm_sq_zero_of_mem_regionOfAttractionEq hb le_rfl hz hmem
  rw [outerLimitCycle_neg_sq_mul hb]
  simpa [abs_of_nonneg (Real.sqrt_nonneg a)] using
    tendsto_infDist_circle_of_tendsto_norm_sq ha hsq

/-! ### Case (iii): Bistable Regime `-a ^ 2 * b < σ < 0` and Instability of $\mathcal{C}_2$ -/

/-- **Inner repulsion of $\mathcal{C}_2$ on $\mathcal{A}_e$**:
$\mathrm{dist}(z(t), \mathcal{C}_2) \to \sqrt{a - \gamma_0}$. -/
theorem tendsto_infDist_innerLimitCycle_of_mem_regionOfAttractionEq {ω a b σ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ₁ : -a ^ 2 * b < σ) (hσ₂ : σ < 0)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz : ODE.IsGlobalForwardODESol (bistableVectorField ω a b σ) univ z₀ z)
    (hz₀ : z₀ ∈ regionOfAttractionEq a b σ) :
    Filter.Tendsto (fun t ↦ Metric.infDist (z t) (innerLimitCycle a b σ))
      Filter.atTop (nhds √(a - bistableGammaZero a b σ)) := by
  have hsq := tendsto_norm_sq_zero_of_mem_regionOfAttractionEq hb hσ₁.le hz hz₀
  simpa [innerLimitCycle_def, abs_of_nonneg (Real.sqrt_nonneg _)] using
    tendsto_infDist_circle_of_tendsto_norm_sq (sub_bistableGammaZero_pos ha hb hσ₂) hsq

/-- **Outer repulsion of $\mathcal{C}_2$ on $\mathcal{A}_\ell$**:
$\mathrm{dist}(z(t), \mathcal{C}_2) \to \sqrt{a + \gamma_0} - \sqrt{a - \gamma_0}$. -/
theorem tendsto_infDist_innerLimitCycle_of_mem_regionOfAttractionCycle {ω a b σ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ₁ : -a ^ 2 * b < σ) (hσ₂ : σ < 0)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz : ODE.IsGlobalForwardODESol (bistableVectorField ω a b σ) univ z₀ z)
    (hz₀ : z₀ ∈ regionOfAttractionCycle a b σ) :
    Filter.Tendsto (fun t ↦ Metric.infDist (z t) (innerLimitCycle a b σ))
      Filter.atTop (nhds (√(a + bistableGammaZero a b σ) - √(a - bistableGammaZero a b σ))) := by
  have hsub_pos := sub_bistableGammaZero_pos ha hb hσ₂
  have hγ : 0 ≤ bistableGammaZero a b σ := bistableGammaZero_nonneg a b σ
  have hle_sqrt : √(a - bistableGammaZero a b σ) ≤ √(a + bistableGammaZero a b σ) :=
    Real.sqrt_le_sqrt (by linarith)
  have hsq := tendsto_norm_sq_add_bistableGammaZero_of_mem_regionOfAttractionCycle
    ha hb hσ₁ hσ₂ hz hz₀
  simpa [innerLimitCycle_def, abs_of_nonneg (sub_nonneg.mpr hle_sqrt)] using
    tendsto_infDist_circle_of_tendsto_norm_sq hsub_pos hsq

/-- **Global instability of $\mathcal{C}_2$**: in the bistable regime
`-a ^ 2 * b < σ < 0` (`a > 0`, `b > 0`), the basin of `innerLimitCycle a b σ` is strictly
`innerLimitCycle a b σ`. -/
theorem limitCycleBasin_innerLimitCycle_bistableFlow {ω a b σ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ₁ : -a ^ 2 * b < σ) (hσ₂ : σ < 0) :
    limitCycleBasin (bistableFlow ω a b σ) (innerLimitCycle a b σ) = innerLimitCycle a b σ := by
  have hsub_pos := sub_bistableGammaZero_pos ha hb hσ₂
  have hγ : 0 < bistableGammaZero a b σ := bistableGammaZero_pos hb hσ₁
  ext z₀; rw [mem_limitCycleBasin_iff]
  have hz := isGlobalForwardODESol_bistableFlow ω σ ha hb z₀
  constructor
  · intro hlim
    rcases mem_regionOfAttractionEq_or_innerLimitCycle_or_regionOfAttractionCycle a b σ z₀ with
      heq_mem | hinner | hcyc_mem
    · have hlim₂ := tendsto_infDist_innerLimitCycle_of_mem_regionOfAttractionEq
        ha hb hσ₁ hσ₂ hz heq_mem
      exact False.elim ((Real.sqrt_pos.mpr hsub_pos).ne' (tendsto_nhds_unique hlim₂ hlim))
    · exact hinner
    · have hlim₂ := tendsto_infDist_innerLimitCycle_of_mem_regionOfAttractionCycle
        ha hb hσ₁ hσ₂ hz hcyc_mem
      have hlt_sqrt : √(a - bistableGammaZero a b σ) < √(a + bistableGammaZero a b σ) :=
        Real.sqrt_lt_sqrt hsub_pos.le (by linarith)
      exact False.elim ((sub_pos.mpr hlt_sqrt).ne' (tendsto_nhds_unique hlim₂ hlim))
  · intro hz₀
    have hzero : ∀ᶠ t in Filter.atTop,
        Metric.infDist (bistableFlow ω a b σ t z₀) (innerLimitCycle a b σ) = 0 :=
      (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
        have hmem := mem_innerLimitCycle_of_mem hb hσ₁.le hz hz₀ ht
        rw [innerLimitCycle_def, infDist_circle_eq_abs_norm_sub_sqrt hsub_pos]
        rw [mem_innerLimitCycle_iff] at hmem
        rw [← Real.sqrt_sq (norm_nonneg _), hmem, sub_self, abs_zero]
    exact tendsto_const_nhds.congr' (hzero.mono fun _ h ↦ h.symm)

/-! ### Case (iv): Supercritical Regime `0 ≤ σ` -/

/-- When `a ≥ 0`, `b > 0`, and `0 ≤ σ`, `a - bistableGammaZero a b σ ≤ 0`. -/
theorem sub_bistableGammaZero_nonpos_of_nonneg {a b σ : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hσ : 0 ≤ σ) : a - bistableGammaZero a b σ ≤ 0 := by
  have ha_le : a ≤ bistableGammaZero a b σ := by
    rw [bistableGammaZero_def]
    calc a = √(a ^ 2) := (Real.sqrt_sq ha).symm
      _ ≤ √(a ^ 2 + σ / b) := Real.sqrt_le_sqrt (by linarith [div_nonneg hσ hb.le])
  linarith

/-- In the supercritical regime `0 ≤ σ` (`a > 0`, `b > 0`), for `z₀ ≠ 0`, `‖z t‖ ^ 2 → a + γ₀`. -/
theorem tendsto_norm_sq_add_bistableGammaZero_of_nonneg {ω a b σ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ : 0 ≤ σ)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz : ODE.IsGlobalForwardODESol (bistableVectorField ω a b σ) univ z₀ z) (hne : z₀ ≠ 0) :
    Filter.Tendsto (fun t ↦ ‖z t‖ ^ 2) Filter.atTop (nhds (a + bistableGammaZero a b σ)) := by
  have hσ_low : -a ^ 2 * b < σ := by have : 0 < a ^ 2 * b := mul_pos (sq_pos_of_pos ha) hb; linarith
  have hsub_np := sub_bistableGammaZero_nonpos_of_nonneg ha.le hb hσ
  have hzn : 0 < ‖z₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  exact tendsto_norm_sq_add_bistableGammaZero_of_mem_regionOfAttractionCycle_of_ne_zero
    ha hb hσ_low hz (mem_regionOfAttractionCycle_iff.mpr (hsub_np.trans_lt hzn)) hne

/-- **Trivial equilibrium basin in the supercritical regime**: when `0 ≤ σ` (`a > 0`, `b > 0`),
`equilibriumBasin (bistableFlow ω a b σ) 0 = {0}`. -/
theorem equilibriumBasin_bistableFlow_of_nonneg {ω a b σ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ : 0 ≤ σ) : equilibriumBasin (bistableFlow ω a b σ) 0 = {0} := by
  ext z₀; rw [mem_equilibriumBasin_iff, mem_singleton_iff]
  have hz := isGlobalForwardODESol_bistableFlow ω σ ha hb z₀
  constructor
  · intro hlim; by_contra hne
    have hsq_zero : Filter.Tendsto (fun t ↦ ‖bistableFlow ω a b σ t z₀‖ ^ 2)
        Filter.atTop (nhds 0) := by simpa using (hlim.norm).pow 2
    have hsq_add := tendsto_norm_sq_add_bistableGammaZero_of_nonneg ha hb hσ hz hne
    exact (add_bistableGammaZero_pos ha b σ).ne' (tendsto_nhds_unique hsq_add hsq_zero)
  · rintro rfl
    exact tendsto_const_nhds.congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ (bistableFlow_zero_right ha hb ht).symm)

/-- **Global attractivity of $\mathcal{C}_1$ on `{0}ᶜ`** when `0 ≤ σ` (`a > 0`, `b > 0`):
`limitCycleBasin (bistableFlow ω a b σ) (outerLimitCycle a b σ) = {0}ᶜ`. -/
theorem limitCycleBasin_bistableFlow_of_nonneg {ω a b σ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ : 0 ≤ σ) :
    limitCycleBasin (bistableFlow ω a b σ) (outerLimitCycle a b σ) =
      ({0} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ := by
  have hadd_pos := add_bistableGammaZero_pos ha b σ
  ext z₀; rw [mem_limitCycleBasin_iff, mem_compl_iff, mem_singleton_iff]
  have hz := isGlobalForwardODESol_bistableFlow ω σ ha hb z₀
  constructor
  · intro hlim hzero; subst hzero
    have hsq_add := tendsto_norm_sq_of_tendsto_infDist_circle_zero hadd_pos hlim
    have hev : ∀ᶠ t in Filter.atTop, ‖bistableFlow ω a b σ t 0‖ ^ 2 = 0 :=
      (eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ by
        rw [bistableFlow_zero_right ha hb ht, norm_zero, sq, mul_zero]
    have hsq_zero : Filter.Tendsto (fun t ↦ ‖bistableFlow ω a b σ t 0‖ ^ 2)
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    exact hadd_pos.ne' (tendsto_nhds_unique hsq_add hsq_zero)
  · intro hne
    simpa [outerLimitCycle_def] using tendsto_infDist_circle_of_tendsto_norm_sq hadd_pos
      (tendsto_norm_sq_add_bistableGammaZero_of_nonneg ha hb hσ hz hne)

/-- **Finite-time escape from `0` when `σ > 0`**: for `a > 0`, `b > 0`, `σ > 0`, and any
`δ > 0`, starting at `w₀ = planarCol (min (δ / 2) (√a / 2)) 0` satisfies `w₀ ≠ 0`, `‖w₀‖ < δ`,
and reaches `a ≤ ‖bistableFlow ω a b σ t w₀‖ ^ 2` at some `t ≥ 0`. -/
theorem exists_bistableFlow_escape_of_pos_sigma {ω a b σ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ : 0 < σ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w₀ : EuclideanSpace ℝ (Fin 2), w₀ ≠ 0 ∧ ‖w₀‖ < δ ∧
      ∃ t ≥ 0, a ≤ ‖bistableFlow ω a b σ t w₀‖ ^ 2 := by
  have hsqrta_pos : 0 < √a := Real.sqrt_pos.mpr ha
  let r₀ : ℝ := min (δ / 2) (√a / 2)
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by positivity)
  have hr₀_lt_δ : r₀ < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  let w₀ : EuclideanSpace ℝ (Fin 2) := planarCol r₀ 0
  let w : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ bistableFlow ω a b σ t w₀
  have hw0_norm : ‖w 0‖ = r₀ := by
    dsimp [w, w₀]
    rw [bistableFlow_zero, norm_planarCol, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hr₀_pos.le]
  have hw0_sq : ‖w 0‖ ^ 2 = r₀ ^ 2 := by rw [hw0_norm]
  have hw0_norm' : ‖w₀‖ = r₀ := by simpa [w, bistableFlow_zero] using hw0_norm
  have hw0_ne : w₀ ≠ 0 := by rw [← norm_pos_iff, hw0_norm']; exact hr₀_pos
  have hw0_lt : ‖w₀‖ < δ := by rw [hw0_norm']; exact hr₀_lt_δ
  refine ⟨w₀, hw0_ne, hw0_lt, ?_⟩
  by_contra hno_escape; push Not at hno_escape
  have hfg_ge : ∀ η : ℝ, 0 ≤ η → η ≤ a → σ ≤ radialGain a b σ η := fun η hη0 hηa ↦ by
    have hdiff : radialGain a b σ η - σ = b * η * (2 * a - η) := by
      rw [radialGain_def]; ring
    linarith [mul_nonneg (mul_nonneg hb.le hη0) (by linarith : 0 ≤ 2 * a - η)]
  have hw_ge_r0 : ∀ t ≥ 0, r₀ ^ 2 ≤ ‖w t‖ ^ 2 := fun t ht ↦ by
    have hV_cont : ContinuousOn (fun s ↦ ‖w s‖ ^ 2) (Icc 0 t) :=
      ((continuous_norm.pow 2).comp_continuousOn (continuousOn_bistableFlow ω σ ha hb w₀)).mono
        Icc_subset_Ici_self
    have hVd : ∀ s ∈ Ico 0 t,
        HasDerivWithinAt (fun u ↦ ‖w u‖ ^ 2)
          (2 * ‖w s‖ ^ 2 * radialGain a b σ (‖w s‖ ^ 2)) (Ici s) s :=
      fun s hs ↦ hasDerivWithinAt_norm_sq_of_bistable_ode
        (hasDerivWithinAt_Ici_bistableFlow ω σ ha hb w₀ hs.1)
    refine ge_of_hasDerivWithinAt_nonneg_below_barrier hV_cont hVd hw0_sq.ge
      (fun s hs _ ↦ ?_) ⟨ht, le_rfl⟩
    have hfg : 0 ≤ radialGain a b σ (‖w s‖ ^ 2) :=
      hσ.le.trans (hfg_ge (‖w s‖ ^ 2) (sq_nonneg _) (hno_escape s hs.1).le)
    positivity
  let c : ℝ := 2 * r₀ ^ 2 * σ
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let T : ℝ := a / c
  have hT_pos : 0 < T := div_pos ha hc_pos
  have hg_cont : ContinuousOn (fun s ↦ (r₀ ^ 2 + c * s) - ‖w s‖ ^ 2) (Icc 0 T) :=
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).sub
      (((continuous_norm.pow 2).comp_continuousOn
        (continuousOn_bistableFlow ω σ ha hb w₀)).mono Icc_subset_Ici_self)
  have hg_deriv : ∀ s ∈ Ico 0 T,
      HasDerivWithinAt (fun u ↦ (r₀ ^ 2 + c * u) - ‖w u‖ ^ 2)
        (c - 2 * ‖w s‖ ^ 2 * radialGain a b σ (‖w s‖ ^ 2)) (Ici s) s := fun s hs ↦ by
    have hlin : HasDerivWithinAt (fun u : ℝ ↦ r₀ ^ 2 + c * u) c (Ici s) s := by
      simpa using ((hasDerivAt_id s).const_mul c).const_add (r₀ ^ 2) |>.hasDerivWithinAt
    exact hlin.sub (hasDerivWithinAt_norm_sq_of_bistable_ode
      (hasDerivWithinAt_Ici_bistableFlow ω σ ha hb w₀ hs.1))
  have hg_le : (r₀ ^ 2 + c * T) - ‖w T‖ ^ 2 ≤ 0 :=
    le_of_hasDerivWithinAt_nonpos_above_barrier hg_cont hg_deriv (by simp [hw0_sq])
      (fun s hs _ ↦ by
        have h1 : r₀ ^ 2 ≤ ‖w s‖ ^ 2 := hw_ge_r0 s hs.1
        have h2 : σ ≤ radialGain a b σ (‖w s‖ ^ 2) :=
          hfg_ge (‖w s‖ ^ 2) (sq_nonneg _) (hno_escape s hs.1).le
        have h3 : c ≤ 2 * ‖w s‖ ^ 2 * radialGain a b σ (‖w s‖ ^ 2) := by
          dsimp [c]; nlinarith [hσ.le]
        linarith)
      ⟨hT_pos.le, le_rfl⟩
  have hmul_T : c * T = a := mul_div_cancel₀ a hc_pos.ne'
  have hwT_lt : ‖w T‖ ^ 2 < a := hno_escape T hT_pos.le
  linarith [sq_pos_of_pos hr₀_pos]

/-- **Lyapunov instability of `0` in the supercritical regime `0 ≤ σ`**: for `a > 0`, `b > 0`,
`0 ≤ σ`, and every `δ > 0`, there exists a nonzero initial state `z₀` with `‖z₀‖ < δ` whose
trajectory under `bistableFlow ω a b σ` reaches `a / 2 ≤ ‖bistableFlow ω a b σ t z₀‖ ^ 2` at some
`t ≥ 0`. -/
theorem exists_bistableFlow_escape_of_nonneg {ω a b σ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ : 0 ≤ σ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z₀ : EuclideanSpace ℝ (Fin 2), z₀ ≠ 0 ∧ ‖z₀‖ < δ ∧
      ∃ t ≥ 0, a / 2 ≤ ‖bistableFlow ω a b σ t z₀‖ ^ 2 := by
  let z₀ : EuclideanSpace ℝ (Fin 2) := planarCol (δ / 2) 0
  have hz₀_ne : z₀ ≠ 0 := by
    intro h
    have h0 : z₀ 0 = 0 := by simp [h]
    simp only [z₀, planarCol_zero] at h0
    linarith
  have hz₀_norm : ‖z₀‖ = δ / 2 := by
    dsimp [z₀]
    rw [norm_planarCol, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (half_pos hδ).le]
  have hz₀_lt : ‖z₀‖ < δ := by rw [hz₀_norm]; linarith
  have hlim := tendsto_norm_sq_add_bistableGammaZero_of_nonneg ha hb hσ
    (isGlobalForwardODESol_bistableFlow ω σ ha hb z₀) hz₀_ne
  have hlt_lim : a / 2 < a + bistableGammaZero a b σ := by
    linarith [bistableGammaZero_nonneg a b σ]
  have hev : ∀ᶠ t in atTop, a / 2 < ‖bistableFlow ω a b σ t z₀‖ ^ 2 :=
    hlim.eventually (Ioi_mem_nhds hlt_lim)
  obtain ⟨T, hT⟩ := eventually_atTop.mp hev
  let t : ℝ := max T 0
  exact ⟨z₀, hz₀_ne, hz₀_lt, t, le_max_right T 0, (hT t (le_max_left T 0)).le⟩

end Papers.arxiv_2404_03409
