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

public import Papers.arxiv_2404_03409.LimitCycles

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Basins of Attraction, Candidate Regions, and Lyapunov Functions for Individual Oscillators

Formalizes Definition 1, the candidate regions of attraction $\mathcal{A}_e, \mathcal{A}_\ell,
\mathcal{A}_\ell', \mathcal{A}_\ell''$, the sign properties of the radial gain $f(\eta)$, and the
Appendix Lyapunov function candidates $V_e, V_\ell', V_\ell''$ from Sections III-A and the Appendix
of Qin et al., *"Analytical Characterization of Epileptic Dynamics in a Bistable System"*
(`arXiv:2404.03409v1`):

1. **Basins of attraction and candidate regions** (`equilibriumBasin`, `limitCycleBasin`,
   `regionOfAttractionEq`, `regionOfAttractionCycle`, `regionOfAttractionCycleInner`,
   `regionOfAttractionCycleOuter`): Definition 1 and set inclusions/intersections.
2. **Sign characterization of `radialGain`** across $(-\infty, a - \gamma_0)$, $(a - \gamma_0,
   a + \gamma_0)$, and $(a + \gamma_0, \infty)$.
3. **Appendix Lyapunov functions** (`lyapunovEq`, `lyapunovCycleInner`, `lyapunovCycleOuter`):
   sublevel characterizations, time derivatives along `\eqref{main}`, and zero loci
   $\{0\}, \mathcal{C}_1$.

## Main declarations (in `Papers.arxiv_2404_03409`)

* `equilibriumBasin`, `limitCycleBasin`
* `regionOfAttractionEq`, `regionOfAttractionCycle`, `regionOfAttractionCycleInner`,
  `regionOfAttractionCycleOuter`, `regionOfAttractionCycle_eq_union`
* `radialGain_neg_of_lt_sub_bistableGammaZero`, `radialGain_pos_of_mem_Ioo_bistableGammaZero`,
  `radialGain_neg_of_add_bistableGammaZero_lt`
* `lyapunovEq`, `lyapunovCycleInner`, `lyapunovCycleOuter`,
  `regionOfAttractionEq_eq_lyapunovEq_sublevel`,
  `regionOfAttractionCycleInner_eq_lyapunovCycleInner_Ico`,
  `regionOfAttractionCycleOuter_eq_lyapunovCycleOuter_Ici`

## Source correspondence (`main.tex`, `arXiv:2404.03409v1`)

* Section III-A, Definition 1 (lines 176–185): `equilibriumBasin`, `limitCycleBasin`.
* Section III-A, Theorem 1 (`\label{stability}`, lines 189–199) and Appendix (lines 440–463):
  `regionOfAttractionEq`, `regionOfAttractionCycle`, `regionOfAttractionCycleInner`,
  `regionOfAttractionCycleOuter`, `lyapunovEq`, `lyapunovCycleInner`, `lyapunovCycleOuter`.

## Formalization Notes

* In the Appendix (line 451), $\mathcal{A}_e$ is printed as $\{V_e < 2a - 2\gamma_0\}$ instead of
  $\{V_e < \frac{1}{2}(a - \gamma_0)\}$ (`regionOfAttractionEq_eq_lyapunovEq_sublevel`).
* In the Appendix (line 462), $\mathcal{A}_\ell''$ is printed as
  $\mathcal{A}_\ell' = \{V_\ell' \ge 0\}$ instead of $\mathcal{A}_\ell'' = \{V_\ell'' \ge 0\}$
  (`regionOfAttractionCycleOuter_eq_lyapunovCycleOuter_Ici`).
-/

@[expose] public section

namespace Papers.arxiv_2404_03409

open Filter Function Metric Real Set
open scoped NNReal Topology InnerProductSpace RealInnerProductSpace

/-! ## 1. Basins of Attraction and Candidate Regions of Attraction -/

/-- The **basin of attraction of an equilibrium** `e₀ : E` under a flow `φ : ℝ → E → E`: the set
of initial states whose forward trajectories converge to `e₀` as `t → ∞`. -/
def equilibriumBasin {E : Type*} [TopologicalSpace E] (φ : ℝ → E → E) (e₀ : E) : Set E :=
  {z | Filter.Tendsto (fun t ↦ φ t z) Filter.atTop (nhds e₀)}

/-- Defining equality for `equilibriumBasin`. -/
theorem equilibriumBasin_def {E : Type*} [TopologicalSpace E] (φ : ℝ → E → E) (e₀ : E) :
    equilibriumBasin φ e₀ = {z | Filter.Tendsto (fun t ↦ φ t z) Filter.atTop (nhds e₀)} := rfl

@[simp, grind =]
theorem mem_equilibriumBasin_iff {E : Type*} [TopologicalSpace E] {φ : ℝ → E → E} {e₀ z : E} :
    z ∈ equilibriumBasin φ e₀ ↔ Filter.Tendsto (fun t ↦ φ t z) Filter.atTop (nhds e₀) := Iff.rfl

/-- The **basin of attraction of a limit cycle** (or target set) `C : Set E` under a flow
`φ : ℝ → E → E`: the set of initial states whose distance to `C` converges to `0` as `t → ∞`. -/
def limitCycleBasin {E : Type*} [PseudoMetricSpace E] (φ : ℝ → E → E) (C : Set E) : Set E :=
  {z | Filter.Tendsto (fun t ↦ Metric.infDist (φ t z) C) Filter.atTop (nhds 0)}

/-- Defining equality for `limitCycleBasin`. -/
theorem limitCycleBasin_def {E : Type*} [PseudoMetricSpace E] (φ : ℝ → E → E) (C : Set E) :
    limitCycleBasin φ C =
      {z | Filter.Tendsto (fun t ↦ Metric.infDist (φ t z) C) Filter.atTop (nhds 0)} := rfl

@[simp, grind =]
theorem mem_limitCycleBasin_iff {E : Type*} [PseudoMetricSpace E] {φ : ℝ → E → E} {C : Set E}
    {z : E} : z ∈ limitCycleBasin φ C ↔
      Filter.Tendsto (fun t ↦ Metric.infDist (φ t z) C) Filter.atTop (nhds 0) := Iff.rfl

/-- Candidate equilibrium region of attraction
$\mathcal{A}_e := \{z \in \mathbb{R}^2 : \|z\|^2 < a - \gamma_0\}$. -/
def regionOfAttractionEq (a b σ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | ‖z‖ ^ 2 < a - bistableGammaZero a b σ}

/-- Defining equality for `regionOfAttractionEq`. -/
theorem regionOfAttractionEq_def (a b σ : ℝ) :
    regionOfAttractionEq a b σ = {z | ‖z‖ ^ 2 < a - bistableGammaZero a b σ} := rfl

@[simp, grind =]
theorem mem_regionOfAttractionEq_iff {a b σ : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ regionOfAttractionEq a b σ ↔ ‖z‖ ^ 2 < a - bistableGammaZero a b σ := Iff.rfl

/-- Candidate limit-cycle region of attraction
$\mathcal{A}_\ell := \{z \in \mathbb{R}^2 : \|z\|^2 > a - \gamma_0\}$. -/
def regionOfAttractionCycle (a b σ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | a - bistableGammaZero a b σ < ‖z‖ ^ 2}

/-- Defining equality for `regionOfAttractionCycle`. -/
theorem regionOfAttractionCycle_def (a b σ : ℝ) :
    regionOfAttractionCycle a b σ = {z | a - bistableGammaZero a b σ < ‖z‖ ^ 2} := rfl

@[simp, grind =]
theorem mem_regionOfAttractionCycle_iff {a b σ : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ regionOfAttractionCycle a b σ ↔ a - bistableGammaZero a b σ < ‖z‖ ^ 2 := Iff.rfl

/-- Inner annular sub-region $\mathcal{A}_\ell' := \{z : a - \gamma_0 < \|z\|^2 \le a + \gamma_0\}$.
-/
def regionOfAttractionCycleInner (a b σ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | a - bistableGammaZero a b σ < ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ a + bistableGammaZero a b σ}

/-- Defining equality for `regionOfAttractionCycleInner`. -/
theorem regionOfAttractionCycleInner_def (a b σ : ℝ) :
    regionOfAttractionCycleInner a b σ =
      {z | a - bistableGammaZero a b σ < ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ a + bistableGammaZero a b σ} := rfl

@[simp, grind =]
theorem mem_regionOfAttractionCycleInner_iff {a b σ : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ regionOfAttractionCycleInner a b σ ↔
      a - bistableGammaZero a b σ < ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ a + bistableGammaZero a b σ := Iff.rfl

/-- Outer sub-region $\mathcal{A}_\ell'' := \{z : \|z\|^2 \ge a + \gamma_0\}$. -/
def regionOfAttractionCycleOuter (a b σ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | a + bistableGammaZero a b σ ≤ ‖z‖ ^ 2}

/-- Defining equality for `regionOfAttractionCycleOuter`. -/
theorem regionOfAttractionCycleOuter_def (a b σ : ℝ) :
    regionOfAttractionCycleOuter a b σ = {z | a + bistableGammaZero a b σ ≤ ‖z‖ ^ 2} := rfl

@[simp, grind =]
theorem mem_regionOfAttractionCycleOuter_iff {a b σ : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ regionOfAttractionCycleOuter a b σ ↔ a + bistableGammaZero a b σ ≤ ‖z‖ ^ 2 := Iff.rfl

/-- Decomposition $\mathcal{A}_\ell = \mathcal{A}_\ell' \cup \mathcal{A}_\ell''$ when `0 < b` and
`-a ^ 2 * b < σ`. -/
theorem regionOfAttractionCycle_eq_union {a b σ : ℝ} (hb : 0 < b) (hσ : -a ^ 2 * b < σ) :
    regionOfAttractionCycle a b σ =
      regionOfAttractionCycleInner a b σ ∪ regionOfAttractionCycleOuter a b σ := by
  have hγ : 0 < bistableGammaZero a b σ := bistableGammaZero_pos hb hσ
  ext z; simp only [mem_regionOfAttractionCycle_iff, mem_union,
    mem_regionOfAttractionCycleInner_iff, mem_regionOfAttractionCycleOuter_iff]
  refine ⟨fun hz ↦ (le_or_gt (‖z‖ ^ 2) (a + bistableGammaZero a b σ)).elim
    (fun hle ↦ Or.inl ⟨hz, hle⟩) (fun hgt ↦ Or.inr hgt.le), ?_⟩
  rintro (⟨hz, _⟩ | hz) <;> linarith

/-- When `a > 0`, `b > 0`, and `σ < 0`, `0 ∈ regionOfAttractionEq a b σ`. -/
theorem zero_mem_regionOfAttractionEq {a b σ : ℝ} (ha : 0 < a) (hb : 0 < b) (hσ : σ < 0) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ regionOfAttractionEq a b σ := by
  rw [mem_regionOfAttractionEq_iff, norm_zero, sq, mul_zero]
  exact sub_bistableGammaZero_pos ha hb hσ

/-- The outer limit cycle $\mathcal{C}_1$ is contained in `regionOfAttractionCycleOuter a b σ`. -/
theorem outerLimitCycle_subset_regionOfAttractionCycleOuter (a b σ : ℝ) :
    outerLimitCycle a b σ ⊆ regionOfAttractionCycleOuter a b σ := fun _ hz ↦ le_of_eq hz.symm

/-- When `b > 0` and `-a ^ 2 * b < σ`, $\mathcal{C}_1 \subseteq \mathcal{A}_\ell'$. -/
theorem outerLimitCycle_subset_regionOfAttractionCycleInner {a b σ : ℝ} (hb : 0 < b)
    (hσ : -a ^ 2 * b < σ) : outerLimitCycle a b σ ⊆ regionOfAttractionCycleInner a b σ := by
  have hγ : 0 < bistableGammaZero a b σ := bistableGammaZero_pos hb hσ
  intro z hz; rw [mem_outerLimitCycle_iff] at hz; rw [mem_regionOfAttractionCycleInner_iff, hz]
  exact ⟨by linarith, le_rfl⟩

/-- When `b > 0` and `-a ^ 2 * b < σ`, $\mathcal{C}_1 \subseteq \mathcal{A}_\ell$. -/
theorem outerLimitCycle_subset_regionOfAttractionCycle {a b σ : ℝ}
    (hb : 0 < b) (hσ : -a ^ 2 * b < σ) : outerLimitCycle a b σ ⊆ regionOfAttractionCycle a b σ := by
  rw [regionOfAttractionCycle_eq_union hb hσ]
  exact (outerLimitCycle_subset_regionOfAttractionCycleInner hb hσ).trans subset_union_left

/-- When `b > 0` and `-a ^ 2 * b < σ`, $\mathcal{A}_\ell' \cap \mathcal{A}_\ell'' = \mathcal{C}_1$.
-/
theorem regionOfAttractionCycleInner_inter_regionOfAttractionCycleOuter {a b σ : ℝ}
    (hb : 0 < b) (hσ : -a ^ 2 * b < σ) :
    regionOfAttractionCycleInner a b σ ∩ regionOfAttractionCycleOuter a b σ =
      outerLimitCycle a b σ := by
  have hγ : 0 < bistableGammaZero a b σ := bistableGammaZero_pos hb hσ
  ext z; simp only [mem_inter_iff, mem_regionOfAttractionCycleInner_iff,
    mem_regionOfAttractionCycleOuter_iff, mem_outerLimitCycle_iff]
  exact ⟨fun ⟨⟨_, hle⟩, hge⟩ ↦ le_antisymm hle hge,
    fun heq ↦ by rw [heq]; exact ⟨⟨by linarith, le_rfl⟩, le_rfl⟩⟩

/-! ## 2. Sign Characterization of `radialGain` Across the Radial Regimes -/

/-- When `b > 0`, `-a ^ 2 * b ≤ σ`, and `η < a - γ₀`, `radialGain a b σ η < 0`. -/
theorem radialGain_neg_of_lt_sub_bistableGammaZero {a b σ η : ℝ} (hb : 0 < b)
    (hσ : -a ^ 2 * b ≤ σ) (hη : η < a - bistableGammaZero a b σ) : radialGain a b σ η < 0 := by
  rw [radialGain_eq_mul_roots hb hσ]
  have hγ : 0 ≤ bistableGammaZero a b σ := bistableGammaZero_nonneg a b σ
  have h12 := mul_pos_of_neg_of_neg (sub_neg.mpr hη)
    (show η - (a + bistableGammaZero a b σ) < 0 by linarith)
  nlinarith

/-- When `b > 0`, `-a ^ 2 * b ≤ σ`, and `η ≤ a - γ₀`, `radialGain a b σ η ≤ 0`. -/
theorem radialGain_nonpos_of_le_sub_bistableGammaZero {a b σ η : ℝ} (hb : 0 < b)
    (hσ : -a ^ 2 * b ≤ σ) (hη : η ≤ a - bistableGammaZero a b σ) : radialGain a b σ η ≤ 0 :=
  hη.eq_or_lt.elim (fun h ↦ h ▸ (radialGain_sub_bistableGammaZero hb hσ).le)
    (fun hlt ↦ (radialGain_neg_of_lt_sub_bistableGammaZero hb hσ hlt).le)

/-- When `b > 0`, `-a ^ 2 * b ≤ σ`, and `a - γ₀ < η < a + γ₀`, `0 < radialGain a b σ η`. -/
theorem radialGain_pos_of_mem_Ioo_bistableGammaZero {a b σ η : ℝ} (hb : 0 < b)
    (hσ : -a ^ 2 * b ≤ σ) (hη₁ : a - bistableGammaZero a b σ < η)
    (hη₂ : η < a + bistableGammaZero a b σ) : 0 < radialGain a b σ η := by
  rw [radialGain_eq_mul_roots hb hσ]
  have h1 := sub_pos.mpr hη₁; have h2 := sub_pos.mpr hη₂
  have hprod : -b * (η - (a - bistableGammaZero a b σ)) * (η - (a + bistableGammaZero a b σ)) =
      b * (η - (a - bistableGammaZero a b σ)) * ((a + bistableGammaZero a b σ) - η) := by ring
  rw [hprod]; positivity

/-- When `b > 0`, `-a ^ 2 * b ≤ σ`, and `a - γ₀ ≤ η ≤ a + γ₀`, `0 ≤ radialGain a b σ η`. -/
theorem radialGain_nonneg_of_mem_Icc_bistableGammaZero {a b σ η : ℝ} (hb : 0 < b)
    (hσ : -a ^ 2 * b ≤ σ) (hη₁ : a - bistableGammaZero a b σ ≤ η)
    (hη₂ : η ≤ a + bistableGammaZero a b σ) : 0 ≤ radialGain a b σ η := by
  rw [radialGain_eq_mul_roots hb hσ]
  have h1 := sub_nonneg.mpr hη₁; have h2 := sub_nonneg.mpr hη₂
  have hprod : -b * (η - (a - bistableGammaZero a b σ)) * (η - (a + bistableGammaZero a b σ)) =
      b * (η - (a - bistableGammaZero a b σ)) * ((a + bistableGammaZero a b σ) - η) := by ring
  rw [hprod]; positivity

/-- When `b > 0`, `-a ^ 2 * b ≤ σ`, and `a + γ₀ < η`, `radialGain a b σ η < 0`. -/
theorem radialGain_neg_of_add_bistableGammaZero_lt {a b σ η : ℝ} (hb : 0 < b)
    (hσ : -a ^ 2 * b ≤ σ) (hη : a + bistableGammaZero a b σ < η) : radialGain a b σ η < 0 := by
  rw [radialGain_eq_mul_roots hb hσ]
  have hγ : 0 ≤ bistableGammaZero a b σ := bistableGammaZero_nonneg a b σ
  have h1 : 0 < η - (a - bistableGammaZero a b σ) := by linarith
  have h2 : 0 < η - (a + bistableGammaZero a b σ) := sub_pos.mpr hη
  have hprod : -b * (η - (a - bistableGammaZero a b σ)) * (η - (a + bistableGammaZero a b σ)) =
      -(b * (η - (a - bistableGammaZero a b σ)) * (η - (a + bistableGammaZero a b σ))) := by ring
  rw [hprod]; exact neg_neg_of_pos (by positivity)

/-- When `b > 0`, `-a ^ 2 * b ≤ σ`, and `a + γ₀ ≤ η`, `radialGain a b σ η ≤ 0`. -/
theorem radialGain_nonpos_of_add_bistableGammaZero_le {a b σ η : ℝ} (hb : 0 < b)
    (hσ : -a ^ 2 * b ≤ σ) (hη : a + bistableGammaZero a b σ ≤ η) : radialGain a b σ η ≤ 0 :=
  hη.eq_or_lt.elim (fun h ↦ by rw [← h, radialGain_add_bistableGammaZero hb hσ])
    (fun hlt ↦ (radialGain_neg_of_add_bistableGammaZero_lt hb hσ hlt).le)

/-! ## 3. Lyapunov Function Candidates and Their Time Derivatives -/

/-- The quadratic Lyapunov function $V_e(z) = \frac{1}{2}\|z\|^2$. -/
noncomputable def lyapunovEq (z : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 / 2) * ‖z‖ ^ 2

/-- Defining equality for `lyapunovEq`. -/
theorem lyapunovEq_def (z : EuclideanSpace ℝ (Fin 2)) : lyapunovEq z = (1 / 2) * ‖z‖ ^ 2 := rfl

@[grind =]
theorem lyapunovEq_apply (z : EuclideanSpace ℝ (Fin 2)) : lyapunovEq z = (1 / 2) * ‖z‖ ^ 2 := rfl

@[simp]
theorem lyapunovEq_zero : lyapunovEq 0 = 0 := by simp [lyapunovEq]

@[simp]
theorem lyapunovEq_planarCol (x y : ℝ) : lyapunovEq (planarCol x y) = (1 / 2) * (x ^ 2 + y ^ 2) :=
  by rw [lyapunovEq_def, norm_planarCol_sq]

theorem lyapunovEq_nonneg (z : EuclideanSpace ℝ (Fin 2)) : 0 ≤ lyapunovEq z := by
  rw [lyapunovEq_def]; positivity

@[simp]
theorem lyapunovEq_eq_zero_iff {z : EuclideanSpace ℝ (Fin 2)} : lyapunovEq z = 0 ↔ z = 0 := by
  rw [lyapunovEq_def, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero]; norm_num

theorem lyapunovEq_pos_iff {z : EuclideanSpace ℝ (Fin 2)} : 0 < lyapunovEq z ↔ z ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (lyapunovEq_nonneg z), ne_comm, Ne, lyapunovEq_eq_zero_iff]

/-- Sublevel characterization $\mathcal{A}_e = \{z : V_e(z) < \frac{1}{2}(a - \gamma_0)\}$. -/
theorem regionOfAttractionEq_eq_lyapunovEq_sublevel (a b σ : ℝ) :
    regionOfAttractionEq a b σ = {z | lyapunovEq z < (1 / 2) * (a - bistableGammaZero a b σ)} := by
  ext z
  change ‖z‖ ^ 2 < a - bistableGammaZero a b σ ↔
    (1 / 2) * ‖z‖ ^ 2 < (1 / 2) * (a - bistableGammaZero a b σ)
  constructor <;> intro h <;> linarith

/-- The inner-annulus Lyapunov function $V_\ell'(z) = a + \gamma_0 - \|z\|^2$. -/
noncomputable def lyapunovCycleInner (a b σ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  a + bistableGammaZero a b σ - ‖z‖ ^ 2

/-- Defining equality for `lyapunovCycleInner`. -/
theorem lyapunovCycleInner_def (a b σ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    lyapunovCycleInner a b σ z = a + bistableGammaZero a b σ - ‖z‖ ^ 2 := rfl

@[grind =]
theorem lyapunovCycleInner_apply (a b σ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    lyapunovCycleInner a b σ z = a + bistableGammaZero a b σ - ‖z‖ ^ 2 := rfl

@[simp]
theorem lyapunovCycleInner_planarCol (a b σ x y : ℝ) :
    lyapunovCycleInner a b σ (planarCol x y) = a + bistableGammaZero a b σ - (x ^ 2 + y ^ 2) := by
  rw [lyapunovCycleInner_def, norm_planarCol_sq]

/-- On `regionOfAttractionCycleInner a b σ`, `0 ≤ lyapunovCycleInner a b σ z`. -/
theorem lyapunovCycleInner_nonneg_of_mem_regionOfAttractionCycleInner {a b σ : ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ regionOfAttractionCycleInner a b σ) :
    0 ≤ lyapunovCycleInner a b σ z := sub_nonneg.mpr hz.2

/-- `lyapunovCycleInner a b σ z = 0` iff `z ∈ outerLimitCycle a b σ`. -/
@[simp]
theorem lyapunovCycleInner_eq_zero_iff_mem_outerLimitCycle {a b σ : ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} :
    lyapunovCycleInner a b σ z = 0 ↔ z ∈ outerLimitCycle a b σ := by
  rw [lyapunovCycleInner_def, mem_outerLimitCycle_iff, sub_eq_zero, eq_comm]

/-- Sublevel characterization $\mathcal{A}_\ell' = \{z : 0 \le V_\ell'(z) < 2\gamma_0\}$. -/
theorem regionOfAttractionCycleInner_eq_lyapunovCycleInner_Ico (a b σ : ℝ) :
    regionOfAttractionCycleInner a b σ =
      {z | 0 ≤ lyapunovCycleInner a b σ z ∧
        lyapunovCycleInner a b σ z < 2 * bistableGammaZero a b σ} := by
  ext z
  change (a - bistableGammaZero a b σ < ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ a + bistableGammaZero a b σ) ↔
    (0 ≤ a + bistableGammaZero a b σ - ‖z‖ ^ 2 ∧
      a + bistableGammaZero a b σ - ‖z‖ ^ 2 < 2 * bistableGammaZero a b σ)
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- The outer-region Lyapunov function $V_\ell''(z) = \|z\|^2 - a - \gamma_0$. -/
noncomputable def lyapunovCycleOuter (a b σ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖z‖ ^ 2 - a - bistableGammaZero a b σ

/-- Defining equality for `lyapunovCycleOuter`. -/
theorem lyapunovCycleOuter_def (a b σ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    lyapunovCycleOuter a b σ z = ‖z‖ ^ 2 - a - bistableGammaZero a b σ := rfl

@[grind =]
theorem lyapunovCycleOuter_apply (a b σ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    lyapunovCycleOuter a b σ z = ‖z‖ ^ 2 - a - bistableGammaZero a b σ := rfl

@[simp]
theorem lyapunovCycleOuter_planarCol (a b σ x y : ℝ) :
    lyapunovCycleOuter a b σ (planarCol x y) = (x ^ 2 + y ^ 2) - a - bistableGammaZero a b σ := by
  rw [lyapunovCycleOuter_def, norm_planarCol_sq]

/-- `lyapunovCycleOuter` is the negation of `lyapunovCycleInner`. -/
theorem lyapunovCycleOuter_eq_neg_lyapunovCycleInner (a b σ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    lyapunovCycleOuter a b σ z = -lyapunovCycleInner a b σ z := by
  rw [lyapunovCycleOuter_def, lyapunovCycleInner_def]; ring

/-- On `regionOfAttractionCycleOuter a b σ`, `0 ≤ lyapunovCycleOuter a b σ z`. -/
theorem lyapunovCycleOuter_nonneg_of_mem_regionOfAttractionCycleOuter {a b σ : ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ regionOfAttractionCycleOuter a b σ) :
    0 ≤ lyapunovCycleOuter a b σ z := by
  rw [lyapunovCycleOuter_def]; rw [mem_regionOfAttractionCycleOuter_iff] at hz; linarith

/-- `lyapunovCycleOuter a b σ z = 0` iff `z ∈ outerLimitCycle a b σ`. -/
@[simp]
theorem lyapunovCycleOuter_eq_zero_iff_mem_outerLimitCycle {a b σ : ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} :
    lyapunovCycleOuter a b σ z = 0 ↔ z ∈ outerLimitCycle a b σ := by
  rw [lyapunovCycleOuter_def, mem_outerLimitCycle_iff]; constructor <;> intro h <;> linarith

/-- Sublevel characterization $\mathcal{A}_\ell'' = \{z : V_\ell''(z) \ge 0\}$. -/
theorem regionOfAttractionCycleOuter_eq_lyapunovCycleOuter_Ici (a b σ : ℝ) :
    regionOfAttractionCycleOuter a b σ = {z | 0 ≤ lyapunovCycleOuter a b σ z} := by
  ext z
  change a + bistableGammaZero a b σ ≤ ‖z‖ ^ 2 ↔ 0 ≤ ‖z‖ ^ 2 - a - bistableGammaZero a b σ
  constructor <;> intro h <;> linarith

/-- Time derivative of `lyapunovEq` (`HasDerivAt`): $\dot{V}_e = \|z\|^2 f(\|z\|^2)$. -/
theorem hasDerivAt_lyapunovEq_of_bistable_ode {ω a b σ : ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hz : HasDerivAt z (bistableVectorField ω a b σ (z t)) t) :
    HasDerivAt (fun s ↦ lyapunovEq (z s)) (‖z t‖ ^ 2 * radialGain a b σ (‖z t‖ ^ 2)) t :=
  ((hasDerivAt_norm_sq_of_bistable_ode hz).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)

/-- Time derivative of `lyapunovEq` (`HasDerivWithinAt`). -/
theorem hasDerivWithinAt_lyapunovEq_of_bistable_ode {ω a b σ : ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z (bistableVectorField ω a b σ (z t)) s t) :
    HasDerivWithinAt (fun u ↦ lyapunovEq (z u)) (‖z t‖ ^ 2 * radialGain a b σ (‖z t‖ ^ 2)) s t :=
  ((hasDerivWithinAt_norm_sq_of_bistable_ode hz).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)

/-- Time derivative of `lyapunovCycleInner` (`HasDerivAt`):
$\dot{V}_\ell' = -2 \|z\|^2 f(\|z\|^2)$. -/
theorem hasDerivAt_lyapunovCycleInner_of_bistable_ode {ω a b σ : ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hz : HasDerivAt z (bistableVectorField ω a b σ (z t)) t) :
    HasDerivAt (fun s ↦ lyapunovCycleInner a b σ (z s))
      (-2 * ‖z t‖ ^ 2 * radialGain a b σ (‖z t‖ ^ 2)) t :=
  ((hasDerivAt_const t (a + bistableGammaZero a b σ)).sub
    (hasDerivAt_norm_sq_of_bistable_ode hz)).congr_deriv (by ring)

/-- Time derivative of `lyapunovCycleInner` (`HasDerivWithinAt`). -/
theorem hasDerivWithinAt_lyapunovCycleInner_of_bistable_ode {ω a b σ : ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z (bistableVectorField ω a b σ (z t)) s t) :
    HasDerivWithinAt (fun u ↦ lyapunovCycleInner a b σ (z u))
      (-2 * ‖z t‖ ^ 2 * radialGain a b σ (‖z t‖ ^ 2)) s t :=
  ((hasDerivWithinAt_const t s (a + bistableGammaZero a b σ)).sub
    (hasDerivWithinAt_norm_sq_of_bistable_ode hz)).congr_deriv (by ring)

/-- Time derivative of `lyapunovCycleOuter` (`HasDerivAt`):
$\dot{V}_\ell'' = 2 \|z\|^2 f(\|z\|^2)$. -/
theorem hasDerivAt_lyapunovCycleOuter_of_bistable_ode {ω a b σ : ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hz : HasDerivAt z (bistableVectorField ω a b σ (z t)) t) :
    HasDerivAt (fun s ↦ lyapunovCycleOuter a b σ (z s))
      (2 * ‖z t‖ ^ 2 * radialGain a b σ (‖z t‖ ^ 2)) t := by
  have heq : (fun s ↦ lyapunovCycleOuter a b σ (z s)) =
      fun s ↦ ‖z s‖ ^ 2 - (a + bistableGammaZero a b σ) := by
    ext s; rw [lyapunovCycleOuter_def]; ring
  rw [heq]; exact (hasDerivAt_norm_sq_of_bistable_ode hz).sub_const (a + bistableGammaZero a b σ)

/-- Time derivative of `lyapunovCycleOuter` (`HasDerivWithinAt`). -/
theorem hasDerivWithinAt_lyapunovCycleOuter_of_bistable_ode {ω a b σ : ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z (bistableVectorField ω a b σ (z t)) s t) :
    HasDerivWithinAt (fun u ↦ lyapunovCycleOuter a b σ (z u))
      (2 * ‖z t‖ ^ 2 * radialGain a b σ (‖z t‖ ^ 2)) s t := by
  have heq : (fun u ↦ lyapunovCycleOuter a b σ (z u)) =
      fun u ↦ ‖z u‖ ^ 2 - (a + bistableGammaZero a b σ) := by
    ext u; rw [lyapunovCycleOuter_def]; ring
  rw [heq]
  exact (hasDerivWithinAt_norm_sq_of_bistable_ode hz).sub_const (a + bistableGammaZero a b σ)

/-- On `regionOfAttractionEq a b σ` (`b > 0`, `-a ^ 2 * b ≤ σ`), $\dot{V}_e(z) \le 0$. -/
theorem deriv_lyapunovEq_nonpos_of_mem_regionOfAttractionEq {a b σ : ℝ}
    (hb : 0 < b) (hσ : -a ^ 2 * b ≤ σ) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ regionOfAttractionEq a b σ) : ‖z‖ ^ 2 * radialGain a b σ (‖z‖ ^ 2) ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ‖z‖)
    (radialGain_neg_of_lt_sub_bistableGammaZero hb hσ hz).le

/-- On `regionOfAttractionEq a b σ` (`b > 0`, `-a ^ 2 * b ≤ σ`),
$\dot{V}_e(z) = 0 \iff z = 0$. -/
theorem deriv_lyapunovEq_eq_zero_iff_of_mem_regionOfAttractionEq {a b σ : ℝ}
    (hb : 0 < b) (hσ : -a ^ 2 * b ≤ σ) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ regionOfAttractionEq a b σ) : ‖z‖ ^ 2 * radialGain a b σ (‖z‖ ^ 2) = 0 ↔ z = 0 := by
  rw [mul_eq_zero, or_iff_left (radialGain_neg_of_lt_sub_bistableGammaZero hb hσ hz).ne,
    sq_eq_zero_iff, norm_eq_zero]

/-- On `regionOfAttractionCycleInner a b σ` (`b > 0`, `-a ^ 2 * b ≤ σ`),
$\dot{V}_\ell'(z) \le 0$. -/
theorem deriv_lyapunovCycleInner_nonpos_of_mem_regionOfAttractionCycleInner {a b σ : ℝ}
    (hb : 0 < b) (hσ : -a ^ 2 * b ≤ σ) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ regionOfAttractionCycleInner a b σ) :
    -2 * ‖z‖ ^ 2 * radialGain a b σ (‖z‖ ^ 2) ≤ 0 := by
  have hgain := radialGain_nonneg_of_mem_Icc_bistableGammaZero hb hσ hz.1.le hz.2
  have hnsq : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖; nlinarith

/-- On `regionOfAttractionCycleInner a b σ` (`a > 0`, `b > 0`, `-a ^ 2 * b ≤ σ < 0`),
$\dot{V}_\ell'(z) = 0 \iff z \in \mathcal{C}_1$. -/
theorem deriv_lyapunovCycleInner_eq_zero_iff_of_mem_regionOfAttractionCycleInner {a b σ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ₁ : -a ^ 2 * b ≤ σ) (hσ₂ : σ < 0)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ regionOfAttractionCycleInner a b σ) :
    -2 * ‖z‖ ^ 2 * radialGain a b σ (‖z‖ ^ 2) = 0 ↔ z ∈ outerLimitCycle a b σ := by
  have hnorm_pos : 0 < ‖z‖ ^ 2 := (sub_bistableGammaZero_pos ha hb hσ₂).trans hz.1
  have hne : -2 * ‖z‖ ^ 2 ≠ 0 := by linarith
  rw [mul_eq_zero, or_iff_right hne, radialGain_eq_zero_iff hb hσ₁, mem_outerLimitCycle_iff]
  exact or_iff_right hz.1.ne'

/-- On `regionOfAttractionCycleOuter a b σ` (`b > 0`, `-a ^ 2 * b ≤ σ`),
$\dot{V}_\ell''(z) \le 0$. -/
theorem deriv_lyapunovCycleOuter_nonpos_of_mem_regionOfAttractionCycleOuter {a b σ : ℝ}
    (hb : 0 < b) (hσ : -a ^ 2 * b ≤ σ) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ regionOfAttractionCycleOuter a b σ) :
    2 * ‖z‖ ^ 2 * radialGain a b σ (‖z‖ ^ 2) ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (radialGain_nonpos_of_add_bistableGammaZero_le hb hσ hz)

/-- On `regionOfAttractionCycleOuter a b σ` (`a > 0`, `b > 0`, `-a ^ 2 * b < σ`),
$\dot{V}_\ell''(z) = 0 \iff z \in \mathcal{C}_1$. -/
theorem deriv_lyapunovCycleOuter_eq_zero_iff_of_mem_regionOfAttractionCycleOuter {a b σ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ : -a ^ 2 * b < σ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ regionOfAttractionCycleOuter a b σ) :
    2 * ‖z‖ ^ 2 * radialGain a b σ (‖z‖ ^ 2) = 0 ↔ z ∈ outerLimitCycle a b σ := by
  have hγ : 0 < bistableGammaZero a b σ := bistableGammaZero_pos hb hσ
  have hnorm_pos : 0 < ‖z‖ ^ 2 := (add_bistableGammaZero_pos ha b σ).trans_le hz
  have hne : 2 * ‖z‖ ^ 2 ≠ 0 := by linarith
  have hgt : a - bistableGammaZero a b σ < ‖z‖ ^ 2 := by
    rw [mem_regionOfAttractionCycleOuter_iff] at hz; linarith
  rw [mul_eq_zero, or_iff_right hne, radialGain_eq_zero_iff hb hσ.le, mem_outerLimitCycle_iff]
  exact or_iff_right hgt.ne'

/-- On `regionOfAttractionCycle a b σ` (`a > 0`, `b > 0`, `-a ^ 2 * b < σ < 0`),
$\|z\|^2 f(\|z\|^2) = 0 \iff z \in \mathcal{C}_1$. -/
theorem deriv_lyapunov_eq_zero_iff_of_mem_regionOfAttractionCycle {a b σ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ₁ : -a ^ 2 * b < σ) (hσ₂ : σ < 0)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ regionOfAttractionCycle a b σ) :
    ‖z‖ ^ 2 * radialGain a b σ (‖z‖ ^ 2) = 0 ↔ z ∈ outerLimitCycle a b σ := by
  have hnorm_pos : 0 < ‖z‖ ^ 2 := (sub_bistableGammaZero_pos ha hb hσ₂).trans hz
  rw [mul_eq_zero, or_iff_right hnorm_pos.ne', radialGain_eq_zero_iff hb hσ₁.le,
    mem_outerLimitCycle_iff]
  exact or_iff_right hz.ne'

end Papers.arxiv_2404_03409
