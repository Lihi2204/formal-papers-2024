module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. F. Lozano, I. Ledoino, B. J. Plohr, D.
   Marchesin, "Structure of undercompressive shock waves in three-phase flow in porous media",
   arXiv:2412.04439, https://arxiv.org/abs/2412.04439. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2412_04439.InvariantProfiles

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.IntermediateValue

/-!
# Viscosity Regions, Inflection Point, and Fast Double Contact along Invariant Lines

Formalizes the viscosity-parameter classification and invariant-line inflection/double-contact
analysis of Section 4.3 of `arXiv:2412.04439` (*Structure of undercompressive shock waves in
three-phase flow in porous media* by L. F. Lozano, I. Ledoino, B. J. Plohr, and D. Marchesin):

1. **Umbilic triangle and viscosity-ratio classification**: `omegaUmbilic` (`def:traingleI`),
   `omegaUmbilicInterior`, type-II regions `regionIIO`, `regionIIW`, `regionIIG`, the
   classification trichotomy `umbilic_type_trichotomy` (`Thm:MatostypeI/II`), and the viscosity
   ratio equivalences `cor_nuUmbilic` (`cor:NuUmbilic`, including the sharp closed-triangle vs.
   interior distinction at border type `I/II`).
2. **Inflection point along an invariant line**: `inflectionPoly`, `hasDerivAt_lambdaB`
   (`\eqref{eq:derivatelambdab}`), unique inflection root `sInflection` (`rem:inflection`),
   unimodal monotonicity of `λ_b` on `[0, s_I]` and `[s_I, 1]`, ordering comparisons
   `sInflection_le_half_iff` / `half_lt_sInflection_iff` (`\eqref{eq:InflectionS1}`,
   `\eqref{eq:InflectionS2}`), and `sFastDoubleLeft_lt_sInflection` (`rem:compsISy2`).
3. **Fast double contact locus**: `fastDoubleContact_exists_iff` and
   `fastDoubleContact_pair_unique` (`lemm:DoubleContact`, showing existence iff `1 < ν_Γ ≤ 8`
   with unique pair `{sFastDoubleLeft ν_Γ, sFastDoubleRight ν_Γ}`) and `rem_umY2`
   (`1/2 < s_U ≤ 8/9`).

## Main declarations

* `omegaUmbilic`, `omegaUmbilicInterior`, `regionIIO`, `regionIIW`, `regionIIG`,
  `mem_omegaUmbilic_iff`, `omegaUmbilicInterior_eq_interior`, `umbilic_type_trichotomy`,
  `cor_nuUmbilic`.
* `inflectionPoly`, `hasDerivAt_lambdaB`, `existsUnique_inflectionRoot`, `sInflection`,
  `strictMonoOn_lambdaB_Icc_inflection`, `strictAntiOn_lambdaB_Icc_inflection`,
  `sInflection_le_half_iff`, `sInflection_lt_half_iff`, `half_lt_sInflection_iff`,
  `sFastDoubleLeft_lt_sInflection`.
* `fastDoubleContact_pair_unique`, `fastDoubleContact_exists_iff`, `rem_umY2`.

## Source correspondence

* `main.tex` Section 4.3 (`def:traingleI`, `Thm:MatostypeI/II`,
  `cor:NuUmbilic`, `rem:inflection`, `\eqref{eq:InflectionS}`–`\eqref{eq:InflectionS2}`,
  `lemm:DoubleContact`, `rem:UmY2`, `rem:compsISy2`) and Section 5 (`\eqref{eq:derivatelambdab}`).

## Formalization Notes

* In `main.tex` line 705 (`cor:NuUmbilic` item 4), `\mathcal{U} \in \Omega_\mathcal{U}` uses
  the closed triangle $\Omega_\mathcal{U}$ from `def:traingleI`, where boundary points satisfy
  $\nu_O, \nu_G, \nu_W \ge 1$ with equality on an edge (e.g., $\mu = (1, 2, 1)$ gives
  $\nu_O = 1$). Strict inequalities $\nu_O, \nu_G, \nu_W > 1$ hold iff $\mathcal{U}$ lies in
  the interior `omegaUmbilicInterior` (`Thm:MatostypeI/II` item 1). Both sharp equivalences are
  proved in `cor_nuUmbilic`.
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped Matrix

namespace Papers.arxiv_2412_04439

/-! ### 1. Umbilic Triangle and Viscosity-Ratio Regions (`Thm:MatostypeI/II`, `cor:NuUmbilic`) -/

section UmbilicRegions

/-- The central triangle `Ω_U = convexHull ℝ {(0, 1/2), (1/2, 0), (1/2, 1/2)}` (`def:traingleI`). -/
def omegaUmbilic : Set (Fin 2 → ℝ) :=
  convexHull ℝ ({![0, 1 / 2], ![1 / 2, 0], ![1 / 2, 1 / 2]} : Set (Fin 2 → ℝ))

lemma omegaUmbilic_def :
    omegaUmbilic =
      convexHull ℝ ({![0, 1 / 2], ![1 / 2, 0], ![1 / 2, 1 / 2]} : Set (Fin 2 → ℝ)) := (rfl)

/-- Linear inequality characterization of `omegaUmbilic`. -/
@[simp] theorem mem_omegaUmbilic_iff {U : Fin 2 → ℝ} :
    U ∈ omegaUmbilic ↔ U 0 ≤ 1 / 2 ∧ U 1 ≤ 1 / 2 ∧ 1 / 2 ≤ U 0 + U 1 := by
  let S : Set (Fin 2 → ℝ) := {U | U 0 ≤ 1 / 2 ∧ U 1 ≤ 1 / 2 ∧ 1 / 2 ≤ U 0 + U 1}
  constructor
  · intro hU
    have hcvx : Convex ℝ S := by
      intro x hx y hy a b ha hb hab
      change (a • x + b • y) 0 ≤ 1 / 2 ∧ (a • x + b • y) 1 ≤ 1 / 2 ∧
        1 / 2 ≤ (a • x + b • y) 0 + (a • x + b • y) 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine ⟨?_, ?_, ?_⟩
      · nlinarith [hx.1, hy.1]
      · nlinarith [hx.2.1, hy.2.1]
      · nlinarith [hx.2.2, hy.2.2]
    have hsub : ({![0, 1 / 2], ![1 / 2, 0], ![1 / 2, 1 / 2]} : Set (Fin 2 → ℝ)) ⊆ S := by
      rintro v (rfl | rfl | rfl) <;> simp [S]
    exact convexHull_min hsub hcvx hU
  · rintro ⟨h0, h1, hsum⟩
    let w : Fin 3 → ℝ := ![1 - 2 * U 0, 1 - 2 * U 1, 2 * U 0 + 2 * U 1 - 1]
    let z : Fin 3 → Fin 2 → ℝ := ![![0, 1 / 2], ![1 / 2, 0], ![1 / 2, 1 / 2]]
    refine mem_convexHull_iff_exists_fintype.mpr ⟨Fin 3, inferInstance, w, z, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [w] <;> linarith
    · simp [Fin.sum_univ_three, w]; ring
    · intro i; fin_cases i <;> simp [z]
    · ext j; fin_cases j <;> simp [Fin.sum_univ_three, w, z] <;> ring

/-- `omegaUmbilic` is contained in the saturation triangle `Ω`. -/
theorem omegaUmbilic_subset_satTriangle : omegaUmbilic ⊆ satTriangle := by
  intro U hU
  rw [mem_omegaUmbilic_iff] at hU
  rw [mem_satTriangle_iff]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Open interior `int(Ω_U)` where the umbilic point has type `I`. -/
def omegaUmbilicInterior : Set (Fin 2 → ℝ) :=
  {U | U 0 < 1 / 2 ∧ U 1 < 1 / 2 ∧ 1 / 2 < U 0 + U 1}

lemma omegaUmbilicInterior_def :
    omegaUmbilicInterior = {U | U 0 < 1 / 2 ∧ U 1 < 1 / 2 ∧ 1 / 2 < U 0 + U 1} := (rfl)

@[simp] theorem mem_omegaUmbilicInterior_iff {U : Fin 2 → ℝ} :
    U ∈ omegaUmbilicInterior ↔ U 0 < 1 / 2 ∧ U 1 < 1 / 2 ∧ 1 / 2 < U 0 + U 1 := (Iff.rfl)

theorem isOpen_omegaUmbilicInterior : IsOpen omegaUmbilicInterior := by
  have h1 : IsOpen {U : Fin 2 → ℝ | U 0 < 1 / 2} :=
    isOpen_lt (continuous_apply 0) continuous_const
  have h2 : IsOpen {U : Fin 2 → ℝ | U 1 < 1 / 2} :=
    isOpen_lt (continuous_apply 1) continuous_const
  have h3 : IsOpen {U : Fin 2 → ℝ | 1 / 2 < U 0 + U 1} :=
    isOpen_lt continuous_const ((continuous_apply 0).add (continuous_apply 1))
  simpa only [omegaUmbilicInterior_def, Set.ofPred_and] using h1.inter (h2.inter h3)

theorem omegaUmbilicInterior_eq_interior : omegaUmbilicInterior = interior omegaUmbilic := by
  apply Subset.antisymm
  · refine interior_maximal (fun U hU ↦ ?_) isOpen_omegaUmbilicInterior
    exact mem_omegaUmbilic_iff.mpr ⟨hU.1.le, hU.2.1.le, hU.2.2.le⟩
  · intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior U hU
    have hmem : ∀ δ : ℝ, |δ| < ε → (fun i ↦ U i + δ) ∈ omegaUmbilic := fun δ hδ ↦
      interior_subset (hball (by
        rw [mem_ball, dist_pi_lt_iff hε]
        intro i; simpa [Real.dist_eq] using hδ))
    have h0 : U 0 + ε / 2 ≤ 1 / 2 :=
      (mem_omegaUmbilic_iff.mp (hmem (ε / 2) (by rw [abs_of_pos (half_pos hε)]; linarith))).1
    have h1 : U 1 + ε / 2 ≤ 1 / 2 :=
      (mem_omegaUmbilic_iff.mp (hmem (ε / 2) (by rw [abs_of_pos (half_pos hε)]; linarith))).2.1
    have hsum : 1 / 2 ≤ (U 0 - ε / 2) + (U 1 - ε / 2) :=
      (mem_omegaUmbilic_iff.mp (hmem (-(ε / 2))
        (by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith))).2.2
    exact mem_omegaUmbilicInterior_iff.mpr ⟨by linarith, by linarith, by linarith⟩

/-- Type-`II_O` region inside `Ω`: `1/2 < U_o`. -/
def regionIIO : Set (Fin 2 → ℝ) := {U ∈ satTriangle | 1 / 2 < U 1}
/-- Type-`II_W` region inside `Ω`: `1/2 < U_w`. -/
def regionIIW : Set (Fin 2 → ℝ) := {U ∈ satTriangle | 1 / 2 < U 0}
/-- Type-`II_G` region inside `Ω`: `U_w + U_o < 1/2` (equivalently `1/2 < U_g`). -/
def regionIIG : Set (Fin 2 → ℝ) := {U ∈ satTriangle | U 0 + U 1 < 1 / 2}

@[simp] theorem mem_regionIIO_iff {U : Fin 2 → ℝ} :
    U ∈ regionIIO ↔ U ∈ satTriangle ∧ 1 / 2 < U 1 := (Iff.rfl)
@[simp] theorem mem_regionIIW_iff {U : Fin 2 → ℝ} :
    U ∈ regionIIW ↔ U ∈ satTriangle ∧ 1 / 2 < U 0 := (Iff.rfl)
@[simp] theorem mem_regionIIG_iff {U : Fin 2 → ℝ} :
    U ∈ regionIIG ↔ U ∈ satTriangle ∧ U 0 + U 1 < 1 / 2 := (Iff.rfl)

/-- Trichotomy on `Ω` (`Thm:MatostypeI/II`): every state in `Ω` lies either inside `Ω_U`
(type `I`), in one of the three pairwise disjoint regions `II_O`, `II_W`, `II_G` (type `II`),
or on the boundary edges `∂Ω_U` (border type `I/II`). -/
theorem umbilic_type_trichotomy {U : Fin 2 → ℝ} (hU : U ∈ satTriangle) :
    (U ∈ omegaUmbilicInterior ∨ U ∈ regionIIO ∨ U ∈ regionIIW ∨ U ∈ regionIIG ∨
      U ∈ frontier omegaUmbilic) ∧
      Disjoint regionIIO regionIIW ∧ Disjoint regionIIO regionIIG ∧
      Disjoint regionIIW regionIIG ∧
      Disjoint omegaUmbilic (regionIIO ∪ regionIIW ∪ regionIIG) := by
  have hcl : IsClosed omegaUmbilic := by
    have heq : omegaUmbilic =
        {U : Fin 2 → ℝ | U 0 ≤ 1 / 2} ∩
          ({U : Fin 2 → ℝ | U 1 ≤ 1 / 2} ∩ {U : Fin 2 → ℝ | 1 / 2 ≤ U 0 + U 1}) := by
      ext x; simp [mem_omegaUmbilic_iff]
    rw [heq]
    exact (isClosed_le (continuous_apply 0) continuous_const).inter
      ((isClosed_le (continuous_apply 1) continuous_const).inter
        (isClosed_le continuous_const ((continuous_apply 0).add (continuous_apply 1))))
  have htri : U ∈ omegaUmbilicInterior ∨ U ∈ regionIIO ∨ U ∈ regionIIW ∨ U ∈ regionIIG ∨
      U ∈ frontier omegaUmbilic := by
    by_cases hI : U ∈ omegaUmbilicInterior
    · exact Or.inl hI
    · by_cases hO : 1 / 2 < U 1
      · exact Or.inr (Or.inl ⟨hU, hO⟩)
      · by_cases hW : 1 / 2 < U 0
        · exact Or.inr (Or.inr (Or.inl ⟨hU, hW⟩))
        · by_cases hG : U 0 + U 1 < 1 / 2
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hU, hG⟩)))
          · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
            rw [frontier, hcl.closure_eq, ← omegaUmbilicInterior_eq_interior]
            exact ⟨mem_omegaUmbilic_iff.mpr ⟨not_lt.mp hW, not_lt.mp hO, not_lt.mp hG⟩, hI⟩
  refine ⟨htri, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro x ⟨hx, hx1⟩ ⟨_, hx0⟩
    rw [mem_satTriangle_iff] at hx; linarith
  · rw [Set.disjoint_left]; rintro x ⟨hx, hx1⟩ ⟨_, hxsum⟩
    rw [mem_satTriangle_iff] at hx; linarith
  · rw [Set.disjoint_left]; rintro x ⟨hx, hx0⟩ ⟨_, hxsum⟩
    rw [mem_satTriangle_iff] at hx; linarith
  · rw [Set.disjoint_left]; rintro x hx (⟨⟨_, hx1⟩ | ⟨_, hx0⟩⟩ | ⟨_, hxsum⟩) <;>
      rw [mem_omegaUmbilic_iff] at hx <;> linarith

/-- Equivalence between umbilic-point location and viscosity ratios (`cor:NuUmbilic`),
distinguishing the sharp interior characterization `omegaUmbilicInterior` (`1 < ν`) from the
closed triangle `omegaUmbilic` (`1 ≤ ν`). -/
theorem cor_nuUmbilic {μw μo μg : ℝ} (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) :
    (umbilicPoint μw μo μg ∈ regionIIO ↔
      viscRatio μw μo μg .oil < 1 ∧ 1 < viscRatio μw μo μg .gas ∧
        1 < viscRatio μw μo μg .water) ∧
    (umbilicPoint μw μo μg ∈ regionIIW ↔
      viscRatio μw μo μg .water < 1 ∧ 1 < viscRatio μw μo μg .gas ∧
        1 < viscRatio μw μo μg .oil) ∧
    (umbilicPoint μw μo μg ∈ regionIIG ↔
      viscRatio μw μo μg .gas < 1 ∧ 1 < viscRatio μw μo μg .oil ∧
        1 < viscRatio μw μo μg .water) ∧
    (umbilicPoint μw μo μg ∈ omegaUmbilicInterior ↔
      1 < viscRatio μw μo μg .oil ∧ 1 < viscRatio μw μo μg .gas ∧
        1 < viscRatio μw μo μg .water) ∧
    (umbilicPoint μw μo μg ∈ omegaUmbilic ↔
      1 ≤ viscRatio μw μo μg .oil ∧ 1 ≤ viscRatio μw μo μg .gas ∧
        1 ≤ viscRatio μw μo μg .water) := by
  have hsum : 0 < μw + μo + μg := by linarith
  have hum : umbilicPoint μw μo μg ∈ satTriangle :=
    satTriangleInterior_subset (umbilicPoint_mem_satTriangleInterior hμw hμo hμg)
  have hO_lt : (1 / 2 : ℝ) < umbilicPoint μw μo μg 1 ↔ viscRatio μw μo μg .oil < 1 := by
    rw [umbilicPoint_one, viscRatio_apply, effVisc_oil, gammaVisc_oil,
      div_lt_one hμo, lt_div_iff₀ hsum]; constructor <;> intro h <;> linarith
  have hW_lt : (1 / 2 : ℝ) < umbilicPoint μw μo μg 0 ↔ viscRatio μw μo μg .water < 1 := by
    rw [umbilicPoint_zero, viscRatio_apply, effVisc_water, gammaVisc_water,
      div_lt_one hμw, lt_div_iff₀ hsum]; constructor <;> intro h <;> linarith
  have hG_lt : umbilicPoint μw μo μg 0 + umbilicPoint μw μo μg 1 < 1 / 2 ↔
      viscRatio μw μo μg .gas < 1 := by
    rw [umbilicPoint_zero, umbilicPoint_one, ← add_div, viscRatio_apply, effVisc_gas,
      gammaVisc_gas, div_lt_one hμg, div_lt_iff₀ hsum]; constructor <;> intro h <;> linarith
  have hO_gt : umbilicPoint μw μo μg 1 < 1 / 2 ↔ 1 < viscRatio μw μo μg .oil := by
    rw [umbilicPoint_one, viscRatio_apply, effVisc_oil, gammaVisc_oil,
      one_lt_div hμo, div_lt_iff₀ hsum]; constructor <;> intro h <;> linarith
  have hW_gt : umbilicPoint μw μo μg 0 < 1 / 2 ↔ 1 < viscRatio μw μo μg .water := by
    rw [umbilicPoint_zero, viscRatio_apply, effVisc_water, gammaVisc_water,
      one_lt_div hμw, div_lt_iff₀ hsum]; constructor <;> intro h <;> linarith
  have hG_gt : 1 / 2 < umbilicPoint μw μo μg 0 + umbilicPoint μw μo μg 1 ↔
      1 < viscRatio μw μo μg .gas := by
    rw [umbilicPoint_zero, umbilicPoint_one, ← add_div, viscRatio_apply, effVisc_gas,
      gammaVisc_gas, one_lt_div hμg, lt_div_iff₀ hsum]; constructor <;> intro h <;> linarith
  have hO_le : umbilicPoint μw μo μg 1 ≤ 1 / 2 ↔ 1 ≤ viscRatio μw μo μg .oil := by
    rw [umbilicPoint_one, viscRatio_apply, effVisc_oil, gammaVisc_oil,
      one_le_div hμo, div_le_iff₀ hsum]; constructor <;> intro h <;> linarith
  have hW_le : umbilicPoint μw μo μg 0 ≤ 1 / 2 ↔ 1 ≤ viscRatio μw μo μg .water := by
    rw [umbilicPoint_zero, viscRatio_apply, effVisc_water, gammaVisc_water,
      one_le_div hμw, div_le_iff₀ hsum]; constructor <;> intro h <;> linarith
  have hG_le : 1 / 2 ≤ umbilicPoint μw μo μg 0 + umbilicPoint μw μo μg 1 ↔
      1 ≤ viscRatio μw μo μg .gas := by
    rw [umbilicPoint_zero, umbilicPoint_one, ← add_div, viscRatio_apply, effVisc_gas,
      gammaVisc_gas, one_le_div hμg, le_div_iff₀ hsum]; constructor <;> intro h <;> linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [mem_regionIIO_iff, and_iff_right hum, hO_lt]
    refine ⟨fun h ↦ ⟨h, ?_, ?_⟩, fun h ↦ h.1⟩
    · rw [viscRatio_apply, effVisc_gas, gammaVisc_gas, one_lt_div hμg]
      rw [viscRatio_apply, effVisc_oil, gammaVisc_oil, div_lt_one hμo] at h; linarith
    · rw [viscRatio_apply, effVisc_water, gammaVisc_water, one_lt_div hμw]
      rw [viscRatio_apply, effVisc_oil, gammaVisc_oil, div_lt_one hμo] at h; linarith
  · simp only [mem_regionIIW_iff, and_iff_right hum, hW_lt]
    refine ⟨fun h ↦ ⟨h, ?_, ?_⟩, fun h ↦ h.1⟩
    · rw [viscRatio_apply, effVisc_gas, gammaVisc_gas, one_lt_div hμg]
      rw [viscRatio_apply, effVisc_water, gammaVisc_water, div_lt_one hμw] at h; linarith
    · rw [viscRatio_apply, effVisc_oil, gammaVisc_oil, one_lt_div hμo]
      rw [viscRatio_apply, effVisc_water, gammaVisc_water, div_lt_one hμw] at h; linarith
  · simp only [mem_regionIIG_iff, and_iff_right hum, hG_lt]
    refine ⟨fun h ↦ ⟨h, ?_, ?_⟩, fun h ↦ h.1⟩
    · rw [viscRatio_apply, effVisc_oil, gammaVisc_oil, one_lt_div hμo]
      rw [viscRatio_apply, effVisc_gas, gammaVisc_gas, div_lt_one hμg] at h; linarith
    · rw [viscRatio_apply, effVisc_water, gammaVisc_water, one_lt_div hμw]
      rw [viscRatio_apply, effVisc_gas, gammaVisc_gas, div_lt_one hμg] at h; linarith
  · simp only [mem_omegaUmbilicInterior_iff, hW_gt, hO_gt, hG_gt]
    exact ⟨fun ⟨hw, ho, hg⟩ ↦ ⟨ho, hg, hw⟩, fun ⟨ho, hg, hw⟩ ↦ ⟨hw, ho, hg⟩⟩
  · simp only [mem_omegaUmbilic_iff, hW_le, hO_le, hG_le]
    exact ⟨fun ⟨hw, ho, hg⟩ ↦ ⟨ho, hg, hw⟩, fun ⟨ho, hg, hw⟩ ↦ ⟨hw, ho, hg⟩⟩

end UmbilicRegions

/-! ### 2. Inflection Point and Unimodality of `λ_b` (`rem:inflection`) -/

section InflectionPoint

/-- Inflection cubic polynomial `P_{s_U}(s) = 2 s^3 - 3 s^2 + s_U` (`\eqref{eq:InflectionS}`). -/
def inflectionPoly (sU s : ℝ) : ℝ := 2 * s ^ 3 - 3 * s ^ 2 + sU

lemma inflectionPoly_def : inflectionPoly = fun sU s ↦ 2 * s ^ 3 - 3 * s ^ 2 + sU := (rfl)
@[simp] lemma inflectionPoly_apply (sU s : ℝ) : inflectionPoly sU s = 2 * s ^ 3 - 3 * s ^ 2 + sU :=
  (rfl)

private lemma reducedDenom_factor_sUmbilic {ν : ℝ} (hν : 0 < ν) (s : ℝ) :
    reducedDenom ν s = (ν + 1) * (s ^ 2 - 2 * sUmbilic ν * s + sUmbilic ν) := by
  have h1 : ν + 1 ≠ 0 := by linarith
  rw [reducedDenom_apply, sUmbilic_apply]; field_simp [h1]; ring

private lemma quad_sUmbilic_pos {ν : ℝ} (hν : 0 < ν) (s : ℝ) :
    0 < s ^ 2 - 2 * sUmbilic ν * s + sUmbilic ν := by
  have hD := reducedDenom_pos hν s
  rw [reducedDenom_factor_sUmbilic hν s] at hD
  exact pos_of_mul_pos_right hD (by linarith)

/-- Exact derivative formula `\eqref{eq:derivatelambdab}` for `λ_b(s)`. -/
theorem hasDerivAt_lambdaB {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) (s : ℝ) :
    let ν := viscRatio μw μo μg Γ
    HasDerivAt (lambdaB μw μo μg Γ)
      (2 * sUmbilic ν * inflectionPoly (sUmbilic ν) s /
        ((ν + 1) * (s ^ 2 - 2 * sUmbilic ν * s + sUmbilic ν) ^ 3)) s := by
  intro ν
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have h1 : ν + 1 ≠ 0 := by linarith
  have hD := (reducedDenom_pos hν s).ne'
  have hfun : lambdaB μw μo μg Γ = fun x ↦ 2 * ν * (x - x ^ 2) / (reducedDenom ν x) ^ 2 :=
    funext fun x ↦ by rw [lambdaB_eq_reduced hμw hμo hμg Γ x]; ring
  rw [hfun]
  have hnum : HasDerivAt (fun x : ℝ ↦ 2 * ν * (x - x ^ 2)) (2 * ν * (1 - 2 * s)) s := by
    have hsub : HasDerivAt (fun x : ℝ ↦ x - x ^ 2) (1 - 2 * s) s :=
      HasDerivAt.sub (hasDerivAt_id s) (by simpa using hasDerivAt_pow 2 s)
    exact hsub.const_mul (2 * ν)
  have h1s : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (-(2 * (1 - s))) s := by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s :=
      (HasDerivAt.sub (hasDerivAt_const s (1 : ℝ)) (hasDerivAt_id s)).congr_deriv (by ring)
    simpa [Function.comp_def] using (hasDerivAt_pow 2 (1 - s)).comp s hsub
  have hD' : HasDerivAt (reducedDenom ν) (2 * s - 2 * ν * (1 - s)) s := by
    have hsum : HasDerivAt (reducedDenom ν) (2 * s + ν * -(2 * (1 - s))) s := by
      rw [show reducedDenom ν = (fun x ↦ x ^ 2) + (fun x ↦ ν * (1 - x) ^ 2) from
        funext fun x ↦ reducedDenom_apply ν x]
      exact HasDerivAt.add (by simpa using hasDerivAt_pow 2 s) (h1s.const_mul ν)
    exact hsum.congr_deriv (by ring)
  have hD2 : HasDerivAt (fun x ↦ (reducedDenom ν x) ^ 2)
      (2 * reducedDenom ν s * (2 * s - 2 * ν * (1 - s))) s := by
    simpa [Function.comp_def] using (hasDerivAt_pow 2 (reducedDenom ν s)).comp s hD'
  refine (hnum.div hD2 (pow_ne_zero 2 hD)).congr_deriv ?_
  have h1' : 1 + ν ≠ 0 := by linarith
  have hQ := (quad_sUmbilic_pos hν s).ne'
  rw [reducedDenom_factor_sUmbilic hν s, inflectionPoly_apply, sUmbilic_apply]
  field_simp [h1, h1', hQ]; ring

/-- Continuity of `lambdaB` for positive viscosities. -/
theorem continuous_lambdaB {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) :
    Continuous (lambdaB μw μo μg Γ) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_lambdaB hμw hμo hμg Γ s).continuousAt

/-- Uniqueness of the inflection root `s_I ∈ [0, 1]` of `2 s^3 - 3 s^2 + s_U = 0` for
`s_U ∈ [0, 1]` (`rem:inflection`). -/
theorem existsUnique_inflectionRoot {sU : ℝ} (hsU : sU ∈ Icc (0 : ℝ) 1) :
    ∃! s ∈ Icc (0 : ℝ) 1, inflectionPoly sU s = 0 := by
  have hd : ∀ x : ℝ, HasDerivAt (inflectionPoly sU) (6 * x * (x - 1)) x := fun x ↦ by
    have h3 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 3) (2 * (3 * x ^ 2)) x := by
      simpa using (hasDerivAt_pow 3 x).const_mul 2
    have h2 : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2) (3 * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul 3
    have htot := HasDerivAt.add (HasDerivAt.sub h3 h2) (hasDerivAt_const x sU)
    rw [show inflectionPoly sU = fun t ↦ 2 * t ^ 3 - 3 * t ^ 2 + sU from
      funext fun t ↦ inflectionPoly_apply sU t]
    exact htot.congr_deriv (by ring)
  have hcont : Continuous (inflectionPoly sU) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt
  have hanti : StrictAntiOn (inflectionPoly sU) (Icc (0 : ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) hcont.continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    exact mul_neg_of_pos_of_neg (by linarith [hx.1]) (by linarith [hx.2])
  have h0 : inflectionPoly sU 0 = sU := by simp
  have h1 : inflectionPoly sU 1 = sU - 1 := by simp; ring
  have h0_mem : (0 : ℝ) ∈ Set.uIcc (inflectionPoly sU 1) (inflectionPoly sU 0) :=
    Set.mem_uIcc.mpr (Or.inl ⟨by linarith [hsU.2], by linarith [hsU.1]⟩)
  obtain ⟨r, hr, hreq⟩ := intermediate_value_uIcc hcont.continuousOn h0_mem
  rw [Set.uIcc_of_ge (zero_le_one' ℝ)] at hr
  refine ⟨r, ⟨hr, hreq⟩, fun y ⟨hy, hyeq⟩ ↦ ?_⟩
  rcases lt_trichotomy y r with hlt | heq | hgt
  · exact absurd (hanti hy hr hlt) (by rw [hyeq, hreq]; exact lt_irrefl _)
  · exact heq
  · exact absurd (hanti hr hy hgt) (by rw [hyeq, hreq]; exact lt_irrefl _)

/-- Inflection parameter `s_I ∈ (0, 1)` along an invariant line with viscosity ratio `ν > 0`
(`rem:inflection`), defaulting to `0` if `ν ≤ 0`. -/
def sInflection (ν : ℝ) : ℝ :=
  if hν : 0 < ν then
    (existsUnique_inflectionRoot (Ioo_subset_Icc_self (sUmbilic_mem_Ioo hν))).choose
  else 0

lemma sInflection_mem_Ioo {ν : ℝ} (hν : 0 < ν) : sInflection ν ∈ Ioo (0 : ℝ) 1 := by
  rw [sInflection, dite_eq_left hν]
  set hu := existsUnique_inflectionRoot (Ioo_subset_Icc_self (sUmbilic_mem_Ioo hν))
  have hmem : hu.choose ∈ Icc (0 : ℝ) 1 := hu.choose_spec.1.1
  have hroot : inflectionPoly (sUmbilic ν) hu.choose = 0 := hu.choose_spec.1.2
  have hU := sUmbilic_mem_Ioo hν
  refine ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩
  · intro h0; rw [← h0, inflectionPoly_apply] at hroot; linarith [hU.1]
  · intro h1; rw [h1, inflectionPoly_apply] at hroot; linarith [hU.2]

lemma inflectionPoly_sInflection {ν : ℝ} (hν : 0 < ν) :
    inflectionPoly (sUmbilic ν) (sInflection ν) = 0 := by
  rw [sInflection, dite_eq_left hν]
  exact (existsUnique_inflectionRoot (Ioo_subset_Icc_self (sUmbilic_mem_Ioo hν))).choose_spec.1.2

lemma sInflection_eq_of_inflectionPoly_eq_zero {ν s : ℝ} (hν : 0 < ν) (hs : s ∈ Icc (0 : ℝ) 1)
    (h0 : inflectionPoly (sUmbilic ν) s = 0) : s = sInflection ν := by
  rw [sInflection, dite_eq_left hν]
  exact (existsUnique_inflectionRoot (Ioo_subset_Icc_self (sUmbilic_mem_Ioo hν))).choose_spec.2
    s ⟨hs, h0⟩

private lemma strictAntiOn_inflectionPoly (sU : ℝ) :
    StrictAntiOn (inflectionPoly sU) (Icc (0 : ℝ) 1) := by
  have hd : ∀ x : ℝ, HasDerivAt (inflectionPoly sU) (6 * x * (x - 1)) x := fun x ↦ by
    have h3 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 3) (2 * (3 * x ^ 2)) x := by
      simpa using (hasDerivAt_pow 3 x).const_mul 2
    have h2 : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2) (3 * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul 3
    have htot := HasDerivAt.add (HasDerivAt.sub h3 h2) (hasDerivAt_const x sU)
    rw [show inflectionPoly sU = fun t ↦ 2 * t ^ 3 - 3 * t ^ 2 + sU from
      funext fun t ↦ inflectionPoly_apply sU t]
    exact htot.congr_deriv (by ring)
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    (continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx; rw [(hd x).deriv]
  exact mul_neg_of_pos_of_neg (by linarith [hx.1]) (by linarith [hx.2])

lemma inflectionPoly_pos_iff {ν s : ℝ} (hν : 0 < ν) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < inflectionPoly (sUmbilic ν) s ↔ s < sInflection ν := by
  have hanti := strictAntiOn_inflectionPoly (sUmbilic ν)
  have hI := Ioo_subset_Icc_self (sInflection_mem_Ioo hν)
  have hz := inflectionPoly_sInflection hν
  constructor
  · intro hp; by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
    · linarith
    · linarith [hanti hI hs hlt]
  · intro hlt; simpa only [hz] using hanti hs hI hlt

lemma inflectionPoly_neg_iff {ν s : ℝ} (hν : 0 < ν) (hs : s ∈ Icc (0 : ℝ) 1) :
    inflectionPoly (sUmbilic ν) s < 0 ↔ sInflection ν < s := by
  have hanti := strictAntiOn_inflectionPoly (sUmbilic ν)
  have hI := Ioo_subset_Icc_self (sInflection_mem_Ioo hν)
  have hz := inflectionPoly_sInflection hν
  constructor
  · intro hn; by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
    · linarith
    · linarith [hanti hs hI hlt]
  · intro hlt; simpa only [hz] using hanti hI hs hlt

/-- Along an invariant line, `λ_b(s)` is strictly increasing on `[0, s_I]`. -/
theorem strictMonoOn_lambdaB_Icc_inflection {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) :
    StrictMonoOn (lambdaB μw μo μg Γ) (Icc 0 (sInflection (viscRatio μw μo μg Γ))) := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have hI := sInflection_mem_Ioo hν
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (sInflection ν))
    (continuous_lambdaB hμw hμo hμg Γ).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_lambdaB hμw hμo hμg Γ x).deriv]
  have hP := (inflectionPoly_pos_iff hν ⟨hx.1.le, (hx.2.trans hI.2).le⟩).mpr hx.2
  have hU := (sUmbilic_mem_Ioo hν).1
  have hQ := quad_sUmbilic_pos hν x
  exact div_pos (mul_pos (by linarith) hP) (mul_pos (by linarith) (pow_pos hQ 3))

/-- Along an invariant line, `λ_b(s)` is strictly decreasing on `[s_I, 1]`. -/
theorem strictAntiOn_lambdaB_Icc_inflection {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) :
    StrictAntiOn (lambdaB μw μo μg Γ) (Icc (sInflection (viscRatio μw μo μg Γ)) 1) := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have hI := sInflection_mem_Ioo hν
  refine strictAntiOn_of_deriv_neg (convex_Icc (sInflection ν) 1)
    (continuous_lambdaB hμw hμo hμg Γ).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_lambdaB hμw hμo hμg Γ x).deriv]
  have hP := (inflectionPoly_neg_iff hν ⟨(hI.1.trans hx.1).le, hx.2.le⟩).mpr hx.1
  have hU := (sUmbilic_mem_Ioo hν).1
  have hQ := quad_sUmbilic_pos hν x
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) hP)
    (mul_pos (by linarith) (pow_pos hQ 3))

private lemma inflectionPoly_half (ν : ℝ) :
    inflectionPoly (sUmbilic ν) (1 / 2) = sUmbilic ν - 1 / 2 := by
  rw [inflectionPoly_apply]; ring

private lemma inflectionPoly_sUmbilic (ν : ℝ) :
    inflectionPoly (sUmbilic ν) (sUmbilic ν) =
      sUmbilic ν * (1 - 2 * sUmbilic ν) * (1 - sUmbilic ν) := by
  rw [inflectionPoly_apply]; ring

/-- Ordering `\eqref{eq:InflectionS1}` for `ν ≤ 1`: `s_U ≤ s_I ≤ 1/2`. -/
theorem sInflection_le_half_iff {ν : ℝ} (hν : 0 < ν) :
    ν ≤ 1 ↔ sUmbilic ν ≤ 1 / 2 ∧ sUmbilic ν ≤ sInflection ν ∧ sInflection ν ≤ 1 / 2 := by
  have hU := sUmbilic_mem_Ioo hν
  have hU12 : sUmbilic ν ≤ 1 / 2 ↔ ν ≤ 1 := by
    rw [sUmbilic_apply, div_le_iff₀ (by linarith)]; constructor <;> intro h <;> linarith
  refine ⟨fun hle ↦ ?_, fun h ↦ hU12.mp h.1⟩
  have hUle : sUmbilic ν ≤ 1 / 2 := hU12.mpr hle
  have hU_le : sUmbilic ν ≤ sInflection ν := by
    rw [← not_lt, ← inflectionPoly_neg_iff hν (Ioo_subset_Icc_self hU), inflectionPoly_sUmbilic]
    exact not_lt.mpr (mul_nonneg (mul_nonneg hU.1.le (by linarith)) (by linarith [hU.2]))
  have hI_le : sInflection ν ≤ 1 / 2 := by
    rw [← not_lt, ← inflectionPoly_pos_iff hν ⟨by norm_num, by norm_num⟩, inflectionPoly_half]
    linarith
  exact ⟨hUle, hU_le, hI_le⟩

/-- Strict ordering `\eqref{eq:InflectionS1}` for `ν < 1`: `s_U < s_I < 1/2`. -/
theorem sInflection_lt_half_iff {ν : ℝ} (hν : 0 < ν) :
    ν < 1 ↔ sUmbilic ν < sInflection ν ∧ sInflection ν < 1 / 2 := by
  have hU := sUmbilic_mem_Ioo hν
  have hU12 : sUmbilic ν < 1 / 2 ↔ ν < 1 := by
    rw [sUmbilic_apply, div_lt_iff₀ (by linarith)]; constructor <;> intro h <;> linarith
  refine ⟨fun hlt ↦ ?_, fun h ↦ hU12.mp (h.1.trans h.2)⟩
  have hUlt : sUmbilic ν < 1 / 2 := hU12.mpr hlt
  refine ⟨(inflectionPoly_pos_iff hν (Ioo_subset_Icc_self hU)).mp ?_,
    (inflectionPoly_neg_iff hν ⟨by norm_num, by norm_num⟩).mp ?_⟩
  · rw [inflectionPoly_sUmbilic]
    exact mul_pos (mul_pos hU.1 (by linarith)) (by linarith [hU.2])
  · rw [inflectionPoly_half]; linarith

/-- Ordering `\eqref{eq:InflectionS2}` for `1 < ν`: `1/2 < s_I < s_U`. -/
theorem half_lt_sInflection_iff {ν : ℝ} (hν : 0 < ν) :
    1 < ν ↔ 1 / 2 < sUmbilic ν ∧ 1 / 2 < sInflection ν ∧ sInflection ν < sUmbilic ν := by
  have hU := sUmbilic_mem_Ioo hν
  have hU12 : 1 / 2 < sUmbilic ν ↔ 1 < ν := by
    rw [sUmbilic_apply, lt_div_iff₀ (by linarith)]; constructor <;> intro h <;> linarith
  refine ⟨fun hgt ↦ ?_, fun h ↦ hU12.mp h.1⟩
  have hUlt : 1 / 2 < sUmbilic ν := hU12.mpr hgt
  refine ⟨hUlt, (inflectionPoly_pos_iff hν ⟨by norm_num, by norm_num⟩).mp ?_,
    (inflectionPoly_neg_iff hν (Ioo_subset_Icc_self hU)).mp ?_⟩
  · rw [inflectionPoly_half]; linarith
  · rw [inflectionPoly_sUmbilic]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hU.1 (by linarith)) (by linarith [hU.2])

/-- Ordering `s_{\mathcal{Y}^Γ} < s_I < s_U` for `1 < ν` (`rem:compsISy2`, `\eqref{eq:compsISy2}`).
-/
theorem sFastDoubleLeft_lt_sInflection {ν : ℝ} (h1 : 1 < ν) :
    sFastDoubleLeft ν < sInflection ν ∧ sInflection ν < sUmbilic ν := by
  have hν : 0 < ν := by linarith
  have hU := sUmbilic_mem_Ioo hν
  have hU12 : 1 / 2 < sUmbilic ν := (half_lt_sInflection_iff hν).mp h1 |>.1
  have hL0 : 0 < sFastDoubleLeft ν := by
    rw [sFastDoubleLeft_apply]
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith)))
  have hL_sq : 2 * sFastDoubleLeft ν ^ 2 = sUmbilic ν := by
    rw [sFastDoubleLeft_apply, mul_pow,
      Real.sq_sqrt (div_nonneg (by linarith) (by linarith)), sUmbilic_apply]
    field_simp [(by linarith : 1 + ν ≠ 0)]; ring
  have hL_lt_U : sFastDoubleLeft ν < sUmbilic ν := by
    have hsq : sFastDoubleLeft ν ^ 2 < sUmbilic ν ^ 2 := by
      rw [show sFastDoubleLeft ν ^ 2 = sUmbilic ν / 2 by linarith]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hU.1.le hsq
  have hL_gt_half : 1 / 2 < sFastDoubleLeft ν := by
    have hsq : (1 / 2 : ℝ) ^ 2 < sFastDoubleLeft ν ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 hL0.le hsq
  have hP : 0 < inflectionPoly (sUmbilic ν) (sFastDoubleLeft ν) := by
    rw [inflectionPoly_apply]
    have heq : 2 * sFastDoubleLeft ν ^ 3 - 3 * sFastDoubleLeft ν ^ 2 + sUmbilic ν =
        sUmbilic ν * (sFastDoubleLeft ν - 1 / 2) := by
      linear_combination (sFastDoubleLeft ν - 3 / 2) * hL_sq
    rw [heq]; exact mul_pos hU.1 (by linarith)
  exact ⟨(inflectionPoly_pos_iff hν ⟨hL0.le, (hL_lt_U.trans hU.2).le⟩).mp hP,
    ((half_lt_sInflection_iff hν).mp h1).2.2⟩

end InflectionPoint

/-! ### 3. Fast Double Contact along an Invariant Line (`lemm:DoubleContact`, `rem:UmY2`) -/

section FastDoubleContact

/-- Auxiliary MVT obstruction ruling out same-side fast double contact on `[0, s_U]`. -/
private lemma no_fastDouble_le_sUmbilic {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex)
    {s₁ s₂ σ : ℝ} (h0 : 0 ≤ s₁) (hlt : s₁ < s₂) (h2U : s₂ ≤ sUmbilic (viscRatio μw μo μg Γ))
    (hRH : MeasureTheory.SatisfiesRankineHugoniot (reducedFlux (viscRatio μw μo μg Γ)) σ s₁ s₂)
    (h1 : fastSpeed μw μo μg (invState μw μo μg Γ s₁) = σ)
    (h2 : fastSpeed μw μo μg (invState μw μo μg Γ s₂) = σ) : False := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have hU := sUmbilic_mem_Ioo hν
  rw [MeasureTheory.satisfiesRankineHugoniot_iff, smul_eq_mul] at hRH
  have hs1 : lambdaB μw μo μg Γ s₁ = σ := by
    rwa [(speeds_invState_of_le_sUmbilic hμw hμo hμg Γ (hlt.le.trans h2U)).2] at h1
  have hs2 : lambdaB μw μo μg Γ s₂ = σ := by
    rwa [(speeds_invState_of_le_sUmbilic hμw hμo hμg Γ h2U).2] at h2
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (reducedFlux ν) (lambdaB μw μo μg Γ) hlt
    (fun x _ ↦ (hasDerivAt_reducedFlux hμw hμo hμg Γ x).continuousAt.continuousWithinAt)
    (fun x _ ↦ hasDerivAt_reducedFlux hμw hμo hμg Γ x)
  have hcsig : lambdaB μw μo μg Γ c = σ := by
    rw [hce, hRH, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hlt.ne')]
  have hI := sInflection_mem_Ioo hν
  rcases le_or_gt s₂ (sInflection ν) with hleI | hgtI
  · have hmono := strictMonoOn_lambdaB_Icc_inflection hμw hμo hμg Γ
    have hneq := hmono ⟨h0, hlt.le.trans hleI⟩ ⟨h0.trans hc.1.le, hc.2.le.trans hleI⟩ hc.1
    linarith
  · rcases le_or_gt (sInflection ν) s₁ with hgeI | hltI
    · have hanti := strictAntiOn_lambdaB_Icc_inflection hμw hμo hμg Γ
      have hc1 : sInflection ν ≤ c := hgeI.trans hc.1.le
      have hneq := hanti ⟨hgeI, hlt.le.trans (h2U.trans hU.2.le)⟩
        ⟨hc1, hc.2.le.trans (h2U.trans hU.2.le)⟩ hc.1
      linarith
    · rcases le_or_gt c (sInflection ν) with hcI | hcI
      · have hmono := strictMonoOn_lambdaB_Icc_inflection hμw hμo hμg Γ
        have hneq := hmono ⟨h0, hltI.le⟩ ⟨h0.trans hc.1.le, hcI⟩ hc.1
        linarith
      · have hanti := strictAntiOn_lambdaB_Icc_inflection hμw hμo hμg Γ
        have hneq := hanti ⟨hcI.le, hc.2.le.trans (h2U.trans hU.2.le)⟩
          ⟨hgtI.le, h2U.trans hU.2.le⟩ hc.2
        linarith

/-- Auxiliary algebraic obstruction ruling out same-side fast double contact on `[s_U, 1]`
(`\eqref{eqDoubleC5}`–`\eqref{eqDoubleC7}`). -/
private lemma no_fastDouble_ge_sUmbilic {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex)
    {s₁ s₂ σ : ℝ} (hs1U : sUmbilic (viscRatio μw μo μg Γ) ≤ s₁) (hlt : s₁ < s₂)
    (hRH : MeasureTheory.SatisfiesRankineHugoniot (reducedFlux (viscRatio μw μo μg Γ)) σ s₁ s₂)
    (h1 : fastSpeed μw μo μg (invState μw μo μg Γ s₁) = σ)
    (h2 : fastSpeed μw μo μg (invState μw μo μg Γ s₂) = σ) : False := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have hD₁ := reducedDenom_pos hν s₁
  have hD₂ := reducedDenom_pos hν s₂
  have hs1 : lambdaA μw μo μg Γ s₁ = σ := by
    rwa [(speeds_invState_of_sUmbilic_le hμw hμo hμg Γ hs1U).2] at h1
  have hs2 : lambdaA μw μo μg Γ s₂ = σ := by
    rwa [(speeds_invState_of_sUmbilic_le hμw hμo hμg Γ (hs1U.trans hlt.le)).2] at h2
  have hid := (reducedRH_identity_iff hν hlt.ne).mp hRH
  rw [← hs1, lambdaA_eq_reduced hμw hμo hμg Γ s₁] at hid
  have hid2 := (reducedRH_identity_iff hν hlt.ne).mp hRH
  rw [← hs2, lambdaA_eq_reduced hμw hμo hμg Γ s₂] at hid2
  have hL1 : 2 * s₁ / reducedDenom ν s₁ / ν * reducedDenom ν s₁ * reducedDenom ν s₂ =
      2 * s₁ * reducedDenom ν s₂ / ν := by field_simp [hν.ne', hD₁.ne']
  have hL2 : 2 * s₂ / reducedDenom ν s₂ / ν * reducedDenom ν s₁ * reducedDenom ν s₂ =
      2 * s₂ * reducedDenom ν s₁ / ν := by field_simp [hν.ne', hD₂.ne']
  rw [hL1] at hid; rw [hL2] at hid2
  have heq : 2 * s₁ * reducedDenom ν s₂ = 2 * s₂ * reducedDenom ν s₁ := by
    linarith [(div_eq_iff hν.ne').mp hid, (div_eq_iff hν.ne').mp hid2]
  have hfac : 2 * (s₁ - s₂) * (s₁ * s₂ * (ν + 1) - ν) = 0 := by
    simp only [reducedDenom_apply] at heq; linarith
  rcases mul_eq_zero.mp hfac with h0 | hprod
  · exact hlt.ne (sub_eq_zero.mp (mul_eq_zero.mp h0 |>.resolve_left two_ne_zero))
  · have hq : s₁ * s₂ * (ν + 1) = ν := sub_eq_zero.mp hprod
    have hid' : 2 * s₁ * reducedDenom ν s₂ = (s₂ + s₁ - 2 * s₂ * s₁) * ν :=
      (div_eq_iff hν.ne').mp hid
    have hs1_pos : 0 < s₁ := (sUmbilic_mem_Ioo hν).1.trans_le hs1U
    have hs1_ne : s₁ * (ν + 1) ≠ 0 := mul_ne_zero hs1_pos.ne' (by linarith)
    have hs2_eq : s₂ = ν / (s₁ * (ν + 1)) := by
      rw [eq_div_iff hs1_ne]; linear_combination hq
    have hmul : (2 * s₁ * reducedDenom ν s₂ - (s₂ + s₁ - 2 * s₂ * s₁) * ν) * (ν + 1) = 0 := by
      rw [hid', sub_self, zero_mul]
    rw [hs2_eq, reducedDenom_apply] at hmul
    have hpoly : 2 * s₁ * (ν / (s₁ * (ν + 1))) ^ 2 * (ν + 1) +
        2 * s₁ * ν * (1 - ν / (s₁ * (ν + 1))) ^ 2 * (ν + 1) -
        (ν / (s₁ * (ν + 1)) + s₁ - 2 * (ν / (s₁ * (ν + 1))) * s₁) * ν * (ν + 1) = 0 := by
      linear_combination hmul
    have hcancel : s₁ ^ 2 + ν * (1 - s₁) ^ 2 = 0 := by
      have hsub : (s₁ ^ 2 + ν * (1 - s₁) ^ 2) * (ν * (ν + 1)) / (s₁ * (ν + 1)) = 0 := by
        have hstep : (s₁ ^ 2 + ν * (1 - s₁) ^ 2) * (ν * (ν + 1)) =
            (2 * s₁ * (ν / (s₁ * (ν + 1))) ^ 2 * (ν + 1) +
              2 * s₁ * ν * (1 - ν / (s₁ * (ν + 1))) ^ 2 * (ν + 1) -
              (ν / (s₁ * (ν + 1)) + s₁ - 2 * (ν / (s₁ * (ν + 1))) * s₁) * ν * (ν + 1)) *
              (s₁ * (ν + 1)) := by
          field_simp [hs1_pos.ne', (by linarith : ν + 1 ≠ 0)]; ring
        rw [hstep, hpoly, zero_mul, zero_div]
      rw [div_eq_zero_iff] at hsub
      rcases hsub with hm | hbot
      · exact (mul_eq_zero.mp hm).resolve_right (mul_ne_zero hν.ne' (by linarith))
      · exact absurd hbot hs1_ne
    rw [← reducedDenom_apply] at hcancel
    linarith

/-- Uniqueness of fast double contact pairs on `[0, 1]` along an invariant line: any two
distinct states `s₁, s₂ ∈ [0, 1]` in `(f, f)`-double contact coincide with
`{sFastDoubleLeft ν_Γ, sFastDoubleRight ν_Γ}` (`lemm:DoubleContact`, `rem:DoubleContact`). -/
theorem fastDoubleContact_pair_unique {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex)
    {s₁ s₂ σ : ℝ} (hs1 : s₁ ∈ Icc (0 : ℝ) 1) (hs2 : s₂ ∈ Icc (0 : ℝ) 1) (hne : s₁ ≠ s₂)
    (hRH : MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ
      (invState μw μo μg Γ s₁) (invState μw μo μg Γ s₂))
    (hf1 : fastSpeed μw μo μg (invState μw μo μg Γ s₁) = σ)
    (hf2 : σ = fastSpeed μw μo μg (invState μw μo μg Γ s₂)) :
    1 < viscRatio μw μo μg Γ ∧ viscRatio μw μo μg Γ ≤ 8 ∧
      ((s₁ = sFastDoubleLeft (viscRatio μw μo μg Γ) ∧
          s₂ = sFastDoubleRight (viscRatio μw μo μg Γ)) ∨
        (s₁ = sFastDoubleRight (viscRatio μw μo μg Γ) ∧
          s₂ = sFastDoubleLeft (viscRatio μw μo μg Γ))) := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have hU := sUmbilic_mem_Ioo hν
  have hRH1d := (satisfiesRankineHugoniot_invState_iff hμw hμo hμg Γ σ s₁ s₂).mp hRH
  have hmain : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a < b →
      MeasureTheory.SatisfiesRankineHugoniot (reducedFlux ν) σ a b →
      fastSpeed μw μo μg (invState μw μo μg Γ a) = σ →
      fastSpeed μw μo μg (invState μw μo μg Γ b) = σ →
      1 < ν ∧ ν ≤ 8 ∧ a = sFastDoubleLeft ν ∧ b = sFastDoubleRight ν := by
    intro a b ha hb hab hRHa hfa hfb
    by_cases hbU : b ≤ sUmbilic ν
    · exact False.elim (no_fastDouble_le_sUmbilic hμw hμo hμg Γ ha.1 hab hbU hRHa hfa hfb)
    · have hb_gt : sUmbilic ν < b := not_le.mp hbU
      by_cases haU : sUmbilic ν ≤ a
      · exact False.elim
          (no_fastDouble_ge_sUmbilic hμw hμo hμg Γ haU hab hRHa hfa hfb)
      · have ha_lt : a < sUmbilic ν := not_le.mp haU
        have ha_pos : 0 < a := by
          rcases eq_or_lt_of_le ha.1 with rfl | hpos
          · have hsig0 : σ = 0 := by
              rw [← hfa, (speeds_invState_of_le_sUmbilic hμw hμo hμg Γ ha_lt.le).2,
                lambdaB_eq_reduced hμw hμo hμg Γ 0]; simp
            rw [hsig0, MeasureTheory.satisfiesRankineHugoniot_iff, reducedFlux_zero,
              sub_zero, smul_eq_mul, zero_mul, reducedFlux_apply,
              div_eq_zero_iff, or_iff_left (reducedDenom_pos hν b).ne', sq_eq_zero_iff] at hRHa
            linarith [hU.1]
          · exact hpos
        have hfa' : lambdaB μw μo μg Γ a = σ := by
          rwa [(speeds_invState_of_le_sUmbilic hμw hμo hμg Γ ha_lt.le).2] at hfa
        have hfb' : lambdaA μw μo μg Γ b = σ := by
          rwa [(speeds_invState_of_sUmbilic_le hμw hμo hμg Γ hb_gt.le).2] at hfb
        have hRHA : MeasureTheory.SatisfiesRankineHugoniot (reducedFlux ν)
            (lambdaA μw μo μg Γ b) a b := by rwa [hfb']
        have hb_eq : b = doubleContactMap ν a :=
          (reducedRH_lambdaA_iff_eq_doubleContactMap hμw hμo hμg Γ hab.ne).mp hRHA
        have hdiff := lambdaA_doubleContactMap_sub_lambdaB hμw hμo hμg Γ a
        dsimp only at hdiff
        rw [← hb_eq, hfb', hfa', sub_self] at hdiff
        have hR : 0 < 4 * (ν + 1) * a ^ 2 - 4 * ν * a + ν := by
          have : 4 * (ν + 1) * a ^ 2 - 4 * ν * a + ν = ν * (2 * a - 1) ^ 2 + 4 * a ^ 2 := by ring
          rw [this]; linarith [show 0 < 4 * a ^ 2 by positivity,
            show 0 ≤ ν * (2 * a - 1) ^ 2 by positivity]
        have hden : (reducedDenom ν a) ^ 2 * (4 * (ν + 1) * a ^ 2 - 4 * ν * a + ν) ≠ 0 :=
          mul_ne_zero (pow_ne_zero 2 (reducedDenom_pos hν a).ne') hR.ne'
        have hnum : 2 * (a * (ν + 1) - ν) * (2 * a ^ 2 * (ν + 1) - ν) * a ^ 2 = 0 :=
          (div_eq_zero_iff.mp hdiff.symm).resolve_right hden
        have hU_ne : a * (ν + 1) - ν ≠ 0 := by
          rw [sUmbilic_apply, lt_div_iff₀ (by linarith)] at ha_lt; linarith
        have ha_sq : 2 * a ^ 2 * (ν + 1) - ν = 0 := by
          rcases mul_eq_zero.mp hnum with h12 | ha2
          · exact (mul_eq_zero.mp h12).resolve_left (mul_ne_zero two_ne_zero hU_ne)
          · exact absurd (sq_eq_zero_iff.mp ha2) ha_pos.ne'
        have ha_eq : a = sFastDoubleLeft ν := by
          have h1 : 0 < ν + 1 := by linarith
          have hsq : a ^ 2 = ((1 / 2) * Real.sqrt (2 * ν / (ν + 1))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) h1.le)]
            field_simp [h1.ne']; linarith
          rw [sFastDoubleLeft_apply]
          exact (sq_eq_sq₀ ha_pos.le (by positivity)).mp hsq
        have hb_eq' : b = sFastDoubleRight ν := by
          rw [hb_eq, ha_eq, doubleContactMap_sFastDoubleLeft hν]
        have h1_lt : 1 < ν := by
          rw [ha_eq, sFastDoubleLeft_apply, sUmbilic_apply] at ha_lt
          have hsq : ((1 / 2 : ℝ) * Real.sqrt (2 * ν / (ν + 1))) ^ 2 < (ν / (1 + ν)) ^ 2 :=
            pow_lt_pow_left₀ ha_lt (by positivity) (by norm_num)
          have hval : ((1 / 2 : ℝ) * Real.sqrt (2 * ν / (ν + 1))) ^ 2 = ν / (2 * (ν + 1)) := by
            rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]
            field_simp [(by linarith : ν + 1 ≠ 0)]
          rw [hval, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)] at hsq
          nlinarith
        have h_le8 : ν ≤ 8 := by
          have hb1 : sFastDoubleRight ν ≤ 1 := hb_eq' ▸ hb.2
          rw [sFastDoubleRight_apply, div_le_one (by linarith)] at hb1
          have hle_sq : Real.sqrt (2 * ν * (ν + 1)) ^ 2 ≤ (ν + 4) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
          rw [Real.sq_sqrt (by positivity)] at hle_sq
          nlinarith
        exact ⟨h1_lt, h_le8, ha_eq, hb_eq'⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨h1, h8, rfl, rfl⟩ := hmain s₁ s₂ hs1 hs2 hlt hRH1d hf1 hf2.symm
    exact ⟨h1, h8, Or.inl ⟨rfl, rfl⟩⟩
  · have hRHsym : MeasureTheory.SatisfiesRankineHugoniot (reducedFlux ν) σ s₂ s₁ := by
      rw [MeasureTheory.satisfiesRankineHugoniot_iff] at hRH1d ⊢; linear_combination -hRH1d
    obtain ⟨h1, h8, rfl, rfl⟩ := hmain s₂ s₁ hs2 hs1 hgt hRHsym hf2.symm hf1
    exact ⟨h1, h8, Or.inr ⟨rfl, rfl⟩⟩

/-- Existence of two distinct states of fast double contact along an invariant line iff
`1 < ν_Γ ≤ 8` (`lemm:DoubleContact`). -/
theorem fastDoubleContact_exists_iff {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) :
    (∃ s₁ ∈ Icc (0 : ℝ) 1, ∃ s₂ ∈ Icc (0 : ℝ) 1, s₁ ≠ s₂ ∧ ∃ σ : ℝ,
      MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ
        (invState μw μo μg Γ s₁) (invState μw μo μg Γ s₂) ∧
      fastSpeed μw μo μg (invState μw μo μg Γ s₁) = σ ∧
      σ = fastSpeed μw μo μg (invState μw μo μg Γ s₂)) ↔
    1 < viscRatio μw μo μg Γ ∧ viscRatio μw μo μg Γ ≤ 8 := by
  set ν := viscRatio μw μo μg Γ
  have hν : 0 < ν := viscRatio_pos hμw hμo hμg Γ
  have hU := sUmbilic_mem_Ioo hν
  constructor
  · rintro ⟨s₁, hs1, s₂, hs2, hne, σ, hRH, hf1, hf2⟩
    obtain ⟨h1, h8, _⟩ := fastDoubleContact_pair_unique hμw hμo hμg Γ hs1 hs2 hne hRH hf1 hf2
    exact ⟨h1, h8⟩
  · rintro ⟨h1, h8⟩
    obtain ⟨hL0, hLU, hUR, hR1⟩ := sFastDouble_bounds h1 h8
    have hLm : sFastDoubleLeft ν ∈ Icc (0 : ℝ) 1 := ⟨hL0.le, (hLU.trans hU.2).le⟩
    have hRm : sFastDoubleRight ν ∈ Icc (0 : ℝ) 1 := ⟨(hU.1.trans hUR).le, hR1⟩
    have hLf := (speeds_invState_of_le_sUmbilic hμw hμo hμg Γ hLU.le).2
    have hRf := (speeds_invState_of_sUmbilic_le hμw hμo hμg Γ hUR.le).2
    have hsp := lambdaB_sFastDoubleLeft_eq_lambdaA_sFastDoubleRight hμw hμo hμg Γ
    have hRH := (satisfiesRankineHugoniot_invState_iff hμw hμo hμg Γ _ _ _).mpr
      (reducedRH_sFastDoubleLeft_sFastDoubleRight hμw hμo hμg Γ)
    exact ⟨sFastDoubleLeft ν, hLm, sFastDoubleRight ν, hRm, (hLU.trans hUR).ne,
      lambdaB μw μo μg Γ (sFastDoubleLeft ν), hRH, hLf, by rw [hRf, hsp]⟩

/-- Umbilic-coordinate characterization `1/2 < effSat Γ (umbilicPoint) ≤ 8/9` of `1 < ν_Γ ≤ 8`
(`rem:UmY2`). -/
theorem rem_umY2 {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) :
    (1 < viscRatio μw μo μg Γ ∧ viscRatio μw μo μg Γ ≤ 8) ↔
      1 / 2 < effSat Γ (umbilicPoint μw μo μg) ∧
        effSat Γ (umbilicPoint μw μo μg) ≤ 8 / 9 := by
  have heff := (effVisc_pos hμw hμo hμg Γ).ne'
  rw [← invState_sUmbilic hμw hμo hμg Γ, effSat_invState heff, sUmbilic_apply]
  have h1 : 0 < 1 + viscRatio μw μo μg Γ := by linarith [viscRatio_pos hμw hμo hμg Γ]
  rw [lt_div_iff₀ h1, div_le_iff₀ h1]
  constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩

end FastDoubleContact

end Papers.arxiv_2412_04439
