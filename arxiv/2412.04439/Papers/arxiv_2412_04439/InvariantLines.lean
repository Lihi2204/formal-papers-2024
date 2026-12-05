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

public import Papers.arxiv_2412_04439.Defs

import Mathlib.Tactic.FieldSimp

/-!
# Invariant Lines and Reduced Buckley–Leverett Flow

Formalizes Section 4.1 of `arXiv:2412.04439` (*Structure of undercompressive shock waves in
three-phase flow in porous media* by L. F. Lozano, I. Ledoino, B. J. Plohr, and D. Marchesin):

1. **Invariant lines and effective coordinates**: parametrization `invState` of `[G, D]`, `[W, E]`,
   `[O, B]`, effective saturation `effSat`, effective viscosity `effVisc`, viscosity ratio
   `viscRatio`, and defining linear functional `invFunctional`.
2. **Reduced Buckley–Leverett flux and Rankine–Hugoniot identity**: exact reduction of
   `coreyFlux` along each invariant line to `reducedFlux`, equivalence of 2D and 1D
   Rankine–Hugoniot relations, and the algebraic shock identity `\eqref{identity0}`.

## Main declarations

* `InvariantVertex`, `invVertex`, `invOpposite`, `invState`, `effSat`, `effVisc`, `gammaVisc`,
  `viscRatio`, `invNormalVec`, `invFunctional`, `mem_stateSegment_invOpposite_iff`.
* `reducedDenom`, `reducedFlux`, `lineDenom`, `coreyFlux_invState`, `reducedFlux_sub_eq`,
  `satisfiesRankineHugoniot_invState_iff`, `reducedRH_of_identity`, `reducedRH_identity_iff`.

## Source correspondence

* `main.tex` Section 4.1 (`\eqref{surface1}`–`\eqref{identity0}`,
  `Remark \ref{re:paramS}`).

## Formalization Notes

* In `main.tex` eq. `\eqref{RankHugParameter}` (line 565), the scalar Rankine–Hugoniot relation is
  printed as $-\sigma(s_N - s_M) - f(s_N, \nu) - f(s_M, \nu) = 0$ with reversed signs on the flux
  terms; `\eqref{identity0}` corresponds to the standard balance $f(s_N, \nu) - f(s_M, \nu) =
  \sigma (s_N - s_M)$, formalized here via `MeasureTheory.SatisfiesRankineHugoniot`.
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped Matrix

namespace Papers.arxiv_2412_04439

/-! ### 1. Invariant Lines and Effective Coordinates -/

section InvariantCoordinates

/-- Vertex index `Γ ∈ {G, W, O}` identifying the invariant lines `[G, D]`, `[W, E]`, `[O, B]`
(`Remark \ref{re:paramS}`). -/
inductive InvariantVertex : Type | gas | water | oil deriving DecidableEq

/-- Starting vertex `Γ ∈ {G, W, O}` of the invariant line `[Γ, B]`. -/
def invVertex : InvariantVertex → Fin 2 → ℝ
  | .gas => vertexG | .water => vertexW | .oil => vertexO

@[simp] lemma invVertex_gas : invVertex .gas = vertexG := (rfl)
@[simp] lemma invVertex_water : invVertex .water = vertexW := (rfl)
@[simp] lemma invVertex_oil : invVertex .oil = vertexO := (rfl)

/-- Every invariant-line starting vertex belongs to the saturation triangle `Ω`. -/
theorem invVertex_mem_satTriangle (Γ : InvariantVertex) : invVertex Γ ∈ satTriangle := by
  cases Γ
  · exact vertexG_mem_satTriangle
  · exact vertexW_mem_satTriangle
  · exact vertexO_mem_satTriangle

/-- Opposite-edge endpoint `B ∈ {D, E, B}` of the invariant line `[Γ, B]`. -/
def invOpposite (μw μo μg : ℝ) : InvariantVertex → Fin 2 → ℝ
  | .gas => ![μw / (μw + μo), μo / (μw + μo)]
  | .water => ![0, μo / (μo + μg)]
  | .oil => ![μw / (μw + μg), 0]

@[simp] lemma invOpposite_gas (μw μo μg : ℝ) :
    invOpposite μw μo μg .gas = ![μw / (μw + μo), μo / (μw + μo)] := (rfl)
@[simp] lemma invOpposite_water (μw μo μg : ℝ) :
    invOpposite μw μo μg .water = ![0, μo / (μo + μg)] := (rfl)
@[simp] lemma invOpposite_oil (μw μo μg : ℝ) :
    invOpposite μw μo μg .oil = ![μw / (μw + μg), 0] := (rfl)

/-- For positive viscosities, each opposite-edge endpoint `D`, `E`, `B` lies in `Ω`. -/
theorem invOpposite_mem_satTriangle {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) :
    invOpposite μw μo μg Γ ∈ satTriangle := by
  rw [mem_satTriangle_iff]
  cases Γ <;> simp only [invOpposite_gas, invOpposite_water, invOpposite_oil,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, add_zero]
  · have hp : 0 < μw + μo := by linarith
    exact ⟨div_nonneg hμw.le hp.le, div_nonneg hμo.le hp.le,
      by rw [← add_div, div_self hp.ne']⟩
  · have hp : 0 < μo + μg := by linarith
    exact ⟨le_rfl, div_nonneg hμo.le hp.le, (div_le_one hp).mpr (by linarith)⟩
  · have hp : 0 < μw + μg := by linarith
    exact ⟨div_nonneg hμw.le hp.le, le_rfl, (div_le_one hp).mpr (by linarith)⟩

/-- Effective saturation parametrization `s ↦ (1 - s) • Γ + s • B` along `[Γ, B]`
(`\eqref{surface3}`, `\eqref{paramS2}`). -/
def invState (μw μo μg : ℝ) (Γ : InvariantVertex) (s : ℝ) : Fin 2 → ℝ :=
  (1 - s) • invVertex Γ + s • invOpposite μw μo μg Γ

lemma invState_def (μw μo μg : ℝ) (Γ : InvariantVertex) :
    invState μw μo μg Γ =
      fun s ↦ (1 - s) • invVertex Γ + s • invOpposite μw μo μg Γ := (rfl)
lemma invState_apply (μw μo μg : ℝ) (Γ : InvariantVertex) (s : ℝ) :
    invState μw μo μg Γ s =
      (1 - s) • invVertex Γ + s • invOpposite μw μo μg Γ := (rfl)

@[simp] lemma invState_zero (μw μo μg : ℝ) (Γ : InvariantVertex) :
    invState μw μo μg Γ 0 = invVertex Γ := by simp [invState_apply]
@[simp] lemma invState_one (μw μo μg : ℝ) (Γ : InvariantVertex) :
    invState μw μo μg Γ 1 = invOpposite μw μo μg Γ := by simp [invState_apply]
@[simp] lemma invState_gas_zero (μw μo μg s : ℝ) :
    invState μw μo μg .gas s 0 = s * (μw / (μw + μo)) := by simp [invState_apply]
@[simp] lemma invState_gas_one (μw μo μg s : ℝ) :
    invState μw μo μg .gas s 1 = s * (μo / (μw + μo)) := by simp [invState_apply]
@[simp] lemma invState_water_zero (μw μo μg s : ℝ) :
    invState μw μo μg .water s 0 = 1 - s := by simp [invState_apply]
@[simp] lemma invState_water_one (μw μo μg s : ℝ) :
    invState μw μo μg .water s 1 = s * (μo / (μo + μg)) := by simp [invState_apply]
@[simp] lemma invState_oil_zero (μw μo μg s : ℝ) :
    invState μw μo μg .oil s 0 = s * (μw / (μw + μg)) := by simp [invState_apply]
@[simp] lemma invState_oil_one (μw μo μg s : ℝ) :
    invState μw μo μg .oil s 1 = 1 - s := by simp [invState_apply]

lemma satGas_invState_gas {μw μo μg : ℝ} (hwo : μw + μo ≠ 0) (s : ℝ) :
    satGas (invState μw μo μg .gas s) = 1 - s := by
  simp only [satGas_apply, invState_gas_zero, invState_gas_one]; field_simp [hwo]; ring
lemma satGas_invState_water {μw μo μg : ℝ} (hog : μo + μg ≠ 0) (s : ℝ) :
    satGas (invState μw μo μg .water s) = s * (μg / (μo + μg)) := by
  simp only [satGas_apply, invState_water_zero, invState_water_one]; field_simp [hog]; ring
lemma satGas_invState_oil {μw μo μg : ℝ} (hwg : μw + μg ≠ 0) (s : ℝ) :
    satGas (invState μw μo μg .oil s) = s * (μg / (μw + μg)) := by
  simp only [satGas_apply, invState_oil_zero, invState_oil_one]; field_simp [hwg]; ring

lemma invState_sub (μw μo μg : ℝ) (Γ : InvariantVertex) (s₁ s₂ : ℝ) :
    invState μw μo μg Γ s₂ - invState μw μo μg Γ s₁ =
      (s₂ - s₁) • (invOpposite μw μo μg Γ - invVertex Γ) := by
  ext i; simp only [invState_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- For `s ∈ [0, 1]`, `invState ... Γ s` lies on the segment `[Γ, B]`. -/
theorem invState_mem_stateSegment (μw μo μg : ℝ) (Γ : InvariantVertex) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    invState μw μo μg Γ s ∈ stateSegment (invVertex Γ) (invOpposite μw μo μg Γ) :=
  mem_stateSegment_iff.mpr ⟨s, hs, rfl⟩

/-- For positive viscosities and `s ∈ [0, 1]`, `invState ... Γ s` belongs to `Ω`. -/
theorem invState_mem_satTriangle {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : invState μw μo μg Γ s ∈ satTriangle :=
  stateSegment_subset_satTriangle (invVertex_mem_satTriangle Γ)
    (invOpposite_mem_satTriangle hμw hμo hμg Γ) (invState_mem_stateSegment μw μo μg Γ hs)

/-- For positive viscosities and `s ∈ (0, 1)`, `invState ... Γ s` lies in `int(Ω)`. -/
theorem invState_mem_satTriangleInterior {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) : invState μw μo μg Γ s ∈ satTriangleInterior := by
  rw [mem_satTriangleInterior_iff]
  cases Γ
  · have hp : 0 < μw + μo := by linarith
    refine ⟨by rw [invState_gas_zero]; exact mul_pos hs.1 (div_pos hμw hp),
      by rw [invState_gas_one]; exact mul_pos hs.1 (div_pos hμo hp), ?_⟩
    simp only [invState_gas_zero, invState_gas_one]
    have : s * (μw / (μw + μo)) + s * (μo / (μw + μo)) = s := by field_simp [hp.ne']
    linarith [hs.2]
  · have hp : 0 < μo + μg := by linarith
    have hlt : μo / (μo + μg) < 1 := (div_lt_one hp).mpr (by linarith)
    refine ⟨by rw [invState_water_zero]; linarith [hs.2],
      by rw [invState_water_one]; exact mul_pos hs.1 (div_pos hμo hp), ?_⟩
    simp only [invState_water_zero, invState_water_one]; nlinarith [hs.1]
  · have hp : 0 < μw + μg := by linarith
    have hlt : μw / (μw + μg) < 1 := (div_lt_one hp).mpr (by linarith)
    refine ⟨by rw [invState_oil_zero]; exact mul_pos hs.1 (div_pos hμw hp),
      by rw [invState_oil_one]; linarith [hs.2], ?_⟩
    simp only [invState_oil_zero, invState_oil_one]; nlinarith [hs.1]

/-- Effective saturation `s = s_α + s_β = 1 - s_γ` for vertex `Γ` (`\eqref{paramS}`). -/
def effSat : InvariantVertex → (Fin 2 → ℝ) → ℝ
  | .gas, U => U 0 + U 1 | .water, U => 1 - U 0 | .oil, U => 1 - U 1

@[simp] lemma effSat_gas (U : Fin 2 → ℝ) : effSat .gas U = U 0 + U 1 := (rfl)
@[simp] lemma effSat_water (U : Fin 2 → ℝ) : effSat .water U = 1 - U 0 := (rfl)
@[simp] lemma effSat_oil (U : Fin 2 → ℝ) : effSat .oil U = 1 - U 1 := (rfl)

/-- Effective viscosity `μ_{αβ} = μ_α + μ_β` along `[Γ, B]` (`\eqref{paramS}`). -/
def effVisc (μw μo μg : ℝ) : InvariantVertex → ℝ
  | .gas => μw + μo | .water => μo + μg | .oil => μw + μg

@[simp] lemma effVisc_gas (μw μo μg : ℝ) : effVisc μw μo μg .gas = μw + μo := (rfl)
@[simp] lemma effVisc_water (μw μo μg : ℝ) : effVisc μw μo μg .water = μo + μg := (rfl)
@[simp] lemma effVisc_oil (μw μo μg : ℝ) : effVisc μw μo μg .oil = μw + μg := (rfl)

/-- Vertex-phase viscosity `μ_γ` along `[Γ, B]` (`\eqref{paramS}`). -/
def gammaVisc (μw μo μg : ℝ) : InvariantVertex → ℝ
  | .gas => μg | .water => μw | .oil => μo

@[simp] lemma gammaVisc_gas (μw μo μg : ℝ) : gammaVisc μw μo μg .gas = μg := (rfl)
@[simp] lemma gammaVisc_water (μw μo μg : ℝ) : gammaVisc μw μo μg .water = μw := (rfl)
@[simp] lemma gammaVisc_oil (μw μo μg : ℝ) : gammaVisc μw μo μg .oil = μo := (rfl)

/-- Effective viscosity ratio `ν_Γ = μ_{αβ} / μ_γ` (`\eqref{paramS}`). -/
def viscRatio (μw μo μg : ℝ) (Γ : InvariantVertex) : ℝ :=
  effVisc μw μo μg Γ / gammaVisc μw μo μg Γ

lemma viscRatio_def (μw μo μg : ℝ) (Γ : InvariantVertex) :
    viscRatio μw μo μg Γ = effVisc μw μo μg Γ / gammaVisc μw μo μg Γ := (rfl)
@[simp] lemma viscRatio_apply (μw μo μg : ℝ) (Γ : InvariantVertex) :
    viscRatio μw μo μg Γ = effVisc μw μo μg Γ / gammaVisc μw μo μg Γ := (rfl)

lemma effVisc_pos {μw μo μg : ℝ} (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg)
    (Γ : InvariantVertex) : 0 < effVisc μw μo μg Γ := by cases Γ <;> simp <;> linarith
lemma gammaVisc_pos {μw μo μg : ℝ} (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg)
    (Γ : InvariantVertex) : 0 < gammaVisc μw μo μg Γ := by cases Γ <;> simp [*]
lemma viscRatio_pos {μw μo μg : ℝ} (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg)
    (Γ : InvariantVertex) : 0 < viscRatio μw μo μg Γ :=
  div_pos (effVisc_pos hμw hμo hμg Γ) (gammaVisc_pos hμw hμo hμg Γ)

/-- `effSat Γ` is a left inverse to `invState μw μo μg Γ` whenever `μ_{αβ} ≠ 0`. -/
@[simp] theorem effSat_invState {μw μo μg : ℝ} {Γ : InvariantVertex}
    (heff : effVisc μw μo μg Γ ≠ 0) (s : ℝ) : effSat Γ (invState μw μo μg Γ s) = s := by
  cases Γ
  · simp only [effVisc_gas] at heff
    simp only [effSat_gas, invState_gas_zero, invState_gas_one]; field_simp [heff]
  · simp only [effSat_water, invState_water_zero]; ring
  · simp only [effSat_oil, invState_oil_one]; ring

/-- Continuity of the effective saturation map `effSat Γ`. -/
theorem continuous_effSat (Γ : InvariantVertex) : Continuous (effSat Γ) := by
  cases Γ
  · exact (continuous_apply 0).add (continuous_apply 1)
  · exact continuous_const.sub (continuous_apply 0)
  · exact continuous_const.sub (continuous_apply 1)

/-- For any state `U ∈ Ω`, its effective saturation lies in `[0, 1]`. -/
theorem effSat_mem_Icc_of_mem_satTriangle (Γ : InvariantVertex) {U : Fin 2 → ℝ}
    (hU : U ∈ satTriangle) : effSat Γ U ∈ Icc (0 : ℝ) 1 := by
  rw [mem_satTriangle_iff] at hU
  cases Γ <;> simp only [effSat_gas, effSat_water, effSat_oil, mem_Icc] <;>
    exact ⟨by linarith, by linarith⟩

/-- The parametrization `invState μw μo μg Γ` is injective when `μ_{αβ} ≠ 0`. -/
theorem invState_injective {μw μo μg : ℝ} {Γ : InvariantVertex}
    (heff : effVisc μw μo μg Γ ≠ 0) : Function.Injective (invState μw μo μg Γ) := fun _ _ h ↦ by
  simpa only [effSat_invState heff] using congrArg (effSat Γ) h

/-- The direction vector `B - Γ` of each invariant line is nonzero when `μ_{αβ} ≠ 0`. -/
theorem invOpposite_sub_invVertex_ne_zero {μw μo μg : ℝ} {Γ : InvariantVertex}
    (heff : effVisc μw μo μg Γ ≠ 0) : invOpposite μw μo μg Γ - invVertex Γ ≠ 0 := fun h ↦
  one_ne_zero (invState_injective heff (by
    rw [invState_one, invState_zero]; exact sub_eq_zero.mp h))

/-- Normal row vector `l_Γ` orthogonal to the invariant line `[Γ, B]`. -/
def invNormalVec (μw μo μg : ℝ) : InvariantVertex → Fin 2 → ℝ
  | .gas => ![μo, -μw] | .water => ![μo, μo + μg] | .oil => ![μw + μg, μw]

@[simp] lemma invNormalVec_gas (μw μo μg : ℝ) : invNormalVec μw μo μg .gas = ![μo, -μw] := (rfl)
@[simp] lemma invNormalVec_water (μw μo μg : ℝ) :
    invNormalVec μw μo μg .water = ![μo, μo + μg] := (rfl)
@[simp] lemma invNormalVec_oil (μw μo μg : ℝ) :
    invNormalVec μw μo μg .oil = ![μw + μg, μw] := (rfl)

/-- For positive viscosities, the normal vector `invNormalVec` is nonzero. -/
theorem invNormalVec_ne_zero {μw μo μg : ℝ} (hμw : 0 < μw) (hμo : 0 < μo)
    (Γ : InvariantVertex) : invNormalVec μw μo μg Γ ≠ 0 := by
  intro h; cases Γ
  · have := congrFun h 0; simp at this; linarith
  · have := congrFun h 0; simp at this; linarith
  · have := congrFun h 1; simp at this; linarith

/-- The normal vector `invNormalVec` is orthogonal to the direction `B - Γ`. -/
theorem invNormalVec_dotProduct_invOpposite_sub {μw μo μg : ℝ} {Γ : InvariantVertex}
    (heff : effVisc μw μo μg Γ ≠ 0) :
    invNormalVec μw μo μg Γ ⬝ᵥ (invOpposite μw μo μg Γ - invVertex Γ) = 0 := by
  cases Γ <;> simp only [effVisc_gas, effVisc_water, effVisc_oil] at heff <;>
    simp only [invNormalVec_gas, invNormalVec_water, invNormalVec_oil, invOpposite_gas,
      invOpposite_water, invOpposite_oil, invVertex_gas, invVertex_water, invVertex_oil,
      dotProduct, Fin.sum_univ_two, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      vertexG_zero, vertexG_one, vertexW_zero, vertexW_one, vertexO_zero, vertexO_one,
      sub_zero] <;> field_simp [heff] <;> ring

/-- Continuous linear functional vanishing on `U - invVertex Γ` iff `U` lies on the affine line
spanned by `invVertex Γ` and `invOpposite μw μo μg Γ`. -/
def invFunctional (μw μo μg : ℝ) (Γ : InvariantVertex) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (invNormalVec μw μo μg Γ 0) • ContinuousLinearMap.proj (0 : Fin 2) +
    (invNormalVec μw μo μg Γ 1) • ContinuousLinearMap.proj (1 : Fin 2)

lemma invFunctional_apply (μw μo μg : ℝ) (Γ : InvariantVertex) (V : Fin 2 → ℝ) :
    invFunctional μw μo μg Γ V = invNormalVec μw μo μg Γ ⬝ᵥ V := by
  simp [invFunctional, dotProduct, Fin.sum_univ_two]

@[simp] lemma invFunctional_gas (μw μo μg : ℝ) (V : Fin 2 → ℝ) :
    invFunctional μw μo μg .gas V = μo * V 0 - μw * V 1 := by
  simp [invFunctional_apply, dotProduct, Fin.sum_univ_two]; ring
@[simp] lemma invFunctional_water (μw μo μg : ℝ) (V : Fin 2 → ℝ) :
    invFunctional μw μo μg .water V = μo * V 0 + (μo + μg) * V 1 := by
  simp [invFunctional_apply, dotProduct, Fin.sum_univ_two]
@[simp] lemma invFunctional_oil (μw μo μg : ℝ) (V : Fin 2 → ℝ) :
    invFunctional μw μo μg .oil V = (μw + μg) * V 0 + μw * V 1 := by
  simp [invFunctional_apply, dotProduct, Fin.sum_univ_two]

/-- Every parametrized invariant-line state lies in the kernel of `invFunctional`. -/
@[simp] theorem invFunctional_invState_sub_invVertex {μw μo μg : ℝ} {Γ : InvariantVertex}
    (heff : effVisc μw μo μg Γ ≠ 0) (s : ℝ) :
    invFunctional μw μo μg Γ (invState μw μo μg Γ s - invVertex Γ) = 0 := by
  rw [← invState_zero μw μo μg Γ, invState_sub, sub_zero, map_smul, smul_eq_mul,
    invFunctional_apply, invNormalVec_dotProduct_invOpposite_sub heff, mul_zero]

/-- Any state `U` satisfying `invFunctional Γ (U - invVertex Γ) = 0` equals
`invState ... Γ (effSat Γ U)`. -/
theorem eq_invState_of_invFunctional_eq_zero {μw μo μg : ℝ} {Γ : InvariantVertex}
    (heff : effVisc μw μo μg Γ ≠ 0) {U : Fin 2 → ℝ}
    (h0 : invFunctional μw μo μg Γ (U - invVertex Γ) = 0) :
    U = invState μw μo μg Γ (effSat Γ U) := by
  ext i; cases Γ
  · simp only [effVisc_gas] at heff
    simp only [invFunctional_gas, Pi.sub_apply, invVertex_gas, vertexG_zero, vertexG_one,
      sub_zero] at h0
    fin_cases i <;>
      simp only [Fin.reduceFinMk, invState_gas_zero, invState_gas_one, effSat_gas] <;>
      field_simp [heff] <;> linarith
  · simp only [effVisc_water] at heff
    simp only [invFunctional_water, Pi.sub_apply, invVertex_water, vertexW_zero, vertexW_one,
      sub_zero] at h0
    fin_cases i
    · simp only [Fin.reduceFinMk, invState_water_zero, effSat_water]; ring
    · simp only [Fin.reduceFinMk, invState_water_one, effSat_water]; field_simp [heff]; linarith
  · simp only [effVisc_oil] at heff
    simp only [invFunctional_oil, Pi.sub_apply, invVertex_oil, vertexO_zero, vertexO_one,
      sub_zero] at h0
    fin_cases i
    · simp only [Fin.reduceFinMk, invState_oil_zero, effSat_oil]; field_simp [heff]; linarith
    · simp only [Fin.reduceFinMk, invState_oil_one, effSat_oil]; ring

/-- Characterization of the invariant line segment `[Γ, B]` inside `Ω` by `invFunctional`. -/
theorem mem_stateSegment_invOpposite_iff {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) {U : Fin 2 → ℝ} :
    (U ∈ satTriangle ∧ invFunctional μw μo μg Γ (U - invVertex Γ) = 0) ↔
      ∃ s ∈ Icc (0 : ℝ) 1, U = invState μw μo μg Γ s := by
  have heff := (effVisc_pos hμw hμo hμg Γ).ne'
  refine ⟨fun ⟨hU, h0⟩ ↦ ⟨effSat Γ U, effSat_mem_Icc_of_mem_satTriangle Γ hU,
      eq_invState_of_invFunctional_eq_zero heff h0⟩, ?_⟩
  rintro ⟨s, hs, rfl⟩
  exact ⟨invState_mem_satTriangle hμw hμo hμg Γ hs, invFunctional_invState_sub_invVertex heff s⟩

end InvariantCoordinates

/-! ### 2. Reduced Buckley–Leverett Flux and Rankine–Hugoniot Identity -/

section ReducedBuckleyLeverett

/-- Denominator `s^2 + ν (1 - s)^2` of the reduced Buckley–Leverett flux (`\eqref{surface7}`). -/
def reducedDenom (ν s : ℝ) : ℝ := s ^ 2 + ν * (1 - s) ^ 2

lemma reducedDenom_def : reducedDenom = fun ν s ↦ s ^ 2 + ν * (1 - s) ^ 2 := (rfl)
@[simp] lemma reducedDenom_apply (ν s : ℝ) : reducedDenom ν s = s ^ 2 + ν * (1 - s) ^ 2 := (rfl)

/-- For `ν > 0`, the reduced denominator `s^2 + ν (1 - s)^2` is strictly positive for all `s`. -/
theorem reducedDenom_pos {ν : ℝ} (hν : 0 < ν) (s : ℝ) : 0 < reducedDenom ν s := by
  rw [reducedDenom_apply]
  by_cases hs : s = 0
  · subst hs; simpa using hν
  · linarith [sq_pos_of_ne_zero hs, mul_nonneg hν.le (sq_nonneg (1 - s))]

lemma reducedDenom_zero (ν : ℝ) : reducedDenom ν 0 = ν := by simp [reducedDenom_apply]
lemma reducedDenom_one (ν : ℝ) : reducedDenom ν 1 = 1 := by simp [reducedDenom_apply]

/-- Reduced Buckley–Leverett scalar flux `f(s, ν) = s^2 / (s^2 + ν (1 - s)^2)`
(`\eqref{surface7}`). -/
def reducedFlux (ν s : ℝ) : ℝ := s ^ 2 / reducedDenom ν s

lemma reducedFlux_def : reducedFlux = fun ν s ↦ s ^ 2 / reducedDenom ν s := (rfl)
@[simp] lemma reducedFlux_apply (ν s : ℝ) : reducedFlux ν s = s ^ 2 / reducedDenom ν s := (rfl)
lemma reducedFlux_zero (ν : ℝ) : reducedFlux ν 0 = 0 := by simp [reducedFlux_apply]
lemma reducedFlux_one (ν : ℝ) : reducedFlux ν 1 = 1 := by simp [reducedFlux_apply]

/-- Total mobility `D(s) = s^2 / μ_{αβ} + (1 - s)^2 / μ_γ` along `[Γ, B]`
(`\eqref{eigenoverbif}`). -/
def lineDenom (μw μo μg : ℝ) (Γ : InvariantVertex) (s : ℝ) : ℝ :=
  s ^ 2 / effVisc μw μo μg Γ + (1 - s) ^ 2 / gammaVisc μw μo μg Γ

lemma lineDenom_def (μw μo μg : ℝ) (Γ : InvariantVertex) :
    lineDenom μw μo μg Γ =
      fun s ↦ s ^ 2 / effVisc μw μo μg Γ + (1 - s) ^ 2 / gammaVisc μw μo μg Γ := (rfl)
@[simp] lemma lineDenom_apply (μw μo μg : ℝ) (Γ : InvariantVertex) (s : ℝ) :
    lineDenom μw μo μg Γ s =
      s ^ 2 / effVisc μw μo μg Γ + (1 - s) ^ 2 / gammaVisc μw μo μg Γ := (rfl)

/-- Relation `D(s) = reducedDenom (viscRatio Γ) s / effVisc Γ`. -/
theorem lineDenom_eq_reducedDenom_div {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) (s : ℝ) :
    lineDenom μw μo μg Γ s =
      reducedDenom (viscRatio μw μo μg Γ) s / effVisc μw μo μg Γ := by
  have heff := (effVisc_pos hμw hμo hμg Γ).ne'
  have hgam := (gammaVisc_pos hμw hμo hμg Γ).ne'
  simp only [lineDenom_apply, reducedDenom_apply, viscRatio_apply]; field_simp [heff, hgam]

/-- Strict positivity of `lineDenom` for positive viscosities. -/
theorem lineDenom_pos {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) (s : ℝ) :
    0 < lineDenom μw μo μg Γ s := by
  rw [lineDenom_eq_reducedDenom_div hμw hμo hμg Γ s]
  exact div_pos (reducedDenom_pos (viscRatio_pos hμw hμo hμg Γ) s) (effVisc_pos hμw hμo hμg Γ)

/-- Along each invariant line, the total mobility equals `lineDenom`. -/
theorem totalMobility_invState {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) (s : ℝ) :
    totalMobility μw μo μg (invState μw μo μg Γ s) = lineDenom μw μo μg Γ s := by
  cases Γ
  · have hwo : μw + μo ≠ 0 := by linarith
    simp only [totalMobility_apply, invState_gas_zero, invState_gas_one, satGas_invState_gas hwo,
      lineDenom_apply, effVisc_gas, gammaVisc_gas]
    field_simp [hμw.ne', hμo.ne', hμg.ne', hwo]
  · have hog : μo + μg ≠ 0 := by linarith
    simp only [totalMobility_apply, invState_water_zero, invState_water_one,
      satGas_invState_water hog, lineDenom_apply, effVisc_water, gammaVisc_water]
    field_simp [hμw.ne', hμo.ne', hμg.ne', hog]; ring
  · have hwg : μw + μg ≠ 0 := by linarith
    simp only [totalMobility_apply, invState_oil_zero, invState_oil_one,
      satGas_invState_oil hwg, lineDenom_apply, effVisc_oil, gammaVisc_oil]
    field_simp [hμw.ne', hμo.ne', hμg.ne', hwg]; ring

/-- Reduction of the two-dimensional Corey flux along any invariant line to the scalar
Buckley–Leverett flux (`\eqref{surface6}`, `\eqref{surface7}`, `Remark \ref{re:paramS}`). -/
theorem coreyFlux_invState {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) (s : ℝ) :
    coreyFlux μw μo μg (invState μw μo μg Γ s) =
      invState μw μo μg Γ (reducedFlux (viscRatio μw μo μg Γ) s) := by
  have hD := (reducedDenom_pos (viscRatio_pos hμw hμo hμg Γ) s).ne'
  have hT := totalMobility_invState hμw hμo hμg Γ s
  rw [lineDenom_eq_reducedDenom_div hμw hμo hμg Γ s] at hT
  ext i; cases Γ
  · have hwo : μw + μo ≠ 0 := by linarith
    simp only [viscRatio_apply, effVisc_gas, gammaVisc_gas] at hD hT ⊢
    fin_cases i
    · simp only [Fin.reduceFinMk, coreyFlux_zero, coreyFracW_apply, hT, invState_gas_zero,
        reducedFlux_apply]; field_simp [hμw.ne', hμo.ne', hwo, hD]
    · simp only [Fin.reduceFinMk, coreyFlux_one, coreyFracO_apply, hT, invState_gas_one,
        reducedFlux_apply]; field_simp [hμw.ne', hμo.ne', hwo, hD]
  · have hog : μo + μg ≠ 0 := by linarith
    simp only [viscRatio_apply, effVisc_water, gammaVisc_water] at hD hT ⊢
    fin_cases i
    · simp only [Fin.reduceFinMk, coreyFlux_zero, coreyFracW_apply, hT, invState_water_zero,
        reducedFlux_apply]
      rw [div_div_eq_mul_div, eq_sub_iff_add_eq,
        show (1 - s) ^ 2 / μw * (μo + μg) = (μo + μg) / μw * (1 - s) ^ 2 from by ring,
        ← add_div, add_comm, ← reducedDenom_apply, div_self hD]
    · simp only [Fin.reduceFinMk, coreyFlux_one, coreyFracO_apply, hT, invState_water_one,
        reducedFlux_apply]; field_simp [hμo.ne', hog, hD]
  · have hwg : μw + μg ≠ 0 := by linarith
    simp only [viscRatio_apply, effVisc_oil, gammaVisc_oil] at hD hT ⊢
    fin_cases i
    · simp only [Fin.reduceFinMk, coreyFlux_zero, coreyFracW_apply, hT, invState_oil_zero,
        reducedFlux_apply]; field_simp [hμw.ne', hwg, hD]
    · simp only [Fin.reduceFinMk, coreyFlux_one, coreyFracO_apply, hT, invState_oil_one,
        reducedFlux_apply]
      rw [div_div_eq_mul_div, eq_sub_iff_add_eq,
        show (1 - s) ^ 2 / μo * (μw + μg) = (μw + μg) / μo * (1 - s) ^ 2 from by ring,
        ← add_div, add_comm, ← reducedDenom_apply, div_self hD]

/-- Along an invariant line, the 2D Corey Rankine–Hugoniot condition is equivalent to the 1D
scalar Buckley–Leverett Rankine–Hugoniot condition. -/
theorem satisfiesRankineHugoniot_invState_iff {μw μo μg : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo) (hμg : 0 < μg) (Γ : InvariantVertex) (σ sM sN : ℝ) :
    MeasureTheory.SatisfiesRankineHugoniot (coreyFlux μw μo μg) σ
        (invState μw μo μg Γ sM) (invState μw μo μg Γ sN) ↔
      MeasureTheory.SatisfiesRankineHugoniot (reducedFlux (viscRatio μw μo μg Γ)) σ sM sN := by
  have heff := (effVisc_pos hμw hμo hμg Γ).ne'
  have hv := invOpposite_sub_invVertex_ne_zero (μw := μw) (μo := μo) (μg := μg) heff
  rw [MeasureTheory.satisfiesRankineHugoniot_iff, MeasureTheory.satisfiesRankineHugoniot_iff,
    coreyFlux_invState hμw hμo hμg Γ sN, coreyFlux_invState hμw hμo hμg Γ sM,
    invState_sub, invState_sub, smul_smul, smul_eq_mul]
  exact smul_left_injective ℝ hv |>.eq_iff

/-- Exact factored difference of reduced Buckley–Leverett fluxes. -/
theorem reducedFlux_sub_eq {ν : ℝ} (hν : 0 < ν) (sM sN : ℝ) :
    reducedFlux ν sN - reducedFlux ν sM =
      ν * (sN - sM) * (sN + sM - 2 * sN * sM) / (reducedDenom ν sM * reducedDenom ν sN) := by
  have hM := (reducedDenom_pos hν sM).ne'
  have hN := (reducedDenom_pos hν sN).ne'
  simp only [reducedFlux_apply, reducedDenom_apply] at hM hN ⊢; field_simp [hM, hN]; ring

/-- The algebraic shock identity `\eqref{identity0}` implies the scalar Rankine–Hugoniot
condition unconditionally (including `sM = sN`). -/
theorem reducedRH_of_identity {ν σ sM sN : ℝ} (hν : 0 < ν)
    (hid : (σ / ν) * reducedDenom ν sM * reducedDenom ν sN = sN + sM - 2 * sN * sM) :
    MeasureTheory.SatisfiesRankineHugoniot (reducedFlux ν) σ sM sN := by
  have hM := (reducedDenom_pos hν sM).ne'
  have hN := (reducedDenom_pos hν sN).ne'
  rw [MeasureTheory.satisfiesRankineHugoniot_iff, reducedFlux_sub_eq hν sM sN, smul_eq_mul, ← hid]
  field_simp [hν.ne', hM, hN]

/-- Algebraic Rankine–Hugoniot identity `\eqref{identity0}` for distinct states `sM ≠ sN`. Note:
this formalizes the standard jump balance `f(sN) - f(sM) = σ (sN - sM)` underlying
`\eqref{identity0}` rather than the sign typo in `\eqref{RankHugParameter}`. -/
theorem reducedRH_identity_iff {ν σ sM sN : ℝ} (hν : 0 < ν) (hne : sM ≠ sN) :
    MeasureTheory.SatisfiesRankineHugoniot (reducedFlux ν) σ sM sN ↔
      (σ / ν) * reducedDenom ν sM * reducedDenom ν sN = sN + sM - 2 * sN * sM := by
  have hM := (reducedDenom_pos hν sM).ne'
  have hN := (reducedDenom_pos hν sN).ne'
  refine ⟨fun hRH ↦ ?_, reducedRH_of_identity hν⟩
  rw [MeasureTheory.satisfiesRankineHugoniot_iff, reducedFlux_sub_eq hν sM sN, smul_eq_mul] at hRH
  have hmul := (div_eq_iff (mul_ne_zero hM hN)).mp hRH
  have hcancel : ν * (sN + sM - 2 * sN * sM) = σ * (reducedDenom ν sM * reducedDenom ν sN) :=
    mul_right_cancel₀ (sub_ne_zero.mpr hne.symm) (by linear_combination hmul)
  field_simp [hν.ne']; linarith

end ReducedBuckleyLeverett

end Papers.arxiv_2412_04439
