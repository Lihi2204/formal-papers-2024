module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuma Furuta, "On the classification of
   duality defects in $c=2$ compact boson CFTs with a discrete group orbifold", arXiv:2412.01319
   (v1), https://arxiv.org/abs/2412.01319, DOI: https://doi.org/10.1007/JHEP06(2025)219.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Papers.arxiv_2412_01319.Defs
public import Papers.arxiv_2412_01319.ShiftOrbifold

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-!
# Torus T-Duality Charge Representation and Generalized Metric

Formalizes $\mathrm{O}(2,2;\mathbb{Z})$ charge actions, semidirect relations,
$\mathrm{GL}_4(\mathbb{R})$ lifts, generalized metric congruence, $(i, i)$ invariance, and
`shiftOrbifold` self-duality bridges (`Furuta2411.tex:370-442`). Main declarations:
`tDualityChargeSLTau_transpose_mul_narainEta`, `tDualityChargeMirror_conj_slTau`,
`isSelfDualModuli_iff_applyZ2_sl`, `shiftOrbifold_isSelfDualModuli_iff`,
`exists_torusBackground_isSelfDualModuli_iff`, `tDualityChargeSLTauGL`, `orbifoldChargeSigma1GL`,
`TorusBackground.shiftOrbifold_generalizedMetric_iff`, `ofModuli_I_I_generalizedMetric`.
-/

public section

namespace Papers.arxiv_2412_01319

open Complex Matrix UpperHalfPlane
open scoped MatrixGroups Matrix.SpecialLinearGroup UpperHalfPlane

/-! ### $\mathrm{O}(2,2;\mathbb{Z})$ Charge Representation and Semidirect Relations -/

/-- `tDualityChargeSLTau g` preserves `narainEta`. -/
theorem tDualityChargeSLTau_transpose_mul_narainEta (g : SL(2, ℤ)) :
    (tDualityChargeSLTau g).transpose * narainEta * tDualityChargeSLTau g = narainEta := by
  have hg : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.prop
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> linarith
/-- `tDualityChargeSLRho g'` preserves `narainEta`. -/
theorem tDualityChargeSLRho_transpose_mul_narainEta (g' : SL(2, ℤ)) :
    (tDualityChargeSLRho g').transpose * narainEta * tDualityChargeSLRho g' = narainEta := by
  have hg' : g' 0 0 * g' 1 1 - g' 0 1 * g' 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g'.prop
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> linarith
/-- `tDualityChargeMirror` preserves `narainEta`. -/
theorem tDualityChargeMirror_transpose_mul_narainEta :
    tDualityChargeMirror.transpose * narainEta * tDualityChargeMirror = narainEta := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
/-- `tDualityChargeInvert` preserves `narainEta`. -/
theorem tDualityChargeInvert_transpose_mul_narainEta :
    tDualityChargeInvert.transpose * narainEta * tDualityChargeInvert = narainEta := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
/-- `orbifoldChargeSigma1` preserves the real Narain form for $N_1, W_1 > 0$. -/
theorem orbifoldChargeSigma1_transpose_mul_narainEta {N₁ W₁ : ℕ} (hN₁ : 0 < N₁) (hW₁ : 0 < W₁) :
    (orbifoldChargeSigma1 N₁ W₁).transpose * narainEta.map (Int.castRingHom ℝ) *
        orbifoldChargeSigma1 N₁ W₁ = narainEta.map (Int.castRingHom ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp [Nat.cast_ne_zero.mpr hN₁.ne', Nat.cast_ne_zero.mpr hW₁.ne']
/-- `orbifoldChargeSigma2` preserves the real Narain form for $N_2, W_2 > 0$. -/
theorem orbifoldChargeSigma2_transpose_mul_narainEta {N₂ W₂ : ℕ} (hN₂ : 0 < N₂) (hW₂ : 0 < W₂) :
    (orbifoldChargeSigma2 N₂ W₂).transpose * narainEta.map (Int.castRingHom ℝ) *
        orbifoldChargeSigma2 N₂ W₂ = narainEta.map (Int.castRingHom ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp [Nat.cast_ne_zero.mpr hN₂.ne', Nat.cast_ne_zero.mpr hW₂.ne']

@[simp] theorem tDualityChargeSLTau_one : tDualityChargeSLTau 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
theorem tDualityChargeSLTau_mul (g h : SL(2, ℤ)) :
    tDualityChargeSLTau (g * h) = tDualityChargeSLTau g * tDualityChargeSLTau h := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four] <;> ring
@[simp] theorem tDualityChargeSLRho_one : tDualityChargeSLRho 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
theorem tDualityChargeSLRho_mul (g' h' : SL(2, ℤ)) :
    tDualityChargeSLRho (g' * h') = tDualityChargeSLRho g' * tDualityChargeSLRho h' := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four] <;> ring
/-- The $\mathrm{SL}(2, \mathbb{Z})_\tau$ and $\mathrm{SL}(2, \mathbb{Z})_\rho$ charges commute. -/
theorem tDualityChargeSLTau_comm_rho (g g' : SL(2, ℤ)) :
    tDualityChargeSLTau g * tDualityChargeSLRho g' =
      tDualityChargeSLRho g' * tDualityChargeSLTau g := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring
theorem tDualityChargeSLTau_neg_one_mul_rho_neg_one :
    tDualityChargeSLTau (-1) * tDualityChargeSLRho (-1) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
@[simp] theorem tDualityChargeMirror_sq : tDualityChargeMirror ^ 2 = 1 := by
  rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
theorem tDualityChargeInvert_sq : tDualityChargeInvert ^ 2 = 1 := by
  rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
theorem tDualityChargeMirror_comm_invert :
    tDualityChargeMirror * tDualityChargeInvert = tDualityChargeInvert * tDualityChargeMirror := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
/-- Conjugation by `tDualityChargeMirror` sends `tDualityChargeSLTau` to `tDualityChargeSLRho`. -/
theorem tDualityChargeMirror_conj_slTau (g : SL(2, ℤ)) :
    tDualityChargeMirror * tDualityChargeSLTau g * tDualityChargeMirror =
      tDualityChargeSLRho g := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
/-- Conjugation by `tDualityChargeInvert` twists `tDualityChargeSLTau` by `conjJ`. -/
theorem tDualityChargeInvert_conj_slTau (g : SL(2, ℤ)) :
    tDualityChargeInvert * tDualityChargeSLTau g * tDualityChargeInvert =
      tDualityChargeSLTau (Matrix.SpecialLinearGroup.conjJ g) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.SpecialLinearGroup.coe_conjJ]
/-- Conjugation by `tDualityChargeInvert` twists `tDualityChargeSLRho` by `conjJ`. -/
theorem tDualityChargeInvert_conj_slRho (g' : SL(2, ℤ)) :
    tDualityChargeInvert * tDualityChargeSLRho g' * tDualityChargeInvert =
      tDualityChargeSLRho (Matrix.SpecialLinearGroup.conjJ g') := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.SpecialLinearGroup.coe_conjJ]

/-- Orientation reversal `UpperHalfPlane.J` intertwines `SL(2, ℤ)` via `conjJ`. -/
theorem J_smul_sl_smul (g : SL(2, ℤ)) (τ : ℍ) :
    UpperHalfPlane.J • (g • τ) = Matrix.SpecialLinearGroup.conjJ g • (UpperHalfPlane.J • τ) := by
  change UpperHalfPlane.J • (Matrix.SpecialLinearGroup.mapGL ℝ g • τ) =
    Matrix.SpecialLinearGroup.mapGL ℝ (Matrix.SpecialLinearGroup.conjJ g) • (UpperHalfPlane.J • τ)
  rw [← mul_smul, Matrix.SpecialLinearGroup.J_mul_mapGL, mul_smul]
private theorem applyZ2Moduli_sl_eq (m i : Fin 2) (g₁ g₂ : SL(2, ℤ)) (τρ : ℍ × ℍ) :
    let c (g : SL(2, ℤ)) := if i = 1 then Matrix.SpecialLinearGroup.conjJ g else g
    let p := if m = 1 then (c g₂, c g₁) else (c g₁, c g₂)
    tDualityModuli m i p.1 p.2 τρ = applyZ2Moduli m i (g₁ • τρ.1, g₂ • τρ.2) ∧
      applyZ2Moduli m i (p.1 • τρ.1, p.2 • τρ.2) = tDualityModuli m i g₁ g₂ τρ := by
  have h2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by omega
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  rcases h2 m with rfl | rfl <;> rcases h2 i with rfl | rfl <;>
    simp only [tDualityModuli_apply, applyZ2Moduli_zero_zero, applyZ2Moduli_one_zero,
      applyZ2Moduli_zero_one, applyZ2Moduli_one_one, mirrorModuli_def, invertModuli_def, eq_self,
      h01, ↓reduceIte, J_smul_sl_smul, Matrix.SpecialLinearGroup.conjJ_conjJ, and_self]

/-- `IsSelfDualModuli` is invariant under applying $\mathrm{SL}(2, \mathbb{Z})^2$ before or after
`applyZ2Moduli m i`. -/
theorem isSelfDualModuli_iff_applyZ2_sl (m i : Fin 2) (N₁ N₂ W₁ W₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (τρ : ℍ × ℍ) :
    IsSelfDualModuli m i N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ τρ ↔
      ∃ g₁ g₂ : SL(2, ℤ), orbifoldModuli N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ τρ =
        applyZ2Moduli m i (g₁ • τρ.1, g₂ • τρ.2) := by
  rw [isSelfDualModuli_iff]
  let c (g : SL(2, ℤ)) := if i = 1 then Matrix.SpecialLinearGroup.conjJ g else g
  let p (g₁ g₂ : SL(2, ℤ)) := if m = 1 then (c g₂, c g₁) else (c g₁, c g₂)
  exact ⟨fun ⟨g₁, g₂, h⟩ ↦ ⟨(p g₁ g₂).1, (p g₁ g₂).2,
      h.trans (applyZ2Moduli_sl_eq m i g₁ g₂ τρ).2.symm⟩,
    fun ⟨g₁, g₂, h⟩ ↦ ⟨(p g₁ g₂).1, (p g₁ g₂).2,
      h.trans (applyZ2Moduli_sl_eq m i g₁ g₂ τρ).1.symm⟩⟩

/-! ### End-to-End Shift-Orbifold Self-Duality Bridges -/

/-- Shift-orbifold self-duality of `T` holds iff `T.shiftOrbifold` matches `tDualityModuli`. -/
theorem shiftOrbifold_isSelfDualModuli_iff (T : TorusBackground) (m i : Fin 2)
    (N₁ N₂ W₁ W₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) :
    IsSelfDualModuli m i N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ (T.complexModulus, T.kahlerModulus) ↔
      ∃ g₁ g₂ : SL(2, ℤ), ((T.shiftOrbifold N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).complexModulus,
        (T.shiftOrbifold N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).kahlerModulus) =
          tDualityModuli m i g₁ g₂ (T.complexModulus, T.kahlerModulus) := by
  rw [isSelfDualModuli_iff, prop_3_1]

/-- Moduli $(\tau, \rho) \in \mathbb{H}^2$ satisfy `IsSelfDualModuli` iff realized by a
`TorusBackground` whose `shiftOrbifold` moduli match a T-duality image of $(\tau, \rho)$. -/
theorem exists_torusBackground_isSelfDualModuli_iff (m i : Fin 2) (N₁ N₂ W₁ W₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (τ ρ : ℍ) :
    IsSelfDualModuli m i N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ (τ, ρ) ↔
      ∃ T : TorusBackground, T.complexModulus = τ ∧ T.kahlerModulus = ρ ∧
        ∃ g₁ g₂ : SL(2, ℤ), ((T.shiftOrbifold N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).complexModulus,
          (T.shiftOrbifold N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).kahlerModulus) =
            tDualityModuli m i g₁ g₂ (τ, ρ) := by
  refine ⟨fun h ↦ ⟨TorusBackground.ofModuli τ ρ, TorusBackground.ofModuli_complexModulus τ ρ,
    TorusBackground.ofModuli_kahlerModulus τ ρ, ?_⟩, ?_⟩
  · simpa [TorusBackground.ofModuli_complexModulus, TorusBackground.ofModuli_kahlerModulus] using
      (shiftOrbifold_isSelfDualModuli_iff (TorusBackground.ofModuli τ ρ) m i N₁ N₂ W₁ W₂
        hN₁ hN₂ hW₁ hW₂).mp (by simpa using h)
  · rintro ⟨T, rfl, rfl, h⟩
    exact (shiftOrbifold_isSelfDualModuli_iff T m i N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).mpr h

/-! ### $\mathrm{GL}_4(\mathbb{R})$ Charge Lifts and Generalized Metric Bridges -/

private def mkIntGL4 (A B : Matrix (Fin 4) (Fin 4) ℤ) (h₁ : A * B = 1) (h₂ : B * A = 1) :
    GL (Fin 4) ℝ := ⟨A.map (Int.castRingHom ℝ), B.map (Int.castRingHom ℝ),
  by rw [← Matrix.map_mul, h₁, Matrix.map_one _ (map_zero _) (map_one _)],
  by rw [← Matrix.map_mul, h₂, Matrix.map_one _ (map_zero _) (map_one _)]⟩

/-- Lift of `tDualityChargeSLTau g` to $\mathrm{GL}_4(\mathbb{R})$. -/
def tDualityChargeSLTauGL (g : SL(2, ℤ)) : GL (Fin 4) ℝ :=
  mkIntGL4 (tDualityChargeSLTau g) (tDualityChargeSLTau g⁻¹)
    (by rw [← tDualityChargeSLTau_mul, mul_inv_cancel, tDualityChargeSLTau_one])
    (by rw [← tDualityChargeSLTau_mul, inv_mul_cancel, tDualityChargeSLTau_one])
/-- Lift of `tDualityChargeSLRho g'` to $\mathrm{GL}_4(\mathbb{R})$. -/
def tDualityChargeSLRhoGL (g' : SL(2, ℤ)) : GL (Fin 4) ℝ :=
  mkIntGL4 (tDualityChargeSLRho g') (tDualityChargeSLRho g'⁻¹)
    (by rw [← tDualityChargeSLRho_mul, mul_inv_cancel, tDualityChargeSLRho_one])
    (by rw [← tDualityChargeSLRho_mul, inv_mul_cancel, tDualityChargeSLRho_one])
/-- Lift of `tDualityChargeMirror` to $\mathrm{GL}_4(\mathbb{R})$. -/
def tDualityChargeMirrorGL : GL (Fin 4) ℝ :=
  mkIntGL4 tDualityChargeMirror tDualityChargeMirror
    (by rw [← sq, tDualityChargeMirror_sq]) (by rw [← sq, tDualityChargeMirror_sq])
/-- Lift of `tDualityChargeInvert` to $\mathrm{GL}_4(\mathbb{R})$. -/
def tDualityChargeInvertGL : GL (Fin 4) ℝ :=
  mkIntGL4 tDualityChargeInvert tDualityChargeInvert
    (by rw [← sq, tDualityChargeInvert_sq]) (by rw [← sq, tDualityChargeInvert_sq])
private theorem orbifoldChargeSigma1_mul_inv {N₁ W₁ : ℕ} (hN₁ : 0 < N₁) (hW₁ : 0 < W₁) :
    orbifoldChargeSigma1 N₁ W₁ * orbifoldChargeSigma1 W₁ N₁ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp [Nat.cast_ne_zero.mpr hN₁.ne', Nat.cast_ne_zero.mpr hW₁.ne']
/-- Lift of `orbifoldChargeSigma1 N₁ W₁` to $\mathrm{GL}_4(\mathbb{R})$ for $N_1, W_1 > 0$. -/
noncomputable def orbifoldChargeSigma1GL (N₁ W₁ : ℕ) (hN₁ : 0 < N₁) (hW₁ : 0 < W₁) :
    GL (Fin 4) ℝ :=
  ⟨orbifoldChargeSigma1 N₁ W₁, orbifoldChargeSigma1 W₁ N₁,
    orbifoldChargeSigma1_mul_inv hN₁ hW₁, orbifoldChargeSigma1_mul_inv hW₁ hN₁⟩
private theorem orbifoldChargeSigma2_mul_inv {N₂ W₂ : ℕ} (hN₂ : 0 < N₂) (hW₂ : 0 < W₂) :
    orbifoldChargeSigma2 N₂ W₂ * orbifoldChargeSigma2 W₂ N₂ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp [Nat.cast_ne_zero.mpr hN₂.ne', Nat.cast_ne_zero.mpr hW₂.ne']
/-- Lift of `orbifoldChargeSigma2 N₂ W₂` to $\mathrm{GL}_4(\mathbb{R})$ for $N_2, W_2 > 0$. -/
noncomputable def orbifoldChargeSigma2GL (N₂ W₂ : ℕ) (hN₂ : 0 < N₂) (hW₂ : 0 < W₂) :
    GL (Fin 4) ℝ :=
  ⟨orbifoldChargeSigma2 N₂ W₂, orbifoldChargeSigma2 W₂ N₂,
    orbifoldChargeSigma2_mul_inv hN₂ hW₂, orbifoldChargeSigma2_mul_inv hW₂ hN₂⟩

@[simp] theorem tDualityChargeSLTauGL_val (g : SL(2, ℤ)) :
    (tDualityChargeSLTauGL g).val = (tDualityChargeSLTau g).map (Int.castRingHom ℝ) := by rfl
@[simp] theorem tDualityChargeSLRhoGL_val (g' : SL(2, ℤ)) :
    (tDualityChargeSLRhoGL g').val = (tDualityChargeSLRho g').map (Int.castRingHom ℝ) := by rfl
@[simp] theorem tDualityChargeMirrorGL_val :
    tDualityChargeMirrorGL.val = tDualityChargeMirror.map (Int.castRingHom ℝ) := by rfl
@[simp] theorem tDualityChargeInvertGL_val :
    tDualityChargeInvertGL.val = tDualityChargeInvert.map (Int.castRingHom ℝ) := by rfl
@[simp] theorem orbifoldChargeSigma1GL_val (N₁ W₁ : ℕ) (hN₁ : 0 < N₁) (hW₁ : 0 < W₁) :
    (orbifoldChargeSigma1GL N₁ W₁ hN₁ hW₁).val = orbifoldChargeSigma1 N₁ W₁ := by rfl
theorem orbifoldChargeSigma1GL_inv (N₁ W₁ : ℕ) (hN₁ : 0 < N₁) (hW₁ : 0 < W₁) :
    (orbifoldChargeSigma1GL N₁ W₁ hN₁ hW₁).inv = orbifoldChargeSigma1 W₁ N₁ := by rfl
@[simp] theorem orbifoldChargeSigma2GL_val (N₂ W₂ : ℕ) (hN₂ : 0 < N₂) (hW₂ : 0 < W₂) :
    (orbifoldChargeSigma2GL N₂ W₂ hN₂ hW₂).val = orbifoldChargeSigma2 N₂ W₂ := by rfl
theorem orbifoldChargeSigma2GL_inv (N₂ W₂ : ℕ) (hN₂ : 0 < N₂) (hW₂ : 0 < W₂) :
    (orbifoldChargeSigma2GL N₂ W₂ hN₂ hW₂).inv = orbifoldChargeSigma2 W₂ N₂ := by rfl

/-- Any $M \in \mathrm{GL}_4(\mathbb{R})$ preserving the real Narain form satisfies
$M^{-1} = \eta M^{\top} \eta$ and $M \eta = \eta (M^{-1})^{\top}$. -/
theorem o22_inv_and_mul_narainEta {M : GL (Fin 4) ℝ}
    (hM : M.val.transpose * narainEta.map (Int.castRingHom ℝ) * M.val =
      narainEta.map (Int.castRingHom ℝ)) :
    M.inv = narainEta.map (Int.castRingHom ℝ) * M.val.transpose *
        narainEta.map (Int.castRingHom ℝ) ∧
      M.val * narainEta.map (Int.castRingHom ℝ) =
        narainEta.map (Int.castRingHom ℝ) * M.inv.transpose := by
  set η := narainEta.map (Int.castRingHom ℝ)
  have hη2 : η * η = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [η, Matrix.mul_apply, Fin.sum_univ_four]
  have hηt : η.transpose = η := by ext i j; fin_cases i <;> fin_cases j <;> simp [η]
  have hinv : M.inv = η * M.val.transpose * η := by
    simpa only [Matrix.mul_assoc, M.val_inv, Matrix.mul_one, hη2, Matrix.one_mul] using
      congrArg (· * M.inv) (show η * η = η * (M.val.transpose * η * M.val) by rw [hM, hη2])
  refine ⟨hinv, ?_⟩
  rw [hinv, Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hηt, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hη2, Matrix.one_mul]

/-- `narainEta` intertwining for `tDualityChargeSLTauGL g`. -/
theorem tDualityChargeSLTauGL_mul_narainEta (g : SL(2, ℤ)) :
    (tDualityChargeSLTauGL g).val * narainEta.map (Int.castRingHom ℝ) =
      narainEta.map (Int.castRingHom ℝ) * (tDualityChargeSLTauGL g).inv.transpose :=
  (o22_inv_and_mul_narainEta (by
    simpa only [tDualityChargeSLTauGL_val, ← Matrix.transpose_map, ← Matrix.map_mul] using
      congrArg (Matrix.map · (Int.castRingHom ℝ))
        (tDualityChargeSLTau_transpose_mul_narainEta g))).2

/-- The $4 \times 4$ generalized metric $\mathcal{G}$ of any `TorusBackground` is symmetric. -/
theorem TorusBackground.transpose_generalizedMetric (T : TorusBackground) :
    T.generalizedMetric.transpose = T.generalizedMetric :=
  Complex.TorusBackground.transpose_generalizedMetric T
/-- When $B = 0$, $\mathcal{G} = \frac{1}{\sqrt{2}} \mathrm{diag}(G^{-1}, G)$ and is symmetric. -/
theorem TorusBackground.generalizedMetric_of_bField_eq_zero (T : TorusBackground)
    (hB : T.bField = 0) :
    T.generalizedMetric =
      ((1 / Real.sqrt 2) • Matrix.fromBlocks T.gramMatrix⁻¹ 0 0 T.gramMatrix).submatrix
        (finSumFinEquiv (m := 2) (n := 2)).symm (finSumFinEquiv (m := 2) (n := 2)).symm ∧
      T.generalizedMetric.transpose = T.generalizedMetric := by
  have hpB : T.pullbackBField = 0 := by
    rw [TorusBackground.pullbackBField_def, hB, mul_zero, zero_mul]
  exact ⟨by rw [TorusBackground.generalizedMetric_def, hpB]; simp, T.transpose_generalizedMetric⟩

/-- Exact block formula for the generalized metric of `T.shiftOrbifold` in terms of `T`. -/
theorem TorusBackground.shiftOrbifold_generalizedMetric_blocks (T : TorusBackground)
    (N₁ N₂ W₁ W₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) :
    let D := orbifoldColumnScale N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂
    let G := T.gramMatrix; let B := T.pullbackBField
    (T.shiftOrbifold N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).generalizedMetric =
      ((1 / Real.sqrt 2) • Matrix.fromBlocks (D.inv * G⁻¹ * D.inv)
        (D.val * (B * G⁻¹) * D.inv) (D.inv * (-G⁻¹ * B) * D.val)
        (D.val * (G - B * G⁻¹ * B) * D.val)).submatrix
        (finSumFinEquiv (m := 2) (n := 2)).symm (finSumFinEquiv (m := 2) (n := 2)).symm := by
  dsimp only; set D := orbifoldColumnScale N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂
  have hG : IsUnit T.gramMatrix.det := isUnit_iff_ne_zero.mpr T.det_gramMatrix_pos.ne'
  have hDt : (orbifoldColumnScale N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).val.transpose = D.val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D]
  have hGram : (T.shiftOrbifold N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).gramMatrix =
      D.val * T.gramMatrix * D.val := by
    rw [TorusBackground.gramMatrix_def, TorusBackground.gramMatrix_def,
      TorusBackground.shiftOrbifold_lattice, Units.val_mul, Matrix.transpose_mul, hDt]
    simp only [Matrix.mul_assoc]; rfl
  have hGramInv : (T.shiftOrbifold N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).gramMatrix⁻¹ =
      D.inv * T.gramMatrix⁻¹ * D.inv := Matrix.inv_eq_left_inv (by
    rw [hGram]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D.inv D.val, D.inv_val, Matrix.one_mul,
      ← Matrix.mul_assoc T.gramMatrix⁻¹, Matrix.nonsing_inv_mul _ hG, Matrix.one_mul, D.inv_val])
  have hpB : (T.shiftOrbifold N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).pullbackBField =
      D.val * T.pullbackBField * D.val := by
    rw [TorusBackground.pullbackBField_def, TorusBackground.pullbackBField_def,
      TorusBackground.shiftOrbifold_lattice, TorusBackground.shiftOrbifold_bField, Units.val_mul,
      Matrix.transpose_mul, hDt]; simp only [Matrix.mul_assoc]; rfl
  rw [TorusBackground.generalizedMetric_def, hGramInv, hGram, hpB]
  congr 2; congr 1 <;> simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc D.val D.inv, D.val_inv, Matrix.one_mul]
  · rw [← Matrix.mul_assoc D.inv D.val, D.inv_val, Matrix.one_mul]
  · rw [← Matrix.mul_assoc D.val D.inv, D.val_inv, Matrix.one_mul,
      ← Matrix.mul_assoc D.inv D.val, D.inv_val, Matrix.one_mul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-- Generalized metric congruence for `T.shiftOrbifold` with
$S = \sigma_{N_1,W_1} \tilde{\sigma}_{N_2,W_2}$ holds iff `T.bFlux = 0 ∨ N₁ * W₂ = N₂ * W₁`. -/
theorem TorusBackground.shiftOrbifold_generalizedMetric_iff (T : TorusBackground)
    (N₁ N₂ W₁ W₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) :
    (T.shiftOrbifold N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).generalizedMetric =
        (orbifoldChargeSigma1 N₁ W₁ * orbifoldChargeSigma2 N₂ W₂).transpose *
          T.generalizedMetric * (orbifoldChargeSigma1 N₁ W₁ * orbifoldChargeSigma2 N₂ W₂) ↔
      T.bFlux = 0 ∨ N₁ * W₂ = N₂ * W₁ := by
  let D := orbifoldColumnScale N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂
  set S := orbifoldChargeSigma1 N₁ W₁ * orbifoldChargeSigma2 N₂ W₂
  have hDval := orbifoldColumnScale_val N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂
  have hDinv := orbifoldColumnScale_inv N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂
  have he : (finSumFinEquiv (m := 2) (n := 2)).symm 0 = Sum.inl 0 ∧
      (finSumFinEquiv (m := 2) (n := 2)).symm 1 = Sum.inl 1 ∧
      (finSumFinEquiv (m := 2) (n := 2)).symm 2 = Sum.inr 0 ∧
      (finSumFinEquiv (m := 2) (n := 2)).symm 3 = Sum.inr 1 := ⟨rfl, rfl, rfl, rfl⟩
  have hS : S = (Matrix.fromBlocks D.inv (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 D.val).submatrix
      (finSumFinEquiv (m := 2) (n := 2)).symm (finSumFinEquiv (m := 2) (n := 2)).symm := by
    rw [hDval, hDinv]; ext i j; fin_cases i <;> fin_cases j <;> simp [S, he]
  have hSt : S.transpose = S := by ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  rw [T.shiftOrbifold_generalizedMetric_blocks N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂]
  conv_lhs =>
    rhs; rw [hSt, hS, TorusBackground.generalizedMetric_def]
    simp only [Matrix.submatrix_smul, Pi.smul_apply]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  obtain ⟨hN₁0, hN₂0, hW₁0, hW₂0⟩ : (N₁ : ℝ) ≠ 0 ∧ (N₂ : ℝ) ≠ 0 ∧ (W₁ : ℝ) ≠ 0 ∧
      (W₂ : ℝ) ≠ 0 := ⟨by positivity, by positivity, by positivity, by positivity⟩
  constructor
  · intro hEq
    have h03 := congr_fun (congr_fun hEq 0) 3; dsimp only [D] at h03
    simp only [Matrix.submatrix_apply, he.1, he.2.2.2, Matrix.smul_apply,
      Matrix.fromBlocks_apply₁₂, hDval, hDinv, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply, Fin.isValue, T.pullbackBField_apply_fin_two, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, mul_zero, add_zero, zero_add,
      show ((0 : Fin 2) = 1) = False from by decide] at h03
    have hmul0 := mul_left_cancel₀ (by positivity : (1 / Real.sqrt 2 : ℝ) ≠ 0) h03
    have hGinv11 : 0 < T.gramMatrix⁻¹ 1 1 := by
      have hG : IsUnit T.gramMatrix.det := isUnit_iff_ne_zero.mpr T.det_gramMatrix_pos.ne'
      rw [Matrix.nonsing_inv_apply _ hG, Matrix.adjugate_fin_two]
      simpa [smul_eq_mul, Units.val_inv_eq_inv_val] using
        mul_pos (inv_pos.mpr T.det_gramMatrix_pos) T.gramMatrix_zero_zero_pos
    by_cases hb : T.bFlux = 0
    · exact Or.inl hb
    · right
      have hratio : ((W₁ : ℝ) / N₁) * ((N₂ : ℝ) / W₂) = ((N₁ : ℝ) / W₁) * ((W₂ : ℝ) / N₂) :=
        mul_right_cancel₀ (mul_ne_zero hb hGinv11.ne') (by linear_combination hmul0)
      field_simp at hratio
      exact_mod_cast (sq_eq_sq₀ (by positivity) (by positivity)).mp
        (by linear_combination -hratio : ((N₁ : ℝ) * W₂) ^ 2 = ((N₂ : ℝ) * W₁) ^ 2)
  · rintro (hb | hratio)
    · have hpB : T.pullbackBField = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [T.pullbackBField_apply_fin_two, Matrix.zero_apply, hb, neg_zero]
      rw [hpB]; simp only [Matrix.zero_mul, Matrix.mul_zero, sub_zero]; rfl
    · have hr : (N₁ : ℝ) * W₂ = (N₂ : ℝ) * W₁ := by exact_mod_cast hratio
      have hDv : D.val = ((W₁ : ℝ) / N₁) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [hDval]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [show (W₁ : ℝ) / N₁ = W₂ / N₂ by field_simp; linear_combination hr.symm]
      have hDi : D.inv = ((N₁ : ℝ) / W₁) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [hDinv]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [show (N₁ : ℝ) / W₁ = N₂ / W₂ by field_simp; linear_combination hr]
      rw [hDv, hDi]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
        mul_comm]; rfl

/-- When $B = 0$, the generalized metric of `T.shiftOrbifold` transforms by congruence with
$\sigma_{N_1, W_1} \tilde{\sigma}_{N_2, W_2}$. -/
theorem TorusBackground.shiftOrbifold_generalizedMetric_of_bField_eq_zero (T : TorusBackground)
    (hB : T.bField = 0) (N₁ N₂ W₁ W₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) :
    (T.shiftOrbifold N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).generalizedMetric =
      (orbifoldChargeSigma1 N₁ W₁ * orbifoldChargeSigma2 N₂ W₂).transpose *
        T.generalizedMetric * (orbifoldChargeSigma1 N₁ W₁ * orbifoldChargeSigma2 N₂ W₂) :=
  (T.shiftOrbifold_generalizedMetric_iff N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).mpr
    (Or.inl (by simp [TorusBackground.pullbackBField_def, hB]))

/-- At the square torus $(\tau, \rho) = (i, i)$, $\mathcal{G} = \frac{1}{\sqrt{2}} I_4$. -/
theorem ofModuli_I_I_generalizedMetric :
    (TorusBackground.ofModuli UpperHalfPlane.I UpperHalfPlane.I).generalizedMetric =
      (1 / Real.sqrt 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  have hb : (TorusBackground.ofModuli UpperHalfPlane.I UpperHalfPlane.I).bField = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [UpperHalfPlane.I_re]
  have hG : (TorusBackground.ofModuli UpperHalfPlane.I UpperHalfPlane.I).gramMatrix = 1 := by
    rw [Complex.TorusBackground.gramMatrix_def]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, UpperHalfPlane.I_re, UpperHalfPlane.I_im]
  have hgm : (TorusBackground.ofModuli UpperHalfPlane.I UpperHalfPlane.I).generalizedMetric =
      ((1 / Real.sqrt 2) •
        Matrix.fromBlocks (TorusBackground.ofModuli UpperHalfPlane.I UpperHalfPlane.I).gramMatrix⁻¹
          0 0 (TorusBackground.ofModuli UpperHalfPlane.I UpperHalfPlane.I).gramMatrix).submatrix
        (finSumFinEquiv (m := 2) (n := 2)).symm (finSumFinEquiv (m := 2) (n := 2)).symm :=
    (TorusBackground.generalizedMetric_of_bField_eq_zero _ hb).1
  rw [hgm, hG]
  simp [Matrix.submatrix_smul, Matrix.submatrix_one_equiv]

/-- Generalized metric invariance of $(\tau, \rho) = (i, i)$ under $\mathrm{O}(2,2;\mathbb{Z})$. -/
theorem ofModuli_I_I_isGeneralizedMetricInvariant :
    let T₀ := TorusBackground.ofModuli UpperHalfPlane.I UpperHalfPlane.I
    T₀.IsGeneralizedMetricInvariant (tDualityChargeSLTauGL ModularGroup.S) ∧
      T₀.IsGeneralizedMetricInvariant (tDualityChargeSLRhoGL ModularGroup.S) ∧
      T₀.IsGeneralizedMetricInvariant tDualityChargeMirrorGL ∧
      T₀.IsGeneralizedMetricInvariant tDualityChargeInvertGL := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [Complex.TorusBackground.isGeneralizedMetricInvariant_iff,
      ofModuli_I_I_generalizedMetric]
     simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Units.inv_val])

/-- Congruence invariance $M^{\top}\mathcal{G}_0 M = \mathcal{G}_0$ at $(\tau,\rho) = (i,i)$. -/
theorem ofModuli_I_I_congruence_generalizedMetric :
    let G₀ := (TorusBackground.ofModuli UpperHalfPlane.I UpperHalfPlane.I).generalizedMetric
    (tDualityChargeSLTauGL ModularGroup.S).val.transpose * G₀ *
        (tDualityChargeSLTauGL ModularGroup.S).val = G₀ ∧
      (tDualityChargeSLRhoGL ModularGroup.S).val.transpose * G₀ *
        (tDualityChargeSLRhoGL ModularGroup.S).val = G₀ ∧
      tDualityChargeMirrorGL.val.transpose * G₀ * tDualityChargeMirrorGL.val = G₀ ∧
      tDualityChargeInvertGL.val.transpose * G₀ * tDualityChargeInvertGL.val = G₀ := by
  have hS00 : ModularGroup.S 0 0 = 0 := rfl; have hS01 : ModularGroup.S 0 1 = -1 := rfl
  have hS10 : ModularGroup.S 1 0 = 1 := rfl; have hS11 : ModularGroup.S 1 1 = 0 := rfl
  dsimp only; rw [ofModuli_I_I_generalizedMetric]; refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, hS00, hS01, hS10, hS11])

end Papers.arxiv_2412_01319

end
