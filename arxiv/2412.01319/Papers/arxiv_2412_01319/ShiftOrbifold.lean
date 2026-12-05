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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2412_01319.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-!
# Shift Orbifolds, Tambara–Yamagami Fusion Rules, and Torus Moduli

This module formalizes the $c=1$ shift orbifold, self-duality, defect charge matrix, and
$\mathrm{TY}(\mathbb{Z}_k)$ fusion ring together with the $c=2$ torus moduli realization and
shift-orbifold moduli transformation (Proposition 3.1) from Yuma Furuta, *On the classification of
duality defects in $c=2$ compact boson CFTs with a discrete group orbifold* (`arXiv:2412.01319v1`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_01319.exp_theta_shift_eq_iff_dvd`,
  `Papers.arxiv_2412_01319.circleMomentum_zn_orbifold`,
  `Papers.arxiv_2412_01319.isCircleSelfDual_iff_eq_sqrt`,
  `Papers.arxiv_2412_01319.circleDefectMatrix_mulVec`: $c=1$ shift-invariance condition,
  shift-orbifold spectrum, self-dual radius, and defect matrix.
* `Complex.instCommRingTambaraYamagamiZ` (re-exported via `Defs`),
  `Papers.arxiv_2412_01319.tyEta_mul_tyDefect`,
  `Papers.arxiv_2412_01319.tyDefect_mul_tyDefect`,
  `Papers.arxiv_2412_01319.not_isUnit_tyDefect`: commutative fusion ring on `TambaraYamagamiZ k`,
  fusion rules, and non-invertibility of $\mathcal{D}$ for $k \ge 2$.
* `Papers.arxiv_2412_01319.TorusBackground.ofModuli`,
  `Papers.arxiv_2412_01319.moduli_surjective`,
  `Papers.arxiv_2412_01319.TorusBackground.transpose_gramMatrix`,
  `Papers.arxiv_2412_01319.TorusBackground.transpose_pullbackBField`,
  `Papers.arxiv_2412_01319.prop_3_1`: target-torus realization of
  $(\tau, \rho) \in \mathbb{H} \times \mathbb{H}$ and shift-orbifold moduli action.

## Source correspondence

* `Furuta2411.tex:118-120` (Equation (1.1)) and `Furuta2411.tex:153-256`
  (Section 2, Equations (2.2)–(2.12)).
* `Furuta2411.tex:283-369` (Section 3.1, Proposition 3.1, Equations (3.2)–(3.12)).

## Formalization Notes

* Equation (3.2) (`Furuta2411.tex:284-287`) follows the repaired definitions in
  `Defs.lean`; see `README.md#formalization-notes` and `Counterexamples.lean`.
-/

public section

namespace Papers.arxiv_2412_01319

open Complex Matrix UpperHalfPlane
open scoped MatrixGroups Matrix.SpecialLinearGroup UpperHalfPlane

/-! ### $c=1$ Compact Boson Shift Orbifold, Self-Duality, and Defect Matrix -/

/-- Under the $\mathbb{Z}_N$ shift $\theta \mapsto \theta + 2\pi / N$ ($N > 0$), the vertex
character $\exp(i n \theta)$ is invariant if and only if $N$ divides $n$. -/
theorem exp_theta_shift_eq_iff_dvd {N : ℕ} (hN : 0 < N) (n : ℤ) (θ : ℝ) :
    Complex.exp (Complex.I * (n : ℂ) * ((θ : ℂ) + (2 * Real.pi : ℂ) / (N : ℂ))) =
        Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) ↔
      (N : ℤ) ∣ n := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsplit : Complex.I * (n : ℂ) * ((θ : ℂ) + (2 * Real.pi : ℂ) / (N : ℂ)) =
      Complex.I * (n : ℂ) * (θ : ℂ) + ((n : ℂ) / (N : ℂ)) * (2 * Real.pi * Complex.I) := by ring
  rw [hsplit, Complex.exp_add]
  have hexp_ne : Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  rw [mul_eq_left₀ hexp_ne, Complex.exp_eq_one_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩, fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩⟩
  · have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hdiv := mul_right_cancel₀ hpi hm
    have hmul : (n : ℂ) = (N : ℂ) * (m : ℂ) := by
      field_simp [hN0] at hdiv
      linear_combination hdiv
    exact_mod_cast hmul
  · subst hm; push_cast; field_simp [hN0]

/-- Chiral momentum spectrum in the $\mathbb{Z}_N$ invariant and twisted sector equals the
compact boson spectrum at radius $R / N$. -/
theorem circleMomentum_zn_orbifold (R : ℝ) (hR : R ≠ 0) (N : ℕ) (hN : 0 < N) (n' w' : ℤ) :
    ((((n' * (N : ℤ) : ℤ) : ℝ) / R + ((w' : ℝ) / (N : ℝ)) * R,
      ((n' * (N : ℤ) : ℤ) : ℝ) / R - ((w' : ℝ) / (N : ℝ)) * R) : ℝ × ℝ) =
      circleMomentum (R / (N : ℝ)) n' w' := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [circleMomentum_def]; ext <;> push_cast <;> field_simp

/-- Chiral momentum spectrum of the $\mathbb{Z}_N \times \mathbb{Z}_W$ diagonal shift orbifold
equals the compact boson spectrum at radius $(W / N) R$. -/
theorem circleMomentum_zn_zw_orbifold (R : ℝ) (hR : R ≠ 0) (N W : ℕ) (hN : 0 < N) (hW : 0 < W)
    (n' w' : ℤ) :
    (((((n' : ℝ) * (N : ℝ)) / (W : ℝ)) / R + (((w' : ℝ) * (W : ℝ)) / (N : ℝ)) * R,
      (((n' : ℝ) * (N : ℝ)) / (W : ℝ)) / R - (((w' : ℝ) * (W : ℝ)) / (N : ℝ)) * R) : ℝ × ℝ) =
      circleMomentum (circleOrbifoldRadius N W R) n' w' := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hW0 : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
  rw [circleMomentum_def, circleOrbifoldRadius_apply]; ext <;> field_simp

/-- Trivial $(1, 1)$ shift orbifold leaves the circle radius unchanged. -/
theorem circleOrbifoldRadius_one_one (R : ℝ) : circleOrbifoldRadius 1 1 R = R := by
  simp

/-- Composing diagonal shift orbifolds multiplies the momentum and winding orders. -/
theorem circleOrbifoldRadius_comp (N₁ W₁ N₂ W₂ : ℕ) (R : ℝ) :
    circleOrbifoldRadius N₂ W₂ (circleOrbifoldRadius N₁ W₁ R) =
      circleOrbifoldRadius (N₁ * N₂) (W₁ * W₂) R := by
  simp only [circleOrbifoldRadius_apply, Nat.cast_mul]; ring

/-- Quadratic characterization $R^2 = N / W$ of $c=1$ shift-orbifold self-duality. -/
theorem isCircleSelfDual_iff_sq (N W : ℕ) (R : ℝ) :
    IsCircleSelfDual N W R ↔ 0 < R ∧ 0 < N ∧ 0 < W ∧ R ^ 2 = (N : ℝ) / (W : ℝ) := by
  rw [isCircleSelfDual_def, circleOrbifoldRadius_apply]
  constructor <;>
    (rintro ⟨hR, hN, hW, h⟩; refine ⟨hR, hN, hW, ?_⟩
     have hR0 : R ≠ 0 := hR.ne'
     have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
     have hW0 : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
     field_simp at h ⊢; linarith)

/-- For $R > 0$ and $N, W > 0$, $c=1$ shift-orbifold self-duality holds iff $R = \sqrt{N / W}$. -/
theorem isCircleSelfDual_iff_eq_sqrt {N W : ℕ} {R : ℝ} (hR : 0 < R) (hN : 0 < N) (hW : 0 < W) :
    IsCircleSelfDual N W R ↔ R = Real.sqrt ((N : ℝ) / (W : ℝ)) := by
  rw [isCircleSelfDual_iff_sq]
  have hNW : 0 ≤ (N : ℝ) / (W : ℝ) := div_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg W)
  exact ⟨fun ⟨_, _, _, hSq⟩ ↦ by rw [← hSq, Real.sqrt_sq hR.le],
    fun hEq ↦ ⟨hR, hN, hW, by rw [hEq, Real.sq_sqrt hNW]⟩⟩

/-- At radius $R = \sqrt{k}$ ($k > 0$), the $\mathbb{Z}_k$ shift orbifold $(k, 1)$ is self-dual. -/
theorem isCircleSelfDual_sqrt_nat {k : ℕ} (hk : 0 < k) :
    IsCircleSelfDual k 1 (Real.sqrt k) := by
  rw [isCircleSelfDual_iff_eq_sqrt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)) hk Nat.one_pos]
  simp

/-- Action of `circleDefectMatrix k` on a momentum-multiple charge vector $(k n', w)^{\top}$. -/
theorem circleDefectMatrix_mulVec {k : ℝ} (hk : k ≠ 0) (n' w : ℤ) :
    circleDefectMatrix k *ᵥ ![k * (n' : ℝ), (w : ℝ)] = ![k * (w : ℝ), (n' : ℝ)] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, hk]

/-- The $2 \times 2$ $\mathbb{Z}_k$ duality defect charge matrix is an involution for $k \neq 0$. -/
theorem circleDefectMatrix_mul_self {k : ℝ} (hk : k ≠ 0) :
    circleDefectMatrix k * circleDefectMatrix k = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hk]

/-- Left-moving momentum $p_L$ at $R = \sqrt{k}$ is fixed under $(k n', w) \mapsto (k w, n')$. -/
theorem circleMomentum_sqrt_defect_fst {k : ℕ} (hk : 0 < k) (n' w : ℤ) :
    (circleMomentum (Real.sqrt k) ((k : ℤ) * w) n').1 =
      (circleMomentum (Real.sqrt k) ((k : ℤ) * n') w).1 := by
  have hk0 : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)).ne'
  have hsq : Real.sqrt k ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
  simp only [circleMomentum_fst, Int.cast_mul, Int.cast_natCast]; field_simp; rw [hsq]; ring

/-- Right-moving momentum $p_R$ at $R = \sqrt{k}$ negates under $(k n', w) \mapsto (k w, n')$. -/
theorem circleMomentum_sqrt_defect_snd {k : ℕ} (hk : 0 < k) (n' w : ℤ) :
    (circleMomentum (Real.sqrt k) ((k : ℤ) * w) n').2 =
      -(circleMomentum (Real.sqrt k) ((k : ℤ) * n') w).2 := by
  have hk0 : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)).ne'
  have hsq : Real.sqrt k ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
  simp only [circleMomentum_snd, Int.cast_mul, Int.cast_natCast]; field_simp; rw [hsq]; ring

/-- Chiral squared momenta $(p_L^2, p_R^2)$ are preserved by the defect map at $R = \sqrt{k}$. -/
theorem circleMomentum_sqrt_defect_sq {k : ℕ} (hk : 0 < k) (n' w : ℤ) :
    (circleMomentum (Real.sqrt k) ((k : ℤ) * w) n').1 ^ 2 =
        (circleMomentum (Real.sqrt k) ((k : ℤ) * n') w).1 ^ 2 ∧
      (circleMomentum (Real.sqrt k) ((k : ℤ) * w) n').2 ^ 2 =
        (circleMomentum (Real.sqrt k) ((k : ℤ) * n') w).2 ^ 2 := by
  rw [circleMomentum_sqrt_defect_fst hk, circleMomentum_sqrt_defect_snd hk, neg_sq]
  exact ⟨rfl, rfl⟩

/-! ### Tambara–Yamagami Fusion Ring $\mathrm{TY}(\mathbb{Z}_k)$ -/

/-- Coefficient of $\eta_a$ in `0 : TambaraYamagamiZ k`. -/
theorem zero_etaCoeff {k : ℕ} (a : ZMod k) :
    (0 : TambaraYamagamiZ k).etaCoeff a = 0 := Complex.zero_etaCoeff a

/-- Coefficient of $\mathcal{D}$ in `0 : TambaraYamagamiZ k`. -/
theorem zero_defectCoeff {k : ℕ} : (0 : TambaraYamagamiZ k).defectCoeff = 0 :=
  Complex.zero_defectCoeff

/-- Coefficient of $\eta_a$ in `x + y`. -/
theorem add_etaCoeff {k : ℕ} (x y : TambaraYamagamiZ k) (a : ZMod k) :
    (x + y).etaCoeff a = x.etaCoeff a + y.etaCoeff a := Complex.add_etaCoeff x y a

/-- Coefficient of $\mathcal{D}$ in `x + y`. -/
theorem add_defectCoeff {k : ℕ} (x y : TambaraYamagamiZ k) :
    (x + y).defectCoeff = x.defectCoeff + y.defectCoeff := Complex.add_defectCoeff x y

/-- Coefficient of $\eta_a$ in `-x`. -/
theorem neg_etaCoeff {k : ℕ} (x : TambaraYamagamiZ k) (a : ZMod k) :
    (-x).etaCoeff a = -x.etaCoeff a := Complex.neg_etaCoeff x a

/-- Coefficient of $\mathcal{D}$ in `-x`. -/
theorem neg_defectCoeff {k : ℕ} (x : TambaraYamagamiZ k) :
    (-x).defectCoeff = -x.defectCoeff := Complex.neg_defectCoeff x

/-- Coefficient of $\eta_a$ in `x - y`. -/
theorem sub_etaCoeff {k : ℕ} (x y : TambaraYamagamiZ k) (a : ZMod k) :
    (x - y).etaCoeff a = x.etaCoeff a - y.etaCoeff a := Complex.sub_etaCoeff x y a

/-- Coefficient of $\mathcal{D}$ in `x - y`. -/
theorem sub_defectCoeff {k : ℕ} (x y : TambaraYamagamiZ k) :
    (x - y).defectCoeff = x.defectCoeff - y.defectCoeff := Complex.sub_defectCoeff x y

/-- Coefficient of $\eta_c$ in `x * y`. -/
theorem mul_etaCoeff {k : ℕ} [NeZero k] (x y : TambaraYamagamiZ k) (c : ZMod k) :
    (x * y).etaCoeff c =
      (∑ a : ZMod k, x.etaCoeff a * y.etaCoeff (c - a)) + x.defectCoeff * y.defectCoeff :=
  Complex.mul_etaCoeff x y c

/-- Coefficient of $\mathcal{D}$ in `x * y`. -/
theorem mul_defectCoeff {k : ℕ} [NeZero k] (x y : TambaraYamagamiZ k) :
    (x * y).defectCoeff =
      (∑ a : ZMod k, x.etaCoeff a) * y.defectCoeff +
        x.defectCoeff * (∑ a : ZMod k, y.etaCoeff a) :=
  Complex.mul_defectCoeff x y

/-- The trivial symmetry line $\eta_0$ is the multiplicative identity of `TambaraYamagamiZ k`. -/
theorem tyEta_zero_eq_one {k : ℕ} : tyEta (0 : ZMod k) = 1 := Complex.tyEta_zero_eq_one

/-- Invertible $\mathbb{Z}_k$ symmetry lines multiply by $\eta_a \eta_b = \eta_{a + b}$. -/
theorem tyEta_mul_tyEta {k : ℕ} [NeZero k] (a b : ZMod k) :
    tyEta a * tyEta b = tyEta (a + b) := Complex.tyEta_mul_tyEta a b

/-- Absorptive fusion rule $\eta_a \mathcal{D} = \mathcal{D}$ in `TambaraYamagamiZ k`. -/
theorem tyEta_mul_tyDefect {k : ℕ} [NeZero k] (a : ZMod k) :
    tyEta a * tyDefect k = tyDefect k := Complex.tyEta_mul_tyDefect a

/-- Absorptive fusion rule $\mathcal{D} \eta_a = \mathcal{D}$ in `TambaraYamagamiZ k`. -/
theorem tyDefect_mul_tyEta {k : ℕ} [NeZero k] (a : ZMod k) :
    tyDefect k * tyEta a = tyDefect k := Complex.tyDefect_mul_tyEta a

/-- Self-fusion rule $\mathcal{D}^2 = \sum_{a \in \mathbb{Z}_k} \eta_a$ in `TambaraYamagamiZ k`. -/
theorem tyDefect_mul_tyDefect (k : ℕ) [NeZero k] :
    tyDefect k * tyDefect k = ∑ a : ZMod k, tyEta a := Complex.tyDefect_mul_tyDefect k

/-- For $k \ge 2$, the duality defect $\mathcal{D}$ has no multiplicative inverse in
`TambaraYamagamiZ k`. -/
theorem not_isUnit_tyDefect {k : ℕ} [NeZero k] (hk : 2 ≤ k) : ¬ IsUnit (tyDefect k) :=
  Complex.not_isUnit_tyDefect hk

/-- Ising Kramers–Wannier self-fusion rule $\sigma^2 = 1 + \epsilon$ in `TambaraYamagamiZ 2`. -/
theorem tyDefect_two_mul_self : tyDefect 2 * tyDefect 2 = 1 + tyEta (1 : ZMod 2) :=
  Complex.tyDefect_two_mul_self

/-- Spin-flip involution rule $\epsilon^2 = 1$ in `TambaraYamagamiZ 2`. -/
theorem tyEta_two_one_mul_self : tyEta (1 : ZMod 2) * tyEta (1 : ZMod 2) = 1 :=
  Complex.tyEta_two_one_mul_self

/-! ### Canonical Torus Realization of Moduli $(\tau, \rho) \in \mathbb{H} \times \mathbb{H}$ -/

/-- Canonical target-torus background $(\Lambda, B)$ realizing $(\tau, \rho) \in \mathbb{H}^2$. -/
noncomputable abbrev TorusBackground.ofModuli := Complex.TorusBackground.ofModuli

/-- Lattice entries of `TorusBackground.ofModuli`. -/
theorem TorusBackground.ofModuli_lattice_val (τ ρ : ℍ) (i j : Fin 2) :
    (TorusBackground.ofModuli τ ρ).lattice.val i j = match i, j with
      | 0, 0 => Real.sqrt (ρ.im / τ.im)
      | 0, 1 => Real.sqrt (ρ.im / τ.im) * τ.re
      | 1, 0 => 0
      | 1, 1 => Real.sqrt (ρ.im / τ.im) * τ.im :=
  Complex.TorusBackground.ofModuli_lattice_val τ ρ i j

/-- Kalb–Ramond matrix entries of `TorusBackground.ofModuli`. -/
theorem TorusBackground.ofModuli_bField (τ ρ : ℍ) (i j : Fin 2) :
    (TorusBackground.ofModuli τ ρ).bField i j = match i, j with
      | 0, 1 => ρ.re / ρ.im
      | 1, 0 => -(ρ.re / ρ.im)
      | _, _ => 0 :=
  Complex.TorusBackground.ofModuli_bField τ ρ i j

/-- Complex structure modulus of `TorusBackground.ofModuli τ ρ` is $\tau$. -/
theorem TorusBackground.ofModuli_complexModulus (τ ρ : ℍ) :
    (TorusBackground.ofModuli τ ρ).complexModulus = τ :=
  Complex.TorusBackground.ofModuli_complexModulus τ ρ

/-- Kähler modulus of `TorusBackground.ofModuli τ ρ` is $\rho$. -/
theorem TorusBackground.ofModuli_kahlerModulus (τ ρ : ℍ) :
    (TorusBackground.ofModuli τ ρ).kahlerModulus = ρ :=
  Complex.TorusBackground.ofModuli_kahlerModulus τ ρ

/-- Every moduli pair $(\tau, \rho) \in \mathbb{H} \times \mathbb{H}$ arises from a
`TorusBackground`. -/
theorem moduli_surjective :
    Function.Surjective (fun T : TorusBackground ↦ (T.complexModulus, T.kahlerModulus)) :=
  Complex.moduli_surjective

/-! ### Torus Shift Orbifold and Transformation of $(\tau, \rho)$ -/

/-- The Gram matrix $G = \Lambda^{\top} \Lambda$ is symmetric. -/
theorem TorusBackground.transpose_gramMatrix (T : TorusBackground) :
    T.gramMatrix.transpose = T.gramMatrix :=
  Complex.TorusBackground.transpose_gramMatrix T

/-- The pullback Kalb–Ramond matrix $\Lambda^{\top} B \Lambda$ is skew-symmetric. -/
theorem TorusBackground.transpose_pullbackBField (T : TorusBackground) :
    T.pullbackBField.transpose = -T.pullbackBField :=
  Complex.TorusBackground.transpose_pullbackBField T

/-- The $2 \times 2$ antisymmetric pullback matrix $\Lambda^{\top} B \Lambda$ has entries
$\begin{pmatrix} 0 & b \\ -b & 0 \end{pmatrix}$ where $b = (\Lambda^{\top} B \Lambda)_{01}$. -/
theorem TorusBackground.pullbackBField_apply_fin_two (T : TorusBackground) (i j : Fin 2) :
    T.pullbackBField i j =
      match i, j with
      | 0, 0 => 0
      | 0, 1 => T.bFlux
      | 1, 0 => -T.bFlux
      | 1, 1 => 0 :=
  Complex.TorusBackground.pullbackBField_apply_fin_two T i j

section ShiftOrbifold

variable (T : TorusBackground) (N₁ N₂ W₁ W₂ : ℕ)
  (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂)

/-- Diagonal scaling of `gramMatrix 0 0` under `TorusBackground.shiftOrbifold`. -/
theorem TorusBackground.shiftOrbifold_gramMatrix_zero_zero :
    (T.shiftOrbifold N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).gramMatrix 0 0 =
      ((W₁ : ℝ) / (N₁ : ℝ)) ^ 2 * T.gramMatrix 0 0 := by
  simp [TorusBackground.gramMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Off-diagonal scaling of `gramMatrix 0 1` under `TorusBackground.shiftOrbifold`. -/
theorem TorusBackground.shiftOrbifold_gramMatrix_zero_one :
    (T.shiftOrbifold N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).gramMatrix 0 1 =
      ((W₁ : ℝ) / (N₁ : ℝ)) * ((W₂ : ℝ) / (N₂ : ℝ)) * T.gramMatrix 0 1 := by
  simp [TorusBackground.gramMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Diagonal scaling of `gramMatrix 1 1` under `TorusBackground.shiftOrbifold`. -/
theorem TorusBackground.shiftOrbifold_gramMatrix_one_one :
    (T.shiftOrbifold N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).gramMatrix 1 1 =
      ((W₂ : ℝ) / (N₂ : ℝ)) ^ 2 * T.gramMatrix 1 1 := by
  simp [TorusBackground.gramMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Scaling of $\det G$ under `TorusBackground.shiftOrbifold`. -/
theorem TorusBackground.shiftOrbifold_det_gramMatrix :
    (T.shiftOrbifold N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).gramMatrix.det =
      (((W₁ : ℝ) * (W₂ : ℝ)) / ((N₁ : ℝ) * (N₂ : ℝ))) ^ 2 * T.gramMatrix.det := by
  rw [TorusBackground.det_gramMatrix, TorusBackground.det_gramMatrix,
    TorusBackground.shiftOrbifold_lattice, Units.val_mul, Matrix.det_mul, orbifoldColumnScale_val,
    Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Scaling of $\sqrt{\det G}$ under `TorusBackground.shiftOrbifold`. -/
theorem TorusBackground.shiftOrbifold_sqrt_det_gramMatrix :
    Real.sqrt (T.shiftOrbifold N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).gramMatrix.det =
      (((W₁ : ℝ) * (W₂ : ℝ)) / ((N₁ : ℝ) * (N₂ : ℝ))) * Real.sqrt T.gramMatrix.det := by
  have hc : 0 ≤ ((W₁ : ℝ) * (W₂ : ℝ)) / ((N₁ : ℝ) * (N₂ : ℝ)) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg W₁) (Nat.cast_nonneg W₂))
      (mul_nonneg (Nat.cast_nonneg N₁) (Nat.cast_nonneg N₂))
  rw [T.shiftOrbifold_det_gramMatrix N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]

/-- Scaling of the antisymmetric pullback flux $b$ under `TorusBackground.shiftOrbifold`. -/
theorem TorusBackground.shiftOrbifold_bFlux :
    (T.shiftOrbifold N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).bFlux =
      (((W₁ : ℝ) * (W₂ : ℝ)) / ((N₁ : ℝ) * (N₂ : ℝ))) * T.bFlux := by
  simp [TorusBackground.pullbackBField_def, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Complex-valued transformation $\tau' = \frac{N_1 W_2}{N_2 W_1} \tau$ under `shiftOrbifold`. -/
theorem shiftOrbifold_complexModulus_coe :
    (((T.shiftOrbifold N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).complexModulus : ℍ) : ℂ) =
      ((((N₁ : ℝ) * (W₂ : ℝ)) / ((N₂ : ℝ) * (W₁ : ℝ)) : ℝ) : ℂ) * (T.complexModulus : ℂ) := by
  have hN₁0 : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁.ne'
  have hN₂0 : (N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₂.ne'
  have hW₁0 : (W₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW₁.ne'
  have hW₂0 : (W₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW₂.ne'
  have hG00 : T.gramMatrix 0 0 ≠ 0 := T.gramMatrix_zero_zero_pos.ne'
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, TorusBackground.complexModulus_re,
      TorusBackground.complexModulus_im, T.shiftOrbifold_gramMatrix_zero_one,
      T.shiftOrbifold_gramMatrix_zero_zero, T.shiftOrbifold_sqrt_det_gramMatrix, zero_mul,
      sub_zero, add_zero] <;> field_simp

/-- Complex-valued transformation $\rho' = \frac{W_1 W_2}{N_1 N_2} \rho$ under `shiftOrbifold`. -/
theorem shiftOrbifold_kahlerModulus_coe :
    (((T.shiftOrbifold N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).kahlerModulus : ℍ) : ℂ) =
      ((((W₁ : ℝ) * (W₂ : ℝ)) / ((N₁ : ℝ) * (N₂ : ℝ)) : ℝ) : ℂ) * (T.kahlerModulus : ℂ) := by
  rw [TorusBackground.coe_kahlerModulus, TorusBackground.coe_kahlerModulus,
    T.shiftOrbifold_bFlux, T.shiftOrbifold_sqrt_det_gramMatrix]
  push_cast; ring

/-- Shift orbifold of a $c=2$ torus background transforms $(\tau, \rho) \in \mathbb{H}^2$ via
`orbifoldModuli`. -/
theorem prop_3_1 :
    ((T.shiftOrbifold N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).complexModulus,
      (T.shiftOrbifold N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂).kahlerModulus) =
      orbifoldModuli N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ (T.complexModulus, T.kahlerModulus) := by
  ext1
  · exact UpperHalfPlane.coe_injective (by rw [shiftOrbifold_complexModulus_coe,
      coe_orbifoldModuli_fst])
  · exact UpperHalfPlane.coe_injective (by rw [shiftOrbifold_kahlerModulus_coe,
      coe_orbifoldModuli_snd])

end ShiftOrbifold

end Papers.arxiv_2412_01319

end
