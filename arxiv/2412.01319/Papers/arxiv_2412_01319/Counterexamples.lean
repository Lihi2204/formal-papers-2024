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

public import Papers.arxiv_2412_01319.Defs
public import Papers.arxiv_2412_01319.QuadraticCharacterization
public import Papers.arxiv_2412_01319.QuadraticEquations
public import Papers.arxiv_2412_01319.SolutionBounds

import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho

/-!
# Joint Non-Vacuity ($B \neq 0$) and Source Discrepancy Counterexamples

Concrete $B \neq 0$ joint non-vacuity across all four $(m, i) \in (\mathbb{Z}/2\mathbb{Z})^2$ types
and genuine-carrier counterexamples to `arXiv:2412.01319v1` under standard Lean axioms:
* `Furuta2411.tex:284-287`: moduli omit $i$ (`im = 0`).
* `Furuta2411.tex:407`: $(1, 2)$ entry $-c$ breaks $\eta$-preservation.
* `Furuta2411.tex:504`: printed $\beta' = z_0$ instead of $z'_0$ fails.
* `Furuta2411.tex:758-765`: type-$(0, 1)$ formulas fail at
  $\tau = \frac{1}{3} + \frac{2\sqrt{2}}{3}i, \rho = i$, $p = q = 1$.
* `Furuta2411.tex:782-783, 803-810`:
  swapped sides at $(\tau, \rho) = (i, 2i)$ and $w_0, w'_0$ fail at $(p, q, t) = (2, 1, 0)$,
  $(2, 1, 1, 1)$.
* `Furuta2411.tex:881-893` (Section 3.3): $(1, 1)$ fails at $\omega$; $(1, 1), (2, 1), (1, 2)$
  fail at $\alpha$.
* `Furuta2411.tex:917, 931, 934` (Section 4): $t \neq \sqrt{3}/2$ fails at $t = 1/2$;
  Equations (4.1) and (4.4) omit squares on $N_1 W_2$ and $W_1 W_2$.
-/

public section

namespace Papers.arxiv_2412_01319

open Complex Matrix UpperHalfPlane
open scoped MatrixGroups Matrix.SpecialLinearGroup UpperHalfPlane

private theorem norm_sq_ofReal_add_I (a b : ℝ) :
    ‖((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]

private theorem not_isIntReal_div_nat {r : ℝ} {a : ℤ} {b : ℕ} (hb : 0 < b)
    (hndvd : ¬ (b : ℤ) ∣ a) (hr : r = (a : ℝ) / (b : ℝ)) (hi : IsIntReal r) : False := by
  rw [hr, isIntReal_iff] at hi; rcases hi with ⟨k, hk⟩
  have hmul : k * (b : ℤ) = a := by
    exact_mod_cast (show (k : ℝ) * (b : ℝ) = (a : ℝ) by
      rw [hk, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hb.ne')])
  exact hndvd ⟨k, by linarith⟩

/-! ### Non-Degenerate $B \neq 0$ Torus Backgrounds and Joint Non-Vacuity -/

/-- Concrete $B \neq 0$ background realizing $(\tau, \rho) = (2i, \frac{1}{2} + 2i)$, $b = 1/2$. -/
noncomputable def torusBgTwoIAndHalf : TorusBackground where
  lattice :=
    { val := Matrix.diagonal ![1, 2]
      inv := Matrix.diagonal ![1, 1 / 2]
      val_inv := by ext i j; fin_cases i <;> fin_cases j <;> norm_num
      inv_val := by ext i j; fin_cases i <;> fin_cases j <;> norm_num }
  bField := Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 / 4 | 1, 0 => -(1 / 4) | _, _ => 0
  transpose_bField := by ext i j; fin_cases i <;> fin_cases j <;> norm_num

@[simp] theorem torusBgTwoIAndHalf_lattice_val :
    torusBgTwoIAndHalf.lattice.val = Matrix.diagonal ![1, 2] := by rfl
@[simp] theorem torusBgTwoIAndHalf_bField_apply (i j : Fin 2) :
    torusBgTwoIAndHalf.bField i j =
      match i, j with | 0, 1 => 1 / 4 | 1, 0 => -(1 / 4) | _, _ => 0 := by rfl

/-- The Kalb–Ramond matrix of `torusBgTwoIAndHalf` is nonzero. -/
theorem torusBgTwoIAndHalf_bField_ne_zero : torusBgTwoIAndHalf.bField ≠ 0 := fun h ↦ by
  have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h; norm_num at h01

/-- The pullback flux parameter of `torusBgTwoIAndHalf` equals $1/2$. -/
theorem torusBgTwoIAndHalf_bFlux : torusBgTwoIAndHalf.bFlux = 1 / 2 := by
  simp [TorusBackground.pullbackBField_def, Matrix.mul_apply, Fin.sum_univ_two]; norm_num

/-- Complex and Kähler moduli of `torusBgTwoIAndHalf`: $(2i, \frac{1}{2} + 2i)$. -/
theorem torusBgTwoIAndHalf_moduli :
    (torusBgTwoIAndHalf.complexModulus : ℂ) = ((0 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I ∧
      (torusBgTwoIAndHalf.kahlerModulus : ℂ) =
        ((1 / 2 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I := by
  have hg00 : torusBgTwoIAndHalf.gramMatrix 0 0 = 1 := by
    simp [TorusBackground.gramMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
  have hg01 : torusBgTwoIAndHalf.gramMatrix 0 1 = 0 := by
    simp [TorusBackground.gramMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
  have hsqrt : Real.sqrt torusBgTwoIAndHalf.gramMatrix.det = 2 := by
    have hdet : torusBgTwoIAndHalf.gramMatrix.det = 4 := by
      rw [TorusBackground.det_gramMatrix, torusBgTwoIAndHalf_lattice_val, Matrix.det_diagonal]
      norm_num [Fin.prod_univ_two]
    rw [hdet, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨by rw [TorusBackground.coe_complexModulus, hg00, hg01, hsqrt]; push_cast; ring,
    by rw [TorusBackground.coe_kahlerModulus, torusBgTwoIAndHalf_bFlux, hsqrt]⟩

private theorem torusBgTwoIAndHalf_quad_setup :
    (torusBgTwoIAndHalf.complexModulus : ℂ).re = 0 ∧
      (torusBgTwoIAndHalf.kahlerModulus : ℂ).re = 1 / 2 ∧
      ‖(torusBgTwoIAndHalf.complexModulus : ℂ)‖ ^ 2 = 4 ∧
      quadEqTau00 1 2 2 1 (torusBgTwoIAndHalf.complexModulus : ℂ) 0 1 ∧
      quadEqRho00 1 2 2 1 (torusBgTwoIAndHalf.kahlerModulus : ℂ) 1 0 := by
  obtain ⟨hτ, hρ⟩ := torusBgTwoIAndHalf_moduli
  have hreτ : (torusBgTwoIAndHalf.complexModulus : ℂ).re = 0 := by rw [hτ]; simp
  have hreρ : (torusBgTwoIAndHalf.kahlerModulus : ℂ).re = 1 / 2 := by rw [hρ]; simp
  have hnormτ : ‖(torusBgTwoIAndHalf.complexModulus : ℂ)‖ ^ 2 = 4 := by
    rw [hτ, norm_sq_ofReal_add_I]; norm_num
  exact ⟨hreτ, hreρ, hnormτ, by rw [quadEqTau00_iff, hnormτ, hreτ]; norm_num,
    by rw [quadEqRho00_iff, hreρ]; norm_num⟩

/-- Concrete $B \neq 0$ background realizing $(\tau, \rho) = (\frac{1}{2} + i, 1 + 2i)$, $b = 1$. -/
noncomputable def torusBgHalfIAndTwoI : TorusBackground where
  lattice :=
    { val := Matrix.of fun i j ↦
        match i, j with | 0, 0 => 1 | 0, 1 => -(1 / 2) | 1, 0 => 1 | 1, 1 => 3 / 2
      inv := Matrix.of fun i j ↦
        match i, j with | 0, 0 => 3 / 4 | 0, 1 => 1 / 4 | 1, 0 => -(1 / 2) | 1, 1 => 1 / 2
      val_inv := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
      inv_val := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num }
  bField := Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 / 2 | 1, 0 => -(1 / 2) | _, _ => 0
  transpose_bField := by ext i j; fin_cases i <;> fin_cases j <;> norm_num

@[simp] theorem torusBgHalfIAndTwoI_lattice_val (i j : Fin 2) :
    torusBgHalfIAndTwoI.lattice.val i j =
      match i, j with | 0, 0 => 1 | 0, 1 => -(1 / 2) | 1, 0 => 1 | 1, 1 => 3 / 2 := by rfl
@[simp] theorem torusBgHalfIAndTwoI_bField_apply (i j : Fin 2) :
    torusBgHalfIAndTwoI.bField i j =
      match i, j with | 0, 1 => 1 / 2 | 1, 0 => -(1 / 2) | _, _ => 0 := by rfl

/-- The Kalb–Ramond matrix of `torusBgHalfIAndTwoI` is nonzero. -/
theorem torusBgHalfIAndTwoI_bField_ne_zero : torusBgHalfIAndTwoI.bField ≠ 0 := fun h ↦ by
  have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h; norm_num at h01

/-- The pullback flux parameter of `torusBgHalfIAndTwoI` equals $1$. -/
theorem torusBgHalfIAndTwoI_bFlux : torusBgHalfIAndTwoI.bFlux = 1 := by
  simp [TorusBackground.pullbackBField_def, Matrix.mul_apply, Fin.sum_univ_two]; norm_num

/-- Complex and Kähler moduli of `torusBgHalfIAndTwoI`: $(\frac{1}{2} + i, 1 + 2i)$. -/
theorem torusBgHalfIAndTwoI_moduli :
    (torusBgHalfIAndTwoI.complexModulus : ℂ) = ((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I ∧
      (torusBgHalfIAndTwoI.kahlerModulus : ℂ) = ((1 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I := by
  have hg00 : torusBgHalfIAndTwoI.gramMatrix 0 0 = 2 := by
    simp [TorusBackground.gramMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hg01 : torusBgHalfIAndTwoI.gramMatrix 0 1 = 1 := by
    simp [TorusBackground.gramMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hsqrt : Real.sqrt torusBgHalfIAndTwoI.gramMatrix.det = 2 := by
    have hdet : torusBgHalfIAndTwoI.gramMatrix.det = 4 := by
      rw [TorusBackground.det_gramMatrix, Matrix.det_fin_two]
      simp only [torusBgHalfIAndTwoI_lattice_val]; norm_num
    rw [hdet, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨by rw [TorusBackground.coe_complexModulus, hg00, hg01, hsqrt]; push_cast; ring,
    by rw [TorusBackground.coe_kahlerModulus, torusBgHalfIAndTwoI_bFlux, hsqrt]⟩

private theorem torusBgHalfIAndTwoI_quad_setup :
    (2 : ℂ) * (torusBgHalfIAndTwoI.complexModulus : ℂ) =
        (1 : ℂ) * (torusBgHalfIAndTwoI.kahlerModulus : ℂ) + (0 : ℂ) ∧
      (torusBgHalfIAndTwoI.complexModulus : ℂ).re = 1 / 2 ∧
      (torusBgHalfIAndTwoI.kahlerModulus : ℂ).re = 1 ∧
      quadEqTauScaled 2 1 2 1 1 1 (torusBgHalfIAndTwoI.complexModulus : ℂ) 1 0 ∧
      quadEqRhoScaled 2 1 2 1 1 1 (torusBgHalfIAndTwoI.kahlerModulus : ℂ) 1 0 := by
  obtain ⟨hτ, hρ⟩ := torusBgHalfIAndTwoI_moduli
  exact ⟨by rw [hτ, hρ]; push_cast; ring, by rw [hτ]; simp, by rw [hρ]; simp,
    by rw [quadEqTauScaled_iff]; norm_num, by rw [quadEqRhoScaled_iff]; norm_num⟩

/-- Joint non-vacuity of type-$(0, 0)$ self-duality on $B \neq 0$ at $(1, 2, 2, 1)$ via $(S, 1)$. -/
theorem nonvacuity_bField_ne_zero_type00 :
    let T := torusBgTwoIAndHalf
    let h1 : 0 < (1 : ℕ) := Nat.one_pos; let h2 : 0 < (2 : ℕ) := Nat.zero_lt_two
    T.bField ≠ 0 ∧ T.bFlux ≠ 0 ∧ (T.shiftOrbifold 1 2 2 1 h1 h2 h2 h1).bField ≠ 0 ∧
      IsSelfDualModuli 0 0 1 2 2 1 h1 h2 h2 h1 (T.complexModulus, T.kahlerModulus) ∧
      orbifoldModuli 1 2 2 1 h1 h2 h2 h1 (T.complexModulus, T.kahlerModulus) =
        tDualityModuli 0 0 ModularGroup.S 1 (T.complexModulus, T.kahlerModulus) ∧
      quadEqTau00 1 2 2 1 (T.complexModulus : ℂ) 0 1 ∧
      quadEqRho00 1 2 2 1 (T.kahlerModulus : ℂ) 1 0 ∧
      IsIntReal (z0Type00 1 2 2 1 (T.complexModulus : ℂ) 1) ∧
      IsIntReal (w0Type00 1 2 2 1 (T.complexModulus : ℂ) 0 1) ∧
      IsIntReal (z0PrimeType00 1 2 2 1 (T.kahlerModulus : ℂ) 0) ∧
      IsIntReal (w0PrimeType00 1 2 2 1 (T.kahlerModulus : ℂ) 1 0) := by
  intro T h1 h2
  obtain ⟨hτ, hρ⟩ := torusBgTwoIAndHalf_moduli
  obtain ⟨hreτ, hreρ, hnormτ, hqτ, hqρ⟩ := torusBgTwoIAndHalf_quad_setup
  have hz : IsIntReal (z0Type00 1 2 2 1 (T.complexModulus : ℂ) 1) :=
    (isIntReal_iff _).mpr ⟨-1, by rw [z0Type00_apply, hnormτ]; norm_num⟩
  have hw : IsIntReal (w0Type00 1 2 2 1 (T.complexModulus : ℂ) 0 1) :=
    (isIntReal_iff _).mpr ⟨0, by rw [w0Type00_apply, hreτ]; norm_num⟩
  have hz' : IsIntReal (z0PrimeType00 1 2 2 1 (T.kahlerModulus : ℂ) 0) :=
    (isIntReal_iff _).mpr ⟨0, by simp⟩
  have hw' : IsIntReal (w0PrimeType00 1 2 2 1 (T.kahlerModulus : ℂ) 1 0) :=
    (isIntReal_iff _).mpr ⟨1, by rw [w0PrimeType00_apply, hreρ]; norm_num⟩
  have hact : orbifoldModuli 1 2 2 1 h1 h2 h2 h1 (T.complexModulus, T.kahlerModulus) =
      tDualityModuli 0 0 ModularGroup.S 1 (T.complexModulus, T.kahlerModulus) := by
    simp only [tDualityModuli_apply, applyZ2Moduli_zero_zero, one_smul, Prod.ext_iff,
      UpperHalfPlane.ext_iff, coe_orbifoldModuli_fst, coe_orbifoldModuli_snd,
      ModularGroup.coe_S_smul]
    dsimp only [T]; rw [hτ, hρ]; refine ⟨?_, by push_cast; ring⟩
    rw [eq_div_iff (by intro h; have := congr_arg Complex.im h; simp at this)]
    apply Complex.ext <;> simp
  exact ⟨torusBgTwoIAndHalf_bField_ne_zero, by rw [torusBgTwoIAndHalf_bFlux]; norm_num,
    by simpa using torusBgTwoIAndHalf_bField_ne_zero,
    (thm_3_1 1 2 2 1 h1 h2 h2 h1 T.complexModulus T.kahlerModulus).mpr
      ⟨0, 1, 1, 0, hqτ, hqρ, hz, hw, hz', hw'⟩, hact, hqτ, hqρ, hz, hw, hz', hw'⟩

/-- Joint non-vacuity of type-$(0, 1)$ self-duality on $B \neq 0$ at $(1, 2, 2, 1)$ via $(S, T)$. -/
theorem nonvacuity_bField_ne_zero_type01 :
    let T := torusBgTwoIAndHalf
    let h1 : 0 < (1 : ℕ) := Nat.one_pos; let h2 : 0 < (2 : ℕ) := Nat.zero_lt_two
    T.bField ≠ 0 ∧ T.bFlux ≠ 0 ∧ (T.shiftOrbifold 1 2 2 1 h1 h2 h2 h1).bField ≠ 0 ∧
      IsSelfDualModuli 0 1 1 2 2 1 h1 h2 h2 h1 (T.complexModulus, T.kahlerModulus) ∧
      orbifoldModuli 1 2 2 1 h1 h2 h2 h1 (T.complexModulus, T.kahlerModulus) =
        tDualityModuli 0 1 ModularGroup.S ModularGroup.T (T.complexModulus, T.kahlerModulus) ∧
      quadEqTau00 1 2 2 1 (T.complexModulus : ℂ) 0 1 ∧
      quadEqRho00 1 2 2 1 (T.kahlerModulus : ℂ) 1 0 ∧
      IsIntReal (z0Type01 1 2 2 1 (T.complexModulus : ℂ) 0 1) ∧
      IsIntReal (w0Type01 1 2 2 1 0) ∧
      IsIntReal (z0PrimeType01 1 2 2 1 (T.kahlerModulus : ℂ) 1 0) ∧
      IsIntReal (w0PrimeType01 1 2 2 1 1) := by
  intro T h1 h2
  obtain ⟨hτ, hρ⟩ := torusBgTwoIAndHalf_moduli
  obtain ⟨_, hreρ, hnormτ, hqτ, hqρ⟩ := torusBgTwoIAndHalf_quad_setup
  have hz : IsIntReal (z0Type01 1 2 2 1 (T.complexModulus : ℂ) 0 1) :=
    (isIntReal_iff _).mpr ⟨-1, by rw [z0Type01_apply, hnormτ]; norm_num⟩
  have hw : IsIntReal (w0Type01 1 2 2 1 0) := (isIntReal_iff _).mpr ⟨0, by simp⟩
  have hz' : IsIntReal (z0PrimeType01 1 2 2 1 (T.kahlerModulus : ℂ) 1 0) :=
    (isIntReal_iff _).mpr ⟨1, by rw [z0PrimeType01_apply, hreρ]; norm_num⟩
  have hw' : IsIntReal (w0PrimeType01 1 2 2 1 1) := (isIntReal_iff _).mpr ⟨1, by simp⟩
  have hact : orbifoldModuli 1 2 2 1 h1 h2 h2 h1 (T.complexModulus, T.kahlerModulus) =
      tDualityModuli 0 1 ModularGroup.S ModularGroup.T (T.complexModulus, T.kahlerModulus) := by
    simp only [tDualityModuli_apply, applyZ2Moduli_zero_one, invertModuli_fst, invertModuli_snd,
      Prod.ext_iff, UpperHalfPlane.ext_iff, coe_orbifoldModuli_fst, coe_orbifoldModuli_snd,
      ModularGroup.coe_S_smul, ModularGroup.coe_T_smul, UpperHalfPlane.coe_J_smul]
    dsimp only [T]; rw [hτ, hρ]; refine ⟨?_, by apply Complex.ext <;> simp; norm_num⟩
    rw [eq_div_iff (by intro h; have := congr_arg Complex.im h; simp at this)]
    apply Complex.ext <;> simp
  exact ⟨torusBgTwoIAndHalf_bField_ne_zero, by rw [torusBgTwoIAndHalf_bFlux]; norm_num,
    by simpa using torusBgTwoIAndHalf_bField_ne_zero,
    (thm_3_3 1 2 2 1 h1 h2 h2 h1 T.complexModulus T.kahlerModulus).mpr
      ⟨0, 1, 1, 0, hqτ, hqρ, hz, hw, hz', hw'⟩, hact, hqτ, hqρ, hz, hw, hz', hw'⟩

/-- Joint non-vacuity of type-$(1, 0)$ self-duality on $B \neq 0$ at $(2, 1, 1, 1)$ via $(1, 1)$. -/
theorem nonvacuity_bField_ne_zero_type10 :
    let T := torusBgHalfIAndTwoI
    let h1 : 0 < (1 : ℕ) := Nat.one_pos; let h2 : 0 < (2 : ℕ) := Nat.zero_lt_two
    T.bField ≠ 0 ∧ T.bFlux ≠ 0 ∧ (T.shiftOrbifold 2 1 1 1 h2 h1 h1 h1).bField ≠ 0 ∧
      (2 : ℂ) * (T.complexModulus : ℂ) = (1 : ℂ) * (T.kahlerModulus : ℂ) + (0 : ℂ) ∧
      IsSelfDualModuli 1 0 2 1 1 1 h2 h1 h1 h1 (T.complexModulus, T.kahlerModulus) ∧
      orbifoldModuli 2 1 1 1 h2 h1 h1 h1 (T.complexModulus, T.kahlerModulus) =
        tDualityModuli 1 0 1 1 (T.complexModulus, T.kahlerModulus) ∧
      quadEqTauScaled 2 1 2 1 1 1 (T.complexModulus : ℂ) 1 0 ∧
      quadEqRhoScaled 2 1 2 1 1 1 (T.kahlerModulus : ℂ) 1 0 ∧
      IsIntReal (z0Type10 2 1 0 2 1 1 1 (T.complexModulus : ℂ) 1 0) ∧
      IsIntReal (w0Type10 2 1 0 2 1 1 1 (T.kahlerModulus : ℂ) 1 0) ∧
      IsIntReal (z0PrimeType10 2 1 0 2 1 1 1 (T.kahlerModulus : ℂ) 1 0) ∧
      IsIntReal (w0PrimeType10 2 1 0 2 1 1 1 (T.complexModulus : ℂ) 1 0) := by
  intro T h1 h2
  obtain ⟨hτ, hρ⟩ := torusBgHalfIAndTwoI_moduli
  obtain ⟨hrel, _, _, hqτ, hqρ⟩ := torusBgHalfIAndTwoI_quad_setup
  have hz : IsIntReal (z0Type10 2 1 0 2 1 1 1 (T.complexModulus : ℂ) 1 0) :=
    (isIntReal_iff _).mpr ⟨0, by simp⟩
  have hw : IsIntReal (w0Type10 2 1 0 2 1 1 1 (T.kahlerModulus : ℂ) 1 0) :=
    (isIntReal_iff _).mpr ⟨1, by simp⟩
  have hz' : IsIntReal (z0PrimeType10 2 1 0 2 1 1 1 (T.kahlerModulus : ℂ) 1 0) :=
    (isIntReal_iff _).mpr ⟨0, by simp⟩
  have hw' : IsIntReal (w0PrimeType10 2 1 0 2 1 1 1 (T.complexModulus : ℂ) 1 0) :=
    (isIntReal_iff _).mpr ⟨1, by simp⟩
  have hact : orbifoldModuli 2 1 1 1 h2 h1 h1 h1 (T.complexModulus, T.kahlerModulus) =
      tDualityModuli 1 0 1 1 (T.complexModulus, T.kahlerModulus) := by
    simp only [tDualityModuli_apply, applyZ2Moduli_one_zero, mirrorModuli_fst, mirrorModuli_snd,
      one_smul, Prod.ext_iff, UpperHalfPlane.ext_iff, coe_orbifoldModuli_fst,
      coe_orbifoldModuli_snd]
    dsimp only [T]; rw [hτ, hρ]; constructor <;> push_cast <;> ring
  exact ⟨torusBgHalfIAndTwoI_bField_ne_zero, by rw [torusBgHalfIAndTwoI_bFlux]; norm_num,
    by simpa using torusBgHalfIAndTwoI_bField_ne_zero, hrel,
    (thm_3_2 2 1 0 (by norm_num) (by norm_num) 2 1 1 1 h2 h1 h1 h1
      T.complexModulus T.kahlerModulus (by simpa using hrel)).mpr
      ⟨1, 0, 1, 0, hqτ, hqρ, hz, hw, hz', hw'⟩, hact, hqτ, hqρ, hz, hw, hz', hw'⟩

/-- Joint non-vacuity of type-$(1, 1)$ on $B \neq 0$ at $(2, 1, 1, 1)$ via $(T^2, T)$. -/
theorem nonvacuity_bField_ne_zero_type11 :
    let T := torusBgHalfIAndTwoI
    let h1 : 0 < (1 : ℕ) := Nat.one_pos; let h2 : 0 < (2 : ℕ) := Nat.zero_lt_two
    T.bField ≠ 0 ∧ T.bFlux ≠ 0 ∧ (T.shiftOrbifold 2 1 1 1 h2 h1 h1 h1).bField ≠ 0 ∧
      (2 : ℂ) * (T.complexModulus : ℂ) = (1 : ℂ) * (T.kahlerModulus : ℂ) + (0 : ℂ) ∧
      IsSelfDualModuli 1 1 2 1 1 1 h2 h1 h1 h1 (T.complexModulus, T.kahlerModulus) ∧
      orbifoldModuli 2 1 1 1 h2 h1 h1 h1 (T.complexModulus, T.kahlerModulus) =
        tDualityModuli 1 1 (ModularGroup.T ^ (2 : ℤ)) ModularGroup.T
          (T.complexModulus, T.kahlerModulus) ∧
      quadEqTauScaled 2 1 2 1 1 1 (T.complexModulus : ℂ) 1 0 ∧
      quadEqRhoScaled 2 1 2 1 1 1 (T.kahlerModulus : ℂ) 1 0 ∧
      IsIntReal (z0Type11 2 1 0 2 1 1 1 (T.complexModulus : ℂ) (T.kahlerModulus : ℂ) 1 0) ∧
      IsIntReal (w0Type11 2 1 0 2 1 1 1 1 0) ∧
      IsIntReal
        (z0PrimeType11 2 1 0 2 1 1 1 (T.complexModulus : ℂ) (T.kahlerModulus : ℂ) 1 0) ∧
      IsIntReal (w0PrimeType11 2 1 0 2 1 1 1 1 0) := by
  intro T h1 h2
  obtain ⟨hτ, hρ⟩ := torusBgHalfIAndTwoI_moduli
  obtain ⟨hrel, hreτ, hreρ, hqτ, hqρ⟩ := torusBgHalfIAndTwoI_quad_setup
  have hz : IsIntReal (z0Type11 2 1 0 2 1 1 1 (T.complexModulus : ℂ)
      (T.kahlerModulus : ℂ) 1 0) :=
    (isIntReal_iff _).mpr ⟨2, by rw [z0Type11_apply, hreρ]; norm_num⟩
  have hw : IsIntReal (w0Type11 2 1 0 2 1 1 1 1 0) := (isIntReal_iff _).mpr ⟨1, by simp⟩
  have hz' : IsIntReal (z0PrimeType11 2 1 0 2 1 1 1 (T.complexModulus : ℂ)
      (T.kahlerModulus : ℂ) 1 0) :=
    (isIntReal_iff _).mpr ⟨1, by rw [z0PrimeType11_apply, hreτ]; norm_num⟩
  have hw' : IsIntReal (w0PrimeType11 2 1 0 2 1 1 1 1 0) := (isIntReal_iff _).mpr ⟨1, by simp⟩
  have hact : orbifoldModuli 2 1 1 1 h2 h1 h1 h1 (T.complexModulus, T.kahlerModulus) =
      tDualityModuli 1 1 (ModularGroup.T ^ (2 : ℤ)) ModularGroup.T
        (T.complexModulus, T.kahlerModulus) := by
    simp only [tDualityModuli_apply, applyZ2Moduli_one_one, invertModuli_fst, invertModuli_snd,
      mirrorModuli_fst, mirrorModuli_snd, Prod.ext_iff, UpperHalfPlane.ext_iff,
      coe_orbifoldModuli_fst, coe_orbifoldModuli_snd, ModularGroup.coe_T_zpow_smul_eq,
      ModularGroup.coe_T_smul, UpperHalfPlane.coe_J_smul]
    dsimp only [T]; rw [hτ, hρ]
    refine ⟨by apply Complex.ext <;> simp; norm_num, by apply Complex.ext <;> simp; norm_num⟩
  exact ⟨torusBgHalfIAndTwoI_bField_ne_zero, by rw [torusBgHalfIAndTwoI_bFlux]; norm_num,
    by simpa using torusBgHalfIAndTwoI_bField_ne_zero, hrel,
    (thm_3_4 2 1 0 (by norm_num) (by norm_num) 2 1 1 1 h2 h1 h1 h1
      T.complexModulus T.kahlerModulus (by simpa using hrel)).mpr
      ⟨1, 0, 1, 0, hqτ, hqρ, hz, hw, hz', hw'⟩, hact, hqτ, hqρ, hz, hw, hz', hw'⟩

/-! ### Counterexamples to Printed Moduli and Matrix Formulas -/

/-- Standard $B = 0$ unit square torus background $\Lambda = I_2, B = 0$. -/
noncomputable def standardUnitTorusBackground : TorusBackground where
  lattice := 1; bField := 0; transpose_bField := by simp

@[simp] theorem standardUnitTorusBackground_lattice :
    standardUnitTorusBackground.lattice = 1 := by rfl
@[simp] theorem standardUnitTorusBackground_bField :
    standardUnitTorusBackground.bField = 0 := by rfl

/-- On $\Lambda = I_2, B = 0$, printed moduli without $i$ evaluate to $1$ with `im = 0`,
violating $\mathrm{Im}\,\tau > 0$ and $\mathrm{Im}\,\rho > 0$. -/
theorem counterexample_eq_3_2_not_upperHalfPlane :
    let T := standardUnitTorusBackground
    let tauPrinted : ℂ := ((T.gramMatrix 0 1 / T.gramMatrix 0 0 +
      Real.sqrt T.gramMatrix.det / T.gramMatrix 0 0 : ℝ) : ℂ)
    let rhoPrinted : ℂ := ((T.bFlux + Real.sqrt T.gramMatrix.det : ℝ) : ℂ)
    tauPrinted = 1 ∧ rhoPrinted = 1 ∧ tauPrinted.im = 0 ∧ rhoPrinted.im = 0 ∧
      0 < T.complexModulus.im ∧ 0 < T.kahlerModulus.im := by
  intro T tauPrinted rhoPrinted
  have hG : T.gramMatrix = 1 := by simp [T, TorusBackground.gramMatrix_def]
  have hb : T.bFlux = 0 := by
    simp [T, TorusBackground.pullbackBField_def]
  exact ⟨by dsimp only [tauPrinted]; rw [hG]; simp, by dsimp only [rhoPrinted]; rw [hb, hG]; simp,
    by simp [tauPrinted], by simp [rhoPrinted], T.complexModulus.im_pos, T.kahlerModulus.im_pos⟩

/-- At $(g, g') = (1, S)$, the printed $4 \times 4$ matrix with $-g_{10}$ at entry $(1, 2)$ fails
`narainEta`-preservation and is singular, whereas `tDualityChargeSLRho` preserves `narainEta`. -/
theorem counterexample_eq_3_20_fails_narainEta :
    let printedCharge (g g' : SL(2, ℤ)) : Matrix (Fin 4) (Fin 4) ℤ :=
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => g' 1 1 | 0, 3 => g' 1 0 | 1, 1 => g' 1 1 | 1, 2 => -g 1 0
        | 2, 1 => -g' 0 1 | 2, 2 => g' 0 0 | 3, 0 => g' 0 1 | 3, 3 => g' 0 0 | _, _ => 0
    let M := printedCharge 1 ModularGroup.S
    M.transpose * narainEta * M ≠ narainEta ∧ M.det = 0 ∧
      ∀ g' : SL(2, ℤ), (tDualityChargeSLRho g').transpose * narainEta *
        tDualityChargeSLRho g' = narainEta := by
  intro printedCharge M
  have hM : M = Matrix.of fun i j ↦
      match i, j with | 0, 3 => (1 : ℤ) | 2, 1 => (1 : ℤ) | 3, 0 => (-1 : ℤ) | _, _ => 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, printedCharge, ModularGroup.coe_S]
  refine ⟨fun h ↦ ?_, ?_, fun g' ↦ ?_⟩
  · have h02 := congr_arg (fun A : Matrix (Fin 4) (Fin 4) ℤ ↦ A 0 2) h
    rw [hM] at h02; simp [Matrix.mul_apply, Fin.sum_univ_four] at h02
  · rw [hM]; exact Matrix.det_eq_zero_of_row_eq_zero 1 fun j ↦ by fin_cases j <;> rfl
  · have hdet : g' 0 0 * g' 1 1 - g' 0 1 * g' 1 0 = 1 := by
      have h := g'.prop; rwa [Matrix.det_fin_two] at h
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
      linarith [hdet]

/-- At $(\tau, \rho) = (i, i)$, $(N_1, N_2, W_1, W_2) = (1, 1, 1, 1)$, and $(0, 1, 1, 0)$, one has
$z_0 = -1 \neq 0 = z'_0$; substituting $\beta' = z_0$ gives $T^{-1} \cdot i \neq i$. -/
theorem counterexample_eq_3_26_beta_prime_swap :
    let τ : ℍ := UpperHalfPlane.I; let ρ : ℍ := UpperHalfPlane.I
    let h1 : 0 < (1 : ℕ) := Nat.one_pos; let g'Printed := mkSL2Z 1 (-1) 0 1 (by norm_num)
    quadEqTau00 1 1 1 1 (τ : ℂ) 0 1 ∧ quadEqRho00 1 1 1 1 (ρ : ℂ) 1 0 ∧
      z0Type00 1 1 1 1 (τ : ℂ) 1 = -1 ∧ z0PrimeType00 1 1 1 1 (ρ : ℂ) 0 = 0 ∧
      w0PrimeType00 1 1 1 1 (ρ : ℂ) 1 0 = 1 ∧
      (orbifoldModuli 1 1 1 1 h1 h1 h1 h1 (τ, ρ)).2 ≠ g'Printed • ρ ∧
      (orbifoldModuli 1 1 1 1 h1 h1 h1 h1 (τ, ρ)).2 = (1 : SL(2, ℤ)) • ρ := by
  intro τ ρ h1 g'Printed
  refine ⟨by simp [τ], by simp [ρ], by simp [τ], by simp [ρ], by simp [ρ], ?_,
    by simp [UpperHalfPlane.ext_iff]⟩
  intro heq; have hc := congr_arg (fun z : ℍ ↦ (z : ℂ)) heq
  simp only [coe_orbifoldModuli_snd, coe_sl2z_smul, g'Printed, mkSL2Z_zero_zero, mkSL2Z_zero_one,
    mkSL2Z_one_zero, mkSL2Z_one_one, τ, ρ] at hc; norm_num at hc

/-! ### Counterexamples to Type $(0, 1)$ and Type $(1, 1)$ Integrality Formulas -/

/-- At $(\tau, \rho) = (\frac{1}{3} + \frac{2\sqrt{2}}{3}i, i)$, $(1, 1, 1, 1)$, and $p = q = 1$,
type-$(0, 1)$ self-duality holds via $(S, 1)$, yet no integer tuple satisfies the quadratic system
together with integrality of the printed type-$(0, 1)$ formulas. -/
theorem counterexample_eq_3_44_type01_fails :
    let τ₀ : ℍ := ⟨((1 / 3 : ℝ) : ℂ) + ((2 * Real.sqrt 2 / 3 : ℝ) : ℂ) * Complex.I, by
      simp [Real.sqrt_pos]⟩
    let h1 : 0 < (1 : ℕ) := Nat.one_pos
    let z0P (p q : ℝ) (N₁ N₂ W₁ W₂ : ℕ) (τ ρ : ℂ) (x₀ y₀ : ℤ) : ℝ :=
      -(2 * ρ.re / q) * (x₀ : ℝ) - ((p * (N₁ * W₂ : ℝ)) / (q * (N₂ * W₁ : ℝ))) * ‖τ‖ ^ 2 * (y₀ : ℝ)
    let w0P (q : ℝ) (N₁ N₂ W₁ W₂ : ℕ) (ρ : ℂ) (x₀ y₀ : ℤ) : ℝ :=
      -(2 * ρ.re - 2 * ρ.re / q) * (y₀ : ℝ) + ((N₂ * W₁ : ℝ) / (N₁ * W₂ : ℝ)) * (x₀ : ℝ)
    let z0'P (p q : ℝ) (N₁ N₂ W₁ W₂ : ℕ) (τ ρ : ℂ) (x'₀ y'₀ : ℤ) : ℝ :=
      (2 * τ.re / p) * (x'₀ : ℝ) - ((q * (W₁ * W₂ : ℝ)) / (p * (N₁ * N₂ : ℝ))) * ‖ρ‖ ^ 2 * (y'₀ : ℝ)
    let w0'P (p : ℝ) (N₁ N₂ W₁ W₂ : ℕ) (τ : ℂ) (x'₀ y'₀ : ℤ) : ℝ :=
      -(2 * τ.re + 2 * τ.re / p) * (y'₀ : ℝ) + ((N₁ * N₂ : ℝ) / (W₁ * W₂ : ℝ)) * (x'₀ : ℝ)
    IsSelfDualModuli 0 1 1 1 1 1 h1 h1 h1 h1 (τ₀, UpperHalfPlane.I) ∧
      orbifoldModuli 1 1 1 1 h1 h1 h1 h1 (τ₀, UpperHalfPlane.I) =
        tDualityModuli 0 1 ModularGroup.S 1 (τ₀, UpperHalfPlane.I) ∧
      ¬ ∃ x₀ y₀ x'₀ y'₀ : ℤ, quadEqTau00 1 1 1 1 (τ₀ : ℂ) x₀ y₀ ∧
        quadEqRho00 1 1 1 1 (UpperHalfPlane.I : ℂ) x'₀ y'₀ ∧
        IsIntReal (z0P 1 1 1 1 1 1 (τ₀ : ℂ) (UpperHalfPlane.I : ℂ) x₀ y₀) ∧
        IsIntReal (w0P 1 1 1 1 1 (UpperHalfPlane.I : ℂ) x₀ y₀) ∧
        IsIntReal (z0'P 1 1 1 1 1 1 (τ₀ : ℂ) (UpperHalfPlane.I : ℂ) x'₀ y'₀) ∧
        IsIntReal (w0'P 1 1 1 1 1 (τ₀ : ℂ) x'₀ y'₀) := by
  intro τ₀ h1 z0P w0P z0'P w0'P
  have hreτ : (τ₀ : ℂ).re = 1 / 3 := by simp [τ₀]
  have hnorm_sq : ‖(τ₀ : ℂ)‖ ^ 2 = 1 := by
    rw [show (τ₀ : ℂ) = ((1 / 3 : ℝ) : ℂ) + ((2 * Real.sqrt 2 / 3 : ℝ) : ℂ) * Complex.I from rfl,
      norm_sq_ofReal_add_I]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hact : orbifoldModuli 1 1 1 1 h1 h1 h1 h1 (τ₀, UpperHalfPlane.I) =
      tDualityModuli 0 1 ModularGroup.S 1 (τ₀, UpperHalfPlane.I) := by
    simp only [tDualityModuli_apply, applyZ2Moduli_zero_one, invertModuli_fst, invertModuli_snd,
      one_smul, Prod.ext_iff, UpperHalfPlane.ext_iff, coe_orbifoldModuli_fst,
      coe_orbifoldModuli_snd, ModularGroup.coe_S_smul, UpperHalfPlane.coe_J_smul,
      Nat.cast_one, mul_one, div_one, Complex.ofReal_one, one_mul]
    refine ⟨?_, by simp⟩
    have hmul : (τ₀ : ℂ) * (-starRingEnd ℂ (τ₀ : ℂ)) = -1 := by
      rw [mul_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_sq]; simp
    rw [eq_div_iff (fun h0 ↦ by rw [h0, mul_zero] at hmul; norm_num at hmul)]; exact hmul
  refine ⟨(isSelfDualModuli_iff _ _ _ _ _ _ _ _ _ _ _).mpr ⟨ModularGroup.S, 1, hact⟩, hact, ?_⟩
  rintro ⟨_, _, x'₀, y'₀, _, hqρ, _, _, hz'p, hw'p⟩
  rw [quadEqRho00_iff, UpperHalfPlane.coe_I] at hqρ
  simp only [Nat.cast_one, mul_one, one_mul, one_pow, Complex.I_re, mul_zero, zero_mul, sub_zero,
    Complex.norm_I] at hqρ
  have hsq : x'₀ ^ 2 + y'₀ ^ 2 = 1 := by exact_mod_cast hqρ
  rcases eq_or_ne x'₀ 0 with rfl | hx0
  · rcases sq_eq_one_iff.mp (by linarith : y'₀ ^ 2 = 1) with rfl | rfl <;>
      dsimp only [w0'P] at hw'p <;> rw [hreτ] at hw'p
    · exact not_isIntReal_div_nat (a := -4) (b := 3) (by norm_num) (by omega) (by norm_num) hw'p
    · exact not_isIntReal_div_nat (a := 4) (b := 3) (by norm_num) (by omega) (by norm_num) hw'p
  · have hy' : y'₀ = 0 := by nlinarith [sq_pos_of_ne_zero hx0, sq_nonneg y'₀]
    subst hy'
    rcases sq_eq_one_iff.mp (by linarith : x'₀ ^ 2 = 1) with rfl | rfl <;>
      dsimp only [z0'P] at hz'p <;> rw [hreτ] at hz'p
    · exact not_isIntReal_div_nat (a := 2) (b := 3) (by norm_num) (by omega) (by norm_num) hz'p
    · exact not_isIntReal_div_nat (a := -2) (b := 3) (by norm_num) (by omega) (by norm_num) hz'p

/-- At $(\tau, \rho) = (i, 2i)$, $(p, q, t) = (2, 1, 0)$, and $(2, 1, 1, 1)$, type-$(1, 1)$
self-duality holds via $(1, 1)$, yet no integer tuple satisfies the scaled equations with
integrality of the printed type-$(1, 1)$ formulas. -/
theorem counterexample_eq_3_49_type11_fails :
    let τ₁ : ℍ := UpperHalfPlane.I; let ρ₁ : ℍ := ⟨((2 : ℝ) : ℂ) * Complex.I, by simp⟩
    let h1 : 0 < (1 : ℕ) := Nat.one_pos; let h2 : 0 < (2 : ℕ) := Nat.zero_lt_two
    let w0P (q t : ℝ) (N₁ N₂ W₁ W₂ : ℕ) (ρ : ℂ) (x₀ y₀ : ℤ) : ℝ :=
      -(2 * ρ.re + (t + 2 * q * ρ.re) / q) * (y₀ : ℝ) + ((N₂ * W₁ : ℝ) / (N₁ * W₂ : ℝ)) * (x₀ : ℝ)
    let w0'P (p t : ℝ) (N₁ N₂ W₁ W₂ : ℕ) (τ : ℂ) (x'₀ y'₀ : ℤ) : ℝ :=
      -(2 * τ.re - (t - 2 * p * τ.re) / p) * (y'₀ : ℝ) + ((N₁ * N₂ : ℝ) / (W₁ * W₂ : ℝ)) * (x'₀ : ℝ)
    (2 : ℂ) * (τ₁ : ℂ) = (1 : ℂ) * (ρ₁ : ℂ) + (0 : ℂ) ∧
      IsSelfDualModuli 1 1 2 1 1 1 h2 h1 h1 h1 (τ₁, ρ₁) ∧
      orbifoldModuli 2 1 1 1 h2 h1 h1 h1 (τ₁, ρ₁) = tDualityModuli 1 1 1 1 (τ₁, ρ₁) ∧
      ¬ ∃ x₀ y₀ x'₀ y'₀ : ℤ, quadEqTauScaled 2 1 2 1 1 1 (τ₁ : ℂ) x₀ y₀ ∧
        quadEqRhoScaled 2 1 2 1 1 1 (ρ₁ : ℂ) x'₀ y'₀ ∧
        IsIntReal (z0Type11 2 1 0 2 1 1 1 (τ₁ : ℂ) (ρ₁ : ℂ) x₀ y₀) ∧
        IsIntReal (w0P 1 0 2 1 1 1 (ρ₁ : ℂ) x₀ y₀) ∧
        IsIntReal (z0PrimeType11 2 1 0 2 1 1 1 (τ₁ : ℂ) (ρ₁ : ℂ) x'₀ y'₀) ∧
        IsIntReal (w0'P 2 0 2 1 1 1 (τ₁ : ℂ) x'₀ y'₀) := by
  intro τ₁ ρ₁ h1 h2 w0P w0'P
  have hrel : (2 : ℂ) * (τ₁ : ℂ) = (1 : ℂ) * (ρ₁ : ℂ) + (0 : ℂ) := by simp [τ₁, ρ₁]
  have hact : orbifoldModuli 2 1 1 1 h2 h1 h1 h1 (τ₁, ρ₁) =
      tDualityModuli 1 1 1 1 (τ₁, ρ₁) := by
    simp only [tDualityModuli_apply, applyZ2Moduli_one_one, invertModuli_fst, invertModuli_snd,
      mirrorModuli_fst, mirrorModuli_snd, one_smul, Prod.ext_iff, UpperHalfPlane.ext_iff,
      coe_orbifoldModuli_fst, coe_orbifoldModuli_snd, UpperHalfPlane.coe_J_smul, τ₁, ρ₁]
    refine ⟨?_, ?_⟩ <;> · apply Complex.ext <;> simp
  refine ⟨hrel, (isSelfDualModuli_iff _ _ _ _ _ _ _ _ _ _ _).mpr ⟨1, 1, hact⟩, hact, ?_⟩
  rintro ⟨x₀, y₀, _, _, hqτ, _, _, hwp, _, _⟩
  rw [quadEqTauScaled_iff] at hqτ
  simp only [τ₁, UpperHalfPlane.coe_I, Complex.I_re, Complex.norm_I, one_pow, Nat.cast_ofNat,
    Nat.cast_one, mul_one, one_mul, mul_zero, zero_mul, sub_zero] at hqτ
  have hsq : x₀ ^ 2 + 4 * y₀ ^ 2 = 1 := by
    exact_mod_cast (by linarith : (x₀ : ℝ) ^ 2 + 4 * y₀ ^ 2 = 1)
  have hy₀ : y₀ = 0 := by nlinarith [sq_nonneg x₀]
  subst hy₀
  rcases sq_eq_one_iff.mp (by linarith : x₀ ^ 2 = 1) with rfl | rfl <;> dsimp only [w0P] at hwp
  · exact not_isIntReal_div_nat (a := 1) (b := 2) (by norm_num) (by omega) (by norm_num) hwp
  · exact not_isIntReal_div_nat (a := -1) (b := 2) (by norm_num) (by omega) (by norm_num) hwp

/-- At $(\tau, \rho) = (i, 2i)$, $(p, q, t) = (2, 1, 0)$, and $(2, 1, 1, 1)$, type-$(1, 1)$
self-duality holds via $(1, 1)$, whereas printed Equation (3.47) demands
$4i = \frac{\alpha i + \beta}{\gamma i + \delta}$, which has no solution in
$\mathrm{SL}(2, \mathbb{Z})$. -/
theorem counterexample_eq_3_47_swapped_sides :
    let τ₁ : ℍ := UpperHalfPlane.I
    let ρ₁ : ℍ := ⟨((2 : ℝ) : ℂ) * Complex.I, by simp⟩
    let h1 : 0 < (1 : ℕ) := Nat.one_pos; let h2 : 0 < (2 : ℕ) := Nat.zero_lt_two
    IsSelfDualModuli 1 1 2 1 1 1 h2 h1 h1 h1 (τ₁, ρ₁) ∧
      ¬ ∃ g : SL(2, ℤ),
        (((2 * 1 : ℝ) / (1 * 1 : ℝ) : ℝ) : ℂ) *
            (((2 : ℂ) * (τ₁ : ℂ) + (0 : ℂ) - (2 * 2 * (τ₁ : ℂ).re : ℂ)) / (1 : ℂ)) =
          ((g 0 0 : ℂ) * (τ₁ : ℂ) + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * (τ₁ : ℂ) + (g 1 1 : ℂ)) := by
  intro τ₁ ρ₁ h1 h2
  refine ⟨counterexample_eq_3_49_type11_fails.2.1, ?_⟩
  rintro ⟨g, hg⟩
  have hden : (g 1 0 : ℂ) * (τ₁ : ℂ) + (g 1 1 : ℂ) ≠ 0 := sl2z_denom_ne_zero g τ₁
  have hmul :
      ((4 : ℝ) : ℂ) * Complex.I * ((g 1 0 : ℂ) * Complex.I + (g 1 1 : ℂ)) =
        (g 0 0 : ℂ) * Complex.I + (g 0 1 : ℂ) := by
    have hlhs :
        (((2 * 1 : ℝ) / (1 * 1 : ℝ) : ℝ) : ℂ) *
            (((2 : ℂ) * (τ₁ : ℂ) + (0 : ℂ) - (2 * 2 * (τ₁ : ℂ).re : ℂ)) / (1 : ℂ)) =
          ((4 : ℝ) : ℂ) * Complex.I := by
      simp only [τ₁, UpperHalfPlane.coe_I, Complex.I_re, mul_zero, Complex.ofReal_zero, sub_zero,
        add_zero, div_one]
      norm_num; ring
    have hdiv := ((div_eq_iff hden).mp (hlhs.symm.trans hg).symm).symm
    simpa [τ₁] using hdiv
  have hmul' :
      ((-4 * (g 1 0 : ℝ) : ℝ) : ℂ) + ((4 * (g 1 1 : ℝ) : ℝ) : ℂ) * Complex.I =
        ((g 0 1 : ℝ) : ℂ) + ((g 0 0 : ℝ) : ℂ) * Complex.I := by
    calc ((-4 * (g 1 0 : ℝ) : ℝ) : ℂ) + ((4 * (g 1 1 : ℝ) : ℝ) : ℂ) * Complex.I
        = ((4 : ℝ) : ℂ) * Complex.I * ((g 1 0 : ℂ) * Complex.I + (g 1 1 : ℂ)) := by
          push_cast; linear_combination -4 * (g 1 0 : ℂ) * Complex.I_sq
      _ = ((g 0 1 : ℝ) : ℂ) + ((g 0 0 : ℝ) : ℂ) * Complex.I := by
          rw [hmul]; push_cast; ring
  have hre : -4 * g 1 0 = g 0 1 := by
    exact_mod_cast
      (by simpa using congr_arg Complex.re hmul' : (-4 : ℝ) * (g 1 0 : ℝ) = (g 0 1 : ℝ))
  have him : 4 * g 1 1 = g 0 0 := by
    exact_mod_cast
      (by simpa using congr_arg Complex.im hmul' : (4 : ℝ) * (g 1 1 : ℝ) = (g 0 0 : ℝ))
  have hdet := g.prop
  rw [Matrix.det_fin_two] at hdet
  change g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 at hdet
  rw [← hre, ← him] at hdet
  have hdvd : (4 : ℤ) ∣ 1 := ⟨g 1 1 * g 1 1 + g 1 0 * g 1 0, by linarith⟩
  omega

/-! ### Counterexamples to Bicritical and Multicritical Claims -/

/-- At $\tau = \omega$, $(1, 1)$ fails `quadEqTau00` for all positive $(N_1, N_2, W_1, W_2)$,
while $(1, -1)$ solves `quadEqTau00 1 1 1 1 ω` with integrality. -/
theorem counterexample_bicritical_one_one_fails :
    (∀ N₁ N₂ W₁ W₂ : ℕ, 0 < N₁ → 0 < N₂ → 0 < W₁ → 0 < W₂ →
      ¬ quadEqTau00 N₁ N₂ W₁ W₂ (UpperHalfPlane.ρ : ℂ) 1 1) ∧
      quadEqTau00 1 1 1 1 (UpperHalfPlane.ρ : ℂ) 1 (-1) ∧
      IsIntReal (z0Type00 1 1 1 1 (UpperHalfPlane.ρ : ℂ) (-1)) ∧
      IsIntReal (w0Type00 1 1 1 1 (UpperHalfPlane.ρ : ℂ) 1 (-1)) := by
  have hre : (UpperHalfPlane.ρ : ℂ).re = -(1 / 2) := UpperHalfPlane.re_ρ
  have hnorm : ‖(UpperHalfPlane.ρ : ℂ)‖ = 1 := UpperHalfPlane.norm_ρ
  refine ⟨fun N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ hq ↦ ?_, by rw [quadEqTau00_iff, hre, hnorm]; norm_num,
    (isIntReal_iff _).mpr ⟨1, by rw [z0Type00_apply, hnorm]; norm_num⟩,
    (isIntReal_iff _).mpr ⟨0, by rw [w0Type00_apply, hre]; norm_num⟩⟩
  rw [quadEqTau00_iff, hre, hnorm] at hq
  nlinarith [sq_pos_of_pos (by positivity : (0 : ℝ) < (N₂ : ℝ) * (W₁ : ℝ)),
    sq_pos_of_pos (by positivity : (0 : ℝ) < (N₁ : ℝ) * (W₂ : ℝ))]

/-- At $\alpha = -\frac{1}{2} + \frac{3\sqrt{3}}{2}i$ with $(p, q) = (3, 1)$, every integer
solution $(x', y')$ to `quadEqRhoScaled` satisfies $x' = 0 \vee y' = 0$. -/
theorem counterexample_bicritical_scaled_rho_fails (N₁ N₂ W₁ W₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) :
    let α : ℂ := ((-(1 / 2) : ℝ) : ℂ) + ((3 * Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
    (∀ x' y' : ℤ, quadEqRhoScaled 3 1 N₁ N₂ W₁ W₂ α x' y' → x' = 0 ∨ y' = 0) ∧
      ¬ quadEqRhoScaled 3 1 N₁ N₂ W₁ W₂ α 1 1 ∧ ¬ quadEqRhoScaled 3 1 N₁ N₂ W₁ W₂ α 2 1 ∧
      ¬ quadEqRhoScaled 3 1 N₁ N₂ W₁ W₂ α 1 2 := by
  intro α
  have hnorm_sq : ‖α‖ ^ 2 = 7 := by
    rw [show α = ((-(1 / 2) : ℝ) : ℂ) + ((3 * Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I from rfl,
      norm_sq_ofReal_add_I]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hmain : ∀ x' y' : ℤ, quadEqRhoScaled 3 1 N₁ N₂ W₁ W₂ α x' y' → x' = 0 ∨ y' = 0 := by
    intro x' y' hq
    have hbound := quadEqRhoScaled_product_bound (p := 3) (q := 1) (by norm_num)
      N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ α x' y' hq
    have hcoeff : (3 : ℝ) < 2 * (‖α‖ - |α.re|) := by
      have hgt : (2 : ℝ) < ‖α‖ := by nlinarith [norm_nonneg α, hnorm_sq]
      rw [show α.re = -(1 / 2) by simp [α], abs_neg, abs_of_nonneg (by norm_num)]; linarith
    have hlt : |((x' * y' : ℤ) : ℝ)| < 1 := by
      by_contra hge; have hge1 : 1 ≤ |((x' * y' : ℤ) : ℝ)| := not_lt.mp hge
      rw [Int.cast_mul] at hge1; nlinarith
    exact int_mul_eq_zero_of_abs_cast_lt_one (by simpa [Int.cast_mul] using hlt)
  refine ⟨hmain, ?_, ?_, ?_⟩ <;> intro h <;> rcases hmain _ _ h with h0 | h0 <;> norm_num at h0

/-- On $\rho(t) = \frac{1}{2} + it$, at $t = 1/2 \neq \sqrt{3}/2$, `Prop32Domain` fails and
$(1, 2)$ solves `quadEqRho00`; at $t = \sqrt{3}/2$, $(1, 1)$ solves `quadEqRho00`. -/
theorem counterexample_multicritical_t_ne_sqrt3_half :
    let ρHalf : ℂ := ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I
    let ρCorner : ℂ := ((1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
    (1 / 2 : ℝ) ≠ Real.sqrt 3 / 2 ∧ ¬ Prop32Domain ρHalf ∧
      quadEqRho00 1 1 1 1 ρHalf 1 2 ∧ IsIntReal (z0PrimeType00 1 1 1 1 ρHalf 2) ∧
      IsIntReal (w0PrimeType00 1 1 1 1 ρHalf 1 2) ∧ quadEqRho00 1 1 1 1 ρCorner 1 1 ∧
      IsIntReal (z0PrimeType00 1 1 1 1 ρCorner 1) ∧
      IsIntReal (w0PrimeType00 1 1 1 1 ρCorner 1 1) := by
  intro ρHalf ρCorner
  have hne : (1 / 2 : ℝ) ≠ Real.sqrt 3 / 2 := fun h ↦ by
    have : (1 : ℝ) = 3 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    norm_num at this
  have hnormHalf : ‖ρHalf‖ ^ 2 = 1 / 2 := by
    rw [show ρHalf = ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I from rfl,
      norm_sq_ofReal_add_I]; norm_num
  have hnormCorner : ‖ρCorner‖ ^ 2 = 1 := by
    rw [show ρCorner = ((1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I from rfl,
      norm_sq_ofReal_add_I]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  exact ⟨hne, by rw [prop32Domain_iff]; simp [ρHalf]; norm_num,
    by rw [quadEqRho00_iff, hnormHalf]; simp [ρHalf]; norm_num,
    (isIntReal_iff _).mpr ⟨-1, by rw [z0PrimeType00_apply, hnormHalf]; norm_num⟩,
    (isIntReal_iff _).mpr ⟨-1, by rw [w0PrimeType00_apply]; simp [ρHalf]; norm_num⟩,
    by rw [quadEqRho00_iff, hnormCorner]; simp [ρCorner],
    (isIntReal_iff _).mpr ⟨-1, by rw [z0PrimeType00_apply, hnormCorner]; norm_num⟩,
    (isIntReal_iff _).mpr ⟨0, by rw [w0PrimeType00_apply]; simp [ρCorner]⟩⟩

/-- At $t = 1$, $(2, 2, 1, 1)$, $(0, 1)$, `quadEqTau00` holds while the printed formula fails. -/
theorem counterexample_eq_4_1_missing_square :
    let printed41 (t : ℝ) (N₁ N₂ W₁ W₂ : ℕ) (x y : ℤ) : Prop :=
      ((N₂ * W₁ : ℝ) ^ 2) * (x : ℝ) ^ 2 + t ^ 2 * (N₁ * W₂ : ℝ) * (y : ℝ) ^ 2 =
        (N₁ * N₂ * W₁ * W₂ : ℝ)
    quadEqTau00 2 2 1 1 Complex.I 0 1 ∧ ¬ printed41 1 2 2 1 1 0 1 := by
  intro printed41
  exact ⟨by rw [quadEqTau00_iff]; norm_num, by dsimp only [printed41]; norm_num⟩

/-- At $t = \sqrt{3}/2$, $(2, 1, 2, 1)$, $(0, 1)$, `quadEqRho00` holds while printed fails. -/
theorem counterexample_eq_4_4_missing_square :
    let ρCorner : ℂ := ((1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
    let printed44 (t : ℝ) (N₁ N₂ W₁ W₂ : ℕ) (x' y' : ℤ) : Prop :=
      ((N₁ * N₂ : ℝ) ^ 2) * (x' : ℝ) ^ 2 - (N₁ * N₂ * W₁ * W₂ : ℝ) * (x' : ℝ) * (y' : ℝ) +
        ((1 + 4 * t ^ 2) / 4) * (W₁ * W₂ : ℝ) * (y' : ℝ) ^ 2 = (N₁ * N₂ * W₁ * W₂ : ℝ)
    quadEqRho00 2 1 2 1 ρCorner 0 1 ∧ ¬ printed44 (Real.sqrt 3 / 2) 2 1 2 1 0 1 := by
  intro ρCorner printed44
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnorm : ‖ρCorner‖ ^ 2 = 1 := by
    rw [show ρCorner = ((1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I from rfl,
      norm_sq_ofReal_add_I]; nlinarith [hsq3]
  exact ⟨by rw [quadEqRho00_iff, hnorm]; norm_num,
    by dsimp only [printed44]; intro h; nlinarith [hsq3]⟩

end Papers.arxiv_2412_01319

end
