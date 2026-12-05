module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Tod, "Rod Structures and Patching
   Matrices: a review", arXiv:2411.02096, https://arxiv.org/abs/2411.02096. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2411_02096.Basic
public import Papers.arxiv_2411_02096.GibbonsHawkingWeyl
public import Papers.arxiv_2411_02096.KerrTaubNUT
public import Papers.arxiv_2411_02096.RodAsymptotics
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Inverse Problem and Double Poles

This module formalizes Section 5 (Subsections 5.1–5.3) and Appendix 1 of Paul Tod,
*Rod Structures and Patching Matrices: a review* (`arXiv:2411.02096`):

- **Section 5.1 (One node)**: uniqueness of the AF/ALF 1-node ansatz (`N = ±m`, matching
  self-dual Taub-NUT `sdtnPPlus` under `unitLower 1`), a public disproof `erratum_sec51_sdtn_typo`
  of the literal `z⁻¹` prefactor typo on `sdtnPPlus`, and uniqueness of the AE/ALE 1-node ansatz
  recovering flat Euclidean space `e4PPlus`;
- **Section 5.2 (Two nodes)**: the AF/ALF 2-node dichotomy (`m² = N²` giving two-center
  Gibbons–Hawking vs. `m² ≠ N²` giving Kerr–Taub-bolt `ktbPPlus`, reducing to Kerr `kerrPPlus`
  at `N = 0`), and the AE/ALE 2-node classification together with its exact `ghTransformMat`
  equivalence with Bazaikin's patching matrix `bazaikinPPlus`;
- **Section 5.3 (Three nodes)**: coefficient characterization of the 3-node AF/ALF determinant
  system, the 3-node multi-SDTN Gibbons–Hawking branch, and the 3-node ALE determinant reduction
  yielding explicit formulas for `C, D, E, B` and a quartic equation in `A` with leading
  coefficient `-144 M²`;
- **Appendix 1 (Double poles)**: extremal `σ → 0` limits of Lorentzian Kerr, Riemannian Kerr,
  Lorentzian Taub-NUT, and Riemannian Taub-NUT (recovering `sdtnPPlus` via `unitLower (-1)`),
  harmonicity and double-pole axis behavior of the dipole Gibbons–Hawking potential, and the
  Tomimatsu–Sato `δ = 2` patching matrix (sum-of-squares positivity of `Q`, unit determinant,
  and AF asymptotics with `m = 2/p`, `L = -4q/p²`).

All theorems are proved under standard Lean axioms with zero `sorry`.
-/

namespace Papers.arxiv_2411_02096

noncomputable section

public section

open Filter Matrix Polynomial
open scoped Asymptotics

/-! ### Private Polynomial Coefficient Extraction Helpers -/

private lemma poly2_zero_coeffs {c₂ c₁ c₀ : ℝ}
    (h : ∀ z : ℝ, c₂ * z ^ 2 + c₁ * z + c₀ = 0) :
    c₂ = 0 ∧ c₁ = 0 ∧ c₀ = 0 := by
  have h0 := h 0
  have h1 := h 1
  have hm1 := h (-1)
  refine ⟨by linarith, by linarith, by linarith⟩

private lemma poly4_zero_coeffs {c₄ c₃ c₂ c₁ c₀ : ℝ}
    (h : ∀ z : ℝ, c₄ * z ^ 4 + c₃ * z ^ 3 + c₂ * z ^ 2 + c₁ * z + c₀ = 0) :
    c₄ = 0 ∧ c₃ = 0 ∧ c₂ = 0 ∧ c₁ = 0 ∧ c₀ = 0 := by
  have h0 := h 0
  have h1 := h 1
  have hm1 := h (-1)
  have h2 := h 2
  have hm2 := h (-2)
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma poly2_eq_zero_of_ne_sq {c₂ c₁ c₀ σ : ℝ}
    (h : ∀ z : ℝ, z ^ 2 ≠ σ ^ 2 → c₂ * z ^ 2 + c₁ * z + c₀ = 0) :
    c₂ = 0 ∧ c₁ = 0 ∧ c₀ = 0 := by
  let z0 : ℝ := |σ| + 1
  have hgt (k : ℝ) (hk : 0 ≤ k) : (z0 + k) ^ 2 ≠ σ ^ 2 := by
    have h1 : |σ| < z0 + k := by dsimp [z0]; linarith
    have h2 : σ ^ 2 < (z0 + k) ^ 2 := by nlinarith [abs_nonneg σ, sq_abs σ]
    exact ne_of_gt h2
  have e0 := h z0 (by simpa using hgt 0 le_rfl)
  have e1 := h (z0 + 1) (hgt 1 (by norm_num))
  have e2 := h (z0 + 2) (hgt 2 (by norm_num))
  have hc2 : c₂ = 0 := by linarith
  have hc1 : c₁ = 0 := by nlinarith
  have hc0 : c₀ = 0 := by nlinarith
  exact ⟨hc2, hc1, hc0⟩

/-! ### Section 5.1: One Node and Erratum 7 -/

/-- One-node AF/ALF patching-matrix ansatz with node at the origin. -/
def oneNodeALFAnsatz (m N z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  z⁻¹ • !![z + 2 * m, 2 * N; 2 * N, -z + 2 * m]

theorem oneNodeALFAnsatz_def (m N z : ℝ) :
    oneNodeALFAnsatz m N z = z⁻¹ • !![z + 2 * m, 2 * N; 2 * N, -z + 2 * m] := by rfl

/-- Determinant of the one-node AF/ALF ansatz away from the origin node. -/
theorem det_oneNodeALFAnsatz (m N : ℝ) {z : ℝ} (hz : z ≠ 0) :
    (oneNodeALFAnsatz m N z).det = -1 + 4 * (m ^ 2 - N ^ 2) / z ^ 2 := by
  rw [oneNodeALFAnsatz_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two_of]
  field_simp [hz]
  ring

/-- Uniqueness of the one-node AF/ALF ansatz: the unit determinant condition forces `N = ±m`. -/
theorem oneNodeALFAnsatz_unique {m N : ℝ}
    (hdet : ∀ z : ℝ, z ≠ 0 → (oneNodeALFAnsatz m N z).det = -1) :
    N ^ 2 = m ^ 2 ∧ (N = m ∨ N = -m) := by
  have h1 := hdet 1 one_ne_zero
  rw [det_oneNodeALFAnsatz m N one_ne_zero] at h1
  have hsq : N ^ 2 = m ^ 2 := by linarith
  exact ⟨hsq, sq_eq_sq_iff_eq_or_eq_neg.mp hsq⟩

/-- For `N = m`, the one-node AF/ALF ansatz is conjugate by `unitLower 1` to the self-dual
Taub-NUT patching matrix `sdtnPPlus`. -/
theorem oneNodeALFAnsatz_eq_patchConj_sdtn (m : ℝ) {z : ℝ} (hz : z ≠ 0) :
    oneNodeALFAnsatz m m z = patchConj (unitLower 1) (sdtnPPlus m z) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oneNodeALFAnsatz_def, patchConj_def, unitLower_def, sdtnPPlus_def,
      Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hz]
  ring

/-- Literal one-node matrix printed with an overall `z⁻¹` factor in front of the off-diagonal `-1`
entries. -/
def sdtnPPlusLit (m z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  z⁻¹ • !![z + 2 * m, -1; -1, 0]

theorem sdtnPPlusLit_def (m z : ℝ) :
    sdtnPPlusLit m z = z⁻¹ • !![z + 2 * m, -1; -1, 0] := by rfl

/-- Determinant of the literal one-node matrix `sdtnPPlusLit`: equals `-(z²)⁻¹`. -/
theorem det_sdtnPPlusLit (m z : ℝ) : (sdtnPPlusLit m z).det = -(z ^ 2)⁻¹ := by
  rw [sdtnPPlusLit_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two_of]
  ring

/-- Disproof of the literal `z⁻¹` prefactor typo in the one-node self-dual Taub-NUT formula:
`sdtnPPlusLit 1 2` has determinant `-1/4 ≠ -1` and does not conjugate by `unitLower 1` to
`oneNodeALFAnsatz 1 1 2`, whereas `sdtnPPlus 1 2` has determinant `-1` and does conjugate to
`oneNodeALFAnsatz 1 1 2`. -/
theorem erratum_sec51_sdtn_typo :
    (sdtnPPlusLit 1 2).det = -(1 / 4 : ℝ) ∧
      (sdtnPPlusLit 1 2).det ≠ -1 ∧
      patchConj (unitLower 1) (sdtnPPlusLit 1 2) ≠ oneNodeALFAnsatz 1 1 2 ∧
      (sdtnPPlus 1 2).det = -1 ∧
      patchConj (unitLower 1) (sdtnPPlus 1 2) = oneNodeALFAnsatz 1 1 2 := by
  have hdetLit : (sdtnPPlusLit 1 2).det = -(1 / 4 : ℝ) := by
    rw [det_sdtnPPlusLit]
    norm_num
  have hdetGood : (sdtnPPlus 1 2).det = -1 := by
    rw [sdtnPPlus_def, Matrix.det_fin_two_of]
    norm_num
  refine ⟨hdetLit, by rw [hdetLit]; norm_num, ?_, hdetGood,
    (oneNodeALFAnsatz_eq_patchConj_sdtn 1 two_ne_zero).symm⟩
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [patchConj_def, unitLower_def, sdtnPPlusLit_def, oneNodeALFAnsatz_def,
    Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

/-- One-node AE/ALE patching-matrix ansatz with node at the origin. -/
def oneNodeALEAnsatz (M c₀ z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  z⁻¹ • !![(1 / 2 : ℝ), 0; 0, -(2 * z ^ 2 + 2 * M * z + c₀)]

theorem oneNodeALEAnsatz_def (M c₀ z : ℝ) :
    oneNodeALEAnsatz M c₀ z =
      z⁻¹ • !![(1 / 2 : ℝ), 0; 0, -(2 * z ^ 2 + 2 * M * z + c₀)] := by rfl

/-- Uniqueness of the one-node AE/ALE ansatz: the determinant condition forces `M = 0`, `c₀ = 0`,
and recovers the flat Euclidean patching matrix `e4PPlus`. -/
theorem oneNodeALEAnsatz_unique {M c₀ : ℝ}
    (hdet : ∀ z : ℝ, z ≠ 0 → (oneNodeALEAnsatz M c₀ z).det = -1) :
    M = 0 ∧ c₀ = 0 ∧ ∀ z : ℝ, oneNodeALEAnsatz M c₀ z = e4PPlus z := by
  have h1 := hdet 1 one_ne_zero
  have hm1 := hdet (-1) (by norm_num)
  rw [oneNodeALEAnsatz_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two_of] at h1 hm1
  norm_num at h1 hm1
  have hM : M = 0 := by linarith
  have hc : c₀ = 0 := by linarith
  refine ⟨hM, hc, fun z ↦ ?_⟩
  subst hM hc
  ext i j
  by_cases hz : z = 0
  · subst hz
    fin_cases i <;> fin_cases j <;> simp [oneNodeALEAnsatz_def]
  · fin_cases i <;> fin_cases j <;>
      simp [oneNodeALEAnsatz_def]
    field_simp [hz]

/-! ### Section 5.2: Two Nodes -/

/-- Two-node AF/ALF patching-matrix ansatz with nodes at `z = ±σ`. -/
def twoNodeALFAnsatz (m N L A B σ z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (z ^ 2 - σ ^ 2)⁻¹ •
    !![z ^ 2 + 2 * m * z + A, 2 * N * z - 2 * L;
       2 * N * z - 2 * L, -(z ^ 2) + 2 * m * z + B]

theorem twoNodeALFAnsatz_def (m N L A B σ z : ℝ) :
    twoNodeALFAnsatz m N L A B σ z =
      (z ^ 2 - σ ^ 2)⁻¹ •
        !![z ^ 2 + 2 * m * z + A, 2 * N * z - 2 * L;
           2 * N * z - 2 * L, -(z ^ 2) + 2 * m * z + B] := by rfl

/-- Equivalence between the matrix determinant condition away from `z = ±σ` and the global
polynomial determinant identity for the two-node AF/ALF ansatz. -/
theorem twoNodeALF_det_poly_iff (m N L A B σ : ℝ) :
    (∀ z : ℝ, z ^ 2 ≠ σ ^ 2 → (twoNodeALFAnsatz m N L A B σ z).det = -1) ↔
      (∀ z : ℝ,
        (z ^ 2 + 2 * m * z + A) * (-(z ^ 2) + 2 * m * z + B) - (2 * N * z - 2 * L) ^ 2 =
          -((z ^ 2 - σ ^ 2) ^ 2)) := by
  constructor
  · intro hdet
    have hpoly : ∀ z : ℝ, z ^ 2 ≠ σ ^ 2 →
        (4 * m ^ 2 + B - A - 4 * N ^ 2 - 2 * σ ^ 2) * z ^ 2 +
          (2 * m * (A + B) + 8 * N * L) * z +
          (A * B - 4 * L ^ 2 + σ ^ 4) = 0 := by
      intro z hz
      have hd := hdet z hz
      rw [twoNodeALFAnsatz_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two_of] at hd
      have hD : z ^ 2 - σ ^ 2 ≠ 0 := sub_ne_zero.mpr hz
      have hmul := congrArg (· * (z ^ 2 - σ ^ 2) ^ 2) hd
      field_simp [hD] at hmul
      linarith
    obtain ⟨hc2, hc1, hc0⟩ := poly2_eq_zero_of_ne_sq hpoly
    intro z
    linear_combination hc2 * z ^ 2 + hc1 * z + hc0
  · intro hpoly z hz
    have hD : z ^ 2 - σ ^ 2 ≠ 0 := sub_ne_zero.mpr hz
    rw [twoNodeALFAnsatz_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two_of]
    have hp := hpoly z
    field_simp [hD]
    linarith

/-- Two-node AF/ALF classification dichotomy: for `m ≠ 0`, the determinant identity determines
`A` and `B` explicitly and branches into either the Gibbons–Hawking branch (`m² = N²`) or the
Kerr–Taub-bolt branch (`m² ≠ N²`). -/
theorem twoNodeALF_classification {m N L A B σ : ℝ} (hm : m ≠ 0)
    (hdet : ∀ z : ℝ,
      (z ^ 2 + 2 * m * z + A) * (-(z ^ 2) + 2 * m * z + B) - (2 * N * z - 2 * L) ^ 2 =
        -((z ^ 2 - σ ^ 2) ^ 2)) :
    A = (-2 * L * N - 2 * N ^ 2 * m + 2 * m ^ 3 - m * σ ^ 2) / m ∧
      B = (-2 * L * N + 2 * N ^ 2 * m - 2 * m ^ 3 + m * σ ^ 2) / m ∧
      ((m ^ 2 = N ^ 2 ∧
          let s := N / m
          (s = 1 ∨ s = -1) ∧
            A = -2 * s * L - σ ^ 2 ∧
            B = -2 * s * L + σ ^ 2 ∧
            ∀ z : ℝ, z ^ 2 ≠ σ ^ 2 →
              patchConj (unitLower (-s)) (twoNodeALFAnsatz m N L A B σ z) =
                !![1 + (2 * m * z - 2 * s * L) / (z ^ 2 - σ ^ 2), -s; -s, 0]) ∨
        (m ^ 2 ≠ N ^ 2 ∧
          let a := L / m
          σ ^ 2 = m ^ 2 + a ^ 2 - N ^ 2 ∧
            A = m ^ 2 - (a + N) ^ 2 ∧
            B = -(m ^ 2) + (a - N) ^ 2 ∧
            ∀ z : ℝ, twoNodeALFAnsatz m N L A B σ z = ktbPPlus m a N z)) := by
  have hpoly : ∀ z : ℝ,
      (4 * m ^ 2 + B - A - 4 * N ^ 2 - 2 * σ ^ 2) * z ^ 2 +
        (2 * m * (A + B) + 8 * N * L) * z +
        (A * B - 4 * L ^ 2 + σ ^ 4) = 0 := by
    intro z
    linear_combination hdet z
  obtain ⟨hc2, hc1, hc0⟩ := poly2_zero_coeffs hpoly
  have hA : A = (-2 * L * N - 2 * N ^ 2 * m + 2 * m ^ 3 - m * σ ^ 2) / m := by
    field_simp [hm]
    linear_combination (hc1 - 2 * m * hc2) / 4
  have hB : B = (-2 * L * N + 2 * N ^ 2 * m - 2 * m ^ 3 + m * σ ^ 2) / m := by
    field_simp [hm]
    linear_combination (hc1 + 2 * m * hc2) / 4
  have hfac : 4 * (N ^ 2 - m ^ 2) * (L ^ 2 + m ^ 4 - m ^ 2 * N ^ 2 - m ^ 2 * σ ^ 2) = 0 := by
    have hmul : m ^ 2 * (A * B - 4 * L ^ 2 + σ ^ 4) = 0 := by rw [hc0, mul_zero]
    rw [hA, hB] at hmul
    field_simp [hm] at hmul
    linarith
  refine ⟨hA, hB, ?_⟩
  by_cases hmN : m ^ 2 = N ^ 2
  · left
    let s : ℝ := N / m
    have hsN : N = s * m := by dsimp [s]; field_simp [hm]
    have hs2 : s ^ 2 = 1 := by
      dsimp [s]
      field_simp [hm]
      linarith
    have hs1 : s = 1 ∨ s = -1 := by
      have h : s ^ 2 = (1 : ℝ) ^ 2 := by simpa using hs2
      exact sq_eq_sq_iff_eq_or_eq_neg.mp h
    have hAs : A = -2 * s * L - σ ^ 2 := by
      rw [hA, hsN]
      field_simp [hm]
      nlinarith [hs2]
    have hBs : B = -2 * s * L + σ ^ 2 := by
      rw [hB, hsN]
      field_simp [hm]
      nlinarith [hs2]
    refine ⟨hmN, hs1, hAs, hBs, fun z hz ↦ ?_⟩
    have hD : z ^ 2 - σ ^ 2 ≠ 0 := sub_ne_zero.mpr hz
    ext i j
    rcases hs1 with hs_val | hs_val <;>
      (fin_cases i <;> fin_cases j <;>
        simp [patchConj_def, unitLower_def, twoNodeALFAnsatz_def, Matrix.mul_apply,
          Fin.sum_univ_two, hAs, hBs, hsN, hs_val] <;>
        field_simp [hD] <;> ring)
  · right
    let a : ℝ := L / m
    have haL : L = a * m := by dsimp [a]; field_simp [hm]
    have hσ_eq : L ^ 2 + m ^ 4 - m ^ 2 * N ^ 2 - m ^ 2 * σ ^ 2 = 0 := by
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exfalso
        exact hmN (by linarith)
      · exact h2
    have hσ : σ ^ 2 = m ^ 2 + a ^ 2 - N ^ 2 := by
      rw [haL] at hσ_eq
      have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
      have h0 : m ^ 2 * (σ ^ 2 - (m ^ 2 + a ^ 2 - N ^ 2)) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hm2)
    have hAa : A = m ^ 2 - (a + N) ^ 2 := by
      rw [hA, haL, hσ]
      field_simp [hm]
      ring
    have hBa : B = -(m ^ 2) + (a - N) ^ 2 := by
      rw [hB, haL, hσ]
      field_simp [hm]
      ring
    refine ⟨hmN, hσ, hAa, hBa, fun z ↦ ?_⟩
    rw [twoNodeALFAnsatz_def, ktbPPlus_def, hσ, hAa, hBa]
    congr 1
    ext i j
    dsimp only [a]
    fin_cases i <;> fin_cases j <;> simp <;> field_simp [hm] <;> ring

/-- Partial-fraction decomposition of the two-center Gibbons–Hawking potential on the `m² = N²`
branch: the two masses at `z = ±σ` are `m ∓ s L / σ`, which are equal iff `L = 0`. -/
theorem twoNodeALF_gh_twoCenter {m s L σ z : ℝ} (hs : s ^ 2 = 1) (hσ : σ ≠ 0)
    (hz : z ^ 2 ≠ σ ^ 2) :
    (2 * m * z - 2 * s * L) / (z ^ 2 - σ ^ 2) =
        (m - s * L / σ) / (z - σ) + (m + s * L / σ) / (z + σ) ∧
      (m - s * L / σ = m + s * L / σ ↔ L = 0) := by
  have hD : z ^ 2 - σ ^ 2 ≠ 0 := sub_ne_zero.mpr hz
  have hzm : z - σ ≠ 0 := fun h ↦ hD (by linear_combination (z + σ) * h)
  have hzp : z + σ ≠ 0 := fun h ↦ hD (by linear_combination (z - σ) * h)
  have hsne : s ≠ 0 := fun h ↦ by rw [h] at hs; norm_num at hs
  constructor
  · field_simp [hσ, hD, hzm, hzp]
    ring
  · constructor
    · intro h
      have h1 : 2 * s * L / σ = 0 := by
        have h2 : 2 * s * L / σ = s * L / σ + s * L / σ := by ring
        linarith
      have h2 : 2 * s * L = 0 := (div_eq_zero_iff.mp h1).resolve_right hσ
      exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero hsne)
    · intro hL
      rw [hL]
      ring

/-- Setting `N = 0` in the Kerr–Taub-bolt patching matrix `ktbPPlus` recovers the Riemannian Kerr
patching matrix `kerrPPlus`. -/
theorem ktbPPlus_zero_nut (m a z : ℝ) : ktbPPlus m a 0 z = kerrPPlus m a z := by
  rw [ktbPPlus_def, kerrPPlus_def]
  congr 1
  · ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Two-node AE/ALE patching-matrix ansatz with nodes at `z = ±σ`. -/
def twoNodeALEAnsatz (M L A B σ z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (z ^ 2 - σ ^ 2)⁻¹ •
    !![(1 / 2 : ℝ) * (z - M), -(2 * L);
       -(2 * L), -(2 * z ^ 3 + 2 * M * z ^ 2 + 2 * A * z + 2 * B)]

theorem twoNodeALEAnsatz_def (M L A B σ z : ℝ) :
    twoNodeALEAnsatz M L A B σ z =
      (z ^ 2 - σ ^ 2)⁻¹ •
        !![(1 / 2 : ℝ) * (z - M), -(2 * L);
           -(2 * L), -(2 * z ^ 3 + 2 * M * z ^ 2 + 2 * A * z + 2 * B)] := by rfl

/-- Classification of the two-node AE/ALE determinant polynomial identity: fixes `A = M² - 2σ²`,
`B = M A`, and `σ² = M² ± 2L`. -/
theorem twoNodeALE_det_iff (M L A B σ : ℝ) :
    (∀ z : ℝ,
      (1 / 2 : ℝ) * (z - M) * (-(2 * z ^ 3 + 2 * M * z ^ 2 + 2 * A * z + 2 * B)) -
          (-(2 * L)) ^ 2 =
        -((z ^ 2 - σ ^ 2) ^ 2)) ↔
      (A = M ^ 2 - 2 * σ ^ 2 ∧ B = M * A ∧
        (σ ^ 2 = M ^ 2 + 2 * L ∨ σ ^ 2 = M ^ 2 - 2 * L)) := by
  constructor
  · intro hdet
    have hpoly : ∀ z : ℝ,
        (M ^ 2 - A - 2 * σ ^ 2) * z ^ 2 + (M * A - B) * z +
          (M * B - 4 * L ^ 2 + σ ^ 4) = 0 := by
      intro z
      linear_combination hdet z
    obtain ⟨hc2, hc1, hc0⟩ := poly2_zero_coeffs hpoly
    have hA : A = M ^ 2 - 2 * σ ^ 2 := by linarith
    have hB : B = M * A := by linarith
    have hquad : (σ ^ 2 - (M ^ 2 + 2 * L)) * (σ ^ 2 - (M ^ 2 - 2 * L)) = 0 := by
      rw [hB, hA] at hc0
      linarith
    rcases mul_eq_zero.mp hquad with h1 | h2
    · exact ⟨hA, hB, Or.inl (by linarith)⟩
    · exact ⟨hA, hB, Or.inr (by linarith)⟩
  · rintro ⟨hA, hB, hσ | hσ⟩ z
    · rw [hB, hA]
      have h1 : 4 * L ^ 2 = (σ ^ 2 - M ^ 2) ^ 2 := by nlinarith
      nlinarith
    · rw [hB, hA]
      have h1 : 4 * L ^ 2 = (σ ^ 2 - M ^ 2) ^ 2 := by nlinarith
      nlinarith

/-- Equivalence of the matrix determinant condition `det (twoNodeALEAnsatz) = -1` away from
`z = ±σ` with the two-node AE/ALE parameter relations. -/
theorem twoNodeALE_det_mat_iff (M L A B σ : ℝ) :
    (∀ z : ℝ, z ^ 2 ≠ σ ^ 2 → (twoNodeALEAnsatz M L A B σ z).det = -1) ↔
      (A = M ^ 2 - 2 * σ ^ 2 ∧ B = M * A ∧
        (σ ^ 2 = M ^ 2 + 2 * L ∨ σ ^ 2 = M ^ 2 - 2 * L)) := by
  rw [← twoNodeALE_det_iff]
  constructor
  · intro hdet
    have hpoly : ∀ z : ℝ, z ^ 2 ≠ σ ^ 2 →
        (M ^ 2 - A - 2 * σ ^ 2) * z ^ 2 + (M * A - B) * z +
          (M * B - 4 * L ^ 2 + σ ^ 4) = 0 := by
      intro z hz
      have hd := hdet z hz
      rw [twoNodeALEAnsatz_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two_of] at hd
      have hD : z ^ 2 - σ ^ 2 ≠ 0 := sub_ne_zero.mpr hz
      have hmul := congrArg (· * (z ^ 2 - σ ^ 2) ^ 2) hd
      field_simp [hD] at hmul
      linarith
    obtain ⟨hc2, hc1, hc0⟩ := poly2_eq_zero_of_ne_sq hpoly
    intro z
    linear_combination hc2 * z ^ 2 + hc1 * z + hc0
  · intro hpoly z hz
    have hD : z ^ 2 - σ ^ 2 ≠ 0 := sub_ne_zero.mpr hz
    rw [twoNodeALEAnsatz_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two_of]
    have hp := hpoly z
    field_simp [hD]
    linarith

/-- Exact equivalence between Bazaikin's patching matrix `bazaikinPPlus` and the two-node AE/ALE
ansatz under the unimodular `z`-dependent transformation `ghTransformMat α β γ z`. -/
theorem bazaikin_eq_twoNodeALE {a b σ z : ℝ} (hb : 0 < b) (hz : z ^ 2 ≠ σ ^ 2) :
    let α := Real.sqrt (2 * b)
    let β := Real.sqrt (2 / b)
    let γ := a * σ * Real.sqrt (2 / b ^ 3)
    let M := a * σ / b
    let L := σ ^ 2 * (a ^ 2 - b ^ 2) / (2 * b ^ 2)
    let A := M ^ 2 - 2 * σ ^ 2
    let B := M * A
    patchConj (ghTransformMat α β γ z) (bazaikinPPlus a b σ z) =
      twoNodeALEAnsatz M L A B σ z := by
  have hbne : b ≠ 0 := ne_of_gt hb
  have hD : z ^ 2 - σ ^ 2 ≠ 0 := sub_ne_zero.mpr hz
  have h2b_pos : 0 < 2 * b := by positivity
  have hα_pos : 0 < Real.sqrt (2 * b) := Real.sqrt_pos.mpr h2b_pos
  have hα_ne : Real.sqrt (2 * b) ≠ 0 := ne_of_gt hα_pos
  have hα_sq : Real.sqrt (2 * b) ^ 2 = 2 * b := Real.sq_sqrt (le_of_lt h2b_pos)
  have hβ_eq : Real.sqrt (2 / b) = Real.sqrt (2 * b) / b := by
    have h1 : 2 / b = (2 * b) / b ^ 2 := by field_simp [hbne]
    rw [h1, Real.sqrt_div (le_of_lt h2b_pos), Real.sqrt_sq (le_of_lt hb)]
  have hγ_eq : Real.sqrt (2 / b ^ 3) = Real.sqrt (2 * b) / b ^ 2 := by
    have h1 : 2 / b ^ 3 = (2 * b) / (b ^ 2) ^ 2 := by field_simp [hbne]
    rw [h1, Real.sqrt_div (le_of_lt h2b_pos), Real.sqrt_sq (by positivity)]
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [patchConj_def, ghTransformMat_def, bazaikinPPlus_def, ghPatch_def,
      twoNodeALEAnsatz_def, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      smul_eq_mul, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hβ_eq, hγ_eq]
  · field_simp [hα_ne, hbne, hD]
    rw [hα_sq]
    ring
  · field_simp [hα_ne, hbne, hD]
    ring
  · field_simp [hα_ne, hbne, hD]
    ring
  · field_simp [hα_ne, hbne, hD]
    rw [hα_sq]
    ring

/-! ### Section 5.3: Three Nodes -/

/-- Centered cubic node polynomial `Δ(z) = z³ + p_d z + q_d`. -/
def threeNodeDelta (p_d q_d z : ℝ) : ℝ :=
  z ^ 3 + p_d * z + q_d

theorem threeNodeDelta_def (p_d q_d z : ℝ) :
    threeNodeDelta p_d q_d z = z ^ 3 + p_d * z + q_d := by rfl

/-- When the three node locations satisfy `α + β + γ = 0`, the cubic `(z - α)(z - β)(z - γ)`
has the depressed form `z³ + (αβ + βγ + γα) z - αβγ`. -/
theorem threeNodeDelta_of_sum_zero {α β γ : ℝ} (hsum : α + β + γ = 0) (z : ℝ) :
    (z - α) * (z - β) * (z - γ) =
      threeNodeDelta (α * β + β * γ + γ * α) (-(α * β * γ)) z := by
  rw [threeNodeDelta_def]
  linear_combination -(hsum * z ^ 2)

/-- Three-node AF patching-matrix ansatz with linear off-diagonal `ℓ(z) = 2 L (z - C)`. -/
def threeNodeALFAnsatz (M L A B C D E p_d q_d z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (threeNodeDelta p_d q_d z)⁻¹ •
    !![z ^ 3 + 2 * M * z ^ 2 + A * z + B, 2 * L * (z - C);
       2 * L * (z - C), -(z ^ 3) + 2 * M * z ^ 2 + D * z + E]

theorem threeNodeALFAnsatz_def (M L A B C D E p_d q_d z : ℝ) :
    threeNodeALFAnsatz M L A B C D E p_d q_d z =
      (threeNodeDelta p_d q_d z)⁻¹ •
        !![z ^ 3 + 2 * M * z ^ 2 + A * z + B, 2 * L * (z - C);
           2 * L * (z - C), -(z ^ 3) + 2 * M * z ^ 2 + D * z + E] := by rfl

/-- Exact coefficient characterization of the three-node AF determinant identity
`C₁(z) C₂(z) - ℓ(z)² = -Δ(z)²`. -/
theorem threeNodeALF_det_iff (M L A B C D E p_d q_d : ℝ) :
    (∀ z : ℝ,
      (z ^ 3 + 2 * M * z ^ 2 + A * z + B) * (-(z ^ 3) + 2 * M * z ^ 2 + D * z + E) -
          (2 * L * (z - C)) ^ 2 =
        -(threeNodeDelta p_d q_d z ^ 2)) ↔
      (D - A + 4 * M ^ 2 + 2 * p_d = 0 ∧
        E - B + 2 * M * (A + D) + 2 * q_d = 0 ∧
        2 * M * (B + E) + A * D - 4 * L ^ 2 + p_d ^ 2 = 0 ∧
        A * E + B * D + 8 * L ^ 2 * C + 2 * p_d * q_d = 0 ∧
        B * E - 4 * L ^ 2 * C ^ 2 + q_d ^ 2 = 0) := by
  constructor
  · intro hdet
    have hpoly : ∀ z : ℝ,
        (D - A + 4 * M ^ 2 + 2 * p_d) * z ^ 4 +
          (E - B + 2 * M * (A + D) + 2 * q_d) * z ^ 3 +
          (2 * M * (B + E) + A * D - 4 * L ^ 2 + p_d ^ 2) * z ^ 2 +
          (A * E + B * D + 8 * L ^ 2 * C + 2 * p_d * q_d) * z +
          (B * E - 4 * L ^ 2 * C ^ 2 + q_d ^ 2) = 0 := by
      intro z
      have hz := hdet z
      rw [threeNodeDelta_def] at hz
      linear_combination hz
    exact poly4_zero_coeffs hpoly
  · rintro ⟨h4, h3, h2, h1, h0⟩ z
    rw [threeNodeDelta_def]
    linear_combination h4 * z ^ 4 + h3 * z ^ 3 + h2 * z ^ 2 + h1 * z + h0

/-- Three-node multi-SDTN Gibbons–Hawking patching matrix in the ALF gauge (`N = M`):
with `Q(z) = 2 M z² + r z + s`, `C₁ = Δ + Q`, `C₂ = -Δ + Q`, the determinant identity holds
identically and `unitLower (-1)` transforms the matrix to `ghPatch (1 + Q(z) / Δ(z))`. -/
theorem threeNodeMultiSDTN_det_and_gh (M r s p_d q_d z : ℝ) :
    let Δ := threeNodeDelta p_d q_d z
    let Q := 2 * M * z ^ 2 + r * z + s
    let P := Δ⁻¹ • !![Δ + Q, Q; Q, -Δ + Q]
    (Δ + Q) * (-Δ + Q) - Q ^ 2 = -(Δ ^ 2) ∧
      (Δ ≠ 0 → P.det = -1 ∧ patchConj (unitLower (-1)) P = ghPatch (1 + Q / Δ)) := by
  dsimp only
  refine ⟨by ring, fun hΔ ↦ ⟨?_, ?_⟩⟩
  · rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two_of]
    field_simp [hΔ]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [patchConj_def, unitLower_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hΔ] <;> ring

/-- Three-node ALE patching-matrix ansatz with quadratic `q`, linear `ℓ`, and quartic `Q`. -/
def threeNodeALEAnsatz (M L A B C D E p_d q_d z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (threeNodeDelta p_d q_d z)⁻¹ •
    !![(1 / 2 : ℝ) * (z ^ 2 + 2 * M * z + 2 * A), 2 * L * (z - B);
       2 * L * (z - B), -2 * (z ^ 4 - 2 * M * z ^ 3 + C * z ^ 2 + D * z + E)]

theorem threeNodeALEAnsatz_def (M L A B C D E p_d q_d z : ℝ) :
    threeNodeALEAnsatz M L A B C D E p_d q_d z =
      (threeNodeDelta p_d q_d z)⁻¹ •
        !![(1 / 2 : ℝ) * (z ^ 2 + 2 * M * z + 2 * A), 2 * L * (z - B);
           2 * L * (z - B), -2 * (z ^ 4 - 2 * M * z ^ 3 + C * z ^ 2 + D * z + E)] := by rfl

/-- The explicit quartic polynomial in `A` obtained by eliminating `B, C, D, E` from the
three-node ALE determinant condition. -/
def threeNodeALEQuartic (M L p_d q_d : ℝ) : Polynomial ℝ :=
  let r₂ : ℝ := 12 * M
  let r₁ : ℝ := -32 * M ^ 3 - 8 * M * p_d + 2 * q_d
  let r₀ : ℝ := -4 * M * L ^ 2 + 16 * M ^ 5 + 8 * M ^ 3 * p_d - 4 * M ^ 2 * q_d +
    M * p_d ^ 2 - p_d * q_d
  let e₁ : ℝ := -24 * M ^ 2 - 4 * p_d
  let e₀ : ℝ := -4 * L ^ 2 + 16 * M ^ 4 + 8 * M ^ 2 * p_d - 4 * M * q_d + p_d ^ 2
  Polynomial.C (-(r₂ ^ 2)) * Polynomial.X ^ 4 +
    Polynomial.C (-32 * L ^ 2 - 2 * r₂ * r₁) * Polynomial.X ^ 3 +
    Polynomial.C (-8 * L ^ 2 * e₁ - r₁ ^ 2 - 2 * r₂ * r₀) * Polynomial.X ^ 2 +
    Polynomial.C (-8 * L ^ 2 * e₀ - 2 * r₁ * r₀) * Polynomial.X +
    Polynomial.C (4 * L ^ 2 * q_d ^ 2 - r₀ ^ 2)

theorem threeNodeALEQuartic_def (M L p_d q_d : ℝ) :
    threeNodeALEQuartic M L p_d q_d =
      let r₂ : ℝ := 12 * M
      let r₁ : ℝ := -32 * M ^ 3 - 8 * M * p_d + 2 * q_d
      let r₀ : ℝ := -4 * M * L ^ 2 + 16 * M ^ 5 + 8 * M ^ 3 * p_d - 4 * M ^ 2 * q_d +
        M * p_d ^ 2 - p_d * q_d
      let e₁ : ℝ := -24 * M ^ 2 - 4 * p_d
      let e₀ : ℝ := -4 * L ^ 2 + 16 * M ^ 4 + 8 * M ^ 2 * p_d - 4 * M * q_d + p_d ^ 2
      Polynomial.C (-(r₂ ^ 2)) * Polynomial.X ^ 4 +
        Polynomial.C (-32 * L ^ 2 - 2 * r₂ * r₁) * Polynomial.X ^ 3 +
        Polynomial.C (-8 * L ^ 2 * e₁ - r₁ ^ 2 - 2 * r₂ * r₀) * Polynomial.X ^ 2 +
        Polynomial.C (-8 * L ^ 2 * e₀ - 2 * r₁ * r₀) * Polynomial.X +
        Polynomial.C (4 * L ^ 2 * q_d ^ 2 - r₀ ^ 2) := by rfl

/-- The `A⁴` coefficient of `threeNodeALEQuartic` is `-144 M²`, and its degree is at most `4`. -/
theorem threeNodeALEQuartic_degree_and_lead (M L p_d q_d : ℝ) :
    (threeNodeALEQuartic M L p_d q_d).coeff 4 = -(144 * M ^ 2) ∧
      (threeNodeALEQuartic M L p_d q_d).natDegree ≤ 4 := by
  rw [threeNodeALEQuartic_def]
  constructor
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
    ring
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    have h0 : n ≠ 0 := by omega
    have h1 : 1 ≠ n := by omega
    have h2 : n ≠ 2 := by omega
    have h3 : n ≠ 3 := by omega
    have h4 : n ≠ 4 := by omega
    simp [h0, h1, h2, h3, h4]

/-- Three-node ALE determinant reduction: the polynomial determinant identity determines
`C, D, E` explicitly in terms of `(A, M, L, p_d, q_d)`, fixes `4 L² B = M E + A D - p_d q_d`,
and forces `A` to be a root of `threeNodeALEQuartic M L p_d q_d`. -/
theorem threeNodeALE_det_reduction {M L A B C D E p_d q_d : ℝ}
    (hdet : ∀ z : ℝ,
      ((1 / 2 : ℝ) * (z ^ 2 + 2 * M * z + 2 * A)) *
          (-2 * (z ^ 4 - 2 * M * z ^ 3 + C * z ^ 2 + D * z + E)) -
          (2 * L * (z - B)) ^ 2 =
        -(threeNodeDelta p_d q_d z ^ 2)) :
    C = -2 * A + 4 * M ^ 2 + 2 * p_d ∧
      D = 8 * A * M - 8 * M ^ 3 - 4 * M * p_d + 2 * q_d ∧
      E = 4 * A ^ 2 - 24 * A * M ^ 2 - 4 * A * p_d - 4 * L ^ 2 +
          16 * M ^ 4 + 8 * M ^ 2 * p_d - 4 * M * q_d + p_d ^ 2 ∧
      4 * L ^ 2 * B = M * E + A * D - p_d * q_d ∧
      Polynomial.eval A (threeNodeALEQuartic M L p_d q_d) = 0 := by
  have hpoly : ∀ z : ℝ,
      (-(C - 4 * M ^ 2 + 2 * A) + 2 * p_d) * z ^ 4 +
        (-(D + 2 * M * C - 4 * A * M) + 2 * q_d) * z ^ 3 +
        (-(E + 2 * M * D + 2 * A * C) - 4 * L ^ 2 + p_d ^ 2) * z ^ 2 +
        (-(2 * M * E + 2 * A * D) + 8 * L ^ 2 * B + 2 * p_d * q_d) * z +
        (-(2 * A * E) - 4 * L ^ 2 * B ^ 2 + q_d ^ 2) = 0 := by
    intro z
    have hz := hdet z
    rw [threeNodeDelta_def] at hz
    linear_combination hz
  obtain ⟨hc4, hc3, hc2, hc1, hc0⟩ := poly4_zero_coeffs hpoly
  have hC : C = -2 * A + 4 * M ^ 2 + 2 * p_d := by linarith
  have hD : D = 8 * A * M - 8 * M ^ 3 - 4 * M * p_d + 2 * q_d := by
    rw [hC] at hc3
    linarith
  have hE : E = 4 * A ^ 2 - 24 * A * M ^ 2 - 4 * A * p_d - 4 * L ^ 2 +
      16 * M ^ 4 + 8 * M ^ 2 * p_d - 4 * M * q_d + p_d ^ 2 := by
    rw [hC, hD] at hc2
    linarith
  have hB : 4 * L ^ 2 * B = M * E + A * D - p_d * q_d := by linarith
  have hquart : Polynomial.eval A (threeNodeALEQuartic M L p_d q_d) = 0 := by
    have helim : 4 * L ^ 2 * (q_d ^ 2 - 2 * A * E) - (M * E + A * D - p_d * q_d) ^ 2 = 0 := by
      rw [← hB]
      linear_combination 4 * L ^ 2 * hc0
    rw [threeNodeALEQuartic_def]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [hD, hE] at helim
    linear_combination helim
  exact ⟨hC, hD, hE, hB, hquart⟩

/-- Conversely, when `L ≠ 0`, any root `A` of `threeNodeALEQuartic` defines explicit values
`C, D, E, B` solving the three-node ALE determinant identity identically. -/
theorem threeNodeALE_det_of_quartic {M L A p_d q_d : ℝ} (hL : L ≠ 0)
    (hroot : Polynomial.eval A (threeNodeALEQuartic M L p_d q_d) = 0) :
    let C := -2 * A + 4 * M ^ 2 + 2 * p_d
    let D := 8 * A * M - 8 * M ^ 3 - 4 * M * p_d + 2 * q_d
    let E := 4 * A ^ 2 - 24 * A * M ^ 2 - 4 * A * p_d - 4 * L ^ 2 +
        16 * M ^ 4 + 8 * M ^ 2 * p_d - 4 * M * q_d + p_d ^ 2
    let B := (M * E + A * D - p_d * q_d) / (4 * L ^ 2)
    ∀ z : ℝ,
      ((1 / 2 : ℝ) * (z ^ 2 + 2 * M * z + 2 * A)) *
          (-2 * (z ^ 4 - 2 * M * z ^ 3 + C * z ^ 2 + D * z + E)) -
          (2 * L * (z - B)) ^ 2 =
        -(threeNodeDelta p_d q_d z ^ 2) := by
  dsimp only
  intro z
  rw [threeNodeDelta_def]
  rw [threeNodeALEQuartic_def] at hroot
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] at hroot
  have h4L : 4 * L ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hL)
  field_simp [h4L]
  linear_combination 4 * hroot

/-! ### Appendix 1: Double Poles -/

/-- Extremal limit `a² = m²` (`σ = 0`) of Lorentzian Kerr: `lorentzianKerrPPlus` develops a
double pole `(z²)⁻¹` at `z = 0` while preserving `det P_+ = 1`. -/
theorem extremal_lorentzianKerr_doublePole {m a z : ℝ} (hσ : a ^ 2 = m ^ 2) (hz : z ≠ 0) :
    lorentzianKerrPPlus m a z =
        !![1 + 2 * m / z + 2 * m ^ 2 / z ^ 2, 2 * m * a / z ^ 2;
           2 * m * a / z ^ 2, 1 - 2 * m / z + 2 * m ^ 2 / z ^ 2] ∧
      (lorentzianKerrPPlus m a z).det = 1 := by
  have hD : z ^ 2 - (m ^ 2 - a ^ 2) ≠ 0 := by
    rw [hσ, sub_self, sub_zero]
    exact pow_ne_zero 2 hz
  refine ⟨?_, det_lorentzianKerrPPlus hD⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lorentzianKerrPPlus_def, hσ] <;>
    field_simp [hz] <;> ring

/-- Extremal limit `m² + a² = 0` (`σ = 0`) of Riemannian Kerr forces `m = a = 0` and recovers
the flat-space patching matrix `diag(1, -1)`. -/
theorem extremal_riemannianKerr_flat {m a : ℝ} (hσ : m ^ 2 + a ^ 2 = 0) :
    m = 0 ∧ a = 0 ∧ ∀ z : ℝ, z ≠ 0 → kerrPPlus m a z = !![1, 0; 0, -1] := by
  have hm : m = 0 := by nlinarith [sq_nonneg m, sq_nonneg a]
  have ha : a = 0 := by nlinarith [sq_nonneg m, sq_nonneg a]
  refine ⟨hm, ha, fun z hz ↦ ?_⟩
  subst hm ha
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kerrPPlus_def] <;>
    field_simp [hz]

/-- Extremal limit `m² + ℓ² = 0` (`σ = 0`) of Lorentzian Taub-NUT forces `m = ℓ = 0` and
recovers the flat Minkowski patching matrix `diag(1, 1)`. -/
theorem extremal_lorentzianTaubNut_flat {m ℓ : ℝ} (hσ : m ^ 2 + ℓ ^ 2 = 0) :
    m = 0 ∧ ℓ = 0 ∧ ∀ z : ℝ, z ≠ 0 → lorentzianTaubNutPPlus m ℓ z = !![1, 0; 0, 1] := by
  have hm : m = 0 := by nlinarith [sq_nonneg m, sq_nonneg ℓ]
  have hℓ : ℓ = 0 := by nlinarith [sq_nonneg m, sq_nonneg ℓ]
  refine ⟨hm, hℓ, fun z hz ↦ ?_⟩
  subst hm hℓ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lorentzianTaubNutPPlus_def] <;>
    field_simp [hz]

/-- Extremal limit `N = m` (`σ = 0`) of Riemannian Taub-NUT: the pole at `z = 0` cancels to a
simple pole, and congruence by `unitLower (-1)` yields self-dual Taub-NUT `sdtnPPlus`. -/
theorem extremal_riemannianTaubNut_sdtn (m : ℝ) {z : ℝ} (hz : z ≠ 0) :
    taubNutPTildePlus m m z = !![1 + 2 * m / z, 2 * m / z; 2 * m / z, -1 + 2 * m / z] ∧
      patchConj (unitLower (-1)) (taubNutPTildePlus m m z) = sdtnPPlus m z := by
  have heval : taubNutPTildePlus m m z =
      !![1 + 2 * m / z, 2 * m / z; 2 * m / z, -1 + 2 * m / z] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [taubNutPTildePlus_def] <;>
      field_simp [hz] <;> ring
  refine ⟨heval, ?_⟩
  rw [heval]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [patchConj_def, unitLower_def, sdtnPPlus_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Axisymmetric dipole Gibbons–Hawking potential `V(r, z) = z / (r² + z²)^(3/2)`. -/
def dipoleV (p : ℝ × ℝ) : ℝ :=
  p.2 / (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ 3

theorem dipoleV_def (p : ℝ × ℝ) :
    dipoleV p = p.2 / (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ 3 := by rfl

private lemma hasDerivAt_dipoleV_r (r z : ℝ) (hr : 0 < r) :
    HasDerivAt (fun r' ↦ dipoleV (r', z))
      (-(3 * r * z) / (Real.sqrt (r ^ 2 + z ^ 2)) ^ 5) r := by
  have hpos : 0 < r ^ 2 + z ^ 2 := by positivity
  have hne : r ^ 2 + z ^ 2 ≠ 0 := ne_of_gt hpos
  have hsq : Real.sqrt (r ^ 2 + z ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have h1 : HasDerivAt (fun r' ↦ r' ^ 2 + z ^ 2) (2 * r) r := by
    simpa using HasDerivAt.add_const (z ^ 2) (hasDerivAt_pow 2 r)
  have h2 : HasDerivAt (fun r' ↦ Real.sqrt (r' ^ 2 + z ^ 2))
      (r / Real.sqrt (r ^ 2 + z ^ 2)) r := by
    have h := h1.sqrt hne
    convert h using 1
    field_simp [hsq]
  have h3 := (hasDerivAt_const r z).fun_div (h2.fun_pow 3) (pow_ne_zero 3 hsq)
  have hfn : (fun r' ↦ dipoleV (r', z)) =
      fun r' ↦ z / (Real.sqrt (r' ^ 2 + z ^ 2)) ^ 3 := rfl
  rw [hfn]
  convert h3 using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  field_simp [hsq]
  ring

private lemma hasDerivAt_dipoleV_z (r z : ℝ) (hr : 0 < r) :
    HasDerivAt (fun z' ↦ dipoleV (r, z'))
      ((r ^ 2 - 2 * z ^ 2) / (Real.sqrt (r ^ 2 + z ^ 2)) ^ 5) z := by
  have hpos : 0 < r ^ 2 + z ^ 2 := by positivity
  have hne : r ^ 2 + z ^ 2 ≠ 0 := ne_of_gt hpos
  have hsq : Real.sqrt (r ^ 2 + z ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hsq2 : Real.sqrt (r ^ 2 + z ^ 2) ^ 2 = r ^ 2 + z ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  have h1 : HasDerivAt (fun z' ↦ r ^ 2 + z' ^ 2) (2 * z) z := by
    simpa using HasDerivAt.const_add (r ^ 2) (hasDerivAt_pow 2 z)
  have h2 : HasDerivAt (fun z' ↦ Real.sqrt (r ^ 2 + z' ^ 2))
      (z / Real.sqrt (r ^ 2 + z ^ 2)) z := by
    have h := h1.sqrt hne
    convert h using 1
    field_simp [hsq]
  have h3 := (hasDerivAt_id' z).fun_div (h2.fun_pow 3) (pow_ne_zero 3 hsq)
  have hfn : (fun z' ↦ dipoleV (r, z')) =
      fun z' ↦ z' / (Real.sqrt (r ^ 2 + z' ^ 2)) ^ 3 := rfl
  rw [hfn]
  convert h3 using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  field_simp [hsq]
  rw [hsq2]
  ring

private lemma hasDerivAt_dipoleV_rr (r z : ℝ) (hr : 0 < r) :
    HasDerivAt (fun r' ↦ partialR dipoleV (r', z))
      ((12 * r ^ 2 * z - 3 * z ^ 3) / (Real.sqrt (r ^ 2 + z ^ 2)) ^ 7) r := by
  have hpos : 0 < r ^ 2 + z ^ 2 := by positivity
  have hne : r ^ 2 + z ^ 2 ≠ 0 := ne_of_gt hpos
  have hsq : Real.sqrt (r ^ 2 + z ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hsq2 : Real.sqrt (r ^ 2 + z ^ 2) ^ 2 = r ^ 2 + z ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  have hev : (fun r' ↦ partialR dipoleV (r', z)) =ᶠ[nhds r]
      (fun r' ↦ -(3 * r' * z) / (Real.sqrt (r' ^ 2 + z ^ 2)) ^ 5) := by
    filter_upwards [Ioi_mem_nhds hr] with r' hr'
    rw [partialR_def, (hasDerivAt_dipoleV_r r' z hr').deriv]
  have hnum : HasDerivAt (fun r' ↦ -(3 * r' * z)) (-(3 * z)) r := by
    have h1 := ((hasDerivAt_id' r).const_mul 3).mul_const z
    simpa [mul_assoc] using h1.fun_neg
  have h1 : HasDerivAt (fun r' ↦ r' ^ 2 + z ^ 2) (2 * r) r := by
    simpa using HasDerivAt.add_const (z ^ 2) (hasDerivAt_pow 2 r)
  have h2 : HasDerivAt (fun r' ↦ Real.sqrt (r' ^ 2 + z ^ 2))
      (r / Real.sqrt (r ^ 2 + z ^ 2)) r := by
    have h := h1.sqrt hne
    convert h using 1
    field_simp [hsq]
  have hq := hnum.fun_div (h2.fun_pow 5) (pow_ne_zero 5 hsq)
  refine (hq.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  field_simp [hsq]
  rw [hsq2]
  ring

private lemma hasDerivAt_dipoleV_zz (r z : ℝ) (hr : 0 < r) :
    HasDerivAt (fun z' ↦ partialZ dipoleV (r, z'))
      ((-(9 * r ^ 2 * z) + 6 * z ^ 3) / (Real.sqrt (r ^ 2 + z ^ 2)) ^ 7) z := by
  have hpos : 0 < r ^ 2 + z ^ 2 := by positivity
  have hne : r ^ 2 + z ^ 2 ≠ 0 := ne_of_gt hpos
  have hsq : Real.sqrt (r ^ 2 + z ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hsq2 : Real.sqrt (r ^ 2 + z ^ 2) ^ 2 = r ^ 2 + z ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  have hev : (fun z' ↦ partialZ dipoleV (r, z')) =ᶠ[nhds z]
      (fun z' ↦ (r ^ 2 - 2 * z' ^ 2) / (Real.sqrt (r ^ 2 + z' ^ 2)) ^ 5) := by
    filter_upwards with z'
    rw [partialZ_def, (hasDerivAt_dipoleV_z r z' hr).deriv]
  have hnum : HasDerivAt (fun z' ↦ r ^ 2 - 2 * z' ^ 2) (-(4 * z)) z := by
    have h1 := (hasDerivAt_const z (r ^ 2)).fun_sub ((hasDerivAt_pow 2 z).const_mul 2)
    convert h1 using 1
    ring
  have h1 : HasDerivAt (fun z' ↦ r ^ 2 + z' ^ 2) (2 * z) z := by
    simpa using HasDerivAt.const_add (r ^ 2) (hasDerivAt_pow 2 z)
  have h2 : HasDerivAt (fun z' ↦ Real.sqrt (r ^ 2 + z' ^ 2))
      (z / Real.sqrt (r ^ 2 + z ^ 2)) z := by
    have h := h1.sqrt hne
    convert h using 1
    field_simp [hsq]
  have hq := hnum.fun_div (h2.fun_pow 5) (pow_ne_zero 5 hsq)
  refine (hq.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  field_simp [hsq]
  rw [hsq2]
  ring

/-- The dipole Gibbons–Hawking potential is cylindrically harmonic for `r > 0`. -/
theorem cylLaplacian_dipoleV {p : ℝ × ℝ} (hr : 0 < p.1) : cylLaplacian dipoleV p = 0 := by
  have hpos : 0 < p.1 ^ 2 + p.2 ^ 2 := by positivity
  have hsq : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hsq2 : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ^ 2 = p.1 ^ 2 + p.2 ^ 2 :=
    Real.sq_sqrt (le_of_lt hpos)
  rw [cylLaplacian_def, partialR_def, partialR_def, partialZ_def,
    (hasDerivAt_dipoleV_rr p.1 p.2 hr).deriv,
    (hasDerivAt_dipoleV_r p.1 p.2 hr).deriv,
    (hasDerivAt_dipoleV_zz p.1 p.2 hr).deriv]
  field_simp [ne_of_gt hr, hsq]
  rw [hsq2]
  ring

/-- On the positive axis `r = 0, z > 0`, the dipole potential equals `z⁻²` (a double pole at
the origin). -/
theorem dipoleV_axis {z : ℝ} (hz : 0 < z) : dipoleV (0, z) = z ^ (-2 : ℤ) := by
  rw [dipoleV_def, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (le_of_lt hz),
    _root_.zpow_neg, zpow_ofNat]
  field_simp [ne_of_gt hz]

/-- Quartic polynomial `Q(z)` appearing in the Tomimatsu–Sato `δ = 2` patching matrix. -/
def tsQ (p z : ℝ) : ℝ :=
  p ^ 2 * (z ^ 2 - 1) ^ 2 + 4 * p * z * (z ^ 2 + 1) + 8 * z ^ 2

theorem tsQ_def (p z : ℝ) :
    tsQ p z = p ^ 2 * (z ^ 2 - 1) ^ 2 + 4 * p * z * (z ^ 2 + 1) + 8 * z ^ 2 := by rfl

/-- Top-rod Lorentzian patching matrix `P_+(z)` of the Tomimatsu–Sato `δ = 2` solution. -/
def tsPPlus (p q z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![tsQ p z / (p ^ 2 * (z ^ 2 - 1) ^ 2),
     8 * q * z ^ 2 / (p ^ 2 * (z ^ 2 - 1) ^ 2);
     8 * q * z ^ 2 / (p ^ 2 * (z ^ 2 - 1) ^ 2),
     (p ^ 4 * (z ^ 2 - 1) ^ 4 + 64 * q ^ 2 * z ^ 4) /
       (p ^ 2 * (z ^ 2 - 1) ^ 2 * tsQ p z)]

theorem tsPPlus_def (p q z : ℝ) :
    tsPPlus p q z =
      !![tsQ p z / (p ^ 2 * (z ^ 2 - 1) ^ 2),
         8 * q * z ^ 2 / (p ^ 2 * (z ^ 2 - 1) ^ 2);
         8 * q * z ^ 2 / (p ^ 2 * (z ^ 2 - 1) ^ 2),
         (p ^ 4 * (z ^ 2 - 1) ^ 4 + 64 * q ^ 2 * z ^ 4) /
           (p ^ 2 * (z ^ 2 - 1) ^ 2 * tsQ p z)] := by rfl

@[simp]
theorem tsPPlus_apply_00 (p q z : ℝ) :
    tsPPlus p q z 0 0 = tsQ p z / (p ^ 2 * (z ^ 2 - 1) ^ 2) := by rfl

@[simp]
theorem tsPPlus_apply_01 (p q z : ℝ) :
    tsPPlus p q z 0 1 = 8 * q * z ^ 2 / (p ^ 2 * (z ^ 2 - 1) ^ 2) := by rfl

@[simp]
theorem tsPPlus_apply_10 (p q z : ℝ) :
    tsPPlus p q z 1 0 = 8 * q * z ^ 2 / (p ^ 2 * (z ^ 2 - 1) ^ 2) := by rfl

@[simp]
theorem tsPPlus_apply_11 (p q z : ℝ) :
    tsPPlus p q z 1 1 =
      (p ^ 4 * (z ^ 2 - 1) ^ 4 + 64 * q ^ 2 * z ^ 4) /
        (p ^ 2 * (z ^ 2 - 1) ^ 2 * tsQ p z) := by rfl

/-- Sum-of-squares identity for `tsQ` under `p² + q² = 1`. -/
theorem tsQ_sum_of_squares {p q : ℝ} (hpq : p ^ 2 + q ^ 2 = 1) (z : ℝ) :
    tsQ p z = (p * (z ^ 2 + 1) + 2 * z) ^ 2 + 4 * q ^ 2 * z ^ 2 := by
  rw [tsQ_def]
  have hq : q ^ 2 = 1 - p ^ 2 := by linarith
  rw [hq]
  ring

/-- Strict positivity of `tsQ` on `ℝ` whenever `p² + q² = 1`, `p ≠ 0`, and `q ≠ 0`
(so `tsQ` has no real zeros). -/
theorem tsQ_pos {p q : ℝ} (hpq : p ^ 2 + q ^ 2 = 1) (hp : p ≠ 0) (hq : q ≠ 0) (z : ℝ) :
    0 < tsQ p z := by
  rw [tsQ_sum_of_squares hpq z]
  by_cases hz : z = 0
  · subst hz
    have h1 : 0 < p ^ 2 := sq_pos_of_ne_zero hp
    linarith
  · have h1 : 0 ≤ (p * (z ^ 2 + 1) + 2 * z) ^ 2 := sq_nonneg _
    have h2 : 0 < 4 * q ^ 2 * z ^ 2 := by positivity
    linarith

/-- Determinant of the Tomimatsu–Sato `δ = 2` patching matrix equals `1` away from the double
poles `z = ±1` and any zeros of `tsQ`. -/
theorem det_tsPPlus {p q z : ℝ} (hp : p ≠ 0) (hz : z ^ 2 ≠ 1) (hQ : tsQ p z ≠ 0) :
    (tsPPlus p q z).det = 1 := by
  have hD : p ^ 2 * (z ^ 2 - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hp) (pow_ne_zero 2 (sub_ne_zero.mpr hz))
  rw [tsPPlus_def, Matrix.det_fin_two_of]
  field_simp [hD, hQ]
  ring

private lemma isBigO_div_pow_atTop {f g : ℝ → ℝ} {k m : ℕ} {C c : ℝ}
    (hc : 0 < c)
    (hf : ∀ᶠ z : ℝ in atTop, |f z| ≤ C * z ^ k)
    (hg : ∀ᶠ z : ℝ in atTop, c * z ^ m ≤ |g z|) :
    (fun z ↦ f z / g z) =O[atTop] (fun z : ℝ ↦ z ^ ((k : ℤ) - (m : ℤ))) := by
  refine Asymptotics.isBigO_iff.mpr ⟨max C 0 / c, ?_⟩
  filter_upwards [hf, hg, eventually_gt_atTop (0 : ℝ)] with z hfz hgz hz
  have hzm : 0 < z ^ m := pow_pos hz m
  have hczm : 0 < c * z ^ m := mul_pos hc hzm
  have hgpos : 0 < |g z| := lt_of_lt_of_le hczm hgz
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (zpow_pos hz _)]
  have hpow : z ^ k / z ^ m = z ^ ((k : ℤ) - (m : ℤ)) := by
    rw [zpow_sub₀ (ne_of_gt hz), zpow_natCast, zpow_natCast]
  calc
    |f z| / |g z| ≤ (C * z ^ k) / (c * z ^ m) := by
      have h1 : |f z| ≤ C * z ^ k := hfz
      have h2 : |f z| / |g z| ≤ (C * z ^ k) / |g z| :=
        div_le_div_of_nonneg_right h1 (le_of_lt hgpos)
      have hCzk : 0 ≤ C * z ^ k := le_trans (abs_nonneg _) hfz
      have h3 : (C * z ^ k) / |g z| ≤ (C * z ^ k) / (c * z ^ m) :=
        div_le_div_of_nonneg_left hCzk hczm hgz
      exact le_trans h2 h3
    _ ≤ (max C 0 * z ^ k) / (c * z ^ m) := by
      gcongr
      exact le_max_left C 0
    _ = max C 0 / c * z ^ ((k : ℤ) - (m : ℤ)) := by
      rw [← hpow]
      ring

private lemma tsQ_eventually_lower {p : ℝ} (hp : p ≠ 0) :
    ∀ᶠ z : ℝ in atTop, (p ^ 2 / 2) * z ^ 4 ≤ tsQ p z := by
  have hp2 : 0 < p ^ 2 := sq_pos_of_ne_zero hp
  let R : ℝ := max 2 (2 * (4 * |p| + 2 * p ^ 2 + 8 + 4 * |p|) / p ^ 2 + 1)
  filter_upwards [eventually_ge_atTop R] with z hz
  have hz2 : 2 ≤ z := le_trans (le_max_left _ _) hz
  have hz1 : 1 ≤ z := by linarith
  have hzR : 2 * (4 * |p| + 2 * p ^ 2 + 8 + 4 * |p|) / p ^ 2 < z :=
    lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hz)
  have hlin : (4 * |p| + 2 * p ^ 2 + 8 + 4 * |p|) ≤ (p ^ 2 / 2) * z := by
    have h1 := (div_lt_iff₀ hp2).mp hzR
    linarith
  have hpow3 : z ^ 3 ≤ z ^ 3 := le_rfl
  have hpow2 : z ^ 2 ≤ z ^ 3 := by nlinarith
  have hpow1 : z ≤ z ^ 3 := by nlinarith
  have h1_le : 1 ≤ z ^ 3 := by nlinarith
  have hpz3 : -(4 * |p| * z ^ 3) ≤ 4 * p * z ^ 3 := by
    have h : -|p| ≤ p := neg_abs_le p
    have hz3 : 0 ≤ z ^ 3 := by positivity
    nlinarith
  have hpz1 : -(4 * |p| * z) ≤ 4 * p * z := by
    have h : -|p| ≤ p := neg_abs_le p
    have hz0 : 0 ≤ z := by positivity
    nlinarith
  have hrem : -(4 * |p| + 2 * p ^ 2 + 8 + 4 * |p|) * z ^ 3 ≤
      -(2 * p ^ 2 * z ^ 2) + p ^ 2 + 4 * p * z ^ 3 + 4 * p * z + 8 * z ^ 2 := by
    nlinarith [sq_nonneg p, abs_nonneg p]
  have hmain : (p ^ 2 / 2) * z ^ 4 = p ^ 2 * z ^ 4 - (p ^ 2 / 2) * z * z ^ 3 := by ring
  rw [tsQ_def]
  have hexp : p ^ 2 * (z ^ 2 - 1) ^ 2 + 4 * p * z * (z ^ 2 + 1) + 8 * z ^ 2 =
      p ^ 2 * z ^ 4 + (-(2 * p ^ 2 * z ^ 2) + p ^ 2 + 4 * p * z ^ 3 + 4 * p * z + 8 * z ^ 2) := by
    ring
  rw [hexp]
  have hz3_nn : 0 ≤ z ^ 3 := by positivity
  nlinarith

/-- Asymptotically flat (AF) expansion of the Tomimatsu–Sato `δ = 2` patching matrix as `z → +∞`,
with mass `m = 2 / p` and angular momentum `L = -4 q / p²`. -/
theorem tsPPlus_asymptotics {p q : ℝ} (hp : p ≠ 0) :
    ((fun z ↦ tsPPlus p q z 0 0 - (1 + 2 * (2 / p) / z)) =O[atTop]
        (fun z : ℝ ↦ z ^ (-2 : ℤ))) ∧
      ((fun z ↦ tsPPlus p q z 0 1 - (-(2 * (-(4 * q / p ^ 2)) / z ^ 2))) =O[atTop]
        (fun z : ℝ ↦ z ^ (-3 : ℤ))) ∧
      ((fun z ↦ tsPPlus p q z 1 1 - (1 - 2 * (2 / p) / z)) =O[atTop]
        (fun z : ℝ ↦ z ^ (-2 : ℤ))) := by
  have hp2 : 0 < p ^ 2 := sq_pos_of_ne_zero hp
  have hsq_lb : ∀ z : ℝ, 2 ≤ z → z ^ 4 / 4 ≤ (z ^ 2 - 1) ^ 2 := fun z hz ↦ by
    have h1 : z ^ 2 / 2 ≤ z ^ 2 - 1 := by nlinarith
    have h2 : 0 ≤ z ^ 2 / 2 := by positivity
    have h3 : (z ^ 2 / 2) ^ 2 ≤ (z ^ 2 - 1) ^ 2 := pow_le_pow_left₀ h2 h1 2
    linarith
  have h00 : (fun z ↦ tsPPlus p q z 0 0 - (1 + 2 * (2 / p) / z)) =O[atTop]
      (fun z : ℝ ↦ z ^ (-2 : ℤ)) := by
    have hdiv : (fun z ↦ (8 * z ^ 3 + 12 * p * z ^ 2 - 4 * p) /
        (p ^ 2 * z * (z ^ 2 - 1) ^ 2)) =O[atTop] (fun z : ℝ ↦ z ^ ((3 : ℤ) - (5 : ℤ))) := by
      refine isBigO_div_pow_atTop (C := 8 + 16 * |p|) (c := p ^ 2 / 4) (by positivity) ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
        have h1 : (1 : ℝ) ≤ z ^ 3 := one_le_pow₀ hz
        have h2 : z ^ 2 ≤ z ^ 3 := pow_le_pow_right₀ hz (by norm_num)
        have h3 : |8 * z ^ 3 + 12 * p * z ^ 2 - 4 * p| ≤
            |8 * z ^ 3| + |12 * p * z ^ 2| + |4 * p| := by
          calc
            |8 * z ^ 3 + 12 * p * z ^ 2 - 4 * p|
              ≤ |8 * z ^ 3 + 12 * p * z ^ 2| + |4 * p| := abs_sub _ _
            _ ≤ |8 * z ^ 3| + |12 * p * z ^ 2| + |4 * p| := by gcongr; exact abs_add_le _ _
        have hz3 : 0 ≤ z ^ 3 := by positivity
        have hz2 : 0 ≤ z ^ 2 := by positivity
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8),
          abs_of_nonneg hz3, abs_of_nonneg hz2, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at h3
        nlinarith [abs_nonneg p]
      · filter_upwards [eventually_ge_atTop (2 : ℝ)] with z hz
        have hz1 : 0 < z ^ 2 - 1 := by nlinarith
        have hpos : 0 < p ^ 2 * z * (z ^ 2 - 1) ^ 2 := by positivity
        rw [abs_of_pos hpos]
        have hmul : (p ^ 2 * z) * (z ^ 4 / 4) ≤ (p ^ 2 * z) * (z ^ 2 - 1) ^ 2 :=
          mul_le_mul_of_nonneg_left (hsq_lb z hz) (by positivity)
        linarith
    have hdiv' : (fun z ↦ (8 * z ^ 3 + 12 * p * z ^ 2 - 4 * p) /
        (p ^ 2 * z * (z ^ 2 - 1) ^ 2)) =O[atTop] (fun z : ℝ ↦ z ^ (-2 : ℤ)) := by
      simpa using hdiv
    refine hdiv'.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with z hz
    have hzne : z ≠ 0 := by linarith
    have hz1 : z ^ 2 - 1 ≠ 0 := by nlinarith
    simp only [tsPPlus_apply_00, tsQ_def]
    field_simp [hp, hzne, hz1]
    ring
  have h01 : (fun z ↦ tsPPlus p q z 0 1 - (-(2 * (-(4 * q / p ^ 2)) / z ^ 2))) =O[atTop]
      (fun z : ℝ ↦ z ^ (-3 : ℤ)) := by
    have hdiv : (fun z ↦ (8 * q * (2 * z ^ 2 - 1)) /
        (p ^ 2 * z ^ 2 * (z ^ 2 - 1) ^ 2)) =O[atTop] (fun z : ℝ ↦ z ^ ((2 : ℤ) - (6 : ℤ))) := by
      refine isBigO_div_pow_atTop (C := 24 * |q|) (c := p ^ 2 / 4) (by positivity) ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
        have hz2 : 1 ≤ z ^ 2 := by nlinarith
        have h1 : |2 * z ^ 2 - 1| ≤ 3 * z ^ 2 := by
          rw [abs_of_nonneg (by nlinarith)]
          nlinarith
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
        nlinarith [abs_nonneg q]
      · filter_upwards [eventually_ge_atTop (2 : ℝ)] with z hz
        have hz1 : 0 < z ^ 2 - 1 := by nlinarith
        have hpos : 0 < p ^ 2 * z ^ 2 * (z ^ 2 - 1) ^ 2 := by positivity
        rw [abs_of_pos hpos]
        have hmul : (p ^ 2 * z ^ 2) * (z ^ 4 / 4) ≤ (p ^ 2 * z ^ 2) * (z ^ 2 - 1) ^ 2 :=
          mul_le_mul_of_nonneg_left (hsq_lb z hz) (by positivity)
        linarith
    have hdiv4 : (fun z ↦ (8 * q * (2 * z ^ 2 - 1)) /
        (p ^ 2 * z ^ 2 * (z ^ 2 - 1) ^ 2)) =O[atTop] (fun z : ℝ ↦ z ^ (-4 : ℤ)) := by
      simpa using hdiv
    have hle : (fun z : ℝ ↦ z ^ (-4 : ℤ)) =O[atTop] (fun z : ℝ ↦ z ^ (-3 : ℤ)) := by
      refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
      have hpos : 0 < z := lt_of_lt_of_le zero_lt_one hz
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (zpow_pos hpos _),
        abs_of_pos (zpow_pos hpos _)]
      exact zpow_le_zpow_right₀ hz (by norm_num)
    refine (hdiv4.trans hle).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with z hz
    have hzne : z ≠ 0 := by linarith
    have hz1 : z ^ 2 - 1 ≠ 0 := by nlinarith
    simp only [tsPPlus_apply_01]
    field_simp [hp, hzne, hz1]
    ring
  have h11 : (fun z ↦ tsPPlus p q z 1 1 - (1 - 2 * (2 / p) / z)) =O[atTop]
      (fun z : ℝ ↦ z ^ (-2 : ℤ)) := by
    let c7 := 8 * p ^ 2
    let c6 := 32 * p - 12 * p ^ 3
    let c5 := 64 * q ^ 2
    let c4 := 28 * p ^ 3 - 64 * p
    let c3 := -(24 * p ^ 2)
    let c2 := 32 * p - 20 * p ^ 3
    let c1 := 16 * p ^ 2
    let c0 := 4 * p ^ 3
    let num : ℝ → ℝ := fun z ↦
      c7 * z ^ 7 + c6 * z ^ 6 + c5 * z ^ 5 + c4 * z ^ 4 +
        c3 * z ^ 3 + c2 * z ^ 2 + c1 * z + c0
    let C : ℝ := |c7| + |c6| + |c5| + |c4| + |c3| + |c2| + |c1| + |c0|
    have hdiv : (fun z ↦ num z / (p ^ 2 * z * (z ^ 2 - 1) ^ 2 * tsQ p z)) =O[atTop]
        (fun z : ℝ ↦ z ^ ((7 : ℤ) - (9 : ℤ))) := by
      refine isBigO_div_pow_atTop (C := C) (c := p ^ 4 / 8) (by positivity) ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
        have hterm (a : ℝ) (n : ℕ) (hn : n ≤ 7) : |a * z ^ n| ≤ |a| * z ^ 7 := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg (le_trans zero_le_one hz) n)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz hn) (abs_nonneg a)
        have ht7 := hterm c7 7 le_rfl
        have ht6 := hterm c6 6 (by norm_num)
        have ht5 := hterm c5 5 (by norm_num)
        have ht4 := hterm c4 4 (by norm_num)
        have ht3 := hterm c3 3 (by norm_num)
        have ht2 := hterm c2 2 (by norm_num)
        have ht1 : |c1 * z| ≤ |c1| * z ^ 7 := by simpa using hterm c1 1 (by norm_num)
        have ht0 : |c0| ≤ |c0| * z ^ 7 := by simpa using hterm c0 0 (by norm_num)
        have htri : |num z| ≤
            |c7 * z ^ 7| + |c6 * z ^ 6| + |c5 * z ^ 5| + |c4 * z ^ 4| +
              |c3 * z ^ 3| + |c2 * z ^ 2| + |c1 * z| + |c0| := by
          dsimp only [num]
          linarith [abs_add_le (c7 * z ^ 7 + c6 * z ^ 6 + c5 * z ^ 5 + c4 * z ^ 4 +
              c3 * z ^ 3 + c2 * z ^ 2 + c1 * z) c0,
            abs_add_le (c7 * z ^ 7 + c6 * z ^ 6 + c5 * z ^ 5 + c4 * z ^ 4 +
              c3 * z ^ 3 + c2 * z ^ 2) (c1 * z),
            abs_add_le (c7 * z ^ 7 + c6 * z ^ 6 + c5 * z ^ 5 + c4 * z ^ 4 +
              c3 * z ^ 3) (c2 * z ^ 2),
            abs_add_le (c7 * z ^ 7 + c6 * z ^ 6 + c5 * z ^ 5 + c4 * z ^ 4) (c3 * z ^ 3),
            abs_add_le (c7 * z ^ 7 + c6 * z ^ 6 + c5 * z ^ 5) (c4 * z ^ 4),
            abs_add_le (c7 * z ^ 7 + c6 * z ^ 6) (c5 * z ^ 5),
            abs_add_le (c7 * z ^ 7) (c6 * z ^ 6)]
        dsimp only [C]
        linarith
      · filter_upwards [tsQ_eventually_lower hp, eventually_ge_atTop (2 : ℝ)] with z hQ hz
        have hz1 : 0 < z ^ 2 - 1 := by nlinarith
        have hQpos : 0 < tsQ p z := lt_of_lt_of_le (by positivity) hQ
        have hpos : 0 < p ^ 2 * z * (z ^ 2 - 1) ^ 2 * tsQ p z := by positivity
        rw [abs_of_pos hpos]
        have h1 : (p ^ 2 / 4) * z ^ 5 ≤ p ^ 2 * z * (z ^ 2 - 1) ^ 2 := by
          have hmul : (p ^ 2 * z) * (z ^ 4 / 4) ≤ (p ^ 2 * z) * (z ^ 2 - 1) ^ 2 :=
            mul_le_mul_of_nonneg_left (hsq_lb z hz) (by positivity)
          linarith
        have h2 : (p ^ 2 / 4 * z ^ 5) * (p ^ 2 / 2 * z ^ 4) ≤
            (p ^ 2 * z * (z ^ 2 - 1) ^ 2) * tsQ p z :=
          mul_le_mul h1 hQ (by positivity) (by positivity)
        linarith
    have hdiv' : (fun z ↦ num z / (p ^ 2 * z * (z ^ 2 - 1) ^ 2 * tsQ p z)) =O[atTop]
        (fun z : ℝ ↦ z ^ (-2 : ℤ)) := by
      simpa using hdiv
    refine hdiv'.congr' ?_ EventuallyEq.rfl
    filter_upwards [tsQ_eventually_lower hp, eventually_ge_atTop (2 : ℝ)] with z hQ hz
    have hzne : z ≠ 0 := by linarith
    have hz1 : z ^ 2 - 1 ≠ 0 := by nlinarith
    have hQne : tsQ p z ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) hQ)
    simp only [tsPPlus_apply_11]
    dsimp only [num, c7, c6, c5, c4, c3, c2, c1, c0]
    field_simp [hp, hzne, hz1, hQne]
    rw [tsQ_def]
    ring
  exact ⟨h00, h01, h11⟩

end

end

end Papers.arxiv_2411_02096
