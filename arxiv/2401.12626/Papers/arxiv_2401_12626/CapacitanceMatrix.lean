module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Yannick De
   Bruijn, Ping Liu, Clemens Thalhammer, "Spectra and pseudo-spectra of tridiagonal $k$-Toeplitz
   matrices and the topological origin of the non-Hermitian skin effect", arXiv:2401.12626 (v1),
   https://arxiv.org/abs/2401.12626. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12626.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Subwavelength Resonator Chain Setting, Gauge Capacitance Matrix, and Erratum 4.1

Formalization of the physical model setting, Definition 4.1 (`(4.3)`), Note 4.1, and the
perturbed tridiagonal `k`-Toeplitz representation `(4.4)` from Section 4 (`Topological_origin.tex`)
of Ammari--Barandun--De Bruijn--Liu--Thalhammer (`arXiv:2401.12626v1`):

- **Model setting & Figure 1**: `resonatorLength`, `resonatorSpacing`,
  `resonatorChainUnion`, `periodicLength`, `periodicSpacing`, `resonatorLength_pos`,
  `resonatorSpacing_pos`, and `resonator_disjoint`.
- **Definition 4.1 (`(4.3)`) & row-sum-zero conservation**: `rawGaugeCapacitanceMatrix` (the
  literal printed formula `(4.3)`), `gaugeCapacitanceMatrix` (the repaired formula), and
  `gaugeCapacitanceMatrix_mulVec_one` (`C^γ *ᵥ 1 = 0` for all `N ≥ 1`, `γ ≠ 0`, `ℓ > 0`, `s > 0`).
- **Note 4.1**: `erratum_rawGaugeCapacitanceMatrix_two_eq`,
  `erratum_rawGaugeCapacitanceMatrix_two_distinct`, and `erratum_rawGaugeCapacitanceMatrix_three`,
  exhibiting all three failures of literal `(4.3)` (`2 < i = j + 1 ≤ N` omitting `(2, 1)`, and
  `ℓ_j` instead of `ℓ_i` in both off-diagonal denominators).
- **Perturbed tridiagonal `k`-Toeplitz form `(4.4)`**: `capDiag`, `capSuper`, `capSub`,
  `capTopPert`, `capBotPert`, `capDiag_zero_add_capTopPert`, `prod_capSuper_ne_zero`,
  `prod_capSub_ne_zero`, `map_ofReal_gaugeCapacitanceMatrix_eq_perturbedTridiagMatrix`, and
  `map_ofReal_gaugeCapacitanceMatrix_eq_perturbedTridiagMatrix_of_one_le`.

## Main declarations

- `Papers.arxiv_2401_12626.resonatorLength`, `Papers.arxiv_2401_12626.resonatorSpacing`,
  `Papers.arxiv_2401_12626.resonatorChainUnion`, `Papers.arxiv_2401_12626.periodicLength`,
  `Papers.arxiv_2401_12626.periodicSpacing`, `Papers.arxiv_2401_12626.resonator_disjoint`.
- `Papers.arxiv_2401_12626.rawGaugeCapacitanceMatrix`,
  `Papers.arxiv_2401_12626.gaugeCapacitanceMatrix`,
  `Papers.arxiv_2401_12626.gaugeCapacitanceMatrix_mulVec_one`.
- `Papers.arxiv_2401_12626.erratum_rawGaugeCapacitanceMatrix_two_eq`,
  `Papers.arxiv_2401_12626.erratum_rawGaugeCapacitanceMatrix_two_distinct`,
  `Papers.arxiv_2401_12626.erratum_rawGaugeCapacitanceMatrix_three`.
- `Papers.arxiv_2401_12626.capDiag`, `Papers.arxiv_2401_12626.capSuper`,
  `Papers.arxiv_2401_12626.capSub`, `Papers.arxiv_2401_12626.capTopPert`,
  `Papers.arxiv_2401_12626.capBotPert`, `Papers.arxiv_2401_12626.capDiag_zero_add_capTopPert`,
  `Papers.arxiv_2401_12626.map_ofReal_gaugeCapacitanceMatrix_eq_perturbedTridiagMatrix`,
  `Papers.arxiv_2401_12626.map_ofReal_gaugeCapacitanceMatrix_eq_perturbedTridiagMatrix_of_one_le`.

## Source correspondence

Corresponds to `Topological_origin.tex` (`arXiv:2401.12626v1`):
- Lines 12--97 (Figure 1): `resonatorLength`, `resonatorSpacing`,
  `resonatorChainUnion`, `periodicLength`, `periodicSpacing`, `resonator_disjoint`.
- Definition 4.1 (`(4.3)`): `rawGaugeCapacitanceMatrix` and `gaugeCapacitanceMatrix`.
- Equation `(4.4)` and `T^a(f)`: `capDiag`, `capSuper`,
  `capSub`, `capTopPert`, `capBotPert`, `capDiag_zero_add_capTopPert`,
  `map_ofReal_gaugeCapacitanceMatrix_eq_perturbedTridiagMatrix`,
  `map_ofReal_gaugeCapacitanceMatrix_eq_perturbedTridiagMatrix_of_one_le`.

## Formalization notes

- Definition 4.1 (`(4.3)`) prints `2 < i = j + 1 ≤ N` (omitting entry `(2, 1)`) and `ℓ_j`
  instead of `ℓ_i` in both off-diagonal denominators; formal counterexamples and the
  row-sum-zero repair are proved in `erratum_rawGaugeCapacitanceMatrix_*` and
  `gaugeCapacitanceMatrix_mulVec_one`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Matrix Set

namespace Papers.arxiv_2401_12626

/-! ### 1. Subwavelength Resonator Chain Geometry and $k$-Periodicity -/

/-- Length `ℓ_i = x_i^R - x_i^L` of the `i`-th subwavelength resonator `(x_i^L, x_i^R)`. -/
def resonatorLength {N : ℕ} (xL xR : Fin N → ℝ) (i : Fin N) : ℝ :=
  xR i - xL i

/-- Definitional expansion of `resonatorLength`. -/
theorem resonatorLength_def {N : ℕ} (xL xR : Fin N → ℝ) (i : Fin N) :
    resonatorLength xL xR i = xR i - xL i := (rfl)

/-- Spacing `s_i = x_{i+1}^L - x_i^R` between the `i`-th and `(i + 1)`-th resonators. -/
def resonatorSpacing {N : ℕ} (xL xR : Fin N → ℝ) (i : Fin (N - 1)) : ℝ :=
  xL ⟨i.1 + 1, by omega⟩ - xR ⟨i.1, by omega⟩

/-- Definitional expansion of `resonatorSpacing`. -/
theorem resonatorSpacing_def {N : ℕ} (xL xR : Fin N → ℝ) (i : Fin (N - 1)) :
    resonatorSpacing xL xR i = xL ⟨i.1 + 1, by omega⟩ - xR ⟨i.1, by omega⟩ := (rfl)

/-- Union domain `D = ⋃ i, (x_i^L, x_i^R)` of all `N` subwavelength resonators in `ℝ`. -/
def resonatorChainUnion {N : ℕ} (xL xR : Fin N → ℝ) : Set ℝ :=
  ⋃ i : Fin N, Set.Ioo (xL i) (xR i)

/-- Definitional expansion of `resonatorChainUnion`. -/
theorem resonatorChainUnion_def {N : ℕ} (xL xR : Fin N → ℝ) :
    resonatorChainUnion xL xR = ⋃ i : Fin N, Set.Ioo (xL i) (xR i) := (rfl)

/-- `k`-periodicity of resonator spacings: `s_i = s_{per}(i mod k)` for all `i : Fin (N - 1)`. -/
def periodicSpacing {N k : ℕ} (hk : 0 < k) (s : Fin (N - 1) → ℝ) (sPer : Fin k → ℝ) : Prop :=
  ∀ i : Fin (N - 1), s i = sPer ⟨i.1 % k, Nat.mod_lt i.1 hk⟩

/-- Definitional expansion of `periodicSpacing`. -/
theorem periodicSpacing_def {N k : ℕ} (hk : 0 < k) (s : Fin (N - 1) → ℝ) (sPer : Fin k → ℝ) :
    periodicSpacing hk s sPer ↔ ∀ i : Fin (N - 1), s i = sPer ⟨i.1 % k, Nat.mod_lt i.1 hk⟩ :=
  Iff.rfl

/-- `k`-periodicity of resonator lengths: `ℓ_i = ℓ_{per}(i mod k)` for all `i : Fin N`. -/
def periodicLength {N k : ℕ} (hk : 0 < k) (ℓ : Fin N → ℝ) (ℓPer : Fin k → ℝ) : Prop :=
  ∀ i : Fin N, ℓ i = ℓPer ⟨i.1 % k, Nat.mod_lt i.1 hk⟩

/-- Definitional expansion of `periodicLength`. -/
theorem periodicLength_def {N k : ℕ} (hk : 0 < k) (ℓ : Fin N → ℝ) (ℓPer : Fin k → ℝ) :
    periodicLength hk ℓ ℓPer ↔ ∀ i : Fin N, ℓ i = ℓPer ⟨i.1 % k, Nat.mod_lt i.1 hk⟩ :=
  Iff.rfl

/-- Each resonator length `ℓ_i` is positive when `x_i^L < x_i^R`. -/
theorem resonatorLength_pos {N : ℕ} {xL xR : Fin N → ℝ} (hLR : ∀ i : Fin N, xL i < xR i)
    (i : Fin N) : 0 < resonatorLength xL xR i :=
  sub_pos.mpr (hLR i)

/-- Each inter-resonator spacing `s_i` is positive when `x_i^R < x_{i+1}^L`. -/
theorem resonatorSpacing_pos {N : ℕ} {xL xR : Fin N → ℝ}
    (hRL : ∀ i : Fin (N - 1), xR ⟨i.1, by omega⟩ < xL ⟨i.1 + 1, by omega⟩)
    (i : Fin (N - 1)) : 0 < resonatorSpacing xL xR i :=
  sub_pos.mpr (hRL i)

private lemma xR_le_xL_of_lt {N : ℕ} {xL xR : Fin N → ℝ} (hLR : ∀ i : Fin N, xL i < xR i)
    (hRL : ∀ i : Fin (N - 1), xR ⟨i.1, by omega⟩ < xL ⟨i.1 + 1, by omega⟩)
    {i j : ℕ} (hij : i < j) (hj : j < N) : xR ⟨i, by omega⟩ < xL ⟨j, hj⟩ := by
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
  induction d with
  | zero => exact hRL ⟨i, by omega⟩
  | succ d ih =>
    have h1 : xR ⟨i, by omega⟩ < xL ⟨i + d + 1, by omega⟩ := ih (by omega) (by omega)
    have h2 : xL ⟨i + d + 1, by omega⟩ < xR ⟨i + d + 1, by omega⟩ := hLR ⟨i + d + 1, by omega⟩
    have h3 : xR ⟨i + d + 1, by omega⟩ < xL ⟨i + (d + 1) + 1, hj⟩ :=
      hRL ⟨i + d + 1, by omega⟩
    linarith

/-- Distinct resonators `(x_i^L, x_i^R)` and `(x_j^L, x_j^R)` (`i ≠ j`) are pairwise disjoint. -/
theorem resonator_disjoint {N : ℕ} {xL xR : Fin N → ℝ} (hLR : ∀ i : Fin N, xL i < xR i)
    (hRL : ∀ i : Fin (N - 1), xR ⟨i.1, by omega⟩ < xL ⟨i.1 + 1, by omega⟩)
    {i j : Fin N} (hij : i ≠ j) :
    Disjoint (Set.Ioo (xL i) (xR i)) (Set.Ioo (xL j) (xR j)) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hstep := xR_le_xL_of_lt hLR hRL hlt j.2
    linarith [hxi.2, hxj.1]
  · have hstep := xR_le_xL_of_lt hLR hRL hgt i.2
    linarith [hxj.2, hxi.1]

/-! ### 2. Definition 4.1: Literal vs. Repaired Gauge Capacitance Matrix and Erratum 4.1 -/

/-- Literal printed gauge capacitance matrix `(4.3)` in `Topological_origin.tex`: retains both
typos (`2 < i = j + 1 ≤ N` omitting `(2, 1)`, and `ℓ_j` in both off-diagonal denominators) for
`2 ≤ N`, returning `0` when `N ≤ 1`. -/
def rawGaugeCapacitanceMatrix (N : ℕ) (γ : ℝ) (ℓ : Fin N → ℝ) (s : Fin (N - 1) → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  if hN : 2 ≤ N then
    Matrix.of fun i j : Fin N ↦
      if _ : i.1 = 0 ∧ j.1 = 0 then
        (γ / s ⟨0, by omega⟩) * (ℓ i / (1 - Real.exp (-γ * ℓ i)))
      else if _ : 0 < i.1 ∧ i.1 + 1 < N ∧ i.1 = j.1 then
        (γ / s ⟨i.1, by omega⟩) * (ℓ i / (1 - Real.exp (-γ * ℓ i))) -
          (γ / s ⟨i.1 - 1, by omega⟩) * (ℓ i / (1 - Real.exp (γ * ℓ i)))
      else if _ : i.1 + 1 = j.1 then
        -((γ / s ⟨i.1, by omega⟩) * (ℓ i / (1 - Real.exp (-γ * ℓ j))))
      else if _ : 1 < i.1 ∧ j.1 + 1 = i.1 then
        (γ / s ⟨j.1, by omega⟩) * (ℓ i / (1 - Real.exp (γ * ℓ j)))
      else if _ : i.1 = N - 1 ∧ j.1 = N - 1 then
        -((γ / s ⟨N - 2, by omega⟩) * (ℓ i / (1 - Real.exp (γ * ℓ i))))
      else 0
  else 0

/-- Definitional expansion of `rawGaugeCapacitanceMatrix`. -/
theorem rawGaugeCapacitanceMatrix_def (N : ℕ) (γ : ℝ) (ℓ : Fin N → ℝ) (s : Fin (N - 1) → ℝ) :
    rawGaugeCapacitanceMatrix N γ ℓ s =
      if hN : 2 ≤ N then
        Matrix.of fun i j : Fin N ↦
          if _ : i.1 = 0 ∧ j.1 = 0 then
            (γ / s ⟨0, by omega⟩) * (ℓ i / (1 - Real.exp (-γ * ℓ i)))
          else if _ : 0 < i.1 ∧ i.1 + 1 < N ∧ i.1 = j.1 then
            (γ / s ⟨i.1, by omega⟩) * (ℓ i / (1 - Real.exp (-γ * ℓ i))) -
              (γ / s ⟨i.1 - 1, by omega⟩) * (ℓ i / (1 - Real.exp (γ * ℓ i)))
          else if _ : i.1 + 1 = j.1 then
            -((γ / s ⟨i.1, by omega⟩) * (ℓ i / (1 - Real.exp (-γ * ℓ j))))
          else if _ : 1 < i.1 ∧ j.1 + 1 = i.1 then
            (γ / s ⟨j.1, by omega⟩) * (ℓ i / (1 - Real.exp (γ * ℓ j)))
          else if _ : i.1 = N - 1 ∧ j.1 = N - 1 then
            -((γ / s ⟨N - 2, by omega⟩) * (ℓ i / (1 - Real.exp (γ * ℓ i))))
          else 0
      else 0 := (rfl)

@[simp] theorem rawGaugeCapacitanceMatrix_apply {N : ℕ} (hN : 2 ≤ N) (γ : ℝ) (ℓ : Fin N → ℝ)
    (s : Fin (N - 1) → ℝ) (i j : Fin N) :
    rawGaugeCapacitanceMatrix N γ ℓ s i j =
      if _ : i.1 = 0 ∧ j.1 = 0 then
        (γ / s ⟨0, by omega⟩) * (ℓ i / (1 - Real.exp (-γ * ℓ i)))
      else if _ : 0 < i.1 ∧ i.1 + 1 < N ∧ i.1 = j.1 then
        (γ / s ⟨i.1, by omega⟩) * (ℓ i / (1 - Real.exp (-γ * ℓ i))) -
          (γ / s ⟨i.1 - 1, by omega⟩) * (ℓ i / (1 - Real.exp (γ * ℓ i)))
      else if _ : i.1 + 1 = j.1 then
        -((γ / s ⟨i.1, by omega⟩) * (ℓ i / (1 - Real.exp (-γ * ℓ j))))
      else if _ : 1 < i.1 ∧ j.1 + 1 = i.1 then
        (γ / s ⟨j.1, by omega⟩) * (ℓ i / (1 - Real.exp (γ * ℓ j)))
      else if _ : i.1 = N - 1 ∧ j.1 = N - 1 then
        -((γ / s ⟨N - 2, by omega⟩) * (ℓ i / (1 - Real.exp (γ * ℓ i))))
      else 0 := by
  simp [rawGaugeCapacitanceMatrix_def, hN]

/-- Repaired gauge capacitance matrix `C^γ` (all subdiagonal indices `2 ≤ i = j + 1 ≤ N` included,
and `ℓ_i` in all row-`i` denominators for `2 ≤ N`; `0` for `N ≤ 1`). -/
def gaugeCapacitanceMatrix (N : ℕ) (γ : ℝ) (ℓ : Fin N → ℝ) (s : Fin (N - 1) → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  if hN : 2 ≤ N then
    Matrix.of fun i j : Fin N ↦
      if _ : i.1 = 0 ∧ j.1 = 0 then
        (γ / s ⟨0, by omega⟩) * (ℓ i / (1 - Real.exp (-γ * ℓ i)))
      else if _ : 0 < i.1 ∧ i.1 + 1 < N ∧ i.1 = j.1 then
        (γ / s ⟨i.1, by omega⟩) * (ℓ i / (1 - Real.exp (-γ * ℓ i))) -
          (γ / s ⟨i.1 - 1, by omega⟩) * (ℓ i / (1 - Real.exp (γ * ℓ i)))
      else if _ : i.1 + 1 = j.1 then
        -((γ / s ⟨i.1, by omega⟩) * (ℓ i / (1 - Real.exp (-γ * ℓ i))))
      else if _ : j.1 + 1 = i.1 then
        (γ / s ⟨j.1, by omega⟩) * (ℓ i / (1 - Real.exp (γ * ℓ i)))
      else if _ : i.1 = N - 1 ∧ j.1 = N - 1 then
        -((γ / s ⟨N - 2, by omega⟩) * (ℓ i / (1 - Real.exp (γ * ℓ i))))
      else 0
  else 0

/-- Definitional expansion of `gaugeCapacitanceMatrix`. -/
theorem gaugeCapacitanceMatrix_def (N : ℕ) (γ : ℝ) (ℓ : Fin N → ℝ) (s : Fin (N - 1) → ℝ) :
    gaugeCapacitanceMatrix N γ ℓ s =
      if hN : 2 ≤ N then
        Matrix.of fun i j : Fin N ↦
          if _ : i.1 = 0 ∧ j.1 = 0 then
            (γ / s ⟨0, by omega⟩) * (ℓ i / (1 - Real.exp (-γ * ℓ i)))
          else if _ : 0 < i.1 ∧ i.1 + 1 < N ∧ i.1 = j.1 then
            (γ / s ⟨i.1, by omega⟩) * (ℓ i / (1 - Real.exp (-γ * ℓ i))) -
              (γ / s ⟨i.1 - 1, by omega⟩) * (ℓ i / (1 - Real.exp (γ * ℓ i)))
          else if _ : i.1 + 1 = j.1 then
            -((γ / s ⟨i.1, by omega⟩) * (ℓ i / (1 - Real.exp (-γ * ℓ i))))
          else if _ : j.1 + 1 = i.1 then
            (γ / s ⟨j.1, by omega⟩) * (ℓ i / (1 - Real.exp (γ * ℓ i)))
          else if _ : i.1 = N - 1 ∧ j.1 = N - 1 then
            -((γ / s ⟨N - 2, by omega⟩) * (ℓ i / (1 - Real.exp (γ * ℓ i))))
          else 0
      else 0 := (rfl)

@[simp] theorem gaugeCapacitanceMatrix_apply {N : ℕ} (hN : 2 ≤ N) (γ : ℝ) (ℓ : Fin N → ℝ)
    (s : Fin (N - 1) → ℝ) (i j : Fin N) :
    gaugeCapacitanceMatrix N γ ℓ s i j =
      if _ : i.1 = 0 ∧ j.1 = 0 then
        (γ / s ⟨0, by omega⟩) * (ℓ i / (1 - Real.exp (-γ * ℓ i)))
      else if _ : 0 < i.1 ∧ i.1 + 1 < N ∧ i.1 = j.1 then
        (γ / s ⟨i.1, by omega⟩) * (ℓ i / (1 - Real.exp (-γ * ℓ i))) -
          (γ / s ⟨i.1 - 1, by omega⟩) * (ℓ i / (1 - Real.exp (γ * ℓ i)))
      else if _ : i.1 + 1 = j.1 then
        -((γ / s ⟨i.1, by omega⟩) * (ℓ i / (1 - Real.exp (-γ * ℓ i))))
      else if _ : j.1 + 1 = i.1 then
        (γ / s ⟨j.1, by omega⟩) * (ℓ i / (1 - Real.exp (γ * ℓ i)))
      else if _ : i.1 = N - 1 ∧ j.1 = N - 1 then
        -((γ / s ⟨N - 2, by omega⟩) * (ℓ i / (1 - Real.exp (γ * ℓ i))))
      else 0 := by
  simp [gaugeCapacitanceMatrix_def, hN]

theorem gaugeCapacitanceMatrix_diag_zero {N : ℕ} (hN : 2 ≤ N) (γ : ℝ) (ℓ : Fin N → ℝ)
    (s : Fin (N - 1) → ℝ) :
    gaugeCapacitanceMatrix N γ ℓ s ⟨0, by omega⟩ ⟨0, by omega⟩ =
      (γ / s ⟨0, by omega⟩) * (ℓ ⟨0, by omega⟩ / (1 - Real.exp (-γ * ℓ ⟨0, by omega⟩))) := by
  rw [gaugeCapacitanceMatrix_apply hN]
  dsimp only
  split_ifs <;> first | rfl | exfalso; omega

theorem gaugeCapacitanceMatrix_diag_interior {N : ℕ} (hN : 2 ≤ N) (γ : ℝ) (ℓ : Fin N → ℝ)
    (s : Fin (N - 1) → ℝ) {i : Fin N} (hi0 : 0 < i.1) (hiN : i.1 + 1 < N) :
    gaugeCapacitanceMatrix N γ ℓ s i i =
      (γ / s ⟨i.1, by omega⟩) * (ℓ i / (1 - Real.exp (-γ * ℓ i))) -
        (γ / s ⟨i.1 - 1, by omega⟩) * (ℓ i / (1 - Real.exp (γ * ℓ i))) := by
  rw [gaugeCapacitanceMatrix_apply hN]
  split_ifs <;> first | rfl | exfalso; omega

theorem gaugeCapacitanceMatrix_diag_last {N : ℕ} (hN : 2 ≤ N) (γ : ℝ) (ℓ : Fin N → ℝ)
    (s : Fin (N - 1) → ℝ) :
    gaugeCapacitanceMatrix N γ ℓ s ⟨N - 1, by omega⟩ ⟨N - 1, by omega⟩ =
      -((γ / s ⟨N - 2, by omega⟩) *
        (ℓ ⟨N - 1, by omega⟩ / (1 - Real.exp (γ * ℓ ⟨N - 1, by omega⟩)))) := by
  rw [gaugeCapacitanceMatrix_apply hN]
  dsimp only
  split_ifs <;> first | rfl | exfalso; omega

theorem gaugeCapacitanceMatrix_super {N : ℕ} (hN : 2 ≤ N) (γ : ℝ) (ℓ : Fin N → ℝ)
    (s : Fin (N - 1) → ℝ) {i j : Fin N} (hij : i.1 + 1 = j.1) :
    gaugeCapacitanceMatrix N γ ℓ s i j =
      -((γ / s ⟨i.1, by omega⟩) * (ℓ i / (1 - Real.exp (-γ * ℓ i)))) := by
  rw [gaugeCapacitanceMatrix_apply hN]
  split_ifs <;> first | rfl | exfalso; omega

theorem gaugeCapacitanceMatrix_sub {N : ℕ} (hN : 2 ≤ N) (γ : ℝ) (ℓ : Fin N → ℝ)
    (s : Fin (N - 1) → ℝ) {i j : Fin N} (hij : j.1 + 1 = i.1) :
    gaugeCapacitanceMatrix N γ ℓ s i j =
      (γ / s ⟨j.1, by omega⟩) * (ℓ i / (1 - Real.exp (γ * ℓ i))) := by
  rw [gaugeCapacitanceMatrix_apply hN]
  split_ifs <;> first | rfl | exfalso; omega

theorem gaugeCapacitanceMatrix_off {N : ℕ} (hN : 2 ≤ N) (γ : ℝ) (ℓ : Fin N → ℝ)
    (s : Fin (N - 1) → ℝ) {i j : Fin N} (h0 : i.1 ≠ j.1) (h1 : i.1 + 1 ≠ j.1)
    (h2 : j.1 + 1 ≠ i.1) :
    gaugeCapacitanceMatrix N γ ℓ s i j = 0 := by
  rw [gaugeCapacitanceMatrix_apply hN]
  split_ifs <;> first | rfl | exfalso; omega

/-- Nonvanishing of all inter-resonator spacings and exponential denominators appearing in `C^γ`. -/
theorem gaugeCapacitanceMatrix_denom_ne_zero {N : ℕ} {γ : ℝ} (hγ : γ ≠ 0)
    {ℓ : Fin N → ℝ} (hℓ : ∀ i : Fin N, 0 < ℓ i) {s : Fin (N - 1) → ℝ}
    (hs : ∀ i : Fin (N - 1), 0 < s i) :
    (∀ i : Fin (N - 1), s i ≠ 0) ∧
      (∀ i : Fin N, 1 - Real.exp (-γ * ℓ i) ≠ 0) ∧
      (∀ i : Fin N, 1 - Real.exp (γ * ℓ i) ≠ 0) := by
  refine ⟨fun i ↦ (hs i).ne', fun i ↦ ?_, fun i ↦ ?_⟩
  · exact sub_ne_zero.mpr (ne_comm.mp fun h ↦ by
      have h0 : -γ * ℓ i = 0 :=
        Real.exp_injective (show Real.exp (-γ * ℓ i) = Real.exp 0 by linarith [h, Real.exp_zero])
      rcases mul_eq_zero.mp h0 with hg | hl
      · exact hγ (neg_eq_zero.mp hg)
      · exact (hℓ i).ne' hl)
  · exact sub_ne_zero.mpr (ne_comm.mp fun h ↦ by
      have h0 : γ * ℓ i = 0 :=
        Real.exp_injective (show Real.exp (γ * ℓ i) = Real.exp 0 by linarith [h, Real.exp_zero])
      rcases mul_eq_zero.mp h0 with hg | hl
      · exact hγ hg
      · exact (hℓ i).ne' hl)

/-- **Row-sum-zero conservation** for the repaired gauge capacitance matrix `C^γ`:
`C^γ *ᵥ 1 = 0` for every dimension `N ≥ 1`, gauge parameter `γ ≠ 0`, resonator lengths `ℓ > 0`,
and spacings `s > 0`. -/
theorem gaugeCapacitanceMatrix_mulVec_one {N : ℕ} (hN : 1 ≤ N) {γ : ℝ} (hγ : γ ≠ 0)
    {ℓ : Fin N → ℝ} (hℓ : ∀ i : Fin N, 0 < ℓ i) {s : Fin (N - 1) → ℝ}
    (hs : ∀ i : Fin (N - 1), 0 < s i) :
    gaugeCapacitanceMatrix N γ ℓ s *ᵥ (fun _ ↦ 1) = 0 := by
  obtain ⟨hs_ne, hneg_ne, hpos_ne⟩ := gaugeCapacitanceMatrix_denom_ne_zero hγ hℓ hs
  ext i
  by_cases hN2 : 2 ≤ N
  · change ∑ j : Fin N, gaugeCapacitanceMatrix N γ ℓ s i j * 1 = 0
    simp only [mul_one]
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      let f0 : Fin N := ⟨0, by omega⟩
      let f1 : Fin N := ⟨1, by omega⟩
      have hf1_mem : f1 ∈ Finset.univ.erase f0 :=
        Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [f0, f1]; decide), Finset.mem_univ _⟩
      have hsplit : ∑ j : Fin N, gaugeCapacitanceMatrix N γ ℓ s f0 j =
          gaugeCapacitanceMatrix N γ ℓ s f0 f0 + gaugeCapacitanceMatrix N γ ℓ s f0 f1 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ f0),
          ← Finset.add_sum_erase _ _ hf1_mem]
        have hrest : ∑ j ∈ (Finset.univ.erase f0).erase f1,
            gaugeCapacitanceMatrix N γ ℓ s f0 j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hj1 : j ≠ f1 := Finset.ne_of_mem_erase hj
          have hj0 : j ≠ f0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
          exact gaugeCapacitanceMatrix_off hN2 γ ℓ s
            (fun h ↦ hj0 (Fin.ext h.symm))
            (fun h ↦ hj1 (Fin.ext (by dsimp [f0, f1] at h ⊢; omega)))
            (by dsimp [f0]; omega)
        rw [hrest, add_zero]
      rw [hi_eq, show (⟨0, by omega⟩ : Fin N) = f0 from rfl, hsplit,
        gaugeCapacitanceMatrix_diag_zero hN2,
        gaugeCapacitanceMatrix_super hN2 γ ℓ s (by dsimp [f0, f1])]
      dsimp only [f0]
      have hs0 := hs_ne ⟨0, by omega⟩
      have hn0 := hneg_ne ⟨0, by omega⟩
      field_simp [hs0, hn0]
      ring
    · by_cases hiN : i.1 = N - 1
      · have hi_eq : i = ⟨N - 1, by omega⟩ := Fin.ext hiN
        let fm : Fin N := ⟨N - 2, by omega⟩
        let fl : Fin N := ⟨N - 1, by omega⟩
        have hfl_mem : fl ∈ Finset.univ.erase fm :=
          Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [fm, fl]; omega), Finset.mem_univ _⟩
        have hsplit : ∑ j : Fin N, gaugeCapacitanceMatrix N γ ℓ s fl j =
            gaugeCapacitanceMatrix N γ ℓ s fl fm + gaugeCapacitanceMatrix N γ ℓ s fl fl := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ fm),
            ← Finset.add_sum_erase _ _ hfl_mem]
          have hrest : ∑ j ∈ (Finset.univ.erase fm).erase fl,
              gaugeCapacitanceMatrix N γ ℓ s fl j = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hjl : j ≠ fl := Finset.ne_of_mem_erase hj
            have hjm : j ≠ fm := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
            exact gaugeCapacitanceMatrix_off hN2 γ ℓ s
              (fun h ↦ hjl (Fin.ext h.symm))
              (by dsimp [fl]; omega)
              (fun h ↦ hjm (Fin.ext (by dsimp [fm, fl] at h ⊢; omega)))
          rw [hrest, add_zero]
        rw [hi_eq, show (⟨N - 1, by omega⟩ : Fin N) = fl from rfl, hsplit,
          gaugeCapacitanceMatrix_sub hN2 γ ℓ s (by dsimp [fm, fl]; omega),
          gaugeCapacitanceMatrix_diag_last hN2]
        dsimp only [fm, fl]
        have hsN := hs_ne ⟨N - 2, by omega⟩
        have hpN := hpos_ne ⟨N - 1, by omega⟩
        field_simp [hsN, hpN]
        ring
      · have hi_lt : i.1 + 1 < N := by omega
        have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero hi0
        let im : Fin N := ⟨i.1 - 1, by omega⟩
        let ip : Fin N := ⟨i.1 + 1, hi_lt⟩
        have hsum_split : (∑ j : Fin N, gaugeCapacitanceMatrix N γ ℓ s i j) =
            gaugeCapacitanceMatrix N γ ℓ s i im +
              (gaugeCapacitanceMatrix N γ ℓ s i i + gaugeCapacitanceMatrix N γ ℓ s i ip) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ im)]
          have him_ne_i : i ∈ Finset.univ.erase im :=
            Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [im]; omega), Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ _ him_ne_i]
          have hip_mem : ip ∈ (Finset.univ.erase im).erase i :=
            Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [ip]; omega),
              Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [im, ip]; omega), Finset.mem_univ _⟩⟩
          rw [← Finset.add_sum_erase _ _ hip_mem]
          have hrest : ∑ j ∈ ((Finset.univ.erase im).erase i).erase ip,
              gaugeCapacitanceMatrix N γ ℓ s i j = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hj_ip : j ≠ ip := Finset.ne_of_mem_erase hj
            have hj1 := Finset.mem_of_mem_erase hj
            have hj_i : j ≠ i := Finset.ne_of_mem_erase hj1
            have hj_im : j ≠ im := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj1)
            exact gaugeCapacitanceMatrix_off hN2 γ ℓ s
              (fun h ↦ hj_i (Fin.ext h.symm))
              (fun h ↦ hj_ip (Fin.ext (by dsimp [ip]; exact h.symm)))
              (fun h ↦ hj_im (Fin.ext (by dsimp [im]; omega)))
          rw [hrest, add_zero]
        rw [hsum_split, gaugeCapacitanceMatrix_sub hN2 γ ℓ s (by dsimp [im]; omega),
          gaugeCapacitanceMatrix_diag_interior hN2 γ ℓ s hi_pos hi_lt,
          gaugeCapacitanceMatrix_super hN2 γ ℓ s (by dsimp [ip])]
        dsimp only [im]
        have hsi := hs_ne ⟨i.1, by omega⟩
        have hsim := hs_ne ⟨i.1 - 1, by omega⟩
        have hni := hneg_ne i
        have hpi := hpos_ne i
        field_simp [hsi, hsim, hni, hpi]
        ring
  · have hN1 : N = 1 := by omega
    subst hN1
    simp [gaugeCapacitanceMatrix_def]

/-- **Erratum 4.1 (part a)**: for `N = 2`, `γ = 1`, `ℓ = ![1, 1]`, `s = ![1]`, literal `(4.3)`
sets entry `(1, 0)` (1-indexed `(2, 1)`) to `0` instead of `1 / (1 - exp 1)`, breaking
`C^γ *ᵥ 1 = 0` in row `1`. -/
theorem erratum_rawGaugeCapacitanceMatrix_two_eq :
    let ℓ : Fin 2 → ℝ := ![1, 1]
    let s : Fin 1 → ℝ := ![1]
    (∀ i : Fin 2, 0 < ℓ i) ∧ (∀ i : Fin 1, 0 < s i) ∧
      rawGaugeCapacitanceMatrix 2 1 ℓ s 1 0 = 0 ∧
      rawGaugeCapacitanceMatrix 2 1 ℓ s 1 0 ≠ 1 / (1 - Real.exp 1) ∧
      (rawGaugeCapacitanceMatrix 2 1 ℓ s *ᵥ (fun _ ↦ 1)) 1 ≠ 0 := by
  intro ℓ s
  have hℓ : ∀ i : Fin 2, 0 < ℓ i := fun i ↦ by fin_cases i <;> norm_num [ℓ]
  have hs : ∀ i : Fin 1, 0 < s i := fun i ↦ by fin_cases i; norm_num [s]
  have h10 : rawGaugeCapacitanceMatrix 2 1 ℓ s 1 0 = 0 := by
    rw [rawGaugeCapacitanceMatrix_apply (by decide)]
    simp
  have hexp1 : (1 : ℝ) - Real.exp 1 ≠ 0 := by
    have : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    linarith
  have hrow1 : (rawGaugeCapacitanceMatrix 2 1 ℓ s *ᵥ (fun _ ↦ 1)) 1 = -(1 / (1 - Real.exp 1)) := by
    change ∑ j : Fin 2, rawGaugeCapacitanceMatrix 2 1 ℓ s 1 j * 1 = _
    rw [Fin.sum_univ_two, h10]
    have h11 : rawGaugeCapacitanceMatrix 2 1 ℓ s 1 1 = -(1 / (1 - Real.exp 1)) := by
      rw [rawGaugeCapacitanceMatrix_apply (by decide)]
      simp [ℓ, s]
    rw [h11]
    ring
  refine ⟨hℓ, hs, h10, ?_, ?_⟩
  · rw [h10]; exact ne_comm.mp (div_ne_zero one_ne_zero hexp1)
  · rw [hrow1]; exact neg_ne_zero.mpr (div_ne_zero one_ne_zero hexp1)

/-- **Erratum 4.1 (part b)**: for `N = 2`, `γ = 1`, `ℓ = ![1, 2]`, `s = ![1]`, the literal `ℓ_j`
denominator on the superdiagonal `(0, 1)` produces `(raw *ᵥ 1) 0 ≠ 0`. -/
theorem erratum_rawGaugeCapacitanceMatrix_two_distinct :
    let ℓ : Fin 2 → ℝ := ![1, 2]
    let s : Fin 1 → ℝ := ![1]
    (∀ i : Fin 2, 0 < ℓ i) ∧ (∀ i : Fin 1, 0 < s i) ∧
      (rawGaugeCapacitanceMatrix 2 1 ℓ s *ᵥ (fun _ ↦ 1)) 0 ≠ 0 := by
  intro ℓ s
  have hℓ : ∀ i : Fin 2, 0 < ℓ i := fun i ↦ by fin_cases i <;> norm_num [ℓ]
  have hs : ∀ i : Fin 1, 0 < s i := fun i ↦ by fin_cases i; norm_num [s]
  have hrow0 : (rawGaugeCapacitanceMatrix 2 1 ℓ s *ᵥ (fun _ ↦ 1)) 0 =
      1 / (1 - Real.exp (-1)) - 1 / (1 - Real.exp (-2)) := by
    change ∑ j : Fin 2, rawGaugeCapacitanceMatrix 2 1 ℓ s 0 j * 1 = _
    rw [Fin.sum_univ_two]
    have h00 : rawGaugeCapacitanceMatrix 2 1 ℓ s 0 0 = 1 / (1 - Real.exp (-1)) := by
      rw [rawGaugeCapacitanceMatrix_apply (by decide)]
      simp [ℓ, s]
    have h01 : rawGaugeCapacitanceMatrix 2 1 ℓ s 0 1 = -(1 / (1 - Real.exp (-2))) := by
      rw [rawGaugeCapacitanceMatrix_apply (by decide)]
      simp [ℓ, s]
    rw [h00, h01]
    ring
  refine ⟨hℓ, hs, ?_⟩
  rw [hrow0, sub_ne_zero]
  intro heq
  have hinv := congrArg Inv.inv heq
  simp only [one_div, inv_inv] at hinv
  have hexp : Real.exp (-1 : ℝ) = Real.exp (-2 : ℝ) := by linarith
  have hinj := Real.exp_injective hexp
  norm_num at hinj

/-- **Erratum 4.1 (part c)**: for `N = 3`, `γ = 1`, `ℓ = ![1, 2, 1]`, `s = ![1, 1]`, the literal
`ℓ_j` denominator on the active subdiagonal `(2, 1)` produces `(raw *ᵥ 1) 2 ≠ 0`. -/
theorem erratum_rawGaugeCapacitanceMatrix_three :
    let ℓ : Fin 3 → ℝ := ![1, 2, 1]
    let s : Fin 2 → ℝ := ![1, 1]
    (∀ i : Fin 3, 0 < ℓ i) ∧ (∀ i : Fin 2, 0 < s i) ∧
      (rawGaugeCapacitanceMatrix 3 1 ℓ s *ᵥ (fun _ ↦ 1)) 2 ≠ 0 := by
  intro ℓ s
  have hℓ : ∀ i : Fin 3, 0 < ℓ i := fun i ↦ by fin_cases i <;> norm_num [ℓ]
  have hs : ∀ i : Fin 2, 0 < s i := fun i ↦ by fin_cases i <;> norm_num [s]
  have hrow2 : (rawGaugeCapacitanceMatrix 3 1 ℓ s *ᵥ (fun _ ↦ 1)) 2 =
      1 / (1 - Real.exp 2) - 1 / (1 - Real.exp 1) := by
    change ∑ j : Fin 3, rawGaugeCapacitanceMatrix 3 1 ℓ s 2 j * 1 = _
    rw [Fin.sum_univ_three]
    have h20 : rawGaugeCapacitanceMatrix 3 1 ℓ s 2 0 = 0 := by
      rw [rawGaugeCapacitanceMatrix_apply (by decide)]; simp
    have h21 : rawGaugeCapacitanceMatrix 3 1 ℓ s 2 1 = 1 / (1 - Real.exp 2) := by
      rw [rawGaugeCapacitanceMatrix_apply (by decide)]
      simp [ℓ, s]
    have h22 : rawGaugeCapacitanceMatrix 3 1 ℓ s 2 2 = -(1 / (1 - Real.exp 1)) := by
      rw [rawGaugeCapacitanceMatrix_apply (by decide)]
      simp [ℓ, s]
    rw [h20, h21, h22]
    ring
  refine ⟨hℓ, hs, ?_⟩
  rw [hrow2, sub_ne_zero]
  intro heq
  have hinv := congrArg Inv.inv heq
  simp only [one_div, inv_inv] at hinv
  have hexp : Real.exp (2 : ℝ) = Real.exp (1 : ℝ) := by linarith
  have hinj := Real.exp_injective hexp
  norm_num at hinj

/-! ### 3. Perturbed Tridiagonal $k$-Toeplitz Representation `(4.4)` -/

/-- Complex diagonal `k`-periodic entries `a_i` of `(4.4)` for `γ = 1, ℓ = 1`. -/
def capDiag {k : ℕ} (hk : 0 < k) (sPer : Fin k → ℝ) (i : Fin k) : ℂ :=
  (sPer i : ℂ)⁻¹ / (1 - Complex.exp (-1)) -
    (sPer ⟨(i.1 + k - 1) % k, Nat.mod_lt _ hk⟩ : ℂ)⁻¹ / (1 - Complex.exp 1)

/-- Definitional expansion of `capDiag`. -/
theorem capDiag_def {k : ℕ} (hk : 0 < k) (sPer : Fin k → ℝ) (i : Fin k) :
    capDiag hk sPer i =
      (sPer i : ℂ)⁻¹ / (1 - Complex.exp (-1)) -
        (sPer ⟨(i.1 + k - 1) % k, Nat.mod_lt _ hk⟩ : ℂ)⁻¹ / (1 - Complex.exp 1) := (rfl)

/-- Complex superdiagonal `k`-periodic entries `b_i` of `(4.4)` for `γ = 1, ℓ = 1`. -/
def capSuper {k : ℕ} (sPer : Fin k → ℝ) (i : Fin k) : ℂ :=
  -((sPer i : ℂ)⁻¹ / (1 - Complex.exp (-1)))

/-- Definitional expansion of `capSuper`. -/
theorem capSuper_def {k : ℕ} (sPer : Fin k → ℝ) (i : Fin k) :
    capSuper sPer i = -((sPer i : ℂ)⁻¹ / (1 - Complex.exp (-1))) := (rfl)

/-- Complex subdiagonal `k`-periodic entries `c_i` of `(4.4)` for `γ = 1, ℓ = 1`. -/
def capSub {k : ℕ} (sPer : Fin k → ℝ) (i : Fin k) : ℂ :=
  (sPer i : ℂ)⁻¹ / (1 - Complex.exp 1)

/-- Definitional expansion of `capSub`. -/
theorem capSub_def {k : ℕ} (sPer : Fin k → ℝ) (i : Fin k) :
    capSub sPer i = (sPer i : ℂ)⁻¹ / (1 - Complex.exp 1) := (rfl)

/-- Top-left boundary perturbation `a` in `(4.4)` (`T^a(f)` and `A_{nk}^{(a, b)}`). -/
def capTopPert {k : ℕ} (hk : 0 < k) (sPer : Fin k → ℝ) : ℂ :=
  (sPer ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : ℂ)⁻¹ / (1 - Complex.exp 1)

/-- Definitional expansion of `capTopPert`. -/
theorem capTopPert_def {k : ℕ} (hk : 0 < k) (sPer : Fin k → ℝ) :
    capTopPert hk sPer =
      (sPer ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : ℂ)⁻¹ / (1 - Complex.exp 1) := (rfl)

/-- Bottom-right boundary perturbation `b` in `(4.4)` (`A_{nk}^{(a, b)}`). -/
def capBotPert {k : ℕ} (hk : 0 < k) (sPer : Fin k → ℝ) : ℂ :=
  -((sPer ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : ℂ)⁻¹ / (1 - Complex.exp (-1)))

/-- Definitional expansion of `capBotPert`. -/
theorem capBotPert_def {k : ℕ} (hk : 0 < k) (sPer : Fin k → ℝ) :
    capBotPert hk sPer =
      -((sPer ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : ℂ)⁻¹ / (1 - Complex.exp (-1))) := (rfl)

/-- In the semi-infinite capacitance operator `T^a(f)` (`Topological_origin.tex` `(4.4)`), the
boundary perturbation `capTopPert hk sPer` cancels the backward-neighbor term in
`capDiag hk sPer 0`, leaving `(sPer 0)⁻¹ / (1 - exp (-1))`. -/
theorem capDiag_zero_add_capTopPert {k : ℕ} (hk : 0 < k) (sPer : Fin k → ℝ) :
    capDiag hk sPer ⟨0, hk⟩ + capTopPert hk sPer =
      (sPer ⟨0, hk⟩ : ℂ)⁻¹ / (1 - Complex.exp (-1)) := by
  rw [capDiag_def, capTopPert_def]
  have hidx : (⟨((0 : ℕ) + k - 1) % k, Nat.mod_lt _ hk⟩ : Fin k) =
      ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ :=
    Fin.ext (by dsimp only; rw [zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hk Nat.one_pos)])
  dsimp only
  rw [hidx]
  ring

private lemma one_sub_cexp_neg_one_ne_zero : (1 : ℂ) - Complex.exp (-1) ≠ 0 := by
  intro h
  have hexp : Complex.exp (-1) = ((Real.exp (-1 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_one]
  have hr := congrArg Complex.re h
  rw [Complex.sub_re, Complex.one_re, hexp, Complex.ofReal_re, Complex.zero_re] at hr
  have hlt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

private lemma one_sub_cexp_one_ne_zero : (1 : ℂ) - Complex.exp 1 ≠ 0 := by
  intro h
  have hexp : Complex.exp 1 = ((Real.exp (1 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp, Complex.ofReal_one]
  have hr := congrArg Complex.re h
  rw [Complex.sub_re, Complex.one_re, hexp, Complex.ofReal_re, Complex.zero_re] at hr
  have hgt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  linarith

/-- Nonvanishing product condition `∏ b_i ≠ 0` for `b = capSuper sPer` whenever `sPer` is nonzero
everywhere. -/
theorem prod_capSuper_ne_zero {k : ℕ} {sPer : Fin k → ℝ} (hs : ∀ i : Fin k, sPer i ≠ 0) :
    ∏ i : Fin k, capSuper sPer i ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  rw [capSuper_def, neg_ne_zero]
  exact div_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (hs i)))
    one_sub_cexp_neg_one_ne_zero

/-- Nonvanishing product condition `∏ c_i ≠ 0` for `c = capSub sPer` whenever `sPer` is nonzero
everywhere. -/
theorem prod_capSub_ne_zero {k : ℕ} {sPer : Fin k → ℝ} (hs : ∀ i : Fin k, sPer i ≠ 0) :
    ∏ i : Fin k, capSub sPer i ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  rw [capSub_def]
  exact div_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (hs i))) one_sub_cexp_one_ne_zero

/-- Exact identification `(4.4)`: for `N = n * k` with `1 ≤ n`, `2 ≤ N`, `γ = 1`, `ℓ = 1`, and
`k`-periodic spacings `s`, the complexified gauge capacitance matrix `C^1` equals
`perturbedTridiagMatrix hk (capDiag hk sPer) (capSuper sPer) (capSub sPer) (capTopPert hk sPer)
(capBotPert hk sPer) (n * k)`. -/
theorem map_ofReal_gaugeCapacitanceMatrix_eq_perturbedTridiagMatrix {n k : ℕ} (hn : 1 ≤ n)
    (hk : 0 < k) (hN : 2 ≤ n * k) {s : Fin (n * k - 1) → ℝ} {sPer : Fin k → ℝ}
    (hper : periodicSpacing hk s sPer) :
    (gaugeCapacitanceMatrix (n * k) 1 (fun _ ↦ 1) s).map Complex.ofReal =
      perturbedTridiagMatrix hk (capDiag hk sPer) (capSuper sPer) (capSub sPer)
        (capTopPert hk sPer) (capBotPert hk sPer) (n * k) := by
  have hs_at : ∀ (m : ℕ) (hm : m < n * k - 1),
      (s ⟨m, hm⟩ : ℂ) = (sPer ⟨m % k, Nat.mod_lt m hk⟩ : ℂ) := fun m hm ↦ by
    rw [hper ⟨m, hm⟩]
  have hmod_last : (n * k - 1) % k = k - 1 := by
    have hnk : n * k - 1 = (n - 1) * k + (k - 1) := by
      have hsub : n * k = (n - 1) * k + k := by
        calc n * k = (n - 1 + 1) * k := by rw [Nat.sub_add_cancel hn]
          _ = (n - 1) * k + k := by rw [Nat.add_mul, one_mul]
      omega
    rw [hnk, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.sub_lt hk Nat.one_pos)]
  have hmod_add_sub (a : ℕ) (ha : 1 ≤ a) : (a % k + k - 1) % k = (a - 1) % k := by
    rw [Nat.add_sub_assoc hk, Nat.mod_add_mod,
      show a + (k - 1) = (a - 1) + k by omega, Nat.add_mod_right]
  ext i j
  rw [Matrix.map_apply, perturbedTridiagMatrix_apply, tridiagCoeff_def]
  by_cases hij : i.1 = j.1
  · have hij' : i = j := Fin.ext hij
    subst hij'
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq, gaugeCapacitanceMatrix_diag_zero hN]
      have hidx_mod0 : (⟨(0 : ℕ) % k, Nat.mod_lt 0 hk⟩ : Fin k) = ⟨0, hk⟩ :=
        Fin.ext (Nat.zero_mod k)
      have hidx0 : (⟨((0 : ℕ) + k - 1) % k, Nat.mod_lt _ hk⟩ : Fin k) =
          ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ :=
        Fin.ext (by dsimp only; rw [zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hk Nat.one_pos)])
      dsimp only
      split_ifs <;> try (exfalso; omega)
      rw [capDiag_def, capTopPert_def, hidx_mod0]
      dsimp only
      rw [hidx0]
      push_cast
      rw [hs_at 0 (by omega)]
      simp only [Nat.zero_mod, neg_mul, one_mul]
      ring
    · by_cases hiN : i.1 = n * k - 1
      · have hi_eq : i = ⟨n * k - 1, by omega⟩ := Fin.ext hiN
        rw [hi_eq, gaugeCapacitanceMatrix_diag_last hN]
        have hidx_last : (⟨(n * k - 1) % k, Nat.mod_lt _ hk⟩ : Fin k) =
            ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := Fin.ext hmod_last
        have hidx_prev : (⟨((n * k - 1) % k + k - 1) % k, Nat.mod_lt _ hk⟩ : Fin k) =
            ⟨(n * k - 2) % k, Nat.mod_lt _ hk⟩ := by
          apply Fin.ext
          dsimp only
          rw [hmod_add_sub (n * k - 1) (by omega)]
          congr 1
        dsimp only
        split_ifs <;> try (exfalso; omega)
        rw [capDiag_def, capBotPert_def]
        dsimp only
        rw [hidx_prev]
        have hidx_last' : (⟨((n * k - 1) : ℕ) % k, Nat.mod_lt _ hk⟩ : Fin k) =
            ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := hidx_last
        rw [hidx_last']
        push_cast
        rw [hs_at (n * k - 2) (by omega)]
        simp only [one_mul]
        ring
      · have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero hi0
        have hi_lt : i.1 + 1 < n * k := by omega
        rw [gaugeCapacitanceMatrix_diag_interior hN 1 (fun _ ↦ 1) s hi_pos hi_lt]
        have hidx_prev : (⟨(i.1 % k + k - 1) % k, Nat.mod_lt _ hk⟩ : Fin k) =
            ⟨(i.1 - 1) % k, Nat.mod_lt _ hk⟩ :=
          Fin.ext (hmod_add_sub i.1 hi_pos)
        have hnot0 : ¬ (i.1 = 0 ∧ i.1 = 0) := fun h ↦ hi0 h.1
        have hnotN : ¬ (i.1 = n * k - 1 ∧ i.1 = n * k - 1) := fun h ↦ hiN h.1
        simp only [hnot0, hnotN, ↓reduceIte, add_zero]
        rw [capDiag_def]
        dsimp only
        rw [hidx_prev]
        push_cast
        rw [hs_at i.1 (by omega), hs_at (i.1 - 1) (by omega)]
        simp only [neg_mul, one_mul]
        ring
  · by_cases h1 : i.1 + 1 = j.1
    · rw [gaugeCapacitanceMatrix_super hN 1 (fun _ ↦ 1) s h1]
      split_ifs <;> try (exfalso; omega)
      rw [capSuper_def]
      push_cast
      rw [hs_at i.1 (by omega)]
      simp only [neg_mul, one_mul]
      ring
    · by_cases h2 : j.1 + 1 = i.1
      · rw [gaugeCapacitanceMatrix_sub hN 1 (fun _ ↦ 1) s h2]
        split_ifs <;> try (exfalso; omega)
        rw [capSub_def]
        push_cast
        rw [hs_at j.1 (by omega)]
        simp only [one_mul]
        ring
      · rw [gaugeCapacitanceMatrix_off hN 1 (fun _ ↦ 1) s hij h1 h2]
        have hdiag : ¬ (i.1 = 0 ∧ j.1 = 0) := fun ⟨h0i, h0j⟩ ↦ hij (h0i.trans h0j.symm)
        have hlast : ¬ (i.1 = n * k - 1 ∧ j.1 = n * k - 1) :=
          fun ⟨hni, hnj⟩ ↦ hij (hni.trans hnj.symm)
        simp [hij, h1, h2, hdiag, hlast]

/-- Exact identification `(4.4)` for all `1 ≤ n * k` (including `n * k = 1`, where both
sides equal `0`). -/
theorem map_ofReal_gaugeCapacitanceMatrix_eq_perturbedTridiagMatrix_of_one_le {n k : ℕ}
    (hk : 0 < k) (hN : 1 ≤ n * k) {s : Fin (n * k - 1) → ℝ} {sPer : Fin k → ℝ}
    (hper : periodicSpacing hk s sPer) :
    (gaugeCapacitanceMatrix (n * k) 1 (fun _ ↦ 1) s).map Complex.ofReal =
      perturbedTridiagMatrix hk (capDiag hk sPer) (capSuper sPer) (capSub sPer)
        (capTopPert hk sPer) (capBotPert hk sPer) (n * k) := by
  have hn : 1 ≤ n := Nat.pos_of_mul_pos_right hN
  by_cases hN2 : 2 ≤ n * k
  · exact map_ofReal_gaugeCapacitanceMatrix_eq_perturbedTridiagMatrix hn hk hN2 hper
  · have hN1 : n * k = 1 := by omega
    have hn1 : n = 1 := by nlinarith
    have hk1 : k = 1 := by nlinarith
    subst hn1 hk1
    ext i j
    have hi0 : i.1 = 0 := by omega
    have hj0 : j.1 = 0 := by omega
    have hnot2 : ¬ (2 ≤ 1 * 1) := by decide
    rw [Matrix.map_apply, gaugeCapacitanceMatrix_def, dite_eq_right hnot2, Matrix.zero_apply,
      Complex.ofReal_zero, perturbedTridiagMatrix_apply, tridiagCoeff_def, capDiag_def,
      capTopPert_def, capBotPert_def]
    have hsub : 1 * 1 - 1 = 0 := rfl
    simp only [hi0, hj0, hsub, and_self, ↓reduceIte]
    have hfin0 : (⟨(0 + 1 - 1) % 1, Nat.mod_lt _ hk⟩ : Fin 1) = ⟨0, hk⟩ := Fin.ext rfl
    have hfin1 : (⟨1 - 1, Nat.sub_lt hk Nat.one_pos⟩ : Fin 1) = ⟨0, hk⟩ := Fin.ext rfl
    have hfin2 : (⟨0 % 1, Nat.mod_lt 0 hk⟩ : Fin 1) = ⟨0, hk⟩ := Fin.ext rfl
    rw [hfin0, hfin1, hfin2]
    ring

end Papers.arxiv_2401_12626
end
