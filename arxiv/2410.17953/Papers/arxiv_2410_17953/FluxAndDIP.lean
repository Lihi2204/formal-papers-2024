/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eduardo D. Sontag, "A concept of antifragility for dynamical systems", arXiv:2410.17953 (v2),
https://arxiv.org/abs/2410.17953v2. Original paper copyright (c) 2024 Eduardo D. Sontag, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2410_17953.Sequential

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Order.Field

/-!
# Flux–Growth Decomposition and Drug-Induced Proliferation Rate

This module formalizes Section 4 (Subsections 4.1–4.2) of Eduardo D. Sontag,
*A concept of antifragility for dynamical systems* (`arXiv:2410.17953v2`):

1. **Compartmental flux–growth decomposition (Section 4, lines 717–736) and Remark 4 (`rem:fast`)**:
   * `fluxMatrix`, `fluxGrowthRate`, exact reconstruction `eq_fluxMatrix` using the column-sum
     outgoing fluxes `∑ j ≠ i, A j i`, and irreducible Metzler criterion
     `fluxMatrix_isIrreducibleMetzler`.
   * Zero-growth conservative matrix `A₀ = fluxMatrix k 0` (`rem:fast`):
     `fluxMatrix_eq_zeroGrowth_add_diagonal`, column sums vanishing
     (`zeroGrowthMatrix_transpose_mulVec_ones`, left eigenvector `1ᵀ`), dominant Frobenius
     eigenvalue `0` (`zeroGrowthMatrix_frobeniusEig_eq_zero`), spectral membership
     `0 ∈ spectrum ℂ (A₀.map Complex.ofReal)`, and strict negative real parts `μ.re < 0` for all
     `μ ≠ 0` (`zeroGrowthMatrix_re_lt_zero`).
2. **Two-dimensional cell-type transition systems (Section 4.1, `eq:2dgeneral`, `eq:2d`)**:
   * `twoDimGeneralMatrix` and `twoDimMatrix`, structural identifications
     `twoDimMatrix_eq_twoDimGeneralMatrix`, `twoDimGeneralMatrix_eq_fluxMatrix`, and
     irreducibility `twoDimMatrix_isIrreducibleMetzler` for `a, k, u > 0`.
3. **Closed-form Frobenius eigenvalue and Theorem 3 (`theo:equal-DIP`, Section 4.2)**:
   * Trace `twoDimTrace`, determinant `twoDimDet`, discriminant `twoDimDisc`, and exact quadratic
     formula `twoDimMatrix_frobeniusEig` (`(T + √(T^2 - 4D)) / 2`).
   * Exact substitution `twoDimDisc_eq_shifted_quad`, conjugate limit
     `tendsto_neg_add_sqrt_quad_atTop` (`eq:lhopital` generalized to arbitrary `p, q : ℝ`), and
     `dipRate` (`(bk + du) / (k + u)`).
   * **Theorem 3 (`theo:equal-DIP`)**: `tendsto_twoDimMatrix_frobeniusEig_dipRate`,
     `tendsto_twoDimMatrix_logRate_dipRate`, and real-valued output rate convergence
     `tendsto_twoDimMatrix_outputRate_dipRate` as `a → +∞`.
4. **Drug antifragility and joint intended-domain witnesses**:
   * Exact algebraic convexity (`isAntifragileReward_dipRate`) for `d ≤ b`, concavity
     (`isAntifragileCost_dipRate`) for `b ≤ d`, strict convexity and concavity
     (`strictConvex_dipRate_of_lt`), and `twoDim_intended_domain_witness` verifying all hypotheses
     of the three main theorems jointly on concrete drug dynamics.
5. **Verified source discrepancies and sharp repairs (`Section 4`)**:
   * Row-sum vs column-sum outgoing-flux signoff (`erratum_fluxMatrix_rowSum_ne`, line 730).
   * Left vs right eigenvector `1` of `A₀` (`erratum_zeroGrowth_right_eigenvector_ne`,
     lines 746–748).
   * Conjugate sign `T - √(T^2 - 4D)` in the `λ` formula (`erratum_twoDim_sub_sqrt_ne`,
     line 874).

## Main declarations

* `fluxMatrix`, `fluxMatrix_def`, `fluxGrowthRate`, `fluxGrowthRate_def`, `eq_fluxMatrix`,
  `fluxMatrix_isIrreducibleMetzler`, `fluxMatrix_eq_zeroGrowth_add_diagonal`,
  `zeroGrowthMatrix_transpose_mulVec_ones`, `zeroGrowthMatrix_frobeniusEig_eq_zero`,
  `zeroGrowthMatrix_zero_mem_spectrum`, `zeroGrowthMatrix_re_lt_zero`,
  `tendsto_twoDim_spectralGap_atTop`.
* `twoDimGeneralMatrix`, `twoDimGeneralMatrix_def`, `twoDimMatrix`, `twoDimMatrix_def`,
  `twoDimMatrix_eq_twoDimGeneralMatrix`, `twoDimGeneralMatrix_eq_fluxMatrix`,
  `twoDimMatrix_isIrreducibleMetzler`.
* `twoDimTrace`, `twoDimTrace_def`, `twoDimDet`, `twoDimDet_def`, `twoDimDisc`,
  `twoDimDisc_def`, `twoDimDisc_pos`, `twoDimMatrix_frobeniusEig`,
  `twoDimDisc_eq_shifted_quad`, `tendsto_neg_add_sqrt_quad_atTop`, `dipRate`, `dipRate_def`,
  `tendsto_twoDimMatrix_frobeniusEig_dipRate`, `tendsto_twoDimMatrix_logRate_dipRate`,
  `tendsto_twoDimMatrix_outputRate_dipRate`.
* `isAntifragileReward_dipRate`, `isAntifragileCost_dipRate`, `strictConvex_dipRate_of_lt`,
  `twoDim_intended_domain_witness`.
* `erratum_fluxMatrix_rowSum_ne`, `erratum_zeroGrowth_right_eigenvector_ne`,
  `erratum_twoDim_sub_sqrt_ne`.

## Source correspondence

Corresponds to `2024_11_arxiv_v2_fragility_sontag.tex`
(`arXiv:2410.17953v2`), Section 4 (lines 717–915):
* Lines 720–736: `fluxMatrix`, `fluxGrowthRate`, `eq_fluxMatrix`, `fluxMatrix_isIrreducibleMetzler`.
* `rem:fast` (lines 738–764): `fluxMatrix_eq_zeroGrowth_add_diagonal`,
  `zeroGrowthMatrix_transpose_mulVec_ones`, `zeroGrowthMatrix_frobeniusEig_eq_zero`,
  `zeroGrowthMatrix_zero_mem_spectrum`, `zeroGrowthMatrix_re_lt_zero`,
  `tendsto_twoDim_spectralGap_atTop`. Note: qualitative general-`n` perturbation commentary
  (`lines 755–763`, citing Sontag's control textbook on eigenvalue continuity) motivates
  Section 4.1–4.2 and is formalized quantitatively for `n = 2`.
* `eq:2dgeneral` and `eq:2d` (lines 768–804): `twoDimGeneralMatrix`, `twoDimMatrix`,
  `twoDimMatrix_eq_twoDimGeneralMatrix`, `twoDimGeneralMatrix_eq_fluxMatrix`,
  `twoDimMatrix_isIrreducibleMetzler`.
* `eq:dip`, `theo:equal-DIP`, `eq:lhopital` (lines 808–915): `twoDimTrace`, `twoDimDet`,
  `twoDimDisc`, `twoDimMatrix_frobeniusEig`, `twoDimDisc_eq_shifted_quad`,
  `tendsto_neg_add_sqrt_quad_atTop`, `dipRate`, `tendsto_twoDimMatrix_frobeniusEig_dipRate`,
  `tendsto_twoDimMatrix_logRate_dipRate`, `tendsto_twoDimMatrix_outputRate_dipRate`.

## Formalization Notes

* Line 730 prints row-sum `b_i := a_{ii} + ∑_{j ≠ i} a_{ij}` instead of column-sum
  `A i i + ∑_{j ≠ i} A j i` matching the matrix at lines 723–728
  (`erratum_fluxMatrix_rowSum_ne`).
* Lines 746–748 state that zero column sums of `A₀` make `1` a right eigenvector rather than a
  left eigenvector (`erratum_zeroGrowth_right_eigenvector_ne`).
* Line 874 prints `(1/2)(T - √(T^2 - 4D))` instead of `(1/2)(T + √(T^2 - 4D))`
  (`erratum_twoDim_sub_sqrt_ne`).
-/

@[expose] public section

open Filter Set
open scoped Topology Matrix

namespace Papers.arxiv_2410_17953

section FluxDecomposition

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Compartmental flux–growth matrix: off-diagonal entry `(i, j)` is the incoming flux `a i j`
from compartment `j` to `i`, and diagonal entry `(i, i)` is `-∑_{k ≠ i} a k i + b i`. -/
def fluxMatrix (a : Matrix n n ℝ) (b : n → ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ if i = j then -(∑ k ∈ Finset.univ.erase i, a k i) + b i else a i j

theorem fluxMatrix_def (a : Matrix n n ℝ) (b : n → ℝ) :
    fluxMatrix a b =
      Matrix.of fun i j ↦
        if i = j then -(∑ k ∈ Finset.univ.erase i, a k i) + b i else a i j :=
  rfl

@[simp]
theorem fluxMatrix_apply_same (a : Matrix n n ℝ) (b : n → ℝ) (i : n) :
    fluxMatrix a b i i = -(∑ k ∈ Finset.univ.erase i, a k i) + b i := by
  simp [fluxMatrix_def]

@[simp]
theorem fluxMatrix_apply_ne (a : Matrix n n ℝ) (b : n → ℝ) {i j : n} (hij : i ≠ j) :
    fluxMatrix a b i j = a i j := by
  simp [fluxMatrix_def, hij]

/-- Compartmental net growth rate `b i = A i i + ∑_{j ≠ i} A j i` (repaired column-sum
formula). -/
def fluxGrowthRate (A : Matrix n n ℝ) (i : n) : ℝ :=
  A i i + ∑ j ∈ Finset.univ.erase i, A j i

theorem fluxGrowthRate_def (A : Matrix n n ℝ) (i : n) :
    fluxGrowthRate A i = A i i + ∑ j ∈ Finset.univ.erase i, A j i := rfl

/-- Exact flux–growth decomposition `A = fluxMatrix A (fluxGrowthRate A)` for every matrix
`A`. -/
theorem eq_fluxMatrix (A : Matrix n n ℝ) : A = fluxMatrix A (fluxGrowthRate A) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [fluxMatrix_apply_same, fluxGrowthRate_def]
    ring
  · rw [fluxMatrix_apply_ne _ _ hij]

/-- A flux–growth matrix with strictly positive off-diagonal fluxes `a i j > 0` (`i ≠ j`) is
irreducible Metzler. -/
theorem fluxMatrix_isIrreducibleMetzler {a : Matrix n n ℝ} (b : n → ℝ)
    (hpos : ∀ i j, i ≠ j → 0 < a i j) : (fluxMatrix a b).IsIrreducibleMetzler := by
  refine Matrix.isIrreducibleMetzler_of_pos_offDiag fun i j hij ↦ ?_
  rw [fluxMatrix_apply_ne _ _ hij]
  exact hpos i j hij

/-- Additive splitting `fluxMatrix a b = fluxMatrix a 0 + Matrix.diagonal b`. -/
theorem fluxMatrix_eq_zeroGrowth_add_diagonal (a : Matrix n n ℝ) (b : n → ℝ) :
    fluxMatrix a b = fluxMatrix a 0 + Matrix.diagonal b := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [fluxMatrix_apply_same]
  · simp [hij]

/-- Zero-growth matrix `A₀ = fluxMatrix a 0` has every column sum equal to zero, so the all-ones
vector is a left eigenvector with eigenvalue `0`. -/
theorem zeroGrowthMatrix_transpose_mulVec_ones (a : Matrix n n ℝ) :
    (fluxMatrix a 0)ᵀ *ᵥ (fun _ ↦ 1) = 0 := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one, Pi.zero_apply]
  have hsplit : ∑ i : n, fluxMatrix a 0 i j =
      fluxMatrix a 0 j j + ∑ i ∈ Finset.univ.erase j, fluxMatrix a 0 i j := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ fluxMatrix a 0 i j) (Finset.mem_univ j)]
  rw [hsplit, fluxMatrix_apply_same, Pi.zero_apply, add_zero]
  have hsum : ∑ i ∈ Finset.univ.erase j, fluxMatrix a 0 i j =
      ∑ i ∈ Finset.univ.erase j, a i j := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact fluxMatrix_apply_ne a 0 (Finset.ne_of_mem_erase hi)
  rw [hsum, neg_add_cancel]

/-- For strictly positive off-diagonal fluxes on a nonempty index set `n`, the conservative
zero-growth matrix `A₀ = fluxMatrix a 0` has Frobenius eigenvalue `λ_F(A₀) = 0`. -/
theorem zeroGrowthMatrix_frobeniusEig_eq_zero [Nonempty n] {a : Matrix n n ℝ}
    (hpos : ∀ i j, i ≠ j → 0 < a i j) : (fluxMatrix a 0).frobeniusEig = 0 := by
  have hA₀ : (fluxMatrix a 0).IsIrreducibleMetzler := fluxMatrix_isIrreducibleMetzler 0 hpos
  have hT : (fluxMatrix a 0)ᵀ.IsIrreducibleMetzler := hA₀.transpose
  have hw : ∀ i : n, (0 : ℝ) ≤ (fun _ : n ↦ (1 : ℝ)) i := fun _ ↦ zero_le_one
  have hw0 : (fun _ : n ↦ (1 : ℝ)) ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty n›
    exact fun h ↦ one_ne_zero (congrFun h i₀)
  have hmul : (fluxMatrix a 0)ᵀ *ᵥ (fun _ ↦ 1) = (0 : ℝ) • (fun _ ↦ 1) := by
    rw [zeroGrowthMatrix_transpose_mulVec_ones, zero_smul]
  have h0 : 0 = (fluxMatrix a 0)ᵀ.frobeniusEig :=
    hT.frobeniusEig_eq_of_mulVec_eq_smul hw hw0 hmul
  rw [hA₀.frobeniusEig_transpose] at h0
  exact h0.symm

/-- Zero belongs to the complex spectrum of `fluxMatrix a 0` whenever off-diagonal fluxes are
strictly positive and `n` is nonempty. -/
theorem zeroGrowthMatrix_zero_mem_spectrum [Nonempty n] {a : Matrix n n ℝ}
    (hpos : ∀ i j, i ≠ j → 0 < a i j) :
    (0 : ℂ) ∈ spectrum ℂ ((fluxMatrix a 0).map Complex.ofReal) := by
  have hA₀ : (fluxMatrix a 0).IsIrreducibleMetzler := fluxMatrix_isIrreducibleMetzler 0 hpos
  have h0 := hA₀.frobeniusEig_mem_spectrum
  rwa [zeroGrowthMatrix_frobeniusEig_eq_zero hpos, Complex.ofReal_zero] at h0

/-- Every nonzero eigenvalue `μ` in the complex spectrum of `A₀ = fluxMatrix a 0` has strictly
negative real part. -/
theorem zeroGrowthMatrix_re_lt_zero [Nonempty n] {a : Matrix n n ℝ}
    (hpos : ∀ i j, i ≠ j → 0 < a i j) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((fluxMatrix a 0).map Complex.ofReal)) (hμ0 : μ ≠ 0) :
    μ.re < 0 := by
  have hA₀ : (fluxMatrix a 0).IsIrreducibleMetzler := fluxMatrix_isIrreducibleMetzler 0 hpos
  have hf := hA₀.re_lt_frobeniusEig_of_mem_spectrum hμ
  rw [zeroGrowthMatrix_frobeniusEig_eq_zero hpos, Complex.ofReal_zero] at hf
  exact hf hμ0

end FluxDecomposition

section TwoDimModel

/-- General `2 × 2` cell-type transition matrix `![![-kOn + b₁, kOff], ![kOn, -kOff + b₂]]`. -/
def twoDimGeneralMatrix (kOn kOff b₁ b₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-kOn + b₁, kOff], ![kOn, -kOff + b₂]]

theorem twoDimGeneralMatrix_def (kOn kOff b₁ b₂ : ℝ) :
    twoDimGeneralMatrix kOn kOff b₁ b₂ =
      Matrix.of ![![-kOn + b₁, kOff], ![kOn, -kOff + b₂]] := rfl

@[simp]
theorem twoDimGeneralMatrix_apply_00 (kOn kOff b₁ b₂ : ℝ) :
    twoDimGeneralMatrix kOn kOff b₁ b₂ 0 0 = -kOn + b₁ := rfl

@[simp]
theorem twoDimGeneralMatrix_apply_01 (kOn kOff b₁ b₂ : ℝ) :
    twoDimGeneralMatrix kOn kOff b₁ b₂ 0 1 = kOff := rfl

@[simp]
theorem twoDimGeneralMatrix_apply_10 (kOn kOff b₁ b₂ : ℝ) :
    twoDimGeneralMatrix kOn kOff b₁ b₂ 1 0 = kOn := rfl

@[simp]
theorem twoDimGeneralMatrix_apply_11 (kOn kOff b₁ b₂ : ℝ) :
    twoDimGeneralMatrix kOn kOff b₁ b₂ 1 1 = -kOff + b₂ := rfl

/-- Drug-concentration-dependent `2 × 2` matrix `![![b - a * u, a * k], ![a * u, d - a * k]]`. -/
def twoDimMatrix (a b d k u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![b - a * u, a * k], ![a * u, d - a * k]]

theorem twoDimMatrix_def (a b d k u : ℝ) :
    twoDimMatrix a b d k u = Matrix.of ![![b - a * u, a * k], ![a * u, d - a * k]] := rfl

@[simp]
theorem twoDimMatrix_apply_00 (a b d k u : ℝ) :
    twoDimMatrix a b d k u 0 0 = b - a * u := rfl

@[simp]
theorem twoDimMatrix_apply_01 (a b d k u : ℝ) :
    twoDimMatrix a b d k u 0 1 = a * k := rfl

@[simp]
theorem twoDimMatrix_apply_10 (a b d k u : ℝ) :
    twoDimMatrix a b d k u 1 0 = a * u := rfl

@[simp]
theorem twoDimMatrix_apply_11 (a b d k u : ℝ) :
    twoDimMatrix a b d k u 1 1 = d - a * k := rfl

/-- Exact identification of `twoDimMatrix a b d k u` with
`twoDimGeneralMatrix (a * u) (a * k) b d`. -/
theorem twoDimMatrix_eq_twoDimGeneralMatrix (a b d k u : ℝ) :
    twoDimMatrix a b d k u = twoDimGeneralMatrix (a * u) (a * k) b d := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg, add_comm]

/-- Exact identification of `twoDimGeneralMatrix` as a `Fin 2` compartmental flux matrix. -/
theorem twoDimGeneralMatrix_eq_fluxMatrix (kOn kOff b₁ b₂ : ℝ) :
    twoDimGeneralMatrix kOn kOff b₁ b₂ =
      fluxMatrix (Matrix.of ![![0, kOff], ![kOn, 0]]) ![b₁, b₂] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]

/-- For `a > 0`, `k > 0`, and `u > 0`, `twoDimMatrix a b d k u` is irreducible Metzler. -/
theorem twoDimMatrix_isIrreducibleMetzler {a k u : ℝ} (ha : 0 < a) (hk : 0 < k) (hu : 0 < u)
    (b d : ℝ) : (twoDimMatrix a b d k u).IsIrreducibleMetzler := by
  refine Matrix.isIrreducibleMetzler_of_pos_offDiag fun i j hij ↦ ?_
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact mul_pos ha hk
  · exact mul_pos ha hu
  · exact (hij rfl).elim

end TwoDimModel

section DIPRateTheorem

/-- Trace `T = b + d - a * (k + u)` of `twoDimMatrix a b d k u`. -/
def twoDimTrace (a b d k u : ℝ) : ℝ :=
  b + d - a * (k + u)

theorem twoDimTrace_def (a b d k u : ℝ) :
    twoDimTrace a b d k u = b + d - a * (k + u) := rfl

/-- Determinant `D = b * d - a * (b * k + d * u)` of `twoDimMatrix a b d k u`. -/
def twoDimDet (a b d k u : ℝ) : ℝ :=
  b * d - a * (b * k + d * u)

theorem twoDimDet_def (a b d k u : ℝ) :
    twoDimDet a b d k u = b * d - a * (b * k + d * u) := rfl

/-- Characteristic discriminant `T^2 - 4D` of `twoDimMatrix a b d k u`. -/
def twoDimDisc (a b d k u : ℝ) : ℝ :=
  (twoDimTrace a b d k u) ^ 2 - 4 * twoDimDet a b d k u

theorem twoDimDisc_def (a b d k u : ℝ) :
    twoDimDisc a b d k u = (twoDimTrace a b d k u) ^ 2 - 4 * twoDimDet a b d k u := rfl

/-- Sum-of-squares algebraic form `twoDimDisc = ((b - a * u) - (d - a * k))^2 + 4 * a^2 * k * u`. -/
theorem twoDimDisc_eq_sq_add (a b d k u : ℝ) :
    twoDimDisc a b d k u = ((b - a * u) - (d - a * k)) ^ 2 + 4 * a ^ 2 * k * u := by
  simp only [twoDimDisc_def, twoDimTrace_def, twoDimDet_def]
  ring

/-- Strict positivity of `twoDimDisc a b d k u` when `a > 0`, `k > 0`, and `u > 0`. -/
theorem twoDimDisc_pos {a k u : ℝ} (ha : 0 < a) (hk : 0 < k) (hu : 0 < u) (b d : ℝ) :
    0 < twoDimDisc a b d k u := by
  rw [twoDimDisc_eq_sq_add]
  have h1 : 0 ≤ ((b - a * u) - (d - a * k)) ^ 2 := sq_nonneg _
  have h2 : 0 < 4 * a ^ 2 * k * u := by positivity
  linarith

/-- Closed-form Frobenius eigenvalue `(T + √(T^2 - 4D)) / 2` of `twoDimMatrix a b d k u`
when `a, k, u > 0`. -/
theorem twoDimMatrix_frobeniusEig {a k u : ℝ} (ha : 0 < a) (hk : 0 < k) (hu : 0 < u) (b d : ℝ) :
    (twoDimMatrix a b d k u).frobeniusEig =
      (twoDimTrace a b d k u + Real.sqrt (twoDimDisc a b d k u)) / 2 := by
  have hA := twoDimMatrix_isIrreducibleMetzler ha hk hu b d
  let T := twoDimTrace a b d k u
  let D := twoDimDet a b d k u
  let Δ := twoDimDisc a b d k u
  let r := (T + Real.sqrt Δ) / 2
  have hΔ_pos : 0 < Δ := twoDimDisc_pos ha hk hu b d
  have hsq : |b - a * u - (d - a * k)| < Real.sqrt Δ := by
    have hlt : ((b - a * u) - (d - a * k)) ^ 2 < Δ := by
      have heq := twoDimDisc_eq_sq_add a b d k u
      have hpos4 : 0 < 4 * a ^ 2 * k * u := by positivity
      change ((b - a * u) - (d - a * k)) ^ 2 < Δ
      linarith
    have habs : |b - a * u - (d - a * k)| = Real.sqrt (((b - a * u) - (d - a * k)) ^ 2) :=
      (Real.sqrt_sq_eq_abs _).symm
    rw [habs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  have hv₂_pos : 0 < r - (b - a * u) := by
    have hdiff : 2 * (r - (b - a * u)) = Real.sqrt Δ - ((b - a * u) - (d - a * k)) := by
      dsimp only [r, T]
      rw [twoDimTrace_def]
      ring
    have hsub : ((b - a * u) - (d - a * k)) < Real.sqrt Δ :=
      (le_abs_self _).trans_lt hsq
    linarith
  let v : Fin 2 → ℝ := ![a * k, r - (b - a * u)]
  have hv_pos : ∀ i, 0 < v i := fun i ↦ by
    fin_cases i
    · exact mul_pos ha hk
    · exact hv₂_pos
  have hv0 : v ≠ 0 := fun h ↦ (hv_pos 0).ne' (congrFun h 0)
  have hquad : (r - (b - a * u)) * (r - (d - a * k)) = a ^ 2 * k * u := by
    have hsqrt_sq : (Real.sqrt Δ) ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
    have hT_eq : (b - a * u) + (d - a * k) = T := by
      dsimp only [T]; rw [twoDimTrace_def]; ring
    have hD_eq : (b - a * u) * (d - a * k) - a ^ 2 * k * u = D := by
      dsimp only [D]; rw [twoDimDet_def]; ring
    have hchar : r ^ 2 - T * r + D = 0 := by
      dsimp only [r]
      have hΔ_def : Δ = T ^ 2 - 4 * D := twoDimDisc_def a b d k u
      calc ((T + Real.sqrt Δ) / 2) ^ 2 - T * ((T + Real.sqrt Δ) / 2) + D
          = ((Real.sqrt Δ) ^ 2 - (T ^ 2 - 4 * D)) / 4 := by ring
        _ = (Δ - Δ) / 4 := by rw [hsqrt_sq, hΔ_def]
        _ = 0 := by ring
    calc (r - (b - a * u)) * (r - (d - a * k))
        = r ^ 2 - ((b - a * u) + (d - a * k)) * r + (b - a * u) * (d - a * k) := by ring
      _ = (r ^ 2 - T * r + D) + a ^ 2 * k * u := by rw [hT_eq, ← hD_eq]; ring
      _ = a ^ 2 * k * u := by rw [hchar, zero_add]
  have hAv : twoDimMatrix a b d k u *ᵥ v = r • v := by
    ext i
    fin_cases i
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta,
        twoDimMatrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul, v]
      ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Fin.mk_one,
        twoDimMatrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul, v]
      have h1 : a * u * (a * k) = a ^ 2 * k * u := by ring
      linarith [hquad, h1]
  exact (hA.frobeniusEig_eq_of_mulVec_eq_smul (fun i ↦ (hv_pos i).le) hv0 hAv).symm

/-- Spectral gap divergence for the two-compartment drug matrix: `√(twoDimDisc a b d k u)`
diverges to `+∞` as `a → +∞` when `k > 0` and `u > 0`. -/
theorem tendsto_twoDim_spectralGap_atTop (b d : ℝ) {k u : ℝ} (hk : 0 < k) (hu : 0 < u) :
    Tendsto (fun a : ℝ ↦ Real.sqrt (twoDimDisc a b d k u)) atTop atTop := by
  have hku : 0 < k + u := add_pos hk hu
  have hdiscr_ge :
      ∀ a : ℝ, (4 * k * u / (k + u) ^ 2) * (a * (k + u)) ^ 2 ≤ twoDimDisc a b d k u := by
    intro a
    rw [twoDimDisc_eq_sq_add]
    have h4 : 4 * k * u / (k + u) ^ 2 * (a * (k + u)) ^ 2 = 4 * a ^ 2 * k * u := by
      field_simp [hku.ne']
    rw [h4]
    linarith [sq_nonneg ((b - a * u) - (d - a * k))]
  have hcoeff : 0 < 2 * Real.sqrt (k * u) := mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hk hu))
  have hlin : Tendsto (fun a : ℝ ↦ (2 * Real.sqrt (k * u)) * a) atTop atTop :=
    tendsto_const_nhds.pos_mul_atTop hcoeff tendsto_id
  refine tendsto_atTop_mono (fun a ↦ ?_) hlin
  rcases le_total a 0 with ha | ha
  · have hnonpos : (2 * Real.sqrt (k * u)) * a ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcoeff.le ha
    exact hnonpos.trans (Real.sqrt_nonneg _)
  · have hsq : ((2 * Real.sqrt (k * u)) * a) ^ 2 ≤ twoDimDisc a b d k u := by
      have h4 := hdiscr_ge a
      have hrewrite : (4 * k * u / (k + u) ^ 2) * (a * (k + u)) ^ 2 =
          ((2 * Real.sqrt (k * u)) * a) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_pos hk hu).le]
        field_simp [hku.ne']
        ring
      rwa [← hrewrite]
    have hsqrt_le := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (mul_nonneg hcoeff.le ha)] at hsqrt_le

/-- Algebraic substitution identity for `twoDimDisc`: when `k + u ≠ 0`,
`T^2 - 4D = x^2 - p * x + q` with `x = a * (k + u) - (b + d)`. -/
theorem twoDimDisc_eq_shifted_quad (a b d : ℝ) {k u : ℝ} (hku : k + u ≠ 0) :
    let x := a * (k + u) - (b + d)
    let p := -4 * (b * k + d * u) / (k + u)
    let q := 4 * (k * b ^ 2 + u * d ^ 2) / (k + u)
    twoDimDisc a b d k u = x ^ 2 - p * x + q := by
  dsimp only
  rw [twoDimDisc_def, twoDimTrace_def, twoDimDet_def]
  field_simp [hku]
  ring

/-- Algebraic conjugate-rationalization limit for all `p, q : ℝ`:
`lim_{x → +∞} (-x + √(x^2 - p * x + q)) = -p / 2`. -/
theorem tendsto_neg_add_sqrt_quad_atTop (p q : ℝ) :
    Tendsto (fun x : ℝ ↦ -x + Real.sqrt (x ^ 2 - p * x + q)) atTop (𝓝 (-p / 2)) := by
  have hquad_pos : ∀ᶠ x : ℝ in atTop, 0 < x ^ 2 - p * x + q := by
    filter_upwards [eventually_gt_atTop (max 1 (|p| + |q| + 1))] with x hx
    have hx1 : 1 < x := (le_max_left _ _).trans_lt hx
    have hxpq : |p| + |q| + 1 < x := (le_max_right _ _).trans_lt hx
    have hpx : p * x ≤ |p| * x :=
      mul_le_mul_of_nonneg_right (le_abs_self p) (zero_le_one.trans hx1.le)
    have hq : -q ≤ |q| := neg_le_abs q
    have hq_le : |q| ≤ |q| * x := le_mul_of_one_le_right (abs_nonneg q) hx1.le
    nlinarith
  have h_inv : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h_inside : Tendsto (fun x : ℝ ↦ 1 - p * x⁻¹ + q * (x⁻¹) ^ 2) atTop (𝓝 1) := by
    have hp : Tendsto (fun x : ℝ ↦ p * x⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul h_inv
    have hq : Tendsto (fun x : ℝ ↦ q * (x⁻¹) ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (h_inv.pow 2)
    simpa using (tendsto_const_nhds.sub hp).add hq
  have h_sqrt : Tendsto (fun x : ℝ ↦ Real.sqrt (1 - p * x⁻¹ + q * (x⁻¹) ^ 2)) atTop (𝓝 1) := by
    have h := (Real.continuous_sqrt.tendsto 1).comp h_inside
    rw [Real.sqrt_one] at h
    exact h
  have h_den :
      Tendsto (fun x : ℝ ↦ 1 + Real.sqrt (1 - p * x⁻¹ + q * (x⁻¹) ^ 2)) atTop (𝓝 2) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add h_sqrt
    rwa [one_add_one_eq_two] at h
  have h_num : Tendsto (fun x : ℝ ↦ -p + q * x⁻¹) atTop (𝓝 (-p)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul h_inv)
  have h_quot :
      Tendsto (fun x : ℝ ↦ (-p + q * x⁻¹) / (1 + Real.sqrt (1 - p * x⁻¹ + q * (x⁻¹) ^ 2)))
        atTop (𝓝 (-p / 2)) :=
    h_num.div h_den two_ne_zero
  refine h_quot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hquad_pos] with x hx0 hqp
  have hsqrt_nonneg : 0 ≤ Real.sqrt (1 - p * x⁻¹ + q * (x⁻¹) ^ 2) := Real.sqrt_nonneg _
  have hden_ne : x + Real.sqrt (x ^ 2 - p * x + q) ≠ 0 := by
    have hpos_den : 0 < x + Real.sqrt (x ^ 2 - p * x + q) :=
      add_pos_of_pos_of_nonneg hx0 (Real.sqrt_nonneg _)
    exact hpos_den.ne'
  have hsqrt_scale :
      Real.sqrt (x ^ 2 - p * x + q) = x * Real.sqrt (1 - p * x⁻¹ + q * (x⁻¹) ^ 2) := by
    have heq : x ^ 2 - p * x + q = x ^ 2 * (1 - p * x⁻¹ + q * (x⁻¹) ^ 2) := by
      field_simp [hx0.ne']
    rw [heq, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx0.le]
  have hconj :
      (-x + Real.sqrt (x ^ 2 - p * x + q)) * (x + Real.sqrt (x ^ 2 - p * x + q)) =
        -p * x + q := by
    calc (-x + Real.sqrt (x ^ 2 - p * x + q)) * (x + Real.sqrt (x ^ 2 - p * x + q))
        = (Real.sqrt (x ^ 2 - p * x + q)) ^ 2 - x ^ 2 := by ring
      _ = (x ^ 2 - p * x + q) - x ^ 2 := by rw [Real.sq_sqrt hqp.le]
      _ = -p * x + q := by ring
  have hLHS :
      -x + Real.sqrt (x ^ 2 - p * x + q) = (-p * x + q) / (x + Real.sqrt (x ^ 2 - p * x + q)) :=
    eq_div_of_mul_eq hden_ne hconj
  rw [hLHS, hsqrt_scale]
  have hden1_ne : 1 + Real.sqrt (1 - p * x⁻¹ + q * (x⁻¹) ^ 2) ≠ 0 := by linarith
  field_simp [hx0.ne', hden1_ne]

/-- Drug-induced proliferation (DIP) asymptotic rate `ρ_DIP(u) = (b * k + d * u) / (k + u)`. -/
noncomputable def dipRate (b d k u : ℝ) : ℝ :=
  (b * k + d * u) / (k + u)

theorem dipRate_def (b d k u : ℝ) :
    dipRate b d k u = (b * k + d * u) / (k + u) := rfl

/-- Eigenvalue form of the equal-DIP asymptotic limit: for fixed `b, d : ℝ`, `k > 0`, and
`u > 0`, `(twoDimMatrix a b d k u).frobeniusEig → dipRate b d k u` as `a → +∞`. -/
theorem tendsto_twoDimMatrix_frobeniusEig_dipRate (b d : ℝ) {k u : ℝ} (hk : 0 < k)
    (hu : 0 < u) :
    Tendsto (fun a ↦ (twoDimMatrix a b d k u).frobeniusEig) atTop (𝓝 (dipRate b d k u)) := by
  have hku : 0 < k + u := add_pos hk hu
  let p : ℝ := -4 * (b * k + d * u) / (k + u)
  let q : ℝ := 4 * (k * b ^ 2 + u * d ^ 2) / (k + u)
  have hx : Tendsto (fun a : ℝ ↦ a * (k + u) - (b + d)) atTop atTop := by
    have h := tendsto_atTop_add_const_right atTop (-(b + d)) (tendsto_id.atTop_mul_const hku)
    simpa [sub_eq_add_neg] using h
  have hquad := (tendsto_neg_add_sqrt_quad_atTop p q).comp hx
  have hhalf :
      Tendsto (fun a : ℝ ↦ (-(a * (k + u) - (b + d)) +
          Real.sqrt ((a * (k + u) - (b + d)) ^ 2 - p * (a * (k + u) - (b + d)) + q)) / 2)
        atTop (𝓝 ((-p / 2) / 2)) :=
    hquad.div_const 2
  have hlim_eq : (-p / 2) / 2 = dipRate b d k u := by
    dsimp only [p]
    rw [dipRate_def]
    ring
  rw [hlim_eq] at hhalf
  refine hhalf.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  rw [twoDimMatrix_frobeniusEig ha hk hu b d, twoDimTrace_def,
    twoDimDisc_eq_shifted_quad a b d hku.ne']
  dsimp only [Function.comp_def, p, q]
  congr 1
  ring_nf

/-- Logarithmic-rate form of the equal-DIP limit: for any strictly positive initial state `x₀` and
readout `c`, the extended-real logarithmic rate of `twoDimMatrix a b d k u` equals
`((twoDimMatrix a b d k u).frobeniusEig : EReal)` for all `a > 0`, and its underlying real growth
rate converges to `dipRate b d k u` as `a → +∞`. -/
theorem tendsto_twoDimMatrix_logRate_dipRate (b d : ℝ) {k u : ℝ} (hk : 0 < k) (hu : 0 < u)
    {c x₀ : Fin 2 → ℝ} (hx₀ : ∀ i, 0 < x₀ i) (hc : ∀ i, 0 < c i) :
    (∀ {a : ℝ}, 0 < a →
      logRate (fun t ↦ posLinearOutput (fun _ : Unit ↦ twoDimMatrix a b d k u) c () x₀ t) =
        (((twoDimMatrix a b d k u).frobeniusEig : ℝ) : EReal)) ∧
      Tendsto (fun a : ℝ ↦
        (twoDimMatrix a b d k u).frobeniusEig) atTop (𝓝 (dipRate b d k u)) := by
  refine ⟨fun {a} ha ↦ ?_, tendsto_twoDimMatrix_frobeniusEig_dipRate b d hk hu⟩
  exact (positiveLinear_logRate_eq_frobeniusEig (fun _ : Unit ↦ twoDimMatrix a b d k u) c ()
    (twoDimMatrix_isIrreducibleMetzler ha hk hu b d) hx₀ hc).2.2

/-- Real-valued time-limit rate convergence for the two-compartment drug model: for fixed `k > 0`,
`u > 0`, and strictly positive `x₀, c`,
`lim_{a → +∞} lim_{t → +∞} t⁻¹ ln y(t; a) = dipRate b d k u`. -/
theorem tendsto_twoDimMatrix_outputRate_dipRate (b d : ℝ) {k u : ℝ} (hk : 0 < k) (hu : 0 < u)
    {c x₀ : Fin 2 → ℝ} (hx₀ : ∀ i, 0 < x₀ i) (hc : ∀ i, 0 < c i) :
    Tendsto
      (fun a : ℝ ↦
        limUnder atTop (fun t : ℝ ↦
          t⁻¹ * Real.log (posLinearOutput (fun _ : Unit ↦ twoDimMatrix a b d k u) c () x₀ t)))
      atTop (𝓝 (dipRate b d k u)) := by
  refine (tendsto_twoDimMatrix_frobeniusEig_dipRate b d hk hu).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  have hA := twoDimMatrix_isIrreducibleMetzler ha hk hu b d
  exact ((positiveLinear_logRate_eq_frobeniusEig (fun _ : Unit ↦ twoDimMatrix a b d k u) c ()
    hA hx₀ hc).2.1.limUnder_eq).symm

end DIPRateTheorem

section DrugAntifragilityAndWitnesses

/-- Algebraic Jensen identity for `dipRate`:
`dipRate b d k (α u₁ + (1 - α) u₂) - (α * dipRate b d k u₁ + (1 - α) * dipRate b d k u₂) =
-(b - d) * k * α * (1 - α) * (u₁ - u₂)^2 / ((k + α u₁ + (1 - α) u₂) * (k + u₁) * (k + u₂))`. -/
private lemma dipRate_combo_sub (b d k u₁ u₂ α : ℝ) (hk₁ : k + u₁ ≠ 0) (hk₂ : k + u₂ ≠ 0)
    (hkc : k + (α * u₁ + (1 - α) * u₂) ≠ 0) :
    dipRate b d k (α * u₁ + (1 - α) * u₂) - (α * dipRate b d k u₁ + (1 - α) * dipRate b d k u₂) =
      -((b - d) * k * α * (1 - α) * (u₁ - u₂) ^ 2) /
        ((k + (α * u₁ + (1 - α) * u₂)) * (k + u₁) * (k + u₂)) := by
  simp only [dipRate_def]
  field_simp [hk₁, hk₂, hkc]
  ring

/-- On `U = Set.Ioi 0` with `k > 0`, `u ↦ dipRate b d k u` is convex (`IsAntifragileReward`)
whenever the sensitive growth rate `b` dominates the tolerant growth rate `d` (`d ≤ b`). -/
theorem isAntifragileReward_dipRate (b d : ℝ) {k : ℝ} (hk : 0 < k) (hdb : d ≤ b) :
    IsAntifragileReward (Set.Ioi (0 : ℝ)) (dipRate b d k) := by
  rw [isAntifragileReward_iff]
  refine ⟨convex_Ioi 0, fun u₁ hu₁ u₂ hu₂ α₁ α₂ h1 h2 hsum ↦ ?_⟩
  have hα₂ : α₂ = 1 - α₁ := by linarith
  subst hα₂
  have hk₁ : 0 < k + u₁ := add_pos hk hu₁
  have hk₂ : 0 < k + u₂ := add_pos hk hu₂
  have huc : 0 < α₁ * u₁ + (1 - α₁) * u₂ := by
    have hmem : α₁ * u₁ + (1 - α₁) * u₂ ∈ Set.Ioi (0 : ℝ) :=
      (convex_Ioi 0) hu₁ hu₂ h1 h2 hsum
    exact hmem
  have hkc : 0 < k + (α₁ * u₁ + (1 - α₁) * u₂) := add_pos hk huc
  have hdiff := dipRate_combo_sub b d k u₁ u₂ α₁ hk₁.ne' hk₂.ne' hkc.ne'
  have hnum : 0 ≤ (b - d) * k * α₁ * (1 - α₁) * (u₁ - u₂) ^ 2 := by
    have hbd : 0 ≤ b - d := sub_nonneg.mpr hdb
    have hsq : 0 ≤ (u₁ - u₂) ^ 2 := sq_nonneg _
    positivity
  have hden : 0 < (k + (α₁ * u₁ + (1 - α₁) * u₂)) * (k + u₁) * (k + u₂) := by positivity
  have hle : dipRate b d k (α₁ * u₁ + (1 - α₁) * u₂) -
      (α₁ * dipRate b d k u₁ + (1 - α₁) * dipRate b d k u₂) ≤ 0 := by
    rw [hdiff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) hden.le
  change dipRate b d k (α₁ * u₁ + (1 - α₁) * u₂) ≤
    α₁ * dipRate b d k u₁ + (1 - α₁) * dipRate b d k u₂
  linarith

/-- On `U = Set.Ioi 0` with `k > 0`, `u ↦ dipRate b d k u` is concave (`IsAntifragileCost`)
whenever `b ≤ d`. -/
theorem isAntifragileCost_dipRate (b d : ℝ) {k : ℝ} (hk : 0 < k) (hbd : b ≤ d) :
    IsAntifragileCost (Set.Ioi (0 : ℝ)) (dipRate b d k) := by
  rw [isAntifragileCost_iff]
  refine ⟨convex_Ioi 0, fun u₁ hu₁ u₂ hu₂ α₁ α₂ h1 h2 hsum ↦ ?_⟩
  have hα₂ : α₂ = 1 - α₁ := by linarith
  subst hα₂
  have hk₁ : 0 < k + u₁ := add_pos hk hu₁
  have hk₂ : 0 < k + u₂ := add_pos hk hu₂
  have huc : 0 < α₁ * u₁ + (1 - α₁) * u₂ :=
    (convex_Ioi 0) hu₁ hu₂ h1 h2 hsum
  have hkc : 0 < k + (α₁ * u₁ + (1 - α₁) * u₂) := add_pos hk huc
  have hdiff := dipRate_combo_sub b d k u₁ u₂ α₁ hk₁.ne' hk₂.ne' hkc.ne'
  have hnum : 0 ≤ (d - b) * k * α₁ * (1 - α₁) * (u₁ - u₂) ^ 2 := by
    have hdb : 0 ≤ d - b := sub_nonneg.mpr hbd
    have hsq : 0 ≤ (u₁ - u₂) ^ 2 := sq_nonneg _
    positivity
  have hden : 0 < (k + (α₁ * u₁ + (1 - α₁) * u₂)) * (k + u₁) * (k + u₂) := by positivity
  have hge : 0 ≤ dipRate b d k (α₁ * u₁ + (1 - α₁) * u₂) -
      (α₁ * dipRate b d k u₁ + (1 - α₁) * dipRate b d k u₂) := by
    have hrewrite :
        dipRate b d k (α₁ * u₁ + (1 - α₁) * u₂) -
            (α₁ * dipRate b d k u₁ + (1 - α₁) * dipRate b d k u₂) =
          ((d - b) * k * α₁ * (1 - α₁) * (u₁ - u₂) ^ 2) /
            ((k + (α₁ * u₁ + (1 - α₁) * u₂)) * (k + u₁) * (k + u₂)) := by
      rw [hdiff]
      ring
    rw [hrewrite]
    exact div_nonneg hnum hden.le
  change α₁ * dipRate b d k u₁ + (1 - α₁) * dipRate b d k u₂ ≤
    dipRate b d k (α₁ * u₁ + (1 - α₁) * u₂)
  linarith

/-- Strict convexity inequality for `dipRate b d k` when `k > 0`, `d < b`, `u₁ ≠ u₂` in
`Set.Ioi 0`, and `0 < α < 1`. -/
theorem strictConvex_dipRate_of_lt {b d k u₁ u₂ α : ℝ} (hk : 0 < k) (hdb : d < b)
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hne : u₁ ≠ u₂) (hα₀ : 0 < α) (hα₁ : α < 1) :
    dipRate b d k (α * u₁ + (1 - α) * u₂) <
      α * dipRate b d k u₁ + (1 - α) * dipRate b d k u₂ := by
  have hk₁ : 0 < k + u₁ := add_pos hk hu₁
  have hk₂ : 0 < k + u₂ := add_pos hk hu₂
  have huc : 0 < α * u₁ + (1 - α) * u₂ := by positivity
  have hkc : 0 < k + (α * u₁ + (1 - α) * u₂) := add_pos hk huc
  have hdiff := dipRate_combo_sub b d k u₁ u₂ α hk₁.ne' hk₂.ne' hkc.ne'
  have hbd : 0 < b - d := sub_pos.mpr hdb
  have hsq : 0 < (u₁ - u₂) ^ 2 := sq_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hnum : 0 < (b - d) * k * α * (1 - α) * (u₁ - u₂) ^ 2 := by
    have h1a : 0 < 1 - α := sub_pos.mpr hα₁
    positivity
  have hden : 0 < (k + (α * u₁ + (1 - α) * u₂)) * (k + u₁) * (k + u₂) := by positivity
  have hlt0 : dipRate b d k (α * u₁ + (1 - α) * u₂) -
      (α * dipRate b d k u₁ + (1 - α) * dipRate b d k u₂) < 0 := by
    rw [hdiff]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum) hden
  linarith

/-- Joint intended-domain witness on `twoDimMatrix a 1 (-1) 1`: verifies simultaneously on a
concrete non-diagonal `2 × 2` drug transition model (`a = 1, b = 1, d = -1, k = 1`, `u₁ = 1`,
`u₂ = 3`, `α = 1/2`, `c = ![1, 1]`, `x₀ = ![1, 1]`) that the matrices are irreducible Metzler,
`posLinearState` is a positive-orthant `IsParamODESolution`, the output logarithmic rates match the
uniform and sequential Frobenius formulas, `dipRate` is convex with strict midpoint inequality, and
for all sufficiently large `a`, strict eigenvalue convexity and eventual output superiority
`posLinearOutput < seqOutput` hold. -/
theorem twoDim_intended_domain_witness :
    let A := fun u : ℝ ↦ twoDimMatrix 1 1 (-1) 1 u
    let c : Fin 2 → ℝ := ![1, 1]
    let x₀ : Fin 2 → ℝ := ![1, 1]
    let u₁ : ℝ := 1
    let u₂ : ℝ := 3
    let α : ℝ := 1 / 2
    let uMid : ℝ := α * u₁ + (1 - α) * u₂
    (A u₁).IsIrreducibleMetzler ∧
      (A u₂).IsIrreducibleMetzler ∧
      (A uMid).IsIrreducibleMetzler ∧
      IsParamODESolution (fun x u ↦ A u *ᵥ x) {x : Fin 2 → ℝ | ∀ i, 0 < x i} uMid x₀
        (posLinearState A uMid x₀) ∧
      logRate (posLinearOutput A c uMid x₀) = (((A uMid).frobeniusEig : ℝ) : EReal) ∧
      logRate (seqOutput A c u₁ u₂ α x₀) =
        ((α * (A u₁).frobeniusEig + (1 - α) * (A u₂).frobeniusEig : ℝ) : EReal) ∧
      IsAntifragileReward (Set.Ioi (0 : ℝ)) (dipRate 1 (-1) 1) ∧
      dipRate 1 (-1) 1 uMid <
        α * dipRate 1 (-1) 1 u₁ + (1 - α) * dipRate 1 (-1) 1 u₂ ∧
      ∀ᶠ a : ℝ in atTop,
        let Aa := fun u : ℝ ↦ twoDimMatrix a 1 (-1) 1 u
        (Aa uMid).frobeniusEig <
            α * (Aa u₁).frobeniusEig + (1 - α) * (Aa u₂).frobeniusEig ∧
          ∀ᶠ t : ℝ in atTop,
            posLinearOutput Aa c uMid x₀ t < seqOutput Aa c u₁ u₂ α x₀ t := by
  let A := fun u : ℝ ↦ twoDimMatrix 1 1 (-1) 1 u
  let c : Fin 2 → ℝ := ![1, 1]
  let x₀ : Fin 2 → ℝ := ![1, 1]
  let u₁ : ℝ := 1
  let u₂ : ℝ := 3
  let α : ℝ := 1 / 2
  let uMid : ℝ := α * u₁ + (1 - α) * u₂
  have h₁ : (A u₁).IsIrreducibleMetzler :=
    twoDimMatrix_isIrreducibleMetzler one_pos one_pos (by norm_num [u₁]) 1 (-1)
  have h₂ : (A u₂).IsIrreducibleMetzler :=
    twoDimMatrix_isIrreducibleMetzler one_pos one_pos (by norm_num [u₂]) 1 (-1)
  have hm : (A uMid).IsIrreducibleMetzler :=
    twoDimMatrix_isIrreducibleMetzler one_pos one_pos (by norm_num [uMid, α, u₁, u₂]) 1 (-1)
  have hx₀ : ∀ i, 0 < x₀ i := fun i ↦ by fin_cases i <;> norm_num [x₀]
  have hc : ∀ i, 0 < c i := fun i ↦ by fin_cases i <;> norm_num [c]
  have hstrict : dipRate 1 (-1) 1 uMid <
      α * dipRate 1 (-1) 1 u₁ + (1 - α) * dipRate 1 (-1) 1 u₂ :=
    strictConvex_dipRate_of_lt one_pos (by norm_num) (by norm_num [u₁]) (by norm_num [u₂])
      (by norm_num [u₁, u₂]) (by norm_num [α]) (by norm_num [α])
  have hev_a : ∀ᶠ a : ℝ in atTop,
      let Aa := fun u : ℝ ↦ twoDimMatrix a 1 (-1) 1 u
      (Aa uMid).frobeniusEig <
          α * (Aa u₁).frobeniusEig + (1 - α) * (Aa u₂).frobeniusEig ∧
        ∀ᶠ t : ℝ in atTop,
          posLinearOutput Aa c uMid x₀ t < seqOutput Aa c u₁ u₂ α x₀ t := by
    have hm_lim := tendsto_twoDimMatrix_frobeniusEig_dipRate 1 (-1) one_pos
      (by norm_num [uMid, α, u₁, u₂] : 0 < uMid)
    have h₁_lim := tendsto_twoDimMatrix_frobeniusEig_dipRate 1 (-1) one_pos
      (by norm_num [u₁] : 0 < u₁)
    have h₂_lim := tendsto_twoDimMatrix_frobeniusEig_dipRate 1 (-1) one_pos
      (by norm_num [u₂] : 0 < u₂)
    have hdiff_lim :
        Tendsto (fun a : ℝ ↦
            (α * (twoDimMatrix a 1 (-1) 1 u₁).frobeniusEig +
              (1 - α) * (twoDimMatrix a 1 (-1) 1 u₂).frobeniusEig) -
              (twoDimMatrix a 1 (-1) 1 uMid).frobeniusEig)
          atTop
          (𝓝 ((α * dipRate 1 (-1) 1 u₁ + (1 - α) * dipRate 1 (-1) 1 u₂) -
            dipRate 1 (-1) 1 uMid)) :=
      ((tendsto_const_nhds.mul h₁_lim).add (tendsto_const_nhds.mul h₂_lim)).sub hm_lim
    have hgt : ∀ᶠ a : ℝ in atTop,
        0 < (α * (twoDimMatrix a 1 (-1) 1 u₁).frobeniusEig +
          (1 - α) * (twoDimMatrix a 1 (-1) 1 u₂).frobeniusEig) -
          (twoDimMatrix a 1 (-1) 1 uMid).frobeniusEig :=
      hdiff_lim.eventually (lt_mem_nhds (sub_pos.mpr hstrict))
    filter_upwards [hgt, eventually_gt_atTop (0 : ℝ)] with a hga ha
    have hlt_a : (twoDimMatrix a 1 (-1) 1 uMid).frobeniusEig <
        α * (twoDimMatrix a 1 (-1) 1 u₁).frobeniusEig +
          (1 - α) * (twoDimMatrix a 1 (-1) 1 u₂).frobeniusEig := sub_pos.mp hga
    have h₁a : (twoDimMatrix a 1 (-1) 1 u₁).IsIrreducibleMetzler :=
      twoDimMatrix_isIrreducibleMetzler ha one_pos (by norm_num [u₁]) 1 (-1)
    have h₂a : (twoDimMatrix a 1 (-1) 1 u₂).IsIrreducibleMetzler :=
      twoDimMatrix_isIrreducibleMetzler ha one_pos (by norm_num [u₂]) 1 (-1)
    have hma : (twoDimMatrix a 1 (-1) 1 uMid).IsIrreducibleMetzler :=
      twoDimMatrix_isIrreducibleMetzler ha one_pos (by norm_num [uMid, α, u₁, u₂]) 1 (-1)
    exact ⟨hlt_a, eventually_uniform_lt_seqOutput (fun u ↦ twoDimMatrix a 1 (-1) 1 u) c
      uMid u₁ u₂ hma h₁a h₂a (by norm_num [α]) (by norm_num [α]) hx₀ hc hlt_a⟩
  refine ⟨h₁, h₂, hm,
    posLinearState_isParamODESolution hm.isMetzler hx₀,
    (positiveLinear_logRate_eq_frobeniusEig A c uMid hm hx₀ hc).2.2,
    (seqOutput_logRate_eq A c u₁ u₂ h₁ h₂ (by norm_num [α]) (by norm_num [α]) hx₀ hc).2.2,
    isAntifragileReward_dipRate 1 (-1) one_pos (by norm_num),
    hstrict, hev_a⟩

end DrugAntifragilityAndWitnesses

section SectionFourErrata

private def erratumRowSumMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(0 : ℝ), 2], ![1, 0]]

private def erratumZeroGrowthOffDiag : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(0 : ℝ), 2], ![1, 0]]

/-- Row-sum vs column-sum non-reconstruction witness for `fluxMatrix`: putting outgoing column sum
`-∑_{j ≠ i} a_{ji} + b_i` on the diagonal requires column-sum `fluxGrowthRate A` (`eq_fluxMatrix`),
whereas plugging row-sum `b_i = A i i + ∑_{j ≠ i} A i j` back into `fluxMatrix` fails to recover
`erratumRowSumMat = !![0, 2; 1, 0]` (which has strictly positive off-diagonals). -/
theorem erratum_fluxMatrix_rowSum_ne :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, i ≠ j → 0 < A i j) ∧
      fluxMatrix A (fun i ↦ A i i + ∑ j ∈ Finset.univ.erase i, A i j) ≠ A := by
  refine ⟨erratumRowSumMat, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [erratumRowSumMat]
  · intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp only [fluxMatrix_apply_same] at h00
    norm_num [erratumRowSumMat, Finset.sum_erase_eq_sub, Fin.sum_univ_two] at h00

/-- Left- vs right-eigenvector separation for `A₀ = fluxMatrix a 0`: zero column sums imply
`(fluxMatrix a 0)ᵀ *ᵥ 1 = 0` (`zeroGrowthMatrix_transpose_mulVec_ones`), whereas
`fluxMatrix !![0, 2; 1, 0] 0 *ᵥ ![1, 1] ≠ 0` despite strictly positive off-diagonal fluxes. -/
theorem erratum_zeroGrowth_right_eigenvector_ne :
    ∃ a : Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, i ≠ j → 0 < a i j) ∧
      fluxMatrix a 0 *ᵥ (fun _ ↦ 1) ≠ 0 := by
  refine ⟨erratumZeroGrowthOffDiag, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [erratumZeroGrowthOffDiag]
  · intro h0
    have h0' := congrFun h0 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply, mul_one] at h0'
    norm_num [fluxMatrix_def, erratumZeroGrowthOffDiag] at h0'

/-- Eigenvalue branch separation for `twoDimMatrix`: for `a = k = u = 1 > 0` and `b = d = 0`, the
Frobenius eigenvalue `(T + √(T^2 - 4D)) / 2 = 0` differs from `(T - √(T^2 - 4D)) / 2 = -2`. -/
theorem erratum_twoDim_sub_sqrt_ne :
    ∃ a b d k u : ℝ, 0 < a ∧ 0 < k ∧ 0 < u ∧
      (twoDimMatrix a b d k u).frobeniusEig ≠
        (twoDimTrace a b d k u - Real.sqrt (twoDimDisc a b d k u)) / 2 := by
  refine ⟨1, 0, 0, 1, 1, one_pos, one_pos, one_pos, ?_⟩
  rw [twoDimMatrix_frobeniusEig one_pos one_pos one_pos 0 0]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [twoDimTrace_def, twoDimDisc_def, twoDimDet_def, h4]

end SectionFourErrata

end Papers.arxiv_2410_17953
