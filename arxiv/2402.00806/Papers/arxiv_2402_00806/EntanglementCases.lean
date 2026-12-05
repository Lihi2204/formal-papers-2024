module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. N. Makarov, K. A. Makarova, "Linearly
   coupled quantum harmonic oscillators and their quantum entanglement", arXiv:2402.00806 (v1),
   https://arxiv.org/abs/2402.00806. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Papers.arxiv_2402_00806.JacobiSU2
public import TauCeti.Analysis.Matrix.Entropy

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bipartite Entanglement Bridge, Symmetries, and Exact Special Cases

Connects `schmidtMode` of the coupled harmonic oscillator state to canonical bipartite entropy,
purity, and quantum mutual information in `TauCeti` and `PaperLib`, proves symmetries,
boundary values, and universal dimension bounds, and establishes exact closed forms and global
maxima for the `(1, 1)`, `(0, 2)`, `(2, 0)`, and `(2, 2)` Fock states under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2402_00806
open Finset
open scoped ComplexOrder

/-! ### Bipartite Density Matrix and Canonical Entropy/Purity Bridge -/

/-- Bipartite Fock-basis state vector `∑_{n+m = s₁+s₂} c_{n,m} |n⟩|m⟩` in `ℂ^{N × N}` with
`N = s₁ + s₂ + 1`. -/
def bipartiteOscState (s₁ s₂ : ℕ) (R φ : ℝ) :
    Fin (s₁ + s₂ + 1) × Fin (s₁ + s₂ + 1) → ℂ :=
  fun p ↦ if p.1.1 + p.2.1 = s₁ + s₂ then transitionCoeff s₁ s₂ p.1.1 p.2.1 R φ else 0

/-- Definitional expansion of `bipartiteOscState`. -/
theorem bipartiteOscState_def :
    bipartiteOscState = fun s₁ s₂ R φ (p : Fin (s₁ + s₂ + 1) × Fin (s₁ + s₂ + 1)) ↦
      if p.1.1 + p.2.1 = s₁ + s₂ then transitionCoeff s₁ s₂ p.1.1 p.2.1 R φ else 0 := by rfl

/-- Entrywise evaluation of `bipartiteOscState`. -/
@[simp]
theorem bipartiteOscState_apply (s₁ s₂ : ℕ) (R φ : ℝ)
    (p : Fin (s₁ + s₂ + 1) × Fin (s₁ + s₂ + 1)) :
    bipartiteOscState s₁ s₂ R φ p =
      if p.1.1 + p.2.1 = s₁ + s₂ then transitionCoeff s₁ s₂ p.1.1 p.2.1 R φ else 0 := by rfl

private lemma sum_bipartite_right {s₁ s₂ : ℕ} {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (φ : ℝ)
    (i₁ i₂ : Fin (s₁ + s₂ + 1)) :
    ∑ k : Fin (s₁ + s₂ + 1), bipartiteOscState s₁ s₂ R φ (i₁, k) *
      star (bipartiteOscState s₁ s₂ R φ (i₂, k)) =
      if i₁ = i₂ then (schmidtMode s₁ s₂ i₁.1 R : ℂ) else 0 := by
  by_cases hi : i₁ = i₂
  · subst hi; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    let k₀ : Fin (s₁ + s₂ + 1) := ⟨s₁ + s₂ - i₁.1, by omega⟩
    rw [sum_eq_single k₀ (fun k _ hk ↦ by
          simp [show i₁.1 + k.1 ≠ s₁ + s₂ from fun h ↦ hk (Fin.ext (by dsimp [k₀]; omega))])
        (fun hm ↦ absurd (mem_univ k₀) hm),
      bipartiteOscState_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd (show i₁.1 + k₀.1 = s₁ + s₂ by dsimp [k₀]; omega) h,
      show k₀.1 = s₁ + s₂ - i₁.1 from rfl, Complex.star_def, Complex.mul_conj',
      ← Complex.ofReal_pow,
      normSq_transitionCoeff_eq_schmidtMode s₁ s₂ (Nat.lt_succ_iff.mp i₁.isLt) hR0 hR1 φ]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]; exact sum_eq_zero fun k _ ↦ by
      simp only [bipartiteOscState_apply]; split_ifs
      · exact absurd (Fin.ext (by omega)) hi
      all_goals simp

/-- The bipartite oscillator state `bipartiteOscState` has unit `ℓ²` norm for `R ∈ (0, 1)`. -/
theorem sum_norm_sq_bipartiteOscState (s₁ s₂ : ℕ) {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (φ : ℝ) :
    ∑ p : Fin (s₁ + s₂ + 1) × Fin (s₁ + s₂ + 1), ‖bipartiteOscState s₁ s₂ R φ p‖ ^ 2 = 1 := by
  rw [Fintype.sum_prod_type]
  have hinner (i : Fin (s₁ + s₂ + 1)) :
      ∑ j : Fin (s₁ + s₂ + 1), ‖bipartiteOscState s₁ s₂ R φ (i, j)‖ ^ 2 =
        schmidtMode s₁ s₂ i.1 R := by
    have h := congrArg Complex.re (sum_bipartite_right hR0 hR1 φ i i)
    rw [ite_eq_left_iff.mpr fun h' ↦ absurd rfl h', Complex.ofReal_re, Complex.re_sum] at h
    simp_rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re] at h
    exact h
  simp_rw [hinner, Fin.sum_univ_eq_sum_range (fun k ↦ schmidtMode s₁ s₂ k R)]
  exact sum_schmidtMode_eq_one s₁ s₂ hR0.le hR1.le

/-- The rank-one outer product of `bipartiteOscState` is a density matrix for `R ∈ (0, 1)`. -/
theorem isDensityMatrix_pureVecDensity_bipartiteOscState (s₁ s₂ : ℕ) {R : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) (φ : ℝ) :
    (Matrix.pureVecDensity (bipartiteOscState s₁ s₂ R φ)).IsDensityMatrix :=
  Matrix.isDensityMatrix_pureVecDensity (sum_norm_sq_bipartiteOscState s₁ s₂ hR0 hR1 φ)

/-- Tracing out the second oscillator gives diagonal `schmidtMode s₁ s₂ i R`. -/
theorem partialTraceRight_pureVecDensity_bipartiteOscState (s₁ s₂ : ℕ) {R : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) (φ : ℝ) :
    (Matrix.pureVecDensity (bipartiteOscState s₁ s₂ R φ)).partialTraceRight =
      Matrix.diagonal (fun i : Fin (s₁ + s₂ + 1) ↦ (schmidtMode s₁ s₂ i.1 R : ℂ)) := by
  ext i₁ i₂; rw [Matrix.partialTraceRight_apply, Matrix.diagonal_apply]
  simp_rw [Matrix.pureVecDensity_apply]; exact sum_bipartite_right hR0 hR1 φ i₁ i₂

/-- Tracing out the first oscillator yields the diagonal matrix with reversed Schmidt modes. -/
theorem partialTraceLeft_pureVecDensity_bipartiteOscState (s₁ s₂ : ℕ) {R : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) (φ : ℝ) :
    (Matrix.pureVecDensity (bipartiteOscState s₁ s₂ R φ)).partialTraceLeft =
      Matrix.diagonal (fun j : Fin (s₁ + s₂ + 1) ↦
        (schmidtMode s₁ s₂ (s₁ + s₂ - j.1) R : ℂ)) := by
  ext j₁ j₂; rw [Matrix.partialTraceLeft_apply]
  by_cases hj : j₁ = j₂
  · subst hj; let k₀ : Fin (s₁ + s₂ + 1) := ⟨s₁ + s₂ - j₁.1, by omega⟩
    rw [Matrix.diagonal_apply_eq, sum_eq_single k₀ (fun k _ hk ↦ by
          simp [Matrix.pureVecDensity_apply,
            show k.1 + j₁.1 ≠ s₁ + s₂ from fun h ↦ hk (Fin.ext (by dsimp [k₀]; omega))])
        (fun hm ↦ absurd (mem_univ k₀) hm),
      Matrix.pureVecDensity_apply, bipartiteOscState_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd (show k₀.1 + j₁.1 = s₁ + s₂ by dsimp [k₀]; omega) h]
    conv_lhs => rw [show j₁.1 = s₁ + s₂ - k₀.1 by dsimp [k₀]; omega,
      show k₀.1 = s₁ + s₂ - j₁.1 from rfl]
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      normSq_transitionCoeff_eq_schmidtMode s₁ s₂ (Nat.sub_le _ _) hR0 hR1 φ]
  · rw [Matrix.diagonal_apply_ne _ hj]; exact sum_eq_zero fun k _ ↦ by
      simp only [Matrix.pureVecDensity_apply, bipartiteOscState_apply]; split_ifs
      · exact absurd (Fin.ext (by omega)) hj
      all_goals simp

private lemma vonNeumannEntropy_diagonal_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) :
    (Matrix.diagonal (fun i ↦ (p i : ℂ))).vonNeumannEntropy = ∑ i, Real.negMulLog (p i) := by
  have hH : (Matrix.diagonal (fun i ↦ (p i : ℂ))).IsHermitian :=
    Matrix.isHermitian_diagonal_iff.mpr fun i ↦ by simp [IsSelfAdjoint]
  have heig : univ.val.map hH.eigenvalues = univ.val.map p :=
    Multiset.map_injective (RCLike.ofReal_injective (K := ℂ)) (by
      have hr : Multiset.map (RCLike.ofReal ∘ hH.eigenvalues) univ.val =
          Multiset.map (fun i ↦ (p i : ℂ)) univ.val := by
        rw [← hH.roots_charpoly_eq_eigenvalues, Matrix.charpoly_diagonal,
          Polynomial.roots_prod _ _ (prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
        simp_rw [Polynomial.roots_X_sub_C]
        exact Multiset.bind_singleton univ.val fun i ↦ (p i : ℂ)
      simpa [Multiset.map_map] using hr)
  have hsum := congrArg (fun s : Multiset ℝ ↦ (s.map Real.negMulLog).sum) heig
  simp only [Multiset.map_map, Function.comp_def] at hsum
  rw [hH.vonNeumannEntropy_eq_sum_negMulLog, sum_eq_multiset_sum, sum_eq_multiset_sum]; exact hsum

private lemma purity_diagonal_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    (Matrix.diagonal (fun i ↦ (p i : ℂ))).purity = ∑ i, p i ^ 2 := by
  rw [Matrix.purity_def, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp_rw [← sq, ← Complex.ofReal_pow, ← Complex.ofReal_sum]; exact Complex.ofReal_re _

/-- The matrix von Neumann entropy of the right reduced state equals `vonNeumannEntropyOsc`. -/
theorem vonNeumannEntropyOsc_eq_matrix_vonNeumannEntropy (s₁ s₂ : ℕ) {R : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) (φ : ℝ) :
    (Matrix.pureVecDensity (bipartiteOscState s₁ s₂ R φ)).partialTraceRight.vonNeumannEntropy =
      vonNeumannEntropyOsc s₁ s₂ R := by
  rw [partialTraceRight_pureVecDensity_bipartiteOscState s₁ s₂ hR0 hR1 φ,
    vonNeumannEntropy_diagonal_ofReal,
    Fin.sum_univ_eq_sum_range (fun k ↦ Real.negMulLog (schmidtMode s₁ s₂ k R)),
    vonNeumannEntropyOsc_apply]

/-- Matrix von Neumann entropy of the left reduced state equals `vonNeumannEntropyOsc`. -/
theorem vonNeumannEntropyOsc_eq_matrix_vonNeumannEntropy_left (s₁ s₂ : ℕ) {R : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) (φ : ℝ) :
    (Matrix.pureVecDensity (bipartiteOscState s₁ s₂ R φ)).partialTraceLeft.vonNeumannEntropy =
      vonNeumannEntropyOsc s₁ s₂ R := by
  rw [← Matrix.vonNeumannEntropy_partialTraceRight_pureVecDensity]
  exact vonNeumannEntropyOsc_eq_matrix_vonNeumannEntropy s₁ s₂ hR0 hR1 φ

/-- The inverse purity of the reduced density matrix equals `schmidtParam`. -/
theorem schmidtParam_eq_inv_matrix_purity (s₁ s₂ : ℕ) {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (φ : ℝ) :
    (Matrix.pureVecDensity (bipartiteOscState s₁ s₂ R φ)).partialTraceRight.purity⁻¹ =
      schmidtParam s₁ s₂ R := by
  rw [partialTraceRight_pureVecDensity_bipartiteOscState s₁ s₂ hR0 hR1 φ, purity_diagonal_ofReal,
    Fin.sum_univ_eq_sum_range (fun k ↦ schmidtMode s₁ s₂ k R ^ 2), schmidtParam_apply]

/-- Bipartite quantum mutual information of the pure oscillator state is `2 * S_N`. -/
theorem quantumMutualInfo_pureVecDensity_bipartiteOscState (s₁ s₂ : ℕ) {R : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) (φ : ℝ) :
    (Matrix.pureVecDensity (bipartiteOscState s₁ s₂ R φ)).quantumMutualInfo =
      2 * vonNeumannEntropyOsc s₁ s₂ R := by
  rw [Matrix.quantumMutualInfo_pureVecDensity (sum_norm_sq_bipartiteOscState s₁ s₂ hR0 hR1 φ),
    vonNeumannEntropyOsc_eq_matrix_vonNeumannEntropy s₁ s₂ hR0 hR1 φ]

/-! ### Symmetries, Boundary Values, and Universal Bounds -/

private lemma sum_comp_schmidtMode_reflect {s₁ s₂ : ℕ} (R : ℝ) (f : ℝ → ℝ) {g : ℕ → ℝ}
    (hg : ∀ n ≤ s₁ + s₂, g n = schmidtMode s₁ s₂ (s₁ + s₂ - n) R) :
    ∑ n ∈ range (s₁ + s₂ + 1), f (g n) =
      ∑ n ∈ range (s₁ + s₂ + 1), f (schmidtMode s₁ s₂ n R) := by
  rw [sum_congr rfl fun n hn ↦ by
    rw [hg n (Nat.lt_succ_iff.mp (mem_range.mp hn)),
      show s₁ + s₂ - n = s₁ + s₂ + 1 - 1 - n by omega]]
  exact sum_range_reflect (fun n ↦ f (schmidtMode s₁ s₂ n R)) (s₁ + s₂ + 1)

/-- Reflection symmetry of von Neumann entropy: `S_N(s₁, s₂; 1 - R) = S_N(s₁, s₂; R)`. -/
theorem vonNeumannEntropyOsc_one_sub (s₁ s₂ : ℕ) (R : ℝ) :
    vonNeumannEntropyOsc s₁ s₂ (1 - R) = vonNeumannEntropyOsc s₁ s₂ R := by
  rw [vonNeumannEntropyOsc_apply, vonNeumannEntropyOsc_apply,
    sum_comp_schmidtMode_reflect R Real.negMulLog fun _ hn ↦ schmidtMode_one_sub s₁ s₂ hn R]

/-- Reflection symmetry of the Schmidt parameter: `K(s₁, s₂; 1 - R) = K(s₁, s₂; R)`. -/
theorem schmidtParam_one_sub (s₁ s₂ : ℕ) (R : ℝ) :
    schmidtParam s₁ s₂ (1 - R) = schmidtParam s₁ s₂ R := by
  rw [schmidtParam_apply, schmidtParam_apply,
    sum_comp_schmidtMode_reflect R (· ^ 2) fun _ hn ↦ schmidtMode_one_sub s₁ s₂ hn R]

/-- Symmetry of von Neumann entropy under `R = 1 / 2 ± ΔR`. -/
theorem vonNeumannEntropyOsc_half_add_sub (s₁ s₂ : ℕ) (ΔR : ℝ) :
    vonNeumannEntropyOsc s₁ s₂ (1 / 2 + ΔR) = vonNeumannEntropyOsc s₁ s₂ (1 / 2 - ΔR) := by
  rw [show (1 / 2 + ΔR : ℝ) = 1 - (1 / 2 - ΔR) by ring, vonNeumannEntropyOsc_one_sub]

/-- Symmetry of the Schmidt parameter under `R = 1 / 2 ± ΔR`. -/
theorem schmidtParam_half_add_sub (s₁ s₂ : ℕ) (ΔR : ℝ) :
    schmidtParam s₁ s₂ (1 / 2 + ΔR) = schmidtParam s₁ s₂ (1 / 2 - ΔR) := by
  rw [show (1 / 2 + ΔR : ℝ) = 1 - (1 / 2 - ΔR) by ring, schmidtParam_one_sub]

/-- Symmetry of von Neumann entropy under swapping initial oscillator quantum numbers. -/
theorem vonNeumannEntropyOsc_swap (s₁ s₂ : ℕ) (R : ℝ) :
    vonNeumannEntropyOsc s₂ s₁ R = vonNeumannEntropyOsc s₁ s₂ R := by
  rw [vonNeumannEntropyOsc_apply, vonNeumannEntropyOsc_apply, add_comm s₂ s₁,
    sum_comp_schmidtMode_reflect R Real.negMulLog fun _ hn ↦ schmidtMode_swap s₁ s₂ hn R]

/-- Symmetry of the Schmidt parameter under swapping initial oscillator quantum numbers. -/
theorem schmidtParam_swap (s₁ s₂ : ℕ) (R : ℝ) :
    schmidtParam s₂ s₁ R = schmidtParam s₁ s₂ R := by
  rw [schmidtParam_apply, schmidtParam_apply, add_comm s₂ s₁,
    sum_comp_schmidtMode_reflect R (· ^ 2) fun _ hn ↦ schmidtMode_swap s₁ s₂ hn R]

/-- Boundary value of von Neumann entropy at `R = 0`. -/
theorem vonNeumannEntropyOsc_zero (s₁ s₂ : ℕ) : vonNeumannEntropyOsc s₁ s₂ 0 = 0 := by
  rw [vonNeumannEntropyOsc_apply]; exact sum_eq_zero fun n _ ↦ by
    rw [schmidtMode_zero]; split_ifs <;> simp

/-- Boundary value of von Neumann entropy at `R = 1`. -/
theorem vonNeumannEntropyOsc_one (s₁ s₂ : ℕ) : vonNeumannEntropyOsc s₁ s₂ 1 = 0 := by
  rw [← sub_zero (1 : ℝ), vonNeumannEntropyOsc_one_sub, vonNeumannEntropyOsc_zero]

/-- Boundary value of the Schmidt parameter at `R = 0`. -/
theorem schmidtParam_zero (s₁ s₂ : ℕ) : schmidtParam s₁ s₂ 0 = 1 := by
  rw [schmidtParam_apply, sum_eq_single s₁ (fun n _ hn ↦ by
        rw [schmidtMode_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hn, sq, mul_zero])
      (fun hm ↦ absurd (mem_range.mpr (by omega)) hm),
    schmidtMode_zero, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; norm_num

/-- Boundary value of the Schmidt parameter at `R = 1`. -/
theorem schmidtParam_one (s₁ s₂ : ℕ) : schmidtParam s₁ s₂ 1 = 1 := by
  simpa only [sub_zero] using (schmidtParam_one_sub s₁ s₂ 0).trans (schmidtParam_zero s₁ s₂)

/-- Von Neumann entropy is nonnegative for every `R ∈ [0, 1]`. -/
theorem vonNeumannEntropyOsc_nonneg (s₁ s₂ : ℕ) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    0 ≤ vonNeumannEntropyOsc s₁ s₂ R := by
  rw [vonNeumannEntropyOsc_apply]
  exact sum_nonneg fun n hn ↦ Real.negMulLog_nonneg (schmidtMode_nonneg s₁ s₂ n R)
    ((single_le_sum (fun k _ ↦ schmidtMode_nonneg s₁ s₂ k R) hn).trans
      (sum_schmidtMode_eq_one s₁ s₂ hR0 hR1).le)

/-- Universal upper bound `S_N(s₁, s₂; R) ≤ ln(s₁ + s₂ + 1)` for every `R ∈ [0, 1]`. -/
theorem vonNeumannEntropyOsc_le_log (s₁ s₂ : ℕ) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    vonNeumannEntropyOsc s₁ s₂ R ≤ Real.log (s₁ + s₂ + 1) := by
  let N := s₁ + s₂ + 1
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun i ↦ (schmidtMode s₁ s₂ i.1 R : ℂ)
  have hD_psd : D.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦
    RCLike.ofReal_nonneg.mpr (schmidtMode_nonneg s₁ s₂ i.1 R)
  have hle := (Matrix.isDensityMatrix_iff.mpr ⟨hD_psd, by
    rw [Matrix.trace_diagonal, ← Complex.ofReal_sum,
      Fin.sum_univ_eq_sum_range (fun k ↦ schmidtMode s₁ s₂ k R) N,
      sum_schmidtMode_eq_one s₁ s₂ hR0 hR1, Complex.ofReal_one]⟩).vonNeumannEntropy_le_log_card
  rw [Fintype.card_fin, vonNeumannEntropy_diagonal_ofReal,
    Fin.sum_univ_eq_sum_range (fun k ↦ Real.negMulLog (schmidtMode s₁ s₂ k R)) N,
    ← vonNeumannEntropyOsc_apply] at hle
  simpa [N] using hle

private lemma inv_card_le_sum_sq_schmidtMode (s₁ s₂ : ℕ) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    ((s₁ + s₂ + 1 : ℕ) : ℝ)⁻¹ ≤ ∑ n ∈ range (s₁ + s₂ + 1), schmidtMode s₁ s₂ n R ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range (s₁ + s₂ + 1)) (fun _ ↦ (1 : ℝ))
    (fun n ↦ schmidtMode s₁ s₂ n R)
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one,
    sum_schmidtMode_eq_one s₁ s₂ hR0 hR1] at hcs
  rw [inv_eq_one_div, div_le_iff₀' (Nat.cast_pos.mpr (Nat.succ_pos _))]; linarith

/-- The Schmidt parameter satisfies `1 ≤ K(s₁, s₂; R)` for every `R ∈ [0, 1]`. -/
theorem one_le_schmidtParam (s₁ s₂ : ℕ) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    1 ≤ schmidtParam s₁ s₂ R := by
  have hsum1 := sum_schmidtMode_eq_one s₁ s₂ hR0 hR1
  rw [schmidtParam_apply]
  refine (one_le_inv₀ (lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos _)))
    (inv_card_le_sum_sq_schmidtMode s₁ s₂ hR0 hR1))).mpr
    ((sum_le_sum fun n hn ↦ ?_).trans_eq hsum1)
  nlinarith [schmidtMode_nonneg s₁ s₂ n R,
    hsum1 ▸ single_le_sum (fun k _ ↦ schmidtMode_nonneg s₁ s₂ k R) hn]

/-- Universal upper bound `K(s₁, s₂; R) ≤ s₁ + s₂ + 1` for every `R ∈ [0, 1]`. -/
theorem schmidtParam_le (s₁ s₂ : ℕ) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    schmidtParam s₁ s₂ R ≤ s₁ + s₂ + 1 := by
  rw [schmidtParam_apply]
  simpa [Nat.cast_add, Nat.cast_one] using inv_anti₀
    (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos (s₁ + s₂))))
    (inv_card_le_sum_sq_schmidtMode s₁ s₂ hR0 hR1)

/-! ### Exact Special Case `(s₁, s₂) = (1, 1)` -/

/-- Exact `negMulLog` representation of `S_N(|1⟩, |1⟩)` for `R ∈ [0, 1]`. -/
theorem vonNeumannEntropyOsc_one_one {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    vonNeumannEntropyOsc 1 1 R =
      Real.negMulLog ((1 - 2 * R) ^ 2) + 2 * Real.negMulLog (2 * R * (1 - R)) := by
  obtain ⟨h0, h1, h2⟩ := schmidtMode_one_one hR0 hR1
  rw [vonNeumannEntropyOsc_apply, show 1 + 1 + 1 = 3 by rfl, sum_range_succ, sum_range_succ,
    sum_range_one, h0, h1, h2]; ring

/-- Literal logarithmic representation of `S_N(|1⟩, |1⟩)` for `R ∈ (0, 1) \ {1 / 2}`. -/
theorem vonNeumannEntropyOsc_one_one_log {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (_hRh : R ≠ 1 / 2) :
    vonNeumannEntropyOsc 1 1 R =
      -(1 - 2 * R) ^ 2 * Real.log ((1 - 2 * R) ^ 2) -
        4 * R * (1 - R) * Real.log (2 * R * (1 - R)) := by
  rw [vonNeumannEntropyOsc_one_one hR0.le hR1.le, Real.negMulLog_def]; ring

/-- Exact closed-form expression for `K(|1⟩, |1⟩)` for `R ∈ [0, 1]`. -/
theorem schmidtParam_one_one {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    schmidtParam 1 1 R = (1 - 8 * R * (1 - R) * (1 - 3 * R * (1 - R)))⁻¹ := by
  obtain ⟨h0, h1, h2⟩ := schmidtMode_one_one hR0 hR1
  rw [schmidtParam_apply, show 1 + 1 + 1 = 3 by rfl, sum_range_succ, sum_range_succ,
    sum_range_one, h0, h1, h2]; congr 1; ring

/-- Exact midpoint value `S_N(|1⟩, |1⟩; 1 / 2) = ln 2`. -/
theorem vonNeumannEntropyOsc_one_one_half : vonNeumannEntropyOsc 1 1 (1 / 2) = Real.log 2 := by
  rw [vonNeumannEntropyOsc_one_one (by norm_num) (by norm_num)]
  norm_num [Real.negMulLog_def]; rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]; ring

/-- Exact midpoint value `K(|1⟩, |1⟩; 1 / 2) = 2`. -/
theorem schmidtParam_one_one_half : schmidtParam 1 1 (1 / 2) = 2 := by
  rw [schmidtParam_one_one (by norm_num) (by norm_num)]; norm_num

/-- Sharp global upper bound `S_N(|1⟩, |1⟩; R) ≤ ln 3` for `R ∈ [0, 1]`. -/
theorem vonNeumannEntropyOsc_one_one_le {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    vonNeumannEntropyOsc 1 1 R ≤ Real.log 3 :=
  (vonNeumannEntropyOsc_le_log 1 1 hR0 hR1).trans_eq (congrArg Real.log (by norm_num))

/-- Sharp global upper bound `K(|1⟩, |1⟩; R) ≤ 3` for `R ∈ [0, 1]`. -/
theorem schmidtParam_one_one_le {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    schmidtParam 1 1 R ≤ 3 :=
  (schmidtParam_le 1 1 hR0 hR1).trans_eq (by norm_num)

/-- `S_N(|1⟩, |1⟩)` and `K(|1⟩, |1⟩)` attain `ln 3` and `3` at `R = 1 / 2 * (1 ± 1 / √3)`. -/
theorem one_one_max_points {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    let R := 1 / 2 * (1 + σ / Real.sqrt 3)
    0 < R ∧ R < 1 ∧ vonNeumannEntropyOsc 1 1 R = Real.log 3 ∧ schmidtParam 1 1 R = 3 := by
  intro R
  have hdiv : (σ / Real.sqrt 3) ^ 2 = 1 / 3 := by
    rw [div_pow, show σ ^ 2 = 1 by rcases hσ with rfl | rfl <;> norm_num,
      Real.sq_sqrt (by norm_num)]
  have hlt := abs_lt.mp
    ((sq_lt_sq.mp (by rw [hdiv]; norm_num : (σ / Real.sqrt 3) ^ 2 < 1 ^ 2)).trans_eq abs_one)
  have hR0 : 0 < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hu : R * (1 - R) = 1 / 6 := by
    rw [show R * (1 - R) = 1 / 4 * (1 - (σ / Real.sqrt 3) ^ 2) by dsimp [R]; ring, hdiv]; norm_num
  refine ⟨hR0, hR1, ?_, ?_⟩
  · rw [vonNeumannEntropyOsc_one_one hR0.le hR1.le,
      show (1 - 2 * R) ^ 2 = (σ / Real.sqrt 3) ^ 2 by dsimp [R]; ring, hdiv,
      show 2 * R * (1 - R) = 2 * (R * (1 - R)) by ring, hu,
      show (2 : ℝ) * (1 / 6) = 1 / 3 by norm_num, Real.negMulLog_def]
    dsimp only; rw [show (1 / 3 : ℝ) = 3⁻¹ by norm_num, Real.log_inv]; ring
  · rw [schmidtParam_one_one hR0.le hR1.le,
      show 8 * R * (1 - R) * (1 - 3 * R * (1 - R)) =
        8 * (R * (1 - R)) * (1 - 3 * (R * (1 - R))) by ring, hu]; norm_num

/-! ### Exact Special Cases `(s₁, s₂) = (0, 2)` and `(2, 0)` -/

/-- Exact `negMulLog` representation of `S_N(|0⟩, |2⟩)` for `R ∈ [0, 1]`. -/
theorem vonNeumannEntropyOsc_zero_two {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    vonNeumannEntropyOsc 0 2 R =
      Real.negMulLog ((1 - R) ^ 2) + Real.negMulLog (2 * R * (1 - R)) +
        Real.negMulLog (R ^ 2) := by
  obtain ⟨h0, h1, h2⟩ := schmidtMode_zero_two hR0 hR1
  rw [vonNeumannEntropyOsc_apply, show 0 + 2 + 1 = 3 by rfl, sum_range_succ, sum_range_succ,
    sum_range_one, h0, h1, h2]

/-- Exact `negMulLog` representation of `S_N(|2⟩, |0⟩)` for `R ∈ [0, 1]`. -/
theorem vonNeumannEntropyOsc_two_zero {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    vonNeumannEntropyOsc 2 0 R =
      Real.negMulLog ((1 - R) ^ 2) + Real.negMulLog (2 * R * (1 - R)) +
        Real.negMulLog (R ^ 2) := by
  rw [vonNeumannEntropyOsc_swap, vonNeumannEntropyOsc_zero_two hR0 hR1]

/-- Literal logarithmic representation of `S_N(|0⟩, |2⟩)` for `R ∈ (0, 1)`. -/
theorem vonNeumannEntropyOsc_zero_two_log {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    vonNeumannEntropyOsc 0 2 R =
      2 * (-1 + R) * (R * Real.log 2 + Real.log (1 - R)) - 2 * R * Real.log R := by
  rw [vonNeumannEntropyOsc_zero_two hR0.le hR1.le, Real.negMulLog_def]
  simp only [Real.log_pow, Nat.cast_ofNat]
  rw [Real.log_mul (by positivity) (sub_pos.mpr hR1).ne', Real.log_mul two_ne_zero hR0.ne']; ring

/-- Literal logarithmic representation of `S_N(|2⟩, |0⟩)` for `R ∈ (0, 1)`. -/
theorem vonNeumannEntropyOsc_two_zero_log {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    vonNeumannEntropyOsc 2 0 R =
      2 * (-1 + R) * (R * Real.log 2 + Real.log (1 - R)) - 2 * R * Real.log R := by
  rw [vonNeumannEntropyOsc_swap, vonNeumannEntropyOsc_zero_two_log hR0 hR1]

/-- Exact closed-form expression for `K(|0⟩, |2⟩)` for `R ∈ [0, 1]`. -/
theorem schmidtParam_zero_two {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    schmidtParam 0 2 R = (1 - 2 * R * (1 - R) * (2 - 3 * R * (1 - R)))⁻¹ := by
  obtain ⟨h0, h1, h2⟩ := schmidtMode_zero_two hR0 hR1
  rw [schmidtParam_apply, show 0 + 2 + 1 = 3 by rfl, sum_range_succ, sum_range_succ,
    sum_range_one, h0, h1, h2]; congr 1; ring

/-- Exact closed-form expression for `K(|2⟩, |0⟩)` for `R ∈ [0, 1]`. -/
theorem schmidtParam_two_zero {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    schmidtParam 2 0 R = (1 - 2 * R * (1 - R) * (2 - 3 * R * (1 - R)))⁻¹ := by
  rw [schmidtParam_swap, schmidtParam_zero_two hR0 hR1]

private def ent02Aux (R : ℝ) : ℝ :=
  Real.negMulLog ((1 - R) ^ 2) + Real.negMulLog (2 * R * (1 - R)) + Real.negMulLog (R ^ 2)

private lemma ent02Aux_continuous : Continuous ent02Aux :=
  ((Real.continuous_negMulLog.comp (by fun_prop)).add
    (Real.continuous_negMulLog.comp (by fun_prop))).add
    (Real.continuous_negMulLog.comp (by fun_prop))

private lemma hasDerivAt_ent02Aux {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    HasDerivAt ent02Aux
      (2 * (2 * R - 1) * Real.log 2 + 2 * Real.log (1 - R) - 2 * Real.log R) R := by
  have h1R : 1 - R ≠ 0 := (sub_pos.mpr hR1).ne'
  have hd := (((((hasDerivAt_const R (-1)).fun_add (hasDerivAt_id' R)).const_mul 2).fun_mul
    (((hasDerivAt_id' R).mul_const (Real.log 2)).fun_add
      (((hasDerivAt_const R 1).fun_sub (hasDerivAt_id' R)).log h1R))).fun_sub
    (((hasDerivAt_id' R).const_mul 2).fun_mul ((hasDerivAt_id' R).log hR0.ne')))
  refine (by convert hd using 1; field_simp [hR0.ne', h1R]; ring :
    HasDerivAt (fun t ↦ 2 * (-1 + t) * (t * Real.log 2 + Real.log (1 - t)) -
      2 * t * Real.log t) _ R).congr_of_eventuallyEq
    (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ⟨hR0, hR1⟩) fun t ht ↦
      (vonNeumannEntropyOsc_zero_two ht.1.le ht.2.le).symm.trans
        (vonNeumannEntropyOsc_zero_two_log ht.1 ht.2))

private lemma strictAntiOn_deriv_ent02Aux : StrictAntiOn (deriv ent02Aux) (Set.Ioo 0 1) := by
  let g' : ℝ → ℝ := fun R ↦
    2 * (2 * R - 1) * Real.log 2 + 2 * Real.log (1 - R) - 2 * Real.log R
  refine (strictAntiOn_of_deriv_neg (convex_Ioo 0 1) ?_ ?_).congr
    fun R hR ↦ (hasDerivAt_ent02Aux hR.1 hR.2).deriv.symm
  · exact ContinuousOn.sub (ContinuousOn.add (by fun_prop) (ContinuousOn.const_mul
      (ContinuousOn.log (by fun_prop) fun x (hx : x ∈ Set.Ioo 0 1) ↦ (sub_pos.mpr hx.2).ne') 2))
      (ContinuousOn.const_mul (ContinuousOn.log (by fun_prop)
        fun x (hx : x ∈ Set.Ioo 0 1) ↦ hx.1.ne') 2)
  · intro x hx; rw [interior_Ioo] at hx
    have hx0 : 0 < x := hx.1; have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hd : HasDerivAt g' (4 * Real.log 2 - 2 / (1 - x) - 2 / x) x := by
      convert (((((hasDerivAt_id' x).const_mul 2).sub_const 1).const_mul 2).mul_const
        (Real.log 2) |>.fun_add ((((hasDerivAt_const x 1).fun_sub
        (hasDerivAt_id' x)).log h1x.ne').const_mul 2)).fun_sub
        (((hasDerivAt_id' x).log hx0.ne').const_mul 2) using 1; ring
    rw [hd.deriv, sub_sub, show 2 / (1 - x) + 2 / x = 2 / (x * (1 - x)) by
      field_simp [hx0.ne', h1x.ne']; ring]
    linarith [Real.log_two_lt_d9, (le_div_iff₀ (mul_pos hx0 h1x)).mpr
      (by nlinarith [sq_nonneg (x - 1 / 2)] : 8 * (x * (1 - x)) ≤ 2)]

/-- Strict concavity of `R ↦ S_N(|0⟩, |2⟩; R)` on `[0, 1]`. -/
theorem strictConcaveOn_vonNeumannEntropyOsc_zero_two :
    StrictConcaveOn ℝ (Set.Icc 0 1) (vonNeumannEntropyOsc 0 2) :=
  (StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 1) ent02Aux_continuous.continuousOn
    (by rw [interior_Icc]; exact strictAntiOn_deriv_ent02Aux)).congr
    fun R hR ↦ (vonNeumannEntropyOsc_zero_two hR.1 hR.2).symm

/-- Exact peak value `S_N(|0⟩, |2⟩; 1 / 2) = (3 / 2) ln 2`. -/
theorem vonNeumannEntropyOsc_zero_two_half :
    vonNeumannEntropyOsc 0 2 (1 / 2) = 3 / 2 * Real.log 2 := by
  rw [vonNeumannEntropyOsc_zero_two_log (by norm_num) (by norm_num),
    show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
  ring

/-- Global bound `S_N(|0⟩, |2⟩; R) ≤ (3 / 2) ln 2` on `[0, 1]`, attained at `R = 1 / 2`. -/
theorem vonNeumannEntropyOsc_zero_two_le {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    vonNeumannEntropyOsc 0 2 R ≤ 3 / 2 * Real.log 2 := by
  have hc := strictConcaveOn_vonNeumannEntropyOsc_zero_two.concaveOn.2
    ⟨hR0, hR1⟩ ⟨sub_nonneg.mpr hR1, sub_le_self 1 hR0⟩
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, vonNeumannEntropyOsc_one_sub,
    show (1 / 2 : ℝ) * R + 1 / 2 * (1 - R) = 1 / 2 by ring,
    vonNeumannEntropyOsc_zero_two_half] at hc; linarith

/-- Global upper bound `S_N(|2⟩, |0⟩; R) ≤ (3 / 2) ln 2` for `R ∈ [0, 1]`. -/
theorem vonNeumannEntropyOsc_two_zero_le {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    vonNeumannEntropyOsc 2 0 R ≤ 3 / 2 * Real.log 2 := by
  rw [vonNeumannEntropyOsc_swap]; exact vonNeumannEntropyOsc_zero_two_le hR0 hR1

/-- Exact peak value `K(|0⟩, |2⟩; 1 / 2) = 8 / 3`. -/
theorem schmidtParam_zero_two_half : schmidtParam 0 2 (1 / 2) = 8 / 3 := by
  rw [schmidtParam_zero_two (by norm_num) (by norm_num)]; norm_num

/-- Global upper bound `K(|0⟩, |2⟩; R) ≤ 8 / 3` for `R ∈ [0, 1]`, attained at `R = 1 / 2`. -/
theorem schmidtParam_zero_two_le {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    schmidtParam 0 2 R ≤ 8 / 3 := by
  rw [schmidtParam_zero_two hR0 hR1]; let u := R * (1 - R)
  have hu : u ≤ 1 / 4 := by dsimp [u]; nlinarith [sq_nonneg (R - 1 / 2)]
  refine (inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 8) ?_).trans_eq (by norm_num)
  rw [show 1 - 2 * R * (1 - R) * (2 - 3 * R * (1 - R)) =
    3 / 8 + 6 * (u - 1 / 4) * (u - 5 / 12) by dsimp [u]; ring]
  nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hu)
    (sub_nonpos.mpr (by linarith : u ≤ 5 / 12))]

/-- Global upper bound `K(|2⟩, |0⟩; R) ≤ 8 / 3` for `R ∈ [0, 1]`. -/
theorem schmidtParam_two_zero_le {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    schmidtParam 2 0 R ≤ 8 / 3 := by
  rw [schmidtParam_swap]; exact schmidtParam_zero_two_le hR0 hR1

/-! ### Exact Special Case `(s₁, s₂) = (2, 2)` and Certified Numerical Maxima -/

/-- Exact `negMulLog` representation of `S_N(|2⟩, |2⟩)` for `R ∈ [0, 1]`. -/
theorem vonNeumannEntropyOsc_two_two {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    vonNeumannEntropyOsc 2 2 R =
      2 * Real.negMulLog (6 * R ^ 2 * (1 - R) ^ 2) +
        2 * Real.negMulLog (6 * (1 - 2 * R) ^ 2 * R * (1 - R)) +
        Real.negMulLog ((1 - 6 * R * (1 - R)) ^ 2) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := schmidtMode_two_two hR0 hR1
  rw [vonNeumannEntropyOsc_apply, show 2 + 2 + 1 = 5 by rfl, sum_range_succ, sum_range_succ,
    sum_range_succ, sum_range_succ, sum_range_one, h0, h1, h2, h3, h4]; ring

/-- Literal logarithmic representation of `S_N(|2⟩, |2⟩)` on the nonzero-mode locus in `(0, 1)`. -/
theorem vonNeumannEntropyOsc_two_two_log {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (_hRh : R ≠ 1 / 2)
    (_hR6 : 1 + 6 * (-1 + R) * R ≠ 0) :
    vonNeumannEntropyOsc 2 2 R =
      12 * (1 - 2 * R) ^ 2 * (-1 + R) * R *
          Real.log (-6 * (1 - 2 * R) ^ 2 * (-1 + R) * R) -
        12 * (-1 + R) ^ 2 * R ^ 2 * Real.log (6 * (-1 + R) ^ 2 * R ^ 2) -
        (1 + 6 * (-1 + R) * R) ^ 2 * Real.log ((1 + 6 * (-1 + R) * R) ^ 2) := by
  rw [vonNeumannEntropyOsc_two_two hR0.le hR1.le, Real.negMulLog_def,
    show 6 * R ^ 2 * (1 - R) ^ 2 = 6 * (-1 + R) ^ 2 * R ^ 2 by ring,
    show 6 * (1 - 2 * R) ^ 2 * R * (1 - R) = -6 * (1 - 2 * R) ^ 2 * (-1 + R) * R by ring,
    show (1 - 6 * R * (1 - R)) ^ 2 = (1 + 6 * (-1 + R) * R) ^ 2 by ring]; ring

/-- Exact closed-form expression for `K(|2⟩, |2⟩)` for `R ∈ [0, 1]`. -/
theorem schmidtParam_two_two {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    schmidtParam 2 2 R =
      (1 - 24 * R * (1 - R) *
        (1 - 3 * R * (1 - R) * (4 - 5 * R * (1 - R) * (4 - 7 * R * (1 - R)))))⁻¹ := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := schmidtMode_two_two hR0 hR1
  rw [schmidtParam_apply, show 2 + 2 + 1 = 5 by rfl, sum_range_succ, sum_range_succ,
    sum_range_succ, sum_range_succ, sum_range_one, h0, h1, h2, h3, h4]; congr 1; ring

/-- Exact midpoint value `S_N(|2⟩, |2⟩; 1 / 2) = 2 negMulLog(3 / 8) + negMulLog(1 / 4)`. -/
theorem vonNeumannEntropyOsc_two_two_half :
    vonNeumannEntropyOsc 2 2 (1 / 2) = 2 * Real.negMulLog (3 / 8) + Real.negMulLog (1 / 4) := by
  rw [vonNeumannEntropyOsc_two_two (by norm_num) (by norm_num)]; norm_num

/-- Exact midpoint value `K(|2⟩, |2⟩; 1 / 2) = 32 / 11`. -/
theorem schmidtParam_two_two_half : schmidtParam 2 2 (1 / 2) = 32 / 11 := by
  rw [schmidtParam_two_two (by norm_num) (by norm_num)]; norm_num

/-- Certified global upper bound `K(|2⟩, |2⟩; R) ≤ 4.432` for all `R ∈ [0, 1]`. -/
theorem schmidtParam_two_two_le {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    schmidtParam 2 2 R ≤ 4.432 := by
  rw [schmidtParam_two_two hR0 hR1]; let u := R * (1 - R)
  rw [show 24 * R * (1 - R) *
      (1 - 3 * R * (1 - R) * (4 - 5 * R * (1 - R) * (4 - 7 * R * (1 - R)))) =
      24 * u * (1 - 3 * u * (4 - 5 * u * (4 - 7 * u))) by dsimp [u]; ring]
  refine (inv_anti₀ (by norm_num : (0 : ℝ) < 125 / 554) ?_).trans_eq (by norm_num)
  linarith [sq_nonneg ((u - 1 / 7) ^ 2 - 1 / 210), sq_nonneg (u - 3 / 14),
    show 1 - 24 * u * (1 - 3 * u * (4 - 5 * u * (4 - 7 * u))) - 125 / 554 =
      2520 * ((u - 1 / 7) ^ 2 - 1 / 210) ^ 2 + 24 / 7 * (u - 3 / 14) ^ 2 + 23 / 950110 by ring]

private lemma negMulLog_le_tangent {x x₀ L : ℝ} (hx : 0 ≤ x) (hx₀ : 0 < x₀)
    (hL : L ≤ Real.log x₀) : Real.negMulLog x ≤ x₀ - (L + 1) * x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [Real.negMulLog_zero, hx₀.le]
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hx₀ hx_pos)
    rw [Real.log_div hx₀.ne' hx_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hx
    rw [show x * (x₀ / x - 1) = x₀ - x by field_simp [hx_pos.ne']] at hmul
    rw [Real.negMulLog_def]; nlinarith

private def approxLog235 (a b c : ℤ) : ℝ :=
  (a : ℝ) * 0.69314718055 + (b : ℝ) * 1.09861228865 + (c : ℝ) * 1.60943791245

private def errLog235 (a b c : ℤ) : ℝ := (|(a : ℝ)| + |(b : ℝ)| + |(c : ℝ)|) * 3e-10

private lemma log_235_bounds (a b c : ℤ) :
    |Real.log ((2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c) - approxLog235 a b c| ≤
      errLog235 a b c := by
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_zpow, Real.log_zpow, Real.log_zpow, approxLog235, errLog235,
    show ((a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5) -
      ((a : ℝ) * 0.69314718055 + (b : ℝ) * 1.09861228865 + (c : ℝ) * 1.60943791245) =
      (a : ℝ) * (Real.log 2 - 0.69314718055) + (b : ℝ) * (Real.log 3 - 1.09861228865) +
        (c : ℝ) * (Real.log 5 - 1.60943791245) by ring]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  simp only [abs_mul]
  exact (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [Real.log_two_gt_d9],
      by linarith [Real.log_two_lt_d9]⟩ : _ ≤ (3e-10 : ℝ)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [Real.log_three_gt_d9],
      by linarith [Real.log_three_lt_d9]⟩ : _ ≤ (3e-10 : ℝ)) (abs_nonneg _)))
    (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [Real.log_five_gt_d9],
      by linarith [Real.log_five_lt_d9]⟩ : _ ≤ (3e-10 : ℝ)) (abs_nonneg _))).trans_eq
    (by ring)

private lemma negMulLog_le_235 {x : ℝ} (a b c : ℤ) (hx : 0 ≤ x) :
    Real.negMulLog x ≤ (2 : ℝ) ^ a * 3 ^ b * 5 ^ c -
      (approxLog235 a b c - errLog235 a b c + 1) * x :=
  negMulLog_le_tangent hx (by positivity) (by linarith [(abs_le.mp (log_235_bounds a b c)).1])

private lemma quad_le_of_Icc {u u₀ u₁ A B C M : ℝ} (hu0 : u₀ ≤ u) (hu1 : u ≤ u₁) (h01 : u₀ < u₁)
    (hcase : (0 ≤ A ∧ A * u₀ ^ 2 + B * u₀ + C ≤ M ∧ A * u₁ ^ 2 + B * u₁ + C ≤ M) ∨
      (A ≤ 0 ∧ 0 ≤ 2 * A * u₁ + B ∧ A * u₁ ^ 2 + B * u₁ + C ≤ M) ∨
      (A ≤ 0 ∧ 2 * A * u₀ + B ≤ 0 ∧ A * u₀ ^ 2 + B * u₀ + C ≤ M)) :
    A * u ^ 2 + B * u + C ≤ M := by
  rcases hcase with ⟨hA, _, _⟩ | ⟨hA, _, _⟩ | ⟨hA, _, _⟩
  · exact le_of_mul_le_mul_left (by nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hA
      (sub_nonneg.mpr h01.le)) (sub_nonneg.mpr hu0)) (sub_nonneg.mpr hu1),
      show (u₁ - u₀) * (A * u ^ 2 + B * u + C) = (u₁ - u) * (A * u₀ ^ 2 + B * u₀ + C) +
        (u - u₀) * (A * u₁ ^ 2 + B * u₁ + C) - A * (u₁ - u₀) * (u - u₀) * (u₁ - u) by ring])
      (sub_pos.mpr h01)
  · nlinarith [mul_nonneg (sub_nonneg.mpr hu1) (by nlinarith : 0 ≤ A * (u + u₁) + B),
      show (A * u₁ ^ 2 + B * u₁ + C) - (A * u ^ 2 + B * u + C) =
        (u₁ - u) * (A * (u + u₁) + B) by ring]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu0)
      (by nlinarith : A * (u + u₀) + B ≤ 0),
      show (A * u ^ 2 + B * u + C) - (A * u₀ ^ 2 + B * u₀ + C) =
        (u - u₀) * (A * (u + u₀) + B) by ring]

private lemma s22 {u u₀ u₁ : ℝ} (hu0 : u₀ ≤ u) (hu1 : u ≤ u₁) (hu : 0 ≤ u ∧ u ≤ 1 / 4)
    (a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ : ℤ) (h01 : u₀ < u₁ := by norm_num)
    (hquad : let L₀ := approxLog235 a₀ b₀ c₀ - errLog235 a₀ b₀ c₀
      let L₁ := approxLog235 a₁ b₁ c₁ - errLog235 a₁ b₁ c₁
      let L₂ := approxLog235 a₂ b₂ c₂ - errLog235 a₂ b₂ c₂
      let A := -12 * (L₀ + 1) + 48 * (L₁ + 1) - 36 * (L₂ + 1)
      let B := -12 * (L₁ + 1) + 12 * (L₂ + 1)
      let C := 2 * ((2 : ℝ) ^ a₀ * 3 ^ b₀ * 5 ^ c₀) + 2 * ((2 : ℝ) ^ a₁ * 3 ^ b₁ * 5 ^ c₁) +
        (2 : ℝ) ^ a₂ * 3 ^ b₂ * 5 ^ c₂ - (L₂ + 1)
      (0 ≤ A ∧ A * u₀ ^ 2 + B * u₀ + C ≤ 1.539 ∧ A * u₁ ^ 2 + B * u₁ + C ≤ 1.539) ∨
        (A ≤ 0 ∧ 0 ≤ 2 * A * u₁ + B ∧ A * u₁ ^ 2 + B * u₁ + C ≤ 1.539) ∨
        (A ≤ 0 ∧ 2 * A * u₀ + B ≤ 0 ∧ A * u₀ ^ 2 + B * u₀ + C ≤ 1.539) := by
      first
      | refine Or.inl ⟨?_, ?_, ?_⟩ <;> (norm_num [approxLog235, errLog235]; done)
      | refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩) <;> (norm_num [approxLog235, errLog235]; done)
      | refine Or.inr (Or.inr ⟨?_, ?_, ?_⟩) <;> (norm_num [approxLog235, errLog235]; done)) :
    2 * Real.negMulLog (6 * u ^ 2) + 2 * Real.negMulLog (6 * (1 - 4 * u) * u) +
      Real.negMulLog ((1 - 6 * u) ^ 2) ≤ 1.539 := by
  have ht0 := negMulLog_le_235 a₀ b₀ c₀ (by positivity : 0 ≤ 6 * u ^ 2)
  have ht1 := negMulLog_le_235 a₁ b₁ c₁ (by nlinarith [hu.1, hu.2] : 0 ≤ 6 * (1 - 4 * u) * u)
  have ht2 := negMulLog_le_235 a₂ b₂ c₂ (sq_nonneg (1 - 6 * u))
  exact (by linarith : 2 * Real.negMulLog (6 * u ^ 2) +
    2 * Real.negMulLog (6 * (1 - 4 * u) * u) + Real.negMulLog ((1 - 6 * u) ^ 2) ≤
    _).trans (quad_le_of_Icc hu0 hu1 h01 hquad)

/-- Certified global upper bound `S_N(|2⟩, |2⟩; R) ≤ 1.539` for all `R ∈ [0, 1]`. -/
theorem vonNeumannEntropyOsc_two_two_le {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    vonNeumannEntropyOsc 2 2 R ≤ 1.539 := by
  rw [vonNeumannEntropyOsc_two_two hR0 hR1]; let u := R * (1 - R)
  have hu : 0 ≤ u ∧ u ≤ 1 / 4 :=
    ⟨mul_nonneg hR0 (sub_nonneg.mpr hR1), by dsimp [u]; nlinarith [sq_nonneg (R - 1 / 2)]⟩
  rw [show 6 * R ^ 2 * (1 - R) ^ 2 = 6 * u ^ 2 by dsimp [u]; ring,
    show 6 * (1 - 2 * R) ^ 2 * R * (1 - R) = 6 * (1 - 4 * u) * u by dsimp [u]; ring,
    show (1 - 6 * R * (1 - R)) ^ 2 = (1 - 6 * u) ^ 2 by dsimp [u]; ring]
  rcases le_or_gt u (3 / 40) with c | h; · exact s22 hu.1 c hu (-7) 3 (-2) 3 1 (-3) 0 1 (-1)
  rcases le_or_gt u (81 / 500) with c | h; · exact s22 h.le c hu (-6) 3 (-1) (-3) 1 0 (-2) (-1) 0
  rcases le_or_gt u (49 / 250) with c | h; · exact s22 h.le c hu 3 1 (-3) 0 (-4) 2 (-9) (-2) 2
  rcases le_or_gt u (26 / 125) with c | h; · exact s22 h.le c hu (-9) 0 3 (-2) (-3) 2 (-3) 2 (-2)
  rcases le_or_gt u (53 / 250) with c | h; · exact s22 h.le c hu (-9) 3 1 (-4) 4 (-2) (-4) 3 (-2)
  rcases le_or_gt u (43 / 200) with c | h; · exact s22 h.le c hu (-2) 3 (-2) (-4) 1 0 (-2) (-4) 2
  rcases le_or_gt u (11 / 50) with c | h; · exact s22 h.le c hu (-5) 2 0 2 3 (-4) (-2) 2 (-2)
  rcases le_or_gt u (113 / 500) with c | h; · exact s22 h.le c hu (-1) 1 (-1) (-5) (-3) 3 3 2 (-4)
  rcases le_or_gt u (6 / 25) with c | h; · exact s22 h.le c hu (-7) (-1) 3 2 1 (-3) (-9) 4 0
  exact s22 h.le hu.2 hu 0 2 (-2) (-9) 1 1 1 (-2) 0

private lemma log_near_smooth {x : ℝ} (a b c : ℤ) (L U : ℝ)
    (hy : |1 - x / ((2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c)| ≤ 1 / 50 := by norm_num)
    (hL : L ≤ approxLog235 a b c - ((1 - x / ((2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c)) +
      (1 - x / ((2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c)) ^ 2 / 2) -
      (errLog235 a b c + 1e-5) := by norm_num [approxLog235, errLog235])
    (hU : approxLog235 a b c - ((1 - x / ((2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c)) +
      (1 - x / ((2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c)) ^ 2 / 2) +
      (errLog235 a b c + 1e-5) ≤ U := by norm_num [approxLog235, errLog235]) :
    L ≤ Real.log x ∧ Real.log x ≤ U := by
  let s : ℝ := (2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c; let y : ℝ := 1 - x / s
  have htay := Real.abs_log_sub_add_sum_range_le (lt_of_le_of_lt hy (by norm_num)) 2
  rw [sum_range_succ, sum_range_succ, sum_range_zero, zero_add] at htay; norm_num at htay
  have hpow : |y| ^ 3 / (1 - |y|) ≤ 1e-5 :=
    (show |y| ^ 3 / (1 - |y|) ≤ (1 / 50 : ℝ) ^ 3 / (49 / 50) by gcongr; linarith).trans
      (by norm_num)
  have herr_t : |Real.log (1 - y) + (y + y ^ 2 / 2)| ≤ 1e-5 := by
    dsimp only [y]; rw [add_comm, show (1 : ℝ) - (1 - x / s) = x / s by ring]
    exact htay.trans hpow
  have htot : |Real.log x - (approxLog235 a b c - (y + y ^ 2 / 2))| ≤ errLog235 a b c + 1e-5 := by
    rw [show x = s * (1 - y) by dsimp [y]; field_simp [(by positivity : 0 < s).ne']; ring,
      Real.log_mul (by positivity)
        (sub_pos.mpr (lt_of_le_of_lt (abs_le.mp hy).2 (by norm_num))).ne',
      show Real.log s + Real.log (1 - y) - (approxLog235 a b c - (y + y ^ 2 / 2)) =
        (Real.log s - approxLog235 a b c) + (Real.log (1 - y) + (y + y ^ 2 / 2)) by ring]
    exact (abs_add_le _ _).trans (add_le_add (log_235_bounds a b c) herr_t)
  exact ⟨by linarith [(abs_le.mp htot).1], by linarith [(abs_le.mp htot).2]⟩

/-- Certified interior left peak of `K(|2⟩, |2⟩)` in `1 / 2 * (1 - 0.3899, 1 - 0.3897)` inside
`(4.431, 4.432)`. -/
theorem exists_schmidtParam_two_two_peak_left :
    ∃ R_K ∈ Set.Ioo (1 / 2 * (1 - 0.3899)) (1 / 2 * (1 - 0.3897)),
      4.431 < schmidtParam 2 2 R_K ∧ schmidtParam 2 2 R_K < 4.432 := by
  refine ⟨(1 - 0.3898) / 2, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩ <;>
    · rw [schmidtParam_two_two (by norm_num) (by norm_num)]; norm_num

/-- Certified interior right peak of `K(|2⟩, |2⟩)` in `1 / 2 * (1 + 0.3897, 1 + 0.3899)` inside
`(4.431, 4.432)`. -/
theorem exists_schmidtParam_two_two_peak_right :
    ∃ R_K ∈ Set.Ioo (1 / 2 * (1 + 0.3897)) (1 / 2 * (1 + 0.3899)),
      4.431 < schmidtParam 2 2 R_K ∧ schmidtParam 2 2 R_K < 4.432 := by
  obtain ⟨R_K, hmem, hlo, hhi⟩ := exists_schmidtParam_two_two_peak_left
  refine ⟨1 - R_K, ⟨by linarith [hmem.2], by linarith [hmem.1]⟩, ?_⟩
  rw [schmidtParam_one_sub]; exact ⟨hlo, hhi⟩

/-- Certified interior left peak of `S_N(|2⟩, |2⟩)` in `1 / 2 * (1 - 0.3676, 1 - 0.3674)` inside
`(1.5380, 1.5382)`. -/
theorem exists_vonNeumannEntropyOsc_two_two_peak_left :
    ∃ R_S ∈ Set.Ioo (1 / 2 * (1 - 0.3676)) (1 / 2 * (1 - 0.3674)),
      1.5380 < vonNeumannEntropyOsc 2 2 R_S ∧ vonNeumannEntropyOsc 2 2 R_S < 1.5382 := by
  let R : ℝ := (1 - 0.3675) / 2
  refine ⟨R, ⟨by norm_num [R], by norm_num [R]⟩, ?_⟩
  rw [vonNeumannEntropyOsc_two_two (by norm_num [R]) (by norm_num [R]),
    show 6 * R ^ 2 * (1 - R) ^ 2 = 57456206643 / 204800000000 by norm_num [R],
    show 6 * (1 - 2 * R) ^ 2 * R * (1 - R) = 8971473357 / 51200000000 by norm_num [R],
    show (1 - 6 * R * (1 - R)) ^ 2 = 9057899929 / 102400000000 by norm_num [R]]
  simp only [Real.negMulLog_def]
  have hl0 := log_near_smooth (x := 57456206643 / 204800000000) (-5) 2 0 (-1.27103) (-1.27099)
  have hl1 := log_near_smooth (x := 8971473357 / 51200000000) 3 (-2) (-1) (-1.74171) (-1.74167)
  have hl2 := log_near_smooth (x := 9057899929 / 102400000000) 2 (-2) (-1) (-2.42527) (-2.42523)
  constructor <;> nlinarith [hl0.1, hl0.2, hl1.1, hl1.2, hl2.1, hl2.2]

/-- Certified interior right peak of `S_N(|2⟩, |2⟩)` in `1 / 2 * (1 + 0.3674, 1 + 0.3676)` inside
`(1.5380, 1.5382)`. -/
theorem exists_vonNeumannEntropyOsc_two_two_peak_right :
    ∃ R_S ∈ Set.Ioo (1 / 2 * (1 + 0.3674)) (1 / 2 * (1 + 0.3676)),
      1.5380 < vonNeumannEntropyOsc 2 2 R_S ∧ vonNeumannEntropyOsc 2 2 R_S < 1.5382 := by
  obtain ⟨R_S, hmem, hlo, hhi⟩ := exists_vonNeumannEntropyOsc_two_two_peak_left
  refine ⟨1 - R_S, ⟨by linarith [hmem.2], by linarith [hmem.1]⟩, ?_⟩
  rw [vonNeumannEntropyOsc_one_sub]; exact ⟨hlo, hhi⟩

end Papers.arxiv_2402_00806
