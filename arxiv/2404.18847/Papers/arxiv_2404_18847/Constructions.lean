module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Gonzalez Avella, Jakub Czartowski,
   Dardo Goyeneche, Karol Życzkowski, "Cyclic measurements and simplified quantum state
   tomography", arXiv:2404.18847 (v1), https://arxiv.org/abs/2404.18847, DOI:
   https://doi.org/10.22331/q-2025-06-04-1763. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Papers.arxiv_2404_18847.Defs
public import Papers.arxiv_2404_18847.DifferenceSets
public import Papers.arxiv_2404_18847.WelchBound

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Difference-Set Cyclic $2$-Designs, Robust Hadamard Unistochasticity, and Infinite Dimensions

This module formalizes the constructive results for cyclic quantum $2$-designs and robust complex
Hadamard unistochasticity from Gonzalez Avella, Czartowski, Goyeneche, and Życzkowski,
*"Cyclic measurements and simplified quantum state tomography"* (`arXiv:2404.18847v1`), under
standard Lean axioms:

1. **Two-valued circulant matrices from robust complex Hadamard matrices** (Lemma 10):
   `twoValuedCirculantMat`, `twoValuedCirculantMat_eq_circulant` (bridging to `Matrix.circulant`),
   `twoValuedCirculantMat_mem_doublyStochastic` (bridging to `doublyStochastic ℝ (Fin d)`),
   `twoValuedCirculantUnitary`, `isUnistochastic_twoValuedCirculant_of_robustComplexHadamard`, and
   the two errata counterexamples `not_mem_doublyStochastic_twoValuedCirculant_three_fifths` and
   `not_mem_unitaryGroup_printed_lem10_lift_dim_four`.
2. **Canonical $d$-point simplex $2$-design probabilities** (Section 3.1):
   `canonicalSimplexTwoDesignDiagProb`, `canonicalSimplexTwoDesignOffProb`, their normalization
   and second-moment identities for $d \ge 2$, the simplex $2$-design theorem
   `isSimplexDesign_two_of_twoValuedCirculant_unitary`, and the witness
   `printed_amplitudes_not_sum_one_dim_three` showing why the printed amplitude formula fails at
   $d = 3$.
3. **Difference-set cyclic $1$- and $2$-design constructions** (Theorem 18, Observation 19,
   Appendix E): `cyclicPhaseDiag`, `cyclicDesignFromDiffSet`,
   `cyclicDesignFromDiffSet_mem_unitaryGroup`, `cyclicDesignFromDiffSet_pow_succ_eq_one`,
   `isCyclicDesign_one_of_injective_phases`, and `isCyclicDesign_two_of_diffSet`.
4. **Dyadic, Mian–Chowla, and infinite-dimension existence theorems** (Theorem 20):
   `isCyclicDesign_two_twoPowDiffSet`, `isCyclicDesign_two_mianChowlaSeq`, and
   `exists_gt_dim_isCyclicDesign_two`.

## Main declarations

In `Papers.arxiv_2404_18847`: `twoValuedCirculantMat`, `twoValuedCirculantMat_eq_circulant`,
`twoValuedCirculantMat_mem_doublyStochastic`, `twoValuedCirculantUnitary`,
`isUnistochastic_twoValuedCirculant_of_robustComplexHadamard`,
`not_mem_doublyStochastic_twoValuedCirculant_three_fifths`,
`not_mem_unitaryGroup_printed_lem10_lift_dim_four`, `canonicalSimplexTwoDesignDiagProb`,
`canonicalSimplexTwoDesignOffProb`, `isSimplexDesign_two_of_twoValuedCirculant_unitary`,
`printed_amplitudes_not_sum_one_dim_three`, `cyclicPhaseDiag`, `cyclicDesignFromDiffSet`,
`cyclicDesignFromDiffSet_mem_unitaryGroup`, `cyclicDesignFromDiffSet_pow_succ_eq_one`,
`isCyclicDesign_one_of_injective_phases`, `isCyclicDesign_two_of_diffSet`,
`isCyclicDesign_two_twoPowDiffSet`, `isCyclicDesign_two_mianChowlaSeq`,
`exists_gt_dim_isCyclicDesign_two`.

## Source correspondence

- `Paper.tex` (`arXiv:2404.18847v1`): Section 2 (Lemma 10), Section 3.1 (`\label{res1}`,
  Theorem 18 `\label{thm:cyclic_construction}`, Observation 19, canonical two-amplitude family,
  Theorem 20 `\label{thm:inf_dim}`), and Appendix E.

## Formalization Notes

- **Lemma 10 (`\label{lem:rob_had}`, `Paper.tex:556-564`)**:
  (1) The statement requires $a, b \ge 0$ with $a^2 + b^2 = 1$ for the two-valued circulant matrix
  $B_{\alpha\beta} = a(1 - \delta_{\alpha\beta}) + b\delta_{\alpha\beta}$, whereas bistochasticity
  requires $(d - 1)a + b = 1$ (counterexample at $d = 2$, $(a, b) = (3/5, 4/5)$ in
  `not_mem_doublyStochastic_twoValuedCirculant_three_fifths`).
  (2) The proof writes $U = \sqrt{a}\,\mathfrak{D} + \sqrt{b}\,(H - \mathfrak{D})$, swapping
  $\sqrt{a}$ and $\sqrt{b}$; the unitary lift satisfying $B_{\alpha\beta} = |U_{\alpha\beta}|^2$
  is $U = \sqrt{b}\,\mathfrak{D} + \sqrt{a}\,(H - \mathfrak{D})$ (`twoValuedCirculantUnitary`).
  At $d = 4$ with the Paley skew-Hadamard matrix `paleyMatrixFin 3` and bistochastic weights
  $(a, b) = (1/5, 2/5)$, the printed swapped formula fails unitarity with
  $(U U^\dagger)_{0,0} = 7/5 \ne 1$ (`not_mem_unitaryGroup_printed_lem10_lift_dim_four`).
- **Section 3.1 (`\label{res1}`, `Paper.tex:768`)**:
  The displayed two-amplitude expressions $a = \frac{-d + \sqrt{d + 1} + 1}{d\sqrt{d + 1}}$ and
  $b = \frac{1}{d - \sqrt{d + 1} + 1}$ fail $(d - 1)a + b = 1$ at $d = 3$
  (`printed_amplitudes_not_sum_one_dim_three`, giving
  $2 \cdot 0 + \tfrac{1}{2} = \tfrac{1}{2} \ne 1$).
  The corrected simplex $2$-design probabilities are $a = \frac{\sqrt{d + 1} - 1}{d\sqrt{d + 1}}$
  (`canonicalSimplexTwoDesignOffProb`) and $b = \frac{d + \sqrt{d + 1} - 1}{d\sqrt{d + 1}}$
  (`canonicalSimplexTwoDesignDiagProb`), satisfying $(d - 1)a + b = 1$.
-/

public section

open scoped InnerProductSpace Matrix ComplexConjugate

namespace Papers.arxiv_2404_18847

private lemma mul_star_self_c (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma star_mul_self_c (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_star_self_c]

private lemma prod_pow_single {d : ℕ} (x : Fin d → ℝ) (α₀ : Fin d) (m : ℕ) :
    (∏ α : Fin d, x α ^ (Pi.single α₀ m : Fin d → ℕ) α) = x α₀ ^ m := by
  rw [Finset.prod_eq_single α₀]
  · rw [Pi.single_eq_same]
  · intro α _ hα; simp [Pi.single_eq_of_ne hα]
  · intro hmem; exact absurd (Finset.mem_univ α₀) hmem

private lemma prod_pow_single_add_single {d : ℕ} (x : Fin d → ℝ) {α₁ α₂ : Fin d}
    (hne : α₁ ≠ α₂) :
    (∏ α : Fin d, x α ^ (Pi.single α₁ 1 + Pi.single α₂ 1 : Fin d → ℕ) α) = x α₁ * x α₂ := by
  let s1 := (Finset.univ : Finset (Fin d)).erase α₁
  have hα₂s1 : α₂ ∈ s1 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ α₂⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ α₁),
    ← Finset.mul_prod_erase s1 _ hα₂s1]
  have hrest : (∏ α ∈ s1.erase α₂, x α ^ (Pi.single α₁ 1 + Pi.single α₂ 1 : Fin d → ℕ) α) = 1 :=
    Finset.prod_eq_one fun α hα ↦ by
      have h2 : α ≠ α₂ := (Finset.mem_erase.mp hα).1
      have h1 : α ≠ α₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hα).2).1
      simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
  rw [hrest, mul_one]; simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm]

/-! ### 1. Two-Valued Circulant Matrices and Robust Complex Hadamard Matrices (Lemma 10) -/

section RobustHadamardUnistochastic

/-- The $d \times d$ two-valued circulant matrix with diagonal entries $b$ and off-diagonal
entries $a$ (Lemma 10). -/
def twoValuedCirculantMat (d : ℕ) (a b : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun α β ↦ if α = β then b else a

/-- Definitional unfolding of `twoValuedCirculantMat`. -/
lemma twoValuedCirculantMat_def (d : ℕ) (a b : ℝ) :
    twoValuedCirculantMat d a b = Matrix.of fun α β ↦ if α = β then b else a := by rfl

/-- Entry evaluation of `twoValuedCirculantMat d a b`. -/
@[simp, grind =] lemma twoValuedCirculantMat_apply (d : ℕ) (a b : ℝ) (α β : Fin d) :
    twoValuedCirculantMat d a b α β = if α = β then b else a := by rfl

/-- Bridge between `twoValuedCirculantMat` and Mathlib's `Matrix.circulant`. -/
theorem twoValuedCirculantMat_eq_circulant (d : ℕ) (a b : ℝ) :
    twoValuedCirculantMat d a b =
      Matrix.circulant (fun i : Fin d ↦ if (i : ℕ) = 0 then b else a) := by
  rcases d with _ | n
  · ext α; exact Fin.elim0 α
  · ext α β
    simp [Matrix.circulant_apply, Fin.val_eq_zero_iff, sub_eq_zero]

/-- Bridge between `twoValuedCirculantMat` and `Matrix.circulant` for nonzero dimension
`[NeZero d]`. -/
theorem twoValuedCirculantMat_eq_circulant_of_neZero (d : ℕ) [NeZero d] (a b : ℝ) :
    twoValuedCirculantMat d a b = Matrix.circulant (fun i : Fin d ↦ if i = 0 then b else a) := by
  ext α β
  simp [Matrix.circulant_apply, sub_eq_zero]

private lemma sum_twoValuedCirculant_col {d : ℕ} (hd : 1 ≤ d) (a b : ℝ) (β : Fin d) :
    (∑ α : Fin d, twoValuedCirculantMat d a b α β) = ((d : ℝ) - 1) * a + b := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ β), twoValuedCirculantMat_apply,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hoff : (∑ α ∈ Finset.univ.erase β, twoValuedCirculantMat d a b α β) =
      ((d : ℝ) - 1) * a := by
    have hcongr : ∀ α ∈ Finset.univ.erase β, twoValuedCirculantMat d a b α β = a := fun α hα ↦ by
      rw [twoValuedCirculantMat_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.ne_of_mem_erase hα))]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ β),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]
  rw [hoff]; ring

private lemma sum_twoValuedCirculant_row {d : ℕ} (hd : 1 ≤ d) (a b : ℝ) (α : Fin d) :
    (∑ β : Fin d, twoValuedCirculantMat d a b α β) = ((d : ℝ) - 1) * a + b := by
  have hsymm : ∀ β : Fin d, twoValuedCirculantMat d a b α β = twoValuedCirculantMat d a b β α :=
    fun β ↦ by simp [twoValuedCirculantMat_apply, eq_comm]
  simp_rw [hsymm]
  exact sum_twoValuedCirculant_col hd a b α

/-- Sufficient condition for `twoValuedCirculantMat d a b` to belong to
`doublyStochastic ℝ (Fin d)`. -/
theorem twoValuedCirculantMat_mem_doublyStochastic {d : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsum : ((d : ℝ) - 1) * a + b = 1) :
    twoValuedCirculantMat d a b ∈ doublyStochastic ℝ (Fin d) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun α β ↦ ?_, fun α ↦ ?_, fun β ↦ ?_⟩
  · rw [twoValuedCirculantMat_apply]; split_ifs <;> assumption
  · rw [sum_twoValuedCirculant_row (Nat.succ_le_of_lt α.pos), hsum]
  · rw [sum_twoValuedCirculant_col (Nat.succ_le_of_lt β.pos), hsum]

/-- The explicit unitary matrix $U = \sqrt{b}\,\mathrm{diag}(H) + \sqrt{a}\,(H - \mathrm{diag}(H))$
associated to a robust complex Hadamard matrix $H$ (Lemma 10). -/
noncomputable def twoValuedCirculantUnitary {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ)
    (a b : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  let diagH := Matrix.diagonal (fun α ↦ H α α)
  ((Real.sqrt b : ℝ) : ℂ) • diagH + ((Real.sqrt a : ℝ) : ℂ) • (H - diagH)

/-- Definitional unfolding of `twoValuedCirculantUnitary`. -/
lemma twoValuedCirculantUnitary_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (a b : ℝ) :
    twoValuedCirculantUnitary H a b =
      let diagH := Matrix.diagonal (fun α ↦ H α α)
      ((Real.sqrt b : ℝ) : ℂ) • diagH + ((Real.sqrt a : ℝ) : ℂ) • (H - diagH) := by rfl

/-- Entry evaluation of `twoValuedCirculantUnitary H a b`. -/
@[simp, grind =] lemma twoValuedCirculantUnitary_apply {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ)
    (a b : ℝ) (α β : Fin d) :
    twoValuedCirculantUnitary H a b α β =
      if α = β then ((Real.sqrt b : ℝ) : ℂ) * H α α else ((Real.sqrt a : ℝ) : ℂ) * H α β := by
  rw [twoValuedCirculantUnitary_def]
  by_cases hαβ : α = β
  · subst hαβ; simp
  · simp [hαβ]

private lemma twoValuedCirculantUnitary_mul_conjTranspose_diag {d : ℕ}
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : IsRobustComplexHadamard H)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (α : Fin d) :
    (twoValuedCirculantUnitary H x y * (twoValuedCirculantUnitary H x y)ᴴ) α α =
      ((((d : ℝ) - 1) * x + y : ℝ) : ℂ) := by
  rw [isRobustComplexHadamard_iff_entries] at hH
  have hnorm : ∀ u v : Fin d, ‖H u v‖ = 1 := (isComplexHadamard_iff.mp hH.1).2
  have hsqx : ((Real.sqrt x : ℝ) : ℂ) * star ((Real.sqrt x : ℝ) : ℂ) = (x : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hx]
  have hsqy : ((Real.sqrt y : ℝ) : ℂ) * star ((Real.sqrt y : ℝ) : ℂ) = (y : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hy]
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, twoValuedCirculantUnitary_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α)]
  simp only [↓reduceIte]
  have hdiag : (((Real.sqrt y : ℝ) : ℂ) * H α α) * star (((Real.sqrt y : ℝ) : ℂ) * H α α) =
      (y : ℂ) := by
    rw [star_mul', show (((Real.sqrt y : ℝ) : ℂ) * H α α) *
        (star ((Real.sqrt y : ℝ) : ℂ) * star (H α α)) =
        (((Real.sqrt y : ℝ) : ℂ) * star ((Real.sqrt y : ℝ) : ℂ)) * (H α α * star (H α α)) by
      ring, hsqy, mul_star_self_c, hnorm α α]; simp
  have hoff : (∑ γ ∈ Finset.univ.erase α,
      (if α = γ then ((Real.sqrt y : ℝ) : ℂ) * H α α else ((Real.sqrt x : ℝ) : ℂ) * H α γ) *
        star (if α = γ then ((Real.sqrt y : ℝ) : ℂ) * H α α
          else ((Real.sqrt x : ℝ) : ℂ) * H α γ)) =
      (((d : ℝ) - 1) * x : ℝ) := by
    have hterm : ∀ γ ∈ Finset.univ.erase α,
        (if α = γ then ((Real.sqrt y : ℝ) : ℂ) * H α α else ((Real.sqrt x : ℝ) : ℂ) * H α γ) *
          star (if α = γ then ((Real.sqrt y : ℝ) : ℂ) * H α α
            else ((Real.sqrt x : ℝ) : ℂ) * H α γ) = (x : ℂ) := fun γ hγ ↦ by
      have hne : α ≠ γ := Ne.symm (Finset.ne_of_mem_erase hγ)
      simp only [hne, ↓reduceIte, star_mul']
      rw [show (((Real.sqrt x : ℝ) : ℂ) * H α γ) *
          (star ((Real.sqrt x : ℝ) : ℂ) * star (H α γ)) =
          (((Real.sqrt x : ℝ) : ℂ) * star ((Real.sqrt x : ℝ) : ℂ)) * (H α γ * star (H α γ)) by
        ring, hsqx, mul_star_self_c, hnorm α γ]; simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ α), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Complex.ofReal_mul, Nat.cast_sub (Nat.succ_le_of_lt α.pos),
      Nat.cast_one]; push_cast; ring
  rw [hdiag, hoff, ← Complex.ofReal_add, add_comm]

private lemma twoValuedCirculantUnitary_mul_conjTranspose {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : IsRobustComplexHadamard H) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsum : ((d : ℝ) - 1) * a + b = 1) :
    twoValuedCirculantUnitary H a b * (twoValuedCirculantUnitary H a b)ᴴ = 1 := by
  have hH' := (isRobustComplexHadamard_iff_entries H).mp hH
  have hHH : H * Hᴴ = (d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) :=
    (isComplexHadamard_iff.mp hH'.1).1
  have hrob := hH'.2
  have hsqa : ((Real.sqrt a : ℝ) : ℂ) * star ((Real.sqrt a : ℝ) : ℂ) = (a : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt ha]
  ext α β
  by_cases hαβ : α = β
  · subst hαβ
    rw [Matrix.one_apply_eq, twoValuedCirculantUnitary_mul_conjTranspose_diag hH ha hb α, hsum,
      Complex.ofReal_one]
  · rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, twoValuedCirculantUnitary_apply, Matrix.one_apply,
      hαβ, ↓reduceIte]
    let s1 := Finset.univ.erase α
    let s2 := s1.erase β
    have hβs1 : β ∈ s1 := Finset.mem_erase.mpr ⟨Ne.symm hαβ, Finset.mem_univ β⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α),
      ← Finset.add_sum_erase s1 _ hβs1]
    have h1 : (if α = α then ((Real.sqrt b : ℝ) : ℂ) * H α α
          else ((Real.sqrt a : ℝ) : ℂ) * H α α) *
        star (if β = α then ((Real.sqrt b : ℝ) : ℂ) * H β β
          else ((Real.sqrt a : ℝ) : ℂ) * H β α) =
        ((Real.sqrt b * Real.sqrt a : ℝ) : ℂ) * (H α α * star (H β α)) := by
      simp only [Ne.symm hαβ, ↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal,
        Complex.ofReal_mul]; ring
    have h2 : (if α = β then ((Real.sqrt b : ℝ) : ℂ) * H α α
          else ((Real.sqrt a : ℝ) : ℂ) * H α β) *
        star (if β = β then ((Real.sqrt b : ℝ) : ℂ) * H β β
          else ((Real.sqrt a : ℝ) : ℂ) * H β β) =
        ((Real.sqrt b * Real.sqrt a : ℝ) : ℂ) * (H α β * star (H β β)) := by
      simp only [hαβ, ↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal,
        Complex.ofReal_mul]; ring
    have hrest_term : ∀ γ ∈ s2,
        (if α = γ then ((Real.sqrt b : ℝ) : ℂ) * H α α else ((Real.sqrt a : ℝ) : ℂ) * H α γ) *
          star (if β = γ then ((Real.sqrt b : ℝ) : ℂ) * H β β
            else ((Real.sqrt a : ℝ) : ℂ) * H β γ) =
          (a : ℂ) * (H α γ * star (H β γ)) := fun γ hγ ↦ by
      have hγβ : γ ≠ β := (Finset.mem_erase.mp hγ).1
      have hγα : γ ≠ α := (Finset.mem_erase.mp (Finset.mem_erase.mp hγ).2).1
      simp only [Ne.symm hγα, Ne.symm hγβ, ↓reduceIte, star_mul']
      rw [show (((Real.sqrt a : ℝ) : ℂ) * H α γ) *
          (star ((Real.sqrt a : ℝ) : ℂ) * star (H β γ)) =
          (((Real.sqrt a : ℝ) : ℂ) * star ((Real.sqrt a : ℝ) : ℂ)) * (H α γ * star (H β γ)) by
        ring, hsqa]
    have hH0 : (∑ γ : Fin d, H α γ * star (H β γ)) = 0 := by
      have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M α β) hHH
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hαβ] using h
    have hHsplit : (∑ γ : Fin d, H α γ * star (H β γ)) =
        H α α * star (H β α) + H α β * star (H β β) + ∑ γ ∈ s2, H α γ * star (H β γ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α),
        ← Finset.add_sum_erase s1 _ hβs1]; ring
    have hrest0 : (∑ γ ∈ s2, H α γ * star (H β γ)) = 0 := by
      rw [hHsplit, hrob hαβ, zero_add] at hH0; exact hH0
    rw [h1, h2, Finset.sum_congr rfl hrest_term, ← Finset.mul_sum, hrest0, mul_zero, add_zero,
      ← mul_add, hrob hαβ, mul_zero]

/-- `twoValuedCirculantUnitary H a b` belongs to `Matrix.unitaryGroup (Fin d) ℂ` whenever $H$ is
robust complex Hadamard and $a, b \ge 0$ satisfy $(d - 1) a + b = 1$. -/
theorem twoValuedCirculantUnitary_mem_unitaryGroup {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : IsRobustComplexHadamard H) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsum : ((d : ℝ) - 1) * a + b = 1) :
    twoValuedCirculantUnitary H a b ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  exact twoValuedCirculantUnitary_mul_conjTranspose hH ha hb hsum

/-- **Lemma 10** (`lem:rob_had` of `arXiv:2404.18847v1`): every two-valued bistochastic circulant
matrix with $a, b \ge 0$ and $(d - 1)a + b = 1$ is unistochastic whenever a robust complex
Hadamard matrix $H$ of order $d$ exists, explicitly witnessed by
$U = \sqrt{b}\,\mathrm{diag}(H) + \sqrt{a}\,(H - \mathrm{diag}(H))$. -/
theorem isUnistochastic_twoValuedCirculant_of_robustComplexHadamard {d : ℕ}
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : IsRobustComplexHadamard H)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hsum : ((d : ℝ) - 1) * a + b = 1) :
    IsUnistochastic (twoValuedCirculantMat d a b) := by
  rw [isUnistochastic_iff]
  refine ⟨twoValuedCirculantMat_mem_doublyStochastic ha hb hsum,
    twoValuedCirculantUnitary H a b,
    twoValuedCirculantUnitary_mem_unitaryGroup hH ha hb hsum, fun α β ↦ ?_⟩
  have hnorm : ∀ x y : Fin d, ‖H x y‖ = 1 :=
    (isComplexHadamard_iff.mp (isRobustComplexHadamard_iff.mp hH).1).2
  rw [twoValuedCirculantMat_apply, twoValuedCirculantUnitary_apply]
  by_cases hαβ : α = β
  · subst hαβ; simp only [↓reduceIte]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg b),
      Real.sq_sqrt hb, hnorm α α, one_pow, mul_one]
  · simp only [hαβ, ↓reduceIte]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg a),
      Real.sq_sqrt ha, hnorm α β, one_pow, mul_one]

/-- Counterexample to the printed $a^2 + b^2 = 1$ condition in Lemma 10 (`lem:rob_had` of
`arXiv:2404.18847v1`): at $d = 2$, $(a, b) = (3/5, 4/5)$ satisfies $a, b \ge 0$ and
$a^2 + b^2 = 1$, yet $(2 - 1) a + b = 7/5 \ne 1$ and the resulting two-valued circulant matrix
does not lie in `doublyStochastic ℝ (Fin 2)`. -/
theorem not_mem_doublyStochastic_twoValuedCirculant_three_fifths :
    let a : ℝ := 3 / 5
    let b : ℝ := 4 / 5
    0 ≤ a ∧ 0 ≤ b ∧ a ^ 2 + b ^ 2 = 1 ∧ ((2 : ℝ) - 1) * a + b ≠ 1 ∧
      twoValuedCirculantMat 2 a b ∉ doublyStochastic ℝ (Fin 2) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [mem_doublyStochastic_iff_sum]
  rintro ⟨_, hrow, _⟩
  have h0 := hrow 0
  simp [Fin.sum_univ_two] at h0
  norm_num at h0

private lemma paleyMatrixFin_isSkewHadamard {p : ℕ} [hp : Fact p.Prime] (hp3 : p % 4 = 3) :
    IsSkewHadamard (paleyMatrixFin p) := by
  rw [isSkewHadamard_iff]
  refine ⟨paleyMatrixFin_mul_transpose hp3, fun α β ↦ ?_, paleyMatrixFin_add_transpose hp3⟩
  exact sq_eq_one_iff.mp (paleyMatrixFin_entry_sq α β)

/-- Counterexample to the printed swapped unitary formula $U = \sqrt{a}\,\mathfrak{D} +
\sqrt{b}\,(H - \mathfrak{D})$ in the proof of Lemma 10 (`lem:rob_had` of `arXiv:2404.18847v1`):
at $d = 4$, using the Paley skew-Hadamard matrix `paleyMatrixFin 3` embedded as a genuine robust
complex Hadamard matrix and valid bistochastic weights $(a, b) = (1/5, 2/5)$, the printed swapped
formula gives $(U U^\dagger)_{0,0} = a + 3b = 7/5 \ne 1$, so $U \notin \mathcal{U}(4)$. -/
theorem not_mem_unitaryGroup_printed_lem10_lift_dim_four :
    let H : Matrix (Fin 4) (Fin 4) ℂ := (paleyMatrixFin 3).map Complex.ofReal
    let a : ℝ := 1 / 5
    let b : ℝ := 2 / 5
    let diagH : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal (fun α ↦ H α α)
    let U : Matrix (Fin 4) (Fin 4) ℂ :=
      ((Real.sqrt a : ℝ) : ℂ) • diagH + ((Real.sqrt b : ℝ) : ℂ) • (H - diagH)
    IsRobustComplexHadamard H ∧ 0 ≤ a ∧ 0 ≤ b ∧ ((4 : ℝ) - 1) * a + b = 1 ∧
      twoValuedCirculantMat 4 a b ∈ doublyStochastic ℝ (Fin 4) ∧
      (U * Uᴴ) 0 0 = ((7 / 5 : ℝ) : ℂ) ∧ U ∉ Matrix.unitaryGroup (Fin 4) ℂ := by
  intro H a b diagH U
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hH : IsRobustComplexHadamard H :=
    (paleyMatrixFin_isSkewHadamard (p := 3) (by decide)).isRobustComplexHadamard
  have hds : twoValuedCirculantMat 4 a b ∈ doublyStochastic ℝ (Fin 4) :=
    twoValuedCirculantMat_mem_doublyStochastic (by norm_num) (by norm_num) (by norm_num)
  have h00 : (U * Uᴴ) 0 0 = ((7 / 5 : ℝ) : ℂ) := by
    rw [show U = twoValuedCirculantUnitary H b a from (twoValuedCirculantUnitary_def H b a).symm,
      twoValuedCirculantUnitary_mul_conjTranspose_diag hH (by norm_num) (by norm_num) 0]
    norm_num [a, b]
  refine ⟨hH, by norm_num, by norm_num, by norm_num, hds, h00, ?_⟩
  intro hU
  have h1 : (U * Uᴴ) 0 0 = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hU, Matrix.one_apply_eq]
  rw [h00] at h1
  norm_num at h1

end RobustHadamardUnistochastic

/-! ### 2. Canonical $d$-Point Simplex $2$-Design Probabilities (Section 3.1) -/

section CanonicalSimplexDesign

/-- The diagonal probability $b = \frac{d + \sqrt{d + 1} - 1}{d \sqrt{d + 1}}$ of the canonical
$d$-point regular-simplex $2$-design in $\Delta_d$ (Section 3.1). -/
noncomputable def canonicalSimplexTwoDesignDiagProb (d : ℕ) : ℝ :=
  ((d : ℝ) + Real.sqrt ((d : ℝ) + 1) - 1) / ((d : ℝ) * Real.sqrt ((d : ℝ) + 1))

/-- Definitional unfolding of `canonicalSimplexTwoDesignDiagProb`. -/
lemma canonicalSimplexTwoDesignDiagProb_def (d : ℕ) :
    canonicalSimplexTwoDesignDiagProb d =
      ((d : ℝ) + Real.sqrt ((d : ℝ) + 1) - 1) / ((d : ℝ) * Real.sqrt ((d : ℝ) + 1)) := by rfl

/-- The off-diagonal probability $a = \frac{\sqrt{d + 1} - 1}{d \sqrt{d + 1}}$ of the canonical
$d$-point regular-simplex $2$-design in $\Delta_d$ (Section 3.1). -/
noncomputable def canonicalSimplexTwoDesignOffProb (d : ℕ) : ℝ :=
  (Real.sqrt ((d : ℝ) + 1) - 1) / ((d : ℝ) * Real.sqrt ((d : ℝ) + 1))

/-- Definitional unfolding of `canonicalSimplexTwoDesignOffProb`. -/
lemma canonicalSimplexTwoDesignOffProb_def (d : ℕ) :
    canonicalSimplexTwoDesignOffProb d =
      (Real.sqrt ((d : ℝ) + 1) - 1) / ((d : ℝ) * Real.sqrt ((d : ℝ) + 1)) := by rfl

/-- For $2 \le d$, `canonicalSimplexTwoDesignOffProb d` is nonnegative. -/
lemma canonicalSimplexTwoDesignOffProb_nonneg {d : ℕ} (hd : 2 ≤ d) :
    0 ≤ canonicalSimplexTwoDesignOffProb d := by
  rw [canonicalSimplexTwoDesignOffProb_def]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hs_ge : (1 : ℝ) ≤ Real.sqrt ((d : ℝ) + 1) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ d + 1))
  exact div_nonneg (by linarith) (mul_nonneg hd_pos.le (by linarith))

/-- For $2 \le d$, `canonicalSimplexTwoDesignDiagProb d` is nonnegative. -/
lemma canonicalSimplexTwoDesignDiagProb_nonneg {d : ℕ} (hd : 2 ≤ d) :
    0 ≤ canonicalSimplexTwoDesignDiagProb d := by
  rw [canonicalSimplexTwoDesignDiagProb_def]
  have hd_ge : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd
  have hs_pos : (0 : ℝ) < Real.sqrt ((d : ℝ) + 1) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d + 1))
  exact div_nonneg (by linarith) (mul_nonneg (by linarith) hs_pos.le)

/-- For $2 \le d$, the canonical probabilities satisfy $(d - 1) a + b = 1$. -/
lemma canonicalSimplexTwoDesign_sum_eq_one {d : ℕ} (hd : 2 ≤ d) :
    ((d : ℝ) - 1) * canonicalSimplexTwoDesignOffProb d +
      canonicalSimplexTwoDesignDiagProb d = 1 := by
  rw [canonicalSimplexTwoDesignOffProb_def, canonicalSimplexTwoDesignDiagProb_def]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs_ne : Real.sqrt ((d : ℝ) + 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d + 1))).ne'
  field_simp [hd_ne, hs_ne]; ring

/-- For $2 \le d$, the canonical probabilities satisfy $b^2 + (d - 1) a^2 = \frac{2}{d + 1}$. -/
lemma canonicalSimplexTwoDesign_sum_sq_eq {d : ℕ} (hd : 2 ≤ d) :
    (canonicalSimplexTwoDesignDiagProb d) ^ 2 +
      ((d : ℝ) - 1) * (canonicalSimplexTwoDesignOffProb d) ^ 2 = 2 / ((d : ℝ) + 1) := by
  rw [canonicalSimplexTwoDesignDiagProb_def, canonicalSimplexTwoDesignOffProb_def]
  set s := Real.sqrt ((d : ℝ) + 1)
  have hsq : s ^ 2 = (d : ℝ) + 1 := Real.sq_sqrt (by exact_mod_cast (by omega : 0 ≤ d + 1))
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := by exact_mod_cast (by omega : d + 1 ≠ 0)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d + 1))).ne'
  have hnum : ((d : ℝ) + s - 1) ^ 2 + ((d : ℝ) - 1) * (s - 1) ^ 2 = 2 * (d : ℝ) ^ 2 := by
    calc ((d : ℝ) + s - 1) ^ 2 + ((d : ℝ) - 1) * (s - 1) ^ 2
        = (d : ℝ) ^ 2 + (d : ℝ) * (s ^ 2 - 1) := by ring
      _ = (d : ℝ) ^ 2 + (d : ℝ) * ((d : ℝ) + 1 - 1) := by rw [hsq]
      _ = 2 * (d : ℝ) ^ 2 := by ring
  calc (((d : ℝ) + s - 1) / ((d : ℝ) * s)) ^ 2 +
        ((d : ℝ) - 1) * ((s - 1) / ((d : ℝ) * s)) ^ 2
      = (((d : ℝ) + s - 1) ^ 2 + ((d : ℝ) - 1) * (s - 1) ^ 2) / ((d : ℝ) ^ 2 * s ^ 2) := by
        field_simp [hd_ne, hs_ne]
    _ = (2 * (d : ℝ) ^ 2) / ((d : ℝ) ^ 2 * ((d : ℝ) + 1)) := by rw [hnum, hsq]
    _ = 2 / ((d : ℝ) + 1) := by field_simp [hd_ne, hd1_ne]

private lemma canonicalSimplexTwoDesign_cross_sum_eq {d : ℕ} (hd : 2 ≤ d) :
    2 * canonicalSimplexTwoDesignOffProb d * canonicalSimplexTwoDesignDiagProb d +
      ((d : ℝ) - 2) * (canonicalSimplexTwoDesignOffProb d) ^ 2 = 1 / ((d : ℝ) + 1) := by
  rw [canonicalSimplexTwoDesignDiagProb_def, canonicalSimplexTwoDesignOffProb_def]
  set s := Real.sqrt ((d : ℝ) + 1)
  have hsq : s ^ 2 = (d : ℝ) + 1 := Real.sq_sqrt (by exact_mod_cast (by omega : 0 ≤ d + 1))
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := by exact_mod_cast (by omega : d + 1 ≠ 0)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d + 1))).ne'
  have hnum : 2 * (s - 1) * ((d : ℝ) + s - 1) + ((d : ℝ) - 2) * (s - 1) ^ 2 = (d : ℝ) ^ 2 := by
    calc 2 * (s - 1) * ((d : ℝ) + s - 1) + ((d : ℝ) - 2) * (s - 1) ^ 2
        = (d : ℝ) * (s ^ 2 - 1) := by ring
      _ = (d : ℝ) * ((d : ℝ) + 1 - 1) := by rw [hsq]
      _ = (d : ℝ) ^ 2 := by ring
  calc 2 * ((s - 1) / ((d : ℝ) * s)) * (((d : ℝ) + s - 1) / ((d : ℝ) * s)) +
        ((d : ℝ) - 2) * ((s - 1) / ((d : ℝ) * s)) ^ 2
      = (2 * (s - 1) * ((d : ℝ) + s - 1) + ((d : ℝ) - 2) * (s - 1) ^ 2) /
          ((d : ℝ) ^ 2 * s ^ 2) := by field_simp [hd_ne, hs_ne]
    _ = (d : ℝ) ^ 2 / ((d : ℝ) ^ 2 * ((d : ℝ) + 1)) := by rw [hnum, hsq]
    _ = 1 / ((d : ℝ) + 1) := by field_simp [hd_ne, hd1_ne]

private lemma decohereState_matColState_stdBasisVec {d : ℕ} (W : Matrix (Fin d) (Fin d) ℂ)
    (β α : Fin d) :
    decohereState (stdBasisVec d) (matColState W β) α = ‖W α β‖ ^ 2 := by
  rw [decohereState_apply, PiLp.inner_apply, Finset.sum_eq_single α]
  · simp [stdBasisVec_apply, matColState_apply]
  · intro γ _ hγα; simp [stdBasisVec_apply, hγα]
  · intro hmem; exact absurd (Finset.mem_univ α) hmem

private lemma sum_nat_le_two_cases {d : ℕ} (κ : Fin d → ℕ) (hκ : (∑ α : Fin d, κ α) ≤ 2) :
    (∀ α, κ α = 0) ∨ (∃ α₀, κ = Pi.single α₀ 1) ∨ (∃ α₀, κ = Pi.single α₀ 2) ∨
      (∃ α₁ α₂, α₁ ≠ α₂ ∧ κ = Pi.single α₁ 1 + Pi.single α₂ 1) := by
  by_cases h0 : ∀ α, κ α = 0
  · exact Or.inl h0
  · push Not at h0; obtain ⟨α₁, hα₁⟩ := h0
    have hle1 : κ α₁ ≤ 2 :=
      (Finset.single_le_sum (fun α _ ↦ Nat.zero_le (κ α)) (Finset.mem_univ α₁)).trans hκ
    by_cases hother : ∀ α, α ≠ α₁ → κ α = 0
    · rcases (by omega : κ α₁ = 1 ∨ κ α₁ = 2) with h1 | h2
      · right; left; refine ⟨α₁, funext fun α ↦ ?_⟩
        by_cases hα : α = α₁
        · subst hα; simp [h1]
        · simp [Pi.single_eq_of_ne hα, hother α hα]
      · right; right; left; refine ⟨α₁, funext fun α ↦ ?_⟩
        by_cases hα : α = α₁
        · subst hα; simp [h2]
        · simp [Pi.single_eq_of_ne hα, hother α hα]
    · push Not at hother; obtain ⟨α₂, hα₂₁, hα₂⟩ := hother
      have hpair : κ α₁ + κ α₂ ≤ 2 :=
        (Finset.add_le_sum (fun α _ ↦ Nat.zero_le (κ α))
          (Finset.mem_univ α₁) (Finset.mem_univ α₂) (Ne.symm hα₂₁)).trans hκ
      have hk1 : κ α₁ = 1 := by omega
      have hk2 : κ α₂ = 1 := by omega
      right; right; right; refine ⟨α₁, α₂, Ne.symm hα₂₁, funext fun α ↦ ?_⟩
      by_cases h1 : α = α₁
      · subst h1; simp [Pi.single_eq_of_ne (Ne.symm hα₂₁), hk1]
      · by_cases h2 : α = α₂
        · subst h2; simp [Pi.single_eq_of_ne h1, hk2]
        · have hsub : (∑ γ ∈ Finset.univ, κ γ) =
              κ α₁ + κ α₂ + ∑ γ ∈ (Finset.univ.erase α₁).erase α₂, κ γ := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α₁),
              ← Finset.add_sum_erase (Finset.univ.erase α₁) _
                (Finset.mem_erase.mpr ⟨hα₂₁, Finset.mem_univ α₂⟩), add_assoc]
          have hleα := Finset.single_le_sum (fun γ _ ↦ Nat.zero_le (κ γ))
            (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ α⟩⟩)
          simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, show κ α = 0 by omega]

private lemma simplexMonomialExpectation_two_distinct {d : ℕ} (hd : 2 ≤ d)
    {α₁ α₂ : Fin d} (hne : α₁ ≠ α₂) :
    simplexMonomialExpectation d (Pi.single α₁ 1 + Pi.single α₂ 1) =
      1 / ((d : ℝ) * ((d : ℝ) + 1)) := by
  rw [simplexMonomialExpectation_def]
  have hsum : (∑ α : Fin d, (Pi.single α₁ 1 + Pi.single α₂ 1 : Fin d → ℕ) α) = 2 := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    have hs1 : (∑ α : Fin d, (Pi.single α₁ 1 : Fin d → ℕ) α) = 1 := by
      rw [Finset.sum_eq_single α₁] <;> simp (config := { contextual := true }) [Pi.single_eq_of_ne]
    have hs2 : (∑ α : Fin d, (Pi.single α₂ 1 : Fin d → ℕ) α) = 1 := by
      rw [Finset.sum_eq_single α₂] <;> simp (config := { contextual := true }) [Pi.single_eq_of_ne]
    rw [hs1, hs2]
  have hprod : (∏ α : Fin d,
      (Nat.factorial ((Pi.single α₁ 1 + Pi.single α₂ 1 : Fin d → ℕ) α) : ℝ)) = 1 := by
    refine Finset.prod_eq_one fun α _ ↦ ?_
    by_cases h1 : α = α₁
    · subst h1; simp [Pi.single_eq_of_ne hne]
    · by_cases h2 : α = α₂
      · subst h2; simp [Pi.single_eq_of_ne h1]
      · simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
  have hsub1 : d - 1 + 2 = d + 1 := by omega
  have hsub2 : d - 1 + 1 = d := by omega
  have hfac : Nat.factorial (d + 1) = (d + 1) * (d * Nat.factorial (d - 1)) := by
    rw [Nat.factorial_succ]; congr 1; conv_lhs => rw [← hsub2]; rw [Nat.factorial_succ, hsub2]
  rw [hprod, mul_one, hsum, hsub1, hfac]; push_cast
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := by exact_mod_cast (by omega : d + 1 ≠ 0)
  have hfac_ne : (Nat.factorial (d - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d - 1))
  field_simp [hd_ne, hd1_ne, hfac_ne]

/-- **Canonical $d$-point simplex $2$-design construction** (Section 3.1): for any $2 \le d$ and
any unitary $W \in \mathcal{U}(d)$ realizing the two-valued circulant matrix with probabilities
`canonicalSimplexTwoDesignOffProb d` and `canonicalSimplexTwoDesignDiagProb d`, the decohered
columns of $W$ in the computational basis form a simplex $2$-design in $\Delta_d$. -/
theorem isSimplexDesign_two_of_twoValuedCirculant_unitary {d : ℕ} (hd : 2 ≤ d)
    {W : Matrix (Fin d) (Fin d) ℂ}
    (hW : ∀ α β, ‖W α β‖ ^ 2 =
      twoValuedCirculantMat d (canonicalSimplexTwoDesignOffProb d)
        (canonicalSimplexTwoDesignDiagProb d) α β) :
    IsSimplexDesign d 2 Finset.univ
      (fun β ↦ decohereState (stdBasisVec d) (matColState W β)) := by
  let a := canonicalSimplexTwoDesignOffProb d
  let b := canonicalSimplexTwoDesignDiagProb d
  have ha : 0 ≤ a := canonicalSimplexTwoDesignOffProb_nonneg hd
  have hb : 0 ≤ b := canonicalSimplexTwoDesignDiagProb_nonneg hd
  have hsum1 : ((d : ℝ) - 1) * a + b = 1 := canonicalSimplexTwoDesign_sum_eq_one hd
  have hsum2 : b ^ 2 + ((d : ℝ) - 1) * a ^ 2 = 2 / ((d : ℝ) + 1) :=
    canonicalSimplexTwoDesign_sum_sq_eq hd
  have hcross : 2 * a * b + ((d : ℝ) - 2) * a ^ 2 = 1 / ((d : ℝ) + 1) :=
    canonicalSimplexTwoDesign_cross_sum_eq hd
  have hp : ∀ β α, decohereState (stdBasisVec d) (matColState W β) α =
      if α = β then b else a := fun β α ↦ by
    rw [decohereState_matColState_stdBasisVec, hW α β, twoValuedCirculantMat_apply]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := by exact_mod_cast (by omega : d + 1 ≠ 0)
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [isSimplexDesign_iff_monomials]
  refine ⟨hne, fun β _ ↦ ProbabilityTheory.isProbDist_iff.mpr ⟨fun α ↦ ?_, ?_⟩, fun κ hκ ↦ ?_⟩
  · rw [hp]; split_ifs <;> assumption
  · simp_rw [hp, eq_comm]
    have hrow := sum_twoValuedCirculant_row (by omega : 1 ≤ d) a b β
    simpa [twoValuedCirculantMat_apply, hsum1] using hrow.symm
  · simp only [Finset.card_univ, Fintype.card_fin]
    rcases sum_nat_le_two_cases κ hκ with h0 | ⟨α₀, rfl⟩ | ⟨α₀, rfl⟩ | ⟨α₁, α₂, hne12, rfl⟩
    · have hκ0 : κ = 0 := funext h0; subst hκ0
      rw [simplexMonomialExpectation_def]
      simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_zero, add_zero,
        Nat.factorial_zero, Nat.cast_one]
      have hfac_ne : (Nat.factorial (d - 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d - 1))
      rw [one_div_mul_cancel hd_ne, div_self hfac_ne]
    · rw [simplexMonomialExpectation_single_one α₀]
      simp_rw [prod_pow_single, pow_one, hp _ α₀]
      have hcol : (∑ β : Fin d, (if α₀ = β then b else a)) = 1 := by
        have h := sum_twoValuedCirculant_col (by omega : 1 ≤ d) a b α₀
        have hcongr : ∀ β ∈ Finset.univ, (if α₀ = β then b else a) =
            twoValuedCirculantMat d a b β α₀ := fun β _ ↦ by
          rw [twoValuedCirculantMat_apply]; simp [eq_comm]
        rw [Finset.sum_congr rfl hcongr, h, hsum1]
      rw [hcol, mul_one]
    · rw [simplexMonomialExpectation_single_two α₀]
      simp_rw [prod_pow_single, hp _ α₀]
      have hcol2 : (∑ β : Fin d, (if α₀ = β then b else a) ^ 2) =
          b ^ 2 + ((d : ℝ) - 1) * a ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α₀)]
        simp only [↓reduceIte]
        have hoff : (∑ β ∈ Finset.univ.erase α₀, (if α₀ = β then b else a) ^ 2) =
            ((d : ℝ) - 1) * a ^ 2 := by
          have hcongr : ∀ β ∈ Finset.univ.erase α₀, (if α₀ = β then b else a) ^ 2 = a ^ 2 :=
            fun β hβ ↦ by simp [Ne.symm (Finset.ne_of_mem_erase hβ)]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ α₀), Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        rw [hoff]
      rw [hcol2, hsum2]; field_simp [hd_ne, hd1_ne]
    · rw [simplexMonomialExpectation_two_distinct hd hne12]
      simp_rw [prod_pow_single_add_single _ hne12, hp _ α₁, hp _ α₂]
      let s1 := (Finset.univ : Finset (Fin d)).erase α₁
      let s2 := s1.erase α₂
      have hα₂s1 : α₂ ∈ s1 := Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ α₂⟩
      have hcol12 : (∑ β : Fin d, (if α₁ = β then b else a) * (if α₂ = β then b else a)) =
          2 * a * b + ((d : ℝ) - 2) * a ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α₁),
          ← Finset.add_sum_erase s1 _ hα₂s1]
        have h1 : (if α₁ = α₁ then b else a) * (if α₂ = α₁ then b else a) = b * a := by
          simp [hne12.symm]
        have h2 : (if α₁ = α₂ then b else a) * (if α₂ = α₂ then b else a) = a * b := by
          simp [hne12]
        have hrest : (∑ β ∈ s2, (if α₁ = β then b else a) * (if α₂ = β then b else a)) =
            ((d : ℝ) - 2) * a ^ 2 := by
          have hcongr : ∀ β ∈ s2,
              (if α₁ = β then b else a) * (if α₂ = β then b else a) = a ^ 2 := fun β hβ ↦ by
            have hβ₂ : β ≠ α₂ := (Finset.mem_erase.mp hβ).1
            have hβ₁ : β ≠ α₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hβ).2).1
            simp [Ne.symm hβ₁, Ne.symm hβ₂, sq]
          have hcard : s2.card = d - 2 := by
            rw [Finset.card_erase_of_mem hα₂s1, Finset.card_erase_of_mem (Finset.mem_univ α₁),
              Finset.card_univ, Fintype.card_fin]; omega
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard, nsmul_eq_mul,
            Nat.cast_sub hd, Nat.cast_ofNat]
        rw [h1, h2, hrest]; ring
      rw [hcol12, hcross]; field_simp [hd_ne, hd1_ne]

/-- Witness at $d = 3$ showing that the expressions
$a = \frac{-d + \sqrt{d + 1} + 1}{d\sqrt{d + 1}}$ and $b = \frac{1}{d - \sqrt{d + 1} + 1}$
printed in Section 3.1 of `arXiv:2404.18847v1` fail the bistochasticity condition
$(d - 1)a + b = 1$ (giving $2 \cdot 0 + \tfrac{1}{2} = \tfrac{1}{2} \ne 1$). -/
theorem printed_amplitudes_not_sum_one_dim_three :
    let d : ℕ := 3
    let a : ℝ := (-(d : ℝ) + Real.sqrt ((d : ℝ) + 1) + 1) / ((d : ℝ) * Real.sqrt ((d : ℝ) + 1))
    let b : ℝ := 1 / ((d : ℝ) - Real.sqrt ((d : ℝ) + 1) + 1)
    ((d : ℝ) - 1) * a + b ≠ 1 := by
  dsimp only
  have hsqrt : Real.sqrt (((3 : ℕ) : ℝ) + 1) = 2 := by
    rw [show ((3 : ℕ) : ℝ) + 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]; norm_num

end CanonicalSimplexDesign

/-! ### 3. Difference-Set Cyclic $1$- and $2$-Design Construction (Theorem 18, Appendix E) -/

section DifferenceSetCyclicDesigns

/-- The diagonal phase matrix $\Lambda = \mathrm{diag}(e^{2\pi i N_\alpha / (k + 1)})$
associated to $N : \mathrm{Fin}\,d \to \mathbb{Z}_{k + 1}$ (Theorem 18, Appendix E). -/
noncomputable def cyclicPhaseDiag (d k : ℕ) (N : Fin d → ZMod (k + 1)) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun α ↦
    Complex.exp (Complex.I * (2 * Real.pi * ((N α).val : ℝ) / ((k + 1 : ℕ) : ℝ)))

/-- Definitional unfolding of `cyclicPhaseDiag`. -/
lemma cyclicPhaseDiag_def (d k : ℕ) (N : Fin d → ZMod (k + 1)) :
    cyclicPhaseDiag d k N = Matrix.diagonal fun α ↦
      Complex.exp (Complex.I * (2 * Real.pi * ((N α).val : ℝ) / ((k + 1 : ℕ) : ℝ))) := by rfl

/-- Entry evaluation of `cyclicPhaseDiag`. -/
@[simp, grind =] lemma cyclicPhaseDiag_apply (d k : ℕ) (N : Fin d → ZMod (k + 1))
    (α β : Fin d) :
    cyclicPhaseDiag d k N α β = if α = β then
      Complex.exp (Complex.I * (2 * Real.pi * ((N α).val : ℝ) / ((k + 1 : ℕ) : ℝ)))
    else 0 := by
  rw [cyclicPhaseDiag_def, Matrix.diagonal_apply]

/-- The unitary operator $U = V \Lambda V^\dagger$ with eigenbasis $V$ and phase exponents
$N : \mathrm{Fin}\,d \to \mathbb{Z}_{k + 1}$ (Theorem 18). -/
noncomputable def cyclicDesignFromDiffSet (d k : ℕ) (V : Matrix (Fin d) (Fin d) ℂ)
    (N : Fin d → ZMod (k + 1)) : Matrix (Fin d) (Fin d) ℂ :=
  V * cyclicPhaseDiag d k N * Vᴴ

/-- Definitional unfolding of `cyclicDesignFromDiffSet`. -/
lemma cyclicDesignFromDiffSet_def (d k : ℕ) (V : Matrix (Fin d) (Fin d) ℂ)
    (N : Fin d → ZMod (k + 1)) :
    cyclicDesignFromDiffSet d k V N = V * cyclicPhaseDiag d k N * Vᴴ := by rfl

private def finToZMod (k : ℕ) (n : Fin (k + 1)) : ZMod (k + 1) :=
  ((n : ℕ) : ZMod (k + 1))

private noncomputable def rootOfUnityZMod (k : ℕ) (r : ZMod (k + 1)) : ℂ :=
  Complex.exp (Complex.I * (2 * Real.pi * (r.val : ℝ) / ((k + 1 : ℕ) : ℝ)))

private lemma rootOfUnityZMod_intCast (k : ℕ) (z : ℤ) :
    Complex.exp (Complex.I * (2 * Real.pi * (z : ℝ) / ((k + 1 : ℕ) : ℝ))) =
      rootOfUnityZMod k (z : ZMod (k + 1)) := by
  have hdvd : ((k + 1 : ℕ) : ℤ) ∣ z - ((z : ZMod (k + 1)).val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
      ZMod.natCast_zmod_val, sub_self]
  rcases hdvd with ⟨q, hq⟩
  have hzk : (z : ℝ) = ((z : ZMod (k + 1)).val : ℝ) + ((k + 1 : ℕ) : ℝ) * (q : ℝ) := by
    exact_mod_cast (show z = ((z : ZMod (k + 1)).val : ℤ) + ((k + 1 : ℕ) : ℤ) * q by linarith)
  have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hreal : (2 * Real.pi * (z : ℝ) / ((k + 1 : ℕ) : ℝ) : ℝ) =
      2 * Real.pi * ((z : ZMod (k + 1)).val : ℝ) / ((k + 1 : ℕ) : ℝ) +
        (q : ℝ) * (2 * Real.pi) := by
    rw [hzk]; field_simp [hk_ne]
  have hsplit : Complex.I * (2 * Real.pi * (z : ℝ) / ((k + 1 : ℕ) : ℝ)) =
      Complex.I * (2 * Real.pi * ((z : ZMod (k + 1)).val : ℝ) / ((k + 1 : ℕ) : ℝ)) +
        (q : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    have hrc := congrArg (fun x : ℝ ↦ Complex.I * (x : ℂ)) hreal
    push_cast at hrc ⊢
    linear_combination hrc
  rw [rootOfUnityZMod, hsplit, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I,
    one_zpow, mul_one]

private lemma rootOfUnityZMod_pow (k : ℕ) (r : ZMod (k + 1)) (m : ℕ) :
    (rootOfUnityZMod k r) ^ m = rootOfUnityZMod k ((m : ZMod (k + 1)) * r) := by
  rw [rootOfUnityZMod, ← Complex.exp_nat_mul]
  have hm : (m : ℂ) * (Complex.I * (2 * Real.pi * (r.val : ℝ) / ((k + 1 : ℕ) : ℝ))) =
      Complex.I * (2 * Real.pi * (((m : ℤ) * (r.val : ℤ) : ℤ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    push_cast; ring
  rw [hm, rootOfUnityZMod_intCast]
  congr 1; rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma rootOfUnityZMod_mul (k : ℕ) (a b : ZMod (k + 1)) :
    rootOfUnityZMod k a * rootOfUnityZMod k b = rootOfUnityZMod k (a + b) := by
  rw [rootOfUnityZMod, rootOfUnityZMod, ← Complex.exp_add]
  have hab : Complex.I * (2 * Real.pi * (a.val : ℝ) / ((k + 1 : ℕ) : ℝ)) +
      Complex.I * (2 * Real.pi * (b.val : ℝ) / ((k + 1 : ℕ) : ℝ)) =
      Complex.I * (2 * Real.pi * (((a.val : ℤ) + (b.val : ℤ) : ℤ) : ℝ) /
        ((k + 1 : ℕ) : ℝ)) := by
    push_cast; ring
  rw [hab, rootOfUnityZMod_intCast]
  congr 1

private lemma rootOfUnityZMod_conj (k : ℕ) (r : ZMod (k + 1)) :
    star (rootOfUnityZMod k r) = rootOfUnityZMod k (-r) := by
  have h1 : rootOfUnityZMod k r * star (rootOfUnityZMod k r) = 1 := by
    rw [mul_star_self_c, rootOfUnityZMod]
    have hcomm : Complex.I * (2 * Real.pi * (r.val : ℝ) / ((k + 1 : ℕ) : ℝ)) =
        ((2 * Real.pi * (r.val : ℝ) / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hcomm, Complex.norm_exp_ofReal_mul_I]; simp
  have h2 : rootOfUnityZMod k r * rootOfUnityZMod k (-r) = 1 := by
    rw [rootOfUnityZMod_mul, add_neg_cancel]; simp [rootOfUnityZMod]
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) (h1.trans h2.symm)

private lemma sum_range_rootOfUnityZMod (k : ℕ) (r : ZMod (k + 1)) :
    (∑ m ∈ Finset.range (k + 1), (rootOfUnityZMod k r) ^ m) =
      if r = 0 then ((k + 1 : ℕ) : ℂ) else 0 := by
  by_cases hr : r = 0
  · subst hr; simp only [↓reduceIte]
    have h1 : rootOfUnityZMod k 0 = 1 := by simp [rootOfUnityZMod]
    simp [h1]
  · simp only [hr, ↓reduceIte]
    have hne1 : rootOfUnityZMod k r ≠ 1 := by
      intro heq
      rw [rootOfUnityZMod, Complex.exp_eq_one_iff] at heq
      rcases heq with ⟨n, hn⟩
      have hcomm : ((2 * Real.pi * (r.val : ℝ) / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I =
          ((n : ℝ) * (2 * Real.pi) : ℝ) * Complex.I := by
        calc ((2 * Real.pi * (r.val : ℝ) / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I
            = Complex.I * (2 * Real.pi * (r.val : ℝ) / ((k + 1 : ℕ) : ℝ)) := by push_cast; ring
          _ = (n : ℂ) * (2 * ↑Real.pi * Complex.I) := hn
          _ = ((n : ℝ) * (2 * Real.pi) : ℝ) * Complex.I := by push_cast; ring
      have him := congrArg Complex.im hcomm
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, zero_mul, add_zero] at him
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hval_ne0 : ZMod.val r ≠ 0 := fun h0 ↦ hr (ZMod.val_injective (k + 1) (by simpa using h0))
      have hval_pos : (0 : ℝ) < (r.val : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hval_ne0)
      have hval_lt : (r.val : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (ZMod.val_lt r)
      have hn_eq : (n : ℝ) = (r.val : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        have h2pi : 2 * Real.pi ≠ 0 := by linarith [Real.pi_pos]
        field_simp [h2pi, hk_pos.ne'] at him ⊢; linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := by rw [hn_eq]; exact div_pos hval_pos hk_pos
      have hn_lt : (n : ℝ) < 1 := by rw [hn_eq]; exact (div_lt_one hk_pos).mpr hval_lt
      have hn_gt0 : (0 : ℤ) < n := Int.cast_pos.mp hn_pos
      have hn_lt1 : n < (1 : ℤ) := Int.cast_lt.mp (by simpa using hn_lt)
      omega
    rw [geom_sum_eq hne1, rootOfUnityZMod_pow, ZMod.natCast_self, zero_mul]
    have h0 : rootOfUnityZMod k 0 = 1 := by simp [rootOfUnityZMod]
    rw [h0, sub_self, zero_div]

private lemma sum_fin_rootOfUnityZMod_sub (k : ℕ) (r : ZMod (k + 1)) :
    (∑ n : Fin (k + 1), ∑ n' : Fin (k + 1),
      rootOfUnityZMod k ((finToZMod k n' - finToZMod k n) * r)) =
      if r = 0 then ((k + 1 : ℕ) : ℂ) ^ 2 else 0 := by
  have hinner : ∀ n : Fin (k + 1),
      (∑ n' : Fin (k + 1),
        rootOfUnityZMod k ((finToZMod k n' - finToZMod k n) * r)) =
        if r = 0 then ((k + 1 : ℕ) : ℂ) else 0 := fun n ↦ by
    let e : Fin (k + 1) ≃ Fin (k + 1) :=
      (ZMod.finEquiv (k + 1)).toEquiv.trans
        ((Equiv.subRight (finToZMod k n)).trans (ZMod.finEquiv (k + 1)).toEquiv.symm)
    have hbij : (∑ n' : Fin (k + 1),
          rootOfUnityZMod k ((finToZMod k n' - finToZMod k n) * r)) =
        ∑ m : Fin (k + 1), (rootOfUnityZMod k r) ^ (m : ℕ) := by
      refine Fintype.sum_equiv e _ _ fun n' ↦ ?_
      rw [rootOfUnityZMod_pow]
      have hfin : ∀ x : Fin (k + 1), finToZMod k x = ZMod.finEquiv (k + 1) x := fun x ↦ by
        rw [finToZMod, ZMod.finEquiv]
        exact Fin.cast_val_eq_self x
      have he : finToZMod k (e n') = finToZMod k n' - finToZMod k n := by
        simp only [e, Equiv.coe_trans, Function.comp_apply, Equiv.subRight_apply,
          RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, hfin]
        exact (ZMod.finEquiv (k + 1)).apply_symm_apply _
      exact congrArg (fun x ↦ rootOfUnityZMod k (x * r)) he.symm
    rw [hbij, Fin.sum_univ_eq_sum_range, sum_range_rootOfUnityZMod]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  split_ifs <;> ring

private lemma cyclicPhaseDiag_mem_unitaryGroup (d k : ℕ) (N : Fin d → ZMod (k + 1)) :
    cyclicPhaseDiag d k N ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, cyclicPhaseDiag_def,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext α β
  rw [Matrix.diagonal_apply, Pi.star_apply, Matrix.one_apply]
  by_cases hαβ : α = β
  · subst hαβ; simp only [↓reduceIte]
    change rootOfUnityZMod k (N α) * star (rootOfUnityZMod k (N α)) = 1
    rw [rootOfUnityZMod_conj, rootOfUnityZMod_mul, add_neg_cancel]
    simp [rootOfUnityZMod]
  · simp [hαβ]

/-- `cyclicDesignFromDiffSet d k V N` is unitary whenever $V \in \mathcal{U}(d)$. -/
theorem cyclicDesignFromDiffSet_mem_unitaryGroup {d k : ℕ} {V : Matrix (Fin d) (Fin d) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ) (N : Fin d → ZMod (k + 1)) :
    cyclicDesignFromDiffSet d k V N ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [cyclicDesignFromDiffSet_def]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hV (cyclicPhaseDiag_mem_unitaryGroup d k N))
    (Unitary.star_mem hV)

private lemma cyclicDesignFromDiffSet_pow {d k : ℕ} {V : Matrix (Fin d) (Fin d) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ) (N : Fin d → ZMod (k + 1)) (m : ℕ) :
    (cyclicDesignFromDiffSet d k V N) ^ m = V * (cyclicPhaseDiag d k N) ^ m * Vᴴ := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.mul_one, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.mp hV]
  | succ m ih =>
    rw [pow_succ, ih, cyclicDesignFromDiffSet_def, pow_succ]
    have hV' : Vᴴ * V = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hV
    calc V * cyclicPhaseDiag d k N ^ m * Vᴴ * (V * cyclicPhaseDiag d k N * Vᴴ)
        = V * cyclicPhaseDiag d k N ^ m * (Vᴴ * V) * cyclicPhaseDiag d k N * Vᴴ := by
          simp only [Matrix.mul_assoc]
      _ = V * (cyclicPhaseDiag d k N ^ m * cyclicPhaseDiag d k N) * Vᴴ := by
          rw [hV', Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- **Observation 19** (Section 3.1 of `arXiv:2404.18847v1`): for $U = V \Lambda V^\dagger$ with
eigenphases $\frac{2\pi}{k+1} N_\alpha$, we have $U^{k+1} = \mathbb{I}_d$. -/
theorem cyclicDesignFromDiffSet_pow_succ_eq_one {d k : ℕ} {V : Matrix (Fin d) (Fin d) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ) (N : Fin d → ZMod (k + 1)) :
    (cyclicDesignFromDiffSet d k V N) ^ (k + 1) = 1 := by
  rw [cyclicDesignFromDiffSet_pow hV N (k + 1), cyclicPhaseDiag_def, Matrix.diagonal_pow]
  have hdiag : Matrix.diagonal
      ((fun α : Fin d ↦
        Complex.exp (Complex.I * (2 * Real.pi * ((N α).val : ℝ) / ((k + 1 : ℕ) : ℝ)))) ^
        (k + 1)) = 1 := by
    ext α β
    rw [Matrix.diagonal_apply, Pi.pow_apply, Matrix.one_apply]
    by_cases hαβ : α = β
    · subst hαβ; simp only [↓reduceIte]
      change (rootOfUnityZMod k (N α)) ^ (k + 1) = 1
      rw [rootOfUnityZMod_pow, ZMod.natCast_self, zero_mul]
      simp [rootOfUnityZMod]
    · simp [hαβ]
  rw [hdiag, Matrix.mul_one, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hV]

private lemma mul_diagonal_mul_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (w : Fin d → ℂ)
    (B : Matrix (Fin d) (Fin d) ℂ) (β β' : Fin d) :
    (A * Matrix.diagonal w * B) β β' = ∑ α : Fin d, A β α * w α * B α β' := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Matrix.mul_diagonal]

private lemma star_rootOfUnityZMod_pow_mul (k : ℕ) (r : ZMod (k + 1)) (n n' : Fin (k + 1)) :
    star ((rootOfUnityZMod k r) ^ (n : ℕ)) * (rootOfUnityZMod k r) ^ (n' : ℕ) =
      rootOfUnityZMod k ((finToZMod k n' - finToZMod k n) * r) := by
  rw [rootOfUnityZMod_pow, rootOfUnityZMod_pow, rootOfUnityZMod_conj, rootOfUnityZMod_mul]
  congr 1; simp only [finToZMod]; ring

private lemma inner_cyclicDesignFromDiffSet {d k : ℕ} {V : Matrix (Fin d) (Fin d) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ) (N : Fin d → ZMod (k + 1))
    (n n' : Fin (k + 1)) (β β' : Fin d) :
    ⟪cyclicMeasurementVectors d k (cyclicDesignFromDiffSet d k V N) (n, β),
      cyclicMeasurementVectors d k (cyclicDesignFromDiffSet d k V N) (n', β')⟫_ℂ =
      ∑ α : Fin d, V β α *
        rootOfUnityZMod k ((finToZMod k n' - finToZMod k n) * N α) * star (V β' α) := by
  rw [cyclicMeasurementVectors_apply, cyclicMeasurementVectors_apply, inner_matColState,
    cyclicDesignFromDiffSet_pow hV N (n : ℕ), cyclicDesignFromDiffSet_pow hV N (n' : ℕ),
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hV' : Vᴴ * V = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hV
  have hprod : V * ((cyclicPhaseDiag d k N ^ (n : ℕ))ᴴ * Vᴴ) *
      (V * cyclicPhaseDiag d k N ^ (n' : ℕ) * Vᴴ) =
      V * ((cyclicPhaseDiag d k N ^ (n : ℕ))ᴴ * cyclicPhaseDiag d k N ^ (n' : ℕ)) * Vᴴ := by
    calc V * ((cyclicPhaseDiag d k N ^ (n : ℕ))ᴴ * Vᴴ) *
          (V * cyclicPhaseDiag d k N ^ (n' : ℕ) * Vᴴ)
        = V * ((cyclicPhaseDiag d k N ^ (n : ℕ))ᴴ * ((Vᴴ * V) * cyclicPhaseDiag d k N ^ (n' : ℕ))) *
            Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * ((cyclicPhaseDiag d k N ^ (n : ℕ))ᴴ * cyclicPhaseDiag d k N ^ (n' : ℕ)) * Vᴴ := by
          rw [hV', Matrix.one_mul]
  rw [hprod, cyclicPhaseDiag_def, Matrix.diagonal_pow, Matrix.diagonal_pow,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, mul_diagonal_mul_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [Matrix.conjTranspose_apply, Pi.star_apply, Pi.pow_apply]
  rw [mul_assoc, ← mul_assoc (V β α)]
  change V β α * (star ((rootOfUnityZMod k (N α)) ^ (n : ℕ)) *
      (rootOfUnityZMod k (N α)) ^ (n' : ℕ)) * star (V β' α) =
    V β α * rootOfUnityZMod k ((finToZMod k n' - finToZMod k n) * N α) * star (V β' α)
  rw [star_rootOfUnityZMod_pow_mul]

/-- **Appendix E (Eq. (E5))**: for $d \ge 1$, any unitary $V \in \mathcal{U}(d)$, and any
injective phase assignment $N : \mathrm{Fin}\,d \to \mathbb{Z}_{k + 1}$, the cyclic ensemble
generated by $U = V \Lambda V^\dagger$ is a complex projective $1$-design. -/
theorem isCyclicDesign_one_of_injective_phases {d k : ℕ} (hd : 1 ≤ d)
    {V : Matrix (Fin d) (Fin d) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ)
    {N : Fin d → ZMod (k + 1)} (hN : Function.Injective N) :
    IsCyclicDesign d k 1 (cyclicDesignFromDiffSet d k V N) := by
  let U := cyclicDesignFromDiffSet d k V N
  rw [isCyclicDesign_iff_welchBound_eq hd U]
  refine ⟨cyclicDesignFromDiffSet_mem_unitaryGroup hV N, Complex.ofReal_injective ?_⟩
  rw [framePotential_def, welchBound_def, show d + 1 - 1 = d by omega, Nat.choose_one_right,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow,
    Complex.ofReal_sum, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Complex.ofReal_sum]
  have htermC : ∀ n n' : Fin (k + 1), ∀ β β' : Fin d,
      ((‖⟪cyclicMeasurementVectors d k U (n, β),
        cyclicMeasurementVectors d k U (n', β')⟫_ℂ‖ ^ (2 * 1) : ℝ) : ℂ) =
      ∑ α : Fin d, ∑ α' : Fin d,
        rootOfUnityZMod k ((finToZMod k n' - finToZMod k n) * (N α - N α')) *
          (V β α * star (V β' α) * star (V β α') * V β' α') := fun n n' β β' ↦ by
    rw [show 2 * 1 = 2 from rfl, ← mul_star_self_c, inner_cyclicDesignFromDiffSet hV N n n' β β',
      star_sum, Finset.sum_mul]
    refine Finset.sum_congr (M := ℂ) rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr (M := ℂ) rfl fun α' _ ↦ ?_
    simp only [star_mul', star_star, rootOfUnityZMod_conj]
    have hphase : rootOfUnityZMod k ((finToZMod k n' - finToZMod k n) * N α) *
        rootOfUnityZMod k (-((finToZMod k n' - finToZMod k n) * N α')) =
        rootOfUnityZMod k ((finToZMod k n' - finToZMod k n) * (N α - N α')) := by
      rw [rootOfUnityZMod_mul]; congr 1; ring
    rw [← hphase]; ring
  simp_rw [htermC]
  let e1 : ((((Fin (k + 1) × Fin d) × Fin (k + 1)) × Fin d) × Fin d) × Fin d ≃
      ((((Fin d × Fin d) × Fin (k + 1)) × Fin (k + 1)) × Fin d) × Fin d :=
    { toFun := fun x ↦
        (((((x.1.2, x.2), x.1.1.1.1.1), x.1.1.1.2), x.1.1.1.1.2), x.1.1.2),
      invFun := fun y ↦
        (((((y.1.1.1.2, y.1.2), y.1.1.2), y.2), y.1.1.1.1.1), y.1.1.1.1.2),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hreord : (∑ n : Fin (k + 1), ∑ β : Fin d, ∑ n' : Fin (k + 1), ∑ β' : Fin d,
        ∑ α : Fin d, ∑ α' : Fin d,
          rootOfUnityZMod k ((finToZMod k n' - finToZMod k n) * (N α - N α')) *
            (V β α * star (V β' α) * star (V β α') * V β' α')) =
      ∑ α : Fin d, ∑ α' : Fin d,
        (∑ n : Fin (k + 1), ∑ n' : Fin (k + 1),
          rootOfUnityZMod k ((finToZMod k n' - finToZMod k n) * (N α - N α'))) *
        (∑ β : Fin d, ∑ β' : Fin d, V β α * star (V β' α) * star (V β α') * V β' α') := by
    have hrhs : (∑ α : Fin d, ∑ α' : Fin d,
          (∑ n : Fin (k + 1), ∑ n' : Fin (k + 1),
            rootOfUnityZMod k ((finToZMod k n' - finToZMod k n) * (N α - N α'))) *
          (∑ β : Fin d, ∑ β' : Fin d, V β α * star (V β' α) * star (V β α') * V β' α')) =
        ∑ α : Fin d, ∑ α' : Fin d, ∑ n : Fin (k + 1), ∑ n' : Fin (k + 1),
          ∑ β : Fin d, ∑ β' : Fin d,
            rootOfUnityZMod k ((finToZMod k n' - finToZMod k n) * (N α - N α')) *
              (V β α * star (V β' α) * star (V β α') * V β' α') := by
      refine Finset.sum_congr (M := ℂ) rfl fun α _ ↦ Finset.sum_congr (M := ℂ) rfl fun α' _ ↦ ?_
      simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [hrhs]
    iterate 10 rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv e1 _ _ (fun _ ↦ rfl)
  have hreord' : (∑ x, ∑ x_1, ∑ x_2, ∑ x_3, ∑ α, ∑ α',
        rootOfUnityZMod k ((finToZMod k x_2 - finToZMod k x) * (N α - N α')) *
          (V x_1 α * star (V x_3 α) * star (V x_1 α') * V x_3 α')) = _ := hreord
  rw [hreord']; simp_rw [sum_fin_rootOfUnityZMod_sub]
  have hcol_norm : ∀ α : Fin d, (∑ β : Fin d, V β α * star (V β α)) = 1 := fun α ↦ by
    have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M α α)
      (Matrix.mem_unitaryGroup_iff'.mp hV)
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply, mul_comm] using h
  have hdiag : (∑ α : Fin d, ∑ α' : Fin d,
        (if N α - N α' = 0 then ((k + 1 : ℕ) : ℂ) ^ 2 else 0) *
          (∑ β : Fin d, ∑ β' : Fin d, V β α * star (V β' α) * star (V β α') * V β' α')) =
      ((k + 1 : ℕ) : ℂ) ^ 2 * (d : ℂ) := by
    have hinner : ∀ α ∈ Finset.univ, (∑ α' : Fin d,
        (if N α - N α' = 0 then ((k + 1 : ℕ) : ℂ) ^ 2 else 0) *
          (∑ β : Fin d, ∑ β' : Fin d, V β α * star (V β' α) * star (V β α') * V β' α')) =
        ((k + 1 : ℕ) : ℂ) ^ 2 := fun α _ ↦ by
      rw [Finset.sum_eq_single α]
      · simp only [sub_self, ↓reduceIte]
        have hββ' : (∑ β : Fin d, ∑ β' : Fin d,
            V β α * star (V β' α) * star (V β α) * V β' α) = 1 := by
          have hfact : ∀ β ∈ Finset.univ,
              (∑ β' : Fin d, V β α * star (V β' α) * star (V β α) * V β' α) =
              (V β α * star (V β α)) * (∑ β' : Fin d, V β' α * star (V β' α)) := fun β _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β' _ ↦ by ring
          rw [Finset.sum_congr rfl hfact, ← Finset.sum_mul, hcol_norm α, mul_one]
        rw [hββ', mul_one]
      · intro α' _ hα'α
        have hne : N α - N α' ≠ 0 := fun h0 ↦ hα'α.symm (hN (sub_eq_zero.mp h0))
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ α) hmem
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_comm]
  rw [hdiag]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have hk_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp [hk_ne, hd_ne]

private lemma decohereState_conjTranspose_matColState {d : ℕ} (V : Matrix (Fin d) (Fin d) ℂ)
    (β α : Fin d) :
    decohereState (stdBasisVec d) (matColState Vᴴ β) α = ‖V β α‖ ^ 2 := by
  rw [decohereState_matColState_stdBasisVec, Matrix.conjTranspose_apply, norm_star]

private lemma sum_sidon_quad {k d : ℕ} {N : Fin d → ZMod (k + 1)}
    (hDiff : IsLambdaOneDifferenceSet (k + 1) d N) (c : ℂ) (f : Fin d → Fin d → ℂ)
    (α ν : Fin d) :
    (∑ α' : Fin d, ∑ ν' : Fin d,
      (if N α + N ν - N α' - N ν' = 0 then c else 0) * f α' ν') =
      c * if α = ν then f α α else f α ν + f ν α := by
  have hsidon : ∀ α' ν' : Fin d,
      N α + N ν - N α' - N ν' = 0 ↔ (α = α' ∧ ν = ν') ∨ (α = ν' ∧ ν = α') := fun α' ν' ↦ by
    rw [sub_sub, sub_eq_zero]
    exact ⟨(isLambdaOneDifferenceSet_iff (k + 1) d N).mp hDiff |>.2 α ν α' ν',
      by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring⟩
  by_cases hαν : α = ν
  · subst hαν; simp only [↓reduceIte]
    rw [Finset.sum_eq_single α]
    · rw [Finset.sum_eq_single α]
      · have h0 : N α + N α - N α - N α = 0 := by ring
        simp only [h0, ↓reduceIte]
      · intro ν' _ hν'α
        have hne : N α + N α - N α - N ν' ≠ 0 := fun h0 ↦ by
          rcases (hsidon α ν').mp h0 with ⟨_, h⟩ | ⟨h, _⟩ <;> exact hν'α h.symm
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ α) hmem
    · intro α' _ hα'α
      refine Finset.sum_eq_zero fun ν' _ ↦ ?_
      have hne : N α + N α - N α' - N ν' ≠ 0 := fun h0 ↦ by
        rcases (hsidon α' ν').mp h0 with ⟨h, _⟩ | ⟨_, h⟩ <;> exact hα'α h.symm
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ α) hmem
  · simp only [hαν, ↓reduceIte]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α),
      ← Finset.add_sum_erase (Finset.univ.erase α) _
        (Finset.mem_erase.mpr ⟨Ne.symm hαν, Finset.mem_univ ν⟩)]
    have hα_sum : (∑ ν' : Fin d,
        (if N α + N ν - N α - N ν' = 0 then c else 0) * f α ν') = c * f α ν := by
      rw [Finset.sum_eq_single ν]
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((hsidon α ν).mpr (Or.inl ⟨rfl, rfl⟩)) h)]
      · intro ν' _ hν'ν
        have hne : N α + N ν - N α - N ν' ≠ 0 := fun h0 ↦ by
          rcases (hsidon α ν').mp h0 with ⟨_, h⟩ | ⟨_, h2⟩
          · exact hν'ν h.symm
          · exact hαν h2.symm
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ ν) hmem
    have hν_sum : (∑ ν' : Fin d,
        (if N α + N ν - N ν - N ν' = 0 then c else 0) * f ν ν') = c * f ν α := by
      rw [Finset.sum_eq_single α]
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((hsidon ν α).mpr (Or.inr ⟨rfl, rfl⟩)) h)]
      · intro ν' _ hν'α
        have hne : N α + N ν - N ν - N ν' ≠ 0 := fun h0 ↦ by
          rcases (hsidon ν ν').mp h0 with ⟨h, _⟩ | ⟨h, _⟩
          · exact hαν h
          · exact hν'α h.symm
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ α) hmem
    have hrest_sum : (∑ α' ∈ (Finset.univ.erase α).erase ν, ∑ ν' : Fin d,
        (if N α + N ν - N α' - N ν' = 0 then c else 0) * f α' ν') = 0 := by
      refine Finset.sum_eq_zero fun α' hα' ↦ Finset.sum_eq_zero fun ν' _ ↦ ?_
      have hα'ν : α' ≠ ν := (Finset.mem_erase.mp hα').1
      have hα'α : α' ≠ α := (Finset.mem_erase.mp (Finset.mem_erase.mp hα').2).1
      have hne : N α + N ν - N α' - N ν' ≠ 0 := fun h0 ↦ by
        rcases (hsidon α' ν').mp h0 with ⟨h, _⟩ | ⟨_, h⟩
        · exact hα'α h.symm
        · exact hα'ν h.symm
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul]
    rw [hα_sum, hν_sum, hrest_sum, add_zero, mul_add]

/-- **Theorem 18** (`thm:cyclic_construction` of `arXiv:2404.18847v1`): if $d \ge 1$,
$V \in \mathcal{U}(d)$ has columns $V^\dagger$ decohering to a simplex $2$-design in $\Delta_d$,
and $N : \mathrm{Fin}\,d \to \mathbb{Z}_{k + 1}$ is a $\lambda = 1$ modular difference set,
then $U = V \Lambda V^\dagger$ generates a cyclic $2$-design of order $k$. -/
theorem isCyclicDesign_two_of_diffSet {d k : ℕ} (hd : 1 ≤ d)
    {V : Matrix (Fin d) (Fin d) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hSimp : IsSimplexDesign d 2 Finset.univ
      (fun β ↦ decohereState (stdBasisVec d) (matColState Vᴴ β)))
    {N : Fin d → ZMod (k + 1)} (hDiff : IsLambdaOneDifferenceSet (k + 1) d N) :
    IsCyclicDesign d k 2 (cyclicDesignFromDiffSet d k V N) := by
  let U := cyclicDesignFromDiffSet d k V N
  rw [isCyclicDesign_iff_welchBound_eq hd U]
  refine ⟨cyclicDesignFromDiffSet_mem_unitaryGroup hV N, Complex.ofReal_injective ?_⟩
  let p : Fin d → Fin d → ℝ := fun β ↦ decohereState (stdBasisVec d) (matColState Vᴴ β)
  have hp_norm : ∀ β α : Fin d, ((p β α : ℝ) : ℂ) = V β α * star (V β α) := fun β α ↦ by
    change ((decohereState (stdBasisVec d) (matColState Vᴴ β) α : ℝ) : ℂ) = _
    rw [decohereState_conjTranspose_matColState, ← mul_star_self_c]
  have hmon := (isSimplexDesign_iff_monomials d 2 Finset.univ p).mp hSimp
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := by exact_mod_cast (by omega : d + 1 ≠ 0)
  have hsum_sq : ∀ α : Fin d, (∑ β : Fin d, ((p β α : ℝ) : ℂ) ^ 2) =
      ((2 / ((d : ℝ) + 1) : ℝ) : ℂ) := fun α ↦ by
    have h2 := hmon.2.2 (Pi.single α 2) (by
      rw [Finset.sum_eq_single α] <;> simp (config := { contextual := true }) [Pi.single_eq_of_ne])
    rw [simplexMonomialExpectation_single_two α] at h2
    simp only [Finset.card_univ, Fintype.card_fin, prod_pow_single] at h2
    have hreal : (∑ β : Fin d, p β α ^ 2) = 2 / ((d : ℝ) + 1) := by
      have hmul := congrArg ((d : ℝ) * ·) h2
      field_simp [hd_ne, hd1_ne] at hmul ⊢; linarith
    exact_mod_cast hreal
  have hsum_cross : ∀ α ν : Fin d, α ≠ ν →
      (∑ β : Fin d, ((p β α : ℝ) : ℂ) * ((p β ν : ℝ) : ℂ)) =
        ((1 / ((d : ℝ) + 1) : ℝ) : ℂ) := fun α ν hαν ↦ by
    have h2 := hmon.2.2 (Pi.single α 1 + Pi.single ν 1) (by
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      have hs1 : (∑ γ : Fin d, (Pi.single α 1 : Fin d → ℕ) γ) = 1 := by
        rw [Finset.sum_eq_single α] <;> simp (config := { contextual := true }) [Pi.single_eq_of_ne]
      have hs2 : (∑ γ : Fin d, (Pi.single ν 1 : Fin d → ℕ) γ) = 1 := by
        rw [Finset.sum_eq_single ν] <;> simp (config := { contextual := true }) [Pi.single_eq_of_ne]
      omega)
    have hd2 : 2 ≤ d := by
      have hlt : 1 < d := by
        simpa using Finset.one_lt_card.mpr ⟨α, Finset.mem_univ α, ν, Finset.mem_univ ν, hαν⟩
      omega
    rw [simplexMonomialExpectation_two_distinct hd2 hαν] at h2
    simp only [Finset.card_univ, Fintype.card_fin, prod_pow_single_add_single _ hαν] at h2
    have hreal : (∑ β : Fin d, p β α * p β ν) = 1 / ((d : ℝ) + 1) := by
      have hmul := congrArg ((d : ℝ) * ·) h2
      field_simp [hd_ne, hd1_ne] at hmul ⊢; linarith
    exact_mod_cast hreal
  let T : Fin d → Fin d → Fin d → Fin d → Fin d → Fin d → ℂ :=
    fun β β' α ν α' ν' ↦
      (V β α * star (V β' α)) * (V β ν * star (V β' ν)) *
        (star (V β α') * V β' α') * (star (V β ν') * V β' ν')
  have htermC : ∀ n n' : Fin (k + 1), ∀ β β' : Fin d,
      ((‖⟪cyclicMeasurementVectors d k U (n, β),
        cyclicMeasurementVectors d k U (n', β')⟫_ℂ‖ ^ (2 * 2) : ℝ) : ℂ) =
      ∑ α : Fin d, ∑ ν : Fin d, ∑ α' : Fin d, ∑ ν' : Fin d,
        rootOfUnityZMod k
          ((finToZMod k n' - finToZMod k n) * (N α + N ν - N α' - N ν')) *
          T β β' α ν α' ν' := fun n n' β β' ↦ by
    have h4 : ∀ r : ℝ, ((r ^ (2 * 2) : ℝ) : ℂ) = ((r ^ 2 : ℝ) : ℂ) ^ 2 := fun r ↦ by
      push_cast; ring
    rw [h4, ← mul_star_self_c, inner_cyclicDesignFromDiffSet hV N n n' β β', star_sum]
    have h1 : (∑ α : Fin d, V β α *
          rootOfUnityZMod k ((finToZMod k n' - finToZMod k n) * N α) * star (V β' α)) *
        (∑ α' : Fin d, star (V β α' *
          rootOfUnityZMod k ((finToZMod k n' - finToZMod k n) * N α') * star (V β' α'))) =
        ∑ α : Fin d, ∑ α' : Fin d,
          (V β α * rootOfUnityZMod k ((finToZMod k n' - finToZMod k n) * N α) * star (V β' α)) *
            star (V β α' * rootOfUnityZMod k ((finToZMod k n' - finToZMod k n) * N α') *
              star (V β' α')) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr (M := ℂ) rfl fun α _ ↦ ?_
      rw [Finset.mul_sum]
    rw [sq, h1, Finset.sum_mul]
    refine Finset.sum_congr (M := ℂ) rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr (M := ℂ) rfl fun ν _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr (M := ℂ) rfl fun α' _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr (M := ℂ) rfl fun ν' _ ↦ ?_
    simp only [star_mul', star_star, rootOfUnityZMod_conj]
    have hphase : rootOfUnityZMod k ((finToZMod k n' - finToZMod k n) * N α) *
        rootOfUnityZMod k (-((finToZMod k n' - finToZMod k n) * N α')) *
        (rootOfUnityZMod k ((finToZMod k n' - finToZMod k n) * N ν) *
          rootOfUnityZMod k (-((finToZMod k n' - finToZMod k n) * N ν'))) =
        rootOfUnityZMod k
          ((finToZMod k n' - finToZMod k n) * (N α + N ν - N α' - N ν')) := by
      rw [rootOfUnityZMod_mul, rootOfUnityZMod_mul, rootOfUnityZMod_mul]; congr 1; ring
    rw [← hphase]; dsimp only [T]; ring
  rw [framePotential_def, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_pow, Complex.ofReal_sum, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Complex.ofReal_sum, htermC]
  let e2 :
      (((((((Fin (k + 1) × Fin d) × Fin (k + 1)) × Fin d) × Fin d) × Fin d) × Fin d) × Fin d) ≃
      (((((((Fin d × Fin d) × Fin d) × Fin d) × Fin d) × Fin d) × Fin (k + 1)) × Fin (k + 1)) :=
    { toFun := fun x ↦
        (((((((x.1.1.1.2, x.1.1.2), x.1.1.1.1.1.1.2), x.1.1.1.1.2), x.1.2), x.2),
          x.1.1.1.1.1.1.1), x.1.1.1.1.1.2),
      invFun := fun y ↦
        (((((((y.1.2, y.1.1.1.1.1.2), y.2), y.1.1.1.1.2), y.1.1.1.1.1.1.1), y.1.1.1.1.1.1.2),
          y.1.1.1.2), y.1.1.2),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hreord : (∑ n : Fin (k + 1), ∑ β : Fin d, ∑ n' : Fin (k + 1), ∑ β' : Fin d,
        ∑ α : Fin d, ∑ ν : Fin d, ∑ α' : Fin d, ∑ ν' : Fin d,
          rootOfUnityZMod k
            ((finToZMod k n' - finToZMod k n) * (N α + N ν - N α' - N ν')) *
            T β β' α ν α' ν') =
      ∑ α : Fin d, ∑ ν : Fin d, ∑ β : Fin d, ∑ β' : Fin d,
        ∑ α' : Fin d, ∑ ν' : Fin d,
          (∑ n : Fin (k + 1), ∑ n' : Fin (k + 1),
            rootOfUnityZMod k
              ((finToZMod k n' - finToZMod k n) * (N α + N ν - N α' - N ν'))) *
            T β β' α ν α' ν' := by
    have hrhs : (∑ α : Fin d, ∑ ν : Fin d, ∑ β : Fin d, ∑ β' : Fin d,
          ∑ α' : Fin d, ∑ ν' : Fin d,
            (∑ n : Fin (k + 1), ∑ n' : Fin (k + 1),
              rootOfUnityZMod k
                ((finToZMod k n' - finToZMod k n) * (N α + N ν - N α' - N ν'))) *
              T β β' α ν α' ν') =
        ∑ α : Fin d, ∑ ν : Fin d, ∑ β : Fin d, ∑ β' : Fin d,
          ∑ α' : Fin d, ∑ ν' : Fin d, ∑ n : Fin (k + 1), ∑ n' : Fin (k + 1),
            rootOfUnityZMod k
              ((finToZMod k n' - finToZMod k n) * (N α + N ν - N α' - N ν')) *
              T β β' α ν α' ν' := by
      refine Finset.sum_congr (M := ℂ) rfl fun α _ ↦ Finset.sum_congr (M := ℂ) rfl fun ν _ ↦
        Finset.sum_congr (M := ℂ) rfl fun β _ ↦ Finset.sum_congr (M := ℂ) rfl fun β' _ ↦
          Finset.sum_congr (M := ℂ) rfl fun α' _ ↦ Finset.sum_congr (M := ℂ) rfl fun ν' _ ↦ ?_
      simp_rw [Finset.sum_mul]
    rw [hrhs]
    iterate 14 rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv e2 _ _ (fun _ ↦ rfl)
  have hreord' : (∑ x, ∑ x_1, ∑ x_2, ∑ x_3, ∑ α, ∑ ν, ∑ α', ∑ ν',
        rootOfUnityZMod k ((finToZMod k x_2 - finToZMod k x) * (N α + N ν - N α' - N ν')) *
          T x_1 x_3 α ν α' ν') = _ := hreord
  rw [hreord']; simp_rw [sum_fin_rootOfUnityZMod_sub, sum_sidon_quad hDiff, ← Finset.mul_sum]
  have hd1_neC : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : d + 1 ≠ 0)
  have hβ_sum : ∀ α ∈ Finset.univ, ∀ ν ∈ Finset.univ,
      (∑ β : Fin d, ∑ β' : Fin d,
        if α = ν then T β β' α ν α α else T β β' α ν α ν + T β β' α ν ν α) =
      if α = ν then ((4 / ((d : ℝ) + 1) ^ 2 : ℝ) : ℂ)
      else ((2 / ((d : ℝ) + 1) ^ 2 : ℝ) : ℂ) := fun α _ ν _ ↦ by
    by_cases hαν : α = ν
    · subst hαν; simp only [↓reduceIte]
      have hT : ∀ β β' : Fin d, T β β' α α α α =
          ((p β α : ℝ) : ℂ) ^ 2 * ((p β' α : ℝ) : ℂ) ^ 2 := fun β β' ↦ by
        rw [hp_norm β α, hp_norm β' α]; dsimp only [T]; ring
      simp_rw [hT, ← Finset.mul_sum, ← Finset.sum_mul, hsum_sq α]
      push_cast; field_simp [hd1_neC]; norm_num
    · simp only [hαν, ↓reduceIte]
      have hT : ∀ β β' : Fin d, T β β' α ν α ν + T β β' α ν ν α =
          2 * (((p β α : ℝ) : ℂ) * ((p β ν : ℝ) : ℂ)) *
            (((p β' α : ℝ) : ℂ) * ((p β' ν : ℝ) : ℂ)) := fun β β' ↦ by
        have h1 : T β β' α ν α ν = (((p β α : ℝ) : ℂ) * ((p β ν : ℝ) : ℂ)) *
            (((p β' α : ℝ) : ℂ) * ((p β' ν : ℝ) : ℂ)) := by
          rw [hp_norm β α, hp_norm β ν, hp_norm β' α, hp_norm β' ν]; dsimp only [T]; ring
        have h2 : T β β' α ν ν α = (((p β α : ℝ) : ℂ) * ((p β ν : ℝ) : ℂ)) *
            (((p β' α : ℝ) : ℂ) * ((p β' ν : ℝ) : ℂ)) := by
          rw [hp_norm β α, hp_norm β ν, hp_norm β' α, hp_norm β' ν]; dsimp only [T]; ring
        rw [h1, h2]; ring
      have hfact : ∀ β ∈ Finset.univ,
          (∑ β' : Fin d, 2 * (((p β α : ℝ) : ℂ) * ((p β ν : ℝ) : ℂ)) *
            (((p β' α : ℝ) : ℂ) * ((p β' ν : ℝ) : ℂ))) =
          (2 * (((p β α : ℝ) : ℂ) * ((p β ν : ℝ) : ℂ))) *
            (∑ β' : Fin d, ((p β' α : ℝ) : ℂ) * ((p β' ν : ℝ) : ℂ)) := fun β _ ↦ by
        rw [← Finset.mul_sum]
      simp_rw [hT]
      rw [Finset.sum_congr (M := ℂ) rfl hfact, ← Finset.sum_mul, hsum_cross α ν hαν,
        ← Finset.mul_sum, hsum_cross α ν hαν]
      push_cast; field_simp [hd1_neC]
  have hrew : (∑ i, ∑ i_1, ∑ i_2, ∑ i_3,
        if i = i_1 then T i_2 i_3 i i_1 i i else T i_2 i_3 i i_1 i i_1 + T i_2 i_3 i i_1 i_1 i) =
      ∑ α : Fin d, ∑ ν : Fin d,
        if α = ν then ((4 / ((d : ℝ) + 1) ^ 2 : ℝ) : ℂ)
        else ((2 / ((d : ℝ) + 1) ^ 2 : ℝ) : ℂ) :=
    Finset.sum_congr (M := ℂ) rfl fun α hα ↦
      Finset.sum_congr (M := ℂ) rfl fun ν hν ↦ hβ_sum α hα ν hν
  rw [hrew]
  have hαν_sum : (∑ α : Fin d, ∑ ν : Fin d,
      if α = ν then ((4 / ((d : ℝ) + 1) ^ 2 : ℝ) : ℂ)
      else ((2 / ((d : ℝ) + 1) ^ 2 : ℝ) : ℂ)) =
      ((2 * (d : ℝ) / ((d : ℝ) + 1) : ℝ) : ℂ) := by
    have hα_inner : ∀ α ∈ Finset.univ, (∑ ν : Fin d,
        if α = ν then ((4 / ((d : ℝ) + 1) ^ 2 : ℝ) : ℂ)
        else ((2 / ((d : ℝ) + 1) ^ 2 : ℝ) : ℂ)) =
        ((2 / ((d : ℝ) + 1) : ℝ) : ℂ) := fun α _ ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α)]; simp only [↓reduceIte]
      have hoff : (∑ ν ∈ Finset.univ.erase α,
          if α = ν then ((4 / ((d : ℝ) + 1) ^ 2 : ℝ) : ℂ)
          else ((2 / ((d : ℝ) + 1) ^ 2 : ℝ) : ℂ)) =
          (((d : ℝ) - 1) * (2 / ((d : ℝ) + 1) ^ 2) : ℝ) := by
        have hcongr : ∀ ν ∈ Finset.univ.erase α,
            (if α = ν then ((4 / ((d : ℝ) + 1) ^ 2 : ℝ) : ℂ)
            else ((2 / ((d : ℝ) + 1) ^ 2 : ℝ) : ℂ)) =
            ((2 / ((d : ℝ) + 1) ^ 2 : ℝ) : ℂ) := fun ν hν ↦
          ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hν))
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ α), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Complex.ofReal_mul, Nat.cast_sub hd, Nat.cast_one]; push_cast; ring
      rw [hoff, ← Complex.ofReal_add]; congr 1
      field_simp [hd1_ne]; ring
    rw [Finset.sum_congr rfl hα_inner, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; push_cast; ring
  rw [hαν_sum, welchBound_def]
  have hchoose : (Nat.choose (d + 2 - 1) 2 : ℝ) = ((d : ℝ) + 1) * (d : ℝ) / 2 := by
    rw [show d + 2 - 1 = d + 1 by omega]
    have hdvd : 2 ∣ (d + 1) * d := by
      rcases Nat.even_or_odd d with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨(d + 1) * m, by rw [hm]; ring⟩
      · exact ⟨(m + 1) * d, by rw [hm]; ring⟩
    have hmul : 2 * Nat.choose (d + 1) 2 = (d + 1) * d := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' hdvd
    have hmulR : (2 : ℝ) * (Nat.choose (d + 1) 2 : ℝ) = ((d : ℝ) + 1) * (d : ℝ) := by
      exact_mod_cast hmul
    linarith
  rw [hchoose]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_ofNat]
  have hk_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hd_neC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hk_ne, hd_neC, hd1_neC]

end DifferenceSetCyclicDesigns

/-! ### 4. Dyadic, Mian–Chowla, and Infinite-Dimension Corollaries (Theorem 20) -/

section InfiniteDimensions

/-- Cyclic $2$-design construction with $k = 2^d - 1$ using the explicit dyadic difference set
$\{2^i\}_{i=0}^{d-1} \subset \mathbb{Z}_{2^d}$ (`twoPowDiffSet d`). -/
theorem isCyclicDesign_two_twoPowDiffSet {d : ℕ} (hd : 1 ≤ d)
    {V : Matrix (Fin d) (Fin d) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hSimp : IsSimplexDesign d 2 Finset.univ
      (fun β ↦ decohereState (stdBasisVec d) (matColState Vᴴ β))) :
    IsCyclicDesign d (2 ^ d - 1) 2
      (cyclicDesignFromDiffSet d (2 ^ d - 1) V
        (fun α ↦ ((twoPowDiffSet d α).val : ZMod (2 ^ d - 1 + 1)))) := by
  have hpow : 2 ^ d - 1 + 1 = 2 ^ d := Nat.sub_add_cancel Nat.one_le_two_pow
  have hdiff0 := (isLambdaOneDifferenceSet_iff (2 ^ d) d (twoPowDiffSet d)).mp
    (isLambdaOneDifferenceSet_twoPowDiffSet d)
  refine isCyclicDesign_two_of_diffSet hd hV hSimp
    ((isLambdaOneDifferenceSet_iff (2 ^ d - 1 + 1) d _).mpr ⟨fun α β hαβ ↦ ?_,
      fun α β α' β' hadd ↦ ?_⟩)
  · apply hdiff0.1
    have hval := congrArg ZMod.val hαβ
    have hltα : ZMod.val (twoPowDiffSet d α) < 2 ^ d - 1 + 1 :=
      Nat.lt_of_lt_of_eq (ZMod.val_lt (twoPowDiffSet d α)) hpow.symm
    have hltβ : ZMod.val (twoPowDiffSet d β) < 2 ^ d - 1 + 1 :=
      Nat.lt_of_lt_of_eq (ZMod.val_lt (twoPowDiffSet d β)) hpow.symm
    rw [ZMod.val_natCast_of_lt hltα, ZMod.val_natCast_of_lt hltβ] at hval
    exact ZMod.val_injective (2 ^ d) hval
  · apply hdiff0.2 α β α' β'
    apply ZMod.val_injective (2 ^ d)
    change (((twoPowDiffSet d α).val : ZMod (2 ^ d - 1 + 1)) +
        ((twoPowDiffSet d β).val : ZMod (2 ^ d - 1 + 1))) =
      (((twoPowDiffSet d α').val : ZMod (2 ^ d - 1 + 1)) +
        ((twoPowDiffSet d β').val : ZMod (2 ^ d - 1 + 1))) at hadd
    have hval := congrArg ZMod.val hadd
    have hcast : ∀ x y : Fin d,
        ((((twoPowDiffSet d x).val : ZMod (2 ^ d - 1 + 1)) +
          ((twoPowDiffSet d y).val : ZMod (2 ^ d - 1 + 1))).val) =
          (twoPowDiffSet d x + twoPowDiffSet d y).val := fun x y ↦ by
      have h1 : (((twoPowDiffSet d x).val : ZMod (2 ^ d - 1 + 1)) +
          ((twoPowDiffSet d y).val : ZMod (2 ^ d - 1 + 1))) =
          (((twoPowDiffSet d x).val + (twoPowDiffSet d y).val : ℕ) :
            ZMod (2 ^ d - 1 + 1)) := by push_cast; rfl
      have h2 : twoPowDiffSet d x + twoPowDiffSet d y =
          (((twoPowDiffSet d x).val + (twoPowDiffSet d y).val : ℕ) : ZMod (2 ^ d)) := by
        push_cast; simp
      rw [h1, h2, ZMod.val_natCast, ZMod.val_natCast, hpow]
    rw [hcast α β, hcast α' β'] at hval
    exact hval

/-- Cyclic $2$-design construction for every $k \ge 2 a_{d-1}$ using the Mian–Chowla greedy
Sidon sequence (`Nat.mianChowlaSeq`). -/
theorem isCyclicDesign_two_mianChowlaSeq {d k : ℕ} (hd : 1 ≤ d)
    (hk : 2 * Nat.mianChowlaSeq (d - 1) ≤ k)
    {V : Matrix (Fin d) (Fin d) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hSimp : IsSimplexDesign d 2 Finset.univ
      (fun β ↦ decohereState (stdBasisVec d) (matColState Vᴴ β))) :
    IsCyclicDesign d k 2
      (cyclicDesignFromDiffSet d k V
        (fun i ↦ (Nat.mianChowlaSeq i : ZMod (k + 1)))) :=
  isCyclicDesign_two_of_diffSet hd hV hSimp
    (isLambdaOneDifferenceSet_mianChowlaSeq d (k + 1) hd (by omega))

/-- **Theorem 20** (`thm:inf_dim` of `arXiv:2404.18847v1`): cyclic $2$-designs exist in
infinitely many dimensions — for every $M \in \mathbb{N}$, there exist $d > M$, $k \in \mathbb{N}$,
and $U \in \mathcal{U}(d)$ generating a cyclic $2$-design. -/
theorem exists_gt_dim_isCyclicDesign_two (M : ℕ) :
    ∃ d k : ℕ, M < d ∧ ∃ U : Matrix (Fin d) (Fin d) ℂ, IsCyclicDesign d k 2 U := by
  obtain ⟨p, hpM, hp, hp3⟩ := exists_gt_prime_mod_four_eq_three M
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  let d := p + 1
  have hd2 : 2 ≤ d := by omega
  have hskew : IsSkewHadamard (paleyMatrixFin p) := paleyMatrixFin_isSkewHadamard hp3
  have hrob : IsRobustComplexHadamard ((paleyMatrixFin p).map Complex.ofReal) :=
    hskew.isRobustComplexHadamard
  have huni := isUnistochastic_twoValuedCirculant_of_robustComplexHadamard hrob
    (canonicalSimplexTwoDesignOffProb_nonneg hd2)
    (canonicalSimplexTwoDesignDiagProb_nonneg hd2)
    (canonicalSimplexTwoDesign_sum_eq_one hd2)
  obtain ⟨_, W, hW, hW_entries⟩ := (isUnistochastic_iff.mp huni)
  let V := Wᴴ
  have hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ := Unitary.star_mem hW
  have hSimp : IsSimplexDesign d 2 Finset.univ
      (fun β ↦ decohereState (stdBasisVec d) (matColState Vᴴ β)) := by
    have hVH : Vᴴ = W := Matrix.conjTranspose_conjTranspose W
    rw [hVH]
    exact isSimplexDesign_two_of_twoValuedCirculant_unitary hd2
      (fun α β ↦ (hW_entries α β).symm)
  refine ⟨d, 2 ^ d - 1, by omega,
    cyclicDesignFromDiffSet d (2 ^ d - 1) V
      (fun α ↦ ((twoPowDiffSet d α).val : ZMod (2 ^ d - 1 + 1))),
    isCyclicDesign_two_twoPowDiffSet (by omega) hV hSimp⟩

end InfiniteDimensions

end Papers.arxiv_2404_18847
