module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toghrul Karimov, "Verification of Linear
   Dynamical Systems via O-Minimality of the Real Numbers", arXiv:2410.13053,
   https://arxiv.org/abs/2410.13053. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13053.Decomposition
public import Papers.arxiv_2410_13053.Kronecker

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Dynamics of Rotation Matrices (Section 3.2, Lemmas 5 and 6)

This module formalizes the topological and dynamical results of Section 3.2 of Karimov
(`arXiv:2410.13053`), pairing with `EffectiveRotation.lean` for the computable `langOR`
representation of `rotClosure D`:

1. **Counterexample (`rotation_matrix_closure_det_eq_one_false`)**: Lemma 5(b) in the source
   paper states `det A = 1` for every `A ∈ 𝒟 = Cl({D^n | n ∈ ℕ})`, which fails for rotation
   matrices with an odd number of `-1` eigenvalues (e.g. `D = !![-1]`, where `D ∈ 𝒟` has
   `det D = -1`). The repaired statement is `|det A| = 1`, `IsUnit A`, and uniform operator-norm
   bounds `matOpNorm A, matOpNorm A⁻¹ ≤ b`.
2. **Lemma 5 (`thm:rotation-matrix-closure`)**:
   * (a, compactness) `rotClosure_isCompact`.
   * (b, repaired) `rotation_matrix_closure_det_norm`.
   * (c) `rotation_matrix_closure_infinitely_often`.
3. **Lemma 6 (`thm:rotation-with-open sets`)**:
   * (a) `rotation_with_open_sets_subset`.
   * (b) `rotation_with_open_sets_ball`.

## Main definitions

* `Papers.arxiv_2410_13053.rotBlockDiag`: real block-diagonal rotation matrix associated to a
  complex tuple `z : Fin (r + l) → ℂ`.
* `Papers.arxiv_2410_13053.IsSortedRotTuple`: canonical sorted real/upper-half-plane unit-circle
  eigenvalue tuple.

## Main results

* `Papers.arxiv_2410_13053.rotation_matrix_closure_det_eq_one_false`: counterexample to literal
  `det A = 1` in Lemma 5(b).
* `Papers.arxiv_2410_13053.exists_sorted_rotBlockDiag`, `sorted_rotBlockDiag_unique`,
  `rotClosure_eq_conj_image`: canonical real-Jordan rotation normal form and orbit closure.
* `Papers.arxiv_2410_13053.rotClosure_isCompact`, `rotation_matrix_closure_det_norm`,
  `rotation_matrix_closure_infinitely_often`: Lemma 5 (`thm:rotation-matrix-closure`).
* `Papers.arxiv_2410_13053.rotation_with_open_sets_subset`, `rotation_with_open_sets_ball`:
  Lemma 6 (`thm:rotation-with-open sets`).
-/

namespace Papers.arxiv_2410_13053

open Polynomial
open scoped Matrix

public section

/-! ### Counterexample to literal Lemma 5(b) (`det A = 1`) -/

/-- **Counterexample to Lemma 5(b) (literal `det A = 1`)**: For `d = 1` and `D = !![-1]`,
`D` is a rotation matrix (`D` is diagonal with eigenvalue `-1` of modulus `1`), `D = D^1 ∈ 𝒟`,
yet `det D = -1 ≠ 1`. -/
theorem rotation_matrix_closure_det_eq_one_false :
    ∃ (d : ℕ) (D A : Matrix (Fin d) (Fin d) ℝ),
      IsRotationMatrix D ∧ IsRealAlgMatrix D ∧ A ∈ rotClosure D ∧ A.det ≠ 1 := by
  let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(-1 : ℝ)] ]
  have hdiag : D.map Complex.ofReal = Matrix.diagonal (fun _ : Fin 1 ↦ (-1 : ℂ)) := by
    ext i j
    fin_cases i; fin_cases j
    simp [D]
  have hrot : IsRotationMatrix D := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.isComplexificationDiagonalizable_iff]
      refine ⟨1, fun _ ↦ (-1 : ℂ), ?_⟩
      simp [hdiag]
    · intro μ hμ
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμ
      have hdet : (algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) μ - D.map Complex.ofReal).det =
          μ + 1 := by
        simp [D, Algebra.algebraMap_eq_smul_one]
      rw [hdet] at hμ
      have hμeq : μ = -1 := by linear_combination hμ
      rw [hμeq, norm_neg, norm_one]
  have halg : IsRealAlgMatrix D := fun i j ↦ by
    fin_cases i; fin_cases j
    change IsAlgebraic ℚ (-1 : ℝ)
    exact isAlgebraic_one.neg
  refine ⟨1, D, D, hrot, halg, ?_, ?_⟩
  · simpa using pow_mem_rotClosure D 1
  · simp [D]; norm_num

/-! ### Real block-diagonal rotation form and sorted eigenvalue tuples -/

/-- Real block-diagonal rotation matrix `diag(Re z_0, …, Re z_{r-1}, R(z_r), …, R(z_{r+l-1}))`
reindexed to `Fin d` along `h : r + 2 * l = d`. -/
noncomputable def rotBlockDiag {d : ℕ} (r l : ℕ) (h : r + 2 * l = d)
    (z : Fin (r + l) → ℂ) : Matrix (Fin d) (Fin d) ℝ :=
  (Matrix.realJordanFin
    (fun i : Fin r ↦ (z (Fin.castAdd l i)).re)
    (fun k : Fin l ↦ (z (Fin.natAdd r k)).re)
    (fun k : Fin l ↦ (z (Fin.natAdd r k)).im)).reindex (finCongr h) (finCongr h)

/-- Entrywise formula for `rotBlockDiag`. -/
theorem rotBlockDiag_apply {d : ℕ} (r l : ℕ) (h : r + 2 * l = d)
    (z : Fin (r + l) → ℂ) (p q : Fin d) :
    rotBlockDiag r l h z p q =
      Matrix.realJordanFin
        (fun i : Fin r ↦ (z (Fin.castAdd l i)).re)
        (fun k : Fin l ↦ (z (Fin.natAdd r k)).re)
        (fun k : Fin l ↦ (z (Fin.natAdd r k)).im)
        ((finCongr h).symm p) ((finCongr h).symm q) := by
  rfl

/-- Canonical sorted rotation eigenvalue tuple: `r` real `±1` eigenvalues in nondecreasing order
followed by `l` upper-half-plane unit-circle eigenvalues (`im > 0`) in nondecreasing order of real
part. -/
@[expose] def IsSortedRotTuple {r l : ℕ} (z : Fin (r + l) → ℂ) : Prop :=
  (∀ i : Fin r, z (Fin.castAdd l i) = 1 ∨ z (Fin.castAdd l i) = -1) ∧
  (∀ i j : Fin r, i ≤ j → (z (Fin.castAdd l i)).re ≤ (z (Fin.castAdd l j)).re) ∧
  (∀ k : Fin l, z (Fin.natAdd r k) ∈ unitCircle ∧ 0 < (z (Fin.natAdd r k)).im) ∧
  (∀ j k : Fin l, j ≤ k → (z (Fin.natAdd r j)).re ≤ (z (Fin.natAdd r k)).re)

/-- Every coordinate of a sorted rotation eigenvalue tuple lies on the unit circle. -/
theorem isSortedRotTuple_unitCircle {r l : ℕ} {β : Fin (r + l) → ℂ}
    (hβ : IsSortedRotTuple β) : ∀ i : Fin (r + l), β i ∈ unitCircle := by
  intro i
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · rcases hβ.1 a with h | h <;> simp [mem_unitCircle, h]
  · exact (hβ.2.2.1 b).1

/-- Continuity of `rotBlockDiag r l h : (Fin (r + l) → ℂ) → Matrix (Fin d) (Fin d) ℝ`. -/
theorem continuous_rotBlockDiag {d : ℕ} (r l : ℕ) (h : r + 2 * l = d) :
    Continuous (rotBlockDiag r l h) := by
  change Continuous (fun z p q ↦ rotBlockDiag r l h z p q)
  rw [continuous_pi_iff]
  intro p
  rw [continuous_pi_iff]
  intro q
  unfold rotBlockDiag
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.realJordanFin_def]
  set p' := (Matrix.realJordanIndexEquiv r l).symm ((finCongr h).symm p)
  set q' := (Matrix.realJordanIndexEquiv r l).symm ((finCongr h).symm q)
  cases p' with
  | inl i₁ =>
    cases q' with
    | inl i₂ =>
      simp only [Matrix.realJordanSum_inl_inl, Matrix.diagonal_apply]
      split_ifs
      · exact Complex.continuous_re.comp (continuous_apply _)
      · exact continuous_const
    | inr jk₂ =>
      simp only [Matrix.realJordanSum_inl_inr]
      exact continuous_const
  | inr jk₁ =>
    cases q' with
    | inl i₂ =>
      simp only [Matrix.realJordanSum_inr_inl]
      exact continuous_const
    | inr jk₂ =>
      rcases jk₁ with ⟨j₁, k₁⟩
      rcases jk₂ with ⟨j₂, k₂⟩
      by_cases hj : j₁ = j₂
      · subst hj
        simp only [Matrix.realJordanSum_inr_inr_same]
        fin_cases k₁ <;> fin_cases k₂
        · exact Complex.continuous_re.comp (continuous_apply _)
        · exact (Complex.continuous_im.comp (continuous_apply _)).neg
        · exact Complex.continuous_im.comp (continuous_apply _)
        · exact Complex.continuous_re.comp (continuous_apply _)
      · have h0 : (fun z : Fin (r + l) → ℂ ↦
            Matrix.realJordanSum (fun i ↦ (z (Fin.castAdd l i)).re)
              (fun k ↦ (z (Fin.natAdd r k)).re) (fun k ↦ (z (Fin.natAdd r k)).im)
              (Sum.inr (j₁, k₁)) (Sum.inr (j₂, k₂))) = fun _ ↦ 0 :=
          funext fun _ ↦ Matrix.realJordanSum_inr_inr_ne _ _ _ hj _ _
        rw [h0]
        exact continuous_const

theorem rotBlockDiag_mul {d : ℕ} (r l : ℕ) (h : r + 2 * l = d)
    {z w : Fin (r + l) → ℂ}
    (hz : ∀ i : Fin r, (z (Fin.castAdd l i)).im = 0)
    (hw : ∀ i : Fin r, (w (Fin.castAdd l i)).im = 0) :
    rotBlockDiag r l h z * rotBlockDiag r l h w = rotBlockDiag r l h (fun i ↦ z i * w i) := by
  unfold rotBlockDiag
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, Matrix.realJordanFin_mul]
  congr 1
  congr 1
  · funext i
    simp [Complex.mul_re, hz i, hw i]
  · funext k
    simp [Complex.mul_re]
  · funext k
    simp [Complex.mul_im]

theorem rotBlockDiag_one {d : ℕ} (r l : ℕ) (h : r + 2 * l = d) :
    rotBlockDiag r l h (fun _ ↦ 1) = 1 := by
  ext p q
  unfold rotBlockDiag
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.realJordanFin_def]
  set p' := (Matrix.realJordanIndexEquiv r l).symm ((finCongr h).symm p)
  set q' := (Matrix.realJordanIndexEquiv r l).symm ((finCongr h).symm q)
  have hpq : p = q ↔ p' = q' := by
    simp only [p', q', Equiv.apply_eq_iff_eq]
  simp only [Matrix.one_apply, hpq]
  cases p' with
  | inl i₁ =>
    cases q' with
    | inl i₂ => simp [Matrix.diagonal_apply]
    | inr jk₂ => simp
  | inr jk₁ =>
    cases q' with
    | inl i₂ => simp
    | inr jk₂ =>
      rcases jk₁ with ⟨j₁, k₁⟩
      rcases jk₂ with ⟨j₂, k₂⟩
      by_cases hj : j₁ = j₂
      · subst hj
        simp only [Matrix.realJordanSum_inr_inr_same, Sum.inr.injEq, Prod.mk.injEq, true_and]
        fin_cases k₁ <;> fin_cases k₂ <;> simp
      · simp [hj]

/-- Powers of `rotBlockDiag r l h β` match coordinatewise powers of `β` when the real slots are
real. -/
theorem rotBlockDiag_pow {d : ℕ} (r l : ℕ) (h : r + 2 * l = d)
    {β : Fin (r + l) → ℂ} (hβ : ∀ i : Fin r, (β (Fin.castAdd l i)).im = 0) (n : ℕ) :
    (rotBlockDiag r l h β) ^ n = rotBlockDiag r l h (fun i ↦ β i ^ n) := by
  induction n with
  | zero =>
    simp [rotBlockDiag_one]
  | succ n ih =>
    have him_pow : ∀ i : Fin r, (β (Fin.castAdd l i) ^ n).im = 0 := by
      intro i
      have hre : β (Fin.castAdd l i) = ((β (Fin.castAdd l i)).re : ℂ) := by
        apply Complex.ext <;> simp [hβ i]
      rw [hre, ← Complex.ofReal_pow, Complex.ofReal_im]
    rw [pow_succ, ih, rotBlockDiag_mul r l h him_pow hβ]
    rfl

private theorem rotBlockDiag_orthogonal_props {d : ℕ} (r l : ℕ) (h : r + 2 * l = d)
    {z : Fin (r + l) → ℂ}
    (hre : ∀ i : Fin r, z (Fin.castAdd l i) = 1 ∨ z (Fin.castAdd l i) = -1)
    (hunit : ∀ k : Fin l, z (Fin.natAdd r k) ∈ unitCircle) :
    (rotBlockDiag r l h z)ᵀ * rotBlockDiag r l h z = 1 ∧
      rotBlockDiag r l h z * (rotBlockDiag r l h z)ᵀ = 1 ∧
      |(rotBlockDiag r l h z).det| = 1 ∧
      IsUnit (rotBlockDiag r l h z) ∧
      matOpNorm (rotBlockDiag r l h z) ≤ 1 ∧
      matOpNorm (rotBlockDiag r l h z)⁻¹ ≤ 1 := by
  have hz_re_sq : ∀ i : Fin r, (z (Fin.castAdd l i)).re * (z (Fin.castAdd l i)).re = 1 := by
    intro i; rcases hre i with h | h <;> simp [h]
  have hz_c_sq : ∀ k : Fin l,
      (z (Fin.natAdd r k)).re * (z (Fin.natAdd r k)).re +
      (z (Fin.natAdd r k)).im * (z (Fin.natAdd r k)).im = 1 := by
    intro k
    have hn : ‖z (Fin.natAdd r k)‖ = 1 := hunit k
    have hns := Complex.normSq_eq_norm_sq (z (Fin.natAdd r k))
    rw [hn, one_pow, Complex.normSq_apply] at hns
    exact hns
  have hTmul : (rotBlockDiag r l h z)ᵀ * rotBlockDiag r l h z = 1 := by
    unfold rotBlockDiag
    rw [Matrix.transpose_reindex, Matrix.transpose_realJordanFin,
      Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      Matrix.realJordanFin_mul]
    have h1 : Matrix.realJordanFin
        ((fun i : Fin r ↦ (z (Fin.castAdd l i)).re) * fun i : Fin r ↦ (z (Fin.castAdd l i)).re)
        ((fun k : Fin l ↦ (z (Fin.natAdd r k)).re) * (fun k : Fin l ↦ (z (Fin.natAdd r k)).re) -
          (-(fun k : Fin l ↦ (z (Fin.natAdd r k)).im)) *
            (fun k : Fin l ↦ (z (Fin.natAdd r k)).im))
        ((fun k : Fin l ↦ (z (Fin.natAdd r k)).re) * (fun k : Fin l ↦ (z (Fin.natAdd r k)).im) +
          (-(fun k : Fin l ↦ (z (Fin.natAdd r k)).im)) *
            (fun k : Fin l ↦ (z (Fin.natAdd r k)).re)) =
        Matrix.realJordanFin (fun _ : Fin r ↦ (1 : ℝ)) (fun _ : Fin l ↦ (1 : ℝ))
          (fun _ : Fin l ↦ (0 : ℝ)) := by
      congr 1
      · funext i; exact hz_re_sq i
      · funext k; simp only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, neg_mul, sub_neg_eq_add]
        exact hz_c_sq k
      · funext k; simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply]; ring
    rw [h1]
    simpa [rotBlockDiag] using rotBlockDiag_one r l h
  have hmulT : rotBlockDiag r l h z * (rotBlockDiag r l h z)ᵀ = 1 :=
    mul_eq_one_comm.mp hTmul
  have hdet : |(rotBlockDiag r l h z).det| = 1 := by
    unfold rotBlockDiag
    rw [Matrix.det_reindex_self, Matrix.det_realJordanFin, abs_mul, Finset.abs_prod,
      Finset.abs_prod]
    have h1 : ∏ i : Fin r, |(z (Fin.castAdd l i)).re| = 1 :=
      Finset.prod_eq_one fun i _ ↦ by rcases hre i with h | h <;> simp [h]
    have h2 :
        ∏ k : Fin l, |(z (Fin.natAdd r k)).re ^ 2 + (z (Fin.natAdd r k)).im ^ 2| = 1 :=
      Finset.prod_eq_one fun k _ ↦ by
        have hk := hz_c_sq k
        have : (z (Fin.natAdd r k)).re ^ 2 + (z (Fin.natAdd r k)).im ^ 2 = 1 := by
          simpa [sq] using hk
        rw [this, abs_one]
    rw [h1, h2, mul_one]
  have hunitA : IsUnit (rotBlockDiag r l h z) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr (by intro h0; rw [h0, abs_zero] at hdet; norm_num at hdet)
  have hinv_eq : (rotBlockDiag r l h z)⁻¹ = (rotBlockDiag r l h z)ᵀ :=
    Matrix.inv_eq_left_inv hTmul
  have hnorm_orth : ∀ (M : Matrix (Fin d) (Fin d) ℝ), Mᵀ * M = 1 → matOpNorm M ≤ 1 := by
    intro M hMT
    refine matOpNorm_le_of_forall zero_le_one fun x ↦ ?_
    rw [one_mul]
    have hsq : ‖Matrix.toEuclideanLin M x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hdot : ∀ u : EuclideanSpace ℝ (Fin d),
          ∑ i : Fin d, ‖u.ofLp i‖ ^ 2 = dotProduct u.ofLp u.ofLp := fun u ↦ by
        simp [dotProduct, Real.norm_eq_abs, sq]
      rw [hdot, hdot, toEuclideanLin_apply_ofLp, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hMT, Matrix.one_mulVec]
    have hnn1 : 0 ≤ ‖Matrix.toEuclideanLin M x‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖x‖ := norm_nonneg _
    nlinarith
  refine ⟨hTmul, hmulT, hdet, hunitA, hnorm_orth _ hTmul, ?_⟩
  rw [hinv_eq]
  exact hnorm_orth _ (by rw [Matrix.transpose_transpose]; exact hmulT)

theorem mem_kroneckerSet_real_sign {r l : ℕ} {β z : Fin (r + l) → ℂ}
    (hβ : IsSortedRotTuple β) (hz : z ∈ kroneckerSet β) :
    ∀ i : Fin r, z (Fin.castAdd l i) = 1 ∨ z (Fin.castAdd l i) = -1 := by
  intro i
  let k : Fin (r + l) → ℤ := Pi.single (Fin.castAdd l i) 2
  have hk : k ∈ multRelSet β := by
    rw [mem_multRelSet, Finset.prod_eq_single (Fin.castAdd l i)]
    · simp only [k, Pi.single_eq_same]
      rcases hβ.1 i with h | h <;> simp [h]
    · intro j _ hji; simp [k, Pi.single_eq_of_ne hji]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hzk := hz.2 hk
  rw [mem_multRelSet, Finset.prod_eq_single (Fin.castAdd l i)] at hzk
  · simp only [k, Pi.single_eq_same] at hzk
    have hsq : z (Fin.castAdd l i) ^ 2 = 1 := by exact_mod_cast hzk
    exact sq_eq_one_iff.mp hsq
  · intro j _ hji; simp [k, Pi.single_eq_of_ne hji]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Existence of a canonical sorted `rotBlockDiag` conjugate for any rotation matrix `D`. -/
theorem exists_sorted_rotBlockDiag {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ}
    (hD : IsRotationMatrix D) :
    ∃ (r l : ℕ) (h : r + 2 * l = d) (β : Fin (r + l) → ℂ)
      (P : Matrix.GeneralLinearGroup (Fin d) ℝ),
      IsSortedRotTuple β ∧ P⁻¹.1 * D * P.1 = rotBlockDiag r l h β := by
  obtain ⟨r, l, hrl, lam, α, ω, T, hω, hT⟩ :=
    Matrix.exists_realJordanFin_pos_of_isComplexificationDiagonalizable hD.1
  let e : Fin (r + 2 * l) ≃ Fin d := finCongr hrl
  have hspec_rj : spectrum ℂ ((Matrix.realJordanFin lam α ω).map Complex.ofReal) =
      spectrum ℂ (D.map Complex.ofReal) := by
    obtain ⟨Tc, hTc, hTc_inv⟩ := gl_map_ofReal T
    have h1 : (T⁻¹.1 * D * T.1).map Complex.ofReal = Tc⁻¹.1 * D.map Complex.ofReal * Tc.1 := by
      change Complex.ofRealHom.mapMatrix (T⁻¹.1 * D * T.1) = _
      rw [map_mul, map_mul, hTc, hTc_inv]; rfl
    rw [← conj_matrix_spectrum Tc (D.map Complex.ofReal), ← h1, hT]
    have hre : ((Matrix.realJordanFin lam α ω).reindex e e).map Complex.ofReal =
        ((Matrix.realJordanFin lam α ω).map Complex.ofReal).reindex e e := rfl
    rw [hre, reindex_matrix_spectrum]
  have hspec_diag := Matrix.spectrum_map_ofReal_realJordanFin lam α ω
  have hlam_pm1 : ∀ i : Fin r, lam i = 1 ∨ lam i = -1 := by
    intro i
    have hmem : (lam i : ℂ) ∈ spectrum ℂ (D.map Complex.ofReal) := by
      rw [← hspec_rj, hspec_diag]
      exact Or.inl (Or.inl ⟨i, rfl⟩)
    have hnorm := hD.2 _ hmem
    rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
    exact (abs_eq (by norm_num)).mp hnorm
  have hαω_unit : ∀ k : Fin l, (⟨α k, ω k⟩ : ℂ) ∈ unitCircle := by
    intro k
    have hmem : ((α k : ℂ) + Complex.I * ω k) ∈ spectrum ℂ (D.map Complex.ofReal) := by
      rw [← hspec_rj, hspec_diag]
      exact Or.inl (Or.inr ⟨k, rfl⟩)
    have hnorm := hD.2 _ hmem
    have heq : (⟨α k, ω k⟩ : ℂ) = (α k : ℂ) + Complex.I * ω k := by
      apply Complex.ext <;> simp
    simpa [mem_unitCircle, heq] using hnorm
  -- Permute `lam` and `(α, ω)` into sorted order via `Tuple.sort`.
  let σr : Equiv.Perm (Fin r) := Tuple.sort lam
  let σl : Equiv.Perm (Fin l) := Tuple.sort α
  let lam' : Fin r → ℝ := lam ∘ σr
  let α' : Fin l → ℝ := α ∘ σl
  let ω' : Fin l → ℝ := ω ∘ σl
  let πSum : (Fin r ⊕ Fin l × Fin 2) ≃ (Fin r ⊕ Fin l × Fin 2) :=
    Equiv.sumCongr σr (Equiv.prodCongr σl (Equiv.refl (Fin 2)))
  let τ : Equiv.Perm (Fin d) :=
    e.symm.trans ((Matrix.realJordanIndexEquiv r l).symm.trans
      (πSum.trans ((Matrix.realJordanIndexEquiv r l).trans e)))
  let Qmat : Matrix (Fin d) (Fin d) ℝ := fun i j ↦ if i = τ j then 1 else 0
  let Qinv : Matrix (Fin d) (Fin d) ℝ := fun i j ↦ if τ i = j then 1 else 0
  have hQinv : Qinv * Qmat = 1 := by
    ext p q
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (τ p)]
    · simp only [Qinv, Qmat, ↓reduceIte, one_mul, Equiv.apply_eq_iff_eq]
    · intro b _ hb; simp [Qinv, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQmul : Qmat * Qinv = 1 := by
    ext p q
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (τ.symm p)]
    · simp only [Qmat, Qinv, Equiv.apply_symm_apply, ↓reduceIte, one_mul]
    · intro b _ hb
      have : p ≠ τ b := fun h ↦ hb (by rw [h, Equiv.symm_apply_apply])
      simp [Qmat, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  let Q : Matrix.GeneralLinearGroup (Fin d) ℝ := ⟨Qmat, Qinv, hQmul, hQinv⟩
  let β : Fin (r + l) → ℂ := Fin.addCases (fun i ↦ (lam' i : ℂ)) (fun k ↦ ⟨α' k, ω' k⟩)
  have hβ_sorted : IsSortedRotTuple β := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      simp only [β, Fin.addCases_left, lam', Function.comp_apply]
      rcases hlam_pm1 (σr i) with h1 | hm1
      · left; simp [h1]
      · right; simp [hm1]
    · intro i j hij
      simp only [β, Fin.addCases_left, Complex.ofReal_re]
      exact Tuple.monotone_sort lam hij
    · intro k
      simp only [β, Fin.addCases_right]
      exact ⟨hαω_unit (σl k), hω (σl k)⟩
    · intro j k hjk
      simp only [β, Fin.addCases_right]
      exact Tuple.monotone_sort α hjk
  refine ⟨r, l, hrl, β, T * Q, hβ_sorted, ?_⟩
  have hconj : (T * Q)⁻¹.1 * D * (T * Q).1 = Q⁻¹.1 * (T⁻¹.1 * D * T.1) * Q.1 := by
    simp only [mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
  rw [hconj, hT]
  ext p q
  have hsub : (Qinv * ((Matrix.realJordanFin lam α ω).reindex e e) * Qmat) p q =
      ((Matrix.realJordanFin lam α ω).reindex e e) (τ p) (τ q) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (τ q)]
    · simp only [Qmat, ↓reduceIte, mul_one, Matrix.mul_apply]
      rw [Finset.sum_eq_single (τ p)]
      · simp [Qinv]
      · intro b _ hbp; simp [Qinv, Ne.symm hbp]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hbq; simp [Qmat, hbq]
    · intro h; exact absurd (Finset.mem_univ _) h
  change (Qinv * ((Matrix.realJordanFin lam α ω).reindex e e) * Qmat) p q =
    rotBlockDiag r l hrl β p q
  rw [hsub]
  unfold rotBlockDiag
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.realJordanFin_def, τ,
    Equiv.trans_apply, Equiv.symm_apply_apply]
  set p' := (Matrix.realJordanIndexEquiv r l).symm (e.symm p)
  set q' := (Matrix.realJordanIndexEquiv r l).symm (e.symm q)
  cases p' with
  | inl i₁ =>
    cases q' with
    | inl i₂ =>
      simp only [πSum, Equiv.sumCongr_apply, Sum.map_inl, Matrix.realJordanSum_inl_inl,
        Matrix.diagonal_apply, β, Fin.addCases_left, Complex.ofReal_re, lam', Function.comp_apply,
        EmbeddingLike.apply_eq_iff_eq]
    | inr jk₂ => simp [πSum]
  | inr jk₁ =>
    cases q' with
    | inl i₂ => simp [πSum]
    | inr jk₂ =>
      rcases jk₁ with ⟨j₁, k₁⟩
      rcases jk₂ with ⟨j₂, k₂⟩
      by_cases hj : j₁ = j₂
      · subst hj
        simp only [πSum, Equiv.sumCongr_apply, Sum.map_inr, Equiv.prodCongr_apply, Equiv.refl_apply,
          Prod.map_apply, Matrix.realJordanSum_inr_inr_same, β, Fin.addCases_right, α', ω',
          Function.comp_apply]
      · have hne : σl j₁ ≠ σl j₂ := fun h ↦ hj (σl.injective h)
        simp only [πSum, Equiv.sumCongr_apply, Sum.map_inr, Equiv.prodCongr_apply, Equiv.refl_apply,
          Prod.map_apply]
        rw [Matrix.realJordanSum_inr_inr_ne (hj := hne), Matrix.realJordanSum_inr_inr_ne (hj := hj)]

/-- Characteristic-polynomial roots multiset of `(rotBlockDiag r l h β).map Complex.ofReal`. -/
private theorem charpoly_roots_rotBlockDiag {d : ℕ} (r l : ℕ) (h : r + 2 * l = d)
    (β : Fin (r + l) → ℂ) :
    ((rotBlockDiag r l h β).map Complex.ofReal).charpoly.roots =
      Finset.univ.val.map
        (Matrix.realJordanEigenvalues
          (fun i : Fin r ↦ (β (Fin.castAdd l i)).re)
          (fun k : Fin l ↦ (β (Fin.natAdd r k)).re)
          (fun k : Fin l ↦ (β (Fin.natAdd r k)).im)) := by
  let lam : Fin r → ℝ := fun i ↦ (β (Fin.castAdd l i)).re
  let α : Fin l → ℝ := fun k ↦ (β (Fin.natAdd r k)).re
  let ω : Fin l → ℝ := fun k ↦ (β (Fin.natAdd r k)).im
  let e : Fin (r + 2 * l) ≃ Fin d := finCongr h
  have hre : ((rotBlockDiag r l h β).map Complex.ofReal).charpoly =
      ((Matrix.realJordanFin lam α ω).map Complex.ofReal).charpoly := by
    have hmap : (rotBlockDiag r l h β).map Complex.ofReal =
        ((Matrix.realJordanFin lam α ω).map Complex.ofReal).reindex e e := rfl
    rw [hmap, Matrix.charpoly_reindex]
  let Uc := Matrix.realJordanUnitaryGL r l
  have hconj : ((Matrix.realJordanFin lam α ω).map Complex.ofReal).charpoly =
      (Matrix.diagonal (Matrix.realJordanEigenvalues lam α ω)).charpoly := by
    have hcp : (Uc⁻¹.1 * (Matrix.realJordanFin lam α ω).map Complex.ofReal * Uc.1).charpoly =
        ((Matrix.realJordanFin lam α ω).map Complex.ofReal).charpoly := by
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Uc.mul_inv, Matrix.one_mul]
    rw [← hcp, Matrix.inv_mul_realJordanFin_mul]
  rw [hre, hconj, Matrix.charpoly_diagonal]
  have hprod : (∏ i : Fin (r + 2 * l), (X - C (Matrix.realJordanEigenvalues lam α ω i))) =
      ((Finset.univ.val.map (Matrix.realJordanEigenvalues lam α ω)).map
        fun a ↦ X - C a).prod := by
    rw [Multiset.map_map]
    rfl
  rw [hprod]
  exact Polynomial.roots_multiset_prod_X_sub_C _

/-- Uniqueness of `(r, l, β)` for `IsSortedRotTuple β` conjugated to `D`. -/
theorem sorted_rotBlockDiag_unique {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ}
    {r₁ l₁ r₂ l₂ : ℕ} {h₁ : r₁ + 2 * l₁ = d} {h₂ : r₂ + 2 * l₂ = d}
    {β₁ : Fin (r₁ + l₁) → ℂ} {β₂ : Fin (r₂ + l₂) → ℂ}
    (hsort₁ : IsSortedRotTuple β₁) (hsort₂ : IsSortedRotTuple β₂)
    {P₁ P₂ : Matrix.GeneralLinearGroup (Fin d) ℝ}
    (hP₁ : P₁.1 * D = rotBlockDiag r₁ l₁ h₁ β₁ * P₁.1)
    (hP₂ : P₂.1 * D = rotBlockDiag r₂ l₂ h₂ β₂ * P₂.1) :
    ∃ (_hr : r₁ = r₂) (_hl : l₁ = l₂),
      ∀ i : Fin (r₁ + l₁), β₁ i = β₂ (finCongr (by omega) i) := by
  have hsim : ∀ (P : Matrix.GeneralLinearGroup (Fin d) ℝ) (J : Matrix (Fin d) (Fin d) ℝ),
      P.1 * D = J * P.1 → (J.map Complex.ofReal).charpoly = (D.map Complex.ofReal).charpoly := by
    intro P J hPJ
    have hJ : J = P.1 * D * P⁻¹.1 := by
      calc J = J * (P.1 * P⁻¹.1) := by simp
        _ = (J * P.1) * P⁻¹.1 := by rw [Matrix.mul_assoc]
        _ = P.1 * D * P⁻¹.1 := by rw [hPJ]
    obtain ⟨Pc, hPc, hPc_inv⟩ := gl_map_ofReal P
    have hJc : J.map Complex.ofReal = Pc.1 * D.map Complex.ofReal * Pc⁻¹.1 := by
      change Complex.ofRealHom.mapMatrix J = _
      rw [hJ, map_mul, map_mul, hPc, hPc_inv]; rfl
    rw [hJc, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Pc.inv_mul, Matrix.one_mul]
  have hroots_eq :
      ((rotBlockDiag r₁ l₁ h₁ β₁).map Complex.ofReal).charpoly.roots =
      ((rotBlockDiag r₂ l₂ h₂ β₂).map Complex.ofReal).charpoly.roots := by
    rw [hsim P₁ _ hP₁, hsim P₂ _ hP₂]
  rw [charpoly_roots_rotBlockDiag, charpoly_roots_rotBlockDiag] at hroots_eq
  have hsplit : ∀ {r l : ℕ} (β : Fin (r + l) → ℂ), IsSortedRotTuple β →
      let M := Finset.univ.val.map
        (Matrix.realJordanEigenvalues
          (fun i : Fin r ↦ (β (Fin.castAdd l i)).re)
          (fun k : Fin l ↦ (β (Fin.natAdd r k)).re)
          (fun k : Fin l ↦ (β (Fin.natAdd r k)).im))
      (M.filter fun z : ℂ ↦ z.im = 0) =
        Finset.univ.val.map (fun i : Fin r ↦ β (Fin.castAdd l i)) ∧
      (M.filter fun z : ℂ ↦ 0 < z.im) =
        Finset.univ.val.map (fun k : Fin l ↦ β (Fin.natAdd r k)) := by
    intro r l β hsort M
    let e := Matrix.realJordanIndexEquiv r l
    have hM_sum : M = (Finset.univ : Finset (Fin r ⊕ Fin l × Fin 2)).val.map
        (Matrix.realJordanEigenvaluesSum
          (fun i : Fin r ↦ (β (Fin.castAdd l i)).re)
          (fun k : Fin l ↦ (β (Fin.natAdd r k)).re)
          (fun k : Fin l ↦ (β (Fin.natAdd r k)).im)) := by
      have huniv : (Finset.univ : Finset (Fin (r + 2 * l))).val =
          (Finset.univ : Finset (Fin r ⊕ Fin l × Fin 2)).val.map e := by
        simp
      dsimp only [M]
      rw [huniv, Multiset.map_map]
      refine Multiset.map_congr rfl fun x _ ↦ ?_
      simp [e]
    have hsum_decomp : (Finset.univ : Finset (Fin r ⊕ Fin l × Fin 2)).val =
        (Finset.univ : Finset (Fin r)).val.map Sum.inl +
        (Finset.univ : Finset (Fin l)).val.map (fun k ↦ Sum.inr (k, (0 : Fin 2))) +
        (Finset.univ : Finset (Fin l)).val.map (fun k ↦ Sum.inr (k, (1 : Fin 2))) := by
      have hfilt : ∀ {n : ℕ} (a : Fin n),
          (Multiset.filter (fun x : Fin n ↦ a = x) Finset.univ.val).card = 1 := fun {n} a ↦ by
        have h : Multiset.filter (fun x : Fin n ↦ a = x) Finset.univ.val =
            (Finset.univ.filter fun x : Fin n ↦ x = a).val := by
          ext x; simp [eq_comm]
        rw [h]; change (Finset.univ.filter fun x : Fin n ↦ x = a).card = 1
        simp [Finset.filter_eq']
      ext x
      cases x with
      | inl i =>
        simp only [Multiset.count_add, Multiset.count_map]
        have h1 : Multiset.count (Sum.inl i : Fin r ⊕ Fin l × Fin 2) Finset.univ.val = 1 := by simp
        rw [h1]
        simp [hfilt i]
      | inr jk =>
        rcases jk with ⟨j, k⟩
        simp only [Multiset.count_add, Multiset.count_map]
        have h1 : Multiset.count (Sum.inr (j, k) : Fin r ⊕ Fin l × Fin 2) Finset.univ.val = 1 := by
          simp
        rw [h1]
        fin_cases k <;> simp [hfilt j]
    have hM_three : M =
        (Finset.univ.val.map fun i : Fin r ↦ β (Fin.castAdd l i)) +
        (Finset.univ.val.map fun k : Fin l ↦ starRingEnd ℂ (β (Fin.natAdd r k))) +
        (Finset.univ.val.map fun k : Fin l ↦ β (Fin.natAdd r k)) := by
      rw [hM_sum, hsum_decomp, Multiset.map_add, Multiset.map_add, Multiset.map_map,
        Multiset.map_map, Multiset.map_map]
      congr 1
      · congr 1
        · refine Multiset.map_congr rfl fun i _ ↦ ?_
          simp only [Function.comp_def, Matrix.realJordanEigenvaluesSum_inl]
          rcases hsort.1 i with h | h <;> simp [h]
        · refine Multiset.map_congr rfl fun k _ ↦ ?_
          simp only [Function.comp_def, Matrix.realJordanEigenvaluesSum_inr_zero]
          apply Complex.ext <;> simp
      · refine Multiset.map_congr rfl fun k _ ↦ ?_
        simp only [Function.comp_def, Matrix.realJordanEigenvaluesSum_inr_one]
        apply Complex.ext <;> simp
    have him0 : ∀ i : Fin r, (β (Fin.castAdd l i)).im = 0 := fun i ↦ by
      rcases hsort.1 i with h | h <;> simp [h]
    have him_pos : ∀ k : Fin l, 0 < (β (Fin.natAdd r k)).im := fun k ↦ (hsort.2.2.1 k).2
    have him_neg : ∀ k : Fin l, (starRingEnd ℂ (β (Fin.natAdd r k))).im < 0 := fun k ↦ by
      simp [him_pos k]
    constructor
    · rw [hM_three, Multiset.filter_add, Multiset.filter_add, Multiset.filter_map,
        Multiset.filter_map, Multiset.filter_map]
      have h1 : (Finset.univ : Finset (Fin r)).val.filter
          (fun i ↦ ((fun z : ℂ ↦ z.im = 0) ∘ fun i ↦ β (Fin.castAdd l i)) i) =
          Finset.univ.val := Multiset.filter_eq_self.mpr fun i _ ↦ him0 i
      have h2 : (Finset.univ : Finset (Fin l)).val.filter
          (fun k ↦ ((fun z : ℂ ↦ z.im = 0) ∘ fun k ↦ starRingEnd ℂ (β (Fin.natAdd r k))) k) =
          0 := Multiset.filter_eq_nil.mpr fun k _ ↦ (him_neg k).ne
      have h3 : (Finset.univ : Finset (Fin l)).val.filter
          (fun k ↦ ((fun z : ℂ ↦ z.im = 0) ∘ fun k ↦ β (Fin.natAdd r k)) k) =
          0 := Multiset.filter_eq_nil.mpr fun k _ ↦ (him_pos k).ne'
      rw [h1, h2, h3]
      simp
    · rw [hM_three, Multiset.filter_add, Multiset.filter_add, Multiset.filter_map,
        Multiset.filter_map, Multiset.filter_map]
      have h1 : (Finset.univ : Finset (Fin r)).val.filter
          (fun i ↦ ((fun z : ℂ ↦ 0 < z.im) ∘ fun i ↦ β (Fin.castAdd l i)) i) =
          0 := Multiset.filter_eq_nil.mpr fun i _ ↦ by
            change ¬(0 < (β (Fin.castAdd l i)).im); rw [him0 i]; exact lt_irrefl 0
      have h2 : (Finset.univ : Finset (Fin l)).val.filter
          (fun k ↦ ((fun z : ℂ ↦ 0 < z.im) ∘ fun k ↦ starRingEnd ℂ (β (Fin.natAdd r k))) k) =
          0 := Multiset.filter_eq_nil.mpr fun k _ ↦ not_lt.mpr (him_neg k).le
      have h3 : (Finset.univ : Finset (Fin l)).val.filter
          (fun k ↦ ((fun z : ℂ ↦ 0 < z.im) ∘ fun k ↦ β (Fin.natAdd r k)) k) =
          Finset.univ.val := Multiset.filter_eq_self.mpr fun k _ ↦ him_pos k
      rw [h1, h2, h3]
      simp
  obtain ⟨hreal₁, hpos₁⟩ := hsplit β₁ hsort₁
  obtain ⟨hreal₂, hpos₂⟩ := hsplit β₂ hsort₂
  have hreal_eq : Finset.univ.val.map (fun i : Fin r₁ ↦ β₁ (Fin.castAdd l₁ i)) =
      Finset.univ.val.map (fun i : Fin r₂ ↦ β₂ (Fin.castAdd l₂ i)) := by
    rw [← hreal₁, ← hreal₂, hroots_eq]
  have hpos_eq : Finset.univ.val.map (fun k : Fin l₁ ↦ β₁ (Fin.natAdd r₁ k)) =
      Finset.univ.val.map (fun k : Fin l₂ ↦ β₂ (Fin.natAdd r₂ k)) := by
    rw [← hpos₁, ← hpos₂, hroots_eq]
  have hr : r₁ = r₂ := by
    have := congrArg Multiset.card hreal_eq
    simpa using this
  have hl : l₁ = l₂ := by omega
  subst hr; subst hl
  refine ⟨rfl, rfl, ?_⟩
  have hmono_eq : ∀ {m : ℕ} (f g : Fin m → ℝ),
      (∀ i j : Fin m, i ≤ j → f i ≤ f j) →
      (∀ i j : Fin m, i ≤ j → g i ≤ g j) →
      Finset.univ.val.map f = Finset.univ.val.map g → f = g := by
    intro m f g hf hg hm
    have hperm : (List.ofFn f).Perm (List.ofFn g) := by
      rw [← Multiset.coe_eq_coe]
      have hcoe : ∀ u : Fin m → ℝ, (↑(List.ofFn u) : Multiset ℝ) = Finset.univ.val.map u := by
        intro u
        rw [List.ofFn_eq_map, ← Multiset.map_coe]
        rfl
      rw [hcoe f, hcoe g, hm]
    have hpf : (List.ofFn f).Pairwise (· ≤ ·) :=
      List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
        simp only [List.length_ofFn] at hi hj
        simp only [List.getElem_ofFn]
        exact hf ⟨i, hi⟩ ⟨j, hj⟩ (Fin.mk_le_mk.mpr hij.le)
    have hpg : (List.ofFn g).Pairwise (· ≤ ·) :=
      List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
        simp only [List.length_ofFn] at hi hj
        simp only [List.getElem_ofFn]
        exact hg ⟨i, hi⟩ ⟨j, hj⟩ (Fin.mk_le_mk.mpr hij.le)
    have hlist_eq : List.ofFn f = List.ofFn g :=
      hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) hpf hpg
    funext i
    have hi : i.val < (List.ofFn f).length := by simp
    have := congrArg (fun L ↦ L[i.val]?) hlist_eq
    simpa [List.getElem?_ofFn] using this
  have hre_r : (fun i : Fin r₁ ↦ (β₁ (Fin.castAdd l₁ i)).re) =
      fun i : Fin r₁ ↦ (β₂ (Fin.castAdd l₁ i)).re := by
    refine hmono_eq _ _ hsort₁.2.1 hsort₂.2.1 ?_
    have := congrArg (Multiset.map Complex.re) hreal_eq
    simpa [Multiset.map_map, Function.comp_def] using this
  have hre_l : (fun k : Fin l₁ ↦ (β₁ (Fin.natAdd r₁ k)).re) =
      fun k : Fin l₁ ↦ (β₂ (Fin.natAdd r₁ k)).re := by
    refine hmono_eq _ _ hsort₁.2.2.2 hsort₂.2.2.2 ?_
    have := congrArg (Multiset.map Complex.re) hpos_eq
    simpa [Multiset.map_map, Function.comp_def] using this
  intro i
  change β₁ i = β₂ i
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · apply Complex.ext
    · exact congrFun hre_r a
    · rcases hsort₁.1 a with h1 | h1 <;> rcases hsort₂.1 a with h2 | h2 <;> simp [h1, h2]
  · apply Complex.ext
    · exact congrFun hre_l b
    · have hre_eq : (β₁ (Fin.natAdd r₁ b)).re = (β₂ (Fin.natAdd r₁ b)).re := congrFun hre_l b
      have hsq1 : (β₁ (Fin.natAdd r₁ b)).re ^ 2 + (β₁ (Fin.natAdd r₁ b)).im ^ 2 = 1 := by
        have hns := Complex.normSq_eq_norm_sq (β₁ (Fin.natAdd r₁ b))
        rw [show ‖β₁ (Fin.natAdd r₁ b)‖ = 1 from (hsort₁.2.2.1 b).1, one_pow,
          Complex.normSq_apply] at hns
        simpa [sq] using hns
      have hsq2 : (β₂ (Fin.natAdd r₁ b)).re ^ 2 + (β₂ (Fin.natAdd r₁ b)).im ^ 2 = 1 := by
        have hns := Complex.normSq_eq_norm_sq (β₂ (Fin.natAdd r₁ b))
        rw [show ‖β₂ (Fin.natAdd r₁ b)‖ = 1 from (hsort₂.2.2.1 b).1, one_pow,
          Complex.normSq_apply] at hns
        simpa [sq] using hns
      have hp1 : 0 < (β₁ (Fin.natAdd r₁ b)).im := (hsort₁.2.2.1 b).2
      have hp2 : 0 < (β₂ (Fin.natAdd r₁ b)).im := (hsort₂.2.2.1 b).2
      rw [hre_eq] at hsq1
      nlinarith

/-! ### Exact description of `rotClosure D` and Lemma 5 (`thm:rotation-matrix-closure`) -/

private theorem conj_rotBlockDiag_pow {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ}
    {r l : ℕ} {h : r + 2 * l = d} {β : Fin (r + l) → ℂ}
    (hβ : IsSortedRotTuple β) {P : Matrix.GeneralLinearGroup (Fin d) ℝ}
    (hP : P⁻¹.1 * D * P.1 = rotBlockDiag r l h β) (n : ℕ) :
    D ^ n = P.1 * rotBlockDiag r l h (fun i ↦ β i ^ n) * P⁻¹.1 := by
  have hβ_im0 : ∀ i : Fin r, (β (Fin.castAdd l i)).im = 0 := fun i ↦ by
    rcases hβ.1 i with h | h <;> simp [h]
  have hD_eq : D = P.1 * rotBlockDiag r l h β * P⁻¹.1 := by
    calc D = P.1 * (P⁻¹.1 * D * P.1) * P⁻¹.1 := by
          simp only [Matrix.mul_assoc, P.mul_inv, Matrix.mul_one]
          rw [← Matrix.mul_assoc, P.mul_inv, Matrix.one_mul]
      _ = P.1 * rotBlockDiag r l h β * P⁻¹.1 := by rw [hP]
  have hconj_pow : (P.1 * rotBlockDiag r l h β * P⁻¹.1) ^ n =
      P.1 * (rotBlockDiag r l h β) ^ n * P⁻¹.1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, ih]
      calc P.1 * rotBlockDiag r l h β ^ n * P⁻¹.1 * (P.1 * rotBlockDiag r l h β * P⁻¹.1)
          = P.1 * rotBlockDiag r l h β ^ n * (P⁻¹.1 * P.1) * rotBlockDiag r l h β * P⁻¹.1 := by
            simp [Matrix.mul_assoc]
        _ = P.1 * (rotBlockDiag r l h β ^ n * rotBlockDiag r l h β) * P⁻¹.1 := by
            simp [Matrix.mul_assoc]
  rw [hD_eq, hconj_pow, rotBlockDiag_pow r l h hβ_im0 n]

/-- Exact characterization of `rotClosure D` via a real-Jordan block conjugate `P⁻¹ D P = f(β)`:
`rotClosure D = { P * rotBlockDiag r l h z * P⁻¹ | z ∈ kroneckerSet β }`. -/
theorem rotClosure_eq_conj_image {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ}
    {r l : ℕ} {h : r + 2 * l = d} {β : Fin (r + l) → ℂ}
    (hβ : IsSortedRotTuple β) {P : Matrix.GeneralLinearGroup (Fin d) ℝ}
    (hP : P⁻¹.1 * D * P.1 = rotBlockDiag r l h β) :
    rotClosure D = (fun z ↦ P.1 * rotBlockDiag r l h z * P⁻¹.1) '' kroneckerSet β := by
  let g : (Fin (r + l) → ℂ) → Matrix (Fin d) (Fin d) ℝ :=
    fun z ↦ P.1 * rotBlockDiag r l h z * P⁻¹.1
  have hg_cont : Continuous g :=
    (continuous_const.mul (continuous_rotBlockDiag r l h)).mul continuous_const
  have hDpow : ∀ n : ℕ, D ^ n = g (fun i ↦ β i ^ n) := conj_rotBlockDiag_pow hβ hP
  have hrange : Set.range (fun n : ℕ ↦ D ^ n) =
      g '' { z : Fin (r + l) → ℂ | ∃ n : ℕ, z = fun i ↦ β i ^ n } := by
    ext A
    simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨fun i ↦ β i ^ n, ⟨n, rfl⟩, (hDpow n).symm⟩
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, hDpow n⟩
  have hK_eq := kronecker_closure (isSortedRotTuple_unitCircle hβ)
  apply Set.Subset.antisymm
  · refine rotClosure_subset_of_isClosed ((kroneckerSet_isCompact β).image hg_cont).isClosed
      fun n ↦ ?_
    rw [hDpow n]
    refine ⟨fun i ↦ β i ^ n, ?_, rfl⟩
    rw [hK_eq]
    exact subset_closure ⟨n, rfl⟩
  · intro A hA
    rw [mem_rotClosure_iff, hrange]
    rw [hK_eq] at hA
    exact image_closure_subset_closure_image hg_cont hA

/-- **Lemma 5(a) (`thm:rotation-matrix-closure`, compactness)**: `rotClosure D` is compact. -/
theorem rotClosure_isCompact {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ} (hD : IsRotationMatrix D) :
    IsCompact (rotClosure D) := by
  obtain ⟨r, l, h, β, P, hβ, hP⟩ := exists_sorted_rotBlockDiag hD
  rw [rotClosure_eq_conj_image hβ hP]
  exact (kroneckerSet_isCompact β).image
    ((continuous_const.mul (continuous_rotBlockDiag r l h)).mul continuous_const)

/-- **Lemma 5(b) (`thm:rotation-matrix-closure`, repaired)**: Every `A ∈ rotClosure D` satisfies
`|det A| = 1` and `IsUnit A`, and there exists `b > 0` such that `matOpNorm A ≤ b` and
`matOpNorm A⁻¹ ≤ b` for all `A ∈ rotClosure D`. -/
theorem rotation_matrix_closure_det_norm {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ}
    (hD : IsRotationMatrix D) :
    (∀ A ∈ rotClosure D, |A.det| = 1 ∧ IsUnit A) ∧
      ∃ b : ℝ, 0 < b ∧ ∀ A ∈ rotClosure D, matOpNorm A ≤ b ∧ matOpNorm A⁻¹ ≤ b := by
  obtain ⟨r, l, h, β, P, hβ, hP⟩ := exists_sorted_rotBlockDiag hD
  rw [rotClosure_eq_conj_image hβ hP]
  have hdetPinv : P.1.det * P⁻¹.1.det = 1 := by
    rw [← Matrix.det_mul, P.mul_inv, Matrix.det_one]
  refine ⟨?_, max 1 (matOpNorm P.1 * matOpNorm P⁻¹.1),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hprops := rotBlockDiag_orthogonal_props r l h (mem_kroneckerSet_real_sign hβ hz)
      (fun k ↦ hz.1 (Fin.natAdd r k))
    have hdet : |(P.1 * rotBlockDiag r l h z * P⁻¹.1).det| = 1 := by
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdetPinv, one_mul]
      exact hprops.2.2.1
    refine ⟨hdet, (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ?_)⟩
    intro h0; rw [h0, abs_zero] at hdet; norm_num at hdet
  · rintro _ ⟨z, hz, rfl⟩
    have hprops := rotBlockDiag_orthogonal_props r l h (mem_kroneckerSet_real_sign hβ hz)
      (fun k ↦ hz.1 (Fin.natAdd r k))
    have hA_norm : matOpNorm (P.1 * rotBlockDiag r l h z * P⁻¹.1) ≤
        matOpNorm P.1 * matOpNorm P⁻¹.1 := by
      calc matOpNorm (P.1 * rotBlockDiag r l h z * P⁻¹.1)
          ≤ matOpNorm (P.1 * rotBlockDiag r l h z) * matOpNorm P⁻¹.1 := matOpNorm_mul_le _ _
        _ ≤ (matOpNorm P.1 * matOpNorm (rotBlockDiag r l h z)) * matOpNorm P⁻¹.1 :=
            mul_le_mul_of_nonneg_right (matOpNorm_mul_le _ _) (matOpNorm_nonneg _)
        _ ≤ (matOpNorm P.1 * 1) * matOpNorm P⁻¹.1 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hprops.2.2.2.2.1 (matOpNorm_nonneg _)) (matOpNorm_nonneg _)
        _ = matOpNorm P.1 * matOpNorm P⁻¹.1 := by rw [mul_one]
    have hinv_eq : (P.1 * rotBlockDiag r l h z * P⁻¹.1)⁻¹ =
        P.1 * (rotBlockDiag r l h z)⁻¹ * P⁻¹.1 := by
      refine Matrix.inv_eq_left_inv ?_
      have hmul_inv : (rotBlockDiag r l h z)⁻¹ * rotBlockDiag r l h z = 1 := by
        rw [Matrix.inv_eq_left_inv hprops.1, hprops.1]
      calc P.1 * (rotBlockDiag r l h z)⁻¹ * P⁻¹.1 * (P.1 * rotBlockDiag r l h z * P⁻¹.1)
          = P.1 * (rotBlockDiag r l h z)⁻¹ * (P⁻¹.1 * P.1) * rotBlockDiag r l h z * P⁻¹.1 := by
            simp [Matrix.mul_assoc]
        _ = P.1 * ((rotBlockDiag r l h z)⁻¹ * rotBlockDiag r l h z) * P⁻¹.1 := by
            simp [Matrix.mul_assoc]
        _ = 1 := by rw [hmul_inv, Matrix.mul_one, P.mul_inv]
    have hAinv_norm : matOpNorm (P.1 * rotBlockDiag r l h z * P⁻¹.1)⁻¹ ≤
        matOpNorm P.1 * matOpNorm P⁻¹.1 := by
      rw [hinv_eq]
      calc matOpNorm (P.1 * (rotBlockDiag r l h z)⁻¹ * P⁻¹.1)
          ≤ matOpNorm (P.1 * (rotBlockDiag r l h z)⁻¹) * matOpNorm P⁻¹.1 := matOpNorm_mul_le _ _
        _ ≤ (matOpNorm P.1 * matOpNorm (rotBlockDiag r l h z)⁻¹) * matOpNorm P⁻¹.1 :=
            mul_le_mul_of_nonneg_right (matOpNorm_mul_le _ _) (matOpNorm_nonneg _)
        _ ≤ (matOpNorm P.1 * 1) * matOpNorm P⁻¹.1 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hprops.2.2.2.2.2 (matOpNorm_nonneg _)) (matOpNorm_nonneg _)
        _ = matOpNorm P.1 * matOpNorm P⁻¹.1 := by rw [mul_one]
    exact ⟨hA_norm.trans (le_max_right _ _), hAinv_norm.trans (le_max_right _ _)⟩

/-- **Lemma 5(c) (`thm:rotation-matrix-closure`, infinite visits)**: For every open subset
`O ⊆ ℝ^{d × d}` meeting `rotClosure D`, there exist infinitely many `n : ℕ` with `D^n ∈ O`. -/
theorem rotation_matrix_closure_infinitely_often {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ}
    (hD : IsRotationMatrix D) {O : Set (Matrix (Fin d) (Fin d) ℝ)} (hO : IsOpen O)
    (hne : (O ∩ rotClosure D).Nonempty) :
    { n : ℕ | D ^ n ∈ O }.Infinite := by
  obtain ⟨r, l, h, β, P, hβ, hP⟩ := exists_sorted_rotBlockDiag hD
  rw [rotClosure_eq_conj_image hβ hP] at hne
  obtain ⟨_, hAO, z, hzK, rfl⟩ := hne
  let g : (Fin (r + l) → ℂ) → Matrix (Fin d) (Fin d) ℝ :=
    fun w ↦ P.1 * rotBlockDiag r l h w * P⁻¹.1
  have hg_cont : Continuous g :=
    (continuous_const.mul (continuous_rotBlockDiag r l h)).mul continuous_const
  have hU_open : IsOpen (g ⁻¹' O) := hO.preimage hg_cont
  have hinf := kronecker_uniform_recurrence (isSortedRotTuple_unitCircle hβ) hU_open hzK hAO
  refine hinf.mono fun n hn ↦ ?_
  have hDpow : D ^ n = g (fun i ↦ β i ^ n) := conj_rotBlockDiag_pow hβ hP n
  simpa only [Set.mem_ofPred_eq, Set.mem_preimage, hDpow] using hn

/-! ### Lemma 6 (`thm:rotation-with-open sets`): Orbit of an open set under a rotation matrix -/

/-- **Lemma 6(a) (`thm:rotation-with-open sets`)**: For every `n : ℕ` and set `O ⊆ ℝ^d`,
`D^n · O ⊆ 𝒟 · O`. -/
theorem rotation_with_open_sets_subset {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ)
    (O : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    matImage (D ^ n) O ⊆ matSetImage (rotClosure D) O := by
  intro y hy
  rw [mem_matImage] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact mem_matSetImage.mpr ⟨D ^ n, pow_mem_rotClosure D n, x, hx, rfl⟩

/-- **Lemma 6(b) (`thm:rotation-with-open sets`)**: For every open `O ⊆ ℝ^d` and `y ∈ 𝒟 · O`,
there exists `ε > 0` such that `Metric.ball y ε ⊆ D^n · O` for infinitely many `n : ℕ`. -/
theorem rotation_with_open_sets_ball {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ}
    (hD : IsRotationMatrix D) {O : Set (EuclideanSpace ℝ (Fin d))} (hO : IsOpen O)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ matSetImage (rotClosure D) O) :
    ∃ ε > 0, { n : ℕ | Metric.ball y ε ⊆ matImage (D ^ n) O }.Infinite := by
  rw [mem_matSetImage] at hy
  obtain ⟨A, hA_mem, z, hzO, hy_eq⟩ := hy
  obtain ⟨hdet_unit, b, hb_pos, hnorm_bdd⟩ := rotation_matrix_closure_det_norm hD
  obtain ⟨r, hr_pos, hball_z⟩ := Metric.isOpen_iff.mp hO z hzO
  let ε : ℝ := (r / 2) / b
  have hε_pos : 0 < ε := by positivity
  let δ : ℝ := (r / 2) / (b * (‖z‖ + 1))
  have hδ_pos : 0 < δ := by positivity
  let U : Set (Matrix (Fin d) (Fin d) ℝ) := { X | matOpNorm (X - A) < δ }
  have hU_open : IsOpen U :=
    isOpen_lt ((continuous_matOpNorm d).comp (continuous_id.sub continuous_const)) continuous_const
  have hAU : A ∈ U := by
    simpa only [U, Set.mem_ofPred_eq, sub_self, matOpNorm_zero] using hδ_pos
  have hinf := rotation_matrix_closure_infinitely_often hD hU_open ⟨A, hAU, hA_mem⟩
  refine ⟨ε, hε_pos, hinf.mono fun n hn ↦ ?_⟩
  have hDn_mem : D ^ n ∈ rotClosure D := pow_mem_rotClosure D n
  have hDn_unit : IsUnit (D ^ n) := (hdet_unit _ hDn_mem).2
  have hDn_inv_norm : matOpNorm (D ^ n)⁻¹ ≤ b := (hnorm_bdd _ hDn_mem).2
  have hDn_mul_inv : (D ^ n) * (D ^ n)⁻¹ = 1 := Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp hDn_unit)
  have hDn_inv_mul : (D ^ n)⁻¹ * (D ^ n) = 1 := Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp hDn_unit)
  intro w hw
  rw [Metric.mem_ball, dist_eq_norm] at hw
  let x : EuclideanSpace ℝ (Fin d) := Matrix.toEuclideanLin (D ^ n)⁻¹ w
  have hDx : Matrix.toEuclideanLin (D ^ n) x = w := by
    simp only [x, ← toEuclideanLin_mul_apply, hDn_mul_inv]
    ext i; simp
  have hxO : x ∈ O := by
    apply hball_z
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : x - z = Matrix.toEuclideanLin (D ^ n)⁻¹ ((w - y) +
        Matrix.toEuclideanLin (A - D ^ n) z) := by
      have hz_eq : z = Matrix.toEuclideanLin (D ^ n)⁻¹ (Matrix.toEuclideanLin (D ^ n) z) := by
        rw [← toEuclideanLin_mul_apply, hDn_inv_mul]
        ext i; simp
      conv_lhs => rw [hz_eq]
      rw [← map_sub]
      congr 1
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, toEuclideanLin_apply_ofLp, ← hy_eq,
        Matrix.sub_mulVec, Pi.sub_apply]
      ring
    rw [hdiff]
    have h1 : ‖Matrix.toEuclideanLin (D ^ n)⁻¹ ((w - y) + Matrix.toEuclideanLin (A - D ^ n) z)‖ ≤
        matOpNorm (D ^ n)⁻¹ * ‖(w - y) + Matrix.toEuclideanLin (A - D ^ n) z‖ :=
      norm_toEuclideanLin_le _ _
    have h2 : ‖(w - y) + Matrix.toEuclideanLin (A - D ^ n) z‖ ≤
        ‖w - y‖ + ‖Matrix.toEuclideanLin (A - D ^ n) z‖ := norm_add_le _ _
    have h3 : ‖Matrix.toEuclideanLin (A - D ^ n) z‖ ≤ matOpNorm (A - D ^ n) * ‖z‖ :=
      norm_toEuclideanLin_le _ _
    have h4 : matOpNorm (A - D ^ n) = matOpNorm (D ^ n - A) := by
      have hneg : A - D ^ n = -(D ^ n - A) := by abel
      rw [hneg, matOpNorm_neg]
    have h5 : matOpNorm (D ^ n - A) < δ := hn
    have hterm1 : b * ‖w - y‖ < r / 2 := by
      calc b * ‖w - y‖ < b * ε := mul_lt_mul_of_pos_left hw hb_pos
        _ = r / 2 := mul_div_cancel₀ _ hb_pos.ne'
    have hterm2 : b * (matOpNorm (D ^ n - A) * ‖z‖) < r / 2 := by
      have hzn : ‖z‖ < ‖z‖ + 1 := by linarith
      calc b * (matOpNorm (D ^ n - A) * ‖z‖)
          ≤ b * (δ * ‖z‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h5.le (norm_nonneg z)) hb_pos.le
        _ < b * (δ * (‖z‖ + 1)) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hzn hδ_pos) hb_pos
        _ = r / 2 := by
            simp only [δ]
            have hnz : b * (‖z‖ + 1) ≠ 0 := by positivity
            field_simp [hb_pos.ne', hnz]
    have hcomb : matOpNorm (D ^ n)⁻¹ * (‖w - y‖ + matOpNorm (D ^ n - A) * ‖z‖) ≤
        b * (‖w - y‖ + matOpNorm (D ^ n - A) * ‖z‖) :=
      mul_le_mul_of_nonneg_right hDn_inv_norm
        (add_nonneg (norm_nonneg _) (mul_nonneg (matOpNorm_nonneg _) (norm_nonneg _)))
    rw [h4] at h3
    have h123 : ‖Matrix.toEuclideanLin (D ^ n)⁻¹ ((w - y) + Matrix.toEuclideanLin (A - D ^ n) z)‖ ≤
        matOpNorm (D ^ n)⁻¹ * (‖w - y‖ + matOpNorm (D ^ n - A) * ‖z‖) :=
      h1.trans (mul_le_mul_of_nonneg_left (h2.trans (add_le_add le_rfl h3)) (matOpNorm_nonneg _))
    linarith
  exact mem_matImage.mpr ⟨x, hxO, hDx⟩

/-- For any `A₀ ∈ rotClosure D` and any open neighborhood `U` meeting `rotClosure D`, there exist
`n : ℕ` and `B ∈ U ∩ rotClosure D` such that `D ^ n * B = A₀`. -/
theorem exists_pow_mul_mem_rotClosure_of_open {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ}
    (hD : IsRotationMatrix D) {A₀ : Matrix (Fin d) (Fin d) ℝ} (hA₀ : A₀ ∈ rotClosure D)
    {U : Set (Matrix (Fin d) (Fin d) ℝ)} (hU : IsOpen U)
    (hne : (U ∩ rotClosure D).Nonempty) :
    ∃ n : ℕ, ∃ B ∈ rotClosure D, B ∈ U ∧ D ^ n * B = A₀ := by
  obtain ⟨r, l, h, β, P, hβ, hP⟩ := exists_sorted_rotBlockDiag hD
  have hrot := rotClosure_eq_conj_image hβ hP
  rw [hrot] at hA₀ hne
  obtain ⟨z₀, hz₀K, hA₀_eq⟩ := hA₀
  obtain ⟨_, hBU, w, hwK, rfl⟩ := hne
  have hunit_mul_star : ∀ c : ℂ, c ∈ unitCircle → c * star c = 1 := fun c hc ↦ by
    rw [mem_unitCircle] at hc
    change c * starRingEnd ℂ c = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc, one_pow, Complex.ofReal_one]
  let q : Fin (r + l) → ℂ := fun i ↦ z₀ i * star (w i)
  have hqK : q ∈ kroneckerSet β := by
    refine ⟨fun i ↦ ?_, fun k hk ↦ ?_⟩
    · rw [mem_unitCircle, norm_mul, norm_star, mem_unitCircle.mp (hz₀K.1 i),
        mem_unitCircle.mp (hwK.1 i), mul_one]
    · simp only [q, mem_multRelSet]
      have hw_nz : ∀ i, w i ≠ 0 := fun i h0 ↦ by
        have := mem_unitCircle.mp (hwK.1 i)
        rw [h0, norm_zero] at this; norm_num at this
      have hstar_inv : ∀ i, star (w i) = (w i)⁻¹ := fun i ↦ by
        apply mul_left_cancel₀ (hw_nz i)
        rw [hunit_mul_star _ (hwK.1 i), mul_inv_cancel₀ (hw_nz i)]
      simp_rw [hstar_inv, mul_zpow, inv_zpow, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      rw [hz₀K.2 hk, hwK.2 hk, inv_one, mul_one]
  let h_conj : (Fin (r + l) → ℂ) → Matrix (Fin d) (Fin d) ℝ :=
    fun z ↦ P.1 * rotBlockDiag r l h (fun i ↦ star (z i) * z₀ i) * P⁻¹.1
  have hh_cont : Continuous h_conj :=
    (continuous_const.mul ((continuous_rotBlockDiag r l h).comp
      (continuous_pi fun i ↦
        (Complex.continuous_conj.comp (continuous_apply i)).mul continuous_const))).mul
      continuous_const
  have hq_pre : h_conj q ∈ U := by
    have hqw : (fun i ↦ star (q i) * z₀ i) = w := by
      ext i
      simp only [q, star_mul', star_star]
      calc star (z₀ i) * w i * z₀ i
          = w i * (z₀ i * star (z₀ i)) := by ring
        _ = w i := by rw [hunit_mul_star _ (hz₀K.1 i), mul_one]
    change (P.1 * rotBlockDiag r l h (fun i ↦ star (q i) * z₀ i) * P⁻¹.1) ∈ U
    rw [hqw]
    exact hBU
  have hinf := kronecker_uniform_recurrence (isSortedRotTuple_unitCircle hβ)
    (hU.preimage hh_cont) hqK hq_pre
  obtain ⟨n, hn⟩ := hinf.nonempty
  refine ⟨n, h_conj (fun i ↦ β i ^ n), ?_, hn, ?_⟩
  · rw [hrot]
    refine ⟨fun i ↦ star (β i ^ n) * z₀ i, ⟨fun i ↦ ?_, fun k hk ↦ ?_⟩, rfl⟩
    · rw [mem_unitCircle, norm_mul, norm_star, norm_pow,
        mem_unitCircle.mp (isSortedRotTuple_unitCircle hβ i), one_pow,
        mem_unitCircle.mp (hz₀K.1 i), mul_one]
    · simp only [mem_multRelSet]
      have hβn_unit : ∀ i, β i ^ n ∈ unitCircle := fun i ↦ by
        rw [mem_unitCircle, norm_pow, mem_unitCircle.mp (isSortedRotTuple_unitCircle hβ i), one_pow]
      have hβn_nz : ∀ i, β i ^ n ≠ 0 := fun i h0 ↦ by
        have := mem_unitCircle.mp (hβn_unit i)
        rw [h0, norm_zero] at this; norm_num at this
      have hstar_inv : ∀ i, star (β i ^ n) = (β i ^ n)⁻¹ := fun i ↦ by
        apply mul_left_cancel₀ (hβn_nz i)
        rw [hunit_mul_star _ (hβn_unit i), mul_inv_cancel₀ (hβn_nz i)]
      simp_rw [hstar_inv, mul_zpow, inv_zpow, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      have hprod_β : ∏ i : Fin (r + l), (β i ^ n) ^ k i = 1 := by
        calc ∏ i : Fin (r + l), (β i ^ n) ^ k i
            = ∏ i : Fin (r + l), (β i ^ k i) ^ n := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
          _ = (∏ i : Fin (r + l), β i ^ k i) ^ n := Finset.prod_pow _ _ _
          _ = 1 ^ n := by rw [hk]
          _ = 1 := one_pow n
      rw [hprod_β, hz₀K.2 hk, inv_one, mul_one]
  · rw [conj_rotBlockDiag_pow hβ hP n]
    have hβ_im : ∀ i : Fin r, ((β (Fin.castAdd l i)) ^ n).im = 0 := fun i ↦ by
      rcases hβ.1 i with h1 | hm1
      · simp [h1]
      · rw [hm1, ← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
          Complex.ofReal_im]
    have hz₀_im : ∀ i : Fin r, (star (β (Fin.castAdd l i) ^ n) * z₀ (Fin.castAdd l i)).im = 0 :=
      fun i ↦ by
        have hstar : ((starRingEnd ℂ (β (Fin.castAdd l i))) ^ n).im = 0 := by
          rw [← map_pow, Complex.conj_im, hβ_im i, neg_zero]
        rcases mem_kroneckerSet_real_sign hβ hz₀K i with h1 | hm1
        · simp [h1, hstar]
        · simp [hm1, hstar]
    calc (P.1 * rotBlockDiag r l h (fun i ↦ β i ^ n) * P⁻¹.1) *
          (P.1 * rotBlockDiag r l h (fun i ↦ star (β i ^ n) * z₀ i) * P⁻¹.1)
        = P.1 * (rotBlockDiag r l h (fun i ↦ β i ^ n) *
            (P⁻¹.1 * P.1) * rotBlockDiag r l h (fun i ↦ star (β i ^ n) * z₀ i)) * P⁻¹.1 := by
          simp only [Matrix.mul_assoc]
      _ = P.1 * (rotBlockDiag r l h (fun i ↦ β i ^ n) *
            rotBlockDiag r l h (fun i ↦ star (β i ^ n) * z₀ i)) * P⁻¹.1 := by
          simp only [P.inv_mul, Matrix.mul_one]
      _ = P.1 * rotBlockDiag r l h (fun i ↦ β i ^ n * (star (β i ^ n) * z₀ i)) * P⁻¹.1 := by
          rw [rotBlockDiag_mul r l h hβ_im hz₀_im]
      _ = A₀ := by
          have heq : (fun i ↦ β i ^ n * (star (β i ^ n) * z₀ i)) = z₀ := by
            ext i
            have hβn_unit : β i ^ n ∈ unitCircle := by
              rw [mem_unitCircle, norm_pow, mem_unitCircle.mp (isSortedRotTuple_unitCircle hβ i),
                one_pow]
            rw [← mul_assoc, hunit_mul_star _ hβn_unit, one_mul]
          dsimp only at hA₀_eq
          rw [heq, hA₀_eq]

end

end Papers.arxiv_2410_13053
