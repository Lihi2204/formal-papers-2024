module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoming Wang, "An explicit formula for
   zonal polynomials", arXiv:2410.13558, https://arxiv.org/abs/2410.13558. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_13558/README.md.
-/

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Papers.arxiv_2410_13558.TumuraHaarIntegral

import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Orthogonal Group Moments

Formalizes the Section 5 (Eqs. (5.1)–(5.5)) normalized Haar expectation on `O(n)`, common
denominator `c_n`, second-moment entry orthogonality, and exact single-row even entry moments of
Haoming Wang, *An explicit formula for zonal polynomials* (`arXiv:2410.13558`, `CC0 1.0`).

## Main declarations

* `Papers.arxiv_2410_13558.zonalCommonDenom`: common denominator
  `c_n = n(n + 2)⋯(n + 2f - 2) = (n + 2f - 2)!! / (n - 2)!!` (Eq. (5.4)).
* `Papers.arxiv_2410_13558.orthHaarExpectation`,
  `Papers.arxiv_2410_13558.orthHaarExpectation_entry_sq`,
  `Papers.arxiv_2410_13558.orthHaarExpectation_entry_mul_of_ne`: normalized Haar expectation on
  `O(n)` and second-moment entry evaluations.
* `Papers.arxiv_2410_13558.orthHaarExpectation_prod_entry_zero_sq`,
  `Papers.arxiv_2410_13558.orthHaarExpectation_entry_zero_zero_pow_two_mul`,
  `Papers.arxiv_2410_13558.orthHaarExpectation_prod_entry_zero_pow_two_mul`: exact single-row
  even orthogonal Haar moments (Eqs. (5.4)–(5.5)).

## Source correspondence

* `inventiones.tex` Section 5 (lines 549–585, Eqs. (5.1)–(5.5)).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_13558

open Filter Finset Matrix MeasureTheory
open scoped Matrix

private lemma coordRefl_def (n : ℕ) (i : Fin n) :
    coordRefl n i = Matrix.diagonal fun j ↦ if j = i then (-1 : ℝ) else 1 := rfl
private lemma sphVec_succ (m : ℕ) (φ : Fin (m + 1) → ℝ) :
    sphVec (m + 1) φ =
      Fin.cases (Real.cos (φ 0)) (fun r' ↦ -Real.sin (φ 0) * sphVec m (fun j ↦ φ j.succ) r') :=
  rfl
private lemma blockFront_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (r c : Fin (n + 1)) :
    blockFront M r c =
      Fin.cases (Fin.cases 1 (fun _ ↦ 0) c) (fun r' ↦ Fin.cases 0 (fun c' ↦ M r' c') c) r :=
  rfl
private lemma mem_tumuraAngleBox_iff {n : ℕ} {θ : Fin n → Fin n → ℝ} :
    θ ∈ tumuraAngleBox n ↔ ∀ i j : Fin n,
      if i.1 ≤ j.1 ∧ j.1 + 1 < n - 1 then θ i j ∈ Set.Ico 0 Real.pi
      else if i.1 ≤ j.1 ∧ j.1 + 1 = n - 1 then θ i j ∈ Set.Ico 0 (2 * Real.pi)
      else θ i j ∈ Set.Ico 0 1 := Iff.rfl

/-! ### Section 1: Common denominator `c_n = n(n + 2)⋯(n + 2f - 2)` (Eq. (5.4)) -/

section CommonDenom

/-- Common denominator `c_n = ∏_{k=0}^{f-1} (n + 2k) = n(n + 2)⋯(n + 2f - 2)`. -/
def zonalCommonDenom (n f : ℕ) : ℝ :=
  ∏ k ∈ Finset.range f, ((n + 2 * k : ℕ) : ℝ)

theorem zonalCommonDenom_def (n f : ℕ) :
    zonalCommonDenom n f = ∏ k ∈ Finset.range f, ((n + 2 * k : ℕ) : ℝ) := by rfl

@[simp]
theorem zonalCommonDenom_zero (n : ℕ) : zonalCommonDenom n 0 = 1 := by simp [zonalCommonDenom]

theorem zonalCommonDenom_succ (n f : ℕ) :
    zonalCommonDenom n (f + 1) = zonalCommonDenom n f * ((n + 2 * f : ℕ) : ℝ) := by
  simp [zonalCommonDenom, Finset.prod_range_succ]

theorem zonalCommonDenom_pos {n : ℕ} (hn : 0 < n) (f : ℕ) : 0 < zonalCommonDenom n f :=
  Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (by omega)

theorem zonalCommonDenom_ne_zero {n : ℕ} (hn : 0 < n) (f : ℕ) : zonalCommonDenom n f ≠ 0 :=
  (zonalCommonDenom_pos hn f).ne'

/-- At `n = 1`, `zonalCommonDenom 1 f` equals the odd double factorial `(2f - 1)!!`. -/
theorem zonalCommonDenom_one (f : ℕ) :
    zonalCommonDenom 1 f = (Nat.doubleFactorial (2 * f - 1) : ℝ) := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [zonalCommonDenom_succ, ih]; cases f with
    | zero => simp
    | succ m =>
      rw [show 2 * (m + 1 + 1) - 1 = (2 * (m + 1) - 1) + 2 by omega,
        show 1 + 2 * (m + 1) = (2 * (m + 1) - 1) + 2 by omega,
        Nat.doubleFactorial_add_two, Nat.cast_mul, mul_comm]

/-- Double-factorial recurrence `zonalCommonDenom n f * (n - 2)!! = (n + 2f - 2)!!` for `n ≥ 2`. -/
theorem zonalCommonDenom_mul_doubleFactorial {n : ℕ} (hn : 2 ≤ n) (f : ℕ) :
    zonalCommonDenom n f * (Nat.doubleFactorial (n - 2) : ℝ) =
      (Nat.doubleFactorial (n + 2 * f - 2) : ℝ) := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [zonalCommonDenom_succ, mul_assoc, mul_comm (((n + 2 * f : ℕ) : ℝ)), ← mul_assoc, ih,
      show n + 2 * (f + 1) - 2 = (n + 2 * f - 2) + 2 by omega,
      show ((n + 2 * f : ℕ) : ℝ) = (((n + 2 * f - 2) + 2 : ℕ) : ℝ) by exact_mod_cast (by omega),
      Nat.doubleFactorial_add_two, Nat.cast_mul, mul_comm]

end CommonDenom

/-! ### Section 2: Normalized Haar expectation on `O(n)` and exact entry moments -/

section OrthogonalMoments

/-- Normalized Haar expectation `vol(O(n))⁻¹ ∫_{O(n)} F(Q) dQ` on `O(n)`. -/
noncomputable def orthHaarExpectation (n : ℕ) (F : Matrix (Fin n) (Fin n) ℝ → ℝ) : ℝ :=
  (TauCeti.orthogonalGroupVolume n)⁻¹ *
    ∫ Q : Matrix.orthogonalGroup (Fin n) ℝ, F ↑Q ∂TauCeti.orthogonalGroupMeasure n

theorem orthHaarExpectation_def (n : ℕ) (F : Matrix (Fin n) (Fin n) ℝ → ℝ) :
    orthHaarExpectation n F =
      (TauCeti.orthogonalGroupVolume n)⁻¹ *
        ∫ Q : Matrix.orthogonalGroup (Fin n) ℝ, F ↑Q ∂TauCeti.orthogonalGroupMeasure n := by rfl

/-- Connection between `orthHaarExpectation` on `O(n)` and `2 ^ n * characteristicManifoldVol n`. -/
theorem orthHaarExpectation_eq_inv_two_pow_mul_characteristicManifoldVol
    (n : ℕ) (F : Matrix (Fin n) (Fin n) ℝ → ℝ) :
    orthHaarExpectation n F =
      (2 ^ n * characteristicManifoldVol n)⁻¹ *
        ∫ Q : Matrix.orthogonalGroup (Fin n) ℝ, F ↑Q ∂TauCeti.orthogonalGroupMeasure n := by
  rw [orthHaarExpectation_def, characteristicManifoldVol_eq_orthogonalGroupVolume_div_two_pow,
    mul_div_cancel₀ _ (by positivity)]

@[simp]
theorem orthHaarExpectation_const (n : ℕ) (c : ℝ) : orthHaarExpectation n (fun _ ↦ c) = c := by
  rw [orthHaarExpectation_def, integral_const, Measure.real, smul_eq_mul, ← Measure.real,
    ← TauCeti.orthogonalGroupVolume_def,
    inv_mul_cancel_left₀ (TauCeti.orthogonalGroupVolume_pos n).ne']

theorem orthHaarExpectation_add (n : ℕ) {F G : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hF : Continuous F) (hG : Continuous G) :
    orthHaarExpectation n (fun Q ↦ F Q + G Q) =
      orthHaarExpectation n F + orthHaarExpectation n G := by
  rw [orthHaarExpectation_def, orthHaarExpectation_def, orthHaarExpectation_def,
    integral_add (f := fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ F ↑Q)
      (g := fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ G ↑Q)
      ((hF.comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((hG.comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)), mul_add]

theorem orthHaarExpectation_smul (n : ℕ) (c : ℝ) (F : Matrix (Fin n) (Fin n) ℝ → ℝ) :
    orthHaarExpectation n (fun Q ↦ c * F Q) = c * orthHaarExpectation n F := by
  rw [orthHaarExpectation_def, orthHaarExpectation_def, integral_const_mul]; ring

private lemma continuous_sum_finset {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_finset {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem orthHaarExpectation_sum {ι : Type*} (s : Finset ι) (n : ℕ)
    (F : ι → Matrix (Fin n) (Fin n) ℝ → ℝ) (hF : ∀ i ∈ s, Continuous (F i)) :
    orthHaarExpectation n (fun Q ↦ ∑ i ∈ s, F i Q) = ∑ i ∈ s, orthHaarExpectation n (F i) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    rw [orthHaarExpectation_add n (hF a (Finset.mem_insert_self a t))
        (continuous_sum_finset t F fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

theorem orthHaarExpectation_mul_right (n : ℕ) (F : Matrix (Fin n) (Fin n) ℝ → ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    orthHaarExpectation n (fun Q ↦ F (Q * H)) = orthHaarExpectation n F := by
  have := MeasureTheory.Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure
    (TauCeti.orthogonalGroupMeasure n)
  rw [orthHaarExpectation_def, orthHaarExpectation_def]; congr 1
  exact integral_mul_right_eq_self (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ F ↑Q) ⟨H, hH⟩

theorem orthHaarExpectation_mul_left (n : ℕ) (F : Matrix (Fin n) (Fin n) ℝ → ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    orthHaarExpectation n (fun Q ↦ F (H * Q)) = orthHaarExpectation n F := by
  rw [orthHaarExpectation_def, orthHaarExpectation_def]; congr 1
  exact integral_mul_left_eq_self (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ F ↑Q) ⟨H, hH⟩

theorem orthHaarExpectation_transpose (n : ℕ) (F : Matrix (Fin n) (Fin n) ℝ → ℝ) :
    orthHaarExpectation n (fun Q ↦ F Qᵀ) = orthHaarExpectation n F := by
  have := MeasureTheory.Measure.isInvInvariant_of_isHaarMeasure_of_isFiniteMeasure
    (TauCeti.orthogonalGroupMeasure n)
  rw [orthHaarExpectation_def, orthHaarExpectation_def]; congr 1
  have hinv : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ,
      ((Q⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
        (Q : Matrix _ _ ℝ)ᵀ :=
    fun Q ↦ by simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp_rw [← hinv]; exact integral_inv_eq_self (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ F ↑Q)
    (TauCeti.orthogonalGroupMeasure n)

theorem orthHaarExpectation_perm_rows (n : ℕ) (σ : Equiv.Perm (Fin n))
    (F : Matrix (Fin n) (Fin n) ℝ → ℝ) :
    orthHaarExpectation n (fun Q ↦ F (Q.submatrix σ id)) = orthHaarExpectation n F := by
  have hsub : ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.submatrix σ id = Equiv.Perm.permMatrix ℝ σ * Q :=
    fun Q ↦ by ext i j; simp [Equiv.Perm.permMatrix, Matrix.mul_apply]
  simp_rw [hsub]
  exact orthHaarExpectation_mul_left n F (Matrix.permMatrix_mem_orthogonalGroup ℝ σ)

theorem orthHaarExpectation_perm_cols (n : ℕ) (τ : Equiv.Perm (Fin n))
    (F : Matrix (Fin n) (Fin n) ℝ → ℝ) :
    orthHaarExpectation n (fun Q ↦ F (Q.submatrix id τ)) = orthHaarExpectation n F := by
  have hsub : ∀ Q : Matrix (Fin n) (Fin n) ℝ,
      Q.submatrix id τ = Q * Equiv.Perm.permMatrix ℝ τ.symm :=
    fun Q ↦ by ext i j; simp [Equiv.Perm.permMatrix, Matrix.mul_apply, Equiv.symm_apply_eq]
  simp_rw [hsub]
  exact orthHaarExpectation_mul_right n F (Matrix.permMatrix_mem_orthogonalGroup ℝ τ.symm)

private def diagSign (n : ℕ) (k : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun r ↦ if r = k then (-1 : ℝ) else 1

private lemma diagSign_mem_orthogonalGroup (n : ℕ) (k : Fin n) :
    diagSign n k ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  change (diagSign n k)ᵀ * diagSign n k = 1
  dsimp only [diagSign]
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext r; split_ifs <;> norm_num

/-- Distinct matrix entries `Q_{i₁,j₁}` and `Q_{i₂,j₂}` are orthogonal under Haar expectation on
`O(n)`. -/
theorem orthHaarExpectation_entry_mul_of_ne {n : ℕ} (i₁ j₁ i₂ j₂ : Fin n)
    (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    orthHaarExpectation n (fun Q ↦ Q i₁ j₁ * Q i₂ j₂) = 0 := by
  by_cases hi : i₁ = i₂
  · have hj : j₁ ≠ j₂ := fun h ↦ hne (Prod.ext hi h)
    have hinv := orthHaarExpectation_mul_right n (fun Q ↦ Q i₁ j₁ * Q i₂ j₂)
      (diagSign_mem_orthogonalGroup n j₁)
    have hpt : (fun Q : Matrix (Fin n) (Fin n) ℝ ↦
        (Q * diagSign n j₁) i₁ j₁ * (Q * diagSign n j₁) i₂ j₂) =
        fun Q ↦ (-1 : ℝ) * (Q i₁ j₁ * Q i₂ j₂) := by
      ext Q; dsimp only [diagSign]
      rw [Matrix.mul_diagonal, Matrix.mul_diagonal,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj]; ring
    rw [hpt, orthHaarExpectation_smul] at hinv; linarith
  · have hinv := orthHaarExpectation_mul_left n (fun Q ↦ Q i₁ j₁ * Q i₂ j₂)
      (diagSign_mem_orthogonalGroup n i₁)
    have hpt : (fun Q : Matrix (Fin n) (Fin n) ℝ ↦
        (diagSign n i₁ * Q) i₁ j₁ * (diagSign n i₁ * Q) i₂ j₂) =
        fun Q ↦ (-1 : ℝ) * (Q i₁ j₁ * Q i₂ j₂) := by
      ext Q; dsimp only [diagSign]
      rw [Matrix.diagonal_mul, Matrix.diagonal_mul,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi]; ring
    rw [hpt, orthHaarExpectation_smul] at hinv; linarith

private noncomputable def planeRot (n : ℕ) (a b : Fin n) (θ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c ↦ if r = a ∧ c = a then Real.cos θ else if r = a ∧ c = b then Real.sin θ
    else if r = b ∧ c = a then -Real.sin θ else if r = b ∧ c = b then Real.cos θ
    else if r = c then 1 else 0

private lemma sum_eq_add_pair {n : ℕ} {a b : Fin n} (hab : a ≠ b) (f : Fin n → ℝ)
    (hf : ∀ x, x ≠ a → x ≠ b → f x = 0) : ∑ x : Fin n, f x = f a + f b := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) f
      (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    Finset.sum_eq_zero fun x hx ↦ hf x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      (Finset.mem_erase.mp hx).1, add_zero]

private lemma planeRot_mem_orthogonalGroup {n : ℕ} {a b : Fin n} (hab : a ≠ b) (θ : ℝ) :
    planeRot n a b θ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']; ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, planeRot, Matrix.of_apply, Matrix.one_apply]
  by_cases hi : i = a ∨ i = b <;> by_cases hj : j = a ∨ j = b
  · rw [sum_eq_add_pair hab _ fun x hxa hxb ↦ by simp [hxa, hxb, show x ≠ i by rintro rfl; tauto]]
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp only [hab, hab.symm, and_self, and_false, and_true, ↓reduceIte]
    · linear_combination Real.cos_sq_add_sin_sq θ
    · ring
    · ring
    · linear_combination Real.cos_sq_add_sin_sq θ
  · push Not at hj; have hij : i ≠ j := by rcases hi with rfl | rfl <;> tauto
    simp only [hj.1, hj.2, and_false, ↓reduceIte, hij]
    exact Finset.sum_eq_zero fun x _ ↦ by
      by_cases hxj : x = j
      · subst hxj; simp [hj.1, hj.2, show x ≠ i by rintro rfl; tauto]
      · simp [hxj]
  · push Not at hi; have hij : i ≠ j := by rcases hj with rfl | rfl <;> tauto
    simp only [hi.1, hi.2, and_false, ↓reduceIte, hij]
    exact Finset.sum_eq_zero fun x _ ↦ by
      by_cases hxi : x = i
      · subst hxi; simp [hi.1, hi.2, show x ≠ j by rintro rfl; tauto]
      · simp [hxi]
  · push Not at hi hj
    refine (Finset.sum_eq_single i (fun x _ hxi ↦ by simp [hi.1, hi.2, hxi])
      (fun h ↦ absurd (Finset.mem_univ i) h)).trans ?_
    by_cases hij : i = j <;> simp [hi.1, hi.2, hj.1, hj.2, hij]

private lemma mul_planeRot_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) {a b : Fin n}
    (hab : a ≠ b) (θ : ℝ) (r c : Fin n) :
    (Q * planeRot n a b θ) r c = if c = a then Q r a * Real.cos θ - Q r b * Real.sin θ
      else if c = b then Q r a * Real.sin θ + Q r b * Real.cos θ else Q r c := by
  simp only [Matrix.mul_apply, planeRot, Matrix.of_apply]
  by_cases hca : c = a
  · subst hca; rw [sum_eq_add_pair hab _ fun x hxc hxb ↦ by simp [hxc, hxb]]
    simp only [hab, hab.symm, and_self, and_true, ↓reduceIte]; ring
  · by_cases hcb : c = b
    · subst hcb; rw [sum_eq_add_pair hab _ fun x hxa hxc ↦ by simp [hxa, hxc]]
      simp only [hab.symm, and_self, and_false, and_true, ↓reduceIte]
    · simp only [hca, hcb, ↓reduceIte]
      exact (Finset.sum_eq_single c (fun x _ hxc ↦ by simp [hxc])
        (fun h ↦ absurd (Finset.mem_univ c) h)).trans (by simp [hca, hcb])

private lemma prod_attach_range_eq_univ_ite {n m : ℕ} (hn : 0 < n) (hmn : m ≤ n)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    (∏ j ∈ (Finset.range m).attach,
      (Q ⟨0, hn⟩ ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) hmn⟩) ^ 2) =
    ∏ c : Fin n, if c.1 < m then Q ⟨0, hn⟩ c ^ 2 else 1 := by
  rw [← Finset.prod_filter]
  refine Finset.prod_bij (fun j _ ↦ ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) hmn⟩)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp j.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (Fin.mk.inj h))
    (fun c hc ↦ ⟨⟨c.1, Finset.mem_range.mpr (Finset.mem_filter.mp hc).2⟩,
      Finset.mem_attach _ _, Fin.ext rfl⟩) (fun _ _ ↦ rfl)

private lemma orthHaarExpectation_row0_four_mul_tail {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) :
    orthHaarExpectation n (fun Q ↦ (Q ⟨0, by omega⟩ ⟨0, by omega⟩) ^ 4 *
      ∏ c : Fin n, if 1 ≤ c.1 ∧ c.1 < m then Q ⟨0, by omega⟩ c ^ 2 else 1) =
    3 * orthHaarExpectation n
      (fun Q ↦ ∏ c : Fin n, if c.1 < m + 1 then Q ⟨0, by omega⟩ c ^ 2 else 1) := by
  let idx0 : Fin n := ⟨0, by omega⟩; let idxm : Fin n := ⟨m, hmn⟩
  have h0m : idx0 ≠ idxm := by simp [idx0, idxm, Fin.ext_iff]; omega
  let P (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
    ∏ c : Fin n, if 1 ≤ c.1 ∧ c.1 < m then Q idx0 c ^ 2 else 1
  have hP_rot : ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ), P (Q * planeRot n idx0 idxm θ) = P Q :=
    fun Q θ ↦ Finset.prod_congr rfl fun c _ ↦ by
      by_cases hc : 1 ≤ c.1 ∧ c.1 < m
      · simp [hc, mul_planeRot_apply _ h0m, show c ≠ idx0 by simp [idx0, Fin.ext_iff]; omega,
          show c ≠ idxm by simp [idxm, Fin.ext_iff]; omega]
      · simp [hc]
  let f0 := fun Q : Matrix (Fin n) (Fin n) ℝ ↦ (Q idx0 idx0) ^ 4 * P Q
  let fm := fun Q : Matrix (Fin n) (Fin n) ℝ ↦ (Q idx0 idxm) ^ 4 * P Q
  let f0m := fun Q : Matrix (Fin n) (Fin n) ℝ ↦ (Q idx0 idx0) ^ 2 * (Q idx0 idxm) ^ 2 * P Q
  have hP_cont : Continuous P :=
    continuous_prod_finset Finset.univ _ fun c _ ↦ by split_ifs <;> fun_prop
  have hf0_cont : Continuous f0 := by dsimp only [f0]; fun_prop
  have hfm_cont : Continuous fm := by dsimp only [fm]; fun_prop
  have hf0m_cont : Continuous f0m := by dsimp only [f0m]; fun_prop
  have hswap_eq : orthHaarExpectation n fm = orthHaarExpectation n f0 := by
    rw [← orthHaarExpectation_perm_cols n (Equiv.swap idx0 idxm) f0]; congr 1; ext Q
    have hP_swap : P (Q.submatrix id (Equiv.swap idx0 idxm)) = P Q :=
      Finset.prod_congr rfl fun c _ ↦ by
        by_cases hc : 1 ≤ c.1 ∧ c.1 < m
        · simp [hc, Equiv.swap_apply_of_ne_of_ne (show c ≠ idx0 by simp [idx0, Fin.ext_iff]; omega)
            (show c ≠ idxm by simp [idxm, Fin.ext_iff]; omega)]
        · simp [hc]
    simp [f0, fm, hP_swap]
  have h1 : ∀ Q : Matrix (Fin n) (Fin n) ℝ, (f0 (Q * planeRot n idx0 idxm (Real.pi / 4)) +
      f0 (Q * planeRot n idx0 idxm (-(Real.pi / 4)))) / 2 =
      (1 / 4 : ℝ) * f0 Q + ((3 / 2 : ℝ) * f0m Q + (1 / 4 : ℝ) * fm Q) := fun Q ↦ by
    dsimp only [f0, fm, f0m]
    rw [hP_rot, hP_rot, mul_planeRot_apply _ h0m, mul_planeRot_apply _ h0m]
    simp only [↓reduceIte, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have h4 : (Real.sqrt 2 / 2) ^ 4 = 1 / 4 := by
      calc (Real.sqrt 2 / 2) ^ 4 = ((Real.sqrt 2 ^ 2) ^ 2) / 16 := by ring
        _ = 1 / 4 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    set x := Q idx0 idx0; set y := Q idx0 idxm
    calc ((x * (Real.sqrt 2 / 2) - y * (Real.sqrt 2 / 2)) ^ 4 * P Q +
          (x * (Real.sqrt 2 / 2) - y * (-(Real.sqrt 2 / 2))) ^ 4 * P Q) / 2
        = ((Real.sqrt 2 / 2) ^ 4) * ((x - y) ^ 4 + (x + y) ^ 4) * P Q / 2 := by ring
      _ = (1 / 4) * (2 * x ^ 4 + 12 * (x ^ 2 * y ^ 2) + 2 * y ^ 4) * P Q / 2 := by rw [h4]; ring
      _ = _ := by ring
  have havg : orthHaarExpectation n f0 = orthHaarExpectation n (fun Q ↦
      (f0 (Q * planeRot n idx0 idxm (Real.pi / 4)) +
        f0 (Q * planeRot n idx0 idxm (-(Real.pi / 4)))) / 2) := by
    simp_rw [div_eq_inv_mul (b := (2 : ℝ))]
    have hrot_cont : ∀ θ : ℝ, Continuous (fun Q : Matrix (Fin n) (Fin n) ℝ ↦
        f0 (Q * planeRot n idx0 idxm θ)) := fun θ ↦ hf0_cont.comp (continuous_mul_const _)
    rw [orthHaarExpectation_smul,
      orthHaarExpectation_add n (hrot_cont (Real.pi / 4)) (hrot_cont (-(Real.pi / 4))),
      orthHaarExpectation_mul_right n f0 (planeRot_mem_orthogonalGroup h0m (Real.pi / 4)),
      orthHaarExpectation_mul_right n f0 (planeRot_mem_orthogonalGroup h0m (-(Real.pi / 4)))]; ring
  simp_rw [h1] at havg
  rw [orthHaarExpectation_add n (by fun_prop : Continuous fun Q ↦ (1 / 4 : ℝ) * f0 Q)
        (by fun_prop : Continuous fun Q ↦ (3 / 2 : ℝ) * f0m Q + (1 / 4 : ℝ) * fm Q),
      orthHaarExpectation_add n (by fun_prop : Continuous fun Q ↦ (3 / 2 : ℝ) * f0m Q)
        (by fun_prop : Continuous fun Q ↦ (1 / 4 : ℝ) * fm Q)] at havg
  simp only [orthHaarExpectation_smul] at havg; rw [hswap_eq] at havg
  have hprod_eq : f0m = fun Q ↦ ∏ c : Fin n, if c.1 < m + 1 then Q idx0 c ^ 2 else 1 := by
    ext Q; dsimp only [f0m, P]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx0),
      ← Finset.mul_prod_erase (Finset.univ.erase idx0) _
        (Finset.mem_erase.mpr ⟨h0m.symm, Finset.mem_univ idxm⟩)]
    conv_rhs =>
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx0),
        ← Finset.mul_prod_erase (Finset.univ.erase idx0) _
          (Finset.mem_erase.mpr ⟨h0m.symm, Finset.mem_univ idxm⟩)]
    simp only [idx0, idxm, ↓reduceIte, le_zero_iff, one_ne_zero, false_and,
      lt_self_iff_false, and_false, one_mul, Nat.zero_lt_succ, lt_add_iff_pos_right]
    have hrest : (∏ c ∈ (Finset.univ.erase idx0).erase idxm,
          if 1 ≤ c.1 ∧ c.1 < m then Q idx0 c ^ 2 else 1) =
        ∏ c ∈ (Finset.univ.erase idx0).erase idxm,
          if c.1 < m + 1 then Q idx0 c ^ 2 else 1 :=
      Finset.prod_congr rfl fun c hc ↦ by
        have hc0 : c.1 ≠ 0 := fun h ↦
          (Finset.ne_of_mem_erase (Finset.mem_erase.mp hc).2) (Fin.ext h)
        have hcm : c.1 ≠ m := fun h ↦ (Finset.ne_of_mem_erase hc) (Fin.ext h)
        by_cases h1 : 1 ≤ c.1 ∧ c.1 < m
        · simp [h1, show c.1 < m + 1 by omega]
        · simp [h1, show ¬ c.1 < m + 1 by omega]
    rw [hrest]; ring
  rw [hprod_eq] at havg
  change orthHaarExpectation n f0 = _
  linarith

/-- **Multi-column square moment on `O(n)`**: for `m ≤ n`,
`𝔼_{Q ∈ O(n)}[∏_{j < m} Q_{0,j}²] = 1 / c_n`. -/
theorem orthHaarExpectation_prod_entry_zero_sq {n m : ℕ} (hmn : m ≤ n) :
    orthHaarExpectation n (fun Q ↦ ∏ j ∈ (Finset.range m).attach,
      (Q ⟨0, by have := Finset.mem_range.mp j.2; omega⟩
        ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) hmn⟩) ^ 2) =
      (zonalCommonDenom n m)⁻¹ := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hn : 0 < n := by omega
    simp_rw [prod_attach_range_eq_univ_ite hn hmn]; clear hm0
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_le : m ≤ n := by omega
      let idx0 : Fin n := ⟨0, hn⟩; let idxm : Fin n := ⟨m, hmn⟩
      let B (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∏ c : Fin n, if c.1 < m then Q idx0 c ^ 2 else 1
      have hB_cont : Continuous B :=
        continuous_prod_finset Finset.univ _ fun c _ ↦ by
          by_cases hc : c.1 < m <;> simp only [hc, ↓reduceIte]
          · fun_prop
          · exact continuous_const
      have hB_swap : ∀ {a b : Fin n}, (a.1 < m ↔ b.1 < m) →
          ∀ Q : Matrix (Fin n) (Fin n) ℝ, B (Q.submatrix id (Equiv.swap a b)) = B Q := by
        intro a b hab Q; dsimp only [B]
        simp only [Matrix.submatrix_apply, id_eq]
        refine (Fintype.prod_equiv (Equiv.swap a b) _ _ fun c ↦ ?_).symm
        have hiff : (Equiv.swap a b c).1 < m ↔ c.1 < m := by
          by_cases ha : c = a
          · subst ha; simp [hab]
          · by_cases hb : c = b
            · subst hb; simp [hab]
            · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
        by_cases hc : c.1 < m
        · simp [hc, hiff.mpr hc]
        · simp [hc, show ¬ (Equiv.swap a b c).1 < m from fun h ↦ hc (hiff.mp h)]
      have hrow_norm : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ,
          ∑ c : Fin n, ((Q : Matrix (Fin n) (Fin n) ℝ) idx0 c) ^ 2 = 1 := fun Q ↦ by
        have horth := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 Q.2
        change (Q : Matrix (Fin n) (Fin n) ℝ) * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 at horth
        simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using
          congrFun (congrFun horth idx0) idx0
      have hsum_all : orthHaarExpectation n (fun Q ↦ ∑ c : Fin n, (Q idx0 c) ^ 2 * B Q) =
          orthHaarExpectation n B := by
        rw [orthHaarExpectation_def, orthHaarExpectation_def]; congr 1
        refine integral_congr_ae (ae_of_all _ fun Q ↦ ?_)
        dsimp only; rw [← Finset.sum_mul, hrow_norm Q, one_mul]
      rw [orthHaarExpectation_sum Finset.univ n (fun c Q ↦ (Q idx0 c) ^ 2 * B Q)
        (fun c _ ↦ by fun_prop),
        ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun c : Fin n ↦ c.1 < m)] at hsum_all
      have hsucc_eq : (fun Q : Matrix (Fin n) (Fin n) ℝ ↦
          ∏ r : Fin n, if r.1 < m + 1 then Q idx0 r ^ 2 else 1) =
          fun Q ↦ B Q * (Q idx0 idxm) ^ 2 := by
        ext Q; dsimp only [B]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idxm)]
        conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idxm)]
        have hmlt1 : idxm.1 < m + 1 := by simp [idxm]
        have hmnlt : ¬ idxm.1 < m := by simp [idxm]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hmlt1 h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hmnlt]
        have hrest : (∏ r ∈ Finset.univ.erase idxm, if r.1 < m + 1 then Q idx0 r ^ 2 else 1) =
            ∏ r ∈ Finset.univ.erase idxm, if r.1 < m then Q idx0 r ^ 2 else 1 :=
          Finset.prod_congr rfl fun r hr ↦ by
            have hrm : r.1 ≠ m := fun h ↦ (Finset.ne_of_mem_erase hr) (Fin.ext h)
            by_cases h1 : r.1 < m
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd (show r.1 < m + 1 by omega) h,
                ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
                ite_eq_right_iff.mpr fun h ↦ absurd h h1]
        rw [hrest]; ring
      have hlow : ∀ c ∈ Finset.univ.filter (fun c : Fin n ↦ c.1 < m),
          orthHaarExpectation n (fun Q ↦ (Q idx0 c) ^ 2 * B Q) =
            3 * orthHaarExpectation n (fun Q ↦ B Q * (Q idx0 idxm) ^ 2) := by
        intro c hc; have hc_lt := (Finset.mem_filter.mp hc).2; have hm1 : 1 ≤ m := by omega
        have hswap_0c : orthHaarExpectation n (fun Q ↦ (Q idx0 c) ^ 2 * B Q) =
            orthHaarExpectation n (fun Q ↦ (Q idx0 idx0) ^ 2 * B Q) := by
          rw [← orthHaarExpectation_perm_cols n (Equiv.swap idx0 c)
            (fun Q ↦ (Q idx0 c) ^ 2 * B Q)]; congr 1; ext Q
          rw [hB_swap ⟨fun _ ↦ hc_lt, fun _ ↦ by simp [idx0]; omega⟩]
          simp [Matrix.submatrix_apply]
        have h00_eq : orthHaarExpectation n (fun Q ↦ (Q idx0 idx0) ^ 2 * B Q) =
            orthHaarExpectation n (fun Q ↦ (Q idx0 idx0) ^ 4 *
              ∏ r : Fin n, if 1 ≤ r.1 ∧ r.1 < m then Q idx0 r ^ 2 else 1) := by
          congr 1; ext Q; dsimp only [B]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx0)]
          conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx0)]
          have h0lt : idx0.1 < m := by simp [idx0]; omega
          have h0n1 : ¬ (1 ≤ idx0.1 ∧ idx0.1 < m) := by simp [idx0]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd h0lt h,
            ite_eq_right_iff.mpr fun h ↦ absurd h h0n1]
          have hrest : (∏ r ∈ Finset.univ.erase idx0, if r.1 < m then Q idx0 r ^ 2 else 1) =
              ∏ r ∈ Finset.univ.erase idx0, if 1 ≤ r.1 ∧ r.1 < m then Q idx0 r ^ 2 else 1 :=
            Finset.prod_congr rfl fun r hr ↦ by
              have hr0 : r.1 ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hr) (Fin.ext h)
              by_cases h1 : r.1 < m
              · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
                  ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, h1⟩ h]
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
                  ite_eq_right_iff.mpr fun h ↦ absurd h.2 h1]
          rw [hrest]; ring
        rw [hswap_0c, h00_eq, orthHaarExpectation_row0_four_mul_tail hm1 hmn, hsucc_eq]
      have hhigh : ∀ c ∈ Finset.univ.filter (fun c : Fin n ↦ ¬ c.1 < m),
          orthHaarExpectation n (fun Q ↦ (Q idx0 c) ^ 2 * B Q) =
            orthHaarExpectation n (fun Q ↦ B Q * (Q idx0 idxm) ^ 2) := by
        intro c hc; have hcm : m ≤ c.1 := Nat.le_of_not_lt (Finset.mem_filter.mp hc).2
        rw [← orthHaarExpectation_perm_cols n (Equiv.swap idxm c)
          (fun Q ↦ (Q idx0 c) ^ 2 * B Q)]; congr 1; ext Q
        rw [hB_swap ⟨fun h ↦ absurd h (by simp [idxm]), fun h ↦ absurd h (by omega)⟩]
        simp [Matrix.submatrix_apply, mul_comm]
      have hcard_lt : (Finset.univ.filter fun c : Fin n ↦ c.1 < m).card = m := by
        conv_rhs => rw [← Finset.card_range m]
        exact Finset.card_bij (fun c _ ↦ c.1)
          (fun _ hc ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hc).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun j hj ↦ ⟨⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hm_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
      have hcard_ge : (Finset.univ.filter fun c : Fin n ↦ ¬ c.1 < m).card = n - m := by
        have htot := Finset.card_filter_add_card_filter_not (fun c : Fin n ↦ c.1 < m)
          (s := Finset.univ)
        rw [hcard_lt, Finset.card_univ, Fintype.card_fin] at htot; omega
      rw [Finset.sum_congr rfl hlow, Finset.sum_congr rfl hhigh, Finset.sum_const,
        hcard_lt, nsmul_eq_mul, Finset.sum_const, hcard_ge, nsmul_eq_mul, ih hm_le] at hsum_all
      change orthHaarExpectation n (fun Q ↦ ∏ c : Fin n, if c.1 < m + 1 then Q idx0 c ^ 2 else 1) =
        (zonalCommonDenom n (m + 1))⁻¹
      rw [hsucc_eq]
      have hden_pos : ((n + 2 * m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcast : ((n + 2 * m : ℕ) : ℝ) = (m : ℝ) * 3 + ((n - m : ℕ) : ℝ) := by
        rw [Nat.cast_sub hm_le]; push_cast; ring
      rw [zonalCommonDenom_succ, mul_inv]; refine (mul_left_cancel₀ hden_pos ?_).symm
      calc ((n + 2 * m : ℕ) : ℝ) * (((zonalCommonDenom n m)⁻¹) * ((n + 2 * m : ℕ) : ℝ)⁻¹)
          = (zonalCommonDenom n m)⁻¹ := by field_simp [hden_pos]
        _ = (m : ℝ) * (3 * orthHaarExpectation n (fun Q ↦ B Q * (Q idx0 idxm) ^ 2)) +
              ((n - m : ℕ) : ℝ) * orthHaarExpectation n (fun Q ↦ B Q * (Q idx0 idxm) ^ 2) :=
            hsum_all.symm
        _ = ((m : ℝ) * 3 + ((n - m : ℕ) : ℝ)) *
              orthHaarExpectation n (fun Q ↦ B Q * (Q idx0 idxm) ^ 2) := by ring
        _ = ((n + 2 * m : ℕ) : ℝ) *
              orthHaarExpectation n (fun Q ↦ B Q * (Q idx0 idxm) ^ 2) := by rw [← hcast]

private lemma integral_cos_pow_two_mul_sin_pow_succ (k m : ℕ) :
    ((m + 2 * (k + 1) : ℕ) : ℝ) *
        (∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ (2 * (k + 1)) * (Real.sin θ) ^ m) =
      ((2 * k + 1 : ℕ) : ℝ) *
        ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ (2 * k) * (Real.sin θ) ^ m := by
  let u := fun θ : ℝ ↦ (Real.cos θ) ^ (2 * k + 1)
  let u' := fun θ : ℝ ↦ -(((2 * k + 1 : ℕ) : ℝ) * (Real.cos θ) ^ (2 * k) * Real.sin θ)
  let v := fun θ : ℝ ↦ (Real.sin θ) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)
  let v' := fun θ : ℝ ↦ (Real.cos θ) * (Real.sin θ) ^ m
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt u (u' θ) θ := fun θ _ ↦ by
    have h1 := (Real.hasDerivAt_cos θ).pow (2 * k + 1); rw [Nat.add_sub_cancel] at h1
    convert h1 using 1; dsimp only [u']; ring
  have hv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt v (v' θ) θ := fun θ _ ↦ by
    have h1 := ((Real.hasDerivAt_sin θ).pow (m + 1)).div_const ((m + 1 : ℕ) : ℝ)
    rw [Nat.add_sub_cancel] at h1; convert h1 using 1; dsimp only [v']; field_simp [hm1]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    ((by fun_prop : Continuous u').intervalIntegrable 0 Real.pi)
    ((by fun_prop : Continuous v').intervalIntegrable 0 Real.pi)
  rw [show u Real.pi * v Real.pi - u 0 * v 0 = 0 by simp [u, v]] at hibp
  have hlhs : (∫ θ in (0 : ℝ)..Real.pi, u θ * v' θ) =
      ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ (2 * (k + 1)) * (Real.sin θ) ^ m :=
    intervalIntegral.integral_congr fun θ _ ↦ by
      dsimp only [u, v']; rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ']; ring
  have hpyth : ∀ θ : ℝ, u' θ * v θ = -(((2 * k + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
      ((Real.cos θ) ^ (2 * k) * (Real.sin θ) ^ m -
       (Real.cos θ) ^ (2 * (k + 1)) * (Real.sin θ) ^ m) := fun θ ↦ by
    dsimp only [u', v]
    have hpow_s : (Real.sin θ) * (Real.sin θ) ^ (m + 1) =
        (1 - (Real.cos θ) ^ 2) * (Real.sin θ) ^ m := by rw [pow_succ, ← Real.sin_sq]; ring
    have hpow_c : (Real.cos θ) ^ (2 * (k + 1)) = (Real.cos θ) ^ (2 * k) * (Real.cos θ) ^ 2 := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
    calc -(((2 * k + 1 : ℕ) : ℝ) * (Real.cos θ) ^ (2 * k) * Real.sin θ) *
          ((Real.sin θ) ^ (m + 1) / ((m + 1 : ℕ) : ℝ))
        = -(((2 * k + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
            ((Real.cos θ) ^ (2 * k) * ((Real.sin θ) * (Real.sin θ) ^ (m + 1))) := by ring
      _ = -(((2 * k + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
            ((Real.cos θ) ^ (2 * k) * ((1 - (Real.cos θ) ^ 2) * (Real.sin θ) ^ m)) := by rw [hpow_s]
      _ = _ := by rw [hpow_c]; ring
  simp_rw [hpyth] at hibp
  rw [hlhs, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun θ ↦ (Real.cos θ) ^ (2 * k) * (Real.sin θ) ^ m)
        |>.intervalIntegrable 0 Real.pi)
      ((by fun_prop : Continuous fun θ ↦ (Real.cos θ) ^ (2 * (k + 1)) * (Real.sin θ) ^ m)
        |>.intervalIntegrable 0 Real.pi)] at hibp
  have hclear := congrArg (fun x : ℝ ↦ ((m + 1 : ℕ) : ℝ) * x) hibp
  rw [show ((m + 2 * (k + 1) : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + ((2 * k + 1 : ℕ) : ℝ) by
    push_cast; ring]
  field_simp [hm1] at hclear; linarith

private lemma integral_tumuraAngleBox_first_angle_eq (m : ℕ) :
    ∃ C : ℝ,
      ∀ (h : ℝ → ℝ), Continuous h →
        (∫ θ in tumuraAngleBox (m + 2), tumuraJacobianWeight (m + 2) θ * h (θ 0 0)) =
          (∫ t in (if 1 ≤ m then Set.Ico (0 : ℝ) Real.pi else Set.Ico (0 : ℝ) (2 * Real.pi)),
            |Real.sin t| ^ m * h t) * C := by
  let I₀ : Set ℝ := if 1 ≤ m then Set.Ico 0 Real.pi else Set.Ico 0 (2 * Real.pi)
  let R₁ : Set (Fin (m + 1) → ℝ) :=
    {ψ | ∀ j : Fin (m + 1),
      if j.1 + 1 < m then ψ j ∈ Set.Ico 0 Real.pi
      else if j.1 + 1 = m then ψ j ∈ Set.Ico 0 (2 * Real.pi)
      else ψ j ∈ Set.Ico 0 1}
  let R₂ : Set (Fin (m + 1) → Fin (m + 2) → ℝ) :=
    {θ' | ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      if i.1 + 1 ≤ j.1 ∧ j.1 + 1 < m + 1 then θ' i j ∈ Set.Ico 0 Real.pi
      else if i.1 + 1 ≤ j.1 ∧ j.1 + 1 = m + 1 then θ' i j ∈ Set.Ico 0 (2 * Real.pi)
      else θ' i j ∈ Set.Ico 0 1}
  let W₁ (ψ : Fin (m + 1) → ℝ) : ℝ :=
    ∏ j ∈ (Finset.Ico 1 m).attach,
      |Real.sin (ψ ⟨j.1 - 1, by have := (Finset.mem_Ico.mp j.2).2; omega⟩)| ^ (m - j.1)
  let W₂ (θ' : Fin (m + 1) → Fin (m + 2) → ℝ) : ℝ :=
    ∏ i ∈ (Finset.Ico 1 m).attach, ∏ j ∈ (Finset.Ico i.1 m).attach,
      |Real.sin (θ' ⟨i.1 - 1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩
        ⟨j.1, by have := (Finset.mem_Ico.mp j.2).2; omega⟩)| ^ (m - j.1)
  let C₁ : ℝ := ∫ ψ in R₁, W₁ ψ
  let C₂ : ℝ := ∫ θ' in R₂, W₂ θ'
  have hW₁_cont : Continuous W₁ :=
    continuous_prod_finset _ _ fun _ _ ↦ (Real.continuous_sin.comp (continuous_apply _)).abs.pow _
  have hW₂_cont : Continuous W₂ :=
    continuous_prod_finset _ _ fun _ _ ↦ continuous_prod_finset _ _ fun _ _ ↦
      (Real.continuous_sin.comp (continuous_apply_apply _ _)).abs.pow _
  let e :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ Fin (m + 2) → ℝ) 0).trans
      (MeasurableEquiv.prodCongr
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) 0)
        (MeasurableEquiv.refl (Fin (m + 1) → Fin (m + 2) → ℝ)))
  have he_apply : ∀ θ : Fin (m + 2) → Fin (m + 2) → ℝ,
      e θ = ((θ 0 0, fun j : Fin (m + 1) ↦ θ 0 j.succ), fun i : Fin (m + 1) ↦ θ i.succ) :=
    fun _ ↦ rfl
  have hmp : MeasurePreserving e volume ((volume.prod volume).prod volume) := by
    have h1 := MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin (m + 2) ↦ Fin (m + 2) → ℝ) 0
    have h2 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) 0
    exact h1.trans (h2.prod (MeasurePreserving.id _))
  have hpre : e ⁻¹' ((I₀ ×ˢ R₁) ×ˢ R₂) = tumuraAngleBox (m + 2) := by
    ext θ
    simp only [Set.mem_preimage, he_apply, Set.mem_prod,
      mem_tumuraAngleBox_iff, show m + 2 - 1 = m + 1 by omega]
    refine ⟨fun ⟨⟨ht, hψ⟩, hθ'⟩ i j ↦ ?_, fun h ↦ ?_⟩
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · have ht' := ht; dsimp only [I₀] at ht'
          simp only [Fin.val_zero, zero_le, Nat.zero_add, true_and]
          split_ifs at ht' ⊢ <;> first | exact ht' | omega
        · have hj' := hψ j'
          simp only [Fin.val_zero, zero_le, Fin.val_succ, true_and]
          split_ifs at hj' ⊢ <;> first | exact hj' | omega
      · have hij := hθ' i' j
        simp only [Fin.val_succ]
        split_ifs at hij ⊢ <;> exact hij
    · refine ⟨⟨?_, fun j' ↦ ?_⟩, fun i' j ↦ ?_⟩
      · have h0 := h 0 0; dsimp only [I₀]
        simp only [Fin.val_zero, zero_le, Nat.zero_add, true_and] at h0
        split_ifs at h0 ⊢ <;> first | exact h0 | omega
      · have h0 := h 0 j'.succ
        simp only [Fin.val_zero, zero_le, Fin.val_succ, true_and] at h0
        split_ifs at h0 ⊢ <;> first | exact h0 | omega
      · have hi := h i'.succ j
        simp only [Fin.val_succ] at hi
        split_ifs at hi ⊢ <;> exact hi
  have hW_split : ∀ θ : Fin (m + 2) → Fin (m + 2) → ℝ,
      tumuraJacobianWeight (m + 2) θ =
        |Real.sin (θ 0 0)| ^ m * (W₁ (fun j ↦ θ 0 j.succ) * W₂ (fun i ↦ θ i.succ)) := by
    intro θ
    by_cases hm : 1 ≤ m
    · have hjac_range : tumuraJacobianWeight (m + 2) θ =
          ∏ i ∈ Finset.range m, ∏ j ∈ Finset.Ico i m,
            if hi : i < m + 2 then if hj : j < m + 2 then
              |Real.sin (θ ⟨i, hi⟩ ⟨j, hj⟩)| ^ (m - j) else 1 else 1 := by
        rw [tumuraJacobianWeight_def, ← Finset.prod_attach (Finset.range m)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← Finset.prod_attach (Finset.Ico i.1 m)]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hi : i.1 < m + 2 := by have := Finset.mem_range.mp i.2; omega
        have hj : j.1 < m + 2 := by have := (Finset.mem_Ico.mp j.2).2; omega
        simp only [hi, hj, ↓reduceDIte]
        congr 1; omega
      have hW₁_range : W₁ (fun j ↦ θ 0 j.succ) =
          ∏ j ∈ Finset.Ico 1 m,
            if hj : j < m + 2 then |Real.sin (θ 0 ⟨j, hj⟩)| ^ (m - j) else 1 := by
        rw [← Finset.prod_attach (Finset.Ico 1 m)]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hj1 := (Finset.mem_Ico.mp j.2).1
        have hj2 := (Finset.mem_Ico.mp j.2).2
        have hj : j.1 < m + 2 := by omega
        have hidx : (⟨j.1 - 1, by omega⟩ : Fin (m + 1)).succ = ⟨j.1, hj⟩ := by
          ext; simp; omega
        simp only [hj, ↓reduceDIte, hidx]
      have hW₂_range : W₂ (fun i ↦ θ i.succ) =
          ∏ i ∈ Finset.Ico 1 m, ∏ j ∈ Finset.Ico i m,
            if hi : i < m + 2 then if hj : j < m + 2 then
              |Real.sin (θ ⟨i, hi⟩ ⟨j, hj⟩)| ^ (m - j) else 1 else 1 := by
        rw [← Finset.prod_attach (Finset.Ico 1 m)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← Finset.prod_attach (Finset.Ico i.1 m)]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hi1 := (Finset.mem_Ico.mp i.2).1
        have hi2 := (Finset.mem_Ico.mp i.2).2
        have hj2 := (Finset.mem_Ico.mp j.2).2
        have hi : i.1 < m + 2 := by omega
        have hj : j.1 < m + 2 := by omega
        have hidx : (⟨i.1 - 1, by omega⟩ : Fin (m + 1)).succ = ⟨i.1, hi⟩ := by
          ext; simp; omega
        simp only [hi, hj, ↓reduceDIte, hidx]
      have hsplit_r : Finset.range m = insert 0 (Finset.Ico 1 m) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have hsplit_i : Finset.Ico 0 m = insert 0 (Finset.Ico 1 m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hjac_range, hW₁_range, hW₂_range, hsplit_r, Finset.prod_insert (by simp),
        hsplit_i, Finset.prod_insert (by simp)]
      simp only [Nat.zero_lt_succ, Nat.sub_zero, ↓reduceDIte]
      rw [mul_assoc]; rfl
    · have hm0 : m = 0 := by omega
      subst hm0
      simp [tumuraJacobianWeight_def, W₁, W₂]
  have hclos_I₀ : IsCompact (closure I₀) :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).of_isClosed_subset isClosed_closure
      (closure_minimal (fun t ht ↦ by
        dsimp only [I₀] at ht
        split_ifs at ht <;> exact ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩) isClosed_Icc)
  have hclos_R₁ : IsCompact (closure R₁) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).of_isClosed_subset
      isClosed_closure ((isClosed_set_pi fun _ _ ↦ isClosed_Icc).closure_subset_iff.mpr
        fun ψ hψ j _ ↦ by
          have hj := hψ j
          split_ifs at hj <;> exact ⟨hj.1, by linarith [hj.2, Real.two_le_pi]⟩)
  have hclos_R₂ : IsCompact (closure R₂) :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
        isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).of_isClosed_subset
      isClosed_closure ((isClosed_set_pi fun _ _ ↦ isClosed_set_pi fun _ _ ↦
        isClosed_Icc).closure_subset_iff.mpr fun θ' hθ' i _ j _ ↦ by
          have hij := hθ' i j
          split_ifs at hij <;> exact ⟨hij.1, by linarith [hij.2, Real.two_le_pi]⟩)
  have hmeas_I₀ : MeasurableSet I₀ := by
    dsimp only [I₀]; split_ifs <;> exact measurableSet_Ico
  have hmeas_R₁ : MeasurableSet R₁ := by
    rw [show R₁ = Set.pi Set.univ fun j : Fin (m + 1) ↦
        if j.1 + 1 < m then Set.Ico (0 : ℝ) Real.pi
        else if j.1 + 1 = m then Set.Ico (0 : ℝ) (2 * Real.pi)
        else Set.Ico (0 : ℝ) 1 by
      ext ψ; simp only [R₁, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
      exact forall_congr' fun _ ↦ by split_ifs <;> rfl]
    exact MeasurableSet.univ_pi fun _ ↦ by split_ifs <;> exact measurableSet_Ico
  have hmeas_R₂ : MeasurableSet R₂ := by
    rw [show R₂ = (MeasurableEquiv.curry (Fin (m + 1)) (Fin (m + 2)) ℝ).symm ⁻¹'
        Set.pi Set.univ fun p : Fin (m + 1) × Fin (m + 2) ↦
          if p.1.1 + 1 ≤ p.2.1 ∧ p.2.1 + 1 < m + 1 then Set.Ico (0 : ℝ) Real.pi
          else if p.1.1 + 1 ≤ p.2.1 ∧ p.2.1 + 1 = m + 1 then Set.Ico (0 : ℝ) (2 * Real.pi)
          else Set.Ico (0 : ℝ) 1 by
      ext θ'
      simp only [R₂, Set.mem_ofPred_eq, Set.mem_preimage, MeasurableEquiv.curry_symm_apply,
        Set.mem_pi, Set.mem_univ, forall_true_left, Prod.forall]
      exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ by split_ifs <;> rfl]
    exact (MeasurableSet.univ_pi fun _ ↦ by split_ifs <;> exact measurableSet_Ico).preimage
      (MeasurableEquiv.curry _ _ _).symm.measurable
  refine ⟨C₁ * C₂, fun h hh ↦ ?_⟩
  let G : (ℝ × (Fin (m + 1) → ℝ)) × (Fin (m + 1) → Fin (m + 2) → ℝ) → ℝ :=
    fun p ↦ (|Real.sin p.1.1| ^ m * h p.1.1) * (W₁ p.1.2 * W₂ p.2)
  have hG_cont : Continuous G :=
    (((Real.continuous_sin.comp (continuous_fst.comp continuous_fst)).abs.pow _).mul
      (hh.comp (continuous_fst.comp continuous_fst))).mul
      ((hW₁_cont.comp (continuous_snd.comp continuous_fst)).mul (hW₂_cont.comp continuous_snd))
  have hclos_prod₁ : IsCompact (closure (I₀ ×ˢ R₁)) := by
    rw [closure_prod_eq]; exact hclos_I₀.prod hclos_R₁
  have hclos_prod : IsCompact (closure ((I₀ ×ˢ R₁) ×ˢ R₂)) := by
    rw [closure_prod_eq]; exact hclos_prod₁.prod hclos_R₂
  rw [← hpre,
    show (∫ θ in e ⁻¹' ((I₀ ×ˢ R₁) ×ˢ R₂),
        tumuraJacobianWeight (m + 2) θ * h (θ 0 0)) =
      ∫ θ in e ⁻¹' ((I₀ ×ˢ R₁) ×ˢ R₂), G (e θ) from
      setIntegral_congr_fun (((hmeas_I₀.prod hmeas_R₁).prod hmeas_R₂).preimage e.measurable)
        fun θ _ ↦ by dsimp only [G]; rw [he_apply, hW_split θ]; ring,
    hmp.setIntegral_preimage_emb e.measurableEmbedding G ((I₀ ×ˢ R₁) ×ˢ R₂),
    MeasureTheory.setIntegral_prod G
      (hG_cont.continuousOn.integrableOn_compact hclos_prod |>.mono_set subset_closure)]
  have hinner : ∀ x : ℝ × (Fin (m + 1) → ℝ),
      (∫ θ' in R₂, G (x, θ')) = (|Real.sin x.1| ^ m * h x.1) * W₁ x.2 * C₂ := fun x ↦ by
    dsimp only [G, C₂]
    simp_rw [← mul_assoc]
    rw [MeasureTheory.integral_const_mul]
  simp_rw [hinner]
  have hG₁_cont : Continuous fun x : ℝ × (Fin (m + 1) → ℝ) ↦
      (|Real.sin x.1| ^ m * h x.1) * W₁ x.2 * C₂ :=
    (((Real.continuous_sin.comp continuous_fst).abs.pow _).mul (hh.comp continuous_fst)).mul
      (hW₁_cont.comp continuous_snd) |>.mul continuous_const
  rw [MeasureTheory.setIntegral_prod _
    (hG₁_cont.continuousOn.integrableOn_compact hclos_prod₁ |>.mono_set subset_closure)]
  have hinner₁ : ∀ t : ℝ,
      (∫ ψ in R₁, (|Real.sin t| ^ m * h t) * W₁ ψ * C₂) =
        (|Real.sin t| ^ m * h t) * (C₁ * C₂) := fun t ↦ by
    dsimp only [C₁]
    simp_rw [mul_assoc, MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const]
  simp_rw [hinner₁, MeasureTheory.integral_mul_const]
  rfl

/-- **Top diagonal moment on `O(n)`**: for every `n ≥ 1` and `f : ℕ`,
`𝔼_{Q ∈ O(n)}[Q_{0,0}^{2f}] = (2f - 1)!! / c_n`. -/
theorem orthHaarExpectation_entry_zero_zero_pow_two_mul {n : ℕ} (hn : 1 ≤ n) (f : ℕ) :
    orthHaarExpectation n (fun Q ↦ (Q ⟨0, by omega⟩ ⟨0, by omega⟩) ^ (2 * f)) =
      (Nat.doubleFactorial (2 * f - 1) : ℝ) / zonalCommonDenom n f := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [zonalCommonDenom_one, div_self (Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'),
      ← orthHaarExpectation_const 1 1, orthHaarExpectation_def, orthHaarExpectation_def]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun Q ↦ by
      dsimp only; have horth := (Matrix.mem_orthogonalGroup_iff (Fin 1) ℝ).1 Q.2
      change (Q : Matrix (Fin 1) (Fin 1) ℝ) * (Q : Matrix (Fin 1) (Fin 1) ℝ)ᵀ = 1 at horth
      have h00 : ((Q : Matrix (Fin 1) (Fin 1) ℝ) ⟨0, by omega⟩ ⟨0, by omega⟩) ^ 2 = 1 := by
        simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using congrFun (congrFun horth 0) 0
      rw [pow_mul, h00, one_pow])
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn2
    have hratio : (∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ (2 * f) * (Real.sin θ) ^ m) =
        ((Nat.doubleFactorial (2 * f - 1) : ℝ) / zonalCommonDenom (m + 2) f) *
          (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ m) := by
      induction f with
      | zero => simp
      | succ f ih =>
        have hibp := integral_cos_pow_two_mul_sin_pow_succ f m; rw [ih] at hibp
        have hden_pos : ((m + 2 * (f + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [zonalCommonDenom_succ, ← show ((m + 2 * (f + 1) : ℕ) : ℝ) = ((m + 2 + 2 * f : ℕ) : ℝ)
          by exact_mod_cast (by omega)]
        cases f with
        | zero =>
          have hdf0 : Nat.doubleFactorial (2 * 0 - 1) = 1 := by decide
          have hdf1 : Nat.doubleFactorial (2 * 1 - 1) = 1 := by decide
          simp only [Nat.mul_zero, Nat.zero_add, zonalCommonDenom_zero, hdf0, hdf1,
            Nat.cast_one, one_mul, mul_one] at hibp ⊢
          field_simp [hden_pos] at hibp ⊢; linarith
        | succ k =>
          rw [show 2 * (k + 1 + 1) - 1 = (2 * (k + 1) - 1) + 2 by omega,
            Nat.doubleFactorial_add_two, Nat.cast_mul]
          rw [show 2 * (k + 1) + 1 = (2 * (k + 1) - 1) + 2 by omega] at hibp
          field_simp [hden_pos,
            zonalCommonDenom_ne_zero (by omega : 0 < m + 2) (k + 1)] at hibp ⊢
          linarith
    obtain ⟨C, hfactor⟩ := integral_tumuraAngleBox_first_angle_eq m
    let I₀ : Set ℝ := if 1 ≤ m then Set.Ico 0 Real.pi else Set.Ico 0 (2 * Real.pi)
    have hparam00 : ∀ (ε : Fin (m + 2) → Bool) (θ : Fin (m + 2) → Fin (m + 2) → ℝ),
        (orthogonalParamProd (m + 2) ε θ ⟨0, by omega⟩ ⟨0, by omega⟩) ^ (2 * f) =
          (Real.cos (θ 0 0)) ^ (2 * f) := fun ε θ ↦ by
      change (orthogonalParamProd (m + 2) ε θ 0 0) ^ (2 * f) = (Real.cos (θ 0 0)) ^ (2 * f)
      rw [orthogonalParamProd_succ (m + 1) ε θ]
      have hmul00 : ∀ (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
          (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ), (A * blockFront B) 0 0 = A 0 0 := fun A B ↦ by
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp [blockFront_apply]
      rw [hmul00]
      have hcol := congrFun (givensBlock_zero_mulVec_single_zero (m + 1) (ε 0) θ) 0
      have hcol' : givensBlock (m + 2) 0 (ε 0) θ 0 0 =
          (if ε 0 then (-1 : ℝ) else 1) * Real.cos (θ 0 0) := by
        have h0 : (givensBlock (m + 2) 0 (ε 0) θ *ᵥ Pi.single 0 (1 : ℝ)) 0 =
            givensBlock (m + 2) 0 (ε 0) θ 0 0 := by
          simp
        rw [← h0, hcol]
        cases ε 0 <;> simp [coordRefl_def, Matrix.mulVec_diagonal, sphVec_succ]
      rw [hcol', mul_pow, pow_mul]
      have hsign : (if ε 0 then (-1 : ℝ) else 1) ^ 2 = 1 := by cases ε 0 <;> norm_num
      rw [hsign, one_pow, one_mul]
    have hnum : orthHaarExpectation (m + 2)
          (fun Q ↦ (Q ⟨0, by omega⟩ ⟨0, by omega⟩) ^ (2 * f)) =
        (TauCeti.orthogonalGroupVolume (m + 2))⁻¹ *
          (tumuraHaarIntegralWeight (m + 2) *
            (2 ^ (m + 2) * ((∫ t in I₀, |Real.sin t| ^ m * (Real.cos t) ^ (2 * f)) * C))) := by
      rw [orthHaarExpectation_def,
        tumura_orth_integral_formula (m + 2) (f :=
          fun Q ↦ (Q ⟨0, by omega⟩ ⟨0, by omega⟩) ^ (2 * f))
          (by fun_prop)]
      simp_rw [hparam00]
      rw [hfactor (fun t ↦ (Real.cos t) ^ (2 * f)) (by fun_prop)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rfl
    have hden : (1 : ℝ) =
        (TauCeti.orthogonalGroupVolume (m + 2))⁻¹ *
          (tumuraHaarIntegralWeight (m + 2) *
            (2 ^ (m + 2) * ((∫ t in I₀, |Real.sin t| ^ m * (1 : ℝ)) * C))) := by
      have h1 := orthHaarExpectation_const (m + 2) 1
      rw [orthHaarExpectation_def,
        tumura_orth_integral_formula (m + 2) (f := fun _ ↦ (1 : ℝ)) continuous_const] at h1
      calc (1 : ℝ)
          = (TauCeti.orthogonalGroupVolume (m + 2))⁻¹ *
              (tumuraHaarIntegralWeight (m + 2) *
                ∑ ε : Fin (m + 2) → Bool,
                  ∫ θ in tumuraAngleBox (m + 2), tumuraJacobianWeight (m + 2) θ * 1) := h1.symm
        _ = (TauCeti.orthogonalGroupVolume (m + 2))⁻¹ *
              (tumuraHaarIntegralWeight (m + 2) *
                (2 ^ (m + 2) * ((∫ t in I₀, |Real.sin t| ^ m * (1 : ℝ)) * C))) := by
            rw [hfactor (fun _ ↦ 1) continuous_const]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
              Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
            rfl
    have hnum_sin :
        orthHaarExpectation (m + 2) (fun Q ↦ (Q ⟨0, by omega⟩ ⟨0, by omega⟩) ^ (2 * f)) *
          (∫ t in I₀, |Real.sin t| ^ m * (1 : ℝ)) =
        ∫ t in I₀, |Real.sin t| ^ m * (Real.cos t) ^ (2 * f) := by
      have hmul_eq :
          (TauCeti.orthogonalGroupVolume (m + 2))⁻¹ *
            (tumuraHaarIntegralWeight (m + 2) * (2 ^ (m + 2) * C)) *
              (∫ t in I₀, |Real.sin t| ^ m * (1 : ℝ)) = 1 := by
        linear_combination -hden
      calc orthHaarExpectation (m + 2) (fun Q ↦ (Q ⟨0, by omega⟩ ⟨0, by omega⟩) ^ (2 * f)) *
            (∫ t in I₀, |Real.sin t| ^ m * (1 : ℝ))
          = ((TauCeti.orthogonalGroupVolume (m + 2))⁻¹ *
              (tumuraHaarIntegralWeight (m + 2) *
                (2 ^ (m + 2) * ((∫ t in I₀, |Real.sin t| ^ m * (Real.cos t) ^ (2 * f)) * C)))) *
            (∫ t in I₀, |Real.sin t| ^ m * (1 : ℝ)) := by rw [hnum]
        _ = (∫ t in I₀, |Real.sin t| ^ m * (Real.cos t) ^ (2 * f)) *
              ((TauCeti.orthogonalGroupVolume (m + 2))⁻¹ *
                (tumuraHaarIntegralWeight (m + 2) * (2 ^ (m + 2) * C)) *
                (∫ t in I₀, |Real.sin t| ^ m * (1 : ℝ))) := by ring
        _ = ∫ t in I₀, |Real.sin t| ^ m * (Real.cos t) ^ (2 * f) := by rw [hmul_eq, mul_one]
    have hint_ne : (∫ t in I₀, |Real.sin t| ^ m * (1 : ℝ)) ≠ 0 := by
      intro h0; rw [h0, zero_mul, mul_zero, mul_zero, mul_zero] at hden; norm_num at hden
    by_cases hm : 1 ≤ m
    · have hI₀ : I₀ = Set.Ico (0 : ℝ) Real.pi := ite_eq_left_iff.mpr fun h ↦ absurd hm h
      rw [hI₀] at hnum_sin hint_ne
      have hcongr_num :
          (∫ t in Set.Ico (0 : ℝ) Real.pi, |Real.sin t| ^ m * (Real.cos t) ^ (2 * f)) =
            ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ (2 * f) * (Real.sin θ) ^ m := by
        rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le Real.pi_pos.le]
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
        rw [abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hθ), mul_comm]
      have hcongr_den :
          (∫ t in Set.Ico (0 : ℝ) Real.pi, |Real.sin t| ^ m * (1 : ℝ)) =
            ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ m := by
        rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le Real.pi_pos.le]
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
        rw [abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hθ), mul_one]
      rw [hcongr_num, hcongr_den] at hnum_sin
      rw [hcongr_den] at hint_ne
      rw [hratio] at hnum_sin
      exact mul_right_cancel₀ hint_ne hnum_sin
    · have hm0 : m = 0 := by omega
      subst hm0
      have hI₀ : I₀ = Set.Ico (0 : ℝ) (2 * Real.pi) := ite_eq_right_iff.mpr fun h ↦ by omega
      rw [hI₀] at hnum_sin
      simp only [pow_zero, one_mul, mul_one] at hnum_sin
      have h2pi_nonneg : (0 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_pos]
      have hcongr_num :
          (∫ t in Set.Ico (0 : ℝ) (2 * Real.pi), (Real.cos t) ^ (2 * f)) =
            2 * ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ (2 * f) * (Real.sin θ) ^ 0 := by
        rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le h2pi_nonneg,
          ← intervalIntegral.integral_add_adjacent_intervals
            ((by fun_prop : Continuous fun t : ℝ ↦ (Real.cos t) ^ (2 * f)).intervalIntegrable 0
              Real.pi)
            ((by fun_prop : Continuous fun t : ℝ ↦ (Real.cos t) ^ (2 * f)).intervalIntegrable
              Real.pi (2 * Real.pi))]
        have hshift :
            (∫ t in Real.pi..(2 * Real.pi), (Real.cos t) ^ (2 * f)) =
              ∫ t in (0 : ℝ)..Real.pi, (Real.cos t) ^ (2 * f) := by
          have hs := (intervalIntegral.integral_comp_add_right
            (fun t : ℝ ↦ (Real.cos t) ^ (2 * f)) Real.pi (a := 0) (b := Real.pi)).symm
          simp only [zero_add, ← two_mul] at hs
          rw [hs]
          refine intervalIntegral.integral_congr fun θ _ ↦ ?_
          rw [Real.cos_add_pi, pow_mul, neg_sq, ← pow_mul]
        rw [hshift]
        simp only [pow_zero, mul_one]
        ring
      have hcongr_den :
          (∫ t in Set.Ico (0 : ℝ) (2 * Real.pi), (1 : ℝ)) =
            2 * ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 0 := by
        rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le h2pi_nonneg]
        simp only [pow_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        ring
      rw [hcongr_num, hcongr_den] at hnum_sin
      have hsin0_ne : (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 0) ≠ 0 := by
        simp [Real.pi_pos.ne']
      rw [hratio] at hnum_sin
      have hsin2_ne : 2 * (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 0) ≠ 0 :=
        mul_ne_zero two_ne_zero hsin0_ne
      exact mul_right_cancel₀ hsin2_ne (by linarith [hnum_sin])

/-- Every squared matrix entry `Q_{i,j}²` has Haar expectation `1 / n` on `O(n)` for `0 < n`. -/
theorem orthHaarExpectation_entry_sq {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    orthHaarExpectation n (fun Q ↦ (Q i j) ^ 2) = 1 / (n : ℝ) := by
  let idx0 : Fin n := ⟨0, hn⟩
  have hswap : orthHaarExpectation n (fun Q ↦ (Q i j) ^ 2) =
      orthHaarExpectation n (fun Q ↦ (Q idx0 idx0) ^ (2 * 1)) := by
    rw [← orthHaarExpectation_perm_rows n (Equiv.swap idx0 i),
      ← orthHaarExpectation_perm_cols n (Equiv.swap idx0 j)]
    congr 1; ext Q; simp [Matrix.submatrix_apply]
  rw [hswap, orthHaarExpectation_entry_zero_zero_pow_two_mul hn 1,
    zonalCommonDenom_succ, zonalCommonDenom_zero]
  have hdf1 : Nat.doubleFactorial (2 * 1 - 1) = 1 := by decide
  rw [hdf1]; simp

private lemma hasDerivAt_cos_pow_zero (p : ℕ) :
    HasDerivAt (fun θ : ℝ ↦ Real.cos θ ^ p) 0 0 := by
  cases p with
  | zero => simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | succ r =>
    convert (Real.hasDerivAt_cos 0).pow (r + 1) using 1
    simp [Real.sin_zero]

private lemma hasDerivAt_cos_pow_mul_sin_pow_zero (p q : ℕ) :
    HasDerivAt (fun θ : ℝ ↦ Real.cos θ ^ p * Real.sin θ ^ q) (if q = 1 then 1 else 0) 0 := by
  have hc := hasDerivAt_cos_pow_zero p
  cases q with
  | zero =>
    simp only [pow_zero, mul_one, Nat.zero_ne_one, ↓reduceIte]
    exact hc
  | succ m =>
    cases m with
    | zero =>
      simp only [Nat.zero_add, pow_one, ↓reduceIte]
      convert hc.mul (Real.hasDerivAt_sin 0) using 1; simp
    | succ r =>
      have hs : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ (r + 2)) 0 0 := by
        convert (Real.hasDerivAt_sin 0).pow (r + 2) using 1
        simp [zero_pow (by omega : r + 1 ≠ 0)]
      rw [ite_eq_right_iff.mpr (by omega)]
      convert hc.mul hs using 1; simp

private lemma hasDerivAt_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (f' : ι → ℝ) (x : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun θ ↦ ∑ i ∈ s, f i θ) (∑ i ∈ s, f' i) x := by
  classical induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℝ)
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma orthHaarExpectation_entry_pow_succ_eq {n : ℕ} (hn : 0 < n) {a b : Fin n}
    (hab : a ≠ b) (k : ℕ) (P : Matrix (Fin n) (Fin n) ℝ → ℝ) (hP_cont : Continuous P)
    (hP_rot : ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ), P (Q * planeRot n a b θ) = P Q) :
    orthHaarExpectation n (fun Q ↦ Q ⟨0, hn⟩ a ^ (2 * (k + 1)) * P Q) =
      ((2 * k + 1 : ℕ) : ℝ) *
        orthHaarExpectation n (fun Q ↦ Q ⟨0, hn⟩ a ^ (2 * k) * Q ⟨0, hn⟩ b ^ 2 * P Q) := by
  let idx0 : Fin n := ⟨0, hn⟩
  let F : Matrix (Fin n) (Fin n) ℝ → ℝ := fun Q ↦ Q idx0 a ^ (2 * k + 1) * Q idx0 b * P Q
  let A (m : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
    ((2 * k + 1).choose m : ℝ) * ((-Q idx0 b) ^ m * Q idx0 a ^ (2 * k + 1 - m) * Q idx0 a * P Q)
  let B (m : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
    ((2 * k + 1).choose m : ℝ) * ((-Q idx0 b) ^ m * Q idx0 a ^ (2 * k + 1 - m) * Q idx0 b * P Q)
  have hA_cont : ∀ m, Continuous (A m) := fun m ↦ by dsimp only [A]; fun_prop
  have hB_cont : ∀ m, Continuous (B m) := fun m ↦ by dsimp only [B]; fun_prop
  have hpt : ∀ (θ : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ), F (Q * planeRot n a b θ) =
      ∑ m ∈ Finset.range (2 * k + 2),
        ((Real.cos θ ^ (2 * k + 1 - m) * Real.sin θ ^ (m + 1)) * A m Q +
          (Real.cos θ ^ ((2 * k + 1 - m) + 1) * Real.sin θ ^ m) * B m Q) := fun θ Q ↦ by
    dsimp only [F]
    rw [hP_rot Q θ, mul_planeRot_apply Q hab θ idx0 a, mul_planeRot_apply Q hab θ idx0 b,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hab),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hsub : Q idx0 a * Real.cos θ - Q idx0 b * Real.sin θ =
        (-Q idx0 b * Real.sin θ) + (Q idx0 a * Real.cos θ) := by ring
    rw [hsub, add_pow, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [A, B]; simp only [mul_pow, pow_succ]; ring
  have hconst : (fun θ : ℝ ↦ ∑ m ∈ Finset.range (2 * k + 2),
        (orthHaarExpectation n (A m) * (Real.cos θ ^ (2 * k + 1 - m) * Real.sin θ ^ (m + 1)) +
          orthHaarExpectation n (B m) *
            (Real.cos θ ^ ((2 * k + 1 - m) + 1) * Real.sin θ ^ m))) =
      fun _ ↦ orthHaarExpectation n F := by
    ext θ; symm
    have hinv := orthHaarExpectation_mul_right n F (planeRot_mem_orthogonalGroup hab θ)
    simp_rw [hpt θ] at hinv
    rw [← hinv, orthHaarExpectation_sum _ n _ (fun m _ ↦ by
      have := hA_cont m; have := hB_cont m; fun_prop)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [orthHaarExpectation_add n (by have := hA_cont m; fun_prop)
      (by have := hB_cont m; fun_prop),
      orthHaarExpectation_smul n _ (A m), orthHaarExpectation_smul n _ (B m)]
    ring
  have hderiv := hasDerivAt_sum_finset (Finset.range (2 * k + 2))
    (fun m θ ↦ orthHaarExpectation n (A m) *
        (Real.cos θ ^ (2 * k + 1 - m) * Real.sin θ ^ (m + 1)) +
      orthHaarExpectation n (B m) *
        (Real.cos θ ^ ((2 * k + 1 - m) + 1) * Real.sin θ ^ m))
    (fun m ↦ orthHaarExpectation n (A m) * (if m + 1 = 1 then 1 else 0) +
      orthHaarExpectation n (B m) * (if m = 1 then 1 else 0)) 0
    (fun m _ ↦ ((hasDerivAt_cos_pow_mul_sin_pow_zero (2 * k + 1 - m) (m + 1)).const_mul
      (orthHaarExpectation n (A m))).add
      ((hasDerivAt_cos_pow_mul_sin_pow_zero ((2 * k + 1 - m) + 1) m).const_mul
        (orthHaarExpectation n (B m))))
  rw [hconst] at hderiv
  have hzero := (hasDerivAt_const (0 : ℝ) (orthHaarExpectation n F)).unique hderiv
  rw [Finset.sum_add_distrib] at hzero
  have hsumA : (∑ m ∈ Finset.range (2 * k + 2),
      orthHaarExpectation n (A m) * (if m + 1 = 1 then 1 else 0)) =
      orthHaarExpectation n (fun Q ↦ Q idx0 a ^ (2 * (k + 1)) * P Q) := by
    rw [Finset.sum_eq_single 0]
    · simp only [zero_add, ↓reduceIte, mul_one]; congr 1; ext Q; dsimp only [A]
      rw [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero,
        show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]; ring
    · intro m _ hm0; rw [ite_eq_right_iff.mpr (by omega), mul_zero]
    · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
  have hsumB : (∑ m ∈ Finset.range (2 * k + 2),
      orthHaarExpectation n (B m) * (if m = 1 then 1 else 0)) =
      -((2 * k + 1 : ℕ) : ℝ) *
        orthHaarExpectation n (fun Q ↦ Q idx0 a ^ (2 * k) * Q idx0 b ^ 2 * P Q) := by
    rw [Finset.sum_eq_single 1]
    · simp only [↓reduceIte, mul_one]
      have hB1 : B 1 = fun Q ↦ -((2 * k + 1 : ℕ) : ℝ) *
          (Q idx0 a ^ (2 * k) * Q idx0 b ^ 2 * P Q) := by
        ext Q; dsimp only [B]
        rw [Nat.choose_one_right, Nat.add_sub_cancel]; ring
      rw [hB1, orthHaarExpectation_smul]
    · intro m _ hm1; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm1), mul_zero]
    · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
  rw [hsumA, hsumB] at hzero; linarith

private noncomputable def equivFinsetCompl {n : ℕ} (A : Finset (Fin n)) :
    (A ⊕ (Aᶜ : Finset (Fin n))) ≃ Fin n where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun x := if hx : x ∈ A then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
  left_inv := by
    rintro (⟨x, hx⟩ | ⟨x, hx⟩)
    · simp [hx]
    · simp [Finset.mem_compl.mp hx]
  right_inv x := by by_cases hx : x ∈ A <;> simp [hx]

/-- **General single-row even orthogonal Haar moment on `O(n)`**: for `f ≤ n`, `0 < n`, and any
multi-index `α : Fin n → ℕ` with `∑ c, α c = f`,
`𝔼_{Q ∈ O(n)}[∏_c Q_{0,c}^{2 α_c}] = (∏_c (2 α_c - 1)!!) / c_n`. -/
theorem orthHaarExpectation_prod_entry_zero_pow_two_mul {n f : ℕ} (hfn : f ≤ n) (hn : 0 < n)
    (α : Fin n → ℕ) (hα : ∑ c : Fin n, α c = f) :
    orthHaarExpectation n (fun Q ↦ ∏ c : Fin n, Q ⟨0, hn⟩ c ^ (2 * α c)) =
      (∏ c : Fin n, (Nat.doubleFactorial (2 * α c - 1) : ℝ)) / zonalCommonDenom n f := by
  suffices hmain : ∀ (e : ℕ) (α : Fin n → ℕ), ∑ c : Fin n, α c = f →
      ∑ c : Fin n, (α c - 1) = e →
      orthHaarExpectation n (fun Q ↦ ∏ c : Fin n, Q ⟨0, hn⟩ c ^ (2 * α c)) =
        (∏ c : Fin n, (Nat.doubleFactorial (2 * α c - 1) : ℝ)) / zonalCommonDenom n f from
    hmain (∑ c : Fin n, (α c - 1)) α hα rfl
  intro e; induction e with
  | zero =>
    intro α hα he
    have hle1 : ∀ c : Fin n, α c ≤ 1 := fun c ↦ by
      have h0 := Finset.sum_eq_zero_iff.mp he c (Finset.mem_univ c); omega
    have hnum1 : (∏ c : Fin n, (Nat.doubleFactorial (2 * α c - 1) : ℝ)) = 1 :=
      Finset.prod_eq_one fun c _ ↦ by
        have hc := hle1 c
        rcases eq_or_ne (α c) 0 with h0 | h1
        · rw [h0]; simp
        · have hc1 : α c = 1 := by omega
          rw [hc1]; simp
    let S : Finset (Fin n) := Finset.univ.filter fun c ↦ α c = 1
    let T : Finset (Fin n) := Finset.univ.filter fun c : Fin n ↦ c.1 < f
    have hS_card : S.card = f := by
      have hsum_S : ∑ c : Fin n, α c = ∑ c ∈ S, 1 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c ↦ α c = 1) α]
        have h1 : ∑ c ∈ S, α c = ∑ _ ∈ S, 1 :=
          Finset.sum_congr rfl fun c hc ↦ (Finset.mem_filter.mp hc).2
        have h2 : ∑ c ∈ Finset.univ.filter (fun c ↦ ¬ α c = 1), α c = 0 :=
          Finset.sum_eq_zero fun c hc ↦ by
            have := hle1 c; have := (Finset.mem_filter.mp hc).2; omega
        rw [h1, h2, add_zero]
      simpa [hα] using hsum_S.symm
    have hT_card : T.card = f := by
      conv_rhs => rw [← Finset.card_range f]
      exact Finset.card_bij (fun c _ ↦ c.1)
        (fun _ hc ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hc).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun j hj ↦ ⟨⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hfn⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
    let e₁ : T ≃ S := Fintype.equivOfCardEq (by simp [hT_card, hS_card])
    let e₂ : (Tᶜ : Finset (Fin n)) ≃ (Sᶜ : Finset (Fin n)) :=
      Fintype.equivOfCardEq (by simp [hT_card, hS_card])
    let τ : Equiv.Perm (Fin n) :=
      (equivFinsetCompl T).symm.trans ((Equiv.sumCongr e₁ e₂).trans (equivFinsetCompl S))
    have hτ_mem : ∀ c : Fin n, τ c ∈ S ↔ c ∈ T := fun c ↦ by
      by_cases hc : c ∈ T
      · simp [τ, equivFinsetCompl, hc, (e₁ ⟨c, hc⟩).2]
      · simp [τ, equivFinsetCompl, hc, Finset.mem_compl.mp (e₂ ⟨c, Finset.mem_compl.mpr hc⟩).2]
    have hprod_S : (fun Q : Matrix (Fin n) (Fin n) ℝ ↦ ∏ c : Fin n, Q ⟨0, hn⟩ c ^ (2 * α c)) =
        fun Q : Matrix (Fin n) (Fin n) ℝ ↦ ∏ c : Fin n, if c ∈ S then Q ⟨0, hn⟩ c ^ 2 else 1 := by
      ext Q; refine Finset.prod_congr rfl fun c _ ↦ ?_
      by_cases hc : α c = 1
      · simp [S, hc]
      · have hc0 : α c = 0 := by have := hle1 c; omega
        simp [S, hc0]
    have hperm_T : orthHaarExpectation n
          (fun Q : Matrix (Fin n) (Fin n) ℝ ↦ ∏ c : Fin n, if c ∈ S then Q ⟨0, hn⟩ c ^ 2 else 1) =
        orthHaarExpectation n
          (fun Q : Matrix (Fin n) (Fin n) ℝ ↦
            ∏ c : Fin n, if c.1 < f then Q ⟨0, hn⟩ c ^ 2 else 1) := by
      rw [← orthHaarExpectation_perm_cols n τ.symm]
      congr 1; ext Q
      simp only [Matrix.submatrix_apply, id_eq]
      refine (Fintype.prod_equiv τ
        (fun c ↦ if c.1 < f then Q ⟨0, hn⟩ c ^ 2 else 1)
        (fun d ↦ if d ∈ S then Q ⟨0, hn⟩ (τ.symm d) ^ 2 else 1) fun c ↦ ?_).symm
      have hiff : c.1 < f ↔ τ c ∈ S := by
        rw [hτ_mem]; simp [T]
      by_cases hcf : c.1 < f
      · simp [hcf, hiff.mp hcf]
      · simp [hcf, mt hiff.mpr hcf]
    rw [hprod_S, hperm_T]
    simp_rw [← prod_attach_range_eq_univ_ite hn hfn]
    rw [orthHaarExpectation_prod_entry_zero_sq hfn, hnum1, one_div]
  | succ e ih =>
    intro α hα he
    have hex_a : ∃ a : Fin n, 2 ≤ α a := by
      by_contra hno; push Not at hno
      have h0 : ∑ c : Fin n, (α c - 1) = 0 :=
        Finset.sum_eq_zero fun c _ ↦ by have := hno c; omega
      omega
    obtain ⟨a, ha⟩ := hex_a
    have hex_b : ∃ b : Fin n, α b = 0 := by
      by_contra hno; push Not at hno
      have h1 : ∀ c : Fin n, α c = (α c - 1) + 1 := fun c ↦ by have := hno c; omega
      have hsum : ∑ c : Fin n, α c = (∑ c : Fin n, (α c - 1)) + n := by
        calc ∑ c : Fin n, α c = ∑ c : Fin n, ((α c - 1) + 1) :=
              Finset.sum_congr rfl fun c _ ↦ h1 c
          _ = (∑ c : Fin n, (α c - 1)) + n := by simp [Finset.sum_add_distrib]
      omega
    obtain ⟨b, hb⟩ := hex_b
    have hab : a ≠ b := fun h ↦ by subst h; omega
    let k : ℕ := α a - 1
    have hk_pos : 1 ≤ k := by omega
    have hαa : α a = k + 1 := by omega
    let α' : Fin n → ℕ := fun c ↦ if c = a then k else if c = b then 1 else α c
    let R : Finset (Fin n) := (Finset.univ.erase a).erase b
    have hR_ne : ∀ c ∈ R, c ≠ a ∧ c ≠ b := fun c hc ↦
      ⟨Finset.ne_of_mem_erase (Finset.mem_erase.mp hc).2, Finset.ne_of_mem_erase hc⟩
    have hα'_sum : ∑ c : Fin n, α' c = f := by
      rw [← Finset.add_sum_erase Finset.univ α' (Finset.mem_univ a),
        ← Finset.add_sum_erase (Finset.univ.erase a) α'
          (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
      have hα_split := Finset.add_sum_erase Finset.univ α (Finset.mem_univ a)
      rw [← Finset.add_sum_erase (Finset.univ.erase a) α
        (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)] at hα_split
      have hrest : ∑ c ∈ R, α' c = ∑ c ∈ R, α c :=
        Finset.sum_congr rfl fun c hc ↦ by
          obtain ⟨hca, hcb⟩ := hR_ne c hc; simp [α', hca, hcb]
      change α' a + (α' b + ∑ c ∈ R, α' c) = f
      simp only [α', ↓reduceIte, hab.symm, hrest]
      change α a + (α b + ∑ c ∈ R, α c) = ∑ c : Fin n, α c at hα_split
      omega
    have hα'_ex : ∑ c : Fin n, (α' c - 1) = e := by
      rw [← Finset.add_sum_erase Finset.univ (fun c ↦ α' c - 1) (Finset.mem_univ a),
        ← Finset.add_sum_erase (Finset.univ.erase a) (fun c ↦ α' c - 1)
          (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
      have he_split := Finset.add_sum_erase Finset.univ (fun c ↦ α c - 1) (Finset.mem_univ a)
      rw [← Finset.add_sum_erase (Finset.univ.erase a) (fun c ↦ α c - 1)
        (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)] at he_split
      have hrest : ∑ c ∈ R, (α' c - 1) = ∑ c ∈ R, (α c - 1) :=
        Finset.sum_congr rfl fun c hc ↦ by
          obtain ⟨hca, hcb⟩ := hR_ne c hc; simp [α', hca, hcb]
      change (α' a - 1) + ((α' b - 1) + ∑ c ∈ R, (α' c - 1)) = e
      simp only [α', ↓reduceIte, hab.symm, hrest]
      change (α a - 1) + ((α b - 1) + ∑ c ∈ R, (α c - 1)) = ∑ c : Fin n, (α c - 1) at he_split
      omega
    let P (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∏ c ∈ R, Q ⟨0, hn⟩ c ^ (2 * α c)
    have hP_cont : Continuous P :=
      continuous_prod_finset R _ fun c _ ↦ by fun_prop
    have hP_rot : ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ), P (Q * planeRot n a b θ) = P Q :=
      fun Q θ ↦ Finset.prod_congr rfl fun c hc ↦ by
        obtain ⟨hca, hcb⟩ := hR_ne c hc
        simp [mul_planeRot_apply Q hab θ ⟨0, hn⟩ c, hca, hcb]
    have hlhs_eq : (fun Q : Matrix (Fin n) (Fin n) ℝ ↦ ∏ c : Fin n, Q ⟨0, hn⟩ c ^ (2 * α c)) =
        fun Q ↦ Q ⟨0, hn⟩ a ^ (2 * (k + 1)) * P Q := by
      ext Q
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
        ← Finset.mul_prod_erase (Finset.univ.erase a) _
          (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
      change Q ⟨0, hn⟩ a ^ (2 * α a) * (Q ⟨0, hn⟩ b ^ (2 * α b) * P Q) = _
      rw [hαa, hb]; ring
    have hrhs_eq : (fun Q : Matrix (Fin n) (Fin n) ℝ ↦ ∏ c : Fin n, Q ⟨0, hn⟩ c ^ (2 * α' c)) =
        fun Q ↦ Q ⟨0, hn⟩ a ^ (2 * k) * Q ⟨0, hn⟩ b ^ 2 * P Q := by
      ext Q
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
        ← Finset.mul_prod_erase (Finset.univ.erase a) _
          (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
      have hrest : (∏ c ∈ R, Q ⟨0, hn⟩ c ^ (2 * α' c)) = P Q :=
        Finset.prod_congr rfl fun c hc ↦ by
          obtain ⟨hca, hcb⟩ := hR_ne c hc; simp [α', hca, hcb]
      change Q ⟨0, hn⟩ a ^ (2 * α' a) *
        (Q ⟨0, hn⟩ b ^ (2 * α' b) * ∏ c ∈ R, Q ⟨0, hn⟩ c ^ (2 * α' c)) = _
      simp only [α', ↓reduceIte, hab.symm, hrest]; ring
    have hdf_eq : (∏ c : Fin n, (Nat.doubleFactorial (2 * α c - 1) : ℝ)) =
        ((2 * k + 1 : ℕ) : ℝ) * ∏ c : Fin n, (Nat.doubleFactorial (2 * α' c - 1) : ℝ) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
        ← Finset.mul_prod_erase (Finset.univ.erase a) _
          (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
      conv_rhs =>
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
          ← Finset.mul_prod_erase (Finset.univ.erase a) _
            (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
      have hrest : (∏ c ∈ R, (Nat.doubleFactorial (2 * α c - 1) : ℝ)) =
          ∏ c ∈ R, (Nat.doubleFactorial (2 * α' c - 1) : ℝ) :=
        Finset.prod_congr rfl fun c hc ↦ by
          obtain ⟨hca, hcb⟩ := hR_ne c hc; simp [α', hca, hcb]
      change (Nat.doubleFactorial (2 * α a - 1) : ℝ) *
          ((Nat.doubleFactorial (2 * α b - 1) : ℝ) *
            ∏ c ∈ R, (Nat.doubleFactorial (2 * α c - 1) : ℝ)) =
        ((2 * k + 1 : ℕ) : ℝ) * ((Nat.doubleFactorial (2 * α' a - 1) : ℝ) *
          ((Nat.doubleFactorial (2 * α' b - 1) : ℝ) *
            ∏ c ∈ R, (Nat.doubleFactorial (2 * α' c - 1) : ℝ)))
      simp only [α', ↓reduceIte, hab.symm, hαa, hb, hrest]
      have hdf0 : Nat.doubleFactorial (2 * 0 - 1) = 1 := by decide
      have hdf1 : Nat.doubleFactorial (2 * 1 - 1) = 1 := by decide
      have hdfa : Nat.doubleFactorial (2 * (k + 1) - 1) =
          (2 * k + 1) * Nat.doubleFactorial (2 * k - 1) := by
        rw [show 2 * (k + 1) - 1 = (2 * k - 1) + 2 by omega, Nat.doubleFactorial_add_two,
          show (2 * k - 1) + 2 = 2 * k + 1 by omega]
      rw [hdf0, hdf1, hdfa, Nat.cast_mul, Nat.cast_one]; ring
    rw [hlhs_eq, orthHaarExpectation_entry_pow_succ_eq hn hab k P hP_cont hP_rot,
      ← hrhs_eq, ih α' hα'_sum hα'_ex, hdf_eq, mul_div_assoc']

end OrthogonalMoments

end Papers.arxiv_2410_13558
