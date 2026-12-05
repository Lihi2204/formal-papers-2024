/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Monkman, J. Sirker, "Hidden zero modes
   and topology of multiband non-Hermitian systems", arXiv:2405.09728 (v4),
   https://arxiv.org/abs/2405.09728v4, DOI: https://doi.org/10.1103/PhysRevLett.134.056601.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09728.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Example 2 and Opposite-Hopping Perturbation Hiding of Zero Modes

Formalizes Example 2 and its opposite-hopping perturbations in Section 4 of Monkman and Sirker
(`arXiv:2405.09728v4`, `hidden_arxiv_v4.tex`, lines 100--128):
Eqs. (104)--(119) (`example2Symbol`, `h_0`, `h_{-1}`, `h_1`, `T_{Ã} ≠ T_{Ã^T}`), line 120 and
Fig. 1(a)--(d) (exact semi-infinite kernels, `ind`, `splittingNullity = 2`), unperturbed finite
chain `ker(H_m) = span{|m,0⟩, |m,2⟩}`, and line 127 Models A & B (`0 < ε < 1`, winding `1`,
`splittingNullity = 1`, vanishing finite kernels on even-cell chains `m = 2k + 1` for Model A and
all chains `m` for Model B, and `IsHiddenZeroModeSeq` witnesses).
All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open PaperLib PaperLib.BlockToeplitz Filter MeasureTheory TauCeti
open scoped BigOperators ENNReal InnerProductSpace Matrix Topology

namespace Papers.arxiv_2405_09728

section Helpers

private abbrev VH3 := VecHardySpace (EuclideanSpace ℂ (Fin 3))
private abbrev ES3 (m : ℕ) := EuclideanSpace ℂ (Fin (m + 1) × Fin 3)

private lemma one_sub_ofReal_ne_zero {ε : ℝ} (hε1 : ε < 1) : (1 - (ε : ℂ)) ≠ 0 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]; linarith

private lemma blochFourierCoeff_eq_tridiag {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (H0 H1 Hm1 : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ (t : UnitAddCircle) (a b : Fin n), A t a b =
      H0 a b + H1 a b * fourier (T := 1) 1 t + Hm1 a b * fourier (T := 1) (-1) t) (j : ℤ) :
    blochFourierCoeff A j =
      if j = 0 then H0 else if j = -1 then H1 else if j = 1 then Hm1 else 0 := by
  ext a b; rw [blochFourierCoeff_entry]
  let f0 : C(UnitAddCircle, ℂ) := H0 a b • fourier (T := 1) 0
  let f1 : C(UnitAddCircle, ℂ) := H1 a b • fourier (T := 1) 1
  let fm1 : C(UnitAddCircle, ℂ) := Hm1 a b • fourier (T := 1) (-1)
  have hf (c : ℂ) (k m : ℤ) :
      fourierCoeff (c • (fourier (T := 1) k : UnitAddCircle → ℂ)) m =
        if m = k then c else 0 := by
    rw [fourierCoeff.const_smul, fourierCoeff_fourier_eq_ite, smul_eq_mul]; split_ifs <;> simp
  have hint (c : C(UnitAddCircle, ℂ)) :
      Integrable (c : UnitAddCircle → ℂ) AddCircle.haarAddCircle :=
    c.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcont : (continuousMatrixEntry A a b : UnitAddCircle → ℂ) =
      ((f0 : UnitAddCircle → ℂ) + (f1 : UnitAddCircle → ℂ)) + (fm1 : UnitAddCircle → ℂ) := by
    ext t; simpa [f0, f1, fm1, continuousMatrixEntry_apply] using h t a b
  rw [hcont, congrFun (fourierCoeff.add ((hint f0).add (hint f1)) (hint fm1)) (-j),
    Pi.add_apply, congrFun (fourierCoeff.add (hint f0) (hint f1)) (-j), Pi.add_apply]
  change fourierCoeff (H0 a b • (fourier (T := 1) 0 : UnitAddCircle → ℂ)) (-j) +
    fourierCoeff (H1 a b • (fourier (T := 1) 1 : UnitAddCircle → ℂ)) (-j) +
    fourierCoeff (Hm1 a b • (fourier (T := 1) (-1) : UnitAddCircle → ℂ)) (-j) = _
  rw [hf, hf, hf]
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  · rcases eq_or_ne j (-1) with rfl | hjm1
    · simp
    · rcases eq_or_ne j 1 with rfl | hj1
      · simp
      · simp [hj0, hjm1, hj1, show -j ≠ 0 by omega, show -j ≠ 1 by omega, show -j ≠ -1 by omega]

private lemma hardyCoeff_tendsto_zero {n : ℕ}
    (f : VecHardySpace (EuclideanSpace ℂ (Fin n))) (a : Fin n) :
    Tendsto (fun r : ℕ ↦ ‖⟪siteBasisVec n r a, f⟫_ℂ‖) atTop (𝓝 0) := by
  have hs := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp
    (hardyBasis.repr (vecHardyFinEquiv n f a)).2
  simp only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two, ← inner_siteBasisVec] at hs
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hs.tendsto_atTop_zero

private lemma finiteRange_reflected {n : ℕ} {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hM : ∀ j : ℤ, 1 < j.natAbs → blochFourierCoeff A j = 0) :
    ∀ j : ℤ, 1 < j.natAbs → blochFourierCoeff (reflectedSymbol A) j = 0 := fun j hj ↦ by
  rw [blochFourierCoeff_reflectedSymbol]; exact hM (-j) (by simpa using hj)

private lemma finiteRange_star {n : ℕ} {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hM : ∀ j : ℤ, 1 < j.natAbs → blochFourierCoeff A j = 0) :
    ∀ j : ℤ, 1 < j.natAbs → blochFourierCoeff (star A) j = 0 := fun j hj ↦ by
  rw [blochFourierCoeff_star, hM (-j) (by simpa using hj), Matrix.conjTranspose_zero]

private lemma inner_toeplitz_range_one {n : ℕ}
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hM : ∀ j : ℤ, 1 < j.natAbs → blochFourierCoeff A j = 0)
    (f : VecHardySpace (EuclideanSpace ℂ (Fin n))) (r : ℕ) (a : Fin n) :
    ⟪siteBasisVec n r a, continuousBlockToeplitz A f⟫_ℂ = ∑ b : Fin n,
      ((if 0 < r then blochFourierCoeff A (-1) a b * ⟪siteBasisVec n (r - 1) b, f⟫_ℂ else 0) +
        blochFourierCoeff A 0 a b * ⟪siteBasisVec n r b, f⟫_ℂ +
        blochFourierCoeff A 1 a b * ⟪siteBasisVec n (r + 1) b, f⟫_ℂ) := by
  rw [inner_siteBasisVec_continuousBlockToeplitz_of_finiteRange A 1 hM f r a]
  rcases r with _ | s
  · simp [Finset.sum_range_succ, Finset.sum_add_distrib]
  · have hrest : ∑ c ∈ Finset.range s, ∑ b : Fin n,
        blochFourierCoeff A ((c : ℤ) - ((s + 1 : ℕ) : ℤ)) a b * ⟪siteBasisVec n c b, f⟫_ℂ = 0 :=
      Finset.sum_eq_zero fun c hc ↦ Finset.sum_eq_zero fun b _ ↦ by
        have := Finset.mem_range.mp hc; rw [hM _ (by omega)]; simp
    rw [show s + 1 + 1 + 1 = s + 3 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, hrest, zero_add, show (s : ℤ) - ((s + 1 : ℕ) : ℤ) = -1 by omega,
      show ((s + 1 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) = 0 by omega,
      show ((s + 2 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) = 1 by omega]
    simp [← Finset.sum_add_distrib]

private lemma blockFiniteSection_range_one_coord {n : ℕ}
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hM : ∀ j : ℤ, 1 < j.natAbs → blochFourierCoeff A j = 0)
    (m : ℕ) (x : EuclideanSpace ℂ (Fin (m + 1) × Fin n)) (r : Fin (m + 1)) (a : Fin n) :
    blockFiniteSection A m x (r, a) =
      (if _ : 0 < (r : ℕ) then
        ∑ b : Fin n, blochFourierCoeff A (-1) a b * x (⟨(r : ℕ) - 1, by omega⟩, b) else 0) +
      (∑ b : Fin n, blochFourierCoeff A 0 a b * x (r, b)) +
      (if _ : (r : ℕ) < m then
        ∑ b : Fin n, blochFourierCoeff A 1 a b * x (⟨(r : ℕ) + 1, by omega⟩, b) else 0) := by
  let g (c : Fin (m + 1)) : ℂ := ∑ b : Fin n, blochFourierCoeff A ((c : ℤ) - r) a b * x (c, b)
  have hdec (c : Fin (m + 1)) : g c =
      (if (c : ℕ) + 1 = r then g c else 0) + (if c = r then g c else 0) +
        (if (c : ℕ) = (r : ℕ) + 1 then g c else 0) := by
    by_cases h1 : (c : ℕ) + 1 = (r : ℕ)
    · have h2 : c ≠ r := fun h ↦ by subst h; omega
      have h3 : (c : ℕ) ≠ (r : ℕ) + 1 := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h3), add_zero, add_zero]
    · by_cases h2 : c = r
      · subst h2
        have h3 : (c : ℕ) ≠ (c : ℕ) + 1 := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h3), zero_add, add_zero]
      · by_cases h3 : (c : ℕ) = (r : ℕ) + 1
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
            ite_eq_left_iff.mpr (fun h ↦ absurd h3 h), zero_add, zero_add]
        · have hg : g c = 0 := Finset.sum_eq_zero fun b _ ↦ by
            have : (c : ℕ) ≠ (r : ℕ) := fun h ↦ h2 (Fin.ext h)
            rw [hM _ (by omega)]; simp
          simp [h1, h2, h3, hg]
  have hL : (∑ c : Fin (m + 1), if (c : ℕ) + 1 = r then g c else 0) =
      if _ : 0 < (r : ℕ) then g ⟨(r : ℕ) - 1, by omega⟩ else 0 := by
    split_ifs with hr
    · have heq : ∀ c : Fin (m + 1), ((c : ℕ) + 1 = r) ↔ c = ⟨(r : ℕ) - 1, by omega⟩ :=
        fun c ↦ ⟨fun h ↦ Fin.ext (by dsimp; omega), fun h ↦ by subst h; dsimp; omega⟩
      simp_rw [heq]; simp
    · exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  have hR : (∑ c : Fin (m + 1), if (c : ℕ) = (r : ℕ) + 1 then g c else 0) =
      if _ : (r : ℕ) < m then g ⟨(r : ℕ) + 1, by omega⟩ else 0 := by
    split_ifs with hr
    · have heq : ∀ c : Fin (m + 1), ((c : ℕ) = (r : ℕ) + 1) ↔ c = ⟨(r : ℕ) + 1, by omega⟩ :=
        fun c ↦ ⟨fun h ↦ Fin.ext (by dsimp; omega), fun h ↦ by subst h; rfl⟩
      simp_rw [heq]; simp
    · exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right_iff.mpr fun h ↦ by
        have := c.isLt; omega
  rw [blockFiniteSection_apply_coord]; change ∑ c : Fin (m + 1), g c = _
  rw [Finset.sum_congr rfl fun c _ ↦ hdec c, Finset.sum_add_distrib, Finset.sum_add_distrib,
    hL, hR, show (∑ c : Fin (m + 1), if c = r then g c else 0) = g r by simp]
  simp only [g, sub_self]; congr 1
  · congr 1; split_ifs with hr
    · exact Finset.sum_congr rfl fun b _ ↦ by
        rw [show (⟨(r : ℕ) - 1, by omega⟩ : Fin (m + 1)).val - (r : ℤ) = -1 by dsimp; omega]
    · rfl
  · split_ifs with hr
    · exact Finset.sum_congr rfl fun b _ ↦ by
        rw [show (⟨(r : ℕ) + 1, by omega⟩ : Fin (m + 1)).val - (r : ℤ) = 1 by dsimp; omega]
    · rfl

private lemma eq_of_inner_siteBasisVec {n : ℕ} {f g : VecHardySpace (EuclideanSpace ℂ (Fin n))}
    (h : ∀ r a, ⟪siteBasisVec n r a, f⟫_ℂ = ⟪siteBasisVec n r a, g⟫_ℂ) : f = g := by
  rw [← sub_eq_zero, eq_zero_iff_forall_inner_siteBasisVec_eq_zero]
  intro r a; rw [inner_sub_right, h r a, sub_self]

private lemma span_singleton_eq_ker_of_eq_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : E →L[ℂ] E) (v : E)
    (hv : T v = 0) (hrep : ∀ f : E, T f = 0 → ∃ c : ℂ, f = c • v) :
    LinearMap.ker (T : E →ₗ[ℂ] E) = Submodule.span ℂ {v} := by
  ext f; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_span_singleton]
  exact ⟨fun hf ↦ by obtain ⟨c, hc⟩ := hrep f hf; exact ⟨c, hc.symm⟩,
    fun ⟨c, hc⟩ ↦ by rw [← hc, map_smul, hv, smul_zero]⟩

private lemma span_pair_eq_ker_of_eq_lincomb {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : E →L[ℂ] E) (u v : E)
    (hu : T u = 0) (hv : T v = 0) (hrep : ∀ f : E, T f = 0 → ∃ a b : ℂ, f = a • u + b • v) :
    LinearMap.ker (T : E →ₗ[ℂ] E) = Submodule.span ℂ {u, v} := by
  ext f; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_span_pair]
  exact ⟨fun hf ↦ by obtain ⟨a, b, hab⟩ := hrep f hf; exact ⟨a, b, hab.symm⟩,
    fun ⟨a, b, hab⟩ ↦ by
      rw [← hab, map_add, map_smul, map_smul, hu, hv, smul_zero, smul_zero, add_zero]⟩

private lemma finrank_ker_span_pair {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℂ = 0) :
    Module.finrank ℂ (Submodule.span ℂ ({u, v} : Set E)) = 2 := by
  let b : Fin 2 → E := ![u, v]
  have hrange : Set.range b = {u, v} := by
    ext z; simp only [Set.mem_range, Fin.exists_fin_two, b, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have horth : Orthonormal ℂ b := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;>
      simp [b, hu, hv, huv, inner_self_eq_norm_sq_to_K, ← inner_conj_symm]
  rw [← hrange, finrank_span_eq_card horth.linearIndependent, Fintype.card_fin]

private lemma inner_siteBasisVec_ite (n r s : ℕ) (a b : Fin n) :
    ⟪siteBasisVec n r a, siteBasisVec n s b⟫_ℂ = if (r, a) = (s, b) then (1 : ℂ) else 0 :=
  (orthonormal_iff_ite.mp (orthonormal_siteBasisVec n)) (r, a) (s, b)

private lemma norm_le_of_entry {ι : Type*} [Fintype ι] (x : EuclideanSpace ℂ ι) (p : ι) :
    ‖x p‖ ≤ ‖x‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.single_le_sum (fun q _ ↦ sq_nonneg (‖x q‖)) (Finset.mem_univ p)

private lemma det_example2_shape (A : Matrix (Fin 3) (Fin 3) ℂ) (t : UnitAddCircle)
    (ε d : ℂ) (h00 : A 0 0 = fourier (T := 1) 1 t) (h01 : A 0 1 = 1) (h02 : A 0 2 = 0)
    (h10 : A 1 0 = ε) (h11 : A 1 1 = fourier (T := 1) (-1) t) (h12 : A 1 2 = 0)
    (h21 : A 2 1 = 1) (h22 : A 2 2 = d) : A.det = (1 - ε) * d := by
  rw [Matrix.det_fin_three, h00, h01, h02, h10, h11, h12, h21, h22]
  have h1m1 : (fourier (T := 1) 1 t : ℂ) * fourier (T := 1) (-1) t = 1 := by
    rw [← fourier_add]; simp
  calc _ = (fourier (T := 1) 1 t * fourier (T := 1) (-1) t - ε) * d := by ring
    _ = (1 - ε) * d := by rw [h1m1]

end Helpers

section Example2Model

/-- `3 × 3` multiband Bloch symbol `h(k)` of Example 2. -/
def example2Symbol : C(UnitAddCircle, Matrix (Fin 3) (Fin 3) ℂ) :=
  ofMatrixContinuousMap <| Matrix.of fun i j : Fin 3 ↦
    if i = 0 ∧ j = 0 then fourier (T := 1) 1 else if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 1 then fourier (T := 1) (-1) else if i = 2 ∧ j = 1 then 1
    else if i = 2 ∧ j = 2 then fourier (T := 1) 1 else 0

theorem example2Symbol_def :
    example2Symbol = ofMatrixContinuousMap (Matrix.of fun i j : Fin 3 ↦
      if i = 0 ∧ j = 0 then fourier (T := 1) 1 else if i = 0 ∧ j = 1 then 1
      else if i = 1 ∧ j = 1 then fourier (T := 1) (-1) else if i = 2 ∧ j = 1 then 1
      else if i = 2 ∧ j = 2 then fourier (T := 1) 1 else 0) := by simp only [example2Symbol]

@[simp] theorem example2Symbol_apply (t : UnitAddCircle) (i j : Fin 3) :
    example2Symbol t i j =
      if i = 0 ∧ j = 0 then fourier (T := 1) 1 t else if i = 0 ∧ j = 1 then 1
      else if i = 1 ∧ j = 1 then fourier (T := 1) (-1) t else if i = 2 ∧ j = 1 then 1
      else if i = 2 ∧ j = 2 then fourier (T := 1) 1 t else 0 := by
  simp only [example2Symbol, ofMatrixContinuousMap_apply, Matrix.of_apply]; split_ifs <;> simp

/-- On-site hopping matrix `h_0` of Example 2. -/
def example2H0 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦ if (i = 0 ∨ i = 2) ∧ j = 1 then 1 else 0

theorem example2H0_def :
    example2H0 = Matrix.of fun i j : Fin 3 ↦ if (i = 0 ∨ i = 2) ∧ j = 1 then 1 else 0 := by
  simp only [example2H0]

@[simp] theorem example2H0_apply (i j : Fin 3) :
    example2H0 i j = if (i = 0 ∨ i = 2) ∧ j = 1 then 1 else 0 := by
  simp only [example2H0, Matrix.of_apply]

/-- Nearest-neighbor rightward hopping matrix `h_{-1}` of Example 2. -/
def example2HNeg1 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦ if i = j ∧ (i = 0 ∨ i = 2) then 1 else 0

theorem example2HNeg1_def :
    example2HNeg1 = Matrix.of fun i j : Fin 3 ↦ if i = j ∧ (i = 0 ∨ i = 2) then 1 else 0 := by
  simp only [example2HNeg1]

@[simp] theorem example2HNeg1_apply (i j : Fin 3) :
    example2HNeg1 i j = if i = j ∧ (i = 0 ∨ i = 2) then 1 else 0 := by
  simp only [example2HNeg1, Matrix.of_apply]

/-- Nearest-neighbor leftward hopping matrix `h_1` of Example 2. -/
def example2HPos1 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦ if i = 1 ∧ j = 1 then 1 else 0

theorem example2HPos1_def :
    example2HPos1 = Matrix.of fun i j : Fin 3 ↦ if i = 1 ∧ j = 1 then 1 else 0 := by
  simp only [example2HPos1]

@[simp] theorem example2HPos1_apply (i j : Fin 3) :
    example2HPos1 i j = if i = 1 ∧ j = 1 then 1 else 0 := by
  simp only [example2HPos1, Matrix.of_apply]

/-- Exact real-space Fourier hopping matrices of `example2Symbol`. -/
theorem blochFourierCoeff_example2Symbol (j : ℤ) :
    blochFourierCoeff example2Symbol j =
      if j = 0 then example2H0 else if j = -1 then example2HNeg1
      else if j = 1 then example2HPos1 else 0 :=
  blochFourierCoeff_eq_tridiag example2Symbol example2H0 example2HNeg1 example2HPos1
    (fun t a b ↦ by fin_cases a <;> fin_cases b <;> simp) j

@[simp] theorem blochFourierCoeff_example2Symbol_zero :
    blochFourierCoeff example2Symbol 0 = example2H0 := by simp [blochFourierCoeff_example2Symbol]

@[simp] theorem blochFourierCoeff_example2Symbol_neg_one :
    blochFourierCoeff example2Symbol (-1) = example2HNeg1 := by
  simp [blochFourierCoeff_example2Symbol]

@[simp] theorem blochFourierCoeff_example2Symbol_one :
    blochFourierCoeff example2Symbol 1 = example2HPos1 := by simp [blochFourierCoeff_example2Symbol]

theorem blochFourierCoeff_example2Symbol_ne {j : ℤ} (hj0 : j ≠ 0) (hjm1 : j ≠ -1)
    (hj1 : j ≠ 1) : blochFourierCoeff example2Symbol j = 0 := by
  simp [blochFourierCoeff_example2Symbol, hj0, hjm1, hj1]

/-- Exact determinant formula `det(h(k)) = e^{ik}` for Example 2. -/
theorem example2Symbol_det (t : UnitAddCircle) : (example2Symbol t).det = fourier (T := 1) 1 t := by
  simpa using det_example2_shape (example2Symbol t) t 0 (fourier (T := 1) 1 t)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

/-- Point-gap condition for Example 2: `det(h(k)) = e^{ik} ≠ 0` everywhere. -/
theorem example2Symbol_det_ne_zero (t : UnitAddCircle) : (example2Symbol t).det ≠ 0 := by
  rw [example2Symbol_det]; exact fourier_apply_ne_zero 1 t

/-- Bloch winding number of Example 2: `ℐ = 1`. -/
theorem example2Symbol_winding : circleWindingNumber (detContinuousMap example2Symbol) = 1 := by
  rw [show detContinuousMap example2Symbol = fourier (T := 1) 1 from
    ContinuousMap.ext example2Symbol_det, circleWindingNumber_fourier]

/-- Reflected Bloch winding number of Example 2: `ℐ̃ = -1`. -/
theorem example2Symbol_reflected_winding :
    circleWindingNumber (detContinuousMap (reflectedSymbol example2Symbol)) = -1 := by
  rw [circleWindingNumber_det_reflectedSymbol example2Symbol_det_ne_zero, example2Symbol_winding]

/-- On the semi-infinite chain, `T_{Ã} ≠ T_{Ã^T}` for Example 2. -/
theorem example2_reflected_ne_transpose :
    continuousBlockToeplitz (reflectedSymbol example2Symbol) ≠
      continuousBlockToeplitz (reflectedSymbol (transposeSymbol example2Symbol)) := fun heq ↦ by
  have hi := congrArg (⟪siteBasisVec 3 0 0, · (siteBasisVec 3 0 1)⟫_ℂ) heq
  rw [inner_continuousBlockToeplitz_siteBasisVec, inner_continuousBlockToeplitz_siteBasisVec] at hi
  simp at hi

/-- On every finite chain `m : ℕ`, `H̃_m ≠ H_m^T` for Example 2. -/
theorem example2_finite_reflected_ne_transpose (m : ℕ) :
    blockFiniteSection (reflectedSymbol example2Symbol) m ≠
      blockFiniteSection (reflectedSymbol (transposeSymbol example2Symbol)) m := fun heq ↦ by
  have hi := congrArg (⟪PiLp.single 2 ((0 : Fin (m + 1)), (0 : Fin 3)) (1 : ℂ),
    · (PiLp.single 2 ((0 : Fin (m + 1)), (1 : Fin 3)) (1 : ℂ))⟫_ℂ) heq
  rw [inner_blockFiniteSection_single, inner_blockFiniteSection_single] at hi; simp at hi

end Example2Model

section CoordHelpers

private def IsPerturbedExample2 (A : C(UnitAddCircle, Matrix (Fin 3) (Fin 3) ℂ))
    (ε h0_22 h1_22 : ℂ) : Prop :=
  blochFourierCoeff A 0 = Matrix.of (fun i b : Fin 3 ↦
    if (i = 0 ∨ i = 2) ∧ b = 1 then 1
    else if i = 1 ∧ b = 0 then ε else if i = 2 ∧ b = 2 then h0_22 else 0) ∧
  blochFourierCoeff A (-1) = example2HNeg1 ∧
  blochFourierCoeff A 1 = Matrix.of (fun i b : Fin 3 ↦
    if i = 1 ∧ b = 1 then 1 else if i = 2 ∧ b = 2 then h1_22 else 0) ∧
  ∀ j : ℤ, 1 < j.natAbs → blochFourierCoeff A j = 0

private lemma example2_isPerturbed : IsPerturbedExample2 example2Symbol 0 0 0 :=
  ⟨by ext i b; fin_cases i <;> fin_cases b <;> simp, by simp,
   by ext i b; fin_cases i <;> fin_cases b <;> simp,
   fun _ hj ↦ blochFourierCoeff_example2Symbol_ne (by omega) (by omega) (by omega)⟩

private lemma perturbed_coord {A : C(UnitAddCircle, Matrix (Fin 3) (Fin 3) ℂ)}
    {ε h0_22 h1_22 : ℂ} (hA : IsPerturbedExample2 A ε h0_22 h1_22)
    (f : VH3) (r : ℕ) (a : Fin 3) :
    ⟪siteBasisVec 3 r a, continuousBlockToeplitz A f⟫_ℂ =
      if a = 0 then
        (if 0 < r then ⟪siteBasisVec 3 (r - 1) 0, f⟫_ℂ else 0) + ⟪siteBasisVec 3 r 1, f⟫_ℂ
      else if a = 1 then ε * ⟪siteBasisVec 3 r 0, f⟫_ℂ + ⟪siteBasisVec 3 (r + 1) 1, f⟫_ℂ
      else (if 0 < r then ⟪siteBasisVec 3 (r - 1) 2, f⟫_ℂ else 0) + ⟪siteBasisVec 3 r 1, f⟫_ℂ +
        h0_22 * ⟪siteBasisVec 3 r 2, f⟫_ℂ + h1_22 * ⟪siteBasisVec 3 (r + 1) 2, f⟫_ℂ := by
  rw [inner_toeplitz_range_one hA.2.2.2, Fin.sum_univ_three]
  rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) a with rfl | rfl | rfl <;>
    simp [hA.1, hA.2.1, hA.2.2.1, add_comm (G := ℂ), add_left_comm (G := ℂ)]

private lemma perturbed_reflected_coord {A : C(UnitAddCircle, Matrix (Fin 3) (Fin 3) ℂ)}
    {ε h0_22 h1_22 : ℂ} (hA : IsPerturbedExample2 A ε h0_22 h1_22)
    (f : VH3) (r : ℕ) (a : Fin 3) :
    ⟪siteBasisVec 3 r a, continuousBlockToeplitz (reflectedSymbol A) f⟫_ℂ =
      if a = 0 then ⟪siteBasisVec 3 r 1, f⟫_ℂ + ⟪siteBasisVec 3 (r + 1) 0, f⟫_ℂ
      else if a = 1 then
        (if 0 < r then ⟪siteBasisVec 3 (r - 1) 1, f⟫_ℂ else 0) + ε * ⟪siteBasisVec 3 r 0, f⟫_ℂ
      else (if 0 < r then h1_22 * ⟪siteBasisVec 3 (r - 1) 2, f⟫_ℂ else 0) +
        ⟪siteBasisVec 3 r 1, f⟫_ℂ + h0_22 * ⟪siteBasisVec 3 r 2, f⟫_ℂ +
        ⟪siteBasisVec 3 (r + 1) 2, f⟫_ℂ := by
  rw [inner_toeplitz_range_one (finiteRange_reflected hA.2.2.2), Fin.sum_univ_three]
  rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) a with rfl | rfl | rfl <;>
    simp [hA.1, hA.2.1, hA.2.2.1, add_comm (G := ℂ), add_left_comm (G := ℂ)]

private lemma perturbed_finite_coord {A : C(UnitAddCircle, Matrix (Fin 3) (Fin 3) ℂ)}
    {ε h0_22 h1_22 : ℂ} (hA : IsPerturbedExample2 A ε h0_22 h1_22)
    {m : ℕ} (x : ES3 m) (r : Fin (m + 1)) (a : Fin 3) :
    blockFiniteSection A m x (r, a) =
      if a = 0 then (if _ : 0 < (r : ℕ) then x (⟨(r : ℕ) - 1, by omega⟩, 0) else 0) + x (r, 1)
      else if a = 1 then
        ε * x (r, 0) + (if _ : (r : ℕ) < m then x (⟨(r : ℕ) + 1, by omega⟩, 1) else 0)
      else (if _ : 0 < (r : ℕ) then x (⟨(r : ℕ) - 1, by omega⟩, 2) else 0) + x (r, 1) +
        h0_22 * x (r, 2) +
        (if _ : (r : ℕ) < m then h1_22 * x (⟨(r : ℕ) + 1, by omega⟩, 2) else 0) := by
  rw [blockFiniteSection_range_one_coord hA.2.2.2]
  rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) a with rfl | rfl | rfl <;>
    simp [Fin.sum_univ_three, hA.1, hA.2.1, hA.2.2.1, add_assoc (G := ℂ)]

end CoordHelpers

section Example2SemiInfiniteKernels

/-- Real-space hopping matrix elements of `H = T_{example2Symbol}` matching Figure 1(a). -/
theorem example2_hopping_action (r c : ℕ) (a b : Fin 3) :
    ⟪siteBasisVec 3 r a, continuousBlockToeplitz example2Symbol (siteBasisVec 3 c b)⟫_ℂ =
      if (c = r ∧ b = 1 ∧ (a = 0 ∨ a = 2)) ∨ (r = c + 1 ∧ a = b ∧ (a = 0 ∨ a = 2)) ∨
          (c = r + 1 ∧ a = 1 ∧ b = 1) then 1 else 0 := by
  rw [inner_continuousBlockToeplitz_siteBasisVec, blochFourierCoeff_example2Symbol]
  by_cases h0 : (c : ℤ) - r = 0
  · obtain rfl : c = r := by omega
    fin_cases a <;> fin_cases b <;> simp
  · by_cases hm1 : (c : ℤ) - r = -1
    · obtain rfl : r = c + 1 := by omega
      rw [hm1]; fin_cases a <;> fin_cases b <;> simp [show c ≠ c + 1 + 1 by omega]
    · by_cases h1 : (c : ℤ) - r = 1
      · obtain rfl : c = r + 1 := by omega
        rw [h1]; fin_cases a <;> fin_cases b <;> simp [show r ≠ r + 1 + 1 by omega]
      · simp [h0, hm1, h1, show c ≠ r by omega, show r ≠ c + 1 by omega, show c ≠ r + 1 by omega]

/-- Real-space hopping matrix elements of `H†` matching Figure 1(b). -/
theorem example2_adjoint_hopping_action (r c : ℕ) (a b : Fin 3) :
    ⟪siteBasisVec 3 r a,
        (continuousBlockToeplitz example2Symbol).adjoint (siteBasisVec 3 c b)⟫_ℂ =
      if (c = r ∧ a = 1 ∧ (b = 0 ∨ b = 2)) ∨ (c = r + 1 ∧ a = b ∧ (a = 0 ∨ a = 2)) ∨
          (r = c + 1 ∧ a = 1 ∧ b = 1) then 1 else 0 := by
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, example2_hopping_action]
  split_ifs with h1 h2 h2 <;> simp_all [or_comm] <;> tauto

/-- Real-space hopping matrix elements of the reflected operator `H̃` matching Figure 1(c). -/
theorem example2_reflected_hopping_action (r c : ℕ) (a b : Fin 3) :
    ⟪siteBasisVec 3 r a,
        continuousBlockToeplitz (reflectedSymbol example2Symbol) (siteBasisVec 3 c b)⟫_ℂ =
      if (c = r ∧ b = 1 ∧ (a = 0 ∨ a = 2)) ∨ (c = r + 1 ∧ a = b ∧ (a = 0 ∨ a = 2)) ∨
          (r = c + 1 ∧ a = 1 ∧ b = 1) then 1 else 0 := by
  rw [inner_continuousBlockToeplitz_siteBasisVec, blochFourierCoeff_reflectedSymbol,
    show -((c : ℤ) - r) = (r : ℤ) - c by ring, ← inner_continuousBlockToeplitz_siteBasisVec,
    example2_hopping_action]
  simp only [eq_comm (a := r) (b := c)]

/-- Real-space hopping matrix elements of `H̃†` matching Figure 1(d). -/
theorem example2_reflected_adjoint_hopping_action (r c : ℕ) (a b : Fin 3) :
    ⟪siteBasisVec 3 r a,
        (continuousBlockToeplitz (reflectedSymbol example2Symbol)).adjoint
          (siteBasisVec 3 c b)⟫_ℂ =
      if (c = r ∧ a = 1 ∧ (b = 0 ∨ b = 2)) ∨ (r = c + 1 ∧ a = b ∧ (a = 0 ∨ a = 2)) ∨
          (c = r + 1 ∧ a = 1 ∧ b = 1) then 1 else 0 := by
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, example2_reflected_hopping_action]
  split_ifs with h1 h2 h2 <;> simp_all [or_comm] <;> tauto

private lemma example2_star_coord (f : VH3) (r : ℕ) (a : Fin 3) :
    ⟪siteBasisVec 3 r a, (continuousBlockToeplitz example2Symbol).adjoint f⟫_ℂ =
      (if 0 < r ∧ a = 1 then ⟪siteBasisVec 3 (r - 1) 1, f⟫_ℂ else 0) +
        (if a = 1 then ⟪siteBasisVec 3 r 0, f⟫_ℂ + ⟪siteBasisVec 3 r 2, f⟫_ℂ
          else ⟪siteBasisVec 3 (r + 1) a, f⟫_ℂ) := by
  rw [adjoint_continuousBlockToeplitz,
    inner_toeplitz_range_one (finiteRange_star example2_isPerturbed.2.2.2), Fin.sum_univ_three]
  fin_cases a <;> simp [add_comm (G := ℂ), add_left_comm (G := ℂ), add_assoc (G := ℂ)]

private lemma example2_reflected_star_coord (f : VH3) (r : ℕ) (a : Fin 3) :
    ⟪siteBasisVec 3 r a,
        (continuousBlockToeplitz (reflectedSymbol example2Symbol)).adjoint f⟫_ℂ =
      (if 0 < r ∧ a ≠ 1 then ⟪siteBasisVec 3 (r - 1) a, f⟫_ℂ else 0) +
        (if a = 1 then
          ⟪siteBasisVec 3 r 0, f⟫_ℂ + ⟪siteBasisVec 3 r 2, f⟫_ℂ + ⟪siteBasisVec 3 (r + 1) 1, f⟫_ℂ
          else 0) := by
  rw [adjoint_continuousBlockToeplitz,
    inner_toeplitz_range_one (finiteRange_star (finiteRange_reflected example2_isPerturbed.2.2.2)),
    Fin.sum_univ_three]
  fin_cases a <;> simp [add_comm (G := ℂ), add_left_comm (G := ℂ), add_assoc (G := ℂ)]

/-- Semi-infinite right zero-mode space of Example 2 is trivial: `ker(H) = ⊥`. -/
theorem example2_ker_eq_bot :
    LinearMap.ker (continuousBlockToeplitz example2Symbol :
      VecHardySpace (EuclideanSpace ℂ (Fin 3)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 3))) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hf
  have h0 (r : ℕ) (a : Fin 3) :=
    (perturbed_coord example2_isPerturbed f r a).symm.trans (by rw [hf, inner_zero_right])
  have hf1 (r : ℕ) : ⟪siteBasisVec 3 r 1, f⟫_ℂ = 0 := by
    rcases r with _ | s; exacts [by simpa using h0 0 0, by simpa using h0 s 1]
  rw [eq_zero_iff_forall_inner_siteBasisVec_eq_zero]; intro r a; fin_cases a
  · simpa [hf1 (r + 1)] using h0 (r + 1) 0
  · exact hf1 r
  · simpa [hf1 (r + 1)] using h0 (r + 1) 2

/-- Exact semi-infinite left zero-mode space of Example 2: `ker(H†) = span{|0,0⟩ - |0,2⟩}`. -/
theorem example2_ker_adjoint :
    LinearMap.ker ((continuousBlockToeplitz example2Symbol).adjoint :
      VecHardySpace (EuclideanSpace ℂ (Fin 3)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 3))) =
      Submodule.span ℂ {siteBasisVec 3 0 0 - siteBasisVec 3 0 2} := by
  refine span_singleton_eq_ker_of_eq_smul _ _ ?_ ?_
  · rw [eq_zero_iff_forall_inner_siteBasisVec_eq_zero]; intro r a; rw [example2_star_coord]
    fin_cases a <;> (simp only [inner_sub_right]; simp_rw [inner_siteBasisVec_ite]; simp)
  · intro f hf
    have h0 (r : ℕ) (a : Fin 3) :=
      (example2_star_coord f r a).symm.trans (by rw [hf, inner_zero_right])
    have hf0 (s : ℕ) : ⟪siteBasisVec 3 (s + 1) 0, f⟫_ℂ = 0 := by simpa using h0 s 0
    have hf2 (s : ℕ) : ⟪siteBasisVec 3 (s + 1) 2, f⟫_ℂ = 0 := by simpa using h0 s 2
    have hf1 (s : ℕ) : ⟪siteBasisVec 3 s 1, f⟫_ℂ = 0 := by
      simpa [hf0 s, hf2 s] using h0 (s + 1) 1
    have hf2z : ⟪siteBasisVec 3 0 2, f⟫_ℂ = -⟪siteBasisVec 3 0 0, f⟫_ℂ :=
      eq_neg_of_add_eq_zero_right (by simpa using h0 0 1)
    refine ⟨⟪siteBasisVec 3 0 0, f⟫_ℂ, eq_of_inner_siteBasisVec fun r a ↦ ?_⟩
    rw [inner_smul_right, inner_sub_right, inner_siteBasisVec_ite, inner_siteBasisVec_ite]
    rcases r with _ | s <;> fin_cases a <;> simp [hf1, hf0, hf2, hf2z]

/-- Exact semi-infinite zero-mode space of the reflected operator:
`ker(H̃) = span{|0,0⟩, |0,2⟩}`. -/
theorem example2_ker_reflected :
    LinearMap.ker (continuousBlockToeplitz (reflectedSymbol example2Symbol) :
      VecHardySpace (EuclideanSpace ℂ (Fin 3)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 3))) =
      Submodule.span ℂ {siteBasisVec 3 0 0, siteBasisVec 3 0 2} := by
  have hmem (c : Fin 3) (hc : c = 0 ∨ c = 2) :
      continuousBlockToeplitz (reflectedSymbol example2Symbol) (siteBasisVec 3 0 c) = 0 := by
    rw [eq_zero_iff_forall_inner_siteBasisVec_eq_zero]; intro r a
    rw [perturbed_reflected_coord example2_isPerturbed]
    rcases hc with rfl | rfl <;> fin_cases a <;> (simp_rw [inner_siteBasisVec_ite]; simp)
  refine span_pair_eq_ker_of_eq_lincomb _ _ _ (hmem 0 (.inl rfl)) (hmem 2 (.inr rfl))
    fun f hf ↦ ?_
  have h0 (r : ℕ) (a : Fin 3) :=
    (perturbed_reflected_coord example2_isPerturbed f r a).symm.trans (by rw [hf, inner_zero_right])
  have hf1 (s : ℕ) : ⟪siteBasisVec 3 s 1, f⟫_ℂ = 0 := by simpa using h0 (s + 1) 1
  have hf0 (s : ℕ) : ⟪siteBasisVec 3 (s + 1) 0, f⟫_ℂ = 0 := by simpa [hf1 s] using h0 s 0
  have hf2 (s : ℕ) : ⟪siteBasisVec 3 (s + 1) 2, f⟫_ℂ = 0 := by simpa [hf1 s] using h0 s 2
  refine ⟨⟪siteBasisVec 3 0 0, f⟫_ℂ, ⟪siteBasisVec 3 0 2, f⟫_ℂ,
    eq_of_inner_siteBasisVec fun r a ↦ ?_⟩
  rw [inner_add_right, inner_smul_right, inner_smul_right]; simp_rw [inner_siteBasisVec_ite]
  rcases r with _ | s <;> fin_cases a <;> simp [hf1, hf0, hf2]

/-- Exact semi-infinite adjoint kernel of the reflected operator: `ker(H̃†) = span{|0,1⟩}`. -/
theorem example2_ker_reflected_adjoint :
    LinearMap.ker ((continuousBlockToeplitz (reflectedSymbol example2Symbol)).adjoint :
      VecHardySpace (EuclideanSpace ℂ (Fin 3)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 3))) =
      Submodule.span ℂ {siteBasisVec 3 0 1} := by
  refine span_singleton_eq_ker_of_eq_smul _ _ ?_ ?_
  · rw [eq_zero_iff_forall_inner_siteBasisVec_eq_zero]; intro r a
    rw [example2_reflected_star_coord]; fin_cases a <;> (simp_rw [inner_siteBasisVec_ite]; simp)
  · intro f hf
    have h0 (r : ℕ) (a : Fin 3) :=
      (example2_reflected_star_coord f r a).symm.trans (by rw [hf, inner_zero_right])
    have hf0 (s : ℕ) : ⟪siteBasisVec 3 s 0, f⟫_ℂ = 0 := by simpa using h0 (s + 1) 0
    have hf2 (s : ℕ) : ⟪siteBasisVec 3 s 2, f⟫_ℂ = 0 := by simpa using h0 (s + 1) 2
    have hf1 (s : ℕ) : ⟪siteBasisVec 3 (s + 1) 1, f⟫_ℂ = 0 := by
      simpa [hf0 s, hf2 s] using h0 s 1
    refine ⟨⟪siteBasisVec 3 0 1, f⟫_ℂ, eq_of_inner_siteBasisVec fun r a ↦ ?_⟩
    rw [inner_smul_right, inner_siteBasisVec_ite]
    rcases r with _ | s <;> fin_cases a <;> simp [hf0, hf2, hf1]

/-- Exact kernel dimensions `0`, `1`, `2`, `1` for `H`, `H†`, `H̃`, `H̃†` in Example 2. -/
theorem example2_kernel_dimensions :
    Module.finrank ℂ (LinearMap.ker (continuousBlockToeplitz example2Symbol :
      VecHardySpace (EuclideanSpace ℂ (Fin 3)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 3)))) = 0 ∧
    Module.finrank ℂ (LinearMap.ker ((continuousBlockToeplitz example2Symbol).adjoint :
      VecHardySpace (EuclideanSpace ℂ (Fin 3)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 3)))) = 1 ∧
    Module.finrank ℂ (LinearMap.ker (continuousBlockToeplitz (reflectedSymbol example2Symbol) :
      VecHardySpace (EuclideanSpace ℂ (Fin 3)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 3)))) = 2 ∧
    Module.finrank ℂ (LinearMap.ker
      ((continuousBlockToeplitz (reflectedSymbol example2Symbol)).adjoint :
        VecHardySpace (EuclideanSpace ℂ (Fin 3)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin 3)))) = 1 := by
  have h1 : siteBasisVec 3 0 0 - siteBasisVec 3 0 2 ≠ 0 := fun h ↦ by
    have hi := congrArg (⟪siteBasisVec 3 0 0, ·⟫_ℂ) h
    simp only [inner_sub_right, inner_zero_right, inner_siteBasisVec_ite,
      Prod.mk.injEq, Fin.isValue, Fin.reduceEq, and_false, ↓reduceIte] at hi
    norm_num at hi
  have h2 := finrank_ker_span_pair ((orthonormal_siteBasisVec 3).1 (0, 0))
    ((orthonormal_siteBasisVec 3).1 (0, 2)) (by simp_rw [inner_siteBasisVec_ite]; simp)
  exact ⟨by rw [example2_ker_eq_bot, finrank_bot],
    by rw [example2_ker_adjoint, finrank_span_singleton h1],
    by rw [example2_ker_reflected, h2],
    by rw [example2_ker_reflected_adjoint,
      finrank_span_singleton ((orthonormal_siteBasisVec 3).ne_zero (0, 1))]⟩

/-- Index relations `ind(H) = -1 = -ℐ`, `ind(H̃) = 1 = -ℐ̃`, and `splittingNullity = 2` for
Example 2. -/
theorem example2_index_and_splitting :
    (continuousBlockToeplitz example2Symbol).index = -1 ∧
    (continuousBlockToeplitz example2Symbol).index =
      -(circleWindingNumber (detContinuousMap example2Symbol) : ℤ) ∧
    (continuousBlockToeplitz (reflectedSymbol example2Symbol)).index = 1 ∧
    (continuousBlockToeplitz (reflectedSymbol example2Symbol)).index =
      -(circleWindingNumber (detContinuousMap (reflectedSymbol example2Symbol)) : ℤ) ∧
    splittingNullity example2Symbol = 2 := by
  have hind : (continuousBlockToeplitz example2Symbol).index = -1 := by
    rw [index_continuousBlockToeplitz example2Symbol_det_ne_zero, example2Symbol_winding]
  have href_det (t : UnitAddCircle) : (reflectedSymbol example2Symbol t).det ≠ 0 :=
    example2Symbol_det_ne_zero (-t)
  have hkd := example2_kernel_dimensions
  refine ⟨hind, by rw [hind, example2Symbol_winding], ?_,
    by rw [index_continuousBlockToeplitz href_det], by rw [splittingNullity_def, hkd.1, hkd.2.2.1]⟩
  rw [index_continuousBlockToeplitz href_det, example2Symbol_reflected_winding]; norm_num

end Example2SemiInfiniteKernels

section Example2FiniteChain

/-- Exact finite-chain kernel of Example 2 for every chain length `m`:
`ker(H_m) = span{|m,0⟩, |m,2⟩}`. -/
theorem example2_finite_ker (m : ℕ) :
    LinearMap.ker (blockFiniteSection example2Symbol m :
      EuclideanSpace ℂ (Fin (m + 1) × Fin 3) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin (m + 1) × Fin 3)) =
      Submodule.span ℂ
        {PiLp.single 2 (⟨m, Nat.lt_succ_self m⟩, (0 : Fin 3)) (1 : ℂ),
          PiLp.single 2 (⟨m, Nat.lt_succ_self m⟩, (2 : Fin 3)) (1 : ℂ)} := by
  let e0 : ES3 m := PiLp.single 2 (⟨m, Nat.lt_succ_self m⟩, (0 : Fin 3)) (1 : ℂ)
  let e2 : ES3 m := PiLp.single 2 (⟨m, Nat.lt_succ_self m⟩, (2 : Fin 3)) (1 : ℂ)
  have he (b : Fin 3) (hb : b = 0 ∨ b = 2) :
      blockFiniteSection example2Symbol m
        (PiLp.single 2 (⟨m, Nat.lt_succ_self m⟩, b) (1 : ℂ)) = 0 := by
    ext ⟨r, a⟩; rw [perturbed_finite_coord example2_isPerturbed]
    rcases Nat.eq_zero_or_pos (r : ℕ) with hr0 | hrpos
    · rcases hb with rfl | rfl <;> fin_cases a <;> simp [hr0]
    · have hne : (⟨(r : ℕ) - 1, by omega⟩ : Fin (m + 1)) ≠ ⟨m, Nat.lt_succ_self m⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; have := r.isLt; omega
      rcases hb with rfl | rfl <;> fin_cases a <;> simp [hrpos, hne]
  refine span_pair_eq_ker_of_eq_lincomb _ e0 e2 (he 0 (.inl rfl)) (he 2 (.inr rfl)) fun x hx ↦ ?_
  have hxc (r : Fin (m + 1)) (a : Fin 3) :=
    (perturbed_finite_coord example2_isPerturbed x r a).symm.trans (by rw [hx, PiLp.zero_apply])
  have hx1 (r : Fin (m + 1)) : x (r, 1) = 0 := by
    rcases Nat.eq_zero_or_pos (r : ℕ) with hr0 | hrpos
    · obtain rfl : r = 0 := Fin.ext hr0; simpa using hxc 0 0
    · let rp : Fin (m + 1) := ⟨(r : ℕ) - 1, by omega⟩
      have hlt : (rp : ℕ) < m := by dsimp [rp]; have := r.isLt; omega
      have hsucc : (⟨(rp : ℕ) + 1, by omega⟩ : Fin (m + 1)) = r := Fin.ext (by simp [rp]; omega)
      simpa [hlt, hsucc] using hxc rp 1
  have hx02 (r : Fin (m + 1)) (hr : (r : ℕ) < m) (b : Fin 3) (hb : b = 0 ∨ b = 2) :
      x (r, b) = 0 := by
    let rs : Fin (m + 1) := ⟨(r : ℕ) + 1, by omega⟩
    have hpred : (⟨(rs : ℕ) - 1, by omega⟩ : Fin (m + 1)) = r := Fin.ext (by simp [rs])
    have hrs : 0 < (rs : ℕ) := by dsimp [rs]; omega
    rcases hb with rfl | rfl
    · simpa [hrs, hpred, hx1 rs] using hxc rs 0
    · simpa [hrs, hpred, hx1 rs] using hxc rs 2
  refine ⟨x (⟨m, Nat.lt_succ_self m⟩, 0), x (⟨m, Nat.lt_succ_self m⟩, 2), ?_⟩
  ext ⟨r, a⟩; rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  rcases Nat.lt_or_ge (r : ℕ) m with hr | hr
  · have hne (b : Fin 3) : (r, b) ≠ (⟨m, Nat.lt_succ_self m⟩, b) := fun h ↦ by
      have := congrArg (fun q ↦ (q.1 : ℕ)) h; dsimp at this; omega
    fin_cases a <;> simp [e0, e2, hne 0, hne 2, hx1 r, hx02 r hr]
  · obtain rfl : r = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; have := r.isLt; omega)
    fin_cases a <;> simp [e0, e2, hx1 ⟨m, Nat.lt_succ_self m⟩]

/-- Dimension of the finite-chain kernel in Example 2 equals `2` for every chain length `m`. -/
theorem example2_finite_ker_finrank (m : ℕ) :
    Module.finrank ℂ (LinearMap.ker (blockFiniteSection example2Symbol m :
      EuclideanSpace ℂ (Fin (m + 1) × Fin 3) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin (m + 1) × Fin 3))) = 2 := by
  rw [example2_finite_ker]
  refine finrank_ker_span_pair (by simp [PiLp.norm_single]) (by simp [PiLp.norm_single]) ?_
  rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun q _ ↦ ?_
  by_cases h1 : q = (⟨m, Nat.lt_succ_self m⟩, (0 : Fin 3))
  · subst h1; simp
  · simp [PiLp.single_apply, h1]

/-- Every finite-chain zero mode of Example 2 is strictly localized at the right boundary
site `r = m` (on orbitals `0` and `2`). -/
theorem example2_finite_ker_localized (m : ℕ)
    {v : EuclideanSpace ℂ (Fin (m + 1) × Fin 3)}
    (hv : v ∈ LinearMap.ker (blockFiniteSection example2Symbol m :
      EuclideanSpace ℂ (Fin (m + 1) × Fin 3) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin (m + 1) × Fin 3))) :
    (∀ (r : Fin (m + 1)) (a : Fin 3), (r : ℕ) < m → v (r, a) = 0) ∧
      v (⟨m, Nat.lt_succ_self m⟩, 1) = 0 := by
  rw [example2_finite_ker, Submodule.mem_span_pair] at hv; obtain ⟨α, β, rfl⟩ := hv
  refine ⟨fun r a hr ↦ ?_, by simp⟩
  have hne (c : Fin 3) : (r, a) ≠ (⟨m, Nat.lt_succ_self m⟩, c) := fun h ↦ by
    have := congrArg (fun q ↦ (q.1 : ℕ)) h; dsimp at this; omega
  simp [hne 0, hne 2]

end Example2FiniteChain

section PerturbationShared

private lemma perturbed_semInf_bands01_eq_zero
    {A : C(UnitAddCircle, Matrix (Fin 3) (Fin 3) ℂ)} {ε : ℝ} {h0_22 h1_22 : ℂ}
    (hε1 : ε < 1) (hA : IsPerturbedExample2 A (ε : ℂ) h0_22 h1_22)
    {f : VH3} (hf : continuousBlockToeplitz A f = 0) :
    ∀ r : ℕ, ⟪siteBasisVec 3 r 0, f⟫_ℂ = 0 ∧ ⟪siteBasisVec 3 r 1, f⟫_ℂ = 0 := by
  have hi (r : ℕ) (a : Fin 3) :=
    (perturbed_coord hA f r a).symm.trans (by rw [hf, inner_zero_right])
  have hf01 : ⟪siteBasisVec 3 0 1, f⟫_ℂ = 0 := by simpa using hi 0 0
  have h_r1 (r : ℕ) :
      (ε : ℂ) * ⟪siteBasisVec 3 r 0, f⟫_ℂ + ⟪siteBasisVec 3 (r + 1) 1, f⟫_ℂ = 0 := by
    simpa using hi r 1
  have h_s0 (r : ℕ) : ⟪siteBasisVec 3 r 0, f⟫_ℂ + ⟪siteBasisVec 3 (r + 1) 1, f⟫_ℂ = 0 := by
    simpa using hi (r + 1) 0
  have hf0 (r : ℕ) : ⟪siteBasisVec 3 r 0, f⟫_ℂ = 0 :=
    (mul_eq_zero.mp (show (1 - (ε : ℂ)) * ⟪siteBasisVec 3 r 0, f⟫_ℂ = 0 by
      linear_combination h_s0 r - h_r1 r)).resolve_left (one_sub_ofReal_ne_zero hε1)
  intro r; refine ⟨hf0 r, ?_⟩
  rcases r with _ | r; exacts [hf01, by simpa [hf0 r] using h_s0 r]

private lemma eq_zero_of_step_rec {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {g : ℕ → ℂ} (htend : Tendsto (fun n ↦ ‖g n‖) atTop (𝓝 0)) {step : ℕ} (hstep : 0 < step)
    (hrec : ∀ n : ℕ, g n = -(ε : ℂ) * g (n + step)) (r : ℕ) : g r = 0 := by
  have hpow (k : ℕ) : g r = (((-ε : ℝ) ^ k : ℝ) : ℂ) * g (r + step * k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih, hrec (r + step * k), show r + step * (k + 1) = r + step * k + step by ring]
      push_cast; ring
  have hle (k : ℕ) : ‖g r‖ ≤ ‖g (r + step * k)‖ := by
    rw [hpow k, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_neg, abs_of_pos hε0]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hε0.le hε1.le)
  exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds
    (squeeze_zero (fun _ ↦ norm_nonneg _) hle (htend.comp (tendsto_atTop_mono
      (fun k ↦ le_trans (Nat.le_mul_of_pos_left k hstep) (Nat.le_add_left _ r)) tendsto_id))))

private lemma perturbed_ker_eq_bot_cases
    {A : C(UnitAddCircle, Matrix (Fin 3) (Fin 3) ℂ)} {ε : ℝ} {h0_22 h1_22 : ℂ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hA : IsPerturbedExample2 A (ε : ℂ) h0_22 h1_22)
    (hcase : (h0_22 = 0 ∧ h1_22 = (ε : ℂ)) ∨ (h0_22 = (ε : ℂ) ∧ h1_22 = 0)) :
    LinearMap.ker (continuousBlockToeplitz A : VH3 →ₗ[ℂ] VH3) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hf
  have h01 := perturbed_semInf_bands01_eq_zero hε1 hA hf
  have hstep (n : ℕ) : ⟪siteBasisVec 3 n 2, f⟫_ℂ + h0_22 * ⟪siteBasisVec 3 (n + 1) 2, f⟫_ℂ +
      h1_22 * ⟪siteBasisVec 3 (n + 2) 2, f⟫_ℂ = 0 := by
    simpa [(h01 (n + 1)).2] using
      (perturbed_coord hA f (n + 1) 2).symm.trans (by rw [hf, inner_zero_right])
  have hf2 : ∀ r, ⟪siteBasisVec 3 r 2, f⟫_ℂ = 0 := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact eq_zero_of_step_rec hε0 hε1 (hardyCoeff_tendsto_zero f 2) (by omega : 0 < 2)
        fun n ↦ by have h := hstep n; simp only [zero_mul, add_zero] at h; linear_combination h
    · exact eq_zero_of_step_rec hε0 hε1 (hardyCoeff_tendsto_zero f 2) (by omega : 0 < 1)
        fun n ↦ by have h := hstep n; simp only [zero_mul, add_zero] at h; linear_combination h
  rw [eq_zero_iff_forall_inner_siteBasisVec_eq_zero]; intro r a
  fin_cases a <;> simp [(h01 r).1, (h01 r).2, hf2 r]

private lemma perturbed_reflected_ker_of_seq
    {A : C(UnitAddCircle, Matrix (Fin 3) (Fin 3) ℂ)} {ε : ℝ} {h0_22 h1_22 : ℂ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hA : IsPerturbedExample2 A (ε : ℂ) h0_22 h1_22)
    (mode : VH3) (c : ℕ → ℂ)
    (hmode : ∀ r a, ⟪siteBasisVec 3 r a, mode⟫_ℂ = if a = 2 then c r else 0)
    (hc0 : h0_22 * c 0 + c 1 = 0)
    (hcs : ∀ s : ℕ, h1_22 * c s + h0_22 * c (s + 1) + c (s + 2) = 0)
    (huniq : ∀ f : VH3,
      h0_22 * ⟪siteBasisVec 3 0 2, f⟫_ℂ + ⟪siteBasisVec 3 1 2, f⟫_ℂ = 0 →
      (∀ s, h1_22 * ⟪siteBasisVec 3 s 2, f⟫_ℂ + h0_22 * ⟪siteBasisVec 3 (s + 1) 2, f⟫_ℂ +
        ⟪siteBasisVec 3 (s + 2) 2, f⟫_ℂ = 0) →
      ∀ r : ℕ, ⟪siteBasisVec 3 r 2, f⟫_ℂ = ⟪siteBasisVec 3 0 2, f⟫_ℂ * c r) :
    LinearMap.ker (continuousBlockToeplitz (reflectedSymbol A) : VH3 →ₗ[ℂ] VH3) =
      Submodule.span ℂ {mode} := by
  refine span_singleton_eq_ker_of_eq_smul _ mode ?_ ?_
  · rw [eq_zero_iff_forall_inner_siteBasisVec_eq_zero]; intro r a; rw [perturbed_reflected_coord hA]
    fin_cases a
    · simp [hmode]
    · simp [hmode]
    · rcases r with _ | s <;> simp [hmode, hc0, hcs]
  · intro f hf
    have hi (r : ℕ) (a : Fin 3) :=
      (perturbed_reflected_coord hA f r a).symm.trans (by rw [hf, inner_zero_right])
    have hf00 : ⟪siteBasisVec 3 0 0, f⟫_ℂ = 0 := by simpa [hε0.ne'] using hi 0 1
    have h_r0 (r : ℕ) : ⟪siteBasisVec 3 r 1, f⟫_ℂ + ⟪siteBasisVec 3 (r + 1) 0, f⟫_ℂ = 0 := by
      simpa using hi r 0
    have h_s1 (r : ℕ) :
        ⟪siteBasisVec 3 r 1, f⟫_ℂ + (ε : ℂ) * ⟪siteBasisVec 3 (r + 1) 0, f⟫_ℂ = 0 := by
      simpa using hi (r + 1) 1
    have hf0_succ (r : ℕ) : ⟪siteBasisVec 3 (r + 1) 0, f⟫_ℂ = 0 :=
      (mul_eq_zero.mp (show (1 - (ε : ℂ)) * ⟪siteBasisVec 3 (r + 1) 0, f⟫_ℂ = 0 by
        linear_combination h_r0 r - h_s1 r)).resolve_left (one_sub_ofReal_ne_zero hε1)
    have hf0 (r : ℕ) : ⟪siteBasisVec 3 r 0, f⟫_ℂ = 0 := by
      rcases r with _ | r; exacts [hf00, hf0_succ r]
    have hf1 (r : ℕ) : ⟪siteBasisVec 3 r 1, f⟫_ℂ = 0 := by simpa [hf0_succ r] using h_r0 r
    have h2 := huniq f (by simpa [hf1 0] using hi 0 2)
      (fun s ↦ by simpa [hf1 (s + 1)] using hi (s + 1) 2)
    refine ⟨⟪siteBasisVec 3 0 2, f⟫_ℂ, eq_of_inner_siteBasisVec fun r a ↦ ?_⟩
    rw [inner_smul_right, hmode]; fin_cases a <;> simp [hf0 r, hf1 r, h2 r]

private lemma finrank_ker_of_span_site2 {A : C(UnitAddCircle, Matrix (Fin 3) (Fin 3) ℂ)}
    (v : VH3) (hker : LinearMap.ker (continuousBlockToeplitz A : VH3 →ₗ[ℂ] VH3) =
      Submodule.span ℂ {v}) (hv0 : ⟪siteBasisVec 3 0 2, v⟫_ℂ = 1) :
    Module.finrank ℂ (LinearMap.ker (continuousBlockToeplitz A : VH3 →ₗ[ℂ] VH3)) = 1 := by
  rw [hker, finrank_span_singleton fun h ↦ by
    have hi := congrArg (⟪siteBasisVec 3 0 2, ·⟫_ℂ) h; simp [hv0] at hi]

private lemma perturbed_finite_bands01_eq_zero
    {A : C(UnitAddCircle, Matrix (Fin 3) (Fin 3) ℂ)} {ε : ℝ} {h0_22 h1_22 : ℂ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hA : IsPerturbedExample2 A (ε : ℂ) h0_22 h1_22)
    {m : ℕ} {x : ES3 m} (hx : blockFiniteSection A m x = 0) :
    ∀ r : Fin (m + 1), x (r, 0) = 0 ∧ x (r, 1) = 0 := by
  have hi (r : Fin (m + 1)) (a : Fin 3) :=
    (perturbed_finite_coord hA x r a).symm.trans (by rw [hx, PiLp.zero_apply])
  have hx01 : x (0, 1) = 0 := by simpa using hi 0 0
  have hstep (r : Fin (m + 1)) (hr : (r : ℕ) < m) :
      x (r, 0) = 0 ∧ x (⟨(r : ℕ) + 1, by omega⟩, 1) = 0 := by
    let rs : Fin (m + 1) := ⟨(r : ℕ) + 1, by omega⟩
    have hr1 : (ε : ℂ) * x (r, 0) + x (rs, 1) = 0 := by simpa [rs, hr] using hi r 1
    have hpred : (⟨(rs : ℕ) - 1, by omega⟩ : Fin (m + 1)) = r := Fin.ext (by simp [rs])
    have hrs0 : x (r, 0) + x (rs, 1) = 0 := by
      simpa [show 0 < (rs : ℕ) by dsimp [rs]; omega, hpred] using hi rs 0
    have hx0 : x (r, 0) = 0 :=
      (mul_eq_zero.mp (show (1 - (ε : ℂ)) * x (r, 0) = 0 by
        linear_combination hrs0 - hr1)).resolve_left (one_sub_ofReal_ne_zero hε1)
    exact ⟨hx0, by simpa [hx0] using hrs0⟩
  have hxm0 : x (⟨m, Nat.lt_succ_self m⟩, 0) = 0 := by
    simpa [hε0.ne'] using hi ⟨m, Nat.lt_succ_self m⟩ 1
  intro r; refine ⟨?_, ?_⟩
  · by_cases hr : (r : ℕ) < m
    · exact (hstep r hr).1
    · rw [show r = ⟨m, Nat.lt_succ_self m⟩ from Fin.ext (by dsimp; have := r.isLt; omega)]
      exact hxm0
  · rcases Nat.eq_zero_or_pos (r : ℕ) with hr0 | hrpos
    · rw [show r = 0 from Fin.ext hr0]; exact hx01
    · let rp : Fin (m + 1) := ⟨(r : ℕ) - 1, by omega⟩
      have hlt : (rp : ℕ) < m := by dsimp [rp]; have := r.isLt; omega
      have hsucc : (⟨(rp : ℕ) + 1, by omega⟩ : Fin (m + 1)) = r := Fin.ext (by simp [rp]; omega)
      simpa [hsucc] using (hstep rp hlt).2

private lemma perturbed_det_and_winding (A : C(UnitAddCircle, Matrix (Fin 3) (Fin 3) ℂ))
    {ε : ℝ} (hε1 : ε < 1) (b : C(UnitAddCircle, ℂ)) (hb : ∀ t, ‖b t‖ ≤ ε)
    (hdet : ∀ t, (A t).det = (1 - (ε : ℂ)) * (fourier (T := 1) 1 t + b t)) :
    (∀ t, (A t).det ≠ 0) ∧ circleWindingNumber (detContinuousMap A) = 1 := by
  have h1mne := one_sub_ofReal_ne_zero hε1
  let a : C(UnitAddCircle, ℂ) :=
    ContinuousMap.const UnitAddCircle (1 - (ε : ℂ)) * fourier (T := 1) 1
  have hcw := circleWindingNumber_eq_of_norm_sub_lt (a := a) (b := detContinuousMap A) fun t ↦ by
    have hsub : detContinuousMap A t - a t = (1 - (ε : ℂ)) * b t := by
      simp only [detContinuousMap_apply, hdet t, ContinuousMap.mul_apply, ContinuousMap.const_apply,
        a]; ring
    have hna : ‖a t‖ = ‖(1 - (ε : ℂ))‖ := by simp [a]
    rw [hsub, hna, norm_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hb t) (norm_nonneg _))
      (mul_lt_of_lt_one_right (norm_pos_iff.mpr h1mne) hε1)
  refine ⟨fun t ↦ hcw.1 t, hcw.2.trans ?_⟩
  rw [circleWindingNumber_mul (fun _ ↦ h1mne) (fourier_apply_ne_zero 1),
    circleWindingNumber_const h1mne, circleWindingNumber_fourier, zero_add]

private lemma perturbed_hiddenZeroMode_of_leak {m : ℕ → ℕ}
    (A : C(UnitAddCircle, Matrix (Fin 3) (Fin 3) ℂ)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (w : ∀ k, ES3 (m k))
    (p1 : ∀ k, Fin (m k + 1) × Fin 3) (hp1_ne : ∀ k, 1 ≤ k → p1 k ≠ (0, 2))
    (hw1 : ∀ k, w k (p1 k) = 1)
    (himg : ∀ k, blockFiniteSection A (m k) (w k) =
      ((ε : ℂ) * (((-ε : ℝ) ^ k : ℝ) : ℂ)) •
        PiLp.single 2 ((0 : Fin (m k + 1)), (2 : Fin 3)) (1 : ℂ)) :
    IsHiddenZeroModeSeq (fun k ↦ blockFiniteSection A (m k)) (fun k ↦ ‖w k‖⁻¹ • w k) := by
  let H (k) := blockFiniteSection A (m k)
  have hsm (k) : H k (‖w k‖⁻¹ • w k) = ‖w k‖⁻¹ • H k (w k) := ((H k).restrictScalars ℝ).map_smul _ _
  have hnorm (k) : (1 : ℝ) ≤ ‖w k‖ := by simpa [hw1 k] using norm_le_of_entry (w k) (p1 k)
  have hleak : Tendsto (fun k ↦ ‖H k (w k)‖) atTop (𝓝 0) := by
    have hn (k) : ‖H k (w k)‖ = ε * ε ^ k := by
      rw [show H k = blockFiniteSection A (m k) from rfl, himg k, norm_smul, PiLp.norm_single,
        norm_one, mul_one, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hε0, abs_pow, abs_neg, abs_of_pos hε0]
    simp_rw [hn]; simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hε0.le hε1).const_mul ε
  rw [isHiddenZeroModeSeq_iff]; refine ⟨eventually_atTop.mpr ⟨1, fun k hk E₀ heig ↦ ?_⟩, ?_, ?_⟩
  · have hwne : ‖w k‖ ≠ 0 := (lt_of_lt_of_le zero_lt_one (hnorm k)).ne'
    rw [hsm, smul_comm] at heig
    have hsc : H k (w k) = E₀ • w k := by
      simpa [smul_smul, mul_inv_cancel₀ hwne] using congrArg (fun z ↦ ‖w k‖ • z) heig
    have hc1 := congrArg (fun z : ES3 (m k) ↦ z (p1 k)) hsc
    have hHp1 : H k (w k) (p1 k) = 0 := by
      rw [show H k = blockFiniteSection A (m k) from rfl, himg k, PiLp.smul_apply,
        PiLp.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (hp1_ne k hk)), smul_zero]
    rw [hHp1, PiLp.smul_apply, smul_eq_mul, hw1 k, mul_one] at hc1
    have hHp0 : H k (w k) (0, 2) ≠ 0 := by
      rw [show H k = blockFiniteSection A (m k) from rfl, himg k, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hε0.ne')
        (Complex.ofReal_ne_zero.mpr (pow_ne_zero k (neg_ne_zero.mpr hε0.ne')))
    have hc0 := congrArg (fun z : ES3 (m k) ↦ z (0, 2)) hsc
    rw [← hc1, zero_smul, PiLp.zero_apply] at hc0; exact hHp0 hc0
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ Eq.symm ?_)
    dsimp only; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (lt_of_lt_of_le zero_lt_one (hnorm k)).ne']
  · refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun k ↦ ?_) hleak
    rw [hsm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (hnorm k))

end PerturbationShared

section Example2PerturbedModelA

/-- Model A opposite-hopping perturbation of Example 2 (`(1,0) += ε` on `h_0` and
`(2,2) += ε e^{-ik}` on `h_1`). -/
def example2PerturbedSymbol (ε : ℝ) : C(UnitAddCircle, Matrix (Fin 3) (Fin 3) ℂ) :=
  ofMatrixContinuousMap <| Matrix.of fun i j : Fin 3 ↦
    if i = 0 ∧ j = 0 then fourier (T := 1) 1 else if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 0 then ContinuousMap.const UnitAddCircle (ε : ℂ)
    else if i = 1 ∧ j = 1 then fourier (T := 1) (-1) else if i = 2 ∧ j = 1 then 1
    else if i = 2 ∧ j = 2 then fourier (T := 1) 1 + (ε : ℂ) • fourier (T := 1) (-1) else 0

theorem example2PerturbedSymbol_def (ε : ℝ) :
    example2PerturbedSymbol ε = ofMatrixContinuousMap (Matrix.of fun i j : Fin 3 ↦
      if i = 0 ∧ j = 0 then fourier (T := 1) 1 else if i = 0 ∧ j = 1 then 1
      else if i = 1 ∧ j = 0 then ContinuousMap.const UnitAddCircle (ε : ℂ)
      else if i = 1 ∧ j = 1 then fourier (T := 1) (-1) else if i = 2 ∧ j = 1 then 1
      else if i = 2 ∧ j = 2 then fourier (T := 1) 1 + (ε : ℂ) • fourier (T := 1) (-1)
      else 0) := by simp only [example2PerturbedSymbol]

@[simp] theorem example2PerturbedSymbol_apply (ε : ℝ) (t : UnitAddCircle) (i j : Fin 3) :
    example2PerturbedSymbol ε t i j =
      if i = 0 ∧ j = 0 then fourier (T := 1) 1 t else if i = 0 ∧ j = 1 then 1
      else if i = 1 ∧ j = 0 then (ε : ℂ)
      else if i = 1 ∧ j = 1 then fourier (T := 1) (-1) t else if i = 2 ∧ j = 1 then 1
      else if i = 2 ∧ j = 2 then fourier (T := 1) 1 t + (ε : ℂ) * fourier (T := 1) (-1) t
      else 0 := by
  simp only [example2PerturbedSymbol, ofMatrixContinuousMap_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- Exact Fourier coefficients of `example2PerturbedSymbol ε`. -/
theorem blochFourierCoeff_example2PerturbedSymbol (ε : ℝ) (j : ℤ) :
    blochFourierCoeff (example2PerturbedSymbol ε) j =
      if j = 0 then Matrix.of (fun i b : Fin 3 ↦
        if (i = 0 ∨ i = 2) ∧ b = 1 then 1 else if i = 1 ∧ b = 0 then (ε : ℂ) else 0)
      else if j = -1 then example2HNeg1
      else if j = 1 then Matrix.of (fun i b : Fin 3 ↦
        if i = 1 ∧ b = 1 then 1 else if i = 2 ∧ b = 2 then (ε : ℂ) else 0) else 0 :=
  blochFourierCoeff_eq_tridiag _ _ _ _
    (fun t a b ↦ by fin_cases a <;> fin_cases b <;> simp) j

private lemma example2Perturbed_isPerturbed (ε : ℝ) :
    IsPerturbedExample2 (example2PerturbedSymbol ε) (ε : ℂ) 0 (ε : ℂ) :=
  ⟨by ext i b; fin_cases i <;> fin_cases b <;> simp [blochFourierCoeff_example2PerturbedSymbol],
   by simp [blochFourierCoeff_example2PerturbedSymbol],
   by simp [blochFourierCoeff_example2PerturbedSymbol],
   fun j hj ↦ by simp [blochFourierCoeff_example2PerturbedSymbol, show j ≠ 0 by omega,
     show j ≠ -1 by omega, show j ≠ 1 by omega]⟩

/-- Determinant of Model A: `det(h_ε(k)) = (1 - ε)(e^{ik} + ε e^{-ik})`. -/
theorem example2PerturbedSymbol_det (ε : ℝ) (t : UnitAddCircle) :
    (example2PerturbedSymbol ε t).det =
      (1 - (ε : ℂ)) * (fourier (T := 1) 1 t + (ε : ℂ) * fourier (T := 1) (-1) t) :=
  det_example2_shape (example2PerturbedSymbol ε t) t (ε : ℂ) _
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

/-- Point-gap and winding number `ℐ = 1` for Model A when `0 < ε < 1`. -/
theorem example2PerturbedSymbol_det_ne_zero_and_winding {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∀ t : UnitAddCircle, (example2PerturbedSymbol ε t).det ≠ 0) ∧
      circleWindingNumber (detContinuousMap (example2PerturbedSymbol ε)) = 1 :=
  perturbed_det_and_winding (example2PerturbedSymbol ε) hε1 ((ε : ℂ) • fourier (T := 1) (-1))
    (fun t ↦ by simp [abs_of_pos hε0]) (example2PerturbedSymbol_det ε)

/-- Semi-infinite right kernel vanishes for Model A: `ker(H_ε) = ⊥` (`0 < ε < 1`). -/
theorem example2Perturbed_ker_eq_bot {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    LinearMap.ker (continuousBlockToeplitz (example2PerturbedSymbol ε) :
      VecHardySpace (EuclideanSpace ℂ (Fin 3)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 3))) = ⊥ :=
  perturbed_ker_eq_bot_cases hε0 hε1 (example2Perturbed_isPerturbed ε) (.inl ⟨rfl, rfl⟩)

/-- Summability of `example2PerturbedReflectedMode` site amplitudes. -/
theorem example2PerturbedReflectedMode_summable {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (a : Fin 3) :
    Summable fun r : ℕ ↦
      ‖if a = 2 ∧ r % 2 = 0 then (((-ε : ℝ) ^ (r / 2) : ℝ) : ℂ) else 0‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun r ↦ ?_)
    (summable_geometric_of_lt_one hε0.le hε1)
  by_cases ha : a = 2 ∧ r % 2 = 0
  · simp only [ha, and_self, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_neg,
      abs_of_pos hε0, ← pow_mul, show r / 2 * 2 = r by omega, le_refl]
  · simp [ha, pow_nonneg hε0.le r]

/-- Explicit semi-infinite zero mode of the reflected operator `H̃_ε` in Model A. -/
def example2PerturbedReflectedMode {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    VecHardySpace (EuclideanSpace ℂ (Fin 3)) :=
  vecHardyOfSeq
    (fun r a ↦ if a = 2 ∧ r % 2 = 0 then (((-ε : ℝ) ^ (r / 2) : ℝ) : ℂ) else 0)
    (example2PerturbedReflectedMode_summable hε0 hε1)

theorem example2PerturbedReflectedMode_def {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    example2PerturbedReflectedMode hε0 hε1 = vecHardyOfSeq
      (fun r a ↦ if a = 2 ∧ r % 2 = 0 then (((-ε : ℝ) ^ (r / 2) : ℝ) : ℂ) else 0)
      (example2PerturbedReflectedMode_summable hε0 hε1) := by
  simp only [example2PerturbedReflectedMode]

/-- Exact reflected semi-infinite kernel of Model A: `ker(H̃_ε) = span{mode}`. -/
theorem example2Perturbed_ker_reflected {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    LinearMap.ker (continuousBlockToeplitz (reflectedSymbol (example2PerturbedSymbol ε)) :
      VecHardySpace (EuclideanSpace ℂ (Fin 3)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 3))) =
      Submodule.span ℂ {example2PerturbedReflectedMode hε0 hε1} := by
  let c : ℕ → ℂ := fun r ↦ if r % 2 = 0 then (((-ε : ℝ) ^ (r / 2) : ℝ) : ℂ) else 0
  refine perturbed_reflected_ker_of_seq hε0 hε1 (example2Perturbed_isPerturbed ε)
    (example2PerturbedReflectedMode hε0 hε1) c
    (fun r a ↦ by
      rw [example2PerturbedReflectedMode_def, inner_siteBasisVec_vecHardyOfSeq]
      by_cases ha : a = 2 <;> simp [c, ha])
    (by simp [c])
    (fun s ↦ by
      by_cases hs : s % 2 = 0
      · simp only [c, hs, ↓reduceIte, show (s + 2) % 2 = 0 by omega,
          show ¬(s + 1) % 2 = 0 by omega, zero_mul, add_zero, show (s + 2) / 2 = s / 2 + 1 by omega]
        push_cast; rw [pow_succ]; ring
      · simp [c, hs])
    (fun f hf1 hstep r ↦ ?_)
  have hrec (k : ℕ) : ⟪siteBasisVec 3 (2 * k + 1) 2, f⟫_ℂ = 0 ∧ ⟪siteBasisVec 3 (2 * k) 2, f⟫_ℂ =
      (((-ε : ℝ) ^ k : ℝ) : ℂ) * ⟪siteBasisVec 3 0 2, f⟫_ℂ := by
    have hs : ∀ s, ⟪siteBasisVec 3 (s + 2) 2, f⟫_ℂ = -(ε : ℂ) * ⟪siteBasisVec 3 s 2, f⟫_ℂ :=
      fun s ↦ by have h := hstep s; rw [zero_mul, add_zero] at h; linear_combination h
    induction k with
    | zero => exact ⟨by simpa using hf1, by simp⟩
    | succ k ih =>
      refine ⟨by rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, hs, ih.1, mul_zero], ?_⟩
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, hs, ih.2]; push_cast; rw [pow_succ]; ring
  rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by ring, (hrec k).2]
    simp only [c, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < 2)]; ring
  · simp [c, (hrec k).1]

/-- Reflected semi-infinite kernel dimension equals `1` under Model A (`0 < ε < 1`). -/
theorem example2Perturbed_ker_reflected_finrank {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Module.finrank ℂ (LinearMap.ker
      (continuousBlockToeplitz (reflectedSymbol (example2PerturbedSymbol ε)) :
        VecHardySpace (EuclideanSpace ℂ (Fin 3)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin 3)))) = 1 :=
  finrank_ker_of_span_site2 _ (example2Perturbed_ker_reflected hε0 hε1)
    (by rw [example2PerturbedReflectedMode_def, inner_siteBasisVec_vecHardyOfSeq]; simp)

/-- Splitting nullity drops from `2` to `1` under Model A perturbation (`0 < ε < 1`). -/
theorem example2Perturbed_splittingNullity {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    splittingNullity (example2PerturbedSymbol ε) = 1 := by
  rw [splittingNullity_def, example2Perturbed_ker_eq_bot hε0 hε1, finrank_bot,
    example2Perturbed_ker_reflected_finrank hε0 hε1]

/-- On even-length chains (`m = 2 * k + 1`, i.e., `2k + 2` sites), Model A eliminates all exact
finite zero modes: `ker(H_{ε, 2k+1}) = ⊥`. -/
theorem example2Perturbed_finite_odd_ker_eq_bot {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) :
    LinearMap.ker (blockFiniteSection (example2PerturbedSymbol ε) (2 * k + 1) :
      EuclideanSpace ℂ (Fin (2 * k + 2) × Fin 3) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin (2 * k + 2) × Fin 3)) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
  have hA := example2Perturbed_isPerturbed ε
  have h01 := perturbed_finite_bands01_eq_zero hε0 hε1 hA hx
  have hi (r : Fin (2 * k + 2)) :=
    (perturbed_finite_coord hA x r 2).symm.trans (by rw [hx, PiLp.zero_apply])
  have hstep {r : Fin (2 * k + 2)} (h0r : 0 < (r : ℕ)) (hrm : (r : ℕ) < 2 * k + 1) :
      x (⟨(r : ℕ) - 1, by omega⟩, 2) + (ε : ℂ) * x (⟨(r : ℕ) + 1, by omega⟩, 2) = 0 := by
    simpa [h0r, hrm, (h01 r).2] using hi r
  have hodd (s : ℕ) (hs : 2 * s + 1 < 2 * k + 2) : x (⟨2 * s + 1, hs⟩, 2) = 0 := by
    induction s with
    | zero => simpa [(h01 0).2, hε0.ne'] using hi 0
    | succ s ih =>
      have hs' := hstep (r := ⟨2 * s + 2, by omega⟩) (by dsimp; omega) (by dsimp; omega)
      simp only [show 2 * s + 2 - 1 = 2 * s + 1 by omega,
        show 2 * s + 2 + 1 = 2 * (s + 1) + 1 by omega, ih (by omega), zero_add] at hs'
      exact (mul_eq_zero.mp hs').resolve_left (Complex.ofReal_ne_zero.mpr hε0.ne')
  have heven (d : ℕ) (hd : d ≤ k) : x (⟨2 * (k - d), by omega⟩, 2) = 0 := by
    induction d with
    | zero => simpa [(h01 ⟨2 * k + 1, by omega⟩).2] using hi ⟨2 * k + 1, by omega⟩
    | succ d ih =>
      have hs' := hstep (r := ⟨2 * (k - (d + 1)) + 1, by omega⟩) (by dsimp; omega) (by dsimp; omega)
      simpa [show 2 * (k - (d + 1)) + 1 - 1 = 2 * (k - (d + 1)) by omega,
        show 2 * (k - (d + 1)) + 1 + 1 = 2 * (k - d) by omega, ih (by omega)] using hs'
  ext ⟨r, a⟩; fin_cases a <;> dsimp
  · exact (h01 r).1
  · exact (h01 r).2
  · rcases Nat.even_or_odd r.1 with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [show r = ⟨2 * (k - (k - s)), by omega⟩ from Fin.ext (by dsimp; omega),
        heven (k - s) (Nat.sub_le k s)]
    · rw [show r = ⟨2 * s + 1, by omega⟩ from Fin.ext (by dsimp; omega), hodd s (by omega)]

/-- Unnormalized truncated hidden zero mode of Model A on `2k + 2` sites (`m = 2k + 1`). -/
def example2PerturbedTruncatedVec (ε : ℝ) (k : ℕ) :
    EuclideanSpace ℂ (Fin (2 * k + 2) × Fin 3) :=
  WithLp.toLp 2 fun p : Fin (2 * k + 2) × Fin 3 ↦
    if p.2 = 2 ∧ (p.1 : ℕ) % 2 = 1 then (((-ε : ℝ) ^ (k - (p.1 : ℕ) / 2) : ℝ) : ℂ) else 0

theorem example2PerturbedTruncatedVec_def (ε : ℝ) (k : ℕ) :
    example2PerturbedTruncatedVec ε k = WithLp.toLp 2 fun p : Fin (2 * k + 2) × Fin 3 ↦
      if p.2 = 2 ∧ (p.1 : ℕ) % 2 = 1 then (((-ε : ℝ) ^ (k - (p.1 : ℕ) / 2) : ℝ) : ℂ) else 0 := by
  simp only [example2PerturbedTruncatedVec]

@[simp] theorem example2PerturbedTruncatedVec_apply (ε : ℝ) (k : ℕ)
    (p : Fin (2 * k + 2) × Fin 3) :
    example2PerturbedTruncatedVec ε k p =
      if p.2 = 2 ∧ (p.1 : ℕ) % 2 = 1 then (((-ε : ℝ) ^ (k - (p.1 : ℕ) / 2) : ℝ) : ℂ) else 0 := by
  simp only [example2PerturbedTruncatedVec, WithLp.ofLp_toLp]

/-- Action of `H_{ε, 2k+1}` on `example2PerturbedTruncatedVec ε k`: leak `ε (-ε)^k |0, 2⟩`. -/
theorem example2PerturbedTruncatedVec_image (ε : ℝ) (k : ℕ) :
    blockFiniteSection (example2PerturbedSymbol ε) (2 * k + 1)
        (example2PerturbedTruncatedVec ε k) =
      ((ε : ℂ) * (((-ε : ℝ) ^ k : ℝ) : ℂ)) •
        PiLp.single 2 ((0 : Fin (2 * k + 2)), (2 : Fin 3)) (1 : ℂ) := by
  ext ⟨r, a⟩
  rw [perturbed_finite_coord (example2Perturbed_isPerturbed ε), PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply]
  fin_cases a <;> dsimp
  · simp
  · simp
  · by_cases hr0 : (r : ℕ) = 0
    · obtain rfl : r = 0 := Fin.ext hr0; simp
    · have hne : (r, (2 : Fin 3)) ≠ (0, 2) := fun h ↦ hr0 (congrArg (fun p ↦ (p.1 : ℕ)) h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
      have hrpos : 0 < (r : ℕ) := Nat.pos_of_ne_zero hr0
      by_cases hmod : (r : ℕ) % 2 = 1
      · simp [hrpos, show ((r : ℕ) - 1) % 2 ≠ 1 by omega, show ((r : ℕ) + 1) % 2 ≠ 1 by omega]
      · have hrm : (r : ℕ) < 2 * k + 1 := by have := r.isLt; omega
        simp only [hrpos, ↓reduceDIte, hrm, example2PerturbedTruncatedVec_apply, Fin.reduceEq,
          true_and, false_and, ↓reduceIte, show ((r : ℕ) - 1) % 2 = 1 by omega,
          show ((r : ℕ) + 1) % 2 = 1 by omega,
          show k - ((r : ℕ) - 1) / 2 = k - (r : ℕ) / 2 + 1 by omega,
          show k - ((r : ℕ) + 1) / 2 = k - (r : ℕ) / 2 by omega, zero_mul, add_zero]
        push_cast; rw [pow_succ]; ring

/-- Normalized `example2PerturbedTruncatedVec` is a hidden zero mode sequence for Model A. -/
theorem example2PerturbedTruncatedVec_isHiddenZeroModeSeq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsHiddenZeroModeSeq (fun k ↦ blockFiniteSection (example2PerturbedSymbol ε) (2 * k + 1))
      (fun k ↦ ‖example2PerturbedTruncatedVec ε k‖⁻¹ • example2PerturbedTruncatedVec ε k) :=
  perturbed_hiddenZeroMode_of_leak (example2PerturbedSymbol ε) hε0 hε1
    (example2PerturbedTruncatedVec ε) (fun k ↦ (⟨2 * k + 1, by omega⟩, 2))
    (fun k hk h ↦ by have := congrArg (fun p ↦ (p.1 : ℕ)) h; dsimp at this; omega)
    (fun k ↦ by simp [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega])
    (example2PerturbedTruncatedVec_image ε)

end Example2PerturbedModelA

section Example2PerturbedModelB

/-- Model B opposite-hopping perturbation of Example 2 (`(1,0) += ε` and `(2,2) += ε` on
`h_0`). -/
def example2PerturbedOnSiteSymbol (ε : ℝ) : C(UnitAddCircle, Matrix (Fin 3) (Fin 3) ℂ) :=
  ofMatrixContinuousMap <| Matrix.of fun i j : Fin 3 ↦
    if i = 0 ∧ j = 0 then fourier (T := 1) 1 else if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 0 then ContinuousMap.const UnitAddCircle (ε : ℂ)
    else if i = 1 ∧ j = 1 then fourier (T := 1) (-1) else if i = 2 ∧ j = 1 then 1
    else if i = 2 ∧ j = 2 then fourier (T := 1) 1 + ContinuousMap.const UnitAddCircle (ε : ℂ)
    else 0

theorem example2PerturbedOnSiteSymbol_def (ε : ℝ) :
    example2PerturbedOnSiteSymbol ε = ofMatrixContinuousMap (Matrix.of fun i j : Fin 3 ↦
      if i = 0 ∧ j = 0 then fourier (T := 1) 1 else if i = 0 ∧ j = 1 then 1
      else if i = 1 ∧ j = 0 then ContinuousMap.const UnitAddCircle (ε : ℂ)
      else if i = 1 ∧ j = 1 then fourier (T := 1) (-1) else if i = 2 ∧ j = 1 then 1
      else if i = 2 ∧ j = 2 then fourier (T := 1) 1 + ContinuousMap.const UnitAddCircle (ε : ℂ)
      else 0) := by simp only [example2PerturbedOnSiteSymbol]

@[simp] theorem example2PerturbedOnSiteSymbol_apply (ε : ℝ) (t : UnitAddCircle) (i j : Fin 3) :
    example2PerturbedOnSiteSymbol ε t i j =
      if i = 0 ∧ j = 0 then fourier (T := 1) 1 t else if i = 0 ∧ j = 1 then 1
      else if i = 1 ∧ j = 0 then (ε : ℂ)
      else if i = 1 ∧ j = 1 then fourier (T := 1) (-1) t else if i = 2 ∧ j = 1 then 1
      else if i = 2 ∧ j = 2 then fourier (T := 1) 1 t + (ε : ℂ) else 0 := by
  simp only [example2PerturbedOnSiteSymbol, ofMatrixContinuousMap_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- Exact Fourier coefficients of `example2PerturbedOnSiteSymbol ε`. -/
theorem blochFourierCoeff_example2PerturbedOnSiteSymbol (ε : ℝ) (j : ℤ) :
    blochFourierCoeff (example2PerturbedOnSiteSymbol ε) j =
      if j = 0 then Matrix.of (fun i b : Fin 3 ↦
        if (i = 0 ∨ i = 2) ∧ b = 1 then 1
        else if (i = 1 ∧ b = 0) ∨ (i = 2 ∧ b = 2) then (ε : ℂ) else 0)
      else if j = -1 then example2HNeg1 else if j = 1 then example2HPos1 else 0 :=
  blochFourierCoeff_eq_tridiag _ _ _ _
    (fun t a b ↦ by fin_cases a <;> fin_cases b <;> simp; ring) j

private lemma example2PerturbedOnSite_isPerturbed (ε : ℝ) :
    IsPerturbedExample2 (example2PerturbedOnSiteSymbol ε) (ε : ℂ) (ε : ℂ) 0 :=
  ⟨by ext i b; fin_cases i <;> fin_cases b <;>
      simp [blochFourierCoeff_example2PerturbedOnSiteSymbol],
   by simp [blochFourierCoeff_example2PerturbedOnSiteSymbol],
   by ext i b; fin_cases i <;> fin_cases b <;>
      simp [blochFourierCoeff_example2PerturbedOnSiteSymbol],
   fun j hj ↦ by simp [blochFourierCoeff_example2PerturbedOnSiteSymbol, show j ≠ 0 by omega,
     show j ≠ -1 by omega, show j ≠ 1 by omega]⟩

/-- Determinant of Model B: `det(h_ε(k)) = (1 - ε)(e^{ik} + ε)`. -/
theorem example2PerturbedOnSiteSymbol_det (ε : ℝ) (t : UnitAddCircle) :
    (example2PerturbedOnSiteSymbol ε t).det =
      (1 - (ε : ℂ)) * (fourier (T := 1) 1 t + (ε : ℂ)) :=
  det_example2_shape (example2PerturbedOnSiteSymbol ε t) t (ε : ℂ) _
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

/-- Point-gap and winding number `ℐ = 1` for Model B when `0 < ε < 1`. -/
theorem example2PerturbedOnSiteSymbol_det_ne_zero_and_winding {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∀ t : UnitAddCircle, (example2PerturbedOnSiteSymbol ε t).det ≠ 0) ∧
      circleWindingNumber (detContinuousMap (example2PerturbedOnSiteSymbol ε)) = 1 :=
  perturbed_det_and_winding (example2PerturbedOnSiteSymbol ε) hε1
    (ContinuousMap.const UnitAddCircle (ε : ℂ))
    (fun _ ↦ by simp [abs_of_pos hε0]) (example2PerturbedOnSiteSymbol_det ε)

/-- Semi-infinite right kernel vanishes for Model B: `ker(H_ε) = ⊥` (`0 < ε < 1`). -/
theorem example2PerturbedOnSite_ker_eq_bot {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    LinearMap.ker (continuousBlockToeplitz (example2PerturbedOnSiteSymbol ε) :
      VecHardySpace (EuclideanSpace ℂ (Fin 3)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 3))) = ⊥ :=
  perturbed_ker_eq_bot_cases hε0 hε1 (example2PerturbedOnSite_isPerturbed ε) (.inr ⟨rfl, rfl⟩)

/-- Summability of `example2PerturbedOnSiteReflectedMode` site amplitudes. -/
theorem example2PerturbedOnSiteReflectedMode_summable {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (a : Fin 3) :
    Summable fun r : ℕ ↦ ‖if a = 2 then (((-ε : ℝ) ^ r : ℝ) : ℂ) else 0‖ ^ 2 := by
  by_cases ha : a = 2
  · simp only [ha, ↓reduceIte]
    refine (summable_geometric_of_lt_one (sq_nonneg ε) (by nlinarith)).congr fun r ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_neg, abs_of_pos hε0,
      ← pow_mul, mul_comm 2 r, pow_mul]
  · simp [ha]

/-- Explicit semi-infinite zero mode of the reflected operator `H̃_ε` in Model B. -/
def example2PerturbedOnSiteReflectedMode {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    VecHardySpace (EuclideanSpace ℂ (Fin 3)) :=
  vecHardyOfSeq (fun r a ↦ if a = 2 then (((-ε : ℝ) ^ r : ℝ) : ℂ) else 0)
    (example2PerturbedOnSiteReflectedMode_summable hε0 hε1)

theorem example2PerturbedOnSiteReflectedMode_def {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    example2PerturbedOnSiteReflectedMode hε0 hε1 = vecHardyOfSeq
      (fun r a ↦ if a = 2 then (((-ε : ℝ) ^ r : ℝ) : ℂ) else 0)
      (example2PerturbedOnSiteReflectedMode_summable hε0 hε1) := by
  simp only [example2PerturbedOnSiteReflectedMode]

/-- Exact reflected semi-infinite kernel of Model B: `ker(H̃_ε) = span{mode}`. -/
theorem example2PerturbedOnSite_ker_reflected {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    LinearMap.ker (continuousBlockToeplitz (reflectedSymbol (example2PerturbedOnSiteSymbol ε)) :
      VecHardySpace (EuclideanSpace ℂ (Fin 3)) →ₗ[ℂ]
        VecHardySpace (EuclideanSpace ℂ (Fin 3))) =
      Submodule.span ℂ {example2PerturbedOnSiteReflectedMode hε0 hε1} := by
  let c : ℕ → ℂ := fun r ↦ (((-ε : ℝ) ^ r : ℝ) : ℂ)
  refine perturbed_reflected_ker_of_seq hε0 hε1 (example2PerturbedOnSite_isPerturbed ε)
    (example2PerturbedOnSiteReflectedMode hε0 hε1) c
    (fun r a ↦ by rw [example2PerturbedOnSiteReflectedMode_def, inner_siteBasisVec_vecHardyOfSeq])
    (by simp [c])
    (fun s ↦ by simp only [c, zero_mul, zero_add]; push_cast; rw [pow_succ]; ring)
    (fun f hf1 hstep r ↦ ?_)
  have hstep' (n : ℕ) :
      ⟪siteBasisVec 3 (n + 1) 2, f⟫_ℂ = -(ε : ℂ) * ⟪siteBasisVec 3 n 2, f⟫_ℂ := by
    rcases n with _ | s; exacts [by linear_combination hf1,
      by have h := hstep s; rw [zero_mul, zero_add] at h; linear_combination h]
  induction r with
  | zero => simp [c]
  | succ n ih => rw [hstep' n, ih]; simp only [c]; push_cast; rw [pow_succ]; ring

/-- Reflected semi-infinite kernel dimension equals `1` under Model B (`0 < ε < 1`). -/
theorem example2PerturbedOnSite_ker_reflected_finrank {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Module.finrank ℂ (LinearMap.ker
      (continuousBlockToeplitz (reflectedSymbol (example2PerturbedOnSiteSymbol ε)) :
        VecHardySpace (EuclideanSpace ℂ (Fin 3)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin 3)))) = 1 :=
  finrank_ker_of_span_site2 _ (example2PerturbedOnSite_ker_reflected hε0 hε1)
    (by rw [example2PerturbedOnSiteReflectedMode_def, inner_siteBasisVec_vecHardyOfSeq]; simp)

/-- Splitting nullity drops from `2` to `1` under Model B perturbation (`0 < ε < 1`). -/
theorem example2PerturbedOnSite_splittingNullity {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    splittingNullity (example2PerturbedOnSiteSymbol ε) = 1 := by
  rw [splittingNullity_def, example2PerturbedOnSite_ker_eq_bot hε0 hε1, finrank_bot,
    example2PerturbedOnSite_ker_reflected_finrank hε0 hε1]

/-- Under Model B, exact finite zero modes vanish for every chain length `m : ℕ`:
`ker(H_{ε, m}) = ⊥`. -/
theorem example2PerturbedOnSite_finite_ker_eq_bot {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (m : ℕ) :
    LinearMap.ker (blockFiniteSection (example2PerturbedOnSiteSymbol ε) m :
      EuclideanSpace ℂ (Fin (m + 1) × Fin 3) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin (m + 1) × Fin 3)) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
  have hA := example2PerturbedOnSite_isPerturbed ε
  have h01 := perturbed_finite_bands01_eq_zero hε0 hε1 hA hx
  have hi (r : Fin (m + 1)) :=
    (perturbed_finite_coord hA x r 2).symm.trans (by rw [hx, PiLp.zero_apply])
  have hx2 (s : ℕ) (hs : s < m + 1) : x (⟨s, hs⟩, 2) = 0 := by
    induction s with
    | zero => simpa [(h01 0).2, hε0.ne'] using hi 0
    | succ s ih =>
      have h := hi ⟨s + 1, hs⟩
      simp only [Fin.reduceEq, ↓reduceIte, show 0 < s + 1 by omega, ↓reduceDIte,
        show s + 1 - 1 = s by omega, ih (by omega), (h01 ⟨s + 1, hs⟩).2, zero_add, zero_mul,
        dite_eq_ite, ite_self, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hε0.ne')
  ext ⟨r, a⟩; fin_cases a
  · exact (h01 r).1
  · exact (h01 r).2
  · exact hx2 r.1 r.isLt

/-- Unnormalized truncated hidden zero mode of Model B on `m + 1` sites. -/
def example2PerturbedOnSiteTruncatedVec (ε : ℝ) (m : ℕ) :
    EuclideanSpace ℂ (Fin (m + 1) × Fin 3) :=
  WithLp.toLp 2 fun p : Fin (m + 1) × Fin 3 ↦
    if p.2 = 2 then (((-ε : ℝ) ^ (m - (p.1 : ℕ)) : ℝ) : ℂ) else 0

theorem example2PerturbedOnSiteTruncatedVec_def (ε : ℝ) (m : ℕ) :
    example2PerturbedOnSiteTruncatedVec ε m = WithLp.toLp 2 fun p : Fin (m + 1) × Fin 3 ↦
      if p.2 = 2 then (((-ε : ℝ) ^ (m - (p.1 : ℕ)) : ℝ) : ℂ) else 0 := by
  simp only [example2PerturbedOnSiteTruncatedVec]

@[simp] theorem example2PerturbedOnSiteTruncatedVec_apply (ε : ℝ) (m : ℕ)
    (p : Fin (m + 1) × Fin 3) :
    example2PerturbedOnSiteTruncatedVec ε m p =
      if p.2 = 2 then (((-ε : ℝ) ^ (m - (p.1 : ℕ)) : ℝ) : ℂ) else 0 := by
  simp only [example2PerturbedOnSiteTruncatedVec, WithLp.ofLp_toLp]

/-- Action of `H_{ε, m}` on `example2PerturbedOnSiteTruncatedVec ε m`: leak `ε (-ε)^m |0, 2⟩`. -/
theorem example2PerturbedOnSiteTruncatedVec_image (ε : ℝ) (m : ℕ) :
    blockFiniteSection (example2PerturbedOnSiteSymbol ε) m
        (example2PerturbedOnSiteTruncatedVec ε m) =
      ((ε : ℂ) * (((-ε : ℝ) ^ m : ℝ) : ℂ)) •
        PiLp.single 2 ((0 : Fin (m + 1)), (2 : Fin 3)) (1 : ℂ) := by
  ext ⟨r, a⟩
  rw [perturbed_finite_coord (example2PerturbedOnSite_isPerturbed ε), PiLp.smul_apply,
    smul_eq_mul, PiLp.single_apply]
  fin_cases a <;> dsimp
  · simp
  · simp
  · by_cases hr0 : (r : ℕ) = 0
    · obtain rfl : r = 0 := Fin.ext hr0; simp
    · have hne : (r, (2 : Fin 3)) ≠ (0, 2) := fun h ↦ hr0 (congrArg (fun p ↦ (p.1 : ℕ)) h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
      have hrpos : 0 < (r : ℕ) := Nat.pos_of_ne_zero hr0
      have hm : m - ((r : ℕ) - 1) = m - (r : ℕ) + 1 := by have := r.isLt; omega
      simp only [Fin.reduceEq, ↓reduceIte, hrpos, ↓reduceDIte,
        example2PerturbedOnSiteTruncatedVec_apply, hm, zero_mul, dite_eq_ite, ite_self, add_zero]
      push_cast; rw [pow_succ]; ring

/-- Normalized `example2PerturbedOnSiteTruncatedVec` is a hidden zero mode sequence for
Model B. -/
theorem example2PerturbedOnSiteTruncatedVec_isHiddenZeroModeSeq
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsHiddenZeroModeSeq (fun m ↦ blockFiniteSection (example2PerturbedOnSiteSymbol ε) m)
      (fun m ↦ ‖example2PerturbedOnSiteTruncatedVec ε m‖⁻¹ •
        example2PerturbedOnSiteTruncatedVec ε m) :=
  perturbed_hiddenZeroMode_of_leak (example2PerturbedOnSiteSymbol ε) hε0 hε1
    (example2PerturbedOnSiteTruncatedVec ε) (fun m ↦ (⟨m, Nat.lt_succ_self m⟩, 2))
    (fun m hm h ↦ by have := congrArg (fun p ↦ (p.1 : ℕ)) h; dsimp at this; omega)
    (fun m ↦ by simp) (example2PerturbedOnSiteTruncatedVec_image ε)

end Example2PerturbedModelB

end Papers.arxiv_2405_09728

end
end
