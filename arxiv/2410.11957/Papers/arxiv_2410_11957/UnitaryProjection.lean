module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chirag Wadhwa, Laura Lewis, Elham Kashefi,
   Mina Doosti, "Agnostic Process Tomography", arXiv:2410.11957,
   https://arxiv.org/abs/2410.11957, DOI: https://doi.org/10.1103/q2nb-zg9m. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2410_11957.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic

/-!
# Closest Unitary Projection in Normalized Frobenius Distance (Lemma 5)

Formalization of Lemma 5 (`\label{lem:unitary-projection}`, `main.tex:403-458`) of
`arXiv:2410.11957` (*Agnostic Process Tomography*): given any `n`-qubit operator `A ∈ B(H)`
with singular value decomposition `A = U Σ Vᴴ`, the polar/unitary projection
`Proj_U(A) = U Vᴴ` is a unitary minimizing the (normalized) Frobenius distance `d_F(A, B)` over
all `2^n`-dimensional unitaries `B ∈ U_{2^n}`.

## Main definitions

* `Papers.arxiv_2410_11957.unitaryProjFin`: SVD unitary projection `U Vᴴ` on `d × d` complex
  matrices.
* `Papers.arxiv_2410_11957.unitaryProj`: SVD unitary projection `Proj_U` on `n`-qubit
  operators `Matrix (Fin n → Bool) (Fin n → Bool) ℂ`.

## Main results

* `Papers.arxiv_2410_11957.frobeniusNormSq_sub_unitaryProjFin_le`: squared Frobenius optimality
  `‖A - Proj_U(A)‖_F² ≤ ‖A - B‖_F²` for every `d × d` unitary `B`.
* `Papers.arxiv_2410_11957.lemma_5_unitary_projection`: `d_F(A, Proj_U(A)) ≤ d_F(A, B)` for
  every `2^n`-dimensional unitary `B ∈ U_{2^n}`.
* `Papers.arxiv_2410_11957.unitaryProj_eq_self_of_unitary`: `Proj_U(U) = U` for unitary `U`.
-/

public section

namespace Papers.arxiv_2410_11957

open Matrix Finset
open scoped BigOperators

/-! ### Unitary projection on `d × d` complex matrices -/

/-- For any diagonal entry of a unitary matrix `W`, `Re(W_{i, i}) ≤ 1`. -/
private theorem re_diag_le_one_of_unitary {d : ℕ} {W : Matrix (Fin d) (Fin d) ℂ}
    (hW : W ∈ unitaryGroup (Fin d) ℂ) (i : Fin d) : (W i i).re ≤ 1 := by
  have hWW : Wᴴ * W = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hW
  have hdiag : (Wᴴ * W) i i = 1 := by
    rw [hWW]
    simp
  have hsum : ∑ j : Fin d, ‖W j i‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hdiag
    simp only [Matrix.mul_apply, conjTranspose_apply, Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hle_sq : ‖W i i‖ ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun j => ‖W j i‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  have hle : ‖W i i‖ ≤ 1 := by
    nlinarith [norm_nonneg (W i i)]
  exact (Complex.re_le_norm (W i i)).trans hle

/-- Core inequality (`main.tex:429-451`): for any real non-negative diagonal matrix `D` and
any unitary `W`, `‖D - I‖_F² ≤ ‖D - W‖_F²`. -/
private theorem frobeniusNormSq_diag_sub_one_le {d : ℕ} (s : Fin d → ℝ) (hs : ∀ i, 0 ≤ s i)
    {W : Matrix (Fin d) (Fin d) ℂ} (hW : W ∈ unitaryGroup (Fin d) ℂ) :
    frobeniusNormSq (Matrix.diagonal (fun i => (s i : ℂ)) - 1) ≤
      frobeniusNormSq (Matrix.diagonal (fun i => (s i : ℂ)) - W) := by
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i => (s i : ℂ)
  have hD_herm : Dᴴ = D := by
    ext i j
    simp only [D, conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, Ne.symm hij]
  have hWW : Wᴴ * W = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hW
  have hexp : ∀ M : Matrix (Fin d) (Fin d) ℂ, Mᴴ * M = 1 →
      frobeniusNormSq (D - M) =
        ((D * D).trace).re - ((Mᴴ * D + D * M).trace).re +
          ((1 : Matrix (Fin d) (Fin d) ℂ).trace).re := by
    intro M hMM
    rw [frobeniusNormSq_eq_trace_re]
    simp only [Matrix.conjTranspose_sub, hD_herm, sub_mul, mul_sub, hMM,
      Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re]
    ring
  rw [hexp 1 (by simp), hexp W hWW]
  have htr_one : ((1ᴴ * D + D * 1).trace).re = ∑ i : Fin d, 2 * s i := by
    simp only [D, conjTranspose_one, one_mul, mul_one, Matrix.trace_add, Matrix.trace_diagonal,
      Complex.add_re, Complex.re_sum, Complex.ofReal_re]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have htr_W_complex : (Wᴴ * D + D * W).trace =
      ∑ i : Fin d, (star (W i i) * (s i : ℂ) + (s i : ℂ) * W i i) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply,
      D, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (∑ j : Fin d, star (W j i) * (if j = i then (s j : ℂ) else 0)) =
        star (W i i) * (s i : ℂ) := by
      have hpt : ∀ j : Fin d, star (W j i) * (if j = i then (s j : ℂ) else 0) =
          if j = i then star (W i i) * (s i : ℂ) else 0 := by
        intro j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      simp_rw [hpt]
      rw [Finset.sum_ite_eq' Finset.univ i]
      simp only [Finset.mem_univ, ↓reduceIte]
    have h2 : (∑ j : Fin d, (if i = j then (s i : ℂ) else 0) * W j i) =
        (s i : ℂ) * W i i := by
      have hpt : ∀ j : Fin d, (if i = j then (s i : ℂ) else 0) * W j i =
          if j = i then (s i : ℂ) * W i i else 0 := by
        intro j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj, Ne.symm hj]
      simp_rw [hpt]
      rw [Finset.sum_ite_eq' Finset.univ i]
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [h1, h2]
  have htr_W : ((Wᴴ * D + D * W).trace).re = ∑ i : Fin d, 2 * s i * (W i i).re := by
    rw [htr_W_complex, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [htr_one, htr_W]
  have hle : ∑ i : Fin d, 2 * s i * (W i i).re ≤ ∑ i : Fin d, 2 * s i := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hre := re_diag_le_one_of_unitary hW i
    nlinarith [hs i]
  linarith

/-- The unitary projection `Proj_U(A) = U Vᴴ` of a `d × d` complex matrix `A` computed from its
singular value decomposition `A = U Σ Vᴴ` (`main.tex:416-420`). -/
noncomputable def unitaryProjFin {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.unitaryGroup (Fin d) ℂ :=
  let h := Matrix.OrderedSVD.exists_svd_factorization A
  h.choose * star h.choose_spec.choose

/-- `unitaryProjFin A` minimizes squared Frobenius norm distance over all `d × d` unitaries
(`main.tex:425`). -/
theorem frobeniusNormSq_sub_unitaryProjFin_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (B : Matrix.unitaryGroup (Fin d) ℂ) :
    frobeniusNormSq (A - (unitaryProjFin A : Matrix (Fin d) (Fin d) ℂ)) ≤
      frobeniusNormSq (A - (B : Matrix (Fin d) (Fin d) ℂ)) := by
  let h := Matrix.OrderedSVD.exists_svd_factorization A
  set U : Matrix.unitaryGroup (Fin d) ℂ := h.choose
  set V : Matrix.unitaryGroup (Fin d) ℂ := h.choose_spec.choose
  have hSVD : A = (U : Matrix (Fin d) (Fin d) ℂ) *
      Matrix.OrderedSVD.rectDiag d d (fun k => (Matrix.OrderedSVD.singVal A k : ℂ)) *
      (V : Matrix (Fin d) (Fin d) ℂ)ᴴ := h.choose_spec.choose_spec
  have hproj : (unitaryProjFin A : Matrix (Fin d) (Fin d) ℂ) =
      (U : Matrix (Fin d) (Fin d) ℂ) * (V : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
    change ((U * star V : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) = _
    simp [star_eq_conjTranspose]
  let s : Fin d → ℝ := fun i => Matrix.OrderedSVD.singVal A (Fin.cast (min_self d).symm i)
  have hdiag : Matrix.OrderedSVD.rectDiag d d (fun k => (Matrix.OrderedSVD.singVal A k : ℂ)) =
      Matrix.diagonal (fun i => (s i : ℂ)) := by
    ext i j
    rw [Matrix.OrderedSVD.rectDiag_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceDIte, ↓reduceIte, s]
      congr 1
    · have hval : (i : ℕ) ≠ (j : ℕ) := fun heq => hij (Fin.ext heq)
      simp [hij, hval]
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i => (s i : ℂ)
  have hA : A = (U : Matrix (Fin d) (Fin d) ℂ) * D * (V : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
    rwa [hdiag] at hSVD
  let W : Matrix.unitaryGroup (Fin d) ℂ := star U * B * V
  have hU_mul : (U : Matrix (Fin d) (Fin d) ℂ) * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.2
  have hB_eq : A - (B : Matrix (Fin d) (Fin d) ℂ) =
      (U : Matrix (Fin d) (Fin d) ℂ) * (D - (W : Matrix (Fin d) (Fin d) ℂ)) *
        (V : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
    have hW_coe : (W : Matrix (Fin d) (Fin d) ℂ) =
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (B : Matrix (Fin d) (Fin d) ℂ) *
          (V : Matrix (Fin d) (Fin d) ℂ) := by
      simp [W, star_eq_conjTranspose]
    have hV_mul' : (V : Matrix (Fin d) (Fin d) ℂ) * (V : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 := by
      simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp V.2
    rw [hA, hW_coe, mul_sub, sub_mul]
    congr 1
    calc
      (B : Matrix (Fin d) (Fin d) ℂ)
          = 1 * (B : Matrix (Fin d) (Fin d) ℂ) * 1 := by simp
      _ = ((U : Matrix (Fin d) (Fin d) ℂ) * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) *
            (B : Matrix (Fin d) (Fin d) ℂ) *
            ((V : Matrix (Fin d) (Fin d) ℂ) * (V : Matrix (Fin d) (Fin d) ℂ)ᴴ) := by
        rw [hU_mul, hV_mul']
      _ = (U : Matrix (Fin d) (Fin d) ℂ) *
            ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (B : Matrix (Fin d) (Fin d) ℂ) *
              (V : Matrix (Fin d) (Fin d) ℂ)) *
            (V : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
        simp only [Matrix.mul_assoc]
  have hP_eq : A - (unitaryProjFin A : Matrix (Fin d) (Fin d) ℂ) =
      (U : Matrix (Fin d) (Fin d) ℂ) * (D - 1) * (V : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
    rw [hproj, hA, mul_sub, sub_mul, mul_one]
  have hVstar : (V : Matrix (Fin d) (Fin d) ℂ)ᴴ ∈ unitaryGroup (Fin d) ℂ := by
    have hv := (star V).2
    simpa only [Unitary.coe_star, star_eq_conjTranspose] using hv
  rw [hP_eq, hB_eq, frobeniusNormSq_mul_unitary hVstar, frobeniusNormSq_unitary_mul U.2,
    frobeniusNormSq_mul_unitary hVstar, frobeniusNormSq_unitary_mul U.2]
  exact frobeniusNormSq_diag_sub_one_le s
    (fun i => Matrix.OrderedSVD.singVal_nonneg A _) W.2

/-- `unitaryProjFin A` minimizes normalized Frobenius distance over all `d × d` unitaries. -/
theorem normalizedFrobeniusDist_unitaryProjFin_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (B : Matrix.unitaryGroup (Fin d) ℂ) :
    normalizedFrobeniusDist A (unitaryProjFin A : Matrix (Fin d) (Fin d) ℂ) ≤
      normalizedFrobeniusDist A (B : Matrix (Fin d) (Fin d) ℂ) :=
  normalizedFrobeniusDist_le_of_sq_le (frobeniusNormSq_sub_unitaryProjFin_le A B)

/-! ### Unitary projection on `n`-qubit operators (Lemma 5) -/

/-- Canonical bijection between `n`-qubit computational basis states and `Fin (2 ^ n)`. -/
noncomputable def qubitFinEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Reindexing a matrix along an equivalence preserves unitary-group membership. -/
private theorem reindex_mem_unitaryGroup {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) {U : Matrix α α ℂ}
    (hU : U ∈ unitaryGroup α ℂ) : Matrix.reindex e e U ∈ unitaryGroup β ℂ := by
  rw [mem_unitaryGroup_iff] at hU ⊢
  rw [star_eq_conjTranspose] at hU ⊢
  ext i j
  rw [Matrix.mul_apply, Matrix.conjTranspose_reindex]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
  rw [← e.sum_comp]
  have hmul : (∑ x : α, U (e.symm i) x * Uᴴ x (e.symm j)) = (U * Uᴴ) (e.symm i) (e.symm j) := by
    simp [Matrix.mul_apply]
  trans ∑ x : α, U (e.symm i) x * Uᴴ x (e.symm j)
  · refine Finset.sum_congr rfl fun x _ => by simp
  · rw [hmul, hU, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hsymm : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
      simp [hij, hsymm]

/-- Reindexing a matrix along an equivalence preserves squared Frobenius norm. -/
private theorem frobeniusNormSq_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A : Matrix α α ℂ) :
    frobeniusNormSq (Matrix.reindex e e A) = frobeniusNormSq A := by
  rw [frobeniusNormSq_eq_sum_norm_sq, frobeniusNormSq_eq_sum_norm_sq]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.reindex_apply]

/-- The closest unitary projection `Proj_U : B(H) → U_{2^n}` on `n`-qubit operators
(`main.tex:405-420`). -/
noncomputable def unitaryProj {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  let e := qubitFinEquiv n
  let P := unitaryProjFin (Matrix.reindex e e A)
  ⟨Matrix.reindex e.symm e.symm (P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
    reindex_mem_unitaryGroup e.symm P.2⟩

/-- **Lemma 5** (`\label{lem:unitary-projection}`, `main.tex:403-413`):
for every `n`-qubit operator `A ∈ B(H)` and every `2^n`-dimensional unitary `B ∈ U_{2^n}`,
`d_F(A, Proj_U(A)) ≤ d_F(A, B)`. -/
theorem lemma_5_unitary_projection {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (B : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    normalizedFrobeniusDist A (unitaryProj A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ≤
      normalizedFrobeniusDist A (B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  refine normalizedFrobeniusDist_le_of_sq_le ?_
  let e := qubitFinEquiv n
  let B' : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ :=
    ⟨Matrix.reindex e e (B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      reindex_mem_unitaryGroup e B.2⟩
  have h1 : frobeniusNormSq (A - (unitaryProj A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) =
      frobeniusNormSq (Matrix.reindex e e A -
        (unitaryProjFin (Matrix.reindex e e A) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) := by
    rw [← frobeniusNormSq_reindex e]
    congr 1
    ext i j
    simp [unitaryProj, e, Matrix.reindex_apply]
  have h2 : frobeniusNormSq (A - (B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) =
      frobeniusNormSq (Matrix.reindex e e A - (B' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) := by
    rw [← frobeniusNormSq_reindex e]
    congr 1
  rw [h1, h2]
  exact frobeniusNormSq_sub_unitaryProjFin_le (Matrix.reindex e e A) B'

/-- Unitary operators are fixed points of `unitaryProj`. -/
theorem unitaryProj_eq_self_of_unitary {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    unitaryProj (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = U := by
  have hle := lemma_5_unitary_projection (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) U
  rw [normalizedFrobeniusDist_self] at hle
  have h0 : normalizedFrobeniusDist (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
      (unitaryProj (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 0 :=
    le_antisymm hle (normalizedFrobeniusDist_nonneg _ _)
  exact Subtype.ext ((normalizedFrobeniusDist_eq_zero_iff _ _).mp h0).symm

/-- Arithmetic operation count for multiplying two `2^n × 2^n` unitary SVD factors `U * Vᴴ`
is `O(2^(3n))` (`main.tex:409, 454-456`). -/
def unitaryProjMulOps (n : ℕ) : ℕ := 2 * (2 ^ n) ^ 3

theorem unitaryProjMulOps_eq (n : ℕ) : unitaryProjMulOps n = 2 * 2 ^ (3 * n) := by
  simp only [unitaryProjMulOps, ← pow_mul, mul_comm n 3]

/-- Concrete non-vacuity witness for Lemma 5 on a non-unitary 1-qubit operator `A = 2 I`:
`d_F(2I, Proj_U(2I)) ≤ d_F(2I, I) = 1 < 3 = d_F(2I, -I)`. -/
theorem lemma_5_nonvacuity_witness :
    let A : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := (2 : ℂ) • 1
    normalizedFrobeniusDist A (unitaryProj A : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) ≤ 1 ∧
      1 < normalizedFrobeniusDist A ((-1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) := by
  intro A
  have hI : (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) ∈ unitaryGroup (Fin 1 → Bool) ℂ :=
    Submonoid.one_mem _
  have h1 : normalizedFrobeniusDist A (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 := by
    have hsub : A - 1 = (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
      simp only [A]
      ext b c
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> norm_num
    rw [normalizedFrobeniusDist_eq, hsub, frobeniusNormSq_eq_sum_norm_sq]
    have hsum : (∑ i : Fin 1 → Bool, ∑ j : Fin 1 → Bool,
        ‖(1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) i j‖ ^ 2) = 2 := by
      have hrow : ∀ i : Fin 1 → Bool,
          (∑ j : Fin 1 → Bool, ‖(1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) i j‖ ^ 2) = 1 := by
        intro i
        have hpt : ∀ j : Fin 1 → Bool,
            ‖(1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) i j‖ ^ 2 = if j = i then 1 else 0 := by
          intro j
          by_cases hj : j = i
          · subst hj; simp
          · simp [Ne.symm hj, hj]
        simp_rw [hpt]
        rw [Finset.sum_ite_eq' Finset.univ i]
        simp
      simp_rw [hrow]
      simp
    rw [hsum]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  have hneg1 : normalizedFrobeniusDist A (-1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 3 := by
    have hsub : A - (-1) = (3 : ℂ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
      simp only [A, sub_neg_eq_add]
      ext b c
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> norm_num
    rw [normalizedFrobeniusDist_eq, hsub, frobeniusNormSq_eq_sum_norm_sq]
    have hsum : (∑ i : Fin 1 → Bool, ∑ j : Fin 1 → Bool,
        ‖((3 : ℂ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) i j‖ ^ 2) = 18 := by
      have hrow : ∀ i : Fin 1 → Bool,
          (∑ j : Fin 1 → Bool,
            ‖((3 : ℂ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) i j‖ ^ 2) = 9 := by
        intro i
        have hpt : ∀ j : Fin 1 → Bool,
            ‖((3 : ℂ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) i j‖ ^ 2 =
              if j = i then 9 else 0 := by
          intro j
          by_cases hj : j = i
          · subst hj
            simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, ↓reduceIte]
            norm_num
          · simp [Matrix.smul_apply, Ne.symm hj, hj]
        simp_rw [hpt]
        rw [Finset.sum_ite_eq' Finset.univ i]
        simp
      simp_rw [hrow]
      simp
      norm_num
    rw [hsum]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have h18 : Real.sqrt 18 = 3 * Real.sqrt 2 := by
      rw [show (18 : ℝ) = 3 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h18]
    norm_num
  refine ⟨(lemma_5_unitary_projection A ⟨1, hI⟩).trans_eq h1, by rw [hneg1]; norm_num⟩

end Papers.arxiv_2410_11957
