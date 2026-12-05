module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Bołbotowski, Guy Bouchitté,
   "Kantorovich-Rubinstein duality theory for the Hessian", arXiv:2412.00516 (v3),
   https://arxiv.org/abs/2412.00516. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.FenchelRockafellar
public import PaperLib.Analysis.Matrix.SymmetricNuclearDuality
public import Mathlib.Analysis.Matrix.Normed

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Symmetric Matrix Norms, Polar Duality, and Moreau–Fenchel Duality at the Origin

Symmetric matrix norms, polar norms, spectral-nuclear duality, and Moreau–Fenchel convex duality at
the origin for *Kantorovich-Rubinstein duality theory for the Hessian* (`arXiv:2412.00516v3`) by
Karol Bołbotowski and Guy Bouchitté, proved under standard Lean axioms:

1. **Symmetric matrix norms and polar duality**: Frobenius pairing `matrixInner`, symmetric matrix
   norms `IsSymmMatrixNorm`, equivalence with the Frobenius norm, compactness of the symmetric unit
   ball, polar norm `symmPolarNorm`, Fenchel–Young trace inequality, and identification of the polar
   of `spectralSymmNorm` with `Matrix.nuclearNorm`.
2. **Moreau–Fenchel duality at the origin**: continuity at the origin, linear coercivity, dual
   minimum attainment, and zero duality gap `h(0) = h**(0) = -min h*` via
   `TauCeti.fenchelConjugate` (`moreau_fenchel_duality_at_zero`).

## Source correspondence (`grillage_arxivV3.tex`)

* Eq. (1.6) `\label{dualnorm}` (lines 399–401) and lines 431–433: `IsSymmMatrixNorm`,
  `symmPolarNorm`, `IsSymmMatrixNorm.symmPolarNorm`, `spectralSymmNorm`,
  `symmPolarNorm_spectralSymmNorm`, `isSymmMatrixNorm_nuclearNorm`.
* Appendix A, Proposition A.1 `\label{duality_classical}` (lines 1902–1919):
  `moreau_fenchel_duality_at_zero`, `moreau_fenchel_duality_at_zero_of_iSup_lt_top`.
-/

public section

open Filter InnerProductSpace Metric Set Topology
open scoped ENNReal Matrix Matrix.Norms.Frobenius MatrixOrder NNReal

namespace Papers.arxiv_2412_00516

/-! ### 1. Symmetric Matrix Norms, Polar Norm, and Frobenius Pairing -/

section SymmetricMatrixNorms

/-- Frobenius inner product $\langle A, B \rangle = \mathrm{tr}(A^{\mathsf{T}} B)$ on real
$d \times d$ matrices. -/
def matrixInner {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ := (Aᵀ * B).trace

/-- Definitional unfolding of `matrixInner`. -/
lemma matrixInner_def {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    matrixInner A B = (Aᵀ * B).trace := by rfl

/-- Pointwise evaluation of `matrixInner`. -/
@[simp, grind =]
lemma matrixInner_apply {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    matrixInner A B = (Aᵀ * B).trace := by rfl

/-- Symmetry of the Frobenius inner product `matrixInner`. -/
lemma matrixInner_comm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    matrixInner A B = matrixInner B A := by
  rw [matrixInner_apply, matrixInner_apply, ← Matrix.trace_transpose, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- On symmetric left arguments, `matrixInner A B` reduces to `(A * B).trace`. -/
lemma matrixInner_of_isSymm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (B : Matrix (Fin d) (Fin d) ℝ) : matrixInner A B = (A * B).trace := by
  rw [matrixInner_apply, hA.eq]

/-- Self-pairing under `matrixInner` equals the squared Frobenius norm. -/
lemma matrixInner_self_eq_norm_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    matrixInner A A = ‖A‖ ^ 2 := by
  rw [matrixInner_apply, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Cauchy–Schwarz inequality for `matrixInner` with respect to the Frobenius norm. -/
lemma abs_matrixInner_le_norm_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    |matrixInner A B| ≤ ‖A‖ * ‖B‖ := by
  have h0 : ∀ t : ℝ, 0 ≤ matrixInner (A + t • B) (A + t • B) := fun t ↦ by
    rw [matrixInner_self_eq_norm_sq]; positivity
  have hexp : ∀ t : ℝ, matrixInner (A + t • B) (A + t • B) =
      ‖A‖ ^ 2 + 2 * t * matrixInner A B + t ^ 2 * ‖B‖ ^ 2 := fun t ↦ by
    have h1 : matrixInner (A + t • B) (A + t • B) =
        matrixInner A A + t * matrixInner A B + t * matrixInner B A +
          t ^ 2 * matrixInner B B := by
      simp only [matrixInner_apply, Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul,
        Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul]
      ring
    rw [h1, matrixInner_comm B A, matrixInner_self_eq_norm_sq, matrixInner_self_eq_norm_sq]
    ring
  by_cases hB : ‖B‖ = 0
  · have hBz : B = 0 := norm_eq_zero.mp hB
    simp [hBz, matrixInner_apply]
  · have hBp : 0 < ‖B‖ ^ 2 := sq_pos_of_ne_zero hB
    have hq := h0 (-matrixInner A B / ‖B‖ ^ 2)
    rw [hexp] at hq
    have hsq : (matrixInner A B) ^ 2 ≤ (‖A‖ * ‖B‖) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hq hBp.le
      field_simp [hBp.ne'] at hmul
      nlinarith
    exact abs_le_of_sq_le_sq hsq (by positivity)

/-- Predicate characterizing a norm $\varrho$ on the subspace $\mathcal{S}^{d \times d}$ of real
symmetric $d \times d$ matrices. -/
def IsSymmMatrixNorm (d : ℕ) (ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ) : Prop :=
  ϱ 0 = 0 ∧
    (∀ A, A.IsSymm → 0 ≤ ϱ A) ∧
    (∀ A, A.IsSymm → ϱ A = 0 → A = 0) ∧
    (∀ (c : ℝ) (A), A.IsSymm → ϱ (c • A) = |c| * ϱ A) ∧
    (∀ A B, A.IsSymm → B.IsSymm → ϱ (A + B) ≤ ϱ A + ϱ B)

/-- Definitional unfolding of `IsSymmMatrixNorm`. -/
lemma isSymmMatrixNorm_def (d : ℕ) (ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ) :
    IsSymmMatrixNorm d ϱ =
      (ϱ 0 = 0 ∧
        (∀ A, A.IsSymm → 0 ≤ ϱ A) ∧
        (∀ A, A.IsSymm → ϱ A = 0 → A = 0) ∧
        (∀ (c : ℝ) (A), A.IsSymm → ϱ (c • A) = |c| * ϱ A) ∧
        (∀ A B, A.IsSymm → B.IsSymm → ϱ (A + B) ≤ ϱ A + ϱ B)) := by rfl

/-- Logical characterization of `IsSymmMatrixNorm`. -/
@[simp, grind =]
lemma isSymmMatrixNorm_iff {d : ℕ} {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ} :
    IsSymmMatrixNorm d ϱ ↔
      ϱ 0 = 0 ∧
        (∀ A, A.IsSymm → 0 ≤ ϱ A) ∧
        (∀ A, A.IsSymm → ϱ A = 0 → A = 0) ∧
        (∀ (c : ℝ) (A), A.IsSymm → ϱ (c • A) = |c| * ϱ A) ∧
        (∀ A B, A.IsSymm → B.IsSymm → ϱ (A + B) ≤ ϱ A + ϱ B) := by rfl

/-- Evaluation of a symmetric matrix norm at `0`. -/
lemma IsSymmMatrixNorm.map_zero {d : ℕ} {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (h : IsSymmMatrixNorm d ϱ) : ϱ 0 = 0 := h.1

/-- Nonnegativity of a symmetric matrix norm on symmetric matrices. -/
lemma IsSymmMatrixNorm.nonneg {d : ℕ} {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (h : IsSymmMatrixNorm d ϱ) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) : 0 ≤ ϱ A :=
  h.2.1 A hA

/-- Definiteness of a symmetric matrix norm on symmetric matrices. -/
lemma IsSymmMatrixNorm.eq_zero {d : ℕ} {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (h : IsSymmMatrixNorm d ϱ) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (h0 : ϱ A = 0) :
    A = 0 := h.2.2.1 A hA h0

/-- Absolute scalar homogeneity of a symmetric matrix norm on symmetric matrices. -/
lemma IsSymmMatrixNorm.map_smul {d : ℕ} {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (h : IsSymmMatrixNorm d ϱ) (c : ℝ) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    ϱ (c • A) = |c| * ϱ A := h.2.2.2.1 c A hA

/-- Subadditivity of a symmetric matrix norm on symmetric matrices. -/
lemma IsSymmMatrixNorm.add_le {d : ℕ} {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (h : IsSymmMatrixNorm d ϱ) {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    ϱ (A + B) ≤ ϱ A + ϱ B := h.2.2.2.2 A B hA hB

/-- Negation invariance of a symmetric matrix norm on symmetric matrices. -/
lemma IsSymmMatrixNorm.map_neg {d : ℕ} {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (h : IsSymmMatrixNorm d ϱ) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    ϱ (-A) = ϱ A := by
  simpa using h.map_smul (-1) hA

/-- Reverse triangle inequality for a symmetric matrix norm on symmetric matrices. -/
lemma IsSymmMatrixNorm.abs_sub_le {d : ℕ} {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (h : IsSymmMatrixNorm d ϱ) {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    |ϱ A - ϱ B| ≤ ϱ (A - B) := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h1 := h.add_le (hA.sub hB) hB
    rw [sub_add_cancel] at h1; linarith
  · have h2 := h.add_le (hB.sub hA) hA
    rw [sub_add_cancel, show B - A = -(A - B) by abel, h.map_neg (hA.sub hB)] at h2; linarith

private noncomputable def symmBasisElem {d : ℕ} (i j : Fin d) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (Matrix.single i j 1 + Matrix.single j i 1)

private lemma isSymm_symmBasisElem {d : ℕ} (i j : Fin d) : (symmBasisElem i j).IsSymm := by
  change ((1 / 2 : ℝ) • (Matrix.single i j (1 : ℝ) + Matrix.single j i 1))ᵀ =
    (1 / 2 : ℝ) • (Matrix.single i j 1 + Matrix.single j i 1)
  rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_single,
    Matrix.transpose_single, add_comm]

private lemma isSymm_sum_symmBasisElem {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    ∑ i : Fin d, ∑ j : Fin d, A i j • symmBasisElem i j = A := by
  ext p q
  simp only [Matrix.sum_apply, Matrix.smul_apply, symmBasisElem, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  have hsum : ∀ (f : Fin d → Fin d → ℝ),
      (∑ i : Fin d, ∑ j : Fin d, A i j * ((1 / 2 : ℝ) * f i j)) =
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, A i j * f i j := fun f ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [mul_add, Finset.sum_add_distrib, hsum]
  have h1 : (∑ i : Fin d, ∑ j : Fin d, A i j * (if i = p ∧ j = q then (1 : ℝ) else 0)) =
      A p q := by
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ q) h
    · intro i _ hi; refine Finset.sum_eq_zero fun j _ ↦ by simp [hi]
    · intro h; exact absurd (Finset.mem_univ p) h
  have h2 : (∑ i : Fin d, ∑ j : Fin d, A i j * (if j = p ∧ i = q then (1 : ℝ) else 0)) =
      A q p := by
    rw [Finset.sum_eq_single q]
    · rw [Finset.sum_eq_single p]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ p) h
    · intro i _ hi; refine Finset.sum_eq_zero fun j _ ↦ by simp [hi]
    · intro h; exact absurd (Finset.mem_univ q) h
  have hqp : A q p = A p q := congrFun (congrFun hA.eq p) q
  linarith

private lemma IsSymmMatrixNorm.finset_sum_le {d : ℕ} {ι : Type*} {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (h : IsSymmMatrixNorm d ϱ) (s : Finset ι) (f : ι → Matrix (Fin d) (Fin d) ℝ)
    (hf : ∀ k ∈ s, (f k).IsSymm) :
    ϱ (∑ k ∈ s, f k) ≤ ∑ k ∈ s, ϱ (f k) ∧ (∑ k ∈ s, f k).IsSymm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.map_zero, Matrix.isSymm_zero]
  | insert a s ha ih =>
    obtain ⟨hle, hsym⟩ := ih (fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))
    have ha_sym := hf a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨(h.add_le ha_sym hsym).trans (by linarith), ha_sym.add hsym⟩

/-- Closedness of the subspace of real symmetric $d \times d$ matrices. -/
lemma isClosed_isSymm (d : ℕ) : IsClosed { A : Matrix (Fin d) (Fin d) ℝ | A.IsSymm } := by
  have hentry : ∀ i j : Fin d, Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A i j) := fun i j ↦
    (LipschitzWith.of_dist_le_mul (K := 1) fun A B ↦ by
      simpa [dist_eq_norm] using Matrix.norm_apply_le_frobenius_norm (A - B) i j).continuous
  have heq : { A : Matrix (Fin d) (Fin d) ℝ | A.IsSymm } =
      ⋂ (i : Fin d) (j : Fin d), { A | A j i = A i j } := by
    ext A; simp [Matrix.IsSymm, ← Matrix.ext_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq (hentry j i) (hentry i j)

/-- Every symmetric matrix norm is equivalent to the Frobenius norm on symmetric matrices. -/
theorem IsSymmMatrixNorm.equiv_frobenius {d : ℕ} {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (h : IsSymmMatrixNorm d ϱ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ A : Matrix (Fin d) (Fin d) ℝ,
      A.IsSymm → c₁ * ‖A‖ ≤ ϱ A ∧ ϱ A ≤ c₂ * ‖A‖ := by
  let c₂ : ℝ := 1 + ∑ i : Fin d, ∑ j : Fin d, ϱ (symmBasisElem i j)
  have hc₂_pos : 0 < c₂ :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ h.nonneg (isSymm_symmBasisElem i j))
  have hup : ∀ A : Matrix (Fin d) (Fin d) ℝ, A.IsSymm → ϱ A ≤ c₂ * ‖A‖ := fun A hA ↦ by
    conv_lhs => rw [← isSymm_sum_symmBasisElem hA]
    have h1 := (h.finset_sum_le Finset.univ
      (fun i ↦ ∑ j : Fin d, A i j • symmBasisElem i j) fun i _ ↦
        (h.finset_sum_le Finset.univ (fun j ↦ A i j • symmBasisElem i j)
          fun j _ ↦ (isSymm_symmBasisElem i j).smul _).2).1
    calc ϱ (∑ i : Fin d, ∑ j : Fin d, A i j • symmBasisElem i j)
        ≤ ∑ i : Fin d, ϱ (∑ j : Fin d, A i j • symmBasisElem i j) := h1
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, ϱ (A i j • symmBasisElem i j) :=
          Finset.sum_le_sum fun i _ ↦ (h.finset_sum_le Finset.univ _
            fun j _ ↦ (isSymm_symmBasisElem i j).smul _).1
      _ = ∑ i : Fin d, ∑ j : Fin d, |A i j| * ϱ (symmBasisElem i j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            h.map_smul (A i j) (isSymm_symmBasisElem i j)
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, ‖A‖ * ϱ (symmBasisElem i j) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (Matrix.norm_apply_le_frobenius_norm A i j)
              (h.nonneg (isSymm_symmBasisElem i j))
      _ = (∑ i : Fin d, ∑ j : Fin d, ϱ (symmBasisElem i j)) * ‖A‖ := by
          simp_rw [← Finset.mul_sum, mul_comm ‖A‖]
      _ ≤ c₂ * ‖A‖ := mul_le_mul_of_nonneg_right (by dsimp [c₂]; linarith) (norm_nonneg A)
  have hcont : ContinuousOn ϱ { A | A.IsSymm } := by
    refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal c₂) fun A hA B hB ↦ ?_).continuousOn
    rw [Real.dist_eq, Real.coe_toNNReal c₂ hc₂_pos.le, dist_eq_norm]
    exact (h.abs_sub_le hA hB).trans (hup (A - B) (hA.sub hB))
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, one_pos, c₂, hc₂_pos, fun A _ ↦ ⟨?_, hup A (Subsingleton.elim _ _)⟩⟩
    have hAz : A = 0 := Subsingleton.elim A 0
    simp [hAz, h.map_zero]
  · let i₀ : Fin d := ⟨0, hd⟩
    let E₀ : Matrix (Fin d) (Fin d) ℝ := Matrix.single i₀ i₀ 1
    have hE₀_sym : E₀.IsSymm := by ext p q; simp [E₀, Matrix.single_apply, and_comm]
    have hE₀_norm : ‖E₀‖ = 1 := by
      have hsq := (matrixInner_self_eq_norm_sq E₀).symm
      have htr : matrixInner E₀ E₀ = 1 := by
        rw [matrixInner_of_isSymm hE₀_sym]
        simp [E₀, Matrix.trace]
      rw [htr] at hsq
      nlinarith [norm_nonneg E₀]
    let S : Set (Matrix (Fin d) (Fin d) ℝ) := { A | A.IsSymm } ∩ Metric.sphere 0 1
    have hS_comp : IsCompact S := (isCompact_sphere 0 1).inter_left (isClosed_isSymm d)
    have hS_ne : S.Nonempty := ⟨E₀, hE₀_sym, by rw [mem_sphere_zero_iff_norm, hE₀_norm]⟩
    obtain ⟨A₀, ⟨hA₀_sym, hA₀_sph⟩, hmin⟩ :=
      hS_comp.exists_isMinOn hS_ne (hcont.mono inter_subset_left)
    have hA₀_norm : ‖A₀‖ = 1 := mem_sphere_zero_iff_norm.mp hA₀_sph
    have hA₀_ne : A₀ ≠ 0 := fun h0 ↦ by simp [h0] at hA₀_norm
    have hc₁_pos : 0 < ϱ A₀ :=
      lt_of_le_of_ne (h.nonneg hA₀_sym) (fun heq ↦ hA₀_ne (h.eq_zero hA₀_sym heq.symm))
    refine ⟨ϱ A₀, hc₁_pos, c₂, hc₂_pos, fun A hA ↦ ⟨?_, hup A hA⟩⟩
    by_cases hAz : A = 0
    · simp [hAz, h.map_zero]
    · have hAn : 0 < ‖A‖ := norm_pos_iff.mpr hAz
      have hmem : ‖A‖⁻¹ • A ∈ S := ⟨hA.smul _, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hAn.le),
          inv_mul_cancel₀ hAn.ne']⟩
      have hle : ϱ A₀ ≤ ϱ (‖A‖⁻¹ • A) := hmin hmem
      rw [h.map_smul _ hA, abs_of_pos (inv_pos.mpr hAn)] at hle
      rw [mul_comm]
      exact (le_inv_mul_iff₀ hAn).mp hle

/-- Continuity of a symmetric matrix norm on the subspace of symmetric matrices. -/
theorem IsSymmMatrixNorm.continuousOn {d : ℕ} {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (h : IsSymmMatrixNorm d ϱ) : ContinuousOn ϱ { A | A.IsSymm } := by
  obtain ⟨_, _, c₂, hc₂, hbd⟩ := h.equiv_frobenius
  refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal c₂) fun A hA B hB ↦ ?_).continuousOn
  rw [Real.dist_eq, Real.coe_toNNReal c₂ hc₂.le, dist_eq_norm]
  exact (h.abs_sub_le hA hB).trans (hbd (A - B) (hA.sub hB)).2

/-- Orthogonal projection $A \mapsto \frac{1}{2}(A + A^{\mathsf{T}})$ onto symmetric matrices. -/
noncomputable def symmProj {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (A + Aᵀ)

/-- Definitional unfolding of `symmProj`. -/
lemma symmProj_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    symmProj A = (1 / 2 : ℝ) • (A + Aᵀ) := by rfl

/-- Entrywise evaluation of `symmProj`. -/
@[simp, grind =]
lemma symmProj_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    symmProj A i j = (1 / 2 : ℝ) * (A i j + A j i) := by
  simp [symmProj_def]

/-- `symmProj A` is always a symmetric matrix. -/
lemma isSymm_symmProj {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : (symmProj A).IsSymm := by
  change ((1 / 2 : ℝ) • (A + Aᵀ))ᵀ = (1 / 2 : ℝ) • (A + Aᵀ)
  rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

/-- `symmProj` fixes every symmetric matrix. -/
lemma symmProj_of_isSymm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    symmProj A = A := by
  rw [symmProj_def, hA.eq, ← two_smul ℝ A, smul_smul]
  norm_num

/-- Continuity of `symmProj` with respect to the Frobenius norm. -/
lemma continuous_symmProj (d : ℕ) :
    Continuous (symmProj : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun A B ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsub : symmProj A - symmProj B = (1 / 2 : ℝ) • ((A - B) + (A - B)ᵀ) := by
    simp only [symmProj_def]; rw [Matrix.transpose_sub]; module
  rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
  have htr := norm_add_le (A - B) (A - B)ᵀ
  rw [Matrix.frobenius_norm_transpose] at htr
  linarith

/-- Compactness of the symmetric unit ball $\{Q \in \mathcal{S}^{d \times d} : \varrho(Q) \le 1\}$.
-/
theorem IsSymmMatrixNorm.isCompact_unitBall {d : ℕ} {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (h : IsSymmMatrixNorm d ϱ) :
    IsCompact { Q : Matrix (Fin d) (Fin d) ℝ | Q.IsSymm ∧ ϱ Q ≤ 1 } := by
  obtain ⟨c₁, hc₁, _, _, hbd⟩ := h.equiv_frobenius
  have hcont_ext : Continuous (fun Q : Matrix (Fin d) (Fin d) ℝ ↦ ϱ (symmProj Q)) :=
    h.continuousOn.comp_continuous (continuous_symmProj d) fun Q ↦ isSymm_symmProj Q
  have heq : { Q : Matrix (Fin d) (Fin d) ℝ | Q.IsSymm ∧ ϱ Q ≤ 1 } =
      { Q | Q.IsSymm } ∩ { Q | ϱ (symmProj Q) ≤ 1 } := by
    ext Q
    simp only [mem_inter_iff, mem_ofPred_eq, and_congr_right_iff]
    intro hQ
    rw [symmProj_of_isSymm hQ]
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · rw [heq]
    exact (isClosed_isSymm d).inter (isClosed_le hcont_ext continuous_const)
  · refine isBounded_iff_forall_norm_le.mpr ⟨c₁⁻¹, fun Q hQ ↦ ?_⟩
    have h1 : c₁ * ‖Q‖ ≤ 1 := ((hbd Q hQ.1).1).trans hQ.2
    have h2 := (le_inv_mul_iff₀ hc₁).mpr h1
    rwa [mul_one] at h2

/-- Polar $\varrho^0$ of a symmetric matrix functional $\varrho$ on $\mathcal{S}^{d \times d}$:
$\varrho^0(S) = \sup \{ \mathrm{tr}(Q S) : Q \in \mathcal{S}^{d \times d},\; \varrho(Q) \le 1 \}$.
-/
noncomputable def symmPolarNorm {d : ℕ} (ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sSup { r : ℝ | ∃ Q : Matrix (Fin d) (Fin d) ℝ, Q.IsSymm ∧ ϱ Q ≤ 1 ∧ r = (Q * S).trace }

/-- Definitional unfolding of `symmPolarNorm`. -/
lemma symmPolarNorm_def {d : ℕ} (ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    symmPolarNorm ϱ S =
      sSup { r : ℝ | ∃ Q : Matrix (Fin d) (Fin d) ℝ, Q.IsSymm ∧ ϱ Q ≤ 1 ∧ r = (Q * S).trace } := by
  rfl

/-- Attainment of `symmPolarNorm ϱ S` on the compact symmetric $\varrho$-unit ball. -/
theorem IsSymmMatrixNorm.isGreatest_symmPolarNorm {d : ℕ} {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (h : IsSymmMatrixNorm d ϱ) (S : Matrix (Fin d) (Fin d) ℝ) :
    IsGreatest ((fun Q : Matrix (Fin d) (Fin d) ℝ ↦ (Q * S).trace) ''
      { Q | Q.IsSymm ∧ ϱ Q ≤ 1 }) (symmPolarNorm ϱ S) := by
  have hne : ({ Q : Matrix (Fin d) (Fin d) ℝ | Q.IsSymm ∧ ϱ Q ≤ 1 }).Nonempty :=
    ⟨0, Matrix.isSymm_zero, by rw [h.map_zero]; norm_num⟩
  have hcont : Continuous (fun Q : Matrix (Fin d) (Fin d) ℝ ↦ (Q * S).trace) := by
    refine (LipschitzWith.of_dist_le_mul (K := ‖Sᵀ‖₊) fun Q₁ Q₂ ↦ ?_).continuous
    rw [Real.dist_eq, dist_eq_norm, ← Matrix.trace_sub, ← Matrix.sub_mul,
      Matrix.trace_mul_comm]
    have hcs := abs_matrixInner_le_norm_mul Sᵀ (Q₁ - Q₂)
    rw [matrixInner_apply, Matrix.transpose_transpose] at hcs
    simpa [mul_comm] using hcs
  have hK : IsCompact ((fun Q : Matrix (Fin d) (Fin d) ℝ ↦ (Q * S).trace) ''
      { Q | Q.IsSymm ∧ ϱ Q ≤ 1 }) := h.isCompact_unitBall.image hcont
  have himg : { r : ℝ | ∃ Q : Matrix (Fin d) (Fin d) ℝ, Q.IsSymm ∧ ϱ Q ≤ 1 ∧ r = (Q * S).trace } =
      (fun Q : Matrix (Fin d) (Fin d) ℝ ↦ (Q * S).trace) '' { Q | Q.IsSymm ∧ ϱ Q ≤ 1 } := by
    ext r
    simp only [mem_ofPred_eq, mem_image]
    exact ⟨fun ⟨Q, h1, h2, hr⟩ ↦ ⟨Q, ⟨h1, h2⟩, hr.symm⟩,
      fun ⟨Q, ⟨h1, h2⟩, hr⟩ ↦ ⟨Q, h1, h2, hr.symm⟩⟩
  rw [symmPolarNorm_def, himg]
  exact hK.isGreatest_sSup (hne.image _)

/-- Existence of a symmetric unit-ball maximizer realizing `symmPolarNorm ϱ S`. -/
theorem IsSymmMatrixNorm.exists_trace_eq_symmPolarNorm {d : ℕ} {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (h : IsSymmMatrixNorm d ϱ) (S : Matrix (Fin d) (Fin d) ℝ) :
    ∃ Q : Matrix (Fin d) (Fin d) ℝ, Q.IsSymm ∧ ϱ Q ≤ 1 ∧ (Q * S).trace = symmPolarNorm ϱ S := by
  obtain ⟨Q, ⟨hQs, hQ1⟩, htr⟩ := (h.isGreatest_symmPolarNorm S).1
  exact ⟨Q, hQs, hQ1, htr⟩

/-- Fenchel–Young / Cauchy–Schwarz inequality $|\mathrm{tr}(Q S)| \le \varrho(Q) \varrho^0(S)$ for
symmetric $Q$. -/
theorem IsSymmMatrixNorm.abs_trace_mul_le_mul_symmPolarNorm {d : ℕ}
    {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ} (h : IsSymmMatrixNorm d ϱ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm) (S : Matrix (Fin d) (Fin d) ℝ) :
    |(Q * S).trace| ≤ ϱ Q * symmPolarNorm ϱ S := by
  have hle_unit : ∀ P : Matrix (Fin d) (Fin d) ℝ, P.IsSymm → ϱ P ≤ 1 →
      (P * S).trace ≤ symmPolarNorm ϱ S := fun P hPs hP1 ↦
    (h.isGreatest_symmPolarNorm S).2 ⟨P, ⟨hPs, hP1⟩, rfl⟩
  rcases eq_or_lt_of_le (h.nonneg hQ) with h0 | hpos
  · have hQz : Q = 0 := h.eq_zero hQ h0.symm
    subst hQz
    simp [h.map_zero]
  · refine abs_le.mpr ⟨?_, ?_⟩
    · have h1 := hle_unit ((-(ϱ Q)⁻¹) • Q) (hQ.smul _) (by
        rw [h.map_smul _ hQ, abs_neg, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne'])
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
      have h3 : ϱ Q * (-(ϱ Q)⁻¹ * (Q * S).trace) = -(Q * S).trace := by field_simp [hpos.ne']
      linarith
    · have h1 := hle_unit ((ϱ Q)⁻¹ • Q) (hQ.smul _) (by
        rw [h.map_smul _ hQ, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne'])
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
      have h3 : ϱ Q * ((ϱ Q)⁻¹ * (Q * S).trace) = (Q * S).trace := by field_simp [hpos.ne']
      linarith

/-- One-sided Fenchel–Young trace bound $\mathrm{tr}(Q S) \le \varrho(Q) \varrho^0(S)$. -/
theorem IsSymmMatrixNorm.trace_mul_le_mul_symmPolarNorm {d : ℕ}
    {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ} (h : IsSymmMatrixNorm d ϱ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm) (S : Matrix (Fin d) (Fin d) ℝ) :
    (Q * S).trace ≤ ϱ Q * symmPolarNorm ϱ S :=
  (le_abs_self _).trans (h.abs_trace_mul_le_mul_symmPolarNorm hQ S)

/-- The polar `symmPolarNorm ϱ` of a symmetric matrix norm is again a symmetric matrix norm. -/
theorem IsSymmMatrixNorm.symmPolarNorm {d : ℕ} {ϱ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (h : IsSymmMatrixNorm d ϱ) :
    IsSymmMatrixNorm d (Papers.arxiv_2412_00516.symmPolarNorm ϱ) := by
  obtain ⟨_, _, c₂, hc₂, hbd⟩ := h.equiv_frobenius
  have hle_unit : ∀ (S P : Matrix (Fin d) (Fin d) ℝ), P.IsSymm → ϱ P ≤ 1 →
      (P * S).trace ≤ Papers.arxiv_2412_00516.symmPolarNorm ϱ S := fun S P hPs hP1 ↦
    (h.isGreatest_symmPolarNorm S).2 ⟨P, ⟨hPs, hP1⟩, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨Q, _, _, htr⟩ := h.exists_trace_eq_symmPolarNorm 0
    rw [← htr]; simp
  · intro A _
    simpa using hle_unit A 0 Matrix.isSymm_zero (by rw [h.map_zero]; norm_num)
  · intro A hA h0
    by_contra hAne
    have hAn : 0 < ‖A‖ := norm_pos_iff.mpr hAne
    let Q : Matrix (Fin d) (Fin d) ℝ := (c₂ * ‖A‖)⁻¹ • A
    have hQ1 : ϱ Q ≤ 1 := by
      rw [h.map_smul _ hA, abs_of_pos (inv_pos.mpr (mul_pos hc₂ hAn))]
      exact (inv_mul_le_iff₀ (mul_pos hc₂ hAn)).mpr ((hbd A hA).2.trans_eq (mul_one _).symm)
    have hle := hle_unit A Q (hA.smul _) hQ1
    have htr : (Q * A).trace = c₂⁻¹ * ‖A‖ := by
      dsimp [Q]
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← matrixInner_of_isSymm hA A,
        matrixInner_self_eq_norm_sq]
      field_simp [hc₂.ne', hAn.ne']
    rw [htr, h0] at hle
    linarith [mul_pos (inv_pos.mpr hc₂) hAn]
  · intro c A _
    rcases eq_or_ne c 0 with rfl | hc
    · simp only [zero_smul, abs_zero, zero_mul]
      obtain ⟨Q, _, _, htr⟩ := h.exists_trace_eq_symmPolarNorm 0
      rw [← htr]; simp
    · let sgn : ℝ := if 0 < c then 1 else -1
      have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      have hsgn_mul : sgn * c = |c| := by
        dsimp [sgn]; split_ifs with hp
        · rw [one_mul, abs_of_pos hp]
        · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) hc)]
      refine le_antisymm ?_ ?_
      · obtain ⟨Q, hQs, hQ1, htr⟩ := h.exists_trace_eq_symmPolarNorm (c • A)
        rw [← htr, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        have h1 := hle_unit A (sgn • Q) (hQs.smul _) (by
          rwa [h.map_smul _ hQs, hsgn_abs, one_mul])
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
        have h3 : |c| * (sgn * (Q * A).trace) = c * (Q * A).trace := by
          rw [← mul_assoc, ← hsgn_mul]
          dsimp [sgn]; split_ifs <;> ring
        linarith
      · obtain ⟨Q, hQs, hQ1, htr⟩ := h.exists_trace_eq_symmPolarNorm A
        have h1 := hle_unit (c • A) (sgn • Q) (hQs.smul _) (by
          rwa [h.map_smul _ hQs, hsgn_abs, one_mul])
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
          smul_eq_mul, smul_eq_mul, ← mul_assoc, hsgn_mul, htr] at h1
        exact h1
  · intro A B _ _
    obtain ⟨Q, hQs, hQ1, htr⟩ := h.exists_trace_eq_symmPolarNorm (A + B)
    rw [← htr, Matrix.mul_add, Matrix.trace_add]
    exact add_le_add (hle_unit A Q hQs hQ1) (hle_unit B Q hQs hQ1)

/-- Euclidean operator norm $\varrho_{\mathrm{op}}(Q) = \|Q\|_{\ell^2 \to \ell^2}$ on real
$d \times d$ matrices. -/
noncomputable def spectralSymmNorm {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q‖

/-- Definitional unfolding of `spectralSymmNorm`. -/
lemma spectralSymmNorm_def {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) :
    spectralSymmNorm Q = ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q‖ := by rfl

/-- Pointwise evaluation of `spectralSymmNorm`. -/
@[simp, grind =]
lemma spectralSymmNorm_apply {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) :
    spectralSymmNorm Q = ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q‖ := by rfl

/-- The spectral norm `spectralSymmNorm` satisfies `IsSymmMatrixNorm`. -/
theorem isSymmMatrixNorm_spectralSymmNorm (d : ℕ) :
    IsSymmMatrixNorm d spectralSymmNorm := by
  refine ⟨by simp [spectralSymmNorm], fun A _ ↦ norm_nonneg _, fun A _ h0 ↦ ?_,
    fun c A _ ↦ by simp [spectralSymmNorm, norm_smul],
    fun A B _ _ ↦ by simp only [spectralSymmNorm, map_add]; exact norm_add_le _ _⟩
  have hclm : Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A = 0 := norm_eq_zero.mp h0
  exact (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).injective (hclm.trans (map_zero _).symm)

/-- Symmetric matrices in the unit ball of `spectralSymmNorm` coincide with the Loewner interval
`Set.Icc (-1) 1`. -/
theorem isSymm_and_spectralSymmNorm_le_one_iff_mem_Icc {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} :
    (Q.IsSymm ∧ spectralSymmNorm Q ≤ 1) ↔ Q ∈ Set.Icc (-1 : Matrix (Fin d) (Fin d) ℝ) 1 := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.mem_Icc_neg_one_one_iff_isSymm_l2_opNorm_le_one, spectralSymmNorm_apply,
    Matrix.l2_opNorm_toEuclideanCLM]

/-- On symmetric matrices, the polar of `spectralSymmNorm` equals the Schatten-1 nuclear norm
`Matrix.nuclearNorm`. -/
theorem symmPolarNorm_spectralSymmNorm {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) :
    symmPolarNorm spectralSymmNorm S = Matrix.nuclearNorm S := by
  have himg : { r : ℝ | ∃ Q : Matrix (Fin d) (Fin d) ℝ,
      Q.IsSymm ∧ spectralSymmNorm Q ≤ 1 ∧ r = (Q * S).trace } =
      (fun Q : Matrix (Fin d) (Fin d) ℝ ↦ (Q * S).trace) ''
        Set.Icc (-1 : Matrix (Fin d) (Fin d) ℝ) 1 := by
    ext r
    simp only [mem_ofPred_eq, mem_image]
    refine ⟨fun ⟨Q, hQs, hQ1, hr⟩ ↦
      ⟨Q, isSymm_and_spectralSymmNorm_le_one_iff_mem_Icc.mp ⟨hQs, hQ1⟩, hr.symm⟩,
      fun ⟨Q, hQ, hr⟩ ↦
        let ⟨hQs, hQ1⟩ := isSymm_and_spectralSymmNorm_le_one_iff_mem_Icc.mpr hQ
        ⟨Q, hQs, hQ1, hr.symm⟩⟩
  rw [symmPolarNorm_def, himg]
  exact hS.isGreatest_trace_mul_symmContractions.csSup_eq

/-- `Matrix.nuclearNorm` satisfies `IsSymmMatrixNorm`. -/
theorem isSymmMatrixNorm_nuclearNorm (d : ℕ) :
    IsSymmMatrixNorm d (Matrix.nuclearNorm : Matrix (Fin d) (Fin d) ℝ → ℝ) := by
  have hpol := (isSymmMatrixNorm_spectralSymmNorm d).symmPolarNorm
  refine ⟨Matrix.nuclearNorm_zero, fun A _ ↦ Matrix.nuclearNorm_nonneg A,
    fun A hA h0 ↦ hpol.eq_zero hA ((symmPolarNorm_spectralSymmNorm hA).trans h0),
    fun c A _ ↦ Matrix.nuclearNorm_smul c A,
    fun A B _ _ ↦ Matrix.nuclearNorm_add_le A B⟩

end SymmetricMatrixNorms

/-! ### 2. Moreau–Fenchel Duality at the Origin on Normed Spaces -/

section MoreauFenchelDuality

private lemma neg_apply_zero_le_fenchelConjugate {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (h : X → EReal) (xstar : StrongDual ℝ X) :
    -h 0 ≤ TauCeti.fenchelConjugate (topDualPairing ℝ X).flip h xstar := by
  rw [TauCeti.fenchelConjugate_apply]
  simpa using le_iSup (fun x : X ↦ (((topDualPairing ℝ X).flip x xstar : ℝ) : EReal) - h x) 0

private lemma lipschitz_at_zero_of_bddAbove_closedBall {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {h : X → EReal} (hh_conv : Convex ℝ { p : X × ℝ | h p.1 ≤ p.2 })
    (hh_bot : ∀ x, h x ≠ ⊥) {r : ℝ} (hr : 0 < r) {M : ℝ}
    (hbdd : ∀ x ∈ Metric.closedBall (0 : X) r, h x ≤ (M : EReal)) :
    ∀ x ∈ Metric.closedBall (0 : X) r,
      |(h x).toReal - (h 0).toReal| ≤ ((M - (h 0).toReal) / r) * ‖x‖ := by
  have hne_top : ∀ y ∈ Metric.closedBall (0 : X) r, h y ≠ ⊤ := fun y hy ↦
    ne_top_of_le_ne_top (EReal.coe_ne_top M) (hbdd y hy)
  have hle_M : ∀ y ∈ Metric.closedBall (0 : X) r, (h y).toReal ≤ M := fun y hy ↦ by
    simpa using EReal.toReal_le_toReal (hbdd y hy) (hh_bot y) (EReal.coe_ne_top M)
  have h0_mem : (0 : X) ∈ Metric.closedBall (0 : X) r := mem_closedBall_self hr.le
  have hv₀_le : (h 0).toReal ≤ M := hle_M 0 h0_mem
  have hconv := TauCeti.convexOn_toReal hh_conv hh_bot
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0; simp
  · have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hnx_le : ‖x‖ ≤ r := by simpa [mem_closedBall_zero_iff] using hx
    let t : ℝ := ‖x‖ / r
    have ht_pos : 0 < t := div_pos hnx_pos hr
    have ht_le : t ≤ 1 := (div_le_one hr).mpr hnx_le
    let y : X := (r / ‖x‖) • x
    have hy_mem : y ∈ Metric.closedBall (0 : X) r := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_pos hr hnx_pos).le,
        div_mul_cancel₀ r hnx_pos.ne']
    have hny_mem : -y ∈ Metric.closedBall (0 : X) r := by
      rwa [mem_closedBall_zero_iff, norm_neg, ← mem_closedBall_zero_iff]
    have hty : t • y = x := by
      dsimp [t, y]
      rw [smul_smul, show ‖x‖ / r * (r / ‖x‖) = 1 by field_simp [hnx_pos.ne', hr.ne'], one_smul]
    have hup : (h x).toReal - (h 0).toReal ≤ t * (M - (h 0).toReal) := by
      have hcomb : (1 - t) • (0 : X) + t • y = x := by rw [smul_zero, zero_add, hty]
      have hj := hconv.2 (hne_top 0 h0_mem) (hne_top y hy_mem)
        (sub_nonneg.mpr ht_le) ht_pos.le (sub_add_cancel 1 t)
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hj
      have hyM := hle_M y hy_mem
      nlinarith
    have hlo : (h 0).toReal - (h x).toReal ≤ t * (M - (h 0).toReal) := by
      have h1t_pos : 0 < 1 + t := by linarith
      have hcomb : (1 / (1 + t)) • x + (t / (1 + t)) • (-y) = 0 := by
        have hsy : (t / (1 + t)) • y = (1 / (1 + t)) • x := by
          rw [show t / (1 + t) = (1 / (1 + t)) * t by ring, mul_smul, hty]
        rw [smul_neg, hsy, add_neg_cancel]
      have hj := hconv.2 (hne_top x hx) (hne_top (-y) hny_mem)
        (div_nonneg zero_le_one h1t_pos.le) (div_nonneg ht_pos.le h1t_pos.le)
        (by field_simp [h1t_pos.ne'])
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hj
      have hmul := mul_le_mul_of_nonneg_left hj h1t_pos.le
      have hsimp : (1 + t) * (1 / (1 + t) * (h x).toReal + t / (1 + t) * (h (-y)).toReal) =
          (h x).toReal + t * (h (-y)).toReal := by field_simp [h1t_pos.ne']
      rw [hsimp] at hmul
      have hnyM := hle_M (-y) hny_mem
      nlinarith
    have hrhs : t * (M - (h 0).toReal) = ((M - (h 0).toReal) / r) * ‖x‖ := by
      dsimp [t]; ring
    exact abs_sub_le_iff.mpr ⟨hrhs ▸ hup, hrhs ▸ hlo⟩

/-- **Moreau–Fenchel duality at the origin**: if a convex functional
$h : X \to \mathbb{R} \cup \{+\infty\}$ on a real normed space is bounded above by
$M \in \mathbb{R}$ on a closed ball of radius $r > 0$ around $0$, then:
(i) $h$ is finite and continuous at $0$, while $h^*$ satisfies the linear coercivity lower bound
$h^*(x^*) \ge r \|x^*\| - M$ and attains its global minimum on $X^*$;
(ii) $h(0) = h^{**}(0) = -\min_{X^*} h^*$. -/
theorem moreau_fenchel_duality_at_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {h : X → EReal} (hh_conv : Convex ℝ { p : X × ℝ | h p.1 ≤ p.2 })
    (hh_bot : ∀ x, h x ≠ ⊥) {r : ℝ} (hr : 0 < r) {M : ℝ}
    (hbdd : ∀ x ∈ Metric.closedBall (0 : X) r, h x ≤ (M : EReal)) :
    (∃ v₀ : ℝ, h 0 = (v₀ : EReal) ∧ Tendsto (fun x ↦ (h x).toReal) (𝓝 0) (𝓝 v₀)) ∧
      ContinuousAt h 0 ∧
      (∀ xstar : StrongDual ℝ X,
        ((r * ‖xstar‖ - M : ℝ) : EReal) ≤
          TauCeti.fenchelConjugate (topDualPairing ℝ X).flip h xstar) ∧
      (∃ xstar₀ : StrongDual ℝ X,
        IsLeast (Set.range (TauCeti.fenchelConjugate (topDualPairing ℝ X).flip h))
          (TauCeti.fenchelConjugate (topDualPairing ℝ X).flip h xstar₀) ∧
          TauCeti.fenchelConjugate (topDualPairing ℝ X).flip h xstar₀ = -h 0) ∧
      h 0 = TauCeti.fenchelConjugate (topDualPairing ℝ X)
        (TauCeti.fenchelConjugate (topDualPairing ℝ X).flip h) 0 ∧
      h 0 = -⨅ xstar : StrongDual ℝ X,
        TauCeti.fenchelConjugate (topDualPairing ℝ X).flip h xstar := by
  have h0_mem : (0 : X) ∈ Metric.closedBall (0 : X) r := mem_closedBall_self hr.le
  have hh0_top : h 0 ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top M) (hbdd 0 h0_mem)
  let v₀ : ℝ := (h 0).toReal
  have hh0_coe : h 0 = (v₀ : EReal) := (EReal.coe_toReal hh0_top (hh_bot 0)).symm
  have hlip := lipschitz_at_zero_of_bddAbove_closedBall hh_conv hh_bot hr hbdd
  have htend_real : Tendsto (fun x : X ↦ (h x).toReal) (𝓝 0) (𝓝 v₀) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let C : ℝ := (M - v₀) / r + 1
    have hC_pos : 0 < C := by
      have hv₀_le : v₀ ≤ M := by
        simpa [v₀] using EReal.toReal_le_toReal (hbdd 0 h0_mem) (hh_bot 0) (EReal.coe_ne_top M)
      have hnn : 0 ≤ (M - v₀) / r := div_nonneg (sub_nonneg.mpr hv₀_le) hr.le
      dsimp [C]; linarith
    let δ : ℝ := min r (ε / C)
    have hδ_pos : 0 < δ := lt_min hr (div_pos hε hC_pos)
    filter_upwards [Metric.ball_mem_nhds (0 : X) hδ_pos] with x hx
    rw [mem_ball_zero_iff] at hx
    have hx_cb : x ∈ Metric.closedBall (0 : X) r :=
      mem_closedBall_zero_iff.mpr (hx.le.trans (min_le_left _ _))
    rw [Real.dist_eq]
    calc |(h x).toReal - v₀|
        ≤ ((M - v₀) / r) * ‖x‖ := hlip x hx_cb
      _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg x)
      _ < C * (ε / C) := mul_lt_mul_of_pos_left (hx.trans_le (min_le_right _ _)) hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  have hcont_at : ContinuousAt h 0 := by
    have hev : (fun x : X ↦ ((h x).toReal : EReal)) =ᶠ[𝓝 0] h := by
      filter_upwards [Metric.closedBall_mem_nhds (0 : X) hr] with x hx
      exact EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top M) (hbdd x hx)) (hh_bot x)
    rw [ContinuousAt, hh0_coe]
    exact ((continuous_coe_real_ereal.tendsto v₀).comp htend_real).congr' hev
  let B := (topDualPairing ℝ X).flip
  have hcoerc : ∀ xstar : StrongDual ℝ X,
      ((r * ‖xstar‖ - M : ℝ) : EReal) ≤ TauCeti.fenchelConjugate B h xstar := fun xstar ↦ by
    rcases eq_or_ne (TauCeti.fenchelConjugate B h xstar) ⊤ with htop | hntop
    · rw [htop]; exact le_top
    · have hnbot : TauCeti.fenchelConjugate B h xstar ≠ ⊥ :=
        TauCeti.fenchelConjugate_ne_bot B hh0_top xstar
      let w : ℝ := (TauCeti.fenchelConjugate B h xstar).toReal
      have hw_coe : TauCeti.fenchelConjugate B h xstar = (w : EReal) :=
        (EReal.coe_toReal hntop hnbot).symm
      have hpt : ∀ y ∈ Metric.closedBall (0 : X) r, xstar y - M ≤ w := fun y hy ↦ by
        have hhy_top : h y ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top M) (hbdd y hy)
        have hhy_le : (h y).toReal ≤ M := by
          simpa using EReal.toReal_le_toReal (hbdd y hy) (hh_bot y) (EReal.coe_ne_top M)
        have hle_sup : ((xstar y - (h y).toReal : ℝ) : EReal) ≤ (w : EReal) := by
          rw [EReal.coe_sub, EReal.coe_toReal hhy_top (hh_bot y), ← hw_coe,
            TauCeti.fenchelConjugate_apply]
          exact le_iSup (fun x : X ↦ ((B x xstar : ℝ) : EReal) - h x) y
        have hreal : xstar y - (h y).toReal ≤ w := EReal.coe_le_coe_iff.mp hle_sup
        linarith
      have h0w : 0 ≤ (w + M) / r :=
        div_nonneg (by have := hpt 0 h0_mem; simp at this; linarith) hr.le
      have hop : ‖xstar‖ ≤ (w + M) / r := by
        refine (ContinuousLinearMap.opNorm_le_iff h0w).mpr fun x ↦ ?_
        by_cases hx0 : x = 0
        · subst hx0; simp
        · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          let u : X := (r / ‖x‖) • x
          have hu_cb : u ∈ Metric.closedBall (0 : X) r := by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_pos hr hnx).le,
              div_mul_cancel₀ r hnx.ne']
          have hnu_cb : -u ∈ Metric.closedBall (0 : X) r := by
            rwa [mem_closedBall_zero_iff, norm_neg, ← mem_closedBall_zero_iff]
          have h1 := hpt u hu_cb
          have h2 := hpt (-u) hnu_cb
          simp only [u, map_neg, map_smul, smul_eq_mul] at h1 h2
          have habs : (r / ‖x‖) * |xstar x| ≤ w + M := by
            have hd_pos : 0 < r / ‖x‖ := div_pos hr hnx
            rw [← abs_of_pos hd_pos, ← abs_mul]
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          rw [Real.norm_eq_abs]
          have hmul := mul_le_mul_of_nonneg_right habs (div_nonneg hnx.le hr.le)
          have hlhs : (r / ‖x‖) * |xstar x| * (‖x‖ / r) = |xstar x| := by
            field_simp [hr.ne', hnx.ne']
          rw [hlhs] at hmul
          exact hmul.trans_eq (by ring)
      rw [hw_coe, EReal.coe_le_coe_iff]
      have hmul := (le_div_iff₀ hr).mp hop
      linarith
  let f0 : X → EReal := TauCeti.erealIndicator ({0} : Set X)
  have hf0_conv : Convex ℝ { p : X × ℝ | f0 p.1 ≤ p.2 } :=
    TauCeti.convex_epigraph_erealIndicator_iff.mpr (convex_singleton 0)
  have hf0_bot : ∀ x, f0 x ≠ ⊥ := fun x ↦ by
    by_cases hx : x = 0
    · simp [f0, hx]
    · simp [f0, TauCeti.erealIndicator_of_notMem (show x ∉ ({0} : Set X) by simpa using hx)]
  have hinf_eq : (⨅ x : X, (f0 x + h x)) = h 0 := by
    refine le_antisymm ?_ (le_iInf fun x ↦ ?_)
    · simpa [f0] using iInf_le (fun x : X ↦ f0 x + h x) 0
    · by_cases hx : x = 0
      · subst hx; simp [f0]
      · rw [show f0 x = ⊤ from TauCeti.erealIndicator_of_notMem (by simpa using hx),
          EReal.top_add_of_ne_bot (hh_bot x)]
        exact le_top
  have hqual : ∃ x₀ : X, f0 x₀ ≠ ⊤ ∧ h x₀ ≠ ⊤ ∧ ∃ C : ℝ, ∀ᶠ w in 𝓝 x₀, h w ≤ C :=
    ⟨0, by simp [f0], hh0_top, M,
      Filter.eventually_of_mem (Metric.closedBall_mem_nhds 0 hr) hbdd⟩
  obtain ⟨_, ⟨ψ, _, _, hgap⟩, -⟩ :=
    TauCeti.fenchel_rockafellar_duality_id hf0_conv hh_conv hf0_bot hh_bot hqual
      (hinf_eq ▸ hh_bot 0)
  rw [hinf_eq, TauCeti.fenchelConjugate_erealIndicator_zero, neg_zero, zero_sub] at hgap
  let xstar₀ : StrongDual ℝ X := -ψ
  have hxstar₀_eq : TauCeti.fenchelConjugate B h xstar₀ = -h 0 := by
    rw [show -h 0 = -(-TauCeti.fenchelConjugate B h xstar₀) by rw [← hgap], neg_neg]
  have hisLeast : IsLeast (Set.range (TauCeti.fenchelConjugate B h))
      (TauCeti.fenchelConjugate B h xstar₀) := by
    refine ⟨⟨xstar₀, rfl⟩, ?_⟩
    rintro _ ⟨xstar, rfl⟩
    rw [hxstar₀_eq]
    exact neg_apply_zero_le_fenchelConjugate h xstar
  have hiInf_eq : (⨅ xstar : StrongDual ℝ X, TauCeti.fenchelConjugate B h xstar) = -h 0 :=
    le_antisymm
      (hxstar₀_eq ▸ iInf_le (TauCeti.fenchelConjugate B h) xstar₀)
      (le_iInf fun xstar ↦ neg_apply_zero_le_fenchelConjugate h xstar)
  have hbiconj_eq :
      h 0 = TauCeti.fenchelConjugate (topDualPairing ℝ X) (TauCeti.fenchelConjugate B h) 0 := by
    rw [TauCeti.fenchelConjugate_apply]
    simp only [map_zero, EReal.coe_zero, zero_sub]
    refine le_antisymm ?_ (iSup_le fun xstar ↦ ?_)
    · have h0 := le_iSup
        (fun xstar : StrongDual ℝ X ↦ -TauCeti.fenchelConjugate B h xstar) xstar₀
      rwa [hxstar₀_eq, neg_neg] at h0
    · simpa only [neg_neg] using
        EReal.neg_le_neg_iff.mpr (neg_apply_zero_le_fenchelConjugate h xstar)
  exact ⟨⟨v₀, hh0_coe, htend_real⟩, hcont_at, hcoerc, ⟨xstar₀, hisLeast, hxstar₀_eq⟩,
    hbiconj_eq, by rw [hiInf_eq, neg_neg]⟩

/-- Variant of `moreau_fenchel_duality_at_zero` phrased directly under the supremum hypothesis
$\sup_{\|x\| \le r} h(x) < +\infty$. -/
theorem moreau_fenchel_duality_at_zero_of_iSup_lt_top {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {h : X → EReal} (hh_conv : Convex ℝ { p : X × ℝ | h p.1 ≤ p.2 })
    (hh_bot : ∀ x, h x ≠ ⊥) {r : ℝ} (hr : 0 < r)
    (hsup : (⨆ x ∈ Metric.closedBall (0 : X) r, h x) < ⊤) :
    (∃ v₀ : ℝ, h 0 = (v₀ : EReal) ∧ Tendsto (fun x ↦ (h x).toReal) (𝓝 0) (𝓝 v₀)) ∧
      ContinuousAt h 0 ∧
      (∃ xstar₀ : StrongDual ℝ X,
        IsLeast (Set.range (TauCeti.fenchelConjugate (topDualPairing ℝ X).flip h))
          (TauCeti.fenchelConjugate (topDualPairing ℝ X).flip h xstar₀) ∧
          TauCeti.fenchelConjugate (topDualPairing ℝ X).flip h xstar₀ = -h 0) ∧
      h 0 = TauCeti.fenchelConjugate (topDualPairing ℝ X)
        (TauCeti.fenchelConjugate (topDualPairing ℝ X).flip h) 0 ∧
      h 0 = -⨅ xstar : StrongDual ℝ X,
        TauCeti.fenchelConjugate (topDualPairing ℝ X).flip h xstar := by
  let S : EReal := ⨆ x ∈ Metric.closedBall (0 : X) r, h x
  have h0_le : h 0 ≤ S :=
    le_biSup h (mem_closedBall_self hr.le)
  have hS_bot : S ≠ ⊥ := fun hb ↦ hh_bot 0 (le_bot_iff.mp (hb ▸ h0_le))
  have hS_coe : S = (S.toReal : EReal) := (EReal.coe_toReal hsup.ne hS_bot).symm
  have hbdd : ∀ x ∈ Metric.closedBall (0 : X) r, h x ≤ (S.toReal : EReal) := fun x hx ↦
    hS_coe ▸ le_biSup h hx
  obtain ⟨h1, h2, _, h4, h5, h6⟩ := moreau_fenchel_duality_at_zero hh_conv hh_bot hr hbdd
  exact ⟨h1, h2, h4, h5, h6⟩

end MoreauFenchelDuality

end Papers.arxiv_2412_00516
