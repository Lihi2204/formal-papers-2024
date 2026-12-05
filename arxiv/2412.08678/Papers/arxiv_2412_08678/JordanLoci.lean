

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, "A Picard
   little theorem for entire functions of matrices", arXiv:2412.08678,
   https://arxiv.org/abs/2412.08678, DOI: https://doi.org/10.4171/EM/562. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
public import PaperLib.LinearAlgebra.JordanNormalForm.SuperdiagonalSimilarity
public import Mathlib.Analysis.Complex.Basic

import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Eigenvalue and Non-Trivial Jordan Loci (`E_a` and `S_a`)

This module defines the paper-specific matrix loci `E_a` (`eigenvalueMatrixSet`) and `S_a`
(`nonTrivialJordanSet`) inside `namespace Papers.arxiv_2412_08678` and establishes their
invariance, Jordan-normal-form, and generalized-eigenspace characterizations directly atop
`PaperLib.LinearAlgebra.JordanNormalForm`:

1. `eigenvalueMatrixSet n a` (`E_a`): matrices `A : Matrix (Fin n) (Fin n) ℂ` with
   `(A - a • 1).det = 0`, equivalent to `Module.End.HasEigenvalue (Matrix.toLin' A) a`.
2. `nonTrivialJordanSet n a` (`S_a`): matrices `A : Matrix (Fin n) (Fin n) ℂ` with
   `LinearMap.ker (Matrix.toLin' (A - a • 1)) < LinearMap.ker (Matrix.toLin' (A - a • 1) ^ n)`,
   equivalent to `eigenspace (Matrix.toLin' A) a < maxGenEigenspace (Matrix.toLin' A) a` and to the
   existence of an `a`-Jordan block of size at least `2` in `Matrix.jordanNormalMatrix`.
3. `eigenspace_lt_top_not_mem_nonTrivialJordanSet_counterexample`: witnesses that `diag(0, 1)` has
   a proper `0`-eigenspace in `ℂ^2` while lying outside `S_0` (`README.md#formalization-notes` #2).
-/

public section

namespace Papers.arxiv_2412_08678

section JordanLoci

/-- The eigenvalue locus `E_a` of `n × n` complex matrices `A` for which `a : ℂ` is an eigenvalue,
defined by `(A - a • 1).det = 0`. -/
def eigenvalueMatrixSet (n : ℕ) (a : ℂ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | (A - a • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0}

/-- Definitional expansion of `eigenvalueMatrixSet`. -/
theorem eigenvalueMatrixSet_def (n : ℕ) (a : ℂ) :
    eigenvalueMatrixSet n a = {A | (A - a • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0} := by
  rfl

/-- Membership characterization for `eigenvalueMatrixSet`. -/
@[simp, grind =]
theorem mem_eigenvalueMatrixSet_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {a : ℂ} :
    A ∈ eigenvalueMatrixSet n a ↔ (A - a • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0 := by
  rfl

/-- `eigenvalueMatrixSet n a` is invariant under `Matrix.IsSimilar`. -/
theorem isSimilar_mem_eigenvalueMatrixSet_iff {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (h : Matrix.IsSimilar A B) (a : ℂ) :
    A ∈ eigenvalueMatrixSet n a ↔ B ∈ eigenvalueMatrixSet n a := by
  have hdet := (h.sub_algebraMap a).det_eq
  rw [Algebra.algebraMap_eq_smul_one] at hdet
  simp only [mem_eigenvalueMatrixSet_iff, hdet]

/-- Conjugation by `P ∈ GL_n(ℂ)` preserves membership in `eigenvalueMatrixSet n a`. -/
theorem conj_mem_eigenvalueMatrixSet_iff {n : ℕ} (P : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (A : Matrix (Fin n) (Fin n) ℂ) (a : ℂ) :
    (↑P⁻¹ : Matrix (Fin n) (Fin n) ℂ) * A * (P : Matrix (Fin n) (Fin n) ℂ) ∈
        eigenvalueMatrixSet n a ↔
      A ∈ eigenvalueMatrixSet n a :=
  (isSimilar_mem_eigenvalueMatrixSet_iff (Matrix.isSimilar_iff.mpr ⟨P⁻¹, rfl⟩) a).symm

/-- `A ∈ eigenvalueMatrixSet n a` if and only if `a` is an eigenvalue of `Matrix.toLin' A`. -/
theorem mem_eigenvalueMatrixSet_iff_hasEigenvalue {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {a : ℂ} :
    A ∈ eigenvalueMatrixSet n a ↔ Module.End.HasEigenvalue (Matrix.toLin' A) a := by
  rw [mem_eigenvalueMatrixSet_iff, Module.End.hasEigenvalue_iff, Module.End.eigenspace_def]
  have hsub : Matrix.toLin' A - a • (1 : Module.End ℂ (Fin n → ℂ)) =
      Matrix.toLin' (A - a • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [map_sub, map_smul, Matrix.toLin'_one]
    rfl
  rw [hsub, ← LinearMap.det_toLin' (A - a • (1 : Matrix (Fin n) (Fin n) ℂ)),
    LinearMap.det_eq_zero_iff_ker_ne_bot]

/-- The non-trivial Jordan locus `S_a` of `n × n` complex matrices `A` whose Jordan form has at
least one Jordan block of size `≥ 2` for eigenvalue `a`. -/
def nonTrivialJordanSet (n : ℕ) (a : ℂ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | LinearMap.ker (Matrix.toLin' (A - a • (1 : Matrix (Fin n) (Fin n) ℂ))) <
    LinearMap.ker (Matrix.toLin' (A - a • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ n)}

/-- Definitional expansion of `nonTrivialJordanSet`. -/
theorem nonTrivialJordanSet_def (n : ℕ) (a : ℂ) :
    nonTrivialJordanSet n a =
      {A | LinearMap.ker (Matrix.toLin' (A - a • (1 : Matrix (Fin n) (Fin n) ℂ))) <
        LinearMap.ker (Matrix.toLin' (A - a • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ n)} := by
  rfl

/-- Membership characterization for `nonTrivialJordanSet`. -/
theorem mem_nonTrivialJordanSet_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {a : ℂ} :
    A ∈ nonTrivialJordanSet n a ↔
      LinearMap.ker (Matrix.toLin' (A - a • (1 : Matrix (Fin n) (Fin n) ℂ))) <
        LinearMap.ker (Matrix.toLin' (A - a • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ n) := by
  rfl

private lemma ker_toLin'_le_ker_toLin'_pow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    LinearMap.ker (Matrix.toLin' M) ≤ LinearMap.ker (Matrix.toLin' M ^ n) := by
  cases n with
  | zero =>
    intro v _
    exact Subsingleton.elim _ _
  | succ k =>
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [pow_succ, mul_apply_eq_comp, hv, map_zero]

/-- `A ∈ nonTrivialJordanSet n a` if and only if
`finrank ℂ (ker (A - a • 1)) < finrank ℂ (ker ((A - a • 1) ^ n))`. -/
theorem mem_nonTrivialJordanSet_iff_finrank_lt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {a : ℂ} :
    A ∈ nonTrivialJordanSet n a ↔
      Module.finrank ℂ (LinearMap.ker (A - a • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin) <
        Module.finrank ℂ
          (LinearMap.ker ((A - a • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ n).mulVecLin) := by
  have h1 : (A - a • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin =
      Matrix.toLin' (A - a • (1 : Matrix (Fin n) (Fin n) ℂ)) := rfl
  have hn : ((A - a • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ n).mulVecLin =
      Matrix.toLin' (A - a • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ n := by
    rw [← Matrix.toLin'_pow]
    rfl
  rw [mem_nonTrivialJordanSet_iff, h1, hn]
  refine ⟨Submodule.finrank_lt_finrank_of_lt, fun hlt ↦ ?_⟩
  exact lt_of_le_of_ne (ker_toLin'_le_ker_toLin'_pow _) fun heq ↦
    hlt.ne (congrArg (fun S : Submodule ℂ (Fin n → ℂ) ↦ Module.finrank ℂ S) heq)

/-- `nonTrivialJordanSet n a` is invariant under `Matrix.IsSimilar`. -/
theorem isSimilar_mem_nonTrivialJordanSet_iff {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (h : Matrix.IsSimilar A B) (a : ℂ) :
    A ∈ nonTrivialJordanSet n a ↔ B ∈ nonTrivialJordanSet n a := by
  have h1 := h.finrank_ker_sub_pow_eq a 1
  have hn := h.finrank_ker_sub_pow_eq a n
  rw [pow_one, pow_one, Algebra.algebraMap_eq_smul_one] at h1
  rw [Algebra.algebraMap_eq_smul_one] at hn
  simp only [mem_nonTrivialJordanSet_iff_finrank_lt, h1, hn]

/-- Conjugation by `P ∈ GL_n(ℂ)` preserves membership in `nonTrivialJordanSet n a`. -/
theorem conj_mem_nonTrivialJordanSet_iff {n : ℕ} (P : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (A : Matrix (Fin n) (Fin n) ℂ) (a : ℂ) :
    (↑P⁻¹ : Matrix (Fin n) (Fin n) ℂ) * A * (P : Matrix (Fin n) (Fin n) ℂ) ∈
        nonTrivialJordanSet n a ↔
      A ∈ nonTrivialJordanSet n a :=
  (isSimilar_mem_nonTrivialJordanSet_iff (Matrix.isSimilar_iff.mpr ⟨P⁻¹, rfl⟩) a).symm

/-- Every matrix in `S_a` has `a` as an eigenvalue (`S_a ⊆ E_a`). -/
theorem nonTrivialJordanSet_subset_eigenvalueMatrixSet (n : ℕ) (a : ℂ) :
    nonTrivialJordanSet n a ⊆ eigenvalueMatrixSet n a := by
  intro A hA
  rw [mem_nonTrivialJordanSet_iff] at hA
  rw [mem_eigenvalueMatrixSet_iff_hasEigenvalue, Module.End.hasEigenvalue_iff,
    Module.End.eigenspace_def]
  have hsub : Matrix.toLin' A - a • (1 : Module.End ℂ (Fin n → ℂ)) =
      Matrix.toLin' (A - a • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [map_sub, map_smul, Matrix.toLin'_one]
    rfl
  rw [hsub]
  intro hbot
  have hinj : Function.Injective (Matrix.toLin' (A - a • (1 : Matrix (Fin n) (Fin n) ℂ))) :=
    LinearMap.ker_eq_bot.mp hbot
  have hpow : LinearMap.ker (Matrix.toLin' (A - a • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ n) = ⊥ := by
    rw [LinearMap.ker_eq_bot, FunLike.coe_pow_eq_iterate]
    exact hinj.iterate n
  rw [hbot, hpow] at hA
  exact lt_irrefl _ hA

/-- For `n = 0`, `nonTrivialJordanSet 0 a` is empty. -/
theorem nonTrivialJordanSet_zero (a : ℂ) : nonTrivialJordanSet 0 a = ∅ := by
  ext A
  simp only [Set.mem_empty_iff_false, iff_false, mem_nonTrivialJordanSet_iff]
  intro hlt
  have hbot1 : LinearMap.ker (Matrix.toLin' (A - a • (1 : Matrix (Fin 0) (Fin 0) ℂ))) = ⊥ :=
    Submodule.eq_bot_of_subsingleton
  have hbot2 : LinearMap.ker (Matrix.toLin' (A - a • (1 : Matrix (Fin 0) (Fin 0) ℂ)) ^ 0) = ⊥ :=
    Submodule.eq_bot_of_subsingleton
  rw [hbot1, hbot2] at hlt
  exact lt_irrefl _ hlt

/-- For `n = 1`, `nonTrivialJordanSet 1 a` is empty. -/
theorem nonTrivialJordanSet_one (a : ℂ) : nonTrivialJordanSet 1 a = ∅ := by
  ext A
  rw [Set.mem_empty_iff_false, iff_false, mem_nonTrivialJordanSet_iff, pow_one]
  exact lt_irrefl _

/-- `Matrix.upperJordanBlock k a ∈ nonTrivialJordanSet k μ` iff `a = μ` and `2 ≤ k`. -/
theorem upperJordanBlock_mem_nonTrivialJordanSet_iff (a μ : ℂ) (k : ℕ) :
    Matrix.upperJordanBlock k a ∈ nonTrivialJordanSet k μ ↔ a = μ ∧ 2 ≤ k := by
  rw [mem_nonTrivialJordanSet_iff_finrank_lt]
  have h1 := Matrix.finrank_ker_upperJordanBlock_sub_pow (K := ℂ) k a μ 1
  have hk := Matrix.finrank_ker_upperJordanBlock_sub_pow (K := ℂ) k a μ k
  rw [pow_one, Algebra.algebraMap_eq_smul_one] at h1
  rw [Algebra.algebraMap_eq_smul_one] at hk
  rw [h1, hk]
  by_cases haμ : a = μ
  · subst haμ
    simp [min_self]
    omega
  · simp [haμ]

/-- Characterization of `Matrix.jordanNormalMatrix r lam hsum ∈ nonTrivialJordanSet n a`:
holds iff there exists a block index `i` with `lam i = a` and `2 ≤ r i`. -/
theorem mem_nonTrivialJordanSet_iff_jordanNormalMatrix {p n : ℕ} {r : Fin p → ℕ}
    {lam : Fin p → ℂ} {hsum : ∑ i, r i = n} (hr : ∀ i, 0 < r i) (a : ℂ) :
    Matrix.jordanNormalMatrix r lam hsum ∈ nonTrivialJordanSet n a ↔
      ∃ i : Fin p, lam i = a ∧ 2 ≤ r i := by
  rw [mem_nonTrivialJordanSet_iff_finrank_lt]
  have h1 := Matrix.finrank_ker_jordanNormalMatrix_sub_pow (K := ℂ) r lam hsum a 1
  have hn := Matrix.finrank_ker_jordanNormalMatrix_sub_pow (K := ℂ) r lam hsum a n
  rw [pow_one, Algebra.algebraMap_eq_smul_one] at h1
  rw [Algebra.algebraMap_eq_smul_one] at hn
  rw [h1, hn]
  have hr_le_n (i : Fin p) : r i ≤ n := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (r j)) (Finset.mem_univ i)
  constructor
  · intro hlt
    by_contra! hno
    have hle : (∑ i with lam i = a, min n (r i)) ≤ ∑ i with lam i = a, min 1 (r i) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hia : lam i = a := (Finset.mem_filter.mp hi).2
      have hri1 : r i = 1 := by have := hr i; have := hno i hia; omega
      simp [hri1]
    omega
  · rintro ⟨i, hia, hri2⟩
    have hn1 : 1 ≤ n := by have := hr i; have := hr_le_n i; omega
    refine Finset.sum_lt_sum (fun j _ ↦ min_le_min_right (r j) hn1)
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hia⟩, ?_⟩
    have hin : r i ≤ n := hr_le_n i
    omega

/-- If `M - a • 1` is nilpotent and nonzero, then `M ∈ nonTrivialJordanSet n a`. -/
theorem mem_nonTrivialJordanSet_of_isNilpotent_shift_ne_zero {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℂ} {a : ℂ}
    (hnil : IsNilpotent (M - a • (1 : Matrix (Fin n) (Fin n) ℂ)))
    (hne : M ≠ a • (1 : Matrix (Fin n) (Fin n) ℂ)) :
    M ∈ nonTrivialJordanSet n a := by
  rw [mem_nonTrivialJordanSet_iff]
  obtain ⟨k, hk⟩ := hnil
  have hpow_lin : Matrix.toLin' (M - a • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ k = 0 := by
    rw [← Matrix.toLin'_pow, hk, map_zero]
  have hsub : Matrix.toLin' M - a • (1 : Module.End ℂ (Fin n → ℂ)) =
      Matrix.toLin' (M - a • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [map_sub, map_smul, Matrix.toLin'_one]
    rfl
  have hgen : Module.End.maxGenEigenspace (Matrix.toLin' M) a = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [Module.End.mem_maxGenEigenspace]
    exact ⟨k, by rw [hsub, hpow_lin, LinearMap.zero_apply]⟩
  have hker_n :
      LinearMap.ker (Matrix.toLin' (M - a • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ n) = ⊤ := by
    rw [← hsub, ← Module.End.genEigenspace_nat]
    calc
      (Module.End.genEigenspace (Matrix.toLin' M) a) n
        = (Module.End.genEigenspace (Matrix.toLin' M) a) (Module.finrank ℂ (Fin n → ℂ)) := by
          rw [Module.finrank_fin_fun]
      _ = Module.End.maxGenEigenspace (Matrix.toLin' M) a := by
          rw [← Module.End.maxGenEigenspace_eq_genEigenspace_finrank]
      _ = ⊤ := hgen
  have hker_ne_top :
      LinearMap.ker (Matrix.toLin' (M - a • (1 : Matrix (Fin n) (Fin n) ℂ))) ≠ ⊤ := by
    intro htop
    have hlin0 : Matrix.toLin' (M - a • (1 : Matrix (Fin n) (Fin n) ℂ)) = Matrix.toLin' 0 :=
      (LinearMap.ker_eq_top.mp htop).trans (map_zero Matrix.toLin').symm
    exact hne (sub_eq_zero.mp (Matrix.toLin'.injective hlin0))
  rw [hker_n]
  exact lt_top_iff_ne_top.mpr hker_ne_top

/-- `A ∈ nonTrivialJordanSet n a` (`S_a`) if and only if its `a`-eigenspace is strictly smaller
than its `a`-generalized eigenspace. -/
theorem mem_nonTrivialJordanSet_iff_eigenspace_lt_maxGenEigenspace {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {a : ℂ} :
    A ∈ nonTrivialJordanSet n a ↔
      Module.End.eigenspace (Matrix.toLin' A) a <
        Module.End.maxGenEigenspace (Matrix.toLin' A) a := by
  rw [mem_nonTrivialJordanSet_iff, Module.End.eigenspace_def,
    Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.genEigenspace_nat,
    Module.finrank_fin_fun]
  have hsub : Matrix.toLin' (A - a • (1 : Matrix (Fin n) (Fin n) ℂ)) =
      Matrix.toLin' A - a • (1 : Module.End ℂ (Fin n → ℂ)) := by
    rw [map_sub, map_smul, Matrix.toLin'_one]
    rfl
  rw [hsub]

/-- `A ∈ nonTrivialJordanSet n a` if and only if the `a`-eigenspace has positive codimension
inside the `a`-generalized eigenspace (`finrank eigenspace < finrank maxGenEigenspace`). -/
theorem mem_nonTrivialJordanSet_iff_finrank_eigenspace_lt_maxGenEigenspace {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {a : ℂ} :
    A ∈ nonTrivialJordanSet n a ↔
      Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' A) a) <
        Module.finrank ℂ (Module.End.maxGenEigenspace (Matrix.toLin' A) a) := by
  rw [mem_nonTrivialJordanSet_iff_eigenspace_lt_maxGenEigenspace]
  refine ⟨Submodule.finrank_lt_finrank_of_lt, fun hlt ↦ ?_⟩
  exact lt_of_le_of_ne Module.End.eigenspace_le_maxGenEigenspace fun heq ↦
    hlt.ne (congrArg (fun S : Submodule ℂ (Fin n → ℂ) ↦ Module.finrank ℂ S) heq)

/-- Counterexample clarifying the parenthetical codimension gloss in Section 1 (`main.tex:96-98`):
for `A = diag(0, 1)`, the `0`-eigenspace has nonzero codimension in `ℂ^2`, yet `A ∉ S_0` because
its `0`-Jordan block has size `1`. -/
theorem eigenspace_lt_top_not_mem_nonTrivialJordanSet_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]
    A ∉ nonTrivialJordanSet 2 0 ∧
      Module.End.eigenspace (Matrix.toLin' A) 0 < ⊤ := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]
  refine ⟨?_, ?_⟩
  · intro hA
    rw [mem_nonTrivialJordanSet_iff_eigenspace_lt_maxGenEigenspace] at hA
    have hle : Module.End.maxGenEigenspace (Matrix.toLin' A) 0 ≤
        Module.End.eigenspace (Matrix.toLin' A) 0 := by
      rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.genEigenspace_nat,
        Module.finrank_fin_fun]
      intro v hv
      rw [LinearMap.mem_ker] at hv
      rw [Module.End.mem_eigenspace_iff, zero_smul]
      have hsub_pow : (Matrix.toLin' A - (0 : ℂ) • 1) ^ 2 = Matrix.toLin' (A ^ 2) := by
        rw [zero_smul, sub_zero, ← Matrix.toLin'_pow]
      have hA2 : A ^ 2 = A := by
        simp only [A, pow_two, Matrix.diagonal_mul_diagonal]
        congr 1
        ext i
        fin_cases i <;> norm_num
      rw [hsub_pow, hA2] at hv
      exact hv
    exact hA.not_ge hle
  · refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
    have hmem : Pi.single 1 (1 : ℂ) ∈ Module.End.eigenspace (Matrix.toLin' A) 0 := by
      rw [htop]
      exact Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff, zero_smul] at hmem
    have h1 := congrFun hmem 1
    simp [A, Matrix.toLin'_apply] at h1

end JordanLoci

end Papers.arxiv_2412_08678
