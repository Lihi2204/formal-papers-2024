module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Abramov, "Biunits of ternary algebra
   of hypermatrices", arXiv:2405.17907v1, https://arxiv.org/abs/2405.17907v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17907.Irreducibility
public import PaperLib.Algebra.Semiheap.Defs
public import PaperLib.Algebra.Semiheap.TernaryAlgebra
public import PaperLib.Algebra.Semiheap.Hypermatrix
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-!
# $\mathrm{SO}(3)$-Equivariance, Basis of $\mathfrak{T}^{3,\bar q}_2$, Form $K$, and Biunits

Formalizes $\mathrm{SO}(3)$-equivariance of the ternary hypermatrix products and Sections 4–5 of
Abramov (*Biunits of ternary algebra of hypermatrices*, `arXiv:2405.17907v1`):

* **$\mathrm{SO}(3)$-equivariance of ternary products**: embedding `so3ToComplexOrthogonal`,
  compatibility `so3TensorRep_eq_orthogonalRep`, and equivariance of all four contraction products
  `so3TensorRep_ternaryProd₁`..`so3TensorRep_ternaryProd₄` (in particular $\diamond$ and $\bullet$).
* **Orthonormal basis and coordinate isomorphism (Section 4)**: explicit orthonormal basis
  `basisE 0 .. basisE 4` ($E_1, \dots, E_5$) of the $5$-dimensional irreducible subspace
  `subspaceW2QConj` ($\mathfrak{T}^{3,\bar q}_2$), coordinate equivalence
  `coordEquivW2QConj : (Fin 5 → ℂ) ≃ₗ[ℂ] subspaceW2QConj.toSubmodule`, and restrictions of all
  $22$ quadratic $\mathrm{SO}(3)$-invariants `invI₁`..`invI₁₁Star` to $\mathfrak{T}^{3,\bar q}_2$.
* **Invariant symmetric form $K$ and $I_2$-regularity (Section 4)**: quadratic form `quadFormK`,
  symmetric bilinear form `bilinK`, $5 \times 5$ matrix `matK` (symmetry, unitarity,
  $\det K = e^{i\pi/3}$, $K^6 = I_5$, characteristic polynomial `matK_charpoly`, eigenvalues
  $1, 1, 1, q, -q$, unitary congruence $U^{\mathsf{T}} K U$, and real-orthogonal invariance of
  $K^6$, $\det K$, characteristic polynomial, and eigenvalues), and `IsI2Regular`.
* **Auxiliary matrix $H$, $q$-Levi-Civita tensor $\tau$, Clifford algebra, and right biunits
  (Section 5)**: third-direction slices `sliceThree`, auxiliary matrix `auxMatH`, $q$-Levi-Civita
  hypermatrix `qLeviCivita`, decomposition `auxMatH = auxMatHSymm + auxMatHSkew`, Clifford
  algebra `CliffordAlgebra quadMapK`, and Theorem 2 constructing the normalized right biunit
  $\hat U = \sqrt{3 / (q I_2(U))}\,U$ for $(\mathfrak{T}^3, \diamond)$.

## Source correspondence

* `Abramov_hypermatrices.tex`:
  - Section 3: $\mathrm{SO}(3)$-equivariance of the ternary products $\diamond$ and $\bullet$
  - Section 4: The space of traceless $q$-cyclic hypermatrices
  - Section 5: Right biunits of ternary algebra of hypermatrices (Theorem 2)

## Formalization Notes

See `Papers/arxiv_2405_17907/Errata.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2405_17907

open scoped BigOperators Matrix

/-! ### 0. $\mathrm{SO}(3)$-Equivariance of Ternary Hypermatrix Products -/

section SO3TernaryEquivariance

/-- Complex orthogonal matrix obtained by embedding $g \in \mathrm{SO}(3)$ into
$\mathrm{O}(3, \mathbb{C})$. -/
noncomputable def so3ToComplexOrthogonal (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Matrix.orthogonalGroup (Fin 3) ℂ :=
  ⟨g.1.map Complex.ofReal, by
    have hO : g.1 * g.1ᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp
        (Matrix.mem_specialOrthogonalGroup_iff.mp g.2).1
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    have hij := congrArg Complex.ofReal (congrFun (congrFun hO i) j)
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, apply_ite] using hij⟩

theorem so3ToComplexOrthogonal_val (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (so3ToComplexOrthogonal g).1 = g.1.map Complex.ofReal := rfl

/-- The $\mathrm{SO}(3)$ tensor action `so3TensorRep` agrees with `Hypermatrix.orthogonalRep`
evaluated on the complexified orthogonal matrix `so3ToComplexOrthogonal g`. -/
theorem so3TensorRep_eq_orthogonalRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3) :
    so3TensorRep g T = Hypermatrix.orthogonalRep (Fin 3) ℂ (so3ToComplexOrthogonal g) T := by
  have htri : ∀ i j k : Fin 3, entry T i j k = Hypermatrix.tripleEntry T i j k := fun _ _ _ ↦ rfl
  funext m
  rw [Hypermatrix.orthogonalRep_apply]
  change ∑ i, ∑ j, ∑ k, (g.1 (m 0) i : ℂ) * (g.1 (m 1) j : ℂ) * (g.1 (m 2) k : ℂ) *
      entry T i j k = _
  simp_rw [htri, so3ToComplexOrthogonal_val, Matrix.map_apply]

/-- $\mathrm{SO}(3)$-equivariance of the first ternary hypermatrix product $\odot_1$. -/
theorem so3TensorRep_ternaryProd₁ (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T U V : T3) :
    so3TensorRep g (Hypermatrix.ternaryProd₁ T U V) =
      Hypermatrix.ternaryProd₁ (so3TensorRep g T) (so3TensorRep g U) (so3TensorRep g V) := by
  simp_rw [so3TensorRep_eq_orthogonalRep]
  exact Hypermatrix.orthogonalRep_ternaryProd₁ (so3ToComplexOrthogonal g) T U V

/-- $\mathrm{SO}(3)$-equivariance of the second ternary hypermatrix product $\odot_2$. -/
theorem so3TensorRep_ternaryProd₂ (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T U V : T3) :
    so3TensorRep g (Hypermatrix.ternaryProd₂ T U V) =
      Hypermatrix.ternaryProd₂ (so3TensorRep g T) (so3TensorRep g U) (so3TensorRep g V) := by
  simp_rw [so3TensorRep_eq_orthogonalRep]
  exact Hypermatrix.orthogonalRep_ternaryProd₂ (so3ToComplexOrthogonal g) T U V

/-- $\mathrm{SO}(3)$-equivariance of the ternary hypermatrix product $\diamond$ (`ternaryProd₃`):
$g \cdot (T \diamond U \diamond V) = (g \cdot T) \diamond (g \cdot U) \diamond (g \cdot V)$. -/
theorem so3TensorRep_ternaryProd₃ (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T U V : T3) :
    so3TensorRep g (Hypermatrix.ternaryProd₃ T U V) =
      Hypermatrix.ternaryProd₃ (so3TensorRep g T) (so3TensorRep g U) (so3TensorRep g V) := by
  simp_rw [so3TensorRep_eq_orthogonalRep]
  exact Hypermatrix.orthogonalRep_ternaryProd₃ (so3ToComplexOrthogonal g) T U V

/-- $\mathrm{SO}(3)$-equivariance of the ternary hypermatrix fish product $\bullet$
(`ternaryProd₄`):
$g \cdot (T \bullet U \bullet V) = (g \cdot T) \bullet (g \cdot U) \bullet (g \cdot V)$. -/
theorem so3TensorRep_ternaryProd₄ (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T U V : T3) :
    so3TensorRep g (Hypermatrix.ternaryProd₄ T U V) =
      Hypermatrix.ternaryProd₄ (so3TensorRep g T) (so3TensorRep g U) (so3TensorRep g V) := by
  simp_rw [so3TensorRep_eq_orthogonalRep]
  exact Hypermatrix.orthogonalRep_ternaryProd₄ (so3ToComplexOrthogonal g) T U V

end SO3TernaryEquivariance

/-! ### 1. Orthonormal Basis of $\mathfrak{T}^{3,\bar q}_2$ and Coordinate Identification -/

section OrthonormalBasis

/-- Explicit orthonormal basis vectors $E_1, \dots, E_5$ (`basisE 0 .. basisE 4`) of
$\mathfrak{T}^{3,\bar q}_2$. -/
noncomputable def basisE : Fin 5 → T3
  | 0 => fun m ↦ (1 / Real.sqrt 6 : ℂ) *
      match m 0, m 1, m 2 with
      | 0, 1, 1 => 1 | 0, 2, 2 => -1
      | 1, 0, 1 => qRoot | 1, 1, 0 => qConj
      | 2, 0, 2 => -qRoot | 2, 2, 0 => -qConj
      | _, _, _ => 0
  | 1 => fun m ↦ (1 / Real.sqrt 6 : ℂ) *
      match m 0, m 1, m 2 with
      | 0, 0, 1 => -qConj | 0, 1, 0 => -qRoot
      | 1, 0, 0 => -1 | 1, 2, 2 => 1
      | 2, 1, 2 => qRoot | 2, 2, 1 => qConj
      | _, _, _ => 0
  | 2 => fun m ↦ (1 / Real.sqrt 6 : ℂ) *
      match m 0, m 1, m 2 with
      | 0, 0, 2 => qConj | 0, 2, 0 => qRoot
      | 1, 1, 2 => -qConj | 1, 2, 1 => -qRoot
      | 2, 0, 0 => 1 | 2, 1, 1 => -1
      | _, _, _ => 0
  | 3 => fun m ↦ (1 / Real.sqrt 3 : ℂ) *
      match m 0, m 1, m 2 with
      | 0, 1, 2 => 1 | 1, 2, 0 => qConj | 2, 0, 1 => qRoot
      | _, _, _ => 0
  | 4 => fun m ↦ (1 / Real.sqrt 3 : ℂ) *
      match m 0, m 1, m 2 with
      | 0, 2, 1 => qRoot | 1, 0, 2 => qConj | 2, 1, 0 => 1
      | _, _, _ => 0

theorem basisE_def (A : Fin 5) :
    basisE A = match A with
      | 0 => basisE 0 | 1 => basisE 1 | 2 => basisE 2
      | 3 => basisE 3 | 4 => basisE 4 := by
  fin_cases A <;> rfl

private lemma basisE0_entry (i j k : Fin 3) :
    entry (basisE 0) i j k = (1 / Real.sqrt 6 : ℂ) *
      match i, j, k with
      | 0, 1, 1 => 1 | 0, 2, 2 => -1
      | 1, 0, 1 => qRoot | 1, 1, 0 => qConj
      | 2, 0, 2 => -qRoot | 2, 2, 0 => -qConj
      | _, _, _ => 0 := rfl

private lemma basisE1_entry (i j k : Fin 3) :
    entry (basisE 1) i j k = (1 / Real.sqrt 6 : ℂ) *
      match i, j, k with
      | 0, 0, 1 => -qConj | 0, 1, 0 => -qRoot
      | 1, 0, 0 => -1 | 1, 2, 2 => 1
      | 2, 1, 2 => qRoot | 2, 2, 1 => qConj
      | _, _, _ => 0 := rfl

private lemma basisE2_entry (i j k : Fin 3) :
    entry (basisE 2) i j k = (1 / Real.sqrt 6 : ℂ) *
      match i, j, k with
      | 0, 0, 2 => qConj | 0, 2, 0 => qRoot
      | 1, 1, 2 => -qConj | 1, 2, 1 => -qRoot
      | 2, 0, 0 => 1 | 2, 1, 1 => -1
      | _, _, _ => 0 := rfl

private lemma basisE3_entry (i j k : Fin 3) :
    entry (basisE 3) i j k = (1 / Real.sqrt 3 : ℂ) *
      match i, j, k with
      | 0, 1, 2 => 1 | 1, 2, 0 => qConj | 2, 0, 1 => qRoot
      | _, _, _ => 0 := rfl

private lemma basisE4_entry (i j k : Fin 3) :
    entry (basisE 4) i j k = (1 / Real.sqrt 3 : ℂ) *
      match i, j, k with
      | 0, 2, 1 => qRoot | 1, 0, 2 => qConj | 2, 1, 0 => 1
      | _, _, _ => 0 := rfl

private lemma sqrt6_sq : ((Real.sqrt 6 : ℝ) : ℂ) ^ 2 = 6 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)

private lemma sqrt3_sq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

private lemma inv_sqrt6_sq : ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ ^ 2 = 1 / 6 := by
  rw [inv_pow, sqrt6_sq]; norm_num

private lemma inv_sqrt3_sq : ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ ^ 2 = 1 / 3 := by
  rw [inv_pow, sqrt3_sq]; norm_num

private lemma sqrt6_ne_zero : ((Real.sqrt 6 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'

private lemma sqrt3_ne_zero : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'

/-- Each basis vector $E_A$ belongs to the $5$-dimensional subspace $\mathfrak{T}^{3,\bar q}_2$. -/
theorem basisE_mem_subspaceW2QConj (A : Fin 5) : basisE A ∈ subspaceW2QConj.toSubmodule := by
  have hq3 : qRoot ^ 3 = 1 := by
    linear_combination qRoot * qRoot_sq_eq_qConj + qRoot_mul_qConj
  rw [mem_subspaceW2QConj_iff, isTraceless_iff, isQCyclic_iff]
  fin_cases A <;> dsimp only
  all_goals
    refine ⟨⟨fun k ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩, fun i j k ↦ ?_⟩
    · fin_cases k <;>
        simp [Fin.sum_univ_three, basisE0_entry, basisE1_entry, basisE2_entry,
          basisE3_entry, basisE4_entry]
    · fin_cases j <;>
        simp [Fin.sum_univ_three, basisE0_entry, basisE1_entry, basisE2_entry,
          basisE3_entry, basisE4_entry]
    · fin_cases i <;>
        simp [Fin.sum_univ_three, basisE0_entry, basisE1_entry, basisE2_entry,
          basisE3_entry, basisE4_entry]
    · fin_cases i <;> fin_cases j <;> fin_cases k <;>
        (simp only [basisE0_entry, basisE1_entry, basisE2_entry, basisE3_entry, basisE4_entry,
           Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ← qRoot_sq_eq_qConj]
         ring_nf
         first | done | rw [hq3, mul_one])

private lemma hermMetric_basisE_diag (A : Fin 5) : hermMetric (basisE A) (basisE A) = 1 := by
  fin_cases A <;> dsimp only <;>
    (simp only [hermMetric_def, Fin.sum_univ_three, basisE0_entry, basisE1_entry, basisE2_entry,
       basisE3_entry, basisE4_entry, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, map_mul,
       map_neg, map_div₀, map_one, map_zero, Complex.conj_ofReal, star_qRoot, star_qConj]
     ring_nf
     simp only [inv_sqrt6_sq, inv_sqrt3_sq]
     linear_combination (2 / 3 : ℂ) * qConj_mul_qRoot)

private lemma hermMetric_basisE_offDiag {A B : Fin 5} (h : A ≠ B) :
    hermMetric (basisE A) (basisE B) = 0 := by
  fin_cases A <;> fin_cases B <;>
    (first
     | exact absurd rfl h
     | simp [hermMetric_def, Fin.sum_univ_three, basisE0_entry, basisE1_entry, basisE2_entry,
         basisE3_entry, basisE4_entry])

/-- Orthonormality $h(E_A, E_B) = \delta_{AB}$ with respect to `hermMetric`. -/
theorem hermMetric_basisE (A B : Fin 5) :
    hermMetric (basisE A) (basisE B) = if A = B then 1 else 0 := by
  by_cases h : A = B
  · subst h; simp [hermMetric_basisE_diag]
  · simp [h, hermMetric_basisE_offDiag h]

/-- Linear independence of $\{E_1, \dots, E_5\}$ over $\mathbb{C}$. -/
theorem basisE_linearIndependent : LinearIndependent ℂ basisE := by
  rw [Fintype.linearIndependent_iff]; intro c hc B
  have h0 := congrArg (fun T : T3 ↦ hermMetric T (basisE B)) hc
  rw [hermMetric_sum_left, hermMetric_zero_left] at h0
  simp only [hermMetric_smul_left, hermMetric_basisE, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
  exact h0

/-- Coordinate linear map $z = (z^1, \dots, z^5) \mapsto T(z) = \sum_{A=1}^5 z^A E_A$. -/
noncomputable def coordTensor : (Fin 5 → ℂ) →ₗ[ℂ] T3 where
  toFun z := ∑ A : Fin 5, z A • basisE A
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a z := by simp [Finset.smul_sum, mul_smul]

theorem coordTensor_def (z : Fin 5 → ℂ) : coordTensor z = ∑ A : Fin 5, z A • basisE A := rfl

theorem coordTensor_mem_subspaceW2QConj (z : Fin 5 → ℂ) :
    coordTensor z ∈ subspaceW2QConj.toSubmodule :=
  Submodule.sum_mem _ fun A _ ↦ Submodule.smul_mem _ _ (basisE_mem_subspaceW2QConj A)

theorem coordTensor_injective : Function.Injective coordTensor := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro z hz
  rw [LinearMap.mem_ker, coordTensor_def] at hz
  funext B
  exact Fintype.linearIndependent_iff.mp basisE_linearIndependent z hz B

/-- Restricted coordinate linear map $(Fin 5 → ℂ) \to \mathfrak{T}^{3,\bar q}_2$. -/
noncomputable def coordTensorSub : (Fin 5 → ℂ) →ₗ[ℂ] subspaceW2QConj.toSubmodule :=
  LinearMap.codRestrict subspaceW2QConj.toSubmodule coordTensor coordTensor_mem_subspaceW2QConj

/-- Linear equivalence $\mathbb{C}^5 \simeq \mathfrak{T}^{3,\bar q}_2$ induced by
$\{E_1, \dots, E_5\}$. -/
noncomputable def coordEquivW2QConj : (Fin 5 → ℂ) ≃ₗ[ℂ] subspaceW2QConj.toSubmodule :=
  LinearEquiv.ofBijective coordTensorSub
    ⟨fun u v h ↦ coordTensor_injective (congrArg Subtype.val h),
     (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
       (by simp [finrank_subspaceW2QConj])).mp
       fun u v h ↦ coordTensor_injective (congrArg Subtype.val h)⟩

theorem coordEquivW2QConj_apply_val (z : Fin 5 → ℂ) :
    (coordEquivW2QConj z : T3) = coordTensor z := rfl

/-- Every hypermatrix $U \in \mathfrak{T}^{3,\bar q}_2$ has unique coordinates $u \in \mathbb{C}^5$
with $U = T(u)$. -/
theorem existsUnique_coordTensor_of_mem {U : T3} (hU : U ∈ subspaceW2QConj.toSubmodule) :
    ∃! u : Fin 5 → ℂ, coordTensor u = U := by
  refine ⟨coordEquivW2QConj.symm ⟨U, hU⟩, ?_, fun v hv ↦ ?_⟩
  · exact congrArg Subtype.val (coordEquivW2QConj.apply_symm_apply ⟨U, hU⟩)
  · exact coordTensor_injective (hv.trans
      (congrArg Subtype.val (coordEquivW2QConj.apply_symm_apply ⟨U, hU⟩)).symm)

end OrthonormalBasis

/-! ### 2. Restriction of the 22 Quadratic $\mathrm{SO}(3)$-Invariants and Form $K$ -/

section InvariantFormK

/-- Invariant quadratic form $K(z, z) = (z^1)^2 + (z^2)^2 + (z^3)^2 + 2 q z^4 z^5$ on
$\mathbb{C}^5$. -/
noncomputable def quadFormK (z : Fin 5 → ℂ) : ℂ :=
  (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 + 2 * qRoot * z 3 * z 4

theorem quadFormK_def (z : Fin 5 → ℂ) :
    quadFormK z = (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 + 2 * qRoot * z 3 * z 4 := rfl

/-- Symmetric bilinear form $K(u, v) = u^1 v^1 + u^2 v^2 + u^3 v^3 + q(u^4 v^5 + u^5 v^4)$. -/
noncomputable def bilinK (u v : Fin 5 → ℂ) : ℂ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + qRoot * (u 3 * v 4 + u 4 * v 3)

theorem bilinK_def (u v : Fin 5 → ℂ) :
    bilinK u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + qRoot * (u 3 * v 4 + u 4 * v 3) := rfl

theorem bilinK_self (z : Fin 5 → ℂ) : bilinK z z = quadFormK z := by
  simp only [bilinK_def, quadFormK_def]; ring

theorem bilinK_symm (u v : Fin 5 → ℂ) : bilinK u v = bilinK v u := by
  simp only [bilinK_def]; ring

/-- Hermitian inner product on $\mathfrak{T}^{3,\bar q}_2$ in coordinates:
$h(T(u), T(v)) = \sum_{A=1}^5 u^A \overline{v^A}$. -/
theorem hermMetric_coordTensor (u v : Fin 5 → ℂ) :
    hermMetric (coordTensor u) (coordTensor v) = ∑ A : Fin 5, u A * starRingEnd ℂ (v A) := by
  simp only [coordTensor_def, hermMetric_sum_left, hermMetric_sum_right, hermMetric_smul_left,
    hermMetric_smul_right, hermMetric_basisE, mul_ite, mul_one, mul_zero, mul_comm,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma coordTensor_entry_formula (z : Fin 5 → ℂ) (i j k : Fin 3) :
    entry (coordTensor z) i j k =
      z 0 * entry (basisE 0) i j k + z 1 * entry (basisE 1) i j k +
      z 2 * entry (basisE 2) i j k + z 3 * entry (basisE 3) i j k +
      z 4 * entry (basisE 4) i j k := by
  simp [coordTensor_def, Fin.sum_univ_five, entry_add, entry_smul]

/-- $I_1(T(z)) = 0$ on $\mathfrak{T}^{3,\bar q}_2$. -/
theorem invI₁_coordTensor (z : Fin 5 → ℂ) : invI₁ (coordTensor z) = 0 := by
  simp only [invI₁_def, Fin.sum_univ_three, coordTensor_entry_formula, basisE0_entry,
    basisE1_entry, basisE2_entry, basisE3_entry, basisE4_entry]
  ring_nf
  simp only [inv_sqrt6_sq, inv_sqrt3_sq, qRoot_sq_eq_qConj, qConj_sq_eq_qRoot]
  linear_combination ((z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2 + (z 4) ^ 2) *
    (1 / 3 : ℂ) * one_add_qRoot_add_qConj

/-- $I_1^\ast(T(z)) = \sum_{A=1}^5 z^A \overline{z^A}$ on $\mathfrak{T}^{3,\bar q}_2$. -/
theorem invI₁Star_coordTensor (z : Fin 5 → ℂ) :
    invI₁Star (coordTensor z) = ∑ A : Fin 5, z A * starRingEnd ℂ (z A) :=
  hermMetric_coordTensor z z

/-- $I_2(T(z)) = K(z, z) = (z^1)^2 + (z^2)^2 + (z^3)^2 + 2 q z^4 z^5$ on
$\mathfrak{T}^{3,\bar q}_2$. -/
theorem invI₂_coordTensor (z : Fin 5 → ℂ) : invI₂ (coordTensor z) = quadFormK z := by
  simp only [invI₂_def, Fin.sum_univ_three, coordTensor_entry_formula, basisE0_entry,
    basisE1_entry, basisE2_entry, basisE3_entry, basisE4_entry, quadFormK_def]
  ring_nf
  simp only [inv_sqrt6_sq, inv_sqrt3_sq, qConj_sq_eq_qRoot]
  linear_combination ((z 0) ^ 2 * (2 / 3 : ℂ) + (z 1) ^ 2 * (2 / 3 : ℂ) +
    (z 2) ^ 2 * (2 / 3 : ℂ)) * qConj_mul_qRoot

/-- $I_2^\ast(T(z)) = 0$ on $\mathfrak{T}^{3,\bar q}_2$. -/
theorem invI₂Star_coordTensor (z : Fin 5 → ℂ) : invI₂Star (coordTensor z) = 0 := by
  simp only [invI₂Star_def, Fin.sum_univ_three, coordTensor_entry_formula, basisE0_entry,
    basisE1_entry, basisE2_entry, basisE3_entry, basisE4_entry, map_add, map_mul, map_neg,
    map_div₀, map_one, map_zero, Complex.conj_ofReal, star_qRoot, star_qConj]
  ring_nf
  simp only [inv_sqrt6_sq, inv_sqrt3_sq, qRoot_sq_eq_qConj, qConj_sq_eq_qRoot]
  linear_combination
    (z 0 * starRingEnd ℂ (z 0) * (1 / 3 : ℂ) + z 1 * starRingEnd ℂ (z 1) * (1 / 3 : ℂ) +
     z 2 * starRingEnd ℂ (z 2) * (1 / 3 : ℂ) + z 3 * starRingEnd ℂ (z 4) * (1 / 3 : ℂ) +
     z 4 * starRingEnd ℂ (z 3) * (1 / 3 : ℂ)) * one_add_qRoot_add_qConj +
    (z 3 * starRingEnd ℂ (z 4) * (1 / 3 : ℂ) +
     z 4 * starRingEnd ℂ (z 3) * (1 / 3 : ℂ)) * qRoot_mul_qConj

/-- For any $q$-cyclic hypermatrix $T$, $I_3(T) = q\,I_2(T)$, $I_4(T) = \bar q\,I_2(T)$,
$I_5(T) = (q + \bar q)\,I_1(T)$, and $I_5^\ast(T) = -I_1^\ast(T)$. -/
theorem invI₃_of_isQCyclic {T : T3} (hT : IsQCyclic T) : invI₃ T = qRoot * invI₂ T := by
  simp only [invI₃_def, invI₂_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : entry T j i k = qRoot * entry T i k j := hT j i k
  rw [h1]; ring

theorem invI₄_of_isQCyclic {T : T3} (hT : IsQCyclic T) : invI₄ T = qConj * invI₂ T := by
  simp only [invI₄_def, invI₂_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : entry T i k j = qRoot * entry T k j i := hT i k j
  have h2 := congrArg (fun x : ℂ ↦ qConj * x) h1
  rw [← mul_assoc, qConj_mul_qRoot, one_mul] at h2
  rw [← h2]; ring

theorem invI₃Star_of_isQCyclic {T : T3} (hT : IsQCyclic T) :
    invI₃Star T = qConj * invI₂Star T := by
  simp only [invI₃Star_def, invI₂Star_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 := congrArg (starRingEnd ℂ) (hT j i k)
  rw [map_mul, star_qRoot] at h1
  rw [h1]; ring

theorem invI₄Star_of_isQCyclic {T : T3} (hT : IsQCyclic T) :
    invI₄Star T = qRoot * invI₂Star T := by
  simp only [invI₄Star_def, invI₂Star_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : entry T i k j = qRoot * entry T k j i := hT i k j
  have h2 := congrArg (fun x : ℂ ↦ qConj * x) h1
  rw [← mul_assoc, qConj_mul_qRoot, one_mul] at h2
  have h3 := congrArg (starRingEnd ℂ) h2.symm
  rw [map_mul, star_qConj] at h3
  rw [h3]; ring

theorem invI₅_of_isQCyclic {T : T3} (hT : IsQCyclic T) :
    invI₅ T = (qRoot + qConj) * invI₁ T := by
  simp only [invI₅_def, invI₁_def, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : entry T i j k = qRoot * entry T j k i := hT i j k
  have h2 : entry T j k i = qRoot * entry T k i j := hT j k i
  have h2' := congrArg (fun x : ℂ ↦ qConj * x) h1
  rw [← mul_assoc, qConj_mul_qRoot, one_mul] at h2'
  have h1' : entry T k i j = qRoot * entry T i j k := by
    calc entry T k i j
        = 1 * entry T k i j := (one_mul _).symm
      _ = (qConj * qRoot) * entry T k i j := by rw [qConj_mul_qRoot]
      _ = qConj * (qRoot * entry T k i j) := mul_assoc _ _ _
      _ = qConj * entry T j k i := by rw [h2]
      _ = 1 * (qConj * entry T j k i) := (one_mul _).symm
      _ = (qConj * qRoot) * (qConj * entry T j k i) := by rw [qConj_mul_qRoot]
      _ = (qConj * qConj) * (qRoot * entry T j k i) := by ring
      _ = qRoot * (qRoot * entry T j k i) := by rw [← pow_two, qConj_sq_eq_qRoot]
      _ = qRoot * entry T i j k := by rw [h1]
  rw [h1', ← h2']; ring

theorem invI₅Star_of_isQCyclic {T : T3} (hT : IsQCyclic T) :
    invI₅Star T = -invI₁Star T := by
  simp only [invI₅Star_def, invI₁Star_def, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  have h1 : entry T i j k = qRoot * entry T j k i := hT i j k
  have h2 : entry T j k i = qRoot * entry T k i j := hT j k i
  have hc1 := congrArg (starRingEnd ℂ) (congrArg (fun x : ℂ ↦ qConj * x) h1)
  rw [← mul_assoc, qConj_mul_qRoot, one_mul, map_mul, star_qConj] at hc1
  have hc2 : starRingEnd ℂ (entry T k i j) = qConj * starRingEnd ℂ (entry T i j k) := by
    have h12 : entry T i j k = qConj * entry T k i j := by
      rw [h1, h2, ← mul_assoc, ← pow_two, qRoot_sq_eq_qConj]
    have hc := congrArg (starRingEnd ℂ) (congrArg (fun x : ℂ ↦ qRoot * x) h12)
    rw [← mul_assoc, qRoot_mul_qConj, one_mul, map_mul, star_qRoot] at hc
    exact hc.symm
  rw [← hc1, hc2]
  linear_combination
    entry T i j k *
      starRingEnd ℂ (entry T i j k) *
      one_add_qRoot_add_qConj

/-- Summary of all $22$ quadratic $\mathrm{SO}(3)$-invariants on
$T(z) \in \mathfrak{T}^{3,\bar q}_2$. -/
theorem invariants_coordTensor (z : Fin 5 → ℂ) :
    invI₁ (coordTensor z) = 0 ∧
    invI₁Star (coordTensor z) = ∑ A : Fin 5, z A * starRingEnd ℂ (z A) ∧
    invI₂ (coordTensor z) = quadFormK z ∧
    invI₂Star (coordTensor z) = 0 ∧
    invI₃ (coordTensor z) = qRoot * invI₂ (coordTensor z) ∧
    invI₃Star (coordTensor z) = 0 ∧
    invI₄ (coordTensor z) = qConj * invI₂ (coordTensor z) ∧
    invI₄Star (coordTensor z) = 0 ∧
    invI₅ (coordTensor z) = 0 ∧
    invI₅Star (coordTensor z) = -invI₁Star (coordTensor z) ∧
    invI₆ (coordTensor z) = 0 ∧ invI₆Star (coordTensor z) = 0 ∧
    invI₇ (coordTensor z) = 0 ∧ invI₇Star (coordTensor z) = 0 ∧
    invI₈ (coordTensor z) = 0 ∧ invI₈Star (coordTensor z) = 0 ∧
    invI₉ (coordTensor z) = 0 ∧ invI₉Star (coordTensor z) = 0 ∧
    invI₁₀ (coordTensor z) = 0 ∧ invI₁₀Star (coordTensor z) = 0 ∧
    invI₁₁ (coordTensor z) = 0 ∧ invI₁₁Star (coordTensor z) = 0 := by
  have hm := (mem_subspaceW2QConj_iff _).mp (coordTensor_mem_subspaceW2QConj z)
  obtain ⟨htr0, htr1, htr2⟩ := (isTraceless_iff _).mp hm.1
  have htr0' : ∀ k : Fin 3, entry (coordTensor z) 0 0 k =
      -(entry (coordTensor z) 1 1 k + entry (coordTensor z) 2 2 k) := fun k ↦ by
    have h := htr0 k; simp only [Fin.sum_univ_three] at h; linear_combination h
  have htr1' : ∀ j : Fin 3, entry (coordTensor z) 0 j 0 =
      -(entry (coordTensor z) 1 j 1 + entry (coordTensor z) 2 j 2) := fun j ↦ by
    have h := htr1 j; simp only [Fin.sum_univ_three] at h; linear_combination h
  have htr2' : ∀ i : Fin 3, entry (coordTensor z) i 0 0 =
      -(entry (coordTensor z) i 1 1 + entry (coordTensor z) i 2 2) := fun i ↦ by
    have h := htr2 i; simp only [Fin.sum_univ_three] at h; linear_combination h
  have h101 : entry (coordTensor z) 1 0 1 =
      entry (coordTensor z) 1 1 0 + entry (coordTensor z) 2 2 0 -
        entry (coordTensor z) 2 0 2 := by
    linear_combination htr1' 0 - htr0' 0
  have h011 : entry (coordTensor z) 0 1 1 =
      entry (coordTensor z) 1 1 0 + entry (coordTensor z) 2 2 0 -
        entry (coordTensor z) 0 2 2 := by
    linear_combination htr2' 0 - htr0' 0
  refine ⟨invI₁_coordTensor z, invI₁Star_coordTensor z, invI₂_coordTensor z,
    invI₂Star_coordTensor z,
    by rw [invI₃_of_isQCyclic hm.2],
    by rw [invI₃Star_of_isQCyclic hm.2, invI₂Star_coordTensor, mul_zero],
    by rw [invI₄_of_isQCyclic hm.2],
    by rw [invI₄Star_of_isQCyclic hm.2, invI₂Star_coordTensor, mul_zero],
    by rw [invI₅_of_isQCyclic hm.2, invI₁_coordTensor, mul_zero],
    by rw [invI₅Star_of_isQCyclic hm.2],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [invI₆_def, invI₆Star_def, invI₇_def, invI₇Star_def, invI₈_def, invI₈Star_def,
      invI₉_def, invI₉Star_def, invI₁₀_def, invI₁₀Star_def, invI₁₁_def, invI₁₁Star_def,
      Fin.sum_univ_three, htr0', htr1', htr2', h101, h011, map_neg, map_add, map_sub]
    ring

/-- The $5 \times 5$ matrix $(K_{AB})$ representing the symmetric bilinear form $K(u, v)$. -/
noncomputable def matK : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun A B : Fin 5 ↦
    match A.1, B.1 with
    | 0, 0 | 1, 1 | 2, 2 => 1
    | 3, 4 | 4, 3 => qRoot
    | _, _ => 0

theorem matK_apply (A B : Fin 5) :
    matK A B = match A.1, B.1 with
      | 0, 0 | 1, 1 | 2, 2 => 1
      | 3, 4 | 4, 3 => qRoot
      | _, _ => 0 := rfl

theorem bilinK_eq_matK (u v : Fin 5 → ℂ) :
    bilinK u v = ∑ A : Fin 5, ∑ B : Fin 5, matK A B * u A * v B := by
  simp [bilinK_def, Fin.sum_univ_five, matK_apply]
  ring

/-- Symmetry $K^{\mathsf{T}} = K$. -/
theorem matK_transpose : matKᵀ = matK := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Unitarity $K \in \mathrm{U}(5)$. -/
theorem matK_mem_unitaryGroup : matK ∈ Matrix.unitaryGroup (Fin 5) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_five, matK_apply,
      star_qRoot, qRoot_mul_qConj]

/-- Determinant $\det(K) = e^{i\pi/3}$ (primitive sixth root of unity). -/
theorem det_matK : matK.det = Complex.exp (Real.pi * Complex.I / 3) := by
  have hdet : matK.det = -qConj := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_five, Fin.sum_univ_four, Fin.sum_univ_three,
      Fin.succAbove, matK_apply]
    linear_combination qRoot_sq_eq_qConj
  rw [hdet, qConj_eq]
  have harg : (Real.pi * Complex.I / 3 : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

private noncomputable def matK2 : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of fun A B : Fin 5 ↦
  match A.1, B.1 with
  | 0, 0 | 1, 1 | 2, 2 => 1
  | 3, 3 | 4, 4 => qConj
  | _, _ => 0

private lemma matK_sq : matK ^ 2 = matK2 := by
  rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [matK2, matK_apply, Matrix.mul_apply, Fin.sum_univ_five, ← pow_two]

/-- Sixth-power identity $K^6 = I_5$. -/
theorem matK_pow_six : matK ^ 6 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, matK_sq, pow_three]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matK2, Matrix.mul_apply, Fin.sum_univ_five, ← pow_three]

/-- Explicit eigenvectors of $K$ with eigenvalues $1, 1, 1, q, -q$. -/
theorem matK_eigenvalues :
    matK *ᵥ ![1, 0, 0, 0, 0] = (1 : ℂ) • ![1, 0, 0, 0, 0] ∧
    matK *ᵥ ![0, 1, 0, 0, 0] = (1 : ℂ) • ![0, 1, 0, 0, 0] ∧
    matK *ᵥ ![0, 0, 1, 0, 0] = (1 : ℂ) • ![0, 0, 1, 0, 0] ∧
    matK *ᵥ ![0, 0, 0, 1, 1] = qRoot • ![0, 0, 0, 1, 1] ∧
    matK *ᵥ ![0, 0, 0, 1, -1] = (-qRoot) • ![0, 0, 0, 1, -1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    simp [matK_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five]

/-- Unitary transformation $\tilde K = \mathtt{U}^{\mathsf{T}} K \mathtt{U}$ preserves symmetry and
unitarity. -/
theorem matK_unitary_covariance (U : Matrix.unitaryGroup (Fin 5) ℂ) :
    let K' := U.1ᵀ * matK * U.1
    K'ᵀ = K' ∧ K' ∈ Matrix.unitaryGroup (Fin 5) ℂ ∧ K'.det = U.1.det ^ 2 * matK.det := by
  dsimp only
  have hU : U.1 * star U.1 = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  have hK : matK * star matK = 1 := Matrix.mem_unitaryGroup_iff.mp matK_mem_unitaryGroup
  have hUT : U.1ᵀ * star U.1ᵀ = 1 := by
    have hU' : star U.1 * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
    ext i j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.star_apply, Matrix.one_apply,
      eq_comm, mul_comm] using congrFun (congrFun hU' j) i
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.transpose_mul, matK_transpose, Matrix.mul_assoc]
  · rw [Matrix.mem_unitaryGroup_iff]
    calc (U.1ᵀ * matK * U.1) * star (U.1ᵀ * matK * U.1)
        = (U.1ᵀ * matK) * (U.1 * star U.1) * (star matK * star U.1ᵀ) := by
          simp only [star_mul, Matrix.mul_assoc]
      _ = U.1ᵀ * (matK * star matK) * star U.1ᵀ := by
          rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hK, Matrix.mul_one, hUT]
  · simp [Matrix.det_mul, Matrix.det_transpose]; ring

/-- Characteristic polynomial of $K$:
$\det(X I_5 - K) = (X - 1)^3 (X - q) (X + q)$, so the eigenvalues with algebraic
multiplicities are $1, 1, 1, q, -q$. -/
theorem matK_charpoly :
    matK.charpoly =
      (Polynomial.X - 1) ^ 3 * (Polynomial.X - Polynomial.C qRoot) *
        (Polynomial.X + Polynomial.C qRoot) := by
  have hm33 : matK 3 3 = 0 := rfl
  have hm34 : matK 3 4 = qRoot := rfl
  have hm43 : matK 4 3 = qRoot := rfl
  have hm44 : matK 4 4 = 0 := rfl
  rw [Matrix.charpoly]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, matK_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.reduceEq, ↓reduceIte,
    map_zero, map_one, sub_zero, mul_zero, zero_mul, add_zero, pow_zero]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.submatrix_apply, Matrix.charmatrix_apply, Matrix.diagonal_apply, matK_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc, Fin.succAbove_zero,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.reduceEq, ↓reduceIte,
    map_zero, map_one, sub_zero, mul_zero, zero_mul, add_zero, pow_zero]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_three]
  simp only [Matrix.submatrix_apply, Matrix.charmatrix_apply, Matrix.diagonal_apply, matK_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc, Fin.succAbove_zero,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.reduceEq, ↓reduceIte,
    map_zero, map_one, sub_zero, mul_zero, zero_mul, add_zero, pow_zero]
  rw [Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Matrix.charmatrix_apply, Matrix.diagonal_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc, Fin.reduceEq, ↓reduceIte,
    hm33, hm34, hm43, hm44, map_zero, sub_zero, zero_sub]
  ring

/-- Real orthogonal congruence preserves $K^6 = I_5$, $\det K$, and the characteristic polynomial
(hence the complete spectrum $\{1, 1, 1, q, -q\}$). -/
theorem matK_realOrthogonal_invariants (O : Matrix.orthogonalGroup (Fin 5) ℝ) :
    let Oc : Matrix (Fin 5) (Fin 5) ℂ := O.1.map Complex.ofReal
    let K' := Ocᵀ * matK * Oc
    K' ^ 6 = 1 ∧ K'.det = matK.det ∧ K'.charpoly = matK.charpoly := by
  dsimp only
  have hO : O.1ᵀ * O.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 5) ℝ).mp O.2
  have hO' : O.1 * O.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 5) ℝ).mp O.2
  have hOc : (O.1.map Complex.ofReal)ᵀ * O.1.map Complex.ofReal = 1 := by
    ext i j
    have hij := congrArg Complex.ofReal (congrFun (congrFun hO i) j)
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, apply_ite] using hij
  have hOc' : O.1.map Complex.ofReal * (O.1.map Complex.ofReal)ᵀ = 1 := by
    ext i j
    have hij := congrArg Complex.ofReal (congrFun (congrFun hO' i) j)
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, apply_ite] using hij
  have hdetO : O.1.det ^ 2 = 1 := by
    have hd := congrArg Matrix.det hO
    simpa [Matrix.det_mul, Matrix.det_transpose, ← pow_two] using hd
  have hdetOc : (O.1.map Complex.ofReal).det ^ 2 = 1 := by
    have hm : ((O.1.map Complex.ofRealHom).det) = Complex.ofReal O.1.det :=
      (RingHom.map_det Complex.ofRealHom O.1).symm
    change (O.1.map Complex.ofRealHom).det ^ 2 = 1
    rw [hm]; exact_mod_cast hdetO
  refine ⟨?_, ?_, ?_⟩
  · have hpow : ∀ n : ℕ, ((O.1.map Complex.ofReal)ᵀ * matK * O.1.map Complex.ofReal) ^ n =
        (O.1.map Complex.ofReal)ᵀ * matK ^ n * O.1.map Complex.ofReal := by
      intro n; induction n with
      | zero => simp [hOc]
      | succ n ih =>
        calc _ ^ (n + 1)
            = ((O.1.map Complex.ofReal)ᵀ * matK ^ n * O.1.map Complex.ofReal) *
                ((O.1.map Complex.ofReal)ᵀ * matK * O.1.map Complex.ofReal) := by
              rw [pow_succ, ih]
          _ = ((O.1.map Complex.ofReal)ᵀ * matK ^ n) *
                ((O.1.map Complex.ofReal) * (O.1.map Complex.ofReal)ᵀ) *
                (matK * O.1.map Complex.ofReal) := by
              simp only [Matrix.mul_assoc]
          _ = (O.1.map Complex.ofReal)ᵀ * (matK ^ n * matK) * O.1.map Complex.ofReal := by
              rw [hOc', Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [← pow_succ]
    rw [hpow 6, matK_pow_six, Matrix.mul_one, hOc]
  · calc (((O.1.map Complex.ofReal)ᵀ * matK * O.1.map Complex.ofReal).det)
        = (O.1.map Complex.ofReal)ᵀ.det * matK.det * (O.1.map Complex.ofReal).det := by
          simp [Matrix.det_mul]
      _ = ((O.1.map Complex.ofReal).det ^ 2) * matK.det := by
          rw [Matrix.det_transpose]; ring
      _ = matK.det := by rw [hdetOc, one_mul]
  · rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hOc', Matrix.one_mul]

/-- Real orthogonal congruence preserves eigenvalues of $K$. -/
theorem matK_realOrthogonal_eigenvalue_iff (O : Matrix.orthogonalGroup (Fin 5) ℝ) (μ : ℂ) :
    let Oc : Matrix (Fin 5) (Fin 5) ℂ := O.1.map Complex.ofReal
    let K' := Ocᵀ * matK * Oc
    (∃ v : Fin 5 → ℂ, v ≠ 0 ∧ K' *ᵥ v = μ • v) ↔
      (∃ v : Fin 5 → ℂ, v ≠ 0 ∧ matK *ᵥ v = μ • v) := by
  dsimp only
  have hO : O.1ᵀ * O.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 5) ℝ).mp O.2
  have hO' : O.1 * O.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 5) ℝ).mp O.2
  have hOc : (O.1.map Complex.ofReal)ᵀ * O.1.map Complex.ofReal = 1 := by
    ext i j
    have hij := congrArg Complex.ofReal (congrFun (congrFun hO i) j)
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, apply_ite] using hij
  have hOc' : O.1.map Complex.ofReal * (O.1.map Complex.ofReal)ᵀ = 1 := by
    ext i j
    have hij := congrArg Complex.ofReal (congrFun (congrFun hO' i) j)
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, apply_ite] using hij
  set Oc : Matrix (Fin 5) (Fin 5) ℂ := O.1.map Complex.ofReal
  constructor
  · rintro ⟨v, hv0, hv⟩
    refine ⟨Oc *ᵥ v, fun h0 ↦ hv0 ?_, ?_⟩
    · calc v = (1 : Matrix (Fin 5) (Fin 5) ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
        _ = (Ocᵀ * Oc) *ᵥ v := by rw [hOc]
        _ = Ocᵀ *ᵥ (Oc *ᵥ v) := (Matrix.mulVec_mulVec v Ocᵀ Oc).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    · calc matK *ᵥ (Oc *ᵥ v)
          = (1 * matK * Oc) *ᵥ v := by rw [Matrix.one_mul, Matrix.mulVec_mulVec]
        _ = (Oc * Ocᵀ * matK * Oc) *ᵥ v := by rw [hOc']
        _ = Oc *ᵥ ((Ocᵀ * matK * Oc) *ᵥ v) := by
            simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = Oc *ᵥ (μ • v) := by rw [hv]
        _ = μ • (Oc *ᵥ v) := Matrix.mulVec_smul Oc μ v
  · rintro ⟨v, hv0, hv⟩
    refine ⟨Ocᵀ *ᵥ v, fun h0 ↦ hv0 ?_, ?_⟩
    · calc v = (1 : Matrix (Fin 5) (Fin 5) ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
        _ = (Oc * Ocᵀ) *ᵥ v := by rw [hOc']
        _ = Oc *ᵥ (Ocᵀ *ᵥ v) := (Matrix.mulVec_mulVec v Oc Ocᵀ).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    · calc (Ocᵀ * matK * Oc) *ᵥ (Ocᵀ *ᵥ v)
          = (Ocᵀ * matK * (Oc * Ocᵀ)) *ᵥ v := by
            simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = (Ocᵀ * matK) *ᵥ v := by rw [hOc', Matrix.mul_one]
        _ = Ocᵀ *ᵥ (matK *ᵥ v) := (Matrix.mulVec_mulVec v Ocᵀ matK).symm
        _ = Ocᵀ *ᵥ (μ • v) := by rw [hv]
        _ = μ • (Ocᵀ *ᵥ v) := Matrix.mulVec_smul Ocᵀ μ v

/-- A third-order hypermatrix $T \in \mathfrak{T}^3$ is $I_2$-regular when
$I_2(T) = T_{ijk} T_{ikj} \neq 0$. -/
def IsI2Regular (T : T3) : Prop := invI₂ T ≠ 0

theorem isI2Regular_def (T : T3) : IsI2Regular T ↔ invI₂ T ≠ 0 := Iff.rfl

theorem isI2Regular_coordTensor_iff (z : Fin 5 → ℂ) :
    IsI2Regular (coordTensor z) ↔ quadFormK z ≠ 0 := by
  rw [isI2Regular_def, invI₂_coordTensor]

end InvariantFormK

/-! ### 3. Auxiliary Matrix $H$, $q$-Levi-Civita Tensor $\tau$, Clifford Algebra, and Theorem 2 -/

section RightBiunits

/-- Third-direction slice matrix $T^{(3)}_p = (T_{msp})_{m,s \in \{1,2,3\}}$. -/
def sliceThree (T : T3) (p : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun m s ↦ entry T m s p

theorem sliceThree_def (T : T3) (p m s : Fin 3) : sliceThree T p m s = entry T m s p := rfl

/-- Auxiliary $3 \times 3$ matrix $H_{pk} = \mathrm{Tr}(U^{(3)}_p V^{(3)}_k)$. -/
def auxMatH (U V : T3) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun p k ↦ Matrix.trace (sliceThree U p * sliceThree V k)

theorem auxMatH_def (U V : T3) (p k : Fin 3) :
    auxMatH U V p k = Matrix.trace (sliceThree U p * sliceThree V k) := rfl

/-- Factorization $(T \diamond U \diamond V)_{ijk} = T_{ijp} H_{pk}$ via the auxiliary
matrix $H$. -/
theorem diamond_entry_eq_mul_auxMatH (T U V : T3) (i j k : Fin 3) :
    entry (Hypermatrix.ternaryProd₃ T U V) i j k =
      ∑ p : Fin 3, entry T i j p * auxMatH U V p k := by
  simp only [entry_def, Hypermatrix.ternaryProd₃_apply, auxMatH_def, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, sliceThree_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- Diagonal entries $H_{pp} = \frac{q}{3} K(u, v)$ for $U = T(u), V = T(v)$. -/
theorem auxMatH_coord_diag (u v : Fin 5 → ℂ) (p : Fin 3) :
    auxMatH (coordTensor u) (coordTensor v) p p = (qRoot / 3) * bilinK u v := by
  fin_cases p <;>
    (simp only [auxMatH_def, Matrix.trace, Matrix.diag, Matrix.mul_apply, sliceThree_def,
       Fin.sum_univ_three, coordTensor_entry_formula, basisE0_entry, basisE1_entry,
       basisE2_entry, basisE3_entry, basisE4_entry, bilinK_def, Fin.zero_eta, Fin.mk_one,
       Fin.reduceFinMk]
     ring_nf
     simp only [inv_sqrt6_sq, inv_sqrt3_sq, qRoot_sq_eq_qConj, qConj_sq_eq_qRoot]
     ring)

/-- The $q$-analogue $\tau_{ijk}$ of the Levi-Civita symbol. -/
noncomputable def qLeviCivita : T3 := fun m ↦
  match m 0, m 1, m 2 with
  | 0, 1, 2 => qConj
  | 1, 2, 0 => qRoot
  | 2, 0, 1 => 1
  | 1, 0, 2 => -qConj
  | 2, 1, 0 => -qRoot
  | 0, 2, 1 => -1
  | _, _, _ => 0

theorem qLeviCivita_def (m : Fin 3 → Fin 3) :
    qLeviCivita m = match m 0, m 1, m 2 with
      | 0, 1, 2 => qConj | 1, 2, 0 => qRoot | 2, 0, 1 => 1
      | 1, 0, 2 => -qConj | 2, 1, 0 => -qRoot | 0, 2, 1 => -1
      | _, _, _ => 0 := rfl

private lemma qLeviCivita_entry (i j k : Fin 3) :
    entry qLeviCivita i j k = match i, j, k with
      | 0, 1, 2 => qConj | 1, 2, 0 => qRoot | 2, 0, 1 => 1
      | 1, 0, 2 => -qConj | 2, 1, 0 => -qRoot | 0, 2, 1 => -1
      | _, _, _ => 0 := rfl

/-- Cyclic and skew-symmetry properties of the $q$-Levi-Civita hypermatrix $\tau_{ijk}$, including
the transposition rules $\tau_{kji} = -\bar q \tau_{ijk}$ and $\tau_{ikj} = -q \tau_{ijk}$ on even
permutations. -/
theorem qLeviCivita_properties :
    (∀ i j k : Fin 3, entry qLeviCivita i j k = -entry qLeviCivita j i k) ∧
    (entry qLeviCivita 0 1 2 = qRoot * entry qLeviCivita 1 2 0 ∧
     entry qLeviCivita 1 2 0 = qRoot * entry qLeviCivita 2 0 1 ∧
     entry qLeviCivita 2 0 1 = qRoot * entry qLeviCivita 0 1 2) ∧
    (entry qLeviCivita 1 0 2 = qConj * entry qLeviCivita 0 2 1 ∧
     entry qLeviCivita 0 2 1 = qConj * entry qLeviCivita 2 1 0 ∧
     entry qLeviCivita 2 1 0 = qConj * entry qLeviCivita 1 0 2) ∧
    (entry qLeviCivita 2 1 0 = -qConj * entry qLeviCivita 0 1 2 ∧
     entry qLeviCivita 0 2 1 = -qConj * entry qLeviCivita 1 2 0 ∧
     entry qLeviCivita 1 0 2 = -qConj * entry qLeviCivita 2 0 1) ∧
    (entry qLeviCivita 0 2 1 = -qRoot * entry qLeviCivita 0 1 2 ∧
     entry qLeviCivita 1 0 2 = -qRoot * entry qLeviCivita 1 2 0 ∧
     entry qLeviCivita 2 1 0 = -qRoot * entry qLeviCivita 2 0 1) := by
  refine ⟨fun i j k ↦ ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [qLeviCivita, entry_def]
  all_goals
    simp [qLeviCivita, entry_def, ← pow_two]

private noncomputable abbrev offDiagFormula (u v : Fin 5 → ℂ) (p k : Fin 3) : ℂ :=
  (qRoot / 6) * (u ⟨k.val, by omega⟩ * v ⟨p.val, by omega⟩ -
    u ⟨p.val, by omega⟩ * v ⟨k.val, by omega⟩) +
  (1 / (3 * (Real.sqrt 2 : ℂ))) *
    ∑ r : Fin 3, entry qLeviCivita p k r *
      (u ⟨r.val, by omega⟩ * v 3 - u 3 * v ⟨r.val, by omega⟩) +
  (1 / (3 * (Real.sqrt 2 : ℂ))) *
    ∑ r : Fin 3, starRingEnd ℂ (entry qLeviCivita p k r) *
      (u ⟨r.val, by omega⟩ * v 4 - u 4 * v ⟨r.val, by omega⟩)

private lemma auxMatH_coord_offDiag_first3 (u v : Fin 5 → ℂ) {p k : Fin 3}
    (h : (p = 0 ∧ k = 1) ∨ (p = 0 ∧ k = 2) ∨ (p = 1 ∧ k = 0)) :
    auxMatH (coordTensor u) (coordTensor v) p k = offDiagFormula u v p k := by
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 := sqrt3_ne_zero
  have hsqrt6 : (Real.sqrt 6 : ℂ) = (Real.sqrt 3 : ℂ) * (Real.sqrt 2 : ℂ) := by
    exact_mod_cast (show Real.sqrt 6 = Real.sqrt 3 * Real.sqrt 2 by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num)
  have hsqrt3_sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hsqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hq_elim : qConj = -1 - qRoot := by linear_combination one_add_qRoot_add_qConj
  have hq_sq : qRoot ^ 2 = -1 - qRoot := by
    linear_combination qRoot_sq_eq_qConj + one_add_qRoot_add_qConj
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (simp only [offDiagFormula, auxMatH_def, Matrix.trace, Matrix.diag, Matrix.mul_apply,
       sliceThree_def, Fin.sum_univ_three, coordTensor_entry_formula, basisE0_entry,
       basisE1_entry, basisE2_entry, basisE3_entry, basisE4_entry, qLeviCivita_entry, hsqrt6,
       star_qConj, map_neg, map_one, map_zero]
     field_simp [hs2, hs3]
     ring_nf
     simp only [hsqrt3_sq, hsqrt2_sq, qRoot_sq_eq_qConj, hq_elim, Fin.val_zero, Fin.val_one,
       Fin.val_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
     ring_nf
     simp only [hq_sq]
     ring)

private lemma auxMatH_coord_offDiag_last3 (u v : Fin 5 → ℂ) {p k : Fin 3}
    (h : (p = 1 ∧ k = 2) ∨ (p = 2 ∧ k = 0) ∨ (p = 2 ∧ k = 1)) :
    auxMatH (coordTensor u) (coordTensor v) p k = offDiagFormula u v p k := by
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 := sqrt3_ne_zero
  have hsqrt6 : (Real.sqrt 6 : ℂ) = (Real.sqrt 3 : ℂ) * (Real.sqrt 2 : ℂ) := by
    exact_mod_cast (show Real.sqrt 6 = Real.sqrt 3 * Real.sqrt 2 by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num)
  have hsqrt3_sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hsqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hq_elim : qConj = -1 - qRoot := by linear_combination one_add_qRoot_add_qConj
  have hq_sq : qRoot ^ 2 = -1 - qRoot := by
    linear_combination qRoot_sq_eq_qConj + one_add_qRoot_add_qConj
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (simp only [offDiagFormula, auxMatH_def, Matrix.trace, Matrix.diag, Matrix.mul_apply,
       sliceThree_def, Fin.sum_univ_three, coordTensor_entry_formula, basisE0_entry,
       basisE1_entry, basisE2_entry, basisE3_entry, basisE4_entry, qLeviCivita_entry, hsqrt6,
       star_qRoot, map_neg, map_one, map_zero]
     field_simp [hs2, hs3]
     ring_nf
     simp only [hsqrt3_sq, hsqrt2_sq, qRoot_sq_eq_qConj, hq_elim, Fin.val_zero, Fin.val_one,
       Fin.val_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
     ring_nf
     simp only [hq_sq]
     ring)

/-- Off-diagonal entries $H_{pk}$ ($p \neq k$) in terms of $2 \times 2$ determinants and
$\tau_{pkr}$. -/
theorem auxMatH_coord_offDiag (u v : Fin 5 → ℂ) {p k : Fin 3} (hpk : p ≠ k) :
    auxMatH (coordTensor u) (coordTensor v) p k =
      (qRoot / 6) * (u ⟨k.val, by omega⟩ * v ⟨p.val, by omega⟩ -
        u ⟨p.val, by omega⟩ * v ⟨k.val, by omega⟩) +
      (1 / (3 * (Real.sqrt 2 : ℂ))) *
        ∑ r : Fin 3, entry qLeviCivita p k r *
          (u ⟨r.val, by omega⟩ * v 3 - u 3 * v ⟨r.val, by omega⟩) +
      (1 / (3 * (Real.sqrt 2 : ℂ))) *
        ∑ r : Fin 3, starRingEnd ℂ (entry qLeviCivita p k r) *
          (u ⟨r.val, by omega⟩ * v 4 - u 4 * v ⟨r.val, by omega⟩) := by
  change auxMatH (coordTensor u) (coordTensor v) p k = offDiagFormula u v p k
  fin_cases p <;> fin_cases k
  · exact absurd rfl hpk
  · exact auxMatH_coord_offDiag_first3 u v (Or.inl ⟨rfl, rfl⟩)
  · exact auxMatH_coord_offDiag_first3 u v (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact auxMatH_coord_offDiag_first3 u v (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · exact absurd rfl hpk
  · exact auxMatH_coord_offDiag_last3 u v (Or.inl ⟨rfl, rfl⟩)
  · exact auxMatH_coord_offDiag_last3 u v (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact auxMatH_coord_offDiag_last3 u v (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · exact absurd rfl hpk

/-- Skew-symmetry $H_{pk} = -H_{kp}$ for off-diagonal entries on $\mathfrak{T}^{3,\bar q}_2$. -/
theorem auxMatH_coord_skew (u v : Fin 5 → ℂ) {p k : Fin 3} (hpk : p ≠ k) :
    auxMatH (coordTensor u) (coordTensor v) p k =
      -auxMatH (coordTensor u) (coordTensor v) k p := by
  rw [auxMatH_coord_offDiag u v hpk, auxMatH_coord_offDiag u v hpk.symm]
  have htau : ∀ r : Fin 3, entry qLeviCivita p k r = -entry qLeviCivita k p r :=
    fun r ↦ qLeviCivita_properties.1 p k r
  simp_rw [htau, map_neg, neg_mul, Finset.sum_neg_distrib]
  ring

/-- Symmetric part $H_{\mathtt{symm}}$ of the auxiliary matrix $H$. -/
def auxMatHSymm (U V : T3) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun p k ↦ if p = k then auxMatH U V p p else 0

theorem auxMatHSymm_def (U V : T3) (p k : Fin 3) :
    auxMatHSymm U V p k = if p = k then auxMatH U V p p else 0 := rfl

/-- Skew-symmetric part $H_{\mathtt{skew}}$ of the auxiliary matrix $H$. -/
def auxMatHSkew (U V : T3) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun p k ↦ if p = k then 0 else auxMatH U V p k

theorem auxMatHSkew_def (U V : T3) (p k : Fin 3) :
    auxMatHSkew U V p k = if p = k then 0 else auxMatH U V p k := rfl

theorem auxMatH_eq_symm_add_skew (U V : T3) :
    auxMatH U V = auxMatHSymm U V + auxMatHSkew U V := by
  ext p k; by_cases h : p = k <;> simp [auxMatHSymm_def, auxMatHSkew_def, h]

theorem auxMatHSymm_transpose (U V : T3) : (auxMatHSymm U V)ᵀ = auxMatHSymm U V := by
  ext p k; by_cases h : p = k <;> simp [auxMatHSymm_def, h, eq_comm]

theorem auxMatHSkew_coord_transpose (u v : Fin 5 → ℂ) :
    (auxMatHSkew (coordTensor u) (coordTensor v))ᵀ =
      -auxMatHSkew (coordTensor u) (coordTensor v) := by
  ext p k; by_cases h : p = k
  · simp [auxMatHSkew_def, h]
  · simp [auxMatHSkew_def, h, Ne.symm h, auxMatH_coord_skew u v (Ne.symm h)]

/-- When $U = V = T(u)$, the skew-symmetric part vanishes and
$H_{pk} = \frac{q}{3} K(u, u)\,\delta_{pk}$. -/
theorem auxMatH_coord_self (u : Fin 5 → ℂ) :
    auxMatH (coordTensor u) (coordTensor u) =
      ((qRoot / 3) * quadFormK u) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext p k; by_cases h : p = k
  · subst h; simp [auxMatH_coord_diag, bilinK_self]
  · simp only [auxMatH_coord_offDiag u u h, Matrix.smul_apply, Matrix.one_apply, h, ↓reduceIte,
      smul_eq_mul, mul_zero, Fin.sum_univ_three]
    ring

/-- Quadratic map on $\mathbb{C}^5$ induced by $K(z, z)$, giving the Clifford algebra
`CliffordAlgebra quadMapK`. -/
noncomputable def quadMapK : QuadraticMap ℂ (Fin 5 → ℂ) ℂ where
  toFun := quadFormK
  toFun_smul a z := by simp only [quadFormK_def, Pi.smul_apply, smul_eq_mul]; ring
  exists_companion' :=
    ⟨{ toFun u :=
        { toFun v := 2 * bilinK u v
          map_add' v₁ v₂ := by simp only [bilinK_def, Pi.add_apply]; ring
          map_smul' a v := by
            simp only [bilinK_def, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
       map_add' u₁ u₂ := LinearMap.ext fun v ↦ by
         simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, bilinK_def,
           Pi.add_apply]
         ring
       map_smul' a u := LinearMap.ext fun v ↦ by
         simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, bilinK_def,
           Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
         ring },
     fun u v ↦ by
       simp only [quadFormK_def, bilinK_def, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
       ring⟩

theorem quadMapK_apply (z : Fin 5 → ℂ) : quadMapK z = quadFormK z := rfl

/-- Non-degeneracy of the quadratic form $K(z, z)$ on $\mathbb{C}^5$. -/
theorem quadMapK_nondegenerate :
    ∀ u : Fin 5 → ℂ, (∀ v : Fin 5 → ℂ, QuadraticMap.polar quadMapK u v = 0) → u = 0 := by
  intro u hu
  have hpol : ∀ v, QuadraticMap.polar quadMapK u v = 2 * bilinK u v := fun v ↦ by
    simp only [QuadraticMap.polar, quadMapK_apply, quadFormK_def, bilinK_def, Pi.add_apply]; ring
  have h0 : u 0 = 0 := by
    have h := hu ![1, 0, 0, 0, 0]; rw [hpol] at h
    suffices h' : 2 * u 0 = 0 by linear_combination h' / 2
    simpa [bilinK_def, Fin.sum_univ_five] using h
  have h1 : u 1 = 0 := by
    have h := hu ![0, 1, 0, 0, 0]; rw [hpol] at h
    suffices h' : 2 * u 1 = 0 by linear_combination h' / 2
    simpa [bilinK_def, Fin.sum_univ_five] using h
  have h2 : u 2 = 0 := by
    have h := hu ![0, 0, 1, 0, 0]; rw [hpol] at h
    suffices h' : 2 * u 2 = 0 by linear_combination h' / 2
    simpa [bilinK_def, Fin.sum_univ_five] using h
  have hq : qRoot ≠ 0 := by
    intro h; have := qRoot_mul_qConj; rw [h, zero_mul] at this; exact zero_ne_one this
  have h3 : u 3 = 0 := by
    have h := hu ![0, 0, 0, 0, 1]; rw [hpol] at h
    suffices h' : 2 * (qRoot * u 3) = 0 from
      mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hq) (by linear_combination h')
    simpa [bilinK_def, Fin.sum_univ_five] using h
  have h4 : u 4 = 0 := by
    have h := hu ![0, 0, 0, 1, 0]; rw [hpol] at h
    suffices h' : 2 * (qRoot * u 4) = 0 from
      mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hq) (by linear_combination h')
    simpa [bilinK_def, Fin.sum_univ_five] using h
  funext i; fin_cases i <;> assumption

/-- Fundamental Clifford relation $\iota(z)^2 = K(z, z) \cdot 1$ in `CliffordAlgebra quadMapK`. -/
theorem clifford_quadMapK_sq (z : Fin 5 → ℂ) :
    CliffordAlgebra.ι quadMapK z * CliffordAlgebra.ι quadMapK z =
      algebraMap ℂ (CliffordAlgebra quadMapK) (quadFormK z) :=
  CliffordAlgebra.ι_sq_scalar quadMapK z

/-- Identity $T \diamond U \diamond U = \frac{q I_2(U)}{3}\,T$ for every
$U \in \mathfrak{T}^{3,\bar q}_2$ and $T \in \mathfrak{T}^3$. -/
theorem ternaryProd₃_self_of_mem_subspaceW2QConj {U : T3} (hU : U ∈ subspaceW2QConj.toSubmodule)
    (T : T3) :
    Hypermatrix.ternaryProd₃ T U U = ((qRoot * invI₂ U) / 3) • T := by
  obtain ⟨u, rfl, _⟩ := existsUnique_coordTensor_of_mem hU
  apply hypermatrix3_ext; intro i j k
  rw [diamond_entry_eq_mul_auxMatH, auxMatH_coord_self, invI₂_coordTensor]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, entry_smul]
  ring

/-- **Theorem 2 (Abramov, Section 5)**: Let $U \in \mathfrak{T}^{3,\bar q}_2$ be an $I_2$-regular
traceless $q$-cyclic hypermatrix ($I_2(U) \neq 0$). For any square root $\alpha \in \mathbb{C}$ of
$\frac{3}{q I_2(U)}$ (i.e., $\alpha^2 = \frac{3}{q I_2(U)}$), the rescaled hypermatrix
$\hat U = \alpha U$ is a right biunit of the ternary algebra $(\mathfrak{T}^3, \diamond)$:
$$T \diamond \hat U \diamond \hat U = T \quad \text{for all } T \in \mathfrak{T}^3.$$ -/
theorem isRightBiunit_smul_of_isI2Regular {U : T3} (hU : U ∈ subspaceW2QConj.toSubmodule)
    (hreg : IsI2Regular U) {α : ℂ} (hα : α ^ 2 = 3 / (qRoot * invI₂ U)) :
    Semiheap.IsRightBiunit (⟨α • U⟩ : Hypermatrix.HypermatrixRightSwapProd (Fin 3) ℂ) := by
  intro T
  apply Hypermatrix.HypermatrixRightSwapProd.ext
  change Hypermatrix.ternaryProd₃ T.val (α • U) (α • U) = T.val
  have hq : qRoot ≠ 0 := by
    intro h; have := qRoot_mul_qConj; rw [h, zero_mul] at this; exact zero_ne_one this
  have hqI : qRoot * invI₂ U ≠ 0 := mul_ne_zero hq hreg
  have hlin : Hypermatrix.ternaryProd₃ T.val (α • U) (α • U) =
      (α ^ 2) • Hypermatrix.ternaryProd₃ T.val U U := by
    apply hypermatrix3_ext; intro i j k
    simp only [entry_def, Hypermatrix.ternaryProd₃_apply, Hypermatrix.tripleEntry_def,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hlin, ternaryProd₃_self_of_mem_subspaceW2QConj hU T.val, smul_smul, hα]
  rw [isI2Regular_def] at hreg
  have hcancel : (3 / (qRoot * invI₂ U)) * ((qRoot * invI₂ U) / 3) = 1 := by
    field_simp [hqI, hreg]
  rw [hcancel, one_smul]

/-- Existence form of Theorem 2 using an algebraic square root
$\hat U = \sqrt{\frac{3}{q I_2(U)}}\,U$. -/
theorem exists_rightBiunit_of_isI2Regular {U : T3} (hU : U ∈ subspaceW2QConj.toSubmodule)
    (hreg : IsI2Regular U) :
    ∃ α : ℂ, α ^ 2 = 3 / (qRoot * invI₂ U) ∧
      Semiheap.IsRightBiunit (⟨α • U⟩ : Hypermatrix.HypermatrixRightSwapProd (Fin 3) ℂ) := by
  obtain ⟨α, hα⟩ := IsAlgClosed.isSquare (3 / (qRoot * invI₂ U))
  have hα2 : α ^ 2 = 3 / (qRoot * invI₂ U) := by rw [pow_two, ← hα]
  exact ⟨α, hα2, isRightBiunit_smul_of_isI2Regular hU hreg hα2⟩

/-- Explicit non-degenerate right biunit constructed from the first basis vector $E_1$
($I_2(E_1) = 1 \neq 0$). -/
theorem basisE0_isI2Regular : IsI2Regular (basisE 0) := by
  have heq : coordTensor ![1, 0, 0, 0, 0] = basisE 0 := by
    simp [coordTensor_def, Fin.sum_univ_five]
  rw [isI2Regular_def, ← heq, invI₂_coordTensor, quadFormK_def]
  simp

end RightBiunits

end Papers.arxiv_2405_17907
