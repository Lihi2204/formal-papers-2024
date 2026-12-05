module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phil Howlett and Anatoli Torokhti,
   "Optimal approximation of a large matrix by a sum of projected linear mappings on prescribed
   subspaces", Electronic Journal of Linear Algebra, Vol. 40, pp. 585-605 (2024),
   DOI: 10.13001/ela.2024.8645, arXiv:2412.10614 (v1), https://arxiv.org/abs/2412.10614.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.PartitionedPinv
public import Papers.arxiv_2412_10614.BilinearApproximation

/-!
# Elementary Block Operations Scheme (EBOS) and Progressive Orthogonalization

Formalizes Sections 2 and 4.1–4.4 of Phil Howlett and Anatoli Torokhti,
*Optimal approximation of a large matrix by a sum of projected linear mappings on prescribed
subspaces* (`main.tex`, `arXiv:2412.10614v1`):

1. **Two-system decomposition**: equivalence between the bilinear normal equation
   `Bᴴ * B * X * C * Cᴴ = Bᴴ * A * Cᴴ` and the coupled one-sided systems `Y * C * Cᴴ = A * Cᴴ`
   and `Bᴴ * B * X = Bᴴ * Y`.
2. **Baksalary–Baksalary basis and two-block shear (`\label{ss:tbe}`, Theorem 1 `\label{t:4.1}`)**:
   six-way equivalence on Euclidean spaces (`ebos_theorem1_tfae`) and elementary two-block row
   orthogonalization (`ebos_two_block_shear_reduction`).
3. **Progressive row EBOS reduction and Theorem 2**:
   recursive row-block orthogonalization `ebosRowStepBlocks`, elementary lower-unitriangular shears
   `ebosRowShearStep` and cumulative product `ebosRowTransform` (`F = F_{q-1} ⋯ F₁`), Gram
   block-diagonalization `F * (C * Cᴴ) * Fᴴ = D_C`, blockwise pseudoinverse decoupling of
   `C^{(q-1)}`, right EBOS solution `Y_+ = A * Cᴴ * Fᴴ * D_C.pinv * F = A * (C^{(q-1)}).pinv * F`,
   Frobenius optimality (`isRightFrobeniusMinimizer_ebosRightSol`), Observations 1–5, and Remark
   1 showing `Y_+ ≠ Y₀` and non-preservation of minimum norms under `F`
   (`ebosRow_remark1_obs4_obs5_witness`).
4. **Progressive column EBOS reduction and Theorem 3**:
   dual column-block orthogonalization `ebosColStepBlocks`, elementary upper-unitriangular shears
   `ebosColShearStep` and cumulative product `ebosColTransform` (`E = E₁ ⋯ E_{p-1}`), Gram
   block-diagonalization `Eᴴ * (Bᴴ * B) * E = D_B`, left EBOS solution
   `X_+ = E * D_B.pinv * Eᴴ * Bᴴ * Y = E * (B^{(p-1)}).pinv * Y`, Frobenius optimality
   (`isLeftFrobeniusMinimizer_ebosLeftSol`), Observations 1–5, and a complex counterexample to the
   printed `⇒` arrows in Section 4.3 Observations 4–5 (`ebosCol_obs4_obs5_counterexample`).
5. **End-to-end EBOS algorithm (Algorithm 1)**: `ebosBilinearSol` and block
   components `ebosBilinearBlockSol` solving Problems 1 and 2.

## Main declarations

- `Papers.arxiv_2412_10614.bilinear_normal_eq_of_right_and_left`,
  `Papers.arxiv_2412_10614.bilinear_normal_eq_iff_exists_intermediate`.
- `Papers.arxiv_2412_10614.ebos_theorem1_tfae`,
  `Papers.arxiv_2412_10614.ebos_two_block_shear_reduction`.
- `Papers.arxiv_2412_10614.ebosRowStepBlocks`,
  `Papers.arxiv_2412_10614.ebosRowFinalBlocks`,
  `Papers.arxiv_2412_10614.ebosRowFinal`,
  `Papers.arxiv_2412_10614.ebosRowShearStep`,
  `Papers.arxiv_2412_10614.ebosRowTransform`,
  `Papers.arxiv_2412_10614.ebosRowTransformInv`,
  `Papers.arxiv_2412_10614.ebosRowGramDiag`,
  `Papers.arxiv_2412_10614.ebosRowGramDiagPinv`,
  `Papers.arxiv_2412_10614.ebosRightSol`,
  `Papers.arxiv_2412_10614.ebosRightSol_normal_eq`,
  `Papers.arxiv_2412_10614.isRightFrobeniusMinimizer_ebosRightSol`,
  `Papers.arxiv_2412_10614.ebosRow_remark1_obs4_obs5_witness`.
- `Papers.arxiv_2412_10614.ebosColStepBlocks`,
  `Papers.arxiv_2412_10614.ebosColFinalBlocks`,
  `Papers.arxiv_2412_10614.ebosColFinal`,
  `Papers.arxiv_2412_10614.ebosColShearStep`,
  `Papers.arxiv_2412_10614.ebosColTransform`,
  `Papers.arxiv_2412_10614.ebosColTransformInv`,
  `Papers.arxiv_2412_10614.ebosColGramDiag`,
  `Papers.arxiv_2412_10614.ebosColGramDiagPinv`,
  `Papers.arxiv_2412_10614.ebosLeftSol`,
  `Papers.arxiv_2412_10614.ebosLeftSol_normal_eq`,
  `Papers.arxiv_2412_10614.isLeftFrobeniusMinimizer_ebosLeftSol`,
  `Papers.arxiv_2412_10614.ebosCol_obs4_obs5_counterexample`.
- `Papers.arxiv_2412_10614.ebosBilinearSol`,
  `Papers.arxiv_2412_10614.ebosBilinearBlockSol`,
  `Papers.arxiv_2412_10614.ebosBilinearSol_normal_eq`,
  `Papers.arxiv_2412_10614.isBilinearFrobeniusMinimizer_ebosBilinearSol`,
  `Papers.arxiv_2412_10614.isBlockBilinearFrobeniusMinimizer_ebosBilinearBlockSol`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.10614v1`):
- Section 2 (`\label{s:cont}`, lines 304–327): `bilinear_normal_eq_of_right_and_left`,
  `bilinear_normal_eq_iff_exists_intermediate`.
- Section 4.1 (`\label{ss:tbe}`, lines 355–396): `ebos_theorem1_tfae`,
  `ebos_two_block_shear_reduction`.
- Section 4.2 (`\label{ss:ebosycctact}`, lines 474–690):
  `ebosRowStepBlocks` through `ebosRow_remark1_obs4_obs5_witness`.
- Section 4.3 (`\label{ss:bxy}`, lines 692–760):
  `ebosColStepBlocks` through `ebosCol_obs4_obs5_counterexample`.
- Section 4.4 (`\label{ss:ebosa}`, Algorithm 1, lines 761–786):
  `ebosBilinearSol` through `bilinearApproxSum_ebosBilinearBlockSol_eq_pinv`.

## Formalization Notes

In Section 4.3 (`\label{ss:bxy}`, lines 752–753), Observations 4 and 5 are printed with positive
implication arrows `⇒` (`‖W₀‖ = min ‖W‖ ⇒ ‖E W₀‖ = min ‖X‖ = ‖X₀‖` and
`‖X₀‖ = min ‖X‖ ⇒ ‖E⁻¹ X₀‖ = min ‖W‖ = ‖W₀‖`), whereas the non-unitary shear `E` does not
preserve Frobenius norms (`ebosCol_obs4_obs5_counterexample` proves the negated `⇏` statements).
-/

@[expose] public section

open scoped Matrix ComplexOrder InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2412_10614

open Matrix

/-! ### 1. Two-System Decomposition -/

section TwoSystemDecomposition

variable {𝕜 m n g h : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype g] [Fintype h]

/-- **Two-system normal-equation decoupling (Section 2, line 306)**: if `Y` solves `Y * C * Cᴴ =
A * Cᴴ` and `X` solves `Bᴴ * B * X = Bᴴ * Y`, then `X` solves `Bᴴ * B * X * C * Cᴴ = Bᴴ * A * Cᴴ`
and is a bilinear Frobenius minimizer for `(A, B, C)`. -/
theorem bilinear_normal_eq_of_right_and_left {A : Matrix m n 𝕜} {B : Matrix m g 𝕜}
    {C : Matrix h n 𝕜} {Y : Matrix m h 𝕜} {X : Matrix g h 𝕜}
    (hY : Y * C * Cᴴ = A * Cᴴ) (hX : Bᴴ * B * X = Bᴴ * Y) :
    Bᴴ * B * X * C * Cᴴ = Bᴴ * A * Cᴴ ∧ IsBilinearFrobeniusMinimizer A B C X := by
  have hnorm : Bᴴ * B * X * C * Cᴴ = Bᴴ * A * Cᴴ := by
    calc Bᴴ * B * X * C * Cᴴ
        = (Bᴴ * B * X) * C * Cᴴ := rfl
      _ = Bᴴ * Y * C * Cᴴ := by rw [hX]
      _ = Bᴴ * (Y * C * Cᴴ) := by simp only [Matrix.mul_assoc]
      _ = Bᴴ * (A * Cᴴ) := by rw [hY]
      _ = Bᴴ * A * Cᴴ := by simp only [Matrix.mul_assoc]
  exact ⟨hnorm, isBilinearFrobeniusMinimizer_iff_normal_eq.mpr hnorm⟩

/-- `Bᴴ * B * X * C * Cᴴ = Bᴴ * A * Cᴴ` holds if and only if there exists `Y : Matrix m h 𝕜`
solving both `Y * C * Cᴴ = A * Cᴴ` and `Bᴴ * B * X = Bᴴ * Y`. -/
theorem bilinear_normal_eq_iff_exists_intermediate {A : Matrix m n 𝕜} {B : Matrix m g 𝕜}
    {C : Matrix h n 𝕜} {X : Matrix g h 𝕜} :
    Bᴴ * B * X * C * Cᴴ = Bᴴ * A * Cᴴ ↔
      ∃ Y : Matrix m h 𝕜, Y * C * Cᴴ = A * Cᴴ ∧ Bᴴ * B * X = Bᴴ * Y := by
  refine ⟨fun hX ↦ ⟨A * C.pinv + B * X - B * B.pinv * A * C.pinv, ?_, ?_⟩,
    fun ⟨_, hY, hX⟩ ↦ (bilinear_normal_eq_of_right_and_left hY hX).1⟩
  · have hmul := bilinear_normal_eq_iff_mul_eq.mp hX
    calc (A * C.pinv + B * X - B * B.pinv * A * C.pinv) * C * Cᴴ
        = A * C.pinv * C * Cᴴ + (B * X * C - B * B.pinv * A * C.pinv * C) * Cᴴ := by
            simp only [Matrix.add_mul, Matrix.sub_mul]
            abel
      _ = A * (C.pinv * C * Cᴴ) := by
            rw [hmul, sub_self, Matrix.zero_mul, add_zero]
            simp only [Matrix.mul_assoc]
      _ = A * Cᴴ := by rw [pinv_mul_self_mul_conjTranspose]
  · have hBpinv : Bᴴ * (B * B.pinv * A * C.pinv) = Bᴴ * (A * C.pinv) := by
      calc Bᴴ * (B * B.pinv * A * C.pinv)
          = (Bᴴ * B * B.pinv) * (A * C.pinv) := by simp only [Matrix.mul_assoc]
        _ = Bᴴ * (A * C.pinv) := by rw [conjTranspose_mul_self_mul_pinv]
    rw [Matrix.mul_sub, Matrix.mul_add, hBpinv, ← Matrix.mul_assoc Bᴴ B X]
    abel

end TwoSystemDecomposition

/-! ### 2. Baksalary–Baksalary Basis and Two-Block Shear (`\label{ss:tbe}`, Theorem 1) -/

section TheoremOne

variable {𝕜 m₁ m₂ n : Type*} [RCLike 𝕜]
  [Fintype m₁] [Fintype m₂] [Fintype n] [DecidableEq m₁] [DecidableEq m₂] [DecidableEq n]

/-- **Theorem 1 (`\label{t:4.1}`, Baksalary–Baksalary 2007)**: six-way equivalence for
`R = fromRows R₁ R₂` and `S = fromCols R₁.pinv R₂.pinv` on Euclidean inner product spaces. -/
theorem ebos_theorem1_tfae (R₁ : Matrix m₁ n 𝕜) (R₂ : Matrix m₂ n 𝕜) :
    List.TFAE
      [fromCols R₁.pinv R₂.pinv = (fromRows R₁ R₂).pinv,
       IsInnerInverse (fromRows R₁ R₂) (fromCols R₁.pinv R₂.pinv),
       (LinearMap.ker R₂.toEuclideanLin)ᗮ ≤ LinearMap.ker R₁.toEuclideanLin,
       LinearMap.range R₂ᴴ.toEuclideanLin ≤ LinearMap.ker R₁.toEuclideanLin,
       (LinearMap.ker R₁.toEuclideanLin)ᗮ ≤ LinearMap.ker R₂.toEuclideanLin,
       LinearMap.range R₁ᴴ.toEuclideanLin ≤ LinearMap.ker R₂.toEuclideanLin] := by
  refine List.tfae_of_forall (b := (R₁ * R₂ᴴ = 0)) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact fromCols_pinv_eq_pinv_fromRows_iff R₁ R₂
  · exact isInnerInverse_fromRows_fromCols_pinv_iff R₁ R₂
  · exact orthogonal_ker_toEuclideanLin_le_ker_iff R₁ R₂
  · exact range_conjTranspose_toEuclideanLin_le_ker_iff R₁ R₂
  · exact (orthogonal_ker_toEuclideanLin_le_ker_iff R₂ R₁).trans
      (mul_conjTranspose_eq_zero_comm R₁ R₂).symm
  · exact (range_conjTranspose_toEuclideanLin_le_ker_iff R₂ R₁).trans
      (mul_conjTranspose_eq_zero_comm R₁ R₂).symm

/-- **Elementary two-block row orthogonalization (Section 4.1, lines 382–395)**: setting
`F₁ = rowOrthoShear R₁ R₂` and `R₂^{(1)} = R₂ * (1 - R₁.pinv * R₁)` yields
`R₂^{(1)} * R₁.pinv = 0`, `LinearMap.range R₁.pinv.toEuclideanLin ≤
LinearMap.ker R₂^{(1)}.toEuclideanLin`, and `(F₁ * fromRows R₁ R₂).pinv =
fromCols R₁.pinv R₂^{(1)}.pinv`. -/
theorem ebos_two_block_shear_reduction (R₁ : Matrix m₁ n 𝕜) (R₂ : Matrix m₂ n 𝕜) :
    (R₂ * (1 - R₁.pinv * R₁)) * R₁.pinv = 0 ∧
      LinearMap.range R₁.pinv.toEuclideanLin ≤
        LinearMap.ker (R₂ * (1 - R₁.pinv * R₁)).toEuclideanLin ∧
      (rowOrthoShear R₁ R₂ * fromRows R₁ R₂).pinv =
        fromCols R₁.pinv (R₂ * (1 - R₁.pinv * R₁)).pinv := by
  have horth : (R₂ * (1 - R₁.pinv * R₁)) * R₁ᴴ = 0 :=
    mul_one_sub_pinv_mul_mul_conjTranspose R₁ R₂
  have hcomp : R₁.pinv.toEuclideanLin =
      R₁ᴴ.toEuclideanLin ∘ₗ (R₁ * R₁ᴴ).pinv.toEuclideanLin := by
    ext x i
    rw [pinv_eq_conjTranspose_mul_pinv_self_mul_conjTranspose R₁]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVec_mulVec]
  have hrange : LinearMap.range R₁.pinv.toEuclideanLin ≤
      LinearMap.ker (R₂ * (1 - R₁.pinv * R₁)).toEuclideanLin := by
    rw [hcomp]
    exact le_trans (LinearMap.range_comp_le_range _ _)
      ((range_conjTranspose_toEuclideanLin_le_ker_iff (R₂ * (1 - R₁.pinv * R₁)) R₁).mpr horth)
  exact ⟨mul_one_sub_pinv_mul_mul_pinv R₁ R₂, hrange, pinv_rowOrthoShear_mul_fromRows R₁ R₂⟩

end TheoremOne

/-! ### 3. Progressive Row EBOS Reduction and Theorem 2 -/

section ProgressiveRowSteps

variable {q : ℕ} {h : Fin q → Type*} {n R : Type*}
  [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [∀ j, Fintype (h j)] [Fintype n] [DecidableEq n]

/-- Progressive row-block orthogonalization iterates `C_j^{(s)}` (0-indexed stage `s : ℕ`,
block `j : Fin q`): at stage `r`, blocks `j > r` are right-multiplied by
`1 - (C_r^{(r)}).pinv * C_r^{(r)}` while blocks `j ≤ r` remain unchanged. -/
noncomputable def ebosRowStepBlocks (C : ∀ j : Fin q, Matrix (h j) n R) :
    ℕ → ∀ j : Fin q, Matrix (h j) n R
  | 0, j => C j
  | r + 1, j =>
    if hr : r < j.val then
      ebosRowStepBlocks C r j *
        (1 - (ebosRowStepBlocks C r ⟨r, Nat.lt_trans hr j.isLt⟩).pinv *
          ebosRowStepBlocks C r ⟨r, Nat.lt_trans hr j.isLt⟩)
    else
      ebosRowStepBlocks C r j

/-- Initial stage `ebosRowStepBlocks C 0 j = C j`. -/
@[simp] theorem ebosRowStepBlocks_zero (C : ∀ j : Fin q, Matrix (h j) n R) (j : Fin q) :
    ebosRowStepBlocks C 0 j = C j := rfl

/-- Active update `ebosRowStepBlocks C (r + 1) j` when `r < j.val`. -/
theorem ebosRowStepBlocks_succ_of_lt (C : ∀ j : Fin q, Matrix (h j) n R) {r : ℕ} {j : Fin q}
    (hr : r < j.val) :
    ebosRowStepBlocks C (r + 1) j =
      ebosRowStepBlocks C r j *
        (1 - (ebosRowStepBlocks C r ⟨r, Nat.lt_trans hr j.isLt⟩).pinv *
          ebosRowStepBlocks C r ⟨r, Nat.lt_trans hr j.isLt⟩) := by
  simp [ebosRowStepBlocks, hr]

/-- Frozen step `ebosRowStepBlocks C (r + 1) j = ebosRowStepBlocks C r j` when `j.val ≤ r`. -/
theorem ebosRowStepBlocks_succ_of_le (C : ∀ j : Fin q, Matrix (h j) n R) {r : ℕ} {j : Fin q}
    (hr : j.val ≤ r) :
    ebosRowStepBlocks C (r + 1) j = ebosRowStepBlocks C r j := by
  simp [ebosRowStepBlocks, Nat.not_lt.mpr hr]

/-- Once `j.val ≤ s`, block `j` is frozen: `ebosRowStepBlocks C s j = ebosRowStepBlocks C j.val j`.
-/
theorem ebosRowStepBlocks_eq_of_le (C : ∀ j : Fin q, Matrix (h j) n R) {s : ℕ} {j : Fin q}
    (hs : j.val ≤ s) :
    ebosRowStepBlocks C s j = ebosRowStepBlocks C j.val j := by
  induction s, hs using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [ebosRowStepBlocks_succ_of_le C hk, ih]

/-- Final orthogonalized row blocks `C_j^{(j)}` (corresponding to `C_{r}^{(r-1)}` for `r = 1,…,q`
in 1-indexed notation). -/
noncomputable def ebosRowFinalBlocks (C : ∀ j : Fin q, Matrix (h j) n R) (j : Fin q) :
    Matrix (h j) n R :=
  ebosRowStepBlocks C j.val j

/-- Definitional formula for `ebosRowFinalBlocks`. -/
theorem ebosRowFinalBlocks_def (C : ∀ j : Fin q, Matrix (h j) n R) (j : Fin q) :
    ebosRowFinalBlocks C j = ebosRowStepBlocks C j.val j := rfl

/-- Final row-orthogonalized matrix `C^{(q-1)} = sigmaFromRows (ebosRowFinalBlocks C)`. -/
noncomputable def ebosRowFinal (C : ∀ j : Fin q, Matrix (h j) n R) : Matrix (Σ j, h j) n R :=
  sigmaFromRows (ebosRowFinalBlocks C)

/-- Definitional formula for `ebosRowFinal`. -/
theorem ebosRowFinal_def (C : ∀ j : Fin q, Matrix (h j) n R) :
    ebosRowFinal C = sigmaFromRows (ebosRowFinalBlocks C) := rfl

/-- Consolidated lower block vector `C_{r+1,c}^{(r)}` (`\eqref{eq:4.2}`–`\eqref{eq:4.4}`) stacking
all blocks `j` with `r ≤ j.val` at stage `r`. -/
noncomputable def ebosRowTailBlocks (C : ∀ j : Fin q, Matrix (h j) n R) (r : ℕ) :
    Matrix (Σ j : {j : Fin q // r ≤ j.val}, h j.val) n R :=
  sigmaFromRows (fun j : {j : Fin q // r ≤ j.val} ↦ ebosRowStepBlocks C r j.val)

/-- Consolidated tail recurrence (`\eqref{eq:4.3}`): for `r + 1 < q`, stacking the `j ≥ r + 1`
blocks at stage `r + 1` equals stacking the `j ≥ r + 1` blocks at stage `r` multiplied on the
right by `1 - (C_r^{(r)}).pinv * C_r^{(r)}`. -/
theorem ebosRowTailBlocks_succ (C : ∀ j : Fin q, Matrix (h j) n R) {r : ℕ} (hr : r + 1 < q) :
    ebosRowTailBlocks C (r + 1) =
      sigmaFromRows (fun j : {j : Fin q // r + 1 ≤ j.val} ↦ ebosRowStepBlocks C r j.val) *
        (1 - (ebosRowStepBlocks C r ⟨r, Nat.lt_of_succ_lt hr⟩).pinv *
          ebosRowStepBlocks C r ⟨r, Nat.lt_of_succ_lt hr⟩) := by
  rw [ebosRowTailBlocks, sigmaFromRows_mul]
  congr 1
  funext j
  exact ebosRowStepBlocks_succ_of_lt C j.2

/-- Stage-`s` orthogonality invariant: for all `i, j : Fin q` with `i.val < s` and `i.val < j.val`,
`ebosRowStepBlocks C s j * (ebosRowStepBlocks C s i)ᴴ = 0`. -/
theorem ebosRowStepBlocks_orthogonal_lt (C : ∀ j : Fin q, Matrix (h j) n R) (s : ℕ) :
    ∀ {i j : Fin q}, i.val < s → i.val < j.val →
      ebosRowStepBlocks C s j * (ebosRowStepBlocks C s i)ᴴ = 0 := by
  induction s with
  | zero => intro _ _ hi; omega
  | succ k ih =>
    intro i j hi hij
    have hik : i.val ≤ k := Nat.lt_succ_iff.mp hi
    rw [ebosRowStepBlocks_succ_of_le C hik]
    rcases lt_or_eq_of_le hik with hlt | rfl
    · have hih : ebosRowStepBlocks C k j * (ebosRowStepBlocks C k i)ᴴ = 0 := ih hlt hij
      by_cases hkj : k < j.val
      · rw [ebosRowStepBlocks_succ_of_lt C hkj]
        let X := ebosRowStepBlocks C k ⟨k, Nat.lt_trans hkj j.isLt⟩
        have hXi : X * (ebosRowStepBlocks C k i)ᴴ = 0 := ih hlt hlt
        have hPX : (1 - X.pinv * X) * (ebosRowStepBlocks C k i)ᴴ =
            (ebosRowStepBlocks C k i)ᴴ := by
          rw [Matrix.sub_mul, Matrix.one_mul, ← conjTranspose_mul_pinv_mul_conjTranspose X]
          simp only [Matrix.mul_assoc, hXi, Matrix.mul_zero, sub_zero]
        rw [Matrix.mul_assoc, hPX, hih]
      · rw [ebosRowStepBlocks_succ_of_le C (Nat.not_lt.mp hkj), hih]
    · rw [ebosRowStepBlocks_succ_of_lt C hij]
      exact mul_one_sub_pinv_mul_mul_conjTranspose (ebosRowStepBlocks C i.val i)
        (ebosRowStepBlocks C i.val j)

/-- **Pairwise orthogonality of final row blocks (lines 556 and 661)**: for all `i ≠ j`,
`ebosRowFinalBlocks C i * (ebosRowFinalBlocks C j)ᴴ = 0`. -/
theorem ebosRowFinalBlocks_orthogonal (C : ∀ j : Fin q, Matrix (h j) n R) {i j : Fin q}
    (hij : i ≠ j) :
    ebosRowFinalBlocks C i * (ebosRowFinalBlocks C j)ᴴ = 0 := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · rw [mul_conjTranspose_eq_zero_comm]
    have hstep := ebosRowStepBlocks_orthogonal_lt C j.val hlt hlt
    rwa [ebosRowStepBlocks_eq_of_le C (Nat.le_of_lt hlt)] at hstep
  · have hstep := ebosRowStepBlocks_orthogonal_lt C i.val hgt hgt
    rwa [ebosRowStepBlocks_eq_of_le C (Nat.le_of_lt hgt)] at hstep

/-- Block-diagonal Gram matrix `D_C = diag(D_{C,11}, …, D_{C,qq})` (`\eqref{eq:4.6}`). -/
noncomputable def ebosRowGramDiag (C : ∀ j : Fin q, Matrix (h j) n R) :
    Matrix (Σ j, h j) (Σ j, h j) R :=
  blockDiagonal' (fun j ↦ ebosRowFinalBlocks C j * (ebosRowFinalBlocks C j)ᴴ)

/-- Definitional formula for `ebosRowGramDiag`. -/
theorem ebosRowGramDiag_def (C : ∀ j : Fin q, Matrix (h j) n R) :
    ebosRowGramDiag C =
      blockDiagonal' (fun j ↦ ebosRowFinalBlocks C j * (ebosRowFinalBlocks C j)ᴴ) := rfl

/-- Block-diagonal Gram pseudoinverse `D_C^\dagger = diag(D_{C,11}^\dagger, …, D_{C,qq}^\dagger)`
(`\eqref{eq:4.6}`). -/
noncomputable def ebosRowGramDiagPinv (C : ∀ j : Fin q, Matrix (h j) n R) :
    Matrix (Σ j, h j) (Σ j, h j) R :=
  blockDiagonal' (fun j ↦ (ebosRowFinalBlocks C j * (ebosRowFinalBlocks C j)ᴴ).pinv)

/-- Definitional formula for `ebosRowGramDiagPinv`. -/
theorem ebosRowGramDiagPinv_def (C : ∀ j : Fin q, Matrix (h j) n R) :
    ebosRowGramDiagPinv C =
      blockDiagonal' (fun j ↦ (ebosRowFinalBlocks C j * (ebosRowFinalBlocks C j)ᴴ).pinv) := rfl

/-- `ebosRowGramDiagPinv C = (ebosRowGramDiag C).pinv`. -/
theorem ebosRowGramDiagPinv_eq_pinv (C : ∀ j : Fin q, Matrix (h j) n R) :
    ebosRowGramDiagPinv C = (ebosRowGramDiag C).pinv := by
  rw [ebosRowGramDiagPinv_def, ebosRowGramDiag_def, pinv_blockDiagonal']

/-- **Blockwise Moore–Penrose pseudoinverse of `C^{(q-1)}` (line 324 & line 685)**:
`(ebosRowFinal C).pinv = sigmaFromCols (fun j ↦ (ebosRowFinalBlocks C j).pinv)` and
`(ebosRowFinal C)ᴴ * ebosRowGramDiagPinv C = (ebosRowFinal C).pinv`. -/
theorem pinv_ebosRowFinal (C : ∀ j : Fin q, Matrix (h j) n R) :
    (ebosRowFinal C).pinv = sigmaFromCols (fun j ↦ (ebosRowFinalBlocks C j).pinv) ∧
      (ebosRowFinal C)ᴴ * ebosRowGramDiagPinv C = (ebosRowFinal C).pinv :=
  pinv_sigmaFromRows_of_ortho fun _ _ hij ↦ ebosRowFinalBlocks_orthogonal C hij

end ProgressiveRowSteps

section ProgressiveRowTransforms

variable {q : ℕ} {h : Fin q → Type*} {n R : Type*}
  [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [∀ j, Fintype (h j)] [∀ j, DecidableEq (h j)] [Fintype n] [DecidableEq n]

/-- Assemble an indexed family of block matrices `M i j : Matrix (d i) (d j) α` into a single
block matrix over `Σ i, d i`. -/
def blockOfBlocks {ι : Type*} {d : ι → Type*} {α : Type*}
    (M : ∀ i j, Matrix (d i) (d j) α) : Matrix (Σ i, d i) (Σ j, d j) α :=
  Matrix.of fun ⟨i, a⟩ ⟨j, b⟩ ↦ M i j a b

private lemma blockOfBlocks_mul_apply {ι : Type*} {d : ι → Type*} {α : Type*}
    [Fintype ι] [∀ i, Fintype (d i)] [Semiring α]
    (M₁ M₂ : ∀ i j, Matrix (d i) (d j) α) (i k : ι) (a : d i) (c : d k) :
    (blockOfBlocks M₁ * blockOfBlocks M₂) ⟨i, a⟩ ⟨k, c⟩ = (∑ j, M₁ i j * M₂ j k) a c := by
  simp [blockOfBlocks, Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma,
    Matrix.sum_apply]

private lemma blockOfBlocks_mul_sigmaFromRows_apply {ι p : Type*} {d : ι → Type*} {α : Type*}
    [Fintype ι] [∀ i, Fintype (d i)] [Semiring α]
    (M : ∀ i j, Matrix (d i) (d j) α) (v : ∀ j, Matrix (d j) p α) (i : ι) (a : d i) (c : p) :
    (blockOfBlocks M * sigmaFromRows v) ⟨i, a⟩ c = (∑ j, M i j * v j) a c := by
  simp [blockOfBlocks, sigmaFromRows_apply, Matrix.mul_apply, ← Finset.univ_sigma_univ,
    Finset.sum_sigma, Matrix.sum_apply]

/-- Block entries of the `r`-th elementary lower-unitriangular row shear with scalar `s`. -/
noncomputable def rowShearBlocks (C : ∀ j : Fin q, Matrix (h j) n R) (r : Fin q)
    (s : R) (i j : Fin q) : Matrix (h i) (h j) R :=
  if hij : i = j then
    hij ▸ (1 : Matrix (h i) (h i) R)
  else if hrj : r = j ∧ r < i then
    hrj.1 ▸ (s • (ebosRowStepBlocks C r.val i * (ebosRowStepBlocks C r.val r).pinv))
  else
    0

/-- Elementary lower-unitriangular block shear `F_{r+1}` (`\eqref{eq:4.5}`, 0-indexed `r : Fin q`)
eliminating the coupling between row block `r` and all subsequent blocks `i > r`. -/
noncomputable def ebosRowShearStep (C : ∀ j : Fin q, Matrix (h j) n R) (r : Fin q) :
    Matrix (Σ j, h j) (Σ j, h j) R :=
  blockOfBlocks (rowShearBlocks C r (-1))

/-- Explicit inverse `F_{r+1}^{-1}` of `ebosRowShearStep C r`. -/
noncomputable def ebosRowShearStepInv (C : ∀ j : Fin q, Matrix (h j) n R) (r : Fin q) :
    Matrix (Σ j, h j) (Σ j, h j) R :=
  blockOfBlocks (rowShearBlocks C r 1)

private lemma rowShearBlocks_mul_neg (C : ∀ j : Fin q, Matrix (h j) n R) (r : Fin q) (s : R) :
    blockOfBlocks (rowShearBlocks C r s) * blockOfBlocks (rowShearBlocks C r (-s)) = 1 := by
  ext ⟨i, a⟩ ⟨k, d⟩
  rw [blockOfBlocks_mul_apply]
  by_cases hik : i = k
  · subst hik
    have hsum : (∑ j : Fin q, rowShearBlocks C r s i j * rowShearBlocks C r (-s) j i) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp [rowShearBlocks]
      · intro j _ hji
        by_cases hrj : r = j ∧ r < i
        · rcases hrj with ⟨rfl, hri⟩
          simp [rowShearBlocks, hji]
        · simp [rowShearBlocks, hji.symm, hrj]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [hsum, Matrix.one_apply, Matrix.one_apply]
    by_cases had : a = d <;> simp [had]
  · have hne : (⟨i, a⟩ : Σ j, h j) ≠ ⟨k, d⟩ := fun h ↦ hik (congrArg Sigma.fst h)
    rw [Matrix.one_apply_ne hne]
    by_cases hrk : r = k ∧ r < i
    · rcases hrk with ⟨rfl, hri⟩
      have hir : i ≠ r := ne_of_gt hri
      have hsum : (∑ j : Fin q, rowShearBlocks C r s i j * rowShearBlocks C r (-s) j r) = 0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hrem : (∑ j ∈ Finset.univ.erase i,
            rowShearBlocks C r s i j * rowShearBlocks C r (-s) j r) =
            rowShearBlocks C r s i r * rowShearBlocks C r (-s) r r := by
          rw [Finset.sum_eq_single r]
          · intro j hj hjr
            have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            have hnot : ¬ (r = j ∧ r < i) := fun h ↦ hjr h.1.symm
            simp [rowShearBlocks, hji.symm, hnot]
          · intro hr; exact False.elim (hr (Finset.mem_erase.mpr ⟨hir.symm, Finset.mem_univ r⟩))
        rw [hrem]
        simp [rowShearBlocks, hir, hri, neg_smul]
      rw [hsum, Matrix.zero_apply]
    · have hsum : (∑ j : Fin q, rowShearBlocks C r s i j * rowShearBlocks C r (-s) j k) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hij : i = j
        · subst hij
          simp [rowShearBlocks, hik, hrk]
        · by_cases hrj : r = j ∧ r < i
          · rcases hrj with ⟨rfl, hri⟩
            have hrk' : r ≠ k := fun h ↦ hrk ⟨h, hri⟩
            simp [rowShearBlocks, hrk']
          · simp [rowShearBlocks, hij, hrj]
      rw [hsum, Matrix.zero_apply]

/-- Right-inverse identity `ebosRowShearStep C r * ebosRowShearStepInv C r = 1`. -/
@[simp, grind =] theorem ebosRowShearStep_mul_ebosRowShearStepInv
    (C : ∀ j : Fin q, Matrix (h j) n R) (r : Fin q) :
    ebosRowShearStep C r * ebosRowShearStepInv C r = 1 := by
  simpa [ebosRowShearStep, ebosRowShearStepInv] using rowShearBlocks_mul_neg C r (-1)

/-- Left-inverse identity `ebosRowShearStepInv C r * ebosRowShearStep C r = 1`. -/
@[simp, grind =] theorem ebosRowShearStepInv_mul_ebosRowShearStep
    (C : ∀ j : Fin q, Matrix (h j) n R) (r : Fin q) :
    ebosRowShearStepInv C r * ebosRowShearStep C r = 1 := by
  simpa [ebosRowShearStep, ebosRowShearStepInv] using rowShearBlocks_mul_neg C r 1

/-- Every elementary row shear `ebosRowShearStep C r` is a unit. -/
theorem isUnit_ebosRowShearStep (C : ∀ j : Fin q, Matrix (h j) n R) (r : Fin q) :
    IsUnit (ebosRowShearStep C r) :=
  ⟨⟨ebosRowShearStep C r, ebosRowShearStepInv C r,
    ebosRowShearStep_mul_ebosRowShearStepInv C r,
    ebosRowShearStepInv_mul_ebosRowShearStep C r⟩, rfl⟩

/-- Applying `ebosRowShearStep C r` on the left advances `sigmaFromRows (ebosRowStepBlocks C r.val)`
to `sigmaFromRows (ebosRowStepBlocks C (r.val + 1))`. -/
theorem ebosRowShearStep_mul_sigmaFromRows (C : ∀ j : Fin q, Matrix (h j) n R) (r : Fin q) :
    ebosRowShearStep C r * sigmaFromRows (ebosRowStepBlocks C r.val) =
      sigmaFromRows (ebosRowStepBlocks C (r.val + 1)) := by
  ext ⟨i, a⟩ c
  rw [ebosRowShearStep, blockOfBlocks_mul_sigmaFromRows_apply, sigmaFromRows_apply]
  by_cases hri : r < i
  · have hir : i ≠ r := ne_of_gt hri
    have hsum : (∑ j : Fin q, rowShearBlocks C r (-1) i j * ebosRowStepBlocks C r.val j) =
        ebosRowStepBlocks C (r.val + 1) i := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hrem : (∑ j ∈ Finset.univ.erase i,
          rowShearBlocks C r (-1) i j * ebosRowStepBlocks C r.val j) =
          rowShearBlocks C r (-1) i r * ebosRowStepBlocks C r.val r := by
        rw [Finset.sum_eq_single r]
        · intro j hj hjr
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          have hnot : ¬ (r = j ∧ r < i) := fun h ↦ hjr h.1.symm
          simp [rowShearBlocks, hji.symm, hnot]
        · intro hr; exact False.elim (hr (Finset.mem_erase.mpr ⟨hir.symm, Finset.mem_univ r⟩))
      rw [hrem, ebosRowStepBlocks_succ_of_lt C hri]
      simp [rowShearBlocks, hir, hri, Matrix.mul_assoc, sub_eq_add_neg, Matrix.mul_add]
    rw [hsum]
  · have hsum : (∑ j : Fin q, rowShearBlocks C r (-1) i j * ebosRowStepBlocks C r.val j) =
        ebosRowStepBlocks C (r.val + 1) i := by
      rw [Finset.sum_eq_single i]
      · simp [rowShearBlocks, ebosRowStepBlocks_succ_of_le C (Nat.not_lt.mp hri)]
      · intro j _ hji
        have hnot : ¬ (r = j ∧ r < i) := fun h ↦ hri h.2
        simp [rowShearBlocks, hji.symm, hnot]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [hsum]

/-- Prefix product `F_k ⋯ F_1` of the first `k` elementary row shears. -/
noncomputable def ebosRowTransformPrefix (C : ∀ j : Fin q, Matrix (h j) n R) :
    ℕ → Matrix (Σ j, h j) (Σ j, h j) R
  | 0 => 1
  | k + 1 =>
    if hk : k < q then
      ebosRowShearStep C ⟨k, hk⟩ * ebosRowTransformPrefix C k
    else
      ebosRowTransformPrefix C k

/-- Prefix inverse product `F_1^{-1} ⋯ F_k^{-1}` of the first `k` elementary row shears. -/
noncomputable def ebosRowTransformInvPrefix (C : ∀ j : Fin q, Matrix (h j) n R) :
    ℕ → Matrix (Σ j, h j) (Σ j, h j) R
  | 0 => 1
  | k + 1 =>
    if hk : k < q then
      ebosRowTransformInvPrefix C k * ebosRowShearStepInv C ⟨k, hk⟩
    else
      ebosRowTransformInvPrefix C k

/-- Cumulative unit-lower-block-triangular row transformation `F = F_{q-1} ⋯ F_1`
(`ebosRowTransformPrefix C q`, where the last factor `r = q - 1` is the identity). -/
noncomputable def ebosRowTransform (C : ∀ j : Fin q, Matrix (h j) n R) :
    Matrix (Σ j, h j) (Σ j, h j) R :=
  ebosRowTransformPrefix C q

/-- Definitional formula for `ebosRowTransform`. -/
theorem ebosRowTransform_def (C : ∀ j : Fin q, Matrix (h j) n R) :
    ebosRowTransform C = ebosRowTransformPrefix C q := rfl

/-- Explicit inverse `F^{-1} = F_1^{-1} ⋯ F_{q-1}^{-1}` of `ebosRowTransform C`. -/
noncomputable def ebosRowTransformInv (C : ∀ j : Fin q, Matrix (h j) n R) :
    Matrix (Σ j, h j) (Σ j, h j) R :=
  ebosRowTransformInvPrefix C q

/-- Definitional formula for `ebosRowTransformInv`. -/
theorem ebosRowTransformInv_def (C : ∀ j : Fin q, Matrix (h j) n R) :
    ebosRowTransformInv C = ebosRowTransformInvPrefix C q := rfl

private lemma ebosRowTransformPrefix_mul_inv (C : ∀ j : Fin q, Matrix (h j) n R) (k : ℕ) :
    ebosRowTransformPrefix C k * ebosRowTransformInvPrefix C k = 1 := by
  induction k with
  | zero => simp [ebosRowTransformPrefix, ebosRowTransformInvPrefix]
  | succ k ih =>
    by_cases hk : k < q
    · simp only [ebosRowTransformPrefix, ebosRowTransformInvPrefix, hk, ↓reduceDIte]
      calc ebosRowShearStep C ⟨k, hk⟩ * ebosRowTransformPrefix C k *
              (ebosRowTransformInvPrefix C k * ebosRowShearStepInv C ⟨k, hk⟩)
          = ebosRowShearStep C ⟨k, hk⟩ *
              (ebosRowTransformPrefix C k * ebosRowTransformInvPrefix C k) *
              ebosRowShearStepInv C ⟨k, hk⟩ := by simp only [Matrix.mul_assoc]
        _ = 1 := by
              rw [ih, Matrix.mul_one, ebosRowShearStep_mul_ebosRowShearStepInv]
    · simp only [ebosRowTransformPrefix, ebosRowTransformInvPrefix, hk, ↓reduceDIte, ih]

private lemma ebosRowTransformInvPrefix_mul (C : ∀ j : Fin q, Matrix (h j) n R) (k : ℕ) :
    ebosRowTransformInvPrefix C k * ebosRowTransformPrefix C k = 1 := by
  induction k with
  | zero => simp [ebosRowTransformPrefix, ebosRowTransformInvPrefix]
  | succ k ih =>
    by_cases hk : k < q
    · simp only [ebosRowTransformPrefix, ebosRowTransformInvPrefix, hk, ↓reduceDIte]
      calc ebosRowTransformInvPrefix C k * ebosRowShearStepInv C ⟨k, hk⟩ *
              (ebosRowShearStep C ⟨k, hk⟩ * ebosRowTransformPrefix C k)
          = ebosRowTransformInvPrefix C k *
              (ebosRowShearStepInv C ⟨k, hk⟩ * ebosRowShearStep C ⟨k, hk⟩) *
              ebosRowTransformPrefix C k := by simp only [Matrix.mul_assoc]
        _ = 1 := by
              rw [ebosRowShearStepInv_mul_ebosRowShearStep, Matrix.mul_one, ih]
    · simp only [ebosRowTransformPrefix, ebosRowTransformInvPrefix, hk, ↓reduceDIte, ih]

/-- Right-inverse identity `ebosRowTransform C * ebosRowTransformInv C = 1`. -/
@[simp, grind =] theorem ebosRowTransform_mul_ebosRowTransformInv
    (C : ∀ j : Fin q, Matrix (h j) n R) :
    ebosRowTransform C * ebosRowTransformInv C = 1 :=
  ebosRowTransformPrefix_mul_inv C q

/-- Left-inverse identity `ebosRowTransformInv C * ebosRowTransform C = 1`. -/
@[simp, grind =] theorem ebosRowTransformInv_mul_ebosRowTransform
    (C : ∀ j : Fin q, Matrix (h j) n R) :
    ebosRowTransformInv C * ebosRowTransform C = 1 :=
  ebosRowTransformInvPrefix_mul C q

/-- `ebosRowTransform C` is invertible (`IsUnit (ebosRowTransform C)`). -/
theorem isUnit_ebosRowTransform (C : ∀ j : Fin q, Matrix (h j) n R) :
    IsUnit (ebosRowTransform C) :=
  ⟨⟨ebosRowTransform C, ebosRowTransformInv C,
    ebosRowTransform_mul_ebosRowTransformInv C,
    ebosRowTransformInv_mul_ebosRowTransform C⟩, rfl⟩

/-- `(ebosRowTransform C)⁻¹ = ebosRowTransformInv C`. -/
@[simp, grind =] theorem inv_ebosRowTransform (C : ∀ j : Fin q, Matrix (h j) n R) :
    (ebosRowTransform C)⁻¹ = ebosRowTransformInv C :=
  inv_eq_right_inv (ebosRowTransform_mul_ebosRowTransformInv C)

private lemma ebosRowTransformPrefix_mul_sigmaFromRows (C : ∀ j : Fin q, Matrix (h j) n R)
    {k : ℕ} (hk : k ≤ q) :
    ebosRowTransformPrefix C k * sigmaFromRows C =
      sigmaFromRows (ebosRowStepBlocks C k) := by
  induction k with
  | zero => simp [ebosRowTransformPrefix, ebosRowStepBlocks]
  | succ k ih =>
    have hkq : k < q := Nat.lt_of_succ_le hk
    simp only [ebosRowTransformPrefix, hkq, ↓reduceDIte]
    rw [Matrix.mul_assoc, ih (Nat.le_of_lt hkq), ebosRowShearStep_mul_sigmaFromRows C ⟨k, hkq⟩]

/-- **Progressive row reduction identity (line 669)**: `F * C = C^{(q-1)}`. -/
theorem ebosRowTransform_mul_sigmaFromRows (C : ∀ j : Fin q, Matrix (h j) n R) :
    ebosRowTransform C * sigmaFromRows C = ebosRowFinal C := by
  rw [ebosRowTransform_def, ebosRowTransformPrefix_mul_sigmaFromRows C (le_refl q),
    ebosRowFinal_def]
  congr 1
  funext j
  exact ebosRowStepBlocks_eq_of_le C (Nat.le_of_lt j.isLt)

/-- **Gram block-diagonalization (`\eqref{eq:4.8}`, line 671)**:
`F * (C * Cᴴ) * Fᴴ = D_C`. -/
theorem ebosRowTransform_mul_gram_mul_conjTranspose (C : ∀ j : Fin q, Matrix (h j) n R) :
    ebosRowTransform C * (sigmaFromRows C * (sigmaFromRows C)ᴴ) * (ebosRowTransform C)ᴴ =
      ebosRowGramDiag C := by
  calc ebosRowTransform C * (sigmaFromRows C * (sigmaFromRows C)ᴴ) * (ebosRowTransform C)ᴴ
      = (ebosRowTransform C * sigmaFromRows C) * (ebosRowTransform C * sigmaFromRows C)ᴴ := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = ebosRowFinal C * (ebosRowFinal C)ᴴ := by rw [ebosRowTransform_mul_sigmaFromRows]
    _ = ebosRowGramDiag C :=
          (sigmaFromRows_mul_conjTranspose_eq_blockDiagonal'_iff (ebosRowFinalBlocks C)).mpr
            fun _ _ hij ↦ ebosRowFinalBlocks_orthogonal C hij

/-- **EBOS right-system solution `Y_+ = A * Cᴴ * Fᴴ * D_C^\dagger * F` (`\eqref{eq:4.7}`)**:
defined for any `A : Matrix m n R` and row-block family `C : ∀ j : Fin q, Matrix (h j) n R`. -/
noncomputable def ebosRightSol {m : Type*} (A : Matrix m n R)
    (C : ∀ j : Fin q, Matrix (h j) n R) : Matrix m (Σ j, h j) R :=
  A * (sigmaFromRows C)ᴴ * (ebosRowTransform C)ᴴ * ebosRowGramDiagPinv C * ebosRowTransform C

/-- Definitional formula for `ebosRightSol`. -/
theorem ebosRightSol_def {m : Type*} (A : Matrix m n R)
    (C : ∀ j : Fin q, Matrix (h j) n R) :
    ebosRightSol A C =
      A * (sigmaFromRows C)ᴴ * (ebosRowTransform C)ᴴ * ebosRowGramDiagPinv C *
        ebosRowTransform C := rfl

/-- Equivalent factored form `Y_+ = A * (C^{(q-1)}).pinv * F` (line 685). -/
theorem ebosRightSol_eq_mul_final_pinv {m : Type*} (A : Matrix m n R)
    (C : ∀ j : Fin q, Matrix (h j) n R) :
    ebosRightSol A C = A * (ebosRowFinal C).pinv * ebosRowTransform C := by
  rw [ebosRightSol_def, Matrix.mul_assoc A (sigmaFromRows C)ᴴ (ebosRowTransform C)ᴴ,
    ← conjTranspose_mul, ebosRowTransform_mul_sigmaFromRows,
    Matrix.mul_assoc A (ebosRowFinal C)ᴴ (ebosRowGramDiagPinv C), (pinv_ebosRowFinal C).2]

/-- **Theorem 2 (`\label{t:4.2}`, normal-equation part)**:
`ebosRightSol A C` satisfies `Y_+ * C * Cᴴ = A * Cᴴ`. -/
theorem ebosRightSol_normal_eq {m : Type*} (A : Matrix m n R)
    (C : ∀ j : Fin q, Matrix (h j) n R) :
    ebosRightSol A C * sigmaFromRows C * (sigmaFromRows C)ᴴ = A * (sigmaFromRows C)ᴴ := by
  let F := ebosRowTransform C
  let Finv := ebosRowTransformInv C
  let C0 := sigmaFromRows C
  have hFH : Fᴴ * Finvᴴ = 1 := by
    rw [← conjTranspose_mul, ebosRowTransformInv_mul_ebosRowTransform, conjTranspose_one]
  have hGram : F * (C0 * C0ᴴ) * Fᴴ = ebosRowGramDiag C :=
    ebosRowTransform_mul_gram_mul_conjTranspose C
  have hCf : ebosRowFinal C * (ebosRowFinal C)ᴴ = ebosRowGramDiag C :=
    (sigmaFromRows_mul_conjTranspose_eq_blockDiagonal'_iff (ebosRowFinalBlocks C)).mpr
      fun _ _ hij ↦ ebosRowFinalBlocks_orthogonal C hij
  have hright : (ebosRowFinal C)ᴴ * ((ebosRowFinal C * (ebosRowFinal C)ᴴ).pinv *
      (ebosRowFinal C * (ebosRowFinal C)ᴴ)) = (ebosRowFinal C)ᴴ := by
    rw [← Matrix.mul_assoc (ebosRowFinal C)ᴴ,
      conjTranspose_mul_pinv_mul_conjTranspose (ebosRowFinal C),
      ← Matrix.mul_assoc, pinv_mul_self_mul_conjTranspose]
  calc ebosRightSol A C * C0 * C0ᴴ
      = A * C0ᴴ * Fᴴ * ebosRowGramDiagPinv C * (F * (C0 * C0ᴴ) * Fᴴ) * Finvᴴ := by
          simp only [ebosRightSol, F, Finv, C0, Matrix.mul_assoc, hFH, Matrix.mul_one]
    _ = A * (ebosRowFinal C)ᴴ *
          ((ebosRowFinal C * (ebosRowFinal C)ᴴ).pinv * (ebosRowFinal C * (ebosRowFinal C)ᴴ)) *
          Finvᴴ := by
          rw [hGram, ebosRowGramDiagPinv_eq_pinv, ← hCf,
            Matrix.mul_assoc A C0ᴴ Fᴴ, ← conjTranspose_mul, ebosRowTransform_mul_sigmaFromRows,
            Matrix.mul_assoc (A * (ebosRowFinal C)ᴴ)]
    _ = (A * C0ᴴ) * (Fᴴ * Finvᴴ) := by
          rw [Matrix.mul_assoc A (ebosRowFinal C)ᴴ, hright, ← ebosRowTransform_mul_sigmaFromRows,
            conjTranspose_mul]
          dsimp only [C0, F]
          simp only [Matrix.mul_assoc]
    _ = A * C0ᴴ := by rw [hFH, Matrix.mul_one]

/-- **Section 4.2, Observation 1 (line 679)**: under `Z = Y * F⁻¹`,
`Y * C * Cᴴ = A * Cᴴ ↔ Z * D_C = A * (C^{(q-1)})ᴴ`. -/
theorem ebosRow_obs1_iff {m : Type*} (A : Matrix m n R)
    (C : ∀ j : Fin q, Matrix (h j) n R) (Y : Matrix m (Σ j, h j) R) :
    Y * sigmaFromRows C * (sigmaFromRows C)ᴴ = A * (sigmaFromRows C)ᴴ ↔
      (Y * (ebosRowTransform C)⁻¹) * ebosRowGramDiag C = A * (ebosRowFinal C)ᴴ := by
  let F := ebosRowTransform C
  let Finv := ebosRowTransformInv C
  let C0 := sigmaFromRows C
  have hFH : Fᴴ * Finvᴴ = 1 := by
    rw [← conjTranspose_mul, ebosRowTransformInv_mul_ebosRowTransform, conjTranspose_one]
  have hGram : F * (C0 * C0ᴴ) * Fᴴ = ebosRowGramDiag C :=
    ebosRowTransform_mul_gram_mul_conjTranspose C
  have hCF : A * C0ᴴ * Fᴴ = A * (ebosRowFinal C)ᴴ := by
    rw [Matrix.mul_assoc, ← conjTranspose_mul, ebosRowTransform_mul_sigmaFromRows]
  have hLHS : (Y * F⁻¹) * ebosRowGramDiag C = Y * C0 * C0ᴴ * Fᴴ := by
    rw [inv_ebosRowTransform]
    calc (Y * Finv) * ebosRowGramDiag C
        = Y * ((Finv * F) * (C0 * C0ᴴ) * Fᴴ) := by rw [← hGram]; simp only [Matrix.mul_assoc]
      _ = Y * C0 * C0ᴴ * Fᴴ := by
          rw [ebosRowTransformInv_mul_ebosRowTransform, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
  rw [hLHS, ← hCF]
  refine ⟨fun h ↦ congrArg (· * Fᴴ) h, fun h ↦ ?_⟩
  calc Y * C0 * C0ᴴ = (Y * C0 * C0ᴴ) * (Fᴴ * Finvᴴ) := by rw [hFH, Matrix.mul_one]
    _ = (Y * C0 * C0ᴴ * Fᴴ) * Finvᴴ := by simp only [Matrix.mul_assoc]
    _ = (A * C0ᴴ * Fᴴ) * Finvᴴ := by rw [h]
    _ = A * C0ᴴ := by rw [Matrix.mul_assoc (A * C0ᴴ), hFH, Matrix.mul_one]

/-- **Section 4.2, Observation 2 (line 680)**: `Z₀ = A * (C^{(q-1)})ᴴ * D_C.pinv` solves
`Z₀ * D_C = A * (C^{(q-1)})ᴴ` and `(Z₀ * F) * C * Cᴴ = A * Cᴴ`. -/
theorem ebosRow_obs2 {m : Type*} (A : Matrix m n R)
    (C : ∀ j : Fin q, Matrix (h j) n R) :
    let Z₀ := A * (ebosRowFinal C)ᴴ * (ebosRowGramDiag C).pinv
    Z₀ * ebosRowGramDiag C = A * (ebosRowFinal C)ᴴ ∧
      (Z₀ * ebosRowTransform C) * sigmaFromRows C * (sigmaFromRows C)ᴴ =
        A * (sigmaFromRows C)ᴴ := by
  intro Z₀
  have hY : Z₀ * ebosRowTransform C = ebosRightSol A C := by
    simp only [Z₀, ebosRightSol_def, ebosRowGramDiagPinv_eq_pinv,
      Matrix.mul_assoc A (sigmaFromRows C)ᴴ (ebosRowTransform C)ᴴ,
      ← conjTranspose_mul, ebosRowTransform_mul_sigmaFromRows]
  have hnorm : (Z₀ * ebosRowTransform C) * sigmaFromRows C * (sigmaFromRows C)ᴴ =
      A * (sigmaFromRows C)ᴴ := by
    rw [hY]; exact ebosRightSol_normal_eq A C
  have hZ : Z₀ * ebosRowGramDiag C = A * (ebosRowFinal C)ᴴ := by
    have h1 := (ebosRow_obs1_iff A C (Z₀ * ebosRowTransform C)).mp hnorm
    rwa [inv_ebosRowTransform, Matrix.mul_assoc Z₀, ebosRowTransform_mul_ebosRowTransformInv,
      Matrix.mul_one] at h1
  exact ⟨hZ, hnorm⟩

/-- **Section 4.2, Observation 3 (line 681)**: `Y₀ = A * Cᴴ * (C * Cᴴ).pinv` solves
`Y₀ * C * Cᴴ = A * Cᴴ` and `(Y₀ * F⁻¹) * D_C = A * (C^{(q-1)})ᴴ`. -/
theorem ebosRow_obs3 {m : Type*} (A : Matrix m n R)
    (C : ∀ j : Fin q, Matrix (h j) n R) :
    let Y₀ := A * (sigmaFromRows C)ᴴ * (sigmaFromRows C * (sigmaFromRows C)ᴴ).pinv
    Y₀ * sigmaFromRows C * (sigmaFromRows C)ᴴ = A * (sigmaFromRows C)ᴴ ∧
      (Y₀ * (ebosRowTransform C)⁻¹) * ebosRowGramDiag C = A * (ebosRowFinal C)ᴴ := by
  intro Y₀
  have hY₀ : Y₀ * sigmaFromRows C * (sigmaFromRows C)ᴴ = A * (sigmaFromRows C)ᴴ := by
    calc Y₀ * sigmaFromRows C * (sigmaFromRows C)ᴴ
        = A * ((sigmaFromRows C)ᴴ * (sigmaFromRows C * (sigmaFromRows C)ᴴ).pinv *
            (sigmaFromRows C * (sigmaFromRows C)ᴴ)) := by
          simp only [Y₀, Matrix.mul_assoc]
      _ = A * (sigmaFromRows C)ᴴ := by
          rw [conjTranspose_mul_pinv_mul_conjTranspose,
            ← Matrix.mul_assoc (sigmaFromRows C).pinv, pinv_mul_self_mul_conjTranspose]
  exact ⟨hY₀, (ebosRow_obs1_iff A C Y₀).mp hY₀⟩

end ProgressiveRowTransforms

section ProgressiveRowEBOSRCLike

variable {q : ℕ} {h : Fin q → Type*} {𝕜 m n : Type*} [RCLike 𝕜]
  [∀ j, Fintype (h j)] [∀ j, DecidableEq (h j)] [Fintype m] [Fintype n] [DecidableEq n]

/-- **Theorem 2 (`\label{t:4.2}`, Frobenius optimality)**:
`ebosRightSol A C` minimizes `‖A - Y * sigmaFromRows C‖` over all `Y`. -/
theorem isRightFrobeniusMinimizer_ebosRightSol (A : Matrix m n 𝕜)
    (C : ∀ j : Fin q, Matrix (h j) n 𝕜) :
    IsRightFrobeniusMinimizer A (sigmaFromRows C) (ebosRightSol A C) :=
  isRightFrobeniusMinimizer_iff_normal_eq.mpr (ebosRightSol_normal_eq A C)

/-- **Section 4.2, Remark 1 and Observations 4–5 (`\not\implies`, lines 682–683)**:
for `q = 2`, `C₁ = C₂ = [1] ∈ ℂ^{1×1}`, and `A = [1] ∈ ℂ^{1×1}`, `Y_+ ≠ Y₀`, `Z₀` minimizes `‖Z‖`
on `𝒵` while `‖Z₀ * F‖ > ‖Y₀‖`, and `Y₀` minimizes `‖Y‖` on `𝒴` while `‖Y₀ * F⁻¹‖ > ‖Z₀‖`. -/
theorem ebosRow_remark1_obs4_obs5_witness :
    let C : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    let A : Matrix (Fin 1) (Fin 1) ℂ := 1
    let F := ebosRowTransform C
    let D_C := ebosRowGramDiag C
    let C_fin := ebosRowFinal C
    let Y₀ := A * (sigmaFromRows C)ᴴ * (sigmaFromRows C * (sigmaFromRows C)ᴴ).pinv
    let Z₀ := A * C_finᴴ * D_C.pinv
    let Y_plus := ebosRightSol A C
    Y_plus ≠ Y₀ ∧
      (∀ Z, Z * D_C = A * C_finᴴ → ‖Z₀‖ ≤ ‖Z‖) ∧ ‖Y₀‖ < ‖Z₀ * F‖ ∧
      (∀ Y, Y * sigmaFromRows C * (sigmaFromRows C)ᴴ = A * (sigmaFromRows C)ᴴ → ‖Y₀‖ ≤ ‖Y‖) ∧
      ‖Z₀‖ < ‖Y₀ * F⁻¹‖ := by
  intro C A F D_C C_fin Y₀ Z₀ Y_plus
  have hY₀_min : ∀ Y, Y * sigmaFromRows C * (sigmaFromRows C)ᴴ = A * (sigmaFromRows C)ᴴ →
      ‖Y₀‖ ≤ ‖Y‖ := fun Y hY ↦ by
    have hsq := norm_sq_eq_norm_right_gram_pinv_sq_add hY
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [hsq]; exact le_add_of_nonneg_right (sq_nonneg _))
  have hDC_eq : D_C = C_fin * C_finᴴ :=
    ((sigmaFromRows_mul_conjTranspose_eq_blockDiagonal'_iff (ebosRowFinalBlocks C)).mpr
      fun _ _ hij ↦ ebosRowFinalBlocks_orthogonal C hij).symm
  have hZ₀_min : ∀ Z, Z * D_C = A * C_finᴴ → ‖Z₀‖ ≤ ‖Z‖ := fun Z hZ ↦ by
    have hZ' : Z * C_fin * C_finᴴ = A * C_finᴴ := by rwa [Matrix.mul_assoc, ← hDC_eq]
    have hsq := norm_sq_eq_norm_right_gram_pinv_sq_add hZ'
    have hZ₀_eq : Z₀ = A * C_finᴴ * (C_fin * C_finᴴ).pinv := by simp [Z₀, hDC_eq]
    rw [hZ₀_eq]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [hsq]; exact le_add_of_nonneg_right (sq_nonneg _))
  have hC0 : ebosRowFinalBlocks C 0 = 1 := rfl
  have hC1 : ebosRowFinalBlocks C 1 = 0 := by
    simp [ebosRowFinalBlocks, ebosRowStepBlocks, C, pinv_one]
  have hF0 : F = ebosRowShearStep C 0 := by
    have h1 : ebosRowShearStep C 1 = 1 := by
      ext ⟨i, a⟩ ⟨j, b⟩
      fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
        simp [ebosRowShearStep, blockOfBlocks, rowShearBlocks]
    simp [F, ebosRowTransform, ebosRowTransformPrefix, h1]
  have hF_entries :
      F ⟨0, 0⟩ ⟨0, 0⟩ = 1 ∧ F ⟨0, 0⟩ ⟨1, 0⟩ = 0 ∧
      F ⟨1, 0⟩ ⟨0, 0⟩ = -1 ∧ F ⟨1, 0⟩ ⟨1, 0⟩ = 1 := by
    rw [hF0]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [ebosRowShearStep, blockOfBlocks, rowShearBlocks, C, pinv_one]
  have hYplus_0 : Y_plus 0 ⟨0, 0⟩ = 1 := by
    rw [show Y_plus = A * C_fin.pinv * F by exact ebosRightSol_eq_mul_final_pinv A C,
      (pinv_ebosRowFinal C).1]
    simp [Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two, hC0, hC1, pinv_one, A,
      hF_entries.1, hF_entries.2.2.1]
  have hYplus_1 : Y_plus 0 ⟨1, 0⟩ = 0 := by
    rw [show Y_plus = A * C_fin.pinv * F by exact ebosRightSol_eq_mul_final_pinv A C,
      (pinv_ebosRowFinal C).1]
    simp [Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two, hC0, hC1, pinv_one, A,
      hF_entries.2.1, hF_entries.2.2.2]
  have hY₀_eq : Y₀ = A * (sigmaFromRows C).pinv := by
    simp [Y₀, mul_conjTranspose_mul_pinv_gram]
  have hC_pinv : (sigmaFromRows C).pinv =
      Matrix.of fun (_ : Fin 1) (_ : Σ _ : Fin 2, Fin 1) ↦ (2⁻¹ : ℂ) := by
    let G : Matrix (Fin 1) (Σ _ : Fin 2, Fin 1) ℂ := Matrix.of fun _ _ ↦ (2⁻¹ : ℂ)
    refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · ext ⟨i, a⟩ c; fin_cases i <;> fin_cases a <;> fin_cases c
      all_goals
        dsimp only [G]
        simp [Matrix.mul_apply, Fintype.sum_sigma, C]
    · ext r ⟨j, b⟩; fin_cases r; fin_cases j <;> fin_cases b
      all_goals
        dsimp only [G]
        simp [Matrix.mul_apply, Fintype.sum_sigma, C, Matrix.one_apply]
    · rw [IsHermitian]; ext ⟨i, a⟩ ⟨j, b⟩
      fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b
      all_goals
        dsimp only [G]
        simp [Matrix.mul_apply, C]
    · rw [IsHermitian]; ext r s; fin_cases r; fin_cases s
      dsimp only [G]
      simp [Matrix.mul_apply, Fintype.sum_sigma, C]
  have hY₀_0 : Y₀ 0 ⟨0, 0⟩ = 2⁻¹ := by simp [hY₀_eq, hC_pinv, A]
  have hY₀_1 : Y₀ 0 ⟨1, 0⟩ = 2⁻¹ := by simp [hY₀_eq, hC_pinv, A]
  have hne : Y_plus ≠ Y₀ := fun h ↦ by
    have h0 := congrFun (congrFun h 0) ⟨0, 0⟩; rw [hYplus_0, hY₀_0] at h0; norm_num at h0
  have hZ₀_eq_pinv : Z₀ = A * C_fin.pinv := by
    change A * (ebosRowFinal C)ᴴ * (ebosRowGramDiag C).pinv = A * (ebosRowFinal C).pinv
    rw [← ebosRowGramDiagPinv_eq_pinv, Matrix.mul_assoc, (pinv_ebosRowFinal C).2]
  have hZF_eq : Z₀ * F = Y_plus := by
    rw [hZ₀_eq_pinv, show Y_plus = A * C_fin.pinv * F by exact ebosRightSol_eq_mul_final_pinv A C]
  have hYplus_norm : ‖Y_plus‖ ^ 2 = 1 := by
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp [Fintype.sum_sigma, Fin.sum_univ_two, hYplus_0, hYplus_1]
  have hY₀_norm : ‖Y₀‖ ^ 2 = 1 / 2 := by
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp [Fintype.sum_sigma, Fin.sum_univ_two, hY₀_0, hY₀_1]; norm_num
  have hZ₀_0 : Z₀ 0 ⟨0, 0⟩ = 1 := by
    rw [hZ₀_eq_pinv, (pinv_ebosRowFinal C).1]
    simp [Matrix.mul_apply, hC0, pinv_one, A]
  have hZ₀_1 : Z₀ 0 ⟨1, 0⟩ = 0 := by
    rw [hZ₀_eq_pinv, (pinv_ebosRowFinal C).1]
    simp [Matrix.mul_apply, hC1, A]
  have hZ₀_norm : ‖Z₀‖ ^ 2 = 1 := by
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp [Fintype.sum_sigma, Fin.sum_univ_two, hZ₀_0, hZ₀_1]
  have hFinv_entries :
      F⁻¹ ⟨0, 0⟩ ⟨0, 0⟩ = 1 ∧ F⁻¹ ⟨0, 0⟩ ⟨1, 0⟩ = 0 ∧
      F⁻¹ ⟨1, 0⟩ ⟨0, 0⟩ = 1 ∧ F⁻¹ ⟨1, 0⟩ ⟨1, 0⟩ = 1 := by
    have hFinv : F⁻¹ = ebosRowShearStepInv C 0 := by
      rw [hF0]; exact inv_eq_right_inv (ebosRowShearStep_mul_ebosRowShearStepInv C 0)
    rw [hFinv]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [ebosRowShearStepInv, blockOfBlocks, rowShearBlocks, C, pinv_one]
  have hY₀Finv_0 : (Y₀ * F⁻¹) 0 ⟨0, 0⟩ = 1 := by
    simp [Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two, hY₀_0, hY₀_1,
      hFinv_entries.1, hFinv_entries.2.2.1]
    norm_num
  have hY₀Finv_1 : (Y₀ * F⁻¹) 0 ⟨1, 0⟩ = 2⁻¹ := by
    simp [Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two, hY₀_0, hY₀_1,
      hFinv_entries.2.1, hFinv_entries.2.2.2]
  have hY₀Finv_norm : ‖Y₀ * F⁻¹‖ ^ 2 = 5 / 4 := by
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp [Fintype.sum_sigma, Fin.sum_univ_two, hY₀Finv_0, hY₀Finv_1]; norm_num
  have hlt1 : ‖Y₀‖ < ‖Z₀ * F‖ := by
    rw [hZF_eq]
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  have hlt2 : ‖Z₀‖ < ‖Y₀ * F⁻¹‖ :=
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  exact ⟨hne, hZ₀_min, hlt1, hY₀_min, hlt2⟩

end ProgressiveRowEBOSRCLike

/-! ### 4. Progressive Column EBOS Reduction and Theorem 3 -/

section ProgressiveColSteps

variable {p : ℕ} {g : Fin p → Type*} {m R : Type*}
  [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [DecidableEq m] [∀ i, Fintype (g i)]

/-- Progressive column-block orthogonalization iterates `B_i^{(s)}` (0-indexed stage `s : ℕ`,
block `i : Fin p`), dual to `ebosRowStepBlocks` via conjugate transposition. -/
noncomputable def ebosColStepBlocks (B : ∀ i : Fin p, Matrix m (g i) R) (s : ℕ) (i : Fin p) :
    Matrix m (g i) R :=
  (ebosRowStepBlocks (fun k ↦ (B k)ᴴ) s i)ᴴ

/-- Definitional formula for `ebosColStepBlocks`. -/
theorem ebosColStepBlocks_def (B : ∀ i : Fin p, Matrix m (g i) R) (s : ℕ) (i : Fin p) :
    ebosColStepBlocks B s i = (ebosRowStepBlocks (fun k ↦ (B k)ᴴ) s i)ᴴ := rfl

/-- Active update `ebosColStepBlocks B (r + 1) i = (1 - B_r^{(r)} * (B_r^{(r)}).pinv) * B_i^{(r)}`
when `r < i.val` (line 720). -/
theorem ebosColStepBlocks_succ_of_lt (B : ∀ i : Fin p, Matrix m (g i) R) {r : ℕ} {i : Fin p}
    (hr : r < i.val) :
    ebosColStepBlocks B (r + 1) i =
      (1 - ebosColStepBlocks B r ⟨r, Nat.lt_trans hr i.isLt⟩ *
          (ebosColStepBlocks B r ⟨r, Nat.lt_trans hr i.isLt⟩).pinv) *
        ebosColStepBlocks B r i := by
  rw [ebosColStepBlocks_def, ebosRowStepBlocks_succ_of_lt _ hr, conjTranspose_mul,
    conjTranspose_sub, conjTranspose_one, conjTranspose_mul, ← pinv_conjTranspose]
  simp only [ebosColStepBlocks_def]

/-- Final orthogonalized column blocks `B_i^{(i)}` (corresponding to `B_r^{(r-1)}` for `r = 1,…,p`).
-/
noncomputable def ebosColFinalBlocks (B : ∀ i : Fin p, Matrix m (g i) R) (i : Fin p) :
    Matrix m (g i) R :=
  ebosColStepBlocks B i.val i

/-- Definitional formula for `ebosColFinalBlocks`. -/
theorem ebosColFinalBlocks_def (B : ∀ i : Fin p, Matrix m (g i) R) (i : Fin p) :
    ebosColFinalBlocks B i = ebosColStepBlocks B i.val i := rfl

/-- Final column-orthogonalized matrix `B^{(p-1)} = sigmaFromCols (ebosColFinalBlocks B)`. -/
noncomputable def ebosColFinal (B : ∀ i : Fin p, Matrix m (g i) R) : Matrix m (Σ i, g i) R :=
  sigmaFromCols (ebosColFinalBlocks B)

/-- Definitional formula for `ebosColFinal`. -/
theorem ebosColFinal_def (B : ∀ i : Fin p, Matrix m (g i) R) :
    ebosColFinal B = sigmaFromCols (ebosColFinalBlocks B) := rfl

/-- **Pairwise orthogonality of final column blocks (line 722)**: for all `i ≠ j`,
`(ebosColFinalBlocks B i)ᴴ * ebosColFinalBlocks B j = 0`. -/
theorem ebosColFinalBlocks_orthogonal (B : ∀ i : Fin p, Matrix m (g i) R) {i j : Fin p}
    (hij : i ≠ j) :
    (ebosColFinalBlocks B i)ᴴ * ebosColFinalBlocks B j = 0 := by
  have h := ebosRowFinalBlocks_orthogonal (fun k ↦ (B k)ᴴ) hij
  simpa [ebosColFinalBlocks, ebosColStepBlocks, ebosRowFinalBlocks] using h

/-- Block-diagonal Gram matrix `D_B = diag(D_{B,11}, …, D_{B,pp})` (`\eqref{eq:4.10}`). -/
noncomputable def ebosColGramDiag (B : ∀ i : Fin p, Matrix m (g i) R) :
    Matrix (Σ i, g i) (Σ i, g i) R :=
  blockDiagonal' (fun i ↦ (ebosColFinalBlocks B i)ᴴ * ebosColFinalBlocks B i)

/-- Definitional formula for `ebosColGramDiag`. -/
theorem ebosColGramDiag_def (B : ∀ i : Fin p, Matrix m (g i) R) :
    ebosColGramDiag B =
      blockDiagonal' (fun i ↦ (ebosColFinalBlocks B i)ᴴ * ebosColFinalBlocks B i) := rfl

/-- Block-diagonal Gram pseudoinverse `D_B^\dagger = diag(D_{B,11}^\dagger, …, D_{B,pp}^\dagger)`
(`\eqref{eq:4.10}`). -/
noncomputable def ebosColGramDiagPinv (B : ∀ i : Fin p, Matrix m (g i) R) :
    Matrix (Σ i, g i) (Σ i, g i) R :=
  blockDiagonal' (fun i ↦ ((ebosColFinalBlocks B i)ᴴ * ebosColFinalBlocks B i).pinv)

/-- Definitional formula for `ebosColGramDiagPinv`. -/
theorem ebosColGramDiagPinv_def (B : ∀ i : Fin p, Matrix m (g i) R) :
    ebosColGramDiagPinv B =
      blockDiagonal' (fun i ↦ ((ebosColFinalBlocks B i)ᴴ * ebosColFinalBlocks B i).pinv) := rfl

/-- `ebosColGramDiagPinv B = (ebosColGramDiag B).pinv`. -/
theorem ebosColGramDiagPinv_eq_pinv (B : ∀ i : Fin p, Matrix m (g i) R) :
    ebosColGramDiagPinv B = (ebosColGramDiag B).pinv := by
  rw [ebosColGramDiagPinv_def, ebosColGramDiag_def, pinv_blockDiagonal']

/-- **Blockwise Moore–Penrose pseudoinverse of `B^{(p-1)}` (line 320 & line 755)**:
`(ebosColFinal B).pinv = sigmaFromRows (fun i ↦ (ebosColFinalBlocks B i).pinv)` and
`ebosColGramDiagPinv B * (ebosColFinal B)ᴴ = (ebosColFinal B).pinv`. -/
theorem pinv_ebosColFinal (B : ∀ i : Fin p, Matrix m (g i) R) :
    (ebosColFinal B).pinv = sigmaFromRows (fun i ↦ (ebosColFinalBlocks B i).pinv) ∧
      ebosColGramDiagPinv B * (ebosColFinal B)ᴴ = (ebosColFinal B).pinv :=
  pinv_sigmaFromCols_of_ortho fun _ _ hij ↦ ebosColFinalBlocks_orthogonal B hij

end ProgressiveColSteps

section ProgressiveColTransforms

variable {p : ℕ} {g : Fin p → Type*} {m R : Type*}
  [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [DecidableEq m] [∀ i, Fintype (g i)] [∀ i, DecidableEq (g i)]

/-- Elementary upper-unitriangular column shear `E_{r+1}` (line 707). -/
noncomputable def ebosColShearStep (B : ∀ i : Fin p, Matrix m (g i) R) (r : Fin p) :
    Matrix (Σ i, g i) (Σ i, g i) R :=
  (ebosRowShearStep (fun k ↦ (B k)ᴴ) r)ᴴ

/-- Definitional formula for `ebosColShearStep`. -/
theorem ebosColShearStep_def (B : ∀ i : Fin p, Matrix m (g i) R) (r : Fin p) :
    ebosColShearStep B r = (ebosRowShearStep (fun k ↦ (B k)ᴴ) r)ᴴ := rfl

/-- Cumulative unit-upper-block-triangular column transformation `E = E_1 ⋯ E_{p-1}` (line 726). -/
noncomputable def ebosColTransform (B : ∀ i : Fin p, Matrix m (g i) R) :
    Matrix (Σ i, g i) (Σ i, g i) R :=
  (ebosRowTransform (fun k ↦ (B k)ᴴ))ᴴ

/-- Definitional formula for `ebosColTransform`. -/
theorem ebosColTransform_def (B : ∀ i : Fin p, Matrix m (g i) R) :
    ebosColTransform B = (ebosRowTransform (fun k ↦ (B k)ᴴ))ᴴ := rfl

/-- Explicit inverse `E^{-1}` of `ebosColTransform B`. -/
noncomputable def ebosColTransformInv (B : ∀ i : Fin p, Matrix m (g i) R) :
    Matrix (Σ i, g i) (Σ i, g i) R :=
  (ebosRowTransformInv (fun k ↦ (B k)ᴴ))ᴴ

/-- Definitional formula for `ebosColTransformInv`. -/
theorem ebosColTransformInv_def (B : ∀ i : Fin p, Matrix m (g i) R) :
    ebosColTransformInv B = (ebosRowTransformInv (fun k ↦ (B k)ᴴ))ᴴ := rfl

/-- Right-inverse identity `ebosColTransform B * ebosColTransformInv B = 1`. -/
@[simp, grind =] theorem ebosColTransform_mul_ebosColTransformInv
    (B : ∀ i : Fin p, Matrix m (g i) R) :
    ebosColTransform B * ebosColTransformInv B = 1 := by
  rw [ebosColTransform_def, ebosColTransformInv_def, ← conjTranspose_mul,
    ebosRowTransformInv_mul_ebosRowTransform, conjTranspose_one]

/-- Left-inverse identity `ebosColTransformInv B * ebosColTransform B = 1`. -/
@[simp, grind =] theorem ebosColTransformInv_mul_ebosColTransform
    (B : ∀ i : Fin p, Matrix m (g i) R) :
    ebosColTransformInv B * ebosColTransform B = 1 := by
  rw [ebosColTransform_def, ebosColTransformInv_def, ← conjTranspose_mul,
    ebosRowTransform_mul_ebosRowTransformInv, conjTranspose_one]

/-- `ebosColTransform B` is invertible (`IsUnit (ebosColTransform B)`). -/
theorem isUnit_ebosColTransform (B : ∀ i : Fin p, Matrix m (g i) R) :
    IsUnit (ebosColTransform B) :=
  ⟨⟨ebosColTransform B, ebosColTransformInv B,
    ebosColTransform_mul_ebosColTransformInv B,
    ebosColTransformInv_mul_ebosColTransform B⟩, rfl⟩

/-- `(ebosColTransform B)⁻¹ = ebosColTransformInv B`. -/
@[simp, grind =] theorem inv_ebosColTransform (B : ∀ i : Fin p, Matrix m (g i) R) :
    (ebosColTransform B)⁻¹ = ebosColTransformInv B :=
  inv_eq_right_inv (ebosColTransform_mul_ebosColTransformInv B)

/-- **Progressive column reduction identity (line 726)**: `B * E = B^{(p-1)}`. -/
theorem sigmaFromCols_mul_ebosColTransform (B : ∀ i : Fin p, Matrix m (g i) R) :
    sigmaFromCols B * ebosColTransform B = ebosColFinal B := by
  have h := congrArg conjTranspose (ebosRowTransform_mul_sigmaFromRows (fun k ↦ (B k)ᴴ))
  rw [conjTranspose_mul, conjTranspose_sigmaFromRows] at h
  simp only [conjTranspose_conjTranspose] at h
  ext r ⟨i, a⟩
  have hij := congrFun (congrFun h r) ⟨i, a⟩
  simpa [ebosColTransform_def, ebosColFinal_def, ebosColFinalBlocks, ebosColStepBlocks,
    ebosRowFinal, ebosRowFinalBlocks] using hij

/-- **Gram block-diagonalization (line 726)**: `Eᴴ * (Bᴴ * B) * E = D_B`. -/
theorem conjTranspose_mul_gram_mul_ebosColTransform (B : ∀ i : Fin p, Matrix m (g i) R) :
    (ebosColTransform B)ᴴ * ((sigmaFromCols B)ᴴ * sigmaFromCols B) * ebosColTransform B =
      ebosColGramDiag B := by
  simpa [ebosColTransform_def, ebosColGramDiag_def, ebosColFinalBlocks, ebosColStepBlocks,
    ebosRowGramDiag_def, ebosRowFinalBlocks] using
    ebosRowTransform_mul_gram_mul_conjTranspose (fun k ↦ (B k)ᴴ)

/-- **EBOS left-system solution `X_+ = E * D_B^\dagger * Eᴴ * Bᴴ * Y` (`\eqref{eq:4.11}`)**:
defined for any `Y : Matrix m h R` and column-block family `B : ∀ i : Fin p, Matrix m (g i) R`. -/
noncomputable def ebosLeftSol {h : Type*} (Y : Matrix m h R)
    (B : ∀ i : Fin p, Matrix m (g i) R) : Matrix (Σ i, g i) h R :=
  ebosColTransform B * ebosColGramDiagPinv B * (ebosColTransform B)ᴴ * (sigmaFromCols B)ᴴ * Y

/-- Definitional formula for `ebosLeftSol`. -/
theorem ebosLeftSol_def {h : Type*} (Y : Matrix m h R)
    (B : ∀ i : Fin p, Matrix m (g i) R) :
    ebosLeftSol Y B =
      ebosColTransform B * ebosColGramDiagPinv B * (ebosColTransform B)ᴴ *
        (sigmaFromCols B)ᴴ * Y := rfl

private lemma ebosLeftSol_eq_conjTranspose_ebosRightSol {h : Type*}
    (Y : Matrix m h R) (B : ∀ i : Fin p, Matrix m (g i) R) :
    ebosLeftSol Y B = (ebosRightSol Yᴴ (fun k ↦ (B k)ᴴ))ᴴ := by
  have hD : (ebosRowGramDiagPinv (fun k ↦ (B k)ᴴ))ᴴ = ebosColGramDiagPinv B := by
    rw [ebosRowGramDiagPinv_def, ebosColGramDiagPinv_def, blockDiagonal'_conjTranspose]
    refine congrArg blockDiagonal' (funext fun i ↦ ?_)
    rw [← pinv_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
    simp [ebosColFinalBlocks, ebosColStepBlocks, ebosRowFinalBlocks]
  simp only [ebosLeftSol_def, ebosRightSol_def, ebosColTransform_def, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_sigmaFromCols, hD, Matrix.mul_assoc]

/-- Equivalent factored form `X_+ = E * (B^{(p-1)}).pinv * Y` (line 755). -/
theorem ebosLeftSol_eq_final_pinv_mul {h : Type*} (Y : Matrix m h R)
    (B : ∀ i : Fin p, Matrix m (g i) R) :
    ebosLeftSol Y B = ebosColTransform B * (ebosColFinal B).pinv * Y := by
  rw [ebosLeftSol_def, Matrix.mul_assoc (ebosColTransform B * ebosColGramDiagPinv B),
    ← conjTranspose_mul, sigmaFromCols_mul_ebosColTransform, Matrix.mul_assoc (ebosColTransform B),
    (pinv_ebosColFinal B).2]

/-- **Theorem 3 (`\label{t:4.3}`, normal-equation part)**:
`ebosLeftSol Y B` satisfies `Bᴴ * B * X_+ = Bᴴ * Y`. -/
theorem ebosLeftSol_normal_eq {h : Type*} (Y : Matrix m h R)
    (B : ∀ i : Fin p, Matrix m (g i) R) :
    (sigmaFromCols B)ᴴ * sigmaFromCols B * ebosLeftSol Y B = (sigmaFromCols B)ᴴ * Y := by
  have h := congrArg conjTranspose (ebosRightSol_normal_eq Yᴴ (fun k ↦ (B k)ᴴ))
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_sigmaFromRows,
    ← ebosLeftSol_eq_conjTranspose_ebosRightSol] at h
  ext ⟨i, a⟩ c
  have hij := congrFun (congrFun h ⟨i, a⟩) c
  simpa only [Matrix.mul_assoc] using hij

/-- **Section 4.3, Observation 1 (line 749)**: under `W = E⁻¹ * X`,
`Bᴴ * B * X = Bᴴ * Y ↔ D_B * (E⁻¹ * X) = (B^{(p-1)})ᴴ * Y`. -/
theorem ebosCol_obs1_iff {h : Type*} (Y : Matrix m h R)
    (B : ∀ i : Fin p, Matrix m (g i) R) (X : Matrix (Σ i, g i) h R) :
    (sigmaFromCols B)ᴴ * sigmaFromCols B * X = (sigmaFromCols B)ᴴ * Y ↔
      ebosColGramDiag B * ((ebosColTransform B)⁻¹ * X) = (ebosColFinal B)ᴴ * Y := by
  let E := ebosColTransform B
  let Einv := ebosColTransformInv B
  let B0 := sigmaFromCols B
  have hEH : Einvᴴ * Eᴴ = 1 := by
    rw [← conjTranspose_mul, ebosColTransform_mul_ebosColTransformInv, conjTranspose_one]
  have hGram : Eᴴ * (B0ᴴ * B0) * E = ebosColGramDiag B :=
    conjTranspose_mul_gram_mul_ebosColTransform B
  have hBE : Eᴴ * (B0ᴴ * Y) = (ebosColFinal B)ᴴ * Y := by
    rw [← Matrix.mul_assoc Eᴴ B0ᴴ Y, ← conjTranspose_mul, sigmaFromCols_mul_ebosColTransform]
  have hLHS : ebosColGramDiag B * (E⁻¹ * X) = Eᴴ * (B0ᴴ * B0 * X) := by
    rw [inv_ebosColTransform]
    calc ebosColGramDiag B * (Einv * X)
        = Eᴴ * ((B0ᴴ * B0) * (E * Einv) * X) := by rw [← hGram]; simp only [Matrix.mul_assoc]
      _ = Eᴴ * (B0ᴴ * B0 * X) := by
          rw [ebosColTransform_mul_ebosColTransformInv, Matrix.mul_one]
  rw [hLHS, ← hBE]
  refine ⟨fun h ↦ congrArg (Eᴴ * ·) h, fun h ↦ ?_⟩
  calc B0ᴴ * B0 * X = (Einvᴴ * Eᴴ) * (B0ᴴ * B0 * X) := by rw [hEH, Matrix.one_mul]
    _ = Einvᴴ * (Eᴴ * (B0ᴴ * B0 * X)) := by simp only [Matrix.mul_assoc]
    _ = Einvᴴ * (Eᴴ * (B0ᴴ * Y)) := by rw [h]
    _ = B0ᴴ * Y := by rw [← Matrix.mul_assoc Einvᴴ, hEH, Matrix.one_mul]

/-- **Section 4.3, Observation 2 (line 750)**: `W₀ = D_B.pinv * (B^{(p-1)})ᴴ * Y` solves
`D_B * W₀ = (B^{(p-1)})ᴴ * Y` and `Bᴴ * B * (E * W₀) = Bᴴ * Y`. -/
theorem ebosCol_obs2 {h : Type*} (Y : Matrix m h R)
    (B : ∀ i : Fin p, Matrix m (g i) R) :
    let W₀ := ebosColGramDiagPinv B * (ebosColFinal B)ᴴ * Y
    ebosColGramDiag B * W₀ = (ebosColFinal B)ᴴ * Y ∧
      (sigmaFromCols B)ᴴ * sigmaFromCols B * (ebosColTransform B * W₀) =
        (sigmaFromCols B)ᴴ * Y := by
  intro W₀
  have hX : ebosColTransform B * W₀ = ebosLeftSol Y B := by
    rw [ebosLeftSol_def]
    simp only [W₀, ← sigmaFromCols_mul_ebosColTransform, conjTranspose_mul, Matrix.mul_assoc]
  have hnorm : (sigmaFromCols B)ᴴ * sigmaFromCols B * (ebosColTransform B * W₀) =
      (sigmaFromCols B)ᴴ * Y := by
    rw [hX]; exact ebosLeftSol_normal_eq Y B
  have hW : ebosColGramDiag B * W₀ = (ebosColFinal B)ᴴ * Y := by
    have h1 := (ebosCol_obs1_iff Y B (ebosColTransform B * W₀)).mp hnorm
    rwa [inv_ebosColTransform, ← Matrix.mul_assoc (ebosColTransformInv B),
      ebosColTransformInv_mul_ebosColTransform, Matrix.one_mul] at h1
  exact ⟨hW, hnorm⟩

/-- **Section 4.3, Observation 3 (line 751)**: `X₀ = (Bᴴ * B).pinv * Bᴴ * Y` solves
`Bᴴ * B * X₀ = Bᴴ * Y` and `D_B * (E⁻¹ * X₀) = (B^{(p-1)})ᴴ * Y`. -/
theorem ebosCol_obs3 {h : Type*} (Y : Matrix m h R)
    (B : ∀ i : Fin p, Matrix m (g i) R) :
    let X₀ := ((sigmaFromCols B)ᴴ * sigmaFromCols B).pinv * (sigmaFromCols B)ᴴ * Y
    (sigmaFromCols B)ᴴ * sigmaFromCols B * X₀ = (sigmaFromCols B)ᴴ * Y ∧
      ebosColGramDiag B * ((ebosColTransform B)⁻¹ * X₀) = (ebosColFinal B)ᴴ * Y := by
  intro X₀
  have hX₀ : (sigmaFromCols B)ᴴ * sigmaFromCols B * X₀ = (sigmaFromCols B)ᴴ * Y := by
    have hpinvB0 : ((sigmaFromCols B)ᴴ * sigmaFromCols B).pinv * (sigmaFromCols B)ᴴ =
        (sigmaFromCols B).pinv := by
      have h1 := congrArg conjTranspose
        (conjTranspose_mul_pinv_mul_conjTranspose (sigmaFromCols B)ᴴ)
      rw [pinv_conjTranspose, conjTranspose_conjTranspose, conjTranspose_mul,
        conjTranspose_conjTranspose, ← pinv_conjTranspose, conjTranspose_mul,
        conjTranspose_conjTranspose] at h1
      exact h1
    have hgram : ((sigmaFromCols B)ᴴ * sigmaFromCols B) *
        ((sigmaFromCols B)ᴴ * sigmaFromCols B).pinv * (sigmaFromCols B)ᴴ =
        (sigmaFromCols B)ᴴ := by
      calc ((sigmaFromCols B)ᴴ * sigmaFromCols B) *
              ((sigmaFromCols B)ᴴ * sigmaFromCols B).pinv * (sigmaFromCols B)ᴴ
          = (sigmaFromCols B)ᴴ * (sigmaFromCols B *
              (((sigmaFromCols B)ᴴ * sigmaFromCols B).pinv * (sigmaFromCols B)ᴴ)) := by
            simp only [Matrix.mul_assoc]
        _ = (sigmaFromCols B)ᴴ * (sigmaFromCols B * (sigmaFromCols B).pinv) := by
            rw [hpinvB0]
        _ = (sigmaFromCols B)ᴴ := by
            rw [← Matrix.mul_assoc, conjTranspose_mul_self_mul_pinv]
    calc (sigmaFromCols B)ᴴ * sigmaFromCols B * X₀
        = ((sigmaFromCols B)ᴴ * sigmaFromCols B *
            ((sigmaFromCols B)ᴴ * sigmaFromCols B).pinv * (sigmaFromCols B)ᴴ) * Y := by
          simp only [X₀, Matrix.mul_assoc]
      _ = (sigmaFromCols B)ᴴ * Y := by rw [hgram]
  exact ⟨hX₀, (ebosCol_obs1_iff Y B X₀).mp hX₀⟩

end ProgressiveColTransforms

section ProgressiveColEBOSRCLike

variable {p q : ℕ} {g : Fin p → Type*} {h : Fin q → Type*} {𝕜 m n : Type*} [RCLike 𝕜]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [∀ i, Fintype (g i)] [∀ i, DecidableEq (g i)] [∀ j, Fintype (h j)]

/-- **Theorem 3 (`\label{t:4.3}`, Frobenius optimality)**:
`ebosLeftSol Y B` minimizes `‖sigmaFromCols B * X - Y‖` over all `X`. -/
theorem isLeftFrobeniusMinimizer_ebosLeftSol (Y : Matrix m (Σ j, h j) 𝕜)
    (B : ∀ i : Fin p, Matrix m (g i) 𝕜) :
    IsLeftFrobeniusMinimizer Y (sigmaFromCols B) (ebosLeftSol Y B) :=
  isLeftFrobeniusMinimizer_iff_normal_eq.mpr (ebosLeftSol_normal_eq Y B)

/-- **Theorem 3 (`\label{t:4.3}`, normal-equation residual optimality)**:
`ebosLeftSol Y B` minimizes `‖Bᴴ * Y - Bᴴ * B * X‖` (achieving residual `0`). -/
theorem ebosLeftSol_normal_residual_min (Y : Matrix m (Σ j, h j) 𝕜)
    (B : ∀ i : Fin p, Matrix m (g i) 𝕜) (X' : Matrix (Σ i, g i) (Σ j, h j) 𝕜) :
    ‖(sigmaFromCols B)ᴴ * Y - (sigmaFromCols B)ᴴ * sigmaFromCols B * ebosLeftSol Y B‖ ≤
      ‖(sigmaFromCols B)ᴴ * Y - (sigmaFromCols B)ᴴ * sigmaFromCols B * X'‖ :=
  (isLeftFrobeniusMinimizer_iff_normal_residual_le.mp (isLeftFrobeniusMinimizer_ebosLeftSol Y B)) X'

omit [DecidableEq n] in
/-- **Theorem 3 (`\label{t:4.3}`, coupled bilinear normal equation)**: whenever `Y` satisfies
`Y * C * Cᴴ = A * Cᴴ` (in particular `Y = ebosRightSol A C`), `X_+ = ebosLeftSol Y B` solves
`Bᴴ * B * X_+ * C * Cᴴ = Bᴴ * A * Cᴴ`. -/
theorem ebosLeftSol_bilinear_normal_eq {A : Matrix m n 𝕜}
    {B : ∀ i : Fin p, Matrix m (g i) 𝕜} {C : ∀ j : Fin q, Matrix (h j) n 𝕜}
    {Y : Matrix m (Σ j, h j) 𝕜}
    (hY : Y * sigmaFromRows C * (sigmaFromRows C)ᴴ = A * (sigmaFromRows C)ᴴ) :
    (sigmaFromCols B)ᴴ * sigmaFromCols B * ebosLeftSol Y B *
        sigmaFromRows C * (sigmaFromRows C)ᴴ =
      (sigmaFromCols B)ᴴ * A * (sigmaFromRows C)ᴴ :=
  (bilinear_normal_eq_of_right_and_left hY (ebosLeftSol_normal_eq Y B)).1

private lemma frobenius_norm_conjTranspose {p' q' 𝕜' : Type*} [RCLike 𝕜']
    [Fintype p'] [Fintype q'] (M : Matrix p' q' 𝕜') : ‖Mᴴ‖ = ‖M‖ := by
  simp only [frobenius_norm_def, conjTranspose_apply, norm_star]
  rw [Finset.sum_comm]

/-- **Section 4.3, Counterexample to printed `⇒` in Observations 4–5 (lines 752–753)**:
for `p = 2`, `B₁ = B₂ = [1] ∈ ℂ^{1×1}`, and `Y = [1] ∈ ℂ^{1×1}`, `W₀` minimizes `‖W‖` on `𝒲` and
`X₀` minimizes `‖X‖` on `𝒳`, yet `‖E * W₀‖ > ‖X₀‖` and `‖E⁻¹ * X₀‖ > ‖W₀‖`. -/
theorem ebosCol_obs4_obs5_counterexample :
    let B : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    let Y : Matrix (Fin 1) (Fin 1) ℂ := 1
    let E := ebosColTransform B
    let D_B := ebosColGramDiag B
    let B_fin := ebosColFinal B
    let X₀ := ((sigmaFromCols B)ᴴ * sigmaFromCols B).pinv * (sigmaFromCols B)ᴴ * Y
    let W₀ := D_B.pinv * B_finᴴ * Y
    let X_plus := ebosLeftSol Y B
    X_plus ≠ X₀ ∧
      (∀ W, D_B * W = B_finᴴ * Y → ‖W₀‖ ≤ ‖W‖) ∧ ‖X₀‖ < ‖E * W₀‖ ∧
      (∀ X, (sigmaFromCols B)ᴴ * sigmaFromCols B * X = (sigmaFromCols B)ᴴ * Y → ‖X₀‖ ≤ ‖X‖) ∧
      ‖W₀‖ < ‖E⁻¹ * X₀‖ := by
  intro B Y E D_B B_fin X₀ W₀ X_plus
  let C : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
  let A : Matrix (Fin 1) (Fin 1) ℂ := 1
  have hB_eq : (fun k : Fin 2 ↦ (B k)ᴴ) = C := funext fun _ ↦ conjTranspose_one
  have hB_col : sigmaFromCols B = (sigmaFromRows C)ᴴ := by
    rw [conjTranspose_sigmaFromRows]; congr 1
    funext _; simp [B, C]
  have hY_eq : Yᴴ = A := conjTranspose_one
  have hw := ebosRow_remark1_obs4_obs5_witness
  dsimp only at hw
  rcases hw with ⟨hne_row, hZ_min, hlt1_row, hY_min, hlt2_row⟩
  have hE_eq : E = (ebosRowTransform C)ᴴ := by simp [E, ebosColTransform_def, hB_eq]
  have hBfin_eq : B_fin = (ebosRowFinal C)ᴴ := by
    ext r ⟨i, a⟩
    simp [B_fin, ebosColFinal_def, ebosColFinalBlocks, ebosColStepBlocks, ebosRowFinal_def,
      ebosRowFinalBlocks, hB_eq]
  have hDB_eq : D_B = (ebosRowGramDiag C)ᴴ := by
    rw [show D_B = ebosColGramDiag B from rfl, ebosColGramDiag_def, ebosRowGramDiag_def,
      blockDiagonal'_conjTranspose]
    refine congrArg blockDiagonal' (funext fun i ↦ ?_)
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    simp [ebosColFinalBlocks, ebosColStepBlocks, ebosRowFinalBlocks, hB_eq]
  have hXplus_eq : X_plus = (ebosRightSol A C)ᴴ := by
    rw [show X_plus = ebosLeftSol Y B from rfl, ebosLeftSol_eq_conjTranspose_ebosRightSol,
      hB_eq, hY_eq]
  have hX₀_eq : X₀ = (A * (sigmaFromRows C)ᴴ * (sigmaFromRows C * (sigmaFromRows C)ᴴ).pinv)ᴴ := by
    change ((sigmaFromCols B)ᴴ * sigmaFromCols B).pinv * (sigmaFromCols B)ᴴ * 1 =
      (1 * (sigmaFromRows C)ᴴ * (sigmaFromRows C * (sigmaFromRows C)ᴴ).pinv)ᴴ
    rw [hB_col, conjTranspose_conjTranspose, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, conjTranspose_one, ← pinv_conjTranspose, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hW₀_eq : W₀ = (A * (ebosRowFinal C)ᴴ * (ebosRowGramDiag C).pinv)ᴴ := by
    have h1 : D_B.pinv * B_finᴴ * Y =
        (Yᴴ * (ebosRowFinal C)ᴴ * (ebosRowGramDiag C).pinv)ᴴ := by
      rw [hDB_eq, hBfin_eq, pinv_conjTranspose]
      simp [conjTranspose_mul, Matrix.mul_assoc]
    simpa [W₀, hY_eq] using h1
  have hne : X_plus ≠ X₀ := fun h ↦ hne_row <| by
    have h' := congrArg conjTranspose h
    rwa [hXplus_eq, hX₀_eq, conjTranspose_conjTranspose, conjTranspose_conjTranspose] at h'
  have hW_min : ∀ W, D_B * W = B_finᴴ * Y → ‖W₀‖ ≤ ‖W‖ := fun W hW ↦ by
    have hWH : Wᴴ * ebosRowGramDiag C = A * (ebosRowFinal C)ᴴ := by
      have h' := congrArg conjTranspose hW
      rw [conjTranspose_mul, conjTranspose_mul, hDB_eq, hBfin_eq, hY_eq,
        conjTranspose_conjTranspose, conjTranspose_conjTranspose] at h'
      exact h'
    rw [hW₀_eq, frobenius_norm_conjTranspose, ← frobenius_norm_conjTranspose W]
    exact hZ_min Wᴴ hWH
  have hX_min : ∀ X, (sigmaFromCols B)ᴴ * sigmaFromCols B * X = (sigmaFromCols B)ᴴ * Y →
      ‖X₀‖ ≤ ‖X‖ := fun X hX ↦ by
    have hXH : Xᴴ * sigmaFromRows C * (sigmaFromRows C)ᴴ = A * (sigmaFromRows C)ᴴ := by
      have h' := congrArg conjTranspose hX
      rw [hB_col, conjTranspose_conjTranspose, conjTranspose_mul, conjTranspose_mul,
        conjTranspose_mul, conjTranspose_conjTranspose, hY_eq, ← Matrix.mul_assoc] at h'
      exact h'
    rw [hX₀_eq, frobenius_norm_conjTranspose, ← frobenius_norm_conjTranspose X]
    exact hY_min Xᴴ hXH
  have hEW₀ : (E * W₀)ᴴ = (A * (ebosRowFinal C)ᴴ * (ebosRowGramDiag C).pinv) *
      ebosRowTransform C := by
    rw [conjTranspose_mul, hE_eq, hW₀_eq, conjTranspose_conjTranspose, conjTranspose_conjTranspose]
  have hFinv_conj : ((ebosRowTransform C)⁻¹)ᴴ = E⁻¹ := by
    simp [E, inv_ebosRowTransform, inv_ebosColTransform, ebosColTransformInv_def, hB_eq]
  have hEinvX₀ : (E⁻¹ * X₀)ᴴ =
      (A * (sigmaFromRows C)ᴴ * (sigmaFromRows C * (sigmaFromRows C)ᴴ).pinv) *
        (ebosRowTransform C)⁻¹ := by
    rw [conjTranspose_mul, ← hFinv_conj, hX₀_eq, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose]
  have hlt1 : ‖X₀‖ < ‖E * W₀‖ := by
    rw [← frobenius_norm_conjTranspose X₀, ← frobenius_norm_conjTranspose (E * W₀), hX₀_eq, hEW₀,
      conjTranspose_conjTranspose]
    exact hlt1_row
  have hlt2 : ‖W₀‖ < ‖E⁻¹ * X₀‖ := by
    rw [← frobenius_norm_conjTranspose W₀, ← frobenius_norm_conjTranspose (E⁻¹ * X₀), hW₀_eq,
      hEinvX₀, conjTranspose_conjTranspose]
    exact hlt2_row
  exact ⟨hne, hW_min, hlt1, hX_min, hlt2⟩

end ProgressiveColEBOSRCLike

/-! ### 5. End-to-End EBOS Algorithm (`\label{ss:ebosa}`, Algorithm 1) -/

section EBOSAlgorithm

variable {p q : ℕ} {g : Fin p → Type*} {h : Fin q → Type*} {𝕜 m n : Type*} [RCLike 𝕜]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [∀ i, Fintype (g i)] [∀ i, DecidableEq (g i)] [∀ j, Fintype (h j)] [∀ j, DecidableEq (h j)]

/-- **EBOS consolidated solution `X_+` (Algorithm 1, lines 764–785)**:
first computes `Y_+ = ebosRightSol A C` and then computes `X_+ = ebosLeftSol Y_+ B`. -/
noncomputable def ebosBilinearSol (A : Matrix m n 𝕜)
    (B : ∀ i : Fin p, Matrix m (g i) 𝕜) (C : ∀ j : Fin q, Matrix (h j) n 𝕜) :
    Matrix (Σ i, g i) (Σ j, h j) 𝕜 :=
  ebosLeftSol (ebosRightSol A C) B

/-- Definitional formula for `ebosBilinearSol`. -/
theorem ebosBilinearSol_def (A : Matrix m n 𝕜)
    (B : ∀ i : Fin p, Matrix m (g i) 𝕜) (C : ∀ j : Fin q, Matrix (h j) n 𝕜) :
    ebosBilinearSol A B C = ebosLeftSol (ebosRightSol A C) B := rfl

/-- **EBOS individual block solutions `X_{+,ij}` (`i : Fin p`, `j : Fin q`)** extracted from
`ebosBilinearSol A B C` via `blockMatrixEquiv.symm` (solving Problem 1). -/
noncomputable def ebosBilinearBlockSol (A : Matrix m n 𝕜)
    (B : ∀ i : Fin p, Matrix m (g i) 𝕜) (C : ∀ j : Fin q, Matrix (h j) n 𝕜)
    (i : Fin p) (j : Fin q) : Matrix (g i) (h j) 𝕜 :=
  blockMatrixEquiv.symm (ebosBilinearSol A B C) i j

/-- Definitional formula for `ebosBilinearBlockSol`. -/
theorem ebosBilinearBlockSol_def (A : Matrix m n 𝕜)
    (B : ∀ i : Fin p, Matrix m (g i) 𝕜) (C : ∀ j : Fin q, Matrix (h j) n 𝕜)
    (i : Fin p) (j : Fin q) :
    ebosBilinearBlockSol A B C i j = blockMatrixEquiv.symm (ebosBilinearSol A B C) i j := rfl

/-- **Algorithm 1 normal-equation soundness**: `ebosBilinearSol A B C` solves
`Bᴴ * B * X_+ * C * Cᴴ = Bᴴ * A * Cᴴ` (`\eqref{eq:1.3}`). -/
theorem ebosBilinearSol_normal_eq (A : Matrix m n 𝕜)
    (B : ∀ i : Fin p, Matrix m (g i) 𝕜) (C : ∀ j : Fin q, Matrix (h j) n 𝕜) :
    (sigmaFromCols B)ᴴ * sigmaFromCols B * ebosBilinearSol A B C *
        sigmaFromRows C * (sigmaFromRows C)ᴴ =
      (sigmaFromCols B)ᴴ * A * (sigmaFromRows C)ᴴ :=
  ebosLeftSol_bilinear_normal_eq (ebosRightSol_normal_eq A C)

/-- **Algorithm 1 optimality for Problem 2 (`\label{p2}`, `\eqref{eq:1.2}`)**:
`ebosBilinearSol A B C` minimizes `‖A - sigmaFromCols B * X * sigmaFromRows C‖`. -/
theorem isBilinearFrobeniusMinimizer_ebosBilinearSol (A : Matrix m n 𝕜)
    (B : ∀ i : Fin p, Matrix m (g i) 𝕜) (C : ∀ j : Fin q, Matrix (h j) n 𝕜) :
    IsBilinearFrobeniusMinimizer A (sigmaFromCols B) (sigmaFromRows C)
      (ebosBilinearSol A B C) :=
  isBilinearFrobeniusMinimizer_iff_normal_eq.mpr (ebosBilinearSol_normal_eq A B C)

/-- **Algorithm 1 optimality for Problem 1 (`\label{p1}`, `\eqref{eq:1.1}`)**:
`ebosBilinearBlockSol A B C` minimizes `‖A - ∑ i, ∑ j, B i * X i j * C j‖`. -/
theorem isBlockBilinearFrobeniusMinimizer_ebosBilinearBlockSol (A : Matrix m n 𝕜)
    (B : ∀ i : Fin p, Matrix m (g i) 𝕜) (C : ∀ j : Fin q, Matrix (h j) n 𝕜) :
    IsBlockBilinearFrobeniusMinimizer A B C (ebosBilinearBlockSol A B C) := by
  rw [isBlockBilinearFrobeniusMinimizer_iff_blockMatrixEquiv]
  have heq : blockMatrixEquiv (ebosBilinearBlockSol A B C) = ebosBilinearSol A B C := by
    ext ⟨i, a⟩ ⟨j, b⟩; rfl
  rw [heq]
  exact isBilinearFrobeniusMinimizer_ebosBilinearSol A B C

/-- **Unique optimal reconstruction (`\eqref{eq:1.5}`)**:
`∑ i, ∑ j, B i * X_{+,ij} * C j = B * B.pinv * A * C.pinv * C`. -/
theorem bilinearApproxSum_ebosBilinearBlockSol_eq_pinv (A : Matrix m n 𝕜)
    (B : ∀ i : Fin p, Matrix m (g i) 𝕜) (C : ∀ j : Fin q, Matrix (h j) n 𝕜) :
    bilinearApproxSum B C (ebosBilinearBlockSol A B C) =
      sigmaFromCols B * (sigmaFromCols B).pinv * A * (sigmaFromRows C).pinv *
        sigmaFromRows C := by
  rw [bilinearApproxSum_eq_sigmaFromCols_mul]
  have heq : blockMatrixEquiv (ebosBilinearBlockSol A B C) = ebosBilinearSol A B C := by
    ext ⟨i, a⟩ ⟨j, b⟩; rfl
  rw [heq]
  exact bilinear_normal_eq_iff_mul_eq.mp (ebosBilinearSol_normal_eq A B C)

end EBOSAlgorithm

end Papers.arxiv_2412_10614
