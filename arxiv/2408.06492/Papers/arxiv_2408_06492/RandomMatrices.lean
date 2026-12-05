module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "A random walk on the category
   of finite abelian $p$-groups", arXiv:2408.06492v1, https://arxiv.org/abs/2408.06492v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06492.PadicAutHaar
public import Papers.arxiv_2408_06492.Operators
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# $p$-adic Random Matrices and Transition Kernels

Matrix representability, explicit extension classes of row-augmented $p$-adic matrices, the
exact correspondence between Haar-random bordered $p$-adic matrices and the transition kernels
$d^*, d, \Delta_0, d^{*k}, d^k, \Delta_0^{\mathbb{Z}_p^k}, \delta_0$, the composability identity
$\Delta_0^{\mathbb{Z}_p^k} \circ \Delta_0^{\mathbb{Z}_p^l} = \Delta_0^{\mathbb{Z}_p^{k+l}}$,
and the block-matrix lemmas for $\Delta_0(d^k(G \times \mathbb{Z}_p^k))$ from Sections 1, 2.5,
and 3.4 of Nikita Lvov, *A Random Walk on the Category of Finite Abelian $p$-groups*
(`arXiv:2408.06492v1`), proved under standard Lean axioms.

## Main declarations

* **Matrix representability**:
  `Papers.arxiv_2408_06492.exists_matrixCoker_addEquiv_group0`.
* **Block matrix constructions**:
  `Papers.arxiv_2408_06492.augmentRow`, `Papers.arxiv_2408_06492.augmentCol`,
  `Papers.arxiv_2408_06492.augmentBorder1`, `Papers.arxiv_2408_06492.augmentRows`,
  `Papers.arxiv_2408_06492.augmentCols`, `Papers.arxiv_2408_06492.augmentBorder`,
  `Papers.arxiv_2408_06492.matrixLemmaBlock`, `Papers.arxiv_2408_06492.actionOfDeltaBlock`.
* **Extension classes of row-augmented matrices**:
  `Papers.arxiv_2408_06492.augmentRowsShortExact`,
  `Papers.arxiv_2408_06492.augmentRowShortExact`,
  `Papers.arxiv_2408_06492.augmentRows_extClass_eq`,
  `Papers.arxiv_2408_06492.augmentRow_extClass_eq`,
  `Papers.arxiv_2408_06492.haarProb_augmentRows_extClass_eq`,
  `Papers.arxiv_2408_06492.haarProb_augmentRow_extClass_eq`.

## Source correspondence

Corresponds to `arXiv:2408.06492v1`:
* Section 1.2 and Section 1.3 (rank-$k$ Lemma L1457).
* Section 1.4.2.
* Section 2.5.
* Section 3.4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_06492

open Filter Function Matrix MeasureTheory PaperLib Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Matrix Representability of Finite Abelian $p$-Groups -/

section Representability

private noncomputable def zmodPowEquivPadicSpan {p : ℕ} [Fact p.Prime] (m : ℕ) :
    ZMod (p ^ m) ≃+ (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ m}) :=
  have hsurj : Surjective (PadicInt.toZModPow (p := p) m).toAddMonoidHom := fun z ↦ by
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨(k : ℤ_[p]), map_intCast (PadicInt.toZModPow m) k⟩
  (QuotientAddGroup.quotientKerEquivOfSurjective _ hsurj).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq (by
      ext x
      rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup]
      change PadicInt.toZModPow m x = 0 ↔ x ∈ Ideal.span {(p : ℤ_[p]) ^ m}
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]))

private lemma range_diagonal_mulVecLin {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (d : ι → R) :
    LinearMap.range (Matrix.diagonal d).mulVecLin =
      Submodule.pi Set.univ fun i ↦ Ideal.span {d i} := by
  ext y
  rw [LinearMap.mem_range, Submodule.mem_pi]
  refine ⟨fun ⟨x, hx⟩ i _ ↦ ?_, fun hy ↦ ?_⟩
  · have hi : d i * x i = y i := by
      simpa [Matrix.mulVec_diagonal] using congr_fun hx i
    rw [← hi, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  · choose x hx using fun i : ι ↦ Ideal.mem_span_singleton.mp (hy i trivial)
    refine ⟨x, funext fun i ↦ ?_⟩
    simpa [Matrix.mulVec_diagonal] using (hx i).symm

/-- **Lemma**: Every finite abelian $p$-group `G : X0 p` is
additively isomorphic to `matrixCoker M` for a nonsingular square $p$-adic integer matrix $M$. -/
theorem exists_matrixCoker_addEquiv_group0 {p : ℕ} [Fact p.Prime] (G : X0 p) :
    ∃ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ_[p]),
      M.det ≠ 0 ∧ Nonempty (matrixCoker M ≃+ Group0 G) := by
  let parts := G.part.2.parts.sort (· ≥ ·)
  let n := parts.length
  let d : Fin n → ℤ_[p] := fun i ↦ (p : ℤ_[p]) ^ (parts.get i)
  let M : Matrix (Fin n) (Fin n) ℤ_[p] := Matrix.diagonal d
  have hp : p.Prime := Fact.out
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
      pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  refine ⟨n, M, hdet, ?_⟩
  let qPi : matrixCoker M →ₗ[ℤ_[p]] (∀ i : Fin n, ℤ_[p] ⧸ Ideal.span {d i}) :=
    Submodule.liftQ _ (LinearMap.pi fun i ↦ (Ideal.span {d i}).mkQ.comp (LinearMap.proj i))
      (fun y hy ↦ by
        rw [range_diagonal_mulVecLin, Submodule.mem_pi] at hy
        rw [LinearMap.mem_ker]
        ext i
        exact (Submodule.Quotient.mk_eq_zero _).mpr (hy i trivial))
  have hqPi_bij : Bijective qPi := by
    refine ⟨(injective_iff_map_eq_zero qPi).mpr fun q hq ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [Submodule.Quotient.mk_eq_zero, range_diagonal_mulVecLin, Submodule.mem_pi]
      intro i _
      have hi := congr_fun hq i
      exact (Submodule.Quotient.mk_eq_zero _).mp hi
    · choose y hy using fun i : Fin n ↦ Submodule.Quotient.mk_surjective _ (z i)
      exact ⟨Submodule.Quotient.mk y, funext hy⟩
  let eCoker : matrixCoker M ≃+ (∀ i : Fin n, ℤ_[p] ⧸ Ideal.span {d i}) :=
    (LinearEquiv.ofBijective qPi hqPi_bij).toAddEquiv
  let eParts : (∀ i : Fin n, ℤ_[p] ⧸ Ideal.span {d i}) ≃+
      AddCommGroup.partitionAbelianPGroup p G.part.2 :=
    AddEquiv.piCongrRight fun i ↦ (zmodPowEquivPadicSpan (p := p) (parts.get i)).symm
  exact ⟨eCoker.trans (eParts.trans (group0EquivPartitionGroup G).symm)⟩

end Representability

/-! ### 2. Block Matrix Constructions and Cokernel Equivalences -/

section BlockMatrices

/-- Append a single row vector `v` below a matrix `M`. -/
def augmentRow {m n : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin n) R) (v : Fin n → R) :
    Matrix (Fin (m + 1)) (Fin n) R :=
  Matrix.of fun i j ↦ Fin.snoc (α := fun _ ↦ R) (fun i' : Fin m ↦ M i' j) (v j) i

/-- Append a single column vector `w` to the right of a matrix `M`. -/
def augmentCol {m n : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin n) R) (w : Fin m → R) :
    Matrix (Fin m) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦ Fin.snoc (α := fun _ ↦ R) (fun j' : Fin n ↦ M i j') (w i) j

/-- Border an $m \times n$ matrix `M` on the right by `w`, below by `v`, and in the corner by `c`.
-/
def augmentBorder1 {m n : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin n) R) (w : Fin m → R)
    (v : Fin n → R) (c : R) : Matrix (Fin (m + 1)) (Fin (n + 1)) R :=
  augmentCol (augmentRow M v) (Fin.snoc (α := fun _ ↦ R) w c)

/-- Stack `M` above a $k \times n$ matrix `V`. -/
def augmentRows {m n k : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin n) R)
    (V : Matrix (Fin k) (Fin n) R) : Matrix (Fin (m + k)) (Fin n) R :=
  (Matrix.fromRows M V).reindex finSumFinEquiv (Equiv.refl (Fin n))

/-- Place `M` to the left of an $m \times k$ matrix `W`. -/
def augmentCols {m n k : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin n) R)
    (W : Matrix (Fin m) (Fin k) R) : Matrix (Fin m) (Fin (n + k)) R :=
  (Matrix.fromCols M W).reindex (Equiv.refl (Fin m)) finSumFinEquiv

/-- Doubly-bordered block matrix $\begin{pmatrix} M & W \\ V & C \end{pmatrix}$ of size
$(m + k) \times (n + l)$. -/
def augmentBorder {m n k l : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin n) R)
    (W : Matrix (Fin m) (Fin l) R) (V : Matrix (Fin k) (Fin n) R)
    (C : Matrix (Fin k) (Fin l) R) : Matrix (Fin (m + k)) (Fin (n + l)) R :=
  (Matrix.fromBlocks M W V C).reindex finSumFinEquiv finSumFinEquiv

/-- Block matrix $\begin{pmatrix} M & 0 \\ V & C \end{pmatrix}$ from Lemma 3.9 (`matrixlemma`).
-/
def matrixLemmaBlock {n k : ℕ} {R : Type*} [Zero R] (M : Matrix (Fin n) (Fin n) R)
    (V : Matrix (Fin k) (Fin n) R) (C : Matrix (Fin k) (Fin k) R) :
    Matrix (Fin (n + k)) (Fin (n + k)) R :=
  augmentBorder M 0 V C

/-- Block matrix from Lemma 3.14 (`actionofdelta`) with $k$ zero top-right columns, one starred
rightmost column `w`, and bottom $(k + 1)$ rows `(Brows, C)`. -/
def actionOfDeltaBlock {n k : ℕ} {R : Type*} [Zero R] (M : Matrix (Fin n) (Fin n) R)
    (w : Fin n → R) (Brows : Matrix (Fin (k + 1)) (Fin n) R)
    (C : Matrix (Fin (k + 1)) (Fin (k + 1)) R) :
    Matrix (Fin (n + (k + 1))) (Fin (n + (k + 1))) R :=
  augmentBorder M (Matrix.of fun i j ↦ if j.val < k then 0 else w i) Brows C

lemma augmentBorder_def {m n k l : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin n) R)
    (W : Matrix (Fin m) (Fin l) R) (V : Matrix (Fin k) (Fin n) R)
    (C : Matrix (Fin k) (Fin l) R) :
    augmentBorder M W V C =
      (Matrix.fromBlocks M W V C).reindex finSumFinEquiv finSumFinEquiv := by rfl

lemma matrixLemmaBlock_def {n k : ℕ} {R : Type*} [Zero R] (M : Matrix (Fin n) (Fin n) R)
    (V : Matrix (Fin k) (Fin n) R) (C : Matrix (Fin k) (Fin k) R) :
    matrixLemmaBlock M V C = augmentBorder M 0 V C := by rfl

lemma actionOfDeltaBlock_def {n k : ℕ} {R : Type*} [Zero R] (M : Matrix (Fin n) (Fin n) R)
    (w : Fin n → R) (Brows : Matrix (Fin (k + 1)) (Fin n) R)
    (C : Matrix (Fin (k + 1)) (Fin (k + 1)) R) :
    actionOfDeltaBlock M w Brows C =
      augmentBorder M (Matrix.of fun i j ↦ if j.val < k then 0 else w i) Brows C := by rfl

@[simp] lemma augmentRow_castSucc {m n : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin n) R)
    (v : Fin n → R) (i : Fin m) (j : Fin n) : augmentRow M v i.castSucc j = M i j := by
  simp [augmentRow]

@[simp] lemma augmentRow_last {m n : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin n) R)
    (v : Fin n → R) (j : Fin n) : augmentRow M v (Fin.last m) j = v j := by
  simp [augmentRow]

@[simp] lemma augmentCol_castSucc {m n : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin n) R)
    (w : Fin m → R) (i : Fin m) (j : Fin n) : augmentCol M w i j.castSucc = M i j := by
  simp [augmentCol]

@[simp] lemma augmentCol_last {m n : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin n) R)
    (w : Fin m → R) (i : Fin m) : augmentCol M w i (Fin.last n) = w i := by
  simp [augmentCol]

@[simp] lemma augmentRows_castAdd {m n k : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin n) R)
    (V : Matrix (Fin k) (Fin n) R) (i : Fin m) (j : Fin n) :
    augmentRows M V (Fin.castAdd k i) j = M i j := by
  simp [augmentRows, Matrix.reindex_apply, finSumFinEquiv_symm_apply_castAdd]

@[simp] lemma augmentRows_natAdd {m n k : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin n) R)
    (V : Matrix (Fin k) (Fin n) R) (i : Fin k) (j : Fin n) :
    augmentRows M V (Fin.natAdd m i) j = V i j := by
  simp [augmentRows, Matrix.reindex_apply, finSumFinEquiv_symm_apply_natAdd]

@[simp] lemma augmentCols_castAdd {m n k : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin n) R)
    (W : Matrix (Fin m) (Fin k) R) (i : Fin m) (j : Fin n) :
    augmentCols M W i (Fin.castAdd k j) = M i j := by
  simp [augmentCols, Matrix.reindex_apply, finSumFinEquiv_symm_apply_castAdd]

@[simp] lemma augmentCols_natAdd {m n k : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin n) R)
    (W : Matrix (Fin m) (Fin k) R) (i : Fin m) (j : Fin k) :
    augmentCols M W i (Fin.natAdd n j) = W i j := by
  simp [augmentCols, Matrix.reindex_apply, finSumFinEquiv_symm_apply_natAdd]

@[simp] lemma augmentBorder1_castSucc_castSucc {m n : ℕ} {R : Type*}
    (M : Matrix (Fin m) (Fin n) R) (w : Fin m → R) (v : Fin n → R) (c : R)
    (i : Fin m) (j : Fin n) :
    augmentBorder1 M w v c i.castSucc j.castSucc = M i j := by
  simp [augmentBorder1]

@[simp] lemma augmentBorder1_castSucc_last {m n : ℕ} {R : Type*}
    (M : Matrix (Fin m) (Fin n) R) (w : Fin m → R) (v : Fin n → R) (c : R) (i : Fin m) :
    augmentBorder1 M w v c i.castSucc (Fin.last n) = w i := by
  simp [augmentBorder1]

@[simp] lemma augmentBorder1_last_castSucc {m n : ℕ} {R : Type*}
    (M : Matrix (Fin m) (Fin n) R) (w : Fin m → R) (v : Fin n → R) (c : R) (j : Fin n) :
    augmentBorder1 M w v c (Fin.last m) j.castSucc = v j := by
  simp [augmentBorder1]

@[simp] lemma augmentBorder1_last_last {m n : ℕ} {R : Type*}
    (M : Matrix (Fin m) (Fin n) R) (w : Fin m → R) (v : Fin n → R) (c : R) :
    augmentBorder1 M w v c (Fin.last m) (Fin.last n) = c := by
  simp [augmentBorder1]

@[simp] lemma augmentBorder_castAdd_castAdd {m n k l : ℕ} {R : Type*}
    (M : Matrix (Fin m) (Fin n) R) (W : Matrix (Fin m) (Fin l) R)
    (V : Matrix (Fin k) (Fin n) R) (C : Matrix (Fin k) (Fin l) R) (i : Fin m) (j : Fin n) :
    augmentBorder M W V C (Fin.castAdd k i) (Fin.castAdd l j) = M i j := by
  simp [augmentBorder, Matrix.reindex_apply, finSumFinEquiv_symm_apply_castAdd]

@[simp] lemma augmentBorder_castAdd_natAdd {m n k l : ℕ} {R : Type*}
    (M : Matrix (Fin m) (Fin n) R) (W : Matrix (Fin m) (Fin l) R)
    (V : Matrix (Fin k) (Fin n) R) (C : Matrix (Fin k) (Fin l) R) (i : Fin m) (j : Fin l) :
    augmentBorder M W V C (Fin.castAdd k i) (Fin.natAdd n j) = W i j := by
  simp [augmentBorder, Matrix.reindex_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd]

@[simp] lemma augmentBorder_natAdd_castAdd {m n k l : ℕ} {R : Type*}
    (M : Matrix (Fin m) (Fin n) R) (W : Matrix (Fin m) (Fin l) R)
    (V : Matrix (Fin k) (Fin n) R) (C : Matrix (Fin k) (Fin l) R) (i : Fin k) (j : Fin n) :
    augmentBorder M W V C (Fin.natAdd m i) (Fin.castAdd l j) = V i j := by
  simp [augmentBorder, Matrix.reindex_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd]

@[simp] lemma augmentBorder_natAdd_natAdd {m n k l : ℕ} {R : Type*}
    (M : Matrix (Fin m) (Fin n) R) (W : Matrix (Fin m) (Fin l) R)
    (V : Matrix (Fin k) (Fin n) R) (C : Matrix (Fin k) (Fin l) R) (i : Fin k) (j : Fin l) :
    augmentBorder M W V C (Fin.natAdd m i) (Fin.natAdd n j) = C i j := by
  simp [augmentBorder, Matrix.reindex_apply, finSumFinEquiv_symm_apply_natAdd]

@[simp] lemma matrixLemmaBlock_castAdd_castAdd {n k : ℕ} {R : Type*} [Zero R]
    (M : Matrix (Fin n) (Fin n) R) (V : Matrix (Fin k) (Fin n) R)
    (C : Matrix (Fin k) (Fin k) R) (i j : Fin n) :
    matrixLemmaBlock M V C (Fin.castAdd k i) (Fin.castAdd k j) = M i j :=
  augmentBorder_castAdd_castAdd M 0 V C i j

@[simp] lemma matrixLemmaBlock_castAdd_natAdd {n k : ℕ} {R : Type*} [Zero R]
    (M : Matrix (Fin n) (Fin n) R) (V : Matrix (Fin k) (Fin n) R)
    (C : Matrix (Fin k) (Fin k) R) (i : Fin n) (j : Fin k) :
    matrixLemmaBlock M V C (Fin.castAdd k i) (Fin.natAdd n j) = 0 :=
  augmentBorder_castAdd_natAdd M 0 V C i j

@[simp] lemma matrixLemmaBlock_natAdd_castAdd {n k : ℕ} {R : Type*} [Zero R]
    (M : Matrix (Fin n) (Fin n) R) (V : Matrix (Fin k) (Fin n) R)
    (C : Matrix (Fin k) (Fin k) R) (i : Fin k) (j : Fin n) :
    matrixLemmaBlock M V C (Fin.natAdd n i) (Fin.castAdd k j) = V i j :=
  augmentBorder_natAdd_castAdd M 0 V C i j

@[simp] lemma matrixLemmaBlock_natAdd_natAdd {n k : ℕ} {R : Type*} [Zero R]
    (M : Matrix (Fin n) (Fin n) R) (V : Matrix (Fin k) (Fin n) R)
    (C : Matrix (Fin k) (Fin k) R) (i j : Fin k) :
    matrixLemmaBlock M V C (Fin.natAdd n i) (Fin.natAdd n j) = C i j :=
  augmentBorder_natAdd_natAdd M 0 V C i j

@[simp] lemma actionOfDeltaBlock_castAdd_castAdd {n k : ℕ} {R : Type*} [Zero R]
    (M : Matrix (Fin n) (Fin n) R) (w : Fin n → R)
    (Brows : Matrix (Fin (k + 1)) (Fin n) R) (C : Matrix (Fin (k + 1)) (Fin (k + 1)) R)
    (i j : Fin n) :
    actionOfDeltaBlock M w Brows C (Fin.castAdd (k + 1) i) (Fin.castAdd (k + 1) j) = M i j :=
  augmentBorder_castAdd_castAdd M _ Brows C i j

@[simp] lemma actionOfDeltaBlock_castAdd_natAdd {n k : ℕ} {R : Type*} [Zero R]
    (M : Matrix (Fin n) (Fin n) R) (w : Fin n → R)
    (Brows : Matrix (Fin (k + 1)) (Fin n) R) (C : Matrix (Fin (k + 1)) (Fin (k + 1)) R)
    (i : Fin n) (j : Fin (k + 1)) :
    actionOfDeltaBlock M w Brows C (Fin.castAdd (k + 1) i) (Fin.natAdd n j) =
      if j.val < k then 0 else w i :=
  augmentBorder_castAdd_natAdd M _ Brows C i j

@[simp] lemma actionOfDeltaBlock_natAdd_castAdd {n k : ℕ} {R : Type*} [Zero R]
    (M : Matrix (Fin n) (Fin n) R) (w : Fin n → R)
    (Brows : Matrix (Fin (k + 1)) (Fin n) R) (C : Matrix (Fin (k + 1)) (Fin (k + 1)) R)
    (i : Fin (k + 1)) (j : Fin n) :
    actionOfDeltaBlock M w Brows C (Fin.natAdd n i) (Fin.castAdd (k + 1) j) = Brows i j :=
  augmentBorder_natAdd_castAdd M _ Brows C i j

@[simp] lemma actionOfDeltaBlock_natAdd_natAdd {n k : ℕ} {R : Type*} [Zero R]
    (M : Matrix (Fin n) (Fin n) R) (w : Fin n → R)
    (Brows : Matrix (Fin (k + 1)) (Fin n) R) (C : Matrix (Fin (k + 1)) (Fin (k + 1)) R)
    (i j : Fin (k + 1)) :
    actionOfDeltaBlock M w Brows C (Fin.natAdd n i) (Fin.natAdd n j) = C i j :=
  augmentBorder_natAdd_natAdd M _ Brows C i j

lemma augmentBorder_eq_augmentCols_augmentRows {m n k l : ℕ} {R : Type*}
    (M : Matrix (Fin m) (Fin n) R) (W : Matrix (Fin m) (Fin l) R)
    (V : Matrix (Fin k) (Fin n) R) (C : Matrix (Fin k) (Fin l) R) :
    augmentBorder M W V C = augmentCols (augmentRows M V) (augmentRows W C) := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [augmentBorder, Matrix.reindex_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd]

lemma augmentBorder1_eq_augmentBorder {m n : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin n) R)
    (w : Fin m → R) (v : Fin n → R) (c : R) :
    augmentBorder1 M w v c =
      augmentBorder M (Matrix.of fun i _ ↦ w i) (Matrix.of fun _ j ↦ v j)
        (Matrix.of fun _ _ ↦ c) := by
  ext i j
  induction i using Fin.lastCases with
  | cast i =>
    induction j using Fin.lastCases with
    | cast j =>
      change augmentCol (augmentRow M v) (Fin.snoc (α := fun _ ↦ R) w c) i.castSucc j.castSucc =
        augmentBorder _ _ _ _ (Fin.castAdd 1 i) (Fin.castAdd 1 j)
      simp [augmentBorder, Matrix.reindex_apply, finSumFinEquiv_symm_apply_castAdd]
    | last =>
      change augmentCol (augmentRow M v) (Fin.snoc (α := fun _ ↦ R) w c) i.castSucc (Fin.last n) =
        augmentBorder _ _ _ _ (Fin.castAdd 1 i) (Fin.natAdd n 0)
      simp [augmentBorder, Matrix.reindex_apply, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd]
  | last =>
    induction j using Fin.lastCases with
    | cast j =>
      change augmentCol (augmentRow M v) (Fin.snoc (α := fun _ ↦ R) w c) (Fin.last m) j.castSucc =
        augmentBorder _ _ _ _ (Fin.natAdd m 0) (Fin.castAdd 1 j)
      simp [augmentBorder, Matrix.reindex_apply, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd]
    | last =>
      change augmentCol (augmentRow M v) (Fin.snoc (α := fun _ ↦ R) w c) (Fin.last m) (Fin.last n) =
        augmentBorder _ _ _ _ (Fin.natAdd m 0) (Fin.natAdd n 0)
      simp [augmentBorder, Matrix.reindex_apply, finSumFinEquiv_symm_apply_natAdd]

lemma augmentRow_eq_augmentRows {m n : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin n) R)
    (v : Fin n → R) : augmentRow M v = augmentRows M (Matrix.of fun _ j ↦ v j) := by
  ext i j
  induction i using Fin.lastCases with
  | cast i =>
    change augmentRow M v i.castSucc j = augmentRows M _ (Fin.castAdd 1 i) j
    simp
  | last =>
    change augmentRow M v (Fin.last m) j = augmentRows M _ (Fin.natAdd m 0) j
    simp

lemma augmentCol_eq_augmentCols {m n : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin n) R)
    (w : Fin m → R) : augmentCol M w = augmentCols M (Matrix.of fun i _ ↦ w i) := by
  ext i j
  induction j using Fin.lastCases with
  | cast j =>
    change augmentCol M w i j.castSucc = augmentCols M _ i (Fin.castAdd 1 j)
    simp
  | last =>
    change augmentCol M w i (Fin.last n) = augmentCols M _ i (Fin.natAdd n 0)
    simp

lemma matrixCoker_linearEquiv_of_row_reindex {m₁ m₂ n : ℕ} {R : Type*} [CommRing R]
    (e : Fin m₁ ≃ Fin m₂) (A : Matrix (Fin m₁) (Fin n) R) :
    Nonempty (matrixCoker (A.reindex e (Equiv.refl (Fin n))) ≃ₗ[R] matrixCoker A) := by
  let E : (Fin m₂ → R) ≃ₗ[R] (Fin m₁ → R) := LinearEquiv.funCongrLeft R R e
  have hE_mulVec : ∀ x : Fin n → R,
      E ((A.reindex e (Equiv.refl (Fin n))).mulVecLin x) = A.mulVecLin x :=
    fun x ↦ funext fun i ↦ by
      change ∑ j : Fin n, A (e.symm (e i)) j * x j = ∑ j : Fin n, A i j * x j
      simp
  have hrange : (LinearMap.range (A.reindex e (Equiv.refl (Fin n))).mulVecLin).map E.toLinearMap =
      LinearMap.range A.mulVecLin := by
    ext z
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_toLinearMap]
    refine ⟨fun ⟨y, ⟨x, hxy⟩, hyz⟩ ↦ ⟨x, ?_⟩, fun ⟨x, hx⟩ ↦
      ⟨(A.reindex e (Equiv.refl (Fin n))).mulVecLin x, ⟨x, rfl⟩, ?_⟩⟩
    · rw [← hyz, ← hxy, hE_mulVec]
    · rw [← hx, hE_mulVec]
  exact ⟨Submodule.Quotient.equiv _ _ E hrange⟩

lemma matrixCoker_eq_of_col_reindex {m n₁ n₂ : ℕ} {R : Type*} [CommRing R]
    (e : Fin n₁ ≃ Fin n₂) (A : Matrix (Fin m) (Fin n₁) R) :
    matrixCoker (A.reindex (Equiv.refl (Fin m)) e) = matrixCoker A := by
  have hrange : LinearMap.range (A.reindex (Equiv.refl (Fin m)) e).mulVecLin =
      LinearMap.range A.mulVecLin := by
    ext y
    simp only [LinearMap.mem_range]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨x ∘ e, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨x ∘ e.symm, ?_⟩⟩
    · rw [← hx]; ext i
      change ∑ j : Fin n₁, A i j * x (e j) = ∑ j : Fin n₂, A i (e.symm j) * x j
      simpa using Equiv.sum_comp e fun j ↦ A i (e.symm j) * x j
    · rw [← hx]; ext i
      change ∑ j : Fin n₂, A i (e.symm j) * x (e.symm j) = ∑ j : Fin n₁, A i j * x j
      exact Equiv.sum_comp e.symm fun j ↦ A i j * x j
  rw [matrixCoker_def, matrixCoker_def, hrange]

end BlockMatrices

/-! ### 3. Extension Classes of Row-Augmented Matrices -/

section ExtClassRowAugmented

private lemma castPadicVec_mulVec {p m n : ℕ} [Fact p.Prime] (M : Matrix (Fin m) (Fin n) ℤ_[p])
    (x : Fin n → ℤ_[p]) (i : Fin m) :
    ((M.mulVec x i : ℤ_[p]) : ℚ_[p]) =
      (M.map (algebraMap ℤ_[p] ℚ_[p])).mulVec (fun j ↦ (x j : ℚ_[p])) i := by
  simp [Matrix.mulVec, dotProduct]

private noncomputable def augmentRowsInj {p m n k : ℕ} [Fact p.Prime]
    (M : Matrix (Fin m) (Fin n) ℤ_[p]) (V : Matrix (Fin k) (Fin n) ℤ_[p]) :
    (Fin k → ℤ_[p]) →ₗ[ℤ_[p]] matrixCoker (augmentRows M V) :=
  let liftBot : (Fin k → ℤ_[p]) →ₗ[ℤ_[p]] (Fin (m + k) → ℤ_[p]) :=
    { toFun := fun u ↦ Fin.addCases (fun _ ↦ 0) u
      map_add' := fun u₁ u₂ ↦ funext fun i ↦ by
        induction i using Fin.addCases <;> simp
      map_smul' := fun c u ↦ funext fun i ↦ by
        induction i using Fin.addCases <;> simp }
  (LinearMap.range (augmentRows M V).mulVecLin).mkQ.comp liftBot

private noncomputable def augmentRowsProj {p m n k : ℕ} [Fact p.Prime]
    (M : Matrix (Fin m) (Fin n) ℤ_[p]) (V : Matrix (Fin k) (Fin n) ℤ_[p]) :
    matrixCoker (augmentRows M V) →ₗ[ℤ_[p]] matrixCoker M :=
  let projTop : (Fin (m + k) → ℤ_[p]) →ₗ[ℤ_[p]] (Fin m → ℤ_[p]) :=
    { toFun := fun y i ↦ y (Fin.castAdd k i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  Submodule.liftQ _ ((LinearMap.range M.mulVecLin).mkQ.comp projTop)
    (fun y hy ↦ by
      obtain ⟨x, rfl⟩ := hy
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      refine ⟨x, funext fun i ↦ ?_⟩
      change ∑ j : Fin n, M i j * x j = ∑ j : Fin n, augmentRows M V (Fin.castAdd k i) j * x j
      simp)

private lemma augmentRowsInj_apply {p m n k : ℕ} [Fact p.Prime]
    (M : Matrix (Fin m) (Fin n) ℤ_[p]) (V : Matrix (Fin k) (Fin n) ℤ_[p])
    (u : Fin k → ℤ_[p]) :
    augmentRowsInj M V u = Submodule.Quotient.mk (Fin.addCases (fun _ ↦ 0) u) := by
  simp [augmentRowsInj]

private lemma augmentRowsProj_mk {p m n k : ℕ} [Fact p.Prime]
    (M : Matrix (Fin m) (Fin n) ℤ_[p]) (V : Matrix (Fin k) (Fin n) ℤ_[p])
    (y : Fin (m + k) → ℤ_[p]) :
    augmentRowsProj M V (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (fun i : Fin m ↦ y (Fin.castAdd k i)) := by
  simp [augmentRowsProj]

/-- Short exact sequence $0 \to \mathbb{Z}_p^k \to \mathrm{coker}(\mathrm{augmentRows}\,M\,V)
\to \mathrm{coker}(M) \to 0$ when $M \in M_n(\mathbb{Z}_p)$ is nonsingular. -/
noncomputable def augmentRowsShortExact {p n k : ℕ} [Fact p.Prime]
    {M : Matrix (Fin n) (Fin n) ℤ_[p]} (hM : M.det ≠ 0) (V : Matrix (Fin k) (Fin n) ℤ_[p]) :
    ShortExactExt ℤ_[p] (Fin k → ℤ_[p]) (matrixCoker (augmentRows M V)) (matrixCoker M) where
  inj := augmentRowsInj M V
  proj := augmentRowsProj M V
  inj_injective := (injective_iff_map_eq_zero _).mpr fun u hu ↦ by
    rw [augmentRowsInj_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at hu
    obtain ⟨x, hx⟩ := hu
    have hMx : M.mulVecLin x = 0 := funext fun i ↦ by
      have hi := congr_fun hx (Fin.castAdd k i)
      simpa [Matrix.mulVec, dotProduct] using hi
    have hx0 : x = 0 := injective_mulVecLin_of_det_ne_zero hM (hMx.trans (map_zero _).symm)
    ext j
    have hj := congr_fun hx (Fin.natAdd n j)
    simpa [hx0, Matrix.mulVec, dotProduct] using hj.symm
  proj_surjective g := by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ g
    refine ⟨Submodule.Quotient.mk (Fin.addCases y (fun _ ↦ 0)), ?_⟩
    rw [augmentRowsProj_mk]
    congr 1
    ext i
    simp
  range_eq_ker := by
    ext q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker, augmentRowsProj_mk, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu⟩
      rw [augmentRowsInj_apply, Submodule.Quotient.eq, LinearMap.mem_range] at hu
      obtain ⟨x, hx⟩ := hu
      refine ⟨-x, funext fun i ↦ ?_⟩
      have hi := congr_fun hx (Fin.castAdd k i)
      rw [Matrix.mulVecLin_apply, Pi.sub_apply, Fin.addCases_left, zero_sub] at hi
      calc
        M.mulVecLin (-x) i = -M.mulVec x i := by simp [Matrix.mulVec_neg]
        _ = -(augmentRows M V).mulVec x (Fin.castAdd k i) := by
          simp [Matrix.mulVec, dotProduct]
        _ = -(-y (Fin.castAdd k i)) := by rw [hi]
        _ = y (Fin.castAdd k i) := neg_neg _
    · rintro ⟨x, hx⟩
      refine ⟨fun j ↦ y (Fin.natAdd n j) - V.mulVec x j, ?_⟩
      rw [augmentRowsInj_apply, Submodule.Quotient.eq, LinearMap.mem_range]
      refine ⟨-x, funext fun i ↦ ?_⟩
      induction i using Fin.addCases with
      | left i =>
        have hi := congr_fun hx i
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_neg, Pi.neg_apply, Pi.sub_apply,
          Fin.addCases_left, zero_sub]
        congr 1
        simpa [Matrix.mulVec, dotProduct] using hi
      | right j =>
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_neg, Pi.neg_apply, Pi.sub_apply,
          Fin.addCases_right, sub_sub_cancel_left]
        congr 1
        simp [Matrix.mulVec, dotProduct]

/-- Rank-$1$ short exact sequence $0 \to \mathbb{Z}_p \to \mathrm{coker}(\mathrm{augmentRow}\,M\,v)
\to \mathrm{coker}(M) \to 0$ for nonsingular $M \in M_n(\mathbb{Z}_p)$. -/
noncomputable def augmentRowShortExact {p n : ℕ} [Fact p.Prime]
    {M : Matrix (Fin n) (Fin n) ℤ_[p]} (hM : M.det ≠ 0) (v : Fin n → ℤ_[p]) :
    ShortExactExt ℤ_[p] ℤ_[p] (matrixCoker (augmentRow M v)) (matrixCoker M) where
  inj :=
    let liftLast : ℤ_[p] →ₗ[ℤ_[p]] (Fin (n + 1) → ℤ_[p]) :=
      { toFun := fun z ↦ Fin.snoc (α := fun _ ↦ ℤ_[p]) (fun _ ↦ 0) z
        map_add' := fun z₁ z₂ ↦ funext fun i ↦ by
          induction i using Fin.lastCases <;> simp
        map_smul' := fun c z ↦ funext fun i ↦ by
          induction i using Fin.lastCases <;> simp }
    (LinearMap.range (augmentRow M v).mulVecLin).mkQ.comp liftLast
  proj :=
    let projCast : (Fin (n + 1) → ℤ_[p]) →ₗ[ℤ_[p]] (Fin n → ℤ_[p]) :=
      { toFun := fun y i ↦ y i.castSucc
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    Submodule.liftQ _ ((LinearMap.range M.mulVecLin).mkQ.comp projCast)
      (fun y hy ↦ by
        obtain ⟨x, rfl⟩ := hy
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact ⟨x, funext fun i ↦ by
          change ∑ j, M i j * x j = ∑ j, (augmentRow M v) i.castSucc j * x j
          simp⟩)
  inj_injective z₁ z₂ h := by
    change Submodule.Quotient.mk (Fin.snoc (α := fun _ ↦ ℤ_[p]) (fun _ ↦ 0) z₁) =
      Submodule.Quotient.mk (Fin.snoc (α := fun _ ↦ ℤ_[p]) (fun _ ↦ 0) z₂) at h
    rw [Submodule.Quotient.eq, LinearMap.mem_range] at h
    obtain ⟨x, hx⟩ := h
    have hMx : M.mulVecLin x = 0 := funext fun i ↦ by
      have hi := congr_fun hx i.castSucc
      simpa [Matrix.mulVec, dotProduct] using hi
    have hx0 : x = 0 := injective_mulVecLin_of_det_ne_zero hM (hMx.trans (map_zero _).symm)
    have hlast := congr_fun hx (Fin.last n)
    simp only [hx0, map_zero, Pi.zero_apply, Pi.sub_apply, Fin.snoc_last] at hlast
    exact sub_eq_zero.mp hlast.symm
  proj_surjective g := by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ g
    refine ⟨Submodule.Quotient.mk (Fin.snoc (α := fun _ ↦ ℤ_[p]) y 0), ?_⟩
    change Submodule.Quotient.mk (fun i ↦ Fin.snoc (α := fun _ ↦ ℤ_[p]) y 0 i.castSucc) =
      Submodule.Quotient.mk y
    simp
  range_eq_ker := by
    ext q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [LinearMap.mem_range, LinearMap.mem_ker, Submodule.liftQ_apply,
      LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, hz⟩
      change Submodule.Quotient.mk (Fin.snoc (α := fun _ ↦ ℤ_[p]) (fun _ ↦ 0) z) =
        Submodule.Quotient.mk y at hz
      rw [Submodule.Quotient.eq, LinearMap.mem_range] at hz
      obtain ⟨x, hx⟩ := hz
      refine ⟨-x, funext fun i ↦ ?_⟩
      have hi := congr_fun hx i.castSucc
      simp only [Matrix.mulVecLin_apply, Pi.sub_apply, Fin.snoc_castSucc, zero_sub] at hi
      calc
        M.mulVecLin (-x) i = -(M.mulVec x i) := by simp [Matrix.mulVec_neg]
        _ = -((augmentRow M v).mulVec x i.castSucc) := by simp [Matrix.mulVec, dotProduct]
        _ = -(-y i.castSucc) := by rw [hi]
        _ = y i.castSucc := neg_neg _
    · rintro ⟨x, hx⟩
      refine ⟨y (Fin.last n) - v ⬝ᵥ x, ?_⟩
      change Submodule.Quotient.mk (Fin.snoc (α := fun _ ↦ ℤ_[p]) (fun _ ↦ 0)
          (y (Fin.last n) - v ⬝ᵥ x)) = Submodule.Quotient.mk y
      rw [Submodule.Quotient.eq, LinearMap.mem_range]
      refine ⟨-x, funext fun i ↦ ?_⟩
      induction i using Fin.lastCases with
      | cast i =>
        have hi := congr_fun hx i
        dsimp at hi
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_neg, Pi.neg_apply, Pi.sub_apply,
          Fin.snoc_castSucc, show (augmentRow M v).mulVec x i.castSucc =
            (M *ᵥ x) i by simp [Matrix.mulVec, dotProduct], hi, zero_sub]
      | last =>
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_neg, Pi.neg_apply, Pi.sub_apply, Fin.snoc_last,
          show (augmentRow M v).mulVec x (Fin.last n) = v ⬝ᵥ x by
            simp [Matrix.mulVec, dotProduct], sub_sub_cancel_left]

/-- Character `g ↦ -V M⁻¹ g mod ℤ_p^k` associated to `augmentRows M V`. -/
noncomputable def augmentRowsChar {p n k : ℕ} [Fact p.Prime]
    {M : Matrix (Fin n) (Fin n) ℤ_[p]} (hM : M.det ≠ 0) (V : Matrix (Fin k) (Fin n) ℤ_[p]) :
    matrixCoker M →ₗ[ℤ_[p]] (Fin k → QpModZp p) :=
  let MQ : Matrix (Fin n) (Fin n) ℚ_[p] := M.map (algebraMap ℤ_[p] ℚ_[p])
  let VQ : Matrix (Fin k) (Fin n) ℚ_[p] := V.map (algebraMap ℤ_[p] ℚ_[p])
  have hMQ : IsUnit MQ.det := by
    refine IsUnit.mk0 _ fun h ↦ hM (PadicInt.coe_inj.mp ?_)
    have : MQ = (algebraMap ℤ_[p] ℚ_[p]).mapMatrix M := rfl
    rw [this, ← RingHom.map_det] at h
    simpa using h
  Submodule.liftQ _
    { toFun := fun y i ↦ Submodule.Quotient.mk (-((VQ * MQ⁻¹).mulVec (fun j ↦ (y j : ℚ_[p])) i))
      map_add' := fun y₁ y₂ ↦ funext fun i ↦ by
        have hadd : (fun j ↦ (((y₁ + y₂) j : ℤ_[p]) : ℚ_[p])) =
            (fun j ↦ (y₁ j : ℚ_[p])) + (fun j ↦ (y₂ j : ℚ_[p])) :=
          funext fun j ↦ by simp
        rw [hadd, Matrix.mulVec_add, Pi.add_apply, neg_add, Submodule.Quotient.mk_add]
        rfl
      map_smul' := fun c y ↦ funext fun i ↦ by
        have hsmul : (fun j ↦ ((c • y) j : ℚ_[p])) = (c : ℚ_[p]) • fun j ↦ (y j : ℚ_[p]) :=
          funext fun j ↦ by simp
        rw [hsmul, Matrix.mulVec_smul, Pi.smul_apply, ← smul_neg, smul_eq_mul]
        change (Submodule.Quotient.mk (((c : ℚ_[p]) *
          (-((VQ * MQ⁻¹).mulVec (fun j ↦ (y j : ℚ_[p])) i)))) : QpModZp p) =
          c • Submodule.Quotient.mk (-((VQ * MQ⁻¹).mulVec (fun j ↦ (y j : ℚ_[p])) i))
        rw [← show c • (-((VQ * MQ⁻¹).mulVec (fun j ↦ (y j : ℚ_[p])) i)) =
            (c : ℚ_[p]) * _ from Algebra.smul_def _ _, Submodule.Quotient.mk_smul] }
    (fun y hy ↦ by
      obtain ⟨x, rfl⟩ := hy
      rw [LinearMap.mem_ker]
      ext i
      have hxQ : (fun j ↦ ((M.mulVecLin x j : ℤ_[p]) : ℚ_[p])) =
          MQ.mulVec (fun j ↦ (x j : ℚ_[p])) := funext fun j ↦ castPadicVec_mulVec M x j
      change Submodule.Quotient.mk
        (-((VQ * MQ⁻¹).mulVec (fun j ↦ ((M.mulVecLin x j : ℤ_[p]) : ℚ_[p])) i)) = 0
      rw [hxQ, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul MQ hMQ,
        Matrix.mul_one, Submodule.Quotient.mk_eq_zero, mem_one_submodule_padic_iff]
      have hV : -VQ.mulVec (fun j ↦ (x j : ℚ_[p])) i = ((-V.mulVec x i : ℤ_[p]) : ℚ_[p]) := by
        simp [VQ, Matrix.mulVec, dotProduct]
      rw [hV]
      exact (-V.mulVec x i).2)

/-- **Lemma (`\label{lem:extclass}`, rank-$k$)**: Under `charToExtEquivOfIsAddPGroup`, the
extension `augmentRowsShortExact hM V` corresponds to the character $g \mapsto -V M^{-1} g \bmod
\mathbb{Z}_p^k$. -/
theorem augmentRows_extClass_eq {p n k : ℕ} [Fact p.Prime]
    {M : Matrix (Fin n) (Fin n) ℤ_[p]} (hM : M.det ≠ 0) (V : Matrix (Fin k) (Fin n) ℤ_[p]) :
    (augmentRowsShortExact hM V).extClass =
      charToExtEquivOfIsAddPGroup k (isAddPGroup_matrixCoker_of_det_ne_zero hM)
        (augmentRowsChar hM V) := by
  let MQ : Matrix (Fin n) (Fin n) ℚ_[p] := M.map (algebraMap ℤ_[p] ℚ_[p])
  let VQ : Matrix (Fin k) (Fin n) ℚ_[p] := V.map (algebraMap ℤ_[p] ℚ_[p])
  have hMQ : IsUnit MQ.det := by
    refine IsUnit.mk0 _ fun h ↦ hM (PadicInt.coe_inj.mp ?_)
    have : MQ = (algebraMap ℤ_[p] ℚ_[p]).mapMatrix M := rfl
    rw [this, ← RingHom.map_det] at h; simpa using h
  let ψ : matrixCoker (augmentRows M V) →ₗ[ℤ_[p]] (Fin k → ℚ_[p]) :=
    Submodule.liftQ _
      { toFun := fun y i ↦
          (y (Fin.natAdd n i) : ℚ_[p]) -
            (VQ * MQ⁻¹).mulVec (fun j ↦ (y (Fin.castAdd k j) : ℚ_[p])) i
        map_add' := fun y₁ y₂ ↦ funext fun i ↦ by
          have hadd : (fun j ↦ (((y₁ + y₂) (Fin.castAdd k j) : ℤ_[p]) : ℚ_[p])) =
              (fun j ↦ (y₁ (Fin.castAdd k j) : ℚ_[p])) +
                (fun j ↦ (y₂ (Fin.castAdd k j) : ℚ_[p])) := funext fun j ↦ by simp
          rw [hadd, Matrix.mulVec_add, Pi.add_apply]
          simp only [Pi.add_apply, PadicInt.coe_add]
          ring
        map_smul' := fun c y ↦ funext fun i ↦ by
          have hsm : (fun j ↦ (((c • y) (Fin.castAdd k j) : ℤ_[p]) : ℚ_[p])) =
              (c : ℚ_[p]) • fun j ↦ (y (Fin.castAdd k j) : ℚ_[p]) :=
            funext fun j ↦ by simp
          rw [hsm, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          simp only [Pi.smul_apply, smul_eq_mul, PadicInt.coe_mul, RingHom.id_apply]
          change (c : ℚ_[p]) * (y (Fin.natAdd n i) : ℚ_[p]) -
            (c : ℚ_[p]) * ((VQ * MQ⁻¹).mulVec (fun j ↦ (y (Fin.castAdd k j) : ℚ_[p])) i) =
            c • ((y (Fin.natAdd n i) : ℚ_[p]) -
              (VQ * MQ⁻¹).mulVec (fun j ↦ (y (Fin.castAdd k j) : ℚ_[p])) i)
          rw [show c • ((y (Fin.natAdd n i) : ℚ_[p]) -
            (VQ * MQ⁻¹).mulVec (fun j ↦ (y (Fin.castAdd k j) : ℚ_[p])) i) = (c : ℚ_[p]) * _ from
            Algebra.smul_def _ _]
          ring }
      (fun y hy ↦ by
        obtain ⟨x, rfl⟩ := hy
        rw [LinearMap.mem_ker]
        ext i
        have hcast :
            (fun j ↦ (((augmentRows M V).mulVecLin x (Fin.castAdd k j) : ℤ_[p]) : ℚ_[p])) =
              MQ.mulVec (fun j ↦ (x j : ℚ_[p])) := funext fun j ↦ by
          change (((augmentRows M V).mulVec x (Fin.castAdd k j) : ℤ_[p]) : ℚ_[p]) = _
          simp [Matrix.mulVec, dotProduct, MQ]
        have hnat : (((augmentRows M V).mulVecLin x (Fin.natAdd n i) : ℤ_[p]) : ℚ_[p]) =
            VQ.mulVec (fun j ↦ (x j : ℚ_[p])) i := by
          change (((augmentRows M V).mulVec x (Fin.natAdd n i) : ℤ_[p]) : ℚ_[p]) = _
          simp [Matrix.mulVec, dotProduct, VQ]
        change ((augmentRows M V).mulVecLin x (Fin.natAdd n i) : ℚ_[p]) -
          (VQ * MQ⁻¹).mulVec
            (fun j ↦ ((augmentRows M V).mulVecLin x (Fin.castAdd k j) : ℚ_[p])) i = 0
        rw [hnat, hcast, Matrix.mulVec_mulVec, Matrix.mul_assoc,
          Matrix.nonsing_inv_mul MQ hMQ, Matrix.mul_one, sub_self])
  have hψ : ψ.comp (augmentRowsShortExact hM V).inj = (terminalPruferExt p k).inj := by
    apply LinearMap.ext; intro u
    ext i
    rw [LinearMap.comp_apply, terminalPruferExt_inj_apply]
    change ((Fin.addCases (fun _ ↦ (0 : ℤ_[p])) u (Fin.natAdd n i) : ℤ_[p]) : ℚ_[p]) -
      (VQ * MQ⁻¹).mulVec
        (fun j ↦ ((Fin.addCases (fun _ ↦ (0 : ℤ_[p])) u (Fin.castAdd k j) : ℤ_[p]) : ℚ_[p])) i =
      (u i : ℚ_[p])
    simp [show (fun _ : Fin n ↦ (0 : ℚ_[p])) = 0 from rfl]
  have hφ : (terminalPruferExt p k).proj.comp ψ =
      (augmentRowsChar hM V).comp (augmentRowsShortExact hM V).proj := by
    apply LinearMap.ext; intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    ext i
    rw [LinearMap.comp_apply, LinearMap.comp_apply, terminalPruferExt_proj_apply]
    change Submodule.Quotient.mk ((y (Fin.natAdd n i) : ℚ_[p]) -
      (VQ * MQ⁻¹).mulVec (fun j ↦ (y (Fin.castAdd k j) : ℚ_[p])) i) =
      Submodule.Quotient.mk (-((VQ * MQ⁻¹).mulVec (fun j ↦ (y (Fin.castAdd k j) : ℚ_[p])) i))
    rw [sub_eq_add_neg, Submodule.Quotient.mk_add]
    have hy0 : (Submodule.Quotient.mk (y (Fin.natAdd n i) : ℚ_[p]) : QpModZp p) = 0 := by
      rw [Submodule.Quotient.mk_eq_zero, mem_one_submodule_padic_iff]
      exact (y (Fin.natAdd n i)).2
    rw [hy0, zero_add]
  rw [charToExtEquivOfIsAddPGroup_apply, extClass_eq_iff]
  exact ⟨terminalPruferPullbackEquiv (augmentRowsShortExact hM V) ψ (augmentRowsChar hM V) hψ hφ⟩

/-- Rank-$1$ character `g ↦ -v M⁻¹ g mod ℤ_p` attached to `augmentRow M v`. -/
noncomputable def augmentRowChar {p n : ℕ} [Fact p.Prime]
    {M : Matrix (Fin n) (Fin n) ℤ_[p]} (hM : M.det ≠ 0) (v : Fin n → ℤ_[p]) :
    matrixCoker M →ₗ[ℤ_[p]] QpModZp p :=
  (LinearEquiv.funUnique (Fin 1) ℤ_[p] (QpModZp p)).toLinearMap.comp
    (augmentRowsChar hM (Matrix.of fun _ j ↦ v j))

/-- **Lemma**: Under `terminalPruferExt1`, the extension
`augmentRowShortExact hM v` corresponds to the character $g \mapsto -v M^{-1} g \bmod \mathbb{Z}_p$.
-/
theorem augmentRow_extClass_eq {p n : ℕ} [Fact p.Prime]
    {M : Matrix (Fin n) (Fin n) ℤ_[p]} (hM : M.det ≠ 0) (v : Fin n → ℤ_[p]) :
    (augmentRowShortExact hM v).extClass =
      ((terminalPruferExt1 p).pullbackLinear (augmentRowChar hM v)).extClass := by
  let MQ : Matrix (Fin n) (Fin n) ℚ_[p] := M.map (algebraMap ℤ_[p] ℚ_[p])
  let V : Matrix (Fin 1) (Fin n) ℤ_[p] := Matrix.of fun _ j ↦ v j
  let VQ : Matrix (Fin 1) (Fin n) ℚ_[p] := V.map (algebraMap ℤ_[p] ℚ_[p])
  have hMQ : IsUnit MQ.det := by
    refine IsUnit.mk0 _ fun h ↦ hM (PadicInt.coe_inj.mp ?_)
    have : MQ = (algebraMap ℤ_[p] ℚ_[p]).mapMatrix M := rfl
    rw [this, ← RingHom.map_det] at h; simpa using h
  let ψ : matrixCoker (augmentRow M v) →ₗ[ℤ_[p]] ℚ_[p] :=
    Submodule.liftQ _
      { toFun := fun y ↦
          (y (Fin.last n) : ℚ_[p]) -
            (VQ * MQ⁻¹).mulVec (fun j ↦ (y j.castSucc : ℚ_[p])) 0
        map_add' := fun y₁ y₂ ↦ by
          have hadd : (fun j : Fin n ↦ (((y₁ + y₂) j.castSucc : ℤ_[p]) : ℚ_[p])) =
              (fun j ↦ (y₁ j.castSucc : ℚ_[p])) + (fun j ↦ (y₂ j.castSucc : ℚ_[p])) :=
            funext fun j ↦ by simp
          rw [hadd, Matrix.mulVec_add, Pi.add_apply]
          simp only [Pi.add_apply, PadicInt.coe_add]
          ring
        map_smul' := fun c y ↦ by
          have hsm : (fun j : Fin n ↦ (((c • y) j.castSucc : ℤ_[p]) : ℚ_[p])) =
              (c : ℚ_[p]) • fun j ↦ (y j.castSucc : ℚ_[p]) :=
            funext fun j ↦ by simp
          rw [hsm, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          simp only [Pi.smul_apply, smul_eq_mul, PadicInt.coe_mul, RingHom.id_apply]
          change (c : ℚ_[p]) * (y (Fin.last n) : ℚ_[p]) -
            (c : ℚ_[p]) * ((VQ * MQ⁻¹).mulVec (fun j ↦ (y j.castSucc : ℚ_[p])) 0) =
            c • ((y (Fin.last n) : ℚ_[p]) -
              (VQ * MQ⁻¹).mulVec (fun j ↦ (y j.castSucc : ℚ_[p])) 0)
          rw [show c • ((y (Fin.last n) : ℚ_[p]) -
            (VQ * MQ⁻¹).mulVec (fun j ↦ (y j.castSucc : ℚ_[p])) 0) = (c : ℚ_[p]) * _ from
            Algebra.smul_def _ _]
          ring }
      (fun y hy ↦ by
        obtain ⟨x, rfl⟩ := hy
        rw [LinearMap.mem_ker]
        have hcast : (fun j ↦ (((augmentRow M v).mulVecLin x j.castSucc : ℤ_[p]) : ℚ_[p])) =
            MQ.mulVec (fun j ↦ (x j : ℚ_[p])) := funext fun j ↦ by
          change (((augmentRow M v).mulVec x j.castSucc : ℤ_[p]) : ℚ_[p]) = _
          simp [Matrix.mulVec, dotProduct, MQ]
        have hlast : (((augmentRow M v).mulVecLin x (Fin.last n) : ℤ_[p]) : ℚ_[p]) =
            VQ.mulVec (fun j ↦ (x j : ℚ_[p])) 0 := by
          change (((augmentRow M v).mulVec x (Fin.last n) : ℤ_[p]) : ℚ_[p]) = _
          simp [Matrix.mulVec, dotProduct, VQ, V]
        change ((augmentRow M v).mulVecLin x (Fin.last n) : ℚ_[p]) -
          (VQ * MQ⁻¹).mulVec (fun j ↦ ((augmentRow M v).mulVecLin x j.castSucc : ℚ_[p])) 0 = 0
        rw [hlast, hcast, Matrix.mulVec_mulVec, Matrix.mul_assoc,
          Matrix.nonsing_inv_mul MQ hMQ, Matrix.mul_one, sub_self])
  let S := augmentRowShortExact hM v
  have hψ : ψ.comp S.inj = (terminalPruferExt1 p).inj := by
    apply LinearMap.ext; intro z
    rw [LinearMap.comp_apply, terminalPruferExt1_inj_apply]
    change (((Fin.snoc (α := fun _ ↦ ℤ_[p]) (fun _ ↦ 0) z (Fin.last n) : ℤ_[p]) : ℚ_[p]) -
      (VQ * MQ⁻¹).mulVec (fun j ↦
        ((Fin.snoc (α := fun _ ↦ ℤ_[p]) (fun _ ↦ 0) z j.castSucc : ℤ_[p]) : ℚ_[p])) 0) =
      (z : ℚ_[p])
    simp [show (fun _ : Fin n ↦ (0 : ℚ_[p])) = 0 from rfl]
  have hφ : (terminalPruferExt1 p).proj.comp ψ = (augmentRowChar hM v).comp S.proj := by
    apply LinearMap.ext; intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.comp_apply, LinearMap.comp_apply, terminalPruferExt1_proj_apply]
    change Submodule.Quotient.mk ((y (Fin.last n) : ℚ_[p]) -
      (VQ * MQ⁻¹).mulVec (fun j ↦ (y j.castSucc : ℚ_[p])) 0) =
      Submodule.Quotient.mk (-((VQ * MQ⁻¹).mulVec (fun j ↦ (y j.castSucc : ℚ_[p])) 0))
    rw [sub_eq_add_neg, Submodule.Quotient.mk_add]
    have hy0 : (Submodule.Quotient.mk (y (Fin.last n) : ℚ_[p]) : QpModZp p) = 0 := by
      rw [Submodule.Quotient.mk_eq_zero, mem_one_submodule_padic_iff]
      exact (y (Fin.last n)).2
    rw [hy0, zero_add]
  let f : matrixCoker (augmentRow M v) →ₗ[ℤ_[p]]
      ↥((terminalPruferExt1 p).pullbackSubmodule (augmentRowChar hM v)) :=
    { toFun := fun x ↦ ⟨(S.proj x, ψ x),
        ShortExactExt.mem_pullbackSubmodule.mpr (LinearMap.congr_fun hφ x)⟩
      map_add' := fun x y ↦ Subtype.ext (Prod.ext (map_add S.proj x y) (map_add ψ x y))
      map_smul' := fun c x ↦ Subtype.ext (Prod.ext (map_smul S.proj c x) (map_smul ψ c x)) }
  have hinj : Injective f := (injective_iff_map_eq_zero f).mpr fun x hx ↦ by
    obtain ⟨z, rfl⟩ := S.exists_inj_of_proj_eq_zero (congr_arg (fun u ↦ u.1.1) hx)
    have hz0 : (terminalPruferExt1 p).inj z = 0 :=
      (LinearMap.congr_fun hψ z).symm.trans (congr_arg (fun u ↦ u.1.2) hx)
    rw [(terminalPruferExt1 p).inj_injective (hz0.trans (map_zero _).symm), map_zero]
  have hsurj : Surjective f := by
    rintro ⟨⟨g, w⟩, hgw⟩
    have hgw' := ShortExactExt.mem_pullbackSubmodule.mp hgw
    dsimp at hgw'
    obtain ⟨x₀, rfl⟩ := S.proj_surjective g
    have hw0 : (terminalPruferExt1 p).proj (w - ψ x₀) = 0 := by
      have hφx : (terminalPruferExt1 p).proj (ψ x₀) = augmentRowChar hM v (S.proj x₀) :=
        LinearMap.congr_fun hφ x₀
      rw [map_sub, hgw', hφx, sub_self]
    obtain ⟨z, hz⟩ := (terminalPruferExt1 p).exists_inj_of_proj_eq_zero hw0
    refine ⟨x₀ + S.inj z, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change S.proj (x₀ + S.inj z) = S.proj x₀; rw [map_add, S.proj_inj, add_zero]
    · change ψ (x₀ + S.inj z) = w
      rw [map_add, show ψ (S.inj z) = (terminalPruferExt1 p).inj z from LinearMap.congr_fun hψ z,
        hz, add_sub_cancel]
  rw [extClass_eq_iff]
  exact ⟨{
    equiv := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩
    comp_inj := LinearMap.ext fun z ↦ Subtype.ext <| by
      rw [ShortExactExt.coe_pullbackLinear_inj]
      exact Prod.ext (S.proj_inj z) (LinearMap.congr_fun hψ z)
    proj_comp := LinearMap.ext fun _ ↦ ShortExactExt.pullbackLinear_proj_apply _ _ _ }⟩

private lemma surjective_augmentRowsChar {p n k : ℕ} [Fact p.Prime]
    {M : Matrix (Fin n) (Fin n) ℤ_[p]} (hM : M.det ≠ 0) :
    Surjective (fun V : Matrix (Fin k) (Fin n) ℤ_[p] ↦ augmentRowsChar hM V) := by
  let MQ : Matrix (Fin n) (Fin n) ℚ_[p] := M.map (algebraMap ℤ_[p] ℚ_[p])
  have hMQ : IsUnit MQ.det := by
    refine IsUnit.mk0 _ fun h ↦ hM (PadicInt.coe_inj.mp ?_)
    have : MQ = (algebraMap ℤ_[p] ℚ_[p]).mapMatrix M := rfl
    rw [this, ← RingHom.map_det] at h; simpa using h
  have hP : IsAddPGroup p (matrixCoker M) := isAddPGroup_matrixCoker_of_det_ne_zero hM
  intro φ
  choose q hq using fun (i : Fin k) (j : Fin n) ↦
    Submodule.Quotient.mk_surjective _ (φ (Submodule.Quotient.mk (Pi.single j 1)) i)
  have hcol : ∀ (i : Fin k) (l : Fin n),
      (MQ.transpose.mulVec (q i)) l ∈ (1 : Submodule ℤ_[p] ℚ_[p]) := fun i l ↦ by
    have hl0 : (LinearMap.range M.mulVecLin).mkQ (M.mulVec (Pi.single l 1)) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨Pi.single l 1, rfl⟩
    have hsum : M.mulVec (Pi.single l 1) = ∑ j : Fin n, M j l • Pi.single j (1 : ℤ_[p]) := by
      ext j; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hφ0 : φ ((LinearMap.range M.mulVecLin).mkQ (M.mulVec (Pi.single l 1))) i = 0 := by
      rw [hl0, map_zero, Pi.zero_apply]
    rw [hsum, map_sum, map_sum, Finset.sum_apply] at hφ0
    have hsmul : (∑ j : Fin n, φ ((LinearMap.range M.mulVecLin).mkQ (M j l • Pi.single j 1)) i) =
        (1 : Submodule ℤ_[p] ℚ_[p]).mkQ ((MQ.transpose.mulVec (q i)) l) := by
      rw [show (MQ.transpose.mulVec (q i)) l = ∑ j : Fin n, (M j l : ℚ_[p]) * q i j by
        simp [MQ, Matrix.mulVec, dotProduct], map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change φ (M j l • (LinearMap.range M.mulVecLin).mkQ (Pi.single j 1)) i = _
      rw [map_smul, Pi.smul_apply, Submodule.mkQ_apply, ← hq i j]
      change M j l • (1 : Submodule ℤ_[p] ℚ_[p]).mkQ (q i j) = _
      rw [← map_smul, Algebra.smul_def]
      rfl
    rw [hsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hφ0
    exact hφ0
  choose w hw using fun i l ↦ Submodule.mem_one.mp (hcol i l)
  let V : Matrix (Fin k) (Fin n) ℤ_[p] := Matrix.of fun i l ↦ -(w i l)
  refine ⟨V, LinearMap.ext fun z ↦ Submodule.Quotient.induction_on _ z fun y ↦ funext fun i ↦ ?_⟩
  have hVi : (fun l ↦ (V i l : ℚ_[p])) = -(MQ.transpose.mulVec (q i)) := funext fun l ↦ by
    change ((-w i l : ℤ_[p]) : ℚ_[p]) = -(MQ.transpose.mulVec (q i) l)
    have hwl : ((w i l : ℤ_[p]) : ℚ_[p]) = MQ.transpose.mulVec (q i) l := hw i l
    rw [PadicInt.coe_neg, hwl]
  have hrow : (V.map (algebraMap ℤ_[p] ℚ_[p]) * MQ⁻¹).mulVec (fun j ↦ (y j : ℚ_[p])) i =
      -(dotProduct (q i) (fun j ↦ (y j : ℚ_[p]))) := by
    have hmul : (V.map (algebraMap ℤ_[p] ℚ_[p]) * MQ⁻¹) i = -(q i) := by
      calc
        (V.map (algebraMap ℤ_[p] ℚ_[p]) * MQ⁻¹) i =
            (fun l ↦ (V i l : ℚ_[p])) ᵥ* MQ⁻¹ := by
          ext l; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
        _ = (-(MQ.transpose.mulVec (q i))) ᵥ* MQ⁻¹ := by rw [hVi]
        _ = -((q i ᵥ* MQ) ᵥ* MQ⁻¹) := by
          rw [Matrix.neg_vecMul, Matrix.mulVec_transpose]
        _ = -(q i) := by
          rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv MQ hMQ, Matrix.vecMul_one]
    change dotProduct ((V.map (algebraMap ℤ_[p] ℚ_[p]) * MQ⁻¹) i) (fun j ↦ (y j : ℚ_[p])) = _
    rw [hmul, neg_dotProduct]
  have hy_sum : y = ∑ j : Fin n, y j • Pi.single j 1 := by
    ext j; simp [Pi.single_apply]
  change Submodule.Quotient.mk
    (-((V.map (algebraMap ℤ_[p] ℚ_[p]) * MQ⁻¹).mulVec (fun j ↦ (y j : ℚ_[p])) i)) =
    φ ((LinearMap.range M.mulVecLin).mkQ y) i
  rw [hrow, neg_neg]
  conv_rhs => rw [hy_sum, map_sum, map_sum, Finset.sum_apply]
  have hrhs : (∑ j : Fin n, φ ((LinearMap.range M.mulVecLin).mkQ (y j • Pi.single j 1)) i) =
      (1 : Submodule ℤ_[p] ℚ_[p]).mkQ (dotProduct (q i) (fun j ↦ (y j : ℚ_[p]))) := by
    rw [dotProduct, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change φ (y j • (LinearMap.range M.mulVecLin).mkQ (Pi.single j 1)) i = _
    rw [map_smul, Pi.smul_apply, Submodule.mkQ_apply, ← hq i j]
    change y j • (1 : Submodule ℤ_[p] ℚ_[p]).mkQ (q i j) =
      (1 : Submodule ℤ_[p] ℚ_[p]).mkQ (q i j * (y j : ℚ_[p]))
    rw [← map_smul, Algebra.smul_def, mul_comm]
    rfl
  rw [hrhs]
  rfl

lemma exists_pow_smul_eq_zero_matrixCoker {p n : ℕ} [Fact p.Prime]
    {M : Matrix (Fin n) (Fin n) ℤ_[p]} (hM : M.det ≠ 0) :
    ∃ r : ℕ, ∀ g : matrixCoker M, (p ^ r) • g = 0 := by
  classical
  have : Finite (matrixCoker M) := finite_matrixCoker_iff_det_ne_zero.mpr hM
  have hP := isAddPGroup_matrixCoker_of_det_ne_zero hM
  let _ : Fintype (matrixCoker M) := Fintype.ofFinite _
  refine ⟨∑ x : matrixCoker M, (hP x).choose, fun g ↦ ?_⟩
  let m := (hP g).choose
  have hm : (p ^ m) • g = 0 := (hP g).choose_spec
  have hle : m ≤ ∑ x : matrixCoker M, (hP x).choose :=
    Finset.single_le_sum (f := fun x ↦ (hP x).choose) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ g)
  rw [← Nat.sub_add_cancel hle, pow_add, mul_comm, mul_nsmul, hm, smul_zero]

lemma augmentRowsChar_add {p n k : ℕ} [Fact p.Prime]
    {M : Matrix (Fin n) (Fin n) ℤ_[p]} (hM : M.det ≠ 0) (V₁ V₂ : Matrix (Fin k) (Fin n) ℤ_[p]) :
    augmentRowsChar hM (V₁ + V₂) = augmentRowsChar hM V₁ + augmentRowsChar hM V₂ := by
  apply LinearMap.ext; intro q
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  ext i
  change (Submodule.Quotient.mk
    (-(((V₁ + V₂).map (algebraMap ℤ_[p] ℚ_[p]) *
      (M.map (algebraMap ℤ_[p] ℚ_[p]))⁻¹).mulVec (fun j ↦ (y j : ℚ_[p])) i)) : QpModZp p) =
    Submodule.Quotient.mk (-((V₁.map (algebraMap ℤ_[p] ℚ_[p]) *
      (M.map (algebraMap ℤ_[p] ℚ_[p]))⁻¹).mulVec (fun j ↦ (y j : ℚ_[p])) i)) +
    Submodule.Quotient.mk (-((V₂.map (algebraMap ℤ_[p] ℚ_[p]) *
      (M.map (algebraMap ℤ_[p] ℚ_[p]))⁻¹).mulVec (fun j ↦ (y j : ℚ_[p])) i))
  have hmap : (V₁ + V₂).map (algebraMap ℤ_[p] ℚ_[p]) =
      V₁.map (algebraMap ℤ_[p] ℚ_[p]) + V₂.map (algebraMap ℤ_[p] ℚ_[p]) := by
    ext a b; simp
  rw [hmap, Matrix.add_mul, Matrix.add_mulVec, Pi.add_apply, neg_add, Submodule.Quotient.mk_add]

lemma augmentRowsChar_smul {p n k : ℕ} [Fact p.Prime]
    {M : Matrix (Fin n) (Fin n) ℤ_[p]} (hM : M.det ≠ 0)
    (c : ℤ_[p]) (V : Matrix (Fin k) (Fin n) ℤ_[p]) :
    augmentRowsChar hM (c • V) = c • augmentRowsChar hM V := by
  apply LinearMap.ext; intro q
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  ext i
  change (Submodule.Quotient.mk
    (-(((c • V).map (algebraMap ℤ_[p] ℚ_[p]) *
      (M.map (algebraMap ℤ_[p] ℚ_[p]))⁻¹).mulVec (fun j ↦ (y j : ℚ_[p])) i)) : QpModZp p) =
    c • Submodule.Quotient.mk (-((V.map (algebraMap ℤ_[p] ℚ_[p]) *
      (M.map (algebraMap ℤ_[p] ℚ_[p]))⁻¹).mulVec (fun j ↦ (y j : ℚ_[p])) i))
  have hmap : (c • V).map (algebraMap ℤ_[p] ℚ_[p]) =
      (c : ℚ_[p]) • V.map (algebraMap ℤ_[p] ℚ_[p]) := by
    ext a b; simp
  rw [hmap, Matrix.smul_mul, Matrix.smul_mulVec, Pi.smul_apply, ← smul_neg, smul_eq_mul,
    ← show c • (-((V.map (algebraMap ℤ_[p] ℚ_[p]) *
      (M.map (algebraMap ℤ_[p] ℚ_[p]))⁻¹).mulVec (fun j ↦ (y j : ℚ_[p])) i)) =
      (c : ℚ_[p]) * _ from Algebra.smul_def _ _, Submodule.Quotient.mk_smul]

lemma augmentRowsChar_pow_smul_eq_zero {p n k : ℕ} [Fact p.Prime]
    {M : Matrix (Fin n) (Fin n) ℤ_[p]} (hM : M.det ≠ 0) {r : ℕ}
    (hr : ∀ g : matrixCoker M, (p ^ r) • g = 0) (W : Matrix (Fin k) (Fin n) ℤ_[p]) :
    augmentRowsChar hM (((p : ℤ_[p]) ^ r) • W) = 0 := by
  apply LinearMap.ext; intro q
  ext i
  rw [augmentRowsChar_smul, LinearMap.smul_apply, Pi.smul_apply, ← Pi.smul_apply, ← map_smul,
    ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hr q, map_zero, Pi.zero_apply, LinearMap.zero_apply,
    Pi.zero_apply]

/-- **Theorem (`\label{thm:randomextclass}`, rank-$k$)**: For nonsingular $M \in M_n(\mathbb{Z}_p)$,
under Haar measure on $M_{k, n}(\mathbb{Z}_p)$, the extension class of `augmentRowsShortExact hM V`
is uniformly distributed on $\mathrm{Ext}^1_{\mathbb{Z}_p}(\mathrm{coker}(M), \mathbb{Z}_p^k)$. -/
theorem haarProb_augmentRows_extClass_eq {p n k : ℕ} [Fact p.Prime]
    {M : Matrix (Fin n) (Fin n) ℤ_[p]} (hM : M.det ≠ 0)
    (c : ExtClass ℤ_[p] (Fin k → ℤ_[p]) (matrixCoker M)) :
    (haarProb (Matrix (Fin k) (Fin n) ℤ_[p])).real
        {V | (augmentRowsShortExact hM V).extClass = c} =
      (Nat.card (ExtClass ℤ_[p] (Fin k → ℤ_[p]) (matrixCoker M)) : ℝ)⁻¹ := by
  have hP := isAddPGroup_matrixCoker_of_det_ne_zero hM
  have : Finite (matrixCoker M) := finite_matrixCoker_iff_det_ne_zero.mpr hM
  let G := classOf0 p (matrixCoker M) hP
  obtain ⟨eG⟩ := nonempty_addEquiv_group0_classOf0 p (matrixCoker M) hP
  let eLin : (matrixCoker M →ₗ[ℤ_[p]] (Fin k → QpModZp p)) ≃+
      (Fin k → (matrixCoker M →+ QpModZp p)) :=
    (padicLinearEquivAddMonoidHom hP).trans
      { toFun := fun f i ↦ (Pi.evalAddMonoidHom (fun _ : Fin k ↦ QpModZp p) i).comp f
        invFun := fun g ↦ AddMonoidHom.pi g
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
  let eCoord : (matrixCoker M →+ QpModZp p) ≃+ Group0 G :=
    { toFun := fun χ ↦ (group0SelfPairing G).symm (χ.comp eG.toAddMonoidHom)
      invFun := fun y ↦ (group0SelfPairing G y).comp eG.symm.toAddMonoidHom
      left_inv := fun χ ↦ AddMonoidHom.ext fun z ↦ by
        simp [AddEquiv.apply_symm_apply]
      right_inv := fun y ↦ (group0SelfPairing G).injective (AddMonoidHom.ext fun g ↦ by
        simp)
      map_add' := fun χ₁ χ₂ ↦ by rw [AddMonoidHom.add_comp, map_add] }
  let Ψ : (matrixCoker M →ₗ[ℤ_[p]] (Fin k → QpModZp p)) ≃+ (Fin k → Group0 G) :=
    eLin.trans (AddEquiv.piCongrRight fun _ ↦ eCoord)
  let F : Matrix (Fin k) (Fin n) ℤ_[p] →+ (Fin k → Group0 G) :=
    Ψ.toAddMonoidHom.comp
      { toFun := augmentRowsChar hM
        map_zero' := by
          have h0 : (0 : Matrix (Fin k) (Fin n) ℤ_[p]) = (0 : ℤ_[p]) • 0 := by simp
          rw [h0, augmentRowsChar_smul, zero_smul]
        map_add' := augmentRowsChar_add hM }
  have hF_surj : Surjective F := Ψ.surjective.comp (surjective_augmentRowsChar hM)
  obtain ⟨r, hr⟩ := exists_pow_smul_eq_zero_matrixCoker hM
  have hF_cont : Continuous F := by
    rw [continuous_discrete_rng]
    intro y
    rw [isOpen_iff_mem_nhds]
    intro V₀ hV₀
    let U : Set (Matrix (Fin k) (Fin n) ℤ_[p]) :=
      ⋂ (i : Fin k) (j : Fin n),
        {V | PadicInt.toZModPow r (V i j) = PadicInt.toZModPow r (V₀ i j)}
    have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      (isOpen_discrete ({PadicInt.toZModPow r (V₀ i j)} : Set (ZMod (p ^ r)))).preimage
        ((PadicInt.continuous_toZModPow r).comp (continuous_apply_apply i j))
    have hV₀_mem : V₀ ∈ U := Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mpr fun j ↦ rfl
    refine Filter.mem_of_superset (hU_open.mem_nhds hV₀_mem) fun V hV ↦ ?_
    have hsub : ∀ i j, (p : ℤ_[p]) ^ r ∣ (V - V₀) i j := fun i j ↦ by
      have hij : PadicInt.toZModPow r (V i j) = PadicInt.toZModPow r (V₀ i j) :=
        Set.mem_iInter.mp (Set.mem_iInter.mp hV i) j
      have h0 : PadicInt.toZModPow r ((V - V₀) i j) = 0 := by
        change PadicInt.toZModPow r (V i j - V₀ i j) = 0
        rw [map_sub, hij, sub_self]
      exact (PadicInt.toZModPow_eq_zero_iff_dvd r _).mp h0
    choose W hW using fun i j ↦ hsub i j
    have hVW : V - V₀ = ((p : ℤ_[p]) ^ r) • Matrix.of W := by
      ext i j; simp [hW i j]
    have hF_eq : F V = F V₀ := by
      have hF0 : F (((p : ℤ_[p]) ^ r) • Matrix.of W) = 0 :=
        (congr_arg Ψ (augmentRowsChar_pow_smul_eq_zero hM hr _)).trans (map_zero Ψ)
      rw [← sub_add_cancel V V₀, map_add, hVW, hF0, zero_add]
    change F V = y
    exact hF_eq.trans hV₀
  have hmap := haarProb_map_of_surjective F hF_cont hF_surj
  let φ := (charToExtEquivOfIsAddPGroup k hP).symm c
  have hset : {V : Matrix (Fin k) (Fin n) ℤ_[p] | (augmentRowsShortExact hM V).extClass = c} =
      F ⁻¹' {Ψ φ} := by
    ext V
    rw [Set.mem_ofPred_eq, mem_preimage, mem_singleton_iff, augmentRows_extClass_eq hM V]
    change charToExtEquivOfIsAddPGroup k hP (augmentRowsChar hM V) = c ↔
      Ψ (augmentRowsChar hM V) = Ψ φ
    rw [Ψ.injective.eq_iff, Equiv.eq_symm_apply]
  have hcard : Nat.card (ExtClass ℤ_[p] (Fin k → ℤ_[p]) (matrixCoker M)) =
      Nat.card (Fin k → Group0 G) := by
    rw [← Nat.card_congr (charToExtEquivOfIsAddPGroup k hP), Nat.card_congr Ψ.toEquiv]
  rw [hset, Measure.real_def, ← Measure.map_apply hF_cont.measurable (measurableSet_singleton _),
    hmap, ← Measure.real_def, haarProb_real_singleton_of_finite, hcard]

/-- **Theorem**: For nonsingular $M \in M_n(\mathbb{Z}_p)$, under
Haar measure on $\mathbb{Z}_p^n$, the extension class of `augmentRowShortExact hM v` is
uniformly distributed on $\mathrm{Ext}^1_{\mathbb{Z}_p}(\mathrm{coker}(M), \mathbb{Z}_p)$. -/
theorem haarProb_augmentRow_extClass_eq {p n : ℕ} [Fact p.Prime]
    {M : Matrix (Fin n) (Fin n) ℤ_[p]} (hM : M.det ≠ 0)
    (c : ExtClass ℤ_[p] ℤ_[p] (matrixCoker M)) :
    (haarProb (Fin n → ℤ_[p])).real {v | (augmentRowShortExact hM v).extClass = c} =
      (Nat.card (ExtClass ℤ_[p] ℤ_[p] (matrixCoker M)) : ℝ)⁻¹ := by
  have hP := isAddPGroup_matrixCoker_of_det_ne_zero hM
  have : Finite (matrixCoker M) := finite_matrixCoker_iff_det_ne_zero.mpr hM
  let G := classOf0 p (matrixCoker M) hP
  obtain ⟨eG⟩ := nonempty_addEquiv_group0_classOf0 p (matrixCoker M) hP
  let eLin : (matrixCoker M →ₗ[ℤ_[p]] QpModZp p) ≃+ Group0 G :=
    (padicLinearEquivAddMonoidHom hP).trans
      { toFun := fun χ ↦ (group0SelfPairing G).symm (χ.comp eG.toAddMonoidHom)
        invFun := fun y ↦ (group0SelfPairing G y).comp eG.symm.toAddMonoidHom
        left_inv := fun χ ↦ AddMonoidHom.ext fun z ↦ by simp
        right_inv := fun y ↦ (group0SelfPairing G).injective (AddMonoidHom.ext fun g ↦ by simp)
        map_add' := fun χ₁ χ₂ ↦ by rw [AddMonoidHom.add_comp, map_add] }
  let eRow : (Fin n → ℤ_[p]) ≃+ Matrix (Fin 1) (Fin n) ℤ_[p] :=
    { toFun := fun v ↦ Matrix.of fun _ j ↦ v j
      invFun := fun V j ↦ V 0 j
      left_inv := fun _ ↦ rfl
      right_inv := fun V ↦ by ext i j; fin_cases i; rfl
      map_add' := fun _ _ ↦ rfl }
  let F : (Fin n → ℤ_[p]) →+ Group0 G :=
    eLin.toAddMonoidHom.comp
      { toFun := augmentRowChar hM
        map_zero' := by
          apply LinearMap.ext; intro q
          change ((augmentRowsChar hM (0 : Matrix (Fin 1) (Fin n) ℤ_[p])) q 0) = 0
          have h0 : (0 : Matrix (Fin 1) (Fin n) ℤ_[p]) = (0 : ℤ_[p]) • 0 := by simp
          rw [h0, augmentRowsChar_smul, zero_smul]; rfl
        map_add' := fun v₁ v₂ ↦ by
          apply LinearMap.ext; intro q
          change (augmentRowsChar hM (eRow (v₁ + v₂)) q 0) =
            (augmentRowsChar hM (eRow v₁) q 0) + (augmentRowsChar hM (eRow v₂) q 0)
          rw [map_add eRow, augmentRowsChar_add]; rfl }
  have hF_surj : Surjective F := by
    intro y
    obtain ⟨V, hV⟩ := surjective_augmentRowsChar hM
      ((LinearEquiv.funUnique (Fin 1) ℤ_[p] (QpModZp p)).symm.toLinearMap.comp (eLin.symm y))
    refine ⟨eRow.symm V, ?_⟩
    change eLin (augmentRowChar hM (eRow.symm V)) = y
    rw [← eLin.apply_symm_apply y]
    congr 1
    apply LinearMap.ext; intro q
    have hV' : eRow (eRow.symm V) = V := eRow.apply_symm_apply V
    dsimp only at hV
    change augmentRowsChar hM (eRow (eRow.symm V)) q 0 = eLin.symm y q
    rw [hV', hV]
    rfl
  obtain ⟨r, hr⟩ := exists_pow_smul_eq_zero_matrixCoker hM
  have hF_cont : Continuous F := by
    rw [continuous_discrete_rng]
    intro y
    rw [isOpen_iff_mem_nhds]
    intro v₀ hv₀
    let U : Set (Fin n → ℤ_[p]) :=
      ⋂ (j : Fin n), {v | PadicInt.toZModPow r (v j) = PadicInt.toZModPow r (v₀ j)}
    have hU_open : IsOpen U := isOpen_iInter_of_finite fun j ↦
      (isOpen_discrete ({PadicInt.toZModPow r (v₀ j)} : Set (ZMod (p ^ r)))).preimage
        ((PadicInt.continuous_toZModPow r).comp (continuous_apply j))
    refine Filter.mem_of_superset (hU_open.mem_nhds (Set.mem_iInter.mpr fun _ ↦ rfl)) fun v hv ↦ ?_
    have hsub : ∀ j, (p : ℤ_[p]) ^ r ∣ (v - v₀) j := fun j ↦
      (PadicInt.toZModPow_eq_zero_iff_dvd r _).mp (by
        have hj := Set.mem_iInter.mp hv j
        change PadicInt.toZModPow r (v j - v₀ j) = 0
        rw [map_sub, hj, sub_self])
    choose w hw using hsub
    have hvw : v - v₀ = ((p : ℤ_[p]) ^ r) • w := funext fun j ↦ hw j
    have hF_eq : F v = F v₀ := by
      rw [← sub_add_cancel v v₀, map_add, hvw]
      have h0 : augmentRowChar hM (((p : ℤ_[p]) ^ r) • w) = 0 := by
        apply LinearMap.ext; intro q
        change augmentRowsChar hM (((p : ℤ_[p]) ^ r) • eRow w) q 0 = 0
        rw [augmentRowsChar_pow_smul_eq_zero hM hr]; rfl
      have hF0 : F (((p : ℤ_[p]) ^ r) • w) = 0 := by
        change eLin (augmentRowChar hM (((p : ℤ_[p]) ^ r) • w)) = 0
        rw [h0, map_zero]
      rw [hF0, zero_add]
    change F v = y
    exact hF_eq.trans hv₀
  have hmap := haarProb_map_of_surjective F hF_cont hF_surj
  let eGLin : matrixCoker M ≃ₗ[ℤ_[p]] Group0 G :=
    (padicLinearEquivEquivAddEquiv hP).symm eG.symm
  let cG : ExtClass ℤ_[p] ℤ_[p] (Group0 G) := ExtClass.pullback eGLin.symm.toLinearMap c
  let φG : Group0 G →ₗ[ℤ_[p]] QpModZp p := (charToExtEquiv1 p G).symm cG
  let φ : matrixCoker M →ₗ[ℤ_[p]] QpModZp p := φG.comp eGLin.toLinearMap
  have heqv : ∀ v : Fin n → ℤ_[p],
      (augmentRowShortExact hM v).extClass = c ↔ augmentRowChar hM v = φ := fun v ↦ by
    rw [augmentRow_extClass_eq hM v]
    have hpull_eq :
        ((terminalPruferExt1 p).pullbackLinear (augmentRowChar hM v)).extClass = c ↔
          ExtClass.pullback eGLin.symm.toLinearMap
            ((terminalPruferExt1 p).pullbackLinear (augmentRowChar hM v)).extClass = cG := by
      refine ⟨fun h ↦ h ▸ rfl, fun h ↦ ?_⟩
      have h' := congr_arg (ExtClass.pullback eGLin.toLinearMap) h
      dsimp only [cG] at h'
      rw [← ExtClass.pullback_comp, ← ExtClass.pullback_comp] at h'
      have hid : eGLin.symm.toLinearMap.comp eGLin.toLinearMap = LinearMap.id := by
        ext x; simp
      rwa [hid, ExtClass.pullback_id, ExtClass.pullback_id] at h'
    rw [hpull_eq, ExtClass.pullback_extClass]
    have hpull_pull :
        (((terminalPruferExt1 p).pullbackLinear (augmentRowChar hM v)).pullbackLinear
          eGLin.symm.toLinearMap).extClass =
        ((terminalPruferExt1 p).pullbackLinear
          ((augmentRowChar hM v).comp eGLin.symm.toLinearMap)).extClass := by
      rw [← ExtClass.pullback_extClass, ← ExtClass.pullback_extClass, ← ExtClass.pullback_comp,
        ExtClass.pullback_extClass]
    rw [hpull_pull, ← charToExtEquiv1_apply p G,
      show cG = charToExtEquiv1 p G φG from ((charToExtEquiv1 p G).apply_symm_apply cG).symm,
      (charToExtEquiv1 p G).injective.eq_iff]
    refine ⟨fun h ↦ LinearMap.ext fun x ↦ ?_, fun h ↦ LinearMap.ext fun g ↦ ?_⟩
    · have := LinearMap.congr_fun h (eGLin x)
      simpa [φ] using this
    · have := LinearMap.congr_fun h (eGLin.symm g)
      simpa [φ] using this
  have hset : {v : Fin n → ℤ_[p] | (augmentRowShortExact hM v).extClass = c} = F ⁻¹' {eLin φ} := by
    ext v
    rw [Set.mem_ofPred_eq, mem_preimage, mem_singleton_iff, heqv v]
    change augmentRowChar hM v = φ ↔ eLin (augmentRowChar hM v) = eLin φ
    exact eLin.injective.eq_iff.symm
  have heExt : ExtClass ℤ_[p] ℤ_[p] (matrixCoker M) ≃ ExtClass ℤ_[p] ℤ_[p] (Group0 G) :=
    { toFun := ExtClass.pullback eGLin.symm.toLinearMap
      invFun := ExtClass.pullback eGLin.toLinearMap
      left_inv := fun x ↦ by
        rw [← ExtClass.pullback_comp]
        have hid : eGLin.symm.toLinearMap.comp eGLin.toLinearMap = LinearMap.id := by ext z; simp
        simp [hid]
      right_inv := fun y ↦ by
        rw [← ExtClass.pullback_comp]
        have hid : eGLin.toLinearMap.comp eGLin.symm.toLinearMap = LinearMap.id := by ext z; simp
        simp [hid] }
  have hcard : Nat.card (ExtClass ℤ_[p] ℤ_[p] (matrixCoker M)) = Nat.card (Group0 G) := by
    rw [Nat.card_congr heExt, ← Nat.card_congr (charToExtEquiv1 p G),
      natCard_padicLinearMap_qpModZp (Group0 G) (isAddPGroup_group0 G)]
  rw [hset, Measure.real_def, ← Measure.map_apply hF_cont.measurable (measurableSet_singleton _),
    hmap, ← Measure.real_def, haarProb_real_singleton_of_finite, hcard]

end ExtClassRowAugmented

end Papers.arxiv_2408_06492
