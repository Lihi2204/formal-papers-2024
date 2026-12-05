module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander A. Sherstov, Andrey A.
   Storozhenko, "The Communication Complexity of Approximating Matrix Rank", arXiv:2410.20094,
   https://arxiv.org/abs/2410.20094. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2410_20094.LinearAlgebra
public import Papers.arxiv_2410_20094.MatrixNorms
public import Papers.arxiv_2410_20094.SubspaceCounting

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Subspace Matrices and Their Spectrum

Formalization of Sections 5.3 and 5.4 of Alexander A. Sherstov and Andrey A. Storozhenko,
*The Communication Complexity of Approximating Matrix Rank* (`arXiv:2410.20094`), under standard
Lean axioms.

## Main definitions

* `Papers.arxiv_2410_20094.subspaceMat` (`def:Jr`): indicator matrix `J_r^{F, n, m, ℓ}` of pairs
  of subspaces `(S, T)` of dimensions `m, ℓ` in `F^n` with `dim(S ∩ T) = r`.
* `Papers.arxiv_2410_20094.subspaceLinMat` (`def:J-phi`): subspace matrix
  `J_φ^{F, n, m, ℓ} = ∑_{r=0}^{min(m, ℓ)} φ(r) J_r^{F, n, m, ℓ}`.
* `Papers.arxiv_2410_20094.subspaceLambda`, `subspaceLambdaPhi` (`def:Lambda`): the spectral
  eigenvalue/singular-value functions `Λ_r^{n, m, ℓ}(k)` and `Λ_φ^{n, m, ℓ}(k)`.
* `Papers.arxiv_2410_20094.eigenspaceS`: the orthogonal eigenspaces `S_0, ..., S_m` of symmetric
  subspace matrices `J_φ^{n, m, m}` for `m ≤ n/2`.

## Main results

* `lem:J-rank` (`exists_leftInv_subspaceMat`, `rank_subspaceMat_self`):
  `rk J_k^{n, m, k} = \binom{n}{k}_q`.
* `lem:increase-overlap` (`subspaceMat_mulVec_succ_of_mem_ker`) and `cor:increase-overlap`
  (`subspaceMat_mulVec_eq_top_of_mem_ker`).
* `lem:J-orthog-complement` (`subspaceLinMat_orthComp_eq`, `subspaceLinMat_orthComp_perm`).
* `lem:lambdas-distinct` (`subspaceLambda_zero_strictAnti`).
* `prop:J-normalization` (`subspaceMat_mulVec_ones`, `l1Norm_subspaceMat`,
  `subspaceLinMat_mulVec_ones`, `l1Norm_subspaceLinMat`).
* `lem:eigenvectors` (`subspaceMat_mul_mulVec_of_mem_ker`, `subspaceLinMat_mul_mulVec_of_mem_ker`).
* `thm:J-eigenvalues-sparse` (`exists_orthonormalBasis_subspaceLinMat_symm`,
  `exists_orthonormalBasis_subspaceLinMat_symm_large`).
* `thm:J-singular-values` (`subspaceLinMat_mul_transpose_eigenbasis`,
  `subspaceLinMat_singularValues_eq`, `specNorm_subspaceLinMat_le`,
  `subspaceLinMat_singularValues_eq_large`).
-/

public section

namespace Papers.arxiv_2410_20094

open Finset Module Matrix

/-! ### Section 5.3: Subspace matrices -/

section SubspaceMatrices

variable (F : Type*) [Field F]

/-- `SubspaceOfDim F n m` is finite whenever `F` is a finite field. -/
theorem finite_subspaceOfDim [Finite F] (n m : ℕ) : Finite (SubspaceOfDim F n m) := by
  have : Finite (Submodule F (Fin n → F)) :=
    Finite.of_injective (fun W : Submodule F (Fin n → F) ↦ (W : Set (Fin n → F)))
      (fun _ _ h ↦ SetLike.coe_injective h)
  exact Subtype.finite

/-- Explicit `Fintype` witness on `SubspaceOfDim F n m` (not registered as a global instance to
preserve typeclass hygiene). -/
@[instance_reducible]
noncomputable def subspaceFintype [Finite F] (n m : ℕ) : Fintype (SubspaceOfDim F n m) :=
  @Fintype.ofFinite _ (finite_subspaceOfDim F n m)

/-- Cardinality of `SubspaceOfDim F n m` under any `Fintype` instance equals `\binom{n}{m}_q`. -/
theorem fintype_card_subspaceOfDim [Fintype F] {n m : ℕ} [Fintype (SubspaceOfDim F n m)] :
    (Fintype.card (SubspaceOfDim F n m) : ℝ) = qBinom (Fintype.card F) n m := by
  rw [← Nat.card_eq_fintype_card, card_subspaceOfDim]

/-- **Subspace indicator matrix** `J_r^{F, n, m, ℓ}` (`def:Jr`, `ff-rank.tex:4286`):
indexed by `SubspaceOfDim F n m` and `SubspaceOfDim F n ℓ`, with `(S, T)` entry `1` if
`dim(S ∩ T) = r` and `0` otherwise. -/
noncomputable def subspaceMat (n m ℓ r : ℕ) :
    Matrix (SubspaceOfDim F n m) (SubspaceOfDim F n ℓ) ℝ :=
  Matrix.of fun S T ↦ if finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F)) = r then 1 else 0

/-- Entry formula for `subspaceMat`. -/
theorem subspaceMat_apply (n m ℓ r : ℕ) (S : SubspaceOfDim F n m) (T : SubspaceOfDim F n ℓ) :
    subspaceMat F n m ℓ r S T =
      if finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F)) = r then 1 else 0 := by
  unfold subspaceMat; rfl

/-- Transposing `J_r^{F, n, m, ℓ}` swaps `m` and `ℓ`. -/
theorem subspaceMat_transpose (n m ℓ r : ℕ) :
    (subspaceMat F n m ℓ r)ᵀ = subspaceMat F n ℓ m r := by
  ext T S; simp only [Matrix.transpose_apply, subspaceMat_apply]; rw [inf_comm]

/-- **Subspace matrix** `J_φ^{F, n, m, ℓ} = ∑_{r=0}^{min(m, ℓ)} φ(r) J_r^{F, n, m, ℓ}`
(`def:J-phi`, `eq:J-phi-def`, `ff-rank.tex:4308`). -/
@[expose] noncomputable def subspaceLinMat (n m ℓ : ℕ) (φ : ℤ → ℝ) :
    Matrix (SubspaceOfDim F n m) (SubspaceOfDim F n ℓ) ℝ :=
  ∑ r ∈ Finset.range (min m ℓ + 1), φ r • subspaceMat F n m ℓ r

/-- Entry formula for `subspaceLinMat`: `(J_φ^{F, n, m, ℓ})_{S, T} = φ(dim(S ∩ T))`. -/
theorem subspaceLinMat_apply (n m ℓ : ℕ) (φ : ℤ → ℝ)
    (S : SubspaceOfDim F n m) (T : SubspaceOfDim F n ℓ) :
    subspaceLinMat F n m ℓ φ S T =
      φ (finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F))) := by
  set d := finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F))
  have hd_le : d ≤ min m ℓ := by
    have h1 : d ≤ m := (Submodule.finrank_mono inf_le_left).trans_eq S.2
    have h2 : d ≤ ℓ := (Submodule.finrank_mono inf_le_right).trans_eq T.2
    omega
  simp only [subspaceLinMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, subspaceMat_apply]
  rw [Finset.sum_eq_single d]
  · simp [d]
  · intro r _ hrd; simp [d, Ne.symm hrd]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- Transposing `J_φ^{F, n, m, ℓ}` swaps `m` and `ℓ`. -/
theorem subspaceLinMat_transpose (n m ℓ : ℕ) (φ : ℤ → ℝ) :
    (subspaceLinMat F n m ℓ φ)ᵀ = subspaceLinMat F n ℓ m φ := by
  ext T S; simp only [Matrix.transpose_apply, subspaceLinMat_apply]; rw [inf_comm]

/-- A real upper-triangular matrix with nonzero diagonal entries is surjective on
`Fin (k + 1) → ℝ`. -/
private theorem exists_upperTriangular_mulVec {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (hup : ∀ r i : Fin (k + 1), i < r → M r i = 0)
    (hdiag : ∀ r : Fin (k + 1), M r r ≠ 0) (b : Fin (k + 1) → ℝ) :
    ∃ z : Fin (k + 1) → ℝ, M *ᵥ z = b := by
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv; rw [LinearMap.mem_ker] at hv
    have hback : ∀ d : ℕ, ∀ i : Fin (k + 1), k - i.1 ≤ d → v i = 0 := by
      intro d; induction d with
      | zero =>
        intro i hi
        have hrow := congrFun hv i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
        rw [Finset.sum_eq_single i] at hrow
        · exact (mul_eq_zero.mp hrow).resolve_left (hdiag i)
        · intro j _ hji
          rw [hup i j (lt_of_le_of_ne (by change j.1 ≤ i.1; omega) hji), zero_mul]
        · intro h; exact absurd (Finset.mem_univ i) h
      | succ d ih =>
        intro i hi
        have hrow := congrFun hv i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
        rw [Finset.sum_eq_single i] at hrow
        · exact (mul_eq_zero.mp hrow).resolve_left (hdiag i)
        · intro j _ hji
          rcases lt_or_gt_of_ne hji with hlt | hgt
          · rw [hup i j hlt, zero_mul]
          · rw [ih j (by change i.1 < j.1 at hgt; omega), mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
    ext i; exact hback k i (by omega)
  exact LinearMap.injective_iff_surjective.mp hinj b

/-- Helper: for `B : SubspaceOfDim F n k` and `X : SubspaceOfDim F n m`,
`dim(X ∩ B) = k ↔ B ≤ X`. -/
private theorem finrank_inf_eq_iff_le {n m k : ℕ}
    (X : SubspaceOfDim F n m) (B : SubspaceOfDim F n k) :
    finrank F (X.1 ⊓ B.1 : Submodule F (Fin n → F)) = k ↔ B.1 ≤ X.1 := by
  constructor
  · intro hdim
    have hinf : X.1 ⊓ B.1 = B.1 := Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [hdim, B.2])
    exact inf_eq_right.mp hinf
  · intro hle
    rw [inf_eq_right.mpr hle, B.2]

/-- **Left inverse for `J_k^{n, m, k}`** (`lem:J-rank`, `ff-rank.tex:4357`):
for `k ≤ m` and `m + k ≤ n`, `J_k^{n, m, k}` admits a left inverse matrix `Z`, so its columns are
linearly independent. -/
theorem exists_leftInv_subspaceMat [Finite F] {n m k : ℕ}
    [Fintype (SubspaceOfDim F n m)] [DecidableEq (SubspaceOfDim F n k)]
    (hkm : k ≤ m) (hmk : m + k ≤ n) :
    ∃ Z : Matrix (SubspaceOfDim F n k) (SubspaceOfDim F n m) ℝ,
      Z * subspaceMat F n m k k = 1 := by
  classical
  let := Fintype.ofFinite F
  set q : ℝ := (Fintype.card F : ℝ)
  have hq : 1 < q := by dsimp only [q]; exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : 0 < q := by linarith
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun r i ↦
      q ^ ((k - i.1) * (m + r.1 - i.1 - k)) *
        qBinom q ((n : ℤ) - 2 * k + r.1) ((m : ℤ) - i.1 - k + r.1) *
        qBinom q ((k : ℤ) - r.1) ((i.1 : ℤ) - r.1)
  have hup : ∀ r i : Fin (k + 1), i < r → M r i = 0 := fun r i hir ↦ by
    dsimp only [M, Matrix.of_apply]
    have hneg : (i.1 : ℤ) - r.1 < 0 := by change i.1 < r.1 at hir; omega
    rw [qBinom_of_neg_right q _ hneg, mul_zero]
  have hdiag : ∀ r : Fin (k + 1), M r r ≠ 0 := fun r ↦ by
    dsimp only [M, Matrix.of_apply]
    have h1 : 0 < q ^ ((k - r.1) * (m + r.1 - r.1 - k)) := pow_pos hq0 _
    have h2 : 0 < qBinom q ((n : ℤ) - 2 * k + r.1) ((m : ℤ) - r.1 - k + r.1) :=
      qBinom_pos hq (by omega) (by omega)
    have h3 : 0 < qBinom q ((k : ℤ) - r.1) ((r.1 : ℤ) - r.1) := by
      rw [sub_self, qBinom_zero_right q (by omega)]
      exact zero_lt_one
    exact (mul_pos (mul_pos h1 h2) h3).ne'
  obtain ⟨z, hz⟩ := exists_upperTriangular_mulVec M hup hdiag (Pi.single (Fin.last k) 1)
  let Z : Matrix (SubspaceOfDim F n k) (SubspaceOfDim F n m) ℝ :=
    Matrix.of fun A X ↦
      z ⟨finrank F (A.1 ⊓ X.1 : Submodule F (Fin n → F)), by
        have hle : finrank F (A.1 ⊓ X.1 : Submodule F (Fin n → F)) ≤ k :=
          (Submodule.finrank_mono inf_le_left).trans_eq A.2
        omega⟩
  refine ⟨Z, ?_⟩
  ext A B
  rw [Matrix.mul_apply, Matrix.one_apply]
  set r := finrank F (A.1 ⊓ B.1 : Submodule F (Fin n → F)) with hr_def
  have hrk : r ≤ k := (Submodule.finrank_mono inf_le_left).trans_eq A.2
  have hmaps : ∀ X ∈ (Finset.univ : Finset (SubspaceOfDim F n m)),
      (⟨finrank F (A.1 ⊓ X.1 : Submodule F (Fin n → F)), by
        have hle : finrank F (A.1 ⊓ X.1 : Submodule F (Fin n → F)) ≤ k :=
          (Submodule.finrank_mono inf_le_left).trans_eq A.2
        omega⟩ : Fin (k + 1)) ∈ Finset.univ := fun _ _ ↦ Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber (i : Fin (k + 1)) :
      ∑ X ∈ Finset.univ.filter (fun X : SubspaceOfDim F n m ↦
          (⟨finrank F (A.1 ⊓ X.1 : Submodule F (Fin n → F)), by
            have hle : finrank F (A.1 ⊓ X.1 : Submodule F (Fin n → F)) ≤ k :=
              (Submodule.finrank_mono inf_le_left).trans_eq A.2
            omega⟩ : Fin (k + 1)) = i),
        Z A X * subspaceMat F n m k k X B =
      M ⟨r, by omega⟩ i * z i := by
    have hterm (X : SubspaceOfDim F n m)
        (hX : X ∈ Finset.univ.filter (fun X : SubspaceOfDim F n m ↦
          (⟨finrank F (A.1 ⊓ X.1 : Submodule F (Fin n → F)), by
            have hle : finrank F (A.1 ⊓ X.1 : Submodule F (Fin n → F)) ≤ k :=
              (Submodule.finrank_mono inf_le_left).trans_eq A.2
            omega⟩ : Fin (k + 1)) = i)) :
        Z A X * subspaceMat F n m k k X B =
          if B.1 ≤ X.1 then z i else 0 := by
      have hi : (⟨finrank F (A.1 ⊓ X.1 : Submodule F (Fin n → F)), _⟩ : Fin (k + 1)) = i :=
        (Finset.mem_filter.mp hX).2
      simp only [Z, Matrix.of_apply, hi, subspaceMat_apply, finrank_inf_eq_iff_le]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard_eq :
        (#{X ∈ Finset.univ.filter (fun X : SubspaceOfDim F n m ↦
            (⟨finrank F (A.1 ⊓ X.1 : Submodule F (Fin n → F)),
              Nat.lt_succ_of_le ((Submodule.finrank_mono inf_le_left).trans_eq A.2)⟩ :
              Fin (k + 1)) = i) |
            B.1 ≤ X.1} : ℝ) =
        (Nat.card {X : SubspaceOfDim F n m //
            B.1 ≤ X.1 ∧ finrank F (A.1 ⊓ X.1 : Submodule F (Fin n → F)) = i.1} : ℝ) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      refine congrArg Finset.card ?_
      ext X
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      tauto
    rw [hcard_eq, card_subspaceOfDim_contains_inter_dim A.1 B.1 m i.1, A.2, B.2]
    dsimp only [M, Matrix.of_apply, q]
    have hsub : (n : ℤ) - (k : ℤ) - (k : ℤ) + (r : ℤ) = (n : ℤ) - 2 * (k : ℤ) + (r : ℤ) := by
      ring
    rw [hsub]
  simp_rw [hfiber]
  have hrow := congrFun hz ⟨r, by omega⟩
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, Fin.ext_iff, Fin.val_last] at hrow
  rw [hrow]
  have hr_iff : r = k ↔ A = B := by
    constructor
    · intro hrk'
      have hleA : A.1 ⊓ B.1 = A.1 :=
        Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [← hr_def, hrk', A.2])
      have hleB : A.1 ⊓ B.1 = B.1 :=
        Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [← hr_def, hrk', B.2])
      exact Subtype.ext (hleA.symm.trans hleB)
    · rintro rfl
      change finrank F (A.1 ⊓ A.1 : Submodule F (Fin n → F)) = k
      rw [inf_idem, A.2]
  exact ite_congr (propext hr_iff) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- **Rank of `J_k^{n, m, k}`** (`lem:J-rank`, `eq:rk-bound-J-mkk`, `ff-rank.tex:4361`):
for `k ≤ m` and `m + k ≤ n`, `rk(J_k^{n, m, k}) = |S(F^n, k)| = \binom{n}{k}_q`. -/
theorem rank_subspaceMat_self [Fintype F] {n m k : ℕ}
    [Fintype (SubspaceOfDim F n k)]
    (hkm : k ≤ m) (hmk : m + k ≤ n) :
    ((subspaceMat F n m k k).rank : ℝ) = qBinom (Fintype.card F) n k := by
  classical
  let := subspaceFintype F n m
  obtain ⟨Z, hZ⟩ := exists_leftInv_subspaceMat F hkm hmk
  have hinj : Function.Injective (subspaceMat F n m k k).mulVecLin := fun u v huv ↦ by
    have h := congrArg (Z *ᵥ ·) huv
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hZ, Matrix.one_mulVec] at h
    exact h
  have hker : LinearMap.ker (subspaceMat F n m k k).mulVecLin = ⊥ :=
    LinearMap.ker_eq_bot.mpr hinj
  have hrn := LinearMap.finrank_range_add_finrank_ker (subspaceMat F n m k k).mulVecLin
  rw [hker, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card] at hrn
  change (finrank ℝ (LinearMap.range (subspaceMat F n m k k).mulVecLin) : ℝ) = _
  rw [hrn, fintype_card_subspaceOfDim F]

/-- Auxiliary `q`-binomial identity: `\binom{a}{a - 1}_q = (q^a - 1) / (q - 1)` for `a ≥ 1`. -/
private theorem qBinom_nat_sub_one {q : ℝ} (hq : 1 < q) {a : ℕ} (ha : 1 ≤ a) :
    qBinom q a (a - 1 : ℕ) = (q ^ a - 1) / (q - 1) := by
  rw [qBinom_symm hq a (a - 1 : ℕ), show (a : ℤ) - ((a - 1 : ℕ) : ℤ) = (1 : ℕ) by omega,
    qBinom_nat_eq q ha]
  simp

/-- **Overlap-increase identity** (`lem:increase-overlap`, `eq:Jii-plus-1`, `ff-rank.tex:4415`):
for `1 ≤ k ≤ m ≤ n`, `i < k`, and `x ∈ ker(J_{k-1}^{n, k-1, k})`,
`J_i^{n, m, k} x = (-q^{k - i - 1} * (q^{i+1} - 1) / (q^{k - i} - 1)) • J_{i+1}^{n, m, k} x`. -/
theorem subspaceMat_mulVec_succ_of_mem_ker [Fintype F] {n m k i : ℕ}
    [Fintype (SubspaceOfDim F n k)]
    (hk : 1 ≤ k) (_hkm : k ≤ m) (_hmn : m ≤ n) (hi : i < k)
    {x : SubspaceOfDim F n k → ℝ}
    (hx : subspaceMat F n (k - 1) k (k - 1) *ᵥ x = 0) :
    subspaceMat F n m k i *ᵥ x =
      (-((Fintype.card F : ℝ) ^ (k - i - 1) *
        (((Fintype.card F : ℝ) ^ (i + 1) - 1) / ((Fintype.card F : ℝ) ^ (k - i) - 1)))) •
      (subspaceMat F n m k (i + 1) *ᵥ x) := by
  classical
  let := subspaceFintype F n (k - 1)
  set q : ℝ := (Fintype.card F : ℝ)
  have hq : 1 < q := by dsimp only [q]; exact_mod_cast Fintype.one_lt_card (α := F)
  have hq1_ne : q - 1 ≠ 0 := by linarith
  have hqki_ne : q ^ (k - i) - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hq (by omega)).ne'
  have hprod :
      subspaceMat F n m (k - 1) i * subspaceMat F n (k - 1) k (k - 1) =
        ((q ^ (k - i) - 1) / (q - 1)) • subspaceMat F n m k i +
        (q ^ (k - 1 - i) * ((q ^ (i + 1) - 1) / (q - 1))) • subspaceMat F n m k (i + 1) := by
    ext A B
    rw [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, subspaceMat_apply, subspaceMat_apply]
    set r := finrank F (A.1 ⊓ B.1 : Submodule F (Fin n → F)) with hr_def
    have hrk : r ≤ k := (Submodule.finrank_mono inf_le_right).trans_eq B.2
    have hsum_card :
        ∑ X : SubspaceOfDim F n (k - 1),
            subspaceMat F n m (k - 1) i A X * subspaceMat F n (k - 1) k (k - 1) X B =
        (Nat.card {X : SubspaceOfDim F n (k - 1) //
            X.1 ≤ B.1 ∧ finrank F ((A.1 ⊓ B.1) ⊓ X.1 : Submodule F (Fin n → F)) = i} : ℝ) := by
      have hterm (X : SubspaceOfDim F n (k - 1)) :
          subspaceMat F n m (k - 1) i A X * subspaceMat F n (k - 1) k (k - 1) X B =
          if X.1 ≤ B.1 ∧ finrank F ((A.1 ⊓ B.1) ⊓ X.1 : Submodule F (Fin n → F)) = i then 1
          else 0 := by
        simp only [subspaceMat_apply]
        have hle_iff : finrank F (X.1 ⊓ B.1 : Submodule F (Fin n → F)) = k - 1 ↔ X.1 ≤ B.1 := by
          constructor
          · intro hdim
            have hinf : X.1 ⊓ B.1 = X.1 :=
              Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [hdim, X.2])
            exact inf_eq_left.mp hinf
          · intro hle
            rw [inf_eq_left.mpr hle, X.2]
        by_cases hXB : X.1 ≤ B.1
        · have hdim : finrank F (X.1 ⊓ B.1 : Submodule F (Fin n → F)) = k - 1 := hle_iff.mpr hXB
          have hinf_eq : (A.1 ⊓ B.1) ⊓ X.1 = A.1 ⊓ X.1 := by
            rw [inf_assoc, inf_comm B.1 X.1, inf_eq_left.mpr hXB]
          rw [hinf_eq]
          simp [hXB, hdim]
        · have hdim : finrank F (X.1 ⊓ B.1 : Submodule F (Fin n → F)) ≠ k - 1 :=
            mt hle_iff.mp hXB
          simp [hXB, hdim]
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hsum_card, card_subspaceOfDim_le_inter_dim (inf_le_right (a := A.1) (b := B.1)) (k - 1) i,
      B.2]
    simp_rw [← hr_def]
    dsimp only [q]
    by_cases hri : r = i
    · have hri1 : i ≠ i + 1 := by omega
      simp only [hri, ↓reduceIte, hri1, mul_zero, add_zero, Nat.sub_self, zero_mul, pow_zero,
        one_mul, mul_one]
      have h1 : (k : ℤ) - (i : ℤ) = ((k - i : ℕ) : ℤ) := by omega
      have h2 : ((k - 1 : ℕ) : ℤ) - (i : ℤ) = ((k - i - 1 : ℕ) : ℤ) := by omega
      rw [h1, h2, qBinom_nat_sub_one hq (by omega), qBinom_self hq (by omega), mul_one]
    · by_cases hri1 : r = i + 1
      · have hne : i + 1 ≠ i := by omega
        simp only [hri1, ↓reduceIte, hne, mul_zero, zero_add, mul_one]
        have h1 : (k : ℤ) - ((i + 1 : ℕ) : ℤ) = ((k - 1 - i : ℕ) : ℤ) := by omega
        have h2 : ((k - 1 : ℕ) : ℤ) - (i : ℤ) = ((k - 1 - i : ℕ) : ℤ) := by omega
        have h3 : (i + 1 - i) * (k - 1 - i) = k - 1 - i := by
          rw [Nat.add_sub_cancel_left, one_mul]
        have h4 : (i : ℤ) = (((i + 1) - 1 : ℕ) : ℤ) := by omega
        rw [h1, h2, h3, h4, qBinom_self hq (by omega), mul_one,
          qBinom_nat_sub_one hq (by omega)]
      · simp only [hri, ↓reduceIte, hri1, mul_zero, add_zero]
        by_cases hlt : r < i
        · rw [qBinom_of_lt _ (n := (r : ℤ)) (m := (i : ℤ)) (by omega), mul_zero]
        · rw [qBinom_of_lt _ (n := (k : ℤ) - r) (m := ((k - 1 : ℕ) : ℤ) - i) (by omega),
            mul_zero, zero_mul]
  have hzero : (subspaceMat F n m (k - 1) i * subspaceMat F n (k - 1) k (k - 1)) *ᵥ x = 0 := by
    rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  rw [hprod, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec] at hzero
  ext A
  have hA := congrFun hzero A
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hA ⊢
  have heq : k - 1 - i = k - i - 1 := by omega
  rw [heq] at hA
  have hfactor : (q ^ (k - i) - 1) / (q - 1) ≠ 0 := div_ne_zero hqki_ne hq1_ne
  apply mul_left_cancel₀ hfactor
  have h1 : (q ^ (k - i) - 1) / (q - 1) *
      (-(q ^ (k - i - 1) * ((q ^ (i + 1) - 1) / (q ^ (k - i) - 1))) *
        (subspaceMat F n m k (i + 1) *ᵥ x) A) =
      -(q ^ (k - i - 1) * ((q ^ (i + 1) - 1) / (q - 1)) *
        (subspaceMat F n m k (i + 1) *ᵥ x) A) := by
    field_simp [hq1_ne, hqki_ne]
  rw [h1]
  linarith

/-- **Iterated overlap-increase identity** (`cor:increase-overlap`, `eq:base-case-r-to-m`,
`ff-rank.tex:4454`): for `1 ≤ k ≤ m ≤ n`, `r ≤ k`, and `x ∈ ker(J_{k-1}^{n, k-1, k})`,
`J_r^{n, m, k} x = (-1)^{k - r} q^{(k - r).choose 2} \binom{k}{r}_q • J_k^{n, m, k} x`. -/
theorem subspaceMat_mulVec_eq_top_of_mem_ker [Fintype F] {n m k r : ℕ}
    [Fintype (SubspaceOfDim F n k)]
    (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n) (hrk : r ≤ k)
    {x : SubspaceOfDim F n k → ℝ}
    (hx : subspaceMat F n (k - 1) k (k - 1) *ᵥ x = 0) :
    subspaceMat F n m k r *ᵥ x =
      ((-1 : ℝ) ^ (k - r) * (Fintype.card F : ℝ) ^ ((k - r).choose 2) *
        qBinom (Fintype.card F) k r) •
      (subspaceMat F n m k k *ᵥ x) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq : 1 < q := by dsimp only [q]; exact_mod_cast Fintype.one_lt_card (α := F)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hrk
  induction d generalizing r with
  | zero =>
    have hrk' : r = k := by omega
    subst hrk'
    simp [qBinom_self hq (Int.natCast_nonneg r)]
  | succ d ih =>
    have hlt : r < k := by omega
    have hstep := subspaceMat_mulVec_succ_of_mem_ker F hk hkm hmn hlt hx
    have hih := ih (r := r + 1) (by omega) (by omega)
    rw [hstep, hih, smul_smul]
    congr 1
    have hqkr : q ^ (k - r) - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hq (by omega)).ne'
    have hqr1 : q ^ (r + 1) - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hq (by omega)).ne'
    have hqbin := qBinom_nat_succ_right hq (n := k) (m := r) (by omega)
    have hch : (k - r).choose 2 = (k - (r + 1)).choose 2 + (k - (r + 1)) := by
      conv_lhs => rw [show k - r = (k - (r + 1)) + 1 by omega]
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hsub1 : k - r = (k - (r + 1)) + 1 := by omega
    have hsub2 : k - r - 1 = k - (r + 1) := by omega
    dsimp only [q] at hqkr hqr1 hqbin ⊢
    rw [hqbin, hch, hsub2, pow_add]
    conv_rhs => rw [hsub1, pow_succ]
    have hcancel :
        (((Fintype.card F : ℝ) ^ (r + 1) - 1) / ((Fintype.card F : ℝ) ^ (k - r) - 1)) *
        (((Fintype.card F : ℝ) ^ (k - r) - 1) / ((Fintype.card F : ℝ) ^ (r + 1) - 1)) = 1 := by
      rw [div_mul_div_cancel₀ hqkr, div_self hqr1]
    linear_combination
      -((-1 : ℝ) ^ (k - (r + 1)) * (Fintype.card F : ℝ) ^ (k - (r + 1)) *
        (Fintype.card F : ℝ) ^ (k - (r + 1)).choose 2 * qBinom (Fintype.card F) k r) * hcancel

/-- Permutation matrix over `ℝ` induced by a bijection `e : X ≃ Y`. -/
def equivPermMat {X Y : Type*} [DecidableEq Y] (e : X ≃ Y) : Matrix X Y ℝ :=
  Matrix.of fun x y ↦ if e x = y then 1 else 0

/-- Orthogonal-complement relation for subspace matrices (`lem:J-orthog-complement`,
`ff-rank.tex:4485`): `(J_φ^{n, m, ℓ})_{S, T} = (J_{φ'}^{n, n-m, n-ℓ})_{S⊥, T⊥}` where
`φ'(t) = φ(t + m + ℓ - n)`. -/
theorem subspaceLinMat_orthComp_eq {n m ℓ : ℕ} (hm : m ≤ n) (hℓ : ℓ ≤ n) (φ : ℤ → ℝ)
    (S : SubspaceOfDim F n m) (T : SubspaceOfDim F n ℓ) :
    subspaceLinMat F n m ℓ φ S T =
      subspaceLinMat F n (n - m) (n - ℓ) (fun t ↦ φ (t + m + ℓ - n))
        (orthCompEquiv hm S) (orthCompEquiv hℓ T) := by
  rw [subspaceLinMat_apply, subspaceLinMat_apply]
  congr 1
  have h := finrank_inf_eq_add_orthComp S.1 T.1
  rw [S.2, T.2] at h
  rw [orthCompEquiv_val, orthCompEquiv_val]
  omega

/-- Matrix form of `lem:J-orthog-complement` (`ff-rank.tex:4492`):
`J_φ^{n, m, ℓ} = P * J_{φ'}^{n, n-m, n-ℓ} * Qᵀ` for permutation matrices `P, Q`. -/
theorem subspaceLinMat_orthComp_perm {n m ℓ : ℕ}
    [Fintype (SubspaceOfDim F n (n - m))] [Fintype (SubspaceOfDim F n (n - ℓ))]
    [DecidableEq (SubspaceOfDim F n (n - m))] [DecidableEq (SubspaceOfDim F n (n - ℓ))]
    (hm : m ≤ n) (hℓ : ℓ ≤ n) (φ : ℤ → ℝ) :
    subspaceLinMat F n m ℓ φ =
      equivPermMat (orthCompEquiv (F := F) hm) *
        subspaceLinMat F n (n - m) (n - ℓ) (fun t ↦ φ (t + m + ℓ - n)) *
        (equivPermMat (orthCompEquiv (F := F) hℓ))ᵀ := by
  ext S T
  rw [Matrix.mul_apply, subspaceLinMat_orthComp_eq F hm hℓ φ S T]
  simp only [Matrix.mul_apply, equivPermMat, Matrix.transpose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (orthCompEquiv hℓ T)]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (orthCompEquiv hm S)]
    · simp
    · intro A _ hA
      simp [Ne.symm hA]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro B _ hB
    simp [Ne.symm hB]
  · intro h; exact absurd (Finset.mem_univ _) h

end SubspaceMatrices

/-! ### Section 5.4: Eigenvalues, eigenvectors, and singular values of subspace matrices -/

section SubspaceSpectrum

/-- **Spectral function `Λ_r^{n, m, ℓ}(k)`** (`def:Lambda`, `ff-rank.tex:4533`). -/
@[expose] noncomputable def subspaceLambda (q : ℝ) (n m ℓ r k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1),
    (-1 : ℝ) ^ i * qBinom q k i *
      q ^ (i.choose 2 + (m - r) * (ℓ - r - i)) *
      qBinom q ((n : ℤ) - m - i) ((ℓ : ℤ) - r - i) *
      qBinom q ((m : ℤ) - k + i) ((r : ℤ) - k + i)

/-- Sum expansion of `subspaceLambda`. -/
theorem subspaceLambda_eq_sum (q : ℝ) (n m ℓ r k : ℕ) :
    subspaceLambda q n m ℓ r k =
      ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * qBinom q k i *
        q ^ (i.choose 2 + (m - r) * (ℓ - r - i)) *
        qBinom q ((n : ℤ) - m - i) ((ℓ : ℤ) - r - i) *
        qBinom q ((m : ℤ) - k + i) ((r : ℤ) - k + i) := rfl

/-- **Linear combination spectral function `Λ_φ^{n, m, ℓ}(k)`** (`def:Lambda`,
`ff-rank.tex:4541`). -/
@[expose] noncomputable def subspaceLambdaPhi (q : ℝ) (n m ℓ : ℕ) (φ : ℤ → ℝ) (k : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (min m ℓ + 1), φ r * subspaceLambda q n m ℓ r k

/-- Sum expansion of `subspaceLambdaPhi`. -/
theorem subspaceLambdaPhi_eq_sum (q : ℝ) (n m ℓ : ℕ) (φ : ℤ → ℝ) (k : ℕ) :
    subspaceLambdaPhi q n m ℓ φ k =
      ∑ r ∈ Finset.range (min m ℓ + 1), φ r * subspaceLambda q n m ℓ r k := rfl

/-- `Λ_r^{n, m, ℓ}(0)` evaluates to `q^{(m - r)(ℓ - r)} \binom{n - m}{ℓ - r}_q \binom{m}{r}_q`. -/
theorem subspaceLambda_zero_k (q : ℝ) (n m ℓ r : ℕ) :
    subspaceLambda q n m ℓ r 0 =
      q ^ ((m - r) * (ℓ - r)) * qBinom q ((n : ℤ) - m) ((ℓ : ℤ) - r) * qBinom q m r := by
  simp [subspaceLambda, qBinom_zero_right]

/-- Closed form of `Λ_0^{n, m, m}(k)` (`ff-rank.tex:4560`). -/
theorem subspaceLambda_zero_eq {q : ℝ} (hq : 1 < q) {n m k : ℕ} (_hk : k ≤ m) (_hm : 2 * m ≤ n) :
    subspaceLambda q n m m 0 k =
      (-1 : ℝ) ^ k * q ^ (k.choose 2 + m * (m - k)) *
        qBinom q ((n : ℤ) - m - k) ((n : ℤ) - 2 * m) := by
  unfold subspaceLambda
  rw [Finset.sum_eq_single k]
  · rw [qBinom_self hq (Int.natCast_nonneg k), mul_one, Nat.sub_zero, Nat.cast_zero,
      sub_zero, sub_add_cancel, zero_sub, neg_add_cancel,
      qBinom_zero_right q (Int.natCast_nonneg m), mul_one]
    have hsym := qBinom_symm hq ((n : ℤ) - m - k) ((m : ℤ) - k)
    have hsub : (n : ℤ) - m - k - ((m : ℤ) - k) = (n : ℤ) - 2 * m := by ring
    rw [hsub] at hsym
    rw [hsym]
  · intro i hi hik
    have hilt : i < k := by have := Finset.mem_range.mp hi; omega
    have hneg : (0 : ℤ) - (k : ℤ) + (i : ℤ) < 0 := by omega
    rw [Nat.cast_zero, qBinom_of_neg_right q _ hneg, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h

/-- **Pairwise distinctness of `Λ_0^{n, m, m}(k)`** (`lem:lambdas-distinct`, `ff-rank.tex:4550`):
for `2 * m ≤ n` and `q > 1`, `|Λ_0^{n, m, m}(k)|` is strictly decreasing on `0 ≤ k ≤ m`, hence
`Λ_0^{n, m, m}(k)` are pairwise distinct. -/
theorem subspaceLambda_zero_strictAnti {q : ℝ} (hq : 1 < q) {n m k₁ k₂ : ℕ}
    (h12 : k₁ < k₂) (hk₂ : k₂ ≤ m) (hm : 2 * m ≤ n) :
    |subspaceLambda q n m m 0 k₂| < |subspaceLambda q n m m 0 k₁| := by
  have hq0 : 0 < q := by linarith
  rw [subspaceLambda_zero_eq hq (h12.le.trans hk₂) hm, subspaceLambda_zero_eq hq hk₂ hm]
  have habs (k : ℕ) (hk : k ≤ m) :
      |(-1 : ℝ) ^ k * q ^ (k.choose 2 + m * (m - k)) *
        qBinom q ((n : ℤ) - m - k) ((n : ℤ) - 2 * m)| =
      q ^ (k.choose 2 + m * (m - k)) * qBinom q ((n : ℤ) - m - k) ((n : ℤ) - 2 * m) := by
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (pow_pos hq0 _), abs_of_nonneg (qBinom_nonneg hq _ _)]
  rw [habs k₁ (h12.le.trans hk₂), habs k₂ hk₂]
  have hqbin_le :
      qBinom q ((n : ℤ) - m - k₂) ((n : ℤ) - 2 * m) ≤
      qBinom q ((n : ℤ) - m - k₁) ((n : ℤ) - 2 * m) := by
    have h1 : (n : ℤ) - m - k₂ = ((n - m - k₂ : ℕ) : ℤ) := by omega
    have h2 : (n : ℤ) - m - k₁ = ((n - m - k₁ : ℕ) : ℤ) := by omega
    have h3 : (n : ℤ) - 2 * m = ((n - 2 * m : ℕ) : ℤ) := by omega
    rw [h1, h2, h3, qBinom_nat_eq q (by omega), qBinom_nat_eq q (by omega)]
    refine Finset.prod_le_prod₀
      (fun j hj ↦ by
        have hlt : j < n - 2 * m := Finset.mem_range.mp hj
        exact div_nonneg (sub_nonneg.mpr (one_le_pow₀ hq.le))
          (sub_nonneg.mpr (one_le_pow₀ hq.le)))
      (fun j hj ↦ by
        have hlt : j < n - 2 * m := Finset.mem_range.mp hj
        have hden : 0 < q ^ (n - 2 * m - j) - 1 :=
          sub_pos.mpr (one_lt_pow₀ hq (by omega))
        refine div_le_div_of_nonneg_right ?_ hden.le
        have hpow : q ^ (n - m - k₂ - j) ≤ q ^ (n - m - k₁ - j) :=
          pow_le_pow_right₀ hq.le (by omega)
        linarith)
  have hqbin_pos : 0 < qBinom q ((n : ℤ) - m - k₁) ((n : ℤ) - 2 * m) :=
    qBinom_pos hq (by omega) (by omega)
  have hexp_lt : k₂.choose 2 + m * (m - k₂) < k₁.choose 2 + m * (m - k₁) := by
    have h2 (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel']
      rcases k with _ | k
      · simp
      · rw [Nat.add_sub_cancel]
        exact (Nat.even_mul_succ_self k).two_dvd.trans (by rw [mul_comm])
    have h1 := h2 k₁
    have h2' := h2 k₂
    have hdiff : (2 * k₂.choose 2 : ℤ) + 2 * (m : ℤ) * ((m : ℤ) - k₂) <
        (2 * k₁.choose 2 : ℤ) + 2 * (m : ℤ) * ((m : ℤ) - k₁) := by
      have hk1z : (2 * k₁.choose 2 : ℤ) = (k₁ : ℤ) * ((k₁ : ℤ) - 1) := by
        rcases k₁ with _ | k₁
        · simp
        · have h' : 2 * (k₁ + 1).choose 2 = (k₁ + 1) * k₁ := h1
          have hz : ((2 * (k₁ + 1).choose 2 : ℕ) : ℤ) = (((k₁ + 1) * k₁ : ℕ) : ℤ) := by
            exact_mod_cast h'
          push_cast at hz ⊢
          linarith
      have hk2z : (2 * k₂.choose 2 : ℤ) = (k₂ : ℤ) * ((k₂ : ℤ) - 1) := by
        rcases k₂ with _ | k₂
        · simp
        · have h' : 2 * (k₂ + 1).choose 2 = (k₂ + 1) * k₂ := h2'
          have hz : ((2 * (k₂ + 1).choose 2 : ℕ) : ℤ) = (((k₂ + 1) * k₂ : ℕ) : ℤ) := by
            exact_mod_cast h'
          push_cast at hz ⊢
          linarith
      rw [hk1z, hk2z]
      nlinarith
    have hm1 : ((m - k₁ : ℕ) : ℤ) = (m : ℤ) - k₁ := by omega
    have hm2 : ((m - k₂ : ℕ) : ℤ) = (m : ℤ) - k₂ := by omega
    have hcast : ((2 * (k₂.choose 2 + m * (m - k₂)) : ℕ) : ℤ) <
        ((2 * (k₁.choose 2 + m * (m - k₁)) : ℕ) : ℤ) := by
      push_cast [hm1, hm2]
      linarith
    omega
  have hpow_lt : q ^ (k₂.choose 2 + m * (m - k₂)) < q ^ (k₁.choose 2 + m * (m - k₁)) :=
    pow_lt_pow_right₀ hq hexp_lt
  calc q ^ (k₂.choose 2 + m * (m - k₂)) * qBinom q ((n : ℤ) - m - k₂) ((n : ℤ) - 2 * m)
      ≤ q ^ (k₂.choose 2 + m * (m - k₂)) * qBinom q ((n : ℤ) - m - k₁) ((n : ℤ) - 2 * m) :=
        mul_le_mul_of_nonneg_left hqbin_le (pow_pos hq0 _).le
    _ < q ^ (k₁.choose 2 + m * (m - k₁)) * qBinom q ((n : ℤ) - m - k₁) ((n : ℤ) - 2 * m) :=
        mul_lt_mul_of_pos_right hpow_lt hqbin_pos

variable (F : Type*) [Field F]

/-- **Action of `J_r^{n, m, ℓ}` on the all-ones vector** (`prop:J-normalization`,
`eq:1-eigenvector`, `ff-rank.tex:4575`). -/
theorem subspaceMat_mulVec_ones [Fintype F] {n m ℓ r : ℕ} [Fintype (SubspaceOfDim F n ℓ)] :
    subspaceMat F n m ℓ r *ᵥ (fun _ ↦ (1 : ℝ)) =
      subspaceLambda (Fintype.card F) n m ℓ r 0 • (fun _ ↦ (1 : ℝ)) := by
  classical
  ext A
  simp only [Matrix.mulVec, dotProduct, subspaceMat_apply, mul_one, Pi.smul_apply, smul_eq_mul,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard :
      (#{T : SubspaceOfDim F n ℓ | finrank F (A.1 ⊓ T.1 : Submodule F (Fin n → F)) = r} : ℝ) =
      (Nat.card {T : SubspaceOfDim F n ℓ //
          T.1 ≤ (⊤ : Submodule F (Fin n → F)) ∧
          finrank F (A.1 ⊓ T.1 : Submodule F (Fin n → F)) = r} : ℝ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    refine congrArg Finset.card ?_
    ext T
    simp
  rw [hcard, card_subspaceOfDim_le_inter_dim (le_top (a := A.1)) ℓ r, A.2, finrank_top,
    finrank_fin_fun, subspaceLambda_zero_k]

/-- **`ℓ₁` norm of `J_r^{n, m, ℓ}`** (`prop:J-normalization`, `eq:Jnml-r-ell1-norm`,
`ff-rank.tex:4577`). -/
theorem l1Norm_subspaceMat [Fintype F] {n m ℓ r : ℕ}
    [Fintype (SubspaceOfDim F n m)] [Fintype (SubspaceOfDim F n ℓ)] :
    l1Norm (subspaceMat F n m ℓ r) =
      (Fintype.card F : ℝ) ^ ((m - r) * (ℓ - r)) *
        qBinom (Fintype.card F) ((n : ℤ) - m) ((ℓ : ℤ) - r) *
        qBinom (Fintype.card F) m r *
        qBinom (Fintype.card F) n m := by
  rw [l1Norm_eq_sum]
  have hrow (A : SubspaceOfDim F n m) :
      ∑ B : SubspaceOfDim F n ℓ, ‖subspaceMat F n m ℓ r A B‖ =
        subspaceLambda (Fintype.card F) n m ℓ r 0 := by
    have hnonneg (B : SubspaceOfDim F n ℓ) : ‖subspaceMat F n m ℓ r A B‖ =
        subspaceMat F n m ℓ r A B * 1 := by
      simp only [subspaceMat_apply, mul_one]
      split_ifs <;> simp
    simp_rw [hnonneg]
    have h1 := congrFun (subspaceMat_mulVec_ones F (n := n) (m := m) (ℓ := ℓ) (r := r)) A
    simpa [Matrix.mulVec, dotProduct] using h1
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    fintype_card_subspaceOfDim F, subspaceLambda_zero_k]
  ring

/-- Positivity of `‖J_r^{n, m, ℓ}‖₁` when `m + ℓ ≤ n` and `r ≤ min m ℓ`. -/
theorem l1Norm_subspaceMat_pos [Finite F] {n m ℓ r : ℕ}
    [Fintype (SubspaceOfDim F n m)] [Fintype (SubspaceOfDim F n ℓ)]
    (hmn : m + ℓ ≤ n) (hr : r ≤ min m ℓ) :
    0 < l1Norm (subspaceMat F n m ℓ r) := by
  let := Fintype.ofFinite F
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : (0 : ℝ) < Fintype.card F := by linarith
  rw [l1Norm_subspaceMat]
  exact mul_pos (mul_pos (mul_pos (pow_pos hq0 _) (qBinom_pos hq (by omega) (by omega)))
    (qBinom_pos hq (by omega) (by omega))) (qBinom_pos hq (by omega) (by omega))

/-- **Action of `J_φ^{n, m, ℓ}` on the all-ones vector** (`prop:J-normalization`,
`eq:1-eigenvector-phi`, `ff-rank.tex:4581`). -/
theorem subspaceLinMat_mulVec_ones [Fintype F] {n m ℓ : ℕ} [Fintype (SubspaceOfDim F n ℓ)]
    (φ : ℤ → ℝ) :
    subspaceLinMat F n m ℓ φ *ᵥ (fun _ ↦ (1 : ℝ)) =
      subspaceLambdaPhi (Fintype.card F) n m ℓ φ 0 • (fun _ ↦ (1 : ℝ)) := by
  ext A
  simp only [subspaceLinMat, Matrix.sum_mulVec, Finset.sum_apply, Matrix.smul_mulVec,
    Pi.smul_apply, smul_eq_mul, subspaceLambdaPhi, mul_one]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h := congrFun (subspaceMat_mulVec_ones F (n := n) (m := m) (ℓ := ℓ) (r := r)) A
  simp only [Pi.smul_apply, smul_eq_mul, mul_one] at h
  rw [h]

/-- **`ℓ₁` norm of `J_φ^{n, m, ℓ}`** (`prop:J-normalization`, `eq:Jnml-phi-ell1-norm`,
`ff-rank.tex:4582`). -/
theorem l1Norm_subspaceLinMat {n m ℓ : ℕ}
    [Fintype (SubspaceOfDim F n m)] [Fintype (SubspaceOfDim F n ℓ)] (φ : ℤ → ℝ) :
    l1Norm (subspaceLinMat F n m ℓ φ) =
      ∑ r ∈ Finset.range (min m ℓ + 1), |φ r| * l1Norm (subspaceMat F n m ℓ r) := by
  have hpt (S : SubspaceOfDim F n m) (T : SubspaceOfDim F n ℓ) :
      ‖subspaceLinMat F n m ℓ φ S T‖ =
        ∑ r ∈ Finset.range (min m ℓ + 1), |φ r| * ‖subspaceMat F n m ℓ r S T‖ := by
    set d := finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F))
    have hd : d ≤ min m ℓ := by
      have h1 : d ≤ m := (Submodule.finrank_mono inf_le_left).trans_eq S.2
      have h2 : d ≤ ℓ := (Submodule.finrank_mono inf_le_right).trans_eq T.2
      omega
    rw [subspaceLinMat_apply, Real.norm_eq_abs, Finset.sum_eq_single d]
    · simp [subspaceMat_apply, d]
    · intro r _ hrd; simp [subspaceMat_apply, d, Ne.symm hrd]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  simp only [l1Norm_eq_sum]
  simp_rw [hpt]
  rw [Finset.sum_congr rfl fun S _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Finset.mul_sum]

/-- **Intertwining eigenvector lemma for `J_t^{n, m, ℓ}`** (`lem:eigenvectors`,
`eq:eigenvector-t`, `ff-rank.tex:4613`):
for `m + ℓ ≤ n`, `1 ≤ k ≤ min m ℓ`, and `x ∈ ker(J_{k-1}^{n, k-1, k})`,
`J_t^{n, m, ℓ} (J_k^{n, ℓ, k} x) = Λ_t^{n, m, ℓ}(k) • J_k^{n, m, k} x`. -/
theorem subspaceMat_mul_mulVec_of_mem_ker [Fintype F] {n m ℓ k t : ℕ}
    [Fintype (SubspaceOfDim F n ℓ)] [Fintype (SubspaceOfDim F n k)]
    (hmn : m + ℓ ≤ n) (hk : 1 ≤ k) (hkm : k ≤ m) (_hkℓ : k ≤ ℓ)
    {x : SubspaceOfDim F n k → ℝ}
    (hx : subspaceMat F n (k - 1) k (k - 1) *ᵥ x = 0) :
    subspaceMat F n m ℓ t *ᵥ (subspaceMat F n ℓ k k *ᵥ x) =
      subspaceLambda (Fintype.card F) n m ℓ t k • (subspaceMat F n m k k *ᵥ x) := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hq : 1 < q := by dsimp only [q]; exact_mod_cast Fintype.one_lt_card (α := F)
  have hprod :
      subspaceMat F n m ℓ t * subspaceMat F n ℓ k k =
        ∑ r ∈ Finset.range (k + 1),
          (q ^ ((m - t) * (ℓ + r - t - k)) *
            qBinom q ((n : ℤ) - m - k + r) ((ℓ : ℤ) - t - k + r) *
            qBinom q ((m : ℤ) - r) ((t : ℤ) - r)) • subspaceMat F n m k r := by
    ext A B
    rw [Matrix.mul_apply, Matrix.sum_apply]
    set r := finrank F (A.1 ⊓ B.1 : Submodule F (Fin n → F))
    have hrk : r ≤ k := (Submodule.finrank_mono inf_le_right).trans_eq B.2
    have hlhs :
        ∑ X : SubspaceOfDim F n ℓ, subspaceMat F n m ℓ t A X * subspaceMat F n ℓ k k X B =
        (Nat.card {X : SubspaceOfDim F n ℓ //
            B.1 ≤ X.1 ∧ finrank F (A.1 ⊓ X.1 : Submodule F (Fin n → F)) = t} : ℝ) := by
      have hterm (X : SubspaceOfDim F n ℓ) :
          subspaceMat F n m ℓ t A X * subspaceMat F n ℓ k k X B =
          if B.1 ≤ X.1 ∧ finrank F (A.1 ⊓ X.1 : Submodule F (Fin n → F)) = t then 1 else 0 := by
        simp only [subspaceMat_apply, finrank_inf_eq_iff_le]
        by_cases h1 : B.1 ≤ X.1 <;>
          by_cases h2 : finrank F (A.1 ⊓ X.1 : Submodule F (Fin n → F)) = t <;>
          simp [h1, h2]
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hlhs, card_subspaceOfDim_contains_inter_dim A.1 B.1 ℓ t, A.2, B.2]
    rw [Finset.sum_eq_single r]
    · simp [subspaceMat_apply, r, q]
    · intro j _ hjr; simp [subspaceMat_apply, r, Ne.symm hjr]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [Matrix.mulVec_mulVec, hprod, Matrix.sum_mulVec]
  have hterm (r : ℕ) (hr : r ∈ Finset.range (k + 1)) :
      ((q ^ ((m - t) * (ℓ + r - t - k)) *
          qBinom q ((n : ℤ) - m - k + r) ((ℓ : ℤ) - t - k + r) *
          qBinom q ((m : ℤ) - r) ((t : ℤ) - r)) • subspaceMat F n m k r) *ᵥ x =
      (q ^ ((m - t) * (ℓ + r - t - k)) *
          qBinom q ((n : ℤ) - m - k + r) ((ℓ : ℤ) - t - k + r) *
          qBinom q ((m : ℤ) - r) ((t : ℤ) - r) *
          ((-1 : ℝ) ^ (k - r) * q ^ ((k - r).choose 2) * qBinom q k (k - r : ℕ))) •
        (subspaceMat F n m k k *ᵥ x) := by
    have hrk : r ≤ k := by have := Finset.mem_range.mp hr; omega
    rw [Matrix.smul_mulVec, subspaceMat_mulVec_eq_top_of_mem_ker F hk hkm (by omega) hrk hx,
      smul_smul]
    congr 1
    have hsym := qBinom_symm hq k r
    rw [show (k : ℤ) - (r : ℤ) = ((k - r : ℕ) : ℤ) by omega] at hsym
    rw [hsym]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
  congr 1
  unfold subspaceLambda
  refine Finset.sum_bij (fun r _ ↦ k - r) (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ h ↦ ?_)
    (fun i hi ↦ ?_) (fun r hr ↦ ?_)
  · rw [Finset.mem_range] at hr ⊢; omega
  · rw [Finset.mem_range] at hr₁ hr₂; omega
  · rw [Finset.mem_range] at hi
    exact ⟨k - i, Finset.mem_range.mpr (by omega), by omega⟩
  · rw [Finset.mem_range] at hr
    have h1 : ℓ + r - t - k = ℓ - t - (k - r) := by omega
    have h2 : (n : ℤ) - m - k + r = (n : ℤ) - m - ((k - r : ℕ) : ℤ) := by omega
    have h3 : (ℓ : ℤ) - t - k + r = (ℓ : ℤ) - t - ((k - r : ℕ) : ℤ) := by omega
    have h4 : (m : ℤ) - r = (m : ℤ) - k + ((k - r : ℕ) : ℤ) := by omega
    have h5 : (t : ℤ) - r = (t : ℤ) - k + ((k - r : ℕ) : ℤ) := by omega
    rw [h1, h2, h3, h4, h5, pow_add]
    ring

/-- **Intertwining eigenvector lemma for `J_φ^{n, m, ℓ}`** (`lem:eigenvectors`,
`eq:eigenvector-phi`, `ff-rank.tex:4617`). -/
theorem subspaceLinMat_mul_mulVec_of_mem_ker [Fintype F] {n m ℓ k : ℕ}
    [Fintype (SubspaceOfDim F n ℓ)] [Fintype (SubspaceOfDim F n k)]
    (hmn : m + ℓ ≤ n) (hk : 1 ≤ k) (hkm : k ≤ m) (hkℓ : k ≤ ℓ) (φ : ℤ → ℝ)
    {x : SubspaceOfDim F n k → ℝ}
    (hx : subspaceMat F n (k - 1) k (k - 1) *ᵥ x = 0) :
    subspaceLinMat F n m ℓ φ *ᵥ (subspaceMat F n ℓ k k *ᵥ x) =
      subspaceLambdaPhi (Fintype.card F) n m ℓ φ k • (subspaceMat F n m k k *ᵥ x) := by
  simp only [subspaceLinMat, Matrix.sum_mulVec, Matrix.smul_mulVec, subspaceLambdaPhi,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [subspaceMat_mul_mulVec_of_mem_ker F hmn hk hkm hkℓ hx, smul_smul]

/-- The `k`-th canonical eigenspace `S_k ≤ EuclideanSpace ℝ (SubspaceOfDim F n m)`
(`ff-rank.tex:4692`): `S_0 = span{1}`, and for `k ≥ 1`,
`S_k = image(J_k^{n, m, k} | ker(J_{k-1}^{n, k-1, k}))`. -/
noncomputable def eigenspaceS [Finite F] (n m k : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (SubspaceOfDim F n m)) :=
  match k with
  | 0 => Submodule.span ℝ {WithLp.toLp 2 (fun _ : SubspaceOfDim F n m ↦ (1 : ℝ))}
  | k' + 1 =>
    let := subspaceFintype F n k'
    let := subspaceFintype F n (k' + 1)
    let := Classical.decEq (SubspaceOfDim F n (k' + 1))
    (LinearMap.ker (subspaceMat F n k' (k' + 1) k').toEuclideanLin).map
      (subspaceMat F n m (k' + 1) (k' + 1)).toEuclideanLin

/-- **Dimension of `S_k`** (`claim:dimensions`, `ff-rank.tex:4696`):
for `2 * m ≤ n` and `k ≤ m`, `dim S_k = \binom{n}{k}_q - \binom{n}{k - 1}_q` (and `dim S_k > 0`). -/
theorem finrank_eigenspaceS [Fintype F] {n m k : ℕ}
    (hm : 2 * m ≤ n) (hk : k ≤ m) :
    (finrank ℝ (eigenspaceS F n m k) : ℝ) =
      qBinom (Fintype.card F) n k - qBinom (Fintype.card F) n ((k : ℤ) - 1) := by
  classical
  let := subspaceFintype F n m
  set q : ℝ := (Fintype.card F : ℝ)
  have hq : 1 < q := by dsimp only [q]; exact_mod_cast Fintype.one_lt_card (α := F)
  cases k with
  | zero =>
    have hne : Nonempty (SubspaceOfDim F n m) := by
      have hpos : (0 : ℝ) < (Fintype.card (SubspaceOfDim F n m) : ℝ) := by
        rw [fintype_card_subspaceOfDim F]
        exact qBinom_pos hq (by omega) (by omega)
      have hc : 0 < Fintype.card (SubspaceOfDim F n m) := by exact_mod_cast hpos
      exact Fintype.card_pos_iff.mp hc
    have h1_ne : WithLp.toLp 2 (fun _ : SubspaceOfDim F n m ↦ (1 : ℝ)) ≠ 0 := by
      intro h0
      obtain ⟨S₀⟩ := hne
      have := congrFun (congrArg WithLp.ofLp h0) S₀
      simp at this
    rw [eigenspaceS, finrank_span_singleton h1_ne, Nat.cast_one, Nat.cast_zero,
      qBinom_zero_right q (by omega), qBinom_of_neg_right q _ (by omega), sub_zero]
  | succ k =>
    let := subspaceFintype F n k
    let := subspaceFintype F n (k + 1)
    have hinj : Function.Injective (subspaceMat F n m (k + 1) (k + 1)).toEuclideanLin := by
      obtain ⟨Z, hZ⟩ := exists_leftInv_subspaceMat F (n := n) (m := m) (k := k + 1) hk (by omega)
      intro u v huv
      ext S
      have h1 : subspaceMat F n m (k + 1) (k + 1) *ᵥ u.ofLp =
          subspaceMat F n m (k + 1) (k + 1) *ᵥ v.ofLp := by
        ext A
        have := congrFun (congrArg WithLp.ofLp huv) A
        simpa [toEuclideanLin_apply_ofLp] using this
      have h2 := congrArg (Z *ᵥ ·) h1
      simp only [Matrix.mulVec_mulVec, hZ, Matrix.one_mulVec] at h2
      exact congrFun h2 S
    have hsurj : Function.Surjective (subspaceMat F n k (k + 1) k).toEuclideanLin := by
      obtain ⟨Z, hZ⟩ := exists_leftInv_subspaceMat F (n := n) (m := k + 1) (k := k)
        (by omega) (by omega)
      have hZt : subspaceMat F n k (k + 1) k * Zᵀ = 1 := by
        have := congrArg Matrix.transpose hZ
        rwa [Matrix.transpose_mul, Matrix.transpose_one, subspaceMat_transpose] at this
      intro w
      refine ⟨Zᵀ.toEuclideanLin w, ?_⟩
      ext A
      simp only [toEuclideanLin_apply_ofLp]
      change (subspaceMat F n k (k + 1) k *ᵥ (Zᵀ *ᵥ w.ofLp)) A = w.ofLp A
      rw [Matrix.mulVec_mulVec, hZt, Matrix.one_mulVec]
    have hdim_map : finrank ℝ (eigenspaceS F n m (k + 1)) =
        finrank ℝ (LinearMap.ker (subspaceMat F n k (k + 1) k).toEuclideanLin) := by
      have h1 := (Submodule.equivMapOfInjective
        (subspaceMat F n m (k + 1) (k + 1)).toEuclideanLin hinj
        (LinearMap.ker (subspaceMat F n k (k + 1) k).toEuclideanLin)).finrank_eq
      exact h1.symm
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (subspaceMat F n k (k + 1) k).toEuclideanLin
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_euclideanSpace,
      finrank_euclideanSpace] at hrn
    have hle : Fintype.card (SubspaceOfDim F n k) ≤ Fintype.card (SubspaceOfDim F n (k + 1)) := by
      omega
    have hsub : finrank ℝ (eigenspaceS F n m (k + 1)) =
        Fintype.card (SubspaceOfDim F n (k + 1)) - Fintype.card (SubspaceOfDim F n k) := by
      omega
    rw [hsub, Nat.cast_sub hle, fintype_card_subspaceOfDim F, fintype_card_subspaceOfDim F]
    have heq : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    rw [heq]

/-- **Positivity of `dim S_k`** for `2 * m ≤ n` and `k ≤ m`: every eigenspace `S_k` is
nontrivial. -/
theorem finrank_eigenspaceS_pos [Finite F] {n m k : ℕ}
    (hm : 2 * m ≤ n) (hk : k ≤ m) :
    0 < finrank ℝ (eigenspaceS F n m k) := by
  let := Fintype.ofFinite F
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hR : (0 : ℝ) < (finrank ℝ (eigenspaceS F n m k) : ℝ) := by
    rw [finrank_eigenspaceS F hm hk]
    cases k with
    | zero =>
      rw [Nat.cast_zero, qBinom_zero_right _ (by omega), qBinom_of_neg_right _ _ (by omega),
        sub_zero]
      exact zero_lt_one
    | succ k =>
      rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, qBinom_nat_succ_right hq (by omega)]
      have hpos : 0 < qBinom (Fintype.card F) n k := qBinom_pos hq (by omega) (by omega)
      have hgt1 : 1 < ((Fintype.card F : ℝ) ^ (n - k) - 1) /
          ((Fintype.card F : ℝ) ^ (k + 1) - 1) := by
        rw [one_lt_div (sub_pos.mpr (one_lt_pow₀ hq (by omega)))]
        have : (Fintype.card F : ℝ) ^ (k + 1) < (Fintype.card F : ℝ) ^ (n - k) :=
          pow_lt_pow_right₀ hq (by omega)
        linarith
      nlinarith
  exact_mod_cast hR

/-- **Eigenspace action for asymmetric products** (`claim:eigens` and `claim:singulars`,
`ff-rank.tex:4716, 4817`): for `m + ℓ ≤ n`, `m ≤ ℓ`, `k ≤ m`, and `v ∈ S_k`,
`J_φ^{n, m, ℓ} J_φ^{n, ℓ, m} v = (Λ_φ^{n, m, ℓ}(k) * Λ_φ^{n, ℓ, m}(k)) • v`. -/
theorem subspaceLinMat_mul_transpose_eigenvector [Fintype F] {n m ℓ k : ℕ}
    [Fintype (SubspaceOfDim F n m)] [Fintype (SubspaceOfDim F n ℓ)]
    (hmn : m + ℓ ≤ n) (hmℓ : m ≤ ℓ) (hk : k ≤ m) (φ : ℤ → ℝ)
    {v : EuclideanSpace ℝ (SubspaceOfDim F n m)} (hv : v ∈ eigenspaceS F n m k) :
    ((subspaceLinMat F n m ℓ φ) * (subspaceLinMat F n m ℓ φ)ᵀ).toEuclideanLin v =
      (subspaceLambdaPhi (Fintype.card F) n m ℓ φ k *
        subspaceLambdaPhi (Fintype.card F) n ℓ m φ k) • v := by
  classical
  rw [subspaceLinMat_transpose]
  cases k with
  | zero =>
    rw [eigenspaceS, Submodule.mem_span_singleton] at hv
    obtain ⟨c, rfl⟩ := hv
    ext A
    simp only [map_smul, toEuclideanLin_apply_ofLp, PiLp.smul_apply, smul_eq_mul,
      ← Matrix.mulVec_mulVec]
    have h1 : subspaceLinMat F n ℓ m φ *ᵥ (fun _ ↦ (1 : ℝ)) =
        subspaceLambdaPhi (Fintype.card F) n ℓ m φ 0 • (fun _ ↦ (1 : ℝ)) :=
      subspaceLinMat_mulVec_ones F φ
    have h2 : subspaceLinMat F n m ℓ φ *ᵥ (fun _ ↦ (1 : ℝ)) =
        subspaceLambdaPhi (Fintype.card F) n m ℓ φ 0 • (fun _ ↦ (1 : ℝ)) :=
      subspaceLinMat_mulVec_ones F φ
    change c * (subspaceLinMat F n m ℓ φ *ᵥ (subspaceLinMat F n ℓ m φ *ᵥ (fun _ ↦ (1 : ℝ)))) A = _
    rw [h1, Matrix.mulVec_smul, h2]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  | succ k =>
    let := subspaceFintype F n k
    let := subspaceFintype F n (k + 1)
    rw [eigenspaceS, Submodule.mem_map] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    have hxker : subspaceMat F n k (k + 1) k *ᵥ x.ofLp = 0 := by
      ext A
      have h := congrFun (congrArg WithLp.ofLp (LinearMap.mem_ker.mp hx)) A
      simpa [toEuclideanLin_apply_ofLp] using h
    ext A
    simp only [toEuclideanLin_apply_ofLp, ← Matrix.mulVec_mulVec, PiLp.smul_apply, smul_eq_mul]
    trans (subspaceLinMat F n m ℓ φ *ᵥ
      (subspaceLinMat F n ℓ m φ *ᵥ
        (subspaceMat F n m (k + 1) (k + 1) *ᵥ x.ofLp))) A
    · congr 2
    have h1 := subspaceLinMat_mul_mulVec_of_mem_ker F (n := n) (m := ℓ) (ℓ := m) (k := k + 1)
      (by omega) (by omega) (by omega) hk φ hxker
    have h2 := subspaceLinMat_mul_mulVec_of_mem_ker F (n := n) (m := m) (ℓ := ℓ) (k := k + 1)
      hmn (by omega) hk (by omega) φ hxker
    rw [h1, Matrix.mulVec_smul, h2]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- **Eigenspace property for symmetric subspace matrices** (`claim:eigens`, `ff-rank.tex:4716`):
for `2 * m ≤ n`, `k ≤ m`, and `v ∈ S_k`, `J_φ^{n, m, m} v = Λ_φ^{n, m, m}(k) • v`. -/
theorem subspaceLinMat_symm_eigenvector [Fintype F] {n m k : ℕ}
    [Fintype (SubspaceOfDim F n m)]
    (hm : 2 * m ≤ n) (hk : k ≤ m) (φ : ℤ → ℝ)
    {v : EuclideanSpace ℝ (SubspaceOfDim F n m)} (hv : v ∈ eigenspaceS F n m k) :
    (subspaceLinMat F n m m φ).toEuclideanLin v =
      subspaceLambdaPhi (Fintype.card F) n m m φ k • v := by
  classical
  cases k with
  | zero =>
    rw [eigenspaceS, Submodule.mem_span_singleton] at hv
    obtain ⟨c, rfl⟩ := hv
    ext A
    simp only [map_smul, toEuclideanLin_apply_ofLp, PiLp.smul_apply, smul_eq_mul]
    have h := congrFun (subspaceLinMat_mulVec_ones F (n := n) (m := m) (ℓ := m) φ) A
    change c * (subspaceLinMat F n m m φ *ᵥ (fun _ ↦ (1 : ℝ))) A = _
    rw [h]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  | succ k =>
    let := subspaceFintype F n k
    let := subspaceFintype F n (k + 1)
    rw [eigenspaceS, Submodule.mem_map] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    have hxker : subspaceMat F n k (k + 1) k *ᵥ x.ofLp = 0 := by
      ext A
      have h := congrFun (congrArg WithLp.ofLp (LinearMap.mem_ker.mp hx)) A
      simpa [toEuclideanLin_apply_ofLp] using h
    ext A
    simp only [toEuclideanLin_apply_ofLp, PiLp.smul_apply, smul_eq_mul]
    have h := congrFun (subspaceLinMat_mul_mulVec_of_mem_ker F (n := n) (m := m) (ℓ := m)
      (k := k + 1) (by omega) (by omega) hk hk φ hxker) A
    simpa using h

/-- **Pairwise orthogonality of `S_0, ..., S_m`** (`claim:ortho`, `ff-rank.tex:4730`):
for `2 * m ≤ n` and `k ≠ k'` with `k, k' ≤ m`, `S_k ⊥ S_{k'}`. -/
theorem eigenspaceS_orthogonal [Finite F] {n m k k' : ℕ} [Fintype (SubspaceOfDim F n m)]
    (hm : 2 * m ≤ n) (hk : k ≤ m) (hk' : k' ≤ m) (hne : k ≠ k')
    {u v : EuclideanSpace ℝ (SubspaceOfDim F n m)}
    (hu : u ∈ eigenspaceS F n m k) (hv : v ∈ eigenspaceS F n m k') :
    inner ℝ u v = 0 := by
  classical
  let := Fintype.ofFinite F
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  let δ₀ : ℤ → ℝ := fun r ↦ if r = 0 then 1 else 0
  have hsymm : (subspaceLinMat F n m m δ₀).IsSymm := subspaceLinMat_transpose F n m m δ₀
  have heig : ∀ {j : ℕ} (hj : j ≤ m) {w : EuclideanSpace ℝ (SubspaceOfDim F n m)},
      w ∈ eigenspaceS F n m j →
      subspaceLinMat F n m m δ₀ *ᵥ w.ofLp =
        subspaceLambda (Fintype.card F) n m m 0 j • w.ofLp := fun {j} hj {w} hw ↦ by
    have h := subspaceLinMat_symm_eigenvector F hm hj δ₀ hw
    have hlam : subspaceLambdaPhi (Fintype.card F) n m m δ₀ j =
        subspaceLambda (Fintype.card F) n m m 0 j := by
      unfold subspaceLambdaPhi
      rw [Finset.sum_eq_single 0]
      · simp [δ₀]
      · intro r _ hr0; simp [δ₀, hr0]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    rw [hlam] at h
    ext A; simpa [toEuclideanLin_apply_ofLp] using congrFun (congrArg WithLp.ofLp h) A
  have hlam_ne : subspaceLambda (Fintype.card F) n m m 0 k ≠
      subspaceLambda (Fintype.card F) n m m 0 k' := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · intro heq; have h1 := subspaceLambda_zero_strictAnti hq hlt hk' hm
      rw [heq] at h1; exact lt_irrefl _ h1
    · intro heq; have h1 := subspaceLambda_zero_strictAnti hq hgt hk hm
      rw [heq] at h1; exact lt_irrefl _ h1
  have hdot := dotProduct_eq_zero_of_isSymm_eigenvectors hsymm (heig hk hu) (heig hk' hv) hlam_ne
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simpa using hdot

/-- Concatenated orthonormal eigenbasis of `EuclideanSpace ℝ (SubspaceOfDim F n m)` built from
`S_0, ..., S_m` for `2 * m ≤ n`. -/
noncomputable def subspaceEigenbasis [Finite F] {n m : ℕ} [Fintype (SubspaceOfDim F n m)]
    (hm : 2 * m ≤ n) :
    OrthonormalBasis (Σ k : Fin (m + 1), Fin (finrank ℝ (eigenspaceS F n m k.1))) ℝ
      (EuclideanSpace ℝ (SubspaceOfDim F n m)) := by
  let := Fintype.ofFinite F
  let b (k : Fin (m + 1)) := stdOrthonormalBasis ℝ (eigenspaceS F n m k.1)
  let v : (Σ k : Fin (m + 1), Fin (finrank ℝ (eigenspaceS F n m k.1))) →
      EuclideanSpace ℝ (SubspaceOfDim F n m) := fun p ↦ (b p.1 p.2 : EuclideanSpace ℝ _)
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
    by_cases hk : k₁ = k₂
    · subst hk
      have h := orthonormal_iff_ite.mp (b k₁).orthonormal i₁ i₂
      simpa [v] using h
    · have hne : (⟨k₁, i₁⟩ : Σ k : Fin (m + 1), Fin (finrank ℝ (eigenspaceS F n m k.1))) ≠
          ⟨k₂, i₂⟩ := fun h ↦ hk (congrArg Sigma.fst h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      exact eigenspaceS_orthogonal F hm (Nat.lt_succ_iff.mp k₁.2) (Nat.lt_succ_iff.mp k₂.2)
        (fun h ↦ hk (Fin.ext h)) (b k₁ i₁).2 (b k₂ i₂).2
  have hcard : Fintype.card (Σ k : Fin (m + 1), Fin (finrank ℝ (eigenspaceS F n m k.1))) =
      finrank ℝ (EuclideanSpace ℝ (SubspaceOfDim F n m)) := by
    rw [Fintype.card_sigma, finrank_euclideanSpace]
    have hR : ((∑ k : Fin (m + 1), Fintype.card (Fin (finrank ℝ (eigenspaceS F n m k.1))) : ℕ) :
        ℝ) = (Fintype.card (SubspaceOfDim F n m) : ℝ) := by
      simp only [Fintype.card_fin, Nat.cast_sum]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ (finrank ℝ (eigenspaceS F n m k) : ℝ))]
      have hsum : ∑ k ∈ Finset.range (m + 1), (finrank ℝ (eigenspaceS F n m k) : ℝ) =
          ∑ k ∈ Finset.range (m + 1),
            (qBinom (Fintype.card F) n k - qBinom (Fintype.card F) n ((k : ℤ) - 1)) :=
        Finset.sum_congr rfl fun k hk ↦
          finrank_eigenspaceS F hm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      rw [hsum, fintype_card_subspaceOfDim F]
      have htele : ∀ t : ℕ,
          ∑ k ∈ Finset.range (t + 1),
            (qBinom (Fintype.card F) n k - qBinom (Fintype.card F) n ((k : ℤ) - 1)) =
          qBinom (Fintype.card F) n t := by
        intro t
        induction t with
        | zero =>
          simp [qBinom_of_neg_right]
        | succ t ih =>
          rw [Finset.sum_range_succ, ih, show ((t + 1 : ℕ) : ℤ) - 1 = (t : ℤ) by omega]
          ring
      exact htele m
    exact_mod_cast hR
  have : Nonempty (Σ k : Fin (m + 1), Fin (finrank ℝ (eigenspaceS F n m k.1))) :=
    ⟨⟨⟨0, Nat.zero_lt_succ m⟩, ⟨0, finrank_eigenspaceS_pos F hm (Nat.zero_le m)⟩⟩⟩
  exact (basisOfLinearIndependentOfCardEqFinrank hv_orth.linearIndependent hcard).toOrthonormalBasis
    (by simpa using hv_orth)

/-- Every basis vector `subspaceEigenbasis F hm ⟨k, i⟩` belongs to `eigenspaceS F n m k.1`. -/
theorem subspaceEigenbasis_mem [Finite F] {n m : ℕ} [Fintype (SubspaceOfDim F n m)] (hm : 2 * m ≤ n)
    (k : Fin (m + 1)) (i : Fin (finrank ℝ (eigenspaceS F n m k.1))) :
    subspaceEigenbasis F hm ⟨k, i⟩ ∈ eigenspaceS F n m k.1 := by
  unfold subspaceEigenbasis
  simp only [Basis.coe_toOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  exact (stdOrthonormalBasis ℝ (eigenspaceS F n m k.1) i).2

/-- **Eigenvalues of symmetric subspace matrices** (`thm:J-eigenvalues-sparse` (1),
`ff-rank.tex:4662`): for `2 * m ≤ n`, `subspaceEigenbasis F hm` is an orthonormal eigenbasis of
`J_φ^{n, m, m}` with eigenvalue `Λ_φ^{n, m, m}(k)` on the `k`-th block of dimension
`\binom{n}{k}_q - \binom{n}{k - 1}_q`. -/
theorem subspaceLinMat_symm_eigenbasis [Fintype F] {n m : ℕ}
    [Fintype (SubspaceOfDim F n m)]
    (hm : 2 * m ≤ n) (φ : ℤ → ℝ)
    (k : Fin (m + 1)) (i : Fin (finrank ℝ (eigenspaceS F n m k.1))) :
    (subspaceLinMat F n m m φ).toEuclideanLin (subspaceEigenbasis F hm ⟨k, i⟩) =
      subspaceLambdaPhi (Fintype.card F) n m m φ k.1 • subspaceEigenbasis F hm ⟨k, i⟩ :=
  subspaceLinMat_symm_eigenvector F hm (Nat.lt_succ_iff.mp k.2) φ
    (subspaceEigenbasis_mem F hm k i)

/-- Linear isometry induced on Euclidean space by a bijection `e : α ≃ β`. -/
private noncomputable def equivEuclideanIso {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    EuclideanSpace ℝ α ≃ₗᵢ[ℝ] EuclideanSpace ℝ β :=
  let L : EuclideanSpace ℝ α ≃ₗ[ℝ] EuclideanSpace ℝ β :=
    (EuclideanSpace.equiv α ℝ).toLinearEquiv.trans
      ((LinearEquiv.piCongrLeft' ℝ (fun _ ↦ ℝ) e).trans
        (EuclideanSpace.equiv β ℝ).symm.toLinearEquiv)
  { toLinearEquiv := L
    norm_map' := fun v ↦ by
      have hsq : ‖L v‖ ^ 2 = ‖v‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq]
        exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

private theorem equivEuclideanIso_apply {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (v : EuclideanSpace ℝ α) (b : β) :
    (equivEuclideanIso e v).ofLp b = v.ofLp (e.symm b) :=
  rfl

/-- **Eigenvalues of symmetric subspace matrices for `m ≥ n / 2`** (`thm:J-eigenvalues-sparse` (2),
`ff-rank.tex:4666`): obtained via `orthCompEquiv`, with eigenvalue `Λ_ψ^{n, n-m, n-m}(k)`
(`ψ(t) = φ(t + 2m - n)`) and multiplicity `\binom{n}{k}_q - \binom{n}{k - 1}_q`. -/
theorem exists_orthonormalBasis_subspaceLinMat_symm_large [Fintype F] {n m : ℕ}
    [Fintype (SubspaceOfDim F n m)]
    (hmn : m ≤ n) (hm : n ≤ 2 * m) (φ : ℤ → ℝ) :
    let := subspaceFintype F n (n - m)
    ∃ e : OrthonormalBasis
        (Σ k : Fin (n - m + 1), Fin (finrank ℝ (eigenspaceS F n (n - m) k.1))) ℝ
        (EuclideanSpace ℝ (SubspaceOfDim F n m)),
      ∀ k i, (subspaceLinMat F n m m φ).toEuclideanLin (e ⟨k, i⟩) =
        subspaceLambdaPhi (Fintype.card F) n (n - m) (n - m)
          (fun t ↦ φ (t + 2 * m - n)) k.1 • e ⟨k, i⟩ := by
  classical
  let := subspaceFintype F n (n - m)
  have hm' : 2 * (n - m) ≤ n := by omega
  let e' := subspaceEigenbasis F (n := n) (m := n - m) hm'
  let iso := equivEuclideanIso (orthCompEquiv (F := F) hmn).symm
  refine ⟨e'.map iso, fun k i ↦ ?_⟩
  ext S
  have heig := subspaceLinMat_symm_eigenbasis F hm' (fun t ↦ φ (t + 2 * m - n)) k i
  have hS := congrFun (congrArg WithLp.ofLp heig) (orthCompEquiv hmn S)
  have hmat : ∀ T : SubspaceOfDim F n m,
      subspaceLinMat F n m m φ S T =
      subspaceLinMat F n (n - m) (n - m) (fun t ↦ φ (t + 2 * m - n))
        (orthCompEquiv hmn S) (orthCompEquiv hmn T) := fun T ↦ by
    have h := subspaceLinMat_orthComp_eq F hmn hmn φ S T
    simpa [two_mul, add_assoc] using h
  simp only [OrthonormalBasis.map_apply, toEuclideanLin_apply_ofLp, Matrix.mulVec, dotProduct,
    PiLp.smul_apply, smul_eq_mul, iso, equivEuclideanIso_apply, Equiv.symm_symm] at hS ⊢
  rw [← hS]
  exact Fintype.sum_equiv (orthCompEquiv hmn) _ _ fun T ↦ by
    rw [hmat T]

/-- **Eigenbasis of `J_φ^{n, m, ℓ} (J_φ^{n, m, ℓ})ᵀ`** (`thm:J-singular-values`,
`ff-rank.tex:4760`): for `m + ℓ ≤ n` and `m ≤ ℓ`, `subspaceEigenbasis F hm` diagonalizes
`J_φ J_φᵀ` with eigenvalues `Λ_φ^{n, m, ℓ}(k) * Λ_φ^{n, ℓ, m}(k) ≥ 0`. -/
theorem subspaceLinMat_mul_transpose_eigenbasis [Fintype F] {n m ℓ : ℕ}
    [Fintype (SubspaceOfDim F n m)] [Fintype (SubspaceOfDim F n ℓ)]
    (hmn : m + ℓ ≤ n) (hmℓ : m ≤ ℓ) (φ : ℤ → ℝ)
    (k : Fin (m + 1)) (i : Fin (finrank ℝ (eigenspaceS F n m k.1))) :
    ((subspaceLinMat F n m ℓ φ) * (subspaceLinMat F n m ℓ φ)ᵀ).toEuclideanLin
        (subspaceEigenbasis F (by omega) ⟨k, i⟩) =
      (subspaceLambdaPhi (Fintype.card F) n m ℓ φ k.1 *
        subspaceLambdaPhi (Fintype.card F) n ℓ m φ k.1) •
        subspaceEigenbasis F (by omega) ⟨k, i⟩ :=
  subspaceLinMat_mul_transpose_eigenvector F hmn hmℓ (Nat.lt_succ_iff.mp k.2) φ
    (subspaceEigenbasis_mem F (by omega) k i)

/-- **Nonnegativity of `Λ_φ^{n, m, ℓ}(k) * Λ_φ^{n, ℓ, m}(k)`** for `m + ℓ ≤ n` and
`k ≤ min m ℓ`. -/
theorem subspaceLambdaPhi_mul_nonneg [Fintype F] {n m ℓ k : ℕ}
    (hmn : m + ℓ ≤ n) (hk : k ≤ min m ℓ) (φ : ℤ → ℝ) :
    0 ≤ subspaceLambdaPhi (Fintype.card F) n m ℓ φ k *
      subspaceLambdaPhi (Fintype.card F) n ℓ m φ k := by
  classical
  suffices h : ∀ (m' ℓ' : ℕ), m' + ℓ' ≤ n → m' ≤ ℓ' → k ≤ m' →
      0 ≤ subspaceLambdaPhi (Fintype.card F) n m' ℓ' φ k *
        subspaceLambdaPhi (Fintype.card F) n ℓ' m' φ k by
    rcases le_total m ℓ with hmℓ | hℓm
    · exact h m ℓ hmn hmℓ (hk.trans (min_le_left _ _))
    · rw [mul_comm]
      exact h ℓ m (by omega) hℓm (hk.trans (min_le_right _ _))
  intro m' ℓ' hmn' hmℓ' hkm'
  let := subspaceFintype F n m'
  let := subspaceFintype F n ℓ'
  have hpos := finrank_eigenspaceS_pos F (n := n) (m := m') (k := k) (by omega) hkm'
  let v := subspaceEigenbasis F (n := n) (m := m') (by omega) ⟨⟨k, by omega⟩, ⟨0, hpos⟩⟩
  have hnorm1 : ‖v‖ = 1 := (subspaceEigenbasis F (by omega)).orthonormal.1 _
  have heig := subspaceLinMat_mul_transpose_eigenbasis F hmn' hmℓ' φ ⟨k, by omega⟩ ⟨0, hpos⟩
  have hinner :
      inner ℝ v (((subspaceLinMat F n m' ℓ' φ) * (subspaceLinMat F n m' ℓ' φ)ᵀ).toEuclideanLin v) =
        ‖(subspaceLinMat F n m' ℓ' φ)ᵀ.toEuclideanLin v‖ ^ 2 := by
    rw [toEuclideanLin_mul_eq, LinearMap.comp_apply]
    have hadj : (subspaceLinMat F n m' ℓ' φ).toEuclideanLin =
        LinearMap.adjoint (subspaceLinMat F n m' ℓ' φ)ᵀ.toEuclideanLin := by
      have := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (subspaceLinMat F n m' ℓ' φ)ᵀ
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
    rw [hadj, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, hnorm1, one_pow, mul_one] at hinner
  rw [hinner]
  exact sq_nonneg _

/-- **Spectral norm upper bound for `J_φ^{n, m, ℓ}`** (`thm:J-singular-values` (1),
`ff-rank.tex:4764`): for `m + ℓ ≤ n`,
`‖J_φ^{n, m, ℓ}‖ ≤ C` whenever `√(Λ_φ^{n, m, ℓ}(k) * Λ_φ^{n, ℓ, m}(k)) ≤ C` for all
`0 ≤ k ≤ min m ℓ`. -/
theorem specNorm_subspaceLinMat_le [Fintype F] {n m ℓ : ℕ}
    [Fintype (SubspaceOfDim F n m)] [Fintype (SubspaceOfDim F n ℓ)]
    [DecidableEq (SubspaceOfDim F n ℓ)]
    (hmn : m + ℓ ≤ n) (φ : ℤ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ k ≤ min m ℓ,
      √(subspaceLambdaPhi (Fintype.card F) n m ℓ φ k *
        subspaceLambdaPhi (Fintype.card F) n ℓ m φ k) ≤ C) :
    specNorm (subspaceLinMat F n m ℓ φ) ≤ C := by
  classical
  have hsymm_case : ∀ (m' ℓ' : ℕ) [Fintype (SubspaceOfDim F n m')] [Fintype (SubspaceOfDim F n ℓ')]
      [DecidableEq (SubspaceOfDim F n m')],
      m' + ℓ' ≤ n → m' ≤ ℓ' →
      (∀ k ≤ m', √(subspaceLambdaPhi (Fintype.card F) n m' ℓ' φ k *
        subspaceLambdaPhi (Fintype.card F) n ℓ' m' φ k) ≤ C) →
      specNorm (subspaceLinMat F n m' ℓ' φ)ᵀ ≤ C := by
    intro m' ℓ' _ _ _ hmn' hmℓ' hbd
    refine specNorm_le_of_forall _ hC fun v ↦ ?_
    let e := subspaceEigenbasis F (n := n) (m := m') (by omega)
    have hv : v = ∑ p, inner ℝ (e p) v • e p := (e.sum_repr' v).symm
    have hsq : ‖(subspaceLinMat F n m' ℓ' φ)ᵀ.toEuclideanLin v‖ ^ 2 =
        ∑ p, (subspaceLambdaPhi (Fintype.card F) n m' ℓ' φ p.1.1 *
          subspaceLambdaPhi (Fintype.card F) n ℓ' m' φ p.1.1) * (inner ℝ (e p) v) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right]
      have hadj : LinearMap.adjoint (subspaceLinMat F n m' ℓ' φ)ᵀ.toEuclideanLin =
          (subspaceLinMat F n m' ℓ' φ).toEuclideanLin := by
        have := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (subspaceLinMat F n m' ℓ' φ)ᵀ
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this.symm
      rw [hadj, ← LinearMap.comp_apply, ← toEuclideanLin_mul_eq]
      have hMv : ((subspaceLinMat F n m' ℓ' φ) * (subspaceLinMat F n m' ℓ' φ)ᵀ).toEuclideanLin v =
          ∑ p, (inner ℝ (e p) v *
            (subspaceLambdaPhi (Fintype.card F) n m' ℓ' φ p.1.1 *
              subspaceLambdaPhi (Fintype.card F) n ℓ' m' φ p.1.1)) • e p := by
        conv_lhs => rw [hv]
        rw [map_sum]
        refine Finset.sum_congr rfl fun ⟨k, i⟩ _ ↦ ?_
        have heig : ((subspaceLinMat F n m' ℓ' φ) * (subspaceLinMat F n m' ℓ' φ)ᵀ).toEuclideanLin
            (e ⟨k, i⟩) =
            (subspaceLambdaPhi (Fintype.card F) n m' ℓ' φ k.1 *
              subspaceLambdaPhi (Fintype.card F) n ℓ' m' φ k.1) • e ⟨k, i⟩ := by
          convert subspaceLinMat_mul_transpose_eigenbasis F hmn' hmℓ' φ k i
        rw [map_smul, heig, smul_smul]
      rw [hMv, inner_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [inner_smul_right, real_inner_comm]
      ring
    have hle : ‖(subspaceLinMat F n m' ℓ' φ)ᵀ.toEuclideanLin v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
      rw [hsq, mul_pow, ← e.sum_sq_norm_inner_right v, Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have hkp : p.1.1 ≤ m' := Nat.lt_succ_iff.mp p.1.2
      have hnn := subspaceLambdaPhi_mul_nonneg F (k := p.1.1) hmn' (by omega) φ
      have hleC : subspaceLambdaPhi (Fintype.card F) n m' ℓ' φ p.1.1 *
          subspaceLambdaPhi (Fintype.card F) n ℓ' m' φ p.1.1 ≤ C ^ 2 := by
        have h1 := hbd p.1.1 hkp
        have hsq_nn := Real.sqrt_nonneg
          (subspaceLambdaPhi (Fintype.card F) n m' ℓ' φ p.1.1 *
            subspaceLambdaPhi (Fintype.card F) n ℓ' m' φ p.1.1)
        have h2 := sq_le_sq' (by linarith) h1
        rwa [Real.sq_sqrt hnn] at h2
      rw [Real.norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_right hleC (sq_nonneg _)
    exact le_of_sq_le_sq hle (mul_nonneg hC (norm_nonneg v))
  rcases le_total m ℓ with hmℓ | hℓm
  · have hadj : specNorm (subspaceLinMat F n m ℓ φ) = specNorm (subspaceLinMat F n m ℓ φ)ᵀ := by
      rw [specNorm_eq_singularValue_zero, specNorm_eq_singularValue_zero]
      have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (subspaceLinMat F n m ℓ φ)
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
      rw [h, LinearMap.singularValues_adjoint]
    rw [hadj]
    exact hsymm_case m ℓ hmn hmℓ fun k hk ↦ hbound k (by omega)
  · rw [← subspaceLinMat_transpose]
    refine hsymm_case ℓ m (by omega) hℓm fun k hk ↦ ?_
    rw [mul_comm]
    exact hbound k (by omega)

/-- **Exact singular values of `J_φ^{n, m, ℓ}`** (`thm:J-singular-values` (1),
`ff-rank.tex:4764`): for `m + ℓ ≤ n`, the singular values of `J_φ^{n, m, ℓ}` equal the sorted
list of `√(Λ_φ^{n, m, ℓ}(k) * Λ_φ^{n, ℓ, m}(k))` with multiplicity
`finrank ℝ (eigenspaceS F n (min m ℓ) k) = \binom{n}{k}_q - \binom{n}{k - 1}_q`
for `k = 0, ..., min m ℓ`. -/
theorem subspaceLinMat_singularValues_eq [Fintype F] {n m ℓ : ℕ}
    [Fintype (SubspaceOfDim F n m)] [Fintype (SubspaceOfDim F n ℓ)]
    (hmn : m + ℓ ≤ n) (φ : ℤ → ℝ) :
    let := subspaceFintype F n (min m ℓ)
    ∃ π : Fin (Fintype.card (SubspaceOfDim F n (min m ℓ))) ≃
        (Σ k : Fin (min m ℓ + 1), Fin (finrank ℝ (eigenspaceS F n (min m ℓ) k.1))),
      ∀ i : Fin (Fintype.card (SubspaceOfDim F n (min m ℓ))),
        (subspaceLinMat F n m ℓ φ).toEuclideanLin.singularValues i.1 =
          √(subspaceLambdaPhi (Fintype.card F) n m ℓ φ (π i).1.1 *
            subspaceLambdaPhi (Fintype.card F) n ℓ m φ (π i).1.1) := by
  classical
  have hcase : ∀ (m' ℓ' : ℕ) [Fintype (SubspaceOfDim F n m')] [Fintype (SubspaceOfDim F n ℓ')],
      m' + ℓ' ≤ n → m' ≤ ℓ' →
      ∃ π : Fin (Fintype.card (SubspaceOfDim F n m')) ≃
          (Σ k : Fin (m' + 1), Fin (finrank ℝ (eigenspaceS F n m' k.1))),
        ∀ i : Fin (Fintype.card (SubspaceOfDim F n m')),
          (subspaceLinMat F n m' ℓ' φ)ᵀ.toEuclideanLin.singularValues i.1 =
            √(subspaceLambdaPhi (Fintype.card F) n m' ℓ' φ (π i).1.1 *
              subspaceLambdaPhi (Fintype.card F) n ℓ' m' φ (π i).1.1) := by
    intro m' ℓ' _ _ hmn' hmℓ'
    let e := subspaceEigenbasis F (n := n) (m := m') (by omega)
    let I := Σ k : Fin (m' + 1), Fin (finrank ℝ (eigenspaceS F n m' k.1))
    let μ : I → ℝ := fun p ↦
      subspaceLambdaPhi (Fintype.card F) n m' ℓ' φ p.1.1 *
        subspaceLambdaPhi (Fintype.card F) n ℓ' m' φ p.1.1
    have hcard : Fintype.card I = Fintype.card (SubspaceOfDim F n m') := by
      have h1 := Module.finrank_eq_card_basis e.toBasis
      rw [finrank_euclideanSpace] at h1
      exact h1.symm
    let e0 : Fin (Fintype.card (SubspaceOfDim F n m')) ≃ I :=
      (finCongr hcard.symm).trans (Fintype.equivFin I).symm
    let f : Fin (Fintype.card (SubspaceOfDim F n m')) → OrderDual ℝ :=
      fun i ↦ OrderDual.toDual (μ (e0 i))
    let π : Fin (Fintype.card (SubspaceOfDim F n m')) ≃ I := (Tuple.sort f).trans e0
    have hanti : Antitone fun i ↦ μ (π i) := fun i j hij ↦ Tuple.monotone_sort f hij
    let b' : OrthonormalBasis (Fin (finrank ℝ (EuclideanSpace ℝ (SubspaceOfDim F n m')))) ℝ
        (EuclideanSpace ℝ (SubspaceOfDim F n m')) :=
      e.reindex (π.symm.trans (finCongr finrank_euclideanSpace.symm))
    have heig : ∀ i : Fin (finrank ℝ (EuclideanSpace ℝ (SubspaceOfDim F n m'))),
        (LinearMap.adjoint (subspaceLinMat F n m' ℓ' φ)ᵀ.toEuclideanLin ∘ₗ
          (subspaceLinMat F n m' ℓ' φ)ᵀ.toEuclideanLin) (b' i) =
        μ (π (finCongr finrank_euclideanSpace i)) • b' i := by
      intro i
      have hadj : LinearMap.adjoint (subspaceLinMat F n m' ℓ' φ)ᵀ.toEuclideanLin =
          (subspaceLinMat F n m' ℓ' φ).toEuclideanLin := by
        have := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (subspaceLinMat F n m' ℓ' φ)ᵀ
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this.symm
      rw [hadj, ← toEuclideanLin_mul_eq]
      have hb : b' i = e (π (finCongr finrank_euclideanSpace i)) := by
        simp [b', OrthonormalBasis.reindex_apply]
      rw [hb]
      exact subspaceLinMat_mul_transpose_eigenbasis F hmn' hmℓ' φ
        (π (finCongr finrank_euclideanSpace i)).1 (π (finCongr finrank_euclideanSpace i)).2
    refine ⟨π, fun i ↦ ?_⟩
    let i' : Fin (finrank ℝ (EuclideanSpace ℝ (SubspaceOfDim F n m'))) :=
      finCongr finrank_euclideanSpace.symm i
    have hsq := (subspaceLinMat F n m' ℓ' φ)ᵀ.toEuclideanLin
      |>.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
        b' (fun a b hab ↦ hanti (by simpa using hab)) heig i'
    have hnn := subspaceLambdaPhi_mul_nonneg F (k := (π i).1.1) hmn'
      (by have := (π i).1.2; omega) φ
    have hi_eq : (finCongr finrank_euclideanSpace i') = i := by simp [i']
    rw [hi_eq] at hsq
    have hsv_nn := (subspaceLinMat F n m' ℓ' φ)ᵀ.toEuclideanLin.singularValues_nonneg i.1
    calc (subspaceLinMat F n m' ℓ' φ)ᵀ.toEuclideanLin.singularValues i.1
        = √((subspaceLinMat F n m' ℓ' φ)ᵀ.toEuclideanLin.singularValues i.1 ^ 2) :=
          (Real.sqrt_sq hsv_nn).symm
      _ = √(μ (π i)) := by simpa [i'] using congrArg Real.sqrt hsq
  have htransport : ∀ {d : ℕ} (hd : d = min m ℓ) (hinst : Fintype (SubspaceOfDim F n d)),
      (@Exists (Fin (@Fintype.card (SubspaceOfDim F n d) hinst) ≃
          (Σ k : Fin (d + 1), Fin (finrank ℝ (eigenspaceS F n d k.1)))) fun π ↦
        ∀ i : Fin (@Fintype.card (SubspaceOfDim F n d) hinst),
          (subspaceLinMat F n m ℓ φ).toEuclideanLin.singularValues i.1 =
            √(subspaceLambdaPhi (Fintype.card F) n m ℓ φ (π i).1.1 *
              subspaceLambdaPhi (Fintype.card F) n ℓ m φ (π i).1.1)) →
      let := subspaceFintype F n (min m ℓ)
      ∃ π : Fin (Fintype.card (SubspaceOfDim F n (min m ℓ))) ≃
          (Σ k : Fin (min m ℓ + 1), Fin (finrank ℝ (eigenspaceS F n (min m ℓ) k.1))),
        ∀ i : Fin (Fintype.card (SubspaceOfDim F n (min m ℓ))),
          (subspaceLinMat F n m ℓ φ).toEuclideanLin.singularValues i.1 =
            √(subspaceLambdaPhi (Fintype.card F) n m ℓ φ (π i).1.1 *
              subspaceLambdaPhi (Fintype.card F) n ℓ m φ (π i).1.1) := by
    intro d hd hinst hres; subst hd
    have hF_eq : hinst = subspaceFintype F n (min m ℓ) := Subsingleton.elim _ _
    subst hF_eq; exact hres
  rcases le_total m ℓ with hmℓ | hℓm
  · refine htransport (min_eq_left hmℓ).symm ‹Fintype (SubspaceOfDim F n m)› ?_
    obtain ⟨π, hπ⟩ := hcase m ℓ hmn hmℓ
    refine ⟨π, fun i ↦ ?_⟩
    have hadj : (subspaceLinMat F n m ℓ φ).toEuclideanLin.singularValues i.1 =
        (subspaceLinMat F n m ℓ φ)ᵀ.toEuclideanLin.singularValues i.1 := by
      have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (subspaceLinMat F n m ℓ φ)
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
      rw [h, LinearMap.singularValues_adjoint]
    rw [hadj]; exact hπ i
  · refine htransport (min_eq_right hℓm).symm ‹Fintype (SubspaceOfDim F n ℓ)› ?_
    obtain ⟨π, hπ⟩ := hcase ℓ m (by omega) hℓm
    refine ⟨π, fun i ↦ ?_⟩
    have hpi := hπ i
    rw [subspaceLinMat_transpose F n ℓ m φ, mul_comm] at hpi
    exact hpi

/-- **Singular values of `J_φ^{n, m, ℓ}` when `m + ℓ ≥ n`** (`thm:J-singular-values` (2),
`ff-rank.tex:4772`): via `orthCompEquiv`, the singular values of `J_φ^{n, m, ℓ}` coincide with
those of `J_ψ^{n, n - m, n - ℓ}` where `ψ(t) = φ(t + m + ℓ - n)`. -/
theorem subspaceLinMat_singularValues_eq_large [Fintype F] {n m ℓ : ℕ}
    [Fintype (SubspaceOfDim F n m)] [Fintype (SubspaceOfDim F n ℓ)]
    (hm : m ≤ n) (hℓ : ℓ ≤ n) (hge : n ≤ m + ℓ) (φ : ℤ → ℝ) :
    let := subspaceFintype F n (min (n - m) (n - ℓ))
    ∃ π : Fin (Fintype.card (SubspaceOfDim F n (min (n - m) (n - ℓ)))) ≃
        (Σ k : Fin (min (n - m) (n - ℓ) + 1),
          Fin (finrank ℝ (eigenspaceS F n (min (n - m) (n - ℓ)) k.1))),
      ∀ i : Fin (Fintype.card (SubspaceOfDim F n (min (n - m) (n - ℓ)))),
        (subspaceLinMat F n m ℓ φ).toEuclideanLin.singularValues i.1 =
          √(subspaceLambdaPhi (Fintype.card F) n (n - m) (n - ℓ)
              (fun t ↦ φ (t + m + ℓ - n)) (π i).1.1 *
            subspaceLambdaPhi (Fintype.card F) n (n - ℓ) (n - m)
              (fun t ↦ φ (t + m + ℓ - n)) (π i).1.1) := by
  classical
  let := subspaceFintype F n (n - m); let := subspaceFintype F n (n - ℓ)
  let isoL := equivEuclideanIso (orthCompEquiv (F := F) hm).symm
  let isoR := equivEuclideanIso (orthCompEquiv (F := F) hℓ)
  have hcomp :
      (subspaceLinMat F n m ℓ φ).toEuclideanLin =
        isoL.toLinearIsometry.toLinearMap ∘ₗ
          ((subspaceLinMat F n (n - m) (n - ℓ) (fun t ↦ φ (t + m + ℓ - n))).toEuclideanLin ∘ₗ
            isoR.toLinearIsometry.toLinearMap) := by
    apply LinearMap.ext; intro v; ext S
    simp only [LinearMap.comp_apply, toEuclideanLin_apply_ofLp, Matrix.mulVec, dotProduct]
    change ∑ T : SubspaceOfDim F n ℓ, subspaceLinMat F n m ℓ φ S T * v.ofLp T =
      ∑ T' : SubspaceOfDim F n (n - ℓ),
        subspaceLinMat F n (n - m) (n - ℓ) (fun t ↦ φ (t + m + ℓ - n))
          (orthCompEquiv hm S) T' * v.ofLp ((orthCompEquiv hℓ).symm T')
    exact Fintype.sum_equiv (orthCompEquiv hℓ) _ _ fun T ↦ by
      rw [subspaceLinMat_orthComp_eq F hm hℓ φ S T, Equiv.symm_apply_apply]
  have hsv_eq :
      (subspaceLinMat F n m ℓ φ).toEuclideanLin.singularValues =
        (subspaceLinMat F n (n - m) (n - ℓ)
          (fun t ↦ φ (t + m + ℓ - n))).toEuclideanLin.singularValues := by
    rw [hcomp, LinearMap.singularValues_linearIsometry_comp, ← LinearMap.singularValues_adjoint,
      LinearMap.adjoint_comp]
    have hisoR_adj : LinearMap.adjoint isoR.toLinearIsometry.toLinearMap =
        isoR.symm.toLinearIsometry.toLinearMap := by
      apply LinearMap.ext; intro u; apply ext_inner_left ℝ; intro v
      rw [LinearMap.adjoint_inner_right]; simpa using isoR.inner_map_map v (isoR.symm u)
    rw [hisoR_adj, LinearMap.singularValues_linearIsometry_comp, LinearMap.singularValues_adjoint]
  obtain ⟨π, hπ⟩ := subspaceLinMat_singularValues_eq F (n := n) (m := n - m) (ℓ := n - ℓ)
    (by omega) (fun t ↦ φ (t + m + ℓ - n))
  exact ⟨π, fun i ↦ by rw [hsv_eq]; exact hπ i⟩

end SubspaceSpectrum

end Papers.arxiv_2410_20094
