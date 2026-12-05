module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka Joshi, Helena Šmigoc, "Arbitrarily
   Finely Divisible Matrices", arXiv:2409.11125, https://arxiv.org/abs/2409.11125. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11125.Basic
public import PaperLib.Analysis.Matrix.Keldysh
public import TauCeti.LinearAlgebra.End.JordanChain.Basic
public import TauCeti.LinearAlgebra.End.JordanChain.Partition

import PaperLib.Analysis.Spectral.GelfandHille.CyclicSubspace
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Jordan Canonical Form and Direct-Sum Block Infrastructure (`arXiv:2409.11125`, Section 3.1)

Formalization of direct-sum and sigma-block-diagonal matrix calculus, Jordan block-size
multisets `jcfBlockSizes`, and the Jordan Canonical Form over `ℂ` (`exists_jcf_sigmaBlockDiagEquiv`
and `exists_jcf_nonzero_nilpotent`) used throughout Section 3 of
Priyanka Joshi and Helena Šmigoc, *Arbitrarily Finely Divisible Matrices* (`arXiv:2409.11125`),
inside `namespace Papers.arxiv_2409_11125` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `directSumMatrix`, `directSumMatrix_mul`, `directSumMatrix_pow`, `isUnit_directSumMatrix_iff`
* `sigmaBlockDiagEquiv_mul`, `sigmaBlockDiagEquiv_pow`, `isUnit_sigmaBlockDiagEquiv_iff`,
  `charpoly_jordanBlock`
* `jcfBlockSizes`, `sum_jcfBlockSizes_eq_algMult`, `finrank_ker_sub_pow_eq_sum_jcfBlockSizes`,
  `eq_jcfBlockSizes_of_finrank_ker_pow_eq`, `jcfBlockSizes_conj`,
  `jcfBlockSizes_sigmaBlockDiagEquiv`, `jcfBlockSizes_sigmaBlockDiagEquiv_jordanBlock`
* `exists_jcf_sigmaBlockDiagEquiv`, `exists_jcf_nonzero_nilpotent`

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Polynomial
open scoped Matrix

namespace Papers.arxiv_2409_11125

/-! ### 1. Direct-sum and sigma-block-diagonal matrix calculus -/

section DirectSum

/-- Two-block direct sum `X₁ ⊕ X₀` flattened onto `Fin n` via `e : Fin n₁ ⊕ Fin n₀ ≃ Fin n`. -/
def directSumMatrix {n₁ n₀ n : ℕ} {R : Type*} [Zero R]
    (X₁ : Matrix (Fin n₁) (Fin n₁) R) (X₀ : Matrix (Fin n₀) (Fin n₀) R)
    (e : Fin n₁ ⊕ Fin n₀ ≃ Fin n) : Matrix (Fin n) (Fin n) R :=
  (Matrix.fromBlocks X₁ 0 0 X₀).reindex e e

theorem directSumMatrix_def {n₁ n₀ n : ℕ} {R : Type*} [Zero R]
    (X₁ : Matrix (Fin n₁) (Fin n₁) R) (X₀ : Matrix (Fin n₀) (Fin n₀) R)
    (e : Fin n₁ ⊕ Fin n₀ ≃ Fin n) :
    directSumMatrix X₁ X₀ e = (Matrix.fromBlocks X₁ 0 0 X₀).reindex e e := rfl

@[simp] theorem directSumMatrix_apply_inl_inl {n₁ n₀ n : ℕ} {R : Type*} [Zero R]
    (X₁ : Matrix (Fin n₁) (Fin n₁) R) (X₀ : Matrix (Fin n₀) (Fin n₀) R)
    (e : Fin n₁ ⊕ Fin n₀ ≃ Fin n) (i j : Fin n₁) :
    directSumMatrix X₁ X₀ e (e (.inl i)) (e (.inl j)) = X₁ i j := by
  simp [directSumMatrix_def, reindex_apply]

@[simp] theorem directSumMatrix_apply_inr_inr {n₁ n₀ n : ℕ} {R : Type*} [Zero R]
    (X₁ : Matrix (Fin n₁) (Fin n₁) R) (X₀ : Matrix (Fin n₀) (Fin n₀) R)
    (e : Fin n₁ ⊕ Fin n₀ ≃ Fin n) (i j : Fin n₀) :
    directSumMatrix X₁ X₀ e (e (.inr i)) (e (.inr j)) = X₀ i j := by
  simp [directSumMatrix_def, reindex_apply]

@[simp] theorem directSumMatrix_apply_inl_inr {n₁ n₀ n : ℕ} {R : Type*} [Zero R]
    (X₁ : Matrix (Fin n₁) (Fin n₁) R) (X₀ : Matrix (Fin n₀) (Fin n₀) R)
    (e : Fin n₁ ⊕ Fin n₀ ≃ Fin n) (i : Fin n₁) (j : Fin n₀) :
    directSumMatrix X₁ X₀ e (e (.inl i)) (e (.inr j)) = 0 := by
  simp [directSumMatrix_def, reindex_apply]

@[simp] theorem directSumMatrix_apply_inr_inl {n₁ n₀ n : ℕ} {R : Type*} [Zero R]
    (X₁ : Matrix (Fin n₁) (Fin n₁) R) (X₀ : Matrix (Fin n₀) (Fin n₀) R)
    (e : Fin n₁ ⊕ Fin n₀ ≃ Fin n) (i : Fin n₀) (j : Fin n₁) :
    directSumMatrix X₁ X₀ e (e (.inr i)) (e (.inl j)) = 0 := by
  simp [directSumMatrix_def, reindex_apply]

@[simp] theorem directSumMatrix_zero {n₁ n₀ n : ℕ} {R : Type*} [Zero R]
    (e : Fin n₁ ⊕ Fin n₀ ≃ Fin n) :
    directSumMatrix (0 : Matrix (Fin n₁) (Fin n₁) R) (0 : Matrix (Fin n₀) (Fin n₀) R) e = 0 := by
  ext p q; obtain ⟨a, rfl⟩ := e.surjective p; obtain ⟨b, rfl⟩ := e.surjective q
  cases a <;> cases b <;> simp

@[simp] theorem directSumMatrix_one {n₁ n₀ n : ℕ} {R : Type*} [Zero R] [One R]
    (e : Fin n₁ ⊕ Fin n₀ ≃ Fin n) :
    directSumMatrix (1 : Matrix (Fin n₁) (Fin n₁) R) (1 : Matrix (Fin n₀) (Fin n₀) R) e = 1 := by
  ext p q; obtain ⟨a, rfl⟩ := e.surjective p; obtain ⟨b, rfl⟩ := e.surjective q
  cases a <;> cases b <;> simp [Matrix.one_apply]

@[simp] theorem directSumMatrix_mul {n₁ n₀ n : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (X₁ Y₁ : Matrix (Fin n₁) (Fin n₁) R) (X₀ Y₀ : Matrix (Fin n₀) (Fin n₀) R)
    (e : Fin n₁ ⊕ Fin n₀ ≃ Fin n) :
    directSumMatrix X₁ X₀ e * directSumMatrix Y₁ Y₀ e =
      directSumMatrix (X₁ * Y₁) (X₀ * Y₀) e := by
  ext p q; obtain ⟨a, rfl⟩ := e.surjective p; obtain ⟨b, rfl⟩ := e.surjective q
  rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sum_type]
  cases a <;> cases b <;> simp [Matrix.mul_apply]

@[simp] theorem directSumMatrix_pow {n₁ n₀ n : ℕ} {R : Type*} [Semiring R]
    (X₁ : Matrix (Fin n₁) (Fin n₁) R) (X₀ : Matrix (Fin n₀) (Fin n₀) R)
    (e : Fin n₁ ⊕ Fin n₀ ≃ Fin n) (k : ℕ) :
    (directSumMatrix X₁ X₀ e) ^ k = directSumMatrix (X₁ ^ k) (X₀ ^ k) e := by
  induction k with | zero => simp | succ k ih => rw [pow_succ, ih, directSumMatrix_mul]; rfl

theorem directSumMatrix_injective {n₁ n₀ n : ℕ} {R : Type*} [Zero R]
    (e : Fin n₁ ⊕ Fin n₀ ≃ Fin n) :
    Function.Injective (fun p : Matrix (Fin n₁) (Fin n₁) R × Matrix (Fin n₀) (Fin n₀) R ↦
      directSumMatrix p.1 p.2 e) := by
  rintro ⟨X₁, X₀⟩ ⟨Y₁, Y₀⟩ h; ext i j
  · simpa only [directSumMatrix_apply_inl_inl] using
      congrFun (congrFun h (e (.inl i))) (e (.inl j))
  · simpa only [directSumMatrix_apply_inr_inr] using
      congrFun (congrFun h (e (.inr i))) (e (.inr j))

theorem isUnit_directSumMatrix_iff {n₁ n₀ n : ℕ} {R : Type*} [CommRing R]
    (X₁ : Matrix (Fin n₁) (Fin n₁) R) (X₀ : Matrix (Fin n₀) (Fin n₀) R)
    (e : Fin n₁ ⊕ Fin n₀ ≃ Fin n) :
    IsUnit (directSumMatrix X₁ X₀ e) ↔ IsUnit X₁ ∧ IsUnit X₀ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
    directSumMatrix_def, det_reindex_self, det_fromBlocks_zero₂₁, IsUnit.mul_iff]

theorem sigmaBlockDiagEquiv_mul {t n : ℕ} {sizes : Fin t → ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R]
    (A B : ∀ k : Fin t, Matrix (Fin (sizes k)) (Fin (sizes k)) R)
    (e : (Σ k, Fin (sizes k)) ≃ Fin n) :
    sigmaBlockDiagEquiv A e * sigmaBlockDiagEquiv B e =
      sigmaBlockDiagEquiv (fun k ↦ A k * B k) e := by
  ext i j; obtain ⟨⟨k₁, p₁⟩, rfl⟩ := e.surjective i; obtain ⟨⟨k₂, p₂⟩, rfl⟩ := e.surjective j
  rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sigma]
  by_cases hk : k₁ = k₂
  · subst hk; rw [Finset.sum_eq_single k₁]
    · simp only [sigmaBlockDiagEquiv_apply_eq, Matrix.mul_apply]
    · intro k _ hk_ne; exact Finset.sum_eq_zero fun _ _ ↦ by
        rw [sigmaBlockDiagEquiv_apply_ne _ e hk_ne.symm, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ k₁) hm
  · rw [sigmaBlockDiagEquiv_apply_ne _ e hk]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases hk1 : k₁ = k
    · subst hk1; rw [sigmaBlockDiagEquiv_apply_ne _ e hk, mul_zero]
    · rw [sigmaBlockDiagEquiv_apply_ne _ e hk1, zero_mul]

theorem sigmaBlockDiagEquiv_pow {t n : ℕ} {sizes : Fin t → ℕ} {R : Type*} [Semiring R]
    (A : ∀ k : Fin t, Matrix (Fin (sizes k)) (Fin (sizes k)) R)
    (e : (Σ k, Fin (sizes k)) ≃ Fin n) (p : ℕ) :
    (sigmaBlockDiagEquiv A e) ^ p = sigmaBlockDiagEquiv (fun k ↦ (A k) ^ p) e := by
  induction p with
  | zero =>
    ext i j; obtain ⟨⟨k₁, p₁⟩, rfl⟩ := e.surjective i; obtain ⟨⟨k₂, p₂⟩, rfl⟩ := e.surjective j
    by_cases hk : k₁ = k₂
    · subst hk; rw [pow_zero, sigmaBlockDiagEquiv_apply_eq]; simp [Matrix.one_apply]
    · rw [pow_zero, Matrix.one_apply_ne (fun h ↦ hk (congrArg Sigma.fst (e.injective h))),
        sigmaBlockDiagEquiv_apply_ne _ e hk]
  | succ p ih => rw [pow_succ, ih, sigmaBlockDiagEquiv_mul]; rfl

theorem isUnit_sigmaBlockDiagEquiv_iff {t n : ℕ} {sizes : Fin t → ℕ} {R : Type*} [CommRing R]
    (A : ∀ k : Fin t, Matrix (Fin (sizes k)) (Fin (sizes k)) R)
    (e : (Σ k, Fin (sizes k)) ≃ Fin n) :
    IsUnit (sigmaBlockDiagEquiv A e) ↔ ∀ k : Fin t, IsUnit (A k) := by
  constructor
  · intro hU k; have hUdet := (Matrix.isUnit_iff_isUnit_det (sigmaBlockDiagEquiv A e)).mp hU
    refine isUnit_iff_exists_inv.mpr
      ⟨Matrix.of fun p q ↦ (sigmaBlockDiagEquiv A e)⁻¹ (e ⟨k, p⟩) (e ⟨k, q⟩), ?_⟩
    ext p q
    have hm := congrFun (congrFun (Matrix.mul_nonsing_inv (sigmaBlockDiagEquiv A e) hUdet)
      (e ⟨k, p⟩)) (e ⟨k, q⟩)
    rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single k] at hm
    · simp only [sigmaBlockDiagEquiv_apply_eq, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq,
        Sigma.mk.inj_iff, heq_eq_eq, true_and] at hm
      simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply] using hm
    · intro k' _ hk'; exact Finset.sum_eq_zero fun _ _ ↦ by
        rw [sigmaBlockDiagEquiv_apply_ne _ e hk'.symm, zero_mul]
    · intro hm'; exact absurd (Finset.mem_univ k) hm'
  · intro hAk; refine isUnit_iff_exists_inv.mpr ⟨sigmaBlockDiagEquiv (fun k ↦ (A k)⁻¹) e, ?_⟩
    rw [sigmaBlockDiagEquiv_mul]
    have h1 : (fun k ↦ A k * (A k)⁻¹) = fun _ ↦ 1 := funext fun k ↦
      Matrix.mul_nonsing_inv (A k) ((Matrix.isUnit_iff_isUnit_det (A k)).mp (hAk k))
    rw [h1]; simpa using (sigmaBlockDiagEquiv_pow A e 0).symm

/-- The characteristic polynomial of `Matrix.jordanBlock lam k` is `(X - C lam) ^ k`. -/
theorem charpoly_jordanBlock (lam : ℂ) (k : ℕ) :
    (jordanBlock lam k).charpoly = (X - C lam) ^ k := by
  have hut : (jordanBlock lam k).IsUpperTriangular := by
    intro i j hij; have hlt : j.1 < i.1 := hij
    by_cases h1 : i = j; · subst h1; omega
    by_cases h2 : (i : ℕ) + 1 = j; · omega
    simp [jordanBlock_apply, h1, h2]
  rw [Matrix.charpoly_of_isUpperTriangular _ hut]
  simp [Finset.prod_const, Finset.card_univ]

end DirectSum

/-! ### 2. Jordan Canonical Form over `ℂ` and block-size multisets -/

section JordanCanonicalForm

theorem rightGenEigenspace_mapsTo_sub_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    ∀ v ∈ rightGenEigenspace lam A,
      (A.mulVecLin - lam • (1 : Module.End ℂ (Fin n → ℂ))) v ∈ rightGenEigenspace lam A := by
  intro v hv
  exact (rightGenEigenspace lam A).sub_mem
    (Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl A.mulVecLin) lam hv)
    ((rightGenEigenspace lam A).smul_mem lam hv)

/-- Restriction of `A - λ I` to the generalized eigenspace `rightGenEigenspace lam A`. -/
noncomputable def restrictedNilpotentEnd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (lam : ℂ) : Module.End ℂ (rightGenEigenspace lam A) :=
  (A.mulVecLin - lam • (1 : Module.End ℂ (Fin n → ℂ))).restrict
    (rightGenEigenspace_mapsTo_sub_smul A lam)

theorem isNilpotent_restrictedNilpotentEnd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (lam : ℂ) : IsNilpotent (restrictedNilpotentEnd A lam) := by
  let f := A.mulVecLin - lam • (1 : Module.End ℂ (Fin n → ℂ))
  have hpow : ∀ m : ℕ, ∀ x : rightGenEigenspace lam A,
      (((restrictedNilpotentEnd A lam) ^ m) x : Fin n → ℂ) = (f ^ m) x.1 := fun m x ↦ by
    induction m with | zero => rfl | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]; rfl
  refine ⟨Module.finrank ℂ (Fin n → ℂ), LinearMap.ext fun ⟨v, hv⟩ ↦ ?_⟩
  rw [LinearMap.zero_apply, Subtype.ext_iff, hpow]
  rw [rightGenEigenspace_def, Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
    Module.End.mem_genEigenspace_nat] at hv
  exact hv

/-- `B_JCF(λ, A)`: the multiset of Jordan block sizes corresponding to eigenvalue `λ` in the
Jordan Canonical Form of `A : Matrix (Fin n) (Fin n) ℂ`. -/
noncomputable def jcfBlockSizes {n : ℕ} (lam : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) : Multiset ℕ :=
  (Module.End.jordanPartition (restrictedNilpotentEnd A lam)
    (isNilpotent_restrictedNilpotentEnd A lam)).parts

theorem jcfBlockSizes_def {n : ℕ} (lam : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    jcfBlockSizes lam A =
      (Module.End.jordanPartition (restrictedNilpotentEnd A lam)
        (isNilpotent_restrictedNilpotentEnd A lam)).parts := rfl

theorem jcfBlockSizes_pos {n : ℕ} (lam : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) {k : ℕ}
    (hk : k ∈ jcfBlockSizes lam A) : 0 < k :=
  (Module.End.jordanPartition (restrictedNilpotentEnd A lam)
    (isNilpotent_restrictedNilpotentEnd A lam)).parts_pos hk

theorem sum_jcfBlockSizes_eq_algMult {n : ℕ} (lam : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (jcfBlockSizes lam A).sum = algMult lam A := by
  rw [jcfBlockSizes_def, Nat.Partition.parts_sum, finrank_rightGenEigenspace_eq_algMult]

private lemma finrank_ker_restricted_pow_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (lam : ℂ) (j : ℕ) :
    Module.finrank ℂ (LinearMap.ker ((restrictedNilpotentEnd A lam) ^ j)) =
      Module.finrank ℂ
        (LinearMap.ker ((A.mulVecLin - lam • (1 : Module.End ℂ (Fin n → ℂ))) ^ j)) := by
  let f := A.mulVecLin - lam • (1 : Module.End ℂ (Fin n → ℂ))
  have hpow : ∀ m : ℕ, ∀ x : rightGenEigenspace lam A,
      (((restrictedNilpotentEnd A lam) ^ m) x : Fin n → ℂ) = (f ^ m) x.1 := fun m x ↦ by
    induction m with | zero => rfl | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]; rfl
  let e : LinearMap.ker ((restrictedNilpotentEnd A lam) ^ j) ≃ₗ[ℂ] LinearMap.ker (f ^ j) :=
    { toFun := fun x ↦ ⟨x.1.1, by
        rw [LinearMap.mem_ker, ← hpow j x.1]; exact congrArg Subtype.val (LinearMap.mem_ker.mp x.2)⟩
      invFun := fun y ↦ ⟨⟨y.1, by
        rw [rightGenEigenspace_def, Module.End.mem_maxGenEigenspace]
        exact ⟨j, LinearMap.mem_ker.mp y.2⟩⟩, by
        rw [LinearMap.mem_ker]; exact Subtype.ext (by rw [hpow j]; exact LinearMap.mem_ker.mp y.2)⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  exact e.finrank_eq

theorem finrank_ker_sub_pow_eq_sum_jcfBlockSizes {n : ℕ} (lam : ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (j : ℕ) :
    Module.finrank ℂ (LinearMap.ker ((A.mulVecLin - lam • (1 : Module.End ℂ (Fin n → ℂ))) ^ j)) =
      ((jcfBlockSizes lam A).map (min j)).sum := by
  rw [← finrank_ker_restricted_pow_eq, jcfBlockSizes_def,
    Module.End.finrank_ker_pow_eq_sum_jordanPartition]

private lemma multiset_min_sum_concave (B : Multiset ℕ) (k : ℕ) :
    (B.map (min k)).sum + (B.map (min (k + 2))).sum ≤ 2 * (B.map (min (k + 1))).sum := by
  induction B using Multiset.induction_on with
  | empty => simp | cons x t ih => simp only [Multiset.map_cons, Multiset.sum_cons]; omega

private lemma multiset_count_succ_eq_sum_min (B : Multiset ℕ) (k : ℕ) :
    B.count (k + 1) =
      ((B.map (min (k + 1))).sum - (B.map (min k)).sum) -
        ((B.map (min (k + 2))).sum - (B.map (min (k + 1))).sum) := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.count_cons, Multiset.map_cons, Multiset.sum_cons]
    have hle1 : (s.map (min k)).sum ≤ (s.map (min (k + 1))).sum :=
      Multiset.sum_map_le_sum_map _ _ fun x _ ↦ by omega
    have hle2 : (s.map (min (k + 1))).sum ≤ (s.map (min (k + 2))).sum :=
      Multiset.sum_map_le_sum_map _ _ fun x _ ↦ by omega
    have hconc := multiset_min_sum_concave s k
    by_cases ha : a = k + 1
    · subst ha; simp only [↓reduceIte, min_self, Nat.min_eq_left (Nat.le_succ k),
        Nat.min_eq_right (Nat.le_succ (k + 1))]; rw [ih]; omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm ha), add_zero]
      by_cases hle : a ≤ k
      · simp [min_eq_right (by omega : a ≤ k + 1), min_eq_right hle,
          min_eq_right (by omega : a ≤ k + 2)]; omega
      · simp [min_eq_left (by omega : k + 1 ≤ a), min_eq_left (by omega : k ≤ a),
          min_eq_left (by omega : k + 2 ≤ a)]; omega

theorem eq_jcfBlockSizes_of_finrank_ker_pow_eq {n : ℕ} (lam : ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) {B : Multiset ℕ} (hB_pos : ∀ k ∈ B, 0 < k)
    (hker : ∀ j : ℕ,
      Module.finrank ℂ
        (LinearMap.ker ((A.mulVecLin - lam • (1 : Module.End ℂ (Fin n → ℂ))) ^ j)) =
        (B.map (min j)).sum) :
    B = jcfBlockSizes lam A := by
  ext m; cases m with
  | zero =>
    rw [Multiset.count_eq_zero.mpr (fun h0 ↦ Nat.lt_irrefl 0 (hB_pos 0 h0)),
      Multiset.count_eq_zero.mpr (fun h0 ↦ Nat.lt_irrefl 0 (jcfBlockSizes_pos lam A h0))]
  | succ k =>
    rw [multiset_count_succ_eq_sum_min B k, multiset_count_succ_eq_sum_min (jcfBlockSizes lam A) k,
      ← hker k, ← hker (k + 1), ← hker (k + 2),
      ← finrank_ker_sub_pow_eq_sum_jcfBlockSizes lam A k,
      ← finrank_ker_sub_pow_eq_sum_jcfBlockSizes lam A (k + 1),
      ← finrank_ker_sub_pow_eq_sum_jcfBlockSizes lam A (k + 2)]

private lemma finrank_ker_eq_of_conj {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (e : V ≃ₗ[ℂ] W)
    {f : Module.End ℂ V} {g : Module.End ℂ W}
    (hconj : ∀ m : ℕ, ∀ v : V, (f ^ m) v = e.symm ((g ^ m) (e v))) (j : ℕ) :
    Module.finrank ℂ (LinearMap.ker (f ^ j)) = Module.finrank ℂ (LinearMap.ker (g ^ j)) :=
  (LinearEquiv.ofBijective
    { toFun := fun x ↦ ⟨e x.1, by
        have hx := LinearMap.mem_ker.mp x.2; rw [hconj] at hx
        exact LinearMap.mem_ker.mpr (e.symm.injective (by simpa using hx))⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul e _ _) }
    ⟨fun x y h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)),
     fun y ↦ ⟨⟨e.symm y.1, by
        rw [LinearMap.mem_ker, hconj, e.apply_symm_apply, LinearMap.mem_ker.mp y.2, map_zero]⟩,
      Subtype.ext (e.apply_symm_apply y.1)⟩⟩).finrank_eq

theorem jcfBlockSizes_conj {n : ℕ} (lam : ℂ) (A Z : Matrix (Fin n) (Fin n) ℂ) (hZ : IsUnit Z) :
    jcfBlockSizes lam (Z⁻¹ * A * Z) = jcfBlockSizes lam A := by
  have hZdet := (Matrix.isUnit_iff_isUnit_det Z).mp hZ
  symm; apply eq_jcfBlockSizes_of_finrank_ker_pow_eq lam (Z⁻¹ * A * Z)
    (fun _ hk ↦ jcfBlockSizes_pos lam A hk)
  intro j; rw [← finrank_ker_sub_pow_eq_sum_jcfBlockSizes]
  let e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun v ↦ Z *ᵥ v, invFun := fun v ↦ Z⁻¹ *ᵥ v
      map_add' := Matrix.mulVec_add Z, map_smul' := Matrix.mulVec_smul Z
      left_inv := fun v ↦ by
        dsimp only; rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hZdet, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        dsimp only; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hZdet, Matrix.one_mulVec] }
  let fZ : Module.End ℂ (Fin n → ℂ) := (Z⁻¹ * A * Z).mulVecLin - lam • 1
  let fA : Module.End ℂ (Fin n → ℂ) := A.mulVecLin - lam • 1
  have hconj : ∀ m : ℕ, ∀ v : Fin n → ℂ, (fZ ^ m) v = e.symm ((fA ^ m) (e v)) := by
    have hbase : ∀ v : Fin n → ℂ, fZ v = e.symm (fA (e v)) := by
      intro v
      have he : ∀ w, e w = Z *ᵥ w := fun _ ↦ rfl
      have hesymm : ∀ w, e.symm w = Z⁻¹ *ᵥ w := fun _ ↦ rfl
      dsimp only [fZ, fA]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
        Matrix.mulVecLin_apply, he, hesymm, Matrix.mulVec_sub, Matrix.mulVec_smul]
      have hleft_v : Z⁻¹ *ᵥ (Z *ᵥ v) = v := e.left_inv v
      rw [hleft_v, ← Matrix.mulVec_mulVec v (Z⁻¹ * A) Z, ← Matrix.mulVec_mulVec (Z *ᵥ v) Z⁻¹ A]
    intro m; induction m with
    | zero => intro v; simp
    | succ m ih => intro v; rw [pow_succ', mul_apply_eq_comp, ih, hbase,
        e.apply_symm_apply ((fA ^ m) (e v)), pow_succ', mul_apply_eq_comp]
  exact finrank_ker_eq_of_conj e hconj j

private lemma jordanBlock_sub_smul_eq (lam : ℂ) (k : ℕ) :
    jordanBlock lam k - lam • (1 : Matrix (Fin k) (Fin k) ℂ) = jordanBlock 0 k := by
  ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, jordanBlock_apply,
    smul_eq_mul]; split_ifs <;> ring

private lemma finrank_ker_jordanBlock_sub_pow (lam : ℂ) (k j : ℕ) :
    Module.finrank ℂ
      (LinearMap.ker (((jordanBlock lam k).mulVecLin -
        lam • (1 : Module.End ℂ (Fin k → ℂ))) ^ j)) = min j k := by
  have hpow : ((jordanBlock lam k).mulVecLin - lam • (1 : Module.End ℂ (Fin k → ℂ))) ^ j =
      ((jordanBlock 0 k) ^ j).mulVecLin := by
    have h1 : (jordanBlock lam k).mulVecLin - lam • (1 : Module.End ℂ (Fin k → ℂ)) =
        (jordanBlock 0 k).mulVecLin := LinearMap.ext fun v ↦ by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, Matrix.mulVecLin_apply,
        Matrix.mulVecLin_apply, ← jordanBlock_sub_smul_eq lam k, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [h1]; induction j with
    | zero => refine LinearMap.ext fun v ↦ by simp
    | succ j ih => rw [pow_succ', ih, Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, ← pow_succ']
  rw [hpow]
  have hmul : ∀ (v : Fin k → ℂ) (i : Fin k), (((jordanBlock 0 k) ^ j).mulVecLin v) i =
      if h : i.1 + j < k then v ⟨i.1 + j, h⟩ else 0 := by
    intro v i; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      PaperLib.Matrix.jordanBlock_zero_pow_apply]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨i.1 + j, h⟩]
      · simp
      · intro b _ hb; simp [show i.1 + j ≠ b.1 from fun heq ↦ hb (Fin.ext heq.symm)]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · exact Finset.sum_eq_zero fun b _ ↦ by simp [show i.1 + j ≠ b.1 by omega]
  let e : LinearMap.ker (((jordanBlock 0 k) ^ j).mulVecLin) ≃ₗ[ℂ] (Fin (min j k) → ℂ) :=
    { toFun := fun v p ↦ v.1 ⟨p.1, lt_of_lt_of_le p.2 (min_le_right j k)⟩
      invFun := fun w ↦ ⟨fun q ↦ if hq : q.1 < min j k then w ⟨q.1, hq⟩ else 0, by
        rw [LinearMap.mem_ker]; ext i; rw [hmul]
        split_ifs with h h2
        · dsimp only at h2; omega
        · rfl
        · rfl⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ Subtype.ext <| funext fun q ↦ by
        dsimp only; split_ifs with hq
        · rfl
        · have hp_ge : j ≤ q.1 := by omega
          let i : Fin k := ⟨q.1 - j, by omega⟩
          have hi := congrFun (LinearMap.mem_ker.mp v.2) i; rw [hmul v.1 i] at hi
          have hlt : i.1 + j < k := by dsimp [i]; omega
          simp only [hlt, ↓reduceDIte] at hi
          have heq_idx : (⟨i.1 + j, hlt⟩ : Fin k) = q := Fin.ext (by dsimp [i]; omega)
          rw [heq_idx] at hi; exact hi.symm
      right_inv := fun w ↦ funext fun p ↦ by simp [p.2] }
  rw [e.finrank_eq, Module.finrank_fin_fun]

theorem jcfBlockSizes_sigmaBlockDiagEquiv {m n : ℕ} {sz : Fin m → ℕ}
    (B : ∀ q : Fin m, Matrix (Fin (sz q)) (Fin (sz q)) ℂ)
    (e : (Σ q, Fin (sz q)) ≃ Fin n) (z : ℂ) :
    jcfBlockSizes z (sigmaBlockDiagEquiv B e) = ∑ q : Fin m, jcfBlockSizes z (B q) := by
  refine (eq_jcfBlockSizes_of_finrank_ker_pow_eq z (sigmaBlockDiagEquiv B e)
    (fun k hk ↦ by
      obtain ⟨q, _, hq⟩ := Multiset.mem_sum.mp hk; exact jcfBlockSizes_pos z (B q) hq)
    fun j ↦ ?_).symm
  let T : Module.End ℂ (Fin n → ℂ) := (sigmaBlockDiagEquiv B e).mulVecLin - z • 1
  let T_blk : ∀ q : Fin m, Module.End ℂ (Fin (sz q) → ℂ) := fun q ↦ (B q).mulVecLin - z • 1
  let φ : (Fin n → ℂ) ≃ₗ[ℂ] (∀ q : Fin m, Fin (sz q) → ℂ) :=
    { toFun := fun v q p ↦ v (e ⟨q, p⟩), invFun := fun f x ↦ f (e.symm x).1 (e.symm x).2
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ funext fun x ↦ congrArg v (e.apply_symm_apply x)
      right_inv := fun f ↦ funext fun q ↦ funext fun p ↦ by dsimp only; rw [e.symm_apply_apply] }
  have hconj : ∀ d : ℕ, ∀ v : Fin n → ℂ, φ ((T ^ d) v) = fun q ↦ ((T_blk q) ^ d) (φ v q) := by
    have h1 : ∀ v : Fin n → ℂ, φ (T v) = fun q ↦ T_blk q (φ v q) := fun v ↦ by
      ext q p
      simp only [φ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, T, T_blk,
        LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, Matrix.mulVecLin_apply,
        Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single q]
      · simp_rw [sigmaBlockDiagEquiv_apply_eq]
      · intro q' _ hq'; exact Finset.sum_eq_zero fun _ _ ↦ by
          rw [sigmaBlockDiagEquiv_apply_ne _ e hq'.symm, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ q) hm
    intro d; induction d with | zero => intro v; rfl | succ d ih =>
      intro v; rw [pow_succ', mul_apply_eq_comp, h1, ih]; ext q; rw [pow_succ', mul_apply_eq_comp]
  let kEquiv : LinearMap.ker (T ^ j) ≃ₗ[ℂ] (∀ q : Fin m, LinearMap.ker ((T_blk q) ^ j)) :=
    { toFun := fun v q ↦ ⟨φ v.1 q, by
        rw [LinearMap.mem_ker, ← congrFun (hconj j v.1) q, LinearMap.mem_ker.mp v.2,
          map_zero, Pi.zero_apply]⟩
      invFun := fun f ↦ ⟨φ.symm (fun q ↦ (f q).1), by
        rw [LinearMap.mem_ker]; apply φ.injective; rw [hconj j, map_zero]; ext q p
        have hq : (φ (φ.symm fun k ↦ (f k).1)) q = (f q).1 := congrFun (φ.apply_symm_apply _) q
        rw [hq, LinearMap.mem_ker.mp (f q).2]; rfl⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ Subtype.ext (φ.symm_apply_apply v.1)
      right_inv := fun f ↦ funext fun q ↦ Subtype.ext (congrFun (φ.apply_symm_apply _) q) }
  rw [kEquiv.finrank_eq, Module.finrank_pi_fintype, Finset.sum_eq_multiset_sum,
    Finset.sum_eq_multiset_sum]
  generalize (Finset.univ : Finset (Fin m)).val = s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons q s ih =>
    dsimp only [T_blk] at *
    simp only [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.map_add, Multiset.sum_add]
    rw [finrank_ker_sub_pow_eq_sum_jcfBlockSizes]

theorem jcfBlockSizes_sigmaBlockDiagEquiv_jordanBlock {m n : ℕ} (lam : Fin m → ℂ)
    (sizes : Fin m → ℕ)
    (hsizes : ∀ r, 0 < sizes r) (e : (Σ r, Fin (sizes r)) ≃ Fin n) (μ : ℂ) :
    jcfBlockSizes μ (sigmaBlockDiagEquiv (fun r ↦ jordanBlock (lam r) (sizes r)) e) =
      (Finset.univ.val.filter (fun r ↦ lam r = μ)).map sizes := by
  classical
  rw [jcfBlockSizes_sigmaBlockDiagEquiv (sz := sizes) (fun r ↦ jordanBlock (lam r) (sizes r)) e μ]
  have hblk : ∀ r : Fin m,
      jcfBlockSizes μ (jordanBlock (lam r) (sizes r)) = if lam r = μ then {sizes r} else 0 := by
    intro r; split_ifs with hlam
    · subst hlam
      refine (eq_jcfBlockSizes_of_finrank_ker_pow_eq (lam r) _
        (by simp [hsizes r]) fun j ↦ ?_).symm
      simpa using finrank_ker_jordanBlock_sub_pow (lam r) (sizes r) j
    · refine (eq_jcfBlockSizes_of_finrank_ker_pow_eq μ _ (by simp) fun j ↦ ?_).symm
      simp only [Multiset.map_zero, Multiset.sum_zero]
      have hut : (jordanBlock (lam r - μ) (sizes r)).IsUpperTriangular := by
        intro i j hij; have hlt : j.1 < i.1 := hij
        by_cases h1 : i = j; · subst h1; omega
        by_cases h2 : (i : ℕ) + 1 = j; · omega
        simp [jordanBlock_apply, h1, h2]
      have hdet : IsUnit (jordanBlock (lam r - μ) (sizes r)).det := by
        rw [Matrix.det_of_isUpperTriangular hut]; simp [sub_ne_zero.mpr hlam]
      have hsub : jordanBlock (lam r) (sizes r) - μ • 1 = jordanBlock (lam r - μ) (sizes r) := by
        ext i j; simp [jordanBlock_apply, Matrix.one_apply]; split_ifs <;> ring
      have hker0 : LinearMap.ker
          (((jordanBlock (lam r) (sizes r)).mulVecLin - μ • 1) ^ j) = ⊥ := by
        rw [eq_bot_iff]; intro v hv; rw [LinearMap.mem_ker] at hv
        have hlin : ∀ t : ℕ,
            (((jordanBlock (lam r) (sizes r)).mulVecLin - μ • 1) ^ t) v =
              (jordanBlock (lam r - μ) (sizes r) ^ t) *ᵥ v := by
          intro t; induction t with | zero => simp | succ t ih =>
            rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', ← Matrix.mulVec_mulVec]
            rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
              Matrix.mulVecLin_apply, ← hsub, Matrix.sub_mulVec, Matrix.smul_mulVec,
              Matrix.one_mulVec]
        rw [hlin] at hv
        have hpow_det := (Matrix.isUnit_iff_isUnit_det _).mp
          (((Matrix.isUnit_iff_isUnit_det _).mpr hdet).pow j)
        have hmul := congrArg ((jordanBlock (lam r - μ) (sizes r) ^ j)⁻¹ *ᵥ ·) hv
        rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hpow_det, Matrix.one_mulVec,
          Matrix.mulVec_zero] at hmul
      rw [hker0, finrank_bot]
  simp_rw [hblk]; rw [← Finset.sum_filter, Finset.sum_mk, ← Finset.filter_val]
  generalize (Finset.univ.filter (fun r ↦ lam r = μ)).val = s
  induction s using Multiset.induction_on with | empty => simp | cons a s ih => simp [ih]

private noncomputable def sigmaSubmoduleBasis {n : ℕ} {Λ : Type*} [Fintype Λ]
    (W : Λ → Submodule ℂ (Fin n → ℂ)) (h_indep : iSupIndep W) (h_top : ⨆ μ : Λ, W μ = ⊤)
    {κ : Λ → Type*} [∀ μ, Fintype (κ μ)] (b : ∀ μ : Λ, Module.Basis (κ μ) ℂ (W μ)) :
    Module.Basis (Σ μ : Λ, κ μ) ℂ (Fin n → ℂ) := by
  classical
  let v : (Σ μ : Λ, κ μ) → (Fin n → ℂ) := fun p ↦ (b p.1 p.2 : Fin n → ℂ)
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]; intro a ha ⟨μ₀, q₀⟩; rw [Fintype.sum_sigma] at ha
    have hμ0 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero W).mp h_indep Finset.univ _
      (fun μ _ ↦ Submodule.sum_mem _ fun q _ ↦ (W μ).smul_mem _ (b μ q).2) ha μ₀
      (Finset.mem_univ _)
    exact Fintype.linearIndependent_iff.mp (b μ₀).linearIndependent (fun q ↦ a ⟨μ₀, q⟩)
      (Subtype.ext (by simpa [v] using hμ0)) q₀
  have hspan : Submodule.span ℂ (Set.range v) = ⊤ := by
    rw [eq_top_iff, ← h_top]; refine iSup_le fun μ x hx ↦ ?_
    have hval : x = ∑ q : κ μ, (b μ).repr ⟨x, hx⟩ q • v ⟨μ, q⟩ := by
      have hcoe : ((∑ q : κ μ, (b μ).repr ⟨x, hx⟩ q • b μ q : W μ) : Fin n → ℂ) =
          ∑ q : κ μ, (b μ).repr ⟨x, hx⟩ q • v ⟨μ, q⟩ := by
        rw [Submodule.coe_sum]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
      exact (congrArg Subtype.val ((b μ).sum_repr ⟨x, hx⟩).symm).trans hcoe
    rw [hval]
    exact Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨μ, q⟩, rfl⟩)
  exact Module.Basis.mk hli hspan.ge

/-- Existence of the Jordan Canonical Form over `ℂ`: every `A : Matrix (Fin n) (Fin n) ℂ` is
similar via an invertible matrix `Z` to a block-diagonal direct sum of Jordan blocks. -/
theorem exists_jcf_sigmaBlockDiagEquiv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (m : ℕ) (lam : Fin m → ℂ) (sizes : Fin m → ℕ) (_ : ∀ r, 0 < sizes r)
      (e : (Σ r, Fin (sizes r)) ≃ Fin n) (Z : Matrix (Fin n) (Fin n) ℂ),
      IsUnit Z ∧ Z⁻¹ * A * Z = sigmaBlockDiagEquiv (fun r ↦ jordanBlock (lam r) (sizes r)) e := by
  classical
  let Λ : Finset ℂ := A.charpoly.roots.toFinset
  let W : Λ → Submodule ℂ (Fin n → ℂ) := fun μ ↦ rightGenEigenspace μ.1 A
  have h_indep : iSupIndep W :=
    (Module.End.independent_maxGenEigenspace A.mulVecLin).comp Subtype.val_injective
  have h_top : ⨆ μ : Λ, W μ = ⊤ := by
    rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top A.mulVecLin]
    refine iSup_le fun μ ↦ ?_
    by_cases hμ : μ ∈ Λ
    · exact le_iSup W ⟨μ, hμ⟩
    · have hroot : ¬ A.charpoly.IsRoot μ := by
        simpa [Λ, Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero] using hμ
      have hfr : Module.finrank ℂ (rightGenEigenspace μ A) = 0 := by
        rw [finrank_rightGenEigenspace_eq_algMult, algMult_def,
          Polynomial.rootMultiplicity_eq_zero hroot]
      have hbot := Submodule.finrank_eq_zero.mp hfr
      rw [rightGenEigenspace_def] at hbot; rw [hbot]; exact bot_le
  let hex := fun μ : Λ ↦
    Module.End.exists_jordanChainBasis (isNilpotent_restrictedNilpotentEnd A μ.1)
  let ι : Λ → Type := fun μ ↦ (hex μ).choose
  let _ : ∀ μ : Λ, Fintype (ι μ) := fun μ ↦ (hex μ).choose_spec.choose
  let c : ∀ μ : Λ, (restrictedNilpotentEnd A μ.1).JordanChainBasis (ι μ) :=
    fun μ ↦ (hex μ).choose_spec.choose_spec.some
  let b_eig : ∀ μ : Λ, Module.Basis (Σ i : ι μ, Fin ((c μ).len i)) ℂ (W μ) :=
    fun μ ↦ (c μ).basis.reindex (Equiv.sigmaCongrRight fun _ ↦ Fin.revPerm)
  let m : ℕ := Fintype.card (Σ μ : Λ, ι μ)
  let e_blk : Fin m ≃ Σ μ : Λ, ι μ := (Fintype.equivFin _).symm
  let lam : Fin m → ℂ := fun r ↦ (e_blk r).1.1
  let sizes : Fin m → ℕ := fun r ↦ (c (e_blk r).1).len (e_blk r).2
  have hsizes : ∀ r : Fin m, 0 < sizes r := fun r ↦ (c (e_blk r).1).len_pos (e_blk r).2
  let e_idx : (Σ μ : Λ, Σ i : ι μ, Fin ((c μ).len i)) ≃ (Σ r : Fin m, Fin (sizes r)) :=
    ((Equiv.sigmaCongrLeft e_blk).trans
      (Equiv.sigmaAssoc fun (μ : Λ) (i : ι μ) ↦ Fin ((c μ).len i))).symm
  let B : Module.Basis (Σ r : Fin m, Fin (sizes r)) ℂ (Fin n → ℂ) :=
    (sigmaSubmoduleBasis W h_indep h_top b_eig).reindex e_idx
  let e : (Σ r : Fin m, Fin (sizes r)) ≃ Fin n := B.indexEquiv (Pi.basisFun ℂ (Fin n))
  let B_fin : Module.Basis (Fin n) ℂ (Fin n → ℂ) := B.reindex e
  let Z : Matrix (Fin n) (Fin n) ℂ := (Pi.basisFun ℂ (Fin n)).toMatrix B_fin
  have hZ : IsUnit Z := isUnit_iff_exists_inv.mpr
    ⟨B_fin.toMatrix (Pi.basisFun ℂ (Fin n)), Module.Basis.toMatrix_mul_toMatrix_flip _ _⟩
  have hB_apply : ∀ (r : Fin m) (j : Fin (sizes r)),
      B ⟨r, j⟩ = ((c (e_blk r).1).basis ⟨(e_blk r).2, j.rev⟩ : Fin n → ℂ) := fun r j ↦ by
    dsimp only [B, sigmaSubmoduleBasis, b_eig]
    rw [Module.Basis.reindex_apply, Module.Basis.mk_apply, Module.Basis.reindex_apply]; rfl
  have hAB : ∀ (r : Fin m) (j : Fin (sizes r)),
      A *ᵥ B ⟨r, j⟩ = ∑ q : Fin (sizes r), jordanBlock (lam r) (sizes r) q j • B ⟨r, q⟩ := by
    intro r j; let μ := (e_blk r).1; let i := (e_blk r).2; let c₀ := c μ
    have hlen_eq : c₀.len i = sizes r := rfl
    have hf₀ : ((restrictedNilpotentEnd A μ.1 (c₀.basis ⟨i, j.rev⟩) : W μ) : Fin n → ℂ) =
        A *ᵥ B ⟨r, j⟩ - lam r • B ⟨r, j⟩ := by rw [hB_apply]; rfl
    have hsum : ∑ q : Fin (sizes r), jordanBlock (lam r) (sizes r) q j • B ⟨r, q⟩ =
        lam r • B ⟨r, j⟩ +
          if hj0 : 0 < j.1 then B ⟨r, ⟨j.1 - 1, by have := j.2; omega⟩⟩ else 0 := by
      split_ifs with hj0
      · have hj_ne : (⟨j.1 - 1, by have := j.2; omega⟩ : Fin (sizes r)) ≠ j := fun h ↦ by
          have := congrArg Fin.val h; dsimp only at this; omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ _⟩),
          Finset.sum_eq_zero fun q hq ↦ by
            have hq1 := (Finset.mem_erase.mp hq).1
            have hq2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
            simp [jordanBlock_apply, hq2, show ¬ (q.1 + 1 = j.1) from fun h ↦
              hq1 (Fin.ext (by dsimp only; omega))], add_zero, add_comm]
        simp only [jordanBlock_apply, ↓reduceIte, hj_ne,
          show j.1 - 1 + 1 = j.1 by omega, one_smul]; rw [add_comm]
      · rw [Finset.sum_eq_single j]
        · simp [jordanBlock_apply]
        · intro q _ hq; simp [jordanBlock_apply, hq, show ¬ (q.1 + 1 = j.1) by omega]
        · intro hm; exact absurd (Finset.mem_univ j) hm
    rw [hsum]; have hstep := c₀.apply_basis i j.rev
    have hrev : j.rev.1 = sizes r - (j.1 + 1) := Fin.val_rev j
    split_ifs at hstep with hlt
    · have hj0 : 0 < j.1 := by omega
      simp only [hj0, ↓reduceDIte]
      have hrev_eq : (⟨j.rev.1 + 1, hlt⟩ : Fin (c₀.len i)) =
          (⟨j.1 - 1, by have := j.2; omega⟩ : Fin (sizes r)).rev := by
        ext; simp only [Fin.val_rev]; omega
      rw [hrev_eq] at hstep
      have hval := congrArg Subtype.val hstep; rw [hf₀, ← hB_apply] at hval; linear_combination hval
    · have hj0 : ¬ 0 < j.1 := by omega
      simp only [hj0, ↓reduceDIte, add_zero]
      have hval := congrArg Subtype.val hstep
      rw [hf₀, Submodule.coe_zero] at hval; linear_combination hval
  have hZ_apply : ∀ (q p : Fin n), Z q p = B_fin p q := fun q p ↦ by
    simp [Z, Module.Basis.toMatrix_apply]
  have hmul_eq : A * Z = Z * sigmaBlockDiagEquiv (fun r ↦ jordanBlock (lam r) (sizes r)) e := by
    ext q p; obtain ⟨⟨r, j⟩, rfl⟩ := e.surjective p; rw [Matrix.mul_apply, Matrix.mul_apply]
    have hL : ∑ x : Fin n, A q x * Z x (e ⟨r, j⟩) = (A *ᵥ B ⟨r, j⟩) q := by
      simp only [hZ_apply, B_fin, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
        Matrix.mulVec, dotProduct]
    have hR : ∑ x : Fin n, Z q x *
        sigmaBlockDiagEquiv (fun r ↦ jordanBlock (lam r) (sizes r)) e x (e ⟨r, j⟩) =
        (∑ j' : Fin (sizes r), jordanBlock (lam r) (sizes r) j' j • B ⟨r, j'⟩) q := by
      rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single r]
      · simp only [sigmaBlockDiagEquiv_apply_eq, hZ_apply, B_fin, Module.Basis.reindex_apply,
          Equiv.symm_apply_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun j' _ ↦ mul_comm _ _
      · intro r' _ hr'; exact Finset.sum_eq_zero fun _ _ ↦ by
          rw [sigmaBlockDiagEquiv_apply_ne _ e hr', mul_zero]
      · intro hm; exact absurd (Finset.mem_univ r) hm
    rw [hL, hR, hAB r j]
  have hZdet := (Matrix.isUnit_iff_isUnit_det Z).mp hZ
  refine ⟨m, lam, sizes, hsizes, e, Z, hZ, ?_⟩
  rw [Matrix.mul_assoc, hmul_eq, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hZdet, Matrix.one_mul]

/-- Splitting of the Jordan Canonical Form into its nonsingular part `J_*(A)` and nilpotent
zero-eigenvalue part `N(A)`, with `N(A) = 0` iff every `0`-Jordan block has size `1`. -/
theorem exists_jcf_nonzero_nilpotent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (n₁ n₀ : ℕ) (J_star : Matrix (Fin n₁) (Fin n₁) ℂ) (N_zero : Matrix (Fin n₀) (Fin n₀) ℂ)
      (e : Fin n₁ ⊕ Fin n₀ ≃ Fin n) (Z : Matrix (Fin n) (Fin n) ℂ),
      IsUnit Z ∧ IsUnit J_star ∧ N_zero ^ n = 0 ∧
        Z⁻¹ * A * Z = directSumMatrix J_star N_zero e ∧
        (N_zero = 0 ↔ ∀ k ∈ jcfBlockSizes 0 A, k = 1) := by
  classical
  obtain ⟨m, lam, sizes, hsizes, e, Z, hZ, hJ⟩ := exists_jcf_sigmaBlockDiagEquiv A
  let I₁ := {r : Fin m // lam r ≠ 0}; let I₀ := {r : Fin m // ¬ lam r ≠ 0}
  let m₁ := Fintype.card I₁; let m₀ := Fintype.card I₀
  let f₁ : Fin m₁ ≃ I₁ := (Fintype.equivFin I₁).symm
  let f₀ : Fin m₀ ≃ I₀ := (Fintype.equivFin I₀).symm
  let sizes₁ : Fin m₁ → ℕ := fun k ↦ sizes (f₁ k).1
  let sizes₀ : Fin m₀ → ℕ := fun k ↦ sizes (f₀ k).1
  let n₁ := Fintype.card (Σ k : Fin m₁, Fin (sizes₁ k))
  let n₀ := Fintype.card (Σ k : Fin m₀, Fin (sizes₀ k))
  let e₁ : (Σ k : Fin m₁, Fin (sizes₁ k)) ≃ Fin n₁ := Fintype.equivFin _
  let e₀ : (Σ k : Fin m₀, Fin (sizes₀ k)) ≃ Fin n₀ := Fintype.equivFin _
  let g_split : Fin n₁ ⊕ Fin n₀ → Fin n := Sum.elim
    (fun i ↦ e ⟨(f₁ (e₁.symm i).1).1, (e₁.symm i).2⟩)
    (fun j ↦ e ⟨(f₀ (e₀.symm j).1).1, (e₀.symm j).2⟩)
  have hg_inj : Function.Injective g_split := by
    rintro (i₁ | j₁) (i₂ | j₂) h
    · obtain ⟨hk, hp⟩ := Sigma.mk.inj_iff.mp (e.injective h)
      exact congrArg Sum.inl (e₁.symm.injective (Sigma.ext (f₁.injective (Subtype.ext hk)) hp))
    · have hfst : (f₁ (e₁.symm i₁).1).1 = (f₀ (e₀.symm j₂).1).1 :=
        congrArg Sigma.fst (e.injective h)
      exact absurd (hfst ▸ (f₁ (e₁.symm i₁).1).2) (f₀ (e₀.symm j₂).1).2
    · have hfst : (f₀ (e₀.symm j₁).1).1 = (f₁ (e₁.symm i₂).1).1 :=
        congrArg Sigma.fst (e.injective h)
      exact absurd (hfst.symm ▸ (f₁ (e₁.symm i₂).1).2) (f₀ (e₀.symm j₁).1).2
    · obtain ⟨hk, hp⟩ := Sigma.mk.inj_iff.mp (e.injective h)
      exact congrArg Sum.inr (e₀.symm.injective (Sigma.ext (f₀.injective (Subtype.ext hk)) hp))
  have hg_surj : Function.Surjective g_split := by
    have hcast : ∀ {a b : ℕ} (h : a = b) (x : Fin a), x.cast h ≍ x := by rintro a _ rfl x; rfl
    intro q; obtain ⟨⟨r, p⟩, rfl⟩ := e.surjective q
    by_cases hr : lam r ≠ 0
    · let k := f₁.symm ⟨r, hr⟩
      have hk : (f₁ k).1 = r := congrArg Subtype.val (f₁.apply_symm_apply ⟨r, hr⟩)
      have hm : sizes (f₁ k).1 = sizes r := congrArg sizes hk
      refine ⟨.inl (e₁ ⟨k, p.cast hm.symm⟩), ?_⟩
      dsimp only [g_split, Sum.elim_inl]; rw [e₁.symm_apply_apply]; dsimp only
      exact congrArg e (Sigma.ext hk (hcast hm.symm p))
    · let k := f₀.symm ⟨r, hr⟩
      have hk : (f₀ k).1 = r := congrArg Subtype.val (f₀.apply_symm_apply ⟨r, hr⟩)
      have hm : sizes (f₀ k).1 = sizes r := congrArg sizes hk
      refine ⟨.inr (e₀ ⟨k, p.cast hm.symm⟩), ?_⟩
      dsimp only [g_split, Sum.elim_inr]; rw [e₀.symm_apply_apply]; dsimp only
      exact congrArg e (Sigma.ext hk (hcast hm.symm p))
  let e_split : Fin n₁ ⊕ Fin n₀ ≃ Fin n := Equiv.ofBijective g_split ⟨hg_inj, hg_surj⟩
  let J_star := sigmaBlockDiagEquiv (fun k : Fin m₁ ↦ jordanBlock (lam (f₁ k).1) (sizes₁ k)) e₁
  let N_zero := sigmaBlockDiagEquiv (fun k : Fin m₀ ↦ jordanBlock (0 : ℂ) (sizes₀ k)) e₀
  have hJ_unit : IsUnit J_star := by
    rw [isUnit_sigmaBlockDiagEquiv_iff]; intro k; rw [Matrix.isUnit_iff_isUnit_det]
    have hut : (jordanBlock (lam (f₁ k).1) (sizes₁ k)).IsUpperTriangular := by
      intro i j hij; have hlt : j.1 < i.1 := hij
      by_cases h1 : i = j; · subst h1; omega
      by_cases h2 : (i : ℕ) + 1 = j; · omega
      simp [jordanBlock_apply, h1, h2]
    rw [Matrix.det_of_isUpperTriangular hut]; simp [(f₁ k).2]
  have hN_pow : N_zero ^ n = 0 := by
    rw [sigmaBlockDiagEquiv_pow]; ext i j
    obtain ⟨⟨k, q⟩, rfl⟩ := e₀.surjective i; obtain ⟨⟨k', q'⟩, rfl⟩ := e₀.surjective j
    by_cases hk : k = k'
    · subst hk; rw [sigmaBlockDiagEquiv_apply_eq, Matrix.zero_apply]
      have hle : sizes₀ k ≤ n := by
        have hinj : Function.Injective (fun x : Fin (sizes₀ k) ↦ e ⟨(f₀ k).1, x⟩) :=
          fun x y h ↦ eq_of_heq (Sigma.mk.inj_iff.mp (e.injective h)).2
        simpa using Fintype.card_le_of_injective _ hinj
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd, pow_add, PaperLib.Matrix.jordanBlock_zero_pow_eq_zero, zero_mul, Matrix.zero_apply]
    · rw [sigmaBlockDiagEquiv_apply_ne _ e₀ hk, Matrix.zero_apply]
  have he_inl : ∀ k q, e_split (.inl (e₁ ⟨k, q⟩)) = e ⟨(f₁ k).1, q⟩ := fun k q ↦ by
    change g_split (.inl (e₁ ⟨k, q⟩)) = _; dsimp only [g_split, Sum.elim_inl]
    rw [e₁.symm_apply_apply]
  have he_inr : ∀ k q, e_split (.inr (e₀ ⟨k, q⟩)) = e ⟨(f₀ k).1, q⟩ := fun k q ↦ by
    change g_split (.inr (e₀ ⟨k, q⟩)) = _; dsimp only [g_split, Sum.elim_inr]
    rw [e₀.symm_apply_apply]
  have hds : sigmaBlockDiagEquiv (fun r ↦ jordanBlock (lam r) (sizes r)) e =
      directSumMatrix J_star N_zero e_split := by
    ext a b; obtain ⟨sa, rfl⟩ := e_split.surjective a; obtain ⟨sb, rfl⟩ := e_split.surjective b
    rcases sa with i | i <;> rcases sb with j | j
    · obtain ⟨⟨k₁, p₁⟩, rfl⟩ := e₁.surjective i; obtain ⟨⟨k₂, q₂⟩, rfl⟩ := e₁.surjective j
      rw [directSumMatrix_apply_inl_inl, he_inl, he_inl]; dsimp only [J_star]
      by_cases hk : k₁ = k₂
      · subst hk; rw [sigmaBlockDiagEquiv_apply_eq, sigmaBlockDiagEquiv_apply_eq]
      · rw [sigmaBlockDiagEquiv_apply_ne _ e (fun h ↦ hk (f₁.injective (Subtype.ext h))),
          sigmaBlockDiagEquiv_apply_ne _ e₁ hk]
    · obtain ⟨⟨k₁, p₁⟩, rfl⟩ := e₁.surjective i; obtain ⟨⟨k₂, q₂⟩, rfl⟩ := e₀.surjective j
      rw [directSumMatrix_apply_inl_inr, he_inl, he_inr]
      exact sigmaBlockDiagEquiv_apply_ne _ e (fun h : (f₁ k₁).1 = (f₀ k₂).1 ↦
        (f₀ k₂).2 (h ▸ (f₁ k₁).2)) p₁ q₂
    · obtain ⟨⟨k₁, p₁⟩, rfl⟩ := e₀.surjective i; obtain ⟨⟨k₂, q₂⟩, rfl⟩ := e₁.surjective j
      rw [directSumMatrix_apply_inr_inl, he_inr, he_inl]
      exact sigmaBlockDiagEquiv_apply_ne _ e (fun h : (f₀ k₁).1 = (f₁ k₂).1 ↦
        (f₀ k₁).2 (h ▸ (f₁ k₂).2)) p₁ q₂
    · obtain ⟨⟨k₁, p₁⟩, rfl⟩ := e₀.surjective i; obtain ⟨⟨k₂, q₂⟩, rfl⟩ := e₀.surjective j
      rw [directSumMatrix_apply_inr_inr, he_inr, he_inr]; dsimp only [N_zero]
      by_cases hk : k₁ = k₂
      · subst hk
        rw [sigmaBlockDiagEquiv_apply_eq, sigmaBlockDiagEquiv_apply_eq, not_ne_iff.mp (f₀ k₁).2]
      · rw [sigmaBlockDiagEquiv_apply_ne _ e (fun h ↦ hk (f₀.injective (Subtype.ext h))),
          sigmaBlockDiagEquiv_apply_ne _ e₀ hk]
  refine ⟨n₁, n₀, J_star, N_zero, e_split, Z, hZ, hJ_unit, hN_pow, hJ.trans hds, ?_⟩
  have hsizes0 : jcfBlockSizes 0 A = (Finset.univ.val.filter (fun r ↦ lam r = 0)).map sizes := by
    rw [← jcfBlockSizes_conj 0 A Z hZ, hJ,
      jcfBlockSizes_sigmaBlockDiagEquiv_jordanBlock lam sizes hsizes e 0]
  rw [hsizes0]; constructor
  · intro hN0 k hk
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hk
    have hlam0 := (Multiset.mem_filter.mp hr).2; have hpos := hsizes r
    by_contra hne1
    let k₀ : Fin m₀ := f₀.symm ⟨r, not_not.mpr hlam0⟩
    have hk₀_eq : (f₀ k₀).1 = r := congrArg Subtype.val (f₀.apply_symm_apply _)
    have hge2 : 2 ≤ sizes₀ k₀ := by dsimp [sizes₀]; rw [hk₀_eq]; omega
    have h01 := congrFun (congrFun hN0 (e₀ ⟨k₀, ⟨0, by omega⟩⟩)) (e₀ ⟨k₀, ⟨1, by omega⟩⟩)
    dsimp only [N_zero] at h01
    rw [sigmaBlockDiagEquiv_apply_eq, jordanBlock_apply, Matrix.zero_apply] at h01; simp at h01
  · intro hall; ext i j
    obtain ⟨⟨k, q⟩, rfl⟩ := e₀.surjective i; obtain ⟨⟨k', q'⟩, rfl⟩ := e₀.surjective j
    dsimp only [N_zero]
    by_cases hk : k = k'
    · subst hk
      have h1 : sizes₀ k = 1 := hall (sizes (f₀ k).1)
        (Multiset.mem_map.mpr ⟨(f₀ k).1, Multiset.mem_filter.mpr
          ⟨Finset.mem_univ (f₀ k).1, not_ne_iff.mp (f₀ k).2⟩, rfl⟩)
      have hpq : q = q' := Fin.ext (by have := q.2; have := q'.2; omega)
      subst hpq; rw [sigmaBlockDiagEquiv_apply_eq, jordanBlock_apply, Matrix.zero_apply]; simp
    · rw [sigmaBlockDiagEquiv_apply_ne _ e₀ hk, Matrix.zero_apply]

end JordanCanonicalForm

end Papers.arxiv_2409_11125
