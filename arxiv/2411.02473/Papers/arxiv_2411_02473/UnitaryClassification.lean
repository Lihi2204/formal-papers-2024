module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, "Schmidt Decomposition of
   Multipartite States", arXiv:2411.02473 (v1), https://arxiv.org/abs/2411.02473. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Mathlib.Combinatorics.Enumerative.Composition
public import Papers.arxiv_2411_02473.MatrixBackground
public import Papers.arxiv_2411_02473.ReducedDensity

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Local Unitary Classification, Qubit Bounds, and Tensor Products of Schmidt States

Formalizes Section 5 classification, qubit bounds, tensor product Schmidt dimensions, and Figure 1
(`Schmidt.png`) of `arXiv:2411.02473v1` inside `Papers.«arxiv-2411.02473»`.

## Main declarations

- Local unitaries & `thm:multiUnitary`: `localUnitaryAct`, `LocalUnitaryEquiv`,
  `schmidtCoeffs_perm_eq_of_hasSchmidtDecompOfRank`, `exists_localUnitary_eq_iff_same_pos_coeffs`,
  `localUnitaryEquiv_iff_perm_coeffs`, `schmidtBasisEquiv`, `schmidtBasisEquiv_equivariant`.
- Bipartite & 2-qubit: `isSchmidtDecomposable_bipartite`, `twoQubitKet00`, `twoQubitKet11`,
  `twoQubit_schmidtNumber_eq_one_localUnitaryEquiv`, `twoQubit_rank_two_basis_localUnitaryAct`,
  `twoQubit_schmidtNumber_eq_two_localUnitaryEquiv`.
- Qubits: `n_qubit_partitioned_schmidt_rank_le`, `three_qubit_schmidt_rank_le_two`,
  `three_qubit_no_schmidt_rank_three`, `threeQubitKet000`, `threeQubitKet111`,
  `threeQubit_partitioned_rank_one_basis_equiv`, `threeQubit_partitioned_rank_two_basis_equiv`,
  `equalBipartition`, `n_qubit_equal_bipartition_achieves_max`.
- Tensor products: `card_composition_length_eq_choose`, `tensorProductState`,
  `tensorCompositionPartition`, `hasPartitionedSchmidtDecompOfRank_tensorProductState`,
  `groupedTensorProductState`, `hasSchmidtDimension_groupedTensorProductState`,
  `tensorProduct_schmidtDimension_ways`, `counterexample_linear_comb_alpha_zero`.

## Source correspondence

- `main.tex` (`arXiv:2411.02473v1`): Section 5 (lines 469–512,
  642–668) and Figure 1 (`Schmidt.png`).

## Formalization notes

- `counterexample_linear_comb_alpha_zero`: omitting `α ≠ 0` breaks `Sch(ψ) ≥ |Sch(φ) - Sch(γ)|`
  at `main.tex:612–617` (`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2411_02473

open scoped BigOperators ComplexOrder Matrix

private lemma unitary_mul_conj {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) : (U : Matrix α α ℂ) * (U : Matrix α α ℂ)ᴴ = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.prop
private lemma conj_mul_unitary {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) : (U : Matrix α α ℂ)ᴴ * (U : Matrix α α ℂ) = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.prop
private lemma stateNormSq_eq_dotProduct {α : Type*} [Fintype α] (ψ : α → ℂ) :
    (stateNormSq ψ : ℂ) = dotProduct (star ψ) ψ := by
  simp only [stateNormSq_apply, Complex.ofReal_sum, dotProduct, Pi.star_apply, RCLike.star_def]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
private lemma card_le_of_isOrthonormalVecFamily_gen {α : Type*} [Fintype α] {r : ℕ}
    {u : Fin r → α → ℂ} (hu : IsOrthonormalVecFamily u) : r ≤ Fintype.card α := by
  simpa only [Fintype.card_fin, finrank_euclideanSpace] using
    ((isOrthonormalVecFamily_iff_orthonormal u).mp hu).linearIndependent.fintype_card_le_finrank
private lemma sum_prod_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] {r : ℕ} {u : ∀ i, Fin r → α i → ℂ}
    (hu : ∀ i, IsOrthonormalVecFamily (u i)) (l₁ l₂ : Fin r) :
    (∑ x : (∀ i, α i), ∏ i, star (u i l₁ (x i)) * u i l₂ (x i)) =
      if l₁ = l₂ then 1 else 0 := by
  rw [← Fintype.prod_sum (fun i (a : α i) ↦ star (u i l₁ a) * u i l₂ a)]
  have hi (i : ι) : (∑ a : α i, star (u i l₁ a) * u i l₂ a) = if l₁ = l₂ then 1 else 0 :=
    (isOrthonormalVecFamily_iff _).mp (hu i) l₁ l₂
  simp_rw [hi]; obtain ⟨i₀⟩ := ‹Nonempty ι›
  by_cases h : l₁ = l₂ <;> simp [h, Finset.prod_eq_zero (Finset.mem_univ i₀)]
private lemma sum_prod_bilinear {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] {r : ℕ} {u : ∀ i, Fin r → α i → ℂ}
    (hu : ∀ i, IsOrthonormalVecFamily (u i)) (c d : Fin r → ℂ) :
    (∑ x : (∀ i, α i), (∑ l, c l * ∏ i, u i l (x i)) *
        star (∑ l, d l * ∏ i, u i l (x i))) = ∑ l, c l * star (d l) := by
  simp only [star_sum, star_mul, star_prod, Fintype.sum_mul_sum]; rw [Finset.sum_comm]
  simp_rw [show ∀ l₁ : Fin r, (∑ x : (∀ i, α i), ∑ l₂ : Fin r, (c l₁ * ∏ i, u i l₁ (x i)) *
      ((∏ i, star (u i l₂ (x i))) * star (d l₂))) = ∑ l₂ : Fin r, c l₁ * star (d l₂) *
      ∑ x : (∀ i, α i), ∏ i, star (u i l₂ (x i)) * u i l₁ (x i) from fun l₁ ↦ by
    rw [Finset.sum_comm]; simp only [Finset.mul_sum, Finset.prod_mul_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
    sum_prod_orthonormal hu]; simp
private lemma sum_prod_linearComb_sq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] {r : ℕ} {u : ∀ i, Fin r → α i → ℂ}
    (hu : ∀ i, IsOrthonormalVecFamily (u i)) (lam : Fin r → ℝ) :
    (∑ x : (∀ i, α i), ‖∑ l : Fin r, (lam l : ℂ) * ∏ i, u i l (x i)‖ ^ 2) =
      ∑ l : Fin r, lam l ^ 2 := by
  rw [← stateNormSq_apply]; refine Complex.ofReal_injective ?_
  rw [stateNormSq_eq_dotProduct, dotProduct]; simp_rw [Pi.star_apply, mul_comm (star _)]
  simpa [Complex.ofReal_sum, Complex.star_def, Complex.conj_ofReal, sq] using
    sum_prod_bilinear hu (fun l ↦ (lam l : ℂ)) (fun l ↦ (lam l : ℂ))
private lemma partitionEquiv_apply_eq {n m : ℕ} {d : Fin n → ℕ} {π : Fin n → Fin m}
    (f : ∀ p : Fin m, PartitionPartIdx d π p) {k : Fin n} {p : Fin m} (hp : π k = p) :
    partitionEquiv d π f k = f p ⟨k, hp⟩ := by rw [partitionEquiv_apply]; cases hp; rfl
private lemma piIsometry_mulVec_product {m : ℕ} {α : Fin m → Type*}
    [∀ p, Fintype (α p)] [∀ p, DecidableEq (α p)]
    (U : ∀ p : Fin m, Matrix.unitaryGroup (α p) ℂ) (v : ∀ p : Fin m, α p → ℂ) :
    (Matrix.piIsometry (fun p ↦ (U p : Matrix (α p) (α p) ℂ))).mulVec
        (fun g ↦ ∏ p : Fin m, v p (g p)) =
      fun f ↦ ∏ p : Fin m, (U p : Matrix (α p) (α p) ℂ).mulVec (v p) (f p) := by
  ext f; simp only [Matrix.mulVec, dotProduct, Matrix.piIsometry_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun p a ↦ (U p : Matrix (α p) (α p) ℂ) (f p) a * v p a).symm
private lemma piIsometry_mulVec_linearComb {m r : ℕ} {α : Fin m → Type*}
    [∀ p, Fintype (α p)] [∀ p, DecidableEq (α p)]
    (U : ∀ p : Fin m, Matrix.unitaryGroup (α p) ℂ) (c : Fin r → ℂ)
    (g : Fin r → (∀ p : Fin m, α p) → ℂ) :
    (Matrix.piIsometry (fun p ↦ (U p : Matrix (α p) (α p) ℂ))).mulVec
        (fun f ↦ ∑ l : Fin r, c l * g l f) = fun f ↦ ∑ l : Fin r, c l *
        (Matrix.piIsometry (fun p ↦ (U p : Matrix (α p) (α p) ℂ))).mulVec (g l) f := by
  ext f; simp only [Matrix.mulVec, dotProduct, Matrix.piIsometry_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; simp only [mul_left_comm]
private lemma isOrthonormalVecFamily_constKet {r : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (emb : Fin r ↪ α) : IsOrthonormalVecFamily (fun l g ↦ if g = emb l then (1 : ℂ) else 0) :=
  (isOrthonormalVecFamily_iff _).mpr fun a b ↦ by
    simp only [dotProduct]; rw [Finset.sum_eq_single_of_mem (emb a) (Finset.mem_univ _)]
    · by_cases hab : a = b <;> simp [hab]
    · exact fun g _ hne ↦ by simp [hne]
private lemma ite_fun_eq_prod {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, DecidableEq (α i)] (x f : ∀ i, α i) :
    (if f = x then (1 : ℂ) else 0) = ∏ i, if f i = x i then 1 else 0 := by
  by_cases h : f = x
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right_iff.mpr fun hx ↦ absurd hx h]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
private lemma sum_finCongr_orthonormal {r a b : ℕ} (h : a = b) {v : Fin r → Fin b → ℂ}
    (hv : IsOrthonormalVecFamily v) (l₁ l₂ : Fin r) :
    (∑ x : Fin a, star (v l₁ (Fin.cast h x)) * v l₂ (Fin.cast h x)) =
      if l₁ = l₂ then 1 else 0 := by
  simpa [dotProduct, Pi.star_apply] using ((finCongr h).sum_comp
    (fun y ↦ star (v l₁ y) * v l₂ y)).trans ((isOrthonormalVecFamily_iff v).mp hv l₁ l₂)

/-! ### 1. Local unitary equivalence and `thm:multiUnitary` -/

/-- Local unitary `U` preserves `IsOrthonormalVecFamily` under column multiplication. -/
theorem isOrthonormalVecFamily_unitary_mulVec {α : Type*} [Fintype α] [DecidableEq α]
    {r : ℕ} (U : Matrix.unitaryGroup α ℂ) {v : Fin r → α → ℂ} (hv : IsOrthonormalVecFamily v) :
    IsOrthonormalVecFamily (fun l ↦ (U : Matrix α α ℂ).mulVec (v l)) :=
  (isOrthonormalVecFamily_iff _).mpr fun a b ↦ by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      conj_mul_unitary U, Matrix.one_mulVec]; exact (isOrthonormalVecFamily_iff v).mp hv a b
/-- Action of a tuple of local unitaries `U k ∈ U(d k)` on an `n`-partite state `φ`. -/
def localUnitaryAct {n : ℕ} {d : Fin n → ℕ}
    (U : ∀ k : Fin n, Matrix.unitaryGroup (Fin (d k)) ℂ)
    (φ : (∀ k : Fin n, Fin (d k)) → ℂ) : (∀ k : Fin n, Fin (d k)) → ℂ :=
  (Matrix.piIsometry (fun k ↦ (U k : Matrix (Fin (d k)) (Fin (d k)) ℂ))).mulVec φ
/-- Definitional expansion of `localUnitaryAct`. -/
theorem localUnitaryAct_def {n : ℕ} {d : Fin n → ℕ}
    (U : ∀ k : Fin n, Matrix.unitaryGroup (Fin (d k)) ℂ) (φ : (∀ k : Fin n, Fin (d k)) → ℂ) :
    localUnitaryAct U φ =
      (Matrix.piIsometry (fun k ↦ (U k : Matrix (Fin (d k)) (Fin (d k)) ℂ))).mulVec φ := by rfl
/-- Entrywise evaluation of `localUnitaryAct`. -/
@[simp, grind =] theorem localUnitaryAct_apply {n : ℕ} {d : Fin n → ℕ}
    (U : ∀ k : Fin n, Matrix.unitaryGroup (Fin (d k)) ℂ)
    (φ : (∀ k : Fin n, Fin (d k)) → ℂ) (x : ∀ k : Fin n, Fin (d k)) :
    localUnitaryAct U φ x = ∑ y : (∀ k : Fin n, Fin (d k)),
      (∏ k : Fin n, (U k : Matrix (Fin (d k)) (Fin (d k)) ℂ) (x k) (y k)) * φ y := by
  simp [localUnitaryAct_def, Matrix.mulVec, dotProduct, Matrix.piIsometry_apply]
/-- Local unitary action by the identity tuple fixes every state. -/
@[simp] theorem localUnitaryAct_one {n : ℕ} {d : Fin n → ℕ} (φ : (∀ k : Fin n, Fin (d k)) → ℂ) :
    localUnitaryAct (1 : ∀ k : Fin n, Matrix.unitaryGroup (Fin (d k)) ℂ) φ = φ := by
  ext x; rw [localUnitaryAct_apply, Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · simp [OneMemClass.coe_one]
  · exact fun y _ hy ↦ let ⟨k, hk⟩ := Function.ne_iff.mp hy; mul_eq_zero_of_left
      (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [OneMemClass.coe_one, hk.symm])) _
/-- Composition of local unitary actions corresponds to pointwise multiplication. -/
theorem localUnitaryAct_mul {n : ℕ} {d : Fin n → ℕ}
    (U V : ∀ k : Fin n, Matrix.unitaryGroup (Fin (d k)) ℂ) (φ : (∀ k : Fin n, Fin (d k)) → ℂ) :
    localUnitaryAct (U * V) φ = localUnitaryAct U (localUnitaryAct V φ) := by
  rw [localUnitaryAct_def, localUnitaryAct_def, localUnitaryAct_def, Matrix.mulVec_mulVec,
    Matrix.piIsometry_mul]; rfl
/-- Local unitary action on a product state transforms each tensor factor by `(U k).mulVec`. -/
theorem localUnitaryAct_product {n : ℕ} {d : Fin n → ℕ}
    (U : ∀ k : Fin n, Matrix.unitaryGroup (Fin (d k)) ℂ) (v : ∀ k : Fin n, Fin (d k) → ℂ) :
    localUnitaryAct U (fun y ↦ ∏ k : Fin n, v k (y k)) =
      fun x ↦ ∏ k : Fin n, (U k : Matrix (Fin (d k)) (Fin (d k)) ℂ).mulVec (v k) (x k) :=
  piIsometry_mulVec_product U v
/-- Squared norm of a state is invariant under `localUnitaryAct`. -/
theorem stateNormSq_localUnitaryAct {n : ℕ} {d : Fin n → ℕ}
    (U : ∀ k : Fin n, Matrix.unitaryGroup (Fin (d k)) ℂ) (φ : (∀ k : Fin n, Fin (d k)) → ℂ) :
    stateNormSq (localUnitaryAct U φ) = stateNormSq φ := Complex.ofReal_injective <| by
  rw [stateNormSq_eq_dotProduct, stateNormSq_eq_dotProduct, localUnitaryAct_def,
    Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.conjTranspose_mul_piIsometry_of_isometry _ fun k ↦ conj_mul_unitary (U k),
    Matrix.one_mulVec]
/-- Local unitary action preserves normalization. -/
theorem isNormalizedVec_localUnitaryAct {n : ℕ} {d : Fin n → ℕ}
    (U : ∀ k : Fin n, Matrix.unitaryGroup (Fin (d k)) ℂ)
    {φ : (∀ k : Fin n, Fin (d k)) → ℂ} (hφ : IsNormalizedVec φ) :
    IsNormalizedVec (localUnitaryAct U φ) := by
  rwa [isNormalizedVec_iff, stateNormSq_localUnitaryAct, ← isNormalizedVec_iff]
/-- Local unitary equivalence of two multipartite states on the same Hilbert space. -/
def LocalUnitaryEquiv {n : ℕ} {d : Fin n → ℕ} (ψ φ : (∀ k : Fin n, Fin (d k)) → ℂ) : Prop :=
  ∃ U : ∀ k : Fin n, Matrix.unitaryGroup (Fin (d k)) ℂ, ψ = localUnitaryAct U φ
/-- Definitional expansion of `LocalUnitaryEquiv`. -/
theorem localUnitaryEquiv_def {n : ℕ} {d : Fin n → ℕ} (ψ φ : (∀ k : Fin n, Fin (d k)) → ℂ) :
    LocalUnitaryEquiv ψ φ =
      ∃ U : ∀ k : Fin n, Matrix.unitaryGroup (Fin (d k)) ℂ, ψ = localUnitaryAct U φ := by rfl
/-- Characterization of `LocalUnitaryEquiv`. -/
@[simp, grind =] theorem localUnitaryEquiv_iff {n : ℕ} {d : Fin n → ℕ}
    (ψ φ : (∀ k : Fin n, Fin (d k)) → ℂ) : LocalUnitaryEquiv ψ φ ↔
      ∃ U : ∀ k : Fin n, Matrix.unitaryGroup (Fin (d k)) ℂ, ψ = localUnitaryAct U φ := by rfl
/-- `LocalUnitaryEquiv` is an equivalence relation. -/
theorem equivalence_localUnitaryEquiv {n : ℕ} {d : Fin n → ℕ} :
    Equivalence (LocalUnitaryEquiv (n := n) (d := d)) where
  refl ψ := ⟨1, (localUnitaryAct_one ψ).symm⟩
  symm := fun ⟨U, h⟩ ↦
    ⟨U⁻¹, by rw [h, ← localUnitaryAct_mul, inv_mul_cancel, localUnitaryAct_one]⟩
  trans := fun ⟨U, hU⟩ ⟨V, hV⟩ ↦ ⟨U * V, by rw [hU, hV, localUnitaryAct_mul]⟩
/-- Local unitaries preserve Schmidt decompositions with the same coefficients `lam`. -/
theorem hasSchmidtDecompWithCoeffs_localUnitaryAct {n r : ℕ} {d : Fin n → ℕ}
    (U : ∀ k : Fin n, Matrix.unitaryGroup (Fin (d k)) ℂ) {φ : (∀ k : Fin n, Fin (d k)) → ℂ}
    {lam : Fin r → ℝ} (hφ : HasSchmidtDecompWithCoeffs φ lam) :
    HasSchmidtDecompWithCoeffs (localUnitaryAct U φ) lam := by
  obtain ⟨hnonneg, u, hu, hφeq⟩ := (hasSchmidtDecompWithCoeffs_iff _ _).mp hφ
  refine (hasSchmidtDecompWithCoeffs_iff _ _).mpr ⟨hnonneg,
    fun k l ↦ (U k : Matrix (Fin (d k)) (Fin (d k)) ℂ).mulVec (u k l),
    fun k ↦ isOrthonormalVecFamily_unitary_mulVec (U k) (hu k), fun x ↦ ?_⟩
  rw [show φ = fun y ↦ ∑ l : Fin r, (lam l : ℂ) * ∏ k, u k l (y k) from funext hφeq,
    localUnitaryAct_def, piIsometry_mulVec_linearComb]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [← localUnitaryAct_def, localUnitaryAct_product U (fun k ↦ u k l)]

private lemma unitary_conj_marginal {n r : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    {ψ : (∀ k : Fin n, Fin (d k)) → ℂ} {lam : Fin r → ℝ}
    {u : ∀ k : Fin n, Fin r → Fin (d k) → ℂ} (hu : ∀ k, IsOrthonormalVecFamily (u k))
    (hψ : ∀ x, ψ x = ∑ l : Fin r, (lam l : ℂ) * ∏ k : Fin n, u k l (x k)) (k₀ : Fin n) :
    ∃ U : Matrix.unitaryGroup (Fin (d k₀)) ℂ,
      (U : Matrix _ _ ℂ)ᴴ * Matrix.marginal k₀ (pureDensity ψ) * (U : Matrix _ _ ℂ) =
        Matrix.diagonal fun i ↦ if h : i.1 < r then ((lam ⟨i.1, h⟩ ^ 2 : ℝ) : ℂ) else 0 := by
  have : Nonempty {j : Fin n // j ≠ k₀} := ⟨⟨⟨if k₀.1 = 0 then 1 else 0,
    by split_ifs <;> omega⟩, by simp [Fin.ext_iff]; split_ifs <;> omega⟩⟩
  let V := colFamilyMatrix (u k₀)
  have hM : Matrix.marginal k₀ (pureDensity ψ) =
      V * Matrix.diagonal (fun l ↦ ((lam l ^ 2 : ℝ) : ℂ)) * Vᴴ := by
    ext a b
    have hsp (a' l τ) : (∏ k, u k l ((Matrix.piSplitRight k₀
        (fun j ↦ Fin (d j))).symm (τ, a') k)) = u k₀ l a' * ∏ j, u j.1 l (τ j) := by
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ k₀, Matrix.piSplitRight_symm_apply_self]
      exact congrArg _ (Finset.prod_congr rfl fun j _ ↦
        congrArg (u j.1 l) (Matrix.piSplitRight_symm_apply_ne j.2 _ _))
    simp only [Matrix.marginal_apply, pureDensity_apply, hψ, hsp, ← mul_assoc]
    rw [sum_prod_bilinear (fun (j : {j : Fin n // j ≠ k₀}) ↦ hu j.1)
      (fun l ↦ (lam l : ℂ) * u k₀ l a) (fun l ↦ (lam l : ℂ) * u k₀ l b), Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, V, colFamilyMatrix_apply, Matrix.conjTranspose_apply,
      star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  obtain ⟨U, hU⟩ := exists_unitaryGroup_col_eq_of_isOrthonormalVecFamily (hu k₀)
  let Um : Matrix (Fin (d k₀)) (Fin (d k₀)) ℂ := U
  have hUV (i : Fin (d k₀)) (l : Fin r) : (Umᴴ * V) i l = if i.1 = l.1 then 1 else 0 := by
    have hl := lt_of_lt_of_le l.2 (card_le_of_isOrthonormalVecFamily (hu k₀))
    have hcol (a) : V a l = Um a ⟨l.1, hl⟩ := by simp [V, Um, hU l hl a]
    simpa [Matrix.mul_apply, Um, hcol, Matrix.one_apply, Fin.ext_iff] using
      congr_fun₂ (conj_mul_unitary U) i ⟨l.1, hl⟩
  refine ⟨U, ?_⟩
  rw [hM, show Umᴴ * (V * Matrix.diagonal (fun l ↦ ((lam l ^ 2 : ℝ) : ℂ)) * Vᴴ) * Um =
      (Umᴴ * V) * Matrix.diagonal (fun l ↦ ((lam l ^ 2 : ℝ) : ℂ)) * (Umᴴ * V)ᴴ by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]]
  ext i₁ i₂; rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply,
    hUV, apply_ite star, star_one, star_zero, Matrix.diagonal_apply]
  by_cases h1 : i₁.1 < r
  · rw [Finset.sum_eq_single_of_mem ⟨i₁.1, h1⟩ (Finset.mem_univ _) fun l _ hl ↦
      by simp [(Fin.val_ne_of_ne hl).symm]]; simp [h1, Fin.ext_iff, eq_comm]
  · simp [h1, show ∀ l : Fin r, i₁.1 ≠ l.1 from fun l ↦ by omega]
private lemma card_fiber_of_hasSchmidtDecompOfRank {n r : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    {ψ : (∀ k : Fin n, Fin (d k)) → ℂ} {lam : Fin r → ℝ}
    {u : ∀ k : Fin n, Fin r → Fin (d k) → ℂ} (hlam : ∀ l, 0 < lam l)
    (hu : ∀ k, IsOrthonormalVecFamily (u k))
    (hψ : ∀ x, ψ x = ∑ l : Fin r, (lam l : ℂ) * ∏ k : Fin n, u k l (x k))
    {c : ℝ} (hc : 0 < c) :
    (Matrix.marginal ⟨0, by omega⟩ (pureDensity ψ) - ((c ^ 2 : ℝ) : ℂ) • 1).rank +
        Fintype.card {l : Fin r // lam l = c} = d ⟨0, by omega⟩ := by
  classical
  let k₀ : Fin n := ⟨0, by omega⟩
  let M := Matrix.marginal k₀ (pureDensity ψ) - ((c ^ 2 : ℝ) : ℂ) • 1
  obtain ⟨U, hU⟩ := unitary_conj_marginal hn hu hψ k₀
  let Um : Matrix (Fin (d k₀)) (Fin (d k₀)) ℂ := U
  let w : Fin (d k₀) → ℂ := fun i ↦
    (if h : i.1 < r then ((lam ⟨i.1, h⟩ ^ 2 : ℝ) : ℂ) else 0) - ((c ^ 2 : ℝ) : ℂ)
  have hUMU : Umᴴ * M * Um = Matrix.diagonal w := by
    simp only [M, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Um, hU, conj_mul_unitary U]; ext i j; by_cases hij : i = j <;> simp [w, hij]
  have hz (i : Fin (d k₀)) : w i = 0 ↔ ∃ h : i.1 < r, lam ⟨i.1, h⟩ = c := by
    dsimp only [w]; split_ifs with hlt
    · rw [sub_eq_zero, Complex.ofReal_inj]; have := hlam ⟨i.1, hlt⟩
      exact ⟨fun h ↦ ⟨hlt, by nlinarith⟩, fun ⟨_, he⟩ ↦ by rw [he]⟩
    · simp only [zero_sub, neg_eq_zero, Complex.ofReal_eq_zero, sq_eq_zero_iff]
      exact ⟨fun h0 ↦ absurd h0 hc.ne', fun ⟨h, _⟩ ↦ absurd h hlt⟩
  have hrk : (Umᴴ * M * Um).rank = M.rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnit_det_of_left_inverse
        (conj_mul_unitary U)), Matrix.rank_mul_eq_right_of_isUnit_det _ _
        (Matrix.isUnit_det_of_right_inverse (conj_mul_unitary U))]
  rw [← hrk, hUMU, Matrix.rank_diagonal, Fintype.card_congr (⟨fun l ↦ ⟨⟨l.1.1,
        lt_of_lt_of_le l.1.2 (card_le_of_isOrthonormalVecFamily (hu k₀))⟩,
        (hz _).mpr ⟨l.1.2, l.2⟩⟩,
      fun i ↦ ⟨⟨i.1.1, ((hz i.1).mp i.2).1⟩, ((hz i.1).mp i.2).2⟩,
      fun _ ↦ Subtype.ext (Fin.ext rfl), fun _ ↦ Subtype.ext (Fin.ext rfl)⟩ :
        {l : Fin r // lam l = c} ≃ {i : Fin (d k₀) // w i = 0}),
    Fintype.card_subtype_compl (fun i : Fin (d k₀) ↦ w i = 0), Fintype.card_fin]
  convert Nat.sub_add_cancel (Fintype.card_subtype_le (fun i : Fin (d k₀) ↦ w i = 0)) <;>
    simp [k₀]
/-- For `n ≥ 2`, any two positive-coefficient Schmidt decompositions of the same state have the
same rank and the same multiset of coefficients up to permutation. -/
theorem schmidtCoeffs_perm_eq_of_hasSchmidtDecompOfRank {n r₁ r₂ : ℕ} (hn : 2 ≤ n)
    {d : Fin n → ℕ} {ψ : (∀ k : Fin n, Fin (d k)) → ℂ} {lam₁ : Fin r₁ → ℝ} {lam₂ : Fin r₂ → ℝ}
    {u₁ : ∀ k : Fin n, Fin r₁ → Fin (d k) → ℂ} {u₂ : ∀ k : Fin n, Fin r₂ → Fin (d k) → ℂ}
    (hlam₁ : ∀ l, 0 < lam₁ l) (hlam₂ : ∀ l, 0 < lam₂ l)
    (hu₁ : ∀ k, IsOrthonormalVecFamily (u₁ k)) (hu₂ : ∀ k, IsOrthonormalVecFamily (u₂ k))
    (hψ₁ : ∀ x, ψ x = ∑ l : Fin r₁, (lam₁ l : ℂ) * ∏ k : Fin n, u₁ k l (x k))
    (hψ₂ : ∀ x, ψ x = ∑ l : Fin r₂, (lam₂ l : ℂ) * ∏ k : Fin n, u₂ k l (x k)) :
    r₁ = r₂ ∧ ∃ e : Fin r₁ ≃ Fin r₂, ∀ l, lam₁ l = lam₂ (e l) := by
  classical
  have hfiber (c : ℝ) : Nonempty ({l : Fin r₁ // lam₁ l = c} ≃ {l : Fin r₂ // lam₂ l = c}) :=
    if hc : 0 < c then ⟨Fintype.equivOfCardEq (by
      have := card_fiber_of_hasSchmidtDecompOfRank hn hlam₁ hu₁ hψ₁ hc
      have := card_fiber_of_hasSchmidtDecompOfRank hn hlam₂ hu₂ hψ₂ hc; omega)⟩
    else ⟨@Equiv.equivOfIsEmpty _ _ ⟨fun l ↦ hc (l.2 ▸ hlam₁ l.1)⟩
      ⟨fun l ↦ hc (l.2 ▸ hlam₂ l.1)⟩⟩
  let φ (c : ℝ) := Classical.choice (hfiber c)
  let e := (Equiv.sigmaFiberEquiv lam₁).symm.trans
    ((Equiv.sigmaCongrRight φ).trans (Equiv.sigmaFiberEquiv lam₂))
  exact ⟨by simpa using Fintype.card_congr e, e, fun l ↦ (φ (lam₁ l) ⟨l, rfl⟩).2.symm⟩
/-- Two Schmidt decomposable multipartite states are locally unitarily equivalent iff they admit
Schmidt decompositions with the same positive coefficients. -/
theorem exists_localUnitary_eq_iff_same_pos_coeffs {n : ℕ} {d : Fin n → ℕ}
    {ψ φ : (∀ k : Fin n, Fin (d k)) → ℂ}
    (hψ : IsSchmidtDecomposable ψ) (hφ : IsSchmidtDecomposable φ) :
    LocalUnitaryEquiv ψ φ ↔ ∃ (r : ℕ) (lam : Fin r → ℝ), (∀ l, 0 < lam l) ∧
      HasSchmidtDecompWithCoeffs ψ lam ∧ HasSchmidtDecompWithCoeffs φ lam := by
  constructor
  · rintro ⟨U, rfl⟩; obtain ⟨r, hr⟩ := (isSchmidtDecomposable_iff φ).mp hφ
    obtain ⟨lam, u, hlam, hu, hφeq⟩ := (hasSchmidtDecompOfRank_iff φ r).mp hr
    have hφc := (hasSchmidtDecompWithCoeffs_iff φ lam).mpr ⟨fun l ↦ (hlam l).le, u, hu, hφeq⟩
    exact ⟨r, lam, hlam, hasSchmidtDecompWithCoeffs_localUnitaryAct U hφc, hφc⟩
  · rintro ⟨r, lam, _, hψc, hφc⟩
    obtain ⟨_, u, hu, hψeq⟩ := (hasSchmidtDecompWithCoeffs_iff ψ lam).mp hψc
    obtain ⟨_, v, hv, hφeq⟩ := (hasSchmidtDecompWithCoeffs_iff φ lam).mp hφc
    choose U hU using fun k ↦ exists_unitaryGroup_map_orthonormal (hu k) (hv k)
    refine (localUnitaryEquiv_iff ψ φ).mpr ⟨U, funext fun x ↦ ?_⟩
    rw [show φ = fun y ↦ ∑ l : Fin r, (lam l : ℂ) * ∏ k, v k l (y k) from funext hφeq,
      localUnitaryAct_def, piIsometry_mulVec_linearComb, hψeq x]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [← localUnitaryAct_def, localUnitaryAct_product U (fun k ↦ v k l)]
      exact congrArg _ (Finset.prod_congr rfl fun k _ ↦ by rw [hU k l])
/-- **Theorem (`thm:multiUnitary`, `main.tex:470–494`)**: for `n ≥ 2` and positive-coefficient
Schmidt decompositions of `ψ` and `φ`, `ψ` and `φ` are locally unitarily equivalent iff their
positive Schmidt coefficients agree up to a permutation `Fin rψ ≃ Fin rφ`. -/
theorem localUnitaryEquiv_iff_perm_coeffs {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    {ψ φ : (∀ k : Fin n, Fin (d k)) → ℂ} {rψ rφ : ℕ} {lamψ : Fin rψ → ℝ} {lamφ : Fin rφ → ℝ}
    (hψ_pos : ∀ l, 0 < lamψ l) (hφ_pos : ∀ l, 0 < lamφ l)
    (hψ : HasSchmidtDecompWithCoeffs ψ lamψ) (hφ : HasSchmidtDecompWithCoeffs φ lamφ) :
    LocalUnitaryEquiv ψ φ ↔ ∃ e : Fin rψ ≃ Fin rφ, ∀ l, lamψ l = lamφ (e l) := by
  obtain ⟨_, uψ, huψ, hψeq⟩ := (hasSchmidtDecompWithCoeffs_iff ψ lamψ).mp hψ
  obtain ⟨_, uφ, huφ, hφeq⟩ := (hasSchmidtDecompWithCoeffs_iff φ lamφ).mp hφ
  constructor
  · rintro ⟨U, rfl⟩
    obtain ⟨_, u', hu', hacteq⟩ :=
      (hasSchmidtDecompWithCoeffs_iff _ _).mp (hasSchmidtDecompWithCoeffs_localUnitaryAct U hφ)
    exact (schmidtCoeffs_perm_eq_of_hasSchmidtDecompOfRank hn hψ_pos hφ_pos
      huψ hu' hψeq hacteq).2
  · rintro ⟨e, he⟩
    have hφc : HasSchmidtDecompWithCoeffs φ lamψ := by
      refine (hasSchmidtDecompWithCoeffs_iff φ lamψ).mpr ⟨fun l ↦ (hψ_pos l).le,
        fun k l ↦ uφ k (e l), fun k ↦ (isOrthonormalVecFamily_iff _).mpr fun a b ↦ by
          simpa [e.apply_eq_iff_eq] using (isOrthonormalVecFamily_iff _).mp (huφ k) (e a) (e b),
        fun x ↦ ?_⟩
      rw [hφeq x, ← Equiv.sum_comp e]; exact Finset.sum_congr rfl fun l _ ↦ by rw [he l]
    exact (exists_localUnitary_eq_iff_same_pos_coeffs
      (isSchmidtDecomposable_of_hasSchmidtDecompWithCoeffs hψ)
      (isSchmidtDecomposable_of_hasSchmidtDecompWithCoeffs hφ)).mpr
      ⟨rψ, lamψ, hψ_pos, hψ, hφc⟩

/-- Every orthonormal family `v : Fin r → α → ℂ` is injective. -/
theorem injective_of_isOrthonormalVecFamily {r : ℕ} {α : Type*} [Fintype α]
    {v : Fin r → α → ℂ} (hv : IsOrthonormalVecFamily v) : Function.Injective v := by
  intro l₁ l₂ h; have h11 := (isOrthonormalVecFamily_iff v).mp hv l₁ l₁
  have h12 := (isOrthonormalVecFamily_iff v).mp hv l₁ l₂
  rw [← h, h11] at h12; by_contra hne; simp [hne] at h12
/-- Canonical pairwise bijection `Set.range (u k₁) ≃ Set.range (u k₂)` between subsystem
orthonormal Schmidt basis sets (Figure 1, `Schmidt.png`). -/
noncomputable def schmidtBasisEquiv {n r : ℕ} {d : Fin n → ℕ}
    (u : ∀ k : Fin n, Fin r → (Fin (d k) → ℂ))
    (hu : ∀ k, IsOrthonormalVecFamily (u k)) (k₁ k₂ : Fin n) :
    Set.range (u k₁) ≃ Set.range (u k₂) :=
  (Equiv.ofInjective (u k₁) (injective_of_isOrthonormalVecFamily (hu k₁))).symm.trans
    (Equiv.ofInjective (u k₂) (injective_of_isOrthonormalVecFamily (hu k₂)))
/-- Action of `schmidtBasisEquiv` on indexed basis vectors. -/
@[simp] theorem schmidtBasisEquiv_apply {n r : ℕ} {d : Fin n → ℕ}
    (u : ∀ k : Fin n, Fin r → (Fin (d k) → ℂ))
    (hu : ∀ k, IsOrthonormalVecFamily (u k)) (k₁ k₂ : Fin n) (l : Fin r) :
    schmidtBasisEquiv u hu k₁ k₂ ⟨u k₁ l, l, rfl⟩ = ⟨u k₂ l, l, rfl⟩ := by
  simp [schmidtBasisEquiv]
/-- Figure 1 (`Schmidt.png`) equivariance: local unitaries `U k` transport `schmidtBasisEquiv`
equivariantly. -/
theorem schmidtBasisEquiv_equivariant {n r : ℕ} {d : Fin n → ℕ}
    (u : ∀ k : Fin n, Fin r → (Fin (d k) → ℂ)) (hu : ∀ k, IsOrthonormalVecFamily (u k))
    (U : ∀ k : Fin n, Matrix.unitaryGroup (Fin (d k)) ℂ) (k₁ k₂ : Fin n) (l : Fin r) :
    let u' : ∀ k : Fin n, Fin r → (Fin (d k) → ℂ) :=
      fun k j ↦ (U k : Matrix (Fin (d k)) (Fin (d k)) ℂ).mulVec (u k j)
    have hu' : ∀ k, IsOrthonormalVecFamily (u' k) :=
      fun k ↦ isOrthonormalVecFamily_unitary_mulVec (U k) (hu k)
    schmidtBasisEquiv u' hu' k₁ k₂
        ⟨(U k₁ : Matrix (Fin (d k₁)) (Fin (d k₁)) ℂ).mulVec (u k₁ l), l, rfl⟩ =
      ⟨(U k₂ : Matrix (Fin (d k₂)) (Fin (d k₂)) ℂ).mulVec (u k₂ l), l, rfl⟩ :=
  schmidtBasisEquiv_apply _ _ k₁ k₂ l

/-! ### 2. Bipartite decomposability and two-qubit Schmidt basis classification -/

private def pairIdx {d : Fin 2 → ℕ} (i : Fin (d 0)) (j : Fin (d 1)) : ∀ k : Fin 2, Fin (d k)
  | 0 => i | 1 => j
/-- Every bipartite pure state admits a Schmidt decomposition. -/
theorem isSchmidtDecomposable_bipartite {d : Fin 2 → ℕ}
    (ψ : (∀ k : Fin 2, Fin (d k)) → ℂ) : IsSchmidtDecomposable ψ := by
  obtain ⟨P, Q, σ, hσ, _, _, hA⟩ :=
    exists_unitary_bidiagonalize_nonneg (Matrix.of fun i j ↦ ψ (pairIdx i j))
  let u : ∀ k : Fin 2, Fin (min (d 0) (d 1)) → (Fin (d k) → ℂ) := fun k l i ↦ match k with
    | 0 => (P : Matrix (Fin (d 0)) (Fin (d 0)) ℂ) i ⟨l.1, lt_of_lt_of_le l.2 (min_le_left _ _)⟩
    | 1 => (Q : Matrix (Fin (d 1)) (Fin (d 1)) ℂ) ⟨l.1, lt_of_lt_of_le l.2 (min_le_right _ _)⟩ i
  refine isSchmidtDecomposable_of_hasSchmidtDecompWithCoeffs
    ((hasSchmidtDecompWithCoeffs_iff ψ σ).mpr ⟨hσ, u, fun k ↦ (isOrthonormalVecFamily_iff _).mpr
      fun a b ↦ by
        fin_cases k
        · simpa [dotProduct, u, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using
            congr_fun₂ (conj_mul_unitary P) ⟨a.1, lt_of_lt_of_le a.2 (min_le_left _ _)⟩
              ⟨b.1, lt_of_lt_of_le b.2 (min_le_left _ _)⟩
        · simpa [dotProduct, u, Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm,
            Fin.ext_iff] using congr_fun₂ (unitary_mul_conj Q)
              ⟨b.1, lt_of_lt_of_le b.2 (min_le_right _ _)⟩
              ⟨a.1, lt_of_lt_of_le a.2 (min_le_right _ _)⟩,
      fun x ↦ by
        rw [show x = pairIdx (x 0) (x 1) from funext fun k ↦ by fin_cases k <;> rfl]
        simp_rw [Fin.prod_univ_two]; simpa [u, pairIdx, mul_assoc] using hA (x 0) (x 1)⟩)
/-- Two-qubit computational basis state `|00⟩`. -/
def twoQubitKet00 : (Fin 2 → Fin 2) → ℂ := compKet (![0, 0] : Fin 2 → Fin 2)
/-- Definitional expansion of `twoQubitKet00`. -/
theorem twoQubitKet00_def : twoQubitKet00 = compKet (![0, 0] : Fin 2 → Fin 2) := by rfl
/-- Entrywise evaluation of `twoQubitKet00`. -/
@[simp, grind =] theorem twoQubitKet00_apply (x : Fin 2 → Fin 2) :
    twoQubitKet00 x = if x = ![0, 0] then 1 else 0 := by rw [twoQubitKet00_def, compKet_apply]
/-- Two-qubit computational basis state `|11⟩`. -/
def twoQubitKet11 : (Fin 2 → Fin 2) → ℂ := compKet (![1, 1] : Fin 2 → Fin 2)
/-- Definitional expansion of `twoQubitKet11`. -/
theorem twoQubitKet11_def : twoQubitKet11 = compKet (![1, 1] : Fin 2 → Fin 2) := by rfl
/-- Entrywise evaluation of `twoQubitKet11`. -/
@[simp, grind =] theorem twoQubitKet11_apply (x : Fin 2 → Fin 2) :
    twoQubitKet11 x = if x = ![1, 1] then 1 else 0 := by rw [twoQubitKet11_def, compKet_apply]

private lemma piIsometry_constKet_basis {m r : ℕ} {α : Fin m → Type*}
    [∀ p, Fintype (α p)] [∀ p, DecidableEq (α p)] (emb : ∀ p, Fin r ↪ α p)
    {u : ∀ p, Fin r → α p → ℂ} (hu : ∀ p, IsOrthonormalVecFamily (u p)) :
    ∃ U : ∀ p, Matrix.unitaryGroup (α p) ℂ, ∀ l : Fin r,
      (Matrix.piIsometry (fun p ↦ (U p : Matrix _ _ ℂ))).mulVec
        (fun f ↦ if f = fun p ↦ emb p l then (1 : ℂ) else 0) =
        fun f ↦ ∏ p, u p l (f p) := by
  choose U hU using fun p ↦
    exists_unitaryGroup_map_orthonormal (hu p) (isOrthonormalVecFamily_constKet (emb p))
  refine ⟨U, fun l ↦ ?_⟩
  rw [show (fun f : ∀ p, α p ↦ if f = fun p ↦ emb p l then (1 : ℂ) else 0) =
      fun f ↦ ∏ p, if f p = emb p l then 1 else 0 from funext fun f ↦ ite_fun_eq_prod _ f,
    piIsometry_mulVec_product U (fun p g ↦ if g = emb p l then 1 else 0)]
  exact funext fun f ↦ Finset.prod_congr rfl fun p _ ↦ congr_fun (hU p l) (f p)
private lemma rank_one_piIsometry_const {m : ℕ} (hm : 1 ≤ m) {α : Fin m → Type*}
    [∀ p, Fintype (α p)] [∀ p, DecidableEq (α p)] (x₀ : ∀ p, α p) {ψ : (∀ p, α p) → ℂ}
    {lam : Fin 1 → ℝ} {u : ∀ p, Fin 1 → α p → ℂ} (hlam : 0 < lam 0)
    (hu : ∀ p, IsOrthonormalVecFamily (u p))
    (hψeq : ∀ f, ψ f = ∑ l : Fin 1, (lam l : ℂ) * ∏ p, u p l (f p))
    (hns : (∑ f : (∀ p, α p), ‖ψ f‖ ^ 2) = 1) :
    ∃ U : ∀ p, Matrix.unitaryGroup (α p) ℂ,
      ψ = (Matrix.piIsometry (fun p ↦ (U p : Matrix _ _ ℂ))).mulVec
        (fun f ↦ if f = x₀ then 1 else 0) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hlam0 : lam 0 = 1 := by
    have hsn := sum_prod_linearComb_sq hu lam; simp_rw [← hψeq, hns] at hsn
    simp at hsn; nlinarith [hlam]
  let emb (p : Fin m) : Fin 1 ↪ α p := ⟨fun _ ↦ x₀ p, fun a b _ ↦ Subsingleton.elim a b⟩
  obtain ⟨U, hU⟩ := piIsometry_constKet_basis emb hu
  have hU0 := hU 0; rw [show (fun p ↦ emb p 0) = x₀ from rfl] at hU0
  exact ⟨U, funext fun f ↦ by simpa [hψeq f, hlam0] using (congr_fun hU0 f).symm⟩

/-- Any normalized 2-qubit state of Schmidt rank `1` is locally unitarily equivalent to `|00⟩`. -/
theorem twoQubit_schmidtNumber_eq_one_localUnitaryEquiv {ψ : (Fin 2 → Fin 2) → ℂ}
    (hnorm : IsNormalizedVec ψ) (hsch : schmidtNumber ψ = 1) :
    LocalUnitaryEquiv ψ twoQubitKet00 := by
  have hr := hasSchmidtDecompOfRank_schmidtNumber (isSchmidtDecomposable_bipartite ψ)
  rw [hsch] at hr; obtain ⟨lam, u, hlam, hu, hψeq⟩ := (hasSchmidtDecompOfRank_iff ψ 1).mp hr
  obtain ⟨U, hU⟩ := rank_one_piIsometry_const (by decide : 1 ≤ 2) ![0, 0] (hlam 0) hu hψeq
    ((stateNormSq_apply ψ).symm.trans ((isNormalizedVec_iff ψ).mp hnorm))
  exact ⟨U, hU.trans <| congrArg _ (funext fun x ↦ by rw [twoQubitKet00_apply])⟩
/-- Every rank-2 orthonormal family pair on two qubits is mapped from `{|00⟩, |11⟩}` by local
unitaries. -/
theorem twoQubit_rank_two_basis_localUnitaryAct
    (u : ∀ _ : Fin 2, Fin 2 → Fin 2 → ℂ) (hu : ∀ k, IsOrthonormalVecFamily (u k)) :
    ∃ U : ∀ _ : Fin 2, Matrix.unitaryGroup (Fin 2) ℂ,
      ∀ j : Fin 2, localUnitaryAct U (compKet (fun _ ↦ j)) = fun x ↦ ∏ k, u k j (x k) := by
  obtain ⟨U, hU⟩ := piIsometry_constKet_basis (fun _ ↦ (Equiv.refl (Fin 2)).toEmbedding) hu
  exact ⟨U, fun j ↦ by simpa [localUnitaryAct_def, compKet_def, compKet_apply] using hU j⟩
/-- Any normalized 2-qubit state of Schmidt rank `2` is locally unitarily equivalent to
`λ₀ |00⟩ + λ₁ |11⟩` with `λ₀, λ₁ > 0` and `λ₀² + λ₁² = 1`. -/
theorem twoQubit_schmidtNumber_eq_two_localUnitaryEquiv
    {ψ : (Fin 2 → Fin 2) → ℂ} (hnorm : IsNormalizedVec ψ) (hsch : schmidtNumber ψ = 2) :
    ∃ lam : Fin 2 → ℝ, (∀ l, 0 < lam l) ∧ lam 0 ^ 2 + lam 1 ^ 2 = 1 ∧
      LocalUnitaryEquiv ψ (fun x ↦ (lam 0 : ℂ) * twoQubitKet00 x +
        (lam 1 : ℂ) * twoQubitKet11 x) := by
  have hr := hasSchmidtDecompOfRank_schmidtNumber (isSchmidtDecomposable_bipartite ψ)
  rw [hsch] at hr; obtain ⟨lam, u, hlam, hu, hψeq⟩ := (hasSchmidtDecompOfRank_iff ψ 2).mp hr
  have hsum : lam 0 ^ 2 + lam 1 ^ 2 = 1 := by
    have hsn := sum_prod_linearComb_sq hu lam; simp_rw [← hψeq] at hsn
    rw [← stateNormSq_apply, (isNormalizedVec_iff ψ).mp hnorm] at hsn
    simpa [Fin.sum_univ_two] using hsn.symm
  obtain ⟨U, hU⟩ := twoQubit_rank_two_basis_localUnitaryAct u hu; refine ⟨lam, hlam, hsum, U, ?_⟩
  rw [show (fun x ↦ (lam 0 : ℂ) * twoQubitKet00 x + (lam 1 : ℂ) * twoQubitKet11 x) =
      fun x ↦ ∑ l : Fin 2, (lam l : ℂ) * compKet (fun _ ↦ l) x from funext fun x ↦ by
      rw [Fin.sum_univ_two, show (fun _ : Fin 2 ↦ (0 : Fin 2)) = ![0, 0] from by decide,
        show (fun _ : Fin 2 ↦ (1 : Fin 2)) = ![1, 1] from by decide,
        twoQubitKet00_def, twoQubitKet11_def],
    localUnitaryAct_def, piIsometry_mulVec_linearComb]
  ext x; rw [hψeq x, Fin.sum_univ_two, Fin.sum_univ_two]; simp only [← localUnitaryAct_def, hU]

/-! ### 3. Three-qubit no-rank-3 & `n`-qubit `2^(n/2)` bound + tightness -/

private lemma card_partitionPartIdx_two {n m : ℕ} (π : Fin n → Fin m) (p : Fin m) :
    Fintype.card (PartitionPartIdx (fun _ ↦ 2) π p) =
      2 ^ Fintype.card {j : Fin n // π j = p} := by
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
/-- **Observation (`main.tex:510–512`)**: the Schmidt rank of an `n`-qubit state under any
`m`-partition (`m ≥ 2`) is bounded above by `2 ^ (n / 2)`. -/
theorem n_qubit_partitioned_schmidt_rank_le {n m : ℕ} (hm : 2 ≤ m)
    (π : Fin n → Fin m) (ψ : (Fin n → Fin 2) → ℂ) (r : ℕ)
    (hr : HasPartitionedSchmidtDecompOfRank π ψ r) : r ≤ 2 ^ (n / 2) := by
  obtain ⟨_, u, _, hu, _⟩ := (hasPartitionedSchmidtDecompOfRank_iff π ψ r).mp hr
  let c (p : Fin m) : ℕ := Fintype.card {j : Fin n // π j = p}
  let p₀ : Fin m := ⟨0, by omega⟩; let p₁ : Fin m := ⟨1, by omega⟩
  have hle_sum : c p₀ + c p₁ ≤ n := by
    rw [show n = ∑ p : Fin m, c p by rw [← Fintype.card_sigma,
        Fintype.card_congr (Equiv.sigmaFiberEquiv π), Fintype.card_fin],
      ← Finset.sum_pair (show p₀ ≠ p₁ by simp [p₀, p₁, Fin.ext_iff])]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hle (p : Fin m) : r ≤ 2 ^ c p := by
    simpa [card_partitionPartIdx_two π p] using card_le_of_isOrthonormalVecFamily_gen (hu p)
  exact (hle (if c p₀ ≤ c p₁ then p₀ else p₁)).trans
    (Nat.pow_le_pow_right (by decide) (by split_ifs <;> omega))
/-- **Observation (`main.tex:507–509`)**: every partitioned three-qubit Schmidt decomposition has
rank at most `2`. -/
theorem three_qubit_schmidt_rank_le_two {m : ℕ} (hm : 2 ≤ m) (π : Fin 3 → Fin m)
    (ψ : (Fin 3 → Fin 2) → ℂ) (r : ℕ) (hr : HasPartitionedSchmidtDecompOfRank π ψ r) :
    r ≤ 2 := by simpa using n_qubit_partitioned_schmidt_rank_le hm π ψ r hr
/-- **Observation (`main.tex:507–509`)**: there are no Schmidt rank `3` states on a three-qubit
system under any partition into `m ≥ 2` subsystems. -/
theorem three_qubit_no_schmidt_rank_three {m : ℕ} (hm : 2 ≤ m) (π : Fin 3 → Fin m)
    (ψ : (Fin 3 → Fin 2) → ℂ) : ¬ HasPartitionedSchmidtDecompOfRank π ψ 3 := fun hr ↦
  by have := three_qubit_schmidt_rank_le_two hm π ψ 3 hr; omega
/-- Three-qubit computational basis state `|000⟩`. -/
def threeQubitKet000 : (Fin 3 → Fin 2) → ℂ := compKet (![0, 0, 0] : Fin 3 → Fin 2)
/-- Definitional expansion of `threeQubitKet000`. -/
theorem threeQubitKet000_def : threeQubitKet000 = compKet (![0, 0, 0] : Fin 3 → Fin 2) := by rfl
/-- Entrywise evaluation of `threeQubitKet000`. -/
@[simp, grind =] theorem threeQubitKet000_apply (x : Fin 3 → Fin 2) :
    threeQubitKet000 x = if x = ![0, 0, 0] then 1 else 0 := by
  rw [threeQubitKet000_def, compKet_apply]
/-- Three-qubit computational basis state `|111⟩`. -/
def threeQubitKet111 : (Fin 3 → Fin 2) → ℂ := compKet (![1, 1, 1] : Fin 3 → Fin 2)
/-- Definitional expansion of `threeQubitKet111`. -/
theorem threeQubitKet111_def : threeQubitKet111 = compKet (![1, 1, 1] : Fin 3 → Fin 2) := by rfl
/-- Entrywise evaluation of `threeQubitKet111`. -/
@[simp, grind =] theorem threeQubitKet111_apply (x : Fin 3 → Fin 2) :
    threeQubitKet111 x = if x = ![1, 1, 1] then 1 else 0 := by
  rw [threeQubitKet111_def, compKet_apply]
private lemma partitionEquiv_eq_const_iff {n m : ℕ} (π : Fin n → Fin m) (j : Fin 2)
    (f : ∀ p : Fin m, PartitionPartIdx (fun _ ↦ 2) π p) :
    partitionEquiv (fun _ ↦ 2) π f = (fun _ ↦ j) ↔ f = fun _ _ ↦ j :=
  ⟨fun h ↦ funext fun _ ↦ funext fun q ↦ by
      have hq := congr_fun h q.1; rwa [partitionEquiv_apply_eq f q.2] at hq,
   fun h ↦ funext fun _ ↦ by rw [partitionEquiv_apply, h]⟩
/-- Any normalized 3-qubit state with partitioned Schmidt rank `1` is partition-locally unitarily
equivalent to `|000⟩`. -/
theorem threeQubit_partitioned_rank_one_basis_equiv {m : ℕ} (hm : 1 ≤ m)
    (π : Fin 3 → Fin m) {ψ : (Fin 3 → Fin 2) → ℂ} (hnorm : IsNormalizedVec ψ)
    (hr : HasPartitionedSchmidtDecompOfRank π ψ 1) :
    ∃ U : ∀ p : Fin m, Matrix.unitaryGroup (PartitionPartIdx (fun _ ↦ 2) π p) ℂ,
      ψ ∘ partitionEquiv (fun _ ↦ 2) π =
        (Matrix.piIsometry (fun p ↦ (U p : Matrix _ _ ℂ))).mulVec
          (threeQubitKet000 ∘ partitionEquiv (fun _ ↦ 2) π) := by
  obtain ⟨lam, u, hlam, hu, hψeq⟩ := (hasPartitionedSchmidtDecompOfRank_iff π ψ 1).mp hr
  obtain ⟨U, hU⟩ := rank_one_piIsometry_const hm (fun _ _ ↦ 0) (hlam 0) hu hψeq <| by
    rw [(partitionEquiv (fun _ ↦ 2) π).sum_comp (fun x ↦ ‖ψ x‖ ^ 2), ← stateNormSq_apply,
      (isNormalizedVec_iff ψ).mp hnorm]
  refine ⟨U, hU.trans <| congrArg _ (funext fun f ↦ ?_)⟩
  simp only [Function.comp_apply, threeQubitKet000_apply,
    ← (by decide : (fun _ : Fin 3 ↦ (0 : Fin 2)) = ![0, 0, 0]), partitionEquiv_eq_const_iff]
/-- Any normalized 3-qubit state with partitioned Schmidt rank `2` is partition-locally unitarily
equivalent to `λ₀ |000⟩ + λ₁ |111⟩`. -/
theorem threeQubit_partitioned_rank_two_basis_equiv {m : ℕ} (hm : 1 ≤ m)
    (π : Fin 3 → Fin m) {ψ : (Fin 3 → Fin 2) → ℂ} (hnorm : IsNormalizedVec ψ)
    (hr : HasPartitionedSchmidtDecompOfRank π ψ 2) :
    ∃ (lam : Fin 2 → ℝ)
      (U : ∀ p : Fin m, Matrix.unitaryGroup (PartitionPartIdx (fun _ ↦ 2) π p) ℂ),
      (∀ l, 0 < lam l) ∧ lam 0 ^ 2 + lam 1 ^ 2 = 1 ∧
      ψ ∘ partitionEquiv (fun _ ↦ 2) π =
        (Matrix.piIsometry (fun p ↦ (U p : Matrix _ _ ℂ))).mulVec
          (fun f ↦ (lam 0 : ℂ) * threeQubitKet000 (partitionEquiv (fun _ ↦ 2) π f) +
            (lam 1 : ℂ) * threeQubitKet111 (partitionEquiv (fun _ ↦ 2) π f)) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨lam, u, hlam, hu, hψeq⟩ := (hasPartitionedSchmidtDecompOfRank_iff π ψ 2).mp hr
  have hpart (p : Fin m) : Nonempty {j : Fin 3 // π j = p} := Fintype.card_pos_iff.mp <|
    Nat.pos_of_ne_zero fun h0 ↦ by
      have hle := card_le_of_isOrthonormalVecFamily_gen (hu p)
      rw [card_partitionPartIdx_two, h0] at hle; omega
  have hns : lam 0 ^ 2 + lam 1 ^ 2 = 1 := by
    have hsn := sum_prod_linearComb_sq hu lam; simp_rw [← hψeq] at hsn
    rw [(partitionEquiv (fun _ ↦ 2) π).sum_comp (fun x ↦ ‖ψ x‖ ^ 2), ← stateNormSq_apply,
      (isNormalizedVec_iff ψ).mp hnorm] at hsn; simpa [Fin.sum_univ_two] using hsn.symm
  let emb (p : Fin m) : Fin 2 ↪ PartitionPartIdx (fun _ ↦ 2) π p :=
    ⟨fun l _ ↦ l, fun _ _ h ↦ let ⟨q⟩ := hpart p; congr_fun h q⟩
  obtain ⟨U, hU⟩ := piIsometry_constKet_basis emb hu; refine ⟨lam, U, hlam, hns, ?_⟩
  rw [show (fun f ↦ (lam 0 : ℂ) * threeQubitKet000 (partitionEquiv (fun _ ↦ 2) π f) +
        (lam 1 : ℂ) * threeQubitKet111 (partitionEquiv (fun _ ↦ 2) π f)) =
      fun f ↦ ∑ l : Fin 2, (lam l : ℂ) * if f = fun p ↦ emb p l then (1 : ℂ) else 0 from
      funext fun f ↦ by simp only [Fin.sum_univ_two, threeQubitKet000_apply,
        threeQubitKet111_apply, ← (by decide : (fun _ : Fin 3 ↦ (0 : Fin 2)) = ![0, 0, 0]),
        ← (by decide : (fun _ : Fin 3 ↦ (1 : Fin 2)) = ![1, 1, 1]),
        partitionEquiv_eq_const_iff, emb]; rfl, piIsometry_mulVec_linearComb]
  ext f; simp only [Function.comp_apply, hψeq f, Fin.sum_univ_two, hU]
/-- Equal bipartition of `n` qubits into `⌊n/2⌋` and `⌈n/2⌉` subsystems. -/
def equalBipartition (n : ℕ) : Fin n → Fin 2 := fun j ↦ if j.1 < n / 2 then 0 else 1
/-- Definitional expansion of `equalBipartition`. -/
theorem equalBipartition_def (n : ℕ) :
    equalBipartition n = fun j : Fin n ↦ if j.1 < n / 2 then 0 else 1 := by rfl
/-- Entrywise evaluation of `equalBipartition`. -/
@[simp, grind =] theorem equalBipartition_apply (n : ℕ) (j : Fin n) :
    equalBipartition n j = if j.1 < n / 2 then 0 else 1 := by rfl
private lemma card_equalBipartition (n : ℕ) :
    Fintype.card {j : Fin n // equalBipartition n j = 0} = n / 2 ∧
      Fintype.card {j : Fin n // equalBipartition n j = 1} = n - n / 2 := by
  have h0 : Fintype.card {j : Fin n // equalBipartition n j = 0} = n / 2 := by
    simpa using Fintype.card_congr (⟨fun j ↦ ⟨j.1.1, by
      have h := j.2; simp only [equalBipartition_apply] at h; split_ifs at h <;> simp_all⟩,
      fun k ↦ ⟨⟨k.1, by omega⟩, by simp [equalBipartition_apply, k.2]⟩,
      fun _ ↦ Subtype.ext (Fin.ext rfl), fun _ ↦ Fin.ext rfl⟩ :
        {j : Fin n // equalBipartition n j = 0} ≃ Fin (n / 2))
  have h1 : Fintype.card {j : Fin n // equalBipartition n j = 1} =
      Fintype.card {j : Fin n // ¬ equalBipartition n j = 0} := Fintype.card_congr
    (Equiv.subtypeEquivRight fun j ↦ by simp only [equalBipartition_apply]; split_ifs <;> decide)
  exact ⟨h0, by rw [h1, Fintype.card_subtype_compl, Fintype.card_fin, h0]⟩
/-- **Observation (`main.tex:510–512`)**: the maximum `n`-qubit Schmidt rank `2^(n/2)` is
achieved under `equalBipartition n`. -/
theorem n_qubit_equal_bipartition_achieves_max (n : ℕ) :
    ∃ ψ : (Fin n → Fin 2) → ℂ, IsNormalizedVec ψ ∧
      HasPartitionedSchmidtDecompOfRank (equalBipartition n) ψ (2 ^ (n / 2)) := by
  classical
  let r := 2 ^ (n / 2); have hr : 0 < r := Nat.pow_pos (by decide)
  have hc := card_equalBipartition n
  have hle : ∀ p : Fin 2, r ≤
      Fintype.card (PartitionPartIdx (fun _ ↦ 2) (equalBipartition n) p)
    | 0 => by rw [card_partitionPartIdx_two, hc.1]
    | 1 => by
      rw [card_partitionPartIdx_two, hc.2]; exact Nat.pow_le_pow_right (by decide) (by omega)
  let emb (p : Fin 2) := (Fin.castLEEmb (hle p)).trans (Fintype.equivFin _).symm.toEmbedding
  let u (p : Fin 2) (l : Fin r) (g : PartitionPartIdx (fun _ ↦ 2) (equalBipartition n) p) : ℂ :=
    if g = emb p l then 1 else 0
  let lam : Fin r → ℝ := fun _ ↦ (Real.sqrt (r : ℝ))⁻¹
  let e := partitionEquiv (fun _ ↦ 2) (equalBipartition n)
  let ψ : (Fin n → Fin 2) → ℂ := fun x ↦ ∑ l : Fin r, (lam l : ℂ) * ∏ p, u p l (e.symm x p)
  have hψeq (f) : ψ (e f) = ∑ l : Fin r, (lam l : ℂ) * ∏ p, u p l (f p) := by simp [ψ]
  have hu (p) : IsOrthonormalVecFamily (u p) := isOrthonormalVecFamily_constKet (emb p)
  refine ⟨ψ, ?_, (hasPartitionedSchmidtDecompOfRank_iff _ _ _).mpr
    ⟨lam, u, fun _ ↦ inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr)), hu, hψeq⟩⟩
  have hsn := sum_prod_linearComb_sq hu lam; simp_rw [← hψeq] at hsn
  rw [isNormalizedVec_iff, stateNormSq_apply, ← e.sum_comp (fun x ↦ ‖ψ x‖ ^ 2), hsn]
  simp [lam, inv_pow, Real.sq_sqrt (Nat.cast_nonneg r),
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hr.ne' : (r : ℝ) ≠ 0)]

/-! ### 4. Tensor product Schmidt dimension, compositions, and erratum counterexample -/

private lemma composition_length_eq_card_asSet {m : ℕ} (hm : 1 ≤ m) (c : Composition m) :
    c.length = (compositionAsSetEquiv m (compositionEquiv m c)).card + 1 := by
  let s := compositionAsSetEquiv m (compositionEquiv m c)
  let f : Fin (m - 1) ↪ Fin (m + 1) :=
    ⟨fun j ↦ ⟨j.1 + 1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)⟩
  have hmem : ((compositionAsSetEquiv m).symm s).boundaries =
      {0, Fin.last m} ∪ s.map f := by
    ext i
    simp only [compositionAsSetEquiv, Equiv.coe_fn_symm_mk, Set.mem_toFinset, Set.mem_ofPred_eq,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_map, f]
    constructor
    · rintro (rfl | rfl | ⟨j, hj, hji⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨j, hj, Fin.ext hji.symm⟩
    · rintro ((rfl | rfl) | ⟨j, hj, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨j, hj, rfl⟩)
  have hdisj : Disjoint ({0, Fin.last m} : Finset (Fin (m + 1))) (s.map f) :=
    Finset.disjoint_left.mpr fun x hx hxf ↦ by
      rcases Finset.mem_map.mp hxf with ⟨j, _, rfl⟩
      have hlt : j.1 < m - 1 := j.2
      have hv : (f j).1 = j.1 + 1 := rfl
      rcases Finset.mem_insert.mp hx with hx0 | hxlast
      · have := congrArg Fin.val hx0; simp only [Fin.val_zero] at this; omega
      · have := congrArg Fin.val (Finset.mem_singleton.mp hxlast)
        simp only [Fin.val_last] at this; omega
  have hne : (0 : Fin (m + 1)) ≠ Fin.last m := fun h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  have hcard : ((compositionAsSetEquiv m).symm s).boundaries.card = s.card + 2 := by
    rw [hmem, Finset.card_union_of_disjoint hdisj, Finset.card_pair hne, Finset.card_map, add_comm]
  have hlen : ((compositionAsSetEquiv m).symm s).length = s.card + 1 := by
    rw [CompositionAsSet.length, hcard]; omega
  rw [← Composition.toCompositionAsSet_length]
  change (compositionEquiv m c).length = s.card + 1
  rw [← (compositionAsSetEquiv m).symm_apply_apply (compositionEquiv m c)]
  exact hlen

/-- **Theorem (`main.tex:647, 662–668`)**: the number of compositions of `m` into `n` positive
parts equals `Nat.choose (m - 1) (n - 1)` for `1 ≤ n ≤ m`. -/
theorem card_composition_length_eq_choose {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    Fintype.card {c : Composition m // c.length = n} = Nat.choose (m - 1) (n - 1) := by
  classical
  have hm : 1 ≤ m := hn.trans hnm
  let e := (compositionEquiv m).trans (compositionAsSetEquiv m)
  let eqv : {c : Composition m // c.length = n} ≃
      ↥((Finset.univ : Finset (Fin (m - 1))).powersetCard (n - 1)) :=
    Equiv.subtypeEquiv e fun c ↦ by
      dsimp only [e]
      rw [Equiv.trans_apply, composition_length_eq_card_asSet hm c, Finset.mem_powersetCard]
      exact ⟨fun h ↦ ⟨Finset.subset_univ _, by omega⟩, fun ⟨_, h⟩ ↦ by omega⟩
  rw [Fintype.card_congr eqv, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]
/-- Combined local subsystem dimensions `dψ` and `dφ` on `Fin (m + n)`. -/
def tensorDims {m n : ℕ} (dψ : Fin m → ℕ) (dφ : Fin n → ℕ) : Fin (m + n) → ℕ :=
  fun k ↦ if h : k.1 < m then dψ ⟨k.1, h⟩ else dφ ⟨k.1 - m, by omega⟩
/-- Left projection of a combined tensor-product multi-index onto `Fin m`. -/
def tensorLeft {m n : ℕ} {dψ : Fin m → ℕ} {dφ : Fin n → ℕ}
    (z : ∀ k : Fin (m + n), Fin (tensorDims dψ dφ k)) (i : Fin m) : Fin (dψ i) :=
  Fin.cast (by simp [tensorDims, i.2]) (z ⟨i.1, by omega⟩)
/-- Right projection of a combined tensor-product multi-index onto `Fin n`. -/
def tensorRight {m n : ℕ} {dψ : Fin m → ℕ} {dφ : Fin n → ℕ}
    (z : ∀ k : Fin (m + n), Fin (tensorDims dψ dφ k)) (j : Fin n) : Fin (dφ j) :=
  Fin.cast (by simp [tensorDims]) (z ⟨m + j.1, by omega⟩)
/-- Tensor product `|ψ⟩ ⊗ |φ⟩` of an `m`-partite state `ψ` and an `n`-partite state `φ`. -/
def tensorProductState {m n : ℕ} {dψ : Fin m → ℕ} {dφ : Fin n → ℕ}
    (ψ : (∀ i : Fin m, Fin (dψ i)) → ℂ) (φ : (∀ j : Fin n, Fin (dφ j)) → ℂ) :
    (∀ k : Fin (m + n), Fin (tensorDims dψ dφ k)) → ℂ :=
  fun z ↦ ψ (tensorLeft z) * φ (tensorRight z)
/-- Definitional expansion of `tensorProductState`. -/
theorem tensorProductState_def {m n : ℕ} {dψ : Fin m → ℕ} {dφ : Fin n → ℕ}
    (ψ : (∀ i : Fin m, Fin (dψ i)) → ℂ) (φ : (∀ j : Fin n, Fin (dφ j)) → ℂ) :
    tensorProductState ψ φ = fun z ↦ ψ (tensorLeft z) * φ (tensorRight z) := by rfl
/-- Entrywise evaluation of `tensorProductState`. -/
@[simp, grind =] theorem tensorProductState_apply {m n : ℕ} {dψ : Fin m → ℕ} {dφ : Fin n → ℕ}
    (ψ : (∀ i : Fin m, Fin (dψ i)) → ℂ) (φ : (∀ j : Fin n, Fin (dφ j)) → ℂ)
    (z : ∀ k : Fin (m + n), Fin (tensorDims dψ dφ k)) :
    tensorProductState ψ φ z = ψ (tensorLeft z) * φ (tensorRight z) := by rfl
/-- Partition of `(m + n)` subsystems into `n` groups determined by a length-`n` composition
`c : {c : Composition m // c.length = n}`, pairing block `p` (of `c.1.blocksFun` sites from `ψ`)
with site `p` from `φ`. -/
def tensorCompositionPartition {m n : ℕ} (c : {c : Composition m // c.length = n}) :
    Fin (m + n) → Fin n :=
  fun k ↦ if h : k.1 < m then Fin.cast c.2 (c.1.index ⟨k.1, h⟩) else ⟨k.1 - m, by omega⟩
/-- Evaluation of `tensorCompositionPartition` on sites belonging to `φ`. -/
@[simp] theorem tensorCompositionPartition_right {m n : ℕ}
    (c : {c : Composition m // c.length = n}) (j : Fin n) :
    tensorCompositionPartition c ⟨m + j.1, by omega⟩ = j := by simp [tensorCompositionPartition]
/-- Number of `ψ`-sites placed into group `p` under `tensorCompositionPartition c` equals
`c.1.blocksFun (Fin.cast c.2.symm p)`. -/
theorem card_filter_tensorCompositionPartition_left {m n : ℕ}
    (c : {c : Composition m // c.length = n}) (p : Fin n) :
    (Finset.univ.filter fun i : Fin m ↦
      tensorCompositionPartition c ⟨i.1, by omega⟩ = p).card =
        c.1.blocksFun (Fin.cast c.2.symm p) := by
  let q₀ : Fin c.1.length := Fin.cast c.2.symm p
  have h1 : {i : Fin m // tensorCompositionPartition c ⟨i.1, by omega⟩ = p} ≃
      {x : Σ q : Fin c.1.length, Fin (c.1.blocksFun q) // x.1 = q₀} :=
    Equiv.subtypeEquiv c.1.blocksFinEquiv.symm fun i ↦ by
      simp [tensorCompositionPartition, i.2, Composition.blocksFinEquiv, Fin.ext_iff, q₀]
  have h2 : {x : Σ q : Fin c.1.length, Fin (c.1.blocksFun q) // x.1 = q₀} ≃
      Fin (c.1.blocksFun q₀) :=
    ⟨fun x ↦ Fin.cast (by rw [x.2]) x.1.2, fun t ↦ ⟨⟨q₀, t⟩, rfl⟩,
      fun ⟨⟨q, t⟩, hq⟩ ↦ Subtype.ext (Sigma.ext hq.symm ((Fin.heq_ext_iff (by rw [hq])).mpr rfl)),
      fun _ ↦ Fin.ext rfl⟩
  simpa [Fintype.card_subtype, q₀] using Fintype.card_congr (h1.trans h2)
/-- Distinct compositions `c₁ ≠ c₂` produce distinct partitions `tensorCompositionPartition`. -/
theorem tensorCompositionPartition_injective {m n : ℕ} :
    Function.Injective (tensorCompositionPartition (m := m) (n := n)) := fun c₁ c₂ h ↦ by
  have hb : ∀ p : Fin n,
      c₁.1.blocksFun (Fin.cast c₁.2.symm p) = c₂.1.blocksFun (Fin.cast c₂.2.symm p) :=
    fun p ↦ by
      rw [← card_filter_tensorCompositionPartition_left c₁ p,
        ← card_filter_tensorCompositionPartition_left c₂ p, h]
  refine Subtype.ext (Composition.ext (List.ext_getElem (c₁.2.trans c₂.2.symm) fun i hi₁ _ ↦ ?_))
  simpa [Composition.blocksFun] using hb ⟨i, c₁.2 ▸ hi₁⟩
/-- **Theorem (`main.tex:646–668`)**: for `c : {c : Composition m // c.length = n}`, if `ψ` and
`φ` have Schmidt ranks `kψ` and `kφ`, then `|ψ⟩ ⊗ |φ⟩` has a partitioned Schmidt decomposition of
rank `kψ * kφ` under `tensorCompositionPartition c`. -/
theorem hasPartitionedSchmidtDecompOfRank_tensorProductState
    {m n kψ kφ : ℕ} {dψ : Fin m → ℕ} {dφ : Fin n → ℕ}
    {ψ : (∀ i : Fin m, Fin (dψ i)) → ℂ} {φ : (∀ j : Fin n, Fin (dφ j)) → ℂ}
    (hψ : HasSchmidtDecompOfRank ψ kψ) (hφ : HasSchmidtDecompOfRank φ kφ)
    (c : {c : Composition m // c.length = n}) :
    HasPartitionedSchmidtDecompOfRank (tensorCompositionPartition c)
      (tensorProductState ψ φ) (kψ * kφ) := by
  classical
  let π := tensorCompositionPartition c; let eIdx := (finProdFinEquiv (m := kψ) (n := kφ)).symm
  obtain ⟨lamψ, uψ, hlamψ, huψ, hψeq⟩ := (hasSchmidtDecompOfRank_iff ψ kψ).mp hψ
  obtain ⟨lamφ, uφ, hlamφ, huφ, hφeq⟩ := (hasSchmidtDecompOfRank_iff φ kφ).mp hφ
  let lam : Fin (kψ * kφ) → ℝ := fun l ↦ lamψ (eIdx l).1 * lamφ (eIdx l).2
  let w (k : Fin (m + n)) (l : Fin (kψ * kφ)) (a : Fin (tensorDims dψ dφ k)) : ℂ :=
    if hk : k.1 < m then uψ ⟨k.1, hk⟩ (eIdx l).1 (Fin.cast (by simp [tensorDims, hk]) a)
    else uφ ⟨k.1 - m, by omega⟩ (eIdx l).2 (Fin.cast (by simp [tensorDims, hk]) a)
  let u : ∀ p : Fin n, Fin (kψ * kφ) → PartitionPartIdx (tensorDims dψ dφ) π p → ℂ :=
    fun p l g ↦ ∏ k : {k : Fin (m + n) // π k = p}, w k.1 l (g k)
  refine (hasPartitionedSchmidtDecompOfRank_iff π (tensorProductState ψ φ) (kψ * kφ)).mpr
    ⟨lam, u, fun l ↦ mul_pos (hlamψ _) (hlamφ _), fun p ↦ ?_, fun f ↦ ?_⟩
  · rw [isOrthonormalVecFamily_iff]; intro l₁ l₂
    simp only [dotProduct, Pi.star_apply, u, star_prod, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum fun (k : {k // π k = p}) a ↦ star (w k.1 l₁ a) * w k.1 l₂ a]
    simp_rw [show ∀ k : Fin (m + n), (∑ a, star (w k l₁ a) * w k l₂ a) = if hk : k.1 < m then
        if (eIdx l₁).1 = (eIdx l₂).1 then (1 : ℂ) else 0
      else if (eIdx l₁).2 = (eIdx l₂).2 then 1 else 0 from fun k ↦ by
      by_cases hk : k.1 < m <;> simp only [w, hk, ↓reduceDIte]
      · exact sum_finCongr_orthonormal _ (huψ ⟨k.1, hk⟩) _ _
      · exact sum_finCongr_orthonormal _ (huφ ⟨k.1 - m, by omega⟩) _ _]
    by_cases hl : l₁ = l₂
    · subst hl; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ (hl h).elim]
      rcases not_and_or.mp (fun h ↦ hl (eIdx.injective (Prod.ext h.1 h.2))) with h1 | h2
      · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by
          rw [card_filter_tensorCompositionPartition_left c p]
          exact c.1.one_le_blocksFun (Fin.cast c.2.symm p))
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨⟨i.1, by omega⟩, (Finset.mem_filter.mp hi).2⟩)
          (by simp [i.2, h1])
      · exact Finset.prod_eq_zero (Finset.mem_univ
          ⟨⟨m + p.1, by omega⟩, tensorCompositionPartition_right c p⟩) (by simp [h2])
  · rw [tensorProductState_apply, hψeq _, hφeq _, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type', ← eIdx.sum_comp]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show (∏ p, u p l (f p)) = ∏ k, w k l (partitionEquiv (tensorDims dψ dφ) π f k) by
        rw [← Fintype.prod_fiberwise π]; exact Finset.prod_congr rfl fun p _ ↦
          Finset.prod_congr rfl fun k _ ↦ by rw [partitionEquiv_apply_eq f k.2],
      Fin.prod_univ_add, mul_mul_mul_comm]
    refine congrArg₂ (· * ·) (by simp [lam]) (congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun i _ ↦ by simp only [w, Fin.val_castAdd, i.2, ↓reduceDIte]; rfl)
      (Finset.prod_congr rfl fun j _ ↦ by
        simp only [w, show ¬ (Fin.natAdd m j).1 < m by simp, ↓reduceDIte]
        exact (by rintro j₁ _ rfl a b hab; rw [Fin.ext hab] : ∀ {j₁ j₂ : Fin n}, j₁ = j₂ →
          ∀ {a : Fin (dφ j₁)} {b : Fin (dφ j₂)}, a.1 = b.1 →
            uφ j₁ (eIdx l).2 a = uφ j₂ (eIdx l).2 b) (Fin.ext (by simp)) rfl))
/-- Grouped subsystem dimensions of `|ψ⟩ ⊗ |φ⟩` under `tensorCompositionPartition c`. -/
def groupedTensorDims {m n : ℕ} (dψ : Fin m → ℕ) (dφ : Fin n → ℕ)
    (c : {c : Composition m // c.length = n}) (p : Fin n) : ℕ :=
  Fintype.card (PartitionPartIdx (tensorDims dψ dφ) (tensorCompositionPartition c) p)
/-- The `n`-partite grouped tensor product state on `∀ p : Fin n, Fin (groupedTensorDims ...)`. -/
noncomputable def groupedTensorProductState {m n : ℕ} {dψ : Fin m → ℕ} {dφ : Fin n → ℕ}
    (ψ : (∀ i : Fin m, Fin (dψ i)) → ℂ) (φ : (∀ j : Fin n, Fin (dφ j)) → ℂ)
    (c : {c : Composition m // c.length = n}) :
    (∀ p : Fin n, Fin (groupedTensorDims dψ dφ c p)) → ℂ :=
  fun y ↦ tensorProductState ψ φ (partitionEquiv (tensorDims dψ dφ)
    (tensorCompositionPartition c) (fun p ↦ (Fintype.equivFin _).symm (y p)))
/-- **Theorem (`main.tex:646–668`)**: for `2 ≤ n` and `c : {c : Composition m // c.length = n}`,
if `ψ` has Schmidt dimension `(m, kψ)` and `φ` has Schmidt dimension `(n, kφ)`, then
`groupedTensorProductState ψ φ c` has Schmidt dimension `(n, kψ * kφ)`. -/
theorem hasSchmidtDimension_groupedTensorProductState
    {m n kψ kφ : ℕ} (hn : 2 ≤ n) {dψ : Fin m → ℕ} {dφ : Fin n → ℕ}
    {ψ : (∀ i : Fin m, Fin (dψ i)) → ℂ} {φ : (∀ j : Fin n, Fin (dφ j)) → ℂ}
    (hψ : HasSchmidtDimension ψ m kψ) (hφ : HasSchmidtDimension φ n kφ)
    (c : {c : Composition m // c.length = n}) :
    HasSchmidtDimension (groupedTensorProductState ψ φ c) n (kψ * kφ) := by
  obtain ⟨_, hsψ, hkψ⟩ := (hasSchmidtDimension_iff ψ m kψ).mp hψ
  obtain ⟨_, hsφ, hkφ⟩ := (hasSchmidtDimension_iff φ n kφ).mp hφ
  obtain ⟨lam, u, hlam, hu, hpeq⟩ := (hasPartitionedSchmidtDecompOfRank_iff _ _ _).mp
    (hasPartitionedSchmidtDecompOfRank_tensorProductState
      (hkψ ▸ hasSchmidtDecompOfRank_schmidtNumber hsψ)
      (hkφ ▸ hasSchmidtDecompOfRank_schmidtNumber hsφ) c)
  let e (p : Fin n) := (Fintype.equivFin (PartitionPartIdx (tensorDims dψ dφ)
    (tensorCompositionPartition c) p)).symm
  have hr : HasSchmidtDecompOfRank (groupedTensorProductState ψ φ c) (kψ * kφ) :=
    (hasSchmidtDecompOfRank_iff _ _).mpr ⟨lam, fun p l i ↦ u p l (e p i), hlam,
      fun p ↦ (isOrthonormalVecFamily_iff _).mpr fun a b ↦
        ((e p).sum_comp _).trans ((isOrthonormalVecFamily_iff _).mp (hu p) a b),
      fun y ↦ hpeq (fun p ↦ e p (y p))⟩
  exact (hasSchmidtDimension_iff _ _ _).mpr ⟨rfl, (isSchmidtDecomposable_iff _).mpr
    ⟨kψ * kφ, hr⟩, (rank_eq_of_hasSchmidtDecompOfRank hn hr).symm⟩
/-- **Theorem (`main.tex:646–668`)**: for `2 ≤ n ≤ m`, if `ψ` has Schmidt dimension `(m, kψ)`
and `φ` has Schmidt dimension `(n, kφ)`, then there are `Nat.choose (m - 1) (n - 1)` distinct
groupings `tensorCompositionPartition c` (`c : {c : Composition m // c.length = n}`), each
yielding an `n`-partite grouped state `groupedTensorProductState ψ φ c` of Schmidt dimension
`(n, kψ * kφ)`. -/
theorem tensorProduct_schmidtDimension_ways
    {m n kψ kφ : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) {dψ : Fin m → ℕ} {dφ : Fin n → ℕ}
    {ψ : (∀ i : Fin m, Fin (dψ i)) → ℂ} {φ : (∀ j : Fin n, Fin (dφ j)) → ℂ}
    (hψ : HasSchmidtDimension ψ m kψ) (hφ : HasSchmidtDimension φ n kφ) :
    Fintype.card {c : Composition m // c.length = n} = Nat.choose (m - 1) (n - 1) ∧
      Function.Injective (tensorCompositionPartition (m := m) (n := n)) ∧
      ∀ c : {c : Composition m // c.length = n},
        HasSchmidtDimension (groupedTensorProductState ψ φ c) n (kψ * kφ) :=
  ⟨card_composition_length_eq_choose (by omega) hnm, tensorCompositionPartition_injective,
    fun c ↦ hasSchmidtDimension_groupedTensorProductState hn hψ hφ c⟩
/-- **Erratum counterexample (`main.tex:612–617`)**: omitting `α ≠ 0` breaks the literal
linear-combination lower bound `Sch(ψ) ≥ |Sch(φ) - Sch(γ)|`, witnessed by 2-qutrit maximally
entangled `φ`, `γ = |00⟩`, and `α = 0, β = 1, ψ = γ`. -/
theorem counterexample_linear_comb_alpha_zero :
    ∃ (ψ φ γ : (Fin 2 → Fin 3) → ℂ) (α β : ℂ),
      IsNormalizedVec φ ∧ IsNormalizedVec γ ∧ IsNormalizedVec ψ ∧
      IsSchmidtDecomposable φ ∧ IsSchmidtDecomposable γ ∧ IsSchmidtDecomposable ψ ∧
      schmidtNumber φ = 3 ∧ schmidtNumber γ = 1 ∧ schmidtNumber ψ = 1 ∧
      α = 0 ∧ β = 1 ∧ (∀ x, ψ x = α * φ x + β * γ x) ∧
      (schmidtNumber ψ : ℤ) < |(schmidtNumber φ : ℤ) - (schmidtNumber γ : ℤ)| := by
  let φ : (Fin 2 → Fin 3) → ℂ := fun x ↦ if x 0 = x 1 then (Real.sqrt 3 : ℂ)⁻¹ else 0
  let γ : (Fin 2 → Fin 3) → ℂ := compKet (![0, 0] : Fin 2 → Fin 3)
  let lam : Fin 3 → ℝ := fun _ ↦ (Real.sqrt 3)⁻¹
  let u : ∀ _ : Fin 2, Fin 3 → Fin 3 → ℂ := fun _ l i ↦ if i = l then 1 else 0
  have hu : ∀ k, IsOrthonormalVecFamily (u k) :=
    fun _ ↦ isOrthonormalVecFamily_constKet (Equiv.refl (Fin 3)).toEmbedding
  have hφeq (x : Fin 2 → Fin 3) : φ x = ∑ l : Fin 3, (lam l : ℂ) * ∏ k, u k l (x k) := by
    simp only [φ, lam, u, Fin.prod_univ_two, mul_ite, mul_one, mul_zero, Complex.ofReal_inv]
    rw [Finset.sum_eq_single (x 0) (fun l _ hl ↦ by simp [hl.symm]) (by simp)]
    by_cases hx : x 0 = x 1 <;> simp [hx, eq_comm]
  have hr3 : HasSchmidtDecompOfRank φ 3 := (hasSchmidtDecompOfRank_iff φ 3).mpr
    ⟨lam, u, fun _ ↦ inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)), hu, hφeq⟩
  have hnorm : IsNormalizedVec φ := by
    rw [isNormalizedVec_iff, stateNormSq_apply]; simp_rw [hφeq]
    rw [sum_prod_linearComb_sq hu]; simp [lam]
  have hsch : schmidtNumber φ = 3 := (rank_eq_of_hasSchmidtDecompOfRank (by decide) hr3).symm
  refine ⟨γ, φ, γ, 0, 1, hnorm, isNormalizedVec_compKet _, isNormalizedVec_compKet _,
    (isSchmidtDecomposable_iff φ).mpr ⟨3, hr3⟩, isSchmidtDecomposable_compKet _,
    isSchmidtDecomposable_compKet _, hsch, schmidtNumber_compKet _, schmidtNumber_compKet _,
    rfl, rfl, fun x ↦ by simp, by rw [hsch, schmidtNumber_compKet]; norm_num⟩

end Papers.arxiv_2411_02473
