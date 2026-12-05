module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingzhong Xu, "On Oliver's $p$-group
   conjecture for Sylow subgroups of unitary groups", arXiv:2412.02195 (v1),
   https://arxiv.org/abs/2412.02195. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PGroup.OliverSubgroup
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2412_02195.FlipTranspose
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.FieldTheory.Finite.PowAddSelf

/-!
# Even-Dimensional Defining-Characteristic Sylow Subgroups of Finite Unitary Groups

This module formalizes the even-dimensional defining-characteristic analysis ($n = 2m$,
$q = p^f$) of Xingzhong Xu, *On Oliver's $p$-group conjecture for Sylow subgroups of unitary
groups* (`arXiv:2412.02195v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main Definitions

* `Papers.arxiv_2412_02195.evenLowerUnitriangularUnitary`: the subgroup $\mathcal{S}$ of
  lower unitriangular matrices in $\Gamma_{2m}(Q_{2m}, \mathbb{F}_{q^2})$.
* `Papers.arxiv_2412_02195.evenBlockMat` and `Papers.arxiv_2412_02195.evenBlockElem`: the
  block-triangular element
  $$X_{D, P} = \begin{pmatrix} (\overline{D}^F)^{-1} & 0 \\ D P & D \end{pmatrix}$$
  parametrized by an $m \times m$ lower unitriangular matrix $D$ and a
  conjugate-skew-persymmetric $m \times m$ matrix $P$.
* `Papers.arxiv_2412_02195.evenNormalAbelianSubgroup` and
  `Papers.arxiv_2412_02195.evenComplementSubgroup`: the normal abelian subgroup
  $\mathcal{A} = \{X_{1, P}\}$ and complement $\mathcal{D} = \{X_{D, 0}\}$.
* `Papers.arxiv_2412_02195.lowerTransvectionBlockSubgroup` and
  `Papers.arxiv_2412_02195.evenTransvectionSubgroup`: the abelian normal subgroups
  $\mathcal{N}_{ij}$ of lower unitriangular matrices supported below row $i$ and up to column $j$
  ($j < i$) and their lifts
  $\widetilde{\mathcal{N}}_{ij} = \{X_{D, P} \mid D \in \mathcal{N}_{ij}\}$ in $\mathcal{S}$.

## Main Results

* `Papers.arxiv_2412_02195.mem_evenLowerUnitriangularUnitary_iff_exists_block`,
  `Papers.arxiv_2412_02195.natCard_evenLowerUnitriangularUnitary`,
  `Papers.arxiv_2412_02195.isPGroup_evenLowerUnitriangularUnitary`, and
  `Papers.arxiv_2412_02195.nonempty_evenLowerUnitriangularUnitary_mulEquiv_sylow`: block
  characterization, cardinality $q^{m(2m-1)}$, and Sylow $p$-subgroup isomorphism for
  $\mathcal{S} \le \Gamma_{2m}(Q_{2m}, \mathbb{F}_{q^2})$.
* `Papers.arxiv_2412_02195.evenBlockElem_mul`, `Papers.arxiv_2412_02195.evenBlockElem_inv`,
  `Papers.arxiv_2412_02195.evenBlockElem_commutator`, and
  `Papers.arxiv_2412_02195.evenLowerUnitriangularUnitaryMulEquivSemidirect`: multiplication,
  inversion, commutator laws, and the semidirect product decomposition
  $\mathcal{S} \simeq* \mathcal{A} \rtimes \mathcal{D}$.
* `Papers.arxiv_2412_02195.centralizer_evenNormalAbelianSubgroup_le`: self-centralizing
  property $C_{\mathcal{S}}(\mathcal{A}) \le \mathcal{A}$ for $m \ge 2$.
* `Papers.arxiv_2412_02195.oliverSubgroup_evenLowerUnitriangularUnitary_eq_top` and
  `Papers.arxiv_2412_02195.thompsonSubgroup_le_oliverSubgroup_evenLowerUnitriangularUnitary`:
  equality $\mathfrak{X}(\mathcal{S}) = \mathcal{S}$ and
  $J(\mathcal{S}) \le \mathfrak{X}(\mathcal{S})$ for all primes $p \ge 5$ and $f \ne 0$.
-/

@[expose] public section

namespace Papers.arxiv_2412_02195

open Matrix
open scoped commutatorElement

/-! ### Lower Unitriangular Operations and Block Indexing -/

section LowerUnitriangularOps

/-- The product of two lower unitriangular matrices is lower unitriangular. -/
theorem IsLowerUnitriangular.mul {m R : Type*} [Fintype m] [LinearOrder m] [Semiring R]
    {A B : Matrix m m R} (hA : IsLowerUnitriangular A) (hB : IsLowerUnitriangular B) :
    IsLowerUnitriangular (A * B) := by
  have hA0 : ∀ a b, a < b → A a b = 0 := fun _ _ hab ↦ hA.1 hab
  have hB0 : ∀ a b, a < b → B a b = 0 := fun _ _ hab ↦ hB.1 hab
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases lt_or_ge i k with hik | hki
    · rw [hA0 i k hik, zero_mul]
    · rw [hB0 k j (lt_of_le_of_lt hki hij), mul_zero]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hA.2 i, hB.2 i, mul_one]
    · intro k _ hki; rcases lt_or_gt_of_ne hki with hki' | hik'
      · rw [hB0 k i hki', mul_zero]
      · rw [hA0 i k hik', zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- If a unit `g : GL (Fin n) R` has lower unitriangular underlying matrix, so does `g⁻¹`. -/
theorem IsLowerUnitriangular.units_inv {n : ℕ} {R : Type*} [CommRing R]
    {g : GL (Fin n) R} (hg : IsLowerUnitriangular g.1) :
    IsLowerUnitriangular (g⁻¹ : GL (Fin n) R).1 := by
  set M := (g⁻¹ : GL (Fin n) R).1
  have hg0 : ∀ a b : Fin n, a < b → g.1 a b = 0 := fun _ _ hab ↦ hg.1 hab
  have hmul : g.1 * M = 1 := Units.mul_inv g
  have hstrict : ∀ (k : ℕ) (hk : k < n) (j : Fin n), (⟨k, hk⟩ : Fin n) < j → M ⟨k, hk⟩ j = 0 := by
    intro k; refine Nat.strong_induction_on k fun k ih hk j hij ↦ ?_
    have h0 : (g.1 * M) ⟨k, hk⟩ j = 0 := by rw [hmul, Matrix.one_apply_ne (ne_of_lt hij)]
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨k, hk⟩] at h0
    · rwa [hg.2 _, one_mul] at h0
    · intro l _ hli; rcases lt_or_gt_of_ne hli with hli' | hil'
      · rw [ih l.1 hli' l.2 j (lt_trans hli' hij), mul_zero]
      · rw [hg0 _ l hil', zero_mul]
    · intro hi; exact absurd (Finset.mem_univ _) hi
  refine ⟨fun i j hij ↦ hstrict i.1 i.2 j hij, fun i ↦ ?_⟩
  have h1 : (g.1 * M) i i = 1 := by rw [hmul, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at h1
  · rwa [hg.2 i, one_mul] at h1
  · intro l _ hli; rcases lt_or_gt_of_ne hli with hli' | hil'
    · rw [hstrict l.1 l.2 i hli', mul_zero]
    · rw [hg0 i l hil', zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- The nonsingular inverse `D⁻¹` of a lower unitriangular matrix over a commutative ring is
lower unitriangular. -/
theorem IsLowerUnitriangular.inv {n : ℕ} {R : Type*} [CommRing R]
    {D : Matrix (Fin n) (Fin n) R} (hD : IsLowerUnitriangular D) :
    IsLowerUnitriangular D⁻¹ := by
  let u : GL (Fin n) R := Matrix.GeneralLinearGroup.mk'' D hD.isUnit_det
  have hmul_inv : D * (u⁻¹ : GL (Fin n) R).1 = 1 := Units.mul_inv u
  rw [Matrix.inv_eq_right_inv hmul_inv]; exact hD.units_inv

/-- Canonical index splitting `Fin m ⊕ Fin m ≃ Fin (2 * m)`. -/
def evenSplitEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
  finSumFinEquiv.trans (finCongr (two_mul m).symm)

@[simp] theorem evenSplitEquiv_inl {m : ℕ} (i : Fin m) :
    evenSplitEquiv m (Sum.inl i) = ⟨i.1, by omega⟩ := by ext; rfl
@[simp] theorem evenSplitEquiv_inr {m : ℕ} (i : Fin m) :
    evenSplitEquiv m (Sum.inr i) = ⟨m + i.1, by omega⟩ := by ext; rfl
theorem evenSplitEquiv_rev_inl {m : ℕ} (i : Fin m) :
    (evenSplitEquiv m (Sum.inl i)).rev = evenSplitEquiv m (Sum.inr i.rev) := by
  have := i.2; apply Fin.ext; simp only [evenSplitEquiv_inl, evenSplitEquiv_inr, Fin.val_rev]; omega
theorem evenSplitEquiv_rev_inr {m : ℕ} (i : Fin m) :
    (evenSplitEquiv m (Sum.inr i)).rev = evenSplitEquiv m (Sum.inl i.rev) := by
  have := i.2; apply Fin.ext; simp only [evenSplitEquiv_inl, evenSplitEquiv_inr, Fin.val_rev]; omega

theorem reindex_skewDiagMatrix_even (m : ℕ) (R : Type*) [Semiring R] :
    Matrix.reindex (evenSplitEquiv m).symm (evenSplitEquiv m).symm (skewDiagMatrix (2 * m) R) =
      Matrix.fromBlocks 0 (skewDiagMatrix m R) (skewDiagMatrix m R) 0 := by
  ext (i | i) (j | j) <;>
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      skewDiagMatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      evenSplitEquiv_rev_inl, evenSplitEquiv_rev_inr, Equiv.apply_eq_iff_eq,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]

theorem fromBlocks_even_inl_inl {m : ℕ} {R : Type*} [Zero R]
    (B C D : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    Matrix.reindex (evenSplitEquiv m) (evenSplitEquiv m) (Matrix.fromBlocks B 0 C D)
      (evenSplitEquiv m (Sum.inl i)) (evenSplitEquiv m (Sum.inl j)) = B i j := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    fromBlocks_apply₁₁]

theorem fromBlocks_even_inl_inr {m : ℕ} {R : Type*} [Zero R]
    (B C D : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    Matrix.reindex (evenSplitEquiv m) (evenSplitEquiv m) (Matrix.fromBlocks B 0 C D)
      (evenSplitEquiv m (Sum.inl i)) (evenSplitEquiv m (Sum.inr j)) = 0 := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    fromBlocks_apply₁₂, Matrix.zero_apply]

theorem fromBlocks_even_inr_inr {m : ℕ} {R : Type*} [Zero R]
    (B C D : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    Matrix.reindex (evenSplitEquiv m) (evenSplitEquiv m) (Matrix.fromBlocks B 0 C D)
      (evenSplitEquiv m (Sum.inr i)) (evenSplitEquiv m (Sum.inr j)) = D i j := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    fromBlocks_apply₂₂]

theorem isLowerUnitriangular_reindex_fromBlocks_zero₁₂ {m : ℕ} {R : Type*} [Semiring R]
    (B C D : Matrix (Fin m) (Fin m) R) :
    IsLowerUnitriangular
        (Matrix.reindex (evenSplitEquiv m) (evenSplitEquiv m) (Matrix.fromBlocks B 0 C D)) ↔
      IsLowerUnitriangular B ∧ IsLowerUnitriangular D := by
  constructor
  · intro h
    refine ⟨⟨fun i j (hij : i < j) ↦ ?_, fun i ↦ ?_⟩, ⟨fun i j (hij : i < j) ↦ ?_, fun i ↦ ?_⟩⟩
    · rw [← fromBlocks_even_inl_inl B C D]
      exact h.1 (show (evenSplitEquiv m (Sum.inl i)).1 < (evenSplitEquiv m (Sum.inl j)).1 by
        simp only [evenSplitEquiv_inl, Fin.val_fin_lt]; exact hij)
    · rw [← fromBlocks_even_inl_inl B C D]; exact h.2 _
    · rw [← fromBlocks_even_inr_inr B C D]
      exact h.1 (show (evenSplitEquiv m (Sum.inr i)).1 < (evenSplitEquiv m (Sum.inr j)).1 by
        simp only [evenSplitEquiv_inr, add_lt_add_iff_left, Fin.val_fin_lt]; exact hij)
    · rw [← fromBlocks_even_inr_inr B C D]; exact h.2 _
  · rintro ⟨hB, hD⟩
    refine ⟨fun x y (hxy : x < y) ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨(i | i), rfl⟩ := (evenSplitEquiv m).surjective x <;>
        obtain ⟨(j | j), rfl⟩ := (evenSplitEquiv m).surjective y
      · rw [fromBlocks_even_inl_inl]; refine hB.1 ?_
        have hlt : (evenSplitEquiv m (Sum.inl i)).1 < (evenSplitEquiv m (Sum.inl j)).1 := hxy
        simp only [evenSplitEquiv_inl] at hlt; exact hlt
      · exact fromBlocks_even_inl_inr B C D i j
      · exfalso
        have hlt : (evenSplitEquiv m (Sum.inr i)).1 < (evenSplitEquiv m (Sum.inl j)).1 := hxy
        simp only [evenSplitEquiv_inr, evenSplitEquiv_inl] at hlt; omega
      · rw [fromBlocks_even_inr_inr]; refine hD.1 ?_
        have hlt : (evenSplitEquiv m (Sum.inr i)).1 < (evenSplitEquiv m (Sum.inr j)).1 := hxy
        simp only [evenSplitEquiv_inr] at hlt; exact show i.1 < j.1 by omega
    · obtain ⟨(i | i), rfl⟩ := (evenSplitEquiv m).surjective x
      · rw [fromBlocks_even_inl_inl]; exact hB.2 i
      · rw [fromBlocks_even_inr_inr]; exact hD.2 i

theorem map_fromBlocks {m n R S : Type*} (f : R → S)
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R) :
    (Matrix.fromBlocks A B C D).map f =
      Matrix.fromBlocks (A.map f) (B.map f) (C.map f) (D.map f) := by
  ext (i | i) (j | j) <;> rfl

theorem map_reindex {m n m' n' R S : Type*} (e₁ : m ≃ m') (e₂ : n ≃ n')
    (M : Matrix m n R) (f : R → S) :
    (Matrix.reindex e₁ e₂ M).map f = Matrix.reindex e₁ e₂ (M.map f) := by ext _ _; rfl

theorem reindex_mul {m n k m' n' k' R : Type*} [Fintype n] [Fintype n']
    [NonUnitalNonAssocSemiring R] (e₁ : m ≃ m') (e₂ : n ≃ n') (e₃ : k ≃ k')
    (A : Matrix m n R) (B : Matrix n k R) :
    Matrix.reindex e₁ e₃ (A * B) = Matrix.reindex e₁ e₂ A * Matrix.reindex e₂ e₃ B := by
  ext i j; simp only [Matrix.reindex_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp e₂.symm (fun x ↦ A (e₁.symm i) x * B x (e₃.symm j))).symm

end LowerUnitriangularOps

/-! ### Subgroup $\mathcal{S}$ and Block Element $X_{D, P}$ (Theorem 3.2) -/

section EvenBlockForm

/-- The subgroup $\mathcal{S} \le \Gamma_{2m}(Q_{2m}, \mathbb{F}_{q^2})$ of lower
unitriangular elements in the anti-diagonal unitary group. -/
def evenLowerUnitriangularUnitary (m p f : ℕ) [Fact p.Prime] :
    Subgroup (antiDiagUnitaryGroup (2 * m) p f) where
  carrier := {g | IsLowerUnitriangular g.1.1}
  mul_mem' ha hb := ha.mul hb
  one_mem' := isLowerUnitriangular_one
  inv_mem' ha := ha.units_inv

/-- Membership lemma for `evenLowerUnitriangularUnitary`. -/
theorem mem_evenLowerUnitriangularUnitary_iff {m p f : ℕ} [Fact p.Prime]
    (g : antiDiagUnitaryGroup (2 * m) p f) :
    g ∈ evenLowerUnitriangularUnitary m p f ↔ IsLowerUnitriangular g.1.1 :=
  Iff.rfl

/-- The $(2m) \times (2m)$ block matrix
$$X_{D, P} = \begin{pmatrix} (\overline{D}^F)^{-1} & 0 \\ D P & D \end{pmatrix}$$
over $\mathbb{F}_{q^2}$ (`GaloisField p (f * 2)`). -/
noncomputable def evenBlockMat (m p f : ℕ) [Fact p.Prime]
    (D P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) (GaloisField p (f * 2)) :=
  Matrix.reindex (evenSplitEquiv m) (evenSplitEquiv m)
    (Matrix.fromBlocks (flipTranspose (D.map (frobeniusConj p f)))⁻¹ 0 (D * P) D)

@[simp] theorem map_zero_frobenius {m p f : ℕ} [Fact p.Prime] :
    (0 : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))).map (frobeniusConj p f) = 0 := by
  ext _ _; exact map_zero (frobeniusConj p f)

@[simp] theorem map_one_frobenius {m p f : ℕ} [Fact p.Prime] :
    (1 : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))).map (frobeniusConj p f) = 1 :=
  Matrix.map_one (frobeniusConj p f) (map_zero _) (map_one _)

@[simp] theorem map_add_frobenius {m p f : ℕ} [Fact p.Prime]
    (A B : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))) :
    (A + B).map (frobeniusConj p f) = A.map (frobeniusConj p f) + B.map (frobeniusConj p f) := by
  ext _ _; exact map_add (frobeniusConj p f) _ _

private theorem matrix_inv_one {m : Type*} [Fintype m] [DecidableEq m]
    {R : Type*} [CommRing R] : (1 : Matrix m m R)⁻¹ = 1 :=
  Matrix.inv_eq_right_inv (Matrix.mul_one 1)

theorem transpose_zero_mat {m : ℕ} {R : Type*} [Zero R] :
    (0 : Matrix (Fin m) (Fin m) R)ᵀ = 0 := by ext _ _; rfl

theorem IsLowerUnitriangular.map_frobeniusConj {m p f : ℕ} [Fact p.Prime]
    {D : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))} (hD : IsLowerUnitriangular D) :
    IsLowerUnitriangular (D.map (frobeniusConj p f)) :=
  ⟨fun i j hij ↦ by rw [Matrix.map_apply, hD.1 hij, map_zero],
   fun i ↦ by rw [Matrix.map_apply, hD.2 i, map_one]⟩

theorem flipTranspose_inv_flipTranspose_map_frobeniusConj {m p f : ℕ} [Fact p.Prime]
    {D : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))} (hD : IsUnit D.det) :
    flipTranspose ((flipTranspose (D.map (frobeniusConj p f)))⁻¹) =
      D⁻¹.map (frobeniusConj p f) := by
  have hDF_unit : IsUnit (flipTranspose (D.map (frobeniusConj p f))).det := by
    have hdet : (D.map (frobeniusConj p f)).det = (frobeniusConj p f) D.det :=
      ((frobeniusConj p f).toRingHom.map_det D).symm
    have h1 : IsUnit (skewDiagMatrix m (GaloisField p (f * 2)) *
        (D.map (frobeniusConj p f))ᵀ * skewDiagMatrix m (GaloisField p (f * 2))).det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet]
      exact ((isUnit_det_skewDiagMatrix m _).mul (hD.map _)).mul (isUnit_det_skewDiagMatrix m _)
    rwa [skewDiag_mul_transpose_mul_skewDiag] at h1
  have h1 : D⁻¹.map (frobeniusConj p f) = (D.map (frobeniusConj p f))⁻¹ :=
    (Matrix.inv_eq_right_inv (A := D.map (frobeniusConj p f)) (by
      rw [← Matrix.map_mul, Matrix.mul_nonsing_inv D hD, map_one_frobenius])).symm
  have h2 : flipTranspose ((flipTranspose (D.map (frobeniusConj p f)))⁻¹) =
      (D.map (frobeniusConj p f))⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    apply Function.Involutive.injective flipTranspose_involutive
    rw [flipTranspose_mul, flipTranspose_involutive, flipTranspose_one,
      Matrix.nonsing_inv_mul _ hDF_unit]
  exact h2.trans h1.symm

theorem flipTranspose_map_frobeniusConj_inv {m p f : ℕ} [Fact p.Prime]
    {D : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))} (hD : IsUnit D.det) :
    flipTranspose (D⁻¹.map (frobeniusConj p f)) =
      (flipTranspose (D.map (frobeniusConj p f)))⁻¹ := by
  rw [← flipTranspose_inv_flipTranspose_map_frobeniusConj hD, flipTranspose_involutive]

theorem flipTranspose_map_frobeniusConj_inv_flipTranspose {m p f : ℕ} [Fact p.Prime]
    {D : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))} (hD : IsUnit D.det) :
    flipTranspose (((flipTranspose (D.map (frobeniusConj p f)))⁻¹).map (frobeniusConj p f)) =
      D⁻¹ := by
  rw [flipTranspose_map, flipTranspose_inv_flipTranspose_map_frobeniusConj hD]
  ext i j; simp only [Matrix.map_apply, frobeniusConj_frobeniusConj]

/-- `evenBlockMat m p f D P` is lower unitriangular whenever `D` is lower unitriangular. -/
theorem isLowerUnitriangular_evenBlockMat {m p f : ℕ} [Fact p.Prime]
    {D P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))} (hD : IsLowerUnitriangular D) :
    IsLowerUnitriangular (evenBlockMat m p f D P) :=
  (isLowerUnitriangular_reindex_fromBlocks_zero₁₂ _ _ _).mpr
    ⟨hD.map_frobeniusConj.flipTranspose.inv, hD⟩

/-- The zero matrix is conjugate-skew-persymmetric. -/
@[simp] theorem isConjSkewPersymmetric_zero (m p f : ℕ) [Fact p.Prime] :
    IsConjSkewPersymmetric p f (0 : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))) := by
  rw [isConjSkewPersymmetric_def]; ext i j; simp

/-- Sum of two conjugate-skew-persymmetric matrices is conjugate-skew-persymmetric. -/
theorem IsConjSkewPersymmetric.add {m p f : ℕ} [Fact p.Prime]
    {P₁ P₂ : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    (hP₁ : IsConjSkewPersymmetric p f P₁) (hP₂ : IsConjSkewPersymmetric p f P₂) :
    IsConjSkewPersymmetric p f (P₁ + P₂) := by
  rw [isConjSkewPersymmetric_def] at hP₁ hP₂ ⊢
  rw [map_add_frobenius, flipTranspose_add, hP₁, hP₂, neg_add]

/-- Negation of a conjugate-skew-persymmetric matrix is conjugate-skew-persymmetric. -/
theorem IsConjSkewPersymmetric.neg {m p f : ℕ} [Fact p.Prime]
    {P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    (hP : IsConjSkewPersymmetric p f P) :
    IsConjSkewPersymmetric p f (-P) := by
  rw [isConjSkewPersymmetric_def] at hP ⊢
  rw [Matrix.map_neg _ (map_neg _), flipTranspose_neg, hP]

theorem isConjSkewPersymmetric_sub {m p f : ℕ} [Fact p.Prime]
    {P₁ P₂ : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    (hP₁ : IsConjSkewPersymmetric p f P₁) (hP₂ : IsConjSkewPersymmetric p f P₂) :
    IsConjSkewPersymmetric p f (P₁ - P₂) := by
  rw [sub_eq_add_neg]; exact hP₁.add hP₂.neg

/-- Congruence $D^{-1} P (\overline{D}^F)^{-1}$ preserves conjugate-skew-persymmetry for
invertible $D$. -/
theorem IsConjSkewPersymmetric.inv_mul_mul_inv_flipTranspose {m p f : ℕ} [Fact p.Prime]
    {D P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    (hD : IsUnit D.det) (hP : IsConjSkewPersymmetric p f P) :
    IsConjSkewPersymmetric p f (D⁻¹ * P * (flipTranspose (D.map (frobeniusConj p f)))⁻¹) := by
  rw [isConjSkewPersymmetric_def] at hP ⊢
  rw [Matrix.map_mul, Matrix.map_mul, flipTranspose_mul, flipTranspose_mul,
    flipTranspose_map_frobeniusConj_inv_flipTranspose hD, hP,
    flipTranspose_map_frobeniusConj_inv hD, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

/-- Congruence $D P \overline{D}^F$ preserves conjugate-skew-persymmetry. -/
theorem IsConjSkewPersymmetric.mul_mul_flipTranspose {m p f : ℕ} [Fact p.Prime]
    {D P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    (hP : IsConjSkewPersymmetric p f P) :
    IsConjSkewPersymmetric p f (D * P * flipTranspose (D.map (frobeniusConj p f))) := by
  rw [isConjSkewPersymmetric_def] at hP ⊢
  have hmap_invol : (D.map (frobeniusConj p f)).map (frobeniusConj p f) = D := by
    ext i j; rw [Matrix.map_apply, Matrix.map_apply, frobeniusConj_frobeniusConj]
  rw [Matrix.map_mul, Matrix.map_mul, flipTranspose_mul, flipTranspose_mul,
    flipTranspose_map, flipTranspose_involutive, hP, hmap_invol,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

theorem evenBlockMat_unitary {m p f : ℕ} [Fact p.Prime]
    {D P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    (hD : IsLowerUnitriangular D) (hP : IsConjSkewPersymmetric p f P) :
    ((evenBlockMat m p f D P).map (frobeniusConj p f))ᵀ *
        skewDiagMatrix (2 * m) (GaloisField p (f * 2)) * evenBlockMat m p f D P =
      skewDiagMatrix (2 * m) (GaloisField p (f * 2)) := by
  let Q := skewDiagMatrix m (GaloisField p (f * 2))
  let B := (flipTranspose (D.map (frobeniusConj p f)))⁻¹
  have hQ2 : Q * Q = 1 := skewDiagMatrix_mul_self m (GaloisField p (f * 2))
  have hB_eq' : (B.map (frobeniusConj p f))ᵀ * Q = Q * D⁻¹ := by
    have hB' := flipTranspose_map_frobeniusConj_inv_flipTranspose (p := p) (f := f) hD.isUnit_det
    dsimp only [Q]; rw [← Matrix.one_mul ((B.map _)ᵀ * skewDiagMatrix m _), ← hQ2,
      Matrix.mul_assoc (skewDiagMatrix m _) (skewDiagMatrix m _) _,
      ← Matrix.mul_assoc (skewDiagMatrix m _) (B.map _)ᵀ _,
      skewDiag_mul_transpose_mul_skewDiag, hB']
  have hDF_eq :
      (D.map (frobeniusConj p f))ᵀ * Q = Q * flipTranspose (D.map (frobeniusConj p f)) := by
    dsimp only [Q]; rw [← skewDiag_mul_transpose_mul_skewDiag,
      ← Matrix.mul_assoc (skewDiagMatrix m _) (skewDiagMatrix m _ * _) _,
      ← Matrix.mul_assoc (skewDiagMatrix m _) (skewDiagMatrix m _) _, hQ2, Matrix.one_mul]
  have hPF_eq : (P.map (frobeniusConj p f))ᵀ * Q = -(Q * P) := by
    dsimp only [Q]; have hP' : flipTranspose (P.map (frobeniusConj p f)) = -P := hP
    rw [← Matrix.one_mul ((P.map _)ᵀ * skewDiagMatrix m _), ← hQ2,
      Matrix.mul_assoc (skewDiagMatrix m _) (skewDiagMatrix m _) _,
      ← Matrix.mul_assoc (skewDiagMatrix m _) (P.map _)ᵀ _,
      skewDiag_mul_transpose_mul_skewDiag, hP', Matrix.mul_neg]
  have hB_unit := hD.map_frobeniusConj.flipTranspose.isUnit_det
  have h1 : (B.map (frobeniusConj p f))ᵀ * Q * (D * P) +
      ((D * P).map (frobeniusConj p f))ᵀ * Q * B = 0 := by
    rw [hB_eq', Matrix.mul_assoc Q D⁻¹ (D * P), ← Matrix.mul_assoc D⁻¹ D P,
      Matrix.nonsing_inv_mul D hD.isUnit_det, Matrix.one_mul, Matrix.map_mul,
      Matrix.transpose_mul, Matrix.mul_assoc (P.map (frobeniusConj p f))ᵀ, hDF_eq,
      ← Matrix.mul_assoc (P.map (frobeniusConj p f))ᵀ Q, hPF_eq, Matrix.neg_mul, Matrix.neg_mul,
      Matrix.mul_assoc Q, Matrix.mul_assoc Q]; dsimp only [B]
    rw [Matrix.mul_assoc P,
      Matrix.mul_nonsing_inv (flipTranspose (D.map (frobeniusConj p f))) hB_unit,
      Matrix.mul_one, add_neg_cancel]
  have h2 : (B.map (frobeniusConj p f))ᵀ * Q * D = Q := by
    rw [hB_eq', Matrix.mul_assoc, Matrix.nonsing_inv_mul D hD.isUnit_det, Matrix.mul_one]
  have h3 : (D.map (frobeniusConj p f))ᵀ * Q * B = Q := by
    rw [hDF_eq, Matrix.mul_assoc]; dsimp only [B]
    rw [Matrix.mul_nonsing_inv (flipTranspose (D.map (frobeniusConj p f))) hB_unit, Matrix.mul_one]
  apply (Matrix.reindex (evenSplitEquiv m).symm (evenSplitEquiv m).symm).injective
  have h_blk : Matrix.reindex (evenSplitEquiv m).symm (evenSplitEquiv m).symm
      (evenBlockMat m p f D P) = Matrix.fromBlocks B 0 (D * P) D := by
    ext _ _; simp [evenBlockMat, Matrix.reindex_apply, B]
  rw [reindex_mul (evenSplitEquiv m).symm (evenSplitEquiv m).symm (evenSplitEquiv m).symm,
    reindex_mul (evenSplitEquiv m).symm (evenSplitEquiv m).symm (evenSplitEquiv m).symm,
    ← Matrix.transpose_reindex, ← map_reindex, h_blk, reindex_skewDiagMatrix_even,
    map_fromBlocks, map_zero_frobenius, Matrix.fromBlocks_transpose, transpose_zero_mat,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  change Matrix.fromBlocks
      (((D * P).map (frobeniusConj p f))ᵀ * Q * B + (B.map (frobeniusConj p f))ᵀ * Q * (D * P))
      ((B.map (frobeniusConj p f))ᵀ * Q * D) ((D.map (frobeniusConj p f))ᵀ * Q * B) 0 =
    Matrix.fromBlocks 0 Q Q 0
  rw [add_comm (((D * P).map (frobeniusConj p f))ᵀ * Q * B), h1, h2, h3]

/-- Construct the subgroup element $X_{D, P} \in \mathcal{S}$ from a lower unitriangular matrix
$D$ and a conjugate-skew-persymmetric matrix $P$. -/
noncomputable def evenBlockElem (m p f : ℕ) [Fact p.Prime]
    (D P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)))
    (hD : IsLowerUnitriangular D) (hP : IsConjSkewPersymmetric p f P) :
    evenLowerUnitriangularUnitary m p f :=
  ⟨⟨Matrix.GeneralLinearGroup.mk'' (evenBlockMat m p f D P)
      (isLowerUnitriangular_evenBlockMat hD).isUnit_det,
    evenBlockMat_unitary hD hP⟩,
   isLowerUnitriangular_evenBlockMat hD⟩

@[simp] theorem coe_evenBlockElem (m p f : ℕ) [Fact p.Prime]
    (D P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)))
    (hD : IsLowerUnitriangular D) (hP : IsConjSkewPersymmetric p f P) :
    (evenBlockElem m p f D P hD hP).1.1.1 = evenBlockMat m p f D P := rfl

/-- Extensionality for `evenBlockElem` via matrix equality. -/
theorem evenBlockElem_ext {m p f : ℕ} [Fact p.Prime]
    {D₁ P₁ D₂ P₂ : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    (hD₁ : IsLowerUnitriangular D₁) (hP₁ : IsConjSkewPersymmetric p f P₁)
    (hD₂ : IsLowerUnitriangular D₂) (hP₂ : IsConjSkewPersymmetric p f P₂)
    (hD : D₁ = D₂) (hP : P₁ = P₂) :
    evenBlockElem m p f D₁ P₁ hD₁ hP₁ = evenBlockElem m p f D₂ P₂ hD₂ hP₂ := by
  subst hD; subst hP; rfl

theorem evenBlockElem_one_zero (m p f : ℕ) [Fact p.Prime] :
    evenBlockElem m p f 1 0 isLowerUnitriangular_one (isConjSkewPersymmetric_zero m p f) = 1 := by
  apply Subtype.ext; apply Subtype.ext; apply Units.ext
  change evenBlockMat m p f 1 0 = 1
  dsimp only [evenBlockMat]
  rw [map_one_frobenius, flipTranspose_one, matrix_inv_one, Matrix.mul_zero]
  ext x y
  obtain ⟨(a | a), rfl⟩ := (evenSplitEquiv m).surjective x <;>
    obtain ⟨(b | b), rfl⟩ := (evenSplitEquiv m).surjective y <;>
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, evenSplitEquiv_inl, evenSplitEquiv_inr,
      Matrix.one_apply, Fin.ext_iff]

/-- Injectivity of `evenBlockMat` in `(D, P)` when `D₁` is lower unitriangular. -/
theorem evenBlockMat_injective {m p f : ℕ} [Fact p.Prime]
    {D₁ P₁ D₂ P₂ : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    (hD₁ : IsLowerUnitriangular D₁)
    (h : evenBlockMat m p f D₁ P₁ = evenBlockMat m p f D₂ P₂) :
    D₁ = D₂ ∧ P₁ = P₂ := by
  have hblocks :
      Matrix.fromBlocks (flipTranspose (D₁.map (frobeniusConj p f)))⁻¹ 0 (D₁ * P₁) D₁ =
        Matrix.fromBlocks (flipTranspose (D₂.map (frobeniusConj p f)))⁻¹ 0 (D₂ * P₂) D₂ := by
    simpa [evenBlockMat] using
      congrArg (Matrix.reindex (evenSplitEquiv m).symm (evenSplitEquiv m).symm) h
  have hD : D₁ = D₂ := by
    ext i j; simpa using congr_fun (congr_fun hblocks (Sum.inr i)) (Sum.inr j)
  have hDP : D₁ * P₁ = D₂ * P₂ := by
    ext i j; simpa using congr_fun (congr_fun hblocks (Sum.inr i)) (Sum.inl j)
  refine ⟨hD, ?_⟩; subst hD
  calc P₁ = (D₁⁻¹ * D₁) * P₁ := by rw [Matrix.nonsing_inv_mul D₁ hD₁.isUnit_det, Matrix.one_mul]
    _ = D₁⁻¹ * (D₁ * P₂) := by rw [Matrix.mul_assoc, hDP]
    _ = P₂ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul D₁ hD₁.isUnit_det, Matrix.one_mul]

/-- **Theorem 3.2 (Block form)**: an element of $\Gamma_{2m}(Q_{2m}, \mathbb{F}_{q^2})$ lies
in the lower unitriangular subgroup $\mathcal{S}$ if and only if it equals $X_{D, P}$ for a
unique pair $(D, P)$ with $D$ lower unitriangular and $P$ conjugate-skew-persymmetric. -/
theorem mem_evenLowerUnitriangularUnitary_iff_exists_block {m p f : ℕ} [Fact p.Prime]
    (g : antiDiagUnitaryGroup (2 * m) p f) :
    g ∈ evenLowerUnitriangularUnitary m p f ↔
      ∃! dp : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)) ×
        Matrix (Fin m) (Fin m) (GaloisField p (f * 2)),
        ∃ (hD : IsLowerUnitriangular dp.1) (hP : IsConjSkewPersymmetric p f dp.2),
          g = (evenBlockElem m p f dp.1 dp.2 hD hP).1 := by
  constructor
  · intro hg
    let K := GaloisField p (f * 2); let σ := frobeniusConj p f; let Q := skewDiagMatrix m K
    let M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K :=
      Matrix.reindex (evenSplitEquiv m).symm (evenSplitEquiv m).symm g.1.1
    let B := M.toBlocks₁₁; let E := M.toBlocks₁₂; let C := M.toBlocks₂₁; let D := M.toBlocks₂₂
    have hE : E = 0 := by
      ext i j; simp only [E, M, Matrix.toBlocks₁₂, Matrix.reindex_apply, Equiv.symm_symm,
        Matrix.of_apply, Matrix.zero_apply]
      refine hg.1 ?_; change (evenSplitEquiv m (Sum.inl i)).1 < (evenSplitEquiv m (Sum.inr j)).1
      simp; omega
    have hM_blocks : M = Matrix.fromBlocks B 0 C D := by
      rw [← hE]; exact (Matrix.fromBlocks_toBlocks M).symm
    have hg_reindex : Matrix.reindex (evenSplitEquiv m) (evenSplitEquiv m)
        (Matrix.fromBlocks B 0 C D) = g.1.1 := by rw [← hM_blocks]; ext i j; simp [M]
    have hD : IsLowerUnitriangular D :=
      ((isLowerUnitriangular_reindex_fromBlocks_zero₁₂ B C D).mp (hg_reindex ▸ hg)).2
    have hU : (M.map σ)ᵀ * Matrix.reindex (evenSplitEquiv m).symm (evenSplitEquiv m).symm
          (skewDiagMatrix (2 * m) K) * M =
        Matrix.reindex (evenSplitEquiv m).symm (evenSplitEquiv m).symm
          (skewDiagMatrix (2 * m) K) := by
      have h0 := congrArg (Matrix.reindex (evenSplitEquiv m).symm (evenSplitEquiv m).symm)
        ((mem_antiDiagUnitaryGroup_iff g.1).mp g.2)
      rw [reindex_mul (evenSplitEquiv m).symm (evenSplitEquiv m).symm (evenSplitEquiv m).symm,
        reindex_mul (evenSplitEquiv m).symm (evenSplitEquiv m).symm (evenSplitEquiv m).symm] at h0
      exact h0
    have hzero_map : (0 : Matrix (Fin m) (Fin m) K).map σ = 0 := by ext _ _; exact map_zero σ
    rw [hM_blocks, reindex_skewDiagMatrix_even, map_fromBlocks, hzero_map,
      Matrix.fromBlocks_transpose, transpose_zero_mat, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply] at hU
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at hU
    have h_star : (B.map σ)ᵀ * Q * C + (C.map σ)ᵀ * Q * B = 0 := by
      rw [add_comm]; ext i j; exact congr_fun (congr_fun hU (Sum.inl i)) (Sum.inl j)
    have h_dstar : (B.map σ)ᵀ * Q * D = Q := by
      ext i j; exact congr_fun (congr_fun hU (Sum.inl i)) (Sum.inr j)
    have hQ2 : Q * Q = 1 := skewDiagMatrix_mul_self m K
    have hBF_D : flipTranspose (B.map σ) * D = 1 := by
      rw [← skewDiag_mul_transpose_mul_skewDiag]
      change Q * (B.map σ)ᵀ * Q * D = 1
      rw [Matrix.mul_assoc Q (B.map σ)ᵀ Q, Matrix.mul_assoc Q ((B.map σ)ᵀ * Q) D, h_dstar, hQ2]
    have hBF_eq : flipTranspose (B.map σ) = D⁻¹ := (Matrix.inv_eq_left_inv hBF_D).symm
    have hB_eq : B = (flipTranspose (D.map σ))⁻¹ := by
      have h1 : B = flipTranspose ((D⁻¹).map σ) := by
        ext i j; have hij := congr_fun (congr_fun hBF_eq j.rev) i.rev
        simp only [flipTranspose_apply, Matrix.map_apply, Fin.rev_rev] at hij ⊢
        rw [← hij, frobeniusConj_frobeniusConj]
      rw [h1, flipTranspose_map_frobeniusConj_inv hD.isUnit_det]
    let P : Matrix (Fin m) (Fin m) K := D⁻¹ * C
    have hC_eq : C = D * P := by
      dsimp only [P]
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv D hD.isUnit_det, Matrix.one_mul]
    have hP_alt : P = Q * (B.map σ)ᵀ * Q * C := by
      change P = skewDiagMatrix m K * (B.map σ)ᵀ * skewDiagMatrix m K * C
      rw [skewDiag_mul_transpose_mul_skewDiag, hBF_eq]
    have hP : IsConjSkewPersymmetric p f P := by
      rw [isConjSkewPersymmetric_def]
      have hQ_map : (Q.map σ)ᵀ = Q := by
        ext i j
        have hij : i = j.rev ↔ j = i.rev :=
          ⟨fun h ↦ by rw [h, Fin.rev_rev], fun h ↦ by rw [h, Fin.rev_rev]⟩
        simp [Q, skewDiagMatrix_apply, hij]
      have hB_map : ((B.map σ)ᵀ.map σ)ᵀ = B := by
        ext i j; exact frobeniusConj_frobeniusConj p f (B i j)
      calc flipTranspose (P.map σ)
          = Q * ((Q * (B.map σ)ᵀ * Q * C).map σ)ᵀ * Q := by
              rw [← skewDiag_mul_transpose_mul_skewDiag, hP_alt]
        _ = Q * ((C.map σ)ᵀ * Q * B) := by
              simp only [Matrix.map_mul, Matrix.transpose_mul, hQ_map, hB_map, Matrix.mul_assoc]
              rw [hQ2, Matrix.mul_one]
        _ = -P := by
              rw [eq_neg_of_add_eq_zero_right h_star, Matrix.mul_neg]
              simp only [← Matrix.mul_assoc]; rw [← hP_alt]
    have hg_eq : g = (evenBlockElem m p f D P hD hP).1 := by
      ext i j; change g.1.1 i j = evenBlockMat m p f D P i j
      rw [← hg_reindex, evenBlockMat, hB_eq, hC_eq]
    refine ⟨(D, P), ⟨hD, hP, hg_eq⟩, ?_⟩
    rintro ⟨D', P'⟩ ⟨hD', hP', hEq⟩
    obtain ⟨h1, h2⟩ := evenBlockMat_injective hD'
      (congrArg (fun z : antiDiagUnitaryGroup (2 * m) p f ↦ z.1.1) (hEq.symm.trans hg_eq))
    exact Prod.ext h1 h2
  · rintro ⟨⟨D, P⟩, ⟨hD, hP, rfl⟩, -⟩; exact (evenBlockElem m p f D P hD hP).2

private noncomputable def evenLowerUnitriangularUnitaryEquiv (m p f : ℕ) [Fact p.Prime] :
    {D : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)) // IsLowerUnitriangular D} ×
      {P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)) // IsConjSkewPersymmetric p f P} ≃
    evenLowerUnitriangularUnitary m p f where
  toFun dp := evenBlockElem m p f dp.1.1 dp.2.1 dp.1.2 dp.2.2
  invFun x :=
    let h := (mem_evenLowerUnitriangularUnitary_iff_exists_block x.1).mp x.2
    ⟨⟨(Classical.choose h).1, (Classical.choose_spec h).1.choose⟩,
     ⟨(Classical.choose h).2, (Classical.choose_spec h).1.choose_spec.choose⟩⟩
  left_inv dp := by
    obtain ⟨⟨D, hD⟩, ⟨P, hP⟩⟩ := dp
    let h := (mem_evenLowerUnitriangularUnitary_iff_exists_block
      (evenBlockElem m p f D P hD hP).1).mp (evenBlockElem m p f D P hD hP).2
    have huniq := (Classical.choose_spec h).2 (D, P) ⟨hD, hP, rfl⟩
    exact Prod.ext (Subtype.ext (congrArg Prod.fst huniq.symm))
      (Subtype.ext (congrArg Prod.snd huniq.symm))
  right_inv x := Subtype.ext (Classical.choose_spec
    ((mem_evenLowerUnitriangularUnitary_iff_exists_block x.1).mp
      x.2)).1.choose_spec.choose_spec.symm

/-- **Theorem 3.2 (Cardinality)**: for $q = p^f$ ($f \ne 0$),
$|\mathcal{S}| = q^{m(2m - 1)}$. -/
theorem natCard_evenLowerUnitriangularUnitary (m p f : ℕ) [Fact p.Prime] (hf : f ≠ 0) :
    Nat.card (evenLowerUnitriangularUnitary m p f) = (p ^ f) ^ (m * (2 * m - 1)) := by
  have hcardK : Nat.card (GaloisField p (f * 2)) = (p ^ f) ^ 2 :=
    (GaloisField.card p (f * 2) (mul_ne_zero hf two_ne_zero)).trans (pow_mul p f 2)
  rw [Nat.card_congr (evenLowerUnitriangularUnitaryEquiv m p f).symm, Nat.card_prod,
    natCard_lowerUnitriangular, natCard_isConjSkewPersymmetric m p f hf, hcardK,
    ← pow_mul, ← pow_add, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
  congr 1; cases m with
  | zero => simp
  | succ k => simp only [Nat.add_sub_cancel, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]; ring

/-- **Theorem 3.2 ($p$-group property)**: for $q = p^f$ ($f \ne 0$), $\mathcal{S}$ is a finite
$p$-group. -/
theorem isPGroup_evenLowerUnitriangularUnitary (m p f : ℕ) [Fact p.Prime] (hf : f ≠ 0) :
    IsPGroup p (evenLowerUnitriangularUnitary m p f) :=
  IsPGroup.of_card (by rw [natCard_evenLowerUnitriangularUnitary m p f hf, ← pow_mul])

/-- **Theorem 3.2 (Sylow $p$-subgroup)**: for $q = p^f$ ($f \ne 0$) and any Sylow $p$-subgroup
$S$ of $\mathrm{U}_{2m}(\mathbb{F}_q)$, $\mathcal{S} \simeq* S$. -/
theorem nonempty_evenLowerUnitriangularUnitary_mulEquiv_sylow (m p f : ℕ) [Fact p.Prime]
    (hf : f ≠ 0) (S : Sylow p (Matrix.unitaryGroup (Fin (2 * m)) (GaloisField p (f * 2)))) :
    Nonempty (evenLowerUnitriangularUnitary m p f ≃* S) := by
  have hp : p.Prime := Fact.out
  set q := p ^ f
  have hq : 1 < q := Nat.one_lt_pow hf hp.one_lt
  have hindex : (evenLowerUnitriangularUnitary m p f).index =
      ∏ i ∈ Finset.Icc 1 (2 * m), (if i % 2 = 0 then q ^ i - 1 else q ^ i + 1) := by
    have hmul := Subgroup.card_mul_index (evenLowerUnitriangularUnitary m p f)
    rw [natCard_evenLowerUnitriangularUnitary m p f hf,
      natCard_antiDiagUnitaryGroup (2 * m) p f hf,
      show 2 * m * (2 * m - 1) / 2 = m * (2 * m - 1) by
        rw [mul_assoc, Nat.mul_div_cancel_left _ two_pos]] at hmul
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) _) hmul
  have hdvd_prod : ∀ s : Finset ℕ, p ∣ ∏ i ∈ s, (if i % 2 = 0 then q ^ i - 1 else q ^ i + 1) →
      ∃ i ∈ s, p ∣ (if i % 2 = 0 then q ^ i - 1 else q ^ i + 1) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => intro h; exact absurd h hp.not_dvd_one
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, hp.dvd_mul]; rintro (h1 | h2)
      · exact ⟨a, Finset.mem_insert_self a s, h1⟩
      · obtain ⟨i, hi, h3⟩ := ih h2; exact ⟨i, Finset.mem_insert_of_mem hi, h3⟩
  have hnot_dvd : ¬ p ∣ (evenLowerUnitriangularUnitary m p f).index := by
    rw [hindex]; intro h; obtain ⟨i, hi, hdvd⟩ := hdvd_prod _ h; rw [Finset.mem_Icc] at hi
    have hpdvd_qi : p ∣ q ^ i := dvd_pow (dvd_pow_self p hf) (by omega)
    have hqi_pos : 1 ≤ q ^ i := Nat.one_le_pow i q (by omega)
    split_ifs at hdvd with heven
    · exact hp.not_dvd_one (by simpa [Nat.sub_sub_self hqi_pos] using Nat.dvd_sub hpdvd_qi hdvd)
    · exact hp.not_dvd_one (by simpa [Nat.add_sub_cancel_left] using Nat.dvd_sub hdvd hpdvd_qi)
  let P₀ : Sylow p (antiDiagUnitaryGroup (2 * m) p f) :=
    (isPGroup_evenLowerUnitriangularUnitary m p f hf).toSylow hnot_dvd
  obtain ⟨e₁⟩ := nonempty_antiDiagUnitaryGroup_mulEquiv_unitaryGroup (2 * m) p f hf
  let e : antiDiagUnitaryGroup (2 * m) p f ≃*
      Matrix.unitaryGroup (Fin (2 * m)) (GaloisField p (f * 2)) :=
    e₁.trans unitarySubgroupUnitsEquiv
  let P₁ : Sylow p (antiDiagUnitaryGroup (2 * m) p f) :=
    S.comapOfInjective e.toMonoidHom e.injective (by simp)
  exact ⟨(Sylow.equiv P₀ P₁).trans
    ((Subgroup.equivMapOfInjective (P₁ : Subgroup _) e.toMonoidHom e.injective).trans
      (MulEquiv.subgroupCongr (by simp [P₁, Subgroup.map_comap_eq_self])))⟩

end EvenBlockForm

/-! ### Multiplication, Inverse, Commutator, and Semidirect Product (Theorem 3.3) -/

section EvenSemidirect

/-- **Theorem 3.3 (Multiplication law)**:
$X_{D, P} X_{D', P'} = X_{D D', D'^{-1} P (\overline{D'}^F)^{-1} + P'}$. -/
theorem evenBlockElem_mul {m p f : ℕ} [Fact p.Prime]
    {D P D' P' : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    (hD : IsLowerUnitriangular D) (hP : IsConjSkewPersymmetric p f P)
    (hD' : IsLowerUnitriangular D') (hP' : IsConjSkewPersymmetric p f P') :
    evenBlockElem m p f D P hD hP * evenBlockElem m p f D' P' hD' hP' =
      evenBlockElem m p f (D * D')
        (D'⁻¹ * P * (flipTranspose (D'.map (frobeniusConj p f)))⁻¹ + P')
        (hD.mul hD')
        ((hP.inv_mul_mul_inv_flipTranspose hD'.isUnit_det).add hP') := by
  let σ := frobeniusConj p f
  apply Subtype.ext; apply Subtype.ext; apply Units.ext
  change evenBlockMat m p f D P * evenBlockMat m p f D' P' =
    evenBlockMat m p f (D * D') (D'⁻¹ * P * (flipTranspose (D'.map σ))⁻¹ + P')
  dsimp only [evenBlockMat]; rw [← reindex_mul, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  congr 1; congr 1
  · have hDF_unit := hD.map_frobeniusConj.flipTranspose.isUnit_det
    have hD'F_unit := hD'.map_frobeniusConj.flipTranspose.isUnit_det
    rw [Matrix.map_mul, flipTranspose_mul]; refine (Matrix.inv_eq_right_inv ?_).symm
    calc (flipTranspose (D'.map σ) * flipTranspose (D.map σ)) *
          ((flipTranspose (D.map σ))⁻¹ * (flipTranspose (D'.map σ))⁻¹)
        = flipTranspose (D'.map σ) *
            (flipTranspose (D.map σ) * (flipTranspose (D.map σ))⁻¹) *
            (flipTranspose (D'.map σ))⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ hDF_unit, Matrix.mul_one,
            Matrix.mul_nonsing_inv _ hD'F_unit]
  · calc D * P * (flipTranspose (D'.map σ))⁻¹ + D * (D' * P')
        = D * ((D' * D'⁻¹) * P * (flipTranspose (D'.map σ))⁻¹) + D * (D' * P') := by
            rw [Matrix.mul_nonsing_inv D' hD'.isUnit_det, Matrix.one_mul, Matrix.mul_assoc]
      _ = (D * D') * (D'⁻¹ * P * (flipTranspose (D'.map σ))⁻¹ + P') := by
            rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]

theorem flipTranspose_inv_map_frobeniusConj_inv {m p f : ℕ} [Fact p.Prime]
    {D : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))} (hD : IsLowerUnitriangular D) :
    (flipTranspose ((D⁻¹).map (frobeniusConj p f)))⁻¹ =
      flipTranspose (D.map (frobeniusConj p f)) := by
  rw [flipTranspose_map_frobeniusConj_inv hD.isUnit_det]
  exact Matrix.inv_eq_right_inv
    (Matrix.nonsing_inv_mul _ hD.map_frobeniusConj.flipTranspose.isUnit_det)

/-- **Theorem 3.3 (Inverse law)**: $X_{D, P}^{-1} = X_{D^{-1}, - D P \overline{D}^F}$. -/
theorem evenBlockElem_inv {m p f : ℕ} [Fact p.Prime]
    {D P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    (hD : IsLowerUnitriangular D) (hP : IsConjSkewPersymmetric p f P) :
    (evenBlockElem m p f D P hD hP)⁻¹ =
      evenBlockElem m p f D⁻¹ (-(D * P * flipTranspose (D.map (frobeniusConj p f))))
        hD.inv hP.mul_mul_flipTranspose.neg := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [evenBlockElem_mul, ← evenBlockElem_one_zero]
  refine evenBlockElem_ext _ _ _ _ (Matrix.mul_nonsing_inv D hD.isUnit_det) ?_
  have hinv_inv : (D⁻¹)⁻¹ = D := Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul D hD.isUnit_det)
  rw [hinv_inv, flipTranspose_inv_map_frobeniusConj_inv hD, add_neg_cancel]

/-- **Theorem 3.3 (Commutator in Mathlib convention `⁅a, b⁆ = a * b * a⁻¹ * b⁻¹`)**:
$\⁅X_{1, P}, X_{D, P'}\⁆ = X_{1, P - D P \overline{D}^F}$. -/
theorem evenBlockElem_commutator {m p f : ℕ} [Fact p.Prime]
    {P D P' : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    (hP : IsConjSkewPersymmetric p f P)
    (hD : IsLowerUnitriangular D) (hP' : IsConjSkewPersymmetric p f P') :
    ⁅evenBlockElem m p f 1 P isLowerUnitriangular_one hP,
      evenBlockElem m p f D P' hD hP'⁆ =
      evenBlockElem m p f 1 (P - D * P * flipTranspose (D.map (frobeniusConj p f)))
        isLowerUnitriangular_one (isConjSkewPersymmetric_sub hP hP.mul_mul_flipTranspose) := by
  rw [commutatorElement_def, mul_assoc, evenBlockElem_inv, evenBlockElem_inv,
    evenBlockElem_mul, evenBlockElem_mul, evenBlockElem_mul]
  refine evenBlockElem_ext _ _ _ _ (by simp [Matrix.mul_nonsing_inv D hD.isUnit_det]) ?_
  have hinv_inv : (D⁻¹)⁻¹ = D := Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul D hD.isUnit_det)
  simp only [inv_one, map_one_frobenius, flipTranspose_one,
    Matrix.one_mul, Matrix.mul_one, hinv_inv, flipTranspose_inv_map_frobeniusConj_inv hD]
  rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc D (D⁻¹ * P), ← Matrix.mul_assoc D D⁻¹ P,
    Matrix.mul_nonsing_inv D hD.isUnit_det, Matrix.one_mul, Matrix.mul_assoc P,
    Matrix.nonsing_inv_mul _ hD.map_frobeniusConj.flipTranspose.isUnit_det, Matrix.mul_one]
  simp only [Matrix.neg_mul, Matrix.mul_neg]; abel

/-- **Theorem 3.3 (Commutator in inverse-first convention $a^{-1} b^{-1} a b$)**:
$X_{1, P}^{-1} X_{D, P'}^{-1} X_{1, P} X_{D, P'} = X_{1, D^{-1} P (\overline{D}^{-1})^F - P}$. -/
theorem evenBlockElem_inv_mul_inv_mul {m p f : ℕ} [Fact p.Prime]
    {P D P' : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    (hP : IsConjSkewPersymmetric p f P)
    (hD : IsLowerUnitriangular D) (hP' : IsConjSkewPersymmetric p f P') :
    (evenBlockElem m p f 1 P isLowerUnitriangular_one hP)⁻¹ *
      (evenBlockElem m p f D P' hD hP')⁻¹ *
      evenBlockElem m p f 1 P isLowerUnitriangular_one hP *
      evenBlockElem m p f D P' hD hP' =
      evenBlockElem m p f 1 (D⁻¹ * P * flipTranspose (D⁻¹.map (frobeniusConj p f)) - P)
        isLowerUnitriangular_one
        (isConjSkewPersymmetric_sub
          (by simpa [flipTranspose_map_frobeniusConj_inv hD.isUnit_det] using
            hP.inv_mul_mul_inv_flipTranspose hD.isUnit_det) hP) := by
  let Q' := -(D * P' * flipTranspose (D.map (frobeniusConj p f)))
  have hcomm := evenBlockElem_commutator (P := -P) (D := D⁻¹) (P' := Q')
    hP.neg hD.inv hP'.mul_mul_flipTranspose.neg
  have hinv1 : (evenBlockElem m p f 1 P isLowerUnitriangular_one hP)⁻¹ =
      evenBlockElem m p f 1 (-P) isLowerUnitriangular_one hP.neg := by
    rw [evenBlockElem_inv]
    exact evenBlockElem_ext _ _ _ _ matrix_inv_one (by simp [map_one_frobenius, flipTranspose_one])
  rw [← hinv1, ← evenBlockElem_inv (D := D) hD hP',
    commutatorElement_def, inv_inv, inv_inv] at hcomm
  refine hcomm.trans (evenBlockElem_ext _ _ _ _ rfl ?_)
  simp only [Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg]; abel

/-- Conjugating $X_{1, P}$ by $X_{D, P'}$ yields $X_{1, D P \overline{D}^F}$. -/
theorem evenBlockElem_conj_unit {m p f : ℕ} [Fact p.Prime]
    {D P' P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    (hD : IsLowerUnitriangular D) (hP' : IsConjSkewPersymmetric p f P')
    (hP : IsConjSkewPersymmetric p f P) :
    evenBlockElem m p f D P' hD hP' *
      evenBlockElem m p f 1 P isLowerUnitriangular_one hP *
      (evenBlockElem m p f D P' hD hP')⁻¹ =
      evenBlockElem m p f 1 (D * P * flipTranspose (D.map (frobeniusConj p f)))
        isLowerUnitriangular_one hP.mul_mul_flipTranspose := by
  have hrel : ∀ a g : evenLowerUnitriangularUnitary m p f, g * a * g⁻¹ = ⁅a, g⁆⁻¹ * a :=
    fun a g ↦ by rw [commutatorElement_def]; group
  rw [hrel, evenBlockElem_commutator hP hD hP', evenBlockElem_inv, evenBlockElem_mul]
  exact evenBlockElem_ext _ _ _ _ (by simp) (by simp)

/-- The normal abelian subgroup
$\mathcal{A} = \{X_{1, P} \mid \overline{P}^F = -P\} \le \mathcal{S}$. -/
def evenNormalAbelianSubgroup (m p f : ℕ) [Fact p.Prime] :
    Subgroup (evenLowerUnitriangularUnitary m p f) where
  carrier := {x | ∃ (P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)))
    (hP : IsConjSkewPersymmetric p f P), x = evenBlockElem m p f 1 P isLowerUnitriangular_one hP}
  mul_mem' := by
    rintro _ _ ⟨P₁, hP₁, rfl⟩ ⟨P₂, hP₂, rfl⟩; refine ⟨P₁ + P₂, hP₁.add hP₂, ?_⟩
    rw [evenBlockElem_mul]; exact evenBlockElem_ext _ _ _ _ (Matrix.mul_one 1) (by simp)
  one_mem' := ⟨0, isConjSkewPersymmetric_zero m p f, (evenBlockElem_one_zero m p f).symm⟩
  inv_mem' := by
    rintro _ ⟨P, hP, rfl⟩; refine ⟨-P, hP.neg, ?_⟩
    rw [evenBlockElem_inv]; exact evenBlockElem_ext _ _ _ _ matrix_inv_one (by simp)

/-- The complement subgroup
$\mathcal{D} = \{X_{D, 0} \mid D \text{ lower unitriangular}\} \le \mathcal{S}$. -/
def evenComplementSubgroup (m p f : ℕ) [Fact p.Prime] :
    Subgroup (evenLowerUnitriangularUnitary m p f) where
  carrier := {x | ∃ (D : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)))
    (hD : IsLowerUnitriangular D),
    x = evenBlockElem m p f D 0 hD (isConjSkewPersymmetric_zero m p f)}
  mul_mem' := by
    rintro _ _ ⟨D₁, hD₁, rfl⟩ ⟨D₂, hD₂, rfl⟩; refine ⟨D₁ * D₂, hD₁.mul hD₂, ?_⟩
    rw [evenBlockElem_mul]; exact evenBlockElem_ext _ _ _ _ rfl (by simp)
  one_mem' := ⟨1, isLowerUnitriangular_one, (evenBlockElem_one_zero m p f).symm⟩
  inv_mem' := by
    rintro _ ⟨D, hD, rfl⟩; refine ⟨D⁻¹, hD.inv, ?_⟩
    rw [evenBlockElem_inv]; exact evenBlockElem_ext _ _ _ _ rfl (by simp)

/-- `evenNormalAbelianSubgroup m p f` is commutative. -/
instance evenNormalAbelianSubgroup_isMulCommutative (m p f : ℕ) [Fact p.Prime] :
    IsMulCommutative (evenNormalAbelianSubgroup m p f) := by
  refine ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩
  obtain ⟨P₁, hP₁, ha⟩ := a.2; obtain ⟨P₂, hP₂, hb⟩ := b.2
  simp only [Subgroup.coe_mul, ha, hb, evenBlockElem_mul]
  exact evenBlockElem_ext _ _ _ _ rfl (by simp [add_comm])

/-- `evenNormalAbelianSubgroup m p f` is normal in `evenLowerUnitriangularUnitary m p f`. -/
instance evenNormalAbelianSubgroup_normal (m p f : ℕ) [Fact p.Prime] :
    (evenNormalAbelianSubgroup m p f).Normal where
  conj_mem a ha g := by
    obtain ⟨P, hP, rfl⟩ := ha
    obtain ⟨⟨D, P'⟩, ⟨hD, hP', hg⟩, -⟩ :=
      (mem_evenLowerUnitriangularUnitary_iff_exists_block g.1).mp g.2
    rw [show g = evenBlockElem m p f D P' hD hP' from Subtype.ext hg,
      evenBlockElem_conj_unit hD hP' hP]
    exact ⟨_, hP.mul_mul_flipTranspose, rfl⟩

/-- Conjugation action of `evenComplementSubgroup m p f` on `evenNormalAbelianSubgroup m p f`. -/
noncomputable def evenComplementConjAct (m p f : ℕ) [Fact p.Prime] :
    evenComplementSubgroup m p f →* MulAut (evenNormalAbelianSubgroup m p f) :=
  MulAut.conjNormal.comp (evenComplementSubgroup m p f).subtype

/-- **Theorem 3.3 (Semidirect product decomposition)**:
$\mathcal{S} \simeq* \mathcal{A} \rtimes \mathcal{D}$. -/
noncomputable def evenLowerUnitriangularUnitaryMulEquivSemidirect
    (m p f : ℕ) [Fact p.Prime] :
    evenLowerUnitriangularUnitary m p f ≃*
      evenNormalAbelianSubgroup m p f ⋊[evenComplementConjAct m p f]
        evenComplementSubgroup m p f := by
  let liftHom :
      evenNormalAbelianSubgroup m p f ⋊[evenComplementConjAct m p f]
        evenComplementSubgroup m p f →* evenLowerUnitriangularUnitary m p f :=
    { toFun := fun x ↦ x.left.1 * x.right.1
      map_one' := mul_one 1
      map_mul' := by
        rintro ⟨a₁, d₁⟩ ⟨a₂, d₂⟩
        rw [SemidirectProduct.mul_def]
        simp only [Subgroup.coe_mul, evenComplementConjAct, MonoidHom.comp_apply,
          Subgroup.coe_subtype, MulAut.conjNormal_apply]
        group }
  have hcancel : ∀ (D : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)))
      (hD : IsLowerUnitriangular D) (P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))),
      D * (D⁻¹ * P * (flipTranspose (D.map (frobeniusConj p f)))⁻¹) *
        flipTranspose (D.map (frobeniusConj p f)) = P := by
    intro D hD P; simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv D hD.isUnit_det, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hD.map_frobeniusConj.flipTranspose.isUnit_det, Matrix.mul_one]
  have hinj : Function.Injective liftHom := by
    rintro ⟨⟨a₁, ⟨P₁, hP₁, ha₁⟩⟩, ⟨d₁, ⟨D₁, hD₁, hd₁⟩⟩⟩
      ⟨⟨a₂, ⟨P₂, hP₂, ha₂⟩⟩, ⟨d₂, ⟨D₂, hD₂, hd₂⟩⟩⟩ h
    have hprod : evenBlockElem m p f 1 P₁ isLowerUnitriangular_one hP₁ *
        evenBlockElem m p f D₁ 0 hD₁ (isConjSkewPersymmetric_zero m p f) =
        evenBlockElem m p f 1 P₂ isLowerUnitriangular_one hP₂ *
        evenBlockElem m p f D₂ 0 hD₂ (isConjSkewPersymmetric_zero m p f) := by
      simpa [liftHom, ha₁, hd₁, ha₂, hd₂] using h
    rw [evenBlockElem_mul, evenBlockElem_mul] at hprod
    obtain ⟨hD_eq, hP_conj_eq⟩ := evenBlockMat_injective (isLowerUnitriangular_one.mul hD₁)
      (congrArg (fun z ↦ z.1.1.1) hprod)
    simp only [Matrix.one_mul, add_zero] at hD_eq hP_conj_eq
    subst hD_eq
    have hP_eq : P₁ = P₂ := by
      rw [← hcancel D₁ hD₁ P₁, hP_conj_eq]; exact hcancel D₁ hD₁ P₂
    exact SemidirectProduct.ext
      (Subtype.ext (ha₁.trans ((evenBlockElem_ext _ _ _ _ rfl hP_eq).trans ha₂.symm)))
      (Subtype.ext (hd₁.trans hd₂.symm))
  have hsurj : Function.Surjective liftHom := by
    intro y
    obtain ⟨⟨D, P⟩, ⟨hD, hP, hy⟩, -⟩ :=
      (mem_evenLowerUnitriangularUnitary_iff_exists_block y.1).mp y.2
    let Q := D * P * flipTranspose (D.map (frobeniusConj p f))
    refine ⟨⟨⟨evenBlockElem m p f 1 Q isLowerUnitriangular_one hP.mul_mul_flipTranspose,
        ⟨Q, hP.mul_mul_flipTranspose, rfl⟩⟩,
      ⟨evenBlockElem m p f D 0 hD (isConjSkewPersymmetric_zero m p f), ⟨D, hD, rfl⟩⟩⟩, ?_⟩
    apply Subtype.ext
    change (evenBlockElem m p f 1 Q isLowerUnitriangular_one hP.mul_mul_flipTranspose).1 *
      (evenBlockElem m p f D 0 hD (isConjSkewPersymmetric_zero m p f)).1 = y.1
    rw [← Subgroup.coe_mul, evenBlockElem_mul, hy]
    congr 1; refine evenBlockElem_ext _ _ _ _ (Matrix.one_mul D) ?_
    dsimp only [Q]; simp only [← Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul D hD.isUnit_det, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hD.map_frobeniusConj.flipTranspose.isUnit_det, Matrix.mul_one,
      add_zero]
  exact (MulEquiv.ofBijective liftHom ⟨hinj, hsurj⟩).symm

end EvenSemidirect

/-! ### Self-Centralizing Abelian Normal Subgroup for $m \ge 2$ (Theorem 3.4) -/

section EvenSelfCentralizing

theorem matrix_sub_one_add_mul {m : ℕ} {R : Type*} [Ring R]
    (U V M : Matrix (Fin m) (Fin m) R) :
    M - (1 + U) * M * (1 + V) = -(U * M + M * V + U * M * V) := by
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul,
    Matrix.mul_assoc U M V]; abel

theorem commutator_expand_sub_one {m p f : ℕ} [Fact p.Prime]
    (D M : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))) :
    M - D * M * flipTranspose (D.map (frobeniusConj p f)) =
      -((D - 1) * M + M * flipTranspose ((D - 1).map (frobeniusConj p f)) +
        (D - 1) * M * flipTranspose ((D - 1).map (frobeniusConj p f))) := by
  have hD_eq : D = 1 + (D - 1) := (add_sub_cancel 1 D).symm
  have hDF_eq : flipTranspose (D.map (frobeniusConj p f)) =
      1 + flipTranspose ((D - 1).map (frobeniusConj p f)) := by
    conv_lhs =>
      rw [hD_eq, map_add_frobenius, map_one_frobenius, flipTranspose_add, flipTranspose_one]
  calc M - D * M * flipTranspose (D.map (frobeniusConj p f))
      = M - (1 + (D - 1)) * M * (1 + flipTranspose ((D - 1).map (frobeniusConj p f))) := by
          rw [← hD_eq, ← hDF_eq]
    _ = -((D - 1) * M + M * flipTranspose ((D - 1).map (frobeniusConj p f)) +
          (D - 1) * M * flipTranspose ((D - 1).map (frobeniusConj p f))) :=
          matrix_sub_one_add_mul _ _ _

theorem isConjSkewPersymmetric_single_sub_rev {m p f : ℕ} [Fact p.Prime]
    (a₀ b₀ : Fin m) :
    IsConjSkewPersymmetric p f
      (Matrix.of fun a b : Fin m ↦
        ((if a = a₀ ∧ b = b₀ then 1 else 0) -
          (if a = b₀.rev ∧ b = a₀.rev then 1 else 0) : GaloisField p (f * 2))) := by
  rw [isConjSkewPersymmetric_def]; ext a b
  simp only [flipTranspose_apply, Matrix.map_apply, Matrix.of_apply, Matrix.neg_apply, map_sub]
  have h1 : (b.rev = a₀ ∧ a.rev = b₀) ↔ (a = b₀.rev ∧ b = a₀.rev) :=
    ⟨fun ⟨hb, ha⟩ ↦ ⟨by rw [← Fin.rev_rev a, ha], by rw [← Fin.rev_rev b, hb]⟩,
     fun ⟨ha, hb⟩ ↦ ⟨by rw [hb, Fin.rev_rev], by rw [ha, Fin.rev_rev]⟩⟩
  have h2 : (b.rev = b₀.rev ∧ a.rev = a₀.rev) ↔ (a = a₀ ∧ b = b₀) :=
    ⟨fun ⟨hb, ha⟩ ↦ ⟨Fin.rev_inj.mp ha, Fin.rev_inj.mp hb⟩,
     fun ⟨ha, hb⟩ ↦ ⟨by rw [hb], by rw [ha]⟩⟩
  simp only [h1, h2]
  split_ifs <;> simp only [map_one, map_zero, sub_self, sub_zero, zero_sub, neg_zero, neg_neg]

/-- **Theorem 3.4**: for $m \ge 2$ and $q = p^f$ ($f \ne 0$), the normal abelian subgroup
$\mathcal{A}$ contains its own centralizer in $\mathcal{S}$:
$C_{\mathcal{S}}(\mathcal{A}) \le \mathcal{A}$. -/
theorem centralizer_evenNormalAbelianSubgroup_le {m p f : ℕ} [Fact p.Prime]
    (hm : 2 ≤ m) (hf : f ≠ 0) :
    Subgroup.centralizer
        (evenNormalAbelianSubgroup m p f : Set (evenLowerUnitriangularUnitary m p f)) ≤
      evenNormalAbelianSubgroup m p f := by
  intro g hg; have : NeZero m := ⟨by omega⟩
  let K := GaloisField p (f * 2); let σ := frobeniusConj p f
  obtain ⟨⟨D, P'⟩, ⟨hD, hP', hg_eq⟩, -⟩ :=
    (mem_evenLowerUnitriangularUnitary_iff_exists_block g.1).mp g.2
  have hD_tri : IsLowerUnitriangular D := hD
  have hg_block : g = evenBlockElem m p f D P' hD_tri hP' := Subtype.ext hg_eq
  let U : Matrix (Fin m) (Fin m) K := D - 1
  have hU_tri : ∀ a b : Fin m, a ≤ b → U a b = 0 := fun a b hab ↦ hab.lt_or_eq.elim
    (fun hlt ↦ by simp [U, hD_tri.1 hlt, Matrix.one_apply_ne (ne_of_lt hlt)])
    (fun heq ↦ by simp [U, heq, hD_tri.2 b])
  have hU_eq : ∀ (P : Matrix (Fin m) (Fin m) K), IsConjSkewPersymmetric p f P →
      U * P + P * flipTranspose (U.map σ) + U * P * flipTranspose (U.map σ) = 0 := by
    intro P hP
    have hcomm1 : ⁅evenBlockElem m p f 1 P isLowerUnitriangular_one hP, g⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.mpr (hg _ ⟨P, hP, rfl⟩)
    rw [hg_block, evenBlockElem_commutator hP hD_tri hP', ← evenBlockElem_one_zero] at hcomm1
    obtain ⟨_, hP_eq⟩ := evenBlockMat_injective isLowerUnitriangular_one
      (congrArg (fun z ↦ z.1.1.1) hcomm1)
    rwa [commutator_expand_sub_one, neg_eq_zero] at hP_eq
  let last : Fin m := ⟨m - 1, by omega⟩
  have hU_col_last : ∀ a : Fin m, U a last = 0 := fun a ↦
    hU_tri a last (by rw [Fin.le_def]; dsimp [last]; omega)
  have h0_rev : (0 : Fin m).rev = last := by ext; simp [last, Fin.rev]
  have hlast_rev : last.rev = (0 : Fin m) := by ext; simp [last, Fin.rev]; omega
  have hU_row_zero : ∀ t : Fin m, U 0 t = 0 := fun t ↦ hU_tri 0 t (Fin.zero_le t)
  have hU_not_last : ∀ r s : Fin m, r ≠ last → U r s = 0 := by
    intro r s hr
    let P₁ : Matrix (Fin m) (Fin m) K := Matrix.of fun a b ↦
      (if a = s ∧ b = 0 then 1 else 0) - (if a = last ∧ b = s.rev then 1 else 0)
    have hP₁ : IsConjSkewPersymmetric p f P₁ := by
      simpa [P₁, h0_rev] using isConjSkewPersymmetric_single_sub_rev s (0 : Fin m)
    have hUP₁ : (U * P₁) r 0 = U r s := by
      simp only [Matrix.mul_apply, P₁, Matrix.of_apply, mul_sub]
      rw [Finset.sum_sub_distrib, Finset.sum_eq_single s]
      · have hzero : ∑ t : Fin m, U r t * (if t = last ∧ 0 = s.rev then (1 : K) else 0) = 0 :=
          Finset.sum_eq_zero fun t _ ↦ by by_cases ht : t = last <;> simp [ht, hU_col_last r]
        rw [hzero]; simp
      · intro t _ hts; simp [hts]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    have hP₁UF : ∀ a : Fin m, (P₁ * flipTranspose (U.map σ)) a 0 =
        if a = last then -(σ (U last s)) else 0 := by
      intro a; simp only [Matrix.mul_apply, P₁, Matrix.of_apply, flipTranspose_apply,
        Matrix.map_apply, h0_rev, sub_mul]; rw [Finset.sum_sub_distrib]
      have hsum1 : ∑ t : Fin m, (if a = s ∧ t = 0 then (1 : K) else 0) * σ (U last t.rev) = 0 :=
        Finset.sum_eq_zero fun t _ ↦ by
          split_ifs with h
          · rw [h.2, h0_rev, hU_col_last last, map_zero, mul_zero]
          · ring
      have hsum2 : ∑ t : Fin m, (if a = last ∧ t = s.rev then (1 : K) else 0) * σ (U last t.rev) =
          if a = last then σ (U last s) else 0 := by
        rw [Finset.sum_eq_single s.rev]
        · by_cases ha : a = last <;> simp [ha]
        · intro t _ ht; simp [ht]
        · intro hs; exact absurd (Finset.mem_univ s.rev) hs
      rw [hsum1, hsum2, zero_sub]; split_ifs <;> ring
    have hUP₁UF : (U * P₁ * flipTranspose (U.map σ)) r 0 = 0 := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]; refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [hP₁UF t]; split_ifs with ht <;> simp [ht, hU_col_last r]
    simpa [hUP₁, hP₁UF r, hUP₁UF, hr] using congr_fun (congr_fun (hU_eq P₁ hP₁) r) 0
  have hU_last_mid : ∀ s : Fin m, s ≠ 0 → s ≠ last → U last s = 0 := by
    intro s hs0 hslast
    let P₂ : Matrix (Fin m) (Fin m) K := Matrix.of fun a b ↦
      (if a = 0 ∧ b = s.rev then 1 else 0) - (if a = s ∧ b = last then 1 else 0)
    have hP₂ : IsConjSkewPersymmetric p f P₂ := by
      simpa [P₂, h0_rev, Fin.rev_rev] using isConjSkewPersymmetric_single_sub_rev (0 : Fin m) s.rev
    have hP₂UF : (P₂ * flipTranspose (U.map σ)) 0 0 = σ (U last s) := by
      simp only [Matrix.mul_apply, P₂, Matrix.of_apply, flipTranspose_apply, Matrix.map_apply,
        h0_rev, sub_mul]; rw [Finset.sum_sub_distrib, Finset.sum_eq_single s.rev]
      · have hzero :
            ∑ x : Fin m, (if 0 = s ∧ x = last then (1 : K) else 0) * σ (U last x.rev) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by simp [hs0.symm]
        rw [hzero]; simp
      · intro t _ ht; simp [ht]
      · intro hs; exact absurd (Finset.mem_univ s.rev) hs
    have hentry := congr_fun (congr_fun (hU_eq P₂ hP₂) 0) 0
    simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply, hU_row_zero,
      zero_mul, Finset.sum_const_zero, hP₂UF, zero_add, add_zero] at hentry
    exact (map_eq_zero_iff σ σ.injective).mp hentry
  have hU_last_zero : U last 0 = 0 := by
    have hcardK : Nat.card K = (p ^ f) ^ 2 :=
      (GaloisField.card p (f * 2) (mul_ne_zero hf two_ne_zero)).trans (pow_mul p f 2)
    have htrace_card : Nat.card {b : K // b ^ (p ^ f) + b = 0} = p ^ f :=
      TauCeti.FiniteField.natCard_pow_add_self_eq hcardK
        (zero_pow (pow_pos (Fact.out : p.Prime).pos f).ne')
    have hnontriv : Nontrivial {b : K // b ^ (p ^ f) + b = 0} :=
      (@Finite.one_lt_card_iff_nontrivial {b : K // b ^ (p ^ f) + b = 0} _).mp
        (by rw [htrace_card]; exact Nat.one_lt_pow hf (Fact.out : p.Prime).one_lt)
    obtain ⟨⟨c, hc_eq⟩, hc_ne⟩ := exists_ne
      (⟨0, by simp [zero_pow (pow_pos (Fact.out : p.Prime).pos f).ne']⟩ :
        {b : K // b ^ (p ^ f) + b = 0})
    have hc0 : c ≠ 0 := fun h ↦ hc_ne (Subtype.ext h)
    have hc_conj : σ c = -c := eq_neg_of_add_eq_zero_left (by rwa [← frobeniusConj_apply] at hc_eq)
    let P₃ : Matrix (Fin m) (Fin m) K := Matrix.of fun a b ↦ if a = 0 ∧ b = last then c else 0
    have hP₃ : IsConjSkewPersymmetric p f P₃ := by
      rw [isConjSkewPersymmetric_def]; ext a b
      simp only [flipTranspose_apply, Matrix.map_apply, P₃, Matrix.of_apply, Matrix.neg_apply]
      have hidx : (b.rev = 0 ∧ a.rev = last) ↔ (a = 0 ∧ b = last) :=
        ⟨fun ⟨hb, ha⟩ ↦
            ⟨by rw [← Fin.rev_rev a, ha, hlast_rev], by rw [← Fin.rev_rev b, hb, h0_rev]⟩,
         fun ⟨ha, hb⟩ ↦ ⟨by rw [hb, hlast_rev], by rw [ha, h0_rev]⟩⟩
      by_cases h : a = 0 ∧ b = last
      · simp only [h, hlast_rev, h0_rev, and_self, ↓reduceIte]; exact hc_conj
      · have h' : ¬ (b.rev = 0 ∧ a.rev = last) := fun h0 ↦ h (hidx.mp h0)
        simp only [h, h', ↓reduceIte, map_zero, neg_zero]
    have hP₃UF : (P₃ * flipTranspose (U.map σ)) 0 0 = c * σ (U last 0) := by
      simp only [Matrix.mul_apply, P₃, Matrix.of_apply, flipTranspose_apply,
        Matrix.map_apply, h0_rev]
      rw [Finset.sum_eq_single last]
      · simp [hlast_rev]
      · intro t _ ht; simp [ht]
      · intro hlast; exact absurd (Finset.mem_univ last) hlast
    have hentry := congr_fun (congr_fun (hU_eq P₃ hP₃) 0) 0
    simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply, hU_row_zero, zero_mul,
      Finset.sum_const_zero, hP₃UF, zero_add, add_zero, mul_eq_zero, hc0, false_or] at hentry
    exact (map_eq_zero_iff σ σ.injective).mp hentry
  have hU_zero : U = 0 := by
    ext r s; by_cases hr : r = last
    · subst hr; by_cases hs0 : s = 0
      · exact hs0 ▸ hU_last_zero
      · by_cases hslast : s = last
        · exact hslast ▸ hU_col_last last
        · exact hU_last_mid s hs0 hslast
    · exact hU_not_last r s hr
  have hD_one : D = 1 := sub_eq_zero.mp hU_zero
  subst hD_one; exact ⟨P', hP', hg_block⟩

end EvenSelfCentralizing
section EvenOliverSubgroup
theorem transvection_sub_one_mul_eq_zero {m : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    {i j : Fin m} (hij : j < i) {U₁ U₂ : Matrix (Fin m) (Fin m) R}
    (h₁ : ∀ a b : Fin m, a < i ∨ j < b → U₁ a b = 0)
    (h₂ : ∀ a b : Fin m, a < i ∨ j < b → U₂ a b = 0) : U₁ * U₂ = 0 := by
  ext x y; rw [Matrix.mul_apply, Matrix.zero_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hkx : x < i ∨ j < k
  · rw [h₁ x k hkx, zero_mul]
  · by_cases hky : k < i ∨ j < y
    · rw [h₂ k y hky, mul_zero]
    · push Not at hkx hky; exact absurd (le_trans hky.1 hkx.2) (not_le.mpr hij)
/-- The abelian normal subgroup $\mathcal{N}_{ij}$ of lower unitriangular matrices $M = 1 + U$
with $U_{ab} = 0$ whenever $a < i$ or $j < b$ ($j < i < m$). -/
def lowerTransvectionBlockSubgroup {m : ℕ} (p f : ℕ) [Fact p.Prime] {i j : Fin m} (hij : j < i) :
    Subgroup (GL (Fin m) (GaloisField p (f * 2))) where
  carrier := {D | ∀ a b : Fin m, a < i ∨ j < b → (D.1 - 1) a b = 0}
  mul_mem' {D₁ D₂} h₁ h₂ a b hab := by
    have hdecomp : (D₁ * D₂).1 - 1 = (D₁.1 - 1) + (D₂.1 - 1) + (D₁.1 - 1) * (D₂.1 - 1) := by
      simp only [Units.val_mul]; noncomm_ring
    rw [hdecomp, transvection_sub_one_mul_eq_zero hij h₁ h₂, add_zero, Matrix.add_apply,
      h₁ a b hab, h₂ a b hab, add_zero]
  one_mem' _ _ _ := by simp
  inv_mem' {D} hD a b hab := by
    have hinv_eq : (D⁻¹ : GL (Fin m) (GaloisField p (f * 2))).1 = 1 - (D.1 - 1) := by
      refine (Matrix.inv_eq_right_inv (Units.mul_inv D)).symm.trans (Matrix.inv_eq_right_inv ?_)
      calc D.1 * (1 - (D.1 - 1)) = 1 - (D.1 - 1) * (D.1 - 1) := by noncomm_ring
        _ = 1 := by rw [transvection_sub_one_mul_eq_zero hij hD hD, sub_zero]
    rw [hinv_eq, sub_sub_cancel_left, Matrix.neg_apply, hD a b hab, neg_zero]
theorem isLowerUnitriangular_of_sub_one_eq_zero {m : ℕ} {R : Type*} [Ring R]
    {i j : Fin m} (hij : j < i) {D : Matrix (Fin m) (Fin m) R}
    (hD : ∀ a b : Fin m, a < i ∨ j < b → (D - 1) a b = 0) : IsLowerUnitriangular D := by
  refine ⟨fun a b (hab : a < b) ↦ ?_, fun a ↦ ?_⟩
  · have h0 := hD a b (by
      by_cases hbi : b < i
      · exact Or.inl (lt_trans hab hbi)
      · exact Or.inr (lt_of_lt_of_le hij (not_lt.mp hbi)))
    rwa [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_lt hab), sub_zero] at h0
  · have h0 := hD a a (by
      by_cases hai : a < i
      · exact Or.inl hai
      · exact Or.inr (lt_of_lt_of_le hij (not_lt.mp hai)))
    rw [Matrix.sub_apply, Matrix.one_apply_eq] at h0; exact sub_eq_zero.mp h0

/-- The normal subgroup $\widetilde{\mathcal{N}}_{ij} = \{X_{D, P} \mid D \in \mathcal{N}_{ij}\}$
of $\mathcal{S}$ ($j < i < m$). -/
def evenTransvectionSubgroup {m : ℕ} (p f : ℕ) [Fact p.Prime] {i j : Fin m} (hij : j < i) :
    Subgroup (evenLowerUnitriangularUnitary m p f) where
  carrier := {x | ∃ (D P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)))
    (hD : IsLowerUnitriangular D) (hP : IsConjSkewPersymmetric p f P),
    (∀ a b : Fin m, a < i ∨ j < b → (D - 1) a b = 0) ∧ x = evenBlockElem m p f D P hD hP}
  mul_mem' := by
    rintro _ _ ⟨D₁, P₁, hD₁, hP₁, hU₁, rfl⟩ ⟨D₂, P₂, hD₂, hP₂, hU₂, rfl⟩
    refine ⟨D₁ * D₂, _, hD₁.mul hD₂, (hP₁.inv_mul_mul_inv_flipTranspose hD₂.isUnit_det).add hP₂,
      (lowerTransvectionBlockSubgroup p f hij).mul_mem
        (show Matrix.GeneralLinearGroup.mk'' D₁ hD₁.isUnit_det ∈
          lowerTransvectionBlockSubgroup p f hij from hU₁)
        (show Matrix.GeneralLinearGroup.mk'' D₂ hD₂.isUnit_det ∈
          lowerTransvectionBlockSubgroup p f hij from hU₂),
      evenBlockElem_mul hD₁ hP₁ hD₂ hP₂⟩
  one_mem' := ⟨1, 0, isLowerUnitriangular_one, isConjSkewPersymmetric_zero m p f,
    fun _ _ _ ↦ by simp, (evenBlockElem_one_zero m p f).symm⟩
  inv_mem' := by
    rintro _ ⟨D, P, hD, hP, hU, rfl⟩
    let u := Matrix.GeneralLinearGroup.mk'' D hD.isUnit_det
    have hinv_mem := (lowerTransvectionBlockSubgroup p f hij).inv_mem
      (show u ∈ lowerTransvectionBlockSubgroup p f hij from hU)
    refine ⟨D⁻¹, _, hD.inv, hP.mul_mul_flipTranspose.neg, fun a b hab ↦ ?_, evenBlockElem_inv hD hP⟩
    have h0 := hinv_mem a b hab; rwa [← Matrix.inv_eq_right_inv (Units.mul_inv u)] at h0

/-- $\widetilde{\mathcal{N}}_{ij}$ is normal in $\mathcal{S}$. -/
instance evenTransvectionSubgroup_normal {m : ℕ} (p f : ℕ) [Fact p.Prime] {i j : Fin m}
    (hij : j < i) : (evenTransvectionSubgroup p f hij).Normal where
  conj_mem x hx g := by
    obtain ⟨D, P, hD, hP, hU, rfl⟩ := hx
    obtain ⟨⟨E, Q⟩, ⟨hE, hQ, hg⟩, -⟩ :=
      (mem_evenLowerUnitriangularUnitary_iff_exists_block g.1).mp g.2
    have hE_tri : IsLowerUnitriangular E := hE
    have hE0 : ∀ a b, a < b → E a b = 0 := fun _ _ hab ↦ hE_tri.1 hab
    have hEinv0 : ∀ a b, a < b → E⁻¹ a b = 0 := fun _ _ hab ↦ hE_tri.inv.1 hab
    rw [show g = evenBlockElem m p f E Q hE_tri hQ from Subtype.ext hg,
      evenBlockElem_inv, evenBlockElem_mul, evenBlockElem_mul]
    refine ⟨E * D * E⁻¹, _, (hE_tri.mul hD).mul hE_tri.inv, _, fun a b hab ↦ ?_, rfl⟩
    have hconj_sub : E * D * E⁻¹ - 1 = E * (D - 1) * E⁻¹ := by
      calc E * D * E⁻¹ - 1 = E * D * E⁻¹ - E * E⁻¹ := by
            rw [Matrix.mul_nonsing_inv E hE_tri.isUnit_det]
        _ = E * (D - 1) * E⁻¹ := by noncomm_ring
    rw [hconj_sub, Matrix.mul_apply]; refine Finset.sum_eq_zero fun d _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]; refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hcd : c < i ∨ j < d
    · rw [hU c d hcd, mul_zero, zero_mul]
    · push Not at hcd; rcases hab with hai | hjb
      · rw [hE0 a c (lt_of_lt_of_le hai hcd.1), zero_mul, zero_mul]
      · rw [hEinv0 d b (lt_of_le_of_lt hcd.2 hjb), mul_zero]

private def elemTransvection {m : ℕ} {R : Type*} [Ring R] (i j : Fin m) (c : R) :
    Matrix (Fin m) (Fin m) R :=
  1 + Matrix.single i j c

private theorem elemTransvection_sub_one_eq_zero {m : ℕ} {R : Type*} [Ring R] {i j : Fin m} (c : R)
    (a b : Fin m) (hab : a < i ∨ j < b) : (elemTransvection i j c - 1) a b = 0 := by
  simp only [elemTransvection, add_sub_cancel_left, Matrix.single_apply]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; rcases hab with h | h <;> exact absurd h (lt_irrefl _)
  · rfl

/-- For $m \ge 2$, the normal subgroups $\widetilde{\mathcal{N}}_{ij}$ ($j < i < m$) generate
$\mathcal{S}$. -/
theorem iSup_evenTransvectionSubgroup_eq_top {m p f : ℕ} [Fact p.Prime] (hm : 2 ≤ m) :
    (⨆ (i : Fin m) (j : Fin m) (hij : j < i), evenTransvectionSubgroup p f hij) = ⊤ := by
  let Nsup : Subgroup (evenLowerUnitriangularUnitary m p f) :=
    ⨆ (i : Fin m) (j : Fin m) (hij : j < i), evenTransvectionSubgroup p f hij
  have hmem_Nsup : ∀ {i j : Fin m} (hij : j < i) {x : evenLowerUnitriangularUnitary m p f},
      x ∈ evenTransvectionSubgroup p f hij → x ∈ Nsup := fun {i j} hij {x} hx ↦
    (le_iSup (fun i' : Fin m ↦ ⨆ (j' : Fin m) (hij' : j' < i'),
        evenTransvectionSubgroup p f hij') i)
      ((le_iSup (fun j' : Fin m ↦ ⨆ (hij' : j' < i), evenTransvectionSubgroup p f hij') j)
        ((le_iSup (fun hij' : j < i ↦ evenTransvectionSubgroup p f hij') hij) hx))
  have hA_le : ∀ (P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)))
      (hP : IsConjSkewPersymmetric p f P),
      evenBlockElem m p f 1 P isLowerUnitriangular_one hP ∈ Nsup := fun P hP ↦
    hmem_Nsup (show (⟨0, by omega⟩ : Fin m) < ⟨1, by omega⟩ by rw [Fin.lt_def]; dsimp; omega)
      ⟨1, P, isLowerUnitriangular_one, hP, fun _ _ _ ↦ by simp, rfl⟩
  have hD_le : ∀ (d : ℕ) (hd : d ≤ m) (D : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)))
      (hD : IsLowerUnitriangular D) (hcols : ∀ (a b : Fin m), b.1 < m - d → b < a → D a b = 0),
      evenBlockElem m p f D 0 hD (isConjSkewPersymmetric_zero m p f) ∈ Nsup := by
    intro d; induction d with
    | zero =>
      intro _ D hD hcols; have hD1 : D = 1 := by
        ext a b; rcases lt_trichotomy a b with hab | rfl | hba
        · rw [hD.1 hab, Matrix.one_apply_ne (ne_of_lt hab)]
        · rw [hD.2 a, Matrix.one_apply_eq]
        · rw [hcols a b (by omega) hba, Matrix.one_apply_ne (ne_of_gt hba)]
      subst hD1; simpa using hA_le 0 (isConjSkewPersymmetric_zero m p f)
    | succ d ih =>
      intro hd D hD hcols; let k := m - (d + 1); have hk_lt : k < m := by dsimp [k]; omega
      let j : Fin m := ⟨k, hk_lt⟩
      have hstep : ∀ (rem : ℕ) (hrem : rem ≤ m)
          (D' : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))) (hD' : IsLowerUnitriangular D')
          (hcols' : ∀ (a b : Fin m), b.1 < k → b < a → D' a b = 0)
          (hcolj' : ∀ (a : Fin m), j < a → a.1 < m - rem → D' a j = 0),
          evenBlockElem m p f D' 0 hD' (isConjSkewPersymmetric_zero m p f) ∈ Nsup := by
        intro rem; induction rem with
        | zero =>
          intro _ D' hD' hcols' hcolj'
          exact ih (Nat.le_of_succ_le hd) D' hD' fun a b hb hba ↦ by
            by_cases hbk : b.1 < k
            · exact hcols' a b hbk hba
            · have hbj : b = j := Fin.ext (by dsimp [k, j] at *; omega)
              subst hbj; exact hcolj' a hba (by omega)
        | succ rem ihr =>
          intro hrem D' hD' hcols' hcolj'
          let r := m - (rem + 1); let i : Fin m := ⟨r, by dsimp [r]; omega⟩
          by_cases hji : j < i
          · let E := elemTransvection i j (-D' i j)
            have hE_tri := isLowerUnitriangular_of_sub_one_eq_zero hji
              (elemTransvection_sub_one_eq_zero (-D' i j))
            have hE_mem := hmem_Nsup hji ⟨E, 0, hE_tri, isConjSkewPersymmetric_zero m p f,
              elemTransvection_sub_one_eq_zero _, rfl⟩
            let D'' := E * D'
            have hED'_apply : ∀ a b : Fin m,
                D'' a b = D' a b + (if a = i then (-D' i j) * D' j b else 0) := by
              intro a b; simp only [D'', E, elemTransvection, Matrix.add_mul, Matrix.one_mul,
                Matrix.add_apply, Matrix.mul_apply, Matrix.single_apply]
              by_cases hai : a = i
              · rw [hai, Finset.sum_eq_single j]
                · simp
                · intro t _ htj; simp [htj.symm]
                · intro hj; exact absurd (Finset.mem_univ j) hj
              · rw [Finset.sum_eq_zero fun t _ ↦ by simp [Ne.symm hai],
                  ite_eq_right_iff.mpr fun h ↦ absurd h hai]
            have hrec := ihr (Nat.le_of_succ_le hrem) D'' (hE_tri.mul hD')
              (fun a b hbk hba ↦ by
                rw [hED'_apply, hcols' a b hbk hba, zero_add]; split_ifs with hai
                · rw [hcols' j b hbk (Fin.lt_def.mpr (by simpa [j] using hbk)), mul_zero]
                · rfl)
              (fun a hja har ↦ by
                rw [hED'_apply]; by_cases hai : a = i
                · subst hai; simp [hD'.2 j]
                · have hne : a.1 ≠ r := fun h ↦ hai (Fin.ext h)
                  simp [hai, hcolj' a hja (by dsimp only [r] at hne; omega)])
            have hprod : evenBlockElem m p f E 0 hE_tri (isConjSkewPersymmetric_zero m p f) *
                evenBlockElem m p f D' 0 hD' (isConjSkewPersymmetric_zero m p f) =
                evenBlockElem m p f D'' 0 (hE_tri.mul hD') (isConjSkewPersymmetric_zero m p f) := by
              rw [evenBlockElem_mul]; exact evenBlockElem_ext _ _ _ _ rfl (by simp)
            rw [← inv_mul_cancel_left (evenBlockElem m p f E 0 hE_tri
              (isConjSkewPersymmetric_zero m p f)) (evenBlockElem m p f D' 0 hD'
              (isConjSkewPersymmetric_zero m p f)), hprod]
            exact Nsup.mul_mem (Nsup.inv_mem hE_mem) hrec
          · refine ihr (Nat.le_of_succ_le hrem) D' hD' hcols' fun a hja har ↦ ?_
            by_cases hai : a = i
            · rw [hai] at hja; exact absurd hja hji
            · have hne : a.1 ≠ r := fun h ↦ hai (Fin.ext h)
              exact hcolj' a hja (by dsimp only [r] at hne; omega)
      exact hstep m (le_refl m) D hD hcols fun a _ ha0 ↦ by omega
  refine top_unique fun x _ ↦ ?_
  obtain ⟨⟨D, P⟩, ⟨hD, hP, hx⟩, -⟩ :=
    (mem_evenLowerUnitriangularUnitary_iff_exists_block x.1).mp x.2
  let Q := D * P * flipTranspose (D.map (frobeniusConj p f))
  have hQ : IsConjSkewPersymmetric p f Q := hP.mul_mul_flipTranspose
  have hdecomp : x = evenBlockElem m p f 1 Q isLowerUnitriangular_one hQ *
      evenBlockElem m p f D 0 hD (isConjSkewPersymmetric_zero m p f) := by
    rw [Subtype.ext hx, evenBlockElem_mul]
    refine evenBlockElem_ext _ _ _ _ (Matrix.one_mul D).symm ?_
    simp only [Q, add_zero, ← Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul D hD.isUnit_det, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hD.map_frobeniusConj.flipTranspose.isUnit_det, Matrix.mul_one]
  rw [hdecomp]; exact Nsup.mul_mem (hA_le Q hQ) (hD_le m (le_refl m) D hD fun _ _ h0 _ ↦ by omega)

theorem transvection_sub_one_supp {m p f : ℕ} [Fact p.Prime] {i j : Fin m} (hij : j < i)
    {D : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    (hU : ∀ a b : Fin m, a < i ∨ j < b → (D - 1) a b = 0) :
    (∀ x y : Fin m, x ≤ j ∨ j < y → (D - 1) x y = 0) ∧
      (∀ x y : Fin m, x < j.rev ∨ j.rev ≤ y →
        flipTranspose ((D - 1).map (frobeniusConj p f)) x y = 0) := by
  have h1 : ∀ x y : Fin m, x ≤ j ∨ j < y → (D - 1) x y = 0 := fun x y hxy ↦
    hU x y (hxy.elim (fun hx ↦ Or.inl (lt_of_le_of_lt hx hij)) Or.inr)
  refine ⟨h1, fun x y hxy ↦ ?_⟩
  simp only [flipTranspose_apply, Matrix.map_apply]
  rw [h1 y.rev x.rev (hxy.elim (fun hx ↦ Or.inr (Fin.lt_rev_iff.mpr hx))
    (fun hy ↦ Or.inl (Fin.rev_le_iff.mpr hy))), map_zero]

theorem step1_commutator_quadrant_zero {m p f : ℕ} [Fact p.Prime] {i j : Fin m} (hij : j < i)
    {D P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    (hU : ∀ a b : Fin m, a < i ∨ j < b → (D - 1) a b = 0) :
    ∀ a b : Fin m, a ≤ j → j.rev ≤ b →
      (P - D * P * flipTranspose (D.map (frobeniusConj p f))) a b = 0 := by
  obtain ⟨hU_supp, hUF_supp⟩ := transvection_sub_one_supp hij hU
  intro a b ha hb; rw [commutator_expand_sub_one]
  have hUP : ((D - 1) * P) a b = 0 :=
    Matrix.mul_apply.trans (Finset.sum_eq_zero fun k _ ↦ by rw [hU_supp a k (Or.inl ha), zero_mul])
  have hR : ∀ X : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)),
      (X * flipTranspose ((D - 1).map (frobeniusConj p f))) a b = 0 := fun X ↦
    Matrix.mul_apply.trans (Finset.sum_eq_zero fun k _ ↦ by rw [hUF_supp k b (Or.inr hb), mul_zero])
  simp [hUP, hR P, hR ((D - 1) * P)]

theorem step2_commutator_quadrant_zero {m p f : ℕ} [Fact p.Prime] {i j : Fin m} (hij : j < i)
    {D' M : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    (hU' : ∀ a b : Fin m, a < i ∨ j < b → (D' - 1) a b = 0)
    (hM : ∀ a b : Fin m, a ≤ j → j.rev ≤ b → M a b = 0) :
    ∀ a b : Fin m, a ≤ j ∨ j.rev ≤ b →
      (M - D' * M * flipTranspose (D'.map (frobeniusConj p f))) a b = 0 := by
  obtain ⟨hU'_supp, hU'F_supp⟩ := transvection_sub_one_supp hij hU'
  intro a b hab; rw [commutator_expand_sub_one]
  have hUM : ∀ x y : Fin m, x ≤ j ∨ j.rev ≤ y → ((D' - 1) * M) x y = 0 := fun x y hxy ↦ by
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkj : j < k
    · rw [hU'_supp x k (Or.inr hkj), zero_mul]
    · rcases hxy with hx | hy
      · rw [hU'_supp x k (Or.inl hx), zero_mul]
      · rw [hM k y (not_lt.mp hkj) hy, mul_zero]
  have hMUF : (M * flipTranspose ((D' - 1).map (frobeniusConj p f))) a b = 0 := by
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkj : k < j.rev
    · rw [hU'F_supp k b (Or.inl hkj), mul_zero]
    · rcases hab with ha | hb
      · rw [hM a k ha (not_lt.mp hkj), zero_mul]
      · rw [hU'F_supp k b (Or.inr hb), mul_zero]
  have hUMUF : ((D' - 1) * M * flipTranspose ((D' - 1).map (frobeniusConj p f))) a b = 0 := by
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hlj : l < j.rev
    · rw [hU'F_supp l b (Or.inl hlj), mul_zero]
    · rw [hUM a l (Or.inr (not_lt.mp hlj)), zero_mul]
  simp [hUM a b hab, hMUF, hUMUF]

theorem step3_commutator_eq_zero {m p f : ℕ} [Fact p.Prime] {i j : Fin m} (hij : j < i)
    {D'' M : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    (hU'' : ∀ a b : Fin m, a < i ∨ j < b → (D'' - 1) a b = 0)
    (hM : ∀ a b : Fin m, a ≤ j ∨ j.rev ≤ b → M a b = 0) :
    M - D'' * M * flipTranspose (D''.map (frobeniusConj p f)) = 0 := by
  obtain ⟨hU''_supp, hU''F_supp⟩ := transvection_sub_one_supp hij hU''
  have hUM : (D'' - 1) * M = 0 := by
    ext a b; rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkj : j < k
    · rw [hU''_supp a k (Or.inr hkj), zero_mul]
    · rw [hM k b (Or.inl (not_lt.mp hkj)), mul_zero]
  have hMUF : M * flipTranspose ((D'' - 1).map (frobeniusConj p f)) = 0 := by
    ext a b; rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkj : k < j.rev
    · rw [hU''F_supp k b (Or.inl hkj), mul_zero]
    · rw [hM a k (Or.inr (not_lt.mp hkj)), zero_mul]
  rw [commutator_expand_sub_one]; simp [hUM, hMUF]

/-- **Theorem 3.5 (3-fold commutator vanishing)**: for $D, D', D'' \in \mathcal{N}_{ij}$,
$[[[X_{1, P}, X_{D, \hat{P}}], X_{D', \hat{P}'}], X_{D'', \hat{P}''}] = 1$. -/
theorem evenBlockElem_three_fold_commutator_eq_one {m p f : ℕ} [Fact p.Prime] {i j : Fin m}
    (hij : j < i) {P D P₁ D' P₂ D'' P₃ : Matrix (Fin m) (Fin m) (GaloisField p (f * 2))}
    (hP : IsConjSkewPersymmetric p f P)
    (hD : IsLowerUnitriangular D) (hP₁ : IsConjSkewPersymmetric p f P₁)
    (hD' : IsLowerUnitriangular D') (hP₂ : IsConjSkewPersymmetric p f P₂)
    (hD'' : IsLowerUnitriangular D'') (hP₃ : IsConjSkewPersymmetric p f P₃)
    (hU : ∀ a b : Fin m, a < i ∨ j < b → (D - 1) a b = 0)
    (hU' : ∀ a b : Fin m, a < i ∨ j < b → (D' - 1) a b = 0)
    (hU'' : ∀ a b : Fin m, a < i ∨ j < b → (D'' - 1) a b = 0) :
    ⁅⁅⁅evenBlockElem m p f 1 P isLowerUnitriangular_one hP,
        evenBlockElem m p f D P₁ hD hP₁⁆,
      evenBlockElem m p f D' P₂ hD' hP₂⁆,
      evenBlockElem m p f D'' P₃ hD'' hP₃⁆ = 1 := by
  have hP' := isConjSkewPersymmetric_sub hP (hP.mul_mul_flipTranspose (D := D))
  have hP'' := isConjSkewPersymmetric_sub hP' (hP'.mul_mul_flipTranspose (D := D'))
  rw [evenBlockElem_commutator hP hD hP₁, evenBlockElem_commutator hP' hD' hP₂,
    evenBlockElem_commutator hP'' hD'' hP₃, ← evenBlockElem_one_zero]
  exact evenBlockElem_ext _ _ _ _ rfl (step3_commutator_eq_zero hij hU''
    (step2_commutator_quadrant_zero hij hU' (step1_commutator_quadrant_zero hij hU)))

private def evenAbelianZeroMaskSubgroup (m p f : ℕ) [Fact p.Prime] (Q : Fin m → Fin m → Prop) :
    Subgroup (evenLowerUnitriangularUnitary m p f) where
  carrier := {x | ∃ (P : Matrix (Fin m) (Fin m) (GaloisField p (f * 2)))
    (hP : IsConjSkewPersymmetric p f P), (∀ a b : Fin m, Q a b → P a b = 0) ∧
    x = evenBlockElem m p f 1 P isLowerUnitriangular_one hP}
  mul_mem' := by
    rintro _ _ ⟨P₁, hP₁, hz₁, rfl⟩ ⟨P₂, hP₂, hz₂, rfl⟩
    refine ⟨P₁ + P₂, hP₁.add hP₂, fun a b hab ↦ by simp [hz₁ a b hab, hz₂ a b hab], ?_⟩
    rw [evenBlockElem_mul]; exact evenBlockElem_ext _ _ _ _ (Matrix.mul_one 1) (by simp)
  one_mem' := ⟨0, isConjSkewPersymmetric_zero m p f, fun _ _ _ ↦ rfl,
    (evenBlockElem_one_zero m p f).symm⟩
  inv_mem' := by
    rintro _ ⟨P, hP, hz, rfl⟩; refine ⟨-P, hP.neg, fun a b hab ↦ by simp [hz a b hab], ?_⟩
    rw [evenBlockElem_inv]; exact evenBlockElem_ext _ _ _ _ matrix_inv_one (by simp)

/-- **Theorem 3.5 (Iterated commutator vanishing)**:
$[\mathcal{A}, \widetilde{\mathcal{N}}_{ij}; 3] = 1$. -/
theorem iterCommutator_evenNormalAbelianSubgroup_evenTransvectionSubgroup_three
    {m : ℕ} (p f : ℕ) [Fact p.Prime] {i j : Fin m} (hij : j < i) :
    Subgroup.iterCommutator (evenNormalAbelianSubgroup m p f)
      (evenTransvectionSubgroup p f hij) 3 = ⊥ := by
  let A₁ := evenAbelianZeroMaskSubgroup m p f (fun a b ↦ a ≤ j ∧ j.rev ≤ b)
  let A₂ := evenAbelianZeroMaskSubgroup m p f (fun a b ↦ a ≤ j ∨ j.rev ≤ b)
  have hstep1 : ⁅evenNormalAbelianSubgroup m p f, evenTransvectionSubgroup p f hij⁆ ≤ A₁ := by
    rw [Subgroup.commutator_le]; rintro _ ⟨P, hP, rfl⟩ _ ⟨D, P₁, hD, hP₁, hU, rfl⟩
    rw [evenBlockElem_commutator hP hD hP₁]
    exact ⟨_, _, fun a b hab ↦ step1_commutator_quadrant_zero hij hU a b hab.1 hab.2, rfl⟩
  have hstep2 : ⁅A₁, evenTransvectionSubgroup p f hij⁆ ≤ A₂ := by
    rw [Subgroup.commutator_le]; rintro _ ⟨P, hP, hz, rfl⟩ _ ⟨D', P₂, hD', hP₂, hU', rfl⟩
    rw [evenBlockElem_commutator hP hD' hP₂]
    exact ⟨_, _, step2_commutator_quadrant_zero hij hU' (fun a b ha hb ↦ hz a b ⟨ha, hb⟩), rfl⟩
  have hstep3 : ⁅A₂, evenTransvectionSubgroup p f hij⁆ ≤ ⊥ := by
    rw [Subgroup.commutator_le]; rintro _ ⟨P, hP, hz, rfl⟩ _ ⟨D'', P₃, hD'', hP₃, hU'', rfl⟩
    rw [Subgroup.mem_bot, evenBlockElem_commutator hP hD'' hP₃, ← evenBlockElem_one_zero]
    exact evenBlockElem_ext _ _ _ _ rfl (step3_commutator_eq_zero hij hU'' hz)
  rw [Subgroup.iterCommutator_succ, Subgroup.iterCommutator_succ,
    Subgroup.iterCommutator_succ, Subgroup.iterCommutator_zero]
  exact le_bot_iff.mp ((Subgroup.commutator_mono_left
    ((Subgroup.commutator_mono_left hstep1).trans hstep2)).trans hstep3)

theorem iterCommutator_eq_bot_of_three {G : Type*} [Group G] (A B : Subgroup G)
    (h3 : Subgroup.iterCommutator A B 3 = ⊥) {k : ℕ} (hk : 3 ≤ k) :
    Subgroup.iterCommutator A B k = ⊥ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => exact h3
  | succ d ih =>
    rw [← Nat.add_assoc, Subgroup.iterCommutator_succ, ih (by omega), Subgroup.commutator_bot_left]

/-- **Theorem 3.5**: for every prime $p \ge 5$ and $q = p^f$ ($f \ne 0$), the Oliver subgroup
of $\mathcal{S} \le \Gamma_{2m}(Q_{2m}, \mathbb{F}_{q^2})$ is the entire group:
$\mathfrak{X}(\mathcal{S}) = \mathcal{S}$. -/
theorem oliverSubgroup_evenLowerUnitriangularUnitary_eq_top
    (m p f : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hf : f ≠ 0) :
    Subgroup.oliverSubgroup p (evenLowerUnitriangularUnitary m p f) = ⊤ := by
  have hp : p.Prime := Fact.out; have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm2
  · obtain rfl : m = 0 := by omega
    have hsub : Subsingleton (evenLowerUnitriangularUnitary 0 p f) :=
      ⟨fun a b ↦ Subtype.ext (Subtype.ext (Units.ext (by ext i; exact Fin.elim0 i)))⟩
    exact top_unique fun x _ ↦ by rw [@Subsingleton.elim _ hsub x 1]; exact one_mem _
  · have hcomm : IsMulCommutative (evenLowerUnitriangularUnitary 1 p f) := by
      refine ⟨⟨fun a b ↦ ?_⟩⟩
      obtain ⟨⟨D₁, P₁⟩, ⟨hD₁, hP₁, ha⟩, -⟩ :=
        (mem_evenLowerUnitriangularUnitary_iff_exists_block a.1).mp a.2
      obtain ⟨⟨D₂, P₂⟩, ⟨hD₂, hP₂, hb⟩, -⟩ :=
        (mem_evenLowerUnitriangularUnitary_iff_exists_block b.1).mp b.2
      have hD₁_one : D₁ = 1 := by ext i j; fin_cases i; fin_cases j; exact hD₁.2 ⟨0, by omega⟩
      have hD₂_one : D₂ = 1 := by ext i j; fin_cases i; fin_cases j; exact hD₂.2 ⟨0, by omega⟩
      have ha_eq : a = evenBlockElem 1 p f 1 P₁ isLowerUnitriangular_one hP₁ :=
        Subtype.ext (ha.trans (congrArg (fun z ↦ z.1) (evenBlockElem_ext _ _ _ _ hD₁_one rfl)))
      have hb_eq : b = evenBlockElem 1 p f 1 P₂ isLowerUnitriangular_one hP₂ :=
        Subtype.ext (hb.trans (congrArg (fun z ↦ z.1) (evenBlockElem_ext _ _ _ _ hD₂_one rfl)))
      rw [ha_eq, hb_eq, evenBlockElem_mul, evenBlockElem_mul]
      exact evenBlockElem_ext _ _ _ _ rfl (by simp [add_comm])
    exact top_unique (Subgroup.le_oliverSubgroup_of_normal_isMulCommutative hp_odd ⊤
      ⟨⟨fun a b ↦ Subtype.ext (mul_comm' a.1 b.1)⟩⟩)
  · let S := evenLowerUnitriangularUnitary m p f; let A := evenNormalAbelianSubgroup m p f
    let X := Subgroup.oliverSubgroup p S
    have hA_le_X : A ≤ X :=
      Subgroup.le_oliverSubgroup_of_normal_isMulCommutative hp_odd A inferInstance
    have hC_le_A : Subgroup.centralizer (X : Set S) ≤ A :=
      (Subgroup.centralizer_le (SetLike.coe_subset_coe.mpr hA_le_X)).trans
        (centralizer_evenNormalAbelianSubgroup_le hm2 hf)
    refine top_unique ?_; rw [← iSup_evenTransvectionSubgroup_eq_top hm2]
    refine iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hij ↦ ?_
    have hohm_le_A : (X ⊓ Subgroup.centralizer (X : Set S)).ohm p 1 ≤ A :=
      Subgroup.ohm_le_self.trans (inf_le_right.trans hC_le_A)
    have hcomm_bot : Subgroup.iterCommutator ((X ⊓ Subgroup.centralizer (X : Set S)).ohm p 1)
        (evenTransvectionSubgroup p f hij) (p - 1) = ⊥ :=
      le_bot_iff.mp ((Subgroup.iterCommutator_mono hohm_le_A le_rfl (p - 1)).trans
        (iterCommutator_eq_bot_of_three A _
          (iterCommutator_evenNormalAbelianSubgroup_evenTransvectionSubgroup_three p f hij)
          (by omega)).le)
    exact Subgroup.le_oliverSubgroup_of_iterCommutator_ohm_eq_bot hp_odd
      (isPGroup_evenLowerUnitriangularUnitary m p f hf) hcomm_bot

/-- **Theorem 3.5 (Oliver's conjecture for $\mathcal{S}$)**: for every prime $p \ge 5$ and
$q = p^f$ ($f \ne 0$), $J(\mathcal{S}) \le \mathfrak{X}(\mathcal{S})$. -/
theorem thompsonSubgroup_le_oliverSubgroup_evenLowerUnitriangularUnitary
    (m p f : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hf : f ≠ 0) :
    Subgroup.thompsonSubgroup p (evenLowerUnitriangularUnitary m p f) ≤
      Subgroup.oliverSubgroup p (evenLowerUnitriangularUnitary m p f) := by
  rw [oliverSubgroup_evenLowerUnitriangularUnitary_eq_top m p f hp5 hf]; exact le_top
end EvenOliverSubgroup
end Papers.arxiv_2412_02195
