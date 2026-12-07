module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. K. Kozlov, "A note on Jordan-Kronecker
   invariants of semi-direct sums of sl(n) with a commutative ideal", arXiv:2409.04454v1,
   https://arxiv.org/abs/2409.04454v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.SpecialLinearSemidirect
public import Mathlib.Basic.Complex.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Coadjoint Determinant Invariants of $\mathfrak{sl}_n \ltimes (K^n)^k$

This module constructs the block-Krylov polynomial matrix $M_y$ and its determinant $\det M_y$
inside the symmetric algebra
`SymmetricAlgebra K (LieAlgebra.SpecialLinearSemidirect (Fin n) (Fin k) K)`, proving its
evaluation formula on linear functionals (including `dualPairing Y l`) and exact polynomial
homogeneity in degree $\frac{(d + 1)(n + r)}{2}$ when $n = kd + r$.

All results in this module are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2409_04454.SemidirectSl`: complex specialization
  $\mathfrak{sl}_n(\mathbb{C}) \ltimes (\mathbb{C}^n)^k$.
* `Papers.arxiv_2409_04454.krylovColumnMatrix`,
  `Papers.arxiv_2409_04454.vorontsovMatrix`, `Papers.arxiv_2409_04454.vorontsovDet`:
  polynomial block-Krylov matrix $M_y$ and its determinant in $S(\mathfrak{g})$.
* `Papers.arxiv_2409_04454.evalPairLinear`,
  `Papers.arxiv_2409_04454.lift_evalPairLinear_vorontsovDet`,
  `Papers.arxiv_2409_04454.lift_dualPairing_vorontsovDet`: evaluation of $\det M_y$ on arbitrary
  traceless matrix pairs `(Z, L)` and on `dualPairing Y l`.
* `Papers.arxiv_2409_04454.two_mul_vorontsovDegree_eq`,
  `Papers.arxiv_2409_04454.vorontsovDet_mem_homogeneousSubmodule`: exact homogeneity of
  $\det M_y$ in degree $\frac{(d + 1)(n + r)}{2}$.

## Source correspondence

* Proof of Theorem 1.1 (`main.tex`, line 80, sentences 2–4):
  - Polynomial matrix $M_y = (L, Y^T L, \dots, (Y^T)^{d-1} L, (Y^T)^d l_{i_1}, \dots,
    (Y^T)^d l_{i_r})$ and determinant $\det M_y$: `krylovColumnMatrix`, `vorontsovMatrix`,
    `vorontsovDet`, `lift_dualPairing_vorontsovDet`.
  - Degree $\frac{(d + 1)(n + r)}{2}$ and homogeneity: `two_mul_vorontsovDegree_eq`,
    `vorontsovDet_mem_homogeneousSubmodule`.
-/

public section

namespace Papers.arxiv_2409_04454

open LieAlgebra LieAlgebra.SpecialLinearSemidirect Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Carrier Specialization and Block-Krylov Matrix Construction -/

/-- The complex semidirect sum Lie algebra
$\mathfrak{sl}_n(\mathbb{C}) \ltimes (\mathbb{C}^n)^k$ under the standard representation on each
copy of $\mathbb{C}^n$. -/
abbrev SemidirectSl (n k : ℕ) :=
  LieAlgebra.SpecialLinearSemidirect (Fin n) (Fin k) ℂ

/-- The $n \times n$ block-Krylov matrix
$(L, Z L, \dots, Z^{d-1} L, (Z^d L)_{*, \mathrm{cols}(0)}, \dots,
(Z^d L)_{*, \mathrm{cols}(r-1)})$ over a commutative ring `A`, for $n = kd + r$. -/
def krylovColumnMatrix {A : Type*} [CommRing A] {n k r : ℕ} (d : ℕ) (hn : n = k * d + r)
    (cols : Fin r → Fin k) (Z : Matrix (Fin n) (Fin n) A) (L : Matrix (Fin n) (Fin k) A) :
    Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i q ↦
    if hq : q.1 < k * d then
      have hk : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hq
      ((Z ^ (q.1 / k)) * L) i ⟨q.1 % k, Nat.mod_lt _ hk⟩
    else
      ((Z ^ d) * L) i (cols ⟨q.1 - k * d, by omega⟩)

/-- Unapplied definition of `krylovColumnMatrix`. -/
theorem krylovColumnMatrix_def {A : Type*} [CommRing A] {n k r : ℕ} (d : ℕ)
    (hn : n = k * d + r) (cols : Fin r → Fin k) (Z : Matrix (Fin n) (Fin n) A)
    (L : Matrix (Fin n) (Fin k) A) :
    krylovColumnMatrix d hn cols Z L =
      Matrix.of fun i q ↦
        if hq : q.1 < k * d then
          have hk : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hq
          ((Z ^ (q.1 / k)) * L) i ⟨q.1 % k, Nat.mod_lt _ hk⟩
        else
          ((Z ^ d) * L) i (cols ⟨q.1 - k * d, by omega⟩) := by
  rfl

/-- Entrywise evaluation of `krylovColumnMatrix`. -/
@[simp, grind =]
theorem krylovColumnMatrix_apply {A : Type*} [CommRing A] {n k r : ℕ} (d : ℕ)
    (hn : n = k * d + r) (cols : Fin r → Fin k) (Z : Matrix (Fin n) (Fin n) A)
    (L : Matrix (Fin n) (Fin k) A) (i q : Fin n) :
    krylovColumnMatrix d hn cols Z L i q =
      if hq : q.1 < k * d then
        have hk : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hq
        ((Z ^ (q.1 / k)) * L) i ⟨q.1 % k, Nat.mod_lt _ hk⟩
      else
        ((Z ^ d) * L) i (cols ⟨q.1 - k * d, by omega⟩) := by
  rfl

private theorem map_mul_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {m n p : ℕ} (M : Matrix (Fin m) (Fin n) A) (N : Matrix (Fin n) (Fin p) A) :
    (M.map f) * (N.map f) = (M * N).map f :=
  (Matrix.map_mul (L := M) (M := N) (f := f)).symm

private theorem map_pow_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (m : ℕ) :
    (M.map f) ^ m = (M ^ m).map f := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.map_one f (map_zero f) (map_one f)]
  | succ m ih =>
    rw [pow_succ', pow_succ', ih, map_mul_map]

/-- Ring homomorphisms commute with `krylovColumnMatrix`. -/
theorem mapMatrix_krylovColumnMatrix {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {n k r : ℕ} (d : ℕ) (hn : n = k * d + r) (cols : Fin r → Fin k)
    (Z : Matrix (Fin n) (Fin n) A) (L : Matrix (Fin n) (Fin k) A) :
    (krylovColumnMatrix d hn cols Z L).map f =
      krylovColumnMatrix d hn cols (Z.map f) (L.map f) := by
  ext i q
  simp only [Matrix.map_apply, krylovColumnMatrix_apply]
  split_ifs with hq
  · rw [map_pow_map, map_mul_map, Matrix.map_apply]
  · rw [map_pow_map, map_mul_map, Matrix.map_apply]

/-- Ring homomorphisms commute with the determinant of `krylovColumnMatrix`. -/
theorem map_det_krylovColumnMatrix {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {n k r : ℕ} (d : ℕ) (hn : n = k * d + r) (cols : Fin r → Fin k)
    (Z : Matrix (Fin n) (Fin n) A) (L : Matrix (Fin n) (Fin k) A) :
    f (krylovColumnMatrix d hn cols Z L).det =
      (krylovColumnMatrix d hn cols (Z.map f) (L.map f)).det := by
  rw [f.map_det, RingHom.mapMatrix_apply, mapMatrix_krylovColumnMatrix]

/-! ### 2. Linear Coordinate Generators in the Symmetric Algebra -/

/-- Linear element in $S(\mathfrak{sl}_n(K) \ltimes (K^n)^k)$ representing the $(a, s)$-coordinate
$l_s(e_a)$ on the commutative ideal summand. -/
def lEntry (K : Type*) [CommRing K] {n k : ℕ} (a : Fin n) (s : Fin k) :
    SymmetricAlgebra K (SpecialLinearSemidirect (Fin n) (Fin k) K) :=
  SymmetricAlgebra.ι K _
    (SpecialLinearSemidirect.inl (Fin n) (Fin k) K (Pi.single s (Pi.single a 1)))

/-- Unapplied formula for `lEntry`. -/
theorem lEntry_def (K : Type*) [CommRing K] {n k : ℕ} (a : Fin n) (s : Fin k) :
    lEntry K a s =
      SymmetricAlgebra.ι K _
        (SpecialLinearSemidirect.inl (Fin n) (Fin k) K (Pi.single s (Pi.single a 1))) := by
  rfl

private noncomputable def slTransposeElem (K : Type*) [Field K] {n : ℕ} (a b : Fin n) :
    SpecialLinear.sl (Fin n) K :=
  if hab : a = b then
    (n : K)⁻¹ • ∑ c : Fin n, SpecialLinear.singleSubSingle a c (1 : K)
  else
    SpecialLinear.single a b hab (1 : K)

/-- Linear element in $S(\mathfrak{sl}_n(K) \ltimes (K^n)^k)$ representing the $(a, b)$-entry of
$Y^T$ for $Y \in \mathfrak{sl}_n(K)$ under the trace pairing. -/
noncomputable def yTransposeEntry (K : Type*) [Field K] {n k : ℕ} (a b : Fin n) :
    SymmetricAlgebra K (SpecialLinearSemidirect (Fin n) (Fin k) K) :=
  SymmetricAlgebra.ι K _
    (SpecialLinearSemidirect.inr (Fin n) (Fin k) K (slTransposeElem K a b))

/-- The $n \times k$ matrix $L$ of linear generators `lEntry` in
$S(\mathfrak{sl}_n(K) \ltimes (K^n)^k)$. -/
def lMatrix (K : Type*) [CommRing K] (n k : ℕ) :
    Matrix (Fin n) (Fin k) (SymmetricAlgebra K (SpecialLinearSemidirect (Fin n) (Fin k) K)) :=
  Matrix.of (lEntry K)

/-- Entrywise evaluation of `lMatrix`. -/
@[simp, grind =]
theorem lMatrix_apply (K : Type*) [CommRing K] {n k : ℕ} (a : Fin n) (s : Fin k) :
    lMatrix K n k a s = lEntry K a s := by
  rfl

/-- The $n \times n$ matrix $Y^T$ of linear generators `yTransposeEntry` in
$S(\mathfrak{sl}_n(K) \ltimes (K^n)^k)$. -/
noncomputable def yTransposeMatrix (K : Type*) [Field K] (n k : ℕ) :
    Matrix (Fin n) (Fin n) (SymmetricAlgebra K (SpecialLinearSemidirect (Fin n) (Fin k) K)) :=
  Matrix.of (yTransposeEntry K)

/-- Entrywise evaluation of `yTransposeMatrix`. -/
@[simp, grind =]
theorem yTransposeMatrix_apply (K : Type*) [Field K] {n k : ℕ} (a b : Fin n) :
    yTransposeMatrix K n k a b = yTransposeEntry K a b := by
  rfl

/-- The $n \times n$ Vorontsov polynomial matrix $M_y$ with entries in
$S(\mathfrak{sl}_n(K) \ltimes (K^n)^k)$. -/
noncomputable def vorontsovMatrix (K : Type*) [Field K] {n k r : ℕ} (d : ℕ)
    (hn : n = k * d + r) (cols : Fin r → Fin k) :
    Matrix (Fin n) (Fin n) (SymmetricAlgebra K (SpecialLinearSemidirect (Fin n) (Fin k) K)) :=
  krylovColumnMatrix d hn cols (yTransposeMatrix K n k) (lMatrix K n k)

/-- Explicit definition of `vorontsovMatrix` in terms of `krylovColumnMatrix`. -/
theorem vorontsovMatrix_def (K : Type*) [Field K] {n k r : ℕ} (d : ℕ)
    (hn : n = k * d + r) (cols : Fin r → Fin k) :
    vorontsovMatrix K d hn cols =
      krylovColumnMatrix d hn cols (yTransposeMatrix K n k) (lMatrix K n k) := by
  rfl

/-- The determinant $\det M_y \in S(\mathfrak{sl}_n(K) \ltimes (K^n)^k)$ of `vorontsovMatrix`. -/
noncomputable def vorontsovDet (K : Type*) [Field K] {n k r : ℕ} (d : ℕ)
    (hn : n = k * d + r) (cols : Fin r → Fin k) :
    SymmetricAlgebra K (SpecialLinearSemidirect (Fin n) (Fin k) K) :=
  (vorontsovMatrix K d hn cols).det

/-- Explicit definition of `vorontsovDet` as `(vorontsovMatrix K d hn cols).det`. -/
theorem vorontsovDet_def (K : Type*) [Field K] {n k r : ℕ} (d : ℕ)
    (hn : n = k * d + r) (cols : Fin r → Fin k) :
    vorontsovDet K d hn cols = (vorontsovMatrix K d hn cols).det := by
  rfl

private theorem trace_mul_single_apply {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (a b : Fin n) (c : R) :
    (M * Matrix.single a b c).trace = M b a * c := by
  rw [Matrix.trace, Finset.sum_eq_single b]
  · simp [Matrix.diag, Matrix.mul_apply, Matrix.single]
  · intro x _ hxb; simp [Matrix.diag, Matrix.mul_apply, Matrix.single, hxb.symm]
  · intro hb; exact (hb (Finset.mem_univ _)).elim

private theorem trace_mul_map_slTransposeElem {K R : Type*} [Field K] [CharZero K] [CommRing R]
    [Algebra K R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (hM : M.trace = 0) (a b : Fin n) :
    (M * (slTransposeElem K a b).val.map (algebraMap K R)).trace = M b a := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ a)
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  dsimp only [slTransposeElem]
  split_ifs with hab
  · subst hab
    rw [SetLike.val_smul, Submodule.coe_sum]
    have hmap : (((n : K)⁻¹ • ∑ c : Fin n, (SpecialLinear.singleSubSingle a c (1 : K)).val).map
        (algebraMap K R)) =
        algebraMap K R (n : K)⁻¹ •
          ∑ c : Fin n,
            (Matrix.single a a (1 : R) - Matrix.single c c (1 : R)) := by
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.sum_apply,
        SpecialLinear.val_singleSubSingle, Matrix.sub_apply, Matrix.single, Matrix.of_apply,
        smul_eq_mul, map_mul, map_sum, map_sub]
      congr 1
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      split_ifs <;> simp
    rw [hmap, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum]
    have hterm : ∀ c : Fin n,
        (M * (Matrix.single a a (1 : R) - Matrix.single c c (1 : R))).trace =
          M a a - M c c := by
      intro c
      rw [Matrix.mul_sub, Matrix.trace_sub, trace_mul_single_apply, trace_mul_single_apply,
        mul_one, mul_one]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have htr : ∑ x : Fin n, M x x = 0 := hM
    rw [htr, sub_zero, nsmul_eq_mul, smul_eq_mul, ← mul_assoc, ← map_natCast (algebraMap K R),
      ← map_mul, inv_mul_cancel₀ hnK, map_one, one_mul]
  · have hmap : ((SpecialLinear.single a b hab (1 : K)).val.map (algebraMap K R)) =
        Matrix.single a b (1 : R) := by
      ext i j; simp [SpecialLinear.val_single, Matrix.single]
    rw [hmap, trace_mul_single_apply, mul_one]

/-- General `K`-linear map from `SpecialLinearSemidirect (Fin n) (Fin k) K` into a commutative
`K`-algebra `R` induced by a matrix `Z` (representing $Y^T$) and column matrix `L`. -/
def evalPairLinear {K R : Type*} [CommRing K] [CommRing R] [Algebra K R] {n k : ℕ}
    (Z : Matrix (Fin n) (Fin n) R) (L : Matrix (Fin n) (Fin k) R) :
    SpecialLinearSemidirect (Fin n) (Fin k) K →ₗ[K] R where
  toFun z :=
    (Zᵀ * z.right.val.map (algebraMap K R)).trace +
      ∑ j : Fin k, ∑ i : Fin n, L i j * algebraMap K R (z.left j i)
  map_add' x y := by
    have hmap : ((x + y).right.val.map (algebraMap K R)) =
        x.right.val.map (algebraMap K R) + y.right.val.map (algebraMap K R) := by
      ext i j; exact map_add (algebraMap K R) _ _
    have hleft : ∀ j i, algebraMap K R ((x + y).left j i) =
        algebraMap K R (x.left j i) + algebraMap K R (y.left j i) :=
      fun j i ↦ map_add (algebraMap K R) _ _
    simp only [hmap, hleft, Matrix.trace_add, mul_add, Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    have hmap : ((c • x).right.val.map (algebraMap K R)) =
        c • x.right.val.map (algebraMap K R) := by
      ext i j
      change algebraMap K R (c * x.right.val i j) = c • algebraMap K R (x.right.val i j)
      rw [map_mul, Algebra.smul_def]
    have hleft : ∀ j i, L i j * algebraMap K R ((c • x).left j i) =
        c • (L i j * algebraMap K R (x.left j i)) := by
      intro j i
      change L i j * algebraMap K R (c * x.left j i) = c • (L i j * algebraMap K R (x.left j i))
      rw [map_mul, Algebra.smul_def]
      ring
    simp only [RingHom.id_apply, hmap, hleft, Matrix.mul_smul, Matrix.trace_smul,
      ← Finset.smul_sum, smul_add]

/-- Pointwise evaluation formula for `evalPairLinear`. -/
@[simp, grind =]
theorem evalPairLinear_apply {K R : Type*} [CommRing K] [CommRing R] [Algebra K R] {n k : ℕ}
    (Z : Matrix (Fin n) (Fin n) R) (L : Matrix (Fin n) (Fin k) R)
    (z : SpecialLinearSemidirect (Fin n) (Fin k) K) :
    evalPairLinear Z L z =
      (Zᵀ * z.right.val.map (algebraMap K R)).trace +
        ∑ j : Fin k, ∑ i : Fin n, L i j * algebraMap K R (z.left j i) := by
  rfl

/-- Evaluating `lEntry K a s` under `evalPairLinear Z L` recovers `L a s`. -/
theorem lift_evalPairLinear_lEntry {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    {n k : ℕ} (Z : Matrix (Fin n) (Fin n) R) (L : Matrix (Fin n) (Fin k) R)
    (a : Fin n) (s : Fin k) :
    SymmetricAlgebra.lift (evalPairLinear Z L) (lEntry K a s) = L a s := by
  rw [lEntry_def, SymmetricAlgebra.lift_ι_apply, evalPairLinear_apply, inl_right, inl_left]
  have hzero : ((0 : SpecialLinear.sl (Fin n) K).val.map (algebraMap K R)) = 0 := by
    ext i j; exact map_zero (algebraMap K R)
  rw [hzero, Matrix.mul_zero, Matrix.trace_zero, zero_add, Finset.sum_eq_single s]
  · rw [Pi.single_eq_same, Finset.sum_eq_single a]
    · simp
    · intro i _ hia; simp [Pi.single_eq_of_ne hia]
    · intro ha; exact (ha (Finset.mem_univ _)).elim
  · intro j _ hjs; simp [Pi.single_eq_of_ne hjs]
  · intro hs; exact (hs (Finset.mem_univ _)).elim

/-- Evaluating `yTransposeEntry K a b` under `evalPairLinear Z L` for traceless `Z` recovers
`Z a b`. -/
theorem lift_evalPairLinear_yTransposeEntry {K R : Type*} [Field K] [CharZero K]
    [CommRing R] [Algebra K R] {n k : ℕ} (Z : Matrix (Fin n) (Fin n) R) (hZ : Z.trace = 0)
    (L : Matrix (Fin n) (Fin k) R) (a b : Fin n) :
    SymmetricAlgebra.lift (evalPairLinear Z L) (yTransposeEntry K a b) = Z a b := by
  dsimp only [yTransposeEntry]
  rw [SymmetricAlgebra.lift_ι_apply, evalPairLinear_apply, inr_right, inr_left]
  have hright : ∑ j : Fin k, ∑ i : Fin n, L i j *
      algebraMap K R ((0 : Fin k → Fin n → K) j i) = 0 := by simp
  rw [hright, add_zero]
  have hZt : Zᵀ.trace = 0 := by rwa [Matrix.trace_transpose]
  simpa using trace_mul_map_slTransposeElem Zᵀ hZt a b

/-- Evaluating `vorontsovDet` under `evalPairLinear Z L` for traceless `Z` computes the
determinant of `krylovColumnMatrix d hn cols Z L`. -/
theorem lift_evalPairLinear_vorontsovDet {K R : Type*} [Field K] [CharZero K]
    [CommRing R] [Algebra K R] {n k r : ℕ} (d : ℕ) (hn : n = k * d + r) (cols : Fin r → Fin k)
    (Z : Matrix (Fin n) (Fin n) R) (hZ : Z.trace = 0) (L : Matrix (Fin n) (Fin k) R) :
    SymmetricAlgebra.lift (evalPairLinear Z L) (vorontsovDet K d hn cols) =
      (krylovColumnMatrix d hn cols Z L).det := by
  rw [vorontsovDet_def, vorontsovMatrix_def]
  let f : SymmetricAlgebra K (SpecialLinearSemidirect (Fin n) (Fin k) K) →+* R :=
    (SymmetricAlgebra.lift (evalPairLinear Z L)).toRingHom
  change f (krylovColumnMatrix d hn cols (yTransposeMatrix K n k) (lMatrix K n k)).det = _
  rw [map_det_krylovColumnMatrix]
  have hZ' : (yTransposeMatrix K n k).map f = Z := by
    ext a b
    exact lift_evalPairLinear_yTransposeEntry (K := K) Z hZ L a b
  have hL' : (lMatrix K n k).map f = L := by
    ext a s
    exact lift_evalPairLinear_lEntry (K := K) Z L a s
  rw [hZ', hL']

private theorem dualPairing_eq_evalPairLinear {K : Type*} [CommRing K] {n k : ℕ}
    (Y : SpecialLinear.sl (Fin n) K) (l : Fin k → Fin n → K) :
    dualPairing Y l = evalPairLinear Y.valᵀ (colMatrix l) := by
  ext z
  simp only [dualPairing_apply, evalPairLinear_apply, Algebra.algebraMap_self, RingHom.id_apply,
    Matrix.transpose_transpose, dotProduct, colMatrix_apply]
  have hmap : z.right.val.map (RingHom.id K) = z.right.val := by ext; rfl
  rw [hmap]

/-- Evaluating `lEntry K a s` at `dualPairing Y l` recovers the scalar coordinate `l s a`. -/
@[simp]
theorem lift_dualPairing_lEntry {K : Type*} [CommRing K] {n k : ℕ}
    (Y : SpecialLinear.sl (Fin n) K) (l : Fin k → Fin n → K) (a : Fin n) (s : Fin k) :
    SymmetricAlgebra.lift (dualPairing Y l) (lEntry K a s) = l s a := by
  rw [dualPairing_eq_evalPairLinear, lift_evalPairLinear_lEntry, colMatrix_apply]

/-- Evaluating `yTransposeEntry K a b` at `dualPairing Y l` in characteristic zero recovers the
$(a, b)$-entry of $Y^T$. -/
@[simp]
theorem lift_dualPairing_yTransposeEntry {K : Type*} [Field K] [CharZero K] {n k : ℕ}
    (Y : SpecialLinear.sl (Fin n) K) (l : Fin k → Fin n → K) (a b : Fin n) :
    SymmetricAlgebra.lift (dualPairing Y l) (yTransposeEntry K a b) = Y.valᵀ a b := by
  rw [dualPairing_eq_evalPairLinear]
  exact lift_evalPairLinear_yTransposeEntry Y.valᵀ (by rw [Matrix.trace_transpose]; exact Y.prop)
    (colMatrix l) a b

/-- Evaluating `vorontsovDet` at `dualPairing Y l` in characteristic zero gives the determinant of
the scalar Vorontsov matrix $M_y(Y, L)$. -/
theorem lift_dualPairing_vorontsovDet {K : Type*} [Field K] [CharZero K] {n k r : ℕ} (d : ℕ)
    (hn : n = k * d + r) (cols : Fin r → Fin k) (Y : SpecialLinear.sl (Fin n) K)
    (l : Fin k → Fin n → K) :
    SymmetricAlgebra.lift (dualPairing Y l) (vorontsovDet K d hn cols) =
      (krylovColumnMatrix d hn cols Y.valᵀ (colMatrix l)).det := by
  rw [dualPairing_eq_evalPairLinear]
  exact lift_evalPairLinear_vorontsovDet d hn cols Y.valᵀ
    (by rw [Matrix.trace_transpose]; exact Y.prop) (colMatrix l)

/-! ### 3. Degree Identity and Homogeneity of `vorontsovDet` -/

private theorem two_mul_sum_range_succ (d : ℕ) :
    2 * ∑ m ∈ Finset.range d, (m + 1) = d * (d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- Twice the integer degree $\lfloor (d + 1)(n + r) / 2 \rfloor$ equals $(d + 1)(n + r)$ whenever
$n = kd + r$, witnessing that $(d + 1)(n + r)$ is always even. -/
theorem two_mul_vorontsovDegree_eq {n k d r : ℕ} (hn : n = k * d + r) :
    2 * ((d + 1) * (n + r) / 2) = (d + 1) * (n + r) := by
  have heven : (d + 1) * (n + r) =
      2 * (k * (∑ m ∈ Finset.range d, (m + 1)) + r * (d + 1)) := by
    calc (d + 1) * (n + r)
        = k * (d * (d + 1)) + 2 * r * (d + 1) := by rw [hn]; ring
      _ = k * (2 * ∑ m ∈ Finset.range d, (m + 1)) + 2 * r * (d + 1) := by
          rw [two_mul_sum_range_succ]
      _ = 2 * (k * (∑ m ∈ Finset.range d, (m + 1)) + r * (d + 1)) := by ring
  rw [heven, Nat.mul_div_cancel_left _ (by omega)]

private def krylovColEquiv {n k d r : ℕ} (hk : 0 < k) (hn : n = k * d + r) :
    (Fin d × Fin k) ⊕ Fin r ≃ Fin n where
  toFun
    | Sum.inl (m, j) => ⟨m.1 * k + j.1, by have := m.2; have := j.2; nlinarith⟩
    | Sum.inr t => ⟨k * d + t.1, by omega⟩
  invFun q :=
    if hq : q.1 < k * d then
      Sum.inl (⟨q.1 / k, (Nat.div_lt_iff_lt_mul hk).mpr (by rw [mul_comm]; exact hq)⟩,
        ⟨q.1 % k, Nat.mod_lt _ hk⟩)
    else
      Sum.inr ⟨q.1 - k * d, by omega⟩
  left_inv x := by
    rcases x with ⟨m, j⟩ | t
    · have hlt : m.1 * k + j.1 < k * d := by have := m.2; have := j.2; nlinarith
      simp only [dite_eq_left hlt]
      have hdiv : (m.1 * k + j.1) / k = m.1 := by
        rw [mul_comm m.1 k, Nat.mul_add_div hk, Nat.div_eq_of_lt j.2, add_zero]
      have hmod : (m.1 * k + j.1) % k = j.1 := by
        rw [mul_comm m.1 k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
      congr 1; ext <;> simp [hdiv, hmod]
    · have hlt : ¬ (k * d + t.1 < k * d) := by omega
      simp only [dite_eq_right hlt]
      congr 1; ext; simp
  right_inv q := by
    dsimp only
    split_ifs with hq
    · ext; dsimp only; have := Nat.div_add_mod q.1 k; linarith
    · ext; dsimp only; omega

private theorem prod_mem_homogeneousSubmodule {R M ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (s : Finset ι) (f : ι → SymmetricAlgebra R M) (deg : ι → ℕ)
    (hf : ∀ i ∈ s, f i ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R M (deg i)) :
    ∏ i ∈ s, f i ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R M (∑ i ∈ s, deg i) := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    simp
  | cons a s has ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact SetLike.mul_mem_graded (hf a (Finset.mem_cons_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem pow_mul_lMatrix_mem_homogeneousSubmodule (K : Type*) [Field K] (n k m : ℕ)
    (i : Fin n) (j : Fin k) :
    ((yTransposeMatrix K n k ^ m) * lMatrix K n k) i j ∈
      TauCeti.SymmetricAlgebra.homogeneousSubmodule K
        (SpecialLinearSemidirect (Fin n) (Fin k) K) (m + 1) := by
  induction m generalizing i with
  | zero =>
    rw [pow_zero, Matrix.one_mul, zero_add, lMatrix_apply]
    exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K _ _
  | succ m ih =>
    rw [pow_succ', Matrix.mul_assoc, Matrix.mul_apply]
    have hdeg : m + 1 + 1 = 1 + (m + 1) := by omega
    rw [hdeg]
    refine Submodule.sum_mem _ fun c _ ↦ ?_
    exact SetLike.mul_mem_graded
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K _ _) (ih c)

/-- Every Vorontsov determinant `vorontsovDet K d hn cols` is homogeneous of degree
$\frac{(d + 1)(n + r)}{2}$ in $S(\mathfrak{sl}_n(K) \ltimes (K^n)^k)$. -/
theorem vorontsovDet_mem_homogeneousSubmodule (K : Type*) [Field K] {n k r : ℕ} (d : ℕ)
    (hn : n = k * d + r) (cols : Fin r → Fin k) :
    vorontsovDet K d hn cols ∈
      TauCeti.SymmetricAlgebra.homogeneousSubmodule K
        (SpecialLinearSemidirect (Fin n) (Fin k) K) ((d + 1) * (n + r) / 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · subst hn
      have hEmpty : IsEmpty (Fin (0 * d + 0)) := by simp
      rw [vorontsovDet_def, Matrix.det_isEmpty]
      simp
    · exact Fin.elim0 (cols ⟨0, hr⟩)
  · let colDeg : Fin n → ℕ := fun q ↦ if q.1 < k * d then q.1 / k + 1 else d + 1
    have hsum : ∑ q : Fin n, colDeg q = (d + 1) * (n + r) / 2 := by
      rw [← Equiv.sum_comp (krylovColEquiv hk hn), Fintype.sum_sum_type, Fintype.sum_prod_type]
      have hleft : ∀ m : Fin d, ∀ j : Fin k,
          colDeg (krylovColEquiv hk hn (Sum.inl (m, j))) = m.1 + 1 := by
        intro m j
        dsimp only [colDeg, krylovColEquiv, Equiv.coe_fn_mk]
        have hlt : m.1 * k + j.1 < k * d := by have := m.2; have := j.2; nlinarith
        rw [ite_eq_left hlt, mul_comm m.1 k, Nat.mul_add_div hk, Nat.div_eq_of_lt j.2, add_zero]
      have hright : ∀ t : Fin r,
          colDeg (krylovColEquiv hk hn (Sum.inr t)) = d + 1 := by
        intro t
        dsimp only [colDeg, krylovColEquiv, Equiv.coe_fn_mk]
        have hlt : ¬ (k * d + t.1 < k * d) := by omega
        rw [ite_eq_right hlt]
      simp_rw [hleft, hright, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hrange : (∑ m : Fin d, k * (m.1 + 1)) = k * ∑ m ∈ Finset.range d, (m + 1) := by
        rw [← Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun m ↦ m + 1) d]
      rw [hrange]
      have htwo := two_mul_vorontsovDegree_eq hn
      have htwo' : 2 * (k * ∑ m ∈ Finset.range d, (m + 1) + r * (d + 1)) =
          (d + 1) * (n + r) := by
        calc 2 * (k * ∑ m ∈ Finset.range d, (m + 1) + r * (d + 1))
            = k * (2 * ∑ m ∈ Finset.range d, (m + 1)) + 2 * r * (d + 1) := by ring
          _ = k * (d * (d + 1)) + 2 * r * (d + 1) := by rw [two_mul_sum_range_succ]
          _ = (d + 1) * (n + r) := by rw [hn]; ring
      omega
    rw [← hsum, vorontsovDet_def, Matrix.det_apply]
    refine Submodule.sum_mem _ fun σ _ ↦ ?_
    refine zsmul_mem ?_ (Equiv.Perm.sign σ : ℤ)
    refine prod_mem_homogeneousSubmodule Finset.univ _ colDeg fun q _ ↦ ?_
    rw [vorontsovMatrix_def, krylovColumnMatrix_apply]
    dsimp only [colDeg]
    split_ifs with hq
    · exact pow_mul_lMatrix_mem_homogeneousSubmodule K n k (q.1 / k) (σ q) _
    · exact pow_mul_lMatrix_mem_homogeneousSubmodule K n k d (σ q) _

end Papers.arxiv_2409_04454
