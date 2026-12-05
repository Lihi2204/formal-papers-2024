module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. N. Panov, "Fields of $U$-invariants of
   matrix tuples", arXiv:2404.04944, https://arxiv.org/abs/2404.04944. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic

/-!
# Definitions for $U$-Invariants of Matrix Tuples (`arXiv:2404.04944`)

This module defines the polynomial algebras, rational function fields, adjoint action of
$\mathrm{GL}(n)$ and its upper unitriangular subgroup $U = \mathrm{UT}(n)$, minors $M_{ij}(X)$,
$N_{jk}(Y)$, $D_k(X)$, invariant polynomials $P_{ik}(X, Y)$ and $P_{ik}(X)$, and
anti-triangular sections $\mathcal{S}$ and $\mathcal{S}_{\mathcal{H}}$ from Sections 1–3 of
A. N. Panov, *"Fields of $U$-invariants of matrix tuples"*.
-/

public section

namespace Papers.arxiv_2404_04944

/-- The algebra `K[Mat(n)^⊕m]` of regular functions on `m`-tuples of `n × n` matrices over `K`. -/
abbrev MatPoly (K : Type*) [Field K] (m n : ℕ) : Type _ :=
  MvPolynomial (Fin m × Fin n × Fin n) K

/-- The field `K(Mat(n)^⊕m)` of rational functions on `m`-tuples of `n × n` matrices over `K`. -/
abbrev MatRat (K : Type*) [Field K] (m n : ℕ) : Type _ :=
  FractionRing (MatPoly K m n)

/-- Canonical embedding of `K[Mat(n)^⊕m]` into its field of fractions `K(Mat(n)^⊕m)`. -/
noncomputable def toMatRat (K : Type*) [Field K] (m n : ℕ) :
    MatPoly K m n →ₐ[K] MatRat K m n :=
  IsScalarTower.toAlgHom K (MatPoly K m n) (MatRat K m n)

lemma toMatRat_def (K : Type*) [Field K] (m n : ℕ) :
    toMatRat K m n = IsScalarTower.toAlgHom K (MatPoly K m n) (MatRat K m n) := by
  unfold toMatRat
  rfl

lemma toMatRat_injective (K : Type*) [Field K] (m n : ℕ) :
    Function.Injective (toMatRat K m n) := by
  unfold toMatRat
  exact IsFractionRing.injective (MatPoly K m n) (MatRat K m n)

/-- The subgroup `U = UT(n)` of upper unitriangular `n × n` matrices over `K`. -/
abbrev UnitriangularGroup (K : Type*) [Field K] (n : ℕ) : Subgroup (GL (Fin n) K) :=
  TauCeti.upperUnitriangularGroup (Fin n) K

/-- The `l`-th generic `n × n` coordinate matrix `X_l` with entries in `K[Mat(n)^⊕m]`. -/
noncomputable def genericMatrix (K : Type*) [Field K] (m n : ℕ) (l : Fin m) :
    Matrix (Fin n) (Fin n) (MatPoly K m n) :=
  Matrix.of fun i j ↦ MvPolynomial.X (l, i, j)

@[simp]
lemma genericMatrix_apply (K : Type*) [Field K] (m n : ℕ) (l : Fin m) (i j : Fin n) :
    genericMatrix K m n l i j = MvPolynomial.X (l, i, j) := by
  unfold genericMatrix
  rfl

/-- First generic `n × n` matrix `X` on `Mat(n) ⊕ Mat(n)`. -/
noncomputable abbrev X₂ (K : Type*) [Field K] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MatPoly K 2 n) :=
  genericMatrix K 2 n 0

/-- Second generic `n × n` matrix `Y` on `Mat(n) ⊕ Mat(n)`. -/
noncomputable abbrev Y₂ (K : Type*) [Field K] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MatPoly K 2 n) :=
  genericMatrix K 2 n 1

/-- Conjugated generic matrix `g⁻¹ X_l g` over `K[Mat(n)^⊕m]`. -/
noncomputable def conjGenericMatrix (K : Type*) [Field K] (m n : ℕ)
    (g : GL (Fin n) K) (l : Fin m) :
    Matrix (Fin n) (Fin n) (MatPoly K m n) :=
  (g⁻¹ : GL (Fin n) K).val.map (algebraMap K (MatPoly K m n)) *
    genericMatrix K m n l *
    (g : GL (Fin n) K).val.map (algebraMap K (MatPoly K m n))

lemma conjGenericMatrix_def (K : Type*) [Field K] (m n : ℕ) (g : GL (Fin n) K) (l : Fin m) :
    conjGenericMatrix K m n g l =
      (g⁻¹ : GL (Fin n) K).val.map (algebraMap K (MatPoly K m n)) *
        genericMatrix K m n l *
        (g : GL (Fin n) K).val.map (algebraMap K (MatPoly K m n)) := by
  unfold conjGenericMatrix
  rfl

/-- Action `ρ(g)` of `g ∈ GL(n, K)` on `K[Mat(n)^⊕m]` via `(ρ(g) f)(X) = f(g⁻¹ X g)`. -/
noncomputable def rhoAlgHom (K : Type*) [Field K] (m n : ℕ) (g : GL (Fin n) K) :
    MatPoly K m n →ₐ[K] MatPoly K m n :=
  MvPolynomial.aeval (fun p : Fin m × Fin n × Fin n ↦ conjGenericMatrix K m n g p.1 p.2.1 p.2.2)

@[simp]
lemma rhoAlgHom_X (K : Type*) [Field K] (m n : ℕ) (g : GL (Fin n) K) (l : Fin m) (i j : Fin n) :
    rhoAlgHom K m n g (MvPolynomial.X (l, i, j)) = conjGenericMatrix K m n g l i j := by
  unfold rhoAlgHom
  exact MvPolynomial.aeval_X _ (l, i, j)

lemma rhoAlgHom_mapMatrix_genericMatrix (K : Type*) [Field K] (m n : ℕ)
    (g : GL (Fin n) K) (l : Fin m) :
    (rhoAlgHom K m n g).mapMatrix (genericMatrix K m n l) = conjGenericMatrix K m n g l := by
  ext i j
  simp

private lemma rhoAlgHom_one (K : Type*) [Field K] (m n : ℕ) :
    rhoAlgHom K m n 1 = AlgHom.id K (MatPoly K m n) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨l, i, j⟩
  rw [rhoAlgHom_X, conjGenericMatrix_def]
  have h1 : ((1 : GL (Fin n) K)⁻¹ : GL (Fin n) K).val = 1 := by simp
  have h2 : ((1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 := rfl
  rw [h1, h2, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, Matrix.mul_one,
    AlgHom.coe_id, id_eq, genericMatrix_apply]

private lemma rhoAlgHom_mul (K : Type*) [Field K] (m n : ℕ) (g h : GL (Fin n) K) :
    rhoAlgHom K m n (g * h) = (rhoAlgHom K m n g).comp (rhoAlgHom K m n h) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨l, i, j⟩
  rw [AlgHom.comp_apply, rhoAlgHom_X, rhoAlgHom_X]
  have hmap : (rhoAlgHom K m n g).mapMatrix (conjGenericMatrix K m n h l) =
      conjGenericMatrix K m n (g * h) l := by
    rw [conjGenericMatrix_def, conjGenericMatrix_def, map_mul, map_mul,
      rhoAlgHom_mapMatrix_genericMatrix]
    have hconst : ∀ M : Matrix (Fin n) (Fin n) K,
        (rhoAlgHom K m n g).mapMatrix (M.map (algebraMap K (MatPoly K m n))) =
          M.map (algebraMap K (MatPoly K m n)) := by
      intro M
      ext a b
      simp
    rw [hconst, hconst]
    have hinv : ((g * h)⁻¹ : GL (Fin n) K).val = (h⁻¹ : GL (Fin n) K).val *
        (g⁻¹ : GL (Fin n) K).val := by
      rw [mul_inv_rev, Units.val_mul]
    have hval : ((g * h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        (g : GL (Fin n) K).val * (h : GL (Fin n) K).val :=
      Units.val_mul g h
    rw [hinv, hval, Matrix.map_mul, Matrix.map_mul, conjGenericMatrix_def]
    simp only [Matrix.mul_assoc]
  exact (congrFun (congrFun hmap i) j).symm

/-- Group homomorphism `GL(n, K) →* Aut_K(K[Mat(n)^⊕m])`. -/
noncomputable def rhoAlgEquiv (K : Type*) [Field K] (m n : ℕ) :
    GL (Fin n) K →* (MatPoly K m n ≃ₐ[K] MatPoly K m n) where
  toFun g := AlgEquiv.ofAlgHom (rhoAlgHom K m n g) (rhoAlgHom K m n g⁻¹)
    (by rw [← rhoAlgHom_mul, mul_inv_cancel, rhoAlgHom_one])
    (by rw [← rhoAlgHom_mul, inv_mul_cancel, rhoAlgHom_one])
  map_one' := AlgEquiv.ext fun x ↦ DFunLike.congr_fun (rhoAlgHom_one K m n) x
  map_mul' g h := AlgEquiv.ext fun x ↦ DFunLike.congr_fun (rhoAlgHom_mul K m n g h) x

@[simp]
lemma rhoAlgEquiv_apply (K : Type*) [Field K] (m n : ℕ) (g : GL (Fin n) K)
    (f : MatPoly K m n) :
    rhoAlgEquiv K m n g f = rhoAlgHom K m n g f := by
  unfold rhoAlgEquiv
  rfl

/-- Group homomorphism `GL(n, K) →* Aut_K(K(Mat(n)^⊕m))` extending `rhoAlgEquiv`. -/
noncomputable def ratRhoAlgEquiv (K : Type*) [Field K] (m n : ℕ) :
    GL (Fin n) K →* (MatRat K m n ≃ₐ[K] MatRat K m n) where
  toFun g :=
    { toRingEquiv := IsFractionRing.ringEquivOfRingEquivHom (MatPoly K m n) (MatRat K m n)
        (rhoAlgEquiv K m n g).toRingEquiv
      commutes' := fun c ↦ by
        change IsFractionRing.ringEquivOfRingEquiv (rhoAlgEquiv K m n g).toRingEquiv
          (algebraMap K (MatRat K m n) c) = algebraMap K (MatRat K m n) c
        rw [IsScalarTower.algebraMap_apply K (MatPoly K m n) (MatRat K m n) c,
          IsFractionRing.ringEquivOfRingEquiv_algebraMap]
        simp }
  map_one' := AlgEquiv.ext fun x ↦ by
    change IsFractionRing.ringEquivOfRingEquivHom (MatPoly K m n) (MatRat K m n)
      (rhoAlgEquiv K m n 1).toRingEquiv x = x
    rw [map_one]
    exact DFunLike.congr_fun
      (IsFractionRing.ringEquivOfRingEquivHom (MatPoly K m n) (MatRat K m n)).map_one x
  map_mul' g h := AlgEquiv.ext fun x ↦ by
    change IsFractionRing.ringEquivOfRingEquivHom (MatPoly K m n) (MatRat K m n)
      (rhoAlgEquiv K m n (g * h)).toRingEquiv x = _
    rw [map_mul]
    exact DFunLike.congr_fun
      ((IsFractionRing.ringEquivOfRingEquivHom (MatPoly K m n) (MatRat K m n)).map_mul
        (rhoAlgEquiv K m n g).toRingEquiv (rhoAlgEquiv K m n h).toRingEquiv) x

@[simp]
lemma ratRhoAlgEquiv_toMatRat (K : Type*) [Field K] (m n : ℕ) (g : GL (Fin n) K)
    (f : MatPoly K m n) :
    ratRhoAlgEquiv K m n g (toMatRat K m n f) = toMatRat K m n (rhoAlgEquiv K m n g f) := by
  unfold ratRhoAlgEquiv toMatRat
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (rhoAlgEquiv K m n g).toRingEquiv f

/-- The subalgebra `K[Mat(n)^⊕m]^U` of `U`-invariant polynomials. -/
noncomputable def uInvariantSubalgebra (K : Type*) [Field K] (m n : ℕ) :
    Subalgebra K (MatPoly K m n) where
  carrier := {f : MatPoly K m n | ∀ u ∈ UnitriangularGroup K n, rhoAlgEquiv K m n u f = f}
  mul_mem' {a b} ha hb u hu := by rw [map_mul, ha u hu, hb u hu]
  one_mem' u _ := map_one _
  add_mem' {a b} ha hb u hu := by rw [map_add, ha u hu, hb u hu]
  zero_mem' u _ := map_zero _
  algebraMap_mem' c u _ := AlgEquiv.commutes _ c

@[simp]
lemma mem_uInvariantSubalgebra (K : Type*) [Field K] (m n : ℕ) (f : MatPoly K m n) :
    f ∈ uInvariantSubalgebra K m n ↔
      ∀ u ∈ UnitriangularGroup K n, rhoAlgEquiv K m n u f = f := by
  unfold uInvariantSubalgebra
  rfl

/-- The field `K(Mat(n)^⊕m)^U` of `U`-invariant rational functions. -/
noncomputable def uInvariantField (K : Type*) [Field K] (m n : ℕ) :
    IntermediateField K (MatRat K m n) where
  carrier := {f : MatRat K m n | ∀ u ∈ UnitriangularGroup K n, ratRhoAlgEquiv K m n u f = f}
  mul_mem' {a b} ha hb u hu := by rw [map_mul, ha u hu, hb u hu]
  one_mem' u _ := map_one _
  add_mem' {a b} ha hb u hu := by rw [map_add, ha u hu, hb u hu]
  zero_mem' u _ := map_zero _
  algebraMap_mem' c u _ := AlgEquiv.commutes _ c
  inv_mem' {a} ha u hu := by rw [map_inv₀, ha u hu]

@[simp]
lemma mem_uInvariantField (K : Type*) [Field K] (m n : ℕ) (f : MatRat K m n) :
    f ∈ uInvariantField K m n ↔
      ∀ u ∈ UnitriangularGroup K n, ratRhoAlgEquiv K m n u f = f := by
  unfold uInvariantField
  rfl

lemma toMatRat_mem_uInvariantField (K : Type*) [Field K] (m n : ℕ) {f : MatPoly K m n}
    (hf : f ∈ uInvariantSubalgebra K m n) :
    toMatRat K m n f ∈ uInvariantField K m n := by
  rw [mem_uInvariantField]
  rw [mem_uInvariantSubalgebra] at hf
  intro u hu
  rw [ratRhoAlgEquiv_toMatRat, hf u hu]

/-- Row index map `[i, n]` for the minor `M_{ij}` (in 0-based `Fin n` indexing). -/
def mRow {n : ℕ} (i : Fin n) : Fin (n - i.val) → Fin n :=
  fun a ↦ ⟨i.val + a.val, by omega⟩

/-- Column index map `[1, i'-1] ⊔ {j}` for the minor `M_{ij}` (in 0-based `Fin n` indexing). -/
def mCol {n : ℕ} (i j : Fin n) : Fin (n - i.val) → Fin n :=
  fun b ↦ if b.val < n - 1 - i.val then ⟨b.val, by omega⟩ else j

/-- Row index map `{j} ⊔ [k+1, n]` for the minor `N_{jk}` (in 0-based `Fin n` indexing). -/
def nRow {n : ℕ} (j k : Fin n) : Fin (n - k.val) → Fin n :=
  fun a ↦ if a.val = 0 then j else ⟨k.val + a.val, by omega⟩

/-- Column index map `[1, k']` for the minor `N_{jk}` and corner minor `D_k`. -/
def nCol {n : ℕ} (k : Fin n) : Fin (n - k.val) → Fin n :=
  fun b ↦ ⟨b.val, by omega⟩

@[simp]
lemma mRow_apply {n : ℕ} (i : Fin n) (a : Fin (n - i.val)) :
    mRow i a = ⟨i.val + a.val, by omega⟩ := by
  unfold mRow
  rfl

@[simp]
lemma mCol_apply {n : ℕ} (i j : Fin n) (b : Fin (n - i.val)) :
    mCol i j b = if b.val < n - 1 - i.val then ⟨b.val, by omega⟩ else j := by
  unfold mCol
  rfl

@[simp]
lemma nRow_apply {n : ℕ} (j k : Fin n) (a : Fin (n - k.val)) :
    nRow j k a = if a.val = 0 then j else ⟨k.val + a.val, by omega⟩ := by
  unfold nRow
  rfl

@[simp]
lemma nCol_apply {n : ℕ} (k : Fin n) (b : Fin (n - k.val)) :
    nCol k b = ⟨b.val, by omega⟩ := by
  unfold nCol
  rfl

/-- The minor `M_{ij}(A)` of order `i' = n - i` on rows `[i, n]` and columns
`[1, i'-1] ⊔ {j}` (for `Fin.rev i ≤ j`). -/
def minorM {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) : R :=
  (A.submatrix (mRow i) (mCol i j)).det

lemma minorM_def {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    minorM A i j = (A.submatrix (mRow i) (mCol i j)).det := by
  unfold minorM
  rfl

/-- The minor `N_{jk}(B)` of order `k' = n - k` on rows `{j} ⊔ [k+1, n]` and columns
`[1, k']` (for `j ≤ k`). -/
def minorN {R : Type*} [CommRing R] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) (j k : Fin n) : R :=
  (B.submatrix (nRow j k) (nCol k)).det

lemma minorN_def {R : Type*} [CommRing R] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) (j k : Fin n) :
    minorN B j k = (B.submatrix (nRow j k) (nCol k)).det := by
  unfold minorN
  rfl

/-- The lower-left corner minor `D_k(A)` of order `k' = n - k`. -/
def cornerMinor {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (k : Fin n) : R :=
  (A.submatrix (mRow k) (nCol k)).det

lemma cornerMinor_def {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (k : Fin n) :
    cornerMinor A k = (A.submatrix (mRow k) (nCol k)).det := by
  unfold cornerMinor
  rfl

/-- The bilinear `U`-invariant polynomial `P_{ik}(A, B) = ∑_{i' ≤ j ≤ k} M_{ij}(A) N_{jk}(B)`. -/
def invPolyP {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) (i k : Fin n) : R :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ Fin.rev i ≤ j ∧ j ≤ k),
    minorM A i j * minorN B j k

lemma invPolyP_def {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) (i k : Fin n) :
    invPolyP A B i k =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ Fin.rev i ≤ j ∧ j ≤ k),
        minorM A i j * minorN B j k := by
  unfold invPolyP
  rfl

/-- The single-matrix `U`-invariant polynomial `P_{ik}(A) = P_{ik}(A, A)`. -/
def invPolyP₁ {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (i k : Fin n) : R :=
  invPolyP A A i k

lemma invPolyP₁_def {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (i k : Fin n) :
    invPolyP₁ A i k = invPolyP A A i k := by
  unfold invPolyP₁
  rfl

lemma minorM_rev_self {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (k : Fin n) :
    minorM A k (Fin.rev k) = cornerMinor A k := by
  unfold minorM cornerMinor
  apply congrArg Matrix.det
  ext a b
  simp only [Matrix.submatrix_apply, mCol_apply, nCol_apply]
  split_ifs with h
  · rfl
  · have hb : b.val = n - 1 - k.val := by omega
    congr 1
    apply Fin.ext
    simp only [Fin.val_rev]
    omega

lemma minorN_self {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (k : Fin n) :
    minorN A k k = cornerMinor A k := by
  unfold minorN cornerMinor
  apply congrArg Matrix.det
  ext a b
  simp only [Matrix.submatrix_apply, nRow_apply, mRow_apply]
  split_ifs with h
  · congr 1
    apply Fin.ext
    simp [h]
  · rfl

@[simp]
lemma ringHom_map_minorM {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    f (minorM A i j) = minorM (A.map f) i j := by
  unfold minorM
  rw [RingHom.map_det]
  rfl

@[simp]
lemma ringHom_map_minorN {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) (j k : Fin n) :
    f (minorN B j k) = minorN (B.map f) j k := by
  unfold minorN
  rw [RingHom.map_det]
  rfl

@[simp]
lemma ringHom_map_cornerMinor {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (k : Fin n) :
    f (cornerMinor A k) = cornerMinor (A.map f) k := by
  unfold cornerMinor
  rw [RingHom.map_det]
  rfl

@[simp]
lemma ringHom_map_invPolyP {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) (i k : Fin n) :
    f (invPolyP A B i k) = invPolyP (A.map f) (B.map f) i k := by
  unfold invPolyP
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, ringHom_map_minorM, ringHom_map_minorN]

/-- Matrix entries on or below the anti-diagonal (`Fin.rev i ≤ j`). -/
abbrev AntiLowerIdx (n : ℕ) : Type :=
  {p : Fin n × Fin n // Fin.rev p.1 ≤ p.2}

/-- Matrix entries strictly below the anti-diagonal (`Fin.rev i < k`). -/
abbrev AntiStrictLowerIdx (n : ℕ) : Type :=
  {p : Fin n × Fin n // Fin.rev p.1 < p.2}

/-- Matrix entries strictly above the diagonal (`j < k`). -/
abbrev StrictUpperIdx (n : ℕ) : Type :=
  {p : Fin n × Fin n // p.1 < p.2}

/-- Coordinate indices on the section `S_H` of matrix `m`-tuples. -/
abbrev TupleSectionIdx (m n : ℕ) : Type :=
  {p : Fin m × Fin n × Fin n // p.1.val = 0 → Fin.rev p.2.1 ≤ p.2.2}

/-- Polynomial algebra `K[S_H]` on the section `S_H`. -/
abbrev TupleSectionPoly (K : Type*) [Field K] (m n : ℕ) : Type _ :=
  MvPolynomial (TupleSectionIdx m n) K

/-- Rational function field `K(S_H)` on the section `S_H`. -/
abbrev TupleSectionRat (K : Type*) [Field K] (m n : ℕ) : Type _ :=
  FractionRing (TupleSectionPoly K m n)

/-- Canonical embedding `K[S_H] → K(S_H)`. -/
noncomputable def toTupleSectionRat (K : Type*) [Field K] (m n : ℕ) :
    TupleSectionPoly K m n →ₐ[K] TupleSectionRat K m n :=
  IsScalarTower.toAlgHom K (TupleSectionPoly K m n) (TupleSectionRat K m n)

lemma toTupleSectionRat_def (K : Type*) [Field K] (m n : ℕ) :
    toTupleSectionRat K m n =
      IsScalarTower.toAlgHom K (TupleSectionPoly K m n) (TupleSectionRat K m n) := by
  unfold toTupleSectionRat
  rfl

/-- Restriction homomorphism `π : K[Mat(n)^⊕m] → K[S_H]`. -/
noncomputable def piSectionAlgHom (K : Type*) [Field K] (m n : ℕ) :
    MatPoly K m n →ₐ[K] TupleSectionPoly K m n :=
  MvPolynomial.aeval fun p : Fin m × Fin n × Fin n ↦
    if h : (p.1.val = 0 → Fin.rev p.2.1 ≤ p.2.2) then MvPolynomial.X ⟨p, h⟩ else 0

@[simp]
lemma piSectionAlgHom_X (K : Type*) [Field K] (m n : ℕ) (l : Fin m) (i j : Fin n) :
    piSectionAlgHom K m n (MvPolynomial.X (l, i, j)) =
      if h : (l.val = 0 → Fin.rev i ≤ j) then MvPolynomial.X ⟨(l, i, j), h⟩ else 0 := by
  unfold piSectionAlgHom
  exact MvPolynomial.aeval_X _ (l, i, j)

/-- Generic `l`-th matrix on the section `S_H`. -/
noncomputable def sectionTupleMatrix (K : Type*) [Field K] (m n : ℕ) (l : Fin m) :
    Matrix (Fin n) (Fin n) (TupleSectionPoly K m n) :=
  (genericMatrix K m n l).map (piSectionAlgHom K m n)

@[simp]
lemma sectionTupleMatrix_apply (K : Type*) [Field K] (m n : ℕ) (l : Fin m) (i j : Fin n) :
    sectionTupleMatrix K m n l i j =
      if h : (l.val = 0 → Fin.rev i ≤ j) then MvPolynomial.X ⟨(l, i, j), h⟩ else 0 := by
  unfold sectionTupleMatrix
  simp

/-- Index type for the single-matrix generating family in Theorem 2.3. -/
abbrev SingleGenIdx (n : ℕ) : Type :=
  AntiStrictLowerIdx n ⊕ Fin n

/-- Generating family `{P_{ik}(X) : i' < k} ⊔ {D_k(X) : 1 ≤ k ≤ n}` of `K(Mat(n))^U`. -/
noncomputable def singleGenerators (K : Type*) [Field K] (n : ℕ) :
    SingleGenIdx n → MatRat K 1 n
  | Sum.inl ⟨(i, k), _⟩ =>
    toMatRat K 1 n (invPolyP₁ (genericMatrix K 1 n 0) i k)
  | Sum.inr k =>
    toMatRat K 1 n (cornerMinor (genericMatrix K 1 n 0) k)

@[simp]
lemma singleGenerators_inl (K : Type*) [Field K] (n : ℕ) (p : AntiStrictLowerIdx n) :
    singleGenerators K n (Sum.inl p) =
      toMatRat K 1 n (invPolyP₁ (genericMatrix K 1 n 0) p.1.1 p.1.2) := by
  unfold singleGenerators
  rfl

@[simp]
lemma singleGenerators_inr (K : Type*) [Field K] (n : ℕ) (k : Fin n) :
    singleGenerators K n (Sum.inr k) =
      toMatRat K 1 n (cornerMinor (genericMatrix K 1 n 0) k) := by
  unfold singleGenerators
  rfl

/-- Index type for the matrix-tuple generating family `B` in Theorem 3.1. -/
abbrev TupleGenIdx (m n : ℕ) : Type :=
  ({l : Fin m // 0 < l.val} × AntiStrictLowerIdx n) ⊕
    (Fin m × AntiStrictLowerIdx n) ⊕ (Fin m × Fin n)

/-- Generating family `B` of `K(Mat(n)^⊕m)^U` in Theorem 3.1. -/
noncomputable def tupleGenerators (K : Type*) [Field K] (m n : ℕ) :
    TupleGenIdx m n → MatRat K m n
  | Sum.inl (⟨l, _⟩, ⟨(i, k), _⟩) =>
    toMatRat K m n (invPolyP (genericMatrix K m n ⟨0, by omega⟩) (genericMatrix K m n l) i k)
  | Sum.inr (Sum.inl (l, ⟨(i, k), _⟩)) =>
    toMatRat K m n (invPolyP₁ (genericMatrix K m n l) i k)
  | Sum.inr (Sum.inr (l, k)) =>
    toMatRat K m n (cornerMinor (genericMatrix K m n l) k)

@[simp]
lemma tupleGenerators_inl (K : Type*) [Field K] (m n : ℕ)
    (l : {l : Fin m // 0 < l.val}) (p : AntiStrictLowerIdx n) :
    tupleGenerators K m n (Sum.inl (l, p)) =
      toMatRat K m n
        (invPolyP (genericMatrix K m n ⟨0, by omega⟩) (genericMatrix K m n l.1) p.1.1 p.1.2) := by
  unfold tupleGenerators
  rfl

@[simp]
lemma tupleGenerators_inr_inl (K : Type*) [Field K] (m n : ℕ)
    (l : Fin m) (p : AntiStrictLowerIdx n) :
    tupleGenerators K m n (Sum.inr (Sum.inl (l, p))) =
      toMatRat K m n (invPolyP₁ (genericMatrix K m n l) p.1.1 p.1.2) := by
  unfold tupleGenerators
  rfl

@[simp]
lemma tupleGenerators_inr_inr (K : Type*) [Field K] (m n : ℕ) (l : Fin m) (k : Fin n) :
    tupleGenerators K m n (Sum.inr (Sum.inr (l, k))) =
      toMatRat K m n (cornerMinor (genericMatrix K m n l) k) := by
  unfold tupleGenerators
  rfl

end Papers.arxiv_2404_04944
