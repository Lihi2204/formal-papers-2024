module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Bhardwaj, Vishnu Narayanan,
   Abhishek Pathapati, "On generators of $k$-PSD closures of the positive semidefinite cone",
   arXiv:2405.01208, https://arxiv.org/abs/2405.01208. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Geometry.Convex.Cone.Face.Basic
public import TauCeti.LinearAlgebra.Matrix.Minor

import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Definitions and Basic Cone Structure for $k$-PSD Closures

This module defines the $k$-PSD closure cone $\mathcal{S}_+^{n,k}$ inside the symmetric matrix
Hilbert space `Matrix.SymmFrobenius (Fin n)`, the extreme-ray predicate `SpansExtremeRay` via
one-dimensional pointed-cone faces (`PointedCone.IsFaceOf`), the Blekherman generator family
`blekhermanMatrix n k` ($G(n,k) = \frac{k}{k-1} I_n - \frac{1}{k-1} \mathbf{1}\mathbf{1}^\top$),
non-singular locally singular (`IsNLSMatrix`) matrices, and the support graph `supportGraph`.

## Main declarations

* `Papers.arxiv_2405_01208.kPsdClosure`: the $k$-PSD closure proper cone $\mathcal{S}_+^{n,k}$.
* `Papers.arxiv_2405_01208.SpansExtremeRay`: extreme-ray predicate for a pointed convex cone.
* `Papers.arxiv_2405_01208.blekhermanMatrix`: the symmetric matrix $G(n,k)$.
* `Papers.arxiv_2405_01208.IsNLSMatrix`: non-singular locally singular matrices in
  $\mathcal{S}_+^{n,k}$.
* `Papers.arxiv_2405_01208.supportGraph`: simple graph on `Fin n` recording nonzero off-diagonal
  entries.

## Source correspondence

* `main.tex` (`arXiv:2405.01208`):
  - Definition 1 (`$k$-PSD closure`, line 187) -> `kPsdClosure`
  - Theorem 1 (`\label{prop:extrays}`, line 199) -> `SpansExtremeRay`
  - Corollary 2 (`\label{cor:Gnkextrays}`, line 211) -> `blekhermanMatrix`
  - Definition 2 (`NLS Matrix`, line 216) -> `IsNLSMatrix`
  - Lemma 11 (`\label{lem:11}`, line 762) -> `supportGraph`

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2405_01208

open Matrix Finset

/-! ### 1. Principal submatrices and the $k$-PSD closure cone $\mathcal{S}_+^{n,k}$ -/

/-- The principal submatrix of a square matrix `M : Matrix ι ι R` indexed by `s : Finset ι`. -/
abbrev principalSubmatrix {ι R : Type*} (M : Matrix ι ι R) (s : Finset ι) : Matrix s s R :=
  M.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)

/-- Entry-level unfolding of `principalSubmatrix`. -/
lemma principalSubmatrix_apply {ι R : Type*} (M : Matrix ι ι R) (s : Finset ι) (a b : s) :
    principalSubmatrix M s a b = M a.1 b.1 :=
  rfl

/-- The $k$-PSD closure $\mathcal{S}_+^{n,k}$ of the positive semidefinite cone in
`Matrix.SymmFrobenius (Fin n)`: the proper cone of `n × n` real symmetric matrices all of whose
`k × k` principal submatrices are positive semidefinite. -/
noncomputable def kPsdClosure (n k : ℕ) : ProperCone ℝ (Matrix.SymmFrobenius (Fin n)) where
  carrier := {X | ∀ s : Finset (Fin n), s.card = k → (principalSubmatrix X.toMatrix s).PosSemidef}
  add_mem' {X Y} hX hY s hs := by
    simp only [Set.mem_ofPred_eq, map_add] at hX hY ⊢
    exact (hX s hs).add (hY s hs)
  zero_mem' s _ := by
    simp only [map_zero]
    exact Matrix.PosSemidef.zero
  smul_mem' c {X} hX s hs := by
    simp only [Set.mem_ofPred_eq] at hX ⊢
    change (principalSubmatrix ((c : ℝ) • X).toMatrix s).PosSemidef
    rw [map_smul]
    exact (hX s hs).smul c.2
  isClosed' := by
    have heq :
        {X : Matrix.SymmFrobenius (Fin n) |
          ∀ s : Finset (Fin n), s.card = k → (principalSubmatrix X.toMatrix s).PosSemidef} =
        ⋂ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s ↦ s.card = k),
          {X : Matrix.SymmFrobenius (Fin n) | (principalSubmatrix X.toMatrix s).PosSemidef} := by
      ext X
      simp
    rw [heq]
    refine isClosed_biInter fun s _ ↦ ?_
    have hcont : Continuous (fun X : Matrix.SymmFrobenius (Fin n) ↦
        principalSubmatrix X.toMatrix s) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      exact (continuous_apply j.1).comp ((continuous_apply i.1).comp
        Matrix.SymmFrobenius.continuous_toMatrix)
    exact isClosed_setOfPred_posSemidef.preimage hcont

/-- Definitional carrier equality for `kPsdClosure n k`. -/
lemma kPsdClosure_def (n k : ℕ) :
    (kPsdClosure n k : Set (Matrix.SymmFrobenius (Fin n))) =
      {X | ∀ s : Finset (Fin n), s.card = k → (principalSubmatrix X.toMatrix s).PosSemidef} :=
  rfl

/-- Membership in `kPsdClosure n k` holds iff every `k`-element principal submatrix of `X.toMatrix`
is positive semidefinite. -/
@[simp, grind =]
lemma mem_kPsdClosure_iff {n k : ℕ} {X : Matrix.SymmFrobenius (Fin n)} :
    X ∈ kPsdClosure n k ↔
      ∀ s : Finset (Fin n), s.card = k → (principalSubmatrix X.toMatrix s).PosSemidef :=
  .rfl

/-- Every positive semidefinite matrix in `ProperCone.psdCone (Fin n)` lies in `kPsdClosure n k`. -/
theorem psdCone_le_kPsdClosure (n k : ℕ) :
    ProperCone.psdCone (Fin n) ≤ kPsdClosure n k := by
  intro X hX s _
  exact (ProperCone.mem_psdCone_iff.mp hX).submatrix _

/-- If `X ∈ kPsdClosure n k` and `j ≤ k ≤ n`, then `X ∈ kPsdClosure n j` (every `j × j` principal
submatrix is positive semidefinite). -/
theorem mem_kPsdClosure_of_le {n j k : ℕ} (hjk : j ≤ k) (hkn : k ≤ n)
    {X : Matrix.SymmFrobenius (Fin n)} (hX : X ∈ kPsdClosure n k) : X ∈ kPsdClosure n j := by
  intro s hs
  obtain ⟨t, hst, htk⟩ := Finset.exists_superset_card_eq (s := s) (n := k)
    (by omega) (by rw [Fintype.card_fin]; exact hkn)
  let emb : s → t := fun i ↦ ⟨i.1, hst i.2⟩
  have hsub : principalSubmatrix X.toMatrix s =
      (principalSubmatrix X.toMatrix t).submatrix emb emb := by
    ext a b
    rfl
  rw [hsub]
  exact ((mem_kPsdClosure_iff.mp hX) t htk).submatrix emb

/-- Diagonal entries of any matrix in `kPsdClosure n k` are nonnegative whenever `1 ≤ k ≤ n`. -/
theorem diag_nonneg_of_mem_kPsdClosure {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {X : Matrix.SymmFrobenius (Fin n)} (hX : X ∈ kPsdClosure n k) (i : Fin n) :
    0 ≤ X.toMatrix i i := by
  have h1 := mem_kPsdClosure_of_le hk1 hkn hX {i} (Finset.card_singleton i)
  simpa using h1.diag_nonneg (i := ⟨i, Finset.mem_singleton_self i⟩)

/-- Every `2 × 2` principal minor `X i i * X j j - (X i j) ^ 2` of `X ∈ kPsdClosure n k` is
nonnegative whenever `2 ≤ k ≤ n`. -/
theorem two_by_two_minor_nonneg_of_mem_kPsdClosure {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {X : Matrix.SymmFrobenius (Fin n)} (hX : X ∈ kPsdClosure n k) {i j : Fin n} (hij : i ≠ j) :
    0 ≤ X.toMatrix i i * X.toMatrix j j - (X.toMatrix i j) ^ 2 := by
  have h2 := mem_kPsdClosure_of_le hk2 hkn hX {i, j} (Finset.card_pair hij)
  have hdet := h2.det_nonneg
  let vi : ({i, j} : Finset (Fin n)) := ⟨i, Finset.mem_insert_self i {j}⟩
  let vj : ({i, j} : Finset (Fin n)) := ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
  let e : Fin 2 ≃ ({i, j} : Finset (Fin n)) :=
    { toFun := ![vi, vj]
      invFun := fun x ↦ if x.1 = i then 0 else 1
      left_inv := fun a ↦ by fin_cases a <;> simp [vi, vj, hij.symm]
      right_inv := fun x ↦ by
        rcases Finset.mem_insert.mp x.2 with hxi | hxj
        · have hx : x = vi := Subtype.ext hxi
          simp [hx, vi]
        · rw [Finset.mem_singleton] at hxj
          have hx : x = vj := Subtype.ext hxj
          simp [hx, vj, hij.symm] }
  rw [← Matrix.det_submatrix_equiv_self e] at hdet
  rw [Matrix.det_fin_two] at hdet
  have hsymm : X.toMatrix j i = X.toMatrix i j := X.toMatrix_apply_comm j i
  simpa [e, vi, vj, hsymm, sq] using hdet

/-- If `X ∈ kPsdClosure n k` and a diagonal entry `X.toMatrix i i = 0` (`2 ≤ k ≤ n`), then the
entire `i`-th row and column of `X.toMatrix` vanish. -/
theorem apply_eq_zero_of_diag_eq_zero_of_mem_kPsdClosure {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {X : Matrix.SymmFrobenius (Fin n)} (hX : X ∈ kPsdClosure n k) {i : Fin n}
    (hii : X.toMatrix i i = 0) (j : Fin n) :
    X.toMatrix i j = 0 := by
  rcases eq_or_ne i j with rfl | hij
  · exact hii
  · have hmin := two_by_two_minor_nonneg_of_mem_kPsdClosure hk2 hkn hX hij
    rw [hii, zero_mul, zero_sub, Left.nonneg_neg_iff] at hmin
    exact sq_eq_zero_iff.mp (le_antisymm hmin (sq_nonneg _))

/-- Passing to any principal submatrix along an injective map `f : Fin m → Fin n` maps
`kPsdClosure n k` into `kPsdClosure m k`. -/
theorem submatrix_mem_kPsdClosure {n m k : ℕ} {X : Matrix.SymmFrobenius (Fin n)}
    (hX : X ∈ kPsdClosure n k) {f : Fin m → Fin n} (hf : Function.Injective f) :
    Matrix.SymmFrobenius.ofIsSymm (X.toMatrix.submatrix f f) (X.isSymm_toMatrix.submatrix f) ∈
      kPsdClosure m k := by
  intro s hs
  rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm]
  let t : Finset (Fin n) := s.image f
  have ht : t.card = k := by rw [Finset.card_image_of_injective s hf, hs]
  let emb : s → t := fun a ↦ ⟨f a.1, Finset.mem_image_of_mem f a.2⟩
  have hsub : principalSubmatrix (X.toMatrix.submatrix f f) s =
      (principalSubmatrix X.toMatrix t).submatrix emb emb := by
    ext a b
    rfl
  rw [hsub]
  exact ((mem_kPsdClosure_iff.mp hX) t ht).submatrix emb

/-! ### 2. Extreme rays of pointed convex cones -/

/-- A nonzero element `x` of a real vector space `E` *spans an extreme ray* of a pointed convex
cone `C : PointedCone ℝ E` if the ray `PointedCone.hull ℝ {x}` is a face of `C`. -/
def SpansExtremeRay {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : PointedCone ℝ E) (x : E) : Prop :=
  x ≠ 0 ∧ (PointedCone.hull ℝ ({x} : Set E)).IsFaceOf C

/-- Definitional unfolding of `SpansExtremeRay`. -/
lemma spansExtremeRay_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : PointedCone ℝ E) (x : E) :
    SpansExtremeRay C x ↔ x ≠ 0 ∧ (PointedCone.hull ℝ ({x} : Set E)).IsFaceOf C :=
  .rfl

/-- Elementary decomposition characterization of `SpansExtremeRay C x`: `x ∈ C`, `x ≠ 0`, and
whenever `u + v = x` with `u, v ∈ C`, both `u` and `v` are nonnegative scalar multiples of `x`. -/
theorem spansExtremeRay_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : PointedCone ℝ E} {x : E} :
    SpansExtremeRay C x ↔
      x ∈ C ∧ x ≠ 0 ∧
        ∀ u ∈ C, ∀ v ∈ C, u + v = x →
          (∃ r : ℝ, 0 ≤ r ∧ r • x = u) ∧ (∃ s : ℝ, 0 ≤ s ∧ s • x = v) := by
  refine ⟨fun ⟨hx0, hface⟩ ↦ ?_, fun ⟨hxC, hx0, hdecomp⟩ ↦ ⟨hx0, ?_⟩⟩
  · have hxC : x ∈ C := hface.le (Submodule.subset_span (Set.mem_singleton x))
    refine ⟨hxC, hx0, fun u hu v hv huv ↦ ?_⟩
    have hx_mem : x ∈ PointedCone.hull ℝ ({x} : Set E) :=
      Submodule.subset_span (Set.mem_singleton x)
    have hu_mem : u ∈ PointedCone.hull ℝ ({x} : Set E) :=
      hface.mem_of_add_mem_left hu hv (huv.symm ▸ hx_mem)
    have hv_mem : v ∈ PointedCone.hull ℝ ({x} : Set E) :=
      hface.mem_of_add_mem_right hu hv (huv.symm ▸ hx_mem)
    exact ⟨PointedCone.mem_hull_singleton.mp hu_mem, PointedCone.mem_hull_singleton.mp hv_mem⟩
  · refine ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxC), fun {u v a} hu hv ha huv ↦ ?_⟩
    obtain ⟨b, hb, hbx⟩ := PointedCone.mem_hull_singleton.mp huv
    rcases eq_or_ne b 0 with rfl | hb0
    · rw [zero_smul] at hbx
      have hu' : (a • u) ∈ C := C.smul_mem ha.le hu
      have hv' : v + x ∈ C := C.add_mem hv hxC
      have hsum' : a • u + (v + x) = x := by
        rw [← add_assoc, ← hbx, zero_add]
      obtain ⟨⟨r, hr, hr_eq⟩, _⟩ := hdecomp (a • u) hu' (v + x) hv' hsum'
      rw [PointedCone.mem_hull_singleton]
      refine ⟨a⁻¹ * r, mul_nonneg (inv_nonneg.mpr ha.le) hr, ?_⟩
      rw [mul_smul, hr_eq, inv_smul_smul₀ ha.ne']
    · have hu' : (b⁻¹ * a) • u ∈ C := C.smul_mem (mul_nonneg (inv_nonneg.mpr hb) ha.le) hu
      have hv' : b⁻¹ • v ∈ C := C.smul_mem (inv_nonneg.mpr hb) hv
      have hsum' : (b⁻¹ * a) • u + b⁻¹ • v = x := by
        rw [mul_smul, ← smul_add, ← hbx, inv_smul_smul₀ hb0]
      obtain ⟨⟨r, hr, hr_eq⟩, _⟩ := hdecomp ((b⁻¹ * a) • u) hu' (b⁻¹ • v) hv' hsum'
      rw [PointedCone.mem_hull_singleton]
      refine ⟨b * a⁻¹ * r, mul_nonneg (mul_nonneg hb (inv_nonneg.mpr ha.le)) hr, ?_⟩
      rw [mul_smul, mul_smul, hr_eq, mul_comm b⁻¹ a, mul_smul,
        inv_smul_smul₀ ha.ne', smul_inv_smul₀ hb0]

/-- Symmetry-reduced decomposition characterization of `SpansExtremeRay C x`: it suffices to show
that whenever `u + v = x` with `u, v ∈ C`, `u` is a nonnegative scalar multiple of `x`. -/
theorem spansExtremeRay_iff_left {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : PointedCone ℝ E} {x : E} :
    SpansExtremeRay C x ↔
      x ∈ C ∧ x ≠ 0 ∧ ∀ u ∈ C, ∀ v ∈ C, u + v = x → ∃ r : ℝ, 0 ≤ r ∧ r • x = u := by
  rw [spansExtremeRay_iff]
  refine ⟨fun ⟨hxC, hx0, h⟩ ↦ ⟨hxC, hx0, fun u hu v hv huv ↦ (h u hu v hv huv).1⟩,
    fun ⟨hxC, hx0, h⟩ ↦ ⟨hxC, hx0, fun u hu v hv huv ↦
      ⟨h u hu v hv huv, h v hv u hu (add_comm v u ▸ huv)⟩⟩⟩

/-- Extreme-ray membership is preserved under linear equivalences of cones. -/
theorem SpansExtremeRay.map_equiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {C : PointedCone ℝ E} {x : E}
    (hx : SpansExtremeRay C x) (e : E ≃ₗ[ℝ] F) :
    SpansExtremeRay (C.map (e : E →ₗ[ℝ] F)) (e x) := by
  refine ⟨(map_ne_zero_iff e e.injective).mpr hx.1, ?_⟩
  have hhull : PointedCone.hull ℝ ({e x} : Set F) =
      (PointedCone.hull ℝ ({x} : Set E)).map (e : E →ₗ[ℝ] F) := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact ⟨x, Submodule.subset_span (Set.mem_singleton x), rfl⟩
    · rintro y hy
      rcases PointedCone.mem_map.mp hy with ⟨z, hz, rfl⟩
      obtain ⟨r, hr, rfl⟩ := PointedCone.mem_hull_singleton.mp hz
      rw [map_smul]
      exact PointedCone.mem_hull_singleton.mpr ⟨r, hr, rfl⟩
  rw [hhull]
  exact hx.2.map_equiv e

/-! ### 3. The Blekherman generator matrix $G(n,k)$ and NLS matrices -/

/-- Raw `n × n` real matrix underlying
$G(n,k) = \frac{k}{k-1} I_n - \frac{1}{k-1} \mathbf{1}\mathbf{1}^\top$. -/
noncomputable def blekhermanRawMatrix (n k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ((k : ℝ) / ((k : ℝ) - 1)) • (1 : Matrix (Fin n) (Fin n) ℝ) -
    (1 / ((k : ℝ) - 1)) • Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ))

/-- Entry-level unfolding of `blekhermanRawMatrix`. -/
@[simp]
lemma blekhermanRawMatrix_apply (n k : ℕ) (i j : Fin n) :
    blekhermanRawMatrix n k i j =
      ((k : ℝ) / ((k : ℝ) - 1)) * (if i = j then 1 else 0) - (1 / ((k : ℝ) - 1)) := by
  simp [blekhermanRawMatrix, Matrix.one_apply]

/-- Symmetry of `blekhermanRawMatrix n k`. -/
theorem isSymm_blekhermanRawMatrix (n k : ℕ) : (blekhermanRawMatrix n k).IsSymm := by
  ext i j
  simp [blekhermanRawMatrix, Matrix.one_apply, eq_comm]

/-- The symmetric matrix $G(n,k) = \frac{k}{k-1} I_n - \frac{1}{k-1} \mathbf{1}_n \mathbf{1}_n^\top$
in `Matrix.SymmFrobenius (Fin n)`. -/
noncomputable def blekhermanMatrix (n k : ℕ) : Matrix.SymmFrobenius (Fin n) :=
  Matrix.SymmFrobenius.ofIsSymm (blekhermanRawMatrix n k) (isSymm_blekhermanRawMatrix n k)

/-- Definitional unfolding of `(blekhermanMatrix n k).toMatrix`. -/
lemma blekhermanMatrix_toMatrix (n k : ℕ) :
    (blekhermanMatrix n k).toMatrix = blekhermanRawMatrix n k :=
  rfl

/-- Diagonal entry of `blekhermanMatrix n k` equals `1` whenever `k ≠ 1`. -/
@[simp]
theorem blekhermanMatrix_toMatrix_apply_diag {n k : ℕ} (hk : k ≠ 1) (i : Fin n) :
    (blekhermanMatrix n k).toMatrix i i = 1 := by
  have hk1 : (k : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr hk)
  simp only [blekhermanMatrix_toMatrix, blekhermanRawMatrix, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, Matrix.of_apply, smul_eq_mul, mul_one]
  field_simp [hk1]

/-- Off-diagonal entry (`i ≠ j`) of `blekhermanMatrix n k` equals `-1 / (k - 1)`. -/
@[simp]
theorem blekhermanMatrix_toMatrix_apply_offDiag {n k : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (blekhermanMatrix n k).toMatrix i j = -1 / ((k : ℝ) - 1) := by
  simp only [blekhermanMatrix_toMatrix, blekhermanRawMatrix, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply_ne hij, Matrix.of_apply, smul_eq_mul, mul_zero, zero_sub, mul_one]
  ring

/-- Any principal submatrix of `blekhermanMatrix n k` along an injective map `f : Fin m → Fin n`
equals `blekhermanMatrix m k`. -/
theorem blekhermanMatrix_submatrix {n m k : ℕ} {f : Fin m → Fin n} (hf : Function.Injective f) :
    (blekhermanMatrix n k).toMatrix.submatrix f f = (blekhermanMatrix m k).toMatrix := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [blekhermanMatrix_toMatrix, blekhermanRawMatrix]
  · have hfij : f i ≠ f j := hf.ne hij
    simp [blekhermanMatrix_toMatrix_apply_offDiag hij,
      blekhermanMatrix_toMatrix_apply_offDiag hfij]

/-- Non-singular locally singular (`NLS`) matrix predicate (Definition 2): for `5 ≤ n` and
`3 ≤ k ≤ n - 2`, `M ∈ kPsdClosure n k` has all `k × k` principal minors equal to zero and
nonzero determinant. -/
def IsNLSMatrix {n : ℕ} (k : ℕ) (M : Matrix.SymmFrobenius (Fin n)) : Prop :=
  5 ≤ n ∧ 3 ≤ k ∧ k + 2 ≤ n ∧ M ∈ kPsdClosure n k ∧
    (∀ s : Finset (Fin n), s.card = k → M.toMatrix.principalMinor s = 0) ∧
    M.toMatrix.det ≠ 0

/-- Definitional unfolding of `IsNLSMatrix`. -/
lemma isNLSMatrix_def {n : ℕ} (k : ℕ) (M : Matrix.SymmFrobenius (Fin n)) :
    IsNLSMatrix k M ↔
      5 ≤ n ∧ 3 ≤ k ∧ k + 2 ≤ n ∧ M ∈ kPsdClosure n k ∧
        (∀ s : Finset (Fin n), s.card = k → M.toMatrix.principalMinor s = 0) ∧
        M.toMatrix.det ≠ 0 :=
  .rfl

/-! ### 4. Support graph $G_M$ of a symmetric matrix -/

/-- Adjacency relation for `supportGraph M`: distinct vertices `i ≠ j` with `M.toMatrix i j ≠ 0`. -/
def supportGraphAdj {n : ℕ} (M : Matrix.SymmFrobenius (Fin n)) (i j : Fin n) : Prop :=
  i ≠ j ∧ M.toMatrix i j ≠ 0

/-- The simple support graph $G_M$ on `Fin n` associated to `M : Matrix.SymmFrobenius (Fin n)`,
having an edge between distinct vertices `i ≠ j` iff `M.toMatrix i j ≠ 0`. -/
def supportGraph {n : ℕ} (M : Matrix.SymmFrobenius (Fin n)) : SimpleGraph (Fin n) where
  Adj := supportGraphAdj M
  symm := ⟨fun i j h ↦ ⟨h.1.symm, by
    have hcomm : M.toMatrix j i = M.toMatrix i j := M.toMatrix_apply_comm j i
    rw [hcomm]
    exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization in `supportGraph M`. -/
@[simp, grind =]
lemma supportGraph_adj {n : ℕ} (M : Matrix.SymmFrobenius (Fin n)) (i j : Fin n) :
    (supportGraph M).Adj i j ↔ i ≠ j ∧ M.toMatrix i j ≠ 0 :=
  .rfl

/-! ### 5. Algebraic API for `principalSubmatrix` and diagonal congruence -/

/-- Cardinality of the complement `{i}ᶜ : Finset (Fin n)` equals `n - 1`. -/
@[simp]
lemma card_compl_singleton {n : ℕ} (i : Fin n) : ({i}ᶜ : Finset (Fin n)).card = n - 1 := by
  rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]

/-- `principalSubmatrix` distributes over addition. -/
@[simp]
lemma principalSubmatrix_add {ι R : Type*} [Add R] (A B : Matrix ι ι R) (s : Finset ι) :
    principalSubmatrix (A + B) s = principalSubmatrix A s + principalSubmatrix B s :=
  rfl

/-- `principalSubmatrix` distributes over subtraction. -/
@[simp]
lemma principalSubmatrix_sub {ι R : Type*} [Sub R] (A B : Matrix ι ι R) (s : Finset ι) :
    principalSubmatrix (A - B) s = principalSubmatrix A s - principalSubmatrix B s :=
  rfl

/-- `principalSubmatrix` commutes with scalar multiplication. -/
@[simp]
lemma principalSubmatrix_smul {ι R S : Type*} [SMul R S] (c : R) (A : Matrix ι ι S)
    (s : Finset ι) :
    principalSubmatrix (c • A) s = c • principalSubmatrix A s :=
  rfl

/-- `principalSubmatrix` preserves symmetry. -/
lemma principalSubmatrix_isSymm {ι R : Type*} {A : Matrix ι ι R} (hA : A.IsSymm) (s : Finset ι) :
    (principalSubmatrix A s).IsSymm :=
  hA.submatrix Subtype.val

/-- Raw `n × n` matrix `diagonal d * X.toMatrix * diagonal d`. -/
def congrDiagRaw {n : ℕ} (d : Fin n → ℝ) (X : Matrix.SymmFrobenius (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal d * X.toMatrix * Matrix.diagonal d

/-- Entry `(i, j)` of `congrDiagRaw d X` is `d i * X.toMatrix i j * d j`. -/
lemma congrDiagRaw_apply {n : ℕ} (d : Fin n → ℝ) (X : Matrix.SymmFrobenius (Fin n))
    (i j : Fin n) :
    congrDiagRaw d X i j = d i * X.toMatrix i j * d j := by
  simp only [congrDiagRaw, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · intro k _ hkj; simp [hkj]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Diagonal congruence `X ↦ D X D` on `Matrix.SymmFrobenius (Fin n)` for `d : Fin n → ℝ`. -/
def congrDiag {n : ℕ} (d : Fin n → ℝ) (X : Matrix.SymmFrobenius (Fin n)) :
    Matrix.SymmFrobenius (Fin n) :=
  Matrix.SymmFrobenius.ofIsSymm (congrDiagRaw d X)
    (by
      ext i j
      simp only [Matrix.transpose_apply, congrDiagRaw_apply, X.toMatrix_apply_comm i j]
      ring)

/-- Entry `(i, j)` of `(congrDiag d X).toMatrix` is `d i * X.toMatrix i j * d j`. -/
@[simp, grind =]
lemma congrDiag_toMatrix_apply {n : ℕ} (d : Fin n → ℝ) (X : Matrix.SymmFrobenius (Fin n))
    (i j : Fin n) :
    (congrDiag d X).toMatrix i j = d i * X.toMatrix i j * d j :=
  congrDiagRaw_apply d X i j

/-- `congrDiag d` is additive. -/
lemma congrDiag_add {n : ℕ} (d : Fin n → ℝ) (X Y : Matrix.SymmFrobenius (Fin n)) :
    congrDiag d (X + Y) = congrDiag d X + congrDiag d Y := by
  ext i j
  simp only [congrDiag_toMatrix_apply, map_add, Matrix.add_apply]
  ring

/-- `congrDiag d` is `ℝ`-homogeneous. -/
lemma congrDiag_smul {n : ℕ} (d : Fin n → ℝ) (c : ℝ) (X : Matrix.SymmFrobenius (Fin n)) :
    congrDiag d (c • X) = c • congrDiag d X := by
  ext i j
  simp only [congrDiag_toMatrix_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
  ring

/-- `congrDiag` composes pointwise. -/
lemma congrDiag_congrDiag {n : ℕ} (d₁ d₂ : Fin n → ℝ) (X : Matrix.SymmFrobenius (Fin n)) :
    congrDiag d₁ (congrDiag d₂ X) = congrDiag (fun i ↦ d₁ i * d₂ i) X := by
  ext i j
  simp only [congrDiag_toMatrix_apply]
  ring

/-- `congrDiag (fun _ ↦ 1)` is the identity. -/
@[simp]
lemma congrDiag_one {n : ℕ} (X : Matrix.SymmFrobenius (Fin n)) :
    congrDiag (fun _ ↦ 1) X = X := by
  ext i j
  simp

/-- Invertible diagonal congruence preserves `kPsdClosure n k`. -/
theorem congrDiag_mem_kPsdClosure_iff {n k : ℕ} {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0)
    {X : Matrix.SymmFrobenius (Fin n)} :
    congrDiag d X ∈ kPsdClosure n k ↔ X ∈ kPsdClosure n k := by
  suffices hfwd : ∀ (e : Fin n → ℝ) (Y : Matrix.SymmFrobenius (Fin n)),
      Y ∈ kPsdClosure n k → congrDiag e Y ∈ kPsdClosure n k from
    ⟨fun h ↦ by
      have hinv := hfwd (fun i ↦ (d i)⁻¹) (congrDiag d X) h
      have h1 : (fun i ↦ (d i)⁻¹ * d i) = fun _ ↦ 1 := funext fun i ↦ inv_mul_cancel₀ (hd i)
      rwa [congrDiag_congrDiag, h1, congrDiag_one] at hinv,
     hfwd d X⟩
  intro e Y hY s hs
  have hsub : principalSubmatrix (congrDiag e Y).toMatrix s =
      (Matrix.diagonal (fun i : s ↦ e i.1))ᴴ * principalSubmatrix Y.toMatrix s *
        Matrix.diagonal (fun i : s ↦ e i.1) := by
    ext a b
    simp [principalSubmatrix, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [hsub]
  exact (hY s hs).conjTranspose_mul_mul_same _

/-- Determinant of `(congrDiag d X).toMatrix`. -/
theorem congrDiag_det {n : ℕ} (d : Fin n → ℝ) (X : Matrix.SymmFrobenius (Fin n)) :
    (congrDiag d X).toMatrix.det = (∏ i, d i ^ 2) * X.toMatrix.det := by
  have heq : (congrDiag d X).toMatrix = Matrix.diagonal d * X.toMatrix * Matrix.diagonal d := by
    ext i j
    simp [Matrix.mul_apply, Matrix.diagonal_apply]
  rw [heq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hsq : (∏ i, d i) * (∏ i, d i) = ∏ i, d i ^ 2 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (sq (d i)).symm
  calc (∏ i, d i) * X.toMatrix.det * (∏ i, d i)
    _ = ((∏ i, d i) * (∏ i, d i)) * X.toMatrix.det := by ring
    _ = (∏ i, d i ^ 2) * X.toMatrix.det := by rw [hsq]

end Papers.arxiv_2405_01208
