module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Calderini, Roberto Civino, Riccardo
   Invernizzi, "Optimal s-boxes against alternative operations and linear propagation",
   arXiv:2403.20059 (v1), https://arxiv.org/abs/2403.20059, DOI:
   https://doi.org/10.1016/j.disc.2025.114870. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_20059.AltOperation
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Defining Matrix, Canonical Block Form, and Error-Space Characterization

This module formalizes the coordinate representation of regular elementary abelian
$2$-subgroups on $\mathbb{F}_2^n$, the defining matrix $\Theta_\circ$, Theorem `thm:theta`, and
the coordinate items of Proposition `prop:info_prod` from Calderini, Civino, and Invernizzi
(*Optimal s-boxes against alternative operations and linear propagation*, `arXiv:2403.20059v1`,
Section 1.1 and Section 1.2):

1. **Coordinate vectors, row-vector `GL` action & canonical weak-key subspace**: `Vec`,
   `stdBasis`, `rowLinearEquiv`, `canonicalWeakKeySubspace`, `canonicalBlockMatrix`, and
   `canonicalBlockGL` (Equation `eq:form`).
2. **Defining matrix $\Theta_\circ$, converse construction & Theorem `thm:theta`**:
   `definingMatrix`, `HasCanonicalBlockForm`, `subgroupOfDefiningMatrix`, and `thm_theta`.
3. **Coordinate formula for `·`, error-subspace span & Erratum 1**: `tailVec`, `definingSpan`,
   `altMul_tailVec_eq`, `mem_errorSubspace_iff_tailVec_mem_definingSpan`,
   `errorSet_eq_errorSubspace_of_sub_le_three` ($n - d \le 3$), and the explicit counterexample
   `erratum1Theta` / `erratum1Vec` ($n = 10, d = 6$) showing
   $U_\circ \subsetneq \mathrm{span}(U_\circ)$ for $n - d = 4$.

All results in this file are proved under standard Lean axioms.
-/

public section

open scoped Affine Matrix

namespace Papers.arxiv_2403_20059

section Helpers

private lemma zmod2_add_self' {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h1 : (1 : ZMod 2) + 1 = 0 := by decide
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := (add_smul 1 1 x).symm
    _ = 0 := by rw [h1, zero_smul]

private lemma zmod2_eq_of_add_eq_zero' {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {u v : M} (h : u + v = 0) : v = u := by
  calc v = (u + v) + u := by rw [add_comm u v, add_assoc, zmod2_add_self', add_zero]
    _ = u := by rw [h, zero_add]

private lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma sum_fin_split {n d : ℕ} (hd : d ≤ n) (f : Fin n → ZMod 2) :
    ∑ k : Fin n, f k =
      (∑ a : Fin (n - d), f ⟨a.val, by omega⟩) +
      (∑ b : Fin d, f ⟨(n - d) + b.val, by omega⟩) := by
  let e : Fin (n - d) ⊕ Fin d ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (by omega : (n - d) + d = n))
  rw [← Equiv.sum_comp e f, Fintype.sum_sum_type]; rfl

end Helpers

/-! ### Coordinate Vectors, Row-Vector `GL` Action, and Canonical Weak-Key Subspace -/

section Coordinates

/-- The $n$-dimensional binary coordinate vector space $\mathbb{F}_2^n$. -/
abbrev Vec (n : ℕ) := Fin n → ZMod 2

/-- The $i$-th standard basis vector `e_i` of `Vec n`. -/
def stdBasis (n : ℕ) (i : Fin n) : Vec n := Pi.single i 1

theorem stdBasis_def (n : ℕ) (i : Fin n) : stdBasis n i = Pi.single i 1 := by rw [stdBasis]

@[simp]
theorem stdBasis_apply (n : ℕ) (i j : Fin n) : stdBasis n i j = if j = i then 1 else 0 := by
  rw [stdBasis_def]; exact Pi.single_apply i 1 j

theorem stdBasis_self (n : ℕ) (i : Fin n) : stdBasis n i i = 1 := by simp

theorem stdBasis_ne (n : ℕ) {i j : Fin n} (h : j ≠ i) : stdBasis n i j = 0 := by simp [h]

theorem vec_eq_sum_stdBasis {n : ℕ} (v : Vec n) : v = ∑ i : Fin n, v i • stdBasis n i := by
  ext j; simp [Finset.sum_apply]

theorem linearIndependent_stdBasis (n : ℕ) : LinearIndependent (ZMod 2) (stdBasis n) := by
  have h : stdBasis n = ⇑(Pi.basisFun (ZMod 2) (Fin n)) := by
    ext i j; simp [Pi.basisFun_apply, Pi.single_apply]
  rw [h]; exact (Pi.basisFun (ZMod 2) (Fin n)).linearIndependent

theorem span_stdBasis_eq_top (n : ℕ) :
    Submodule.span (ZMod 2) (Set.range (stdBasis n)) = ⊤ := by
  rw [Submodule.eq_top_iff']; intro v; rw [vec_eq_sum_stdBasis v]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Right multiplication `v ↦ v M` by `M ∈ GL(n, 𝔽_2)` as a linear equivalence on row vectors
`Vec n`. -/
def rowLinearEquiv {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :
    Vec n ≃ₗ[ZMod 2] Vec n where
  toFun v := Matrix.vecMul v M.val
  invFun v := Matrix.vecMul v (M⁻¹).val
  left_inv v := by
    dsimp only; rw [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.vecMul_one]
  right_inv v := by
    dsimp only; rw [Matrix.vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.vecMul_one]
  map_add' u v := Matrix.add_vecMul M.val u v
  map_smul' c v := by ext j; simp [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]

theorem rowLinearEquiv_def {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :
    (rowLinearEquiv M : Vec n → Vec n) = fun v ↦ Matrix.vecMul v M.val := by
  rw [rowLinearEquiv]; rfl

@[simp]
theorem rowLinearEquiv_apply {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
    (v : Vec n) : rowLinearEquiv M v = Matrix.vecMul v M.val := by rw [rowLinearEquiv_def]

@[simp]
theorem rowLinearEquiv_one (n : ℕ) :
    rowLinearEquiv (1 : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) = 1 := by ext v j; simp

theorem rowLinearEquiv_mul {n : ℕ} (M₁ M₂ : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :
    rowLinearEquiv (M₁ * M₂) = rowLinearEquiv M₂ * rowLinearEquiv M₁ := by
  ext v j; simp [Matrix.vecMul_vecMul]

@[simp]
theorem rowLinearEquiv_symm {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :
    (rowLinearEquiv M).symm = rowLinearEquiv M⁻¹ := by
  refine LinearEquiv.ext fun v ↦ ?_; rw [LinearEquiv.symm_apply_eq]; simp [Matrix.vecMul_vecMul]

theorem vecMul_stdBasis {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (i : Fin n) :
    Matrix.vecMul (stdBasis n i) M = M i := by ext j; simp [Matrix.vecMul, dotProduct]

theorem rowLinearEquiv_stdBasis {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
    (i : Fin n) : rowLinearEquiv M (stdBasis n i) = M.val i := by
  rw [rowLinearEquiv_apply, vecMul_stdBasis]

theorem rowLinearEquiv_injective (n : ℕ) : Function.Injective (rowLinearEquiv (n := n)) := by
  intro M₁ M₂ h; ext i j
  have hi := congrArg (fun f : Vec n ≃ₗ[ZMod 2] Vec n ↦ f (stdBasis n i) j) h
  simpa only [rowLinearEquiv_stdBasis] using hi

/-- The canonical $d$-dimensional weak-key subspace `{ v ∈ Vec n | ∀ i < n - d, v i = 0 }`
spanned by the last $d$ standard basis vectors. -/
def canonicalWeakKeySubspace (n d : ℕ) (_hd : d ≤ n) : Submodule (ZMod 2) (Vec n) where
  carrier := { v : Vec n | ∀ i : Fin n, i.val < n - d → v i = 0 }
  zero_mem' _ _ := rfl
  add_mem' {u v} hu hv i hi := by simp [hu i hi, hv i hi]
  smul_mem' c {v} hv i hi := by simp [hv i hi]

theorem canonicalWeakKeySubspace_def (n d : ℕ) (hd : d ≤ n) :
    (canonicalWeakKeySubspace n d hd : Set (Vec n)) =
      { v : Vec n | ∀ i : Fin n, i.val < n - d → v i = 0 } := by rw [canonicalWeakKeySubspace]; rfl

@[simp]
theorem mem_canonicalWeakKeySubspace_iff {n d : ℕ} {hd : d ≤ n} {v : Vec n} :
    v ∈ canonicalWeakKeySubspace n d hd ↔ ∀ i : Fin n, i.val < n - d → v i = 0 := by
  rw [← SetLike.mem_coe, canonicalWeakKeySubspace_def]; rfl

theorem stdBasis_mem_canonicalWeakKeySubspace {n d : ℕ} (hd : d ≤ n) {i : Fin n}
    (hi : n - d ≤ i.val) : stdBasis n i ∈ canonicalWeakKeySubspace n d hd := by
  rw [mem_canonicalWeakKeySubspace_iff]; intro j hj; apply stdBasis_ne; intro hji; subst hji; omega

theorem canonicalWeakKeySubspace_eq_span (n d : ℕ) (hd : d ≤ n) :
    canonicalWeakKeySubspace n d hd =
      Submodule.span (ZMod 2) { stdBasis n i | (i : Fin n) (_ : n - d ≤ i.val) } := by
  apply le_antisymm
  · intro v hv; rw [mem_canonicalWeakKeySubspace_iff] at hv
    have hv_sum : v = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ n - d ≤ i.val),
        v i • stdBasis n i := by
      ext j; rw [Finset.sum_apply]
      have hterm : ∀ x : Fin n, (v x • stdBasis n x) j = if x = j then v j else 0 := by
        intro x; simp only [Pi.smul_apply, stdBasis_apply, smul_eq_mul]
        by_cases hxj : x = j
        · subst hxj; simp
        · simp [hxj, Ne.symm hxj]
      simp_rw [hterm]; rw [Finset.sum_ite_eq']
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hj : n - d ≤ j.val
      · simp [hj]
      · simp [hj, hv j (by omega)]
    rw [hv_sum]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [Finset.mem_filter] at hi; exact ⟨i, hi.2, rfl⟩
  · rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩; exact stdBasis_mem_canonicalWeakKeySubspace hd hi

theorem finrank_canonicalWeakKeySubspace (n d : ℕ) (hd : d ≤ n) :
    Module.finrank (ZMod 2) (canonicalWeakKeySubspace n d hd) = d := by
  let emb : Fin d ↪ Fin n := ⟨fun k ↦ ⟨(n - d) + k.val, by omega⟩, fun a b hab ↦
    Fin.ext (by have h := congrArg Fin.val hab; dsimp at h; omega)⟩
  let bFam : Fin d → Vec n := fun k ↦ stdBasis n (emb k)
  have hb_li : LinearIndependent (ZMod 2) bFam :=
    (linearIndependent_stdBasis n).comp emb emb.injective
  have hb_span : Submodule.span (ZMod 2) (Set.range bFam) = canonicalWeakKeySubspace n d hd := by
    rw [canonicalWeakKeySubspace_eq_span]; congr 1; ext v; simp only [Set.mem_range, bFam, emb]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨⟨(n - d) + k.val, by omega⟩, by dsimp; omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩; refine ⟨⟨i.val - (n - d), by omega⟩, ?_⟩
      congr 1; ext; change (n - d) + (i.val - (n - d)) = i.val; omega
  rw [← hb_span, finrank_span_eq_card hb_li, Fintype.card_fin]

/-- Canonical upper-triangular block matrix `[[I_{n-d}, E], [0, I_d]]` of Equation `eq:form`. -/
def canonicalBlockMatrix {n d : ℕ} (hd : d ≤ n)
    (E : Matrix (Fin (n - d)) (Fin d) (ZMod 2)) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦
    if hi : i.val < n - d then
      if hj : j.val < n - d then if i.val = j.val then 1 else 0
      else E ⟨i.val, hi⟩ ⟨j.val - (n - d), by omega⟩
    else if i.val = j.val then 1 else 0

theorem canonicalBlockMatrix_def {n d : ℕ} (hd : d ≤ n)
    (E : Matrix (Fin (n - d)) (Fin d) (ZMod 2)) :
    canonicalBlockMatrix hd E = Matrix.of fun i j ↦
      if hi : i.val < n - d then
        if hj : j.val < n - d then if i.val = j.val then 1 else 0
        else E ⟨i.val, hi⟩ ⟨j.val - (n - d), by omega⟩
      else if i.val = j.val then 1 else 0 := by rw [canonicalBlockMatrix]

@[simp]
theorem canonicalBlockMatrix_apply {n d : ℕ} (hd : d ≤ n)
    (E : Matrix (Fin (n - d)) (Fin d) (ZMod 2)) (i j : Fin n) :
    canonicalBlockMatrix hd E i j =
      if hi : i.val < n - d then
        if hj : j.val < n - d then if i.val = j.val then 1 else 0
        else E ⟨i.val, hi⟩ ⟨j.val - (n - d), by omega⟩
      else if i.val = j.val then 1 else 0 := by
  rw [canonicalBlockMatrix_def, Matrix.of_apply]

theorem vecMul_canonicalBlockMatrix_lt {n d : ℕ} (hd : d ≤ n)
    (E : Matrix (Fin (n - d)) (Fin d) (ZMod 2)) (v : Vec n) {r : Fin n} (hr : r.val < n - d) :
    Matrix.vecMul v (canonicalBlockMatrix hd E) r = v r := by
  simp only [Matrix.vecMul, dotProduct]; rw [sum_fin_split hd]
  have h1 : ∀ a : Fin (n - d),
      v ⟨a.val, by omega⟩ * canonicalBlockMatrix hd E ⟨a.val, by omega⟩ r =
      if a = ⟨r.val, hr⟩ then v r else 0 := by
    intro a; simp only [canonicalBlockMatrix_apply, a.isLt, hr, ↓reduceDIte]
    by_cases har : a = ⟨r.val, hr⟩
    · subst har; simp
    · have hne : a.val ≠ r.val := fun h ↦ har (Fin.ext h); simp [har, hne]
  have h2 : ∀ b : Fin d,
      v ⟨(n - d) + b.val, by omega⟩ *
        canonicalBlockMatrix hd E ⟨(n - d) + b.val, by omega⟩ r = 0 := by
    intro b; have hb : ¬ (n - d) + b.val < n - d := by omega
    have hne : (n - d) + b.val ≠ r.val := by omega
    simp [canonicalBlockMatrix_apply, hb, hne]
  simp_rw [h1, h2]; simp

theorem vecMul_canonicalBlockMatrix_tail {n d : ℕ} (hd : d ≤ n)
    (E : Matrix (Fin (n - d)) (Fin d) (ZMod 2)) (v : Vec n) (k : Fin d) :
    Matrix.vecMul v (canonicalBlockMatrix hd E) ⟨(n - d) + k.val, by omega⟩ =
      v ⟨(n - d) + k.val, by omega⟩ +
        ∑ i : Fin (n - d), v ⟨i.val, by omega⟩ * E i k := by
  simp only [Matrix.vecMul, dotProduct]; rw [sum_fin_split hd, add_comm]
  have h1 : ∑ b : Fin d, v ⟨(n - d) + b.val, by omega⟩ *
      canonicalBlockMatrix hd E ⟨(n - d) + b.val, by omega⟩ ⟨(n - d) + k.val, by omega⟩ =
      v ⟨(n - d) + k.val, by omega⟩ := by
    have hterm : ∀ b : Fin d, v ⟨(n - d) + b.val, by omega⟩ *
        canonicalBlockMatrix hd E ⟨(n - d) + b.val, by omega⟩ ⟨(n - d) + k.val, by omega⟩ =
        if b = k then v ⟨(n - d) + k.val, by omega⟩ else 0 := by
      intro b; have hb : ¬ (n - d) + b.val < n - d := by omega
      simp only [canonicalBlockMatrix_apply, hb, ↓reduceDIte]
      by_cases hbk : b = k
      · subst hbk; simp
      · have hne : b.val ≠ k.val := fun h ↦ hbk (Fin.ext h); simp [hbk, hne]
    simp_rw [hterm]; simp
  have h2 : ∑ a : Fin (n - d), v ⟨a.val, by omega⟩ *
      canonicalBlockMatrix hd E ⟨a.val, by omega⟩ ⟨(n - d) + k.val, by omega⟩ =
      ∑ i : Fin (n - d), v ⟨i.val, by omega⟩ * E i k := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hr : ¬ (n - d) + k.val < n - d := by omega
    have hsub : (n - d) + k.val - (n - d) = k.val := by omega
    simp [canonicalBlockMatrix_apply, a.isLt, hr, hsub]
  rw [h1, h2]

theorem canonicalBlockMatrix_mul {n d : ℕ} (hd : d ≤ n)
    (E E' : Matrix (Fin (n - d)) (Fin d) (ZMod 2)) :
    canonicalBlockMatrix hd E * canonicalBlockMatrix hd E' = canonicalBlockMatrix hd (E + E') := by
  ext i j
  rw [← vecMul_stdBasis (canonicalBlockMatrix hd E * canonicalBlockMatrix hd E') i,
    ← vecMul_stdBasis (canonicalBlockMatrix hd (E + E')) i, ← Matrix.vecMul_vecMul]
  by_cases hj : j.val < n - d
  · rw [vecMul_canonicalBlockMatrix_lt hd E' _ hj, vecMul_canonicalBlockMatrix_lt hd E _ hj,
      vecMul_canonicalBlockMatrix_lt hd (E + E') _ hj]
  · have hj_eq : (⟨(n - d) + (j.val - (n - d)), by omega⟩ : Fin n) = j := by ext; dsimp; omega
    rw [← hj_eq, vecMul_canonicalBlockMatrix_tail hd E' _ ⟨j.val - (n - d), by omega⟩,
      vecMul_canonicalBlockMatrix_tail hd E _ ⟨j.val - (n - d), by omega⟩,
      vecMul_canonicalBlockMatrix_tail hd (E + E') _ ⟨j.val - (n - d), by omega⟩]
    simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    have hhead :
        ∑ a : Fin (n - d),
          Matrix.vecMul (stdBasis n i) (canonicalBlockMatrix hd E) ⟨a.val, by omega⟩ *
            E' a ⟨j.val - (n - d), by omega⟩ =
        ∑ a : Fin (n - d), stdBasis n i ⟨a.val, by omega⟩ * E' a ⟨j.val - (n - d), by omega⟩ :=
      Finset.sum_congr rfl fun a _ ↦ by rw [vecMul_canonicalBlockMatrix_lt hd E _ a.isLt]
    rw [hhead]; abel

@[simp]
theorem canonicalBlockMatrix_zero {n d : ℕ} (hd : d ≤ n) :
    canonicalBlockMatrix hd (0 : Matrix (Fin (n - d)) (Fin d) (ZMod 2)) = 1 := by
  ext i j; simp only [canonicalBlockMatrix_apply, Matrix.zero_apply, Matrix.one_apply]
  by_cases hi : i.val < n - d <;> by_cases hj : j.val < n - d <;> by_cases hij : i = j
  · subst hij; simp [hi]
  · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h); simp [hi, hj, hij, hne]
  · subst hij; omega
  · simp [hi, hj, hij]
  · subst hij; omega
  · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h); simp [hi, hij, hne]
  · subst hij; simp [hi]
  · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h); simp [hi, hij, hne]

@[simp]
theorem canonicalBlockMatrix_mul_self {n d : ℕ} (hd : d ≤ n)
    (E : Matrix (Fin (n - d)) (Fin d) (ZMod 2)) :
    canonicalBlockMatrix hd E * canonicalBlockMatrix hd E = 1 := by
  rw [canonicalBlockMatrix_mul, zmod2_add_self', canonicalBlockMatrix_zero]

theorem isUnit_canonicalBlockMatrix {n d : ℕ} (hd : d ≤ n)
    (E : Matrix (Fin (n - d)) (Fin d) (ZMod 2)) : IsUnit (canonicalBlockMatrix hd E) :=
  ⟨⟨canonicalBlockMatrix hd E, canonicalBlockMatrix hd E,
    canonicalBlockMatrix_mul_self hd E, canonicalBlockMatrix_mul_self hd E⟩, rfl⟩

theorem det_canonicalBlockMatrix {n d : ℕ} (hd : d ≤ n)
    (E : Matrix (Fin (n - d)) (Fin d) (ZMod 2)) : (canonicalBlockMatrix hd E).det = 1 := by
  rcases (Matrix.isUnit_iff_isUnit_det (canonicalBlockMatrix hd E)).mp
    (isUnit_canonicalBlockMatrix hd E) with ⟨u, hu_eq⟩
  rcases zmod2_cases u.val with h | h
  · exact absurd h u.ne_zero
  · rw [← hu_eq, h]

/-- The block matrix `[[I_{n-d}, E], [0, I_d]]` bundled as an element of `GL(n, 𝔽_2)`. -/
def canonicalBlockGL {n d : ℕ} (hd : d ≤ n)
    (E : Matrix (Fin (n - d)) (Fin d) (ZMod 2)) : Matrix.GeneralLinearGroup (Fin n) (ZMod 2) :=
  ⟨canonicalBlockMatrix hd E, canonicalBlockMatrix hd E,
    canonicalBlockMatrix_mul_self hd E, canonicalBlockMatrix_mul_self hd E⟩

theorem canonicalBlockGL_def {n d : ℕ} (hd : d ≤ n)
    (E : Matrix (Fin (n - d)) (Fin d) (ZMod 2)) :
    canonicalBlockGL hd E = ⟨canonicalBlockMatrix hd E, canonicalBlockMatrix hd E,
      canonicalBlockMatrix_mul_self hd E, canonicalBlockMatrix_mul_self hd E⟩ := by
  rw [canonicalBlockGL]

@[simp]
theorem canonicalBlockGL_val {n d : ℕ} (hd : d ≤ n)
    (E : Matrix (Fin (n - d)) (Fin d) (ZMod 2)) :
    (canonicalBlockGL hd E).val = canonicalBlockMatrix hd E := by rw [canonicalBlockGL_def]

theorem canonicalBlockGL_mul {n d : ℕ} (hd : d ≤ n)
    (E E' : Matrix (Fin (n - d)) (Fin d) (ZMod 2)) :
    canonicalBlockGL hd E * canonicalBlockGL hd E' = canonicalBlockGL hd (E + E') := by
  ext i j; simp [canonicalBlockMatrix_mul]

@[simp]
theorem canonicalBlockGL_zero {n d : ℕ} (hd : d ≤ n) :
    canonicalBlockGL hd (0 : Matrix (Fin (n - d)) (Fin d) (ZMod 2)) = 1 := by
  ext i j; rw [canonicalBlockGL_val, canonicalBlockMatrix_zero]; rfl

@[simp]
theorem canonicalBlockGL_mul_self {n d : ℕ} (hd : d ≤ n)
    (E : Matrix (Fin (n - d)) (Fin d) (ZMod 2)) :
    canonicalBlockGL hd E * canonicalBlockGL hd E = 1 := by
  rw [canonicalBlockGL_mul, zmod2_add_self', canonicalBlockGL_zero]

@[simp]
theorem canonicalBlockGL_inv {n d : ℕ} (hd : d ≤ n)
    (E : Matrix (Fin (n - d)) (Fin d) (ZMod 2)) :
    (canonicalBlockGL hd E)⁻¹ = canonicalBlockGL hd E :=
  (mul_eq_one_iff_eq_inv.mp (canonicalBlockGL_mul_self hd E)).symm

end Coordinates

/-! ### Defining Matrix $\Theta_\circ$ and Theorem `thm:theta` (`sec1_intro.tex` L69–104) -/

section DefiningMatrix

/-- The defining matrix $\Theta_\circ \in (\mathbb{F}_2^d)^{(n-d) \times (n-d)}$ whose `(i, j)`-th
entry `b_{i, j}` is the `j`-th row of the upper-right `(n - d) × d` block of `M_{e_i}`. -/
noncomputable def definingMatrix {n d : ℕ} {T : Subgroup (Vec n ≃ᵃ[ZMod 2] Vec n)}
    (hT : IsRegularElemAbelianTwoSubgroup T) (hd : d ≤ n) :
    Matrix (Fin (n - d)) (Fin (n - d)) (Vec d) :=
  Matrix.of fun i j k ↦
    altLinearPart hT (stdBasis n ⟨i.val, by omega⟩) (stdBasis n ⟨j.val, by omega⟩)
      ⟨(n - d) + k.val, by omega⟩

theorem definingMatrix_def {n d : ℕ} {T : Subgroup (Vec n ≃ᵃ[ZMod 2] Vec n)}
    (hT : IsRegularElemAbelianTwoSubgroup T) (hd : d ≤ n) :
    definingMatrix hT hd = Matrix.of fun i j k ↦
      altLinearPart hT (stdBasis n ⟨i.val, by omega⟩) (stdBasis n ⟨j.val, by omega⟩)
        ⟨(n - d) + k.val, by omega⟩ := by rw [definingMatrix]

@[simp]
theorem definingMatrix_apply {n d : ℕ} {T : Subgroup (Vec n ≃ᵃ[ZMod 2] Vec n)}
    (hT : IsRegularElemAbelianTwoSubgroup T) (hd : d ≤ n) (i j : Fin (n - d)) (k : Fin d) :
    definingMatrix hT hd i j k =
      altLinearPart hT (stdBasis n ⟨i.val, by omega⟩) (stdBasis n ⟨j.val, by omega⟩)
        ⟨(n - d) + k.val, by omega⟩ := by rw [definingMatrix_def, Matrix.of_apply]

theorem definingMatrix_eq_altMul_tail {n d : ℕ} {T : Subgroup (Vec n ≃ᵃ[ZMod 2] Vec n)}
    (hT : IsRegularElemAbelianTwoSubgroup T) (hd : d ≤ n) (i j : Fin (n - d)) (k : Fin d) :
    definingMatrix hT hd i j k =
      altMul hT (stdBasis n ⟨j.val, by omega⟩) (stdBasis n ⟨i.val, by omega⟩)
        ⟨(n - d) + k.val, by omega⟩ := by
  rw [definingMatrix_apply, altMul_eq_linearPart_add_self, Pi.add_apply]
  have hzero : stdBasis n ⟨j.val, by omega⟩ ⟨(n - d) + k.val, by omega⟩ = 0 := by
    apply stdBasis_ne; intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [hzero, add_zero]

theorem definingMatrix_diag {n d : ℕ} {T : Subgroup (Vec n ≃ᵃ[ZMod 2] Vec n)}
    (hT : IsRegularElemAbelianTwoSubgroup T) (hd : d ≤ n) (i : Fin (n - d)) :
    definingMatrix hT hd i i = 0 := by ext k; rw [definingMatrix_eq_altMul_tail, altMul_self]; rfl

theorem definingMatrix_symm {n d : ℕ} {T : Subgroup (Vec n ≃ᵃ[ZMod 2] Vec n)}
    (hT : IsRegularElemAbelianTwoSubgroup T) (hd : d ≤ n) (i j : Fin (n - d)) :
    definingMatrix hT hd i j = definingMatrix hT hd j i := by
  ext k; rw [definingMatrix_eq_altMul_tail, definingMatrix_eq_altMul_tail, altMul_comm]

/-- Standing canonical block representation (Equation `eq:form` of `sec1_intro.tex`): every
linear part `M_a` has the upper-triangular block form `[[I_{n-d}, E_a], [0, I_d]]`. -/
def HasCanonicalBlockForm {n d : ℕ} {T : Subgroup (Vec n ≃ᵃ[ZMod 2] Vec n)}
    (hT : IsRegularElemAbelianTwoSubgroup T) (hd : d ≤ n) : Prop :=
  ∀ a : Vec n, ∃ E : Matrix (Fin (n - d)) (Fin d) (ZMod 2),
    altLinearPart hT a = rowLinearEquiv (canonicalBlockGL hd E)

theorem hasCanonicalBlockForm_def {n d : ℕ} {T : Subgroup (Vec n ≃ᵃ[ZMod 2] Vec n)}
    (hT : IsRegularElemAbelianTwoSubgroup T) (hd : d ≤ n) :
    HasCanonicalBlockForm hT hd =
      (∀ a : Vec n, ∃ E : Matrix (Fin (n - d)) (Fin d) (ZMod 2),
        altLinearPart hT a = rowLinearEquiv (canonicalBlockGL hd E)) := by
  rw [HasCanonicalBlockForm]

private lemma canonicalWeakKeySubspace_le_weakKeySubspace {n d : ℕ}
    {T : Subgroup (Vec n ≃ᵃ[ZMod 2] Vec n)}
    (hT : IsRegularElemAbelianTwoSubgroup T) (hd : d ≤ n)
    (hForm : HasCanonicalBlockForm hT hd) :
    canonicalWeakKeySubspace n d hd ≤ weakKeySubspace hT := by
  intro w hw; rw [mem_weakKeySubspace_iff]; intro x
  have hmul0 : altMul hT x w = 0 := by
    rw [altMul_comm, altMul_eq_linearPart_add_self]
    rcases hForm x with ⟨Ex, hEx⟩
    have hwx : altLinearPart hT x w = w := by
      rw [hEx, rowLinearEquiv_apply, canonicalBlockGL_val]; ext r
      by_cases hr : r.val < n - d
      · exact vecMul_canonicalBlockMatrix_lt hd Ex w hr
      · have hr_eq : (⟨(n - d) + (r.val - (n - d)), by omega⟩ : Fin n) = r := by ext; dsimp; omega
        rw [← hr_eq, vecMul_canonicalBlockMatrix_tail hd Ex w ⟨r.val - (n - d), by omega⟩]
        have hzero :
            ∑ i : Fin (n - d), w ⟨i.val, by omega⟩ * Ex i ⟨r.val - (n - d), by omega⟩ = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            rw [(mem_canonicalWeakKeySubspace_iff.mp hw) _ i.isLt, zero_mul]
        rw [hzero, add_zero]
    rw [hwx]; exact zmod2_add_self' w
  rw [altMul_def] at hmul0; exact zmod2_eq_of_add_eq_zero' hmul0

theorem hasCanonicalBlockForm_of_weakKeySubspace_eq {n d : ℕ}
    {T : Subgroup (Vec n ≃ᵃ[ZMod 2] Vec n)}
    (hT : IsRegularElemAbelianTwoSubgroup T) (hd : d ≤ n)
    (hDual : IsDualTranslationSubgroup hT)
    (hW : weakKeySubspace hT = canonicalWeakKeySubspace n d hd) :
    HasCanonicalBlockForm hT hd := by
  intro a
  let Ea : Matrix (Fin (n - d)) (Fin d) (ZMod 2) := Matrix.of fun i k ↦
    altLinearPart hT a (stdBasis n ⟨i.val, by omega⟩) ⟨(n - d) + k.val, by omega⟩
  refine ⟨Ea, ?_⟩; ext v r
  rw [vec_eq_sum_stdBasis v, map_sum, map_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  congr 1; rw [rowLinearEquiv_stdBasis, canonicalBlockGL_val]
  by_cases hs : s.val < n - d
  · by_cases hr : r.val < n - d
    · have hmul : altMul hT (stdBasis n s) a ∈ canonicalWeakKeySubspace n d hd :=
        hW ▸ altMul_mem_weakKeySubspace hT hDual (stdBasis n s) a
      have h0 := (mem_canonicalWeakKeySubspace_iff.mp hmul) r hr
      rw [altMul_eq_linearPart_add_self, Pi.add_apply] at h0
      have heq := zmod2_eq_of_add_eq_zero' h0
      simp only [canonicalBlockMatrix_apply, hs, hr, ↓reduceDIte, stdBasis_apply] at heq ⊢
      by_cases hrs : r = s
      · subst hrs; simp [← heq]
      · have hne : s.val ≠ r.val := fun h ↦ hrs (Fin.ext h.symm); simp [hrs, hne, ← heq]
    · simp only [canonicalBlockMatrix_apply, hs, hr, ↓reduceDIte, Ea, Matrix.of_apply]
      have hs_eq : (⟨s.val, by omega⟩ : Fin n) = s := Fin.ext rfl
      have hr_eq : (⟨(n - d) + (r.val - (n - d)), by omega⟩ : Fin n) = r := by ext; dsimp; omega
      rw [hs_eq, hr_eq]
  · have hs_mem : stdBasis n s ∈ weakKeySubspace hT :=
      hW ▸ stdBasis_mem_canonicalWeakKeySubspace hd (by omega)
    rw [altLinearPart_apply_of_mem_weakKeySubspace hT a hs_mem]
    simp only [canonicalBlockMatrix_apply, hs, ↓reduceDIte, stdBasis_apply]
    by_cases hrs : r = s
    · subst hrs; simp
    · have hne : s.val ≠ r.val := fun h ↦ hrs (Fin.ext h.symm); simp [hrs, hne]

/-- The `(n - d) × d` block matrix `E_a` constructed from a defining matrix `Θ` and vector `a`. -/
def blockOfDefiningMatrix {n d : ℕ}
    (Θ : Matrix (Fin (n - d)) (Fin (n - d)) (Vec d)) (a : Vec n) :
    Matrix (Fin (n - d)) (Fin d) (ZMod 2) :=
  Matrix.of fun j k ↦ ∑ i : Fin (n - d), a ⟨i.val, by omega⟩ * Θ i j k

theorem blockOfDefiningMatrix_def {n d : ℕ}
    (Θ : Matrix (Fin (n - d)) (Fin (n - d)) (Vec d)) (a : Vec n) :
    blockOfDefiningMatrix Θ a =
      Matrix.of fun j k ↦ ∑ i : Fin (n - d), a ⟨i.val, by omega⟩ * Θ i j k := by
  rw [blockOfDefiningMatrix]

@[simp]
theorem blockOfDefiningMatrix_apply {n d : ℕ}
    (Θ : Matrix (Fin (n - d)) (Fin (n - d)) (Vec d)) (a : Vec n)
    (j : Fin (n - d)) (k : Fin d) :
    blockOfDefiningMatrix Θ a j k = ∑ i : Fin (n - d), a ⟨i.val, by omega⟩ * Θ i j k := by
  rw [blockOfDefiningMatrix_def, Matrix.of_apply]

theorem blockOfDefiningMatrix_zero {n d : ℕ}
    (Θ : Matrix (Fin (n - d)) (Fin (n - d)) (Vec d)) :
    blockOfDefiningMatrix Θ 0 = 0 := by ext j k; simp

theorem blockOfDefiningMatrix_add {n d : ℕ}
    (Θ : Matrix (Fin (n - d)) (Fin (n - d)) (Vec d)) (a b : Vec n) :
    blockOfDefiningMatrix Θ (a + b) =
      blockOfDefiningMatrix Θ a + blockOfDefiningMatrix Θ b := by
  ext j k; simp [add_mul, Finset.sum_add_distrib]

theorem blockOfDefiningMatrix_stdBasis_lt {n d : ℕ} (hd : d ≤ n)
    (Θ : Matrix (Fin (n - d)) (Fin (n - d)) (Vec d)) (i : Fin (n - d)) :
    blockOfDefiningMatrix Θ (stdBasis n ⟨i.val, by omega⟩) = Matrix.of fun j k ↦ Θ i j k := by
  ext j k; simp only [blockOfDefiningMatrix_apply, stdBasis_apply, Matrix.of_apply]
  have hterm : ∀ i' : Fin (n - d),
      (if (⟨i'.val, by omega⟩ : Fin n) = ⟨i.val, by omega⟩ then (1 : ZMod 2) else 0) *
        Θ i' j k = if i' = i then Θ i j k else 0 := by
    intro i'
    by_cases h : i' = i
    · subst h; simp
    · have hne : (⟨i'.val, by omega⟩ : Fin n) ≠ ⟨i.val, by omega⟩ := fun heq ↦
        h (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; exact this))
      simp [h, hne]
  simp_rw [hterm]; simp

/-- The affine map `τ_a(x) = x M_a + a` determined by a defining matrix `Θ`. -/
def affineOfDefiningMatrix {n d : ℕ} (hd : d ≤ n)
    (Θ : Matrix (Fin (n - d)) (Fin (n - d)) (Vec d)) (a : Vec n) :
    Vec n ≃ᵃ[ZMod 2] Vec n :=
  xorTrans a * (rowLinearEquiv (canonicalBlockGL hd (blockOfDefiningMatrix Θ a))).toAffineEquiv

theorem affineOfDefiningMatrix_def {n d : ℕ} (hd : d ≤ n)
    (Θ : Matrix (Fin (n - d)) (Fin (n - d)) (Vec d)) (a : Vec n) :
    affineOfDefiningMatrix hd Θ a = xorTrans a *
      (rowLinearEquiv (canonicalBlockGL hd (blockOfDefiningMatrix Θ a))).toAffineEquiv := by
  rw [affineOfDefiningMatrix]

@[simp]
theorem affineOfDefiningMatrix_apply {n d : ℕ} (hd : d ≤ n)
    (Θ : Matrix (Fin (n - d)) (Fin (n - d)) (Vec d)) (a x : Vec n) :
    affineOfDefiningMatrix hd Θ a x =
      Matrix.vecMul x (canonicalBlockMatrix hd (blockOfDefiningMatrix Θ a)) + a := by
  rw [affineOfDefiningMatrix_def]; simp [AffineEquiv.coe_mul, LinearEquiv.coe_toAffineEquiv]

theorem affineOfDefiningMatrix_apply_zero {n d : ℕ} (hd : d ≤ n)
    (Θ : Matrix (Fin (n - d)) (Fin (n - d)) (Vec d)) (a : Vec n) :
    affineOfDefiningMatrix hd Θ a 0 = a := by simp

@[simp]
theorem affineOfDefiningMatrix_linear {n d : ℕ} (hd : d ≤ n)
    (Θ : Matrix (Fin (n - d)) (Fin (n - d)) (Vec d)) (a : Vec n) :
    (affineOfDefiningMatrix hd Θ a).linear =
      rowLinearEquiv (canonicalBlockGL hd (blockOfDefiningMatrix Θ a)) := by
  ext v; have h := (affineOfDefiningMatrix hd Θ a).map_vadd 0 v
  simp only [vadd_eq_add, add_zero, affineOfDefiningMatrix_apply, Matrix.zero_vecMul,
    zero_add] at h
  rw [rowLinearEquiv_apply, canonicalBlockGL_val]; exact congrFun (add_right_cancel h).symm _

@[simp]
theorem affineOfDefiningMatrix_zero {n d : ℕ} (hd : d ≤ n)
    (Θ : Matrix (Fin (n - d)) (Fin (n - d)) (Vec d)) :
    affineOfDefiningMatrix hd Θ 0 = 1 := by ext x r; simp [blockOfDefiningMatrix_zero]

private lemma vecMul_block_comm_of_symm {n d : ℕ} (hd : d ≤ n)
    {Θ : Matrix (Fin (n - d)) (Fin (n - d)) (Vec d)}
    (hSym : ∀ i j, Θ i j = Θ j i) (a b : Vec n) :
    Matrix.vecMul b (canonicalBlockMatrix hd (blockOfDefiningMatrix Θ a)) + a =
      Matrix.vecMul a (canonicalBlockMatrix hd (blockOfDefiningMatrix Θ b)) + b := by
  ext r; rw [Pi.add_apply, Pi.add_apply]
  by_cases hr : r.val < n - d
  · rw [vecMul_canonicalBlockMatrix_lt hd _ b hr, vecMul_canonicalBlockMatrix_lt hd _ a hr,
      add_comm]
  · have hr_eq : (⟨(n - d) + (r.val - (n - d)), by omega⟩ : Fin n) = r := by ext; dsimp; omega
    rw [← hr_eq, vecMul_canonicalBlockMatrix_tail hd _ b ⟨r.val - (n - d), by omega⟩,
      vecMul_canonicalBlockMatrix_tail hd _ a ⟨r.val - (n - d), by omega⟩]
    simp only [blockOfDefiningMatrix_apply, Finset.mul_sum]
    have hswap :
        ∑ j : Fin (n - d), ∑ i : Fin (n - d),
          b ⟨j.val, by omega⟩ * (a ⟨i.val, by omega⟩ * Θ i j ⟨r.val - (n - d), by omega⟩) =
        ∑ i : Fin (n - d), ∑ j : Fin (n - d),
          a ⟨i.val, by omega⟩ * (b ⟨j.val, by omega⟩ * Θ j i ⟨r.val - (n - d), by omega⟩) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hSym i j]; ring
    rw [hswap]; abel

private lemma vecMul_block_self_add_eq_zero {n d : ℕ} (hd : d ≤ n)
    {Θ : Matrix (Fin (n - d)) (Fin (n - d)) (Vec d)}
    (hDiag : ∀ i, Θ i i = 0) (hSym : ∀ i j, Θ i j = Θ j i) (a : Vec n) :
    Matrix.vecMul a (canonicalBlockMatrix hd (blockOfDefiningMatrix Θ a)) + a = 0 := by
  ext r; rw [Pi.add_apply, Pi.zero_apply]
  by_cases hr_lt : r.val < n - d
  · rw [vecMul_canonicalBlockMatrix_lt hd _ a hr_lt]; exact zmod2_add_self' (a r)
  · have hr_eq : (⟨(n - d) + (r.val - (n - d)), by omega⟩ : Fin n) = r := by ext; dsimp; omega
    rw [← hr_eq, vecMul_canonicalBlockMatrix_tail hd _ a ⟨r.val - (n - d), by omega⟩]
    have hsum : ∑ j : Fin (n - d),
        a ⟨j.val, by omega⟩ * blockOfDefiningMatrix Θ a j ⟨r.val - (n - d), by omega⟩ = 0 := by
      simp only [blockOfDefiningMatrix_apply, Finset.mul_sum]
      let f : Fin (n - d) × Fin (n - d) → ZMod 2 := fun p ↦
        a ⟨p.2.val, by omega⟩ * (a ⟨p.1.val, by omega⟩ * Θ p.1 p.2 ⟨r.val - (n - d), by omega⟩)
      change ∑ j : Fin (n - d), ∑ i : Fin (n - d), f (i, j) = 0
      rw [← Fintype.sum_prod_type_right]
      have hsym_f : ∀ p : Fin (n - d) × Fin (n - d), f p = f (p.2, p.1) := by
        intro p; dsimp [f]; rw [hSym p.1 p.2]; ring
      have hdiag_f : ∀ i : Fin (n - d), f (i, i) = 0 := by
        intro i; dsimp [f]; rw [hDiag i]; simp
      exact Finset.sum_involution (fun p _ ↦ (p.2, p.1))
        (fun p _ ↦ by rw [hsym_f p]; exact zmod2_add_self' _)
        (fun p _ hne heq ↦ hne (by
          rcases p with ⟨i, j⟩
          have hij : i = j := (Prod.mk.inj heq).2
          subst hij; exact hdiag_f i))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ ↦ rfl)
    rw [hsum, add_zero]; exact zmod2_add_self' _

private lemma blockOfDefiningMatrix_vecMul_canonical {n d : ℕ} (hd : d ≤ n)
    (Θ : Matrix (Fin (n - d)) (Fin (n - d)) (Vec d))
    (E : Matrix (Fin (n - d)) (Fin d) (ZMod 2)) (v : Vec n) :
    blockOfDefiningMatrix Θ (Matrix.vecMul v (canonicalBlockMatrix hd E)) =
      blockOfDefiningMatrix Θ v := by
  ext j k; simp only [blockOfDefiningMatrix_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [vecMul_canonicalBlockMatrix_lt hd E v i.isLt]

private lemma affineOfDefiningMatrix_mul_self {n d : ℕ} (hd : d ≤ n)
    {Θ : Matrix (Fin (n - d)) (Fin (n - d)) (Vec d)}
    (hDiag : ∀ i, Θ i i = 0) (hSym : ∀ i j, Θ i j = Θ j i) (a : Vec n) :
    affineOfDefiningMatrix hd Θ a * affineOfDefiningMatrix hd Θ a = 1 := by
  ext x; simp only [AffineEquiv.coe_mul, Function.comp_apply, affineOfDefiningMatrix_apply,
    Matrix.add_vecMul, Matrix.vecMul_vecMul, canonicalBlockMatrix_mul_self, Matrix.vecMul_one,
    AffineEquiv.coe_one, id_eq]
  rw [add_assoc, vecMul_block_self_add_eq_zero hd hDiag hSym a, add_zero]

private lemma affineOfDefiningMatrix_mul {n d : ℕ} (hd : d ≤ n)
    {Θ : Matrix (Fin (n - d)) (Fin (n - d)) (Vec d)} (a b : Vec n) :
    affineOfDefiningMatrix hd Θ a * affineOfDefiningMatrix hd Θ b =
      affineOfDefiningMatrix hd Θ (affineOfDefiningMatrix hd Θ a b) := by
  have hblock : blockOfDefiningMatrix Θ (affineOfDefiningMatrix hd Θ a b) =
      blockOfDefiningMatrix Θ b + blockOfDefiningMatrix Θ a := by
    rw [affineOfDefiningMatrix_apply, blockOfDefiningMatrix_add,
      blockOfDefiningMatrix_vecMul_canonical]
  rw [affineOfDefiningMatrix_apply] at hblock
  ext x; simp only [AffineEquiv.coe_mul, Function.comp_apply, affineOfDefiningMatrix_apply,
    hblock, Matrix.add_vecMul, Matrix.vecMul_vecMul, canonicalBlockMatrix_mul, add_assoc]

/-- The regular elementary abelian $2$-subgroup `T ≤ AGL(Vec n, +)` constructed from a valid
defining matrix `Θ` (converse direction of Theorem `thm:theta`). -/
def subgroupOfDefiningMatrix {n d : ℕ} (hd : d ≤ n)
    {Θ : Matrix (Fin (n - d)) (Fin (n - d)) (Vec d)}
    (hDiag : ∀ i, Θ i i = 0) (hSym : ∀ i j, Θ i j = Θ j i)
    (_hIndep : LinearIndependent (ZMod 2) (fun j i ↦ Θ i j)) :
    Subgroup (Vec n ≃ᵃ[ZMod 2] Vec n) where
  carrier := { τ | ∃ a : Vec n, affineOfDefiningMatrix hd Θ a = τ }
  one_mem' := ⟨0, affineOfDefiningMatrix_zero hd Θ⟩
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, (affineOfDefiningMatrix_mul hd a b).symm⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨a, mul_eq_one_iff_eq_inv.mp (affineOfDefiningMatrix_mul_self hd hDiag hSym a)⟩

theorem subgroupOfDefiningMatrix_def {n d : ℕ} (hd : d ≤ n)
    {Θ : Matrix (Fin (n - d)) (Fin (n - d)) (Vec d)}
    (hDiag : ∀ i, Θ i i = 0) (hSym : ∀ i j, Θ i j = Θ j i)
    (hIndep : LinearIndependent (ZMod 2) (fun j i ↦ Θ i j)) :
    (subgroupOfDefiningMatrix hd hDiag hSym hIndep : Set (Vec n ≃ᵃ[ZMod 2] Vec n)) =
      { τ | ∃ a : Vec n, affineOfDefiningMatrix hd Θ a = τ } := by
  rw [subgroupOfDefiningMatrix]; rfl

@[simp]
theorem mem_subgroupOfDefiningMatrix_iff {n d : ℕ} (hd : d ≤ n)
    {Θ : Matrix (Fin (n - d)) (Fin (n - d)) (Vec d)}
    (hDiag : ∀ i, Θ i i = 0) (hSym : ∀ i j, Θ i j = Θ j i)
    (hIndep : LinearIndependent (ZMod 2) (fun j i ↦ Θ i j))
    {τ : Vec n ≃ᵃ[ZMod 2] Vec n} :
    τ ∈ subgroupOfDefiningMatrix hd hDiag hSym hIndep ↔
      ∃ a : Vec n, affineOfDefiningMatrix hd Θ a = τ := by
  rw [← SetLike.mem_coe, subgroupOfDefiningMatrix_def]; rfl

theorem isRegularElemAbelianTwoSubgroup_subgroupOfDefiningMatrix {n d : ℕ} (hd : d ≤ n)
    {Θ : Matrix (Fin (n - d)) (Fin (n - d)) (Vec d)}
    (hDiag : ∀ i, Θ i i = 0) (hSym : ∀ i j, Θ i j = Θ j i)
    (hIndep : LinearIndependent (ZMod 2) (fun j i ↦ Θ i j)) :
    IsRegularElemAbelianTwoSubgroup (subgroupOfDefiningMatrix hd hDiag hSym hIndep) := by
  refine ⟨?_, fun a ↦ ⟨affineOfDefiningMatrix hd Θ a,
    ⟨(mem_subgroupOfDefiningMatrix_iff hd hDiag hSym hIndep).mpr ⟨a, rfl⟩,
      affineOfDefiningMatrix_apply_zero hd Θ a⟩, ?_⟩⟩
  · intro τ hτ; rcases (mem_subgroupOfDefiningMatrix_iff hd hDiag hSym hIndep).mp hτ with ⟨a, rfl⟩
    exact affineOfDefiningMatrix_mul_self hd hDiag hSym a
  · rintro τ ⟨hτ, h0⟩
    rcases (mem_subgroupOfDefiningMatrix_iff hd hDiag hSym hIndep).mp hτ with ⟨b, rfl⟩
    rw [affineOfDefiningMatrix_apply_zero] at h0; rw [h0]

theorem altTrans_subgroupOfDefiningMatrix {n d : ℕ} (hd : d ≤ n)
    {Θ : Matrix (Fin (n - d)) (Fin (n - d)) (Vec d)}
    (hDiag : ∀ i, Θ i i = 0) (hSym : ∀ i j, Θ i j = Θ j i)
    (hIndep : LinearIndependent (ZMod 2) (fun j i ↦ Θ i j)) (a : Vec n) :
    altTrans (isRegularElemAbelianTwoSubgroup_subgroupOfDefiningMatrix hd hDiag hSym hIndep) a =
      affineOfDefiningMatrix hd Θ a := by
  rw [altTrans_eq_iff]; exact ⟨(mem_subgroupOfDefiningMatrix_iff hd hDiag hSym hIndep).mpr ⟨a, rfl⟩,
    affineOfDefiningMatrix_apply_zero hd Θ a⟩

theorem altLinearPart_subgroupOfDefiningMatrix {n d : ℕ} (hd : d ≤ n)
    {Θ : Matrix (Fin (n - d)) (Fin (n - d)) (Vec d)}
    (hDiag : ∀ i, Θ i i = 0) (hSym : ∀ i j, Θ i j = Θ j i)
    (hIndep : LinearIndependent (ZMod 2) (fun j i ↦ Θ i j)) (a : Vec n) :
    altLinearPart (isRegularElemAbelianTwoSubgroup_subgroupOfDefiningMatrix hd hDiag hSym hIndep)
      a = rowLinearEquiv (canonicalBlockGL hd (blockOfDefiningMatrix Θ a)) := by
  rw [altLinearPart_def, altTrans_subgroupOfDefiningMatrix, affineOfDefiningMatrix_linear]

theorem hasCanonicalBlockForm_subgroupOfDefiningMatrix {n d : ℕ} (hd : d ≤ n)
    {Θ : Matrix (Fin (n - d)) (Fin (n - d)) (Vec d)}
    (hDiag : ∀ i, Θ i i = 0) (hSym : ∀ i j, Θ i j = Θ j i)
    (hIndep : LinearIndependent (ZMod 2) (fun j i ↦ Θ i j)) :
    HasCanonicalBlockForm
      (isRegularElemAbelianTwoSubgroup_subgroupOfDefiningMatrix hd hDiag hSym hIndep) hd :=
  fun a ↦ ⟨blockOfDefiningMatrix Θ a, altLinearPart_subgroupOfDefiningMatrix hd hDiag hSym hIndep a⟩

theorem definingMatrix_subgroupOfDefiningMatrix {n d : ℕ} (hd : d ≤ n)
    {Θ : Matrix (Fin (n - d)) (Fin (n - d)) (Vec d)}
    (hDiag : ∀ i, Θ i i = 0) (hSym : ∀ i j, Θ i j = Θ j i)
    (hIndep : LinearIndependent (ZMod 2) (fun j i ↦ Θ i j)) :
    definingMatrix
      (isRegularElemAbelianTwoSubgroup_subgroupOfDefiningMatrix hd hDiag hSym hIndep) hd = Θ := by
  ext i j k; rw [definingMatrix_apply, altLinearPart_subgroupOfDefiningMatrix,
    rowLinearEquiv_stdBasis, canonicalBlockGL_val, canonicalBlockMatrix_apply]
  have hj : (⟨j.val, by omega⟩ : Fin n).val < n - d := j.isLt
  have hk : ¬ (⟨(n - d) + k.val, by omega⟩ : Fin n).val < n - d := by dsimp; omega
  have hsub : (⟨(n - d) + k.val, by omega⟩ : Fin n).val - (n - d) = k.val := by dsimp; omega
  simp only [hj, hk, ↓reduceDIte, hsub]; rw [blockOfDefiningMatrix_stdBasis_lt hd, Matrix.of_apply]

theorem isDualTranslationSubgroup_subgroupOfDefiningMatrix {n d : ℕ} (hd : d ≤ n)
    {Θ : Matrix (Fin (n - d)) (Fin (n - d)) (Vec d)}
    (hDiag : ∀ i, Θ i i = 0) (hSym : ∀ i j, Θ i j = Θ j i)
    (hIndep : LinearIndependent (ZMod 2) (fun j i ↦ Θ i j)) :
    IsDualTranslationSubgroup
      (isRegularElemAbelianTwoSubgroup_subgroupOfDefiningMatrix hd hDiag hSym hIndep) := by
  rw [isDualTranslationSubgroup_def, Subgroup.map_le_iff_le_comap]; intro τ hτ
  rcases mem_xorTranslationSubgroup_iff.mp hτ with ⟨a, rfl⟩
  rw [Subgroup.mem_comap, altAGLPerm_def, Subgroup.mem_normalizer_iff]
  have hsym_a : ∀ x : Vec n, (affineToPerm (xorTrans a)).symm x = x + a := by
    intro x; change ((affineToPerm (xorTrans a))⁻¹) x = x + a
    rw [← map_inv, xorTrans_inv, affineToPerm_apply, xorTrans_apply]
  have hconj_mem : ∀ b : Vec n,
      affineToPerm (xorTrans a) * affineToPerm (affineOfDefiningMatrix hd Θ b) *
        (affineToPerm (xorTrans a))⁻¹ ∈
      (subgroupOfDefiningMatrix hd hDiag hSym hIndep).map affineToPerm := by
    intro b
    let c := Matrix.vecMul a (canonicalBlockMatrix hd (blockOfDefiningMatrix Θ b)) + b + a
    have hblock : blockOfDefiningMatrix Θ c = blockOfDefiningMatrix Θ b := by
      dsimp [c]; rw [blockOfDefiningMatrix_add, blockOfDefiningMatrix_add,
        blockOfDefiningMatrix_vecMul_canonical, add_comm (blockOfDefiningMatrix Θ a),
        add_assoc, zmod2_add_self', add_zero]
    refine ⟨affineOfDefiningMatrix hd Θ c,
      (mem_subgroupOfDefiningMatrix_iff hd hDiag hSym hIndep).mpr ⟨c, rfl⟩, ?_⟩
    refine Equiv.Perm.ext fun x ↦ ?_
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, affineToPerm_apply,
      affineOfDefiningMatrix_apply, Equiv.Perm.inv_def, hsym_a, xorTrans_apply, hblock]
    rw [Matrix.add_vecMul]; dsimp [c]; abel
  intro π; constructor
  · rintro ⟨σ, hσ, rfl⟩
    rcases (mem_subgroupOfDefiningMatrix_iff hd hDiag hSym hIndep).mp hσ with ⟨b, rfl⟩
    exact hconj_mem b
  · intro hconj; rcases hconj with ⟨σ, hσ, hσeq⟩
    rcases (mem_subgroupOfDefiningMatrix_iff hd hDiag hSym hIndep).mp hσ with ⟨b, rfl⟩
    have hinv_eq : (affineToPerm (xorTrans a))⁻¹ = affineToPerm (xorTrans a) := by
      rw [← map_inv, xorTrans_inv]
    have hπ_eq : π = affineToPerm (xorTrans a) *
        affineToPerm (affineOfDefiningMatrix hd Θ b) * (affineToPerm (xorTrans a))⁻¹ := by
      calc π = (affineToPerm (xorTrans a))⁻¹ *
              (affineToPerm (xorTrans a) * π * (affineToPerm (xorTrans a))⁻¹) *
              affineToPerm (xorTrans a) := by group
        _ = affineToPerm (xorTrans a) *
              affineToPerm (affineOfDefiningMatrix hd Θ b) * (affineToPerm (xorTrans a))⁻¹ := by
            rw [← hσeq, hinv_eq]
    rw [hπ_eq]; exact hconj_mem b

theorem weakKeySubspace_subgroupOfDefiningMatrix {n d : ℕ} (hd : d ≤ n)
    {Θ : Matrix (Fin (n - d)) (Fin (n - d)) (Vec d)}
    (hDiag : ∀ i, Θ i i = 0) (hSym : ∀ i j, Θ i j = Θ j i)
    (hIndep : LinearIndependent (ZMod 2) (fun j i ↦ Θ i j)) :
    weakKeySubspace
        (isRegularElemAbelianTwoSubgroup_subgroupOfDefiningMatrix hd hDiag hSym hIndep) =
      canonicalWeakKeySubspace n d hd := by
  ext w; rw [mem_weakKeySubspace_iff_altLinearPart_eq_one, altLinearPart_subgroupOfDefiningMatrix,
    mem_canonicalWeakKeySubspace_iff]
  constructor
  · intro hw
    have hM : canonicalBlockGL hd (blockOfDefiningMatrix Θ w) = 1 :=
      rowLinearEquiv_injective n (by rw [hw, rowLinearEquiv_one])
    have hE : blockOfDefiningMatrix Θ w = 0 := by
      ext j k
      have hk : ¬ (⟨(n - d) + k.val, by omega⟩ : Fin n).val < n - d := by dsimp; omega
      have hsub : (⟨(n - d) + k.val, by omega⟩ : Fin n).val - (n - d) = k.val := by dsimp; omega
      have hentry := congrArg (fun M : Matrix.GeneralLinearGroup (Fin n) (ZMod 2) ↦
        M.val ⟨j.val, by omega⟩ ⟨(n - d) + k.val, by omega⟩) hM
      simp only [canonicalBlockGL_val, canonicalBlockMatrix_apply, j.isLt, hk, ↓reduceDIte, hsub,
        Units.val_one, Matrix.one_apply] at hentry
      split_ifs at hentry with heq
      · have : j.val = (n - d) + k.val := congrArg Fin.val heq; omega
      · exact hentry
    have hlin : ∑ i : Fin (n - d), w ⟨i.val, by omega⟩ • (fun j : Fin (n - d) ↦ Θ j i) = 0 := by
      ext j k; have h0 := congrFun (congrFun hE j) k
      simp only [blockOfDefiningMatrix_apply, Matrix.zero_apply] at h0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      convert h0 using 2 with i _; rw [hSym j i]
    have hcoeff := Fintype.linearIndependent_iff.mp hIndep
      (fun i : Fin (n - d) ↦ w ⟨i.val, by omega⟩) hlin
    intro r hr; exact hcoeff ⟨r.val, hr⟩
  · intro hw
    have hE : blockOfDefiningMatrix Θ w = 0 := by
      ext j k; simp only [blockOfDefiningMatrix_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hw ⟨i.val, by omega⟩ i.isLt, zero_mul]
    rw [hE, canonicalBlockGL_zero, rowLinearEquiv_one]

private lemma finrank_weakKeySubspace_le_of_indep {n d : ℕ}
    {T : Subgroup (Vec n ≃ᵃ[ZMod 2] Vec n)}
    (hT : IsRegularElemAbelianTwoSubgroup T) (hd : d ≤ n)
    (hIndep : LinearIndependent (ZMod 2)
      (fun j i : Fin (n - d) ↦ definingMatrix hT hd i j)) :
    Module.finrank (ZMod 2) (weakKeySubspace hT) ≤ d := by
  let Φ : Vec n →ₗ[ZMod 2] (Fin (n - d) → Vec d) :=
    { toFun := fun x i k ↦
        altMul hT x (stdBasis n ⟨i.val, by omega⟩) ⟨(n - d) + k.val, by omega⟩
      map_add' := fun x y ↦ by ext i k; simp [altMul_add_left]
      map_smul' := fun c x ↦ by ext i k; simp [altMul_smul_left] }
  have hle_ker : weakKeySubspace hT ≤ LinearMap.ker Φ := by
    intro w hw; rw [LinearMap.mem_ker]; ext i k
    have h0 : altMul hT w (stdBasis n ⟨i.val, by omega⟩) = 0 := by
      rw [altMul_comm, altMul_def, (mem_weakKeySubspace_iff hT).mp hw _, zmod2_add_self']
    simp [Φ, h0]
  have hcol : ∀ j : Fin (n - d),
      Φ (stdBasis n ⟨j.val, by omega⟩) = fun i : Fin (n - d) ↦ definingMatrix hT hd i j := by
    intro j; ext i k; dsimp [Φ]; rw [definingMatrix_eq_altMul_tail]
  have hli_range : LinearIndependent (ZMod 2)
      (fun j : Fin (n - d) ↦ Φ (stdBasis n ⟨j.val, by omega⟩)) := by
    convert hIndep using 1; ext j; rw [hcol]
  let R := Submodule.span (ZMod 2)
    (Set.range (fun j : Fin (n - d) ↦ Φ (stdBasis n ⟨j.val, by omega⟩)))
  have hspan_le : R ≤ LinearMap.range Φ := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact ⟨stdBasis n ⟨j.val, by omega⟩, rfl⟩
  have hrank_ge : n - d ≤ Module.finrank (ZMod 2) (LinearMap.range Φ) := by
    have hc : Module.finrank (ZMod 2) R = n - d := by
      rw [finrank_span_eq_card hli_range, Fintype.card_fin]
    have hm := Submodule.finrank_mono hspan_le
    omega
  have hrk_null := LinearMap.finrank_range_add_finrank_ker Φ
  rw [Module.finrank_pi, Fintype.card_fin] at hrk_null
  exact (Submodule.finrank_mono hle_ker).trans (by omega)

private lemma altMul_add_right_finset {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {T : Subgroup (V ≃ᵃ[ZMod 2] V)} (hT : IsRegularElemAbelianTwoSubgroup T)
    {ι : Type*} [Fintype ι] (x : V) (f : ι → V) :
    altMul hT x (∑ i : ι, f i) = ∑ i : ι, altMul hT x (f i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih => rw [Finset.sum_insert ha, altMul_add_right, ih, Finset.sum_insert ha]

private lemma altMul_add_left_finset {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {T : Subgroup (V ≃ᵃ[ZMod 2] V)} (hT : IsRegularElemAbelianTwoSubgroup T)
    {ι : Type*} [Fintype ι] (f : ι → V) (y : V) :
    altMul hT (∑ i : ι, f i) y = ∑ i : ι, altMul hT (f i) y := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih => rw [Finset.sum_insert ha, altMul_add_left, ih, Finset.sum_insert ha]

private lemma altLinearPart_eq_rowLinearEquiv_blockOfDefiningMatrix {n d : ℕ}
    {T : Subgroup (Vec n ≃ᵃ[ZMod 2] Vec n)}
    (hT : IsRegularElemAbelianTwoSubgroup T) (hd : d ≤ n)
    (hForm : HasCanonicalBlockForm hT hd) (hDual : IsDualTranslationSubgroup hT)
    (a : Vec n) :
    altLinearPart hT a =
      rowLinearEquiv (canonicalBlockGL hd (blockOfDefiningMatrix (definingMatrix hT hd) a)) := by
  have hcan_weak := canonicalWeakKeySubspace_le_weakKeySubspace hT hd hForm
  have hM_ei : ∀ i : Fin (n - d), altLinearPart hT (stdBasis n ⟨i.val, by omega⟩) =
      rowLinearEquiv (canonicalBlockGL hd
        (blockOfDefiningMatrix (definingMatrix hT hd) (stdBasis n ⟨i.val, by omega⟩))) := by
    intro i; rcases hForm (stdBasis n ⟨i.val, by omega⟩) with ⟨Ei, hEi⟩
    have hEi_eq : Ei = blockOfDefiningMatrix (definingMatrix hT hd)
        (stdBasis n ⟨i.val, by omega⟩) := by
      ext j m; rw [blockOfDefiningMatrix_stdBasis_lt hd, Matrix.of_apply]
      have hval : altLinearPart hT (stdBasis n ⟨i.val, by omega⟩) (stdBasis n ⟨j.val, by omega⟩)
          ⟨(n - d) + m.val, by omega⟩ =
          rowLinearEquiv (canonicalBlockGL hd Ei) (stdBasis n ⟨j.val, by omega⟩)
            ⟨(n - d) + m.val, by omega⟩ :=
        congrFun (congrFun (congrArg DFunLike.coe hEi) _) _
      rw [rowLinearEquiv_stdBasis, canonicalBlockGL_val, canonicalBlockMatrix_apply] at hval
      have hm : ¬ (⟨(n - d) + m.val, by omega⟩ : Fin n).val < n - d := by dsimp; omega
      have hsub : (⟨(n - d) + m.val, by omega⟩ : Fin n).val - (n - d) = m.val := by dsimp; omega
      simp only [j.isLt, hm, ↓reduceDIte, hsub] at hval
      rw [definingMatrix_apply]; exact hval.symm
    rw [hEi, hEi_eq]
  rw [vec_eq_sum_stdBasis a]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp [blockOfDefiningMatrix_zero]
  | @insert r s hrs ih =>
    rw [Finset.sum_insert hrs, altLinearPart_add hT hDual, ih, blockOfDefiningMatrix_add,
      add_comm (blockOfDefiningMatrix _ (a r • stdBasis n r)), ← canonicalBlockGL_mul,
      rowLinearEquiv_mul]
    congr 1
    rcases zmod2_cases (a r) with h0 | h1
    · simp [h0, blockOfDefiningMatrix_zero]
    · rw [h1, one_smul]
      by_cases hr : r.val < n - d
      · exact hM_ei ⟨r.val, hr⟩
      · have hr_mem : stdBasis n r ∈ canonicalWeakKeySubspace n d hd :=
          stdBasis_mem_canonicalWeakKeySubspace hd (by omega)
        rw [(mem_weakKeySubspace_iff_altLinearPart_eq_one hT).mp (hcan_weak hr_mem)]
        have hblock0 : blockOfDefiningMatrix (definingMatrix hT hd) (stdBasis n r) = 0 := by
          ext j m; simp only [blockOfDefiningMatrix_apply, stdBasis_apply]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hne : r ≠ ⟨i.val, by omega⟩ := fun h ↦ hr (h ▸ i.isLt)
          simp [Ne.symm hne]
        rw [hblock0, canonicalBlockGL_zero, rowLinearEquiv_one]

/-- Theorem `thm:theta` (`sec1_intro.tex` L89–104): under the canonical block form of
Equation `eq:form`, `T` has `dim(W_∘) = d`, `T_+ < AGL(V, ∘)`, and
`W_∘ = span{e_{n-d+1}, ..., e_n}` if and only if `Θ_∘` is zero-diagonal, symmetric, and has
linearly independent columns over `𝔽_2`. -/
theorem thm_theta {n d : ℕ} {T : Subgroup (Vec n ≃ᵃ[ZMod 2] Vec n)}
    (hT : IsRegularElemAbelianTwoSubgroup T) (hd2 : d ≤ n - 2)
    (hForm : HasCanonicalBlockForm hT (by omega : d ≤ n)) :
    (Module.finrank (ZMod 2) (weakKeySubspace hT) = d ∧
      IsDualTranslationSubgroup hT ∧
      weakKeySubspace hT = canonicalWeakKeySubspace n d (by omega : d ≤ n)) ↔
    ((∀ i, definingMatrix hT (by omega : d ≤ n) i i = 0) ∧
      (∀ i j, definingMatrix hT (by omega : d ≤ n) i j =
        definingMatrix hT (by omega : d ≤ n) j i) ∧
      LinearIndependent (ZMod 2)
        (fun j i : Fin (n - d) ↦ definingMatrix hT (by omega : d ≤ n) i j)) := by
  have hd : d ≤ n := by omega
  constructor
  · rintro ⟨_, hDual, hW⟩
    refine ⟨definingMatrix_diag hT hd, definingMatrix_symm hT hd, ?_⟩
    rw [Fintype.linearIndependent_iff]; intro a ha
    let w : Vec n := ∑ j : Fin (n - d), a j • stdBasis n ⟨j.val, by omega⟩
    have hw_lt : ∀ j : Fin (n - d), w ⟨j.val, by omega⟩ = a j := by
      intro j; dsimp [w]; rw [Finset.sum_apply]
      have hterm : ∀ i : Fin (n - d),
          (a i • stdBasis n ⟨i.val, by omega⟩) ⟨j.val, by omega⟩ =
          if i = j then a j else 0 := by
        intro i; simp only [Pi.smul_apply, stdBasis_apply, smul_eq_mul]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (⟨j.val, by omega⟩ : Fin n) ≠ ⟨i.val, by omega⟩ := fun h ↦
            hij (Fin.ext (congrArg Fin.val h).symm)
          simp [hij, hne]
      simp [hterm]
    have hw_mem : w ∈ weakKeySubspace hT := by
      rw [mem_weakKeySubspace_iff]; intro x
      have hmul0 : altMul hT w x = 0 := by
        rw [vec_eq_sum_stdBasis x, altMul_add_right_finset]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [altMul_smul_right]
        by_cases hr : r.val < n - d
        · have hmul_ei : altMul hT w (stdBasis n r) = 0 := by
            ext s; by_cases hs : s.val < n - d
            · dsimp [w]; rw [altMul_add_left_finset, Finset.sum_apply]
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              rw [altMul_smul_left, Pi.smul_apply, smul_eq_mul]
              have hmem_can : altMul hT (stdBasis n ⟨j.val, by omega⟩) (stdBasis n r) ∈
                  canonicalWeakKeySubspace n d hd := hW ▸ altMul_mem_weakKeySubspace hT hDual _ _
              rw [mem_canonicalWeakKeySubspace_iff.mp hmem_can s hs, mul_zero]
            · have hs_eq : (⟨(n - d) + (s.val - (n - d)), by omega⟩ : Fin n) = s := by
                ext; dsimp; omega
              rw [← hs_eq]; dsimp [w]; rw [altMul_add_left_finset, Finset.sum_apply]
              have hcol := congrFun (congrFun ha ⟨r.val, hr⟩) ⟨s.val - (n - d), by omega⟩
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcol
              convert hcol using 2 with j _
              have hr_eq : (⟨(⟨r.val, hr⟩ : Fin (n - d)).val, by omega⟩ : Fin n) = r := by
                ext; rfl
              rw [altMul_smul_left, Pi.smul_apply, smul_eq_mul,
                definingMatrix_eq_altMul_tail, hr_eq]
          rw [hmul_ei, smul_zero]
        · have hr_mem : stdBasis n r ∈ weakKeySubspace hT :=
            hW ▸ stdBasis_mem_canonicalWeakKeySubspace hd (by omega)
          have hmul_er : altMul hT w (stdBasis n r) = 0 := by
            rw [altMul_def, (mem_weakKeySubspace_iff hT).mp hr_mem w]; exact zmod2_add_self' _
          rw [hmul_er, smul_zero]
      rw [altMul_comm, altMul_def] at hmul0; exact zmod2_eq_of_add_eq_zero' hmul0
    rw [hW, mem_canonicalWeakKeySubspace_iff] at hw_mem
    intro j; rw [← hw_lt j]; exact hw_mem ⟨j.val, by omega⟩ j.isLt
  · rintro ⟨hDiag, hSym, hIndep⟩
    have hcan_le := canonicalWeakKeySubspace_le_weakKeySubspace hT hd hForm
    have hfin_le := finrank_weakKeySubspace_le_of_indep hT hd hIndep
    have hfin_eq : Module.finrank (ZMod 2) (weakKeySubspace hT) = d := by
      have hge := Submodule.finrank_mono hcan_le
      rw [finrank_canonicalWeakKeySubspace] at hge; omega
    have hW_eq : weakKeySubspace hT = canonicalWeakKeySubspace n d hd :=
      (Submodule.eq_of_le_of_finrank_eq hcan_le
        (by rw [finrank_canonicalWeakKeySubspace, hfin_eq])).symm
    have hM_mul : ∀ a b : Vec n, altLinearPart hT (altMul hT a b) = 1 := by
      intro a b; rcases hForm b with ⟨Eb, hEb⟩
      have hmul_can : altMul hT a b ∈ canonicalWeakKeySubspace n d hd := by
        rw [mem_canonicalWeakKeySubspace_iff]; intro r hr
        rw [altMul_eq_linearPart_add_self, Pi.add_apply, hEb, rowLinearEquiv_apply,
          canonicalBlockGL_val, vecMul_canonicalBlockMatrix_lt hd Eb a hr]
        exact zmod2_add_self' (a r)
      exact (mem_weakKeySubspace_iff_altLinearPart_eq_one hT).mp (hW_eq ▸ hmul_can)
    have hM_add : ∀ a b : Vec n,
        altLinearPart hT (a + b) = altLinearPart hT a * altLinearPart hT b := by
      intro a b
      have hmul_weak : altMul hT a b ∈ weakKeySubspace hT :=
        (mem_weakKeySubspace_iff_altLinearPart_eq_one hT).mpr (hM_mul a b)
      have hadd_alt : a + b = altAdd hT (altAdd hT a b) (altMul hT a b) := by
        rw [add_eq_altAdd_add_altMul hT a b]
        exact ((mem_weakKeySubspace_iff hT).mp hmul_weak (altAdd hT a b)).symm
      rw [hadd_alt, altLinearPart_altAdd, altLinearPart_altAdd, hM_mul, mul_one]
    have hDual : IsDualTranslationSubgroup hT := by
      rw [isDualTranslationSubgroup_def, Subgroup.map_le_iff_le_comap]
      intro τ hτ; rcases mem_xorTranslationSubgroup_iff.mp hτ with ⟨a, rfl⟩
      rw [Subgroup.mem_comap, altAGLPerm_def, Subgroup.mem_normalizer_iff]
      have hsym_inv : ∀ x : Vec n, (Equiv.symm (affineToPerm (xorTrans a))) x = x + a := by
        intro x; change ((affineToPerm (xorTrans a))⁻¹) x = x + a
        rw [← map_inv, xorTrans_inv, affineToPerm_apply, xorTrans_apply]
      have hconj : ∀ b : Vec n,
          affineToPerm (xorTrans a) * affineToPerm (altTrans hT b) *
            (affineToPerm (xorTrans a))⁻¹ ∈ T.map affineToPerm := by
        intro b; refine ⟨altTrans hT (altAdd hT a b + a), altTrans_mem hT _, ?_⟩
        refine Equiv.Perm.ext fun x ↦ ?_
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, affineToPerm_apply,
          Equiv.Perm.inv_def, hsym_inv, xorTrans_apply]
        have h1 : altTrans hT b (x + a) + a = altLinearPart hT b (x + a) + b + a := by
          rw [← altAdd_def, altAdd_eq_linearPart_add]
        have h2 : altTrans hT (altAdd hT a b + a) x =
            altLinearPart hT (altAdd hT a b + a) x + (altAdd hT a b + a) := by
          rw [← altAdd_def, altAdd_eq_linearPart_add]
        have hsum_eq : altAdd hT a b + a = b + altMul hT a b := by
          rw [altMul_def]
          calc
            altAdd hT a b + a = (altAdd hT a b + a) + (b + b) := by rw [zmod2_add_self', add_zero]
            _ = b + (a + b + altAdd hT a b) := by abel
        have hlin_eq : altLinearPart hT (altAdd hT a b + a) = altLinearPart hT b := by
          rw [hsum_eq, hM_add, hM_mul, mul_one]
        rw [h1, h2, hlin_eq, map_add, altAdd_eq_linearPart_add]; abel
      intro π; constructor
      · rintro ⟨σ, hσ, rfl⟩
        have heq : altTrans hT (σ 0) = σ := (altTrans_eq_iff hT).mpr ⟨hσ, rfl⟩
        rw [← heq]; exact hconj (σ 0)
      · intro hc; rcases hc with ⟨σ, hσ, hσeq⟩
        have heq : altTrans hT (σ 0) = σ := (altTrans_eq_iff hT).mpr ⟨hσ, rfl⟩
        have hinv_eq : (affineToPerm (xorTrans a))⁻¹ = affineToPerm (xorTrans a) := by
          rw [← map_inv, xorTrans_inv]
        have hπ_eq : π = affineToPerm (xorTrans a) *
            affineToPerm (altTrans hT (σ 0)) * (affineToPerm (xorTrans a))⁻¹ := by
          calc
            π = (affineToPerm (xorTrans a))⁻¹ *
                  (affineToPerm (xorTrans a) * π * (affineToPerm (xorTrans a))⁻¹) *
                  affineToPerm (xorTrans a) := by group
            _ = affineToPerm (xorTrans a) *
                  affineToPerm (altTrans hT (σ 0)) * (affineToPerm (xorTrans a))⁻¹ := by
                rw [← hσeq, hinv_eq, heq]
        rw [hπ_eq]; exact hconj (σ 0)
    exact ⟨hfin_eq, hDual, hW_eq⟩

end DefiningMatrix

/-! ### Coordinate Formula for `·`, Error-Subspace Span, and Erratum 1 (`prop:info_prod`) -/

section ProductCoordinates

/-- Projection onto the last `d` coordinates `w ↦ (w_{n-d}, ..., w_{n-1})`. -/
def tailVec {n d : ℕ} (hd : d ≤ n) : Vec n →ₗ[ZMod 2] Vec d where
  toFun w k := w ⟨(n - d) + k.val, by omega⟩; map_add' _ _ := rfl; map_smul' _ _ := rfl

theorem tailVec_def {n d : ℕ} (hd : d ≤ n) :
    (tailVec hd : Vec n → Vec d) = fun w k ↦ w ⟨(n - d) + k.val, by omega⟩ := by rw [tailVec]; rfl

@[simp]
theorem tailVec_apply {n d : ℕ} (hd : d ≤ n) (w : Vec n) (k : Fin d) :
    tailVec hd w k = w ⟨(n - d) + k.val, by omega⟩ := by rw [tailVec_def]

theorem eq_of_mem_canonicalWeakKeySubspace_of_tailVec_eq {n d : ℕ} (hd : d ≤ n)
    {u v : Vec n} (hu : u ∈ canonicalWeakKeySubspace n d hd)
    (hv : v ∈ canonicalWeakKeySubspace n d hd) (htail : tailVec hd u = tailVec hd v) :
    u = v := by
  ext r; by_cases hr : r.val < n - d
  · rw [mem_canonicalWeakKeySubspace_iff.mp hu r hr, mem_canonicalWeakKeySubspace_iff.mp hv r hr]
  · have hr_eq : (⟨(n - d) + (r.val - (n - d)), by omega⟩ : Fin n) = r := by ext; dsimp; omega
    rw [← hr_eq]; exact congrFun htail ⟨r.val - (n - d), by omega⟩

/-- The `𝔽_2`-subspace of `Vec d` spanned by all entries `Θ i j` of `Θ`. -/
def definingSpan {n d : ℕ} (Θ : Matrix (Fin (n - d)) (Fin (n - d)) (Vec d)) :
    Submodule (ZMod 2) (Vec d) :=
  Submodule.span (ZMod 2) (Set.range fun p : Fin (n - d) × Fin (n - d) ↦ Θ p.1 p.2)

theorem definingSpan_def {n d : ℕ} (Θ : Matrix (Fin (n - d)) (Fin (n - d)) (Vec d)) :
    definingSpan Θ =
      Submodule.span (ZMod 2) (Set.range fun p : Fin (n - d) × Fin (n - d) ↦ Θ p.1 p.2) := by
  rw [definingSpan]

/-- Proposition `prop:info_prod` (bullet 3): under `HasCanonicalBlockForm`, `x · y` vanishes on
the first `n - d` coordinates. -/
theorem altMul_apply_lt_of_hasCanonicalBlockForm {n d : ℕ}
    {T : Subgroup (Vec n ≃ᵃ[ZMod 2] Vec n)}
    (hT : IsRegularElemAbelianTwoSubgroup T) (hd : d ≤ n)
    (hForm : HasCanonicalBlockForm hT hd) (x y : Vec n) {r : Fin n} (hr : r.val < n - d) :
    altMul hT x y r = 0 := by
  rcases hForm y with ⟨Ey, hEy⟩
  rw [altMul_eq_linearPart_add_self, Pi.add_apply, hEy, rowLinearEquiv_apply,
    canonicalBlockGL_val, vecMul_canonicalBlockMatrix_lt hd Ey x hr]
  exact zmod2_add_self' (x r)

theorem altMul_mem_canonicalWeakKeySubspace {n d : ℕ}
    {T : Subgroup (Vec n ≃ᵃ[ZMod 2] Vec n)}
    (hT : IsRegularElemAbelianTwoSubgroup T) (hd : d ≤ n)
    (hForm : HasCanonicalBlockForm hT hd) (x y : Vec n) :
    altMul hT x y ∈ canonicalWeakKeySubspace n d hd := by
  rw [mem_canonicalWeakKeySubspace_iff]
  exact fun r hr ↦ altMul_apply_lt_of_hasCanonicalBlockForm hT hd hForm x y hr

/-- Proposition `prop:info_prod` (bullet 3): coordinate formula for the last `d` entries of
`x · y` in terms of `definingMatrix hT hd` and `blockOfDefiningMatrix`. -/
theorem altMul_tailVec_eq {n d : ℕ} {T : Subgroup (Vec n ≃ᵃ[ZMod 2] Vec n)}
    (hT : IsRegularElemAbelianTwoSubgroup T) (hd : d ≤ n)
    (hForm : HasCanonicalBlockForm hT hd) (hDual : IsDualTranslationSubgroup hT)
    (x y : Vec n) (k : Fin d) :
    tailVec hd (altMul hT x y) k =
      ∑ j : Fin (n - d),
        x ⟨j.val, by omega⟩ * blockOfDefiningMatrix (definingMatrix hT hd) y j k := by
  rw [tailVec_apply, altMul_eq_linearPart_add_self, Pi.add_apply,
    altLinearPart_eq_rowLinearEquiv_blockOfDefiningMatrix hT hd hForm hDual y,
    rowLinearEquiv_apply, canonicalBlockGL_val, vecMul_canonicalBlockMatrix_tail,
    add_comm (x _), add_assoc, zmod2_add_self', add_zero]

theorem altMul_tailVec_sum_eq {n d : ℕ} {T : Subgroup (Vec n ≃ᵃ[ZMod 2] Vec n)}
    (hT : IsRegularElemAbelianTwoSubgroup T) (hd : d ≤ n)
    (hForm : HasCanonicalBlockForm hT hd) (hDual : IsDualTranslationSubgroup hT)
    (x y : Vec n) (k : Fin d) :
    tailVec hd (altMul hT x y) k =
      ∑ i : Fin (n - d), ∑ j : Fin (n - d),
        x ⟨j.val, by omega⟩ * y ⟨i.val, by omega⟩ * definingMatrix hT hd i j k := by
  rw [altMul_tailVec_eq hT hd hForm hDual]
  simp only [blockOfDefiningMatrix_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem altMul_stdBasis_head {n d : ℕ} {T : Subgroup (Vec n ≃ᵃ[ZMod 2] Vec n)}
    (hT : IsRegularElemAbelianTwoSubgroup T) (hd : d ≤ n)
    (_hForm : HasCanonicalBlockForm hT hd) (i j : Fin (n - d)) :
    tailVec hd (altMul hT (stdBasis n ⟨j.val, by omega⟩) (stdBasis n ⟨i.val, by omega⟩)) =
      definingMatrix hT hd i j := by
  ext k; rw [tailVec_apply, definingMatrix_eq_altMul_tail]

theorem altMul_stdBasis_eq_zero_of_ge {n d : ℕ} {T : Subgroup (Vec n ≃ᵃ[ZMod 2] Vec n)}
    (hT : IsRegularElemAbelianTwoSubgroup T) (hd : d ≤ n)
    (hForm : HasCanonicalBlockForm hT hd) {r s : Fin n}
    (hrs : n - d ≤ r.val ∨ n - d ≤ s.val) :
    altMul hT (stdBasis n r) (stdBasis n s) = 0 := by
  have hcan_weak := canonicalWeakKeySubspace_le_weakKeySubspace hT hd hForm
  rcases hrs with hr | hs
  · rw [altMul_comm, altMul_def,
      (mem_weakKeySubspace_iff hT).mp (hcan_weak (stdBasis_mem_canonicalWeakKeySubspace hd hr)) _]
    exact zmod2_add_self' _
  · rw [altMul_def,
      (mem_weakKeySubspace_iff hT).mp (hcan_weak (stdBasis_mem_canonicalWeakKeySubspace hd hs)) _]
    exact zmod2_add_self' _

/-- Proposition `prop:info_prod` (bullet 4, corrected): `span(U_∘)` consists of all vectors
`w ∈ canonicalWeakKeySubspace n d hd` whose last `d` coordinates lie in the `𝔽_2`-span of the
entries `b_{i, j}` of `Θ_∘`. -/
theorem mem_errorSubspace_iff_tailVec_mem_definingSpan {n d : ℕ}
    {T : Subgroup (Vec n ≃ᵃ[ZMod 2] Vec n)}
    (hT : IsRegularElemAbelianTwoSubgroup T) (hd : d ≤ n)
    (hForm : HasCanonicalBlockForm hT hd) (hDual : IsDualTranslationSubgroup hT)
    (w : Vec n) :
    w ∈ errorSubspace hT ↔
      w ∈ canonicalWeakKeySubspace n d hd ∧
      tailVec hd w ∈ definingSpan (definingMatrix hT hd) := by
  constructor
  · intro hw; rw [errorSubspace_def] at hw
    induction hw using Submodule.span_induction with
    | mem u hu =>
      rcases (mem_errorSet_iff hT).mp hu with ⟨x, y, rfl⟩
      refine ⟨altMul_mem_canonicalWeakKeySubspace hT hd hForm x y, ?_⟩
      have htail_eq : tailVec hd (altMul hT x y) = ∑ p : Fin (n - d) × Fin (n - d),
          (x ⟨p.2.val, by omega⟩ * y ⟨p.1.val, by omega⟩) •
            definingMatrix hT hd p.1 p.2 := by
        ext k; rw [altMul_tailVec_sum_eq hT hd hForm hDual, Fintype.sum_prod_type]
        simp [Finset.sum_apply]
      rw [htail_eq]
      exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
    | zero => exact ⟨Submodule.zero_mem _, by simp⟩
    | add u v _ _ ihu ihv =>
      exact ⟨Submodule.add_mem _ ihu.1 ihv.1,
        by rw [map_add]; exact Submodule.add_mem _ ihu.2 ihv.2⟩
    | smul c u _ ihu =>
      exact ⟨Submodule.smul_mem _ c ihu.1, by rw [map_smul]; exact Submodule.smul_mem _ c ihu.2⟩
  · rintro ⟨hw_can, hw_span⟩
    rw [definingSpan_def, Finsupp.mem_span_range_iff_exists_finsupp] at hw_span
    rcases hw_span with ⟨c, hc⟩
    let w' : Vec n := c.sum fun p coeff ↦
      coeff • altMul hT (stdBasis n ⟨p.2.val, by omega⟩) (stdBasis n ⟨p.1.val, by omega⟩)
    have hw'_mem : w' ∈ errorSubspace hT := by
      rw [errorSubspace_def]; exact Submodule.sum_mem _ fun p _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (altMul_mem_errorSet hT _ _))
    have hw'_can : w' ∈ canonicalWeakKeySubspace n d hd :=
      Submodule.sum_mem _ fun p _ ↦
        Submodule.smul_mem _ _ (altMul_mem_canonicalWeakKeySubspace hT hd hForm _ _)
    have hw'_tail : tailVec hd w' = tailVec hd w := by
      rw [← hc]; dsimp [w', Finsupp.sum]; rw [map_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [map_smul, altMul_stdBasis_head hT hd hForm]
    rw [eq_of_mem_canonicalWeakKeySubspace_of_tailVec_eq hd hw_can hw'_can hw'_tail.symm]
    exact hw'_mem

/-! ### Erratum 1: `U_∘ = span(U_∘)` for `n - d ≤ 3`, Counterexample for `n = 10, d = 6` -/

private lemma exists_alt_bilinear_solutions_fin3 (c01 c02 c12 : ZMod 2) :
    ∃ x0 x1 x2 y0 y1 y2 : ZMod 2,
      x0 * y1 + x1 * y0 = c01 ∧ x0 * y2 + x2 * y0 = c02 ∧ x1 * y2 + x2 * y1 = c12 := by
  rcases zmod2_cases c01 with rfl | rfl <;> rcases zmod2_cases c02 with rfl | rfl <;>
    rcases zmod2_cases c12 with rfl | rfl <;>
    first
    | exact ⟨0, 0, 0, 0, 0, 0, rfl, rfl, rfl⟩ | exact ⟨0, 1, 0, 0, 0, 1, rfl, rfl, rfl⟩
    | exact ⟨1, 0, 0, 0, 0, 1, rfl, rfl, rfl⟩ | exact ⟨0, 0, 1, 1, 1, 0, rfl, rfl, rfl⟩
    | exact ⟨1, 0, 0, 0, 1, 0, rfl, rfl, rfl⟩ | exact ⟨0, 1, 0, 1, 0, 1, rfl, rfl, rfl⟩
    | exact ⟨1, 0, 0, 0, 1, 1, rfl, rfl, rfl⟩ | exact ⟨1, 1, 0, 1, 0, 1, rfl, rfl, rfl⟩

private lemma sum_fin_eq_of_eq {m k : ℕ} (h : m = k) (f : Fin m → ZMod 2) :
    ∑ i : Fin m, f i = ∑ i : Fin k, f ⟨i.val, by omega⟩ := by subst h; rfl

/-- Erratum 1 (positive case): for `n - d ≤ 3`, every element of `span(U_∘)` is a single pure
product `x · y`, so `errorSet hT = (errorSubspace hT : Set (Vec n))`. -/
theorem errorSet_eq_errorSubspace_of_sub_le_three {n d : ℕ}
    {T : Subgroup (Vec n ≃ᵃ[ZMod 2] Vec n)}
    (hT : IsRegularElemAbelianTwoSubgroup T) (hd : d ≤ n) (hnd : n - d ≤ 3)
    (hForm : HasCanonicalBlockForm hT hd) (hDual : IsDualTranslationSubgroup hT) :
    errorSet hT = (errorSubspace hT : Set (Vec n)) := by
  ext w; rw [SetLike.mem_coe, mem_errorSubspace_iff_tailVec_mem_definingSpan hT hd hForm hDual]
  constructor
  · intro hw; exact (mem_errorSubspace_iff_tailVec_mem_definingSpan hT hd hForm hDual w).mp
      (by rw [errorSubspace_def]; exact Submodule.subset_span hw)
  · rintro ⟨hw_can, hw_span⟩
    rw [definingSpan_def, Finsupp.mem_span_range_iff_exists_finsupp] at hw_span
    rcases hw_span with ⟨c, hc⟩
    let b01 : Vec d := if h0 : 0 < n - d then
      if h1 : 1 < n - d then definingMatrix hT hd ⟨0, h0⟩ ⟨1, h1⟩ else 0 else 0
    let b02 : Vec d := if h0 : 0 < n - d then
      if h2 : 2 < n - d then definingMatrix hT hd ⟨0, h0⟩ ⟨2, h2⟩ else 0 else 0
    let b12 : Vec d := if h1 : 1 < n - d then
      if h2 : 2 < n - d then definingMatrix hT hd ⟨1, h1⟩ ⟨2, h2⟩ else 0 else 0
    have hentry : ∀ p : Fin (n - d) × Fin (n - d), ∃ a01 a02 a12 : ZMod 2,
        definingMatrix hT hd p.1 p.2 = a01 • b01 + a02 • b02 + a12 • b12 := by
      rintro ⟨i, j⟩
      have hi_lt : i.val < 3 := lt_of_lt_of_le i.isLt hnd
      have hj_lt : j.val < 3 := lt_of_lt_of_le j.isLt hnd
      by_cases hij : i = j
      · subst hij; exact ⟨0, 0, 0, by rw [definingMatrix_diag]; simp⟩
      · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
        interval_cases hi_v : i.val <;> interval_cases hj_v : j.val <;> try exact absurd rfl hne
        · have hb : b01 = definingMatrix hT hd ⟨0, by omega⟩ ⟨1, by omega⟩ := by
            dsimp [b01]; split_ifs <;> first | rfl | omega
          have hij_eq : definingMatrix hT hd i j =
              definingMatrix hT hd ⟨0, by omega⟩ ⟨1, by omega⟩ := by
            congr 1; · exact Fin.ext hi_v
            · exact Fin.ext hj_v
          exact ⟨1, 0, 0, by rw [hij_eq, hb]; simp⟩
        · have hb : b02 = definingMatrix hT hd ⟨0, by omega⟩ ⟨2, by omega⟩ := by
            dsimp [b02]; split_ifs <;> first | rfl | omega
          have hij_eq : definingMatrix hT hd i j =
              definingMatrix hT hd ⟨0, by omega⟩ ⟨2, by omega⟩ := by
            congr 1; · exact Fin.ext hi_v
            · exact Fin.ext hj_v
          exact ⟨0, 1, 0, by rw [hij_eq, hb]; simp⟩
        · have hb : b01 = definingMatrix hT hd ⟨0, by omega⟩ ⟨1, by omega⟩ := by
            dsimp [b01]; split_ifs <;> first | rfl | omega
          have hij_eq : definingMatrix hT hd i j =
              definingMatrix hT hd ⟨0, by omega⟩ ⟨1, by omega⟩ := by
            rw [definingMatrix_symm]; congr 1; · exact Fin.ext hj_v
            · exact Fin.ext hi_v
          exact ⟨1, 0, 0, by rw [hij_eq, hb]; simp⟩
        · have hb : b12 = definingMatrix hT hd ⟨1, by omega⟩ ⟨2, by omega⟩ := by
            dsimp [b12]; split_ifs <;> first | rfl | omega
          have hij_eq : definingMatrix hT hd i j =
              definingMatrix hT hd ⟨1, by omega⟩ ⟨2, by omega⟩ := by
            congr 1; · exact Fin.ext hi_v
            · exact Fin.ext hj_v
          exact ⟨0, 0, 1, by rw [hij_eq, hb]; simp⟩
        · have hb : b02 = definingMatrix hT hd ⟨0, by omega⟩ ⟨2, by omega⟩ := by
            dsimp [b02]; split_ifs <;> first | rfl | omega
          have hij_eq : definingMatrix hT hd i j =
              definingMatrix hT hd ⟨0, by omega⟩ ⟨2, by omega⟩ := by
            rw [definingMatrix_symm]; congr 1; · exact Fin.ext hj_v
            · exact Fin.ext hi_v
          exact ⟨0, 1, 0, by rw [hij_eq, hb]; simp⟩
        · have hb : b12 = definingMatrix hT hd ⟨1, by omega⟩ ⟨2, by omega⟩ := by
            dsimp [b12]; split_ifs <;> first | rfl | omega
          have hij_eq : definingMatrix hT hd i j =
              definingMatrix hT hd ⟨1, by omega⟩ ⟨2, by omega⟩ := by
            rw [definingMatrix_symm]; congr 1; · exact Fin.ext hj_v
            · exact Fin.ext hi_v
          exact ⟨0, 0, 1, by rw [hij_eq, hb]; simp⟩
    choose a01 a02 a12 ha_eq using hentry
    let c01 : ZMod 2 := c.sum fun p coeff ↦ coeff * a01 p
    let c02 : ZMod 2 := c.sum fun p coeff ↦ coeff * a02 p
    let c12 : ZMod 2 := c.sum fun p coeff ↦ coeff * a12 p
    have htail_comb : tailVec hd w = c01 • b01 + c02 • b02 + c12 • b12 := by
      rw [← hc]; dsimp [c01, c02, c12, Finsupp.sum]
      have hterm : ∀ p ∈ c.support, c p • definingMatrix hT hd p.1 p.2 =
          (c p * a01 p) • b01 + (c p * a02 p) • b02 + (c p * a12 p) • b12 := by
        intro p _; rw [ha_eq p, smul_add, smul_add, mul_smul, mul_smul, mul_smul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_smul, ← Finset.sum_smul, ← Finset.sum_smul]
    rcases exists_alt_bilinear_solutions_fin3 c01 c02 c12 with
      ⟨x0, x1, x2, y0, y1, y2, hxy01, hxy02, hxy12⟩
    let x : Vec n := fun r ↦
      if r.val = 0 then x0 else if r.val = 1 then x1 else if r.val = 2 then x2 else 0
    let y : Vec n := fun r ↦
      if r.val = 0 then y0 else if r.val = 1 then y1 else if r.val = 2 then y2 else 0
    rw [mem_errorSet_iff]
    refine ⟨x, y, eq_of_mem_canonicalWeakKeySubspace_of_tailVec_eq hd
      (altMul_mem_canonicalWeakKeySubspace hT hd hForm x y) hw_can ?_⟩
    rw [htail_comb]; ext k; rw [altMul_tailVec_sum_eq hT hd hForm hDual]
    have hcases : n - d = 0 ∨ n - d = 1 ∨ n - d = 2 ∨ n - d = 3 := by omega
    have hb_le1 : n - d ≤ 1 → b01 = 0 ∧ b02 = 0 ∧ b12 = 0 := fun h ↦
      ⟨by dsimp [b01]; split_ifs <;> first | rfl | omega,
       by dsimp [b02]; split_ifs <;> first | rfl | omega,
       by dsimp [b12]; split_ifs <;> first | rfl | omega⟩
    have hsum_ij : ∑ i : Fin (n - d), ∑ j : Fin (n - d),
          x ⟨j.val, by omega⟩ * y ⟨i.val, by omega⟩ * definingMatrix hT hd i j k =
        (x0 * y1 + x1 * y0) * b01 k + (x0 * y2 + x2 * y0) * b02 k +
        (x1 * y2 + x2 * y1) * b12 k := by
      rcases hcases with hnd0 | hnd1 | hnd2 | hnd3
      · have hemp : IsEmpty (Fin (n - d)) := ⟨fun i ↦ by have := i.isLt; omega⟩
        rcases hb_le1 (by omega) with ⟨hb01, hb02, hb12⟩
        rw [Fintype.sum_empty, hb01, hb02, hb12]; simp
      · rcases hb_le1 (by omega) with ⟨hb01, hb02, hb12⟩
        rw [sum_fin_eq_of_eq hnd1]; simp_rw [sum_fin_eq_of_eq hnd1]
        simp only [Fin.sum_univ_one, Fin.val_zero]; rw [definingMatrix_diag, hb01, hb02, hb12]; simp
      · rw [sum_fin_eq_of_eq hnd2]; simp_rw [sum_fin_eq_of_eq hnd2]
        simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
        rw [definingMatrix_diag, definingMatrix_diag]
        have hb01 : b01 k = definingMatrix hT hd ⟨0, by omega⟩ ⟨1, by omega⟩ k := by
          dsimp [b01]; split_ifs <;> first | rfl | omega
        have hb02 : b02 k = 0 := by dsimp [b02]; split_ifs <;> first | rfl | omega
        have hb12 : b12 k = 0 := by dsimp [b12]; split_ifs <;> first | rfl | omega
        have hx0 : x ⟨0, by omega⟩ = x0 := rfl; have hx1 : x ⟨1, by omega⟩ = x1 := rfl
        have hy0 : y ⟨0, by omega⟩ = y0 := rfl; have hy1 : y ⟨1, by omega⟩ = y1 := rfl
        rw [definingMatrix_symm hT hd ⟨1, by omega⟩ ⟨0, by omega⟩, hb01, hb02, hb12,
          hx0, hx1, hy0, hy1]; simp only [Pi.zero_apply]; ring
      · rw [sum_fin_eq_of_eq hnd3]; simp_rw [sum_fin_eq_of_eq hnd3]
        simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
        rw [definingMatrix_diag, definingMatrix_diag, definingMatrix_diag]
        have hb01 : b01 k = definingMatrix hT hd ⟨0, by omega⟩ ⟨1, by omega⟩ k := by
          dsimp [b01]; split_ifs <;> first | rfl | omega
        have hb02 : b02 k = definingMatrix hT hd ⟨0, by omega⟩ ⟨2, by omega⟩ k := by
          dsimp [b02]; split_ifs <;> first | rfl | omega
        have hb12 : b12 k = definingMatrix hT hd ⟨1, by omega⟩ ⟨2, by omega⟩ k := by
          dsimp [b12]; split_ifs <;> first | rfl | omega
        have hx0 : x ⟨0, by omega⟩ = x0 := rfl; have hx1 : x ⟨1, by omega⟩ = x1 := rfl
        have hx2 : x ⟨2, by omega⟩ = x2 := rfl; have hy0 : y ⟨0, by omega⟩ = y0 := rfl
        have hy1 : y ⟨1, by omega⟩ = y1 := rfl; have hy2 : y ⟨2, by omega⟩ = y2 := rfl
        rw [definingMatrix_symm hT hd ⟨1, by omega⟩ ⟨0, by omega⟩,
          definingMatrix_symm hT hd ⟨2, by omega⟩ ⟨0, by omega⟩,
          definingMatrix_symm hT hd ⟨2, by omega⟩ ⟨1, by omega⟩, hb01, hb02, hb12,
          hx0, hx1, hx2, hy0, hy1, hy2]; simp only [Pi.zero_apply]; ring
    rw [hsum_ij, hxy01, hxy02, hxy12]; simp

/-- Explicit $4 \times 4$ defining matrix over $\mathbb{F}_2^6$ (`n = 10, d = 6`, `n - d = 4`)
disproving $U_\circ = \mathrm{span}(U_\circ)$ in Proposition `prop:info_prod` (Erratum 1). -/
def erratum1Theta : Matrix (Fin 4) (Fin 4) (Vec 6) := Matrix.of fun i j ↦
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then stdBasis 6 0
  else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then stdBasis 6 1
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then stdBasis 6 2
  else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then stdBasis 6 3
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then stdBasis 6 4
  else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then stdBasis 6 5 else 0

theorem erratum1Theta_def : erratum1Theta = Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then stdBasis 6 0
    else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then stdBasis 6 1
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then stdBasis 6 2
    else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then stdBasis 6 3
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then stdBasis 6 4
    else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then stdBasis 6 5 else 0 := by rw [erratum1Theta]
/-- Diagonal entries of `erratum1Theta` vanish. -/
theorem erratum1Theta_diag (i : Fin 4) : erratum1Theta i i = 0 := by fin_cases i <;> decide
/-- `erratum1Theta` is symmetric. -/
theorem erratum1Theta_symm (i j : Fin 4) : erratum1Theta i j = erratum1Theta j i := by
  fin_cases i <;> fin_cases j <;> decide
/-- The columns of `erratum1Theta` are linearly independent over `ZMod 2`. -/
theorem erratum1Theta_indep :
    LinearIndependent (ZMod 2) (fun j i : Fin 4 ↦ erratum1Theta i j) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h10 := congrFun (congrFun hc 1) 0; have h24 := congrFun (congrFun hc 2) 4
  have h31 := congrFun (congrFun hc 3) 1; have h15 := congrFun (congrFun hc 1) 5
  simp only [Fin.sum_univ_four, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply] at h10 h24 h31 h15
  intro j; fin_cases j
  · simpa [erratum1Theta, stdBasis] using h10
  · simpa [erratum1Theta, stdBasis] using h24
  · simpa [erratum1Theta, stdBasis] using h31
  · simpa [erratum1Theta, stdBasis] using h15
/-- The witness vector `w = e_4 + e_5 ∈ Vec 10` with tail `stdBasis 6 0 + stdBasis 6 1`. -/
def erratum1Vec : Vec 10 := stdBasis 10 4 + stdBasis 10 5
theorem erratum1Vec_def : erratum1Vec = stdBasis 10 4 + stdBasis 10 5 := by rw [erratum1Vec]
/-- `erratum1Vec` lies in the canonical weak-key subspace `W_∘`. -/
theorem erratum1Vec_mem_canonicalWeakKeySubspace :
    erratum1Vec ∈ canonicalWeakKeySubspace 10 6 (by omega) := by
  rw [erratum1Vec_def]
  exact Submodule.add_mem _ (stdBasis_mem_canonicalWeakKeySubspace (by omega) (by decide))
    (stdBasis_mem_canonicalWeakKeySubspace (by omega) (by decide))
/-- The tail projection of `erratum1Vec` equals `stdBasis 6 0 + stdBasis 6 1`. -/
theorem tailVec_erratum1Vec :
    tailVec (by omega : 6 ≤ 10) erratum1Vec = stdBasis 6 0 + stdBasis 6 1 := by
  ext k; fin_cases k <;> decide
/-- `erratum1Vec` lies in `errorSubspace` (`span(U_∘)`) for `erratum1Theta`. -/
theorem erratum1Vec_mem_errorSubspace :
    erratum1Vec ∈ errorSubspace
      (isRegularElemAbelianTwoSubgroup_subgroupOfDefiningMatrix (by omega : 6 ≤ 10)
        erratum1Theta_diag erratum1Theta_symm erratum1Theta_indep) := by
  rw [mem_errorSubspace_iff_tailVec_mem_definingSpan _ (by omega : 6 ≤ 10)
    (hasCanonicalBlockForm_subgroupOfDefiningMatrix (by omega : 6 ≤ 10)
      erratum1Theta_diag erratum1Theta_symm erratum1Theta_indep)
    (isDualTranslationSubgroup_subgroupOfDefiningMatrix (by omega : 6 ≤ 10)
      erratum1Theta_diag erratum1Theta_symm erratum1Theta_indep)]
  refine ⟨erratum1Vec_mem_canonicalWeakKeySubspace, ?_⟩
  rw [tailVec_erratum1Vec, definingMatrix_subgroupOfDefiningMatrix,
    show stdBasis 6 0 = erratum1Theta 0 1 by decide,
    show stdBasis 6 1 = erratum1Theta 2 3 by decide]
  exact Submodule.add_mem _ (Submodule.subset_span ⟨(0, 1), rfl⟩)
    (Submodule.subset_span ⟨(2, 3), rfl⟩)
/-- Erratum 1 disproof (`n = 10, d = 6`): `erratum1Vec` lies in `errorSubspace` (`span(U_∘)`)
yet cannot be written as `x · y` for any `x, y : Vec 10`. -/
theorem erratum1Vec_not_mem_errorSet : ∀ x y : Vec 10,
    altMul (isRegularElemAbelianTwoSubgroup_subgroupOfDefiningMatrix (by omega : 6 ≤ 10)
      erratum1Theta_diag erratum1Theta_symm erratum1Theta_indep) x y ≠ erratum1Vec := by
  let hT₁ := isRegularElemAbelianTwoSubgroup_subgroupOfDefiningMatrix (by omega : 6 ≤ 10)
    erratum1Theta_diag erratum1Theta_symm erratum1Theta_indep
  intro x y hxy
  have htail := congrArg (tailVec (by omega : 6 ≤ 10)) hxy; rw [tailVec_erratum1Vec] at htail
  have hk : ∀ k : Fin 6, ∑ i : Fin 4, ∑ j : Fin 4,
      x ⟨j.val, by omega⟩ * y ⟨i.val, by omega⟩ * erratum1Theta i j k =
      (stdBasis 6 0 + stdBasis 6 1) k := by
    intro k; have h0 := congrFun htail k
    rw [altMul_tailVec_sum_eq hT₁ (by omega : 6 ≤ 10)
      (hasCanonicalBlockForm_subgroupOfDefiningMatrix (by omega : 6 ≤ 10)
        erratum1Theta_diag erratum1Theta_symm erratum1Theta_indep)
      (isDualTranslationSubgroup_subgroupOfDefiningMatrix (by omega : 6 ≤ 10)
        erratum1Theta_diag erratum1Theta_symm erratum1Theta_indep),
      definingMatrix_subgroupOfDefiningMatrix (by omega : 6 ≤ 10)
        erratum1Theta_diag erratum1Theta_symm erratum1Theta_indep] at h0; exact h0
  have heq0 := hk 0; have heq1 := hk 1; have heq2 := hk 2
  have heq3 := hk 3; have heq4 := hk 4; have heq5 := hk 5
  simp only [Fin.sum_univ_four, Pi.add_apply] at heq0 heq1 heq2 heq3 heq4 heq5
  have h01 : x 1 * y 0 + x 0 * y 1 = 1 := by simpa [erratum1Theta, stdBasis] using heq0
  have h23 : x 3 * y 2 + x 2 * y 3 = 1 := by simpa [erratum1Theta, stdBasis] using heq1
  have h02 : x 2 * y 0 + x 0 * y 2 = 0 := by simpa [erratum1Theta, stdBasis] using heq2
  have h03 : x 3 * y 0 + x 0 * y 3 = 0 := by simpa [erratum1Theta, stdBasis] using heq3
  have h12 : x 2 * y 1 + x 1 * y 2 = 0 := by simpa [erratum1Theta, stdBasis] using heq4
  have h13 : x 3 * y 1 + x 1 * y 3 = 0 := by simpa [erratum1Theta, stdBasis] using heq5
  have htwo : (2 : ZMod 2) = 0 := by decide
  have h1 : (1 : ZMod 2) * 1 + 0 * 0 + 0 * 0 = 0 := by
    calc (1 : ZMod 2) * 1 + 0 * 0 + 0 * 0 =
        (x 1 * y 0 + x 0 * y 1) * (x 3 * y 2 + x 2 * y 3) +
        (x 2 * y 0 + x 0 * y 2) * (x 3 * y 1 + x 1 * y 3) +
        (x 3 * y 0 + x 0 * y 3) * (x 2 * y 1 + x 1 * y 2) := by
          rw [h01, h23, h02, h13, h03, h12]
      _ = 2 * (x 0 * x 2 * y 1 * y 3 + x 0 * x 3 * y 1 * y 2 + x 1 * x 2 * y 0 * y 3 +
           x 1 * x 3 * y 0 * y 2 + x 0 * x 1 * y 2 * y 3 + x 2 * x 3 * y 0 * y 1) := by ring
      _ = 0 := by rw [htwo, zero_mul]
  exact absurd h1 (by decide)
end ProductCoordinates
end Papers.arxiv_2403_20059
