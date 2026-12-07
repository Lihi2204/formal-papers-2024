module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Renard, Michel Rigo, Markus A.
   Whiteland, "q-Parikh matrices and q-deformed binomial coefficients of words",
   arXiv:2402.05657, https://arxiv.org/abs/2402.05657, DOI:
   https://doi.org/10.1016/j.disc.2024.114381. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Papers.arxiv_2402_05657.SubwordWeights

/-!
# $q$-Parikh Matrices and Shift-Power Factorizations (`arXiv:2402.05657`)

This module formalizes under standard Lean axioms $q$-deformed Parikh matrices induced by a word $z$
over an alphabet $\alpha$ with decidable equality, following Renard, Rigo, and Whiteland
(*$q$-Parikh matrices and $q$-deformed binomial coefficients of words*, `arXiv:2402.05657`).

## Main declarations

- `Papers.arxiv_2402_05657.elemMatrixOver`, `Papers.arxiv_2402_05657.elemMatrix`,
  `Papers.arxiv_2402_05657.elemMatrixInt`: elementary matrices $\mathcal{M}_{d,j}$.
- `Papers.arxiv_2402_05657.parikhMatrixOver`, `Papers.arxiv_2402_05657.parikhMatrix`,
  `Papers.arxiv_2402_05657.parikhMatrixInt`,
  `Papers.arxiv_2402_05657.parikhMatrixOver_eq_listProd`,
  `Papers.arxiv_2402_05657.det_parikhMatrixInt`,
  `Papers.arxiv_2402_05657.isUnit_parikhMatrixInt`:
  $q$-Parikh matrices induced by $z$, list-product formula, unit determinant, and invertibility.
- `Papers.arxiv_2402_05657.parikhMatrix_exa_vfirst`: explicit $6 \times 6$ verification for
  $z = 12231$ and $w = 1212312$.
- `Papers.arxiv_2402_05657.parikhMatrixOver_apply_of_lt`,
  `Papers.arxiv_2402_05657.parikhMatrixOver_apply_diag`,
  `Papers.arxiv_2402_05657.parikhMatrixOver_apply_add`,
  `Papers.arxiv_2402_05657.parikhMatrixOver_apply_of_lt_idx`,
  `Papers.arxiv_2402_05657.parikhMatrix_apply_of_lt`,
  `Papers.arxiv_2402_05657.parikhMatrixInt_apply_of_lt`: entrywise characterization of
  $\mathcal{P}_z(w)$ for all words $z, w$.
- `Papers.arxiv_2402_05657.qWeightMatrix`, `Papers.arxiv_2402_05657.qBinomMatrix`,
  `Papers.arxiv_2402_05657.parikhMatrixOver_eq_hadamard`: Hadamard factorization
  $\mathcal{P}_z(w) = W_q \odot B_q(z, w)$.
- `Papers.arxiv_2402_05657.egeciogluMatrix`, `Papers.arxiv_2402_05657.egeciogluMatrixInt`,
  `Papers.arxiv_2402_05657.parikhMatrix_not_morphism`,
  `Papers.arxiv_2402_05657.parikhMatrix_injective`: Eğecioğlu specialization $\mathcal{E}_k$,
  non-morphism witness, and injectivity on words over the alphabet of $z$.
- `Papers.arxiv_2402_05657.powMatrixOver`, `Papers.arxiv_2402_05657.powMatrix`,
  `Papers.arxiv_2402_05657.powMatrixInt`, `Papers.arxiv_2402_05657.hMatrixOver`,
  `Papers.arxiv_2402_05657.hMatrix`, `Papers.arxiv_2402_05657.hMatrixInt`,
  `Papers.arxiv_2402_05657.hMatrixOver_cons`, `Papers.arxiv_2402_05657.hMatrixOver_eq_prod`,
  `Papers.arxiv_2402_05657.parikhMatrixOver_append`,
  `Papers.arxiv_2402_05657.hMatrixOver_append`:
  shift-power matrices $\mathrm{Pow}_z(k)$, shifted Hadamard matrices $H_{z,k}(u)$, and
  concatenation splitting formulas.

## Source correspondence

- `parikh.tex`:
  - Section 2 (Definition 2.1, lines 235–239):
    `elemMatrixOver`, `elemMatrix`, `elemMatrixInt`, `parikhMatrixOver`, `parikhMatrix`,
    `parikhMatrixInt`, `parikhMatrixOver_eq_listProd`.
  - Section 2 (Example 2.2, lines 241–286): `parikhMatrix_exa_vfirst`.
  - Section 2 (Theorem 2.3, lines 288–296):
    `parikhMatrixOver_apply_of_lt`, `parikhMatrixOver_apply_diag`,
    `parikhMatrixOver_apply_add`, `parikhMatrixOver_apply_of_lt_idx`,
    `parikhMatrix_apply_of_lt`, `parikhMatrixInt_apply_of_lt`.
  - Section 2 (Definition 2.6, Hadamard factorization, lines 338–346):
    `qWeightMatrix`, `qBinomMatrix`, `parikhMatrixOver_eq_hadamard`.
  - Section 2 (Definition 2.8, lines 353–355):
    `egeciogluMatrix`, `egeciogluMatrixInt`, `egeciogluMatrix_apply_of_lt`.
  - Section 2 (Remark 2.9, non-morphism and injectivity, lines 357–359):
    `parikhMatrix_not_morphism`, `parikhMatrix_injective`.
  - Section 3.2 (Definition 3.5 & Lemma 3.6, `Pow_z(k)`, `H_{z,k}(u)`, lines 779–852):
    `powMatrixOver`, `powMatrix`, `powMatrixInt`, `hMatrixOver`, `hMatrix`, `hMatrixInt`,
    `hMatrixOver_cons`, `hMatrixOver_eq_prod`, `parikhMatrixOver_append`, `parikhMatrix_append`,
    `parikhMatrixInt_append`, `hMatrixOver_append`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_05657

open scoped Matrix

section Helpers

private lemma listProd_finRange_cons {α R : Type*} [Monoid R] (a : α) (w' : List α)
    (f : Fin (a :: w').length → R) :
    ((List.finRange (a :: w').length).map f).prod =
      f 0 * ((List.finRange w'.length).map fun i : Fin w'.length ↦ f i.succ).prod := by
  change ((List.finRange (w'.length + 1)).map f).prod = _
  rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]; rfl

private lemma mul_diag_of_isUpperTriangular {n R : Type*} [Fintype n] [LinearOrder n] [Semiring R]
    {A B : Matrix n n R} (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) (i : n) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single i (fun k _ hki ↦ ?_) fun h ↦ absurd (Finset.mem_univ i) h
  rcases lt_or_gt_of_ne hki with hlt | hgt
  · rw [hA hlt, zero_mul]
  · rw [hB hgt, mul_zero]

private lemma drop_take_eq_cons {α : Type*} {z : List α} {i r : ℕ}
    (hr : 1 ≤ r) (hir : i + r ≤ z.length) :
    (z.drop i).take r = z[i] :: (z.drop (i + 1)).take (r - 1) := by
  have hi : i < z.length := by omega
  conv_lhs => rw [← List.cons_getElem_drop_succ (h := hi)]
  cases r with | zero => omega | succ m => rw [List.take_succ_cons]; simp

end Helpers

/-! ### Elementary matrices and $q$-Parikh matrices (`def:ourdef`) -/

section Elementary

variable {α : Type*} [DecidableEq α]

/-- Elementary upper triangular matrix $\mathcal{M}_{d,j}$ over a semiring $R$ induced by a word
$z$: $1$ on the diagonal, $q^j$ at $(i, i+1)$ whenever $i < |z|$ and $z_i = d$, and $0$
elsewhere. -/
def elemMatrixOver {R : Type*} [Semiring R] (q : R) (z : List α) (d : α) (j : ℕ) :
    Matrix (Fin (z.length + 1)) (Fin (z.length + 1)) R :=
  Matrix.of fun r c : Fin (z.length + 1) ↦
    if r = c then 1
    else if (c : ℕ) = (r : ℕ) + 1 ∧ z[(r : ℕ)]? = some d then q ^ j else 0

/-- Definitional unfolding of `elemMatrixOver`. -/
lemma elemMatrixOver_def {R : Type*} [Semiring R] (q : R) (z : List α) (d : α) (j : ℕ) :
    elemMatrixOver q z d j = Matrix.of fun r c : Fin (z.length + 1) ↦
      if r = c then 1
      else if (c : ℕ) = (r : ℕ) + 1 ∧ z[(r : ℕ)]? = some d then q ^ j else 0 := by rfl

@[simp, grind =] lemma elemMatrixOver_apply {R : Type*} [Semiring R]
    (q : R) (z : List α) (d : α) (j : ℕ) (r c : Fin (z.length + 1)) :
    elemMatrixOver q z d j r c = if r = c then 1
      else if (c : ℕ) = (r : ℕ) + 1 ∧ z[(r : ℕ)]? = some d then q ^ j else 0 := by rfl

/-- Diagonal entries of `elemMatrixOver` equal $1$. -/
lemma elemMatrixOver_diag {R : Type*} [Semiring R]
    (q : R) (z : List α) (d : α) (j : ℕ) (i : Fin (z.length + 1)) :
    elemMatrixOver q z d j i i = 1 := by simp

/-- Strictly subdiagonal entries of `elemMatrixOver` vanish. -/
lemma elemMatrixOver_of_lt {R : Type*} [Semiring R]
    (q : R) (z : List α) (d : α) (j : ℕ) {i k : Fin (z.length + 1)} (hik : k < i) :
    elemMatrixOver q z d j i k = 0 := by
  have hsucc : (k : ℕ) ≠ (i : ℕ) + 1 := by have : (k : ℕ) < (i : ℕ) := hik; omega
  simp [Fin.ne_of_gt hik, hsucc]

/-- Superdiagonal entry $(i, i+1)$ of `elemMatrixOver` equals $q^j$ when $z_i = d$. -/
lemma elemMatrixOver_succ_of_eq {R : Type*} [Semiring R]
    (q : R) (z : List α) (d : α) (j : ℕ) {i : ℕ} (hi : i < z.length) (hzi : z[i] = d) :
    elemMatrixOver q z d j ⟨i, Nat.lt_succ_of_lt hi⟩ ⟨i + 1, Nat.succ_lt_succ hi⟩ = q ^ j := by
  have hne : (⟨i, Nat.lt_succ_of_lt hi⟩ : Fin (z.length + 1)) ≠ ⟨i + 1, Nat.succ_lt_succ hi⟩ :=
    Fin.ne_of_val_ne (by simp)
  simp [hne, List.getElem?_eq_getElem hi, hzi]

/-- Superdiagonal entry $(i, i+1)$ of `elemMatrixOver` vanishes when $z_i \ne d$. -/
lemma elemMatrixOver_succ_of_ne {R : Type*} [Semiring R]
    (q : R) (z : List α) (d : α) (j : ℕ) {i : ℕ} (hi : i < z.length) (hzi : z[i] ≠ d) :
    elemMatrixOver q z d j ⟨i, Nat.lt_succ_of_lt hi⟩ ⟨i + 1, Nat.succ_lt_succ hi⟩ = 0 := by
  have hne : (⟨i, Nat.lt_succ_of_lt hi⟩ : Fin (z.length + 1)) ≠ ⟨i + 1, Nat.succ_lt_succ hi⟩ :=
    Fin.ne_of_val_ne (by simp)
  simp [hne, List.getElem?_eq_getElem hi, hzi]

/-- Every elementary matrix `elemMatrixOver q z d j` is upper triangular. -/
lemma isUpperTriangular_elemMatrixOver {R : Type*} [Semiring R]
    (q : R) (z : List α) (d : α) (j : ℕ) : (elemMatrixOver q z d j).IsUpperTriangular :=
  fun _ _ hik ↦ elemMatrixOver_of_lt q z d j hik

/-- Over a commutative ring $R$, every `elemMatrixOver q z d j` has determinant $1$. -/
lemma det_elemMatrixOver {R : Type*} [CommRing R] (q : R) (z : List α) (d : α) (j : ℕ) :
    (elemMatrixOver q z d j).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_elemMatrixOver q z d j)]; simp

/-- Ring homomorphisms map `elemMatrixOver q` to `elemMatrixOver (f q)`. -/
lemma elemMatrixOver_mapRingHom {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (q : R) (z : List α) (d : α) (j : ℕ) :
    (elemMatrixOver q z d j).map f = elemMatrixOver (f q) z d j := by
  ext r c; simp only [Matrix.map_apply, elemMatrixOver_apply]; split_ifs <;> simp

/-- Elementary matrix $\mathcal{M}_{d,j}$ over $\mathbb{N}[q]$. -/
noncomputable def elemMatrix (z : List α) (d : α) (j : ℕ) :
    Matrix (Fin (z.length + 1)) (Fin (z.length + 1)) (Polynomial ℕ) :=
  elemMatrixOver Polynomial.X z d j
/-- Definitional unfolding of `elemMatrix`. -/
lemma elemMatrix_def (z : List α) (d : α) (j : ℕ) :
    elemMatrix z d j = elemMatrixOver Polynomial.X z d j := by rfl
@[simp] lemma elemMatrix_apply (z : List α) (d : α) (j : ℕ) (r c : Fin (z.length + 1)) :
    elemMatrix z d j r c = if r = c then 1
      else if (c : ℕ) = (r : ℕ) + 1 ∧ z[(r : ℕ)]? = some d then Polynomial.X ^ j else 0 := by rfl

/-- Elementary matrix $\mathcal{M}_{d,j}$ over $\mathbb{Z}[q]$. -/
noncomputable def elemMatrixInt (z : List α) (d : α) (j : ℕ) :
    Matrix (Fin (z.length + 1)) (Fin (z.length + 1)) (Polynomial ℤ) :=
  elemMatrixOver Polynomial.X z d j
/-- Definitional unfolding of `elemMatrixInt`. -/
lemma elemMatrixInt_def (z : List α) (d : α) (j : ℕ) :
    elemMatrixInt z d j = elemMatrixOver Polynomial.X z d j := by rfl
@[simp] lemma elemMatrixInt_apply (z : List α) (d : α) (j : ℕ) (r c : Fin (z.length + 1)) :
    elemMatrixInt z d j r c = if r = c then 1
      else if (c : ℕ) = (r : ℕ) + 1 ∧ z[(r : ℕ)]? = some d then Polynomial.X ^ j else 0 := by rfl

/-- Casting coefficients from $\mathbb{N}[q]$ to $\mathbb{Z}[q]$ maps `elemMatrix` to
`elemMatrixInt`. -/
lemma elemMatrixInt_eq_map (z : List α) (d : α) (j : ℕ) :
    (elemMatrix z d j).map (Polynomial.mapRingHom (Nat.castRingHom ℤ)) = elemMatrixInt z d j := by
  rw [elemMatrix_def, elemMatrixInt_def, elemMatrixOver_mapRingHom]; simp

/-- Evaluating $\mathbb{N}[q]$ at $q \in R$ maps `elemMatrix` to `elemMatrixOver q`. -/
lemma elemMatrix_map_eval₂ {R : Type*} [Semiring R] (q : R) (z : List α) (d : α) (j : ℕ) :
    (elemMatrix z d j).map
        (Polynomial.eval₂RingHom' (Nat.castRingHom R) q fun n ↦ Nat.cast_commute n q) =
      elemMatrixOver q z d j := by
  rw [elemMatrix_def, elemMatrixOver_mapRingHom]; simp

private lemma elemMatrixOver_mul_apply {R : Type*} [Semiring R] (q : R) (z : List α) (a : α)
    (k : ℕ) (M : Matrix (Fin (z.length + 1)) (Fin (z.length + 1)) R) (i j : Fin (z.length + 1)) :
    (elemMatrixOver q z a k * M) i j = M i j +
      if h : (i : ℕ) < z.length then
        if z[(i : ℕ)] = a then q ^ k * M ⟨(i : ℕ) + 1, Nat.succ_lt_succ h⟩ j else 0
      else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : (i : ℕ) < z.length
  · let i1 : Fin (z.length + 1) := ⟨(i : ℕ) + 1, Nat.succ_lt_succ hi⟩
    have hii1 : i ≠ i1 := Fin.ne_of_val_ne (by dsimp [i1]; omega)
    have hrest : ∀ t ∈ (Finset.univ : Finset (Fin (z.length + 1))),
        t ∉ ({i, i1} : Finset (Fin (z.length + 1))) → elemMatrixOver q z a k i t * M t j = 0 := by
      intro t _ ht
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      have hne2 : (t : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ ht.2 (Fin.ext h)
      simp [elemMatrixOver_apply, Ne.symm ht.1, hne2]
    rw [← Finset.sum_subset (Finset.subset_univ {i, i1}) hrest, Finset.sum_pair hii1]
    simp only [hi, ↓reduceDIte, elemMatrixOver_diag, one_mul, elemMatrixOver_apply, hii1,
      ↓reduceIte, i1, List.getElem?_eq_getElem hi, Option.some.injEq, true_and]
    split_ifs <;> simp
  · have hrest : ∀ t ∈ (Finset.univ : Finset (Fin (z.length + 1))),
        t ≠ i → elemMatrixOver q z a k i t * M t j = 0 := by
      intro t _ ht
      have hne2 : (t : ℕ) ≠ (i : ℕ) + 1 := by have := t.isLt; omega
      simp [elemMatrixOver_apply, Ne.symm ht, hne2]
    rw [Finset.sum_eq_single i hrest fun h ↦ absurd (Finset.mem_univ i) h]; simp [hi]

/-- The $q$-Parikh matrix $\mathcal{P}_z(w)$ over a semiring $R$, defined recursively on
$w = w_\ell \cdots w_0$ by $\mathcal{P}_z(\varepsilon) = I$ and
$\mathcal{P}_z(a w') = \mathcal{M}_{a, |w'|} \mathcal{P}_z(w')$. -/
def parikhMatrixOver {R : Type*} [Semiring R] (q : R) (z w : List α) :
    Matrix (Fin (z.length + 1)) (Fin (z.length + 1)) R :=
  match w with
  | [] => 1
  | a :: w' => elemMatrixOver q z a w'.length * parikhMatrixOver q z w'

/-- Definitional unfolding of `parikhMatrixOver`. -/
lemma parikhMatrixOver_def {R : Type*} [Semiring R] (q : R) (z w : List α) :
    parikhMatrixOver q z w = match w with
      | [] => 1
      | a :: w' => elemMatrixOver q z a w'.length * parikhMatrixOver q z w' := by cases w <;> rfl

@[simp] lemma parikhMatrixOver_nil {R : Type*} [Semiring R] (q : R) (z : List α) :
    parikhMatrixOver q z [] = 1 := by rfl
@[simp] lemma parikhMatrixOver_cons {R : Type*} [Semiring R]
    (q : R) (z : List α) (a : α) (w : List α) :
    parikhMatrixOver q z (a :: w) = elemMatrixOver q z a w.length * parikhMatrixOver q z w := by rfl
/-- Singleton evaluation of `parikhMatrixOver`. -/
lemma parikhMatrixOver_singleton {R : Type*} [Semiring R] (q : R) (z : List α) (a : α) :
    parikhMatrixOver q z [a] = elemMatrixOver q z a 0 := by simp

/-- List-product formula for `parikhMatrixOver`:
$\mathcal{P}_z(w_\ell \cdots w_0) = \mathcal{M}_{w_\ell, \ell} \cdots \mathcal{M}_{w_0, 0}$. -/
theorem parikhMatrixOver_eq_listProd {R : Type*} [Semiring R] (q : R) (z w : List α) :
    parikhMatrixOver q z w =
      ((List.finRange w.length).map fun i : Fin w.length ↦
        elemMatrixOver q z w[i] (w.length - 1 - (i : ℕ))).prod := by
  induction w with
  | nil => simp
  | cons a w' ih =>
    rw [parikhMatrixOver_cons, ih, listProd_finRange_cons]; simp [Nat.sub_sub, add_comm]

/-- Every $q$-Parikh matrix `parikhMatrixOver q z w` is upper triangular. -/
lemma isUpperTriangular_parikhMatrixOver {R : Type*} [Semiring R] (q : R) (z w : List α) :
    (parikhMatrixOver q z w).IsUpperTriangular := by
  induction w with
  | nil => rw [parikhMatrixOver_nil]; exact Matrix.blockTriangular_one
  | cons a w' ih =>
    rw [parikhMatrixOver_cons]; exact (isUpperTriangular_elemMatrixOver q z a w'.length).mul ih

/-- All diagonal entries of `parikhMatrixOver q z w` equal $1$. -/
lemma parikhMatrixOver_diag {R : Type*} [Semiring R] (q : R) (z w : List α) :
    (parikhMatrixOver q z w).diag = 1 := by
  ext i; simp only [Matrix.diag_apply, Pi.one_apply]
  induction w with
  | nil => simp
  | cons a w' ih =>
    rw [parikhMatrixOver_cons,
      mul_diag_of_isUpperTriangular (isUpperTriangular_elemMatrixOver q z a w'.length)
        (isUpperTriangular_parikhMatrixOver q z w') i,
      elemMatrixOver_diag, ih, mul_one]

/-- Ring homomorphisms commute with `parikhMatrixOver` via `Matrix.map`. -/
lemma parikhMatrixOver_map {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (q : R) (z w : List α) :
    (parikhMatrixOver q z w).map f = parikhMatrixOver (f q) z w := by
  induction w with
  | nil =>
    rw [parikhMatrixOver_nil, parikhMatrixOver_nil]
    exact Matrix.map_one f (map_zero f) (map_one f)
  | cons a w' ih =>
    rw [parikhMatrixOver_cons, parikhMatrixOver_cons, Matrix.map_mul, elemMatrixOver_mapRingHom,
      ih]

/-- The $q$-Parikh matrix $\mathcal{P}_z(w)$ over $\mathbb{N}[q]$. -/
noncomputable def parikhMatrix (z w : List α) :
    Matrix (Fin (z.length + 1)) (Fin (z.length + 1)) (Polynomial ℕ) :=
  parikhMatrixOver Polynomial.X z w

/-- Definitional unfolding of `parikhMatrix`. -/
lemma parikhMatrix_def (z w : List α) : parikhMatrix z w = parikhMatrixOver Polynomial.X z w := by
  rfl

@[simp] lemma parikhMatrix_nil (z : List α) : parikhMatrix z [] = 1 := by rfl
@[simp] lemma parikhMatrix_cons (z : List α) (a : α) (w : List α) :
    parikhMatrix z (a :: w) = elemMatrix z a w.length * parikhMatrix z w := by rfl
/-- Singleton evaluation of `parikhMatrix`. -/
lemma parikhMatrix_singleton (z : List α) (a : α) :
    parikhMatrix z [a] = elemMatrix z a 0 := by simp

/-- The $q$-Parikh matrix $\mathcal{P}_z(w)$ over $\mathbb{Z}[q]$. -/
noncomputable def parikhMatrixInt (z w : List α) :
    Matrix (Fin (z.length + 1)) (Fin (z.length + 1)) (Polynomial ℤ) :=
  parikhMatrixOver Polynomial.X z w

/-- Definitional unfolding of `parikhMatrixInt`. -/
lemma parikhMatrixInt_def (z w : List α) :
    parikhMatrixInt z w = parikhMatrixOver Polynomial.X z w := by rfl

@[simp] lemma parikhMatrixInt_nil (z : List α) : parikhMatrixInt z [] = 1 := by rfl
@[simp] lemma parikhMatrixInt_cons (z : List α) (a : α) (w : List α) :
    parikhMatrixInt z (a :: w) = elemMatrixInt z a w.length * parikhMatrixInt z w := by rfl
/-- Singleton evaluation of `parikhMatrixInt`. -/
lemma parikhMatrixInt_singleton (z : List α) (a : α) :
    parikhMatrixInt z [a] = elemMatrixInt z a 0 := by simp

/-- Casting coefficients from $\mathbb{N}[q]$ to $\mathbb{Z}[q]$ maps `parikhMatrix` to
`parikhMatrixInt`. -/
lemma parikhMatrixInt_eq_map (z w : List α) :
    (parikhMatrix z w).map (Polynomial.mapRingHom (Nat.castRingHom ℤ)) = parikhMatrixInt z w := by
  rw [parikhMatrix_def, parikhMatrixInt_def, parikhMatrixOver_map]; simp

/-- Evaluating $\mathbb{N}[q]$ at $q \in R$ maps `parikhMatrix` to `parikhMatrixOver q`. -/
lemma parikhMatrix_map_eval₂ {R : Type*} [Semiring R] (q : R) (z w : List α) :
    (parikhMatrix z w).map
        (Polynomial.eval₂RingHom' (Nat.castRingHom R) q fun n ↦ Nat.cast_commute n q) =
      parikhMatrixOver q z w := by
  rw [parikhMatrix_def, parikhMatrixOver_map]; simp

/-- Over a commutative ring $R$, every `parikhMatrixOver q z w` has determinant $1$. -/
theorem det_parikhMatrixOver {R : Type*} [CommRing R] (q : R) (z w : List α) :
    (parikhMatrixOver q z w).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_parikhMatrixOver q z w)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simpa [Matrix.diag_apply] using congrFun (parikhMatrixOver_diag q z w) i

/-- Every $q$-Parikh matrix `parikhMatrixInt z w` over $\mathbb{Z}[q]$ has determinant $1$. -/
theorem det_parikhMatrixInt (z w : List α) : (parikhMatrixInt z w).det = 1 :=
  det_parikhMatrixOver Polynomial.X z w

/-- Every $q$-Parikh matrix `parikhMatrixInt z w` over $\mathbb{Z}[q]$ is a unit. -/
lemma isUnit_parikhMatrixInt (z w : List α) : IsUnit (parikhMatrixInt z w) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_parikhMatrixInt]; exact isUnit_one)

/-- Right inverse identity for `parikhMatrixInt z w`. -/
lemma parikhMatrixInt_mul_inv (z w : List α) : parikhMatrixInt z w * (parikhMatrixInt z w)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (by rw [det_parikhMatrixInt]; exact isUnit_one)

/-- Left inverse identity for `parikhMatrixInt z w`. -/
lemma inv_mul_parikhMatrixInt (z w : List α) : (parikhMatrixInt z w)⁻¹ * parikhMatrixInt z w = 1 :=
  Matrix.nonsing_inv_mul _ (by rw [det_parikhMatrixInt]; exact isUnit_one)

end Elementary

/-! ### Entry characterization (`thm:first`), Hadamard factorization, and `exa:vfirst` -/

/-- Upper-triangular weight matrix $W_q$ of size $(n+1) \times (n+1)$ with $1$ on the diagonal and
$q^{\mathsf{s}(j-i-1)}$ for $i < j$. -/
def qWeightMatrix {R : Type*} [Semiring R] (q : R) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j : Fin (n + 1) ↦
    if j < i then 0 else if i = j then 1 else q ^ triNat ((j : ℕ) - (i : ℕ) - 1)

/-- Definitional unfolding of `qWeightMatrix`. -/
lemma qWeightMatrix_def {R : Type*} [Semiring R] (q : R) (n : ℕ) :
    qWeightMatrix q n = Matrix.of fun i j : Fin (n + 1) ↦
      if j < i then 0 else if i = j then 1 else q ^ triNat ((j : ℕ) - (i : ℕ) - 1) := by rfl

@[simp, grind =] lemma qWeightMatrix_apply {R : Type*} [Semiring R] (q : R) (n : ℕ)
    (i j : Fin (n + 1)) :
    qWeightMatrix q n i j =
      if j < i then 0 else if i = j then 1 else q ^ triNat ((j : ℕ) - (i : ℕ) - 1) := by rfl

section EntryTheorem

variable {α : Type*} [DecidableEq α]

private lemma qBinomialEval_X (u v : List α) :
    qBinomialEval (Polynomial.X : Polynomial ℕ) u v = qBinomial u v := by
  rw [qBinomialEval_def]
  have hhom : Nat.castRingHom (Polynomial ℕ) = Polynomial.C := Subsingleton.elim _ _
  rw [hhom, Polynomial.eval₂_C_X]

private lemma qBinomialEval_X_int (u v : List α) :
    qBinomialEval (Polynomial.X : Polynomial ℤ) u v = qBinomialInt u v := by
  rw [qBinomialEval_def, qBinomialInt_def]
  have hhom : Nat.castRingHom (Polynomial ℤ) = Polynomial.C.comp (Nat.castRingHom ℤ) :=
    Subsingleton.elim _ _
  rw [hhom, ← Polynomial.eval₂_map, Polynomial.eval₂_C_X]

private lemma commute_qBinomialEval_pow {R : Type*} [Semiring R] (q : R) (u v : List α) (t : ℕ) :
    Commute (qBinomialEval q u v) (q ^ t) := by
  let φ : Polynomial ℕ →+* R :=
    Polynomial.eval₂RingHom' (Nat.castRingHom R) q fun n ↦ Nat.cast_commute n q
  rw [qBinomialEval_def]
  change Commute (φ (qBinomial u v)) (q ^ t)
  have h2 : φ (Polynomial.X ^ t) = q ^ t := by simp [φ]
  rw [← h2]
  exact (Commute.all (qBinomial u v) (Polynomial.X ^ t)).map φ

/-- Strictly subdiagonal entries of `parikhMatrixOver q z w` vanish. -/
theorem parikhMatrixOver_apply_of_lt {R : Type*} [Semiring R] (q : R) (z w : List α)
    {i j : Fin (z.length + 1)} (hij : j < i) : parikhMatrixOver q z w i j = 0 :=
  isUpperTriangular_parikhMatrixOver q z w hij

/-- Diagonal entries of `parikhMatrixOver q z w` equal $1$. -/
theorem parikhMatrixOver_apply_diag {R : Type*} [Semiring R] (q : R) (z w : List α)
    (i : Fin (z.length + 1)) : parikhMatrixOver q z w i i = 1 := by
  simpa [Matrix.diag_apply] using congrFun (parikhMatrixOver_diag q z w) i

/-- Strictly superdiagonal entries of `parikhMatrixOver q z w`, proved for
all words $z, w$ without requiring $z \ne \varepsilon$:
$(\mathcal{P}_z(w))_{i,i+r} = q^{\mathsf{s}(r-1)} \binom{w}{z_i \cdots z_{i+r-1}}_q$. -/
theorem parikhMatrixOver_apply_add {R : Type*} [Semiring R] (q : R) (z w : List α) {i r : ℕ}
    (hr : 1 ≤ r) (hir : i + r ≤ z.length) :
    parikhMatrixOver q z w ⟨i, by omega⟩ ⟨i + r, by omega⟩ =
      q ^ triNat (r - 1) * qBinomialEval q w ((z.drop i).take r) := by
  induction w generalizing i r with
  | nil =>
    rw [parikhMatrixOver_nil]
    have hne : (⟨i, by omega⟩ : Fin (z.length + 1)) ≠ ⟨i + r, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    have hlen : ((z.drop i).take r).length = r := by
      simp [List.length_take, List.length_drop]; omega
    have h0 := qBinomialEval_eq_zero_of_length_lt q (u := []) (v := (z.drop i).take r)
      (by rw [List.length_nil, hlen]; exact hr)
    rw [Matrix.one_apply_ne hne, h0, mul_zero]
  | cons a w' ih =>
    have hi : i < z.length := by omega
    rw [parikhMatrixOver_cons, elemMatrixOver_mul_apply]; simp only [hi, ↓reduceDIte]
    rw [ih hr hir, drop_take_eq_cons hr hir]
    by_cases hza : z[i] = a
    · simp only [hza, ↓reduceIte]; rw [qBinomialEval_cons_cons]; simp only [↓reduceIte, mul_add]
      have hlen_tail : ((z.drop (i + 1)).take (r - 1)).length = r - 1 := by
        simp [List.length_take, List.length_drop]; omega
      rcases eq_or_lt_of_le hr with rfl | hr2
      · rw [show (⟨i + 1, Nat.succ_lt_succ hi⟩ : Fin (z.length + 1)) = ⟨i + 1, by omega⟩ from rfl,
          parikhMatrixOver_apply_diag]; simp
      · have hsub := ih (by omega : 1 ≤ r - 1) (by omega : (i + 1) + (r - 1) ≤ z.length)
        have hidx2 : (⟨(i + 1) + (r - 1), by omega⟩ : Fin (z.length + 1)) = ⟨i + r, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [show (⟨i + 1, Nat.succ_lt_succ hi⟩ : Fin (z.length + 1)) = ⟨i + 1, by omega⟩ from rfl,
          ← hidx2, hsub, hlen_tail]
        congr 1
        by_cases hw : w'.length < r - 1
        · rw [qBinomialEval_eq_zero_of_length_lt q (u := w') (by rw [hlen_tail]; exact hw)]; simp
        · have hexp : w'.length + triNat (r - 1 - 1) = triNat (r - 1) + (w'.length - (r - 1)) := by
            have htri := triNat_sub_one_add (r - 1); omega
          rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, hexp]
    · simp only [hza, ↓reduceIte, add_zero]
      rw [qBinomialEval_cons_cons]; simp [Ne.symm hza]

/-- Upper-triangular entry formula for `parikhMatrixOver q z w` indexed by `i < j`. -/
theorem parikhMatrixOver_apply_of_lt_idx {R : Type*} [Semiring R] (q : R) (z w : List α)
    {i j : Fin (z.length + 1)} (hij : i < j) :
    parikhMatrixOver q z w i j =
      q ^ triNat ((j : ℕ) - (i : ℕ) - 1) *
        qBinomialEval q w ((z.drop (i : ℕ)).take ((j : ℕ) - (i : ℕ))) := by
  have hij_nat : (i : ℕ) < (j : ℕ) := hij
  have hj_lt : (j : ℕ) < z.length + 1 := j.isLt
  have h := parikhMatrixOver_apply_add q z w (by omega : 1 ≤ (j : ℕ) - (i : ℕ))
    (by omega : (i : ℕ) + ((j : ℕ) - (i : ℕ)) ≤ z.length)
  have hi_eq : (⟨(i : ℕ), by omega⟩ : Fin (z.length + 1)) = i := Fin.ext rfl
  have hj_eq : (⟨(i : ℕ) + ((j : ℕ) - (i : ℕ)), by omega⟩ : Fin (z.length + 1)) = j :=
    Fin.ext (by dsimp; omega)
  rwa [hi_eq, hj_eq] at h

/-- Upper-triangular entry formula for `parikhMatrix z w` in $\mathbb{N}[q]$. -/
theorem parikhMatrix_apply_of_lt (z w : List α) {i j : Fin (z.length + 1)} (hij : i < j) :
    parikhMatrix z w i j =
      Polynomial.X ^ triNat ((j : ℕ) - (i : ℕ) - 1) *
        qBinomial w ((z.drop (i : ℕ)).take ((j : ℕ) - (i : ℕ))) := by
  rw [parikhMatrix_def, parikhMatrixOver_apply_of_lt_idx _ _ _ hij, qBinomialEval_X]

/-- Upper-triangular entry formula for `parikhMatrixInt z w` in $\mathbb{Z}[q]$. -/
theorem parikhMatrixInt_apply_of_lt (z w : List α) {i j : Fin (z.length + 1)} (hij : i < j) :
    parikhMatrixInt z w i j =
      Polynomial.X ^ triNat ((j : ℕ) - (i : ℕ) - 1) *
        qBinomialInt w ((z.drop (i : ℕ)).take ((j : ℕ) - (i : ℕ))) := by
  rw [parikhMatrixInt_def, parikhMatrixOver_apply_of_lt_idx _ _ _ hij, qBinomialEval_X_int]

private lemma parikhMatrix_exa_entry {i j : Fin 6} (hij : i < j) :
    parikhMatrix ([1, 2, 2, 3, 1] : List ℕ) ([1, 2, 1, 2, 3, 1, 2] : List ℕ) i j =
      Polynomial.X ^ triNat ((j : ℕ) - (i : ℕ) - 1) *
        qBinomial ([1, 2, 1, 2, 3, 1, 2] : List ℕ)
          ((([1, 2, 2, 3, 1] : List ℕ).drop (i : ℕ)).take ((j : ℕ) - (i : ℕ))) :=
  parikhMatrix_apply_of_lt _ _ hij

/-- Concrete verification of the $6 \times 6$ benchmark matrix: for $z = 12231$ and $w = 1212312$,
`parikhMatrix z w` equals the explicit $6 \times 6$ polynomial matrix. -/
theorem parikhMatrix_exa_vfirst :
    parikhMatrix ([1, 2, 2, 3, 1] : List ℕ) ([1, 2, 1, 2, 3, 1, 2] : List ℕ) =
      Matrix.of fun i j : Fin 6 ↦
        match (i : ℕ), (j : ℕ) with
        | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => 1
        | 0, 1 => Polynomial.X ^ 6 + Polynomial.X ^ 4 + Polynomial.X
        | 0, 2 => Polynomial.X ^ 11 + Polynomial.X ^ 9 + Polynomial.X ^ 7 +
            Polynomial.X ^ 6 + Polynomial.X ^ 4 + Polynomial.X
        | 0, 3 => Polynomial.X ^ 14 + Polynomial.X ^ 11 + Polynomial.X ^ 9 + Polynomial.X ^ 7
        | 0, 4 => Polynomial.X ^ 16 | 0, 5 => Polynomial.X ^ 17
        | 1, 2 => Polynomial.X ^ 5 + Polynomial.X ^ 3 + 1
        | 1, 3 => Polynomial.X ^ 8 + Polynomial.X ^ 5 + Polynomial.X ^ 3
        | 1, 4 => Polynomial.X ^ 10 | 1, 5 => Polynomial.X ^ 11
        | 2, 3 => Polynomial.X ^ 5 + Polynomial.X ^ 3 + 1
        | 2, 4 => Polynomial.X ^ 7 + Polynomial.X ^ 5 | 2, 5 => Polynomial.X ^ 8 + Polynomial.X ^ 6
        | 3, 4 => Polynomial.X ^ 2 | 3, 5 => Polynomial.X ^ 3
        | 4, 5 => Polynomial.X ^ 6 + Polynomial.X ^ 4 + Polynomial.X
        | _, _ => 0 := by
  refine Matrix.ext fun i j ↦ ?_
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [parikhMatrix_exa_entry hij]
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd hij (by decide)
        | (simp only [Nat.reduceSub, Nat.reduceAdd, List.drop_zero, List.drop_succ_cons,
             List.take_zero, List.take_succ_cons, triNat_def, Nat.mul_one, Nat.reduceMul,
             Nat.reduceDiv, pow_zero, one_mul, qBinomial_cons_cons, qBinomial_nil_right,
             qBinomial_nil_cons]
           norm_num [qBinomial_cons_cons]; first | done | ring)
  · rw [parikhMatrix_def, parikhMatrixOver_apply_diag]; fin_cases i <;> rfl
  · rw [parikhMatrix_def, parikhMatrixOver_apply_of_lt _ _ _ hij]
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl

/-- Upper-triangular $q$-binomial matrix $B_q(z, w)$ of size $(|z|+1) \times (|z|+1)$ with $1$ on
the diagonal and $\binom{w}{z_i \cdots z_{j-1}}_q$ evaluated at $q$ for $i < j$. -/
noncomputable def qBinomMatrix {R : Type*} [Semiring R] (q : R) (z w : List α) :
    Matrix (Fin (z.length + 1)) (Fin (z.length + 1)) R :=
  Matrix.of fun i j : Fin (z.length + 1) ↦
    if j < i then 0 else if i = j then 1
    else qBinomialEval q w ((z.drop (i : ℕ)).take ((j : ℕ) - (i : ℕ)))
/-- Definitional unfolding of `qBinomMatrix`. -/
lemma qBinomMatrix_def {R : Type*} [Semiring R] (q : R) (z w : List α) :
    qBinomMatrix q z w = Matrix.of fun i j : Fin (z.length + 1) ↦
      if j < i then 0 else if i = j then 1
      else qBinomialEval q w ((z.drop (i : ℕ)).take ((j : ℕ) - (i : ℕ))) := by rfl
@[simp, grind =] lemma qBinomMatrix_apply {R : Type*} [Semiring R] (q : R) (z w : List α)
    (i j : Fin (z.length + 1)) :
    qBinomMatrix q z w i j = if j < i then 0 else if i = j then 1
      else qBinomialEval q w ((z.drop (i : ℕ)).take ((j : ℕ) - (i : ℕ))) := by rfl

/-- Hadamard factorization of the $q$-Parikh matrix:
$\mathcal{P}_z(w) = W_q \odot B_q(z, w)$. -/
theorem parikhMatrixOver_eq_hadamard {R : Type*} [Semiring R] (q : R) (z w : List α) :
    parikhMatrixOver q z w = qWeightMatrix q z.length ⊙ qBinomMatrix q z w := by
  ext i j; rw [Matrix.hadamard_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [parikhMatrixOver_apply_of_lt_idx q z w hij, not_lt.mpr hij.le, hij.ne]
  · simp [parikhMatrixOver_apply_diag]
  · simp [parikhMatrixOver_apply_of_lt q z w hij, hij]

end EntryTheorem

/-! ### Eğecioğlu specialization (`def:Ek`), non-morphism witness, and injectivity -/

section EgeciogluAndInjectivity

/-- Eğecioğlu's $q$-Parikh matrix $\mathcal{E}_k(w)$ over $\mathbb{N}[q]$, obtained by taking
$z = 0, 1, \dots, k - 1$ (`List.finRange k`). -/
noncomputable def egeciogluMatrix (k : ℕ) (w : List (Fin k)) :
    Matrix (Fin ((List.finRange k).length + 1)) (Fin ((List.finRange k).length + 1))
      (Polynomial ℕ) :=
  parikhMatrix (List.finRange k) w
/-- Definitional unfolding of `egeciogluMatrix`. -/
lemma egeciogluMatrix_def (k : ℕ) (w : List (Fin k)) :
    egeciogluMatrix k w = parikhMatrix (List.finRange k) w := by rfl

/-- Eğecioğlu's $q$-Parikh matrix $\mathcal{E}_k(w)$ over $\mathbb{Z}[q]$. -/
noncomputable def egeciogluMatrixInt (k : ℕ) (w : List (Fin k)) :
    Matrix (Fin ((List.finRange k).length + 1)) (Fin ((List.finRange k).length + 1))
      (Polynomial ℤ) :=
  parikhMatrixInt (List.finRange k) w
/-- Definitional unfolding of `egeciogluMatrixInt`. -/
lemma egeciogluMatrixInt_def (k : ℕ) (w : List (Fin k)) :
    egeciogluMatrixInt k w = parikhMatrixInt (List.finRange k) w := by rfl

/-- Upper-triangular entry formula for Eğecioğlu's matrix `egeciogluMatrix k w`. -/
theorem egeciogluMatrix_apply_of_lt (k : ℕ) (w : List (Fin k))
    {i j : Fin ((List.finRange k).length + 1)} (hij : i < j) :
    egeciogluMatrix k w i j =
      Polynomial.X ^ triNat ((j : ℕ) - (i : ℕ) - 1) *
        qBinomial w (((List.finRange k).drop (i : ℕ)).take ((j : ℕ) - (i : ℕ))) := by
  rw [egeciogluMatrix_def]; exact parikhMatrix_apply_of_lt (List.finRange k) w hij

private lemma parikhMatrix_bool_entry (w : List Bool) {i j : Fin 3} (hij : i < j) :
    parikhMatrix [false, true] w i j =
      Polynomial.X ^ triNat ((j : ℕ) - (i : ℕ) - 1) *
        qBinomial w (([false, true].drop (i : ℕ)).take ((j : ℕ) - (i : ℕ))) :=
  parikhMatrix_apply_of_lt _ _ hij

private lemma parikhMatrix_bool_diag (w : List Bool) (i : Fin 3) :
    parikhMatrix [false, true] w i i = 1 :=
  parikhMatrixOver_apply_diag Polynomial.X [false, true] w i

/-- The map $w \mapsto \mathcal{P}_z(w)$ is not a monoid homomorphism in general:
$\mathcal{P}_{12}(12) \cdot \mathcal{P}_{12}(2) \ne \mathcal{P}_{12}(1) \cdot
\mathcal{P}_{12}(22)$. -/
theorem parikhMatrix_not_morphism :
    parikhMatrix [false, true] [false, true] * parikhMatrix [false, true] [true] ≠
      parikhMatrix [false, true] [false] * parikhMatrix [false, true] [true, true] := by
  intro h
  have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) (Polynomial ℕ) ↦ (M 0 2).coeff 0) h
  have hL : ((parikhMatrix [false, true] [false, true] *
      parikhMatrix [false, true] [true]) (0 : Fin 3) (2 : Fin 3)).coeff 0 = 0 := by
    change (∑ k : Fin 3, parikhMatrix [false, true] [false, true] 0 k *
        parikhMatrix [false, true] [true] k 2).coeff 0 = 0
    rw [Fin.sum_univ_three, parikhMatrix_bool_diag, parikhMatrix_bool_diag,
      parikhMatrix_bool_entry _ (by decide : (0 : Fin 3) < 1),
      parikhMatrix_bool_entry _ (by decide : (0 : Fin 3) < 2),
      parikhMatrix_bool_entry _ (by decide : (1 : Fin 3) < 2),
      parikhMatrix_bool_entry _ (by decide : (0 : Fin 3) < 2)]
    simp [triNat_def, qBinomial_cons_cons]
  have hR : ((parikhMatrix [false, true] [false] *
      parikhMatrix [false, true] [true, true]) (0 : Fin 3) (2 : Fin 3)).coeff 0 = 1 := by
    change (∑ k : Fin 3, parikhMatrix [false, true] [false] 0 k *
        parikhMatrix [false, true] [true, true] k 2).coeff 0 = 1
    rw [Fin.sum_univ_three, parikhMatrix_bool_diag, parikhMatrix_bool_diag,
      parikhMatrix_bool_entry _ (by decide : (0 : Fin 3) < 1),
      parikhMatrix_bool_entry _ (by decide : (0 : Fin 3) < 2),
      parikhMatrix_bool_entry _ (by decide : (1 : Fin 3) < 2),
      parikhMatrix_bool_entry _ (by decide : (0 : Fin 3) < 2)]
    simp [qBinomial_cons_cons, add_comm]
  rw [hL, hR] at h02
  exact absurd h02 (by decide)

private lemma single_qBinomial_eq_of_parikhMatrix_eq {α : Type*} [DecidableEq α]
    {z w₁ w₂ : List α} (h : parikhMatrix z w₁ = parikhMatrix z w₂) {a : α} (ha : a ∈ z) :
    qBinomial w₁ [a] = qBinomial w₂ [a] := by
  obtain ⟨i, hi, hzi⟩ := List.mem_iff_getElem.mp ha
  let i₀ : Fin (z.length + 1) := ⟨i, Nat.lt_succ_of_lt hi⟩
  let i₁ : Fin (z.length + 1) := ⟨i + 1, Nat.succ_lt_succ hi⟩
  have heq := congrArg (fun M ↦ M i₀ i₁) h
  rw [parikhMatrix_apply_of_lt z w₁ (Fin.lt_def.mpr (by dsimp [i₀, i₁]; omega)),
    parikhMatrix_apply_of_lt z w₂ (Fin.lt_def.mpr (by dsimp [i₀, i₁]; omega))] at heq
  have hdt : (z.drop i).take 1 = [a] := by
    rw [drop_take_eq_cons (le_refl 1) (by omega), hzi]; simp
  simpa [i₀, i₁, hdt] using heq

private lemma length_le_of_forall_single_qBinomial_eq {α : Type*} [DecidableEq α]
    {z w₁ w₂ : List α} (hw₁ : ∀ a ∈ w₁, a ∈ z)
    (hsing : ∀ a ∈ z, qBinomial w₁ [a] = qBinomial w₂ [a]) : w₁.length ≤ w₂.length := by
  cases hw1 : w₁ with
  | nil => simp
  | cons a t =>
    have hc1 : (qBinomial (a :: t) [a]).coeff t.length ≠ 0 :=
      (coeff_qBinomial_single_ne_zero_iff (a :: t) a t.length).mpr ⟨by simp, by simp⟩
    have hc2 : (qBinomial w₂ [a]).coeff t.length ≠ 0 := by
      rwa [← hsing a (hw₁ a (by simp [hw1])), hw1]
    obtain ⟨hk2, _⟩ := (coeff_qBinomial_single_ne_zero_iff w₂ a t.length).mp hc2
    simp only [List.length_cons]; omega

/-- Injectivity of `parikhMatrix z` on words over the alphabet of $z$: the second superdiagonal
of $\mathcal{P}_z(w)$ records every letter occurrence and position in $w$. -/
theorem parikhMatrix_injective {α : Type*} [DecidableEq α] {z w₁ w₂ : List α}
    (hw₁ : ∀ a ∈ w₁, a ∈ z) (hw₂ : ∀ a ∈ w₂, a ∈ z)
    (h : parikhMatrix z w₁ = parikhMatrix z w₂) : w₁ = w₂ := by
  have hsing : ∀ a ∈ z, qBinomial w₁ [a] = qBinomial w₂ [a] := fun a ha ↦
    single_qBinomial_eq_of_parikhMatrix_eq h ha
  have hlen : w₁.length = w₂.length :=
    le_antisymm (length_le_of_forall_single_qBinomial_eq hw₁ hsing)
      (length_le_of_forall_single_qBinomial_eq hw₂ fun a ha ↦ (hsing a ha).symm)
  refine List.ext_getElem hlen fun m hm₁ hm₂ ↦ ?_
  let a := w₁[m]
  let k := w₁.length - 1 - m
  have hidx₁ : w₁.length - 1 - k = m := by dsimp [k]; omega
  have hc1 : (qBinomial w₁ [a]).coeff k ≠ 0 :=
    (coeff_qBinomial_single_ne_zero_iff w₁ a k).mpr ⟨by dsimp [k]; omega, by simp [hidx₁, a]⟩
  have hc2 : (qBinomial w₂ [a]).coeff k ≠ 0 := by
    rwa [← hsing a (hw₁ a (List.getElem_mem hm₁))]
  obtain ⟨_, hget₂⟩ := (coeff_qBinomial_single_ne_zero_iff w₂ a k).mp hc2
  have hidx₂ : w₂.length - 1 - k = m := by dsimp [k]; omega
  change a = w₂[m]; rw [← hget₂]; simp only [hidx₂]

/-- Injectivity of `parikhMatrixInt z` on words over the alphabet of $z$. -/
theorem parikhMatrixInt_injective {α : Type*} [DecidableEq α] {z w₁ w₂ : List α}
    (hw₁ : ∀ a ∈ w₁, a ∈ z) (hw₂ : ∀ a ∈ w₂, a ∈ z)
    (h : parikhMatrixInt z w₁ = parikhMatrixInt z w₂) : w₁ = w₂ := by
  apply parikhMatrix_injective hw₁ hw₂
  rw [← parikhMatrixInt_eq_map z w₁, ← parikhMatrixInt_eq_map z w₂] at h
  exact Matrix.map_injective (Polynomial.map_injective _ Nat.cast_injective) h

end EgeciogluAndInjectivity

/-! ### Shift-power matrices `Pow_z(k)`, `H_{z,k}(u)`, and `lemma:Hmatrix` -/

section ShiftPower

/-- Shift-power upper triangular matrix $\mathrm{Pow}_z(k)$ of size $(n+1) \times (n+1)$ over a
semiring $R$, with $1$ on the diagonal and $q^{(j-i)k}$ for $i < j$. -/
def powMatrixOver {R : Type*} [Semiring R] (q : R) (n k : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j : Fin (n + 1) ↦
    if j < i then 0 else if i = j then 1 else q ^ (((j : ℕ) - (i : ℕ)) * k)

/-- Definitional unfolding of `powMatrixOver`. -/
lemma powMatrixOver_def {R : Type*} [Semiring R] (q : R) (n k : ℕ) :
    powMatrixOver q n k = Matrix.of fun i j : Fin (n + 1) ↦
      if j < i then 0 else if i = j then 1 else q ^ (((j : ℕ) - (i : ℕ)) * k) := by rfl

@[simp, grind =] lemma powMatrixOver_apply {R : Type*} [Semiring R] (q : R) (n k : ℕ)
    (i j : Fin (n + 1)) :
    powMatrixOver q n k i j =
      if j < i then 0 else if i = j then 1 else q ^ (((j : ℕ) - (i : ℕ)) * k) := by rfl

/-- Diagonal entries of `powMatrixOver` equal $1$. -/
lemma powMatrixOver_diag {R : Type*} [Semiring R] (q : R) (n k : ℕ) (i : Fin (n + 1)) :
    powMatrixOver q n k i i = 1 := by simp

/-- Strictly subdiagonal entries of `powMatrixOver` vanish. -/
lemma powMatrixOver_of_lt {R : Type*} [Semiring R] (q : R) (n k : ℕ)
    {i j : Fin (n + 1)} (hij : j < i) : powMatrixOver q n k i j = 0 := by simp [hij]

/-- Every `powMatrixOver q n k` is upper triangular. -/
lemma isUpperTriangular_powMatrixOver {R : Type*} [Semiring R] (q : R) (n k : ℕ) :
    (powMatrixOver q n k).IsUpperTriangular := fun _ _ hij ↦ powMatrixOver_of_lt q n k hij

/-- When the shift $k = 0$, `powMatrixOver q n 0` is the upper-triangular all-ones matrix. -/
@[simp] lemma powMatrixOver_zero {R : Type*} [Semiring R] (q : R) (n : ℕ) :
    powMatrixOver q n 0 = Matrix.of fun i j : Fin (n + 1) ↦ if i ≤ j then 1 else 0 := by
  ext i j; rcases lt_trichotomy i j with hij | rfl | hij
  · simp [hij.le, not_lt.mpr hij.le, hij.ne]
  · simp
  · simp [hij]

/-- Ring homomorphisms map `powMatrixOver q` to `powMatrixOver (f q)`. -/
lemma powMatrixOver_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (q : R) (n k : ℕ) :
    (powMatrixOver q n k).map f = powMatrixOver (f q) n k := by
  ext i j; simp only [Matrix.map_apply, powMatrixOver_apply]; split_ifs <;> simp

/-- Shift-power matrix $\mathrm{Pow}_z(k)$ over $\mathbb{N}[q]$. -/
noncomputable def powMatrix {α : Type*} (z : List α) (k : ℕ) :
    Matrix (Fin (z.length + 1)) (Fin (z.length + 1)) (Polynomial ℕ) :=
  powMatrixOver Polynomial.X z.length k

/-- Definitional unfolding of `powMatrix`. -/
lemma powMatrix_def {α : Type*} (z : List α) (k : ℕ) :
    powMatrix z k = powMatrixOver Polynomial.X z.length k := by rfl
@[simp] lemma powMatrix_apply {α : Type*} (z : List α) (k : ℕ) (i j : Fin (z.length + 1)) :
    powMatrix z k i j =
      if j < i then 0 else if i = j then 1 else Polynomial.X ^ (((j : ℕ) - (i : ℕ)) * k) := by rfl
@[simp] lemma powMatrix_zero {α : Type*} (z : List α) :
    powMatrix z 0 = Matrix.of fun i j : Fin (z.length + 1) ↦ if i ≤ j then 1 else 0 :=
  powMatrixOver_zero Polynomial.X z.length

/-- Shift-power matrix $\mathrm{Pow}_z(k)$ over $\mathbb{Z}[q]$. -/
noncomputable def powMatrixInt {α : Type*} (z : List α) (k : ℕ) :
    Matrix (Fin (z.length + 1)) (Fin (z.length + 1)) (Polynomial ℤ) :=
  powMatrixOver Polynomial.X z.length k

/-- Definitional unfolding of `powMatrixInt`. -/
lemma powMatrixInt_def {α : Type*} (z : List α) (k : ℕ) :
    powMatrixInt z k = powMatrixOver Polynomial.X z.length k := by rfl
@[simp] lemma powMatrixInt_apply {α : Type*} (z : List α) (k : ℕ) (i j : Fin (z.length + 1)) :
    powMatrixInt z k i j =
      if j < i then 0 else if i = j then 1 else Polynomial.X ^ (((j : ℕ) - (i : ℕ)) * k) := by rfl
@[simp] lemma powMatrixInt_zero {α : Type*} (z : List α) :
    powMatrixInt z 0 = Matrix.of fun i j : Fin (z.length + 1) ↦ if i ≤ j then 1 else 0 :=
  powMatrixOver_zero Polynomial.X z.length

end ShiftPower

section HMatrix

variable {α : Type*} [DecidableEq α]

/-- The shifted Hadamard matrix $H_{z,k}(u) := \mathcal{P}_z(u) \odot \mathrm{Pow}_z(k)$ over a
semiring $R$. -/
def hMatrixOver {R : Type*} [Semiring R] (q : R) (z u : List α) (k : ℕ) :
    Matrix (Fin (z.length + 1)) (Fin (z.length + 1)) R :=
  parikhMatrixOver q z u ⊙ powMatrixOver q z.length k

/-- Definitional unfolding of `hMatrixOver`. -/
lemma hMatrixOver_def {R : Type*} [Semiring R] (q : R) (z u : List α) (k : ℕ) :
    hMatrixOver q z u k = parikhMatrixOver q z u ⊙ powMatrixOver q z.length k := by rfl

/-- Entrywise unfolding of `hMatrixOver`. -/
lemma hMatrixOver_apply {R : Type*} [Semiring R] (q : R) (z u : List α) (k : ℕ)
    (i j : Fin (z.length + 1)) :
    hMatrixOver q z u k i j = parikhMatrixOver q z u i j * powMatrixOver q z.length k i j := by rfl

/-- At shift $k = 0$, `hMatrixOver q z u 0` recovers `parikhMatrixOver q z u`. -/
@[simp] lemma hMatrixOver_zero {R : Type*} [Semiring R] (q : R) (z u : List α) :
    hMatrixOver q z u 0 = parikhMatrixOver q z u := by
  ext i j; rw [hMatrixOver_apply, powMatrixOver_zero, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [hij.le]
  · simp
  · simp [not_le.mpr hij, parikhMatrixOver_apply_of_lt q z u hij]

/-- On the empty word, `hMatrixOver q z [] k` equals the identity matrix $1$. -/
@[simp] lemma hMatrixOver_nil {R : Type*} [Semiring R] (q : R) (z : List α) (k : ℕ) :
    hMatrixOver q z [] k = 1 := by
  rw [hMatrixOver_def, parikhMatrixOver_nil, Matrix.one_hadamard]
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij, hij]

/-- Strictly subdiagonal entries of `hMatrixOver q z u k` vanish. -/
lemma hMatrixOver_apply_of_lt {R : Type*} [Semiring R] (q : R) (z u : List α) (k : ℕ)
    {i j : Fin (z.length + 1)} (hij : j < i) : hMatrixOver q z u k i j = 0 := by
  rw [hMatrixOver_apply, parikhMatrixOver_apply_of_lt q z u hij, zero_mul]

/-- Diagonal entries of `hMatrixOver q z u k` equal $1$. -/
lemma hMatrixOver_apply_diag {R : Type*} [Semiring R] (q : R) (z u : List α) (k : ℕ)
    (i : Fin (z.length + 1)) : hMatrixOver q z u k i i = 1 := by
  rw [hMatrixOver_apply, parikhMatrixOver_apply_diag, powMatrixOver_diag, mul_one]

/-- Strictly superdiagonal entries of `hMatrixOver q z u k`:
$(H_{z,k}(u))_{i,j} = q^{(j-i)k + \mathsf{s}(j-i-1)} \binom{u}{z_i \cdots z_{j-1}}_q$. -/
theorem hMatrixOver_apply_of_lt_idx {R : Type*} [Semiring R] (q : R) (z u : List α) (k : ℕ)
    {i j : Fin (z.length + 1)} (hij : i < j) :
    hMatrixOver q z u k i j =
      q ^ (((j : ℕ) - (i : ℕ)) * k + triNat ((j : ℕ) - (i : ℕ) - 1)) *
        qBinomialEval q u ((z.drop (i : ℕ)).take ((j : ℕ) - (i : ℕ))) := by
  rw [hMatrixOver_apply, parikhMatrixOver_apply_of_lt_idx q z u hij, powMatrixOver_apply]
  simp only [not_lt.mpr hij.le, ↓reduceIte, hij.ne]
  rw [mul_assoc, (commute_qBinomialEval_pow q u ((z.drop (i : ℕ)).take ((j : ℕ) - (i : ℕ)))
    (((j : ℕ) - (i : ℕ)) * k)).eq, ← mul_assoc, ← pow_add, add_comm (triNat _)]

/-- Every shifted Hadamard matrix `hMatrixOver q z u k` is upper triangular. -/
lemma isUpperTriangular_hMatrixOver {R : Type*} [Semiring R] (q : R) (z u : List α) (k : ℕ) :
    (hMatrixOver q z u k).IsUpperTriangular := fun _ _ hij ↦ hMatrixOver_apply_of_lt q z u k hij

/-- Ring homomorphisms map `hMatrixOver q` to `hMatrixOver (f q)`. -/
lemma hMatrixOver_map {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (q : R) (z u : List α) (k : ℕ) :
    (hMatrixOver q z u k).map f = hMatrixOver (f q) z u k := by
  ext i j
  have hp := congrArg (fun M ↦ M i j) (parikhMatrixOver_map f q z u)
  have hpow := congrArg (fun M ↦ M i j) (powMatrixOver_map f q z.length k)
  simp only [Matrix.map_apply] at hp hpow
  rw [Matrix.map_apply, hMatrixOver_apply, hMatrixOver_apply, map_mul, hp, hpow]

/-- The shifted Hadamard matrix $H_{z,k}(u)$ over $\mathbb{N}[q]$. -/
noncomputable def hMatrix (z u : List α) (k : ℕ) :
    Matrix (Fin (z.length + 1)) (Fin (z.length + 1)) (Polynomial ℕ) :=
  parikhMatrix z u ⊙ powMatrix z k

/-- Definitional unfolding of `hMatrix`. -/
lemma hMatrix_def (z u : List α) (k : ℕ) : hMatrix z u k = parikhMatrix z u ⊙ powMatrix z k := by
  rfl
/-- Identification of `hMatrix` with `hMatrixOver Polynomial.X`. -/
lemma hMatrix_eq_hMatrixOver (z u : List α) (k : ℕ) :
    hMatrix z u k = hMatrixOver Polynomial.X z u k := by rfl
@[simp] lemma hMatrix_zero (z u : List α) : hMatrix z u 0 = parikhMatrix z u :=
  hMatrixOver_zero Polynomial.X z u
@[simp] lemma hMatrix_nil (z : List α) (k : ℕ) : hMatrix z [] k = 1 :=
  hMatrixOver_nil Polynomial.X z k

/-- Upper-triangular entry formula for `hMatrix z u k`. -/
theorem hMatrix_apply_of_lt (z u : List α) (k : ℕ) {i j : Fin (z.length + 1)} (hij : i < j) :
    hMatrix z u k i j =
      Polynomial.X ^ (((j : ℕ) - (i : ℕ)) * k + triNat ((j : ℕ) - (i : ℕ) - 1)) *
        qBinomial u ((z.drop (i : ℕ)).take ((j : ℕ) - (i : ℕ))) := by
  rw [hMatrix_eq_hMatrixOver, hMatrixOver_apply_of_lt_idx _ _ _ _ hij, qBinomialEval_X]

/-- The shifted Hadamard matrix $H_{z,k}(u)$ over $\mathbb{Z}[q]$. -/
noncomputable def hMatrixInt (z u : List α) (k : ℕ) :
    Matrix (Fin (z.length + 1)) (Fin (z.length + 1)) (Polynomial ℤ) :=
  parikhMatrixInt z u ⊙ powMatrixInt z k

/-- Definitional unfolding of `hMatrixInt`. -/
lemma hMatrixInt_def (z u : List α) (k : ℕ) :
    hMatrixInt z u k = parikhMatrixInt z u ⊙ powMatrixInt z k := by rfl
/-- Identification of `hMatrixInt` with `hMatrixOver Polynomial.X`. -/
lemma hMatrixInt_eq_hMatrixOver (z u : List α) (k : ℕ) :
    hMatrixInt z u k = hMatrixOver Polynomial.X z u k := by rfl
@[simp] lemma hMatrixInt_zero (z u : List α) : hMatrixInt z u 0 = parikhMatrixInt z u :=
  hMatrixOver_zero Polynomial.X z u
@[simp] lemma hMatrixInt_nil (z : List α) (k : ℕ) : hMatrixInt z [] k = 1 :=
  hMatrixOver_nil Polynomial.X z k

/-- Upper-triangular entry formula for `hMatrixInt z u k`. -/
theorem hMatrixInt_apply_of_lt (z u : List α) (k : ℕ) {i j : Fin (z.length + 1)} (hij : i < j) :
    hMatrixInt z u k i j =
      Polynomial.X ^ (((j : ℕ) - (i : ℕ)) * k + triNat ((j : ℕ) - (i : ℕ) - 1)) *
        qBinomialInt u ((z.drop (i : ℕ)).take ((j : ℕ) - (i : ℕ))) := by
  rw [hMatrixInt_eq_hMatrixOver, hMatrixOver_apply_of_lt_idx _ _ _ _ hij, qBinomialEval_X_int]

/-- Over a commutative ring $R$, every `hMatrixOver q z u k` has determinant $1$. -/
theorem det_hMatrixOver {R : Type*} [CommRing R] (q : R) (z u : List α) (k : ℕ) :
    (hMatrixOver q z u k).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_hMatrixOver q z u k)]
  exact Finset.prod_eq_one fun i _ ↦ hMatrixOver_apply_diag q z u k i

/-- Every shifted Hadamard matrix `hMatrixInt z u k` over $\mathbb{Z}[q]$ has determinant $1$. -/
theorem det_hMatrixInt (z u : List α) (k : ℕ) : (hMatrixInt z u k).det = 1 :=
  det_hMatrixOver Polynomial.X z u k

/-- Inductive left-cons recurrence for `hMatrixOver`:
$H_{z,k}(au) = \mathcal{M}_{a, k + |u|} H_{z,k}(u)$. -/
theorem hMatrixOver_cons {R : Type*} [Semiring R] (q : R) (z : List α) (a : α) (u : List α)
    (k : ℕ) :
    hMatrixOver q z (a :: u) k = elemMatrixOver q z a (k + u.length) * hMatrixOver q z u k := by
  ext i j
  rw [elemMatrixOver_mul_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hij_nat : (i : ℕ) < (j : ℕ) := hij
    have hj_lt : (j : ℕ) < z.length + 1 := j.isLt
    have hi : (i : ℕ) < z.length := by omega
    simp only [hi, ↓reduceDIte]
    rw [hMatrixOver_apply_of_lt_idx q z (a :: u) k hij, hMatrixOver_apply_of_lt_idx q z u k hij,
      drop_take_eq_cons (by omega) (by omega)]
    by_cases hza : z[(i : ℕ)] = a
    · simp only [hza, ↓reduceIte]; rw [qBinomialEval_cons_cons]; simp only [↓reduceIte, mul_add]
      have hlen_tail : ((z.drop ((i : ℕ) + 1)).take ((j : ℕ) - (i : ℕ) - 1)).length =
          (j : ℕ) - (i : ℕ) - 1 := by simp [List.length_take, List.length_drop]; omega
      let i1 : Fin (z.length + 1) := ⟨(i : ℕ) + 1, Nat.succ_lt_succ hi⟩
      rcases eq_or_lt_of_le (by omega : 1 ≤ (j : ℕ) - (i : ℕ)) with hr1 | hr2
      · have hi1j : i1 = j := Fin.ext (by dsimp [i1]; omega)
        change _ = _ + q ^ (k + u.length) * hMatrixOver q z u k i1 j
        rw [hi1j, hMatrixOver_apply_diag, mul_one, ← hr1, Nat.sub_self, List.take_zero,
          qBinomialEval_nil_right]
        simp [pow_add, add_comm]
      · have hi1j : i1 < j := Fin.lt_def.mpr (by dsimp [i1]; omega)
        change _ = _ + q ^ (k + u.length) * hMatrixOver q z u k i1 j
        rw [hMatrixOver_apply_of_lt_idx q z u k hi1j, hlen_tail]
        congr 1
        have hsub_eq : (j : ℕ) - (i1 : ℕ) = (j : ℕ) - (i : ℕ) - 1 := by dsimp [i1]; omega
        have hdrop : (z.drop (i1 : ℕ)).take ((j : ℕ) - (i1 : ℕ)) =
            (z.drop ((i : ℕ) + 1)).take ((j : ℕ) - (i : ℕ) - 1) := by rw [hsub_eq]
        by_cases hu : u.length < (j : ℕ) - (i : ℕ) - 1
        · rw [hdrop, qBinomialEval_eq_zero_of_length_lt q (by rw [hlen_tail]; exact hu)]; simp
        · have htri := triNat_sub_one_add ((j : ℕ) - (i : ℕ) - 1)
          have hsub1 : (j : ℕ) - (i : ℕ) = ((j : ℕ) - (i : ℕ) - 1) + 1 := by omega
          have hexp : (k + u.length) +
                (((j : ℕ) - (i1 : ℕ)) * k + triNat ((j : ℕ) - (i1 : ℕ) - 1)) =
              (((j : ℕ) - (i : ℕ)) * k + triNat ((j : ℕ) - (i : ℕ) - 1)) +
                (u.length - ((j : ℕ) - (i : ℕ) - 1)) := by
            rw [hsub_eq, hsub1, add_mul, one_mul]; simp only [Nat.add_sub_cancel]; omega
          rw [hdrop, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, hexp]
    · simp only [hza, ↓reduceIte, add_zero]
      rw [qBinomialEval_cons_cons]; simp [Ne.symm hza]
  · rw [hMatrixOver_apply_diag, hMatrixOver_apply_diag]
    split_ifs with hi hza <;> simp [hMatrixOver_apply_of_lt, Fin.lt_def]
  · rw [hMatrixOver_apply_of_lt q z (a :: u) k hij, hMatrixOver_apply_of_lt q z u k hij, zero_add]
    split_ifs with hi hza
    · rw [hMatrixOver_apply_of_lt q z u k
        (Fin.lt_def.mpr (by have : (j : ℕ) < (i : ℕ) := hij; simp; omega)), mul_zero]
    · rfl
    · rfl

/-- Product formula for `hMatrixOver`:
$H_{z,k}(u_\ell \cdots u_0) = \mathcal{M}_{u_\ell, k+\ell} \cdots \mathcal{M}_{u_0, k}$. -/
theorem hMatrixOver_eq_prod {R : Type*} [Semiring R] (q : R) (z u : List α) (k : ℕ) :
    hMatrixOver q z u k =
      ((List.finRange u.length).map fun i : Fin u.length ↦
        elemMatrixOver q z u[i] (k + (u.length - 1 - (i : ℕ)))).prod := by
  induction u with
  | nil => simp
  | cons a u' ih =>
    rw [hMatrixOver_cons, ih, listProd_finRange_cons]; simp [Nat.sub_sub, add_comm]

/-- Concatenation splitting formula for `hMatrixOver`:
$H_{z,k}(uv) = H_{z, k+|v|}(u) \cdot H_{z,k}(v)$. -/
theorem hMatrixOver_append {R : Type*} [Semiring R] (q : R) (z u v : List α) (k : ℕ) :
    hMatrixOver q z (u ++ v) k = hMatrixOver q z u (k + v.length) * hMatrixOver q z v k := by
  induction u with
  | nil => simp
  | cons a u' ih =>
    rw [List.cons_append, hMatrixOver_cons, hMatrixOver_cons, ih, List.length_append,
      ← add_assoc, add_right_comm k u'.length v.length, Matrix.mul_assoc]

/-- Concatenation splitting formula for `parikhMatrixOver`:
$\mathcal{P}_z(uv) = H_{z,|v|}(u) \cdot \mathcal{P}_z(v)$. -/
theorem parikhMatrixOver_append {R : Type*} [Semiring R] (q : R) (z u v : List α) :
    parikhMatrixOver q z (u ++ v) = hMatrixOver q z u v.length * parikhMatrixOver q z v := by
  rw [← hMatrixOver_zero q z (u ++ v), hMatrixOver_append, zero_add, hMatrixOver_zero]

/-- Concatenation splitting formula for `parikhMatrix` over $\mathbb{N}[q]$. -/
theorem parikhMatrix_append (z u v : List α) :
    parikhMatrix z (u ++ v) = hMatrix z u v.length * parikhMatrix z v :=
  parikhMatrixOver_append Polynomial.X z u v

/-- Concatenation splitting formula for `parikhMatrixInt` over $\mathbb{Z}[q]$. -/
theorem parikhMatrixInt_append (z u v : List α) :
    parikhMatrixInt z (u ++ v) = hMatrixInt z u v.length * parikhMatrixInt z v :=
  parikhMatrixOver_append Polynomial.X z u v

end HMatrix

end Papers.arxiv_2402_05657
