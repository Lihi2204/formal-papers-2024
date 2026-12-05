module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. I. Krivoruchenko, "Eigenvectors in terms
   of reduced complements of minor determinants", arXiv:2406.16340 (v1),
   https://arxiv.org/abs/2406.16340. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Charpoly.FaddeevLeVerrier
public import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Papers.arxiv_2406_16340.KroneckerSymbol

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal

/-!
# Reduced Complements of Minor Determinants

This module formalizes Section 2 of M. I. Krivoruchenko, *Eigenvectors in terms of reduced
complements of minor determinants* (`arXiv:2406.16340v1`): the reduced complement tensor of order
$(r, s)$ to minor determinants of order $n - s$ (Definition 4), its contraction identity from the
order-$s$ complement (Remark 1), its specialization to the determinant ($r = s = 0$), the adjugate
matrix (Definition 1, $r = s = 1$), the diagonal sum of principal minors ($r = 0$), and the
Faddeev–Le Verrier matrix ($r = 1$), together with its exact formula on diagonal matrices and its
tensorial covariance under matrix similarity.

## Main declarations

* `reducedComplement`: the reduced complement tensor
  $(\underset{s}{\det}\,\mathbf{A})_{i_1 \ldots i_r}^{j_1 \ldots j_r}$
  (Section 2, Definition 4, Eq. `\label{complement def}`).
* `sum_reducedComplement_append`, `reducedComplement_eq_contraction`: contraction of $s - r$
  indices from the order-$s$ complement (Section 2, Remark 1, Eq. `\label{complement def trace}`).
* `reducedComplement_zero_eq_principalMinorSum`, `reducedComplement_zero_zero`:
  reduction to principal minor sums and $\det \mathbf{A}$.
* `reducedComplement_one_eq_principalMinorSumCol`, `reducedComplement_one_eq_faddeevMatrix`,
  `reducedComplement_one_one_eq_adjugate`: reduction at $r = 1$ to the Faddeev–Le Verrier matrix
  and at $r = s = 1$ to `Matrix.adjugate` (Section 2, Definition 1, Eq. `\label{adj def}`).
* `reducedComplement_diagonal`, `reducedComplement_diagonal_self`: closed-form evaluation on
  diagonal matrices.
* `reducedComplement_conj_unit`, `reducedComplement_conj_unit_eq`: similarity covariance under
  conjugation by an invertible matrix $U \in GL_n(R)$.

## Source correspondence

* `main.tex` (`arXiv:2406.16340v1`):
  Section 2 Definition 1, Eq. `\label{basic eq adj}`,
  Definition 4, Remark 1;
  Appendix B L1374–1379.

## Formalization notes

None for the statements formalized in this module.
-/

namespace Papers.arxiv_2406_16340

open Matrix Equiv Finset

private lemma algebraMap_inv_factorial_mul {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) :
    algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * (k.factorial : R) = 1 := by
  have hne : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ hne, map_one]

private lemma genKronecker_append_assoc_swap {ι : Type*} [DecidableEq ι] {a b c : ℕ}
    (j₁ i₁ : Fin a → ι) (j₂ i₂ : Fin b → ι) (j₃ i₃ : Fin c → ι) :
    genKronecker (Fin.append (Fin.append j₁ j₂) j₃) (Fin.append (Fin.append i₁ i₂) i₃) =
      genKronecker (Fin.append (Fin.append j₁ j₃) j₂) (Fin.append (Fin.append i₁ i₃) i₂) := by
  let e₁ : Fin ((a + b) + c) ≃ (Fin a ⊕ Fin b) ⊕ Fin c :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))
  let e₂ : Fin ((a + c) + b) ≃ (Fin a ⊕ Fin c) ⊕ Fin b :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))
  let sw : (Fin a ⊕ Fin c) ⊕ Fin b ≃ (Fin a ⊕ Fin b) ⊕ Fin c :=
    (Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
      (Equiv.sumAssoc _ _ _).symm)
  let e : Fin ((a + c) + b) ≃ Fin ((a + b) + c) := e₂.trans (sw.trans e₁.symm)
  have hcard : a + c + b = a + b + c := by omega
  let σ : Equiv.Perm (Fin (a + b + c)) := (Fin.castOrderIso hcard.symm).toEquiv.trans e
  have hej : Fin.append (Fin.append j₁ j₃) j₂ =
      (Fin.append (Fin.append j₁ j₂) j₃ ∘ σ) ∘ Fin.cast hcard := by
    ext x
    change Fin.append (Fin.append j₁ j₃) j₂ x = Fin.append (Fin.append j₁ j₂) j₃ (e x)
    refine Fin.addCases (fun y ↦ ?_) (fun z ↦ ?_) x
    · refine Fin.addCases (fun u ↦ ?_) (fun v ↦ ?_) y
      · simp [e, e₁, e₂, sw, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_apply_left]
      · simp [e, e₁, e₂, sw, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
          finSumFinEquiv_apply_right]
    · simp [e, e₁, e₂, sw, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right]
  have hei : Fin.append (Fin.append i₁ i₃) i₂ =
      (Fin.append (Fin.append i₁ i₂) i₃ ∘ σ) ∘ Fin.cast hcard := by
    ext x
    change Fin.append (Fin.append i₁ i₃) i₂ x = Fin.append (Fin.append i₁ i₂) i₃ (e x)
    refine Fin.addCases (fun y ↦ ?_) (fun z ↦ ?_) x
    · refine Fin.addCases (fun u ↦ ?_) (fun v ↦ ?_) y
      · simp [e, e₁, e₂, sw, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_apply_left]
      · simp [e, e₁, e₂, sw, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
          finSumFinEquiv_apply_right]
    · simp [e, e₁, e₂, sw, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right]
  rw [hej, hei, genKronecker_cast hcard.symm, genKronecker_comp_perm_both]

private lemma card_injective_image_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (S : Finset ι) (hS : S.card = k) :
    (Finset.univ.filter fun f : Fin k → ι ↦
      Function.Injective f ∧ Finset.univ.image f = S).card = k.factorial := by
  classical
  have hbij :
      (Finset.univ.filter fun f : Fin k → ι ↦
          Function.Injective f ∧ Finset.univ.image f = S).card =
        Fintype.card (Fin k ≃ S) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun (f : Fin k → ι) (hf : f ∈ Finset.univ.filter
          (fun f : Fin k → ι ↦ Function.Injective f ∧ Finset.univ.image f = S)) ↦
        Equiv.ofBijective
          (fun a ↦ ⟨f a, (Finset.mem_filter.mp hf).2.2 ▸ Finset.mem_image_of_mem f
            (Finset.mem_univ a)⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun a b hab ↦ (Finset.mem_filter.mp hf).2.1 (congrArg Subtype.val hab),
              by rw [Fintype.card_fin, Fintype.card_coe, hS]⟩))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun f₁ _ f₂ _ h ↦ funext fun a ↦ congrArg Subtype.val (Equiv.congr_fun h a))
      (fun e _ ↦ ⟨fun a ↦ (e a).1, ?_, by ext a; rfl⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun a b hab ↦ e.injective (Subtype.ext hab), ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨by rintro ⟨a, rfl⟩; exact (e a).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  rw [hbij, Fintype.card_equiv (Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe,
    hS])), Fintype.card_fin]

public section

/-! ### Definition 4: Reduced complement of order $(r, s)$ -/

/-- **Section 2, Definition 4 (Eq. `\label{complement def}`)**: The reduced complement of order
$(r, s)$ to the minor determinants of order $n - s$ of a square matrix `A : Matrix ι ι R`,
$(\underset{s}{\det}\,\mathbf{A})_{i_1 \ldots i_r}^{j_1 \ldots j_r} =
\frac{1}{(n-s)!} \delta_{i_1 \ldots i_r i_{s+1} \ldots i_n}^{j_1 \ldots j_r j_{s+1} \ldots j_n}
A_{j_{s+1}}^{i_{s+1}} \cdots A_{j_n}^{i_n}$. -/
def reducedComplement {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
    (A : Matrix ι ι R) (s : ℕ) {r : ℕ} (j i : Fin r → ι) : R :=
  algebraMap ℚ R (((Fintype.card ι - s).factorial : ℚ)⁻¹) *
    ∑ i' : Fin (Fintype.card ι - s) → ι, ∑ j' : Fin (Fintype.card ι - s) → ι,
      (genKronecker (Fin.append j j') (Fin.append i i') : R) *
        ∏ a : Fin (Fintype.card ι - s), A (i' a) (j' a)

/-- Definitional expansion of `reducedComplement`. -/
theorem reducedComplement_def {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [Algebra ℚ R] (A : Matrix ι ι R) (s : ℕ) {r : ℕ} (j i : Fin r → ι) :
    reducedComplement A s j i =
      algebraMap ℚ R (((Fintype.card ι - s).factorial : ℚ)⁻¹) *
        ∑ i' : Fin (Fintype.card ι - s) → ι, ∑ j' : Fin (Fintype.card ι - s) → ι,
          (genKronecker (Fin.append j j') (Fin.append i i') : R) *
            ∏ a : Fin (Fintype.card ι - s), A (i' a) (j' a) := by
  unfold reducedComplement; rfl

/-- Permuting contravariant (upper) indices multiplies `reducedComplement` by the permutation
sign. -/
theorem reducedComplement_comp_perm_left {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [Algebra ℚ R] (A : Matrix ι ι R) (s : ℕ) {r : ℕ} (j i : Fin r → ι) (σ : Equiv.Perm (Fin r)) :
    reducedComplement A s (j ∘ σ) i = (Equiv.Perm.sign σ : R) * reducedComplement A s j i := by
  rw [reducedComplement_def, reducedComplement_def, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  let σ' : Equiv.Perm (Fin (r + (Fintype.card ι - s))) :=
    Equiv.permCongr finSumFinEquiv (Equiv.sumCongr σ (Equiv.refl _))
  have happ : Fin.append (j ∘ σ) j' = Fin.append j j' ∘ σ' := by
    ext x
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) x
    · simp [σ', Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_apply_left]
    · simp [σ', Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
        finSumFinEquiv_apply_right]
  have hsign : Equiv.Perm.sign σ' = Equiv.Perm.sign σ := by
    simp [σ', Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
  rw [happ, genKronecker_comp_perm_left, hsign, Int.cast_mul, mul_assoc]

/-- Permuting covariant (lower) indices multiplies `reducedComplement` by the permutation sign. -/
theorem reducedComplement_comp_perm_right {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [Algebra ℚ R] (A : Matrix ι ι R) (s : ℕ) {r : ℕ} (j i : Fin r → ι) (σ : Equiv.Perm (Fin r)) :
    reducedComplement A s j (i ∘ σ) = (Equiv.Perm.sign σ : R) * reducedComplement A s j i := by
  rw [reducedComplement_def, reducedComplement_def, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  let σ' : Equiv.Perm (Fin (r + (Fintype.card ι - s))) :=
    Equiv.permCongr finSumFinEquiv (Equiv.sumCongr σ (Equiv.refl _))
  have happ : Fin.append (i ∘ σ) i' = Fin.append i i' ∘ σ' := by
    ext x
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) x
    · simp [σ', Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_apply_left]
    · simp [σ', Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
        finSumFinEquiv_apply_right]
  have hsign : Equiv.Perm.sign σ' = Equiv.Perm.sign σ := by
    simp [σ', Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
  rw [happ, genKronecker_comp_perm_right, hsign, Int.cast_mul, mul_assoc]

/-- `reducedComplement` vanishes when the contravariant tuple `j` is not injective. -/
theorem reducedComplement_eq_zero_of_not_injective_left {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) (s : ℕ) {r : ℕ} {j i : Fin r → ι}
    (hj : ¬ Function.Injective j) : reducedComplement A s j i = 0 := by
  rw [reducedComplement_def]
  have h0 : ∀ (i' j' : Fin (Fintype.card ι - s) → ι),
      genKronecker (Fin.append j j') (Fin.append i i') = 0 := fun i' j' ↦
    genKronecker_eq_zero_of_not_injective_left fun hinj ↦
      hj fun a b hab ↦ Fin.castAdd_injective r (Fintype.card ι - s)
        (hinj (show Fin.append j j' (Fin.castAdd _ a) = Fin.append j j' (Fin.castAdd _ b) by
          simpa using hab))
  simp [h0]

/-- `reducedComplement` vanishes when the covariant tuple `i` is not injective. -/
theorem reducedComplement_eq_zero_of_not_injective_right {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) (s : ℕ) {r : ℕ} {j i : Fin r → ι}
    (hi : ¬ Function.Injective i) : reducedComplement A s j i = 0 := by
  rw [reducedComplement_def]
  have h0 : ∀ (i' j' : Fin (Fintype.card ι - s) → ι),
      genKronecker (Fin.append j j') (Fin.append i i') = 0 := fun i' j' ↦
    genKronecker_eq_zero_of_not_injective_right fun hinj ↦
      hi fun a b hab ↦ Fin.castAdd_injective r (Fintype.card ι - s)
        (hinj (show Fin.append i i' (Fin.castAdd _ a) = Fin.append i i' (Fin.castAdd _ b) by
          simpa using hab))
  simp [h0]

/-- Transposing `A` swaps the upper and lower index tuples of `reducedComplement`. -/
theorem reducedComplement_transpose {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [Algebra ℚ R] (A : Matrix ι ι R) (s : ℕ) {r : ℕ} (j i : Fin r → ι) :
    reducedComplement Aᵀ s i j = reducedComplement A s j i := by
  rw [reducedComplement_def, reducedComplement_def]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [genKronecker_symm]; rfl

/-- Casting the tensor order preserves `reducedComplement`. -/
theorem reducedComplement_cast {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [Algebra ℚ R] (A : Matrix ι ι R) (s : ℕ) {r r' : ℕ} (h : r = r') (j i : Fin r → ι) :
    reducedComplement A s (j ∘ Fin.cast h.symm) (i ∘ Fin.cast h.symm) =
      reducedComplement A s j i := by
  subst h; rfl

/-- `reducedComplement` commutes with ring homomorphisms between `ℚ`-algebras. -/
theorem reducedComplement_map {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (φ : R →+* S) (A : Matrix ι ι R) (s : ℕ) {r : ℕ}
    (j i : Fin r → ι) :
    reducedComplement (A.map φ) s j i = φ (reducedComplement A s j i) := by
  rw [reducedComplement_def, reducedComplement_def, map_mul, RingHom.map_rat_algebraMap,
    map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i' _ ↦ by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j' _ ↦ by
      simp [map_mul, map_prod]

/-- At order `s = Fintype.card ι`, `reducedComplement` equals the generalized Kronecker symbol. -/
@[simp]
theorem reducedComplement_card {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [Algebra ℚ R] (A : Matrix ι ι R) {r : ℕ} (j i : Fin r → ι) :
    reducedComplement A (Fintype.card ι) j i = (genKronecker j i : R) := by
  rw [reducedComplement_def, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, inv_one, map_one,
    one_mul]
  have h0 : ∀ (i' j' : Fin 0 → ι),
      (genKronecker (Fin.append j j') (Fin.append i i') : R) * ∏ a : Fin 0, A (i' a) (j' a) =
        (genKronecker j i : R) := fun i' j' ↦ by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    have hj : Fin.append j j' = j ∘ Fin.cast (Nat.add_zero r) := by
      ext x; simpa using (Fin.append_left j j' (Fin.cast (Nat.add_zero r) x))
    have hi : Fin.append i i' = i ∘ Fin.cast (Nat.add_zero r) := by
      ext x; simpa using (Fin.append_left i i' (Fin.cast (Nat.add_zero r) x))
    rw [hj, hi, genKronecker_cast (Nat.add_zero r).symm]
  simp_rw [h0]
  simp

/-! ### Section 2, Remark 1: Contraction from the order-$s$ complement -/

/-- **Section 2, Remark 1 (scaled form)**: Contracting `k` pairs of indices of the complement of
order `r + k` yields `k!` times the reduced complement of order `(r, r + k)`. -/
theorem sum_reducedComplement_append {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [Algebra ℚ R] (A : Matrix ι ι R) {r k : ℕ} (hrk : r + k ≤ Fintype.card ι) (j i : Fin r → ι) :
    ∑ m : Fin k → ι, reducedComplement A (r + k) (Fin.append j m) (Fin.append i m) =
      (k.factorial : R) * reducedComplement A (r + k) j i := by
  simp_rw [reducedComplement_def, ← Finset.mul_sum]
  rw [mul_left_comm]
  congr 1
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext i'
    rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [← Finset.sum_mul, ← mul_assoc]
  congr 1
  have hswap : ∀ m : Fin k → ι,
      genKronecker (Fin.append (Fin.append j m) j') (Fin.append (Fin.append i m) i') =
        genKronecker (Fin.append (Fin.append j j') m) (Fin.append (Fin.append i i') m) :=
    fun m ↦ genKronecker_append_assoc_swap j i m m j' i'
  simp_rw [hswap]
  have hsum := congrArg (Int.cast (R := R))
    (sum_genKronecker_append (k := k) (Fin.append j j') (Fin.append i i'))
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at hsum
  rw [hsum]
  have hsub : Fintype.card ι - (r + (Fintype.card ι - (r + k))) = k := by omega
  rw [hsub, Nat.descFactorial_self]

/-- **Section 2, Remark 1 (Eq. `\label{complement def trace}`)**: The reduced complement of order
$(r, s)$ equals $\frac{1}{(s - r)!}$ times the $(s - r)$-fold index contraction of the complement
of order $s$. -/
theorem reducedComplement_eq_contraction {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [Algebra ℚ R] (A : Matrix ι ι R) {r s : ℕ} (hrs : r ≤ s) (hs : s ≤ Fintype.card ι)
    (j i : Fin r → ι) :
    reducedComplement A s j i =
      algebraMap ℚ R (((s - r).factorial : ℚ)⁻¹) *
        ∑ m : Fin (s - r) → ι,
          reducedComplement A s
            (Fin.append j m ∘ Fin.cast (Nat.add_sub_of_le hrs).symm)
            (Fin.append i m ∘ Fin.cast (Nat.add_sub_of_le hrs).symm) := by
  have hcast : ∀ m : Fin (s - r) → ι,
      reducedComplement A s
          (Fin.append j m ∘ Fin.cast (Nat.add_sub_of_le hrs).symm)
          (Fin.append i m ∘ Fin.cast (Nat.add_sub_of_le hrs).symm) =
        reducedComplement A (r + (s - r)) (Fin.append j m) (Fin.append i m) := fun m ↦ by
    rw [reducedComplement_cast A s (Nat.add_sub_of_le hrs)]
    exact congrArg (fun t ↦ reducedComplement A t (Fin.append j m) (Fin.append i m))
      (Nat.add_sub_of_le hrs).symm
  simp_rw [hcast, sum_reducedComplement_append A (by omega : r + (s - r) ≤ Fintype.card ι) j i,
    Nat.add_sub_of_le hrs, ← mul_assoc, algebraMap_inv_factorial_mul, one_mul]

/-! ### Bridges to `principalMinorSum`, `det`, `faddeevMatrix`, and `adjugate` -/

/-- **Appendix B, L1374–1379**: The order-$(0, s)$ reduced complement equals the sum of all
principal minors of order $n - s$ (`Matrix.principalMinorSum`). -/
theorem reducedComplement_zero_eq_principalMinorSum {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) (s : ℕ) :
    reducedComplement A s Fin.elim0 Fin.elim0 = A.principalMinorSum (Fintype.card ι - s) := by
  rw [reducedComplement_def, Matrix.principalMinorSum_def]
  set k := Fintype.card ι - s
  have hinner : ∀ j' : Fin k → ι,
      ∑ i' : Fin k → ι,
        (genKronecker (Fin.append Fin.elim0 j') (Fin.append Fin.elim0 i') : R) *
          ∏ a : Fin k, A (i' a) (j' a) = minorDet A j' j' := fun j' ↦ by
    have happ : ∀ u v : Fin k → ι,
        genKronecker (Fin.append Fin.elim0 u) (Fin.append Fin.elim0 v) = genKronecker v u := by
      intro u v
      have hu : Fin.append Fin.elim0 u = u ∘ Fin.cast (Nat.zero_add k) := by
        ext x
        have hx : x = Fin.natAdd 0 (Fin.cast (Nat.zero_add k) x) := Fin.ext (by simp)
        conv_lhs => rw [hx]
        exact Fin.append_right Fin.elim0 u (Fin.cast (Nat.zero_add k) x)
      have hv : Fin.append Fin.elim0 v = v ∘ Fin.cast (Nat.zero_add k) := by
        ext x
        have hx : x = Fin.natAdd 0 (Fin.cast (Nat.zero_add k) x) := Fin.ext (by simp)
        conv_lhs => rw [hx]
        exact Fin.append_right Fin.elim0 v (Fin.cast (Nat.zero_add k) x)
      rw [hu, hv, genKronecker_cast (Nat.zero_add k).symm, genKronecker_symm]
    simp_rw [happ]
    have hdet := minorDet_eq_antisymmetrize Aᵀ j' j'
    rw [antisymmetrize_def, minorDet_transpose] at hdet
    exact hdet.symm
  rw [Finset.sum_comm]
  simp_rw [hinner]
  have hfilt : ∑ j' : Fin k → ι, minorDet A j' j' =
      ∑ j' ∈ Finset.univ.filter (fun j' : Fin k → ι ↦ Function.Injective j'),
        minorDet A j' j' := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    by_cases hj : Function.Injective j'
    · simp [hj]
    · simp [hj, minorDet_eq_zero_of_not_injective_left A hj]
  rw [hfilt]
  have hfiber :
      ∑ j' ∈ Finset.univ.filter (fun j' : Fin k → ι ↦ Function.Injective j'),
          minorDet A j' j' =
        ∑ S ∈ (Finset.univ : Finset ι).powersetCard k,
          ∑ j' ∈ (Finset.univ.filter fun j' : Fin k → ι ↦ Function.Injective j').filter
              (fun j' ↦ Finset.univ.image j' = S),
            minorDet A j' j' := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun j' hj' ↦ ?_) _
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hj').2, Finset.card_univ,
      Fintype.card_fin]
  rw [hfiber]
  have hS : ∀ S ∈ (Finset.univ : Finset ι).powersetCard k,
      ∑ j' ∈ (Finset.univ.filter fun j' : Fin k → ι ↦ Function.Injective j').filter
          (fun j' ↦ Finset.univ.image j' = S), minorDet A j' j' =
        (k.factorial : R) * A.principalMinor S := fun S hSmem ↦ by
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hSmem).2
    have hconst : ∀ j' ∈ (Finset.univ.filter fun j' : Fin k → ι ↦ Function.Injective j').filter
        (fun j' ↦ Finset.univ.image j' = S), minorDet A j' j' = A.principalMinor S := by
      intro j' hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
      let e : Fin k ≃ S := Equiv.ofBijective
        (fun a ↦ ⟨j' a, hj'.2 ▸ Finset.mem_image_of_mem j' (Finset.mem_univ a)⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun a b hab ↦ hj'.1 (congrArg Subtype.val hab),
            by rw [Fintype.card_fin, Fintype.card_coe, hScard]⟩)
      rw [minorDet_def, Matrix.principalMinor_def]
      exact Matrix.det_submatrix_equiv_self e (A.submatrix Subtype.val Subtype.val)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [Finset.filter_filter, card_injective_image_eq S hScard]
  rw [Finset.sum_congr rfl hS, ← Finset.mul_sum, ← mul_assoc, algebraMap_inv_factorial_mul,
    one_mul]

/-- **Section 2, L251**: The order-$(0, 0)$ reduced complement equals `A.det`. -/
@[simp]
theorem reducedComplement_zero_zero {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [Algebra ℚ R] (A : Matrix ι ι R) :
    reducedComplement A 0 Fin.elim0 Fin.elim0 = A.det := by
  rw [reducedComplement_zero_eq_principalMinorSum, Nat.sub_zero, Matrix.principalMinorSum_card]

/-- **Bridge at $r = 1$**: For any $s \in \mathbb{N}$, the reduced order-one complement
$(\underset{s}{\det}\,\mathbf{A})_i^j$ equals the column-substituted principal minor sum
`A.principalMinorSumCol (Fintype.card ι - s + 1) j (Pi.single i 1)`. -/
theorem reducedComplement_one_eq_principalMinorSumCol {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) (s : ℕ) (j i : ι) :
    reducedComplement A s ![j] ![i] =
      A.principalMinorSumCol (Fintype.card ι - s + 1) j (Pi.single i 1) := by
  rw [reducedComplement_def, Matrix.principalMinorSumCol_def, Matrix.principalMinorSumWith_def]
  set k := Fintype.card ι - s
  let B : Matrix ι ι R := A.updateCol j (Pi.single i 1)
  have hinner : ∀ j' : Fin k → ι,
      ∑ i' : Fin k → ι,
        (genKronecker (Fin.append ![j] j') (Fin.append ![i] i') : R) *
          ∏ a : Fin k, A (i' a) (j' a) =
        minorDet B (Fin.append ![j] j') (Fin.append ![j] j') := fun j' ↦ by
    have hdet := minorDet_eq_antisymmetrize Bᵀ (Fin.append ![j] j') (Fin.append ![j] j')
    rw [antisymmetrize_def, minorDet_transpose] at hdet
    rw [hdet]
    let e : (Fin 1 → ι) × (Fin k → ι) ≃ (Fin (1 + k) → ι) :=
      { toFun := fun p ↦ Fin.append p.1 p.2
        invFun := fun f ↦ (fun a ↦ f (Fin.castAdd k a), fun b ↦ f (Fin.natAdd 1 b))
        left_inv := fun ⟨p₁, p₂⟩ ↦ by ext a <;> simp
        right_inv := fun f ↦ by
          ext x
          exact Fin.addCases (fun a ↦ by simp) (fun b ↦ by simp) x }
    rw [← Fintype.sum_equiv e (fun p ↦ (genKronecker (e p) (Fin.append ![j] j') : R) *
        ∏ a : Fin (1 + k), Bᵀ (Fin.append ![j] j' a) (e p a)) _ (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    have hterm : ∀ u : Fin 1 → ι,
        (genKronecker (Fin.append u i') (Fin.append ![j] j') : R) *
            ∏ a : Fin (1 + k), B (Fin.append u i' a) (Fin.append ![j] j' a) =
          if u = ![i] then
            (genKronecker (Fin.append ![j] j') (Fin.append ![i] i') : R) *
              ∏ a : Fin k, A (i' a) (j' a)
          else 0 := fun u ↦ by
      rw [Fin.prod_univ_add, Fin.prod_univ_one]
      simp only [Fin.append_left, Fin.append_right, Matrix.cons_val_zero]
      have hB0 : B (u 0) j = if u 0 = i then 1 else 0 := by
        simp [B, Matrix.updateCol_self, Pi.single_apply]
      by_cases hu : u = ![i]
      · subst hu
        simp only [Matrix.cons_val_zero, ↓reduceIte] at hB0 ⊢
        rw [hB0, one_mul, genKronecker_symm]
        by_cases hj' : Function.Injective (Fin.append ![j] j')
        · congr 1
          refine Finset.prod_congr rfl fun a _ ↦ ?_
          have hne : j' a ≠ j := fun heq ↦ by
            have := hj' (show Fin.append ![j] j' (Fin.natAdd 1 a) =
              Fin.append ![j] j' (Fin.castAdd k 0) by simpa using heq)
            have hv := congrArg Fin.val this
            simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at hv; omega
          simp [B, Matrix.updateCol_ne hne]
        · rw [genKronecker_eq_zero_of_not_injective_left hj', Int.cast_zero, zero_mul, zero_mul]
      · have hu0 : u 0 ≠ i := fun h ↦ hu (funext fun x ↦ by fin_cases x; exact h)
        simp [hu, hu0, hB0]
    simp_rw [show ∀ u : Fin 1 → ι,
        (genKronecker (e (u, i')) (Fin.append ![j] j') : R) *
          ∏ a : Fin (1 + k), Bᵀ (Fin.append ![j] j' a) (e (u, i') a) =
        (genKronecker (Fin.append u i') (Fin.append ![j] j') : R) *
          ∏ a : Fin (1 + k), B (Fin.append u i' a) (Fin.append ![j] j' a) from
      fun _ ↦ rfl]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]
  simp_rw [hinner]
  have hfilt : ∑ j' : Fin k → ι, minorDet B (Fin.append ![j] j') (Fin.append ![j] j') =
      ∑ j' ∈ Finset.univ.filter (fun j' : Fin k → ι ↦ Function.Injective j' ∧ ∀ a, j' a ≠ j),
        minorDet B (Fin.append ![j] j') (Fin.append ![j] j') := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    by_cases h : Function.Injective j' ∧ ∀ a, j' a ≠ j
    · simp [h]
    · simp only [h, ↓reduceIte]
      refine minorDet_eq_zero_of_not_injective_left B ?_ _
      intro hinj
      apply h
      refine ⟨fun a b hab ↦ Fin.natAdd_injective k 1 (hinj (by simpa using hab)), fun a heq ↦ ?_⟩
      have := hinj (show Fin.append ![j] j' (Fin.castAdd k 0) =
        Fin.append ![j] j' (Fin.natAdd 1 a) by simpa using heq.symm)
      have hv := congrArg Fin.val this
      simp only [Fin.val_castAdd, Fin.val_zero, Fin.val_natAdd] at hv; omega
  rw [hfilt]
  have hfiber :
      ∑ j' ∈ Finset.univ.filter (fun j' : Fin k → ι ↦ Function.Injective j' ∧ ∀ a, j' a ≠ j),
          minorDet B (Fin.append ![j] j') (Fin.append ![j] j') =
        ∑ S ∈ ((Finset.univ : Finset ι).powersetCard (k + 1)).filter (j ∈ ·),
          ∑ j' ∈ (Finset.univ.filter
              (fun j' : Fin k → ι ↦ Function.Injective j' ∧ ∀ a, j' a ≠ j)).filter
              (fun j' ↦ insert j (Finset.univ.image j') = S),
            minorDet B (Fin.append ![j] j') (Fin.append ![j] j') := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun j' hj' ↦ ?_) _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ] at hj' ⊢
    refine ⟨?_, Finset.mem_insert_self j _⟩
    have hnot : j ∉ Finset.univ.image j' := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact hj'.2
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hj'.1,
      Finset.card_univ, Fintype.card_fin]
  rw [hfiber]
  have hS : ∀ S ∈ ((Finset.univ : Finset ι).powersetCard (k + 1)).filter (j ∈ ·),
      ∑ j' ∈ (Finset.univ.filter
          (fun j' : Fin k → ι ↦ Function.Injective j' ∧ ∀ a, j' a ≠ j)).filter
          (fun j' ↦ insert j (Finset.univ.image j') = S),
        minorDet B (Fin.append ![j] j') (Fin.append ![j] j') =
      (k.factorial : R) * B.principalMinor S := fun S hSmem ↦ by
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hSmem
    have hconst : ∀ j' ∈ (Finset.univ.filter
        (fun j' : Fin k → ι ↦ Function.Injective j' ∧ ∀ a, j' a ≠ j)).filter
        (fun j' ↦ insert j (Finset.univ.image j') = S),
        minorDet B (Fin.append ![j] j') (Fin.append ![j] j') = B.principalMinor S := by
      intro j' hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
      have happ_inj : Function.Injective (Fin.append ![j] j') := by
        intro x y hxy
        refine Fin.addCases (fun a ↦ Fin.addCases (fun b h ↦ ?_) (fun b h ↦ ?_) y)
          (fun a ↦ Fin.addCases (fun b h ↦ ?_) (fun b h ↦ ?_) y) x hxy
        · congr 1; exact Subsingleton.elim a b
        · simp only [Fin.append_left, Fin.append_right, Fin.fin_one_eq_zero,
            Matrix.cons_val_zero] at h
          exact False.elim (hj'.1.2 b h.symm)
        · simp only [Fin.append_left, Fin.append_right, Fin.fin_one_eq_zero,
            Matrix.cons_val_zero] at h
          exact False.elim (hj'.1.2 a h)
        · simp only [Fin.append_right] at h
          rw [hj'.1.1 h]
      have hmemS : ∀ x : Fin (1 + k), Fin.append ![j] j' x ∈ S := fun x ↦ by
        rw [← hj'.2]
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) x
        · simp [Fin.fin_one_eq_zero a]
        · simp only [Fin.append_right]
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem j' (Finset.mem_univ b))
      let e : Fin (1 + k) ≃ S := Equiv.ofBijective
        (fun x ↦ ⟨Fin.append ![j] j' x, hmemS x⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun a b hab ↦ happ_inj (congrArg Subtype.val hab),
            by rw [Fintype.card_fin, Fintype.card_coe, hSmem.1]; omega⟩)
      rw [minorDet_def, Matrix.principalMinor_def]
      exact Matrix.det_submatrix_equiv_self e (B.submatrix Subtype.val Subtype.val)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hfilt_eq :
        ((Finset.univ.filter fun j' : Fin k → ι ↦ Function.Injective j' ∧ ∀ a, j' a ≠ j).filter
            fun j' ↦ insert j (Finset.univ.image j') = S) =
          Finset.univ.filter fun j' : Fin k → ι ↦
            Function.Injective j' ∧ Finset.univ.image j' = S.erase j := by
      ext j'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hinj, hne⟩, hins⟩
        refine ⟨hinj, ?_⟩
        rw [← hins, Finset.erase_insert]
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact hne
      · rintro ⟨hinj, her⟩
        have hnot : j ∉ Finset.univ.image j' := by
          rw [her]; exact Finset.notMem_erase j S
        refine ⟨⟨hinj, fun a heq ↦ hnot (heq ▸ Finset.mem_image_of_mem j' (Finset.mem_univ a))⟩,
          ?_⟩
        rw [her, Finset.insert_erase hSmem.2]
    rw [hfilt_eq]
    have hcard_er : (S.erase j).card = k := by
      rw [Finset.card_erase_of_mem hSmem.2, hSmem.1]; omega
    exact congrArg (Nat.cast : ℕ → R) (card_injective_image_eq (S.erase j) hcard_er)
  rw [Finset.sum_congr rfl hS, ← Finset.mul_sum, ← mul_assoc, algebraMap_inv_factorial_mul,
    one_mul]

/-- **Bridge to Faddeev–Le Verrier**: For any $s \in \mathbb{N}$, the reduced order-one complement
equals `(-1) ^ (card ι - s)` times the `(card ι - s)`-th Faddeev–Le Verrier matrix entry. -/
theorem reducedComplement_one_eq_faddeevMatrix {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) (s : ℕ) (j i : ι) :
    reducedComplement A s ![j] ![i] =
      (-1 : R) ^ (Fintype.card ι - s) * A.faddeevMatrix (Fintype.card ι - s) j i := by
  rw [reducedComplement_one_eq_principalMinorSumCol A s j i,
    Matrix.faddeevMatrix_apply_eq_neg_one_pow_mul_principalMinorSumCol, ← mul_assoc, ← mul_pow,
    neg_mul_neg, one_mul, one_pow, one_mul]

/-- **Section 2, Definition 1 (Eq. `\label{adj def}`)**: The order-one complement
$(\underset{1}{\det}\,\mathbf{A})_i^j$ coincides with the adjugate matrix entry
`A.adjugate j i`. -/
theorem reducedComplement_one_one_eq_adjugate {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) (j i : ι) :
    reducedComplement A 1 ![j] ![i] = A.adjugate j i := by
  have : Nonempty ι := ⟨j⟩
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos
  rw [reducedComplement_one_eq_faddeevMatrix A 1 j i,
    Matrix.faddeevMatrix_eq_sign_smul_adjugate A (by omega), Matrix.smul_apply, smul_eq_mul,
    ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

/-- **Section 2, Eq. `\label{basic eq adj}`**: Contraction of `A` with its order-one complement
yields $\delta_i^j \det \mathbf{A}$. -/
theorem sum_mul_reducedComplement_one_one {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) (j i : ι) :
    ∑ k : ι, A j k * reducedComplement A 1 ![k] ![i] = if j = i then A.det else 0 := by
  simp_rw [reducedComplement_one_one_eq_adjugate]
  have h := congrFun (congrFun (Matrix.mul_adjugate A) j) i
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-! ### Diagonal matrix evaluation -/

/-- Exact evaluation of `reducedComplement` on a diagonal matrix `Matrix.diagonal d` for all
$r \le s \le n$:
$(\underset{s}{\det}\,\mathrm{diag}(d))_i^j = \delta_i^j \sum_{t \subseteq \Sigma_n \setminus I,
|t| = n - s} \prod_{c \in t} d_c$. -/
theorem reducedComplement_diagonal {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [Algebra ℚ R] (d : ι → R) (s : ℕ) {r : ℕ} (j i : Fin r → ι) :
    reducedComplement (Matrix.diagonal d) s j i =
      (genKronecker j i : R) *
        ∑ t ∈ ((Finset.univ : Finset ι) \ Finset.univ.image i).powersetCard
            (Fintype.card ι - s), ∏ c ∈ t, d c := by
  rw [reducedComplement_def]
  set k := Fintype.card ι - s
  have hdiag : ∀ (i' j' : Fin k → ι),
      (∏ a : Fin k, Matrix.diagonal d (i' a) (j' a)) =
        if i' = j' then ∏ a : Fin k, d (j' a) else 0 := fun i' j' ↦ by
    by_cases h : i' = j'
    · subst h; simp [Matrix.diagonal_apply_eq]
    · simp only [h, ↓reduceIte]
      have hex : ∃ a : Fin k, i' a ≠ j' a := by
        by_contra hc; push Not at hc; exact h (funext hc)
      obtain ⟨a, ha⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ a) (Matrix.diagonal_apply_ne d ha)
  have hsum1 :
      ∑ i' : Fin k → ι, ∑ j' : Fin k → ι,
        (genKronecker (Fin.append j j') (Fin.append i i') : R) *
          ∏ a : Fin k, Matrix.diagonal d (i' a) (j' a) =
      ∑ j' : Fin k → ι,
        (genKronecker (Fin.append j j') (Fin.append i j') : R) *
          ∏ a : Fin k, d (j' a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    simp only [hdiag, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsum1]
  by_cases hji : genKronecker j i = 0
  · rw [hji, Int.cast_zero, zero_mul]
    have h0 : ∀ j' : Fin k → ι, genKronecker (Fin.append j j') (Fin.append i j') = 0 := by
      intro j'
      by_contra hne
      have h1 := genKronecker_ne_zero_iff.mp hne
      have hj_inj : Function.Injective j := fun a b hab ↦
        Fin.castAdd_injective r k (h1.1 (show Fin.append j j' (Fin.castAdd k a) =
          Fin.append j j' (Fin.castAdd k b) by simpa using hab))
      have hi_inj : Function.Injective i := fun a b hab ↦
        Fin.castAdd_injective r k (h1.2.1 (show Fin.append i j' (Fin.castAdd k a) =
          Fin.append i j' (Fin.castAdd k b) by simpa using hab))
      have hrange : Set.range j = Set.range i := by
        ext x; constructor
        · rintro ⟨a, rfl⟩
          have hmem : j a ∈ Set.range (Fin.append i j') :=
            h1.2.2 ▸ ⟨Fin.castAdd k a, by simp⟩
          rcases hmem with ⟨c, hc⟩
          refine Fin.addCases (fun b hb ↦ ⟨b, by simpa using hb⟩) (fun b hb ↦ ?_) c hc
          exfalso
          simp only [Fin.append_right] at hb
          have hcol : Fin.append j j' (Fin.castAdd k a) = Fin.append j j' (Fin.natAdd r b) := by
            simp [hb]
          have hv := congrArg Fin.val (h1.1 hcol)
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
        · rintro ⟨a, rfl⟩
          have hmem : i a ∈ Set.range (Fin.append j j') :=
            h1.2.2.symm ▸ ⟨Fin.castAdd k a, by simp⟩
          rcases hmem with ⟨c, hc⟩
          refine Fin.addCases (fun b hb ↦ ⟨b, by simpa using hb⟩) (fun b hb ↦ ?_) c hc
          exfalso
          simp only [Fin.append_right] at hb
          have hcol : Fin.append i j' (Fin.castAdd k a) = Fin.append i j' (Fin.natAdd r b) := by
            simp [hb]
          have hv := congrArg Fin.val (h1.2.1 hcol)
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
      exact (genKronecker_ne_zero_iff.mpr ⟨hj_inj, hi_inj, hrange⟩) hji
    simp [h0]
  · obtain ⟨_, _, hrange⟩ := genKronecker_ne_zero_iff.mp hji
    let S : Finset ι := Finset.univ.image i
    have hterm : ∀ j' : Fin k → ι,
        (genKronecker (Fin.append j j') (Fin.append i j') : R) * ∏ a : Fin k, d (j' a) =
          if Function.Injective j' ∧ ∀ a, j' a ∉ S then
            (genKronecker j i : R) * ∏ a : Fin k, d (j' a)
          else 0 := fun j' ↦ by
      split_ifs with hj'
      · have hdisj : Disjoint (Set.range j) (Set.range j') := by
          rw [hrange, Set.disjoint_left]
          rintro x ⟨a, rfl⟩ ⟨b, hb⟩
          exact hj'.2 b (hb ▸ Finset.mem_image_of_mem i (Finset.mem_univ a))
        rw [genKronecker_append_eq_mul_of_disjoint hdisj,
          genKronecker_self_of_injective hj'.1, mul_one]
      · have h0 : genKronecker (Fin.append j j') (Fin.append i j') = 0 := by
          by_contra hne
          obtain ⟨_, hii'_inj, _⟩ := genKronecker_ne_zero_iff.mp hne
          apply hj'
          refine ⟨fun a b hab ↦ Fin.natAdd_injective k r
            (hii'_inj (show Fin.append i j' (Fin.natAdd r a) =
              Fin.append i j' (Fin.natAdd r b) by simpa using hab)), fun a ha ↦ ?_⟩
          obtain ⟨b, _, hib⟩ := Finset.mem_image.mp ha
          have hcol := hii'_inj (show Fin.append i j' (Fin.castAdd k b) =
            Fin.append i j' (Fin.natAdd r a) by simpa using hib)
          have hv := congrArg Fin.val hcol
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
        rw [h0, Int.cast_zero, zero_mul]
    simp_rw [hterm, ← Finset.sum_filter, ← Finset.mul_sum]
    rw [mul_left_comm]
    congr 1
    have hfiber :
        ∑ j' ∈ Finset.univ.filter (fun j' : Fin k → ι ↦ Function.Injective j' ∧ ∀ a, j' a ∉ S),
            ∏ a : Fin k, d (j' a) =
          ∑ t ∈ ((Finset.univ : Finset ι) \ S).powersetCard k,
            ∑ j' ∈ (Finset.univ.filter
                (fun j' : Fin k → ι ↦ Function.Injective j' ∧ ∀ a, j' a ∉ S)).filter
                (fun j' ↦ Finset.univ.image j' = t),
              ∏ a : Fin k, d (j' a) := by
      symm
      refine Finset.sum_fiberwise_of_maps_to (fun j' hj' ↦ ?_) _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hj' ⊢
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj'.2 a⟩
      · rw [Finset.card_image_of_injective _ hj'.1, Finset.card_univ, Fintype.card_fin]
    rw [hfiber]
    have ht : ∀ t ∈ ((Finset.univ : Finset ι) \ S).powersetCard k,
        ∑ j' ∈ (Finset.univ.filter
            (fun j' : Fin k → ι ↦ Function.Injective j' ∧ ∀ a, j' a ∉ S)).filter
            (fun j' ↦ Finset.univ.image j' = t),
          ∏ a : Fin k, d (j' a) = (k.factorial : R) * ∏ c ∈ t, d c := fun t htmem ↦ by
      rw [Finset.mem_powersetCard] at htmem
      have hconst : ∀ j' ∈ (Finset.univ.filter
          (fun j' : Fin k → ι ↦ Function.Injective j' ∧ ∀ a, j' a ∉ S)).filter
          (fun j' ↦ Finset.univ.image j' = t),
          ∏ a : Fin k, d (j' a) = ∏ c ∈ t, d c := by
        intro j' hj'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
        rw [← hj'.2, Finset.prod_image (fun a _ b _ hab ↦ hj'.1.1 hab)]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hfeq :
          ((Finset.univ.filter fun j' : Fin k → ι ↦ Function.Injective j' ∧ ∀ a, j' a ∉ S).filter
              fun j' ↦ Finset.univ.image j' = t) =
            Finset.univ.filter fun j' : Fin k → ι ↦
              Function.Injective j' ∧ Finset.univ.image j' = t := by
        ext j'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨⟨hinj, _⟩, him⟩ ↦ ⟨hinj, him⟩, fun ⟨hinj, him⟩ ↦ ⟨⟨hinj, fun a ↦ ?_⟩, him⟩⟩
        have hmem : j' a ∈ Finset.univ \ S :=
          htmem.1 (him ▸ Finset.mem_image_of_mem j' (Finset.mem_univ a))
        exact (Finset.mem_sdiff.mp hmem).2
      rw [hfeq]
      exact congrArg (Nat.cast : ℕ → R) (card_injective_image_eq t htmem.2)
    rw [Finset.sum_congr rfl ht, ← Finset.mul_sum, ← mul_assoc, algebraMap_inv_factorial_mul,
      one_mul]

/-- Exact evaluation of the order-$s$ complement (`r = s`) on a diagonal matrix:
$(\underset{s}{\det}\,\mathrm{diag}(d))_{i_1 \ldots i_s}^{j_1 \ldots j_s} =
\delta_{i_1 \ldots i_s}^{j_1 \ldots j_s} \prod_{c \notin \{i_1, \ldots, i_s\}} d_c$. -/
theorem reducedComplement_diagonal_self {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [Algebra ℚ R] (d : ι → R) {s : ℕ} (j i : Fin s → ι) :
    reducedComplement (Matrix.diagonal d) s j i =
      (genKronecker j i : R) *
        ∏ c ∈ (Finset.univ : Finset ι) \ Finset.univ.image i, d c := by
  rw [reducedComplement_diagonal]
  by_cases hi : Function.Injective i
  · have hcard : ((Finset.univ : Finset ι) \ Finset.univ.image i).card = Fintype.card ι - s := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
    rw [← hcard, Finset.powersetCard_self, Finset.sum_singleton]
  · rw [genKronecker_eq_zero_of_not_injective_right hi, Int.cast_zero, zero_mul, zero_mul]

/-! ### Similarity covariance under `GL` conjugation -/

private lemma sum_genKronecker_mul_prod_card {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (M : Matrix ι ι R) (j b : Fin (Fintype.card ι) → ι) :
    ∑ i : Fin (Fintype.card ι) → ι,
      (genKronecker j i : R) * ∏ k : Fin (Fintype.card ι), M (i k) (b k) =
      (genKronecker j b : R) * M.det := by
  have h1 : ∑ i : Fin (Fintype.card ι) → ι,
      (genKronecker j i : R) * ∏ k : Fin (Fintype.card ι), M (i k) (b k) =
      minorDet Mᵀ b j := by
    rw [minorDet_eq_antisymmetrize, antisymmetrize_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [genKronecker_symm]; rfl
  rw [h1, minorDet_transpose, minorDet_card_eq_genKronecker_mul_det]

private lemma sum_prod_mul_prod_eq_ite {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (U : (Matrix ι ι R)ˣ) {k : ℕ} (j₂ i₂ : Fin k → ι) :
    ∑ m : Fin k → ι,
      (∏ c : Fin k, ((U⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) (m c) (j₂ c)) *
      (∏ c : Fin k, (U : Matrix ι ι R) (i₂ c) (m c)) =
      if i₂ = j₂ then 1 else 0 := by
  set U' : Matrix ι ι R := (U : Matrix ι ι R)
  set V' : Matrix ι ι R := ((U⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R)
  have h1 : ∀ m : Fin k → ι,
      (∏ c : Fin k, V' (m c) (j₂ c)) * (∏ c : Fin k, U' (i₂ c) (m c)) =
      ∏ c : Fin k, U' (i₂ c) (m c) * V' (m c) (j₂ c) := fun m ↦ by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ ↦ mul_comm _ _
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun c x ↦ U' (i₂ c) x * V' x (j₂ c))]
  have h2 : ∀ c : Fin k,
      ∑ x : ι, U' (i₂ c) x * V' x (j₂ c) = if i₂ c = j₂ c then 1 else 0 := fun c ↦ by
    have hmul : U' * V' = 1 := Units.mul_inv U
    have := congrFun (congrFun hmul (i₂ c)) (j₂ c)
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  simp_rw [h2]
  by_cases h : i₂ = j₂
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ c : Fin k, i₂ c ≠ j₂ c := by
      by_contra hc; push Not at hc; exact h (funext hc)
    obtain ⟨c, hc⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc])

private lemma sum_append_genKronecker_mul_prod {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] {s : ℕ} (hs : s ≤ Fintype.card ι) (M : Matrix ι ι R)
    (j : Fin s → ι) (j' : Fin (Fintype.card ι - s) → ι)
    (b : Fin s → ι) (p : Fin (Fintype.card ι - s) → ι) :
    ∑ i : Fin s → ι, ∑ i' : Fin (Fintype.card ι - s) → ι,
      (genKronecker (Fin.append j j') (Fin.append i i') : R) *
        ((∏ k : Fin s, M (i k) (b k)) * ∏ c : Fin (Fintype.card ι - s), M (i' c) (p c)) =
      (genKronecker (Fin.append j j') (Fin.append b p) : R) * M.det := by
  have hcast : s + (Fintype.card ι - s) = Fintype.card ι := Nat.add_sub_of_le hs
  let e : (Fin s → ι) × (Fin (Fintype.card ι - s) → ι) ≃ (Fin (Fintype.card ι) → ι) :=
    { toFun := fun q ↦ Fin.append q.1 q.2 ∘ Fin.cast hcast.symm
      invFun := fun f ↦
        (fun a ↦ f (Fin.cast hcast (Fin.castAdd _ a)),
         fun c ↦ f (Fin.cast hcast (Fin.natAdd s c)))
      left_inv := fun ⟨q₁, q₂⟩ ↦ by ext a <;> simp
      right_inv := fun f ↦ by
        ext x
        generalize hy : Fin.cast hcast.symm x = y
        refine Fin.addCases (fun a ha ↦ ?_) (fun c hc ↦ ?_) y hy
        · have hx' : x = Fin.cast hcast (Fin.castAdd _ a) :=
            Fin.ext (by simpa [Fin.val_cast] using congrArg Fin.val ha)
          simp [hx']
        · have hx' : x = Fin.cast hcast (Fin.natAdd s c) :=
            Fin.ext (by simpa [Fin.val_cast] using congrArg Fin.val hc)
          simp [hx'] }
  rw [← Fintype.sum_prod_type']
  have hsum := Fintype.sum_equiv e
    (fun q : (Fin s → ι) × (Fin (Fintype.card ι - s) → ι) ↦
      (genKronecker (Fin.append j j') (Fin.append q.1 q.2) : R) *
        ((∏ k : Fin s, M (q.1 k) (b k)) * ∏ c : Fin (Fintype.card ι - s), M (q.2 c) (p c)))
    (fun I : Fin (Fintype.card ι) → ι ↦
      (genKronecker (Fin.append j j' ∘ Fin.cast hcast.symm) I : R) *
        ∏ x : Fin (Fintype.card ι), M (I x) ((Fin.append b p ∘ Fin.cast hcast.symm) x))
    (fun ⟨i, i'⟩ ↦ by
      dsimp only [e, Equiv.coe_fn_mk]
      congr 1
      · exact congrArg Int.cast (genKronecker_cast hcast (Fin.append j j') (Fin.append i i')).symm
      · symm
        rw [← Fintype.prod_equiv (Fin.castOrderIso hcast).toEquiv
          (fun x : Fin (s + (Fintype.card ι - s)) ↦
            M (Fin.append i i' x) (Fin.append b p x))
          (fun y : Fin (Fintype.card ι) ↦
            M ((Fin.append i i' ∘ Fin.cast hcast.symm) y)
              ((Fin.append b p ∘ Fin.cast hcast.symm) y))
          (fun x ↦ by simp)]
        rw [Fin.prod_univ_add]
        simp)
  rw [hsum, sum_genKronecker_mul_prod_card, genKronecker_cast hcast]

/-- Similarity covariance of the order-$s$ complement (`r = s`) under conjugation by a matrix unit
`U : (Matrix ι ι R)ˣ`. -/
theorem reducedComplement_self_conj_unit {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [Algebra ℚ R] (U : (Matrix ι ι R)ˣ) (A : Matrix ι ι R) {s : ℕ} (hs : s ≤ Fintype.card ι)
    (a b : Fin s → ι) :
    ∑ j : Fin s → ι, ∑ i : Fin s → ι,
      (∏ k : Fin s, ((U⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) (a k) (j k)) *
      reducedComplement ((U : Matrix ι ι R) * A * ((U⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R))
        s j i *
      (∏ k : Fin s, (U : Matrix ι ι R) (i k) (b k)) =
    reducedComplement A s a b := by
  set n := Fintype.card ι
  set U' : Matrix ι ι R := (U : Matrix ι ι R)
  set V' : Matrix ι ι R := ((U⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R)
  have hdetUV : U'.det * V'.det = 1 := by
    rw [← Matrix.det_mul]; simp [U', V']
  simp_rw [reducedComplement_def]
  have hpull :
      ∑ j : Fin s → ι, ∑ i : Fin s → ι,
        (∏ k : Fin s, V' (a k) (j k)) *
        (algebraMap ℚ R (((n - s).factorial : ℚ)⁻¹) *
          ∑ i' : Fin (n - s) → ι, ∑ j' : Fin (n - s) → ι,
            (genKronecker (Fin.append j j') (Fin.append i i') : R) *
              ∏ c : Fin (n - s), (U' * A * V') (i' c) (j' c)) *
        (∏ k : Fin s, U' (i k) (b k)) =
      algebraMap ℚ R (((n - s).factorial : ℚ)⁻¹) *
        ∑ j : Fin s → ι, ∑ i : Fin s → ι,
          ∑ i' : Fin (n - s) → ι, ∑ j' : Fin (n - s) → ι,
            (genKronecker (Fin.append j j') (Fin.append i i') : R) *
              (∏ k : Fin s, V' (a k) (j k)) * (∏ k : Fin s, U' (i k) (b k)) *
              ∏ c : Fin (n - s), (U' * A * V') (i' c) (j' c) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hstep :
        (∏ k : Fin s, V' (a k) (j k)) *
          (algebraMap ℚ R (((n - s).factorial : ℚ)⁻¹) *
            ∑ i' : Fin (n - s) → ι, ∑ j' : Fin (n - s) → ι,
              (genKronecker (Fin.append j j') (Fin.append i i') : R) *
                ∏ c : Fin (n - s), (U' * A * V') (i' c) (j' c)) *
          (∏ k : Fin s, U' (i k) (b k)) =
        algebraMap ℚ R (((n - s).factorial : ℚ)⁻¹) *
          ((∏ k : Fin s, V' (a k) (j k)) * (∏ k : Fin s, U' (i k) (b k)) *
            ∑ i' : Fin (n - s) → ι, ∑ j' : Fin (n - s) → ι,
              (genKronecker (Fin.append j j') (Fin.append i i') : R) *
                ∏ c : Fin (n - s), (U' * A * V') (i' c) (j' c)) := by ring
    rw [hstep]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ ↦ by ring
  have hmain :
      ∑ j : Fin s → ι, ∑ i : Fin s → ι,
        ∑ i' : Fin (n - s) → ι, ∑ j' : Fin (n - s) → ι,
          (genKronecker (Fin.append j j') (Fin.append i i') : R) *
            (∏ k : Fin s, V' (a k) (j k)) * (∏ k : Fin s, U' (i k) (b k)) *
            ∏ c : Fin (n - s), (U' * A * V') (i' c) (j' c) =
      ∑ p : Fin (n - s) → ι, ∑ q : Fin (n - s) → ι,
        (genKronecker (Fin.append a q) (Fin.append b p) : R) *
          ∏ c : Fin (n - s), A (p c) (q c) := by
    have hexp : ∀ (i' j' : Fin (n - s) → ι),
        ∏ c : Fin (n - s), (U' * A * V') (i' c) (j' c) =
          ∑ p : Fin (n - s) → ι, ∑ q : Fin (n - s) → ι,
            (∏ c : Fin (n - s), U' (i' c) (p c)) *
            (∏ c : Fin (n - s), A (p c) (q c)) *
            (∏ c : Fin (n - s), V' (q c) (j' c)) := fun i' j' ↦ by
      have hmul : ∀ c : Fin (n - s),
          (U' * A * V') (i' c) (j' c) = ∑ p : ι, ∑ q : ι, U' (i' c) p * A p q * V' q (j' c) := by
        intro c
        simp only [Matrix.mul_apply, Finset.sum_mul]
        exact Finset.sum_comm
      simp_rw [hmul]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    let F : (Fin s → ι) → (Fin (n - s) → ι) → (Fin s → ι) → (Fin (n - s) → ι) →
        (Fin (n - s) → ι) → (Fin (n - s) → ι) → R :=
      fun j j' i i' p q ↦
        (genKronecker (Fin.append j j') (Fin.append i i') : R) *
          (∏ k : Fin s, V' (a k) (j k)) * (∏ k : Fin s, U' (i k) (b k)) *
          ((∏ c : Fin (n - s), U' (i' c) (p c)) * (∏ c : Fin (n - s), A (p c) (q c)) *
            (∏ c : Fin (n - s), V' (q c) (j' c)))
    calc
      ∑ j, ∑ i, ∑ i', ∑ j',
          (genKronecker (Fin.append j j') (Fin.append i i') : R) *
            (∏ k, V' (a k) (j k)) * (∏ k, U' (i k) (b k)) *
            ∏ c, (U' * A * V') (i' c) (j' c)
        = ∑ j, ∑ i, ∑ i', ∑ j', ∑ p, ∑ q, F j j' i i' p q := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
          rw [hexp, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.mul_sum ..
      _ = ∑ p, ∑ q, ∑ j, ∑ j', ∑ i, ∑ i', F j j' i i' p q := by
          simp_rw [← Fintype.sum_prod_type']
          let perm6 : (Fin s → ι) × (Fin s → ι) × (Fin (n - s) → ι) ×
              (Fin (n - s) → ι) × (Fin (n - s) → ι) × (Fin (n - s) → ι) ≃
            (Fin (n - s) → ι) × (Fin (n - s) → ι) × (Fin s → ι) ×
              (Fin (n - s) → ι) × (Fin s → ι) × (Fin (n - s) → ι) :=
            { toFun := fun ⟨j, i, i', j', p, q⟩ ↦ ⟨p, q, j, j', i, i'⟩
              invFun := fun ⟨p, q, j, j', i, i'⟩ ↦ ⟨j, i, i', j', p, q⟩
              left_inv := fun ⟨_, _, _, _, _, _⟩ ↦ rfl
              right_inv := fun ⟨_, _, _, _, _, _⟩ ↦ rfl }
          exact Fintype.sum_equiv perm6 _ _ fun ⟨_, _, _, _, _, _⟩ ↦ rfl
      _ = ∑ p : Fin (n - s) → ι, ∑ q : Fin (n - s) → ι,
            (∏ c, A (p c) (q c)) * U'.det *
              ∑ j : Fin s → ι, ∑ j' : Fin (n - s) → ι,
                (genKronecker (Fin.append b p) (Fin.append j j') : R) *
                  ((∏ k, V'ᵀ (j k) (a k)) * ∏ c, V'ᵀ (j' c) (q c)) := by
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j' _ ↦ ?_
          have hinner : ∑ i, ∑ i', F j j' i i' p q =
              (∏ c, A (p c) (q c)) * ((∏ k, V' (a k) (j k)) * ∏ c, V' (q c) (j' c)) *
                ∑ i, ∑ i', (genKronecker (Fin.append j j') (Fin.append i i') : R) *
                  ((∏ k, U' (i k) (b k)) * ∏ c, U' (i' c) (p c)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i' _ ↦ by dsimp [F]; ring
          rw [hinner, sum_append_genKronecker_mul_prod hs U' j j' b p, genKronecker_symm]
          simp only [Matrix.transpose_apply]; ring
      _ = ∑ p : Fin (n - s) → ι, ∑ q : Fin (n - s) → ι,
            (genKronecker (Fin.append a q) (Fin.append b p) : R) *
              ∏ c, A (p c) (q c) := by
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          rw [sum_append_genKronecker_mul_prod hs V'ᵀ b p a q, Matrix.det_transpose,
            genKronecker_symm]
          calc
            (∏ c, A (p c) (q c)) * U'.det *
                ((genKronecker (Fin.append a q) (Fin.append b p) : R) * V'.det)
              = (genKronecker (Fin.append a q) (Fin.append b p) : R) *
                  (∏ c, A (p c) (q c)) * (U'.det * V'.det) := by ring
            _ = (genKronecker (Fin.append a q) (Fin.append b p) : R) *
                  ∏ c, A (p c) (q c) := by rw [hdetUV, mul_one]
  rw [hpull, hmain]

/-- Similarity covariance of the reduced complement of order $(r, s)$ for all $r \le s \le n$. -/
theorem reducedComplement_conj_unit {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [Algebra ℚ R] (U : (Matrix ι ι R)ˣ) (A : Matrix ι ι R) {r s : ℕ} (hrs : r ≤ s)
    (hs : s ≤ Fintype.card ι) (a b : Fin r → ι) :
    ∑ j : Fin r → ι, ∑ i : Fin r → ι,
      (∏ k : Fin r, ((U⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) (a k) (j k)) *
      reducedComplement ((U : Matrix ι ι R) * A * ((U⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R))
        s j i *
      (∏ k : Fin r, (U : Matrix ι ι R) (i k) (b k)) =
    reducedComplement A s a b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrs
  set U' : Matrix ι ι R := (U : Matrix ι ι R)
  set V' : Matrix ι ι R := ((U⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R)
  have h1 :
      ∑ m : Fin k → ι,
        reducedComplement A (r + k) (Fin.append a m) (Fin.append b m) =
      ∑ m : Fin k → ι,
        ∑ j : Fin r → ι, ∑ j₂ : Fin k → ι, ∑ i : Fin r → ι, ∑ i₂ : Fin k → ι,
          ((∏ c : Fin r, V' (a c) (j c)) * ∏ c : Fin k, V' (m c) (j₂ c)) *
          reducedComplement (U' * A * V') (r + k) (Fin.append j j₂) (Fin.append i i₂) *
          ((∏ c : Fin r, U' (i c) (b c)) * ∏ c : Fin k, U' (i₂ c) (m c)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← reducedComplement_self_conj_unit U A hs (Fin.append a m) (Fin.append b m)]
    let e : (Fin r → ι) × (Fin k → ι) ≃ (Fin (r + k) → ι) :=
      { toFun := fun p ↦ Fin.append p.1 p.2
        invFun := fun f ↦ (fun c ↦ f (Fin.castAdd k c), fun c ↦ f (Fin.natAdd r c))
        left_inv := fun ⟨p₁, p₂⟩ ↦ by ext c <;> simp
        right_inv := fun f ↦ by
          ext x
          exact Fin.addCases (fun c ↦ by simp) (fun c ↦ by simp) x }
    rw [← Fintype.sum_equiv e (fun p ↦ ∑ i : Fin (r + k) → ι,
        (∏ c : Fin (r + k), V' (Fin.append a m c) (e p c)) *
        reducedComplement (U' * A * V') (r + k) (e p) i *
        (∏ c : Fin (r + k), U' (i c) (Fin.append b m c))) _ (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [← Fintype.sum_equiv e (fun q ↦
        (∏ c : Fin (r + k), V' (Fin.append a m c) (Fin.append j j₂ c)) *
        reducedComplement (U' * A * V') (r + k) (Fin.append j j₂) (e q) *
        (∏ c : Fin (r + k), U' (e q c) (Fin.append b m c))) _ (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
    simp [e, Fin.prod_univ_add]
  have h2 :
      ∑ m : Fin k → ι,
        ∑ j : Fin r → ι, ∑ j₂ : Fin k → ι, ∑ i : Fin r → ι, ∑ i₂ : Fin k → ι,
          ((∏ c : Fin r, V' (a c) (j c)) * ∏ c : Fin k, V' (m c) (j₂ c)) *
          reducedComplement (U' * A * V') (r + k) (Fin.append j j₂) (Fin.append i i₂) *
          ((∏ c : Fin r, U' (i c) (b c)) * ∏ c : Fin k, U' (i₂ c) (m c)) =
      ∑ j : Fin r → ι, ∑ i : Fin r → ι,
        (∏ c : Fin r, V' (a c) (j c)) *
        (∑ j₂ : Fin k → ι,
          reducedComplement (U' * A * V') (r + k) (Fin.append j j₂) (Fin.append i j₂)) *
        (∏ c : Fin r, U' (i c) (b c)) := by
    have hcomm :
        ∑ m : Fin k → ι,
          ∑ j : Fin r → ι, ∑ j₂ : Fin k → ι, ∑ i : Fin r → ι, ∑ i₂ : Fin k → ι,
            ((∏ c : Fin r, V' (a c) (j c)) * ∏ c : Fin k, V' (m c) (j₂ c)) *
            reducedComplement (U' * A * V') (r + k) (Fin.append j j₂) (Fin.append i i₂) *
            ((∏ c : Fin r, U' (i c) (b c)) * ∏ c : Fin k, U' (i₂ c) (m c)) =
        ∑ j : Fin r → ι, ∑ i : Fin r → ι, ∑ j₂ : Fin k → ι, ∑ i₂ : Fin k → ι, ∑ m : Fin k → ι,
            ((∏ c : Fin r, V' (a c) (j c)) *
            reducedComplement (U' * A * V') (r + k) (Fin.append j j₂) (Fin.append i i₂) *
            (∏ c : Fin r, U' (i c) (b c))) *
            ((∏ c : Fin k, V' (m c) (j₂ c)) * ∏ c : Fin k, U' (i₂ c) (m c)) := by
      simp_rw [← Fintype.sum_prod_type']
      let perm5 : (Fin k → ι) × (Fin r → ι) × (Fin k → ι) × (Fin r → ι) × (Fin k → ι) ≃
          (Fin r → ι) × (Fin r → ι) × (Fin k → ι) × (Fin k → ι) × (Fin k → ι) :=
        { toFun := fun ⟨m, j, j₂, i, i₂⟩ ↦ ⟨j, i, j₂, i₂, m⟩
          invFun := fun ⟨j, i, j₂, i₂, m⟩ ↦ ⟨m, j, j₂, i, i₂⟩
          left_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl }
      exact Fintype.sum_equiv perm5 _ _ fun ⟨_, _, _, _, _⟩ ↦ by
        dsimp only [perm5, Equiv.coe_fn_mk]; ring
    rw [hcomm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner : ∀ j₂ : Fin k → ι,
        ∑ i₂ : Fin k → ι, ∑ m : Fin k → ι,
          ((∏ c : Fin r, V' (a c) (j c)) *
          reducedComplement (U' * A * V') (r + k) (Fin.append j j₂) (Fin.append i i₂) *
          (∏ c : Fin r, U' (i c) (b c))) *
          ((∏ c : Fin k, V' (m c) (j₂ c)) * ∏ c : Fin k, U' (i₂ c) (m c)) =
        (∏ c : Fin r, V' (a c) (j c)) *
          reducedComplement (U' * A * V') (r + k) (Fin.append j j₂) (Fin.append i j₂) *
          (∏ c : Fin r, U' (i c) (b c)) := fun j₂ ↦ by
      have hstep : ∀ i₂ : Fin k → ι,
          ∑ m : Fin k → ι,
            ((∏ c : Fin r, V' (a c) (j c)) *
            reducedComplement (U' * A * V') (r + k) (Fin.append j j₂) (Fin.append i i₂) *
            (∏ c : Fin r, U' (i c) (b c))) *
            ((∏ c : Fin k, V' (m c) (j₂ c)) * ∏ c : Fin k, U' (i₂ c) (m c)) =
          ((∏ c : Fin r, V' (a c) (j c)) *
            reducedComplement (U' * A * V') (r + k) (Fin.append j j₂) (Fin.append i i₂) *
            (∏ c : Fin r, U' (i c) (b c))) * (if i₂ = j₂ then 1 else 0) := fun i₂ ↦ by
        rw [← Finset.mul_sum, sum_prod_mul_prod_eq_ite U j₂ i₂]
      simp_rw [hstep]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum]
  have hcomb : (k.factorial : R) * reducedComplement A (r + k) a b =
      (k.factorial : R) *
        ∑ j : Fin r → ι, ∑ i : Fin r → ι,
          (∏ c : Fin r, V' (a c) (j c)) *
          reducedComplement (U' * A * V') (r + k) j i *
          (∏ c : Fin r, U' (i c) (b c)) := by
    rw [← sum_reducedComplement_append A hs a b, h1, h2]
    simp_rw [sum_reducedComplement_append (U' * A * V') hs]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hscale := congrArg (fun x ↦ algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * x) hcomb
  simp only [← mul_assoc, algebraMap_inv_factorial_mul, one_mul] at hscale
  exact hscale.symm

/-- Reciprocal similarity covariance expressing the reduced complement of $U A U^{-1}$ in terms of
that of $A$. -/
theorem reducedComplement_conj_unit_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [Algebra ℚ R] (U : (Matrix ι ι R)ˣ) (A : Matrix ι ι R) {r s : ℕ} (hrs : r ≤ s)
    (hs : s ≤ Fintype.card ι) (j i : Fin r → ι) :
    reducedComplement ((U : Matrix ι ι R) * A * ((U⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R)) s j i =
      ∑ a : Fin r → ι, ∑ b : Fin r → ι,
        (∏ k : Fin r, (U : Matrix ι ι R) (j k) (a k)) *
        reducedComplement A s a b *
        (∏ k : Fin r, ((U⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) (b k) (i k)) := by
  have h := reducedComplement_conj_unit U⁻¹
    ((U : Matrix ι ι R) * A * ((U⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R)) hrs hs j i
  have hconj : ((U⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) *
      ((U : Matrix ι ι R) * A * ((U⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R)) *
      (((U⁻¹)⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) = A := by
    simp only [inv_inv, Matrix.mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, Matrix.mul_one]
  rw [hconj, inv_inv] at h
  exact h.symm

end

end Papers.arxiv_2406_16340
