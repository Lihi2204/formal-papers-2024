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

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2406_16340.ReducedComplement

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Perm.Sign

/-!
# Contraction Identities for Reduced Complements of Minor Determinants

This module formalizes Section 4.2 of M. I. Krivoruchenko, *Eigenvectors in terms of reduced
complements of minor determinants* (`arXiv:2406.16340v1`): the contraction identities for the
product of a matrix with its reduced complement (Lemma 1, Eqs. `\label{great det}` and
`\label{great}`), the order-$s$ contraction identity (Corollary 1, Eq. `\label{corollary 1}`),
Jacobi's inverse minor formula (Remark 2), the $r = s$ and $r = 1$ specializations (Remark 3),
and vanishing under rank deficiency (Remark 4, Eq. `\label{CY = 0}`).

## Main declarations

* `reducedComplement_eq_sum_minorDet`: expansion of the reduced complement in terms of order-
  $(n - s)$ minor determinants.
* `sum_mul_reducedComplement_eq_sum_minorDet`: Lemma 1, Eq. `\label{great det}` (4.5), expressing
  the contraction $A_{j_r}^j (\underset{s}{\det}\,\mathbf{A})_{i_1\ldots i_{r-1} i}^{j_1\ldots
  j_{r-1} j_r}$ through minor determinants of order $n - s + 1$.
* `sum_mul_reducedComplement_eq_sum_reducedComplement_pred`: Lemma 1, Eq. `\label{great}` (4.6),
  expressing the same contraction through reduced complements of order $s - 1$.
* `sum_mul_reducedComplement_self`, `sum_mul_reducedComplement_one`: Remark 3 ($r = s$) and
  $r = 1$ specializations of Eq. `\label{great}`.
* `sum_prod_mul_reducedComplement`, `sum_minorDet_mul_reducedComplement`,
  `sum_orderEmb_minorDet_mul_reducedComplement`, `sum_powersetCard_minorDet_mul_reducedComplement`:
  Corollary 1, Eq. `\label{corollary 1}` (4.7), in entry-product, ordered-minor, strictly
  increasing tuple, and unordered-subset forms.
* `reducedComplement_eq_minorDet_mul_det_of_left_inv`,
  `reducedComplement_unit_eq_minorDet_inv_mul_det`,
  `reducedComplement_eq_minorDet_inv_mul_det_of_isUnit`,
  `reducedComplement_eq_minorDet_inv_mul_det`: Remark 2 (Jacobi inverse minor formula).
* `minorDet_eq_zero_of_rank_lt`, `minorDet_eq_zero_of_rank_le`,
  `reducedComplement_eq_zero_of_rank_lt`, `reducedComplement_eq_zero_of_lt_of_rank_le`,
  `sum_mul_reducedComplement_eq_zero_of_rank_le`,
  `sum_mul_reducedComplement_one_eq_zero_of_rank_le`: Remark 4 (Eq. `\label{CY = 0}`) vanishing of
  minors, lower-order reduced complements, and matrix-complement contractions under
  $\mathrm{rank}(\mathbf{A}) \le n - s$.

## Source correspondence

* `main.tex` (`arXiv:2406.16340v1`):
  Section 4.2 Lemma 1, Corollary 1,
  Remark 2 (Jacobi inverse minors), Remark 3 ($r = s$), Remark 4;
  Section 4.3 Eq. `\label{4.8}`.

## Formalization notes

None for the statements formalized in this module.
-/

namespace Papers.arxiv_2406_16340

open Matrix Equiv Finset

/-! ### Private algebraic and index-manipulation helpers -/

private lemma sign_mul_sign_ring {R : Type*} [CommRing R] {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

private lemma algebraMap_inv_factorial_mul {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) :
    algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * (k.factorial : R) = 1 := by
  have hne : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ hne, map_one]

private lemma algebraMap_inv_mul_factorial_cancel {R : Type*} [CommRing R] [Algebra ℚ R]
    (a b : ℕ) :
    algebraMap ℚ R (((a.factorial * b.factorial : ℚ))⁻¹) * (b.factorial : R) =
      algebraMap ℚ R ((a.factorial : ℚ)⁻¹) := by
  have hne : (b.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero b
  rw [← map_natCast (algebraMap ℚ R), ← map_mul]
  congr 1
  rw [mul_inv, mul_assoc, inv_mul_cancel₀ hne, mul_one]

private def finConsEquiv (ι : Type*) (k : ℕ) : ι × (Fin k → ι) ≃ (Fin (k + 1) → ι) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
  right_inv f := Fin.cons_self_tail f

private lemma append_snoc_eq_append_cons {ι : Type*} {a b : ℕ}
    (u : Fin a → ι) (x : ι) (v : Fin b → ι) :
    Fin.append (Fin.snoc u x) v =
      Fin.append u (Fin.cons x v) ∘ Fin.cast (show (a + 1) + b = a + (b + 1) by omega) := by
  ext t
  refine Fin.addCases (fun y ↦ ?_) (fun z ↦ ?_) t
  · refine Fin.lastCases ?_ (fun y' ↦ ?_) y
    · simp only [Fin.append_left, Fin.snoc_last, Function.comp_apply]
      have hval : Fin.cast (show (a + 1) + b = a + (b + 1) by omega)
          (Fin.castAdd b (Fin.last a)) = Fin.natAdd a (0 : Fin (b + 1)) := Fin.ext (by simp)
      rw [hval, Fin.append_right, Fin.cons_zero]
    · simp only [Fin.append_left, Fin.snoc_castSucc, Function.comp_apply]
      have hval : Fin.cast (show (a + 1) + b = a + (b + 1) by omega)
          (Fin.castAdd b y'.castSucc) = Fin.castAdd (b + 1) y' := Fin.ext (by simp)
      rw [hval, Fin.append_left]
  · simp only [Fin.append_right, Function.comp_apply]
    have hval : Fin.cast (show (a + 1) + b = a + (b + 1) by omega)
        (Fin.natAdd (a + 1) z) = Fin.natAdd a z.succ := Fin.ext (by simp; omega)
    rw [hval, Fin.append_right, Fin.cons_succ]

private lemma genKronecker_append_snoc {ι : Type*} [DecidableEq ι] {a b : ℕ}
    (u w : Fin a → ι) (x y : ι) (v z : Fin b → ι) :
    genKronecker (Fin.append (Fin.snoc u x) v) (Fin.append (Fin.snoc w y) z) =
      genKronecker (Fin.append u (Fin.cons x v)) (Fin.append w (Fin.cons y z)) := by
  rw [append_snoc_eq_append_cons u x v, append_snoc_eq_append_cons w y z,
    genKronecker_cast (show a + (b + 1) = (a + 1) + b by omega)]

private lemma genKronecker_append_comm {ι : Type*} [DecidableEq ι] {a b : ℕ}
    (j₁ i₁ : Fin a → ι) (j₂ i₂ : Fin b → ι) :
    genKronecker (Fin.append j₁ j₂) (Fin.append i₁ i₂) =
      genKronecker (Fin.append j₂ j₁) (Fin.append i₂ i₁) := by
  let e : Fin (b + a) ≃ Fin (a + b) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin b) (Fin a)).trans finSumFinEquiv)
  let σ : Equiv.Perm (Fin (a + b)) := (Fin.castOrderIso (Nat.add_comm a b)).toEquiv.trans e
  have he_eq : ∀ x, e x = σ (Fin.cast (Nat.add_comm b a) x) := fun x ↦ by simp [σ]
  have h1 : Fin.append j₂ j₁ = (Fin.append j₁ j₂ ∘ σ) ∘ Fin.cast (Nat.add_comm b a) := by
    ext x
    change Fin.append j₂ j₁ x = Fin.append j₁ j₂ (σ (Fin.cast (Nat.add_comm b a) x))
    rw [← he_eq]
    refine Fin.addCases (fun u ↦ ?_) (fun v ↦ ?_) x
    · simp [e, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_apply_right]
    · simp [e, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_left]
  have h2 : Fin.append i₂ i₁ = (Fin.append i₁ i₂ ∘ σ) ∘ Fin.cast (Nat.add_comm b a) := by
    ext x
    change Fin.append i₂ i₁ x = Fin.append i₁ i₂ (σ (Fin.cast (Nat.add_comm b a) x))
    rw [← he_eq]
    refine Fin.addCases (fun u ↦ ?_) (fun v ↦ ?_) x
    · simp [e, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_apply_right]
    · simp [e, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_left]
  rw [h1, h2, genKronecker_cast (Nat.add_comm a b), genKronecker_comp_perm_both]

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

private lemma sum_genKronecker_mul_genKronecker_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s t : ℕ} (j₁ : Fin s → ι) (l : Fin t → ι) (i : Fin (s + t) → ι) :
    ∑ m : Fin t → ι, genKronecker l m * genKronecker (Fin.append j₁ m) i =
      (t.factorial : ℤ) * genKronecker (Fin.append j₁ l) i := by
  have h := antisymmetrize_of_alternating (R := ℤ)
    (T := fun m : Fin t → ι ↦ genKronecker (Fin.append j₁ m) i)
    (fun m σ ↦ by
      let σ' : Equiv.Perm (Fin (s + t)) :=
        Equiv.permCongr finSumFinEquiv (Equiv.sumCongr (Equiv.refl (Fin s)) σ)
      have happ : Fin.append j₁ (m ∘ σ) = Fin.append j₁ m ∘ σ' := by
        ext x
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) x
        · simp [σ', Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
            finSumFinEquiv_apply_left]
        · simp [σ', Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
            finSumFinEquiv_apply_right]
      have hsign : Equiv.Perm.sign σ' = Equiv.Perm.sign σ := by
        simp [σ', Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
      rw [happ, genKronecker_comp_perm_left, hsign]; rfl)
    (fun m hm ↦ genKronecker_eq_zero_of_not_injective_left fun hinj ↦
      hm fun a b hab ↦ Fin.natAdd_injective t s
        (hinj (show Fin.append j₁ m (Fin.natAdd s a) = Fin.append j₁ m (Fin.natAdd s b) by
          simpa using hab)))
    l
  rw [antisymmetrize_def] at h
  simpa [genKronecker_symm] using h

private lemma genKronecker_swap_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r' s : ℕ} (hr' : r' + 1 ≤ s) (hs : s ≤ Fintype.card ι)
    (j' i' : Fin r' → ι) (j i : ι) (l : Fin (s - (r' + 1)) → ι) (k' : Fin (s - 1) → ι)
    (i'' : Fin (Fintype.card ι - s) → ι)
    (M u : Fin (Fintype.card ι - s + 1) → ι) :
    genKronecker (Fin.append (Fin.append j' l) M)
        (Fin.append (Fin.append i' l) (Fin.cons i i'')) *
      genKronecker (Fin.append k' (Fin.cons j i'')) (Fin.append k' u) =
    genKronecker (Fin.append (Fin.snoc k' j) i'')
        (Fin.append (Fin.snoc (Fin.append i' l ∘ Fin.cast (by omega)) i) i'') *
      genKronecker (Fin.append (Fin.append j' l ∘ Fin.cast (by omega)) M)
        (Fin.append k' u) := by
  let k := Fintype.card ι - s
  let m := s - (r' + 1)
  have hrm : r' + m = s - 1 := by omega
  have hn1 : (r' + m) + (k + 1) = Fintype.card ι := by omega
  have hn2 : (s - 1) + (k + 1) = Fintype.card ι := by omega
  have hn3 : ((s - 1) + 1) + k = Fintype.card ι := by omega
  let jl : Fin (s - 1) → ι := Fin.append j' l ∘ Fin.cast hrm.symm
  let il : Fin (s - 1) → ι := Fin.append i' l ∘ Fin.cast hrm.symm
  let J₁ : Fin (Fintype.card ι) → ι := Fin.append jl M ∘ Fin.cast hn2.symm
  let I₁ : Fin (Fintype.card ι) → ι := Fin.append (Fin.snoc il i) i'' ∘ Fin.cast hn3.symm
  let J₂ : Fin (Fintype.card ι) → ι := Fin.append (Fin.snoc k' j) i'' ∘ Fin.cast hn3.symm
  let I₂ : Fin (Fintype.card ι) → ι := Fin.append k' u ∘ Fin.cast hn2.symm
  have hJ₁ : Fin.append (Fin.append j' l) M ∘ Fin.cast hn1.symm = J₁ := by
    ext x
    change Fin.append (Fin.append j' l) M (Fin.cast hn1.symm x) =
      Fin.append jl M (Fin.cast hn2.symm x)
    generalize hy : Fin.cast hn2.symm x = y
    refine Fin.addCases (fun a ha ↦ ?_) (fun b hb ↦ ?_) y hy
    · have hx : Fin.cast hn1.symm x = Fin.castAdd (k + 1) (Fin.cast hrm.symm a) :=
        Fin.ext (by simpa [Fin.val_cast] using congrArg Fin.val ha)
      rw [hx, Fin.append_left, Fin.append_left]; rfl
    · have hx : Fin.cast hn1.symm x = Fin.natAdd (r' + m) b :=
        Fin.ext (by have hv := congrArg Fin.val hb; simp only [Fin.val_cast, Fin.val_natAdd] at hv ⊢
                    omega)
      rw [hx, Fin.append_right, Fin.append_right]
  have hI₁ : Fin.append (Fin.append i' l) (Fin.cons i i'') ∘ Fin.cast hn1.symm = I₁ := by
    ext x
    change Fin.append (Fin.append i' l) (Fin.cons i i'') (Fin.cast hn1.symm x) =
      Fin.append (Fin.snoc il i) i'' (Fin.cast hn3.symm x)
    rw [append_snoc_eq_append_cons il i i'']
    have hcc : Fin.cast (show ((s - 1) + 1) + k = (s - 1) + (k + 1) by omega)
        (Fin.cast hn3.symm x) = Fin.cast hn2.symm x := Fin.ext (by simp)
    rw [Function.comp_apply, hcc]
    generalize hy : Fin.cast hn2.symm x = y
    refine Fin.addCases (fun a ha ↦ ?_) (fun b hb ↦ ?_) y hy
    · have hx : Fin.cast hn1.symm x = Fin.castAdd (k + 1) (Fin.cast hrm.symm a) :=
        Fin.ext (by simpa [Fin.val_cast] using congrArg Fin.val ha)
      rw [hx, Fin.append_left, Fin.append_left]; rfl
    · have hx : Fin.cast hn1.symm x = Fin.natAdd (r' + m) b :=
        Fin.ext (by have hv := congrArg Fin.val hb; simp only [Fin.val_cast, Fin.val_natAdd] at hv ⊢
                    omega)
      rw [hx, Fin.append_right, Fin.append_right]
  have hJ₂ : Fin.append k' (Fin.cons j i'') ∘ Fin.cast hn2.symm = J₂ := by
    ext x
    change Fin.append k' (Fin.cons j i'') (Fin.cast hn2.symm x) =
      Fin.append (Fin.snoc k' j) i'' (Fin.cast hn3.symm x)
    rw [append_snoc_eq_append_cons k' j i'']
    exact congrArg (Fin.append k' (Fin.cons j i'')) (Fin.ext (by simp))
  have h1 : genKronecker (Fin.append (Fin.append j' l) M)
      (Fin.append (Fin.append i' l) (Fin.cons i i'')) = genKronecker J₁ I₁ := by
    rw [← hJ₁, ← hI₁, genKronecker_cast hn1]
  have h2 : genKronecker (Fin.append k' (Fin.cons j i'')) (Fin.append k' u) =
      genKronecker J₂ I₂ := by
    rw [← hJ₂, show I₂ = Fin.append k' u ∘ Fin.cast hn2.symm from rfl, genKronecker_cast hn2]
  have h3 : genKronecker J₂ I₁ =
      genKronecker (Fin.append (Fin.snoc k' j) i'') (Fin.append (Fin.snoc il i) i'') := by
    exact genKronecker_cast hn3 (Fin.append (Fin.snoc k' j) i'') (Fin.append (Fin.snoc il i) i'')
  have h4 : genKronecker J₁ I₂ = genKronecker (Fin.append jl M) (Fin.append k' u) := by
    exact genKronecker_cast hn2 (Fin.append jl M) (Fin.append k' u)
  rw [h1, h2, genKronecker_mul_swap_card J₁ I₁ J₂ I₂, h3, h4]

private lemma snoc_elim0_eq_singleton {ι : Type*} (x : ι) :
    Fin.snoc (Fin.elim0 : Fin 0 → ι) x = ![x] := by
  ext a
  fin_cases a
  rfl

public section

/-! ### Minor-determinant expansion and Section 4.2, Lemma 1 (Eq. `\label{great det}`) -/

/-- Expansion of the reduced complement of order $(r, s)$ in terms of minor determinants of order
$n - s$:
$(\underset{s}{\det}\,\mathbf{A})_{i_1\ldots i_r}^{j_1\ldots j_r} =
\frac{1}{(n-s)!(n-s)!} \sum_{i', j'} \delta_{i_1\ldots i_r i'}^{j_1\ldots j_r j'}
(\det \mathbf{A})_{j'}^{i'}$. -/
theorem reducedComplement_eq_sum_minorDet {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [Algebra ℚ R] (A : Matrix ι ι R) (s : ℕ) {r : ℕ} (j i : Fin r → ι) :
    reducedComplement A s j i =
      algebraMap ℚ R (((Fintype.card ι - s).factorial *
          (Fintype.card ι - s).factorial : ℚ)⁻¹) *
        ∑ i' : Fin (Fintype.card ι - s) → ι, ∑ j' : Fin (Fintype.card ι - s) → ι,
          (genKronecker (Fin.append j j') (Fin.append i i') : R) * minorDet A i' j' := by
  rw [reducedComplement_def]
  set k := Fintype.card ι - s
  have hinner : ∀ i' : Fin k → ι,
      ∑ j' : Fin k → ι,
        (genKronecker (Fin.append j j') (Fin.append i i') : R) * minorDet A i' j' =
      (k.factorial : R) *
        ∑ l : Fin k → ι,
          (genKronecker (Fin.append j l) (Fin.append i i') : R) *
            ∏ a : Fin k, A (i' a) (l a) := fun i' ↦ by
    have hexp :
        ∑ j' : Fin k → ι,
          (genKronecker (Fin.append j j') (Fin.append i i') : R) * minorDet A i' j' =
        ∑ j' : Fin k → ι, ∑ l : Fin k → ι,
          ((genKronecker l j' : R) * (genKronecker (Fin.append j j') (Fin.append i i') : R)) *
            ∏ a : Fin k, A (i' a) (l a) := by
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [minorDet_eq_antisymmetrize, antisymmetrize_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hexp, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_mul, ← mul_assoc]
    congr 1
    have hsum := congrArg (Int.cast (R := R))
      (sum_genKronecker_mul_genKronecker_right j l (Fin.append i i'))
    simpa [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hsum
  simp_rw [hinner, ← Finset.mul_sum, ← mul_assoc, algebraMap_inv_mul_factorial_cancel]

/-- **Section 4.2, Lemma 1 (Eq. `\label{great det}` / (4.5))**:
Contraction of the covariant index of `A` with one contravariant index of the reduced complement
of order $(r' + 1, s)$ expressed as an alternating sum of minor determinants of order $n - s + 1$.
-/
theorem sum_mul_reducedComplement_eq_sum_minorDet {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) (s : ℕ) {r' : ℕ}
    (j' i' : Fin r' → ι) (j i : ι) :
    ∑ jr : ι, A j jr * reducedComplement A s (Fin.snoc j' jr) (Fin.snoc i' i) =
      algebraMap ℚ R (((Fintype.card ι - s).factorial *
          (Fintype.card ι - s + 1).factorial : ℚ)⁻¹) *
        ∑ js : ι, ∑ i'' : Fin (Fintype.card ι - s) → ι, ∑ j'' : Fin (Fintype.card ι - s) → ι,
          (genKronecker (Fin.append (Fin.snoc j' js) j'') (Fin.append (Fin.snoc i' i) i'') : R) *
            minorDet A (Fin.cons j i'') (Fin.cons js j'') := by
  set k := Fintype.card ι - s
  have hlhs :
      ∑ jr : ι, A j jr * reducedComplement A s (Fin.snoc j' jr) (Fin.snoc i' i) =
      algebraMap ℚ R ((k.factorial : ℚ)⁻¹) *
        ∑ i'' : Fin k → ι, ∑ m : Fin (k + 1) → ι,
          (genKronecker (Fin.append j' m) (Fin.append i' (Fin.cons i i'')) : R) *
            ∏ b : Fin (k + 1), A ((Fin.cons j i'' : Fin (k + 1) → ι) b) (m b) := by
    simp_rw [reducedComplement_def]
    have hpull :
        ∑ jr : ι, A j jr * (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) *
          ∑ i'' : Fin k → ι, ∑ j'' : Fin k → ι,
            (genKronecker (Fin.append (Fin.snoc j' jr) j'')
              (Fin.append (Fin.snoc i' i) i'') : R) *
            ∏ a : Fin k, A (i'' a) (j'' a)) =
        algebraMap ℚ R ((k.factorial : ℚ)⁻¹) *
          ∑ i'' : Fin k → ι, ∑ jr : ι, ∑ j'' : Fin k → ι,
            (genKronecker (Fin.append (Fin.snoc j' jr) j'')
              (Fin.append (Fin.snoc i' i) i'') : R) *
            (A j jr * ∏ a : Fin k, A (i'' a) (j'' a)) := by
      have h1 :
          ∑ jr : ι, A j jr * (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) *
            ∑ i'' : Fin k → ι, ∑ j'' : Fin k → ι,
              (genKronecker (Fin.append (Fin.snoc j' jr) j'')
                (Fin.append (Fin.snoc i' i) i'') : R) *
              ∏ a : Fin k, A (i'' a) (j'' a)) =
          algebraMap ℚ R ((k.factorial : ℚ)⁻¹) *
            ∑ jr : ι, ∑ i'' : Fin k → ι, ∑ j'' : Fin k → ι,
              (genKronecker (Fin.append (Fin.snoc j' jr) j'')
                (Fin.append (Fin.snoc i' i) i'') : R) *
              (A j jr * ∏ a : Fin k, A (i'' a) (j'' a)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun jr _ ↦ ?_
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i'' _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j'' _ ↦ by ring
      rw [h1, Finset.sum_comm]
    rw [hpull]
    congr 1
    refine Finset.sum_congr rfl fun i'' _ ↦ ?_
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (finConsEquiv ι k) _ _ fun ⟨jr, j''⟩ ↦ by
      dsimp only [finConsEquiv, Equiv.coe_fn_mk]
      rw [genKronecker_append_snoc, Fin.prod_univ_succ]
      simp
  have hrhs :
      ∑ js : ι, ∑ i'' : Fin k → ι, ∑ j'' : Fin k → ι,
        (genKronecker (Fin.append (Fin.snoc j' js) j'') (Fin.append (Fin.snoc i' i) i'') : R) *
          minorDet A (Fin.cons j i'') (Fin.cons js j'') =
      ((k + 1).factorial : R) *
        ∑ i'' : Fin k → ι, ∑ l : Fin (k + 1) → ι,
          (genKronecker (Fin.append j' l) (Fin.append i' (Fin.cons i i'')) : R) *
            ∏ b : Fin (k + 1), A ((Fin.cons j i'' : Fin (k + 1) → ι) b) (l b) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i'' _ ↦ ?_
    have hpair :
        ∑ js : ι, ∑ j'' : Fin k → ι,
          (genKronecker (Fin.append (Fin.snoc j' js) j'')
            (Fin.append (Fin.snoc i' i) i'') : R) *
          minorDet A (Fin.cons j i'') (Fin.cons js j'') =
        ∑ m : Fin (k + 1) → ι,
          (genKronecker (Fin.append j' m) (Fin.append i' (Fin.cons i i'')) : R) *
            minorDet A (Fin.cons j i'') m := by
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (finConsEquiv ι k) _ _ fun ⟨js, j''⟩ ↦ by
        dsimp only [finConsEquiv, Equiv.coe_fn_mk]
        rw [genKronecker_append_snoc]
    rw [hpair]
    have hexp :
        ∑ m : Fin (k + 1) → ι,
          (genKronecker (Fin.append j' m) (Fin.append i' (Fin.cons i i'')) : R) *
            minorDet A (Fin.cons j i'') m =
        ∑ m : Fin (k + 1) → ι, ∑ l : Fin (k + 1) → ι,
          ((genKronecker l m : R) *
            (genKronecker (Fin.append j' m) (Fin.append i' (Fin.cons i i'')) : R)) *
            ∏ b : Fin (k + 1), A ((Fin.cons j i'' : Fin (k + 1) → ι) b) (l b) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [minorDet_eq_antisymmetrize, antisymmetrize_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hexp, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_mul, ← mul_assoc]
    congr 1
    have hsum := congrArg (Int.cast (R := R))
      (sum_genKronecker_mul_genKronecker_right j' l (Fin.append i' (Fin.cons i i'')))
    simpa [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hsum
  rw [hlhs, hrhs, ← mul_assoc, algebraMap_inv_mul_factorial_cancel]

/-! ### Section 4.2, Lemma 1 (Eq. `\label{great}`), Remark 3, and $r = 1$ specialization -/

/-- **Section 4.2, Lemma 1 (Eq. `\label{great}` / (4.6))**:
Contraction of the covariant index of `A` with one contravariant index of the reduced complement
of order $(r' + 1, s)$ expressed as an alternating sum of reduced complements of order $s - 1$. -/
theorem sum_mul_reducedComplement_eq_sum_reducedComplement_pred {ι R : Type*} [Fintype ι]
    [DecidableEq ι] [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) {r' s : ℕ}
    (hr' : r' + 1 ≤ s) (hs : s ≤ Fintype.card ι) (j' i' : Fin r' → ι) (j i : ι) :
    ∑ jr : ι, A j jr * reducedComplement A s (Fin.snoc j' jr) (Fin.snoc i' i) =
      algebraMap ℚ R ((((s - 1).factorial * (s - (r' + 1)).factorial : ℚ))⁻¹) *
        ∑ k : Fin (s - 1) → ι, ∑ l : Fin (s - (r' + 1)) → ι,
          (genKronecker (Fin.snoc k j)
            (Fin.snoc (Fin.append i' l ∘ Fin.cast (by omega)) i) : R) *
          reducedComplement A (s - 1) (Fin.append j' l ∘ Fin.cast (by omega)) k := by
  set n := Fintype.card ι
  set k := n - s
  set m := s - (r' + 1)
  have hrm : r' + m = s - 1 := by omega
  have hk1 : k + 1 = n - (s - 1) := by omega
  rw [sum_mul_reducedComplement_eq_sum_minorDet A s j' i' j i]
  -- Step 1: Group `(js, j'')` into `M : Fin (k + 1) → ι` and expand `minorDet` on rows via `u`.
  have hstep1 :
      ∑ js : ι, ∑ i'' : Fin k → ι, ∑ j'' : Fin k → ι,
        (genKronecker (Fin.append (Fin.snoc j' js) j'') (Fin.append (Fin.snoc i' i) i'') : R) *
          minorDet A (Fin.cons j i'') (Fin.cons js j'') =
      ∑ i'' : Fin k → ι, ∑ M : Fin (k + 1) → ι, ∑ u : Fin (k + 1) → ι,
        (genKronecker (Fin.append j' M) (Fin.append i' (Fin.cons i i'')) : R) *
          (genKronecker (Fin.cons j i'') u : R) *
          ∏ b : Fin (k + 1), A (u b) (M b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i'' _ ↦ ?_
    have hpair :
        ∑ js : ι, ∑ j'' : Fin k → ι,
          (genKronecker (Fin.append (Fin.snoc j' js) j'')
            (Fin.append (Fin.snoc i' i) i'') : R) *
          minorDet A (Fin.cons j i'') (Fin.cons js j'') =
        ∑ M : Fin (k + 1) → ι,
          (genKronecker (Fin.append j' M) (Fin.append i' (Fin.cons i i'')) : R) *
            minorDet A (Fin.cons j i'') M := by
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (finConsEquiv ι k) _ _ fun ⟨js, j''⟩ ↦ by
        dsimp only [finConsEquiv, Equiv.coe_fn_mk]
        rw [genKronecker_append_snoc]
    rw [hpair]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [← minorDet_transpose, minorDet_eq_antisymmetrize, antisymmetrize_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [genKronecker_symm u (Fin.cons j i''), mul_assoc]; rfl
  -- Step 2: Expand both Kronecker symbols to full order `n` and swap via
  -- `genKronecker_mul_swap_card` (`genKronecker_swap_step`).
  have hexp_prod : ∀ (i'' : Fin k → ι) (M u : Fin (k + 1) → ι),
      (m.factorial : R) * ((s - 1).factorial : R) *
        ((genKronecker (Fin.append j' M) (Fin.append i' (Fin.cons i i'')) : R) *
          (genKronecker (Fin.cons j i'') u : R)) =
      ∑ k' : Fin (s - 1) → ι, ∑ l : Fin m → ι,
        (genKronecker (Fin.append (Fin.snoc k' j) i'')
          (Fin.append (Fin.snoc (Fin.append i' l ∘ Fin.cast hrm.symm) i) i'') : R) *
        (genKronecker (Fin.append (Fin.append j' l ∘ Fin.cast hrm.symm) M)
          (Fin.append k' u) : R) := fun i'' M u ↦ by
    have h1 : (m.factorial : ℤ) *
        genKronecker (Fin.append j' M) (Fin.append i' (Fin.cons i i'')) =
        ∑ l : Fin m → ι,
          genKronecker (Fin.append (Fin.append j' l) M)
            (Fin.append (Fin.append i' l) (Fin.cons i i'')) := by
      have hsum := sum_genKronecker_append (k := m) (Fin.append j' M)
        (Fin.append i' (Fin.cons i i''))
      have hsub : n - (r' + (k + 1)) = m := by omega
      rw [show Fintype.card ι = n from rfl, hsub, Nat.descFactorial_self] at hsum
      rw [← hsum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      exact genKronecker_append_assoc_swap j' i' M (Fin.cons i i'') l l
    have h2 : ((s - 1).factorial : ℤ) * genKronecker (Fin.cons j i'') u =
        ∑ k' : Fin (s - 1) → ι,
          genKronecker (Fin.append k' (Fin.cons j i'')) (Fin.append k' u) := by
      have hsum := sum_genKronecker_append (k := s - 1) (Fin.cons j i'') u
      have hsub : n - (k + 1) = s - 1 := by omega
      rw [show Fintype.card ι = n from rfl, hsub, Nat.descFactorial_self] at hsum
      rw [← hsum]
      refine Finset.sum_congr rfl fun k' _ ↦ genKronecker_append_comm _ _ _ _
    have h12 : (m.factorial : ℤ) * ((s - 1).factorial : ℤ) *
        (genKronecker (Fin.append j' M) (Fin.append i' (Fin.cons i i'')) *
          genKronecker (Fin.cons j i'') u) =
        ∑ k' : Fin (s - 1) → ι, ∑ l : Fin m → ι,
          genKronecker (Fin.append (Fin.snoc k' j) i'')
            (Fin.append (Fin.snoc (Fin.append i' l ∘ Fin.cast hrm.symm) i) i'') *
          genKronecker (Fin.append (Fin.append j' l ∘ Fin.cast hrm.symm) M)
            (Fin.append k' u) := by
      calc
        (m.factorial : ℤ) * ((s - 1).factorial : ℤ) *
            (genKronecker (Fin.append j' M) (Fin.append i' (Fin.cons i i'')) *
              genKronecker (Fin.cons j i'') u)
          = ((m.factorial : ℤ) *
              genKronecker (Fin.append j' M) (Fin.append i' (Fin.cons i i''))) *
            (((s - 1).factorial : ℤ) * genKronecker (Fin.cons j i'') u) := by ring
        _ = (∑ l : Fin m → ι,
              genKronecker (Fin.append (Fin.append j' l) M)
                (Fin.append (Fin.append i' l) (Fin.cons i i''))) *
            (∑ k' : Fin (s - 1) → ι,
              genKronecker (Fin.append k' (Fin.cons j i'')) (Fin.append k' u)) := by rw [h1, h2]
        _ = ∑ k' : Fin (s - 1) → ι, ∑ l : Fin m → ι,
              genKronecker (Fin.append (Fin.append j' l) M)
                (Fin.append (Fin.append i' l) (Fin.cons i i'')) *
              genKronecker (Fin.append k' (Fin.cons j i'')) (Fin.append k' u) := by
            rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            exact Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun l _ ↦
              genKronecker_swap_step hr' hs j' i' j i l k' i'' M u
    simpa [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using congrArg (Int.cast (R := R)) h12
  -- Step 3: Evaluate the reordered 5-fold sum: sum over `i''` gives `k! * δ`,
  -- sum over `(u, M)` gives `(k + 1)! * reducedComplement A (s - 1)`.
  have hstep3 :
      ((s - 1).factorial : R) * (m.factorial : R) *
        (∑ i'' : Fin k → ι, ∑ M : Fin (k + 1) → ι, ∑ u : Fin (k + 1) → ι,
          (genKronecker (Fin.append j' M) (Fin.append i' (Fin.cons i i'')) : R) *
            (genKronecker (Fin.cons j i'') u : R) *
            ∏ b : Fin (k + 1), A (u b) (M b)) =
      (k.factorial : R) * ((k + 1).factorial : R) *
        ∑ k' : Fin (s - 1) → ι, ∑ l : Fin m → ι,
          (genKronecker (Fin.snoc k' j)
            (Fin.snoc (Fin.append i' l ∘ Fin.cast hrm.symm) i) : R) *
          reducedComplement A (s - 1) (Fin.append j' l ∘ Fin.cast hrm.symm) k' := by
    let F : (Fin k → ι) → (Fin (k + 1) → ι) → (Fin (k + 1) → ι) →
        (Fin (s - 1) → ι) → (Fin m → ι) → R :=
      fun i'' M u k' l ↦
        (genKronecker (Fin.append (Fin.snoc k' j) i'')
          (Fin.append (Fin.snoc (Fin.append i' l ∘ Fin.cast hrm.symm) i) i'') : R) *
        (genKronecker (Fin.append (Fin.append j' l ∘ Fin.cast hrm.symm) M)
          (Fin.append k' u) : R) *
        ∏ b : Fin (k + 1), A (u b) (M b)
    have hL :
        ((s - 1).factorial : R) * (m.factorial : R) *
          (∑ i'' : Fin k → ι, ∑ M : Fin (k + 1) → ι, ∑ u : Fin (k + 1) → ι,
            (genKronecker (Fin.append j' M) (Fin.append i' (Fin.cons i i'')) : R) *
              (genKronecker (Fin.cons j i'') u : R) *
              ∏ b : Fin (k + 1), A (u b) (M b)) =
        ∑ i'' : Fin k → ι, ∑ M : Fin (k + 1) → ι, ∑ u : Fin (k + 1) → ι,
          ∑ k' : Fin (s - 1) → ι, ∑ l : Fin m → ι, F i'' M u k' l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i'' _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hmul : ((s - 1).factorial : R) * (m.factorial : R) *
          ((genKronecker (Fin.append j' M) (Fin.append i' (Fin.cons i i'')) : R) *
            (genKronecker (Fin.cons j i'') u : R) *
            ∏ b : Fin (k + 1), A (u b) (M b)) =
          ((m.factorial : R) * ((s - 1).factorial : R) *
            ((genKronecker (Fin.append j' M) (Fin.append i' (Fin.cons i i'')) : R) *
              (genKronecker (Fin.cons j i'') u : R))) *
            ∏ b : Fin (k + 1), A (u b) (M b) := by ring
      rw [hmul, hexp_prod i'' M u, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k' _ ↦ Finset.sum_mul ..
    have hcomm :
        ∑ i'' : Fin k → ι, ∑ M : Fin (k + 1) → ι, ∑ u : Fin (k + 1) → ι,
          ∑ k' : Fin (s - 1) → ι, ∑ l : Fin m → ι, F i'' M u k' l =
        ∑ k' : Fin (s - 1) → ι, ∑ l : Fin m → ι, ∑ i'' : Fin k → ι,
          ∑ u : Fin (k + 1) → ι, ∑ M : Fin (k + 1) → ι, F i'' M u k' l := by
      simp_rw [← Fintype.sum_prod_type']
      let perm5 : (Fin k → ι) × (Fin (k + 1) → ι) × (Fin (k + 1) → ι) ×
          (Fin (s - 1) → ι) × (Fin m → ι) ≃
        (Fin (s - 1) → ι) × (Fin m → ι) × (Fin k → ι) ×
          (Fin (k + 1) → ι) × (Fin (k + 1) → ι) :=
        { toFun := fun ⟨i'', M, u, k', l⟩ ↦ ⟨k', l, i'', u, M⟩
          invFun := fun ⟨k', l, i'', u, M⟩ ↦ ⟨i'', M, u, k', l⟩
          left_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl }
      exact Fintype.sum_equiv perm5 _ _ fun ⟨_, _, _, _, _⟩ ↦ rfl
    rw [hL, hcomm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hfact :
        ∑ i'' : Fin k → ι, ∑ u : Fin (k + 1) → ι, ∑ M : Fin (k + 1) → ι, F i'' M u k' l =
        (∑ i'' : Fin k → ι,
          (genKronecker (Fin.append (Fin.snoc k' j) i'')
            (Fin.append (Fin.snoc (Fin.append i' l ∘ Fin.cast hrm.symm) i) i'') : R)) *
        (∑ u : Fin (k + 1) → ι, ∑ M : Fin (k + 1) → ι,
          (genKronecker (Fin.append (Fin.append j' l ∘ Fin.cast hrm.symm) M)
            (Fin.append k' u) : R) * ∏ b : Fin (k + 1), A (u b) (M b)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i'' _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ ↦ by dsimp only [F]; ring
    rw [hfact]
    have hi'' :
        ∑ i'' : Fin k → ι,
          (genKronecker (Fin.append (Fin.snoc k' j) i'')
            (Fin.append (Fin.snoc (Fin.append i' l ∘ Fin.cast hrm.symm) i) i'') : R) =
        (k.factorial : R) *
          (genKronecker (Fin.snoc k' j)
            (Fin.snoc (Fin.append i' l ∘ Fin.cast hrm.symm) i) : R) := by
      have hsum := congrArg (Int.cast (R := R))
        (sum_genKronecker_append (k := k) (Fin.snoc k' j)
          (Fin.snoc (Fin.append i' l ∘ Fin.cast hrm.symm) i))
      have hsub : n - ((s - 1) + 1) = k := by omega
      rw [show Fintype.card ι = n from rfl, hsub, Nat.descFactorial_self] at hsum
      simpa [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hsum
    have hrc :
        ∑ u : Fin (k + 1) → ι, ∑ M : Fin (k + 1) → ι,
          (genKronecker (Fin.append (Fin.append j' l ∘ Fin.cast hrm.symm) M)
            (Fin.append k' u) : R) * ∏ b : Fin (k + 1), A (u b) (M b) =
        ((k + 1).factorial : R) *
          reducedComplement A (s - 1) (Fin.append j' l ∘ Fin.cast hrm.symm) k' := by
      rw [reducedComplement_def, ← mul_assoc]
      have hcancel : ((k + 1).factorial : R) *
          algebraMap ℚ R (((n - (s - 1)).factorial : ℚ)⁻¹) = 1 := by
        rw [← hk1, mul_comm, algebraMap_inv_factorial_mul]
      rw [hcancel, one_mul]
      let ec : (Fin (k + 1) → ι) ≃ (Fin (n - (s - 1)) → ι) :=
        Equiv.arrowCongr (Fin.castOrderIso hk1).toEquiv (Equiv.refl ι)
      refine Fintype.sum_equiv ec _ _ fun u ↦ ?_
      refine Fintype.sum_equiv ec _ _ fun M ↦ ?_
      have hlen : (s - 1) + (k + 1) = (s - 1) + (n - (s - 1)) := by omega
      have hM : Fin.append (Fin.append j' l ∘ Fin.cast hrm.symm) (ec M) =
          Fin.append (Fin.append j' l ∘ Fin.cast hrm.symm) M ∘ Fin.cast hlen.symm := by
        ext x
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) x
        · have hx : Fin.cast hlen.symm (Fin.castAdd (n - (s - 1)) a) = Fin.castAdd (k + 1) a :=
            Fin.ext (by simp)
          rw [Function.comp_apply, hx, Fin.append_left, Fin.append_left]
        · have hx : Fin.cast hlen.symm (Fin.natAdd (s - 1) b) =
              Fin.natAdd (s - 1) (Fin.cast hk1.symm b) := Fin.ext (by simp)
          rw [Function.comp_apply, hx, Fin.append_right, Fin.append_right]
          rfl
      have hu : Fin.append k' (ec u) = Fin.append k' u ∘ Fin.cast hlen.symm := by
        ext x
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) x
        · have hx : Fin.cast hlen.symm (Fin.castAdd (n - (s - 1)) a) = Fin.castAdd (k + 1) a :=
            Fin.ext (by simp)
          rw [Function.comp_apply, hx, Fin.append_left, Fin.append_left]
        · have hx : Fin.cast hlen.symm (Fin.natAdd (s - 1) b) =
              Fin.natAdd (s - 1) (Fin.cast hk1.symm b) := Fin.ext (by simp)
          rw [Function.comp_apply, hx, Fin.append_right, Fin.append_right]
          rfl
      rw [hM, hu, genKronecker_cast hlen]
      congr 1
      refine Fintype.prod_equiv (Fin.castOrderIso hk1).toEquiv _ _ fun b ↦ ?_
      simp [ec, Equiv.arrowCongr]
    rw [hi'', hrc]
    ring
  rw [hstep1]
  have hsc :
      algebraMap ℚ R (((k.factorial * (k + 1).factorial : ℚ))⁻¹) *
        (∑ i'' : Fin k → ι, ∑ M : Fin (k + 1) → ι, ∑ u : Fin (k + 1) → ι,
          (genKronecker (Fin.append j' M) (Fin.append i' (Fin.cons i i'')) : R) *
            (genKronecker (Fin.cons j i'') u : R) *
            ∏ b : Fin (k + 1), A (u b) (M b)) =
      algebraMap ℚ R (((k.factorial * (k + 1).factorial : ℚ))⁻¹) *
        algebraMap ℚ R ((((s - 1).factorial * m.factorial : ℚ))⁻¹) *
        (((s - 1).factorial : R) * (m.factorial : R) *
          (∑ i'' : Fin k → ι, ∑ M : Fin (k + 1) → ι, ∑ u : Fin (k + 1) → ι,
            (genKronecker (Fin.append j' M) (Fin.append i' (Fin.cons i i'')) : R) *
              (genKronecker (Fin.cons j i'') u : R) *
              ∏ b : Fin (k + 1), A (u b) (M b))) := by
    have h1 : algebraMap ℚ R ((((s - 1).factorial * m.factorial : ℚ))⁻¹) *
        (((s - 1).factorial : R) * (m.factorial : R)) = 1 := by
      have hne : ((s - 1).factorial : ℚ) * (m.factorial : ℚ) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _)
          (by exact_mod_cast Nat.factorial_ne_zero _)
      rw [← map_natCast (algebraMap ℚ R), ← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul,
        inv_mul_cancel₀ hne, map_one]
    set T := ∑ i'' : Fin k → ι, ∑ M : Fin (k + 1) → ι, ∑ u : Fin (k + 1) → ι,
      (genKronecker (Fin.append j' M) (Fin.append i' (Fin.cons i i'')) : R) *
        (genKronecker (Fin.cons j i'') u : R) * ∏ b : Fin (k + 1), A (u b) (M b)
    calc
      algebraMap ℚ R (((k.factorial * (k + 1).factorial : ℚ))⁻¹) * T
        = algebraMap ℚ R (((k.factorial * (k + 1).factorial : ℚ))⁻¹) * (1 * T) := by rw [one_mul]
      _ = algebraMap ℚ R (((k.factorial * (k + 1).factorial : ℚ))⁻¹) *
            ((algebraMap ℚ R ((((s - 1).factorial * m.factorial : ℚ))⁻¹) *
              (((s - 1).factorial : R) * (m.factorial : R))) * T) := by rw [h1]
      _ = algebraMap ℚ R (((k.factorial * (k + 1).factorial : ℚ))⁻¹) *
            algebraMap ℚ R ((((s - 1).factorial * m.factorial : ℚ))⁻¹) *
            (((s - 1).factorial : R) * (m.factorial : R) * T) := by ring
  rw [hsc, hstep3]
  have hcancel_k : algebraMap ℚ R (((k.factorial * (k + 1).factorial : ℚ))⁻¹) *
      ((k.factorial : R) * ((k + 1).factorial : R)) = 1 := by
    have hne : (k.factorial : ℚ) * ((k + 1).factorial : ℚ) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _)
        (by exact_mod_cast Nat.factorial_ne_zero _)
    rw [← map_natCast (algebraMap ℚ R), ← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul,
      inv_mul_cancel₀ hne, map_one]
  set S := ∑ k' : Fin (s - 1) → ι, ∑ l : Fin m → ι,
    (genKronecker (Fin.snoc k' j)
      (Fin.snoc (Fin.append i' l ∘ Fin.cast hrm.symm) i) : R) *
    reducedComplement A (s - 1) (Fin.append j' l ∘ Fin.cast hrm.symm) k'
  calc
    algebraMap ℚ R (((k.factorial * (k + 1).factorial : ℚ))⁻¹) *
        algebraMap ℚ R ((((s - 1).factorial * m.factorial : ℚ))⁻¹) *
        ((k.factorial : R) * ((k + 1).factorial : R) * S)
      = algebraMap ℚ R ((((s - 1).factorial * m.factorial : ℚ))⁻¹) *
          (algebraMap ℚ R (((k.factorial * (k + 1).factorial : ℚ))⁻¹) *
            ((k.factorial : R) * ((k + 1).factorial : R))) * S := by ring
    _ = algebraMap ℚ R ((((s - 1).factorial * m.factorial : ℚ))⁻¹) * S := by
        rw [hcancel_k, mul_one]

/-- **Section 4.2, Remark 3 (`r = s` specialization of Eq. `\label{great}`)**:
For $r = s = r' + 1 \le n$, the sum over $l$ collapses to a single term, giving
$A_{j_s}^j (\underset{s}{\det}\,\mathbf{A})_{i_1\ldots i_{s-1} i}^{j_1\ldots j_{s-1} j_s} =
\frac{1}{(s-1)!} \delta_{i_1\ldots i_{s-1} i}^{k_1\ldots k_{s-1} j}
(\underset{s-1}{\det}\,\mathbf{A})_{k_1\ldots k_{s-1}}^{j_1\ldots j_{s-1}}$. -/
theorem sum_mul_reducedComplement_self {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [Algebra ℚ R] (A : Matrix ι ι R) {r' : ℕ} (hr' : r' + 1 ≤ Fintype.card ι)
    (j' i' : Fin r' → ι) (j i : ι) :
    ∑ js : ι, A j js * reducedComplement A (r' + 1) (Fin.snoc j' js) (Fin.snoc i' i) =
      algebraMap ℚ R ((r'.factorial : ℚ)⁻¹) *
        ∑ k : Fin r' → ι,
          (genKronecker (Fin.snoc k j) (Fin.snoc i' i) : R) *
            reducedComplement A r' j' k := by
  have h := sum_mul_reducedComplement_eq_sum_reducedComplement_pred A (le_refl (r' + 1)) hr'
    j' i' j i
  rw [h]
  simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let l₀ : Fin (r' + 1 - (r' + 1)) → ι := fun x ↦ False.elim (by have := x.isLt; omega)
  have huniv : (Finset.univ : Finset (Fin (r' + 1 - (r' + 1)) → ι)) = {l₀} := by
    ext l
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact funext fun x ↦ False.elim (by have := x.isLt; omega)
  rw [huniv, Finset.sum_singleton]
  have hi' : Fin.append i' l₀ ∘ Fin.cast (show r' + 1 - 1 = r' + (r' + 1 - (r' + 1)) by omega) =
      i' := by
    ext x
    have hx : Fin.cast (show r' + 1 - 1 = r' + (r' + 1 - (r' + 1)) by omega) x =
        Fin.castAdd (r' + 1 - (r' + 1)) x := Fin.ext (by simp)
    rw [Function.comp_apply, hx, Fin.append_left]
  have hj' : Fin.append j' l₀ ∘ Fin.cast (show r' + 1 - 1 = r' + (r' + 1 - (r' + 1)) by omega) =
      j' := by
    ext x
    have hx : Fin.cast (show r' + 1 - 1 = r' + (r' + 1 - (r' + 1)) by omega) x =
        Fin.castAdd (r' + 1 - (r' + 1)) x := Fin.ext (by simp)
    rw [Function.comp_apply, hx, Fin.append_left]
  rw [hi', hj']

/-- **`r = 1` specialization of Lemma 1 (Eq. `\label{great}`)**:
For $1 \le s \le n$, contracting `A` with the order-$(1, s)$ reduced complement gives
$A_k^j (\underset{s}{\det}\,\mathbf{A})_i^k = \frac{1}{(s-1)!(s-1)!}
\delta_{l_2\ldots l_s i}^{k_1\ldots k_{s-1} j}
(\underset{s-1}{\det}\,\mathbf{A})_{k_1\ldots k_{s-1}}^{l_2\ldots l_s}$. -/
theorem sum_mul_reducedComplement_one {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [Algebra ℚ R] (A : Matrix ι ι R) {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ Fintype.card ι) (j i : ι) :
    ∑ k : ι, A j k * reducedComplement A s ![k] ![i] =
      algebraMap ℚ R ((((s - 1).factorial * (s - 1).factorial : ℚ))⁻¹) *
        ∑ k' : Fin (s - 1) → ι, ∑ l : Fin (s - 1) → ι,
          (genKronecker (Fin.snoc k' j) (Fin.snoc l i) : R) *
            reducedComplement A (s - 1) l k' := by
  have h := sum_mul_reducedComplement_eq_sum_reducedComplement_pred A (r' := 0) (s := s)
    (by omega) hs Fin.elim0 Fin.elim0 j i
  simp_rw [snoc_elim0_eq_singleton] at h
  rw [h]
  simp only [zero_add]
  congr 1
  refine Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hl : Fin.append (Fin.elim0 : Fin 0 → ι) l ∘ Fin.cast (Nat.zero_add (s - 1)).symm = l := by
    ext x
    have hx : Fin.cast (Nat.zero_add (s - 1)).symm x = Fin.natAdd 0 x := Fin.ext (by simp)
    change Fin.append (Fin.elim0 : Fin 0 → ι) l (Fin.cast (Nat.zero_add (s - 1)).symm x) = l x
    rw [hx, Fin.append_right]
  rw [hl]

/-! ### Section 4.2, Corollary 1 (Eq. `\label{corollary 1}` / (4.7)) -/

/-- **Section 4.2, Corollary 1 (Eq. `\label{corollary 1}` / (4.7))**:
Contracting $s$ copies of `A` with the order-$s$ complement yields
$A_{k_1}^{j_1} \cdots A_{k_s}^{j_s} (\underset{s}{\det}\,\mathbf{A})_{i_1\ldots i_s}^{k_1\ldots k_s}
= \delta_{i_1\ldots i_s}^{j_1\ldots j_s} \det \mathbf{A}$. -/
theorem sum_prod_mul_reducedComplement {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [Algebra ℚ R] (A : Matrix ι ι R) {s : ℕ} (j i : Fin s → ι) :
    ∑ k : Fin s → ι, (∏ a : Fin s, A (j a) (k a)) * reducedComplement A s k i =
      (genKronecker j i : R) * A.det := by
  by_cases hs : s ≤ Fintype.card ι
  · set n := Fintype.card ι
    set r := n - s
    have hcast : s + r = n := Nat.add_sub_of_le hs
    simp_rw [reducedComplement_def]
    have hpull :
        ∑ k : Fin s → ι, (∏ a : Fin s, A (j a) (k a)) *
          (algebraMap ℚ R ((r.factorial : ℚ)⁻¹) *
            ∑ i' : Fin r → ι, ∑ k' : Fin r → ι,
              (genKronecker (Fin.append k k') (Fin.append i i') : R) *
                ∏ b : Fin r, A (i' b) (k' b)) =
        algebraMap ℚ R ((r.factorial : ℚ)⁻¹) *
          ∑ i' : Fin r → ι, ∑ k : Fin s → ι, ∑ k' : Fin r → ι,
            (genKronecker (Fin.append k k') (Fin.append i i') : R) *
              ((∏ a : Fin s, A (j a) (k a)) * ∏ b : Fin r, A (i' b) (k' b)) := by
      have h1 :
          ∑ k : Fin s → ι, (∏ a : Fin s, A (j a) (k a)) *
            (algebraMap ℚ R ((r.factorial : ℚ)⁻¹) *
              ∑ i' : Fin r → ι, ∑ k' : Fin r → ι,
                (genKronecker (Fin.append k k') (Fin.append i i') : R) *
                  ∏ b : Fin r, A (i' b) (k' b)) =
          algebraMap ℚ R ((r.factorial : ℚ)⁻¹) *
            ∑ k : Fin s → ι, ∑ i' : Fin r → ι, ∑ k' : Fin r → ι,
              (genKronecker (Fin.append k k') (Fin.append i i') : R) *
                ((∏ a : Fin s, A (j a) (k a)) * ∏ b : Fin r, A (i' b) (k' b)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ ↦ by ring
      rw [h1, Finset.sum_comm]
    rw [hpull]
    have hinner : ∀ i' : Fin r → ι,
        ∑ k : Fin s → ι, ∑ k' : Fin r → ι,
          (genKronecker (Fin.append k k') (Fin.append i i') : R) *
            ((∏ a : Fin s, A (j a) (k a)) * ∏ b : Fin r, A (i' b) (k' b)) =
        (genKronecker (Fin.append j i') (Fin.append i i') : R) * A.det := fun i' ↦ by
      let e : (Fin s → ι) × (Fin r → ι) ≃ (Fin n → ι) :=
        { toFun := fun q ↦ Fin.append q.1 q.2 ∘ Fin.cast hcast.symm
          invFun := fun f ↦
            (fun a ↦ f (Fin.cast hcast (Fin.castAdd r a)),
             fun b ↦ f (Fin.cast hcast (Fin.natAdd s b)))
          left_inv := fun ⟨_, _⟩ ↦ by ext a <;> simp
          right_inv := fun f ↦ by
            ext x
            generalize hy : Fin.cast hcast.symm x = y
            refine Fin.addCases (fun a ha ↦ ?_) (fun b hb ↦ ?_) y hy
            · have hx : x = Fin.cast hcast (Fin.castAdd r a) :=
                Fin.ext (by simpa [Fin.val_cast] using congrArg Fin.val ha)
              simp [hx]
            · have hx : x = Fin.cast hcast (Fin.natAdd s b) :=
                Fin.ext (by simpa [Fin.val_cast] using congrArg Fin.val hb)
              simp [hx] }
      let J : Fin n → ι := Fin.append j i' ∘ Fin.cast hcast.symm
      let I : Fin n → ι := Fin.append i i' ∘ Fin.cast hcast.symm
      rw [← Fintype.sum_prod_type']
      have heq := Fintype.sum_equiv e
        (fun q : (Fin s → ι) × (Fin r → ι) ↦
          (genKronecker (Fin.append q.1 q.2) (Fin.append i i') : R) *
            ((∏ a : Fin s, A (j a) (q.1 a)) * ∏ b : Fin r, A (i' b) (q.2 b)))
        (fun K : Fin n → ι ↦ (genKronecker K I : R) * ∏ c : Fin n, A (J c) (K c))
        (fun ⟨k, k'⟩ ↦ by
          dsimp only [e, Equiv.coe_fn_mk, J, I]
          congr 1
          · exact congrArg Int.cast
              (genKronecker_cast hcast (Fin.append k k') (Fin.append i i')).symm
          · symm
            rw [← Fintype.prod_equiv (Fin.castOrderIso hcast).toEquiv
              (fun x : Fin (s + r) ↦ A (Fin.append j i' x) (Fin.append k k' x))
              (fun c : Fin n ↦ A ((Fin.append j i' ∘ Fin.cast hcast.symm) c)
                ((Fin.append k k' ∘ Fin.cast hcast.symm) c))
              (fun x ↦ by simp)]
            rw [Fin.prod_univ_add]
            simp)
      rw [heq, ← antisymmetrize_def, ← minorDet_eq_antisymmetrize A J I,
        minorDet_card_eq_genKronecker_mul_det, genKronecker_cast hcast]
    simp_rw [hinner, ← Finset.sum_mul]
    have hsum := congrArg (Int.cast (R := R)) (sum_genKronecker_append_card (s := s) j i)
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at hsum
    rw [hsum, ← mul_assoc, ← mul_assoc, algebraMap_inv_factorial_mul, one_mul]
  · have hnotinj : ∀ f : Fin s → ι, ¬ Function.Injective f := fun f hf ↦
      hs (by simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hf)
    rw [genKronecker_eq_zero_of_not_injective_left (hnotinj j), Int.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [reducedComplement_eq_zero_of_not_injective_left A s (hnotinj k), mul_zero]

/-- **Section 4.2, Corollary 1 (ordered minor-determinant form)**:
$\frac{1}{s!} \sum_{k : \mathrm{Fin}\,s \to \iota} (\det \mathbf{A})_k^j
(\underset{s}{\det}\,\mathbf{A})_i^k = \delta_i^j \det \mathbf{A}$. -/
theorem sum_minorDet_mul_reducedComplement {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [Algebra ℚ R] (A : Matrix ι ι R) {s : ℕ} (j i : Fin s → ι) :
    algebraMap ℚ R ((s.factorial : ℚ)⁻¹) *
      ∑ k : Fin s → ι, minorDet A j k * reducedComplement A s k i =
      (genKronecker j i : R) * A.det := by
  have hexp :
      ∑ k : Fin s → ι, minorDet A j k * reducedComplement A s k i =
      (s.factorial : R) *
        ∑ l : Fin s → ι, (∏ a : Fin s, A (j a) (l a)) * reducedComplement A s l i := by
    have h1 :
        ∑ k : Fin s → ι, minorDet A j k * reducedComplement A s k i =
        ∑ k : Fin s → ι, ∑ l : Fin s → ι,
          (∏ a : Fin s, A (j a) (l a)) *
            ((genKronecker k l : R) * reducedComplement A s k i) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [minorDet_eq_antisymmetrize, antisymmetrize_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ by rw [genKronecker_symm l k]; ring
    rw [h1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.mul_sum, mul_left_comm]
    congr 1
    have halt := antisymmetrize_of_alternating (T := fun k : Fin s → ι ↦ reducedComplement A s k i)
      (fun k σ ↦ reducedComplement_comp_perm_left A s k i σ)
      (fun k hk ↦ reducedComplement_eq_zero_of_not_injective_left A s hk) l
    rwa [antisymmetrize_def] at halt
  rw [hexp, ← mul_assoc, algebraMap_inv_factorial_mul, one_mul, sum_prod_mul_reducedComplement]

/-- **Section 4.2, Corollary 1 (unordered `OrderEmb` form)**:
Summing over strictly increasing index tuples $K : \mathrm{Fin}\,s \hookrightarrow_o \iota$
(unordered $s$-element subsets of $\iota$):
$\sum_K (\det \mathbf{A})_K^j (\underset{s}{\det}\,\mathbf{A})_i^K = \delta_i^j \det \mathbf{A}$.
-/
theorem sum_orderEmb_minorDet_mul_reducedComplement {ι R : Type*} [Fintype ι] [LinearOrder ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) {s : ℕ} (j i : Fin s → ι) :
    ∑ K : Fin s ↪o ι, minorDet A j K * reducedComplement A s K i =
      (genKronecker j i : R) * A.det := by
  have hord :
      ∑ k : Fin s → ι, minorDet A j k * reducedComplement A s k i =
      (s.factorial : R) *
        ∑ K : Fin s ↪o ι, minorDet A j K * reducedComplement A s K i := by
    have hfilt :
        ∑ k : Fin s → ι, minorDet A j k * reducedComplement A s k i =
        ∑ k ∈ Finset.univ.filter (fun k : Fin s → ι ↦ Function.Injective k),
          minorDet A j k * reducedComplement A s k i := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : Function.Injective k
      · simp [hk]
      · simp [hk, minorDet_eq_zero_of_not_injective_right A j hk]
    rw [hfilt]
    have hbij :
        ∑ k ∈ Finset.univ.filter (fun k : Fin s → ι ↦ Function.Injective k),
          minorDet A j k * reducedComplement A s k i =
        ∑ p : (Fin s ↪o ι) × Equiv.Perm (Fin s),
          minorDet A j (p.1 ∘ p.2) * reducedComplement A s (p.1 ∘ p.2) i := by
      symm
      refine Finset.sum_bij (fun p _ ↦ (p.1 : Fin s → ι) ∘ p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro p _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1.injective.comp p.2.injective⟩
      · intro p₁ _ p₂ _ h
        have hrange : Finset.univ.map p₁.1.toEmbedding = Finset.univ.map p₂.1.toEmbedding := by
          ext x
          simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
          constructor
          · rintro ⟨a, rfl⟩
            refine ⟨p₂.2 (p₁.2.symm a), ?_⟩
            have := congrFun h (p₁.2.symm a)
            simpa using this.symm
          · rintro ⟨a, rfl⟩
            refine ⟨p₁.2 (p₂.2.symm a), ?_⟩
            have := congrFun h (p₂.2.symm a)
            simpa using this
        have hK : p₁.1 = p₂.1 := by
          have h1 : (Finset.univ.map p₁.1.toEmbedding).orderEmbOfFin (by simp) = p₁.1 :=
            RelEmbedding.ext (congrFun (Finset.orderEmbOfFin_unique (by simp)
              (fun x ↦ Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩) p₁.1.strictMono).symm)
          have h2 : (Finset.univ.map p₂.1.toEmbedding).orderEmbOfFin (by simp) = p₂.1 :=
            RelEmbedding.ext (congrFun (Finset.orderEmbOfFin_unique (by simp)
              (fun x ↦ Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩) p₂.1.strictMono).symm)
          rw [← h1, ← h2]; congr 1
        have hσ : p₁.2 = p₂.2 := Equiv.ext fun a ↦ p₁.1.injective (by
          have := congrFun h a
          simpa [hK] using this)
        exact Prod.ext hK hσ
      · intro k hk
        have hkinj : Function.Injective k := (Finset.mem_filter.mp hk).2
        let S : Finset ι := Finset.univ.image k
        have hS : S.card = s := by
          rw [Finset.card_image_of_injective _ hkinj, Finset.card_univ, Fintype.card_fin]
        let K : Fin s ↪o ι := S.orderEmbOfFin hS
        let f : Fin s → Fin s := fun a ↦
          (S.orderIsoOfFin hS).symm ⟨k a, Finset.mem_image_of_mem k (Finset.mem_univ a)⟩
        have hfinj : Function.Injective f := fun a b hab ↦ by
          have hsub := congrArg Subtype.val ((S.orderIsoOfFin hS).symm.injective hab)
          exact hkinj hsub
        let σ : Equiv.Perm (Fin s) :=
          Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
        refine ⟨(K, σ), Finset.mem_univ _, funext fun a ↦ ?_⟩
        change (S.orderIsoOfFin hS (f a) : ι) = k a
        simp [f]
    rw [hbij, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    have hconst : ∀ σ : Equiv.Perm (Fin s),
        minorDet A j (K ∘ σ) * reducedComplement A s (K ∘ σ) i =
        minorDet A j K * reducedComplement A s K i := fun σ ↦ by
      rw [minorDet_comp_perm_right, reducedComplement_comp_perm_left]
      calc
        ((Equiv.Perm.sign σ : ℤ) : R) * minorDet A j K *
            (((Equiv.Perm.sign σ : ℤ) : R) * reducedComplement A s K i)
          = (((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R)) *
              (minorDet A j K * reducedComplement A s K i) := by ring
        _ = minorDet A j K * reducedComplement A s K i := by rw [sign_mul_sign_ring, one_mul]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  rw [← sum_minorDet_mul_reducedComplement A j i, hord, ← mul_assoc, algebraMap_inv_factorial_mul,
    one_mul]

/-- **Section 4.2, Corollary 1 (unordered `Finset.powersetCard` form)**:
Summing over all $s$-element subsets `K ⊆ Finset.univ` via their canonical increasing enumeration
`K.orderEmbOfFin`. -/
theorem sum_powersetCard_minorDet_mul_reducedComplement {ι R : Type*} [Fintype ι] [LinearOrder ι]
    [CommRing R] [Algebra ℚ R] (A : Matrix ι ι R) {s : ℕ} (j i : Fin s → ι) :
    ∑ K ∈ (Finset.univ : Finset ι).powersetCard s,
      (if hK : K.card = s then
        minorDet A j (K.orderEmbOfFin hK) * reducedComplement A s (K.orderEmbOfFin hK) i
      else 0) =
      (genKronecker j i : R) * A.det := by
  rw [← sum_orderEmb_minorDet_mul_reducedComplement A j i]
  symm
  refine Finset.sum_bij
    (fun (e : Fin s ↪o ι) _ ↦ Finset.univ.map e.toEmbedding)
    (fun e _ ↦ by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by simp⟩)
    (fun e₁ _ e₂ _ h ↦ by
      have h1 : (Finset.univ.map e₁.toEmbedding).orderEmbOfFin (by simp) = e₁ :=
        RelEmbedding.ext (congrFun (Finset.orderEmbOfFin_unique (by simp)
          (fun x ↦ Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩) e₁.strictMono).symm)
      have h2 : (Finset.univ.map e₂.toEmbedding).orderEmbOfFin (by simp) = e₂ :=
        RelEmbedding.ext (congrFun (Finset.orderEmbOfFin_unique (by simp)
          (fun x ↦ Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩) e₂.strictMono).symm)
      rw [← h1, ← h2]; congr 1)
    (fun K hK ↦ by
      have hcard : K.card = s := (Finset.mem_powersetCard.mp hK).2
      refine ⟨K.orderEmbOfFin hcard, Finset.mem_univ _, ?_⟩
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
      exact ⟨by rintro ⟨a, rfl⟩; exact Finset.orderEmbOfFin_mem K hcard a,
        fun hx ↦ ⟨(K.orderIsoOfFin hcard).symm ⟨x, hx⟩, by
          change ((K.orderIsoOfFin hcard) ((K.orderIsoOfFin hcard).symm ⟨x, hx⟩) : ι) = x
          simp⟩⟩)
    (fun e _ ↦ by
      have hcard : (Finset.univ.map e.toEmbedding).card = s := by simp
      have heq : (Finset.univ.map e.toEmbedding).orderEmbOfFin hcard = e :=
        RelEmbedding.ext (congrFun (Finset.orderEmbOfFin_unique hcard
          (fun x ↦ Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩) e.strictMono).symm)
      simp [hcard, heq])

/-! ### Section 4.2, Remark 2: Jacobi inverse minor formula -/

/-- **Section 4.2, Remark 2 (left-inverse form)**:
If `B * A = 1`, then the order-$s$ complement of `A` equals the corresponding order-$s$ minor
determinant of `B` multiplied by $\det \mathbf{A}$. -/
theorem reducedComplement_eq_minorDet_mul_det_of_left_inv {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] {A B : Matrix ι ι R} (hBA : B * A = 1) {s : ℕ}
    (j i : Fin s → ι) :
    reducedComplement A s j i = minorDet B j i * A.det := by
  have hlhs :
      ∑ l : Fin s → ι, (∏ a : Fin s, B (j a) (l a)) *
        ∑ k : Fin s → ι, (∏ a : Fin s, A (l a) (k a)) * reducedComplement A s k i =
      reducedComplement A s j i := by
    have hcomm :
        ∑ l : Fin s → ι, (∏ a : Fin s, B (j a) (l a)) *
          ∑ k : Fin s → ι, (∏ a : Fin s, A (l a) (k a)) * reducedComplement A s k i =
        ∑ k : Fin s → ι,
          (∑ l : Fin s → ι, (∏ a : Fin s, B (j a) (l a)) * ∏ a : Fin s, A (l a) (k a)) *
            reducedComplement A s k i := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hcomm]
    have hkr : ∀ k : Fin s → ι,
        ∑ l : Fin s → ι, (∏ a : Fin s, B (j a) (l a)) * ∏ a : Fin s, A (l a) (k a) =
        if j = k then 1 else 0 := fun k ↦ by
      simp_rw [← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun a x ↦ B (j a) x * A x (k a))]
      have hentry : ∀ a : Fin s, ∑ x : ι, B (j a) x * A x (k a) = if j a = k a then 1 else 0 :=
        fun a ↦ by
          have := congrFun (congrFun hBA (j a)) (k a)
          simpa [Matrix.mul_apply, Matrix.one_apply] using this
      simp_rw [hentry]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp only [hjk, ↓reduceIte]
        have hex : ∃ a : Fin s, j a ≠ k a := by
          by_contra hc; push Not at hc; exact hjk (funext hc)
        obtain ⟨a, ha⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])
    simp_rw [hkr]
    simp
  have hrhs :
      ∑ l : Fin s → ι, (∏ a : Fin s, B (j a) (l a)) *
        ∑ k : Fin s → ι, (∏ a : Fin s, A (l a) (k a)) * reducedComplement A s k i =
      minorDet B j i * A.det := by
    simp_rw [sum_prod_mul_reducedComplement A]
    rw [minorDet_eq_antisymmetrize, antisymmetrize_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [← hlhs, hrhs]

/-- **Section 4.2, Remark 2 (matrix-unit form)**:
Jacobi's inverse minor formula for a unit `U : (Matrix ι ι R)ˣ`:
$(\underset{s}{\det}\,U)_i^j = (\det U^{-1})_i^j \det U$. -/
theorem reducedComplement_unit_eq_minorDet_inv_mul_det {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] (U : (Matrix ι ι R)ˣ) {s : ℕ} (j i : Fin s → ι) :
    reducedComplement (U : Matrix ι ι R) s j i =
      minorDet ((U⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) j i * (U : Matrix ι ι R).det :=
  reducedComplement_eq_minorDet_mul_det_of_left_inv (Units.inv_mul U) j i

/-- **Section 4.2, Remark 2 (`IsUnit A.det` form)**:
Jacobi's inverse minor formula for any matrix with unit determinant:
$(\underset{s}{\det}\,\mathbf{A})_i^j = (\det \mathbf{A}^{-1})_i^j \det \mathbf{A}$. -/
theorem reducedComplement_eq_minorDet_inv_mul_det_of_isUnit {ι R : Type*} [Fintype ι]
    [DecidableEq ι] [CommRing R] [Algebra ℚ R] {A : Matrix ι ι R} (hA : IsUnit A.det)
    {s : ℕ} (j i : Fin s → ι) :
    reducedComplement A s j i = minorDet A⁻¹ j i * A.det :=
  reducedComplement_eq_minorDet_mul_det_of_left_inv (Matrix.nonsing_inv_mul A hA) j i

/-- **Section 4.2, Remark 2 (field form)**:
Over a field of characteristic zero, every nonsingular matrix `A` (`A.det ≠ 0`) satisfies
$(\underset{s}{\det}\,\mathbf{A})_i^j = (\det \mathbf{A}^{-1})_i^j \det \mathbf{A}$. -/
theorem reducedComplement_eq_minorDet_inv_mul_det {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [CharZero K] {A : Matrix ι ι K} (hA : A.det ≠ 0) {s : ℕ} (j i : Fin s → ι) :
    reducedComplement A s j i = minorDet A⁻¹ j i * A.det :=
  reducedComplement_eq_minorDet_inv_mul_det_of_isUnit hA.isUnit j i

/-! ### Section 4.2, Remark 4 (Eq. `\label{CY = 0}`): Vanishing under rank deficiency -/

/-- Every minor determinant of order strictly exceeding `A.rank` vanishes over any integral
domain. -/
theorem minorDet_eq_zero_of_rank_lt {m n R : Type*} [Fintype n] [CommRing R] [IsDomain R]
    {A : Matrix m n R} {k : ℕ} (hrank : A.rank < k) (a : Fin k → m) (b : Fin k → n) :
    minorDet A a b = 0 := by
  by_contra hne
  rw [minorDet_def] at hne
  have hcard : (A.submatrix a b).rank = k := by
    simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hne
  have hle : (A.submatrix a b).rank ≤ A.rank := Matrix.rank_submatrix_le A a b
  omega

/-- **Section 4.2, Remark 4 (vanishing of order-`(n - s + 1)` minors)**:
When $\mathrm{rank}(\mathbf{A}) \le n - s$, every minor determinant of order $n - s + 1$ vanishes.
-/
theorem minorDet_eq_zero_of_rank_le {ι R : Type*} [Fintype ι] [CommRing R] [IsDomain R]
    {A : Matrix ι ι R} {s : ℕ} (hrank : A.rank ≤ Fintype.card ι - s)
    (a b : Fin (Fintype.card ι - s + 1) → ι) :
    minorDet A a b = 0 :=
  minorDet_eq_zero_of_rank_lt (Nat.lt_succ_of_le hrank) a b

/-- Every reduced complement of order `(r, t)` vanishes whenever `A.rank < Fintype.card ι - t`. -/
theorem reducedComplement_eq_zero_of_rank_lt {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsDomain R] [Algebra ℚ R] {A : Matrix ι ι R} {t r : ℕ}
    (hrank : A.rank < Fintype.card ι - t) (j i : Fin r → ι) :
    reducedComplement A t j i = 0 := by
  rw [reducedComplement_eq_sum_minorDet A t j i]
  have h0 : ∀ (i' j' : Fin (Fintype.card ι - t) → ι), minorDet A i' j' = 0 :=
    fun i' j' ↦ minorDet_eq_zero_of_rank_lt hrank i' j'
  simp [h0]

/-- **Section 4.2, Remark 4 (vanishing of lower-order complements)**:
When $s \le n$ and $\mathrm{rank}(\mathbf{A}) \le n - s$, every reduced complement of order
$t < s$ vanishes identically. -/
theorem reducedComplement_eq_zero_of_lt_of_rank_le {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsDomain R] [Algebra ℚ R] {A : Matrix ι ι R} {s t r : ℕ}
    (hs : s ≤ Fintype.card ι) (ht : t < s) (hrank : A.rank ≤ Fintype.card ι - s)
    (j i : Fin r → ι) :
    reducedComplement A t j i = 0 :=
  reducedComplement_eq_zero_of_rank_lt (by omega) j i

/-- **Section 4.2, Remark 4 (Eq. `\label{CY = 0}`)**:
When $\mathrm{rank}(\mathbf{A}) \le n - s$, contracting `A` with one contravariant index of the
reduced complement of order $(r' + 1, s)$ vanishes identically.
(By Eq. `\label{great det}`, all order-$(n - s + 1)$ minor determinants vanish; for
$r' + 1 \le s \le n$, Eq. `\label{great}` independently yields the same vanishing via
`reducedComplement_eq_zero_of_lt_of_rank_le`.) -/
theorem sum_mul_reducedComplement_eq_zero_of_rank_le {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsDomain R] [Algebra ℚ R] {A : Matrix ι ι R} {r' s : ℕ}
    (hrank : A.rank ≤ Fintype.card ι - s) (j' i' : Fin r' → ι) (j i : ι) :
    ∑ jr : ι, A j jr * reducedComplement A s (Fin.snoc j' jr) (Fin.snoc i' i) = 0 := by
  rw [sum_mul_reducedComplement_eq_sum_minorDet A s j' i' j i]
  have h0 : ∀ (js : ι) (i'' j'' : Fin (Fintype.card ι - s) → ι),
      minorDet A (Fin.cons j i'') (Fin.cons js j'') = 0 :=
    fun js i'' j'' ↦ minorDet_eq_zero_of_rank_le hrank (Fin.cons j i'') (Fin.cons js j'')
  simp [h0]

/-- **Section 4.2, Remark 4 & Section 4.3, Eq. `\label{4.8}` (`r = 1` contraction vanishing)**:
When $\mathrm{rank}(\mathbf{A}) \le n - s$, the matrix-product contraction with the reduced
order-one complement vanishes identically:
$\sum_k A_k^j (\underset{s}{\det}\,\mathbf{A})_i^k = 0$. -/
theorem sum_mul_reducedComplement_one_eq_zero_of_rank_le {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsDomain R] [Algebra ℚ R] {A : Matrix ι ι R} {s : ℕ}
    (hrank : A.rank ≤ Fintype.card ι - s) (j i : ι) :
    ∑ k : ι, A j k * reducedComplement A s ![k] ![i] = 0 := by
  have h := sum_mul_reducedComplement_eq_zero_of_rank_le (r' := 0) hrank Fin.elim0 Fin.elim0 j i
  simpa only [snoc_elim0_eq_singleton] using h

end

end Papers.arxiv_2406_16340
