module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Calderini, Alessio Caminata, Irene
   Villa, "A new multivariate primitive from CCZ equivalence", arXiv:2405.20968,
   https://arxiv.org/abs/2405.20968. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic Normal Form, Algebraic Degree, and CCZ Equivalence

This module formalizes Section 2 of Calderini, Caminata, and Villa,
*A new multivariate primitive from CCZ equivalence* (`arXiv:2405.20968`):

- Coordinate functions and $\lambda$-components of vectorial functions
  $F : \mathbb{F}_q^n \to \mathbb{F}_q^m$.
- The canonical Algebraic Normal Form (ANF) over a finite field $\mathbb{F}_q$ via Mathlib's
  `MvPolynomial.indicator` and `MvPolynomial.eq_zero_of_eval_eq_zero`, together with
  monomial-exponent reduction modulo $X_i^q - X_i$ and algebraic degree bounds under composition
  and affine/EA transformations.
- Definition 1: affine equivalence, extended affine (EA) equivalence, and
  CCZ equivalence, their equivalence-relation properties, the hierarchy
  affine $\implies$ EA $\implies$ CCZ, and degree/bijectivity preservation.
- Section 2.2: the block-linear decomposition of linear CCZ equivalences.
-/

public section

namespace Papers.arxiv_2405_20968

open MvPolynomial

section Components

/-- The `i`-th coordinate function of a vectorial map `F : (Fin n → K) → (Fin m → K)`. -/
@[expose] def coord {K : Type*} {n m : ℕ}
    (F : (Fin n → K) → (Fin m → K)) (i : Fin m) (x : Fin n → K) : K :=
  F x i

/-- The `lam`-component `F_lam(x) = lam · F(x)` of a vectorial map `F`. -/
@[expose] def component {K : Type*} [CommSemiring K] {n m : ℕ}
    (F : (Fin n → K) → (Fin m → K)) (lam : Fin m → K) (x : Fin n → K) : K :=
  dotProduct lam (F x)

theorem coord_apply {K : Type*} {n m : ℕ}
    (F : (Fin n → K) → (Fin m → K)) (i : Fin m) (x : Fin n → K) :
    coord F i x = F x i :=
  rfl

theorem component_apply {K : Type*} [CommSemiring K] {n m : ℕ}
    (F : (Fin n → K) → (Fin m → K)) (lam : Fin m → K) (x : Fin n → K) :
    component F lam x = dotProduct lam (F x) :=
  rfl

theorem component_zero {K : Type*} [CommSemiring K] {n m : ℕ}
    (F : (Fin n → K) → (Fin m → K)) (x : Fin n → K) :
    component F 0 x = 0 := by
  simp [component]

theorem component_single {K : Type*} [CommSemiring K] {n m : ℕ}
    (F : (Fin n → K) → (Fin m → K)) (i : Fin m) (x : Fin n → K) :
    component F (Pi.single i 1) x = coord F i x := by
  simp [component, coord, dotProduct, Pi.single_apply]

end Components

section ANF

variable {K : Type*} [Field K] [Finite K] {n m : ℕ}

/-- The unique Algebraic Normal Form (ANF) of `f : (Fin n → K) → K`, having degree strictly less
than `Nat.card K` in each variable. -/
noncomputable def anf (f : (Fin n → K) → K) : MvPolynomial (Fin n) K :=
  let : Fintype K := Fintype.ofFinite K
  ∑ a : Fin n → K, f a • MvPolynomial.indicator a

theorem anf_mem_restrictDegree (f : (Fin n → K) → K) :
    anf f ∈ MvPolynomial.restrictDegree (Fin n) K (Nat.card K - 1) := by
  let : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card, anf]
  refine Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ (f a) ?_
  exact MvPolynomial.indicator_mem_restrictDegree a

theorem eval_anf (f : (Fin n → K) → K) (x : Fin n → K) :
    MvPolynomial.eval x (anf f) = f x := by
  classical
  let : Fintype K := Fintype.ofFinite K
  rw [anf, map_sum]
  rw [Finset.sum_eq_single x]
  · simp [MvPolynomial.eval_indicator_apply_eq_one]
  · intro b _ hbx
    simp [MvPolynomial.eval_indicator_apply_eq_zero x b (Ne.symm hbx)]
  · intro hx
    exact (hx (Finset.mem_univ x)).elim

/-- Universe-polymorphic vanishing theorem for polynomials of individual degree `< |K|`. -/
private lemma eq_zero_of_eval_eq_zero_poly (p : MvPolynomial (Fin n) K)
    (heval : ∀ x : Fin n → K, MvPolynomial.eval x p = 0)
    (hp : p ∈ MvPolynomial.restrictDegree (Fin n) K (Nat.card K - 1)) :
    p = 0 := by
  let : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at hp
  let p' : MvPolynomial (ULift (Fin n)) K := MvPolynomial.rename ULift.up p
  have hp' : p' ∈ MvPolynomial.restrictDegree (ULift (Fin n)) K (Fintype.card K - 1) := by
    rw [MvPolynomial.mem_restrictDegree] at hp ⊢
    intro s hs i
    have hmem : s ∈ (MvPolynomial.rename ULift.up p).support := hs
    rw [MvPolynomial.support_rename_of_injective ULift.up_injective, Finset.mem_image] at hmem
    rcases hmem with ⟨d, hd, rfl⟩
    have hmap : (Finsupp.mapDomain ULift.up d) i = d i.down := by
      rcases i with ⟨i⟩
      exact Finsupp.mapDomain_apply_of_injective ULift.up_injective d i
    rw [hmap]
    exact hp d hd i.down
  have heval' : ∀ v : ULift (Fin n) → K, MvPolynomial.eval v p' = 0 := by
    intro v
    rw [MvPolynomial.eval_rename]
    exact heval (v ∘ ULift.up)
  have hzero : p' = 0 :=
    MvPolynomial.eq_zero_of_eval_eq_zero (ULift (Fin n)) K p' heval' hp'
  exact MvPolynomial.rename_injective ULift.up ULift.up_injective (by rw [map_zero]; exact hzero)

/-- Uniqueness of the Algebraic Normal Form of a function `(Fin n → K) → K`. -/
theorem anf_unique {f : (Fin n → K) → K} {p : MvPolynomial (Fin n) K}
    (hp : p ∈ MvPolynomial.restrictDegree (Fin n) K (Nat.card K - 1))
    (heval : ∀ x, MvPolynomial.eval x p = f x) :
    p = anf f := by
  have hsub : p - anf f ∈ MvPolynomial.restrictDegree (Fin n) K (Nat.card K - 1) :=
    Submodule.sub_mem _ hp (anf_mem_restrictDegree f)
  have hzero : ∀ x, MvPolynomial.eval x (p - anf f) = 0 := by
    intro x
    simp [map_sub, heval x, eval_anf f x]
  exact sub_eq_zero.mp (eq_zero_of_eval_eq_zero_poly (p - anf f) hzero hsub)

end ANF

/-- The canonical linear equivalence between functions `(Fin n → K) → K` and polynomials in
`MvPolynomial.restrictDegree (Fin n) K (Nat.card K - 1)`. -/
noncomputable def anfEquiv (K : Type*) [Field K] [Finite K] (n : ℕ) :
    ((Fin n → K) → K) ≃ₗ[K] MvPolynomial.restrictDegree (Fin n) K (Nat.card K - 1) where
  toFun f := ⟨anf f, anf_mem_restrictDegree f⟩
  invFun p x := MvPolynomial.eval x p.1
  map_add' f g := Subtype.ext (by
    symm
    exact anf_unique (Submodule.add_mem _ (anf_mem_restrictDegree f) (anf_mem_restrictDegree g))
      (fun x ↦ by simp [eval_anf]))
  map_smul' c f := Subtype.ext (by
    symm
    exact anf_unique (Submodule.smul_mem _ c (anf_mem_restrictDegree f))
      (fun x ↦ by simp [eval_anf]))
  left_inv f := funext (eval_anf f)
  right_inv p := Subtype.ext (anf_unique p.2 (fun _ ↦ rfl)).symm

section ANFProps

variable {K : Type*} [Field K] [Finite K] {n m : ℕ}

theorem anf_zero : anf (0 : (Fin n → K) → K) = 0 := by
  symm
  exact anf_unique (Submodule.zero_mem _) (fun x ↦ by simp)

theorem anf_const (c : K) : anf (fun _ : Fin n → K ↦ c) = C c := by
  symm
  refine anf_unique ?_ (fun x ↦ by simp)
  rw [MvPolynomial.mem_restrictDegree]
  intro s hs i
  have hs0 : s = 0 := by
    rw [MvPolynomial.C_apply] at hs
    exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs)
  simp [hs0]

theorem anf_add (f g : (Fin n → K) → K) : anf (f + g) = anf f + anf g := by
  symm
  exact anf_unique (Submodule.add_mem _ (anf_mem_restrictDegree f) (anf_mem_restrictDegree g))
    (fun x ↦ by simp [eval_anf])

theorem anf_sub (f g : (Fin n → K) → K) : anf (f - g) = anf f - anf g := by
  symm
  exact anf_unique (Submodule.sub_mem _ (anf_mem_restrictDegree f) (anf_mem_restrictDegree g))
    (fun x ↦ by simp [eval_anf])

theorem anf_smul (c : K) (f : (Fin n → K) → K) : anf (c • f) = c • anf f := by
  symm
  exact anf_unique (Submodule.smul_mem _ c (anf_mem_restrictDegree f))
    (fun x ↦ by simp [eval_anf])

theorem anf_neg (f : (Fin n → K) → K) : anf (-f) = -anf f := by
  symm
  exact anf_unique (Submodule.neg_mem _ (anf_mem_restrictDegree f))
    (fun x ↦ by simp [eval_anf])

theorem anf_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin n → K) → K) :
    anf (∑ i ∈ s, f i) = ∑ i ∈ s, anf (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [anf_zero]
  | insert a t ha ih => simp [Finset.sum_insert ha, anf_add, ih]

theorem anf_coord (i : Fin n) : anf (fun x : Fin n → K ↦ x i) = X i := by
  symm
  refine anf_unique ?_ (fun x ↦ by simp)
  let : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card, MvPolynomial.mem_restrictDegree]
  intro s hs j
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hs
  subst hs
  have hcard : 1 < Fintype.card K := Fintype.one_lt_card
  by_cases hj : i = j
  · subst hj; simp; omega
  · rw [Finsupp.single_eq_of_ne (Ne.symm hj)]
    omega

/-- Reduce a natural exponent modulo `q - 1` into `{0, ..., q - 1}` while preserving `0 ↦ 0`
and nonzero exponents modulo `q - 1`. -/
private def reduceExp (q e : ℕ) : ℕ :=
  if e = 0 then 0 else 1 + (e - 1) % (q - 1)

private lemma reduceExp_zero (q : ℕ) : reduceExp q 0 = 0 := rfl

private lemma reduceExp_le_pred {q : ℕ} (hq : 1 < q) (e : ℕ) :
    reduceExp q e ≤ q - 1 := by
  unfold reduceExp
  split_ifs with he
  · omega
  · have hmod : (e - 1) % (q - 1) < q - 1 := Nat.mod_lt _ (by omega)
    omega

private lemma reduceExp_le (q e : ℕ) : reduceExp q e ≤ e := by
  unfold reduceExp
  split_ifs with he
  · omega
  · have hmod : (e - 1) % (q - 1) ≤ e - 1 := Nat.mod_le _ _
    omega

private lemma pow_reduceExp_eq (x : K) (e : ℕ) :
    x ^ reduceExp (Nat.card K) e = x ^ e := by
  let : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card]
  unfold reduceExp
  split_ifs with he
  · simp [he]
  · by_cases hx : x = 0
    · subst hx
      have h1 : 1 + (e - 1) % (Fintype.card K - 1) ≠ 0 := by omega
      simp [zero_pow h1, zero_pow he]
    · set q1 := Fintype.card K - 1
      have hdiv : (e - 1) = q1 * ((e - 1) / q1) + (e - 1) % q1 := (Nat.div_add_mod _ _).symm
      have he_eq : e = q1 * ((e - 1) / q1) + (1 + (e - 1) % q1) := by omega
      conv_rhs => rw [he_eq, pow_add, pow_mul]
      have hpow : x ^ q1 = 1 := FiniteField.pow_card_sub_one_eq_one x hx
      rw [hpow, one_pow, one_mul]

private noncomputable def reduceMonomial (q : ℕ) (d : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  d.mapRange (reduceExp q) (reduceExp_zero q)

private noncomputable def reducePoly (p : MvPolynomial (Fin n) K) : MvPolynomial (Fin n) K :=
  ∑ d ∈ p.support, MvPolynomial.monomial (reduceMonomial (Nat.card K) d) (p.coeff d)

private lemma reducePoly_mem_restrictDegree (p : MvPolynomial (Fin n) K) :
    reducePoly p ∈ MvPolynomial.restrictDegree (Fin n) K (Nat.card K - 1) := by
  let : Fintype K := Fintype.ofFinite K
  refine Submodule.sum_mem _ fun d _ ↦ ?_
  rw [MvPolynomial.mem_restrictDegree]
  intro s hs i
  have hs' : s = reduceMonomial (Nat.card K) d :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs)
  subst hs'
  have hcard : 1 < Nat.card K := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  exact reduceExp_le_pred hcard (d i)

private lemma eval_reducePoly (p : MvPolynomial (Fin n) K) (x : Fin n → K) :
    MvPolynomial.eval x (reducePoly p) = MvPolynomial.eval x p := by
  unfold reducePoly
  rw [map_sum]
  conv_rhs => rw [MvPolynomial.as_sum p, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [MvPolynomial.eval_monomial]
  congr 1
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact pow_reduceExp_eq (x i) (d i)

/-- Every monomial in the ANF of `eval · p` is dominated coordinatewise by some monomial in the
support of `p`. -/
theorem exists_mem_support_le_of_mem_anf_eval (p : MvPolynomial (Fin n) K)
    {s : Fin n →₀ ℕ} (hs : s ∈ (anf (fun x ↦ MvPolynomial.eval x p)).support) :
    ∃ d ∈ p.support, ∀ i, s i ≤ d i := by
  have heq : reducePoly p = anf (fun x ↦ MvPolynomial.eval x p) :=
    anf_unique (reducePoly_mem_restrictDegree p) (eval_reducePoly p)
  rw [← heq] at hs
  have hmem := MvPolynomial.support_sum hs
  rw [Finset.mem_biUnion] at hmem
  rcases hmem with ⟨d, hd, hsd⟩
  have hseq : s = reduceMonomial (Nat.card K) d :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hsd)
  subst hseq
  exact ⟨d, hd, fun i ↦ reduceExp_le (Nat.card K) (d i)⟩

/-- Reducing a multivariate polynomial to its ANF over a finite field never increases its total
degree. -/
theorem totalDegree_anf_eval_le (p : MvPolynomial (Fin n) K) :
    (anf (fun x ↦ MvPolynomial.eval x p)).totalDegree ≤ p.totalDegree := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun s hs ↦ ?_
  rcases exists_mem_support_le_of_mem_anf_eval p hs with ⟨d, hd, hle⟩
  have hs_sum : (s.sum fun _ e ↦ e) = ∑ i : Fin n, s i :=
    Finsupp.sum_fintype s (fun _ e ↦ e) (fun _ ↦ rfl)
  have hd_sum : (d.sum fun _ e ↦ e) = ∑ i : Fin n, d i :=
    Finsupp.sum_fintype d (fun _ e ↦ e) (fun _ ↦ rfl)
  calc
    (s.sum fun _ e ↦ e) = ∑ i : Fin n, s i := hs_sum
    _ ≤ ∑ i : Fin n, d i := Finset.sum_le_sum fun i _ ↦ hle i
    _ = d.sum fun _ e ↦ e := hd_sum.symm
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hd

/-- Reducing a multivariate polynomial to its ANF preserves weighted degree upper bounds. -/
theorem weightedDegree_anf_eval_le (w : Fin n → ℕ) (B : ℕ) (p : MvPolynomial (Fin n) K)
    (hp : ∀ d ∈ p.support, (∑ i : Fin n, w i * d i) ≤ B) :
    ∀ s ∈ (anf (fun x ↦ MvPolynomial.eval x p)).support, (∑ i : Fin n, w i * s i) ≤ B := by
  intro s hs
  rcases exists_mem_support_le_of_mem_anf_eval p hs with ⟨d, hd, hle⟩
  exact le_trans (Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left (w i) (hle i)) (hp d hd)

/-- The algebraic degree of a scalar function `f : (Fin n → K) → K`, defined as the total degree
of its unique Algebraic Normal Form. -/
noncomputable def algDegScalar (f : (Fin n → K) → K) : ℕ :=
  (anf f).totalDegree

/-- The total degree of the ANF of `f` equals `algDegScalar f`. -/
theorem totalDegree_anf (f : (Fin n → K) → K) :
    (anf f).totalDegree = algDegScalar f := by
  rfl

/-- The algebraic degree of a vectorial function `F : (Fin n → K) → (Fin m → K)`, defined as
the maximum algebraic degree of its coordinate functions. -/
noncomputable def algDeg (F : (Fin n → K) → (Fin m → K)) : ℕ :=
  Finset.univ.sup fun i ↦ algDegScalar (coord F i)

theorem algDegScalar_eval_le (p : MvPolynomial (Fin n) K) :
    algDegScalar (fun x ↦ MvPolynomial.eval x p) ≤ p.totalDegree :=
  totalDegree_anf_eval_le p

theorem algDegScalar_le_algDeg (F : (Fin n → K) → (Fin m → K)) (i : Fin m) :
    algDegScalar (coord F i) ≤ algDeg F :=
  Finset.le_sup (f := fun j ↦ algDegScalar (coord F j)) (Finset.mem_univ i)

theorem algDeg_le_iff {F : (Fin n → K) → (Fin m → K)} {d : ℕ} :
    algDeg F ≤ d ↔ ∀ i : Fin m, algDegScalar (coord F i) ≤ d := by
  simp [algDeg]

theorem algDegScalar_zero : algDegScalar (0 : (Fin n → K) → K) = 0 := by
  simp [algDegScalar, anf_zero]

theorem algDegScalar_const (c : K) : algDegScalar (fun _ : Fin n → K ↦ c) = 0 := by
  simp [algDegScalar, anf_const]

theorem algDegScalar_coord (i : Fin n) : algDegScalar (fun x : Fin n → K ↦ x i) = 1 := by
  simp [algDegScalar, anf_coord, MvPolynomial.totalDegree_X]

theorem algDeg_fin_zero (F : (Fin n → K) → (Fin 0 → K)) : algDeg F = 0 := by
  simp [algDeg]

theorem algDegScalar_add_le (f g : (Fin n → K) → K) :
    algDegScalar (f + g) ≤ max (algDegScalar f) (algDegScalar g) := by
  simpa [algDegScalar, anf_add] using MvPolynomial.totalDegree_add (anf f) (anf g)

theorem algDegScalar_sub_le (f g : (Fin n → K) → K) :
    algDegScalar (f - g) ≤ max (algDegScalar f) (algDegScalar g) := by
  simpa [algDegScalar, anf_sub] using MvPolynomial.totalDegree_sub (anf f) (anf g)

theorem algDegScalar_smul_le (c : K) (f : (Fin n → K) → K) :
    algDegScalar (c • f) ≤ algDegScalar f := by
  simpa [algDegScalar, anf_smul] using MvPolynomial.totalDegree_smul_le c (anf f)

theorem algDegScalar_add_const (f : (Fin n → K) → K) (c : K) :
    algDegScalar (fun x ↦ f x + c) = algDegScalar f := by
  have heq : (fun x ↦ f x + c) = f + (fun _ ↦ c) := rfl
  rw [heq, algDegScalar, anf_add, anf_const]
  by_cases h0 : (anf f).totalDegree = 0
  · have hf : anf f = C ((anf f).coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
    rw [hf, ← map_add, MvPolynomial.totalDegree_C]
    exact h0.symm
  · have hlt : (C c : MvPolynomial (Fin n) K).totalDegree < (anf f).totalDegree := by
      rw [MvPolynomial.totalDegree_C]
      omega
    exact MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt hlt

theorem algDegScalar_eq_zero_iff_const (f : (Fin n → K) → K) :
    algDegScalar f = 0 ↔ ∃ c : K, ∀ x, f x = c := by
  constructor
  · intro h0
    have hC : anf f = C ((anf f).coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
    refine ⟨(anf f).coeff 0, fun x ↦ ?_⟩
    rw [← eval_anf f x]
    conv_lhs => rw [hC]
    rw [MvPolynomial.eval_C]
  · rintro ⟨c, hc⟩
    have hf : f = fun _ ↦ c := funext hc
    rw [hf, algDegScalar_const]

theorem algDegScalar_finsetSum_le {ι : Type*} (s : Finset ι) (f : ι → (Fin n → K) → K) :
    algDegScalar (∑ i ∈ s, f i) ≤ s.sup (fun i ↦ algDegScalar (f i)) := by
  rw [algDegScalar, anf_sum]
  exact MvPolynomial.totalDegree_finsetSum s (fun i ↦ anf (f i))

theorem algDegScalar_component_le (F : (Fin n → K) → (Fin m → K)) (lam : Fin m → K) :
    algDegScalar (component F lam) ≤ algDeg F := by
  have hcomp : component F lam = ∑ i : Fin m, lam i • coord F i := by
    ext x
    simp [component, coord, dotProduct, Finset.sum_apply]
  rw [hcomp]
  refine le_trans (algDegScalar_finsetSum_le Finset.univ _) ?_
  refine Finset.sup_le fun i _ ↦ ?_
  exact le_trans (algDegScalar_smul_le (lam i) (coord F i)) (algDegScalar_le_algDeg F i)

/-- Every affine scalar map `(Fin n → K) →ᵃ[K] K` has algebraic degree at most `1`. -/
theorem algDegScalar_affineMap_le_one (A : (Fin n → K) →ᵃ[K] K) :
    algDegScalar A ≤ 1 := by
  classical
  let p : MvPolynomial (Fin n) K :=
    C (A 0) + ∑ i : Fin n, C (A.linear (Pi.single i 1)) * X i
  have heval : ∀ x : Fin n → K, MvPolynomial.eval x p = A x := by
    intro x
    have hlin : A x = A.linear x + A 0 := by
      simpa using A.map_vadd (0 : Fin n → K) x
    rw [hlin, add_comm]
    simp only [p, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    congr 1
    have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : K) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hp : p.totalDegree ≤ 1 := by
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · simp [MvPolynomial.totalDegree_C]
    · refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun i _ ↦ ?_)
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  have hfun : (A : (Fin n → K) → K) = fun x ↦ MvPolynomial.eval x p :=
    funext fun x ↦ (heval x).symm
  rw [hfun]
  exact le_trans (algDegScalar_eval_le p) hp

/-- Every affine vectorial map `(Fin n → K) →ᵃ[K] (Fin m → K)` has algebraic degree at most `1`. -/
theorem algDeg_affineMap_le_one (A : (Fin n → K) →ᵃ[K] (Fin m → K)) :
    algDeg A ≤ 1 := by
  rw [algDeg_le_iff]
  intro i
  let Ai : (Fin n → K) →ᵃ[K] K := (AffineMap.proj i).comp A
  exact algDegScalar_affineMap_le_one Ai

/-- A scalar function has algebraic degree at most `1` if and only if it is an affine map. -/
theorem algDegScalar_le_one_iff_exists_affineMap (f : (Fin n → K) → K) :
    algDegScalar f ≤ 1 ↔ ∃ A : (Fin n → K) →ᵃ[K] K, (A : (Fin n → K) → K) = f := by
  classical
  constructor
  · intro hdeg
    let L : (Fin n → K) →ₗ[K] K :=
      { toFun := fun x ↦ ∑ i : Fin n, (anf f).coeff (Finsupp.single i 1) * x i
        map_add' := fun x y ↦ by
          simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by
          simp [Finset.mul_sum, mul_left_comm] }
    let A : (Fin n → K) →ᵃ[K] K :=
      { toFun := fun x ↦ L x + (anf f).coeff 0
        linear := L
        map_vadd' := fun p v ↦ by
          simp [L, mul_add, Finset.sum_add_distrib, add_assoc, add_comm] }
    refine ⟨A, funext fun x ↦ ?_⟩
    rw [← eval_anf f x]
    change (∑ i : Fin n, (anf f).coeff (Finsupp.single i 1) * x i) + (anf f).coeff 0 =
      MvPolynomial.eval x (anf f)
    rw [MvPolynomial.eval_eq']
    let S : Finset (Fin n →₀ ℕ) :=
      insert 0 (Finset.univ.image fun i : Fin n ↦ Finsupp.single i 1)
    have hsub : (anf f).support ⊆ S := by
      intro d hd
      have hd1 : (d.sum fun _ e ↦ e) ≤ 1 := le_trans (MvPolynomial.le_totalDegree hd) hdeg
      have hdsum : ∑ i : Fin n, d i ≤ 1 := by
        simpa [Finsupp.sum_fintype] using hd1
      by_cases h0 : d = 0
      · simp [S, h0]
      · have hex : ∃ i : Fin n, d i ≠ 0 := by
          by_contra hall
          push Not at hall
          exact h0 (Finsupp.ext hall)
        rcases hex with ⟨i, hi⟩
        have hdi : d i = 1 := by
          have hle : d i ≤ ∑ j : Fin n, d j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i)
          omega
        have hother : ∀ j : Fin n, j ≠ i → d j = 0 := by
          intro j hj
          have hle : d i + d j ≤ ∑ k : Fin n, d k :=
            Finset.add_le_sum (s := Finset.univ) (f := fun k ↦ d k)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ j) hj.symm
          omega
        have hd_eq : d = Finsupp.single i 1 := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [hdi]
          · simp [hother j hji, Ne.symm hji]
        rw [hd_eq]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rw [Finset.sum_subset hsub (fun d _ hd ↦ by
      simp [MvPolynomial.notMem_support_iff.mp hd])]
    have h0not : (0 : Fin n →₀ ℕ) ∉ Finset.univ.image (fun i : Fin n ↦ Finsupp.single i 1) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i hi
      have := DFunLike.congr_fun hi i
      simp at this
    conv_rhs => rw [Finset.sum_insert h0not, add_comm]
    congr 1
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        rw [Finset.prod_eq_single i]
        · simp
        · intro k _ hki
          simp [Ne.symm hki]
        · intro hi
          exact (hi (Finset.mem_univ i)).elim
      · intro i _ j _ hij
        by_contra hne
        have := DFunLike.congr_fun hij i
        simp [Ne.symm hne] at this
    · simp
  · rintro ⟨A, rfl⟩
    exact algDegScalar_affineMap_le_one A

omit [Finite K] in
/-- General algebraic-degree bound for substituting polynomials into a multivariate polynomial. -/
theorem totalDegree_aeval_le {k : ℕ} (p : MvPolynomial (Fin k) K)
    (g : Fin k → MvPolynomial (Fin n) K) (d : ℕ) (hg : ∀ i, (g i).totalDegree ≤ d) :
    (MvPolynomial.aeval g p).totalDegree ≤ p.totalDegree * d := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun s hs ↦ ?_)
  rw [MvPolynomial.aeval_monomial]
  have h1 : (algebraMap K (MvPolynomial (Fin n) K) (p.coeff s) *
      s.prod fun i e ↦ g i ^ e).totalDegree ≤
      (s.prod fun i e ↦ g i ^ e).totalDegree := by
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    simp [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C]
  refine le_trans h1 ?_
  rw [Finsupp.prod]
  refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
  calc
    ∑ i ∈ s.support, (g i ^ s i).totalDegree
        ≤ ∑ i ∈ s.support, s i * (g i).totalDegree :=
          Finset.sum_le_sum fun i _ ↦ MvPolynomial.totalDegree_pow (g i) (s i)
    _ ≤ ∑ i ∈ s.support, s i * d :=
          Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left (s i) (hg i)
    _ = (s.sum fun _ e ↦ e) * d := by
          rw [← Finset.sum_mul, Finsupp.sum]
    _ ≤ p.totalDegree * d := Nat.mul_le_mul_right d (MvPolynomial.le_totalDegree hs)

omit [Finite K] in
private lemma eval_aeval_eq {k : ℕ} (x : Fin n → K) (q : Fin k → MvPolynomial (Fin n) K)
    (p : MvPolynomial (Fin k) K) :
    MvPolynomial.eval x (MvPolynomial.aeval q p) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval x (q i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
  | mul_X p₁ i ih => rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, ih]

/-- Composition degree bound for scalar functions: `deg (f ∘ g) ≤ deg f * deg g`. -/
theorem algDegScalar_comp_le {k : ℕ} (f : (Fin k → K) → K)
    (g : (Fin n → K) → (Fin k → K)) :
    algDegScalar (f ∘ g) ≤ algDegScalar f * algDeg g := by
  let q : Fin k → MvPolynomial (Fin n) K := fun i ↦ anf (coord g i)
  let P : MvPolynomial (Fin n) K := MvPolynomial.aeval q (anf f)
  have hfun : f ∘ g = fun x ↦ MvPolynomial.eval x P := by
    ext x
    simp only [P, Function.comp_apply, eval_aeval_eq]
    have hq : (fun i ↦ MvPolynomial.eval x (q i)) = g x := by
      ext i
      exact eval_anf (coord g i) x
    rw [hq, eval_anf]
  rw [hfun]
  refine le_trans (algDegScalar_eval_le P) ?_
  exact totalDegree_aeval_le (anf f) q (algDeg g) (fun i ↦ algDegScalar_le_algDeg g i)

/-- Composition degree bound for vectorial functions: `deg (F ∘ G) ≤ deg F * deg G`. -/
theorem algDeg_comp_le {k : ℕ} (F : (Fin k → K) → (Fin m → K))
    (G : (Fin n → K) → (Fin k → K)) :
    algDeg (F ∘ G) ≤ algDeg F * algDeg G := by
  rw [algDeg_le_iff]
  intro i
  calc
    algDegScalar (coord (F ∘ G) i) = algDegScalar (coord F i ∘ G) := rfl
    _ ≤ algDegScalar (coord F i) * algDeg G := algDegScalar_comp_le (coord F i) G
    _ ≤ algDeg F * algDeg G := Nat.mul_le_mul_right _ (algDegScalar_le_algDeg F i)

/-- Precomposition with an affine map never increases scalar algebraic degree. -/
theorem algDegScalar_comp_affineMap_le {k : ℕ} (f : (Fin k → K) → K)
    (A : (Fin n → K) →ᵃ[K] (Fin k → K)) :
    algDegScalar (f ∘ A) ≤ algDegScalar f := by
  calc
    algDegScalar (f ∘ A) ≤ algDegScalar f * algDeg A := algDegScalar_comp_le f A
    _ ≤ algDegScalar f * 1 := Nat.mul_le_mul_left _ (algDeg_affineMap_le_one A)
    _ = algDegScalar f := Nat.mul_one _

/-- Precomposition with an affine bijection preserves scalar algebraic degree. -/
theorem algDegScalar_comp_affineEquiv (f : (Fin n → K) → K)
    (A : (Fin n → K) ≃ᵃ[K] (Fin n → K)) :
    algDegScalar (f ∘ A) = algDegScalar f := by
  apply le_antisymm
  · exact algDegScalar_comp_affineMap_le f A.toAffineMap
  · have h := algDegScalar_comp_affineMap_le (f ∘ A) A.symm.toAffineMap
    have hcomp : (f ∘ A) ∘ (A.symm.toAffineMap : (Fin n → K) → (Fin n → K)) = f := by
      ext x; simp
    rw [hcomp] at h
    exact h

/-- Precomposition with an affine bijection preserves vectorial algebraic degree. -/
theorem algDeg_comp_affineEquiv_right (F : (Fin n → K) → (Fin m → K))
    (A₂ : (Fin n → K) ≃ᵃ[K] (Fin n → K)) :
    algDeg (F ∘ A₂) = algDeg F := by
  unfold algDeg
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  exact algDegScalar_comp_affineEquiv (coord F i) A₂

/-- Postcomposition with an affine map never increases vectorial algebraic degree. -/
theorem algDeg_comp_affineMap_left_le {k : ℕ} (A₁ : (Fin m → K) →ᵃ[K] (Fin k → K))
    (F : (Fin n → K) → (Fin m → K)) :
    algDeg (A₁ ∘ F) ≤ algDeg F := by
  rw [algDeg_le_iff]
  intro i
  classical
  have hcoord : coord (A₁ ∘ F) i =
      fun x ↦ (∑ j : Fin m, A₁.linear (Pi.single j 1) i • coord F j x) + A₁ 0 i := by
    ext x
    have h1 : A₁ (F x) = A₁.linear (F x) + A₁ 0 := by
      simpa using A₁.map_vadd (0 : Fin m → K) (F x)
    have hFx : F x = ∑ j : Fin m, F x j • Pi.single j (1 : K) := by
      ext l; simp [Finset.sum_apply, Pi.single_apply]
    simp only [coord, Function.comp_apply, h1, Pi.add_apply]
    congr 1
    conv_lhs => rw [hFx, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hcoord, algDegScalar_add_const]
  have hsum : (fun x ↦ ∑ j : Fin m, A₁.linear (Pi.single j 1) i • coord F j x) =
      ∑ j : Fin m, A₁.linear (Pi.single j 1) i • coord F j := by
    ext x; simp [Finset.sum_apply]
  rw [hsum]
  refine le_trans (algDegScalar_finsetSum_le Finset.univ _) (Finset.sup_le fun j _ ↦ ?_)
  exact le_trans (algDegScalar_smul_le _ _) (algDegScalar_le_algDeg F j)

/-- Postcomposition with an affine bijection preserves vectorial algebraic degree. -/
theorem algDeg_comp_affineEquiv_left (A₁ : (Fin m → K) ≃ᵃ[K] (Fin m → K))
    (F : (Fin n → K) → (Fin m → K)) :
    algDeg (A₁ ∘ F) = algDeg F := by
  apply le_antisymm
  · exact algDeg_comp_affineMap_left_le A₁.toAffineMap F
  · have h := algDeg_comp_affineMap_left_le A₁.symm.toAffineMap (A₁ ∘ F)
    have hcomp : (A₁.symm.toAffineMap : (Fin m → K) → (Fin m → K)) ∘ (A₁ ∘ F) = F := by
      ext x; simp
    rw [hcomp] at h
    exact h

/-- Adding an affine map preserves algebraic degree whenever `2 ≤ algDeg F`. -/
theorem algDeg_add_affineMap_of_two_le (F : (Fin n → K) → (Fin m → K))
    (A : (Fin n → K) →ᵃ[K] (Fin m → K)) (hF : 2 ≤ algDeg F) :
    algDeg (fun x ↦ F x + A x) = algDeg F := by
  have hle : algDeg (fun x ↦ F x + A x) ≤ algDeg F := by
    rw [algDeg_le_iff]
    intro i
    have hc : coord (fun x ↦ F x + A x) i = coord F i + coord A i := rfl
    rw [hc]
    refine le_trans (algDegScalar_add_le _ _) (max_le (algDegScalar_le_algDeg F i) ?_)
    exact le_trans (algDegScalar_le_algDeg A i)
      (le_trans (algDeg_affineMap_le_one A) (by omega))
  apply le_antisymm hle
  by_cases hm : m = 0
  · subst hm
    simp [algDeg] at hF
  · have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun j ↦ algDegScalar (coord F j))
    have hFi : algDegScalar (coord F i) = algDeg F := hi.symm
    have hAi : algDegScalar (coord A i) ≤ 1 :=
      le_trans (algDegScalar_le_algDeg A i) (algDeg_affineMap_le_one A)
    have hlt : (anf (coord A i)).totalDegree < (anf (coord F i)).totalDegree := by
      change algDegScalar (coord A i) < algDegScalar (coord F i)
      omega
    have hsum : algDegScalar (coord (fun x ↦ F x + A x) i) = algDeg F := by
      have hc : coord (fun x ↦ F x + A x) i = coord F i + coord A i := rfl
      rw [hc, algDegScalar, anf_add,
        MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt hlt]
      exact hFi
    rw [← hsum]
    exact algDegScalar_le_algDeg (fun x ↦ F x + A x) i

end ANFProps

section Graph

/-- The graph `{(v, F v) | v ∈ K^n} ⊆ K^n × K^m` of a function `F : (Fin n → K) → (Fin m → K)`. -/
@[expose] def graph {K : Type*} {n m : ℕ}
    (F : (Fin n → K) → (Fin m → K)) : Set ((Fin n → K) × (Fin m → K)) :=
  { p | p.2 = F p.1 }

theorem mem_graph_iff {K : Type*} {n m : ℕ}
    (F : (Fin n → K) → (Fin m → K)) (p : (Fin n → K) × (Fin m → K)) :
    p ∈ graph F ↔ p.2 = F p.1 :=
  Iff.rfl

theorem graph_eq_range {K : Type*} {n m : ℕ}
    (F : (Fin n → K) → (Fin m → K)) :
    graph F = Set.range (fun v ↦ (v, F v)) := by
  ext ⟨x, y⟩
  simp [graph, eq_comm]

theorem graph_injective {K : Type*} {n m : ℕ} :
    Function.Injective (graph (K := K) (n := n) (m := m)) := by
  intro F G hFG
  ext x i
  have hx : (x, F x) ∈ graph G := hFG ▸ rfl
  exact congrFun hx i

end Graph

section Equivalences

variable {K : Type*} [Field K] {n m : ℕ}

/-- Definition 1 (`\label{def:eq}`, item 1): `F` and `G` are affine equivalent if there exist
affine bijections `A₁` of `K^m` and `A₂` of `K^n` such that `G = A₁ ∘ F ∘ A₂`. -/
def IsAffineEquiv (F G : (Fin n → K) → (Fin m → K)) : Prop :=
  ∃ (A₁ : (Fin m → K) ≃ᵃ[K] (Fin m → K)) (A₂ : (Fin n → K) ≃ᵃ[K] (Fin n → K)),
    G = A₁ ∘ F ∘ A₂

/-- Definition 1 (`\label{def:eq}`, item 2): `F` and `G` are extended affine (EA) equivalent if
`G = A₁ ∘ F ∘ A₂ + A` for affine bijections `A₁, A₂` and an affine map `A : K^n →ᵃ[K] K^m`. -/
def IsEAEquiv (F G : (Fin n → K) → (Fin m → K)) : Prop :=
  ∃ (A₁ : (Fin m → K) ≃ᵃ[K] (Fin m → K)) (A₂ : (Fin n → K) ≃ᵃ[K] (Fin n → K))
    (A : (Fin n → K) →ᵃ[K] (Fin m → K)),
    G = fun x ↦ A₁ (F (A₂ x)) + A x

/-- Definition 1 (`\label{def:eq}`, item 3): `F` and `G` are CCZ equivalent if there exists an
affine bijection `𝒜` of `K^n × K^m` mapping the graph of `F` onto the graph of `G`. -/
def IsCCZEquiv (F G : (Fin n → K) → (Fin m → K)) : Prop :=
  ∃ 𝒜 : ((Fin n → K) × (Fin m → K)) ≃ᵃ[K] ((Fin n → K) × (Fin m → K)),
    𝒜 '' graph F = graph G

theorem isAffineEquiv_iff (F G : (Fin n → K) → (Fin m → K)) :
    IsAffineEquiv F G ↔
      ∃ (A₁ : (Fin m → K) ≃ᵃ[K] (Fin m → K)) (A₂ : (Fin n → K) ≃ᵃ[K] (Fin n → K)),
        G = A₁ ∘ F ∘ A₂ := by
  rfl

theorem isEAEquiv_iff (F G : (Fin n → K) → (Fin m → K)) :
    IsEAEquiv F G ↔
      ∃ (A₁ : (Fin m → K) ≃ᵃ[K] (Fin m → K)) (A₂ : (Fin n → K) ≃ᵃ[K] (Fin n → K))
        (A : (Fin n → K) →ᵃ[K] (Fin m → K)),
        G = fun x ↦ A₁ (F (A₂ x)) + A x := by
  rfl

theorem isCCZEquiv_iff (F G : (Fin n → K) → (Fin m → K)) :
    IsCCZEquiv F G ↔
      ∃ 𝒜 : ((Fin n → K) × (Fin m → K)) ≃ᵃ[K] ((Fin n → K) × (Fin m → K)),
        𝒜 '' graph F = graph G := by
  rfl

theorem isAffineEquiv_refl (F : (Fin n → K) → (Fin m → K)) : IsAffineEquiv F F :=
  ⟨AffineEquiv.refl K _, AffineEquiv.refl K _, rfl⟩

theorem isAffineEquiv_symm {F G : (Fin n → K) → (Fin m → K)} (h : IsAffineEquiv F G) :
    IsAffineEquiv G F := by
  rcases h with ⟨A₁, A₂, rfl⟩
  refine ⟨A₁.symm, A₂.symm, ?_⟩
  ext x i
  simp

theorem isAffineEquiv_trans {F G H : (Fin n → K) → (Fin m → K)}
    (h1 : IsAffineEquiv F G) (h2 : IsAffineEquiv G H) :
    IsAffineEquiv F H := by
  rcases h1 with ⟨A₁, A₂, rfl⟩
  rcases h2 with ⟨B₁, B₂, rfl⟩
  refine ⟨A₁.trans B₁, B₂.trans A₂, ?_⟩
  ext x i
  simp

/-- Affine equivalence is a particular case of EA equivalence (Section 2.1). -/
theorem IsAffineEquiv.toEA {F G : (Fin n → K) → (Fin m → K)} (h : IsAffineEquiv F G) :
    IsEAEquiv F G := by
  rcases h with ⟨A₁, A₂, rfl⟩
  refine ⟨A₁, A₂, AffineMap.const K (Fin n → K) (0 : Fin m → K), ?_⟩
  ext x i
  simp

theorem isEAEquiv_refl (F : (Fin n → K) → (Fin m → K)) : IsEAEquiv F F :=
  (isAffineEquiv_refl F).toEA

theorem isEAEquiv_symm {F G : (Fin n → K) → (Fin m → K)} (h : IsEAEquiv F G) :
    IsEAEquiv G F := by
  rcases h with ⟨A₁, A₂, A, rfl⟩
  let negLin : (Fin m → K) →ₗ[K] (Fin m → K) := -A₁.symm.linear.toLinearMap
  let A' : (Fin n → K) →ᵃ[K] (Fin m → K) :=
    negLin.toAffineMap.comp (A.comp A₂.symm.toAffineMap)
  refine ⟨A₁.symm, A₂.symm, A', ?_⟩
  ext x i
  have h1 : A₁.symm (A₁ (F x) + A (A₂.symm x)) =
      A₁.symm.linear (A (A₂.symm x)) + A₁.symm (A₁ (F x)) := by
    have := A₁.symm.map_vadd (A₁ (F x)) (A (A₂.symm x))
    simpa [vadd_eq_add, add_comm] using this
  have hA' : A' x = -A₁.symm.linear (A (A₂.symm x)) := rfl
  simp only [AffineEquiv.apply_symm_apply, Pi.add_apply, h1, hA',
    AffineEquiv.symm_apply_apply, Pi.neg_apply]
  ring

theorem isEAEquiv_trans {F G H : (Fin n → K) → (Fin m → K)}
    (h1 : IsEAEquiv F G) (h2 : IsEAEquiv G H) :
    IsEAEquiv F H := by
  rcases h1 with ⟨A₁, A₂, A, rfl⟩
  rcases h2 with ⟨B₁, B₂, B, rfl⟩
  let C₁ : (Fin n → K) →ᵃ[K] (Fin m → K) :=
    B₁.linear.toLinearMap.toAffineMap.comp (A.comp B₂.toAffineMap) + B
  refine ⟨A₁.trans B₁, B₂.trans A₂, C₁, ?_⟩
  ext x i
  have hB : B₁ (A₁ (F (A₂ (B₂ x))) + A (B₂ x)) =
      B₁.linear (A (B₂ x)) + B₁ (A₁ (F (A₂ (B₂ x)))) := by
    have := B₁.map_vadd (A₁ (F (A₂ (B₂ x)))) (A (B₂ x))
    simpa [vadd_eq_add, add_comm] using this
  have hC : C₁ x = B₁.linear (A (B₂ x)) + B x := rfl
  simp only [AffineEquiv.trans_apply, Pi.add_apply, hB, hC]
  ring

/-- EA equivalence is a particular case of CCZ equivalence (Section 2.1). -/
theorem IsEAEquiv.toCCZ {F G : (Fin n → K) → (Fin m → K)} (h : IsEAEquiv F G) :
    IsCCZEquiv F G := by
  rcases h with ⟨A₁, A₂, A, rfl⟩
  let L : ((Fin n → K) × (Fin m → K)) ≃ₗ[K] ((Fin n → K) × (Fin m → K)) :=
    { toFun := fun p ↦ (A₂.symm.linear p.1, A₁.linear p.2 + A.linear (A₂.symm.linear p.1))
      invFun := fun q ↦ (A₂.linear q.1, A₁.symm.linear (q.2 - A.linear q.1))
      map_add' := fun p q ↦ by
        ext i <;> simp [map_add, add_assoc, add_comm, add_left_comm]
      map_smul' := fun c p ↦ by
        ext i <;> simp [map_smul, smul_add]
      left_inv := fun ⟨x, y⟩ ↦ by
        ext i <;> simp
      right_inv := fun ⟨x, y⟩ ↦ by
        ext i <;> simp }
  let 𝒜 : ((Fin n → K) × (Fin m → K)) ≃ᵃ[K] ((Fin n → K) × (Fin m → K)) :=
    AffineEquiv.mk'
      (fun p ↦ (A₂.symm p.1, A₁ p.2 + A (A₂.symm p.1)))
      L (0, 0) (fun ⟨x, y⟩ ↦ by
        have hA₂ : A₂.symm x = A₂.symm.linear x + A₂.symm 0 := by
          simpa using A₂.symm.map_vadd (0 : Fin n → K) x
        have hA₁ : A₁ y = A₁.linear y + A₁ 0 := by
          simpa using A₁.map_vadd (0 : Fin m → K) y
        have hA : A (A₂.symm x) = A.linear (A₂.symm.linear x) + A (A₂.symm 0) := by
          rw [hA₂]
          simpa using A.map_vadd (A₂.symm 0) (A₂.symm.linear x)
        have hsub : ((x, y) : (Fin n → K) × (Fin m → K)) -ᵥ (0, 0) = (x, y) := by simp
        rw [hsub]
        ext i
        · simp [L, hA₂]
        · simp only [L, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
            vadd_eq_add, Prod.snd_add, Pi.add_apply]
          rw [hA₁, hA]
          simp only [Pi.add_apply]
          ring)
  refine ⟨𝒜, ?_⟩
  ext ⟨u, v⟩
  simp only [Set.mem_image, graph, Set.mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨x, y, rfl, hpair⟩
    have h𝒜 : 𝒜 (x, F x) = (A₂.symm x, A₁ (F x) + A (A₂.symm x)) := rfl
    rw [h𝒜] at hpair
    have hu : A₂.symm x = u := congrArg Prod.fst hpair
    have hv : A₁ (F x) + A (A₂.symm x) = v := congrArg Prod.snd hpair
    have hx : x = A₂ u := by rw [← hu, AffineEquiv.apply_symm_apply]
    rw [← hv, hu, hx]
  · intro hv
    refine ⟨A₂ u, F (A₂ u), rfl, ?_⟩
    change (A₂.symm (A₂ u), A₁ (F (A₂ u)) + A (A₂.symm (A₂ u))) = (u, v)
    rw [AffineEquiv.symm_apply_apply, hv]

theorem isCCZEquiv_refl (F : (Fin n → K) → (Fin m → K)) : IsCCZEquiv F F :=
  ⟨AffineEquiv.refl K _, by simp⟩

theorem isCCZEquiv_symm {F G : (Fin n → K) → (Fin m → K)} (h : IsCCZEquiv F G) :
    IsCCZEquiv G F := by
  rcases h with ⟨𝒜, h𝒜⟩
  refine ⟨𝒜.symm, ?_⟩
  rw [← h𝒜, Set.image_image]
  simp

theorem isCCZEquiv_trans {F G H : (Fin n → K) → (Fin m → K)}
    (h1 : IsCCZEquiv F G) (h2 : IsCCZEquiv G H) :
    IsCCZEquiv F H := by
  rcases h1 with ⟨𝒜, h𝒜⟩
  rcases h2 with ⟨ℬ, hℬ⟩
  refine ⟨𝒜.trans ℬ, ?_⟩
  rw [show (𝒜.trans ℬ : _ → _) = ℬ ∘ 𝒜 from rfl, Set.image_comp, h𝒜, hℬ]

/-- Affine equivalence preserves bijectivity (Section 2.1). -/
theorem IsAffineEquiv.bijective_iff {F G : (Fin n → K) → (Fin n → K)}
    (h : IsAffineEquiv F G) :
    Function.Bijective F ↔ Function.Bijective G := by
  rcases h with ⟨A₁, A₂, rfl⟩
  constructor
  · intro hF
    exact A₁.bijective.comp (hF.comp A₂.bijective)
  · intro hG
    have hF : F = A₁.symm ∘ (A₁ ∘ F ∘ A₂) ∘ A₂.symm := by
      ext x i; simp
    rw [hF]
    exact A₁.symm.bijective.comp (hG.comp A₂.symm.bijective)

/-- Affine equivalence preserves algebraic degree (Section 2.1). -/
theorem IsAffineEquiv.algDeg_eq [Finite K] {F G : (Fin n → K) → (Fin m → K)}
    (h : IsAffineEquiv F G) :
    algDeg G = algDeg F := by
  rcases h with ⟨A₁, A₂, rfl⟩
  rw [algDeg_comp_affineEquiv_left, algDeg_comp_affineEquiv_right]

/-- EA equivalence preserves algebraic degree for non-affine functions `2 ≤ algDeg F`
(Section 2.1). -/
theorem IsEAEquiv.algDeg_eq_of_two_le [Finite K] {F G : (Fin n → K) → (Fin m → K)}
    (h : IsEAEquiv F G) (hF : 2 ≤ algDeg F) :
    algDeg G = algDeg F := by
  rcases h with ⟨A₁, A₂, A, rfl⟩
  have h1 : algDeg (A₁ ∘ F ∘ A₂) = algDeg F := by
    rw [algDeg_comp_affineEquiv_left, algDeg_comp_affineEquiv_right]
  have h2 : 2 ≤ algDeg (A₁ ∘ F ∘ A₂) := h1 ▸ hF
  rw [show (fun x ↦ A₁ (F (A₂ x)) + A x) = (fun x ↦ (A₁ ∘ F ∘ A₂) x + A x) from rfl,
    algDeg_add_affineMap_of_two_le _ A h2, h1]

/-- Section 2.2: A linear bijection `ℒ = (L₁, L₂)` of `K^n × K^m` maps `graph F` onto `graph G`
if and only if `F₁(z) = L₁(z, F(z))` is bijective and `G (F₁ z) = F₂ z` for all `z`, where
`F₂(z) = L₂(z, F(z))`. -/
theorem linearCCZ_iff_bijective_and_comp
    (ℒ : ((Fin n → K) × (Fin m → K)) ≃ₗ[K] ((Fin n → K) × (Fin m → K)))
    (F G : (Fin n → K) → (Fin m → K)) :
    (ℒ '' graph F = graph G) ↔
      Function.Bijective (fun z ↦ (ℒ (z, F z)).1) ∧
        ∀ z, G (ℒ (z, F z)).1 = (ℒ (z, F z)).2 := by
  constructor
  · intro hEq
    have hcomp : ∀ z, G (ℒ (z, F z)).1 = (ℒ (z, F z)).2 := by
      intro z
      have hmem : ℒ (z, F z) ∈ graph G := by
        rw [← hEq]
        exact ⟨(z, F z), rfl, rfl⟩
      exact hmem.symm
    refine ⟨⟨?_, ?_⟩, hcomp⟩
    · intro z₁ z₂ h1
      dsimp only at h1
      have h2 : (ℒ (z₁, F z₁)).2 = (ℒ (z₂, F z₂)).2 := by
        rw [← hcomp z₁, ← hcomp z₂, h1]
      have hp : ℒ (z₁, F z₁) = ℒ (z₂, F z₂) := Prod.ext h1 h2
      exact congrArg Prod.fst (ℒ.injective hp)
    · intro u
      have hmem : (u, G u) ∈ ℒ '' graph F := hEq.symm ▸ rfl
      rcases hmem with ⟨⟨z, w⟩, hw, hpair⟩
      have hw' : w = F z := hw
      subst hw'
      exact ⟨z, congrArg Prod.fst hpair⟩
  · rintro ⟨hbij, hcomp⟩
    ext ⟨u, v⟩
    simp only [Set.mem_image, graph, Set.mem_ofPred_eq, Prod.exists]
    constructor
    · rintro ⟨z, w, rfl, hpair⟩
      have hu : (ℒ (z, F z)).1 = u := congrArg Prod.fst hpair
      have hv : (ℒ (z, F z)).2 = v := congrArg Prod.snd hpair
      rw [← hv, ← hu, hcomp z]
    · intro hv
      obtain ⟨z, hz⟩ := hbij.2 u
      dsimp only at hz
      refine ⟨z, F z, rfl, Prod.ext hz ?_⟩
      rw [← hcomp z, hz, hv]

/-- Section 2.2: When `ℒ = (L₁, L₂)` is linear, both `F₁(z) = L₁(z, F z)` and `F₂(z) = L₂(z, F z)`
have algebraic degree at most `max (algDeg F) 1`. -/
theorem linearCCZ_fst_snd_algDeg_le [Finite K]
    (ℒ : ((Fin n → K) × (Fin m → K)) ≃ₗ[K] ((Fin n → K) × (Fin m → K)))
    (F : (Fin n → K) → (Fin m → K)) :
    algDeg (fun z ↦ (ℒ (z, F z)).1) ≤ max (algDeg F) 1 ∧
      algDeg (fun z ↦ (ℒ (z, F z)).2) ≤ max (algDeg F) 1 := by
  have hsplit : ∀ {k : ℕ} (M : ((Fin n → K) × (Fin m → K)) →ₗ[K] (Fin k → K)),
      algDeg (fun z ↦ M (z, F z)) ≤ max (algDeg F) 1 := by
    intro k M
    let M₁ : (Fin n → K) →ₗ[K] (Fin k → K) := M.comp (LinearMap.inl K _ _)
    let M₂ : (Fin m → K) →ₗ[K] (Fin k → K) := M.comp (LinearMap.inr K _ _)
    have hfun : (fun z ↦ M (z, F z)) = fun z ↦ M₁ z + M₂ (F z) := by
      ext z i
      have hdecomp : (z, F z) = (z, 0) + (0, F z) := by simp
      conv_lhs => rw [hdecomp, map_add]
      rfl
    rw [hfun, algDeg_le_iff]
    intro i
    have hc : coord (fun z ↦ M₁ z + M₂ (F z)) i = coord M₁ i + coord (M₂ ∘ F) i := rfl
    rw [hc]
    refine le_trans (algDegScalar_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (algDegScalar_le_algDeg M₁.toAffineMap i)
        (le_trans (algDeg_affineMap_le_one M₁.toAffineMap) (le_max_right _ _))
    · exact le_trans (algDegScalar_le_algDeg (M₂.toAffineMap ∘ F) i)
        (le_trans (algDeg_comp_affineMap_left_le M₂.toAffineMap F) (le_max_left _ _))
  exact ⟨hsplit ((LinearMap.fst K _ _).comp ℒ.toLinearMap),
    hsplit ((LinearMap.snd K _ _).comp ℒ.toLinearMap)⟩

end Equivalences

section ComponentDegrees

variable {K : Type*} [Field K] {n m : ℕ}

/-- The adjoint (transpose) linear map `L*` on `K^m` satisfying `x ⬝ᵥ L y = L* x ⬝ᵥ y`
(used in Section 4.1 and Lemma `lemma:linearstructures`). -/
noncomputable def adjointLin (L : (Fin m → K) →ₗ[K] (Fin m → K)) :
    (Fin m → K) →ₗ[K] (Fin m → K) :=
  Matrix.mulVecLin (LinearMap.toMatrix' L).transpose

theorem dotProduct_apply_eq_adjointLin_dotProduct (L : (Fin m → K) →ₗ[K] (Fin m → K))
    (x y : Fin m → K) :
    dotProduct x (L y) = dotProduct (adjointLin L x) y := by
  have hLy : L y = (LinearMap.toMatrix' L).mulVec y := by
    have h := LinearMap.congr_fun (Matrix.toLin'_toMatrix' L) y
    simpa only [Matrix.toLin'_apply] using h.symm
  rw [hLy, adjointLin, Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec,
    Matrix.mulVec_transpose]

theorem adjointLin_comp (L₁ L₂ : (Fin m → K) →ₗ[K] (Fin m → K)) :
    adjointLin (L₁.comp L₂) = (adjointLin L₂).comp (adjointLin L₁) := by
  ext x i
  simp [adjointLin, LinearMap.toMatrix'_comp, Matrix.transpose_mul]

theorem adjointLin_id : adjointLin (LinearMap.id : (Fin m → K) →ₗ[K] (Fin m → K)) =
    LinearMap.id := by
  ext x i
  simp [adjointLin]

/-- The adjoint linear equivalence `L*` of a linear bijection `L : K^m ≃ₗ[K] K^m`. -/
noncomputable def adjointEquiv (L : (Fin m → K) ≃ₗ[K] (Fin m → K)) :
    (Fin m → K) ≃ₗ[K] (Fin m → K) :=
  LinearEquiv.ofLinearMap (adjointLin L.toLinearMap) (adjointLin L.symm.toLinearMap)
    (by
      rw [← adjointLin_comp]
      have h : L.symm.toLinearMap.comp L.toLinearMap = LinearMap.id := L.symm_comp
      rw [h, adjointLin_id])
    (by
      rw [← adjointLin_comp]
      have h : L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id := L.comp_symm
      rw [h, adjointLin_id])

theorem dotProduct_apply_eq_adjointEquiv_dotProduct (L : (Fin m → K) ≃ₗ[K] (Fin m → K))
    (x y : Fin m → K) :
    dotProduct x (L y) = dotProduct (adjointEquiv L x) y :=
  dotProduct_apply_eq_adjointLin_dotProduct L.toLinearMap x y

/-- Componentwise algebraic degree identity under affine equivalence `G_pub = A₁ ∘ G ∘ A₂`. -/
theorem algDegScalar_component_affineEquiv [Finite K]
    (G : (Fin n → K) → (Fin m → K))
    (A₁ : (Fin m → K) ≃ᵃ[K] (Fin m → K))
    (A₂ : (Fin n → K) ≃ᵃ[K] (Fin n → K))
    (lam : Fin m → K) :
    algDegScalar (component (A₁ ∘ G ∘ A₂) lam) =
      algDegScalar (component G (adjointEquiv A₁.linear lam)) := by
  have hcomp : component (A₁ ∘ G ∘ A₂) lam =
      fun x ↦ component G (adjointEquiv A₁.linear lam) (A₂ x) + dotProduct lam (A₁ 0) := by
    ext x
    have hA₁ : A₁ (G (A₂ x)) = A₁.linear (G (A₂ x)) + A₁ 0 := by
      simpa using A₁.map_vadd (0 : Fin m → K) (G (A₂ x))
    simp only [component, Function.comp_apply, hA₁, dotProduct_add]
    rw [dotProduct_apply_eq_adjointEquiv_dotProduct]
  rw [hcomp, algDegScalar_add_const]
  exact algDegScalar_comp_affineEquiv (component G (adjointEquiv A₁.linear lam)) A₂

/-- Section 4.1: Affine equivalence preserves the multiset of algebraic degrees of all
components. -/
theorem multiset_component_algDeg_affineEquiv [Fintype K]
    (G : (Fin n → K) → (Fin m → K))
    (A₁ : (Fin m → K) ≃ᵃ[K] (Fin m → K))
    (A₂ : (Fin n → K) ≃ᵃ[K] (Fin n → K)) :
    Finset.univ.val.map (fun lam ↦ algDegScalar (component (A₁ ∘ G ∘ A₂) lam)) =
      Finset.univ.val.map (fun lam ↦ algDegScalar (component G lam)) := by
  have hfun : (fun lam ↦ algDegScalar (component (A₁ ∘ G ∘ A₂) lam)) =
      (fun lam ↦ algDegScalar (component G lam)) ∘ (adjointEquiv A₁.linear) := by
    ext lam
    exact algDegScalar_component_affineEquiv G A₁ A₂ lam
  rw [hfun, ← Multiset.map_map]
  congr 1
  exact congrArg Finset.val (Finset.map_univ_equiv (adjointEquiv A₁.linear).toEquiv)

/-- Section 4.1: For every degree predicate `P`, the number of nonzero components whose algebraic
degree satisfies `P` is invariant under affine equivalence. -/
theorem card_nonzero_components_algDeg_eq_affineEquiv [Finite K]
    (G : (Fin n → K) → (Fin m → K))
    (A₁ : (Fin m → K) ≃ᵃ[K] (Fin m → K))
    (A₂ : (Fin n → K) ≃ᵃ[K] (Fin n → K))
    (P : ℕ → Prop) :
    Nat.card { lam : Fin m → K // lam ≠ 0 ∧ P (algDegScalar (component (A₁ ∘ G ∘ A₂) lam)) } =
      Nat.card { lam : Fin m → K // lam ≠ 0 ∧ P (algDegScalar (component G lam)) } := by
  refine Nat.card_congr
    { toFun := fun ⟨lam, hne, hP⟩ ↦
        ⟨adjointEquiv A₁.linear lam,
         by simpa using (adjointEquiv A₁.linear).map_ne_zero_iff.mpr hne,
         (algDegScalar_component_affineEquiv G A₁ A₂ lam) ▸ hP⟩
      invFun := fun ⟨gam, hne, hP⟩ ↦
        ⟨(adjointEquiv A₁.linear).symm gam,
         by simpa using (adjointEquiv A₁.linear).symm.map_ne_zero_iff.mpr hne,
         by
           rw [algDegScalar_component_affineEquiv, LinearEquiv.apply_symm_apply]
           exact hP⟩
      left_inv := fun ⟨lam, _, _⟩ ↦ Subtype.ext (LinearEquiv.symm_apply_apply _ _)
      right_inv := fun ⟨gam, _, _⟩ ↦ Subtype.ext (LinearEquiv.apply_symm_apply _ _) }

end ComponentDegrees

end Papers.arxiv_2405_20968
