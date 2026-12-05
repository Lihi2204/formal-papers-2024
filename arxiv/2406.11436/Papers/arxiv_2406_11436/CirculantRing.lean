module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Robert Christian Subroto, "Wedderburn decomposition of commutative semisimple group algebras using
the Combinatorial Nullstellensatz", arXiv:2406.11436 (v1), https://arxiv.org/abs/2406.11436.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2406_11436/README.md. -/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Circulant Rings and Group Algebras of Products of Cyclic Groups

This module formalizes multivariate polynomial degree conventions, cyclotomic ideals, circulant
rings, and the explicit $k$-algebra isomorphism between the group algebra
$k[\mathbb{Z}_{m_1} \times \cdots \times \mathbb{Z}_{m_n}]$ and the circulant ring
$k[X_1, \dots, X_n] / (X_1^{m_1} - 1, \dots, X_n^{m_n} - 1)$ over any commutative ring $k$.

## Main declarations

- `Papers.arxiv_2406_11436.subrotoDegreeExample`,
  `Papers.arxiv_2406_11436.subrotoDegreeExample_degrees`: concrete total and partial degree
  calculation for
  $X_1^2 - 6 X_1 X_2^2 X_3^3 - 4 X_1 X_2^4 - 7 X_1^2 \in \mathbb{R}[X_1, X_2, X_3]$.
- `Papers.arxiv_2406_11436.cyclotomicIdeal`, `Papers.arxiv_2406_11436.CirculantRing`,
  `Papers.arxiv_2406_11436.CirculantRing.mk`: the cyclotomic ideal
  $\mathfrak{a}_{\vec{m}} = (X_1^{m_1} - 1, \dots, X_n^{m_n} - 1)$ and the circulant ring
  $\mathcal{C}_{\vec{m}/k} = k[X_1, \dots, X_n] / \mathfrak{a}_{\vec{m}}$.
- `Papers.arxiv_2406_11436.CirculantRing.groupAlgebraEquiv`,
  `Papers.arxiv_2406_11436.CirculantRing.mulGroupAlgebraEquiv`: explicit $k$-algebra
  isomorphisms $k[\prod_{i=1}^n \mathbb{Z}/m_i\mathbb{Z}] \simeq_{\mathrm{Alg}[k]}
  \mathcal{C}_{\vec{m}/k}$ in both additive and multiplicative group-algebra forms.

## Source correspondence

- `CiA_paper4_v1.tex` (`arXiv:2406.11436v1`, lines 291–403):
  - Section 1.2 (Example 1.1, lines 291–294):
    `subrotoDegreeExample`, `subrotoDegreeExample_def`, `subrotoDegreeExample_degrees`.
  - Section 2.1 (Definition 2.1, lines 330–336):
    `cyclotomicIdeal`, `cyclotomicIdeal_def`, `X_pow_sub_one_mem_cyclotomicIdeal`,
    `map_cyclotomicIdeal`, `CirculantRing`, `CirculantRing.mk`, `CirculantRing.mk_def`,
    `CirculantRing.mk_eq_quotientMk`, `CirculantRing.mk_surjective`,
    `CirculantRing.mk_eq_zero_iff`, `CirculantRing.mk_X_pow`, `CirculantRing.quotientMk_X_pow`.
  - Section 2.2 (Theorem 2.3, lines 360–403):
    `CirculantRing.groupAlgebraEquiv`, `CirculantRing.groupAlgebraEquiv_single`,
    `CirculantRing.groupAlgebraEquiv_symm_mk_X`, `CirculantRing.groupAlgebraEquiv_apply`,
    `CirculantRing.groupAlgebraEquiv_apply_eq_sum_univ`, `CirculantRing.mulGroupAlgebraEquiv`,
    `CirculantRing.mulGroupAlgebraEquiv_def`, `CirculantRing.mulGroupAlgebraEquiv_single`,
    `CirculantRing.mulGroupAlgebraEquiv_symm_mk_X`.
-/

public section

namespace Papers.arxiv_2406_11436

open MvPolynomial

/-! ### Total and partial degree example -/

/-- The trivariate real polynomial
$X_1^2 - 6 X_1 X_2^2 X_3^3 - 4 X_1 X_2^4 - 7 X_1^2 \in \mathbb{R}[X_1, X_2, X_3]$
(with variables indexed by `Fin 3`). -/
noncomputable def subrotoDegreeExample : MvPolynomial (Fin 3) ℝ :=
  X 0 ^ 2 - 6 * X 0 * X 1 ^ 2 * X 2 ^ 3 - 4 * X 0 * X 1 ^ 4 - 7 * X 0 ^ 2

/-- Definitional unfolding of `Papers.arxiv_2406_11436.subrotoDegreeExample`. -/
theorem subrotoDegreeExample_def :
    subrotoDegreeExample =
      (X 0 ^ 2 - 6 * X 0 * X 1 ^ 2 * X 2 ^ 3 - 4 * X 0 * X 1 ^ 4 - 7 * X 0 ^ 2 :
        MvPolynomial (Fin 3) ℝ) := by
  rfl

private noncomputable def degExExp₁ : Fin 3 →₀ ℕ := Finsupp.single 0 2

private noncomputable def degExExp₂ : Fin 3 →₀ ℕ :=
  Finsupp.single 0 1 + Finsupp.single 1 2 + Finsupp.single 2 3

private noncomputable def degExExp₃ : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 4

private lemma degExExp_ne₁₂ : degExExp₁ ≠ degExExp₂ := by
  intro h
  have h0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h
  simp [degExExp₁, degExExp₂] at h0

private lemma degExExp_ne₁₃ : degExExp₁ ≠ degExExp₃ := by
  intro h
  have h0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h
  simp [degExExp₁, degExExp₃] at h0

private lemma degExExp_ne₂₃ : degExExp₂ ≠ degExExp₃ := by
  intro h
  have h2 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h
  simp [degExExp₂, degExExp₃] at h2

private lemma subrotoDegreeExample_eq_monomials :
    subrotoDegreeExample =
      monomial degExExp₁ (-6 : ℝ) + monomial degExExp₂ (-6 : ℝ) +
        monomial degExExp₃ (-4 : ℝ) := by
  have hring :
      subrotoDegreeExample =
        C (-6 : ℝ) * X 0 ^ 2 + C (-6 : ℝ) * (X 0 ^ 1 * X 1 ^ 2 * X 2 ^ 3) +
          C (-4 : ℝ) * (X 0 ^ 1 * X 1 ^ 4) := by
    rw [subrotoDegreeExample_def]
    simp only [map_neg, map_ofNat, pow_one]
    ring
  rw [hring]
  simp only [X_pow_eq_monomial, monomial_mul_monomial, C_mul_monomial, mul_one, degExExp₁,
    degExExp₂, degExExp₃]

private lemma support_subrotoDegreeExample :
    subrotoDegreeExample.support = {degExExp₁, degExExp₂, degExExp₃} := by
  ext d
  rw [MvPolynomial.mem_support_iff, subrotoDegreeExample_eq_monomials]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, Finset.mem_insert,
    Finset.mem_singleton]
  by_cases h1 : degExExp₁ = d
  · subst h1
    simp [degExExp_ne₁₂.symm, degExExp_ne₁₃.symm]
  · by_cases h2 : degExExp₂ = d
    · subst h2
      simp [degExExp_ne₁₂, degExExp_ne₂₃.symm]
    · by_cases h3 : degExExp₃ = d
      · subst h3
        simp [degExExp_ne₁₃, degExExp_ne₂₃]
      · have hd1 : d ≠ degExExp₁ := Ne.symm h1
        have hd2 : d ≠ degExExp₂ := Ne.symm h2
        have hd3 : d ≠ degExExp₃ := Ne.symm h3
        simp [h1, h2, h3, hd1, hd2, hd3]

/-- The polynomial `subrotoDegreeExample` has total degree $6$ and partial degrees
$\deg_1 = 2$, $\deg_2 = 4$, and $\deg_3 = 3$. -/
theorem subrotoDegreeExample_degrees :
    subrotoDegreeExample.totalDegree = 6 ∧
      subrotoDegreeExample.degreeOf 0 = 2 ∧
      subrotoDegreeExample.degreeOf 1 = 4 ∧
      subrotoDegreeExample.degreeOf 2 = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [totalDegree, support_subrotoDegreeExample]
    have hs1 : (degExExp₁.sum fun _ e ↦ e) = 2 := by simp [degExExp₁]
    have hs2 : (degExExp₂.sum fun _ e ↦ e) = 6 := by
      dsimp only [degExExp₂]
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
      simp
    have hs3 : (degExExp₃.sum fun _ e ↦ e) = 5 := by
      dsimp only [degExExp₃]
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
      simp
    simp [hs1, hs2, hs3]
  · rw [degreeOf_eq_sup, support_subrotoDegreeExample]
    simp [degExExp₁, degExExp₂, degExExp₃]
  · rw [degreeOf_eq_sup, support_subrotoDegreeExample]
    simp [degExExp₁, degExExp₂, degExExp₃]
  · rw [degreeOf_eq_sup, support_subrotoDegreeExample]
    simp [degExExp₁, degExExp₂, degExExp₃]

/-! ### Cyclotomic ideals and circulant rings -/

/-- The cyclotomic ideal $(X_0^{m_0} - 1, \dots, X_{n-1}^{m_{n-1}} - 1)$ in
`MvPolynomial (Fin n) k` associated with a parameter tuple `m : Fin n → ℕ`. -/
noncomputable def cyclotomicIdeal (k : Type*) [CommRing k] {n : ℕ} (m : Fin n → ℕ) :
    Ideal (MvPolynomial (Fin n) k) :=
  Ideal.span (Set.range fun i : Fin n ↦ (X i : MvPolynomial (Fin n) k) ^ m i - 1)

/-- Definitional unfolding of `Papers.arxiv_2406_11436.cyclotomicIdeal`. -/
theorem cyclotomicIdeal_def (k : Type*) [CommRing k] {n : ℕ} (m : Fin n → ℕ) :
    cyclotomicIdeal k m =
      Ideal.span (Set.range fun i : Fin n ↦ (X i : MvPolynomial (Fin n) k) ^ m i - 1) := by
  rfl

/-- Each generator $X_i^{m_i} - 1$ belongs to `cyclotomicIdeal k m`. -/
@[simp]
theorem X_pow_sub_one_mem_cyclotomicIdeal {k : Type*} [CommRing k] {n : ℕ}
    (m : Fin n → ℕ) (i : Fin n) :
    (X i : MvPolynomial (Fin n) k) ^ m i - 1 ∈ cyclotomicIdeal k m :=
  Ideal.subset_span (Set.mem_range_self i)

/-- Pushing `cyclotomicIdeal k m` forward along coefficient ring change `φ : k →+* l`
yields `cyclotomicIdeal l m`. -/
@[simp]
theorem map_cyclotomicIdeal {k l : Type*} [CommRing k] [CommRing l] (φ : k →+* l) {n : ℕ}
    (m : Fin n → ℕ) :
    Ideal.map (MvPolynomial.map φ) (cyclotomicIdeal k m) = cyclotomicIdeal l m := by
  rw [cyclotomicIdeal_def, cyclotomicIdeal_def, Ideal.map_span, ← Set.range_comp]
  congr 2
  funext i
  simp [Function.comp_apply]

/-- The circulant ring $\mathcal{C}_{\vec{m}/k} := k[X_0, \dots, X_{n-1}] / \mathfrak{a}_{\vec{m}}$
over a commutative ring `k` with parameter tuple `m : Fin n → ℕ`. -/
abbrev CirculantRing (k : Type*) [CommRing k] {n : ℕ} (m : Fin n → ℕ) : Type _ :=
  MvPolynomial (Fin n) k ⧸ cyclotomicIdeal k m

namespace CirculantRing

/-! ### Canonical quotient projection -/

/-- The canonical surjective $k$-algebra quotient map
$k[X_0, \dots, X_{n-1}] \to_{\mathrm{Alg}[k]} \mathcal{C}_{\vec{m}/k}$. -/
noncomputable def mk (k : Type*) [CommRing k] {n : ℕ} (m : Fin n → ℕ) :
    MvPolynomial (Fin n) k →ₐ[k] CirculantRing k m :=
  Ideal.Quotient.mkₐ k (cyclotomicIdeal k m)

/-- Definitional unfolding of `CirculantRing.mk`. -/
theorem mk_def (k : Type*) [CommRing k] {n : ℕ} (m : Fin n → ℕ) :
    mk k m = Ideal.Quotient.mkₐ k (cyclotomicIdeal k m) := by
  rfl

/-- Agreement of `CirculantRing.mk` with `Ideal.Quotient.mk`. -/
theorem mk_eq_quotientMk (k : Type*) [CommRing k] {n : ℕ} (m : Fin n → ℕ)
    (f : MvPolynomial (Fin n) k) :
    mk k m f = Ideal.Quotient.mk (cyclotomicIdeal k m) f := by
  rfl

/-- The quotient projection `CirculantRing.mk k m` is surjective. -/
theorem mk_surjective (k : Type*) [CommRing k] {n : ℕ} (m : Fin n → ℕ) :
    Function.Surjective (mk k m) :=
  Ideal.Quotient.mkₐ_surjective k (cyclotomicIdeal k m)

/-- Kernel characterization of `CirculantRing.mk`. -/
@[simp]
theorem mk_eq_zero_iff {k : Type*} [CommRing k] {n : ℕ} {m : Fin n → ℕ}
    {f : MvPolynomial (Fin n) k} :
    mk k m f = 0 ↔ f ∈ cyclotomicIdeal k m := by
  rw [mk_eq_quotientMk, Ideal.Quotient.eq_zero_iff_mem]

/-- In `CirculantRing k m`, the $m_i$-th power of the $i$-th coordinate generator equals $1$. -/
@[simp]
theorem mk_X_pow {k : Type*} [CommRing k] {n : ℕ} (m : Fin n → ℕ) (i : Fin n) :
    mk k m (MvPolynomial.X i ^ m i) = 1 := by
  refine sub_eq_zero.mp ?_
  rw [← map_one (mk k m), ← map_sub, mk_eq_zero_iff]
  exact X_pow_sub_one_mem_cyclotomicIdeal m i

/-- Quotient-ring form of $X_i^{m_i} = 1$ in `CirculantRing k m`. -/
@[simp]
theorem quotientMk_X_pow {k : Type*} [CommRing k] {n : ℕ} (m : Fin n → ℕ) (i : Fin n) :
    Ideal.Quotient.mk (cyclotomicIdeal k m)
      ((MvPolynomial.X i : MvPolynomial (Fin n) k) ^ m i) = 1 := by
  rw [← mk_eq_quotientMk, mk_X_pow]

/-! ### Isomorphism with the group algebra of $\prod_i \mathbb{Z}/m_i\mathbb{Z}$ -/

private noncomputable def toCirculantMonoidHom (k : Type*) [CommRing k] {n : ℕ}
    (m : Fin n → ℕ) (hm : ∀ i : Fin n, 0 < m i) :
    Multiplicative (∀ i : Fin n, ZMod (m i)) →* CirculantRing k m where
  toFun g := ∏ i : Fin n, mk k m (MvPolynomial.X i) ^ (g.toAdd i).val
  map_one' := by simp
  map_mul' x y := by
    have : ∀ i : Fin n, NeZero (m i) := fun i ↦ ⟨(hm i).ne'⟩
    rw [toAdd_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hxpow : mk k m (MvPolynomial.X i) ^ m i = 1 := by
      rw [← map_pow, mk_X_pow]
    rw [Pi.add_apply, ZMod.val_add, ← pow_add]
    conv_rhs => rw [← Nat.div_add_mod ((x.toAdd i).val + (y.toAdd i).val) (m i)]
    rw [pow_add, pow_mul, hxpow, one_pow, one_mul]

private noncomputable def groupToCirculantAlgHom (k : Type*) [CommRing k] {n : ℕ}
    (m : Fin n → ℕ) (hm : ∀ i : Fin n, 0 < m i) :
    AddMonoidAlgebra k (∀ i : Fin n, ZMod (m i)) →ₐ[k] CirculantRing k m :=
  AddMonoidAlgebra.lift k (CirculantRing k m) (∀ i : Fin n, ZMod (m i))
    (toCirculantMonoidHom k m hm)

private lemma groupToCirculantAlgHom_single (k : Type*) [CommRing k] {n : ℕ}
    (m : Fin n → ℕ) (hm : ∀ i : Fin n, 0 < m i) (g : ∀ i : Fin n, ZMod (m i)) (c : k) :
    groupToCirculantAlgHom k m hm (AddMonoidAlgebra.single g c) =
      mk k m (MvPolynomial.C c * ∏ i : Fin n, MvPolynomial.X i ^ (g i).val) := by
  dsimp only [groupToCirculantAlgHom]
  rw [AddMonoidAlgebra.lift_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp)]
  simp only [toCirculantMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Algebra.smul_def,
    map_mul, MvPolynomial.algHom_C, map_prod, map_pow]

private noncomputable def polyToGroupAlgHom (k : Type*) [CommRing k] {n : ℕ} (m : Fin n → ℕ) :
    MvPolynomial (Fin n) k →ₐ[k] AddMonoidAlgebra k (∀ i : Fin n, ZMod (m i)) :=
  MvPolynomial.aeval fun i : Fin n ↦
    AddMonoidAlgebra.single (Pi.single (M := fun j : Fin n ↦ ZMod (m j)) i 1) (1 : k)

private lemma cyclotomicIdeal_le_ker_polyToGroupAlgHom (k : Type*) [CommRing k] {n : ℕ}
    (m : Fin n → ℕ) :
    cyclotomicIdeal k m ≤ RingHom.ker (polyToGroupAlgHom k m).toRingHom := by
  rw [cyclotomicIdeal_def, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
    map_pow, map_one, polyToGroupAlgHom, MvPolynomial.aeval_X, AddMonoidAlgebra.single_pow, one_pow]
  have hzero : m i • Pi.single (M := fun j : Fin n ↦ ZMod (m j)) i 1 = 0 := by
    ext j
    by_cases hij : j = i
    · subst hij
      simp
    · simp [hij]
  rw [hzero, ← AddMonoidAlgebra.one_def, sub_self]

private noncomputable def circulantToGroupAlgHom (k : Type*) [CommRing k] {n : ℕ}
    (m : Fin n → ℕ) :
    CirculantRing k m →ₐ[k] AddMonoidAlgebra k (∀ i : Fin n, ZMod (m i)) :=
  Ideal.Quotient.liftₐ (cyclotomicIdeal k m) (polyToGroupAlgHom k m)
    (fun _ hf ↦ RingHom.mem_ker.mp (cyclotomicIdeal_le_ker_polyToGroupAlgHom k m hf))

private lemma circulantToGroupAlgHom_mk (k : Type*) [CommRing k] {n : ℕ} (m : Fin n → ℕ)
    (f : MvPolynomial (Fin n) k) :
    circulantToGroupAlgHom k m (Ideal.Quotient.mk (cyclotomicIdeal k m) f) =
      polyToGroupAlgHom k m f :=
  rfl

private lemma circulantToGroup_comp_groupToCirculant (k : Type*) [CommRing k] {n : ℕ}
    (m : Fin n → ℕ) (hm : ∀ i : Fin n, 0 < m i) :
    (circulantToGroupAlgHom k m).comp (groupToCirculantAlgHom k m hm) = AlgHom.id k _ := by
  have : ∀ i : Fin n, NeZero (m i) := fun i ↦ ⟨(hm i).ne'⟩
  refine AddMonoidAlgebra.algHom_ext ?_ (AlgHom.ext fun c ↦ by
    simp only [AlgHom.comp_apply, AddMonoidAlgebra.singleZeroAlgHom_apply, AlgHom.id_apply]
    rw [groupToCirculantAlgHom_single, mk_eq_quotientMk, circulantToGroupAlgHom_mk]
    simp only [Pi.zero_apply, ZMod.val_zero, pow_zero, Finset.prod_const_one, mul_one,
      polyToGroupAlgHom, MvPolynomial.algHom_C, Algebra.algebraMap_eq_smul_one]
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one])
  intro g
  simp only [AlgHom.comp_apply, AlgHom.id_apply]
  rw [groupToCirculantAlgHom_single, map_one, one_mul, mk_eq_quotientMk,
    circulantToGroupAlgHom_mk, map_prod]
  simp only [map_pow, polyToGroupAlgHom, MvPolynomial.aeval_X]
  have hprod :
      (∏ i : Fin n,
          AddMonoidAlgebra.single
            (Pi.single (M := fun j : Fin n ↦ ZMod (m j)) i 1) (1 : k) ^ (g i).val) =
        AddMonoidAlgebra.of k (∀ i : Fin n, ZMod (m i))
          (∏ i : Fin n,
            Multiplicative.ofAdd (Pi.single (M := fun j : Fin n ↦ ZMod (m j)) i 1) ^
              (g i).val) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ ↦
      (map_pow (AddMonoidAlgebra.of k (∀ j : Fin n, ZMod (m j)))
        (Multiplicative.ofAdd (Pi.single (M := fun j : Fin n ↦ ZMod (m j)) i 1))
        (g i).val).symm
  rw [hprod, AddMonoidAlgebra.of_apply, toAdd_prod]
  simp only [toAdd_pow, toAdd_ofAdd]
  congr 1
  ext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij.symm]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

private lemma groupToCirculant_comp_circulantToGroup (k : Type*) [CommRing k] {n : ℕ}
    (m : Fin n → ℕ) (hm : ∀ i : Fin n, 0 < m i) :
    (groupToCirculantAlgHom k m hm).comp (circulantToGroupAlgHom k m) = AlgHom.id k _ := by
  have : ∀ i : Fin n, NeZero (m i) := fun i ↦ ⟨(hm i).ne'⟩
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro j
  simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
  rw [circulantToGroupAlgHom_mk, polyToGroupAlgHom, MvPolynomial.aeval_X,
    groupToCirculantAlgHom_single, map_one, one_mul, ← mk_eq_quotientMk, map_prod,
    Finset.prod_eq_single j]
  · rw [Pi.single_eq_same, map_pow]
    have hxpow : mk k m (MvPolynomial.X j) ^ m j = 1 := by
      rw [← map_pow, mk_X_pow]
    have hval : (1 : ZMod (m j)).val = 1 % m j := by
      simpa using ZMod.val_natCast (n := m j) 1
    rw [hval]
    conv_rhs => rw [← pow_one (mk k m (MvPolynomial.X j)), ← Nat.div_add_mod 1 (m j)]
    rw [pow_add, pow_mul, hxpow, one_pow, one_mul]
  · intro i _ hij
    simp [hij]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- The canonical $k$-algebra isomorphism
$k[\mathbb{Z}/m_0\mathbb{Z} \times \cdots \times \mathbb{Z}/m_{n-1}\mathbb{Z}]
\simeq_{\mathrm{Alg}[k]} \mathcal{C}_{\vec{m}/k}$ sending $\sum_g f_g \cdot g$ to the residue class
of $\sum_g f_g \prod_{i=0}^{n-1} X_i^{g_i}$ when all parameters $m_i$ are positive. -/
noncomputable def groupAlgebraEquiv (k : Type*) [CommRing k] {n : ℕ} (m : Fin n → ℕ)
    (hm : ∀ i : Fin n, 0 < m i) :
    AddMonoidAlgebra k (∀ i : Fin n, ZMod (m i)) ≃ₐ[k] CirculantRing k m :=
  AlgEquiv.ofAlgHom (groupToCirculantAlgHom k m hm) (circulantToGroupAlgHom k m)
    (groupToCirculant_comp_circulantToGroup k m hm)
    (circulantToGroup_comp_groupToCirculant k m hm)

/-- Action of `CirculantRing.groupAlgebraEquiv` on a basis scalar multiple `single g c`. -/
@[simp]
theorem groupAlgebraEquiv_single (k : Type*) [CommRing k] {n : ℕ} (m : Fin n → ℕ)
    (hm : ∀ i : Fin n, 0 < m i) (g : ∀ i : Fin n, ZMod (m i)) (c : k) :
    groupAlgebraEquiv k m hm (AddMonoidAlgebra.single g c) =
      mk k m (MvPolynomial.C c * ∏ i : Fin n, MvPolynomial.X i ^ (g i).val) :=
  groupToCirculantAlgHom_single k m hm g c

/-- Action of `(CirculantRing.groupAlgebraEquiv k m hm).symm` on the coordinate generator
`mk k m (X i)`. -/
@[simp]
theorem groupAlgebraEquiv_symm_mk_X (k : Type*) [CommRing k] {n : ℕ} (m : Fin n → ℕ)
    (hm : ∀ i : Fin n, 0 < m i) (i : Fin n) :
    (groupAlgebraEquiv k m hm).symm (mk k m (MvPolynomial.X i)) =
      AddMonoidAlgebra.single (Pi.single (M := fun j : Fin n ↦ ZMod (m j)) i 1) 1 := by
  rw [mk_eq_quotientMk]
  change circulantToGroupAlgHom k m (Ideal.Quotient.mk _ (MvPolynomial.X i)) = _
  rw [circulantToGroupAlgHom_mk, polyToGroupAlgHom, MvPolynomial.aeval_X]

/-- Explicit polynomial-sum formula for `CirculantRing.groupAlgebraEquiv` over the support of
`f`. -/
theorem groupAlgebraEquiv_apply (k : Type*) [CommRing k] {n : ℕ} (m : Fin n → ℕ)
    (hm : ∀ i : Fin n, 0 < m i) (f : AddMonoidAlgebra k (∀ i : Fin n, ZMod (m i))) :
    groupAlgebraEquiv k m hm f =
      Ideal.Quotient.mk (cyclotomicIdeal k m)
        (∑ g ∈ f.coeff.support,
          MvPolynomial.C (f.coeff g) * ∏ i : Fin n, MvPolynomial.X i ^ (g i).val) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f, Finsupp.sum]
  rw [map_sum, ← mk_eq_quotientMk, map_sum]
  exact Finset.sum_congr rfl fun g _ ↦ groupAlgebraEquiv_single k m hm g (f.coeff g)

/-- Full finite-group sum formula for `CirculantRing.groupAlgebraEquiv` over `Finset.univ`. -/
theorem groupAlgebraEquiv_apply_eq_sum_univ (k : Type*) [CommRing k] {n : ℕ} (m : Fin n → ℕ)
    [∀ i : Fin n, NeZero (m i)] (f : AddMonoidAlgebra k (∀ i : Fin n, ZMod (m i))) :
    groupAlgebraEquiv k m (fun i ↦ NeZero.pos (m i)) f =
      Ideal.Quotient.mk (cyclotomicIdeal k m)
        (∑ g : ∀ i : Fin n, ZMod (m i),
          MvPolynomial.C (f.coeff g) * ∏ i : Fin n, MvPolynomial.X i ^ (g i).val) := by
  rw [groupAlgebraEquiv_apply]
  congr 1
  refine Finset.sum_subset (Finset.subset_univ _) fun g _ hg ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hg, map_zero, zero_mul]

/-- Multiplicative group-algebra form of `CirculantRing.groupAlgebraEquiv`:
`MonoidAlgebra k (Multiplicative (∀ i : Fin n, ZMod (m i))) ≃ₐ[k] CirculantRing k m`. -/
noncomputable def mulGroupAlgebraEquiv (k : Type*) [CommRing k] {n : ℕ} (m : Fin n → ℕ)
    (hm : ∀ i : Fin n, 0 < m i) :
    MonoidAlgebra k (Multiplicative (∀ i : Fin n, ZMod (m i))) ≃ₐ[k] CirculantRing k m :=
  (AddMonoidAlgebra.toMultiplicativeAlgEquiv k k (∀ i : Fin n, ZMod (m i))).symm.trans
    (groupAlgebraEquiv k m hm)

/-- Definitional unfolding of `CirculantRing.mulGroupAlgebraEquiv`. -/
theorem mulGroupAlgebraEquiv_def (k : Type*) [CommRing k] {n : ℕ} (m : Fin n → ℕ)
    (hm : ∀ i : Fin n, 0 < m i) :
    mulGroupAlgebraEquiv k m hm =
      (AddMonoidAlgebra.toMultiplicativeAlgEquiv k k (∀ i : Fin n, ZMod (m i))).symm.trans
        (groupAlgebraEquiv k m hm) := by
  rfl

/-- Action of `CirculantRing.mulGroupAlgebraEquiv` on `MonoidAlgebra.single (.ofAdd g) c`. -/
@[simp]
theorem mulGroupAlgebraEquiv_single (k : Type*) [CommRing k] {n : ℕ} (m : Fin n → ℕ)
    (hm : ∀ i : Fin n, 0 < m i) (g : ∀ i : Fin n, ZMod (m i)) (c : k) :
    mulGroupAlgebraEquiv k m hm (MonoidAlgebra.single (Multiplicative.ofAdd g) c) =
      mk k m (MvPolynomial.C c * ∏ i : Fin n, MvPolynomial.X i ^ (g i).val) := by
  rw [mulGroupAlgebraEquiv_def, AlgEquiv.trans_apply]
  have hsymm :
      (AddMonoidAlgebra.toMultiplicativeAlgEquiv k k (∀ i : Fin n, ZMod (m i))).symm
        (MonoidAlgebra.single (Multiplicative.ofAdd g) c) = AddMonoidAlgebra.single g c := by
    apply (AddMonoidAlgebra.toMultiplicativeAlgEquiv k k (∀ i : Fin n, ZMod (m i))).injective
    simp
  rw [hsymm, groupAlgebraEquiv_single]

/-- Action of `(CirculantRing.mulGroupAlgebraEquiv k m hm).symm` on `mk k m (X i)`. -/
@[simp]
theorem mulGroupAlgebraEquiv_symm_mk_X (k : Type*) [CommRing k] {n : ℕ} (m : Fin n → ℕ)
    (hm : ∀ i : Fin n, 0 < m i) (i : Fin n) :
    (mulGroupAlgebraEquiv k m hm).symm (mk k m (MvPolynomial.X i)) =
      MonoidAlgebra.single
        (Multiplicative.ofAdd (Pi.single (M := fun j : Fin n ↦ ZMod (m j)) i 1)) 1 := by
  simp [mulGroupAlgebraEquiv_def]

end CirculantRing

end Papers.arxiv_2406_11436
