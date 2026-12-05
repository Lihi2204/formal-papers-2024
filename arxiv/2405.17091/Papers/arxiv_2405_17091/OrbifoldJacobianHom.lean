module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Rarovskii, "Non-invertible
   quasihomogeneous singularities and their Landau-Ginzburg orbifolds", arXiv:2405.17091,
   https://arxiv.org/abs/2405.17091v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17091.OrbifoldEquivalence
public import Papers.arxiv_2405_17091.OrbifoldJacobian

/-!
# Forward Homomorphism $\mathrm{Jac}(\bar{f}) \to_k \mathrm{Jac}(f, G)$

This module constructs the exponent halving map `halveEvenVar`, variable squaring `doubleVar`,
and the forward $k$-algebra homomorphism `orbifoldJacobianHom` for Proposition `\label{HHJ}`
(`main.tex`, lines 1050--1096) of Anton Rarovskii, *Non-invertible quasihomogeneous singularities
and their Landau-Ginzburg orbifolds* (`arXiv:2405.17091v2`, updated 2025-07-18), under standard
Lean axioms.

## Main declarations

- `halveEvenVar`, `doubleVar`, `halveEvenVar_doubleVar`, `halveEvenVar_eq_halveCoord_of_even`:
  exponent halving on even-degree terms in $X_{i_0}$ and its algebra right inverse $X_{i_0} \mapsto
  X_{i_0}^2$.
- `z2_symm_and_disj_of_add_sq`: symmetry and disjointness for $f_0 + X_{i_1}^2$.
- `orbifoldJacobianHom`, `orbifoldJacobianHom_mkMilnor`: the forward $k$-algebra homomorphism
  $\psi : \mathrm{Jac}(\bar{f}) \to_k \mathrm{Jac}(f, G)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_17091

open MvPolynomial

/-! ### Exponent halving and variable squaring maps -/

section HalveAndDouble

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Halving even exponents in variable $X_{i_0}$ (sending odd-exponent terms in $X_{i_0}$ to
$0$). -/
noncomputable def halveEvenVar (i₀ : Fin n) :
    MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin n) R where
  toFun f := ∑ d ∈ f.support,
    if d i₀ % 2 = 0 then monomial (d - Finsupp.single i₀ (d i₀ / 2)) (f.coeff d) else 0
  map_add' f g := by
    classical
    let term (p : MvPolynomial (Fin n) R) (d : Fin n →₀ ℕ) :=
      if d i₀ % 2 = 0 then monomial (d - Finsupp.single i₀ (d i₀ / 2)) (p.coeff d) else 0
    have hsub (p : MvPolynomial (Fin n) R) (S : Finset (Fin n →₀ ℕ)) (hS : p.support ⊆ S) :
        ∑ d ∈ S, term p d = ∑ d ∈ p.support, term p d :=
      (Finset.sum_subset hS fun d _ hd ↦ by simp [term, notMem_support_iff.mp hd]).symm
    rw [← hsub (f + g) (f.support ∪ g.support) support_add,
      ← hsub f _ Finset.subset_union_left, ← hsub g _ Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [term, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
    split_ifs <;> simp [map_add]
  map_smul' r f := by
    classical
    let term (p : MvPolynomial (Fin n) R) (d : Fin n →₀ ℕ) :=
      if d i₀ % 2 = 0 then monomial (d - Finsupp.single i₀ (d i₀ / 2)) (p.coeff d) else 0
    have hsub (p : MvPolynomial (Fin n) R) (S : Finset (Fin n →₀ ℕ)) (hS : p.support ⊆ S) :
        ∑ d ∈ S, term p d = ∑ d ∈ p.support, term p d :=
      (Finset.sum_subset hS fun d _ hd ↦ by simp [term, notMem_support_iff.mp hd]).symm
    have hss : (r • f).support ⊆ f.support := fun d hd ↦
      support_smul (R := R) (σ := Fin n) (a := r) hd
    rw [RingHom.id_apply, ← hsub (r • f) f.support hss, Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [term, coeff_smul]; split_ifs <;> simp [smul_monomial]

/-- Monomial evaluation of `halveEvenVar`. -/
@[simp]
theorem halveEvenVar_monomial (i₀ : Fin n) (d : Fin n →₀ ℕ) (c : R) :
    halveEvenVar i₀ (monomial d c) =
      if d i₀ % 2 = 0 then monomial (d - Finsupp.single i₀ (d i₀ / 2)) c else 0 := by
  classical
  change ∑ e ∈ (monomial d c).support, _ = _
  by_cases hc : c = 0
  · subst hc; simp
  · rw [support_monomial, ite_eq_right_iff.mpr (fun h ↦ absurd h hc), Finset.sum_singleton,
      coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Agreement of `halveEvenVar` with `halveCoord` on polynomials with even $X_{i_0}$-exponents. -/
theorem halveEvenVar_eq_halveCoord_of_even {i₀ : Fin n} {p : MvPolynomial (Fin n) R}
    (hp : ∀ d ∈ p.support, Even (d i₀)) :
    halveEvenVar i₀ p = halveCoord i₀ p := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  rw [halveCoord_def]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  obtain ⟨m, hm⟩ := hp d hd
  have hmod : d i₀ % 2 = 0 := by omega
  rw [halveEvenVar_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd hmod h)]
  refine congrArg (fun x ↦ monomial x (p.coeff d)) (Finsupp.ext fun j ↦ ?_)
  by_cases hj : j = i₀
  · subst hj; simp [Finsupp.update_apply]; omega
  · simp [Finsupp.update_apply, hj]

/-- Squaring variable $X_{i_0}$: $X_{i_0} \mapsto X_{i_0}^2$, $X_j \mapsto X_j$ ($j \ne i_0$). -/
noncomputable def doubleVar (i₀ : Fin n) :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R := by
  classical exact aeval fun j ↦ if j = i₀ then X i₀ ^ 2 else X j

/-- Generator evaluation of `doubleVar`. -/
@[simp]
theorem doubleVar_X (i₀ j : Fin n) :
    doubleVar (R := R) i₀ (X j) = if j = i₀ then X i₀ ^ 2 else X j := by
  classical simp [doubleVar]

/-- Monomial evaluation of `doubleVar`. -/
@[simp]
theorem doubleVar_monomial (i₀ : Fin n) (e : Fin n →₀ ℕ) (c : R) :
    doubleVar i₀ (monomial e c) = monomial (e + Finsupp.single i₀ (e i₀)) c := by
  classical
  rw [doubleVar, aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    prod_univ_split_lt_gt i₀ (fun j ↦ (if j = i₀ then X i₀ ^ 2 else X j) ^ e j)]
  have hlt :
      ∏ j ∈ Finset.Iio i₀,
          (if j = i₀ then X i₀ ^ 2 else X j : MvPolynomial (Fin n) R) ^ e j =
        ∏ j ∈ Finset.Iio i₀, X j ^ e j :=
    Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_Iio.mp hj).ne]
  have hgt :
      ∏ j ∈ Finset.Ioi i₀,
          (if j = i₀ then X i₀ ^ 2 else X j : MvPolynomial (Fin n) R) ^ e j =
        ∏ j ∈ Finset.Ioi i₀, X j ^ e j :=
    Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_Ioi.mp hj).ne']
  rw [hlt, hgt, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ← pow_mul,
    monomial_split_lt_gt (e + Finsupp.single i₀ (e i₀)) i₀ c]
  have hlt2 :
      ∏ k ∈ Finset.Iio i₀,
          (X k : MvPolynomial (Fin n) R) ^ ((e + Finsupp.single i₀ (e i₀) : Fin n →₀ ℕ) k) =
        ∏ k ∈ Finset.Iio i₀, X k ^ e k :=
    Finset.prod_congr rfl fun k hk ↦ by simp [(Finset.mem_Iio.mp hk).ne]
  have hgt2 :
      ∏ k ∈ Finset.Ioi i₀,
          (X k : MvPolynomial (Fin n) R) ^ ((e + Finsupp.single i₀ (e i₀) : Fin n →₀ ℕ) k) =
        ∏ k ∈ Finset.Ioi i₀, X k ^ e k :=
    Finset.prod_congr rfl fun k hk ↦ by simp [(Finset.mem_Ioi.mp hk).ne']
  rw [hlt2, hgt2, Finsupp.add_apply, Finsupp.single_eq_same, two_mul]
  ring

/-- `halveEvenVar i₀` is a left inverse to `doubleVar i₀`. -/
@[simp]
theorem halveEvenVar_doubleVar (i₀ : Fin n) (q : MvPolynomial (Fin n) R) :
    halveEvenVar i₀ (doubleVar i₀ q) = q := by
  induction q using MvPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial e c =>
    rw [doubleVar_monomial, halveEvenVar_monomial]
    have hdiv : (e i₀ + e i₀) / 2 = e i₀ := by omega
    have hmod : (e i₀ + e i₀) % 2 = 0 := by omega
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, hmod, ↓reduceIte, hdiv]
    refine congrArg (fun x ↦ monomial x c) (Finsupp.ext fun j ↦ ?_)
    by_cases hj : j = i₀
    · subst hj; simp
    · simp

/-- `doubleVar i₀` is a right inverse to `halveEvenVar i₀` on polynomials with even
$X_{i_0}$-exponents. -/
theorem doubleVar_halveEvenVar_of_even {i₀ : Fin n} {p : MvPolynomial (Fin n) R}
    (hp : ∀ d ∈ p.support, Even (d i₀)) :
    doubleVar i₀ (halveEvenVar i₀ p) = p := by
  classical
  conv_lhs => rw [p.as_sum, map_sum, map_sum]
  conv_rhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  obtain ⟨m, hm⟩ := hp d hd
  rw [halveEvenVar_monomial]
  have hmod : d i₀ % 2 = 0 := by omega
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmod h), doubleVar_monomial]
  have hsub : d - Finsupp.single i₀ (d i₀ / 2) +
      Finsupp.single i₀ ((d - Finsupp.single i₀ (d i₀ / 2)) i₀) = d := by
    refine Finsupp.ext fun j ↦ ?_
    by_cases hj : j = i₀
    · subst hj; simp [hm]; omega
    · simp [hj]
  rw [hsub]

/-- Multiplicativity of `halveEvenVar i₀` on polynomials with even $X_{i_0}$-exponents. -/
theorem halveEvenVar_mul_of_even {i₀ : Fin n} {p q : MvPolynomial (Fin n) R}
    (hp : ∀ d ∈ p.support, Even (d i₀)) (hq : ∀ d ∈ q.support, Even (d i₀)) :
    halveEvenVar i₀ (p * q) = halveEvenVar i₀ p * halveEvenVar i₀ q := by
  conv_lhs => rw [← doubleVar_halveEvenVar_of_even hp, ← doubleVar_halveEvenVar_of_even hq,
    ← map_mul, halveEvenVar_doubleVar]

/-- Partial differentiation commutes with `halveEvenVar i₀` for variables `j ≠ i₀` on even
polynomials. -/
theorem pderiv_halveEvenVar_of_ne {i₀ j : Fin n} (hji : j ≠ i₀) {p : MvPolynomial (Fin n) R}
    (hp : ∀ d ∈ p.support, Even (d i₀)) :
    pderiv j (halveEvenVar i₀ p) = halveEvenVar i₀ (pderiv j p) := by
  classical
  conv_lhs => rw [p.as_sum, map_sum, map_sum]
  conv_rhs => rw [p.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  obtain ⟨m, hm⟩ := hp d hd
  have hmod : d i₀ % 2 = 0 := by omega
  have hsub_eval : (d - Finsupp.single j 1 : Fin n →₀ ℕ) i₀ = d i₀ := by
    rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji.symm, Nat.sub_zero]
  have hmod' : (d - Finsupp.single j 1 : Fin n →₀ ℕ) i₀ % 2 = 0 := by rw [hsub_eval]; exact hmod
  rw [halveEvenVar_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd hmod h), pderiv_monomial,
    pderiv_monomial, halveEvenVar_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd hmod' h)]
  have hexp : (d - Finsupp.single i₀ (d i₀ / 2)) - Finsupp.single j 1 =
      (d - Finsupp.single j 1) -
        Finsupp.single i₀ ((d - Finsupp.single j 1 : Fin n →₀ ℕ) i₀ / 2) := by
    refine Finsupp.ext fun l ↦ ?_
    simp only [Finsupp.tsub_apply]
    by_cases hlj : l = j
    · subst hlj
      simp [Finsupp.single_eq_of_ne hji, Finsupp.single_eq_of_ne hji.symm]
    · by_cases hli : l = i₀
      · subst hli
        simp [hji.symm]
      · simp [hlj, hli]
  rw [hexp, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji.symm, Nat.sub_zero,
    Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji, Nat.sub_zero]

/-- Partial differentiation along $X_{i_0}$ after halving agrees with halving the diagonal
second-derivative coefficient. -/
theorem pderiv_halveEvenVar_self (g : Fin n → R) {i₀ : Fin n} (hgi : g i₀ = -1)
    {p : MvPolynomial (Fin n) R} (hp : ∀ d ∈ p.support, Even (d i₀)) :
    pderiv i₀ (halveEvenVar i₀ p) = halveEvenVar i₀ (shklyarovHessianCoeff g p i₀ i₀) := by
  classical
  conv_lhs => rw [p.as_sum, map_sum, map_sum]
  conv_rhs => rw [p.as_sum, shklyarovHessianCoeff_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  obtain ⟨m, hm⟩ := hp d hd
  have hmod : d i₀ % 2 = 0 := by omega
  rw [halveEvenVar_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd hmod h), pderiv_monomial,
    shklyarovHessianCoeff_monomial_even g i₀ hgi d m (by omega), halveEvenVar_monomial]
  rcases m with _ | m
  · simp [hm]
  · have hsub2 : (d - Finsupp.single i₀ 2 : Fin n →₀ ℕ) i₀ = d i₀ - 2 := by simp
    have hmod2 : (d - Finsupp.single i₀ 2 : Fin n →₀ ℕ) i₀ % 2 = 0 := by rw [hsub2]; omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmod2 h)]
    have hexp : d - Finsupp.single i₀ (d i₀ / 2) - Finsupp.single i₀ 1 =
        d - Finsupp.single i₀ 2 -
          Finsupp.single i₀ ((d - Finsupp.single i₀ 2 : Fin n →₀ ℕ) i₀ / 2) := by
      refine Finsupp.ext fun j ↦ ?_
      by_cases hj : j = i₀
      · subst hj; simp; omega
      · simp [hj]
    have hcoeff : (d - Finsupp.single i₀ (d i₀ / 2) : Fin n →₀ ℕ) i₀ = m + 1 := by simp; omega
    rw [hexp, hcoeff]

end HalveAndDouble

/-! ### Symmetry/disjointness helpers and forward homomorphism $\psi$ -/

section ForwardHom

variable {k : Type*} [Field k] [CharZero k] {n : ℕ}

/-- `-1 ≠ 1` in any characteristic-zero field. -/
theorem neg_one_ne_one_charZero : (-1 : k) ≠ 1 := fun h ↦
  two_ne_zero (α := k) (by linear_combination -h)

/-- If $\partial_{i_1} p = 0$ over a characteristic-zero field, then $X_{i_1}$ does not appear
in the support of $p$. -/
theorem support_noVar_of_pderiv_eq_zero {i₁ : Fin n} {p : MvPolynomial (Fin n) k}
    (hp : pderiv i₁ p = 0) : ∀ d ∈ p.support, d i₁ = 0 := by
  intro d hd
  by_contra hd1
  have hcoeff : (pderiv i₁ p).coeff (d - Finsupp.single i₁ 1) ≠ 0 := by
    rw [coeff_pderiv]
    have hadd : d - Finsupp.single i₁ 1 + Finsupp.single i₁ 1 = d := by
      refine Finsupp.ext fun j ↦ ?_
      by_cases hj : j = i₁
      · subst hj; simp; omega
      · simp [hj]
    have hsub1 : (d - Finsupp.single i₁ 1 : Fin n →₀ ℕ) i₁ = d i₁ - 1 := by simp
    have hval : ((d - Finsupp.single i₁ 1 : Fin n →₀ ℕ) i₁ + 1 : k) = (d i₁ : k) := by
      rw [hsub1]
      have h1 : 1 ≤ d i₁ := Nat.pos_of_ne_zero hd1
      norm_cast; omega
    rw [hadd, hval]
    exact mul_ne_zero (mem_support_iff.mp hd) (Nat.cast_ne_zero.mpr hd1)
  exact hcoeff (by simp [hp])

/-- A polynomial invariant under negating $X_{i_0}$ has only even $X_{i_0}$-exponents. -/
theorem support_even_of_rescale_single {i₀ : Fin n} {p : MvPolynomial (Fin n) k}
    (hp : rescale (Function.update (1 : Fin n → k) i₀ (-1)) p = p) :
    ∀ d ∈ p.support, Even (d i₀) := by
  intro d hd
  have hcoeff : (rescale (Function.update (1 : Fin n → k) i₀ (-1)) p).coeff d = p.coeff d := by
    rw [hp]
  rw [coeff_rescale] at hcoeff
  have hprod1 : (d.prod fun j m ↦ Function.update (1 : Fin n → k) i₀ (-1) j ^ m) = 1 :=
    mul_right_cancel₀ (mem_support_iff.mp hd) (hcoeff.trans (one_mul _).symm)
  have hprod_eq : (d.prod fun j m ↦ Function.update (1 : Fin n → k) i₀ (-1) j ^ m) =
      (-1 : k) ^ (d i₀) := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hrest : ∏ x ∈ Finset.univ.erase i₀,
        Function.update (1 : Fin n → k) i₀ (-1) x ^ d x = 1 :=
      Finset.prod_eq_one fun x hx ↦ by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
        simp [Function.update_of_ne hx]
    rw [hrest, mul_one, Function.update_self]
  rcases Nat.even_or_odd (d i₀) with he | ho
  · exact he
  · exfalso
    rw [hprod_eq, ho.neg_one_pow] at hprod1
    exact neg_one_ne_one_charZero hprod1

/-- A polynomial of the form $f = f_0 + X_{i_1}^2$ with $\partial_{i_1} f_0 = 0$ and $f_0$ even in
$X_{i_0}$ is invariant under `z2Weights i₀ i₁` and has no monomial involving both $X_{i_0}$ and
$X_{i_1}$. -/
theorem z2_symm_and_disj_of_add_sq {i₀ i₁ : Fin n} (hi : i₀ < i₁)
    {f₀ : MvPolynomial (Fin n) k} (hf₀_no : pderiv i₁ f₀ = 0)
    (hf₀_even : rescale (Function.update 1 i₀ (-1)) f₀ = f₀) :
    rescale (z2Weights (k := k) i₀ i₁) (f₀ + X i₁ ^ 2) = f₀ + X i₁ ^ 2 ∧
      ∀ d ∈ (f₀ + X i₁ ^ 2).support, d i₀ = 0 ∨ d i₁ = 0 := by
  classical
  have hno := support_noVar_of_pderiv_eq_zero hf₀_no
  have hev := support_even_of_rescale_single hf₀_even
  refine ⟨?_, fun d hd ↦ ?_⟩
  · rw [map_add, map_pow, rescale_X, show z2Weights (k := k) i₀ i₁ i₁ = -1 by
      simp, map_neg, map_one, neg_one_mul, neg_sq]
    congr 1
    conv_lhs => rw [f₀.as_sum, map_sum]
    conv_rhs => rw [f₀.as_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [rescale_monomial]
    have hprod1 : (d.prod fun j m ↦ z2Weights (k := k) i₀ i₁ j ^ m) = 1 := by
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      by_cases hj0 : j = i₀
      · subst hj0; simp [(hev d hd).neg_one_pow]
      · by_cases hj1 : j = i₁
        · subst hj1; simp [hno d hd]
        · simp [hj0, hj1]
    rw [hprod1, one_mul]
  · rcases Finset.mem_union.mp (support_add hd) with hd0 | hd1
    · exact Or.inr (hno d hd0)
    · have hX2 : (X i₁ ^ 2 : MvPolynomial (Fin n) k) = monomial (Finsupp.single i₁ 2) 1 := by
        rw [X_pow_eq_monomial]
      rw [hX2, support_monomial, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero),
        Finset.mem_singleton] at hd1
      exact Or.inl (by rw [hd1, Finsupp.single_eq_of_ne hi.ne])

omit [CharZero k] in
/-- Halving along $X_{i_0}$ preserves the absence of variable $X_{i_1}$ (`i₁ ≠ i₀`). -/
theorem hasNoVar_halveEvenVar {i₀ i₁ : Fin n} (hne : i₁ ≠ i₀) {p : MvPolynomial (Fin n) k}
    (hp : ∀ d ∈ p.support, d i₁ = 0) :
    ∀ d ∈ (halveEvenVar i₀ p).support, d i₁ = 0 := by
  classical
  intro d hd
  have hin : d ∈ (∑ e ∈ p.support, if e i₀ % 2 = 0 then
      monomial (e - Finsupp.single i₀ (e i₀ / 2)) (p.coeff e) else 0).support := hd
  obtain ⟨e, he, hde⟩ := Finset.mem_biUnion.mp (support_sum hin)
  split_ifs at hde with hmod
  · have hde' : d = e - Finsupp.single i₀ (e i₀ / 2) :=
      Finset.mem_singleton.mp (support_monomial_subset hde)
    rw [hde', Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne, Nat.sub_zero]
    exact hp e he
  · simp at hde

omit [CharZero k] in
/-- Partial differentiation preserves the absence of variable $X_{i_1}$. -/
theorem hasNoVar_pderiv {i₁ j : Fin n} {p : MvPolynomial (Fin n) k}
    (hp : ∀ d ∈ p.support, d i₁ = 0) : ∀ d ∈ (pderiv j p).support, d i₁ = 0 := by
  classical
  intro d hd
  have hd' : d + Finsupp.single j 1 ∈ p.support := by
    rw [mem_support_iff, coeff_pderiv] at hd
    exact mem_support_iff.mpr (left_ne_zero_of_mul hd)
  have h0 := hp _ hd'
  rw [Finsupp.add_apply] at h0
  omega

omit [CharZero k] in
/-- Partial differentiation along `j ≠ i₀` preserves evenness in $X_{i_0}$. -/
theorem support_even_pderiv_of_ne {i₀ j : Fin n} (hji : j ≠ i₀) {p : MvPolynomial (Fin n) k}
    (hp : ∀ d ∈ p.support, Even (d i₀)) : ∀ d ∈ (pderiv j p).support, Even (d i₀) := by
  intro d hd
  have hd' : d + Finsupp.single j 1 ∈ p.support := by
    rw [mem_support_iff, coeff_pderiv] at hd
    exact mem_support_iff.mpr (left_ne_zero_of_mul hd)
  have hev := hp _ hd'
  rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne hji.symm, add_zero] at hev

/-- Auxiliary $k$-algebra homomorphism $k[X_1, \dots, X_n] \to_k \mathrm{Jac}(f, G)$ sending
$X_{i_1} \mapsto \xi_g$, $X_{i_0} \mapsto [X_{i_0}^2]\xi_{\mathrm{id}}$, and $X_j \mapsto
[X_j]\xi_{\mathrm{id}}$. -/
noncomputable def orbifoldJacobianHomAux {i₀ i₁ : Fin n} (hi : i₀ < i₁)
    {f₀ : MvPolynomial (Fin n) k} (hf₀_no : pderiv i₁ f₀ = 0)
    (hf₀_even : rescale (Function.update 1 i₀ (-1)) f₀ = f₀) :
    let hpair := z2_symm_and_disj_of_add_sq hi hf₀_no hf₀_even
    MvPolynomial (Fin n) k →ₐ[k]
      OrbifoldJacobianInv hi (f₀ + X i₁ ^ 2) hpair.1 hpair.2 := by
  let hpair := z2_symm_and_disj_of_add_sq hi hf₀_no hf₀_even
  let f := f₀ + X i₁ ^ 2
  let ψ₀ : MvPolynomial (Fin n) k →ₐ[k] OrbifoldJacobianZ2 i₀ i₁ hi f hpair.1 hpair.2 :=
    aeval fun j ↦ if j = i₁ then ⟨0, 1⟩ else ⟨mkMilnor f (doubleVar i₀ (X j)), 0⟩
  have hinv : ∀ p, ψ₀ p ∈ OrbifoldJacobianInv hi f hpair.1 hpair.2 := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [← algebraMap_eq, AlgHom.commutes]
      exact Subalgebra.algebraMap_mem _ a
    | add p q hp hq =>
      have hp' : ψ₀ p ∈ OrbifoldJacobianInv hi f hpair.1 hpair.2 := hp
      have hq' : ψ₀ q ∈ OrbifoldJacobianInv hi f hpair.1 hpair.2 := hq
      have hmap : ψ₀ (p + q) = ψ₀ p + ψ₀ q := map_add ψ₀ p q
      rw [hmap]
      exact Subalgebra.add_mem _ hp' hq'
    | mul_X p j hp =>
      have hp' : ψ₀ p ∈ OrbifoldJacobianInv hi f hpair.1 hpair.2 := hp
      have hmap : ψ₀ (p * X j) = ψ₀ p * ψ₀ (X j) := map_mul ψ₀ p (X j)
      rw [hmap]
      refine Subalgebra.mul_mem _ hp' ?_
      rw [mem_orbifoldJacobianInv_iff]
      simp only [ψ₀, aeval_X]
      split_ifs with hj
      · simp
      · change milnorDiagAut _ _ f hpair.1 (mkMilnor f _) = _
        rw [milnorDiagAut_mkMilnor]
        congr 1
        by_cases hj0 : j = i₀
        · subst hj0
          simp [doubleVar_X, map_pow, rescale_X]
        · simp [doubleVar_X, hj0, rescale_X, hj]
  exact ψ₀.codRestrict (OrbifoldJacobianInv hi f hpair.1 hpair.2) hinv

/-- Generator evaluation of `orbifoldJacobianHomAux` away from $X_{i_1}$. -/
theorem orbifoldJacobianHomAux_X_of_ne {i₀ i₁ j : Fin n} (hi : i₀ < i₁) (hj : j ≠ i₁)
    {f₀ : MvPolynomial (Fin n) k} (hf₀_no : pderiv i₁ f₀ = 0)
    (hf₀_even : rescale (Function.update 1 i₀ (-1)) f₀ = f₀) :
    (orbifoldJacobianHomAux hi hf₀_no hf₀_even (X j) :
        OrbifoldJacobianZ2 i₀ i₁ hi (f₀ + X i₁ ^ 2) _ _) =
      ⟨mkMilnor (f₀ + X i₁ ^ 2) (doubleVar i₀ (X j)), 0⟩ := by
  simp [orbifoldJacobianHomAux, hj]

/-- Generator evaluation of `orbifoldJacobianHomAux` at $X_{i_1}$. -/
theorem orbifoldJacobianHomAux_X_right {i₀ i₁ : Fin n} (hi : i₀ < i₁)
    {f₀ : MvPolynomial (Fin n) k} (hf₀_no : pderiv i₁ f₀ = 0)
    (hf₀_even : rescale (Function.update 1 i₀ (-1)) f₀ = f₀) :
    (orbifoldJacobianHomAux hi hf₀_no hf₀_even (X i₁) :
        OrbifoldJacobianZ2 i₀ i₁ hi (f₀ + X i₁ ^ 2) _ _) = ⟨0, 1⟩ := by
  simp [orbifoldJacobianHomAux]

/-- Evaluation of `orbifoldJacobianHomAux` on any polynomial not involving $X_{i_1}$. -/
theorem orbifoldJacobianHomAux_of_hasNoVar {i₀ i₁ : Fin n} (hi : i₀ < i₁)
    {f₀ : MvPolynomial (Fin n) k} (hf₀_no : pderiv i₁ f₀ = 0)
    (hf₀_even : rescale (Function.update 1 i₀ (-1)) f₀ = f₀)
    {p : MvPolynomial (Fin n) k} (hp : ∀ d ∈ p.support, d i₁ = 0) :
    (orbifoldJacobianHomAux hi hf₀_no hf₀_even p :
        OrbifoldJacobianZ2 i₀ i₁ hi (f₀ + X i₁ ^ 2) _ _) =
      ⟨mkMilnor (f₀ + X i₁ ^ 2) (doubleVar i₀ p), 0⟩ := by
  let hpair := z2_symm_and_disj_of_add_sq hi hf₀_no hf₀_even
  let f := f₀ + X i₁ ^ 2
  rw [p.as_sum, map_sum]
  have hcoe_sum : ∀ (S : Finset (Fin n →₀ ℕ))
      (g : (Fin n →₀ ℕ) → OrbifoldJacobianInv hi f hpair.1 hpair.2),
      ((∑ d ∈ S, g d : OrbifoldJacobianInv hi f hpair.1 hpair.2) :
        OrbifoldJacobianZ2 i₀ i₁ hi f hpair.1 hpair.2) =
      ∑ d ∈ S, (g d : OrbifoldJacobianZ2 i₀ i₁ hi f hpair.1 hpair.2) := by
    intro S g
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Subalgebra.coe_add, ih]
  rw [hcoe_sum]
  have hsum : (∑ d ∈ p.support, ⟨mkMilnor f (doubleVar i₀ (monomial d (p.coeff d))), 0⟩ :
      OrbifoldJacobianZ2 i₀ i₁ hi f hpair.1 hpair.2) =
      ⟨mkMilnor f (doubleVar i₀ (∑ v ∈ p.support, monomial v (p.coeff v))), 0⟩ := by
    rw [map_sum, map_sum]
    clear hcoe_sum
    induction p.support using Finset.induction_on with
    | empty => ext <;> simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
      ext <;> simp
  rw [← hsum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd1 : d i₁ = 0 := hp d hd
  rw [monomial_eq, map_mul, map_mul, ← algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
    Finsupp.prod, Subalgebra.coe_mul]
  have hsmul : ((algebraMap k (OrbifoldJacobianInv hi f hpair.1 hpair.2) (p.coeff d) :
      OrbifoldJacobianZ2 i₀ i₁ hi f hpair.1 hpair.2)) =
      ⟨algebraMap k (MilnorAlgebra f) (p.coeff d), 0⟩ := rfl
  have hcoe_prod : ∀ (S : Finset (Fin n))
      (g : Fin n → OrbifoldJacobianInv hi f hpair.1 hpair.2),
      ((∏ j ∈ S, g j : OrbifoldJacobianInv hi f hpair.1 hpair.2) :
        OrbifoldJacobianZ2 i₀ i₁ hi f hpair.1 hpair.2) =
      ∏ j ∈ S, (g j : OrbifoldJacobianZ2 i₀ i₁ hi f hpair.1 hpair.2) := by
    intro S g
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Subalgebra.coe_mul, ih]
  have hprod_eq : (orbifoldJacobianHomAux hi hf₀_no hf₀_even (∏ j ∈ d.support, X j ^ d j) :
        OrbifoldJacobianZ2 i₀ i₁ hi f hpair.1 hpair.2) =
      ⟨mkMilnor f (doubleVar i₀ (∏ j ∈ d.support, X j ^ d j)), 0⟩ := by
    rw [map_prod, map_prod, hcoe_prod]
    have hprod : (⟨mkMilnor f (∏ j ∈ d.support, doubleVar i₀ (X j ^ d j)), 0⟩ :
        OrbifoldJacobianZ2 i₀ i₁ hi f hpair.1 hpair.2) =
        ∏ j ∈ d.support, ⟨mkMilnor f (doubleVar i₀ (X j ^ d j)), 0⟩ := by
      clear hsum hcoe_prod
      induction d.support using Finset.induction_on with
      | empty => ext <;> simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih, map_mul]
        ext
        · simp [OrbifoldJacobianZ2.mul_untwisted]
        · simp [OrbifoldJacobianZ2.mul_twisted]
    rw [hprod]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjne : j ≠ i₁ := fun h ↦ Finsupp.mem_support_iff.mp hj (h ▸ hd1)
    rw [map_pow, map_pow]
    change (orbifoldJacobianHomAux hi hf₀_no hf₀_even (X j) :
        OrbifoldJacobianZ2 i₀ i₁ hi f hpair.1 hpair.2) ^ d j = _
    rw [orbifoldJacobianHomAux_X_of_ne hi hjne]
    clear hsum hcoe_prod hprod
    induction d j with
    | zero => ext <;> simp
    | succ m ih =>
      have h1 : (⟨mkMilnor f (doubleVar i₀ (X j)), 0⟩ :
          OrbifoldJacobianZ2 i₀ i₁ hi f hpair.1 hpair.2) ^ (m + 1) =
          ⟨mkMilnor f (doubleVar i₀ (X j)), 0⟩ ^ m * ⟨mkMilnor f (doubleVar i₀ (X j)), 0⟩ :=
        pow_succ _ m
      rw [h1, ih]
      ext
      · simp [OrbifoldJacobianZ2.mul_untwisted, pow_succ]
        split_ifs <;> simp [map_mul]
      · simp [OrbifoldJacobianZ2.mul_twisted]
  rw [hsmul]
  have hprod_aux : (orbifoldJacobianHomAux hi hf₀_no hf₀_even
      (∏ x ∈ d.support, X x ^ d x) : OrbifoldJacobianZ2 i₀ i₁ hi f hpair.1 hpair.2) =
      ⟨mkMilnor f (doubleVar i₀ (∏ x ∈ d.support, X x ^ d x)), 0⟩ := hprod_eq
  rw [hprod_aux, map_mul, map_prod, AlgHom.commutes]
  ext
  · simp [OrbifoldJacobianZ2.mul_untwisted, map_prod]
  · simp [OrbifoldJacobianZ2.mul_twisted]

/-- Forward $k$-algebra homomorphism $\psi : \mathrm{Jac}(\bar{f}) \to_k \mathrm{Jac}(f, G)$ of
Proposition `\label{HHJ}`. -/
noncomputable def orbifoldJacobianHom {i₀ i₁ : Fin n} (hi : i₀ < i₁)
    {f₀ : MvPolynomial (Fin n) k} (hf₀_no : pderiv i₁ f₀ = 0)
    (hf₀_even : rescale (Function.update 1 i₀ (-1)) f₀ = f₀) :
    let hpair := z2_symm_and_disj_of_add_sq hi hf₀_no hf₀_even
    MilnorAlgebra (halveEvenVar i₀ f₀ + X i₁ ^ 2 * X i₀) →ₐ[k]
      OrbifoldJacobianInv hi (f₀ + X i₁ ^ 2) hpair.1 hpair.2 := by
  let hpair := z2_symm_and_disj_of_add_sq hi hf₀_no hf₀_even
  let f := f₀ + X i₁ ^ 2
  let fBar := halveEvenVar i₀ f₀ + X i₁ ^ 2 * X i₀
  let g := z2Weights (k := k) i₀ i₁
  have hno := support_noVar_of_pderiv_eq_zero hf₀_no
  have hev := support_even_of_rescale_single hf₀_even
  have hkill : ∀ j : Fin n, orbifoldJacobianHomAux hi hf₀_no hf₀_even (pderiv j fBar) = 0 := by
    intro j
    apply Subtype.ext
    change (orbifoldJacobianHomAux hi hf₀_no hf₀_even (pderiv j fBar) :
      OrbifoldJacobianZ2 i₀ i₁ hi f hpair.1 hpair.2) = 0
    by_cases hj1 : j = i₁
    · subst hj1
      have hpd0 : pderiv j (halveEvenVar i₀ f₀) = 0 := by
        have hno' := hasNoVar_halveEvenVar hi.ne' hno
        conv_lhs => rw [(halveEvenVar i₀ f₀).as_sum, map_sum]
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        rw [pderiv_monomial, hno' d hd, Nat.cast_zero, mul_zero, monomial_zero]
      have hpd : pderiv j fBar = 2 * X j * X i₀ := by
        simp only [fBar, map_add, hpd0, zero_add, pderiv_mul, pderiv_pow, pderiv_X_self,
          pderiv_X_of_ne hi.ne, mul_zero, add_zero]
        ring
      rw [hpd, map_mul, map_mul, map_ofNat, Subalgebra.coe_mul, Subalgebra.coe_mul,
        orbifoldJacobianHomAux_X_right, orbifoldJacobianHomAux_X_of_ne hi hi.ne, doubleVar_X,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have hres0 : restrictMilnorZ2 hi f hpair.1 hpair.2 (mkMilnor f (X i₀ ^ 2)) = 0 := by
        rw [restrictMilnorZ2_mkMilnor,
          show (X i₀ ^ 2 : MvPolynomial (Fin n) k) = X i₀ * X i₀ by ring,
          fixedLocusRestrict_mul,
          fixedLocusRestrict_X_of_ne_one (by simp [neg_one_ne_one_charZero]),
          zero_mul, map_zero]
      have h2eq : ((2 : OrbifoldJacobianInv hi f hpair.1 hpair.2) :
          OrbifoldJacobianZ2 i₀ j hi f hpair.1 hpair.2) = 2 := rfl
      rw [h2eq]
      have hres2 : restrictMilnorZ2 hi (f₀ + X j ^ 2) hpair.1 hpair.2
          ((f₀ + X j ^ 2).mkMilnor (X i₀ ^ 2)) = 0 := hres0
      have h2def : (2 : OrbifoldJacobianZ2 i₀ j hi f hpair.1 hpair.2) = ⟨2, 0⟩ :=
        OrbifoldJacobianZ2.ext
          (OrbifoldJacobianZ2.ofNat_untwisted (i₀ := i₀) (i₁ := j) (hi := hi)
            (f := f₀ + X j ^ 2) (hf_sym := hpair.1) (hf_disj := hpair.2) 2)
          (OrbifoldJacobianZ2.ofNat_twisted (i₀ := i₀) (i₁ := j) (hi := hi)
            (f := f₀ + X j ^ 2) (hf_sym := hpair.1) (hf_disj := hpair.2) 2)
      have h1 : (2 : OrbifoldJacobianZ2 i₀ j hi f hpair.1 hpair.2) * ⟨0, 1⟩ =
          ⟨0, restrictMilnorZ2 hi f hpair.1 hpair.2 2⟩ := by
        rw [h2def]
        ext
        · simp [OrbifoldJacobianZ2.mul_untwisted]
        · simp [OrbifoldJacobianZ2.mul_twisted]
      rw [h1]
      ext
      · simp
      · simp only [OrbifoldJacobianZ2.mul_twisted, OrbifoldJacobianZ2.zero_twisted]
        have hzero : (restrictMilnorZ2 hi f hpair.1 hpair.2 0 : MilnorAlgebra _) = 0 := map_zero _
        rw [hzero, zero_mul, zero_add]
        exact mul_eq_zero_of_right _ hres2
    · by_cases hj0 : j = i₀
      · subst hj0
        have hpd : pderiv j fBar = pderiv j (halveEvenVar j f₀) + X i₁ ^ 2 := by
          have hpdX : pderiv j ((X i₁ : MvPolynomial (Fin n) k) ^ 2 * X j) = X i₁ ^ 2 := by
            simp only [pderiv_mul, pderiv_pow, pderiv_X_self, pderiv_X_of_ne hi.ne']
            simp
          rw [show fBar = halveEvenVar j f₀ + X i₁ ^ 2 * X j from rfl, map_add, hpdX]
        have hsum_aux :
            (orbifoldJacobianHomAux hi hf₀_no hf₀_even (pderiv j fBar) :
              OrbifoldJacobianZ2 j i₁ hi f hpair.1 hpair.2) =
            (orbifoldJacobianHomAux hi hf₀_no hf₀_even (pderiv j (halveEvenVar j f₀)) :
              OrbifoldJacobianZ2 j i₁ hi f hpair.1 hpair.2) +
            (orbifoldJacobianHomAux hi hf₀_no hf₀_even (X i₁ ^ 2) :
              OrbifoldJacobianZ2 j i₁ hi f hpair.1 hpair.2) :=
          congrArg Subtype.val
            ((congrArg (orbifoldJacobianHomAux hi hf₀_no hf₀_even) hpd).trans (map_add _ _ _))
        rw [hsum_aux]
        have hno_h := hasNoVar_pderiv (j := j) (hasNoVar_halveEvenVar hi.ne' hno)
        rw [orbifoldJacobianHomAux_of_hasNoVar hi hf₀_no hf₀_even hno_h]
        have hA0 : doubleVar j (pderiv j (halveEvenVar j f₀)) =
            shklyarovHessianCoeff g f j j := by
          rw [pderiv_halveEvenVar_self g (by simp [g]) hev]
          have hevA0 : ∀ d ∈ (shklyarovHessianCoeff g f₀ j j).support, Even (d j) := by
            intro d hd
            rw [f₀.as_sum, shklyarovHessianCoeff_sum] at hd
            obtain ⟨e, he, hde⟩ := Finset.mem_biUnion.mp (support_sum hd)
            obtain ⟨m, hm⟩ := hev e he
            rw [shklyarovHessianCoeff_monomial_even g j (by simp [g]) e m (by omega)] at hde
            rw [Finset.mem_singleton.mp (support_monomial_subset hde)]
            rcases m with _ | m <;> [simp [hm]; exact ⟨m, by simp [hm]; omega⟩]
          rw [doubleVar_halveEvenVar_of_even hevA0]
          simp only [f, shklyarovHessianCoeff_add]
          have hX1 : shklyarovHessianCoeff g (X i₁ ^ 2) j j = 0 := by
            classical
            refine shklyarovHessianCoeff_eq_zero_of_notMem g j j fun d hd ↦ ?_
            rw [X_pow_eq_monomial, support_monomial,
              ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero), Finset.mem_singleton] at hd
            rw [hd, Finsupp.single_eq_of_ne hi.ne]
          rw [hX1, add_zero]
        have hA1 : shklyarovHessianCoeff g f i₁ i₁ = 1 := by
          simp only [f, shklyarovHessianCoeff_add]
          have hf0_0 : shklyarovHessianCoeff g f₀ i₁ i₁ = 0 :=
            shklyarovHessianCoeff_eq_zero_of_notMem g i₁ i₁ hno
          have hX1_1 : shklyarovHessianCoeff g (X i₁ ^ 2) i₁ i₁ = 1 := by
            rw [X_pow_eq_monomial, shklyarovHessianCoeff_monomial_even g i₁
              (by simp [g]) (Finsupp.single i₁ 2) 1 (by simp) 1]
            simp
          rw [hf0_0, hX1_1, zero_add]
        have hX1_sq : (orbifoldJacobianHomAux hi hf₀_no hf₀_even (X i₁ ^ 2) :
            OrbifoldJacobianZ2 j i₁ hi f hpair.1 hpair.2) =
            ⟨shklyarovSigmaZ2 (i₀ := j) (i₁ := i₁) f, 0⟩ := by
          have hpow : (orbifoldJacobianHomAux hi hf₀_no hf₀_even (X i₁ ^ 2) :
              OrbifoldJacobianZ2 j i₁ hi f hpair.1 hpair.2) =
              ((⟨0, 1⟩ : OrbifoldJacobianZ2 j i₁ hi f hpair.1 hpair.2) ^ 2) := by
            rw [map_pow, Subalgebra.coe_pow, orbifoldJacobianHomAux_X_right]
          rw [hpow]
          have hsq : ((⟨0, 1⟩ : OrbifoldJacobianZ2 j i₁ hi f hpair.1 hpair.2) ^ 2) =
              ⟨shklyarovSigmaZ2 (i₀ := j) (i₁ := i₁) f, 0⟩ := by
            have hmul : ((⟨0, 1⟩ : OrbifoldJacobianZ2 j i₁ hi f hpair.1 hpair.2) ^ 2) =
                ⟨0, 1⟩ * ⟨0, 1⟩ := pow_two _
            rw [hmul]
            ext
            · simp only [OrbifoldJacobianZ2.mul_untwisted, zero_mul, zero_add, one_mul]
              rw [← map_one (mkMilnor (fixedRestrict (z2Weights (k := k) j i₁) f)),
                twistMulSigma_mkMilnor, embedFixed_def, map_one, map_one, one_mul]
            · simp
          exact hsq
        rw [hA0, hX1_sq]
        have hsig : shklyarovSigmaZ2 (i₀ := j) (i₁ := i₁) f =
            -mkMilnor f (shklyarovHessianCoeff g f j j) := by
          rw [shklyarovSigmaZ2_eq hi hpair.2, hA1, mul_one]
        ext
        · change mkMilnor (f₀ + X i₁ ^ 2) (shklyarovHessianCoeff g f j j) +
              shklyarovSigmaZ2 (i₀ := j) (i₁ := i₁) f = 0
          rw [hsig]; exact add_neg_cancel _
        · simp
      · have hpd : pderiv j fBar = halveEvenVar i₀ (pderiv j f₀) := by
          have hpdX : pderiv j ((X i₁ : MvPolynomial (Fin n) k) ^ 2 * X i₀) = 0 := by
            simp [Pi.single_eq_of_ne (Ne.symm hj0), Pi.single_eq_of_ne (Ne.symm hj1)]
          rw [show fBar = halveEvenVar i₀ f₀ + X i₁ ^ 2 * X i₀ from rfl, map_add, hpdX, add_zero,
            pderiv_halveEvenVar_of_ne hj0 hev]
        rw [hpd, orbifoldJacobianHomAux_of_hasNoVar hi hf₀_no hf₀_even
          (hasNoVar_halveEvenVar hi.ne' (hasNoVar_pderiv hno)),
          doubleVar_halveEvenVar_of_even (support_even_pderiv_of_ne hj0 hev)]
        have hpdf : pderiv j f₀ = pderiv j f := by
          simp [f, Pi.single_eq_of_ne (Ne.symm hj1)]
        rw [hpdf, RingTheory.mkMilnor_derivation]
        ext <;> simp
  exact RingTheory.liftMilnor (MvPolynomial.pderiv (R := k)) fBar
    (orbifoldJacobianHomAux hi hf₀_no hf₀_even) hkill

/-- Evaluation of `orbifoldJacobianHom` on a Milnor quotient class `mkMilnor _ p`. -/
@[simp]
theorem orbifoldJacobianHom_mkMilnor {i₀ i₁ : Fin n} (hi : i₀ < i₁)
    {f₀ : MvPolynomial (Fin n) k} (hf₀_no : pderiv i₁ f₀ = 0)
    (hf₀_even : rescale (Function.update 1 i₀ (-1)) f₀ = f₀) (p : MvPolynomial (Fin n) k) :
    orbifoldJacobianHom hi hf₀_no hf₀_even
        (mkMilnor (halveEvenVar i₀ f₀ + X i₁ ^ 2 * X i₀) p) =
      orbifoldJacobianHomAux hi hf₀_no hf₀_even p :=
  RingTheory.liftMilnor_mkMilnor _ _ _ _ p

end ForwardHom

end Papers.arxiv_2405_17091
