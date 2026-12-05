module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nuno Arala and Sam Chow,
"Expansion properties of polynomials over finite fields", arXiv:2403.03732 (v1),
https://arxiv.org/abs/2403.03732. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Fin.VecNotation
import TauCeti.Algebra.MvPolynomial.Equiv
import TauCeti.Data.Finsupp.Fin

/-!
# Polynomial Expansion Definitions and Niceness Predicates

This file develops the core definitions and structural properties for expansion of multivariate
polynomials over finite fields from the introduction of Nuno Arala and Sam Chow,
*Expansion properties of polynomials over finite fields* (`arXiv:2403.03732v1`).

## Main declarations

* `evalImage` / `evalImageFinset`: the image set
  $P(A_1, \ldots, A_k) = \{P(a_1, \ldots, a_k) : a_i \in A_i\}$ of a Cartesian product of sets or
  finite sets under polynomial evaluation.
* `IsNice`: niceness of a multivariate polynomial $P \in F[x_1, \ldots, x_n]$ of total degree
  $d \ge 1$ ($n \ge 2$) via algebraic independence of the intermediate coefficients in its
  expansion in one variable after permuting coordinates.
* `existsUnique_last_expansion`, `last_expansion_unique`, `isNice_iff_forall_decomp`: existence
  and uniqueness of the expansion in the last variable, identifying the existential and universal
  coefficient formulations of `IsNice`.
* `DependsOnAllVars`, `IsUnivariateSumComp`: genuine dependence on every variable and
  representability in the shape $g(\sum_i f_i(x_i))$.

## Source correspondence

* Polynomial image sets (`main.tex`, lines 322–328): `evalImage`, `evalImageFinset`.
* Definition of nice polynomials (`main.tex`, lines 346–350): `IsNice`.
* Structural predicates for ternary quadratics (`main.tex`, lines 393–396, 630):
  `DependsOnAllVars`, `IsUnivariateSumComp`.

-/

public section

namespace Papers.arxiv_2403_03732

open MvPolynomial

/-! ### Polynomial image sets -/

section EvalImage

variable {σ τ R : Type*} [CommSemiring R]

/-- The image set $P(A_1, \ldots, A_k) = \{P(a_1, \ldots, a_k) : a_i \in A_i\}$ of a family of
subsets `A : σ → Set R` under evaluation of a multivariate polynomial `P`. -/
noncomputable def evalImage (P : MvPolynomial σ R) (A : σ → Set R) : Set R :=
  (fun a : σ → R ↦ eval a P) '' Set.pi Set.univ A

/-- Unfolding `evalImage`. -/
theorem evalImage_def (P : MvPolynomial σ R) (A : σ → Set R) :
    evalImage P A = (fun a : σ → R ↦ eval a P) '' Set.pi Set.univ A := by rfl

@[simp, grind =]
theorem mem_evalImage_iff {P : MvPolynomial σ R} {A : σ → Set R} {y : R} :
    y ∈ evalImage P A ↔ ∃ a : σ → R, (∀ i, a i ∈ A i) ∧ eval a P = y := by
  simp [evalImage]

/-- Monotonicity of `evalImage` with respect to coordinatewise set inclusion. -/
theorem evalImage_mono (P : MvPolynomial σ R) {A B : σ → Set R} (hAB : ∀ i, A i ⊆ B i) :
    evalImage P A ⊆ evalImage P B :=
  Set.image_mono (Set.pi_mono fun i _ ↦ hAB i)

@[simp]
theorem evalImage_rename (e : σ ≃ τ) (P : MvPolynomial σ R) (A : τ → Set R) :
    evalImage (rename e P) A = evalImage P (fun i ↦ A (e i)) := by
  ext y
  simp only [mem_evalImage_iff, eval_rename]
  refine ⟨fun ⟨b, hb, hy⟩ ↦ ⟨b ∘ e, fun i ↦ hb (e i), hy⟩, fun ⟨a, ha, hy⟩ ↦ ?_⟩
  refine ⟨a ∘ e.symm, fun j ↦ by simpa using ha (e.symm j), ?_⟩
  have hcomp : (a ∘ e.symm) ∘ e = a := by ext i; simp
  rw [hcomp, hy]

/-- The finite image set $P(A_1, \ldots, A_k)$ of a family of finite subsets `A : σ → Finset R`
under evaluation of a multivariate polynomial `P`. -/
noncomputable def evalImageFinset [Fintype σ] [DecidableEq R] (P : MvPolynomial σ R)
    (A : σ → Finset R) : Finset R :=
  let _ := Classical.decEq σ
  (Fintype.piFinset A).image (fun a ↦ eval a P)

/-- Unfolding `evalImageFinset` in terms of `Fintype.piFinset`. -/
theorem evalImageFinset_def [Fintype σ] [DecidableEq σ] [DecidableEq R] (P : MvPolynomial σ R)
    (A : σ → Finset R) :
    evalImageFinset P A = (Fintype.piFinset A).image (fun a ↦ eval a P) := by
  ext y; simp [evalImageFinset]

@[simp, grind =]
theorem mem_evalImageFinset_iff [Fintype σ] [DecidableEq R] {P : MvPolynomial σ R}
    {A : σ → Finset R} {y : R} :
    y ∈ evalImageFinset P A ↔ ∃ a : σ → R, (∀ i, a i ∈ A i) ∧ eval a P = y := by
  simp [evalImageFinset]

@[simp]
theorem coe_evalImageFinset [Fintype σ] [DecidableEq R] (P : MvPolynomial σ R)
    (A : σ → Finset R) :
    (evalImageFinset P A : Set R) = evalImage P (fun i ↦ (A i : Set R)) := by
  ext y; simp

@[simp]
theorem ncard_evalImage_coe [Fintype σ] [DecidableEq R] (P : MvPolynomial σ R)
    (A : σ → Finset R) :
    (evalImage P (fun i ↦ (A i : Set R))).ncard = (evalImageFinset P A).card := by
  rw [← coe_evalImageFinset, Set.ncard_coe_finset]

/-- Monotonicity of `evalImageFinset` with respect to coordinatewise subset inclusion. -/
theorem evalImageFinset_mono [Fintype σ] [DecidableEq R] (P : MvPolynomial σ R)
    {A B : σ → Finset R} (hAB : ∀ i, A i ⊆ B i) :
    evalImageFinset P A ⊆ evalImageFinset P B := by
  intro y hy
  rw [mem_evalImageFinset_iff] at hy ⊢
  obtain ⟨a, ha, rfl⟩ := hy
  exact ⟨a, fun i ↦ hAB i (ha i), rfl⟩

/-- The cardinality of `evalImageFinset P A` over a finite semiring `R` never exceeds `|R|`. -/
theorem card_evalImageFinset_le_card [Fintype σ] [DecidableEq R] [Fintype R]
    (P : MvPolynomial σ R) (A : σ → Finset R) :
    (evalImageFinset P A).card ≤ Fintype.card R :=
  Finset.card_le_univ _

@[simp]
theorem evalImageFinset_rename [Fintype σ] [Fintype τ] [DecidableEq R] (e : σ ≃ τ)
    (P : MvPolynomial σ R) (A : τ → Finset R) :
    evalImageFinset (rename e P) A = evalImageFinset P (fun i ↦ A (e i)) :=
  Finset.coe_inj.mp (by simp)

end EvalImage

/-! ### Definition of nice polynomials and uniqueness of the last-variable expansion -/

section Nice

section AlgebraicIndependentRename

variable {F : Type*} [CommRing F]

/-- Renaming variables along an injection preserves algebraic independence of a polynomial
family. -/
theorem algebraicIndependent_rename_iff_of_injective {σ τ ι : Type*} (f : σ → τ)
    (hf : Function.Injective f) (coeff : ι → MvPolynomial σ F) :
    AlgebraicIndependent F (fun k ↦ rename f (coeff k)) ↔ AlgebraicIndependent F coeff := by
  simp only [algebraicIndependent_iff]
  have hcomp : aeval (fun k ↦ rename f (coeff k)) = (rename f).comp (aeval coeff) :=
    algHom_ext fun k ↦ by simp
  refine ⟨fun h p hp ↦ h p ?_, fun h p hp ↦ h p ?_⟩
  · rw [hcomp, AlgHom.comp_apply, hp, map_zero]
  · rw [hcomp, AlgHom.comp_apply] at hp
    exact rename_injective f hf (hp.trans (map_zero _).symm)

/-- Renaming along the initial-prefix inclusion `Fin (n - 1) → Fin n` preserves algebraic
independence. -/
theorem algebraicIndependent_rename_init_iff {n : ℕ} (h : ∀ i : Fin (n - 1), i.1 < n) {ι : Type*}
    (coeff : ι → MvPolynomial (Fin (n - 1)) F) :
    AlgebraicIndependent F (fun k ↦ rename (fun i : Fin (n - 1) ↦ (⟨i.1, h i⟩ : Fin n)) (coeff k)) ↔
      AlgebraicIndependent F coeff :=
  algebraicIndependent_rename_iff_of_injective (fun i : Fin (n - 1) ↦ (⟨i.1, h i⟩ : Fin n))
    (fun _ _ hij ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) hij)) coeff

/-- Renaming along `Fin.castSucc` preserves algebraic independence. -/
theorem algebraicIndependent_rename_castSucc_iff {m : ℕ} {ι : Type*}
    (coeff : ι → MvPolynomial (Fin m) F) :
    AlgebraicIndependent F (fun k ↦ rename Fin.castSucc (coeff k)) ↔
      AlgebraicIndependent F coeff :=
  algebraicIndependent_rename_iff_of_injective Fin.castSucc (Fin.castSucc_injective m) coeff

end AlgebraicIndependentRename

section TotalDegreeHelpers

/-- Renaming variables along an equivalence preserves total degree. -/
theorem totalDegree_rename_equiv {σ τ R : Type*} [CommSemiring R] (e : σ ≃ τ)
    (P : MvPolynomial σ R) :
    (rename e P).totalDegree = P.totalDegree := by
  refine le_antisymm (totalDegree_rename_le e P) ?_
  have hP : P = rename e.symm (rename e P) := by simp [rename_rename]
  conv_lhs => rw [hP]
  exact totalDegree_rename_le e.symm (rename e P)

/-- Adding a constant to a multivariate polynomial of positive total degree preserves its total
degree. -/
theorem totalDegree_add_C_of_one_le {σ R : Type*} [CommRing R] {P : MvPolynomial σ R}
    (hP : 1 ≤ P.totalDegree) (c : R) :
    (P + C c).totalDegree = P.totalDegree := by
  have h1 : (P + C c).totalDegree ≤ P.totalDegree :=
    (totalDegree_add P (C c)).trans (by rw [totalDegree_C]; omega)
  have h2 : P.totalDegree ≤ (P + C c).totalDegree := by
    have hsub : P = P + C c + C (-c) := by simp
    conv_lhs => rw [hsub]
    exact (totalDegree_add (P + C c) (C (-c))).trans
      (by rw [totalDegree_C]; exact max_le (le_refl _) (Nat.zero_le _))
  exact le_antisymm h1 h2

end TotalDegreeHelpers

section LastExpansion

variable {F : Type*} [CommRing F]

private lemma finSuccEquiv'_last_rename_castSucc {m : ℕ} (g : MvPolynomial (Fin m) F) :
    finSuccEquiv' F (Fin.last m) (rename Fin.castSucc g) = Polynomial.C g := by
  rw [← Fin.succAbove_last, finSuccEquiv'_rename_succAbove]

private lemma finSuccEquiv'_last_decomp {m d : ℕ} (a : F)
    (coeff : Fin d → MvPolynomial (Fin m) F) :
    finSuccEquiv' F (Fin.last m)
        (C a * X (Fin.last m) ^ d +
          ∑ k : Fin d, rename Fin.castSucc (coeff k) * X (Fin.last m) ^ (d - 1 - k.1)) =
      Polynomial.monomial d (C a) +
        ∑ k : Fin d, Polynomial.monomial (d - 1 - k.1) (coeff k) := by
  simp only [map_add, map_mul, map_pow, map_sum, finSuccEquiv'_C, finSuccEquiv'_X_self,
    finSuccEquiv'_last_rename_castSucc, Polynomial.C_mul_X_pow_eq_monomial]

private lemma coeff_coeff_finSuccEquiv'_last {m : ℕ} (Q : MvPolynomial (Fin (m + 1)) F)
    (j : ℕ) (u : Fin m →₀ ℕ) :
    ((finSuccEquiv' F (Fin.last m) Q).coeff j).coeff u = Q.coeff (Finsupp.snoc u j) := by
  induction Q using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  | monomial v r =>
    have hv : monomial v r =
        rename Fin.castSucc (monomial (Finsupp.init v) r) * X (Fin.last m) ^ v (Fin.last m) := by
      rw [monomial_eq, monomial_eq, Finsupp.prod_fintype _ _ (by simp),
        Finsupp.prod_fintype _ _ (by simp)]
      simp only [map_mul, rename_C, map_prod, map_pow, rename_X, Finsupp.init_apply,
        Fin.prod_univ_castSucc]
      ring
    have hmon : finSuccEquiv' F (Fin.last m) (monomial v r) =
        Polynomial.monomial (v (Fin.last m)) (monomial (Finsupp.init v) r) := by
      rw [hv, map_mul, map_pow, finSuccEquiv'_last_rename_castSucc, finSuccEquiv'_X_self,
        Polynomial.C_mul_X_pow_eq_monomial]
    rw [hmon, Polynomial.coeff_monomial, coeff_monomial]
    by_cases hj : v (Fin.last m) = j
    · subst hj
      simp only [Finsupp.single_eq_same, coeff_monomial, Finsupp.eq_snoc_iff, and_true]
    · simp [hj, Finsupp.eq_snoc_iff]

private lemma sum_add_le_totalDegree_of_mem_support_coeff_finSuccEquiv'_last {m : ℕ}
    {Q : MvPolynomial (Fin (m + 1)) F} {j : ℕ} {u : Fin m →₀ ℕ}
    (hu : u ∈ ((finSuccEquiv' F (Fin.last m) Q).coeff j).support) :
    (u.sum fun _ e ↦ e) + j ≤ Q.totalDegree := by
  have hmem : Finsupp.snoc u j ∈ Q.support := by
    rw [mem_support_iff, ← coeff_coeff_finSuccEquiv'_last]
    exact mem_support_iff.mp hu
  have hle : ((Finsupp.snoc u j).sum fun _ e ↦ e) ≤ Q.totalDegree := le_totalDegree hmem
  have hsum : ((Finsupp.snoc u j).sum fun _ e ↦ e) = (u.sum fun _ e ↦ e) + j := by
    rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp),
      Fin.sum_univ_castSucc]
    simp
  omega

/-- **Uniqueness of the expansion in the last variable**: writing a polynomial in
`MvPolynomial (Fin (m + 1)) F` as $a x_{m+1}^d + \sum_{k < d} P_k(x_1, \ldots, x_m) x_{m+1}^{d-1-k}$
uniquely determines both the leading scalar `a` and every coefficient polynomial `coeff k`, even
without total-degree bounds on `coeff k`. -/
theorem last_expansion_unique {m d : ℕ} {a₁ a₂ : F}
    {coeff₁ coeff₂ : Fin d → MvPolynomial (Fin m) F}
    (h : C a₁ * X (Fin.last m) ^ d +
        ∑ k : Fin d, rename Fin.castSucc (coeff₁ k) * X (Fin.last m) ^ (d - 1 - k.1) =
      C a₂ * X (Fin.last m) ^ d +
        ∑ k : Fin d, rename Fin.castSucc (coeff₂ k) * X (Fin.last m) ^ (d - 1 - k.1)) :
    a₁ = a₂ ∧ coeff₁ = coeff₂ := by
  have hp := congrArg (finSuccEquiv' F (Fin.last m)) h
  rw [finSuccEquiv'_last_decomp, finSuccEquiv'_last_decomp] at hp
  have h_eval_d := congrArg (Polynomial.lcoeff (MvPolynomial (Fin m) F) d) hp
  simp only [map_add, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_monomial] at h_eval_d
  have hsum0 : ∀ c : Fin d → MvPolynomial (Fin m) F,
      (∑ k : Fin d, (Finsupp.single (d - 1 - k.1) (c k)) d) = 0 := fun c ↦
    Finset.sum_eq_zero fun k _ ↦ Finsupp.single_eq_of_ne (by omega)
  rw [Finsupp.single_eq_same, Finsupp.single_eq_same, hsum0 coeff₁, hsum0 coeff₂,
    add_zero, add_zero] at h_eval_d
  refine ⟨by simpa using congrArg constantCoeff h_eval_d, _root_.funext fun k ↦ ?_⟩
  have hk := congrArg (Polynomial.lcoeff (MvPolynomial (Fin m) F) (d - 1 - k.1)) hp
  simp only [map_add, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_monomial] at hk
  have hd_ne : d ≠ d - 1 - k.1 := by omega
  have hsum_k : ∀ c : Fin d → MvPolynomial (Fin m) F,
      (∑ k' : Fin d, (Finsupp.single (d - 1 - k'.1) (c k')) (d - 1 - k.1)) = c k := fun c ↦ by
    rw [Finset.sum_eq_single k]
    · exact Finsupp.single_eq_same
    · exact fun k' _ hk' ↦ Finsupp.single_eq_of_ne (by have := Fin.val_ne_of_ne hk'; omega)
    · simp
  simpa only [Finsupp.single_eq_of_ne hd_ne.symm, zero_add, hsum_k] using hk

/-- **Existence and uniqueness of the expansion in the last variable**: every polynomial
`Q : MvPolynomial (Fin (m + 1)) F` with `Q.totalDegree ≤ d` admits a unique pair `(a, coeff)` such
that $Q = a x_{m+1}^d + \sum_{k < d} \mathrm{coeff}_k(x_1, \ldots, x_m) x_{m+1}^{d - 1 - k}$ and
each `coeff k` has total degree at most `k + 1`. -/
theorem existsUnique_last_expansion {m d : ℕ} (Q : MvPolynomial (Fin (m + 1)) F)
    (hQ : Q.totalDegree ≤ d) :
    ∃! p : F × (Fin d → MvPolynomial (Fin m) F),
      Q = C p.1 * X (Fin.last m) ^ d +
          ∑ k : Fin d, rename Fin.castSucc (p.2 k) * X (Fin.last m) ^ (d - 1 - k.1) ∧
        ∀ k : Fin d, (p.2 k).totalDegree ≤ k.1 + 1 := by
  set p := finSuccEquiv' F (Fin.last m) Q
  have hp_gt : ∀ j : ℕ, d < j → p.coeff j = 0 := fun j hj ↦ by
    rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    have hle := sum_add_le_totalDegree_of_mem_support_coeff_finSuccEquiv'_last hu
    omega
  have hp_deg : p.natDegree < d + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hp_gt)
  have hp_d : p.coeff d = C (constantCoeff (p.coeff d)) := by
    ext u
    by_cases hu0 : u = 0
    · subst hu0; simp [constantCoeff_eq]
    · rw [coeff_C, ite_eq_right (Ne.symm hu0)]
      by_contra hu
      have hle := sum_add_le_totalDegree_of_mem_support_coeff_finSuccEquiv'_last
        (mem_support_iff.mpr hu)
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hu0
      have hi_pos : 0 < u i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have hi_le : u i ≤ u.sum fun _ e ↦ e :=
        Finset.single_le_sum (f := fun j ↦ u j) (fun _ _ ↦ Nat.zero_le _) hi
      omega
  set a : F := constantCoeff (p.coeff d)
  set coeff : Fin d → MvPolynomial (Fin m) F := fun k ↦ p.coeff (d - 1 - k.1)
  have hcoeff_deg : ∀ k : Fin d, (coeff k).totalDegree ≤ k.1 + 1 := fun k ↦ by
    rw [totalDegree]
    refine Finset.sup_le fun u hu ↦ ?_
    have hle := sum_add_le_totalDegree_of_mem_support_coeff_finSuccEquiv'_last hu
    omega
  have hp_eq : p = Polynomial.monomial d (C a) +
      ∑ k : Fin d, Polynomial.monomial (d - 1 - k.1) (coeff k) := by
    conv_lhs => rw [Polynomial.as_sum_range' p (d + 1) hp_deg]
    rw [Finset.sum_range_succ, add_comm, hp_d]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrev : (Fin.revPerm k).1 = d - 1 - k.1 := by
      simp only [Fin.revPerm_apply, Fin.val_rev]; omega
    simp only [hrev, coeff]
  have hQ_eq : Q = C a * X (Fin.last m) ^ d +
      ∑ k : Fin d, rename Fin.castSucc (coeff k) * X (Fin.last m) ^ (d - 1 - k.1) :=
    (finSuccEquiv' F (Fin.last m)).injective (hp_eq.trans (finSuccEquiv'_last_decomp a coeff).symm)
  refine ⟨(a, coeff), ⟨hQ_eq, hcoeff_deg⟩, fun ⟨a', coeff'⟩ ⟨hQ_eq', _⟩ ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := last_expansion_unique (hQ_eq'.symm.trans hQ_eq)
  rfl

end LastExpansion

section IsNiceDefs

variable {F : Type*} [CommRing F]

/-- A polynomial $P \in F[x_1, \ldots, x_n]$ of positive total degree $d \ge 1$ is **nice** if
$n \ge 2$ and, up to a permutation $\sigma$ of the variables $x_1, \ldots, x_n$, writing
$(\sigma \cdot P)(x_1, \ldots, x_n) = a x_n^d + \sum_{k=1}^d P_k(x_1, \ldots, x_{n-1}) x_n^{d-k}$
with $\deg P_k \le k$ makes the coefficient polynomials $P_1, \ldots, P_d$ algebraically
independent over $F$. -/
def IsNice {n : ℕ} (P : MvPolynomial (Fin n) F) : Prop :=
  1 ≤ P.totalDegree ∧ ∃ hn : 2 ≤ n, ∃ (σ : Equiv.Perm (Fin n)) (a : F)
    (coeff : Fin P.totalDegree → MvPolynomial (Fin (n - 1)) F),
    rename σ P =
      C a * X ⟨n - 1, by omega⟩ ^ P.totalDegree +
        ∑ k : Fin P.totalDegree,
          rename (fun i : Fin (n - 1) ↦ (⟨i.1, by omega⟩ : Fin n)) (coeff k) *
            X ⟨n - 1, by omega⟩ ^ (P.totalDegree - 1 - k.1) ∧
      (∀ k : Fin P.totalDegree, (coeff k).totalDegree ≤ k.1 + 1) ∧
      AlgebraicIndependent F coeff

/-- Unfolding `IsNice`. -/
theorem isNice_def {n : ℕ} (P : MvPolynomial (Fin n) F) :
    IsNice P ↔
      1 ≤ P.totalDegree ∧ ∃ hn : 2 ≤ n, ∃ (σ : Equiv.Perm (Fin n)) (a : F)
        (coeff : Fin P.totalDegree → MvPolynomial (Fin (n - 1)) F),
        rename σ P =
          C a * X ⟨n - 1, by omega⟩ ^ P.totalDegree +
            ∑ k : Fin P.totalDegree,
              rename (fun i : Fin (n - 1) ↦ (⟨i.1, by omega⟩ : Fin n)) (coeff k) *
                X ⟨n - 1, by omega⟩ ^ (P.totalDegree - 1 - k.1) ∧
          (∀ k : Fin P.totalDegree, (coeff k).totalDegree ≤ k.1 + 1) ∧
          AlgebraicIndependent F coeff := by rfl

@[simp]
theorem not_isNice_C {n : ℕ} (c : F) : ¬ IsNice (C c : MvPolynomial (Fin n) F) := by
  simp [isNice_def]

@[simp]
theorem not_isNice_zero {n : ℕ} : ¬ IsNice (0 : MvPolynomial (Fin n) F) := by
  simpa using not_isNice_C (n := n) (0 : F)

/-- Characterization of `IsNice` on `Fin (m + 1)` using `Fin.last m` and `Fin.castSucc`. -/
theorem isNice_fin_succ_iff {m : ℕ} (P : MvPolynomial (Fin (m + 1)) F) :
    IsNice P ↔
      1 ≤ P.totalDegree ∧ 1 ≤ m ∧ ∃ (σ : Equiv.Perm (Fin (m + 1))) (a : F)
        (coeff : Fin P.totalDegree → MvPolynomial (Fin m) F),
        rename σ P =
          C a * X (Fin.last m) ^ P.totalDegree +
            ∑ k : Fin P.totalDegree,
              rename Fin.castSucc (coeff k) *
                X (Fin.last m) ^ (P.totalDegree - 1 - k.1) ∧
          (∀ k : Fin P.totalDegree, (coeff k).totalDegree ≤ k.1 + 1) ∧
          AlgebraicIndependent F coeff := by
  rw [isNice_def]
  exact ⟨fun ⟨hd, hn, σ, a, coeff, hP, hdeg, halg⟩ ↦
      ⟨hd, by omega, σ, a, coeff, hP, hdeg, halg⟩,
    fun ⟨hd, hm, σ, a, coeff, hP, hdeg, halg⟩ ↦
      ⟨hd, by omega, σ, a, coeff, hP, hdeg, halg⟩⟩

/-- Because the expansion in the last variable is unique, `IsNice` is equivalent to requiring
algebraic independence for *every* expansion of `rename σ P` in the last variable, without needing
to assume or verify the degree bounds on the coefficient polynomials. -/
theorem isNice_iff_forall_decomp {n : ℕ} (P : MvPolynomial (Fin n) F) :
    IsNice P ↔
      1 ≤ P.totalDegree ∧ ∃ hn : 2 ≤ n, ∃ σ : Equiv.Perm (Fin n),
        ∀ (a : F) (coeff : Fin P.totalDegree → MvPolynomial (Fin (n - 1)) F),
          rename σ P =
            C a * X ⟨n - 1, by omega⟩ ^ P.totalDegree +
              ∑ k : Fin P.totalDegree,
                rename (fun i : Fin (n - 1) ↦ (⟨i.1, by omega⟩ : Fin n)) (coeff k) *
                  X ⟨n - 1, by omega⟩ ^ (P.totalDegree - 1 - k.1) →
            AlgebraicIndependent F coeff := by
  cases n with
  | zero => simp [isNice_def]
  | succ m =>
    rw [isNice_fin_succ_iff]
    refine ⟨fun ⟨hd, hm, σ, a₀, coeff₀, hP₀, _, halg₀⟩ ↦
        ⟨hd, by omega, σ, fun a coeff hP ↦ ?_⟩,
      fun ⟨hd, hn, σ, hforall⟩ ↦ ⟨hd, by omega, σ, ?_⟩⟩
    · exact (last_expansion_unique (hP.symm.trans hP₀)).2 ▸ halg₀
    · obtain ⟨⟨a, coeff⟩, ⟨hP, hcoeff⟩, _⟩ :=
        existsUnique_last_expansion (rename σ P) (totalDegree_rename_le σ P)
      exact ⟨a, coeff, hP, hcoeff, hforall a coeff hP⟩

@[simp]
theorem isNice_rename_perm {n : ℕ} (e : Equiv.Perm (Fin n)) (P : MvPolynomial (Fin n) F) :
    IsNice (rename e P) ↔ IsNice P := by
  have imp : ∀ {n : ℕ} (e : Equiv.Perm (Fin n)) (Q : MvPolynomial (Fin n) F),
      IsNice (rename e Q) → IsNice Q := by
    intro n e Q ⟨hdQ, hn, σ, a, coeff, hQ, hdeg, halg⟩
    have hd : (rename e Q).totalDegree = Q.totalDegree := totalDegree_rename_equiv e Q
    refine ⟨hd ▸ hdQ, hn, e.trans σ, a, coeff ∘ Fin.cast hd.symm, ?_, fun k ↦ ?_, ?_⟩
    · rw [Equiv.coe_trans, ← rename_rename, hQ]
      congr 1
      · rw [hd]
      · rw [← Equiv.sum_comp (Fin.castOrderIso hd.symm).toEquiv]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [hd]
    · simpa using hdeg (Fin.cast hd.symm k)
    · exact algebraicIndependent_equiv (Fin.castOrderIso hd.symm).toEquiv |>.mpr halg
  refine ⟨imp e P, fun h ↦ ?_⟩
  have hP : P = rename e.symm (rename e P) := by simp [rename_rename]
  exact imp e.symm (rename e P) (hP ▸ h)

/-- Adding a scalar constant to any multivariate polynomial preserves `IsNice`. -/
@[simp]
theorem isNice_add_C_iff {n : ℕ} (P : MvPolynomial (Fin n) F) (c : F) :
    IsNice (P + C c) ↔ IsNice P := by
  have imp : ∀ {n : ℕ} (Q : MvPolynomial (Fin n) F) (r : F),
      IsNice Q → IsNice (Q + C r) := by
    intro n Q r ⟨hQ, hn, σ, a, coeff, hdecomp, hdeg, halg⟩
    have hd : (Q + C r).totalDegree = Q.totalDegree := totalDegree_add_C_of_one_le hQ r
    set k₀ : Fin Q.totalDegree := ⟨Q.totalDegree - 1, by omega⟩
    set coeff₁ : Fin Q.totalDegree → MvPolynomial (Fin (n - 1)) F :=
      fun k ↦ if k = k₀ then coeff k + C r else coeff k
    have halg₁ : AlgebraicIndependent F coeff₁ := by
      rw [algebraicIndependent_iff]
      intro p hp
      set shift : MvPolynomial (Fin Q.totalDegree) F →ₐ[F] MvPolynomial (Fin Q.totalDegree) F :=
        aeval fun k ↦ if k = k₀ then X k - C r else X k
      set unshift : MvPolynomial (Fin Q.totalDegree) F →ₐ[F] MvPolynomial (Fin Q.totalDegree) F :=
        aeval fun k ↦ if k = k₀ then X k + C r else X k
      have hcomp : (aeval coeff₁).comp shift = aeval coeff :=
        algHom_ext fun k ↦ by by_cases hk : k = k₀ <;> simp [shift, coeff₁, hk]
      have hid : shift.comp unshift = AlgHom.id F _ :=
        algHom_ext fun k ↦ by by_cases hk : k = k₀ <;> simp [shift, unshift, hk]
      have h1 : shift (unshift p) = p := DFunLike.congr_fun hid p
      have hp' : aeval coeff (unshift p) = 0 := by rw [← hcomp, AlgHom.comp_apply, h1, hp]
      rw [← h1, algebraicIndependent_iff.mp halg _ hp', map_zero]
    have hdeg₁ : ∀ k : Fin Q.totalDegree, (coeff₁ k).totalDegree ≤ k.1 + 1 := fun k ↦ by
      simp only [coeff₁]
      split_ifs with hk
      · exact (totalDegree_add _ _).trans
          (by rw [totalDegree_C]; exact max_le (hdeg k) (Nat.zero_le _))
      · exact hdeg k
    have hdecomp₁ : rename σ (Q + C r) =
        C a * X ⟨n - 1, by omega⟩ ^ Q.totalDegree +
          ∑ k : Fin Q.totalDegree,
            rename (fun i : Fin (n - 1) ↦ (⟨i.1, by omega⟩ : Fin n)) (coeff₁ k) *
              X ⟨n - 1, by omega⟩ ^ (Q.totalDegree - 1 - k.1) := by
      rw [map_add, rename_C, hdecomp, add_assoc]
      congr 1
      have hdiff : ∀ k : Fin Q.totalDegree,
          rename (fun i : Fin (n - 1) ↦ (⟨i.1, by omega⟩ : Fin n)) (coeff₁ k) *
              X ⟨n - 1, by omega⟩ ^ (Q.totalDegree - 1 - k.1) =
            rename (fun i : Fin (n - 1) ↦ (⟨i.1, by omega⟩ : Fin n)) (coeff k) *
                X ⟨n - 1, by omega⟩ ^ (Q.totalDegree - 1 - k.1) +
              if k = k₀ then C r else 0 := fun k ↦ by
        simp only [coeff₁]
        split_ifs with hk
        · subst hk
          have hexp : Q.totalDegree - 1 - k₀.1 = 0 := by simp [k₀]
          rw [hexp, pow_zero, mul_one, mul_one, map_add, rename_C]
        · rw [add_zero]
      simp only [hdiff, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine ⟨hd.symm ▸ hQ, hn, σ, a, coeff₁ ∘ Fin.cast hd, ?_, fun k ↦ ?_, ?_⟩
    · conv_lhs => rw [hdecomp₁]
      congr 1
      · rw [hd]
      · rw [← Equiv.sum_comp (Fin.castOrderIso hd).toEquiv]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [hd]
    · simpa using hdeg₁ (Fin.cast hd k)
    · exact algebraicIndependent_equiv (Fin.castOrderIso hd).toEquiv |>.mpr halg₁
  refine ⟨fun h ↦ ?_, imp P c⟩
  have hsub : IsNice (P + C c + C (-c)) := imp (P + C c) (-c) h
  rwa [add_assoc, ← map_add, add_neg_cancel, map_zero, add_zero] at hsub

end IsNiceDefs

end Nice

/-! ### Variable dependence and univariate-sum compositions -/

section StructuralPredicates

section DependsOnAllVars

variable {σ R : Type*} [CommSemiring R]

/-- A multivariate polynomial $P \in R[x_i : i \in \sigma]$ depends on every variable if each
index $i \in \sigma$ belongs to `P.vars` (i.e., appears with positive exponent in a monomial of $P$
having non-zero coefficient). -/
def DependsOnAllVars (P : MvPolynomial σ R) : Prop :=
  ∀ i : σ, i ∈ P.vars

/-- Unfolding `DependsOnAllVars`. -/
theorem dependsOnAllVars_def (P : MvPolynomial σ R) :
    DependsOnAllVars P = ∀ i : σ, i ∈ P.vars := by rfl

@[simp, grind =]
theorem dependsOnAllVars_iff (P : MvPolynomial σ R) :
    DependsOnAllVars P ↔ ∀ i : σ, i ∈ P.vars := by rfl

/-- A multivariate polynomial depends on every variable if and only if its partial degree in each
variable is non-zero. -/
theorem dependsOnAllVars_iff_degreeOf_ne_zero (P : MvPolynomial σ R) :
    DependsOnAllVars P ↔ ∀ i : σ, P.degreeOf i ≠ 0 := by
  rw [dependsOnAllVars_iff]
  refine forall_congr' fun i ↦ ⟨fun hi h0 ↦ ?_, fun hne ↦ ?_⟩
  · obtain ⟨d, hd, hid⟩ := (mem_vars_iff_mem_support i).mp hi
    have hle : d i ≤ P.degreeOf i := monomial_le_degreeOf i hd
    exact Finsupp.mem_support_iff.mp hid (by omega)
  · rw [degreeOf_eq_sup] at hne
    by_contra hni
    apply hne
    refine le_antisymm (Finset.sup_le fun d hd ↦ ?_) (Nat.zero_le _)
    by_contra hdi
    exact hni ((mem_vars_iff_mem_support i).mpr ⟨d, hd, Finsupp.mem_support_iff.mpr (by omega)⟩)

/-- Adding a constant term does not change whether a polynomial depends on every variable. -/
theorem dependsOnAllVars_add_C_iff (P : MvPolynomial σ R) (c : R) :
    DependsOnAllVars (P + C c) ↔ DependsOnAllVars P := by
  classical
  simp only [dependsOnAllVars_iff, mem_vars_iff_mem_support]
  refine forall_congr' fun i ↦ ⟨fun ⟨d, hd, hid⟩ ↦ ⟨d, ?_, hid⟩, fun ⟨d, hd, hid⟩ ↦ ⟨d, ?_, hid⟩⟩
  · have hd0 : d ≠ 0 := fun h0 ↦ by simp [h0] at hid
    rw [mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C,
      ite_eq_right (Ne.symm hd0), add_zero] at hd
    exact mem_support_iff.mpr hd
  · have hd0 : d ≠ 0 := fun h0 ↦ by simp [h0] at hid
    rw [mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C,
      ite_eq_right (Ne.symm hd0), add_zero]
    exact mem_support_iff.mp hd

private lemma dependsOnAllVars_of_rename_equiv {τ : Type*} (e : σ ≃ τ) {P : MvPolynomial σ R}
    (h : DependsOnAllVars (rename e P)) : DependsOnAllVars P := fun i ↦ by
  classical
  have hmem : e i ∈ Finset.image e P.vars := vars_rename e P (h (e i))
  obtain ⟨i', hi', heq⟩ := Finset.mem_image.mp hmem
  rwa [← e.injective heq]

/-- Permuting or renaming variables along an equivalence preserves `DependsOnAllVars`. -/
theorem dependsOnAllVars_rename_equiv {τ : Type*} (e : σ ≃ τ) (P : MvPolynomial σ R) :
    DependsOnAllVars (rename e P) ↔ DependsOnAllVars P := by
  refine ⟨dependsOnAllVars_of_rename_equiv e, fun h ↦ ?_⟩
  have hP : P = rename e.symm (rename e P) := by simp [rename_rename]
  exact dependsOnAllVars_of_rename_equiv e.symm (hP ▸ h)

end DependsOnAllVars

section IsUnivariateSumComp

/-- A multivariate polynomial $P \in R[x_i : i \in \sigma]$ has univariate-sum-composition form if
$P = g\left(\sum_{i \in \sigma} f_i(x_i)\right)$ for univariate polynomials $g \in R[T]$ and
$f_i \in R[T]$. -/
def IsUnivariateSumComp {σ R : Type*} [CommSemiring R] [Fintype σ] (P : MvPolynomial σ R) :
    Prop :=
  ∃ (g : Polynomial R) (f : σ → Polynomial R),
    P = Polynomial.aeval (∑ i : σ, Polynomial.aeval (X i : MvPolynomial σ R) (f i)) g

/-- Unfolding `IsUnivariateSumComp`. -/
theorem isUnivariateSumComp_def {σ R : Type*} [CommSemiring R] [Fintype σ]
    (P : MvPolynomial σ R) :
    IsUnivariateSumComp P ↔
      ∃ (g : Polynomial R) (f : σ → Polynomial R),
        P = Polynomial.aeval (∑ i : σ, Polynomial.aeval (X i : MvPolynomial σ R) (f i)) g := by rfl

/-- Three-variable specialization of `IsUnivariateSumComp`, matching the representation
$Q(x, y, z) = g(h(x) + k(y) + \ell(z))$ for univariate polynomials $g, h, k, \ell$. -/
theorem isUnivariateSumComp_fin_three_iff {R : Type*} [CommSemiring R]
    (Q : MvPolynomial (Fin 3) R) :
    IsUnivariateSumComp Q ↔
      ∃ g h k ℓ : Polynomial R,
        Q = Polynomial.aeval
          (Polynomial.aeval (X 0 : MvPolynomial (Fin 3) R) h +
            Polynomial.aeval (X 1 : MvPolynomial (Fin 3) R) k +
            Polynomial.aeval (X 2 : MvPolynomial (Fin 3) R) ℓ) g := by
  rw [isUnivariateSumComp_def]
  refine ⟨fun ⟨g, f, hQ⟩ ↦ ⟨g, f 0, f 1, f 2, by rwa [Fin.sum_univ_three] at hQ⟩,
    fun ⟨g, h, k, ℓ, hQ⟩ ↦ ⟨g, ![h, k, ℓ], by rw [Fin.sum_univ_three]; simpa using hQ⟩⟩

/-- Adding a constant term preserves `IsUnivariateSumComp` over a commutative ring. -/
theorem isUnivariateSumComp_add_C_iff {σ R : Type*} [CommRing R] [Fintype σ]
    (P : MvPolynomial σ R) (c : R) :
    IsUnivariateSumComp (P + C c) ↔ IsUnivariateSumComp P := by
  have imp : ∀ (Q : MvPolynomial σ R) (r : R),
      IsUnivariateSumComp Q → IsUnivariateSumComp (Q + C r) := fun Q r ⟨g, f, hQ⟩ ↦
    ⟨g + Polynomial.C r, f, by rw [hQ, map_add, Polynomial.aeval_C, algebraMap_eq]⟩
  refine ⟨fun h ↦ ?_, imp P c⟩
  have hsub : IsUnivariateSumComp (P + C c + C (-c)) := imp (P + C c) (-c) h
  rwa [add_assoc, ← map_add, add_neg_cancel, map_zero, add_zero] at hsub

private lemma isUnivariateSumComp_rename_of_equiv {σ τ R : Type*} [CommSemiring R] [Fintype σ]
    [Fintype τ] (e : σ ≃ τ) {P : MvPolynomial σ R} (hP : IsUnivariateSumComp P) :
    IsUnivariateSumComp (rename e P) := by
  obtain ⟨g, f, rfl⟩ := hP
  refine ⟨g, fun j ↦ f (e.symm j), ?_⟩
  rw [← Polynomial.aeval_algHom_apply (rename e)]
  congr 2
  rw [map_sum, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [← Polynomial.aeval_algHom_apply (rename e), rename_X, e.symm_apply_apply]

@[simp]
theorem isUnivariateSumComp_rename_equiv {σ τ R : Type*} [CommSemiring R] [Fintype σ] [Fintype τ]
    (e : σ ≃ τ) (P : MvPolynomial σ R) :
    IsUnivariateSumComp (rename e P) ↔ IsUnivariateSumComp P := by
  refine ⟨fun h ↦ ?_, isUnivariateSumComp_rename_of_equiv e⟩
  have hP : P = rename e.symm (rename e P) := by simp [rename_rename]
  exact hP ▸ isUnivariateSumComp_rename_of_equiv e.symm h

end IsUnivariateSumComp

end StructuralPredicates

end Papers.arxiv_2403_03732
