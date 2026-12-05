module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Agrim Dewan, Chandan Saha,
   Pulkit Sinha, "NP-hardness of testing equivalence to sparse polynomials and to
   constant-support polynomials", arXiv:2410.12251, https://arxiv.org/abs/2410.12251. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12251.Defs
public import Mathlib.Data.Nat.Choose.Multinomial
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Algebraic preliminaries for `arXiv:2410.12251` (Section 2: Observations 2.1–2.6)

This module proves Observations 2.1–2.6 from Section 2 (`Prem.tex`) together with shared orbit,
homogeneity, shift, and variable-disjointness lemmas used across Sections 3–6:

- **Observation 2.1 (`Prem.tex:12-14`)**: `degreeSet_linearSubst`,
  `degreeSet_eq_of_linEquivPoly`, `not_linEquivPoly_of_degreeSeparated`.
- **Observation 2.2 (`Prem.tex:15-17`)**: `polySparsity_add_of_degreeSeparated`,
  `polySparsity_add_of_varDegreeSeparated`, and finite-sum variants.
- **Observation 2.3 (`Prem.tex:18-20`)**: `polySparsity_add_of_linEquiv_degreeSeparated`.
- **Observation 2.4 (`Prem.tex:24-26`)**: `polySparsity_linearForm_pow_charZero`,
  `polySparsity_linearForm_pow_charP`, over arbitrary integral domains.
- **Observation 2.5 (`Prem.tex:27-29`)**: `polySparsity_linearForm_two_pow`,
  `polySparsity_linearForm_ge_two_pow`.
- **Observation 2.6 (`Prem.tex:31-34`)**: `polySparsity_affineForm_pow_ge_succ`,
  `polySparsity_affineForm_pow_ge`, `polySparsity_single_affine_pow`.
- Shared orbit lemmas: permutation/scaling invariance (`polySparsity_permScale`,
  `polySupport_permScale`), homogeneous translation elimination
  (`polySparsity_linearSubst_le_affineSubst_of_isHomogeneous`, Footnote 6), shift invariance of
  support (`polySupport_shift_eq`, Remark after Problem 1.4), and variable-disjoint products
  (`polySparsity_mul_of_disjoint_vars`, `polySupport_mul_of_disjoint_vars`).

The higher-order lower bounds (3-variable/2-variable gap bounds, Claim 2.1, and Claim 2.2) live in
`Papers.«arxiv-2410.12251».PrelimsBounds`.
-/

public section

namespace Papers.arxiv_2410_12251

open MvPolynomial Finset
open scoped Nat

/-! ### Degree separation, homogeneity, and linear equivalence (Observations 2.1–2.3) -/

section DegreeAndLinear

variable {σ τ R : Type*} [CommSemiring R]

private theorem exists_single_one_of_weight_eq_one {m : σ →₀ ℕ} (hm : Finsupp.weight 1 m = 1) :
    ∃ i, m = Finsupp.single i 1 := by
  classical
  have hsum_eq : (m.sum fun _ e => e) = 1 := by
    have hd : Finsupp.degree m = 1 := by rwa [Finsupp.degree_eq_weight_one]
    rwa [Finsupp.degree_apply] at hd
  have hne : m.support.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [Finsupp.sum, h] at hsum_eq
  obtain ⟨i, hi⟩ := hne
  have hmi : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi)
  have hsum : m i + ∑ j ∈ m.support.erase i, m j = 1 := by
    rw [Finset.add_sum_erase _ _ hi]
    exact hsum_eq
  have hmi_eq : m i = 1 := by omega
  have hrest : ∑ j ∈ m.support.erase i, m j = 0 := by omega
  refine ⟨i, Finsupp.ext fun j => ?_⟩
  rw [Finsupp.single_apply]
  split_ifs with hj
  · subst hj; exact hmi_eq
  · by_contra hmj
    have hj_mem : j ∈ m.support.erase i :=
      Finset.mem_erase.2 ⟨Ne.symm hj, Finsupp.mem_support_iff.2 hmj⟩
    have hle : m j ≤ ∑ k ∈ m.support.erase i, m k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj_mem
    have : 1 ≤ m j := Nat.pos_of_ne_zero hmj
    omega

/-- Every variable appearing in a linear form has a nonzero degree-1 coefficient. -/
theorem IsLinearForm.coeff_single_ne_zero {ℓ : MvPolynomial σ R}
    (hℓ : IsLinearForm ℓ) {i : σ} (hi : i ∈ ℓ.vars) :
    ℓ.coeff (Finsupp.single i 1) ≠ 0 := by
  classical
  obtain ⟨m, hm, him⟩ := (MvPolynomial.mem_vars_iff_mem_support i).1 hi
  obtain ⟨j, rfl⟩ := exists_single_one_of_weight_eq_one (hℓ (mem_support_iff.1 hm))
  have hij : i = j := by simpa [Finsupp.support_single] using him
  rw [hij]
  exact mem_support_iff.1 hm

/-- A linear form has degree `1` in every variable that appears in it. -/
theorem IsLinearForm.degreeOf_eq_one {ℓ : MvPolynomial σ R}
    (hℓ : IsLinearForm ℓ) {j : σ} (hj : j ∈ ℓ.vars) : ℓ.degreeOf j = 1 := by
  classical
  apply le_antisymm
  · refine degreeOf_le_iff.2 fun m hm => ?_
    obtain ⟨i, rfl⟩ := exists_single_one_of_weight_eq_one (hℓ (mem_support_iff.1 hm))
    simp only [Finsupp.single_apply]
    split_ifs <;> omega
  · have hmem : Finsupp.single j 1 ∈ ℓ.support :=
      mem_support_iff.2 (hℓ.coeff_single_ne_zero hj)
    simpa using monomial_le_degreeOf j hmem

/-- A linear form expands as the sum over its variables of its degree-1 monomials. -/
theorem IsLinearForm.eq_sum_vars {ℓ : MvPolynomial σ R} (hℓ : IsLinearForm ℓ) :
    ℓ = ∑ i ∈ ℓ.vars, C (ℓ.coeff (Finsupp.single i 1)) * X i := by
  classical
  conv_lhs => rw [ℓ.as_sum]
  have hsupp : ℓ.support = ℓ.vars.image (fun i => Finsupp.single i 1) := by
    ext m
    simp only [Finset.mem_image, MvPolynomial.mem_vars_iff_mem_support]
    constructor
    · intro hm
      obtain ⟨i, rfl⟩ := exists_single_one_of_weight_eq_one (hℓ (mem_support_iff.1 hm))
      exact ⟨i, ⟨Finsupp.single i 1, hm, by simp⟩, rfl⟩
    · rintro ⟨i, ⟨m', hm', him'⟩, rfl⟩
      obtain ⟨j, rfl⟩ := exists_single_one_of_weight_eq_one (hℓ (mem_support_iff.1 hm'))
      have hij : i = j := by
        simpa [Finsupp.support_single] using him'
      rwa [hij]
  rw [hsupp, Finset.sum_image]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [C_mul_X_eq_monomial]
  · intro i _ j _ hij
    have h1 := congrArg (fun f : σ →₀ ℕ => f i) hij
    simp only [Finsupp.single_eq_same, Finsupp.single_apply] at h1
    split_ifs at h1 with hji
    exact hji.symm

/-- For a linear form, sparsity equals the number of variables occurring in it. -/
theorem IsLinearForm.polySparsity_eq_card_vars {ℓ : MvPolynomial σ R}
    (hℓ : IsLinearForm ℓ) : polySparsity ℓ = ℓ.vars.card := by
  classical
  have hsupp : ℓ.support = ℓ.vars.image (fun i => Finsupp.single i 1) := by
    ext m
    simp only [Finset.mem_image, MvPolynomial.mem_vars_iff_mem_support]
    constructor
    · intro hm
      obtain ⟨i, rfl⟩ := exists_single_one_of_weight_eq_one (hℓ (mem_support_iff.1 hm))
      exact ⟨i, ⟨Finsupp.single i 1, hm, by simp⟩, rfl⟩
    · rintro ⟨i, ⟨m', hm', him'⟩, rfl⟩
      obtain ⟨j, rfl⟩ := exists_single_one_of_weight_eq_one (hℓ (mem_support_iff.1 hm'))
      have hij : i = j := by simpa [Finsupp.support_single] using him'
      rwa [hij]
  rw [polySparsity_eq_card_support, hsupp, Finset.card_image_of_injective]
  intro i j hij
  have h1 := congrArg (fun f : σ →₀ ℕ => f i) hij
  simp only [Finsupp.single_eq_same, Finsupp.single_apply] at h1
  split_ifs at h1 with hji
  exact hji.symm

/-- A sum of scaled variables is a linear form. -/
theorem isLinearForm_sum_C_mul_X (s : Finset σ) (c : σ → R) :
    IsLinearForm (∑ i ∈ s, C (c i) * X i) := by
  refine MvPolynomial.IsHomogeneous.sum s (fun i => C (c i) * X i) 1 fun i _ => ?_
  simpa [zero_add] using (isHomogeneous_C σ (c i)).mul (isHomogeneous_X R i)

/-- Every variable image under `linearSubst A` is a linear form. -/
theorem isLinearForm_linearSubst_X [Fintype τ] (A : Matrix σ τ R) (i : σ) :
    IsLinearForm (linearSubst A (X i)) := by
  simpa [linearSubst] using isLinearForm_sum_C_mul_X Finset.univ (fun j => A i j)

/-- Linear substitutions preserve homogeneity of any degree `d`. -/
theorem linearSubst_isHomogeneous [Fintype τ] (A : Matrix σ τ R) {f : MvPolynomial σ R} {d : ℕ}
    (hf : f.IsHomogeneous d) : (linearSubst A f).IsHomogeneous d := by
  classical
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
  rw [linearSubst, aeval_monomial, algebraMap_eq]
  have hdeg : (m.sum fun _ e => e) = d := by
    have hd : Finsupp.degree m = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact hf (mem_support_iff.1 hm)
    rwa [Finsupp.degree_apply] at hd
  have hprod : (m.prod fun i e => (∑ j, C (A i j) * X j) ^ e).IsHomogeneous d := by
    rw [Finsupp.prod, ← hdeg, Finsupp.sum]
    refine MvPolynomial.IsHomogeneous.prod m.support _ _ fun i _ => ?_
    simpa [mul_one] using
      MvPolynomial.IsHomogeneous.pow (isLinearForm_sum_C_mul_X Finset.univ (fun j => A i j)) (m i)
  simpa [zero_add] using (isHomogeneous_C _ (f.coeff m)).mul hprod

/-- Linear substitutions commute with `homogeneousComponent`. -/
theorem homogeneousComponent_linearSubst [Fintype τ] (A : Matrix σ τ R) (d : ℕ)
    (f : MvPolynomial σ R) :
    homogeneousComponent d (linearSubst A f) = linearSubst A (homogeneousComponent d f) := by
  classical
  have hdecomp : linearSubst A f =
      ∑ k ∈ Finset.range (f.totalDegree + 1), linearSubst A (homogeneousComponent k f) := by
    conv_lhs => rw [← sum_homogeneousComponent f]
    rw [map_sum]
  rw [hdecomp, map_sum]
  have hterm : ∀ k ∈ Finset.range (f.totalDegree + 1),
      homogeneousComponent d (linearSubst A (homogeneousComponent k f)) =
        if k = d then linearSubst A (homogeneousComponent k f) else 0 := by
    intro k _
    have hk : (linearSubst A (homogeneousComponent k f)).IsHomogeneous k :=
      linearSubst_isHomogeneous A (homogeneousComponent_isHomogeneous k f)
    split_ifs with hkd
    · subst hkd
      simpa using homogeneousComponent_of_mem (m := k) hk
    · exact homogeneousComponent_eq_zero' d _ fun m hm => by
        rw [Finsupp.degree_eq_weight_one]
        change Finsupp.weight 1 m ≠ d
        rw [hk (mem_support_iff.1 hm)]
        exact hkd
  rw [Finset.sum_congr rfl hterm]
  by_cases hd : d < f.totalDegree + 1
  · simp [Finset.mem_range.2 hd]
  · have hzero : homogeneousComponent d f = 0 :=
      homogeneousComponent_eq_zero d f (by omega)
    rw [hzero, map_zero, Finset.sum_eq_zero]
    intro k hk
    have hne : k ≠ d := by have := Finset.mem_range.1 hk; omega
    simp [hne]

/-- A degree `d` belongs to `degreeSet f` iff the degree-`d` homogeneous component of `f` is
nonzero. -/
theorem mem_degreeSet_iff {f : MvPolynomial σ R} {d : ℕ} :
    d ∈ degreeSet f ↔ homogeneousComponent d f ≠ 0 := by
  classical
  simp only [degreeSet_eq_image, Finset.mem_image, ne_eq, MvPolynomial.ext_iff,
    AddMonoidAlgebra.coeff_zero, coeff_homogeneousComponent]
  constructor
  · rintro ⟨m, hm, rfl⟩ hall
    have := hall m
    have hdeg : Finsupp.degree m = m.sum fun _ e => e := Finsupp.degree_apply m
    simp [hdeg, mem_support_iff.1 hm] at this
  · intro hne
    push Not at hne
    obtain ⟨m, hm⟩ := hne
    split_ifs at hm with hd
    · exact ⟨m, mem_support_iff.2 hm, (Finsupp.degree_apply m).symm.trans hd⟩
    · exact absurd rfl hm

/-- **Observation 2.2 (`Prem.tex:15-17`, `lem_deg_sep_sum`)**: sparsity adds for degree-separated
polynomials. -/
theorem polySparsity_add_of_degreeSeparated {f g : MvPolynomial σ R}
    (h : DegreeSeparated f g) :
    polySparsity (f + g) = polySparsity f + polySparsity g :=
  polySparsity_add_of_disjoint_support h.disjoint_support

/-- **Observation 2.2 (`Prem.tex:15-17`, `lem_deg_sep_sum`)**: sparsity adds for polynomials
degree separated with respect to some variable `x`. -/
theorem polySparsity_add_of_varDegreeSeparated {x : σ} {f g : MvPolynomial σ R}
    (h : VarDegreeSeparated x f g) :
    polySparsity (f + g) = polySparsity f + polySparsity g :=
  polySparsity_add_of_disjoint_support h.disjoint_support

/-- Sparsity adds over any finite sum of polynomials with pairwise disjoint supports. -/
theorem polySparsity_sum_of_pairwise_disjoint {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ R)
    (h : (s : Set ι).Pairwise fun i j => Disjoint (f i).support (f j).support) :
    polySparsity (∑ i ∈ s, f i) = ∑ i ∈ s, polySparsity (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hdisj : Disjoint (f a).support (∑ i ∈ s, f i).support := by
      rw [Finset.disjoint_left]
      intro m hma hms
      have hsub := MvPolynomial.support_sum (s := s) (f := f) hms
      rw [Finset.mem_biUnion] at hsub
      obtain ⟨b, hbs, hmb⟩ := hsub
      have hab : a ≠ b := fun heq => ha (heq ▸ hbs)
      exact Finset.disjoint_left.1
        (h (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hbs) hab) hma hmb
    rw [polySparsity_add_of_disjoint_support hdisj]
    exact congrArg (polySparsity (f a) + ·)
      (ih (h.mono (Finset.coe_subset.2 (Finset.subset_insert a s))))

/-- Support of a finite sum of polynomials with pairwise disjoint supports is the supremum of their
supports. -/
theorem polySupport_sum_of_pairwise_disjoint {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ R)
    (h : (s : Set ι).Pairwise fun i j => Disjoint (f i).support (f j).support) :
    polySupport (∑ i ∈ s, f i) = s.sup fun i => polySupport (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    have hdisj : Disjoint (f a).support (∑ i ∈ s, f i).support := by
      rw [Finset.disjoint_left]
      intro m hma hms
      have hsub := MvPolynomial.support_sum (s := s) (f := f) hms
      rw [Finset.mem_biUnion] at hsub
      obtain ⟨b, hbs, hmb⟩ := hsub
      have hab : a ≠ b := fun heq => ha (heq ▸ hbs)
      exact Finset.disjoint_left.1
        (h (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hbs) hab) hma hmb
    rw [polySupport_add_eq_max_of_disjoint hdisj,
      ih (h.mono (Finset.coe_subset.2 (Finset.subset_insert a s)))]

end DegreeAndLinear

section DegreeAndLinearRing

variable {τ R : Type*} [CommRing R]

/-- **Observation 2.1 (`Prem.tex:12-14`, `Lemma: equiv degrees same`)**: an invertible linear
substitution preserves the set of degrees of a polynomial. -/
theorem degreeSet_linearSubst [Fintype τ] [DecidableEq τ]
    {A : Matrix τ τ R} (hA : IsUnit A.det) (g : MvPolynomial τ R) :
    degreeSet (linearSubst A g) = degreeSet g := by
  ext d
  rw [mem_degreeSet_iff, mem_degreeSet_iff, homogeneousComponent_linearSubst]
  have hinj := linearSubst_injective hA
  exact ⟨fun h h0 => h (by rw [h0, map_zero]),
    fun h h0 => h (hinj (h0.trans (map_zero _).symm))⟩

/-- **Observation 2.1 (`Prem.tex:12-14`)**: linearly equivalent polynomials have the same set of
degrees. -/
theorem degreeSet_eq_of_linEquivPoly {n : ℕ}
    {f g : MvPolynomial (Fin n) R} (h : LinEquivPoly f g) :
    degreeSet f = degreeSet g := by
  obtain ⟨A, hA, rfl⟩ := h
  exact degreeSet_linearSubst hA g

/-- **Observation 2.1 (`Prem.tex:12-14`)**: if `f` and `g` are degree separated and at least one
is nonzero, then they are not linearly equivalent. -/
theorem not_linEquivPoly_of_degreeSeparated {n : ℕ}
    {f g : MvPolynomial (Fin n) R} (hsep : DegreeSeparated f g) (hne : f ≠ 0 ∨ g ≠ 0) :
    ¬ LinEquivPoly f g := by
  intro heq
  have hds := degreeSet_eq_of_linEquivPoly heq
  rw [degreeSeparated_iff_disjoint, hds, disjoint_self] at hsep
  have hg0 : g = 0 := by
    by_contra hg
    obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (MvPolynomial.support_eq_empty.not.2 hg)
    have : (m.sum fun _ e => e) ∈ degreeSet g := Finset.mem_image.2 ⟨m, hm, rfl⟩
    simp [hsep] at this
  have hf0 : f = 0 := by
    obtain ⟨A, _, rfl⟩ := heq
    rw [hg0, map_zero]
  rcases hne with h | h <;> exact h (by assumption)

/-- **Observation 2.3 (`Prem.tex:18-20`, `Lemma: equiv deg sep`)**: if `f` and `g` are degree
separated, `f₁ ~ f`, and `g₁ ~ g`, then
$\mathcal{S}(f_1 + g_1) = \mathcal{S}(f_1) + \mathcal{S}(g_1)$. -/
theorem polySparsity_add_of_linEquiv_degreeSeparated {n : ℕ}
    {f g f₁ g₁ : MvPolynomial (Fin n) R} (hsep : DegreeSeparated f g)
    (hf : LinEquivPoly f₁ f) (hg : LinEquivPoly g₁ g) :
    polySparsity (f₁ + g₁) = polySparsity f₁ + polySparsity g₁ := by
  apply polySparsity_add_of_degreeSeparated
  rw [degreeSeparated_iff_disjoint, degreeSet_eq_of_linEquivPoly hf,
    degreeSet_eq_of_linEquivPoly hg]
  exact hsep

end DegreeAndLinearRing

/-! ### Products, monomial scaling, permutation/scaling invariance, and homogeneous translations -/

section ProductAndInvariance

variable {σ τ R : Type*}

/-- Over an integral domain, if monomial addition `(m₁, m₂) ↦ m₁ + m₂` is injective on
`f.support × g.support`, then `(f * g).support` is the image of addition and
$\mathcal{S}(f \cdot g) = \mathcal{S}(f) \cdot \mathcal{S}(g)$. -/
theorem support_mul_of_injOn_add [CommRing R] [IsDomain R] [DecidableEq σ]
    {f g : MvPolynomial σ R}
    (hinj : Set.InjOn (fun p : (σ →₀ ℕ) × (σ →₀ ℕ) => p.1 + p.2)
      ((f.support ×ˢ g.support : Finset _) : Set _)) :
    (f * g).support = (f.support ×ˢ g.support).image (fun p => p.1 + p.2) := by
  classical
  ext m
  simp only [mem_support_iff, Finset.mem_image, Finset.mem_product]
  constructor
  · intro hm
    rw [MvPolynomial.coeff_mul] at hm
    obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have hfa : f.coeff a ≠ 0 := left_ne_zero_of_mul hne
    have hgb : g.coeff b ≠ 0 := right_ne_zero_of_mul hne
    exact ⟨(a, b), ⟨hfa, hgb⟩, Finset.mem_antidiagonal.1 hab⟩
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    rw [MvPolynomial.coeff_mul]
    have huniq : ∀ p ∈ Finset.antidiagonal (a + b),
        f.coeff p.1 * g.coeff p.2 ≠ 0 → p = (a, b) := by
      intro ⟨a', b'⟩ hp hne
      have ha' : a' ∈ f.support := mem_support_iff.2 (left_ne_zero_of_mul hne)
      have hb' : b' ∈ g.support := mem_support_iff.2 (right_ne_zero_of_mul hne)
      exact hinj (by simp [ha', hb']) (by simp [mem_support_iff.2 ha, mem_support_iff.2 hb])
        (Finset.mem_antidiagonal.1 hp)
    rw [Finset.sum_eq_single (a, b)]
    · exact mul_ne_zero ha hb
    · intro p hp hne
      by_contra h0
      exact hne (huniq p hp h0)
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.2 rfl) hnot

/-- Over an integral domain, if `(m₁, m₂) ↦ m₁ + m₂` is injective on `f.support × g.support`,
then $\mathcal{S}(f \cdot g) = \mathcal{S}(f) \cdot \mathcal{S}(g)$. -/
theorem polySparsity_mul_of_injOn_add [CommRing R] [IsDomain R]
    {f g : MvPolynomial σ R}
    (hinj : Set.InjOn (fun p : (σ →₀ ℕ) × (σ →₀ ℕ) => p.1 + p.2)
      ((f.support ×ˢ g.support : Finset _) : Set _)) :
    polySparsity (f * g) = polySparsity f * polySparsity g := by
  classical
  rw [polySparsity_eq_card_support, support_mul_of_injOn_add hinj, Finset.card_image_of_injOn hinj,
    Finset.card_product]
  rfl

/-- Over an integral domain, multiplying by a nonzero monomial preserves sparsity. -/
theorem polySparsity_monomial_mul [CommRing R] [IsDomain R] (m : σ →₀ ℕ) {c : R} (hc : c ≠ 0)
    (f : MvPolynomial σ R) :
    polySparsity (monomial m c * f) = polySparsity f := by
  classical
  have hinj : Set.InjOn (fun p : (σ →₀ ℕ) × (σ →₀ ℕ) => p.1 + p.2)
      (((monomial m c).support ×ˢ f.support : Finset _) : Set _) := by
    intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_product, MvPolynomial.support_monomial, hc,
      ↓reduceIte, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with ⟨rfl, _⟩
    rcases h₂ with ⟨rfl, _⟩
    exact Prod.ext rfl (add_left_cancel heq)
  rw [polySparsity_mul_of_injOn_add hinj, polySparsity_monomial_of_ne_zero m hc, one_mul]

/-- Over an integral domain, multiplying by a variable power `X v ^ d` preserves sparsity. -/
theorem polySparsity_X_pow_mul [CommRing R] [IsDomain R] (v : σ) (d : ℕ) (f : MvPolynomial σ R) :
    polySparsity (X v ^ d * f) = polySparsity f := by
  rw [MvPolynomial.X_pow_eq_monomial]
  exact polySparsity_monomial_mul _ one_ne_zero f

/-- Over an integral domain, two polynomials on disjoint variable sets satisfy
$\mathcal{S}(f \cdot g) = \mathcal{S}(f) \cdot \mathcal{S}(g)$. -/
theorem polySparsity_mul_of_disjoint_vars [CommRing R] [IsDomain R]
    {f g : MvPolynomial σ R} (hdisj : Disjoint f.vars g.vars) :
    polySparsity (f * g) = polySparsity f * polySparsity g := by
  classical
  refine polySparsity_mul_of_injOn_add ?_
  intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
  simp only [Finset.mem_coe, Finset.mem_product] at h₁ h₂
  have ha : a₁ = a₂ := Finsupp.ext fun v => by
    by_cases hv : v ∈ f.vars
    · have hb1 : b₁ v = 0 := by
        by_contra h0
        exact Finset.disjoint_left.1 hdisj hv
          ((MvPolynomial.mem_vars_iff_mem_support v).2 ⟨b₁, h₁.2, Finsupp.mem_support_iff.2 h0⟩)
      have hb2 : b₂ v = 0 := by
        by_contra h0
        exact Finset.disjoint_left.1 hdisj hv
          ((MvPolynomial.mem_vars_iff_mem_support v).2 ⟨b₂, h₂.2, Finsupp.mem_support_iff.2 h0⟩)
      have hv_eq := congrArg (fun m : σ →₀ ℕ => m v) heq
      simp only [Finsupp.add_apply, hb1, hb2, add_zero] at hv_eq
      exact hv_eq
    · have ha1 : a₁ v = 0 := by
        by_contra h0
        exact hv ((MvPolynomial.mem_vars_iff_mem_support v).2
          ⟨a₁, h₁.1, Finsupp.mem_support_iff.2 h0⟩)
      have ha2 : a₂ v = 0 := by
        by_contra h0
        exact hv ((MvPolynomial.mem_vars_iff_mem_support v).2
          ⟨a₂, h₂.1, Finsupp.mem_support_iff.2 h0⟩)
      rw [ha1, ha2]
  exact Prod.ext ha (add_left_cancel (ha ▸ heq))

/-- Over an integral domain, two nonzero polynomials on disjoint variable sets satisfy
$\mathrm{Supp}(f \cdot g) = \mathrm{Supp}(f) + \mathrm{Supp}(g)$. -/
theorem polySupport_mul_of_disjoint_vars [CommRing R] [IsDomain R]
    {f g : MvPolynomial σ R} (hf : f ≠ 0) (hg : g ≠ 0) (hdisj : Disjoint f.vars g.vars) :
    polySupport (f * g) = polySupport f + polySupport g := by
  classical
  have hinj : Set.InjOn (fun p : (σ →₀ ℕ) × (σ →₀ ℕ) => p.1 + p.2)
      ((f.support ×ˢ g.support : Finset _) : Set _) := by
    intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_product] at h₁ h₂
    have ha : a₁ = a₂ := Finsupp.ext fun v => by
      by_cases hv : v ∈ f.vars
      · have hb1 : b₁ v = 0 := by
          by_contra h0
          exact Finset.disjoint_left.1 hdisj hv
            ((MvPolynomial.mem_vars_iff_mem_support v).2 ⟨b₁, h₁.2, Finsupp.mem_support_iff.2 h0⟩)
        have hb2 : b₂ v = 0 := by
          by_contra h0
          exact Finset.disjoint_left.1 hdisj hv
            ((MvPolynomial.mem_vars_iff_mem_support v).2 ⟨b₂, h₂.2, Finsupp.mem_support_iff.2 h0⟩)
        have hv_eq := congrArg (fun m : σ →₀ ℕ => m v) heq
        simp only [Finsupp.add_apply, hb1, hb2, add_zero] at hv_eq
        exact hv_eq
      · have ha1 : a₁ v = 0 := by
          by_contra h0
          exact hv ((MvPolynomial.mem_vars_iff_mem_support v).2
            ⟨a₁, h₁.1, Finsupp.mem_support_iff.2 h0⟩)
        have ha2 : a₂ v = 0 := by
          by_contra h0
          exact hv ((MvPolynomial.mem_vars_iff_mem_support v).2
            ⟨a₂, h₂.1, Finsupp.mem_support_iff.2 h0⟩)
        rw [ha1, ha2]
    exact Prod.ext ha (add_left_cancel (ha ▸ heq))
  have hcard_add : ∀ a ∈ f.support, ∀ b ∈ g.support,
      monomialSupport (a + b) = monomialSupport a + monomialSupport b := by
    intro a ha b hb
    have hdab : Disjoint a.support b.support := by
      rw [Finset.disjoint_left]
      intro v hva hvb
      exact Finset.disjoint_left.1 hdisj
        ((MvPolynomial.mem_vars_iff_mem_support v).2 ⟨a, ha, hva⟩)
        ((MvPolynomial.mem_vars_iff_mem_support v).2 ⟨b, hb, hvb⟩)
    rw [monomialSupport_eq_card_support, Finsupp.support_add_eq hdab,
      Finset.card_union_of_disjoint hdab]
    rfl
  apply le_antisymm
  · rw [polySupport_le_iff, support_mul_of_injOn_add hinj]
    intro m hm
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
    rw [hcard_add a ha b hb]
    exact Nat.add_le_add (monomialSupport_le_polySupport ha) (monomialSupport_le_polySupport hb)
  · obtain ⟨a, ha, hfa⟩ : ∃ a ∈ f.support, polySupport f = monomialSupport a := by
      have hne : f.support.Nonempty := Finset.nonempty_iff_ne_empty.2
        (MvPolynomial.support_eq_empty.not.2 hf)
      obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup f.support hne monomialSupport
      exact ⟨a, ha, hmax⟩
    obtain ⟨b, hb, hgb⟩ : ∃ b ∈ g.support, polySupport g = monomialSupport b := by
      have hne : g.support.Nonempty := Finset.nonempty_iff_ne_empty.2
        (MvPolynomial.support_eq_empty.not.2 hg)
      obtain ⟨b, hb, hmax⟩ := Finset.exists_mem_eq_sup g.support hne monomialSupport
      exact ⟨b, hb, hmax⟩
    rw [hfa, hgb, ← hcard_add a ha b hb]
    refine monomialSupport_le_polySupport ?_
    rw [support_mul_of_injOn_add hinj]
    exact Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, rfl⟩

/-- A permutation and nonzero diagonal scaling matrix $M_{\pi, c}$ sending
$X_i \mapsto c_i X_{\pi(i)}$. -/
def permScaleMatrix [DecidableEq σ] (π : Equiv.Perm σ) (c : σ → R) [Zero R] :
    Matrix σ σ R :=
  Matrix.of fun i j => if j = π i then c i else 0

/-- The linear substitution of a permutation-and-scaling matrix sends each monomial `m` to a
nonzero scalar multiple of `m.mapDomain π`. -/
theorem linearSubst_permScaleMatrix_monomial [CommRing R] [Fintype σ] [DecidableEq σ]
    (π : Equiv.Perm σ) (c : σ → R) (m : σ →₀ ℕ) (a : R) :
    linearSubst (permScaleMatrix π c) (monomial m a) =
      monomial (m.mapDomain π) (a * m.prod fun i e => c i ^ e) := by
  have hX : ∀ i : σ, (∑ j, C (permScaleMatrix π c i j) * X j : MvPolynomial σ R) =
      C (c i) * X (π i) := by
    intro i
    simp only [permScaleMatrix, Matrix.of_apply]
    rw [Finset.sum_eq_single (π i)]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← mul_one a, ← C_mul_monomial, mul_one, map_mul, algHom_C, linearSubst, aeval_monomial,
    algebraMap_eq, map_one, one_mul]
  have hprod : (m.prod fun i e => (∑ j, C (permScaleMatrix π c i j) * X j) ^ e) =
      C (m.prod fun i e => c i ^ e) * monomial (m.mapDomain π) 1 := by
    simp_rw [hX]
    induction m using Finsupp.induction with
    | zero => simp
    | single_add i e m' hi he ih =>
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        Finsupp.mapDomain_add, Finsupp.mapDomain_single, ih]
      have hs1 : (Finsupp.single i e).prod (fun x k => (C (c x) * X (π x) : MvPolynomial σ R) ^ k) =
          (C (c i) * X (π i)) ^ e := Finsupp.prod_single_index (pow_zero _)
      have hs2 : (Finsupp.single i e).prod (fun x k => c x ^ k) = c i ^ e :=
        Finsupp.prod_single_index (pow_zero _)
      rw [hs1, hs2, mul_pow, ← map_pow, MvPolynomial.X_pow_eq_monomial]
      calc (C (c i ^ e) * monomial (Finsupp.single (π i) e) 1) *
              (C (m'.prod fun i e => c i ^ e) * monomial (m'.mapDomain π) 1)
          = (C (c i ^ e) * C (m'.prod fun i e => c i ^ e)) *
              (monomial (Finsupp.single (π i) e) 1 * monomial (m'.mapDomain π) 1) := by ring
        _ = C (c i ^ e * m'.prod fun i e => c i ^ e) *
              monomial (Finsupp.single (π i) e + m'.mapDomain π) 1 := by
            rw [← map_mul, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hprod, ← mul_assoc, ← map_mul, C_mul_monomial, mul_one]

/-- A permutation and nonzero diagonal scaling matrix is invertible. -/
theorem isUnit_det_permScaleMatrix [CommRing R] [Fintype σ] [DecidableEq σ]
    (π : Equiv.Perm σ) {c : σ → R} (hc : ∀ i, IsUnit (c i)) :
    IsUnit (permScaleMatrix π c).det := by
  let invM : Matrix σ σ R := permScaleMatrix π.symm (fun i => ↑(hc (π.symm i)).unit⁻¹)
  have hmul : permScaleMatrix π c * invM = 1 := by
    ext i j
    simp only [Matrix.mul_apply, permScaleMatrix, invM, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (π i)]
    · simp only [↓reduceIte, Equiv.symm_apply_apply]
      by_cases hij : i = j
      · subst hij
        simp
      · have hne : j ≠ i := Ne.symm hij
        simp [hij, hne]
    · intro k _ hk
      simp [hk]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hdet : (permScaleMatrix π c).det * invM.det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact IsUnit.of_mul_eq_one _ hdet

/-- Over an integral domain, a permutation and nonzero diagonal scaling preserves sparsity. -/
theorem polySparsity_permScaleMatrix [CommRing R] [IsDomain R] [Fintype σ] [DecidableEq σ]
    (π : Equiv.Perm σ) {c : σ → R} (hc : ∀ i, c i ≠ 0) (f : MvPolynomial σ R) :
    polySparsity (linearSubst (permScaleMatrix π c) f) = polySparsity f := by
  classical
  have hsupp : (linearSubst (permScaleMatrix π c) f).support =
      f.support.image (Finsupp.mapDomain π) := by
    have hcoeff : ∀ m, (linearSubst (permScaleMatrix π c) f).coeff (m.mapDomain π) =
        f.coeff m * m.prod fun i e => c i ^ e := by
      intro m
      conv_lhs => rw [f.as_sum, map_sum]
      simp_rw [linearSubst_permScaleMatrix_monomial, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single m]
      · simp
      · intro m' _ hne
        have hne' : m'.mapDomain π ≠ m.mapDomain π := fun heq =>
          hne (Finsupp.mapDomain_injective π.injective heq)
        simp [hne']
      · intro hnot
        have : f.coeff m = 0 := by rwa [mem_support_iff, not_not] at hnot
        simp [this]
    ext k
    simp only [mem_support_iff, Finset.mem_image]
    constructor
    · intro hk
      let m := k.mapDomain π.symm
      have hm : m.mapDomain π = k := by
        dsimp only [m]
        rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
      rw [← hm, hcoeff] at hk
      exact ⟨m, left_ne_zero_of_mul hk, hm⟩
    · rintro ⟨m, hm, rfl⟩
      rw [hcoeff]
      exact mul_ne_zero hm (Finsupp.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hc i))
  rw [polySparsity_eq_card_support, hsupp,
    Finset.card_image_of_injective _ (Finsupp.mapDomain_injective π.injective)]
  rfl

/-- Over an integral domain, a permutation and nonzero diagonal scaling preserves polynomial
support. -/
theorem polySupport_permScaleMatrix [CommRing R] [IsDomain R] [Fintype σ] [DecidableEq σ]
    (π : Equiv.Perm σ) {c : σ → R} (hc : ∀ i, c i ≠ 0) (f : MvPolynomial σ R) :
    polySupport (linearSubst (permScaleMatrix π c) f) = polySupport f := by
  classical
  have hsupp : (linearSubst (permScaleMatrix π c) f).support =
      f.support.image (Finsupp.mapDomain π) := by
    have hcoeff : ∀ m, (linearSubst (permScaleMatrix π c) f).coeff (m.mapDomain π) =
        f.coeff m * m.prod fun i e => c i ^ e := by
      intro m
      conv_lhs => rw [f.as_sum, map_sum]
      simp_rw [linearSubst_permScaleMatrix_monomial, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single m]
      · simp
      · intro m' _ hne
        have hne' : m'.mapDomain π ≠ m.mapDomain π := fun heq =>
          hne (Finsupp.mapDomain_injective π.injective heq)
        simp [hne']
      · intro hnot
        have : f.coeff m = 0 := by rwa [mem_support_iff, not_not] at hnot
        simp [this]
    ext k
    simp only [mem_support_iff, Finset.mem_image]
    constructor
    · intro hk
      let m := k.mapDomain π.symm
      have hm : m.mapDomain π = k := by
        dsimp only [m]
        rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
      rw [← hm, hcoeff] at hk
      exact ⟨m, left_ne_zero_of_mul hk, hm⟩
    · rintro ⟨m, hm, rfl⟩
      rw [hcoeff]
      exact mul_ne_zero hm (Finsupp.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hc i))
  rw [polySupport_eq_sup, hsupp, Finset.sup_image]
  refine Finset.sup_congr rfl fun m _ => ?_
  simp only [Function.comp_apply, monomialSupport_eq_card_support]
  have hms : (m.mapDomain π).support = m.support.image π := by
    ext j
    simp only [Finsupp.mem_support_iff, Finset.mem_image]
    constructor
    · intro hj
      refine ⟨π.symm j, ?_, π.apply_symm_apply j⟩
      rwa [← Finsupp.mapDomain_equiv_apply (f := π) m j]
    · rintro ⟨i, hi, rfl⟩
      rwa [Finsupp.mapDomain_equiv_apply (f := π) m (π i), π.symm_apply_apply]
  rw [hms, Finset.card_image_of_injective _ π.injective]

/-- Top homogeneous component of a product: if `p.totalDegree ≤ d₁` and `q.totalDegree ≤ d₂`,
then the degree-`(d₁ + d₂)` component of `p * q` is the product of the top components. -/
private theorem homogeneousComponent_add_mul_of_totalDegree_le [CommSemiring R]
    {p q : MvPolynomial σ R} {d₁ d₂ : ℕ}
    (hp : p.totalDegree ≤ d₁) (hq : q.totalDegree ≤ d₂) :
    homogeneousComponent (d₁ + d₂) (p * q) =
      homogeneousComponent d₁ p * homogeneousComponent d₂ q := by
  classical
  ext m
  rw [coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  split_ifs with hm
  · refine Finset.sum_congr rfl fun ⟨u, v⟩ huv => ?_
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    have hdeg : Finsupp.degree u + Finsupp.degree v = d₁ + d₂ := by
      rw [← map_add, Finset.mem_antidiagonal.1 huv, hm]
    by_cases hu : p.coeff u = 0
    · simp [hu]
    · by_cases hv : q.coeff v = 0
      · simp [hv]
      · have hu_le : Finsupp.degree u ≤ d₁ := by
          rw [Finsupp.degree_apply]
          exact (le_totalDegree (mem_support_iff.2 hu)).trans hp
        have hv_le : Finsupp.degree v ≤ d₂ := by
          rw [Finsupp.degree_apply]
          exact (le_totalDegree (mem_support_iff.2 hv)).trans hq
        have hu_eq : Finsupp.degree u = d₁ := by omega
        have hv_eq : Finsupp.degree v = d₂ := by omega
        simp [hu_eq, hv_eq]
  · symm
    refine Finset.sum_eq_zero fun ⟨u, v⟩ huv => ?_
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    split_ifs with hu hv
    · exfalso
      apply hm
      rw [← Finset.mem_antidiagonal.1 huv, map_add, hu, hv]
    · simp
    · simp
    · simp

private theorem homogeneousComponent_shift_X_pow [CommSemiring R] (b : σ → R) (i : σ) (e : ℕ) :
    homogeneousComponent e ((X i + C (b i) : MvPolynomial σ R) ^ e) = X i ^ e := by
  classical
  rw [add_pow, map_sum]
  rw [Finset.sum_eq_single e]
  · simp only [Nat.choose_self, Nat.sub_self, pow_zero, mul_one, Nat.cast_one]
    have hX : ((X i : MvPolynomial σ R) ^ e).IsHomogeneous e := by
      simpa [mul_one] using (isHomogeneous_X R i).pow e
    simpa using homogeneousComponent_of_mem (m := e) hX
  · intro k hk hne
    have hlt : k < e := Nat.lt_of_le_of_ne (Finset.mem_range_succ_iff.1 hk) hne
    have hhom : ((X i : MvPolynomial σ R) ^ k * C (b i) ^ (e - k) *
        (e.choose k : MvPolynomial σ R)).IsHomogeneous k := by
      have h1 : ((X i : MvPolynomial σ R) ^ k).IsHomogeneous k := by
        simpa [mul_one] using (isHomogeneous_X R i).pow k
      have h2 : (C (b i) ^ (e - k) * (e.choose k : MvPolynomial σ R)).IsHomogeneous 0 := by
        rw [← map_pow, ← map_natCast C, ← map_mul]
        exact isHomogeneous_C _ _
      simpa [mul_assoc, add_zero] using h1.mul h2
    exact homogeneousComponent_eq_zero' e _ fun m hm => by
      rw [Finsupp.degree_eq_weight_one]
      change Finsupp.weight 1 m ≠ e
      rw [hhom (mem_support_iff.1 hm)]
      exact hlt.ne
  · intro hnot
    exact absurd (Finset.self_mem_range_succ e) hnot

private theorem totalDegree_shift_X_pow_le [CommSemiring R] (b : σ → R) (i : σ) (e : ℕ) :
    ((X i + C (b i) : MvPolynomial σ R) ^ e).totalDegree ≤ e := by
  refine (totalDegree_pow _ _).trans ?_
  have h1 : (X i + C (b i) : MvPolynomial σ R).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le (totalDegree_X_le i) (by simp))
  exact (Nat.mul_le_mul_left e h1).trans_eq (mul_one e)

/-- **Footnote 6 generalization (`ETSparse_NPhard.tex:2`)**: for a homogeneous polynomial `f` of
degree `D`, the degree-`D` homogeneous component of `f(Ax + b)` is `f(Ax)`. -/
theorem homogeneousComponent_affineSubst_of_isHomogeneous [CommSemiring R] [Fintype τ]
    {f : MvPolynomial σ R} {D : ℕ} (hf : f.IsHomogeneous D)
    (A : Matrix σ τ R) (b : σ → R) :
    homogeneousComponent D (affineSubst A b f) = linearSubst A f := by
  classical
  rw [affineSubst_eq_linearSubst_shift, homogeneousComponent_linearSubst]
  congr 1
  conv_lhs => rw [f.as_sum, map_sum, map_sum]
  conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : (m.sum fun _ e => e) = D := by
    have hd : Finsupp.degree m = D := by
      rw [Finsupp.degree_eq_weight_one]
      exact hf (mem_support_iff.1 hm)
    rwa [Finsupp.degree_apply] at hd
  rw [← hdeg, shift, aeval_monomial, algebraMap_eq]
  have hprod : homogeneousComponent (m.sum fun _ e => e)
      (m.prod fun i e => (X i + C (b i) : MvPolynomial σ R) ^ e) = monomial m 1 := by
    rw [Finsupp.prod, Finsupp.sum]
    have hsub : ∀ s : Finset σ,
        homogeneousComponent (∑ i ∈ s, m i)
          (∏ i ∈ s, (X i + C (b i) : MvPolynomial σ R) ^ m i) =
        ∏ i ∈ s, (X i : MvPolynomial σ R) ^ m i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
        have htot : (∏ i ∈ s, (X i + C (b i) : MvPolynomial σ R) ^ m i).totalDegree ≤
            ∑ i ∈ s, m i :=
          (totalDegree_finsetProd _ _).trans
            (Finset.sum_le_sum fun i _ => totalDegree_shift_X_pow_le b i (m i))
        rw [homogeneousComponent_add_mul_of_totalDegree_le
          (totalDegree_shift_X_pow_le b a (m a)) htot,
          homogeneousComponent_shift_X_pow, ih]
    rw [hsub m.support]
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
  rw [MvPolynomial.homogeneousComponent_C_mul, hprod, C_mul_monomial, mul_one]

/-- For a homogeneous polynomial `f`, translations cannot decrease sparsity:
$\mathcal{S}(f(A\mathbf{x})) \le \mathcal{S}(f(A\mathbf{x} + \mathbf{b}))$. -/
theorem polySparsity_linearSubst_le_affineSubst_of_isHomogeneous [CommSemiring R] [Fintype τ]
    {f : MvPolynomial σ R} {D : ℕ} (hf : f.IsHomogeneous D)
    (A : Matrix σ τ R) (b : σ → R) :
    polySparsity (linearSubst A f) ≤ polySparsity (affineSubst A b f) := by
  rw [← homogeneousComponent_affineSubst_of_isHomogeneous hf A b]
  refine Finset.card_le_card fun m hm => ?_
  rw [mem_support_iff, coeff_homogeneousComponent] at hm
  split_ifs at hm with hd
  · exact mem_support_iff.2 hm
  · exact absurd rfl hm

/-- **Remark after Problem 1.4 (`Results.tex:77`)**: shifting variables does not change the
support of a polynomial:
$\mathrm{Supp}(f(\mathbf{x} + \mathbf{b})) = \mathrm{Supp}(f(\mathbf{x}))$. -/
theorem polySupport_shift_eq [CommRing R] (b : σ → R) (f : MvPolynomial σ R) :
    polySupport (shift b f) = polySupport f := by
  have hle : ∀ (v : σ → R) (p : MvPolynomial σ R), polySupport (shift v p) ≤ polySupport p := by
    classical
    intro v p
    rw [polySupport_le_iff]
    intro m hm
    have hp : shift v p = ∑ m' ∈ p.support,
        C (p.coeff m') * m'.prod fun i e => (X i + C (v i) : MvPolynomial σ R) ^ e := by
      rw [shift, aeval_def, eval₂_eq]
      rfl
    rw [hp] at hm
    obtain ⟨m', hm', hmm'⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm)
    have hsub : m.support ⊆ m'.support := by
      intro x hx
      by_contra hnot
      have hdeg0 : (C (p.coeff m') * m'.prod fun i e =>
          (X i + C (v i) : MvPolynomial σ R) ^ e).degreeOf x = 0 := by
        refine Nat.le_zero.1 ((degreeOf_mul_le x _ _).trans ?_)
        rw [degreeOf_C, zero_add]
        refine (degreeOf_prod_le x _ _).trans ?_
        rw [Finset.sum_eq_zero]
        intro i hi
        have hix : i ≠ x := fun h => hnot (h ▸ hi)
        refine Nat.le_zero.1 ((degreeOf_pow_le x _ _).trans ?_)
        have h1 : degreeOf x (X i + C (v i) : MvPolynomial σ R) ≤ 0 :=
          (degreeOf_add_le x _ _).trans (max_le
            (by rw [degreeOf_X_of_ne hix.symm]) (by rw [degreeOf_C]))
        rw [Nat.le_zero.1 h1, mul_zero]
      have hmx : m x ≤ 0 := (monomial_le_degreeOf x hmm').trans_eq hdeg0
      exact (Finsupp.mem_support_iff.1 hx) (Nat.le_zero.1 hmx)
    exact (Finset.card_le_card hsub).trans (monomialSupport_le_polySupport hm')
  exact le_antisymm (hle b f) (by simpa [shift_neg_shift] using hle (fun i => -b i) (shift b f))

end ProductAndInvariance

/-! ### Powers of linear and affine forms (Observations 2.4–2.6) -/

section LinearAndAffinePowers

variable {σ R : Type*}

/-- Multinomial coefficient formula for the `m`-th coefficient of `(∑ i ∈ s, C (c i) * X i) ^ d`. -/
theorem coeff_sum_C_mul_X_pow [CommSemiring R] [DecidableEq σ] (s : Finset σ) (c : σ → R)
    (d : ℕ) (m : σ →₀ ℕ) :
    ((∑ i ∈ s, C (c i) * X i) ^ d).coeff m =
      if m ∈ s.finsuppAntidiag d then
        (Nat.multinomial s m : R) * ∏ i ∈ s, c i ^ m i
      else 0 := by
  classical
  rw [Finset.sum_pow_eq_sum_piAntidiag, MvPolynomial.coeff_sum]
  have hterm : ∀ k ∈ s.piAntidiag d,
      ((Nat.multinomial s k : MvPolynomial σ R) * ∏ i ∈ s, (C (c i) * X i) ^ k i).coeff m =
        if (∀ j, k j = m j) then (Nat.multinomial s k : R) * ∏ i ∈ s, c i ^ k i else 0 := by
    intro k hk
    have hk_out : ∀ j, j ∉ s → k j = 0 := fun j hj => by
      by_contra h0
      exact hj ((Finset.mem_piAntidiag.1 hk).2 j h0)
    have hprod : (∏ i ∈ s, (C (c i) * X i : MvPolynomial σ R) ^ k i) =
        monomial (∑ i ∈ s, Finsupp.single i (k i)) (∏ i ∈ s, c i ^ k i) := by
      simp_rw [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
        MvPolynomial.X_pow_eq_monomial]
      have hmp : ∀ t : Finset σ, (∏ i ∈ t, (monomial (Finsupp.single i (k i)) (1 : R))) =
          monomial (∑ i ∈ t, Finsupp.single i (k i)) 1 := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | insert a s' ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
            MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hmp s, C_mul_monomial, mul_one]
    rw [hprod, ← map_natCast C, C_mul_monomial, MvPolynomial.coeff_monomial]
    have heq : (∑ i ∈ s, Finsupp.single i (k i) = m) ↔ (∀ j, k j = m j) := by
      have hsum_apply : ∀ (t : Finset σ) (j : σ),
          (∑ i ∈ t, Finsupp.single i (k i)) j = if j ∈ t then k j else 0 := by
        intro t j
        induction t using Finset.induction_on with
        | empty => simp
        | insert a s' ha ih =>
          rw [Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply, ih]
          by_cases hja : j = a
          · subst hja; simp [ha]
          · simp [hja, Ne.symm hja]
      rw [Finsupp.ext_iff]
      refine forall_congr' fun j => ?_
      rw [hsum_apply s j]
      split_ifs with hj
      · rfl
      · rw [hk_out j hj]
    split_ifs <;> first | rfl | exact absurd (heq.1 ‹_›) ‹_› | exact absurd (heq.2 ‹_›) ‹_›
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hm
  · have hm_pi : (m : σ → ℕ) ∈ s.piAntidiag d := by
      rw [Finset.mem_piAntidiag]
      obtain ⟨hsum, hsupp⟩ := Finset.mem_finsuppAntidiag.1 hm
      exact ⟨hsum, fun i hi => hsupp (Finsupp.mem_support_iff.2 hi)⟩
    rw [Finset.sum_eq_single (m : σ → ℕ)]
    · simp
    · intro k _ hne
      have hnot : ¬ ∀ j, k j = m j := fun hall => hne (funext hall)
      simp [hnot]
    · intro hnot
      exact absurd hm_pi hnot
  · refine Finset.sum_eq_zero fun k hk => ?_
    have hnot : ¬ ∀ j, k j = m j := by
      intro hall
      apply hm
      rw [Finset.mem_finsuppAntidiag]
      obtain ⟨hsum, hout⟩ := Finset.mem_piAntidiag.1 hk
      refine ⟨?_, ?_⟩
      · rw [← hsum]
        exact Finset.sum_congr rfl fun i _ => (hall i).symm
      · intro i hi
        exact hout i (by rw [hall i]; exact Finsupp.mem_support_iff.1 hi)
    simp [hnot]

private theorem support_sum_C_mul_X_pow_of_multinomial_ne_zero [CommRing R] [IsDomain R]
    [DecidableEq σ] {s : Finset σ} {c : σ → R} (hc : ∀ i ∈ s, c i ≠ 0) {d : ℕ}
    (hmult : ∀ m ∈ s.finsuppAntidiag d, (Nat.multinomial s m : R) ≠ 0) :
    ((∑ i ∈ s, C (c i) * X i) ^ d).support = s.finsuppAntidiag d := by
  ext m
  rw [mem_support_iff, coeff_sum_C_mul_X_pow]
  split_ifs with hm
  · exact iff_of_true (mul_ne_zero (hmult m hm)
      (Finset.prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ (hc i hi))) hm
  · simp [hm]

private theorem card_finsuppAntidiag_choose [DecidableEq σ] {s : Finset σ} (hs : 0 < s.card)
    (d : ℕ) : (s.finsuppAntidiag d).card = (d + s.card - 1).choose (s.card - 1) := by
  rw [Finset.card_finsuppAntidiag_nat_eq_choose]
  have hle : d ≤ s.card + d - 1 := by omega
  rw [← Nat.choose_symm hle]
  congr 1 <;> omega

/-- **Observation 2.4 (`Prem.tex:24-26`, characteristic 0)**: over an integral domain of
characteristic 0, if `ℓ` is a linear form in `m ≥ 1` variables, then
$\mathcal{S}(\ell^d) = \binom{d + m - 1}{m - 1}$. -/
theorem polySparsity_linearForm_pow_charZero [CommRing R] [IsDomain R] [CharZero R]
    {ℓ : MvPolynomial σ R} (hℓ : IsLinearForm ℓ) (hpos : 0 < ℓ.vars.card)
    (d : ℕ) :
    polySparsity (ℓ ^ d) = (d + ℓ.vars.card - 1).choose (ℓ.vars.card - 1) := by
  classical
  conv_lhs => rw [hℓ.eq_sum_vars]
  rw [polySparsity_eq_card_support, support_sum_C_mul_X_pow_of_multinomial_ne_zero]
  · exact card_finsuppAntidiag_choose hpos d
  · intro i hi
    exact hℓ.coeff_single_ne_zero hi
  · intro m _
    exact Nat.cast_ne_zero.2 (Nat.multinomial_pos _ _).ne'

/-- Over an integral domain of prime characteristic `p`, if `d < p` and `ℓ` is a linear form in
`m ≥ 1` variables, then $\mathcal{S}(\ell^d) = \binom{d + m - 1}{m - 1}$. -/
theorem polySparsity_linearForm_pow_lt_charP [CommRing R] [IsDomain R] {p : ℕ} [CharP R p]
    [Fact p.Prime] {ℓ : MvPolynomial σ R} (hℓ : IsLinearForm ℓ)
    (hpos : 0 < ℓ.vars.card) {d : ℕ} (hd : d < p) :
    polySparsity (ℓ ^ d) = (d + ℓ.vars.card - 1).choose (ℓ.vars.card - 1) := by
  classical
  have hp : p.Prime := Fact.out
  conv_lhs => rw [hℓ.eq_sum_vars]
  rw [polySparsity_eq_card_support, support_sum_C_mul_X_pow_of_multinomial_ne_zero]
  · exact card_finsuppAntidiag_choose hpos d
  · intro i hi
    exact hℓ.coeff_single_ne_zero hi
  · intro m hm
    rw [ne_eq, CharP.cast_eq_zero_iff R p]
    intro hdvd
    have hspec : (∏ i ∈ ℓ.vars, (m i)!) * Nat.multinomial ℓ.vars m = d ! := by
      have hsum : ∑ i ∈ ℓ.vars, m i = d := (Finset.mem_finsuppAntidiag.1 hm).1
      simpa [hsum] using Nat.multinomial_spec ℓ.vars m
    have hdvd_fac : p ∣ d ! := by
      rw [← hspec]
      exact dvd_mul_of_dvd_right hdvd _
    exact absurd (hp.dvd_factorial.1 hdvd_fac) (by omega)

private theorem sum_pow_charP [CommSemiring R] {p : ℕ} [CharP R p] [Fact p.Prime] {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    simp [zero_pow hp]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]

private theorem polySparsity_expand_pow [CommRing R] {p : ℕ} (hp : 0 < p)
    (f : MvPolynomial σ R) :
    polySparsity (aeval (fun i => (X i : MvPolynomial σ R) ^ p) f) = polySparsity f := by
  classical
  have hinj : Function.Injective (fun m : σ →₀ ℕ => p • m) := by
    intro m₁ m₂ h
    ext i
    have hi := congrArg (fun m : σ →₀ ℕ => m i) h
    simp only [Finsupp.smul_apply, smul_eq_mul] at hi
    exact Nat.eq_of_mul_eq_mul_left hp hi
  have hmon : ∀ m : σ →₀ ℕ, ∀ a : R,
      aeval (fun i => (X i : MvPolynomial σ R) ^ p) (monomial m a) = monomial (p • m) a := by
    intro m a
    rw [aeval_monomial, algebraMap_eq, ← mul_one a, ← C_mul_monomial, mul_one]
    congr 1
    induction m using Finsupp.induction with
    | zero => simp
    | single_add i e m' hi he ih =>
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      have hs1 : (Finsupp.single i e).prod (fun x k => ((X x : MvPolynomial σ R) ^ p) ^ k) =
          (X i ^ p) ^ e := Finsupp.prod_single_index (pow_zero _)
      rw [hs1, smul_add, Finsupp.smul_single, smul_eq_mul,
        ← pow_mul, ih, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
        mul_comm p e]
  have hsupp : (aeval (fun i => (X i : MvPolynomial σ R) ^ p) f).support =
      f.support.image (fun m => p • m) := by
    have hcoeff : ∀ m, (aeval (fun i => (X i : MvPolynomial σ R) ^ p) f).coeff (p • m) =
        f.coeff m := by
      intro m
      conv_lhs => rw [f.as_sum, map_sum]
      simp_rw [hmon, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single m]
      · simp
      · intro m' _ hne
        have hne' : p • m' ≠ p • m := fun h => hne (hinj h)
        simp [hne']
      · intro hnot
        have : f.coeff m = 0 := by rwa [mem_support_iff, not_not] at hnot
        simp [this]
    ext k
    simp only [mem_support_iff, Finset.mem_image]
    constructor
    · intro hk
      conv_lhs at hk => rw [f.as_sum, map_sum]
      simp_rw [hmon] at hk
      rw [MvPolynomial.coeff_sum] at hk
      obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
      rw [MvPolynomial.coeff_monomial] at hne
      split_ifs at hne with hmk
      · exact ⟨m, mem_support_iff.1 hm, hmk⟩
      · exact absurd rfl hne
    · rintro ⟨m, hm, rfl⟩
      rwa [hcoeff]
  rw [polySparsity_eq_card_support, hsupp, Finset.card_image_of_injective _ hinj]
  rfl

private theorem polySparsity_sum_C_mul_X_pow_charP [CommRing R] [IsDomain R] {p : ℕ} [CharP R p]
    [Fact p.Prime] (s : Finset σ) (hs : 0 < s.card) (k : ℕ) :
    ∀ (c : σ → R) (_ : ∀ i ∈ s, c i ≠ 0) (d : ℕ) (_ : d < p ^ k),
      polySparsity ((∑ i ∈ s, C (c i) * X i) ^ d) =
        ∏ i ∈ Finset.range k, (((d / p ^ i) % p) + s.card - 1).choose (s.card - 1) := by
  classical
  have hp : p.Prime := Fact.out
  induction k with
  | zero =>
    intro c _ d hd
    have hd0 : d = 0 := by simpa using hd
    subst hd0
    simp [polySparsity_one]
  | succ k ih =>
    intro c hc d hd
    have hsplit : d = d % p + p * (d / p) := (Nat.mod_add_div d p).symm
    have hdp_lt : d / p < p ^ k := by
      rw [Nat.div_lt_iff_lt_mul hp.pos, ← pow_succ]
      exact hd
    let P := (∑ i ∈ s, C (c i) * X i) ^ (d % p)
    let Q₀ := (∑ i ∈ s, C (c i ^ p) * X i) ^ (d / p)
    let Q := aeval (fun i => (X i : MvPolynomial σ R) ^ p) Q₀
    have hPQ : (∑ i ∈ s, C (c i) * X i) ^ d = P * Q := by
      conv_lhs => rw [hsplit, pow_add, pow_mul]
      congr 1
      rw [sum_pow_charP]
      have hQ : aeval (fun i => (X i : MvPolynomial σ R) ^ p) (∑ i ∈ s, C (c i ^ p) * X i) =
          ∑ i ∈ s, (C (c i) * X i) ^ p := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, aeval_C, algebraMap_eq, aeval_X, mul_pow, ← map_pow]
      rw [← hQ, ← map_pow]
    have hinj : Set.InjOn (fun t : (σ →₀ ℕ) × (σ →₀ ℕ) => t.1 + t.2)
        ((P.support ×ˢ Q.support : Finset _) : Set _) := by
      have hP_lt : ∀ m ∈ P.support, ∀ j, m j < p := by
        intro m hm j
        have htot : (m.sum fun _ e => e) ≤ d % p := by
          have h1 : (∑ i ∈ s, C (c i) * X i : MvPolynomial σ R).totalDegree ≤ 1 := by
            refine totalDegree_finsetSum_le fun i _ => ?_
            rw [C_mul_X_eq_monomial]
            exact (totalDegree_monomial_le _ _).trans (by simp)
          exact (le_totalDegree hm).trans
            ((totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ h1).trans_eq (mul_one _)))
        have hmj : m j ≤ m.sum fun _ e => e := by
          by_cases hj : j ∈ m.support
          · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
          · simp [Finsupp.notMem_support_iff.1 hj]
        exact (hmj.trans htot).trans_lt (Nat.mod_lt d hp.pos)
      have hQ_dvd : ∀ m ∈ Q.support, ∀ j, p ∣ m j := by
        intro m hm j
        have hmon : ∀ u : σ →₀ ℕ, ∀ a : R,
            aeval (fun i => (X i : MvPolynomial σ R) ^ p) (monomial u a) = monomial (p • u) a := by
          intro u a
          rw [aeval_monomial, algebraMap_eq, ← mul_one a, ← C_mul_monomial, mul_one]
          congr 1
          induction u using Finsupp.induction with
          | zero => simp
          | single_add i e u' hi he ihu =>
            rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
            have hs1 : (Finsupp.single i e).prod (fun x k => ((X x : MvPolynomial σ R) ^ p) ^ k) =
                (X i ^ p) ^ e := Finsupp.prod_single_index (pow_zero _)
            rw [hs1, smul_add, Finsupp.smul_single, smul_eq_mul, ← pow_mul, ihu,
              MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
              mul_comm p e]
        have hmem := mem_support_iff.1 hm
        dsimp only [Q] at hmem
        conv_lhs at hmem => rw [Q₀.as_sum, map_sum]
        simp_rw [hmon] at hmem
        rw [MvPolynomial.coeff_sum] at hmem
        obtain ⟨u, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmem
        rw [MvPolynomial.coeff_monomial] at hne
        split_ifs at hne with hu
        · rw [← hu, Finsupp.smul_apply, smul_eq_mul]
          exact dvd_mul_right p (u j)
        · exact absurd rfl hne
      intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      simp only [Finset.mem_coe, Finset.mem_product] at h₁ h₂
      have ha : a₁ = a₂ := Finsupp.ext fun j => by
        have h1 := hP_lt a₁ h₁.1 j
        have h2 := hP_lt a₂ h₂.1 j
        obtain ⟨q₁, hq₁⟩ := hQ_dvd b₁ h₁.2 j
        obtain ⟨q₂, hq₂⟩ := hQ_dvd b₂ h₂.2 j
        have hv := congrArg (fun m : σ →₀ ℕ => m j) heq
        simp only [Finsupp.add_apply, hq₁, hq₂] at hv
        have hmod := congrArg (· % p) hv
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
        exact hmod
      exact Prod.ext ha (add_left_cancel (ha ▸ heq))
    rw [hPQ, polySparsity_mul_of_injOn_add hinj]
    have hP_card : polySparsity P = ((d % p) + s.card - 1).choose (s.card - 1) := by
      rw [polySparsity_eq_card_support, support_sum_C_mul_X_pow_of_multinomial_ne_zero hc]
      · exact card_finsuppAntidiag_choose hs (d % p)
      · intro m hm
        rw [ne_eq, CharP.cast_eq_zero_iff R p]
        intro hdvd
        have hspec : (∏ i ∈ s, (m i)!) * Nat.multinomial s m = (d % p)! := by
          have hsum : ∑ i ∈ s, m i = d % p := (Finset.mem_finsuppAntidiag.1 hm).1
          simpa [hsum] using Nat.multinomial_spec s m
        have hdvd_fac : p ∣ (d % p)! := by
          rw [← hspec]; exact dvd_mul_of_dvd_right hdvd _
        exact absurd (hp.dvd_factorial.1 hdvd_fac) (not_le.2 (Nat.mod_lt d hp.pos))
    have hQ_card : polySparsity Q =
        ∏ i ∈ Finset.range k, (((d / p / p ^ i) % p) + s.card - 1).choose (s.card - 1) := by
      rw [polySparsity_expand_pow hp.pos]
      exact ih (fun i => c i ^ p) (fun i hi => pow_ne_zero p (hc i hi)) (d / p) hdp_lt
    rw [hP_card, hQ_card, Finset.prod_range_succ']
    simp only [pow_zero, Nat.div_one, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Nat.div_div_eq_div_mul, pow_succ']

/-- **Observation 2.4 (`Prem.tex:24-26`, finite characteristic)**: over an integral domain of prime
characteristic `p`, if `ℓ` is a linear form in `m ≥ 1` variables and `d < p ^ k`, then
$\mathcal{S}(\ell^d) = \prod_{i=0}^{k-1} \binom{e_i + m - 1}{m - 1}$ where
$e_i = \lfloor d / p^i \rfloor \bmod p$. -/
theorem polySparsity_linearForm_pow_charP [CommRing R] [IsDomain R] {p : ℕ} [CharP R p]
    [Fact p.Prime] {ℓ : MvPolynomial σ R} (hℓ : IsLinearForm ℓ)
    (hpos : 0 < ℓ.vars.card) {d k : ℕ} (hd : d < p ^ k) :
    polySparsity (ℓ ^ d) =
      ∏ i ∈ Finset.range k, (((d / p ^ i) % p) + ℓ.vars.card - 1).choose (ℓ.vars.card - 1) := by
  conv_lhs => rw [hℓ.eq_sum_vars]
  exact polySparsity_sum_C_mul_X_pow_charP ℓ.vars hpos k _ (fun i hi => hℓ.coeff_single_ne_zero hi)
    d hd

/-- Predicate packaging the characteristic-and-degree condition of Observations 2.5 and 2.6:
either `CharZero R`, or `CharP R p` (`p` prime) with `d < p` or `d = p ^ k - 1`. -/
@[expose] def GoodBinomDeg (R : Type*) [CommRing R] (d : ℕ) : Prop :=
  CharZero R ∨ ∃ p : ℕ, CharP R p ∧ p.Prime ∧ (d < p ∨ ∃ k : ℕ, d = p ^ k - 1)

/-- In prime characteristic `p`, every base-`p` digit of `p ^ k - 1` below position `k` equals
`p - 1`. -/
theorem digit_pow_sub_one {p : ℕ} (hp : 1 < p) {k i : ℕ} (hi : i < k) :
    ((p ^ k - 1) / p ^ i) % p = p - 1 := by
  have hp0 : 0 < p := by omega
  have hpi : 0 < p ^ i := pow_pos hp0 i
  have hdiv : (p ^ k - 1) / p ^ i = p ^ (k - i) - 1 := by
    have hk : k = i + (k - i) := (Nat.add_sub_cancel' hi.le).symm
    have hpos_diff : 1 ≤ p ^ (k - i) := Nat.one_le_pow _ _ hp0
    have h1 : p ^ k - 1 = (p ^ i - 1) + (p ^ (k - i) - 1) * p ^ i := by
      have : p ^ k = p ^ (k - i) * p ^ i := by
        conv_lhs => rw [hk, pow_add, mul_comm]
      rw [this, Nat.sub_mul, one_mul]
      have hle : p ^ i ≤ p ^ (k - i) * p ^ i := Nat.le_mul_of_pos_left _ hpos_diff
      omega
    rw [h1, Nat.add_mul_div_right _ _ hpi, Nat.div_eq_of_lt (by omega : p ^ i - 1 < p ^ i),
      zero_add]
  rw [hdiv]
  have hki : 1 ≤ k - i := by omega
  have hpow : p ^ (k - i) = p * p ^ (k - i - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hki, pow_succ, mul_comm]
  have h2 : p ^ (k - i) - 1 = p * (p ^ (k - i - 1) - 1) + (p - 1) := by
    have hle : 1 ≤ p ^ (k - i - 1) := Nat.one_le_pow _ _ hp0
    rw [hpow, Nat.mul_sub, mul_one]
    have : p ≤ p * p ^ (k - i - 1) := Nat.le_mul_of_pos_right _ hle
    omega
  rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- Every binomial coefficient `d.choose i` (`i ≤ d`) is nonzero in `R` under `GoodBinomDeg R d`. -/
theorem natCast_choose_ne_zero_of_goodBinomDeg [CommRing R] {d : ℕ} (hd : GoodBinomDeg R d)
    {i : ℕ} (hi : i ≤ d) : (d.choose i : R) ≠ 0 := by
  rcases hd with h0 | ⟨p, hcp, hp, hdp | ⟨k, rfl⟩⟩
  · exact Nat.cast_ne_zero.2 (Nat.choose_pos hi).ne'
  · have : CharP R p := hcp
    rw [ne_eq, CharP.cast_eq_zero_iff R p]
    intro hdvd
    have hfac : i ! * (d - i)! * d.choose i = d ! := by
      have := Nat.choose_mul_factorial_mul_factorial hi
      linarith
    have hdvd_fac : p ∣ d ! := by rw [← hfac]; exact dvd_mul_of_dvd_right hdvd _
    exact absurd (hp.dvd_factorial.1 hdvd_fac) (by omega)
  · have : CharP R p := hcp
    have : Fact p.Prime := ⟨hp⟩
    rw [ne_eq, CharP.cast_eq_zero_iff R p]
    have hlt1 : p ^ k - 1 < p ^ k := Nat.sub_lt (pow_pos hp.pos k) Nat.one_pos
    have hlt2 : i < p ^ k := hi.trans_lt hlt1
    have hluc := Choose.choose_modEq_prod_range_choose_nat (p := p) hlt1 hlt2
    intro hdvd
    have h0 : (∏ j ∈ Finset.range k, ((p ^ k - 1) / p ^ j % p).choose (i / p ^ j % p)) % p = 0 := by
      rw [← hluc, Nat.mod_eq_zero_of_dvd hdvd]
    have hdvd_prod : p ∣ ∏ j ∈ Finset.range k,
        ((p ^ k - 1) / p ^ j % p).choose (i / p ^ j % p) := Nat.dvd_of_mod_eq_zero h0
    obtain ⟨j, hj, hjdvd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd_prod
    rw [digit_pow_sub_one hp.one_lt (Finset.mem_range.1 hj)] at hjdvd
    have hij : i / p ^ j % p ≤ p - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hp.pos)
    have hfac : (i / p ^ j % p)! * (p - 1 - i / p ^ j % p)! *
        (p - 1).choose (i / p ^ j % p) = (p - 1)! := by
      have := Nat.choose_mul_factorial_mul_factorial hij
      linarith
    have hdvd_fac : p ∣ (p - 1)! := by rw [← hfac]; exact dvd_mul_of_dvd_right hjdvd _
    have hp1 : 1 < p := hp.one_lt
    exact absurd (hp.dvd_factorial.1 hdvd_fac) (by omega)

/-- Helper inequality: for `2 ≤ m`, `e + 1 ≤ (e + m - 1).choose (m - 1)`. -/
theorem succ_le_choose_of_two_le (e : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    e + 1 ≤ (e + m - 1).choose (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp [Nat.choose_one_right]
  | succ m hm ih =>
    have h1 : e + (m + 1) - 1 = (e + m - 1) + 1 := by omega
    have h2 : m + 1 - 1 = (m - 1) + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ]
    have hpos : 0 < (e + m - 1).choose (m - 1) :=
      Nat.choose_pos (by omega)
    omega

/-- **Observation 2.5 (`Prem.tex:27-29`, `lem_binom`, exact 2-variable case)**: if `ℓ` is a linear
form in exactly 2 variables and `GoodBinomDeg R d`, then $\mathcal{S}(\ell^d) = d + 1$. -/
theorem polySparsity_linearForm_two_pow [CommRing R] [IsDomain R]
    {ℓ : MvPolynomial σ R} (hℓ : IsLinearForm ℓ) (h2 : ℓ.vars.card = 2)
    {d : ℕ} (hd : GoodBinomDeg R d) :
    polySparsity (ℓ ^ d) = d + 1 := by
  rcases hd with h0 | ⟨p, hcp, hp, hdp | ⟨k, rfl⟩⟩
  · have : CharZero R := h0
    rw [polySparsity_linearForm_pow_charZero hℓ (by omega) d, h2]
    simp [Nat.choose_one_right]
  · have : CharP R p := hcp
    have : Fact p.Prime := ⟨hp⟩
    rw [polySparsity_linearForm_pow_lt_charP hℓ (by omega) hdp, h2]
    simp [Nat.choose_one_right]
  · have : CharP R p := hcp
    have : Fact p.Prime := ⟨hp⟩
    have hp1 : 1 < p := hp.one_lt
    have hlt : p ^ k - 1 < p ^ k := Nat.sub_lt (pow_pos hp.pos k) Nat.one_pos
    rw [polySparsity_linearForm_pow_charP hℓ (by omega) hlt, h2]
    have hterm : ∀ i ∈ Finset.range k,
        (((p ^ k - 1) / p ^ i % p) + 2 - 1).choose (2 - 1) = p := by
      intro i hi
      rw [digit_pow_sub_one hp1 (Finset.mem_range.1 hi)]
      have : p - 1 + 2 - 1 = p := by omega
      rw [this]
      simp
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
    have : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp.pos
    omega

/-- **Observation 2.5 (`Prem.tex:27-29`, `lem_binom`, ≥ 2-variable lower bound)**: if `ℓ` is a
linear form in at least 2 variables and `GoodBinomDeg R d`, then $\mathcal{S}(\ell^d) \ge d + 1$. -/
theorem polySparsity_linearForm_ge_two_pow [CommRing R] [IsDomain R]
    {ℓ : MvPolynomial σ R} (hℓ : IsLinearForm ℓ) (h2 : 2 ≤ ℓ.vars.card)
    {d : ℕ} (hd : GoodBinomDeg R d) :
    d + 1 ≤ polySparsity (ℓ ^ d) := by
  rcases hd with h0 | ⟨p, hcp, hp, hdp | ⟨k, rfl⟩⟩
  · have : CharZero R := h0
    rw [polySparsity_linearForm_pow_charZero hℓ (by omega) d]
    exact succ_le_choose_of_two_le d h2
  · have : CharP R p := hcp
    have : Fact p.Prime := ⟨hp⟩
    rw [polySparsity_linearForm_pow_lt_charP hℓ (by omega) hdp]
    exact succ_le_choose_of_two_le d h2
  · have : CharP R p := hcp
    have : Fact p.Prime := ⟨hp⟩
    have hp1 : 1 < p := hp.one_lt
    have hlt : p ^ k - 1 < p ^ k := Nat.sub_lt (pow_pos hp.pos k) Nat.one_pos
    rw [polySparsity_linearForm_pow_charP hℓ (by omega) hlt]
    have hterm : ∀ i ∈ Finset.range k,
        p ≤ (((p ^ k - 1) / p ^ i % p) + ℓ.vars.card - 1).choose (ℓ.vars.card - 1) := by
      intro i hi
      rw [digit_pow_sub_one hp1 (Finset.mem_range.1 hi)]
      have hge := succ_le_choose_of_two_le (p - 1) h2
      have : p - 1 + 1 = p := by omega
      omega
    calc (p ^ k - 1) + 1 = p ^ k := Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)
      _ = ∏ _i ∈ Finset.range k, p := by simp
      _ ≤ _ := Finset.prod_le_prod hterm

/-- Binomial expansion of `(ℓ + C c₀) ^ d` decomposes into degree-separated homogeneous layers,
so its sparsity equals the sum of the sparsities of `C (d.choose i * c₀ ^ (d - i)) * ℓ ^ i`. -/
theorem polySparsity_affineForm_pow_eq_sum [CommRing R]
    {ℓ : MvPolynomial σ R} (hℓ : IsLinearForm ℓ) (c₀ : R) (d : ℕ) :
    polySparsity ((ℓ + C c₀) ^ d) =
      ∑ i ∈ Finset.range (d + 1),
        polySparsity (C ((d.choose i : R) * c₀ ^ (d - i)) * ℓ ^ i) := by
  classical
  rw [add_pow]
  have hterm : ∀ i ∈ Finset.range (d + 1),
      ℓ ^ i * C c₀ ^ (d - i) * (d.choose i : MvPolynomial σ R) =
        C ((d.choose i : R) * c₀ ^ (d - i)) * ℓ ^ i := by
    intro i _
    rw [← map_pow, ← map_natCast C, mul_assoc, ← map_mul, mul_comm (c₀ ^ (d - i)),
      mul_comm (ℓ ^ i)]
  rw [Finset.sum_congr rfl hterm]
  refine polySparsity_sum_of_pairwise_disjoint _ _ ?_
  intro i _ j _ hij
  have hi : (C ((d.choose i : R) * c₀ ^ (d - i)) * ℓ ^ i).IsHomogeneous i := by
    have hpow : (ℓ ^ i).IsHomogeneous i := by
      simpa [mul_one] using MvPolynomial.IsHomogeneous.pow hℓ i
    simpa [zero_add] using (isHomogeneous_C σ ((d.choose i : R) * c₀ ^ (d - i))).mul hpow
  have hj : (C ((d.choose j : R) * c₀ ^ (d - j)) * ℓ ^ j).IsHomogeneous j := by
    have hpow : (ℓ ^ j).IsHomogeneous j := by
      simpa [mul_one] using MvPolynomial.IsHomogeneous.pow hℓ j
    simpa [zero_add] using (isHomogeneous_C σ ((d.choose j : R) * c₀ ^ (d - j))).mul hpow
  rw [Finset.disjoint_left]
  intro m hmi hmj
  exact hij ((hi (mem_support_iff.1 hmi)).symm.trans (hj (mem_support_iff.1 hmj)))

/-- **Observation 2.6 (`Prem.tex:31-34`, first inequality)**: if `ℓ` is a linear form in at least
1 variable, `c₀ ≠ 0`, and `1 ≤ d`, then
$\mathcal{S}((\ell + c_0)^d) \ge \mathcal{S}(\ell^d) + 1$. -/
theorem polySparsity_affineForm_pow_ge_succ [CommRing R] [IsDomain R]
    {ℓ : MvPolynomial σ R} (hℓ : IsLinearForm ℓ) {c₀ : R} (hc₀ : c₀ ≠ 0) {d : ℕ} (hd : 1 ≤ d) :
    polySparsity (ℓ ^ d) + 1 ≤ polySparsity ((ℓ + C c₀) ^ d) := by
  rw [polySparsity_affineForm_pow_eq_sum hℓ c₀ d]
  have h0 : (0 : ℕ) ∈ Finset.range (d + 1) := Finset.mem_range.2 (by omega)
  have hd_mem : d ∈ Finset.range (d + 1) := Finset.self_mem_range_succ d
  have hne : (0 : ℕ) ≠ d := by omega
  have hsub : ({0, d} : Finset ℕ) ⊆ Finset.range (d + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun i => polySparsity (C ((d.choose i : R) * c₀ ^ (d - i)) * ℓ ^ i))
    hsub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair hne] at hsum
  have hterm0 : polySparsity (C ((d.choose 0 : R) * c₀ ^ (d - 0)) * ℓ ^ 0) = 1 := by
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_zero, mul_one]
    exact polySparsity_C_of_ne_zero (pow_ne_zero d hc₀)
  have htermd : polySparsity (C ((d.choose d : R) * c₀ ^ (d - d)) * ℓ ^ d) =
      polySparsity (ℓ ^ d) := by
    simp
  rw [hterm0, htermd] at hsum
  omega

/-- **Observation 2.6 (`Prem.tex:31-34`, second inequality)**: if `ℓ` is a nonzero linear form,
`c₀ ≠ 0`, and `GoodBinomDeg R d`, then $\mathcal{S}((\ell + c_0)^d) \ge d + 1$. -/
theorem polySparsity_affineForm_pow_ge [CommRing R] [IsDomain R]
    {ℓ : MvPolynomial σ R} (hℓ : IsLinearForm ℓ) (hℓ0 : ℓ ≠ 0) {c₀ : R} (hc₀ : c₀ ≠ 0)
    {d : ℕ} (hd : GoodBinomDeg R d) :
    d + 1 ≤ polySparsity ((ℓ + C c₀) ^ d) := by
  rw [polySparsity_affineForm_pow_eq_sum hℓ c₀ d]
  calc d + 1 = ∑ _i ∈ Finset.range (d + 1), 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i hi => by
        have hle : i ≤ d := Finset.mem_range_succ_iff.1 hi
        have hcoef : (d.choose i : R) * c₀ ^ (d - i) ≠ 0 :=
          mul_ne_zero (natCast_choose_ne_zero_of_goodBinomDeg hd hle) (pow_ne_zero _ hc₀)
        have hC : (C ((d.choose i : R) * c₀ ^ (d - i)) : MvPolynomial σ R) ≠ 0 :=
          fun h => hcoef (MvPolynomial.C_eq_zero.1 h)
        have hmul : C ((d.choose i : R) * c₀ ^ (d - i)) * ℓ ^ i ≠ 0 :=
          mul_ne_zero hC (pow_ne_zero i hℓ0)
        exact polySparsity_pos_iff.2 hmul

/-- Exact sparsity for a 1-variable affine form `(a X v + c₀)^d`: equals `d + 1` under
`GoodBinomDeg R d`. -/
theorem polySparsity_single_affine_pow [CommRing R] [IsDomain R] (v : σ)
    {a c₀ : R} (ha : a ≠ 0) (hc₀ : c₀ ≠ 0) {d : ℕ} (hd : GoodBinomDeg R d) :
    polySparsity ((C a * X v + C c₀) ^ d) = d + 1 := by
  have hℓ : IsLinearForm (C a * X v : MvPolynomial σ R) := by
    simpa [isLinearForm_iff_isHomogeneous, zero_add] using
      (isHomogeneous_C σ a).mul (isHomogeneous_X R v)
  rw [polySparsity_affineForm_pow_eq_sum hℓ c₀ d]
  have hterm : ∀ i ∈ Finset.range (d + 1),
      polySparsity (C ((d.choose i : R) * c₀ ^ (d - i)) * (C a * X v) ^ i) = 1 := by
    intro i hi
    have hle : i ≤ d := Finset.mem_range_succ_iff.1 hi
    have hcoef : (d.choose i : R) * c₀ ^ (d - i) * a ^ i ≠ 0 :=
      mul_ne_zero (mul_ne_zero (natCast_choose_ne_zero_of_goodBinomDeg hd hle) (pow_ne_zero _ hc₀))
        (pow_ne_zero i ha)
    have heq : C ((d.choose i : R) * c₀ ^ (d - i)) * (C a * X v : MvPolynomial σ R) ^ i =
        monomial (Finsupp.single v i) ((d.choose i : R) * c₀ ^ (d - i) * a ^ i) := by
      rw [mul_pow, ← map_pow, MvPolynomial.X_pow_eq_monomial, ← mul_assoc, ← map_mul,
        C_mul_monomial, mul_one]
    rw [heq]
    exact polySparsity_monomial_of_ne_zero _ hcoef
  rw [Finset.sum_congr rfl hterm]
  simp

end LinearAndAffinePowers

end Papers.arxiv_2410_12251
