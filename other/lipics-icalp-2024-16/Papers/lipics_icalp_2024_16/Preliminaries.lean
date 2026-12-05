module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Agrim Dewan, Chandan Saha,
   and Pulkit Sinha, "NP-Hardness of Testing Equivalence to Sparse Polynomials and to
   Constant-Support Polynomials", lipics-icalp-2024-16, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2024.16. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import CslibFrontier.Foundations.Data.MvPolynomial.LinearSubstitution
public import CslibFrontier.Foundations.Data.MvPolynomial.Shift
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import CslibFrontier.Foundations.Data.MvPolynomial.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic Preliminaries for Sparse and Constant-Support Equivalence Testing

This module formalizes the core definitions and Section 2.1 algebraic preliminaries from
Baraskar, Dewan, Saha, and Sinha (ICALP 2024, `lipics-icalp-2024-16`):

* Sparsity (`sparsity`), polynomial support (`polySupport`, Definition 12), affine substitutions
  (`affineSubst`), linear/affine equivalence (`LinEquivPoly`, `AffEquivPoly`), sparse-orbit
  complexity (`sparseOrbitComplexity`), and degree separation (`DegreeSeparated`,
  `DegreeSeparatedIn`, Definition 18).
* Remark 15: shift invariance of polynomial support (`polySupport_shift_eq`).
* Observations 19, 20, 21: invariance of the degree set under invertible linear transforms and
  additivity of sparsity for degree-separated sums (`isHomogeneous_C_mul`,
  `sparsity_add_of_degreeSeparated`).
-/

public section

namespace Papers.lipics_icalp_2024_16

open MvPolynomial

section CoreDefs

variable {σ τ R : Type*} [CommSemiring R]

/-- The sparsity `𝒮(f)` of a multivariate polynomial `f`, defined as the number of monomials
with nonzero coefficient. -/
@[expose] noncomputable def sparsity (f : MvPolynomial σ R) : ℕ :=
  f.support.card

/-- Defining equation for `sparsity`. -/
theorem sparsity_spec (f : MvPolynomial σ R) : sparsity f = f.support.card := rfl

/-- The support `Supp(f)` of a multivariate polynomial `f` (Definition 12), defined as the
maximum number of variables occurring with positive exponent in any monomial of `f`. -/
@[expose] noncomputable def polySupport (f : MvPolynomial σ R) : ℕ :=
  f.support.sup fun m ↦ m.support.card

/-- The affine substitution `f ↦ f(Ax + b)` replacing `X i` with `(∑ j, A i j * X j) + b i`. -/
@[expose] noncomputable def affineSubst [Fintype τ] (A : Matrix σ τ R) (b : σ → R) :
    MvPolynomial σ R →ₐ[R] MvPolynomial τ R :=
  aeval fun i ↦ (∑ j, C (A i j) * X j) + C (b i)

/-- Defining equation for `affineSubst`. -/
theorem affineSubst_spec [Fintype τ] (A : Matrix σ τ R) (b : σ → R) :
    affineSubst A b = aeval fun i ↦ (∑ j, C (A i j) * X j) + C (b i) := rfl

/-- A linear form in `MvPolynomial σ R` is a homogeneous polynomial of degree `1`. -/
@[expose] def IsLinearForm (ℓ : MvPolynomial σ R) : Prop :=
  ℓ.IsHomogeneous 1

/-- Polynomials `f` and `g` are degree separated (Definition 18) if no monomial of `f` has the
same total degree as a monomial of `g`. -/
@[expose] def DegreeSeparated (f g : MvPolynomial σ R) : Prop :=
  ∀ m₁ ∈ f.support, ∀ m₂ ∈ g.support, Finsupp.degree m₁ ≠ Finsupp.degree m₂

/-- Polynomials `f` and `g` are degree separated with respect to variable `x` (Definition 18)
if no monomial of `f` has the same `x`-degree as a monomial of `g`. -/
@[expose] def DegreeSeparatedIn (x : σ) (f g : MvPolynomial σ R) : Prop :=
  ∀ m₁ ∈ f.support, ∀ m₂ ∈ g.support, m₁ x ≠ m₂ x

/-- Two polynomials are linearly equivalent (`f ~ g`) if `f = g(Ax)` for some `A ∈ GL(σ, F)`. -/
@[expose] def LinEquivPoly {F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (f g : MvPolynomial σ F) : Prop :=
  ∃ A : Matrix.GeneralLinearGroup σ F, f = linearSubst A.1 g

/-- Two polynomials are affinely equivalent if `f = g(Ax + b)` for some `A ∈ GL(σ, F)` and
translation vector `b : σ → F`. -/
@[expose] def AffEquivPoly {F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (f g : MvPolynomial σ F) : Prop :=
  ∃ (A : Matrix.GeneralLinearGroup σ F) (b : σ → F), f = affineSubst A.1 b g

/-- The sparse-orbit complexity of `f` over a field `F`: the minimum sparsity among all
polynomials affinely equivalent to `f`. -/
@[expose] noncomputable def sparseOrbitComplexity {F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (f : MvPolynomial σ F) : ℕ :=
  sInf {k : ℕ | ∃ (A : Matrix.GeneralLinearGroup σ F) (b : σ → F),
    sparsity (affineSubst A.1 b f) ≤ k}

/-- The set of total degrees occurring in the support of a polynomial `f`. -/
@[expose] noncomputable def degreeSet (f : MvPolynomial σ R) : Finset ℕ :=
  f.support.image Finsupp.degree

end CoreDefs

/-! ### Basic Sparsity, Support, and Substitution Lemmas -/

section BasicLemmas

/-- Weight with constant weight `1` equals `Finsupp.degree`. -/
theorem weight_one_eq_degree {σ : Type*} (m : σ →₀ ℕ) :
    Finsupp.weight (1 : σ → ℕ) m = Finsupp.degree m := by
  rw [Finsupp.degree_eq_weight_one]
  rfl

/-- The variable set of `0` is empty. -/
theorem vars_zero_eq_empty {σ R : Type*} [CommSemiring R] :
    (0 : MvPolynomial σ R).vars = ∅ := by
  classical
  ext v
  simp


variable {σ τ R F : Type*}

/-- Sparsity of `0` is `0`. -/
@[simp]
theorem sparsity_zero [CommSemiring R] : sparsity (0 : MvPolynomial σ R) = 0 := by
  simp [sparsity]

/-- Sparsity is positive iff the polynomial is nonzero. -/
theorem sparsity_pos_iff [CommSemiring R] {f : MvPolynomial σ R} :
    0 < sparsity f ↔ f ≠ 0 := by
  simp [sparsity, Finset.card_pos]

/-- Sparsity of a nonzero monomial is `1`. -/
theorem sparsity_monomial [CommSemiring R] {m : σ →₀ ℕ} {c : R} (hc : c ≠ 0) :
    sparsity (monomial m c) = 1 := by
  classical
  simp [sparsity, support_monomial, hc]

/-- Sparsity of a variable `X i` over a nontrivial semiring is `1`. -/
@[simp]
theorem sparsity_X [CommSemiring R] [Nontrivial R] (i : σ) :
    sparsity (X i : MvPolynomial σ R) = 1 :=
  sparsity_monomial one_ne_zero

/-- Helper: support of a sum of polynomials with disjoint supports is the union of supports. -/
theorem support_add_of_disjoint [DecidableEq σ] [CommSemiring R] {f g : MvPolynomial σ R}
    (h : Disjoint f.support g.support) :
    (f + g).support = f.support ∪ g.support := by
  classical
  ext m
  simp only [mem_support_iff, Finset.mem_union]
  constructor
  · intro hne
    by_contra hnot
    push Not at hnot
    exact hne (by simp [hnot.1, hnot.2])
  · rintro (hf | hg)
    · have hg0 : g.coeff m = 0 := by
        by_contra hgne
        exact Finset.disjoint_left.mp h (mem_support_iff.mpr hf) (mem_support_iff.mpr hgne)
      simpa [hg0] using hf
    · have hf0 : f.coeff m = 0 := by
        by_contra hfne
        exact Finset.disjoint_left.mp h (mem_support_iff.mpr hfne) (mem_support_iff.mpr hg)
      simpa [hf0] using hg

/-- Sparsity of a sum of polynomials with disjoint supports is the sum of their sparsities. -/
theorem sparsity_add_of_disjoint_support [CommSemiring R] {f g : MvPolynomial σ R}
    (h : Disjoint f.support g.support) :
    sparsity (f + g) = sparsity f + sparsity g := by
  classical
  unfold sparsity
  rw [support_add_of_disjoint h, Finset.card_union_of_disjoint h]

/-- Sparsity of a finite sum of polynomials with pairwise disjoint supports is the sum of
their sparsities. -/
theorem sparsity_sum_of_pairwise_disjoint_support [CommSemiring R] {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ R)
    (h : (s : Set ι).PairwiseDisjoint fun i ↦ (f i).support) :
    sparsity (∑ i ∈ s, f i) = ∑ i ∈ s, sparsity (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hdisj : Disjoint (f a).support (∑ i ∈ s, f i).support := by
      refine Finset.disjoint_of_subset_right support_sum ?_
      rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact h (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
        (fun heq ↦ ha (heq ▸ hi))
    rw [sparsity_add_of_disjoint_support hdisj, ih (h.subset (Finset.subset_insert a s))]

/-- Support of a sum of polynomials with disjoint supports is the maximum of their supports. -/
theorem polySupport_add_of_disjoint_support [CommSemiring R] {f g : MvPolynomial σ R}
    (h : Disjoint f.support g.support) :
    polySupport (f + g) = max (polySupport f) (polySupport g) := by
  classical
  simp only [polySupport, support_add_of_disjoint h, Finset.sup_union]

/-- Support of a finite sum of polynomials with pairwise disjoint supports is the supremum of
their supports. -/
theorem polySupport_sum_of_pairwise_disjoint_support [CommSemiring R] {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ R)
    (h : (s : Set ι).PairwiseDisjoint fun i ↦ (f i).support) :
    polySupport (∑ i ∈ s, f i) = s.sup fun i ↦ polySupport (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polySupport]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    have hdisj : Disjoint (f a).support (∑ i ∈ s, f i).support := by
      refine Finset.disjoint_of_subset_right support_sum ?_
      rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact h (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
        (fun heq ↦ ha (heq ▸ hi))
    rw [polySupport_add_of_disjoint_support hdisj, ih (h.subset (Finset.subset_insert a s))]

/-- Multiplying by a nonzero monomial over an integral domain preserves sparsity. -/
theorem sparsity_monomial_mul [CommRing R] [IsDomain R] (m : σ →₀ ℕ) {c : R} (hc : c ≠ 0)
    (p : MvPolynomial σ R) :
    sparsity (monomial m c * p) = sparsity p := by
  classical
  unfold sparsity
  have hsup : (monomial m c * p).support = p.support.image (m + ·) := by
    ext d
    simp only [mem_support_iff, Finset.mem_image]
    constructor
    · intro hd
      by_cases hle : m ≤ d
      · refine ⟨d - m, ?_, add_tsub_cancel_of_le hle⟩
        have hcoeff : (monomial m c * p).coeff d = c * p.coeff (d - m) := by
          rw [coeff_monomial_mul']
          simp [hle]
        rw [hcoeff] at hd
        exact right_ne_zero_of_mul hd
      · exfalso
        rw [coeff_monomial_mul'] at hd
        simp [hle] at hd
    · rintro ⟨e, he, rfl⟩
      rw [coeff_monomial_mul]
      exact mul_ne_zero hc he
  rw [hsup, Finset.card_image_of_injective _ (add_right_injective m)]

/-- Multiplying by a variable power `X i ^ k` over an integral domain preserves sparsity. -/
theorem sparsity_X_pow_mul [CommRing R] [IsDomain R] (i : σ) (k : ℕ) (p : MvPolynomial σ R) :
    sparsity (X i ^ k * p) = sparsity p := by
  rw [X_pow_eq_monomial]
  exact sparsity_monomial_mul _ one_ne_zero p

/-- Over an integral domain, the sparsity of a product of polynomials on disjoint variable sets
equals the product of their sparsities. -/
theorem sparsity_mul_of_disjoint_vars [CommRing R] [IsDomain R] {f g : MvPolynomial σ R}
    (h : Disjoint f.vars g.vars) :
    sparsity (f * g) = sparsity f * sparsity g := by
  classical
  unfold sparsity
  have hinj : ∀ m₁ ∈ f.support, ∀ m₂ ∈ g.support, ∀ m₁' ∈ f.support, ∀ m₂' ∈ g.support,
      m₁ + m₂ = m₁' + m₂' → m₁ = m₁' ∧ m₂ = m₂' := by
    intro m₁ hm₁ m₂ hm₂ m₁' hm₁' m₂' hm₂' heq
    have h1 : m₁ = m₁' := by
      ext v
      have hv := Finsupp.ext_iff.mp heq v
      simp only [Finsupp.add_apply] at hv
      by_cases hvf : v ∈ f.vars
      · have hvg : v ∉ g.vars := Finset.disjoint_left.mp h hvf
        have h2 : m₂ v = 0 := by
          by_contra hne
          exact hvg ((mem_vars_iff_mem_support v).mpr ⟨m₂, hm₂, Finsupp.mem_support_iff.mpr hne⟩)
        have h2' : m₂' v = 0 := by
          by_contra hne
          exact hvg ((mem_vars_iff_mem_support v).mpr ⟨m₂', hm₂', Finsupp.mem_support_iff.mpr hne⟩)
        omega
      · have h10 : m₁ v = 0 := by
          by_contra hne
          exact hvf ((mem_vars_iff_mem_support v).mpr ⟨m₁, hm₁, Finsupp.mem_support_iff.mpr hne⟩)
        have h10' : m₁' v = 0 := by
          by_contra hne
          exact hvf ((mem_vars_iff_mem_support v).mpr ⟨m₁', hm₁', Finsupp.mem_support_iff.mpr hne⟩)
        omega
    exact ⟨h1, add_left_cancel (h1 ▸ heq)⟩
  have hsup : (f * g).support = (f.support ×ˢ g.support).image (fun p ↦ p.1 + p.2) := by
    ext d
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · intro hd
      have hsub := support_mul f g hd
      rw [Finset.mem_add] at hsub
      rcases hsub with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
      exact ⟨m₁, m₂, ⟨hm₁, hm₂⟩, rfl⟩
    · rintro ⟨m₁, m₂, ⟨hm₁, hm₂⟩, rfl⟩
      rw [mem_support_iff, coeff_mul]
      have huniq : ∑ x ∈ Finset.antidiagonal (m₁ + m₂), f.coeff x.1 * g.coeff x.2 =
          f.coeff m₁ * g.coeff m₂ := by
        rw [Finset.sum_eq_single_of_mem (m₁, m₂) (Finset.mem_antidiagonal.mpr rfl)]
        intro x hx hne
        rw [Finset.mem_antidiagonal] at hx
        by_cases h1 : x.1 ∈ f.support
        · by_cases h2 : x.2 ∈ g.support
          · exfalso
            obtain ⟨rfl, rfl⟩ := hinj x.1 h1 x.2 h2 m₁ hm₁ m₂ hm₂ hx
            exact hne rfl
          · rw [not_not.mp (mem_support_iff.not.mp h2), mul_zero]
        · rw [not_not.mp (mem_support_iff.not.mp h1), zero_mul]
      rw [huniq]
      exact mul_ne_zero (mem_support_iff.mp hm₁) (mem_support_iff.mp hm₂)
  rw [hsup, Finset.card_image_of_injOn]
  · exact Finset.card_product _ _
  · rintro ⟨m₁, m₂⟩ h1 ⟨m₁', m₂'⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_product] at h1 h2
    obtain ⟨rfl, rfl⟩ := hinj m₁ h1.1 m₂ h1.2 m₁' h2.1 m₂' h2.2 heq
    rfl

/-- Over an integral domain, the sparsity of a finite product of polynomials on pairwise disjoint
variable sets equals the product of their sparsities. -/
theorem sparsity_prod_of_pairwise_disjoint_vars [CommRing R] [IsDomain R] {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ R)
    (h : (s : Set ι).PairwiseDisjoint fun i ↦ (f i).vars) :
    sparsity (∏ i ∈ s, f i) = ∏ i ∈ s, sparsity (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact sparsity_monomial one_ne_zero
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hdisj : Disjoint (f a).vars (∏ i ∈ s, f i).vars := by
      refine Finset.disjoint_of_subset_right (vars_prod (s := s) (f := f)) ?_
      rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact h (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
        (fun heq ↦ ha (heq ▸ hi))
    rw [sparsity_mul_of_disjoint_vars hdisj, ih (h.subset (Finset.subset_insert a s))]

/-- Remark 15: Translating the variables of a polynomial does not change its support
(`Supp(f(x + b)) = Supp(f(x))`). -/
theorem polySupport_shift_eq [CommRing R] (b : σ → R) (f : MvPolynomial σ R) :
    polySupport (shift b f) = polySupport f := by
  classical
  have hle : ∀ (c : σ → R) (g : MvPolynomial σ R), polySupport (shift c g) ≤ polySupport g := by
    intro c g
    refine Finset.sup_le fun m hm ↦ ?_
    rw [shift, aeval_def, eval₂_eq] at hm
    have hsum := support_sum hm
    rw [Finset.mem_biUnion] at hsum
    rcases hsum with ⟨d, hd, hmd⟩
    have hsub : m.support ⊆ d.support := by
      intro v hv
      have hdeg : m v ≤ (C (g.coeff d) * ∏ i ∈ d.support, (X i + C (c i)) ^ d i).degreeOf v :=
        monomial_le_degreeOf v hmd
      have hdeg2 : (C (g.coeff d) * ∏ i ∈ d.support, (X i + C (c i)) ^ d i).degreeOf v ≤ d v := by
        refine (degreeOf_mul_le v _ _).trans ?_
        rw [degreeOf_C, zero_add]
        refine (degreeOf_prod_le v _ _).trans ?_
        have hterm : ∀ i ∈ d.support,
            degreeOf v ((X i + C (c i) : MvPolynomial σ R) ^ d i) ≤
              if i = v then d i else 0 := by
          intro i _
          refine (degreeOf_pow_le v _ _).trans ?_
          have h1 : degreeOf v (X i + C (c i) : MvPolynomial σ R) ≤
              degreeOf v (X i : MvPolynomial σ R) :=
            (degreeOf_add_le v _ _).trans (by rw [degreeOf_C, max_eq_left (Nat.zero_le _)])
          split_ifs with heq
          · subst heq
            have hX : degreeOf i (X i : MvPolynomial σ R) ≤ 1 := by
              rw [degreeOf_le_iff]
              intro e he
              rw [Finset.mem_singleton.mp (support_monomial_subset he), Finsupp.single_eq_same]
            exact (Nat.mul_le_mul_left _ (h1.trans hX)).trans_eq (mul_one _)
          · rw [Nat.le_zero.mp (h1.trans_eq (degreeOf_X_of_ne (Ne.symm heq))), mul_zero]
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_ite_eq' d.support v]
        split_ifs <;> omega
      have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
      exact Finsupp.mem_support_iff.mpr (by omega)
    exact (Finset.card_le_card hsub).trans (Finset.le_sup (f := fun e : σ →₀ ℕ ↦ e.support.card) hd)
  refine le_antisymm (hle b f) ?_
  have hback := hle (fun i ↦ -b i) (shift b f)
  rwa [shift_neg_shift] at hback

/-- `affineSubst A b` factors as `linearSubst A` composed with `shift b`. -/
theorem affineSubst_eq_linearSubst_comp_shift [CommSemiring R] [Fintype τ]
    (A : Matrix σ τ R) (b : σ → R) (f : MvPolynomial σ R) :
    affineSubst A b f = linearSubst A (shift b f) := by
  rw [affineSubst, linearSubst, shift, ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun L ↦ aeval L f) (funext fun i ↦ ?_)
  simp

/-- `affineSubst A 0` equals `linearSubst A`. -/
theorem affineSubst_zero [CommSemiring R] [Fintype τ] (A : Matrix σ τ R) (f : MvPolynomial σ R) :
    affineSubst A 0 f = linearSubst A f := by
  rw [affineSubst, linearSubst]
  refine congrArg (fun L ↦ aeval L f) (funext fun i ↦ ?_)
  simp

/-- Helper: `IsHomogeneous` for scalar multiples `C r * p`. -/
theorem isHomogeneous_C_mul [CommSemiring R] {k : ℕ} {p : MvPolynomial σ R}
    (hp : p.IsHomogeneous k) (r : R) : (C r * p).IsHomogeneous k := by
  simpa [zero_add] using (isHomogeneous_C σ r).mul hp

/-- Helper: `homogeneousComponent d p = p` when `p.IsHomogeneous d`. -/
theorem homogeneousComponent_of_isHomogeneous_same [CommSemiring R] {d : ℕ}
    {p : MvPolynomial σ R} (hp : p.IsHomogeneous d) :
    homogeneousComponent d p = p := by
  ext m
  rw [coeff_homogeneousComponent]
  split_ifs with hm
  · rfl
  · symm
    by_contra hne
    have hdeg := hp hne
    rw [weight_one_eq_degree] at hdeg
    exact hm hdeg

/-- Helper: `homogeneousComponent d p = 0` when `p.IsHomogeneous k` with `k ≠ d`. -/
theorem homogeneousComponent_of_isHomogeneous_ne [CommSemiring R] {d k : ℕ}
    {p : MvPolynomial σ R} (hp : p.IsHomogeneous k) (hne : k ≠ d) :
    homogeneousComponent d p = 0 := by
  ext m
  rw [coeff_homogeneousComponent, show (0 : MvPolynomial σ R).coeff m = 0 from rfl]
  split_ifs with hm
  · by_contra hc
    have hdeg := hp hc
    rw [weight_one_eq_degree] at hdeg
    exact hne (hdeg.symm.trans hm)
  · rfl

/-- Helper: `totalDegree (X i) ≤ 1`. -/
theorem totalDegree_X_le_one [CommSemiring R] (i : σ) :
    (X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  by_cases h : Nontrivial R
  · exact (totalDegree_X i).le
  · rw [not_nontrivial_iff_subsingleton] at h
    simp [Subsingleton.elim (X i : MvPolynomial σ R) 0]

/-- Top-degree homogeneous component of a product of degree-bounded polynomials. -/
theorem homogeneousComponent_add_mul [CommSemiring R] {p q : MvPolynomial σ R}
    {a b : ℕ} (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) :
    homogeneousComponent (a + b) (p * q) =
      homogeneousComponent a p * homogeneousComponent b q := by
  classical
  ext m
  rw [coeff_homogeneousComponent]
  split_ifs with hm
  · rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    have hsum : Finsupp.degree x.1 + Finsupp.degree x.2 = a + b := by
      have := congrArg Finsupp.degree hx
      simpa [map_add, hm] using this
    by_cases h1 : x.1 ∈ p.support
    · by_cases h2 : x.2 ∈ q.support
      · have hle1 : Finsupp.degree x.1 ≤ a := by
          rw [Finsupp.degree_apply]; exact (le_totalDegree h1).trans hp
        have hle2 : Finsupp.degree x.2 ≤ b := by
          rw [Finsupp.degree_apply]; exact (le_totalDegree h2).trans hq
        have heq1 : Finsupp.degree x.1 = a := by omega
        have heq2 : Finsupp.degree x.2 = b := by omega
        simp [heq1, heq2]
      · have hc2 : q.coeff x.2 = 0 := not_not.mp (mem_support_iff.not.mp h2)
        simp [hc2]
    · have hc1 : p.coeff x.1 = 0 := not_not.mp (mem_support_iff.not.mp h1)
      simp [hc1]
  · symm
    have hhom : (homogeneousComponent a p * homogeneousComponent b q).IsHomogeneous (a + b) :=
      (homogeneousComponent_isHomogeneous a p).mul (homogeneousComponent_isHomogeneous b q)
    by_contra hne
    have hdeg := hhom hne
    rw [weight_one_eq_degree] at hdeg
    exact hm hdeg

/-- `linearSubst A` commutes with `homogeneousComponent d`. -/
theorem linearSubst_homogeneousComponent [CommSemiring R] [Fintype τ]
    (A : Matrix σ τ R) (d : ℕ) (f : MvPolynomial σ R) :
    homogeneousComponent d (linearSubst A f) = linearSubst A (homogeneousComponent d f) := by
  classical
  have hhom : ∀ i : σ, (∑ j : τ, C (A i j) * X j : MvPolynomial τ R).IsHomogeneous 1 := fun i ↦
    IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_C_mul (isHomogeneous_X R j) (A i j)
  have hpres : ∀ (k : ℕ) (p : MvPolynomial σ R), p.IsHomogeneous k →
      (linearSubst A p).IsHomogeneous k := by
    intro k p hp
    rw [p.as_sum, map_sum]
    refine IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
    have hdeg : ∑ i ∈ m.support, m i = k := by
      have h1 := hp (mem_support_iff.mp hm)
      rw [weight_one_eq_degree, Finsupp.degree_apply] at h1
      exact h1
    rw [monomial_eq, map_mul, algHom_C, Finsupp.prod, map_prod]
    have hprod : (∏ i ∈ m.support, linearSubst A (X i ^ m i)).IsHomogeneous
        (∑ i ∈ m.support, m i) := by
      simpa using IsHomogeneous.prod m.support (fun i ↦ linearSubst A (X i ^ m i)) (fun i ↦ m i)
        fun i _ ↦ by
          rw [map_pow, linearSubst, aeval_X]
          simpa [mul_one] using (hhom i).pow (m i)
    rw [hdeg] at hprod
    exact isHomogeneous_C_mul hprod (p.coeff m)
  have hdecomp : linearSubst A f =
      ∑ k ∈ Finset.range (f.totalDegree + 1), linearSubst A (homogeneousComponent k f) := by
    conv_lhs => rw [← sum_homogeneousComponent f, map_sum]
  rw [hdecomp, map_sum]
  have hterm : ∀ k ∈ Finset.range (f.totalDegree + 1),
      homogeneousComponent d (linearSubst A (homogeneousComponent k f)) =
        if k = d then linearSubst A (homogeneousComponent d f) else 0 := by
    intro k _
    have hk := hpres k (homogeneousComponent k f) (homogeneousComponent_isHomogeneous k f)
    split_ifs with heq
    · subst heq
      exact homogeneousComponent_of_isHomogeneous_same hk
    · exact homogeneousComponent_of_isHomogeneous_ne hk heq
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hd
  · rfl
  · rw [homogeneousComponent_eq_zero d f (by simp [Finset.mem_range] at hd; omega), map_zero]

/-- For a homogeneous polynomial `f` of degree `D`, the degree-`D` homogeneous component of
`shift b f` is `f`. -/
theorem homogeneousComponent_shift_of_isHomogeneous [CommSemiring R]
    {D : ℕ} {f : MvPolynomial σ R} (hf : f.IsHomogeneous D) (b : σ → R) :
    homogeneousComponent D (shift b f) = f := by
  classical
  have htdX : ∀ i : σ, (X i + C (b i) : MvPolynomial σ R).totalDegree ≤ 1 := fun i ↦
    (totalDegree_add _ _).trans (max_le (totalDegree_X_le_one i) (by simp))
  have hpow : ∀ (i : σ) (k : ℕ),
      homogeneousComponent k ((X i + C (b i) : MvPolynomial σ R) ^ k) = X i ^ k := by
    intro i k
    induction k with
    | zero =>
      simp only [pow_zero]
      exact homogeneousComponent_of_isHomogeneous_same (isHomogeneous_one σ R)
    | succ k ih =>
      rw [pow_succ, pow_succ]
      have hX : homogeneousComponent 1 (X i + C (b i) : MvPolynomial σ R) = X i := by
        rw [map_add, homogeneousComponent_of_isHomogeneous_same (isHomogeneous_X R i),
          homogeneousComponent_of_isHomogeneous_ne (isHomogeneous_C σ (b i)) (by omega), add_zero]
      have hstep := homogeneousComponent_add_mul
        ((totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left k (htdX i))) (htdX i)
      rwa [ih, hX] at hstep
  have htd_prod : ∀ (s : Finset σ) (d : σ → ℕ),
      (∏ i ∈ s, (X i + C (b i) : MvPolynomial σ R) ^ d i).totalDegree ≤ ∑ i ∈ s, d i := by
    intro s d
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ih)
      exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d a) (htdX a))
  have hprod : ∀ (s : Finset σ) (d : σ → ℕ),
      homogeneousComponent (∑ i ∈ s, d i)
        (∏ i ∈ s, (X i + C (b i) : MvPolynomial σ R) ^ d i) =
      ∏ i ∈ s, X i ^ d i := by
    intro s d
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Finset.prod_empty]
      exact homogeneousComponent_of_isHomogeneous_same (isHomogeneous_one σ R)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
      have hstep := homogeneousComponent_add_mul
        ((totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d a) (htdX a)))
        (htd_prod s d)
      rwa [hpow a (d a), ih] at hstep
  conv_lhs => rw [f.as_sum, map_sum, map_sum]
  conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg : ∑ i ∈ m.support, m i = D := by
    have h1 := hf (mem_support_iff.mp hm)
    rw [weight_one_eq_degree, Finsupp.degree_apply] at h1
    exact h1
  rw [monomial_eq, map_mul, algHom_C, algebraMap_eq, Finsupp.prod, map_prod,
    show C (f.coeff m) * ∏ i ∈ m.support, shift b (X i ^ m i) =
      f.coeff m • ∏ i ∈ m.support, (X i + C (b i)) ^ m i by
        simp [smul_eq_C_mul, shift_X],
    LinearMap.map_smul, ← hdeg, hprod m.support m, smul_eq_C_mul]

/-- For a homogeneous polynomial `f` of degree `D`, the degree-`D` homogeneous component of
`affineSubst A b f` is `linearSubst A f`. -/
theorem homogeneousComponent_affineSubst_of_isHomogeneous [CommSemiring R] [Fintype τ]
    {D : ℕ} {f : MvPolynomial σ R} (hf : f.IsHomogeneous D) (A : Matrix σ τ R) (b : σ → R) :
    homogeneousComponent D (affineSubst A b f) = linearSubst A f := by
  rw [affineSubst_eq_linearSubst_comp_shift, linearSubst_homogeneousComponent,
    homogeneousComponent_shift_of_isHomogeneous hf b]

/-- For a homogeneous polynomial `f`, translations never decrease sparsity:
`𝒮(f(Ax)) ≤ 𝒮(f(Ax + b))`. -/
theorem sparsity_homogeneous_le_affineSubst [CommSemiring R] [Fintype τ]
    {D : ℕ} {f : MvPolynomial σ R} (hf : f.IsHomogeneous D) (A : Matrix σ τ R) (b : σ → R) :
    sparsity (linearSubst A f) ≤ sparsity (affineSubst A b f) := by
  classical
  rw [← homogeneousComponent_affineSubst_of_isHomogeneous hf A b]
  refine Finset.card_le_card fun m hm ↦ ?_
  rw [mem_support_iff, coeff_homogeneousComponent] at hm
  split_ifs at hm with hdeg
  · exact mem_support_iff.mpr hm
  · exact absurd rfl hm

/-- Scaling every variable `X i ↦ c i * X i` by nonzero scalars preserves the support finset. -/
theorem support_scaleVars [CommRing F] [IsDomain F] (c : σ → F) (hc : ∀ i, c i ≠ 0)
    (f : MvPolynomial σ F) :
    (aeval (fun i ↦ C (c i) * X i) f).support = f.support := by
  classical
  let φ : MvPolynomial σ F →ₐ[F] MvPolynomial σ F := aeval fun i ↦ C (c i) * X i
  have hmon : ∀ (m : σ →₀ ℕ) (a : F),
      φ (monomial m a) = monomial m (a * ∏ i ∈ m.support, c i ^ m i) := by
    intro m a
    rw [monomial_eq, map_mul, algHom_C, algebraMap_eq, Finsupp.prod, map_prod]
    have hprod : ∏ i ∈ m.support, φ (X i ^ m i) =
        C (∏ i ∈ m.support, c i ^ m i) * ∏ i ∈ m.support, X i ^ m i := by
      have hterm : ∀ i ∈ m.support, φ (X i ^ m i) = C (c i ^ m i) * X i ^ m i := by
        intro i _
        rw [map_pow, aeval_X, mul_pow, C_pow]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, map_prod]
    rw [hprod, ← mul_assoc, ← map_mul, monomial_eq, Finsupp.prod]
  have hcoeff : ∀ m, (φ f).coeff m = f.coeff m * ∏ i ∈ m.support, c i ^ m i := by
    intro m
    conv_lhs => rw [f.as_sum, map_sum, coeff_sum]
    rw [Finset.sum_eq_single m]
    · simp [hmon, coeff_monomial]
    · intro d _ hd
      simp [hmon, coeff_monomial, hd]
    · intro hm
      simp [not_not.mp (mem_support_iff.not.mp hm)]
  ext m
  rw [mem_support_iff, mem_support_iff, hcoeff]
  have hprod_ne : (∏ i ∈ m.support, c i ^ m i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hc i)
  exact mul_ne_zero_iff_right hprod_ne

/-- Helper: support of `rename e f` for an equivalence `e : σ ≃ τ`. -/
private theorem support_rename_equiv [DecidableEq τ] [CommSemiring R] (e : σ ≃ τ)
    (f : MvPolynomial σ R) :
    (rename e f).support = f.support.image (Finsupp.mapDomain e) := by
  ext d
  simp only [mem_support_iff, Finset.mem_image]
  constructor
  · intro hd
    have hround : (d.mapDomain e.symm).mapDomain e = d := by
      rw [← Finsupp.mapDomain_comp, show (e : σ → τ) ∘ e.symm = id from funext e.apply_symm_apply,
        Finsupp.mapDomain_id]
    refine ⟨d.mapDomain e.symm, ?_, hround⟩
    have h1 : f.coeff (d.mapDomain e.symm) = (rename e f).coeff d := by
      have := coeff_rename_mapDomain e e.injective f (d.mapDomain e.symm)
      rw [hround] at this
      exact this.symm
    rwa [h1]
  · rintro ⟨m, hm, rfl⟩
    rwa [coeff_rename_mapDomain e e.injective f m]

/-- Bijective variable renaming preserves sparsity. -/
theorem sparsity_rename_equiv [CommSemiring R] (e : σ ≃ τ) (f : MvPolynomial σ R) :
    sparsity (rename e f) = sparsity f := by
  classical
  unfold sparsity
  rw [support_rename_equiv e f,
    Finset.card_image_of_injective _ (Finsupp.mapDomain_injective e.injective)]

/-- Bijective variable renaming preserves polynomial support. -/
theorem polySupport_rename_equiv [CommSemiring R] (e : σ ≃ τ) (f : MvPolynomial σ R) :
    polySupport (rename e f) = polySupport f := by
  classical
  have hsup_eq := support_rename_equiv e f
  rw [polySupport, hsup_eq, Finset.sup_image, polySupport]
  refine Finset.sup_congr rfl fun m _ ↦ ?_
  change (m.mapDomain e).support.card = m.support.card
  have hsup : (m.mapDomain e).support = m.support.image e := by
    ext y
    simp only [Finsupp.mem_support_iff, Finset.mem_image]
    constructor
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      rwa [← Finsupp.mapDomain_equiv_apply (f := e) m y]
    · rintro ⟨x, hx, rfl⟩
      rwa [Finsupp.mapDomain_equiv_apply (f := e) m (e x), e.symm_apply_apply]
  rw [hsup, Finset.card_image_of_injective _ e.injective]

/-- Scaling every variable by nonzero scalars preserves sparsity. -/
theorem sparsity_scaleVars [CommRing F] [IsDomain F] (c : σ → F) (hc : ∀ i, c i ≠ 0)
    (f : MvPolynomial σ F) :
    sparsity (aeval (fun i ↦ C (c i) * X i) f) = sparsity f := by
  simp only [sparsity, support_scaleVars c hc f]

/-- Scaling every variable by nonzero scalars preserves polynomial support. -/
theorem polySupport_scaleVars [CommRing F] [IsDomain F] (c : σ → F) (hc : ∀ i, c i ≠ 0)
    (f : MvPolynomial σ F) :
    polySupport (aeval (fun i ↦ C (c i) * X i) f) = polySupport f := by
  simp only [polySupport, support_scaleVars c hc f]

end BasicLemmas

/-! ### Observations 19, 20, and 21: Degree Separation and Linear Equivalence -/

section Observations19To21

variable {σ R F : Type*}

/-- Observation 19 (Part 1): Linearly equivalent polynomials have the exact same set of
monomial degrees. -/
theorem degreeSet_eq_of_linEquiv [Field F] [Fintype σ] [DecidableEq σ]
    {f g : MvPolynomial σ F} (h : LinEquivPoly f g) :
    degreeSet f = degreeSet g := by
  classical
  rcases h with ⟨A, rfl⟩
  ext d
  have hmem : ∀ (p : MvPolynomial σ F), d ∈ degreeSet p ↔ homogeneousComponent d p ≠ 0 := by
    intro p
    simp only [degreeSet, Finset.mem_image, ne_eq, MvPolynomial.ext_iff, coeff_homogeneousComponent]
    constructor
    · rintro ⟨m, hm, hmd⟩ hzero
      have h1 := hzero m
      simp only [hmd, ↓reduceIte, show (0 : MvPolynomial σ F).coeff m = 0 from rfl] at h1
      exact mem_support_iff.mp hm h1
    · intro hne
      push Not at hne
      rcases hne with ⟨m, hm⟩
      rw [show (0 : MvPolynomial σ F).coeff m = 0 from rfl] at hm
      split_ifs at hm with hmd
      · exact ⟨m, mem_support_iff.mpr hm, hmd⟩
      · exact absurd rfl hm
  rw [hmem, hmem, linearSubst_homogeneousComponent]
  have hinj : Function.Injective (linearSubst A.1) :=
    linearSubst_injective (Matrix.isUnit_det_of_invertible A.1)
  exact ⟨fun hne h0 ↦ hne (by rw [h0, map_zero]),
    fun hne h0 ↦ hne (hinj (by rw [h0, map_zero]))⟩

/-- Observation 19 (Part 2): Nonzero degree-separated polynomials are not linearly equivalent. -/
theorem not_linEquiv_of_degreeSeparated [Field F] [Fintype σ] [DecidableEq σ]
    {f g : MvPolynomial σ F} (hf : f ≠ 0) (hsep : DegreeSeparated f g) :
    ¬ LinEquivPoly f g := by
  intro hlin
  have hdeg := degreeSet_eq_of_linEquiv hlin
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hf)
  have hmem : Finsupp.degree m ∈ degreeSet g := by
    rw [← hdeg]
    exact Finset.mem_image_of_mem _ hm
  rcases Finset.mem_image.mp hmem with ⟨m', hm', heq⟩
  exact hsep m hm m' hm' heq.symm

/-- Degree-separated polynomials have disjoint supports. -/
theorem disjoint_support_of_degreeSeparated [CommSemiring R] {f g : MvPolynomial σ R}
    (h : DegreeSeparated f g) : Disjoint f.support g.support :=
  Finset.disjoint_left.mpr fun m hmf hmg ↦ h m hmf m hmg rfl

/-- Polynomials degree-separated with respect to variable `x` have disjoint supports. -/
theorem disjoint_support_of_degreeSeparatedIn [CommSemiring R] {x : σ} {f g : MvPolynomial σ R}
    (h : DegreeSeparatedIn x f g) : Disjoint f.support g.support :=
  Finset.disjoint_left.mpr fun m hmf hmg ↦ h m hmf m hmg rfl

/-- Observation 20 (Part 1): If `f` and `g` are degree separated, then
`𝒮(f + g) = 𝒮(f) + 𝒮(g)`. -/
theorem sparsity_add_of_degreeSeparated [CommSemiring R] {f g : MvPolynomial σ R}
    (h : DegreeSeparated f g) :
    sparsity (f + g) = sparsity f + sparsity g :=
  sparsity_add_of_disjoint_support (disjoint_support_of_degreeSeparated h)

/-- Observation 20 (Part 2): If `f` and `g` are degree separated with respect to variable `x`,
then `𝒮(f + g) = 𝒮(f) + 𝒮(g)`. -/
theorem sparsity_add_of_degreeSeparatedIn [CommSemiring R] {x : σ} {f g : MvPolynomial σ R}
    (h : DegreeSeparatedIn x f g) :
    sparsity (f + g) = sparsity f + sparsity g :=
  sparsity_add_of_disjoint_support (disjoint_support_of_degreeSeparatedIn h)

/-- Degree separation is preserved under linear equivalence. -/
theorem degreeSeparated_of_linEquiv [Field F] [Fintype σ] [DecidableEq σ]
    {f g f₁ g₁ : MvPolynomial σ F} (hsep : DegreeSeparated f g)
    (hf : LinEquivPoly f₁ f) (hg : LinEquivPoly g₁ g) :
    DegreeSeparated f₁ g₁ := by
  intro m₁ hm₁ m₂ hm₂ heq
  have h1 : Finsupp.degree m₁ ∈ degreeSet f := by
    rw [← degreeSet_eq_of_linEquiv hf]
    exact Finset.mem_image_of_mem _ hm₁
  have h2 : Finsupp.degree m₂ ∈ degreeSet g := by
    rw [← degreeSet_eq_of_linEquiv hg]
    exact Finset.mem_image_of_mem _ hm₂
  rcases Finset.mem_image.mp h1 with ⟨d₁, hd₁, hdeq₁⟩
  rcases Finset.mem_image.mp h2 with ⟨d₂, hd₂, hdeq₂⟩
  exact hsep d₁ hd₁ d₂ hd₂ (hdeq₁.trans (heq.trans hdeq₂.symm))

/-- Observation 21: If `f` and `g` are degree separated, `f₁ ~ f`, and `g₁ ~ g`, then
`𝒮(f₁ + g₁) = 𝒮(f₁) + 𝒮(g₁)`. -/
theorem sparsity_add_of_degreeSeparated_linEquiv [Field F] [Fintype σ] [DecidableEq σ]
    {f g f₁ g₁ : MvPolynomial σ F} (hsep : DegreeSeparated f g)
    (hf : LinEquivPoly f₁ f) (hg : LinEquivPoly g₁ g) :
    sparsity (f₁ + g₁) = sparsity f₁ + sparsity g₁ :=
  sparsity_add_of_degreeSeparated (degreeSeparated_of_linEquiv hsep hf hg)

end Observations19To21


section LinearFormHelpers

variable {σ F : Type*} [Field F]

/-- Every linear form `ℓ` equals `∑ i ∈ ℓ.vars, C (ℓ.coeff (Finsupp.single i 1)) * X i`,
with all coefficients on `ℓ.vars` nonzero. -/
theorem isLinearForm_eq_sum_vars {ℓ : MvPolynomial σ F} (hℓ : IsLinearForm ℓ) :
    ℓ = ∑ i ∈ ℓ.vars, C (ℓ.coeff (Finsupp.single i 1)) * X i ∧
      ∀ i ∈ ℓ.vars, ℓ.coeff (Finsupp.single i 1) ≠ 0 := by
  classical
  have hmem : ∀ m ∈ ℓ.support, ∃ i, m = Finsupp.single i 1 := by
    intro m hm
    have hdeg : m.sum (fun _ e ↦ e) = 1 := by
      have h1 := hℓ (mem_support_iff.mp hm)
      rw [weight_one_eq_degree, Finsupp.degree_apply] at h1
      exact h1
    obtain ⟨i, hi⟩ : m.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [Finsupp.sum, hempty] at hdeg
    have hmi : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hsum_ge : m i ≤ m.sum (fun _ e ↦ e) :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
    have hmi_eq : m i = 1 := by omega
    refine ⟨i, Finsupp.ext fun j ↦ ?_⟩
    rw [Finsupp.single_apply]
    split_ifs with hij
    · subst hij; exact hmi_eq
    · by_contra hne
      have hj : j ∈ m.support := Finsupp.mem_support_iff.mpr hne
      have h2 : m i + m j ≤ m.sum (fun _ e ↦ e) :=
        Finset.add_le_sum (f := fun k ↦ m k) (fun _ _ ↦ Nat.zero_le _) hi hj hij
      have hmj : 1 ≤ m j := Nat.pos_of_ne_zero hne
      omega
  have hvars_iff : ∀ i, i ∈ ℓ.vars ↔ ℓ.coeff (Finsupp.single i 1) ≠ 0 := by
    intro i
    rw [mem_vars_iff_mem_support]
    constructor
    · rintro ⟨m, hm, him⟩
      obtain ⟨j, rfl⟩ := hmem m hm
      have hij : i = j := by
        by_contra hne
        simp [hne] at him
      subst hij
      exact mem_support_iff.mp hm
    · intro hne
      exact ⟨Finsupp.single i 1, mem_support_iff.mpr hne, by simp⟩
  refine ⟨?_, fun i hi ↦ (hvars_iff i).mp hi⟩
  ext m
  rw [coeff_sum]
  by_cases hm : m ∈ ℓ.support
  · obtain ⟨i, rfl⟩ := hmem m hm
    have hi : i ∈ ℓ.vars := (hvars_iff i).mpr (mem_support_iff.mp hm)
    rw [Finset.sum_eq_single i]
    · simp [coeff_C_mul, coeff_X]
    · intro j _ hji
      simp [coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero, hji]
    · intro hni; exact absurd hi hni
  · have hc0 : ℓ.coeff m = 0 := not_not.mp (mem_support_iff.not.mp hm)
    rw [hc0]
    symm
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [coeff_C_mul, coeff_X]
    split_ifs with heq
    · subst heq
      exact absurd hc0 ((hvars_iff i).mp hi)
    · ring

end LinearFormHelpers

end Papers.lipics_icalp_2024_16
