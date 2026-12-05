module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Corbo Esposito, Rosa Fera,
   Francesco Romeo, "OliVier: an Oil and Vinegar based cryptosystem", arXiv:2405.08375v1,
   https://arxiv.org/abs/2405.08375v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_08375/README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MonoidAlgebra.Support

/-!
# Preliminaries on Field Quotients, Syzygies, Oil-Vinegar Polynomials, and Polar Forms

This module formalizes the foundational rings, polynomial classes, syzygy spaces, polar forms,
and Macaulay matrices introduced in Section 2 of Corbo Esposito, Fera, and Romeo
(`arXiv:2405.08375v1`).

## Main declarations

* `Papers.arxiv_2405_08375.fieldEquationIdeal`, `FieldEquationQuotient`: the field-equation ideal
  `(x₁^q - x₁, ..., xₙ^q - xₙ)` and quotient ring `S`.
* `Papers.arxiv_2405_08375.gradedFieldIdeal`, `GradedFieldQuotient`: the homogeneous ideal
  `(x₁^q, ..., xₙ^q)` and graded quotient ring `S_q`.
* `Papers.arxiv_2405_08375.sqfreeEquiv`, `gradedComponentEquiv`: the canonical linear isomorphisms
  identifying `S₂` with squarefree polynomials and `(S₂)_d` with degree-`d` squarefree spans of
  dimension `Nat.choose n d`.
* `Papers.arxiv_2405_08375.syzygySubmodule`, `trivialSyzygyModule`, `trivialSyzygySubmodule`,
  `syzygyQuotient`, `firstFallDegree`: homogeneous syzygies, Koszul-Frobenius trivial syzygies,
  and the first fall degree `d_fall`.
* `Papers.arxiv_2405_08375.IsFullyQuadratic`, `IsOilVinegar`: fully quadratic and Oil-and-Vinegar
  multivariate polynomials, together with their canonical coefficient decomposition.
* `Papers.arxiv_2405_08375.rawPolarForm`, `polarForm`, `polarBilinForm`: polar forms of quadratic
  maps over `𝔽₂` and characterization of bilinearity when constant terms vanish.
* `Papers.arxiv_2405_08375.macaulayMatrix`: the degree-`d` Macaulay matrix `M_d` of a quadratic
  system.

## Source correspondence

* Field equation ring `S` and graded quotient `S_q` (`main.tex:328-330`).
* First fall degree `d_fall` (`main.tex:331-337`).
* Fully quadratic and Oil-and-Vinegar polynomials (`main.tex:342-352`).
* Polar form of a quadratic polynomial (`main.tex:355-363`).
* Macaulay matrix `M_d` at degree `d` (`main.tex:374-378`).

## Formalization Notes

* For an inhomogeneous quadratic polynomial `q(x)` over `𝔽₂` with constant term `γ = q(0) ≠ 0`,
  the unshifted polar expression `q(x + y) + q(x) + q(y)` (`main.tex:358`) equals the bilinear
  cross-term form plus `q(0)`, so it is bilinear if and only if `q(0) = 0` (which holds for all
  homogeneous and matrix-represented quadratic polynomials `x^T N x` used in Sections 5 and 6).
  Both `rawPolarForm` (`q(x + y) + q(x) + q(y)`) and `polarForm` (`q(x + y) + q(x) + q(y) + q(0)`)
  are formalized together with `isBilinear_rawPolarForm_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_08375

open MvPolynomial
open scoped Pointwise Matrix

/-! ### Field equation quotients `S` and `S_q` -/

section FieldQuotients

variable (F : Type*) [CommRing F]

/-- The ideal `(x₁^q - x₁, ..., xₙ^q - xₙ)` of field equations in `F[x₁, ..., xₙ]`. -/
def fieldEquationIdeal (q n : ℕ) : Ideal (MvPolynomial (Fin n) F) :=
  Ideal.span (Set.range fun i : Fin n ↦ (X i : MvPolynomial (Fin n) F) ^ q - X i)

/-- The quotient ring `S = F[x₁, ..., xₙ] / (x₁^q - x₁, ..., xₙ^q - xₙ)` modulo field equations. -/
abbrev FieldEquationQuotient (q n : ℕ) : Type _ :=
  MvPolynomial (Fin n) F ⧸ fieldEquationIdeal F q n

/-- The homogeneous ideal `(x₁^q, ..., xₙ^q)` in `F[x₁, ..., xₙ]`. -/
def gradedFieldIdeal (q n : ℕ) : Ideal (MvPolynomial (Fin n) F) :=
  Ideal.span (Set.range fun i : Fin n ↦ (X i : MvPolynomial (Fin n) F) ^ q)

/-- The graded quotient ring `S_q = F[x₁, ..., xₙ] / (x₁^q, ..., xₙ^q)`. -/
abbrev GradedFieldQuotient (q n : ℕ) : Type _ :=
  MvPolynomial (Fin n) F ⧸ gradedFieldIdeal F q n

lemma fieldEquationIdeal_def (q n : ℕ) :
    fieldEquationIdeal F q n =
      Ideal.span (Set.range fun i : Fin n ↦ (X i : MvPolynomial (Fin n) F) ^ q - X i) := by rfl

lemma gradedFieldIdeal_def (q n : ℕ) :
    gradedFieldIdeal F q n =
      Ideal.span (Set.range fun i : Fin n ↦ (X i : MvPolynomial (Fin n) F) ^ q) := by rfl

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The ideal `(x₁^q, ..., xₙ^q)` is homogeneous with respect to standard total degree. -/
theorem gradedFieldIdeal_isHomogeneous (q n : ℕ) :
    (gradedFieldIdeal F q n).IsHomogeneous (homogeneousSubmodule (Fin n) F) := by
  apply Ideal.homogeneous_span
  rintro _ ⟨i, rfl⟩
  exact ⟨q, isHomogeneous_X_pow (R := F) i q⟩

/-- The `d`-th graded component `(S_q)_d` as an `F`-submodule of `GradedFieldQuotient F q n`. -/
def gradedComponent (q n d : ℕ) : Submodule F (GradedFieldQuotient F q n) :=
  (homogeneousSubmodule (Fin n) F d).map
    (Ideal.Quotient.mkₐ F (gradedFieldIdeal F q n)).toLinearMap

lemma mem_gradedComponent_iff {q n d : ℕ} {x : GradedFieldQuotient F q n} :
    x ∈ gradedComponent F q n d ↔
      ∃ p : MvPolynomial (Fin n) F, p.IsHomogeneous d ∧ Ideal.Quotient.mk _ p = x := by
  simp [gradedComponent]

lemma gradedComponent_zero_one (q n : ℕ) :
    (1 : GradedFieldQuotient F q n) ∈ gradedComponent F q n 0 :=
  (mem_gradedComponent_iff F).mpr ⟨1, isHomogeneous_one (Fin n) F, rfl⟩

lemma gradedComponent_mul_mem {q n d₁ d₂ : ℕ} {x y : GradedFieldQuotient F q n}
    (hx : x ∈ gradedComponent F q n d₁) (hy : y ∈ gradedComponent F q n d₂) :
    x * y ∈ gradedComponent F q n (d₁ + d₂) := by
  rcases (mem_gradedComponent_iff F).mp hx with ⟨p₁, hp₁, rfl⟩
  rcases (mem_gradedComponent_iff F).mp hy with ⟨p₂, hp₂, rfl⟩
  exact (mem_gradedComponent_iff F).mpr ⟨p₁ * p₂, hp₁.mul hp₂, rfl⟩

@[simp]
lemma mk_X_pow_eq_zero (q n : ℕ) (i : Fin n) :
    (Ideal.Quotient.mk (gradedFieldIdeal F q n) (X i ^ q) : GradedFieldQuotient F q n) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨i, rfl⟩

end FieldQuotients

/-! ### Squarefree basis of `S₂ = F[x₁, ..., xₙ] / (x₁², ..., xₙ²)` -/

section SquarefreeBasis

/-- The `{0, 1}`-valued exponent vector corresponding to a subset `s ⊆ Fin n`. -/
def sqfreeExponent {n : ℕ} (s : Finset (Fin n)) : Fin n →₀ ℕ :=
  ∑ i ∈ s, Finsupp.single i 1

@[simp]
lemma sqfreeExponent_apply {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    sqfreeExponent s i = if i ∈ s then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sqfreeExponent]
  | insert j t hjt ih =>
    simp only [sqfreeExponent, Finset.sum_insert hjt, Finsupp.add_apply, Finsupp.single_apply,
      Finset.mem_insert]
    rw [show (∑ k ∈ t, Finsupp.single k 1) i = sqfreeExponent t i from rfl, ih]
    by_cases hij : i = j
    · subst hij; simp [hjt]
    · have hne : j ≠ i := Ne.symm hij
      simp [hij, hne]

@[simp]
lemma sqfreeExponent_degree {n : ℕ} (s : Finset (Fin n)) :
    (sqfreeExponent s).degree = s.card := by
  classical
  simp [sqfreeExponent, map_sum]

lemma sqfreeExponent_injective {n : ℕ} :
    Function.Injective (sqfreeExponent (n := n)) := by
  intro s t h
  ext i
  have hi := congr($h i)
  simp only [sqfreeExponent_apply] at hi
  by_cases his : i ∈ s <;> by_cases hit : i ∈ t <;> simp_all

lemma exists_sqfreeExponent_of_forall_le_one {n : ℕ} {m : Fin n →₀ ℕ}
    (hm : ∀ i, m i ≤ 1) : ∃ s : Finset (Fin n), sqfreeExponent s = m := by
  refine ⟨Finset.univ.filter (fun i ↦ m i = 1), ?_⟩
  ext i
  have hmi : m i = 0 ∨ m i = 1 := by have := hm i; omega
  rcases hmi with h0 | h1
  · simp [h0]
  · simp [h1]

/-- The squarefree monomial `∏_{i ∈ s} xᵢ` in `F[x₁, ..., xₙ]`. -/
def sqfreePoly (F : Type*) [CommRing F] {n : ℕ}
    (s : Finset (Fin n)) : MvPolynomial (Fin n) F :=
  monomial (sqfreeExponent s) 1

/-- The image of `∏_{i ∈ s} xᵢ` in the boolean graded quotient `S₂`. -/
def sqfreeMonomial (F : Type*) [CommRing F] {n : ℕ}
    (s : Finset (Fin n)) : GradedFieldQuotient F 2 n :=
  Ideal.Quotient.mk (gradedFieldIdeal F 2 n) (sqfreePoly F s)

lemma sqfreePoly_isHomogeneous (F : Type*) [CommRing F] {n : ℕ} (s : Finset (Fin n)) :
    (sqfreePoly F s).IsHomogeneous s.card :=
  isHomogeneous_monomial 1 (sqfreeExponent_degree s)

lemma sqfreeMonomial_mem_gradedComponent (F : Type*) [CommRing F] {n : ℕ} (s : Finset (Fin n)) :
    sqfreeMonomial F s ∈ gradedComponent F 2 n s.card :=
  (mem_gradedComponent_iff F).mpr ⟨sqfreePoly F s, sqfreePoly_isHomogeneous F s, rfl⟩

/-- A polynomial lies in `(x₁², ..., xₙ²)` if and only if every monomial in its support has
exponent at least `2` in some variable. -/
theorem mem_gradedFieldIdeal_two_iff (F : Type*) [CommRing F] {n : ℕ}
    {p : MvPolynomial (Fin n) F} :
    p ∈ gradedFieldIdeal F 2 n ↔ ∀ m ∈ p.support, ∃ i : Fin n, 2 ≤ m i := by
  classical
  constructor
  · intro hp
    induction hp using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      intro m hm
      change m ∈ ((X i : MvPolynomial (Fin n) F) ^ 2).support at hm
      rw [X_pow_eq_monomial] at hm
      have hsub := support_monomial_subset hm
      rw [Finset.mem_singleton] at hsub
      subst hsub
      exact ⟨i, by simp⟩
    | zero => simp
    | add x y _ _ ihx ihy =>
      intro m hm
      rcases Finset.mem_union.mp (support_add hm) with hmx | hmy
      · exact ihx m hmx
      · exact ihy m hmy
    | smul a x _ ihx =>
      intro m hm
      rcases Finset.mem_add.mp (support_mul a x hm) with ⟨m₁, _, m₂, hm₂, rfl⟩
      rcases ihx m₂ hm₂ with ⟨i, hi⟩
      exact ⟨i, by simp; omega⟩
  · intro hp
    rw [p.as_sum]
    refine Ideal.sum_mem _ fun m hm ↦ ?_
    rcases hp m hm with ⟨i, hi⟩
    have hsplit : m = (m - Finsupp.single i 2) + Finsupp.single i 2 := by
      ext j
      simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
      split_ifs with hji
      · subst hji; omega
      · omega
    have hmul : monomial m (p.coeff m) =
        monomial (m - Finsupp.single i 2) (p.coeff m) * (X i : MvPolynomial (Fin n) F) ^ 2 := by
      rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, ← hsplit]
    rw [hmul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- Coordinate extraction along squarefree monomials on `S₂`. -/
def sqfreeCoordLinear (F : Type*) [CommRing F] (n : ℕ) :
    GradedFieldQuotient F 2 n →ₗ[F] (Finset (Fin n) → F) :=
  Submodule.liftQ ((gradedFieldIdeal F 2 n).restrictScalars F)
    { toFun := fun p s ↦ p.coeff (sqfreeExponent s)
      map_add' := fun p q ↦ by ext s; simp
      map_smul' := fun c p ↦ by ext s; simp }
    (by
      intro p hp
      ext s
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      by_contra hne
      have hmem : sqfreeExponent s ∈ p.support := mem_support_iff.mpr hne
      rcases (mem_gradedFieldIdeal_two_iff F).mp hp _ hmem with ⟨i, hi⟩
      have hle : sqfreeExponent s i ≤ 1 := by simp; split_ifs <;> omega
      omega)

@[simp]
lemma sqfreeCoordLinear_mk (F : Type*) [CommRing F] {n : ℕ}
    (p : MvPolynomial (Fin n) F) (s : Finset (Fin n)) :
    sqfreeCoordLinear F n (Ideal.Quotient.mk _ p) s = p.coeff (sqfreeExponent s) := by rfl

@[simp]
lemma sqfreeCoordLinear_sqfreeMonomial (F : Type*) [CommRing F] {n : ℕ}
    (s t : Finset (Fin n)) :
    sqfreeCoordLinear F n (sqfreeMonomial F s) t = if s = t then 1 else 0 := by
  classical
  simp only [sqfreeMonomial, sqfreeCoordLinear_mk, sqfreePoly, coeff_monomial]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (sqfreeExponent_injective h1) h2
  · exact absurd (h2 ▸ rfl) h1
  · rfl

/-- The canonical `F`-linear isomorphism `S₂ ≃ₗ[F] (Finset (Fin n) → F)`. -/
def sqfreeEquiv (F : Type*) [CommRing F] (n : ℕ) :
    GradedFieldQuotient F 2 n ≃ₗ[F] (Finset (Fin n) → F) where
  toFun := sqfreeCoordLinear F n
  map_add' x y := (sqfreeCoordLinear F n).map_add x y
  map_smul' c x := (sqfreeCoordLinear F n).map_smul c x
  invFun f := ∑ s : Finset (Fin n), f s • sqfreeMonomial F s
  left_inv x := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hinj : ∀ q r : GradedFieldQuotient F 2 n,
        sqfreeCoordLinear F n q = sqfreeCoordLinear F n r → q = r := by
      intro q r hqr
      obtain ⟨p₁, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨p₂, rfl⟩ := Ideal.Quotient.mk_surjective r
      rw [Ideal.Quotient.eq, mem_gradedFieldIdeal_two_iff]
      intro m hm
      by_contra! hle
      rcases exists_sqfreeExponent_of_forall_le_one (fun i ↦ Nat.lt_succ_iff.mp (hle i)) with
        ⟨s, rfl⟩
      have hs := congr($hqr s)
      simp only [sqfreeCoordLinear_mk] at hs
      exact (mem_support_iff.mp hm) (by simp [hs])
    apply hinj
    ext t
    simp [map_sum, sqfreeCoordLinear_sqfreeMonomial]
  right_inv f := by
    ext t
    simp [map_sum, sqfreeCoordLinear_sqfreeMonomial]

@[simp]
lemma sqfreeEquiv_apply (F : Type*) [CommRing F] {n : ℕ}
    (x : GradedFieldQuotient F 2 n) (s : Finset (Fin n)) :
    sqfreeEquiv F n x s = sqfreeCoordLinear F n x s := by rfl

lemma sqfreeEquiv_symm_apply (F : Type*) [CommRing F] {n : ℕ}
    (f : Finset (Fin n) → F) :
    (sqfreeEquiv F n).symm f = ∑ s : Finset (Fin n), f s • sqfreeMonomial F s := by rfl

/-- Multiplication rule for squarefree monomials in `S₂`. -/
theorem sqfreeMonomial_mul (F : Type*) [CommRing F] {n : ℕ} (s t : Finset (Fin n)) :
    sqfreeMonomial F s * sqfreeMonomial F t =
      if Disjoint s t then sqfreeMonomial F (s ∪ t) else 0 := by
  classical
  have hmul : sqfreePoly F s * sqfreePoly F t =
      monomial (sqfreeExponent s + sqfreeExponent t) 1 := by
    simp [sqfreePoly, monomial_mul_monomial]
  change Ideal.Quotient.mk _ (sqfreePoly F s * sqfreePoly F t) = _
  rw [hmul]
  split_ifs with hdisj
  · have hexp : sqfreeExponent s + sqfreeExponent t = sqfreeExponent (s ∪ t) := by
      ext i
      simp only [Finsupp.add_apply, sqfreeExponent_apply, Finset.mem_union]
      by_cases his : i ∈ s
      · have hit : i ∉ t := Finset.disjoint_left.mp hdisj his
        simp [his, hit]
      · simp [his]
    rw [hexp]; rfl
  · rw [Finset.not_disjoint_iff] at hdisj
    rcases hdisj with ⟨i, his, hit⟩
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_gradedFieldIdeal_two_iff]
    intro m hm
    have hm_eq := Finset.mem_singleton.mp (support_monomial_subset hm)
    subst hm_eq
    exact ⟨i, by simp [his, hit]⟩

/-- Characterization of `(S₂)_d` via coordinates supported on subsets of cardinality `d`. -/
theorem mem_gradedComponent_two_iff (F : Type*) [CommRing F] {n d : ℕ}
    {x : GradedFieldQuotient F 2 n} :
    x ∈ gradedComponent F 2 n d ↔
      ∀ s : Finset (Fin n), s.card ≠ d → sqfreeCoordLinear F n x s = 0 := by
  classical
  constructor
  · rintro ⟨p, hp, rfl⟩ s hcard
    change sqfreeCoordLinear F n (Ideal.Quotient.mk _ p) s = 0
    rw [sqfreeCoordLinear_mk]
    exact hp.coeff_eq_zero (by simpa using hcard)
  · intro hx
    refine (mem_gradedComponent_iff F).mpr
      ⟨∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = d),
          C (sqfreeCoordLinear F n x s) * sqfreePoly F s, ?_, ?_⟩
    · refine IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
      have hscard : s.card = d := (Finset.mem_filter.mp hs).2
      simpa [hscard] using (sqfreePoly_isHomogeneous F s).C_mul _
    · apply (sqfreeEquiv F n).injective
      ext t
      simp only [sqfreeEquiv_apply, map_sum, Finset.sum_apply]
      have hterm : ∀ s : Finset (Fin n),
          sqfreeCoordLinear F n
            (Ideal.Quotient.mk _ (C (sqfreeCoordLinear F n x s) * sqfreePoly F s)) t =
            if s = t then sqfreeCoordLinear F n x s else 0 := by
        intro s
        have hmk : Ideal.Quotient.mk (gradedFieldIdeal F 2 n)
            (C (sqfreeCoordLinear F n x s) * sqfreePoly F s) =
            sqfreeCoordLinear F n x s • sqfreeMonomial F s := by
          rw [← smul_eq_C_mul, ← Ideal.Quotient.mkₐ_eq_mk F, map_smul]
          rfl
        rw [hmk, LinearMap.map_smul, Pi.smul_apply, sqfreeCoordLinear_sqfreeMonomial, smul_eq_mul]
        split_ifs <;> simp
      simp_rw [hterm]
      by_cases htd : t.card = d
      · rw [Finset.sum_ite_eq']
        simp [htd]
      · rw [Finset.sum_eq_zero, hx t htd]
        intro s hs
        have hscard : s.card = d := (Finset.mem_filter.mp hs).2
        have hne : s ≠ t := fun h ↦ htd (h ▸ hscard)
        simp [hne]

/-- The canonical `F`-linear isomorphism `(S₂)_d ≃ₗ[F] ({s : Finset (Fin n) // s.card = d} → F)`. -/
def gradedComponentEquiv (F : Type*) [CommRing F] (n d : ℕ) :
    gradedComponent F 2 n d ≃ₗ[F] ({ s : Finset (Fin n) // s.card = d } → F) where
  toFun x s := sqfreeCoordLinear F n x.1 s.1
  map_add' x y := by ext s; simp
  map_smul' c x := by ext s; simp
  invFun f := ⟨∑ s : { s : Finset (Fin n) // s.card = d }, f s • sqfreeMonomial F s.1,
    Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _
      (by
        have hmem := sqfreeMonomial_mem_gradedComponent F s.1
        rwa [s.2] at hmem)⟩
  left_inv x := by
    ext1
    apply (sqfreeEquiv F n).injective
    ext t
    simp only [sqfreeEquiv_apply, map_sum, LinearMap.map_smul, Finset.sum_apply, Pi.smul_apply,
      sqfreeCoordLinear_sqfreeMonomial, smul_eq_mul]
    by_cases htd : t.card = d
    · let t' : { s : Finset (Fin n) // s.card = d } := ⟨t, htd⟩
      rw [Finset.sum_eq_single t']
      · simp [t']
      · intro s _ hne
        have hval : s.1 ≠ t := fun h ↦ hne (Subtype.ext h)
        simp [ite_eq_right_iff.mpr fun h ↦ absurd h hval]
      · intro habs; exact absurd (Finset.mem_univ t') habs
    · rw [Finset.sum_eq_zero]
      · exact ((mem_gradedComponent_two_iff F).mp x.2 t htd).symm
      · intro s _
        have hval : s.1 ≠ t := fun h ↦ htd (h ▸ s.2)
        simp [ite_eq_right_iff.mpr fun h ↦ absurd h hval]
  right_inv f := by
    ext s
    simp only [map_sum, LinearMap.map_smul, Finset.sum_apply, Pi.smul_apply,
      sqfreeCoordLinear_sqfreeMonomial, smul_eq_mul]
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hne
      have hval : t.1 ≠ s.1 := fun h ↦ hne (Subtype.ext h)
      simp [ite_eq_right_iff.mpr fun h ↦ absurd h hval]
    · intro habs; exact absurd (Finset.mem_univ s) habs

/-- Finite-module instance for `(S₂)_d` over any commutative ring `F`. -/
instance instModuleFiniteGradedComponentTwo (F : Type*) [CommRing F] (n d : ℕ) :
    Module.Finite F (gradedComponent F 2 n d) :=
  Module.Finite.equiv (gradedComponentEquiv F n d).symm

lemma mem_gradedComponent_zero_iff (F : Type*) [CommRing F] {n : ℕ}
    {x : GradedFieldQuotient F 2 n} :
    x ∈ gradedComponent F 2 n 0 ↔
      ∃ c : F, algebraMap F (GradedFieldQuotient F 2 n) c = x := by
  constructor
  · intro hx
    refine ⟨sqfreeEquiv F n x ∅, ?_⟩
    apply (sqfreeEquiv F n).injective
    ext s
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Pi.smul_apply, sqfreeEquiv_apply, smul_eq_mul]
    have h1 : (1 : GradedFieldQuotient F 2 n) = sqfreeMonomial F ∅ := by
      unfold sqfreeMonomial sqfreePoly sqfreeExponent
      rw [Finset.sum_empty, ← C_apply, map_one, map_one]
    rw [h1, sqfreeEquiv_apply, sqfreeCoordLinear_sqfreeMonomial]
    by_cases hs : s = ∅
    · subst hs; simp
    · have hne : s.card ≠ 0 :=
        Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hs, mul_zero, sqfreeEquiv_apply]
      exact ((mem_gradedComponent_two_iff F).mp hx s hne).symm
  · rintro ⟨c, rfl⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (gradedComponent_zero_one F 2 n)

/-- The dimension of `(S₂)_d` over a field `F` is `Nat.choose n d`. -/
@[simp]
theorem finrank_gradedComponent_two (F : Type*) [Field F] (n d : ℕ) :
    Module.finrank F (gradedComponent F 2 n d) = n.choose d := by
  rw [LinearEquiv.finrank_eq (gradedComponentEquiv F n d), Module.finrank_pi]
  classical
  let e : { s : Finset (Fin n) // s.card = d } ≃
      { s : Finset (Fin n) // s ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n)) } :=
    { toFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
      invFun := fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]

/-- Over `𝔽₂`, every element of `(S₂)_d` of positive degree `d ≥ 1` squares to zero in `S₂`. -/
theorem sq_eq_zero_of_mem_gradedComponent_zmod2 {n d : ℕ} (hd : 1 ≤ d)
    {x : GradedFieldQuotient (ZMod 2) 2 n} (hx : x ∈ gradedComponent (ZMod 2) 2 n d) :
    x ^ 2 = 0 := by
  classical
  have hdecomp : x = ∑ s : { s : Finset (Fin n) // s.card = d },
      gradedComponentEquiv (ZMod 2) n d ⟨x, hx⟩ s • sqfreeMonomial (ZMod 2) s.1 := by
    have := (gradedComponentEquiv (ZMod 2) n d).left_inv ⟨x, hx⟩
    exact congr(($this).1).symm
  rw [hdecomp]
  have htwo_zmod : (2 : ZMod 2) = 0 := by decide
  have htwo : (2 : GradedFieldQuotient (ZMod 2) 2 n) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) (GradedFieldQuotient (ZMod 2) 2 n)) 2, htwo_zmod, map_zero]
  induction (Finset.univ : Finset { s : Finset (Fin n) // s.card = d }) using
      Finset.induction_on with
  | empty => simp
  | @insert s u hsu ih =>
    rw [Finset.sum_insert hsu]
    set a := gradedComponentEquiv (ZMod 2) n d ⟨x, hx⟩ s • sqfreeMonomial (ZMod 2) s.1
    set b := ∑ t ∈ u, gradedComponentEquiv (ZMod 2) n d ⟨x, hx⟩ t • sqfreeMonomial (ZMod 2) t.1
    have hchar : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
      rw [add_sq, htwo, zero_mul, zero_mul, add_zero]
    rw [hchar, ih, add_zero]
    have hnotdisj : ¬ Disjoint s.1 s.1 := by
      rw [Finset.disjoint_self_iff_empty]
      intro hemp
      have hcard := s.2
      rw [hemp, Finset.card_empty] at hcard
      omega
    have hsq_mon : sqfreeMonomial (ZMod 2) s.1 * sqfreeMonomial (ZMod 2) s.1 = 0 := by
      rw [sqfreeMonomial_mul, ite_eq_right_iff.mpr fun h ↦ absurd h hnotdisj]
    calc a ^ 2 = a * a := sq a
      _ = (gradedComponentEquiv (ZMod 2) n d ⟨x, hx⟩ s *
            gradedComponentEquiv (ZMod 2) n d ⟨x, hx⟩ s) •
            (sqfreeMonomial (ZMod 2) s.1 * sqfreeMonomial (ZMod 2) s.1) := by
            rw [smul_mul_smul_comm]
      _ = 0 := by rw [hsq_mon, smul_zero]

end SquarefreeBasis

/-! ### Syzygies, trivial syzygies, and first fall degree (`Definition 2.1`) -/

section Syzygies

/-- Homogeneous tuple submodule of total degree `d` for a system of `m` quadratic equations:
multipliers `(g₁, ..., gₘ)` lie in `(S_q)_{d-2}` when `d ≥ 2`, and `⊥` when `d < 2`. -/
def homogTupleSubmodule (F : Type*) [CommRing F] (q n m d : ℕ) :
    Submodule F (Fin m → GradedFieldQuotient F q n) :=
  if 2 ≤ d then
    Submodule.pi Set.univ fun _ ↦ gradedComponent F q n (d - 2)
  else
    ⊥

variable {F : Type*} [CommRing F]

lemma mem_homogTupleSubmodule_iff {q n m d : ℕ}
    {g : Fin m → GradedFieldQuotient F q n} :
    g ∈ homogTupleSubmodule F q n m d ↔
      (2 ≤ d ∧ ∀ i, g i ∈ gradedComponent F q n (d - 2)) ∨ (d < 2 ∧ g = 0) := by
  unfold homogTupleSubmodule
  split_ifs with hd
  · have hnotlt : ¬ d < 2 := not_lt.mpr hd
    simp [hd, hnotlt]
  · have hlt : d < 2 := Nat.lt_of_not_ge hd
    simp [hd, hlt]

/-- The evaluation map `(g₁, ..., gₘ) ↦ ∑ᵢ gᵢ fᵢ` on `S_q^m`. -/
def syzygyEval {q n m : ℕ} (f : Fin m → GradedFieldQuotient F q n) :
    (Fin m → GradedFieldQuotient F q n) →ₗ[GradedFieldQuotient F q n]
      GradedFieldQuotient F q n where
  toFun g := ∑ i, g i * f i
  map_add' g h := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c g := by simp [mul_assoc, Finset.mul_sum]

@[simp]
lemma syzygyEval_apply {q n m : ℕ} (f : Fin m → GradedFieldQuotient F q n)
    (g : Fin m → GradedFieldQuotient F q n) :
    syzygyEval f g = ∑ i, g i * f i := by rfl

/-- The `F`-vector space `Syz(ℱ)_d` of homogeneous syzygies of degree `d`. -/
def syzygySubmodule {q n m : ℕ} (f : Fin m → GradedFieldQuotient F q n) (d : ℕ) :
    Submodule F (Fin m → GradedFieldQuotient F q n) :=
  homogTupleSubmodule F q n m d ⊓ LinearMap.ker ((syzygyEval f).restrictScalars F)

lemma mem_syzygySubmodule_iff {q n m : ℕ} (f : Fin m → GradedFieldQuotient F q n)
    {d : ℕ} {g : Fin m → GradedFieldQuotient F q n} :
    g ∈ syzygySubmodule f d ↔ g ∈ homogTupleSubmodule F q n m d ∧ ∑ i, g i * f i = 0 := by
  simp [syzygySubmodule]

/-- The Koszul syzygy `fⱼ eᵢ - fᵢ eⱼ` in `S_q^m`. -/
def koszulSyzygy {q n m : ℕ} (f : Fin m → GradedFieldQuotient F q n)
    (i j : Fin m) : Fin m → GradedFieldQuotient F q n :=
  Pi.single i (f j) - Pi.single j (f i)

lemma koszulSyzygy_def {q n m : ℕ} (f : Fin m → GradedFieldQuotient F q n) (i j : Fin m) :
    koszulSyzygy f i j = Pi.single i (f j) - Pi.single j (f i) := by rfl

/-- The field-equation (Frobenius) syzygy `fᵢ^{q-1} eᵢ` when `fᵢ^q = 0` and `q ≥ 1`. -/
def fieldSyzygy {q n m : ℕ} (f : Fin m → GradedFieldQuotient F q n)
    (i : Fin m) : Fin m → GradedFieldQuotient F q n := by
  classical
  exact if (f i) ^ q = 0 ∧ 1 ≤ q then Pi.single i ((f i) ^ (q - 1)) else 0

lemma fieldSyzygy_eq_single {q n m : ℕ} (f : Fin m → GradedFieldQuotient F q n)
    (i : Fin m) (hf : (f i) ^ q = 0) (hq : 1 ≤ q) :
    fieldSyzygy f i = Pi.single i ((f i) ^ (q - 1)) := by
  classical
  simp [fieldSyzygy, hf, hq]

lemma fieldSyzygy_reindex {q n m₁ m₂ : ℕ} (σ : Fin m₁ ≃ Fin m₂)
    (f : Fin m₂ → GradedFieldQuotient F q n) (i : Fin m₂) :
    fieldSyzygy f i ∘ σ = fieldSyzygy (f ∘ σ) (σ.symm i) := by
  classical
  ext k
  simp only [Function.comp_apply, fieldSyzygy, σ.apply_symm_apply]
  split_ifs with h1
  · simp only [Pi.single_apply]
    by_cases hk : k = σ.symm i
    · subst hk; simp
    · have hne : σ k ≠ i := fun h ↦ hk (σ.symm_apply_eq.mpr h.symm).symm
      simp [hk, hne]
  · rfl

/-- The `S_q`-submodule `T(ℱ) ⊆ Syz(ℱ)` of trivial syzygies generated by Koszul and
field-equation syzygies. -/
def trivialSyzygyModule {q n m : ℕ} (f : Fin m → GradedFieldQuotient F q n) :
    Submodule (GradedFieldQuotient F q n) (Fin m → GradedFieldQuotient F q n) :=
  Submodule.span (GradedFieldQuotient F q n)
    ((Set.range fun p : Fin m × Fin m ↦ koszulSyzygy f p.1 p.2) ∪
      (Set.range fun i : Fin m ↦ fieldSyzygy f i))

lemma trivialSyzygyModule_def {q n m : ℕ} (f : Fin m → GradedFieldQuotient F q n) :
    trivialSyzygyModule f = Submodule.span (GradedFieldQuotient F q n)
      ((Set.range fun p : Fin m × Fin m ↦ koszulSyzygy f p.1 p.2) ∪
        (Set.range fun i : Fin m ↦ fieldSyzygy f i)) := by rfl

/-- Every trivial syzygy belongs to the kernel of `syzygyEval f`. -/
theorem trivialSyzygyModule_le_ker {q n m : ℕ} (f : Fin m → GradedFieldQuotient F q n) :
    trivialSyzygyModule f ≤ LinearMap.ker (syzygyEval f) := by
  classical
  apply Submodule.span_le.mpr
  rintro g (⟨⟨i, j⟩, rfl⟩ | ⟨i, rfl⟩)
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, syzygyEval_apply, koszulSyzygy, Pi.sub_apply,
      sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, syzygyEval_apply, fieldSyzygy]
    split_ifs with h
    · simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, ← pow_succ]
      rcases h with ⟨hfq, hq⟩
      rwa [Nat.sub_add_cancel hq]
    · simp

/-- The degree-`d` trivial syzygy space `T(ℱ)_d = T(ℱ) ∩ Syz(ℱ)_d` (`main.tex:336`). -/
def trivialSyzygySubmodule {q n m : ℕ}
    (f : Fin m → GradedFieldQuotient F q n) (d : ℕ) :
    Submodule F (Fin m → GradedFieldQuotient F q n) :=
  (trivialSyzygyModule f).restrictScalars F ⊓ syzygySubmodule f d

lemma mem_trivialSyzygySubmodule_iff {q n m : ℕ}
    (f : Fin m → GradedFieldQuotient F q n) {d : ℕ} {g : Fin m → GradedFieldQuotient F q n} :
    g ∈ trivialSyzygySubmodule f d ↔ g ∈ trivialSyzygyModule f ∧ g ∈ syzygySubmodule f d :=
  Iff.rfl

lemma trivialSyzygySubmodule_le_syzygySubmodule {q n m : ℕ}
    (f : Fin m → GradedFieldQuotient F q n) (d : ℕ) :
    trivialSyzygySubmodule f d ≤ syzygySubmodule f d :=
  inf_le_right

/-- The quotient space `Syz(ℱ)_d / T(ℱ)_d` measuring non-trivial degree-`d` syzygies. -/
abbrev syzygyQuotient {q n m : ℕ} (f : Fin m → GradedFieldQuotient F q n) (d : ℕ) : Type _ :=
  ↥(syzygySubmodule f d) ⧸
    (trivialSyzygySubmodule f d).comap (syzygySubmodule f d).subtype

lemma nontrivial_syzygyQuotient_iff {q n m : ℕ}
    (f : Fin m → GradedFieldQuotient F q n) (d : ℕ) :
    Nontrivial (syzygyQuotient f d) ↔ trivialSyzygySubmodule f d < syzygySubmodule f d := by
  rw [Submodule.Quotient.nontrivial_iff]
  constructor
  · intro hne
    refine lt_of_le_of_ne inf_le_right fun heq ↦ hne ?_
    ext ⟨x, _⟩
    simp [heq]
  · intro hlt htop
    rcases IsConcreteLE.exists_of_lt hlt with ⟨x, hxS, hxT⟩
    have hmem : (⟨x, hxS⟩ : syzygySubmodule f d) ∈
        (trivialSyzygySubmodule f d).comap (syzygySubmodule f d).subtype := by
      rw [htop]; trivial
    exact hxT hmem

/-- The first fall degree `d_fall = min { d ∈ ℕ | Syz(ℱ)_d / T_d(ℱ) ≠ 0 }` (`main.tex:331-337`). -/
def firstFallDegree {q n m : ℕ} (f : Fin m → GradedFieldQuotient F q n) : ℕ :=
  sInf { d : ℕ | Nontrivial (syzygyQuotient f d) }

lemma firstFallDegree_def {q n m : ℕ} (f : Fin m → GradedFieldQuotient F q n) :
    firstFallDegree f = sInf { d : ℕ | Nontrivial (syzygyQuotient f d) } := by rfl

end Syzygies

/-! ### Fully quadratic and Oil-and-Vinegar polynomials (`eq:OV`) -/

section OilVinegar

private lemma finsupp_eq_zero_of_degree_lt_one {n : ℕ} {d : Fin n →₀ ℕ} (hd : d.degree < 1) :
    d = 0 := by
  ext i
  by_contra hne
  have hmem : i ∈ d.support := Finsupp.mem_support_iff.mpr hne
  have hle : d i ≤ d.degree := by
    rw [Finsupp.degree_apply]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
  have hpos : 0 < d i := Nat.pos_of_ne_zero hne
  omega

private lemma finsupp_eq_single_of_degree_eq_one {n : ℕ} {d : Fin n →₀ ℕ} (hd : d.degree = 1) :
    ∃ i : Fin n, d = Finsupp.single i 1 := by
  have hsupp : d.support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hemp
    simp [hemp] at hd
  rcases hsupp with ⟨i, hi_mem⟩
  refine ⟨i, ?_⟩
  ext j
  by_cases hji : j = i
  · subst hji
    have hpos : 0 < d j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi_mem)
    have hle : d j ≤ d.degree := by
      rw [Finsupp.degree_apply]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi_mem
    simp; omega
  · by_contra hne
    have hne' : d j ≠ 0 := by simpa [hji] using hne
    have hmemj : j ∈ d.support := Finsupp.mem_support_iff.mpr hne'
    have hsum : d i + d j ≤ d.degree := by
      rw [Finsupp.degree_apply, ← Finset.sum_pair (Ne.symm hji)]
      exact Finset.sum_le_sum_of_subset fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption
    have hposi : 0 < d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi_mem)
    have hposj : 0 < d j := Nat.pos_of_ne_zero hne'
    omega

private lemma monomial_single_one_eq {R : Type*} [CommSemiring R] {n : ℕ}
    (i : Fin n) (c : R) :
    monomial (Finsupp.single i 1) c = C c * X i := by
  rw [X, C_apply, monomial_mul_monomial, zero_add, mul_one]

private lemma monomial_single_add_single_eq {R : Type*} [CommSemiring R] {n : ℕ}
    (i j : Fin n) (c : R) :
    monomial (Finsupp.single i 1 + Finsupp.single j 1) c = C c * X i * X j := by
  rw [X, X, C_apply, monomial_mul_monomial, monomial_mul_monomial, zero_add, mul_one, mul_one]

private lemma totalDegree_monomial_le_degree {R : Type*} [CommSemiring R] {n : ℕ}
    (s : Fin n →₀ ℕ) (c : R) :
    (monomial s c).totalDegree ≤ s.degree := by
  rw [totalDegree]
  refine Finset.sup_le fun m hm ↦ ?_
  have hm_eq := Finset.mem_singleton.mp (support_monomial_subset hm)
  subst hm_eq
  rfl

private lemma totalDegree_X_le_one {R : Type*} [CommSemiring R] {n : ℕ} (i : Fin n) :
    (X i : MvPolynomial (Fin n) R).totalDegree ≤ 1 := by
  rw [X]
  exact (totalDegree_monomial_le_degree (Finsupp.single i 1) 1).trans (by simp)

/-- A multivariate polynomial is fully quadratic if its total degree is at most `2`. -/
def IsFullyQuadratic {R : Type*} [CommSemiring R] {n : ℕ} (p : MvPolynomial (Fin n) R) : Prop :=
  p.totalDegree ≤ 2

@[simp]
lemma isFullyQuadratic_iff {R : Type*} [CommSemiring R] {n : ℕ} {p : MvPolynomial (Fin n) R} :
    IsFullyQuadratic p ↔ p.totalDegree ≤ 2 := Iff.rfl

/-- Number of oil-variable factors (indices `i ≥ v`, counted with multiplicity) in an exponent
vector `d : Fin n →₀ ℕ`. -/
def oilDegree {n : ℕ} (v : ℕ) (d : Fin n →₀ ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n ↦ v ≤ i.1)).sum fun i ↦ d i

lemma oilDegree_def {n : ℕ} (v : ℕ) (d : Fin n →₀ ℕ) :
    oilDegree v d = (Finset.univ.filter (fun i : Fin n ↦ v ≤ i.1)).sum fun i ↦ d i := by rfl

@[simp]
lemma oilDegree_zero {n : ℕ} (v : ℕ) : oilDegree v (0 : Fin n →₀ ℕ) = 0 := by
  simp [oilDegree]

lemma oilDegree_add {n : ℕ} (v : ℕ) (d₁ d₂ : Fin n →₀ ℕ) :
    oilDegree v (d₁ + d₂) = oilDegree v d₁ + oilDegree v d₂ := by
  simp [oilDegree, Finset.sum_add_distrib]

@[simp]
lemma oilDegree_single {n : ℕ} (v : ℕ) (i : Fin n) (k : ℕ) :
    oilDegree v (Finsupp.single i k) = if v ≤ i.1 then k else 0 := by
  classical
  simp [oilDegree, Finsupp.single_apply]

/-- An Oil-and-Vinegar (OV) polynomial with `v` vinegar variables (`0, ..., v - 1`) and `n - v`
oil variables (`v, ..., n - 1`) has total degree at most `2` and no quadratic oil-oil monomial
`xᵢ xⱼ` with `i, j ≥ v` (`main.tex:348-352`). -/
def IsOilVinegar {R : Type*} [CommSemiring R] {n : ℕ} (v : ℕ)
    (p : MvPolynomial (Fin n) R) : Prop :=
  p.totalDegree ≤ 2 ∧ ∀ d ∈ p.support, oilDegree v d ≤ 1

lemma isOilVinegar_def {R : Type*} [CommSemiring R] {n : ℕ} (v : ℕ)
    (p : MvPolynomial (Fin n) R) :
    IsOilVinegar v p ↔ p.totalDegree ≤ 2 ∧ ∀ d ∈ p.support, oilDegree v d ≤ 1 := Iff.rfl

lemma IsOilVinegar.isFullyQuadratic {R : Type*} [CommSemiring R] {n v : ℕ}
    {p : MvPolynomial (Fin n) R} (hp : IsOilVinegar v p) : IsFullyQuadratic p :=
  hp.1

@[simp]
lemma isOilVinegar_zero {R : Type*} [CommSemiring R] {n : ℕ} (v : ℕ) :
    IsOilVinegar v (0 : MvPolynomial (Fin n) R) :=
  ⟨by simp, by simp⟩

lemma isOilVinegar_add {R : Type*} [CommSemiring R] {n v : ℕ}
    {p q : MvPolynomial (Fin n) R} (hp : IsOilVinegar v p) (hq : IsOilVinegar v q) :
    IsOilVinegar v (p + q) := by
  classical
  refine ⟨(totalDegree_add p q).trans (max_le hp.1 hq.1), fun d hd ↦ ?_⟩
  rcases Finset.mem_union.mp (support_add hd) with hdp | hdq
  · exact hp.2 d hdp
  · exact hq.2 d hdq

lemma isOilVinegar_smul {R : Type*} [CommSemiring R] {n v : ℕ}
    (c : R) {p : MvPolynomial (Fin n) R} (hp : IsOilVinegar v p) :
    IsOilVinegar v (c • p) :=
  ⟨totalDegree_smul_le c p |>.trans hp.1, fun d hd ↦ hp.2 d (support_smul hd)⟩

/-- Explicit Oil-and-Vinegar polynomial constructed from quadratic coefficients `α`, linear
coefficients `β`, and constant `γ` as in Equation `(1)` (`main.tex:349`). -/
def mkOilVinegarPoly {R : Type*} [CommSemiring R] {n v : ℕ} (hv : v ≤ n)
    (α : Fin n → Fin v → R) (β : Fin n → R) (γ : R) : MvPolynomial (Fin n) R :=
  (∑ i : Fin n, ∑ j : Fin v, C (α i j) * X i * X (Fin.castLE hv j)) +
    (∑ i : Fin n, C (β i) * X i) + C γ

/-- Equivalence between `IsOilVinegar v p` and the explicit double-sum representation of
Equation `(1)` (`main.tex:348-351`). -/
theorem isOilVinegar_iff_exists_sum {R : Type*} [CommSemiring R] {n v : ℕ} (hv : v ≤ n)
    (p : MvPolynomial (Fin n) R) :
    IsOilVinegar v p ↔
      ∃ (α : Fin n → Fin v → R) (β : Fin n → R) (γ : R),
        p = mkOilVinegarPoly hv α β γ := by
  classical
  constructor
  · rintro ⟨hdeg, hoil⟩
    have hterm : ∀ d ∈ p.support, ∃ (α : Fin n → Fin v → R) (β : Fin n → R) (γ : R),
        monomial d (p.coeff d) = mkOilVinegarPoly hv α β γ := by
      intro d hd
      have hdd : d.degree ≤ 2 := le_totalDegree hd |>.trans hdeg
      have hod : oilDegree v d ≤ 1 := hoil d hd
      rcases Nat.lt_trichotomy d.degree 1 with hd0 | hd1 | hd2
      · have hd_zero := finsupp_eq_zero_of_degree_lt_one hd0
        subst hd_zero
        refine ⟨0, 0, p.coeff 0, ?_⟩
        simp [mkOilVinegarPoly]
      · rcases finsupp_eq_single_of_degree_eq_one hd1 with ⟨i, rfl⟩
        refine ⟨0, Pi.single i (p.coeff (Finsupp.single i 1)), 0, ?_⟩
        rw [monomial_single_one_eq]
        simp only [mkOilVinegarPoly, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero,
          zero_add, add_zero]
        symm
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [Pi.single_eq_of_ne hki]
        · intro habs; exact absurd (Finset.mem_univ i) habs
      · have hd_eq2 : d.degree = 2 := by omega
        have hvin : ∃ j : Fin n, j.1 < v ∧ 0 < d j := by
          by_contra! hall
          have heq : d.degree = oilDegree v d := by
            have huniv : d.degree = ∑ k : Fin n, d k := by
              rw [Finsupp.degree_apply]
              exact Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦
                Finsupp.notMem_support_iff.mp hk
            rw [huniv, oilDegree]
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro k _ hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk
            exact Nat.eq_zero_of_le_zero (hall k hk)
          omega
        rcases hvin with ⟨j₀, hj₀v, hj₀pos⟩
        set d' := d - Finsupp.single j₀ 1
        have hd'_deg : d'.degree = 1 := by
          have hadd : d = d' + Finsupp.single j₀ 1 := by
            ext k; simp only [d', Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
            split_ifs with hkj
            · subst hkj; omega
            · omega
          have := congrArg Finsupp.degree hadd
          rw [map_add, Finsupp.degree_single] at this
          omega
        rcases finsupp_eq_single_of_degree_eq_one hd'_deg with ⟨i₀, hi₀⟩
        let jv : Fin v := ⟨j₀.1, hj₀v⟩
        have hd_sum : d = Finsupp.single i₀ 1 + Finsupp.single (Fin.castLE hv jv) 1 := by
          rw [← hi₀]
          ext k; simp only [d', Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply,
            Fin.castLE, jv]
          split_ifs with hkj
          · subst hkj; omega
          · omega
        refine ⟨fun i j ↦ if i = i₀ ∧ j = jv then p.coeff d else 0, 0, 0, ?_⟩
        simp only [mkOilVinegarPoly, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero,
          add_zero]
        rw [Finset.sum_eq_single i₀]
        · rw [Finset.sum_eq_single jv]
          · simp only [and_self, ↓reduceIte]
            rw [hd_sum, monomial_single_add_single_eq]
          · intro j _ hj; simp [hj]
          · intro habs; exact absurd (Finset.mem_univ jv) habs
        · intro i _ hi
          apply Finset.sum_eq_zero
          intro j _; simp [hi]
        · intro habs; exact absurd (Finset.mem_univ i₀) habs
    choose αf βf γf hmon using
      fun (d : { d // d ∈ p.support }) ↦ hterm d.1 d.2
    refine ⟨fun i j ↦ ∑ d : { d // d ∈ p.support }, αf d i j,
            fun i ↦ ∑ d : { d // d ∈ p.support }, βf d i,
            ∑ d : { d // d ∈ p.support }, γf d, ?_⟩
    conv_lhs => rw [p.as_sum]
    rw [← Finset.sum_attach p.support]
    have hsum_eq : ∑ d ∈ p.support.attach, monomial d.1 (p.coeff d.1) =
        ∑ d : { d // d ∈ p.support }, mkOilVinegarPoly hv (αf d) (βf d) (γf d) := by
      rw [Finset.univ_eq_attach]
      exact Finset.sum_congr rfl fun d _ ↦ hmon d
    rw [hsum_eq]
    simp only [mkOilVinegarPoly, map_sum, Finset.sum_mul]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
  · rintro ⟨α, β, γ, rfl⟩
    have hquad : ∀ (i : Fin n) (j : Fin v),
        IsOilVinegar v (C (α i j) * X i * X (Fin.castLE hv j)) := by
      intro i j
      have h1 : (C (α i j) * X i * X (Fin.castLE hv j)).totalDegree ≤ 2 := by
        have ha : (C (α i j) : MvPolynomial (Fin n) R).totalDegree ≤ 0 := by simp
        have hxi := totalDegree_X_le_one (R := R) i
        have hxj := totalDegree_X_le_one (R := R) (Fin.castLE hv j)
        have hax := totalDegree_mul (C (α i j)) (X i)
        have haxj := totalDegree_mul (C (α i j) * X i) (X (Fin.castLE hv j))
        omega
      refine ⟨h1, fun d hd ↦ ?_⟩
      rw [← monomial_single_add_single_eq] at hd
      have hd_eq := Finset.mem_singleton.mp (support_monomial_subset hd)
      subst hd_eq
      rw [oilDegree_add, oilDegree_single, oilDegree_single]
      have hjv : ¬ v ≤ (Fin.castLE hv j).1 := not_le.mpr j.2
      simp only [hjv, ↓reduceIte, add_zero]
      split_ifs <;> omega
    have hlin : ∀ i : Fin n, IsOilVinegar v (C (β i) * X i) := by
      intro i
      have h1 : (C (β i) * X i).totalDegree ≤ 2 := by
        have hb : (C (β i) : MvPolynomial (Fin n) R).totalDegree ≤ 0 := by simp
        have hxi := totalDegree_X_le_one (R := R) i
        have hbx := totalDegree_mul (C (β i)) (X i)
        omega
      refine ⟨h1, fun d hd ↦ ?_⟩
      rw [← monomial_single_one_eq] at hd
      have hd_eq := Finset.mem_singleton.mp (support_monomial_subset hd)
      subst hd_eq
      rw [oilDegree_single]; split_ifs <;> omega
    have hconst : IsOilVinegar v (C γ : MvPolynomial (Fin n) R) := by
      refine ⟨by simp, fun d hd ↦ ?_⟩
      have hd_eq := Finset.mem_singleton.mp (support_monomial_subset hd)
      subst hd_eq; simp
    unfold mkOilVinegarPoly
    have hsum1 : IsOilVinegar v
        (∑ i : Fin n, ∑ j : Fin v, C (α i j) * X i * X (Fin.castLE hv j)) := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | insert i s his ih =>
        rw [Finset.sum_insert his]
        refine isOilVinegar_add ?_ ih
        induction (Finset.univ : Finset (Fin v)) using Finset.induction_on with
        | empty => simp
        | insert j t hjt iht =>
          rw [Finset.sum_insert hjt]
          exact isOilVinegar_add (hquad i j) iht
    have hsum2 : IsOilVinegar v (∑ i : Fin n, C (β i) * X i) := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | insert i s his ih =>
        rw [Finset.sum_insert his]
        exact isOilVinegar_add (hlin i) ih
    exact isOilVinegar_add (isOilVinegar_add hsum1 hsum2) hconst

end OilVinegar

/-! ### Polar form of quadratic polynomials over `𝔽₂` (`eq:polar`) -/

section PolarForm

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma pi_zmod2_add_self {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  ext i
  exact zmod2_add_self (x i)

/-- The unshifted polar expression `q'(x, y) = q(x + y) + q(x) + q(y)` from Equation `(2)`
(`main.tex:358`). -/
def rawPolarForm {n : ℕ} (q : (Fin n → ZMod 2) → ZMod 2)
    (x y : Fin n → ZMod 2) : ZMod 2 :=
  q (x + y) + q x + q y

lemma rawPolarForm_def {n : ℕ} (q : (Fin n → ZMod 2) → ZMod 2)
    (x y : Fin n → ZMod 2) :
    rawPolarForm q x y = q (x + y) + q x + q y := by rfl

/-- The normalized polar form `q(x + y) + q(x) + q(y) + q(0)` over `𝔽₂`, which agrees with
`rawPolarForm` whenever `q(0) = 0`. -/
def polarForm {n : ℕ} (q : (Fin n → ZMod 2) → ZMod 2)
    (x y : Fin n → ZMod 2) : ZMod 2 :=
  q (x + y) + q x + q y + q 0

lemma polarForm_def {n : ℕ} (q : (Fin n → ZMod 2) → ZMod 2)
    (x y : Fin n → ZMod 2) :
    polarForm q x y = q (x + y) + q x + q y + q 0 := by rfl

lemma rawPolarForm_eq_polarForm_add_zero {n : ℕ} (q : (Fin n → ZMod 2) → ZMod 2)
    (x y : Fin n → ZMod 2) :
    rawPolarForm q x y = polarForm q x y + q 0 := by
  simp only [rawPolarForm, polarForm, add_assoc]
  rw [zmod2_add_self, add_zero]

lemma rawPolarForm_eq_polarForm_of_map_zero {n : ℕ} {q : (Fin n → ZMod 2) → ZMod 2}
    (hq0 : q 0 = 0) : rawPolarForm q = polarForm q := by
  ext x y
  simp [rawPolarForm, polarForm, hq0]

lemma rawPolarForm_symm {n : ℕ} (q : (Fin n → ZMod 2) → ZMod 2)
    (x y : Fin n → ZMod 2) : rawPolarForm q x y = rawPolarForm q y x := by
  simp only [rawPolarForm, add_comm x y]
  ring

lemma polarForm_symm {n : ℕ} (q : (Fin n → ZMod 2) → ZMod 2)
    (x y : Fin n → ZMod 2) : polarForm q x y = polarForm q y x := by
  simp only [polarForm, add_comm x y]
  ring

@[simp]
lemma polarForm_self {n : ℕ} (q : (Fin n → ZMod 2) → ZMod 2) (x : Fin n → ZMod 2) :
    polarForm q x x = 0 := by
  simp only [polarForm, pi_zmod2_add_self]
  calc q 0 + q x + q x + q 0 = (q 0 + q 0) + (q x + q x) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

lemma rawPolarForm_self {n : ℕ} {q : (Fin n → ZMod 2) → ZMod 2} (hq0 : q 0 = 0)
    (x : Fin n → ZMod 2) : rawPolarForm q x x = 0 := by
  rw [rawPolarForm_eq_polarForm_of_map_zero hq0, polarForm_self]

/-- Predicate that a two-variable map `B : 𝔽₂^n → 𝔽₂^n → 𝔽₂` is `𝔽₂`-bilinear. -/
def IsBilinearZMod2 {n : ℕ} (B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2) : Prop :=
  (∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y) ∧
  (∀ c x y, B (c • x) y = c * B x y) ∧
  (∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂) ∧
  (∀ c x y, B x (c • y) = c * B x y)

/-- For any quadratic polynomial `p` over `𝔽₂`, the normalized polar form of `x ↦ eval x p` is a
symmetric `𝔽₂`-bilinear form. -/
def polarBilinForm {n : ℕ} (p : MvPolynomial (Fin n) (ZMod 2))
    (hp : IsFullyQuadratic p) : LinearMap.BilinForm (ZMod 2) (Fin n → ZMod 2) := by
  have hlin : IsBilinearZMod2 (polarForm fun x ↦ eval x p) := by
    have hadd_left : ∀ (q : MvPolynomial (Fin n) (ZMod 2)), q.totalDegree ≤ 2 →
        ∀ x₁ x₂ y : Fin n → ZMod 2,
          polarForm (fun x ↦ eval x q) (x₁ + x₂) y =
            polarForm (fun x ↦ eval x q) x₁ y + polarForm (fun x ↦ eval x q) x₂ y := by
      intro q hq x₁ x₂ y
      have hmon : ∀ d : Fin n →₀ ℕ, d.degree ≤ 2 → ∀ c : ZMod 2,
          polarForm (fun x ↦ eval x (monomial d c)) (x₁ + x₂) y =
            polarForm (fun x ↦ eval x (monomial d c)) x₁ y +
              polarForm (fun x ↦ eval x (monomial d c)) x₂ y := by
        intro d hd c
        rcases Nat.lt_trichotomy d.degree 1 with hd0 | hd1 | hd2
        · have hd_zero := finsupp_eq_zero_of_degree_lt_one hd0
          subst hd_zero
          simp only [polarForm, monomial_zero', eval_C]
          fin_cases c <;> decide
        · rcases finsupp_eq_single_of_degree_eq_one hd1 with ⟨i, rfl⟩
          rw [monomial_single_one_eq]
          simp only [polarForm, map_mul, eval_C, eval_X, Pi.add_apply, Pi.zero_apply, mul_zero,
            add_zero]
          have hlin0 : ∀ u v : ZMod 2, c * (u + v) + c * u + c * v = 0 := by
            intro u v
            calc c * (u + v) + c * u + c * v = (c * u + c * u) + (c * v + c * v) := by ring
              _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]
          rw [hlin0, hlin0, hlin0, add_zero]
        · have hd_eq2 : d.degree = 2 := by omega
          have hsupp : d.support.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hemp
            simp [hemp] at hd_eq2
          rcases hsupp with ⟨i, hi_mem⟩
          have hipos : 0 < d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi_mem)
          set d' := d - Finsupp.single i 1
          have hd'_deg : d'.degree = 1 := by
            have hadd : d = d' + Finsupp.single i 1 := by
              ext k; simp only [d', Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
              split_ifs with hki
              · subst hki; omega
              · omega
            have := congrArg Finsupp.degree hadd
            rw [map_add, Finsupp.degree_single] at this
            omega
          rcases finsupp_eq_single_of_degree_eq_one hd'_deg with ⟨j, hj⟩
          have hd_sum : d = Finsupp.single i 1 + Finsupp.single j 1 := by
            rw [← hj]
            ext k; simp only [d', Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
            split_ifs with hki
            · subst hki; omega
            · omega
          rw [hd_sum, monomial_single_add_single_eq]
          simp only [polarForm, map_mul, eval_C, eval_X, Pi.add_apply, Pi.zero_apply, mul_zero,
            add_zero]
          generalize x₁ i = a₁, x₂ i = a₂, y i = b₁, x₁ j = u₁, x₂ j = u₂, y j = b₂
          fin_cases c <;> fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;>
            fin_cases u₁ <;> fin_cases u₂ <;> fin_cases b₂ <;> decide
      have hsum_pol : ∀ (s : Finset (Fin n →₀ ℕ))
          (f : (Fin n →₀ ℕ) → MvPolynomial (Fin n) (ZMod 2)) (z₁ z₂ : Fin n → ZMod 2),
          polarForm (fun x ↦ eval x (∑ d ∈ s, f d)) z₁ z₂ =
            ∑ d ∈ s, polarForm (fun x ↦ eval x (f d)) z₁ z₂ := by
        intro s f z₁ z₂
        simp only [polarForm, map_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      conv_lhs => rw [q.as_sum]
      conv_rhs => rw [q.as_sum]
      rw [hsum_pol, hsum_pol, hsum_pol, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d hd ↦ hmon d ((le_totalDegree hd).trans hq) (q.coeff d)
    have hsmul_left : ∀ c (x y : Fin n → ZMod 2),
        polarForm (fun z ↦ eval z p) (c • x) y = c * polarForm (fun z ↦ eval z p) x y := by
      intro c x y
      fin_cases c
      · change polarForm (fun z ↦ eval z p) ((0 : ZMod 2) • x) y =
            0 * polarForm (fun z ↦ eval z p) x y
        rw [zero_smul, zero_mul]
        simp only [polarForm, zero_add]
        calc eval y p + eval 0 p + eval y p + eval 0 p =
            (eval y p + eval y p) + (eval 0 p + eval 0 p) := by ring
          _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]
      · change polarForm (fun z ↦ eval z p) ((1 : ZMod 2) • x) y =
            1 * polarForm (fun z ↦ eval z p) x y
        rw [one_smul, one_mul]
    refine ⟨hadd_left p hp, hsmul_left, fun x y₁ y₂ ↦ ?_, fun c x y ↦ ?_⟩
    · rw [polarForm_symm, hadd_left p hp y₁ y₂ x, polarForm_symm _ y₁, polarForm_symm _ y₂]
    · rw [polarForm_symm, hsmul_left c y x, polarForm_symm]
  exact LinearMap.mk₂ (ZMod 2) (polarForm fun x ↦ eval x p) hlin.1 hlin.2.1 hlin.2.2.1 hlin.2.2.2

@[simp]
lemma polarBilinForm_apply {n : ℕ} (p : MvPolynomial (Fin n) (ZMod 2))
    (hp : IsFullyQuadratic p) (x y : Fin n → ZMod 2) :
    polarBilinForm p hp x y = polarForm (fun z ↦ eval z p) x y := by rfl

/-- The unshifted polar expression `q(x + y) + q(x) + q(y)` of a quadratic polynomial `p` over `𝔽₂`
is `𝔽₂`-bilinear if and only if its constant term `p(0)` vanishes (`main.tex:358-363`). -/
theorem isBilinear_rawPolarForm_iff {n : ℕ} (p : MvPolynomial (Fin n) (ZMod 2))
    (hp : IsFullyQuadratic p) :
    IsBilinearZMod2 (rawPolarForm fun x ↦ eval x p) ↔ eval 0 p = 0 := by
  constructor
  · intro hbil
    have h0 := hbil.2.1 0 0 0
    simp only [zero_smul, zero_mul, rawPolarForm, add_zero] at h0
    have h3 : eval 0 p + eval 0 p + eval 0 p = eval 0 p := by
      rw [zmod2_add_self, zero_add]
    rwa [h3] at h0
  · intro hp0
    rw [rawPolarForm_eq_polarForm_of_map_zero hp0]
    let B := polarBilinForm p hp
    exact ⟨fun x₁ x₂ y ↦ B.add_left x₁ x₂ y,
           fun c x y ↦ B.smul_left c x y,
           fun x y₁ y₂ ↦ B.add_right x y₁ y₂,
           fun c x y ↦ B.smul_right c x y⟩

end PolarForm

/-! ### Macaulay matrix at degree `d` (`main.tex:374-378`) -/

section MacaulayMatrix

/-- Exponent vectors in `n` variables of total degree at most `d`. -/
abbrev MonomialsUpTo (n d : ℕ) : Type :=
  { μ : Fin n →₀ ℕ // μ.degree ≤ d }

/-- Equivalence embedding `MonomialsUpTo n d` into bounded functions `Fin n → Fin (d + 1)`. -/
def monomialsUpToEmbed (n d : ℕ) : MonomialsUpTo n d → (Fin n → Fin (d + 1)) :=
  fun μ i ↦ ⟨μ.1 i, Nat.lt_succ_of_le <| by
    have hdeg : μ.1.degree ≤ d := μ.2
    rw [Finsupp.degree_apply] at hdeg
    by_cases hi : μ.1 i = 0
    · omega
    · exact le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hi)) hdeg⟩

lemma monomialsUpToEmbed_injective (n d : ℕ) :
    Function.Injective (monomialsUpToEmbed n d) := by
  intro μ₁ μ₂ h
  apply Subtype.ext
  ext i
  exact congrArg Fin.val (congrFun h i)

/-- Finite-type instance for `MonomialsUpTo n d`. -/
instance instFintypeMonomialsUpTo (n d : ℕ) : Fintype (MonomialsUpTo n d) :=
  Fintype.ofInjective (monomialsUpToEmbed n d) (monomialsUpToEmbed_injective n d)

/-- The Macaulay matrix `M_d` at degree `d` for a system `f` of `m` polynomials in `n` variables:
rows are indexed by pairs `(h, μ)` of an equation index `h` and a multiplier monomial `μ` of degree
at most `d - 2`, and columns by monomials `ν` of degree at most `d` (`main.tex:374-378`). -/
def macaulayMatrix {R : Type*} [CommSemiring R] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) R) (d : ℕ) :
    Matrix (Fin m × MonomialsUpTo n (d - 2)) (MonomialsUpTo n d) R :=
  Matrix.of fun r ν ↦ (monomial r.2.1 (1 : R) * f r.1).coeff ν.1

@[simp]
lemma macaulayMatrix_apply {R : Type*} [CommSemiring R] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) R) (d : ℕ)
    (r : Fin m × MonomialsUpTo n (d - 2)) (ν : MonomialsUpTo n d) :
    macaulayMatrix f d r ν = (monomial r.2.1 (1 : R) * f r.1).coeff ν.1 := by rfl

/-- When `2 ≤ d` and every `f h` is quadratic (`totalDegree ≤ 2`), linear combinations of the rows
of `macaulayMatrix f d` compute exact polynomial coefficients of `∑_{h, μ} c(h, μ) x^μ f_h`. -/
theorem macaulayMatrix_vecMul_eq_coeff {R : Type*} [CommRing R] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) R) (hf : ∀ h, IsFullyQuadratic (f h))
    {d : ℕ} (hd : 2 ≤ d)
    (c : Fin m × MonomialsUpTo n (d - 2) → R)
    (p : MvPolynomial (Fin n) R)
    (hp : p = ∑ r : Fin m × MonomialsUpTo n (d - 2), c r • (monomial r.2.1 (1 : R) * f r.1)) :
    p.totalDegree ≤ d ∧ ∀ ν : MonomialsUpTo n d, (c ᵥ* macaulayMatrix f d) ν = p.coeff ν.1 := by
  refine ⟨?_, fun ν ↦ ?_⟩
  · subst hp
    have hsum_le : ∀ s : Finset (Fin m × MonomialsUpTo n (d - 2)),
        (∑ r ∈ s, c r • (monomial r.2.1 (1 : R) * f r.1)).totalDegree ≤ d := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert r t hrt ih =>
        rw [Finset.sum_insert hrt]
        refine (totalDegree_add _ _).trans (max_le ?_ ih)
        refine (totalDegree_smul_le _ _).trans ((totalDegree_mul _ _).trans ?_)
        have hmon : (monomial r.2.1 (1 : R)).totalDegree ≤ d - 2 :=
          (totalDegree_monomial_le_degree r.2.1 1).trans r.2.2
        have hfh : (f r.1).totalDegree ≤ 2 := hf r.1
        omega
    exact hsum_le Finset.univ
  · subst hp
    simp [Matrix.vecMul, dotProduct]

end MacaulayMatrix

end Papers.arxiv_2405_08375

end
