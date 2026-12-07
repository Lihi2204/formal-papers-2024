module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvatore Mercuri, "Formalising the local
   compactness of the adele ring", arXiv:2405.19270 (v4), https://arxiv.org/abs/2405.19270, DOI:
   https://doi.org/10.46298/afm.14840. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Product Spaces of `v`-Adic Completions and Integral Adeles

This module formalizes the product and subtype topological ring carriers of Section 5.2.2 ("The
finite `S`-adele ring") of Salvatore Mercuri, *Formalising the local compactness of the adele ring*
(`arXiv:2405.19270v4`).

Given a Dedekind domain `R` with field of fractions `K` and a finite set `S` of height-one primes
of `R`, we define the full product `ProdAdicCompletions R K` (`∏_v K_v`), the split product
`ProdAdicCompletions.FinsetProd R K S` (`∏_{v ∈ S} K_v × ∏_{v ∉ S} K_v`), the mixed product
`FinsetIntegralAdeles R K S` (`∏_{v ∈ S} K_v × ∏_{v ∉ S} 𝒪_v`), and the subtype
`FinsetIntegralAdeles.Subtype R K S` (`widehat{𝒪}_S`), together with their commutative ring,
topological ring, Hausdorff, and `R`-algebra instances and componentwise evaluation lemmas.

## Main declarations

* `Papers.arxiv_2405_19270.ProdAdicCompletions`: the full product `∏_v K_v` of `v`-adic
  completions over all height-one primes `v` of `R`.
* `Papers.arxiv_2405_19270.ProdAdicCompletions.FinsetProd`: the split product
  `∏_{v ∈ S} K_v × ∏_{v ∉ S} K_v`.
* `Papers.arxiv_2405_19270.FinsetIntegralAdeles`: the product `∏_{v ∈ S} K_v × ∏_{v ∉ S} 𝒪_v`.
* `Papers.arxiv_2405_19270.FinsetIntegralAdeles.Subtype`: the subtype `widehat{𝒪}_S` of
  `ProdAdicCompletions.FinsetProd R K S` integral outside `S`.

## Source correspondence

* `sections/locallycompact.tex` (Section 5.2.2, Figure 1): `ProdAdicCompletions`,
  `ProdAdicCompletions.FinsetProd`, `FinsetIntegralAdeles`, and `FinsetIntegralAdeles.Subtype`.
-/

@[expose] public section

namespace Papers.arxiv_2405_19270

open IsDedekindDomain

/-- The full Cartesian product `∏_v K_v` of the `v`-adic completions of `K` over all height-one
primes `v` of `R`. -/
def ProdAdicCompletions (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] : Type _ :=
  (v : HeightOneSpectrum R) → v.adicCompletion K

@[macro_inline]
instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] :
    DFunLike (ProdAdicCompletions R K) (HeightOneSpectrum R) (fun v ↦ v.adicCompletion K) where
  coe x := x
  coe_injective _ _ h := h

/-- Two elements of `ProdAdicCompletions R K` are equal if and only if they agree at every
height-one prime `v`. -/
@[ext]
theorem ProdAdicCompletions.ext {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {x y : ProdAdicCompletions R K}
    (h : ∀ v, x v = y v) : x = y :=
  funext h

noncomputable instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] :
    CommRing (ProdAdicCompletions R K) :=
  inferInstanceAs (CommRing ((v : HeightOneSpectrum R) → v.adicCompletion K))

noncomputable instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] :
    TopologicalSpace (ProdAdicCompletions R K) :=
  inferInstanceAs (TopologicalSpace ((v : HeightOneSpectrum R) → v.adicCompletion K))

noncomputable instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] :
    IsTopologicalRing (ProdAdicCompletions R K) :=
  inferInstanceAs (IsTopologicalRing ((v : HeightOneSpectrum R) → v.adicCompletion K))

instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] :
    T2Space (ProdAdicCompletions R K) :=
  inferInstanceAs (T2Space ((v : HeightOneSpectrum R) → v.adicCompletion K))

noncomputable instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] :
    Algebra R (ProdAdicCompletions R K) :=
  inferInstanceAs (Algebra R ((v : HeightOneSpectrum R) → v.adicCompletion K))

noncomputable instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] :
    Algebra K (ProdAdicCompletions R K) :=
  inferInstanceAs (Algebra K ((v : HeightOneSpectrum R) → v.adicCompletion K))

instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] :
    IsScalarTower R K (ProdAdicCompletions R K) :=
  inferInstanceAs (IsScalarTower R K ((v : HeightOneSpectrum R) → v.adicCompletion K))

/-- The value of `0 : ProdAdicCompletions R K` at `v` is `0`. -/
@[simp]
theorem ProdAdicCompletions.zero_apply {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R) :
    (0 : ProdAdicCompletions R K) v = 0 :=
  rfl

/-- The value of `1 : ProdAdicCompletions R K` at `v` is `1`. -/
@[simp]
theorem ProdAdicCompletions.one_apply {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R) :
    (1 : ProdAdicCompletions R K) v = 1 :=
  rfl

/-- Addition in `ProdAdicCompletions R K` is computed componentwise. -/
@[simp]
theorem ProdAdicCompletions.add_apply {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (x y : ProdAdicCompletions R K)
    (v : HeightOneSpectrum R) :
    (x + y) v = x v + y v :=
  rfl

/-- Subtraction in `ProdAdicCompletions R K` is computed componentwise. -/
@[simp]
theorem ProdAdicCompletions.sub_apply {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (x y : ProdAdicCompletions R K)
    (v : HeightOneSpectrum R) :
    (x - y) v = x v - y v :=
  rfl

/-- Negation in `ProdAdicCompletions R K` is computed componentwise. -/
@[simp]
theorem ProdAdicCompletions.neg_apply {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (x : ProdAdicCompletions R K)
    (v : HeightOneSpectrum R) :
    (-x) v = -x v :=
  rfl

/-- Multiplication in `ProdAdicCompletions R K` is computed componentwise. -/
@[simp]
theorem ProdAdicCompletions.mul_apply {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (x y : ProdAdicCompletions R K)
    (v : HeightOneSpectrum R) :
    (x * y) v = x v * y v :=
  rfl

/-- Scalar multiplication by `R` on `ProdAdicCompletions R K` is computed componentwise. -/
@[simp]
theorem ProdAdicCompletions.smul_apply {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (r : R) (x : ProdAdicCompletions R K)
    (v : HeightOneSpectrum R) :
    (r • x) v = r • x v :=
  rfl

/-- The diagonal `R`-algebra map into `ProdAdicCompletions R K` is evaluated componentwise. -/
@[simp]
theorem ProdAdicCompletions.algebraMap_apply {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (r : R) (v : HeightOneSpectrum R) :
    algebraMap R (ProdAdicCompletions R K) r v = algebraMap R (v.adicCompletion K) r :=
  rfl

/-- The diagonal `K`-algebra map into `ProdAdicCompletions R K` is evaluated componentwise. -/
@[simp]
theorem ProdAdicCompletions.algebraMap_field_apply {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (k : K) (v : HeightOneSpectrum R) :
    algebraMap K (ProdAdicCompletions R K) k v = algebraMap K (v.adicCompletion K) k :=
  rfl

/-- The split product `∏_{v ∈ S} K_v × ∏_{v ∉ S} K_v` indexed by places inside and outside a
finite set `S`. -/
def ProdAdicCompletions.FinsetProd (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) : Type _ :=
  ((v : S) → v.1.adicCompletion K) × ((v : {v // v ∉ S}) → v.1.adicCompletion K)

/-- Two elements of `ProdAdicCompletions.FinsetProd R K S` are equal if and only if they agree
at every place in `S` and every place outside `S`. -/
@[ext]
theorem ProdAdicCompletions.FinsetProd.ext {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] {S : Finset (HeightOneSpectrum R)}
    {x y : ProdAdicCompletions.FinsetProd R K S}
    (h₁ : ∀ v : S, x.1 v = y.1 v) (h₂ : ∀ v : {v // v ∉ S}, x.2 v = y.2 v) : x = y :=
  Prod.ext (funext h₁) (funext h₂)

noncomputable instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    CommRing (ProdAdicCompletions.FinsetProd R K S) :=
  inferInstanceAs (CommRing
    (((v : S) → v.1.adicCompletion K) × ((v : {v // v ∉ S}) → v.1.adicCompletion K)))

noncomputable instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    TopologicalSpace (ProdAdicCompletions.FinsetProd R K S) :=
  inferInstanceAs (TopologicalSpace
    (((v : S) → v.1.adicCompletion K) × ((v : {v // v ∉ S}) → v.1.adicCompletion K)))

noncomputable instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    IsTopologicalRing (ProdAdicCompletions.FinsetProd R K S) :=
  inferInstanceAs (IsTopologicalRing
    (((v : S) → v.1.adicCompletion K) × ((v : {v // v ∉ S}) → v.1.adicCompletion K)))

instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    T2Space (ProdAdicCompletions.FinsetProd R K S) :=
  inferInstanceAs (T2Space
    (((v : S) → v.1.adicCompletion K) × ((v : {v // v ∉ S}) → v.1.adicCompletion K)))

noncomputable instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    Algebra R (ProdAdicCompletions.FinsetProd R K S) :=
  inferInstanceAs (Algebra R
    (((v : S) → v.1.adicCompletion K) × ((v : {v // v ∉ S}) → v.1.adicCompletion K)))

noncomputable instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    Algebra K (ProdAdicCompletions.FinsetProd R K S) :=
  inferInstanceAs (Algebra K
    (((v : S) → v.1.adicCompletion K) × ((v : {v // v ∉ S}) → v.1.adicCompletion K)))

instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    IsScalarTower R K (ProdAdicCompletions.FinsetProd R K S) :=
  inferInstanceAs (IsScalarTower R K
    (((v : S) → v.1.adicCompletion K) × ((v : {v // v ∉ S}) → v.1.adicCompletion K)))

/-- The product `∏_{v ∈ S} K_v × ∏_{v ∉ S} 𝒪_v` of completions at places in `S` and local
integer rings at places outside `S`. -/
def FinsetIntegralAdeles (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) : Type _ :=
  ((v : S) → v.1.adicCompletion K) × ((v : {v // v ∉ S}) → v.1.adicCompletionIntegers K)

/-- Two elements of `FinsetIntegralAdeles R K S` are equal if and only if they agree at every place
in `S` and every place outside `S`. -/
@[ext]
theorem FinsetIntegralAdeles.ext {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {S : Finset (HeightOneSpectrum R)}
    {x y : FinsetIntegralAdeles R K S}
    (h₁ : ∀ v : S, x.1 v = y.1 v) (h₂ : ∀ v : {v // v ∉ S}, x.2 v = y.2 v) : x = y :=
  Prod.ext (funext h₁) (funext h₂)

noncomputable instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    CommRing (FinsetIntegralAdeles R K S) :=
  inferInstanceAs (CommRing
    (((v : S) → v.1.adicCompletion K) × ((v : {v // v ∉ S}) → v.1.adicCompletionIntegers K)))

noncomputable instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    TopologicalSpace (FinsetIntegralAdeles R K S) :=
  inferInstanceAs (TopologicalSpace
    (((v : S) → v.1.adicCompletion K) × ((v : {v // v ∉ S}) → v.1.adicCompletionIntegers K)))

noncomputable instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    IsTopologicalRing (FinsetIntegralAdeles R K S) :=
  inferInstanceAs (IsTopologicalRing
    (((v : S) → v.1.adicCompletion K) × ((v : {v // v ∉ S}) → v.1.adicCompletionIntegers K)))

instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    T2Space (FinsetIntegralAdeles R K S) :=
  inferInstanceAs (T2Space
    (((v : S) → v.1.adicCompletion K) × ((v : {v // v ∉ S}) → v.1.adicCompletionIntegers K)))

noncomputable instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    Algebra R (FinsetIntegralAdeles R K S) :=
  inferInstanceAs (Algebra R
    (((v : S) → v.1.adicCompletion K) × ((v : {v // v ∉ S}) → v.1.adicCompletionIntegers K)))

/-- The subtype `widehat{𝒪}_S` of `∏_{v ∈ S} K_v × ∏_{v ∉ S} K_v` consisting of pairs whose
components outside `S` lie in `𝒪_v`. -/
def FinsetIntegralAdeles.Subtype (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) : Type _ :=
  {x : ProdAdicCompletions.FinsetProd R K S // ∀ v, x.2 v ∈ v.1.adicCompletionIntegers K}

instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    CoeOut (FinsetIntegralAdeles.Subtype R K S) (ProdAdicCompletions.FinsetProd R K S) where
  coe x := x.1

/-- `FinsetIntegralAdeles.Subtype R K S` as a subring of `ProdAdicCompletions.FinsetProd R K S`. -/
noncomputable def FinsetIntegralAdeles.Subtype.subring
    (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    Subring (ProdAdicCompletions.FinsetProd R K S) where
  carrier := {x | ∀ v, x.2 v ∈ v.1.adicCompletionIntegers K}
  mul_mem' ha hb v := mul_mem (ha v) (hb v)
  one_mem' v := one_mem (v.1.adicCompletionIntegers K)
  add_mem' ha hb v := add_mem (ha v) (hb v)
  zero_mem' v := zero_mem (v.1.adicCompletionIntegers K)
  neg_mem' ha v := neg_mem (ha v)

/-- `FinsetIntegralAdeles.Subtype R K S` as an `R`-subalgebra of
`ProdAdicCompletions.FinsetProd R K S`. -/
noncomputable def FinsetIntegralAdeles.Subtype.subalgebra
    (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    Subalgebra R (ProdAdicCompletions.FinsetProd R K S) where
  __ := FinsetIntegralAdeles.Subtype.subring R K S
  algebraMap_mem' r v := v.1.coe_mem_adicCompletionIntegers r

noncomputable instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    CommRing (FinsetIntegralAdeles.Subtype R K S) :=
  (FinsetIntegralAdeles.Subtype.subring R K S).toCommRing

noncomputable instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    TopologicalSpace (FinsetIntegralAdeles.Subtype R K S) :=
  inferInstanceAs (TopologicalSpace
    {x : ProdAdicCompletions.FinsetProd R K S // ∀ v, x.2 v ∈ v.1.adicCompletionIntegers K})

noncomputable instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    IsTopologicalRing (FinsetIntegralAdeles.Subtype R K S) :=
  (FinsetIntegralAdeles.Subtype.subring R K S).instIsTopologicalRing

instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    T2Space (FinsetIntegralAdeles.Subtype R K S) :=
  inferInstanceAs (T2Space
    {x : ProdAdicCompletions.FinsetProd R K S // ∀ v, x.2 v ∈ v.1.adicCompletionIntegers K})

noncomputable instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    Algebra R (FinsetIntegralAdeles.Subtype R K S) :=
  (FinsetIntegralAdeles.Subtype.subalgebra R K S).algebra

/-- Two elements of `FinsetIntegralAdeles.Subtype R K S` are equal if and only if they agree at
every place in `S` and every place outside `S`. -/
@[ext]
theorem FinsetIntegralAdeles.Subtype.ext {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] {S : Finset (HeightOneSpectrum R)}
    {x y : FinsetIntegralAdeles.Subtype R K S}
    (h₁ : ∀ v : S, x.1.1 v = y.1.1 v) (h₂ : ∀ v : {v // v ∉ S}, x.1.2 v = y.1.2 v) : x = y :=
  _root_.Subtype.ext (Prod.ext (funext h₁) (funext h₂))

/-- The coercion from `FinsetIntegralAdeles.Subtype R K S` to `ProdAdicCompletions.FinsetProd R K S`
is continuous. -/
@[continuity, fun_prop]
theorem FinsetIntegralAdeles.Subtype.continuous_coe
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    Continuous (fun x : FinsetIntegralAdeles.Subtype R K S ↦
      (x : ProdAdicCompletions.FinsetProd R K S)) :=
  continuous_induced_dom

/-- Coercing a subtype element `⟨x, hx⟩ : FinsetIntegralAdeles.Subtype R K S` to
`ProdAdicCompletions.FinsetProd R K S` recovers `x`. -/
@[simp]
theorem FinsetIntegralAdeles.Subtype.coe_mk {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] {S : Finset (HeightOneSpectrum R)}
    (x : ProdAdicCompletions.FinsetProd R K S)
    (hx : ∀ v, x.2 v ∈ v.1.adicCompletionIntegers K) :
    ((⟨x, hx⟩ : FinsetIntegralAdeles.Subtype R K S) : ProdAdicCompletions.FinsetProd R K S) = x :=
  rfl

/-- Coercion of `0 : FinsetIntegralAdeles.Subtype R K S` to
`ProdAdicCompletions.FinsetProd R K S`. -/
@[simp]
theorem FinsetIntegralAdeles.Subtype.coe_zero {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    ((0 : FinsetIntegralAdeles.Subtype R K S) : ProdAdicCompletions.FinsetProd R K S) = 0 :=
  rfl

/-- Coercion of `1 : FinsetIntegralAdeles.Subtype R K S` to
`ProdAdicCompletions.FinsetProd R K S`. -/
@[simp]
theorem FinsetIntegralAdeles.Subtype.coe_one {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    ((1 : FinsetIntegralAdeles.Subtype R K S) : ProdAdicCompletions.FinsetProd R K S) = 1 :=
  rfl

/-- Coercion of addition in `FinsetIntegralAdeles.Subtype R K S` to
`ProdAdicCompletions.FinsetProd R K S`. -/
@[simp]
theorem FinsetIntegralAdeles.Subtype.coe_add {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] {S : Finset (HeightOneSpectrum R)}
    (x y : FinsetIntegralAdeles.Subtype R K S) :
    ((x + y : FinsetIntegralAdeles.Subtype R K S) : ProdAdicCompletions.FinsetProd R K S) =
      (x : ProdAdicCompletions.FinsetProd R K S) + y :=
  rfl

/-- Coercion of subtraction in `FinsetIntegralAdeles.Subtype R K S` to
`ProdAdicCompletions.FinsetProd R K S`. -/
@[simp]
theorem FinsetIntegralAdeles.Subtype.coe_sub {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] {S : Finset (HeightOneSpectrum R)}
    (x y : FinsetIntegralAdeles.Subtype R K S) :
    ((x - y : FinsetIntegralAdeles.Subtype R K S) : ProdAdicCompletions.FinsetProd R K S) =
      (x : ProdAdicCompletions.FinsetProd R K S) - y :=
  rfl

/-- Coercion of negation in `FinsetIntegralAdeles.Subtype R K S` to
`ProdAdicCompletions.FinsetProd R K S`. -/
@[simp]
theorem FinsetIntegralAdeles.Subtype.coe_neg {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] {S : Finset (HeightOneSpectrum R)}
    (x : FinsetIntegralAdeles.Subtype R K S) :
    ((-x : FinsetIntegralAdeles.Subtype R K S) : ProdAdicCompletions.FinsetProd R K S) =
      -(x : ProdAdicCompletions.FinsetProd R K S) :=
  rfl

/-- Coercion of multiplication in `FinsetIntegralAdeles.Subtype R K S` to
`ProdAdicCompletions.FinsetProd R K S`. -/
@[simp]
theorem FinsetIntegralAdeles.Subtype.coe_mul {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] {S : Finset (HeightOneSpectrum R)}
    (x y : FinsetIntegralAdeles.Subtype R K S) :
    ((x * y : FinsetIntegralAdeles.Subtype R K S) : ProdAdicCompletions.FinsetProd R K S) =
      (x : ProdAdicCompletions.FinsetProd R K S) * y :=
  rfl

/-- Coercion of scalar multiplication on `FinsetIntegralAdeles.Subtype R K S` to
`ProdAdicCompletions.FinsetProd R K S`. -/
@[simp]
theorem FinsetIntegralAdeles.Subtype.coe_smul {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] {S : Finset (HeightOneSpectrum R)}
    (r : R) (x : FinsetIntegralAdeles.Subtype R K S) :
    ((r • x : FinsetIntegralAdeles.Subtype R K S) : ProdAdicCompletions.FinsetProd R K S) =
      r • (x : ProdAdicCompletions.FinsetProd R K S) :=
  rfl

/-- Coercion of `algebraMap` into `FinsetIntegralAdeles.Subtype R K S` to
`ProdAdicCompletions.FinsetProd R K S`. -/
@[simp]
theorem FinsetIntegralAdeles.Subtype.coe_algebraMap {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (S : Finset (HeightOneSpectrum R)) (r : R) :
    ((algebraMap R (FinsetIntegralAdeles.Subtype R K S) r :
        FinsetIntegralAdeles.Subtype R K S) : ProdAdicCompletions.FinsetProd R K S) =
      algebraMap R (ProdAdicCompletions.FinsetProd R K S) r :=
  rfl

end Papers.arxiv_2405_19270

end
