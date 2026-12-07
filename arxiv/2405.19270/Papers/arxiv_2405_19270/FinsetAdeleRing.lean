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

public import Papers.arxiv_2405_19270.AdicCompletionCompact
public import Papers.arxiv_2405_19270.ProdAdicCompletions

/-!
# The Finite `S`-Adele Ring and Its Local Compactness

This module formalizes Section 5.2.2 ("The finite `S`-adele ring") of Salvatore Mercuri,
*Formalising the local compactness of the adele ring* (`arXiv:2405.19270v4`).

For a Dedekind domain `R` with field of fractions `K` and a finite set `S` of height-one primes of
`R`, the finite `S`-adele ring `FinsetAdeleRing R K S` (`𝔸_{K, S, f}`) is the subring of the full
product `ProdAdicCompletions R K` (`∏_v K_v`) consisting of tuples `(x_v)_v` with `x_v ∈ 𝒪_v` for
all `v ∉ S`, equipped with the subspace topology. Splitting the product across `S` and `Sᶜ` yields
homeomorphisms `t_1` (`FinsetAdeleRing.homeomorphSubtype`) and `t_2`
(`FinsetIntegralAdeles.subtypeHomeomorph`) with `FinsetIntegralAdeles.Subtype R K S`
(`widehat{𝒪}_S`) and `FinsetIntegralAdeles R K S` (`∏_{v ∈ S} K_v × ∏_{v ∉ S} 𝒪_v`), making the
diagram of Figure 1 commute and establishing local compactness of `FinsetAdeleRing R K S` when
every residue field `R ⧸ v` is finite.

## Main declarations

* `Papers.arxiv_2405_19270.IsFinsetAdele` and
  `Papers.arxiv_2405_19270.FinsetAdeleRing`: the finite `S`-adele predicate and ring `𝔸_{K, S, f}`
  with its subring, commutative ring, topological ring, and `R`-algebra instances.
* `Papers.arxiv_2405_19270.ProdAdicCompletions.finsetProdHomeomorph`,
  `Papers.arxiv_2405_19270.FinsetIntegralAdeles.subtypeHomeomorph`,
  `Papers.arxiv_2405_19270.FinsetAdeleRing.homeomorphSubtype`,
  `Papers.arxiv_2405_19270.FinsetAdeleRing.homeomorphFinsetIntegralAdeles`,
  `Papers.arxiv_2405_19270.finsetAdeleRing_diagram_left_comm`, and
  `Papers.arxiv_2405_19270.finsetAdeleRing_diagram_right_comm`: the homeomorphisms `t_π`, `t_1`,
  `t_2`, their composite, and the commutative diagram relating all five spaces.
* `Papers.arxiv_2405_19270.FinsetIntegralAdeles.locallyCompactSpace`,
  `Papers.arxiv_2405_19270.FinsetIntegralAdeles.locallyCompactSpaceSubtype`,
  `Papers.arxiv_2405_19270.FinsetAdeleRing.locallyCompactSpace`, and
  `Papers.arxiv_2405_19270.FinsetAdeleRing.numberField_locallyCompactSpace`: local compactness of
  `FinsetAdeleRing R K S` and its number-field specialization.

## Source correspondence

* Definition 5.7: `IsFinsetAdele`, `FinsetAdeleRing`, and `FinsetAdeleRing.subring`.
* Figure 1: `ProdAdicCompletions.finsetProdHomeomorph`,
  `FinsetIntegralAdeles.subtypeHomeomorph`, `FinsetAdeleRing.homeomorphSubtype`,
  `finsetAdeleRing_diagram_left_comm`, and `finsetAdeleRing_diagram_right_comm`.
* Theorem 5.8: `FinsetIntegralAdeles.locallyCompactSpace`,
  `FinsetIntegralAdeles.locallyCompactSpaceSubtype`, `FinsetAdeleRing.locallyCompactSpace`, and
  `FinsetAdeleRing.numberField_locallyCompactSpace`.
-/

@[expose] public section

namespace Papers.arxiv_2405_19270

open IsDedekindDomain
open scoped NumberField

section FinsetAdeleRingDefs

/-- Predicate asserting that a tuple `x : ProdAdicCompletions R K` lies in `𝒪_v` for every place
`v ∉ S`. -/
def IsFinsetAdele {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R))
    (x : ProdAdicCompletions R K) : Prop :=
  ∀ v ∉ S, x v ∈ v.adicCompletionIntegers K

/-- Unfolding characterization of `IsFinsetAdele S x`. -/
@[simp]
theorem isFinsetAdele_iff {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {S : Finset (HeightOneSpectrum R)}
    {x : ProdAdicCompletions R K} :
    IsFinsetAdele S x ↔ ∀ v ∉ S, x v ∈ v.adicCompletionIntegers K :=
  Iff.rfl

/-- The finite `S`-adele ring `𝔸_{K, S, f}`: the subring of `∏_v K_v` consisting of tuples
integral at every place `v ∉ S`, equipped with the subspace topology. -/
def FinsetAdeleRing (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) : Type _ :=
  {x : ProdAdicCompletions R K // IsFinsetAdele S x}

instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    CoeOut (FinsetAdeleRing R K S) (ProdAdicCompletions R K) where
  coe x := x.1

/-- `FinsetAdeleRing R K S` as a subring of `ProdAdicCompletions R K`. -/
noncomputable def FinsetAdeleRing.subring (R K : Type*) [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    Subring (ProdAdicCompletions R K) where
  carrier := {x | IsFinsetAdele S x}
  mul_mem' ha hb v hv := mul_mem (ha v hv) (hb v hv)
  one_mem' v _ := one_mem (v.adicCompletionIntegers K)
  add_mem' ha hb v hv := add_mem (ha v hv) (hb v hv)
  zero_mem' v _ := zero_mem (v.adicCompletionIntegers K)
  neg_mem' ha v hv := neg_mem (ha v hv)

/-- `FinsetAdeleRing R K S` as an `R`-subalgebra of `ProdAdicCompletions R K`. -/
noncomputable def FinsetAdeleRing.subalgebra (R K : Type*) [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    Subalgebra R (ProdAdicCompletions R K) where
  __ := FinsetAdeleRing.subring R K S
  algebraMap_mem' r v _ := v.coe_mem_adicCompletionIntegers r

@[macro_inline]
instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    DFunLike (FinsetAdeleRing R K S) (HeightOneSpectrum R) (fun v ↦ v.adicCompletion K) where
  coe x := x.1
  coe_injective _ _ h := Subtype.ext h

noncomputable instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    CommRing (FinsetAdeleRing R K S) :=
  (FinsetAdeleRing.subring R K S).toCommRing

noncomputable instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    TopologicalSpace (FinsetAdeleRing R K S) :=
  inferInstanceAs (TopologicalSpace {x : ProdAdicCompletions R K // IsFinsetAdele S x})

noncomputable instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    IsTopologicalRing (FinsetAdeleRing R K S) :=
  (FinsetAdeleRing.subring R K S).instIsTopologicalRing

instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    T2Space (FinsetAdeleRing R K S) :=
  inferInstanceAs (T2Space {x : ProdAdicCompletions R K // IsFinsetAdele S x})

noncomputable instance {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    Algebra R (FinsetAdeleRing R K S) :=
  (FinsetAdeleRing.subalgebra R K S).algebra

/-- Two finite `S`-adeles are equal if and only if they agree at every height-one prime `v`. -/
@[ext]
theorem FinsetAdeleRing.ext {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {S : Finset (HeightOneSpectrum R)}
    {x y : FinsetAdeleRing R K S} (h : ∀ v, x v = y v) : x = y :=
  Subtype.ext (funext h)

/-- The coercion from `FinsetAdeleRing R K S` to `ProdAdicCompletions R K` is continuous. -/
@[continuity, fun_prop]
theorem FinsetAdeleRing.continuous_coe
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    Continuous (fun x : FinsetAdeleRing R K S ↦ (x : ProdAdicCompletions R K)) :=
  continuous_induced_dom

/-- Every finite `S`-adele is integral at all places outside `S`. -/
theorem FinsetAdeleRing.isFinsetAdele {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {S : Finset (HeightOneSpectrum R)}
    (x : FinsetAdeleRing R K S) : IsFinsetAdele S (x : ProdAdicCompletions R K) :=
  x.2

/-- Coercing `⟨x, hx⟩ : FinsetAdeleRing R K S` to `ProdAdicCompletions R K` recovers `x`. -/
@[simp]
theorem FinsetAdeleRing.coe_mk {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {S : Finset (HeightOneSpectrum R)}
    (x : ProdAdicCompletions R K) (hx : IsFinsetAdele S x) :
    ((⟨x, hx⟩ : FinsetAdeleRing R K S) : ProdAdicCompletions R K) = x :=
  rfl

/-- Evaluation of `⟨x, hx⟩ : FinsetAdeleRing R K S` at a place `v`. -/
@[simp]
theorem FinsetAdeleRing.mk_apply {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {S : Finset (HeightOneSpectrum R)}
    (x : ProdAdicCompletions R K) (hx : IsFinsetAdele S x) (v : HeightOneSpectrum R) :
    DFunLike.coe (F := FinsetAdeleRing R K S) ⟨x, hx⟩ v = x v :=
  rfl

/-- Coercing `x : FinsetAdeleRing R K S` to `ProdAdicCompletions R K` preserves values at `v`. -/
@[simp]
theorem FinsetAdeleRing.coe_apply {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {S : Finset (HeightOneSpectrum R)}
    (x : FinsetAdeleRing R K S) (v : HeightOneSpectrum R) :
    (x : ProdAdicCompletions R K) v = x v :=
  rfl

/-- Coercion of `0 : FinsetAdeleRing R K S` to `ProdAdicCompletions R K`. -/
@[simp]
theorem FinsetAdeleRing.coe_zero {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    ((0 : FinsetAdeleRing R K S) : ProdAdicCompletions R K) = 0 :=
  rfl

/-- Coercion of `1 : FinsetAdeleRing R K S` to `ProdAdicCompletions R K`. -/
@[simp]
theorem FinsetAdeleRing.coe_one {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    ((1 : FinsetAdeleRing R K S) : ProdAdicCompletions R K) = 1 :=
  rfl

/-- Coercion of addition in `FinsetAdeleRing R K S` to `ProdAdicCompletions R K`. -/
@[simp]
theorem FinsetAdeleRing.coe_add {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {S : Finset (HeightOneSpectrum R)}
    (x y : FinsetAdeleRing R K S) :
    ((x + y : FinsetAdeleRing R K S) : ProdAdicCompletions R K) =
      (x : ProdAdicCompletions R K) + y :=
  rfl

/-- Coercion of subtraction in `FinsetAdeleRing R K S` to `ProdAdicCompletions R K`. -/
@[simp]
theorem FinsetAdeleRing.coe_sub {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {S : Finset (HeightOneSpectrum R)}
    (x y : FinsetAdeleRing R K S) :
    ((x - y : FinsetAdeleRing R K S) : ProdAdicCompletions R K) =
      (x : ProdAdicCompletions R K) - y :=
  rfl

/-- Coercion of negation in `FinsetAdeleRing R K S` to `ProdAdicCompletions R K`. -/
@[simp]
theorem FinsetAdeleRing.coe_neg {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {S : Finset (HeightOneSpectrum R)}
    (x : FinsetAdeleRing R K S) :
    ((-x : FinsetAdeleRing R K S) : ProdAdicCompletions R K) =
      -(x : ProdAdicCompletions R K) :=
  rfl

/-- Coercion of multiplication in `FinsetAdeleRing R K S` to `ProdAdicCompletions R K`. -/
@[simp]
theorem FinsetAdeleRing.coe_mul {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {S : Finset (HeightOneSpectrum R)}
    (x y : FinsetAdeleRing R K S) :
    ((x * y : FinsetAdeleRing R K S) : ProdAdicCompletions R K) =
      (x : ProdAdicCompletions R K) * y :=
  rfl

/-- Coercion of scalar multiplication on `FinsetAdeleRing R K S` to
`ProdAdicCompletions R K`. -/
@[simp]
theorem FinsetAdeleRing.coe_smul {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {S : Finset (HeightOneSpectrum R)}
    (r : R) (x : FinsetAdeleRing R K S) :
    ((r • x : FinsetAdeleRing R K S) : ProdAdicCompletions R K) =
      r • (x : ProdAdicCompletions R K) :=
  rfl

/-- Coercion of `algebraMap` into `FinsetAdeleRing R K S` to `ProdAdicCompletions R K`. -/
@[simp]
theorem FinsetAdeleRing.coe_algebraMap {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (S : Finset (HeightOneSpectrum R)) (r : R) :
    ((algebraMap R (FinsetAdeleRing R K S) r : FinsetAdeleRing R K S) :
        ProdAdicCompletions R K) =
      algebraMap R (ProdAdicCompletions R K) r :=
  rfl

/-- The value of `0 : FinsetAdeleRing R K S` at every place `v` is `0`. -/
@[simp]
theorem FinsetAdeleRing.zero_apply {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {S : Finset (HeightOneSpectrum R)}
    (v : HeightOneSpectrum R) :
    (0 : FinsetAdeleRing R K S) v = 0 :=
  rfl

/-- The value of `1 : FinsetAdeleRing R K S` at every place `v` is `1`. -/
@[simp]
theorem FinsetAdeleRing.one_apply {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {S : Finset (HeightOneSpectrum R)}
    (v : HeightOneSpectrum R) :
    (1 : FinsetAdeleRing R K S) v = 1 :=
  rfl

/-- Addition in `FinsetAdeleRing R K S` is computed place by place. -/
@[simp]
theorem FinsetAdeleRing.add_apply {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {S : Finset (HeightOneSpectrum R)}
    (x y : FinsetAdeleRing R K S) (v : HeightOneSpectrum R) :
    (x + y) v = x v + y v :=
  rfl

/-- Subtraction in `FinsetAdeleRing R K S` is computed place by place. -/
@[simp]
theorem FinsetAdeleRing.sub_apply {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {S : Finset (HeightOneSpectrum R)}
    (x y : FinsetAdeleRing R K S) (v : HeightOneSpectrum R) :
    (x - y) v = x v - y v :=
  rfl

/-- Negation in `FinsetAdeleRing R K S` is computed place by place. -/
@[simp]
theorem FinsetAdeleRing.neg_apply {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {S : Finset (HeightOneSpectrum R)}
    (x : FinsetAdeleRing R K S) (v : HeightOneSpectrum R) :
    (-x) v = -x v :=
  rfl

/-- Multiplication in `FinsetAdeleRing R K S` is computed place by place. -/
@[simp]
theorem FinsetAdeleRing.mul_apply {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {S : Finset (HeightOneSpectrum R)}
    (x y : FinsetAdeleRing R K S) (v : HeightOneSpectrum R) :
    (x * y) v = x v * y v :=
  rfl

/-- Scalar multiplication by `R` on `FinsetAdeleRing R K S` is computed place by place. -/
@[simp]
theorem FinsetAdeleRing.smul_apply {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {S : Finset (HeightOneSpectrum R)}
    (r : R) (x : FinsetAdeleRing R K S) (v : HeightOneSpectrum R) :
    (r • x) v = r • x v :=
  rfl

/-- The `R`-algebra map into `FinsetAdeleRing R K S` is evaluated place by place. -/
@[simp]
theorem FinsetAdeleRing.algebraMap_apply {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] {S : Finset (HeightOneSpectrum R)}
    (r : R) (v : HeightOneSpectrum R) :
    algebraMap R (FinsetAdeleRing R K S) r v = algebraMap R (v.adicCompletion K) r :=
  rfl

end FinsetAdeleRingDefs

section HomeomorphismsAndDiagram

/-- The canonical homeomorphism `t_π` splitting `∏_v K_v` as `∏_{v ∈ S} K_v × ∏_{v ∉ S} K_v`. -/
noncomputable def ProdAdicCompletions.finsetProdHomeomorph
    (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    ProdAdicCompletions R K ≃ₜ ProdAdicCompletions.FinsetProd R K S :=
  let _ := Classical.decPred (fun v : HeightOneSpectrum R ↦ v ∈ S)
  Homeomorph.piEquivPiSubtypeProd
    (fun v : HeightOneSpectrum R ↦ v ∈ S) (fun v ↦ v.adicCompletion K)

/-- Evaluation of `ProdAdicCompletions.finsetProdHomeomorph R K S` on a tuple `x`. -/
@[simp]
theorem ProdAdicCompletions.finsetProdHomeomorph_apply
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R))
    (x : ProdAdicCompletions R K) :
    ProdAdicCompletions.finsetProdHomeomorph R K S x =
      ((fun v : S ↦ x v.1), (fun v : {v // v ∉ S} ↦ x v.1)) :=
  rfl

/-- The canonical ring inclusion
`∏_{v ∈ S} K_v × ∏_{v ∉ S} 𝒪_v →+* ∏_{v ∈ S} K_v × ∏_{v ∉ S} K_v`. -/
noncomputable def FinsetIntegralAdeles.toFinsetProd
    (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    FinsetIntegralAdeles R K S →+* ProdAdicCompletions.FinsetProd R K S where
  toFun y := (y.1, fun v ↦ (y.2 v : v.1.adicCompletion K))
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Evaluation of `FinsetIntegralAdeles.toFinsetProd R K S`. -/
@[simp]
theorem FinsetIntegralAdeles.toFinsetProd_apply
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R))
    (y : FinsetIntegralAdeles R K S) :
    FinsetIntegralAdeles.toFinsetProd R K S y =
      (y.1, fun v ↦ (y.2 v : v.1.adicCompletion K)) :=
  rfl

/-- The homeomorphism `t_2` identifying the subtype `widehat{𝒪}_S` of
`∏_{v ∈ S} K_v × ∏_{v ∉ S} K_v` with the product space `∏_{v ∈ S} K_v × ∏_{v ∉ S} 𝒪_v`. -/
noncomputable def FinsetIntegralAdeles.subtypeHomeomorph
    (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    FinsetIntegralAdeles.Subtype R K S ≃ₜ FinsetIntegralAdeles R K S where
  toFun x := (x.1.1, fun v ↦ ⟨x.1.2 v, x.2 v⟩)
  invFun y := ⟨(y.1, fun v ↦ (y.2 v : v.1.adicCompletion K)), fun v ↦ (y.2 v).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (FinsetIntegralAdeles.Subtype.continuous_coe S).fst.prodMk
      (continuous_pi fun v ↦
        ((continuous_apply v).comp (FinsetIntegralAdeles.Subtype.continuous_coe S).snd).subtype_mk
          _)
  continuous_invFun :=
    continuous_induced_rng.mpr <|
      continuous_fst.prodMk
        (continuous_pi fun v ↦
          continuous_subtype_val.comp ((continuous_apply v).comp continuous_snd))

/-- Forward evaluation of `FinsetIntegralAdeles.subtypeHomeomorph R K S`. -/
@[simp]
theorem FinsetIntegralAdeles.subtypeHomeomorph_apply
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R))
    (x : FinsetIntegralAdeles.Subtype R K S) :
    FinsetIntegralAdeles.subtypeHomeomorph R K S x = (x.1.1, fun v ↦ ⟨x.1.2 v, x.2 v⟩) :=
  rfl

/-- Inverse evaluation of `FinsetIntegralAdeles.subtypeHomeomorph R K S`. -/
@[simp]
theorem FinsetIntegralAdeles.subtypeHomeomorph_symm_apply
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R))
    (y : FinsetIntegralAdeles R K S) :
    (FinsetIntegralAdeles.subtypeHomeomorph R K S).symm y =
      ⟨(y.1, fun v ↦ (y.2 v : v.1.adicCompletion K)), fun v ↦ (y.2 v).2⟩ :=
  rfl

/-- The homeomorphism `t_1` lifting `t_π` to
`FinsetAdeleRing R K S ≃ₜ FinsetIntegralAdeles.Subtype R K S`. -/
noncomputable def FinsetAdeleRing.homeomorphSubtype
    (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    FinsetAdeleRing R K S ≃ₜ FinsetIntegralAdeles.Subtype R K S :=
  let _ := Classical.decPred (fun v : HeightOneSpectrum R ↦ v ∈ S)
  (Homeomorph.piEquivPiSubtypeProd
    (fun v : HeightOneSpectrum R ↦ v ∈ S) (fun v ↦ v.adicCompletion K)).subtype <| fun _ ↦
    ⟨fun hx v ↦ hx v.1 v.2, fun hx v hv ↦ hx ⟨v, hv⟩⟩

/-- Forward evaluation of `FinsetAdeleRing.homeomorphSubtype R K S` on underlying split tuples. -/
@[simp]
theorem FinsetAdeleRing.homeomorphSubtype_apply_coe
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R))
    (x : FinsetAdeleRing R K S) :
    (FinsetAdeleRing.homeomorphSubtype R K S x : ProdAdicCompletions.FinsetProd R K S) =
      ((fun v : S ↦ x v.1), (fun v : {v // v ∉ S} ↦ x v.1)) :=
  rfl

/-- The composite homeomorphism `t_2 ∘ t_1` identifying `FinsetAdeleRing R K S` with
`FinsetIntegralAdeles R K S`. -/
noncomputable def FinsetAdeleRing.homeomorphFinsetIntegralAdeles
    (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    FinsetAdeleRing R K S ≃ₜ FinsetIntegralAdeles R K S :=
  (FinsetAdeleRing.homeomorphSubtype R K S).trans
    (FinsetIntegralAdeles.subtypeHomeomorph R K S)

/-- Evaluation of `FinsetAdeleRing.homeomorphFinsetIntegralAdeles R K S`. -/
@[simp]
theorem FinsetAdeleRing.homeomorphFinsetIntegralAdeles_apply
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R))
    (x : FinsetAdeleRing R K S) :
    FinsetAdeleRing.homeomorphFinsetIntegralAdeles R K S x =
      ((fun v : S ↦ x v.1), (fun v : {v // v ∉ S} ↦ ⟨x v.1, x.2 v.1 v.2⟩)) :=
  rfl

/-- Commutativity of the left square of the `S`-adele diagram: lifting `x : ∏_v K_v` to
`𝔸_{K, S, f}` and applying `t_1` agrees with applying `t_π` and lifting to `widehat{𝒪}_S`. -/
theorem finsetAdeleRing_diagram_left_comm
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R))
    (x : ProdAdicCompletions R K) (hx : IsFinsetAdele S x) :
    FinsetAdeleRing.homeomorphSubtype R K S ⟨x, hx⟩ =
      ⟨ProdAdicCompletions.finsetProdHomeomorph R K S x, fun v ↦ by
        rw [ProdAdicCompletions.finsetProdHomeomorph_apply]
        exact hx v.1 v.2⟩ := by
  ext v <;> rfl

/-- Coercion form of the left square of the `S`-adele diagram: coercing `t_1 x` to
`∏_{v ∈ S} K_v × ∏_{v ∉ S} K_v` equals `t_π` applied to the coercion of `x`. -/
theorem finsetAdeleRing_diagram_left_coe_comm
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R))
    (x : FinsetAdeleRing R K S) :
    (FinsetAdeleRing.homeomorphSubtype R K S x : ProdAdicCompletions.FinsetProd R K S) =
      ProdAdicCompletions.finsetProdHomeomorph R K S (x : ProdAdicCompletions R K) :=
  rfl

/-- Explicit `Homeomorph.piEquivPiSubtypeProd` form of the left square of the `S`-adele
diagram. -/
theorem finsetAdeleRing_diagram_left_piEquivPiSubtypeProd
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R))
    [DecidablePred (fun v : HeightOneSpectrum R ↦ v ∈ S)]
    (x : FinsetAdeleRing R K S) :
    (FinsetAdeleRing.homeomorphSubtype R K S x : ProdAdicCompletions.FinsetProd R K S) =
      Homeomorph.piEquivPiSubtypeProd
        (fun v : HeightOneSpectrum R ↦ v ∈ S) (fun v ↦ v.adicCompletion K)
        (x : ProdAdicCompletions R K) :=
  rfl

/-- Commutativity of the right cell of the `S`-adele diagram: lifting `x` from
`∏_{v ∈ S} K_v × ∏_{v ∉ S} K_v` to `widehat{𝒪}_S` and applying `t_2` yields the corresponding pair
in `∏_{v ∈ S} K_v × ∏_{v ∉ S} 𝒪_v`. -/
theorem finsetAdeleRing_diagram_right_comm
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R))
    (x : ProdAdicCompletions.FinsetProd R K S)
    (hx : ∀ v, x.2 v ∈ v.1.adicCompletionIntegers K) :
    FinsetIntegralAdeles.subtypeHomeomorph R K S ⟨x, hx⟩ =
      (x.1, fun v ↦ ⟨x.2 v, hx v⟩) :=
  rfl

/-- Coercion form of the right cell of the `S`-adele diagram: embedding `t_2 y` into
`∏_{v ∈ S} K_v × ∏_{v ∉ S} K_v` recovers the subtype coercion of `y`. -/
theorem finsetAdeleRing_diagram_right_coe_comm
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R))
    (y : FinsetIntegralAdeles.Subtype R K S) :
    FinsetIntegralAdeles.toFinsetProd R K S
        (FinsetIntegralAdeles.subtypeHomeomorph R K S y) =
      (y : ProdAdicCompletions.FinsetProd R K S) :=
  rfl

/-- Commutativity of the outer `S`-adele diagram: embedding `(t_2 ∘ t_1) x` into
`∏_{v ∈ S} K_v × ∏_{v ∉ S} K_v` equals `t_π` applied to the coercion of `x`. -/
theorem finsetAdeleRing_diagram_comp_comm
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R))
    (x : FinsetAdeleRing R K S) :
    FinsetIntegralAdeles.toFinsetProd R K S
        (FinsetAdeleRing.homeomorphFinsetIntegralAdeles R K S x) =
      ProdAdicCompletions.finsetProdHomeomorph R K S (x : ProdAdicCompletions R K) :=
  rfl

end HomeomorphismsAndDiagram

section FinsetAdeleLocalCompactness

/-- When every residue field `R ⧸ v` is finite, `FinsetIntegralAdeles R K S` is locally compact
as the product of a finite product of locally compact completions `K_v` (`v ∈ S`) and a product
of compact valuation rings `𝒪_v` (`v ∉ S`). -/
instance FinsetIntegralAdeles.locallyCompactSpace
    (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]
    (S : Finset (HeightOneSpectrum R)) :
    LocallyCompactSpace (FinsetIntegralAdeles R K S) :=
  have : ∀ v : S, LocallyCompactSpace (v.1.adicCompletion K) :=
    fun v ↦ adicCompletion_locallyCompactSpace K v.1
  have : LocallyCompactSpace ((v : S) → v.1.adicCompletion K) :=
    Pi.locallyCompactSpace_of_finite
  have : ∀ v : {v // v ∉ S}, CompactSpace (v.1.adicCompletionIntegers K) :=
    fun v ↦ adicCompletionIntegers_compactSpace K v.1
  have : CompactSpace ((v : {v // v ∉ S}) → v.1.adicCompletionIntegers K) :=
    Pi.compactSpace
  Prod.locallyCompactSpace _ _

/-- When every residue field `R ⧸ v` is finite, `FinsetIntegralAdeles.Subtype R K S` is locally
compact via the homeomorphism `subtypeHomeomorph`. -/
instance FinsetIntegralAdeles.locallyCompactSpaceSubtype
    (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]
    (S : Finset (HeightOneSpectrum R)) :
    LocallyCompactSpace (FinsetIntegralAdeles.Subtype R K S) :=
  (FinsetIntegralAdeles.subtypeHomeomorph R K S).isClosedEmbedding.locallyCompactSpace

/-- When every residue field `R ⧸ v` is finite, the finite `S`-adele ring `FinsetAdeleRing R K S`
is locally compact via the homeomorphism `homeomorphSubtype`. -/
instance FinsetAdeleRing.locallyCompactSpace
    (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]
    (S : Finset (HeightOneSpectrum R)) :
    LocallyCompactSpace (FinsetAdeleRing R K S) :=
  (FinsetAdeleRing.homeomorphSubtype R K S).isClosedEmbedding.locallyCompactSpace

/-- For a number field `K` and any finite set `S` of finite places, the finite `S`-adele ring
`FinsetAdeleRing (𝓞 K) K S` is locally compact. -/
instance FinsetAdeleRing.numberField_locallyCompactSpace
    (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    LocallyCompactSpace (FinsetAdeleRing (𝓞 K) K S) :=
  have : ∀ v : HeightOneSpectrum (𝓞 K), Finite (𝓞 K ⧸ v.asIdeal) :=
    fun v ↦ Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  FinsetAdeleRing.locallyCompactSpace (𝓞 K) K S

end FinsetAdeleLocalCompactness

end Papers.arxiv_2405_19270

end
