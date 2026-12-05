module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehran Motiee, "A proof for a part of
   noncrossed product theorem", arXiv:2408.12711, https://arxiv.org/abs/2408.12711. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Factors
public import Papers.arxiv_2408_12711.UniversalDivisionAlgebra

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.Cyclotomic.Basic
import Papers.arxiv_2408_12711.IteratedLaurentGalois
import TauCeti.Algebra.CentralSimple.MaximalSubfield.Separable

/-!
# Noncrossed Product Theorem for Universal Division Algebras

This module completes the formalization of Mehran Motiee, *A proof for a part of noncrossed
product theorem* (`arXiv:2408.12711`), proved under standard Lean axioms:

1. **Specializations of $UD(k, n)$ to iterated twisted Laurent algebras**:
   when $\mathrm{char}(k) \nmid n$, adjoining a primitive $n$-th root of unity in
   `CyclotomicField n k` yields two degree-$n$ central division algebras whose centers embed $k$:
   - the prime-factorization algebra $D_1 = \Delta_{2r}(k(\zeta_n); p_1, \dots, p_r)$ where
     $n = p_1 \cdots p_r$ is the prime factorization of $n$, forcing any crossed-product group $G$
     of `UniversalDivisionAlgebra k n ι` to satisfy
     $G \cong \prod_{i=1}^r \mathbb{Z}/p_i\mathbb{Z}$ and $|\{g \in G : g^p = 1\}| \ge p^3$
     whenever $p^3 \mid n$;
   - the single-factor algebra $D_2 = \Delta_2(k(\zeta_n); n)$, forcing
     $|\{g \in G : g^p = 1\}| \le p^2$ whenever $p \mid n$.
2. **Main noncrossed product theorem**:
   comparing the $p$-torsion bounds $p^3 \le |\{g \in G : g^p = 1\}| \le p^2$ shows that if
   $\mathrm{char}(k) \nmid n$ and $p^3 \mid n$ for some prime $p$, then
   `UniversalDivisionAlgebra k n ι` (for every nontrivial index set `ι`, including `UD k n` and
   the finite generic-matrix index type `{r : ℕ // 2 ≤ r ∧ r < n}`) is not a crossed product.
3. **Intended-domain non-vacuity and degree-$2$ sharpness witnesses**:
   concrete characteristic-$0$ (`UD ℚ 8`) and positive-characteristic (`UD (ZMod 3) 8`)
   noncrossed product division algebras of degree $8$, contrasted with the positive result (via
   Köthe's separable maximal subfield theorem) that every central division algebra of degree $2$
   — and in particular `UD k 2` over any field $k$ of arbitrary characteristic — is a
   $(\mathbb{Z}/2\mathbb{Z})$-crossed product.

## Main declarations

* `Papers.arxiv_2408_12711.isGCrossedProduct_universalDivisionAlgebra_mulEquiv_zmod`:
  if $\mathrm{char}(k) \nmid n$ and `UniversalDivisionAlgebra k n ι` is a $G$-crossed product,
  then $G \cong \prod_i \mathbb{Z}/p_i\mathbb{Z}$ along `n.primeFactorsList`.
* `Papers.arxiv_2408_12711.card_torsion_ge_of_isGCrossedProduct_universalDivisionAlgebra`,
  `Papers.arxiv_2408_12711.card_torsion_le_of_isGCrossedProduct_universalDivisionAlgebra`:
  competing $p$-torsion bounds $p^3 \le |G[p]|$ and $|G[p]| \le p^2$ from $D_1$ and $D_2$.
* `Papers.arxiv_2408_12711.not_isGCrossedProduct_universalDivisionAlgebra`,
  `Papers.arxiv_2408_12711.not_isCrossedProduct_universalDivisionAlgebra`,
  `Papers.arxiv_2408_12711.not_isCrossedProduct_universalDivisionAlgebra_of_exists`:
  noncrossed product theorem for `UniversalDivisionAlgebra k n ι`.
* `Papers.arxiv_2408_12711.not_isGCrossedProduct_ud`,
  `Papers.arxiv_2408_12711.not_isCrossedProduct_ud`,
  `Papers.arxiv_2408_12711.not_isCrossedProduct_ud_of_exists`,
  `Papers.arxiv_2408_12711.theorem_ud_not_isCrossedProduct`:
  noncrossed product theorem for $UD(k, n)$.
* `Papers.arxiv_2408_12711.nontrivial_finiteIndex_of_prime_pow_three_dvd`,
  `Papers.arxiv_2408_12711.not_isCrossedProduct_finiteIndexUniversalDivisionAlgebra`:
  automatic nontriviality and noncrossed product theorem for the finite index set
  `{r : ℕ // 2 ≤ r ∧ r < n}`.
* `Papers.arxiv_2408_12711.deg_ud_rat_eight`,
  `Papers.arxiv_2408_12711.not_isCrossedProduct_ud_rat_eight`,
  `Papers.arxiv_2408_12711.deg_ud_zmod3_eight`,
  `Papers.arxiv_2408_12711.not_isCrossedProduct_ud_zmod3_eight`:
  concrete non-vacuity witnesses in characteristic $0$ and characteristic $3$.
* `Papers.arxiv_2408_12711.isGCrossedProduct_of_deg_eq_two`,
  `Papers.arxiv_2408_12711.isCrossedProduct_of_deg_eq_two`,
  `Papers.arxiv_2408_12711.isGCrossedProduct_universalDivisionAlgebra_two`,
  `Papers.arxiv_2408_12711.isGCrossedProduct_ud_two`,
  `Papers.arxiv_2408_12711.isCrossedProduct_ud_two`:
  positive degree-$2$ crossed-product sharpness results over arbitrary fields.

## Source correspondence

* `main.tex`:
  - Lines 71--74 (Köthe's separable maximal subfield theorem and degree-$2$ crossed products):
    `isGCrossedProduct_of_deg_eq_two`, `isCrossedProduct_of_deg_eq_two`,
    `isGCrossedProduct_ud_two`, `isCrossedProduct_ud_two`.
  - Lines 78 and 85 (finite generic-matrix index set $\{r \mid 2 \le r < n\}$):
    `nontrivial_finiteIndex_of_prime_pow_three_dvd`,
    `not_isCrossedProduct_finiteIndexUniversalDivisionAlgebra`.
  - Lines 247--260 (unnumbered main theorem: if $\mathrm{char}(k) \nmid n$ and $p^3 \mid n$ for
    some prime $p$, then $UD(k, n)$ is not a crossed product):
    `isGCrossedProduct_universalDivisionAlgebra_mulEquiv_zmod`,
    `card_torsion_ge_of_isGCrossedProduct_universalDivisionAlgebra`,
    `card_torsion_le_of_isGCrossedProduct_universalDivisionAlgebra`,
    `not_isGCrossedProduct_universalDivisionAlgebra`,
    `not_isCrossedProduct_universalDivisionAlgebra`,
    `not_isCrossedProduct_ud`, `theorem_ud_not_isCrossedProduct`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_12711

open Module
open scoped IsMulCommutative

/-! ### 1. Specializations to `D₁` and `D₂` and the main noncrossed product theorem -/

section MainTheorem

open IteratedLaurentDivAlg

private lemma fd_iteratedLaurentDivAlg {K : Type*} [Field K] {r : ℕ} {m : Fin r → ℕ} {ζ : Kˣ}
    (hm : ∀ i, 0 < m i) (hζu : ζ ^ Finset.univ.lcm m = 1) :
    @FiniteDimensional (IteratedLaurentCenter K m ζ hζu) (IteratedLaurentDivAlg K m ζ)
      (inferInstance : Field (IteratedLaurentCenter K m ζ hζu)).toDivisionRing
      (inferInstance : DivisionRing (IteratedLaurentDivAlg K m ζ)).toAddCommGroup
      Algebra.toModule :=
  finiteDimensional_iteratedLaurentDivAlg hm hζu

private theorem exists_primitiveRoot_unit_cyclotomicField {k : Type*} [Field k] {n : ℕ}
    [NeZero n] (hchar : ¬ ringChar k ∣ n) :
    ∃ ζu : (CyclotomicField n k)ˣ, IsPrimitiveRoot (ζu : CyclotomicField n k) n := by
  have hn_k : (n : k) ≠ 0 := fun h0 ↦ hchar ((ringChar.spec k n).mp h0)
  let _ : NeZero (n : k) := ⟨hn_k⟩
  obtain ⟨ζn, hζn⟩ := (CyclotomicField.isCyclotomicExtension n k).exists_isPrimitiveRoot
    (Set.mem_singleton n) (NeZero.ne n)
  refine ⟨Units.mk0 ζn (hζn.ne_zero (NeZero.ne n)), ?_⟩
  simpa only [Units.val_mk0] using hζn

private theorem prod_primeFactorsList_fin (n : ℕ) [NeZero n] :
    (∏ i : Fin n.primeFactorsList.length, n.primeFactorsList[i.1]) = n := by
  have hofFn : List.ofFn (fun i : Fin n.primeFactorsList.length ↦ n.primeFactorsList[i.1]) =
      n.primeFactorsList := List.ofFn_getElem
  rw [← List.prod_ofFn, hofFn, Nat.prod_primeFactorsList (NeZero.ne n)]

private theorem prime_tuple_specialization_isGCrossedProduct {k : Type*} [Field k] {n : ℕ}
    [NeZero n] {ι : Type*} [Nontrivial ι] {G : Type*} [Group G]
    (hUD : IsGCrossedProduct (UniversalCenter k n ι) (UniversalDivisionAlgebra k n ι) G)
    (ζu : (CyclotomicField n k)ˣ) (hζn : IsPrimitiveRoot (ζu : CyclotomicField n k) n) :
    let pVec : Fin n.primeFactorsList.length → ℕ := fun i ↦ n.primeFactorsList[i.1]
    let m₁ : ℕ := Finset.univ.lcm pVec
    let ζ₁ : (CyclotomicField n k)ˣ := ζu ^ (n / m₁)
    ∃ (hζ₁ : IsPrimitiveRoot (ζ₁ : CyclotomicField n k) m₁),
      IsGCrossedProduct
        (IteratedLaurentCenter (CyclotomicField n k) pVec ζ₁
          (Units.ext (by simpa using hζ₁.pow_eq_one)))
        (IteratedLaurentDivAlg (CyclotomicField n k) pVec ζ₁) G := by
  let Kcyc := CyclotomicField n k
  let pVec : Fin n.primeFactorsList.length → ℕ := fun i ↦ n.primeFactorsList[i.1]
  have hpVec_prime : ∀ i, (pVec i).Prime :=
    fun i ↦ Nat.prime_of_mem_primeFactorsList (List.getElem_mem i.2)
  have hpVec_pos : ∀ i, 0 < pVec i := fun i ↦ (hpVec_prime i).pos
  have hprod : (∏ i, pVec i) = n := prod_primeFactorsList_fin n
  let m₁ : ℕ := Finset.univ.lcm pVec
  have hm₁_dvd : m₁ ∣ n :=
    Finset.lcm_dvd fun i _ ↦ hprod ▸ Finset.dvd_prod_of_mem pVec (Finset.mem_univ i)
  let ζ₁ : Kcycˣ := ζu ^ (n / m₁)
  have hζ₁ : IsPrimitiveRoot (ζ₁ : Kcyc) m₁ := by
    change IsPrimitiveRoot (((ζu ^ (n / m₁) : Kcycˣ) : Kcyc)) m₁
    rw [Units.val_pow_eq_pow_val]
    exact hζn.pow (NeZero.pos n) (Nat.div_mul_cancel hm₁_dvd).symm
  let hζ₁u : ζ₁ ^ Finset.univ.lcm pVec = 1 := Units.ext (by simpa using hζ₁.pow_eq_one)
  let _ : Algebra.IsCentral (IteratedLaurentCenter Kcyc pVec ζ₁ hζ₁u)
      (IteratedLaurentDivAlg Kcyc pVec ζ₁) := isCentral_of_center hpVec_pos hζ₁
  let _ := fd_iteratedLaurentDivAlg hpVec_pos hζ₁u
  have hdeg₁ : TauCeti.Algebra.deg (IteratedLaurentCenter Kcyc pVec ζ₁ hζ₁u)
      (IteratedLaurentDivAlg Kcyc pVec ζ₁) = n :=
    (deg_iteratedLaurentDivAlg hpVec_pos hζ₁).trans hprod
  have hk₁ : Nonempty (k →+* IteratedLaurentCenter Kcyc pVec ζ₁ hζ₁u) :=
    ⟨(algebraMap Kcyc (IteratedLaurentCenter Kcyc pVec ζ₁ hζ₁u)).comp (algebraMap k Kcyc)⟩
  exact ⟨hζ₁, isGCrossedProduct_of_universalDivisionAlgebra hUD
    (IteratedLaurentCenter Kcyc pVec ζ₁ hζ₁u) (IteratedLaurentDivAlg Kcyc pVec ζ₁) hdeg₁ hk₁⟩

/-- First specialization $D_1 = \Delta_{2r}(k(\zeta_n); p_1, \dots, p_r)$: if
$\mathrm{char}(k) \nmid n$ and `UniversalDivisionAlgebra k n ι` is a $G$-crossed product, then
$G$ is isomorphic to the direct product $\prod_{i=1}^r \mathbb{Z}/p_i\mathbb{Z}$ indexed by the
prime factorization of $n$. -/
theorem isGCrossedProduct_universalDivisionAlgebra_mulEquiv_zmod
    {k : Type*} [Field k] {n : ℕ} [NeZero n] {ι : Type*} [Nontrivial ι]
    {G : Type*} [Group G] (hchar : ¬ ringChar k ∣ n)
    (hUD : IsGCrossedProduct (UniversalCenter k n ι) (UniversalDivisionAlgebra k n ι) G) :
    Nonempty
      (G ≃* Multiplicative (∀ i : Fin n.primeFactorsList.length, ZMod n.primeFactorsList[i.1])) :=
  by
  obtain ⟨ζu, hζn⟩ := exists_primitiveRoot_unit_cyclotomicField hchar
  obtain ⟨hζ₁, hG₁⟩ := prime_tuple_specialization_isGCrossedProduct hUD ζu hζn
  have hpVec_prime : ∀ i : Fin n.primeFactorsList.length, n.primeFactorsList[i.1].Prime :=
    fun i ↦ Nat.prime_of_mem_primeFactorsList (List.getElem_mem i.2)
  exact isGCrossedProduct_prime_tuple_mulEquiv_zmod hpVec_prime hζ₁ hG₁

/-- Lower bound on $p$-torsion from the prime-tuple specialization
$D_1 = \Delta_{2r}(k(\zeta_n); p_1, \dots, p_r)$: if $\mathrm{char}(k) \nmid n$, $p$ is prime with
$p^3 \mid n$, and `UniversalDivisionAlgebra k n ι` is a $G$-crossed product, then
$|\{g \in G : g^p = 1\}| \ge p^3$. -/
theorem card_torsion_ge_of_isGCrossedProduct_universalDivisionAlgebra
    {k : Type*} [Field k] {n : ℕ} [NeZero n] {ι : Type*} [Nontrivial ι]
    {G : Type*} [Group G] (hchar : ¬ ringChar k ∣ n) {p : ℕ} (hp : p.Prime)
    (hdvd : p ^ 3 ∣ n)
    (hUD : IsGCrossedProduct (UniversalCenter k n ι) (UniversalDivisionAlgebra k n ι) G) :
    p ^ 3 ≤ Nat.card {g : G // g ^ p = 1} := by
  obtain ⟨ζu, hζn⟩ := exists_primitiveRoot_unit_cyclotomicField hchar
  obtain ⟨hζ₁, hG₁⟩ := prime_tuple_specialization_isGCrossedProduct hUD ζu hζn
  have hpVec_prime : ∀ i : Fin n.primeFactorsList.length, n.primeFactorsList[i.1].Prime :=
    fun i ↦ Nat.prime_of_mem_primeFactorsList (List.getElem_mem i.2)
  exact isGCrossedProduct_prime_tuple_torsion_card_ge hpVec_prime hζ₁ hG₁ hp
    ((prod_primeFactorsList_fin n).symm ▸ hdvd)

/-- Upper bound on $p$-torsion from the single-factor specialization
$D_2 = \Delta_2(k(\zeta_n); n)$: if $\mathrm{char}(k) \nmid n$, $p$ is prime with $p \mid n$, and
`UniversalDivisionAlgebra k n ι` is a $G$-crossed product, then
$|\{g \in G : g^p = 1\}| \le p^2$. -/
theorem card_torsion_le_of_isGCrossedProduct_universalDivisionAlgebra
    {k : Type*} [Field k] {n : ℕ} [NeZero n] {ι : Type*} [Nontrivial ι]
    {G : Type*} [Group G] (hchar : ¬ ringChar k ∣ n) {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ n)
    (hUD : IsGCrossedProduct (UniversalCenter k n ι) (UniversalDivisionAlgebra k n ι) G) :
    Nat.card {g : G // g ^ p = 1} ≤ p ^ 2 := by
  obtain ⟨ζu, hζn⟩ := exists_primitiveRoot_unit_cyclotomicField hchar
  let Kcyc := CyclotomicField n k
  let nSingle : Fin 1 → ℕ := fun _ ↦ n
  have hnSingle_pos : ∀ i : Fin 1, 0 < nSingle i := fun _ ↦ NeZero.pos n
  have hlcm : Finset.univ.lcm nSingle = n := by
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := rfl
    rw [huniv, Finset.lcm_singleton, normalize_eq]
  have hprod : (∏ i : Fin 1, nSingle i) = n := Fin.prod_univ_one nSingle
  have hζ₂ : IsPrimitiveRoot (ζu : Kcyc) (Finset.univ.lcm nSingle) := hlcm.symm ▸ hζn
  let hζ₂u : ζu ^ Finset.univ.lcm nSingle = 1 := Units.ext (by simpa using hζ₂.pow_eq_one)
  let _ : Algebra.IsCentral (IteratedLaurentCenter Kcyc nSingle ζu hζ₂u)
      (IteratedLaurentDivAlg Kcyc nSingle ζu) := isCentral_of_center hnSingle_pos hζ₂
  let _ := fd_iteratedLaurentDivAlg hnSingle_pos hζ₂u
  have hdeg₂ : TauCeti.Algebra.deg (IteratedLaurentCenter Kcyc nSingle ζu hζ₂u)
      (IteratedLaurentDivAlg Kcyc nSingle ζu) = n :=
    (deg_iteratedLaurentDivAlg hnSingle_pos hζ₂).trans hprod
  have hk₂ : Nonempty (k →+* IteratedLaurentCenter Kcyc nSingle ζu hζ₂u) :=
    ⟨(algebraMap Kcyc (IteratedLaurentCenter Kcyc nSingle ζu hζ₂u)).comp (algebraMap k Kcyc)⟩
  have hG₂ : IsGCrossedProduct (IteratedLaurentCenter Kcyc nSingle ζu hζ₂u)
      (IteratedLaurentDivAlg Kcyc nSingle ζu) G :=
    isGCrossedProduct_of_universalDivisionAlgebra hUD
      (IteratedLaurentCenter Kcyc nSingle ζu hζ₂u) (IteratedLaurentDivAlg Kcyc nSingle ζu) hdeg₂ hk₂
  exact isGCrossedProduct_single_factor_torsion_card_le (NeZero.pos n) hζ₂ hG₂ hp hdvd

/-- **Noncrossed Product Theorem (`G`-crossed product form)**: if $\mathrm{char}(k) \nmid n$ and
$p^3 \mid n$ for a prime $p$, then for every nontrivial index type `ι` and group `G`,
`UniversalDivisionAlgebra k n ι` is not a $G$-crossed product over `UniversalCenter k n ι`. -/
theorem not_isGCrossedProduct_universalDivisionAlgebra
    {k : Type*} [Field k] {n : ℕ} [NeZero n] {ι : Type*} [Nontrivial ι]
    {G : Type*} [Group G] (hchar : ¬ ringChar k ∣ n) {p : ℕ} (hp : p.Prime)
    (hdvd : p ^ 3 ∣ n) :
    ¬ IsGCrossedProduct (UniversalCenter k n ι) (UniversalDivisionAlgebra k n ι) G := by
  intro hUD
  have hge := card_torsion_ge_of_isGCrossedProduct_universalDivisionAlgebra hchar hp hdvd hUD
  have hp_dvd : p ∣ n := (dvd_pow_self p (by decide : 3 ≠ 0)).trans hdvd
  have hle := card_torsion_le_of_isGCrossedProduct_universalDivisionAlgebra hchar hp hp_dvd hUD
  have hlt : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right hp.one_lt (by decide : 2 < 3)
  exact hlt.not_ge (hge.trans hle)

/-- **Noncrossed Product Theorem (`UniversalDivisionAlgebra` form)**: if $\mathrm{char}(k) \nmid n$
and $p^3 \mid n$ for a prime $p$, then for every nontrivial index type `ι`,
`UniversalDivisionAlgebra k n ι` is not a crossed product over `UniversalCenter k n ι`. -/
theorem not_isCrossedProduct_universalDivisionAlgebra
    {k : Type*} [Field k] {n : ℕ} [NeZero n] {ι : Type*} [Nontrivial ι]
    (hchar : ¬ ringChar k ∣ n) {p : ℕ} (hp : p.Prime) (hdvd : p ^ 3 ∣ n) :
    ¬ IsCrossedProduct (UniversalCenter k n ι) (UniversalDivisionAlgebra k n ι) := by
  intro hcp
  obtain ⟨G, hGgrp, hG⟩ := isCrossedProduct_iff_exists_isGCrossedProduct.mp hcp
  let _ : Group G := hGgrp
  exact not_isGCrossedProduct_universalDivisionAlgebra hchar hp hdvd hG

/-- Existential-prime variant of `not_isCrossedProduct_universalDivisionAlgebra`: if
$\mathrm{char}(k) \nmid n$ and $\exists p, p\text{ prime} \wedge p^3 \mid n$, then
`UniversalDivisionAlgebra k n ι` is not a crossed product over `UniversalCenter k n ι`. -/
theorem not_isCrossedProduct_universalDivisionAlgebra_of_exists
    {k : Type*} [Field k] {n : ℕ} [NeZero n] {ι : Type*} [Nontrivial ι]
    (hchar : ¬ ringChar k ∣ n) (hp : ∃ p : ℕ, p.Prime ∧ p ^ 3 ∣ n) :
    ¬ IsCrossedProduct (UniversalCenter k n ι) (UniversalDivisionAlgebra k n ι) := by
  obtain ⟨p, hp_prime, hdvd⟩ := hp
  exact not_isCrossedProduct_universalDivisionAlgebra hchar hp_prime hdvd

/-- Specialization of `not_isGCrossedProduct_universalDivisionAlgebra` to `UD k n`: if
$\mathrm{char}(k) \nmid n$ and $p^3 \mid n$ for a prime $p$, then $UD(k, n)$ is not a $G$-crossed
product over `UDCenter k n`. -/
theorem not_isGCrossedProduct_ud
    {k : Type*} [Field k] {n : ℕ} [NeZero n] {G : Type*} [Group G]
    (hchar : ¬ ringChar k ∣ n) {p : ℕ} (hp : p.Prime) (hdvd : p ^ 3 ∣ n) :
    ¬ IsGCrossedProduct (UDCenter k n) (UD k n) G :=
  not_isGCrossedProduct_universalDivisionAlgebra hchar hp hdvd

/-- **Noncrossed Product Theorem for $UD(k, n)$** (explicit prime witness form): if
$\mathrm{char}(k) \nmid n$ and $p^3 \mid n$ for a prime $p$, then $UD(k, n)$ is not a crossed
product over `UDCenter k n`. -/
theorem not_isCrossedProduct_ud
    {k : Type*} [Field k] {n : ℕ} [NeZero n] (hchar : ¬ ringChar k ∣ n)
    {p : ℕ} (hp : p.Prime) (hdvd : p ^ 3 ∣ n) :
    ¬ IsCrossedProduct (UDCenter k n) (UD k n) :=
  not_isCrossedProduct_universalDivisionAlgebra hchar hp hdvd

/-- **Noncrossed Product Theorem for $UD(k, n)$** (existential prime form): if
$\mathrm{char}(k) \nmid n$ and $p^3 \mid n$ for some prime $p$, then $UD(k, n)$ is not a crossed
product over `UDCenter k n`. -/
theorem not_isCrossedProduct_ud_of_exists
    {k : Type*} [Field k] {n : ℕ} [NeZero n] (hchar : ¬ ringChar k ∣ n)
    (hp : ∃ p : ℕ, p.Prime ∧ p ^ 3 ∣ n) :
    ¬ IsCrossedProduct (UDCenter k n) (UD k n) :=
  not_isCrossedProduct_universalDivisionAlgebra_of_exists hchar hp

/-- Headline formulation of the noncrossed product theorem for $UD(k, n)$: if
$\mathrm{char}(k) \nmid n$ and $p^3 \mid n$ for some prime $p$, then $UD(k, n)$ is not a crossed
product over its center `UDCenter k n`. -/
theorem theorem_ud_not_isCrossedProduct
    {k : Type*} [Field k] {n : ℕ} [NeZero n] (hchar : ¬ ringChar k ∣ n)
    (hp : ∃ p : ℕ, p.Prime ∧ p ^ 3 ∣ n) :
    ¬ IsCrossedProduct (UDCenter k n) (UD k n) :=
  not_isCrossedProduct_ud_of_exists hchar hp

/-- Whenever $n \ne 0$ and $p^3 \mid n$ for a prime $p$, we have $n \ge 8$, so the finite
generic-matrix index type `{r : ℕ // 2 ≤ r ∧ r < n}` contains the distinct indices `2` and `3`
and is automatically `Nontrivial`. -/
theorem nontrivial_finiteIndex_of_prime_pow_three_dvd {n p : ℕ} [NeZero n] (hp : p.Prime)
    (hdvd : p ^ 3 ∣ n) : Nontrivial {r : ℕ // 2 ≤ r ∧ r < n} := by
  have h8 : 8 ≤ p ^ 3 := Nat.pow_le_pow_left hp.two_le 3
  have hn : 8 ≤ n := h8.trans (Nat.le_of_dvd (NeZero.pos n) hdvd)
  exact ⟨⟨⟨2, by omega⟩, ⟨3, by omega⟩, fun h ↦ by cases h⟩⟩

/-- Finite-index universal division algebra variant: for `ι = {r : ℕ // 2 ≤ r ∧ r < n}` (generated
by the $n - 2$ generic $n \times n$ matrices $\xi^{(2)}, \dots, \xi^{(n-1)}$), if
$\mathrm{char}(k) \nmid n$ and $p^3 \mid n$ for a prime $p$, then `UniversalDivisionAlgebra k n ι`
is automatically a division ring and is not a crossed product over `UniversalCenter k n ι`. -/
theorem not_isCrossedProduct_finiteIndexUniversalDivisionAlgebra
    {k : Type*} [Field k] {n : ℕ} [NeZero n] (hchar : ¬ ringChar k ∣ n)
    {p : ℕ} (hp : p.Prime) (hdvd : p ^ 3 ∣ n) :
    let _ : Nontrivial {r : ℕ // 2 ≤ r ∧ r < n} :=
      nontrivial_finiteIndex_of_prime_pow_three_dvd hp hdvd
    ¬ IsCrossedProduct (UniversalCenter k n {r : ℕ // 2 ≤ r ∧ r < n})
        (UniversalDivisionAlgebra k n {r : ℕ // 2 ≤ r ∧ r < n}) := by
  let _ : Nontrivial {r : ℕ // 2 ≤ r ∧ r < n} :=
    nontrivial_finiteIndex_of_prime_pow_three_dvd hp hdvd
  exact not_isCrossedProduct_universalDivisionAlgebra hchar hp hdvd

end MainTheorem

/-! ### 2. Concrete intended-domain non-vacuity witnesses (`UD ℚ 8` and `UD (ZMod 3) 8`) -/

section ConcreteWitnesses

/-- The universal division algebra `UD ℚ 8` over `ℚ` has degree $8$ over `UDCenter ℚ 8`. -/
theorem deg_ud_rat_eight : TauCeti.Algebra.deg (UDCenter ℚ 8) (UD ℚ 8) = 8 :=
  deg_universalDivisionAlgebra ℚ 8 ℕ

/-- Concrete characteristic-$0$ noncrossed product division algebra: `UD ℚ 8` (degree $8 = 2^3$
over `UDCenter ℚ 8`) is not a crossed product. -/
theorem not_isCrossedProduct_ud_rat_eight :
    ¬ IsCrossedProduct (UDCenter ℚ 8) (UD ℚ 8) := by
  refine not_isCrossedProduct_ud (n := 8) ?_ Nat.prime_two (by decide : 2 ^ 3 ∣ 8)
  rw [ringChar.eq_zero]
  decide

/-- The universal division algebra `UD (ZMod 3) 8` over $\mathbb{F}_3$ has degree $8$ over
`UDCenter (ZMod 3) 8`. -/
theorem deg_ud_zmod3_eight :
    TauCeti.Algebra.deg (UDCenter (ZMod 3) 8) (UD (ZMod 3) 8) = 8 :=
  deg_universalDivisionAlgebra (ZMod 3) 8 ℕ

/-- Concrete positive-characteristic noncrossed product division algebra: `UD (ZMod 3) 8` (over
$\mathbb{F}_3$, where $\mathrm{char}(\mathbb{F}_3) = 3 \nmid 8$ and $2^3 \mid 8$) is not a crossed
product. -/
theorem not_isCrossedProduct_ud_zmod3_eight :
    ¬ IsCrossedProduct (UDCenter (ZMod 3) 8) (UD (ZMod 3) 8) := by
  refine not_isCrossedProduct_ud (n := 8) ?_ Nat.prime_two (by decide : 2 ^ 3 ∣ 8)
  rw [ZMod.ringChar_zmod_n 3]
  decide

end ConcreteWitnesses

/-! ### 3. Positive sharpness in degree `2` (`p^3 ∤ 2`, arbitrary characteristic) -/

section DegreeTwoSharpness

private theorem nonempty_mulEquiv_zmod_two_of_card_eq_two {G : Type*} [Group G]
    (hcard : Nat.card G = 2) : Nonempty (G ≃* Multiplicative (ZMod 2)) := by
  have _ : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have _ : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨g, hg1⟩ := exists_ne (1 : G)
  have hg2 : g ^ 2 = 1 := hcard ▸ pow_card_eq_one' (x := g)
  let φ : Multiplicative (ZMod 2) →* G :=
    { toFun := fun x ↦ g ^ (Multiplicative.toAdd x).val
      map_one' := by change g ^ (0 : ZMod 2).val = 1; simp
      map_mul' := fun x y ↦ by
        change g ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
          g ^ (Multiplicative.toAdd x).val * g ^ (Multiplicative.toAdd y).val
        rw [ZMod.val_add, ← pow_add]
        conv_rhs => rw [← Nat.mod_add_div ((Multiplicative.toAdd x).val +
          (Multiplicative.toAdd y).val) 2, pow_add, pow_mul, hg2, one_pow, mul_one] }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    let a : ZMod 2 := Multiplicative.toAdd x
    change g ^ a.val = 1 at hx
    have ha_lt : a.val < 2 := ZMod.val_lt a
    interval_cases hval : a.val
    · refine Multiplicative.toAdd.injective ?_
      change a = 0
      rw [← ZMod.natCast_zmod_val a, hval, Nat.cast_zero]
    · rw [pow_one] at hx
      exact absurd hx hg1
  have hcard_dom : Nat.card (Multiplicative (ZMod 2)) = Nat.card G := by
    rw [hcard]
    exact Nat.card_zmod 2
  exact ⟨(MulEquiv.ofBijective φ ((Nat.bijective_iff_injective_and_card φ).mpr
    ⟨hφ_inj, hcard_dom⟩)).symm⟩

/-- Every finite-dimensional central division algebra `D` of degree $2$ over an arbitrary field `F`
(of any characteristic, including characteristic $2$) is a $(\mathbb{Z}/2\mathbb{Z})$-crossed
product, by Köthe's separable maximal subfield theorem and the normality of quadratic extensions. -/
theorem isGCrossedProduct_of_deg_eq_two {F D : Type*} [Field F] [DivisionRing D]
    [Algebra F D] [Algebra.IsCentral F D] [FiniteDimensional F D]
    (hdeg : TauCeti.Algebra.deg F D = 2) :
    IsGCrossedProduct F D (Multiplicative (ZMod 2)) := by
  obtain ⟨K, hKfield, hKsep, hKdeg⟩ :=
    TauCeti.Algebra.exists_subalgebra_isField_isSeparable_finrank_eq_deg F D
  have hcomm : IsMulCommutative K := ⟨⟨hKfield.mul_comm⟩⟩
  have hmax : IsMaximalSubfield F K :=
    isMaximalSubfield_iff_finrank_eq_deg.mpr ⟨hcomm, hKdeg⟩
  let _ : Field K := commSubalgebraField hmax.1 hmax.2.1
  let _ : Algebra.IsSeparable F K := hKsep
  have hfin2 : finrank F K = 2 := hKdeg.trans hdeg
  let _ : Algebra.IsQuadraticExtension F K := { finrank_eq_two' := hfin2 }
  have hgal : IsGalois F K := inferInstance
  have _ : FiniteDimensional F K :=
    FiniteDimensional.of_injective K.val.toLinearMap Subtype.val_injective
  have hcard : Nat.card (K ≃ₐ[F] K) = 2 :=
    (IsGalois.card_aut_eq_finrank F K).trans hfin2
  exact isGCrossedProduct_iff.mpr
    ⟨K, hmax, hgal, nonempty_mulEquiv_zmod_two_of_card_eq_two hcard⟩

/-- Every finite-dimensional central division algebra `D` of degree $2$ over an arbitrary field `F`
is a crossed product. -/
theorem isCrossedProduct_of_deg_eq_two {F D : Type*} [Field F] [DivisionRing D]
    [Algebra F D] [Algebra.IsCentral F D] [FiniteDimensional F D]
    (hdeg : TauCeti.Algebra.deg F D = 2) :
    IsCrossedProduct F D :=
  (isGCrossedProduct_of_deg_eq_two hdeg).isCrossedProduct

/-- Sharpness of the $p^3 \mid n$ hypothesis: for every field `k` (of arbitrary characteristic) and
nontrivial index type `ι`, `UniversalDivisionAlgebra k 2 ι` is a $(\mathbb{Z}/2\mathbb{Z})$-crossed
product over `UniversalCenter k 2 ι`. -/
theorem isGCrossedProduct_universalDivisionAlgebra_two (k : Type*) [Field k]
    (ι : Type*) [Nontrivial ι] :
    IsGCrossedProduct (UniversalCenter k 2 ι) (UniversalDivisionAlgebra k 2 ι)
      (Multiplicative (ZMod 2)) :=
  isGCrossedProduct_of_deg_eq_two (deg_universalDivisionAlgebra k 2 ι)

/-- For every field `k` (of arbitrary characteristic), the degree-$2$ universal division algebra
`UD k 2` is a $(\mathbb{Z}/2\mathbb{Z})$-crossed product over `UDCenter k 2`. -/
theorem isGCrossedProduct_ud_two (k : Type*) [Field k] :
    IsGCrossedProduct (UDCenter k 2) (UD k 2) (Multiplicative (ZMod 2)) :=
  isGCrossedProduct_universalDivisionAlgebra_two k ℕ

/-- For every field `k` (of arbitrary characteristic), the degree-$2$ universal division algebra
`UD k 2` is a crossed product over `UDCenter k 2`. -/
theorem isCrossedProduct_ud_two (k : Type*) [Field k] :
    IsCrossedProduct (UDCenter k 2) (UD k 2) :=
  (isGCrossedProduct_ud_two k).isCrossedProduct

end DegreeTwoSharpness

end Papers.arxiv_2408_12711
